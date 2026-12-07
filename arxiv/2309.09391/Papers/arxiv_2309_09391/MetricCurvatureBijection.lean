module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praveen Dennis Xavier, "Towards a dual
   formulation of quantum gravity via metric-curvature bijections", arXiv:2309.09391 (v2),
   https://arxiv.org/abs/2309.09391v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09391.CurvatureConnection
public import Papers.arxiv_2309_09391.VielbeinMetric
public import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Normed.Module.Alternating.Wedge

/-!
# Metric–Curvature Bijection, Germ Equivalence, and Non-Flat Witnesses

Formalizes Section 8 (`\label{conc}`, Main Theorem, Fig. `\ref{psumm}`) of `arXiv:2309.09391v2`:
Main Theorem on star-convex open `U ∋ 0`, local bijection on `𝓝 (0 : E d)` germs, and flat,
non-flat polynomial, and non-abelian Yang–Mills witnesses.

## Main declarations

* `Papers.arxiv_2309_09391.curvMetricEquivOn`, `_apply`, `_symm_apply`: Main Theorem bijection.
* `Papers.arxiv_2309_09391.IsCurvatureBianchiGerm`, `IsSpinConnGaugeTorsionGerm`,
  `IsRadialVielbeinGerm`, `IsNormalCoordMetricGerm`: germ-at-`0` predicates.
* `Papers.arxiv_2309_09391.curvSpinConnGermEquiv`, `spinConnVielbeinGermEquiv`,
  `vielbeinMetricGermEquiv`, `curvMetricGermEquiv`: local bijections on `𝓝 (0 : E d)` germs.
* `Papers.arxiv_2309_09391.flatCurv`, `flatMetric`, `curvedMetric`, `curvedMetric_curv_ne_zero`,
  `ymWitnessConn`: non-vacuity and non-flat witnesses under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2309.09391v2`), Section 8.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_09391

open ContinuousAlternatingMap Filter MeasureTheory Set TauCeti
open scoped Matrix Topology unitInterval

section DomainMainTheorem

private lemma extend_univ_eq {α β : Type*} [Zero β] (f : α → β) :
    Function.extend Subtype.val (fun x : ↥(Set.univ : Set α) ↦ f x.1) 0 = f :=
  funext fun x ↦ Subtype.val_injective.extend_apply _ (0 : α → β) ⟨x, mem_univ x⟩

private lemma extend_val_apply {α β : Type*} [Zero β] {U : Set α} (f : U → β) {x : α}
    (hx : x ∈ U) : Function.extend Subtype.val f 0 x = f ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply f 0 ⟨x, hx⟩

private lemma eqOn_vielbeinFromSpinConn_of_eqOn {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) {ω₁ ω₂ : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)}
    (h : EqOn ω₁ ω₂ U) : EqOn (vielbeinFromSpinConn ω₁) (vielbeinFromSpinConn ω₂) U :=
  fun x hx ↦ by
    simp only [vielbeinFromSpinConn_def, vielbeinOfCLM_def]; congr 2
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht; rw [h (mem_starConvex_ray hs hx ht)]

private lemma eqOn_vielbeinFromCurv_of_eqOn {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) {R₁ R₂ : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)}
    (h : EqOn R₁ R₂ U) : EqOn (vielbeinFromCurv R₁) (vielbeinFromCurv R₂) U := fun x hx ↦ by
  simp only [vielbeinFromCurv_def, vielbeinOfCLM_def]; congr 2
  exact intervalIntegral.integral_congr fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht; rw [h (mem_starConvex_ray hs hx ht)]

private lemma eqOn_leviCivitaSpinConn_of_eqOn {d : ℕ} {U : Set (E d)} (hUo : IsOpen U)
    {e₁ e₂ : E d → E d [⋀^Fin 1]→L[ℝ] E d} (h : EqOn e₁ e₂ U) :
    EqOn (leviCivitaSpinConn e₁) (leviCivitaSpinConn e₂) U := fun x hx ↦ by
  have hform : ∀ c : Fin d, vielbeinForm e₁ c =ᶠ[𝓝 x] vielbeinForm e₂ c := fun c ↦
    (eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hx, h⟩).mono fun y hy ↦ by
      simp only [vielbeinForm_def, hy]
  refine ContinuousAlternatingMap.ext fun v ↦ ContinuousLinearMap.ext fun y ↦ PiLp.ext fun a ↦ ?_
  conv_lhs => rw [eq_sum_basisFun y]
  conv_rhs => rw [eq_sum_basisFun y]
  simp only [_root_.map_sum, _root_.map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hc := congrArg (fun β ↦ β v) (by simp only [connComponent_leviCivitaSpinConn,
    (hform _).extDeriv_eq, dualVec_def, vielbeinCLM_def, h hx, (hform _).eq_of_nhds] :
    connComponent (leviCivitaSpinConn e₁) a b x = connComponent (leviCivitaSpinConn e₂) a b x)
  simp only [connComponent_apply] at hc; rw [hc]

private lemma eqOn_curvFromSpinConn_of_eqOn {d : ℕ} {U : Set (E d)} (hUo : IsOpen U)
    {ω₁ ω₂ : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} (h : EqOn ω₁ ω₂ U) :
    EqOn (curvFromSpinConn ω₁) (curvFromSpinConn ω₂) U := fun x hx ↦ by
  rw [curvFromSpinConn_def, curvFromSpinConn_def,
    (eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hx, h⟩).extDeriv_eq, h hx]

private lemma eqOn_metricFromVielbein_of_eqOn {d : ℕ} {U : Set (E d)}
    {e₁ e₂ : E d → E d [⋀^Fin 1]→L[ℝ] E d} (h : EqOn e₁ e₂ U) :
    EqOn (metricFromVielbein e₁) (metricFromVielbein e₂) U := fun x hx ↦ by
  simp only [metricFromVielbein_def, vielbeinMatrix_def, h hx]

private lemma isInvertibleVielbein_congr {d : ℕ} {U : Set (E d)}
    {e₁ e₂ : E d → E d [⋀^Fin 1]→L[ℝ] E d} (h : EqOn e₁ e₂ U) :
    IsInvertibleVielbein e₁ U ↔ IsInvertibleVielbein e₂ U := by
  simp only [isInvertibleVielbein_iff, vielbeinCLM_def]
  exact ⟨fun h1 x hx ↦ h hx ▸ h1 x hx, fun h2 x hx ↦ (h hx).symm ▸ h2 x hx⟩

private abbrev CurvInvPred {d : ℕ} (U : Set (E d))
    (R : U → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) : Prop :=
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val R 0) U ∧
    IsSkewAdjointForm (Function.extend Subtype.val R 0) U ∧
    secondBianchiHolds U (Function.extend Subtype.val R 0) ∧
    firstBianchiHolds (Function.extend Subtype.val R 0) U ∧
    IsInvertibleVielbein (vielbeinFromCurv (Function.extend Subtype.val R 0)) U

private abbrev SpinInvPred {d : ℕ} (U : Set (E d))
    (ω : U → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) : Prop :=
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val ω 0) U ∧
    IsSkewAdjointForm (Function.extend Subtype.val ω 0) U ∧
    IsFockSchwingerForm (Function.extend Subtype.val ω 0) U ∧
    IsTorsionlessWith (Function.extend Subtype.val ω 0)
      (vielbeinFromSpinConn (Function.extend Subtype.val ω 0)) U ∧
    IsInvertibleVielbein (vielbeinFromSpinConn (Function.extend Subtype.val ω 0)) U

private abbrev MetricDomPred {d : ℕ} (U : Set (E d)) (g : U → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  SmoothMatrixOn (Function.extend Subtype.val g 0) U ∧
    IsNormalCoordMetric (Function.extend Subtype.val g 0) U

private lemma eqOn_vielbeinFromSpinConn_curvSpinConn {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {R : U → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)} (hR : CurvInvPred U R) :
    EqOn (vielbeinFromSpinConn (Function.extend Subtype.val
        (curvSpinConnEquiv hs hUo ⟨R, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1⟩).1 0))
      (vielbeinFromCurv (Function.extend Subtype.val R 0)) U := fun x hx ↦ by
  rw [eqOn_vielbeinFromSpinConn_of_eqOn hs (fun y hy ↦ by
    rw [extend_val_apply _ hy, curvSpinConnEquiv_apply]) hx]
  exact vielbeinFromSpinConn_spinConnFromCurv hs hR.1.continuousOn hx

private lemma curvSpinConnInvertibleEquiv_invFun_inv {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {ω : U → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} (hω : SpinInvPred U ω) :
    IsInvertibleVielbein (vielbeinFromCurv (Function.extend Subtype.val
      ((curvSpinConnEquiv hs hUo).symm ⟨ω, hω.1, hω.2.1, hω.2.2.1, hω.2.2.2.1⟩).1 0)) U := by
  refine (isInvertibleVielbein_congr fun x hx ↦ ?_).mpr hω.2.2.2.2
  rw [eqOn_vielbeinFromCurv_of_eqOn hs (fun y hy ↦ by
    rw [extend_val_apply _ hy, curvSpinConnEquiv_symm_apply]) hx]
  exact vielbeinFromCurv_curvFromSpinConn hs hUo (hω.1.of_le (by norm_num)) hω.2.2.1 hx

private def curvSpinConnInvertibleEquiv {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U) :
    { R : U → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d) // CurvInvPred U R } ≃
      { ω : U → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d) // SpinInvPred U ω } where
  toFun R :=
    let ω' := curvSpinConnEquiv hs hUo ⟨R.1, R.2.1, R.2.2.1, R.2.2.2.1, R.2.2.2.2.1⟩
    ⟨ω'.1, ω'.2.1, ω'.2.2.1, ω'.2.2.2.1, ω'.2.2.2.2, (isInvertibleVielbein_congr
      (eqOn_vielbeinFromSpinConn_curvSpinConn hs hUo R.2)).mpr R.2.2.2.2.2⟩
  invFun ω :=
    let R' := (curvSpinConnEquiv hs hUo).symm ⟨ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1⟩
    ⟨R'.1, R'.2.1, R'.2.2.1, R'.2.2.2.1, R'.2.2.2.2,
      curvSpinConnInvertibleEquiv_invFun_inv hs hUo ω.2⟩
  left_inv R := Subtype.ext <| by
    dsimp only
    exact congrArg Subtype.val
      ((curvSpinConnEquiv hs hUo).symm_apply_apply ⟨R.1, R.2.1, R.2.2.1, R.2.2.2.1, R.2.2.2.2.1⟩)
  right_inv ω := Subtype.ext <| by
    dsimp only
    exact congrArg Subtype.val
      ((curvSpinConnEquiv hs hUo).apply_symm_apply ⟨ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1⟩)

/-- Main Theorem (`\label{conc}`, Fig. `\ref{psumm}`): on star-convex open `U ∋ 0`, `C^∞`
skew-adjoint curvature 2-forms satisfying `\eqref{1st}`–`\eqref{2nd}` with invertible radial
vielbein `\eqref{lrm}` biject with `C^∞` normal-coordinate metrics (`\eqref{nc}`). -/
def curvMetricEquivOn {d : ℕ} {U : Set (E d)} (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U) :
    { R : U → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d) //
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val R 0) U ∧
          IsSkewAdjointForm (Function.extend Subtype.val R 0) U ∧
          secondBianchiHolds U (Function.extend Subtype.val R 0) ∧
          firstBianchiHolds (Function.extend Subtype.val R 0) U ∧
          IsInvertibleVielbein (vielbeinFromCurv (Function.extend Subtype.val R 0)) U } ≃
      { g : U → Matrix (Fin d) (Fin d) ℝ //
          SmoothMatrixOn (Function.extend Subtype.val g 0) U ∧
            IsNormalCoordMetric (Function.extend Subtype.val g 0) U } :=
  (curvSpinConnInvertibleEquiv hs hUo).trans
    ((spinConnVielbeinEquiv hs hUo).trans (vielbeinMetricEquiv hs hUo))

/-- Forward evaluation of `curvMetricEquivOn` (`\eqref{lrm}` followed by `\eqref{me}`). -/
@[simp] theorem curvMetricEquivOn_apply {d : ℕ} {U : Set (E d)} (hs : StarConvex ℝ (0 : E d) U)
    (hUo : IsOpen U)
    (R : { R : U → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d) //
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val R 0) U ∧
          IsSkewAdjointForm (Function.extend Subtype.val R 0) U ∧
          secondBianchiHolds U (Function.extend Subtype.val R 0) ∧
          firstBianchiHolds (Function.extend Subtype.val R 0) U ∧
          IsInvertibleVielbein (vielbeinFromCurv (Function.extend Subtype.val R 0)) U })
    (x : U) :
    (curvMetricEquivOn hs hUo R).1 x =
      metricFromVielbein (vielbeinFromCurv (Function.extend Subtype.val R.1 0)) x.1 := by
  dsimp only [curvMetricEquivOn, Equiv.trans_apply]; rw [vielbeinMetricEquiv_apply]
  refine eqOn_metricFromVielbein_of_eqOn (fun y hy ↦ ?_) x.2
  rw [extend_val_apply _ hy, spinConnVielbeinEquiv_apply]
  exact eqOn_vielbeinFromSpinConn_curvSpinConn hs hUo R.2 hy

/-- Inverse evaluation of `curvMetricEquivOn` (`\eqref{egc}`, `\eqref{sc}`, `\eqref{c}`). -/
@[simp] theorem curvMetricEquivOn_symm_apply {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    (g : { g : U → Matrix (Fin d) (Fin d) ℝ //
        SmoothMatrixOn (Function.extend Subtype.val g 0) U ∧
          IsNormalCoordMetric (Function.extend Subtype.val g 0) U }) (x : U) :
    ((curvMetricEquivOn hs hUo).symm g).1 x = curvFromSpinConn
      (leviCivitaSpinConn (vielbeinFromMetric (Function.extend Subtype.val g.1 0))) x.1 := by
  dsimp only [curvMetricEquivOn, Equiv.symm_trans_apply, curvSpinConnInvertibleEquiv]
  rw [Equiv.coe_fn_symm_mk, curvSpinConnEquiv_symm_apply]
  refine eqOn_curvFromSpinConn_of_eqOn hUo (fun y hy ↦ ?_) x.2
  rw [extend_val_apply _ hy, spinConnVielbeinEquiv_symm_apply, eqOn_leviCivitaSpinConn_of_eqOn hUo
    (fun z hz ↦ by rw [extend_val_apply _ hz, vielbeinMetricEquiv_symm_apply]) hy]

end DomainMainTheorem

section GermMapsAndPredicates

private lemma starConvex_ball_zero {d : ℕ} {r : ℝ} (hr : 0 < r) :
    StarConvex ℝ (0 : E d) (Metric.ball 0 r) :=
  (convex_ball (0 : E d) r).starConvex (Metric.mem_ball_self hr)

private lemma eventuallyEq_ball_zero {d : ℕ} {β : Type*} {f₁ f₂ : E d → β}
    (h : f₁ =ᶠ[𝓝 (0 : E d)] f₂) : ∃ r : ℝ, 0 < r ∧ EqOn f₁ f₂ (Metric.ball (0 : E d) r) :=
  let ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp h; ⟨r, hr, fun _ hx ↦ hb hx⟩

private lemma eventuallyEq_of_eqOn_ball {d : ℕ} {α β : Type*} {F : (E d → α) → E d → β}
    (hF : ∀ r : ℝ, 0 < r → ∀ {f₁ f₂ : E d → α},
      EqOn f₁ f₂ (Metric.ball (0 : E d) r) → EqOn (F f₁) (F f₂) (Metric.ball (0 : E d) r))
    {f₁ f₂ : E d → α} (h : f₁ =ᶠ[𝓝 (0 : E d)] f₂) : F f₁ =ᶠ[𝓝 (0 : E d)] F f₂ :=
  let ⟨r, hr, hb⟩ := eventuallyEq_ball_zero h
  eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 r, Metric.ball_mem_nhds 0 hr, hF r hr hb⟩

private lemma germ_coe_eq_of_ball {d : ℕ} {α : Type*} {r : ℝ} (hr : 0 < r) {f g : E d → α}
    (h : EqOn f g (Metric.ball 0 r)) : (f : Germ (𝓝 (0 : E d)) α) = (g : Germ (𝓝 (0 : E d)) α) :=
  Germ.coe_eq.mpr <| eventuallyEq_iff_exists_mem.mpr
    ⟨Metric.ball 0 r, Metric.ball_mem_nhds 0 hr, h⟩

/-- Radial spin connection induced on germs at `0` (`\eqref{rm}`). -/
def spinConnFromCurvGerm {d : ℕ} :
    Germ (𝓝 (0 : E d)) (E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) →
      Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) :=
  Germ.map' spinConnFromCurv fun _ _ ↦ eventuallyEq_of_eqOn_ball fun r hr _ _ hb _ hx ↦ by
    rw [spinConnFromCurv_def, spinConnFromCurv_def]
    exact poincareHomotopy_congr (hb.mono ((starConvex_ball_zero (d := d) hr).segment_subset hx))

@[simp] theorem spinConnFromCurvGerm_coe {d : ℕ} (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) :
    spinConnFromCurvGerm (R : Germ (𝓝 (0 : E d)) _) = (spinConnFromCurv R : _) := (rfl)

/-- Curvature 2-form induced on germs at `0` (`\eqref{c}`). -/
def curvFromSpinConnGerm {d : ℕ} :
    Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) →
      Germ (𝓝 (0 : E d)) (E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) :=
  Germ.map' curvFromSpinConn fun _ _ ↦
    eventuallyEq_of_eqOn_ball fun _ _ ↦ eqOn_curvFromSpinConn_of_eqOn Metric.isOpen_ball

@[simp] theorem curvFromSpinConnGerm_coe {d : ℕ} (ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) :
    curvFromSpinConnGerm (ω : Germ (𝓝 (0 : E d)) _) = (curvFromSpinConn ω : _) := (rfl)

/-- Radial vielbein induced from a spin-connection germ at `0` (`\eqref{ewc}`). -/
def vielbeinFromSpinConnGerm {d : ℕ} :
    Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) →
      Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] E d) :=
  Germ.map' vielbeinFromSpinConn fun _ _ ↦ eventuallyEq_of_eqOn_ball fun _ hr ↦
    eqOn_vielbeinFromSpinConn_of_eqOn (starConvex_ball_zero (d := d) hr)

@[simp] theorem vielbeinFromSpinConnGerm_coe {d : ℕ}
    (ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) :
    vielbeinFromSpinConnGerm (ω : Germ (𝓝 (0 : E d)) _) = (vielbeinFromSpinConn ω : _) := (rfl)

/-- Radial vielbein induced from a curvature germ at `0` (`\eqref{lrm}`). -/
def vielbeinFromCurvGerm {d : ℕ} :
    Germ (𝓝 (0 : E d)) (E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) →
      Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] E d) :=
  Germ.map' vielbeinFromCurv fun _ _ ↦ eventuallyEq_of_eqOn_ball fun _ hr ↦
    eqOn_vielbeinFromCurv_of_eqOn (starConvex_ball_zero (d := d) hr)

@[simp] theorem vielbeinFromCurvGerm_coe {d : ℕ} (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) :
    vielbeinFromCurvGerm (R : Germ (𝓝 (0 : E d)) _) = (vielbeinFromCurv R : _) := (rfl)

/-- Levi-Civita spin connection induced on vielbein germs at `0` (`\eqref{sc}`). -/
def leviCivitaSpinConnGerm {d : ℕ} :
    Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] E d) →
      Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) :=
  Germ.map' leviCivitaSpinConn fun _ _ ↦
    eventuallyEq_of_eqOn_ball fun _ _ ↦ eqOn_leviCivitaSpinConn_of_eqOn Metric.isOpen_ball

@[simp] theorem leviCivitaSpinConnGerm_coe {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) :
    leviCivitaSpinConnGerm (e : Germ (𝓝 (0 : E d)) _) = (leviCivitaSpinConn e : _) := (rfl)

/-- Riemannian metric induced on vielbein germs at `0` (`\eqref{me}`). -/
def metricFromVielbeinGerm {d : ℕ} :
    Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] E d) →
      Germ (𝓝 (0 : E d)) (Matrix (Fin d) (Fin d) ℝ) :=
  Germ.map' metricFromVielbein fun _ _ h ↦
    h.mono fun _ hx ↦ by simp only [metricFromVielbein_def, vielbeinMatrix_def, hx]

@[simp] theorem metricFromVielbeinGerm_coe {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) :
    metricFromVielbeinGerm (e : Germ (𝓝 (0 : E d)) _) = (metricFromVielbein e : _) := (rfl)

private lemma vielbeinFromMetric_eventuallyEq {d : ℕ} {g₁ g₂ : E d → Matrix (Fin d) (Fin d) ℝ}
    (h : g₁ =ᶠ[𝓝 (0 : E d)] g₂) :
    vielbeinFromMetric g₁ =ᶠ[𝓝 (0 : E d)] vielbeinFromMetric g₂ := by
  obtain ⟨r, hr, hb⟩ := eventuallyEq_ball_zero h; have hs := starConvex_ball_zero (d := d) hr
  refine eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 r, Metric.ball_mem_nhds 0 hr, fun x hx ↦
    ?_⟩
  have hsq : ∀ s, s • x ∈ Metric.ball 0 r → rayMetricSqrt g₁ x s = rayMetricSqrt g₂ x s :=
    fun s hm ↦ by rw [rayMetricSqrt_def, rayMetricSqrt_def, hb hm]
  have hcl : raySkewGenCLM g₁ x = raySkewGenCLM g₂ x := funext fun t ↦ by
    have hm := mem_starConvex_ray hs hx (projIcc 0 1 zero_le_one t).2
    have hev : (fun u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (rayMetricSqrt g₁ x u)) =ᶠ[𝓝
        (projIcc 0 1 zero_le_one t : ℝ)]
        fun u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (rayMetricSqrt g₂ x u) :=
      eventuallyEq_iff_exists_mem.mpr ⟨_, (Metric.isOpen_ball.preimage
        (continuous_id.smul continuous_const)).mem_nhds hm, fun u hu ↦ by dsimp only; rw [hsq u hu]⟩
    rw [raySkewGenCLM_def, raySkewGenCLM_def, rawRaySkewGenCLM_def, rawRaySkewGenCLM_def,
      hev.deriv_eq, hsq _ hm]
  simp only [vielbeinFromMetric_def, vielbeinOfCLM_def, rayVielbeinMat_def, rayOrthog_def,
    rayOrthogCLM_def, hcl, hsq 1 (by simpa only [one_smul] using hx)]

/-- Polar–Dyson radial vielbein induced on metric germs at `0` (`\eqref{egc}`). -/
def vielbeinFromMetricGerm {d : ℕ} :
    Germ (𝓝 (0 : E d)) (Matrix (Fin d) (Fin d) ℝ) → Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] E d) :=
  Germ.map' vielbeinFromMetric fun _ _ ↦ vielbeinFromMetric_eventuallyEq

@[simp] theorem vielbeinFromMetricGerm_coe {d : ℕ} (g : E d → Matrix (Fin d) (Fin d) ℝ) :
    vielbeinFromMetricGerm (g : Germ (𝓝 (0 : E d)) _) = (vielbeinFromMetric g : _) := (rfl)

/-- Germ-at-`0` curvature condition: locally `C^∞`, skew-adjoint, and `\eqref{1st}`–`\eqref{2nd}`
on some `Metric.ball 0 r` (`r > 0`). -/
def IsCurvatureBianchiGerm {d : ℕ}
    (R : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d))) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ R₀ : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d),
    R = (R₀ : Germ (𝓝 (0 : E d)) _) ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) R₀ (Metric.ball 0 r) ∧
      IsSkewAdjointForm R₀ (Metric.ball 0 r) ∧ secondBianchiHolds (Metric.ball 0 r) R₀ ∧
      firstBianchiHolds R₀ (Metric.ball 0 r)

theorem isCurvatureBianchiGerm_def {d : ℕ}
    (R : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d))) :
    IsCurvatureBianchiGerm R = (∃ r : ℝ, 0 < r ∧
      ∃ R₀ : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d), R = (R₀ : Germ (𝓝 (0 : E d)) _) ∧
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) R₀ (Metric.ball 0 r) ∧
        IsSkewAdjointForm R₀ (Metric.ball 0 r) ∧ secondBianchiHolds (Metric.ball 0 r) R₀ ∧
        firstBianchiHolds R₀ (Metric.ball 0 r)) := (rfl)

@[simp] theorem isCurvatureBianchiGerm_iff {d : ℕ}
    (R : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d))) :
    IsCurvatureBianchiGerm R ↔ ∃ r : ℝ, 0 < r ∧
      ∃ R₀ : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d), R = (R₀ : Germ (𝓝 (0 : E d)) _) ∧
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) R₀ (Metric.ball 0 r) ∧
        IsSkewAdjointForm R₀ (Metric.ball 0 r) ∧ secondBianchiHolds (Metric.ball 0 r) R₀ ∧
        firstBianchiHolds R₀ (Metric.ball 0 r) := Iff.rfl

/-- Germ-at-`0` spin-connection condition: locally `C^∞`, skew-adjoint, Fock–Schwinger
(`\eqref{gc}`), and torsionless (`\eqref{tsc}`) on some `Metric.ball 0 r` (`r > 0`). -/
def IsSpinConnGaugeTorsionGerm {d : ℕ}
    (ω : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d))) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ ω₀ : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d),
    ω = (ω₀ : Germ (𝓝 (0 : E d)) _) ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω₀ (Metric.ball 0 r) ∧
      IsSkewAdjointForm ω₀ (Metric.ball 0 r) ∧ IsFockSchwingerForm ω₀ (Metric.ball 0 r) ∧
      IsTorsionlessWith ω₀ (vielbeinFromSpinConn ω₀) (Metric.ball 0 r)

theorem isSpinConnGaugeTorsionGerm_def {d : ℕ}
    (ω : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d))) :
    IsSpinConnGaugeTorsionGerm ω = (∃ r : ℝ, 0 < r ∧
      ∃ ω₀ : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d), ω = (ω₀ : Germ (𝓝 (0 : E d)) _) ∧
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω₀ (Metric.ball 0 r) ∧
        IsSkewAdjointForm ω₀ (Metric.ball 0 r) ∧ IsFockSchwingerForm ω₀ (Metric.ball 0 r) ∧
        IsTorsionlessWith ω₀ (vielbeinFromSpinConn ω₀) (Metric.ball 0 r)) := (rfl)

@[simp] theorem isSpinConnGaugeTorsionGerm_iff {d : ℕ}
    (ω : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d))) :
    IsSpinConnGaugeTorsionGerm ω ↔ ∃ r : ℝ, 0 < r ∧
      ∃ ω₀ : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d), ω = (ω₀ : Germ (𝓝 (0 : E d)) _) ∧
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω₀ (Metric.ball 0 r) ∧
        IsSkewAdjointForm ω₀ (Metric.ball 0 r) ∧ IsFockSchwingerForm ω₀ (Metric.ball 0 r) ∧
        IsTorsionlessWith ω₀ (vielbeinFromSpinConn ω₀) (Metric.ball 0 r) := Iff.rfl

/-- Germ-at-`0` radial vielbein condition: locally `C^∞` and satisfying
`\eqref{one}`–`\eqref{three}` on some `Metric.ball 0 r` (`r > 0`). -/
def IsRadialVielbeinGerm {d : ℕ} (e : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] E d)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ e₀ : E d → E d [⋀^Fin 1]→L[ℝ] E d,
    e = (e₀ : Germ (𝓝 (0 : E d)) _) ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) e₀ (Metric.ball 0 r) ∧
      IsRadialVielbeinOne e₀ (Metric.ball 0 r) ∧ IsRadialVielbeinTwo e₀ (Metric.ball 0 r) ∧
      IsRadialVielbeinThree e₀ (Metric.ball 0 r)

theorem isRadialVielbeinGerm_def {d : ℕ} (e : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] E d)) :
    IsRadialVielbeinGerm e = (∃ r : ℝ, 0 < r ∧
      ∃ e₀ : E d → E d [⋀^Fin 1]→L[ℝ] E d, e = (e₀ : Germ (𝓝 (0 : E d)) _) ∧
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) e₀ (Metric.ball 0 r) ∧
        IsRadialVielbeinOne e₀ (Metric.ball 0 r) ∧ IsRadialVielbeinTwo e₀ (Metric.ball 0 r) ∧
        IsRadialVielbeinThree e₀ (Metric.ball 0 r)) := (rfl)

@[simp] theorem isRadialVielbeinGerm_iff {d : ℕ}
    (e : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] E d)) :
    IsRadialVielbeinGerm e ↔ ∃ r : ℝ, 0 < r ∧
      ∃ e₀ : E d → E d [⋀^Fin 1]→L[ℝ] E d, e = (e₀ : Germ (𝓝 (0 : E d)) _) ∧
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) e₀ (Metric.ball 0 r) ∧
        IsRadialVielbeinOne e₀ (Metric.ball 0 r) ∧ IsRadialVielbeinTwo e₀ (Metric.ball 0 r) ∧
        IsRadialVielbeinThree e₀ (Metric.ball 0 r) := Iff.rfl

/-- Germ-at-`0` normal-coordinate metric condition: locally `C^∞`, symmetric, and satisfying
`x^μ g_{μν}(x) = x^ν` (`\eqref{nc}`) on some `Metric.ball 0 r` (`r > 0`). -/
def IsNormalCoordMetricGerm {d : ℕ} (g : Germ (𝓝 (0 : E d)) (Matrix (Fin d) (Fin d) ℝ)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ g₀ : E d → Matrix (Fin d) (Fin d) ℝ,
    g = (g₀ : Germ (𝓝 (0 : E d)) _) ∧ SmoothMatrixOn g₀ (Metric.ball 0 r) ∧
      (∀ x ∈ Metric.ball 0 r, (g₀ x)ᵀ = g₀ x) ∧
      (∀ x ∈ Metric.ball 0 r, Matrix.toEuclideanCLM (𝕜 := ℝ) (g₀ x) x = x)

theorem isNormalCoordMetricGerm_def {d : ℕ}
    (g : Germ (𝓝 (0 : E d)) (Matrix (Fin d) (Fin d) ℝ)) :
    IsNormalCoordMetricGerm g = (∃ r : ℝ, 0 < r ∧
      ∃ g₀ : E d → Matrix (Fin d) (Fin d) ℝ, g = (g₀ : Germ (𝓝 (0 : E d)) _) ∧
        SmoothMatrixOn g₀ (Metric.ball 0 r) ∧ (∀ x ∈ Metric.ball 0 r, (g₀ x)ᵀ = g₀ x) ∧
        (∀ x ∈ Metric.ball 0 r, Matrix.toEuclideanCLM (𝕜 := ℝ) (g₀ x) x = x)) := (rfl)

@[simp] theorem isNormalCoordMetricGerm_iff {d : ℕ}
    (g : Germ (𝓝 (0 : E d)) (Matrix (Fin d) (Fin d) ℝ)) :
    IsNormalCoordMetricGerm g ↔ ∃ r : ℝ, 0 < r ∧
      ∃ g₀ : E d → Matrix (Fin d) (Fin d) ℝ, g = (g₀ : Germ (𝓝 (0 : E d)) _) ∧
        SmoothMatrixOn g₀ (Metric.ball 0 r) ∧ (∀ x ∈ Metric.ball 0 r, (g₀ x)ᵀ = g₀ x) ∧
        (∀ x ∈ Metric.ball 0 r, Matrix.toEuclideanCLM (𝕜 := ℝ) (g₀ x) x = x) := Iff.rfl

end GermMapsAndPredicates

section GermEquivalences

private lemma radialVielbein_mono {d : ℕ} {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} {U V : Set (E d)}
    (hsub : U ⊆ V) (h1 : IsRadialVielbeinOne e V) (h2 : IsRadialVielbeinTwo e V)
    (h3 : IsRadialVielbeinThree e V) :
    IsRadialVielbeinOne e U ∧ IsRadialVielbeinTwo e U ∧ IsRadialVielbeinThree e U :=
  ⟨(isRadialVielbeinOne_iff _ _).mpr fun x hx ↦ (isRadialVielbeinOne_iff _ _).mp h1 x (hsub hx),
    (isRadialVielbeinTwo_iff _ _).mpr fun x hx ↦ (isRadialVielbeinTwo_iff _ _).mp h2 x (hsub hx),
    (isRadialVielbeinThree_iff _ _).mpr fun x hx ↦
      (isRadialVielbeinThree_iff _ _).mp h3 x (hsub hx)⟩

private lemma exists_invertible_ball_of_zero_id {d : ℕ} {e : E d → E d [⋀^Fin 1]→L[ℝ] E d}
    {r : ℝ} (hr : 0 < r) (he_cont : ContinuousAt e 0) (he0 : vielbeinCLM e 0 = .id ℝ (E d)) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ IsInvertibleVielbein e (Metric.ball 0 r') := by
  let L :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := E d) (F := E d) (0 : Fin 1)).symm.toContinuousLinearEquiv
  have hclm : ContinuousAt (vielbeinCLM e) 0 :=
    (show vielbeinCLM e = fun y ↦ L (e y) from funext fun y ↦ vielbeinCLM_def e y) ▸
      L.continuous.continuousAt.comp he_cont
  obtain ⟨r', hr', hb⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    (hclm.preimage_mem_nhds (Units.isOpen.mem_nhds (he0 ▸ isUnit_one)))
    (Metric.ball_mem_nhds 0 hr)
  exact ⟨min r r', lt_min hr hr', min_le_left r r', (isInvertibleVielbein_iff _ _).mpr
    fun x hx ↦ (hb (Metric.ball_subset_ball (min_le_right r r') hx)).1⟩

private lemma exists_vielbein_inv_ball {d : ℕ} {e₀ : E d → E d [⋀^Fin 1]→L[ℝ] E d} {r : ℝ}
    (hr : 0 < r) (hC : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) e₀ (Metric.ball 0 r))
    (h1 : IsRadialVielbeinOne e₀ (Metric.ball 0 r)) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ IsInvertibleVielbein e₀ (Metric.ball 0 r') :=
  have hmem := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
  exists_invertible_ball_of_zero_id hr (hC.continuousOn.continuousAt hmem) (vielbeinCLM_zero_eq_id
    (Metric.mem_ball_self hr) Metric.isOpen_ball ((hC.differentiableOn (by simp)).differentiableAt
      hmem) h1)

private lemma exists_spinConn_radial_ball {d : ℕ}
    {ω₀ : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} {r : ℝ} (hr : 0 < r)
    (hC : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω₀ (Metric.ball 0 r))
    (hsk : IsSkewAdjointForm ω₀ (Metric.ball 0 r))
    (hfs : IsFockSchwingerForm ω₀ (Metric.ball 0 r))
    (htor : IsTorsionlessWith ω₀ (vielbeinFromSpinConn ω₀) (Metric.ball 0 r)) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (vielbeinFromSpinConn ω₀) (Metric.ball 0 r') ∧
      IsRadialVielbeinOne (vielbeinFromSpinConn ω₀) (Metric.ball 0 r') ∧
      IsRadialVielbeinTwo (vielbeinFromSpinConn ω₀) (Metric.ball 0 r') ∧
      IsRadialVielbeinThree (vielbeinFromSpinConn ω₀) (Metric.ball 0 r') ∧
      EqOn (leviCivitaSpinConn (vielbeinFromSpinConn ω₀)) ω₀ (Metric.ball 0 r') := by
  have he_C := contDiffOn_vielbeinFromSpinConn (starConvex_ball_zero hr) Metric.isOpen_ball hC
  have he0 : vielbeinCLM (vielbeinFromSpinConn ω₀) 0 = .id ℝ (E d) := by
    ext v; rw [vielbeinCLM_apply, vielbeinFromSpinConn_zero]; rfl
  obtain ⟨r', hr', hr'r, hinv⟩ := exists_invertible_ball_of_zero_id hr
    (he_C.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))) he0
  have hsub : Metric.ball (0 : E d) r' ⊆ Metric.ball 0 r := Metric.ball_subset_ball hr'r
  have hprop := isRadialVielbeinThree_vielbeinFromSpinConn (starConvex_ball_zero (d := d) hr')
    Metric.isOpen_ball ((hC.mono hsub).of_le (by norm_num))
    ((isSkewAdjointForm_iff _ _).mpr fun x hx ↦ (isSkewAdjointForm_iff _ _).mp hsk x (hsub hx))
    ((isFockSchwingerForm_iff _ _).mpr fun x hx ↦
      (isFockSchwingerForm_iff _ _).mp hfs x (hsub hx))
    ((isTorsionlessWith_iff _ _ _).mpr fun x hx ↦
      (isTorsionlessWith_iff _ _ _).mp htor x (hsub hx)) hinv
  exact ⟨r', hr', hr'r, he_C.mono hsub, hprop.1, hprop.2.1, hprop.2.2.1, hprop.2.2.2⟩

private lemma eq_one_at_zero_of_mulVec_self {d : ℕ} {r : ℝ} (hr : 0 < r)
    {g : E d → Matrix (Fin d) (Fin d) ℝ} (hg : SmoothMatrixOn g (Metric.ball 0 r))
    (hnc : ∀ x ∈ Metric.ball 0 r, Matrix.toEuclideanCLM (𝕜 := ℝ) (g x) x = x) : g 0 = 1 := by
  have hg0 := ((smoothMatrixOn_def g _).mp hg).continuousOn.continuousAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  refine EquivLike.injective (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ))
    (map_one (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) ▸ ContinuousLinearMap.ext fun v ↦ ?_)
  have htend : Tendsto (fun t : ℝ ↦ t • v) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    ((continuousAt_id.smul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
      (congrArg 𝓝 (zero_smul ℝ v))
  have heq : (fun t : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g (t • v)) v) =ᶠ[𝓝[>] 0] fun _ ↦ v := by
    filter_upwards [self_mem_nhdsWithin, htend (Metric.ball_mem_nhds 0 hr)] with t htpos htU
    have htv := hnc (t • v) htU; rw [map_smul] at htv; exact (smul_right_inj htpos.ne').mp htv
  exact tendsto_nhds_unique (((ContinuousLinearMap.apply ℝ (E d) v).continuous.continuousAt.comp
    hg0).tendsto.comp htend) (tendsto_const_nhds.congr' heq.symm)

private lemma exists_posDef_ball_of_isNormalCoordMetric {d : ℕ} {r : ℝ} (hr : 0 < r)
    {g : E d → Matrix (Fin d) (Fin d) ℝ} (hg : SmoothMatrixOn g (Metric.ball 0 r))
    (hsym : ∀ x ∈ Metric.ball 0 r, (g x)ᵀ = g x)
    (hnc : ∀ x ∈ Metric.ball 0 r, Matrix.toEuclideanCLM (𝕜 := ℝ) (g x) x = x) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ IsNormalCoordMetric g (Metric.ball 0 r') := by
  have hg0 : g 0 = 1 := eq_one_at_zero_of_mulVec_self hr hg hnc
  have hg0c : ContinuousAt g 0 :=
    (show g = fun x ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (g x)) from funext fun x ↦
      ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm_apply_apply (g x)).symm) ▸
      (Matrix.continuous_toEuclideanCLM_symm (𝕜 := ℝ) (ι := Fin d)).continuousAt.comp
        (((smoothMatrixOn_def g _).mp hg).continuousOn.continuousAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))
  have hnhds : {x : E d | ∀ v : Fin d → ℝ, v ≠ 0 → 0 < star v ⬝ᵥ (g x *ᵥ v)} ∈ 𝓝 (0 : E d) := by
    simpa only [Set.preimage_ofPred_eq, RCLike.re_to_real] using hg0c.preimage_mem_nhds
      ((TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := Fin d) (𝕜 := ℝ)).mem_nhds
        (by rw [hg0]; intro v hv; simpa only [RCLike.re_to_real] using
          Matrix.PosDef.one.re_dotProduct_pos hv))
  obtain ⟨r', hr', hb⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds (Metric.ball_mem_nhds 0 hr))
  refine ⟨min r r', lt_min hr hr', min_le_left r r', (isNormalCoordMetric_iff _ _).mpr
    ⟨fun x hx ↦ Matrix.PosDef.of_dotProduct_mulVec_pos ?_
      (hb (Metric.ball_subset_ball (min_le_right r r') hx)).1,
      fun x hx ↦ hnc x (Metric.ball_subset_ball (min_le_left r r') hx)⟩⟩
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hsym x (Metric.ball_subset_ball (min_le_left r r') hx)

private abbrev CurvGerm (d : ℕ) := Germ (𝓝 (0 : E d)) (E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d))
private abbrev SpinGerm (d : ℕ) := Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d))
private abbrev VielGerm (d : ℕ) := Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] E d)
private abbrev MatGerm (d : ℕ) := Germ (𝓝 (0 : E d)) (Matrix (Fin d) (Fin d) ℝ)
private abbrev CurvGermSub (d : ℕ) := { R : CurvGerm d // IsCurvatureBianchiGerm R }
private abbrev SpinGermSub (d : ℕ) := { ω : SpinGerm d // IsSpinConnGaugeTorsionGerm ω }
private abbrev VielGermSub (d : ℕ) := { e : VielGerm d // IsRadialVielbeinGerm e }
private abbrev MatGermSub (d : ℕ) := { g : MatGerm d // IsNormalCoordMetricGerm g }

private lemma curvSpinConnGerm_toFun_mem {d : ℕ} {R : CurvGerm d}
    (hR : IsCurvatureBianchiGerm R) : IsSpinConnGaugeTorsionGerm (spinConnFromCurvGerm R) := by
  obtain ⟨r, hr, R₀, hR_eq, hC, hsk, hb2, hb1⟩ := hR; rw [hR_eq, spinConnFromCurvGerm_coe]
  have hs := starConvex_ball_zero (d := d) hr
  have hω_C := contDiffOn_spinConnFromCurv hs Metric.isOpen_ball hC
  have hω_fs := isFockSchwingerForm_spinConnFromCurv R₀ (Metric.ball 0 r)
  have hEq : EqOn (curvFromSpinConn (spinConnFromCurv R₀)) R₀ (Metric.ball 0 r) := fun y hy ↦
    curvFromSpinConn_spinConnFromCurv hs Metric.isOpen_ball (hC.of_le (by norm_num)) hb2 hy
  exact ⟨r, hr, spinConnFromCurv R₀, rfl, hω_C, isSkewAdjointForm_spinConnFromCurv hs hsk, hω_fs,
    (firstBianchiHolds_curvFromSpinConn_iff_isTorsionlessWith hs Metric.isOpen_ball
      (hω_C.of_le (by norm_num)) hω_fs).mp ((firstBianchiHolds_iff _ _).mpr fun x hx ↦ by
        rw [hEq hx, eqOn_vielbeinFromCurv_of_eqOn hs hEq hx]
        exact (firstBianchiHolds_iff R₀ (Metric.ball 0 r)).mp hb1 x hx)⟩

private lemma curvSpinConnGerm_invFun_mem {d : ℕ} {ω : SpinGerm d}
    (hω : IsSpinConnGaugeTorsionGerm ω) : IsCurvatureBianchiGerm (curvFromSpinConnGerm ω) := by
  obtain ⟨r, hr, ω₀, hω_eq, hC, hsk, hfs, htor⟩ := hω; rw [hω_eq, curvFromSpinConnGerm_coe]
  have hs := starConvex_ball_zero (d := d) hr
  exact ⟨r, hr, curvFromSpinConn ω₀, rfl, contDiffOn_curvFromSpinConn Metric.isOpen_ball hC,
    isSkewAdjointForm_curvFromSpinConn Metric.isOpen_ball hsk,
    secondBianchiHolds_curvFromSpinConn hs Metric.isOpen_ball (hC.of_le (by norm_num)) hfs,
    (firstBianchiHolds_curvFromSpinConn_iff_isTorsionlessWith hs Metric.isOpen_ball
      (hC.of_le (by norm_num)) hfs).mpr htor⟩

private lemma curvSpinConnGerm_left_inv {d : ℕ} (R : CurvGermSub d) :
    ⟨curvFromSpinConnGerm (spinConnFromCurvGerm R.1),
      curvSpinConnGerm_invFun_mem (curvSpinConnGerm_toFun_mem R.2)⟩ = R := Subtype.ext <| by
  dsimp only; obtain ⟨r, hr, R₀, hR_eq, hC, _, hb2, _⟩ := R.2
  rw [hR_eq, spinConnFromCurvGerm_coe, curvFromSpinConnGerm_coe]
  exact germ_coe_eq_of_ball hr fun x hx ↦ curvFromSpinConn_spinConnFromCurv
    (starConvex_ball_zero hr) Metric.isOpen_ball (hC.of_le (by norm_num)) hb2 hx

private lemma curvSpinConnGerm_right_inv {d : ℕ} (ω : SpinGermSub d) :
    ⟨spinConnFromCurvGerm (curvFromSpinConnGerm ω.1),
      curvSpinConnGerm_toFun_mem (curvSpinConnGerm_invFun_mem ω.2)⟩ = ω := Subtype.ext <| by
  dsimp only; obtain ⟨r, hr, ω₀, hω_eq, hC, _, hfs, _⟩ := ω.2
  rw [hω_eq, curvFromSpinConnGerm_coe, spinConnFromCurvGerm_coe]
  exact germ_coe_eq_of_ball hr fun x hx ↦ spinConnFromCurv_curvFromSpinConn
    (starConvex_ball_zero hr) Metric.isOpen_ball (hC.of_le (by norm_num)) hfs hx

/-- Local bijection on germs at `0` between curvature 2-forms satisfying
`\eqref{1st}`–`\eqref{2nd}` and Fock–Schwinger torsionless spin connections (Theorem 1). -/
def curvSpinConnGermEquiv {d : ℕ} :
    { R : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) // IsCurvatureBianchiGerm R } ≃
      { ω : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) //
          IsSpinConnGaugeTorsionGerm ω } where
  toFun R := ⟨spinConnFromCurvGerm R.1, curvSpinConnGerm_toFun_mem R.2⟩
  invFun ω := ⟨curvFromSpinConnGerm ω.1, curvSpinConnGerm_invFun_mem ω.2⟩
  left_inv := curvSpinConnGerm_left_inv
  right_inv := curvSpinConnGerm_right_inv

@[simp] theorem curvSpinConnGermEquiv_apply {d : ℕ}
    (R : { R : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) //
        IsCurvatureBianchiGerm R }) :
    (curvSpinConnGermEquiv R).1 = spinConnFromCurvGerm R.1 := (rfl)

@[simp] theorem curvSpinConnGermEquiv_symm_apply {d : ℕ}
    (ω : { ω : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) //
        IsSpinConnGaugeTorsionGerm ω }) :
    ((curvSpinConnGermEquiv).symm ω).1 = curvFromSpinConnGerm ω.1 := (rfl)

theorem curvSpinConnGermEquiv_apply_coe {d : ℕ} (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d))
    (hR : IsCurvatureBianchiGerm (R : Germ (𝓝 (0 : E d)) _)) :
    (curvSpinConnGermEquiv ⟨(R : Germ (𝓝 (0 : E d)) _), hR⟩).1 =
      (spinConnFromCurv R : Germ (𝓝 (0 : E d)) _) := spinConnFromCurvGerm_coe R

theorem curvSpinConnGermEquiv_symm_apply_coe {d : ℕ}
    (ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d))
    (hω : IsSpinConnGaugeTorsionGerm (ω : Germ (𝓝 (0 : E d)) _)) :
    ((curvSpinConnGermEquiv).symm ⟨(ω : Germ (𝓝 (0 : E d)) _), hω⟩).1 =
      (curvFromSpinConn ω : Germ (𝓝 (0 : E d)) _) := curvFromSpinConnGerm_coe ω

private lemma spinConnVielbeinGerm_toFun_mem {d : ℕ} {ω : SpinGerm d}
    (hω : IsSpinConnGaugeTorsionGerm ω) : IsRadialVielbeinGerm (vielbeinFromSpinConnGerm ω) := by
  obtain ⟨r, hr, ω₀, hω_eq, hC, hsk, hfs, htor⟩ := hω; rw [hω_eq, vielbeinFromSpinConnGerm_coe]
  obtain ⟨r', hr', _, he_C, h1, h2, h3, _⟩ := exists_spinConn_radial_ball hr hC hsk hfs htor
  exact ⟨r', hr', vielbeinFromSpinConn ω₀, rfl, he_C, h1, h2, h3⟩

private lemma spinConnVielbeinGerm_invFun_mem {d : ℕ} {e : VielGerm d}
    (he : IsRadialVielbeinGerm e) : IsSpinConnGaugeTorsionGerm (leviCivitaSpinConnGerm e) := by
  obtain ⟨r, hr, e₀, he_eq, hC, h1, h2, h3⟩ := he; rw [he_eq, leviCivitaSpinConnGerm_coe]
  obtain ⟨r', hr', hr'r, hinv⟩ := exists_vielbein_inv_ball hr hC h1
  have hsub : Metric.ball (0 : E d) r' ⊆ Metric.ball 0 r := Metric.ball_subset_ball hr'r
  have hC' := hC.mono hsub; have hC2' : ContDiffOn ℝ 2 e₀ _ := hC'.of_le (by norm_num)
  obtain ⟨h1', h2', h3'⟩ := radialVielbein_mono hsub h1 h2 h3
  have htor_e := isTorsionlessWith_leviCivitaSpinConn Metric.isOpen_ball
    (hC2'.differentiableOn (by norm_num)) hinv
  have hrec : EqOn (vielbeinFromSpinConn (leviCivitaSpinConn e₀)) e₀ (Metric.ball 0 r') :=
    fun x hx ↦ vielbeinFromSpinConn_leviCivitaSpinConn (starConvex_ball_zero (d := d) hr')
      Metric.isOpen_ball hC2' hinv h1' h2' h3' hx
  exact ⟨r', hr', leviCivitaSpinConn e₀, rfl, contDiffOn_leviCivitaSpinConn Metric.isOpen_ball hC'
    hinv, isSkewAdjointForm_leviCivitaSpinConn e₀ (Metric.ball 0 r'),
    (isFockSchwingerForm_leviCivitaSpinConn_iff Metric.isOpen_ball hC2' hinv h1' h2').mpr h3',
    (isTorsionlessWith_iff _ _ _).mpr fun x hx ↦ by
      rw [(eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 r', Metric.isOpen_ball.mem_nhds hx,
        hrec⟩).extDeriv_eq, hrec hx]; exact (isTorsionlessWith_iff _ _ _).mp htor_e x hx⟩

private lemma spinConnVielbeinGerm_left_inv {d : ℕ} (ω : SpinGermSub d) :
    ⟨leviCivitaSpinConnGerm (vielbeinFromSpinConnGerm ω.1),
      spinConnVielbeinGerm_invFun_mem (spinConnVielbeinGerm_toFun_mem ω.2)⟩ = ω :=
  Subtype.ext <| by
    dsimp only; obtain ⟨r, hr, ω₀, hω_eq, hC, hsk, hfs, htor⟩ := ω.2
    rw [hω_eq, vielbeinFromSpinConnGerm_coe, leviCivitaSpinConnGerm_coe]
    obtain ⟨r', hr', _, _, _, _, _, heq⟩ := exists_spinConn_radial_ball hr hC hsk hfs htor
    exact germ_coe_eq_of_ball hr' heq

private lemma spinConnVielbeinGerm_right_inv {d : ℕ} (e : VielGermSub d) :
    ⟨vielbeinFromSpinConnGerm (leviCivitaSpinConnGerm e.1),
      spinConnVielbeinGerm_toFun_mem (spinConnVielbeinGerm_invFun_mem e.2)⟩ = e :=
  Subtype.ext <| by
    dsimp only; obtain ⟨r, hr, e₀, he_eq, hC, h1, h2, h3⟩ := e.2
    rw [he_eq, leviCivitaSpinConnGerm_coe, vielbeinFromSpinConnGerm_coe]
    obtain ⟨r', hr', hr'r, hinv⟩ := exists_vielbein_inv_ball hr hC h1
    have hsub : Metric.ball (0 : E d) r' ⊆ Metric.ball 0 r := Metric.ball_subset_ball hr'r
    obtain ⟨h1', h2', h3'⟩ := radialVielbein_mono hsub h1 h2 h3
    exact germ_coe_eq_of_ball hr' fun x hx ↦ vielbeinFromSpinConn_leviCivitaSpinConn
      (starConvex_ball_zero hr') Metric.isOpen_ball ((hC.mono hsub).of_le (by norm_num)) hinv
      h1' h2' h3' hx

/-- Local bijection on germs at `0` between Fock–Schwinger torsionless spin connections and
radial vielbeins satisfying `\eqref{one}`–`\eqref{three}` (Theorem 2). -/
def spinConnVielbeinGermEquiv {d : ℕ} :
    { ω : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) //
        IsSpinConnGaugeTorsionGerm ω } ≃
      { e : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] E d) // IsRadialVielbeinGerm e } where
  toFun ω := ⟨vielbeinFromSpinConnGerm ω.1, spinConnVielbeinGerm_toFun_mem ω.2⟩
  invFun e := ⟨leviCivitaSpinConnGerm e.1, spinConnVielbeinGerm_invFun_mem e.2⟩
  left_inv := spinConnVielbeinGerm_left_inv
  right_inv := spinConnVielbeinGerm_right_inv

@[simp] theorem spinConnVielbeinGermEquiv_apply {d : ℕ}
    (ω : { ω : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) //
        IsSpinConnGaugeTorsionGerm ω }) :
    (spinConnVielbeinGermEquiv ω).1 = vielbeinFromSpinConnGerm ω.1 := (rfl)

@[simp] theorem spinConnVielbeinGermEquiv_symm_apply {d : ℕ}
    (e : { e : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] E d) // IsRadialVielbeinGerm e }) :
    ((spinConnVielbeinGermEquiv).symm e).1 = leviCivitaSpinConnGerm e.1 := (rfl)

theorem spinConnVielbeinGermEquiv_apply_coe {d : ℕ}
    (ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d))
    (hω : IsSpinConnGaugeTorsionGerm (ω : Germ (𝓝 (0 : E d)) _)) :
    (spinConnVielbeinGermEquiv ⟨(ω : Germ (𝓝 (0 : E d)) _), hω⟩).1 =
      (vielbeinFromSpinConn ω : Germ (𝓝 (0 : E d)) _) := vielbeinFromSpinConnGerm_coe ω

theorem spinConnVielbeinGermEquiv_symm_apply_coe {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d)
    (he : IsRadialVielbeinGerm (e : Germ (𝓝 (0 : E d)) _)) :
    ((spinConnVielbeinGermEquiv).symm ⟨(e : Germ (𝓝 (0 : E d)) _), he⟩).1 =
      (leviCivitaSpinConn e : Germ (𝓝 (0 : E d)) _) := leviCivitaSpinConnGerm_coe e

private lemma vielbeinMetricGerm_toFun_mem {d : ℕ} {e : VielGerm d}
    (he : IsRadialVielbeinGerm e) : IsNormalCoordMetricGerm (metricFromVielbeinGerm e) := by
  obtain ⟨r, hr, e₀, he_eq, hC, h1, h2, h3⟩ := he; rw [he_eq, metricFromVielbeinGerm_coe]
  obtain ⟨r', hr', hr'r, hinv⟩ := exists_vielbein_inv_ball hr hC h1
  have hsub : Metric.ball (0 : E d) r' ⊆ Metric.ball 0 r := Metric.ball_subset_ball hr'r
  obtain ⟨h1', h2', _⟩ := radialVielbein_mono hsub h1 h2 h3
  exact ⟨r', hr', metricFromVielbein e₀, rfl, smoothMatrixOn_metricFromVielbein (hC.mono hsub),
    fun _ _ ↦ by rw [metricFromVielbein_def, Matrix.transpose_mul, Matrix.transpose_transpose],
    ((isNormalCoordMetric_iff _ _).mp (isNormalCoordMetric_metricFromVielbein hinv h1' h2')).2⟩

private lemma vielbeinMetricGerm_invFun_mem {d : ℕ} {g : MatGerm d}
    (hg : IsNormalCoordMetricGerm g) : IsRadialVielbeinGerm (vielbeinFromMetricGerm g) := by
  obtain ⟨r, hr, g₀, hg_eq, hsm, hsym, hnc⟩ := hg; rw [hg_eq, vielbeinFromMetricGerm_coe]
  obtain ⟨r', hr', hr'r, hnc'⟩ := exists_posDef_ball_of_isNormalCoordMetric hr hsm hsym hnc
  have hs' := starConvex_ball_zero (d := d) hr'
  have hsm' := (smoothMatrixOn_def g₀ _).mpr
    (((smoothMatrixOn_def g₀ _).mp hsm).mono (Metric.ball_subset_ball hr'r))
  have hpos' := ((isNormalCoordMetric_iff _ _).mp hnc').1
  exact ⟨r', hr', vielbeinFromMetric g₀, rfl,
    contDiffOn_vielbeinFromMetric Metric.isOpen_ball hs' hsm' hpos',
    isRadialVielbeinOne_vielbeinFromMetric hs' Metric.isOpen_ball hsm' hnc',
    isRadialVielbeinTwo_vielbeinFromMetric hs' Metric.isOpen_ball hsm' hnc',
    isRadialVielbeinThree_vielbeinFromMetric hs' Metric.isOpen_ball hsm' hpos'⟩

private lemma vielbeinMetricGerm_left_inv {d : ℕ} (e : VielGermSub d) :
    ⟨vielbeinFromMetricGerm (metricFromVielbeinGerm e.1),
      vielbeinMetricGerm_invFun_mem (vielbeinMetricGerm_toFun_mem e.2)⟩ = e := Subtype.ext <| by
  dsimp only; obtain ⟨r, hr, e₀, he_eq, hC, h1, h2, h3⟩ := e.2
  rw [he_eq, metricFromVielbeinGerm_coe, vielbeinFromMetricGerm_coe]
  obtain ⟨r', hr', hr'r, hinv⟩ := exists_vielbein_inv_ball hr hC h1
  have hsub : Metric.ball (0 : E d) r' ⊆ Metric.ball 0 r := Metric.ball_subset_ball hr'r
  obtain ⟨h1', _, h3'⟩ := radialVielbein_mono hsub h1 h2 h3
  exact germ_coe_eq_of_ball hr' fun x hx ↦ vielbeinFromMetric_metricFromVielbein
    (starConvex_ball_zero hr') Metric.isOpen_ball (hC.mono hsub) hinv h1' h3' hx

private lemma vielbeinMetricGerm_right_inv {d : ℕ} (g : MatGermSub d) :
    ⟨metricFromVielbeinGerm (vielbeinFromMetricGerm g.1),
      vielbeinMetricGerm_toFun_mem (vielbeinMetricGerm_invFun_mem g.2)⟩ = g := Subtype.ext <| by
  dsimp only; obtain ⟨r, hr, g₀, hg_eq, hsm, hsym, hnc⟩ := g.2
  rw [hg_eq, vielbeinFromMetricGerm_coe, metricFromVielbeinGerm_coe]
  obtain ⟨r', hr', hr'r, hnc'⟩ := exists_posDef_ball_of_isNormalCoordMetric hr hsm hsym hnc
  have hsm' := (smoothMatrixOn_def g₀ _).mpr
    (((smoothMatrixOn_def g₀ _).mp hsm).mono (Metric.ball_subset_ball hr'r))
  exact germ_coe_eq_of_ball hr' fun x hx ↦ metricFromVielbein_vielbeinFromMetric
    Metric.isOpen_ball (starConvex_ball_zero hr') hsm'
    ((isNormalCoordMetric_iff _ _).mp hnc').1 hx

/-- Local bijection on germs at `0` between radial vielbeins satisfying
`\eqref{one}`–`\eqref{three}` and normal-coordinate metrics `\eqref{nc}` (Theorem 3). -/
def vielbeinMetricGermEquiv {d : ℕ} :
    { e : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] E d) // IsRadialVielbeinGerm e } ≃
      { g : Germ (𝓝 (0 : E d)) (Matrix (Fin d) (Fin d) ℝ) // IsNormalCoordMetricGerm g } where
  toFun e := ⟨metricFromVielbeinGerm e.1, vielbeinMetricGerm_toFun_mem e.2⟩
  invFun g := ⟨vielbeinFromMetricGerm g.1, vielbeinMetricGerm_invFun_mem g.2⟩
  left_inv := vielbeinMetricGerm_left_inv
  right_inv := vielbeinMetricGerm_right_inv

@[simp] theorem vielbeinMetricGermEquiv_apply {d : ℕ}
    (e : { e : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 1]→L[ℝ] E d) // IsRadialVielbeinGerm e }) :
    (vielbeinMetricGermEquiv e).1 = metricFromVielbeinGerm e.1 := (rfl)

@[simp] theorem vielbeinMetricGermEquiv_symm_apply {d : ℕ}
    (g : { g : Germ (𝓝 (0 : E d)) (Matrix (Fin d) (Fin d) ℝ) // IsNormalCoordMetricGerm g }) :
    ((vielbeinMetricGermEquiv).symm g).1 = vielbeinFromMetricGerm g.1 := (rfl)

theorem vielbeinMetricGermEquiv_apply_coe {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d)
    (he : IsRadialVielbeinGerm (e : Germ (𝓝 (0 : E d)) _)) :
    (vielbeinMetricGermEquiv ⟨(e : Germ (𝓝 (0 : E d)) _), he⟩).1 =
      (metricFromVielbein e : Germ (𝓝 (0 : E d)) _) := metricFromVielbeinGerm_coe e

theorem vielbeinMetricGermEquiv_symm_apply_coe {d : ℕ} (g : E d → Matrix (Fin d) (Fin d) ℝ)
    (hg : IsNormalCoordMetricGerm (g : Germ (𝓝 (0 : E d)) _)) :
    ((vielbeinMetricGermEquiv).symm ⟨(g : Germ (𝓝 (0 : E d)) _), hg⟩).1 =
      (vielbeinFromMetric g : Germ (𝓝 (0 : E d)) _) := vielbeinFromMetricGerm_coe g

/-- Local Main Theorem on germs at `0`: `C^∞` skew-adjoint curvature germs
satisfying `\eqref{1st}`–`\eqref{2nd}` biject with `C^∞` symmetric normal-coordinate metric
germs (`\eqref{nc}`), without invertibility or positive-definiteness assumptions. -/
def curvMetricGermEquiv {d : ℕ} :
    { R : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) // IsCurvatureBianchiGerm R } ≃
      { g : Germ (𝓝 (0 : E d)) (Matrix (Fin d) (Fin d) ℝ) // IsNormalCoordMetricGerm g } :=
  curvSpinConnGermEquiv.trans (spinConnVielbeinGermEquiv.trans vielbeinMetricGermEquiv)

@[simp] theorem curvMetricGermEquiv_apply {d : ℕ}
    (R : { R : Germ (𝓝 (0 : E d)) (E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) //
        IsCurvatureBianchiGerm R }) :
    (curvMetricGermEquiv R).1 = metricFromVielbeinGerm (vielbeinFromCurvGerm R.1) := by
  obtain ⟨r, hr, R₀, hR_eq, hC, _, _, _⟩ := R.2
  change metricFromVielbeinGerm (vielbeinFromSpinConnGerm (spinConnFromCurvGerm R.1)) = _
  rw [hR_eq, spinConnFromCurvGerm_coe, vielbeinFromSpinConnGerm_coe, vielbeinFromCurvGerm_coe]
  exact congrArg metricFromVielbeinGerm (germ_coe_eq_of_ball hr fun x hx ↦
    vielbeinFromSpinConn_spinConnFromCurv (starConvex_ball_zero hr) hC.continuousOn hx)

@[simp] theorem curvMetricGermEquiv_symm_apply {d : ℕ}
    (g : { g : Germ (𝓝 (0 : E d)) (Matrix (Fin d) (Fin d) ℝ) // IsNormalCoordMetricGerm g }) :
    ((curvMetricGermEquiv).symm g).1 =
      curvFromSpinConnGerm (leviCivitaSpinConnGerm (vielbeinFromMetricGerm g.1)) := (rfl)

theorem curvMetricGermEquiv_apply_coe {d : ℕ} (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d))
    (hR : IsCurvatureBianchiGerm (R : Germ (𝓝 (0 : E d)) _)) :
    (curvMetricGermEquiv ⟨(R : Germ (𝓝 (0 : E d)) _), hR⟩).1 =
      (metricFromVielbein (vielbeinFromCurv R) : Germ (𝓝 (0 : E d)) _) := by
  simp only [curvMetricGermEquiv_apply, vielbeinFromCurvGerm_coe, metricFromVielbeinGerm_coe]

theorem curvMetricGermEquiv_symm_apply_coe {d : ℕ} (g : E d → Matrix (Fin d) (Fin d) ℝ)
    (hg : IsNormalCoordMetricGerm (g : Germ (𝓝 (0 : E d)) _)) :
    ((curvMetricGermEquiv).symm ⟨(g : Germ (𝓝 (0 : E d)) _), hg⟩).1 =
      (curvFromSpinConn (leviCivitaSpinConn (vielbeinFromMetric g)) : Germ (𝓝 (0 : E d)) _) := by
  simp only [curvMetricGermEquiv_symm_apply, vielbeinFromMetricGerm_coe,
    leviCivitaSpinConnGerm_coe, curvFromSpinConnGerm_coe]

end GermEquivalences

section FlatWitness

/-- Zero (flat) curvature 2-form on `E d`. -/
def flatCurv (d : ℕ) : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d) := 0

theorem flatCurv_def (d : ℕ) :
    flatCurv d = (0 : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) := (rfl)

@[simp] theorem flatCurv_apply (d : ℕ) (x : E d) : flatCurv d x = 0 := (rfl)

/-- Zero (flat) spin connection 1-form on `E d`. -/
def flatSpinConn (d : ℕ) : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d) := 0

theorem flatSpinConn_def (d : ℕ) :
    flatSpinConn d = (0 : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) := (rfl)

@[simp] theorem flatSpinConn_apply (d : ℕ) (x : E d) : flatSpinConn d x = 0 := (rfl)

/-- Constant identity vielbein 1-form `e^a = dx^a` on `E d`. -/
def flatVielbein (d : ℕ) : E d → E d [⋀^Fin 1]→L[ℝ] E d :=
  fun _ ↦ ofSubsingleton ℝ (E d) (E d) 0 (.id ℝ (E d))

theorem flatVielbein_def (d : ℕ) :
    flatVielbein d = fun _ ↦ ofSubsingleton ℝ (E d) (E d) 0 (.id ℝ (E d)) := (rfl)

@[simp] theorem flatVielbein_apply (d : ℕ) (x : E d) (v : Fin 1 → E d) :
    flatVielbein d x v = v 0 := (rfl)

/-- Constant flat Euclidean metric `g = I` on `E d`. -/
def flatMetric (d : ℕ) : E d → Matrix (Fin d) (Fin d) ℝ := fun _ ↦ 1

theorem flatMetric_def (d : ℕ) :
    flatMetric d = fun _ : E d ↦ (1 : Matrix (Fin d) (Fin d) ℝ) := (rfl)

@[simp] theorem flatMetric_apply (d : ℕ) (x : E d) : flatMetric d x = 1 := (rfl)

theorem spinConnFromCurv_flatCurv (d : ℕ) : spinConnFromCurv (flatCurv d) = flatSpinConn d := by
  funext x; rw [spinConnFromCurv_apply]; simp

theorem vielbeinFromCurv_flatCurv (d : ℕ) : vielbeinFromCurv (flatCurv d) = flatVielbein d := by
  funext x; ext v; simp [vielbeinFromCurv_def, vielbeinOfCLM_apply]

theorem vielbeinFromSpinConn_flatSpinConn (d : ℕ) :
    vielbeinFromSpinConn (flatSpinConn d) = flatVielbein d := by
  funext x; ext v; simp [vielbeinFromSpinConn_def, vielbeinOfCLM_apply]

theorem metricFromVielbein_flatVielbein (d : ℕ) :
    metricFromVielbein (flatVielbein d) = flatMetric d := by
  funext x; have hmat : vielbeinMatrix (flatVielbein d) x = 1 := by
    ext a μ; simp [vielbeinMatrix_apply, flatVielbein_apply, EuclideanSpace.basisFun_apply,
      Matrix.one_apply]
  rw [metricFromVielbein_def, hmat, Matrix.transpose_one, mul_one, flatMetric_apply]

private lemma flatCurvUniv_mem (d : ℕ) :
    CurvInvPred Set.univ (fun x : ↥(Set.univ : Set (E d)) ↦ flatCurv d x.1) := by
  dsimp only [CurvInvPred]; rw [extend_univ_eq (flatCurv d), flatCurv_def]
  refine ⟨contDiffOn_const, (isSkewAdjointForm_iff _ _).mpr fun _ _ _ ↦ by simp,
    (secondBianchiHolds_iff _ _).mpr fun x _ ↦ ?_,
    (firstBianchiHolds_iff _ _).mpr fun _ _ ↦ by rw [Pi.zero_apply, pairedWedge_zero_left],
    (isInvertibleVielbein_iff _ _).mpr fun x _ ↦ ?_⟩
  · rw [← flatCurv_def d, spinConnFromCurv_flatCurv, flatSpinConn_apply, algBracketWedge_zero_left,
      add_zero, flatCurv_def, show (0 : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) = fun _ ↦ 0
      from rfl, extDeriv_const, Pi.zero_apply]
  · exact (show vielbeinCLM (vielbeinFromCurv
        (0 : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d))) x = 1 from by
      ext v; rw [vielbeinCLM_apply, ← flatCurv_def d, vielbeinFromCurv_flatCurv,
        flatVielbein_apply]; rfl) ▸ isUnit_one

/-- Domain element for `flatCurv d` on `Set.univ`. -/
def flatCurvUniv (d : ℕ) :
    { R : ↥(Set.univ : Set (E d)) → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d) //
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val R 0) Set.univ ∧
          IsSkewAdjointForm (Function.extend Subtype.val R 0) Set.univ ∧
          secondBianchiHolds Set.univ (Function.extend Subtype.val R 0) ∧
          firstBianchiHolds (Function.extend Subtype.val R 0) Set.univ ∧
          IsInvertibleVielbein (vielbeinFromCurv (Function.extend Subtype.val R 0)) Set.univ } :=
  ⟨fun x ↦ flatCurv d x.1, flatCurvUniv_mem d⟩

private lemma flatMetricUniv_mem (d : ℕ) :
    MetricDomPred Set.univ (fun x : ↥(Set.univ : Set (E d)) ↦ flatMetric d x.1) := by
  dsimp only [MetricDomPred]; rw [extend_univ_eq (flatMetric d), flatMetric_def]
  exact ⟨(smoothMatrixOn_def _ _).mpr contDiffOn_const,
    (isNormalCoordMetric_iff _ _).mpr ⟨fun _ _ ↦ Matrix.PosDef.one, fun _ _ ↦ by simp⟩⟩

/-- Codomain element for `flatMetric d` on `Set.univ`. -/
def flatMetricUniv (d : ℕ) :
    { g : ↥(Set.univ : Set (E d)) → Matrix (Fin d) (Fin d) ℝ //
        SmoothMatrixOn (Function.extend Subtype.val g 0) Set.univ ∧
          IsNormalCoordMetric (Function.extend Subtype.val g 0) Set.univ } :=
  ⟨fun x ↦ flatMetric d x.1, flatMetricUniv_mem d⟩

/-- Forward evaluation of `curvMetricEquivOn` on the flat Euclidean witness. -/
theorem curvMetricEquivOn_flatCurvUniv (d : ℕ) :
    curvMetricEquivOn (convex_univ.starConvex (mem_univ (0 : E d))) isOpen_univ (flatCurvUniv d) =
      flatMetricUniv d := Subtype.ext <| funext fun _ ↦ by
  rw [curvMetricEquivOn_apply, show (flatCurvUniv d).1 = fun y ↦ flatCurv d y.1 from rfl,
    extend_univ_eq (flatCurv d), vielbeinFromCurv_flatCurv, metricFromVielbein_flatVielbein]; rfl

/-- Inverse evaluation of `curvMetricEquivOn` on the flat Euclidean witness. -/
theorem curvMetricEquivOn_symm_flatMetricUniv (d : ℕ) :
    (curvMetricEquivOn (convex_univ.starConvex (mem_univ (0 : E d))) isOpen_univ).symm
        (flatMetricUniv d) = flatCurvUniv d :=
  (Equiv.symm_apply_eq _).mpr (curvMetricEquivOn_flatCurvUniv d).symm

end FlatWitness

section CurvedWitness

/-- Non-flat polynomial normal-coordinate metric on `E 2`:
`g_{ij}(x) = δ_{ij} + (‖x‖^2 δ_{ij} - x_i x_j)`. -/
def curvedMetric (x : E 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + Matrix.of fun i j ↦ ‖x‖ ^ 2 * (if i = j then 1 else 0) - x i * x j

theorem curvedMetric_def (x : E 2) : curvedMetric x =
    1 + Matrix.of fun i j ↦ ‖x‖ ^ 2 * (if i = j then 1 else 0) - x i * x j := (rfl)

@[simp] theorem curvedMetric_apply (x : E 2) (i j : Fin 2) : curvedMetric x i j =
    (if i = j then 1 else 0) + (‖x‖ ^ 2 * (if i = j then 1 else 0) - x i * x j) := by
  rw [curvedMetric_def, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]

/-- `curvedMetric` is `C^∞` on `E 2`. -/
theorem smoothMatrixOn_curvedMetric : SmoothMatrixOn curvedMetric Set.univ := by
  rw [smoothMatrixOn_iff_entrywise]; intro μ ν
  rw [show (fun x : E 2 ↦ curvedMetric x μ ν) = fun x ↦ (if μ = ν then (1 : ℝ) else 0) +
      (‖x‖ ^ 2 * (if μ = ν then (1 : ℝ) else 0) -
        EuclideanSpace.proj (𝕜 := ℝ) μ x * EuclideanSpace.proj (𝕜 := ℝ) ν x) from
      funext fun x ↦ by rw [curvedMetric_apply]; rfl]
  exact (contDiff_const.add (((contDiff_norm_sq ℝ).mul contDiff_const).sub
    ((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.mul
      (EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff))).contDiffOn

private lemma curvedMetric_norm_sq_eq (x : E 2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- `curvedMetric` is positive definite and satisfies `\eqref{nc}` globally on `E 2`. -/
theorem isNormalCoordMetric_curvedMetric : IsNormalCoordMetric curvedMetric Set.univ := by
  rw [isNormalCoordMetric_iff_components]; refine ⟨fun x _ ↦ ?_, fun x _ ν ↦ ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; rw [Matrix.transpose_apply, curvedMetric_apply, curvedMetric_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm, mul_comm]
    · have hdot : star v ⬝ᵥ (curvedMetric x *ᵥ v) =
          (v 0 ^ 2 + v 1 ^ 2) + (x 1 * v 0 - x 0 * v 1) ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, curvedMetric_apply,
          curvedMetric_norm_sq_eq]; norm_num; ring
      have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by_contra fun h ↦ by
        push Not at h; exact hv (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
      rw [hdot]; rcases hv01 with h0 | h1 <;>
        [have := sq_pos_of_ne_zero h0; have := sq_pos_of_ne_zero h1] <;> positivity
  · simp only [Fin.sum_univ_two, curvedMetric_apply, curvedMetric_norm_sq_eq]
    fin_cases ν <;> norm_num <;> ring

/-- `curvedMetric` is non-flat: at `(1, 0)`, its `(1, 1)` entry equals `2 ≠ 1`. -/
theorem curvedMetric_ne_one : curvedMetric (WithLp.toLp 2 ![1, 0]) ≠ 1 := fun h ↦ by
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
  rw [curvedMetric_apply, curvedMetric_norm_sq_eq,
    show (WithLp.toLp 2 ![1, 0] : E 2) 0 = 1 from rfl,
    show (WithLp.toLp 2 ![1, 0] : E 2) 1 = 0 from rfl, Matrix.one_apply] at h11
  norm_num at h11

/-- `curvedMetric` is not equal to the constant flat metric `fun _ ↦ 1`. -/
theorem curvedMetric_ne_flat : curvedMetric ≠ flatMetric 2 := fun h ↦
  curvedMetric_ne_one (congrFun h (WithLp.toLp 2 ![1, 0]))

private lemma curvedMetricUniv_mem :
    MetricDomPred Set.univ (fun x : ↥(Set.univ : Set (E 2)) ↦ curvedMetric x.1) := by
  dsimp only [MetricDomPred]; rw [extend_univ_eq curvedMetric]
  exact ⟨smoothMatrixOn_curvedMetric, isNormalCoordMetric_curvedMetric⟩

/-- Codomain element for `curvedMetric` on `Set.univ`. -/
def curvedMetricUniv :
    { g : ↥(Set.univ : Set (E 2)) → Matrix (Fin 2) (Fin 2) ℝ //
        SmoothMatrixOn (Function.extend Subtype.val g 0) Set.univ ∧
          IsNormalCoordMetric (Function.extend Subtype.val g 0) Set.univ } :=
  ⟨fun x ↦ curvedMetric x.1, curvedMetricUniv_mem⟩

/-- The curvature corresponding to `curvedMetric` under `curvMetricEquivOn` is nonzero. -/
theorem curvedMetric_curv_ne_zero :
    ((curvMetricEquivOn (convex_univ.starConvex (mem_univ (0 : E 2))) isOpen_univ).symm
        curvedMetricUniv).1 ≠ 0 := fun h0 ↦ by
  have h1 := (Equiv.symm_apply_eq _).mp (Subtype.ext h0 :
    (curvMetricEquivOn (convex_univ.starConvex (mem_univ (0 : E 2))) isOpen_univ).symm
      curvedMetricUniv = flatCurvUniv 2)
  rw [curvMetricEquivOn_flatCurvUniv] at h1
  exact curvedMetric_ne_one (congrArg (fun g ↦ g.1 ⟨WithLp.toLp 2 ![1, 0], mem_univ _⟩) h1)

/-- Pointwise curvature form `R(ω(e(curvedMetric)))` is nonzero on `E 2`. -/
theorem curvFromSpinConn_curvedMetric_ne_zero :
    curvFromSpinConn (leviCivitaSpinConn (vielbeinFromMetric curvedMetric)) ≠ 0 := fun h0 ↦ by
  apply curvedMetric_curv_ne_zero; ext x v y a
  rw [curvMetricEquivOn_symm_apply,
    show curvedMetricUniv.1 = fun y : ↥(Set.univ : Set (E 2)) ↦ curvedMetric y.1 from rfl,
    extend_univ_eq curvedMetric, h0]; rfl

end CurvedWitness

section YangMillsWitness

private abbrev EndC2 := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)

/-- Elementary rank-1 complex endomorphism `e_a ⊗ (e_b)^*` on `EuclideanSpace ℂ (Fin 2)`. -/
def endoRankOne (a b : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℂ) b).smulRight (EuclideanSpace.basisFun (Fin 2) ℂ a)

theorem endoRankOne_def (a b : Fin 2) : endoRankOne a b =
    (EuclideanSpace.proj (𝕜 := ℂ) b).smulRight (EuclideanSpace.basisFun (Fin 2) ℂ a) := (rfl)

@[simp] theorem endoRankOne_apply (a b : Fin 2) (u : EuclideanSpace ℂ (Fin 2)) :
    endoRankOne a b u = u b • EuclideanSpace.basisFun (Fin 2) ℂ a := (rfl)

/-- Non-abelian `End(ℂ^2)`-valued Fock–Schwinger 1-form on `E 3`:
`A(x)(v) = (x₀ v₁ - x₁ v₀) E₁₂ + (x₀ v₂ - x₂ v₀) E₂₁`. -/
def ymWitnessConn (x : E 3) :
    E 3 [⋀^Fin 1]→L[ℝ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  ofSubsingleton ℝ (E 3) _ 0
    (((x 0 • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (endoRankOne 0 1)) -
       (x 1 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (endoRankOne 0 1))) +
     ((x 0 • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (endoRankOne 1 0)) -
       (x 2 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (endoRankOne 1 0))))

theorem ymWitnessConn_def : ymWitnessConn = fun x ↦ ofSubsingleton ℝ (E 3) _ 0
    (((x 0 • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (endoRankOne 0 1)) -
       (x 1 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (endoRankOne 0 1))) +
     ((x 0 • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (endoRankOne 1 0)) -
       (x 2 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (endoRankOne 1 0)))) := (rfl)

@[simp] theorem ymWitnessConn_apply (x : E 3) (v : Fin 1 → E 3) :
    ymWitnessConn x v = (x 0 * (v 0) 1 - x 1 * (v 0) 0) • endoRankOne 0 1 +
      (x 0 * (v 0) 2 - x 2 * (v 0) 0) • endoRankOne 1 0 := by
  rw [ymWitnessConn_def]; simp only [ofSubsingleton_apply_apply, _root_.add_apply,
    _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, smul_smul, ← sub_smul]

private def ymBasisForm (i : Fin 3) (a b : Fin 2) : E 3 [⋀^Fin 1]→L[ℝ] EndC2 :=
  ofSubsingleton ℝ (E 3) _ 0 ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (endoRankOne a b))

private lemma ymWitnessConn_eq_linComb (x : E 3) :
    ymWitnessConn x = (x 0 • ymBasisForm 1 0 1 - x 1 • ymBasisForm 0 0 1) +
      (x 0 • ymBasisForm 2 1 0 - x 2 • ymBasisForm 0 1 0) := by
  ext v; simp only [ymWitnessConn_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, ymBasisForm,
    ofSubsingleton_apply_apply, ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj,
    smul_smul, ← sub_smul]

private lemma contDiff_lin_comb_fin3 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c₁ c₂ c₃ c₄ : G) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : E 3 ↦
      (x 0 • c₁ - x 1 • c₂) + (x 0 • c₃ - x 2 • c₄) :=
  let sm (i : Fin 3) (c : G) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : E 3 ↦ x i • c :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.smul contDiff_const
  ((sm 0 c₁).sub (sm 1 c₂)).add ((sm 0 c₃).sub (sm 2 c₄))

/-- `ymWitnessConn` is `C^∞` on `E 3`. -/
theorem contDiff_ymWitnessConn : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ymWitnessConn :=
  (show ymWitnessConn = fun x : E 3 ↦ (x 0 • ymBasisForm 1 0 1 - x 1 • ymBasisForm 0 0 1) +
      (x 0 • ymBasisForm 2 1 0 - x 2 • ymBasisForm 0 1 0) from
    funext ymWitnessConn_eq_linComb) ▸ contDiff_lin_comb_fin3 _ _ _ _

/-- `ymWitnessConn` satisfies the Fock–Schwinger gauge `\eqref{gc}` globally on `E 3`. -/
theorem isFockSchwinger_ymWitnessConn : IsFockSchwinger ymWitnessConn Set.univ := by
  rw [isFockSchwinger_one_iff]; intro x _; rw [ymWitnessConn_apply]
  simp only [Matrix.cons_val_zero, mul_comm (x 1) (x 0), mul_comm (x 2) (x 0), sub_self,
    zero_smul, add_zero]

/-- `ymWitnessConn` is nonzero on `E 3`. -/
theorem ymWitnessConn_ne_zero : ymWitnessConn ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun α ↦ α (EuclideanSpace.basisFun (Fin 3) ℝ 0)
    ![EuclideanSpace.basisFun (Fin 3) ℝ 1] (EuclideanSpace.basisFun (Fin 2) ℂ 1) 0) h0
  rw [ymWitnessConn_apply] at h; simp [EuclideanSpace.basisFun_apply] at h

private lemma endoRankOne_commutator_apply_zero :
    (endoRankOne 0 1 * endoRankOne 1 0 - endoRankOne 1 0 * endoRankOne 0 1)
        (EuclideanSpace.basisFun (Fin 2) ℂ 0) 0 = 1 := by simp [EuclideanSpace.basisFun_apply]

private lemma ymWitnessConn_eval_basis_01 : ymWitnessConn (EuclideanSpace.basisFun (Fin 3) ℝ 0)
    ![EuclideanSpace.basisFun (Fin 3) ℝ 1] = endoRankOne 0 1 := by
  rw [ymWitnessConn_apply]; simp [EuclideanSpace.basisFun_apply]

private lemma ymWitnessConn_eval_basis_02 : ymWitnessConn (EuclideanSpace.basisFun (Fin 3) ℝ 0)
    ![EuclideanSpace.basisFun (Fin 3) ℝ 2] = endoRankOne 1 0 := by
  rw [ymWitnessConn_apply]; simp [EuclideanSpace.basisFun_apply]

/-- At `x₀ = e₀`, `[ymWitnessConn x₀ ∧ ymWitnessConn x₀] ≠ 0`. -/
theorem algBracketWedge_ymWitnessConn_ne_zero :
    algBracketWedge (ymWitnessConn (EuclideanSpace.basisFun (Fin 3) ℝ 0))
        (ymWitnessConn (EuclideanSpace.basisFun (Fin 3) ℝ 0)) ≠ 0 := fun h0 ↦ by
  let e₁ := EuclideanSpace.basisFun (Fin 3) ℝ 1; let e₂ := EuclideanSpace.basisFun (Fin 3) ℝ 2
  have hev := congrArg (fun β ↦ β ![e₁, e₂] (EuclideanSpace.basisFun (Fin 2) ℂ 0) 0) h0
  rw [algBracketWedge_self_of_odd _ (by decide), ContinuousAlternatingMap.smul_apply,
    wedgeMul_apply_one_one, ymWitnessConn_eval_basis_01, ymWitnessConn_eval_basis_02,
    FunLike.coe_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
    endoRankOne_commutator_apply_zero] at hev
  simp only [coe_zero, Pi.zero_apply, zero_apply, WithLp.ofLp_zero] at hev; norm_num at hev

/-- For `g = 1`, the Yang–Mills field strength of `ymWitnessConn` is nonzero on `E 3`. -/
theorem ymFieldStrength_ymWitnessConn_ne_zero :
    ymFieldStrength ((Complex.I * (1 : ℝ)) •
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ymWitnessConn ≠ 0 := by
  let e₀ := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let e₁ := EuclideanSpace.basisFun (Fin 3) ℝ 1; let e₂ := EuclideanSpace.basisFun (Fin 3) ℝ 2
  intro h0
  have hev := congrArg (fun β ↦ β e₀ ![e₁, e₂] (EuclideanSpace.basisFun (Fin 2) ℂ 0) 0) h0
  have hd : extDeriv ymWitnessConn e₀ ![e₁, e₂] = 0 := by
    rw [extDeriv_apply_pair_of_differentiableAt
        (contDiff_ymWitnessConn.differentiable (by norm_num) e₀),
      show (fun y ↦ ymWitnessConn y (fun _ ↦ e₂)) =
        fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) y) • endoRankOne 1 0 from
          funext fun y ↦ by rw [ymWitnessConn_apply]; simp [e₂, EuclideanSpace.basisFun_apply],
      show (fun y ↦ ymWitnessConn y (fun _ ↦ e₁)) =
        fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) y) • endoRankOne 0 1 from
          funext fun y ↦ by rw [ymWitnessConn_apply]; simp [e₁, EuclideanSpace.basisFun_apply],
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.smul_const (endoRankOne 1 0)).fderiv,
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.smul_const (endoRankOne 0 1)).fderiv]
    simp [e₁, e₂, EuclideanSpace.basisFun_apply]
  rw [ymFieldStrength_complex (1 : ℝ) ymWitnessConn e₀, ContinuousAlternatingMap.add_apply, hd,
    zero_add, ContinuousAlternatingMap.smul_apply, algBracketWedge_self_of_odd _ (by decide),
    ContinuousAlternatingMap.smul_apply, wedgeMul_apply_one_one,
    ymWitnessConn_eval_basis_01, ymWitnessConn_eval_basis_02] at hev
  simp only [FunLike.coe_smul, Pi.smul_apply, WithLp.ofLp_smul, endoRankOne_commutator_apply_zero,
    smul_eq_mul, mul_one, Pi.zero_apply, coe_zero, zero_apply, WithLp.ofLp_zero,
    Complex.ofReal_one, Complex.real_smul] at hev
  have hI : Complex.I / 2 * ((2 : ℝ) : ℂ) = Complex.I := by norm_num
  rw [hI] at hev; exact Complex.I_ne_zero hev

private lemma ymWitnessUniv_mem :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val
      (fun x : ↥(Set.univ : Set (E 3)) ↦ ymWitnessConn x.1) 0) Set.univ ∧
      IsFockSchwinger (Function.extend Subtype.val
        (fun x : ↥(Set.univ : Set (E 3)) ↦ ymWitnessConn x.1) 0) Set.univ :=
  (extend_univ_eq ymWitnessConn).symm ▸
    ⟨contDiff_ymWitnessConn.contDiffOn, isFockSchwinger_ymWitnessConn⟩

/-- Domain element for `ymWitnessConn` on `Set.univ` for `durandMendelEuclidEndoEquiv 2 1`. -/
def ymWitnessUniv :
    { α : ↥(Set.univ : Set (E 3)) → E 3 [⋀^Fin 1]→L[ℝ]
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) //
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val α 0) Set.univ ∧
          IsFockSchwinger (Function.extend Subtype.val α 0) Set.univ } :=
  ⟨fun x ↦ ymWitnessConn x.1, ymWitnessUniv_mem⟩

/-- Non-abelian Yang–Mills Bianchi and Durand–Mendel round-trip witness
(`E 3`, `n = 2`, `g = 1`). -/
theorem ymBianchiHolds_ymFieldStrength_ymWitnessConn :
    ymBianchiHolds ((Complex.I * (1 : ℝ)) •
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      Set.univ
      (ymFieldStrength ((Complex.I * (1 : ℝ)) •
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ymWitnessConn) ∧
    (durandMendelEuclidEndoEquiv 2 (1 : ℝ) (convex_univ.starConvex (mem_univ (0 : E 3)))
      isOpen_univ).symm
        (durandMendelEuclidEndoEquiv 2 (1 : ℝ) (convex_univ.starConvex (mem_univ (0 : E 3)))
          isOpen_univ ymWitnessUniv) = ymWitnessUniv := by
  let hs : StarConvex ℝ (0 : E 3) Set.univ := convex_univ.starConvex (mem_univ (0 : E 3))
  let eqv := durandMendelEuclidEndoEquiv 2 (1 : ℝ) hs isOpen_univ
  have hF := (eqv ymWitnessUniv).2.2
  rw [show Function.extend Subtype.val (eqv ymWitnessUniv).1 0 = ymFieldStrength
      ((Complex.I * (1 : ℝ)) • (1 : EndC2)) ymWitnessConn from funext fun x ↦ by
    rw [extend_val_apply _ (mem_univ x), durandMendelEuclidEndoEquiv_apply,
      show ymWitnessUniv.1 = fun y : ↥(Set.univ : Set (E 3)) ↦ ymWitnessConn y.1 from rfl,
      extend_univ_eq ymWitnessConn]] at hF
  exact ⟨hF, eqv.left_inv ymWitnessUniv⟩

end YangMillsWitness

end Papers.arxiv_2309_09391
