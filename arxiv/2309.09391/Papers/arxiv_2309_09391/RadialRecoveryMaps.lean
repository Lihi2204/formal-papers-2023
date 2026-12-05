module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praveen Dennis Xavier, "Towards a dual
   formulation of quantum gravity via metric-curvature bijections", arXiv:2309.09391 (v1),
   https://arxiv.org/abs/2309.09391v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09391.SpinConnDefs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Radial Recovery Maps for Curvature, Spin Connections, and Vielbeins

Formalizes the curvature map `\eqref{c}` and the radial reconstruction maps `\eqref{rm}`,
`\eqref{ewc}`, and `\eqref{lrm}` from Sections 4.1–4.3 of `arXiv:2309.09391v1`, together with
their smoothness, skew-adjointness,
Fock–Schwinger gauge, radial Lie derivative, and algebraic gauge identities `\eqref{one}`–
`\eqref{two}`.

## Main declarations

* `Papers.arxiv_2309_09391.curvFromSpinConn`: curvature 2-form `R(ω) = dω + ω ∧ ω` (`\eqref{c}`).
* `Papers.arxiv_2309_09391.spinConnFromCurv`: radial spin connection `ω(R) = K₀ R` (`\eqref{rm}`).
* `Papers.arxiv_2309_09391.vielbeinFromSpinConn`: radial vielbein from `ω` (`\eqref{ewc}`).
* `Papers.arxiv_2309_09391.vielbeinFromCurv`: radial vielbein from `R` (`\eqref{lrm}`).
* `Papers.arxiv_2309_09391.vielbeinFromSpinConn_spinConnFromCurv`: compatibility of radial
  recovery maps (`vielbeinFromSpinConn (spinConnFromCurv R) x = vielbeinFromCurv R x`).
* `Papers.arxiv_2309_09391.lieDerivForm_id_vielbeinFromSpinConn_eq`: radial Lie derivative
  `L_{\mathfrak r} e(ω) = dx + x^b ω_b`.

## Source correspondence

* `main.tex` (`arXiv:2309.09391v1`), Sections 4.1–4.3
  (eqs. `\eqref{c}`, `\eqref{rm}`, `\eqref{ewc}`, `\eqref{lrm}`, `\eqref{one}`, `\eqref{two}`,
  `\eqref{cs}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_09391

open ContinuousAlternatingMap Filter MeasureTheory Set TauCeti
open scoped RealInnerProductSpace Topology unitInterval

section RadialRecoveryMaps

private noncomputable def adjointCLM (d : ℕ) : (E d →L[ℝ] E d) →L[ℝ] (E d →L[ℝ] E d) where
  toFun T := T.adjoint
  map_add' := map_add _
  map_smul' c T := by simp
  cont := ContinuousLinearMap.adjoint.continuous

@[simp]
private lemma adjointCLM_apply {d : ℕ} (T : E d →L[ℝ] E d) : adjointCLM d T = T.adjoint := (rfl)

private lemma inner_self_eq_zero_of_adjoint_eq_neg {d : ℕ} {T : E d →L[ℝ] E d}
    (hsk : T.adjoint = -T) (x : E d) : ⟪T x, x⟫ = 0 := by
  have hid : ⟪T x, x⟫ = -⟪T x, x⟫ := by
    calc ⟪T x, x⟫ = ⟪x, T.adjoint x⟫ := (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪x, (-T) x⟫ := by rw [hsk]
      _ = -⟪T x, x⟫ := by rw [_root_.neg_apply, inner_neg_right, real_inner_comm]
  linarith

private def rayDomain {d : ℕ} (U : Set (E d)) : Set (E d × ℝ) :=
  {p : E d × ℝ | p.2 • p.1 ∈ U}

private lemma isOpen_rayDomain {d : ℕ} {U : Set (E d)} (hUo : IsOpen U) :
    IsOpen (rayDomain U) :=
  hUo.preimage (continuous_snd.smul continuous_fst)

private lemma prod_Icc_subset_rayDomain {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) :
    U ×ˢ Icc (0 : ℝ) 1 ⊆ rayDomain U :=
  fun _ hp ↦ mem_starConvex_ray hs hp.1 hp.2

private lemma contDiffOn_comp_rayDomain {d : ℕ} {n : ℕ∞} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (E d)} {α : E d → F}
    (hα : ContDiffOn ℝ n α U) :
    ContDiffOn ℝ n (fun p : E d × ℝ ↦ α (p.2 • p.1)) (rayDomain U) :=
  hα.comp (contDiff_snd.smul contDiff_fst).contDiffOn fun _ hp ↦ hp

/-- The curvature 2-form `R(ω) = dω + ω ∧ ω` (`\eqref{c}`). -/
def curvFromSpinConn {d : ℕ} (ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) (x : E d) :
    E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d) :=
  extDeriv ω x + wedgeMul (ω x) (ω x)

theorem curvFromSpinConn_def {d : ℕ} (ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d))
    (x : E d) :
    curvFromSpinConn ω x = extDeriv ω x + wedgeMul (ω x) (ω x) :=
  (rfl)

theorem contDiffOn_curvFromSpinConn {d : ℕ} {U : Set (E d)} (hUo : IsOpen U)
    {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)}
    (hω : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω U) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (curvFromSpinConn ω) U := by
  have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (extDeriv ω) U := contDiffOn_extDeriv hUo hω
  have h2 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x ↦ wedgeMul (ω x) (ω x)) U := by
    simp_rw [wedgeMul_def]
    exact contDiffOn_const.pairedWedge hω hω
  exact h1.add h2

theorem isSkewAdjointForm_curvFromSpinConn {d : ℕ} {U : Set (E d)} (hUo : IsOpen U)
    {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} (hskew : IsSkewAdjointForm ω U) :
    IsSkewAdjointForm (curvFromSpinConn ω) U := by
  rw [isSkewAdjointForm_iff]
  intro x hx v
  have hsk := (isSkewAdjointForm_iff ω U).mp hskew
  have hd := (isSkewAdjointForm_iff (extDeriv ω) U).mp
    (isSkewAdjointForm_extDeriv hUo hskew) x hx v
  have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  have hw : (wedgeMul (ω x) (ω x) v).adjoint = -wedgeMul (ω x) (ω x) v := by
    rw [hv, wedgeMul_apply_one_one, map_sub]
    change (ω x ![v 0] ∘L ω x ![v 1]).adjoint - (ω x ![v 1] ∘L ω x ![v 0]).adjoint =
      -(ω x ![v 0] ∘L ω x ![v 1] - ω x ![v 1] ∘L ω x ![v 0])
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      hsk x hx ![v 0], hsk x hx ![v 1]]
    ext u
    simp [sub_eq_add_neg, add_comm]
  rw [curvFromSpinConn_def, ContinuousAlternatingMap.add_apply, map_add, hd, hw, neg_add]

/-- The radial spin-connection recovery map `ω(R) = K₀ R` (`\eqref{rm}`). -/
def spinConnFromCurv {d : ℕ} (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) :
    E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d) :=
  poincareHomotopy (0 : E d) R

theorem spinConnFromCurv_def {d : ℕ} (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) :
    spinConnFromCurv R = poincareHomotopy (0 : E d) R :=
  (rfl)

@[simp]
theorem spinConnFromCurv_zero {d : ℕ} (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) :
    spinConnFromCurv R 0 = 0 :=
  poincareHomotopy_self 0 R

theorem spinConnFromCurv_apply {d : ℕ} (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d))
    (x : E d) :
    spinConnFromCurv R x = ∫ t in (0 : ℝ)..1, t • (R (t • x)).curryLeft x := by
  simp [spinConnFromCurv_def, poincareHomotopy_apply, AffineMap.lineMap_apply_module']

theorem isFockSchwingerForm_spinConnFromCurv {d : ℕ}
    (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) (U : Set (E d)) :
    IsFockSchwingerForm (spinConnFromCurv R) U :=
  (isFockSchwingerForm_iff (spinConnFromCurv R) U).mpr fun x _ ↦
    curryLeft_poincareHomotopy_zero R x

theorem contDiffOn_spinConnFromCurv {d : ℕ} {U : Set (E d)} (hs : StarConvex ℝ (0 : E d) U)
    (hUo : IsOpen U) {n : ℕ∞} {R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)}
    (hR : ContDiffOn ℝ n R U) :
    ContDiffOn ℝ n (spinConnFromCurv R) U :=
  hs.contDiffOn_poincareHomotopy hUo hR

theorem isSkewAdjointForm_spinConnFromCurv {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) {R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)}
    (hskew : IsSkewAdjointForm R U) :
    IsSkewAdjointForm (spinConnFromCurv R) U := by
  rw [isSkewAdjointForm_iff]
  have hsk := (isSkewAdjointForm_iff R U).mp hskew
  intro x hx v
  rw [spinConnFromCurv_apply]
  by_cases hint : IntervalIntegrable (fun t : ℝ ↦ t • (R (t • x)).curryLeft x) volume 0 1
  · let L : (E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) →L[ℝ] (E d →L[ℝ] E d) :=
      ContinuousAlternatingMap.apply ℝ (E d) (E d →L[ℝ] E d) v
    let S : (E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) →L[ℝ] (E d →L[ℝ] E d) :=
      (adjointCLM d + ContinuousLinearMap.id ℝ (E d →L[ℝ] E d)).comp L
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm S hint
    have h0 : ∀ t ∈ uIcc (0 : ℝ) 1, S (t • (R (t • x)).curryLeft x) = 0 := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hmem : t • x ∈ U := mem_starConvex_ray hs hx ht
      have hv1 : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
      simp only [S, L, ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.apply_apply,
        _root_.add_apply, adjointCLM_apply, ContinuousLinearMap.id_apply,
        ContinuousAlternatingMap.smul_apply]
      rw [hv1, ContinuousAlternatingMap.curryLeft_apply_apply,
        ← adjointCLM_apply, map_smul, adjointCLM_apply, hsk (t • x) hmem]
      simp
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero] at hcomm
    have hS : ((∫ t in (0 : ℝ)..1, t • (R (t • x)).curryLeft x) v).adjoint +
        (∫ t in (0 : ℝ)..1, t • (R (t • x)).curryLeft x) v = 0 := hcomm.symm
    exact add_eq_zero_iff_eq_neg.mp hS
  · rw [intervalIntegral.integral_undef hint]
    simp

/-- The linear operator `v ↦ ω(![v]) x` induced by a spin-connection 1-form at `x`. -/
def evalSpinConnCLM (d : ℕ) :
    (E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) →L[ℝ] E d →L[ℝ] (E d →L[ℝ] E d) :=
  ((ContinuousLinearMap.flipₗᵢ ℝ (E d) (E d) (E d)).toContinuousLinearEquiv
    |>.toContinuousLinearMap).comp
    ((ofSubsingletonLIE (𝕜 := ℝ) (E := E d) (F := E d →L[ℝ] E d) (0 : Fin 1)).symm
      |>.toContinuousLinearEquiv.toContinuousLinearMap)

theorem evalSpinConnCLM_def (d : ℕ) :
    evalSpinConnCLM d =
      ((ContinuousLinearMap.flipₗᵢ ℝ (E d) (E d) (E d)).toContinuousLinearEquiv
        |>.toContinuousLinearMap).comp
        ((ofSubsingletonLIE (𝕜 := ℝ) (E := E d) (F := E d →L[ℝ] E d) (0 : Fin 1)).symm
          |>.toContinuousLinearEquiv.toContinuousLinearMap) :=
  (rfl)

@[simp]
theorem evalSpinConnCLM_apply {d : ℕ} (ω : E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) (x v : E d) :
    evalSpinConnCLM d ω x v = ω ![v] x := by
  simp only [evalSpinConnCLM_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearMap.coe_flipₗᵢ]
  change (ofSubsingleton ℝ (E d) (E d →L[ℝ] E d) (0 : Fin 1)).symm ω v x = ω ![v] x
  rw [ofSubsingleton_symm_apply_apply]
  congr 2; ext i; fin_cases i; rfl

/-- The radial vielbein recovery map from a spin connection (`\eqref{ewc}`). -/
def vielbeinFromSpinConn {d : ℕ} (ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) (x : E d) :
    E d [⋀^Fin 1]→L[ℝ] E d :=
  vielbeinOfCLM (fun y ↦ ContinuousLinearMap.id ℝ (E d) +
    ∫ t in (0 : ℝ)..1, t • evalSpinConnCLM d (ω (t • y)) y) x

theorem vielbeinFromSpinConn_def {d : ℕ} (ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d))
    (x : E d) :
    vielbeinFromSpinConn ω x =
      vielbeinOfCLM (fun y ↦ ContinuousLinearMap.id ℝ (E d) +
        ∫ t in (0 : ℝ)..1, t • evalSpinConnCLM d (ω (t • y)) y) x :=
  (rfl)

@[simp]
theorem vielbeinFromSpinConn_zero {d : ℕ} (ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) :
    vielbeinFromSpinConn ω 0 = ofSubsingleton ℝ (E d) (E d) 0 (.id ℝ (E d)) := by
  simp [vielbeinFromSpinConn_def, vielbeinOfCLM_def]

theorem vielbeinFromSpinConn_apply {d : ℕ} {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)}
    {x : E d} (hint : IntervalIntegrable (fun t : ℝ ↦ t • evalSpinConnCLM d (ω (t • x)) x)
      volume 0 1) (v : E d) :
    vielbeinFromSpinConn ω x ![v] = v + ∫ t in (0 : ℝ)..1, t • (ω (t • x) ![v] x) := by
  simp only [vielbeinFromSpinConn_def, vielbeinOfCLM_apply, Matrix.cons_val_zero,
    _root_.add_apply, ContinuousLinearMap.id_apply]
  rw [ContinuousLinearMap.intervalIntegral_apply hint v]
  simp only [_root_.smul_apply, evalSpinConnCLM_apply]

theorem contDiffOn_vielbeinFromSpinConn {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U) {n : ℕ∞}
    {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} (hω : ContDiffOn ℝ n ω U) :
    ContDiffOn ℝ n (vielbeinFromSpinConn ω) U := by
  have hF : ContDiffOn ℝ n
      (fun p : E d × ℝ ↦ p.2 • evalSpinConnCLM d (ω (p.2 • p.1)) p.1) (rayDomain U) :=
    contDiffOn_snd.smul
      (((evalSpinConnCLM d).contDiff.comp_contDiffOn (contDiffOn_comp_rayDomain hω)).clm_apply
        contDiffOn_fst)
  exact contDiffOn_vielbeinOfCLM
    (contDiffOn_const.add
      (contDiffOn_intervalIntegral_unit (isOpen_rayDomain hUo) (prod_Icc_subset_rayDomain hs) hF))

/-- The linear operator `v ↦ R ![x, v] x` induced by a curvature 2-form at `x`. -/
def evalCurvAt (d : ℕ) (R : E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) (x : E d) : E d →L[ℝ] E d :=
  (ContinuousLinearMap.flipₗᵢ ℝ (E d) (E d) (E d)).toContinuousLinearEquiv.toContinuousLinearMap
    (flatL ℝ (E d) (E d →L[ℝ] E d) R x) x

theorem evalCurvAt_def (d : ℕ) (R : E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) (x : E d) :
    evalCurvAt d R x =
      (ContinuousLinearMap.flipₗᵢ ℝ (E d) (E d) (E d)).toContinuousLinearEquiv.toContinuousLinearMap
        (flatL ℝ (E d) (E d →L[ℝ] E d) R x) x :=
  (rfl)

@[simp]
theorem evalCurvAt_apply {d : ℕ} (R : E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) (x v : E d) :
    evalCurvAt d R x v = R ![x, v] x := by
  simp [evalCurvAt_def, flatL_apply_apply]

/-- The radial vielbein recovery map directly from the curvature 2-form (`\eqref{lrm}`). -/
def vielbeinFromCurv {d : ℕ} (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) (x : E d) :
    E d [⋀^Fin 1]→L[ℝ] E d :=
  vielbeinOfCLM (fun y ↦ ContinuousLinearMap.id ℝ (E d) +
    ∫ t in (0 : ℝ)..1, (t * (1 - t)) • evalCurvAt d (R (t • y)) y) x

theorem vielbeinFromCurv_def {d : ℕ} (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d))
    (x : E d) :
    vielbeinFromCurv R x =
      vielbeinOfCLM (fun y ↦ ContinuousLinearMap.id ℝ (E d) +
        ∫ t in (0 : ℝ)..1, (t * (1 - t)) • evalCurvAt d (R (t • y)) y) x :=
  (rfl)

@[simp]
theorem vielbeinFromCurv_zero {d : ℕ} (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) :
    vielbeinFromCurv R 0 = ofSubsingleton ℝ (E d) (E d) 0 (.id ℝ (E d)) := by
  have hzero : evalCurvAt d (R 0) 0 = 0 := by ext v; simp
  simp [vielbeinFromCurv_def, vielbeinOfCLM_def, hzero]

theorem vielbeinFromCurv_apply {d : ℕ} {R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)}
    {x : E d} (hint : IntervalIntegrable
      (fun t : ℝ ↦ (t * (1 - t)) • evalCurvAt d (R (t • x)) x) volume 0 1)
    (v : E d) :
    vielbeinFromCurv R x ![v] =
      v + ∫ t in (0 : ℝ)..1, (t * (1 - t)) • (R (t • x) ![x, v] x) := by
  simp only [vielbeinFromCurv_def, vielbeinOfCLM_apply, Matrix.cons_val_zero,
    _root_.add_apply, ContinuousLinearMap.id_apply]
  rw [ContinuousLinearMap.intervalIntegral_apply hint v]
  simp only [_root_.smul_apply, evalCurvAt_apply]

theorem contDiffOn_vielbeinFromCurv {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U) {n : ℕ∞}
    {R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)} (hR : ContDiffOn ℝ n R U) :
    ContDiffOn ℝ n (vielbeinFromCurv R) U := by
  have hF : ContDiffOn ℝ n
      (fun p : E d × ℝ ↦ (p.2 * (1 - p.2)) • evalCurvAt d (R (p.2 • p.1)) p.1)
      (rayDomain U) := by
    have hflat : ContDiffOn ℝ n
        (fun p : E d × ℝ ↦ flatL ℝ (E d) (E d →L[ℝ] E d) (R (p.2 • p.1)) p.1)
        (rayDomain U) :=
      ((flatL ℝ (E d) (E d →L[ℝ] E d)).contDiff.comp_contDiffOn
        (contDiffOn_comp_rayDomain hR)).clm_apply contDiffOn_fst
    let flipL :=
      (ContinuousLinearMap.flipₗᵢ ℝ (E d) (E d) (E d)).toContinuousLinearEquiv.toContinuousLinearMap
    have hev : ContDiffOn ℝ n
        (fun p : E d × ℝ ↦ evalCurvAt d (R (p.2 • p.1)) p.1) (rayDomain U) :=
      ((flipL.contDiff.comp_contDiffOn hflat).clm_apply contDiffOn_fst).congr fun _ _ ↦ rfl
    exact (contDiffOn_snd.mul (contDiffOn_const.sub contDiffOn_snd)).smul hev
  exact contDiffOn_vielbeinOfCLM
    (contDiffOn_const.add
      (contDiffOn_intervalIntegral_unit (isOpen_rayDomain hUo) (prod_Icc_subset_rayDomain hs) hF))

/-- Compatibility of radial recovery maps (`main.tex:455-461`):
`vielbeinFromSpinConn (spinConnFromCurv R) x = vielbeinFromCurv R x` for `x ∈ U`. -/
theorem vielbeinFromSpinConn_spinConnFromCurv {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) {R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)}
    (hR : ContinuousOn R U) {x : E d} (hx : x ∈ U) :
    vielbeinFromSpinConn (spinConnFromCurv R) x = vielbeinFromCurv R x := by
  let f : ℝ → (E d →L[ℝ] E d) := fun u ↦ evalCurvAt d (R (u • x)) x
  have hmaps : MapsTo (fun u : ℝ ↦ u • x) (Icc 0 1) U :=
    fun u hu ↦ mem_starConvex_ray hs hx hu
  have hf : ContinuousOn f (Icc 0 1) := by
    have hR' := hR.comp (continuous_id.smul continuous_const).continuousOn hmaps
    have hx_c : ContinuousOn (fun _ : ℝ ↦ x) (Icc 0 1) := continuousOn_const
    have h1 := ((flatL ℝ (E d) (E d →L[ℝ] E d)).continuous.comp_continuousOn hR').clm_apply hx_c
    let flipL :=
      (ContinuousLinearMap.flipₗᵢ ℝ (E d) (E d) (E d)).toContinuousLinearEquiv.toContinuousLinearMap
    exact ((flipL.continuous.comp_continuousOn h1).clm_apply hx_c).congr fun _ _ ↦ rfl
  have hinner : ∀ t ∈ uIcc (0 : ℝ) 1,
      evalSpinConnCLM d (spinConnFromCurv R (t • x)) x =
        ∫ s in (0 : ℝ)..1, (s * t) • f (s * t) := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    rw [spinConnFromCurv_apply]
    have hcont_s : ContinuousOn (fun s : ℝ ↦ s • (R (s • (t • x))).curryLeft (t • x))
        (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      have hmaps_st : MapsTo (fun s : ℝ ↦ s • (t • x)) (Icc 0 1) U := fun s hs' ↦ by
        dsimp only; rw [smul_smul]
        exact hmaps ⟨mul_nonneg hs'.1 ht.1, (mul_le_of_le_one_left ht.1 hs'.2).trans ht.2⟩
      let cL := (curryLeftLI (𝕜 := ℝ) (E := E d) (F := E d →L[ℝ] E d)
        (n := 1)).toContinuousLinearMap
      exact continuousOn_id.smul
        ((cL.continuous.comp_continuousOn (hR.comp
          (continuous_id.smul continuous_const).continuousOn hmaps_st)).clm_apply
            (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ t • x) (Icc 0 1)))
    let L : (E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) →L[ℝ] (E d →L[ℝ] E d) :=
      (evalSpinConnCLM d).flip x
    change L (∫ s in (0 : ℝ)..1, s • (R (s • (t • x))).curryLeft (t • x)) = _
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm L hcont_s.intervalIntegrable]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ext v
    simp only [L, ContinuousLinearMap.flip_apply, evalSpinConnCLM_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
      _root_.smul_apply]
    have hcons : Matrix.vecCons (t • x) ![v] =
        Function.update ![x, v] (0 : Fin 2) (t • (![x, v] 0)) := by
      ext i; fin_cases i <;> rfl
    have hupd : Function.update ![x, v] (0 : Fin 2) (![x, v] 0) = ![x, v] :=
      Function.update_eq_self _ _
    rw [smul_smul, hcons, (R ((s * t) • x)).map_update_smul, hupd]
    simp only [_root_.smul_apply, f, evalCurvAt_apply, smul_smul, mul_comm s t]
  have hdouble :
      (∫ t in (0 : ℝ)..1, t • evalSpinConnCLM d (spinConnFromCurv R (t • x)) x) =
        ∫ u in (0 : ℝ)..1, (u * (1 - u)) • f u := by
    calc (∫ t in (0 : ℝ)..1, t • evalSpinConnCLM d (spinConnFromCurv R (t • x)) x)
        = ∫ t in (0 : ℝ)..1, t • ∫ s in (0 : ℝ)..1, (s * t) • f (s * t) :=
          intervalIntegral.integral_congr fun t ht ↦ by rw [hinner t ht]
      _ = ∫ u in (0 : ℝ)..1, (u * (1 - u)) • f u := radialDoubleIntegral_eq hf
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv, vielbeinFromSpinConn_def, vielbeinFromCurv_def, vielbeinOfCLM_apply, vielbeinOfCLM_apply]
  have h := congrArg (fun T : E d →L[ℝ] E d ↦ T (v 0)) (congrArg (.id ℝ (E d) + ·) hdouble)
  simpa only [Matrix.cons_val_zero] using h

/-- Radial Lie derivative of `vielbeinFromSpinConn ω` (`\eqref{ewc}`):
`L_{\mathfrak r} e(ω) = dx + x^b ω_b`. -/
theorem lieDerivForm_id_vielbeinFromSpinConn_eq {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} (hω : ContDiffOn ℝ (1 : ℕ∞) ω U)
    {x : E d} (hx : x ∈ U) :
    lieDerivForm (id : E d → E d) (vielbeinFromSpinConn ω) x =
      vielbeinOfCLM (fun y ↦ ContinuousLinearMap.id ℝ (E d) + evalSpinConnCLM d (ω y) y) x := by
  let F : E d × ℝ → (E d →L[ℝ] E d) := fun p ↦ p.2 • evalSpinConnCLM d (ω (p.2 • p.1)) p.1
  have hF : ContDiffOn ℝ (1 : ℕ∞) F (rayDomain U) :=
    contDiffOn_snd.smul
      (((evalSpinConnCLM d).contDiff.comp_contDiffOn (contDiffOn_comp_rayDomain hω)).clm_apply
        contDiffOn_fst)
  let T : E d → (E d →L[ℝ] E d) := fun y ↦ ∫ t in (0 : ℝ)..1, F (y, t)
  have hT_cont : ContDiffOn ℝ (1 : ℕ∞) T U :=
    contDiffOn_intervalIntegral_unit (isOpen_rayDomain hUo) (prod_Icc_subset_rayDomain hs) hF
  have hT_diff : DifferentiableAt ℝ T x :=
    (hT_cont.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hx)
  have hray_open : IsOpen {r : ℝ | r • x ∈ U} :=
    hUo.preimage (continuous_id.smul continuous_const)
  obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hray_open 1 (by simpa using hx)
  have hray_Icc : ∀ r ∈ Icc (0 : ℝ) (1 + δ / 2), r • x ∈ U := fun r hr ↦ by
    rcases le_or_gt r 1 with hr1 | hr1
    · exact mem_starConvex_ray hs hx ⟨hr.1, hr1⟩
    · exact hδball
        (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hr1)]; linarith [hr.2])
  let g : ℝ → (E d →L[ℝ] E d) := fun u ↦ u • evalSpinConnCLM d (ω (u • x)) x
  have hg_cont : ContinuousOn g (Icc 0 (1 + δ / 2)) := by
    have hωc : ContinuousOn (fun u : ℝ ↦ ω (u • x)) (Icc 0 (1 + δ / 2)) :=
      hω.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hray_Icc
    exact continuousOn_id.smul
      (((evalSpinConnCLM d).continuous.comp_continuousOn hωc).clm_apply continuousOn_const)
  have hev : (fun r : ℝ ↦ r • T (r • x)) =ᶠ[𝓝 (1 : ℝ)] fun r ↦ ∫ u in (0 : ℝ)..r, g u := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 1 (half_pos hδpos)) fun r _ ↦ ?_
    dsimp only
    have hsub := intervalIntegral.smul_integral_comp_mul_right (f := g) (a := (0 : ℝ)) (b := 1) r
    simp only [zero_mul, one_mul] at hsub
    rw [← hsub]
    dsimp only [T, F]
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [g, map_smul, smul_smul]
  have hsmul : HasDerivAt (fun r : ℝ ↦ r • x) x (1 : ℝ) := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hTd : HasFDerivAt T (fderiv ℝ T x) ((1 : ℝ) • x) := by
    rw [one_smul]; exact hT_diff.hasFDerivAt
  have hLHS := (hasDerivAt_id' (1 : ℝ)).smul (hTd.comp_hasDerivAt (1 : ℝ) hsmul)
  have hRHS : HasDerivAt (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, g u) (g 1) 1 := by
    have hI : IntervalIntegrable g volume 0 1 :=
      (hg_cont.mono (Icc_subset_Icc le_rfl (by linarith [hδpos]))).intervalIntegrable_of_Icc
        zero_le_one
    have hmem : Icc (0 : ℝ) (1 + δ / 2) ∈ 𝓝 (1 : ℝ) :=
      Icc_mem_nhds zero_lt_one (by linarith)
    have hsm : StronglyMeasurableAtFilter g (𝓝 (1 : ℝ)) volume :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        (hg_cont.aestronglyMeasurable measurableSet_Icc) hmem
    exact intervalIntegral.integral_hasDerivAt_right hI hsm (hg_cont.continuousAt hmem)
  have hsumT : fderiv ℝ T x x + T x = evalSpinConnCLM d (ω x) x := by
    have heq := (hRHS.congr_of_eventuallyEq hev).unique hLHS
    simpa only [g, one_smul, Function.comp_apply, add_comm] using heq.symm
  let L := (ofSubsingletonLIE (𝕜 := ℝ) (E := E d) (F := E d)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hve : vielbeinFromSpinConn ω = fun y ↦ L (.id ℝ (E d) + T y) := by
    funext y
    rw [vielbeinFromSpinConn_def, vielbeinOfCLM_def]
    rfl
  have hfderiv : fderiv ℝ (vielbeinFromSpinConn ω) x x = L (fderiv ℝ T x x) := by
    have h1 : HasFDerivAt (fun y ↦ ContinuousLinearMap.id ℝ (E d) + T y) (fderiv ℝ T x) x := by
      convert (hasFDerivAt_const (.id ℝ (E d)) x).add hT_diff.hasFDerivAt using 1
      simp
    have h2 := (L.hasFDerivAt.comp x h1).fderiv
    rw [hve]
    exact congrArg (fun D : E d →L[ℝ] _ ↦ D x) h2
  rw [lieDerivForm_id_eq, one_smul, hfderiv, hve, vielbeinOfCLM_def]
  change L (fderiv ℝ T x x) + L (ContinuousLinearMap.id ℝ (E d) + T x) =
    L (ContinuousLinearMap.id ℝ (E d) + evalSpinConnCLM d (ω x) x)
  rw [← map_add, add_comm (fderiv ℝ T x x), add_assoc, add_comm (T x), hsumT]

/-- Pointwise evaluation of the radial Lie derivative of `vielbeinFromSpinConn ω`. -/
theorem lieDerivForm_id_vielbeinFromSpinConn {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} (hω : ContDiffOn ℝ (1 : ℕ∞) ω U)
    {x : E d} (hx : x ∈ U) (v : E d) :
    (lieDerivForm (id : E d → E d) (vielbeinFromSpinConn ω) x) ![v] = v + ω x ![v] x := by
  rw [lieDerivForm_id_vielbeinFromSpinConn_eq hs hUo hω hx]
  simp

/-- Gauge condition `\eqref{one}` (`x^μ e^a_μ(x) = x^a`) for `vielbeinFromSpinConn ω`. -/
theorem vielbeinFromSpinConn_curryLeft {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)}
    (hfs : IsFockSchwingerForm ω U) {x : E d} (hx : x ∈ U) :
    vielbeinFromSpinConn ω x ![x] = x := by
  have hfs' := (isFockSchwingerForm_iff ω U).mp hfs
  simp only [vielbeinFromSpinConn_def, vielbeinOfCLM_apply, Matrix.cons_val_zero,
    _root_.add_apply, ContinuousLinearMap.id_apply]
  suffices h : (∫ t in (0 : ℝ)..1, t • evalSpinConnCLM d (ω (t • x)) x) x = 0 by
    rw [h, add_zero]
  by_cases hint : IntervalIntegrable
      (fun t : ℝ ↦ t • evalSpinConnCLM d (ω (t • x)) x) volume 0 1
  · rw [ContinuousLinearMap.intervalIntegral_apply hint x]
    have h0 : ∀ t ∈ uIcc (0 : ℝ) 1,
        (t • evalSpinConnCLM d (ω (t • x)) x) x = 0 := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hmem : t • x ∈ U := mem_starConvex_ray hs hx ht
      have hvec : Matrix.vecCons (t • x) (0 : Fin 0 → E d) = ![t • x] :=
        funext fun i ↦ by fin_cases i; rfl
      have hcur : ω (t • x) ![t • x] = 0 := by
        have h := congrArg (fun β ↦ β 0) (hfs' (t • x) hmem)
        rwa [ContinuousAlternatingMap.curryLeft_apply_apply, hvec] at h
      have hlin : t • ω (t • x) ![x] = ω (t • x) ![t • x] := by
        have h1 : ![t • x] = Function.update ![x] (0 : Fin 1) (t • (![x] 0)) := by
          ext i; fin_cases i; rfl
        have h2 : Function.update ![x] (0 : Fin 1) (![x] 0) = ![x] :=
          Function.update_eq_self _ _
        rw [h1, (ω (t • x)).map_update_smul, h2]
      rw [_root_.smul_apply, evalSpinConnCLM_apply, ← _root_.smul_apply, hlin, hcur, zero_apply]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  · rw [intervalIntegral.integral_undef hint, zero_apply]

/-- Gauge condition `\eqref{two}` (`x^a e^a_μ(x) = x^μ`) for `vielbeinFromSpinConn ω`. -/
theorem vielbeinFromSpinConn_adjoint_apply {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)}
    (hskew : IsSkewAdjointForm ω U) {x : E d} (hx : x ∈ U) :
    (vielbeinCLM (vielbeinFromSpinConn ω) x).adjoint x = x := by
  have hve : vielbeinFromSpinConn ω = fun y ↦ vielbeinOfCLM (fun z ↦
      ContinuousLinearMap.id ℝ (E d) +
        ∫ t in (0 : ℝ)..1, t • evalSpinConnCLM d (ω (t • z)) z) y :=
    funext fun y ↦ vielbeinFromSpinConn_def ω y
  rw [hve, vielbeinCLM_vielbeinOfCLM, map_add, ContinuousLinearMap.adjoint_id,
    _root_.add_apply, ContinuousLinearMap.id_apply]
  suffices h : (∫ t in (0 : ℝ)..1, t • evalSpinConnCLM d (ω (t • x)) x).adjoint x = 0 by
    rw [h, add_zero]
  have hsk := (isSkewAdjointForm_iff ω U).mp hskew
  by_cases hint : IntervalIntegrable
      (fun t : ℝ ↦ t • evalSpinConnCLM d (ω (t • x)) x) volume 0 1
  · let L : (E d →L[ℝ] E d) →L[ℝ] E d :=
      (ContinuousLinearMap.apply ℝ (E d) x).comp (adjointCLM d)
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm L hint
    have h0 : ∀ t ∈ uIcc (0 : ℝ) 1,
        L (t • evalSpinConnCLM d (ω (t • x)) x) = 0 := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hmem : t • x ∈ U := mem_starConvex_ray hs hx ht
      refine ext_inner_left ℝ fun v ↦ ?_
      simp only [L, ContinuousLinearMap.comp_apply, adjointCLM_apply,
        ContinuousLinearMap.apply_apply, map_smul, inner_smul_right, evalSpinConnCLM_apply,
        ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
      rw [inner_self_eq_zero_of_adjoint_eq_neg (hsk (t • x) hmem ![v]) x, mul_zero]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero] at hcomm
    exact hcomm.symm
  · rw [intervalIntegral.integral_undef hint]; simp

/-- Gauge condition `\eqref{one}` (`x^μ e^a_μ(x) = x^a`) for `vielbeinFromCurv R`. -/
theorem vielbeinFromCurv_curryLeft {d : ℕ}
    (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) (x : E d) :
    vielbeinFromCurv R x ![x] = x := by
  simp only [vielbeinFromCurv_def, vielbeinOfCLM_apply, Matrix.cons_val_zero,
    _root_.add_apply, ContinuousLinearMap.id_apply]
  suffices h : (∫ t in (0 : ℝ)..1, (t * (1 - t)) • evalCurvAt d (R (t • x)) x) x = 0 by
    rw [h, add_zero]
  by_cases hint : IntervalIntegrable
      (fun t : ℝ ↦ (t * (1 - t)) • evalCurvAt d (R (t • x)) x) volume 0 1
  · rw [ContinuousLinearMap.intervalIntegral_apply hint x]
    have h0 : ∀ t ∈ uIcc (0 : ℝ) 1,
        ((t * (1 - t)) • evalCurvAt d (R (t • x)) x) x = 0 := fun t _ ↦ by
      have hself : R (t • x) ![x, x] = 0 :=
        (R (t • x)).map_eq_zero_of_eq ![x, x] (by simp) Fin.zero_ne_one
      simp [hself]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  · rw [intervalIntegral.integral_undef hint, zero_apply]

/-- Gauge condition `\eqref{two}` (`x^a e^a_μ(x) = x^μ`) for `vielbeinFromCurv R`. -/
theorem vielbeinFromCurv_adjoint_apply {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) {R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)}
    (hskew : IsSkewAdjointForm R U) {x : E d} (hx : x ∈ U) :
    (vielbeinCLM (vielbeinFromCurv R) x).adjoint x = x := by
  have hve : vielbeinFromCurv R = fun y ↦ vielbeinOfCLM (fun z ↦
      ContinuousLinearMap.id ℝ (E d) +
        ∫ t in (0 : ℝ)..1, (t * (1 - t)) • evalCurvAt d (R (t • z)) z) y :=
    funext fun y ↦ vielbeinFromCurv_def R y
  rw [hve, vielbeinCLM_vielbeinOfCLM, map_add, ContinuousLinearMap.adjoint_id,
    _root_.add_apply, ContinuousLinearMap.id_apply]
  suffices h :
      (∫ t in (0 : ℝ)..1, (t * (1 - t)) • evalCurvAt d (R (t • x)) x).adjoint x = 0 by
    rw [h, add_zero]
  have hsk := (isSkewAdjointForm_iff R U).mp hskew
  by_cases hint : IntervalIntegrable
      (fun t : ℝ ↦ (t * (1 - t)) • evalCurvAt d (R (t • x)) x) volume 0 1
  · let L : (E d →L[ℝ] E d) →L[ℝ] E d :=
      (ContinuousLinearMap.apply ℝ (E d) x).comp (adjointCLM d)
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm L hint
    have h0 : ∀ t ∈ uIcc (0 : ℝ) 1,
        L ((t * (1 - t)) • evalCurvAt d (R (t • x)) x) = 0 := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hmem : t • x ∈ U := mem_starConvex_ray hs hx ht
      refine ext_inner_left ℝ fun v ↦ ?_
      simp only [L, ContinuousLinearMap.comp_apply, adjointCLM_apply,
        ContinuousLinearMap.apply_apply, map_smul, inner_smul_right, evalCurvAt_apply,
        ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
      rw [inner_self_eq_zero_of_adjoint_eq_neg (hsk (t • x) hmem ![x, v]) x, mul_zero]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero] at hcomm
    exact hcomm.symm
  · rw [intervalIntegral.integral_undef hint]; simp

/-- Radial metric condition `\eqref{cs}` (`x^μ g_{μν}(x) = x^ν`) from `\eqref{one}` and
`\eqref{two}`. -/
theorem metricFromVielbein_mulVec_self {d : ℕ} {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} {x : E d}
    (h1 : e x ![x] = x) (h2 : (vielbeinCLM e x).adjoint x = x) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (metricFromVielbein e x) x = x := by
  rw [toEuclideanCLM_metricFromVielbein, ContinuousLinearMap.comp_apply,
    show vielbeinCLM e x x = x from by simpa only [vielbeinCLM_apply] using h1, h2]

end RadialRecoveryMaps

end Papers.arxiv_2309_09391
