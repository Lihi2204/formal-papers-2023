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

public import Papers.arxiv_2309_09391.VielbeinDefs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const

/-!
# Spin Connections, Torsionless Condition, and Levi-Civita Formula

Formalizes Section 4.1 (`\label{gr}`, eqs. `\eqref{sc}` and `\eqref{tc}`) and the Fock–Schwinger
gauge predicate for differential forms (`\eqref{gc}`, Section 4.2) of `arXiv:2309.09391v1`.

## Main declarations

* `Papers.arxiv_2309_09391.connComponent` and `Papers.arxiv_2309_09391.curvComponent`:
  coordinate-frame component forms `ω^a_b` and `R^a_b`.
* `Papers.arxiv_2309_09391.IsSkewAdjointForm`: `so(d)`-valued (`adjoint = -id`) `k`-forms.
* `Papers.arxiv_2309_09391.IsFockSchwingerForm`: Fock–Schwinger radial gauge
  `i_{\mathfrak r} α = 0`.
* `Papers.arxiv_2309_09391.appMul` and `Papers.arxiv_2309_09391.IsTorsionlessWith`:
  evaluation wedge pairing and the torsionless equation `de + ω ∧ e = 0` (`\eqref{tc}`).
* `Papers.arxiv_2309_09391.leviCivitaSpinConn` and
  `Papers.arxiv_2309_09391.eq_leviCivitaSpinConn_of_isTorsionlessWith`:
  the explicit Levi-Civita spin connection `\eqref{sc}` and its equivalence with `\eqref{tc}`.

## Source correspondence

* `main.tex` (`arXiv:2309.09391v1`), Section 4.1 (`\label{gr}`,
  lines 371–384, eqs. `\eqref{sc}`, `\eqref{tc}`) and Section 4.2 (`\eqref{gc}`, line 390).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_09391

open ContinuousAlternatingMap Filter MeasureTheory Set TauCeti
open scoped RealInnerProductSpace Topology

section SpinConnectionsAndTorsion

/-- Coordinate `(a, b)` entry functional on `End(E d)`. -/
def matEntryCLM {d : ℕ} (a b : Fin d) : (E d →L[ℝ] E d) →L[ℝ] ℝ :=
  (EuclideanSpace.proj a).comp
    (ContinuousLinearMap.apply ℝ (E d) (EuclideanSpace.basisFun (Fin d) ℝ b))

theorem matEntryCLM_def {d : ℕ} (a b : Fin d) :
    matEntryCLM a b =
      (EuclideanSpace.proj a).comp
        (ContinuousLinearMap.apply ℝ (E d) (EuclideanSpace.basisFun (Fin d) ℝ b)) :=
  (rfl)

@[simp]
theorem matEntryCLM_apply {d : ℕ} (a b : Fin d) (T : E d →L[ℝ] E d) :
    matEntryCLM a b T = T (EuclideanSpace.basisFun (Fin d) ℝ b) a :=
  (rfl)

/-- The scalar `(a, b)` component 1-form `ω^a_b` of an `so(d)`-valued spin connection. -/
def connComponent {d : ℕ} (ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d))
    (a b : Fin d) (x : E d) : E d [⋀^Fin 1]→L[ℝ] ℝ :=
  (matEntryCLM a b).compContinuousAlternatingMap (ω x)

theorem connComponent_def {d : ℕ} (ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d))
    (a b : Fin d) (x : E d) :
    connComponent ω a b x = (matEntryCLM a b).compContinuousAlternatingMap (ω x) :=
  (rfl)

@[simp]
theorem connComponent_apply {d : ℕ} (ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d))
    (a b : Fin d) (x : E d) (v : Fin 1 → E d) :
    connComponent ω a b x v = ω x v (EuclideanSpace.basisFun (Fin d) ℝ b) a :=
  (rfl)

theorem contDiffOn_connComponent {d : ℕ} {n : WithTop ℕ∞}
    {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} {U : Set (E d)} (hω : ContDiffOn ℝ n ω U)
    (a b : Fin d) :
    ContDiffOn ℝ n (connComponent ω a b) U :=
  (contDiffOn_compCLM (matEntryCLM a b) hω).congr fun _ _ ↦ rfl

/-- The scalar `(a, b)` component 2-form `R^a_b` of a curvature 2-form. -/
def curvComponent {d : ℕ} (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d))
    (a b : Fin d) (x : E d) : E d [⋀^Fin 2]→L[ℝ] ℝ :=
  (matEntryCLM a b).compContinuousAlternatingMap (R x)

theorem curvComponent_def {d : ℕ} (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d))
    (a b : Fin d) (x : E d) :
    curvComponent R a b x = (matEntryCLM a b).compContinuousAlternatingMap (R x) :=
  (rfl)

@[simp]
theorem curvComponent_apply {d : ℕ} (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d))
    (a b : Fin d) (x : E d) (v : Fin 2 → E d) :
    curvComponent R a b x v = R x v (EuclideanSpace.basisFun (Fin d) ℝ b) a :=
  (rfl)

theorem extDeriv_connComponent {d : ℕ} {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)}
    {x : E d} (hω : DifferentiableAt ℝ ω x) (a b : Fin d) :
    extDeriv (connComponent ω a b) x = curvComponent (extDeriv ω) a b x :=
  (matEntryCLM a b).extDeriv_compContinuousAlternatingMap hω

theorem contDiffOn_curvComponent {d : ℕ} {n : WithTop ℕ∞}
    {R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)} {U : Set (E d)} (hR : ContDiffOn ℝ n R U)
    (a b : Fin d) :
    ContDiffOn ℝ n (curvComponent R a b) U :=
  (contDiffOn_compCLM (matEntryCLM a b) hR).congr fun _ _ ↦ rfl

/-- A `k`-form valued in `End(E d)` is skew-adjoint (`so(d)`-valued) on `U`. -/
def IsSkewAdjointForm {k d : ℕ} (α : E d → E d [⋀^Fin k]→L[ℝ] (E d →L[ℝ] E d))
    (U : Set (E d)) : Prop :=
  ∀ x ∈ U, ∀ v, (α x v).adjoint = -(α x v)

theorem isSkewAdjointForm_def {k d : ℕ} (α : E d → E d [⋀^Fin k]→L[ℝ] (E d →L[ℝ] E d))
    (U : Set (E d)) :
    IsSkewAdjointForm α U = (∀ x ∈ U, ∀ v, (α x v).adjoint = -(α x v)) :=
  (rfl)

@[simp]
theorem isSkewAdjointForm_iff {k d : ℕ} (α : E d → E d [⋀^Fin k]→L[ℝ] (E d →L[ℝ] E d))
    (U : Set (E d)) :
    IsSkewAdjointForm α U ↔ ∀ x ∈ U, ∀ v, (α x v).adjoint = -(α x v) :=
  Iff.rfl

private lemma adjoint_eq_neg_iff_entry {d : ℕ} (T : E d →L[ℝ] E d) :
    T.adjoint = -T ↔
      ∀ a b, T (EuclideanSpace.basisFun (Fin d) ℝ b) a =
        -(T (EuclideanSpace.basisFun (Fin d) ℝ a) b) := by
  constructor
  · intro hT a b
    have hinner : ⟪EuclideanSpace.basisFun (Fin d) ℝ a,
        T.adjoint (EuclideanSpace.basisFun (Fin d) ℝ b)⟫ =
        ⟪EuclideanSpace.basisFun (Fin d) ℝ a,
          (-T) (EuclideanSpace.basisFun (Fin d) ℝ b)⟫ :=
      congrArg (fun S : E d →L[ℝ] E d ↦ ⟪EuclideanSpace.basisFun (Fin d) ℝ a,
        S (EuclideanSpace.basisFun (Fin d) ℝ b)⟫) hT
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm,
      EuclideanSpace.basisFun_inner, _root_.neg_apply, inner_neg_right,
      EuclideanSpace.basisFun_inner] at hinner
    exact neg_eq_iff_eq_neg.mp hinner.symm
  · intro h
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, _root_.neg_apply, inner_neg_right]
    have hL : ⟪T w, v⟫ = ∑ a : Fin d, ∑ b : Fin d,
        w a * v b * T (EuclideanSpace.basisFun (Fin d) ℝ a) b := by
      conv_lhs => rw [eq_sum_basisFun w, eq_sum_basisFun v]
      simp only [_root_.map_sum, _root_.map_smul, inner_sum, sum_inner, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [real_inner_comm, EuclideanSpace.basisFun_inner]
      ring
    have hR : ⟪w, T v⟫ = ∑ a : Fin d, ∑ b : Fin d,
        w a * v b * T (EuclideanSpace.basisFun (Fin d) ℝ b) a := by
      conv_lhs => rw [eq_sum_basisFun w, eq_sum_basisFun v]
      simp only [_root_.map_sum, _root_.map_smul, inner_sum, sum_inner, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [EuclideanSpace.basisFun_inner]
      ring
    rw [hL, hR, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [h a b]
    ring

theorem isSkewAdjointForm_iff_connComponent {d : ℕ}
    {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} {U : Set (E d)} :
    IsSkewAdjointForm ω U ↔ ∀ x ∈ U, ∀ a b, connComponent ω a b x = -connComponent ω b a x := by
  simp only [isSkewAdjointForm_iff, adjoint_eq_neg_iff_entry, ContinuousAlternatingMap.ext_iff,
    ContinuousAlternatingMap.neg_apply, connComponent_apply]
  exact ⟨fun h x hx a b v ↦ h x hx v a b, fun h x hx v a b ↦ h x hx a b v⟩

theorem isSkewAdjointForm_iff_curvComponent {d : ℕ}
    {R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)} {U : Set (E d)} :
    IsSkewAdjointForm R U ↔ ∀ x ∈ U, ∀ a b, curvComponent R a b x = -curvComponent R b a x := by
  simp only [isSkewAdjointForm_iff, adjoint_eq_neg_iff_entry, ContinuousAlternatingMap.ext_iff,
    ContinuousAlternatingMap.neg_apply, curvComponent_apply]
  exact ⟨fun h x hx a b v ↦ h x hx v a b, fun h x hx v a b ↦ h x hx a b v⟩

private noncomputable def adjointCLM (d : ℕ) : (E d →L[ℝ] E d) →L[ℝ] (E d →L[ℝ] E d) where
  toFun T := T.adjoint
  map_add' := map_add _
  map_smul' c T := by simp
  cont := ContinuousLinearMap.adjoint.continuous

@[simp]
private lemma adjointCLM_apply {d : ℕ} (T : E d →L[ℝ] E d) : adjointCLM d T = T.adjoint := (rfl)

theorem isSkewAdjointForm_extDeriv {k d : ℕ}
    {α : E d → E d [⋀^Fin k]→L[ℝ] (E d →L[ℝ] E d)} {U : Set (E d)} (hUo : IsOpen U)
    (hskew : IsSkewAdjointForm α U) :
    IsSkewAdjointForm (extDeriv α) U := by
  intro x hx v
  by_cases hd : DifferentiableAt ℝ α x
  · let symPart : (E d →L[ℝ] E d) →L[ℝ] (E d →L[ℝ] E d) :=
      adjointCLM d + ContinuousLinearMap.id ℝ (E d →L[ℝ] E d)
    have hzero : (fun y ↦ symPart.compContinuousAlternatingMap (α y)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hUo.mem_nhds hx] with y hy
      ext w
      simp [symPart, add_eq_zero_iff_eq_neg.mpr (hskew y hy w)]
    have hder : extDeriv (fun y ↦ symPart.compContinuousAlternatingMap (α y)) x = 0 := by
      rw [hzero.extDeriv_eq]; exact congrFun (extDeriv_const (0 : E d [⋀^Fin k]→L[ℝ] _)) x
    rw [symPart.extDeriv_compContinuousAlternatingMap hd] at hder
    have hv0 := congrArg (fun β ↦ β v) hder
    simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hv0
    have hv1 : (extDeriv α x v).adjoint + extDeriv α x v = 0 := hv0
    exact add_eq_zero_iff_eq_neg.mp hv1
  · simp [extDeriv_zero_of_not_differentiableAt hd]

/-- The Fock–Schwinger radial gauge condition `i_{\mathfrak r} α = 0` (`\eqref{gc}`, `\S4.2`). -/
def IsFockSchwingerForm {k d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : E d → E d [⋀^Fin (k + 1)]→L[ℝ] F) (U : Set (E d)) : Prop :=
  ∀ x ∈ U, (α x).curryLeft x = 0

theorem isFockSchwingerForm_def {k d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : E d → E d [⋀^Fin (k + 1)]→L[ℝ] F) (U : Set (E d)) :
    IsFockSchwingerForm α U = (∀ x ∈ U, (α x).curryLeft x = 0) :=
  (rfl)

@[simp]
theorem isFockSchwingerForm_iff {k d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : E d → E d [⋀^Fin (k + 1)]→L[ℝ] F) (U : Set (E d)) :
    IsFockSchwingerForm α U ↔ ∀ x ∈ U, (α x).curryLeft x = 0 :=
  Iff.rfl

/-- Evaluation pairing `(A, v) ↦ A v` for forming `ω ∧ e`. -/
def appMul {d : ℕ} : (E d →L[ℝ] E d) →L[ℝ] E d →L[ℝ] E d :=
  ContinuousLinearMap.id ℝ (E d →L[ℝ] E d)

theorem appMul_def {d : ℕ} :
    appMul (d := d) = ContinuousLinearMap.id ℝ (E d →L[ℝ] E d) :=
  (rfl)

@[simp]
theorem appMul_apply {d : ℕ} (A : E d →L[ℝ] E d) (v : E d) : appMul A v = A v :=
  (rfl)

/-- The torsionless condition `de + ω ∧ e = 0` on `U` (`\eqref{tc}`). -/
def IsTorsionlessWith {d : ℕ} (ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d))
    (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (U : Set (E d)) : Prop :=
  ∀ x ∈ U, extDeriv e x + pairedWedge appMul appMul.continuous₂ (ω x) (e x) = 0

theorem isTorsionlessWith_def {d : ℕ} (ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d))
    (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (U : Set (E d)) :
    IsTorsionlessWith ω e U =
      (∀ x ∈ U, extDeriv e x + pairedWedge appMul appMul.continuous₂ (ω x) (e x) = 0) :=
  (rfl)

@[simp]
theorem isTorsionlessWith_iff {d : ℕ} (ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d))
    (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (U : Set (E d)) :
    IsTorsionlessWith ω e U ↔
      ∀ x ∈ U, extDeriv e x + pairedWedge appMul appMul.continuous₂ (ω x) (e x) = 0 :=
  Iff.rfl

private lemma pairedWedge_appMul_proj_apply {d : ℕ} (A : E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d))
    (B : E d [⋀^Fin 1]→L[ℝ] E d) (a : Fin d) (v w : E d) :
    (pairedWedge appMul appMul.continuous₂ A B ![v, w]) a =
      ∑ b : Fin d, wedge ((matEntryCLM a b).compContinuousAlternatingMap A)
        ((EuclideanSpace.proj b).compContinuousAlternatingMap B) ![v, w] := by
  rw [pairedWedge_apply_one_one]
  simp only [appMul_apply, PiLp.sub_apply, wedge_apply_one_one,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    matEntryCLM_apply, EuclideanSpace.coe_proj]
  have expand (T : E d →L[ℝ] E d) (u : E d) :
      T u a = ∑ b : Fin d, T (EuclideanSpace.basisFun (Fin d) ℝ b) a * u b := by
    conv_lhs => rw [eq_sum_basisFun u]
    simp [_root_.map_sum, _root_.map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      smul_eq_mul, mul_comm]
  rw [expand (A ![v]) (B ![w]), expand (A ![w]) (B ![v]), ← Finset.sum_sub_distrib]

/-- Component equivalence for the torsionless condition `de^a + ω^a_b ∧ e^b = 0` (`\eqref{tc}`). -/
theorem isTorsionlessWith_iff_components {d : ℕ} {U : Set (E d)} (hUo : IsOpen U)
    {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} {e : E d → E d [⋀^Fin 1]→L[ℝ] E d}
    (he : DifferentiableOn ℝ e U) :
    IsTorsionlessWith ω e U ↔
      ∀ x ∈ U, ∀ a : Fin d,
        extDeriv (vielbeinForm e a) x +
          ∑ b : Fin d, wedge (connComponent ω a b x) (vielbeinForm e b x) = 0 := by
  constructor
  · intro ht x hx a
    have hdx := he.differentiableAt (hUo.mem_nhds hx)
    ext v
    have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hv, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
      extDeriv_vielbeinForm hdx a, ContinuousLinearMap.compContinuousAlternatingMap_coe,
      Function.comp_apply, EuclideanSpace.coe_proj]
    simp only [connComponent_def, vielbeinForm_def]
    rw [← pairedWedge_appMul_proj_apply]
    have h0 := congrArg (fun β ↦ β ![v 0, v 1] a) (ht x hx)
    simpa only [ContinuousAlternatingMap.add_apply, PiLp.add_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply, PiLp.zero_apply] using h0
  · intro h x hx
    have hdx := he.differentiableAt (hUo.mem_nhds hx)
    ext v a
    have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hv]
    have h0 := congrArg (fun β ↦ β ![v 0, v 1]) (h x hx a)
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
      extDeriv_vielbeinForm hdx a, ContinuousLinearMap.compContinuousAlternatingMap_coe,
      Function.comp_apply, EuclideanSpace.coe_proj, connComponent_def, vielbeinForm_def,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at h0
    rw [← pairedWedge_appMul_proj_apply] at h0
    simpa only [ContinuousAlternatingMap.add_apply, PiLp.add_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply, PiLp.zero_apply] using h0

private def basisRankOneLocal {d : ℕ} (μ ν : Fin d) : E d →L[ℝ] E d :=
  (EuclideanSpace.proj ν).smulRight (EuclideanSpace.basisFun (Fin d) ℝ μ)

private def basisMatrixCLM {d : ℕ} (a b : Fin d) : ℝ →L[ℝ] (E d →L[ℝ] E d) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (basisRankOneLocal a b)

private lemma matEntryCLM_basisMatrixCLM {d : ℕ} (a b a' b' : Fin d) (r : ℝ) :
    matEntryCLM a' b' (basisMatrixCLM a b r) =
      if a' = a then (if b' = b then r else 0) else 0 := by
  simp only [matEntryCLM_apply, basisMatrixCLM, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, basisRankOneLocal, EuclideanSpace.basisFun_apply]
  aesop

private noncomputable def leviCivitaComponent {d : ℕ}
    (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (a b : Fin d) (x : E d) :
    E d [⋀^Fin 1]→L[ℝ] ℝ :=
  (1 / 2 : ℝ) •
    (-(∑ c : Fin d,
        extDeriv (vielbeinForm e c) x ![dualVec e x a, dualVec e x b] • vielbeinForm e c x) +
      (extDeriv (vielbeinForm e a) x).curryLeft (dualVec e x b) -
      (extDeriv (vielbeinForm e b) x).curryLeft (dualVec e x a))

/-- The Levi-Civita spin connection `\eqref{sc}` associated to a vielbein `e`. -/
def leviCivitaSpinConn {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (x : E d) :
    E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d) :=
  ∑ a : Fin d, ∑ b : Fin d,
    (basisMatrixCLM a b).compContinuousAlternatingMap (leviCivitaComponent e a b x)

/-- Formula for the `(a, b)` component of `leviCivitaSpinConn e` (`\eqref{sc}`). -/
theorem connComponent_leviCivitaSpinConn {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d)
    (a b : Fin d) (x : E d) :
    connComponent (leviCivitaSpinConn e) a b x =
      (1 / 2 : ℝ) •
        (-(∑ c : Fin d,
            extDeriv (vielbeinForm e c) x ![dualVec e x a, dualVec e x b] •
              vielbeinForm e c x) +
          (extDeriv (vielbeinForm e a) x).curryLeft (dualVec e x b) -
          (extDeriv (vielbeinForm e b) x).curryLeft (dualVec e x a)) := by
  ext v
  simp only [connComponent_apply, leviCivitaSpinConn, ContinuousAlternatingMap.sum_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum]
  simp_rw [← matEntryCLM_apply, matEntryCLM_basisMatrixCLM]
  simp [leviCivitaComponent]

/-- The Levi-Civita spin connection is skew-adjoint (`so(d)`-valued). -/
theorem isSkewAdjointForm_leviCivitaSpinConn {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d)
    (U : Set (E d)) :
    IsSkewAdjointForm (leviCivitaSpinConn e) U := by
  rw [isSkewAdjointForm_iff_connComponent]
  intro x _ a b
  rw [connComponent_leviCivitaSpinConn, connComponent_leviCivitaSpinConn]
  have hswap : ∀ c : Fin d,
      extDeriv (vielbeinForm e c) x ![dualVec e x b, dualVec e x a] =
        -extDeriv (vielbeinForm e c) x ![dualVec e x a, dualVec e x b] := fun c ↦ by
    have hcomp : ![dualVec e x a, dualVec e x b] ∘ Equiv.swap (0 : Fin 2) 1 =
        ![dualVec e x b, dualVec e x a] := by ext i; fin_cases i <;> rfl
    rw [← hcomp]
    change (extDeriv (vielbeinForm e c) x).toAlternatingMap
        (![dualVec e x a, dualVec e x b] ∘ Equiv.swap (0 : Fin 2) 1) =
      -((extDeriv (vielbeinForm e c) x).toAlternatingMap ![dualVec e x a, dualVec e x b])
    exact (extDeriv (vielbeinForm e c) x).toAlternatingMap.map_swap
      ![dualVec e x a, dualVec e x b] (by decide : (0 : Fin 2) ≠ 1)
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sum_apply, smul_eq_mul, hswap, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Smoothness (`C^∞`) of `leviCivitaSpinConn e` on open `U` for smooth invertible `e`. -/
theorem contDiffOn_leviCivitaSpinConn {d : ℕ} {U : Set (E d)} (hUo : IsOpen U)
    {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} (he : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) e U)
    (hinv : IsInvertibleVielbein e U) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (leviCivitaSpinConn e) U := by
  have hcomp : ∀ a b, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (leviCivitaComponent e a b) U := fun a b ↦ by
    have hdc : ∀ c, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (extDeriv (vielbeinForm e c)) U := fun c ↦
      contDiffOn_extDeriv hUo (contDiffOn_vielbeinForm he c)
    have hda := contDiffOn_dualVec he hinv a
    have hdb := contDiffOn_dualVec he hinv b
    have hflat : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : E d ↦
          ∑ c : Fin d,
            extDeriv (vielbeinForm e c) x ![dualVec e x a, dualVec e x b] •
              vielbeinForm e c x) U := by
      refine ContDiffOn.sum fun c _ ↦ ?_
      have h1 := contDiffOn_curryLeft (hdc c) hda
      have h2 := contDiffOn_curryLeft h1 hdb
      let ev0 : (E d [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousAlternatingMap.apply ℝ (E d) ℝ 0
      have h3 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun x ↦ extDeriv (vielbeinForm e c) x ![dualVec e x a, dualVec e x b]) U := by
        refine (ev0.contDiff.comp_contDiffOn h2).congr fun x _ ↦ ?_
        have hvec : Matrix.vecCons (dualVec e x a) (Matrix.vecCons (dualVec e x b) 0) =
            ![dualVec e x a, dualVec e x b] := by ext i; fin_cases i <;> rfl
        simp only [Function.comp_apply, ev0, ContinuousAlternatingMap.apply_apply,
          ContinuousAlternatingMap.curryLeft_apply_apply, hvec]
      exact h3.smul (contDiffOn_vielbeinForm he c)
    have hcurA := contDiffOn_curryLeft (hdc a) hdb
    have hcurB := contDiffOn_curryLeft (hdc b) hda
    exact (contDiffOn_const : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ ↦ (1 / 2 : ℝ)) U).smul
      ((hflat.neg.add hcurA).sub hcurB)
  refine ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_
  exact contDiffOn_compCLM (basisMatrixCLM a b) (hcomp a b)

/-- The Levi-Civita spin connection satisfies the torsionless condition (`\eqref{sc}` →
`\eqref{tc}`). -/
theorem isTorsionlessWith_leviCivitaSpinConn {d : ℕ} {U : Set (E d)} (hUo : IsOpen U)
    {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} (he : DifferentiableOn ℝ e U)
    (hinv : IsInvertibleVielbein e U) :
    IsTorsionlessWith (leviCivitaSpinConn e) e U := by
  rw [isTorsionlessWith_iff_components hUo he]
  intro x hx a
  have hinvx : IsUnit (vielbeinCLM e x) := (isInvertibleVielbein_iff e U).mp hinv x hx
  ext v
  have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  have hωb : ∀ b, wedge (connComponent (leviCivitaSpinConn e) a b x) (vielbeinForm e b x)
        ![v 0, v 1] =
      (1 / 2 : ℝ) *
        (-(∑ c : Fin d, extDeriv (vielbeinForm e c) x ![dualVec e x a, dualVec e x b] *
            (vielbeinForm e c x ![v 0] * vielbeinForm e b x ![v 1] -
              vielbeinForm e c x ![v 1] * vielbeinForm e b x ![v 0])) +
          (extDeriv (vielbeinForm e a) x ![dualVec e x b, v 0] * vielbeinForm e b x ![v 1] -
            extDeriv (vielbeinForm e a) x ![dualVec e x b, v 1] * vielbeinForm e b x ![v 0]) -
          (extDeriv (vielbeinForm e b) x ![dualVec e x a, v 0] * vielbeinForm e b x ![v 1] -
            extDeriv (vielbeinForm e b) x ![dualVec e x a, v 1] * vielbeinForm e b x ![v 0])) := by
    intro b
    rw [wedge_apply_one_one, connComponent_leviCivitaSpinConn]
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
      ContinuousAlternatingMap.sum_apply, smul_eq_mul,
      ContinuousAlternatingMap.curryLeft_apply_apply]
    have hc0 : Matrix.vecCons (dualVec e x b) ![v 0] = ![dualVec e x b, v 0] := rfl
    have hc1 : Matrix.vecCons (dualVec e x b) ![v 1] = ![dualVec e x b, v 1] := rfl
    have hd0 : Matrix.vecCons (dualVec e x a) ![v 0] = ![dualVec e x a, v 0] := rfl
    have hd1 : Matrix.vecCons (dualVec e x a) ![v 1] = ![dualVec e x a, v 1] := rfl
    rw [hc0, hc1, hd0, hd1]
    have hsum :
        (∑ c : Fin d, extDeriv (vielbeinForm e c) x ![dualVec e x a, dualVec e x b] *
            vielbeinForm e c x ![v 0]) * vielbeinForm e b x ![v 1] -
          (∑ c : Fin d, extDeriv (vielbeinForm e c) x ![dualVec e x a, dualVec e x b] *
            vielbeinForm e c x ![v 1]) * vielbeinForm e b x ![v 0] =
        ∑ c : Fin d, extDeriv (vielbeinForm e c) x ![dualVec e x a, dualVec e x b] *
          (vielbeinForm e c x ![v 0] * vielbeinForm e b x ![v 1] -
            vielbeinForm e c x ![v 1] * vielbeinForm e b x ![v 0]) := by
      simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    linarith [hsum]
  simp_rw [hωb, ← Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hlinR : ∀ (η : E d [⋀^Fin 2]→L[ℝ] ℝ) (u w : E d),
      ∑ b : Fin d, η ![u, dualVec e x b] * vielbeinForm e b x ![w] = η ![u, w] := fun η u w ↦ by
    let L := flatL ℝ (E d) ℝ η u
    have hL : ∀ z, η ![u, z] = L z := fun z ↦ (flatL_apply_apply η _ _).symm
    simp_rw [hL, mul_comm _ (vielbeinForm e _ x ![w]), ← smul_eq_mul, ← _root_.map_smul,
      ← _root_.map_sum, ← eq_sum_vielbeinForm_smul_dualVec hinvx w]
  have hlinL : ∀ (η : E d [⋀^Fin 2]→L[ℝ] ℝ) (u w : E d),
      ∑ b : Fin d, η ![dualVec e x b, u] * vielbeinForm e b x ![w] = η ![w, u] := fun η u w ↦ by
    let L := (flatL ℝ (E d) ℝ η).flip u
    have hL : ∀ z, η ![z, u] = L z := fun z ↦ (flatL_apply_apply η _ _).symm
    simp_rw [hL, mul_comm _ (vielbeinForm e _ x ![w]), ← smul_eq_mul, ← _root_.map_smul,
      ← _root_.map_sum, ← eq_sum_vielbeinForm_smul_dualVec hinvx w]
  have ht1 : (∑ b : Fin d, ∑ c : Fin d,
      extDeriv (vielbeinForm e c) x ![dualVec e x a, dualVec e x b] *
        (vielbeinForm e c x ![v 0] * vielbeinForm e b x ![v 1] -
          vielbeinForm e c x ![v 1] * vielbeinForm e b x ![v 0])) =
      ∑ c : Fin d,
        (vielbeinForm e c x ![v 0] * extDeriv (vielbeinForm e c) x ![dualVec e x a, v 1] -
          vielbeinForm e c x ![v 1] * extDeriv (vielbeinForm e c) x ![dualVec e x a, v 0]) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hmul : ∀ b : Fin d,
        extDeriv (vielbeinForm e c) x ![dualVec e x a, dualVec e x b] *
          (vielbeinForm e c x ![v 0] * vielbeinForm e b x ![v 1] -
            vielbeinForm e c x ![v 1] * vielbeinForm e b x ![v 0]) =
        vielbeinForm e c x ![v 0] *
            (extDeriv (vielbeinForm e c) x ![dualVec e x a, dualVec e x b] *
              vielbeinForm e b x ![v 1]) -
          vielbeinForm e c x ![v 1] *
            (extDeriv (vielbeinForm e c) x ![dualVec e x a, dualVec e x b] *
              vielbeinForm e b x ![v 0]) := fun b ↦ by ring
    simp_rw [hmul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hlinR (extDeriv (vielbeinForm e c) x) (dualVec e x a) (v 1),
      hlinR (extDeriv (vielbeinForm e c) x) (dualVec e x a) (v 0)]
  have ht2 : ∑ b : Fin d, (extDeriv (vielbeinForm e a) x ![dualVec e x b, v 0] *
        vielbeinForm e b x ![v 1] -
      extDeriv (vielbeinForm e a) x ![dualVec e x b, v 1] * vielbeinForm e b x ![v 0]) =
      -2 * extDeriv (vielbeinForm e a) x ![v 0, v 1] := by
    rw [Finset.sum_sub_distrib, hlinL _ (v 0) (v 1), hlinL _ (v 1) (v 0)]
    have hcomp : ![v 0, v 1] ∘ Equiv.swap (0 : Fin 2) 1 = ![v 1, v 0] := by
      ext i; fin_cases i <;> rfl
    have hsw : extDeriv (vielbeinForm e a) x ![v 1, v 0] =
        -extDeriv (vielbeinForm e a) x ![v 0, v 1] := by
      rw [← hcomp]
      change (extDeriv (vielbeinForm e a) x).toAlternatingMap
          (![v 0, v 1] ∘ Equiv.swap (0 : Fin 2) 1) =
        -((extDeriv (vielbeinForm e a) x).toAlternatingMap ![v 0, v 1])
      exact (extDeriv (vielbeinForm e a) x).toAlternatingMap.map_swap ![v 0, v 1]
        (by decide : (0 : Fin 2) ≠ 1)
    linarith
  rw [ht1, ht2]
  have hzero : -(∑ c : Fin d,
        (vielbeinForm e c x ![v 0] * extDeriv (vielbeinForm e c) x ![dualVec e x a, v 1] -
          vielbeinForm e c x ![v 1] * extDeriv (vielbeinForm e c) x ![dualVec e x a, v 0])) -
      ∑ b : Fin d, (extDeriv (vielbeinForm e b) x ![dualVec e x a, v 0] *
        vielbeinForm e b x ![v 1] -
        extDeriv (vielbeinForm e b) x ![dualVec e x a, v 1] * vielbeinForm e b x ![v 0]) =
      0 := by
    rw [neg_sub_left, ← Finset.sum_add_distrib]
    exact neg_eq_zero.mpr (Finset.sum_eq_zero fun c _ ↦ by ring)
  linarith [hzero]

/-- Uniqueness of the torsionless skew-adjoint spin connection (`\eqref{tc}` → `\eqref{sc}`). -/
theorem eq_leviCivitaSpinConn_of_isTorsionlessWith {d : ℕ} {U : Set (E d)} (hUo : IsOpen U)
    {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} {e : E d → E d [⋀^Fin 1]→L[ℝ] E d}
    (hskew : IsSkewAdjointForm ω U) (htors : IsTorsionlessWith ω e U)
    (he : DifferentiableOn ℝ e U) (hinv : IsInvertibleVielbein e U) {x : E d} (hx : x ∈ U) :
    ω x = leviCivitaSpinConn e x := by
  have hinvx : IsUnit (vielbeinCLM e x) := (isInvertibleVielbein_iff e U).mp hinv x hx
  have htors_comp := (isTorsionlessWith_iff_components hUo he).mp htors x hx
  have hskew_comp := isSkewAdjointForm_iff_connComponent.mp hskew x hx
  have hde : ∀ c : Fin d,
      extDeriv (vielbeinForm e c) x =
        -∑ k : Fin d, wedge (connComponent ω c k x) (vielbeinForm e k x) := fun c ↦
    eq_neg_of_add_eq_zero_left (htors_comp c)
  have hcomp : ∀ a b : Fin d,
      connComponent ω a b x = connComponent (leviCivitaSpinConn e) a b x := fun a b ↦ by
    rw [connComponent_leviCivitaSpinConn]
    have ht1 : (∑ c : Fin d,
        extDeriv (vielbeinForm e c) x ![dualVec e x a, dualVec e x b] •
          vielbeinForm e c x) =
        ∑ c : Fin d,
          (connComponent ω c a x ![dualVec e x b] -
            connComponent ω c b x ![dualVec e x a]) • vielbeinForm e c x := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hde c]
      simp only [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.sum_apply,
        wedge_apply_one_one, vielbeinForm_dualVec hinvx, mul_ite, mul_one, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      congr 1; ring
    have hcur : ∀ a' b' : Fin d, ∀ v : E d,
        (extDeriv (vielbeinForm e a') x).curryLeft (dualVec e x b') ![v] =
          connComponent ω a' b' x ![v] -
            ∑ c : Fin d, connComponent ω a' c x ![dualVec e x b'] *
              vielbeinForm e c x ![v] := fun a' b' v ↦ by
      have hcons : Matrix.vecCons (dualVec e x b') ![v] = ![dualVec e x b', v] := rfl
      rw [ContinuousAlternatingMap.curryLeft_apply_apply, hcons, hde a']
      simp only [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.sum_apply,
        wedge_apply_one_one, vielbeinForm_dualVec hinvx, mul_ite, mul_one, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    ext v
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    have hskew_ba : connComponent ω b a x ![v 0] = -connComponent ω a b x ![v 0] := by
      rw [hskew_comp b a]; rfl
    have hskew_ac : ∀ c, connComponent ω a c x ![dualVec e x b] =
        -connComponent ω c a x ![dualVec e x b] := fun c ↦ by rw [hskew_comp a c]; rfl
    have hskew_bc : ∀ c, connComponent ω b c x ![dualVec e x a] =
        -connComponent ω c b x ![dualVec e x a] := fun c ↦ by rw [hskew_comp b c]; rfl
    rw [hv, ht1]
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
      ContinuousAlternatingMap.sum_apply, smul_eq_mul, hcur, hskew_ba, hskew_ac, hskew_bc]
    simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    ring
  ext v y i
  conv_lhs => rw [eq_sum_basisFun y]
  conv_rhs => rw [eq_sum_basisFun y]
  simp only [_root_.map_sum, _root_.map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hc := congrArg (fun β ↦ β v) (hcomp i b)
  simp only [connComponent_apply] at hc
  rw [hc]

end SpinConnectionsAndTorsion

end Papers.arxiv_2309_09391
