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

public import Papers.arxiv_2309_09391.YangMills
public import Papers.arxiv_2309_09391.RadialRecoveryMaps
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Normed.Module.Alternating.Wedge

/-!
# Bijection Between Curvature 2-Forms and Spin Connections

Formalizes Section 4.2 (`\label{ccb}`, eqs. `\eqref{2nd}` and `\eqref{rm}`) and Section 5
(`\label{cl1}`, Theorem 1 `\label{th1}`, eqs. `\eqref{1st}` and `\eqref{tsc}`) of
`arXiv:2309.09391v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_09391.firstBianchiHolds` and
  `Papers.arxiv_2309_09391.firstBianchiHolds_iff_components`: first Bianchi identity
  `\eqref{1st}` (`R^a_b ∧ e^b = 0` for `e = vielbeinFromCurv R`).
* `Papers.arxiv_2309_09391.secondBianchiHolds` and
  `Papers.arxiv_2309_09391.secondBianchiHolds_iff_components`: second Bianchi identity
  `\eqref{2nd}` (`dR^a_b + ω^a_c ∧ R^c_b - R^a_c ∧ ω^c_b = 0` for `ω = spinConnFromCurv R`).
* `Papers.arxiv_2309_09391.extDeriv_torsion_add_wedge_eq_curv_wedge`: Cartan structure
  identity `d(de + ω ∧ e) + ω ∧ (de + ω ∧ e) = R(ω) ∧ e`.
* `Papers.arxiv_2309_09391.lieDerivForm_torsion_vielbeinFromSpinConn`: radial Lie derivative
  identity `L_{\mathfrak r}(de + ω ∧ e) = i_{\mathfrak r}(R(ω) ∧ e)` for Fock–Schwinger `ω`.
* `Papers.arxiv_2309_09391.firstBianchiHolds_curvFromSpinConn_iff_isTorsionlessWith`:
  equivalence of the first Bianchi identity (`\eqref{1st}`) and torsionless condition
  (`\eqref{tsc}`) under Fock–Schwinger gauge.
* `Papers.arxiv_2309_09391.curvSpinConnBianchi2Equiv`: Section 4.2 bijection.
* `Papers.arxiv_2309_09391.curvSpinConnEquiv`: Theorem 1 bijection.

## Source correspondence

* `main.tex` (`arXiv:2309.09391v1`), Section 4.2 (`\label{ccb}`,
  eqs. `\eqref{2nd}`, `\eqref{rm}`) and Section 5 (`\label{cl1}`, Theorem 1 `\label{th1}`,
  eqs. `\eqref{1st}`, `\eqref{tsc}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_09391

open ContinuousAlternatingMap Filter MeasureTheory Set TauCeti
open scoped RealInnerProductSpace Topology

section BianchiDefinitions

private lemma comp_mul_one_eq_self {E A : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] {k : ℕ} (Φ : E [⋀^Fin k]→L[ℝ] A) :
    (ContinuousLinearMap.mul ℝ A 1).compContinuousAlternatingMap Φ = Φ := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  simp

private lemma one_mul_comm_end {d : ℕ} (a : E d →L[ℝ] E d) :
    (1 : E d →L[ℝ] E d) * a = a * (1 : E d →L[ℝ] E d) := by
  rw [one_mul, mul_one]

/-- The first Bianchi identity for curvature (`\eqref{1st}`):
`R^a_b ∧ e^b = 0` on `U`, where `e = vielbeinFromCurv R`. -/
def firstBianchiHolds {d : ℕ} (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d))
    (U : Set (E d)) : Prop :=
  ∀ x ∈ U, pairedWedge appMul appMul.continuous₂ (R x) (vielbeinFromCurv R x) = 0

private theorem firstBianchiHolds_def_aux {d : ℕ}
    (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) (U : Set (E d)) :
    firstBianchiHolds R U =
      (∀ x ∈ U, pairedWedge appMul appMul.continuous₂ (R x) (vielbeinFromCurv R x) = 0) :=
  rfl

/-- Definitional formula for `firstBianchiHolds`. -/
theorem firstBianchiHolds_def {d : ℕ}
    (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) (U : Set (E d)) :
    firstBianchiHolds R U =
      (∀ x ∈ U, pairedWedge appMul appMul.continuous₂ (R x) (vielbeinFromCurv R x) = 0) :=
  firstBianchiHolds_def_aux R U

/-- Characterization of `firstBianchiHolds`. -/
@[simp]
theorem firstBianchiHolds_iff {d : ℕ}
    (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) (U : Set (E d)) :
    firstBianchiHolds R U ↔
      ∀ x ∈ U, pairedWedge appMul appMul.continuous₂ (R x) (vielbeinFromCurv R x) = 0 := by
  rw [firstBianchiHolds_def]

/-- The second Bianchi identity for curvature (`\eqref{2nd}`):
`dR + [ω(R) ∧ R] = 0` on `U`, where `ω(R) = spinConnFromCurv R`. -/
def secondBianchiHolds {d : ℕ} (U : Set (E d))
    (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) : Prop :=
  ymBianchiHolds (1 : E d →L[ℝ] E d) U R

private theorem secondBianchiHolds_def_aux {d : ℕ} (U : Set (E d))
    (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) :
    secondBianchiHolds U R = ymBianchiHolds (1 : E d →L[ℝ] E d) U R :=
  rfl

/-- Definitional formula for `secondBianchiHolds`. -/
theorem secondBianchiHolds_def {d : ℕ} (U : Set (E d))
    (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) :
    secondBianchiHolds U R = ymBianchiHolds (1 : E d →L[ℝ] E d) U R :=
  secondBianchiHolds_def_aux U R

/-- Compatibility of curvature formulas: `curvFromSpinConn ω = ymFieldStrength 1 ω`. -/
theorem curvFromSpinConn_eq_ymFieldStrength {d : ℕ}
    (ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) :
    curvFromSpinConn ω = ymFieldStrength (1 : E d →L[ℝ] E d) ω := by
  funext x
  rw [curvFromSpinConn_def, ymFieldStrength_apply, comp_mul_one_eq_self,
    half_algBracketWedge_self]

/-- Compatibility of radial connection formulas: `spinConnFromCurv R = ymRadialConn R`. -/
theorem spinConnFromCurv_eq_ymRadialConn {d : ℕ}
    (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) :
    spinConnFromCurv R = ymRadialConn R := by
  rw [spinConnFromCurv_def, ymRadialConn_def]

/-- Characterization of `secondBianchiHolds`. -/
@[simp]
theorem secondBianchiHolds_iff {d : ℕ} (U : Set (E d))
    (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) :
    secondBianchiHolds U R ↔
      ∀ x ∈ U, extDeriv R x + algBracketWedge (spinConnFromCurv R x) (R x) = 0 := by
  rw [secondBianchiHolds_def, ymBianchiHolds_iff, spinConnFromCurv_eq_ymRadialConn]
  refine forall₂_congr fun x _ ↦ ?_
  rw [comp_mul_one_eq_self]

/-- Coordinate component formula for radial spin-connection reconstruction (`\eqref{rm}`):
`ω^a_{bμ}(x) = ∫_0^1 t ∑_ν x^ν R^a_{bνμ}(t x) dt`. -/
theorem connComponent_spinConnFromCurv_apply_basisFun {d : ℕ}
    {R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)} {x : E d}
    (hR : ContinuousOn R (segment ℝ (0 : E d) x)) (a b μ : Fin d) :
    connComponent (spinConnFromCurv R) a b x ![EuclideanSpace.basisFun (Fin d) ℝ μ] =
      ∫ t in (0 : ℝ)..1, t • ∑ ν : Fin d,
        x ν • curvComponent R a b (t • x)
          ![EuclideanSpace.basisFun (Fin d) ℝ ν, EuclideanSpace.basisFun (Fin d) ℝ μ] := by
  have hmaps : MapsTo (fun t : ℝ ↦ t • x) (Icc 0 1) (segment ℝ (0 : E d) x) := fun t ht ↦ by
    simpa only [AffineMap.lineMap_apply_module', sub_zero, smul_zero, add_zero] using
      lineMap_mem_segment ℝ (0 : E d) x ht
  have hint_R : IntervalIntegrable (fun t : ℝ ↦ t • ∑ ν : Fin d,
      x ν • R (t • x) ![EuclideanSpace.basisFun (Fin d) ℝ ν,
        EuclideanSpace.basisFun (Fin d) ℝ μ]) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    refine continuousOn_id.smul (continuousOn_finsetSum Finset.univ fun ν _ ↦ ?_)
    have hevν : ContinuousOn (fun t : ℝ ↦ R (t • x)
        ![EuclideanSpace.basisFun (Fin d) ℝ ν, EuclideanSpace.basisFun (Fin d) ℝ μ])
        (Icc 0 1) := by
      let ev2 := ContinuousAlternatingMap.apply ℝ (E d) (E d →L[ℝ] E d)
        ![EuclideanSpace.basisFun (Fin d) ℝ ν, EuclideanSpace.basisFun (Fin d) ℝ μ]
      exact ev2.continuous.comp_continuousOn
        (hR.comp (continuous_id.smul continuous_const).continuousOn hmaps)
    exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ x ν) (Icc 0 1)).smul hevν
  have hcomm2 := ContinuousLinearMap.intervalIntegral_comp_comm (matEntryCLM a b) hint_R
  rw [connComponent_apply, ← matEntryCLM_apply]
  have hsym : (spinConnFromCurv R x) ![EuclideanSpace.basisFun (Fin d) ℝ μ] =
      (ymRadialConn R x) ![EuclideanSpace.basisFun (Fin d) ℝ μ] := by
    rw [spinConnFromCurv_eq_ymRadialConn]
  rw [hsym, ymRadialConn_apply_basisFun hR μ, ← hcomm2]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [_root_.map_smul, _root_.map_sum, curvComponent_apply, ← matEntryCLM_apply]

end BianchiDefinitions

section ComponentIdentities

private lemma matEntryCLM_mul_apply {d : ℕ} (a b : Fin d) (T S : E d →L[ℝ] E d) :
    matEntryCLM a b (T * S) = ∑ c : Fin d, matEntryCLM a c T * matEntryCLM c b S := by
  rw [matEntryCLM_apply]
  change T (S (EuclideanSpace.basisFun (Fin d) ℝ b)) a =
    ∑ c : Fin d, matEntryCLM a c T * matEntryCLM c b S
  conv_lhs => rw [eq_sum_basisFun (S (EuclideanSpace.basisFun (Fin d) ℝ b))]
  simp only [_root_.map_sum, _root_.map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matEntryCLM_apply]
  refine Finset.sum_congr rfl fun c _ ↦ mul_comm _ _

private lemma matEntryCLM_wedgeMul_apply {d r s : ℕ}
    (φ : E d [⋀^Fin r]→L[ℝ] (E d →L[ℝ] E d))
    (ψ : E d [⋀^Fin s]→L[ℝ] (E d →L[ℝ] E d)) (w : Fin (r + s) → E d) (a b : Fin d) :
    matEntryCLM a b (wedgeMul φ ψ w) =
      ∑ c : Fin d, wedge ((matEntryCLM a c).compContinuousAlternatingMap φ)
        ((matEntryCLM c b).compContinuousAlternatingMap ψ) w := by
  simp only [wedgeMul_def, wedge_def, pairedWedge_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply]
  rw [map_smul, _root_.map_sum]
  simp only [Units.smul_def, map_zsmul, matEntryCLM_mul_apply, Finset.smul_sum]
  exact Finset.sum_comm

private lemma matEntryCLM_algBracketWedge_apply {d : ℕ}
    (ω : E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d))
    (R : E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) (v : Fin (1 + 2) → E d) (a b : Fin d) :
    matEntryCLM a b (algBracketWedge ω R v) =
      ∑ c : Fin d,
        (wedge ((matEntryCLM a c).compContinuousAlternatingMap ω)
            ((matEntryCLM c b).compContinuousAlternatingMap R) v -
          wedge ((matEntryCLM a c).compContinuousAlternatingMap R)
            ((matEntryCLM c b).compContinuousAlternatingMap ω) v) := by
  have hcast : v ∘ Fin.cast (Nat.add_comm 2 1) = v := funext fun i ↦ congrArg v (Fin.ext rfl)
  rw [algBracketWedge_eq_graded_commutator, hcast, map_add, map_smul,
    matEntryCLM_wedgeMul_apply, matEntryCLM_wedgeMul_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [show (-1 : ℝ) ^ (1 * 2 + 1) = -1 by norm_num, neg_one_smul, sub_eq_add_neg]

private lemma eq_zero_iff_matEntryCLM {d k : ℕ}
    (Φ : E d [⋀^Fin k]→L[ℝ] (E d →L[ℝ] E d)) :
    Φ = 0 ↔ ∀ a b : Fin d, (matEntryCLM a b).compContinuousAlternatingMap Φ = 0 := by
  refine ⟨fun h a b ↦ by rw [h]; ext v; simp, fun h ↦ ?_⟩
  refine ContinuousAlternatingMap.ext fun v ↦ ContinuousLinearMap.ext fun y ↦ PiLp.ext fun a ↦ ?_
  conv_lhs => rw [eq_sum_basisFun y]
  simp only [_root_.map_sum, _root_.map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coe_zero, Pi.zero_apply,
    zero_apply, WithLp.ofLp_zero]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have hab := congrArg (fun β : E d [⋀^Fin k]→L[ℝ] ℝ ↦ β v) (h a b)
  simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    matEntryCLM_apply, coe_zero, Pi.zero_apply] at hab
  rw [hab, mul_zero]

/-- Component equivalence for the second Bianchi identity (`\eqref{2nd}`):
`dR^a_b + ∑ c, (ω^a_c ∧ R^c_b - R^a_c ∧ ω^c_b) = 0`, where `ω = spinConnFromCurv R`. -/
theorem secondBianchiHolds_iff_components {d : ℕ} {U : Set (E d)} (hUo : IsOpen U)
    {R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)} (hR : DifferentiableOn ℝ R U) :
    secondBianchiHolds U R ↔
      ∀ x ∈ U, ∀ a b : Fin d,
        extDeriv (curvComponent R a b) x +
          ∑ c : Fin d,
            (wedge (connComponent (spinConnFromCurv R) a c x) (curvComponent R c b x) -
              wedge (curvComponent R a c x) (connComponent (spinConnFromCurv R) c b x)) = 0 := by
  rw [secondBianchiHolds_iff]
  refine forall₂_congr fun x hx ↦ ?_
  have hRx : DifferentiableAt ℝ R x := hR.differentiableAt (hUo.mem_nhds hx)
  rw [eq_zero_iff_matEntryCLM]
  refine forall₂_congr fun a b ↦ ?_
  have hcomp :
      (matEntryCLM a b).compContinuousAlternatingMap
          (extDeriv R x + algBracketWedge (spinConnFromCurv R x) (R x)) =
        extDeriv (curvComponent R a b) x +
          ∑ c : Fin d,
            (wedge (connComponent (spinConnFromCurv R) a c x) (curvComponent R c b x) -
              wedge (curvComponent R a c x) (connComponent (spinConnFromCurv R) c b x)) := by
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hcurv : (fun y ↦ (matEntryCLM a b).compContinuousAlternatingMap (R y)) =
        curvComponent R a b :=
      funext fun y ↦ (curvComponent_def R a b y).symm
    have hd : (matEntryCLM a b).compContinuousAlternatingMap (extDeriv R x) =
        extDeriv (curvComponent R a b) x := by
      rw [← hcurv, (matEntryCLM a b).extDeriv_compContinuousAlternatingMap hRx]
    simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      ContinuousAlternatingMap.add_apply, map_add]
    have hd_v := congrArg (fun β : E d [⋀^Fin 3]→L[ℝ] ℝ ↦ β v) hd
    simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply] at hd_v
    rw [hd_v, matEntryCLM_algBracketWedge_apply]
    simp only [connComponent_def, curvComponent_def, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.sub_apply]
  rw [hcomp]

private lemma pairedWedge_appMul_proj_apply {d k l : ℕ}
    (A : E d [⋀^Fin k]→L[ℝ] (E d →L[ℝ] E d)) (B : E d [⋀^Fin l]→L[ℝ] E d)
    (a : Fin d) (v : Fin (k + l) → E d) :
    (pairedWedge appMul appMul.continuous₂ A B v) a =
      ∑ b : Fin d, wedge ((matEntryCLM a b).compContinuousAlternatingMap A)
        ((EuclideanSpace.proj b).compContinuousAlternatingMap B) v := by
  have expand (T : E d →L[ℝ] E d) (u : E d) :
      T u a = ∑ b : Fin d, matEntryCLM a b T * u b := by
    conv_lhs => rw [eq_sum_basisFun u]
    simp only [_root_.map_sum, _root_.map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matEntryCLM_apply]
    refine Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  simp only [pairedWedge_apply, wedge_def, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    EuclideanSpace.coe_proj, Units.smul_def, zsmul_eq_mul]
  rw [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, appMul_apply, expand,
    Finset.mul_sum]
  exact Finset.sum_comm

/-- Component equivalence for the first Bianchi identity (`\eqref{1st}`):
`∑ b, R^a_b ∧ e^b = 0` on `U`, where `e = vielbeinFromCurv R`. -/
theorem firstBianchiHolds_iff_components {d : ℕ}
    (R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) (U : Set (E d)) :
    firstBianchiHolds R U ↔
      ∀ x ∈ U, ∀ a : Fin d,
        ∑ b : Fin d,
          wedge (curvComponent R a b x) (vielbeinForm (vielbeinFromCurv R) b x) = 0 := by
  rw [firstBianchiHolds_iff]
  refine forall₂_congr fun x _ ↦ ?_
  constructor
  · intro h a
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv := congrArg (fun β : E d [⋀^Fin 3]→L[ℝ] E d ↦ β v a) h
    simp only [coe_zero, Pi.zero_apply, WithLp.ofLp_zero] at hv
    rw [pairedWedge_appMul_proj_apply] at hv
    simpa only [curvComponent_def, vielbeinForm_def, ContinuousAlternatingMap.sum_apply,
      coe_zero, Pi.zero_apply] using hv
  · intro h
    refine ContinuousAlternatingMap.ext fun v ↦ PiLp.ext fun a ↦ ?_
    have ha := congrArg (fun β : E d [⋀^Fin 3]→L[ℝ] ℝ ↦ β v) (h a)
    simp only [curvComponent_def, vielbeinForm_def, ContinuousAlternatingMap.sum_apply,
      coe_zero, Pi.zero_apply] at ha
    rw [← pairedWedge_appMul_proj_apply] at ha
    simpa only [coe_zero, Pi.zero_apply, WithLp.ofLp_zero] using ha

end ComponentIdentities

section CartanStructureAndLieTorsion

private lemma pairedWedge_wedgeMul_assoc {E F A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedRing A] [NormedAlgebra ℝ A]
    (μ : A →L[ℝ] F →L[ℝ] F) (hμ_assoc : ∀ a b c, μ (a * b) c = μ a (μ b c))
    (α β : E [⋀^Fin 1]→L[ℝ] A) (γ : E [⋀^Fin 1]→L[ℝ] F) (v : Fin 3 → E) :
    pairedWedge μ μ.continuous₂ (wedgeMul α β) γ v =
      pairedWedge μ μ.continuous₂ α (pairedWedge μ μ.continuous₂ β γ) v := by
  have ha := pairedWedge_assoc (ContinuousLinearMap.mul ℝ A) μ μ μ
    (ContinuousLinearMap.mul ℝ A).continuous₂ μ.continuous₂ μ.continuous₂ μ.continuous₂
    hμ_assoc α β γ v
  have hcast : v ∘ Fin.cast (Nat.add_assoc 1 1 1).symm = v :=
    funext fun i ↦ congrArg v (Fin.ext rfl)
  rw [wedgeMul_def, ha, hcast]

/-- Cartan structure / covariant exterior derivative of torsion identity:
for `C²` forms `ω, e` on an open set `U`,
`d(de + ω ∧ e) + ω ∧ (de + ω ∧ e) = R(ω) ∧ e`, where `R(ω) = curvFromSpinConn ω`. -/
theorem extDeriv_torsion_add_wedge_eq_curv_wedge {d : ℕ} {U : Set (E d)} (hUo : IsOpen U)
    {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)}
    {e : E d → E d [⋀^Fin 1]→L[ℝ] E d}
    (hω : ContDiffOn ℝ 2 ω U) (he : ContDiffOn ℝ 2 e U) {x : E d} (hx : x ∈ U) :
    extDeriv (fun y ↦ extDeriv e y + pairedWedge appMul appMul.continuous₂ (ω y) (e y)) x +
        pairedWedge appMul appMul.continuous₂ (ω x)
          (extDeriv e x + pairedWedge appMul appMul.continuous₂ (ω x) (e x)) =
      pairedWedge appMul appMul.continuous₂ (curvFromSpinConn ω x) (e x) := by
  have hω_at : ContDiffAt ℝ 2 ω x := hω.contDiffAt (hUo.mem_nhds hx)
  have he_at : ContDiffAt ℝ 2 e x := he.contDiffAt (hUo.mem_nhds hx)
  have hω_diff : DifferentiableAt ℝ ω x := hω_at.differentiableAt (by norm_num)
  have he_diff : DifferentiableAt ℝ e x := he_at.differentiableAt (by norm_num)
  have hde_diff : DifferentiableAt ℝ (extDeriv e) x :=
    differentiableAt_extDeriv_of_contDiffAt he_at
  have hωe_diff : DifferentiableAt ℝ
      (fun y ↦ pairedWedge appMul appMul.continuous₂ (ω y) (e y)) x :=
    (differentiableAt_const appMul).pairedWedge hω_diff he_diff
  have hdd_e : extDeriv (extDeriv e) x = 0 :=
    extDeriv_extDeriv_apply he_at (by simp [minSmoothness_of_isRCLikeNormedField])
  have hassoc : ∀ v : Fin 3 → E d,
      pairedWedge appMul appMul.continuous₂ (wedgeMul (ω x) (ω x)) (e x) v =
        pairedWedge appMul appMul.continuous₂ (ω x)
          (pairedWedge appMul appMul.continuous₂ (ω x) (e x)) v :=
    pairedWedge_wedgeMul_assoc appMul (fun _ _ _ ↦ by simp only [appMul_apply]; rfl)
      (ω x) (ω x) (e x)
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hcast1 : v ∘ Fin.cast (show 1 + 1 + 1 = 1 + 1 + 1 by omega) = v :=
    funext fun i ↦ congrArg v (Fin.ext rfl)
  rw [ContinuousAlternatingMap.add_apply, extDeriv_fun_add hde_diff hωe_diff,
    ContinuousAlternatingMap.add_apply, hdd_e, coe_zero, Pi.zero_apply, zero_add,
    extDeriv_pairedWedge appMul hω_diff he_diff v, hcast1,
    pairedWedge_add_right appMul appMul.continuous₂, ContinuousAlternatingMap.add_apply,
    curvFromSpinConn_def, pairedWedge_add_left appMul appMul.continuous₂,
    ContinuousAlternatingMap.add_apply, hassoc v, pow_one, neg_one_smul, add_assoc,
    neg_add_cancel_left]

/-- Forward/backward compatibility on star-convex open `U ∋ 0`: for a `C²` Fock–Schwinger
spin connection `ω`, `spinConnFromCurv (curvFromSpinConn ω) x = ω x`. -/
theorem spinConnFromCurv_curvFromSpinConn {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} (hω : ContDiffOn ℝ 2 ω U)
    (hfs : IsFockSchwingerForm ω U) {x : E d} (hx : x ∈ U) :
    spinConnFromCurv (curvFromSpinConn ω) x = ω x := by
  rw [spinConnFromCurv_eq_ymRadialConn, curvFromSpinConn_eq_ymFieldStrength]
  have hfs' : IsFockSchwinger ω U :=
    (isFockSchwinger_iff ω U).mpr ((isFockSchwingerForm_iff ω U).mp hfs)
  exact ymRadialConn_ymFieldStrength 1 hs hUo hω hfs' hx

/-- Forward/backward compatibility on star-convex open `U ∋ 0`: for a `C²` curvature 2-form
`R` satisfying `secondBianchiHolds U R`, `curvFromSpinConn (spinConnFromCurv R) x = R x`. -/
theorem curvFromSpinConn_spinConnFromCurv {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {R : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)} (hR : ContDiffOn ℝ 2 R U)
    (hB : secondBianchiHolds U R) {x : E d} (hx : x ∈ U) :
    curvFromSpinConn (spinConnFromCurv R) x = R x := by
  rw [curvFromSpinConn_eq_ymFieldStrength, spinConnFromCurv_eq_ymRadialConn]
  rw [secondBianchiHolds_def] at hB
  exact ymFieldStrength_ymRadialConn 1 hs hUo hR hB hx

/-- Any `C²` Fock–Schwinger spin connection `ω` on a star-convex open `U ∋ 0` induces a
curvature `curvFromSpinConn ω` satisfying `secondBianchiHolds U`. -/
theorem secondBianchiHolds_curvFromSpinConn {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} (hω : ContDiffOn ℝ 2 ω U)
    (hfs : IsFockSchwingerForm ω U) :
    secondBianchiHolds U (curvFromSpinConn ω) := by
  rw [secondBianchiHolds_def, curvFromSpinConn_eq_ymFieldStrength]
  have hfs' : IsFockSchwinger ω U :=
    (isFockSchwinger_iff ω U).mpr ((isFockSchwingerForm_iff ω U).mp hfs)
  exact ymFieldStrength_bianchi one_mul_comm_end hs hUo hω hfs'

private lemma eqOn_vielbeinFromSpinConn_of_eqOn {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) {ω₁ ω₂ : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)}
    (h : EqOn ω₁ ω₂ U) :
    EqOn (vielbeinFromSpinConn ω₁) (vielbeinFromSpinConn ω₂) U := fun x hx ↦ by
  have hint :
      (∫ t in (0 : ℝ)..1, t • evalSpinConnCLM d (ω₁ (t • x)) x) =
        ∫ t in (0 : ℝ)..1, t • evalSpinConnCLM d (ω₂ (t • x)) x := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [h (mem_starConvex_ray hs hx ht)]
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv, vielbeinFromSpinConn_def, vielbeinFromSpinConn_def, vielbeinOfCLM_apply,
    vielbeinOfCLM_apply]
  congr 2

/-- Compatibility of reconstructed vielbeins for Fock–Schwinger connections:
`vielbeinFromCurv (curvFromSpinConn ω) x = vielbeinFromSpinConn ω x`. -/
theorem vielbeinFromCurv_curvFromSpinConn {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} (hω : ContDiffOn ℝ 2 ω U)
    (hfs : IsFockSchwingerForm ω U) {x : E d} (hx : x ∈ U) :
    vielbeinFromCurv (curvFromSpinConn ω) x = vielbeinFromSpinConn ω x := by
  have h12 : ((1 : ℕ∞) : WithTop ℕ∞) + 1 = 2 := by norm_cast
  have hR_cont : ContinuousOn (curvFromSpinConn ω) U := by
    have hω1 : ContDiffOn ℝ (1 : ℕ∞) (extDeriv ω) U :=
      contDiffOn_extDeriv_of_succ hUo (by simpa only [h12] using hω)
    have h2 : ContDiffOn ℝ 2 (fun y ↦ wedgeMul (ω y) (ω y)) U := by
      simp_rw [wedgeMul_def]
      exact contDiffOn_const.pairedWedge hω hω
    have hcur : curvFromSpinConn ω = fun y ↦ extDeriv ω y + wedgeMul (ω y) (ω y) :=
      funext (curvFromSpinConn_def ω)
    rw [hcur]
    exact hω1.continuousOn.add h2.continuousOn
  rw [← vielbeinFromSpinConn_spinConnFromCurv hs hR_cont hx]
  exact eqOn_vielbeinFromSpinConn_of_eqOn hs
    (fun y hy ↦ spinConnFromCurv_curvFromSpinConn hs hUo hω hfs hy) hx

/-- Characterization of `firstBianchiHolds (curvFromSpinConn ω) U` via
`vielbeinFromSpinConn` (`main.tex:484-488`). -/
theorem firstBianchiHolds_curvFromSpinConn_iff {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} (hω : ContDiffOn ℝ 2 ω U)
    (hfs : IsFockSchwingerForm ω U) :
    firstBianchiHolds (curvFromSpinConn ω) U ↔
      ∀ x ∈ U,
        pairedWedge appMul appMul.continuous₂ (curvFromSpinConn ω x)
          (vielbeinFromSpinConn ω x) = 0 := by
  rw [firstBianchiHolds_iff]
  refine forall₂_congr fun x hx ↦ ?_
  rw [vielbeinFromCurv_curvFromSpinConn hs hUo hω hfs hx]

private lemma curryLeft_torsion_vielbeinFromSpinConn_eq_zero {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} (hω : ContDiffOn ℝ 2 ω U)
    (hfs : IsFockSchwingerForm ω U) {y : E d} (hy : y ∈ U) :
    (extDeriv (vielbeinFromSpinConn ω) y +
      pairedWedge appMul appMul.continuous₂ (ω y)
        (vielbeinFromSpinConn ω y)).curryLeft y = 0 := by
  have h2cast : ((2 : ℕ∞) : WithTop ℕ∞) = 2 := by norm_cast
  have he2 : ContDiffOn ℝ 2 (vielbeinFromSpinConn ω) U :=
    contDiffOn_vielbeinFromSpinConn hs hUo (n := (2 : ℕ∞)) (by simpa only [h2cast] using hω)
  have he_diff : DifferentiableAt ℝ (vielbeinFromSpinConn ω) y :=
    (he2.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hy)
  have hcur_e : ∀ z ∈ U,
      (vielbeinFromSpinConn ω z).curryLeft z = constOfIsEmpty ℝ (E d) (Fin 0) z :=
    fun z hz ↦ by
      refine ContinuousAlternatingMap.ext fun w ↦ ?_
      have hw : Matrix.vecCons z w = ![z] := by ext i; fin_cases i; rfl
      rw [curryLeft_apply_apply, hw, vielbeinFromSpinConn_curryLeft hs hfs hz]
      rfl
  have hev : (fun z ↦ (vielbeinFromSpinConn ω z).curryLeft z) =ᶠ[𝓝 y]
      fun z ↦ constOfIsEmpty ℝ (E d) (Fin 0) z :=
    eventually_of_mem (hUo.mem_nhds hy) hcur_e
  have hd_cur : ∀ v : Fin 1 → E d,
      extDeriv (fun z ↦ (vielbeinFromSpinConn ω z).curryLeft z) y v = v 0 := fun v ↦ by
    rw [hev.extDeriv_eq, extDeriv_constOfIsEmpty, ofSubsingleton_apply_apply, fderiv_fun_id,
      ContinuousLinearMap.id_apply]
  have hlie := lieDerivForm_id_vielbeinFromSpinConn_eq hs hUo (hω.of_le (by norm_num)) hy
  rw [lieDerivForm_eq_curryLeft_extDeriv_add he_diff differentiableAt_id] at hlie
  simp only [id_eq] at hlie
  have hde_cur : (extDeriv (vielbeinFromSpinConn ω) y).curryLeft y =
      vielbeinOfCLM (fun z ↦ evalSpinConnCLM d (ω z) z) y := by
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv := congrArg (fun β : E d [⋀^Fin 1]→L[ℝ] E d ↦ β v) hlie
    rw [ContinuousAlternatingMap.add_apply, hd_cur v, vielbeinOfCLM_apply, _root_.add_apply,
      ContinuousLinearMap.id_apply] at hv
    rw [vielbeinOfCLM_apply]
    exact add_right_cancel (hv.trans (add_comm _ _))
  have hωy : (ω y).curryLeft y = 0 := (isFockSchwingerForm_iff ω U).mp hfs y hy
  have hwe_cur : (pairedWedge appMul appMul.continuous₂ (ω y)
      (vielbeinFromSpinConn ω y)).curryLeft y =
      -vielbeinOfCLM (fun z ↦ evalSpinConnCLM d (ω z) z) y := by
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hcl := curryLeft_pairedWedge appMul (ω y) (vielbeinFromSpinConn ω y) y v
    have h0left : pairedWedge appMul appMul.continuous₂ ((ω y).curryLeft y)
        (vielbeinFromSpinConn ω y) = 0 := by
      rw [hωy, pairedWedge_zero_left]
    simp only [h0left, coe_zero, Pi.zero_apply, zero_add, pow_one, neg_one_smul,
      pairedWedge_apply_zero_right] at hcl
    have hcur0 : (vielbeinFromSpinConn ω y).curryLeft y 0 = y := by
      have hc := congrArg (fun β : E d [⋀^Fin 0]→L[ℝ] E d ↦ β 0) (hcur_e y hy)
      simpa using hc
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hcl, ContinuousAlternatingMap.neg_apply, appMul_apply, hcur0, vielbeinOfCLM_apply,
      evalSpinConnCLM_apply, ← hv]
  rw [curryLeft_add, _root_.add_apply, hde_cur, hwe_cur, add_neg_cancel]

/-- Radial Lie derivative identity for torsion (`main.tex:489-495`):
for a `C²` Fock–Schwinger spin connection `ω` on a star-convex open neighborhood `U ∋ 0`,
`L_{\mathfrak r}(de + ω ∧ e) = i_{\mathfrak r}(R(ω) ∧ e)` where `e = vielbeinFromSpinConn ω`. -/
theorem lieDerivForm_torsion_vielbeinFromSpinConn {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} (hω : ContDiffOn ℝ 2 ω U)
    (hfs : IsFockSchwingerForm ω U) {x : E d} (hx : x ∈ U) :
    lieDerivForm id
        (fun y ↦ extDeriv (vielbeinFromSpinConn ω) y +
          pairedWedge appMul appMul.continuous₂ (ω y) (vielbeinFromSpinConn ω y)) x =
      (pairedWedge appMul appMul.continuous₂ (curvFromSpinConn ω x)
        (vielbeinFromSpinConn ω x)).curryLeft x := by
  let e := vielbeinFromSpinConn ω
  let T : E d → E d [⋀^Fin 2]→L[ℝ] E d :=
    fun y ↦ extDeriv e y + pairedWedge appMul appMul.continuous₂ (ω y) (e y)
  have h12 : ((1 : ℕ∞) : WithTop ℕ∞) + 1 = 2 := by norm_cast
  have h2cast : ((2 : ℕ∞) : WithTop ℕ∞) = 2 := by norm_cast
  have he2 : ContDiffOn ℝ 2 e U :=
    contDiffOn_vielbeinFromSpinConn hs hUo (n := (2 : ℕ∞)) (by simpa only [h2cast] using hω)
  have hde1 : ContDiffOn ℝ (1 : ℕ∞) (extDeriv e) U :=
    contDiffOn_extDeriv_of_succ hUo (by simpa only [h12] using he2)
  have hωe2 : ContDiffOn ℝ 2 (fun y ↦ pairedWedge appMul appMul.continuous₂ (ω y) (e y)) U :=
    contDiffOn_const.pairedWedge hω he2
  have hT_diff : DifferentiableAt ℝ T x :=
    ((hde1.differentiableOn one_ne_zero).add
      (hωe2.differentiableOn (by norm_num))).differentiableAt (hUo.mem_nhds hx)
  have hcur_T : ∀ y ∈ U, (T y).curryLeft y = 0 := fun y hy ↦
    curryLeft_torsion_vielbeinFromSpinConn_eq_zero hs hUo hω hfs hy
  have hev_T : (fun y ↦ (T y).curryLeft y) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    eventually_of_mem (hUo.mem_nhds hx) hcur_T
  have hd_curT : extDeriv (fun y ↦ (T y).curryLeft y) x = 0 := by
    rw [hev_T.extDeriv_eq, extDeriv_const, Pi.zero_apply]
  have hlie_T : lieDerivForm id T x = (extDeriv T x).curryLeft x := by
    rw [lieDerivForm_eq_curryLeft_extDeriv_add hT_diff differentiableAt_id]
    simp_rw [id_eq]
    rw [hd_curT, add_zero]
  have hωT_cur : (pairedWedge appMul appMul.continuous₂ (ω x) (T x)).curryLeft x = 0 := by
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hcl := curryLeft_pairedWedge appMul (ω x) (T x) x v
    have hωx : (ω x).curryLeft x = 0 := (isFockSchwingerForm_iff ω U).mp hfs x hx
    have h0left : pairedWedge appMul appMul.continuous₂ ((ω x).curryLeft x) (T x) = 0 := by
      rw [hωx, pairedWedge_zero_left]
    have h0right : pairedWedge appMul appMul.continuous₂ (ω x) ((T x).curryLeft x) = 0 := by
      rw [hcur_T x hx, pairedWedge_zero_right]
    simp only [h0left, h0right, coe_zero, Pi.zero_apply, smul_zero, add_zero] at hcl
    exact hcl
  have hcartan := congrArg (fun β : E d [⋀^Fin 3]→L[ℝ] E d ↦ β.curryLeft x)
    (extDeriv_torsion_add_wedge_eq_curv_wedge hUo hω he2 hx)
  change (extDeriv T x + pairedWedge appMul appMul.continuous₂ (ω x) (T x)).curryLeft x =
    (pairedWedge appMul appMul.continuous₂ (curvFromSpinConn ω x) (e x)).curryLeft x at hcartan
  rw [curryLeft_add, _root_.add_apply, hωT_cur, add_zero] at hcartan
  exact hlie_T.trans hcartan

/-- Equivalence between the first Bianchi identity (`\eqref{1st}`) and torsionless condition
(`\eqref{tsc}`, `main.tex:489-502`) for any `C²` Fock–Schwinger spin connection on a
star-convex open neighborhood `U ∋ 0`. -/
theorem firstBianchiHolds_curvFromSpinConn_iff_isTorsionlessWith {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} (hω : ContDiffOn ℝ 2 ω U)
    (hfs : IsFockSchwingerForm ω U) :
    firstBianchiHolds (curvFromSpinConn ω) U ↔
      IsTorsionlessWith ω (vielbeinFromSpinConn ω) U := by
  let e := vielbeinFromSpinConn ω
  let T : E d → E d [⋀^Fin 2]→L[ℝ] E d :=
    fun y ↦ extDeriv e y + pairedWedge appMul appMul.continuous₂ (ω y) (e y)
  have h12 : ((1 : ℕ∞) : WithTop ℕ∞) + 1 = 2 := by norm_cast
  have h2cast : ((2 : ℕ∞) : WithTop ℕ∞) = 2 := by norm_cast
  have he2 : ContDiffOn ℝ 2 e U :=
    contDiffOn_vielbeinFromSpinConn hs hUo (n := (2 : ℕ∞)) (by simpa only [h2cast] using hω)
  have hde1 : ContDiffOn ℝ (1 : ℕ∞) (extDeriv e) U :=
    contDiffOn_extDeriv_of_succ hUo (by simpa only [h12] using he2)
  have hωe2 : ContDiffOn ℝ 2 (fun y ↦ pairedWedge appMul appMul.continuous₂ (ω y) (e y)) U :=
    contDiffOn_const.pairedWedge hω he2
  have hT_diff : DifferentiableOn ℝ T U :=
    (hde1.differentiableOn one_ne_zero).add (hωe2.differentiableOn (by norm_num))
  rw [firstBianchiHolds_curvFromSpinConn_iff hs hUo hω hfs, isTorsionlessWith_iff]
  refine ⟨fun h1 x hx ↦ ?_, fun hT x hx ↦ ?_⟩
  · have hlie_zero : ∀ y ∈ U, lieDerivForm id T y = 0 := fun y hy ↦ by
      dsimp only [T]
      rw [lieDerivForm_torsion_vielbeinFromSpinConn hs hUo hω hfs hy, h1 y hy, curryLeft_zero]
      rfl
    exact eq_zero_of_lieDerivForm_id_eq_zero hs hUo hT_diff hlie_zero hx
  · have hT' : ∀ y ∈ U, T y = 0 := hT
    have hev_T : T =ᶠ[𝓝 x] fun _ ↦ 0 := eventually_of_mem (hUo.mem_nhds hx) hT'
    have hdT : extDeriv T x = 0 := by
      rw [hev_T.extDeriv_eq, extDeriv_const, Pi.zero_apply]
    have hcartan := extDeriv_torsion_add_wedge_eq_curv_wedge hUo hω he2 hx
    change extDeriv T x + pairedWedge appMul appMul.continuous₂ (ω x) (T x) =
      pairedWedge appMul appMul.continuous₂ (curvFromSpinConn ω x) (e x) at hcartan
    rw [hdT, hT' x hx, pairedWedge_zero_right, zero_add] at hcartan
    exact hcartan.symm

end CartanStructureAndLieTorsion

section CurvatureSpinConnBijections

private lemma isSkewAdjointForm_congr {k d : ℕ} {U : Set (E d)}
    {α₁ α₂ : E d → E d [⋀^Fin k]→L[ℝ] (E d →L[ℝ] E d)} (h : EqOn α₁ α₂ U) :
    IsSkewAdjointForm α₁ U ↔ IsSkewAdjointForm α₂ U := by
  simp only [isSkewAdjointForm_iff]
  refine ⟨fun h1 x hx v ↦ ?_, fun h2 x hx v ↦ ?_⟩
  · rw [← h hx]; exact h1 x hx v
  · rw [h hx]; exact h2 x hx v

private lemma isFockSchwingerForm_congr {d : ℕ} {U : Set (E d)}
    {ω₁ ω₂ : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} (h : EqOn ω₁ ω₂ U) :
    IsFockSchwingerForm ω₁ U ↔ IsFockSchwingerForm ω₂ U := by
  simp only [isFockSchwingerForm_iff]
  refine ⟨fun h1 x hx ↦ ?_, fun h2 x hx ↦ ?_⟩
  · rw [← h hx]; exact h1 x hx
  · rw [h hx]; exact h2 x hx

private lemma eqOn_curvFromSpinConn_of_eqOn {d : ℕ} {U : Set (E d)} (hUo : IsOpen U)
    {ω₁ ω₂ : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} (h : EqOn ω₁ ω₂ U) :
    EqOn (curvFromSpinConn ω₁) (curvFromSpinConn ω₂) U := fun x hx ↦ by
  have hev : ω₁ =ᶠ[𝓝 x] ω₂ := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hx, h⟩
  rw [curvFromSpinConn_def, curvFromSpinConn_def, hev.extDeriv_eq, h hx]

private lemma eqOn_spinConnFromCurv_of_eqOn {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) {R₁ R₂ : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)}
    (h : EqOn R₁ R₂ U) :
    EqOn (spinConnFromCurv R₁) (spinConnFromCurv R₂) U := fun _ hx ↦ by
  rw [spinConnFromCurv_def, spinConnFromCurv_def]
  exact poincareHomotopy_congr (h.mono (hs.segment_subset hx))

private lemma eqOn_vielbeinFromCurv_of_eqOn {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) {R₁ R₂ : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)}
    (h : EqOn R₁ R₂ U) :
    EqOn (vielbeinFromCurv R₁) (vielbeinFromCurv R₂) U := fun x hx ↦ by
  have hint :
      (∫ t in (0 : ℝ)..1, (t * (1 - t)) • evalCurvAt d (R₁ (t • x)) x) =
        ∫ t in (0 : ℝ)..1, (t * (1 - t)) • evalCurvAt d (R₂ (t • x)) x := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [h (mem_starConvex_ray hs hx ht)]
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv, vielbeinFromCurv_def, vielbeinFromCurv_def, vielbeinOfCLM_apply, vielbeinOfCLM_apply]
  congr 2

private lemma secondBianchiHolds_congr {d : ℕ} {U : Set (E d)} (hs : StarConvex ℝ (0 : E d) U)
    (hUo : IsOpen U) {R₁ R₂ : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)} (h : EqOn R₁ R₂ U) :
    secondBianchiHolds U R₁ ↔ secondBianchiHolds U R₂ := by
  simp only [secondBianchiHolds_iff]
  have hkey : ∀ {S₁ S₂ : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)}, EqOn S₁ S₂ U →
      (∀ x ∈ U, extDeriv S₁ x + algBracketWedge (spinConnFromCurv S₁ x) (S₁ x) = 0) →
      (∀ x ∈ U, extDeriv S₂ x + algBracketWedge (spinConnFromCurv S₂ x) (S₂ x) = 0) :=
    fun {S₁ S₂} hS hB x hx ↦ by
      have hev : S₁ =ᶠ[𝓝 x] S₂ := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hx, hS⟩
      rw [← hev.extDeriv_eq, ← eqOn_spinConnFromCurv_of_eqOn hs hS hx, ← hS hx]
      exact hB x hx
  exact ⟨hkey h, hkey h.symm⟩

private lemma firstBianchiHolds_congr {d : ℕ} {U : Set (E d)} (hs : StarConvex ℝ (0 : E d) U)
    {R₁ R₂ : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)} (h : EqOn R₁ R₂ U) :
    firstBianchiHolds R₁ U ↔ firstBianchiHolds R₂ U := by
  simp only [firstBianchiHolds_iff]
  refine ⟨fun h1 x hx ↦ ?_, fun h2 x hx ↦ ?_⟩
  · rw [← h hx, ← eqOn_vielbeinFromCurv_of_eqOn hs h hx]; exact h1 x hx
  · rw [h hx, eqOn_vielbeinFromCurv_of_eqOn hs h hx]; exact h2 x hx

private lemma isTorsionlessWith_vielbeinFromSpinConn_congr {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {ω₁ ω₂ : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} (h : EqOn ω₁ ω₂ U) :
    IsTorsionlessWith ω₁ (vielbeinFromSpinConn ω₁) U ↔
      IsTorsionlessWith ω₂ (vielbeinFromSpinConn ω₂) U := by
  simp only [isTorsionlessWith_iff]
  have he : EqOn (vielbeinFromSpinConn ω₁) (vielbeinFromSpinConn ω₂) U :=
    eqOn_vielbeinFromSpinConn_of_eqOn hs h
  have hkey : ∀ {α₁ α₂ : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)},
      EqOn α₁ α₂ U → EqOn (vielbeinFromSpinConn α₁) (vielbeinFromSpinConn α₂) U →
      (∀ x ∈ U, extDeriv (vielbeinFromSpinConn α₁) x +
        pairedWedge appMul appMul.continuous₂ (α₁ x) (vielbeinFromSpinConn α₁ x) = 0) →
      (∀ x ∈ U, extDeriv (vielbeinFromSpinConn α₂) x +
        pairedWedge appMul appMul.continuous₂ (α₂ x) (vielbeinFromSpinConn α₂ x) = 0) :=
    fun {α₁ α₂} hα hve hT x hx ↦ by
      have hev : vielbeinFromSpinConn α₁ =ᶠ[𝓝 x] vielbeinFromSpinConn α₂ :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hx, hve⟩
      rw [← hev.extDeriv_eq, ← hα hx, ← hve hx]
      exact hT x hx
  exact ⟨hkey h he, hkey h.symm he.symm⟩

/-- Section 4.2 bijection: on a star-convex open neighborhood `U ∋ 0`,
`C^∞` skew-adjoint curvature 2-forms satisfying the second Bianchi identity (`\eqref{2nd}`) are
bijective with `C^∞` skew-adjoint spin-connection 1-forms in Fock–Schwinger gauge. -/
def curvSpinConnBianchi2Equiv {d : ℕ} {U : Set (E d)} (hs : StarConvex ℝ (0 : E d) U)
    (hUo : IsOpen U) :
    { R : U → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d) //
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val R 0) U ∧
          IsSkewAdjointForm (Function.extend Subtype.val R 0) U ∧
          secondBianchiHolds U (Function.extend Subtype.val R 0) } ≃
      { ω : U → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d) //
          ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val ω 0) U ∧
            IsSkewAdjointForm (Function.extend Subtype.val ω 0) U ∧
            IsFockSchwingerForm (Function.extend Subtype.val ω 0) U } where
  toFun R :=
    ⟨fun x : U ↦ spinConnFromCurv (Function.extend Subtype.val R.1 0) x.1, by
      have heq : EqOn (Function.extend Subtype.val
          (fun x : U ↦ spinConnFromCurv (Function.extend Subtype.val R.1 0) x.1) 0)
          (spinConnFromCurv (Function.extend Subtype.val R.1 0)) U := fun x hx ↦
        Subtype.val_injective.extend_apply _ (0 : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d))
          ⟨x, hx⟩
      have hsmo : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (spinConnFromCurv (Function.extend Subtype.val R.1 0)) U :=
        contDiffOn_spinConnFromCurv hs hUo R.2.1
      have hskew : IsSkewAdjointForm (spinConnFromCurv (Function.extend Subtype.val R.1 0)) U :=
        isSkewAdjointForm_spinConnFromCurv hs R.2.2.1
      have hfs : IsFockSchwingerForm (spinConnFromCurv (Function.extend Subtype.val R.1 0)) U :=
        isFockSchwingerForm_spinConnFromCurv _ U
      exact ⟨hsmo.congr heq, (isSkewAdjointForm_congr heq).mpr hskew,
        (isFockSchwingerForm_congr heq).mpr hfs⟩⟩
  invFun ω :=
    ⟨fun x : U ↦ curvFromSpinConn (Function.extend Subtype.val ω.1 0) x.1, by
      have heq : EqOn (Function.extend Subtype.val
          (fun x : U ↦ curvFromSpinConn (Function.extend Subtype.val ω.1 0) x.1) 0)
          (curvFromSpinConn (Function.extend Subtype.val ω.1 0)) U := fun x hx ↦
        Subtype.val_injective.extend_apply _ (0 : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d))
          ⟨x, hx⟩
      have hsmo : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (curvFromSpinConn (Function.extend Subtype.val ω.1 0)) U :=
        contDiffOn_curvFromSpinConn hUo ω.2.1
      have hskew : IsSkewAdjointForm (curvFromSpinConn (Function.extend Subtype.val ω.1 0)) U :=
        isSkewAdjointForm_curvFromSpinConn hUo ω.2.2.1
      have hb2 : secondBianchiHolds U (curvFromSpinConn (Function.extend Subtype.val ω.1 0)) :=
        secondBianchiHolds_curvFromSpinConn hs hUo (ω.2.1.of_le (by norm_num)) ω.2.2.2
      exact ⟨hsmo.congr heq, (isSkewAdjointForm_congr heq).mpr hskew,
        (secondBianchiHolds_congr hs hUo heq).mpr hb2⟩⟩
  left_inv R := Subtype.ext <| funext fun x ↦ by
    dsimp only
    have heq : EqOn (Function.extend Subtype.val
        (fun y : U ↦ spinConnFromCurv (Function.extend Subtype.val R.1 0) y.1) 0)
        (spinConnFromCurv (Function.extend Subtype.val R.1 0)) U := fun y hy ↦
      Subtype.val_injective.extend_apply _ (0 : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) ⟨y, hy⟩
    rw [eqOn_curvFromSpinConn_of_eqOn hUo heq x.2,
      curvFromSpinConn_spinConnFromCurv hs hUo (R.2.1.of_le (by norm_num)) R.2.2.2 x.2,
      Subtype.val_injective.extend_apply R.1 (0 : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) x]
  right_inv ω := Subtype.ext <| funext fun x ↦ by
    dsimp only
    have heq : EqOn (Function.extend Subtype.val
        (fun y : U ↦ curvFromSpinConn (Function.extend Subtype.val ω.1 0) y.1) 0)
        (curvFromSpinConn (Function.extend Subtype.val ω.1 0)) U := fun y hy ↦
      Subtype.val_injective.extend_apply _ (0 : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) ⟨y, hy⟩
    rw [eqOn_spinConnFromCurv_of_eqOn hs heq x.2,
      spinConnFromCurv_curvFromSpinConn hs hUo (ω.2.1.of_le (by norm_num)) ω.2.2.2 x.2,
      Subtype.val_injective.extend_apply ω.1 (0 : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) x]

private theorem curvSpinConnBianchi2Equiv_apply_aux {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    (R : { R : U → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d) //
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val R 0) U ∧
        IsSkewAdjointForm (Function.extend Subtype.val R 0) U ∧
        secondBianchiHolds U (Function.extend Subtype.val R 0) }) (x : U) :
    (curvSpinConnBianchi2Equiv hs hUo R).1 x =
      spinConnFromCurv (Function.extend Subtype.val R.1 0) x.1 :=
  rfl

/-- Pointwise forward evaluation of `curvSpinConnBianchi2Equiv`. -/
@[simp]
theorem curvSpinConnBianchi2Equiv_apply {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    (R : { R : U → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d) //
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val R 0) U ∧
        IsSkewAdjointForm (Function.extend Subtype.val R 0) U ∧
        secondBianchiHolds U (Function.extend Subtype.val R 0) }) (x : U) :
    (curvSpinConnBianchi2Equiv hs hUo R).1 x =
      spinConnFromCurv (Function.extend Subtype.val R.1 0) x.1 :=
  curvSpinConnBianchi2Equiv_apply_aux hs hUo R x

private theorem curvSpinConnBianchi2Equiv_symm_apply_aux {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    (ω : { ω : U → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d) //
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val ω 0) U ∧
        IsSkewAdjointForm (Function.extend Subtype.val ω 0) U ∧
        IsFockSchwingerForm (Function.extend Subtype.val ω 0) U }) (x : U) :
    ((curvSpinConnBianchi2Equiv hs hUo).symm ω).1 x =
      curvFromSpinConn (Function.extend Subtype.val ω.1 0) x.1 :=
  rfl

/-- Pointwise inverse evaluation of `curvSpinConnBianchi2Equiv`. -/
@[simp]
theorem curvSpinConnBianchi2Equiv_symm_apply {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    (ω : { ω : U → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d) //
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val ω 0) U ∧
        IsSkewAdjointForm (Function.extend Subtype.val ω 0) U ∧
        IsFockSchwingerForm (Function.extend Subtype.val ω 0) U }) (x : U) :
    ((curvSpinConnBianchi2Equiv hs hUo).symm ω).1 x =
      curvFromSpinConn (Function.extend Subtype.val ω.1 0) x.1 :=
  curvSpinConnBianchi2Equiv_symm_apply_aux hs hUo ω x

/-- Theorem 1: on a star-convex open neighborhood `U ∋ 0`, `C^∞` skew-adjoint
curvature 2-forms satisfying the first and second Bianchi identities (`\eqref{1st}`,
`\eqref{2nd}`) are in bijection with `C^∞` skew-adjoint spin-connection 1-forms satisfying the
Fock–Schwinger gauge and torsionless conditions (`\eqref{tsc}`). -/
def curvSpinConnEquiv {d : ℕ} {U : Set (E d)} (hs : StarConvex ℝ (0 : E d) U)
    (hUo : IsOpen U) :
    { R : U → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d) //
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val R 0) U ∧
          IsSkewAdjointForm (Function.extend Subtype.val R 0) U ∧
          secondBianchiHolds U (Function.extend Subtype.val R 0) ∧
          firstBianchiHolds (Function.extend Subtype.val R 0) U } ≃
      { ω : U → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d) //
          ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val ω 0) U ∧
            IsSkewAdjointForm (Function.extend Subtype.val ω 0) U ∧
            IsFockSchwingerForm (Function.extend Subtype.val ω 0) U ∧
            IsTorsionlessWith (Function.extend Subtype.val ω 0)
              (vielbeinFromSpinConn (Function.extend Subtype.val ω 0)) U } where
  toFun R :=
    ⟨fun x : U ↦ spinConnFromCurv (Function.extend Subtype.val R.1 0) x.1, by
      have heq : EqOn (Function.extend Subtype.val
          (fun x : U ↦ spinConnFromCurv (Function.extend Subtype.val R.1 0) x.1) 0)
          (spinConnFromCurv (Function.extend Subtype.val R.1 0)) U := fun x hx ↦
        Subtype.val_injective.extend_apply _ (0 : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d))
          ⟨x, hx⟩
      have hsmo : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (Function.extend Subtype.val
            (fun x : U ↦ spinConnFromCurv (Function.extend Subtype.val R.1 0) x.1) 0) U :=
        (contDiffOn_spinConnFromCurv hs hUo R.2.1).congr heq
      have hskew : IsSkewAdjointForm
          (Function.extend Subtype.val
            (fun x : U ↦ spinConnFromCurv (Function.extend Subtype.val R.1 0) x.1) 0) U :=
        (isSkewAdjointForm_congr heq).mpr (isSkewAdjointForm_spinConnFromCurv hs R.2.2.1)
      have hfs : IsFockSchwingerForm
          (Function.extend Subtype.val
            (fun x : U ↦ spinConnFromCurv (Function.extend Subtype.val R.1 0) x.1) 0) U :=
        (isFockSchwingerForm_congr heq).mpr (isFockSchwingerForm_spinConnFromCurv _ U)
      have heq_curv : EqOn (curvFromSpinConn (Function.extend Subtype.val
          (fun x : U ↦ spinConnFromCurv (Function.extend Subtype.val R.1 0) x.1) 0))
          (Function.extend Subtype.val R.1 0) U := fun x hx ↦ by
        rw [eqOn_curvFromSpinConn_of_eqOn hUo heq hx,
          curvFromSpinConn_spinConnFromCurv hs hUo (R.2.1.of_le (by norm_num)) R.2.2.2.1 hx]
      have hb1 : firstBianchiHolds (curvFromSpinConn (Function.extend Subtype.val
          (fun x : U ↦ spinConnFromCurv (Function.extend Subtype.val R.1 0) x.1) 0)) U :=
        (firstBianchiHolds_congr hs heq_curv).mpr R.2.2.2.2
      exact ⟨hsmo, hskew, hfs, (firstBianchiHolds_curvFromSpinConn_iff_isTorsionlessWith hs hUo
        (hsmo.of_le (by norm_num)) hfs).mp hb1⟩⟩
  invFun ω :=
    ⟨fun x : U ↦ curvFromSpinConn (Function.extend Subtype.val ω.1 0) x.1, by
      have heq : EqOn (Function.extend Subtype.val
          (fun x : U ↦ curvFromSpinConn (Function.extend Subtype.val ω.1 0) x.1) 0)
          (curvFromSpinConn (Function.extend Subtype.val ω.1 0)) U := fun x hx ↦
        Subtype.val_injective.extend_apply _ (0 : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d))
          ⟨x, hx⟩
      have hsmo : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (Function.extend Subtype.val
            (fun x : U ↦ curvFromSpinConn (Function.extend Subtype.val ω.1 0) x.1) 0) U :=
        (contDiffOn_curvFromSpinConn hUo ω.2.1).congr heq
      have hskew : IsSkewAdjointForm
          (Function.extend Subtype.val
            (fun x : U ↦ curvFromSpinConn (Function.extend Subtype.val ω.1 0) x.1) 0) U :=
        (isSkewAdjointForm_congr heq).mpr (isSkewAdjointForm_curvFromSpinConn hUo ω.2.2.1)
      have hb2 : secondBianchiHolds U
          (Function.extend Subtype.val
            (fun x : U ↦ curvFromSpinConn (Function.extend Subtype.val ω.1 0) x.1) 0) :=
        (secondBianchiHolds_congr hs hUo heq).mpr
          (secondBianchiHolds_curvFromSpinConn hs hUo (ω.2.1.of_le (by norm_num)) ω.2.2.2.1)
      have hb1 : firstBianchiHolds (curvFromSpinConn (Function.extend Subtype.val ω.1 0)) U :=
        (firstBianchiHolds_curvFromSpinConn_iff_isTorsionlessWith hs hUo
          (ω.2.1.of_le (by norm_num)) ω.2.2.2.1).mpr ω.2.2.2.2
      exact ⟨hsmo, hskew, hb2, (firstBianchiHolds_congr hs heq).mpr hb1⟩⟩
  left_inv R := Subtype.ext <| funext fun x ↦ by
    dsimp only
    have heq : EqOn (Function.extend Subtype.val
        (fun y : U ↦ spinConnFromCurv (Function.extend Subtype.val R.1 0) y.1) 0)
        (spinConnFromCurv (Function.extend Subtype.val R.1 0)) U := fun y hy ↦
      Subtype.val_injective.extend_apply _ (0 : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) ⟨y, hy⟩
    rw [eqOn_curvFromSpinConn_of_eqOn hUo heq x.2,
      curvFromSpinConn_spinConnFromCurv hs hUo (R.2.1.of_le (by norm_num)) R.2.2.2.1 x.2,
      Subtype.val_injective.extend_apply R.1 (0 : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) x]
  right_inv ω := Subtype.ext <| funext fun x ↦ by
    dsimp only
    have heq : EqOn (Function.extend Subtype.val
        (fun y : U ↦ curvFromSpinConn (Function.extend Subtype.val ω.1 0) y.1) 0)
        (curvFromSpinConn (Function.extend Subtype.val ω.1 0)) U := fun y hy ↦
      Subtype.val_injective.extend_apply _ (0 : E d → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d)) ⟨y, hy⟩
    rw [eqOn_spinConnFromCurv_of_eqOn hs heq x.2,
      spinConnFromCurv_curvFromSpinConn hs hUo (ω.2.1.of_le (by norm_num)) ω.2.2.2.1 x.2,
      Subtype.val_injective.extend_apply ω.1 (0 : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) x]

private theorem curvSpinConnEquiv_apply_aux {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    (R : { R : U → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d) //
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val R 0) U ∧
        IsSkewAdjointForm (Function.extend Subtype.val R 0) U ∧
        secondBianchiHolds U (Function.extend Subtype.val R 0) ∧
        firstBianchiHolds (Function.extend Subtype.val R 0) U }) (x : U) :
    (curvSpinConnEquiv hs hUo R).1 x =
      spinConnFromCurv (Function.extend Subtype.val R.1 0) x.1 :=
  rfl

/-- Pointwise forward evaluation of `curvSpinConnEquiv`. -/
@[simp]
theorem curvSpinConnEquiv_apply {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    (R : { R : U → E d [⋀^Fin 2]→L[ℝ] (E d →L[ℝ] E d) //
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val R 0) U ∧
        IsSkewAdjointForm (Function.extend Subtype.val R 0) U ∧
        secondBianchiHolds U (Function.extend Subtype.val R 0) ∧
        firstBianchiHolds (Function.extend Subtype.val R 0) U }) (x : U) :
    (curvSpinConnEquiv hs hUo R).1 x =
      spinConnFromCurv (Function.extend Subtype.val R.1 0) x.1 :=
  curvSpinConnEquiv_apply_aux hs hUo R x

private theorem curvSpinConnEquiv_symm_apply_aux {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    (ω : { ω : U → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d) //
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val ω 0) U ∧
        IsSkewAdjointForm (Function.extend Subtype.val ω 0) U ∧
        IsFockSchwingerForm (Function.extend Subtype.val ω 0) U ∧
        IsTorsionlessWith (Function.extend Subtype.val ω 0)
          (vielbeinFromSpinConn (Function.extend Subtype.val ω 0)) U }) (x : U) :
    ((curvSpinConnEquiv hs hUo).symm ω).1 x =
      curvFromSpinConn (Function.extend Subtype.val ω.1 0) x.1 :=
  rfl

/-- Pointwise inverse evaluation of `curvSpinConnEquiv`. -/
@[simp]
theorem curvSpinConnEquiv_symm_apply {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    (ω : { ω : U → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d) //
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val ω 0) U ∧
        IsSkewAdjointForm (Function.extend Subtype.val ω 0) U ∧
        IsFockSchwingerForm (Function.extend Subtype.val ω 0) U ∧
        IsTorsionlessWith (Function.extend Subtype.val ω 0)
          (vielbeinFromSpinConn (Function.extend Subtype.val ω 0)) U }) (x : U) :
    ((curvSpinConnEquiv hs hUo).symm ω).1 x =
      curvFromSpinConn (Function.extend Subtype.val ω.1 0) x.1 :=
  curvSpinConnEquiv_symm_apply_aux hs hUo ω x

end CurvatureSpinConnBijections

end Papers.arxiv_2309_09391
