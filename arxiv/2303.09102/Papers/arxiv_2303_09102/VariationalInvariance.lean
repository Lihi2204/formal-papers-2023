module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Dorodnitsyn, R. V. Kozlov, S. V.
   Meleshko, "Symmetries and first integrals for variational ODEs with delay", arXiv:2303.09102
   (v1), https://arxiv.org/abs/2303.09102v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09102.DelayUniformity
public import Papers.arxiv_2303_09102.VariationalCommutators

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Papers.arxiv_2303_09102.NoetherTheorems
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Invariance of Variational Equations for Delay Lagrangians

Symmetry inheritance criteria for the Elsgolts, horizontally variational, and locally extremal
equations under projectable uniform-delay symmetries, Lie algebra `L_{4.13}`, the extended
second-order Elsgolts operator annihilating divergences, autonomous time translation, and
divergence witnesses not annihilated by `horizVarDeriv`. Proved under standard Lean axioms.

## Main declarations

- `isDODESymmetryOn_elsgoltsDeriv`, `isDODESymmetry_elsgoltsDeriv`,
  `isDODESymmetryOn_elsgoltsDeriv_of_lagInvariance`,
  `isDODESymmetry_elsgoltsDeriv_of_lagInvariance`: symmetry criteria for the Elsgolts equation.
- `l413X1`, `l413X2`, `l413X3`, `l413X4`, `l413_projectable_and_delay`, `l413Domain`,
  `isOpen_l413Domain`, `l413Inv1`, `l413Inv2`, `contDiffAt_l413Inv1`, `contDiffAt_l413Inv2`,
  `prolongLag_l413_invariants`, `l413Lag`, `contDiffAt_l413Lag`, `prolongLag_l413Lag_eq_zero`,
  `lagInvarianceExpr_l413`, `lagInvarianceExpr_l413X3_ne_zero`, `l413DODEDomain`,
  `curveDODEJet_mem_l413DODEDomain`, `isDODESymmetryOn_l413`: Lie algebra `L_{4.13}`, delay
  invariants `I₁, I₂`, composite Lagrangian `L_Φ`, scaling defect under `X₃`, and Elsgolts
  invariance.
- `extendedElsgoltsDeriv`, `extendedElsgoltsDeriv_lag_eq_elsgoltsDeriv`,
  `extendedElsgoltsDeriv_totalDerivBar_eq_zero`, `extendedElsgoltsDeriv_shiftDiff2_eq_zero`,
  `extendedElsgoltsDeriv_add_divergence_eq_zero`,
  `extendedElsgoltsDeriv_sub_divergence_eq_zero`,
  `isDODESymmetry_elsgoltsDeriv_of_divergenceInvariance`: extended second-order Elsgolts operator
  annihilating differential and difference divergences and yielding divergence invariance.
- `isDODESymmetryOn_horizVarDeriv`, `isDODESymmetry_horizVarDeriv`: symmetry criteria for the
  horizontally variational equation under `η_t = 0`.
- `locallyExtremalExpr_eq_zero_of_eventuallyEq_zero`, `isDODESymmetryOn_locallyExtremalExpr`,
  `isDODESymmetry_locallyExtremalExpr`, `isDODESymmetry_locallyExtremalExpr_mixed`: symmetry
  criteria for the locally extremal equation and mixed-generator coupling.
- `autonomous_paramTrans_invariance`: invariance of autonomous delay Lagrangians under `∂_t`.
- `diffDivergencePotential`, `diffDivergenceLag`, `diffDivergenceLag_eq_totalDerivBar`,
  `elsgoltsDeriv_diffDivergenceLag`, `horizVarDeriv_diffDivergenceLag`,
  `horizVarDeriv_diffDivergenceLag_ne_zero`, `diffceDivergenceFlux`, `diffceDivergenceLag`,
  `diffceDivergenceLag_eq_shiftDiff2`, `elsgoltsDeriv_diffceDivergenceLag`,
  `horizVarDeriv_diffceDivergenceLag`, `horizVarDeriv_diffceDivergenceLag_ne_zero`: differential
  and difference divergence witnesses annihilated by `elsgoltsDeriv` but not `horizVarDeriv`.

## Source correspondence

`arxiv2.tex` (`arXiv:2303.09102v1`, Section 9):
- , , ,

- ,
- , ,
- ,

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2303_09102

private lemma hasDerivAt_lin (a b : ℝ) : HasDerivAt (fun h : ℝ ↦ a + h * b) b 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a

private lemma fderiv_apply_eq_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ f x v = deriv (fun h : ℝ ↦ f (x + h • v)) 0 := by
  have hγ : HasDerivAt (fun h : ℝ ↦ x + h • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  exact ((by simpa using hf.hasFDerivAt : HasFDerivAt f _ _).comp_hasDerivAt 0 hγ).deriv.symm

/-! ### 1. Invariance of the Elsgolts equation -/

/-- Jet-domain symmetry theorem for the Elsgolts equation under `δ/δu (X(L) + L D_t(ξ)) = 0` on
solutions of `δL/δu = 0`. -/
theorem isDODESymmetryOn_elsgoltsDeriv {S : Set DODEJet} {τ : ℝ}
    {X : Manifold.PointVectorField 1} {L : LagJet → ℝ} (hproj : IsProjectableSymmetry X)
    (hunif : PreservesUniformDelay τ (fun t ↦ xiCoeff X t 0))
    (hL0 : ∀ z ∈ S, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ → ContDiffAt ℝ 3 L (dodeToLag z))
    (hLp : ∀ z ∈ S, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ →
      ContDiffAt ℝ 3 L (dodeToLagPlus z))
    (hξ : ∀ z ∈ S, ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) z.2.1.1)
    (hηp : ∀ z ∈ S, ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.1.1, z.1.2.1))
    (hη0 : ∀ z ∈ S, ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1))
    (hηm : ∀ z ∈ S, ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.2.1, z.2.2.2.1))
    (hprop : ∀ z ∈ S, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ →
      elsgoltsDeriv L z = 0 → elsgoltsDeriv (lagInvarianceExpr X L) z = 0) :
    IsDODESymmetryOn S τ X (elsgoltsDeriv L) := by
  rw [isDODESymmetryOn_iff]; intro z hz htp htm hsol
  have hc := elsgoltsDeriv_lagInvarianceExpr hproj ((preservesUniformDelay_iff τ _).mp hunif)
    (by linarith) (by linarith) (hL0 z hz htp htm) (hLp z hz htp htm) (hξ z hz) (hηp z hz)
    (hη0 z hz) (hηm z hz)
  rw [hprop z hz htp htm hsol, hsol, mul_zero, add_zero] at hc; exact hc.symm

/-- Global symmetry theorem for the Elsgolts equation. -/
theorem isDODESymmetry_elsgoltsDeriv {τ : ℝ} {X : Manifold.PointVectorField 1} {L : LagJet → ℝ}
    (hproj : IsProjectableSymmetry X) (hunif : PreservesUniformDelay τ (fun t ↦ xiCoeff X t 0))
    (hL : ContDiff ℝ 3 L) (hξ : ContDiff ℝ 2 (fun s ↦ xiCoeff X s 0))
    (hη : ContDiff ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2))
    (hprop : ∀ z : DODEJet, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ →
      elsgoltsDeriv L z = 0 → elsgoltsDeriv (lagInvarianceExpr X L) z = 0) :
    IsDODESymmetry τ X (elsgoltsDeriv L) := by
  rw [isDODESymmetry_def]
  exact isDODESymmetryOn_elsgoltsDeriv hproj hunif (fun _ _ _ _ ↦ hL.contDiffAt)
    (fun _ _ _ _ ↦ hL.contDiffAt) (fun _ _ ↦ hξ.contDiffAt) (fun _ _ ↦ hη.contDiffAt)
    (fun _ _ ↦ hη.contDiffAt) (fun _ _ ↦ hη.contDiffAt) (fun z _ ↦ hprop z)

/-- Strict variational symmetry corollary on an open `LagJet` locus `U`. -/
theorem isDODESymmetryOn_elsgoltsDeriv_of_lagInvariance {U : Set LagJet} (hU : IsOpen U) {τ : ℝ}
    {X : Manifold.PointVectorField 1} {L : LagJet → ℝ} (hproj : IsProjectableSymmetry X)
    (hunif : PreservesUniformDelay τ (fun t ↦ xiCoeff X t 0)) (hL : ∀ p ∈ U, ContDiffAt ℝ 3 L p)
    (hξ : ContDiff ℝ 2 (fun s ↦ xiCoeff X s 0))
    (hη : ContDiff ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2))
    (hinv : ∀ p ∈ U, lagInvarianceExpr X L p = 0) :
    IsDODESymmetryOn {z | dodeToLag z ∈ U ∧ dodeToLagPlus z ∈ U} τ X (elsgoltsDeriv L) :=
  isDODESymmetryOn_elsgoltsDeriv hproj hunif (fun _ hz _ _ ↦ hL _ hz.1)
    (fun _ hz _ _ ↦ hL _ hz.2) (fun _ _ ↦ hξ.contDiffAt) (fun _ _ ↦ hη.contDiffAt)
    (fun _ _ ↦ hη.contDiffAt) (fun _ _ ↦ hη.contDiffAt) fun _ hz _ _ _ ↦
    elsgoltsDeriv_eq_zero_of_eventuallyEq_zero
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hz.1) hinv)
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hz.2) hinv)

/-- Global strict variational symmetry corollary for the Elsgolts equation. -/
theorem isDODESymmetry_elsgoltsDeriv_of_lagInvariance {τ : ℝ} {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} (hproj : IsProjectableSymmetry X)
    (hunif : PreservesUniformDelay τ (fun t ↦ xiCoeff X t 0)) (hL : ContDiff ℝ 3 L)
    (hξ : ContDiff ℝ 2 (fun s ↦ xiCoeff X s 0))
    (hη : ContDiff ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2))
    (hinv : ∀ p : LagJet, lagInvarianceExpr X L p = 0) :
    IsDODESymmetry τ X (elsgoltsDeriv L) :=
  isDODESymmetry_elsgoltsDeriv hproj hunif hL hξ hη fun _ _ _ _ ↦
    elsgoltsDeriv_eq_zero_of_eventuallyEq_zero
      (Filter.Eventually.of_forall hinv) (Filter.Eventually.of_forall hinv)

/-! ### 2. Lie algebra `L_{4.13}` and non-variational Elsgolts scaling symmetry -/

/-- Generator `X₁ = ∂_u` of the four-dimensional Lie algebra `L_{4.13}`. -/
def l413X1 : Manifold.PointVectorField 1 := Manifold.PointVectorField.coordBasis (0 : Fin 1)

/-- Generator `X₂ = ∂_t` of the four-dimensional Lie algebra `L_{4.13}`. -/
def l413X2 : Manifold.PointVectorField 1 := Manifold.PointVectorField.paramTrans 1

/-- Generator `X₃ = t ∂_t` of the four-dimensional Lie algebra `L_{4.13}`. -/
def l413X3 : Manifold.PointVectorField 1 := Manifold.PointVectorField.paramScale 1

/-- Generator `X₄ = u ∂_u` of the four-dimensional Lie algebra `L_{4.13}`. -/
def l413X4 : Manifold.PointVectorField 1 := mkProjectableSymmetry (fun _ ↦ 0) (fun _ u ↦ u)

lemma l413X1_def : l413X1 = Manifold.PointVectorField.coordBasis (0 : Fin 1) := by rfl
lemma l413X2_def : l413X2 = Manifold.PointVectorField.paramTrans 1 := by rfl
lemma l413X3_def : l413X3 = Manifold.PointVectorField.paramScale 1 := by rfl
lemma l413X4_def : l413X4 = mkProjectableSymmetry (fun _ ↦ 0) (fun _ u ↦ u) := by rfl

@[simp] lemma xiCoeff_l413X1 (t u : ℝ) : xiCoeff l413X1 t u = 0 := by
  rw [l413X1_def, xiCoeff_def, Manifold.PointVectorField.coordBasis_xi]
@[simp] lemma etaCoeff_l413X1 (t u : ℝ) : etaCoeff l413X1 t u = 1 := by
  rw [l413X1_def, etaCoeff_def, Manifold.PointVectorField.coordBasis_eta, Pi.single_eq_same]
@[simp] lemma xiCoeff_l413X2 (t u : ℝ) : xiCoeff l413X2 t u = 1 := by
  rw [l413X2_def, xiCoeff_def, Manifold.PointVectorField.paramTrans_xi]
@[simp] lemma etaCoeff_l413X2 (t u : ℝ) : etaCoeff l413X2 t u = 0 := by
  rw [l413X2_def, etaCoeff_def, Manifold.PointVectorField.paramTrans_eta]; rfl
@[simp] lemma xiCoeff_l413X3 (t u : ℝ) : xiCoeff l413X3 t u = t := by
  rw [l413X3_def, xiCoeff_def, Manifold.PointVectorField.paramScale_xi]
@[simp] lemma etaCoeff_l413X3 (t u : ℝ) : etaCoeff l413X3 t u = 0 := by
  rw [l413X3_def, etaCoeff_def, Manifold.PointVectorField.paramScale_eta]; rfl
@[simp] lemma xiCoeff_l413X4 (t u : ℝ) : xiCoeff l413X4 t u = 0 := by
  rw [l413X4_def, xiCoeff_mkProjectableSymmetry]
@[simp] lemma etaCoeff_l413X4 (t u : ℝ) : etaCoeff l413X4 t u = u := by
  rw [l413X4_def, etaCoeff_mkProjectableSymmetry]

/-- Projectability, time-ratio preservation, and uniform-delay preservation for `L_{4.13}`. -/
theorem l413_projectable_and_delay (τ : ℝ) :
    (IsProjectableSymmetry l413X1 ∧ IsProjectableSymmetry l413X2 ∧
      IsProjectableSymmetry l413X3 ∧ IsProjectableSymmetry l413X4) ∧
    (PreservesTimeRatio (fun t ↦ xiCoeff l413X1 t 0) ∧
      PreservesTimeRatio (fun t ↦ xiCoeff l413X2 t 0) ∧
      PreservesTimeRatio (fun t ↦ xiCoeff l413X3 t 0) ∧
      PreservesTimeRatio (fun t ↦ xiCoeff l413X4 t 0)) ∧
    (PreservesUniformDelay τ (fun t ↦ xiCoeff l413X1 t 0) ∧
      PreservesUniformDelay τ (fun t ↦ xiCoeff l413X2 t 0) ∧
      PreservesUniformDelay τ (fun t ↦ xiCoeff l413X3 t 0) ∧
      PreservesUniformDelay τ (fun t ↦ xiCoeff l413X4 t 0)) := by
  have hr : ∀ (a b : ℝ) (X : Manifold.PointVectorField 1), (∀ t, xiCoeff X t 0 = a * t + b) →
      PreservesTimeRatio (fun t ↦ xiCoeff X t 0) :=
    fun a b _ hξ ↦ (preservesTimeRatio_iff_affine _).mpr ⟨a, b, hξ⟩
  have hr1 := hr 0 0 l413X1 (by simp); have hr2 := hr 0 1 l413X2 (by simp)
  have hr3 := hr 1 0 l413X3 (by simp); have hr4 := hr 0 0 l413X4 (by simp)
  exact ⟨by simp, ⟨hr1, hr2, hr3, hr4⟩, ⟨hr1.preservesUniformDelay τ,
    hr2.preservesUniformDelay τ, hr3.preservesUniformDelay τ, hr4.preservesUniformDelay τ⟩⟩

private lemma totalDerivPt1_fst (t u v : ℝ) : totalDerivPt1 (fun s : ℝ × ℝ ↦ s.1) t u v = 1 := by
  rw [totalDerivPt1_def, fderiv_apply_eq_deriv (by fun_prop)]
  have h1 : (fun h : ℝ ↦ ((t, u) + h • ((1 : ℝ), v)).1) = fun h ↦ t + h * 1 := by ext; simp
  rw [h1, (hasDerivAt_lin t 1).deriv]

private lemma chi1_l413 (q : PtJet1) :
    chi1 l413X1 q = (0, 1, 0) ∧ chi1 l413X2 q = (1, 0, 0) ∧
      chi1 l413X3 q = (q.1, 0, -q.2.2) ∧ chi1 l413X4 q = (0, q.2.1, q.2.2) := by
  have h2 : ∀ t u v : ℝ, totalDerivPt1 (fun s : ℝ × ℝ ↦ s.2) t u v = v := fun t u v ↦ by
    rw [totalDerivPt1_def, fderiv_apply_eq_deriv (by fun_prop)]
    have h : (fun h : ℝ ↦ ((t, u) + h • ((1 : ℝ), v)).2) = fun h ↦ u + h * v := by ext; simp
    rw [h, (hasDerivAt_lin u v).deriv]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [chi1_def, zeta1_eq_totalDerivPt1] <;>
    simp [totalDerivPt1_fst, h2]

/-- Open regularity domain `u̇ ≠ 0 ∧ t - t⁻ ≠ 0` on `LagJet` for the `L_{4.13}` invariants. -/
def l413Domain : Set LagJet := {p : LagJet | p.1.2.2 ≠ 0 ∧ p.1.1 - p.2.1 ≠ 0}
lemma l413Domain_def : l413Domain = {p : LagJet | p.1.2.2 ≠ 0 ∧ p.1.1 - p.2.1 ≠ 0} := by rfl
@[simp] lemma mem_l413Domain_iff (p : LagJet) :
    p ∈ l413Domain ↔ p.1.2.2 ≠ 0 ∧ p.1.1 - p.2.1 ≠ 0 := by rfl

/-- Openness of the `L_{4.13}` regularity domain `l413Domain` in `LagJet`. -/
theorem isOpen_l413Domain : IsOpen l413Domain :=
  (isOpen_ne.preimage (by fun_prop)).inter (isOpen_ne.preimage (by fun_prop))

/-- First delay differential invariant `I₁ = (u - u⁻) / (u̇ (t - t⁻))` of `L_{4.13}`. -/
noncomputable def l413Inv1 (p : LagJet) : ℝ :=
  (p.1.2.1 - p.2.2.1) / (p.1.2.2 * (p.1.1 - p.2.1))

/-- Second delay differential invariant `I₂ = u̇⁻ / u̇` of `L_{4.13}`. -/
noncomputable def l413Inv2 (p : LagJet) : ℝ := p.2.2.2 / p.1.2.2

lemma l413Inv1_def (p : LagJet) :
    l413Inv1 p = (p.1.2.1 - p.2.2.1) / (p.1.2.2 * (p.1.1 - p.2.1)) := by rfl
lemma l413Inv2_def (p : LagJet) : l413Inv2 p = p.2.2.2 / p.1.2.2 := by rfl

/-- Local `ContDiffAt ℝ n` regularity of `l413Inv1` at any jet `p ∈ l413Domain`. -/
theorem contDiffAt_l413Inv1 {n : WithTop ℕ∞} {p : LagJet} (hp : p ∈ l413Domain) :
    ContDiffAt ℝ n l413Inv1 p := by
  change ContDiffAt ℝ n (fun q : LagJet ↦ (q.1.2.1 - q.2.2.1) / (q.1.2.2 * (q.1.1 - q.2.1))) p
  exact (by fun_prop : ContDiff ℝ n _).contDiffAt.div (by fun_prop) (mul_ne_zero hp.1 hp.2)

/-- Local `ContDiffAt ℝ n` regularity of `l413Inv2` at any jet `p ∈ l413Domain`. -/
theorem contDiffAt_l413Inv2 {n : WithTop ℕ∞} {p : LagJet} (hp : p ∈ l413Domain) :
    ContDiffAt ℝ n l413Inv2 p := by
  change ContDiffAt ℝ n (fun q : LagJet ↦ q.2.2.2 / q.1.2.2) p
  exact (by fun_prop : ContDiff ℝ n _).contDiffAt.div (by fun_prop) hp.1

private lemma fderiv_l413Inv1 {p : LagJet} (hp : p ∈ l413Domain) (d : LagJet) :
    fderiv ℝ l413Inv1 p d =
      ((d.1.2.1 - d.2.2.1) * (p.1.2.2 * (p.1.1 - p.2.1)) -
        (p.1.2.1 - p.2.2.1) * (d.1.2.2 * (p.1.1 - p.2.1) + p.1.2.2 * (d.1.1 - d.2.1))) /
        (p.1.2.2 * (p.1.1 - p.2.1)) ^ 2 := by
  rw [fderiv_apply_eq_deriv ((contDiffAt_l413Inv1 (n := 1) hp).differentiableAt (by norm_num)) d]
  have hd := ((hasDerivAt_lin p.1.2.1 d.1.2.1).fun_sub (hasDerivAt_lin p.2.2.1 d.2.2.1)).fun_div
    ((hasDerivAt_lin p.1.2.2 d.1.2.2).fun_mul
      ((hasDerivAt_lin p.1.1 d.1.1).fun_sub (hasDerivAt_lin p.2.1 d.2.1)))
    (by simpa using mul_ne_zero hp.1 hp.2)
  simpa [l413Inv1_def] using hd.deriv

private lemma fderiv_l413Inv2 {p : LagJet} (hp : p ∈ l413Domain) (d : LagJet) :
    fderiv ℝ l413Inv2 p d = (d.2.2.2 * p.1.2.2 - p.2.2.2 * d.1.2.2) / p.1.2.2 ^ 2 := by
  rw [fderiv_apply_eq_deriv ((contDiffAt_l413Inv2 (n := 1) hp).differentiableAt (by norm_num)) d]
  have hd := (hasDerivAt_lin p.2.2.2 d.2.2.2).fun_div
    (hasDerivAt_lin p.1.2.2 d.1.2.2) (by simpa using hp.1)
  simpa [l413Inv2_def] using hd.deriv

/-- All four generators of `L_{4.13}` annihilate both delay invariants `I₁` and `I₂`. -/
theorem prolongLag_l413_invariants {p : LagJet} (hp : p ∈ l413Domain) :
    (prolongLag l413X1 l413Inv1 p = 0 ∧ prolongLag l413X1 l413Inv2 p = 0) ∧
    (prolongLag l413X2 l413Inv1 p = 0 ∧ prolongLag l413X2 l413Inv2 p = 0) ∧
    (prolongLag l413X3 l413Inv1 p = 0 ∧ prolongLag l413X3 l413Inv2 p = 0) ∧
    (prolongLag l413X4 l413Inv1 p = 0 ∧ prolongLag l413X4 l413Inv2 p = 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [prolongLag_def] <;>
    simp only [(chi1_l413 _).1, (chi1_l413 _).2.1, (chi1_l413 _).2.2.1, (chi1_l413 _).2.2.2,
      fderiv_l413Inv1 hp, fderiv_l413Inv2 hp] <;> ring

/-- Composite delay Lagrangian `L_Φ(p) = Φ(I₁(p), I₂(p))` built from invariants of `L_{4.13}`. -/
noncomputable def l413Lag (Φ : ℝ × ℝ → ℝ) (p : LagJet) : ℝ := Φ (l413Inv1 p, l413Inv2 p)
lemma l413Lag_def (Φ : ℝ × ℝ → ℝ) (p : LagJet) :
    l413Lag Φ p = Φ (l413Inv1 p, l413Inv2 p) := by rfl

/-- Local `ContDiffAt ℝ n` regularity of the composite Lagrangian `l413Lag Φ` at any jet
`p ∈ l413Domain` whenever `Φ` is `ContDiff ℝ n`. -/
theorem contDiffAt_l413Lag {n : WithTop ℕ∞} {Φ : ℝ × ℝ → ℝ} {p : LagJet}
    (hΦ : ContDiff ℝ n Φ) (hp : p ∈ l413Domain) : ContDiffAt ℝ n (l413Lag Φ) p :=
  hΦ.contDiffAt.comp p ((contDiffAt_l413Inv1 hp).prodMk (contDiffAt_l413Inv2 hp))

/-- Prolonged action of any symmetry annihilating `I₁` and `I₂` vanishes on `l413Lag Φ`. -/
theorem prolongLag_l413Lag_eq_zero {X : Manifold.PointVectorField 1} {Φ : ℝ × ℝ → ℝ} {p : LagJet}
    (hp : p ∈ l413Domain) (hΦ : DifferentiableAt ℝ Φ (l413Inv1 p, l413Inv2 p))
    (h1 : prolongLag X l413Inv1 p = 0) (h2 : prolongLag X l413Inv2 p = 0) :
    prolongLag X (l413Lag Φ) p = 0 := by
  have hd1 := ((contDiffAt_l413Inv1 (n := 1) hp).differentiableAt (by norm_num)).hasFDerivAt
  have hd2 := ((contDiffAt_l413Inv2 (n := 1) hp).differentiableAt (by norm_num)).hasFDerivAt
  rw [prolongLag_def, show l413Lag Φ = Φ ∘ fun q ↦ (l413Inv1 q, l413Inv2 q) from rfl,
    (hΦ.hasFDerivAt.comp p (hd1.prodMk hd2)).fderiv]
  rw [prolongLag_def] at h1 h2
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, h1, h2, Prod.mk_zero_zero]

/-- Strict invariance of `l413Lag Φ` under `X₁, X₂, X₄`, and scaling defect `L_Φ` under `X₃`. -/
theorem lagInvarianceExpr_l413 {Φ : ℝ × ℝ → ℝ} {p : LagJet}
    (hp : p ∈ l413Domain) (hΦ : DifferentiableAt ℝ Φ (l413Inv1 p, l413Inv2 p)) :
    lagInvarianceExpr l413X1 (l413Lag Φ) p = 0 ∧ lagInvarianceExpr l413X2 (l413Lag Φ) p = 0 ∧
      lagInvarianceExpr l413X4 (l413Lag Φ) p = 0 ∧
      lagInvarianceExpr l413X3 (l413Lag Φ) p = l413Lag Φ p := by
  obtain ⟨⟨h11, h12⟩, ⟨h21, h22⟩, ⟨h31, h32⟩, ⟨h41, h42⟩⟩ := prolongLag_l413_invariants hp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [lagInvarianceExpr_def]
  · rw [prolongLag_l413Lag_eq_zero hp hΦ h11 h12]; simp
  · rw [prolongLag_l413Lag_eq_zero hp hΦ h21 h22]; simp
  · rw [prolongLag_l413Lag_eq_zero hp hΦ h41 h42]; simp
  · rw [prolongLag_l413Lag_eq_zero hp hΦ h31 h32]; simp [totalDerivPt1_fst]

/-- Scaling defect: if `p ∈ l413Domain`, `Φ` is differentiable at
`(I₁(p), I₂(p))`, and `l413Lag Φ p ≠ 0`, then `lagInvarianceExpr l413X3 (l413Lag Φ) p ≠ 0`. -/
theorem lagInvarianceExpr_l413X3_ne_zero {Φ : ℝ × ℝ → ℝ} {p : LagJet}
    (hp : p ∈ l413Domain) (hΦ : DifferentiableAt ℝ Φ (l413Inv1 p, l413Inv2 p))
    (hne : l413Lag Φ p ≠ 0) : lagInvarianceExpr l413X3 (l413Lag Φ) p ≠ 0 := by
  rw [(lagInvarianceExpr_l413 hp hΦ).2.2.2]; exact hne

/-- Three-point `DODEJet` domain where both `(q, q⁻)` and `(q⁺, q)` lie in `l413Domain`. -/
def l413DODEDomain : Set DODEJet :=
  {z : DODEJet | dodeToLag z ∈ l413Domain ∧ dodeToLagPlus z ∈ l413Domain}
lemma l413DODEDomain_def :
    l413DODEDomain = {z : DODEJet | dodeToLag z ∈ l413Domain ∧ dodeToLagPlus z ∈ l413Domain} := by
  rfl

/-- Non-vacuity of `l413DODEDomain` along any curve with nonvanishing velocity and `τ ≠ 0`. -/
theorem curveDODEJet_mem_l413DODEDomain {u : ℝ → ℝ} {τ t : ℝ} (hτ : τ ≠ 0)
    (hv : deriv u t ≠ 0) (hvp : deriv u (t + τ) ≠ 0) : curveDODEJet u τ t ∈ l413DODEDomain := by
  simp [l413DODEDomain_def, curveLagJet_def, curveJet1_def, hv, hvp, hτ]

/-- All four generators `X₁, X₂, X₃, X₄` of `L_{4.13}` are symmetries of
`elsgoltsDeriv (l413Lag Φ)` on `l413DODEDomain`. -/
theorem isDODESymmetryOn_l413 {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 3 Φ) (τ : ℝ) :
    IsDODESymmetryOn l413DODEDomain τ l413X1 (elsgoltsDeriv (l413Lag Φ)) ∧
      IsDODESymmetryOn l413DODEDomain τ l413X2 (elsgoltsDeriv (l413Lag Φ)) ∧
      IsDODESymmetryOn l413DODEDomain τ l413X3 (elsgoltsDeriv (l413Lag Φ)) ∧
      IsDODESymmetryOn l413DODEDomain τ l413X4 (elsgoltsDeriv (l413Lag Φ)) := by
  obtain ⟨⟨hp1, hp2, hp3, hp4⟩, _, ⟨hu1, hu2, hu3, hu4⟩⟩ := l413_projectable_and_delay τ
  have hL : ∀ p ∈ l413Domain, ContDiffAt ℝ 3 (l413Lag Φ) p := fun _ hp ↦ contDiffAt_l413Lag hΦ hp
  have hdΦ : ∀ p : LagJet, DifferentiableAt ℝ Φ (l413Inv1 p, l413Inv2 p) :=
    fun _ ↦ hΦ.contDiffAt.differentiableAt (by norm_num)
  have hc : ∀ {X}, ContDiff ℝ 2 (fun s ↦ xiCoeff X s 0) →
      ContDiff ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) →
      IsProjectableSymmetry X → PreservesUniformDelay τ (fun t ↦ xiCoeff X t 0) →
      (∀ p ∈ l413Domain, lagInvarianceExpr X (l413Lag Φ) p = 0) →
      IsDODESymmetryOn l413DODEDomain τ X (elsgoltsDeriv (l413Lag Φ)) :=
    fun hξ hη hp hu hi ↦
      isDODESymmetryOn_elsgoltsDeriv_of_lagInvariance isOpen_l413Domain hp hu hL hξ hη hi
  refine ⟨hc (by simp only [xiCoeff_l413X1]; fun_prop) (by simp only [etaCoeff_l413X1]; fun_prop)
      hp1 hu1 fun p hp ↦ (lagInvarianceExpr_l413 hp (hdΦ p)).1,
    hc (by simp only [xiCoeff_l413X2]; fun_prop) (by simp only [etaCoeff_l413X2]; fun_prop)
      hp2 hu2 fun p hp ↦ (lagInvarianceExpr_l413 hp (hdΦ p)).2.1, ?_,
    hc (by simp only [xiCoeff_l413X4]; fun_prop) (by simp only [etaCoeff_l413X4]; fun_prop)
      hp4 hu4 fun p hp ↦ (lagInvarianceExpr_l413 hp (hdΦ p)).2.2.1⟩
  have hη3 : ContDiff ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff l413X3 s.1 s.2) := by
    simp only [etaCoeff_l413X3]; fun_prop
  refine isDODESymmetryOn_elsgoltsDeriv hp3 hu3 (fun _ hz _ _ ↦ hL _ hz.1)
    (fun _ hz _ _ ↦ hL _ hz.2) (fun _ _ ↦ by simp only [xiCoeff_l413X3]; fun_prop)
    (fun _ _ ↦ hη3.contDiffAt) (fun _ _ ↦ hη3.contDiffAt) (fun _ _ ↦ hη3.contDiffAt)
    fun z hz _ _ hsol ↦ ?_
  rw [elsgoltsDeriv_congr_nhds
    (Filter.eventuallyEq_of_mem (isOpen_l413Domain.mem_nhds hz.1) fun p hp ↦
      (lagInvarianceExpr_l413 hp (hdΦ p)).2.2.2)
    (Filter.eventuallyEq_of_mem (isOpen_l413Domain.mem_nhds hz.2) fun p hp ↦
      (lagInvarianceExpr_l413 hp (hdΦ p)).2.2.2), hsol]

/-! ### 3. Extended second-order Elsgolts operator and divergence invariance -/

/-- Single-point 4th-order jet `(t, u, u̇, ü, u⁽³⁾, u⁽⁴⁾)`. -/
abbrev PtJet4 : Type := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

/-- Three-point 3rd-order DODE jet `(q⁺, q, q⁻)` on `PtJet3`. -/
abbrev DODEJet3 : Type := PtJet3 × PtJet3 × PtJet3

/-- Three-point 4th-order DODE jet `(q⁺, q, q⁻)` on `PtJet4`. -/
abbrev DODEJet4 : Type := PtJet4 × PtJet4 × PtJet4

/-- Five-point 4th-order jet `(q⁺⁺, q⁺, q, q⁻, q⁻⁻)` for the extended Elsgolts operator. -/
abbrev ExtElsgoltsJet : Type := PtJet4 × PtJet4 × PtJet4 × PtJet4 × PtJet4

/-- Forgetful projection from `PtJet3` to `PtJet2`. -/
@[expose] def ptJet3To2 (q : PtJet3) : PtJet2 := (q.1, q.2.1, q.2.2.1, q.2.2.2.1)

/-- Forgetful projection from `PtJet4` to `PtJet3`. -/
@[expose] def ptJet4To3 (q : PtJet4) : PtJet3 := (q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1)

/-- Componentwise projection from `DODEJet3` to `DODEJet`. -/
@[expose] def dode3To2 (r : DODEJet3) : DODEJet :=
  (ptJet3To2 r.1, ptJet3To2 r.2.1, ptJet3To2 r.2.2)

/-- Componentwise projection from `DODEJet4` to `DODEJet3`. -/
@[expose] def dode4To3 (s : DODEJet4) : DODEJet3 :=
  (ptJet4To3 s.1, ptJet4To3 s.2.1, ptJet4To3 s.2.2)

/-- Componentwise projection from `DODEJet4` to `DODEJet`. -/
@[expose] def dode4To2 (s : DODEJet4) : DODEJet := dode3To2 (dode4To3 s)

/-- Total-derivative tangent vector on `PtJet2` lifted from `PtJet3`. -/
@[expose] def dtTangent2 (q : PtJet3) : PtJet2 := (1, q.2.2.1, q.2.2.2.1, q.2.2.2.2)

/-- Total-derivative tangent vector on `PtJet3` lifted from `PtJet4`. -/
@[expose] def dtTangent3 (q : PtJet4) : PtJet3 :=
  (1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2)

/-- Total derivative `D̄` acting on functions `DODEJet → ℝ`, evaluated on `DODEJet3`. -/
noncomputable def totalDerivDODE2 (F : DODEJet → ℝ) (r : DODEJet3) : ℝ :=
  deriv (fun h : ℝ ↦ F (dode3To2 r + h • (dtTangent2 r.1, dtTangent2 r.2.1, dtTangent2 r.2.2))) 0

/-- Total derivative `D̄` acting on functions `DODEJet3 → ℝ`, evaluated on `DODEJet4`. -/
noncomputable def totalDerivDODE3 (H : DODEJet3 → ℝ) (s : DODEJet4) : ℝ :=
  deriv (fun h : ℝ ↦ H (dode4To3 s + h • (dtTangent3 s.1, dtTangent3 s.2.1, dtTangent3 s.2.2))) 0

/-- Directional partial derivative `∂_e G(z)` along `e : DODEJet`. -/
noncomputable def dodeDirPartial (e : DODEJet) (G : DODEJet → ℝ) (z : DODEJet) : ℝ :=
  deriv (fun h : ℝ ↦ G (z + h • e)) 0

/-- Second-order Euler slot operator `(∂_u - D̄ ∂_u̇ + D̄² ∂_ü)` along slot vectors `(eu, ev, ea)`.
-/
noncomputable def dodeSlotEuler (eu ev ea : DODEJet) (G : DODEJet → ℝ) (s : DODEJet4) : ℝ :=
  dodeDirPartial eu G (dode4To2 s) -
    totalDerivDODE3 (fun r ↦ dodeDirPartial ev G (dode3To2 r)) s +
    totalDerivDODE3 (totalDerivDODE2 (dodeDirPartial ea G)) s

lemma totalDerivDODE2_def (F : DODEJet → ℝ) (r : DODEJet3) :
    totalDerivDODE2 F r = deriv
      (fun h : ℝ ↦ F (dode3To2 r + h • (dtTangent2 r.1, dtTangent2 r.2.1, dtTangent2 r.2.2))) 0 :=
  by rfl
lemma totalDerivDODE3_def (H : DODEJet3 → ℝ) (s : DODEJet4) :
    totalDerivDODE3 H s = deriv
      (fun h : ℝ ↦ H (dode4To3 s + h • (dtTangent3 s.1, dtTangent3 s.2.1, dtTangent3 s.2.2))) 0 :=
  by rfl
lemma dodeDirPartial_def (e : DODEJet) (G : DODEJet → ℝ) (z : DODEJet) :
    dodeDirPartial e G z = deriv (fun h : ℝ ↦ G (z + h • e)) 0 := by rfl
lemma dodeSlotEuler_def (eu ev ea : DODEJet) (G : DODEJet → ℝ) (s : DODEJet4) :
    dodeSlotEuler eu ev ea G s = dodeDirPartial eu G (dode4To2 s) -
      totalDerivDODE3 (fun r ↦ dodeDirPartial ev G (dode3To2 r)) s +
      totalDerivDODE3 (totalDerivDODE2 (dodeDirPartial ea G)) s := by rfl

/-- Extended second-order Elsgolts variational derivative summing the present, forward-shifted,
and backward-shifted second-order Euler slot operators. -/
noncomputable def extendedElsgoltsDeriv (G : DODEJet → ℝ) (w : ExtElsgoltsJet) : ℝ :=
  dodeSlotEuler (0, (0, 1, 0, 0), 0) (0, (0, 0, 1, 0), 0) (0, (0, 0, 0, 1), 0) G
    (w.2.1, w.2.2.1, w.2.2.2.1) +
  dodeSlotEuler (0, 0, (0, 1, 0, 0)) (0, 0, (0, 0, 1, 0)) (0, 0, (0, 0, 0, 1)) G
    (w.1, w.2.1, w.2.2.1) +
  dodeSlotEuler ((0, 1, 0, 0), 0, 0) ((0, 0, 1, 0), 0, 0) ((0, 0, 0, 1), 0, 0) G
    (w.2.2.1, w.2.2.2.1, w.2.2.2.2)

lemma extendedElsgoltsDeriv_def (G : DODEJet → ℝ) (w : ExtElsgoltsJet) :
    extendedElsgoltsDeriv G w =
      dodeSlotEuler (0, (0, 1, 0, 0), 0) (0, (0, 0, 1, 0), 0) (0, (0, 0, 0, 1), 0) G
        (w.2.1, w.2.2.1, w.2.2.2.1) +
      dodeSlotEuler (0, 0, (0, 1, 0, 0)) (0, 0, (0, 0, 1, 0)) (0, 0, (0, 0, 0, 1)) G
        (w.1, w.2.1, w.2.2.1) +
      dodeSlotEuler ((0, 1, 0, 0), 0, 0) ((0, 0, 1, 0), 0, 0) ((0, 0, 0, 1), 0, 0) G
        (w.2.2.1, w.2.2.2.1, w.2.2.2.2) := by rfl

private abbrev eu0 : DODEJet := (0, (0, 1, 0, 0), 0)
private abbrev ev0 : DODEJet := (0, (0, 0, 1, 0), 0)
private abbrev ea0 : DODEJet := (0, (0, 0, 0, 1), 0)
private abbrev eum : DODEJet := (0, 0, (0, 1, 0, 0))
private abbrev evm : DODEJet := (0, 0, (0, 0, 1, 0))
private abbrev eam : DODEJet := (0, 0, (0, 0, 0, 1))
private abbrev eup : DODEJet := ((0, 1, 0, 0), 0, 0)
private abbrev evp : DODEJet := ((0, 0, 1, 0), 0, 0)
private abbrev eap : DODEJet := ((0, 0, 0, 1), 0, 0)
private abbrev dtVec1 (z : DODEJet) : DiffIntJet :=
  (dtTangent1 z.1, dtTangent1 z.2.1, dtTangent1 z.2.2)

private lemma dodeDirPartial_eq_fderiv (e : DODEJet) {G : DODEJet → ℝ} {z : DODEJet}
    (hG : DifferentiableAt ℝ G z) : dodeDirPartial e G z = fderiv ℝ G z e :=
  (fderiv_apply_eq_deriv hG e).symm

private lemma totalDerivDODE2_eq_fderiv {F : DODEJet → ℝ} {r : DODEJet3}
    (hF : DifferentiableAt ℝ F (dode3To2 r)) : totalDerivDODE2 F r =
      fderiv ℝ F (dode3To2 r) (dtTangent2 r.1, dtTangent2 r.2.1, dtTangent2 r.2.2) :=
  (fderiv_apply_eq_deriv hF _).symm

private lemma totalDerivDODE3_eq_fderiv {H : DODEJet3 → ℝ} {s : DODEJet4}
    (hH : DifferentiableAt ℝ H (dode4To3 s)) : totalDerivDODE3 H s =
      fderiv ℝ H (dode4To3 s) (dtTangent3 s.1, dtTangent3 s.2.1, dtTangent3 s.2.2) :=
  (fderiv_apply_eq_deriv hH _).symm

private lemma contDiff_dode3To2 {n : WithTop ℕ∞} : ContDiff ℝ n dode3To2 := by
  change ContDiff ℝ n fun r : DODEJet3 ↦
    ((r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1), (r.2.1.1, r.2.1.2.1, r.2.1.2.2.1, r.2.1.2.2.2.1),
      (r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1))
  fun_prop

private lemma contDiff_dodeToDiffInt {n : WithTop ℕ∞} : ContDiff ℝ n dodeToDiffInt := by
  rw [show dodeToDiffInt = fun z : DODEJet ↦
    (ptJet2To1 z.1, ptJet2To1 z.2.1, ptJet2To1 z.2.2) from funext dodeToDiffInt_def]
  simp only [ptJet2To1_def]; fun_prop

private lemma contDiff_totalDerivDODE2 {n : WithTop ℕ∞} {F : DODEJet → ℝ}
    (hF : ContDiff ℝ (n + 1) F) : ContDiff ℝ n (totalDerivDODE2 F) := by
  rw [show totalDerivDODE2 F = fun r ↦ fderiv ℝ F (dode3To2 r)
      (dtTangent2 r.1, dtTangent2 r.2.1, dtTangent2 r.2.2) from
    funext fun r ↦ totalDerivDODE2_eq_fderiv (hF.contDiffAt.differentiableAt (by simp))]
  have hdt : ContDiff ℝ n fun r : DODEJet3 ↦ (dtTangent2 r.1, dtTangent2 r.2.1, dtTangent2 r.2.2) :=
    by change ContDiff ℝ n fun r : DODEJet3 ↦
      ((1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2), (1, r.2.1.2.2.1, r.2.1.2.2.2.1, r.2.1.2.2.2.2),
        (1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2)); fun_prop
  exact ((hF.fderiv_right (le_refl _)).comp contDiff_dode3To2).clm_apply hdt

private lemma totalDerivDODE3_comp_dode3To2 (F : DODEJet → ℝ) (s : DODEJet4) :
    totalDerivDODE3 (fun r ↦ F (dode3To2 r)) s = totalDerivDODE2 F (dode4To3 s) := by
  rw [totalDerivDODE3_def, totalDerivDODE2_def]; congr 1

private lemma totalDerivDODE2_comp_dodeToDiffInt {g : DiffIntJet → ℝ} {r : DODEJet3}
    (hg : DifferentiableAt ℝ g (dodeToDiffInt (dode3To2 r))) :
    totalDerivDODE2 (fun z ↦ g (dodeToDiffInt z)) r = totalDerivBar g (dode3To2 r) := by
  rw [totalDerivDODE2_def, totalDerivBar_def, fderiv_apply_eq_deriv hg]; congr 1
  simp [dodeToDiffInt_def, ptJet2To1_def, dtTangent1_def, dode3To2, ptJet3To2, dtTangent2]

private def HasExtSlotReg (ev ea : DODEJet) (G : DODEJet → ℝ) : Prop :=
  Differentiable ℝ G ∧ Differentiable ℝ (dodeDirPartial ev G) ∧
    Differentiable ℝ (dodeDirPartial ea G) ∧
    Differentiable ℝ (totalDerivDODE2 (dodeDirPartial ea G))

private lemma hasExtSlotReg_of_contDiff3 (ev ea : DODEJet) {G : DODEJet → ℝ}
    (hG : ContDiff ℝ 3 G) : HasExtSlotReg ev ea G := by
  have hd : ∀ e : DODEJet, ContDiff ℝ 2 (dodeDirPartial e G) := fun e ↦ by
    rw [show dodeDirPartial e G = fun z ↦ (fderiv ℝ G z) e from funext fun z ↦
      dodeDirPartial_eq_fderiv e (hG.contDiffAt.differentiableAt (by norm_num))]
    exact (hG.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  exact ⟨hG.differentiable (by norm_num), (hd ev).differentiable (by norm_num),
    (hd ea).differentiable (by norm_num),
    (contDiff_totalDerivDODE2 (n := 1) (hd ea)).differentiable (by norm_num)⟩

private lemma deriv_line_comb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) {f g : E → ℝ} {x v : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    deriv (fun h : ℝ ↦ a * f (x + h • v) + b * g (x + h • v)) 0 =
      a * deriv (fun h : ℝ ↦ f (x + h • v)) 0 + b * deriv (fun h : ℝ ↦ g (x + h • v)) 0 := by
  have hγ : HasDerivAt (fun h : ℝ ↦ x + h • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have h1 : HasDerivAt (fun h : ℝ ↦ f (x + h • v)) (fderiv ℝ f x v) 0 :=
    (by simpa using hf.hasFDerivAt : HasFDerivAt f _ _).comp_hasDerivAt 0 hγ
  have h2 : HasDerivAt (fun h : ℝ ↦ g (x + h • v)) (fderiv ℝ g x v) 0 :=
    (by simpa using hg.hasFDerivAt : HasFDerivAt g _ _).comp_hasDerivAt 0 hγ
  rw [← fderiv_apply_eq_deriv hf v, ← fderiv_apply_eq_deriv hg v,
    ((h1.const_mul a).fun_add (h2.const_mul b)).deriv]

private lemma dodeSlotEuler_comb (a b : ℝ) (eu ev ea : DODEJet) {G₁ G₂ : DODEJet → ℝ}
    (h1 : HasExtSlotReg ev ea G₁) (h2 : HasExtSlotReg ev ea G₂) (s : DODEJet4) :
    dodeSlotEuler eu ev ea (fun z ↦ a * G₁ z + b * G₂ z) s =
      a * dodeSlotEuler eu ev ea G₁ s + b * dodeSlotEuler eu ev ea G₂ s := by
  have hdir : ∀ e z, dodeDirPartial e (fun y ↦ a * G₁ y + b * G₂ y) z =
      a * dodeDirPartial e G₁ z + b * dodeDirPartial e G₂ z :=
    fun e z ↦ deriv_line_comb a b (h1.1 z) (h2.1 z)
  have hd32 : Differentiable ℝ dode3To2 :=
    (contDiff_dode3To2 (n := 1)).differentiable (by norm_num)
  have hv1 : DifferentiableAt ℝ (fun r ↦ dodeDirPartial ev G₁ (dode3To2 r)) (dode4To3 s) :=
    (h1.2.1 _).comp (dode4To3 s) (hd32 _)
  have hv2 : DifferentiableAt ℝ (fun r ↦ dodeDirPartial ev G₂ (dode3To2 r)) (dode4To3 s) :=
    (h2.2.1 _).comp (dode4To3 s) (hd32 _)
  have ha2 : totalDerivDODE2 (dodeDirPartial ea (fun y ↦ a * G₁ y + b * G₂ y)) = fun r ↦
      a * totalDerivDODE2 (dodeDirPartial ea G₁) r +
        b * totalDerivDODE2 (dodeDirPartial ea G₂) r := funext fun r ↦ by
    rw [show dodeDirPartial ea (fun y ↦ a * G₁ y + b * G₂ y) =
      fun y ↦ a * dodeDirPartial ea G₁ y + b * dodeDirPartial ea G₂ y from funext (hdir ea)]
    exact deriv_line_comb a b (h1.2.2.1 _) (h2.2.2.1 _)
  rw [dodeSlotEuler_def, dodeSlotEuler_def, dodeSlotEuler_def, hdir eu,
    show (fun r ↦ dodeDirPartial ev (fun y ↦ a * G₁ y + b * G₂ y) (dode3To2 r)) =
      fun r ↦ a * dodeDirPartial ev G₁ (dode3To2 r) + b * dodeDirPartial ev G₂ (dode3To2 r) from
      funext fun r ↦ hdir ev (dode3To2 r),
    totalDerivDODE3_def, totalDerivDODE3_def, totalDerivDODE3_def, deriv_line_comb a b hv1 hv2,
    ha2, totalDerivDODE3_def, totalDerivDODE3_def, totalDerivDODE3_def,
    deriv_line_comb a b (h1.2.2.2 _) (h2.2.2.2 _)]; ring

/-- Compatibility of `extendedElsgoltsDeriv` with `elsgoltsDeriv` on first-order Lagrangians. -/
theorem extendedElsgoltsDeriv_lag_eq_elsgoltsDeriv {M : LagJet → ℝ} (w : ExtElsgoltsJet)
    (hV : DifferentiableAt ℝ (lagPartialV M) (dodeToLag (dode4To2 (w.2.1, w.2.2.1, w.2.2.2.1))))
    (hVm : DifferentiableAt ℝ (lagPartialVm M)
      (dodeToLagPlus (dode4To2 (w.2.1, w.2.2.1, w.2.2.2.1)))) :
    extendedElsgoltsDeriv (fun y ↦ M (dodeToLag y)) w =
      elsgoltsDeriv M (dode4To2 (w.2.1, w.2.2.1, w.2.2.2.1)) := by
  set s0 : DODEJet4 := (w.2.1, w.2.2.1, w.2.2.2.1)
  set sp : DODEJet4 := (w.1, w.2.1, w.2.2.1)
  set sm : DODEJet4 := (w.2.2.1, w.2.2.2.1, w.2.2.2.2)
  set z : DODEJet := dode4To2 s0
  let G : DODEJet → ℝ := fun y ↦ M (dodeToLag y)
  have hpz : ∀ {e : DODEJet}, (∀ y (h : ℝ), dodeToLag (y + h • e) = dodeToLag y) →
      dodeDirPartial e G = 0 := fun he ↦ funext fun y ↦ by simp [dodeDirPartial_def, G, he]
  have hpU : dodeDirPartial eu0 G z = lagPartialU M (dodeToLag z) := by
    rcases z with ⟨_, ⟨t0, u0, v0, _⟩, qm⟩
    simpa [dodeDirPartial_def, G, dodeToLag_def, lagPartialU_def, add_comm] using
      deriv_comp_add_const (fun c ↦ M ((t0, c, v0), ptJet2To1 qm)) u0 0
  have hpV : dodeDirPartial ev0 G = fun y ↦ lagPartialV M (dodeToLag y) :=
    funext fun ⟨_, ⟨t0, u0, v0, _⟩, qm⟩ ↦ by
      simpa [dodeDirPartial_def, G, dodeToLag_def, lagPartialV_def, add_comm] using
        deriv_comp_add_const (fun c ↦ M ((t0, u0, c), ptJet2To1 qm)) v0 0
  have hpUm : dodeDirPartial eum G (dode4To2 sp) = lagPartialUm M (dodeToLagPlus z) := by
    have hsp : dodeToLag (dode4To2 sp) = dodeToLagPlus z := by
      simp [z, s0, sp, dodeToLag_def, dodeToLagPlus_def, dode4To2, dode4To3, dode3To2]
    rw [← hsp]; generalize dode4To2 sp = y; rcases y with ⟨_, q0, ⟨tm, um, vm, _⟩⟩
    simpa [dodeDirPartial_def, G, dodeToLag_def, lagPartialUm_def, add_comm] using
      deriv_comp_add_const (fun c ↦ M (ptJet2To1 q0, (tm, c, vm))) um 0
  have hpVm : dodeDirPartial evm G = fun y ↦ lagPartialVm M (dodeToLag y) :=
    funext fun ⟨_, q0, ⟨tm, um, vm, _⟩⟩ ↦ by
      simpa [dodeDirPartial_def, G, dodeToLag_def, lagPartialVm_def, add_comm] using
        deriv_comp_add_const (fun c ↦ M (ptJet2To1 q0, (tm, um, c))) vm 0
  have hpA : dodeDirPartial ea0 G = 0 :=
    hpz fun ⟨_, ⟨_, _, _, _⟩, _⟩ _ ↦ by simp [dodeToLag_def, ptJet2To1_def]
  have hpAm : dodeDirPartial eam G = 0 :=
    hpz fun ⟨_, _, ⟨_, _, _, _⟩⟩ _ ↦ by simp [dodeToLag_def, ptJet2To1_def]
  have hsl_m : dodeSlotEuler eup evp eap G sm = 0 := by
    have hp : ∀ d : PtJet2, dodeDirPartial (d, 0, 0) G = 0 :=
      fun _ ↦ hpz fun ⟨⟨_, _, _, _⟩, _, _⟩ _ ↦ by simp [dodeToLag_def, ptJet2To1_def]
    simp [dodeSlotEuler_def, eup, evp, eap, hp, totalDerivDODE2_def, totalDerivDODE3_def]
  have hd0 : DifferentiableAt ℝ (fun x : DiffIntJet ↦ lagPartialV M (x.2.1, x.2.2))
      (dodeToDiffInt z) :=
    DifferentiableAt.comp _ (by simpa [dodeToDiffInt_def, dodeToLag_def] using hV) (by fun_prop)
  have hdp : DifferentiableAt ℝ (fun x : DiffIntJet ↦ lagPartialVm M (x.1, x.2.1))
      (dodeToDiffInt z) :=
    DifferentiableAt.comp _ (by simpa [dodeToDiffInt_def, dodeToLagPlus_def] using hVm)
      (by fun_prop)
  have htV : totalDerivDODE3 (fun r ↦ lagPartialV M (dodeToLag (dode3To2 r))) s0 =
      totalDerivBar (fun x ↦ lagPartialV M (x.2.1, x.2.2)) z := by
    have hfun : (fun y : DODEJet ↦ lagPartialV M (dodeToLag y)) =
        fun y ↦ lagPartialV M ((dodeToDiffInt y).2.1, (dodeToDiffInt y).2.2) :=
      funext fun _ ↦ by simp [dodeToLag_def, dodeToDiffInt_def]
    rw [totalDerivDODE3_comp_dode3To2 (fun y ↦ lagPartialV M (dodeToLag y)) s0, hfun]
    have hd30 : dode3To2 (dode4To3 s0) = z := by rfl
    exact totalDerivDODE2_comp_dodeToDiffInt (r := dode4To3 s0) (by rw [hd30]; exact hd0)
  have htVm : totalDerivDODE3 (fun r ↦ lagPartialVm M (dodeToLag (dode3To2 r))) sp =
      totalDerivBar (fun x ↦ lagPartialVm M (x.1, x.2.1)) z := by
    rw [totalDerivDODE3_def, totalDerivBar_def, fderiv_apply_eq_deriv hdp]; congr 1; ext
    simp [z, s0, sp, dodeToLag_def, dodeToDiffInt_def, ptJet2To1_def, dtTangent1_def, dode4To2,
      dode4To3, dode3To2, ptJet4To3, ptJet3To2, dtTangent3]
  have hz23 : ∀ s, totalDerivDODE3 (totalDerivDODE2 (0 : DODEJet → ℝ)) s = 0 := fun s ↦ by
    simp [totalDerivDODE3_def, totalDerivDODE2_def]
  rw [extendedElsgoltsDeriv_def]; change dodeSlotEuler eu0 ev0 ea0 G s0 +
    dodeSlotEuler eum evm eam G sp + dodeSlotEuler eup evp eap G sm = elsgoltsDeriv M z
  rw [hsl_m, dodeSlotEuler_def, dodeSlotEuler_def, show dode4To2 s0 = z from rfl, hpU, hpV, hpUm,
    hpVm, hpA, hpAm, hz23, hz23, htV, htVm, elsgoltsDeriv_def, totalDerivBar_add hd0 hdp]; ring

private lemma dodeDirPartial_totalDerivBar {V : DiffIntJet → ℝ} (hV : ContDiff ℝ 3 V)
    (e : DODEJet) (d₁ d₂ : DiffIntJet)
    (he : ∀ z (h : ℝ), dodeToDiffInt (z + h • e) = dodeToDiffInt z + h • d₁ ∧
      dtVec1 (z + h • e) = dtVec1 z + h • d₂) (z : DODEJet) :
    dodeDirPartial e (totalDerivBar V) z =
      totalDerivBar (fun x ↦ fderiv ℝ V x d₁) z + fderiv ℝ V (dodeToDiffInt z) d₂ := by
  have hD1 : DifferentiableAt ℝ (fderiv ℝ V) (dodeToDiffInt z) :=
    (hV.contDiffAt.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hφ : HasDerivAt (fun h : ℝ ↦ dodeToDiffInt z + h • d₁) d₁ 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d₁).const_add (dodeToDiffInt z)
  have hψ : HasDerivAt (fun h : ℝ ↦ dtVec1 z + h • d₂) d₂ 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d₂).const_add (dtVec1 z)
  have hD1_0 : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) (dodeToDiffInt z))
      (dodeToDiffInt z + (0 : ℝ) • d₁) := by simpa using hD1.hasFDerivAt
  have hc := (hD1_0.comp_hasDerivAt 0 hφ).clm_apply hψ
  have hsym := ((hV.of_le (m := 2) (by norm_num)).contDiffAt (x := dodeToDiffInt z)
    |>.isSymmSndFDerivAt (by simp)).eq d₁ (dtVec1 z)
  have hg_fd : totalDerivBar (fun x ↦ fderiv ℝ V x d₁) z =
      fderiv ℝ (fderiv ℝ V) (dodeToDiffInt z) (dtVec1 z) d₁ := by
    have hclm := (ContinuousLinearMap.apply ℝ ℝ d₁).hasFDerivAt.comp (dodeToDiffInt z)
      hD1.hasFDerivAt
    rw [totalDerivBar_def, show (fun x ↦ fderiv ℝ V x d₁) =
      (ContinuousLinearMap.apply ℝ ℝ d₁) ∘ fderiv ℝ V from rfl, hclm.fderiv]; rfl
  have heq : (fun h : ℝ ↦ totalDerivBar V (z + h • e)) = fun y ↦
      ((fderiv ℝ V ∘ fun h ↦ dodeToDiffInt z + h • d₁) y) (dtVec1 z + y • d₂) := funext fun h ↦ by
    simp only [Function.comp_apply]; rw [totalDerivBar_def, (he z h).1]
    exact congrArg _ (he z h).2
  rw [dodeDirPartial_def, heq, hc.deriv]
  simp only [zero_smul, add_zero, Function.comp_apply]; rw [hsym, hg_fd]

private lemma eulerSlot_totalDerivBar_core (eu ev ea : DODEJet) (e1u e1v : DiffIntJet)
    {V : DiffIntJet → ℝ} (hV : ContDiff ℝ 3 V)
    (hu : ∀ z (h : ℝ), dodeToDiffInt (z + h • eu) = dodeToDiffInt z + h • e1u ∧
      dtVec1 (z + h • eu) = dtVec1 z + h • (0 : DiffIntJet))
    (hv : ∀ z (h : ℝ), dodeToDiffInt (z + h • ev) = dodeToDiffInt z + h • e1v ∧
      dtVec1 (z + h • ev) = dtVec1 z + h • e1u)
    (ha : ∀ z (h : ℝ), dodeToDiffInt (z + h • ea) = dodeToDiffInt z + h • (0 : DiffIntJet) ∧
      dtVec1 (z + h • ea) = dtVec1 z + h • e1v) :
    HasExtSlotReg ev ea (totalDerivBar V) ∧
      ∀ s : DODEJet4, dodeSlotEuler eu ev ea (totalDerivBar V) s = 0 := by
  let gu : DiffIntJet → ℝ := fun x ↦ fderiv ℝ V x e1u
  let gv : DiffIntJet → ℝ := fun x ↦ fderiv ℝ V x e1v
  have hgu : ContDiff ℝ 2 gu := (hV.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hgv : ContDiff ℝ 2 gv := (hV.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hbar_cd : ∀ {n : WithTop ℕ∞} (f : DiffIntJet → ℝ), ContDiff ℝ (n + 1) f →
      ContDiff ℝ n (totalDerivBar f) := fun {n} f hf ↦ by
    rw [show totalDerivBar f = fun z ↦ (fderiv ℝ f (dodeToDiffInt z)) (dtVec1 z) from
      funext (totalDerivBar_def f)]
    have hdt : ContDiff ℝ n (fun z : DODEJet ↦ dtVec1 z) := by
      simp only [dtVec1, dtTangent1_def]; fun_prop
    exact ((hf.fderiv_right (le_refl _)).comp contDiff_dodeToDiffInt).clm_apply hdt
  have hbar_gv : ContDiff ℝ 1 (totalDerivBar gv) := hbar_cd gv hgv
  have hbar_V : ContDiff ℝ 2 (totalDerivBar V) := hbar_cd V hV
  have hda : dodeDirPartial ea (totalDerivBar V) = fun z ↦ gv (dodeToDiffInt z) :=
    funext fun z ↦ by
      simpa [gv, totalDerivBar_zero] using dodeDirPartial_totalDerivBar hV ea 0 e1v ha z
  have hdu : dodeDirPartial eu (totalDerivBar V) = totalDerivBar gu :=
    funext fun z ↦ by simpa [gu] using dodeDirPartial_totalDerivBar hV eu e1u 0 hu z
  have hdv : dodeDirPartial ev (totalDerivBar V) =
      fun z ↦ totalDerivBar gv z + gu (dodeToDiffInt z) :=
    funext (dodeDirPartial_totalDerivBar hV ev e1v e1u hv)
  have hd_da : ContDiff ℝ 2 (dodeDirPartial ea (totalDerivBar V)) := by
    rw [hda]; exact hgv.comp contDiff_dodeToDiffInt
  have hd_dv : Differentiable ℝ (dodeDirPartial ev (totalDerivBar V)) := by
    rw [hdv]; exact (hbar_gv.differentiable (by norm_num)).add
      ((hgu.comp contDiff_dodeToDiffInt).differentiable (by norm_num))
  refine ⟨⟨hbar_V.differentiable (by norm_num), hd_dv, hd_da.differentiable (by norm_num),
    (contDiff_totalDerivDODE2 (n := 1) hd_da).differentiable (by norm_num)⟩, fun s ↦ ?_⟩
  have ha_step : totalDerivDODE2 (dodeDirPartial ea (totalDerivBar V)) =
      fun r ↦ totalDerivBar gv (dode3To2 r) := funext fun r ↦ by
    rw [hda, totalDerivDODE2_comp_dodeToDiffInt (hgv.differentiable (by norm_num) _)]
  have hd32 : Differentiable ℝ dode3To2 :=
    (contDiff_dode3To2 (n := 1)).differentiable (by norm_num)
  have hf1 : DifferentiableAt ℝ (fun r ↦ totalDerivBar gv (dode3To2 r)) (dode4To3 s) :=
    (hbar_gv.differentiable (by norm_num) _).comp (dode4To3 s) (hd32 _)
  have hf2 : DifferentiableAt ℝ (fun r ↦ gu (dodeToDiffInt (dode3To2 r))) (dode4To3 s) :=
    ((hgu.comp contDiff_dodeToDiffInt).differentiable (by norm_num) _).comp (dode4To3 s) (hd32 _)
  have hv_step : totalDerivDODE3 (fun r ↦ dodeDirPartial ev (totalDerivBar V) (dode3To2 r)) s =
      totalDerivDODE2 (totalDerivBar gv) (dode4To3 s) + totalDerivBar gu (dode4To2 s) := by
    rw [hdv, totalDerivDODE3_eq_fderiv (hf1.fun_add hf2), fderiv_fun_add hf1 hf2, add_apply,
      ← totalDerivDODE3_eq_fderiv hf1, ← totalDerivDODE3_eq_fderiv hf2,
      totalDerivDODE3_comp_dode3To2 (totalDerivBar gv),
      totalDerivDODE3_comp_dode3To2 (fun y ↦ gu (dodeToDiffInt y)),
      totalDerivDODE2_comp_dodeToDiffInt (hgu.differentiable (by norm_num) _)]; rfl
  rw [dodeSlotEuler_def, hdu, hv_step, ha_step, totalDerivDODE3_comp_dode3To2]; ring

private lemma totalDerivBar_slots {V : DiffIntJet → ℝ} (hV : ContDiff ℝ 3 V) :
    (HasExtSlotReg ev0 ea0 (totalDerivBar V) ∧
        ∀ s, dodeSlotEuler eu0 ev0 ea0 (totalDerivBar V) s = 0) ∧
      (HasExtSlotReg evm eam (totalDerivBar V) ∧
        ∀ s, dodeSlotEuler eum evm eam (totalDerivBar V) s = 0) ∧
      (HasExtSlotReg evp eap (totalDerivBar V) ∧
        ∀ s, dodeSlotEuler eup evp eap (totalDerivBar V) s = 0) := by
  refine ⟨eulerSlot_totalDerivBar_core eu0 ev0 ea0 (0, (0, 1, 0), 0) (0, (0, 0, 1), 0) hV
      ?_ ?_ ?_,
    eulerSlot_totalDerivBar_core eum evm eam (0, 0, (0, 1, 0)) (0, 0, (0, 0, 1)) hV ?_ ?_ ?_,
    eulerSlot_totalDerivBar_core eup evp eap ((0, 1, 0), 0, 0) ((0, 0, 1), 0, 0) hV ?_ ?_ ?_⟩ <;>
    exact fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ _ ↦ by
      simp [dodeToDiffInt_def, ptJet2To1_def, dtTangent1_def]

/-- The extended Elsgolts variational derivative annihilates every differential divergence
`D̄(V)`. -/
theorem extendedElsgoltsDeriv_totalDerivBar_eq_zero {V : DiffIntJet → ℝ} (hV : ContDiff ℝ 3 V)
    (w : ExtElsgoltsJet) : extendedElsgoltsDeriv (totalDerivBar V) w = 0 := by
  obtain ⟨⟨_, h0⟩, ⟨_, hm⟩, ⟨_, hp⟩⟩ := totalDerivBar_slots hV
  rw [extendedElsgoltsDeriv_def, h0, hm, hp]; ring

private lemma dodeSlotEuler_shift_pair (u₁ u₂ v₁ v₂ a₁ a₂ : PtJet2) (W : DiffceIntJet → ℝ)
    (q₁ q₂ q₃ q₄ : PtJet4) :
    dodeSlotEuler (0, u₁, u₂) (0, v₁, v₂) (0, a₁, a₂) (fun z ↦ W (z.2.1, z.2.2)) (q₁, q₂, q₃) =
      dodeSlotEuler (u₁, u₂, 0) (v₁, v₂, 0) (a₁, a₂, 0) (fun z ↦ W (z.1, z.2.1))
        (q₂, q₃, q₄) := by
  have hdir : ∀ (d₁ d₂ x₁ x₂ x₃ x₄ : PtJet2),
      dodeDirPartial (0, d₁, d₂) (fun z ↦ W (z.2.1, z.2.2)) (x₁, x₂, x₃) =
        dodeDirPartial (d₁, d₂, 0) (fun z ↦ W (z.1, z.2.1)) (x₂, x₃, x₄) :=
    fun _ _ _ _ _ _ ↦ by simp [dodeDirPartial_def]
  have ht3 : ∀ {H₀ Hp : DODEJet3 → ℝ}, (∀ r₁ r₂ r₃ r₄, H₀ (r₁, r₂, r₃) = Hp (r₂, r₃, r₄)) →
      totalDerivDODE3 H₀ (q₁, q₂, q₃) = totalDerivDODE3 Hp (q₂, q₃, q₄) := fun hH ↦ by
    rw [totalDerivDODE3_def, totalDerivDODE3_def]; congr 1; ext; exact hH _ _ _ _
  have hu := hdir u₁ u₂ (ptJet3To2 (ptJet4To3 q₁)) (ptJet3To2 (ptJet4To3 q₂))
    (ptJet3To2 (ptJet4To3 q₃)) (ptJet3To2 (ptJet4To3 q₄))
  rw [dodeSlotEuler_def, dodeSlotEuler_def,
    show dode4To2 (q₁, q₂, q₃) = (ptJet3To2 (ptJet4To3 q₁), ptJet3To2 (ptJet4To3 q₂),
      ptJet3To2 (ptJet4To3 q₃)) from rfl,
    show dode4To2 (q₂, q₃, q₄) = (ptJet3To2 (ptJet4To3 q₂), ptJet3To2 (ptJet4To3 q₃),
      ptJet3To2 (ptJet4To3 q₄)) from rfl, hu,
    ht3 (H₀ := fun r ↦ dodeDirPartial (0, v₁, v₂) (fun z ↦ W (z.2.1, z.2.2)) (dode3To2 r))
      (Hp := fun r ↦ dodeDirPartial (v₁, v₂, 0) (fun z ↦ W (z.1, z.2.1)) (dode3To2 r))
      (fun _ _ _ _ ↦ hdir v₁ v₂ _ _ _ _),
    ht3 (H₀ := totalDerivDODE2 (dodeDirPartial (0, a₁, a₂) fun z ↦ W (z.2.1, z.2.2)))
      (Hp := totalDerivDODE2 (dodeDirPartial (a₁, a₂, 0) fun z ↦ W (z.1, z.2.1)))
      fun _ _ _ _ ↦ by rw [totalDerivDODE2_def, totalDerivDODE2_def]; congr 1]

/-- The extended Elsgolts variational derivative annihilates every difference divergence
`(S₊ - 1) W`. -/
theorem extendedElsgoltsDeriv_shiftDiff2_eq_zero {W : DiffceIntJet → ℝ} (hW : ContDiff ℝ 3 W)
    (w : ExtElsgoltsJet) : extendedElsgoltsDeriv (shiftDiff2 W) w = 0 := by
  let Gp : DODEJet → ℝ := fun z ↦ W (z.1, z.2.1)
  let G0 : DODEJet → ℝ := fun z ↦ W (z.2.1, z.2.2)
  have hg1 : ContDiff ℝ 3 Gp := hW.comp (by fun_prop)
  have hg2 : ContDiff ℝ 3 G0 := hW.comp (by fun_prop)
  have hzm : ∀ s, dodeSlotEuler eum evm eam Gp s = 0 := fun s ↦ by
    have hd : ∀ d : PtJet2, dodeDirPartial (0, 0, d) Gp = 0 := fun _ ↦ by
      ext; simp [dodeDirPartial_def, Gp]
    simp [dodeSlotEuler_def, eum, evm, eam, hd, totalDerivDODE2_def, totalDerivDODE3_def]
  have hzp : ∀ s, dodeSlotEuler eup evp eap G0 s = 0 := fun s ↦ by
    have hd : ∀ d : PtJet2, dodeDirPartial (d, 0, 0) G0 = 0 := fun _ ↦ by
      ext; simp [dodeDirPartial_def, G0]
    simp [dodeSlotEuler_def, eup, evp, eap, hd, totalDerivDODE2_def, totalDerivDODE3_def]
  rw [show shiftDiff2 W = fun z ↦ 1 * Gp z + (-1) * G0 z from
      funext fun _ ↦ by simp [shiftDiff2_def, Gp, G0]; ring, extendedElsgoltsDeriv_def]
  change dodeSlotEuler eu0 ev0 ea0 (fun z ↦ 1 * Gp z + (-1) * G0 z) (w.2.1, w.2.2.1, w.2.2.2.1) +
    dodeSlotEuler eum evm eam (fun z ↦ 1 * Gp z + (-1) * G0 z) (w.1, w.2.1, w.2.2.1) +
    dodeSlotEuler eup evp eap (fun z ↦ 1 * Gp z + (-1) * G0 z) (w.2.2.1, w.2.2.2.1, w.2.2.2.2) =
    0
  rw [dodeSlotEuler_comb 1 (-1) eu0 ev0 ea0 (hasExtSlotReg_of_contDiff3 _ _ hg1)
      (hasExtSlotReg_of_contDiff3 _ _ hg2),
    dodeSlotEuler_comb 1 (-1) eum evm eam (hasExtSlotReg_of_contDiff3 _ _ hg1)
      (hasExtSlotReg_of_contDiff3 _ _ hg2),
    dodeSlotEuler_comb 1 (-1) eup evp eap (hasExtSlotReg_of_contDiff3 _ _ hg1)
      (hasExtSlotReg_of_contDiff3 _ _ hg2),
    hzm, hzp, dodeSlotEuler_shift_pair (0, 1, 0, 0) 0 (0, 0, 1, 0) 0 (0, 0, 0, 1) 0 W
      w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2,
    dodeSlotEuler_shift_pair 0 (0, 1, 0, 0) 0 (0, 0, 1, 0) 0 (0, 0, 0, 1) W
      w.1 w.2.1 w.2.2.1 w.2.2.2.1]; ring

private lemma extendedElsgoltsDeriv_div_comb (c : ℝ) {V : DiffIntJet → ℝ} {W : DiffceIntJet → ℝ}
    (hV : ContDiff ℝ 3 V) (hW : ContDiff ℝ 3 W) (w : ExtElsgoltsJet) :
    extendedElsgoltsDeriv (fun z ↦ 1 * totalDerivBar V z + c * shiftDiff2 W z) w = 0 := by
  obtain ⟨⟨rv0, hv0⟩, ⟨rvm, hvm⟩, ⟨rvp, hvp⟩⟩ := totalDerivBar_slots hV
  have hc : ContDiff ℝ 3 (shiftDiff2 W) := by
    rw [show shiftDiff2 W = fun z : DODEJet ↦ W (z.1, z.2.1) - W (z.2.1, z.2.2) from
      funext (shiftDiff2_def W)]
    exact (hW.comp (by fun_prop)).sub (hW.comp (by fun_prop))
  have hsh := extendedElsgoltsDeriv_shiftDiff2_eq_zero hW w
  rw [extendedElsgoltsDeriv_def] at hsh ⊢
  rw [dodeSlotEuler_comb 1 c eu0 ev0 ea0 rv0 (hasExtSlotReg_of_contDiff3 _ _ hc),
    dodeSlotEuler_comb 1 c eum evm eam rvm (hasExtSlotReg_of_contDiff3 _ _ hc),
    dodeSlotEuler_comb 1 c eup evp eap rvp (hasExtSlotReg_of_contDiff3 _ _ hc),
    hv0, hvm, hvp]; linear_combination c * hsh

/-- Combined total-divergence annihilation `δ/δu (D̄(V) + (S₊ - 1) W) = 0`. -/
theorem extendedElsgoltsDeriv_add_divergence_eq_zero {V : DiffIntJet → ℝ} {W : DiffceIntJet → ℝ}
    (hV : ContDiff ℝ 3 V) (hW : ContDiff ℝ 3 W) (w : ExtElsgoltsJet) :
    extendedElsgoltsDeriv (fun z ↦ totalDerivBar V z + shiftDiff2 W z) w = 0 := by
  simpa using extendedElsgoltsDeriv_div_comb 1 hV hW w

/-- Combined divergence annihilation `δ/δu (D̄(V) - (S₊ - 1) W) = 0`. -/
theorem extendedElsgoltsDeriv_sub_divergence_eq_zero {V : DiffIntJet → ℝ} {W : DiffceIntJet → ℝ}
    (hV : ContDiff ℝ 3 V) (hW : ContDiff ℝ 3 W) (w : ExtElsgoltsJet) :
    extendedElsgoltsDeriv (fun z ↦ totalDerivBar V z - shiftDiff2 W z) w = 0 := by
  simpa [sub_eq_add_neg] using extendedElsgoltsDeriv_div_comb (-1) hV hW w

private lemma dodeSlotEuler_congr_constDelay {τ : ℝ} {eu ev ea : DODEJet}
    (heu : eu.1.1 = 0 ∧ eu.2.1.1 = 0 ∧ eu.2.2.1 = 0)
    (hev : ev.1.1 = 0 ∧ ev.2.1.1 = 0 ∧ ev.2.2.1 = 0)
    (hea : ea.1.1 = 0 ∧ ea.2.1.1 = 0 ∧ ea.2.2.1 = 0) {G₁ G₂ : DODEJet → ℝ}
    (hG : ∀ y : DODEJet, y.1.1 - y.2.1.1 = τ → y.2.1.1 - y.2.2.1 = τ → G₁ y = G₂ y)
    {s : DODEJet4} (hs1 : s.1.1 - s.2.1.1 = τ) (hs2 : s.2.1.1 - s.2.2.1 = τ) :
    dodeSlotEuler eu ev ea G₁ s = dodeSlotEuler eu ev ea G₂ s := by
  have hdir : ∀ {e : DODEJet}, e.1.1 = 0 ∧ e.2.1.1 = 0 ∧ e.2.2.1 = 0 →
      ∀ {y : DODEJet}, y.1.1 - y.2.1.1 = τ → y.2.1.1 - y.2.2.1 = τ →
        dodeDirPartial e G₁ y = dodeDirPartial e G₂ y := fun he _ hy1 hy2 ↦ by
    rw [dodeDirPartial_def, dodeDirPartial_def]; congr 1; ext
    exact hG _ (by simp [he.1, he.2.1, hy1]) (by simp [he.2.1, he.2.2, hy2])
  have ht2 : ∀ {F₁ F₂ : DODEJet → ℝ},
      (∀ y : DODEJet, y.1.1 - y.2.1.1 = τ → y.2.1.1 - y.2.2.1 = τ → F₁ y = F₂ y) →
      ∀ {r : DODEJet3}, r.1.1 - r.2.1.1 = τ → r.2.1.1 - r.2.2.1 = τ →
        totalDerivDODE2 F₁ r = totalDerivDODE2 F₂ r := fun hF _ hr1 hr2 ↦ by
    rw [totalDerivDODE2_def, totalDerivDODE2_def]; congr 1; ext
    exact hF _ (by dsimp [dode3To2, ptJet3To2, dtTangent2]; linarith)
      (by dsimp [dode3To2, ptJet3To2, dtTangent2]; linarith)
  have ht3 : ∀ {H₁ H₂ : DODEJet3 → ℝ},
      (∀ r : DODEJet3, r.1.1 - r.2.1.1 = τ → r.2.1.1 - r.2.2.1 = τ → H₁ r = H₂ r) →
      totalDerivDODE3 H₁ s = totalDerivDODE3 H₂ s := fun hH ↦ by
    rw [totalDerivDODE3_def, totalDerivDODE3_def]; congr 1; ext
    exact hH _ (by dsimp [dode4To3, ptJet4To3, dtTangent3]; linarith)
      (by dsimp [dode4To3, ptJet4To3, dtTangent3]; linarith)
  rw [dodeSlotEuler_def, dodeSlotEuler_def, hdir heu hs1 hs2,
    ht3 (H₁ := fun r ↦ dodeDirPartial ev G₁ (dode3To2 r))
      (H₂ := fun r ↦ dodeDirPartial ev G₂ (dode3To2 r)) (fun _ hr1 hr2 ↦ hdir hev hr1 hr2),
    ht3 fun _ hr1 hr2 ↦ ht2 (fun _ ↦ hdir hea) hr1 hr2]

/-- Divergence-invariant extension of Elsgolts equation symmetry: if `X` is a projectable
uniform-delay symmetry and `X(L) + L D_t(ξ) = D̄(V) - (S₊ - 1) W` holds on uniform-delay jets,
then `elsgoltsDeriv L = 0` is invariant under `X`. -/
theorem isDODESymmetry_elsgoltsDeriv_of_divergenceInvariance {τ : ℝ}
    {X : Manifold.PointVectorField 1} {L : LagJet → ℝ} {V : DiffIntJet → ℝ} {W : DiffceIntJet → ℝ}
    (hproj : IsProjectableSymmetry X) (hunif : PreservesUniformDelay τ (fun t ↦ xiCoeff X t 0))
    (hL : ContDiff ℝ 3 L) (hξ : ContDiff ℝ 2 (fun s ↦ xiCoeff X s 0))
    (hη : ContDiff ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2))
    (hV : ContDiff ℝ 3 V) (hW : ContDiff ℝ 3 W)
    (hdiv : ∀ z : DODEJet, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ →
      lagInvarianceExpr X L (dodeToLag z) = totalDerivBar V z - shiftDiff2 W z) :
    IsDODESymmetry τ X (elsgoltsDeriv L) := by
  refine isDODESymmetry_elsgoltsDeriv hproj hunif hL hξ hη fun z htp htm _ ↦ ?_
  let l24 : PtJet2 → PtJet4 := fun q ↦ (q.1, q.2.1, q.2.2.1, q.2.2.2, 0, 0)
  let w : ExtElsgoltsJet :=
    ((z.1.1 + τ, 0, 0, 0, 0, 0), l24 z.1, l24 z.2.1, l24 z.2.2, (z.2.2.1 - τ, 0, 0, 0, 0, 0))
  have hwz : dode4To2 (w.2.1, w.2.2.1, w.2.2.2.1) = z := by
    rcases z with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩; rfl
  have hMV := differentiableAt_lagPartialV_lagInvarianceExpr hproj hL.contDiffAt hξ.contDiffAt
    hξ.contDiffAt hη.contDiffAt hη.contDiffAt (p := dodeToLag z)
  have hMVm := differentiableAt_lagPartialVm_lagInvarianceExpr hproj hL.contDiffAt hξ.contDiffAt
    hξ.contDiffAt hη.contDiffAt hη.contDiffAt (p := dodeToLagPlus z)
  rw [← hwz, ← extendedElsgoltsDeriv_lag_eq_elsgoltsDeriv w hMV hMVm]
  have hcong : extendedElsgoltsDeriv (fun y ↦ lagInvarianceExpr X L (dodeToLag y)) w =
      extendedElsgoltsDeriv (fun y ↦ totalDerivBar V y - shiftDiff2 W y) w := by
    rw [extendedElsgoltsDeriv_def, extendedElsgoltsDeriv_def,
      dodeSlotEuler_congr_constDelay ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ hdiv htp htm,
      dodeSlotEuler_congr_constDelay ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ hdiv
        (by simp [w, l24]) htp,
      dodeSlotEuler_congr_constDelay ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ hdiv htm
        (by simp [w, l24])]
  rw [hcong, extendedElsgoltsDeriv_sub_divergence_eq_zero hV hW w]

/-! ### 4. Invariance of the horizontally variational equation -/

/-- Jet-domain symmetry theorem for the horizontally variational equation under `η_t = 0`. -/
theorem isDODESymmetryOn_horizVarDeriv {S : Set DODEJet} {τ : ℝ}
    {X : Manifold.PointVectorField 1} {L : LagJet → ℝ} (hproj : IsProjectableSymmetry X)
    (hunif : PreservesUniformDelay τ (fun t ↦ xiCoeff X t 0))
    (hL0 : ∀ z ∈ S, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ → ContDiffAt ℝ 3 L (dodeToLag z))
    (hLp : ∀ z ∈ S, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ →
      ContDiffAt ℝ 3 L (dodeToLagPlus z))
    (hξ : ∀ z ∈ S, ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) z.2.1.1)
    (hηp : ∀ z ∈ S, ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.1.1, z.1.2.1))
    (hη0 : ∀ z ∈ S, ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1))
    (hηm : ∀ z ∈ S, ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.2.1, z.2.2.2.1))
    (hprop : ∀ z ∈ S, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ →
      horizVarDeriv L z = 0 → horizVarDeriv (lagInvarianceExpr X L) z = 0)
    (hηt : ∀ z ∈ S, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ →
      horizVarDeriv L z = 0 → deriv (fun s ↦ etaCoeff X s z.2.1.2.1) z.2.1.1 = 0) :
    IsDODESymmetryOn S τ X (horizVarDeriv L) := by
  rw [isDODESymmetryOn_iff]; intro z hz htp htm hsol
  have hc := horizVarDeriv_lagInvarianceExpr hproj ((preservesUniformDelay_iff τ _).mp hunif)
    (by linarith) (by linarith) (hL0 z hz htp htm) (hLp z hz htp htm) (hξ z hz) (hηp z hz)
    (hη0 z hz) (hηm z hz)
  rw [hprop z hz htp htm hsol, hsol, hηt z hz htp htm hsol] at hc; linarith

/-- Global symmetry theorem for the horizontally variational equation under `η_t = 0`. -/
theorem isDODESymmetry_horizVarDeriv {τ : ℝ} {X : Manifold.PointVectorField 1} {L : LagJet → ℝ}
    (hproj : IsProjectableSymmetry X) (hunif : PreservesUniformDelay τ (fun t ↦ xiCoeff X t 0))
    (hL : ContDiff ℝ 3 L) (hξ : ContDiff ℝ 2 (fun s ↦ xiCoeff X s 0))
    (hη : ContDiff ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2))
    (hinv : ∀ p : LagJet, lagInvarianceExpr X L p = 0)
    (hηt : ∀ z : DODEJet, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ →
      horizVarDeriv L z = 0 → deriv (fun s ↦ etaCoeff X s z.2.1.2.1) z.2.1.1 = 0) :
    IsDODESymmetry τ X (horizVarDeriv L) := by
  rw [isDODESymmetry_def]
  exact isDODESymmetryOn_horizVarDeriv hproj hunif (fun _ _ _ _ ↦ hL.contDiffAt)
    (fun _ _ _ _ ↦ hL.contDiffAt) (fun _ _ ↦ hξ.contDiffAt) (fun _ _ ↦ hη.contDiffAt)
    (fun _ _ ↦ hη.contDiffAt) (fun _ _ ↦ hη.contDiffAt)
    (fun _ _ _ _ _ ↦ horizVarDeriv_eq_zero_of_eventuallyEq_zero
      (Filter.Eventually.of_forall hinv) (Filter.Eventually.of_forall hinv))
    (fun z _ ↦ hηt z)

/-! ### 5. Invariance of the locally extremal equation -/

/-- Local vanishing of `locallyExtremalExpr X M` when `M` vanishes near `dodeToLag z` and
`dodeToLagPlus z`. -/
theorem locallyExtremalExpr_eq_zero_of_eventuallyEq_zero {X : Manifold.PointVectorField 1}
    {M : LagJet → ℝ} {z : DODEJet} (h0 : M =ᶠ[𝓝 (dodeToLag z)] 0)
    (hp : M =ᶠ[𝓝 (dodeToLagPlus z)] 0) : locallyExtremalExpr X M z = 0 := by
  rw [locallyExtremalExpr_def, horizVarDeriv_eq_zero_of_eventuallyEq_zero h0 hp,
    elsgoltsDeriv_eq_zero_of_eventuallyEq_zero h0 hp, mul_zero, mul_zero, add_zero]

/-- Jet-domain symmetry theorem for the locally extremal equation. -/
theorem isDODESymmetryOn_locallyExtremalExpr {S : Set DODEJet} {τ : ℝ}
    {X : Manifold.PointVectorField 1} {L : LagJet → ℝ} (hproj : IsProjectableSymmetry X)
    (hunif : PreservesUniformDelay τ (fun t ↦ xiCoeff X t 0))
    (hL0 : ∀ z ∈ S, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ → ContDiffAt ℝ 3 L (dodeToLag z))
    (hLp : ∀ z ∈ S, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ →
      ContDiffAt ℝ 3 L (dodeToLagPlus z))
    (hξ : ∀ z ∈ S, ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) z.2.1.1)
    (hηp : ∀ z ∈ S, ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.1.1, z.1.2.1))
    (hη0 : ∀ z ∈ S, ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1))
    (hηm : ∀ z ∈ S, ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.2.1, z.2.2.2.1))
    (hprop : ∀ z ∈ S, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ →
      locallyExtremalExpr X L z = 0 → locallyExtremalExpr X (lagInvarianceExpr X L) z = 0) :
    IsDODESymmetryOn S τ X (locallyExtremalExpr X L) := by
  rw [isDODESymmetryOn_iff]; intro z hz htp htm hsol
  have hc := locallyExtremalExpr_lagInvarianceExpr hproj
    ((preservesUniformDelay_iff τ _).mp hunif) (by linarith) (by linarith)
    (hL0 z hz htp htm) (hLp z hz htp htm) (hξ z hz) (hηp z hz) (hη0 z hz) (hηm z hz)
  rw [hprop z hz htp htm hsol, hsol, mul_zero, add_zero] at hc; exact hc.symm

/-- Global symmetry theorem for the locally extremal equation. -/
theorem isDODESymmetry_locallyExtremalExpr {τ : ℝ} {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} (hproj : IsProjectableSymmetry X)
    (hunif : PreservesUniformDelay τ (fun t ↦ xiCoeff X t 0)) (hL : ContDiff ℝ 3 L)
    (hξ : ContDiff ℝ 2 (fun s ↦ xiCoeff X s 0))
    (hη : ContDiff ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2))
    (hinv : ∀ p : LagJet, lagInvarianceExpr X L p = 0) :
    IsDODESymmetry τ X (locallyExtremalExpr X L) := by
  rw [isDODESymmetry_def]
  exact isDODESymmetryOn_locallyExtremalExpr hproj hunif (fun _ _ _ _ ↦ hL.contDiffAt)
    (fun _ _ _ _ ↦ hL.contDiffAt) (fun _ _ ↦ hξ.contDiffAt) (fun _ _ ↦ hη.contDiffAt)
    (fun _ _ ↦ hη.contDiffAt) (fun _ _ ↦ hη.contDiffAt) fun _ _ _ _ _ ↦
    locallyExtremalExpr_eq_zero_of_eventuallyEq_zero
      (Filter.Eventually.of_forall hinv) (Filter.Eventually.of_forall hinv)

/-- Mixed-generator specialization (`ξ(t) ≢ 0` and `η(t, u) ≢ 0`) of locally extremal invariance,
showing nontrivial coupling of `horizVarDeriv L` and `elsgoltsDeriv L`. -/
theorem isDODESymmetry_locallyExtremalExpr_mixed {τ : ℝ} {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} (hproj : IsProjectableSymmetry X)
    (hunif : PreservesUniformDelay τ (fun t ↦ xiCoeff X t 0))
    (hξ_ne : ∃ t : ℝ, xiCoeff X t 0 ≠ 0) (hη_ne : ∃ t u : ℝ, etaCoeff X t u ≠ 0)
    (hL : ContDiff ℝ 3 L) (hξ : ContDiff ℝ 2 (fun s ↦ xiCoeff X s 0))
    (hη : ContDiff ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2))
    (hinv : ∀ p : LagJet, lagInvarianceExpr X L p = 0) :
    IsDODESymmetry τ X (locallyExtremalExpr X L) ∧
      (∃ t₀ : ℝ, ∀ z : DODEJet, z.2.1.1 = t₀ → locallyExtremalExpr X L z = 0 →
        elsgoltsDeriv L z = 0 → horizVarDeriv L z = 0) ∧
      (∃ t₁ u₁ : ℝ, ∀ z : DODEJet, z.2.1.1 = t₁ → z.2.1.2.1 = u₁ →
        locallyExtremalExpr X L z = 0 → horizVarDeriv L z = 0 → elsgoltsDeriv L z = 0) := by
  refine ⟨isDODESymmetry_locallyExtremalExpr hproj hunif hL hξ hη hinv, ?_, ?_⟩
  · obtain ⟨t₀, ht₀⟩ := hξ_ne; refine ⟨t₀, fun z hzt hle hels ↦ ?_⟩
    rw [locallyExtremalExpr_def, hzt, (isProjectableSymmetry_iff X).mp hproj t₀ z.2.1.2.1 0,
      hels, mul_zero, add_zero] at hle
    exact (mul_eq_zero.mp hle).resolve_left ht₀
  · obtain ⟨t₁, u₁, ht₁⟩ := hη_ne; refine ⟨t₁, u₁, fun z hzt hzu hle hhor ↦ ?_⟩
    rw [locallyExtremalExpr_def, hzt, hzu, hhor, mul_zero, zero_add] at hle
    exact (mul_eq_zero.mp hle).resolve_left ht₁

/-! ### 6. Autonomous delay Lagrangians and time-translation symmetry -/

/-- For an autonomous `C³` Lagrangian `L(u, u⁻, u̇, u̇⁻)` independent of `t` and `t⁻`, `X = ∂_t`
leaves invariant `elsgoltsDeriv L`, `horizVarDeriv L`, and `locallyExtremalExpr X L`. -/
theorem autonomous_paramTrans_invariance {L : LagJet → ℝ} (τ : ℝ) (hL_smooth : ContDiff ℝ 3 L)
    (hL_indep : ∀ t₁ t₂ tm₁ tm₂ u um v vm,
      L ((t₁, u, v), (tm₁, um, vm)) = L ((t₂, u, v), (tm₂, um, vm))) :
    let X := Manifold.PointVectorField.paramTrans 1
    IsProjectableSymmetry X ∧ PreservesUniformDelay τ (fun t ↦ xiCoeff X t 0) ∧
      (∀ t u : ℝ, deriv (fun s ↦ etaCoeff X s u) t = 0) ∧
      (∀ p : LagJet, lagInvarianceExpr X L p = 0) ∧ IsDODESymmetry τ X (elsgoltsDeriv L) ∧
      IsDODESymmetry τ X (horizVarDeriv L) ∧ IsDODESymmetry τ X (locallyExtremalExpr X L) := by
  dsimp only
  obtain ⟨⟨_, hproj, _, _⟩, _, ⟨_, hunif, _, _⟩⟩ := l413_projectable_and_delay τ
  have hηt : ∀ t u : ℝ, deriv (fun s ↦ etaCoeff l413X2 s u) t = 0 := fun _ _ ↦ by simp
  have hinv := (noether_data_indep_t hL_indep).1
  have hξ : ContDiff ℝ 2 (fun s ↦ xiCoeff l413X2 s 0) := by
    simp only [xiCoeff_l413X2]; exact contDiff_const
  have hη : ContDiff ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff l413X2 s.1 s.2) := by
    simp only [etaCoeff_l413X2]; exact contDiff_const
  exact ⟨hproj, hunif, hηt, hinv,
    isDODESymmetry_elsgoltsDeriv_of_lagInvariance hproj hunif hL_smooth hξ hη hinv,
    isDODESymmetry_horizVarDeriv hproj hunif hL_smooth hξ hη hinv (fun _ _ _ _ ↦ hηt _ _),
    isDODESymmetry_locallyExtremalExpr hproj hunif hL_smooth hξ hη hinv⟩

/-! ### 7. Non-annihilation of total divergences by the horizontally variational operator -/

/-- Differential-divergence potential `V(q⁺, q, q⁻) = t u⁻`. -/
def diffDivergencePotential (r : DiffIntJet) : ℝ := r.2.1.1 * r.2.2.2.1

/-- Differential divergence Lagrangian `L₁(q, q⁻) = u⁻ + t u̇⁻ = D̄(t u⁻)`. -/
def diffDivergenceLag (p : LagJet) : ℝ := p.2.2.1 + p.1.1 * p.2.2.2

lemma diffDivergencePotential_def (r : DiffIntJet) :
    diffDivergencePotential r = r.2.1.1 * r.2.2.2.1 := by rfl
lemma diffDivergenceLag_def (p : LagJet) :
    diffDivergenceLag p = p.2.2.1 + p.1.1 * p.2.2.2 := by rfl

/-- `diffDivergenceLag` equals the exact total derivative `D̄(t u⁻)` everywhere on `DODEJet`. -/
theorem diffDivergenceLag_eq_totalDerivBar (z : DODEJet) :
    diffDivergenceLag (dodeToLag z) = totalDerivBar diffDivergencePotential z := by
  rw [totalDerivBar_def, fderiv_apply_eq_deriv (by
    change DifferentiableAt ℝ (fun r : DiffIntJet ↦ r.2.1.1 * r.2.2.2.1) _; fun_prop),
    show (fun h : ℝ ↦ diffDivergencePotential (dodeToDiffInt z + h • dtVec1 z)) =
      fun h ↦ (z.2.1.1 + h * 1) * (z.2.2.2.1 + h * z.2.2.2.2.1) by
      ext; simp [diffDivergencePotential_def, dodeToDiffInt_def, ptJet2To1_def, dtTangent1_def],
    ((hasDerivAt_lin z.2.1.1 1).fun_mul (hasDerivAt_lin z.2.2.2.1 z.2.2.2.2.1)).deriv]
  simp [diffDivergenceLag_def, dodeToLag_def, ptJet2To1_def]

private lemma lagPartials_diffDivergenceLag (p : LagJet) :
    lagPartialT diffDivergenceLag p = p.2.2.2 ∧ lagPartialTm diffDivergenceLag p = 0 ∧
      lagPartialU diffDivergenceLag p = 0 ∧ lagPartialUm diffDivergenceLag p = 1 ∧
      lagPartialV diffDivergenceLag p = 0 ∧ lagPartialVm diffDivergenceLag p = p.1.1 := by
  refine ⟨?_, by simp [lagPartialTm_def, diffDivergenceLag_def],
    by simp [lagPartialU_def, diffDivergenceLag_def], ?_,
    by simp [lagPartialV_def, diffDivergenceLag_def], ?_⟩
  · rw [lagPartialT_def]; simp only [diffDivergenceLag_def]
    exact (((hasDerivAt_id' p.1.1).mul_const p.2.2.2).const_add p.2.2.1).deriv.trans (one_mul _)
  · rw [lagPartialUm_def]; simp only [diffDivergenceLag_def]
    exact ((hasDerivAt_id' p.2.2.1).add_const (p.1.1 * p.2.2.2)).deriv
  · rw [lagPartialVm_def]; simp only [diffDivergenceLag_def]
    exact (((hasDerivAt_id' p.2.2.2).const_mul p.1.1).const_add p.2.2.1).deriv.trans (mul_one _)

/-- The Elsgolts variational derivative annihilates `diffDivergenceLag` identically. -/
theorem elsgoltsDeriv_diffDivergenceLag (z : DODEJet) :
    elsgoltsDeriv diffDivergenceLag z = 0 := by
  rw [elsgoltsDeriv_def, (lagPartials_diffDivergenceLag _).2.2.1,
    (lagPartials_diffDivergenceLag _).2.2.2.1]
  simp only [fun p ↦ (lagPartials_diffDivergenceLag p).2.2.2.2.1,
    fun p ↦ (lagPartials_diffDivergenceLag p).2.2.2.2.2, zero_add]
  rw [totalDerivBar_def, fderiv_apply_eq_deriv (by fun_prop),
    show (fun h : ℝ ↦ (dodeToDiffInt z + h • dtVec1 z).1.1) = fun h ↦ z.1.1 + h * 1 by
      ext; simp [dodeToDiffInt_def, ptJet2To1_def, dtTangent1_def],
    (hasDerivAt_lin z.1.1 1).deriv]; ring

/-- Explicit formula for `horizVarDeriv diffDivergenceLag` on `DODEJet`. -/
theorem horizVarDeriv_diffDivergenceLag (z : DODEJet) :
    horizVarDeriv diffDivergenceLag z =
      z.2.1.2.2.1 + z.1.1 * z.2.1.2.2.2 - z.2.2.2.2.1 - z.2.1.1 * z.2.2.2.2.2 := by
  rw [horizVarDeriv_def, (lagPartials_diffDivergenceLag _).1,
    (lagPartials_diffDivergenceLag _).2.1]
  simp only [fun p ↦ (lagPartials_diffDivergenceLag p).2.2.2.2.1,
    fun p ↦ (lagPartials_diffDivergenceLag p).2.2.2.2.2, zero_add, diffDivergenceLag_def]
  rw [totalDerivBar_def, fderiv_apply_eq_deriv (by fun_prop),
    show (fun h : ℝ ↦
      let x := dodeToDiffInt z + h • dtVec1 z
      x.2.1.2.2 * x.1.1 - (x.2.2.2.1 + x.2.1.1 * x.2.2.2.2)) =
      fun h ↦ (z.2.1.2.2.1 + h * z.2.1.2.2.2) * (z.1.1 + h * 1) -
        ((z.2.2.2.1 + h * z.2.2.2.2.1) + (z.2.1.1 + h * 1) * (z.2.2.2.2.1 + h * z.2.2.2.2.2)) by
      ext; simp [dodeToDiffInt_def, ptJet2To1_def, dtTangent1_def],
    (((hasDerivAt_lin z.2.1.2.2.1 z.2.1.2.2.2).fun_mul (hasDerivAt_lin z.1.1 1)).fun_sub
      ((hasDerivAt_lin z.2.2.2.1 z.2.2.2.2.1).fun_add
        ((hasDerivAt_lin z.2.1.1 1).fun_mul (hasDerivAt_lin z.2.2.2.2.1 z.2.2.2.2.2)))).deriv]
  simp only [dodeToLag_def, ptJet2To1_def]; ring

/-- Smooth differential-divergence witness refuting annihilation by `horizVarDeriv`: along
`u(t) = t² / 2` with `τ ≠ 0`, `horizVarDeriv = 2 τ ≠ 0`. -/
theorem horizVarDeriv_diffDivergenceLag_ne_zero {τ : ℝ} (hτ : τ ≠ 0) (t : ℝ) :
    let u : ℝ → ℝ := fun s ↦ s ^ 2 / 2
    horizVarDeriv diffDivergenceLag (curveDODEJet u τ t) = 2 * τ ∧
      horizVarDeriv diffDivergenceLag (curveDODEJet u τ t) ≠ 0 := by
  intro u
  have hd1 : deriv u = fun s ↦ s := by
    ext s; exact (((hasDerivAt_pow 2 s).div_const 2).deriv).trans (by ring)
  have hval : horizVarDeriv diffDivergenceLag (curveDODEJet u τ t) = 2 * τ := by
    rw [horizVarDeriv_diffDivergenceLag]; simp [curveDODEJet_def, curveJet2_def, hd1]; ring
  exact ⟨hval, by rw [hval]; exact mul_ne_zero two_ne_zero hτ⟩

/-- Difference-divergence flux `W(q, q⁻) = -(t⁻)²`. -/
def diffceDivergenceFlux (w : DiffceIntJet) : ℝ := -(w.2.1 ^ 2)

/-- Difference divergence Lagrangian `L₂(q, q⁻) = (t⁻)² - t² = (S₊ - 1)(-(t⁻)²)`. -/
def diffceDivergenceLag (p : LagJet) : ℝ := p.2.1 ^ 2 - p.1.1 ^ 2

lemma diffceDivergenceFlux_def (w : DiffceIntJet) :
    diffceDivergenceFlux w = -(w.2.1 ^ 2) := by rfl
lemma diffceDivergenceLag_def (p : LagJet) :
    diffceDivergenceLag p = p.2.1 ^ 2 - p.1.1 ^ 2 := by rfl

/-- `diffceDivergenceLag` equals the exact shift difference `(S₊ - 1)(-(t⁻)²)` on `DODEJet`. -/
theorem diffceDivergenceLag_eq_shiftDiff2 (z : DODEJet) :
    diffceDivergenceLag (dodeToLag z) = shiftDiff2 diffceDivergenceFlux z := by
  simp [diffceDivergenceLag_def, shiftDiff2_def, diffceDivergenceFlux_def, dodeToLag_def,
    ptJet2To1_def]; ring

/-- The Elsgolts variational derivative annihilates `diffceDivergenceLag` identically. -/
theorem elsgoltsDeriv_diffceDivergenceLag (z : DODEJet) :
    elsgoltsDeriv diffceDivergenceLag z = 0 := by
  rw [elsgoltsDeriv_def]
  simp [lagPartialU_def, lagPartialUm_def, lagPartialV_def, lagPartialVm_def,
    diffceDivergenceLag_def]

/-- Explicit formula `horizVarDeriv diffceDivergenceLag z = 2 (t - t⁻)` on `DODEJet`. -/
theorem horizVarDeriv_diffceDivergenceLag (z : DODEJet) :
    horizVarDeriv diffceDivergenceLag z = 2 * (z.2.1.1 - z.2.2.1) := by
  have ht : lagPartialT diffceDivergenceLag (dodeToLag z) = -2 * z.2.1.1 := by
    rw [lagPartialT_def]; simp only [dodeToLag_def, ptJet2To1_def, diffceDivergenceLag_def]
    have h := ((hasDerivAt_const z.2.1.1 (z.2.2.1 ^ 2)).fun_sub (hasDerivAt_pow 2 z.2.1.1)).deriv
    simp at h ⊢
  have htm : lagPartialTm diffceDivergenceLag (dodeToLagPlus z) = 2 * z.2.1.1 := by
    rw [lagPartialTm_def]; simp only [dodeToLagPlus_def, ptJet2To1_def, diffceDivergenceLag_def]
    have h := ((hasDerivAt_pow 2 z.2.1.1).fun_sub (hasDerivAt_const z.2.1.1 (z.1.1 ^ 2))).deriv
    simp at h ⊢
  have hbar_eq : (fun r : DiffIntJet ↦
      r.2.1.2.2 * (lagPartialV diffceDivergenceLag (r.2.1, r.2.2) +
          lagPartialVm diffceDivergenceLag (r.1, r.2.1)) -
        diffceDivergenceLag (r.2.1, r.2.2)) = fun r ↦ r.2.1.1 ^ 2 - r.2.2.1 ^ 2 := by
    ext; simp [lagPartialV_def, lagPartialVm_def, diffceDivergenceLag_def]
  have hfun : (fun h : ℝ ↦ let x := dodeToDiffInt z + h • dtVec1 z; x.2.1.1 ^ 2 - x.2.2.1 ^ 2) =
      fun h ↦ (z.2.1.1 + h) ^ 2 - (z.2.2.1 + h) ^ 2 := by
    ext; simp [dodeToDiffInt_def, ptJet2To1_def, dtTangent1_def]
  have hsq : ∀ c : ℝ, HasDerivAt (fun h : ℝ ↦ (c + h) ^ 2) (2 * c) 0 := fun c ↦ by
    simpa [Function.comp_def] using ((by simpa using hasDerivAt_pow 2 c :
      HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * c) (c + 0)).comp 0 ((hasDerivAt_id' 0).const_add c))
  rw [horizVarDeriv_def, ht, htm, hbar_eq, totalDerivBar_def, fderiv_apply_eq_deriv (by fun_prop),
    hfun, ((hsq z.2.1.1).fun_sub (hsq z.2.2.1)).deriv]; ring

/-- Along every trajectory `u` and every nonzero delay `τ ≠ 0`, `horizVarDeriv` fails to
annihilate `diffceDivergenceLag`: `horizVarDeriv = 2 τ ≠ 0`. -/
theorem horizVarDeriv_diffceDivergenceLag_ne_zero {τ : ℝ} (hτ : τ ≠ 0) (u : ℝ → ℝ) (t : ℝ) :
    horizVarDeriv diffceDivergenceLag (curveDODEJet u τ t) = 2 * τ ∧
      horizVarDeriv diffceDivergenceLag (curveDODEJet u τ t) ≠ 0 := by
  have hval : horizVarDeriv diffceDivergenceLag (curveDODEJet u τ t) = 2 * τ := by
    rw [horizVarDeriv_diffceDivergenceLag]; simp [curveDODEJet_def, curveJet2_def]
  exact ⟨hval, by rw [hval]; exact mul_ne_zero two_ne_zero hτ⟩

end Papers.arxiv_2303_09102
