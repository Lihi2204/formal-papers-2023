module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stepien, Krzysztof Pomorski,
   "Bogomolny approach in description of superconducting structures", arXiv:2308.09172 (v1),
   https://arxiv.org/abs/2308.09172v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cylindrical Coordinate Geometry and 2D Strong Necessary Conditions

Formalization of Sections 4 and 5 of Łukasz T. Stępień and Krzysztof Pomorski,
*Bogomolny approach in description of superconducting structures* (`arXiv:2308.09172v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Cylindrical Coordinate Geometry**: `cylindricalCoordMap`, planar partial derivatives
   `partialPhi`, `partialZ`, `partialRealPhi`, `partialRealZ`, and the radial-slice chain rule
   along curves `r ↦ (φ(r), z(r))` on a curved superconducting wire.
2. **2D Scalar Euler–Lagrange & Strong Necessary Conditions (CSNC)**: jet partial derivatives
   `jetPartialU`, `jetPartialUx`, `jetPartialUt`, the 2D Euler–Lagrange operator `eulerLagrange2D`,
   the strong necessary conditions `IsStrongNecessary2D`, and the proof that CSNC on an open
   neighborhood implies the Euler–Lagrange equation.
3. **Gauge Invariance under Null & Divergent Invariants**: additivity `eulerLagrange2D_add`,
   invariance under Euler–Lagrange-null terms, and vanishing of `eulerLagrange2D` on 2D
   divergent invariants `divergentInvariant2D R2 R3`.
4. **Topological Sectors & Topological Charge**: sine-Gordon potential `sineGordonPotential`,
   translational shift periodicity, 1D topological charge `topCharge1D`, evaluation on kink
   sectors `(m, n)`, and the 2D generalized topological charge density `topDensity2D`.
5. **Multi-Field 2D Euler–Lagrange & CSNC**: 4-field 2D Euler–Lagrange system for
   `(ω, ω*, A_φ, A_z)` with vanishing radial gauge potential `A_r = 0`, and derivation of all four
   second-order Euler–Lagrange equations from the 10-equation strong necessary conditions.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2308_09172

/-! ### 1. Cylindrical Coordinate Geometry of Curved Superconducting Wire -/

section CylindricalGeometry

/-- Cylindrical coordinate parametrization `(r, φ, z) ↦ (r cos φ, r sin φ, z)` in `ℝ³`
describing the geometry of a curved superconducting nanocable. -/
noncomputable def cylindricalCoordMap (r phi z : ℝ) : ℝ × ℝ × ℝ :=
  (r * Real.cos phi, r * Real.sin phi, z)

/-- Definitional unfolding of `cylindricalCoordMap`. -/
theorem cylindricalCoordMap_def (r phi z : ℝ) :
    cylindricalCoordMap r phi z = (r * Real.cos phi, r * Real.sin phi, z) := by
  unfold cylindricalCoordMap; rfl

/-- Evaluation of `cylindricalCoordMap` on explicit coordinates. -/
@[simp] theorem cylindricalCoordMap_apply (r phi z : ℝ) :
    cylindricalCoordMap r phi z = (r * Real.cos phi, r * Real.sin phi, z) :=
  cylindricalCoordMap_def r phi z

/-- Transverse squared radius `(r cos φ)² + (r sin φ)² = r²` in cylindrical coordinates. -/
theorem cylindricalCoordMap_transverse_normSq (r phi z : ℝ) :
    (cylindricalCoordMap r phi z).1 ^ 2 + (cylindricalCoordMap r phi z).2.1 ^ 2 = r ^ 2 := by
  simp only [cylindricalCoordMap_apply]
  calc
    (r * Real.cos phi) ^ 2 + (r * Real.sin phi) ^ 2 =
        r ^ 2 * (Real.cos phi ^ 2 + Real.sin phi ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- First-coordinate (`φ`) partial derivative of a complex-valued field `ω : ℝ × ℝ → ℂ`. -/
noncomputable def partialPhi (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := partialFst f p

/-- Second-coordinate (`z`) partial derivative of a complex-valued field `ω : ℝ × ℝ → ℂ`. -/
noncomputable def partialZ (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := partialSnd f p

/-- Definitional unfolding of `partialPhi`. -/
theorem partialPhi_def (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialPhi f p = deriv (fun s ↦ f (s, p.2)) p.1 := by
  unfold partialPhi; rfl

/-- Definitional unfolding of `partialZ`. -/
theorem partialZ_def (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialZ f p = deriv (fun s ↦ f (p.1, s)) p.2 := by
  unfold partialZ; rfl

/-- Evaluation of `partialPhi` at `(φ, z)`. -/
@[simp] theorem partialPhi_apply (f : ℝ × ℝ → ℂ) (phi z : ℝ) :
    partialPhi f (phi, z) = deriv (fun s ↦ f (s, z)) phi := partialPhi_def f (phi, z)

/-- Evaluation of `partialZ` at `(φ, z)`. -/
@[simp] theorem partialZ_apply (f : ℝ × ℝ → ℂ) (phi z : ℝ) :
    partialZ f (phi, z) = deriv (fun s ↦ f (phi, s)) z := partialZ_def f (phi, z)

/-- First-coordinate (`φ`) partial derivative of a real-valued field `u : ℝ × ℝ → ℝ`. -/
noncomputable def partialRealPhi (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := partialFst u p

/-- Second-coordinate (`z`) partial derivative of a real-valued field `u : ℝ × ℝ → ℝ`. -/
noncomputable def partialRealZ (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := partialSnd u p

/-- Definitional unfolding of `partialRealPhi`. -/
theorem partialRealPhi_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialRealPhi u p = deriv (fun s ↦ u (s, p.2)) p.1 := by
  unfold partialRealPhi; rfl

/-- Definitional unfolding of `partialRealZ`. -/
theorem partialRealZ_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialRealZ u p = deriv (fun s ↦ u (p.1, s)) p.2 := by
  unfold partialRealZ; rfl

/-- Evaluation of `partialRealPhi` at `(φ, z)`. -/
@[simp] theorem partialRealPhi_apply (u : ℝ × ℝ → ℝ) (phi z : ℝ) :
    partialRealPhi u (phi, z) = deriv (fun s ↦ u (s, z)) phi := partialRealPhi_def u (phi, z)

/-- Evaluation of `partialRealZ` at `(φ, z)`. -/
@[simp] theorem partialRealZ_apply (u : ℝ × ℝ → ℝ) (phi z : ℝ) :
    partialRealZ u (phi, z) = deriv (fun s ↦ u (phi, s)) z := partialRealZ_def u (phi, z)

/-- Radial-slice chain rule `d/dr = (dφ/dr) ∂_φ + (dz/dr) ∂_z` along a radial parametrization
`s ↦ (phiCurve s, zCurve s)` of a curved superconducting wire. -/
theorem hasDerivAt_radialSlice (omega : ℝ × ℝ → ℂ) (phiCurve zCurve : ℝ → ℝ) (r : ℝ)
    (hphi : DifferentiableAt ℝ phiCurve r) (hz : DifferentiableAt ℝ zCurve r)
    (homega : DifferentiableAt ℝ omega (phiCurve r, zCurve r)) :
    HasDerivAt (fun s ↦ omega (phiCurve s, zCurve s))
      (((deriv phiCurve r : ℝ) : ℂ) * partialPhi omega (phiCurve r, zCurve r) +
        ((deriv zCurve r : ℝ) : ℂ) * partialZ omega (phiCurve r, zCurve r)) r := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ (phiCurve s, zCurve s))
      (deriv phiCurve r, deriv zCurve r) r := hphi.hasDerivAt.prodMk hz.hasDerivAt
  have homega_part : HasFDerivAt omega
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (partialFst omega (phiCurve r, zCurve r)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (partialSnd omega (phiCurve r, zCurve r)))
      (phiCurve r, zCurve r) := homega.hasFDerivAt.hasFDerivAt_of_partial
  simpa [Function.comp_def, Complex.real_smul, partialPhi_def, partialZ_def,
    partialFst_def, partialSnd_def] using homega_part.comp_hasDerivAt r hcurve

/-- Derivative formula along a radial slice `s ↦ (phiCurve s, zCurve s)`. -/
theorem deriv_radialSlice (omega : ℝ × ℝ → ℂ) (phiCurve zCurve : ℝ → ℝ) (r : ℝ)
    (hphi : DifferentiableAt ℝ phiCurve r) (hz : DifferentiableAt ℝ zCurve r)
    (homega : DifferentiableAt ℝ omega (phiCurve r, zCurve r)) :
    deriv (fun s ↦ omega (phiCurve s, zCurve s)) r =
      ((deriv phiCurve r : ℝ) : ℂ) * partialPhi omega (phiCurve r, zCurve r) +
        ((deriv zCurve r : ℝ) : ℂ) * partialZ omega (phiCurve r, zCurve r) :=
  (hasDerivAt_radialSlice omega phiCurve zCurve r hphi hz homega).deriv

end CylindricalGeometry

/-! ### 2. 2D Scalar Euler–Lagrange Operator & Strong Necessary Conditions (CSNC) -/

section ScalarCSNC2D

/-- Jet partial derivative `∂F/∂u` of a 2D first-order Lagrangian `F(u, u_x, u_t)`. -/
noncomputable def jetPartialU (F : ℝ × ℝ × ℝ → ℝ) (u ux ut : ℝ) : ℝ :=
  deriv (fun q ↦ F (q, ux, ut)) u

/-- Jet partial derivative `∂F/∂u_x` of a 2D first-order Lagrangian `F(u, u_x, u_t)`. -/
noncomputable def jetPartialUx (F : ℝ × ℝ × ℝ → ℝ) (u ux ut : ℝ) : ℝ :=
  deriv (fun vx ↦ F (u, vx, ut)) ux

/-- Jet partial derivative `∂F/∂u_t` of a 2D first-order Lagrangian `F(u, u_x, u_t)`. -/
noncomputable def jetPartialUt (F : ℝ × ℝ × ℝ → ℝ) (u ux ut : ℝ) : ℝ :=
  deriv (fun vt ↦ F (u, ux, vt)) ut

/-- Definitional unfolding of `jetPartialU`. -/
theorem jetPartialU_def (F : ℝ × ℝ × ℝ → ℝ) (u ux ut : ℝ) :
    jetPartialU F u ux ut = deriv (fun q ↦ F (q, ux, ut)) u := by unfold jetPartialU; rfl

/-- Definitional unfolding of `jetPartialUx`. -/
theorem jetPartialUx_def (F : ℝ × ℝ × ℝ → ℝ) (u ux ut : ℝ) :
    jetPartialUx F u ux ut = deriv (fun vx ↦ F (u, vx, ut)) ux := by unfold jetPartialUx; rfl

/-- Definitional unfolding of `jetPartialUt`. -/
theorem jetPartialUt_def (F : ℝ × ℝ × ℝ → ℝ) (u ux ut : ℝ) :
    jetPartialUt F u ux ut = deriv (fun vt ↦ F (u, ux, vt)) ut := by unfold jetPartialUt; rfl

/-- Vanishing of `jetPartialU` on the zero Lagrangian. -/
@[simp] theorem jetPartialU_zero (u ux ut : ℝ) : jetPartialU 0 u ux ut = 0 := by
  rw [jetPartialU_def]; simp

/-- Vanishing of `jetPartialUx` on the zero Lagrangian. -/
@[simp] theorem jetPartialUx_zero (u ux ut : ℝ) : jetPartialUx 0 u ux ut = 0 := by
  rw [jetPartialUx_def]; simp

/-- Vanishing of `jetPartialUt` on the zero Lagrangian. -/
@[simp] theorem jetPartialUt_zero (u ux ut : ℝ) : jetPartialUt 0 u ux ut = 0 := by
  rw [jetPartialUt_def]; simp

/-- Pointwise 2D scalar Euler–Lagrange operator
`F_{,u} - d/dx(F_{,u_x}) - d/dt(F_{,u_t})` evaluated along a field `u : ℝ × ℝ → ℝ` at `p`. -/
noncomputable def eulerLagrange2D (F : ℝ × ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  jetPartialU F (u p) (partialRealPhi u p) (partialRealZ u p) -
    partialRealPhi (fun q ↦ jetPartialUx F (u q) (partialRealPhi u q) (partialRealZ u q)) p -
    partialRealZ (fun q ↦ jetPartialUt F (u q) (partialRealPhi u q) (partialRealZ u q)) p

/-- Definitional unfolding of `eulerLagrange2D`. -/
theorem eulerLagrange2D_def (F : ℝ × ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerLagrange2D F u p =
      jetPartialU F (u p) (partialRealPhi u p) (partialRealZ u p) -
        partialRealPhi (fun q ↦ jetPartialUx F (u q) (partialRealPhi u q) (partialRealZ u q)) p -
        partialRealZ (fun q ↦ jetPartialUt F (u q) (partialRealPhi u q) (partialRealZ u q)) p := by
  unfold eulerLagrange2D; rfl

/-- Vanishing of `eulerLagrange2D` on the zero Lagrangian. -/
@[simp] theorem eulerLagrange2D_zero (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerLagrange2D 0 u p = 0 := by
  rw [eulerLagrange2D_def]; simp [partialRealPhi_def, partialRealZ_def]

/-- Pointwise 2D Strong Necessary Conditions (CSNC): simultaneous vanishing of the three first-order
jet partial derivatives `F_{,u} = 0`, `F_{,u_x} = 0`, and `F_{,u_t} = 0`. -/
def IsStrongNecessary2D (F : ℝ × ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  jetPartialU F (u p) (partialRealPhi u p) (partialRealZ u p) = 0 ∧
    jetPartialUx F (u p) (partialRealPhi u p) (partialRealZ u p) = 0 ∧
    jetPartialUt F (u p) (partialRealPhi u p) (partialRealZ u p) = 0

/-- Definitional unfolding of `IsStrongNecessary2D`. -/
theorem isStrongNecessary2D_def (F : ℝ × ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsStrongNecessary2D F u p ↔
      jetPartialU F (u p) (partialRealPhi u p) (partialRealZ u p) = 0 ∧
        jetPartialUx F (u p) (partialRealPhi u p) (partialRealZ u p) = 0 ∧
        jetPartialUt F (u p) (partialRealPhi u p) (partialRealZ u p) = 0 := by
  unfold IsStrongNecessary2D; rfl

/-- If `IsStrongNecessary2D F u q` holds eventually in a neighborhood of `p`, then `u` satisfies
the 2D Euler–Lagrange equation `eulerLagrange2D F u p = 0` at `p`. -/
theorem eulerLagrange2D_eq_zero_of_eventually_isStrongNecessary2D
    {F : ℝ × ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hcsnc : ∀ᶠ q in 𝓝 p, IsStrongNecessary2D F u q) :
    eulerLagrange2D F u p = 0 := by
  have hp : IsStrongNecessary2D F u p := hcsnc.self_of_nhds
  have hphi_slice :
      (fun x ↦ jetPartialUx F (u (x, p.2)) (partialRealPhi u (x, p.2)) (partialRealZ u (x, p.2)))
        =ᶠ[𝓝 p.1] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hcsnc]
      with x hx
    exact ((isStrongNecessary2D_def F u (x, p.2)).mp hx).2.1
  have hz_slice :
      (fun y ↦ jetPartialUt F (u (p.1, y)) (partialRealPhi u (p.1, y)) (partialRealZ u (p.1, y)))
        =ᶠ[𝓝 p.2] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hcsnc]
      with y hy
    exact ((isStrongNecessary2D_def F u (p.1, y)).mp hy).2.2
  rw [eulerLagrange2D_def, ((isStrongNecessary2D_def F u p).mp hp).1,
    partialRealPhi_def, hphi_slice.deriv_eq, partialRealZ_def, hz_slice.deriv_eq]
  simp

/-- If `IsStrongNecessary2D F u q` holds on an open neighborhood `U` of `p`, then `u` satisfies
the 2D Euler–Lagrange equation `eulerLagrange2D F u p = 0` at `p`. -/
theorem eulerLagrange2D_eq_zero_of_isStrongNecessary2D
    {F : ℝ × ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hcsnc : ∀ q ∈ U, IsStrongNecessary2D F u q) :
    eulerLagrange2D F u p = 0 :=
  eulerLagrange2D_eq_zero_of_eventually_isStrongNecessary2D
    (Filter.Eventually.mono (hU.mem_nhds hp) hcsnc)

end ScalarCSNC2D

/-! ### 3. Gauge Invariance under Null and Divergent Invariants -/

section GaugeInvariance2D

private lemma contDiffAt_jet2D {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u p) :
    ContDiffAt ℝ 1 (fun q ↦ (u q, partialRealPhi u q, partialRealZ u q)) p := by
  have hu1 : ContDiffAt ℝ 1 (fun q ↦ fderiv ℝ u q (1, 0)) p :=
    (hu.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
  have hu2 : ContDiffAt ℝ 1 (fun q ↦ fderiv ℝ u q (0, 1)) p :=
    (hu.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
  have hphi : ContDiffAt ℝ 1 (partialRealPhi u) p := by
    refine hu1.congr_of_eventuallyEq ?_
    filter_upwards [hu.eventually (by simp)] with q hq
    change partialFst u q = fderiv ℝ u q (1, 0)
    exact ((hq.differentiableAt (by norm_num)).hasFDerivAt).partialFst_eq
  have hz : ContDiffAt ℝ 1 (partialRealZ u) p := by
    refine hu2.congr_of_eventuallyEq ?_
    filter_upwards [hu.eventually (by simp)] with q hq
    change partialSnd u q = fderiv ℝ u q (0, 1)
    exact ((hq.differentiableAt (by norm_num)).hasFDerivAt).partialSnd_eq
  exact (hu.of_le one_le_two).prodMk (hphi.prodMk hz)

private lemma differentiableAt_jet_slices {G : ℝ × ℝ × ℝ → ℝ} {v₁ v₂ v₃ : ℝ}
    (hG : ContDiffAt ℝ 1 G (v₁, v₂, v₃)) :
    DifferentiableAt ℝ (fun q ↦ G (q, v₂, v₃)) v₁ ∧
      DifferentiableAt ℝ (fun vx ↦ G (v₁, vx, v₃)) v₂ ∧
      DifferentiableAt ℝ (fun vt ↦ G (v₁, v₂, vt)) v₃ :=
  ⟨(hG.differentiableAt one_ne_zero).comp v₁
     (differentiableAt_id.prodMk (differentiableAt_const _)),
   (hG.differentiableAt one_ne_zero).comp v₂
     ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _))),
   (hG.differentiableAt one_ne_zero).comp v₃
     ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id))⟩

private lemma differentiableAt_jetPartialUx_comp {G : ℝ × ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hG : ContDiffAt ℝ 2 G (u p, partialRealPhi u p, partialRealZ u p))
    (hu : ContDiffAt ℝ 2 u p) :
    DifferentiableAt ℝ
      (fun q ↦ jetPartialUx G (u q) (partialRealPhi u q) (partialRealZ u q)) p := by
  let j : ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ (u q, partialRealPhi u q, partialRealZ u q)
  have hj : ContDiffAt ℝ 1 j p := contDiffAt_jet2D hu
  have hcomp : ContDiffAt ℝ 1 (fun q ↦ fderiv ℝ G (j q) (0, 1, 0)) p :=
    ((hG.fderiv_right (m := 1) le_rfl).comp p hj).clm_apply contDiffAt_const
  refine (hcomp.differentiableAt one_ne_zero).congr_of_eventuallyEq ?_
  filter_upwards [hj.continuousAt.preimage_mem_nhds (hG.eventually (by simp))] with q hq
  have hGq : ContDiffAt ℝ 2 G (j q) := hq
  have hline : HasDerivAt (fun vx ↦ G (u q, vx, partialRealZ u q))
      (fderiv ℝ G (j q) (0, 1, 0)) (partialRealPhi u q) := by
    have hcurve : HasDerivAt (fun vx : ℝ ↦ (u q, vx, partialRealZ u q)) (0, 1, 0)
        (partialRealPhi u q) :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
    simpa [Function.comp_def, j] using
      ((hGq.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt
        (partialRealPhi u q) hcurve
  rw [jetPartialUx_def, hline.deriv]

private lemma differentiableAt_jetPartialUt_comp {G : ℝ × ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hG : ContDiffAt ℝ 2 G (u p, partialRealPhi u p, partialRealZ u p))
    (hu : ContDiffAt ℝ 2 u p) :
    DifferentiableAt ℝ
      (fun q ↦ jetPartialUt G (u q) (partialRealPhi u q) (partialRealZ u q)) p := by
  let j : ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ (u q, partialRealPhi u q, partialRealZ u q)
  have hj : ContDiffAt ℝ 1 j p := contDiffAt_jet2D hu
  have hcomp : ContDiffAt ℝ 1 (fun q ↦ fderiv ℝ G (j q) (0, 0, 1)) p :=
    ((hG.fderiv_right (m := 1) le_rfl).comp p hj).clm_apply contDiffAt_const
  refine (hcomp.differentiableAt one_ne_zero).congr_of_eventuallyEq ?_
  filter_upwards [hj.continuousAt.preimage_mem_nhds (hG.eventually (by simp))] with q hq
  have hGq : ContDiffAt ℝ 2 G (j q) := hq
  have hline : HasDerivAt (fun vt ↦ G (u q, partialRealPhi u q, vt))
      (fderiv ℝ G (j q) (0, 0, 1)) (partialRealZ u q) := by
    have hcurve : HasDerivAt (fun vt : ℝ ↦ (u q, partialRealPhi u q, vt)) (0, 0, 1)
        (partialRealZ u q) :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    simpa [Function.comp_def, j] using
      ((hGq.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt
        (partialRealZ u q) hcurve
  rw [jetPartialUt_def, hline.deriv]

/-- Pointwise additivity of `eulerLagrange2D` for `C²` Lagrangians along a `C²` field `u`. -/
theorem eulerLagrange2D_add {F Inv : ℝ × ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F (u p, partialRealPhi u p, partialRealZ u p))
    (hInv : ContDiffAt ℝ 2 Inv (u p, partialRealPhi u p, partialRealZ u p))
    (hu : ContDiffAt ℝ 2 u p) :
    eulerLagrange2D (fun z ↦ F z + Inv z) u p =
      eulerLagrange2D F u p + eulerLagrange2D Inv u p := by
  have hjet := (contDiffAt_jet2D hu).continuousAt
  have hU_term :
      jetPartialU (fun z ↦ F z + Inv z) (u p) (partialRealPhi u p) (partialRealZ u p) =
        jetPartialU F (u p) (partialRealPhi u p) (partialRealZ u p) +
          jetPartialU Inv (u p) (partialRealPhi u p) (partialRealZ u p) := by
    rw [jetPartialU_def, jetPartialU_def, jetPartialU_def]
    exact deriv_fun_add (differentiableAt_jet_slices (hF.of_le one_le_two)).1
      (differentiableAt_jet_slices (hInv.of_le one_le_two)).1
  have hUx_ev :
      (fun q ↦ jetPartialUx (fun z ↦ F z + Inv z) (u q) (partialRealPhi u q) (partialRealZ u q))
        =ᶠ[𝓝 p] fun q ↦
          jetPartialUx F (u q) (partialRealPhi u q) (partialRealZ u q) +
            jetPartialUx Inv (u q) (partialRealPhi u q) (partialRealZ u q) := by
    filter_upwards [hjet.preimage_mem_nhds ((hF.of_le one_le_two).eventually (by simp)),
      hjet.preimage_mem_nhds ((hInv.of_le one_le_two).eventually (by simp))] with q hFq hInvq
    rw [jetPartialUx_def, jetPartialUx_def, jetPartialUx_def]
    exact deriv_fun_add (differentiableAt_jet_slices hFq).2.1
      (differentiableAt_jet_slices hInvq).2.1
  have hUt_ev :
      (fun q ↦ jetPartialUt (fun z ↦ F z + Inv z) (u q) (partialRealPhi u q) (partialRealZ u q))
        =ᶠ[𝓝 p] fun q ↦
          jetPartialUt F (u q) (partialRealPhi u q) (partialRealZ u q) +
            jetPartialUt Inv (u q) (partialRealPhi u q) (partialRealZ u q) := by
    filter_upwards [hjet.preimage_mem_nhds ((hF.of_le one_le_two).eventually (by simp)),
      hjet.preimage_mem_nhds ((hInv.of_le one_le_two).eventually (by simp))] with q hFq hInvq
    rw [jetPartialUt_def, jetPartialUt_def, jetPartialUt_def]
    exact deriv_fun_add (differentiableAt_jet_slices hFq).2.2
      (differentiableAt_jet_slices hInvq).2.2
  have hdUxF : DifferentiableAt ℝ (fun x ↦
      jetPartialUx F (u (x, p.2)) (partialRealPhi u (x, p.2)) (partialRealZ u (x, p.2))) p.1 :=
    DifferentiableAt.comp (g := fun q ↦
        jetPartialUx F (u q) (partialRealPhi u q) (partialRealZ u q)) p.1
      (differentiableAt_jetPartialUx_comp hF hu)
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hdUxInv : DifferentiableAt ℝ (fun x ↦
      jetPartialUx Inv (u (x, p.2)) (partialRealPhi u (x, p.2)) (partialRealZ u (x, p.2))) p.1 :=
    DifferentiableAt.comp (g := fun q ↦
        jetPartialUx Inv (u q) (partialRealPhi u q) (partialRealZ u q)) p.1
      (differentiableAt_jetPartialUx_comp hInv hu)
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hdUtF : DifferentiableAt ℝ (fun y ↦
      jetPartialUt F (u (p.1, y)) (partialRealPhi u (p.1, y)) (partialRealZ u (p.1, y))) p.2 :=
    DifferentiableAt.comp (g := fun q ↦
        jetPartialUt F (u q) (partialRealPhi u q) (partialRealZ u q)) p.2
      (differentiableAt_jetPartialUt_comp hF hu)
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have hdUtInv : DifferentiableAt ℝ (fun y ↦
      jetPartialUt Inv (u (p.1, y)) (partialRealPhi u (p.1, y)) (partialRealZ u (p.1, y))) p.2 :=
    DifferentiableAt.comp (g := fun q ↦
        jetPartialUt Inv (u q) (partialRealPhi u q) (partialRealZ u q)) p.2
      (differentiableAt_jetPartialUt_comp hInv hu)
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have hUx_slice :
      (fun x ↦ jetPartialUx (fun z ↦ F z + Inv z) (u (x, p.2))
        (partialRealPhi u (x, p.2)) (partialRealZ u (x, p.2))) =ᶠ[𝓝 p.1]
      fun x ↦ jetPartialUx F (u (x, p.2)) (partialRealPhi u (x, p.2)) (partialRealZ u (x, p.2)) +
        jetPartialUx Inv (u (x, p.2)) (partialRealPhi u (x, p.2)) (partialRealZ u (x, p.2)) :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hUx_ev
  have hUt_slice :
      (fun y ↦ jetPartialUt (fun z ↦ F z + Inv z) (u (p.1, y))
        (partialRealPhi u (p.1, y)) (partialRealZ u (p.1, y))) =ᶠ[𝓝 p.2]
      fun y ↦ jetPartialUt F (u (p.1, y)) (partialRealPhi u (p.1, y)) (partialRealZ u (p.1, y)) +
        jetPartialUt Inv (u (p.1, y)) (partialRealPhi u (p.1, y)) (partialRealZ u (p.1, y)) :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hUt_ev
  have hphi_eq :
      partialRealPhi (fun q ↦ jetPartialUx (fun z ↦ F z + Inv z) (u q)
        (partialRealPhi u q) (partialRealZ u q)) p =
      partialRealPhi (fun q ↦ jetPartialUx F (u q) (partialRealPhi u q) (partialRealZ u q)) p +
        partialRealPhi (fun q ↦
          jetPartialUx Inv (u q) (partialRealPhi u q) (partialRealZ u q)) p := by
    rw [partialRealPhi_def, partialRealPhi_def, partialRealPhi_def, hUx_slice.deriv_eq]
    exact deriv_fun_add hdUxF hdUxInv
  have hz_eq :
      partialRealZ (fun q ↦ jetPartialUt (fun z ↦ F z + Inv z) (u q)
        (partialRealPhi u q) (partialRealZ u q)) p =
      partialRealZ (fun q ↦ jetPartialUt F (u q) (partialRealPhi u q) (partialRealZ u q)) p +
        partialRealZ (fun q ↦
          jetPartialUt Inv (u q) (partialRealPhi u q) (partialRealZ u q)) p := by
    rw [partialRealZ_def, partialRealZ_def, partialRealZ_def, hUt_slice.deriv_eq]
    exact deriv_fun_add hdUtF hdUtInv
  rw [eulerLagrange2D_def, eulerLagrange2D_def, eulerLagrange2D_def, hU_term, hphi_eq, hz_eq]
  ring

/-- Gauge invariance of the 2D Euler–Lagrange equation under addition of a null Lagrangian
`Inv` whose Euler–Lagrange expression vanishes at `p`. -/
theorem eulerLagrange2D_add_invariant {F Inv : ℝ × ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F (u p, partialRealPhi u p, partialRealZ u p))
    (hInv : ContDiffAt ℝ 2 Inv (u p, partialRealPhi u p, partialRealZ u p))
    (hu : ContDiffAt ℝ 2 u p) (hnull : eulerLagrange2D Inv u p = 0) :
    eulerLagrange2D (fun z ↦ F z + Inv z) u p = eulerLagrange2D F u p := by
  rw [eulerLagrange2D_add hF hInv hu, hnull, add_zero]

/-- 2D divergent invariant `d/dx(R₂(u)) + d/dt(R₃(u)) = R₂'(u) u_x + R₃'(u) u_t` in jet
coordinates `(u, u_x, u_t)`. -/
noncomputable def divergentInvariant2D (R2 R3 : ℝ → ℝ) (u ux ut : ℝ) : ℝ :=
  deriv R2 u * ux + deriv R3 u * ut

/-- Definitional unfolding of `divergentInvariant2D`. -/
theorem divergentInvariant2D_def (R2 R3 : ℝ → ℝ) (u ux ut : ℝ) :
    divergentInvariant2D R2 R3 u ux ut = deriv R2 u * ux + deriv R3 u * ut := by
  unfold divergentInvariant2D; rfl

/-- Evaluation of `divergentInvariant2D` on jet coordinates. -/
@[simp] theorem divergentInvariant2D_apply (R2 R3 : ℝ → ℝ) (u ux ut : ℝ) :
    divergentInvariant2D R2 R3 u ux ut = deriv R2 u * ux + deriv R3 u * ut :=
  divergentInvariant2D_def R2 R3 u ux ut

private lemma contDiff_deriv_of_three {R : ℝ → ℝ} (hR : ContDiff ℝ 3 R) :
    ContDiff ℝ 2 (deriv R) := by
  have h := (hR.fderiv_right (m := 2) (by norm_num)).clm_apply (contDiff_const (c := (1 : ℝ)))
  simpa [Function.comp_def] using h

/-- Regularity of `divergentInvariant2D R2 R3` when `R₂, R₃` are `C³`. -/
theorem contDiff_divergentInvariant2D {R2 R3 : ℝ → ℝ}
    (hR2 : ContDiff ℝ 3 R2) (hR3 : ContDiff ℝ 3 R3) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ divergentInvariant2D R2 R3 z.1 z.2.1 z.2.2) := by
  have heq : (fun z : ℝ × ℝ × ℝ ↦ divergentInvariant2D R2 R3 z.1 z.2.1 z.2.2) =
      fun z : ℝ × ℝ × ℝ ↦ deriv R2 z.1 * z.2.1 + deriv R3 z.1 * z.2.2 :=
    funext fun z ↦ divergentInvariant2D_def R2 R3 z.1 z.2.1 z.2.2
  rw [heq]
  exact (((contDiff_deriv_of_three hR2).comp contDiff_fst).mul (contDiff_fst.comp contDiff_snd)).add
    (((contDiff_deriv_of_three hR3).comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd))

/-- Every 2D divergent invariant `R₂'(u) u_x + R₃'(u) u_t` (`R₂, R₃ ∈ C³`) identically satisfies
the 2D Euler–Lagrange equation along any `C²` field `u` (Clairaut symmetry of mixed partials). -/
theorem eulerLagrange2D_divergentInvariant2D {R2 R3 : ℝ → ℝ}
    (hR2 : ContDiff ℝ 3 R2) (hR3 : ContDiff ℝ 3 R3) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) :
    eulerLagrange2D (fun z ↦ divergentInvariant2D R2 R3 z.1 z.2.1 z.2.2) u p = 0 := by
  have hd2 : ContDiff ℝ 2 (deriv R2) := contDiff_deriv_of_three hR2
  have hd3 : ContDiff ℝ 2 (deriv R3) := contDiff_deriv_of_three hR3
  have hU :
      jetPartialU (fun z ↦ divergentInvariant2D R2 R3 z.1 z.2.1 z.2.2)
          (u p) (partialRealPhi u p) (partialRealZ u p) =
        deriv (deriv R2) (u p) * partialRealPhi u p +
          deriv (deriv R3) (u p) * partialRealZ u p := by
    rw [jetPartialU_def]
    have h1 : HasDerivAt (fun q ↦ deriv R2 q * partialRealPhi u p)
        (deriv (deriv R2) (u p) * partialRealPhi u p) (u p) :=
      ((hd2.differentiable (by norm_num)).differentiableAt.hasDerivAt).mul_const _
    have h2 : HasDerivAt (fun q ↦ deriv R3 q * partialRealZ u p)
        (deriv (deriv R3) (u p) * partialRealZ u p) (u p) :=
      ((hd3.differentiable (by norm_num)).differentiableAt.hasDerivAt).mul_const _
    have hfn : (fun q ↦ divergentInvariant2D R2 R3 q (partialRealPhi u p) (partialRealZ u p)) =
        fun q ↦ deriv R2 q * partialRealPhi u p + deriv R3 q * partialRealZ u p :=
      funext fun q ↦ divergentInvariant2D_def R2 R3 q (partialRealPhi u p) (partialRealZ u p)
    rw [hfn]
    exact (HasDerivAt.fun_add h1 h2).deriv
  have hUx_eq :
      (fun q ↦ jetPartialUx (fun z ↦ divergentInvariant2D R2 R3 z.1 z.2.1 z.2.2)
        (u q) (partialRealPhi u q) (partialRealZ u q)) = fun q ↦ deriv R2 (u q) := by
    ext q; rw [jetPartialUx_def]
    have h1 : HasDerivAt (fun vx : ℝ ↦ deriv R2 (u q) * vx + deriv R3 (u q) * partialRealZ u q)
        (deriv R2 (u q) * 1) (partialRealPhi u q) := by
      simpa using (hasDerivAt_id (partialRealPhi u q) |>.const_mul (deriv R2 (u q))).add_const
        (deriv R3 (u q) * partialRealZ u q)
    simp [divergentInvariant2D_apply, h1.deriv]
  have hUt_eq :
      (fun q ↦ jetPartialUt (fun z ↦ divergentInvariant2D R2 R3 z.1 z.2.1 z.2.2)
        (u q) (partialRealPhi u q) (partialRealZ u q)) = fun q ↦ deriv R3 (u q) := by
    ext q; rw [jetPartialUt_def]
    have h1 : HasDerivAt (fun vt : ℝ ↦ deriv R2 (u q) * partialRealPhi u q + deriv R3 (u q) * vt)
        (deriv R3 (u q) * 1) (partialRealZ u q) := by
      simpa using (hasDerivAt_id (partialRealZ u q) |>.const_mul (deriv R3 (u q))).const_add
        (deriv R2 (u q) * partialRealPhi u q)
    simp [divergentInvariant2D_apply, h1.deriv]
  have hphi_slice : DifferentiableAt ℝ (fun x ↦ u (x, p.2)) p.1 :=
    (hu.differentiableAt (by norm_num)).comp p.1
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hz_slice : DifferentiableAt ℝ (fun y ↦ u (p.1, y)) p.2 :=
    (hu.differentiableAt (by norm_num)).comp p.2
      ((differentiableAt_const _).prodMk differentiableAt_id)
  rw [eulerLagrange2D_def, hU, hUx_eq, hUt_eq]
  change deriv (deriv R2) (u p) * partialRealPhi u p + deriv (deriv R3) (u p) * partialRealZ u p -
    partialFst (fun q ↦ deriv R2 (u q)) p - partialSnd (fun q ↦ deriv R3 (u q)) p = 0
  rw [partialFst_comp_scalar (hd2.differentiable (by norm_num)).differentiableAt hphi_slice,
    partialSnd_comp_scalar (hd3.differentiable (by norm_num)).differentiableAt hz_slice]
  change deriv (deriv R2) (u p) * partialRealPhi u p + deriv (deriv R3) (u p) * partialRealZ u p -
    deriv (deriv R2) (u p) * partialRealPhi u p - deriv (deriv R3) (u p) * partialRealZ u p = 0
  ring

/-- Adding a 2D divergent invariant (`R₂, R₃ ∈ C³`) preserves the 2D Euler–Lagrange equation. -/
theorem eulerLagrange2D_add_divergentInvariant2D {F : ℝ × ℝ × ℝ → ℝ} {R2 R3 : ℝ → ℝ}
    (hR2 : ContDiff ℝ 3 R2) (hR3 : ContDiff ℝ 3 R3) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F (u p, partialRealPhi u p, partialRealZ u p))
    (hu : ContDiffAt ℝ 2 u p) :
    eulerLagrange2D (fun z ↦ F z + divergentInvariant2D R2 R3 z.1 z.2.1 z.2.2) u p =
      eulerLagrange2D F u p :=
  eulerLagrange2D_add_invariant hF (contDiff_divergentInvariant2D hR2 hR3).contDiffAt hu
    (eulerLagrange2D_divergentInvariant2D hR2 hR3 hu)

end GaugeInvariance2D

/-! ### 4. Topological Sectors and Topological Charge -/

section TopologicalCharge

/-- Sine-Gordon potential `V(u) = (μ² / λ²) (1 - cos(λ u))`. -/
noncomputable def sineGordonPotential (mu lam u : ℝ) : ℝ :=
  (mu ^ 2 / lam ^ 2) * (1 - Real.cos (lam * u))

/-- Definitional unfolding of `sineGordonPotential`. -/
theorem sineGordonPotential_def (mu lam u : ℝ) :
    sineGordonPotential mu lam u = (mu ^ 2 / lam ^ 2) * (1 - Real.cos (lam * u)) := by
  unfold sineGordonPotential; rfl

/-- Evaluation of `sineGordonPotential`. -/
@[simp] theorem sineGordonPotential_apply (mu lam u : ℝ) :
    sineGordonPotential mu lam u = (mu ^ 2 / lam ^ 2) * (1 - Real.cos (lam * u)) :=
  sineGordonPotential_def mu lam u

/-- Discrete translational symmetry `u ↦ u + (2π / λ) k` (`k ∈ ℤ`) of the sine-Gordon
potential for `λ ≠ 0`. -/
theorem sineGordonPotential_periodic_shift (mu lam u : ℝ) (hlam : lam ≠ 0) (k : ℤ) :
    sineGordonPotential mu lam (u + (2 * Real.pi / lam) * (k : ℝ)) =
      sineGordonPotential mu lam u := by
  simp only [sineGordonPotential_apply]
  have harg : lam * (u + (2 * Real.pi / lam) * (k : ℝ)) = lam * u + (k : ℝ) * (2 * Real.pi) := by
    field_simp
  rw [harg, Real.cos_periodic.int_mul k (lam * u)]

/-- 1D topological charge `Q_topol = ∫_a^b u'(x) dx`. -/
noncomputable def topCharge1D (u : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ x in a..b, deriv u x

/-- Definitional unfolding of `topCharge1D`. -/
theorem topCharge1D_def (u : ℝ → ℝ) (a b : ℝ) :
    topCharge1D u a b = ∫ x in a..b, deriv u x := by unfold topCharge1D; rfl

/-- Fundamental theorem of calculus evaluation `Q_topol = u(b) - u(a)` of the 1D topological
charge on `[a, b]`. -/
theorem topCharge1D_eq_sub {u : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ u x)
    (hint : IntervalIntegrable (deriv u) volume a b) :
    topCharge1D u a b = u b - u a := by
  rw [topCharge1D_def]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ (hu x hx).hasDerivAt) hint

/-- Topological sector evaluation `Q_topol = (2π / λ) (m - n)` on `[a, b]` for a kink
connecting vacuum `n` at `a` to vacuum `m` at `b`. -/
theorem topCharge1D_sector_eq {u : ℝ → ℝ} {a b lam : ℝ} {n m : ℤ}
    (hu : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ u x)
    (hint : IntervalIntegrable (deriv u) volume a b)
    (ha : u a = (2 * Real.pi / lam) * (n : ℝ))
    (hb : u b = (2 * Real.pi / lam) * (m : ℝ)) :
    topCharge1D u a b = (2 * Real.pi / lam) * ((m : ℝ) - (n : ℝ)) := by
  rw [topCharge1D_eq_sub hu hint, ha, hb]; ring

/-- Asymptotic topological sector charge `lim_{R → +∞} ∫_{-R}^R u'(x) dx = (2π / λ) (m - n)`
for a `C¹` configuration approaching `(2π / λ) n` as `x → -∞` and `(2π / λ) m` as `x → +∞`. -/
theorem tendsto_topCharge1D_sector {u : ℝ → ℝ} {lam : ℝ} {n m : ℤ}
    (hu : ContDiff ℝ 1 u)
    (hbot : Tendsto u atBot (𝓝 ((2 * Real.pi / lam) * (n : ℝ))))
    (htop : Tendsto u atTop (𝓝 ((2 * Real.pi / lam) * (m : ℝ)))) :
    Tendsto (fun R : ℝ ↦ topCharge1D u (-R) R) atTop
      (𝓝 ((2 * Real.pi / lam) * ((m : ℝ) - (n : ℝ)))) := by
  have hderiv_cont : Continuous (deriv u) := by
    have h1 := (hu.continuous_fderiv (by norm_num)).clm_apply (continuous_const (y := (1 : ℝ)))
    simpa [Function.comp_def] using h1
  have heq : (fun R : ℝ ↦ topCharge1D u (-R) R) = fun R : ℝ ↦ u R - u (-R) := funext fun R ↦
    topCharge1D_eq_sub (fun x _ ↦ (hu.differentiable one_ne_zero).differentiableAt)
      (hderiv_cont.intervalIntegrable (-R) R)
  rw [heq]
  have hsub := htop.sub (hbot.comp tendsto_neg_atTop_atBot)
  have hval : (2 * Real.pi / lam) * (m : ℝ) - (2 * Real.pi / lam) * (n : ℝ) =
      (2 * Real.pi / lam) * ((m : ℝ) - (n : ℝ)) := by ring
  rwa [hval] at hsub

/-- 2D generalized topological charge density
`G₁(ω, ω*) (ω_{,φ} ω*_{,z} - ω_{,z} ω*_{,φ})`. -/
def topDensity2D (G1 : ℂ → ℂ → ℂ)
    (omega omegaBar omegaPhi omegaZ omegaBarPhi omegaBarZ : ℂ) : ℂ :=
  G1 omega omegaBar * (omegaPhi * omegaBarZ - omegaZ * omegaBarPhi)

/-- Definitional unfolding of `topDensity2D`. -/
theorem topDensity2D_def (G1 : ℂ → ℂ → ℂ)
    (omega omegaBar omegaPhi omegaZ omegaBarPhi omegaBarZ : ℂ) :
    topDensity2D G1 omega omegaBar omegaPhi omegaZ omegaBarPhi omegaBarZ =
      G1 omega omegaBar * (omegaPhi * omegaBarZ - omegaZ * omegaBarPhi) := by
  unfold topDensity2D; rfl

/-- Evaluation of `topDensity2D`. -/
@[simp] theorem topDensity2D_apply (G1 : ℂ → ℂ → ℂ)
    (omega omegaBar omegaPhi omegaZ omegaBarPhi omegaBarZ : ℂ) :
    topDensity2D G1 omega omegaBar omegaPhi omegaZ omegaBarPhi omegaBarZ =
      G1 omega omegaBar * (omegaPhi * omegaBarZ - omegaZ * omegaBarPhi) :=
  topDensity2D_def G1 omega omegaBar omegaPhi omegaZ omegaBarPhi omegaBarZ

/-- Antisymmetry of `topDensity2D` under swapping `(φ, z)` partial derivatives. -/
theorem topDensity2D_swap_derivs (G1 : ℂ → ℂ → ℂ)
    (omega omegaBar omegaPhi omegaZ omegaBarPhi omegaBarZ : ℂ) :
    topDensity2D G1 omega omegaBar omegaZ omegaPhi omegaBarZ omegaBarPhi =
      -topDensity2D G1 omega omegaBar omegaPhi omegaZ omegaBarPhi omegaBarZ := by
  simp only [topDensity2D_apply]; ring

end TopologicalCharge

/-! ### 5. Multi-Field 2D Euler–Lagrange System & CSNC (`A_r = 0`) -/

section MultiFieldCSNC2D

/-- Pack the 4 active complex fields `(ω, ω*, A_φ, A_z)` (with `A_r = 0`) at `q : ℝ × ℝ` into
`Fin 4 → ℂ`. -/
def fieldTuple4 (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : Fin 4 → ℂ :=
  ![omega q, omegaBar q, APhi q, AZ q]

/-- Pack the `φ`-partial derivatives `(ω_{,φ}, ω*_{,φ}, A_{φ,φ}, A_{z,φ})` at `q : ℝ × ℝ`. -/
noncomputable def fieldPhiTuple4 (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : Fin 4 → ℂ :=
  ![partialPhi omega q, partialPhi omegaBar q, partialPhi APhi q, partialPhi AZ q]

/-- Pack the `z`-partial derivatives `(ω_{,z}, ω*_{,z}, A_{φ,z}, A_{z,z})` at `q : ℝ × ℝ`. -/
noncomputable def fieldZTuple4 (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : Fin 4 → ℂ :=
  ![partialZ omega q, partialZ omegaBar q, partialZ APhi q, partialZ AZ q]

/-- Definitional unfolding of `fieldTuple4`. -/
theorem fieldTuple4_def (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    fieldTuple4 omega omegaBar APhi AZ q = ![omega q, omegaBar q, APhi q, AZ q] := by
  unfold fieldTuple4; rfl

/-- Definitional unfolding of `fieldPhiTuple4`. -/
theorem fieldPhiTuple4_def (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    fieldPhiTuple4 omega omegaBar APhi AZ q =
      ![partialPhi omega q, partialPhi omegaBar q, partialPhi APhi q, partialPhi AZ q] := by
  unfold fieldPhiTuple4; rfl

/-- Definitional unfolding of `fieldZTuple4`. -/
theorem fieldZTuple4_def (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    fieldZTuple4 omega omegaBar APhi AZ q =
      ![partialZ omega q, partialZ omegaBar q, partialZ APhi q, partialZ AZ q] := by
  unfold fieldZTuple4; rfl

/-- Component evaluation lemmas for `fieldTuple4`. -/
@[simp] theorem fieldTuple4_zero (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    fieldTuple4 omega omegaBar APhi AZ q 0 = omega q := by rw [fieldTuple4_def]; rfl
@[simp] theorem fieldTuple4_one (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    fieldTuple4 omega omegaBar APhi AZ q 1 = omegaBar q := by rw [fieldTuple4_def]; rfl
@[simp] theorem fieldTuple4_two (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    fieldTuple4 omega omegaBar APhi AZ q 2 = APhi q := by rw [fieldTuple4_def]; rfl
@[simp] theorem fieldTuple4_three (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    fieldTuple4 omega omegaBar APhi AZ q 3 = AZ q := by rw [fieldTuple4_def]; rfl

/-- Component evaluation lemmas for `fieldPhiTuple4`. -/
@[simp] theorem fieldPhiTuple4_zero (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    fieldPhiTuple4 omega omegaBar APhi AZ q 0 = partialPhi omega q := by
  rw [fieldPhiTuple4_def]; rfl
@[simp] theorem fieldPhiTuple4_one (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    fieldPhiTuple4 omega omegaBar APhi AZ q 1 = partialPhi omegaBar q := by
  rw [fieldPhiTuple4_def]; rfl
@[simp] theorem fieldPhiTuple4_two (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    fieldPhiTuple4 omega omegaBar APhi AZ q 2 = partialPhi APhi q := by
  rw [fieldPhiTuple4_def]; rfl
@[simp] theorem fieldPhiTuple4_three (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    fieldPhiTuple4 omega omegaBar APhi AZ q 3 = partialPhi AZ q := by
  rw [fieldPhiTuple4_def]; rfl

/-- Component evaluation lemmas for `fieldZTuple4`. -/
@[simp] theorem fieldZTuple4_zero (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    fieldZTuple4 omega omegaBar APhi AZ q 0 = partialZ omega q := by
  rw [fieldZTuple4_def]; rfl
@[simp] theorem fieldZTuple4_one (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    fieldZTuple4 omega omegaBar APhi AZ q 1 = partialZ omegaBar q := by
  rw [fieldZTuple4_def]; rfl
@[simp] theorem fieldZTuple4_two (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    fieldZTuple4 omega omegaBar APhi AZ q 2 = partialZ APhi q := by
  rw [fieldZTuple4_def]; rfl
@[simp] theorem fieldZTuple4_three (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    fieldZTuple4 omega omegaBar APhi AZ q 3 = partialZ AZ q := by
  rw [fieldZTuple4_def]; rfl

/-- Partial derivative `∂L/∂ψ_i` of a 4-field Lagrangian `L(q, ψ, ψ_{,φ}, ψ_{,z})` with respect to
the `i`-th field value (`i ∈ {0, 1, 2, 3}` indexing `ω, ω*, A_φ, A_z`). -/
noncomputable def multiJetPartialU
    (L : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) (i : Fin 4) : ℂ :=
  deriv (fun w : ℂ ↦ L q (Function.update u i w) uPhi uZ) (u i)

/-- Partial derivative `∂L/∂ψ_{i,φ}` of a 4-field Lagrangian with respect to `ψ_{i,φ}`. -/
noncomputable def multiJetPartialPhi
    (L : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) (i : Fin 4) : ℂ :=
  deriv (fun w : ℂ ↦ L q u (Function.update uPhi i w) uZ) (uPhi i)

/-- Partial derivative `∂L/∂ψ_{i,z}` of a 4-field Lagrangian with respect to `ψ_{i,z}`. -/
noncomputable def multiJetPartialZ
    (L : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) (i : Fin 4) : ℂ :=
  deriv (fun w : ℂ ↦ L q u uPhi (Function.update uZ i w)) (uZ i)

/-- Definitional unfolding of `multiJetPartialU`. -/
theorem multiJetPartialU_def
    (L : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) (i : Fin 4) :
    multiJetPartialU L q u uPhi uZ i =
      deriv (fun w : ℂ ↦ L q (Function.update u i w) uPhi uZ) (u i) := by
  unfold multiJetPartialU; rfl

/-- Definitional unfolding of `multiJetPartialPhi`. -/
theorem multiJetPartialPhi_def
    (L : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) (i : Fin 4) :
    multiJetPartialPhi L q u uPhi uZ i =
      deriv (fun w : ℂ ↦ L q u (Function.update uPhi i w) uZ) (uPhi i) := by
  unfold multiJetPartialPhi; rfl

/-- Definitional unfolding of `multiJetPartialZ`. -/
theorem multiJetPartialZ_def
    (L : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) (i : Fin 4) :
    multiJetPartialZ L q u uPhi uZ i =
      deriv (fun w : ℂ ↦ L q u uPhi (Function.update uZ i w)) (uZ i) := by
  unfold multiJetPartialZ; rfl

/-- Vanishing of `multiJetPartialU` on the zero 4-field Lagrangian. -/
@[simp] theorem multiJetPartialU_zero (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) (i : Fin 4) :
    multiJetPartialU 0 q u uPhi uZ i = 0 := by rw [multiJetPartialU_def]; simp

/-- Vanishing of `multiJetPartialPhi` on the zero 4-field Lagrangian. -/
@[simp] theorem multiJetPartialPhi_zero (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) (i : Fin 4) :
    multiJetPartialPhi 0 q u uPhi uZ i = 0 := by rw [multiJetPartialPhi_def]; simp

/-- Vanishing of `multiJetPartialZ` on the zero 4-field Lagrangian. -/
@[simp] theorem multiJetPartialZ_zero (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) (i : Fin 4) :
    multiJetPartialZ 0 q u uPhi uZ i = 0 := by rw [multiJetPartialZ_def]; simp

/-- 2D Euler–Lagrange expression for field `i : Fin 4` (`0 ↦ ω, 1 ↦ ω*, 2 ↦ A_φ, 3 ↦ A_z`) in the
reduced cylindrical system (`A_r = 0`):
`∂L/∂ψ_i - ∂_φ(∂L/∂ψ_{i,φ}) - ∂_z(∂L/∂ψ_{i,z})`. -/
noncomputable def multiEulerLagrange2D
    (L : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ)
    (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (i : Fin 4) (p : ℝ × ℝ) : ℂ :=
  multiJetPartialU L p (fieldTuple4 omega omegaBar APhi AZ p)
      (fieldPhiTuple4 omega omegaBar APhi AZ p) (fieldZTuple4 omega omegaBar APhi AZ p) i -
    partialPhi (fun q ↦ multiJetPartialPhi L q (fieldTuple4 omega omegaBar APhi AZ q)
      (fieldPhiTuple4 omega omegaBar APhi AZ q) (fieldZTuple4 omega omegaBar APhi AZ q) i) p -
    partialZ (fun q ↦ multiJetPartialZ L q (fieldTuple4 omega omegaBar APhi AZ q)
      (fieldPhiTuple4 omega omegaBar APhi AZ q) (fieldZTuple4 omega omegaBar APhi AZ q) i) p

/-- Definitional unfolding of `multiEulerLagrange2D`. -/
theorem multiEulerLagrange2D_def
    (L : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ)
    (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (i : Fin 4) (p : ℝ × ℝ) :
    multiEulerLagrange2D L omega omegaBar APhi AZ i p =
      multiJetPartialU L p (fieldTuple4 omega omegaBar APhi AZ p)
          (fieldPhiTuple4 omega omegaBar APhi AZ p) (fieldZTuple4 omega omegaBar APhi AZ p) i -
        partialPhi (fun q ↦ multiJetPartialPhi L q (fieldTuple4 omega omegaBar APhi AZ q)
          (fieldPhiTuple4 omega omegaBar APhi AZ q)
          (fieldZTuple4 omega omegaBar APhi AZ q) i) p -
        partialZ (fun q ↦ multiJetPartialZ L q (fieldTuple4 omega omegaBar APhi AZ q)
          (fieldPhiTuple4 omega omegaBar APhi AZ q)
          (fieldZTuple4 omega omegaBar APhi AZ q) i) p := by
  unfold multiEulerLagrange2D; rfl

/-- Vanishing of `multiEulerLagrange2D` on the zero 4-field Lagrangian. -/
@[simp] theorem multiEulerLagrange2D_zero (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (i : Fin 4)
    (p : ℝ × ℝ) : multiEulerLagrange2D 0 omega omegaBar APhi AZ i p = 0 := by
  rw [multiEulerLagrange2D_def]; simp [partialPhi_def, partialZ_def]

/-- Full 12-equation 2D Strong Necessary Conditions for the 4 active fields
`(ω, ω*, A_φ, A_z)`. -/
def IsStrongNecessary4Field2D
    (L : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ)
    (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : Prop :=
  (∀ i : Fin 4, multiJetPartialU L q (fieldTuple4 omega omegaBar APhi AZ q)
    (fieldPhiTuple4 omega omegaBar APhi AZ q) (fieldZTuple4 omega omegaBar APhi AZ q) i = 0) ∧
  (∀ i : Fin 4, multiJetPartialPhi L q (fieldTuple4 omega omegaBar APhi AZ q)
    (fieldPhiTuple4 omega omegaBar APhi AZ q) (fieldZTuple4 omega omegaBar APhi AZ q) i = 0) ∧
  (∀ i : Fin 4, multiJetPartialZ L q (fieldTuple4 omega omegaBar APhi AZ q)
    (fieldPhiTuple4 omega omegaBar APhi AZ q) (fieldZTuple4 omega omegaBar APhi AZ q) i = 0)

/-- The 10 active Strong Necessary Conditions for the gauged Ginzburg–Landau system in cylindrical
coordinates (`A_r = 0`, no dependence on `A_{φ,φ}` or `A_{z,z}`):
`∂L/∂ω = ∂L/∂ω* = ∂L/∂A_φ = ∂L/∂A_z = 0` and
`∂L/∂ω_{,φ} = ∂L/∂ω_{,z} = ∂L/∂ω*_{,φ} = ∂L/∂ω*_{,z} = ∂L/∂A_{φ,z} = ∂L/∂A_{z,φ} = 0`. -/
def IsStrongNecessaryGL10
    (L : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ)
    (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : Prop :=
  let u := fieldTuple4 omega omegaBar APhi AZ q
  let uPhi := fieldPhiTuple4 omega omegaBar APhi AZ q
  let uZ := fieldZTuple4 omega omegaBar APhi AZ q
  multiJetPartialU L q u uPhi uZ 0 = 0 ∧ multiJetPartialU L q u uPhi uZ 1 = 0 ∧
  multiJetPartialU L q u uPhi uZ 2 = 0 ∧ multiJetPartialU L q u uPhi uZ 3 = 0 ∧
  multiJetPartialPhi L q u uPhi uZ 0 = 0 ∧ multiJetPartialZ L q u uPhi uZ 0 = 0 ∧
  multiJetPartialPhi L q u uPhi uZ 1 = 0 ∧ multiJetPartialZ L q u uPhi uZ 1 = 0 ∧
  multiJetPartialZ L q u uPhi uZ 2 = 0 ∧ multiJetPartialPhi L q u uPhi uZ 3 = 0

/-- Definitional unfolding of `IsStrongNecessary4Field2D`. -/
theorem isStrongNecessary4Field2D_def
    (L : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ)
    (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    IsStrongNecessary4Field2D L omega omegaBar APhi AZ q ↔
      (∀ i : Fin 4, multiJetPartialU L q (fieldTuple4 omega omegaBar APhi AZ q)
        (fieldPhiTuple4 omega omegaBar APhi AZ q) (fieldZTuple4 omega omegaBar APhi AZ q) i = 0) ∧
      (∀ i : Fin 4, multiJetPartialPhi L q (fieldTuple4 omega omegaBar APhi AZ q)
        (fieldPhiTuple4 omega omegaBar APhi AZ q) (fieldZTuple4 omega omegaBar APhi AZ q) i = 0) ∧
      (∀ i : Fin 4, multiJetPartialZ L q (fieldTuple4 omega omegaBar APhi AZ q)
        (fieldPhiTuple4 omega omegaBar APhi AZ q)
        (fieldZTuple4 omega omegaBar APhi AZ q) i = 0) := by
  unfold IsStrongNecessary4Field2D; rfl

/-- Definitional unfolding of `IsStrongNecessaryGL10`. -/
theorem isStrongNecessaryGL10_def
    (L : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ)
    (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    IsStrongNecessaryGL10 L omega omegaBar APhi AZ q ↔
      let u := fieldTuple4 omega omegaBar APhi AZ q
      let uPhi := fieldPhiTuple4 omega omegaBar APhi AZ q
      let uZ := fieldZTuple4 omega omegaBar APhi AZ q
      multiJetPartialU L q u uPhi uZ 0 = 0 ∧ multiJetPartialU L q u uPhi uZ 1 = 0 ∧
      multiJetPartialU L q u uPhi uZ 2 = 0 ∧ multiJetPartialU L q u uPhi uZ 3 = 0 ∧
      multiJetPartialPhi L q u uPhi uZ 0 = 0 ∧ multiJetPartialZ L q u uPhi uZ 0 = 0 ∧
      multiJetPartialPhi L q u uPhi uZ 1 = 0 ∧ multiJetPartialZ L q u uPhi uZ 1 = 0 ∧
      multiJetPartialZ L q u uPhi uZ 2 = 0 ∧ multiJetPartialPhi L q u uPhi uZ 3 = 0 := by
  unfold IsStrongNecessaryGL10; rfl

/-- When `L` is independent of `A_{φ,φ}` and `A_{z,z}`, the 10-equation Ginzburg–Landau strong
necessary conditions imply all 12 first-order jet vanishing conditions. -/
theorem isStrongNecessary4Field2D_of_gl10
    {L : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ}
    (hindepPhi2 : ∀ q u uPhi uZ w, L q u (Function.update uPhi 2 w) uZ = L q u uPhi uZ)
    (hindepZ3 : ∀ q u uPhi uZ w, L q u uPhi (Function.update uZ 3 w) = L q u uPhi uZ)
    {omega omegaBar APhi AZ : ℝ × ℝ → ℂ} {q : ℝ × ℝ}
    (h10 : IsStrongNecessaryGL10 L omega omegaBar APhi AZ q) :
    IsStrongNecessary4Field2D L omega omegaBar APhi AZ q := by
  rw [isStrongNecessaryGL10_def] at h10
  rcases h10 with ⟨hu0, hu1, hu2, hu3, hp0, hz0, hp1, hz1, hz2, hp3⟩
  have hp2 : multiJetPartialPhi L q (fieldTuple4 omega omegaBar APhi AZ q)
      (fieldPhiTuple4 omega omegaBar APhi AZ q) (fieldZTuple4 omega omegaBar APhi AZ q) 2 = 0 := by
    rw [multiJetPartialPhi_def]; simp [hindepPhi2]
  have hz3 : multiJetPartialZ L q (fieldTuple4 omega omegaBar APhi AZ q)
      (fieldPhiTuple4 omega omegaBar APhi AZ q) (fieldZTuple4 omega omegaBar APhi AZ q) 3 = 0 := by
    rw [multiJetPartialZ_def]; simp [hindepZ3]
  rw [isStrongNecessary4Field2D_def]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> assumption

/-- If the 4-field 2D Strong Necessary Conditions hold on an open neighborhood `U` of `p`, then
all four second-order 2D Euler–Lagrange equations hold at `p`. -/
theorem multiEulerLagrange2D_eq_zero_of_isStrongNecessary4Field2D
    {L : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ}
    {omega omegaBar APhi AZ : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hU : IsOpen U) (hp : p ∈ U)
    (hcsnc : ∀ q ∈ U, IsStrongNecessary4Field2D L omega omegaBar APhi AZ q) :
    ∀ i : Fin 4, multiEulerLagrange2D L omega omegaBar APhi AZ i p = 0 := by
  intro i
  have hnhds : ∀ᶠ q in 𝓝 p, IsStrongNecessary4Field2D L omega omegaBar APhi AZ q :=
    Filter.Eventually.mono (hU.mem_nhds hp) hcsnc
  have hphi_slice :
      (fun x ↦ multiJetPartialPhi L (x, p.2) (fieldTuple4 omega omegaBar APhi AZ (x, p.2))
        (fieldPhiTuple4 omega omegaBar APhi AZ (x, p.2))
        (fieldZTuple4 omega omegaBar APhi AZ (x, p.2)) i) =ᶠ[𝓝 p.1] fun _ ↦ (0 : ℂ) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hnhds]
      with x hx
    exact ((isStrongNecessary4Field2D_def L omega omegaBar APhi AZ (x, p.2)).mp hx).2.1 i
  have hz_slice :
      (fun y ↦ multiJetPartialZ L (p.1, y) (fieldTuple4 omega omegaBar APhi AZ (p.1, y))
        (fieldPhiTuple4 omega omegaBar APhi AZ (p.1, y))
        (fieldZTuple4 omega omegaBar APhi AZ (p.1, y)) i) =ᶠ[𝓝 p.2] fun _ ↦ (0 : ℂ) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hnhds]
      with y hy
    exact ((isStrongNecessary4Field2D_def L omega omegaBar APhi AZ (p.1, y)).mp hy).2.2 i
  rw [multiEulerLagrange2D_def,
    ((isStrongNecessary4Field2D_def L omega omegaBar APhi AZ p).mp (hcsnc p hp)).1 i,
    partialPhi_def, hphi_slice.deriv_eq, partialZ_def, hz_slice.deriv_eq]
  simp

/-- If the 10-equation Ginzburg–Landau Strong Necessary Conditions hold on an open neighborhood `U`
of `p` for a Lagrangian independent of `A_{φ,φ}` and `A_{z,z}`, then all four second-order 2D
Euler–Lagrange equations for `(ω, ω*, A_φ, A_z)` hold at `p`. -/
theorem multiEulerLagrange2D_eq_zero_of_isStrongNecessaryGL10
    {L : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ}
    (hindepPhi2 : ∀ q u uPhi uZ w, L q u (Function.update uPhi 2 w) uZ = L q u uPhi uZ)
    (hindepZ3 : ∀ q u uPhi uZ w, L q u uPhi (Function.update uZ 3 w) = L q u uPhi uZ)
    {omega omegaBar APhi AZ : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hU : IsOpen U) (hp : p ∈ U)
    (hcsnc : ∀ q ∈ U, IsStrongNecessaryGL10 L omega omegaBar APhi AZ q) :
    ∀ i : Fin 4, multiEulerLagrange2D L omega omegaBar APhi AZ i p = 0 :=
  multiEulerLagrange2D_eq_zero_of_isStrongNecessary4Field2D hU hp
    (fun q hq ↦ isStrongNecessary4Field2D_of_gl10 hindepPhi2 hindepZ3 (hcsnc q hq))

/-- Explicit non-trivial witness that the 2D divergent invariant
`d/dx(u²) + d/dt(u³) = 2u u_x + 3u² u_t` annihilates the 2D Euler–Lagrange operator along
`u(φ, z) = φ * z`. -/
theorem eulerLagrange2D_divergentInvariant2D_poly_witness (p : ℝ × ℝ) :
    eulerLagrange2D
      (fun z ↦ divergentInvariant2D (fun q : ℝ ↦ q ^ 2) (fun q : ℝ ↦ q ^ 3) z.1 z.2.1 z.2.2)
      (fun q : ℝ × ℝ ↦ q.1 * q.2) p = 0 :=
  eulerLagrange2D_divergentInvariant2D (contDiff_id.pow 2) (contDiff_id.pow 3)
    (contDiff_fst.mul contDiff_snd).contDiffAt

/-- Non-vacuous witness for `IsStrongNecessaryGL10` and `multiEulerLagrange2D`:
a nonzero constant order parameter `ω ≡ 1`, `ω* ≡ 1` with purely magnetic gauge
`A_φ = A_z = 0` solves the 10-equation CSNC system and all four 2D Euler–Lagrange equations for
`L(ψ, ψ_{,φ}, ψ_{,z}) = ω_{,φ} ω*_{,φ} + (A_{φ,z} - A_{z,φ})²`. -/
theorem multiEulerLagrange2D_quadratic_vacuum_witness (p : ℝ × ℝ) :
    let L : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ :=
      fun _ _ uPhi uZ ↦ uPhi 0 * uPhi 1 + (uZ 2 - uPhi 3) ^ 2
    IsStrongNecessaryGL10 L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) p ∧
      ∀ i : Fin 4, multiEulerLagrange2D L
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) i p = 0 := by
  intro L
  have hp0 : ∀ q, partialPhi (fun _ : ℝ × ℝ ↦ (1 : ℂ)) q = 0 := fun q ↦ by
    rw [partialPhi_def]; simp
  have hz0 : ∀ q, partialZ (fun _ : ℝ × ℝ ↦ (1 : ℂ)) q = 0 := fun q ↦ by
    rw [partialZ_def]; simp
  have hpA : ∀ q, partialPhi (fun _ : ℝ × ℝ ↦ (0 : ℂ)) q = 0 := fun q ↦ by
    rw [partialPhi_def]; simp
  have hzA : ∀ q, partialZ (fun _ : ℝ × ℝ ↦ (0 : ℂ)) q = 0 := fun q ↦ by
    rw [partialZ_def]; simp
  have hcsnc : ∀ q : ℝ × ℝ,
      IsStrongNecessaryGL10 L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) q := by
    intro q
    rw [isStrongNecessaryGL10_def]
    dsimp only
    have huPhi : fieldPhiTuple4 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) q = 0 := by
      rw [fieldPhiTuple4_def]; ext i; fin_cases i <;> simp [hp0, hpA]
    have huZ : fieldZTuple4 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) q = 0 := by
      rw [fieldZTuple4_def]; ext i; fin_cases i <;> simp [hz0, hzA]
    simp only [multiJetPartialU_def, multiJetPartialPhi_def, multiJetPartialZ_def,
      huPhi, huZ, L]
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_, ?_⟩
    · have hfn : (fun w : ℂ ↦ (0 : Fin 4 → ℂ) 0 * (0 : Fin 4 → ℂ) 1 +
          (Function.update (0 : Fin 4 → ℂ) 2 w 2 - (0 : Fin 4 → ℂ) 3) ^ 2) = fun w ↦ w ^ 2 := by
        ext w; simp
      rw [hfn, Pi.zero_apply, (hasDerivAt_pow 2 (0 : ℂ)).deriv]; simp
    · have hfn : (fun w : ℂ ↦ Function.update (0 : Fin 4 → ℂ) 3 w 0 *
          Function.update (0 : Fin 4 → ℂ) 3 w 1 +
          ((0 : Fin 4 → ℂ) 2 - Function.update (0 : Fin 4 → ℂ) 3 w 3) ^ 2) =
          fun w ↦ (-w) ^ 2 := by
        ext w; simp
      have hsq : (fun w : ℂ ↦ (-w) ^ 2) = fun w ↦ w ^ 2 := funext fun w ↦ neg_sq w
      rw [hfn, hsq, Pi.zero_apply, (hasDerivAt_pow 2 (0 : ℂ)).deriv]; simp
  refine ⟨hcsnc p, multiEulerLagrange2D_eq_zero_of_isStrongNecessaryGL10
    (fun q u uPhi uZ w ↦ by dsimp [L]; simp) (fun q u uPhi uZ w ↦ by dsimp [L]; simp)
    isOpen_univ (Set.mem_univ p) (fun q _ ↦ hcsnc q)⟩

end MultiFieldCSNC2D

end Papers.arxiv_2308_09172

end
