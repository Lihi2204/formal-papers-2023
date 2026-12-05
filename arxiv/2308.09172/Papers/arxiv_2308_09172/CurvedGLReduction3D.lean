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

public import Papers.arxiv_2308_09172.VariationalCSNC

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Curved Cable Parametrization and 5-Field 3D-to-2D Reduction (`A_r = 0`)

Formalization of Sections 4 and 5 of Stępień & Pomorski (`arXiv:2308.09172v1`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `wireSurface`, `wireSurface_transverse_normSq`, and `radialSlice_constraint_deriv`:
   curved superconducting cable surface parametrization in cylindrical coordinates
   (`figure_wire.png`) and the constraint `(dφ/dr) ∂_φ r + (dz/dr) ∂_z r = 1`.
2. `partial3R`, `partial3Phi`, `partial3Z`, 5-field jet tuples (`fieldTuple5`, `fieldRTuple5`,
   `fieldPhiTuple5`, `fieldZTuple5`), `multiEulerLagrange3D`, and `IsStrongNecessary3D`:
   3D Euler–Lagrange and 20-equation Strong Necessary Conditions for `(ω, ω*, A_r, A_φ, A_z)`.
3. `multiEulerLagrange3D_eq_zero_of_isStrongNecessary3D`, `multiEulerLagrange3D_reduce_2D`, and
   `isStrongNecessary3D_iff_gl10`: exact reduction from 5 fields in 3D to the 4-field 2D
   Ginzburg–Landau system when `A_r = 0`.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2308_09172

/-! ### 1. Curved Superconducting Cable Surface Parameterization -/

section CableSurface

/-- Surface parametrization `(φ, z) ↦ (r(φ, z) cos φ, r(φ, z) sin φ, z)` (`figure_wire.png`). -/
noncomputable def wireSurface (rProfile : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cylindricalCoordMap (rProfile q) q.1 q.2
theorem wireSurface_def (rProfile : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    wireSurface rProfile q = cylindricalCoordMap (rProfile q) q.1 q.2 := by
  unfold wireSurface; rfl
@[simp] theorem wireSurface_apply (rProfile : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    wireSurface rProfile q = cylindricalCoordMap (rProfile q) q.1 q.2 :=
  wireSurface_def rProfile q

/-- Transverse squared radius `(x(φ, z))² + (y(φ, z))² = r(φ, z)²` on `wireSurface`. -/
theorem wireSurface_transverse_normSq (rProfile : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    (wireSurface rProfile q).1 ^ 2 + (wireSurface rProfile q).2.1 ^ 2 = (rProfile q) ^ 2 := by
  rw [wireSurface_def]; exact cylindricalCoordMap_transverse_normSq (rProfile q) q.1 q.2

/-- Radial-slice constraint derivative: differentiating `r(φ(s), z(s)) = s` near `r` yields
`(dφ/dr) ∂_φ r + (dz/dr) ∂_z r = 1`. -/
theorem radialSlice_constraint_deriv (rProfile : ℝ × ℝ → ℝ) (phiCurve zCurve : ℝ → ℝ) (r : ℝ)
    (hphi : DifferentiableAt ℝ phiCurve r) (hz : DifferentiableAt ℝ zCurve r)
    (hrProfile : DifferentiableAt ℝ rProfile (phiCurve r, zCurve r))
    (hconst : (fun s ↦ rProfile (phiCurve s, zCurve s)) =ᶠ[𝓝 r] fun s ↦ s) :
    deriv phiCurve r * partialRealPhi rProfile (phiCurve r, zCurve r) +
      deriv zCurve r * partialRealZ rProfile (phiCurve r, zCurve r) = 1 := by
  have hr_fd := hrProfile.hasFDerivAt.hasFDerivAt_of_partial
  have hcomp : HasDerivAt (fun s ↦ rProfile (phiCurve s, zCurve s))
      (deriv phiCurve r * partialRealPhi rProfile (phiCurve r, zCurve r) +
        deriv zCurve r * partialRealZ rProfile (phiCurve r, zCurve r)) r := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm, partialRealPhi_def, partialRealZ_def,
      partialFst_def, partialSnd_def] using
      hr_fd.comp_hasDerivAt r (hphi.hasDerivAt.prodMk hz.hasDerivAt)
  rw [← hcomp.deriv, hconst.deriv_eq]; simp

end CableSurface

/-! ### 2. 5-Field 3D Euler–Lagrange and 20-Equation CSNC Reduction (`A_r = 0`) -/

section Reduction3Dto2D

/-- First-coordinate (`r`) partial derivative of `f : ℝ × ℝ × ℝ → ℂ`. -/
noncomputable def partial3R (f : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) : ℂ :=
  deriv (fun s ↦ f (s, q.2.1, q.2.2)) q.1
theorem partial3R_def (f : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    partial3R f q = deriv (fun s ↦ f (s, q.2.1, q.2.2)) q.1 := by unfold partial3R; rfl
@[simp] theorem partial3R_apply (f : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    partial3R f q = deriv (fun s ↦ f (s, q.2.1, q.2.2)) q.1 := partial3R_def f q

/-- Second-coordinate (`φ`) partial derivative of `f : ℝ × ℝ × ℝ → ℂ`. -/
noncomputable def partial3Phi (f : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) : ℂ :=
  deriv (fun s ↦ f (q.1, s, q.2.2)) q.2.1
theorem partial3Phi_def (f : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    partial3Phi f q = deriv (fun s ↦ f (q.1, s, q.2.2)) q.2.1 := by unfold partial3Phi; rfl
@[simp] theorem partial3Phi_apply (f : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    partial3Phi f q = deriv (fun s ↦ f (q.1, s, q.2.2)) q.2.1 := partial3Phi_def f q

/-- Third-coordinate (`z`) partial derivative of `f : ℝ × ℝ × ℝ → ℂ`. -/
noncomputable def partial3Z (f : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) : ℂ :=
  deriv (fun s ↦ f (q.1, q.2.1, s)) q.2.2
theorem partial3Z_def (f : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    partial3Z f q = deriv (fun s ↦ f (q.1, q.2.1, s)) q.2.2 := by unfold partial3Z; rfl
@[simp] theorem partial3Z_apply (f : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    partial3Z f q = deriv (fun s ↦ f (q.1, q.2.1, s)) q.2.2 := partial3Z_def f q

/-- Pack the 5 fields `(ω, ω*, A_r, A_φ, A_z)` at `q : ℝ × ℝ × ℝ`. -/
def fieldTuple5 (o ob ar ap az : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) : Fin 5 → ℂ :=
  ![o q, ob q, ar q, ap q, az q]
theorem fieldTuple5_def (o ob ar ap az : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    fieldTuple5 o ob ar ap az q = ![o q, ob q, ar q, ap q, az q] := by unfold fieldTuple5; rfl
@[simp] theorem fieldTuple5_apply (o ob ar ap az : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    fieldTuple5 o ob ar ap az q = ![o q, ob q, ar q, ap q, az q] := fieldTuple5_def o ob ar ap az q

/-- Pack the `r`-partial derivatives of `(ω, ω*, A_r, A_φ, A_z)` at `q`. -/
noncomputable def fieldRTuple5 (o ob ar ap az : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) : Fin 5 → ℂ :=
  ![partial3R o q, partial3R ob q, partial3R ar q, partial3R ap q, partial3R az q]
theorem fieldRTuple5_def (o ob ar ap az : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    fieldRTuple5 o ob ar ap az q =
      ![partial3R o q, partial3R ob q, partial3R ar q, partial3R ap q, partial3R az q] := by
  unfold fieldRTuple5; rfl
@[simp] theorem fieldRTuple5_apply (o ob ar ap az : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    fieldRTuple5 o ob ar ap az q =
      ![partial3R o q, partial3R ob q, partial3R ar q, partial3R ap q, partial3R az q] :=
  fieldRTuple5_def o ob ar ap az q

/-- Pack the `φ`-partial derivatives of `(ω, ω*, A_r, A_φ, A_z)` at `q`. -/
noncomputable def fieldPhiTuple5 (o ob ar ap az : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) : Fin 5 → ℂ :=
  ![partial3Phi o q, partial3Phi ob q, partial3Phi ar q, partial3Phi ap q, partial3Phi az q]
theorem fieldPhiTuple5_def (o ob ar ap az : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    fieldPhiTuple5 o ob ar ap az q = ![partial3Phi o q, partial3Phi ob q, partial3Phi ar q,
      partial3Phi ap q, partial3Phi az q] := by unfold fieldPhiTuple5; rfl
@[simp] theorem fieldPhiTuple5_apply (o ob ar ap az : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    fieldPhiTuple5 o ob ar ap az q = ![partial3Phi o q, partial3Phi ob q, partial3Phi ar q,
      partial3Phi ap q, partial3Phi az q] := fieldPhiTuple5_def o ob ar ap az q

/-- Pack the `z`-partial derivatives of `(ω, ω*, A_r, A_φ, A_z)` at `q`. -/
noncomputable def fieldZTuple5 (o ob ar ap az : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) : Fin 5 → ℂ :=
  ![partial3Z o q, partial3Z ob q, partial3Z ar q, partial3Z ap q, partial3Z az q]
theorem fieldZTuple5_def (o ob ar ap az : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    fieldZTuple5 o ob ar ap az q =
      ![partial3Z o q, partial3Z ob q, partial3Z ar q, partial3Z ap q, partial3Z az q] := by
  unfold fieldZTuple5; rfl
@[simp] theorem fieldZTuple5_apply (o ob ar ap az : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    fieldZTuple5 o ob ar ap az q =
      ![partial3Z o q, partial3Z ob q, partial3Z ar q, partial3Z ap q, partial3Z az q] :=
  fieldZTuple5_def o ob ar ap az q

/-- Partial derivative `∂L/∂ψ_i` of a 5-field 3D Lagrangian. -/
noncomputable def multiJetPartial3U
    (L : (ℝ × ℝ × ℝ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → ℂ)
    (q : ℝ × ℝ × ℝ) (u uR uPhi uZ : Fin 5 → ℂ) (i : Fin 5) : ℂ :=
  deriv (fun w : ℂ ↦ L q (Function.update u i w) uR uPhi uZ) (u i)
theorem multiJetPartial3U_def
    (L : (ℝ × ℝ × ℝ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → ℂ)
    (q : ℝ × ℝ × ℝ) (u uR uPhi uZ : Fin 5 → ℂ) (i : Fin 5) :
    multiJetPartial3U L q u uR uPhi uZ i =
      deriv (fun w : ℂ ↦ L q (Function.update u i w) uR uPhi uZ) (u i) := by
  unfold multiJetPartial3U; rfl
@[simp] theorem multiJetPartial3U_zero (q : ℝ × ℝ × ℝ) (u uR uPhi uZ : Fin 5 → ℂ) (i : Fin 5) :
    multiJetPartial3U 0 q u uR uPhi uZ i = 0 := by rw [multiJetPartial3U_def]; simp

/-- Partial derivative `∂L/∂ψ_{i,r}` of a 5-field 3D Lagrangian. -/
noncomputable def multiJetPartial3R
    (L : (ℝ × ℝ × ℝ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → ℂ)
    (q : ℝ × ℝ × ℝ) (u uR uPhi uZ : Fin 5 → ℂ) (i : Fin 5) : ℂ :=
  deriv (fun w : ℂ ↦ L q u (Function.update uR i w) uPhi uZ) (uR i)
theorem multiJetPartial3R_def
    (L : (ℝ × ℝ × ℝ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → ℂ)
    (q : ℝ × ℝ × ℝ) (u uR uPhi uZ : Fin 5 → ℂ) (i : Fin 5) :
    multiJetPartial3R L q u uR uPhi uZ i =
      deriv (fun w : ℂ ↦ L q u (Function.update uR i w) uPhi uZ) (uR i) := by
  unfold multiJetPartial3R; rfl
@[simp] theorem multiJetPartial3R_zero (q : ℝ × ℝ × ℝ) (u uR uPhi uZ : Fin 5 → ℂ) (i : Fin 5) :
    multiJetPartial3R 0 q u uR uPhi uZ i = 0 := by rw [multiJetPartial3R_def]; simp

/-- Partial derivative `∂L/∂ψ_{i,φ}` of a 5-field 3D Lagrangian. -/
noncomputable def multiJetPartial3Phi
    (L : (ℝ × ℝ × ℝ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → ℂ)
    (q : ℝ × ℝ × ℝ) (u uR uPhi uZ : Fin 5 → ℂ) (i : Fin 5) : ℂ :=
  deriv (fun w : ℂ ↦ L q u uR (Function.update uPhi i w) uZ) (uPhi i)
theorem multiJetPartial3Phi_def
    (L : (ℝ × ℝ × ℝ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → ℂ)
    (q : ℝ × ℝ × ℝ) (u uR uPhi uZ : Fin 5 → ℂ) (i : Fin 5) :
    multiJetPartial3Phi L q u uR uPhi uZ i =
      deriv (fun w : ℂ ↦ L q u uR (Function.update uPhi i w) uZ) (uPhi i) := by
  unfold multiJetPartial3Phi; rfl
@[simp] theorem multiJetPartial3Phi_zero (q : ℝ × ℝ × ℝ) (u uR uPhi uZ : Fin 5 → ℂ) (i : Fin 5) :
    multiJetPartial3Phi 0 q u uR uPhi uZ i = 0 := by rw [multiJetPartial3Phi_def]; simp

/-- Partial derivative `∂L/∂ψ_{i,z}` of a 5-field 3D Lagrangian. -/
noncomputable def multiJetPartial3Z
    (L : (ℝ × ℝ × ℝ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → ℂ)
    (q : ℝ × ℝ × ℝ) (u uR uPhi uZ : Fin 5 → ℂ) (i : Fin 5) : ℂ :=
  deriv (fun w : ℂ ↦ L q u uR uPhi (Function.update uZ i w)) (uZ i)
theorem multiJetPartial3Z_def
    (L : (ℝ × ℝ × ℝ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → ℂ)
    (q : ℝ × ℝ × ℝ) (u uR uPhi uZ : Fin 5 → ℂ) (i : Fin 5) :
    multiJetPartial3Z L q u uR uPhi uZ i =
      deriv (fun w : ℂ ↦ L q u uR uPhi (Function.update uZ i w)) (uZ i) := by
  unfold multiJetPartial3Z; rfl
@[simp] theorem multiJetPartial3Z_zero (q : ℝ × ℝ × ℝ) (u uR uPhi uZ : Fin 5 → ℂ) (i : Fin 5) :
    multiJetPartial3Z 0 q u uR uPhi uZ i = 0 := by rw [multiJetPartial3Z_def]; simp

/-- 3D Euler–Lagrange operator for field `i : Fin 5`
(`0 ↦ ω, 1 ↦ ω*, 2 ↦ A_r, 3 ↦ A_φ, 4 ↦ A_z`). -/
noncomputable def multiEulerLagrange3D
    (L : (ℝ × ℝ × ℝ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → ℂ)
    (o ob ar ap az : ℝ × ℝ × ℝ → ℂ) (i : Fin 5) (p : ℝ × ℝ × ℝ) : ℂ :=
  multiJetPartial3U L p (fieldTuple5 o ob ar ap az p) (fieldRTuple5 o ob ar ap az p)
      (fieldPhiTuple5 o ob ar ap az p) (fieldZTuple5 o ob ar ap az p) i -
    partial3R (fun q ↦ multiJetPartial3R L q (fieldTuple5 o ob ar ap az q)
      (fieldRTuple5 o ob ar ap az q) (fieldPhiTuple5 o ob ar ap az q)
      (fieldZTuple5 o ob ar ap az q) i) p -
    partial3Phi (fun q ↦ multiJetPartial3Phi L q (fieldTuple5 o ob ar ap az q)
      (fieldRTuple5 o ob ar ap az q) (fieldPhiTuple5 o ob ar ap az q)
      (fieldZTuple5 o ob ar ap az q) i) p -
    partial3Z (fun q ↦ multiJetPartial3Z L q (fieldTuple5 o ob ar ap az q)
      (fieldRTuple5 o ob ar ap az q) (fieldPhiTuple5 o ob ar ap az q)
      (fieldZTuple5 o ob ar ap az q) i) p

theorem multiEulerLagrange3D_def
    (L : (ℝ × ℝ × ℝ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → ℂ)
    (o ob ar ap az : ℝ × ℝ × ℝ → ℂ) (i : Fin 5) (p : ℝ × ℝ × ℝ) :
    multiEulerLagrange3D L o ob ar ap az i p =
      multiJetPartial3U L p (fieldTuple5 o ob ar ap az p) (fieldRTuple5 o ob ar ap az p)
          (fieldPhiTuple5 o ob ar ap az p) (fieldZTuple5 o ob ar ap az p) i -
        partial3R (fun q ↦ multiJetPartial3R L q (fieldTuple5 o ob ar ap az q)
          (fieldRTuple5 o ob ar ap az q) (fieldPhiTuple5 o ob ar ap az q)
          (fieldZTuple5 o ob ar ap az q) i) p -
        partial3Phi (fun q ↦ multiJetPartial3Phi L q (fieldTuple5 o ob ar ap az q)
          (fieldRTuple5 o ob ar ap az q) (fieldPhiTuple5 o ob ar ap az q)
          (fieldZTuple5 o ob ar ap az q) i) p -
        partial3Z (fun q ↦ multiJetPartial3Z L q (fieldTuple5 o ob ar ap az q)
          (fieldRTuple5 o ob ar ap az q) (fieldPhiTuple5 o ob ar ap az q)
          (fieldZTuple5 o ob ar ap az q) i) p := by
  unfold multiEulerLagrange3D; rfl

@[simp] theorem multiEulerLagrange3D_zero (o ob ar ap az : ℝ × ℝ × ℝ → ℂ) (i : Fin 5)
    (p : ℝ × ℝ × ℝ) : multiEulerLagrange3D 0 o ob ar ap az i p = 0 := by
  rw [multiEulerLagrange3D_def]; simp

/-- Full 20-equation 3D Strong Necessary Conditions (`IsStrongNecessary3D`). -/
def IsStrongNecessary3D
    (L : (ℝ × ℝ × ℝ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → ℂ)
    (o ob ar ap az : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) : Prop :=
  let u := fieldTuple5 o ob ar ap az q; let uR := fieldRTuple5 o ob ar ap az q
  let uPhi := fieldPhiTuple5 o ob ar ap az q; let uZ := fieldZTuple5 o ob ar ap az q
  (∀ i : Fin 5, multiJetPartial3U L q u uR uPhi uZ i = 0) ∧
  (∀ i : Fin 5, multiJetPartial3R L q u uR uPhi uZ i = 0) ∧
  (∀ i : Fin 5, multiJetPartial3Phi L q u uR uPhi uZ i = 0) ∧
  (∀ i : Fin 5, multiJetPartial3Z L q u uR uPhi uZ i = 0)

theorem isStrongNecessary3D_def
    (L : (ℝ × ℝ × ℝ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → ℂ)
    (o ob ar ap az : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    IsStrongNecessary3D L o ob ar ap az q ↔
      let u := fieldTuple5 o ob ar ap az q; let uR := fieldRTuple5 o ob ar ap az q
      let uPhi := fieldPhiTuple5 o ob ar ap az q; let uZ := fieldZTuple5 o ob ar ap az q
      (∀ i : Fin 5, multiJetPartial3U L q u uR uPhi uZ i = 0) ∧
      (∀ i : Fin 5, multiJetPartial3R L q u uR uPhi uZ i = 0) ∧
      (∀ i : Fin 5, multiJetPartial3Phi L q u uR uPhi uZ i = 0) ∧
      (∀ i : Fin 5, multiJetPartial3Z L q u uR uPhi uZ i = 0) := by
  unfold IsStrongNecessary3D; rfl

@[simp] theorem isStrongNecessary3D_iff
    (L : (ℝ × ℝ × ℝ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → ℂ)
    (o ob ar ap az : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    IsStrongNecessary3D L o ob ar ap az q ↔
      let u := fieldTuple5 o ob ar ap az q; let uR := fieldRTuple5 o ob ar ap az q
      let uPhi := fieldPhiTuple5 o ob ar ap az q; let uZ := fieldZTuple5 o ob ar ap az q
      (∀ i : Fin 5, multiJetPartial3U L q u uR uPhi uZ i = 0) ∧
      (∀ i : Fin 5, multiJetPartial3R L q u uR uPhi uZ i = 0) ∧
      (∀ i : Fin 5, multiJetPartial3Phi L q u uR uPhi uZ i = 0) ∧
      (∀ i : Fin 5, multiJetPartial3Z L q u uR uPhi uZ i = 0) :=
  isStrongNecessary3D_def L o ob ar ap az q

/-- 3D Strong Necessary Conditions on an open neighborhood `U` of `p` imply all five 3D
Euler–Lagrange equations at `p`. -/
theorem multiEulerLagrange3D_eq_zero_of_isStrongNecessary3D
    {L : (ℝ × ℝ × ℝ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → ℂ}
    {o ob ar ap az : ℝ × ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ × ℝ)} {p : ℝ × ℝ × ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hcsnc : ∀ q ∈ U, IsStrongNecessary3D L o ob ar ap az q) :
    ∀ i : Fin 5, multiEulerLagrange3D L o ob ar ap az i p = 0 := by
  intro i
  have hnhds := Filter.Eventually.mono (hU.mem_nhds hp) hcsnc
  have hr : (fun x ↦ multiJetPartial3R L (x, p.2.1, p.2.2) (fieldTuple5 o ob ar ap az
      (x, p.2.1, p.2.2)) (fieldRTuple5 o ob ar ap az (x, p.2.1, p.2.2)) (fieldPhiTuple5 o ob ar ap
      az (x, p.2.1, p.2.2)) (fieldZTuple5 o ob ar ap az (x, p.2.1, p.2.2)) i) =ᶠ[𝓝 p.1]
      fun _ ↦ 0 := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hnhds]
      with x hx; exact ((isStrongNecessary3D_def _ _ _ _ _ _ _).mp hx).2.1 i
  have hphi : (fun y ↦ multiJetPartial3Phi L (p.1, y, p.2.2) (fieldTuple5 o ob ar ap az
      (p.1, y, p.2.2)) (fieldRTuple5 o ob ar ap az (p.1, y, p.2.2)) (fieldPhiTuple5 o ob ar ap
      az (p.1, y, p.2.2)) (fieldZTuple5 o ob ar ap az (p.1, y, p.2.2)) i) =ᶠ[𝓝 p.2.1]
      fun _ ↦ 0 := by
    filter_upwards [(continuous_const.prodMk
      (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds hnhds]
      with y hy; exact ((isStrongNecessary3D_def _ _ _ _ _ _ _).mp hy).2.2.1 i
  have hz : (fun z ↦ multiJetPartial3Z L (p.1, p.2.1, z) (fieldTuple5 o ob ar ap az
      (p.1, p.2.1, z)) (fieldRTuple5 o ob ar ap az (p.1, p.2.1, z)) (fieldPhiTuple5 o ob ar ap
      az (p.1, p.2.1, z)) (fieldZTuple5 o ob ar ap az (p.1, p.2.1, z)) i) =ᶠ[𝓝 p.2.2]
      fun _ ↦ 0 := by
    filter_upwards [(continuous_const.prodMk
      (continuous_const.prodMk continuous_id)).continuousAt.preimage_mem_nhds hnhds]
      with z hz; exact ((isStrongNecessary3D_def _ _ _ _ _ _ _).mp hz).2.2.2 i
  rw [multiEulerLagrange3D_def, ((isStrongNecessary3D_def _ _ _ _ _ _ _).mp (hcsnc p hp)).1 i,
    partial3R_def, hr.deriv_eq, partial3Phi_def, hphi.deriv_eq, partial3Z_def, hz.deriv_eq]; simp

/-- Project a 5-field vector `(ω, ω*, A_r, A_φ, A_z)` onto `(ω, ω*, A_φ, A_z)`. -/
def proj4 (v : Fin 5 → ℂ) : Fin 4 → ℂ := ![v 0, v 1, v 3, v 4]
theorem proj4_def (v : Fin 5 → ℂ) : proj4 v = ![v 0, v 1, v 3, v 4] := by unfold proj4; rfl
@[simp] theorem proj4_apply (v : Fin 5 → ℂ) : proj4 v = ![v 0, v 1, v 3, v 4] := proj4_def v

private lemma proj4_update_0 (v : Fin 5 → ℂ) (w : ℂ) :
    proj4 (Function.update v 0 w) = Function.update (proj4 v) 0 w := by ext j; fin_cases j <;> simp
private lemma proj4_update_1 (v : Fin 5 → ℂ) (w : ℂ) :
    proj4 (Function.update v 1 w) = Function.update (proj4 v) 1 w := by ext j; fin_cases j <;> simp
private lemma proj4_update_2 (v : Fin 5 → ℂ) (w : ℂ) :
    proj4 (Function.update v 2 w) = proj4 v := by ext j; fin_cases j <;> simp
private lemma proj4_update_3 (v : Fin 5 → ℂ) (w : ℂ) :
    proj4 (Function.update v 3 w) = Function.update (proj4 v) 2 w := by ext j; fin_cases j <;> simp
private lemma proj4_update_4 (v : Fin 5 → ℂ) (w : ℂ) :
    proj4 (Function.update v 4 w) = Function.update (proj4 v) 3 w := by ext j; fin_cases j <;> simp

private abbrev lift2 (f : ℝ × ℝ → ℂ) : ℝ × ℝ × ℝ → ℂ := fun q ↦ f (q.2.1, q.2.2)

private lemma proj4_field5 (o ob ap az : ℝ × ℝ → ℂ) (r phi z : ℝ) :
    proj4 (fieldTuple5 (lift2 o) (lift2 ob) (fun _ ↦ 0) (lift2 ap) (lift2 az) (r, phi, z)) =
      fieldTuple4 o ob ap az (phi, z) ∧
    proj4 (fieldPhiTuple5 (lift2 o) (lift2 ob) (fun _ ↦ 0) (lift2 ap) (lift2 az) (r, phi, z)) =
      fieldPhiTuple4 o ob ap az (phi, z) ∧
    proj4 (fieldZTuple5 (lift2 o) (lift2 ob) (fun _ ↦ 0) (lift2 ap) (lift2 az) (r, phi, z)) =
      fieldZTuple4 o ob ap az (phi, z) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;> fin_cases j <;> simp [partialPhi_def, partialZ_def]

private lemma proj4_zero (v : Fin 5 → ℂ) : proj4 v 0 = v 0 := by rw [proj4_def]; rfl
private lemma proj4_one (v : Fin 5 → ℂ) : proj4 v 1 = v 1 := by rw [proj4_def]; rfl
private lemma proj4_two (v : Fin 5 → ℂ) : proj4 v 2 = v 3 := by rw [proj4_def]; rfl
private lemma proj4_three (v : Fin 5 → ℂ) : proj4 v 3 = v 4 := by rw [proj4_def]; rfl

private lemma fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> simp

private lemma multiJetPartial3_lift (L2 : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ)
    (o ob ap az : ℝ × ℝ → ℂ) (r phi z : ℝ) (i : Fin 5) :
    let L3 : (ℝ × ℝ × ℝ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → ℂ :=
      fun q3 u _ uPhi uZ ↦ L2 (q3.2.1, q3.2.2) (proj4 u) (proj4 uPhi) (proj4 uZ)
    let u5 := fieldTuple5 (lift2 o) (lift2 ob) (fun _ ↦ 0) (lift2 ap) (lift2 az) (r, phi, z)
    let r5 := fieldRTuple5 (lift2 o) (lift2 ob) (fun _ ↦ 0) (lift2 ap) (lift2 az) (r, phi, z)
    let p5 := fieldPhiTuple5 (lift2 o) (lift2 ob) (fun _ ↦ 0) (lift2 ap) (lift2 az) (r, phi, z)
    let z5 := fieldZTuple5 (lift2 o) (lift2 ob) (fun _ ↦ 0) (lift2 ap) (lift2 az) (r, phi, z)
    let u4 := fieldTuple4 o ob ap az (phi, z)
    let p4 := fieldPhiTuple4 o ob ap az (phi, z)
    let z4 := fieldZTuple4 o ob ap az (phi, z)
    (multiJetPartial3U L3 (r, phi, z) u5 r5 p5 z5 i = match i with
      | 0 => multiJetPartialU L2 (phi, z) u4 p4 z4 0
      | 1 => multiJetPartialU L2 (phi, z) u4 p4 z4 1 | 2 => 0
      | 3 => multiJetPartialU L2 (phi, z) u4 p4 z4 2
      | 4 => multiJetPartialU L2 (phi, z) u4 p4 z4 3) ∧
    (multiJetPartial3Phi L3 (r, phi, z) u5 r5 p5 z5 i = match i with
      | 0 => multiJetPartialPhi L2 (phi, z) u4 p4 z4 0
      | 1 => multiJetPartialPhi L2 (phi, z) u4 p4 z4 1 | 2 => 0
      | 3 => multiJetPartialPhi L2 (phi, z) u4 p4 z4 2
      | 4 => multiJetPartialPhi L2 (phi, z) u4 p4 z4 3) ∧
    (multiJetPartial3Z L3 (r, phi, z) u5 r5 p5 z5 i = match i with
      | 0 => multiJetPartialZ L2 (phi, z) u4 p4 z4 0
      | 1 => multiJetPartialZ L2 (phi, z) u4 p4 z4 1 | 2 => 0
      | 3 => multiJetPartialZ L2 (phi, z) u4 p4 z4 2
      | 4 => multiJetPartialZ L2 (phi, z) u4 p4 z4 3) := by
  intro L3 u5 r5 p5 z5 u4 p4 z4
  have h0 : proj4 u5 = u4 := (proj4_field5 o ob ap az r phi z).1
  have h1 : proj4 p5 = p4 := (proj4_field5 o ob ap az r phi z).2.1
  have h2 : proj4 z5 = z4 := (proj4_field5 o ob ap az r phi z).2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [multiJetPartial3U_def]
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · simp only [L3, multiJetPartialU_def, proj4_update_0, h0, h1, h2]; rw [← proj4_zero u5, h0]
    · simp only [L3, multiJetPartialU_def, proj4_update_1, h0, h1, h2]; rw [← proj4_one u5, h0]
    · simp only [L3, proj4_update_2, deriv_const']
    · simp only [L3, multiJetPartialU_def, proj4_update_3, h0, h1, h2]; rw [← proj4_two u5, h0]
    · simp only [L3, multiJetPartialU_def, proj4_update_4, h0, h1, h2]; rw [← proj4_three u5, h0]
  · rw [multiJetPartial3Phi_def]
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · simp only [L3, multiJetPartialPhi_def, proj4_update_0, h0, h1, h2]; rw [← proj4_zero p5, h1]
    · simp only [L3, multiJetPartialPhi_def, proj4_update_1, h0, h1, h2]; rw [← proj4_one p5, h1]
    · simp only [L3, proj4_update_2, deriv_const']
    · simp only [L3, multiJetPartialPhi_def, proj4_update_3, h0, h1, h2]; rw [← proj4_two p5, h1]
    · simp only [L3, multiJetPartialPhi_def, proj4_update_4, h0, h1, h2]; rw [← proj4_three p5, h1]
  · rw [multiJetPartial3Z_def]
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · simp only [L3, multiJetPartialZ_def, proj4_update_0, h0, h1, h2]; rw [← proj4_zero z5, h2]
    · simp only [L3, multiJetPartialZ_def, proj4_update_1, h0, h1, h2]; rw [← proj4_one z5, h2]
    · simp only [L3, proj4_update_2, deriv_const']
    · simp only [L3, multiJetPartialZ_def, proj4_update_3, h0, h1, h2]; rw [← proj4_two z5, h2]
    · simp only [L3, multiJetPartialZ_def, proj4_update_4, h0, h1, h2]; rw [← proj4_three z5, h2]

/-- Exact 3D-to-2D Euler–Lagrange reduction at `A_r = 0`: the `A_r` equation vanishes and the
remaining four equations reduce to `multiEulerLagrange2D L₂`. -/
theorem multiEulerLagrange3D_reduce_2D
    (L2 : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ)
    (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (r phi z : ℝ) (i : Fin 5) :
    let L3 : (ℝ × ℝ × ℝ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → ℂ :=
      fun q3 u _ uPhi uZ ↦ L2 (q3.2.1, q3.2.2) (proj4 u) (proj4 uPhi) (proj4 uZ)
    multiEulerLagrange3D L3 (fun q ↦ omega (q.2.1, q.2.2)) (fun q ↦ omegaBar (q.2.1, q.2.2))
        (fun _ ↦ 0) (fun q ↦ APhi (q.2.1, q.2.2)) (fun q ↦ AZ (q.2.1, q.2.2)) i (r, phi, z) =
      match i with
      | 0 => multiEulerLagrange2D L2 omega omegaBar APhi AZ 0 (phi, z)
      | 1 => multiEulerLagrange2D L2 omega omegaBar APhi AZ 1 (phi, z)
      | 2 => 0
      | 3 => multiEulerLagrange2D L2 omega omegaBar APhi AZ 2 (phi, z)
      | 4 => multiEulerLagrange2D L2 omega omegaBar APhi AZ 3 (phi, z) := by
  intro L3
  have hR : ∀ q u uR uPhi uZ j, multiJetPartial3R L3 q u uR uPhi uZ j = 0 := fun q u uR uPhi uZ j ↦
    by rw [multiJetPartial3R_def]; simp [L3]
  have hU := (multiJetPartial3_lift L2 omega omegaBar APhi AZ r phi z i).1
  have hPhi := funext fun s ↦ (multiJetPartial3_lift L2 omega omegaBar APhi AZ r s z i).2.1
  have hZ := funext fun s ↦ (multiJetPartial3_lift L2 omega omegaBar APhi AZ r phi s i).2.2
  rw [multiEulerLagrange3D_def]
  simp only [hR, partial3R_def, deriv_const', sub_zero, partial3Phi_def, partial3Z_def]
  change (multiJetPartial3U L3 (r, phi, z) _ _ _ _ i) - _ - _ = _
  rw [hU, hPhi, hZ]
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    simp [multiEulerLagrange2D_def, partialPhi_def, partialZ_def]

/-- Equivalence of 20-equation `IsStrongNecessary3D` and 10-equation `IsStrongNecessaryGL10` when
`A_r = 0`, fields depend only on `(φ, z)`, and `L₂` is independent of `A_{φ,φ}, A_{z,z}`. -/
theorem isStrongNecessary3D_iff_gl10
    {L2 : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ}
    (hindepPhi2 : ∀ q u uPhi uZ w, L2 q u (Function.update uPhi 2 w) uZ = L2 q u uPhi uZ)
    (hindepZ3 : ∀ q u uPhi uZ w, L2 q u uPhi (Function.update uZ 3 w) = L2 q u uPhi uZ)
    (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (r phi z : ℝ) :
    let L3 : (ℝ × ℝ × ℝ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → (Fin 5 → ℂ) → ℂ :=
      fun q3 u _ uPhi uZ ↦ L2 (q3.2.1, q3.2.2) (proj4 u) (proj4 uPhi) (proj4 uZ)
    IsStrongNecessary3D L3 (fun q ↦ omega (q.2.1, q.2.2)) (fun q ↦ omegaBar (q.2.1, q.2.2))
        (fun _ ↦ 0) (fun q ↦ APhi (q.2.1, q.2.2)) (fun q ↦ AZ (q.2.1, q.2.2)) (r, phi, z) ↔
      IsStrongNecessaryGL10 L2 omega omegaBar APhi AZ (phi, z) := by
  intro L3
  have hP3 : multiJetPartialPhi L2 (phi, z) (fieldTuple4 omega omegaBar APhi AZ (phi, z))
      (fieldPhiTuple4 omega omegaBar APhi AZ (phi, z))
      (fieldZTuple4 omega omegaBar APhi AZ (phi, z)) 2 = 0 := by
    rw [multiJetPartialPhi_def]; simp [hindepPhi2]
  have hZ4 : multiJetPartialZ L2 (phi, z) (fieldTuple4 omega omegaBar APhi AZ (phi, z))
      (fieldPhiTuple4 omega omegaBar APhi AZ (phi, z))
      (fieldZTuple4 omega omegaBar APhi AZ (phi, z)) 3 = 0 := by
    rw [multiJetPartialZ_def]; simp [hindepZ3]
  have hR_eq : ∀ j : Fin 5, multiJetPartial3R L3 (r, phi, z)
      (fieldTuple5 (lift2 omega) (lift2 omegaBar) (fun _ ↦ 0) (lift2 APhi) (lift2 AZ)
        (r, phi, z))
      (fieldRTuple5 (lift2 omega) (lift2 omegaBar) (fun _ ↦ 0) (lift2 APhi) (lift2 AZ)
        (r, phi, z))
      (fieldPhiTuple5 (lift2 omega) (lift2 omegaBar) (fun _ ↦ 0) (lift2 APhi) (lift2 AZ)
        (r, phi, z))
      (fieldZTuple5 (lift2 omega) (lift2 omegaBar) (fun _ ↦ 0) (lift2 APhi) (lift2 AZ)
        (r, phi, z)) j = 0 := fun j ↦ by rw [multiJetPartial3R_def]; simp [L3]
  rw [isStrongNecessary3D_def, isStrongNecessaryGL10_def]
  constructor
  · rintro ⟨hU, _, hP, hZ⟩
    have hu := fun j ↦ (multiJetPartial3_lift L2 omega omegaBar APhi AZ r phi z j).1.symm.trans
      (hU j)
    have hp := fun j ↦ (multiJetPartial3_lift L2 omega omegaBar APhi AZ r phi z j).2.1.symm.trans
      (hP j)
    have hz := fun j ↦ (multiJetPartial3_lift L2 omega omegaBar APhi AZ r phi z j).2.2.symm.trans
      (hZ j)
    exact ⟨hu 0, hu 1, hu 3, hu 4, hp 0, hz 0, hp 1, hz 1, hz 3, hp 4⟩
  · rintro ⟨hu0, hu1, hu2, hu3, hp0, hz0, hp1, hz1, hz2, hp3⟩
    refine ⟨fun j ↦ ?_, hR_eq, fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [(multiJetPartial3_lift L2 omega omegaBar APhi AZ r phi z j).1]
      fin_cases j <;> first | rfl | assumption
    · rw [(multiJetPartial3_lift L2 omega omegaBar APhi AZ r phi z j).2.1]
      fin_cases j <;> simp [*]
    · rw [(multiJetPartial3_lift L2 omega omegaBar APhi AZ r phi z j).2.2]
      fin_cases j <;> simp [*]

end Reduction3Dto2D

end Papers.arxiv_2308_09172

end
