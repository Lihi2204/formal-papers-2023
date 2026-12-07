module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayak Datta, "Horizon fluxes of binary
   black holes in eccentric orbits", arXiv:2305.03771 (v2), https://arxiv.org/abs/2305.03771v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Barycentric 1.5PN Tidal Moments, Quasi-Keplerian Orbits, and Black-Hole Frame
Formalizes Sections 2–4 (Eqs. 1–11) of `arXiv:2305.03771v2`; repairs Eqs. (4)–(5) index typo. -/

public section
namespace Papers.arxiv_2305_03771
open Filter Matrix
open scoped Asymptotics InnerProductSpace Matrix.Norms.Frobenius Topology

/-! ### Mass parameters -/
/-- Total mass `M = m₁ + m₂` of a binary system. -/
def totalMass (m₁ m₂ : ℝ) : ℝ := m₁ + m₂
theorem totalMass_def : totalMass = fun m₁ m₂ ↦ m₁ + m₂ := by rfl
@[simp, grind =] theorem totalMass_apply (m₁ m₂ : ℝ) : totalMass m₁ m₂ = m₁ + m₂ := by rfl
theorem totalMass_pos {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) : 0 < totalMass m₁ m₂ :=
  add_pos h₁ h₂
/-- Symmetric mass ratio `η = m₁ * m₂ / (m₁ + m₂)^2` of a binary system. -/
noncomputable def symMassRatio (m₁ m₂ : ℝ) : ℝ := m₁ * m₂ / (m₁ + m₂) ^ 2
theorem symMassRatio_def : symMassRatio = fun m₁ m₂ ↦ m₁ * m₂ / (m₁ + m₂) ^ 2 := by rfl
@[simp, grind =] theorem symMassRatio_apply (m₁ m₂ : ℝ) :
    symMassRatio m₁ m₂ = m₁ * m₂ / (m₁ + m₂) ^ 2 := by rfl
theorem symMassRatio_pos {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) : 0 < symMassRatio m₁ m₂ := by
  rw [symMassRatio_apply]; positivity
theorem symMassRatio_le_quarter {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    symMassRatio m₁ m₂ ≤ 1 / 4 := by
  rw [symMassRatio_apply, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (m₁ - m₂)]

/-! ### Planar orthonormal triad -/
/-- Radial unit vector `n(φ) = (cos φ, sin φ, 0)` in the orbital plane. -/
noncomputable def radialUnit (φ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos φ, Real.sin φ, 0]
theorem radialUnit_def : radialUnit = fun φ ↦ !₂[Real.cos φ, Real.sin φ, 0] := by rfl
@[simp, grind =] theorem radialUnit_apply (φ : ℝ) :
    radialUnit φ = !₂[Real.cos φ, Real.sin φ, 0] := by rfl
/-- Azimuthal unit vector `Φ(φ) = (-sin φ, cos φ, 0)` in the orbital plane. -/
noncomputable def azimuthalUnit (φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-Real.sin φ, Real.cos φ, 0]
theorem azimuthalUnit_def : azimuthalUnit = fun φ ↦ !₂[-Real.sin φ, Real.cos φ, 0] := by rfl
@[simp, grind =] theorem azimuthalUnit_apply (φ : ℝ) :
    azimuthalUnit φ = !₂[-Real.sin φ, Real.cos φ, 0] := by rfl
/-- Unit normal vector `l = (0, 0, 1)` perpendicular to the orbital plane. -/
def orbitalNormal : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
theorem orbitalNormal_def : orbitalNormal = !₂[0, 0, 1] := by rfl
@[simp, grind =] theorem orbitalNormal_apply (i : Fin 3) :
    orbitalNormal i = ![0, 0, 1] i := by rfl
/-- Relative orbital separation vector `r = (r cos φ, r sin φ, 0)`. -/
noncomputable def positionVec (r φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[r * Real.cos φ, r * Real.sin φ, 0]
theorem positionVec_def : positionVec = fun r φ ↦ !₂[r * Real.cos φ, r * Real.sin φ, 0] := by rfl
@[simp, grind =] theorem positionVec_apply (r φ : ℝ) :
    positionVec r φ = !₂[r * Real.cos φ, r * Real.sin φ, 0] := by rfl
theorem positionVec_eq_smul (r φ : ℝ) : positionVec r φ = r • radialUnit φ := by
  ext i; fin_cases i <;> simp
private lemma inner_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three]; ring
private lemma inner_self_eq_one {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) : ⟪u, u⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, hu, one_pow]
private lemma norm_one_of_inner {u : EuclideanSpace ℝ (Fin 3)} (h : ⟪u, u⟫_ℝ = 1) : ‖u‖ = 1 := by
  nlinarith [norm_nonneg u, real_inner_self_eq_norm_sq u]
theorem radialUnit_norm (φ : ℝ) : ‖radialUnit φ‖ = 1 :=
  norm_one_of_inner (by rw [inner_fin3]; simp [← pow_two, Real.cos_sq_add_sin_sq])
theorem azimuthalUnit_norm (φ : ℝ) : ‖azimuthalUnit φ‖ = 1 :=
  norm_one_of_inner (by rw [inner_fin3]; simp [← pow_two, Real.sin_sq_add_cos_sq])
theorem orbitalNormal_norm : ‖orbitalNormal‖ = 1 := norm_one_of_inner (by rw [inner_fin3]; simp)
theorem inner_radialUnit_azimuthalUnit (φ : ℝ) : ⟪radialUnit φ, azimuthalUnit φ⟫_ℝ = 0 := by
  rw [inner_fin3]; simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
theorem inner_radialUnit_orbitalNormal (φ : ℝ) : ⟪radialUnit φ, orbitalNormal⟫_ℝ = 0 := by
  rw [inner_fin3]; simp
theorem inner_azimuthalUnit_orbitalNormal (φ : ℝ) : ⟪azimuthalUnit φ, orbitalNormal⟫_ℝ = 0 := by
  rw [inner_fin3]; simp
private lemma hasDerivAt_plane {f g : ℝ → ℝ} {f' g' φ : ℝ}
    (hf : HasDerivAt f f' φ) (hg : HasDerivAt g g' φ) :
    HasDerivAt (fun t ↦ (!₂[f t, g t, 0] : EuclideanSpace ℝ (Fin 3))) !₂[f', g', 0] φ := by
  rw [show (fun t ↦ (!₂[f t, g t, 0] : EuclideanSpace ℝ (Fin 3))) = fun t ↦
    f t • !₂[1, 0, 0] + g t • !₂[0, 1, 0] from funext fun _ ↦ by ext i; fin_cases i <;> simp]
  exact ((hf.smul_const (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))).add (hg.smul_const
    (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)))).congr_deriv (by ext i; fin_cases i <;> simp)
theorem hasDerivAt_radialUnit (φ : ℝ) : HasDerivAt radialUnit (azimuthalUnit φ) φ :=
  hasDerivAt_plane (Real.hasDerivAt_cos φ) (Real.hasDerivAt_sin φ)
theorem hasDerivAt_azimuthalUnit (φ : ℝ) : HasDerivAt azimuthalUnit (-radialUnit φ) φ :=
  (hasDerivAt_plane (Real.hasDerivAt_sin φ).neg (Real.hasDerivAt_cos φ)).congr_deriv
    (by ext i; fin_cases i <;> simp)

/-! ### Symmetric and symmetric trace-free rank-2 tensors -/
/-- Symmetrized outer product `u_{(a} v_{b)} = (1 / 2) (u_a v_b + u_b v_a)`. -/
noncomputable def symProd (u v : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ (1 / 2 : ℝ) * (u a * v b + u b * v a)
theorem symProd_def :
    symProd = fun u v ↦ Matrix.of fun a b ↦ (1 / 2 : ℝ) * (u a * v b + u b * v a) := by rfl
@[simp, grind =] theorem symProd_apply (u v : EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) :
    symProd u v a b = (1 / 2 : ℝ) * (u a * v b + u b * v a) := by rfl
theorem symProd_isSymm (u v : EuclideanSpace ℝ (Fin 3)) : (symProd u v).IsSymm := by
  ext a b; simp only [transpose_apply, symProd_apply]; ring
theorem symProd_trace (u v : EuclideanSpace ℝ (Fin 3)) : (symProd u v).trace = ⟪u, v⟫_ℝ := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, symProd_apply, inner_fin3]; ring
theorem symProd_trace_eq_zero {u v : EuclideanSpace ℝ (Fin 3)} (huv : ⟪u, v⟫_ℝ = 0) :
    (symProd u v).trace = 0 := by rw [symProd_trace, huv]
/-- Symmetric trace-free product `u_{⟨a} v_{b⟩} = (u_a v_b + u_b v_a)/2 - ⟪u, v⟫ δ_{ab}/3`. -/
noncomputable def stfProd (u v : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦
    (1 / 2 : ℝ) * (u a * v b + u b * v a) - (1 / 3 : ℝ) * ⟪u, v⟫_ℝ * (if a = b then 1 else 0)
theorem stfProd_def : stfProd = fun u v ↦ Matrix.of fun a b ↦ (1 / 2 : ℝ) *
    (u a * v b + u b * v a) - (1 / 3 : ℝ) * ⟪u, v⟫_ℝ * (if a = b then 1 else 0) := by rfl
@[simp, grind =] theorem stfProd_apply (u v : EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) :
    stfProd u v a b = (1 / 2 : ℝ) * (u a * v b + u b * v a) -
      (1 / 3 : ℝ) * ⟪u, v⟫_ℝ * (if a = b then 1 else 0) := by rfl
theorem stfProd_self_apply {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (a b : Fin 3) :
    stfProd u u a b = u a * u b - (1 / 3 : ℝ) * (if a = b then 1 else 0) := by
  simp only [stfProd_apply, inner_self_eq_one hu]; ring
theorem stfProd_isSymm (u v : EuclideanSpace ℝ (Fin 3)) : (stfProd u v).IsSymm := by
  ext a b; simp only [transpose_apply, stfProd_apply, eq_comm]; ring
theorem stfProd_trace (u v : EuclideanSpace ℝ (Fin 3)) : (stfProd u v).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, stfProd_apply, ↓reduceIte,
    inner_fin3]; ring
/-- Full rank-2 tensor contraction `A_{ab} B^{ab} = tr(Aᵀ B)`. -/
def tensorContract (A B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := (Aᵀ * B).trace
theorem tensorContract_def : tensorContract = fun A B ↦ (Aᵀ * B).trace := by rfl
@[simp, grind =] theorem tensorContract_apply (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorContract A B = (Aᵀ * B).trace := by rfl
theorem tensorContract_eq_sum (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorContract A B = ∑ a : Fin 3, ∑ b : Fin 3, A a b * B a b := by
  simp only [tensorContract_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    transpose_apply]; exact Finset.sum_comm
theorem tensorContract_self_eq_frobenius_sq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorContract A A = ‖A‖ ^ 2 := by
  rw [tensorContract_eq_sum, Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (by positivity)]; norm_num; simp [pow_two]
theorem tensorContract_symProd_symProd (u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    tensorContract (symProd u₁ u₂) (symProd v₁ v₂) =
      (1 / 2 : ℝ) * (⟪u₁, v₁⟫_ℝ * ⟪u₂, v₂⟫_ℝ + ⟪u₁, v₂⟫_ℝ * ⟪u₂, v₁⟫_ℝ) := by
  rw [tensorContract_eq_sum]; simp only [symProd_apply, inner_fin3, Fin.sum_univ_three]; ring
theorem tensorContract_stfProd_stfProd (u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    tensorContract (stfProd u₁ u₂) (stfProd v₁ v₂) = (1 / 2 : ℝ) * (⟪u₁, v₁⟫_ℝ * ⟪u₂, v₂⟫_ℝ +
      ⟪u₁, v₂⟫_ℝ * ⟪u₂, v₁⟫_ℝ) - (1 / 3 : ℝ) * ⟪u₁, u₂⟫_ℝ * ⟪v₁, v₂⟫_ℝ := by
  rw [tensorContract_eq_sum]; simp only [stfProd_apply, inner_fin3, Fin.sum_univ_three]
  norm_num; ring
theorem tensorContract_stfProd_symProd (u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    tensorContract (stfProd u₁ u₂) (symProd v₁ v₂) = (1 / 2 : ℝ) * (⟪u₁, v₁⟫_ℝ * ⟪u₂, v₂⟫_ℝ +
      ⟪u₁, v₂⟫_ℝ * ⟪u₂, v₁⟫_ℝ) - (1 / 3 : ℝ) * ⟪u₁, u₂⟫_ℝ * ⟪v₁, v₂⟫_ℝ := by
  rw [tensorContract_eq_sum]; simp only [stfProd_apply, symProd_apply, inner_fin3,
    Fin.sum_univ_three]; norm_num; ring
theorem tensorContract_stfProd_self_self {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    tensorContract (stfProd u u) (stfProd u u) = 2 / 3 := by
  rw [tensorContract_stfProd_stfProd, inner_self_eq_one hu]; norm_num
theorem tensorContract_stfProd_self_ortho {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    tensorContract (stfProd u u) (stfProd v v) = -(1 / 3) := by
  rw [tensorContract_stfProd_stfProd, inner_self_eq_one hu, inner_self_eq_one hv, huv]; norm_num
theorem tensorContract_two_smul_symProd_self {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    tensorContract ((2 : ℝ) • symProd u v) ((2 : ℝ) • symProd u v) = 2 := by
  rw [show tensorContract ((2 : ℝ) • symProd u v) ((2 : ℝ) • symProd u v) = 4 *
      tensorContract (symProd u v) (symProd u v) by simp; ring,
    tensorContract_symProd_symProd, inner_self_eq_one hu, inner_self_eq_one hv, huv]; norm_num
theorem tensorContract_stfProd_self_symProd_ortho {u v : EuclideanSpace ℝ (Fin 3)}
    (huv : ⟪u, v⟫_ℝ = 0) : tensorContract (stfProd u u) (symProd u v) = 0 := by
  rw [tensorContract_stfProd_symProd, huv]; ring

/-! ### Barycentric 1.5PN tidal moments -/
/-- Leading-order Newtonian electric tidal tensor `-(3 m₂ / r^3) n_{⟨ab⟩}`. -/
noncomputable def loElectricTidal (m₂ r φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (-(3 * m₂ / r ^ 3)) • stfProd (radialUnit φ) (radialUnit φ)
theorem loElectricTidal_def : loElectricTidal = fun m₂ r φ ↦
    (-(3 * m₂ / r ^ 3)) • stfProd (radialUnit φ) (radialUnit φ) := by rfl
@[simp, grind =] theorem loElectricTidal_apply (m₂ r φ : ℝ) : loElectricTidal m₂ r φ =
    (-(3 * m₂ / r ^ 3)) • stfProd (radialUnit φ) (radialUnit φ) := by rfl
theorem loElectricTidal_isSymm (m₂ r φ : ℝ) : (loElectricTidal m₂ r φ).IsSymm := by
  rw [loElectricTidal_apply]; exact (stfProd_isSymm _ _).smul _
theorem loElectricTidal_trace (m₂ r φ : ℝ) : (loElectricTidal m₂ r φ).trace = 0 := by
  rw [loElectricTidal_apply, trace_smul, stfProd_trace, smul_zero]
/-- Barycentric 1PN-accurate electric tidal tensor `ℰ_{ab}` in the orbital triad. -/
noncomputable def barycentricElectricTidal (m₁ m₂ r rdot phidot φ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let m := totalMass m₁ m₂; let n := radialUnit φ; let Φ := azimuthalUnit φ
  (-(3 * m₂ / r ^ 3)) • stfProd n n - (3 * m₂ / r ^ 3) • ((-(3 * m₁ ^ 2 / (2 * m ^ 2)) *
    rdot ^ 2 + 2 * (r * phidot) ^ 2 - (5 * m₁ + 6 * m₂) / (2 * r)) • stfProd n n -
    ((2 * m₁ + m₂) * m₂ / m ^ 2 * rdot * (r * phidot)) • stfProd n Φ +
    (r * phidot) ^ 2 • stfProd Φ Φ)
theorem barycentricElectricTidal_def : barycentricElectricTidal = fun m₁ m₂ r rdot phidot φ ↦
    let m := totalMass m₁ m₂; let n := radialUnit φ; let Φ := azimuthalUnit φ
    (-(3 * m₂ / r ^ 3)) • stfProd n n - (3 * m₂ / r ^ 3) • ((-(3 * m₁ ^ 2 / (2 * m ^ 2)) *
      rdot ^ 2 + 2 * (r * phidot) ^ 2 - (5 * m₁ + 6 * m₂) / (2 * r)) • stfProd n n -
      ((2 * m₁ + m₂) * m₂ / m ^ 2 * rdot * (r * phidot)) • stfProd n Φ +
      (r * phidot) ^ 2 • stfProd Φ Φ) := by rfl
@[simp, grind =] theorem barycentricElectricTidal_apply (m₁ m₂ r rdot phidot φ : ℝ) :
    barycentricElectricTidal m₁ m₂ r rdot phidot φ =
      let m := totalMass m₁ m₂; let n := radialUnit φ; let Φ := azimuthalUnit φ
      (-(3 * m₂ / r ^ 3)) • stfProd n n - (3 * m₂ / r ^ 3) • ((-(3 * m₁ ^ 2 / (2 * m ^ 2)) *
        rdot ^ 2 + 2 * (r * phidot) ^ 2 - (5 * m₁ + 6 * m₂) / (2 * r)) • stfProd n n -
        ((2 * m₁ + m₂) * m₂ / m ^ 2 * rdot * (r * phidot)) • stfProd n Φ +
        (r * phidot) ^ 2 • stfProd Φ Φ) := by rfl
theorem barycentricElectricTidal_isSymm (m₁ m₂ r rdot phidot φ : ℝ) :
    (barycentricElectricTidal m₁ m₂ r rdot phidot φ).IsSymm := by
  have s := stfProd_isSymm; rw [barycentricElectricTidal_apply]
  exact ((s _ _).smul _).sub (IsSymm.smul (((((s _ _).smul _).sub ((s _ _).smul _)).add
    ((s _ _).smul _))) _)
theorem barycentricElectricTidal_trace (m₁ m₂ r rdot phidot φ : ℝ) :
    (barycentricElectricTidal m₁ m₂ r rdot phidot φ).trace = 0 := by
  simp [barycentricElectricTidal_apply, trace_sub, trace_add, trace_smul, stfProd_trace]
/-- Barycentric 1.5PN magnetic tidal tensor `ℬ_{ab} = -(6 m₂ / r^3) (r φ̇) l_{(a} n_{b)}`. -/
noncomputable def barycentricMagneticTidal (m₂ r phidot φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (-(6 * m₂ / r ^ 3 * (r * phidot))) • symProd orbitalNormal (radialUnit φ)
theorem barycentricMagneticTidal_def : barycentricMagneticTidal = fun m₂ r phidot φ ↦
    (-(6 * m₂ / r ^ 3 * (r * phidot))) • symProd orbitalNormal (radialUnit φ) := by rfl
@[simp, grind =] theorem barycentricMagneticTidal_apply (m₂ r phidot φ : ℝ) :
    barycentricMagneticTidal m₂ r phidot φ =
      (-(6 * m₂ / r ^ 3 * (r * phidot))) • symProd orbitalNormal (radialUnit φ) := by rfl
theorem barycentricMagneticTidal_isSymm (m₂ r phidot φ : ℝ) :
    (barycentricMagneticTidal m₂ r phidot φ).IsSymm := by
  rw [barycentricMagneticTidal_apply]; exact (symProd_isSymm _ _).smul _
theorem barycentricMagneticTidal_trace (m₂ r phidot φ : ℝ) :
    (barycentricMagneticTidal m₂ r phidot φ).trace = 0 := by
  rw [barycentricMagneticTidal_apply, trace_smul, symProd_trace, real_inner_comm]
  rw [inner_radialUnit_orbitalNormal, smul_zero]

/-! ### 1.5PN Quasi-Keplerian orbit and frequency relation -/
/-- Leading-order Keplerian radius `M ξ^{-2/3} (1 - e_t cos u)`. -/
noncomputable def loRadius (M eₜ ξ u : ℝ) : ℝ := M / ξ ^ (2 / 3 : ℝ) * (1 - eₜ * Real.cos u)
theorem loRadius_def :
    loRadius = fun M eₜ ξ u ↦ M / ξ ^ (2 / 3 : ℝ) * (1 - eₜ * Real.cos u) := by rfl
@[simp, grind =] theorem loRadius_apply (M eₜ ξ u : ℝ) :
    loRadius M eₜ ξ u = M / ξ ^ (2 / 3 : ℝ) * (1 - eₜ * Real.cos u) := by rfl
/-- Leading-order radial velocity `e_t ξ^{1/3} sin u / (1 - e_t cos u)`. -/
noncomputable def loRadialVel (eₜ ξ u : ℝ) : ℝ :=
  eₜ * ξ ^ (1 / 3 : ℝ) * Real.sin u / (1 - eₜ * Real.cos u)
theorem loRadialVel_def : loRadialVel = fun eₜ ξ u ↦
    eₜ * ξ ^ (1 / 3 : ℝ) * Real.sin u / (1 - eₜ * Real.cos u) := by rfl
@[simp, grind =] theorem loRadialVel_apply (eₜ ξ u : ℝ) :
    loRadialVel eₜ ξ u = eₜ * ξ ^ (1 / 3 : ℝ) * Real.sin u / (1 - eₜ * Real.cos u) := by rfl
/-- Leading-order azimuthal angular velocity `√(1 - e_t^2) ξ / (M (1 - e_t cos u)^2)`. -/
noncomputable def loAzimuthalRate (M eₜ ξ u : ℝ) : ℝ :=
  Real.sqrt (1 - eₜ ^ 2) * ξ / (M * (1 - eₜ * Real.cos u) ^ 2)
theorem loAzimuthalRate_def : loAzimuthalRate = fun M eₜ ξ u ↦
    Real.sqrt (1 - eₜ ^ 2) * ξ / (M * (1 - eₜ * Real.cos u) ^ 2) := by rfl
@[simp, grind =] theorem loAzimuthalRate_apply (M eₜ ξ u : ℝ) : loAzimuthalRate M eₜ ξ u =
    Real.sqrt (1 - eₜ ^ 2) * ξ / (M * (1 - eₜ * Real.cos u) ^ 2) := by rfl
/-- 1.5PN harmonic-gauge quasi-Keplerian radial separation `r(u)`. -/
noncomputable def qkRadius (M η eₜ ξ u : ℝ) : ℝ := M / ξ ^ (2 / 3 : ℝ) * (1 - eₜ * Real.cos u)
  * (1 + ξ ^ (2 / 3 : ℝ) / (6 * (1 - eₜ * Real.cos u)) * (eₜ * (7 * η - 6) * Real.cos u +
    2 * η - 18))
theorem qkRadius_def : qkRadius = fun M η eₜ ξ u ↦ M / ξ ^ (2 / 3 : ℝ) * (1 - eₜ * Real.cos u)
    * (1 + ξ ^ (2 / 3 : ℝ) / (6 * (1 - eₜ * Real.cos u)) * (eₜ * (7 * η - 6) * Real.cos u +
      2 * η - 18)) := by rfl
@[simp, grind =] theorem qkRadius_apply (M η eₜ ξ u : ℝ) : qkRadius M η eₜ ξ u =
    M / ξ ^ (2 / 3 : ℝ) * (1 - eₜ * Real.cos u) * (1 + ξ ^ (2 / 3 : ℝ) /
      (6 * (1 - eₜ * Real.cos u)) * (eₜ * (7 * η - 6) * Real.cos u + 2 * η - 18)) := by rfl
/-- 1.5PN harmonic-gauge quasi-Keplerian radial velocity `ṙ(u)`. -/
noncomputable def qkRadialVel (η eₜ ξ u : ℝ) : ℝ := eₜ * ξ ^ (1 / 3 : ℝ) * Real.sin u /
  (1 - eₜ * Real.cos u) * (1 + (1 / 6 : ℝ) * ξ ^ (2 / 3 : ℝ) * (6 - 7 * η))
theorem qkRadialVel_def : qkRadialVel = fun η eₜ ξ u ↦ eₜ * ξ ^ (1 / 3 : ℝ) * Real.sin u /
    (1 - eₜ * Real.cos u) * (1 + (1 / 6 : ℝ) * ξ ^ (2 / 3 : ℝ) * (6 - 7 * η)) := by rfl
@[simp, grind =] theorem qkRadialVel_apply (η eₜ ξ u : ℝ) : qkRadialVel η eₜ ξ u =
    eₜ * ξ ^ (1 / 3 : ℝ) * Real.sin u / (1 - eₜ * Real.cos u) *
      (1 + (1 / 6 : ℝ) * ξ ^ (2 / 3 : ℝ) * (6 - 7 * η)) := by rfl
/-- 1.5PN harmonic-gauge quasi-Keplerian azimuthal angular rate `φ̇(u)`. -/
noncomputable def qkAzimuthalRate (M η eₜ ξ u : ℝ) : ℝ := Real.sqrt (1 - eₜ ^ 2) * ξ /
  (M * (1 - eₜ * Real.cos u) ^ 2) * (1 + ξ ^ (2 / 3 : ℝ) / ((1 - eₜ ^ 2) * (1 - eₜ * Real.cos u))
    * (eₜ * (1 - η) * Real.cos u - eₜ ^ 2 * (4 - η) + 3))
theorem qkAzimuthalRate_def : qkAzimuthalRate = fun M η eₜ ξ u ↦ Real.sqrt (1 - eₜ ^ 2) * ξ /
    (M * (1 - eₜ * Real.cos u) ^ 2) * (1 + ξ ^ (2 / 3 : ℝ) / ((1 - eₜ ^ 2) *
      (1 - eₜ * Real.cos u)) * (eₜ * (1 - η) * Real.cos u - eₜ ^ 2 * (4 - η) + 3)) := by rfl
@[simp, grind =] theorem qkAzimuthalRate_apply (M η eₜ ξ u : ℝ) : qkAzimuthalRate M η eₜ ξ u =
    Real.sqrt (1 - eₜ ^ 2) * ξ / (M * (1 - eₜ * Real.cos u) ^ 2) * (1 + ξ ^ (2 / 3 : ℝ) /
      ((1 - eₜ ^ 2) * (1 - eₜ * Real.cos u)) *
        (eₜ * (1 - η) * Real.cos u - eₜ ^ 2 * (4 - η) + 3)) := by rfl
/-- Leading-order eccentric anomaly rate `u̇ = ξ / (M (1 - e_t cos u))`. -/
noncomputable def qkEccentricAnomalyRate (M eₜ ξ u : ℝ) : ℝ := ξ / (M * (1 - eₜ * Real.cos u))
theorem qkEccentricAnomalyRate_def :
    qkEccentricAnomalyRate = fun M eₜ ξ u ↦ ξ / (M * (1 - eₜ * Real.cos u)) := by rfl
@[simp, grind =] theorem qkEccentricAnomalyRate_apply (M eₜ ξ u : ℝ) :
    qkEccentricAnomalyRate M eₜ ξ u = ξ / (M * (1 - eₜ * Real.cos u)) := by rfl
private lemma one_sub_ecc_cos_pos {eₜ : ℝ} (he : |eₜ| < 1) (u : ℝ) : 0 < 1 - eₜ * Real.cos u := by
  have := mul_le_of_le_one_right (abs_nonneg eₜ) (Real.abs_cos_le_one u)
  rw [← abs_mul] at this; linarith [le_abs_self (eₜ * Real.cos u)]
theorem loRadius_pos {M eₜ ξ : ℝ} (hM : 0 < M) (he : |eₜ| < 1) (hξ : 0 < ξ) (u : ℝ) :
    0 < loRadius M eₜ ξ u := by
  have := one_sub_ecc_cos_pos he u; rw [loRadius_apply]; positivity
private lemma qkRadius_eq_lo_mul (M η eₜ ξ u : ℝ) : qkRadius M η eₜ ξ u = loRadius M eₜ ξ u *
    (1 + (eₜ * (7 * η - 6) * Real.cos u + 2 * η - 18) /
      (6 * (1 - eₜ * Real.cos u)) * ξ ^ (2 / 3 : ℝ)) := by
  simp only [qkRadius_apply, loRadius_apply]; ring
private lemma qkAzimuthalRate_eq_lo_mul (M η eₜ ξ u : ℝ) : qkAzimuthalRate M η eₜ ξ u =
    loAzimuthalRate M eₜ ξ u * (1 + (eₜ * (1 - η) * Real.cos u - eₜ ^ 2 * (4 - η) + 3) /
      ((1 - eₜ ^ 2) * (1 - eₜ * Real.cos u)) * ξ ^ (2 / 3 : ℝ)) := by
  simp only [qkAzimuthalRate_apply, loAzimuthalRate_apply]; ring
private lemma tendsto_rpow_pos {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ξ : ℝ ↦ ξ ^ p) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow hp.ne'] using
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds
private lemma tendsto_mul_rpow_zero (c : ℝ) :
    Tendsto (fun ξ : ℝ ↦ c * ξ ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  simpa using (tendsto_rpow_pos (by norm_num : (0 : ℝ) < 2 / 3)).const_mul c
private lemma tendsto_one_add_rpow (c : ℝ) :
    Tendsto (fun ξ : ℝ ↦ 1 + c * ξ ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_mul_rpow_zero c)
private lemma rpow_one_sub_two_thirds {ξ : ℝ} (hξ : 0 < ξ) :
    ξ / ξ ^ (2 / 3 : ℝ) = ξ ^ (1 / 3 : ℝ) := by
  rw [div_eq_iff (Real.rpow_pos_of_pos hξ _).ne', ← Real.rpow_add hξ]; norm_num
theorem qkRadius_pos {M η eₜ : ℝ} (hM : 0 < M) (he : |eₜ| < 1) (u : ℝ) :
    ∀ᶠ ξ in 𝓝[>] 0, 0 < qkRadius M η eₜ ξ u := by
  let c := (eₜ * (7 * η - 6) * Real.cos u + 2 * η - 18) / (6 * (1 - eₜ * Real.cos u))
  filter_upwards [self_mem_nhdsWithin, (tendsto_one_add_rpow c).eventually (lt_mem_nhds one_pos)]
    with ξ hξ h1; rw [qkRadius_eq_lo_mul]; exact mul_pos (loRadius_pos hM he hξ u) h1
theorem hasDerivAt_loRadius (M eₜ ξ u : ℝ) :
    HasDerivAt (fun u' ↦ loRadius M eₜ ξ u') (M / ξ ^ (2 / 3 : ℝ) * (eₜ * Real.sin u)) u := by
  simp only [loRadius_def]; convert ((hasDerivAt_const u (1 : ℝ)).sub
    ((Real.hasDerivAt_cos u).const_mul eₜ)).const_mul (M / ξ ^ (2 / 3 : ℝ)) using 1; ring
theorem loRadius_deriv_mul_udot {M eₜ ξ u : ℝ} (hM : M ≠ 0) (he : |eₜ| < 1) (hξ : 0 < ξ) :
    deriv (fun u' ↦ loRadius M eₜ ξ u') u * qkEccentricAnomalyRate M eₜ ξ u =
      loRadialVel eₜ ξ u := by
  rw [(hasDerivAt_loRadius M eₜ ξ u).deriv, qkEccentricAnomalyRate_apply, loRadialVel_apply,
    ← rpow_one_sub_two_thirds hξ]
  field_simp [hM, (one_sub_ecc_cos_pos he u).ne', (Real.rpow_pos_of_pos hξ _).ne']
theorem hasDerivAt_qkRadius {M η eₜ ξ u : ℝ} (he : |eₜ| < 1) (hξ : 0 < ξ) :
    HasDerivAt (fun u' ↦ qkRadius M η eₜ ξ u') (M / ξ ^ (2 / 3 : ℝ) * (eₜ * Real.sin u) *
      (1 + (1 / 6 : ℝ) * ξ ^ (2 / 3 : ℝ) * (6 - 7 * η))) u := by
  rw [show (fun u' ↦ qkRadius M η eₜ ξ u') = fun u' ↦ loRadius M eₜ ξ u' + M / 6 *
      (eₜ * (7 * η - 6) * Real.cos u' + 2 * η - 18) from funext fun u' ↦ by
    simp only [qkRadius_apply, loRadius_apply]
    field_simp [(Real.rpow_pos_of_pos hξ _).ne', (one_sub_ecc_cos_pos he u').ne']]
  convert (hasDerivAt_loRadius M eₜ ξ u).add (((((Real.hasDerivAt_cos u).const_mul _).add_const
    _).sub_const _).const_mul _) using 1; field_simp [(Real.rpow_pos_of_pos hξ _).ne']; ring
theorem qkRadius_deriv_mul_udot {M η eₜ ξ u : ℝ} (hM : M ≠ 0) (he : |eₜ| < 1) (hξ : 0 < ξ) :
    deriv (fun u' ↦ qkRadius M η eₜ ξ u') u * qkEccentricAnomalyRate M eₜ ξ u =
      qkRadialVel η eₜ ξ u := by
  rw [(hasDerivAt_qkRadius he hξ).deriv, qkEccentricAnomalyRate_apply, qkRadialVel_apply,
    ← rpow_one_sub_two_thirds hξ]
  field_simp [hM, (one_sub_ecc_cos_pos he u).ne', (Real.rpow_pos_of_pos hξ _).ne']

/-! ### Asymptotics along the 1.5PN quasi-Keplerian orbit and frequency ratio -/
private lemma isBigO_rpow_mul {f g : ℝ → ℝ} {a b : ℝ} (c : ℝ)
    (hf : f =O[𝓝[>] 0] fun ξ ↦ ξ ^ a) (hg : g =O[𝓝[>] 0] fun ξ ↦ ξ ^ b)
    (hab : a + b = c := by norm_num) : (fun ξ ↦ f ξ * g ξ) =O[𝓝[>] 0] fun ξ ↦ ξ ^ c := by
  subst hab; refine (hf.mul hg).trans_eventuallyEq ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ; exact (Real.rpow_add hξ a b).symm
private lemma isBigO_rpow_sq {f : ℝ → ℝ} {a : ℝ} (b : ℝ) (hf : f =O[𝓝[>] 0] fun ξ ↦ ξ ^ a)
    (hab : a + a = b := by norm_num) : (fun ξ ↦ (f ξ) ^ 2) =O[𝓝[>] 0] fun ξ ↦ ξ ^ b :=
  (isBigO_rpow_mul b hf hf hab).congr_left fun _ ↦ (pow_two _).symm
private lemma isBigO_rpow_cube {f : ℝ → ℝ} {a : ℝ} (b : ℝ) (hf : f =O[𝓝[>] 0] fun ξ ↦ ξ ^ a)
    (hab : a + (a + a) = b := by norm_num) : (fun ξ ↦ (f ξ) ^ 3) =O[𝓝[>] 0] fun ξ ↦ ξ ^ b :=
  (isBigO_rpow_mul b hf (isBigO_rpow_sq (a + a) hf rfl) hab).congr_left fun _ ↦ by ring
private lemma isBigO_const_mul_rpow (a c : ℝ) :
    (fun ξ : ℝ ↦ c * ξ ^ a) =O[𝓝[>] 0] fun ξ ↦ ξ ^ a :=
  (Asymptotics.isBigO_refl _ _).const_mul_left c
private lemma isBigO_one_add_rpow (c : ℝ) :
    (fun ξ : ℝ ↦ 1 + c * ξ ^ (2 / 3 : ℝ)) =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ) :=
  Asymptotics.isBigO_const_of_tendsto (tendsto_one_add_rpow c) one_ne_zero
private lemma isBigO_rpow_mul_one_add (a c d : ℝ) :
    (fun ξ : ℝ ↦ c * ξ ^ a * (1 + d * ξ ^ (2 / 3 : ℝ))) =O[𝓝[>] 0] fun ξ ↦ ξ ^ a :=
  ((isBigO_const_mul_rpow a c).mul (isBigO_one_add_rpow d)).congr_right fun _ ↦ mul_one _
private lemma isBigO_smul_const (M : Matrix (Fin 3) (Fin 3) ℝ) {f g : ℝ → ℝ}
    (hf : f =O[𝓝[>] 0] g) : (fun ξ ↦ f ξ • M) =O[𝓝[>] 0] g :=
  (hf.smul (Asymptotics.isBigO_const_one ℝ M _)).congr_right fun _ ↦ mul_one _
private lemma inv_one_add_cube_sub_one {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    (fun ξ ↦ (1 + g ξ)⁻¹ ^ 3 - 1) =O[𝓝[>] 0] g := by
  have h1 : Tendsto (fun ξ ↦ 1 + g ξ) (𝓝[>] 0) (𝓝 1) := by simpa using tendsto_const_nhds.add hg
  have ht := (((tendsto_const_nhds (x := (3 : ℝ))).add (hg.const_mul 3)).add (hg.pow 2)).mul
    ((h1.inv₀ one_ne_zero).pow 3)
  refine ((Asymptotics.isBigO_refl g _).mul (Asymptotics.isBigO_const_of_tendsto (y := (3 : ℝ))
    (by simpa using ht) (by norm_num))).neg_left.congr' ((h1.eventually_ne one_ne_zero).mono
      fun ξ h ↦ by field_simp [h]; ring) (.of_eq (funext fun _ ↦ mul_one _))
theorem qkRadius_deriv_mul_udot_isBigO {M η eₜ u : ℝ} (hM : M ≠ 0) (he : |eₜ| < 1)
    (udot : ℝ → ℝ) (hudot : (fun ξ ↦ udot ξ - qkEccentricAnomalyRate M eₜ ξ u) =O[𝓝[>] 0]
      fun ξ ↦ ξ ^ (7 / 3 : ℝ)) : (fun ξ ↦ deriv (fun u' ↦ qkRadius M η eₜ ξ u') u * udot ξ -
      qkRadialVel η eₜ ξ u) =O[𝓝[>] 0] fun ξ ↦ ξ := by
  have hle : (fun ξ : ℝ ↦ ξ ^ (5 / 3 : ℝ)) =O[𝓝[>] 0] fun ξ ↦ ξ := (Asymptotics.isBigO_iff.mpr
    ⟨1, Filter.Eventually.mono (Ioo_mem_nhdsGT one_pos) fun ξ h ↦ by
      simpa [abs_of_nonneg h.1.le, abs_of_nonneg (Real.rpow_nonneg h.1.le _)] using
        Real.rpow_le_rpow_of_exponent_ge h.1 h.2.le (by norm_num : (1 : ℝ) ≤ 5 / 3)⟩
    ).congr_right fun ξ ↦ Real.rpow_one ξ
  refine ((isBigO_rpow_mul (5 / 3) (isBigO_rpow_mul_one_add (-(2 / 3)) (M * (eₜ * Real.sin u))
    ((1 / 6 : ℝ) * (6 - 7 * η))) hudot).trans hle).congr'
    (Filter.Eventually.mono self_mem_nhdsWithin fun ξ hξ ↦ by
    dsimp only; rw [← qkRadius_deriv_mul_udot hM he hξ, (hasDerivAt_qkRadius he hξ).deriv]
    simp only [Real.rpow_neg hξ.le, div_eq_mul_inv]; ring) EventuallyEq.rfl
private lemma inv_loRadius_isBigO {M eₜ : ℝ} (hM : M ≠ 0) (he : |eₜ| < 1) (u : ℝ) :
    (fun ξ ↦ (loRadius M eₜ ξ u)⁻¹) =O[𝓝[>] 0] fun ξ ↦ ξ ^ (2 / 3 : ℝ) :=
  (isBigO_const_mul_rpow (2 / 3) (M * (1 - eₜ * Real.cos u))⁻¹).congr'
    (Filter.Eventually.mono self_mem_nhdsWithin fun ξ _ ↦ by
      simp only [loRadius_apply]; field_simp [hM, (one_sub_ecc_cos_pos he u).ne']) .rfl
theorem inv_qkRadius_isBigO {M η eₜ : ℝ} (hM : M ≠ 0) (he : |eₜ| < 1) (u : ℝ) :
    (fun ξ ↦ (qkRadius M η eₜ ξ u)⁻¹) =O[𝓝[>] 0] fun ξ ↦ ξ ^ (2 / 3 : ℝ) := by
  let c := (eₜ * (7 * η - 6) * Real.cos u + 2 * η - 18) / (6 * (1 - eₜ * Real.cos u))
  exact (((inv_loRadius_isBigO hM he u).mul (Asymptotics.isBigO_const_of_tendsto (y := (1 : ℝ))
    (by simpa using (tendsto_one_add_rpow c).inv₀ one_ne_zero) one_ne_zero)).congr_right
      fun _ ↦ mul_one _).congr_left fun _ ↦ by rw [qkRadius_eq_lo_mul, mul_inv]
private lemma inv_qkRadius_cube_sub_lo {M η eₜ : ℝ} (hM : M ≠ 0) (he : |eₜ| < 1) (u : ℝ) :
    (fun ξ ↦ (qkRadius M η eₜ ξ u)⁻¹ ^ 3 - (loRadius M eₜ ξ u)⁻¹ ^ 3) =O[𝓝[>] 0]
      fun ξ ↦ ξ ^ (8 / 3 : ℝ) := by
  let c := (eₜ * (7 * η - 6) * Real.cos u + 2 * η - 18) / (6 * (1 - eₜ * Real.cos u))
  exact (isBigO_rpow_mul (8 / 3) (isBigO_rpow_cube 2 (inv_loRadius_isBigO hM he u))
    ((inv_one_add_cube_sub_one (tendsto_mul_rpow_zero c)).trans (isBigO_const_mul_rpow (2 / 3)
      c))).congr_left fun _ ↦ by rw [qkRadius_eq_lo_mul, mul_inv, mul_pow]; ring
theorem qkRadialVel_isBigO (η eₜ u : ℝ) :
    (fun ξ ↦ qkRadialVel η eₜ ξ u) =O[𝓝[>] 0] fun ξ ↦ ξ ^ (1 / 3 : ℝ) :=
  (isBigO_rpow_mul_one_add (1 / 3) (eₜ * Real.sin u / (1 - eₜ * Real.cos u))
    (1 / 6 * (6 - 7 * η))).congr_left fun _ ↦ by simp only [qkRadialVel_apply]; ring
theorem qkRadius_mul_qkAzimuthalRate_isBigO {M η eₜ : ℝ} (hM : M ≠ 0) (he : |eₜ| < 1) (u : ℝ) :
    (fun ξ ↦ qkRadius M η eₜ ξ u * qkAzimuthalRate M η eₜ ξ u) =O[𝓝[>] 0]
      fun ξ ↦ ξ ^ (1 / 3 : ℝ) := by
  let c₀ := Real.sqrt (1 - eₜ ^ 2) / (1 - eₜ * Real.cos u)
  let c₁ := (eₜ * (7 * η - 6) * Real.cos u + 2 * η - 18) / (6 * (1 - eₜ * Real.cos u))
  let c₂ := (eₜ * (1 - η) * Real.cos u - eₜ ^ 2 * (4 - η) + 3) /
    ((1 - eₜ ^ 2) * (1 - eₜ * Real.cos u))
  refine (((isBigO_rpow_mul_one_add (1 / 3) c₀ c₁).mul (isBigO_one_add_rpow c₂)).congr_right
    fun _ ↦ mul_one _).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ξ hξ ↦ by
    dsimp only; rw [qkRadius_eq_lo_mul, qkAzimuthalRate_eq_lo_mul]
    simp only [loRadius_apply, loAzimuthalRate_apply, c₀, c₁, c₂, ← rpow_one_sub_two_thirds hξ]
    field_simp [hM, (one_sub_ecc_cos_pos he u).ne']) EventuallyEq.rfl
private lemma loAzimuthalRate_isBigO (M eₜ u : ℝ) :
    (fun ξ ↦ loAzimuthalRate M eₜ ξ u) =O[𝓝[>] 0] fun ξ ↦ ξ ^ (1 : ℝ) :=
  (isBigO_const_mul_rpow 1 (Real.sqrt (1 - eₜ ^ 2) /
    (M * (1 - eₜ * Real.cos u) ^ 2))).congr_left fun _ ↦ by
      simp only [loAzimuthalRate_apply, Real.rpow_one]; ring
theorem qkAzimuthalRate_sub_lo_isBigO (M η eₜ u : ℝ) :
    (fun ξ ↦ qkAzimuthalRate M η eₜ ξ u - loAzimuthalRate M eₜ ξ u) =O[𝓝[>] 0]
      fun ξ ↦ ξ ^ (5 / 3 : ℝ) :=
  (isBigO_rpow_mul (5 / 3) (loAzimuthalRate_isBigO M eₜ u) (isBigO_const_mul_rpow (2 / 3)
    ((eₜ * (1 - η) * Real.cos u - eₜ ^ 2 * (4 - η) + 3) / ((1 - eₜ ^ 2) *
      (1 - eₜ * Real.cos u))))).congr_left fun _ ↦ by rw [qkAzimuthalRate_eq_lo_mul]; ring
theorem loElectricTidal_isBigO (m₂ M eₜ u φ : ℝ) (hM : M ≠ 0) (he : |eₜ| < 1) :
    (fun ξ ↦ loElectricTidal m₂ (loRadius M eₜ ξ u) φ) =O[𝓝[>] 0] fun ξ ↦ ξ ^ (2 : ℝ) :=
  (isBigO_smul_const (stfProd (radialUnit φ) (radialUnit φ)) ((isBigO_rpow_cube 2
    (inv_loRadius_isBigO hM he u)).const_mul_left (3 * m₂)).neg_left).congr_left fun _ ↦ by
    rw [loElectricTidal_apply]; congr 1; simp only [div_eq_mul_inv, inv_pow]
private lemma tidal_mat_eq {k k₀ a b c d₁ d₂ d₃ : ℝ} {X Y Z : Matrix (Fin 3) (Fin 3) ℝ}
    (h1 : d₁ = -(k * a) - (k - k₀)) (h2 : d₂ = k * b) (h3 : d₃ = -(k * c)) :
    d₁ • X + d₂ • Y + d₃ • Z = (-k) • X - k • (a • X - b • Y + c • Z) - (-k₀) • X := by
  subst h1 h2 h3; simp only [smul_sub, smul_add, smul_smul, sub_smul, neg_smul]; abel
theorem barycentricElectricTidal_sub_lo_isBigO (m₁ m₂ eₜ u φ : ℝ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (he : |eₜ| < 1) :
    (fun ξ ↦ barycentricElectricTidal m₁ m₂
        (qkRadius (totalMass m₁ m₂) (symMassRatio m₁ m₂) eₜ ξ u)
        (qkRadialVel (symMassRatio m₁ m₂) eₜ ξ u)
        (qkAzimuthalRate (totalMass m₁ m₂) (symMassRatio m₁ m₂) eₜ ξ u) φ -
      loElectricTidal m₂ (loRadius (totalMass m₁ m₂) eₜ ξ u) φ) =O[𝓝[>] 0]
      fun ξ ↦ ξ ^ (8 / 3 : ℝ) := by
  let M := totalMass m₁ m₂; let η := symMassRatio m₁ m₂; have hM := (totalMass_pos hm₁ hm₂).ne'
  have hinv := inv_qkRadius_isBigO (η := η) hM he u; have hrd := qkRadialVel_isBigO η eₜ u
  have hrpd := qkRadius_mul_qkAzimuthalRate_isBigO (η := η) hM he u
  have h3 := (isBigO_rpow_cube 2 hinv).const_mul_left (3 * m₂)
  have h2 := isBigO_rpow_sq (2 / 3) hrpd
  have hc1 := (isBigO_rpow_mul (8 / 3) h3.neg_left ((((isBigO_rpow_sq (2 / 3) hrd).const_mul_left
    (-(3 * m₁ ^ 2 / (2 * M ^ 2)))).add (h2.const_mul_left 2)).sub (hinv.const_mul_left
      ((5 * m₁ + 6 * m₂) / 2)))).sub ((inv_qkRadius_cube_sub_lo (η := η) hM he u).const_mul_left
        (3 * m₂))
  exact (((isBigO_smul_const (stfProd (radialUnit φ) (radialUnit φ)) hc1).add (isBigO_smul_const
    (stfProd (radialUnit φ) (azimuthalUnit φ)) (isBigO_rpow_mul (8 / 3) h3 ((isBigO_rpow_mul
      (2 / 3) hrd hrpd).const_mul_left ((2 * m₁ + m₂) * m₂ / M ^ 2))))).add (isBigO_smul_const
    (stfProd (azimuthalUnit φ) (azimuthalUnit φ)) (isBigO_rpow_mul (8 / 3) h3.neg_left h2))
    ).congr_left fun _ ↦ by
    simp only [barycentricElectricTidal_apply, loElectricTidal_apply]; dsimp only [M, η]
    refine tidal_mat_eq ?_ ?_ ?_ <;> (simp only [div_eq_mul_inv, inv_pow]; ring)
theorem barycentricMagneticTidal_isBigO (m₁ m₂ eₜ u φ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (he : |eₜ| < 1) : (fun ξ ↦ barycentricMagneticTidal m₂
      (qkRadius (totalMass m₁ m₂) (symMassRatio m₁ m₂) eₜ ξ u)
      (qkAzimuthalRate (totalMass m₁ m₂) (symMassRatio m₁ m₂) eₜ ξ u) φ) =O[𝓝[>] 0]
      fun ξ ↦ ξ ^ (7 / 3 : ℝ) := by
  let η := symMassRatio m₁ m₂; have hM := (totalMass_pos hm₁ hm₂).ne'
  exact (isBigO_smul_const (symProd orbitalNormal (radialUnit φ)) ((isBigO_rpow_mul (7 / 3)
    (isBigO_rpow_cube 2 (inv_qkRadius_isBigO (η := η) hM he u))
    (qkRadius_mul_qkAzimuthalRate_isBigO (η := η) hM he u)).const_mul_left (6 * m₂)).neg_left
    ).congr_left fun _ ↦ by
    rw [barycentricMagneticTidal_apply]; congr 1; simp only [div_eq_mul_inv, inv_pow]; ring
/-- Radial-to-azimuthal dimensionless frequency ratio `ξ / ξ_ϕ`. -/
noncomputable def radialToAzimuthalFreqRatio (η eₜ ξϕ : ℝ) : ℝ :=
  1 - 3 * ξϕ ^ (2 / 3 : ℝ) / (1 - eₜ ^ 2) -
    (18 - 28 * η + (51 - 26 * η) * eₜ ^ 2) * ξϕ ^ (4 / 3 : ℝ) / (4 * (1 - eₜ ^ 2) ^ 2)
theorem radialToAzimuthalFreqRatio_def : radialToAzimuthalFreqRatio = fun η eₜ ξϕ ↦
    1 - 3 * ξϕ ^ (2 / 3 : ℝ) / (1 - eₜ ^ 2) - (18 - 28 * η + (51 - 26 * η) * eₜ ^ 2) *
      ξϕ ^ (4 / 3 : ℝ) / (4 * (1 - eₜ ^ 2) ^ 2) := by rfl
@[simp, grind =] theorem radialToAzimuthalFreqRatio_apply (η eₜ ξϕ : ℝ) :
    radialToAzimuthalFreqRatio η eₜ ξϕ = 1 - 3 * ξϕ ^ (2 / 3 : ℝ) / (1 - eₜ ^ 2) -
      (18 - 28 * η + (51 - 26 * η) * eₜ ^ 2) * ξϕ ^ (4 / 3 : ℝ) / (4 * (1 - eₜ ^ 2) ^ 2) := by rfl
/-- Dimensionless radial frequency `ξ = ξ_ϕ * (ξ / ξ_ϕ)` expressed in terms of `ξ_ϕ`. -/
noncomputable def radialFreqOfAzimuthal (η eₜ ξϕ : ℝ) : ℝ :=
  ξϕ * radialToAzimuthalFreqRatio η eₜ ξϕ
theorem radialFreqOfAzimuthal_def :
    radialFreqOfAzimuthal = fun η eₜ ξϕ ↦ ξϕ * radialToAzimuthalFreqRatio η eₜ ξϕ := by rfl
@[simp, grind =] theorem radialFreqOfAzimuthal_apply (η eₜ ξϕ : ℝ) :
    radialFreqOfAzimuthal η eₜ ξϕ = ξϕ * radialToAzimuthalFreqRatio η eₜ ξϕ := by rfl
theorem radialToAzimuthalFreqRatio_zero_ecc (η ξϕ : ℝ) : radialToAzimuthalFreqRatio η 0 ξϕ =
    1 - 3 * ξϕ ^ (2 / 3 : ℝ) - (18 - 28 * η) * ξϕ ^ (4 / 3 : ℝ) / 4 := by
  simp only [radialToAzimuthalFreqRatio_apply]; ring
theorem radialToAzimuthalFreqRatio_zero_ecc_lt_one {η ξϕ : ℝ} (hη : η ≤ 1 / 4) (hξ : 0 < ξϕ) :
    radialToAzimuthalFreqRatio η 0 ξϕ < 1 := by
  rw [radialToAzimuthalFreqRatio_zero_ecc]
  nlinarith [Real.rpow_pos_of_pos hξ (2 / 3 : ℝ), Real.rpow_nonneg hξ.le (4 / 3 : ℝ)]
theorem radialToAzimuthalFreqRatio_zero_ecc_lt_one_eventually (η : ℝ) :
    ∀ᶠ ξϕ in 𝓝[>] 0, radialToAzimuthalFreqRatio η 0 ξϕ < 1 := by
  have ht : Tendsto (fun ξϕ : ℝ ↦ 3 + (18 - 28 * η) * ξϕ ^ (2 / 3 : ℝ) / 4) (𝓝[>] 0) (𝓝 3) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).add ((tendsto_mul_rpow_zero _).div_const 4)
  filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds zero_lt_three)] with ξϕ hξ h
  rw [radialToAzimuthalFreqRatio_zero_ecc, show ξϕ ^ (4 / 3 : ℝ) =
    ξϕ ^ (2 / 3 : ℝ) * ξϕ ^ (2 / 3 : ℝ) by rw [← Real.rpow_add hξ]; norm_num]
  nlinarith [Real.rpow_pos_of_pos hξ (2 / 3 : ℝ)]
theorem radialToAzimuthalFreqRatio_zero_ecc_ne_one_eventually (η : ℝ) :
    ∀ᶠ ξϕ in 𝓝[>] 0, radialToAzimuthalFreqRatio η 0 ξϕ ≠ 1 :=
  (radialToAzimuthalFreqRatio_zero_ecc_lt_one_eventually η).mono fun _ h ↦ h.ne
theorem radialToAzimuthalFreqRatio_tendsto_one (η eₜ : ℝ) :
    Tendsto (radialToAzimuthalFreqRatio η eₜ) (𝓝[>] 0) (𝓝 1) := by
  simpa [radialToAzimuthalFreqRatio_def] using (tendsto_const_nhds.sub ((tendsto_mul_rpow_zero
    3).div_const (1 - eₜ ^ 2))).sub (((tendsto_rpow_pos (by norm_num : (0 : ℝ) < 4 / 3)).const_mul
      _).div_const _)

/-! ### Black-hole frame transformation -/
/-- Three-dimensional Levi-Civita permutation symbol `ε_{abc}` with `ε_{012} = 1`. -/
def leviCivita3 (a b c : Fin 3) : ℝ := match a, b, c with
  | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1 | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1 | _, _, _ => 0
theorem leviCivita3_def : leviCivita3 = fun a b c ↦ match a, b, c with
  | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1 | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1 | _, _, _ => 0 := by rfl
@[simp, grind =] theorem leviCivita3_apply (a b c : Fin 3) :
    leviCivita3 a b c = match a, b, c with
  | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1 | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1 | _, _, _ => 0 := by rfl
/-- Black-hole proper time coordinate `t̄ = t - A`. -/
def bhFrameTime (t A : ℝ) : ℝ := t - A
theorem bhFrameTime_def : bhFrameTime = fun t A ↦ t - A := by rfl
@[simp, grind =] theorem bhFrameTime_apply (t A : ℝ) : bhFrameTime t A = t - A := by rfl
/-- Black-hole frame precession matrix `𝒩_{ab}(R) = δ_{ab} - ε_{abc} R^c`. -/
def bhFrameRotationMatrix (R : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ (if a = b then 1 else 0) - ∑ c : Fin 3, leviCivita3 a b c * R c
theorem bhFrameRotationMatrix_def : bhFrameRotationMatrix = fun R ↦ Matrix.of fun a b ↦
    (if a = b then 1 else 0) - ∑ c : Fin 3, leviCivita3 a b c * R c := by rfl
@[simp, grind =] theorem bhFrameRotationMatrix_apply (R : EuclideanSpace ℝ (Fin 3))
    (a b : Fin 3) : bhFrameRotationMatrix R a b =
      (if a = b then 1 else 0) - ∑ c : Fin 3, leviCivita3 a b c * R c := by rfl
theorem bhFrameRotationMatrix_mulVec_orbital (rz φ : ℝ) :
    (bhFrameRotationMatrix (rz • orbitalNormal)) *ᵥ
      (EuclideanSpace.equiv (Fin 3) ℝ (radialUnit φ)) =
      EuclideanSpace.equiv (Fin 3) ℝ (radialUnit φ + rz • azimuthalUnit φ) := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, mul_comm, add_comm]
/-- Rank-2 tidal tensor transformation `T̄_{ab} = 𝒩_a{}^c 𝒩_b{}^d T_{cd} = (N T Nᵀ)_{ab}`. -/
def bhFrameTransformTensor (N T : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  N * T * Nᵀ
theorem bhFrameTransformTensor_def : bhFrameTransformTensor = fun N T ↦ N * T * Nᵀ := by rfl
@[simp, grind =] theorem bhFrameTransformTensor_apply (N T : Matrix (Fin 3) (Fin 3) ℝ) :
    bhFrameTransformTensor N T = N * T * Nᵀ := by rfl
theorem bhFrameTransformTensor_apply_sum (N T : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) :
    bhFrameTransformTensor N T a b = ∑ c : Fin 3, ∑ d : Fin 3, N a c * N b d * T c d := by
  simp only [bhFrameTransformTensor_apply, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three]
  ring
theorem bhFrameTransformTensor_isSymm (N : Matrix (Fin 3) (Fin 3) ℝ)
    {T : Matrix (Fin 3) (Fin 3) ℝ} (hT : T.IsSymm) : (bhFrameTransformTensor N T).IsSymm := by
  simp [bhFrameTransformTensor_apply, IsSymm, transpose_mul, hT.eq, Matrix.mul_assoc]
theorem bhFrameTransformTensor_trace_of_orth {N T : Matrix (Fin 3) (Fin 3) ℝ}
    (hN : Nᵀ * N = 1) : (bhFrameTransformTensor N T).trace = T.trace := by
  rw [bhFrameTransformTensor_apply, trace_mul_cycle, hN, Matrix.one_mul]
/-- Black-hole clock shift rate `Ȧ = m₂^2 / (2 m^2) [ṙ^2 + (r φ̇)^2] + m₂ / r`. -/
noncomputable def bhFrameClockShiftRate (m₁ m₂ r rdot phidot : ℝ) : ℝ :=
  m₂ ^ 2 / (2 * (m₁ + m₂) ^ 2) * (rdot ^ 2 + (r * phidot) ^ 2) + m₂ / r
theorem bhFrameClockShiftRate_def : bhFrameClockShiftRate = fun m₁ m₂ r rdot phidot ↦
    m₂ ^ 2 / (2 * (m₁ + m₂) ^ 2) * (rdot ^ 2 + (r * phidot) ^ 2) + m₂ / r := by rfl
@[simp, grind =] theorem bhFrameClockShiftRate_apply (m₁ m₂ r rdot phidot : ℝ) :
    bhFrameClockShiftRate m₁ m₂ r rdot phidot =
      m₂ ^ 2 / (2 * (m₁ + m₂) ^ 2) * (rdot ^ 2 + (r * phidot) ^ 2) + m₂ / r := by rfl
/-- Black-hole frame precession frequency `Ω = m₂ / (2 r^2) * (4 m₁ + 3 m₂) / m * (r φ̇)`. -/
noncomputable def bhFramePrecessionFreq (m₁ m₂ r phidot : ℝ) : ℝ :=
  m₂ / (2 * r ^ 2) * ((4 * m₁ + 3 * m₂) / (m₁ + m₂)) * (r * phidot)
theorem bhFramePrecessionFreq_def : bhFramePrecessionFreq = fun m₁ m₂ r phidot ↦
    m₂ / (2 * r ^ 2) * ((4 * m₁ + 3 * m₂) / (m₁ + m₂)) * (r * phidot) := by rfl
@[simp, grind =] theorem bhFramePrecessionFreq_apply (m₁ m₂ r phidot : ℝ) :
    bhFramePrecessionFreq m₁ m₂ r phidot =
      m₂ / (2 * r ^ 2) * ((4 * m₁ + 3 * m₂) / (m₁ + m₂)) * (r * phidot) := by rfl
/-- Rate of change of the precession vector `Ṙ = -Ω l`. -/
noncomputable def bhFramePrecessionVecRate (m₁ m₂ r phidot : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  -(bhFramePrecessionFreq m₁ m₂ r phidot) • orbitalNormal
theorem bhFramePrecessionVecRate_def : bhFramePrecessionVecRate = fun m₁ m₂ r phidot ↦
    -(bhFramePrecessionFreq m₁ m₂ r phidot) • orbitalNormal := by rfl
@[simp, grind =] theorem bhFramePrecessionVecRate_apply (m₁ m₂ r phidot : ℝ) :
    bhFramePrecessionVecRate m₁ m₂ r phidot =
      -(bhFramePrecessionFreq m₁ m₂ r phidot) • orbitalNormal := by rfl
/-- Black-hole frame azimuthal angular velocity `dφ̄ / dt̄ = (φ̇ - Ω) / (1 - Ȧ)`. -/
noncomputable def bhFrameAzimuthalRate (phidot Omega Adot : ℝ) : ℝ :=
  (phidot - Omega) / (1 - Adot)
theorem bhFrameAzimuthalRate_def :
    bhFrameAzimuthalRate = fun phidot Omega Adot ↦ (phidot - Omega) / (1 - Adot) := by rfl
@[simp, grind =] theorem bhFrameAzimuthalRate_apply (phidot Omega Adot : ℝ) :
    bhFrameAzimuthalRate phidot Omega Adot = (phidot - Omega) / (1 - Adot) := by rfl
theorem bhFrameClockShiftRate_isBigO (m₁ m₂ eₜ u : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (he : |eₜ| < 1) : (fun ξ ↦ bhFrameClockShiftRate m₁ m₂
      (qkRadius (totalMass m₁ m₂) (symMassRatio m₁ m₂) eₜ ξ u)
      (qkRadialVel (symMassRatio m₁ m₂) eₜ ξ u)
      (qkAzimuthalRate (totalMass m₁ m₂) (symMassRatio m₁ m₂) eₜ ξ u)) =O[𝓝[>] 0]
    fun ξ ↦ ξ ^ (2 / 3 : ℝ) := by
  let η := symMassRatio m₁ m₂; have hM := (totalMass_pos hm₁ hm₂).ne'
  exact ((((isBigO_rpow_sq (2 / 3) (qkRadialVel_isBigO η eₜ u)).add (isBigO_rpow_sq (2 / 3)
    (qkRadius_mul_qkAzimuthalRate_isBigO (η := η) hM he u))).const_mul_left
    (m₂ ^ 2 / (2 * (m₁ + m₂) ^ 2))).add ((inv_qkRadius_isBigO (η := η) hM he u).const_mul_left
      m₂)).congr_left fun _ ↦ by simp only [bhFrameClockShiftRate_apply, div_eq_mul_inv, η]
theorem bhFramePrecessionFreq_isBigO (m₁ m₂ eₜ u : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (he : |eₜ| < 1) : (fun ξ ↦ bhFramePrecessionFreq m₁ m₂
      (qkRadius (totalMass m₁ m₂) (symMassRatio m₁ m₂) eₜ ξ u)
      (qkAzimuthalRate (totalMass m₁ m₂) (symMassRatio m₁ m₂) eₜ ξ u)) =O[𝓝[>] 0]
    fun ξ ↦ ξ ^ (5 / 3 : ℝ) := by
  let η := symMassRatio m₁ m₂; have hM := (totalMass_pos hm₁ hm₂).ne'
  exact ((isBigO_rpow_mul (5 / 3) (isBigO_rpow_sq (4 / 3) (inv_qkRadius_isBigO (η := η) hM he u))
    (qkRadius_mul_qkAzimuthalRate_isBigO (η := η) hM he u)).const_mul_left
    (m₂ / 2 * ((4 * m₁ + 3 * m₂) / (m₁ + m₂)))).congr_left fun _ ↦ by
      simp only [bhFramePrecessionFreq_apply, η]; ring
theorem bhFrameAzimuthalRate_sub_lo_isBigO (m₁ m₂ eₜ u : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (he : |eₜ| < 1) : (fun ξ ↦ bhFrameAzimuthalRate
      (qkAzimuthalRate (totalMass m₁ m₂) (symMassRatio m₁ m₂) eₜ ξ u)
      (bhFramePrecessionFreq m₁ m₂ (qkRadius (totalMass m₁ m₂) (symMassRatio m₁ m₂) eₜ ξ u)
        (qkAzimuthalRate (totalMass m₁ m₂) (symMassRatio m₁ m₂) eₜ ξ u))
      (bhFrameClockShiftRate m₁ m₂ (qkRadius (totalMass m₁ m₂) (symMassRatio m₁ m₂) eₜ ξ u)
        (qkRadialVel (symMassRatio m₁ m₂) eₜ ξ u)
        (qkAzimuthalRate (totalMass m₁ m₂) (symMassRatio m₁ m₂) eₜ ξ u)) -
      loAzimuthalRate (totalMass m₁ m₂) eₜ ξ u) =O[𝓝[>] 0] fun ξ ↦ ξ ^ (5 / 3 : ℝ) := by
  let M := totalMass m₁ m₂; let η := symMassRatio m₁ m₂
  let Adot ξ := bhFrameClockShiftRate m₁ m₂ (qkRadius M η eₜ ξ u) (qkRadialVel η eₜ ξ u)
    (qkAzimuthalRate M η eₜ ξ u)
  have hAdot := bhFrameClockShiftRate_isBigO m₁ m₂ eₜ u hm₁ hm₂ he
  have hsub : Tendsto (fun ξ ↦ 1 - Adot ξ) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (hAdot.trans_tendsto (tendsto_rpow_pos (by norm_num : (0 : ℝ) < 2 / 3)))
  have hinv : (fun ξ ↦ (1 - Adot ξ)⁻¹) =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ) :=
    Asymptotics.isBigO_const_of_tendsto (by simpa using hsub.inv₀ one_ne_zero) one_ne_zero
  refine ((((qkAzimuthalRate_sub_lo_isBigO M η eₜ u).sub (bhFramePrecessionFreq_isBigO m₁ m₂
    eₜ u hm₁ hm₂ he)).add (isBigO_rpow_mul (5 / 3) (loAzimuthalRate_isBigO M eₜ u) hAdot)).mul
    hinv).congr_right (fun _ ↦ mul_one _) |>.congr' ((hsub.eventually_ne one_ne_zero).mono
      fun ξ h1 ↦ by
        dsimp only [Adot, M, η] at h1 ⊢; simp only [bhFrameAzimuthalRate_apply]; field_simp [h1]
        ring) .rfl
end Papers.arxiv_2305_03771
end
