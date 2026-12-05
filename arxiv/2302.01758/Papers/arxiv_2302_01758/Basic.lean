module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. J. Gutierrez Guillen, E. Aldo Arroyo, P.
   Mardesic, D. Sugny, "Signatures of physical constraints in rotating rigid bodies",
   arXiv:2302.01758 (v1), https://arxiv.org/abs/2302.01758v1, DOI:
   https://doi.org/10.1088/1751-8121/acded5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Physical Constraints, Geometric Constants, and Euler Equations for Asymmetric Rigid Bodies

This module formalizes Sections 2 and 3 of G. J. Gutierrez Guillen, E. Aldo Arroyo, P. Mardesic,
and D. Sugny, *Signatures of physical constraints in rotating rigid bodies* (`arXiv:2302.01758v1`):

* Principal moments of inertia `RigidBodyMoments` satisfying `0 < Iz < Iy < Ix`, the triangle
  inequalities, and the physical rigid-body condition `IsPhysical` (`Iy + Iz ≥ Ix`).
* Dimensionless asymmetry parameters `paramA = Iy / Iz - 1 > 0` and `paramB = 1 - Iy / Ix ∈ (0, 1)`,
  together with the inverse reconstruction from `(Ix, a, b)`.
* The two geometric constants `geometricConstI` ($\mathcal{I}(a,b) = \frac{1-b}{\sqrt{b(a+b)}}$)
  and `geometricConstJ` ($\mathcal{J}(a,b) = \frac{a+1}{\sqrt{a(a+b)}} - 1$), and the equivalence
  `isPhysical_iff_one_le_geometricConstI` ($I_y + I_z \ge I_x \iff \mathcal{I}(a,b) \ge 1$).
* Body-frame angular momentum `(J_x, J_y, J_z)`, rotational energy $H$, separatrix parameter
  $c = 2 I_y H - 1 = a - \sin^2\theta\,(a + b\cos^2\psi) \in [-b, a]$, conservation of $H$ and $c$
  along solutions of the Euler angle ODEs, and the reduced $(\psi, \theta)$ differential equations
  with respect to $\phi$.

## Main declarations

* `Papers.arxiv_2302_01758.RigidBodyMoments`: principal moments of inertia `0 < Iz < Iy < Ix`.
* `Papers.arxiv_2302_01758.RigidBodyMoments.IsPhysical`: physicality condition `Iy + Iz ≥ Ix`.
* `Papers.arxiv_2302_01758.geometricConstI`, `Papers.arxiv_2302_01758.geometricConstJ`:
  the geometric constants $\mathcal{I}(a,b)$ and $\mathcal{J}(a,b)$.
* `Papers.arxiv_2302_01758.RigidBodyMoments.isPhysical_iff_one_le_geometricConstI`:
  characterization of physical moments of inertia via $\mathcal{I}(a,b) \ge 1$.
* `Papers.arxiv_2302_01758.separatrixParam_eq_sub_sin_sq`: energy-parameter identity
  $c = a - \sin^2\theta\,(a + b\cos^2\psi)$.
* `Papers.arxiv_2302_01758.hasDerivAt_hamiltonian_zero`,
  `Papers.arxiv_2302_01758.hasDerivAt_psi_div_phi`,
  `Papers.arxiv_2302_01758.hasDerivAt_theta_div_phi`: energy conservation and reduced phase-space
  equations.

## Source correspondence

* `file_01_02_23.tex` (`arXiv:2302.01758v1`):
  - Section 2, Eqs. (1)–(5): `RigidBodyMoments`, `IsPhysical`,
    `geometricConstI`, `geometricConstJ`, `isPhysical_iff_one_le_geometricConstI`.
  - Section 3, Eqs. (6)–(9) and Section 4 Eqs. (15)–(16):
    `bodyAngularMomentum`, `rotationalEnergy`, `separatrixParam`, `separatrixParam_eq_sub_sin_sq`,
    `hasDerivAt_hamiltonian_zero`, `hasDerivAt_psi_div_phi`, `hasDerivAt_theta_div_phi`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_01758

open Real

/-! ### Principal moments of inertia and asymmetry parameters -/

/-- Principal moments of inertia `(Ix, Iy, Iz)` of an asymmetric rigid body ordered by
`0 < Iz < Iy < Ix`. -/
@[ext]
structure RigidBodyMoments where
  /-- Principal moment of inertia about the body `x`-axis. -/
  Ix : ℝ
  /-- Principal moment of inertia about the body `y`-axis. -/
  Iy : ℝ
  /-- Principal moment of inertia about the body `z`-axis. -/
  Iz : ℝ
  /-- Positivity of the smallest principal moment of inertia `Iz`. -/
  hz_pos : 0 < Iz
  /-- Strict ordering `Iz < Iy`. -/
  hzy : Iz < Iy
  /-- Strict ordering `Iy < Ix`. -/
  hyx : Iy < Ix

namespace RigidBodyMoments

/-- Positivity of `Iy`. -/
theorem hy_pos (I : RigidBodyMoments) : 0 < I.Iy := I.hz_pos.trans I.hzy

/-- Positivity of `Ix`. -/
theorem hx_pos (I : RigidBodyMoments) : 0 < I.Ix := I.hy_pos.trans I.hyx

/-- An asymmetric rigid body with `0 < Iz < Iy < Ix` is *physical* if `Iy + Iz ≥ Ix`. -/
def IsPhysical (I : RigidBodyMoments) : Prop := I.Ix ≤ I.Iy + I.Iz

/-- Under `0 < Iz < Iy < Ix`, the single inequality `Iy + Iz ≥ Ix` is equivalent to all three
triangle inequalities `I_i + I_j ≥ I_k` for distinct axes. -/
theorem isPhysical_iff_all_triangle (I : RigidBodyMoments) :
    I.IsPhysical ↔ I.Ix ≤ I.Iy + I.Iz ∧ I.Iy ≤ I.Ix + I.Iz ∧ I.Iz ≤ I.Ix + I.Iy := by
  have hx := I.hx_pos
  have hy := I.hy_pos
  have hz := I.hz_pos
  have hzy := I.hzy
  have hyx := I.hyx
  exact ⟨fun h ↦ ⟨h, by linarith, by linarith⟩, fun h ↦ h.1⟩

/-- The first asymmetry parameter `a = Iy / Iz - 1`. -/
noncomputable def paramA (I : RigidBodyMoments) : ℝ := I.Iy / I.Iz - 1

/-- The second asymmetry parameter `b = 1 - Iy / Ix`. -/
noncomputable def paramB (I : RigidBodyMoments) : ℝ := 1 - I.Iy / I.Ix

/-- For any asymmetric rigid body with `0 < Iz < Iy < Ix`, `paramA > 0`. -/
theorem paramA_pos (I : RigidBodyMoments) : 0 < I.paramA := by
  unfold paramA
  rw [sub_pos, one_lt_div I.hz_pos]
  exact I.hzy

/-- For any asymmetric rigid body with `0 < Iz < Iy < Ix`, `paramB > 0`. -/
theorem paramB_pos (I : RigidBodyMoments) : 0 < I.paramB := by
  unfold paramB
  rw [sub_pos, div_lt_one I.hx_pos]
  exact I.hyx

/-- For any asymmetric rigid body with `0 < Iz < Iy < Ix`, `paramB < 1`. -/
theorem paramB_lt_one (I : RigidBodyMoments) : I.paramB < 1 := by
  unfold paramB
  have : 0 < I.Iy / I.Ix := div_pos I.hy_pos I.hx_pos
  linarith

/-- Expressing `Iy` in terms of `Ix` and `b`: `Iy = (1 - b) * Ix`. -/
theorem iy_eq (I : RigidBodyMoments) : I.Iy = (1 - I.paramB) * I.Ix := by
  unfold paramB
  have hx : I.Ix ≠ 0 := I.hx_pos.ne'
  field_simp
  ring

/-- Expressing `Iz` in terms of `Ix`, `a`, and `b`: `Iz = ((1 - b) / (1 + a)) * Ix`. -/
theorem iz_eq (I : RigidBodyMoments) :
    I.Iz = ((1 - I.paramB) / (1 + I.paramA)) * I.Ix := by
  have hy : (1 - I.paramB) * I.Ix = I.Iy := I.iy_eq.symm
  have h1a : 1 + I.paramA = I.Iy / I.Iz := by unfold paramA; ring
  have hy0 : I.Iy ≠ 0 := I.hy_pos.ne'
  have hz0 : I.Iz ≠ 0 := I.hz_pos.ne'
  rw [h1a, div_mul_eq_mul_div, hy, div_div_eq_mul_div, mul_div_cancel_left₀ _ hy0]

/-- Reconstruction of principal moments of inertia from `Ix > 0`, `a > 0`, and `b ∈ (0, 1)`. -/
noncomputable def ofParams {Ix a b : ℝ} (hIx : 0 < Ix) (ha : 0 < a)
    (hb0 : 0 < b) (hb1 : b < 1) : RigidBodyMoments where
  Ix := Ix
  Iy := (1 - b) * Ix
  Iz := ((1 - b) / (1 + a)) * Ix
  hz_pos := by positivity
  hzy := by
    have h1 : (1 - b) / (1 + a) < 1 - b := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    nlinarith
  hyx := by nlinarith

@[simp]
theorem paramA_ofParams {Ix a b : ℝ} (hIx : 0 < Ix) (ha : 0 < a)
    (hb0 : 0 < b) (hb1 : b < 1) :
    (ofParams hIx ha hb0 hb1).paramA = a := by
  unfold paramA ofParams
  dsimp only
  have h1 : (1 - b) * Ix ≠ 0 := by positivity
  have h2 : 1 + a ≠ 0 := by linarith
  have h3 : Ix ≠ 0 := hIx.ne'
  field_simp
  ring

@[simp]
theorem paramB_ofParams {Ix a b : ℝ} (hIx : 0 < Ix) (ha : 0 < a)
    (hb0 : 0 < b) (hb1 : b < 1) :
    (ofParams hIx ha hb0 hb1).paramB = b := by
  unfold paramB ofParams
  dsimp only
  have h3 : Ix ≠ 0 := hIx.ne'
  field_simp
  ring

end RigidBodyMoments

/-! ### Geometric constants $\mathcal{I}(a,b)$ and $\mathcal{J}(a,b)$ -/

/-- The first geometric constant $\mathcal{I}(a,b) = \frac{1 - b}{\sqrt{b(a + b)}}$. -/
noncomputable def geometricConstI (a b : ℝ) : ℝ :=
  (1 - b) / √(b * (a + b))

/-- The second geometric constant $\mathcal{J}(a,b) = \frac{a + 1}{\sqrt{a(a + b)}} - 1$. -/
noncomputable def geometricConstJ (a b : ℝ) : ℝ :=
  (a + 1) / √(a * (a + b)) - 1

theorem geometricConstI_def (a b : ℝ) :
    geometricConstI a b = (1 - b) / √(b * (a + b)) := rfl

theorem geometricConstJ_def (a b : ℝ) :
    geometricConstJ a b = (a + 1) / √(a * (a + b)) - 1 := rfl

/-- Positivity of $\mathcal{I}(a,b)$ for $(a, b) \in (0, \infty) \times (0, 1)$. -/
theorem geometricConstI_pos {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    0 < geometricConstI a b := by
  rw [geometricConstI_def]
  positivity

/-- Positivity of $\mathcal{J}(a,b)$ for $(a, b) \in (0, \infty) \times (0, 1)$. -/
theorem geometricConstJ_pos {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    0 < geometricConstJ a b := by
  rw [geometricConstJ_def, sub_pos, one_lt_div (by positivity), Real.sqrt_lt' (by linarith)]
  nlinarith

/-- Characterization of $\mathcal{I}(a,b) \ge 1$ in terms of $2b + ab \le 1$ on
$(0, \infty) \times (0, 1)$. -/
theorem one_le_geometricConstI_iff {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    1 ≤ geometricConstI a b ↔ 2 * b + a * b ≤ 1 := by
  rw [geometricConstI_def, one_le_div (by positivity), Real.sqrt_le_left (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- Strict inequality $\mathcal{I}(a,b) > 1 \iff 2b + ab < 1$ on $(0, \infty) \times (0, 1)$. -/
theorem one_lt_geometricConstI_iff {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    1 < geometricConstI a b ↔ 2 * b + a * b < 1 := by
  rw [geometricConstI_def, one_lt_div (by positivity), Real.sqrt_lt' (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- **Proposition 1**: An asymmetric rigid body with `0 < Iz < Iy < Ix` is
physical (`Iy + Iz ≥ Ix`) if and only if $\mathcal{I}(a,b) \ge 1$. -/
theorem RigidBodyMoments.isPhysical_iff_one_le_geometricConstI (I : RigidBodyMoments) :
    I.IsPhysical ↔ 1 ≤ geometricConstI I.paramA I.paramB := by
  rw [one_le_geometricConstI_iff I.paramA_pos I.paramB_pos I.paramB_lt_one, IsPhysical]
  have hx := I.hx_pos
  have ha := I.paramA_pos
  have hIy := I.iy_eq
  have hIz := I.iz_eq
  set a := I.paramA
  set b := I.paramB
  have ha1 : 0 < 1 + a := by linarith
  have hsub : I.Iy + I.Iz - I.Ix = ((1 - 2 * b - a * b) / (1 + a)) * I.Ix := by
    rw [hIy, hIz]
    field_simp
    ring
  constructor
  · intro h
    have hnonneg : 0 ≤ ((1 - 2 * b - a * b) / (1 + a)) * I.Ix := by linarith
    have hdiv : 0 ≤ (1 - 2 * b - a * b) / (1 + a) := nonneg_of_mul_nonneg_left hnonneg hx
    rw [div_nonneg_iff] at hdiv
    rcases hdiv with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  · intro h
    have hnum : 0 ≤ 1 - 2 * b - a * b := by linarith
    have hnonneg : 0 ≤ ((1 - 2 * b - a * b) / (1 + a)) * I.Ix := by positivity
    linarith

/-! ### Benchmark instances (physical and non-physical rigid bodies) -/

/-- Physical rigid-body benchmark from the paper (`a = 12.65`, `b = 0.0629`, `I ≈ 1.046 > 1`). -/
noncomputable def physicalBenchmark : RigidBodyMoments :=
  RigidBodyMoments.ofParams (Ix := 1) (a := 12.65) (b := 0.0629)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem physicalBenchmark_isPhysical : physicalBenchmark.IsPhysical := by
  rw [RigidBodyMoments.isPhysical_iff_one_le_geometricConstI, physicalBenchmark,
    RigidBodyMoments.paramA_ofParams, RigidBodyMoments.paramB_ofParams,
    one_le_geometricConstI_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Non-physical rigid-body benchmark from the paper (`a = 18.27`, `b = 0.0629`,
`I ≈ 0.872 < 1`). -/
noncomputable def nonPhysicalBenchmark : RigidBodyMoments :=
  RigidBodyMoments.ofParams (Ix := 1) (a := 18.27) (b := 0.0629)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem nonPhysicalBenchmark_not_isPhysical : ¬ nonPhysicalBenchmark.IsPhysical := by
  rw [RigidBodyMoments.isPhysical_iff_one_le_geometricConstI, nonPhysicalBenchmark,
    RigidBodyMoments.paramA_ofParams, RigidBodyMoments.paramB_ofParams,
    one_le_geometricConstI_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-! ### Euler angle parametrization, energy integral, and reduced phase-space equations -/

/-- Body-frame angular momentum vector `(J_x, J_y, J_z)` of unit norm parametrized by Euler angles
`(θ, ψ)`. -/
noncomputable def bodyAngularMomentum (θ ψ : ℝ) : ℝ × ℝ × ℝ :=
  (-sin θ * cos ψ, sin θ * sin ψ, cos θ)

/-- The body-frame angular momentum has unit Euclidean norm squared: `J_x² + J_y² + J_z² = 1`. -/
theorem bodyAngularMomentum_norm_sq (θ ψ : ℝ) :
    let J := bodyAngularMomentum θ ψ
    J.1 ^ 2 + J.2.1 ^ 2 + J.2.2 ^ 2 = 1 := by
  dsimp only [bodyAngularMomentum]
  calc (-sin θ * cos ψ) ^ 2 + (sin θ * sin ψ) ^ 2 + cos θ ^ 2
      = sin θ ^ 2 * (cos ψ ^ 2 + sin ψ ^ 2) + cos θ ^ 2 := by ring
    _ = sin θ ^ 2 * 1 + cos θ ^ 2 := by rw [cos_sq_add_sin_sq]
    _ = 1 := by rw [mul_one, sin_sq_add_cos_sq]

/-- Rotational kinetic energy $H = \frac{J_x^2}{2I_x} + \frac{J_y^2}{2I_y} + \frac{J_z^2}{2I_z}$
for unit total angular momentum. -/
noncomputable def rotationalEnergy (I : RigidBodyMoments) (θ ψ : ℝ) : ℝ :=
  let J := bodyAngularMomentum θ ψ
  J.1 ^ 2 / (2 * I.Ix) + J.2.1 ^ 2 / (2 * I.Iy) + J.2.2 ^ 2 / (2 * I.Iz)

/-- Separatrix energy parameter $c = 2 I_y H - 1$. -/
noncomputable def separatrixParam (I : RigidBodyMoments) (θ ψ : ℝ) : ℝ :=
  2 * I.Iy * rotationalEnergy I θ ψ - 1

/-- **Equation (7)**: The separatrix parameter $c = 2 I_y H - 1$ satisfies
$c = a - \sin^2\theta\,(a + b\cos^2\psi)$. -/
theorem separatrixParam_eq_sub_sin_sq (I : RigidBodyMoments) (θ ψ : ℝ) :
    separatrixParam I θ ψ =
      I.paramA - sin θ ^ 2 * (I.paramA + I.paramB * cos ψ ^ 2) := by
  unfold separatrixParam rotationalEnergy bodyAngularMomentum
    RigidBodyMoments.paramA RigidBodyMoments.paramB
  dsimp only
  have hx : I.Ix ≠ 0 := I.hx_pos.ne'
  have hy : I.Iy ≠ 0 := I.hy_pos.ne'
  have hz : I.Iz ≠ 0 := I.hz_pos.ne'
  have h1 : sin ψ ^ 2 = 1 - cos ψ ^ 2 := by linarith [sin_sq_add_cos_sq ψ]
  have h2 : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  have h3 : (sin θ * sin ψ) ^ 2 = sin θ ^ 2 * (1 - cos ψ ^ 2) := by
    rw [mul_pow, h1]
  rw [h3, h2]
  field_simp
  ring

/-- Global energy bounds `-b ≤ c ≤ a` for the separatrix parameter. -/
theorem separatrixParam_mem_Icc (I : RigidBodyMoments) (θ ψ : ℝ) :
    separatrixParam I θ ψ ∈ Set.Icc (-I.paramB) I.paramA := by
  rw [separatrixParam_eq_sub_sin_sq]
  have ha := I.paramA_pos
  have hb := I.paramB_pos
  have hs0 : 0 ≤ sin θ ^ 2 := sq_nonneg _
  have hs1 : sin θ ^ 2 ≤ 1 := sin_sq_le_one θ
  have hc0 : 0 ≤ cos ψ ^ 2 := sq_nonneg _
  have hc1 : cos ψ ^ 2 ≤ 1 := cos_sq_le_one ψ
  have hab : 0 ≤ I.paramA + I.paramB * cos ψ ^ 2 := by positivity
  constructor
  · have h1 : sin θ ^ 2 * (I.paramA + I.paramB * cos ψ ^ 2) ≤
        1 * (I.paramA + I.paramB * 1) := by nlinarith
    linarith
  · have h2 : 0 ≤ sin θ ^ 2 * (I.paramA + I.paramB * cos ψ ^ 2) := mul_nonneg hs0 hab
    linarith

/-- Euler angle vector field in `(θ, ψ, φ)` (Eq. (6)) for `J = 1`. -/
def IsEulerAngleTrajectory (I : RigidBodyMoments) (θ ψ φ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt θ ((1 / I.Iy - 1 / I.Ix) * sin (θ t) * sin (ψ t) * cos (ψ t)) t ∧
    HasDerivAt φ (1 / I.Iy * sin (ψ t) ^ 2 + 1 / I.Ix * cos (ψ t) ^ 2) t ∧
    HasDerivAt ψ
      ((1 / I.Iz - 1 / I.Iy * sin (ψ t) ^ 2 - 1 / I.Ix * cos (ψ t) ^ 2) * cos (θ t)) t

/-- Conservation of rotational energy $H$ along any Euler-angle trajectory. -/
theorem hasDerivAt_rotationalEnergy_zero {I : RigidBodyMoments} {θ ψ φ : ℝ → ℝ}
    (htraj : IsEulerAngleTrajectory I θ ψ φ) (t : ℝ) :
    HasDerivAt (fun s ↦ rotationalEnergy I (θ s) (ψ s)) 0 t := by
  obtain ⟨hθ, _, hψ⟩ := htraj t
  have hx : I.Ix ≠ 0 := I.hx_pos.ne'
  have hy : I.Iy ≠ 0 := I.hy_pos.ne'
  have hz : I.Iz ≠ 0 := I.hz_pos.ne'
  have h1 : HasDerivAt (fun s ↦ (-sin (θ s) * cos (ψ s)) ^ 2 / (2 * I.Ix))
      ((2 * (-sin (θ t) * cos (ψ t)) *
        (-(cos (θ t) * ((1 / I.Iy - 1 / I.Ix) * sin (θ t) * sin (ψ t) * cos (ψ t))) * cos (ψ t) +
          -sin (θ t) * (-sin (ψ t) *
            ((1 / I.Iz - 1 / I.Iy * sin (ψ t) ^ 2 - 1 / I.Ix * cos (ψ t) ^ 2) * cos (θ t))))) /
        (2 * I.Ix)) t := by
    refine (((((hasDerivAt_sin (θ t)).comp t hθ).neg.mul
      ((hasDerivAt_cos (ψ t)).comp t hψ)).pow 2).div_const (2 * I.Ix)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.mul_apply, Pi.neg_apply,
      Function.comp_apply]
  have h2 : HasDerivAt (fun s ↦ (sin (θ s) * sin (ψ s)) ^ 2 / (2 * I.Iy))
      ((2 * (sin (θ t) * sin (ψ t)) *
        ((cos (θ t) * ((1 / I.Iy - 1 / I.Ix) * sin (θ t) * sin (ψ t) * cos (ψ t))) * sin (ψ t) +
          sin (θ t) * (cos (ψ t) *
            ((1 / I.Iz - 1 / I.Iy * sin (ψ t) ^ 2 - 1 / I.Ix * cos (ψ t) ^ 2) * cos (θ t))))) /
        (2 * I.Iy)) t := by
    refine (((((hasDerivAt_sin (θ t)).comp t hθ).mul
      ((hasDerivAt_sin (ψ t)).comp t hψ)).pow 2).div_const (2 * I.Iy)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.mul_apply, Function.comp_apply]
  have h3 : HasDerivAt (fun s ↦ cos (θ s) ^ 2 / (2 * I.Iz))
      ((2 * cos (θ t) *
        (-sin (θ t) * ((1 / I.Iy - 1 / I.Ix) * sin (θ t) * sin (ψ t) * cos (ψ t)))) /
        (2 * I.Iz)) t := by
    refine ((((hasDerivAt_cos (θ t)).comp t hθ).pow 2).div_const (2 * I.Iz)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Function.comp_apply]
  refine ((h1.add h2).add h3).congr_deriv ?_
  field_simp
  ring

/-- Conservation of the separatrix parameter $c = 2 I_y H - 1$ along any Euler-angle trajectory. -/
theorem hasDerivAt_separatrixParam_zero {I : RigidBodyMoments} {θ ψ φ : ℝ → ℝ}
    (htraj : IsEulerAngleTrajectory I θ ψ φ) (t : ℝ) :
    HasDerivAt (fun s ↦ separatrixParam I (θ s) (ψ s)) 0 t := by
  have h := (hasDerivAt_rotationalEnergy_zero htraj t).const_mul (2 * I.Iy) |>.sub_const 1
  simpa [separatrixParam] using h

/-- Strict positivity of `1 - b cos² ψ` for `b ∈ (0, 1)`. -/
theorem one_sub_mul_cos_sq_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (ψ : ℝ) :
    0 < 1 - b * cos ψ ^ 2 := by
  have hc0 : 0 ≤ cos ψ ^ 2 := sq_nonneg _
  have hc1 : cos ψ ^ 2 ≤ 1 := cos_sq_le_one ψ
  nlinarith

/-- **Equation (15)**: Quotient identity
$\dot{\psi} / \dot{\phi} = \frac{(a + b\cos^2\psi)\cos\theta}{1 - b\cos^2\psi}$. -/
theorem psi_dot_div_phi_dot (I : RigidBodyMoments) (θ ψ : ℝ) :
    ((1 / I.Iz - 1 / I.Iy * sin ψ ^ 2 - 1 / I.Ix * cos ψ ^ 2) * cos θ) /
      (1 / I.Iy * sin ψ ^ 2 + 1 / I.Ix * cos ψ ^ 2) =
    ((I.paramA + I.paramB * cos ψ ^ 2) * cos θ) / (1 - I.paramB * cos ψ ^ 2) := by
  have hden2 : 1 - I.paramB * cos ψ ^ 2 ≠ 0 :=
    (one_sub_mul_cos_sq_pos I.paramB_pos I.paramB_lt_one ψ).ne'
  unfold RigidBodyMoments.paramA RigidBodyMoments.paramB at hden2 ⊢
  have hx : I.Ix ≠ 0 := I.hx_pos.ne'
  have hy : I.Iy ≠ 0 := I.hy_pos.ne'
  have hz : I.Iz ≠ 0 := I.hz_pos.ne'
  have hsin : sin ψ ^ 2 = 1 - cos ψ ^ 2 := by linarith [sin_sq_add_cos_sq ψ]
  rw [hsin]
  have hden1 : 1 / I.Iy * (1 - cos ψ ^ 2) + 1 / I.Ix * cos ψ ^ 2 ≠ 0 := by
    have : 1 / I.Iy * (1 - cos ψ ^ 2) + 1 / I.Ix * cos ψ ^ 2 =
        (1 - (1 - I.Iy / I.Ix) * cos ψ ^ 2) / I.Iy := by
      field_simp; ring
    rw [this]
    exact div_ne_zero hden2 hy
  field_simp
  ring

/-- **Equation (16)**: Quotient identity
$\dot{\theta} / \dot{\phi} = \frac{b\sin\theta\sin\psi\cos\psi}{1 - b\cos^2\psi}$. -/
theorem theta_dot_div_phi_dot (I : RigidBodyMoments) (θ ψ : ℝ) :
    ((1 / I.Iy - 1 / I.Ix) * sin θ * sin ψ * cos ψ) /
      (1 / I.Iy * sin ψ ^ 2 + 1 / I.Ix * cos ψ ^ 2) =
    (I.paramB * sin θ * sin ψ * cos ψ) / (1 - I.paramB * cos ψ ^ 2) := by
  have hden2 : 1 - I.paramB * cos ψ ^ 2 ≠ 0 :=
    (one_sub_mul_cos_sq_pos I.paramB_pos I.paramB_lt_one ψ).ne'
  unfold RigidBodyMoments.paramB at hden2 ⊢
  have hx : I.Ix ≠ 0 := I.hx_pos.ne'
  have hy : I.Iy ≠ 0 := I.hy_pos.ne'
  have hsin : sin ψ ^ 2 = 1 - cos ψ ^ 2 := by linarith [sin_sq_add_cos_sq ψ]
  rw [hsin]
  have hden1 : 1 / I.Iy * (1 - cos ψ ^ 2) + 1 / I.Ix * cos ψ ^ 2 ≠ 0 := by
    have : 1 / I.Iy * (1 - cos ψ ^ 2) + 1 / I.Ix * cos ψ ^ 2 =
        (1 - (1 - I.Iy / I.Ix) * cos ψ ^ 2) / I.Iy := by
      field_simp; ring
    rw [this]
    exact div_ne_zero hden2 hy
  field_simp
  ring

/-- Expressing $\sin^2\theta$ and $\cos^2\theta$ in terms of $c = a - \sin^2\theta(a + b\cos^2\psi)$
(used in Eqs. (8)–(9) and Eq. (17)). -/
theorem sin_theta_sq_and_cos_theta_sq {a b c θ ψ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : c = a - sin θ ^ 2 * (a + b * cos ψ ^ 2)) :
    sin θ ^ 2 = (a - c) / (a + b * cos ψ ^ 2) ∧
      cos θ ^ 2 = (c + b * cos ψ ^ 2) / (a + b * cos ψ ^ 2) := by
  have hab : 0 < a + b * cos ψ ^ 2 := by positivity
  have hsin : sin θ ^ 2 = (a - c) / (a + b * cos ψ ^ 2) := by
    rw [eq_div_iff hab.ne']
    linarith
  refine ⟨hsin, ?_⟩
  have hcos : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  rw [hcos, hsin, one_sub_div hab.ne']
  ring

end Papers.arxiv_2302_01758
