module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Takata, Aoto Takahashi, "Note on
   the summational invariant and corresponding local Maxwellian for the Enskog equation",
   arXiv:2312.03183, https://arxiv.org/abs/2312.03183, DOI: https://doi.org/10.3934/krm.2023040.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Three-Dimensional Kinematics, Hard-Sphere Collisions, and Spherical Integrals

This module provides the canonical three-dimensional Euclidean vector calculus, hard-sphere
binary collision kinematics, and spherical surface-measure integration identities underlying
Shigeru Takata and Aoto Takahashi, *Note on the summational invariant and corresponding local
Maxwellian for the Enskog equation* (`arXiv:2312.03183`, `Note20231128.tex`, Sections 2–5).

## Main declarations

* `Vec3`: canonical three-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)`.
* `eX`, `eY`, `eZ`: standard orthonormal basis vectors of `Vec3`.
* `crossVec`: three-dimensional cross product on `Vec3` with antisymmetry, cyclic scalar triple
  product, vector triple product (`crossVec_crossVec`), and rotational rigidity lemmas.
* `heaviside`, `mul_heaviside_add_mul_heaviside_neg`: Heaviside step function $\theta(x)$ and exact
  complementarity $x\theta(x) + x\theta(-x) = x$.
* `relVel`, `relVelAlpha`, `postVel`, `postVelStar`: binary hard-sphere collision velocities
  $\bm{V} = \bm{\xi}_* - \bm{\xi}$, $V_\alpha = \bm{V} \cdot \bm{\alpha}$,
  $\bm{\xi}' = \bm{\xi} + V_\alpha \bm{\alpha}$, $\bm{\xi}_*' = \bm{\xi}_* - V_\alpha \bm{\alpha}$.
* `postVel_add_postVelStar`, `norm_sq_postVel_add_norm_sq_postVelStar`,
  `angular_momentum_conservation`: exact momentum, kinetic energy, and spatial angular momentum
  conservation laws (`\eqref{eq:constraints}`).
* `sphereMeasure`, `sphereMeasure_univ_real`: spherical surface measure $d\Omega(\bm{\alpha})$ on
  the unit sphere $S^2 \subset \mathbb{R}^3$ with total area $4\pi$.
* `integral_sphereMeasure_linearIsometryEquiv`, `integral_sphereMeasure_neg`,
  `integral_sphereMeasure_id`, `integral_sphereMeasure_inner_sq`: invariance of spherical
  surface integrals under orthogonal transformations, vanishing of the mean unit vector
  $\int_{S^2} \bm{\alpha}\,d\Omega(\bm{\alpha}) = \bm{0}$, and isotropy of the second moment
  $\int_{S^2} (\bm{\alpha} \cdot \bm{e})^2\,d\Omega(\bm{\alpha}) = 4\pi/3$.
* `setIntegral_sphereMeasure_pos_of_isOpen`: strict positivity of integrals of positive functions
  over nonempty open subsets of $S^2$.

## Source correspondence

* `Note20231128.tex` (`arXiv:2312.03183`):
  - `\label{eq:2.1}`–`\label{eq:2.5}` (lines 208–226): `heaviside`, `relVel`, `relVelAlpha`,
    `postVel`, `postVelStar`, `sphereMeasure`.
  - `\label{eq:constraints}` (`\label{eq:momentum}`,
    lines 320–327): `postVel_add_postVelStar`, `norm_sq_postVel_add_norm_sq_postVelStar`,
    `angular_momentum_conservation`.
  - `\label{eq:RHS}`, `\label{eq:last}` (lines 450–579):
    `mul_heaviside_add_mul_heaviside_neg`, `integral_sphereMeasure_neg`,
    `integral_sphereMeasure_id`, `crossVec_crossVec`.
  - `\label{sec:ND}` (lines 960–964): `integral_sphereMeasure_inner_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2312_03183

/-- Canonical three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-! ### Standard basis and cross product on `Vec3` -/

/-- First standard basis vector $\bm{e}_x = (1, 0, 0)$. -/
def eX : Vec3 := WithLp.toLp 2 ![1, 0, 0]

/-- Second standard basis vector $\bm{e}_y = (0, 1, 0)$. -/
def eY : Vec3 := WithLp.toLp 2 ![0, 1, 0]

/-- Third standard basis vector $\bm{e}_z = (0, 0, 1)$. -/
def eZ : Vec3 := WithLp.toLp 2 ![0, 0, 1]

@[simp] theorem eX_zero : eX 0 = 1 := by rfl
@[simp] theorem eX_one : eX 1 = 0 := by rfl
@[simp] theorem eX_two : eX 2 = 0 := by rfl

@[simp] theorem eY_zero : eY 0 = 0 := by rfl
@[simp] theorem eY_one : eY 1 = 1 := by rfl
@[simp] theorem eY_two : eY 2 = 0 := by rfl

@[simp] theorem eZ_zero : eZ 0 = 0 := by rfl
@[simp] theorem eZ_one : eZ 1 = 0 := by rfl
@[simp] theorem eZ_two : eZ 2 = 1 := by rfl

/-- Three-dimensional Euclidean cross product $\bm{a} \times \bm{b}$ on `Vec3`. -/
def crossVec (a b : Vec3) : Vec3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp a) (WithLp.ofLp b))

/-- Definitional unfolding of `crossVec`. -/
theorem crossVec_def (a b : Vec3) :
    crossVec a b = WithLp.toLp 2 (crossProduct (WithLp.ofLp a) (WithLp.ofLp b)) := by rfl

@[simp] theorem crossVec_apply_zero (a b : Vec3) :
    crossVec a b 0 = a 1 * b 2 - a 2 * b 1 := by rfl

@[simp] theorem crossVec_apply_one (a b : Vec3) :
    crossVec a b 1 = a 2 * b 0 - a 0 * b 2 := by rfl

@[simp] theorem crossVec_apply_two (a b : Vec3) :
    crossVec a b 2 = a 0 * b 1 - a 1 * b 0 := by rfl

theorem vec3_ext {a b : Vec3} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  ext i
  fin_cases i <;> assumption

theorem inner_vec3_eq (a b : Vec3) :
    ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem norm_sq_vec3_eq (a : Vec3) :
    ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec3_eq]
  ring

@[simp] theorem norm_eX : ‖eX‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_vec3_eq]
  simp

@[simp] theorem norm_eY : ‖eY‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_vec3_eq]
  simp

@[simp] theorem norm_eZ : ‖eZ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_vec3_eq]
  simp

@[simp] theorem crossVec_anticomm (a b : Vec3) : -crossVec a b = crossVec b a := by
  apply vec3_ext <;> simp <;> ring

@[simp] theorem crossVec_self (a : Vec3) : crossVec a a = 0 := by
  apply vec3_ext <;> simp <;> ring

@[simp] theorem crossVec_zero_left (a : Vec3) : crossVec 0 a = 0 := by
  apply vec3_ext <;> simp

@[simp] theorem crossVec_zero_right (a : Vec3) : crossVec a 0 = 0 := by
  apply vec3_ext <;> simp

theorem crossVec_add_left (a b c : Vec3) :
    crossVec (a + b) c = crossVec a c + crossVec b c := by
  apply vec3_ext <;> simp <;> ring

theorem crossVec_add_right (a b c : Vec3) :
    crossVec a (b + c) = crossVec a b + crossVec a c := by
  apply vec3_ext <;> simp <;> ring

theorem crossVec_sub_left (a b c : Vec3) :
    crossVec (a - b) c = crossVec a c - crossVec b c := by
  apply vec3_ext <;> simp <;> ring

theorem crossVec_sub_right (a b c : Vec3) :
    crossVec a (b - c) = crossVec a b - crossVec a c := by
  apply vec3_ext <;> simp <;> ring

theorem crossVec_smul_left (r : ℝ) (a b : Vec3) :
    crossVec (r • a) b = r • crossVec a b := by
  apply vec3_ext <;> simp <;> ring

theorem crossVec_smul_right (r : ℝ) (a b : Vec3) :
    crossVec a (r • b) = r • crossVec a b := by
  apply vec3_ext <;> simp <;> ring

@[simp] theorem inner_self_crossVec (a b : Vec3) : ⟪a, crossVec a b⟫ = 0 := by
  simp only [inner_vec3_eq, crossVec_apply_zero, crossVec_apply_one, crossVec_apply_two]
  ring

@[simp] theorem inner_crossVec_self (a b : Vec3) : ⟪b, crossVec a b⟫ = 0 := by
  simp only [inner_vec3_eq, crossVec_apply_zero, crossVec_apply_one, crossVec_apply_two]
  ring

theorem inner_crossVec_permutation (a b c : Vec3) :
    ⟪a, crossVec b c⟫ = ⟪b, crossVec c a⟫ := by
  simp only [inner_vec3_eq, crossVec_apply_zero, crossVec_apply_one, crossVec_apply_two]
  ring

/-- Vector triple product identity (BAC--CAB):
$\bm{a} \times (\bm{b} \times \bm{c}) =
(\bm{a} \cdot \bm{c})\bm{b} - (\bm{a} \cdot \bm{b})\bm{c}$. -/
theorem crossVec_crossVec (a b c : Vec3) :
    crossVec a (crossVec b c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c := by
  apply vec3_ext <;>
    simp only [crossVec_apply_zero, crossVec_apply_one, crossVec_apply_two, inner_vec3_eq,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- Lagrange's identity
$\|\bm{a} \times \bm{b}\|^2 = \|\bm{a}\|^2 \|\bm{b}\|^2 - (\bm{a}\cdot\bm{b})^2$. -/
theorem norm_sq_crossVec (a b : Vec3) :
    ‖crossVec a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  simp only [norm_sq_vec3_eq, inner_vec3_eq, crossVec_apply_zero, crossVec_apply_one,
    crossVec_apply_two]
  ring

/-- If $\bm{X} \times \frac{d\bm{\omega}}{dt} +
\bm{\omega} \times (\bm{\omega} \times \bm{X}) = \bm{0}$
for all $\bm{X} \in \mathbb{R}^3$, then $\bm{\omega} = \bm{0}$. -/
theorem eq_zero_of_forall_crossVec_add_double_crossVec_eq_zero {ω dω : Vec3}
    (h : ∀ X : Vec3, crossVec X dω + crossVec ω (crossVec ω X) = 0) :
    ω = 0 := by
  have hcross : ∀ X : Vec3, crossVec ω X = 0 := by
    intro X
    have h0 := congrArg (fun Y ↦ ⟪X, Y⟫) (h X)
    rw [inner_add_right, inner_self_crossVec, zero_add, inner_zero_right,
      crossVec_crossVec, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm X ω] at h0
    simp only [← sq] at h0
    have hnorm : ‖crossVec ω X‖ ^ 2 = 0 := by
      rw [norm_sq_crossVec, real_inner_comm X ω]
      linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  apply vec3_ext
  · have h1 := congrArg (fun Y : Vec3 ↦ Y 2) (hcross eY)
    simpa [crossVec_apply_two] using h1
  · have h2 := congrArg (fun Y : Vec3 ↦ Y 0) (hcross eZ)
    simpa [crossVec_apply_zero] using h2
  · have h0 := congrArg (fun Y : Vec3 ↦ Y 1) (hcross eX)
    simpa [crossVec_apply_one] using h0

/-! ### Heaviside step function and binary hard-sphere collision kinematics -/

/-- Heaviside step function $\theta(x) = 1$ for $x \ge 0$ and $\theta(x) = 0$ for $x < 0$. -/
def heaviside (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else 0

/-- Definitional unfolding of `heaviside`. -/
theorem heaviside_def (x : ℝ) : heaviside x = if 0 ≤ x then 1 else 0 := by rfl

theorem heaviside_nonneg (x : ℝ) : 0 ≤ heaviside x := by
  rw [heaviside_def]
  split_ifs <;> norm_num

theorem heaviside_le_one (x : ℝ) : heaviside x ≤ 1 := by
  rw [heaviside_def]
  split_ifs <;> norm_num

/-- Exact complementarity $x \theta(x) + x \theta(-x) = x$ for all $x \in \mathbb{R}$ (including
$x = 0$). -/
theorem mul_heaviside_add_mul_heaviside_neg (x : ℝ) :
    x * heaviside x + x * heaviside (-x) = x := by
  rw [heaviside_def, heaviside_def]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : ¬ (0 ≤ x) := not_le.mpr hx
    have h2 : 0 ≤ -x := neg_nonneg.mpr hx.le
    simp [h1, h2]
  · simp
  · have h1 : 0 ≤ x := hx.le
    have h2 : ¬ (0 ≤ -x) := not_le.mpr (neg_lt_zero.mpr hx)
    simp [h1, h2]

/-- Relative velocity $\bm{V} = \bm{\xi}_* - \bm{\xi}$. -/
def relVel (ξ ξ_star : Vec3) : Vec3 :=
  ξ_star - ξ

/-- Normal component $V_\alpha = (\bm{\xi}_* - \bm{\xi}) \cdot \bm{\alpha}$ along unit vector
$\bm{\alpha}$. -/
def relVelAlpha (α ξ ξ_star : Vec3) : ℝ :=
  ⟪relVel ξ ξ_star, α⟫

/-- Post-collisional velocity $\bm{\xi}' = \bm{\xi} + V_\alpha \bm{\alpha}$. -/
def postVel (α ξ ξ_star : Vec3) : Vec3 :=
  ξ + relVelAlpha α ξ ξ_star • α

/-- Post-collisional partner velocity $\bm{\xi}_*' = \bm{\xi}_* - V_\alpha \bm{\alpha}$. -/
def postVelStar (α ξ ξ_star : Vec3) : Vec3 :=
  ξ_star - relVelAlpha α ξ ξ_star • α

theorem relVel_def (ξ ξ_star : Vec3) : relVel ξ ξ_star = ξ_star - ξ := by rfl

theorem relVelAlpha_def (α ξ ξ_star : Vec3) :
    relVelAlpha α ξ ξ_star = ⟪ξ_star - ξ, α⟫ := by rfl

theorem postVel_def (α ξ ξ_star : Vec3) :
    postVel α ξ ξ_star = ξ + ⟪ξ_star - ξ, α⟫ • α := by rfl

theorem postVelStar_def (α ξ ξ_star : Vec3) :
    postVelStar α ξ ξ_star = ξ_star - ⟪ξ_star - ξ, α⟫ • α := by rfl

@[simp] theorem relVelAlpha_neg (α ξ ξ_star : Vec3) :
    relVelAlpha (-α) ξ ξ_star = -relVelAlpha α ξ ξ_star := by
  simp [relVelAlpha_def, inner_neg_right]

@[simp] theorem postVel_neg (α ξ ξ_star : Vec3) :
    postVel (-α) ξ ξ_star = postVel α ξ ξ_star := by
  simp [postVel_def, inner_neg_right, neg_smul, smul_neg]

@[simp] theorem postVelStar_neg (α ξ ξ_star : Vec3) :
    postVelStar (-α) ξ ξ_star = postVelStar α ξ ξ_star := by
  simp [postVelStar_def, inner_neg_right, neg_smul, smul_neg]

/-- Momentum conservation `\eqref{eq:momentum}`:
$\bm{\xi}' + \bm{\xi}_*' = \bm{\xi} + \bm{\xi}_*$. -/
theorem postVel_add_postVelStar (α ξ ξ_star : Vec3) :
    postVel α ξ ξ_star + postVelStar α ξ ξ_star = ξ + ξ_star := by
  rw [postVel_def, postVelStar_def]
  abel

/-- Normal relative velocity reversal under binary hard-sphere collision. -/
theorem relVelAlpha_postVel {α : Vec3} (hα : ‖α‖ = 1) (ξ ξ_star : Vec3) :
    relVelAlpha α (postVel α ξ ξ_star) (postVelStar α ξ ξ_star) = -relVelAlpha α ξ ξ_star := by
  rw [relVelAlpha_def, postVel_def, postVelStar_def]
  have hα2 : ⟪α, α⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hα, one_pow]
  have hsub : (ξ_star - ⟪ξ_star - ξ, α⟫ • α) - (ξ + ⟪ξ_star - ξ, α⟫ • α) =
      (ξ_star - ξ) - (2 * ⟪ξ_star - ξ, α⟫) • α := by
    rw [mul_smul, two_smul]
    abel
  rw [hsub, inner_sub_left, inner_smul_left, hα2, relVelAlpha_def]
  simp only [conj_trivial, mul_one]
  ring

/-- Binary hard-sphere collision is an involution on $(\bm{\xi}, \bm{\xi}_*)$. -/
theorem postVel_invol {α : Vec3} (hα : ‖α‖ = 1) (ξ ξ_star : Vec3) :
    postVel α (postVel α ξ ξ_star) (postVelStar α ξ ξ_star) = ξ ∧
    postVelStar α (postVel α ξ ξ_star) (postVelStar α ξ ξ_star) = ξ_star := by
  constructor
  · change postVel α ξ ξ_star +
        relVelAlpha α (postVel α ξ ξ_star) (postVelStar α ξ ξ_star) • α = ξ
    rw [relVelAlpha_postVel hα, postVel, neg_smul, add_neg_cancel_right]
  · change postVelStar α ξ ξ_star -
        relVelAlpha α (postVel α ξ ξ_star) (postVelStar α ξ ξ_star) • α = ξ_star
    rw [relVelAlpha_postVel hα, postVelStar, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Kinetic energy conservation `\eqref{eq:energy}`:
$\|\bm{\xi}'\|^2 + \|\bm{\xi}_*'\|^2 = \|\bm{\xi}\|^2 + \|\bm{\xi}_*\|^2$. -/
theorem norm_sq_postVel_add_norm_sq_postVelStar {α : Vec3} (hα : ‖α‖ = 1) (ξ ξ_star : Vec3) :
    ‖postVel α ξ ξ_star‖ ^ 2 + ‖postVelStar α ξ ξ_star‖ ^ 2 = ‖ξ‖ ^ 2 + ‖ξ_star‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    postVel_def, postVelStar_def]
  have hα2 : ⟪α, α⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hα, one_pow]
  have h1 : ⟪ξ + ⟪ξ_star - ξ, α⟫ • α, ξ + ⟪ξ_star - ξ, α⟫ • α⟫ =
      ⟪ξ, ξ⟫ + 2 * ⟪ξ_star - ξ, α⟫ * ⟪ξ, α⟫ + ⟪ξ_star - ξ, α⟫ ^ 2 := by
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hα2, real_inner_comm α ξ]
    simp only [conj_trivial]
    ring
  have h2 : ⟪ξ_star - ⟪ξ_star - ξ, α⟫ • α, ξ_star - ⟪ξ_star - ξ, α⟫ • α⟫ =
      ⟪ξ_star, ξ_star⟫ - 2 * ⟪ξ_star - ξ, α⟫ * ⟪ξ_star, α⟫ + ⟪ξ_star - ξ, α⟫ ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hα2, real_inner_comm α ξ_star]
    simp only [conj_trivial]
    ring
  rw [h1, h2, inner_sub_left]
  ring

/-- Spatial angular momentum conservation `\eqref{eq:angle}` for hard spheres at contact
$\bm{X}$ and $\bm{X} - \sigma \bm{\alpha}$:
$\bm{X} \times \bm{\xi}' + (\bm{X} - \sigma \bm{\alpha}) \times \bm{\xi}_*' =
\bm{X} \times \bm{\xi} + (\bm{X} - \sigma \bm{\alpha}) \times \bm{\xi}_*$. -/
theorem angular_momentum_conservation (σ : ℝ) (X α ξ ξ_star : Vec3) :
    crossVec X (postVel α ξ ξ_star) + crossVec (X - σ • α) (postVelStar α ξ ξ_star) =
      crossVec X ξ + crossVec (X - σ • α) ξ_star := by
  simp only [postVel_def, postVelStar_def, crossVec_add_right, crossVec_sub_right,
    crossVec_smul_right, crossVec_sub_left, crossVec_smul_left, crossVec_self,
    smul_zero, sub_zero]
  abel

/-- Footnote 1 of Section 3 (`Note20231128.tex`, line 319): under momentum conservation
$\bm{\xi} + \bm{\xi}_* = \bm{\xi}' + \bm{\xi}_*'$, the angular momentum constraint vector
$(\bm{X} \times \bm{\xi} + (\bm{X} - \sigma\bm{\alpha}) \times \bm{\xi}_*) -
(\bm{X} \times \bm{\xi}' + (\bm{X} - \sigma\bm{\alpha}) \times \bm{\xi}_*')$ equals
$-\sigma (\bm{\alpha} \times (\bm{\xi}_* - \bm{\xi}_*'))$ and is identically orthogonal to
$\bm{\alpha}$, leaving at most two independent scalar equations. -/
theorem angular_momentum_defect_eq_and_orth {ξ ξ_star ξ' ξ'_star : Vec3}
    (hmom : ξ + ξ_star = ξ' + ξ'_star) (σ : ℝ) (X α : Vec3) :
    (crossVec X ξ + crossVec (X - σ • α) ξ_star) -
        (crossVec X ξ' + crossVec (X - σ • α) ξ'_star) =
      -(σ • crossVec α (ξ_star - ξ'_star)) ∧
    ⟪α, (crossVec X ξ + crossVec (X - σ • α) ξ_star) -
      (crossVec X ξ' + crossVec (X - σ • α) ξ'_star)⟫ = 0 := by
  have hξ : ξ - ξ' = -(ξ_star - ξ'_star) := by
    ext i
    have hi := congrArg (fun v : Vec3 ↦ v i) hmom
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply] at hi ⊢
    linarith
  have heq : (crossVec X ξ + crossVec (X - σ • α) ξ_star) -
      (crossVec X ξ' + crossVec (X - σ • α) ξ'_star) =
      -(σ • crossVec α (ξ_star - ξ'_star)) := by
    calc (crossVec X ξ + crossVec (X - σ • α) ξ_star) -
            (crossVec X ξ' + crossVec (X - σ • α) ξ'_star)
        = crossVec X (ξ - ξ') + crossVec (X - σ • α) (ξ_star - ξ'_star) := by
          simp only [crossVec_sub_right]
          abel
      _ = -(σ • crossVec α (ξ_star - ξ'_star)) := by
          rw [hξ, crossVec_sub_left, crossVec_smul_left]
          apply vec3_ext <;> simp <;> ring
  refine ⟨heq, ?_⟩
  rw [heq, inner_neg_right, inner_smul_right, inner_self_crossVec, mul_zero, neg_zero]

theorem heaviside_of_nonneg {x : ℝ} (hx : 0 ≤ x) : heaviside x = 1 := by
  simp [heaviside_def, hx]

theorem heaviside_of_neg {x : ℝ} (hx : x < 0) : heaviside x = 0 := by
  simp [heaviside_def, not_le.mpr hx]

/-! ### Spherical surface measure $d\Omega(\bm{\alpha})$ on $S^2$ -/

/-- Spherical surface measure $d\Omega(\bm{\alpha})$ on the unit sphere
$S^2 \subset \mathbb{R}^3$. -/
def sphereMeasure : Measure (Metric.sphere (0 : Vec3) 1) :=
  (volume : Measure Vec3).toSphere

instance : IsFiniteMeasure sphereMeasure := by
  unfold sphereMeasure
  infer_instance

instance : sphereMeasure.IsOpenPosMeasure := by
  unfold sphereMeasure
  infer_instance

/-- Total surface area of the unit sphere $S^2 \subset \mathbb{R}^3$ is $4\pi$. -/
theorem sphereMeasure_univ_real :
    sphereMeasure.real Set.univ = 4 * Real.pi := by
  rw [measureReal_def, sphereMeasure, TauCeti.toSphere_volume_apply_univ]
  have hdim : Module.finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
  rw [hdim]
  norm_num only
  have hgamma : Real.Gamma ((3 : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
    have h1 : (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [hgamma]
  have hpi_nonneg : 0 ≤ Real.pi := Real.pi_pos.le
  have hpow : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    have h1 : (3 : ℝ) / 2 = (1 : ℝ) + (1 : ℝ) / 2 := by norm_num
    rw [h1, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hpow]
  have hval : 2 * (Real.pi * Real.sqrt Real.pi) / (Real.sqrt Real.pi / 2) = 4 * Real.pi := by
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsqrt_ne]
    ring
  rw [hval, ENNReal.toReal_ofReal (by positivity)]

/-- Restriction of a linear isometry equivalence `T : Vec3 ≃ₗᵢ[ℝ] Vec3` to the unit sphere
$S^2 \subset \mathbb{R}^3$. -/
def sphereIso (T : Vec3 ≃ₗᵢ[ℝ] Vec3) :
    Metric.sphere (0 : Vec3) 1 ≃ᵐ Metric.sphere (0 : Vec3) 1 where
  toEquiv :=
    { toFun := fun α ↦ ⟨T α.1, by
        rw [mem_sphere_zero_iff_norm, T.norm_map, mem_sphere_zero_iff_norm.mp α.2]⟩
      invFun := fun α ↦ ⟨T.symm α.1, by
        rw [mem_sphere_zero_iff_norm, T.symm.norm_map, mem_sphere_zero_iff_norm.mp α.2]⟩
      left_inv := fun α ↦ Subtype.ext (T.symm_apply_apply α.1)
      right_inv := fun α ↦ Subtype.ext (T.apply_symm_apply α.1) }
  measurable_toFun :=
    (T.continuous.comp continuous_subtype_val).measurable.subtype_mk
  measurable_invFun :=
    (T.symm.continuous.comp continuous_subtype_val).measurable.subtype_mk

@[simp] theorem sphereIso_apply (T : Vec3 ≃ₗᵢ[ℝ] Vec3) (α : Metric.sphere (0 : Vec3) 1) :
    (sphereIso T α : Vec3) = T α.1 := by rfl

/-- Any linear isometry equivalence on `Vec3` preserves the spherical surface measure
`sphereMeasure`. -/
theorem measurePreserving_sphereIso (T : Vec3 ≃ₗᵢ[ℝ] Vec3) :
    MeasurePreserving (sphereIso T) sphereMeasure sphereMeasure := by
  refine ⟨(sphereIso T).measurable, ?_⟩
  ext s hs
  rw [(sphereIso T).measurableEmbedding.map_apply, sphereMeasure,
    Measure.toSphere_apply' _ ((sphereIso T).measurableSet_preimage.mpr hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have himg : (↑) '' (sphereIso T ⁻¹' s) = T.symm '' ((↑) '' s) := by
    ext x
    simp only [mem_image, mem_preimage, Subtype.exists, mem_sphere_zero_iff_norm,
      exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨hx, hxs⟩
      refine ⟨T x, ⟨?_, hxs⟩, T.symm_apply_apply x⟩
      rwa [T.norm_map]
    · rintro ⟨y, ⟨hy, hys⟩, rfl⟩
      have hy' : ‖T.symm y‖ = 1 := by rwa [T.symm.norm_map]
      refine ⟨hy', ?_⟩
      convert hys using 1
      exact Subtype.ext (T.apply_symm_apply y)
  have hcone : (Ioo (0 : ℝ) 1) • (T.symm '' ((↑) '' s)) =
      T.symm '' ((Ioo (0 : ℝ) 1) • ((↑) '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨r • y, ⟨r, hr, y, hy, rfl⟩, map_smul T.symm r y⟩
    · rintro ⟨_, ⟨r, hr, y, hy, rfl⟩, rfl⟩
      exact ⟨r, hr, T.symm y, ⟨y, hy, rfl⟩, (map_smul T.symm r y).symm⟩
  rw [himg, hcone]
  exact ((T.symm.measurePreserving).measure_preimage_emb
    T.symm.toHomeomorph.measurableEmbedding _).symm.trans
    (by rw [Set.preimage_image_eq _ T.symm.injective])

/-- Orthogonal invariance of spherical surface integrals:
$\int_{S^2} F(T \bm{\alpha})\,d\Omega(\bm{\alpha}) =
\int_{S^2} F(\bm{\alpha})\,d\Omega(\bm{\alpha})$
for every linear isometry equivalence $T : \mathbb{R}^3 \simeq_{\mathrm{li}} \mathbb{R}^3$. -/
theorem integral_sphereMeasure_linearIsometryEquiv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : Vec3 ≃ₗᵢ[ℝ] Vec3) (f : Vec3 → F) :
    ∫ α : Metric.sphere (0 : Vec3) 1, f (T α.1) ∂sphereMeasure =
      ∫ α : Metric.sphere (0 : Vec3) 1, f α.1 ∂sphereMeasure := by
  have hmp := measurePreserving_sphereIso T
  simpa [Function.comp_def, sphereIso_apply] using
    hmp.integral_comp' (fun α : Metric.sphere (0 : Vec3) 1 ↦ f α.1)

private def negVec3 : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toLinearEquiv :=
    { toFun := fun x ↦ -x
      map_add' := neg_add
      map_smul' := fun r x ↦ (smul_neg r x).symm
      invFun := fun x ↦ -x
      left_inv := neg_neg
      right_inv := neg_neg }
  norm_map' := norm_neg

/-- Antipodal invariance of spherical surface integrals:
$\int_{S^2} f(-\bm{\alpha})\,d\Omega(\bm{\alpha}) =
\int_{S^2} f(\bm{\alpha})\,d\Omega(\bm{\alpha})$. -/
theorem integral_sphereMeasure_neg {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Vec3 → F) :
    ∫ α : Metric.sphere (0 : Vec3) 1, f (-α.1) ∂sphereMeasure =
      ∫ α : Metric.sphere (0 : Vec3) 1, f α.1 ∂sphereMeasure := by
  simpa [negVec3] using integral_sphereMeasure_linearIsometryEquiv negVec3 f

/-- Mean direction on the unit sphere vanishes:
$\int_{S^2} \bm{\alpha}\,d\Omega(\bm{\alpha}) = \bm{0}$. -/
theorem integral_sphereMeasure_id :
    ∫ α : Metric.sphere (0 : Vec3) 1, (α.1 : Vec3) ∂sphereMeasure = 0 := by
  have h1 : ∫ α : Metric.sphere (0 : Vec3) 1, -(α.1 : Vec3) ∂sphereMeasure =
      ∫ α : Metric.sphere (0 : Vec3) 1, (α.1 : Vec3) ∂sphereMeasure :=
    integral_sphereMeasure_neg (fun x : Vec3 ↦ x)
  rw [integral_neg] at h1
  have h2 : (2 : ℝ) • ∫ α : Metric.sphere (0 : Vec3) 1, (α.1 : Vec3) ∂sphereMeasure = 0 := by
    rw [two_smul]
    nth_rw 1 [← h1]
    rw [neg_add_cancel]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private def permCoord (σ : Equiv.Perm (Fin 3)) : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x (σ i))
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun r x ↦ by ext i; simp
      invFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x (σ.symm i))
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun x ↦ by ext i; simp }
  norm_map' := fun x ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vec3_eq, norm_sq_vec3_eq]
    have hsum : ∑ i : Fin 3, (x (σ i)) ^ 2 = ∑ i : Fin 3, (x i) ^ 2 :=
      Equiv.sum_comp σ (fun i ↦ (x i) ^ 2)
    simp only [Fin.sum_univ_three] at hsum
    exact hsum

private def reflectCoord (j : Fin 3) : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ if i = j then -x i else x i)
      map_add' := fun x y ↦ by ext i; dsimp; split_ifs <;> ring
      map_smul' := fun r x ↦ by ext i; dsimp; split_ifs <;> ring
      invFun := fun x ↦ WithLp.toLp 2 (fun i ↦ if i = j then -x i else x i)
      left_inv := fun x ↦ by ext i; dsimp; split_ifs <;> simp
      right_inv := fun x ↦ by ext i; dsimp; split_ifs <;> simp }
  norm_map' := fun x ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vec3_eq, norm_sq_vec3_eq]
    fin_cases j <;> simp

private lemma integral_sphereMeasure_coord_sq (i : Fin 3) :
    ∫ α : Metric.sphere (0 : Vec3) 1, (α.1 i) ^ 2 ∂sphereMeasure = 4 * Real.pi / 3 := by
  have hint : ∀ k : Fin 3, Integrable (fun α : Metric.sphere (0 : Vec3) 1 ↦ (α.1 k) ^ 2)
      sphereMeasure := fun k ↦
    (by fun_prop : Continuous (fun α : Metric.sphere (0 : Vec3) 1 ↦ (α.1 k) ^ 2)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint01 : Integrable (fun α : Metric.sphere (0 : Vec3) 1 ↦ (α.1 0) ^ 2 + (α.1 1) ^ 2)
      sphereMeasure := (hint 0).add (hint 1)
  have heq : ∀ j k : Fin 3,
      ∫ α : Metric.sphere (0 : Vec3) 1, (α.1 j) ^ 2 ∂sphereMeasure =
        ∫ α : Metric.sphere (0 : Vec3) 1, (α.1 k) ^ 2 ∂sphereMeasure := by
    intro j k
    simpa [permCoord] using
      (integral_sphereMeasure_linearIsometryEquiv (permCoord (Equiv.swap j k))
        (fun x : Vec3 ↦ (x j) ^ 2)).symm
  have hsum : (∫ α : Metric.sphere (0 : Vec3) 1, (α.1 0) ^ 2 ∂sphereMeasure) +
      (∫ α : Metric.sphere (0 : Vec3) 1, (α.1 1) ^ 2 ∂sphereMeasure) +
      (∫ α : Metric.sphere (0 : Vec3) 1, (α.1 2) ^ 2 ∂sphereMeasure) = 4 * Real.pi := by
    rw [← integral_add (hint 0) (hint 1), ← integral_add hint01 (hint 2)]
    have hone : (fun α : Metric.sphere (0 : Vec3) 1 ↦ (α.1 0) ^ 2 + (α.1 1) ^ 2 + (α.1 2) ^ 2) =
        fun _ ↦ (1 : ℝ) := by
      ext α
      rw [← norm_sq_vec3_eq, mem_sphere_zero_iff_norm.mp α.2, one_pow]
    rw [hone, integral_const, smul_eq_mul, mul_one, sphereMeasure_univ_real]
  have h01 := heq 0 1
  have h02 := heq 0 2
  have h12 := heq 1 2
  fin_cases i <;> dsimp <;> linarith

private lemma integral_sphereMeasure_coord_mul {j k : Fin 3} (hjk : j ≠ k) :
    ∫ α : Metric.sphere (0 : Vec3) 1, (α.1 j) * (α.1 k) ∂sphereMeasure = 0 := by
  have h1 := integral_sphereMeasure_linearIsometryEquiv (reflectCoord j)
    (fun x : Vec3 ↦ x j * x k)
  have hfun : (fun α : Metric.sphere (0 : Vec3) 1 ↦
      (reflectCoord j α.1) j * (reflectCoord j α.1) k) =
      fun α ↦ -(α.1 j * α.1 k) := by
    ext α
    simp [reflectCoord, hjk.symm]
  rw [hfun, integral_neg] at h1
  exact eq_zero_of_neg_eq h1

/-- Isotropic second moment of a unit vector on $S^2$:
$\int_{S^2} (\bm{\alpha} \cdot \bm{e})^2\,d\Omega(\bm{\alpha}) = \frac{4\pi}{3}$ for any unit
vector $\bm{e} \in \mathbb{R}^3$. -/
theorem integral_sphereMeasure_inner_sq {e : Vec3} (he : ‖e‖ = 1) :
    ∫ α : Metric.sphere (0 : Vec3) 1, ⟪(α.1 : Vec3), e⟫ ^ 2 ∂sphereMeasure = 4 * Real.pi / 3 := by
  have hint_sq : ∀ i : Fin 3,
      Integrable (fun α : Metric.sphere (0 : Vec3) 1 ↦ (e i) ^ 2 * (α.1 i) ^ 2) sphereMeasure :=
    fun i ↦
      (by fun_prop : Continuous (fun α : Metric.sphere (0 : Vec3) 1 ↦ (e i) ^ 2 * (α.1 i) ^ 2)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_mul : ∀ j k : Fin 3,
      Integrable (fun α : Metric.sphere (0 : Vec3) 1 ↦ 2 * (e j * e k) * (α.1 j * α.1 k))
        sphereMeasure := fun j k ↦
    (by fun_prop :
      Continuous (fun α : Metric.sphere (0 : Vec3) 1 ↦ 2 * (e j * e k) * (α.1 j * α.1 k))
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_sq01 : Integrable (fun α : Metric.sphere (0 : Vec3) 1 ↦
      (e 0) ^ 2 * (α.1 0) ^ 2 + (e 1) ^ 2 * (α.1 1) ^ 2) sphereMeasure :=
    (hint_sq 0).add (hint_sq 1)
  have hint_sq012 : Integrable (fun α : Metric.sphere (0 : Vec3) 1 ↦
      (e 0) ^ 2 * (α.1 0) ^ 2 + (e 1) ^ 2 * (α.1 1) ^ 2 + (e 2) ^ 2 * (α.1 2) ^ 2)
      sphereMeasure := hint_sq01.add (hint_sq 2)
  have hint_mul01 : Integrable (fun α : Metric.sphere (0 : Vec3) 1 ↦
      2 * (e 0 * e 1) * (α.1 0 * α.1 1) + 2 * (e 0 * e 2) * (α.1 0 * α.1 2)) sphereMeasure :=
    (hint_mul 0 1).add (hint_mul 0 2)
  have hint_mul012 : Integrable (fun α : Metric.sphere (0 : Vec3) 1 ↦
      2 * (e 0 * e 1) * (α.1 0 * α.1 1) + 2 * (e 0 * e 2) * (α.1 0 * α.1 2) +
        2 * (e 1 * e 2) * (α.1 1 * α.1 2)) sphereMeasure :=
    hint_mul01.add (hint_mul 1 2)
  have hexp : (fun α : Metric.sphere (0 : Vec3) 1 ↦ ⟪(α.1 : Vec3), e⟫ ^ 2) =
      fun α ↦
        ((e 0) ^ 2 * (α.1 0) ^ 2 + (e 1) ^ 2 * (α.1 1) ^ 2 + (e 2) ^ 2 * (α.1 2) ^ 2) +
        (2 * (e 0 * e 1) * (α.1 0 * α.1 1) + 2 * (e 0 * e 2) * (α.1 0 * α.1 2) +
          2 * (e 1 * e 2) * (α.1 1 * α.1 2)) := by
    ext α
    rw [inner_vec3_eq]
    ring
  rw [hexp, integral_add hint_sq012 hint_mul012,
    integral_add hint_sq01 (hint_sq 2), integral_add (hint_sq 0) (hint_sq 1),
    integral_add hint_mul01 (hint_mul 1 2), integral_add (hint_mul 0 1) (hint_mul 0 2),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sphereMeasure_coord_sq 0, integral_sphereMeasure_coord_sq 1,
    integral_sphereMeasure_coord_sq 2,
    integral_sphereMeasure_coord_mul (by decide : (0 : Fin 3) ≠ 1),
    integral_sphereMeasure_coord_mul (by decide : (0 : Fin 3) ≠ 2),
    integral_sphereMeasure_coord_mul (by decide : (1 : Fin 3) ≠ 2)]
  have he2 : (e 0) ^ 2 + (e 1) ^ 2 + (e 2) ^ 2 = 1 := by
    rw [← norm_sq_vec3_eq, he, one_pow]
  calc ((e 0) ^ 2 * (4 * Real.pi / 3) + (e 1) ^ 2 * (4 * Real.pi / 3) +
        (e 2) ^ 2 * (4 * Real.pi / 3)) + (2 * (e 0 * e 1) * 0 + 2 * (e 0 * e 2) * 0 +
        2 * (e 1 * e 2) * 0)
      = ((e 0) ^ 2 + (e 1) ^ 2 + (e 2) ^ 2) * (4 * Real.pi / 3) := by ring
    _ = 4 * Real.pi / 3 := by rw [he2, one_mul]

/-- Strict positivity of spherical surface integrals of strictly positive integrable functions
over nonempty open spherical caps. -/
theorem setIntegral_sphereMeasure_pos_of_isOpen {U : Set (Metric.sphere (0 : Vec3) 1)}
    (hUo : IsOpen U) (hUne : U.Nonempty) {f : Metric.sphere (0 : Vec3) 1 → ℝ}
    (hf_int : IntegrableOn f U sphereMeasure) (hf_pos : ∀ α ∈ U, 0 < f α) :
    0 < ∫ α in U, f α ∂sphereMeasure := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem hUo.measurableSet fun α hα ↦ (hf_pos α hα).le) hf_int]
  have hsub : U ⊆ Function.support f ∩ U := fun α hα ↦ ⟨(hf_pos α hα).ne', hα⟩
  exact lt_of_lt_of_le (hUo.measure_pos sphereMeasure hUne) (measure_mono hsub)

end Papers.arxiv_2312_03183
