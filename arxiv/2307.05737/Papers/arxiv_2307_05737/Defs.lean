module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios N. Zachos, "D'Alembert-Lagrange
   principle for point masses yields a system of weighted balancing unit vectors in the three
   dimensional Euclidean Space", arXiv:2307.05737 (v1), https://arxiv.org/abs/2307.05737v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Shared Definitions and Core Virtual-Work Balancing Principle

This module defines the shared Euclidean/inner-product-space objects for the formalization of
`arXiv:2307.05737v1`: unit direction vectors `unitVec`, point reflection `reflectPoint`, the
Lagrange-Mach pulley potential `pulleyPotential`, and the D'Alembert-Lagrange static equilibrium
conditions `IsDALEquilibrium` and `IsDirectionalWorkEquilibrium`.

## Main declarations

* `unitVec`, `unitVec_def`, `norm_unitVec`, `unitVec_swap`, `hasFDerivAt_norm_sub`:
  unit vector from `P` toward `Q`, norm/symmetry properties, and derivative of `‖· - a‖`.
* `reflectPoint`, `reflectPoint_def`: point reflection across `A₀`.
* `pulleyPotential`, `pulleyPotential_def`, `continuous_pulleyPotential`,
  `hasFDerivAt_pulleyPotential`, `fderiv_pulleyPotential`, `convexOn_pulleyPotential`:
  weighted sum of Euclidean distances, continuity, Fréchet derivative away from nodes,
  and convexity for nonnegative weights.
* `IsDALEquilibrium`, `IsDirectionalWorkEquilibrium`,
  `sum_smul_unitVec_eq_zero_of_isDALEquilibrium`, `isDALEquilibrium_iff_sum_smul_unitVec_eq_zero`:
  D'Alembert-Lagrange equilibrium implies (and away from the nodes is equivalent to) the
  weighted balancing condition `∑ i ∈ s, b i • unitVec A₀ (A i) = 0`.

## Source correspondence

* `main.tex` (`arXiv:2307.05737v1`):
  Section 1, Section 2, and
  Section 3: unit vector map `u(A_0, A_i)`, potential energy
  `f`, virtual variations, and D'Alembert-Lagrange virtual work equilibrium.

## Formalization Notes

None in this core module; section-specific discrepancies are documented in
`README.md#formalization-notes` and the
respective section modules.
-/

public section

noncomputable section

open InnerProductGeometry
open scoped RealInnerProductSpace

namespace Papers.arxiv_2307_05737

/-! ### 1. Unit Direction Vectors and Point Reflections -/

section UnitVector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unit vector pointing from `P` toward `Q` in a real normed space,
`u(P, Q) = ‖Q - P‖⁻¹ • (Q - P)` (taking the totalized value `0` when `Q = P`). -/
@[nolint defsWithUnderscore]
def unitVec (P Q : E) : E :=
  ‖Q - P‖⁻¹ • (Q - P)

/-- Definitional unfolding of `unitVec`. -/
theorem unitVec_def (P Q : E) : unitVec P Q = ‖Q - P‖⁻¹ • (Q - P) := by
  rw [unitVec]

/-- At coinciding points, `unitVec P P = 0`. -/
@[simp]
theorem unitVec_self (P : E) : unitVec P P = 0 := by
  simp [unitVec]

/-- For distinct points `Q ≠ P`, `unitVec P Q` has norm `1`. -/
theorem norm_unitVec {P Q : E} (h : Q ≠ P) : ‖unitVec P Q‖ = 1 := by
  rw [unitVec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]

/-- For distinct points `Q ≠ P`, `unitVec P Q ≠ 0`. -/
theorem unitVec_ne_zero {P Q : E} (h : Q ≠ P) : unitVec P Q ≠ 0 := by
  intro h0
  have hn := norm_unitVec h
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

/-- `unitVec P Q = 0` if and only if `P = Q`. -/
@[simp]
theorem unitVec_eq_zero_iff {P Q : E} : unitVec P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    by_contra hne
    exact unitVec_ne_zero (Ne.symm hne) h
  · rintro rfl
    exact unitVec_self P

/-- Reversing the endpoints negates `unitVec`. -/
theorem unitVec_swap (P Q : E) : unitVec Q P = -unitVec P Q := by
  rw [unitVec, unitVec, ← neg_sub Q P, norm_neg, smul_neg]

/-- Point reflection of `P` across `A₀`, denoted `P' = 2 • A₀ - P`. -/
@[nolint defsWithUnderscore]
def reflectPoint (A₀ P : E) : E :=
  (2 : ℝ) • A₀ - P

/-- Definitional unfolding of `reflectPoint`. -/
theorem reflectPoint_def (A₀ P : E) : reflectPoint A₀ P = (2 : ℝ) • A₀ - P := by
  rw [reflectPoint]

/-- Difference from `A₀` to `reflectPoint A₀ P` is the negation of `P - A₀`. -/
@[simp]
theorem reflectPoint_sub (A₀ P : E) : reflectPoint A₀ P - A₀ = -(P - A₀) := by
  rw [reflectPoint, two_smul]
  abel

/-- Reflecting across `A₀` is an involution. -/
@[simp]
theorem reflectPoint_reflectPoint (A₀ P : E) :
    reflectPoint A₀ (reflectPoint A₀ P) = P := by
  rw [reflectPoint, reflectPoint, two_smul]
  abel

/-- The unit vector toward the reflected point `A₀'` is the negation of `unitVec A₀ P`. -/
@[simp]
theorem unitVec_reflectPoint (A₀ P : E) :
    unitVec A₀ (reflectPoint A₀ P) = -unitVec A₀ P := by
  rw [unitVec, unitVec, reflectPoint_sub, norm_neg, smul_neg]

end UnitVector

section InnerUnitVector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inner product of two unit vectors from `P` equals the cosine of the unoriented angle. -/
theorem inner_unitVec_eq_cos_angle {P Q R : E} (hQ : Q ≠ P) (hR : R ≠ P) :
    ⟪unitVec P Q, unitVec P R⟫ = Real.cos (angle (Q - P) (R - P)) := by
  rw [unitVec, unitVec, real_inner_smul_left, real_inner_smul_right, cos_angle]
  have hQn : ‖Q - P‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hQ)
  have hRn : ‖R - P‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hR)
  field_simp [hQn, hRn]

/-- Fréchet derivative of `y ↦ ‖y - a‖` at `x ≠ a` is `innerSL ℝ (-unitVec x a)`. -/
theorem hasFDerivAt_norm_sub {a x : E} (hx : x ≠ a) :
    HasFDerivAt (fun y : E ↦ ‖y - a‖) (innerSL ℝ (-unitVec x a)) x := by
  have hx0 : x - a ≠ 0 := sub_ne_zero.mpr hx
  have hnorm_pos : 0 < ‖x - a‖ := norm_pos_iff.mpr hx0
  have hid : HasFDerivAt (fun y : E ↦ y - a) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const a
  have hsq : HasFDerivAt (fun y : E ↦ ‖y - a‖ ^ 2)
      (2 • (innerSL ℝ (x - a)).comp (ContinuousLinearMap.id ℝ E)) x :=
    hid.norm_sq
  have hsqrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm_pos.ne')).comp_hasFDerivAt x hsq
  have hfun : ((fun t : ℝ ↦ √t) ∘ fun y : E ↦ ‖y - a‖ ^ 2) = fun y : E ↦ ‖y - a‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg _)
  rw [hfun] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← unitVec_swap x a, unitVec, Real.sqrt_sq hnorm_pos.le, real_inner_smul_left]
  field_simp [hnorm_pos.ne']

end InnerUnitVector

/-! ### 2. Pulley Potential Energy and D'Alembert-Lagrange Equilibrium -/

section PulleyPotential

section Normed

variable {E ι : Type*} [NormedAddCommGroup E]

/-- Weighted sum of Euclidean distances from `x` to fixed pulley anchor points `A i`,
`f(x) = ∑ i ∈ s, b i * ‖x - A i‖`. -/
@[nolint defsWithUnderscore]
def pulleyPotential (s : Finset ι) (b : ι → ℝ) (A : ι → E) (x : E) : ℝ :=
  ∑ i ∈ s, b i * ‖x - A i‖

/-- Definitional unfolding of `pulleyPotential`. -/
theorem pulleyPotential_def (s : Finset ι) (b : ι → ℝ) (A : ι → E) (x : E) :
    pulleyPotential s b A x = ∑ i ∈ s, b i * ‖x - A i‖ := by
  rw [pulleyPotential]

/-- `pulleyPotential` is continuous on `E`. -/
theorem continuous_pulleyPotential (s : Finset ι) (b : ι → ℝ) (A : ι → E) :
    Continuous (pulleyPotential s b A) := by
  classical
  have hfun : pulleyPotential s b A = fun x ↦ ∑ i ∈ s, b i * ‖x - A i‖ :=
    funext (pulleyPotential_def s b A)
  rw [hfun]
  clear hfun
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (continuous_const.mul (continuous_id.sub continuous_const).norm).add ih

end Normed

section Convex

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `pulleyPotential` is convex on `Set.univ` whenever all weights `b i` are nonnegative. -/
theorem convexOn_pulleyPotential {s : Finset ι} {b : ι → ℝ} (hb : ∀ i ∈ s, 0 ≤ b i)
    (A : ι → E) : ConvexOn ℝ Set.univ (pulleyPotential s b A) := by
  refine ⟨convex_univ, fun x _ y _ a b₀ ha hb₀ hab ↦ ?_⟩
  simp only [pulleyPotential_def, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hcomb : (a • x + b₀ • y) - A i = a • (x - A i) + b₀ • (y - A i) := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
  have htri : ‖(a • x + b₀ • y) - A i‖ ≤ a * ‖x - A i‖ + b₀ * ‖y - A i‖ := by
    rw [hcomb]
    calc ‖a • (x - A i) + b₀ • (y - A i)‖
        ≤ ‖a • (x - A i)‖ + ‖b₀ • (y - A i)‖ := norm_add_le _ _
      _ = a * ‖x - A i‖ + b₀ * ‖y - A i‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb₀]
  calc b i * ‖(a • x + b₀ • y) - A i‖
      ≤ b i * (a * ‖x - A i‖ + b₀ * ‖y - A i‖) := mul_le_mul_of_nonneg_left htri (hb i hi)
    _ = a * (b i * ‖x - A i‖) + b₀ * (b i * ‖y - A i‖) := by ring

end Convex

section Equilibrium

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fréchet derivative of `pulleyPotential s b A` at `A₀`, provided `A₀ ≠ A i` for all `i ∈ s`. -/
theorem hasFDerivAt_pulleyPotential {s : Finset ι} {b : ι → ℝ} {A : ι → E} {A₀ : E}
    (hsep : ∀ i ∈ s, A₀ ≠ A i) :
    HasFDerivAt (pulleyPotential s b A)
      (innerSL ℝ (-∑ i ∈ s, b i • unitVec A₀ (A i))) A₀ := by
  have hsum : HasFDerivAt (pulleyPotential s b A)
      (∑ i ∈ s, b i • innerSL ℝ (-unitVec A₀ (A i))) A₀ := by
    have hfun : pulleyPotential s b A = fun x ↦ ∑ i ∈ s, b i * ‖x - A i‖ :=
      funext (pulleyPotential_def s b A)
    rw [hfun]
    exact HasFDerivAt.fun_sum fun i hi ↦ (hasFDerivAt_norm_sub (hsep i hi)).const_mul (b i)
  refine hsum.congr_fderiv ?_
  ext v
  simp only [sum_apply, smul_apply, innerSL_apply_apply, inner_neg_left, sum_inner,
    real_inner_smul_left, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]

/-- The Fréchet derivative `fderiv ℝ (pulleyPotential s b A) A₀` away from the anchor points. -/
theorem fderiv_pulleyPotential {s : Finset ι} {b : ι → ℝ} {A : ι → E} {A₀ : E}
    (hsep : ∀ i ∈ s, A₀ ≠ A i) :
    fderiv ℝ (pulleyPotential s b A) A₀ =
      innerSL ℝ (-∑ i ∈ s, b i • unitVec A₀ (A i)) :=
  (hasFDerivAt_pulleyPotential hsep).fderiv

/-- Evaluation of `fderiv ℝ (pulleyPotential s b A) A₀` on a virtual variation `ξ`. -/
theorem fderiv_pulleyPotential_apply {s : Finset ι} {b : ι → ℝ} {A : ι → E} {A₀ : E}
    (hsep : ∀ i ∈ s, A₀ ≠ A i) (ξ : E) :
    fderiv ℝ (pulleyPotential s b A) A₀ ξ = -∑ i ∈ s, b i * ⟪unitVec A₀ (A i), ξ⟫ := by
  rw [fderiv_pulleyPotential hsep, innerSL_apply_apply, inner_neg_left, sum_inner]
  simp only [real_inner_smul_left]

/-- **D'Alembert-Lagrange static virtual-work equilibrium**: the pulley potential is differentiable
at `A₀` and the virtual work of the constraint forces (its Fréchet derivative) vanishes on every
virtual variation `ξ : E`. -/
@[nolint defsWithUnderscore]
def IsDALEquilibrium (s : Finset ι) (b : ι → ℝ) (A : ι → E) (A₀ : E) : Prop :=
  DifferentiableAt ℝ (pulleyPotential s b A) A₀ ∧
    ∀ ξ : E, fderiv ℝ (pulleyPotential s b A) A₀ ξ = 0

/-- Definitional unfolding of `IsDALEquilibrium`. -/
theorem isDALEquilibrium_def (s : Finset ι) (b : ι → ℝ) (A : ι → E) (A₀ : E) :
    IsDALEquilibrium s b A A₀ ↔
      DifferentiableAt ℝ (pulleyPotential s b A) A₀ ∧
        ∀ ξ : E, fderiv ℝ (pulleyPotential s b A) A₀ ξ = 0 := by
  rw [IsDALEquilibrium]

/-- Characterization of `IsDALEquilibrium` in terms of virtual work against all directions `ξ`. -/
theorem isDALEquilibrium_iff {s : Finset ι} {b : ι → ℝ} {A : ι → E} {A₀ : E}
    (hsep : ∀ i ∈ s, A₀ ≠ A i) :
    IsDALEquilibrium s b A A₀ ↔ ∀ ξ : E, ∑ i ∈ s, b i * ⟪unitVec A₀ (A i), ξ⟫ = 0 := by
  rw [isDALEquilibrium_def, and_iff_right (hasFDerivAt_pulleyPotential hsep).differentiableAt]
  simp only [fderiv_pulleyPotential_apply hsep, neg_eq_zero]

/-- **Directional virtual-work equilibrium along the string rays**: for every pulley direction
`j ∈ s`, the virtual work along `u(A₀, Aⱼ)` vanishes:
`∑ i ∈ s, b i * ⟪u(A₀, Aᵢ), u(A₀, Aⱼ)⟫ = 0`. -/
@[nolint defsWithUnderscore]
def IsDirectionalWorkEquilibrium (s : Finset ι) (b : ι → ℝ) (A : ι → E) (A₀ : E) : Prop :=
  ∀ j ∈ s, ∑ i ∈ s, b i * ⟪unitVec A₀ (A i), unitVec A₀ (A j)⟫ = 0

/-- Definitional unfolding of `IsDirectionalWorkEquilibrium`. -/
theorem isDirectionalWorkEquilibrium_def (s : Finset ι) (b : ι → ℝ) (A : ι → E) (A₀ : E) :
    IsDirectionalWorkEquilibrium s b A A₀ ↔
      ∀ j ∈ s, ∑ i ∈ s, b i * ⟪unitVec A₀ (A i), unitVec A₀ (A j)⟫ = 0 := by
  rw [IsDirectionalWorkEquilibrium]

/-- Full D'Alembert-Lagrange equilibrium implies directional virtual-work equilibrium along each
string direction `u(A₀, Aⱼ)`. -/
theorem IsDALEquilibrium.isDirectionalWorkEquilibrium {s : Finset ι} {b : ι → ℝ}
    {A : ι → E} {A₀ : E} (hsep : ∀ i ∈ s, A₀ ≠ A i) (heq : IsDALEquilibrium s b A A₀) :
    IsDirectionalWorkEquilibrium s b A A₀ := by
  rw [isDALEquilibrium_iff hsep] at heq
  intro j _
  exact heq (unitVec A₀ (A j))

/-- Directional virtual-work equilibrium along the string directions implies the weighted balancing
condition `∑ i ∈ s, b i • u(A₀, Aᵢ) = 0` in any real inner product space, without requiring
non-collinearity or non-coplanarity. -/
theorem sum_smul_unitVec_eq_zero_of_isDirectionalWorkEquilibrium {s : Finset ι} {b : ι → ℝ}
    {A : ι → E} {A₀ : E} (hdir : IsDirectionalWorkEquilibrium s b A A₀) :
    ∑ i ∈ s, b i • unitVec A₀ (A i) = 0 := by
  set V : E := ∑ i ∈ s, b i • unitVec A₀ (A i)
  have hinner : ⟪V, V⟫ = 0 := by
    calc ⟪V, V⟫
        = ⟪V, ∑ j ∈ s, b j • unitVec A₀ (A j)⟫ := rfl
      _ = ∑ j ∈ s, b j * ⟪V, unitVec A₀ (A j)⟫ := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_smul_right]
      _ = ∑ j ∈ s, b j * (∑ i ∈ s, b i * ⟪unitVec A₀ (A i), unitVec A₀ (A j)⟫) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [V]
          rw [sum_inner]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_smul_left]
      _ = ∑ j ∈ s, b j * 0 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hdir j hj]
      _ = 0 := by simp
  exact inner_self_eq_zero.mp hinner

/-- D'Alembert-Lagrange static equilibrium implies the weighted balancing condition
`∑ i ∈ s, b i • unitVec A₀ (A i) = 0`. -/
theorem sum_smul_unitVec_eq_zero_of_isDALEquilibrium {s : Finset ι} {b : ι → ℝ}
    {A : ι → E} {A₀ : E} (hsep : ∀ i ∈ s, A₀ ≠ A i) (heq : IsDALEquilibrium s b A A₀) :
    ∑ i ∈ s, b i • unitVec A₀ (A i) = 0 :=
  sum_smul_unitVec_eq_zero_of_isDirectionalWorkEquilibrium
    (heq.isDirectionalWorkEquilibrium hsep)

/-- Equivalence of D'Alembert-Lagrange equilibrium, directional virtual-work equilibrium, and the
weighted balancing condition when `A₀ ≠ A i` for all `i ∈ s`. -/
theorem isDALEquilibrium_iff_sum_smul_unitVec_eq_zero {s : Finset ι} {b : ι → ℝ}
    {A : ι → E} {A₀ : E} (hsep : ∀ i ∈ s, A₀ ≠ A i) :
    IsDALEquilibrium s b A A₀ ↔ ∑ i ∈ s, b i • unitVec A₀ (A i) = 0 := by
  constructor
  · exact sum_smul_unitVec_eq_zero_of_isDALEquilibrium hsep
  · intro hsum
    rw [isDALEquilibrium_iff hsep]
    intro ξ
    calc ∑ i ∈ s, b i * ⟪unitVec A₀ (A i), ξ⟫
        = ∑ i ∈ s, ⟪b i • unitVec A₀ (A i), ξ⟫ := by
          refine Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
      _ = ⟪∑ i ∈ s, b i • unitVec A₀ (A i), ξ⟫ := (sum_inner _ _ _).symm
      _ = ⟪(0 : E), ξ⟫ := by rw [hsum]
      _ = 0 := inner_zero_left ξ

/-- Equivalence between `IsDALEquilibrium` and `IsDirectionalWorkEquilibrium` away from nodes. -/
theorem isDALEquilibrium_iff_isDirectionalWorkEquilibrium {s : Finset ι} {b : ι → ℝ}
    {A : ι → E} {A₀ : E} (hsep : ∀ i ∈ s, A₀ ≠ A i) :
    IsDALEquilibrium s b A A₀ ↔ IsDirectionalWorkEquilibrium s b A A₀ :=
  ⟨fun h ↦ h.isDirectionalWorkEquilibrium hsep,
   fun h ↦ (isDALEquilibrium_iff_sum_smul_unitVec_eq_zero hsep).mpr
     (sum_smul_unitVec_eq_zero_of_isDirectionalWorkEquilibrium h)⟩

end Equilibrium

end PulleyPotential

end Papers.arxiv_2307_05737

end
