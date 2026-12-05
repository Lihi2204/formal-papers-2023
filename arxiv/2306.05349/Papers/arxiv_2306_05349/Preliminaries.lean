module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byung-Hoon Hwang, Myeong-Su Lee, Seok-Bae
   Yun, "Relativistic BGK model for gas mixtures", arXiv:2306.05349,
   https://arxiv.org/abs/2306.05349. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Relativistic Kinetic Theory Preliminaries

This module formalizes the relativistic spacetime, momentum-space, macroscopic-moment, and
Lorentz-invariance foundations for relativistic BGK gas-mixture models.

## Main declarations

* `Mom`, `Vec4`: 3-dimensional momentum space `EuclideanSpace ℝ (Fin 3)` equipped with Lebesgue
  measure and 4-dimensional Minkowski vectors `ℝ × EuclideanSpace ℝ (Fin 3)`.
* `minkowskiInner`, `vec4Coord`, `energy`, `fourMomentum`: the `+---` Minkowski pairing
  (linked to `-TauCeti.lorentzForm`), 4-vector coordinate accessors, mass-shell energy
  `√((c * m)^2 + ‖p‖^2)`, and on-shell 4-momentum `(p⁰, p)`.
* `minkowskiInner_fourMomentum_ge`, `minkowskiInner_fourMomentum_gt_iff`,
  `minkowskiInner_fourVelocity_ge`: timelike Cauchy–Schwarz inequalities with exact equality
  characterization `p = m • U.2`.
* `particleFourFlow`, `totalParticleFourFlow`, `energyMomentumTensor`,
  `totalEnergyMomentumTensor`, `eckartDensity`, `eckartFourVelocity`,
  `partialEntropyFourFlow`, `entropyFourFlow`: macroscopic particle four-flows, energy-momentum
  tensors, Eckart decomposition `N_i = n_i • U_i`, and entropy four-flow.
* `integral_pos_of_nonneg_ae_ne_zero`, `norm_integral_div_energy_lt_integral`,
  `eckartDensity_pos`, `minkowskiInner_eckartFourVelocity_self`,
  `mul_integral_div_energy_lt_eckartDensity`: positivity and strict timelike properties of
  moments of nonnegative a.e.-nonzero integrable distributions, plus timelike closure under
  positive linear combinations.
* `restBoost`, `restBoostEquiv`, `boostMomentum`, `boostMomFDeriv`, `boostMomFDeriv_det`,
  `integral_inv_energy_smul_comp_boostMomentum`: globally smooth Lorentz boost mapping a future
  timelike four-velocity `U` to `(c, 0)` (regular at `U.2 = 0`), its momentum-space Jacobian
  determinant `p'⁰ / p⁰`, Lorentz invariance of `dp / p⁰`, and Jüttner moment identities.

## Source correspondence

Corresponds to Section 2 (Minkowski pairing, mass-shell 4-momentum, macroscopic flows, Eckart
frame, and entropy four-flow) together with the timelike Cauchy–Schwarz lower bounds and the
Lorentz rest-frame boost invariance of `dp / p⁰` used in Sections 4 and 5 of Hwang, Lee, and Yun.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2306_05349

/-! ### Minkowski Pairing, Coordinates, and Mass-Shell Energy -/

/-- Three-dimensional momentum space with Euclidean inner product and Lebesgue measure. -/
abbrev Mom : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-dimensional Minkowski vector `(v⁰, v)` with time part `v.1` and spatial part `v.2`. -/
abbrev Vec4 : Type := ℝ × Mom

/-- The `+---` Minkowski inner product `a⁰ b⁰ - ⟪a, b⟫` on `Vec4`. -/
def minkowskiInner (a b : Vec4) : ℝ := a.1 * b.1 - ⟪a.2, b.2⟫_ℝ

/-- Unfolding identity for `minkowskiInner`. -/
theorem minkowskiInner_def (a b : Vec4) :
    minkowskiInner a b = a.1 * b.1 - ⟪a.2, b.2⟫_ℝ := rfl

/-- Relation between the `+---` pairing `minkowskiInner` and `-TauCeti.lorentzForm`. -/
theorem minkowskiInner_eq_neg_lorentzForm (a b : Vec4) :
    minkowskiInner a b = -TauCeti.lorentzForm a b := by
  simp [minkowskiInner_def, TauCeti.lorentzForm_apply]

/-- The diagonal Minkowski pairing equals `TauCeti.minkowskiNormSq`. -/
theorem minkowskiInner_self_eq_minkowskiNormSq (a : Vec4) :
    minkowskiInner a a = TauCeti.minkowskiNormSq a := by
  simp [minkowskiInner_def, TauCeti.minkowskiNormSq_def, sq]

/-- Symmetry of the Minkowski inner product. -/
theorem minkowskiInner_comm (a b : Vec4) : minkowskiInner a b = minkowskiInner b a := by
  simp only [minkowskiInner_def, mul_comm, real_inner_comm]

/-- Minkowski inner product with `0` on the left vanishes. -/
@[simp] theorem minkowskiInner_zero_left (b : Vec4) :
    minkowskiInner 0 b = 0 := by simp [minkowskiInner_def]

/-- Minkowski inner product with `0` on the right vanishes. -/
@[simp] theorem minkowskiInner_zero_right (a : Vec4) :
    minkowskiInner a 0 = 0 := by simp [minkowskiInner_def]

/-- Negation on the left pulls out of `minkowskiInner`. -/
@[simp] theorem minkowskiInner_neg_left (a b : Vec4) :
    minkowskiInner (-a) b = -minkowskiInner a b := by simp [minkowskiInner_def]; ring

/-- Negation on the right pulls out of `minkowskiInner`. -/
@[simp] theorem minkowskiInner_neg_right (a b : Vec4) :
    minkowskiInner a (-b) = -minkowskiInner a b := by simp [minkowskiInner_def]; ring

/-- Additivity in the first argument of `minkowskiInner`. -/
@[simp] theorem minkowskiInner_add_left (a₁ a₂ b : Vec4) :
    minkowskiInner (a₁ + a₂) b = minkowskiInner a₁ b + minkowskiInner a₂ b := by
  simp [minkowskiInner_def, add_mul, inner_add_left]; ring

/-- Additivity in the second argument of `minkowskiInner`. -/
@[simp] theorem minkowskiInner_add_right (a b₁ b₂ : Vec4) :
    minkowskiInner a (b₁ + b₂) = minkowskiInner a b₁ + minkowskiInner a b₂ := by
  simp [minkowskiInner_def, mul_add, inner_add_right]; ring

/-- Subtraction in the first argument of `minkowskiInner`. -/
@[simp] theorem minkowskiInner_sub_left (a₁ a₂ b : Vec4) :
    minkowskiInner (a₁ - a₂) b = minkowskiInner a₁ b - minkowskiInner a₂ b := by
  simp [minkowskiInner_def, sub_mul, inner_sub_left]; ring

/-- Subtraction in the second argument of `minkowskiInner`. -/
@[simp] theorem minkowskiInner_sub_right (a b₁ b₂ : Vec4) :
    minkowskiInner a (b₁ - b₂) = minkowskiInner a b₁ - minkowskiInner a b₂ := by
  simp [minkowskiInner_def, mul_sub, inner_sub_right]; ring

/-- Scalar homogeneity in the first argument of `minkowskiInner`. -/
@[simp] theorem minkowskiInner_smul_left (r : ℝ) (a b : Vec4) :
    minkowskiInner (r • a) b = r * minkowskiInner a b := by
  simp [minkowskiInner_def, real_inner_smul_left]; ring

/-- Scalar homogeneity in the second argument of `minkowskiInner`. -/
@[simp] theorem minkowskiInner_smul_right (r : ℝ) (a b : Vec4) :
    minkowskiInner a (r • b) = r * minkowskiInner a b := by
  simp [minkowskiInner_def, real_inner_smul_right]; ring

/-- Linearity of `minkowskiInner` in the first argument over finite sums. -/
theorem minkowskiInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Vec4) (b : Vec4) :
    minkowskiInner (∑ i ∈ s, f i) b = ∑ i ∈ s, minkowskiInner (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Linearity of `minkowskiInner` in the second argument over finite sums. -/
theorem minkowskiInner_sum_right {ι : Type*} (a : Vec4) (s : Finset ι) (f : ι → Vec4) :
    minkowskiInner a (∑ i ∈ s, f i) = ∑ i ∈ s, minkowskiInner a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert x s hx ih => simp [Finset.sum_insert hx, ih]

/-- Coordinate accessor `v^μ` for `μ : Fin 4` on `v : Vec4`. -/
def vec4Coord (v : Vec4) : Fin 4 → ℝ := Fin.cases v.1 (fun j ↦ v.2 j)

/-- Unfolding identity for `vec4Coord`. -/
theorem vec4Coord_def (v : Vec4) (μ : Fin 4) :
    vec4Coord v μ = Fin.cases v.1 (fun j ↦ v.2 j) μ := rfl

/-- The `0`-th Minkowski coordinate is the time component. -/
@[simp] theorem vec4Coord_zero (v : Vec4) : vec4Coord v 0 = v.1 := rfl

/-- Spatial Minkowski coordinates `(j + 1)` are `v.2 j`. -/
@[simp] theorem vec4Coord_succ (v : Vec4) (j : Fin 3) : vec4Coord v j.succ = v.2 j := rfl

/-- Coordinates of `0` vanish. -/
@[simp] theorem vec4Coord_zero_vec (μ : Fin 4) :
    vec4Coord 0 μ = 0 := by refine Fin.cases ?_ (fun j ↦ ?_) μ <;> simp

/-- Coordinates of `-v` are negated coordinates of `v`. -/
@[simp] theorem vec4Coord_neg (v : Vec4) (μ : Fin 4) :
    vec4Coord (-v) μ = -vec4Coord v μ := by refine Fin.cases ?_ (fun j ↦ ?_) μ <;> simp

/-- Additivity of `vec4Coord`. -/
@[simp] theorem vec4Coord_add (u v : Vec4) (μ : Fin 4) :
    vec4Coord (u + v) μ = vec4Coord u μ + vec4Coord v μ := by
  refine Fin.cases ?_ (fun j ↦ ?_) μ <;> simp

/-- Subtraction of `vec4Coord`. -/
@[simp] theorem vec4Coord_sub (u v : Vec4) (μ : Fin 4) :
    vec4Coord (u - v) μ = vec4Coord u μ - vec4Coord v μ := by
  refine Fin.cases ?_ (fun j ↦ ?_) μ <;> simp

/-- Scalar homogeneity of `vec4Coord`. -/
@[simp] theorem vec4Coord_smul (r : ℝ) (v : Vec4) (μ : Fin 4) :
    vec4Coord (r • v) μ = r * vec4Coord v μ := by
  refine Fin.cases ?_ (fun j ↦ ?_) μ <;> simp

/-- Finite sums commute with `vec4Coord`. -/
theorem vec4Coord_sum {ι : Type*} (s : Finset ι) (f : ι → Vec4) (μ : Fin 4) :
    vec4Coord (∑ i ∈ s, f i) μ = ∑ i ∈ s, vec4Coord (f i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Extensionality for `Vec4` in terms of `vec4Coord`. -/
theorem vec4Coord_ext {u v : Vec4} (h : ∀ μ : Fin 4, vec4Coord u μ = vec4Coord v μ) : u = v := by
  ext i; exacts [by simpa using h 0, by simpa using h i.succ]

/-- Coordinate expansion of the Minkowski pairing. -/
theorem minkowskiInner_eq_vec4Coord (a b : Vec4) :
    minkowskiInner a b =
      vec4Coord a 0 * vec4Coord b 0 - ∑ j : Fin 3, vec4Coord a j.succ * vec4Coord b j.succ := by
  simp [minkowskiInner_def, PiLp.inner_apply, mul_comm]

/-- Coordinate evaluation `v ↦ vec4Coord v μ` as a continuous linear functional on `Vec4`. -/
def vec4CoordCLM (μ : Fin 4) : Vec4 →L[ℝ] ℝ :=
  Fin.cases (ContinuousLinearMap.fst ℝ ℝ Mom)
    (fun j ↦ (EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ ℝ Mom)) μ

/-- Evaluation of `vec4CoordCLM`. -/
@[simp] theorem vec4CoordCLM_apply (μ : Fin 4) (v : Vec4) : vec4CoordCLM μ v = vec4Coord v μ := by
  refine Fin.cases ?_ (fun j ↦ ?_) μ <;> rfl

/-- Commuting `vec4Coord` with a Bochner integral of an integrable `Vec4`-valued function. -/
theorem vec4Coord_integral {α : Type*} [MeasurableSpace α] {ν : Measure α} {g : α → Vec4}
    (hg : Integrable g ν) (μ : Fin 4) :
    vec4Coord (∫ x, g x ∂ν) μ = ∫ x, vec4Coord (g x) μ ∂ν := by
  simpa only [vec4CoordCLM_apply] using ((vec4CoordCLM μ).integral_comp_comm hg).symm

/-- Relativistic mass-shell energy `p⁰ = √((c * m)^2 + ‖p‖^2)`. -/
def energy (c m : ℝ) (p : Mom) : ℝ := Real.sqrt ((c * m) ^ 2 + ‖p‖ ^ 2)

/-- Unfolding identity for `energy`. -/
theorem energy_def (c m : ℝ) (p : Mom) : energy c m p = Real.sqrt ((c * m) ^ 2 + ‖p‖ ^ 2) := rfl

/-- Relativistic energy is nonnegative. -/
theorem energy_nonneg (c m : ℝ) (p : Mom) : 0 ≤ energy c m p := Real.sqrt_nonneg _

/-- Relativistic energy is strictly positive for positive `c` and `m`. -/
theorem energy_pos {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (p : Mom) : 0 < energy c m p :=
  Real.sqrt_pos.mpr (by positivity)

/-- Mass-shell square identity `(energy c m p)^2 = (c * m)^2 + ‖p‖^2`. -/
theorem energy_sq (c m : ℝ) (p : Mom) : energy c m p ^ 2 = (c * m) ^ 2 + ‖p‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Rest-energy lower bound `c * m ≤ energy c m p`. -/
theorem mul_le_energy {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (p : Mom) :
    c * m ≤ energy c m p := by
  rw [energy_def]
  calc
    c * m = Real.sqrt ((c * m) ^ 2) := (Real.sqrt_sq (mul_nonneg hc hm)).symm
    _ ≤ Real.sqrt ((c * m) ^ 2 + ‖p‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖p‖])

/-- Spatial momentum norm is at most the relativistic energy. -/
theorem norm_le_energy (c m : ℝ) (p : Mom) : ‖p‖ ≤ energy c m p := by
  rw [energy_def]
  calc
    ‖p‖ = Real.sqrt (‖p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg p)).symm
    _ ≤ Real.sqrt ((c * m) ^ 2 + ‖p‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (c * m)])

/-- Spatial momentum norm is strictly smaller than relativistic energy when `c > 0`, `m > 0`. -/
theorem norm_lt_energy {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (p : Mom) : ‖p‖ < energy c m p := by
  rw [energy_def, Real.lt_sqrt (norm_nonneg p)]
  nlinarith [mul_pos hc hm]

/-- Reflection symmetry of relativistic energy under `p ↦ -p`. -/
theorem energy_neg (c m : ℝ) (p : Mom) : energy c m (-p) = energy c m p := by simp [energy_def]

/-- Continuity of `energy c m`. -/
@[fun_prop] theorem continuous_energy (c m : ℝ) : Continuous (energy c m) := by
  unfold energy; fun_prop

/-- Measurability of `energy c m`. -/
@[fun_prop] theorem measurable_energy (c m : ℝ) : Measurable (energy c m) :=
  (continuous_energy c m).measurable

/-- Fréchet derivative of `energy c m` when `0 < c` and `0 < m`. -/
theorem hasFDerivAt_energy {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (p : Mom) :
    HasFDerivAt (energy c m) ((energy c m p)⁻¹ • innerSL ℝ p) p := by
  have hsq : HasFDerivAt (fun q : Mom ↦ (c * m) ^ 2 + ‖q‖ ^ 2) ((2 : ℝ) • innerSL ℝ p) p := by
    convert (hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_add ((c * m) ^ 2) using 2
    ext v; simp [smul_eq_mul]
  have hpos : (c * m) ^ 2 + ‖p‖ ^ 2 ≠ 0 := by positivity
  refine (hsq.sqrt hpos).congr_fderiv ?_
  ext v; simp [energy_def, inv_mul_eq_div, smul_eq_mul]; ring

/-- Differentiability of `energy c m` when `0 < c` and `0 < m`. -/
theorem differentiable_energy {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    Differentiable ℝ (energy c m) := fun p ↦ (hasFDerivAt_energy hc hm p).differentiableAt

/-- On-shell relativistic four-momentum `(energy c m p, p)`. -/
def fourMomentum (c m : ℝ) (p : Mom) : Vec4 := (energy c m p, p)

/-- Unfolding identity for `fourMomentum`. -/
theorem fourMomentum_def (c m : ℝ) (p : Mom) : fourMomentum c m p = (energy c m p, p) := rfl

/-- The time component of `fourMomentum c m p` is `energy c m p`. -/
@[simp] theorem fourMomentum_fst (c m : ℝ) (p : Mom) : (fourMomentum c m p).1 = energy c m p := rfl

/-- The spatial component of `fourMomentum c m p` is `p`. -/
@[simp] theorem fourMomentum_snd (c m : ℝ) (p : Mom) : (fourMomentum c m p).2 = p := rfl

/-- Mass-shell condition `minkowskiInner (fourMomentum c m p) (fourMomentum c m p) = (c * m)^2`. -/
theorem minkowskiInner_fourMomentum_self (c m : ℝ) (p : Mom) :
    minkowskiInner (fourMomentum c m p) (fourMomentum c m p) = (c * m) ^ 2 := by
  rw [minkowskiInner_def, fourMomentum_fst, fourMomentum_snd, real_inner_self_eq_norm_sq,
    ← sq, energy_sq]
  ring

/-- Every massive on-shell four-momentum lies in `TauCeti.futureCone Mom`. -/
theorem fourMomentum_mem_futureCone {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (p : Mom) :
    fourMomentum c m p ∈ TauCeti.futureCone Mom := by
  simpa [TauCeti.mem_futureCone] using norm_lt_energy hc hm p

/-- Continuity of `fourMomentum c m`. -/
@[fun_prop] theorem continuous_fourMomentum (c m : ℝ) : Continuous (fourMomentum c m) := by
  unfold fourMomentum; fun_prop

/-- Measurability of `fourMomentum c m`. -/
@[fun_prop] theorem measurable_fourMomentum (c m : ℝ) : Measurable (fourMomentum c m) :=
  (continuous_fourMomentum c m).measurable

/-- A future-directed vector with positive Minkowski square satisfies `‖v.2‖ < v.1`. -/
theorem norm_snd_lt_fst_of_minkowskiInner_pos {v : Vec4} (hv0 : 0 < v.1)
    (hv : 0 < minkowskiInner v v) : ‖v.2‖ < v.1 := by
  rw [minkowskiInner_def, real_inner_self_eq_norm_sq, ← sq, sub_pos] at hv
  exact (sq_lt_sq₀ (norm_nonneg _) hv0.le).mp hv

/-- A future four-velocity with Minkowski square `c^2` satisfies `‖U.2‖ < U.1`. -/
theorem norm_snd_lt_fst_of_minkowskiInner_eq {c : ℝ} (hc : 0 < c) {U : Vec4}
    (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) : ‖U.2‖ < U.1 :=
  norm_snd_lt_fst_of_minkowskiInner_pos hU0 (hU ▸ sq_pos_of_pos hc)

/-- A vector with `0 ≤ v.1` and Minkowski square `a^2` has `v.1 = √(a^2 + ‖v.2‖^2)`. -/
theorem fst_eq_sqrt_of_minkowskiInner_eq {a : ℝ} {v : Vec4} (hv0 : 0 ≤ v.1)
    (hv : minkowskiInner v v = a ^ 2) : v.1 = Real.sqrt (a ^ 2 + ‖v.2‖ ^ 2) := by
  rw [minkowskiInner_def, real_inner_self_eq_norm_sq, ← sq] at hv
  have hsq : v.1 ^ 2 = a ^ 2 + ‖v.2‖ ^ 2 := by linarith
  rw [← hsq, Real.sqrt_sq hv0]

/-- Two vectors in the future light cone have strictly positive Minkowski inner product. -/
theorem minkowskiInner_pos_of_norm_lt {u v : Vec4} (hu : ‖u.2‖ < u.1) (hv : ‖v.2‖ < v.1) :
    0 < minkowskiInner u v := by
  have hv0 : 0 < v.1 := (norm_nonneg v.2).trans_lt hv
  have hcs : ⟪u.2, v.2⟫_ℝ ≤ ‖u.2‖ * ‖v.2‖ := real_inner_le_norm u.2 v.2
  have hmul : ‖u.2‖ * ‖v.2‖ < u.1 * v.1 :=
    (mul_le_mul_of_nonneg_left hv.le (norm_nonneg u.2)).trans_lt (mul_lt_mul_of_pos_right hu hv0)
  rw [minkowskiInner_def]; linarith

private theorem minkowskiInner_fourMomentum_identity {c m : ℝ} {U : Vec4}
    (hU : minkowskiInner U U = c ^ 2) (p : Mom) :
    (energy c m p * U.1 - ‖p‖ * ‖U.2‖) ^ 2 - (m * c ^ 2) ^ 2 =
      (energy c m p * ‖U.2‖ - ‖p‖ * U.1) ^ 2 := by
  have hU_sq : U.1 ^ 2 = c ^ 2 + ‖U.2‖ ^ 2 := by
    rw [minkowskiInner_def, real_inner_self_eq_norm_sq, ← sq] at hU; linarith
  have hE_sq : energy c m p ^ 2 = (c * m) ^ 2 + ‖p‖ ^ 2 := energy_sq c m p
  calc
    (energy c m p * U.1 - ‖p‖ * ‖U.2‖) ^ 2 - (m * c ^ 2) ^ 2
        = ((c * m) ^ 2 + ‖p‖ ^ 2) * (c ^ 2 + ‖U.2‖ ^ 2) -
            2 * (energy c m p * U.1) * (‖p‖ * ‖U.2‖) + ‖p‖ ^ 2 * ‖U.2‖ ^ 2 - (m * c ^ 2) ^ 2 := by
          rw [← hE_sq, ← hU_sq]; ring
    _ = ((c * m) ^ 2 + ‖p‖ ^ 2) * ‖U.2‖ ^ 2 + ‖p‖ ^ 2 * (c ^ 2 + ‖U.2‖ ^ 2) -
            2 * (energy c m p * ‖U.2‖) * (‖p‖ * U.1) := by ring
    _ = (energy c m p * ‖U.2‖ - ‖p‖ * U.1) ^ 2 := by rw [← hE_sq, ← hU_sq]; ring

private theorem mul_sub_norm_ge_and_pos {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) (p : Mom) :
    0 < energy c m p * U.1 - ‖p‖ * ‖U.2‖ ∧ m * c ^ 2 ≤ energy c m p * U.1 - ‖p‖ * ‖U.2‖ := by
  have hU_lt := norm_snd_lt_fst_of_minkowskiInner_eq hc hU0 hU
  have hp_lt := norm_lt_energy hc hm p
  have hdiff_pos : 0 < energy c m p * U.1 - ‖p‖ * ‖U.2‖ := by
    have h1 : ‖p‖ * ‖U.2‖ ≤ ‖p‖ * U.1 := mul_le_mul_of_nonneg_left hU_lt.le (norm_nonneg p)
    have h2 : ‖p‖ * U.1 < energy c m p * U.1 := mul_lt_mul_of_pos_right hp_lt hU0
    linarith
  have hid := minkowskiInner_fourMomentum_identity (c := c) (m := m) hU p
  have hsq_le : (m * c ^ 2) ^ 2 ≤ (energy c m p * U.1 - ‖p‖ * ‖U.2‖) ^ 2 := by
    linarith [sq_nonneg (energy c m p * ‖U.2‖ - ‖p‖ * U.1)]
  exact ⟨hdiff_pos, (sq_le_sq₀ (by positivity) hdiff_pos.le).mp hsq_le⟩

/-- Relativistic Cauchy–Schwarz inequality:
`m * c^2 ≤ minkowskiInner (fourMomentum c m p) U`. -/
theorem minkowskiInner_fourMomentum_ge {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) (p : Mom) :
    m * c ^ 2 ≤ minkowskiInner (fourMomentum c m p) U := by
  have hle := (mul_sub_norm_ge_and_pos hc hm hU0 hU p).2
  have hcs : ⟪p, U.2⟫_ℝ ≤ ‖p‖ * ‖U.2‖ := real_inner_le_norm p U.2
  rw [minkowskiInner_def, fourMomentum_fst, fourMomentum_snd]; linarith

/-- Characterization of strict relativistic Cauchy–Schwarz inequality:
`m * c^2 < minkowskiInner (fourMomentum c m p) U` if and only if `p ≠ m • U.2`. -/
theorem minkowskiInner_fourMomentum_gt_iff {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) (p : Mom) :
    m * c ^ 2 < minkowskiInner (fourMomentum c m p) U ↔ p ≠ m • U.2 := by
  have hge := minkowskiInner_fourMomentum_ge hc hm hU0 hU p
  rw [lt_iff_le_and_ne]
  simp only [hge, true_and, ne_eq, not_iff_not]
  have hU_sq : U.1 ^ 2 = c ^ 2 + ‖U.2‖ ^ 2 := by
    have h := hU; rw [minkowskiInner_def, real_inner_self_eq_norm_sq, ← sq] at h; linarith
  constructor
  · intro heq
    have hle_norm := (mul_sub_norm_ge_and_pos hc hm hU0 hU p).2
    have hcs : ⟪p, U.2⟫_ℝ ≤ ‖p‖ * ‖U.2‖ := real_inner_le_norm p U.2
    have hmink : m * c ^ 2 = energy c m p * U.1 - ⟪p, U.2⟫_ℝ := by
      simpa [minkowskiInner_def] using heq
    have hnorm_eq : energy c m p * U.1 - ‖p‖ * ‖U.2‖ = m * c ^ 2 := by linarith
    have hinner_eq : ⟪p, U.2⟫_ℝ = ‖p‖ * ‖U.2‖ := by linarith
    have hcross_sq : (energy c m p * ‖U.2‖ - ‖p‖ * U.1) ^ 2 = 0 := by
      rw [← minkowskiInner_fourMomentum_identity hU p, hnorm_eq, sub_self]
    have hcross : energy c m p * ‖U.2‖ = ‖p‖ * U.1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hcross_sq)
    have hnorm_sq_eq : ‖p‖ ^ 2 = (m * ‖U.2‖) ^ 2 := by
      have hsq : (energy c m p * ‖U.2‖) ^ 2 = (‖p‖ * U.1) ^ 2 := congrArg (· ^ 2) hcross
      rw [mul_pow, mul_pow, energy_sq, hU_sq] at hsq
      exact mul_left_cancel₀ (sq_pos_of_pos hc).ne' (by linarith)
    have hnorm_eq_mul : ‖p‖ = m * ‖U.2‖ :=
      (sq_eq_sq₀ (norm_nonneg p) (mul_nonneg hm.le (norm_nonneg U.2))).mp hnorm_sq_eq
    have hsub_sq : ‖p - m • U.2‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hm.le,
        hinner_eq, hnorm_eq_mul]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq))
  · rintro rfl
    have hE_eq : energy c m (m • U.2) = m * U.1 := by
      have hns : ‖m • U.2‖ ^ 2 = (m * ‖U.2‖) ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hm.le, mul_pow]
      have harg : (c * m) ^ 2 + ‖m • U.2‖ ^ 2 = (m * U.1) ^ 2 := by
        rw [hns]
        calc (c * m) ^ 2 + (m * ‖U.2‖) ^ 2 = m ^ 2 * (c ^ 2 + ‖U.2‖ ^ 2) := by ring
          _ = (m * U.1) ^ 2 := by rw [← hU_sq]; ring
      rw [energy_def, harg, Real.sqrt_sq (mul_nonneg hm.le hU0.le)]
    rw [minkowskiInner_def, fourMomentum_fst, fourMomentum_snd, hE_eq, real_inner_smul_left,
      real_inner_self_eq_norm_sq, mul_assoc, ← sq, hU_sq]
    ring

/-- Relativistic Cauchy–Schwarz inequality for two future four-velocities:
`c^2 ≤ minkowskiInner U V`. -/
theorem minkowskiInner_fourVelocity_ge {c : ℝ} (hc : 0 < c) {U V : Vec4}
    (hU0 : 0 < U.1) (hV0 : 0 < V.1) (hU : minkowskiInner U U = c ^ 2)
    (hV : minkowskiInner V V = c ^ 2) : c ^ 2 ≤ minkowskiInner U V := by
  have hU1 : U.1 = Real.sqrt ((c * 1) ^ 2 + ‖U.2‖ ^ 2) := by
    simpa using fst_eq_sqrt_of_minkowskiInner_eq hU0.le hU
  have hU_eq : U = fourMomentum c 1 U.2 := Prod.ext hU1 rfl
  rw [hU_eq]
  simpa using minkowskiInner_fourMomentum_ge hc one_pos hV0 hV U.2

/-! ### Macroscopic Moments and Eckart Frame -/

/-- Partial particle four-flow `N_i^μ = c ∫ p_i^μ f_i dp_i / p_i^0`. -/
def particleFourFlow (c m : ℝ) (f : Mom → ℝ) : Vec4 :=
  (c * ∫ p : Mom, f p, c • ∫ p : Mom, (f p / energy c m p) • p)

/-- Unfolding identity for `particleFourFlow`. -/
theorem particleFourFlow_def (c m : ℝ) (f : Mom → ℝ) :
    particleFourFlow c m f = (c * ∫ p : Mom, f p, c • ∫ p : Mom, (f p / energy c m p) • p) :=
  rfl

/-- Time component of `particleFourFlow`. -/
@[simp] theorem particleFourFlow_fst (c m : ℝ) (f : Mom → ℝ) :
    (particleFourFlow c m f).1 = c * ∫ p : Mom, f p := rfl

/-- Spatial component of `particleFourFlow`. -/
@[simp] theorem particleFourFlow_snd (c m : ℝ) (f : Mom → ℝ) :
    (particleFourFlow c m f).2 = c • ∫ p : Mom, (f p / energy c m p) • p := rfl

/-- Integrability of `f p / energy c m p` from integrability of `f`. -/
theorem integrable_div_energy {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {f : Mom → ℝ}
    (hf : Integrable f) : Integrable (fun p : Mom ↦ f p / energy c m p) := by
  refine Integrable.mono' (hf.norm.div_const (c * m)) ?_ ?_
  · have hinv : AEStronglyMeasurable (fun p : Mom ↦ (energy c m p)⁻¹) volume :=
      (continuousOn_inv₀.comp_continuous (continuous_energy c m)
        fun p ↦ (energy_pos hc hm p).ne').aestronglyMeasurable
    simpa only [div_eq_mul_inv] using hf.aestronglyMeasurable.fun_mul hinv
  · filter_upwards with p
    have he := mul_le_energy hc.le hm.le p
    have he0 := energy_pos hc hm p
    change ‖f p / energy c m p‖ ≤ ‖f p‖ / (c * m)
    simp only [Real.norm_eq_abs, abs_div, abs_of_pos he0]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hc hm) he

/-- Integrability of `(f p / energy c m p) • p` from integrability of `f`. -/
theorem integrable_smul_div_energy {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {f : Mom → ℝ}
    (hf : Integrable f) : Integrable (fun p : Mom ↦ (f p / energy c m p) • p) := by
  refine Integrable.mono' hf.norm ?_ ?_
  · have hinv : AEStronglyMeasurable (fun p : Mom ↦ (energy c m p)⁻¹) volume :=
      (continuousOn_inv₀.comp_continuous (continuous_energy c m)
        fun p ↦ (energy_pos hc hm p).ne').aestronglyMeasurable
    have hm' : AEStronglyMeasurable (fun p : Mom ↦ f p / energy c m p) volume := by
      simpa only [div_eq_mul_inv] using hf.aestronglyMeasurable.fun_mul hinv
    exact hm'.fun_smul (aestronglyMeasurable_id (μ := (volume : Measure Mom)))
  · filter_upwards with p
    have he0 := energy_pos hc hm p
    have hle : ‖p‖ / energy c m p ≤ 1 := (div_le_one he0).mpr (norm_le_energy c m p)
    change ‖(f p / energy c m p) • p‖ ≤ ‖f p‖
    simp only [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos he0]
    calc
      |f p| / energy c m p * ‖p‖ = |f p| * (‖p‖ / energy c m p) := by ring
      _ ≤ |f p| * 1 := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = |f p| := mul_one _

/-- Equivalence of integrability of `(f p / energy c m p) • fourMomentum c m p` and `f`. -/
theorem integrable_fourMomentum_smul_iff {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {f : Mom → ℝ} :
    Integrable (fun p : Mom ↦ (f p / energy c m p) • fourMomentum c m p) ↔ Integrable f := by
  constructor
  · intro h
    refine h.fst.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    simp [fourMomentum_fst, div_mul_cancel₀ _ (energy_pos hc hm p).ne']
  · intro hf
    refine (hf.congr (Filter.Eventually.of_forall fun p ↦ ?_)).prodMk
      (integrable_smul_div_energy hc hm hf)
    simp [fourMomentum_fst, div_mul_cancel₀ _ (energy_pos hc hm p).ne']

/-- Vector-integral representation `N_i = c • ∫ (f / p⁰) • fourMomentum`. -/
theorem particleFourFlow_eq_integral {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {f : Mom → ℝ}
    (hf : Integrable f) :
    particleFourFlow c m f = c • ∫ p : Mom, (f p / energy c m p) • fourMomentum c m p := by
  have hint := (integrable_fourMomentum_smul_iff hc hm).mpr hf
  refine Prod.ext ?_ ?_
  · have hfst := (ContinuousLinearMap.fst ℝ ℝ Mom).integral_comp_comm hint
    simp only [ContinuousLinearMap.coe_fst'] at hfst
    change c * ∫ p : Mom, f p = c * (∫ p : Mom, (f p / energy c m p) • fourMomentum c m p).1
    rw [← hfst]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦
      (div_mul_cancel₀ (f p) (energy_pos hc hm p).ne').symm)
  · have hsnd := (ContinuousLinearMap.snd ℝ ℝ Mom).integral_comp_comm hint
    simp only [ContinuousLinearMap.coe_snd'] at hsnd
    change c • ∫ p : Mom, (f p / energy c m p) • p =
      c • (∫ p : Mom, (f p / energy c m p) • fourMomentum c m p).2
    rw [← hsnd]; rfl

/-- Coordinatewise representation of `particleFourFlow`. -/
theorem vec4Coord_particleFourFlow {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {f : Mom → ℝ}
    (hf : Integrable f) (μ : Fin 4) :
    vec4Coord (particleFourFlow c m f) μ =
      c * ∫ p : Mom, vec4Coord (fourMomentum c m p) μ * f p / energy c m p := by
  rw [particleFourFlow_eq_integral hc hm hf, vec4Coord_smul,
    vec4Coord_integral ((integrable_fourMomentum_smul_iff hc hm).mpr hf)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [vec4Coord_smul]; ring

/-- Almost-everywhere congruence for `particleFourFlow`. -/
theorem particleFourFlow_congr_ae {c m : ℝ} {f g : Mom → ℝ} (h : f =ᵐ[volume] g) :
    particleFourFlow c m f = particleFourFlow c m g := by
  refine Prod.ext (congrArg (c * ·) (integral_congr_ae h)) (congrArg (c • ·) (integral_congr_ae ?_))
  filter_upwards [h] with p hp; simp [hp]

/-- Additivity of `particleFourFlow` for integrable distributions. -/
theorem particleFourFlow_add {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {f g : Mom → ℝ}
    (hf : Integrable f) (hg : Integrable g) :
    particleFourFlow c m (f + g) = particleFourFlow c m f + particleFourFlow c m g := by
  refine Prod.ext ?_ ?_
  · simp only [particleFourFlow_fst, Prod.fst_add, Pi.add_apply, integral_add hf hg]; ring
  · simp only [particleFourFlow_snd, Prod.snd_add, Pi.add_apply]
    have hsum : (fun p : Mom ↦ ((f p + g p) / energy c m p) • p) =
        (fun p : Mom ↦ (f p / energy c m p) • p + (g p / energy c m p) • p) :=
      funext fun p ↦ by rw [add_div, add_smul]
    rw [hsum, integral_add (integrable_smul_div_energy hc hm hf)
      (integrable_smul_div_energy hc hm hg), smul_add]

/-- Scalar homogeneity of `particleFourFlow`. -/
theorem particleFourFlow_smul (c m r : ℝ) (f : Mom → ℝ) :
    particleFourFlow c m (r • f) = r • particleFourFlow c m f := by
  refine Prod.ext ?_ ?_
  · change c * ∫ p : Mom, r * f p = r * (c * ∫ p, f p)
    rw [integral_const_mul]; ring
  · change c • ∫ p : Mom, (r * f p / energy c m p) • p = r • (c • ∫ p, (f p / energy c m p) • p)
    have hfun : (fun p : Mom ↦ (r * f p / energy c m p) • p) =
        (fun p : Mom ↦ r • ((f p / energy c m p) • p)) :=
      funext fun p ↦ by rw [mul_div_assoc, mul_smul]
    rw [hfun, integral_smul, smul_comm]

/-- Total particle four-flow `N^μ = ∑ i, N_i^μ` of a gas mixture. -/
def totalParticleFourFlow {N : ℕ} (c : ℝ) (m : Fin N → ℝ) (f : Fin N → Mom → ℝ) : Vec4 :=
  ∑ i : Fin N, particleFourFlow c (m i) (f i)

/-- Unfolding identity for `totalParticleFourFlow`. -/
theorem totalParticleFourFlow_def {N : ℕ} (c : ℝ) (m : Fin N → ℝ) (f : Fin N → Mom → ℝ) :
    totalParticleFourFlow c m f = ∑ i : Fin N, particleFourFlow c (m i) (f i) := rfl

/-- Partial energy-momentum tensor `T_i^{μν} = c ∫ p_i^μ p_i^ν f_i dp_i / p_i^0`. -/
def energyMomentumTensor (c m : ℝ) (f : Mom → ℝ) (μ ν : Fin 4) : ℝ :=
  c * ∫ p : Mom,
    vec4Coord (fourMomentum c m p) μ * vec4Coord (fourMomentum c m p) ν * f p / energy c m p

/-- Unfolding identity for `energyMomentumTensor`. -/
theorem energyMomentumTensor_def (c m : ℝ) (f : Mom → ℝ) (μ ν : Fin 4) :
    energyMomentumTensor c m f μ ν =
      c * ∫ p : Mom,
        vec4Coord (fourMomentum c m p) μ * vec4Coord (fourMomentum c m p) ν * f p / energy c m p :=
  rfl

/-- Symmetry `T_i^{μν} = T_i^{νμ}` of the partial energy-momentum tensor. -/
theorem energyMomentumTensor_symm (c m : ℝ) (f : Mom → ℝ) (μ ν : Fin 4) :
    energyMomentumTensor c m f μ ν = energyMomentumTensor c m f ν μ := by
  simp only [energyMomentumTensor_def]
  exact congrArg (c * ·) (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by ring))

/-- Total energy-momentum tensor `T^{μν} = ∑ i, T_i^{μν}` of a gas mixture. -/
def totalEnergyMomentumTensor {N : ℕ} (c : ℝ) (m : Fin N → ℝ)
    (f : Fin N → Mom → ℝ) (μ ν : Fin 4) : ℝ :=
  ∑ i : Fin N, energyMomentumTensor c (m i) (f i) μ ν

/-- Unfolding identity for `totalEnergyMomentumTensor`. -/
theorem totalEnergyMomentumTensor_def {N : ℕ} (c : ℝ) (m : Fin N → ℝ)
    (f : Fin N → Mom → ℝ) (μ ν : Fin 4) :
    totalEnergyMomentumTensor c m f μ ν = ∑ i : Fin N, energyMomentumTensor c (m i) (f i) μ ν :=
  rfl

/-- Symmetry `T^{μν} = T^{νμ}` of the total energy-momentum tensor. -/
theorem totalEnergyMomentumTensor_symm {N : ℕ} (c : ℝ) (m : Fin N → ℝ)
    (f : Fin N → Mom → ℝ) (μ ν : Fin 4) :
    totalEnergyMomentumTensor c m f μ ν = totalEnergyMomentumTensor c m f ν μ := by
  simp only [totalEnergyMomentumTensor_def, energyMomentumTensor_symm]

/-- Eckart macroscopic number density `n_i = √((∫ f_i dp)² - ‖∫ (f_i / p⁰) p dp‖²)`. -/
def eckartDensity (c m : ℝ) (f : Mom → ℝ) : ℝ :=
  Real.sqrt ((∫ p : Mom, f p) ^ 2 - ‖∫ p : Mom, (f p / energy c m p) • p‖ ^ 2)

/-- Unfolding identity for `eckartDensity`. -/
theorem eckartDensity_def (c m : ℝ) (f : Mom → ℝ) :
    eckartDensity c m f =
      Real.sqrt ((∫ p : Mom, f p) ^ 2 - ‖∫ p : Mom, (f p / energy c m p) • p‖ ^ 2) := rfl

/-- Eckart macroscopic density is nonnegative. -/
theorem eckartDensity_nonneg (c m : ℝ) (f : Mom → ℝ) : 0 ≤ eckartDensity c m f :=
  Real.sqrt_nonneg _

/-- Minkowski norm squared of the partial particle four-flow. -/
theorem minkowskiInner_particleFourFlow_eq (c m : ℝ) (f : Mom → ℝ) :
    minkowskiInner (particleFourFlow c m f) (particleFourFlow c m f) =
      c ^ 2 * ((∫ p : Mom, f p) ^ 2 - ‖∫ p : Mom, (f p / energy c m p) • p‖ ^ 2) := by
  rw [minkowskiInner_def, particleFourFlow_fst, particleFourFlow_snd, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Relation `n_i = c⁻¹ √(N_i^μ N_{iμ})` for `0 < c`. -/
theorem eckartDensity_eq_inv_mul_sqrt_minkowskiInner {c : ℝ} (hc : 0 < c) (m : ℝ)
    (f : Mom → ℝ) :
    eckartDensity c m f =
      c⁻¹ * Real.sqrt (minkowskiInner (particleFourFlow c m f) (particleFourFlow c m f)) := by
  rw [eckartDensity_def, minkowskiInner_particleFourFlow_eq, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc.le, inv_mul_cancel_left₀ hc.ne']

/-- Eckart macroscopic four-velocity `U_i = n_i⁻¹ • N_i`. -/
def eckartFourVelocity (c m : ℝ) (f : Mom → ℝ) : Vec4 :=
  (eckartDensity c m f)⁻¹ • particleFourFlow c m f

/-- Unfolding identity for `eckartFourVelocity`. -/
theorem eckartFourVelocity_def (c m : ℝ) (f : Mom → ℝ) :
    eckartFourVelocity c m f = (eckartDensity c m f)⁻¹ • particleFourFlow c m f := rfl

/-- Partial entropy four-flow `-kc ∫ p^μ f ln(f h³ / g) dp / p⁰` of a single species. -/
def partialEntropyFourFlow (k h g c m : ℝ) (f : Mom → ℝ) : Vec4 :=
  (-k) • particleFourFlow c m (fun p ↦ f p * Real.log (f p * h ^ 3 / g))

/-- Unfolding identity for `partialEntropyFourFlow`. -/
theorem partialEntropyFourFlow_def (k h g c m : ℝ) (f : Mom → ℝ) :
    partialEntropyFourFlow k h g c m f =
      (-k) • particleFourFlow c m (fun p ↦ f p * Real.log (f p * h ^ 3 / g)) := rfl

/-- Vector-integral representation of `partialEntropyFourFlow`. -/
theorem partialEntropyFourFlow_eq_integral {k h g c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {f : Mom → ℝ} (hf : Integrable (fun p : Mom ↦ f p * Real.log (f p * h ^ 3 / g))) :
    partialEntropyFourFlow k h g c m f =
      (-k * c) • ∫ p : Mom,
        (f p * Real.log (f p * h ^ 3 / g) / energy c m p) • fourMomentum c m p := by
  rw [partialEntropyFourFlow_def, particleFourFlow_eq_integral hc hm hf, smul_smul]

/-- Total entropy four-flow `S^μ` of a gas mixture. -/
def entropyFourFlow {N : ℕ} (k h c : ℝ) (g m : Fin N → ℝ) (f : Fin N → Mom → ℝ) : Vec4 :=
  ∑ i : Fin N, partialEntropyFourFlow k h (g i) c (m i) (f i)

/-- Unfolding identity for `entropyFourFlow`. -/
theorem entropyFourFlow_def {N : ℕ} (k h c : ℝ) (g m : Fin N → ℝ) (f : Fin N → Mom → ℝ) :
    entropyFourFlow k h c g m f = ∑ i : Fin N, partialEntropyFourFlow k h (g i) c (m i) (f i) :=
  rfl

/-! ### Positivity and Timelike Closure for Distribution Moments -/

/-- An integrable function that is nonnegative a.e. and not equal to `0` a.e. has strictly
positive integral. -/
theorem integral_pos_of_nonneg_ae_ne_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf_int : Integrable f μ) (hf_nn : 0 ≤ᵐ[μ] f) (hf_ne : ¬ (f =ᵐ[μ] 0)) :
    0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae hf_nn hf_int]
  refine pos_iff_ne_zero.mpr fun hsupp ↦ hf_ne ?_
  simpa [Filter.EventuallyEq, ae_iff, Function.support] using hsupp

/-- A nonnegative, integrable, a.e.-nonzero distribution satisfies `0 < ∫ f / p⁰ dp`. -/
theorem integral_div_energy_pos {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {f : Mom → ℝ}
    (hf_int : Integrable f) (hf_nn : 0 ≤ᵐ[volume] f) (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    0 < ∫ p : Mom, f p / energy c m p := by
  refine integral_pos_of_nonneg_ae_ne_zero (integrable_div_energy hc hm hf_int) ?_ ?_
  · filter_upwards [hf_nn] with p hp; exact div_nonneg hp (energy_nonneg c m p)
  · intro hzero; refine hf_ne ?_; filter_upwards [hzero] with p hp
    exact (div_eq_zero_iff.mp hp).resolve_right (energy_pos hc hm p).ne'

/-- Strict timelike bound `‖∫ (f / p⁰) • p dp‖ < ∫ f dp` for a nonnegative, integrable,
a.e.-nonzero momentum distribution. -/
theorem norm_integral_div_energy_lt_integral {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {f : Mom → ℝ} (hf_int : Integrable f) (hf_nn : 0 ≤ᵐ[volume] f)
    (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    ‖∫ p : Mom, (f p / energy c m p) • p‖ < ∫ p : Mom, f p := by
  have hsnd_int := integrable_smul_div_energy hc hm hf_int
  have hnorm_le :
      ‖∫ p : Mom, (f p / energy c m p) • p‖ ≤ ∫ p : Mom, ‖(f p / energy c m p) • p‖ :=
    norm_integral_le_integral_norm _
  have hdiff_nn : 0 ≤ᵐ[volume] fun p : Mom ↦ f p - ‖(f p / energy c m p) • p‖ := by
    filter_upwards [hf_nn] with p hp
    simp only [Pi.zero_apply] at hp ⊢
    have he0 := energy_pos hc hm p
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos he0, abs_of_nonneg hp]
    have hlt : ‖p‖ / energy c m p ≤ 1 := (div_le_one he0).mpr (norm_le_energy c m p)
    nlinarith [show f p / energy c m p * ‖p‖ = f p * (‖p‖ / energy c m p) by ring]
  have hdiff_ne : ¬ ((fun p : Mom ↦ f p - ‖(f p / energy c m p) • p‖) =ᵐ[volume] 0) := by
    intro hzero; refine hf_ne ?_; filter_upwards [hf_nn, hzero] with p hp hzp
    simp only [Pi.zero_apply] at hp hzp ⊢
    have he0 := energy_pos hc hm p
    have hlt : ‖p‖ / energy c m p < 1 := (div_lt_one he0).mpr (norm_lt_energy hc hm p)
    rw [sub_eq_zero, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos he0, abs_of_nonneg hp] at hzp
    have hfac : f p * (1 - ‖p‖ / energy c m p) = 0 := by
      have : f p - f p / energy c m p * ‖p‖ = f p * (1 - ‖p‖ / energy c m p) := by ring
      linarith
    exact (mul_eq_zero.mp hfac).resolve_right (by linarith)
  have hpos := integral_pos_of_nonneg_ae_ne_zero (hf_int.sub hsnd_int.norm) hdiff_nn hdiff_ne
  change 0 < ∫ p : Mom, f p - ‖(f p / energy c m p) • p‖ at hpos
  rw [integral_sub hf_int hsnd_int.norm] at hpos; linarith

/-- Positivity of the zeroth component of `particleFourFlow`. -/
theorem particleFourFlow_fst_pos {c : ℝ} (hc : 0 < c) (m : ℝ) {f : Mom → ℝ}
    (hf_int : Integrable f) (hf_nn : 0 ≤ᵐ[volume] f) (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    0 < (particleFourFlow c m f).1 :=
  mul_pos hc (integral_pos_of_nonneg_ae_ne_zero hf_int hf_nn hf_ne)

/-- Strict future-cone condition `‖N_i.2‖ < N_i.1` for `particleFourFlow`. -/
theorem norm_particleFourFlow_snd_lt_fst {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {f : Mom → ℝ}
    (hf_int : Integrable f) (hf_nn : 0 ≤ᵐ[volume] f) (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    ‖(particleFourFlow c m f).2‖ < (particleFourFlow c m f).1 := by
  rw [particleFourFlow_fst, particleFourFlow_snd, norm_smul, Real.norm_of_nonneg hc.le]
  exact mul_lt_mul_of_pos_left (norm_integral_div_energy_lt_integral hc hm hf_int hf_nn hf_ne) hc

/-- Positivity of `minkowskiInner (particleFourFlow c m f) (particleFourFlow c m f)`. -/
theorem minkowskiInner_particleFourFlow_pos {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {f : Mom → ℝ}
    (hf_int : Integrable f) (hf_nn : 0 ≤ᵐ[volume] f) (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    0 < minkowskiInner (particleFourFlow c m f) (particleFourFlow c m f) := by
  have hlt := norm_particleFourFlow_snd_lt_fst hc hm hf_int hf_nn hf_ne
  rw [minkowskiInner_def, real_inner_self_eq_norm_sq, ← sq, sub_pos]
  exact (sq_lt_sq₀ (norm_nonneg _) (particleFourFlow_fst_pos hc m hf_int hf_nn hf_ne).le).mpr hlt

/-- Positivity of the Eckart number density `n_i`. -/
theorem eckartDensity_pos {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {f : Mom → ℝ}
    (hf_int : Integrable f) (hf_nn : 0 ≤ᵐ[volume] f) (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    0 < eckartDensity c m f := by
  rw [eckartDensity_eq_inv_mul_sqrt_minkowskiInner hc]
  exact mul_pos (inv_pos.mpr hc)
    (Real.sqrt_pos.mpr (minkowskiInner_particleFourFlow_pos hc hm hf_int hf_nn hf_ne))

/-- Eckart decomposition `N_i = n_i • U_i`. -/
theorem eckartDensity_smul_eckartFourVelocity {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {f : Mom → ℝ}
    (hf_int : Integrable f) (hf_nn : 0 ≤ᵐ[volume] f) (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    eckartDensity c m f • eckartFourVelocity c m f = particleFourFlow c m f := by
  have hn0 := (eckartDensity_pos hc hm hf_int hf_nn hf_ne).ne'
  rw [eckartFourVelocity_def, smul_smul, mul_inv_cancel₀ hn0, one_smul]

/-- Positivity of the zeroth component of the Eckart four-velocity `U_i`. -/
theorem eckartFourVelocity_fst_pos {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {f : Mom → ℝ}
    (hf_int : Integrable f) (hf_nn : 0 ≤ᵐ[volume] f) (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    0 < (eckartFourVelocity c m f).1 :=
  mul_pos (inv_pos.mpr (eckartDensity_pos hc hm hf_int hf_nn hf_ne))
    (particleFourFlow_fst_pos hc m hf_int hf_nn hf_ne)

/-- Constant Minkowski length `minkowskiInner U_i U_i = c^2` of the Eckart four-velocity. -/
theorem minkowskiInner_eckartFourVelocity_self {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {f : Mom → ℝ}
    (hf_int : Integrable f) (hf_nn : 0 ≤ᵐ[volume] f) (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    minkowskiInner (eckartFourVelocity c m f) (eckartFourVelocity c m f) = c ^ 2 := by
  have hm_pos := minkowskiInner_particleFourFlow_pos hc hm hf_int hf_nn hf_ne
  rw [eckartFourVelocity_def, minkowskiInner_smul_left, minkowskiInner_smul_right,
    eckartDensity_eq_inv_mul_sqrt_minkowskiInner hc]
  field_simp [hc.ne', hm_pos.ne']
  exact (Real.sq_sqrt hm_pos.le).symm

/-- Time component formula `U_i^0 = √(c^2 + ‖U_i‖^2)` for the Eckart four-velocity. -/
theorem eckartFourVelocity_fst_eq {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {f : Mom → ℝ}
    (hf_int : Integrable f) (hf_nn : 0 ≤ᵐ[volume] f) (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    (eckartFourVelocity c m f).1 = Real.sqrt (c ^ 2 + ‖(eckartFourVelocity c m f).2‖ ^ 2) :=
  fst_eq_sqrt_of_minkowskiInner_eq
    (eckartFourVelocity_fst_pos hc hm hf_int hf_nn hf_ne).le
    (minkowskiInner_eckartFourVelocity_self hc hm hf_int hf_nn hf_ne)

/-- Integral representation `n_i = c⁻¹ ∫ p_i^μ U_{iμ} f_i dp_i / p_i^0` of the Eckart density. -/
theorem eckartDensity_eq_integral_minkowskiInner {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {f : Mom → ℝ} (hf_int : Integrable f) (hf_nn : 0 ≤ᵐ[volume] f)
    (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    eckartDensity c m f =
      c⁻¹ * ∫ p : Mom,
        minkowskiInner (fourMomentum c m p) (eckartFourVelocity c m f) * f p / energy c m p := by
  have hint := (integrable_fourMomentum_smul_iff hc hm).mpr hf_int
  let L : Vec4 →L[ℝ] ℝ :=
    (eckartFourVelocity c m f).1 • ContinuousLinearMap.fst ℝ ℝ Mom -
      (innerSL ℝ (eckartFourVelocity c m f).2).comp (ContinuousLinearMap.snd ℝ ℝ Mom)
  have hL : ∀ v : Vec4, L v = minkowskiInner v (eckartFourVelocity c m f) := fun v ↦ by
    simp [L, minkowskiInner_def, real_inner_comm]; ring
  have hcomm := L.integral_comp_comm hint
  simp only [hL] at hcomm
  have heq : (∫ p : Mom, minkowskiInner ((f p / energy c m p) • fourMomentum c m p)
      (eckartFourVelocity c m f)) =
      ∫ p : Mom, minkowskiInner (fourMomentum c m p) (eckartFourVelocity c m f) *
        f p / energy c m p := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [minkowskiInner_smul_left]; ring
  rw [← heq, hcomm]
  have hU_int : ∫ p : Mom, (f p / energy c m p) • fourMomentum c m p =
      c⁻¹ • particleFourFlow c m f := by
    rw [particleFourFlow_eq_integral hc hm hf_int, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  rw [hU_int, minkowskiInner_smul_left,
    ← eckartDensity_smul_eckartFourVelocity hc hm hf_int hf_nn hf_ne,
    minkowskiInner_smul_left, minkowskiInner_eckartFourVelocity_self hc hm hf_int hf_nn hf_ne]
  field_simp [hc.ne']

/-- Strict lower bound `c * m * ∫ f / p⁰ dp < n_i` for an integrable, nonnegative, a.e.-nonzero
distribution. -/
theorem mul_integral_div_energy_lt_eckartDensity {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {f : Mom → ℝ} (hf_int : Integrable f) (hf_nn : 0 ≤ᵐ[volume] f)
    (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    c * m * ∫ p : Mom, f p / energy c m p < eckartDensity c m f := by
  have hU0 := eckartFourVelocity_fst_pos hc hm hf_int hf_nn hf_ne
  have hUU := minkowskiInner_eckartFourVelocity_self hc hm hf_int hf_nn hf_ne
  have hn := eckartDensity_eq_integral_minkowskiInner hc hm hf_int hf_nn hf_ne
  let U := eckartFourVelocity c m f
  let g1 : Mom → ℝ := fun p ↦ minkowskiInner (fourMomentum c m p) U * f p / energy c m p
  let g2 : Mom → ℝ := fun p ↦ (m * c ^ 2) * (f p / energy c m p)
  have hdiv_int := integrable_div_energy hc hm hf_int
  have hg1_int : Integrable g1 := by
    let L : Vec4 →L[ℝ] ℝ :=
      U.1 • ContinuousLinearMap.fst ℝ ℝ Mom -
        (innerSL ℝ U.2).comp (ContinuousLinearMap.snd ℝ ℝ Mom)
    have hL : ∀ p : Mom, L ((f p / energy c m p) • fourMomentum c m p) = g1 p := fun p ↦ by
      simp [L, g1, minkowskiInner_def, real_inner_comm]; ring
    simpa only [hL] using L.integrable_comp ((integrable_fourMomentum_smul_iff hc hm).mpr hf_int)
  have hfac : ∀ p : Mom, g1 p - g2 p =
      (minkowskiInner (fourMomentum c m p) U - m * c ^ 2) * (f p / energy c m p) := fun p ↦ by
    simp only [g1, g2]; ring
  have hg_nn : 0 ≤ᵐ[volume] (g1 - g2) := by
    filter_upwards [hf_nn] with p hp
    change 0 ≤ g1 p - g2 p; rw [hfac]
    exact mul_nonneg (sub_nonneg.mpr (minkowskiInner_fourMomentum_ge hc hm hU0 hUU p))
      (div_nonneg hp (energy_nonneg c m p))
  have hae_ne : ∀ᵐ p ∂(volume : Measure Mom), p ≠ m • U.2 := by
    have hs : (volume : Measure Mom) {m • U.2} = 0 := measure_singleton _
    simp [ae_iff, hs]
  have hg_ne : ¬ ((g1 - g2) =ᵐ[volume] 0) := by
    intro hzero; refine hf_ne ?_; filter_upwards [hzero, hae_ne] with p hzp hne
    have hgt := (minkowskiInner_fourMomentum_gt_iff hc hm hU0 hUU p).mpr hne
    change g1 p - g2 p = 0 at hzp; rw [hfac] at hzp
    exact (div_eq_zero_iff.mp ((mul_eq_zero.mp hzp).resolve_left
      (sub_pos.mpr hgt).ne')).resolve_right (energy_pos hc hm p).ne'
  have hg_pos := integral_pos_of_nonneg_ae_ne_zero (hg1_int.sub (hdiv_int.const_mul _)) hg_nn hg_ne
  change 0 < ∫ p : Mom, g1 p - (m * c ^ 2) * (f p / energy c m p) at hg_pos
  rw [integral_sub hg1_int (hdiv_int.const_mul _), integral_const_mul, sub_pos] at hg_pos
  calc
    c * m * ∫ p : Mom, f p / energy c m p
        = c⁻¹ * (m * c ^ 2 * ∫ p : Mom, f p / energy c m p) := by field_simp [hc.ne']
    _ < c⁻¹ * ∫ p : Mom, g1 p := mul_lt_mul_of_pos_left hg_pos (inv_pos.mpr hc)
    _ = eckartDensity c m f := hn.symm

/-- Scaling a strict future-cone vector by a positive scalar preserves `‖v.2‖ < v.1`. -/
theorem norm_smul_snd_lt_smul_fst {a : ℝ} (ha : 0 < a) {v : Vec4} (hv : ‖v.2‖ < v.1) :
    ‖(a • v).2‖ < (a • v).1 := by
  change ‖a • v.2‖ < a * v.1
  rw [norm_smul, Real.norm_of_nonneg ha.le]
  exact mul_lt_mul_of_pos_left hv ha

/-- Finite nonempty sums of strict future-cone vectors lie in the strict future cone. -/
theorem norm_sum_snd_lt_sum_fst {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {v : ι → Vec4}
    (hv : ∀ i ∈ s, ‖(v i).2‖ < (v i).1) :
    ‖(∑ i ∈ s, v i).2‖ < (∑ i ∈ s, v i).1 := by
  rw [Prod.snd_sum, Prod.fst_sum]
  exact (norm_sum_le s (fun i ↦ (v i).2)).trans_lt (Finset.sum_lt_sum_of_nonempty hs hv)

/-- Finite nonempty sums of strict future-cone vectors have positive time component and positive
Minkowski square. -/
theorem minkowskiInner_sum_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {v : ι → Vec4}
    (hv : ∀ i ∈ s, ‖(v i).2‖ < (v i).1) :
    0 < (∑ i ∈ s, v i).1 ∧ 0 < minkowskiInner (∑ i ∈ s, v i) (∑ i ∈ s, v i) := by
  have hlt := norm_sum_snd_lt_sum_fst hs hv
  have hpos : 0 < (∑ i ∈ s, v i).1 := (norm_nonneg _).trans_lt hlt
  refine ⟨hpos, ?_⟩
  rw [minkowskiInner_def, real_inner_self_eq_norm_sq, ← sq, sub_pos]
  exact (sq_lt_sq₀ (norm_nonneg _) hpos.le).mpr hlt

/-- Normalizing a future timelike vector `S` to `(c / √(S^μ S_μ)) • S` preserves positivity of
the zeroth component. -/
theorem normalizeTimelike_fst_pos {c : ℝ} (hc : 0 < c) {S : Vec4} (hS0 : 0 < S.1)
    (hS : 0 < minkowskiInner S S) :
    0 < ((c / Real.sqrt (minkowskiInner S S)) • S).1 :=
  mul_pos (div_pos hc (Real.sqrt_pos.mpr hS)) hS0

/-- Normalizing a timelike vector `S` with `0 < minkowskiInner S S` gives Minkowski square `c^2`. -/
theorem minkowskiInner_normalizeTimelike (c : ℝ) {S : Vec4} (hS : 0 < minkowskiInner S S) :
    minkowskiInner ((c / Real.sqrt (minkowskiInner S S)) • S)
      ((c / Real.sqrt (minkowskiInner S S)) • S) = c ^ 2 := by
  rw [minkowskiInner_smul_left, minkowskiInner_smul_right]
  have hsq : Real.sqrt (minkowskiInner S S) ^ 2 = minkowskiInner S S := Real.sq_sqrt hS.le
  field_simp [hS.ne']
  rw [hsq]

/-- Minkowski triangle-type lower bound for nonnegative combinations of future four-velocities. -/
theorem c_mul_sum_le_sqrt_minkowskiInner_sum {ι : Type*} {s : Finset ι} {c : ℝ} (hc : 0 < c)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) {U : ι → Vec4}
    (hU : ∀ i ∈ s, 0 < (U i).1 ∧ minkowskiInner (U i) (U i) = c ^ 2) :
    c * ∑ i ∈ s, a i ≤
      Real.sqrt (minkowskiInner (∑ i ∈ s, a i • U i) (∑ i ∈ s, a i • U i)) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [minkowskiInner_sum_left]
  simp_rw [minkowskiInner_sum_right, minkowskiInner_smul_left, minkowskiInner_smul_right]
  calc
    (c * ∑ i ∈ s, a i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, a i * (a j * c ^ 2) := by
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, a i * (a j * minkowskiInner (U i) (U j)) := by
      refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
      have hge := minkowskiInner_fourVelocity_ge hc (hU i hi).1 (hU j hj).1
        (hU i hi).2 (hU j hj).2
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hge (ha j hj)) (ha i hi)

/-! ### Lorentz Rest-Frame Boost and Invariant Integration `dp / p⁰` -/

/-- Smooth Lorentz boost sending a future four-velocity `U` (with `U^μ U_μ = c^2`) to `(c, 0)`,
regular everywhere including at `U.2 = 0`. -/
def restBoost (c : ℝ) (U v : Vec4) : Vec4 :=
  ((U.1 * v.1 - ⟪U.2, v.2⟫_ℝ) / c,
    v.2 + (⟪U.2, v.2⟫_ℝ / (c * (U.1 + c)) - v.1 / c) • U.2)

/-- Unfolding identity for `restBoost`. -/
theorem restBoost_def (c : ℝ) (U v : Vec4) :
    restBoost c U v =
      ((U.1 * v.1 - ⟪U.2, v.2⟫_ℝ) / c,
        v.2 + (⟪U.2, v.2⟫_ℝ / (c * (U.1 + c)) - v.1 / c) • U.2) := rfl

/-- Time component of `restBoost`. -/
@[simp] theorem restBoost_fst (c : ℝ) (U v : Vec4) :
    (restBoost c U v).1 = (U.1 * v.1 - ⟪U.2, v.2⟫_ℝ) / c := rfl

/-- Spatial component of `restBoost`. -/
@[simp] theorem restBoost_snd (c : ℝ) (U v : Vec4) :
    (restBoost c U v).2 = v.2 + (⟪U.2, v.2⟫_ℝ / (c * (U.1 + c)) - v.1 / c) • U.2 := rfl

/-- `restBoost c U` maps `U` to the rest-frame four-velocity `(c, 0)`. -/
theorem restBoost_self {c : ℝ} (hc : 0 < c) {U : Vec4} (hU0 : 0 < U.1)
    (hU : minkowskiInner U U = c ^ 2) : restBoost c U U = (c, 0) := by
  have hinner : ⟪U.2, U.2⟫_ℝ = U.1 ^ 2 - c ^ 2 := by rw [minkowskiInner_def] at hU; linarith
  have hUc : U.1 + c ≠ 0 := (add_pos hU0 hc).ne'
  refine Prod.ext ?_ ?_
  · rw [restBoost_fst, hinner]; field_simp [hc.ne']; ring
  · rw [restBoost_snd, hinner]
    have hcoeff : (U.1 ^ 2 - c ^ 2) / (c * (U.1 + c)) - U.1 / c = -1 := by
      field_simp [hc.ne', hUc]; ring
    simp [hcoeff]

/-- `restBoost c U` preserves the `+---` Minkowski inner product. -/
theorem minkowskiInner_restBoost {c : ℝ} (hc : 0 < c) {U : Vec4} (hU0 : 0 < U.1)
    (hU : minkowskiInner U U = c ^ 2) (v w : Vec4) :
    minkowskiInner (restBoost c U v) (restBoost c U w) = minkowskiInner v w := by
  have hinner : ⟪U.2, U.2⟫_ℝ = U.1 ^ 2 - c ^ 2 := by rw [minkowskiInner_def] at hU; linarith
  have hUc : U.1 + c ≠ 0 := (add_pos hU0 hc).ne'
  rw [minkowskiInner_def, restBoost_fst, restBoost_fst, restBoost_snd, restBoost_snd]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm v.2 U.2, real_inner_comm w.2 U.2, hinner]
  rw [minkowskiInner_def]; field_simp [hc.ne', hUc]; ring

/-- Left-inverse identity for `restBoost` via `(U.1, -U.2)`. -/
theorem restBoost_symm_apply {c : ℝ} (hc : 0 < c) {U : Vec4} (hU0 : 0 < U.1)
    (hU : minkowskiInner U U = c ^ 2) (v : Vec4) :
    restBoost c (U.1, -U.2) (restBoost c U v) = v := by
  have hinner : ⟪U.2, U.2⟫_ℝ = U.1 ^ 2 - c ^ 2 := by rw [minkowskiInner_def] at hU; linarith
  have hUc : U.1 + c ≠ 0 := (add_pos hU0 hc).ne'
  refine Prod.ext ?_ ?_
  · simp only [restBoost_fst, restBoost_snd, inner_neg_left, inner_add_right,
      real_inner_smul_right, real_inner_comm v.2 U.2, hinner]
    field_simp [hc.ne', hUc]; ring
  · simp only [restBoost_snd, restBoost_fst, inner_neg_left, inner_add_right,
      real_inner_smul_right, hinner, smul_neg]
    rw [add_assoc, ← neg_smul, ← add_smul]
    refine add_eq_left.mpr (smul_eq_zero.mpr (Or.inl ?_))
    field_simp [hc.ne', hUc]; ring

/-- Right-inverse identity for `restBoost` via `(U.1, -U.2)`. -/
theorem restBoost_apply_symm {c : ℝ} (hc : 0 < c) {U : Vec4} (hU0 : 0 < U.1)
    (hU : minkowskiInner U U = c ^ 2) (v : Vec4) :
    restBoost c U (restBoost c (U.1, -U.2) v) = v := by
  have hU' : minkowskiInner (U.1, -U.2) (U.1, -U.2) = c ^ 2 := by
    simpa [minkowskiInner_def] using hU
  simpa only [neg_neg] using restBoost_symm_apply hc (U := (U.1, -U.2)) hU0 hU' v

/-- Image of a rest-frame vector `(a, 0)` under the inverse boost `restBoost c (U.1, -U.2)`. -/
theorem restBoost_eq_smul_of_snd_zero (c : ℝ) (U : Vec4) (a : ℝ) :
    restBoost c (U.1, -U.2) (a, 0) = (a / c) • U := by
  refine Prod.ext (by simp [restBoost_fst]; ring) ?_
  change 0 + (⟪-U.2, (0 : Mom)⟫_ℝ / (c * (U.1 + c)) - a / c) • -U.2 = (a / c) • U.2
  simp only [inner_zero_right, zero_div, zero_sub, zero_add, neg_smul, smul_neg, neg_neg]

/-- `restBoost c U` bundled as a linear equivalence `Vec4 ≃ₗ[ℝ] Vec4`. -/
def restBoostEquiv (c : ℝ) (hc : 0 < c) (U : Vec4) (hU0 : 0 < U.1)
    (hU : minkowskiInner U U = c ^ 2) : Vec4 ≃ₗ[ℝ] Vec4 where
  toFun := restBoost c U
  invFun := restBoost c (U.1, -U.2)
  left_inv := restBoost_symm_apply hc hU0 hU
  right_inv := restBoost_apply_symm hc hU0 hU
  map_add' v w := by
    refine Prod.ext ?_ ?_
    · simp only [restBoost_fst, Prod.fst_add, Prod.snd_add, inner_add_right]; ring
    · change v.2 + w.2 + (⟪U.2, v.2 + w.2⟫_ℝ / (c * (U.1 + c)) - (v.1 + w.1) / c) • U.2 =
        (v.2 + (⟪U.2, v.2⟫_ℝ / (c * (U.1 + c)) - v.1 / c) • U.2) +
          (w.2 + (⟪U.2, w.2⟫_ℝ / (c * (U.1 + c)) - w.1 / c) • U.2)
      rw [show ⟪U.2, v.2 + w.2⟫_ℝ / (c * (U.1 + c)) - (v.1 + w.1) / c =
          (⟪U.2, v.2⟫_ℝ / (c * (U.1 + c)) - v.1 / c) +
            (⟪U.2, w.2⟫_ℝ / (c * (U.1 + c)) - w.1 / c) by rw [inner_add_right]; ring,
        add_smul]; abel
  map_smul' r v := by
    refine Prod.ext ?_ ?_
    · change (U.1 * (r * v.1) - ⟪U.2, r • v.2⟫_ℝ) / c = r * ((U.1 * v.1 - ⟪U.2, v.2⟫_ℝ) / c)
      rw [real_inner_smul_right]; ring
    · change r • v.2 + (⟪U.2, r • v.2⟫_ℝ / (c * (U.1 + c)) - (r * v.1) / c) • U.2 =
        r • (v.2 + (⟪U.2, v.2⟫_ℝ / (c * (U.1 + c)) - v.1 / c) • U.2)
      rw [real_inner_smul_right,
        show r * ⟪U.2, v.2⟫_ℝ / (c * (U.1 + c)) - r * v.1 / c =
          r * (⟪U.2, v.2⟫_ℝ / (c * (U.1 + c)) - v.1 / c) by ring, ← smul_smul, smul_add]

/-- Forward evaluation of `restBoostEquiv`. -/
@[simp] theorem restBoostEquiv_apply (c : ℝ) (hc : 0 < c) (U : Vec4) (hU0 : 0 < U.1)
    (hU : minkowskiInner U U = c ^ 2) (v : Vec4) :
    restBoostEquiv c hc U hU0 hU v = restBoost c U v := rfl

/-- Inverse evaluation of `restBoostEquiv`. -/
@[simp] theorem restBoostEquiv_symm_apply (c : ℝ) (hc : 0 < c) (U : Vec4) (hU0 : 0 < U.1)
    (hU : minkowskiInner U U = c ^ 2) (v : Vec4) :
    (restBoostEquiv c hc U hU0 hU).symm v = restBoost c (U.1, -U.2) v := rfl

/-- Spatial momentum component of the boosted four-momentum `restBoost c U (fourMomentum c m p)`. -/
def boostMomentum (c m : ℝ) (U : Vec4) (p : Mom) : Mom :=
  (restBoost c U (fourMomentum c m p)).2

/-- Unfolding identity for `boostMomentum`. -/
theorem boostMomentum_def (c m : ℝ) (U : Vec4) (p : Mom) :
    boostMomentum c m U p = (restBoost c U (fourMomentum c m p)).2 := rfl

/-- Positivity of the zeroth component of the boosted four-momentum. -/
theorem restBoost_fourMomentum_fst_pos {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) (p : Mom) :
    0 < (restBoost c U (fourMomentum c m p)).1 := by
  rw [restBoost_fst, show U.1 * (fourMomentum c m p).1 - ⟪U.2, (fourMomentum c m p).2⟫_ℝ =
      minkowskiInner (fourMomentum c m p) U by simp [minkowskiInner_def, mul_comm, real_inner_comm]]
  exact div_pos ((mul_pos hm (sq_pos_of_pos hc)).trans_le
    (minkowskiInner_fourMomentum_ge hc hm hU0 hU p)) hc

/-- The boosted time component is the on-shell energy of `boostMomentum c m U p`. -/
theorem restBoost_fourMomentum_fst {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) (p : Mom) :
    (restBoost c U (fourMomentum c m p)).1 = energy c m (boostMomentum c m U p) := by
  have hpos := restBoost_fourMomentum_fst_pos hc hm hU0 hU p
  have hmink : minkowskiInner (restBoost c U (fourMomentum c m p))
      (restBoost c U (fourMomentum c m p)) = (c * m) ^ 2 := by
    rw [minkowskiInner_restBoost hc hU0 hU, minkowskiInner_fourMomentum_self]
  exact fst_eq_sqrt_of_minkowskiInner_eq hpos.le hmink

/-- The boosted four-momentum is on-shell. -/
theorem restBoost_fourMomentum {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) (p : Mom) :
    restBoost c U (fourMomentum c m p) = fourMomentum c m (boostMomentum c m U p) :=
  Prod.ext (restBoost_fourMomentum_fst hc hm hU0 hU p) rfl

/-- Minkowski pairing `U^μ p_μ` in terms of `c * energy c m (boostMomentum c m U p)`. -/
theorem minkowskiInner_U_fourMomentum {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) (p : Mom) :
    minkowskiInner U (fourMomentum c m p) = c * energy c m (boostMomentum c m U p) := by
  rw [← minkowskiInner_restBoost hc hU0 hU U (fourMomentum c m p),
    restBoost_self hc hU0 hU, restBoost_fourMomentum hc hm hU0 hU p, minkowskiInner_def]
  simp

/-- Left inverse of `boostMomentum c m U` is `boostMomentum c m (U.1, -U.2)`. -/
theorem boostMomentum_inv_left {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) (p : Mom) :
    boostMomentum c m (U.1, -U.2) (boostMomentum c m U p) = p := by
  have h := congrArg Prod.snd (restBoost_symm_apply hc hU0 hU (fourMomentum c m p))
  rw [restBoost_fourMomentum hc hm hU0 hU p] at h
  simpa [boostMomentum_def] using h

/-- Right inverse of `boostMomentum c m U` is `boostMomentum c m (U.1, -U.2)`. -/
theorem boostMomentum_inv_right {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) (q : Mom) :
    boostMomentum c m U (boostMomentum c m (U.1, -U.2) q) = q := by
  have hU0' : 0 < (U.1, -U.2).1 := hU0
  have hU' : minkowskiInner (U.1, -U.2) (U.1, -U.2) = c ^ 2 := by
    simpa [minkowskiInner_def] using hU
  simpa only [neg_neg] using boostMomentum_inv_left hc hm hU0' hU' q

/-- Bijectivity of `boostMomentum c m U : Mom → Mom`. -/
theorem boostMomentum_bijective {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) :
    Function.Bijective (boostMomentum c m U) := by
  refine ⟨fun p₁ p₂ hp ↦ ?_, fun q ↦ ⟨boostMomentum c m (U.1, -U.2) q, ?_⟩⟩
  · have h1 := boostMomentum_inv_left hc hm hU0 hU p₁
    have h2 := boostMomentum_inv_left hc hm hU0 hU p₂
    rw [hp] at h1; exact h1.symm.trans h2
  · exact boostMomentum_inv_right hc hm hU0 hU q

/-- Injectivity of `boostMomentum c m U`. -/
theorem boostMomentum_injective {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) :
    Function.Injective (boostMomentum c m U) :=
  (boostMomentum_bijective hc hm hU0 hU).injective

/-- The range of `boostMomentum c m U` is all of `Mom`. -/
theorem boostMomentum_range {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) :
    Set.range (boostMomentum c m U) = Set.univ :=
  (boostMomentum_bijective hc hm hU0 hU).surjective.range_eq

/-- Weight vector `w(p)` in the rank-one representation `id + rankOne U.2 w(p)` of the
momentum-boost Jacobian. -/
def boostMomWeight (c m : ℝ) (U : Vec4) (p : Mom) : Mom :=
  (c * (U.1 + c))⁻¹ • U.2 - (c * energy c m p)⁻¹ • p

/-- Fréchet derivative of `boostMomentum c m U` at `p`. -/
def boostMomFDeriv (c m : ℝ) (U : Vec4) (p : Mom) : Mom →L[ℝ] Mom :=
  ContinuousLinearMap.id ℝ Mom + InnerProductSpace.rankOne ℝ U.2 (boostMomWeight c m U p)

/-- Action of `boostMomFDeriv` on a tangent momentum vector `v`. -/
theorem boostMomFDeriv_apply (c m : ℝ) (U : Vec4) (p v : Mom) :
    boostMomFDeriv c m U p v =
      v + (⟪U.2, v⟫_ℝ / (c * (U.1 + c)) - ⟪p, v⟫_ℝ / (c * energy c m p)) • U.2 := by
  simp only [boostMomFDeriv, add_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.rankOne_apply, boostMomWeight, inner_sub_left, real_inner_smul_left]
  congr 1; congr 1; ring

/-- Fréchet differentiability of `boostMomentum c m U` with derivative `boostMomFDeriv c m U`. -/
theorem hasFDerivAt_boostMomentum {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (p : Mom) :
    HasFDerivAt (boostMomentum c m U) (boostMomFDeriv c m U p) p := by
  have hfun : boostMomentum c m U = fun q : Mom ↦
      q + (⟪U.2, q⟫_ℝ / (c * (U.1 + c)) - energy c m q / c) • U.2 :=
    funext fun q ↦ by simp [boostMomentum_def, restBoost_snd]
  have hid : HasFDerivAt (fun q : Mom ↦ q) (ContinuousLinearMap.id ℝ Mom) p := hasFDerivAt_id p
  have h1 : HasFDerivAt (fun q : Mom ↦ ⟪U.2, q⟫_ℝ) (innerSL ℝ U.2) p := (innerSL ℝ U.2).hasFDerivAt
  have hlin : HasFDerivAt (fun q : Mom ↦ ⟪U.2, q⟫_ℝ / (c * (U.1 + c)))
      ((c * (U.1 + c))⁻¹ • innerSL ℝ U.2) p := by
    simpa [div_eq_inv_mul] using h1.const_mul (c * (U.1 + c))⁻¹
  have hen : HasFDerivAt (fun q : Mom ↦ energy c m q / c)
      (c⁻¹ • ((energy c m p)⁻¹ • innerSL ℝ p)) p := by
    simpa [div_eq_inv_mul] using (hasFDerivAt_energy hc hm p).const_mul c⁻¹
  rw [hfun]
  refine (hid.add ((hlin.sub hen).smul_const U.2)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, boostMomFDeriv_apply]
  congr 1; congr 1; ring

/-- Determinant of `boostMomFDeriv c m U p` equals
`energy c m (boostMomentum c m U p) / energy c m p`. -/
theorem boostMomFDeriv_det {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) (p : Mom) :
    (boostMomFDeriv c m U p).det = energy c m (boostMomentum c m U p) / energy c m p := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let toLin := Matrix.toEuclideanLin (m := Fin 3) (n := Fin 3) (𝕜 := ℝ)
  have h1 : toLin (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      (ContinuousLinearMap.id ℝ Mom).toLinearMap := by
    change Matrix.toEuclideanLin 1 = LinearMap.id
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_one (v₁ := b)
  have h2 : toLin.symm (ContinuousLinearMap.id ℝ Mom).toLinearMap = 1 :=
    toLin.symm_apply_eq.mpr h1.symm
  have h3 : toLin.symm
      (InnerProductSpace.rankOne ℝ U.2 (boostMomWeight c m U p)).toLinearMap =
      Matrix.vecMulVec (U.2 : Fin 3 → ℝ) (boostMomWeight c m U p : Fin 3 → ℝ) := by
    simpa [toLin] using InnerProductSpace.symm_toEuclideanLin_rankOne
      (𝕜 := ℝ) (m := Fin 3) (n := Fin 3) U.2 (boostMomWeight c m U p)
  have hmat : toLin.symm (boostMomFDeriv c m U p).toLinearMap =
      1 + Matrix.replicateCol Unit (U.2 : Fin 3 → ℝ) *
        Matrix.replicateRow Unit (boostMomWeight c m U p : Fin 3 → ℝ) := by
    rw [boostMomFDeriv, ContinuousLinearMap.toLinearMap_add, map_add, h2, h3,
      Matrix.vecMulVec_eq Unit]
  have hdet_lm : (boostMomFDeriv c m U p).det =
      Matrix.det (toLin.symm (boostMomFDeriv c m U p).toLinearMap) := by
    change LinearMap.det (boostMomFDeriv c m U p).toLinearMap = _
    have happ := LinearMap.det_toLin b (toLin.symm (boostMomFDeriv c m U p).toLinearMap)
    rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal] at happ
    change LinearMap.det (toLin (toLin.symm (boostMomFDeriv c m U p).toLinearMap)) = _ at happ
    rwa [LinearEquiv.apply_symm_apply] at happ
  rw [hdet_lm, hmat, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hdot : (boostMomWeight c m U p : Fin 3 → ℝ) ⬝ᵥ (U.2 : Fin 3 → ℝ) =
      ⟪boostMomWeight c m U p, U.2⟫_ℝ := by simp [dotProduct, PiLp.inner_apply, mul_comm]
  have hinner : ⟪U.2, U.2⟫_ℝ = U.1 ^ 2 - c ^ 2 := by rw [minkowskiInner_def] at hU; linarith
  have hUc : U.1 + c ≠ 0 := (add_pos hU0 hc).ne'
  have he0 : energy c m p ≠ 0 := (energy_pos hc hm p).ne'
  have hfst : energy c m (boostMomentum c m U p) = (U.1 * energy c m p - ⟪U.2, p⟫_ℝ) / c := by
    rw [← restBoost_fourMomentum_fst hc hm hU0 hU p, restBoost_fst, fourMomentum_fst,
      fourMomentum_snd]
  rw [hdot, hfst]
  simp only [boostMomWeight, inner_sub_left, real_inner_smul_left, hinner, real_inner_comm p U.2]
  field_simp [hc.ne', hUc, he0]; ring

/-- Absolute Jacobian determinant `|det D(boostMomentum)(p)| = energy(...) / energy p`. -/
theorem abs_boostMomFDeriv_det {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) (p : Mom) :
    |(boostMomFDeriv c m U p).det| = energy c m (boostMomentum c m U p) / energy c m p := by
  rw [boostMomFDeriv_det hc hm hU0 hU p]
  exact abs_of_pos (div_pos (energy_pos hc hm _) (energy_pos hc hm p))

/-- Lorentz invariance of integrability under `dp / p⁰` (vector-valued). -/
theorem integrable_inv_energy_smul_comp_boostMomentum {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) (φ : Mom → F) :
    Integrable (fun p : Mom ↦ (energy c m p)⁻¹ • φ (boostMomentum c m U p)) ↔
      Integrable (fun q : Mom ↦ (energy c m q)⁻¹ • φ q) := by
  let g : Mom → F := fun q ↦ (energy c m q)⁻¹ • φ q
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (μ := volume)
    MeasurableSet.univ (fun p _ ↦ (hasFDerivAt_boostMomentum hc hm p).hasFDerivWithinAt)
    (boostMomentum_injective hc hm hU0 hU).injOn g
  have himg : boostMomentum c m U '' Set.univ = Set.univ := by
    rw [Set.image_univ, boostMomentum_range hc hm hU0 hU]
  rw [himg, integrableOn_univ, integrableOn_univ] at hiff
  refine Iff.trans ?_ hiff.symm
  refine integrable_congr (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [g]; rw [abs_boostMomFDeriv_det hc hm hU0 hU p, smul_smul]; congr 1
  field_simp [(energy_pos hc hm _).ne', (energy_pos hc hm p).ne']

/-- Lorentz invariance of the Bochner integral against `dp / p⁰` (vector-valued). -/
theorem integral_inv_energy_smul_comp_boostMomentum {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) (φ : Mom → F) :
    ∫ p : Mom, (energy c m p)⁻¹ • φ (boostMomentum c m U p) =
      ∫ q : Mom, (energy c m q)⁻¹ • φ q := by
  let g : Mom → F := fun q ↦ (energy c m q)⁻¹ • φ q
  have heq := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
    MeasurableSet.univ (fun p _ ↦ (hasFDerivAt_boostMomentum hc hm p).hasFDerivWithinAt)
    (boostMomentum_injective hc hm hU0 hU).injOn g
  have himg : boostMomentum c m U '' Set.univ = Set.univ := by
    rw [Set.image_univ, boostMomentum_range hc hm hU0 hU]
  rw [himg, setIntegral_univ, setIntegral_univ] at heq
  rw [heq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [g]; rw [abs_boostMomFDeriv_det hc hm hU0 hU p, smul_smul]; congr 1
  field_simp [(energy_pos hc hm _).ne', (energy_pos hc hm p).ne']

/-- Scalar version of Lorentz invariance of integrability under `dp / p⁰`. -/
theorem integrable_div_energy_comp_boostMomentum {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) (φ : Mom → ℝ) :
    Integrable (fun p : Mom ↦ φ (boostMomentum c m U p) / energy c m p) ↔
      Integrable (fun q : Mom ↦ φ q / energy c m q) := by
  simpa [div_eq_inv_mul, smul_eq_mul] using
    integrable_inv_energy_smul_comp_boostMomentum hc hm hU0 hU φ

/-- Scalar version of Lorentz invariance of the integral under `dp / p⁰`. -/
theorem integral_div_energy_comp_boostMomentum {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) (φ : Mom → ℝ) :
    ∫ p : Mom, φ (boostMomentum c m U p) / energy c m p =
      ∫ q : Mom, φ q / energy c m q := by
  simpa [div_eq_inv_mul, smul_eq_mul] using
    integral_inv_energy_smul_comp_boostMomentum hc hm hU0 hU φ

private theorem integrable_exp_neg_mul_abs {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ Real.exp (-b * |x|)) := by
  have hpos : IntegrableOn (fun x : ℝ ↦ Real.exp (-b * x)) (Set.Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (b := b)
      (by norm_num) zero_lt_one hb
  have hici : IntegrableOn (fun x : ℝ ↦ Real.exp (-b * |x|)) (Set.Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hpos.congr_fun (fun x hx ↦ by simp [abs_of_pos hx]) measurableSet_Ioi
  have hiio : IntegrableOn (fun x : ℝ ↦ Real.exp (-b * |x|)) (Set.Iio 0) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio 0 = Set.Ioi 0 := by ext x; simp
    rw [hpre]
    exact hpos.congr_fun (fun x hx ↦ by simp [abs_of_pos hx]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hiio, hici⟩

/-- Exponential decay in momentum norm `exp (-a * ‖p‖)` is integrable on `Mom` for `0 < a`. -/
theorem integrable_exp_neg_mul_norm {a : ℝ} (ha : 0 < a) :
    Integrable (fun p : Mom ↦ Real.exp (-a * ‖p‖)) := by
  have hprod : Integrable (fun v : Fin 3 → ℝ ↦ ∏ i : Fin 3, Real.exp (-(a / 3) * |v i|)) :=
    Integrable.fintype_prod (f := fun (_ : Fin 3) (x : ℝ) ↦ Real.exp (-(a / 3) * |x|))
      (fun _ ↦ integrable_exp_neg_mul_abs (by positivity))
  have hmom : Integrable (fun p : Mom ↦ ∏ i : Fin 3, Real.exp (-(a / 3) * |p i|)) := by
    rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
    simpa [Function.comp_def] using hprod
  refine hmom.mono' (by fun_prop) (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hsum : ∑ i : Fin 3, |p i| ≤ 3 * ‖p‖ := by
    calc
      ∑ i : Fin 3, |p i| ≤ ∑ _i : Fin 3, ‖p‖ :=
        Finset.sum_le_sum fun i _ ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i
      _ = 3 * ‖p‖ := by norm_num
  calc
    -a * ‖p‖ = -(a / 3) * (3 * ‖p‖) := by ring
    _ ≤ -(a / 3) * ∑ i : Fin 3, |p i| := mul_le_mul_of_nonpos_left hsum (by linarith)
    _ = ∑ i : Fin 3, -(a / 3) * |p i| := by rw [Finset.mul_sum]

/-- Polynomial times exponential decay `(energy c m p)^k * exp (-a * energy c m p)` is
integrable on `Mom` for every `k : ℕ` and `0 < a`. -/
theorem integrable_energy_pow_mul_exp_neg {a : ℝ} (ha : 0 < a) (c m : ℝ) (k : ℕ) :
    Integrable (fun p : Mom ↦ energy c m p ^ k * Real.exp (-a * energy c m p)) := by
  have ha2 : 0 < a / 2 := by linarith
  let C : ℝ := (Nat.factorial k : ℝ) / (a / 2) ^ k
  refine ((integrable_exp_neg_mul_norm ha2).const_mul C).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have he_nn := energy_nonneg c m p
  have hpow_le := Real.pow_div_factorial_le_exp _ (mul_nonneg ha2.le he_nn) k
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hbound1 : energy c m p ^ k * Real.exp (-(a / 2) * energy c m p) ≤ C := by
    have h1 : (a / 2) ^ k * energy c m p ^ k ≤
        (Nat.factorial k : ℝ) * Real.exp ((a / 2) * energy c m p) := by
      rw [← mul_pow]; exact ((div_le_iff₀ hfac_pos).mp hpow_le).trans_eq (mul_comm _ _)
    have h2 : energy c m p ^ k ≤ C * Real.exp ((a / 2) * energy c m p) := by
      dsimp [C]; rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha2 k), mul_comm]; exact h1
    calc
      energy c m p ^ k * Real.exp (-(a / 2) * energy c m p)
          ≤ (C * Real.exp ((a / 2) * energy c m p)) * Real.exp (-(a / 2) * energy c m p) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = C := by
        rw [mul_assoc, ← Real.exp_add,
          show a / 2 * energy c m p + -(a / 2) * energy c m p = 0 by ring,
          Real.exp_zero, mul_one]
  have hbound2 : Real.exp (-(a / 2) * energy c m p) ≤ Real.exp (-(a / 2) * ‖p‖) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (norm_le_energy c m p) (by linarith))
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg he_nn k) (Real.exp_pos _).le)]
  have hexp_split : Real.exp (-a * energy c m p) =
      Real.exp (-(a / 2) * energy c m p) * Real.exp (-(a / 2) * energy c m p) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split, ← mul_assoc]
  exact mul_le_mul hbound1 hbound2 (Real.exp_pos _).le (by positivity)

/-- Integrability of `exp (-a * energy c m p)` for `0 < a`. -/
theorem integrable_exp_neg_mul_energy {a : ℝ} (ha : 0 < a) (c m : ℝ) :
    Integrable (fun p : Mom ↦ Real.exp (-a * energy c m p)) := by
  simpa using integrable_energy_pow_mul_exp_neg ha c m 0

/-- Integrability of `exp (-a * energy c m p) / energy c m p` for `0 < a`, `0 < c`, `0 < m`. -/
theorem integrable_exp_neg_mul_energy_div {a c m : ℝ} (ha : 0 < a) (hc : 0 < c) (hm : 0 < m) :
    Integrable (fun p : Mom ↦ Real.exp (-a * energy c m p) / energy c m p) := by
  have hm_meas : AEStronglyMeasurable (fun p : Mom ↦ Real.exp (-a * energy c m p) / energy c m p)
      volume :=
    ((Real.continuous_exp.comp (by fun_prop)).div (continuous_energy c m)
      fun p ↦ (energy_pos hc hm p).ne').aestronglyMeasurable
  refine ((integrable_exp_neg_mul_energy ha c m).div_const (c * m)).mono' hm_meas
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (energy_nonneg c m p))]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hc hm) (mul_le_energy hc.le hm.le p)

/-- Integrability of `exp (-β * minkowskiInner U (fourMomentum c m p)) / energy c m p`. -/
theorem integrable_juttner_div_energy {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) :
    Integrable (fun p : Mom ↦
      Real.exp (-β * minkowskiInner U (fourMomentum c m p)) / energy c m p) := by
  have hiff := (integrable_div_energy_comp_boostMomentum hc hm hU0 hU
    (fun q ↦ Real.exp (-c * β * energy c m q))).mpr
    (by simpa only [neg_mul] using integrable_exp_neg_mul_energy_div (mul_pos hc hβ) hc hm)
  refine hiff.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [minkowskiInner_U_fourMomentum hc hm hU0 hU p]; ring_nf

private theorem juttner_smul_fourMomentum_eq_boost {c m β : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2)
    (L : Vec4 →L[ℝ] Vec4) (hL : ∀ v : Vec4, L v = restBoost c (U.1, -U.2) v) :
    (fun p : Mom ↦ (Real.exp (-β * minkowskiInner U (fourMomentum c m p)) / energy c m p) •
        fourMomentum c m p) =
      fun p : Mom ↦ (energy c m p)⁻¹ •
        L (Real.exp (-c * β * energy c m (boostMomentum c m U p)) •
          fourMomentum c m (boostMomentum c m U p)) := by
  refine funext fun p ↦ ?_
  have hrest : L (fourMomentum c m (boostMomentum c m U p)) = fourMomentum c m p := by
    rw [hL, ← restBoost_fourMomentum hc hm hU0 hU p]
    exact restBoost_symm_apply hc hU0 hU (fourMomentum c m p)
  rw [map_smul, hrest, minkowskiInner_U_fourMomentum hc hm hU0 hU p, smul_smul,
    show -β * (c * energy c m (boostMomentum c m U p)) =
      -c * β * energy c m (boostMomentum c m U p) by ring, div_eq_inv_mul]

/-- Integrability of `(exp (-β * minkowskiInner U p_i) / p_i⁰) • p_i`. -/
theorem integrable_juttner_smul_fourMomentum_div_energy {c m β : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hβ : 0 < β) {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) :
    Integrable (fun p : Mom ↦
      (Real.exp (-β * minkowskiInner U (fourMomentum c m p)) / energy c m p) •
        fourMomentum c m p) := by
  let L : Vec4 →L[ℝ] Vec4 := (restBoostEquiv c hc U hU0 hU).symm.toLinearMap.toContinuousLinearMap
  rw [juttner_smul_fourMomentum_eq_boost hc hm hU0 hU L (fun _ ↦ rfl),
    integrable_inv_energy_smul_comp_boostMomentum hc hm hU0 hU
      (fun q ↦ L (Real.exp (-c * β * energy c m q) • fourMomentum c m q))]
  have hL_eq : (fun q : Mom ↦ (energy c m q)⁻¹ •
      L (Real.exp (-c * β * energy c m q) • fourMomentum c m q)) =
      fun q : Mom ↦ L ((Real.exp (-c * β * energy c m q) / energy c m q) •
        fourMomentum c m q) := funext fun q ↦ by rw [map_smul, map_smul, smul_smul]; congr 1; ring
  rw [hL_eq]
  refine L.integrable_comp ?_
  rw [integrable_fourMomentum_smul_iff hc hm]
  simpa only [neg_mul] using integrable_exp_neg_mul_energy (mul_pos hc hβ) c m

/-- Lorentz invariance of the scalar Jüttner integral `∫ exp(-β U·p) / p⁰ dp`. -/
theorem integral_juttner_div_energy {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) (β : ℝ) :
    ∫ p : Mom, Real.exp (-β * minkowskiInner U (fourMomentum c m p)) / energy c m p =
      ∫ p : Mom, Real.exp (-c * β * energy c m p) / energy c m p := by
  have heq : (fun p : Mom ↦ Real.exp (-β * minkowskiInner U (fourMomentum c m p)) / energy c m p) =
      fun p : Mom ↦ Real.exp (-c * β * energy c m (boostMomentum c m U p)) / energy c m p :=
    funext fun p ↦ by rw [minkowskiInner_U_fourMomentum hc hm hU0 hU p]; ring_nf
  rw [heq]
  exact integral_div_energy_comp_boostMomentum hc hm hU0 hU
    (fun q ↦ Real.exp (-c * β * energy c m q))

/-- Strict positivity of `∫ exp (-c * β * energy c m p) / energy c m p dp` for `0 < β`. -/
theorem integral_juttner_div_energy_pos {c m β : ℝ} (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    0 < ∫ p : Mom, Real.exp (-c * β * energy c m p) / energy c m p := by
  have hint : Integrable (fun p : Mom ↦ Real.exp (-c * β * energy c m p) / energy c m p) := by
    simpa only [neg_mul] using integrable_exp_neg_mul_energy_div (mul_pos hc hβ) hc hm
  refine integral_pos_of_nonneg_ae_ne_zero hint
    (Filter.Eventually.of_forall fun p ↦ div_nonneg (Real.exp_pos _).le (energy_nonneg c m p)) ?_
  intro hzero; rcases hzero.exists with ⟨p, hp⟩
  simp only [Pi.zero_apply] at hp
  have hpos := div_pos (Real.exp_pos (-c * β * energy c m p)) (energy_pos hc hm p)
  linarith

/-- Vanishing of the odd spatial Jüttner integral `∫ (exp (-a p⁰) / p⁰) • p dp = 0`. -/
theorem integral_smul_exp_neg_mul_energy_eq_zero (a c m : ℝ) :
    ∫ p : Mom, (Real.exp (-a * energy c m p) / energy c m p) • p = 0 := by
  have hemb : MeasurableEmbedding (fun p : Mom ↦ -p) := (Homeomorph.neg Mom).measurableEmbedding
  have hmap : Measure.map (fun p : Mom ↦ -p) (volume : Measure Mom) = volume :=
    (LinearIsometryEquiv.neg ℝ (E := Mom)).measurePreserving.map_eq
  have hcomp : ∫ p : Mom, (Real.exp (-a * energy c m (-p)) / energy c m (-p)) • (-p) =
      ∫ p : Mom, (Real.exp (-a * energy c m p) / energy c m p) • p := by
    conv_rhs => rw [← hmap]
    exact (hemb.integral_map (fun p : Mom ↦
      (Real.exp (-a * energy c m p) / energy c m p) • p)).symm
  have hneg : (fun p : Mom ↦ (Real.exp (-a * energy c m (-p)) / energy c m (-p)) • (-p)) =
      fun p : Mom ↦ -((Real.exp (-a * energy c m p) / energy c m p) • p) :=
    funext fun p ↦ by simp [energy_neg, smul_neg]
  rw [hneg, integral_neg] at hcomp
  let I : Mom := ∫ p : Mom, (Real.exp (-a * energy c m p) / energy c m p) • p
  have h2 : (2 : ℝ) • I = 0 := by
    rw [two_smul]; change I + I = 0
    calc I + I = -I + I := by rw [hcomp]
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Rest-frame evaluation of the Jüttner four-momentum integral:
`∫ (exp(-β U·p) / p⁰) • p dp = (∫ exp(-c β p⁰) dp) • ((1 / c) • U)`. -/
theorem integral_juttner_smul_fourMomentum {c m β : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hβ : 0 < β) {U : Vec4} (hU0 : 0 < U.1) (hU : minkowskiInner U U = c ^ 2) :
    ∫ p : Mom,
        (Real.exp (-β * minkowskiInner U (fourMomentum c m p)) / energy c m p) •
          fourMomentum c m p =
      (∫ p : Mom, Real.exp (-c * β * energy c m p)) • ((1 / c) • U) := by
  let L : Vec4 →L[ℝ] Vec4 := (restBoostEquiv c hc U hU0 hU).symm.toLinearMap.toContinuousLinearMap
  have hL : ∀ v : Vec4, L v = restBoost c (U.1, -U.2) v := fun _ ↦ rfl
  rw [juttner_smul_fourMomentum_eq_boost hc hm hU0 hU L hL,
    integral_inv_energy_smul_comp_boostMomentum hc hm hU0 hU
      (fun q ↦ L (Real.exp (-c * β * energy c m q) • fourMomentum c m q))]
  have hinner : (fun q : Mom ↦ (energy c m q)⁻¹ •
      L (Real.exp (-c * β * energy c m q) • fourMomentum c m q)) =
      fun q : Mom ↦ L ((Real.exp (-c * β * energy c m q) / energy c m q) •
        fourMomentum c m q) := funext fun q ↦ by rw [map_smul, map_smul, smul_smul]; congr 1; ring
  have hint_q : Integrable (fun q : Mom ↦
      (Real.exp (-c * β * energy c m q) / energy c m q) • fourMomentum c m q) := by
    rw [integrable_fourMomentum_smul_iff hc hm]
    simpa only [neg_mul] using integrable_exp_neg_mul_energy (mul_pos hc hβ) c m
  rw [hinner, L.integral_comp_comm hint_q, hL]
  have hrest_int : ∫ q : Mom,
      (Real.exp (-c * β * energy c m q) / energy c m q) • fourMomentum c m q =
      (∫ q : Mom, Real.exp (-c * β * energy c m q), 0) := by
    refine Prod.ext ?_ ?_
    · have hfst := (ContinuousLinearMap.fst ℝ ℝ Mom).integral_comp_comm hint_q
      simp only [ContinuousLinearMap.coe_fst'] at hfst
      rw [← hfst]
      exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦
        div_mul_cancel₀ _ (energy_pos hc hm q).ne')
    · have hsnd := (ContinuousLinearMap.snd ℝ ℝ Mom).integral_comp_comm hint_q
      simp only [ContinuousLinearMap.coe_snd'] at hsnd
      rw [← hsnd]
      dsimp only
      rw [show (fun x : Mom ↦ ((Real.exp (-c * β * energy c m x) / energy c m x) •
          fourMomentum c m x).2) =
          fun x : Mom ↦ (Real.exp (-c * β * energy c m x) / energy c m x) • x from rfl]
      simpa only [neg_mul] using integral_smul_exp_neg_mul_energy_eq_zero (c * β) c m
  rw [hrest_int, restBoost_eq_smul_of_snd_zero c U, smul_smul]
  congr 1; ring

end Papers.arxiv_2306_05349
