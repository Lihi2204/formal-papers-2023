module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Definitions for Sharp Fourier Extension on the Circle

Core geometric, algebraic, and analytic definitions for Lars Becker, *Sharp Fourier extension for
functions with localized support on the circle* (`arXiv:2304.02345`).

## Main declarations

- **Circle parametrization and 3-point sums**:
  - `Papers.arxiv_2304_02345.circlePoint`, `Papers.arxiv_2304_02345.circlePointC`: arc-length
    parametrization `θ ↦ (cos θ, sin θ) ∈ EuclideanSpace ℝ (Fin 2)` of `S¹ ⊂ ℝ²` and complex
    parametrization `θ ↦ exp(θ I) ∈ ℂ`.
  - `Papers.arxiv_2304_02345.sumThree`, `Papers.arxiv_2304_02345.sumThreeC`: sums of three
    points on
    `S¹` in `EuclideanSpace ℝ (Fin 2)` and `ℂ`.
- **Weight function `a`**:
  - `Papers.arxiv_2304_02345.weightA`: squared Euclidean norm `‖ω₁ + ω₂ + ω₃‖²` and its cosine
    expansion `3 + 2 cos(θ₀ - θ₁) + 2 cos(θ₁ - θ₂) + 2 cos(θ₂ - θ₀)`.
- **Zero-sum hyperplane `H`, polar coordinates, lattice `Λ`, and cyclic symmetry**:
  - `Papers.arxiv_2304_02345.diagVec3`, `Papers.arxiv_2304_02345.hyperplaneH`,
    `Papers.arxiv_2304_02345.projH`: diagonal vector `(1, 1, 1)`, orthogonal hyperplane
    `{θ | θ₀ + θ₁ + θ₂ = 0}`, and orthogonal projection onto `H`.
  - `Papers.arxiv_2304_02345.polarBasisE1`, `Papers.arxiv_2304_02345.polarBasisE2`,
    `Papers.arxiv_2304_02345.polarTheta`: orthonormal basis of `H` and polar parametrization
    `(s, α) ↦ (s cos α) e₁ + (s sin α) e₂`.
  - `Papers.arxiv_2304_02345.latticeV1`, `Papers.arxiv_2304_02345.latticeV2`,
    `Papers.arxiv_2304_02345.latticeLambda`: lattice `Λ = ℤ v₁ ⊕ ℤ v₂` in `H`.
  - `Papers.arxiv_2304_02345.center1`, `Papers.arxiv_2304_02345.center2`,
    `Papers.arxiv_2304_02345.center3`, `Papers.arxiv_2304_02345.center4`: the four ball centers
    `c₁, c₂, c₃, c₄` in `H`.
  - `Papers.arxiv_2304_02345.cyclicShift3`: linear isometry `(x₀, x₁, x₂) ↦ (x₂, x₀, x₁)` rotating
    about `ℝ (1, 1, 1)` by `2π / 3`.
- **Localized support cylinder, antipodal functions, and Fourier extension**:
  - `Papers.arxiv_2304_02345.diagCylinder`, `Papers.arxiv_2304_02345.periodicCylinder`:
    cylindrical
    `ε`-neighborhood of `ℝ (1, 1, 1)` and its `π ℤ³`-periodization.
  - `Papers.arxiv_2304_02345.IsTwoPiPeriodic3`, `Papers.arxiv_2304_02345.IsAntipodal3`,
    `Papers.arxiv_2304_02345.IsLocalized3`: periodicity, antipodality, and localized support
    predicates on `(Fin 3 → ℝ) → ℂ`.
  - `Papers.arxiv_2304_02345.circleExtension`, `Papers.arxiv_2304_02345.extensionRatio`: circle
    Fourier extension operator `E g` and `L² → L⁶` functional `Φ(g)`.

## Source correspondence

- Section 1 (`\eqref{main ineq}`): `diagCylinder`, `periodicCylinder`, `IsTwoPiPeriodic3`,
  `IsAntipodal3`, `IsLocalized3`, `circleExtension`, `extensionRatio`,
  `mem_periodicCylinder_of_coord_nhds`.
- Section 3.2 (`\eqref{conv1}`, `\eqref{eq a cos}`): `circlePoint`, `circlePointC`, `sumThree`,
  `sumThreeC`, `weightA`, `weightA_eq_cos`.
- Section 3.3 & Section 4 (`\eqref{variables1}`): `diagVec3`, `hyperplaneH`, `projH`,
  `polarBasisE1`, `polarBasisE2`, `polarTheta`, `latticeV1`, `latticeV2`, `latticeLambda`,
  `center1`–`center4`, `cyclicShift3`, `weightA_center2_add_polarTheta`,
  `weightA_center3_add_polarTheta`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Real InnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2304_02345

/-! ### 1. Circle & Arc-Length Parametrization -/

/-- Arc-length parametrization `θ ↦ (cos θ, sin θ)` of the unit circle `S¹` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circlePoint (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

theorem circlePoint_def (θ : ℝ) :
    circlePoint θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := rfl

@[simp, grind =]
theorem circlePoint_apply_zero (θ : ℝ) : circlePoint θ 0 = Real.cos θ := rfl

@[simp, grind =]
theorem circlePoint_apply_one (θ : ℝ) : circlePoint θ 1 = Real.sin θ := rfl

@[simp, grind =]
theorem circlePoint_add_two_pi (θ : ℝ) : circlePoint (θ + 2 * Real.pi) = circlePoint θ := by
  ext i; fin_cases i <;> simp [circlePoint]

@[simp, grind =]
theorem circlePoint_add_pi (θ : ℝ) : circlePoint (θ + Real.pi) = -circlePoint θ := by
  ext i; fin_cases i <;> simp [circlePoint]

@[simp, grind =]
theorem norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-- Every point `circlePoint θ` lies on the unit sphere in `EuclideanSpace ℝ (Fin 2)`. -/
theorem circlePoint_mem_sphere (θ : ℝ) :
    circlePoint θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  simp

/-- Continuity of the arc-length parametrization `circlePoint`. -/
@[fun_prop]
theorem continuous_circlePoint : Continuous circlePoint := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

/-- Measurability of the arc-length parametrization `circlePoint`. -/
@[fun_prop]
theorem measurable_circlePoint : Measurable circlePoint :=
  continuous_circlePoint.measurable

/-- Complex parametrization `θ ↦ exp(θ I)` of the unit circle in `ℂ`. -/
noncomputable def circlePointC (θ : ℝ) : ℂ :=
  Complex.exp (θ * Complex.I)

theorem circlePointC_def (θ : ℝ) : circlePointC θ = Complex.exp (θ * Complex.I) := rfl

@[simp, grind =]
theorem circlePointC_re (θ : ℝ) : (circlePointC θ).re = Real.cos θ := by simp [circlePointC]

@[simp, grind =]
theorem circlePointC_im (θ : ℝ) : (circlePointC θ).im = Real.sin θ := by simp [circlePointC]

@[simp, grind =]
theorem norm_circlePointC (θ : ℝ) : ‖circlePointC θ‖ = 1 := by simp [circlePointC]

@[simp, grind =]
theorem circlePointC_add_pi (θ : ℝ) : circlePointC (θ + Real.pi) = -circlePointC θ := by
  apply Complex.ext <;> simp

@[simp, grind =]
theorem circlePointC_add_two_pi (θ : ℝ) : circlePointC (θ + 2 * Real.pi) = circlePointC θ := by
  apply Complex.ext <;> simp

/-- Identification of the real coordinates of `circlePointC θ` with `circlePoint θ`. -/
theorem circlePoint_eq_of_circlePointC (θ : ℝ) :
    circlePoint θ = WithLp.toLp 2 ![(circlePointC θ).re, (circlePointC θ).im] := by
  ext i; fin_cases i <;> simp

/-- Sum of three unit-circle points `ω(θ₀) + ω(θ₁) + ω(θ₂)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def sumThree (θ : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  circlePoint (θ 0) + circlePoint (θ 1) + circlePoint (θ 2)

theorem sumThree_def (θ : Fin 3 → ℝ) :
    sumThree θ = circlePoint (θ 0) + circlePoint (θ 1) + circlePoint (θ 2) := rfl

@[simp, grind =]
theorem sumThree_apply_zero (θ : Fin 3 → ℝ) :
    sumThree θ 0 = Real.cos (θ 0) + Real.cos (θ 1) + Real.cos (θ 2) := rfl

@[simp, grind =]
theorem sumThree_apply_one (θ : Fin 3 → ℝ) :
    sumThree θ 1 = Real.sin (θ 0) + Real.sin (θ 1) + Real.sin (θ 2) := rfl

/-- Sum of three complex unit-circle points `exp(i θ₀) + exp(i θ₁) + exp(i θ₂)` in `ℂ`. -/
noncomputable def sumThreeC (θ : Fin 3 → ℝ) : ℂ :=
  circlePointC (θ 0) + circlePointC (θ 1) + circlePointC (θ 2)

theorem sumThreeC_def (θ : Fin 3 → ℝ) :
    sumThreeC θ = circlePointC (θ 0) + circlePointC (θ 1) + circlePointC (θ 2) := rfl

@[simp, grind =]
theorem sumThreeC_re (θ : Fin 3 → ℝ) : (sumThreeC θ).re = sumThree θ 0 := by simp [sumThreeC]

@[simp, grind =]
theorem sumThreeC_im (θ : Fin 3 → ℝ) : (sumThreeC θ).im = sumThree θ 1 := by simp [sumThreeC]

/-- The Euclidean norm of `sumThree θ` equals the complex modulus of `sumThreeC θ`. -/
theorem norm_sumThree_eq_norm_sumThreeC (θ : Fin 3 → ℝ) :
    ‖sumThree θ‖ = ‖sumThreeC θ‖ := by
  rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
  simp [Fin.sum_univ_two, sq]

/-- Diagonal translation of angles rotates `sumThreeC` by `exp(t I)`. -/
theorem sumThreeC_shift_diag (θ : Fin 3 → ℝ) (t : ℝ) :
    sumThreeC (fun i ↦ θ i + t) = Complex.exp (t * Complex.I) * sumThreeC θ := by
  simp only [sumThreeC, circlePointC, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

/-! ### 2. Weight Function `a` -/

/-- Squared Euclidean norm `a(θ) = ‖ω(θ₀) + ω(θ₁) + ω(θ₂)‖²` of the sum of three unit-circle
points. -/
noncomputable def weightA (θ : Fin 3 → ℝ) : ℝ :=
  ‖sumThree θ‖ ^ 2

theorem weightA_def (θ : Fin 3 → ℝ) : weightA θ = ‖sumThree θ‖ ^ 2 := rfl

/-- Cosine expansion `a(θ) = 3 + 2 cos(θ₀ - θ₁) + 2 cos(θ₁ - θ₂) + 2 cos(θ₂ - θ₀)`. -/
theorem weightA_eq_cos (θ : Fin 3 → ℝ) :
    weightA θ =
      3 + 2 * Real.cos (θ 0 - θ 1) + 2 * Real.cos (θ 1 - θ 2) + 2 * Real.cos (θ 2 - θ 0) := by
  rw [weightA, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sumThree_apply_zero,
    sumThree_apply_one]
  simp only [Real.cos_sub]
  linarith [Real.cos_sq_add_sin_sq (θ 0), Real.cos_sq_add_sin_sq (θ 1),
    Real.cos_sq_add_sin_sq (θ 2)]

/-- Nonnegativity of the weight function `weightA`. -/
theorem weightA_nonneg (θ : Fin 3 → ℝ) : 0 ≤ weightA θ :=
  sq_nonneg _

/-- Upper bound `weightA θ ≤ 9` on `(Fin 3 → ℝ)`. -/
theorem weightA_le_nine (θ : Fin 3 → ℝ) : weightA θ ≤ 9 := by
  rw [weightA_eq_cos]
  linarith [Real.cos_le_one (θ 0 - θ 1), Real.cos_le_one (θ 1 - θ 2), Real.cos_le_one (θ 2 - θ 0)]

/-- Invariance of `weightA` under diagonal translation `θᵢ ↦ θᵢ + t`. -/
@[simp]
theorem weightA_shift_diag (θ : Fin 3 → ℝ) (t : ℝ) :
    weightA (fun i ↦ θ i + t) = weightA θ := by
  simp only [weightA_eq_cos, add_sub_add_right_eq_sub]

/-- `2π`-periodicity of `weightA` in each coordinate. -/
@[simp, grind =]
theorem weightA_add_two_pi (θ : Fin 3 → ℝ) (i : Fin 3) :
    weightA (Function.update θ i (θ i + 2 * Real.pi)) = weightA θ := by
  have hsum : sumThree (Function.update θ i (θ i + 2 * Real.pi)) = sumThree θ := by
    fin_cases i <;> simp [sumThree]
  simp [weightA, hsum]

/-- Continuity of the weight function `weightA`. -/
@[fun_prop]
theorem continuous_weightA : Continuous weightA := by
  have hsum : Continuous sumThree := by unfold sumThree; fun_prop
  exact hsum.norm.pow 2

/-- Permutation invariance of `weightA`. -/
@[simp, grind =]
theorem weightA_comp_perm (σ : Equiv.Perm (Fin 3)) (θ : Fin 3 → ℝ) :
    weightA (θ ∘ σ) = weightA θ := by
  have hsum : sumThree (θ ∘ σ) = sumThree θ := by
    have h1 : sumThree (θ ∘ σ) = ∑ i : Fin 3, circlePoint (θ (σ i)) := by
      simp [sumThree, Fin.sum_univ_three, add_assoc]
    have h2 : sumThree θ = ∑ i : Fin 3, circlePoint (θ i) := by
      simp [sumThree, Fin.sum_univ_three, add_assoc]
    rw [h1, h2, Equiv.sum_comp σ (fun j ↦ circlePoint (θ j))]
  simp [weightA, hsum]

/-! ### 3. Hyperplane `H`, Lattice `Λ`, Centers, and Polar Coordinates -/

/-- Diagonal vector `(1, 1, 1)` in `EuclideanSpace ℝ (Fin 3)`. -/
def diagVec3 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 1, 1]

theorem diagVec3_def : diagVec3 = WithLp.toLp 2 ![1, 1, 1] := rfl

@[simp, grind =]
theorem diagVec3_apply (i : Fin 3) : diagVec3 i = 1 := by fin_cases i <;> rfl

/-- Zero-sum hyperplane `H = {θ ∈ ℝ³ | θ₀ + θ₁ + θ₂ = 0}` orthogonal to `diagVec3`. -/
def hyperplaneH : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := {θ | θ 0 + θ 1 + θ 2 = 0}
  add_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq, PiLp.add_apply] at hx hy ⊢; linarith
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hx ⊢
    linear_combination c * hx

@[simp, grind =]
theorem mem_hyperplaneH_iff (θ : EuclideanSpace ℝ (Fin 3)) :
    θ ∈ hyperplaneH ↔ θ 0 + θ 1 + θ 2 = 0 := Iff.rfl

/-- The hyperplane `H` has dimension `2`. -/
theorem finrank_hyperplaneH : Module.finrank ℝ hyperplaneH = 2 := by
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    { toFun := fun θ ↦ θ 0 + θ 1 + θ 2
      map_add' := fun x y ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun c x ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hker : hyperplaneH = LinearMap.ker L := by ext θ; rfl
  have hrange : LinearMap.range L = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact fun r ↦ ⟨WithLp.toLp 2 ![r, 0, 0], by simp [L]⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin, ← hker] at hdim
  omega

/-- Orthogonal projection of `θ ∈ EuclideanSpace ℝ (Fin 3)` onto `hyperplaneH`. -/
noncomputable def projH (θ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  θ - ((θ 0 + θ 1 + θ 2) / 3) • diagVec3

theorem projH_def (θ : EuclideanSpace ℝ (Fin 3)) :
    projH θ = θ - ((θ 0 + θ 1 + θ 2) / 3) • diagVec3 := rfl

/-- For every `θ`, `projH θ` belongs to `hyperplaneH`. -/
theorem projH_mem_hyperplaneH (θ : EuclideanSpace ℝ (Fin 3)) : projH θ ∈ hyperplaneH := by
  rw [mem_hyperplaneH_iff]
  simp only [projH, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, diagVec3_apply, mul_one]
  ring

/-- `projH` fixes every element of `hyperplaneH`. -/
theorem projH_of_mem_hyperplaneH {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ hyperplaneH) :
    projH θ = θ := by
  rw [mem_hyperplaneH_iff] at hθ
  simp [projH, hθ]

@[simp, grind =]
theorem projH_add (θ θ' : EuclideanSpace ℝ (Fin 3)) :
    projH (θ + θ') = projH θ + projH θ' := by
  ext i
  simp only [projH, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, diagVec3_apply]
  ring

@[simp, grind =]
theorem projH_smul (c : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    projH (c • θ) = c • projH θ := by
  ext i
  simp only [projH, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, diagVec3_apply]
  ring

@[simp, grind =]
theorem projH_sub (θ θ' : EuclideanSpace ℝ (Fin 3)) :
    projH (θ - θ') = projH θ - projH θ' := by
  ext i
  simp only [projH, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, diagVec3_apply]
  ring

@[simp, grind =]
theorem projH_neg (θ : EuclideanSpace ℝ (Fin 3)) :
    projH (-θ) = -projH θ := by
  ext i
  simp only [projH, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, diagVec3_apply]
  ring

@[simp, grind =]
theorem projH_zero : projH 0 = 0 := by ext i; simp [projH]

@[simp, grind =]
theorem projH_diagVec3 : projH diagVec3 = 0 := by
  ext i
  simp only [projH, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, diagVec3_apply, PiLp.zero_apply]
  ring

/-- Orthogonal projection `projH` is invariant under shifts along `diagVec3`. -/
theorem projH_add_diagVec3 (θ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    projH (θ + t • diagVec3) = projH θ := by
  simp [projH_add, projH_smul]

/-- Squared Euclidean norm of `projH θ` in terms of pairwise coordinate differences. -/
theorem norm_sq_projH (θ : EuclideanSpace ℝ (Fin 3)) :
    ‖projH θ‖ ^ 2 = ((θ 0 - θ 1) ^ 2 + (θ 1 - θ 2) ^ 2 + (θ 2 - θ 0) ^ 2) / 3 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [projH, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, diagVec3_apply, mul_one]
  ring

/-- First orthonormal basis vector `(1 / √2, -1 / √2, 0)` of `hyperplaneH`. -/
noncomputable def polarBasisE1 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0]

theorem polarBasisE1_def :
    polarBasisE1 = WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0] := rfl

@[simp, grind =]
theorem polarBasisE1_apply_zero : polarBasisE1 0 = 1 / Real.sqrt 2 := rfl

@[simp, grind =]
theorem polarBasisE1_apply_one : polarBasisE1 1 = -(1 / Real.sqrt 2) := rfl

@[simp, grind =]
theorem polarBasisE1_apply_two : polarBasisE1 2 = 0 := rfl

/-- Second orthonormal basis vector `(1 / √6, 1 / √6, -2 / √6)` of `hyperplaneH`. -/
noncomputable def polarBasisE2 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -(2 / Real.sqrt 6)]

theorem polarBasisE2_def :
    polarBasisE2 = WithLp.toLp 2 ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -(2 / Real.sqrt 6)] := rfl

@[simp, grind =]
theorem polarBasisE2_apply_zero : polarBasisE2 0 = 1 / Real.sqrt 6 := rfl

@[simp, grind =]
theorem polarBasisE2_apply_one : polarBasisE2 1 = 1 / Real.sqrt 6 := rfl

@[simp, grind =]
theorem polarBasisE2_apply_two : polarBasisE2 2 = -(2 / Real.sqrt 6) := rfl

/-- Membership of `polarBasisE1` in `hyperplaneH`. -/
theorem polarBasisE1_mem_H : polarBasisE1 ∈ hyperplaneH := by
  rw [mem_hyperplaneH_iff]; simp

/-- Membership of `polarBasisE2` in `hyperplaneH`. -/
theorem polarBasisE2_mem_H : polarBasisE2 ∈ hyperplaneH := by
  rw [mem_hyperplaneH_iff]
  simp only [polarBasisE2_apply_zero, polarBasisE2_apply_one, polarBasisE2_apply_two]
  ring

@[simp, grind =]
theorem norm_polarBasisE1 : ‖polarBasisE1‖ = 1 := by
  have hsq : ‖polarBasisE1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, polarBasisE1_apply_zero,
      polarBasisE1_apply_one, polarBasisE1_apply_two]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; linarith
  nlinarith [norm_nonneg polarBasisE1]

@[simp, grind =]
theorem norm_polarBasisE2 : ‖polarBasisE2‖ = 1 := by
  have hsq : ‖polarBasisE2‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, polarBasisE2_apply_zero,
      polarBasisE2_apply_one, polarBasisE2_apply_two]
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 6 ≠ 0 := by positivity
    field_simp; linarith
  nlinarith [norm_nonneg polarBasisE2]

@[simp, grind =]
theorem inner_polarBasisE1_E2 : ⟪polarBasisE1, polarBasisE2⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, polarBasisE1_apply_zero, polarBasisE1_apply_one,
    polarBasisE1_apply_two, polarBasisE2_apply_zero, polarBasisE2_apply_one, polarBasisE2_apply_two]
  ring

@[simp, grind =]
theorem inner_polarBasisE2_E1 : ⟪polarBasisE2, polarBasisE1⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_polarBasisE1_E2]

/-- Polar-coordinate parametrization `θ(s, α) = (s cos α) e₁ + (s sin α) e₂` on `hyperplaneH`. -/
noncomputable def polarTheta (s α : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (s * Real.cos α) • polarBasisE1 + (s * Real.sin α) • polarBasisE2

theorem polarTheta_def (s α : ℝ) :
    polarTheta s α = (s * Real.cos α) • polarBasisE1 + (s * Real.sin α) • polarBasisE2 := rfl

/-- For all `s` and `α`, `polarTheta s α` lies in `hyperplaneH`. -/
theorem polarTheta_mem_H (s α : ℝ) : polarTheta s α ∈ hyperplaneH :=
  hyperplaneH.add_mem (hyperplaneH.smul_mem _ polarBasisE1_mem_H)
    (hyperplaneH.smul_mem _ polarBasisE2_mem_H)

/-- For `0 ≤ s`, the Euclidean norm of `polarTheta s α` equals `s`. -/
theorem norm_polarTheta {s : ℝ} (hs : 0 ≤ s) (α : ℝ) : ‖polarTheta s α‖ = s := by
  have hsq : ‖polarTheta s α‖ ^ 2 = s ^ 2 := by
    rw [polarTheta, @norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, norm_polarBasisE1, norm_polarBasisE2, mul_one,
      inner_smul_left, inner_smul_right, conj_trivial, inner_polarBasisE1_E2, mul_zero, add_zero,
      sq_abs]
    calc
      (s * Real.cos α) ^ 2 + (s * Real.sin α) ^ 2 =
          s ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
      _ = s ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [norm_nonneg (polarTheta s α)]

private lemma sqrt6_eq_sqrt2_mul_sqrt3 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- Coordinate difference `θ₀ - θ₁ = √2 s cos α` in polar coordinates. -/
theorem polarTheta_diff_01 (s α : ℝ) :
    polarTheta s α 0 - polarTheta s α 1 = Real.sqrt 2 * s * Real.cos α := by
  simp only [polarTheta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, polarBasisE1_apply_zero,
    polarBasisE1_apply_one, polarBasisE2_apply_zero, polarBasisE2_apply_one]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp; ring_nf; rw [h2]

/-- Coordinate difference `θ₂ - θ₀ = √2 s cos(α + 2π / 3)` in polar coordinates. -/
theorem polarTheta_diff_20 (s α : ℝ) :
    polarTheta s α 2 - polarTheta s α 0 = Real.sqrt 2 * s * Real.cos (α + 2 * Real.pi / 3) := by
  simp only [polarTheta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, polarBasisE1_apply_zero,
    polarBasisE1_apply_two, polarBasisE2_apply_zero, polarBasisE2_apply_two, mul_zero, zero_add]
  rw [Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three, sqrt6_eq_sqrt2_mul_sqrt3]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := by positivity
  have hne3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp; ring_nf; rw [h2, h3]; ring

/-- Coordinate difference `θ₁ - θ₂ = √2 s cos(α - 2π / 3)` in polar coordinates. -/
theorem polarTheta_diff_12 (s α : ℝ) :
    polarTheta s α 1 - polarTheta s α 2 = Real.sqrt 2 * s * Real.cos (α - 2 * Real.pi / 3) := by
  simp only [polarTheta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, polarBasisE1_apply_one,
    polarBasisE1_apply_two, polarBasisE2_apply_one, polarBasisE2_apply_two, mul_zero, zero_add]
  rw [Real.cos_sub, cos_two_pi_div_three, sin_two_pi_div_three, sqrt6_eq_sqrt2_mul_sqrt3]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := by positivity
  have hne3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp; ring_nf; rw [h2, h3]; ring

/-- First basis vector `v₁ = (2π / 3, -π / 3, -π / 3)` of the lattice `Λ` in `hyperplaneH`. -/
noncomputable def latticeV1 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * Real.pi / 3, -(Real.pi / 3), -(Real.pi / 3)]

theorem latticeV1_def :
    latticeV1 = WithLp.toLp 2 ![2 * Real.pi / 3, -(Real.pi / 3), -(Real.pi / 3)] := rfl

@[simp, grind =]
theorem latticeV1_apply_zero : latticeV1 0 = 2 * Real.pi / 3 := rfl

@[simp, grind =]
theorem latticeV1_apply_one : latticeV1 1 = -(Real.pi / 3) := rfl

@[simp, grind =]
theorem latticeV1_apply_two : latticeV1 2 = -(Real.pi / 3) := rfl

/-- Second basis vector `v₂ = (-π / 3, 2π / 3, -π / 3)` of the lattice `Λ` in `hyperplaneH`. -/
noncomputable def latticeV2 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(Real.pi / 3), 2 * Real.pi / 3, -(Real.pi / 3)]

theorem latticeV2_def :
    latticeV2 = WithLp.toLp 2 ![-(Real.pi / 3), 2 * Real.pi / 3, -(Real.pi / 3)] := rfl

@[simp, grind =]
theorem latticeV2_apply_zero : latticeV2 0 = -(Real.pi / 3) := rfl

@[simp, grind =]
theorem latticeV2_apply_one : latticeV2 1 = 2 * Real.pi / 3 := rfl

@[simp, grind =]
theorem latticeV2_apply_two : latticeV2 2 = -(Real.pi / 3) := rfl

/-- First ball center `c₁ = (0, 0, 0)` in `hyperplaneH`. -/
noncomputable def center1 : EuclideanSpace ℝ (Fin 3) := 0

/-- Second ball center `c₂ = v₁ = (2π / 3, -π / 3, -π / 3)` in `hyperplaneH`. -/
noncomputable def center2 : EuclideanSpace ℝ (Fin 3) := latticeV1

/-- Third ball center `c₃ = v₂ = (-π / 3, 2π / 3, -π / 3)` in `hyperplaneH`. -/
noncomputable def center3 : EuclideanSpace ℝ (Fin 3) := latticeV2

/-- Fourth ball center `c₄ = (-π / 3, -π / 3, 2π / 3)` in `hyperplaneH`. -/
noncomputable def center4 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(Real.pi / 3), -(Real.pi / 3), 2 * Real.pi / 3]

theorem center1_def : center1 = 0 := rfl
theorem center2_def : center2 = latticeV1 := rfl
theorem center3_def : center3 = latticeV2 := rfl
theorem center4_def :
    center4 = WithLp.toLp 2 ![-(Real.pi / 3), -(Real.pi / 3), 2 * Real.pi / 3] := rfl

@[simp, grind =]
theorem center4_apply_zero : center4 0 = -(Real.pi / 3) := rfl

@[simp, grind =]
theorem center4_apply_one : center4 1 = -(Real.pi / 3) := rfl

@[simp, grind =]
theorem center4_apply_two : center4 2 = 2 * Real.pi / 3 := rfl

/-- Membership of `latticeV1` in `hyperplaneH`. -/
theorem latticeV1_mem_H : latticeV1 ∈ hyperplaneH := by
  rw [mem_hyperplaneH_iff]
  simp only [latticeV1_apply_zero, latticeV1_apply_one, latticeV1_apply_two]; ring

/-- Membership of `latticeV2` in `hyperplaneH`. -/
theorem latticeV2_mem_H : latticeV2 ∈ hyperplaneH := by
  rw [mem_hyperplaneH_iff]
  simp only [latticeV2_apply_zero, latticeV2_apply_one, latticeV2_apply_two]; ring

/-- Membership of `center1` in `hyperplaneH`. -/
theorem center1_mem_H : center1 ∈ hyperplaneH := hyperplaneH.zero_mem

/-- Membership of `center2` in `hyperplaneH`. -/
theorem center2_mem_H : center2 ∈ hyperplaneH := latticeV1_mem_H

/-- Membership of `center3` in `hyperplaneH`. -/
theorem center3_mem_H : center3 ∈ hyperplaneH := latticeV2_mem_H

/-- Membership of `center4` in `hyperplaneH`. -/
theorem center4_mem_H : center4 ∈ hyperplaneH := by
  rw [mem_hyperplaneH_iff]
  simp only [center4_apply_zero, center4_apply_one, center4_apply_two]; ring

/-- Relation `c₄ = -(v₁ + v₂)` expressing the fourth center in the lattice basis. -/
theorem center4_eq_neg_add : center4 = -(latticeV1 + latticeV2) := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, center4_apply_zero, PiLp.neg_apply, PiLp.add_apply,
      latticeV1_apply_zero, latticeV2_apply_zero]; ring
  · simp only [Fin.mk_one, Fin.isValue, center4_apply_one, PiLp.neg_apply, PiLp.add_apply,
      latticeV1_apply_one, latticeV2_apply_one]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, center4_apply_two, PiLp.neg_apply, PiLp.add_apply,
      latticeV1_apply_two, latticeV2_apply_two]; ring

/-- Periodicity of `weightA` along `2 • latticeV1`. -/
theorem weightA_add_two_latticeV1 (θ : EuclideanSpace ℝ (Fin 3)) :
    weightA ((θ + (2 : ℝ) • latticeV1 : EuclideanSpace ℝ (Fin 3))) = weightA θ := by
  rw [weightA_eq_cos, weightA_eq_cos]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, latticeV1_apply_zero,
    latticeV1_apply_one, latticeV1_apply_two]
  have h01 : θ 0 + 2 * (2 * Real.pi / 3) - (θ 1 + 2 * -(Real.pi / 3)) =
      (θ 0 - θ 1) + 2 * Real.pi := by ring
  have h12 : θ 1 + 2 * -(Real.pi / 3) - (θ 2 + 2 * -(Real.pi / 3)) = θ 1 - θ 2 := by ring
  have h20 : θ 2 + 2 * -(Real.pi / 3) - (θ 0 + 2 * (2 * Real.pi / 3)) =
      (θ 2 - θ 0) - 2 * Real.pi := by ring
  rw [h01, h12, h20, Real.cos_add_two_pi, Real.cos_sub_two_pi]

/-- Periodicity of `weightA` along `2 • latticeV2`. -/
theorem weightA_add_two_latticeV2 (θ : EuclideanSpace ℝ (Fin 3)) :
    weightA ((θ + (2 : ℝ) • latticeV2 : EuclideanSpace ℝ (Fin 3))) = weightA θ := by
  rw [weightA_eq_cos, weightA_eq_cos]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, latticeV2_apply_zero,
    latticeV2_apply_one, latticeV2_apply_two]
  have h01 : θ 0 + 2 * -(Real.pi / 3) - (θ 1 + 2 * (2 * Real.pi / 3)) =
      (θ 0 - θ 1) - 2 * Real.pi := by ring
  have h12 : θ 1 + 2 * (2 * Real.pi / 3) - (θ 2 + 2 * -(Real.pi / 3)) =
      (θ 1 - θ 2) + 2 * Real.pi := by ring
  have h20 : θ 2 + 2 * -(Real.pi / 3) - (θ 0 + 2 * -(Real.pi / 3)) = θ 2 - θ 0 := by ring
  rw [h01, h12, h20, Real.cos_sub_two_pi, Real.cos_add_two_pi]

/-- Expansion of `weightA (center4 + θ)` around the fourth center `c₄`. -/
theorem weightA_center4_add (θ : EuclideanSpace ℝ (Fin 3)) :
    weightA ((center4 + θ : EuclideanSpace ℝ (Fin 3))) =
      3 + 2 * Real.cos (θ 0 - θ 1) - 2 * Real.cos (θ 0 - θ 2) - 2 * Real.cos (θ 1 - θ 2) := by
  rw [weightA_eq_cos]
  simp only [PiLp.add_apply, center4_apply_zero, center4_apply_one, center4_apply_two]
  have h01 : -(Real.pi / 3) + θ 0 - (-(Real.pi / 3) + θ 1) = θ 0 - θ 1 := by ring
  have h12 : -(Real.pi / 3) + θ 1 - (2 * Real.pi / 3 + θ 2) = (θ 1 - θ 2) - Real.pi := by ring
  have h20 : 2 * Real.pi / 3 + θ 2 - (-(Real.pi / 3) + θ 0) = -((θ 0 - θ 2) - Real.pi) := by ring
  rw [h01, h12, h20, Real.cos_neg, Real.cos_sub_pi, Real.cos_sub_pi]
  ring

/-- Cyclic permutation `(0 ↦ 1, 1 ↦ 2, 2 ↦ 0)` on `Fin 3`. -/
def cyclicPerm3 : Equiv.Perm (Fin 3) :=
  finRotate 3

/-- Linear isometry `(x₀, x₁, x₂) ↦ (x₂, x₀, x₁)` on `EuclideanSpace ℝ (Fin 3)`, rotating by
`2π / 3` around `diagVec3`. -/
noncomputable def cyclicShift3 : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ cyclicPerm3).toLinearIsometry

@[simp, grind =]
theorem cyclicShift3_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    cyclicShift3 x 0 = x 2 := by
  change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ cyclicPerm3 x) 0 = x 2
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]; rfl

@[simp, grind =]
theorem cyclicShift3_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    cyclicShift3 x 1 = x 0 := by
  change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ cyclicPerm3 x) 1 = x 0
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]; rfl

@[simp, grind =]
theorem cyclicShift3_apply_two (x : EuclideanSpace ℝ (Fin 3)) :
    cyclicShift3 x 2 = x 1 := by
  change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ cyclicPerm3 x) 2 = x 1
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]; rfl

@[simp, grind =]
theorem weightA_cyclicShift3 (θ : EuclideanSpace ℝ (Fin 3)) :
    weightA (cyclicShift3 θ) = weightA θ := by
  have h : (cyclicShift3 θ : Fin 3 → ℝ) = (θ : Fin 3 → ℝ) ∘ cyclicPerm3.symm := by
    ext i; fin_cases i <;> rfl
  rw [h, weightA_comp_perm]

@[simp, grind =]
theorem cyclicShift3_center1 : cyclicShift3 center1 = center1 :=
  cyclicShift3.map_zero

@[simp, grind =]
theorem cyclicShift3_center4 : cyclicShift3 center4 = center2 := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem cyclicShift3_center2 : cyclicShift3 center2 = center3 := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem cyclicShift3_center3 : cyclicShift3 center3 = center4 := by
  ext i; fin_cases i <;> rfl

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  have h : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_three]

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  have h : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
  rw [h, Real.sin_add_pi, Real.sin_pi_div_three]

/-- Action of `cyclicShift3` on `polarTheta`: shifting `α` by `4π / 3` and applying `cyclicShift3`
recovers `polarTheta s α`. -/
theorem cyclicShift3_polarTheta (s α : ℝ) :
    cyclicShift3 (polarTheta s (α + 4 * Real.pi / 3)) = polarTheta s α := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := by positivity
  have hne3 : Real.sqrt 3 ≠ 0 := by positivity
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cyclicShift3_apply_zero, polarTheta, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, polarBasisE1_apply_zero, polarBasisE1_apply_two,
      polarBasisE2_apply_zero, polarBasisE2_apply_two, mul_zero, zero_add]
    rw [Real.sin_add, cos_four_pi_div_three, sin_four_pi_div_three, sqrt6_eq_sqrt2_mul_sqrt3]
    field_simp; ring_nf
  · simp only [Fin.mk_one, Fin.isValue, cyclicShift3_apply_one, polarTheta, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, polarBasisE1_apply_zero, polarBasisE1_apply_one,
      polarBasisE2_apply_zero, polarBasisE2_apply_one]
    rw [Real.cos_add, Real.sin_add, cos_four_pi_div_three, sin_four_pi_div_three,
      sqrt6_eq_sqrt2_mul_sqrt3]
    field_simp; ring_nf; rw [h3]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, cyclicShift3_apply_two, polarTheta, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, polarBasisE1_apply_one, polarBasisE1_apply_two,
      polarBasisE2_apply_one, polarBasisE2_apply_two, mul_zero, zero_add]
    rw [Real.cos_add, Real.sin_add, cos_four_pi_div_three, sin_four_pi_div_three,
      sqrt6_eq_sqrt2_mul_sqrt3]
    field_simp; ring_nf; rw [h3]; ring

/-- Twice applying `cyclicShift3` to `polarTheta s (α + 2π / 3)` recovers `polarTheta s α`. -/
theorem cyclicShift3_cyclicShift3_polarTheta (s α : ℝ) :
    cyclicShift3 (cyclicShift3 (polarTheta s (α + 2 * Real.pi / 3))) = polarTheta s α := by
  have hshift : (α + 4 * Real.pi / 3) + 4 * Real.pi / 3 = (α + 2 * Real.pi / 3) + 2 * Real.pi := by
    ring
  have h2pi : polarTheta s (α + 2 * Real.pi / 3) =
      polarTheta s ((α + 4 * Real.pi / 3) + 4 * Real.pi / 3) := by
    simp [polarTheta, hshift]
  rw [h2pi, cyclicShift3_polarTheta, cyclicShift3_polarTheta]

/-- Symmetry identity `a(c₂ + θ(s, α)) = a(c₄ + θ(s, α + 4π / 3))`. -/
theorem weightA_center2_add_polarTheta (s α : ℝ) :
    weightA ((center2 + polarTheta s α : EuclideanSpace ℝ (Fin 3))) =
      weightA ((center4 + polarTheta s (α + 4 * Real.pi / 3) : EuclideanSpace ℝ (Fin 3))) := by
  have h :
      center2 + polarTheta s α = cyclicShift3 (center4 + polarTheta s (α + 4 * Real.pi / 3)) := by
    rw [map_add, cyclicShift3_center4, cyclicShift3_polarTheta]
  rw [h, weightA_cyclicShift3]

/-- Symmetry identity `a(c₃ + θ(s, α)) = a(c₄ + θ(s, α + 2π / 3))`. -/
theorem weightA_center3_add_polarTheta (s α : ℝ) :
    weightA ((center3 + polarTheta s α : EuclideanSpace ℝ (Fin 3))) =
      weightA ((center4 + polarTheta s (α + 2 * Real.pi / 3) : EuclideanSpace ℝ (Fin 3))) := by
  have h :
      center3 + polarTheta s α =
        cyclicShift3 (cyclicShift3 (center4 + polarTheta s (α + 2 * Real.pi / 3))) := by
    rw [map_add, map_add, cyclicShift3_center4, cyclicShift3_center2,
      cyclicShift3_cyclicShift3_polarTheta]
  rw [h, weightA_cyclicShift3, weightA_cyclicShift3]

/-- Lattice `Λ = ℤ v₁ ⊕ ℤ v₂` in `hyperplaneH`. -/
def latticeLambda : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ m n : ℤ, x = (m : ℝ) • latticeV1 + (n : ℝ) • latticeV2}

@[simp, grind =]
theorem mem_latticeLambda_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ latticeLambda ↔ ∃ m n : ℤ, x = (m : ℝ) • latticeV1 + (n : ℝ) • latticeV2 := Iff.rfl

/-- The zero vector belongs to `latticeLambda`. -/
theorem zero_mem_latticeLambda : (0 : EuclideanSpace ℝ (Fin 3)) ∈ latticeLambda :=
  ⟨0, 0, by simp⟩

/-- Every vector in `latticeLambda` lies in `hyperplaneH`. -/
theorem latticeLambda_subset_H :
    latticeLambda ⊆ (hyperplaneH : Set (EuclideanSpace ℝ (Fin 3))) := by
  rintro x ⟨m, n, rfl⟩
  exact hyperplaneH.add_mem (hyperplaneH.smul_mem _ latticeV1_mem_H)
    (hyperplaneH.smul_mem _ latticeV2_mem_H)

/-- Closure of `latticeLambda` under addition. -/
theorem add_mem_latticeLambda {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ latticeLambda) (hy : y ∈ latticeLambda) : x + y ∈ latticeLambda := by
  rcases hx with ⟨m₁, n₁, rfl⟩
  rcases hy with ⟨m₂, n₂, rfl⟩
  exact ⟨m₁ + m₂, n₁ + n₂, by push_cast; module⟩

/-- Closure of `latticeLambda` under negation. -/
theorem neg_mem_latticeLambda {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ latticeLambda) : -x ∈ latticeLambda := by
  rcases hx with ⟨m, n, rfl⟩
  exact ⟨-m, -n, by push_cast; module⟩

/-! ### 4. Cylindrical Support Neighborhood, Antipodal Functions, and Fourier Extension -/

/-- Open cylinder of radius `ε` centered along the diagonal line `ℝ (1, 1, 1)`. -/
def diagCylinder (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {θ | ‖projH θ‖ < ε}

@[simp, grind =]
theorem mem_diagCylinder_iff (ε : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    θ ∈ diagCylinder ε ↔ ‖projH θ‖ < ε := Iff.rfl

/-- `π ℤ³`-periodization `⋃_{k ∈ ℤ³} (k π + diagCylinder ε)` of the diagonal cylinder. -/
noncomputable def periodicCylinder (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ k : Fin 3 → ℤ,
    (fun θ ↦ (WithLp.toLp 2 fun i ↦ (k i : ℝ) * Real.pi) + θ) '' diagCylinder ε

private lemma projH_pi_int_vec (k : Fin 3 → ℤ) :
    projH (WithLp.toLp 2 fun i ↦ (k i : ℝ) * Real.pi) =
      ((k 0 - k 2 : ℤ) : ℝ) • latticeV1 + ((k 1 - k 2 : ℤ) : ℝ) • latticeV2 := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, projH, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, diagVec3_apply, mul_one, latticeV1_apply_zero, latticeV2_apply_zero]
    push_cast; ring
  · simp only [Fin.mk_one, Fin.isValue, projH, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, diagVec3_apply, mul_one, latticeV1_apply_one, latticeV2_apply_one]
    push_cast; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, projH, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, diagVec3_apply, mul_one, latticeV1_apply_two, latticeV2_apply_two]
    push_cast; ring

/-- Characterization of `periodicCylinder ε` via orthogonal projection onto `hyperplaneH` and the
lattice `latticeLambda`. -/
theorem mem_periodicCylinder_iff_projH (ε : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    θ ∈ periodicCylinder ε ↔ ∃ v ∈ latticeLambda, ‖projH θ - v‖ < ε := by
  constructor
  · simp only [periodicCylinder, Set.mem_iUnion, Set.mem_image, mem_diagCylinder_iff]
    rintro ⟨k, φ, hφ, rfl⟩
    refine ⟨projH (WithLp.toLp 2 fun i ↦ (k i : ℝ) * Real.pi), ?_, ?_⟩
    · rw [projH_pi_int_vec]; exact ⟨k 0 - k 2, k 1 - k 2, rfl⟩
    · rw [projH_add, add_sub_cancel_left]; exact hφ
  · rintro ⟨v, ⟨m, n, rfl⟩, hv⟩
    simp only [periodicCylinder, Set.mem_iUnion, Set.mem_image, mem_diagCylinder_iff]
    let k : Fin 3 → ℤ := ![m, n, 0]
    refine ⟨k, θ - WithLp.toLp 2 (fun i ↦ (k i : ℝ) * Real.pi), ?_, by abel⟩
    rw [projH_sub, projH_pi_int_vec]
    simpa [k] using hv

private lemma pairwise_diff_sq_lt_eight_of_abs_lt {ε' a b c : ℝ} (hε' : 0 < ε')
    (ha : |a| < ε') (hc : |c| < ε') (hab : a ≤ b) (hbc : b ≤ c) :
    (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 < 8 * ε' ^ 2 := by
  have hident :
      (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * (c - a) ^ 2 - 2 * (b - a) * (c - b) := by
    ring
  have hnonneg : 0 ≤ 2 * (b - a) * (c - b) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hab)) (sub_nonneg.mpr hbc)
  have hca_lt : c - a < 2 * ε' := by linarith [(abs_lt.mp ha).1, (abs_lt.mp hc).2]
  have hca_nonneg : 0 ≤ c - a := by linarith
  have hsq : (c - a) ^ 2 < (2 * ε') ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hca_nonneg, abs_of_pos (by positivity)]; exact hca_lt)
  linarith

/-- If every coordinate of `θ` lies within `√(3 / 8) ε` of an integer multiple of `π`, then
`θ ∈ periodicCylinder ε`. -/
theorem mem_periodicCylinder_of_coord_nhds {ε : ℝ} (hε : 0 < ε) {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ : ∀ i : Fin 3, ∃ k : ℤ, |θ i - (k : ℝ) * Real.pi| < Real.sqrt (3 / 8) * ε) :
    θ ∈ periodicCylinder ε := by
  choose k hk using hθ
  simp only [periodicCylinder, Set.mem_iUnion, Set.mem_image, mem_diagCylinder_iff]
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ (k i : ℝ) * Real.pi
  let d : EuclideanSpace ℝ (Fin 3) := θ - p
  refine ⟨k, d, ?_, by simp [d, p]⟩
  let ε' : ℝ := Real.sqrt (3 / 8) * ε
  have hε' : 0 < ε' := by positivity
  have hd : ∀ i : Fin 3, |d i| < ε' := fun i ↦ hk i
  have hsum_lt : (d 0 - d 1) ^ 2 + (d 1 - d 2) ^ 2 + (d 2 - d 0) ^ 2 < 8 * ε' ^ 2 := by
    rcases le_total (d 0) (d 1) with h01 | h10 <;>
      rcases le_total (d 1) (d 2) with h12 | h21 <;>
      rcases le_total (d 0) (d 2) with h02 | h20
    · exact pairwise_diff_sq_lt_eight_of_abs_lt hε' (hd 0) (hd 2) h01 h12
    · exact pairwise_diff_sq_lt_eight_of_abs_lt hε' (hd 0) (hd 2) h01 h12
    · linarith [pairwise_diff_sq_lt_eight_of_abs_lt hε' (hd 0) (hd 1) h02 h21,
        show (d 0 - d 2) ^ 2 + (d 2 - d 1) ^ 2 + (d 1 - d 0) ^ 2 =
          (d 0 - d 1) ^ 2 + (d 1 - d 2) ^ 2 + (d 2 - d 0) ^ 2 by ring]
    · linarith [pairwise_diff_sq_lt_eight_of_abs_lt hε' (hd 2) (hd 1) h20 h01,
        show (d 2 - d 0) ^ 2 + (d 0 - d 1) ^ 2 + (d 1 - d 2) ^ 2 =
          (d 0 - d 1) ^ 2 + (d 1 - d 2) ^ 2 + (d 2 - d 0) ^ 2 by ring]
    · linarith [pairwise_diff_sq_lt_eight_of_abs_lt hε' (hd 1) (hd 2) h10 h02,
        show (d 1 - d 0) ^ 2 + (d 0 - d 2) ^ 2 + (d 2 - d 1) ^ 2 =
          (d 0 - d 1) ^ 2 + (d 1 - d 2) ^ 2 + (d 2 - d 0) ^ 2 by ring]
    · linarith [pairwise_diff_sq_lt_eight_of_abs_lt hε' (hd 1) (hd 0) h12 h20,
        show (d 1 - d 2) ^ 2 + (d 2 - d 0) ^ 2 + (d 0 - d 1) ^ 2 =
          (d 0 - d 1) ^ 2 + (d 1 - d 2) ^ 2 + (d 2 - d 0) ^ 2 by ring]
    · linarith [pairwise_diff_sq_lt_eight_of_abs_lt hε' (hd 2) (hd 0) h21 h10,
        show (d 2 - d 1) ^ 2 + (d 1 - d 0) ^ 2 + (d 0 - d 2) ^ 2 =
          (d 0 - d 1) ^ 2 + (d 1 - d 2) ^ 2 + (d 2 - d 0) ^ 2 by ring]
    · linarith [pairwise_diff_sq_lt_eight_of_abs_lt hε' (hd 2) (hd 0) h21 h10,
        show (d 2 - d 1) ^ 2 + (d 1 - d 0) ^ 2 + (d 0 - d 2) ^ 2 =
          (d 0 - d 1) ^ 2 + (d 1 - d 2) ^ 2 + (d 2 - d 0) ^ 2 by ring]
  have h8 : 8 * ε' ^ 2 = 3 * ε ^ 2 := by
    have hsq : Real.sqrt (3 / 8) ^ 2 = 3 / 8 := Real.sq_sqrt (by norm_num)
    calc
      8 * ε' ^ 2 = 8 * (Real.sqrt (3 / 8) ^ 2 * ε ^ 2) := by simp [ε', mul_pow]
      _ = 8 * (3 / 8 * ε ^ 2) := by rw [hsq]
      _ = 3 * ε ^ 2 := by ring
  have hnorm_sq : ‖projH d‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_projH]; linarith
  nlinarith [norm_nonneg (projH d)]

/-- Coordinatewise `2π`-periodicity of a function on `Fin 3 → ℝ`. -/
def IsTwoPiPeriodic3 (f : (Fin 3 → ℝ) → ℂ) : Prop :=
  ∀ θ i, f (Function.update θ i (θ i + 2 * Real.pi)) = f θ

@[simp, grind =]
theorem isTwoPiPeriodic3_iff (f : (Fin 3 → ℝ) → ℂ) :
    IsTwoPiPeriodic3 f ↔ ∀ θ i, f (Function.update θ i (θ i + 2 * Real.pi)) = f θ := Iff.rfl

/-- Coordinatewise `π`-periodicity (antipodality on `(S¹)³`) of a function on `Fin 3 → ℝ`. -/
def IsAntipodal3 (f : (Fin 3 → ℝ) → ℂ) : Prop :=
  ∀ θ i, f (Function.update θ i (θ i + Real.pi)) = f θ

@[simp, grind =]
theorem isAntipodal3_iff (f : (Fin 3 → ℝ) → ℂ) :
    IsAntipodal3 f ↔ ∀ θ i, f (Function.update θ i (θ i + Real.pi)) = f θ := Iff.rfl

/-- Every antipodal function on `(S¹)³` is `2π`-periodic in each coordinate. -/
theorem IsAntipodal3.isTwoPiPeriodic3 {f : (Fin 3 → ℝ) → ℂ} (hf : IsAntipodal3 f) :
    IsTwoPiPeriodic3 f := by
  intro θ i
  have hupd :
      Function.update θ i (θ i + 2 * Real.pi) =
        Function.update (Function.update θ i (θ i + Real.pi)) i
          (Function.update θ i (θ i + Real.pi) i + Real.pi) := by
    rw [Function.update_self, Function.update_idem]; congr 1; ring
  rw [hupd, hf, hf]

/-- Support localization predicate: `f` vanishes outside `periodicCylinder ε`. -/
def IsLocalized3 (ε : ℝ) (f : (Fin 3 → ℝ) → ℂ) : Prop :=
  ∀ θ : EuclideanSpace ℝ (Fin 3), θ ∉ periodicCylinder ε → f θ = 0

@[simp, grind =]
theorem isLocalized3_iff (ε : ℝ) (f : (Fin 3 → ℝ) → ℂ) :
    IsLocalized3 ε f ↔ ∀ θ : EuclideanSpace ℝ (Fin 3), θ ∉ periodicCylinder ε → f θ = 0 := Iff.rfl

/-- Fourier extension operator `(E g)(ξ) = ∫_{0}^{2π} g(θ) exp(-i ⟪ω(θ), ξ⟫) dθ` for the unit
circle in `ℝ²`. -/
noncomputable def circleExtension (g : ℝ → ℂ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ θ in Set.Ioo 0 (2 * Real.pi), g θ * Complex.exp (-Complex.I * (⟪circlePoint θ, ξ⟫_ℝ : ℂ))

theorem circleExtension_def (g : ℝ → ℂ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    circleExtension g ξ =
      ∫ θ in Set.Ioo 0 (2 * Real.pi),
        g θ * Complex.exp (-Complex.I * (⟪circlePoint θ, ξ⟫_ℝ : ℂ)) := rfl

/-- `L²(S¹) → L⁶(ℝ²)` Fourier extension ratio `Φ(g) = ‖E g‖_{L⁶(ℝ²)} / ‖g‖_{L²(0, 2π)}`. -/
noncomputable def extensionRatio (g : ℝ → ℂ) : ℝ :=
  (eLpNorm (circleExtension g) 6 volume).toReal /
    (eLpNorm g 2 (volume.restrict (Set.Ioo 0 (2 * Real.pi)))).toReal

theorem extensionRatio_def (g : ℝ → ℂ) :
    extensionRatio g =
      (eLpNorm (circleExtension g) 6 volume).toReal /
        (eLpNorm g 2 (volume.restrict (Set.Ioo 0 (2 * Real.pi)))).toReal := rfl

/-- Nonnegativity of the Fourier extension ratio `extensionRatio`. -/
theorem extensionRatio_nonneg (g : ℝ → ℂ) : 0 ≤ extensionRatio g :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

end Papers.arxiv_2304_02345
