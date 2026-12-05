module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Xu, Chao Zheng, "Rigidity of generalized
   Thurston's sphere packings on 3-dimensional manifolds with boundary", arXiv:2309.02457,
   https://arxiv.org/abs/2309.02457, DOI: https://doi.org/10.1142/s0219199724500354. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2309_02457.Section2Algebra
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Pentagon Edge Derivatives, Hessian Negativity, and Jacobian Full Rank

This module develops the first- and second-order differential calculus for the hyperbolic
sphere-packing edge length `l_{ij} = arcosh (sinh r_i sinh r_j + cos Φ_{ij} cosh r_i cosh r_j)`
and the `4 × 6` tetrahedral edge-length Jacobian `(∂l / ∂r)_σ`. All results are proved
unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_02457.spEdgeLength`: hyperbolic sphere-packing edge length.
- `Papers.arxiv_2309_02457.coshTheta`: hyperbolic pentagon cosine `cosh θ_{ij} = ∂l_{ij}/∂r_i`,
  its pentagon cosine-law identity, and lower bound `1 ≤ cosh θ_{ij}`.
- `Papers.arxiv_2309_02457.hasDerivAt_spEdgeLength_left`,
  `Papers.arxiv_2309_02457.hasDerivAt_spEdgeLength_right`,
  `Papers.arxiv_2309_02457.hasFDerivAt_spEdgeLength`,
  `Papers.arxiv_2309_02457.contDiffAt_spEdgeLength`: first derivatives and smoothness of
  `spEdgeLength`.
- `Papers.arxiv_2309_02457.spEdgeHessDiag`, `Papers.arxiv_2309_02457.spEdgeHessOff`,
  `Papers.arxiv_2309_02457.hasDerivAt_coshTheta_left`,
  `Papers.arxiv_2309_02457.hasDerivAt_coshTheta_right`,
  `Papers.arxiv_2309_02457.hasFDerivAt_coshTheta`,
  `Papers.arxiv_2309_02457.spEdgeHessQuad_nonpos`,
  `Papers.arxiv_2309_02457.spEdgeHessQuad_neg`: second partial derivatives of `spEdgeLength`
  and negative (semi-)definiteness of the `2 × 2` edge Hessian.
- `Papers.arxiv_2309_02457.tetraEdgeJacobian`,
  `Papers.arxiv_2309_02457.hasFDerivAt_tetraEdgeLengths`,
  `Papers.arxiv_2309_02457.tetraEdgeJacobian_transpose_injective`,
  `Papers.arxiv_2309_02457.tetraEdgeJacobian_rank`: the `4 × 6` edge-length Jacobian matrix,
  Fréchet derivative of the tetrahedral edge-length map, and its full rank `4`.

## Source correspondence

- `intersectant_sphere_packing0416.tex` (`arXiv:2309.02457`),
  Section 1 (Definition 1.4, Equations (`Eq: SP metric`) and (`Def: CSC`)) and Section 3
  (lines 870–985): edge-length derivative formula, `4 × 6` Jacobian `(∂l/∂r)_σ` of rank `4`,
  second partial derivatives `∂²l_{ij}/∂r_i²` and `∂²l_{ij}/(∂r_i ∂r_j)`, and negative
  definiteness of `Hess_r(l_{ij})`.
-/

public section

namespace Papers.arxiv_2309_02457

/-! ### Hyperbolic Sphere-Packing Edge Length -/

/-- Hyperbolic edge length `l(ϕ, r₁, r₂) = arcosh (sinh r₁ sinh r₂ + cos ϕ cosh r₁ cosh r₂)`
between two hyper-ideal spheres of radii `r₁, r₂` intersecting at angle `ϕ`. -/
noncomputable def spEdgeLength (ϕ r₁ r₂ : ℝ) : ℝ :=
  Real.arcosh (spEdgeCosh ϕ r₁ r₂)

theorem spEdgeLength_def :
    spEdgeLength = fun ϕ r₁ r₂ ↦ Real.arcosh (spEdgeCosh ϕ r₁ r₂) := by rfl

@[simp]
theorem spEdgeLength_apply (ϕ r₁ r₂ : ℝ) :
    spEdgeLength ϕ r₁ r₂ = Real.arcosh (spEdgeCosh ϕ r₁ r₂) := by rfl

theorem spEdgeLength_comm (ϕ r₁ r₂ : ℝ) : spEdgeLength ϕ r₁ r₂ = spEdgeLength ϕ r₂ r₁ := by
  simp only [spEdgeLength_apply, spEdgeCosh_comm]

theorem spEdgeLength_pos {ϕ r₁ r₂ : ℝ} (h : 1 < spEdgeCosh ϕ r₁ r₂) :
    0 < spEdgeLength ϕ r₁ r₂ := by
  rw [spEdgeLength_apply]; exact Real.arcosh_pos h

theorem cosh_spEdgeLength {ϕ r₁ r₂ : ℝ} (h : 1 ≤ spEdgeCosh ϕ r₁ r₂) :
    Real.cosh (spEdgeLength ϕ r₁ r₂) = spEdgeCosh ϕ r₁ r₂ := by
  rw [spEdgeLength_apply]; exact Real.cosh_arcosh h

theorem sinh_spEdgeLength {ϕ r₁ r₂ : ℝ} (h : 1 ≤ spEdgeCosh ϕ r₁ r₂) :
    Real.sinh (spEdgeLength ϕ r₁ r₂) = √(spEdgeCosh ϕ r₁ r₂ ^ 2 - 1) := by
  rw [spEdgeLength_apply]; exact Real.sinh_arcosh h

theorem sinh_spEdgeLength_pos {ϕ r₁ r₂ : ℝ} (h : 1 < spEdgeCosh ϕ r₁ r₂) :
    0 < Real.sinh (spEdgeLength ϕ r₁ r₂) :=
  Real.sinh_pos_iff.mpr (spEdgeLength_pos h)

/-- For tangential spheres (`ϕ = 0`) with non-negative radii, the edge length simplifies to
`r₁ + r₂`. -/
theorem spEdgeLength_zero_weight {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    spEdgeLength 0 r₁ r₂ = r₁ + r₂ := by
  rw [spEdgeLength_apply, spEdgeCosh_apply, Real.cos_zero, one_mul]
  have hcosh : Real.sinh r₁ * Real.sinh r₂ + Real.cosh r₁ * Real.cosh r₂ =
      Real.cosh (r₁ + r₂) := by rw [Real.cosh_add]; ring
  rw [hcosh]
  exact Real.arcosh_cosh (add_nonneg hr₁ hr₂)

/-! ### Hyperbolic Pentagon Cosine `cosh θ_{ij}` -/

/-- Hyperbolic pentagon cosine `cosh θ(ϕ, r₁, r₂) = ∂l(ϕ, r₁, r₂)/∂r₁`. -/
noncomputable def coshTheta (ϕ r₁ r₂ : ℝ) : ℝ :=
  (Real.cosh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.cosh r₂) /
    Real.sinh (spEdgeLength ϕ r₁ r₂)

theorem coshTheta_def :
    coshTheta = fun ϕ r₁ r₂ ↦
      (Real.cosh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.cosh r₂) /
        Real.sinh (spEdgeLength ϕ r₁ r₂) := by rfl

@[simp]
theorem coshTheta_apply (ϕ r₁ r₂ : ℝ) :
    coshTheta ϕ r₁ r₂ =
      (Real.cosh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.cosh r₂) /
        Real.sinh (spEdgeLength ϕ r₁ r₂) := by rfl

/-- Equivalent hyperbolic pentagon cosine-law formula
`cosh θ_{ij} = (sinh r_i cosh l_{ij} + sinh r_j) / (cosh r_i sinh l_{ij})`. -/
theorem coshTheta_eq_pentagon_law {ϕ r₁ r₂ : ℝ} (h : 1 < spEdgeCosh ϕ r₁ r₂) :
    coshTheta ϕ r₁ r₂ =
      (Real.sinh r₁ * Real.cosh (spEdgeLength ϕ r₁ r₂) + Real.sinh r₂) /
        (Real.cosh r₁ * Real.sinh (spEdgeLength ϕ r₁ r₂)) := by
  have hc₁ : Real.cosh r₁ ≠ 0 := (Real.cosh_pos r₁).ne'
  have hs : Real.sinh (spEdgeLength ϕ r₁ r₂) ≠ 0 := (sinh_spEdgeLength_pos h).ne'
  rw [coshTheta_apply, cosh_spEdgeLength h.le, spEdgeCosh_apply]
  have hid : Real.cosh r₁ ^ 2 - Real.sinh r₁ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r₁
  field_simp
  linear_combination Real.sinh r₂ * hid

/-- Algebraic identity `sinh² l - (cosh r₁ sinh r₂ + cos ϕ sinh r₁ cosh r₂)² = -sin² ϕ cosh² r₂`. -/
theorem sinh_spEdgeLength_sq_sub_num_sq {ϕ r₁ r₂ : ℝ} (h : 1 ≤ spEdgeCosh ϕ r₁ r₂) :
    Real.sinh (spEdgeLength ϕ r₁ r₂) ^ 2 -
        (Real.cosh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.cosh r₂) ^ 2 =
      -(Real.sin ϕ ^ 2 * Real.cosh r₂ ^ 2) := by
  have hsl : Real.sinh (spEdgeLength ϕ r₁ r₂) ^ 2 = spEdgeCosh ϕ r₁ r₂ ^ 2 - 1 := by
    have := Real.cosh_sq_sub_sinh_sq (spEdgeLength ϕ r₁ r₂)
    rw [cosh_spEdgeLength h] at this; linarith
  rw [hsl, spEdgeCosh_apply]
  have h1 : Real.cosh r₁ ^ 2 - Real.sinh r₁ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r₁
  have h2 : Real.cosh r₂ ^ 2 - Real.sinh r₂ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r₂
  have h3 : Real.sin ϕ ^ 2 + Real.cos ϕ ^ 2 = 1 := Real.sin_sq_add_cos_sq ϕ
  linear_combination
    (Real.cos ϕ ^ 2 * Real.cosh r₂ ^ 2 - Real.sinh r₂ ^ 2) * h1 + h2 + Real.cosh r₂ ^ 2 * h3

theorem coshTheta_sq {ϕ r₁ r₂ : ℝ} (h : 1 < spEdgeCosh ϕ r₁ r₂) :
    coshTheta ϕ r₁ r₂ ^ 2 =
      1 + (Real.sin ϕ * Real.cosh r₂ / Real.sinh (spEdgeLength ϕ r₁ r₂)) ^ 2 := by
  have hs : Real.sinh (spEdgeLength ϕ r₁ r₂) ≠ 0 := (sinh_spEdgeLength_pos h).ne'
  rw [coshTheta_apply]
  have hdiff := sinh_spEdgeLength_sq_sub_num_sq h.le
  field_simp; linarith

/-- Lower bound `1 ≤ cosh θ_{ij}` for non-negative radii and non-negative cosine weight. -/
theorem one_le_coshTheta {ϕ r₁ r₂ : ℝ} (hϕ : 0 ≤ Real.cos ϕ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (h : 1 < spEdgeCosh ϕ r₁ r₂) : 1 ≤ coshTheta ϕ r₁ r₂ := by
  have hnum_nonneg :
      0 ≤ Real.cosh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.cosh r₂ := by
    have hs₁ : 0 ≤ Real.sinh r₁ := Real.sinh_nonneg_iff.mpr hr₁
    have hs₂ : 0 ≤ Real.sinh r₂ := Real.sinh_nonneg_iff.mpr hr₂
    have hc₁ : 0 ≤ Real.cosh r₁ := (Real.cosh_pos r₁).le
    have hc₂ : 0 ≤ Real.cosh r₂ := (Real.cosh_pos r₂).le
    positivity
  have htheta_nonneg : 0 ≤ coshTheta ϕ r₁ r₂ := by
    rw [coshTheta_apply]
    exact div_nonneg hnum_nonneg (sinh_spEdgeLength_pos h).le
  have hsq : 1 ≤ coshTheta ϕ r₁ r₂ ^ 2 := by
    rw [coshTheta_sq h]
    linarith [sq_nonneg (Real.sin ϕ * Real.cosh r₂ / Real.sinh (spEdgeLength ϕ r₁ r₂))]
  nlinarith

theorem coshTheta_pos {ϕ r₁ r₂ : ℝ} (hϕ : 0 ≤ Real.cos ϕ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h : 1 < spEdgeCosh ϕ r₁ r₂) : 0 < coshTheta ϕ r₁ r₂ :=
  lt_of_lt_of_le zero_lt_one (one_le_coshTheta hϕ hr₁.le hr₂.le h)

/-- For tangential spheres (`ϕ = 0`) with non-negative radii and positive sum, `cosh θ_{ij} = 1`. -/
theorem coshTheta_zero_weight {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hpos : 0 < r₁ + r₂) :
    coshTheta 0 r₁ r₂ = 1 := by
  rw [coshTheta_apply, spEdgeLength_zero_weight hr₁ hr₂, Real.cos_zero, one_mul]
  have hnum : Real.cosh r₁ * Real.sinh r₂ + Real.sinh r₁ * Real.cosh r₂ =
      Real.sinh (r₁ + r₂) := by rw [Real.sinh_add]; ring
  rw [hnum]
  exact div_self (Real.sinh_pos_iff.mpr hpos).ne'

/-! ### First Derivatives and Smoothness of `spEdgeLength` -/

private theorem hasDerivAt_spEdgeCosh_left (ϕ r₁ r₂ : ℝ) :
    HasDerivAt (fun x ↦ spEdgeCosh ϕ x r₂)
      (Real.cosh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.cosh r₂) r₁ := by
  have h1 : HasDerivAt (fun x ↦ Real.sinh x * Real.sinh r₂) (Real.cosh r₁ * Real.sinh r₂) r₁ :=
    (Real.hasDerivAt_sinh r₁).mul_const (Real.sinh r₂)
  have h2 : HasDerivAt (fun x ↦ Real.cos ϕ * Real.cosh x * Real.cosh r₂)
      (Real.cos ϕ * Real.sinh r₁ * Real.cosh r₂) r₁ := by
    simpa [mul_assoc] using ((Real.hasDerivAt_cosh r₁).const_mul (Real.cos ϕ)).mul_const
      (Real.cosh r₂)
  simpa only [spEdgeCosh_apply] using h1.fun_add h2

private theorem hasFDerivAt_spEdgeCosh (ϕ r₁ r₂ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ spEdgeCosh ϕ p.1 p.2)
      ((Real.cosh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.cosh r₂) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.cosh r₂ * Real.sinh r₁ + Real.cos ϕ * Real.sinh r₂ * Real.cosh r₁) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (r₁, r₂) := by
  have hf1 := (Real.hasDerivAt_sinh r₁).comp_hasFDerivAt (r₁, r₂) (hasFDerivAt_fst (𝕜 := ℝ))
  have hf2 := (Real.hasDerivAt_sinh r₂).comp_hasFDerivAt (r₁, r₂) (hasFDerivAt_snd (𝕜 := ℝ))
  have hg1 := (Real.hasDerivAt_cosh r₁).comp_hasFDerivAt (r₁, r₂) (hasFDerivAt_fst (𝕜 := ℝ))
  have hg2 := (Real.hasDerivAt_cosh r₂).comp_hasFDerivAt (r₁, r₂) (hasFDerivAt_snd (𝕜 := ℝ))
  have hsum := (hf1.fun_mul hf2).fun_add ((hg1.const_mul (Real.cos ϕ)).fun_mul hg2)
  simp only [Function.comp_def] at hsum
  simp only [spEdgeCosh_apply]
  refine hsum.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨v₁, v₂⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

private theorem contDiff_spEdgeCosh (ϕ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ spEdgeCosh ϕ p.1 p.2) := by
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.sinh p.1 * Real.sinh p.2) :=
    (Real.contDiff_sinh.comp contDiff_fst).mul (Real.contDiff_sinh.comp contDiff_snd)
  have h2 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.cos ϕ * Real.cosh p.1 * Real.cosh p.2) :=
    (contDiff_const.mul (Real.contDiff_cosh.comp contDiff_fst)).mul
      (Real.contDiff_cosh.comp contDiff_snd)
  simpa only [spEdgeCosh_apply] using h1.add h2

theorem hasDerivAt_spEdgeLength_left {ϕ r₁ r₂ : ℝ} (h : 1 < spEdgeCosh ϕ r₁ r₂) :
    HasDerivAt (fun x ↦ spEdgeLength ϕ x r₂) (coshTheta ϕ r₁ r₂) r₁ := by
  have harc : HasDerivAt Real.arcosh (√(spEdgeCosh ϕ r₁ r₂ ^ 2 - 1))⁻¹ (spEdgeCosh ϕ r₁ r₂) :=
    Real.hasDerivAt_arcosh h
  have hcomp := harc.comp r₁ (hasDerivAt_spEdgeCosh_left ϕ r₁ r₂)
  rw [← sinh_spEdgeLength h.le] at hcomp
  simpa only [spEdgeLength_apply, coshTheta_apply, Function.comp_def, div_eq_inv_mul] using hcomp

theorem hasDerivAt_spEdgeLength_right {ϕ r₁ r₂ : ℝ} (h : 1 < spEdgeCosh ϕ r₁ r₂) :
    HasDerivAt (fun y ↦ spEdgeLength ϕ r₁ y) (coshTheta ϕ r₂ r₁) r₂ := by
  have h' : 1 < spEdgeCosh ϕ r₂ r₁ := by rwa [spEdgeCosh_comm]
  simpa only [spEdgeLength_comm] using hasDerivAt_spEdgeLength_left h'

theorem hasFDerivAt_spEdgeLength {ϕ r₁ r₂ : ℝ} (h : 1 < spEdgeCosh ϕ r₁ r₂) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ spEdgeLength ϕ p.1 p.2)
      (coshTheta ϕ r₁ r₂ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        coshTheta ϕ r₂ r₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₁, r₂) := by
  have harc : HasDerivAt Real.arcosh (√(spEdgeCosh ϕ r₁ r₂ ^ 2 - 1))⁻¹ (spEdgeCosh ϕ r₁ r₂) :=
    Real.hasDerivAt_arcosh h
  have hcomp := harc.comp_hasFDerivAt (r₁, r₂) (hasFDerivAt_spEdgeCosh ϕ r₁ r₂)
  rw [← sinh_spEdgeLength h.le] at hcomp
  simp only [Function.comp_def] at hcomp
  simp only [spEdgeLength_apply]
  refine hcomp.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨v₁, v₂⟩
  simp only [smul_apply, add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, coshTheta_apply, spEdgeLength_comm ϕ r₂ r₁]
  ring

theorem contDiffAt_spEdgeLength {ϕ r₁ r₂ : ℝ} {n : WithTop ℕ∞} (h : 1 < spEdgeCosh ϕ r₁ r₂) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ spEdgeLength ϕ p.1 p.2) (r₁, r₂) :=
  (Real.contDiffAt_arcosh h).comp (r₁, r₂) (contDiff_spEdgeCosh ϕ).contDiffAt

/-! ### Second Derivatives and Negative Definiteness of the Edge Hessian -/

/-- Diagonal second partial derivative `∂²l_{ij} / ∂r_i² = -(sin² ϕ / sinh³ l) cosh l cosh² r₂`. -/
noncomputable def spEdgeHessDiag (ϕ r₁ r₂ : ℝ) : ℝ :=
  -(Real.sin ϕ ^ 2 / Real.sinh (spEdgeLength ϕ r₁ r₂) ^ 3) *
    Real.cosh (spEdgeLength ϕ r₁ r₂) * Real.cosh r₂ ^ 2

theorem spEdgeHessDiag_def :
    spEdgeHessDiag = fun ϕ r₁ r₂ ↦
      -(Real.sin ϕ ^ 2 / Real.sinh (spEdgeLength ϕ r₁ r₂) ^ 3) *
        Real.cosh (spEdgeLength ϕ r₁ r₂) * Real.cosh r₂ ^ 2 := by rfl

@[simp]
theorem spEdgeHessDiag_apply (ϕ r₁ r₂ : ℝ) :
    spEdgeHessDiag ϕ r₁ r₂ =
      -(Real.sin ϕ ^ 2 / Real.sinh (spEdgeLength ϕ r₁ r₂) ^ 3) *
        Real.cosh (spEdgeLength ϕ r₁ r₂) * Real.cosh r₂ ^ 2 := by rfl

/-- Off-diagonal second partial derivative
`∂²l_{ij} / (∂r_i ∂r_j) = -(sin² ϕ / sinh³ l) cosh r₁ cosh r₂`. -/
noncomputable def spEdgeHessOff (ϕ r₁ r₂ : ℝ) : ℝ :=
  -(Real.sin ϕ ^ 2 / Real.sinh (spEdgeLength ϕ r₁ r₂) ^ 3) * Real.cosh r₁ * Real.cosh r₂

theorem spEdgeHessOff_def :
    spEdgeHessOff = fun ϕ r₁ r₂ ↦
      -(Real.sin ϕ ^ 2 / Real.sinh (spEdgeLength ϕ r₁ r₂) ^ 3) * Real.cosh r₁ * Real.cosh r₂ := by
  rfl

@[simp]
theorem spEdgeHessOff_apply (ϕ r₁ r₂ : ℝ) :
    spEdgeHessOff ϕ r₁ r₂ =
      -(Real.sin ϕ ^ 2 / Real.sinh (spEdgeLength ϕ r₁ r₂) ^ 3) * Real.cosh r₁ * Real.cosh r₂ := by
  rfl

theorem spEdgeHessOff_comm (ϕ r₁ r₂ : ℝ) : spEdgeHessOff ϕ r₁ r₂ = spEdgeHessOff ϕ r₂ r₁ := by
  simp only [spEdgeHessOff_apply, spEdgeLength_comm]; ring

private theorem offDiag_numerator_identity (ϕ r₁ r₂ : ℝ) :
    (Real.cosh r₁ * Real.cosh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.sinh r₂) *
        (spEdgeCosh ϕ r₁ r₂ ^ 2 - 1) -
      spEdgeCosh ϕ r₁ r₂ *
        (Real.cosh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.cosh r₂) *
        (Real.cosh r₂ * Real.sinh r₁ + Real.cos ϕ * Real.sinh r₂ * Real.cosh r₁) =
      -(Real.sin ϕ ^ 2 * Real.cosh r₁ * Real.cosh r₂) := by
  rw [spEdgeCosh_apply]
  have h1 : Real.cosh r₁ ^ 2 - Real.sinh r₁ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r₁
  have h2 : Real.cosh r₂ ^ 2 - Real.sinh r₂ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r₂
  have h3 : Real.sin ϕ ^ 2 + Real.cos ϕ ^ 2 = 1 := Real.sin_sq_add_cos_sq ϕ
  have hmc :
      (Real.cosh r₁ * Real.cosh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.sinh r₂) *
          (Real.sinh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.cosh r₁ * Real.cosh r₂) -
        (Real.cosh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.cosh r₂) *
          (Real.cosh r₂ * Real.sinh r₁ + Real.cos ϕ * Real.sinh r₂ * Real.cosh r₁) =
        Real.cos ϕ := by
    calc
      _ = Real.cos ϕ * (Real.cosh r₁ ^ 2 - Real.sinh r₁ ^ 2) *
            (Real.cosh r₂ ^ 2 - Real.sinh r₂ ^ 2) := by ring
      _ = Real.cos ϕ := by rw [h1, h2]; ring
  calc
    _ = (Real.sinh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.cosh r₁ * Real.cosh r₂) *
          ((Real.cosh r₁ * Real.cosh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.sinh r₂) *
              (Real.sinh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.cosh r₁ * Real.cosh r₂) -
            (Real.cosh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.cosh r₂) *
              (Real.cosh r₂ * Real.sinh r₁ + Real.cos ϕ * Real.sinh r₂ * Real.cosh r₁)) -
          (Real.cosh r₁ * Real.cosh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.sinh r₂) := by ring
    _ = (Real.sinh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.cosh r₁ * Real.cosh r₂) * Real.cos ϕ -
          (Real.cosh r₁ * Real.cosh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.sinh r₂) := by rw [hmc]
    _ = (Real.cos ϕ ^ 2 - 1) * Real.cosh r₁ * Real.cosh r₂ := by ring
    _ = -(Real.sin ϕ ^ 2 * Real.cosh r₁ * Real.cosh r₂) := by
          linear_combination Real.cosh r₁ * Real.cosh r₂ * h3

theorem hasDerivAt_coshTheta_left {ϕ r₁ r₂ : ℝ} (h : 1 < spEdgeCosh ϕ r₁ r₂) :
    HasDerivAt (fun x ↦ coshTheta ϕ x r₂) (spEdgeHessDiag ϕ r₁ r₂) r₁ := by
  have hs : Real.sinh (spEdgeLength ϕ r₁ r₂) ≠ 0 := (sinh_spEdgeLength_pos h).ne'
  have hnum : HasDerivAt
      (fun x ↦ Real.cosh x * Real.sinh r₂ + Real.cos ϕ * Real.sinh x * Real.cosh r₂)
      (spEdgeCosh ϕ r₁ r₂) r₁ := by
    have h1 := (Real.hasDerivAt_cosh r₁).mul_const (Real.sinh r₂)
    have h2 : HasDerivAt (fun x ↦ Real.cos ϕ * Real.sinh x * Real.cosh r₂)
        (Real.cos ϕ * Real.cosh r₁ * Real.cosh r₂) r₁ := by
      simpa [mul_assoc] using ((Real.hasDerivAt_sinh r₁).const_mul (Real.cos ϕ)).mul_const
        (Real.cosh r₂)
    simpa only [spEdgeCosh_apply] using h1.fun_add h2
  have hden : HasDerivAt (fun x ↦ Real.sinh (spEdgeLength ϕ x r₂))
      (Real.cosh (spEdgeLength ϕ r₁ r₂) * coshTheta ϕ r₁ r₂) r₁ := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sinh (spEdgeLength ϕ r₁ r₂)).comp r₁ (hasDerivAt_spEdgeLength_left h)
  have hdiv := hnum.fun_div hden hs
  simp only [coshTheta_apply]
  refine hdiv.congr_deriv ?_
  have hdiff := sinh_spEdgeLength_sq_sub_num_sq h.le
  rw [spEdgeHessDiag_apply, coshTheta_apply, cosh_spEdgeLength h.le]
  field_simp
  linear_combination hdiff

theorem hasDerivAt_coshTheta_right {ϕ r₁ r₂ : ℝ} (h : 1 < spEdgeCosh ϕ r₁ r₂) :
    HasDerivAt (fun y ↦ coshTheta ϕ r₁ y) (spEdgeHessOff ϕ r₁ r₂) r₂ := by
  have hs : Real.sinh (spEdgeLength ϕ r₁ r₂) ≠ 0 := (sinh_spEdgeLength_pos h).ne'
  have hnum : HasDerivAt
      (fun y ↦ Real.cosh r₁ * Real.sinh y + Real.cos ϕ * Real.sinh r₁ * Real.cosh y)
      (Real.cosh r₁ * Real.cosh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.sinh r₂) r₂ := by
    have h1 := (Real.hasDerivAt_sinh r₂).const_mul (Real.cosh r₁)
    have h2 := (Real.hasDerivAt_cosh r₂).const_mul (Real.cos ϕ * Real.sinh r₁)
    simpa only [mul_assoc] using h1.fun_add h2
  have hden : HasDerivAt (fun y ↦ Real.sinh (spEdgeLength ϕ r₁ y))
      (Real.cosh (spEdgeLength ϕ r₁ r₂) * coshTheta ϕ r₂ r₁) r₂ := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sinh (spEdgeLength ϕ r₁ r₂)).comp r₂ (hasDerivAt_spEdgeLength_right h)
  have hdiv := hnum.fun_div hden hs
  simp only [coshTheta_apply]
  refine hdiv.congr_deriv ?_
  have hsl : Real.sinh (spEdgeLength ϕ r₁ r₂) ^ 2 = spEdgeCosh ϕ r₁ r₂ ^ 2 - 1 := by
    have := Real.cosh_sq_sub_sinh_sq (spEdgeLength ϕ r₁ r₂)
    rw [cosh_spEdgeLength h.le] at this; linarith
  have hid := offDiag_numerator_identity ϕ r₁ r₂
  rw [spEdgeHessOff_apply, coshTheta_apply, spEdgeLength_comm ϕ r₂ r₁, cosh_spEdgeLength h.le]
  field_simp
  linear_combination
    (Real.cosh r₁ * Real.cosh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.sinh r₂) * hsl + hid

theorem hasFDerivAt_coshTheta {ϕ r₁ r₂ : ℝ} (h : 1 < spEdgeCosh ϕ r₁ r₂) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ coshTheta ϕ p.1 p.2)
      (spEdgeHessDiag ϕ r₁ r₂ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        spEdgeHessOff ϕ r₁ r₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₁, r₂) := by
  have hs : Real.sinh (spEdgeLength ϕ r₁ r₂) ≠ 0 := (sinh_spEdgeLength_pos h).ne'
  have hc1 := (Real.hasDerivAt_cosh r₁).comp_hasFDerivAt (r₁, r₂) (hasFDerivAt_fst (𝕜 := ℝ))
  have hs2 := (Real.hasDerivAt_sinh r₂).comp_hasFDerivAt (r₁, r₂) (hasFDerivAt_snd (𝕜 := ℝ))
  have hs1 := (Real.hasDerivAt_sinh r₁).comp_hasFDerivAt (r₁, r₂) (hasFDerivAt_fst (𝕜 := ℝ))
  have hc2 := (Real.hasDerivAt_cosh r₂).comp_hasFDerivAt (r₁, r₂) (hasFDerivAt_snd (𝕜 := ℝ))
  have hnum := (hc1.fun_mul hs2).fun_add ((hs1.const_mul (Real.cos ϕ)).fun_mul hc2)
  have hden :=
    (Real.hasDerivAt_sinh (spEdgeLength ϕ r₁ r₂)).comp_hasFDerivAt (r₁, r₂)
      (hasFDerivAt_spEdgeLength h)
  have hinv := (hasDerivAt_inv hs).comp_hasFDerivAt (r₁, r₂) hden
  have hdiv := hnum.fun_mul hinv
  simp only [Function.comp_def, ← div_eq_mul_inv] at hdiv
  simp only [coshTheta_apply]
  refine hdiv.congr_fderiv ?_
  have hdiff := sinh_spEdgeLength_sq_sub_num_sq h.le
  have hsl : Real.sinh (spEdgeLength ϕ r₁ r₂) ^ 2 = spEdgeCosh ϕ r₁ r₂ ^ 2 - 1 := by
    have := Real.cosh_sq_sub_sinh_sq (spEdgeLength ϕ r₁ r₂)
    rw [cosh_spEdgeLength h.le] at this; linarith
  have hid := offDiag_numerator_identity ϕ r₁ r₂
  apply ContinuousLinearMap.ext
  rintro ⟨v₁, v₂⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, spEdgeHessDiag_apply, spEdgeHessOff_apply,
    coshTheta_apply, spEdgeLength_comm ϕ r₂ r₁, cosh_spEdgeLength h.le]
  field_simp
  have h1 :
      (Real.sinh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.cosh r₁ * Real.cosh r₂) *
          Real.sinh (spEdgeLength ϕ r₁ r₂) ^ 2 -
        spEdgeCosh ϕ r₁ r₂ *
          (Real.cosh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.cosh r₂) ^ 2 =
      -(Real.sin ϕ ^ 2 * spEdgeCosh ϕ r₁ r₂ * Real.cosh r₂ ^ 2) := by
    rw [← spEdgeCosh_apply]
    linear_combination spEdgeCosh ϕ r₁ r₂ * hdiff
  have h2 :
      (Real.cosh r₁ * Real.cosh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.sinh r₂) *
          Real.sinh (spEdgeLength ϕ r₁ r₂) ^ 2 -
        spEdgeCosh ϕ r₁ r₂ *
          (Real.cosh r₁ * Real.sinh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.cosh r₂) *
          (Real.cosh r₂ * Real.sinh r₁ + Real.cos ϕ * Real.sinh r₂ * Real.cosh r₁) =
      -(Real.sin ϕ ^ 2 * Real.cosh r₁ * Real.cosh r₂) := by
    linear_combination
      (Real.cosh r₁ * Real.cosh r₂ + Real.cos ϕ * Real.sinh r₁ * Real.sinh r₂) * hsl + hid
  linear_combination v₁ * h1 + v₂ * h2

theorem contDiffAt_coshTheta {ϕ r₁ r₂ : ℝ} {n : WithTop ℕ∞} (h : 1 < spEdgeCosh ϕ r₁ r₂) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ coshTheta ϕ p.1 p.2) (r₁, r₂) := by
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.cosh p.1 * Real.sinh p.2) :=
    (Real.contDiff_cosh.comp contDiff_fst).mul (Real.contDiff_sinh.comp contDiff_snd)
  have h2 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.cos ϕ * Real.sinh p.1 * Real.cosh p.2) :=
    (contDiff_const.mul (Real.contDiff_sinh.comp contDiff_fst)).mul
      (Real.contDiff_cosh.comp contDiff_snd)
  have hden : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ Real.sinh (spEdgeLength ϕ p.1 p.2)) (r₁, r₂) :=
    Real.contDiff_sinh.contDiffAt.comp (r₁, r₂) (contDiffAt_spEdgeLength h)
  simpa only [coshTheta_apply, Pi.div_def] using
    (h1.add h2).contDiffAt.div hden (sinh_spEdgeLength_pos h).ne'

theorem continuousAt_coshTheta {ϕ r₁ r₂ : ℝ} (h : 1 < spEdgeCosh ϕ r₁ r₂) :
    ContinuousAt (fun p : ℝ × ℝ ↦ coshTheta ϕ p.1 p.2) (r₁, r₂) :=
  (contDiffAt_coshTheta (n := 0) h).continuousAt

theorem continuousAt_spEdgeHessDiag {ϕ r₁ r₂ : ℝ} (h : 1 < spEdgeCosh ϕ r₁ r₂) :
    ContinuousAt (fun p : ℝ × ℝ ↦ spEdgeHessDiag ϕ p.1 p.2) (r₁, r₂) := by
  have hl : ContinuousAt (fun p : ℝ × ℝ ↦ spEdgeLength ϕ p.1 p.2) (r₁, r₂) :=
    (contDiffAt_spEdgeLength (n := 0) h).continuousAt
  have hs : ContinuousAt (fun p : ℝ × ℝ ↦ Real.sinh (spEdgeLength ϕ p.1 p.2) ^ 3) (r₁, r₂) :=
    (Real.continuous_sinh.continuousAt.comp hl).pow 3
  have hc : ContinuousAt (fun p : ℝ × ℝ ↦ Real.cosh (spEdgeLength ϕ p.1 p.2)) (r₁, r₂) :=
    Real.continuous_cosh.continuousAt.comp hl
  have hc2 : ContinuousAt (fun p : ℝ × ℝ ↦ Real.cosh p.2 ^ 2) (r₁, r₂) :=
    (Real.continuous_cosh.comp continuous_snd).continuousAt.pow 2
  have hne : Real.sinh (spEdgeLength ϕ r₁ r₂) ^ 3 ≠ 0 := pow_ne_zero 3 (sinh_spEdgeLength_pos h).ne'
  simpa only [spEdgeHessDiag_apply, Pi.neg_apply, Pi.div_apply] using
    (((continuousAt_const.div hs hne).neg).fun_mul hc).fun_mul hc2

theorem continuousAt_spEdgeHessOff {ϕ r₁ r₂ : ℝ} (h : 1 < spEdgeCosh ϕ r₁ r₂) :
    ContinuousAt (fun p : ℝ × ℝ ↦ spEdgeHessOff ϕ p.1 p.2) (r₁, r₂) := by
  have hl : ContinuousAt (fun p : ℝ × ℝ ↦ spEdgeLength ϕ p.1 p.2) (r₁, r₂) :=
    (contDiffAt_spEdgeLength (n := 0) h).continuousAt
  have hs : ContinuousAt (fun p : ℝ × ℝ ↦ Real.sinh (spEdgeLength ϕ p.1 p.2) ^ 3) (r₁, r₂) :=
    (Real.continuous_sinh.continuousAt.comp hl).pow 3
  have hc1 : ContinuousAt (fun p : ℝ × ℝ ↦ Real.cosh p.1) (r₁, r₂) :=
    (Real.continuous_cosh.comp continuous_fst).continuousAt
  have hc2 : ContinuousAt (fun p : ℝ × ℝ ↦ Real.cosh p.2) (r₁, r₂) :=
    (Real.continuous_cosh.comp continuous_snd).continuousAt
  have hne : Real.sinh (spEdgeLength ϕ r₁ r₂) ^ 3 ≠ 0 := pow_ne_zero 3 (sinh_spEdgeLength_pos h).ne'
  simpa only [spEdgeHessOff_apply, Pi.neg_apply, Pi.div_apply] using
    (((continuousAt_const.div hs hne).neg).fun_mul hc1).fun_mul hc2

/-- Quadratic form `vᵀ Hess_r(l_{ij}) v` of the `2 × 2` edge-length Hessian. -/
noncomputable def spEdgeHessQuad (ϕ r₁ r₂ v₁ v₂ : ℝ) : ℝ :=
  spEdgeHessDiag ϕ r₁ r₂ * v₁ ^ 2 +
    2 * spEdgeHessOff ϕ r₁ r₂ * v₁ * v₂ +
    spEdgeHessDiag ϕ r₂ r₁ * v₂ ^ 2

theorem spEdgeHessQuad_def :
    spEdgeHessQuad = fun ϕ r₁ r₂ v₁ v₂ ↦
      spEdgeHessDiag ϕ r₁ r₂ * v₁ ^ 2 +
        2 * spEdgeHessOff ϕ r₁ r₂ * v₁ * v₂ +
        spEdgeHessDiag ϕ r₂ r₁ * v₂ ^ 2 := by rfl

@[simp]
theorem spEdgeHessQuad_apply (ϕ r₁ r₂ v₁ v₂ : ℝ) :
    spEdgeHessQuad ϕ r₁ r₂ v₁ v₂ =
      spEdgeHessDiag ϕ r₁ r₂ * v₁ ^ 2 +
        2 * spEdgeHessOff ϕ r₁ r₂ * v₁ * v₂ +
        spEdgeHessDiag ϕ r₂ r₁ * v₂ ^ 2 := by rfl

private theorem spEdgeHessQuad_eq_factor (ϕ r₁ r₂ v₁ v₂ : ℝ) :
    spEdgeHessQuad ϕ r₁ r₂ v₁ v₂ =
      -(Real.sin ϕ ^ 2 / Real.sinh (spEdgeLength ϕ r₁ r₂) ^ 3) *
        ((Real.cosh (spEdgeLength ϕ r₁ r₂) - 1) *
            ((Real.cosh r₂ * v₁) ^ 2 + (Real.cosh r₁ * v₂) ^ 2) +
          (Real.cosh r₂ * v₁ + Real.cosh r₁ * v₂) ^ 2) := by
  simp only [spEdgeHessQuad_apply, spEdgeHessDiag_apply, spEdgeHessOff_apply,
    spEdgeLength_comm ϕ r₂ r₁]
  ring

/-- The `2 × 2` edge-length Hessian is negative semi-definite whenever `1 < spEdgeCosh ϕ r₁ r₂`. -/
theorem spEdgeHessQuad_nonpos {ϕ r₁ r₂ : ℝ} (h : 1 < spEdgeCosh ϕ r₁ r₂) (v₁ v₂ : ℝ) :
    spEdgeHessQuad ϕ r₁ r₂ v₁ v₂ ≤ 0 := by
  rw [spEdgeHessQuad_eq_factor, cosh_spEdgeLength h.le]
  have hs : 0 < Real.sinh (spEdgeLength ϕ r₁ r₂) ^ 3 := pow_pos (sinh_spEdgeLength_pos h) 3
  have hfac : 0 ≤ Real.sin ϕ ^ 2 / Real.sinh (spEdgeLength ϕ r₁ r₂) ^ 3 := by positivity
  have hc : 0 < spEdgeCosh ϕ r₁ r₂ - 1 := by linarith
  have hquad : 0 ≤ (spEdgeCosh ϕ r₁ r₂ - 1) *
      ((Real.cosh r₂ * v₁) ^ 2 + (Real.cosh r₁ * v₂) ^ 2) +
      (Real.cosh r₂ * v₁ + Real.cosh r₁ * v₂) ^ 2 := by positivity
  nlinarith

/-- The `2 × 2` edge-length Hessian is strictly negative definite whenever `1 < spEdgeCosh ϕ r₁ r₂`
and `sin ϕ ≠ 0`. -/
theorem spEdgeHessQuad_neg {ϕ r₁ r₂ v₁ v₂ : ℝ} (h : 1 < spEdgeCosh ϕ r₁ r₂)
    (hsin : Real.sin ϕ ≠ 0) (hv : (v₁, v₂) ≠ (0, 0)) :
    spEdgeHessQuad ϕ r₁ r₂ v₁ v₂ < 0 := by
  rw [spEdgeHessQuad_eq_factor, cosh_spEdgeLength h.le]
  have hs : 0 < Real.sinh (spEdgeLength ϕ r₁ r₂) ^ 3 := pow_pos (sinh_spEdgeLength_pos h) 3
  have hfac : 0 < Real.sin ϕ ^ 2 / Real.sinh (spEdgeLength ϕ r₁ r₂) ^ 3 :=
    div_pos (sq_pos_of_ne_zero hsin) hs
  have hc : 0 < spEdgeCosh ϕ r₁ r₂ - 1 := by linarith
  have hv_sq : 0 < (Real.cosh r₂ * v₁) ^ 2 + (Real.cosh r₁ * v₂) ^ 2 := by
    by_cases hv1 : v₁ = 0
    · have hv2 : v₂ ≠ 0 := fun h0 ↦ hv (Prod.ext hv1 h0)
      have hpos2 : 0 < (Real.cosh r₁ * v₂) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero (Real.cosh_pos r₁).ne' hv2)
      linarith [sq_nonneg (Real.cosh r₂ * v₁)]
    · have hpos1 : 0 < (Real.cosh r₂ * v₁) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero (Real.cosh_pos r₂).ne' hv1)
      linarith [sq_nonneg (Real.cosh r₁ * v₂)]
  have hquad : 0 < (spEdgeCosh ϕ r₁ r₂ - 1) *
      ((Real.cosh r₂ * v₁) ^ 2 + (Real.cosh r₁ * v₂) ^ 2) +
      (Real.cosh r₂ * v₁ + Real.cosh r₁ * v₂) ^ 2 := by
    nlinarith [sq_nonneg (Real.cosh r₂ * v₁ + Real.cosh r₁ * v₂)]
  nlinarith

/-! ### Tetrahedron `4 × 6` Edge-Length Jacobian and Full Rank -/

/-- The `4 × 6` Jacobian matrix `(∂l / ∂r)_σ` for a truncated tetrahedron with edge weights
`Φ : Fin 6 → ℝ` and vertex radii `r : Fin 4 → ℝ`. -/
noncomputable def tetraEdgeJacobian (Φ : Fin 6 → ℝ) (r : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 6) ℝ :=
  fun ν e ↦
    if ν = tetraEdgeFst e then
      coshTheta (Φ e) (r (tetraEdgeFst e)) (r (tetraEdgeSnd e))
    else if ν = tetraEdgeSnd e then
      coshTheta (Φ e) (r (tetraEdgeSnd e)) (r (tetraEdgeFst e))
    else 0

theorem tetraEdgeJacobian_def :
    tetraEdgeJacobian = fun Φ r ν e ↦
      if ν = tetraEdgeFst e then
        coshTheta (Φ e) (r (tetraEdgeFst e)) (r (tetraEdgeSnd e))
      else if ν = tetraEdgeSnd e then
        coshTheta (Φ e) (r (tetraEdgeSnd e)) (r (tetraEdgeFst e))
      else 0 := by rfl

@[simp]
theorem tetraEdgeJacobian_apply (Φ : Fin 6 → ℝ) (r : Fin 4 → ℝ) (ν : Fin 4) (e : Fin 6) :
    tetraEdgeJacobian Φ r ν e =
      if ν = tetraEdgeFst e then
        coshTheta (Φ e) (r (tetraEdgeFst e)) (r (tetraEdgeSnd e))
      else if ν = tetraEdgeSnd e then
        coshTheta (Φ e) (r (tetraEdgeSnd e)) (r (tetraEdgeFst e))
      else 0 := by rfl

theorem tetraEdgeJacobian_transpose_mulVec_apply (Φ : Fin 6 → ℝ) (r v : Fin 4 → ℝ) (e : Fin 6) :
    (tetraEdgeJacobian Φ r).transpose.mulVec v e =
      coshTheta (Φ e) (r (tetraEdgeFst e)) (r (tetraEdgeSnd e)) * v (tetraEdgeFst e) +
        coshTheta (Φ e) (r (tetraEdgeSnd e)) (r (tetraEdgeFst e)) * v (tetraEdgeSnd e) := by
  have hne : tetraEdgeFst e ≠ tetraEdgeSnd e := by
    match e with
    | 0 => simp [tetraEdgeFst_zero, tetraEdgeSnd_zero]
    | 1 => simp [tetraEdgeFst_one, tetraEdgeSnd_one]
    | 2 => simp [tetraEdgeFst_two, tetraEdgeSnd_two]
    | 3 => simp [tetraEdgeFst_three, tetraEdgeSnd_three]
    | 4 => simp [tetraEdgeFst_four, tetraEdgeSnd_four]
    | 5 => simp [tetraEdgeFst_five, tetraEdgeSnd_five]
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_add (tetraEdgeFst e) (tetraEdgeSnd e) hne]
  · simp only [Matrix.transpose_apply, tetraEdgeJacobian_apply, ↓reduceIte, hne.symm]
  · intro ν _ hν
    simp only [Matrix.transpose_apply, tetraEdgeJacobian_apply, hν, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The Fréchet derivative of the tetrahedral edge-length map `r ↦ (l_e(r))_{e : Fin 6}` is
multiplication by `(tetraEdgeJacobian Φ r).transpose`. -/
theorem hasFDerivAt_tetraEdgeLengths {Φ : Fin 6 → ℝ} {r : Fin 4 → ℝ}
    (hcosh : ∀ e : Fin 6, 1 < tetraEdgeCosh Φ r e) :
    HasFDerivAt
      (fun r : Fin 4 → ℝ ↦ fun e : Fin 6 ↦
        spEdgeLength (Φ e) (r (tetraEdgeFst e)) (r (tetraEdgeSnd e)))
      (Matrix.mulVecLin (tetraEdgeJacobian Φ r).transpose).toContinuousLinearMap r := by
  rw [hasFDerivAt_pi']
  intro e
  have hcoord :
      HasFDerivAt (fun x : Fin 4 → ℝ ↦ (x (tetraEdgeFst e), x (tetraEdgeSnd e)))
        ((ContinuousLinearMap.proj (R := ℝ) (tetraEdgeFst e)).prod
          (ContinuousLinearMap.proj (R := ℝ) (tetraEdgeSnd e))) r :=
    (hasFDerivAt_apply (tetraEdgeFst e) r).prodMk (hasFDerivAt_apply (tetraEdgeSnd e) r)
  have hce : 1 < spEdgeCosh (Φ e) (r (tetraEdgeFst e)) (r (tetraEdgeSnd e)) := by
    simpa only [tetraEdgeCosh_apply] using hcosh e
  have hcomp := (hasFDerivAt_spEdgeLength hce).comp r hcoord
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    tetraEdgeJacobian_transpose_mulVec_apply]

/-- Odd-cycle injectivity of `(tetraEdgeJacobian Φ r).transpose`: if every `cosh θ` entry along
the six tetrahedron edges is strictly positive, then `(tetraEdgeJacobian Φ r).transpose.mulVec v
= 0` forces `v = 0`. -/
theorem tetraEdgeJacobian_transpose_injective_of_pos {Φ : Fin 6 → ℝ} {r : Fin 4 → ℝ}
    (hpos₁ : ∀ e : Fin 6, 0 < coshTheta (Φ e) (r (tetraEdgeFst e)) (r (tetraEdgeSnd e)))
    (hpos₂ : ∀ e : Fin 6, 0 < coshTheta (Φ e) (r (tetraEdgeSnd e)) (r (tetraEdgeFst e)))
    {v : Fin 4 → ℝ} (hv : (tetraEdgeJacobian Φ r).transpose.mulVec v = 0) : v = 0 := by
  have he : ∀ e : Fin 6,
      coshTheta (Φ e) (r (tetraEdgeFst e)) (r (tetraEdgeSnd e)) * v (tetraEdgeFst e) +
        coshTheta (Φ e) (r (tetraEdgeSnd e)) (r (tetraEdgeFst e)) * v (tetraEdgeSnd e) = 0 := by
    intro e
    have h0 := congr_fun hv e
    rwa [tetraEdgeJacobian_transpose_mulVec_apply, Pi.zero_apply] at h0
  have h0 := he 0; simp only [tetraEdgeFst_zero, tetraEdgeSnd_zero] at h0
  have h1 := he 1; simp only [tetraEdgeFst_one, tetraEdgeSnd_one] at h1
  have h2 := he 2; simp only [tetraEdgeFst_two, tetraEdgeSnd_two] at h2
  have h3 := he 3; simp only [tetraEdgeFst_three, tetraEdgeSnd_three] at h3
  have ha0 : 0 < coshTheta (Φ 0) (r 0) (r 1) := by simpa using hpos₁ 0
  have hb0 : 0 < coshTheta (Φ 0) (r 1) (r 0) := by simpa using hpos₂ 0
  have ha1 : 0 < coshTheta (Φ 1) (r 0) (r 2) := by simpa using hpos₁ 1
  have hb1 : 0 < coshTheta (Φ 1) (r 2) (r 0) := by simpa using hpos₂ 1
  have hb2 : 0 < coshTheta (Φ 2) (r 3) (r 0) := by simpa using hpos₂ 2
  have ha3 : 0 < coshTheta (Φ 3) (r 1) (r 2) := by simpa using hpos₁ 3
  have hb3 : 0 < coshTheta (Φ 3) (r 2) (r 1) := by simpa using hpos₂ 3
  have hcomb :
      (coshTheta (Φ 3) (r 1) (r 2) * coshTheta (Φ 0) (r 0) (r 1) * coshTheta (Φ 1) (r 2) (r 0) +
        coshTheta (Φ 3) (r 2) (r 1) * coshTheta (Φ 1) (r 0) (r 2) *
          coshTheta (Φ 0) (r 1) (r 0)) * v 0 = 0 := by
    linear_combination
      coshTheta (Φ 1) (r 2) (r 0) * coshTheta (Φ 3) (r 1) (r 2) * h0 +
      coshTheta (Φ 0) (r 1) (r 0) * coshTheta (Φ 3) (r 2) (r 1) * h1 -
      coshTheta (Φ 0) (r 1) (r 0) * coshTheta (Φ 1) (r 2) (r 0) * h3
  have hcoeff_pos :
      0 < coshTheta (Φ 3) (r 1) (r 2) * coshTheta (Φ 0) (r 0) (r 1) * coshTheta (Φ 1) (r 2) (r 0) +
        coshTheta (Φ 3) (r 2) (r 1) * coshTheta (Φ 1) (r 0) (r 2) *
          coshTheta (Φ 0) (r 1) (r 0) := by positivity
  have hv0 : v 0 = 0 := (mul_eq_zero.mp hcomb).resolve_left hcoeff_pos.ne'
  have hv1 : v 1 = 0 := by
    have : coshTheta (Φ 0) (r 1) (r 0) * v 1 = 0 := by
      linear_combination h0 - coshTheta (Φ 0) (r 0) (r 1) * hv0
    exact (mul_eq_zero.mp this).resolve_left hb0.ne'
  have hv2 : v 2 = 0 := by
    have : coshTheta (Φ 1) (r 2) (r 0) * v 2 = 0 := by
      linear_combination h1 - coshTheta (Φ 1) (r 0) (r 2) * hv0
    exact (mul_eq_zero.mp this).resolve_left hb1.ne'
  have hv3 : v 3 = 0 := by
    have : coshTheta (Φ 2) (r 3) (r 0) * v 3 = 0 := by
      linear_combination h2 - coshTheta (Φ 2) (r 0) (r 3) * hv0
    exact (mul_eq_zero.mp this).resolve_left hb2.ne'
  ext ν
  fin_cases ν <;> simp [hv0, hv1, hv2, hv3]

/-- Full-rank injectivity of `(tetraEdgeJacobian Φ r).transpose` on positive radii with
non-negative edge weight cosines and ultraparallel edges. -/
theorem tetraEdgeJacobian_transpose_injective {Φ : Fin 6 → ℝ} {r : Fin 4 → ℝ}
    (hΦ : ∀ e : Fin 6, 0 ≤ Real.cos (Φ e)) (hr : ∀ ν : Fin 4, 0 < r ν)
    (hcosh : ∀ e : Fin 6, 1 < tetraEdgeCosh Φ r e) {v : Fin 4 → ℝ}
    (hv : (tetraEdgeJacobian Φ r).transpose.mulVec v = 0) : v = 0 := by
  refine tetraEdgeJacobian_transpose_injective_of_pos ?_ ?_ hv
  · intro e
    have hce : 1 < spEdgeCosh (Φ e) (r (tetraEdgeFst e)) (r (tetraEdgeSnd e)) := by
      simpa only [tetraEdgeCosh_apply] using hcosh e
    exact coshTheta_pos (hΦ e) (hr (tetraEdgeFst e)) (hr (tetraEdgeSnd e)) hce
  · intro e
    have h' : 1 < spEdgeCosh (Φ e) (r (tetraEdgeSnd e)) (r (tetraEdgeFst e)) := by
      rw [spEdgeCosh_comm, ← tetraEdgeCosh_apply]; exact hcosh e
    exact coshTheta_pos (hΦ e) (hr (tetraEdgeSnd e)) (hr (tetraEdgeFst e)) h'

/-- The `4 × 6` edge-length Jacobian matrix `(∂l / ∂r)_σ` has full rank `4`. -/
theorem tetraEdgeJacobian_rank {Φ : Fin 6 → ℝ} {r : Fin 4 → ℝ}
    (hΦ : ∀ e : Fin 6, 0 ≤ Real.cos (Φ e)) (hr : ∀ ν : Fin 4, 0 < r ν)
    (hcosh : ∀ e : Fin 6, 1 < tetraEdgeCosh Φ r e) :
    (tetraEdgeJacobian Φ r).rank = 4 := by
  rw [← Matrix.rank_transpose, Matrix.rank]
  have hinj : Function.Injective (Matrix.mulVecLin (tetraEdgeJacobian Φ r).transpose) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact tetraEdgeJacobian_transpose_injective hΦ hr hcosh hv
  rw [LinearMap.finrank_range_of_inj hinj]
  simp

end Papers.arxiv_2309_02457
