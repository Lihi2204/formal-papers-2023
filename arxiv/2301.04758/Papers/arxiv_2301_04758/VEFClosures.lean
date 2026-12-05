module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Olivier, Terry S. Haut, "High-Order
   Mixed Finite Element Variable Eddington Factor Methods", arXiv:2301.04758,
   https://arxiv.org/abs/2301.04758. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2301_04758.PiolaTransform

/-!
# Discrete $S_N$ Variable Eddington Factor Closures, DG Fluxes, and Miften–Larsen Conditions

This module formalizes the discrete $S_N$ Variable Eddington Factor (VEF) closures, discontinuous
Galerkin jump and average identities, Miften–Larsen boundary elimination, and thick-diffusion-limit
consistency of the Raviart–Thomas VEF numerical flux from Samuel Olivier and Terry S. Haut,
*High-Order Mixed Finite Element Variable Eddington Factor Methods* (`arXiv:2301.04758`).

## Main declarations

* **Discrete $S_N$ VEF closures**: `Papers.arxiv_2301_04758.discreteEddingtonTensor`,
  `Papers.arxiv_2301_04758.discreteBoundaryFactor`,
  `Papers.arxiv_2301_04758.isSymm_discreteEddingtonTensor`,
  `Papers.arxiv_2301_04758.posSemidef_discreteEddingtonTensor`,
  `Papers.arxiv_2301_04758.posDef_discreteEddingtonTensor`,
  `Papers.arxiv_2301_04758.abs_discreteEddingtonTensor_apply_le_one`,
  `Papers.arxiv_2301_04758.trace_discreteEddingtonTensor_nonneg`,
  `Papers.arxiv_2301_04758.trace_discreteEddingtonTensor_le_one`,
  `Papers.arxiv_2301_04758.discreteBoundaryFactor_nonneg`,
  `Papers.arxiv_2301_04758.discreteBoundaryFactor_le_sqrt_dotProduct`,
  `Papers.arxiv_2301_04758.discreteEddingtonTensor_quadForm_pos`,
  `Papers.arxiv_2301_04758.discreteEddingtonTensor_linearAnisotropic_eq_one_third_smul_one`,
  `Papers.arxiv_2301_04758.posDef_discreteEddingtonTensor_fourOrdinates`.
* **DG jump/average identities, Miften–Larsen boundary elimination & thick diffusion limit**:
  `Papers.arxiv_2301_04758.faceJump`, `Papers.arxiv_2301_04758.faceAvg`,
  `Papers.arxiv_2301_04758.faceJump_mul_eq`, `Papers.arxiv_2301_04758.faceJump_self`,
  `Papers.arxiv_2301_04758.faceAvg_self`,
  `Papers.arxiv_2301_04758.miftenLarsen_boundary_scalarFlux_iff`,
  `Papers.arxiv_2301_04758.miftenLarsen_boundary_bilinear_eq`,
  `Papers.arxiv_2301_04758.faceJump_dotProduct_faceAvg_one_third_smul_one`,
  `Papers.arxiv_2301_04758.faceJump_dotProduct_faceAvg_one_third_smul_one_eq_zero`,
  `Papers.arxiv_2301_04758.frobInner_discreteEddingtonTensor_linearAnisotropic`.

## Source correspondence

* `doc.tex` (`arXiv:2301.04758`):
  * Section 2 & Section 4 (, , lines 78, 83–89, 494–510):
    `discreteEddingtonTensor`, `discreteBoundaryFactor`, symmetry, positive (semi)definiteness,
    uniform bounds, normal-rotation acute angle, and thick diffusion collapse.
  * Section 3.1 & Section 5.1–5.3 (, , lines 129–136,
    598, 616–628, 646–680): `faceJump`, `faceAvg`, product jump rule, single-valued conservative
    flux identities, Miften–Larsen boundary elimination, and Raviart–Thomas thick-diffusion-limit
    collapse ($\mathbf{E} = \frac{1}{3}\mathbf{I}$).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2301_04758

/-! ### 1. Discrete $S_N$ VEF Closures -/

section DiscreteVEF

variable {ι : Type*} [Fintype ι]

/-- Discrete $S_N$ Eddington tensor $\mathbf{E} \in \mathbb{R}^{2 \times 2}$ with entries
$E_{ij} = (\sum_d w_d \Omega_{d,i} \Omega_{d,j} \psi_d) / (\sum_d w_d \psi_d)$. -/
noncomputable def discreteEddingtonTensor
    (w : ι → ℝ) (Ω : ι → Fin 2 → ℝ) (ψ : ι → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (∑ d, w d * Ω d i * Ω d j * ψ d) / (∑ d, w d * ψ d)

/-- Definitional unfolding of `discreteEddingtonTensor`. -/
theorem discreteEddingtonTensor_def (w : ι → ℝ) (Ω : ι → Fin 2 → ℝ) (ψ : ι → ℝ) :
    discreteEddingtonTensor w Ω ψ =
      Matrix.of fun i j ↦ (∑ d, w d * Ω d i * Ω d j * ψ d) / (∑ d, w d * ψ d) := rfl

@[simp] theorem discreteEddingtonTensor_apply (w : ι → ℝ) (Ω : ι → Fin 2 → ℝ) (ψ : ι → ℝ)
    (i j : Fin 2) :
    discreteEddingtonTensor w Ω ψ i j =
      (∑ d, w d * Ω d i * Ω d j * ψ d) / (∑ d, w d * ψ d) := rfl

/-- Discrete $S_N$ Miften–Larsen boundary Eddington factor
$E_b = (\sum_d w_d |\Omega_d \cdot n| \psi_d) / (\sum_d w_d \psi_d)$. -/
noncomputable def discreteBoundaryFactor
    (w : ι → ℝ) (Ω : ι → Fin 2 → ℝ) (n : Fin 2 → ℝ) (ψ : ι → ℝ) : ℝ :=
  (∑ d, w d * |Ω d ⬝ᵥ n| * ψ d) / (∑ d, w d * ψ d)

/-- Definitional unfolding of `discreteBoundaryFactor`. -/
theorem discreteBoundaryFactor_def (w : ι → ℝ) (Ω : ι → Fin 2 → ℝ) (n : Fin 2 → ℝ) (ψ : ι → ℝ) :
    discreteBoundaryFactor w Ω n ψ =
      (∑ d, w d * |Ω d ⬝ᵥ n| * ψ d) / (∑ d, w d * ψ d) := rfl

private lemma weighted_scalar_flux_pos [Nonempty ι] {w ψ : ι → ℝ}
    (hw : ∀ d, 0 < w d) (hψ : ∀ d, 0 < ψ d) : 0 < ∑ d, w d * ψ d :=
  Finset.sum_pos (fun d _ ↦ mul_pos (hw d) (hψ d)) Finset.univ_nonempty

private lemma dotProduct_discreteEddingtonTensor_mulVec
    (w : ι → ℝ) (Ω : ι → Fin 2 → ℝ) (ψ : ι → ℝ) (u : Fin 2 → ℝ) :
    u ⬝ᵥ (discreteEddingtonTensor w Ω ψ *ᵥ u) =
      (∑ d, w d * (Ω d ⬝ᵥ u) ^ 2 * ψ d) / (∑ d, w d * ψ d) := by
  have hsum :
      u 0 * ((∑ d, w d * Ω d 0 * Ω d 0 * ψ d) * u 0 + (∑ d, w d * Ω d 0 * Ω d 1 * ψ d) * u 1) +
        u 1 * ((∑ d, w d * Ω d 1 * Ω d 0 * ψ d) * u 0 + (∑ d, w d * Ω d 1 * Ω d 1 * ψ d) * u 1) =
      ∑ d, w d * (Ω d 0 * u 0 + Ω d 1 * u 1) ^ 2 * ψ d := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  simp only [Fin.sum_univ_two, dotProduct, Matrix.mulVec, discreteEddingtonTensor_apply]
  rw [← hsum]; ring

/-- The discrete Eddington tensor is symmetric. -/
theorem isSymm_discreteEddingtonTensor (w : ι → ℝ) (Ω : ι → Fin 2 → ℝ) (ψ : ι → ℝ) :
    (discreteEddingtonTensor w Ω ψ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, discreteEddingtonTensor_apply]
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- For positive quadrature weights and positive angular flux, the discrete Eddington tensor is
positive semidefinite. -/
theorem posSemidef_discreteEddingtonTensor [Nonempty ι]
    {w : ι → ℝ} {Ω : ι → Fin 2 → ℝ} {ψ : ι → ℝ} (hw : ∀ d, 0 < w d) (hψ : ∀ d, 0 < ψ d) :
    (discreteEddingtonTensor w Ω ψ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_discreteEddingtonTensor w Ω ψ)) fun u ↦ ?_
  simp only [star_trivial, dotProduct_discreteEddingtonTensor_mulVec]
  exact div_nonneg (Finset.sum_nonneg fun d _ ↦
    mul_nonneg (mul_nonneg (hw d).le (sq_nonneg _)) (hψ d).le) (weighted_scalar_flux_pos hw hψ).le

/-- If the discrete ordinate directions span $\mathbb{R}^2$, then for positive quadrature weights
and positive angular flux the discrete Eddington tensor is strictly positive definite. -/
theorem posDef_discreteEddingtonTensor [Nonempty ι]
    {w : ι → ℝ} {Ω : ι → Fin 2 → ℝ} {ψ : ι → ℝ} (hw : ∀ d, 0 < w d) (hψ : ∀ d, 0 < ψ d)
    (hspan : ∀ u : Fin 2 → ℝ, u ≠ 0 → ∃ d, Ω d ⬝ᵥ u ≠ 0) :
    (discreteEddingtonTensor w Ω ψ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_discreteEddingtonTensor w Ω ψ)) fun u hu ↦ ?_
  simp only [star_trivial, dotProduct_discreteEddingtonTensor_mulVec]
  obtain ⟨d₀, hd₀⟩ := hspan u hu
  exact div_pos (Finset.sum_pos' (fun d _ ↦
    mul_nonneg (mul_nonneg (hw d).le (sq_nonneg _)) (hψ d).le)
    ⟨d₀, Finset.mem_univ d₀, mul_pos (mul_pos (hw d₀) (sq_pos_of_ne_zero hd₀)) (hψ d₀)⟩)
    (weighted_scalar_flux_pos hw hψ)

/-- Every entry of the discrete Eddington tensor has absolute value at most $1$ when the projected
directions satisfy $\Omega_{d,0}^2 + \Omega_{d,1}^2 \le 1$ and weights and fluxes are positive. -/
theorem abs_discreteEddingtonTensor_apply_le_one [Nonempty ι]
    {w : ι → ℝ} {Ω : ι → Fin 2 → ℝ} {ψ : ι → ℝ} (hw : ∀ d, 0 < w d)
    (hΩ : ∀ d, (Ω d 0) ^ 2 + (Ω d 1) ^ 2 ≤ 1) (hψ : ∀ d, 0 < ψ d) (i j : Fin 2) :
    |discreteEddingtonTensor w Ω ψ i j| ≤ 1 := by
  have hden := weighted_scalar_flux_pos hw hψ
  rw [discreteEddingtonTensor_apply, abs_div, abs_of_pos hden, div_le_one hden]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  have habs : ∀ k : Fin 2, |Ω d k| ≤ 1 := fun k ↦ by
    rw [← sq_le_one_iff_abs_le_one]
    fin_cases k <;> [change (Ω d 0) ^ 2 ≤ 1; change (Ω d 1) ^ 2 ≤ 1] <;>
      linarith [hΩ d, sq_nonneg (Ω d 0), sq_nonneg (Ω d 1)]
  have hwψ : 0 ≤ w d * ψ d := mul_nonneg (hw d).le (hψ d).le
  rw [show w d * Ω d i * Ω d j * ψ d = (w d * ψ d) * (Ω d i * Ω d j) by ring,
    abs_mul, abs_of_nonneg hwψ, abs_mul]
  exact mul_le_of_le_one_right hwψ
    ((mul_le_mul_of_nonneg_right (habs i) (abs_nonneg _)).trans (by simpa using habs j))

/-- The trace of the discrete Eddington tensor is nonnegative for positive weights and flux. -/
theorem trace_discreteEddingtonTensor_nonneg [Nonempty ι]
    {w : ι → ℝ} {Ω : ι → Fin 2 → ℝ} {ψ : ι → ℝ} (hw : ∀ d, 0 < w d) (hψ : ∀ d, 0 < ψ d) :
    0 ≤ (discreteEddingtonTensor w Ω ψ).trace :=
  (posSemidef_discreteEddingtonTensor hw hψ).trace_nonneg

/-- The trace of the planar discrete Eddington tensor is at most $1$ when the projected directions
satisfy $\Omega_{d,0}^2 + \Omega_{d,1}^2 \le 1$. -/
theorem trace_discreteEddingtonTensor_le_one [Nonempty ι]
    {w : ι → ℝ} {Ω : ι → Fin 2 → ℝ} {ψ : ι → ℝ} (hw : ∀ d, 0 < w d)
    (hΩ : ∀ d, (Ω d 0) ^ 2 + (Ω d 1) ^ 2 ≤ 1) (hψ : ∀ d, 0 < ψ d) :
    (discreteEddingtonTensor w Ω ψ).trace ≤ 1 := by
  have hden := weighted_scalar_flux_pos hw hψ
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, discreteEddingtonTensor_apply]
  rw [← add_div, ← Finset.sum_add_distrib, div_le_one hden]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  rw [show w d * Ω d 0 * Ω d 0 * ψ d + w d * Ω d 1 * Ω d 1 * ψ d =
    w d * ψ d * ((Ω d 0) ^ 2 + (Ω d 1) ^ 2) by ring]
  exact mul_le_of_le_one_right (mul_nonneg (hw d).le (hψ d).le) (hΩ d)

/-- The discrete boundary Eddington factor $E_b$ is nonnegative for positive weights and flux. -/
theorem discreteBoundaryFactor_nonneg [Nonempty ι]
    {w : ι → ℝ} {Ω : ι → Fin 2 → ℝ} {ψ : ι → ℝ}
    (hw : ∀ d, 0 < w d) (hψ : ∀ d, 0 < ψ d) (n : Fin 2 → ℝ) :
    0 ≤ discreteBoundaryFactor w Ω n ψ :=
  div_nonneg (Finset.sum_nonneg fun d _ ↦
    mul_nonneg (mul_nonneg (hw d).le (abs_nonneg _)) (hψ d).le) (weighted_scalar_flux_pos hw hψ).le

/-- The discrete boundary Eddington factor satisfies $E_b \le \sqrt{n \cdot n}$ when the projected
directions lie in the unit disk ($\Omega_{d,0}^2 + \Omega_{d,1}^2 \le 1$). -/
theorem discreteBoundaryFactor_le_sqrt_dotProduct [Nonempty ι]
    {w : ι → ℝ} {Ω : ι → Fin 2 → ℝ} {ψ : ι → ℝ} (hw : ∀ d, 0 < w d)
    (hΩ : ∀ d, (Ω d 0) ^ 2 + (Ω d 1) ^ 2 ≤ 1) (hψ : ∀ d, 0 < ψ d) (n : Fin 2 → ℝ) :
    discreteBoundaryFactor w Ω n ψ ≤ Real.sqrt (n ⬝ᵥ n) := by
  have hden := weighted_scalar_flux_pos hw hψ
  rw [discreteBoundaryFactor_def, div_le_iff₀ hden, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hcs : |Ω d ⬝ᵥ n| ≤ Real.sqrt (n ⬝ᵥ n) := by
    rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
    simp only [Fin.sum_univ_two, dotProduct]
    calc (Ω d 0 * n 0 + Ω d 1 * n 1) ^ 2
        ≤ (Ω d 0 * n 0 + Ω d 1 * n 1) ^ 2 + (Ω d 0 * n 1 - Ω d 1 * n 0) ^ 2 :=
          le_add_of_nonneg_right (sq_nonneg _)
      _ = ((Ω d 0) ^ 2 + (Ω d 1) ^ 2) * (n 0 * n 0 + n 1 * n 1) := by ring
      _ ≤ 1 * (n 0 * n 0 + n 1 * n 1) := mul_le_mul_of_nonneg_right (hΩ d)
          (add_nonneg (mul_self_nonneg (n 0)) (mul_self_nonneg (n 1)))
      _ = n 0 * n 0 + n 1 * n 1 := one_mul _
  rw [show w d * |Ω d ⬝ᵥ n| * ψ d = |Ω d ⬝ᵥ n| * (w d * ψ d) by ring]
  exact mul_le_mul_of_nonneg_right hcs (mul_nonneg (hw d).le (hψ d).le)

/-- Normal-rotation acute angle property: for positive quadrature weights, positive angular flux,
and spanning discrete ordinate directions, any nonzero normal vector $\mathbf{n}$ satisfies
$\mathbf{n} \cdot (\mathbf{E}\mathbf{n}) > 0$. -/
theorem discreteEddingtonTensor_quadForm_pos [Nonempty ι]
    {w : ι → ℝ} {Ω : ι → Fin 2 → ℝ} {ψ : ι → ℝ} (hw : ∀ d, 0 < w d) (hψ : ∀ d, 0 < ψ d)
    (hspan : ∀ u : Fin 2 → ℝ, u ≠ 0 → ∃ d, Ω d ⬝ᵥ u ≠ 0) {n : Fin 2 → ℝ} (hn : n ≠ 0) :
    0 < n ⬝ᵥ (discreteEddingtonTensor w Ω ψ *ᵥ n) := by
  simpa using (posDef_discreteEddingtonTensor hw hψ hspan).dotProduct_mulVec_pos hn

/-- Thick diffusion limit collapse: for a symmetric quadrature rule whose first and third moments
vanish and whose second moment is $\frac{1}{3}(\sum_d w_d)\mathbf{I}$, any positive linearly
anisotropic flux $\psi_d = c_0 + \mathbf{c}_1 \cdot \mathbf{\Omega}_d > 0$ gives
$\mathbf{E} = \frac{1}{3}\mathbf{I}$. -/
theorem discreteEddingtonTensor_linearAnisotropic_eq_one_third_smul_one [Nonempty ι]
    {w : ι → ℝ} {Ω : ι → Fin 2 → ℝ} {c₀ : ℝ} {c₁ : Fin 2 → ℝ} (hw : ∀ d, 0 < w d)
    (hmom1 : ∀ i : Fin 2, ∑ d, w d * Ω d i = 0)
    (hmom2 : ∀ i j : Fin 2,
      ∑ d, w d * Ω d i * Ω d j = if i = j then (1 / 3 : ℝ) * ∑ d, w d else 0)
    (hmom3 : ∀ i j k : Fin 2, ∑ d, w d * Ω d i * Ω d j * Ω d k = 0)
    (hpos : ∀ d, 0 < c₀ + c₁ ⬝ᵥ Ω d) :
    discreteEddingtonTensor w Ω (fun d ↦ c₀ + c₁ ⬝ᵥ Ω d) = (1 / 3 : ℝ) • 1 := by
  have hw_sum : 0 < ∑ d, w d := Finset.sum_pos (fun d _ ↦ hw d) Finset.univ_nonempty
  have hden : ∑ d, w d * (c₀ + c₁ ⬝ᵥ Ω d) = c₀ * ∑ d, w d := by
    have hexp : ∀ d, w d * (c₀ + c₁ ⬝ᵥ Ω d) =
        c₀ * w d + c₁ 0 * (w d * Ω d 0) + c₁ 1 * (w d * Ω d 1) := fun d ↦ by
      simp only [Fin.sum_univ_two, dotProduct]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hmom1, mul_zero, add_zero]
  have hc0_ne : c₀ ≠ 0 :=
    (pos_of_mul_pos_left (hden ▸ weighted_scalar_flux_pos hw hpos) hw_sum.le).ne'
  ext i j; rw [discreteEddingtonTensor_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hnum : ∑ d, w d * Ω d i * Ω d j * (c₀ + c₁ ⬝ᵥ Ω d) = c₀ * ∑ d, w d * Ω d i * Ω d j := by
    have hexp : ∀ d, w d * Ω d i * Ω d j * (c₀ + c₁ ⬝ᵥ Ω d) =
        c₀ * (w d * Ω d i * Ω d j) + c₁ 0 * (w d * Ω d i * Ω d j * Ω d 0) +
          c₁ 1 * (w d * Ω d i * Ω d j * Ω d 1) := fun d ↦ by
      simp only [Fin.sum_univ_two, dotProduct]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hmom3, mul_zero, add_zero]
  rw [hnum, hden, hmom2]; have hw_ne : ∑ d, w d ≠ 0 := hw_sum.ne'
  split_ifs; · field_simp [hc0_ne, hw_ne]
  · simp

/-- Joint intended-domain non-vacuity witness: the four-ordinate symmetric $S_2$ rule
$\mathbf{\Omega}_d = (\pm \frac{1}{\sqrt{3}}, \pm \frac{1}{\sqrt{3}})$ with weights $w_d = \pi$
satisfies the unit-disk bound, yields a positive definite Eddington tensor, and collapses to
$\frac{1}{3}\mathbf{I}$ on any positive linearly anisotropic flux. -/
theorem posDef_discreteEddingtonTensor_fourOrdinates {c₀ : ℝ} {c₁ : Fin 2 → ℝ}
    (hpos : ∀ d : Fin 4, 0 < c₀ + c₁ ⬝ᵥ (fun (d : Fin 4) (i : Fin 2) ↦
      (if d.val / 2 = 0 then (1 : ℝ) else -1) *
        (if i.val = 0 then 1 else if d.val % 2 = 0 then 1 else -1) / Real.sqrt 3) d) :
    let w : Fin 4 → ℝ := fun _ ↦ Real.pi
    let Ω : Fin 4 → Fin 2 → ℝ := fun d i ↦
      (if d.val / 2 = 0 then (1 : ℝ) else -1) *
        (if i.val = 0 then 1 else if d.val % 2 = 0 then 1 else -1) / Real.sqrt 3
    (∀ d, (Ω d 0) ^ 2 + (Ω d 1) ^ 2 ≤ 1) ∧
      (discreteEddingtonTensor w Ω (fun d ↦ c₀ + c₁ ⬝ᵥ Ω d)).PosDef ∧
      discreteEddingtonTensor w Ω (fun d ↦ c₀ + c₁ ⬝ᵥ Ω d) = (1 / 3 : ℝ) • 1 := by
  intro w Ω
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hm3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hunit : ∀ d, (Ω d 0) ^ 2 + (Ω d 1) ^ 2 ≤ 1 := fun d ↦ by
    fin_cases d <;> dsimp only [Ω] <;> norm_num [div_pow, hs3]
  have hw : ∀ d : Fin 4, 0 < w d := fun _ ↦ Real.pi_pos
  have hspan : ∀ u : Fin 2 → ℝ, u ≠ 0 → ∃ d, Ω d ⬝ᵥ u ≠ 0 := fun u hu ↦ by
    by_contra! hall; have h0 := hall 0; have h1 := hall 1
    simp only [Fin.sum_univ_two, dotProduct, Ω, Fin.val_zero, Fin.val_one] at h0 h1
    norm_num at h0 h1; have hinv : (Real.sqrt 3 : ℝ) ≠ 0 := by positivity
    have h0' : u 0 + u 1 = 0 := by field_simp [hinv] at h0; linarith
    have h1' : u 0 - u 1 = 0 := by field_simp [hinv] at h1; linarith
    apply hu; ext i; fin_cases i <;> [change u 0 = 0; change u 1 = 0] <;> linarith
  refine ⟨hunit, posDef_discreteEddingtonTensor hw hpos hspan,
    discreteEddingtonTensor_linearAnisotropic_eq_one_third_smul_one hw
      (fun i ↦ ?_) (fun i j ↦ ?_) (fun i j k ↦ ?_) hpos⟩
  · fin_cases i <;> simp only [Fin.sum_univ_four, w, Ω] <;> norm_num <;> ring
  · fin_cases i <;> fin_cases j <;> simp only [Fin.sum_univ_four, w, Ω, ↓reduceIte] <;>
      norm_num <;> field_simp <;> linarith
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.sum_univ_four, w, Ω] <;> norm_num <;> ring

end DiscreteVEF

/-! ### 2. DG Jump/Average Identities, Miften–Larsen Elimination & Thick Diffusion Limit -/

section JumpAvgAndRTFlux

/-- Interior mesh face jump $\llbracket u \rrbracket = u_1 - u_2$. -/
def faceJump {E : Type*} [Sub E] (u₁ u₂ : E) : E := u₁ - u₂

/-- Definitional unfolding of `faceJump`. -/
theorem faceJump_def {E : Type*} [Sub E] (u₁ u₂ : E) : faceJump u₁ u₂ = u₁ - u₂ := rfl

/-- Interior mesh face average $\{\!\{ u \}\!\} = \frac{1}{2}(u_1 + u_2)$. -/
noncomputable def faceAvg {E : Type*} [Add E] [SMul ℝ E] (u₁ u₂ : E) : E :=
  (1 / 2 : ℝ) • (u₁ + u₂)

/-- Definitional unfolding of `faceAvg`. -/
theorem faceAvg_def {E : Type*} [Add E] [SMul ℝ E] (u₁ u₂ : E) :
    faceAvg u₁ u₂ = (1 / 2 : ℝ) • (u₁ + u₂) := rfl

/-- Product jump identity:
$\llbracket u v \rrbracket = \llbracket u \rrbracket \{\!\{ v \}\!\} +
\{\!\{ u \}\!\} \llbracket v \rrbracket$. -/
theorem faceJump_mul_eq (u₁ u₂ v₁ v₂ : ℝ) :
    faceJump (u₁ * v₁) (u₂ * v₂) =
      faceJump u₁ u₂ * faceAvg v₁ v₂ + faceAvg u₁ u₂ * faceJump v₁ v₂ := by
  simp only [faceJump_def, faceAvg_def, smul_eq_mul]; ring

/-- Single-valued conservative quantities have zero interior face jump. -/
@[simp] theorem faceJump_self {E : Type*} [AddGroup E] (u : E) : faceJump u u = 0 := sub_self u

/-- Single-valued conservative quantities equal their interior face average. -/
@[simp] theorem faceAvg_self {E : Type*} [AddCommMonoid E] [Module ℝ E] (u : E) :
    faceAvg u u = u := by rw [faceAvg_def, ← two_smul ℝ u, smul_smul]; norm_num

/-- Miften–Larsen boundary condition elimination: when $E_b \neq 0$,
$\vec{J} \cdot \mathbf{n} = E_b \bar{\varphi} + 2 J_{\mathrm{in}}$ holds if and only if
$\bar{\varphi} = E_b^{-1}(\vec{J} \cdot \mathbf{n} - 2 J_{\mathrm{in}})$. -/
theorem miftenLarsen_boundary_scalarFlux_iff {Eb : ℝ} (hEb : Eb ≠ 0)
    (J n : Fin 2 → ℝ) (phiBar Jin : ℝ) :
    J ⬝ᵥ n = Eb * phiBar + 2 * Jin ↔ phiBar = (1 / Eb) * (J ⬝ᵥ n - 2 * Jin) := by
  constructor <;> intro h
  · field_simp [hEb]; linarith
  · have hmul : Eb * phiBar = J ⬝ᵥ n - 2 * Jin := by rw [h]; field_simp [hEb]
    linarith

/-- Substitution of the Miften–Larsen boundary scalar flux into the weak-form boundary term
$\vec{v} \cdot (\mathbf{E}\mathbf{n}) \bar{\varphi}$. -/
theorem miftenLarsen_boundary_bilinear_eq {Eb : ℝ} (hEb : Eb ≠ 0)
    (E : Matrix (Fin 2) (Fin 2) ℝ) (v J n : Fin 2 → ℝ) {phiBar Jin : ℝ}
    (hbc : J ⬝ᵥ n = Eb * phiBar + 2 * Jin) :
    (v ⬝ᵥ (E *ᵥ n)) * phiBar =
      (1 / Eb) * (v ⬝ᵥ (E *ᵥ n)) * (J ⬝ᵥ n) - 2 * ((1 / Eb) * (v ⬝ᵥ (E *ᵥ n)) * Jin) := by
  rw [(miftenLarsen_boundary_scalarFlux_iff hEb J n phiBar Jin).mp hbc]; ring

/-- Thick diffusion limit scaling of the Raviart–Thomas VEF interface jump:
$\llbracket \mathbf{v} \cdot \{\!\{ \frac{1}{3}\mathbf{I}\mathbf{n} \}\!\} \rrbracket =
\frac{1}{3}\llbracket \mathbf{v} \cdot \mathbf{n} \rrbracket$. -/
theorem faceJump_dotProduct_faceAvg_one_third_smul_one (v₁ v₂ n : Fin 2 → ℝ) :
    faceJump
        (v₁ ⬝ᵥ faceAvg (((1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ n)
          (((1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ n))
        (v₂ ⬝ᵥ faceAvg (((1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ n)
          (((1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ n)) =
      (1 / 3 : ℝ) * faceJump (v₁ ⬝ᵥ n) (v₂ ⬝ᵥ n) := by
  rw [faceAvg_self, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [faceJump_def, dotProduct_smul, smul_eq_mul]; ring

/-- In the thick diffusion limit $\mathbf{E}_1 = \mathbf{E}_2 = \frac{1}{3}\mathbf{I}$, the
Raviart–Thomas VEF interior face jump vanishes whenever $\llbracket \mathbf{v} \cdot \mathbf{n}
\rrbracket = 0$. -/
theorem faceJump_dotProduct_faceAvg_one_third_smul_one_eq_zero
    {v₁ v₂ n : Fin 2 → ℝ} (hvn : faceJump (v₁ ⬝ᵥ n) (v₂ ⬝ᵥ n) = 0) :
    faceJump
        (v₁ ⬝ᵥ faceAvg (((1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ n)
          (((1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ n))
        (v₂ ⬝ᵥ faceAvg (((1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ n)
          (((1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ n)) = 0 := by
  rw [faceJump_dotProduct_faceAvg_one_third_smul_one, hvn, mul_zero]

/-- Thick diffusion limit collapse of the broken-gradient Frobenius contraction: under a symmetric
moment-exact quadrature rule and positive linearly anisotropic angular flux,
$\mathbf{G} : \mathbf{E} = \frac{1}{3}\mathrm{tr}(\mathbf{G})$. -/
theorem frobInner_discreteEddingtonTensor_linearAnisotropic {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} {Ω : ι → Fin 2 → ℝ} {c₀ : ℝ} {c₁ : Fin 2 → ℝ} (hw : ∀ d, 0 < w d)
    (hmom1 : ∀ i : Fin 2, ∑ d, w d * Ω d i = 0)
    (hmom2 : ∀ i j : Fin 2,
      ∑ d, w d * Ω d i * Ω d j = if i = j then (1 / 3 : ℝ) * ∑ d, w d else 0)
    (hmom3 : ∀ i j k : Fin 2, ∑ d, w d * Ω d i * Ω d j * Ω d k = 0)
    (hpos : ∀ d, 0 < c₀ + c₁ ⬝ᵥ Ω d) (G : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner G (discreteEddingtonTensor w Ω (fun d ↦ c₀ + c₁ ⬝ᵥ Ω d)) =
      (1 / 3 : ℝ) * G.trace := by
  rw [discreteEddingtonTensor_linearAnisotropic_eq_one_third_smul_one hw hmom1 hmom2 hmom3 hpos,
    frobInner_def]
  simp only [Fin.sum_univ_two, Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]; norm_num; ring

end JumpAvgAndRTFlux

end Papers.arxiv_2301_04758
