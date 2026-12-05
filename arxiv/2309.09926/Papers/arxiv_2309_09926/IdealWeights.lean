module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavanya V Salian, Samala Rathan,
   "Exponential approximation space reconstruction WENO scheme for dispersive PDEs",
   arXiv:2309.09926, https://arxiv.org/abs/2309.09926, DOI: https://doi.org/10.1002/mma.9720.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09926.FluxAsymptotics
public import Papers.arxiv_2309_09926.SmoothnessWeights

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exponential Ideal Weights, Exact Stencil Decomposition, and Asymptotic Positivity

Formalization of the exponential WENO-E ideal weights $d_m(\lambda, \Delta x)$, padded substencil
embedding `fluxCoeffs5Padded`, weighted numerical flux `gHatWeighted`, exact algebraic
decomposition $\hat{G}_{i+1/2} = \sum_{m=0}^2 d_m \hat{G}^{(m)}_{i+1/2}$ with partition of
unity $\sum_{m=0}^2 d_m = 1$, Remark 4.1 polynomial identity, sixth-order Taylor asymptotics
`idealWeightsApprox`, convergence to `wenoZIdealWeights`, and eventual simplex positivity
(`arXiv:2309.09926`, verified under standard Lean axioms).

## Main declarations

- Ideal weights & weighted flux: `Papers.arxiv_2309_09926.idealWeights`,
  `Papers.arxiv_2309_09926.idealWeights_scale`,
  `Papers.arxiv_2309_09926.fluxCoeffs5Padded`,
  `Papers.arxiv_2309_09926.sum_fluxCoeffs5Padded_mul`,
  `Papers.arxiv_2309_09926.gHatWeighted`,
  `Papers.arxiv_2309_09926.gHatWeighted_eq_wenoZBlend`.
- Exact stencil decomposition & Remark 4.1: `Papers.arxiv_2309_09926.sum_idealWeights_eq_one`,
  `Papers.arxiv_2309_09926.fluxCoeffs7_eq_sum_idealWeights_mul_fluxCoeffs5Padded`,
  `Papers.arxiv_2309_09926.gHat7_eq_sum_idealWeights_mul_gHat5`,
  `Papers.arxiv_2309_09926.gHatWeighted_eq_gHat7_add_sum_sub`,
  `Papers.arxiv_2309_09926.gHat7Poly_eq_sum_wenoZIdealWeights_mul_gHat5Poly`.
- Taylor expansion & eventual positivity: `Papers.arxiv_2309_09926.idealWeightsApprox`,
  `Papers.arxiv_2309_09926.idealWeights_taylor6`,
  `Papers.arxiv_2309_09926.idealWeights_taylor6_step`,
  `Papers.arxiv_2309_09926.idealWeights_tendsto_wenoZIdealWeights`,
  `Papers.arxiv_2309_09926.idealWeights_tendsto_wenoZIdealWeights_step`,
  `Papers.arxiv_2309_09926.idealWeights_tendsto_wenoZIdealWeights_lam`,
  `Papers.arxiv_2309_09926.eventually_idealWeights_pos_and_sum_eq_one_unit`,
  `Papers.arxiv_2309_09926.eventually_idealWeights_pos_and_sum_eq_one`,
  `Papers.arxiv_2309_09926.eventually_idealWeights_simplex`.

## Source correspondence

`Dispersive_LR.tex` (Section 2, lines 471–488; Remark 4.1, lines
640–664): weighted flux `\label{Gnw}` (line 475), exact decomposition `\label{Ghalf}` (line
479), ideal weight formulas (line 483), algebraic splitting `\label{eqn:Apm}` (line 487), and
polynomial limit identity (lines 644–664).

## Formalization Notes

None (line 487 prints a doubled `++` typo in prose; the mathematical formulas are exact).
-/

public section

namespace Papers.arxiv_2309_09926

open Filter Matrix Set
open scoped Asymptotics Matrix Topology

/-! ### 1. Exponential Ideal Weights and Weighted Numerical Flux -/

section IdealWeightsDefs

/-- Exponential ideal weights $d_0, d_1, d_2$ solving the triangular matching system between the
7-point flux coefficients `fluxCoeffs7` and 5-point substencil coefficients `fluxCoeffs5`. -/
noncomputable def idealWeights (lam Δx : ℝ) : Fin 3 → ℝ :=
  let d0 := fluxCoeffs7 lam Δx 0 / fluxCoeffs5 0 lam Δx 0
  let d1 := (fluxCoeffs7 lam Δx 1 - d0 * fluxCoeffs5 0 lam Δx 1) / fluxCoeffs5 1 lam Δx 0
  let d2 :=
    (fluxCoeffs7 lam Δx 2 - d0 * fluxCoeffs5 0 lam Δx 2 - d1 * fluxCoeffs5 1 lam Δx 1) /
      fluxCoeffs5 2 lam Δx 0
  ![d0, d1, d2]

theorem idealWeights_def (lam Δx : ℝ) :
    idealWeights lam Δx =
      let d0 := fluxCoeffs7 lam Δx 0 / fluxCoeffs5 0 lam Δx 0
      let d1 := (fluxCoeffs7 lam Δx 1 - d0 * fluxCoeffs5 0 lam Δx 1) / fluxCoeffs5 1 lam Δx 0
      let d2 :=
        (fluxCoeffs7 lam Δx 2 - d0 * fluxCoeffs5 0 lam Δx 2 - d1 * fluxCoeffs5 1 lam Δx 1) /
          fluxCoeffs5 2 lam Δx 0
      ![d0, d1, d2] := by rfl

@[simp, grind =] theorem idealWeights_zero (lam Δx : ℝ) :
    idealWeights lam Δx 0 = fluxCoeffs7 lam Δx 0 / fluxCoeffs5 0 lam Δx 0 := by rfl

@[simp, grind =] theorem idealWeights_one (lam Δx : ℝ) :
    idealWeights lam Δx 1 =
      (fluxCoeffs7 lam Δx 1 -
          (fluxCoeffs7 lam Δx 0 / fluxCoeffs5 0 lam Δx 0) * fluxCoeffs5 0 lam Δx 1) /
        fluxCoeffs5 1 lam Δx 0 := by rfl

@[simp, grind =] theorem idealWeights_two (lam Δx : ℝ) :
    idealWeights lam Δx 2 =
      (fluxCoeffs7 lam Δx 2 -
          (fluxCoeffs7 lam Δx 0 / fluxCoeffs5 0 lam Δx 0) * fluxCoeffs5 0 lam Δx 2 -
          ((fluxCoeffs7 lam Δx 1 -
              (fluxCoeffs7 lam Δx 0 / fluxCoeffs5 0 lam Δx 0) * fluxCoeffs5 0 lam Δx 1) /
            fluxCoeffs5 1 lam Δx 0) * fluxCoeffs5 1 lam Δx 1) /
        fluxCoeffs5 2 lam Δx 0 := by rfl

/-- Exact scale invariance of `idealWeights`: `idealWeights lam Δx = idealWeights (lam * Δx) 1`.
-/
theorem idealWeights_scale {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (hspan : |lam * Δx| ≤ Real.pi / 6) :
    idealWeights lam Δx = idealWeights (lam * Δx) 1 := by
  rw [idealWeights_def, idealWeights_def, fluxCoeffs7_scale hlam hΔx hspan,
    fluxCoeffs5_scale 0 hlam hΔx, fluxCoeffs5_scale 1 hlam hΔx, fluxCoeffs5_scale 2 hlam hΔx]

/-- Padded 7-point embedding of the 5-point substencil coefficients `fluxCoeffs5 m` into `Fin 7`
by placing substencil `m` at indices `m, ..., m + 4`. -/
noncomputable def fluxCoeffs5Padded (m : Fin 3) (lam Δx : ℝ) (k : Fin 7) : ℝ :=
  if hk : m.1 ≤ k.1 ∧ k.1 < m.1 + 5 then fluxCoeffs5 m lam Δx ⟨k.1 - m.1, by omega⟩ else 0

theorem fluxCoeffs5Padded_def (m : Fin 3) (lam Δx : ℝ) :
    fluxCoeffs5Padded m lam Δx = fun k : Fin 7 ↦
      if hk : m.1 ≤ k.1 ∧ k.1 < m.1 + 5 then
        fluxCoeffs5 m lam Δx ⟨k.1 - m.1, by omega⟩
      else 0 := by rfl

@[simp, grind =] theorem fluxCoeffs5Padded_apply (m : Fin 3) (lam Δx : ℝ) (k : Fin 7) :
    fluxCoeffs5Padded m lam Δx k =
      if hk : m.1 ≤ k.1 ∧ k.1 < m.1 + 5 then
        fluxCoeffs5 m lam Δx ⟨k.1 - m.1, by omega⟩
      else 0 := by rfl

/-- Summing `fluxCoeffs5Padded m` against evaluations on the 7-point stencil reproduces `gHat5 m`.
-/
theorem sum_fluxCoeffs5Padded_mul (m : Fin 3) (lam Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) :
    ∑ k : Fin 7, fluxCoeffs5Padded m lam Δx k * g (x₀ + ((k : ℝ) - 2) * Δx) =
      gHat5 m lam Δx g x₀ := by
  fin_cases m <;>
    · simp only [fluxCoeffs5Padded_apply, gHat5_apply, Fin.sum_univ_seven, Fin.sum_univ_five]
      norm_num

/-- Weighted numerical flux combination $\sum_{m=0}^2 w_m \hat{G}^{(m)}_{i+1/2}$.
-/
noncomputable def gHatWeighted (w : Fin 3 → ℝ) (lam Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  ∑ m : Fin 3, w m * gHat5 m lam Δx g x₀

theorem gHatWeighted_def (w : Fin 3 → ℝ) (lam Δx : ℝ) (g : ℝ → ℝ) :
    gHatWeighted w lam Δx g = fun x₀ ↦ ∑ m : Fin 3, w m * gHat5 m lam Δx g x₀ := by rfl

@[simp, grind =] theorem gHatWeighted_apply (w : Fin 3 → ℝ) (lam Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) :
    gHatWeighted w lam Δx g x₀ = ∑ m : Fin 3, w m * gHat5 m lam Δx g x₀ := by rfl

/-- Bridge expressing `gHatWeighted` via the reusable `NumericalAnalysis.FiniteVolume.wenoZBlend`.
-/
theorem gHatWeighted_eq_wenoZBlend (w : Fin 3 → ℝ) (lam Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) :
    gHatWeighted w lam Δx g x₀ =
      NumericalAnalysis.FiniteVolume.wenoZBlend w (fun m ↦ gHat5 m lam Δx g x₀) := by
  rw [gHatWeighted_apply, NumericalAnalysis.FiniteVolume.wenoZBlend_def]
  rfl

end IdealWeightsDefs

/-! ### 2. Exact Stencil Decomposition, Partition of Unity, and Remark 4.1 -/

section ExactDecomposition

private lemma idealWeights_sum_and_coeffs_eq {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (hspan : |lam * Δx| ≤ Real.pi / 6) (hc0 : fluxCoeffs5 0 lam Δx 0 ≠ 0)
    (hc1 : fluxCoeffs5 1 lam Δx 0 ≠ 0) (hc2 : fluxCoeffs5 2 lam Δx 0 ≠ 0) :
    ∑ m : Fin 3, idealWeights lam Δx m = 1 ∧
      ∀ k : Fin 7, fluxCoeffs7 lam Δx k =
        ∑ m : Fin 3, idealWeights lam Δx m * fluxCoeffs5Padded m lam Δx k := by
  let d := idealWeights lam Δx
  let r : Fin 7 → ℝ := fun k ↦
    fluxCoeffs7 lam Δx k - ∑ m : Fin 3, d m * fluxCoeffs5Padded m lam Δx k
  let S : ℝ := ∑ m : Fin 3, d m
  have hr0 : r 0 = 0 := by
    dsimp [r, d]; rw [Fin.sum_univ_three]
    simp only [fluxCoeffs5Padded_apply, idealWeights_zero]
    norm_num; field_simp [hc0]; ring
  have hr1 : r 1 = 0 := by
    dsimp [r, d]; rw [Fin.sum_univ_three]
    simp only [fluxCoeffs5Padded_apply, idealWeights_zero, idealWeights_one]
    norm_num; field_simp [hc0, hc1]; ring
  have hr2 : r 2 = 0 := by
    dsimp [r, d]; rw [Fin.sum_univ_three]
    simp only [fluxCoeffs5Padded_apply, idealWeights_zero, idealWeights_one, idealWeights_two]
    norm_num; field_simp [hc0, hc1, hc2]; ring
  have h7 : ∀ l : Fin 5,
      ∑ k : Fin 7, fluxCoeffs7 lam Δx k * tripleAvg Δx (expBasis5 lam l) (nodes7 Δx k) =
        fluxEval5 lam Δx l := fun l ↦ by
    have he := exact_fluxCoeffs7_gamma7 hlam hΔx hspan
      (gamma5_le_gamma7 lam (expBasis5_mem_gamma5 lam l)) 0
    simpa [nodes7_apply, fluxEval5_apply] using he
  have h5 : ∀ (m : Fin 3) (l : Fin 5),
      ∑ k : Fin 7, fluxCoeffs5Padded m lam Δx k *
          tripleAvg Δx (expBasis5 lam l) (nodes7 Δx k) =
        fluxEval5 lam Δx l := fun m l ↦ by
    have hsum := sum_fluxCoeffs5Padded_mul m lam Δx (tripleAvg Δx (expBasis5 lam l)) 0
    have he := exact_fluxCoeffs5_gamma5 m hlam hΔx (expBasis5_mem_gamma5 lam l) 0
    simp only [zero_add, gHat5_apply] at hsum he
    simpa [nodes7_apply, fluxEval5_apply] using hsum.trans he
  have hsum_r : ∀ l : Fin 5,
      ∑ k : Fin 7, r k * tripleAvg Δx (expBasis5 lam l) (nodes7 Δx k) =
        (1 - S) * fluxEval5 lam Δx l := fun l ↦ by
    simp only [r, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [h7 l, Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, h5 _ l, ← Finset.sum_mul]
    dsimp [S]; ring
  let r_sub : Fin 5 → ℝ := fun j ↦ r ⟨j.1 + 2, by omega⟩
  have hsys : (fluxMatrix5 2 lam Δx)ᵀ *ᵥ r_sub = (1 - S) • fluxEval5 lam Δx := by
    ext l
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← hsum_r l, Fin.sum_univ_seven,
      Fin.sum_univ_five]
    simp only [Matrix.transpose_apply, fluxMatrix5_apply, nodes5_apply, nodes7_apply, hr0, hr1,
      zero_mul, zero_add, r_sub]
    norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]; ring_nf
  have hdet : IsUnit (fluxMatrix5 2 lam Δx)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (det_fluxMatrix5_ne_zero 2 hlam hΔx)
  have hr_sub_eq : r_sub = (1 - S) • fluxCoeffs5 2 lam Δx := by
    calc r_sub
        = (fluxMatrix5 2 lam Δx)ᵀ⁻¹ *ᵥ ((fluxMatrix5 2 lam Δx)ᵀ *ᵥ r_sub) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (fluxMatrix5 2 lam Δx)ᵀ⁻¹ *ᵥ ((1 - S) • fluxEval5 lam Δx) := by rw [hsys]
      _ = (1 - S) • ((fluxMatrix5 2 lam Δx)ᵀ⁻¹ *ᵥ fluxEval5 lam Δx) := Matrix.mulVec_smul _ _ _
      _ = (1 - S) • fluxCoeffs5 2 lam Δx := by rw [fluxCoeffs5_def]
  have h0_eq : (0 : ℝ) = (1 - S) * fluxCoeffs5 2 lam Δx 0 := by
    simpa [r_sub, hr2] using congrFun hr_sub_eq 0
  have hS1 : 1 - S = 0 := (mul_eq_zero.mp h0_eq.symm).resolve_right hc2
  have hS : ∑ m : Fin 3, idealWeights lam Δx m = 1 := by dsimp [S, d] at hS1; linarith
  have hr_sub_zero : ∀ j : Fin 5, r_sub j = 0 := fun j ↦ by
    have hj := congrFun hr_sub_eq j
    simp only [hS1, zero_smul, Pi.zero_apply] at hj
    exact hj
  refine ⟨hS, fun k ↦ sub_eq_zero.mp ?_⟩
  fin_cases k
  · exact hr0
  · exact hr1
  · exact hr_sub_zero 0
  · exact hr_sub_zero 1
  · exact hr_sub_zero 2
  · exact hr_sub_zero 3
  · exact hr_sub_zero 4

/-- Exact partition of unity $\sum_{m=0}^2 d_m = 1$ for the exponential ideal weights. -/
theorem sum_idealWeights_eq_one {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (hspan : |lam * Δx| ≤ Real.pi / 6) (hc0 : fluxCoeffs5 0 lam Δx 0 ≠ 0)
    (hc1 : fluxCoeffs5 1 lam Δx 0 ≠ 0) (hc2 : fluxCoeffs5 2 lam Δx 0 ≠ 0) :
    ∑ m : Fin 3, idealWeights lam Δx m = 1 :=
  (idealWeights_sum_and_coeffs_eq hlam hΔx hspan hc0 hc1 hc2).1

/-- Exact coefficient decomposition $C_k = \sum_{m=0}^2 d_m \tilde{C}^{(m)}_k$ on all 7 stencil
entries. -/
theorem fluxCoeffs7_eq_sum_idealWeights_mul_fluxCoeffs5Padded {lam Δx : ℝ} (hlam : lam ≠ 0)
    (hΔx : Δx ≠ 0) (hspan : |lam * Δx| ≤ Real.pi / 6) (hc0 : fluxCoeffs5 0 lam Δx 0 ≠ 0)
    (hc1 : fluxCoeffs5 1 lam Δx 0 ≠ 0) (hc2 : fluxCoeffs5 2 lam Δx 0 ≠ 0) (k : Fin 7) :
    fluxCoeffs7 lam Δx k =
      ∑ m : Fin 3, idealWeights lam Δx m * fluxCoeffs5Padded m lam Δx k :=
  (idealWeights_sum_and_coeffs_eq hlam hΔx hspan hc0 hc1 hc2).2 k

/-- Exact stencil decomposition $\hat{G}_{i+1/2} = \sum_{m=0}^2 d_m \hat{G}^{(m)}_{i+1/2}$
holding identically for every flux function `g : ℝ → ℝ` and basepoint `x₀`. -/
theorem gHat7_eq_sum_idealWeights_mul_gHat5 {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (hspan : |lam * Δx| ≤ Real.pi / 6) (hc0 : fluxCoeffs5 0 lam Δx 0 ≠ 0)
    (hc1 : fluxCoeffs5 1 lam Δx 0 ≠ 0) (hc2 : fluxCoeffs5 2 lam Δx 0 ≠ 0) (g : ℝ → ℝ)
    (x₀ : ℝ) :
    gHat7 lam Δx g x₀ = gHatWeighted (idealWeights lam Δx) lam Δx g x₀ := by
  rw [gHat7_apply, gHatWeighted_apply]
  simp_rw [fluxCoeffs7_eq_sum_idealWeights_mul_fluxCoeffs5Padded hlam hΔx hspan hc0 hc1 hc2,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_fluxCoeffs5Padded_mul]

/-- Algebraic decomposition: writing any weighted numerical flux as the
7-point flux plus the weight perturbation $\sum_{m=0}^2 (w_m - d_m) \hat{G}^{(m)}_{i+1/2}$. -/
theorem gHatWeighted_eq_gHat7_add_sum_sub {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (hspan : |lam * Δx| ≤ Real.pi / 6) (hc0 : fluxCoeffs5 0 lam Δx 0 ≠ 0)
    (hc1 : fluxCoeffs5 1 lam Δx 0 ≠ 0) (hc2 : fluxCoeffs5 2 lam Δx 0 ≠ 0) (w : Fin 3 → ℝ)
    (g : ℝ → ℝ) (x₀ : ℝ) :
    gHatWeighted w lam Δx g x₀ =
      gHat7 lam Δx g x₀ + ∑ m : Fin 3, (w m - idealWeights lam Δx m) * gHat5 m lam Δx g x₀ := by
  rw [gHat7_eq_sum_idealWeights_mul_gHat5 hlam hΔx hspan hc0 hc1 hc2, gHatWeighted_apply,
    gHatWeighted_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Remark 4.1 polynomial stencil decomposition:
$\hat{G}^{\mathrm{poly}}_{i+1/2} = \sum_{m=0}^2 d_m^{\mathrm{Z}} \hat{G}^{(m),\mathrm{poly}}$.
-/
theorem gHat7Poly_eq_sum_wenoZIdealWeights_mul_gHat5Poly (Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) :
    gHat7Poly Δx g x₀ = ∑ m : Fin 3, wenoZIdealWeights m * gHat5Poly m Δx g x₀ := by
  rw [gHat7Poly_apply, Fin.sum_univ_seven, Fin.sum_univ_three]
  simp only [gHat5Poly_apply, Fin.sum_univ_five, wenoZIdealWeights_zero, wenoZIdealWeights_one,
    wenoZIdealWeights_two, fluxCoeffs7Limit_apply, fluxCoeffs5Limit_apply]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]; ring_nf

end ExactDecomposition

/-! ### 3. Sixth-Order Taylor Expansion, Limit Convergence, and Eventual Positivity -/

section AsymptoticsAndPositivity

/-- Fourth-order Taylor approximation of the exponential ideal weights `idealWeights z 1`. -/
noncomputable def idealWeightsApprox (z : ℝ) : Fin 3 → ℝ :=
  ![4 / 15 + 14 / 225 * z ^ 2 + 877 / 94500 * z ^ 4,
    1 / 2 - 28 / 225 * z ^ 2 - 163 / 8100 * z ^ 4,
    7 / 30 + 14 / 225 * z ^ 2 + 1537 / 141750 * z ^ 4]

theorem idealWeightsApprox_def (z : ℝ) :
    idealWeightsApprox z =
      ![4 / 15 + 14 / 225 * z ^ 2 + 877 / 94500 * z ^ 4,
        1 / 2 - 28 / 225 * z ^ 2 - 163 / 8100 * z ^ 4,
        7 / 30 + 14 / 225 * z ^ 2 + 1537 / 141750 * z ^ 4] := by rfl

@[simp, grind =] theorem idealWeightsApprox_zero (z : ℝ) :
    idealWeightsApprox z 0 = 4 / 15 + 14 / 225 * z ^ 2 + 877 / 94500 * z ^ 4 := by rfl

@[simp, grind =] theorem idealWeightsApprox_one (z : ℝ) :
    idealWeightsApprox z 1 = 1 / 2 - 28 / 225 * z ^ 2 - 163 / 8100 * z ^ 4 := by rfl

@[simp, grind =] theorem idealWeightsApprox_two (z : ℝ) :
    idealWeightsApprox z 2 = 7 / 30 + 14 / 225 * z ^ 2 + 1537 / 141750 * z ^ 4 := by rfl

private lemma eventually_ne_and_abs_mul_le (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in 𝓝[≠] 0, x ≠ 0 ∧ |c * x| ≤ ε := by
  have hc : Continuous (fun x : ℝ ↦ |c * x|) := by fun_prop
  have ht : Tendsto (fun x : ℝ ↦ |c * x|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact (eventually_mem_nhdsWithin.mono fun _ h ↦ h).and (ht.eventually (Iic_mem_nhds hε))

private lemma div_isBigO_of_le_abs {f q g : ℝ → ℝ} {l : Filter ℝ} {c : ℝ} (hc : 0 < c)
    (hq : ∀ᶠ z in l, c ≤ |q z|) (hf : f =O[l] g) :
    (fun z ↦ f z / q z) =O[l] g := by
  obtain ⟨C, hC⟩ := hf.bound
  refine Asymptotics.IsBigO.of_bound (C / c) ?_
  filter_upwards [hq, hC] with z hqz hfz
  rw [Real.norm_eq_abs] at hfz ⊢
  rw [abs_div]
  calc |f z| / |q z| ≤ |f z| / c := div_le_div_of_nonneg_left (abs_nonneg _) hc hqz
    _ ≤ (C * ‖g z‖) / c := div_le_div_of_nonneg_right hfz hc.le
    _ = (C / c) * ‖g z‖ := by ring

private lemma mul_sub_mul_isBigO {u u₀ v v₀ : ℝ → ℝ}
    (hu : (fun z ↦ u z - u₀ z) =O[𝓝[≠] 0] fun z ↦ z ^ 6)
    (hu₀ : Continuous u₀) (hv : ∃ L, Tendsto v (𝓝[≠] 0) (𝓝 L))
    (hv₀ : (fun z ↦ v z - v₀ z) =O[𝓝[≠] 0] fun z ↦ z ^ 6) :
    (fun z ↦ u z * v z - u₀ z * v₀ z) =O[𝓝[≠] 0] fun z ↦ z ^ 6 := by
  obtain ⟨L, hLv⟩ := hv
  have h1 : (fun z ↦ (u z - u₀ z) * v z) =O[𝓝[≠] 0] fun z ↦ z ^ 6 := by
    simpa using hu.mul (Asymptotics.isBigO_const_of_tendsto hLv one_ne_zero)
  have h2 : (fun z ↦ u₀ z * (v z - v₀ z)) =O[𝓝[≠] 0] fun z ↦ z ^ 6 := by
    have htu : Tendsto u₀ (𝓝[≠] 0) (𝓝 (u₀ 0)) := (hu₀.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (Asymptotics.isBigO_const_of_tendsto htu one_ne_zero).mul hv₀
  exact (h1.add h2).congr_left fun z ↦ by ring

private lemma poly6_isBigO (c₆ c₈ : ℝ) {Q : ℝ → ℝ} (hQ : ∀ z, Q z = c₆ * z ^ 6 + c₈ * z ^ 8) :
    Q =O[𝓝[≠] 0] fun z ↦ z ^ 6 :=
  ((((isBigO_pow_le_of_nhds_zero (le_rfl : 6 ≤ 6)).mono nhdsWithin_le_nhds).const_mul_left c₆).add
    (((isBigO_pow_le_of_nhds_zero (by omega : 6 ≤ 8)).mono nhdsWithin_le_nhds).const_mul_left
      c₈)).congr_left fun z ↦ (hQ z).symm

private lemma fluxCoeffs7_taylor6 (j : Fin 7) :
    (fun z ↦ fluxCoeffs7 z 1 j - fluxCoeffs7Approx z j) =O[𝓝[≠] 0] fun z ↦ z ^ 6 :=
  (fluxCoeffs7_taylor8 j).trans
    ((isBigO_pow_le_of_nhds_zero (by omega : 6 ≤ 8)).mono nhdsWithin_le_nhds)

private lemma quot_sub_isBigO {num q a : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hq : Tendsto q (𝓝[≠] 0) (𝓝 L))
    (hrem : (fun z ↦ num z - q z * a z) =O[𝓝[≠] 0] fun z ↦ z ^ 6) :
    (fun z ↦ num z / q z - a z) =O[𝓝[≠] 0] fun z ↦ z ^ 6 := by
  have hge : ∀ᶠ z in 𝓝[≠] 0, |L| / 2 ≤ |q z| :=
    hq.abs.eventually (Ici_mem_nhds (half_lt_self (abs_pos.mpr hL)))
  have hdiv : (fun z ↦ (num z - q z * a z) / q z) =O[𝓝[≠] 0] fun z ↦ z ^ 6 :=
    div_isBigO_of_le_abs (half_pos (abs_pos.mpr hL)) hge hrem
  refine hdiv.congr' ?_ EventuallyEq.rfl
  filter_upwards [hge] with z hqz
  have hq0 : q z ≠ 0 := abs_pos.mp (lt_of_lt_of_le (half_pos (abs_pos.mpr hL)) hqz)
  field_simp [hq0]

/-- Sixth-order asymptotic accuracy of `idealWeightsApprox z` for `idealWeights z 1` as
`z → 0`. -/
theorem idealWeights_taylor6 (m : Fin 3) :
    (fun z ↦ idealWeights z 1 m - idealWeightsApprox z m) =O[𝓝[≠] 0] fun z ↦ z ^ 6 := by
  have hd0 : (fun z ↦ idealWeights z 1 0 - idealWeightsApprox z 0) =O[𝓝[≠] 0] fun z ↦ z ^ 6 := by
    have hrem : (fun z ↦ fluxCoeffs7 z 1 0 - fluxCoeffs5 0 z 1 0 * idealWeightsApprox z 0)
        =O[𝓝[≠] 0] fun z ↦ z ^ 6 := by
      have hq : (fun z ↦ (fluxCoeffs5 0 z 1 0 - fluxCoeffs5Approx 0 z 0) *
          idealWeightsApprox z 0) =O[𝓝[≠] 0] fun z ↦ z ^ 6 := by
        have hcont : Continuous (fun z : ℝ ↦ idealWeightsApprox z 0) := by
          simp only [idealWeightsApprox_zero]; fun_prop
        simpa using (fluxCoeffs5_taylor6 0 0).mul
          (Asymptotics.isBigO_const_of_tendsto (hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
            one_ne_zero)
      have hp : (fun z ↦ fluxCoeffs7Approx z 0 -
          fluxCoeffs5Approx 0 z 0 * idealWeightsApprox z 0) =O[𝓝[≠] 0] fun z ↦ z ^ 6 :=
        poly6_isBigO (-1 / 4860000) (230651 / 2857680000) fun z ↦ by
          simp only [fluxCoeffs7Approx_apply, fluxCoeffs5Approx_apply, idealWeightsApprox_zero]
          ring
      exact (((fluxCoeffs7_taylor6 0).sub hq).add hp).congr_left fun z ↦ by ring
    exact (quot_sub_isBigO (by norm_num : fluxCoeffs5Limit 0 0 ≠ 0)
      (fluxCoeffs5_tendsto 0 0) hrem).congr_left fun z ↦ by simp [idealWeights_zero]
  have hd1 : (fun z ↦ idealWeights z 1 1 - idealWeightsApprox z 1) =O[𝓝[≠] 0] fun z ↦ z ^ 6 := by
    have hrem : (fun z ↦ (fluxCoeffs7 z 1 1 - idealWeights z 1 0 * fluxCoeffs5 0 z 1 1) -
        fluxCoeffs5 1 z 1 0 * idealWeightsApprox z 1) =O[𝓝[≠] 0] fun z ↦ z ^ 6 := by
      have h01 := mul_sub_mul_isBigO hd0 (by simp only [idealWeightsApprox_zero]; fun_prop)
        ⟨_, fluxCoeffs5_tendsto 0 1⟩ (fluxCoeffs5_taylor6 0 1)
      have hq : (fun z ↦ (fluxCoeffs5 1 z 1 0 - fluxCoeffs5Approx 1 z 0) *
          idealWeightsApprox z 1) =O[𝓝[≠] 0] fun z ↦ z ^ 6 := by
        have hcont : Continuous (fun z : ℝ ↦ idealWeightsApprox z 1) := by
          simp only [idealWeightsApprox_one]; fun_prop
        simpa using (fluxCoeffs5_taylor6 1 0).mul
          (Asymptotics.isBigO_const_of_tendsto (hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
            one_ne_zero)
      have hp : (fun z ↦ fluxCoeffs7Approx z 1 -
          idealWeightsApprox z 0 * fluxCoeffs5Approx 0 z 1 -
          fluxCoeffs5Approx 1 z 0 * idealWeightsApprox z 1) =O[𝓝[≠] 0] fun z ↦ z ^ 6 :=
        poly6_isBigO (-2827 / 34020000) (91657 / 1714608000) fun z ↦ by
          simp only [fluxCoeffs7Approx_apply, fluxCoeffs5Approx_apply, idealWeightsApprox_zero,
            idealWeightsApprox_one]
          ring
      exact ((((fluxCoeffs7_taylor6 1).sub h01).sub hq).add hp).congr_left fun z ↦ by ring
    exact (quot_sub_isBigO (by norm_num : fluxCoeffs5Limit 1 0 ≠ 0)
      (fluxCoeffs5_tendsto 1 0) hrem).congr_left fun z ↦ by
        simp [idealWeights_zero, idealWeights_one]
  have hd2 : (fun z ↦ idealWeights z 1 2 - idealWeightsApprox z 2) =O[𝓝[≠] 0] fun z ↦ z ^ 6 := by
    have hrem : (fun z ↦ (fluxCoeffs7 z 1 2 - idealWeights z 1 0 * fluxCoeffs5 0 z 1 2 -
        idealWeights z 1 1 * fluxCoeffs5 1 z 1 1) -
        fluxCoeffs5 2 z 1 0 * idealWeightsApprox z 2) =O[𝓝[≠] 0] fun z ↦ z ^ 6 := by
      have h02 := mul_sub_mul_isBigO hd0 (by simp only [idealWeightsApprox_zero]; fun_prop)
        ⟨_, fluxCoeffs5_tendsto 0 2⟩ (fluxCoeffs5_taylor6 0 2)
      have h11 := mul_sub_mul_isBigO hd1 (by simp only [idealWeightsApprox_one]; fun_prop)
        ⟨_, fluxCoeffs5_tendsto 1 1⟩ (fluxCoeffs5_taylor6 1 1)
      have hq : (fun z ↦ (fluxCoeffs5 2 z 1 0 - fluxCoeffs5Approx 2 z 0) *
          idealWeightsApprox z 2) =O[𝓝[≠] 0] fun z ↦ z ^ 6 := by
        have hcont : Continuous (fun z : ℝ ↦ idealWeightsApprox z 2) := by
          simp only [idealWeightsApprox_two]; fun_prop
        simpa using (fluxCoeffs5_taylor6 2 0).mul
          (Asymptotics.isBigO_const_of_tendsto (hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
            one_ne_zero)
      have hp : (fun z ↦ fluxCoeffs7Approx z 2 -
          idealWeightsApprox z 0 * fluxCoeffs5Approx 0 z 2 -
          idealWeightsApprox z 1 * fluxCoeffs5Approx 1 z 1 -
          fluxCoeffs5Approx 2 z 0 * idealWeightsApprox z 2) =O[𝓝[≠] 0] fun z ↦ z ^ 6 :=
        poly6_isBigO (997 / 1701000) (-305381 / 1071630000) fun z ↦ by
          simp only [fluxCoeffs7Approx_apply, fluxCoeffs5Approx_apply, idealWeightsApprox_zero,
            idealWeightsApprox_one, idealWeightsApprox_two]
          ring
      exact (((((fluxCoeffs7_taylor6 2).sub h02).sub h11).sub hq).add hp).congr_left
        fun z ↦ by ring
    exact (quot_sub_isBigO (by norm_num : fluxCoeffs5Limit 2 0 ≠ 0)
      (fluxCoeffs5_tendsto 2 0) hrem).congr_left fun z ↦ by
        simp [idealWeights_zero, idealWeights_one, idealWeights_two]
  fin_cases m
  · exact hd0
  · exact hd1
  · exact hd2

private lemma tendsto_mul_nhdsWithin_zero {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun x : ℝ ↦ c * x) (𝓝[≠] 0) (𝓝[≠] 0) := by
  have hcont : Continuous (fun x : ℝ ↦ c * x) := by fun_prop
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ hx ↦ mul_ne_zero hc hx)

/-- Step-size form of `idealWeights_taylor6` for fixed `lam ≠ 0`. -/
theorem idealWeights_taylor6_step {lam : ℝ} (hlam : lam ≠ 0) (m : Fin 3) :
    (fun Δx ↦ idealWeights lam Δx m - idealWeightsApprox (lam * Δx) m) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 6 := by
  have hpow : (fun Δx : ℝ ↦ (lam * Δx) ^ 6) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 6 := by
    rw [show (fun Δx : ℝ ↦ (lam * Δx) ^ 6) = fun Δx ↦ lam ^ 6 * Δx ^ 6 by ext; rw [mul_pow]]
    exact (Asymptotics.isBigO_refl _ _).const_mul_left _
  have heq : ∀ᶠ Δx in 𝓝[≠] 0, idealWeights (lam * Δx) 1 m = idealWeights lam Δx m :=
    (eventually_ne_and_abs_mul_le lam (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))).mono
      fun _ ⟨hΔx, hspan⟩ ↦ congrFun (idealWeights_scale hlam hΔx hspan).symm m
  exact (((idealWeights_taylor6 m).comp_tendsto (tendsto_mul_nhdsWithin_zero hlam)).trans
    hpow).congr' (heq.mono fun _ h ↦ by simp [Function.comp_apply, h]) EventuallyEq.rfl

/-- Convergence of the exponential ideal weights `idealWeights z 1` to `wenoZIdealWeights` as
`z → 0`. -/
theorem idealWeights_tendsto_wenoZIdealWeights (m : Fin 3) :
    Tendsto (fun z ↦ idealWeights z 1 m) (𝓝[≠] 0) (𝓝 (wenoZIdealWeights m)) := by
  have h0 : Tendsto (fun z : ℝ ↦ z ^ 6) (𝓝[≠] 0) (𝓝 0) := by
    simpa [zero_pow (by decide : 6 ≠ 0)] using
      ((continuous_pow 6).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hcont : Continuous (fun z ↦ idealWeightsApprox z m) := by
    fin_cases m <;> dsimp [idealWeightsApprox] <;> fun_prop
  have hat0 : idealWeightsApprox 0 m = wenoZIdealWeights m := by fin_cases m <;> norm_num
  simpa [hat0] using ((idealWeights_taylor6 m).trans_tendsto h0).add
    ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)

/-- Step-size convergence `idealWeights lam Δx m → wenoZIdealWeights m` as `Δx → 0` for fixed
`lam ≠ 0`. -/
theorem idealWeights_tendsto_wenoZIdealWeights_step {lam : ℝ} (hlam : lam ≠ 0) (m : Fin 3) :
    Tendsto (fun Δx ↦ idealWeights lam Δx m) (𝓝[≠] 0) (𝓝 (wenoZIdealWeights m)) := by
  have heq : ∀ᶠ Δx in 𝓝[≠] 0, idealWeights (lam * Δx) 1 m = idealWeights lam Δx m :=
    (eventually_ne_and_abs_mul_le lam (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))).mono
      fun _ ⟨hΔx, hspan⟩ ↦ congrFun (idealWeights_scale hlam hΔx hspan).symm m
  exact ((idealWeights_tendsto_wenoZIdealWeights m).comp
    (tendsto_mul_nhdsWithin_zero hlam)).congr' (heq.mono fun _ h ↦ by simp [h])

/-- Frequency-limit convergence `idealWeights lam Δx m → wenoZIdealWeights m` as `lam → 0` for
fixed `Δx ≠ 0`. -/
theorem idealWeights_tendsto_wenoZIdealWeights_lam {Δx : ℝ} (hΔx : Δx ≠ 0) (m : Fin 3) :
    Tendsto (fun lam ↦ idealWeights lam Δx m) (𝓝[≠] 0) (𝓝 (wenoZIdealWeights m)) := by
  have heq : ∀ᶠ lam in 𝓝[≠] 0, idealWeights (Δx * lam) 1 m = idealWeights lam Δx m :=
    (eventually_ne_and_abs_mul_le Δx (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))).mono
      fun lam ⟨hlam, hspan⟩ ↦ by
        rw [mul_comm] at hspan ⊢
        exact congrFun (idealWeights_scale hlam hΔx hspan).symm m
  exact ((idealWeights_tendsto_wenoZIdealWeights m).comp
    (tendsto_mul_nhdsWithin_zero hΔx)).congr' (heq.mono fun _ h ↦ by simp [h])

/-- Eventual strict positivity, partition of unity, and exact 7-to-5 flux decomposition of
`idealWeights z 1` near `z = 0`. -/
theorem eventually_idealWeights_pos_and_sum_eq_one_unit :
    ∀ᶠ z in 𝓝[≠] 0,
      (∀ m : Fin 3, 0 < idealWeights z 1 m) ∧
      ∑ m : Fin 3, idealWeights z 1 m = 1 ∧
      (∀ g x₀, gHat7 z 1 g x₀ = gHatWeighted (idealWeights z 1) z 1 g x₀) := by
  have hc : ∀ m : Fin 3, ∀ᶠ z in 𝓝[≠] 0, fluxCoeffs5 m z 1 0 ≠ 0 := fun m ↦
    (fluxCoeffs5_tendsto m 0).eventually_ne (by fin_cases m <;> norm_num)
  have hpos : ∀ m : Fin 3, ∀ᶠ z in 𝓝[≠] 0, 0 < idealWeights z 1 m := fun m ↦
    (idealWeights_tendsto_wenoZIdealWeights m).eventually (Ioi_mem_nhds (wenoZIdealWeights_pos m))
  filter_upwards [eventually_ne_and_abs_mul_le 1
      (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6)),
    hc 0, hc 1, hc 2, hpos 0, hpos 1, hpos 2] with z ⟨hz, hspan⟩ hc0 hc1 hc2 hp0 hp1 hp2
  rw [mul_comm] at hspan
  refine ⟨fun m ↦ by fin_cases m <;> assumption,
    sum_idealWeights_eq_one hz one_ne_zero hspan hc0 hc1 hc2,
    fun g x₀ ↦ gHat7_eq_sum_idealWeights_mul_gHat5 hz one_ne_zero hspan hc0 hc1 hc2 g x₀⟩

/-- Eventual strict positivity, partition of unity, and exact 7-to-5 flux decomposition of
`idealWeights lam Δx` as `Δx → 0` for fixed `lam ≠ 0`. -/
theorem eventually_idealWeights_pos_and_sum_eq_one {lam : ℝ} (hlam : lam ≠ 0) :
    ∀ᶠ Δx in 𝓝[≠] 0,
      (∀ m : Fin 3, 0 < idealWeights lam Δx m) ∧
      ∑ m : Fin 3, idealWeights lam Δx m = 1 ∧
      (∀ g x₀, gHat7 lam Δx g x₀ = gHatWeighted (idealWeights lam Δx) lam Δx g x₀) := by
  have hc : ∀ m : Fin 3, ∀ᶠ Δx in 𝓝[≠] 0, fluxCoeffs5 m lam Δx 0 ≠ 0 := fun m ↦
    (fluxCoeffs5_tendsto_step m hlam 0).eventually_ne (by fin_cases m <;> norm_num)
  have hpos : ∀ m : Fin 3, ∀ᶠ Δx in 𝓝[≠] 0, 0 < idealWeights lam Δx m := fun m ↦
    (idealWeights_tendsto_wenoZIdealWeights_step hlam m).eventually
      (Ioi_mem_nhds (wenoZIdealWeights_pos m))
  filter_upwards [eventually_ne_and_abs_mul_le lam
      (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6)),
    hc 0, hc 1, hc 2, hpos 0, hpos 1, hpos 2] with Δx ⟨hΔx, hspan⟩ hc0 hc1 hc2 hp0 hp1 hp2
  refine ⟨fun m ↦ by fin_cases m <;> assumption,
    sum_idealWeights_eq_one hlam hΔx hspan hc0 hc1 hc2,
    fun g x₀ ↦ gHat7_eq_sum_idealWeights_mul_gHat5 hlam hΔx hspan hc0 hc1 hc2 g x₀⟩

/-- Eventual simplex property of `idealWeights lam Δx` as `Δx → 0` (`lam ≠ 0`), ready to plug
into `wenoEWeight_sub_linear_isBigO`. -/
theorem eventually_idealWeights_simplex {lam : ℝ} (hlam : lam ≠ 0) :
    ∀ᶠ Δx in 𝓝[≠] 0, (∀ m : Fin 3, 0 ≤ idealWeights lam Δx m) ∧
      ∑ m : Fin 3, idealWeights lam Δx m = 1 :=
  (eventually_idealWeights_pos_and_sum_eq_one hlam).mono fun _ h ↦ ⟨fun m ↦ (h.1 m).le, h.2.1⟩

end AsymptoticsAndPositivity

end Papers.arxiv_2309_09926
