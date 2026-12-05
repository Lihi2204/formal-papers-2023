module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, Kevin Harms, "Half precision
   wave simulation", arXiv:2310.00236, https://arxiv.org/abs/2310.00236. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elastic Wave Equations, Lamé Constitutive Matrices, and Continuous Energy Conservation

Formalization of the continuous 2D elastic wave system and constitutive laws from Appendix A of
Longfei Gao and Kevin Harms, *Half precision wave simulation* (`arXiv:2310.00236`,
https://arxiv.org/abs/2310.00236), proved under standard Lean axioms:

1. **Lamé parameters and Hooke constitutive matrices**: `lameLambda`, `lameMu`, symmetric
   `elasticStiffnessMatrix` and `elasticComplianceMatrix`, mutual inverses, and `PosDef`.
2. **Continuous 2D elastic wave PDE and energy conservation**: `ContinuousElasticWavePDE`,
   `continuousElasticEnergyDensity`, `continuousElasticEnergy`,
   `hasDerivAt_continuousElasticEnergy`, `continuousElasticEnergy_conserved_of_freeSurface`,
   and `continuousElasticWave_freeSurface_witness`.

## Main declarations

* `Papers.arxiv_2310_00236.lameLambda`, `Papers.arxiv_2310_00236.lameMu`,
  `Papers.arxiv_2310_00236.elasticStiffnessMatrix`,
  `Papers.arxiv_2310_00236.elasticComplianceMatrix`,
  `Papers.arxiv_2310_00236.elasticStiffnessMatrix_mul_elasticComplianceMatrix`,
  `Papers.arxiv_2310_00236.elasticStiffnessMatrix_posDef`,
  `Papers.arxiv_2310_00236.elasticComplianceMatrix_posDef`.
* `Papers.arxiv_2310_00236.ContinuousElasticWavePDE`,
  `Papers.arxiv_2310_00236.continuousElasticEnergyDensity`,
  `Papers.arxiv_2310_00236.continuousElasticEnergy`,
  `Papers.arxiv_2310_00236.hasDerivAt_continuousElasticEnergy`,
  `Papers.arxiv_2310_00236.continuousElasticEnergy_conserved_of_freeSurface`,
  `Papers.arxiv_2310_00236.continuousElasticWave_freeSurface_witness`.

## Source correspondence

* `main.tex`, Appendix A (`\label{App_elastic}`, lines 1047–1085):
  Lamé parameters (line 1059), Eq. `(2)` (`\label{elastic_wave_equation}`, lines 1061–1078),
  and periodic-`x` / free-surface-`y` energy conservation (line 1084).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Interval

namespace Papers.arxiv_2310_00236

/-! ### 1. Lamé Parameters and Elastic Constitutive Matrices -/

section Constitutive

/-- First Lamé parameter `λ = ρ * (cp^2 - 2 * cs^2)`. -/
noncomputable def lameLambda (ρ cp cs : ℝ) : ℝ := ρ * (cp ^ 2 - 2 * cs ^ 2)

/-- Definitional expansion of `lameLambda`. -/
theorem lameLambda_def (ρ cp cs : ℝ) : lameLambda ρ cp cs = ρ * (cp ^ 2 - 2 * cs ^ 2) := rfl

/-- Shear modulus `μ = ρ * cs^2`. -/
noncomputable def lameMu (ρ cs : ℝ) : ℝ := ρ * cs ^ 2

/-- Definitional expansion of `lameMu`. -/
theorem lameMu_def (ρ cs : ℝ) : lameMu ρ cs = ρ * cs ^ 2 := rfl

/-- Positivity of `lameMu` when `0 < ρ` and `0 < cs`. -/
theorem lameMu_pos {ρ cs : ℝ} (hρ : 0 < ρ) (hcs : 0 < cs) : 0 < lameMu ρ cs := by
  rw [lameMu_def]; positivity

/-- Identity `lameLambda ρ cp cs + lameMu ρ cs = ρ * (cp^2 - cs^2)`. -/
theorem lameLambda_add_lameMu (ρ cp cs : ℝ) :
    lameLambda ρ cp cs + lameMu ρ cs = ρ * (cp ^ 2 - cs ^ 2) := by
  rw [lameLambda_def, lameMu_def]; ring

/-- Positivity of `lameLambda ρ cp cs + lameMu ρ cs` when `0 < ρ` and `0 ≤ cs < cp`. -/
theorem lameLambda_add_lameMu_pos {ρ cp cs : ℝ} (hρ : 0 < ρ) (hcs : 0 ≤ cs) (hcp : cs < cp) :
    0 < lameLambda ρ cp cs + lameMu ρ cs := by
  rw [lameLambda_add_lameMu]; exact mul_pos hρ (sub_pos.mpr (sq_lt_sq' (by linarith) hcp))

/-- Identity `lameLambda ρ cp cs + 2 * lameMu ρ cs = ρ * cp^2`. -/
theorem lameLambda_add_two_lameMu (ρ cp cs : ℝ) :
    lameLambda ρ cp cs + 2 * lameMu ρ cs = ρ * cp ^ 2 := by
  rw [lameLambda_def, lameMu_def]; ring

/-- Positivity of `lameLambda ρ cp cs + 2 * lameMu ρ cs` when `0 < ρ` and `0 < cp`. -/
theorem lameLambda_add_two_lameMu_pos {ρ cp cs : ℝ} (hρ : 0 < ρ) (hcp : 0 < cp) :
    0 < lameLambda ρ cp cs + 2 * lameMu ρ cs := by
  rw [lameLambda_add_two_lameMu]; positivity

/-- Symmetric `3 × 3` isotropic Hooke stiffness matrix `C`. -/
noncomputable def elasticStiffnessMatrix (lam mu : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![lam + 2 * mu, lam, 0; lam, lam + 2 * mu, 0; 0, 0, mu]

/-- Definitional expansion of `elasticStiffnessMatrix`. -/
theorem elasticStiffnessMatrix_def (lam mu : ℝ) :
    elasticStiffnessMatrix lam mu =
      !![lam + 2 * mu, lam, 0; lam, lam + 2 * mu, 0; 0, 0, mu] := rfl

/-- Explicit `3 × 3` isotropic Hooke compliance matrix inverse to `elasticStiffnessMatrix`. -/
noncomputable def elasticComplianceMatrix (lam mu : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d := 4 * mu * (lam + mu)
  !![(lam + 2 * mu) / d, -lam / d, 0; -lam / d, (lam + 2 * mu) / d, 0; 0, 0, mu⁻¹]

/-- Definitional expansion of `elasticComplianceMatrix`. -/
theorem elasticComplianceMatrix_def (lam mu : ℝ) :
    elasticComplianceMatrix lam mu =
      !![(lam + 2 * mu) / (4 * mu * (lam + mu)), -lam / (4 * mu * (lam + mu)), 0;
         -lam / (4 * mu * (lam + mu)), (lam + 2 * mu) / (4 * mu * (lam + mu)), 0;
         0, 0, mu⁻¹] := rfl

private lemma fin3_vec_0 {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma fin3_vec_1 {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma fin3_vec_2 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

/-- Symmetry of `elasticStiffnessMatrix`. -/
theorem elasticStiffnessMatrix_isSymm (lam mu : ℝ) : (elasticStiffnessMatrix lam mu).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [elasticStiffnessMatrix_def]

/-- Symmetry of `elasticComplianceMatrix`. -/
theorem elasticComplianceMatrix_isSymm (lam mu : ℝ) : (elasticComplianceMatrix lam mu).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [elasticComplianceMatrix_def]

/-- Right-inverse identity `C * C⁻¹ = 1` whenever `mu ≠ 0` and `lam + mu ≠ 0`. -/
theorem elasticStiffnessMatrix_mul_elasticComplianceMatrix {lam mu : ℝ}
    (hmu : mu ≠ 0) (hlm : lam + mu ≠ 0) :
    elasticStiffnessMatrix lam mu * elasticComplianceMatrix lam mu = 1 := by
  have h4 : 4 * mu * (lam + mu) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hmu) hlm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [elasticStiffnessMatrix_def, elasticComplianceMatrix_def, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.of_apply, fin3_vec_0, fin3_vec_1, fin3_vec_2, Matrix.one_apply,
      Fin.isValue] <;> norm_num
  all_goals field_simp
  all_goals ring

/-- Left-inverse identity `C⁻¹ * C = 1` whenever `mu ≠ 0` and `lam + mu ≠ 0`. -/
theorem elasticComplianceMatrix_mul_elasticStiffnessMatrix {lam mu : ℝ}
    (hmu : mu ≠ 0) (hlm : lam + mu ≠ 0) :
    elasticComplianceMatrix lam mu * elasticStiffnessMatrix lam mu = 1 := by
  have h4 : 4 * mu * (lam + mu) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hmu) hlm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [elasticStiffnessMatrix_def, elasticComplianceMatrix_def, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.of_apply, fin3_vec_0, fin3_vec_1, fin3_vec_2, Matrix.one_apply,
      Fin.isValue] <;> norm_num
  all_goals field_simp
  all_goals ring

/-- Orthogonal sum-of-squares expansion of `w ⬝ᵥ (C *ᵥ w)`. -/
theorem dotProduct_elasticStiffnessMatrix_mulVec (lam mu : ℝ) (w : Fin 3 → ℝ) :
    dotProduct w (elasticStiffnessMatrix lam mu *ᵥ w) =
      mu * (w 0 - w 1) ^ 2 + (lam + mu) * (w 0 + w 1) ^ 2 + mu * w 2 ^ 2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, elasticStiffnessMatrix_def]; ring

/-- Orthogonal sum-of-squares expansion of `s ⬝ᵥ (C⁻¹ *ᵥ s)`. -/
theorem dotProduct_elasticComplianceMatrix_mulVec {lam mu : ℝ}
    (hmu : mu ≠ 0) (hlm : lam + mu ≠ 0) (s : Fin 3 → ℝ) :
    dotProduct s (elasticComplianceMatrix lam mu *ᵥ s) =
      (1 / (4 * mu)) * (s 0 - s 1) ^ 2 +
        (1 / (4 * (lam + mu))) * (s 0 + s 1) ^ 2 + mu⁻¹ * s 2 ^ 2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, elasticComplianceMatrix_def]
  field_simp; ring

private lemma fin3_ne_zero_sq_sum_pos {w : Fin 3 → ℝ} (hw : w ≠ 0) :
    0 < (w 0 - w 1) ^ 2 + (w 0 + w 1) ^ 2 + w 2 ^ 2 := by
  have hex : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
    by_contra h0; push Not at h0; apply hw; ext i; fin_cases i <;> tauto
  rw [show (w 0 - w 1) ^ 2 + (w 0 + w 1) ^ 2 + w 2 ^ 2 =
    2 * (w 0 ^ 2 + w 1 ^ 2) + w 2 ^ 2 by ring]
  rcases hex with h0 | h1 | h2
  · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
  · have := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg (w 0), sq_nonneg (w 2)]
  · have := sq_pos_of_ne_zero h2; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]

/-- Positive definiteness of `elasticStiffnessMatrix` when `0 < mu` and `0 < lam + mu`. -/
theorem elasticStiffnessMatrix_posDef_of_lame {lam mu : ℝ}
    (hmu : 0 < mu) (hlm : 0 < lam + mu) : (elasticStiffnessMatrix lam mu).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨elasticStiffnessMatrix_isSymm lam mu, fun w hw ↦ ?_⟩
  rw [star_trivial, dotProduct_elasticStiffnessMatrix_mulVec]
  have hm := lt_min hmu hlm; have ha := min_le_left mu (lam + mu)
  have hb := min_le_right mu (lam + mu)
  exact lt_of_lt_of_le (mul_pos hm (fin3_ne_zero_sq_sum_pos hw))
    (by nlinarith [sq_nonneg (w 0 - w 1), sq_nonneg (w 0 + w 1), sq_nonneg (w 2)])

/-- Positive definiteness of `elasticComplianceMatrix` when `0 < mu` and `0 < lam + mu`. -/
theorem elasticComplianceMatrix_posDef_of_lame {lam mu : ℝ}
    (hmu : 0 < mu) (hlm : 0 < lam + mu) : (elasticComplianceMatrix lam mu).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨elasticComplianceMatrix_isSymm lam mu, fun s hs ↦ ?_⟩
  rw [star_trivial, dotProduct_elasticComplianceMatrix_mulVec hmu.ne' hlm.ne']
  have hc : 0 < min (1 / (4 * mu)) (1 / (4 * (lam + mu))) := lt_min (by positivity) (by positivity)
  have hmin : min (1 / (4 * mu)) (1 / (4 * (lam + mu))) ≤ mu⁻¹ :=
    le_trans (min_le_left _ _) (by rw [one_div]; exact inv_anti₀ hmu (by linarith))
  have ha := min_le_left (1 / (4 * mu)) (1 / (4 * (lam + mu)))
  have hb := min_le_right (1 / (4 * mu)) (1 / (4 * (lam + mu)))
  exact lt_of_lt_of_le (mul_pos hc (fin3_ne_zero_sq_sum_pos hs))
    (by nlinarith [sq_nonneg (s 0 - s 1), sq_nonneg (s 0 + s 1), sq_nonneg (s 2)])

/-- Positive definiteness of `elasticStiffnessMatrix` for `0 < ρ`, `0 < cs < cp`. -/
theorem elasticStiffnessMatrix_posDef {ρ cp cs : ℝ} (hρ : 0 < ρ) (hcs : 0 < cs) (hcp : cs < cp) :
    (elasticStiffnessMatrix (lameLambda ρ cp cs) (lameMu ρ cs)).PosDef :=
  elasticStiffnessMatrix_posDef_of_lame (lameMu_pos hρ hcs)
    (lameLambda_add_lameMu_pos hρ hcs.le hcp)

/-- Positive definiteness of `elasticComplianceMatrix` for `0 < ρ`, `0 < cs < cp`. -/
theorem elasticComplianceMatrix_posDef {ρ cp cs : ℝ} (hρ : 0 < ρ) (hcs : 0 < cs) (hcp : cs < cp) :
    (elasticComplianceMatrix (lameLambda ρ cp cs) (lameMu ρ cs)).PosDef :=
  elasticComplianceMatrix_posDef_of_lame (lameMu_pos hρ hcs)
    (lameLambda_add_lameMu_pos hρ hcs.le hcp)

/-- Quadratic-form upper bound for `elasticStiffnessMatrix` when `0 ≤ ρ` and `0 ≤ cs ≤ cp`. -/
theorem dotProduct_elasticStiffnessMatrix_mulVec_le {ρ cp cs : ℝ}
    (hρ : 0 ≤ ρ) (hcs : 0 ≤ cs) (hcp : cs ≤ cp) (w : Fin 3 → ℝ) :
    dotProduct w (elasticStiffnessMatrix (lameLambda ρ cp cs) (lameMu ρ cs) *ᵥ w) ≤
      2 * ρ * cp ^ 2 * (w 0 ^ 2 + w 1 ^ 2) + ρ * cs ^ 2 * w 2 ^ 2 := by
  rw [dotProduct_elasticStiffnessMatrix_mulVec, lameLambda_add_lameMu, lameMu_def]
  have h1 : ρ * cs ^ 2 ≤ ρ * cp ^ 2 := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hcp) hρ
  have h2 : ρ * (cp ^ 2 - cs ^ 2) ≤ ρ * cp ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg cs]) hρ
  have hsq : (w 0 - w 1) ^ 2 + (w 0 + w 1) ^ 2 = 2 * (w 0 ^ 2 + w 1 ^ 2) := by ring
  nlinarith [sq_nonneg (w 0 - w 1), sq_nonneg (w 0 + w 1)]

end Constitutive

/-! ### 2. Continuous 2D Elastic Wave PDE and Energy Conservation -/

section ContinuousPDE

/-- First-order velocity-stress 2D isotropic elastic wave PDE with spatially varying `ρ, cp, cs`
and vertical velocity source `sySrc`. -/
def ContinuousElasticWavePDE (ρ cp cs : ℝ × ℝ → ℝ)
    (sySrc vx vy sxx sxy syy : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ t x y : ℝ,
    let lam := lameLambda (ρ (x, y)) (cp (x, y)) (cs (x, y))
    let mu := lameMu (ρ (x, y)) (cs (x, y))
    deriv (fun τ ↦ vx (τ, x, y)) t = (1 / ρ (x, y)) *
      (deriv (fun ξ ↦ sxx (t, ξ, y)) x + deriv (fun η ↦ sxy (t, x, η)) y) ∧
    deriv (fun τ ↦ vy (τ, x, y)) t = (1 / ρ (x, y)) *
      (deriv (fun ξ ↦ sxy (t, ξ, y)) x + deriv (fun η ↦ syy (t, x, η)) y) + sySrc (t, x, y) ∧
    deriv (fun τ ↦ sxx (τ, x, y)) t =
      (lam + 2 * mu) * deriv (fun ξ ↦ vx (t, ξ, y)) x + lam * deriv (fun η ↦ vy (t, x, η)) y ∧
    deriv (fun τ ↦ sxy (τ, x, y)) t =
      mu * (deriv (fun η ↦ vx (t, x, η)) y + deriv (fun ξ ↦ vy (t, ξ, y)) x) ∧
    deriv (fun τ ↦ syy (τ, x, y)) t =
      lam * deriv (fun ξ ↦ vx (t, ξ, y)) x + (lam + 2 * mu) * deriv (fun η ↦ vy (t, x, η)) y

/-- Definitional expansion of `ContinuousElasticWavePDE`. -/
theorem continuousElasticWavePDE_def (ρ cp cs : ℝ × ℝ → ℝ)
    (sySrc vx vy sxx sxy syy : ℝ × ℝ × ℝ → ℝ) :
    ContinuousElasticWavePDE ρ cp cs sySrc vx vy sxx sxy syy =
      (∀ t x y : ℝ,
        let lam := lameLambda (ρ (x, y)) (cp (x, y)) (cs (x, y))
        let mu := lameMu (ρ (x, y)) (cs (x, y))
        deriv (fun τ ↦ vx (τ, x, y)) t = (1 / ρ (x, y)) *
          (deriv (fun ξ ↦ sxx (t, ξ, y)) x + deriv (fun η ↦ sxy (t, x, η)) y) ∧
        deriv (fun τ ↦ vy (τ, x, y)) t = (1 / ρ (x, y)) *
          (deriv (fun ξ ↦ sxy (t, ξ, y)) x + deriv (fun η ↦ syy (t, x, η)) y) +
            sySrc (t, x, y) ∧
        deriv (fun τ ↦ sxx (τ, x, y)) t = (lam + 2 * mu) * deriv (fun ξ ↦ vx (t, ξ, y)) x +
          lam * deriv (fun η ↦ vy (t, x, η)) y ∧
        deriv (fun τ ↦ sxy (τ, x, y)) t =
          mu * (deriv (fun η ↦ vx (t, x, η)) y + deriv (fun ξ ↦ vy (t, ξ, y)) x) ∧
        deriv (fun τ ↦ syy (τ, x, y)) t = lam * deriv (fun ξ ↦ vx (t, ξ, y)) x +
          (lam + 2 * mu) * deriv (fun η ↦ vy (t, x, η)) y) := rfl

/-- Characterization of `ContinuousElasticWavePDE`. -/
@[simp, grind =]
theorem continuousElasticWavePDE_iff (ρ cp cs : ℝ × ℝ → ℝ)
    (sySrc vx vy sxx sxy syy : ℝ × ℝ × ℝ → ℝ) :
    ContinuousElasticWavePDE ρ cp cs sySrc vx vy sxx sxy syy ↔
      ∀ t x y : ℝ,
        let lam := lameLambda (ρ (x, y)) (cp (x, y)) (cs (x, y))
        let mu := lameMu (ρ (x, y)) (cs (x, y))
        deriv (fun τ ↦ vx (τ, x, y)) t = (1 / ρ (x, y)) *
          (deriv (fun ξ ↦ sxx (t, ξ, y)) x + deriv (fun η ↦ sxy (t, x, η)) y) ∧
        deriv (fun τ ↦ vy (τ, x, y)) t = (1 / ρ (x, y)) *
          (deriv (fun ξ ↦ sxy (t, ξ, y)) x + deriv (fun η ↦ syy (t, x, η)) y) +
            sySrc (t, x, y) ∧
        deriv (fun τ ↦ sxx (τ, x, y)) t = (lam + 2 * mu) * deriv (fun ξ ↦ vx (t, ξ, y)) x +
          lam * deriv (fun η ↦ vy (t, x, η)) y ∧
        deriv (fun τ ↦ sxy (τ, x, y)) t =
          mu * (deriv (fun η ↦ vx (t, x, η)) y + deriv (fun ξ ↦ vy (t, ξ, y)) x) ∧
        deriv (fun τ ↦ syy (τ, x, y)) t = lam * deriv (fun ξ ↦ vx (t, ξ, y)) x +
          (lam + 2 * mu) * deriv (fun η ↦ vy (t, x, η)) y := Iff.rfl

/-- Pointwise elastic energy density `(1 / 2) * (ρ * (vx^2 + vy^2) + σᵀ C⁻¹ σ)`. -/
noncomputable def continuousElasticEnergyDensity (ρ cp cs : ℝ × ℝ → ℝ)
    (vx vy sxx sxy syy : ℝ × ℝ × ℝ → ℝ) (t x y : ℝ) : ℝ :=
  let lam := lameLambda (ρ (x, y)) (cp (x, y)) (cs (x, y))
  let mu := lameMu (ρ (x, y)) (cs (x, y))
  let sig : Fin 3 → ℝ := ![sxx (t, x, y), syy (t, x, y), sxy (t, x, y)]
  (1 / 2 : ℝ) * (ρ (x, y) * (vx (t, x, y) ^ 2 + vy (t, x, y) ^ 2) +
    dotProduct sig (elasticComplianceMatrix lam mu *ᵥ sig))

/-- Definitional expansion of `continuousElasticEnergyDensity`. -/
theorem continuousElasticEnergyDensity_def (ρ cp cs : ℝ × ℝ → ℝ)
    (vx vy sxx sxy syy : ℝ × ℝ × ℝ → ℝ) (t x y : ℝ) :
    continuousElasticEnergyDensity ρ cp cs vx vy sxx sxy syy t x y =
      (1 / 2 : ℝ) * (ρ (x, y) * (vx (t, x, y) ^ 2 + vy (t, x, y) ^ 2) +
        dotProduct ![sxx (t, x, y), syy (t, x, y), sxy (t, x, y)]
          (elasticComplianceMatrix (lameLambda (ρ (x, y)) (cp (x, y)) (cs (x, y)))
            (lameMu (ρ (x, y)) (cs (x, y))) *ᵥ
              ![sxx (t, x, y), syy (t, x, y), sxy (t, x, y)])) := rfl

/-- Sum-of-squares expansion of `continuousElasticEnergyDensity` when `0 < ρ`, `0 < cs < cp`. -/
theorem continuousElasticEnergyDensity_eq {ρ cp cs : ℝ × ℝ → ℝ}
    (hρ : ∀ p, 0 < ρ p) (hcs : ∀ p, 0 < cs p) (hcp : ∀ p, cs p < cp p)
    (vx vy sxx sxy syy : ℝ × ℝ × ℝ → ℝ) (t x y : ℝ) :
    let lam := lameLambda (ρ (x, y)) (cp (x, y)) (cs (x, y))
    let mu := lameMu (ρ (x, y)) (cs (x, y))
    continuousElasticEnergyDensity ρ cp cs vx vy sxx sxy syy t x y =
      (1 / 2 : ℝ) * (ρ (x, y) * (vx (t, x, y) ^ 2 + vy (t, x, y) ^ 2) +
        (1 / (4 * mu)) * (sxx (t, x, y) - syy (t, x, y)) ^ 2 +
        (1 / (4 * (lam + mu))) * (sxx (t, x, y) + syy (t, x, y)) ^ 2 +
        mu⁻¹ * sxy (t, x, y) ^ 2) := by
  have hmu := (lameMu_pos (hρ (x, y)) (hcs (x, y))).ne'
  have hlm := (lameLambda_add_lameMu_pos (hρ (x, y)) (hcs (x, y)).le (hcp (x, y))).ne'
  rw [continuousElasticEnergyDensity_def, dotProduct_elasticComplianceMatrix_mulVec hmu hlm]
  change (1 / 2 : ℝ) * (ρ (x, y) * (vx (t, x, y) ^ 2 + vy (t, x, y) ^ 2) +
    ((1 / (4 * lameMu (ρ (x, y)) (cs (x, y)))) * (sxx (t, x, y) - syy (t, x, y)) ^ 2 +
      (1 / (4 * (lameLambda (ρ (x, y)) (cp (x, y)) (cs (x, y)) +
        lameMu (ρ (x, y)) (cs (x, y))))) * (sxx (t, x, y) + syy (t, x, y)) ^ 2 +
      (lameMu (ρ (x, y)) (cs (x, y)))⁻¹ * sxy (t, x, y) ^ 2)) = _
  ring

/-- Nonnegativity of `continuousElasticEnergyDensity` when `0 < ρ` and `0 < cs < cp`. -/
theorem continuousElasticEnergyDensity_nonneg {ρ cp cs : ℝ × ℝ → ℝ}
    (hρ : ∀ p, 0 < ρ p) (hcs : ∀ p, 0 < cs p) (hcp : ∀ p, cs p < cp p)
    (vx vy sxx sxy syy : ℝ × ℝ × ℝ → ℝ) (t x y : ℝ) :
    0 ≤ continuousElasticEnergyDensity ρ cp cs vx vy sxx sxy syy t x y := by
  rw [continuousElasticEnergyDensity_eq hρ hcs hcp]
  have h1 := hρ (x, y); have h2 := lameMu_pos h1 (hcs (x, y))
  have h3 := lameLambda_add_lameMu_pos h1 (hcs (x, y)).le (hcp (x, y)); positivity

/-- Total 2D continuous elastic energy on `[0, Lx] × [0, Ly]` at time `t`. -/
noncomputable def continuousElasticEnergy (Lx Ly : ℝ) (ρ cp cs : ℝ × ℝ → ℝ)
    (vx vy sxx sxy syy : ℝ × ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
    continuousElasticEnergyDensity ρ cp cs vx vy sxx sxy syy t x y

/-- Definitional expansion of `continuousElasticEnergy`. -/
theorem continuousElasticEnergy_def (Lx Ly : ℝ) (ρ cp cs : ℝ × ℝ → ℝ)
    (vx vy sxx sxy syy : ℝ × ℝ × ℝ → ℝ) (t : ℝ) :
    continuousElasticEnergy Lx Ly ρ cp cs vx vy sxx sxy syy t =
      ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
        continuousElasticEnergyDensity ρ cp cs vx vy sxx sxy syy t x y := rfl

private lemma hasDerivAt_t_of_contDiff {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (t x y : ℝ) :
    HasDerivAt (fun τ ↦ f (τ, x, y)) (fderiv ℝ f (t, x, y) (1, 0, 0)) t :=
  (hf.differentiable one_ne_zero (t, x, y)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk ((hasDerivAt_const t x).prodMk (hasDerivAt_const t y)))

private lemma hasDerivAt_x_of_contDiff {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (t x y : ℝ) :
    HasDerivAt (fun ξ ↦ f (t, ξ, y)) (fderiv ℝ f (t, x, y) (0, 1, 0)) x :=
  (hf.differentiable one_ne_zero (t, x, y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)))

private lemma hasDerivAt_y_of_contDiff {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (t x y : ℝ) :
    HasDerivAt (fun η ↦ f (t, x, η)) (fderiv ℝ f (t, x, y) (0, 0, 1)) y :=
  (hf.differentiable one_ne_zero (t, x, y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)))

private lemma continuous_deriv_t {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ deriv (fun τ ↦ f (τ, p.2.1, p.2.2)) p.1) := by
  have hEq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun τ ↦ f (τ, p.2.1, p.2.2)) p.1) =
      fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ f p (1, 0, 0) :=
    funext fun ⟨t, x, y⟩ ↦ (hasDerivAt_t_of_contDiff hf t x y).deriv
  rw [hEq]; exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_deriv_x {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ deriv (fun ξ ↦ f (p.1, ξ, p.2.2)) p.2.1) := by
  have hEq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun ξ ↦ f (p.1, ξ, p.2.2)) p.2.1) =
      fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ f p (0, 1, 0) :=
    funext fun ⟨t, x, y⟩ ↦ (hasDerivAt_x_of_contDiff hf t x y).deriv
  rw [hEq]; exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_deriv_y {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ deriv (fun η ↦ f (p.1, p.2.1, η)) p.2.2) := by
  have hEq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun η ↦ f (p.1, p.2.1, η)) p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ f p (0, 0, 1) :=
    funext fun ⟨t, x, y⟩ ↦ (hasDerivAt_y_of_contDiff hf t x y).deriv
  rw [hEq]; exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma hasDerivAt_integral_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a b t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ s in a..b, f (τ, s)) (∫ s in a..b, deriv (fun τ ↦ f (τ, s)) t) t := by
  have hdrv := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    (f := fun τ s ↦ f (τ, s)) (x₀ := t) (u := Set.univ) Filter.univ_mem (a := a) (b := b)
    hf.contDiffOn).hasDerivAt
  have hEq_fd : (fun s ↦ fderiv ℝ (fun τ ↦ f (τ, s)) t) =
      fun s ↦ (fderiv ℝ f (t, s)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := funext fun s ↦
    ((hf.differentiable one_ne_zero (t, s)).hasFDerivAt.comp t
      ((hasFDerivAt_id t).prodMk (hasFDerivAt_const s t))).fderiv
  have hcont_fd : Continuous (fun s ↦ fderiv ℝ (fun τ ↦ f (τ, s)) t) := by
    rw [hEq_fd]
    exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp
      ((hf.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id))
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont_fd.intervalIntegrable a b) 1] at hdrv
  have hpt : (fun s ↦ fderiv ℝ (fun τ ↦ f (τ, s)) t 1) = fun s ↦ deriv (fun τ ↦ f (τ, s)) t := by
    ext s
    have hcomp : HasDerivAt (fun τ ↦ f (τ, s)) (fderiv ℝ f (t, s) (1, 0)) t :=
      (hf.differentiable one_ne_zero (t, s)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))
    rw [congrFun hEq_fd s]; exact hcomp.deriv.symm
  rwa [hpt] at hdrv

private lemma contDiff_energyDensity {ρ cp cs : ℝ × ℝ → ℝ}
    (hρ_cd : ContDiff ℝ 1 ρ) (hcp_cd : ContDiff ℝ 1 cp) (hcs_cd : ContDiff ℝ 1 cs)
    (hρ_pos : ∀ p, 0 < ρ p) (hcs_pos : ∀ p, 0 < cs p) (hcs_lt : ∀ p, cs p < cp p)
    {vx vy sxx sxy syy : ℝ × ℝ × ℝ → ℝ}
    (hvx_cd : ContDiff ℝ 1 vx) (hvy_cd : ContDiff ℝ 1 vy)
    (hsxx_cd : ContDiff ℝ 1 sxx) (hsyy_cd : ContDiff ℝ 1 syy) (hsxy_cd : ContDiff ℝ 1 sxy) :
    ContDiff ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦
      continuousElasticEnergyDensity ρ cp cs vx vy sxx sxy syy p.1.1 p.1.2 p.2) := by
  have hmap : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, p.1.2, p.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have hxy : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.2, p.2)) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have hρ := hρ_cd.comp hxy
  have hmu : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ lameMu (ρ (p.1.2, p.2)) (cs (p.1.2, p.2))) :=
    by simpa [lameMu_def] using hρ.mul ((hcs_cd.comp hxy).pow 2)
  have hlam : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦
      lameLambda (ρ (p.1.2, p.2)) (cp (p.1.2, p.2)) (cs (p.1.2, p.2))) := by
    simpa [lameLambda_def] using
      hρ.mul (((hcp_cd.comp hxy).pow 2).sub (contDiff_const.mul ((hcs_cd.comp hxy).pow 2)))
  have hmu_ne : ∀ p : (ℝ × ℝ) × ℝ, lameMu (ρ (p.1.2, p.2)) (cs (p.1.2, p.2)) ≠ 0 := fun p ↦
    (lameMu_pos (hρ_pos (p.1.2, p.2)) (hcs_pos (p.1.2, p.2))).ne'
  have hlm_ne : ∀ p : (ℝ × ℝ) × ℝ, lameLambda (ρ (p.1.2, p.2)) (cp (p.1.2, p.2)) (cs (p.1.2, p.2)) +
      lameMu (ρ (p.1.2, p.2)) (cs (p.1.2, p.2)) ≠ 0 := fun p ↦
    (lameLambda_add_lameMu_pos (hρ_pos (p.1.2, p.2)) (hcs_pos (p.1.2, p.2)).le
      (hcs_lt (p.1.2, p.2))).ne'
  have hEq : (fun p : (ℝ × ℝ) × ℝ ↦
        continuousElasticEnergyDensity ρ cp cs vx vy sxx sxy syy p.1.1 p.1.2 p.2) =
      (fun p : (ℝ × ℝ) × ℝ ↦ (1 / 2 : ℝ) * (ρ (p.1.2, p.2) *
          (vx (p.1.1, p.1.2, p.2) ^ 2 + vy (p.1.1, p.1.2, p.2) ^ 2) +
        (1 / (4 * lameMu (ρ (p.1.2, p.2)) (cs (p.1.2, p.2)))) *
          (sxx (p.1.1, p.1.2, p.2) - syy (p.1.1, p.1.2, p.2)) ^ 2 +
        (1 / (4 * (lameLambda (ρ (p.1.2, p.2)) (cp (p.1.2, p.2)) (cs (p.1.2, p.2)) +
          lameMu (ρ (p.1.2, p.2)) (cs (p.1.2, p.2))))) *
          (sxx (p.1.1, p.1.2, p.2) + syy (p.1.1, p.1.2, p.2)) ^ 2 +
        (lameMu (ρ (p.1.2, p.2)) (cs (p.1.2, p.2)))⁻¹ * sxy (p.1.1, p.1.2, p.2) ^ 2)) := by
    ext p; exact continuousElasticEnergyDensity_eq hρ_pos hcs_pos hcs_lt vx vy sxx sxy syy _ _ _
  rw [hEq]
  refine contDiff_const.mul ((((hρ.mul (((hvx_cd.comp hmap).pow 2).add
    ((hvy_cd.comp hmap).pow 2))).add ?_).add ?_).add ?_)
  · exact (contDiff_const.div (contDiff_const.mul hmu) (fun p ↦ mul_ne_zero (by norm_num)
      (hmu_ne p))).mul (((hsxx_cd.comp hmap).sub (hsyy_cd.comp hmap)).pow 2)
  · exact (contDiff_const.div (contDiff_const.mul (hlam.add hmu)) (fun p ↦
      mul_ne_zero (by norm_num) (hlm_ne p))).mul (((hsxx_cd.comp hmap).add
      (hsyy_cd.comp hmap)).pow 2)
  · exact (hmu.inv hmu_ne).mul ((hsxy_cd.comp hmap).pow 2)

private lemma hasDerivAt_energyDensity_t {ρ cp cs : ℝ × ℝ → ℝ}
    (hρ_pos : ∀ p, 0 < ρ p) (hcs_pos : ∀ p, 0 < cs p) (hcs_lt : ∀ p, cs p < cp p)
    {sySrc vx vy sxx sxy syy : ℝ × ℝ × ℝ → ℝ}
    (hvx_cd : ContDiff ℝ 1 vx) (hvy_cd : ContDiff ℝ 1 vy)
    (hsxx_cd : ContDiff ℝ 1 sxx) (hsxy_cd : ContDiff ℝ 1 sxy) (hsyy_cd : ContDiff ℝ 1 syy)
    (hpde : ContinuousElasticWavePDE ρ cp cs sySrc vx vy sxx sxy syy) (t x y : ℝ) :
    let Fx := fun τ ξ η ↦ vx (τ, ξ, η) * sxx (τ, ξ, η) + vy (τ, ξ, η) * sxy (τ, ξ, η)
    let Fy := fun τ ξ η ↦ vx (τ, ξ, η) * sxy (τ, ξ, η) + vy (τ, ξ, η) * syy (τ, ξ, η)
    HasDerivAt (fun τ ↦ continuousElasticEnergyDensity ρ cp cs vx vy sxx sxy syy τ x y)
      (deriv (fun ξ ↦ Fx t ξ y) x + deriv (fun η ↦ Fy t x η) y +
        ρ (x, y) * vy (t, x, y) * sySrc (t, x, y)) t := by
  intro Fx Fy
  have hdt (f : ℝ × ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
      HasDerivAt (fun τ ↦ f (τ, x, y)) (deriv (fun τ ↦ f (τ, x, y)) t) t := by
    have hd := hasDerivAt_t_of_contDiff hf t x y; rwa [← hd.deriv] at hd
  have hdvx := hdt vx hvx_cd; have hdvy := hdt vy hvy_cd
  have hdsxx := hdt sxx hsxx_cd; have hdsxy := hdt sxy hsxy_cd; have hdsyy := hdt syy hsyy_cd
  set lam := lameLambda (ρ (x, y)) (cp (x, y)) (cs (x, y))
  set mu := lameMu (ρ (x, y)) (cs (x, y))
  have htot := ((((((hdvx.pow 2).add (hdvy.pow 2)).const_mul (ρ (x, y))).add
      (((hdsxx.sub hdsyy).pow 2).const_mul (1 / (4 * mu)))).add
      (((hdsxx.add hdsyy).pow 2).const_mul (1 / (4 * (lam + mu))))).add
      ((hdsxy.pow 2).const_mul mu⁻¹)).const_mul (1 / 2 : ℝ)
  have hFun : (fun y_1 ↦ (1 / 2 : ℝ) *
        ((((fun y_2 ↦ ρ (x, y) * ((fun τ ↦ vx (τ, x, y)) ^ 2 + (fun τ ↦ vy (τ, x, y)) ^ 2) y_2) +
          fun y_2 ↦ 1 / (4 * mu) * (((fun τ ↦ sxx (τ, x, y)) - fun τ ↦ syy (τ, x, y)) ^ 2) y_2) +
          fun y_2 ↦ 1 / (4 * (lam + mu)) *
            (((fun τ ↦ sxx (τ, x, y)) + fun τ ↦ syy (τ, x, y)) ^ 2) y_2) +
          fun y_2 ↦ mu⁻¹ * ((fun τ ↦ sxy (τ, x, y)) ^ 2) y_2) y_1) =
      (fun τ ↦ continuousElasticEnergyDensity ρ cp cs vx vy sxx sxy syy τ x y) :=
    funext fun τ ↦ (continuousElasticEnergyDensity_eq hρ_pos hcs_pos hcs_lt
      vx vy sxx sxy syy τ x y).symm
  have hx_vx := hasDerivAt_x_of_contDiff hvx_cd t x y
  have hx_vy := hasDerivAt_x_of_contDiff hvy_cd t x y
  have hx_sxx := hasDerivAt_x_of_contDiff hsxx_cd t x y
  have hx_sxy := hasDerivAt_x_of_contDiff hsxy_cd t x y
  have hy_vx := hasDerivAt_y_of_contDiff hvx_cd t x y
  have hy_vy := hasDerivAt_y_of_contDiff hvy_cd t x y
  have hy_sxy := hasDerivAt_y_of_contDiff hsxy_cd t x y
  have hy_syy := hasDerivAt_y_of_contDiff hsyy_cd t x y
  have hFx_deriv : deriv (fun ξ ↦ Fx t ξ y) x =
      deriv (fun ξ ↦ vx (t, ξ, y)) x * sxx (t, x, y) +
        vx (t, x, y) * deriv (fun ξ ↦ sxx (t, ξ, y)) x +
      (deriv (fun ξ ↦ vy (t, ξ, y)) x * sxy (t, x, y) +
        vy (t, x, y) * deriv (fun ξ ↦ sxy (t, ξ, y)) x) :=
    (((hx_vx.mul hx_sxx).add (hx_vy.mul hx_sxy)).deriv).trans (by
      rw [hx_vx.deriv, hx_vy.deriv, hx_sxx.deriv, hx_sxy.deriv])
  have hFy_deriv : deriv (fun η ↦ Fy t x η) y =
      deriv (fun η ↦ vx (t, x, η)) y * sxy (t, x, y) +
        vx (t, x, y) * deriv (fun η ↦ sxy (t, x, η)) y +
      (deriv (fun η ↦ vy (t, x, η)) y * syy (t, x, y) +
        vy (t, x, y) * deriv (fun η ↦ syy (t, x, η)) y) :=
    (((hy_vx.mul hy_sxy).add (hy_vy.mul hy_syy)).deriv).trans (by
      rw [hy_vx.deriv, hy_vy.deriv, hy_sxy.deriv, hy_syy.deriv])
  rcases hpde t x y with ⟨h1, h2, h3, h4, h5⟩
  have hρ_ne : ρ (x, y) ≠ 0 := (hρ_pos (x, y)).ne'
  have hmu_ne : mu ≠ 0 := (lameMu_pos (hρ_pos (x, y)) (hcs_pos (x, y))).ne'
  have hlm_ne : lam + mu ≠ 0 :=
    (lameLambda_add_lameMu_pos (hρ_pos (x, y)) (hcs_pos (x, y)).le (hcs_lt (x, y))).ne'
  rw [hFun] at htot; refine htot.congr_deriv ?_; change _ at h3 h4 h5
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.sub_apply, Pi.add_apply]
  rw [h1, h2, h3, h4, h5, hFx_deriv, hFy_deriv]; field_simp; ring

/-- Nonnegativity of `continuousElasticEnergy` when `0 ≤ Lx`, `0 ≤ Ly`, `0 < ρ`, and
`0 < cs < cp`. -/
theorem continuousElasticEnergy_nonneg {Lx Ly : ℝ} (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    {ρ cp cs : ℝ × ℝ → ℝ} (hρ : ∀ p, 0 < ρ p) (hcs : ∀ p, 0 < cs p) (hcp : ∀ p, cs p < cp p)
    (vx vy sxx sxy syy : ℝ × ℝ × ℝ → ℝ) (t : ℝ) :
    0 ≤ continuousElasticEnergy Lx Ly ρ cp cs vx vy sxx sxy syy t := by
  rw [continuousElasticEnergy_def]
  exact intervalIntegral.integral_nonneg hLx fun x _ ↦ intervalIntegral.integral_nonneg hLy
    fun y _ ↦ continuousElasticEnergyDensity_nonneg hρ hcs hcp vx vy sxx sxy syy t x y

private lemma integral_deriv_eq_zero_of_eq {g : ℝ → ℝ} {b : ℝ}
    (hd : ∀ s, HasDerivAt g (deriv g s) s)
    (hint : IntervalIntegrable (deriv g) MeasureTheory.volume 0 b)
    (heq : g b = g 0) : (∫ s in (0 : ℝ)..b, deriv g s) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hint, heq, sub_self]

/-- Exact time-derivative formula for `continuousElasticEnergy` for `C¹` solutions on
`[0, Lx] × [0, Ly]` that are `Lx`-periodic in `x` with vanishing vertical energy flux at
`y = 0, Ly`. -/
theorem hasDerivAt_continuousElasticEnergy
    {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) {ρ cp cs : ℝ × ℝ → ℝ}
    (hρ_cd : ContDiff ℝ 1 ρ) (hcp_cd : ContDiff ℝ 1 cp) (hcs_cd : ContDiff ℝ 1 cs)
    (hρ_pos : ∀ p, 0 < ρ p) (hcs_pos : ∀ p, 0 < cs p) (hcs_lt : ∀ p, cs p < cp p)
    {sySrc vx vy sxx sxy syy : ℝ × ℝ × ℝ → ℝ}
    (hvx_cd : ContDiff ℝ 1 vx) (hvy_cd : ContDiff ℝ 1 vy)
    (hsxx_cd : ContDiff ℝ 1 sxx) (hsxy_cd : ContDiff ℝ 1 sxy) (hsyy_cd : ContDiff ℝ 1 syy)
    (hpde : ContinuousElasticWavePDE ρ cp cs sySrc vx vy sxx sxy syy)
    (hper_vx : ∀ t x y, vx (t, x + Lx, y) = vx (t, x, y))
    (hper_vy : ∀ t x y, vy (t, x + Lx, y) = vy (t, x, y))
    (hper_sxx : ∀ t x y, sxx (t, x + Lx, y) = sxx (t, x, y))
    (hper_sxy : ∀ t x y, sxy (t, x + Lx, y) = sxy (t, x, y))
    (hbc0 : ∀ t x, (sxy (t, x, 0) = 0 ∧ syy (t, x, 0) = 0) ∨
      (vx (t, x, 0) = 0 ∧ vy (t, x, 0) = 0))
    (hbcL : ∀ t x, (sxy (t, x, Ly) = 0 ∧ syy (t, x, Ly) = 0) ∨
      (vx (t, x, Ly) = 0 ∧ vy (t, x, Ly) = 0)) (t : ℝ) :
    HasDerivAt (continuousElasticEnergy Lx Ly ρ cp cs vx vy sxx sxy syy)
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ρ (x, y) * vy (t, x, y) * sySrc (t, x, y)) t := by
  have he_cd := contDiff_energyDensity hρ_cd hcp_cd hcs_cd hρ_pos hcs_pos hcs_lt
    hvx_cd hvy_cd hsxx_cd hsyy_cd hsxy_cd
  have he_xy_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..Ly,
      continuousElasticEnergyDensity ρ cp cs vx vy sxx sxy syy p.1 p.2 y) :=
    he_cd.parametric_intervalIntegral (μ := MeasureTheory.volume)
  have hd_outer := hasDerivAt_integral_of_contDiff he_xy_cd 0 Lx t
  have hinner_deriv : ∀ x : ℝ, deriv (fun τ ↦ ∫ y in (0 : ℝ)..Ly,
        continuousElasticEnergyDensity ρ cp cs vx vy sxx sxy syy τ x y) t =
      ∫ y in (0 : ℝ)..Ly,
        deriv (fun τ ↦ continuousElasticEnergyDensity ρ cp cs vx vy sxx sxy syy τ x y) t :=
    fun x ↦ (hasDerivAt_integral_of_contDiff
      (he_cd.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)) 0 Ly t).deriv
  simp_rw [hinner_deriv] at hd_outer
  set Fx : ℝ → ℝ → ℝ → ℝ := fun τ ξ η ↦ vx (τ, ξ, η) * sxx (τ, ξ, η) +
    vy (τ, ξ, η) * sxy (τ, ξ, η)
  set Fy : ℝ → ℝ → ℝ → ℝ := fun τ ξ η ↦ vx (τ, ξ, η) * sxy (τ, ξ, η) +
    vy (τ, ξ, η) * syy (τ, ξ, η)
  have hFx_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ Fx p.1 p.2.1 p.2.2) :=
    (hvx_cd.mul hsxx_cd).add (hvy_cd.mul hsxy_cd)
  have hFy_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ Fy p.1 p.2.1 p.2.2) :=
    (hvx_cd.mul hsxy_cd).add (hvy_cd.mul hsyy_cd)
  have hFx_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ Fx t ξ p.2) p.1) :=
    (continuous_deriv_x hFx_cd).comp (continuous_const.prodMk continuous_id)
  have hFy_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun η ↦ Fy t p.1 η) p.2) :=
    (continuous_deriv_y hFy_cd).comp (continuous_const.prodMk continuous_id)
  have het_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦
      continuousElasticEnergyDensity ρ cp cs vx vy sxx sxy syy p.1 p.2.1 p.2.2) :=
    he_cd.comp ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))
  have het_cont : Continuous (fun p : ℝ × ℝ ↦
      deriv (fun τ ↦ continuousElasticEnergyDensity ρ cp cs vx vy sxx sxy syy τ p.1 p.2) t) :=
    (continuous_deriv_t het_cd).comp (continuous_const.prodMk continuous_id)
  have hsrc_cont : Continuous (fun p : ℝ × ℝ ↦ ρ p * vy (t, p.1, p.2) * sySrc (t, p.1, p.2)) := by
    have hEq : (fun p : ℝ × ℝ ↦ ρ p * vy (t, p.1, p.2) * sySrc (t, p.1, p.2)) =
        fun p : ℝ × ℝ ↦
          deriv (fun τ ↦ continuousElasticEnergyDensity ρ cp cs vx vy sxx sxy syy τ p.1 p.2) t -
            deriv (fun ξ ↦ Fx t ξ p.2) p.1 - deriv (fun η ↦ Fy t p.1 η) p.2 := by
      ext ⟨x, y⟩; linarith [(hasDerivAt_energyDensity_t hρ_pos hcs_pos hcs_lt hvx_cd hvy_cd
        hsxx_cd hsxy_cd hsyy_cd hpde t x y).deriv]
    rw [hEq]; exact (het_cont.sub hFx_cont).sub hFy_cont
  have hI_Fy_zero : ∀ x : ℝ, (∫ y in (0 : ℝ)..Ly, deriv (fun η ↦ Fy t x η) y) = 0 := fun x ↦ by
    have h0 : Fy t x 0 = 0 := by rcases hbc0 t x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [Fy, h1, h2]
    have hL : Fy t x Ly = 0 := by rcases hbcL t x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [Fy, h1, h2]
    exact integral_deriv_eq_zero_of_eq
      (fun η ↦ by have hd := hasDerivAt_y_of_contDiff hFy_cd t x η; rwa [← hd.deriv] at hd)
      ((hFy_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
        (μ := MeasureTheory.volume) 0 Ly) (hL.trans h0.symm)
  have hI_Fx_zero : ∀ y : ℝ, (∫ x in (0 : ℝ)..Lx, deriv (fun ξ ↦ Fx t ξ y) x) = 0 := fun y ↦ by
    have hLx0 : Fx t Lx y = Fx t 0 y := by
      have h1 := hper_vx t 0 y; have h2 := hper_sxx t 0 y
      have h3 := hper_vy t 0 y; have h4 := hper_sxy t 0 y
      simp only [zero_add] at h1 h2 h3 h4; simp only [Fx, h1, h2, h3, h4]
    exact integral_deriv_eq_zero_of_eq
      (fun ξ ↦ by have hd := hasDerivAt_x_of_contDiff hFx_cd t ξ y; rwa [← hd.deriv] at hd)
      ((hFx_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable
        (μ := MeasureTheory.volume) 0 Lx) hLx0
  have hI_Fx_int : (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, deriv (fun ξ ↦ Fx t ξ y) x) = 0 := by
    have hIntOn : MeasureTheory.IntegrableOn
        (Function.uncurry fun x y ↦ deriv (fun ξ ↦ Fx t ξ y) x)
        (Set.uIoc 0 Lx ×ˢ Set.uIoc 0 Ly) := by
      rw [Set.uIoc_of_le hLx.le, Set.uIoc_of_le hLy.le]
      exact (hFx_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hIntOn]
    simp_rw [hI_Fx_zero, intervalIntegral.integral_zero]
  have hRHS_eq : (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
        deriv (fun τ ↦ continuousElasticEnergyDensity ρ cp cs vx vy sxx sxy syy τ x y) t) =
      ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ρ (x, y) * vy (t, x, y) * sySrc (t, x, y) := by
    have hcongr_x : ∀ x : ℝ, (∫ y in (0 : ℝ)..Ly,
          deriv (fun τ ↦ continuousElasticEnergyDensity ρ cp cs vx vy sxx sxy syy τ x y) t) =
        (∫ y in (0 : ℝ)..Ly, deriv (fun ξ ↦ Fx t ξ y) x) +
          ∫ y in (0 : ℝ)..Ly, ρ (x, y) * vy (t, x, y) * sySrc (t, x, y) := fun x ↦ by
      have hpt : (fun y ↦ deriv (fun τ ↦
            continuousElasticEnergyDensity ρ cp cs vx vy sxx sxy syy τ x y) t) =
          fun y ↦ (deriv (fun ξ ↦ Fx t ξ y) x + deriv (fun η ↦ Fy t x η) y) +
            ρ (x, y) * vy (t, x, y) * sySrc (t, x, y) := funext fun y ↦
        (hasDerivAt_energyDensity_t hρ_pos hcs_pos hcs_lt hvx_cd hvy_cd hsxx_cd
          hsxy_cd hsyy_cd hpde t x y).deriv
      have hiFx : IntervalIntegrable (fun y ↦ deriv (fun ξ ↦ Fx t ξ y) x)
          MeasureTheory.volume 0 Ly :=
        (hFx_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 Ly
      have hiFy : IntervalIntegrable (fun y ↦ deriv (fun η ↦ Fy t x η) y)
          MeasureTheory.volume 0 Ly :=
        (hFy_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 Ly
      have hisrc : IntervalIntegrable (fun y ↦ ρ (x, y) * vy (t, x, y) * sySrc (t, x, y))
          MeasureTheory.volume 0 Ly :=
        (hsrc_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 Ly
      rw [hpt, intervalIntegral.integral_add (hiFx.add hiFy) hisrc,
        intervalIntegral.integral_add hiFx hiFy, hI_Fy_zero x, add_zero]
    simp_rw [hcongr_x]
    rw [intervalIntegral.integral_add
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := MeasureTheory.volume) hFx_cont 0 Ly).intervalIntegrable 0 Lx)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := MeasureTheory.volume) hsrc_cont 0 Ly).intervalIntegrable 0 Lx),
      hI_Fx_int, zero_add]
  rwa [hRHS_eq] at hd_outer

/-- Exact energy conservation for unforced (`sySrc = 0`) continuous 2D elastic waves with
`Lx`-periodicity in `x` and free-surface zero traction (`sxy = 0, syy = 0`) at `y = 0, Ly`. -/
theorem continuousElasticEnergy_conserved_of_freeSurface
    {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) {ρ cp cs : ℝ × ℝ → ℝ}
    (hρ_cd : ContDiff ℝ 1 ρ) (hcp_cd : ContDiff ℝ 1 cp) (hcs_cd : ContDiff ℝ 1 cs)
    (hρ_pos : ∀ p, 0 < ρ p) (hcs_pos : ∀ p, 0 < cs p) (hcs_lt : ∀ p, cs p < cp p)
    {vx vy sxx sxy syy : ℝ × ℝ × ℝ → ℝ}
    (hvx_cd : ContDiff ℝ 1 vx) (hvy_cd : ContDiff ℝ 1 vy)
    (hsxx_cd : ContDiff ℝ 1 sxx) (hsxy_cd : ContDiff ℝ 1 sxy) (hsyy_cd : ContDiff ℝ 1 syy)
    (hpde : ContinuousElasticWavePDE ρ cp cs (fun _ ↦ 0) vx vy sxx sxy syy)
    (hper_vx : ∀ t x y, vx (t, x + Lx, y) = vx (t, x, y))
    (hper_vy : ∀ t x y, vy (t, x + Lx, y) = vy (t, x, y))
    (hper_sxx : ∀ t x y, sxx (t, x + Lx, y) = sxx (t, x, y))
    (hper_sxy : ∀ t x y, sxy (t, x + Lx, y) = sxy (t, x, y))
    (hbc0 : ∀ t x, sxy (t, x, 0) = 0 ∧ syy (t, x, 0) = 0)
    (hbcL : ∀ t x, sxy (t, x, Ly) = 0 ∧ syy (t, x, Ly) = 0) (t : ℝ) :
    continuousElasticEnergy Lx Ly ρ cp cs vx vy sxx sxy syy t =
      continuousElasticEnergy Lx Ly ρ cp cs vx vy sxx sxy syy 0 := by
  have hd (τ : ℝ) := hasDerivAt_continuousElasticEnergy hLx hLy hρ_cd hcp_cd hcs_cd hρ_pos
    hcs_pos hcs_lt hvx_cd hvy_cd hsxx_cd hsxy_cd hsyy_cd hpde hper_vx hper_vy hper_sxx hper_sxy
    (fun τ x ↦ Or.inl (hbc0 τ x)) (fun τ x ↦ Or.inl (hbcL τ x)) τ
  exact is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt)
    (fun τ ↦ by simpa using (hd τ).deriv) t 0

/-- Concrete 2D standing shear-wave witness on `[0, 2π] × [0, π]` with `vx = cos t * cos y`,
`sxy = -sin t * sin y`, `vy = sxx = syy = 0`, `ρ = 1`, `cp = 2`, `cs = 1`. -/
theorem continuousElasticWave_freeSurface_witness (t : ℝ) :
    let Lx : ℝ := 2 * Real.pi; let Ly : ℝ := Real.pi
    let ρ : ℝ × ℝ → ℝ := fun _ ↦ 1; let cp : ℝ × ℝ → ℝ := fun _ ↦ 2; let cs : ℝ × ℝ → ℝ := fun _ ↦ 1
    let vx : ℝ × ℝ × ℝ → ℝ := fun p ↦ Real.cos p.1 * Real.cos p.2.2
    let vy : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 0; let sxx : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 0
    let sxy : ℝ × ℝ × ℝ → ℝ := fun p ↦ -Real.sin p.1 * Real.sin p.2.2
    let syy : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 0
    ContinuousElasticWavePDE ρ cp cs (fun _ ↦ 0) vx vy sxx sxy syy ∧
      continuousElasticEnergy Lx Ly ρ cp cs vx vy sxx sxy syy t = Real.pi ^ 2 / 2 ∧
      0 < continuousElasticEnergy Lx Ly ρ cp cs vx vy sxx sxy syy t := by
  intro Lx Ly ρ cp cs vx vy sxx sxy syy
  have hpde : ContinuousElasticWavePDE ρ cp cs (fun _ ↦ 0) vx vy sxx sxy syy := by
    intro τ x y
    have hmu : lameMu (ρ (x, y)) (cs (x, y)) = 1 := by simp [lameMu_def, ρ, cs]
    have hdvx_t : HasDerivAt (fun τ' ↦ vx (τ', x, y)) (-Real.sin τ * Real.cos y) τ := by
      simpa [vx] using (Real.hasDerivAt_cos τ).mul_const (Real.cos y)
    have hdsxy_y : HasDerivAt (fun η ↦ sxy (τ, x, η)) (-Real.sin τ * Real.cos y) y := by
      simpa [sxy] using (Real.hasDerivAt_sin y).const_mul (-Real.sin τ)
    have hdsxy_t : HasDerivAt (fun τ' ↦ sxy (τ', x, y)) (-Real.cos τ * Real.sin y) τ := by
      simpa [sxy] using ((Real.hasDerivAt_sin τ).neg).mul_const (Real.sin y)
    have hdvx_y : HasDerivAt (fun η ↦ vx (τ, x, η)) (-Real.cos τ * Real.sin y) y := by
      simpa [vx, mul_neg, neg_mul] using (Real.hasDerivAt_cos y).const_mul (Real.cos τ)
    refine ⟨by simp [hdvx_t.deriv, hdsxy_y.deriv, sxx, ρ], by simp [vy, sxy, syy],
      by simp [vx, vy, sxx], by simp [hdsxy_t.deriv, hdvx_y.deriv, vy, hmu],
      by simp [vx, vy, syy]⟩
  have hcons := continuousElasticEnergy_conserved_of_freeSurface (by positivity : 0 < Lx)
    Real.pi_pos contDiff_const contDiff_const contDiff_const (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    ((Real.contDiff_cos.comp contDiff_fst).mul
      (Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd)))
    contDiff_const contDiff_const
    (((Real.contDiff_sin.comp contDiff_fst).neg).mul
      (Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)))
    contDiff_const hpde (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun τ x ↦ ⟨by simp, rfl⟩) (fun τ x ↦ ⟨by simp, rfl⟩) t
  have hE0 : continuousElasticEnergy Lx Ly ρ cp cs vx vy sxx sxy syy 0 = Real.pi ^ 2 / 2 := by
    rw [continuousElasticEnergy_def]
    have hden : ∀ x y : ℝ, continuousElasticEnergyDensity ρ cp cs vx vy sxx sxy syy 0 x y =
        (1 / 2 : ℝ) * Real.cos y ^ 2 := fun x y ↦ by
      rw [continuousElasticEnergyDensity_eq (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
        (fun _ ↦ by norm_num)]; simp [ρ, vx, vy, sxx, sxy, syy]
    dsimp only [Lx, Ly]
    simp_rw [hden, intervalIntegral.integral_const_mul, integral_cos_sq, Real.sin_zero, Real.sin_pi]
    simp; ring
  have hEt := hcons.trans hE0; exact ⟨hpde, hEt, hEt ▸ by positivity⟩

end ContinuousPDE

end Papers.arxiv_2310_00236
