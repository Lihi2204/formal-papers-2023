module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian-Qian Zhou, Han Zhao, Ze-Chun Hu,
   Renming Song, "Some new results on Gaussian product inequalities", arXiv:2308.13740,
   https://arxiv.org/abs/2308.13740, DOI: https://doi.org/10.1016/j.jmaa.2023.127907. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.GaussianProductBivariate
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2308_13740.BlockMatrix
public import TauCeti.Probability.Moments.Covariance
import PaperLib.Probability.Moments.GaussianProductFrenkel
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2308_13740.GaussianRegularization
import Papers.arxiv_2308_13740.GaussianTilt
import Papers.arxiv_2308_13740.PropositionOneFive
import Papers.arxiv_2308_13740.PropositionOneSix
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Trivariate Two-Negative-Exponent Gaussian Product Inequality: Proposition 1.7 (`arXiv:2308.13740`)

This module formalizes Proposition 1.7 (`th-5`, eq. `(1.15)`) of Qian-Qian Zhou, Han Zhao,
Ze-Chun Hu, and Renming Song, *Some new results on Gaussian product inequalities*
(`main.tex`, `arXiv:2308.13740`), together with the joint
intended-domain non-vacuity witness instantiating Propositions 1.5, 1.6, and 1.7 on correlated
positive-definite multivariate Gaussian vectors:

* `Papers.arxiv_2308_13740.prop17Cov`, `prop17Cov_def`, `prop17Cov_det`: the unit-diagonal
  symmetric `3 × 3` correlation matrix with off-diagonal entries `(a, b, c)` and its determinant
  formula.
* `Papers.arxiv_2308_13740.prop17_quadForm_eq`, `prop17_quadForm_le_g`, `prop17_g_le_sup`,
  `prop17_tilt_var_ge`: algebraic and two-variable optimization bounds yielding the sharp
  tilted third-coordinate variance bound `det(Σ) / (1 - a²) ≤ Var(Y₃)`.
* `Papers.arxiv_2308_13740.proposition_1_7_repaired`: sharp two-sided trivariate inequality
  with the repaired exponent `α₃ / 2` on `det(Σ) / (1 - a²)` and `|a| < 1`.
* `Papers.arxiv_2308_13740.proposition_1_7_of_le_two`: specialization recovering the printed
  factor `det(Σ) / (1 - a²)` whenever `0 < α₃ ≤ 2`.
* `Papers.arxiv_2308_13740.nonvacuity_low_dim_propositions`: concrete non-vacuity witness for
  Propositions 1.5, 1.6, and 1.7.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Real RealInnerProductSpace Matrix

namespace Papers.arxiv_2308_13740

/-! ### Section 1: Proposition 1.7 (`th-5`, eq. `(1.15)`) -/

/-- Unit-diagonal symmetric `3 × 3` correlation matrix with off-diagonal entries `(a, b, c)` of
Proposition 1.7. -/
def prop17Cov (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, a, b], ![a, 1, c], ![b, c, 1]]

/-- Definitional unfolding of `prop17Cov`. -/
theorem prop17Cov_def (a b c : ℝ) :
    prop17Cov a b c = Matrix.of ![![1, a, b], ![a, 1, c], ![b, c, 1]] := rfl

/-- Exact determinant formula `det(prop17Cov a b c) = 1 - a² - b² - c² + 2abc`. -/
theorem prop17Cov_det (a b c : ℝ) :
    (prop17Cov a b c).det = 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c := by
  rw [prop17Cov, Matrix.det_fin_three]; simp; ring

private lemma eq_zero_of_sq_add_mul_sq_le_zero {a x y : ℝ} (ha : 0 < 1 - a ^ 2)
    (h : (x + a * y) ^ 2 + (1 - a ^ 2) * y ^ 2 ≤ 0) : x = 0 ∧ y = 0 := by
  have hy0 : (1 - a ^ 2) * y ^ 2 = 0 := by
    nlinarith [sq_nonneg (x + a * y), mul_nonneg ha.le (sq_nonneg y)]
  have hy : y = 0 := (mul_eq_zero.mp hy0).elim (fun h0 ↦ absurd h0 ha.ne') sq_eq_zero_iff.mp
  rw [hy, mul_zero, add_zero] at h
  exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x]), hy⟩

private lemma prop17Cov_submatrix_posDef {a b c : ℝ} (ha : |a| < 1) :
    ((prop17Cov a b c).submatrix Fin.castSucc Fin.castSucc).PosDef := by
  have ha2 : 0 < 1 - a ^ 2 := by
    have : a ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
    linarith
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [prop17Cov], fun x hx ↦ ?_⟩
  rw [show star x ⬝ᵥ (((prop17Cov a b c).submatrix Fin.castSucc Fin.castSucc) *ᵥ x) =
      (x 0 + a * x 1) ^ 2 + (1 - a ^ 2) * (x 1) ^ 2 by
    simp [prop17Cov, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
  by_contra hle; push Not at hle
  obtain ⟨hx0, hx1⟩ := eq_zero_of_sq_add_mul_sq_le_zero ha2 hle
  exact hx (by ext i; fin_cases i <;> assumption)

private lemma prop17Cov_posDef_of_abs_lt_one_of_det_pos {a b c : ℝ}
    (ha : |a| < 1) (hdet : 0 < (prop17Cov a b c).det) : (prop17Cov a b c).PosDef := by
  have ha2 : 0 < 1 - a ^ 2 := by
    have : a ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
    linarith
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [prop17Cov], fun x hx ↦ ?_⟩
  rw [show star x ⬝ᵥ (prop17Cov a b c *ᵥ x) = (x 0 + a * x 1 + b * x 2) ^ 2 +
      (1 - a ^ 2) * (x 1 + (c - a * b) / (1 - a ^ 2) * x 2) ^ 2 +
      ((prop17Cov a b c).det / (1 - a ^ 2)) * (x 2) ^ 2 by
    rw [prop17Cov_det]; simp [prop17Cov, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    field_simp [ha2.ne']; ring]
  have hcoeff : 0 < (prop17Cov a b c).det / (1 - a ^ 2) := div_pos hdet ha2
  by_contra hle; push Not at hle
  have hx2 : x 2 = 0 := by
    have h0 : ((prop17Cov a b c).det / (1 - a ^ 2)) * (x 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 + a * x 1 + b * x 2),
        mul_nonneg ha2.le (sq_nonneg (x 1 + (c - a * b) / (1 - a ^ 2) * x 2)),
        mul_nonneg hcoeff.le (sq_nonneg (x 2))]
    exact (mul_eq_zero.mp h0).elim (fun hc ↦ absurd hc hcoeff.ne') sq_eq_zero_iff.mp
  obtain ⟨hx0, hx1⟩ := eq_zero_of_sq_add_mul_sq_le_zero ha2
    (show (x 0 + a * x 1) ^ 2 + (1 - a ^ 2) * (x 1) ^ 2 ≤ 0 by simpa [hx2] using hle)
  exact hx (by ext i; fin_cases i <;> assumption)

private lemma prop17Cov_minor_pos {a b c : ℝ} (hS : (prop17Cov a b c).PosDef) :
    0 < 1 - a ^ 2 ∧ 0 < 1 - b ^ 2 ∧ 0 < 1 - c ^ 2 := by
  have h01 : 0 < ((prop17Cov a b c).submatrix (![0, 1] : Fin 2 → Fin 3) ![0, 1]).det :=
    (hS.submatrix (by intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢)).det_pos
  have h02 : 0 < ((prop17Cov a b c).submatrix (![0, 2] : Fin 2 → Fin 3) ![0, 2]).det :=
    (hS.submatrix (by intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢)).det_pos
  have h12 : 0 < ((prop17Cov a b c).submatrix (![1, 2] : Fin 2 → Fin 3) ![1, 2]).det :=
    (hS.submatrix (by intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢)).det_pos
  rw [Matrix.det_fin_two] at h01 h02 h12
  simp [prop17Cov] at h01 h02 h12
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma prop17_denom_pos {a b c u v : ℝ} (hS : (prop17Cov a b c).PosDef)
    (hu : 0 < u) (hv : 0 < v) :
    0 < 1 + 2 * (1 - b ^ 2) * u + 2 * (1 - c ^ 2) * v +
      4 * (prop17Cov a b c).det * u * v := by
  obtain ⟨_, hb2, hc2⟩ := prop17Cov_minor_pos hS
  have hdet := hS.det_pos
  have h1 : 0 < 2 * (1 - b ^ 2) * u := by positivity
  have h2 : 0 < 2 * (1 - c ^ 2) * v := by positivity
  have h3 : 0 < 4 * (prop17Cov a b c).det * u * v := by positivity
  linarith

/-- Exact rational expression for the quadratic form `tᵀ M⁻¹ t` in the proof of Proposition 1.7
(`main.tex:666-694`). -/
theorem prop17_quadForm_eq {a b c u v : ℝ} (hS : (prop17Cov a b c).PosDef)
    (hu : 0 < u) (hv : 0 < v) :
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := (prop17Cov a b c).submatrix Fin.castSucc Fin.castSucc
    let t : Fin 2 → ℝ := ![b, c]
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      (Matrix.diagonal ![u, v])⁻¹ + (2 : ℝ) • (S₁ - Matrix.vecMulVec t t)
    let K : ℝ := 2 * b ^ 2 + 2 * c ^ 2 - 4 * a * b * c
    t ⬝ᵥ M⁻¹ *ᵥ t = (b ^ 2 * u + c ^ 2 * v + K * u * v) /
      (1 + 2 * (1 - b ^ 2) * u + 2 * (1 - c ^ 2) * v + 4 * (prop17Cov a b c).det * u * v) := by
  dsimp only
  have hD_pos := prop17_denom_pos hS hu hv
  have hdiag_inv : (Matrix.diagonal ![u, v])⁻¹ = Matrix.diagonal ![u⁻¹, v⁻¹] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [mul_inv_cancel₀ hu.ne', mul_inv_cancel₀ hv.ne'])
  set M : Matrix (Fin 2) (Fin 2) ℝ := (Matrix.diagonal ![u, v])⁻¹ +
    (2 : ℝ) • ((prop17Cov a b c).submatrix Fin.castSucc Fin.castSucc -
      Matrix.vecMulVec ![b, c] ![b, c])
  have hM_eq : M = Matrix.of
      ![![u⁻¹ + 2 * (1 - b ^ 2), 2 * (a - b * c)],
        ![2 * (a - b * c), v⁻¹ + 2 * (1 - c ^ 2)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, hdiag_inv, prop17Cov] <;> ring
  have hM_det : M.det = (u * v)⁻¹ * (1 + 2 * (1 - b ^ 2) * u + 2 * (1 - c ^ 2) * v +
      4 * (prop17Cov a b c).det * u * v) := by
    rw [hM_eq, Matrix.det_fin_two, prop17Cov_det]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hu.ne', hv.ne']; ring
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    hM_det, hM_eq, Matrix.adjugate_fin_two]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hu.ne', hv.ne', hD_pos.ne']; ring

/-- First calculus/algebraic step of Proposition 1.7 (`main.tex:696-747`): for fixed `u > 0`,
`tᵀ M⁻¹ t ≤ g(u) = (c² + K u) / (2(1 - c²) + 4 det(Σ) u)`, with difference numerator equal to the
perfect square `((1 + 2 u) c - 2 a b u)²`. -/
theorem prop17_quadForm_le_g {a b c u v : ℝ} (hS : (prop17Cov a b c).PosDef)
    (hu : 0 < u) (hv : 0 < v) :
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := (prop17Cov a b c).submatrix Fin.castSucc Fin.castSucc
    let t : Fin 2 → ℝ := ![b, c]
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      (Matrix.diagonal ![u, v])⁻¹ + (2 : ℝ) • (S₁ - Matrix.vecMulVec t t)
    let K : ℝ := 2 * b ^ 2 + 2 * c ^ 2 - 4 * a * b * c
    t ⬝ᵥ M⁻¹ *ᵥ t ≤
      (c ^ 2 + K * u) / (2 * (1 - c ^ 2) + 4 * (prop17Cov a b c).det * u) := by
  dsimp only; rw [prop17_quadForm_eq hS hu hv]
  obtain ⟨_, _, hc2⟩ := prop17Cov_minor_pos hS
  have hdet_pos := hS.det_pos
  have hDg : 0 < 2 * (1 - c ^ 2) + 4 * (prop17Cov a b c).det * u := by
    have : 0 < 4 * (prop17Cov a b c).det * u := by positivity
    linarith
  rw [div_le_div_iff₀ (prop17_denom_pos hS hu hv) hDg]
  have hdiff :
      (c ^ 2 + (2 * b ^ 2 + 2 * c ^ 2 - 4 * a * b * c) * u) *
        (1 + 2 * (1 - b ^ 2) * u + 2 * (1 - c ^ 2) * v + 4 * (prop17Cov a b c).det * u * v) -
      (b ^ 2 * u + c ^ 2 * v + (2 * b ^ 2 + 2 * c ^ 2 - 4 * a * b * c) * u * v) *
        (2 * (1 - c ^ 2) + 4 * (prop17Cov a b c).det * u) =
      ((1 + 2 * u) * c - 2 * a * b * u) ^ 2 := by rw [prop17Cov_det]; ring
  linarith [sq_nonneg ((1 + 2 * u) * c - 2 * a * b * u)]

/-- Second calculus/algebraic step of Proposition 1.7 (`main.tex:749-770`): `g(u)` is bounded
above by `(1 - a²) / (2 det(Σ)) - 1 / 2`, with difference numerator `4 (a c - b)² ≥ 0`. -/
theorem prop17_g_le_sup {a b c u : ℝ} (hS : (prop17Cov a b c).PosDef) (hu : 0 < u) :
    let K : ℝ := 2 * b ^ 2 + 2 * c ^ 2 - 4 * a * b * c
    (c ^ 2 + K * u) / (2 * (1 - c ^ 2) + 4 * (prop17Cov a b c).det * u) ≤
      (1 - a ^ 2) / (2 * (prop17Cov a b c).det) - 1 / 2 := by
  dsimp only
  obtain ⟨_, _, hc2⟩ := prop17Cov_minor_pos hS
  have hdet_pos := hS.det_pos
  have hDg : 0 < 2 * (1 - c ^ 2) + 4 * (prop17Cov a b c).det * u := by
    have : 0 < 4 * (prop17Cov a b c).det * u := by positivity
    linarith
  rw [show (1 - a ^ 2) / (2 * (prop17Cov a b c).det) - 1 / 2 =
      (2 * b ^ 2 + 2 * c ^ 2 - 4 * a * b * c) / (4 * (prop17Cov a b c).det) by
    have := prop17Cov_det a b c; field_simp [hdet_pos.ne']; linarith,
    div_le_div_iff₀ hDg (by positivity)]
  have hdiff :
      (2 * b ^ 2 + 2 * c ^ 2 - 4 * a * b * c) *
        (2 * (1 - c ^ 2) + 4 * (prop17Cov a b c).det * u) -
      (c ^ 2 + (2 * b ^ 2 + 2 * c ^ 2 - 4 * a * b * c) * u) * (4 * (prop17Cov a b c).det) =
      4 * (a * c - b) ^ 2 := by rw [prop17Cov_det]; ring
  linarith [sq_nonneg (a * c - b)]

/-- Tilted third-coordinate variance lower bound of Proposition 1.7 (`main.tex:771-775`):
for positive definite `Σ = prop17Cov a b c` and `u, v > 0`,
`det(Σ) / (1 - a²) ≤ (Σ⁻¹ + 2 • diag(u, v, 0))⁻¹ 2 2`. -/
theorem prop17_tilt_var_ge {a b c u v : ℝ} (hS : (prop17Cov a b c).PosDef)
    (hu : 0 < u) (hv : 0 < v) :
    (prop17Cov a b c).det / (1 - a ^ 2) ≤
      ((prop17Cov a b c)⁻¹ + (2 : ℝ) • Matrix.diagonal ![u, v, 0])⁻¹ 2 2 := by
  have hdet_pos := hS.det_pos
  have hsnoc : (Fin.snoc ![u, v] (0 : ℝ) : Fin 3 → ℝ) = ![u, v, 0] := by
    ext i; fin_cases i <;> rfl
  have ht_eq : (fun i : Fin 2 ↦ prop17Cov a b c i.castSucc (Fin.last 2)) = ![b, c] := by
    ext i; fin_cases i <;> rfl
  have hd_pos : ∀ i : Fin 2, 0 < (![u, v] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> assumption
  have hlast : prop17Cov a b c (Fin.last 2) (Fin.last 2) = 1 := by simp [prop17Cov]
  have hvar_eq := tilt_cov_last_diag_eq hS hlast hd_pos
  have hvar_pos := (tilt_cov_last_diag_le_one hS hlast hd_pos).1
  rw [hsnoc, ht_eq] at hvar_eq; rw [hsnoc] at hvar_pos
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, hvar_eq]
  have hq_le := (prop17_quadForm_le_g hS hu hv).trans (prop17_g_le_sup hS hu)
  set q : ℝ := ![b, c] ⬝ᵥ ((Matrix.diagonal ![u, v])⁻¹ +
    (2 : ℝ) • ((prop17Cov a b c).submatrix Fin.castSucc Fin.castSucc -
      Matrix.vecMulVec ![b, c] ![b, c]))⁻¹ *ᵥ ![b, c]
  have hdenom_pos : 0 < 1 + 2 * q := inv_pos.mp (by rwa [hvar_eq] at hvar_pos)
  have hdenom_le : 1 + 2 * q ≤ (1 - a ^ 2) / (prop17Cov a b c).det := by
    have h2 := mul_le_mul_of_nonneg_left hq_le (by norm_num : (0 : ℝ) ≤ 2)
    have hsimp : 2 * ((1 - a ^ 2) / (2 * (prop17Cov a b c).det) - 1 / 2) =
        (1 - a ^ 2) / (prop17Cov a b c).det - 1 := by field_simp [hdet_pos.ne']
    linarith
  simpa [inv_div] using inv_anti₀ hdenom_pos hdenom_le

private lemma prop17_poly_growth {α₃ : ℝ} (hα₃ : 0 < α₃) :
    ∃ (C : ℝ) (k : ℕ), ∀ x : EuclideanSpace ℝ (Fin 3), |(|x 2| ^ α₃)| ≤ C * (1 + ‖x‖) ^ k :=
  poly_growth_of_rpow_bound (β := α₃) (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    fun x ↦ abs_rpow_le_one_add_norm x 2 hα₃.le

private lemma integrable_prop17_triple {a b c α₁ α₂ α₃ : ℝ}
    (hS : (prop17Cov a b c).PosSemidef) (ha : |a| < 1)
    (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1) (hα₃ : 0 < α₃) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ |x 0| ^ (-α₁) * |x 1| ^ (-α₂) * |x 2| ^ α₃)
      (multivariateGaussian 0 (prop17Cov a b c)) := by
  let m : ℝ := max α₁ α₂
  have hm_pos : 0 < m := lt_of_lt_of_le hα₁.1 (le_max_left _ _)
  have hinv_gt : 1 < m⁻¹ := (one_lt_inv₀ hm_pos).mpr (max_lt hα₁.2 hα₂.2)
  let p : ℝ := (1 + m⁻¹) / 2
  have hp1 : 1 < p := by dsimp only [p]; linarith
  have hpm : p * m < 1 := by
    have := mul_lt_mul_of_pos_right (show p < m⁻¹ by dsimp only [p]; linarith) hm_pos
    rwa [inv_mul_cancel₀ hm_pos.ne'] at this
  have hpα₁ : p * α₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨mul_pos (by linarith) hα₁.1,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)) hpm⟩
  have hpα₂ : p * α₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨mul_pos (by linarith) hα₂.1,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)) hpm⟩
  let q : ℝ := (1 - p⁻¹)⁻¹
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]; refine ⟨hp1, ?_⟩; dsimp only [q]; rw [inv_inv]; ring
  have hq_pos : 0 < q := inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1))
  have hint_a : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (|x 0| ^ (-α₁) * |x 1| ^ (-α₂)) ^ p / p) (multivariateGaussian 0 (prop17Cov a b c)) := by
    have h2d : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
        |z 0| ^ (-(p * α₁)) * |z 1| ^ (-(p * α₂)))
        (multivariateGaussian 0 ((prop17Cov a b c).submatrix Fin.castSucc Fin.castSucc)) := by
      simpa [Fin.prod_univ_two] using integrable_prod_rpow_neg_of_posDef
        (prop17Cov_submatrix_posDef (b := b) (c := c) ha) (α := ![p * α₁, p * α₂])
        (fun i ↦ by fin_cases i <;> simpa)
    rw [← map_submatrix_multivariateGaussian (Fin.castSucc : Fin 2 → Fin 3) hS] at h2d
    have hmeas2 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦
        |z 0| ^ (-(p * α₁)) * |z 1| ^ (-(p * α₂))) :=
      (measurable_abs_eval_rpow (0 : Fin 2) _).mul (measurable_abs_eval_rpow (1 : Fin 2) _)
    refine (((integrable_map_measure hmeas2.aestronglyMeasurable
      (continuous_submatrix_toLp (Fin.castSucc : Fin 2 → Fin 3)).measurable.aemeasurable).mp
      h2d).div_const p).congr (.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _), neg_mul, neg_mul,
      mul_comm α₁ p, mul_comm α₂ p]; rfl
  have hint_b : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (|x 2| ^ α₃) ^ q / q) (multivariateGaussian 0 (prop17Cov a b c)) := by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 3))) hS (i := (2 : Fin 3))
    rw [show (0 : EuclideanSpace ℝ (Fin 3)) 2 = 0 from rfl,
      show prop17Cov a b c 2 2 = 1 by simp [prop17Cov], Real.toNNReal_one] at hmp
    refine ((hmp.integrable_comp_of_integrable (integrable_abs_rpow_gaussianReal_of_neg_one_lt
      one_ne_zero (α := α₃ * q) (by linarith [mul_pos hα₃ hq_pos]))).div_const q).congr
      (.of_forall fun x ↦ by dsimp only [Function.comp_def]; rw [← Real.rpow_mul (abs_nonneg _)])
  have hmeas_f : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      |x 0| ^ (-α₁) * |x 1| ^ (-α₂) * |x 2| ^ α₃) :=
    ((measurable_abs_eval_rpow (0 : Fin 3) _).mul
      (measurable_abs_eval_rpow (1 : Fin 3) _)).mul (measurable_abs_eval_rpow (2 : Fin 3) _)
  refine (hint_a.add hint_b).mono' hmeas_f.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have ha_nn : 0 ≤ |x 0| ^ (-α₁) * |x 1| ^ (-α₂) :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha_nn (Real.rpow_nonneg (abs_nonneg _) _))]
  exact Real.young_inequality_of_nonneg ha_nn (Real.rpow_nonneg (abs_nonneg _) _) hpq

private lemma lintegral_prop17_triple_eq {a b c α₁ α₂ α₃ : ℝ}
    (hS : (prop17Cov a b c).PosSemidef) (ha : |a| < 1)
    (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1) (hα₃ : 0 < α₃) :
    ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin 3),
        |x 0| ^ (-α₁) * |x 1| ^ (-α₂) * |x 2| ^ α₃
        ∂multivariateGaussian 0 (prop17Cov a b c)) =
      ENNReal.ofReal ((Real.Gamma (1 + α₁ / 2) * Real.Gamma (1 + α₂ / 2))⁻¹) *
        ∫⁻ t in Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)),
          ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin 3),
            Real.exp (-(t 0 ^ (2 / α₁) * (x 0) ^ 2 + t 1 ^ (2 / α₂) * (x 1) ^ 2)) * |x 2| ^ α₃
            ∂multivariateGaussian 0 (prop17Cov a b c))
          ∂(Measure.pi fun _ : Fin 2 ↦ volume) := by
  let μ := multivariateGaussian 0 (prop17Cov a b c)
  have hlhs : ENNReal.ofReal (∫ x, |x 0| ^ (-α₁) * |x 1| ^ (-α₂) * |x 2| ^ α₃ ∂μ) =
      ∫⁻ x, (ENNReal.ofReal |x 0|) ^ (-α₁) * (ENNReal.ofReal |x 1|) ^ (-α₂) *
        ENNReal.ofReal (|x 2| ^ α₃) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_prop17_triple hS ha hα₁ hα₂ hα₃)
      (.of_forall fun _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_eval_ne_zero_of_diag_pos hS (i := (0 : Fin 3)) (by simp [prop17Cov]),
      ae_eval_ne_zero_of_diag_pos hS (i := (1 : Fin 3)) (by simp [prop17Cov])] with x hx0 hx1
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _)),
      ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hx0), ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hx1)]
  rw [hlhs]
  have hconst : ENNReal.ofReal ((Real.Gamma (1 + α₁ / 2))⁻¹) *
      ENNReal.ofReal ((Real.Gamma (1 + α₂ / 2))⁻¹) =
      ENNReal.ofReal ((Real.Gamma (1 + α₁ / 2) * Real.Gamma (1 + α₂ / 2))⁻¹) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith [hα₁.1])).le),
      mul_inv]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 3),
      (ENNReal.ofReal |x 0|) ^ (-α₁) * (ENNReal.ofReal |x 1|) ^ (-α₂) *
          ENNReal.ofReal (|x 2| ^ α₃) =
        ENNReal.ofReal ((Real.Gamma (1 + α₁ / 2) * Real.Gamma (1 + α₂ / 2))⁻¹) *
          ∫⁻ t in Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)),
            ENNReal.ofReal (Real.exp (-(t 0 ^ (2 / α₁) * (x 0) ^ 2 +
              t 1 ^ (2 / α₂) * (x 1) ^ 2)) * |x 2| ^ α₃)
            ∂(Measure.pi fun _ : Fin 2 ↦ volume) := fun x ↦ by
    rw [ennreal_rpow_neg_eq_lintegral_exp_neg_rpow hα₁.1 (x 0),
      ennreal_rpow_neg_eq_lintegral_exp_neg_rpow hα₂.1 (x 1)]
    have hprod_t :
        (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(t ^ (2 / α₁) * (x 0) ^ 2)))) *
          (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(t ^ (2 / α₂) * (x 1) ^ 2)))) =
        ∫⁻ t in Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)),
          ENNReal.ofReal (Real.exp (-(t 0 ^ (2 / α₁) * (x 0) ^ 2 +
            t 1 ^ (2 / α₂) * (x 1) ^ 2))) ∂(Measure.pi fun _ : Fin 2 ↦ volume) := by
      let α : Fin 2 → ℝ := ![α₁, α₂]
      have hf := TauCeti.lintegral_fintype_prod_eq_prod
        (μ := fun _ : Fin 2 ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))
        (f := fun (i : Fin 2) (t : ℝ) ↦
          ENNReal.ofReal (Real.exp (-(t ^ (2 / α i) * (x i.castSucc) ^ 2)))) (fun _ ↦ by fun_prop)
      rw [← Measure.restrict_pi_pi] at hf
      simp only [Fin.prod_univ_two, α, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.castSucc_zero, Fin.castSucc_one] at hf
      rw [← hf]
      exact setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun t _ ↦ by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    rw [show (ENNReal.ofReal ((Real.Gamma (1 + α₁ / 2))⁻¹) *
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(t ^ (2 / α₁) * (x 0) ^ 2)))) *
        (ENNReal.ofReal ((Real.Gamma (1 + α₂ / 2))⁻¹) *
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(t ^ (2 / α₂) * (x 1) ^ 2)))) *
        ENNReal.ofReal (|x 2| ^ α₃) =
      ENNReal.ofReal ((Real.Gamma (1 + α₁ / 2) * Real.Gamma (1 + α₂ / 2))⁻¹) *
        ((∫⁻ t in Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)),
          ENNReal.ofReal (Real.exp (-(t 0 ^ (2 / α₁) * (x 0) ^ 2 +
            t 1 ^ (2 / α₂) * (x 1) ^ 2))) ∂(Measure.pi fun _ : Fin 2 ↦ volume)) *
          ENNReal.ofReal (|x 2| ^ α₃)) by rw [← hconst, ← hprod_t]; ring,
      ← lintegral_mul_const _ (by fun_prop)]
    exact congrArg _ (setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
      fun _ _ ↦ (ENNReal.ofReal_mul (Real.exp_pos _).le).symm)
  simp_rw [hpt]
  have hmeas_un : Measurable (Function.uncurry fun (x : EuclideanSpace ℝ (Fin 3)) (t : Fin 2 → ℝ) ↦
      ENNReal.ofReal (Real.exp (-(t 0 ^ (2 / α₁) * (x 0) ^ 2 +
        t 1 ^ (2 / α₂) * (x 1) ^ 2)) * |x 2| ^ α₃)) :=
    ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable
      (Function.uncurry fun (x : EuclideanSpace ℝ (Fin 3)) (t : Fin 2 → ℝ) ↦
        Real.exp (-(t 0 ^ (2 / α₁) * (x 0) ^ 2 + t 1 ^ (2 / α₂) * (x 1) ^ 2)))).mul
      ((measurable_abs_eval_rpow (2 : Fin 3) α₃).comp measurable_fst))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap hmeas_un.aemeasurable]
  congr 1
  refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun t ht ↦ ?_
  have hg_cont := continuous_eval_abs_rpow (2 : Fin 3) hα₃.le
  have ht_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (-(t 0 ^ (2 / α₁) * (x 0) ^ 2 + t 1 ^ (2 / α₂) * (x 1) ^ 2)) * |x 2| ^ α₃) μ := by
    refine (integrable_of_poly_growth μ hg_cont (prop17_poly_growth hα₃)).mono'
      ((by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
        Real.exp (-(t 0 ^ (2 / α₁) * (x 0) ^ 2 + t 1 ^ (2 / α₂) * (x 1) ^ 2)))).mul
        hg_cont).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ t 0 ^ (2 / α₁) * (x 0) ^ 2 + t 1 ^ (2 / α₂) * (x 1) ^ 2 := add_nonneg
      (mul_nonneg (Real.rpow_nonneg (le_of_lt (ht 0 (Set.mem_univ 0))) _) (sq_nonneg _))
      (mul_nonneg (Real.rpow_nonneg (le_of_lt (ht 1 (Set.mem_univ 1))) _) (sq_nonneg _))
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnn))
  exact (ofReal_integral_eq_lintegral_ofReal ht_int (.of_forall fun _ ↦
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _))).symm

private lemma prop17_tilt_upper_posSemidef {a b c u v α₃ : ℝ}
    (hS : (prop17Cov a b c).PosSemidef) (hu : 0 < u) (hv : 0 < v) (hα₃ : 0 < α₃) :
    ∫ x : EuclideanSpace ℝ (Fin 3), Real.exp (-(u * (x 0) ^ 2 + v * (x 1) ^ 2)) * |x 2| ^ α₃
        ∂multivariateGaussian 0 (prop17Cov a b c) ≤
      (1 + (2 : ℝ) • (Matrix.diagonal ![u, v] *
        (prop17Cov a b c).submatrix Fin.castSucc Fin.castSucc)).det ^ (-(1 : ℝ) / 2) *
        ∫ w : ℝ, |w| ^ α₃ ∂gaussianReal 0 1 := by
  let S := prop17Cov a b c
  let S₁ := S.submatrix Fin.castSucc Fin.castSucc
  have hg_hom : ∀ {t : ℝ}, 0 < t → ∀ y : EuclideanSpace ℝ (Fin 3),
      |(t • y) 2| ^ α₃ = t ^ α₃ * |y 2| ^ α₃ := fun {t} ht y ↦ by
    change |t * y 2| ^ α₃ = _
    rw [abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg _)]
  have hlim_lhs := tendsto_integral_exp_neg_quad_mul_regCov hS (d := ![u, v, 0])
    (fun i ↦ by fin_cases i <;> simp [hu.le, hv.le])
    (continuous_eval_abs_rpow (2 : Fin 3) hα₃.le) (prop17_poly_growth hα₃) (p := α₃) hg_hom
  simp_rw [show ∀ x : EuclideanSpace ℝ (Fin 3),
      ∑ i : Fin 3, (![u, v, 0] : Fin 3 → ℝ) i * (x i) ^ 2 = u * (x 0) ^ 2 + v * (x 1) ^ 2 from
    fun _ ↦ by simp [Fin.sum_univ_three]] at hlim_lhs
  have hle_m : ∀ m : ℕ,
      ∫ y : EuclideanSpace ℝ (Fin 3),
          Real.exp (-(∑ i : Fin 3, (regScale m * (![u, v, 0] : Fin 3 → ℝ) i) * (y i) ^ 2)) *
            |y 2| ^ α₃ ∂multivariateGaussian 0 (regCov S m) ≤
        (1 + (2 : ℝ) • (Matrix.diagonal ![u, v] *
          (S₁ + ((m : ℝ) + 1)⁻¹ • 1))).det ^ (-(1 : ℝ) / 2) *
        ∫ w : ℝ, |w| ^ α₃ ∂gaussianReal 0 1 := fun m ↦ by
    have hRm := regCov_posDef hS m
    let dm : Fin 2 → ℝ := ![regScale m * u, regScale m * v]
    have hdm_pos : ∀ i : Fin 2, 0 < dm i := fun i ↦ by
      fin_cases i
      · exact mul_pos (regScale_pos m) hu
      · exact mul_pos (regScale_pos m) hv
    have hsnoc_eq : (fun i : Fin 3 ↦ regScale m * (![u, v, 0] : Fin 3 → ℝ) i) =
        (Fin.snoc dm (0 : ℝ) : Fin 3 → ℝ) := by ext i; fin_cases i <;> simp [dm, Fin.snoc]
    have hdm_snoc_nn : ∀ i : Fin 3, 0 ≤ (Fin.snoc dm (0 : ℝ) : Fin 3 → ℝ) i := fun i ↦ by
      rw [← hsnoc_eq]
      fin_cases i
      · exact mul_nonneg (regScale_pos m).le hu.le
      · exact mul_nonneg (regScale_pos m).le hv.le
      · simp
    simp_rw [congrFun hsnoc_eq]
    rw [integral_exp_neg_quad_mul_multivariateGaussian hRm hdm_snoc_nn
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ |y 2| ^ α₃),
      det_one_add_two_smul_snoc_zero (regCov S m) dm,
      show Matrix.diagonal dm * (regCov S m).submatrix Fin.castSucc Fin.castSucc =
        Matrix.diagonal ![u, v] * (S₁ + ((m : ℝ) + 1)⁻¹ • 1) by
        dsimp only [dm]
        rw [regCov_def, regScale_def]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [S₁, Matrix.diagonal_mul] <;>
          field_simp [(by positivity : (1 + ((m : ℝ) + 1)⁻¹ : ℝ) ≠ 0)]]
    have hSt_pd := posDef_inv_add_two_smul_diagonal_inv hRm hdm_snoc_nn
    rw [integral_eval_abs_rpow_multivariateGaussian_of_pos hSt_pd.posSemidef 2 hα₃]
    have hpow_le : (((regCov S m)⁻¹ + (2 : ℝ) •
        Matrix.diagonal (Fin.snoc dm (0 : ℝ) : Fin 3 → ℝ))⁻¹ 2 2) ^ (α₃ / 2) ≤ 1 := by
      simpa using Real.rpow_le_rpow hSt_pd.diag_pos.le (tilt_cov_last_diag_le_one hRm
        (regCov_diag (by simp [prop17Cov]) m) hdm_pos).2 (by positivity : (0 : ℝ) ≤ α₃ / 2)
    have hdet_nn : 0 ≤ (1 + (2 : ℝ) • (Matrix.diagonal ![u, v] *
        (S₁ + ((m : ℝ) + 1)⁻¹ • 1))).det ^ (-(1 : ℝ) / 2) :=
      Real.rpow_nonneg (det_one_add_two_smul_diagonal_mul_pos
        ((hS.submatrix Fin.castSucc).add (Matrix.PosSemidef.one.smul (by positivity)))
        (fun i ↦ by fin_cases i <;> simp [hu.le, hv.le])).le _
    have hi_nn : 0 ≤ ∫ w : ℝ, |w| ^ α₃ ∂gaussianReal 0 1 :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    exact mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_right hpow_le hi_nn)
      hdet_nn
  have hmat : Tendsto (fun m : ℕ ↦ S₁ + ((m : ℝ) + 1)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      atTop (𝓝 S₁) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add (hinv.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hdet_cont : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦
      (1 + (2 : ℝ) • (Matrix.diagonal ![u, v] * A)).det) :=
    continuous_id.matrix_det.comp
      (continuous_const.add ((continuous_const.matrix_mul continuous_id).const_smul (2 : ℝ)))
  have hdet_pos : 0 < (1 + (2 : ℝ) • (Matrix.diagonal ![u, v] * S₁)).det :=
    det_one_add_two_smul_diagonal_mul_pos (hS.submatrix Fin.castSucc)
      (fun i ↦ by fin_cases i <;> simp [hu.le, hv.le])
  have hdet_pow : Tendsto (fun m : ℕ ↦
      (1 + (2 : ℝ) • (Matrix.diagonal ![u, v] * (S₁ + ((m : ℝ) + 1)⁻¹ • 1))).det ^
        (-(1 : ℝ) / 2))
      atTop (𝓝 ((1 + (2 : ℝ) • (Matrix.diagonal ![u, v] * S₁)).det ^ (-(1 : ℝ) / 2))) :=
    (ContinuousAt.rpow_const continuousAt_id (Or.inl hdet_pos.ne')).tendsto.comp
      ((hdet_cont.tendsto S₁).comp hmat)
  exact le_of_tendsto_of_tendsto hlim_lhs (hdet_pow.mul_const _) (.of_forall hle_m)

/-- **Repaired sharp Proposition 1.7** (`th-5`, eq. `(1.15)` in
`main.tex`, with the sharp exponent `α₃ / 2` restored on
`det(Σ) / (1 - a²)`): for any centered `ℝ³`-valued Gaussian random vector `X` with covariance
matrix `prop17Cov a b c` (`|a| < 1`), any `α₁, α₂ ∈ (0, 1)`, and any `α₃ > 0`,
`(det(Σ) / (1 - a²))^{α₃ / 2} 𝔼[|X₀|^{-α₁}] 𝔼[|X₁|^{-α₂}] 𝔼[|X₂|^{α₃}]
  ≤ 𝔼[|X₀|^{-α₁} |X₁|^{-α₂} |X₂|^{α₃}]
  ≤ 𝔼[|X₀|^{-α₁} |X₁|^{-α₂}] 𝔼[|X₂|^{α₃}]`. -/
theorem proposition_1_7_repaired {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 3)}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0)
    {a b c : ℝ} (hcov : TauCeti.covMatrix (P.map X) = prop17Cov a b c) (ha : |a| < 1)
    {α₁ α₂ α₃ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hα₃ : 0 < α₃) :
    ((prop17Cov a b c).det / (1 - a ^ 2)) ^ (α₃ / 2) *
        (∫ ω, |X ω 0| ^ (-α₁) ∂P) * (∫ ω, |X ω 1| ^ (-α₂) ∂P) * (∫ ω, |X ω 2| ^ α₃ ∂P) ≤
      ∫ ω, |X ω 0| ^ (-α₁) * |X ω 1| ^ (-α₂) * |X ω 2| ^ α₃ ∂P ∧
    ∫ ω, |X ω 0| ^ (-α₁) * |X ω 1| ^ (-α₂) * |X ω 2| ^ α₃ ∂P ≤
      (∫ ω, |X ω 0| ^ (-α₁) * |X ω 1| ^ (-α₂) ∂P) * (∫ ω, |X ω 2| ^ α₃ ∂P) := by
  let S := prop17Cov a b c
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := S.submatrix Fin.castSucc Fin.castSucc
  have hlaw : P.map X = multivariateGaussian 0 S := by
    rw [PaperLib.ProbabilityTheory.HasGaussianLaw.map_eq_multivariateGaussian_zero hX hmean, hcov]
  have hS : S.PosSemidef := by
    change (prop17Cov a b c).PosSemidef; rw [← hcov]; exact covMatrix_posSemidef hX
  have ha2 : 0 < 1 - a ^ 2 := by
    have : a ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
    linarith
  have hS₁ : S₁.PosDef := prop17Cov_submatrix_posDef ha
  have hpull_marg : ∀ (i : Fin 3) (β : ℝ),
      ∫ ω, |X ω i| ^ β ∂P = ∫ x : EuclideanSpace ℝ (Fin 3), |x i| ^ β
        ∂multivariateGaussian 0 S := fun i β ↦ by
    rw [← integral_map hX.aemeasurable (measurable_abs_eval_rpow i β).aestronglyMeasurable, hlaw]
  have hpull_01 : ∫ ω, |X ω 0| ^ (-α₁) * |X ω 1| ^ (-α₂) ∂P =
      ∫ z : EuclideanSpace ℝ (Fin 2), |z 0| ^ (-α₁) * |z 1| ^ (-α₂)
        ∂multivariateGaussian 0 S₁ := by
    have hf3 : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ |x 0| ^ (-α₁) * |x 1| ^ (-α₂)) :=
      (measurable_abs_eval_rpow (0 : Fin 3) _).mul (measurable_abs_eval_rpow (1 : Fin 3) _)
    have hf2 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 0| ^ (-α₁) * |z 1| ^ (-α₂)) :=
      (measurable_abs_eval_rpow (0 : Fin 2) _).mul (measurable_abs_eval_rpow (1 : Fin 2) _)
    rw [← integral_map hX.aemeasurable hf3.aestronglyMeasurable, hlaw,
      ← map_submatrix_multivariateGaussian (Fin.castSucc : Fin 2 → Fin 3) hS,
      integral_map
        (continuous_submatrix_toLp (Fin.castSucc : Fin 2 → Fin 3)).measurable.aemeasurable
        hf2.aestronglyMeasurable]; rfl
  have hpull_triple : ∫ ω, |X ω 0| ^ (-α₁) * |X ω 1| ^ (-α₂) * |X ω 2| ^ α₃ ∂P =
      ∫ x : EuclideanSpace ℝ (Fin 3), |x 0| ^ (-α₁) * |x 1| ^ (-α₂) * |x 2| ^ α₃
        ∂multivariateGaussian 0 S := by
    have hf : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        |x 0| ^ (-α₁) * |x 1| ^ (-α₂) * |x 2| ^ α₃) :=
      ((measurable_abs_eval_rpow (0 : Fin 3) _).mul
        (measurable_abs_eval_rpow (1 : Fin 3) _)).mul (measurable_abs_eval_rpow (2 : Fin 3) _)
    rw [← integral_map hX.aemeasurable hf.aestronglyMeasurable, hlaw]
  rw [hpull_marg 0 (-α₁), hpull_marg 1 (-α₂), hpull_marg 2 α₃, hpull_01, hpull_triple]
  have hm0_eq : ∫ x : EuclideanSpace ℝ (Fin 3), |x 0| ^ (-α₁) ∂multivariateGaussian 0 S =
      ∫ z : EuclideanSpace ℝ (Fin 2), |z 0| ^ (-α₁) ∂multivariateGaussian 0 S₁ := by
    rw [integral_eval_abs_rpow_multivariateGaussian_unit hS (by simp [S, prop17Cov])
        (by linarith [hα₁.2]),
      integral_eval_abs_rpow_multivariateGaussian_unit hS₁.posSemidef (by simp [S₁, S, prop17Cov])
        (by linarith [hα₁.2])]
  have hm1_eq : ∫ x : EuclideanSpace ℝ (Fin 3), |x 1| ^ (-α₂) ∂multivariateGaussian 0 S =
      ∫ z : EuclideanSpace ℝ (Fin 2), |z 1| ^ (-α₂) ∂multivariateGaussian 0 S₁ := by
    rw [integral_eval_abs_rpow_multivariateGaussian_unit hS (by simp [S, prop17Cov])
        (by linarith [hα₂.2]),
      integral_eval_abs_rpow_multivariateGaussian_unit hS₁.posSemidef (by simp [S₁, S, prop17Cov])
        (by linarith [hα₂.2])]
  have hm2_eq : ∫ x : EuclideanSpace ℝ (Fin 3), |x 2| ^ α₃ ∂multivariateGaussian 0 S =
      ∫ w : ℝ, |w| ^ α₃ ∂gaussianReal 0 1 :=
    integral_eval_abs_rpow_multivariateGaussian_unit hS (by simp [S, prop17Cov]) (by linarith)
  have hton := lintegral_prop17_triple_eq hS ha hα₁ hα₂ hα₃
  have h01_lint :
      ENNReal.ofReal ((Real.Gamma (1 + α₁ / 2) * Real.Gamma (1 + α₂ / 2))⁻¹) *
          ∫⁻ t in Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)),
            ENNReal.ofReal ((1 + (2 : ℝ) • (Matrix.diagonal ![t 0 ^ (2 / α₁), t 1 ^ (2 / α₂)] *
              S₁)).det ^ (-(1 : ℝ) / 2)) ∂(Measure.pi fun _ : Fin 2 ↦ volume) =
        ENNReal.ofReal (∫ z : EuclideanSpace ℝ (Fin 2), |z 0| ^ (-α₁) * |z 1| ^ (-α₂)
          ∂multivariateGaussian 0 S₁) := by
    have hneg := lintegral_prod_rpow_neg_multivariateGaussian_eq hS₁.posSemidef
      (α := ![α₁, α₂]) (fun i ↦ by fin_cases i <;> simp [hα₁.1, hα₂.1])
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hneg
    simp_rw [show ∀ t : Fin 2 → ℝ, (fun i : Fin 2 ↦ t i ^ (2 / (![α₁, α₂] : Fin 2 → ℝ) i)) =
      ![t 0 ^ (2 / α₁), t 1 ^ (2 / α₂)] from fun _ ↦ by ext i; fin_cases i <;> rfl] at hneg
    have h2d_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
        |z 0| ^ (-α₁) * |z 1| ^ (-α₂)) (multivariateGaussian 0 S₁) := by
      simpa [Fin.prod_univ_two] using integrable_prod_rpow_neg_of_posDef hS₁
        (α := ![α₁, α₂]) (fun i ↦ by fin_cases i <;> simpa)
    rw [← hneg, ofReal_integral_eq_lintegral_ofReal h2d_int
      (.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_eval_ne_zero_of_diag_pos hS₁.posSemidef (i := (0 : Fin 2))
        (by simp [S₁, S, prop17Cov]),
      ae_eval_ne_zero_of_diag_pos hS₁.posSemidef (i := (1 : Fin 2))
        (by simp [S₁, S, prop17Cov])] with z hz0 hz1
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hz0), ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hz1)]
  have hi2_nn : 0 ≤ ∫ w : ℝ, |w| ^ α₃ ∂gaussianReal 0 1 :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  constructor
  · by_cases hdet0 : S.det = 0
    · rw [show (prop17Cov a b c).det = 0 from hdet0, zero_div,
        Real.zero_rpow (by positivity : α₃ / 2 ≠ 0)]; simp only [zero_mul]
      exact integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
    · have hdet_pos : 0 < S.det := lt_of_le_of_ne hS.det_nonneg (Ne.symm hdet0)
      have hS_pd := prop17Cov_posDef_of_abs_lt_one_of_det_pos ha hdet_pos
      have hc_nn : 0 ≤ (S.det / (1 - a ^ 2)) ^ (α₃ / 2) * ∫ w : ℝ, |w| ^ α₃ ∂gaussianReal 0 1 :=
        mul_nonneg (Real.rpow_nonneg (div_pos hdet_pos ha2).le _) hi2_nn
      have hlo_enn :
          ENNReal.ofReal ((S.det / (1 - a ^ 2)) ^ (α₃ / 2) *
              ∫ w : ℝ, |w| ^ α₃ ∂gaussianReal 0 1) *
            ENNReal.ofReal (∫ z : EuclideanSpace ℝ (Fin 2), |z 0| ^ (-α₁) * |z 1| ^ (-α₂)
              ∂multivariateGaussian 0 S₁) ≤
          ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin 3),
              |x 0| ^ (-α₁) * |x 1| ^ (-α₂) * |x 2| ^ α₃ ∂multivariateGaussian 0 S) := by
        rw [hton, ← h01_lint, mul_left_comm (ENNReal.ofReal _),
          ← lintegral_const_mul' (ENNReal.ofReal _) _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_right (setLIntegral_mono'
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun t ht ↦ ?_) _
        rw [← ENNReal.ofReal_mul hc_nn]; refine ENNReal.ofReal_le_ofReal ?_
        have hu : 0 < t 0 ^ (2 / α₁) := Real.rpow_pos_of_pos (ht 0 (Set.mem_univ 0)) _
        have hv : 0 < t 1 ^ (2 / α₂) := Real.rpow_pos_of_pos (ht 1 (Set.mem_univ 1)) _
        let d : Fin 3 → ℝ := ![t 0 ^ (2 / α₁), t 1 ^ (2 / α₂), 0]
        have hd : ∀ i : Fin 3, 0 ≤ d i := fun i ↦ by fin_cases i <;> simp [d, hu.le, hv.le]
        have htilt := integral_exp_neg_quad_mul_multivariateGaussian hS_pd hd
          (fun x : EuclideanSpace ℝ (Fin 3) ↦ |x 2| ^ α₃)
        simp_rw [show ∀ x : EuclideanSpace ℝ (Fin 3), ∑ i : Fin 3, d i * (x i) ^ 2 =
          t 0 ^ (2 / α₁) * (x 0) ^ 2 + t 1 ^ (2 / α₂) * (x 1) ^ 2 from
          fun _ ↦ by simp [d, Fin.sum_univ_three]] at htilt
        rw [htilt]
        have hsnoc : d = Fin.snoc ![t 0 ^ (2 / α₁), t 1 ^ (2 / α₂)] (0 : ℝ) := by
          ext i; fin_cases i <;> rfl
        rw [hsnoc, det_one_add_two_smul_snoc_zero S ![t 0 ^ (2 / α₁), t 1 ^ (2 / α₂)], ← hsnoc,
          integral_eval_abs_rpow_multivariateGaussian_of_pos
            (posDef_inv_add_two_smul_diagonal_inv hS_pd hd).posSemidef 2 hα₃]
        have hvar_ge : (S.det / (1 - a ^ 2)) ^ (α₃ / 2) ≤
            (((S⁻¹ + (2 : ℝ) • Matrix.diagonal d)⁻¹ 2 2) ^ (α₃ / 2)) :=
          Real.rpow_le_rpow (div_pos hdet_pos ha2).le (prop17_tilt_var_ge hS_pd hu hv)
            (by positivity : (0 : ℝ) ≤ α₃ / 2)
        have hdet_nn : 0 ≤ (1 + (2 : ℝ) •
            (Matrix.diagonal ![t 0 ^ (2 / α₁), t 1 ^ (2 / α₂)] * S₁)).det ^ (-(1 : ℝ) / 2) :=
          Real.rpow_nonneg (det_one_add_two_smul_diagonal_mul_pos hS₁.posSemidef
            (d := ![t 0 ^ (2 / α₁), t 1 ^ (2 / α₂)])
            (fun i ↦ by fin_cases i <;> simp [hu.le, hv.le])).le _
        calc (S.det / (1 - a ^ 2)) ^ (α₃ / 2) * (∫ w : ℝ, |w| ^ α₃ ∂gaussianReal 0 1) *
              (1 + (2 : ℝ) • (Matrix.diagonal ![t 0 ^ (2 / α₁), t 1 ^ (2 / α₂)] * S₁)).det ^
                (-(1 : ℝ) / 2)
            = (1 + (2 : ℝ) • (Matrix.diagonal ![t 0 ^ (2 / α₁), t 1 ^ (2 / α₂)] * S₁)).det ^
                (-(1 : ℝ) / 2) *
              ((S.det / (1 - a ^ 2)) ^ (α₃ / 2) * ∫ w : ℝ, |w| ^ α₃ ∂gaussianReal 0 1) := by
                ring
          _ ≤ (1 + (2 : ℝ) • (Matrix.diagonal ![t 0 ^ (2 / α₁), t 1 ^ (2 / α₂)] * S₁)).det ^
                (-(1 : ℝ) / 2) *
              (((S⁻¹ + (2 : ℝ) • Matrix.diagonal d)⁻¹ 2 2) ^ (α₃ / 2) *
                ∫ w : ℝ, |w| ^ α₃ ∂gaussianReal 0 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvar_ge hi2_nn) hdet_nn
      rw [← ENNReal.ofReal_mul hc_nn] at hlo_enn
      have hlo_mid := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _))).mp hlo_enn
      have hmul := mul_le_mul_of_nonneg_left (wei_neg_gpi_two hS₁ hα₁ hα₂) hc_nn
      calc ((prop17Cov a b c).det / (1 - a ^ 2)) ^ (α₃ / 2) *
              (∫ x : EuclideanSpace ℝ (Fin 3), |x 0| ^ (-α₁) ∂multivariateGaussian 0 S) *
              (∫ x : EuclideanSpace ℝ (Fin 3), |x 1| ^ (-α₂) ∂multivariateGaussian 0 S) *
              (∫ x : EuclideanSpace ℝ (Fin 3), |x 2| ^ α₃ ∂multivariateGaussian 0 S)
          = (S.det / (1 - a ^ 2)) ^ (α₃ / 2) * (∫ w : ℝ, |w| ^ α₃ ∂gaussianReal 0 1) *
              ((∫ z : EuclideanSpace ℝ (Fin 2), |z 0| ^ (-α₁) ∂multivariateGaussian 0 S₁) *
                (∫ z : EuclideanSpace ℝ (Fin 2), |z 1| ^ (-α₂) ∂multivariateGaussian 0 S₁)) := by
              rw [hm0_eq, hm1_eq, hm2_eq]; ring
        _ ≤ (S.det / (1 - a ^ 2)) ^ (α₃ / 2) * (∫ w : ℝ, |w| ^ α₃ ∂gaussianReal 0 1) *
              (∫ z : EuclideanSpace ℝ (Fin 2), |z 0| ^ (-α₁) * |z 1| ^ (-α₂)
                ∂multivariateGaussian 0 S₁) := hmul
        _ ≤ _ := hlo_mid
  · rw [hm2_eq]
    have hhi_enn :
        ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin 3),
            |x 0| ^ (-α₁) * |x 1| ^ (-α₂) * |x 2| ^ α₃ ∂multivariateGaussian 0 S) ≤
          ENNReal.ofReal (∫ w : ℝ, |w| ^ α₃ ∂gaussianReal 0 1) *
            ENNReal.ofReal (∫ z : EuclideanSpace ℝ (Fin 2), |z 0| ^ (-α₁) * |z 1| ^ (-α₂)
              ∂multivariateGaussian 0 S₁) := by
      rw [hton, ← h01_lint, mul_left_comm (ENNReal.ofReal (∫ w : ℝ, |w| ^ α₃ ∂gaussianReal 0 1)),
        ← lintegral_const_mul' (ENNReal.ofReal (∫ w : ℝ, |w| ^ α₃ ∂gaussianReal 0 1)) _
          ENNReal.ofReal_ne_top]
      refine mul_le_mul_right (setLIntegral_mono'
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun t ht ↦ ?_) _
      rw [← ENNReal.ofReal_mul hi2_nn, mul_comm (∫ w : ℝ, |w| ^ α₃ ∂gaussianReal 0 1)]
      exact ENNReal.ofReal_le_ofReal (prop17_tilt_upper_posSemidef hS
        (Real.rpow_pos_of_pos (ht 0 (Set.mem_univ 0)) _)
        (Real.rpow_pos_of_pos (ht 1 (Set.mem_univ 1)) _) hα₃)
    rw [← ENNReal.ofReal_mul hi2_nn] at hhi_enn
    have hhi := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hi2_nn (integral_nonneg fun _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)))).mp
      hhi_enn
    exact hhi.trans_eq (mul_comm _ _)

/-- **Proposition 1.7 with the original printed factor** (`th-5`, eq. `(1.15)` in
`main.tex`), which holds whenever `0 < α₃ ≤ 2`. -/
theorem proposition_1_7_of_le_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 3)}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0)
    {a b c : ℝ} (hcov : TauCeti.covMatrix (P.map X) = prop17Cov a b c) (ha : |a| < 1)
    {α₁ α₂ α₃ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hα₃ : 0 < α₃) (hα₃_le : α₃ ≤ 2) :
    ((prop17Cov a b c).det / (1 - a ^ 2)) *
        (∫ ω, |X ω 0| ^ (-α₁) ∂P) * (∫ ω, |X ω 1| ^ (-α₂) ∂P) * (∫ ω, |X ω 2| ^ α₃ ∂P) ≤
      ∫ ω, |X ω 0| ^ (-α₁) * |X ω 1| ^ (-α₂) * |X ω 2| ^ α₃ ∂P := by
  have hrep := (proposition_1_7_repaired hX hmean hcov ha hα₁ hα₂ hα₃).1
  have hlaw : P.map X = multivariateGaussian 0 (prop17Cov a b c) := by
    rw [PaperLib.ProbabilityTheory.HasGaussianLaw.map_eq_multivariateGaussian_zero hX hmean, hcov]
  have hS : (prop17Cov a b c).PosSemidef := by
    rw [← hcov]; exact covMatrix_posSemidef hX
  have ha2 : 0 < 1 - a ^ 2 := by
    have : a ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
    linarith
  have hq_nn : 0 ≤ (prop17Cov a b c).det / (1 - a ^ 2) := div_nonneg hS.det_nonneg ha2.le
  have hq_le1 : (prop17Cov a b c).det / (1 - a ^ 2) ≤ 1 := (div_le_one ha2).mpr (by
    have hident : (prop17Cov a b c).det = (1 - a ^ 2) * (1 - b ^ 2) - (c - a * b) ^ 2 := by
      rw [prop17Cov_det]; ring
    rw [hident]; nlinarith [sq_nonneg b, sq_nonneg (c - a * b)])
  have hpow : (prop17Cov a b c).det / (1 - a ^ 2) ≤
      ((prop17Cov a b c).det / (1 - a ^ 2)) ^ (α₃ / 2) := by
    by_cases h0 : (prop17Cov a b c).det / (1 - a ^ 2) = 0
    · rw [h0, Real.zero_rpow (by positivity : α₃ / 2 ≠ 0)]
    · simpa using Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hq_nn (Ne.symm h0)) hq_le1
        (by linarith : α₃ / 2 ≤ 1)
  have hrhs_nn : 0 ≤ (∫ ω, |X ω 0| ^ (-α₁) ∂P) * (∫ ω, |X ω 1| ^ (-α₂) ∂P) *
      (∫ ω, |X ω 2| ^ α₃ ∂P) :=
    mul_nonneg (mul_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hmul := mul_le_mul_of_nonneg_right hpow hrhs_nn
  calc ((prop17Cov a b c).det / (1 - a ^ 2)) * (∫ ω, |X ω 0| ^ (-α₁) ∂P) *
        (∫ ω, |X ω 1| ^ (-α₂) ∂P) * (∫ ω, |X ω 2| ^ α₃ ∂P)
      = ((prop17Cov a b c).det / (1 - a ^ 2)) * ((∫ ω, |X ω 0| ^ (-α₁) ∂P) *
          (∫ ω, |X ω 1| ^ (-α₂) ∂P) * (∫ ω, |X ω 2| ^ α₃ ∂P)) := by ring
    _ ≤ ((prop17Cov a b c).det / (1 - a ^ 2)) ^ (α₃ / 2) * ((∫ ω, |X ω 0| ^ (-α₁) ∂P) *
          (∫ ω, |X ω 1| ^ (-α₂) ∂P) * (∫ ω, |X ω 2| ^ α₃ ∂P)) := hmul
    _ = ((prop17Cov a b c).det / (1 - a ^ 2)) ^ (α₃ / 2) * (∫ ω, |X ω 0| ^ (-α₁) ∂P) *
          (∫ ω, |X ω 1| ^ (-α₂) ∂P) * (∫ ω, |X ω 2| ^ α₃ ∂P) := by ring
    _ ≤ _ := hrep

/-! ### Section 2: Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness instantiating `proposition_1_5`, `proposition_1_6`,
`proposition_1_7_repaired`, and `proposition_1_7_of_le_two` on genuinely correlated, non-diagonal,
positive-definite multivariate Gaussian vectors in dimensions `3` and `4`. -/
theorem nonvacuity_low_dim_propositions :
    let S₃ : Matrix (Fin 3) (Fin 3) ℝ := prop17Cov (1 / 3) (1 / 4) (1 / 5)
    let S₄ : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![1, (1 / 4 : ℝ), (1 / 4 : ℝ), (1 / 4 : ℝ)],
        ![(1 / 4 : ℝ), 1, 0, 0], ![(1 / 4 : ℝ), 0, 1, 0], ![(1 / 4 : ℝ), 0, 0, 1]]
    let P₃ := multivariateGaussian 0 S₃
    let P₄ := multivariateGaussian 0 S₄
    S₃.PosDef ∧ S₄.PosDef ∧ S₃ 0 1 ≠ 0 ∧ S₄ 0 1 ≠ 0 ∧
    ((1 - (pearsonCorr (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) (fun x ↦ x 1) P₄) ^ 2) ^
        (((2 : ℕ) : ℝ) / 2) *
      (1 - (pearsonCorr (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) (fun x ↦ x 2) P₄) ^ 2) ^
        (((2 : ℕ) : ℝ) / 2) *
      (1 - (pearsonCorr (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) (fun x ↦ x 3) P₄) ^ 2) ^
        (((2 : ℕ) : ℝ) / 2) *
      (∫ x, |x 0| ^ (-(1 / 2 : ℝ)) ∂P₄) * (∫ x, |x 1| ^ ((2 : ℕ) : ℝ) ∂P₄) *
      (∫ x, |x 2| ^ ((2 : ℕ) : ℝ) ∂P₄) * (∫ x, |x 3| ^ ((2 : ℕ) : ℝ) ∂P₄) ≤
      ∫ x, |x 0| ^ (-(1 / 2 : ℝ)) * |x 1| ^ ((2 : ℕ) : ℝ) *
        |x 2| ^ ((2 : ℕ) : ℝ) * |x 3| ^ ((2 : ℕ) : ℝ) ∂P₄) ∧
    ((1 - (pearsonCorr (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) (fun x ↦ x 1) P₃) ^ 2) ^
        ((3 : ℝ) / 2) *
      (1 - (pearsonCorr (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) (fun x ↦ x 2) P₃) ^ 2) ^
        ((2 : ℝ) / 2) *
      (∫ x, |x 0| ^ (-(1 / 2 : ℝ)) ∂P₃) * (∫ x, |x 1| ^ (3 : ℝ) ∂P₃) *
      (∫ x, |x 2| ^ (2 : ℝ) ∂P₃) ≤
      ∫ x, |x 0| ^ (-(1 / 2 : ℝ)) * |x 1| ^ (3 : ℝ) * |x 2| ^ (2 : ℝ) ∂P₃ ∧
      ∫ x, |x 0| ^ (-(1 / 2 : ℝ)) * |x 1| ^ (3 : ℝ) * |x 2| ^ (2 : ℝ) ∂P₃ ≤
      ProbabilityTheory.bivariateGaussianMomentBound 3 2 *
        (∫ x, |x 0| ^ (-(1 / 2 : ℝ)) ∂P₃) * (∫ x, |x 1| ^ (3 : ℝ) ∂P₃) *
        (∫ x, |x 2| ^ (2 : ℝ) ∂P₃)) ∧
    ((S₃.det / (1 - (1 / 3 : ℝ) ^ 2)) ^ ((4 : ℝ) / 2) *
        (∫ x, |x 0| ^ (-(1 / 2 : ℝ)) ∂P₃) * (∫ x, |x 1| ^ (-(1 / 3 : ℝ)) ∂P₃) *
        (∫ x, |x 2| ^ (4 : ℝ) ∂P₃) ≤
      ∫ x, |x 0| ^ (-(1 / 2 : ℝ)) * |x 1| ^ (-(1 / 3 : ℝ)) * |x 2| ^ (4 : ℝ) ∂P₃ ∧
      ∫ x, |x 0| ^ (-(1 / 2 : ℝ)) * |x 1| ^ (-(1 / 3 : ℝ)) * |x 2| ^ (4 : ℝ) ∂P₃ ≤
      (∫ x, |x 0| ^ (-(1 / 2 : ℝ)) * |x 1| ^ (-(1 / 3 : ℝ)) ∂P₃) *
        (∫ x, |x 2| ^ (4 : ℝ) ∂P₃)) ∧
    ((S₃.det / (1 - (1 / 3 : ℝ) ^ 2)) *
        (∫ x, |x 0| ^ (-(1 / 2 : ℝ)) ∂P₃) * (∫ x, |x 1| ^ (-(1 / 3 : ℝ)) ∂P₃) *
        (∫ x, |x 2| ^ (3 / 2 : ℝ) ∂P₃) ≤
      ∫ x, |x 0| ^ (-(1 / 2 : ℝ)) * |x 1| ^ (-(1 / 3 : ℝ)) * |x 2| ^ (3 / 2 : ℝ) ∂P₃) := by
  dsimp only
  have hS₃ : (prop17Cov (1 / 3) (1 / 4) (1 / 5)).PosDef :=
    prop17Cov_posDef_of_abs_lt_one_of_det_pos (by norm_num) (by rw [prop17Cov_det]; norm_num)
  have hS₄ : (Matrix.of ![![1, (1 / 4 : ℝ), (1 / 4 : ℝ), (1 / 4 : ℝ)],
      ![(1 / 4 : ℝ), 1, 0, 0], ![(1 / 4 : ℝ), 0, 1, 0], ![(1 / 4 : ℝ), 0, 0, 1]]).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
    rw [show star x ⬝ᵥ ((Matrix.of ![![1, (1 / 4 : ℝ), (1 / 4 : ℝ), (1 / 4 : ℝ)],
        ![(1 / 4 : ℝ), 1, 0, 0], ![(1 / 4 : ℝ), 0, 1, 0], ![(1 / 4 : ℝ), 0, 0, 1]]) *ᵥ x) =
        (x 1 + x 0 / 4) ^ 2 + (x 2 + x 0 / 4) ^ 2 + (x 3 + x 0 / 4) ^ 2 +
          (13 / 16 : ℝ) * (x 0) ^ 2 by simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring]
    by_contra hle; push Not at hle
    have hx0sq : (13 / 16 : ℝ) * (x 0) ^ 2 = 0 := by
      have h1 := sq_nonneg (x 1 + x 0 / 4)
      have h2 := sq_nonneg (x 2 + x 0 / 4)
      have h3 := sq_nonneg (x 3 + x 0 / 4)
      have h0 := sq_nonneg (x 0)
      linarith
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hx1 : x 1 = 0 := by
      have h1 : (x 1 + x 0 / 4) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x 1 + x 0 / 4), sq_nonneg (x 2 + x 0 / 4), sq_nonneg (x 3 + x 0 / 4)]
      linarith [sq_eq_zero_iff.mp h1]
    have hx2 : x 2 = 0 := by
      have h2 : (x 2 + x 0 / 4) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x 1 + x 0 / 4), sq_nonneg (x 2 + x 0 / 4), sq_nonneg (x 3 + x 0 / 4)]
      linarith [sq_eq_zero_iff.mp h2]
    have hx3 : x 3 = 0 := by
      have h3 : (x 3 + x 0 / 4) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x 1 + x 0 / 4), sq_nonneg (x 2 + x 0 / 4), sq_nonneg (x 3 + x 0 / 4)]
      linarith [sq_eq_zero_iff.mp h3]
    exact hx (by ext i; fin_cases i <;> assumption)
  have hcov₃ : TauCeti.covMatrix
      ((multivariateGaussian 0 (prop17Cov (1 / 3) (1 / 4) (1 / 5))).map id) =
      prop17Cov (1 / 3) (1 / 4) (1 / 5) := by
    rw [Measure.map_id]; ext i j
    rw [TauCeti.covMatrix_apply, covariance_eval_multivariateGaussian hS₃.posSemidef]
  refine ⟨hS₃, hS₄, by simp [prop17Cov], by simp,
    proposition_1_5 IsGaussian.hasGaussianLaw_id integral_id_multivariateGaussian
      (α₁ := 1 / 2) ⟨by norm_num, by norm_num⟩ (α₂ := 2) (α₃ := 2) (α₄ := 2)
      ⟨1, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩ (by norm_num) (by norm_num) (by norm_num),
    proposition_1_6 IsGaussian.hasGaussianLaw_id integral_id_multivariateGaussian
      (α₁ := 1 / 2) (α₂ := 3) (α₃ := 2) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num),
    proposition_1_7_repaired IsGaussian.hasGaussianLaw_id integral_id_multivariateGaussian hcov₃
      (by norm_num) (α₁ := 1 / 2) (α₂ := 1 / 3) (α₃ := 4)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num),
    proposition_1_7_of_le_two IsGaussian.hasGaussianLaw_id integral_id_multivariateGaussian hcov₃
      (by norm_num) (α₁ := 1 / 2) (α₂ := 1 / 3) (α₃ := 3 / 2)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)⟩

end Papers.arxiv_2308_13740
