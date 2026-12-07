module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ghattassi, Nader Masmoudi, Eliot
   Pacherie, "Stability Analysis of a Non-Separable Mean-Field Games for Pedestrian Flow in
   Large Corridors", arXiv:2310.06449, https://arxiv.org/abs/2310.06449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2310_06449.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Linearized Fourier Symbol Diagonalization and Pointwise Decay

Spectral diagonalization of the linearized inviscid Generalized Hughes Fourier symbol $A(\xi)$,
forward-backward Fourier BVP solvability on $[0, T]$, uniform-in-$T$ exponential mode decay, and
conjugate symmetry (`arXiv:2310.06449v2`).
## Main declarations
* `thetaFreq`, `thetaLowerConst`, `exists_thetaFreq_bounds`: $\theta(\xi)$ and uniform ellipticity.
* `linearSymbol`, `eigenMatrix`, `eigenMatrixInv`, `linearSymbol_eq_conj_diag`: diagonalization.
* `linearModeU0`, `linearModeVT`, `linearFourierPsi`, `linearFourierPhi`,
  `linearFourier_solves_ode_and_bvp`: forward-backward Fourier BVP solution and uniqueness.
* `linearDecayRate`, `linearFourier_pointwise_decay`: uniform-in-$T$ exponential mode decay.
## Source correspondence
`PaperStabGMP.tex` (`arXiv:2310.06449v2`): Eq. (1.26) (`PaperStabGMP.tex:283`),
Lemma 2.3 (`PaperStabGMP.tex:732`).
## Formalization Notes
Repairs $2\theta(\xi)$ in column 2 of $P(\xi)^{-1}$ (`eigenMatrix_mul_source_ne_one`) and
$4\bar{\rho}^2\xi_1^2$ plus unit $\hat{\varphi}_T$ weight (`linearFourierPhi_source_terminal_ne`).
-/
public section
noncomputable section
namespace Papers.arxiv_2310_06449
open Complex Filter Matrix MeasureTheory Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Characteristic frequency $\theta(\xi)$ and uniform ellipticity -/
/-- Characteristic frequency $\theta(\xi)$ of the linearized inviscid symbol $A(\xi)$. -/
def thetaFreq (ρm ρbar : ℝ) (ξ : Plane) : ℝ :=
  2 * Real.sqrt (saturation ρm ρbar * ρbar * ‖ξ‖ ^ 2 - ρbar ^ 2 * ξ 0 ^ 2)
theorem thetaFreq_def (ρm ρbar : ℝ) (ξ : Plane) : thetaFreq ρm ρbar ξ =
    2 * Real.sqrt (saturation ρm ρbar * ρbar * ‖ξ‖ ^ 2 - ρbar ^ 2 * ξ 0 ^ 2) := by rfl
/-- Nonnegativity $\theta(\xi) \ge 0$ for all $\xi \in \mathbb{R}^2$. -/
theorem thetaFreq_nonneg (ρm ρbar : ℝ) (ξ : Plane) : 0 ≤ thetaFreq ρm ρbar ξ :=
  mul_nonneg zero_le_two (Real.sqrt_nonneg _)
/-- Continuity of $\xi \mapsto \theta(\xi)$ on $\mathbb{R}^2$. -/
theorem continuous_thetaFreq (ρm ρbar : ℝ) : Continuous (thetaFreq ρm ρbar) :=
  continuous_const.mul <| Real.continuous_sqrt.comp <| (continuous_const.mul
    (continuous_norm.pow 2)).sub (continuous_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).pow 2))
@[simp] theorem thetaFreq_zero (ρm ρbar : ℝ) : thetaFreq ρm ρbar 0 = 0 := by simp [thetaFreq]
@[simp] theorem thetaFreq_neg (ρm ρbar : ℝ) (ξ : Plane) :
    thetaFreq ρm ρbar (-ξ) = thetaFreq ρm ρbar ξ := by simp [thetaFreq]
/-- Elliptic form of $\theta(\xi)$ in coordinates $(\xi_1, \xi_2)$. -/
theorem thetaFreq_eq_elliptic (ρm ρbar : ℝ) (ξ : Plane) : thetaFreq ρm ρbar ξ = 2 * Real.sqrt
    (ρbar * (saturation ρm ρbar - ρbar) * ξ 0 ^ 2 + ρbar * saturation ρm ρbar * ξ 1 ^ 2) := by
  rw [thetaFreq, plane_norm_sq]; congr 2; ring
/-- Square identity for $\theta(\xi)^2$ whenever $\theta(\xi) \ne 0$. -/
theorem thetaFreq_sq_of_ne_zero {ρm ρbar : ℝ} {ξ : Plane} (hθ : thetaFreq ρm ρbar ξ ≠ 0) :
    thetaFreq ρm ρbar ξ ^ 2 = 4 * (saturation ρm ρbar * ρbar * ‖ξ‖ ^ 2 - ρbar ^ 2 * ξ 0 ^ 2) := by
  have hrad : 0 ≤ saturation ρm ρbar * ρbar * ‖ξ‖ ^ 2 - ρbar ^ 2 * ξ 0 ^ 2 := by
    by_contra hneg; push Not at hneg
    exact hθ (by rw [thetaFreq, Real.sqrt_eq_zero_of_nonpos hneg.le, mul_zero])
  rw [thetaFreq, mul_pow, Real.sq_sqrt hrad]; ring
/-- Identity $\theta(\xi)^2 + 4\bar{\rho}^2 \xi_1^2 = 4 f(\bar{\rho})\bar{\rho}\|\xi\|^2$. -/
theorem thetaFreq_sq_add_four_mul_sq {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (ξ : Plane) : thetaFreq ρm ρbar ξ ^ 2 + 4 * ρbar ^ 2 * ξ 0 ^ 2 =
      4 * saturation ρm ρbar * ρbar * ‖ξ‖ ^ 2 := by
  have hfsub : 0 < saturation ρm ρbar - ρbar := by rw [saturation_def]; linarith
  have hfsat : 0 < saturation ρm ρbar := by linarith
  rw [thetaFreq_eq_elliptic, mul_pow, Real.sq_sqrt (by positivity), plane_norm_sq]; ring
/-- Canonical ellipticity constant $c > 0$ satisfying $c\|\xi\| \le \theta(\xi) \le \|\xi\| / c$. -/
def thetaLowerConst (ρm ρbar : ℝ) : ℝ := min (2 * Real.sqrt (ρbar * (saturation ρm ρbar - ρbar)))
  (2 * Real.sqrt (ρbar * saturation ρm ρbar))⁻¹
/-- Strict positivity of `thetaLowerConst` for $0 < \bar{\rho} < \rho_m / 2$. -/
theorem thetaLowerConst_pos {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    0 < thetaLowerConst ρm ρbar := by
  have hfsub : 0 < saturation ρm ρbar - ρbar := by rw [saturation_def]; linarith
  exact lt_min (mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hρ₀ hfsub)))
    (inv_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hρ₀ (by linarith)))))
/-- Lower bound $c_\theta \|\xi\| \le \theta(\xi)$ for $0 < \bar{\rho} < \rho_m / 2$. -/
theorem thetaLowerConst_mul_norm_le {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (ξ : Plane) : thetaLowerConst ρm ρbar * ‖ξ‖ ≤ thetaFreq ρm ρbar ξ := by
  have hfsub : 0 < saturation ρm ρbar - ρbar := by rw [saturation_def]; linarith
  have h1 : 2 * Real.sqrt (ρbar * (saturation ρm ρbar - ρbar) * ‖ξ‖ ^ 2) ≤ thetaFreq ρm ρbar ξ := by
    rw [thetaFreq_eq_elliptic]; refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
    rw [plane_norm_sq]; linarith [show 0 ≤ ρbar ^ 2 * ξ 1 ^ 2 by positivity]
  refine le_trans ?_ h1; rw [Real.sqrt_mul (mul_pos hρ₀ hfsub).le, Real.sqrt_sq (norm_nonneg ξ),
    ← mul_assoc]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg ξ)
/-- Upper bound $\theta(\xi) \le \|\xi\| / c_\theta$ for $0 < \bar{\rho} < \rho_m / 2$. -/
theorem thetaFreq_le_norm_div_thetaLowerConst {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (ξ : Plane) : thetaFreq ρm ρbar ξ ≤ ‖ξ‖ / thetaLowerConst ρm ρbar := by
  have hfsat : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
  have hinv : 2 * Real.sqrt (ρbar * saturation ρm ρbar) ≤ (thetaLowerConst ρm ρbar)⁻¹ := by
    simpa using inv_anti₀ (thetaLowerConst_pos hρ₀ hρ) (min_le_right _ _)
  have h1 : thetaFreq ρm ρbar ξ ≤ 2 * Real.sqrt (ρbar * saturation ρm ρbar * ‖ξ‖ ^ 2) := by
    rw [thetaFreq_eq_elliptic]; refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
    rw [plane_norm_sq]; linarith [show 0 ≤ ρbar ^ 2 * ξ 0 ^ 2 by positivity]
  refine h1.trans ?_; rw [Real.sqrt_mul (mul_pos hρ₀ hfsat).le, Real.sqrt_sq (norm_nonneg ξ),
    ← mul_assoc, ← inv_mul_eq_div]; exact mul_le_mul_of_nonneg_right hinv (norm_nonneg ξ)
/-- Strict positivity $\theta(\xi) > 0$ for $\xi \ne 0$ when $0 < \bar{\rho} < \rho_m / 2$. -/
theorem thetaFreq_pos {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) {ξ : Plane}
    (hξ : ξ ≠ 0) : 0 < thetaFreq ρm ρbar ξ :=
  (mul_pos (thetaLowerConst_pos hρ₀ hρ) (norm_pos_iff.mpr hξ)).trans_le
    (thetaLowerConst_mul_norm_le hρ₀ hρ ξ)
/-- Equivalence $c\|\xi\| \le \theta(\xi) \le \|\xi\| / c$ for $0 < \bar{\rho} < \rho_m / 2$. -/
theorem exists_thetaFreq_bounds {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    ∃ c > 0, ∀ ξ : Plane, c * ‖ξ‖ ≤ thetaFreq ρm ρbar ξ ∧ thetaFreq ρm ρbar ξ ≤ ‖ξ‖ / c :=
  ⟨thetaLowerConst ρm ρbar, thetaLowerConst_pos hρ₀ hρ, fun ξ ↦
    ⟨thetaLowerConst_mul_norm_le hρ₀ hρ ξ, thetaFreq_le_norm_div_thetaLowerConst hρ₀ hρ ξ⟩⟩

/-! ### Linearized Fourier symbol $A(\xi)$ and spectral diagonalization -/
/-- Fourier symbol matrix $A(\xi) \in M_2(\mathbb{C})$ of the linearized inviscid system. -/
def linearSymbol (ρm ρbar : ℝ) (ξ : Plane) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 then if j = 0 then
      I * ((saturation ρm ρbar - 2 * ρbar : ℝ) : ℂ) * (ξ 0 : ℂ)
    else -(((ρbar * saturation ρm ρbar ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ))
  else if j = 0 then -(((1 / saturation ρm ρbar : ℝ) : ℂ)) else I * (saturation ρm ρbar : ℂ) * ξ 0
@[simp] theorem linearSymbol_apply (ρm ρbar : ℝ) (ξ : Plane) (i j : Fin 2) :
    linearSymbol ρm ρbar ξ i j = if i = 0 then if j = 0 then
        I * ((saturation ρm ρbar - 2 * ρbar : ℝ) : ℂ) * (ξ 0 : ℂ)
      else -(((ρbar * saturation ρm ρbar ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ))
    else if j = 0 then -(((1 / saturation ρm ρbar : ℝ) : ℂ))
      else I * (saturation ρm ρbar : ℂ) * ξ 0 := by rfl
/-- First eigenvalue $\lambda_1(\xi)$ of $A(\xi)$. -/
def lambda1 (ρm ρbar : ℝ) (ξ : Plane) : ℂ := (1 / 2 : ℂ) *
  (-(thetaFreq ρm ρbar ξ : ℂ) + 2 * I * ((saturation ρm ρbar - ρbar : ℝ) : ℂ) * (ξ 0 : ℂ))
theorem lambda1_def (ρm ρbar : ℝ) (ξ : Plane) : lambda1 ρm ρbar ξ = (1 / 2 : ℂ) *
    (-(thetaFreq ρm ρbar ξ : ℂ) + 2 * I * ((saturation ρm ρbar - ρbar : ℝ) : ℂ) * ξ 0) := by rfl
/-- Second eigenvalue $\lambda_2(\xi)$ of $A(\xi)$. -/
def lambda2 (ρm ρbar : ℝ) (ξ : Plane) : ℂ := (1 / 2 : ℂ) *
  ((thetaFreq ρm ρbar ξ : ℂ) + 2 * I * ((saturation ρm ρbar - ρbar : ℝ) : ℂ) * (ξ 0 : ℂ))
theorem lambda2_def (ρm ρbar : ℝ) (ξ : Plane) : lambda2 ρm ρbar ξ = (1 / 2 : ℂ) *
    ((thetaFreq ρm ρbar ξ : ℂ) + 2 * I * ((saturation ρm ρbar - ρbar : ℝ) : ℂ) * ξ 0) := by rfl
@[simp] theorem lambda1_re (ρm ρbar : ℝ) (ξ : Plane) :
    (lambda1 ρm ρbar ξ).re = -thetaFreq ρm ρbar ξ / 2 := by simp [lambda1]; ring
@[simp] theorem lambda2_re (ρm ρbar : ℝ) (ξ : Plane) :
    (lambda2 ρm ρbar ξ).re = thetaFreq ρm ρbar ξ / 2 := by simp [lambda2]; ring
/-- Spectral gap identity $\lambda_1(\xi) - \lambda_2(\xi) = -\theta(\xi)$. -/
theorem lambda1_sub_lambda2 (ρm ρbar : ℝ) (ξ : Plane) :
    lambda1 ρm ρbar ξ - lambda2 ρm ρbar ξ = -(thetaFreq ρm ρbar ξ : ℂ) := by
  simp only [lambda1, lambda2]; ring
/-- First eigenvector $V_1(\xi)$ of $A(\xi)$. -/
def eigenVec1 (ρm ρbar : ℝ) (ξ : Plane) : Fin 2 → ℂ :=
  ![(saturation ρm ρbar : ℂ) / 2 * ((thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * ξ 0), 1]
theorem eigenVec1_def (ρm ρbar : ℝ) (ξ : Plane) : eigenVec1 ρm ρbar ξ =
    ![(saturation ρm ρbar : ℂ) / 2 * ((thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * ξ 0), 1] :=
  by rfl
/-- Second eigenvector $V_2(\xi)$ of $A(\xi)$. -/
def eigenVec2 (ρm ρbar : ℝ) (ξ : Plane) : Fin 2 → ℂ :=
  ![(saturation ρm ρbar : ℂ) / 2 * (-(thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * ξ 0), 1]
theorem eigenVec2_def (ρm ρbar : ℝ) (ξ : Plane) : eigenVec2 ρm ρbar ξ =
    ![(saturation ρm ρbar : ℂ) / 2 * (-(thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * ξ 0), 1] :=
  by rfl
/-- Change-of-basis eigenvector matrix $P(\xi) = (V_1(\xi)\;\;V_2(\xi)) \in M_2(\mathbb{C})$. -/
def eigenMatrix (ρm ρbar : ℝ) (ξ : Plane) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if j = 0 then eigenVec1 ρm ρbar ξ i else eigenVec2 ρm ρbar ξ i
@[simp] theorem eigenMatrix_apply (ρm ρbar : ℝ) (ξ : Plane) (i j : Fin 2) : eigenMatrix ρm ρbar ξ
    i j = if j = 0 then eigenVec1 ρm ρbar ξ i else eigenVec2 ρm ρbar ξ i := by rfl
/-- Exact inverse $P(\xi)^{-1} \in M_2(\mathbb{C})$ with $2\theta(\xi)$ in column 2. -/
def eigenMatrixInv (ρm ρbar : ℝ) (ξ : Plane) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 then
    if j = 0 then 1 / ((saturation ρm ρbar : ℂ) * (thetaFreq ρm ρbar ξ : ℂ))
    else ((thetaFreq ρm ρbar ξ : ℂ) - 2 * I * (ρbar : ℂ) * ξ 0) / (2 * thetaFreq ρm ρbar ξ)
  else if j = 0 then -1 / ((saturation ρm ρbar : ℂ) * (thetaFreq ρm ρbar ξ : ℂ))
    else ((thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * ξ 0) / (2 * thetaFreq ρm ρbar ξ)
@[simp] theorem eigenMatrixInv_apply (ρm ρbar : ℝ) (ξ : Plane) (i j : Fin 2) :
    eigenMatrixInv ρm ρbar ξ i j = if i = 0 then
      if j = 0 then 1 / ((saturation ρm ρbar : ℂ) * (thetaFreq ρm ρbar ξ : ℂ))
      else ((thetaFreq ρm ρbar ξ : ℂ) - 2 * I * (ρbar : ℂ) * ξ 0) / (2 * thetaFreq ρm ρbar ξ)
    else if j = 0 then -1 / ((saturation ρm ρbar : ℂ) * (thetaFreq ρm ρbar ξ : ℂ))
      else ((thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * ξ 0) / (2 * thetaFreq ρm ρbar ξ) := by
  rfl
private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma theta_sq_complex {ρm ρbar : ℝ} {ξ : Plane} (hθ : thetaFreq ρm ρbar ξ ≠ 0) :
    (thetaFreq ρm ρbar ξ : ℂ) ^ 2 = 4 * (((ρm : ℂ) - (ρbar : ℂ)) * (ρbar : ℂ) * ((‖ξ‖ : ℂ) ^ 2) -
      (ρbar : ℂ) ^ 2 * (ξ 0 : ℂ) ^ 2) := by
  exact_mod_cast (by simpa [saturation_def] using thetaFreq_sq_of_ne_zero hθ)
private lemma mulVec_eigenVec_aux {ρm ρbar : ℝ} {ξ : Plane} (s : ℂ) (hs : s ^ 2 = 1)
    (hf : saturation ρm ρbar ≠ 0) (hθ : thetaFreq ρm ρbar ξ ≠ 0) :
    let v : Fin 2 → ℂ := ![(saturation ρm ρbar : ℂ) / 2 *
      (s * (thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)), 1]
    linearSymbol ρm ρbar ξ *ᵥ v = ((1 / 2 : ℂ) * (-s * (thetaFreq ρm ρbar ξ : ℂ) +
      2 * I * ((saturation ρm ρbar - ρbar : ℝ) : ℂ) * (ξ 0 : ℂ))) • v := by
  have hf1 : (ρm : ℂ) - (ρbar : ℂ) ≠ 0 := by exact_mod_cast (by rwa [saturation_def] at hf)
  intro v; ext i; rcases fin_two_cases i with rfl | rfl
  · simp [v, mulVec, dotProduct]; ring_nf; rw [I_sq, hs]
    linear_combination (((ρm : ℂ) - (ρbar : ℂ)) / 4) * theta_sq_complex hθ
  · simp [v, mulVec, dotProduct]; field_simp [hf1]; ring
/-- Eigenvector equation $A(\xi) V_1(\xi) = \lambda_1(\xi) V_1(\xi)$. -/
theorem linearSymbol_mulVec_eigenVec1 {ρm ρbar : ℝ} {ξ : Plane}
    (hf : saturation ρm ρbar ≠ 0) (hθ : thetaFreq ρm ρbar ξ ≠ 0) :
    linearSymbol ρm ρbar ξ *ᵥ eigenVec1 ρm ρbar ξ = lambda1 ρm ρbar ξ • eigenVec1 ρm ρbar ξ := by
  simpa [eigenVec1, lambda1] using mulVec_eigenVec_aux 1 (by norm_num) hf hθ
/-- Eigenvector equation $A(\xi) V_2(\xi) = \lambda_2(\xi) V_2(\xi)$. -/
theorem linearSymbol_mulVec_eigenVec2 {ρm ρbar : ℝ} {ξ : Plane}
    (hf : saturation ρm ρbar ≠ 0) (hθ : thetaFreq ρm ρbar ξ ≠ 0) :
    linearSymbol ρm ρbar ξ *ᵥ eigenVec2 ρm ρbar ξ = lambda2 ρm ρbar ξ • eigenVec2 ρm ρbar ξ := by
  simpa [eigenVec2, lambda2] using mulVec_eigenVec_aux (-1) (by norm_num) hf hθ
/-- Right inverse identity $P(\xi) P(\xi)^{-1} = I_2$. -/
theorem eigenMatrix_mul_inv {ρm ρbar : ℝ} {ξ : Plane}
    (hf : saturation ρm ρbar ≠ 0) (hθ : thetaFreq ρm ρbar ξ ≠ 0) :
    eigenMatrix ρm ρbar ξ * eigenMatrixInv ρm ρbar ξ = 1 := by
  have hf1 : (ρm : ℂ) - (ρbar : ℂ) ≠ 0 := by exact_mod_cast (by rwa [saturation_def] at hf)
  have hf2 : -(ρbar : ℂ) + (ρm : ℂ) ≠ 0 := fun h ↦ hf1 (by linear_combination h)
  have hθC := Complex.ofReal_ne_zero.mpr hθ; ext i j
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, eigenVec1, eigenVec2] <;> field_simp [hf1, hf2, hθC]
    <;> ring
/-- Left inverse identity $P(\xi)^{-1} P(\xi) = I_2$. -/
theorem eigenMatrixInv_mul {ρm ρbar : ℝ} {ξ : Plane}
    (hf : saturation ρm ρbar ≠ 0) (hθ : thetaFreq ρm ρbar ξ ≠ 0) :
    eigenMatrixInv ρm ρbar ξ * eigenMatrix ρm ρbar ξ = 1 :=
  mul_eq_one_comm.mp (eigenMatrix_mul_inv hf hθ)
/-- Spectral diagonalization $A(\xi) = P(\xi)\,\mathrm{diag}(\lambda_1,\lambda_2)\,P(\xi)^{-1}$. -/
theorem linearSymbol_eq_conj_diag {ρm ρbar : ℝ} {ξ : Plane}
    (hf : saturation ρm ρbar ≠ 0) (hθ : thetaFreq ρm ρbar ξ ≠ 0) :
    linearSymbol ρm ρbar ξ = eigenMatrix ρm ρbar ξ *
      Matrix.diagonal ![lambda1 ρm ρbar ξ, lambda2 ρm ρbar ξ] * eigenMatrixInv ρm ρbar ξ := by
  have hAP : linearSymbol ρm ρbar ξ * eigenMatrix ρm ρbar ξ =
      eigenMatrix ρm ρbar ξ * Matrix.diagonal ![lambda1 ρm ρbar ξ, lambda2 ρm ρbar ξ] := by
    ext i j; rcases fin_two_cases j with rfl | rfl
    · simpa [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal, mul_comm]
        using congr_fun (linearSymbol_mulVec_eigenVec1 hf hθ) i
    · simpa [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal, mul_comm]
        using congr_fun (linearSymbol_mulVec_eigenVec2 hf hθ) i
  rw [← Matrix.mul_one (linearSymbol ρm ρbar ξ), ← eigenMatrix_mul_inv hf hθ,
    ← Matrix.mul_assoc, hAP]
/-- Uncorrected literal matrix printed for $P^{-1}$ in `PaperStabGMP.tex:564-569`. -/
def eigenMatrixInvSource (ρm ρbar : ℝ) (ξ : Plane) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 then
    if j = 0 then 1 / ((saturation ρm ρbar : ℂ) * (thetaFreq ρm ρbar ξ : ℂ))
    else ((thetaFreq ρm ρbar ξ : ℂ) - 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)) / (thetaFreq ρm ρbar ξ : ℂ)
  else if j = 0 then -1 / ((saturation ρm ρbar : ℂ) * (thetaFreq ρm ρbar ξ : ℂ))
    else ((thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)) / (thetaFreq ρm ρbar ξ : ℂ)
/-- Disproof of `eigenMatrixInvSource` at $\xi = e_1$ for $0 < \bar{\rho} < \rho_m / 2$. -/
theorem eigenMatrix_mul_source_ne_one {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    (eigenMatrix ρm ρbar e1Plane * eigenMatrixInvSource ρm ρbar e1Plane) 1 1 = 2 ∧
      eigenMatrix ρm ρbar e1Plane * eigenMatrixInvSource ρm ρbar e1Plane ≠ 1 := by
  have he1 : e1Plane ≠ 0 := fun h0 ↦ by simpa using congr_arg (fun v : Plane ↦ v 0) h0
  have hθ := Complex.ofReal_ne_zero.mpr (thetaFreq_pos hρ₀ hρ he1).ne'
  have hentry : (eigenMatrix ρm ρbar e1Plane * eigenMatrixInvSource ρm ρbar e1Plane) 1 1 = 2 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, eigenVec1, eigenVec2, eigenMatrixInvSource]
    field_simp [hθ]; ring
  exact ⟨hentry, fun heq ↦ by rw [heq, Matrix.one_apply_eq] at hentry; norm_num at hentry⟩

/-! ### Forward-backward boundary system and Fourier BVP solution -/
/-- Complex denominator $\theta(\xi)(1+e^{-\theta(\xi)T}) + 2i\bar{\rho}\xi_1(1-e^{-\theta T})$. -/
def linearDenom (ρm ρbar T : ℝ) (ξ : Plane) : ℂ :=
  (thetaFreq ρm ρbar ξ : ℂ) * (1 + cexp (-(thetaFreq ρm ρbar ξ : ℂ) * (T : ℂ))) +
    2 * I * (ρbar : ℂ) * (ξ 0 : ℂ) * (1 - cexp (-(thetaFreq ρm ρbar ξ : ℂ) * (T : ℂ)))
theorem linearDenom_def (ρm ρbar T : ℝ) (ξ : Plane) : linearDenom ρm ρbar T ξ =
    (thetaFreq ρm ρbar ξ : ℂ) * (1 + cexp (-(thetaFreq ρm ρbar ξ : ℂ) * (T : ℂ))) +
      2 * I * (ρbar : ℂ) * (ξ 0 : ℂ) * (1 - cexp (-(thetaFreq ρm ρbar ξ : ℂ) * (T : ℂ))) := by rfl
/-- Uniform lower bound $\theta(\xi) \le \|\mathrm{linearDenom}(\xi)\|$ for all $T$. -/
theorem norm_linearDenom_ge (ρm ρbar T : ℝ) (ξ : Plane) :
    thetaFreq ρm ρbar ξ ≤ ‖linearDenom ρm ρbar T ξ‖ := by
  have hre : (linearDenom ρm ρbar T ξ).re =
      thetaFreq ρm ρbar ξ * (1 + Real.exp (-(thetaFreq ρm ρbar ξ * T))) := by
    simp [linearDenom, Complex.exp_re, Complex.exp_im]
  exact (by rw [hre]; nlinarith [thetaFreq_nonneg ρm ρbar ξ,
    Real.exp_pos (-(thetaFreq ρm ρbar ξ * T))] : thetaFreq ρm ρbar ξ ≤ _).trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))
/-- Nonvanishing of `linearDenom` for $\xi \ne 0$ when $0 < \bar{\rho} < \rho_m / 2$. -/
theorem linearDenom_ne_zero {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) (T : ℝ)
    {ξ : Plane} (hξ : ξ ≠ 0) : linearDenom ρm ρbar T ξ ≠ 0 :=
  norm_pos_iff.mp ((thetaFreq_pos hρ₀ hρ hξ).trans_le (norm_linearDenom_ge ρm ρbar T ξ))
/-- Forward-mode initial amplitude $\hat{u}_0(\xi)$ with repaired prefactor and unit weight. -/
def linearModeU0 (ρm ρbar T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) : ℂ :=
  (((thetaFreq ρm ρbar ξ : ℂ) ^ 2 + 4 * (ρbar : ℂ) ^ 2 * (ξ 0 : ℂ) ^ 2) *
    (cexp (-lambda2 ρm ρbar ξ * (T : ℂ)) / ((thetaFreq ρm ρbar ξ : ℂ) + 2 * I * ρbar * ξ 0) *
      φTHat ξ + 2 / ((saturation ρm ρbar : ℂ) *
        ((thetaFreq ρm ρbar ξ : ℂ) ^ 2 + 4 * (ρbar : ℂ) ^ 2 * (ξ 0 : ℂ) ^ 2)) * ψ0Hat ξ)) /
    linearDenom ρm ρbar T ξ
theorem linearModeU0_def (ρm ρbar T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) :
    linearModeU0 ρm ρbar T ψ0Hat φTHat ξ =
      (((thetaFreq ρm ρbar ξ : ℂ) ^ 2 + 4 * (ρbar : ℂ) ^ 2 * (ξ 0 : ℂ) ^ 2) *
        (cexp (-lambda2 ρm ρbar ξ * (T : ℂ)) / ((thetaFreq ρm ρbar ξ : ℂ) + 2 * I * ρbar * ξ 0) *
          φTHat ξ + 2 / ((saturation ρm ρbar : ℂ) *
            ((thetaFreq ρm ρbar ξ : ℂ) ^ 2 + 4 * (ρbar : ℂ) ^ 2 * (ξ 0 : ℂ) ^ 2)) * ψ0Hat ξ)) /
        linearDenom ρm ρbar T ξ := by rfl
/-- Backward-mode terminal amplitude $\hat{v}_T(\xi)$ with repaired prefactor and unit weight. -/
def linearModeVT (ρm ρbar T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) : ℂ :=
  (((thetaFreq ρm ρbar ξ : ℂ) ^ 2 + 4 * (ρbar : ℂ) ^ 2 * (ξ 0 : ℂ) ^ 2) *
    (φTHat ξ / ((thetaFreq ρm ρbar ξ : ℂ) - 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)) -
      2 * cexp (lambda1 ρm ρbar ξ * (T : ℂ)) / ((saturation ρm ρbar : ℂ) *
        ((thetaFreq ρm ρbar ξ : ℂ) ^ 2 + 4 * (ρbar : ℂ) ^ 2 * (ξ 0 : ℂ) ^ 2)) * ψ0Hat ξ)) /
    linearDenom ρm ρbar T ξ
theorem linearModeVT_def (ρm ρbar T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) :
    linearModeVT ρm ρbar T ψ0Hat φTHat ξ =
      (((thetaFreq ρm ρbar ξ : ℂ) ^ 2 + 4 * (ρbar : ℂ) ^ 2 * (ξ 0 : ℂ) ^ 2) *
        (φTHat ξ / ((thetaFreq ρm ρbar ξ : ℂ) - 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)) -
          2 * cexp (lambda1 ρm ρbar ξ * (T : ℂ)) / ((saturation ρm ρbar : ℂ) *
            ((thetaFreq ρm ρbar ξ : ℂ) ^ 2 + 4 * (ρbar : ℂ) ^ 2 * (ξ 0 : ℂ) ^ 2)) * ψ0Hat ξ)) /
        linearDenom ρm ρbar T ξ := by rfl
private lemma theta_pm_ne_zero {ρm ρbar : ℝ} {ξ : Plane} (hθ : thetaFreq ρm ρbar ξ ≠ 0) :
    (thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ) ≠ 0 ∧
      (thetaFreq ρm ρbar ξ : ℂ) - 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ) ≠ 0 :=
  ⟨fun h ↦ hθ (by simpa using congr_arg Complex.re h),
    fun h ↦ hθ (by simpa using congr_arg Complex.re h)⟩
private lemma theta_sq_fac (ρm ρbar : ℝ) (ξ : Plane) :
    (thetaFreq ρm ρbar ξ : ℂ) ^ 2 + 4 * (ρbar : ℂ) ^ 2 * (ξ 0 : ℂ) ^ 2 =
      ((thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)) *
        ((thetaFreq ρm ρbar ξ : ℂ) - 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)) := by ring_nf; rw [I_sq]; ring
/-- Simplified rational form of `linearModeU0` for $f(\bar{\rho}) \ne 0$ and $\theta(\xi) \ne 0$. -/
theorem linearModeU0_eq {ρm ρbar T : ℝ} {ψ0Hat φTHat : Plane → ℂ} {ξ : Plane}
    (hf : saturation ρm ρbar ≠ 0) (hθ : thetaFreq ρm ρbar ξ ≠ 0) :
    linearModeU0 ρm ρbar T ψ0Hat φTHat ξ = (2 / (saturation ρm ρbar : ℂ) * ψ0Hat ξ +
      cexp (-lambda2 ρm ρbar ξ * T) * ((thetaFreq ρm ρbar ξ : ℂ) - 2 * I * ρbar * ξ 0) * φTHat ξ) /
      linearDenom ρm ρbar T ξ := by
  obtain ⟨hp, hm⟩ := theta_pm_ne_zero hθ; have hfC := Complex.ofReal_ne_zero.mpr hf
  rw [linearModeU0, theta_sq_fac]; congr 1; field_simp [hfC, hp, hm]; ring
/-- Simplified rational form of `linearModeVT` for $f(\bar{\rho}) \ne 0$ and $\theta(\xi) \ne 0$. -/
theorem linearModeVT_eq {ρm ρbar T : ℝ} {ψ0Hat φTHat : Plane → ℂ} {ξ : Plane}
    (hf : saturation ρm ρbar ≠ 0) (hθ : thetaFreq ρm ρbar ξ ≠ 0) :
    linearModeVT ρm ρbar T ψ0Hat φTHat ξ = (-2 / (saturation ρm ρbar : ℂ) *
      cexp (lambda1 ρm ρbar ξ * T) * ψ0Hat ξ +
        ((thetaFreq ρm ρbar ξ : ℂ) + 2 * I * ρbar * ξ 0) * φTHat ξ) / linearDenom ρm ρbar T ξ := by
  obtain ⟨hp, hm⟩ := theta_pm_ne_zero hθ; have hfC := Complex.ofReal_ne_zero.mpr hf
  rw [linearModeVT, theta_sq_fac]; congr 1; field_simp [hfC, hp, hm]; ring
/-- Density Fourier mode $\hat{\psi}(\xi, t)$ on $[0, T]$. -/
def linearFourierPsi (ρm ρbar T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) (t : ℝ) : ℂ :=
  if ξ = 0 then ψ0Hat 0 else (eigenMatrix ρm ρbar ξ *ᵥ
    ![cexp (lambda1 ρm ρbar ξ * (t : ℂ)) * linearModeU0 ρm ρbar T ψ0Hat φTHat ξ,
      cexp (-lambda2 ρm ρbar ξ * ((T - t : ℝ) : ℂ)) * linearModeVT ρm ρbar T ψ0Hat φTHat ξ]) 0
theorem linearFourierPsi_def (ρm ρbar T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) (t : ℝ) :
    linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ t = if ξ = 0 then ψ0Hat 0 else (eigenMatrix ρm ρbar ξ
      *ᵥ ![cexp (lambda1 ρm ρbar ξ * (t : ℂ)) * linearModeU0 ρm ρbar T ψ0Hat φTHat ξ,
        cexp (-lambda2 ρm ρbar ξ * ((T - t : ℝ) : ℂ)) *
          linearModeVT ρm ρbar T ψ0Hat φTHat ξ]) 0 := by rfl
/-- Potential Fourier mode $\hat{\varphi}(\xi, t)$ on $[0, T]$. -/
def linearFourierPhi (ρm ρbar T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) (t : ℝ) : ℂ :=
  if ξ = 0 then φTHat 0 + ((T - t : ℝ) : ℂ) / (saturation ρm ρbar : ℂ) * ψ0Hat 0 else
    (eigenMatrix ρm ρbar ξ *ᵥ ![cexp (lambda1 ρm ρbar ξ * t) * linearModeU0 ρm ρbar T ψ0Hat φTHat ξ,
      cexp (-lambda2 ρm ρbar ξ * ((T - t : ℝ) : ℂ)) * linearModeVT ρm ρbar T ψ0Hat φTHat ξ]) 1
theorem linearFourierPhi_def (ρm ρbar T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) (t : ℝ) :
    linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ t =
      if ξ = 0 then φTHat 0 + ((T - t : ℝ) : ℂ) / (saturation ρm ρbar : ℂ) * ψ0Hat 0 else
      (eigenMatrix ρm ρbar ξ *ᵥ ![cexp (lambda1 ρm ρbar ξ * t) *
        linearModeU0 ρm ρbar T ψ0Hat φTHat ξ,
        cexp (-lambda2 ρm ρbar ξ * ((T - t : ℝ) : ℂ)) *
          linearModeVT ρm ρbar T ψ0Hat φTHat ξ]) 1 := by rfl
private lemma hasDerivAt_ofReal (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp
private lemma hasDerivAt_cexp_linear (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ cexp (a * (s : ℂ) + b)) (a * cexp (a * (t : ℂ) + b)) t := by
  convert (((hasDerivAt_ofReal t).const_mul a).add_const b).cexp using 1; ring
private lemma mul_div_comb (a b c e f d : ℂ) :
    a * (b / d) + c * (e * (f / d)) = (a * b + c * e * f) / d := by ring
private lemma mul_div_add_div (a b c d : ℂ) : a * (b / d) + c / d = (a * b + c) / d := by ring
private lemma cexp_gap_T (ρm ρbar T : ℝ) (ξ : Plane) :
    cexp (-lambda2 ρm ρbar ξ * (T : ℂ)) * cexp (lambda1 ρm ρbar ξ * (T : ℂ)) =
      cexp (-(thetaFreq ρm ρbar ξ : ℂ) * (T : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; linear_combination (T : ℂ) * lambda1_sub_lambda2 ρm ρbar ξ
private lemma cexp_gap_T' (ρm ρbar T : ℝ) (ξ : Plane) :
    cexp (lambda1 ρm ρbar ξ * (T : ℂ)) * cexp (-lambda2 ρm ρbar ξ * (T : ℂ)) =
      cexp (-(thetaFreq ρm ρbar ξ : ℂ) * (T : ℂ)) := by rw [mul_comm]; exact cexp_gap_T ρm ρbar T ξ
/-- Time derivative of $(\hat{\psi}(\xi, t), \hat{\varphi}(\xi, t))$ at all $t$ and $\xi$. -/
theorem linearFourier_hasDerivAt {ρm ρbar T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ![linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ s,
        linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ s])
      (linearSymbol ρm ρbar ξ *ᵥ ![linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ t,
        linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ t]) t := by
  have hf : saturation ρm ρbar ≠ 0 := by rw [saturation_def]; linarith
  rw [hasDerivAt_pi]; rcases eq_or_ne ξ 0 with rfl | hξ
  · intro i; rcases fin_two_cases i with rfl | rfl
    · simpa [linearFourierPsi, linearFourierPhi, mulVec, dotProduct] using
        hasDerivAt_const t (ψ0Hat 0)
    · let a0 : ℂ := -(ψ0Hat 0 / (saturation ρm ρbar : ℂ))
      let c0 : ℂ := φTHat 0 + (T : ℂ) / (saturation ρm ρbar : ℂ) * ψ0Hat 0
      have hfn : linearFourierPhi ρm ρbar T ψ0Hat φTHat 0 = fun s : ℝ ↦ a0 * s + c0 := by
        ext s; simp [linearFourierPhi, a0, c0]; ring
      change HasDerivAt (linearFourierPhi ρm ρbar T ψ0Hat φTHat 0) _ t; rw [hfn]
      convert (((hasDerivAt_ofReal t).const_mul a0).add_const c0) using 1
      simp [linearFourierPsi, mulVec, dotProduct, a0]; ring
  · have hθ := (thetaFreq_pos hρ₀ hρ hξ).ne'
    let u0 := linearModeU0 ρm ρbar T ψ0Hat φTHat ξ; let vT := linearModeVT ρm ρbar T ψ0Hat φTHat ξ
    let lam1 := lambda1 ρm ρbar ξ; let lam2 := lambda2 ρm ρbar ξ
    have hdu : HasDerivAt (fun s : ℝ ↦ cexp (lam1 * (s : ℂ)) * u0) (lam1 * (cexp (lam1 * t) * u0))
        t := by simpa [mul_assoc] using (hasDerivAt_cexp_linear lam1 0 t).mul_const u0
    have hdv : HasDerivAt (fun s : ℝ ↦ cexp (-lam2 * ((T - s : ℝ) : ℂ)) * vT)
        (lam2 * (cexp (-lam2 * ((T - t : ℝ) : ℂ)) * vT)) t := by
      have heq : (fun s : ℝ ↦ cexp (-lam2 * ((T - s : ℝ) : ℂ)) * vT) =
          fun s : ℝ ↦ cexp (lam2 * s + -lam2 * T) * vT := by ext s; congr 2; push_cast; ring
      rw [heq]; convert (hasDerivAt_cexp_linear lam2 (-lam2 * (T : ℂ)) t).mul_const vT using 1
      rw [show lam2 * (t : ℂ) + -lam2 * (T : ℂ) = -lam2 * ((T - t : ℝ) : ℂ) by push_cast; ring]
      ring
    have hAP : linearSymbol ρm ρbar ξ *ᵥ (eigenMatrix ρm ρbar ξ *ᵥ
        ![cexp (lam1 * t) * u0, cexp (-lam2 * ((T - t : ℝ) : ℂ)) * vT]) = eigenMatrix ρm ρbar ξ *ᵥ
        ![lam1 * (cexp (lam1 * t) * u0), lam2 * (cexp (-lam2 * ((T - t : ℝ) : ℂ)) * vT)] := by
      rw [linearSymbol_eq_conj_diag hf hθ, mulVec_mulVec, Matrix.mul_assoc,
        eigenMatrixInv_mul hf hθ, Matrix.mul_one, ← mulVec_mulVec]; congr 1; ext j
      rcases fin_two_cases j with rfl | rfl <;>
        simp [mulVec, dotProduct, Matrix.diagonal, lam1, lam2]
    intro i; have hfn : (fun s : ℝ ↦ ![linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ s,
        linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ s] i) = fun s : ℝ ↦ eigenMatrix ρm ρbar ξ i 0 *
        (cexp (lam1 * s) * u0) + eigenMatrix ρm ρbar ξ i 1 *
          (cexp (-lam2 * ((T - s : ℝ) : ℂ)) * vT) := by
      ext s; rcases fin_two_cases i with rfl | rfl <;>
        simp [linearFourierPsi, linearFourierPhi, hξ, mulVec, dotProduct, u0, vT, lam1, lam2]
    rw [hfn]; convert (hdu.const_mul _).add (hdv.const_mul _) using 1
    have hAPi := congr_fun hAP i
    rcases fin_two_cases i with rfl | rfl <;>
      simpa [linearFourierPsi, linearFourierPhi, hξ, mulVec, dotProduct, u0, vT, lam1, lam2] using
        hAPi
/-- Initial condition $\hat{\psi}(\xi, 0) = \hat{\psi}_0(\xi)$ for all $\xi \in \mathbb{R}^2$. -/
theorem linearFourierPsi_zero_time {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) :
    linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ 0 = ψ0Hat ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ; · simp [linearFourierPsi]
  have hf : saturation ρm ρbar ≠ 0 := by rw [saturation_def]; linarith
  have hfC := Complex.ofReal_ne_zero.mpr hf; have hθ := (thetaFreq_pos hρ₀ hρ hξ).ne'
  simp only [linearFourierPsi, hξ, reduceIte, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul, sub_zero, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, eigenMatrix_apply, one_ne_zero, eigenVec1, eigenVec2,
    linearModeU0_eq hf hθ, linearModeVT_eq hf hθ]
  rw [mul_div_comb, div_eq_iff (linearDenom_ne_zero hρ₀ hρ T hξ), linearDenom]
  have hsf : (saturation ρm ρbar : ℂ) * (2 / (saturation ρm ρbar : ℂ)) = 2 := by field_simp [hfC]
  have hsf' : (saturation ρm ρbar : ℂ) * (-2 / (saturation ρm ρbar : ℂ)) = -2 := by field_simp [hfC]
  let qn := -(thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)
  linear_combination (((thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)) * ψ0Hat ξ / 2) *
    hsf + (qn * cexp (-lambda2 ρm ρbar ξ * (T : ℂ)) * cexp (lambda1 ρm ρbar ξ * (T : ℂ)) *
      ψ0Hat ξ / 2) * hsf' - (qn * ψ0Hat ξ) * cexp_gap_T ρm ρbar T ξ
/-- Terminal condition $\hat{\varphi}(\xi, T) = \hat{\varphi}_T(\xi)$ for all $\xi$. -/
theorem linearFourierPhi_terminal_time {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) :
    linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ T = φTHat ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ; · simp [linearFourierPhi]
  have hf : saturation ρm ρbar ≠ 0 := by rw [saturation_def]; linarith
  have hθ := (thetaFreq_pos hρ₀ hρ hξ).ne'
  simp only [linearFourierPhi, hξ, reduceIte, sub_self, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, eigenMatrix_apply, one_ne_zero, eigenVec1, eigenVec2,
    linearModeU0_eq hf hθ, linearModeVT_eq hf hθ]
  rw [mul_div_add_div, div_eq_iff (linearDenom_ne_zero hρ₀ hρ T hξ), linearDenom]
  linear_combination (((thetaFreq ρm ρbar ξ : ℂ) - 2 * I * ρbar * ξ 0) * φTHat ξ) *
    cexp_gap_T' ρm ρbar T ξ
private lemma scalar_exp_ode_Icc {T : ℝ} (hT : 0 < T) (lam : ℂ) {f : ℝ → ℂ}
    (hcont : ContinuousOn f (Icc 0 T)) (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt f (lam * f t) t)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    f t = cexp (lam * ((t - s : ℝ) : ℂ)) * f s := by
  let g : ℝ → ℂ := fun r ↦ cexp (-lam * (r : ℂ)) * f r
  have hg_c : ContinuousOn g (Icc 0 T) := (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul hcont
  have hg_d : ∀ r ∈ Ioo 0 T, HasDerivAt g 0 r := fun r hr ↦ by
    have he := hasDerivAt_cexp_linear (-lam) 0 r; simp only [add_zero] at he
    convert he.mul (hderiv r hr) using 1; ring
  have hopen : ∀ r ∈ Ioo 0 T, g r = g (T / 2) := fun r hr ↦ isOpen_Ioo.is_const_of_deriv_eq_zero
    isPreconnected_Ioo (fun u hu ↦ (hg_d u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hg_d u hu).deriv) hr ⟨by linarith, by linarith⟩
  have hall : ∀ r ∈ Icc 0 T, g r = g (T / 2) := fun r hr ↦ by
    have _ : (𝓝[Ioo 0 T] r).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp ((closure_Ioo hT.ne).symm ▸ hr)
    exact tendsto_nhds_unique ((hg_c r hr).mono Ioo_subset_Icc_self) (tendsto_const_nhds.congr'
      (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun u hu ↦ (hopen u hu).symm)))
  calc f t = cexp (lam * (t : ℂ)) * g t := by simp only [g, ← mul_assoc, ← Complex.exp_add]; simp
    _ = cexp (lam * ((t - s : ℝ) : ℂ)) * f s := by
      rw [(hall t ht).trans (hall s hs).symm]; simp only [g, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
/-- Uniqueness on $[0, T]$ for any continuous trajectory solving the Fourier BVP for $\xi \ne 0$. -/
theorem linearFourier_unique {ρm ρbar T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) (hT : 0 < T)
    {ψ0Hat φTHat : Plane → ℂ} {ξ : Plane} (hξ : ξ ≠ 0) {y : ℝ → Fin 2 → ℂ}
    (hcont : ContinuousOn y (Icc 0 T))
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt y (linearSymbol ρm ρbar ξ *ᵥ y t) t)
    (hy0 : y 0 0 = ψ0Hat ξ) (hyT : y T 1 = φTHat ξ) :
    ∀ t ∈ Icc 0 T, y t = ![linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ t,
        linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ t] := by
  let yRef : ℝ → Fin 2 → ℂ := fun t ↦
    ![linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ t, linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ t]
  let w : ℝ → Fin 2 → ℂ := fun t ↦ y t - yRef t
  have hyRef_d := linearFourier_hasDerivAt (T := T) hρ₀ hρ ψ0Hat φTHat ξ
  have hw_cont : ContinuousOn w (Icc 0 T) :=
    hcont.sub (continuous_iff_continuousAt.mpr fun t ↦ (hyRef_d t).continuousAt).continuousOn
  have hw_ode : ∀ t ∈ Ioo 0 T, HasDerivAt w (linearSymbol ρm ρbar ξ *ᵥ w t) t := fun t ht ↦ by
    convert (hode t ht).sub (hyRef_d t) using 1; dsimp [w, yRef]; rw [mulVec_sub]
  have hw0 : w 0 0 = 0 := by
    change y 0 0 - _ = 0; simp [yRef, hy0, linearFourierPsi_zero_time hρ₀ hρ T]
  have hwT : w T 1 = 0 := by
    change y T 1 - _ = 0; simp [yRef, hyT, linearFourierPhi_terminal_time hρ₀ hρ T]
  suffices hzero : ∀ t ∈ Icc 0 T, w t = 0 from fun t ht ↦ sub_eq_zero.mp (hzero t ht)
  have hf : saturation ρm ρbar ≠ 0 := by rw [saturation_def]; linarith
  have hθ := (thetaFreq_pos hρ₀ hρ hξ).ne'; let Pinv := eigenMatrixInv ρm ρbar ξ
  let z : Fin 2 → ℝ → ℂ := fun j t ↦ Pinv j 0 * w t 0 + Pinv j 1 * w t 1
  have hPinvA : Pinv * linearSymbol ρm ρbar ξ =
      Matrix.diagonal ![lambda1 ρm ρbar ξ, lambda2 ρm ρbar ξ] * Pinv := by
    rw [linearSymbol_eq_conj_diag hf hθ, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      eigenMatrixInv_mul hf hθ, Matrix.one_mul]
  have hz_c (j : Fin 2) : ContinuousOn (z j) (Icc 0 T) :=
    (continuousOn_const.mul ((continuous_apply 0).comp_continuousOn hw_cont)).add
      (continuousOn_const.mul ((continuous_apply 1).comp_continuousOn hw_cont))
  have hz_d (j : Fin 2) : ∀ t ∈ Ioo 0 T,
      HasDerivAt (z j) (![lambda1 ρm ρbar ξ, lambda2 ρm ρbar ξ] j * z j t) t := fun t ht ↦ by
    have hvec : (Pinv *ᵥ (linearSymbol ρm ρbar ξ *ᵥ w t)) j =
        ![lambda1 ρm ρbar ξ, lambda2 ρm ρbar ξ] j * z j t := by
      rw [mulVec_mulVec, hPinvA, ← mulVec_mulVec]
      rcases fin_two_cases j with rfl | rfl <;> simp [z, mulVec, dotProduct, Matrix.diagonal]
    convert (((hasDerivAt_pi.mp (hw_ode t ht)) 0).const_mul (Pinv j 0)).add
      (((hasDerivAt_pi.mp (hw_ode t ht)) 1).const_mul (Pinv j 1)) using 1
    simpa [mulVec, dotProduct] using hvec.symm
  have hw_rec : ∀ t ∈ Icc 0 T, w t = eigenMatrix ρm ρbar ξ *ᵥ
      ![cexp (lambda1 ρm ρbar ξ * t) * z 0 0,
        cexp (-lambda2 ρm ρbar ξ * ((T - t : ℝ) : ℂ)) * z 1 T] := fun t ht ↦ by
    have hu := scalar_exp_ode_Icc hT (lambda1 ρm ρbar ξ) (hz_c 0) (hz_d 0) ht ⟨le_rfl, hT.le⟩
    have hv := scalar_exp_ode_Icc hT (lambda2 ρm ρbar ξ) (hz_c 1) (hz_d 1) ht ⟨hT.le, le_rfl⟩
    have huv : ![cexp (lambda1 ρm ρbar ξ * t) * z 0 0,
        cexp (-lambda2 ρm ρbar ξ * ((T - t : ℝ) : ℂ)) * z 1 T] = Pinv *ᵥ w t := by
      ext i; rcases fin_two_cases i with rfl | rfl
      · simpa [z, mulVec, dotProduct] using hu.symm
      · rw [show lambda2 ρm ρbar ξ * ((t - T : ℝ) : ℂ) =
          -lambda2 ρm ρbar ξ * ((T - t : ℝ) : ℂ) by push_cast; ring] at hv
        simpa [z, mulVec, dotProduct] using hv.symm
    rw [huv, mulVec_mulVec, eigenMatrix_mul_inv hf hθ, one_mulVec]
  have hb0 : eigenMatrix ρm ρbar ξ 0 0 * z 0 0 +
      eigenMatrix ρm ρbar ξ 0 1 * (cexp (-lambda2 ρm ρbar ξ * T) * z 1 T) = 0 := by
    have h0 := congr_fun (hw_rec 0 ⟨le_rfl, hT.le⟩) 0; rw [hw0] at h0
    simpa [mulVec, dotProduct] using h0.symm
  have hbT : cexp (lambda1 ρm ρbar ξ * T) * z 0 0 + z 1 T = 0 := by
    have h1 := congr_fun (hw_rec T ⟨hT.le, le_rfl⟩) 1; rw [hwT] at h1
    simpa [mulVec, dotProduct, eigenVec1, eigenVec2] using h1.symm
  have hvT_eq : z 1 T = -cexp (lambda1 ρm ρbar ξ * T) * z 0 0 := by linear_combination hbT
  have hu0_zero : z 0 0 = 0 := by
    have hfC := Complex.ofReal_ne_zero.mpr hf; have hden := linearDenom_ne_zero hρ₀ hρ T hξ
    simp only [eigenMatrix_apply, Fin.isValue, one_ne_zero, reduceIte, eigenVec1, eigenVec2,
      Matrix.cons_val_zero, hvT_eq] at hb0
    have hprod : ((saturation ρm ρbar : ℂ) / 2 * linearDenom ρm ρbar T ξ) * z 0 0 = 0 := by
      rw [linearDenom]; linear_combination hb0 + ((saturation ρm ρbar : ℂ) / 2 *
        (-(thetaFreq ρm ρbar ξ : ℂ) + 2 * I * ρbar * ξ 0) * z 0 0) * cexp_gap_T ρm ρbar T ξ
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (div_ne_zero hfC two_ne_zero) hden)
  intro t ht; rw [hw_rec t ht, hvT_eq, hu0_zero]
  ext i; rcases fin_two_cases i with rfl | rfl <;> simp [mulVec, dotProduct]
/-- Existence and uniqueness for the $2 \times 2$ Fourier BVP on $[0, T]$ for $\xi \ne 0$. -/
theorem linearFourier_solves_ode_and_bvp {ρm ρbar T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hT : 0 < T) (ψ0Hat φTHat : Plane → ℂ) {ξ : Plane} (hξ : ξ ≠ 0) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ![linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ s,
        linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ s])
      (linearSymbol ρm ρbar ξ *ᵥ ![linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ t,
        linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ t]) t) ∧
    linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ 0 = ψ0Hat ξ ∧
    linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ T = φTHat ξ ∧
    (∀ y : ℝ → Fin 2 → ℂ, ContinuousOn y (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, HasDerivAt y (linearSymbol ρm ρbar ξ *ᵥ y t) t) → y 0 0 = ψ0Hat ξ →
      y T 1 = φTHat ξ → ∀ t ∈ Icc 0 T, y t = ![linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ t,
        linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ t]) :=
  ⟨linearFourier_hasDerivAt hρ₀ hρ ψ0Hat φTHat ξ, linearFourierPsi_zero_time hρ₀ hρ T ψ0Hat φTHat ξ,
    linearFourierPhi_terminal_time hρ₀ hρ T ψ0Hat φTHat ξ,
    fun _y hcont hode hy0 hyT ↦ linearFourier_unique hρ₀ hρ hT hξ hcont hode hy0 hyT⟩
/-- Uncorrected literal formula for $\hat{u}_0(\xi)$ printed in `PaperStabGMP.tex:609-613`. -/
def linearModeU0Source (ρm ρbar T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) : ℂ :=
  (((thetaFreq ρm ρbar ξ : ℂ) ^ 2 + 4 * (ρbar : ℂ) * (ξ 0 : ℂ) ^ 2) *
    (2 * cexp (-lambda2 ρm ρbar ξ * T) / ((thetaFreq ρm ρbar ξ : ℂ) + 2 * I * ρbar * ξ 0) * φTHat ξ
      + 2 / ((saturation ρm ρbar : ℂ) *
        ((thetaFreq ρm ρbar ξ : ℂ) ^ 2 + 4 * (ρbar : ℂ) ^ 2 * (ξ 0 : ℂ) ^ 2)) * ψ0Hat ξ)) /
    linearDenom ρm ρbar T ξ
/-- Uncorrected literal formula for $\hat{v}_T(\xi)$ printed in `PaperStabGMP.tex:615-619`. -/
def linearModeVTSource (ρm ρbar T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) : ℂ :=
  (((thetaFreq ρm ρbar ξ : ℂ) ^ 2 + 4 * (ρbar : ℂ) * (ξ 0 : ℂ) ^ 2) *
    (2 * φTHat ξ / ((thetaFreq ρm ρbar ξ : ℂ) - 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)) -
      2 * cexp (lambda1 ρm ρbar ξ * (T : ℂ)) / ((saturation ρm ρbar : ℂ) *
        ((thetaFreq ρm ρbar ξ : ℂ) ^ 2 + 4 * (ρbar : ℂ) ^ 2 * (ξ 0 : ℂ) ^ 2)) * ψ0Hat ξ)) /
    linearDenom ρm ρbar T ξ
/-- Disproof of `linearModeU0Source` and `linearModeVTSource` at $\xi = e_2$. -/
theorem linearFourierPhi_source_terminal_ne {ρm ρbar T : ℝ} (hρ₀ : 0 < ρbar)
    (hρ : ρbar < ρm / 2) (hT : 0 < T) :
    let ψ0Hat : Plane → ℂ := 0; let φTHat : Plane → ℂ := fun _ ↦ 1
    let φSourceT := (eigenMatrix ρm ρbar e2Plane *ᵥ
      ![cexp (lambda1 ρm ρbar e2Plane * T) * linearModeU0Source ρm ρbar T ψ0Hat φTHat e2Plane,
        cexp (-lambda2 ρm ρbar e2Plane * ((T - T : ℝ) : ℂ)) *
          linearModeVTSource ρm ρbar T ψ0Hat φTHat e2Plane]) 1
    φSourceT = 2 ∧ φSourceT ≠ φTHat e2Plane := by
  have he2 : e2Plane ≠ 0 := fun h0 ↦ by simpa using congr_arg (fun v : Plane ↦ v 1) h0
  have hθ := Complex.ofReal_ne_zero.mpr (thetaFreq_pos hρ₀ hρ he2).ne'
  have hden := linearDenom_ne_zero hρ₀ hρ T he2; have _ := hT; intro ψ0Hat φTHat φSourceT
  have hval : φSourceT = 2 := by
    simp only [φSourceT, ψ0Hat, φTHat, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_mul, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, eigenMatrix_apply, one_ne_zero, reduceIte, eigenVec1, eigenVec2,
      linearModeU0Source, linearModeVTSource, Pi.zero_apply, e2Plane_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero, mul_one]
    rw [mul_div_add_div, div_eq_iff hden, linearDenom, e2Plane_zero]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
    have hu : (thetaFreq ρm ρbar e2Plane : ℂ) ^ 2 *
        (2 * cexp (-lambda2 ρm ρbar e2Plane * T) / thetaFreq ρm ρbar e2Plane) =
        2 * thetaFreq ρm ρbar e2Plane * cexp (-lambda2 ρm ρbar e2Plane * T) := by
      field_simp [hθ]
    have hv : (thetaFreq ρm ρbar e2Plane : ℂ) ^ 2 * (2 / thetaFreq ρm ρbar e2Plane) =
        2 * thetaFreq ρm ρbar e2Plane := by field_simp [hθ]
    rw [hu, hv]
    linear_combination 2 * (thetaFreq ρm ρbar e2Plane : ℂ) * cexp_gap_T' ρm ρbar T e2Plane
  exact ⟨hval, by rw [hval]; dsimp [φTHat]; norm_num⟩

/-! ### Uniform-in-$T$ pointwise Fourier decay and conjugate symmetry -/
/-- Canonical exponential decay rate $c(\rho_m, \bar{\rho}) = c_\theta(\rho_m, \bar{\rho}) / 2$. -/
def linearDecayRate (ρm ρbar : ℝ) : ℝ := thetaLowerConst ρm ρbar / 2
theorem linearDecayRate_def (ρm ρbar : ℝ) :
    linearDecayRate ρm ρbar = thetaLowerConst ρm ρbar / 2 := by rfl
/-- Strict positivity of `linearDecayRate` for $0 < \bar{\rho} < \rho_m / 2$. -/
theorem linearDecayRate_pos {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    0 < linearDecayRate ρm ρbar := half_pos (thetaLowerConst_pos hρ₀ hρ)
private lemma norm_theta_pm_two_I_le {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (ξ : Plane) : ‖(thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)‖ ≤
      (1 / thetaLowerConst ρm ρbar + 2 * ρbar) * ‖ξ‖ ∧
    ‖(thetaFreq ρm ρbar ξ : ℂ) - 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)‖ ≤
      (1 / thetaLowerConst ρm ρbar + 2 * ρbar) * ‖ξ‖ := by
  have hξ0 : |ξ 0| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 0
  have h2I : ‖2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)‖ ≤ 2 * ρbar * ‖ξ‖ :=
    (by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ₀] : _ = 2 * ρbar * |ξ 0|).le.trans
      (mul_le_mul_of_nonneg_left hξ0 (by positivity))
  have hθC : ‖(thetaFreq ρm ρbar ξ : ℂ)‖ ≤ (1 / thetaLowerConst ρm ρbar) * ‖ξ‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (thetaFreq_nonneg ρm ρbar ξ),
      one_div_mul_eq_div]; exact thetaFreq_le_norm_div_thetaLowerConst hρ₀ hρ ξ
  exact ⟨(norm_add_le _ _).trans (by linarith), (norm_sub_le _ _).trans (by linarith)⟩
private lemma cexp_lambda_decay_le {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (ξ : Plane) {s : ℝ} (hs : 0 ≤ s) :
    ‖cexp (lambda1 ρm ρbar ξ * (s : ℂ))‖ ≤ Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * s) ∧
      ‖cexp (-lambda2 ρm ρbar ξ * (s : ℂ))‖ ≤ Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * s) := by
  have hθ := thetaLowerConst_mul_norm_le hρ₀ hρ ξ
  constructor <;> rw [Complex.norm_exp] <;> refine Real.exp_le_exp.mpr ?_
  · have hre : (lambda1 ρm ρbar ξ * (s : ℂ)).re = -thetaFreq ρm ρbar ξ / 2 * s := by simp
    rw [hre, linearDecayRate]; nlinarith
  · have hre : (-lambda2 ρm ρbar ξ * (s : ℂ)).re = -thetaFreq ρm ρbar ξ / 2 * s := by simp; ring
    rw [hre, linearDecayRate]; nlinarith
/-- Explicit constant bounding $\|\xi\| |\hat{u}_0(\xi)|$ and $\|\xi\| |\hat{v}_T(\xi)|$. -/
def linearModeBoundConst (ρm ρbar : ℝ) : ℝ :=
  max (2 / (saturation ρm ρbar * thetaLowerConst ρm ρbar))
    ((1 / thetaLowerConst ρm ρbar + 2 * ρbar) / thetaLowerConst ρm ρbar)
private lemma mul_div_mode_bound {ρm ρbar D w N : ℝ} (a b : ℝ) (hρ₀ : 0 < ρbar)
    (hf : 0 < saturation ρm ρbar) (hc : 0 < thetaLowerConst ρm ρbar) (hw : 0 < w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : thetaLowerConst ρm ρbar * w ≤ D)
    (hN : N ≤ (2 / saturation ρm ρbar) * a + (1 / thetaLowerConst ρm ρbar + 2 * ρbar) * w * b) :
    w * (N / D) ≤ linearModeBoundConst ρm ρbar * (a + w * b) := by
  let c1 := 2 / (saturation ρm ρbar * thetaLowerConst ρm ρbar)
  let c2 := (1 / thetaLowerConst ρm ρbar + 2 * ρbar) / thetaLowerConst ρm ρbar
  have hdiv : w * (N / D) ≤
      w * ((2 / saturation ρm ρbar) * a + (1 / thetaLowerConst ρm ρbar + 2 * ρbar) * w * b) /
        (thetaLowerConst ρm ρbar * w) := by
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hN hw.le) (mul_pos hc hw) hD
  have h1 : w * (N / D) ≤ c1 * a + c2 * (w * b) :=
    hdiv.trans_eq (by dsimp [c1, c2]; field_simp [hf.ne', hc.ne', hw.ne'])
  rw [linearModeBoundConst]; nlinarith [mul_le_mul_of_nonneg_right (le_max_left c1 c2) ha,
    mul_le_mul_of_nonneg_right (le_max_right c1 c2) (mul_nonneg hw.le hb)]
/-- Uniform-in-$T$ bound on $\|\xi\| |\hat{u}_0(\xi)|$. -/
theorem norm_mul_linearModeU0_le {ρm ρbar T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hT : 0 ≤ T) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) :
    ‖ξ‖ * ‖linearModeU0 ρm ρbar T ψ0Hat φTHat ξ‖ ≤ linearModeBoundConst ρm ρbar *
      (‖ψ0Hat ξ‖ + Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * T) * (‖ξ‖ * ‖φTHat ξ‖)) := by
  have hf : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
  have hc := thetaLowerConst_pos hρ₀ hρ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [norm_zero, zero_mul]
    exact mul_nonneg (le_trans (by positivity) (le_max_left _ _)) (by positivity)
  rw [linearModeU0_eq hf.ne' (thetaFreq_pos hρ₀ hρ hξ).ne', norm_div]
  refine (mul_div_mode_bound ‖ψ0Hat ξ‖ (Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * T) * ‖φTHat ξ‖)
    hρ₀ hf hc (norm_pos_iff.mpr hξ) (norm_nonneg _) (by positivity)
    ((thetaLowerConst_mul_norm_le hρ₀ hρ ξ).trans (norm_linearDenom_ge ρm ρbar T ξ)) ?_).trans_eq
    (by ring)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf]
  · rw [norm_mul, norm_mul]; exact (mul_le_mul_of_nonneg_right
      (mul_le_mul (cexp_lambda_decay_le hρ₀ hρ ξ hT).2 (norm_theta_pm_two_I_le hρ₀ hρ ξ).2
        (norm_nonneg _) (Real.exp_nonneg _)) (norm_nonneg (φTHat ξ))).trans_eq (by ring)
/-- Uniform-in-$T$ bound on $\|\xi\| |\hat{v}_T(\xi)|$. -/
theorem norm_mul_linearModeVT_le {ρm ρbar T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hT : 0 ≤ T) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) :
    ‖ξ‖ * ‖linearModeVT ρm ρbar T ψ0Hat φTHat ξ‖ ≤ linearModeBoundConst ρm ρbar *
      (Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * T) * ‖ψ0Hat ξ‖ + ‖ξ‖ * ‖φTHat ξ‖) := by
  have hf : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
  have hc := thetaLowerConst_pos hρ₀ hρ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [norm_zero, zero_mul]
    exact mul_nonneg (le_trans (by positivity) (le_max_left _ _)) (by positivity)
  rw [linearModeVT_eq hf.ne' (thetaFreq_pos hρ₀ hρ hξ).ne', norm_div]
  refine mul_div_mode_bound (Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * T) * ‖ψ0Hat ξ‖) ‖φTHat ξ‖
    hρ₀ hf hc (norm_pos_iff.mpr hξ) (by positivity) (norm_nonneg _)
    ((thetaLowerConst_mul_norm_le hρ₀ hρ ξ).trans (norm_linearDenom_ge ρm ρbar T ξ)) ?_
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hf]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (cexp_lambda_decay_le hρ₀ hρ ξ hT).1 (by positivity)) (norm_nonneg _)).trans_eq (by ring)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_theta_pm_two_I_le hρ₀ hρ ξ).1
      (norm_nonneg _)
/-- Explicit uniform-in-$T$ pointwise Fourier decay bound with canonical rate `linearDecayRate`. -/
theorem linearFourier_pointwise_decay_rate {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    ∃ K > 0, ∀ {T : ℝ}, 0 < T → ∀ {t : ℝ}, t ∈ Icc 0 T →
      ∀ (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane),
        ‖linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ t‖ +
            ‖ξ‖ * ‖linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ t‖ ≤
          K * (Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * t) * ‖ψ0Hat ξ‖ +
            Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * (T - t)) * (‖ξ‖ * ‖φTHat ξ‖)) := by
  have hf : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
  have hcθ := thetaLowerConst_pos hρ₀ hρ; have hc := linearDecayRate_pos hρ₀ hρ
  let A : ℝ := saturation ρm ρbar / 2 * (1 / thetaLowerConst ρm ρbar + 2 * ρbar)
  let K : ℝ := max 1 (2 * (A + 1) * linearModeBoundConst ρm ρbar)
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {T} hT {t} ht ψ0Hat φTHat ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hK1 : 1 ≤ K := le_max_left _ _
    simp only [linearFourierPsi, reduceIte, norm_zero, zero_mul, add_zero, neg_mul, mul_zero,
      Real.exp_zero, one_mul]; nlinarith [norm_nonneg (ψ0Hat 0)]
  have hA_nn : 0 ≤ A := by positivity
  have hexp1 := (cexp_lambda_decay_le hρ₀ hρ ξ ht.1).1
  have hexp2 := (cexp_lambda_decay_le hρ₀ hρ ξ (sub_nonneg.mpr ht.2)).2
  let u0 := linearModeU0 ρm ρbar T ψ0Hat φTHat ξ; let vT := linearModeVT ρm ρbar T ψ0Hat φTHat ξ
  let E1 := Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * t)
  let E2 := Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * (T - t))
  let B := E1 * ‖ψ0Hat ξ‖ + E2 * (‖ξ‖ * ‖φTHat ξ‖)
  have hP0 (j : Fin 2) : ‖eigenMatrix ρm ρbar ξ 0 j‖ ≤ A * ‖ξ‖ := by
    rcases fin_two_cases j with rfl | rfl
    · simp only [eigenMatrix_apply, Fin.isValue, reduceIte, eigenVec1, Matrix.cons_val_zero]
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf,
        Complex.norm_ofNat]; have h := (norm_theta_pm_two_I_le hρ₀ hρ ξ).1; dsimp [A]; nlinarith
    · rw [show eigenMatrix ρm ρbar ξ 0 1 = -((saturation ρm ρbar : ℂ) / 2 *
          ((thetaFreq ρm ρbar ξ : ℂ) - 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ))) by
        simp only [eigenMatrix_apply, Fin.isValue, one_ne_zero, reduceIte, eigenVec2,
          Matrix.cons_val_zero]; ring, norm_neg, norm_mul, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hf, Complex.norm_ofNat]
      have h := (norm_theta_pm_two_I_le hρ₀ hρ ξ).2; dsimp [A]; nlinarith
  have hpsi : ‖linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ t‖ ≤
      A * (E1 * (‖ξ‖ * ‖u0‖) + E2 * (‖ξ‖ * ‖vT‖)) := by
    simp only [linearFourierPsi, hξ, reduceIte, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have h1 := mul_le_mul (hP0 0) (mul_le_mul_of_nonneg_right hexp1 (norm_nonneg u0))
      (by positivity) (mul_nonneg hA_nn (norm_nonneg ξ))
    have h2 := mul_le_mul (hP0 1) (mul_le_mul_of_nonneg_right hexp2 (norm_nonneg vT))
      (by positivity) (mul_nonneg hA_nn (norm_nonneg ξ))
    dsimp [E1, E2]; linarith
  have hphi : ‖ξ‖ * ‖linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ t‖ ≤
      E1 * (‖ξ‖ * ‖u0‖) + E2 * (‖ξ‖ * ‖vT‖) := by
    simp only [linearFourierPhi, hξ, reduceIte, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      eigenMatrix_apply, one_ne_zero, eigenVec1, eigenVec2, Matrix.cons_val_one, one_mul,
      Matrix.cons_val_zero]
    have hs : ‖cexp (lambda1 ρm ρbar ξ * (t : ℂ)) * u0 +
        cexp (-lambda2 ρm ρbar ξ * ((T - t : ℝ) : ℂ)) * vT‖ ≤ E1 * ‖u0‖ + E2 * ‖vT‖ := by
      refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]; dsimp [E1, E2]
      exact add_le_add (mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hexp2 (norm_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hs (norm_nonneg ξ); dsimp [u0, vT] at hmul ⊢; linarith
  have hcξ : 0 ≤ linearDecayRate ρm ρbar * ‖ξ‖ := mul_nonneg hc.le (norm_nonneg _)
  have hexp_tT : E1 * Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * T) ≤ E2 := by
    dsimp [E1, E2]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by have := ht.1; nlinarith)
  have hexp_Tt : E2 * Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * T) ≤ E1 := by
    dsimp [E1, E2]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by have := ht.2; nlinarith)
  have hK0 : 0 ≤ linearModeBoundConst ρm ρbar := le_trans (by positivity) (le_max_left _ _)
  have hA' : E1 * (‖ξ‖ * ‖u0‖) ≤ linearModeBoundConst ρm ρbar * B := by
    have hu := mul_le_mul_of_nonneg_left (norm_mul_linearModeU0_le hρ₀ hρ hT.le ψ0Hat φTHat ξ)
      (Real.exp_nonneg (-linearDecayRate ρm ρbar * ‖ξ‖ * t))
    have hm := mul_le_mul_of_nonneg_right hexp_tT
      (mul_nonneg (norm_nonneg ξ) (norm_nonneg (φTHat ξ)))
    dsimp [E1, B] at hu ⊢; nlinarith
  have hB' : E2 * (‖ξ‖ * ‖vT‖) ≤ linearModeBoundConst ρm ρbar * B := by
    have hv := mul_le_mul_of_nonneg_left (norm_mul_linearModeVT_le hρ₀ hρ hT.le ψ0Hat φTHat ξ)
      (Real.exp_nonneg (-linearDecayRate ρm ρbar * ‖ξ‖ * (T - t)))
    have hm := mul_le_mul_of_nonneg_right hexp_Tt (norm_nonneg (ψ0Hat ξ))
    dsimp [E2, B] at hv ⊢; nlinarith
  have hsum : ‖linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ t‖ +
      ‖ξ‖ * ‖linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ t‖ ≤
      2 * (A + 1) * linearModeBoundConst ρm ρbar * B := by nlinarith
  exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by dsimp [B, E1, E2]; positivity))
/-- Pointwise exponential forward-backward Fourier decay on $[0, T]$. -/
theorem linearFourier_pointwise_decay {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    ∃ K > 0, ∃ c > 0, ∀ {T : ℝ}, 0 < T → ∀ {t : ℝ}, t ∈ Icc 0 T →
      ∀ (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane),
        ‖linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ t‖ +
            ‖ξ‖ * ‖linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ t‖ ≤
          K * (Real.exp (-c * ‖ξ‖ * t) * ‖ψ0Hat ξ‖ +
            Real.exp (-c * ‖ξ‖ * (T - t)) * (‖ξ‖ * ‖φTHat ξ‖)) :=
  let ⟨K, hK, hbd⟩ := linearFourier_pointwise_decay_rate hρ₀ hρ
  ⟨K, hK, linearDecayRate ρm ρbar, linearDecayRate_pos hρ₀ hρ, hbd⟩
private lemma star_cexp_eq (z : ℂ) : star (cexp z) = cexp (star z) := (Complex.exp_conj z).symm
private lemma star_mul_c (a b : ℂ) : star (a * b) = star a * star b := star_mul' a b
private lemma neg_plane_zero (ξ : Plane) : (-ξ) 0 = -(ξ 0) := rfl
private lemma star_lambda_eq (ρm ρbar : ℝ) (ξ : Plane) :
    star (lambda1 ρm ρbar ξ) = lambda1 ρm ρbar (-ξ) ∧
      star (lambda2 ρm ρbar ξ) = lambda2 ρm ρbar (-ξ) := by
  constructor <;> simp only [lambda1, lambda2, thetaFreq_neg, neg_plane_zero, Complex.ofReal_neg,
    star_mul_c, star_add, star_neg, star_div₀, star_one, star_ofNat, RCLike.star_def,
    Complex.conj_I, Complex.conj_ofReal] <;> ring
private lemma star_linearModes_eq (ρm ρbar T : ℝ) {ψ0Hat φTHat : Plane → ℂ}
    (hψ : ∀ ξ, star (ψ0Hat ξ) = ψ0Hat (-ξ)) (hφ : ∀ ξ, star (φTHat ξ) = φTHat (-ξ)) (ξ : Plane) :
    star (linearModeU0 ρm ρbar T ψ0Hat φTHat ξ) = linearModeU0 ρm ρbar T ψ0Hat φTHat (-ξ) ∧
      star (linearModeVT ρm ρbar T ψ0Hat φTHat ξ) = linearModeVT ρm ρbar T ψ0Hat φTHat (-ξ) := by
  obtain ⟨hl1, hl2⟩ := star_lambda_eq ρm ρbar ξ
  have hden : star (linearDenom ρm ρbar T ξ) = linearDenom ρm ρbar T (-ξ) := by
    simp only [linearDenom, thetaFreq_neg, neg_plane_zero, Complex.ofReal_neg, star_add, star_sub,
      star_mul_c, star_one, star_ofNat, star_cexp_eq, star_neg, RCLike.star_def, Complex.conj_I,
      Complex.conj_ofReal]; ring
  constructor <;> simp only [linearModeU0, linearModeVT, thetaFreq_neg, neg_plane_zero,
    Complex.ofReal_neg, star_div₀, star_mul_c, star_add, star_sub, star_pow, star_ofNat,
    star_cexp_eq, star_neg, hl1, hl2, hden, hψ ξ, hφ ξ, RCLike.star_def, Complex.conj_I,
    Complex.conj_ofReal] <;> ring
/-- Conjugate symmetry $\overline{\hat{\psi}(\xi, t)} = \hat{\psi}(-\xi, t)$ of $\hat{\psi}$. -/
theorem star_linearFourierPsi {ρm ρbar T : ℝ} {ψ0Hat φTHat : Plane → ℂ}
    (hψ : ∀ ξ, star (ψ0Hat ξ) = ψ0Hat (-ξ)) (hφ : ∀ ξ, star (φTHat ξ) = φTHat (-ξ))
    (ξ : Plane) (t : ℝ) : star (linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ t) =
      linearFourierPsi ρm ρbar T ψ0Hat φTHat (-ξ) t := by
  rcases eq_or_ne ξ 0 with rfl | hξ; · simpa [linearFourierPsi] using hψ 0
  obtain ⟨hl1, hl2⟩ := star_lambda_eq ρm ρbar ξ
  obtain ⟨hu, hv⟩ := star_linearModes_eq ρm ρbar T hψ hφ ξ
  simp only [linearFourierPsi, hξ, neg_ne_zero.mpr hξ, reduceIte, mulVec, dotProduct,
    Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, eigenMatrix_apply,
    one_ne_zero, eigenVec1, eigenVec2, thetaFreq_neg, neg_plane_zero, Complex.ofReal_neg, star_add,
    star_mul_c, star_div₀, star_neg, star_ofNat, star_cexp_eq, hl1, hl2, hu, hv, RCLike.star_def,
    Complex.conj_I, Complex.conj_ofReal]; ring
/-- Conjugate symmetry $\overline{\hat{\varphi}(\xi, t)} = \hat{\varphi}(-\xi, t)$. -/
theorem star_linearFourierPhi {ρm ρbar T : ℝ} {ψ0Hat φTHat : Plane → ℂ}
    (hψ : ∀ ξ, star (ψ0Hat ξ) = ψ0Hat (-ξ)) (hφ : ∀ ξ, star (φTHat ξ) = φTHat (-ξ))
    (ξ : Plane) (t : ℝ) : star (linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ t) =
      linearFourierPhi ρm ρbar T ψ0Hat φTHat (-ξ) t := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have h0 := hψ 0; have h1 := hφ 0; simp only [neg_zero] at h0 h1
    simp [linearFourierPhi, star_add, star_div₀, RCLike.star_def, Complex.conj_ofReal, h0, h1]
  obtain ⟨hl1, hl2⟩ := star_lambda_eq ρm ρbar ξ
  obtain ⟨hu, hv⟩ := star_linearModes_eq ρm ρbar T hψ hφ ξ
  simp only [linearFourierPhi, hξ, neg_ne_zero.mpr hξ, reduceIte, mulVec, dotProduct,
    Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, eigenMatrix_apply,
    one_ne_zero, eigenVec1, eigenVec2, one_mul, star_add, star_mul_c, star_cexp_eq, star_neg,
    hl1, hl2, hu, hv, RCLike.star_def, Complex.conj_ofReal]
end Papers.arxiv_2310_06449
