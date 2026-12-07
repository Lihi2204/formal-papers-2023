module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Frahm, Sascha Gehrmann, Rafael I.
   Nepomechie, Ana L. Retore, "The $D^{(2)}_{3}$ spin chain and its finite-size spectrum",
   arXiv:2307.11511 (v2), https://arxiv.org/abs/2307.11511v2, DOI:
   https://doi.org/10.1007/JHEP11(2023)095. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.SpecialFunctions.HyperbolicFourier
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Fourier.Convolution

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Thermodynamic Root Density, Dressed Energy, Fermi Velocity, and Ground State Energy Density

This module formalizes Section 4 ("Root density approach for the ground state") of
`Paper.tex` (`arXiv:2307.11511v2`) in the critical regime
$\gamma \in (0, \pi / 4)$.

## Main declarations

* `Papers.arxiv_2307_11511.chiKernel`, `Papers.arxiv_2307_11511.psiKernel`: scattering phase
  kernels $\chi(x, y)$ and $\psi(x, y)$.
* `Papers.arxiv_2307_11511.chiDeriv`, `Papers.arxiv_2307_11511.psiDeriv`,
  `Papers.arxiv_2307_11511.hasDerivAt_chiKernel`,
  `Papers.arxiv_2307_11511.hasDerivAt_psiKernel`: exact derivatives of the kernels with respect
  to $x$.
* `Papers.arxiv_2307_11511.rootDensity`, `Papers.arxiv_2307_11511.rootDensity_pos`,
  `Papers.arxiv_2307_11511.integrable_rootDensity`,
  `Papers.arxiv_2307_11511.memLp_two_rootDensity`,
  `Papers.arxiv_2307_11511.integral_rootDensity_eq_half`: thermodynamic root density
  $\rho^x(x)$, its positivity, $L^1/L^2$ regularity, and normalization $\int \rho^x = 1/2$.
* `Papers.arxiv_2307_11511.rootDensity_integral_eq`,
  `Papers.arxiv_2307_11511.rootDensity_unique`: existence and $L^1 \cap L^2$ uniqueness of the
  solution to the linear integral equation for $\rho^x$ via Bochner–Plancherel and convolution.
* `Papers.arxiv_2307_11511.eps0`, `Papers.arxiv_2307_11511.bareEnergyX0`,
  `Papers.arxiv_2307_11511.bareEnergyX0_eq`, `Papers.arxiv_2307_11511.dressedEnergyX`,
  `Papers.arxiv_2307_11511.dressedEnergyX_integral_eq`,
  `Papers.arxiv_2307_11511.dressedEnergyX_unique`: bare 4-string driving energy $\epsilon^x_0$,
  dressed energy $\epsilon^x$, and its linear integral equation and uniqueness.
* `Papers.arxiv_2307_11511.fermiVelocity`, `Papers.arxiv_2307_11511.fermiVelocity_eq`:
  Fermi velocity $v_F = \pi \sin(2\gamma) / (\pi - 4\gamma)$.
* `Papers.arxiv_2307_11511.groundEnergyDensity`,
  `Papers.arxiv_2307_11511.groundEnergyDensity_eq`: thermodynamic ground state energy density
  $e_\infty$ via Parseval's identity.

## Source correspondence

* `Paper.tex` (`arXiv:2307.11511v2`, Section 2.4 Eq.
  `\eqref{Energy}`, Section 4 Eqs. `\eqref{Lin_Int}`–`\eqref{einf}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_11511

open Complex Filter MeasureTheory Set
open scoped Convolution InnerProductSpace Topology

/-! ### Kernels, root density, energies, and macroscopic observables -/

/-- Scattering phase kernel $\chi(x, y) = 2 \arctan(\tanh(x) \cot(y))$. -/
def chiKernel (x y : ℝ) : ℝ := 2 * Real.arctan (Real.tanh x * Real.cot y)

/-- Definitional unfolding of `chiKernel`. -/
theorem chiKernel_def (x y : ℝ) :
    chiKernel x y = 2 * Real.arctan (Real.tanh x * Real.cot y) := by rfl

/-- Evaluation formula for `chiKernel`. -/
@[simp]
theorem chiKernel_apply (x y : ℝ) :
    chiKernel x y = 2 * Real.arctan (Real.tanh x * Real.cot y) := by rfl

/-- Equivalent tangent-quotient expression for `chiKernel`. -/
theorem chiKernel_eq_div_tan (x y : ℝ) :
    chiKernel x y = 2 * Real.arctan (Real.tanh x / Real.tan y) := by
  rw [chiKernel_def, div_eq_mul_inv, ← Real.cot_inv_eq_tan, inv_inv]

/-- Driving phase kernel $\psi(x, y) = 2 \arctan(\tanh(x) \tan(y))$. -/
def psiKernel (x y : ℝ) : ℝ := 2 * Real.arctan (Real.tanh x * Real.tan y)

/-- Definitional unfolding of `psiKernel`. -/
theorem psiKernel_def (x y : ℝ) :
    psiKernel x y = 2 * Real.arctan (Real.tanh x * Real.tan y) := by rfl

/-- Evaluation formula for `psiKernel`. -/
@[simp]
theorem psiKernel_apply (x y : ℝ) :
    psiKernel x y = 2 * Real.arctan (Real.tanh x * Real.tan y) := by rfl

/-- Derivative kernel $\chi'(x, y) = 2 \sin(2 y) / (\cosh(2 x) - \cos(2 y))$ with parameter `y`
first and spectral variable `x` second. -/
def chiDeriv (y x : ℝ) : ℝ := 2 * Real.sin (2 * y) / (Real.cosh (2 * x) - Real.cos (2 * y))

/-- Definitional unfolding of `chiDeriv`. -/
theorem chiDeriv_def (y x : ℝ) :
    chiDeriv y x = 2 * Real.sin (2 * y) / (Real.cosh (2 * x) - Real.cos (2 * y)) := by rfl

/-- Evaluation formula for `chiDeriv`. -/
@[simp]
theorem chiDeriv_apply (y x : ℝ) :
    chiDeriv y x = 2 * Real.sin (2 * y) / (Real.cosh (2 * x) - Real.cos (2 * y)) := by rfl

/-- Derivative kernel $\psi'(x, y) = 2 \sin(2 y) / (\cosh(2 x) + \cos(2 y))$ with parameter `y`
first and spectral variable `x` second. -/
def psiDeriv (y x : ℝ) : ℝ := 2 * Real.sin (2 * y) / (Real.cosh (2 * x) + Real.cos (2 * y))

/-- Definitional unfolding of `psiDeriv`. -/
theorem psiDeriv_def (y x : ℝ) :
    psiDeriv y x = 2 * Real.sin (2 * y) / (Real.cosh (2 * x) + Real.cos (2 * y)) := by rfl

/-- Evaluation formula for `psiDeriv`. -/
@[simp]
theorem psiDeriv_apply (y x : ℝ) :
    psiDeriv y x = 2 * Real.sin (2 * y) / (Real.cosh (2 * x) + Real.cos (2 * y)) := by rfl

/-- Thermodynamic ground state root density
$\rho^x(x) = (2(\pi - 4\gamma) \cosh(\pi x / (\pi - 4\gamma)))^{-1}$. -/
def rootDensity (γ x : ℝ) : ℝ :=
  (2 * (Real.pi - 4 * γ) * Real.cosh (Real.pi * x / (Real.pi - 4 * γ)))⁻¹

/-- Definitional unfolding of `rootDensity`. -/
theorem rootDensity_def (γ x : ℝ) :
    rootDensity γ x =
      (2 * (Real.pi - 4 * γ) * Real.cosh (Real.pi * x / (Real.pi - 4 * γ)))⁻¹ := by rfl

/-- Evaluation formula for `rootDensity`. -/
@[simp]
theorem rootDensity_apply (γ x : ℝ) :
    rootDensity γ x =
      (2 * (Real.pi - 4 * γ) * Real.cosh (Real.pi * x / (Real.pi - 4 * γ)))⁻¹ := by rfl

/-- Single level-1 Bethe root bare energy
$\epsilon_0(u) = -2 \sinh^2(2 i \gamma) / (\cosh(2 u) - \cosh(2 i \gamma))$. -/
def eps0 (γ u : ℂ) : ℂ :=
  -2 * Complex.sinh (2 * Complex.I * γ) ^ 2 /
    (Complex.cosh (2 * u) - Complex.cosh (2 * Complex.I * γ))

/-- Definitional unfolding of `eps0`. -/
theorem eps0_def (γ u : ℂ) :
    eps0 γ u = -2 * Complex.sinh (2 * Complex.I * γ) ^ 2 /
      (Complex.cosh (2 * u) - Complex.cosh (2 * Complex.I * γ)) := by rfl

/-- Evaluation formula for `eps0`. -/
@[simp]
theorem eps0_apply (γ u : ℂ) :
    eps0 γ u = -2 * Complex.sinh (2 * Complex.I * γ) ^ 2 /
      (Complex.cosh (2 * u) - Complex.cosh (2 * Complex.I * γ)) := by rfl

/-- Bare energy of a 4-string centered at real `x`:
$\epsilon^x_0(x) = \Re(\epsilon_0(x + i \pi / 2 - i \gamma) +
\epsilon_0(x - i \pi / 2 + i \gamma))$. -/
def bareEnergyX0 (γ x : ℝ) : ℝ :=
  (eps0 γ (x + Real.pi / 2 * Complex.I - Complex.I * γ) +
    eps0 γ (x - Real.pi / 2 * Complex.I + Complex.I * γ)).re

/-- Definitional unfolding of `bareEnergyX0`. -/
theorem bareEnergyX0_def (γ x : ℝ) :
    bareEnergyX0 γ x =
      (eps0 γ (x + Real.pi / 2 * Complex.I - Complex.I * γ) +
        eps0 γ (x - Real.pi / 2 * Complex.I + Complex.I * γ)).re := by rfl

/-- Evaluation formula for `bareEnergyX0`. -/
theorem bareEnergyX0_apply (γ x : ℝ) :
    bareEnergyX0 γ x =
      (eps0 γ (x + Real.pi / 2 * Complex.I - Complex.I * γ) +
        eps0 γ (x - Real.pi / 2 * Complex.I + Complex.I * γ)).re := by rfl

/-- Dressed energy of a 4-string excitation:
$\epsilon^x(x) = -2 \pi \sin(2 \gamma) \rho^x(x)$. -/
def dressedEnergyX (γ x : ℝ) : ℝ :=
  -2 * Real.pi * Real.sin (2 * γ) * rootDensity γ x

/-- Definitional unfolding of `dressedEnergyX`. -/
theorem dressedEnergyX_def (γ x : ℝ) :
    dressedEnergyX γ x = -2 * Real.pi * Real.sin (2 * γ) * rootDensity γ x := by rfl

/-- Evaluation formula for `dressedEnergyX`. -/
theorem dressedEnergyX_apply (γ x : ℝ) :
    dressedEnergyX γ x = -2 * Real.pi * Real.sin (2 * γ) * rootDensity γ x := by rfl

/-- Fermi velocity $v_F = \pi \sin(2\gamma) / (\pi - 4\gamma)$. -/
def fermiVelocity (γ : ℝ) : ℝ :=
  Real.pi * Real.sin (2 * γ) / (Real.pi - 4 * γ)

/-- Definitional unfolding of `fermiVelocity`. -/
theorem fermiVelocity_def (γ : ℝ) :
    fermiVelocity γ = Real.pi * Real.sin (2 * γ) / (Real.pi - 4 * γ) := by rfl

/-- Evaluation formula for `fermiVelocity`. -/
@[simp]
theorem fermiVelocity_apply (γ : ℝ) :
    fermiVelocity γ = Real.pi * Real.sin (2 * γ) / (Real.pi - 4 * γ) := by rfl

/-- Thermodynamic ground state energy density
$e_\infty = \int_{-\infty}^{\infty} \epsilon^x_0(x) \rho^x(x)\,dx$. -/
def groundEnergyDensity (γ : ℝ) : ℝ :=
  ∫ x : ℝ, bareEnergyX0 γ x * rootDensity γ x

/-- Definitional unfolding of `groundEnergyDensity`. -/
theorem groundEnergyDensity_def (γ : ℝ) :
    groundEnergyDensity γ = ∫ x : ℝ, bareEnergyX0 γ x * rootDensity γ x := by rfl

/-- Evaluation formula for `groundEnergyDensity`. -/
theorem groundEnergyDensity_apply (γ : ℝ) :
    groundEnergyDensity γ = ∫ x : ℝ, bareEnergyX0 γ x * rootDensity γ x := by rfl

/-! ### Kernel derivatives -/

/-- Exact derivative of `x ↦ psiKernel x y` for `y ∈ (-π / 2, π / 2)`. -/
theorem hasDerivAt_psiKernel {y : ℝ} (hy : y ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ psiKernel t y) (psiDeriv y x) x := by
  have hα : 2 * y ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h := Real.hasDerivAt_two_mul_arctan_tanh_mul_tan hα x
  have hy_half : (2 * y) / 2 = y := by ring
  simpa [psiKernel_def, psiDeriv_def, hy_half] using h

/-- Exact derivative of `x ↦ chiKernel x y` for `y ∈ (0, π)`. -/
theorem hasDerivAt_chiKernel {y : ℝ} (hy : y ∈ Set.Ioo 0 Real.pi) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ chiKernel t y) (chiDeriv y x) x := by
  simpa [chiKernel_def, chiDeriv_def] using Real.hasDerivAt_two_mul_arctan_tanh_mul_cot hy x

/-- Finite-size 4-string real-center counting function
$z^x(x) = \frac{1}{2\pi}\psi(x, 2\gamma) + \frac{1}{2\pi L}\sum_{k} \chi(x - x_k, 4\gamma)$. -/
def countingFunX (γ : ℝ) (L : ℕ) {n : ℕ} (xk : Fin n → ℝ) (x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * psiKernel x (2 * γ) +
    (2 * Real.pi * (L : ℝ))⁻¹ * ∑ k : Fin n, chiKernel (x - xk k) (4 * γ)

/-- Definitional unfolding of `countingFunX`. -/
theorem countingFunX_def (γ : ℝ) (L : ℕ) {n : ℕ} (xk : Fin n → ℝ) (x : ℝ) :
    countingFunX γ L xk x =
      (2 * Real.pi)⁻¹ * psiKernel x (2 * γ) +
        (2 * Real.pi * (L : ℝ))⁻¹ * ∑ k : Fin n, chiKernel (x - xk k) (4 * γ) := by
  rfl

/-- Evaluation formula for `countingFunX`. -/
@[simp]
theorem countingFunX_apply (γ : ℝ) (L : ℕ) {n : ℕ} (xk : Fin n → ℝ) (x : ℝ) :
    countingFunX γ L xk x =
      (2 * Real.pi)⁻¹ * psiKernel x (2 * γ) +
        (2 * Real.pi * (L : ℝ))⁻¹ * ∑ k : Fin n, chiKernel (x - xk k) (4 * γ) := by
  rfl

/-- Derivative of `countingFunX`, giving the finite-sum form of `\eqref{Lin_Int}`. -/
theorem hasDerivAt_countingFunX {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) (L : ℕ) {n : ℕ}
    (xk : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (countingFunX γ L xk)
      ((2 * Real.pi)⁻¹ * psiDeriv (2 * γ) x +
        (2 * Real.pi * (L : ℝ))⁻¹ * ∑ k : Fin n, chiDeriv (4 * γ) (x - xk k)) x := by
  have hyψ : 2 * γ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [hγ.1, Real.pi_pos], by linarith [hγ.2]⟩
  have hyχ : 4 * γ ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  have h1 := (hasDerivAt_psiKernel hyψ x).const_mul (2 * Real.pi)⁻¹
  have h2 : HasDerivAt (fun t : ℝ ↦ ∑ k : Fin n, chiKernel (t - xk k) (4 * γ))
      (∑ k : Fin n, chiDeriv (4 * γ) (x - xk k)) x := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ t - xk k) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (xk k)
    simpa only [Function.comp_def, mul_one] using (hasDerivAt_chiKernel hyχ (x - xk k)).comp x hlin
  exact h1.add (h2.const_mul (2 * Real.pi * (L : ℝ))⁻¹)

/-! ### Positivity, regularity, and normalization of `rootDensity` -/

private lemma four_mul_mem_Ioo_zero_pi {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) :
    4 * γ ∈ Set.Ioo 0 Real.pi :=
  ⟨by linarith [hγ.1], by linarith [hγ.2]⟩

private lemma four_mul_mem_Ioo_neg_pi_pi {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) :
    4 * γ ∈ Set.Ioo (-Real.pi) Real.pi :=
  ⟨by linarith [hγ.1, Real.pi_pos], by linarith [hγ.2]⟩

private lemma pi_sub_four_mul_pos {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) :
    0 < Real.pi - 4 * γ := by
  linarith [hγ.2]

private lemma rootDensity_eq_mul_inv_cosh (γ x : ℝ) :
    rootDensity γ x =
      (2 * (Real.pi - 4 * γ))⁻¹ * (Real.cosh ((Real.pi / (Real.pi - 4 * γ)) * x))⁻¹ := by
  rw [rootDensity_def, mul_inv, show Real.pi * x / (Real.pi - 4 * γ) =
    (Real.pi / (Real.pi - 4 * γ)) * x by ring]

/-- The ground state root density `rootDensity γ x` is strictly positive for `γ ∈ (0, π / 4)`. -/
theorem rootDensity_pos {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) (x : ℝ) :
    0 < rootDensity γ x := by
  rw [rootDensity_def]
  have hpi : 0 < Real.pi - 4 * γ := pi_sub_four_mul_pos hγ
  have hch : 0 < Real.cosh (Real.pi * x / (Real.pi - 4 * γ)) := Real.cosh_pos _
  positivity

/-- The ground state root density `rootDensity γ` is continuous for `γ ∈ (0, π / 4)`. -/
theorem continuous_rootDensity {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) :
    Continuous (rootDensity γ) := by
  have hpi : 0 < Real.pi - 4 * γ := pi_sub_four_mul_pos hγ
  have hden : ∀ x : ℝ,
      2 * (Real.pi - 4 * γ) * Real.cosh (Real.pi * x / (Real.pi - 4 * γ)) ≠ 0 :=
    fun x ↦ by positivity [Real.cosh_pos (Real.pi * x / (Real.pi - 4 * γ))]
  have hrew : rootDensity γ = fun x : ℝ ↦
      (2 * (Real.pi - 4 * γ) * Real.cosh (Real.pi * x / (Real.pi - 4 * γ)))⁻¹ :=
    funext (rootDensity_def γ)
  rw [hrew]
  exact Continuous.inv₀ (continuous_const.mul
    (Real.continuous_cosh.comp ((continuous_const.mul continuous_id).div_const _))) hden

/-- The ground state root density `rootDensity γ` is integrable on `ℝ` for `γ ∈ (0, π / 4)`. -/
theorem integrable_rootDensity {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) :
    Integrable (rootDensity γ) := by
  have ha : 0 < Real.pi / (Real.pi - 4 * γ) := div_pos Real.pi_pos (pi_sub_four_mul_pos hγ)
  have hrew : rootDensity γ = fun x : ℝ ↦
      (2 * (Real.pi - 4 * γ))⁻¹ * (Real.cosh ((Real.pi / (Real.pi - 4 * γ)) * x))⁻¹ :=
    funext (rootDensity_eq_mul_inv_cosh γ)
  rw [hrew]
  exact (Real.integrable_inv_cosh_mul ha).const_mul (2 * (Real.pi - 4 * γ))⁻¹

/-- The ground state root density `rootDensity γ` belongs to `L²(ℝ)` for `γ ∈ (0, π / 4)`. -/
theorem memLp_two_rootDensity {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) :
    MemLp (rootDensity γ) 2 volume := by
  have ha : 0 < Real.pi / (Real.pi - 4 * γ) := div_pos Real.pi_pos (pi_sub_four_mul_pos hγ)
  have hrew : rootDensity γ =
      (2 * (Real.pi - 4 * γ))⁻¹ • fun x : ℝ ↦
        (Real.cosh ((Real.pi / (Real.pi - 4 * γ)) * x))⁻¹ := by
    ext x
    exact rootDensity_eq_mul_inv_cosh γ x
  rw [hrew]
  exact (Real.memLp_two_inv_cosh_mul ha).const_smul (2 * (Real.pi - 4 * γ))⁻¹

/-- Total integral of the ground state root density is `1 / 2` for `γ ∈ (0, π / 4)`. -/
theorem integral_rootDensity_eq_half {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) :
    ∫ x : ℝ, rootDensity γ x = 1 / 2 := by
  have hpi : 0 < Real.pi - 4 * γ := pi_sub_four_mul_pos hγ
  have ha : 0 < Real.pi / (Real.pi - 4 * γ) := div_pos Real.pi_pos hpi
  simp_rw [rootDensity_eq_mul_inv_cosh]
  rw [integral_const_mul, Real.integral_inv_cosh_mul ha]
  field_simp [hpi.ne', Real.pi_pos.ne']

/-! ### Bochner–Fourier identities and convolution helpers -/

private lemma integrable_cexp_neg_inner_smul {f : ℝ → ℝ} (hf : Integrable f) (ξ : ℝ) :
    Integrable (fun x : ℝ ↦
      Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • (f x : ℂ)) := by
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) := by
    fun_prop
  refine hf.norm.mono'
    (hcont.aestronglyMeasurable.smul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable))
    (.of_forall fun x ↦ ?_)
  rw [norm_smul, Complex.norm_exp]
  simp [Complex.norm_real]

private lemma bochnerFourier_ofReal_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) (ξ : ℝ) :
    bochnerFourier (fun x : ℝ ↦ (f x : ℂ)) ξ = bochnerFourier (fun x : ℝ ↦ (g x : ℂ)) ξ := by
  rw [bochnerFourier_def, bochnerFourier_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  simp only [hx]

private lemma bochnerFourier_ofReal_const_mul (c : ℝ) (f : ℝ → ℝ) (ξ : ℝ) :
    bochnerFourier (fun x : ℝ ↦ ((c * f x : ℝ) : ℂ)) ξ =
      (c : ℂ) * bochnerFourier (fun x : ℝ ↦ (f x : ℂ)) ξ := by
  rw [bochnerFourier_def, bochnerFourier_def]
  have hrew : (fun x : ℝ ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • ((c * f x : ℝ) : ℂ)) =
      fun x : ℝ ↦ (c : ℂ) • (Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • (f x : ℂ)) := by
    ext x; push_cast; simp only [smul_eq_mul]; ring
  rw [hrew, integral_smul]
  simp only [real_smul, smul_eq_mul]
  ring

private lemma bochnerFourier_ofReal_add {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (ξ : ℝ) :
    bochnerFourier (fun x : ℝ ↦ ((f x + g x : ℝ) : ℂ)) ξ =
      bochnerFourier (fun x : ℝ ↦ (f x : ℂ)) ξ +
        bochnerFourier (fun x : ℝ ↦ (g x : ℂ)) ξ := by
  rw [bochnerFourier_def, bochnerFourier_def, bochnerFourier_def]
  have hrew : (fun x : ℝ ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • ((f x + g x : ℝ) : ℂ)) =
      fun x : ℝ ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • (f x : ℂ) +
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • (g x : ℂ) := by
    ext x; push_cast; simp only [smul_eq_mul]; ring
  rw [hrew, integral_add (integrable_cexp_neg_inner_smul hf ξ)
    (integrable_cexp_neg_inner_smul hg ξ), smul_add]

private lemma bochnerFourier_ofReal_mul_convolution {f g : ℝ → ℝ} (hf : Integrable f)
    (hg : Integrable g) (ξ : ℝ) :
    bochnerFourier (fun x : ℝ ↦ ((∫ t : ℝ, f (x - t) * g t : ℝ) : ℂ)) ξ =
      (√(2 * Real.pi) : ℂ) * bochnerFourier (fun x : ℝ ↦ (f x : ℂ)) ξ *
        bochnerFourier (fun x : ℝ ↦ (g x : ℂ)) ξ := by
  have hfC : Integrable (fun x : ℝ ↦ (f x : ℂ)) := Complex.ofRealCLM.integrable_comp hf
  have hgC : Integrable (fun x : ℝ ↦ (g x : ℂ)) := Complex.ofRealCLM.integrable_comp hg
  have hconv_eq : (fun x : ℝ ↦ ((∫ t : ℝ, f (x - t) * g t : ℝ) : ℂ)) =
      ((fun x : ℝ ↦ (f x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        (fun x : ℝ ↦ (g x : ℂ))) := by
    ext x
    rw [MeasureTheory.convolution_mul_swap]
    refine (integral_ofReal (𝕜 := ℂ) (f := fun t : ℝ ↦ f (x - t) * g t)).symm.trans ?_
    exact integral_congr_ae (.of_forall fun t ↦ by push_cast; rfl)
  rw [hconv_eq, bochnerFourier_eq_smul_fourier, bochnerFourier_eq_smul_fourier,
    bochnerFourier_eq_smul_fourier, Module.finrank_self,
    Real.fourier_mul_convolution_eq hfC hgC, real_smul, real_smul, real_smul]
  rw [Nat.cast_one, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  have hsqrt_ne : (√(2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  push_cast
  field_simp [hsqrt_ne]

private lemma ae_eq_of_bochnerFourier_eq {f g : ℝ → ℝ}
    (hf : Integrable f) (hf₂ : MemLp f 2 volume)
    (hg : Integrable g) (hg₂ : MemLp g 2 volume)
    (hft : ∀ ξ : ℝ,
      bochnerFourier (fun x : ℝ ↦ (f x : ℂ)) ξ =
        bochnerFourier (fun x : ℝ ↦ (g x : ℂ)) ξ) :
    f =ᵐ[volume] g := by
  have hfC : Integrable (fun x : ℝ ↦ (f x : ℂ)) := Complex.ofRealCLM.integrable_comp hf
  have hgC : Integrable (fun x : ℝ ↦ (g x : ℂ)) := Complex.ofRealCLM.integrable_comp hg
  have hfC₂ : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hf₂
  have hgC₂ : MemLp (fun x : ℝ ↦ (g x : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hg₂
  have hLp_ft : Lp.bochnerPlancherelEquiv ℝ ℂ (hfC₂.toLp _) =
      Lp.bochnerPlancherelEquiv ℝ ℂ (hgC₂.toLp _) := by
    refine Lp.ext ?_
    filter_upwards [hfC.coeFn_bochnerPlancherelEquiv_toLp hfC₂,
      hgC.coeFn_bochnerPlancherelEquiv_toLp hgC₂] with ξ h1 h2
    rw [h1, h2, hft ξ]
  have hLp_eq : hfC₂.toLp _ = hgC₂.toLp _ := (Lp.bochnerPlancherelEquiv ℝ ℂ).injective hLp_ft
  filter_upwards [hfC₂.coeFn_toLp, hgC₂.coeFn_toLp] with x hx1 hx2
  exact Complex.ofReal_inj.mp (by rw [← hx1, ← hx2, hLp_eq])

private lemma bochnerFourier_rootDensity {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) (ξ : ℝ) :
    bochnerFourier (fun x : ℝ ↦ (rootDensity γ x : ℂ)) ξ =
      ((2 * √(2 * Real.pi) * Real.cosh ((Real.pi - 4 * γ) * ξ / 2))⁻¹ : ℂ) := by
  have hpi : 0 < Real.pi - 4 * γ := pi_sub_four_mul_pos hγ
  have ha : 0 < Real.pi / (Real.pi - 4 * γ) := div_pos Real.pi_pos hpi
  have hrew : (fun x : ℝ ↦ (rootDensity γ x : ℂ)) =
      fun x : ℝ ↦ (((2 * (Real.pi - 4 * γ))⁻¹ *
        (Real.cosh ((Real.pi / (Real.pi - 4 * γ)) * x))⁻¹ : ℝ) : ℂ) := by
    ext x; rw [rootDensity_eq_mul_inv_cosh]
  rw [hrew, bochnerFourier_ofReal_const_mul]
  simp only [Complex.ofReal_inv]
  rw [Real.bochnerFourier_inv_cosh ha ξ]
  have hsqrt : √(Real.pi / 2) * √(2 * Real.pi) = Real.pi := by
    rw [← Real.sqrt_mul (by positivity), show Real.pi / 2 * (2 * Real.pi) = Real.pi ^ 2 by ring,
      Real.sqrt_sq Real.pi_pos.le]
  have harg : Real.pi * ξ / (2 * (Real.pi / (Real.pi - 4 * γ))) = (Real.pi - 4 * γ) * ξ / 2 := by
    field_simp [Real.pi_pos.ne', hpi.ne']
  have hsqrt_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hch_pos : 0 < Real.cosh ((Real.pi - 4 * γ) * ξ / 2) := Real.cosh_pos _
  exact_mod_cast (by
    rw [harg]
    field_simp [hpi.ne', Real.pi_pos.ne', hsqrt_pos.ne', hch_pos.ne']
    nlinarith [hsqrt] :
      (2 * (Real.pi - 4 * γ))⁻¹ *
          (√(Real.pi / 2) /
            (Real.pi / (Real.pi - 4 * γ) *
              Real.cosh (Real.pi * ξ / (2 * (Real.pi / (Real.pi - 4 * γ)))))) =
        (2 * √(2 * Real.pi) * Real.cosh ((Real.pi - 4 * γ) * ξ / 2))⁻¹)

private lemma sinh_pi_mul_half_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) :
    Real.sinh (Real.pi * ξ / 2) ≠ 0 := by
  rw [show Real.pi * ξ / 2 = (Real.pi / 2) * ξ by ring]
  exact Real.sinh_ne_zero.mpr (mul_ne_zero (by positivity) hξ)

private lemma one_sub_chiDeriv_bochnerFourier_eq {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4))
    (ξ : ℝ) :
    (1 : ℂ) - ((2 * Real.pi)⁻¹ * √(2 * Real.pi) : ℂ) *
        bochnerFourier (fun x : ℝ ↦ (chiDeriv (4 * γ) x : ℂ)) ξ =
      if ξ = 0 then ((8 * γ / Real.pi : ℝ) : ℂ)
      else ((2 * Real.cosh ((Real.pi - 4 * γ) * ξ / 2) * Real.sinh (2 * γ * ξ) /
        Real.sinh (Real.pi * ξ / 2) : ℝ) : ℂ) := by
  have hy : 4 * γ ∈ Set.Ioo 0 Real.pi := four_mul_mem_Ioo_zero_pi hγ
  have hsqrt_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsq_sqrt : √(2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [↓reduceIte]
    have hft0 : bochnerFourier (fun x : ℝ ↦ (chiDeriv (4 * γ) x : ℂ)) 0 =
        ((2 * (Real.pi - 2 * (4 * γ)) / √(2 * Real.pi) : ℝ) : ℂ) := by
      simpa only [chiDeriv_def] using Real.bochnerFourier_sin_div_cosh_sub_cos_zero hy
    rw [hft0]
    exact_mod_cast (by
      field_simp [Real.pi_pos.ne', hsqrt_pos.ne']
      ring :
        (1 : ℝ) - (2 * Real.pi)⁻¹ * √(2 * Real.pi) *
            (2 * (Real.pi - 2 * (4 * γ)) / √(2 * Real.pi)) = 8 * γ / Real.pi)
  · simp only [hξ, ↓reduceIte]
    have hft : bochnerFourier (fun x : ℝ ↦ (chiDeriv (4 * γ) x : ℂ)) ξ =
        ((√(2 * Real.pi) * Real.sinh ((Real.pi / 2 - 4 * γ) * ξ) /
          Real.sinh (Real.pi * ξ / 2) : ℝ) : ℂ) := by
      simpa only [chiDeriv_def] using Real.bochnerFourier_sin_div_cosh_sub_cos hy hξ
    have hsinh_ne : Real.sinh (Real.pi * ξ / 2) ≠ 0 := sinh_pi_mul_half_ne_zero hξ
    have hdiff : Real.sinh (Real.pi * ξ / 2) - Real.sinh ((Real.pi / 2 - 4 * γ) * ξ) =
        2 * Real.cosh ((Real.pi - 4 * γ) * ξ / 2) * Real.sinh (2 * γ * ξ) := by
      have h1 : Real.pi * ξ / 2 = (Real.pi - 4 * γ) * ξ / 2 + 2 * γ * ξ := by ring
      have h2 : (Real.pi / 2 - 4 * γ) * ξ = (Real.pi - 4 * γ) * ξ / 2 - 2 * γ * ξ := by ring
      rw [h1, h2, Real.sinh_add, Real.sinh_sub]
      ring
    have hprod : (2 * Real.pi)⁻¹ * √(2 * Real.pi) *
        (√(2 * Real.pi) * Real.sinh ((Real.pi / 2 - 4 * γ) * ξ) /
          Real.sinh (Real.pi * ξ / 2)) =
        Real.sinh ((Real.pi / 2 - 4 * γ) * ξ) / Real.sinh (Real.pi * ξ / 2) := by
      have h1 : √(2 * Real.pi) * √(2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt (by positivity)
      calc
        (2 * Real.pi)⁻¹ * √(2 * Real.pi) *
            (√(2 * Real.pi) * Real.sinh ((Real.pi / 2 - 4 * γ) * ξ) /
              Real.sinh (Real.pi * ξ / 2))
            = (2 * Real.pi)⁻¹ * (√(2 * Real.pi) * √(2 * Real.pi)) *
                Real.sinh ((Real.pi / 2 - 4 * γ) * ξ) / Real.sinh (Real.pi * ξ / 2) := by ring
        _ = (2 * Real.pi)⁻¹ * (2 * Real.pi) *
              Real.sinh ((Real.pi / 2 - 4 * γ) * ξ) / Real.sinh (Real.pi * ξ / 2) := by rw [h1]
        _ = Real.sinh ((Real.pi / 2 - 4 * γ) * ξ) / Real.sinh (Real.pi * ξ / 2) := by
            rw [inv_mul_cancel₀ (by positivity), one_mul]
    rw [hft]
    exact_mod_cast (by
      rw [hprod, one_sub_div hsinh_ne, hdiff] :
        (1 : ℝ) - (2 * Real.pi)⁻¹ * √(2 * Real.pi) *
            (√(2 * Real.pi) * Real.sinh ((Real.pi / 2 - 4 * γ) * ξ) /
              Real.sinh (Real.pi * ξ / 2)) =
          2 * Real.cosh ((Real.pi - 4 * γ) * ξ / 2) * Real.sinh (2 * γ * ξ) /
            Real.sinh (Real.pi * ξ / 2))

private lemma one_sub_chiDeriv_bochnerFourier_ne_zero {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4))
    (ξ : ℝ) :
    (1 : ℂ) - ((2 * Real.pi)⁻¹ * √(2 * Real.pi) : ℂ) *
        bochnerFourier (fun x : ℝ ↦ (chiDeriv (4 * γ) x : ℂ)) ξ ≠ 0 := by
  rw [one_sub_chiDeriv_bochnerFourier_eq hγ ξ]
  split_ifs with hξ
  · rw [Complex.ofReal_ne_zero]
    exact (div_pos (by linarith [hγ.1]) Real.pi_pos).ne'
  · rw [Complex.ofReal_ne_zero]
    have hch : Real.cosh ((Real.pi - 4 * γ) * ξ / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have hs1 : Real.sinh (2 * γ * ξ) ≠ 0 :=
      Real.sinh_ne_zero.mpr (mul_ne_zero (by linarith [hγ.1]) hξ)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hch) hs1)
      (sinh_pi_mul_half_ne_zero hξ)

private lemma rootDensity_bochnerFourier_identity {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4))
    (ξ : ℝ) :
    ((1 : ℂ) - ((2 * Real.pi)⁻¹ * √(2 * Real.pi) : ℂ) *
        bochnerFourier (fun x : ℝ ↦ (chiDeriv (4 * γ) x : ℂ)) ξ) *
        bochnerFourier (fun x : ℝ ↦ (rootDensity γ x : ℂ)) ξ =
      ((2 * Real.pi)⁻¹ : ℂ) * bochnerFourier (fun x : ℝ ↦ (psiDeriv (2 * γ) x : ℂ)) ξ := by
  have hα : 4 * γ ∈ Set.Ioo (-Real.pi) Real.pi := four_mul_mem_Ioo_neg_pi_pi hγ
  have h4γ : 2 * (2 * γ) = 4 * γ := by ring
  have hsqrt_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsq_sqrt : √(2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  rw [one_sub_chiDeriv_bochnerFourier_eq hγ ξ, bochnerFourier_rootDensity hγ ξ]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [↓reduceIte]
    have hp0 : bochnerFourier (fun x : ℝ ↦ (psiDeriv (2 * γ) x : ℂ)) 0 =
        ((2 * (4 * γ) / √(2 * Real.pi) : ℝ) : ℂ) := by
      simpa only [psiDeriv_def, h4γ] using Real.bochnerFourier_sin_div_cosh_add_cos_zero hα
    rw [hp0]
    exact_mod_cast (by
      simp only [mul_zero, zero_div, Real.cosh_zero, mul_one]
      field_simp [Real.pi_pos.ne', hsqrt_pos.ne']
      ring :
        (8 * γ / Real.pi) * (2 * √(2 * Real.pi) * Real.cosh ((Real.pi - 4 * γ) * 0 / 2))⁻¹ =
          (2 * Real.pi)⁻¹ * (2 * (4 * γ) / √(2 * Real.pi)))
  · simp only [hξ, ↓reduceIte]
    have hp : bochnerFourier (fun x : ℝ ↦ (psiDeriv (2 * γ) x : ℂ)) ξ =
        ((√(2 * Real.pi) * Real.sinh (4 * γ * ξ / 2) / Real.sinh (Real.pi * ξ / 2) : ℝ) : ℂ) := by
      simpa only [psiDeriv_def, h4γ] using Real.bochnerFourier_sin_div_cosh_add_cos hα hξ
    rw [hp]
    have hch_ne : Real.cosh ((Real.pi - 4 * γ) * ξ / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have hs_ne : Real.sinh (Real.pi * ξ / 2) ≠ 0 := sinh_pi_mul_half_ne_zero hξ
    exact_mod_cast (by
      rw [show 4 * γ * ξ / 2 = 2 * γ * ξ by ring]
      field_simp [Real.pi_pos.ne', hsqrt_pos.ne', hch_ne, hs_ne]
      rw [hsq_sqrt]
      ring :
        (2 * Real.cosh ((Real.pi - 4 * γ) * ξ / 2) * Real.sinh (2 * γ * ξ) /
              Real.sinh (Real.pi * ξ / 2)) *
            (2 * √(2 * Real.pi) * Real.cosh ((Real.pi - 4 * γ) * ξ / 2))⁻¹ =
          (2 * Real.pi)⁻¹ *
            (√(2 * Real.pi) * Real.sinh (4 * γ * ξ / 2) / Real.sinh (Real.pi * ξ / 2)))

private lemma integrable_chiDeriv {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) :
    Integrable (chiDeriv (4 * γ)) := by
  have hrew : chiDeriv (4 * γ) =
      fun x : ℝ ↦ 2 * Real.sin (2 * (4 * γ)) / (Real.cosh (2 * x) - Real.cos (2 * (4 * γ))) :=
    funext (chiDeriv_def (4 * γ))
  rw [hrew]
  exact Real.integrable_sin_div_cosh_sub_cos (four_mul_mem_Ioo_zero_pi hγ)

private lemma integrable_psiDeriv {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) :
    Integrable (psiDeriv (2 * γ)) := by
  have hrew : psiDeriv (2 * γ) =
      fun x : ℝ ↦ 2 * Real.sin (4 * γ) / (Real.cosh (2 * x) + Real.cos (4 * γ)) := by
    ext x; rw [psiDeriv_def, show 2 * (2 * γ) = 4 * γ by ring]
  rw [hrew]
  exact Real.integrable_sin_div_cosh_add_cos (four_mul_mem_Ioo_neg_pi_pi hγ)

private lemma memLp_two_psiDeriv {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) :
    MemLp (psiDeriv (2 * γ)) 2 volume := by
  have hrew : psiDeriv (2 * γ) =
      fun x : ℝ ↦ 2 * Real.sin (4 * γ) / (Real.cosh (2 * x) + Real.cos (4 * γ)) := by
    ext x; rw [psiDeriv_def, show 2 * (2 * γ) = 4 * γ by ring]
  rw [hrew]
  exact Real.memLp_two_sin_div_cosh_add_cos (four_mul_mem_Ioo_neg_pi_pi hγ)

private lemma continuous_chiDeriv {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) :
    Continuous (chiDeriv (4 * γ)) := by
  have hden : ∀ x : ℝ, Real.cosh (2 * x) - Real.cos (2 * (4 * γ)) ≠ 0 := fun x ↦
    (Real.cosh_two_mul_sub_cos_pos (four_mul_mem_Ioo_zero_pi hγ) x).ne'
  have hrew : chiDeriv (4 * γ) =
      fun x : ℝ ↦ 2 * Real.sin (2 * (4 * γ)) / (Real.cosh (2 * x) - Real.cos (2 * (4 * γ))) :=
    funext (chiDeriv_def (4 * γ))
  rw [hrew]
  exact continuous_const.div
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub continuous_const) hden

private lemma continuous_psiDeriv {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) :
    Continuous (psiDeriv (2 * γ)) := by
  have hden : ∀ x : ℝ, Real.cosh (2 * x) + Real.cos (2 * (2 * γ)) ≠ 0 := fun x ↦ by
    rw [show 2 * (2 * γ) = 4 * γ by ring]
    exact (Real.cosh_two_mul_add_cos_pos (four_mul_mem_Ioo_neg_pi_pi hγ) x).ne'
  have hrew : psiDeriv (2 * γ) =
      fun x : ℝ ↦ 2 * Real.sin (2 * (2 * γ)) / (Real.cosh (2 * x) + Real.cos (2 * (2 * γ))) :=
    funext (psiDeriv_def (2 * γ))
  rw [hrew]
  exact continuous_const.div
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).add continuous_const) hden

private lemma abs_chiDeriv_le {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) (x : ℝ) :
    |chiDeriv (4 * γ) x| ≤ 2 / (1 - Real.cos (2 * (4 * γ))) := by
  have hy : 4 * γ ∈ Set.Ioo 0 Real.pi := four_mul_mem_Ioo_zero_pi hγ
  have hden0 : 0 < 1 - Real.cos (2 * (4 * γ)) := by
    simpa using Real.cosh_two_mul_sub_cos_pos hy 0
  have hden : 1 - Real.cos (2 * (4 * γ)) ≤ Real.cosh (2 * x) - Real.cos (2 * (4 * γ)) := by
    linarith [Real.one_le_cosh (2 * x)]
  have hden_pos : 0 < Real.cosh (2 * x) - Real.cos (2 * (4 * γ)) :=
    Real.cosh_two_mul_sub_cos_pos hy x
  rw [chiDeriv_def, abs_div, abs_of_pos hden_pos, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2)]
  refine div_le_div₀ (by positivity) ?_ hden0 hden
  linarith [Real.abs_sin_le_one (2 * (4 * γ))]

private lemma memLp_two_of_integrable_and_bound {f : ℝ → ℝ} (hf : Integrable f)
    {C : ℝ} (hbnd : ∀ x : ℝ, |f x| ≤ C) : MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine (hf.norm.const_mul (max C 0)).mono' (hf.aestronglyMeasurable.pow 2)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, sq, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hbnd x).trans (le_max_left C 0)) (abs_nonneg _)

/-! ### Linear integral equation and uniqueness (`\eqref{Lin_Int}`) -/

/-- The thermodynamic root density `rootDensity γ` solves the linear integral equation for
`γ ∈ (0, π / 4)`. -/
theorem rootDensity_integral_eq {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) (x : ℝ) :
    rootDensity γ x = (2 * Real.pi)⁻¹ * psiDeriv (2 * γ) x +
      (2 * Real.pi)⁻¹ * ∫ x' : ℝ, chiDeriv (4 * γ) (x - x') * rootDensity γ x' := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let conv : ℝ → ℝ := chiDeriv (4 * γ) ⋆[L, volume] rootDensity γ
  let rhs : ℝ → ℝ := fun t ↦ (2 * Real.pi)⁻¹ * psiDeriv (2 * γ) t + (2 * Real.pi)⁻¹ * conv t
  have hk_int : Integrable (chiDeriv (4 * γ)) := integrable_chiDeriv hγ
  have hr_int : Integrable (rootDensity γ) := integrable_rootDensity hγ
  have hk_cont : Continuous (chiDeriv (4 * γ)) := continuous_chiDeriv hγ
  have hk_bdd : BddAbove (Set.range fun t : ℝ ↦ ‖chiDeriv (4 * γ) t‖) :=
    ⟨2 / (1 - Real.cos (2 * (4 * γ))), by
      rintro _ ⟨t, rfl⟩
      simpa only [Real.norm_eq_abs] using abs_chiDeriv_le hγ t⟩
  have hconv_cont : Continuous conv :=
    hk_bdd.continuous_convolution_left_of_integrable L hk_cont hr_int
  have hrhs_cont : Continuous rhs :=
    (continuous_const.mul (continuous_psiDeriv hγ)).add (continuous_const.mul hconv_cont)
  have hconv_int : Integrable conv := hk_int.integrable_convolution L hr_int
  have hrhs_int : Integrable rhs :=
    ((integrable_psiDeriv hγ).const_mul _).add (hconv_int.const_mul _)
  have hconv_bdd : ∀ t : ℝ, |conv t| ≤
      2 / (1 - Real.cos (2 * (4 * γ))) * ∫ x' : ℝ, |rootDensity γ x'| := fun t ↦ by
    let C : ℝ := 2 / (1 - Real.cos (2 * (4 * γ)))
    have hC : 0 ≤ C := by
      have h0 : 0 < 1 - Real.cos (2 * (4 * γ)) := by
        simpa using Real.cosh_two_mul_sub_cos_pos (four_mul_mem_Ioo_zero_pi hγ) 0
      positivity
    rw [show conv t = ∫ x' : ℝ, chiDeriv (4 * γ) (t - x') * rootDensity γ x' from
      MeasureTheory.convolution_mul_swap, ← Real.norm_eq_abs]
    calc
      ‖∫ x' : ℝ, chiDeriv (4 * γ) (t - x') * rootDensity γ x'‖
          ≤ ∫ x' : ℝ, ‖chiDeriv (4 * γ) (t - x') * rootDensity γ x'‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x' : ℝ, C * |rootDensity γ x'| := by
        refine integral_mono_of_nonneg (.of_forall fun x' ↦ norm_nonneg _)
          (hr_int.abs.const_mul C) (.of_forall fun x' ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_chiDeriv_le hγ (t - x')) (abs_nonneg _)
      _ = C * ∫ x' : ℝ, |rootDensity γ x'| := integral_const_mul C _
  have hconv_L2 : MemLp conv 2 volume := memLp_two_of_integrable_and_bound hconv_int hconv_bdd
  have hrhs_L2 : MemLp rhs 2 volume := by
    have hrew : rhs = (2 * Real.pi)⁻¹ • psiDeriv (2 * γ) + (2 * Real.pi)⁻¹ • conv := rfl
    rw [hrew]
    exact ((memLp_two_psiDeriv hγ).const_smul _).add (hconv_L2.const_smul _)
  have hft_eq : ∀ ξ : ℝ,
      bochnerFourier (fun t : ℝ ↦ (rootDensity γ t : ℂ)) ξ =
        bochnerFourier (fun t : ℝ ↦ (rhs t : ℂ)) ξ := by
    intro ξ
    have hrhs_rew : (fun t : ℝ ↦ (rhs t : ℂ)) = fun t : ℝ ↦
        (((2 * Real.pi)⁻¹ * psiDeriv (2 * γ) t + (2 * Real.pi)⁻¹ * conv t : ℝ) : ℂ) := rfl
    have hconv_rew : (fun t : ℝ ↦ (conv t : ℂ)) =
        fun t : ℝ ↦ ((∫ x' : ℝ, chiDeriv (4 * γ) (t - x') * rootDensity γ x' : ℝ) : ℂ) := by
      ext t; simp only [conv, L, MeasureTheory.convolution_mul_swap]
    rw [hrhs_rew, bochnerFourier_ofReal_add ((integrable_psiDeriv hγ).const_mul _)
      (hconv_int.const_mul _), bochnerFourier_ofReal_const_mul,
      bochnerFourier_ofReal_const_mul, hconv_rew,
      bochnerFourier_ofReal_mul_convolution hk_int hr_int]
    have hid := rootDensity_bochnerFourier_identity hγ ξ
    simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] at hid ⊢
    rw [← hid]
    ring
  have hae : rootDensity γ =ᵐ[volume] rhs :=
    ae_eq_of_bochnerFourier_eq hr_int (memLp_two_rootDensity hγ) hrhs_int hrhs_L2 hft_eq
  have heq : rootDensity γ = rhs :=
    (Continuous.ae_eq_iff_eq volume (continuous_rootDensity hγ) hrhs_cont).mp hae
  simpa only [rhs, conv, L, MeasureTheory.convolution_mul_swap] using congrFun heq x

/-- Uniqueness (almost everywhere) of the `L¹ ∩ L²` solution to the linear integral equation for
`rootDensity γ`. -/
theorem rootDensity_unique_ae {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) {ρ : ℝ → ℝ}
    (hρ_int : Integrable ρ) (hρ_L2 : MemLp ρ 2 volume)
    (hρ_eq : ρ =ᵐ[volume] fun x : ℝ ↦ (2 * Real.pi)⁻¹ * psiDeriv (2 * γ) x +
      (2 * Real.pi)⁻¹ * ∫ x' : ℝ, chiDeriv (4 * γ) (x - x') * ρ x') :
    ρ =ᵐ[volume] rootDensity γ := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hk_int : Integrable (chiDeriv (4 * γ)) := integrable_chiDeriv hγ
  have hconv_eq : (fun x : ℝ ↦ ∫ x' : ℝ, chiDeriv (4 * γ) (x - x') * ρ x') =
      chiDeriv (4 * γ) ⋆[L, volume] ρ := by
    ext x; exact MeasureTheory.convolution_mul_swap.symm
  have hconv_int : Integrable (fun x : ℝ ↦ ∫ x' : ℝ, chiDeriv (4 * γ) (x - x') * ρ x') := by
    rw [hconv_eq]; exact hk_int.integrable_convolution L hρ_int
  have hft_eq : ∀ ξ : ℝ,
      bochnerFourier (fun x : ℝ ↦ (ρ x : ℂ)) ξ =
        bochnerFourier (fun x : ℝ ↦ (rootDensity γ x : ℂ)) ξ := by
    intro ξ
    have hft_rhs : bochnerFourier (fun x : ℝ ↦ (ρ x : ℂ)) ξ =
        ((2 * Real.pi)⁻¹ : ℂ) * bochnerFourier (fun x : ℝ ↦ (psiDeriv (2 * γ) x : ℂ)) ξ +
          ((2 * Real.pi)⁻¹ * √(2 * Real.pi) : ℂ) *
            bochnerFourier (fun x : ℝ ↦ (chiDeriv (4 * γ) x : ℂ)) ξ *
            bochnerFourier (fun x : ℝ ↦ (ρ x : ℂ)) ξ := by
      conv_lhs =>
        rw [bochnerFourier_ofReal_congr_ae hρ_eq ξ,
          bochnerFourier_ofReal_add ((integrable_psiDeriv hγ).const_mul _)
            (hconv_int.const_mul _),
          bochnerFourier_ofReal_const_mul, bochnerFourier_ofReal_const_mul,
          bochnerFourier_ofReal_mul_convolution hk_int hρ_int]
      push_cast
      ring
    have hlin : ((1 : ℂ) - ((2 * Real.pi)⁻¹ * √(2 * Real.pi) : ℂ) *
          bochnerFourier (fun x : ℝ ↦ (chiDeriv (4 * γ) x : ℂ)) ξ) *
          bochnerFourier (fun x : ℝ ↦ (ρ x : ℂ)) ξ =
        ((2 * Real.pi)⁻¹ : ℂ) * bochnerFourier (fun x : ℝ ↦ (psiDeriv (2 * γ) x : ℂ)) ξ := by
      rw [sub_mul, one_mul]
      conv_lhs => lhs; rw [hft_rhs]
      push_cast
      ring
    exact mul_left_cancel₀ (one_sub_chiDeriv_bochnerFourier_ne_zero hγ ξ)
      (hlin.trans (rootDensity_bochnerFourier_identity hγ ξ).symm)
  exact ae_eq_of_bochnerFourier_eq hρ_int hρ_L2 (integrable_rootDensity hγ)
    (memLp_two_rootDensity hγ) hft_eq

/-- Uniqueness of the `L¹ ∩ L²` solution to the linear integral equation for `rootDensity γ`. -/
theorem rootDensity_unique {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) {ρ : ℝ → ℝ}
    (hρ_int : Integrable ρ) (hρ_L2 : MemLp ρ 2 volume)
    (hρ_eq : ∀ x : ℝ, ρ x = (2 * Real.pi)⁻¹ * psiDeriv (2 * γ) x +
      (2 * Real.pi)⁻¹ * ∫ x' : ℝ, chiDeriv (4 * γ) (x - x') * ρ x') :
    ρ =ᵐ[volume] rootDensity γ :=
  rootDensity_unique_ae hγ hρ_int hρ_L2 (.of_forall hρ_eq)

/-! ### Bare and dressed 4-string excitation energies -/

/-- Exact formula for the bare 4-string driving energy:
`bareEnergyX0 γ x = -sin (2 * γ) * psiDeriv (2 * γ) x`. -/
theorem bareEnergyX0_eq {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) (x : ℝ) :
    bareEnergyX0 γ x = -Real.sin (2 * γ) * psiDeriv (2 * γ) x := by
  let A : ℝ := -((Real.cosh (2 * x) + 1) * Real.cos (2 * γ))
  let B : ℝ := Real.sinh (2 * x) * Real.sin (2 * γ)
  let N : ℝ := 2 * Real.sin (2 * γ) ^ 2
  have hnum : -2 * Complex.sinh (2 * Complex.I * (γ : ℂ)) ^ 2 = (N : ℂ) := by
    rw [show (2 : ℂ) * Complex.I * (γ : ℂ) = ((2 * γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.sinh_mul_I, ← Complex.ofReal_sin]
    push_cast [N]
    rw [mul_pow, Complex.I_sq]
    ring
  have hcosh_2Iγ : Complex.cosh (2 * Complex.I * (γ : ℂ)) = (Real.cos (2 * γ) : ℂ) := by
    rw [show (2 : ℂ) * Complex.I * (γ : ℂ) = ((2 * γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.cosh_mul_I, ← Complex.ofReal_cos]
  have hd1 : Complex.cosh (2 * ((x : ℂ) + (Real.pi : ℂ) / 2 * Complex.I - Complex.I * (γ : ℂ))) -
      Complex.cosh (2 * Complex.I * (γ : ℂ)) = (A : ℂ) + (B : ℂ) * Complex.I := by
    have hsplit : 2 * ((x : ℂ) + (Real.pi : ℂ) / 2 * Complex.I - Complex.I * (γ : ℂ)) =
        ((2 * x : ℝ) : ℂ) + ((Real.pi - 2 * γ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hsplit, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub,
      Real.sin_pi_sub, hcosh_2Iγ]
    push_cast [A, B]; ring
  have hd2 : Complex.cosh (2 * ((x : ℂ) - (Real.pi : ℂ) / 2 * Complex.I + Complex.I * (γ : ℂ))) -
      Complex.cosh (2 * Complex.I * (γ : ℂ)) = (A : ℂ) - (B : ℂ) * Complex.I := by
    have hsplit : 2 * ((x : ℂ) - (Real.pi : ℂ) / 2 * Complex.I + Complex.I * (γ : ℂ)) =
        ((2 * x : ℝ) : ℂ) - ((Real.pi - 2 * γ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hsplit, Complex.cosh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub,
      Real.sin_pi_sub, hcosh_2Iγ]
    push_cast [A, B]; ring
  have hsq :
      A ^ 2 + B ^ 2 = (Real.cosh (2 * x) + 1) * (Real.cosh (2 * x) + Real.cos (4 * γ)) := by
    have hch : Real.sinh (2 * x) ^ 2 = Real.cosh (2 * x) ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (2 * x)]
    have hsin : Real.sin (2 * γ) ^ 2 = 1 - Real.cos (2 * γ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (2 * γ)]
    have hcos4 : Real.cos (4 * γ) = 2 * Real.cos (2 * γ) ^ 2 - 1 := by
      have h := Real.cos_two_mul (2 * γ)
      rwa [show 2 * (2 * γ) = 4 * γ by ring] at h
    dsimp only [A, B]
    rw [show (-((Real.cosh (2 * x) + 1) * Real.cos (2 * γ))) ^ 2 +
          (Real.sinh (2 * x) * Real.sin (2 * γ)) ^ 2 =
        (Real.cosh (2 * x) + 1) ^ 2 * Real.cos (2 * γ) ^ 2 +
          Real.sinh (2 * x) ^ 2 * Real.sin (2 * γ) ^ 2 by ring, hch, hsin, hcos4]
    ring
  have hch1 : 0 < Real.cosh (2 * x) + 1 := by linarith [Real.one_le_cosh (2 * x)]
  have hden_pos : 0 < Real.cosh (2 * x) + Real.cos (4 * γ) :=
    Real.cosh_two_mul_add_cos_pos (four_mul_mem_Ioo_neg_pi_pi hγ) x
  have hAB_pos : 0 < A ^ 2 + B ^ 2 := by rw [hsq]; exact mul_pos hch1 hden_pos
  have hd_prod : ((A : ℂ) + (B : ℂ) * Complex.I) * ((A : ℂ) - (B : ℂ) * Complex.I) =
      ((A ^ 2 + B ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hd1_ne : (A : ℂ) + (B : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have hp : ((A : ℂ) + (B : ℂ) * Complex.I) * ((A : ℂ) - (B : ℂ) * Complex.I) = 0 := by
      rw [h0, zero_mul]
    rw [hd_prod, Complex.ofReal_eq_zero] at hp
    exact hAB_pos.ne' hp
  have hd2_ne : (A : ℂ) - (B : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have hp : ((A : ℂ) + (B : ℂ) * Complex.I) * ((A : ℂ) - (B : ℂ) * Complex.I) = 0 := by
      rw [h0, mul_zero]
    rw [hd_prod, Complex.ofReal_eq_zero] at hp
    exact hAB_pos.ne' hp
  have hsum : eps0 γ (x + Real.pi / 2 * Complex.I - Complex.I * γ) +
      eps0 γ (x - Real.pi / 2 * Complex.I + Complex.I * γ) =
      ((-Real.sin (2 * γ) * psiDeriv (2 * γ) x : ℝ) : ℂ) := by
    rw [eps0_def, eps0_def, hnum, hd1, hd2, div_add_div _ _ hd1_ne hd2_ne, hd_prod]
    have hnum_comb : (N : ℂ) * ((A : ℂ) - (B : ℂ) * Complex.I) +
        ((A : ℂ) + (B : ℂ) * Complex.I) * (N : ℂ) = ((2 * N * A : ℝ) : ℂ) := by
      push_cast; ring
    rw [hnum_comb, ← Complex.ofReal_div]
    congr 1
    rw [psiDeriv_def, hsq, show 2 * (2 * γ) = 4 * γ by ring]
    have hsin4 : Real.sin (4 * γ) = 2 * Real.sin (2 * γ) * Real.cos (2 * γ) := by
      have h := Real.sin_two_mul (2 * γ)
      rwa [show 2 * (2 * γ) = 4 * γ by ring] at h
    dsimp only [N, A]
    rw [hsin4]
    field_simp [hch1.ne', hden_pos.ne']
  rw [bareEnergyX0_def, hsum, Complex.ofReal_re]

/-- The dressed energy `dressedEnergyX γ` is integrable on `ℝ` for `γ ∈ (0, π / 4)`. -/
theorem integrable_dressedEnergyX {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) :
    Integrable (dressedEnergyX γ) := by
  have hrew : dressedEnergyX γ = fun x : ℝ ↦ -2 * Real.pi * Real.sin (2 * γ) * rootDensity γ x :=
    funext (dressedEnergyX_def γ)
  rw [hrew]
  exact (integrable_rootDensity hγ).const_mul _

/-- The dressed energy `dressedEnergyX γ` belongs to `L²(ℝ)` for `γ ∈ (0, π / 4)`. -/
theorem memLp_two_dressedEnergyX {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) :
    MemLp (dressedEnergyX γ) 2 volume := by
  have hrew : dressedEnergyX γ = (-2 * Real.pi * Real.sin (2 * γ)) • rootDensity γ := by
    ext x; exact dressedEnergyX_def γ x
  rw [hrew]
  exact (memLp_two_rootDensity hγ).const_smul (-2 * Real.pi * Real.sin (2 * γ))

/-- The dressed energy `dressedEnergyX γ` satisfies the linear integral equation with driving term
`bareEnergyX0 γ`. -/
theorem dressedEnergyX_integral_eq {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) (x : ℝ) :
    dressedEnergyX γ x = bareEnergyX0 γ x +
      (2 * Real.pi)⁻¹ * ∫ x' : ℝ, chiDeriv (4 * γ) (x - x') * dressedEnergyX γ x' := by
  have hrho := congrArg (-2 * Real.pi * Real.sin (2 * γ) * ·) (rootDensity_integral_eq hγ x)
  rw [← dressedEnergyX_def] at hrho
  have hmul : -2 * Real.pi * Real.sin (2 * γ) * ((2 * Real.pi)⁻¹ * psiDeriv (2 * γ) x) =
      bareEnergyX0 γ x := by
    rw [bareEnergyX0_eq hγ]
    field_simp [Real.pi_pos.ne']
  have hint : -2 * Real.pi * Real.sin (2 * γ) *
      ((2 * Real.pi)⁻¹ * ∫ x' : ℝ, chiDeriv (4 * γ) (x - x') * rootDensity γ x') =
      (2 * Real.pi)⁻¹ * ∫ x' : ℝ, chiDeriv (4 * γ) (x - x') * dressedEnergyX γ x' := by
    have h1 : (2 * Real.pi)⁻¹ *
        ∫ x' : ℝ, chiDeriv (4 * γ) (x - x') * dressedEnergyX γ x' =
        (2 * Real.pi)⁻¹ *
          ((-2 * Real.pi * Real.sin (2 * γ)) *
            ∫ x' : ℝ, chiDeriv (4 * γ) (x - x') * rootDensity γ x') := by
      congr 1
      rw [← integral_const_mul]
      congr 1
      ext x'
      rw [dressedEnergyX_def]
      ring
    rw [h1]
    ring
  rw [mul_add, hmul, hint] at hrho
  exact hrho

/-- Uniqueness of the `L¹ ∩ L²` solution to the dressed energy linear integral equation. -/
theorem dressedEnergyX_unique {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) {ε : ℝ → ℝ}
    (hε_int : Integrable ε) (hε_L2 : MemLp ε 2 volume)
    (hε_eq : ∀ x : ℝ, ε x = bareEnergyX0 γ x +
      (2 * Real.pi)⁻¹ * ∫ x' : ℝ, chiDeriv (4 * γ) (x - x') * ε x') :
    ε =ᵐ[volume] dressedEnergyX γ := by
  let c : ℝ := -2 * Real.pi * Real.sin (2 * γ)
  have hsin_pos : 0 < Real.sin (2 * γ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hγ.1]) (by linarith [hγ.2, Real.pi_pos])
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hsin_pos.ne'
  let ρ : ℝ → ℝ := fun x ↦ c⁻¹ * ε x
  have hρ_int : Integrable ρ := hε_int.const_mul c⁻¹
  have hρ_L2 : MemLp ρ 2 volume := hε_L2.const_smul c⁻¹
  have hρ_eq : ∀ x : ℝ, ρ x = (2 * Real.pi)⁻¹ * psiDeriv (2 * γ) x +
      (2 * Real.pi)⁻¹ * ∫ x' : ℝ, chiDeriv (4 * γ) (x - x') * ρ x' := by
    intro x
    have hεx := congrArg (c⁻¹ * ·) (hε_eq x)
    have hbare : c⁻¹ * bareEnergyX0 γ x = (2 * Real.pi)⁻¹ * psiDeriv (2 * γ) x := by
      rw [bareEnergyX0_eq hγ]
      dsimp only [c]
      field_simp [Real.pi_pos.ne', hsin_pos.ne']
    have hint : c⁻¹ * ((2 * Real.pi)⁻¹ * ∫ x' : ℝ, chiDeriv (4 * γ) (x - x') * ε x') =
        (2 * Real.pi)⁻¹ * ∫ x' : ℝ, chiDeriv (4 * γ) (x - x') * ρ x' := by
      have h1 : (2 * Real.pi)⁻¹ * ∫ x' : ℝ, chiDeriv (4 * γ) (x - x') * ρ x' =
          (2 * Real.pi)⁻¹ * (c⁻¹ * ∫ x' : ℝ, chiDeriv (4 * γ) (x - x') * ε x') := by
        congr 1
        rw [← integral_const_mul]
        congr 1
        ext x'
        dsimp only [ρ]
        ring
      rw [h1]
      ring
    rw [mul_add, hbare, hint] at hεx
    exact hεx
  filter_upwards [rootDensity_unique hγ hρ_int hρ_L2 hρ_eq] with x hx
  have hmul := congrArg (c * ·) hx
  dsimp only [ρ] at hmul
  rwa [mul_inv_cancel_left₀ hc_ne, ← dressedEnergyX_def] at hmul

/-! ### Fermi velocity (`\eqref{vF}`) -/

private lemma tendsto_tanh_atTop : Filter.Tendsto Real.tanh Filter.atTop (𝓝 1) := by
  have hrew : Real.tanh = fun x : ℝ ↦
      (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) := by
    ext x
    rw [Real.tanh_eq]
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hneg : Real.exp (-x) / Real.exp x = Real.exp (-(2 * x)) := by
      rw [← Real.exp_sub]; congr 1; ring
    have h1 : (Real.exp x - Real.exp (-x)) / Real.exp x = 1 - Real.exp (-(2 * x)) := by
      rw [sub_div, div_self hexp_pos.ne', hneg]
    have h2 : (Real.exp x + Real.exp (-x)) / Real.exp x = 1 + Real.exp (-(2 * x)) := by
      rw [add_div, div_self hexp_pos.ne', hneg]
    rw [← div_div_div_cancel_right₀ hexp_pos.ne', h1, h2]
  rw [hrew]
  have hexp0 : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-(2 * x))) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop (by norm_num))
  have hlim : Filter.Tendsto (fun x : ℝ ↦ (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))))
      Filter.atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub hexp0).div (tendsto_const_nhds.add hexp0) (by norm_num)
  simpa using hlim

/-- Derivative of `rootDensity γ` at `x` for `γ ∈ (0, π / 4)`. -/
theorem hasDerivAt_rootDensity {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) (x : ℝ) :
    HasDerivAt (rootDensity γ)
      (-(Real.pi / (Real.pi - 4 * γ)) * Real.tanh (Real.pi * x / (Real.pi - 4 * γ)) *
        rootDensity γ x) x := by
  have hpi : 0 < Real.pi - 4 * γ := pi_sub_four_mul_pos hγ
  let a : ℝ := Real.pi / (Real.pi - 4 * γ)
  have hinner : HasDerivAt (fun t : ℝ ↦ 2 * (Real.pi - 4 * γ) * Real.cosh (a * t))
      (2 * (Real.pi - 4 * γ) * (Real.sinh (a * x) * a)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    exact (Real.hasDerivAt_cosh (a * x)).comp x hlin |>.const_mul _
  have hden_ne : 2 * (Real.pi - 4 * γ) * Real.cosh (a * x) ≠ 0 :=
    by positivity [Real.cosh_pos (a * x)]
  have hinv := hinner.inv hden_ne
  change HasDerivAt (fun t : ℝ ↦ (2 * (Real.pi - 4 * γ) * Real.cosh (a * t))⁻¹) _ x at hinv
  have hfun : (fun t : ℝ ↦ (2 * (Real.pi - 4 * γ) * Real.cosh (a * t))⁻¹) = rootDensity γ := by
    ext t
    rw [rootDensity_def, show a * t = Real.pi * t / (Real.pi - 4 * γ) by dsimp only [a]; ring]
  rw [hfun] at hinv
  convert hinv using 1
  rw [rootDensity_def, Real.tanh_eq_sinh_div_cosh, show Real.pi * x / (Real.pi - 4 * γ) = a * x by
    dsimp only [a]; ring]
  have hch_ne : Real.cosh (a * x) ≠ 0 := (Real.cosh_pos _).ne'
  dsimp only [a] at hch_ne ⊢
  field_simp [hpi.ne', hch_ne]

/-- Derivative of `dressedEnergyX γ` at `x` for `γ ∈ (0, π / 4)`. -/
theorem hasDerivAt_dressedEnergyX {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) (x : ℝ) :
    HasDerivAt (dressedEnergyX γ)
      (2 * Real.pi * fermiVelocity γ * Real.tanh (Real.pi * x / (Real.pi - 4 * γ)) *
        rootDensity γ x) x := by
  have hpi : 0 < Real.pi - 4 * γ := pi_sub_four_mul_pos hγ
  have hd := (hasDerivAt_rootDensity hγ x).const_mul (-2 * Real.pi * Real.sin (2 * γ))
  have hfun : (fun t : ℝ ↦ -2 * Real.pi * Real.sin (2 * γ) * rootDensity γ t) =
      dressedEnergyX γ := funext fun t ↦ (dressedEnergyX_def γ t).symm
  rw [hfun] at hd
  convert hd using 1
  rw [fermiVelocity_def]
  field_simp [hpi.ne']

/-- Fermi velocity formula `\eqref{vF}`:
`lim_{Λ → ∞} (2π)⁻¹ (ρ^x(Λ))⁻¹ (d/dΛ) ε^x(Λ) = v_F`. -/
theorem fermiVelocity_eq {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) :
    Filter.Tendsto
      (fun Λ : ℝ ↦ (2 * Real.pi)⁻¹ * (rootDensity γ Λ)⁻¹ * deriv (dressedEnergyX γ) Λ)
      Filter.atTop (𝓝 (fermiVelocity γ)) := by
  have hpi : 0 < Real.pi - 4 * γ := pi_sub_four_mul_pos hγ
  have ha : 0 < Real.pi / (Real.pi - 4 * γ) := div_pos Real.pi_pos hpi
  have hrew : (fun Λ : ℝ ↦ (2 * Real.pi)⁻¹ * (rootDensity γ Λ)⁻¹ * deriv (dressedEnergyX γ) Λ) =
      fun Λ : ℝ ↦ fermiVelocity γ * Real.tanh ((Real.pi / (Real.pi - 4 * γ)) * Λ) := by
    ext Λ
    rw [(hasDerivAt_dressedEnergyX hγ Λ).deriv]
    have hρ_ne : rootDensity γ Λ ≠ 0 := (rootDensity_pos hγ Λ).ne'
    rw [show Real.pi * Λ / (Real.pi - 4 * γ) = (Real.pi / (Real.pi - 4 * γ)) * Λ by ring]
    field_simp [Real.pi_pos.ne', hρ_ne]
  rw [hrew]
  have hlim : Filter.Tendsto
      (fun Λ : ℝ ↦ fermiVelocity γ * Real.tanh ((Real.pi / (Real.pi - 4 * γ)) * Λ))
      Filter.atTop (𝓝 (fermiVelocity γ * 1)) :=
    (tendsto_tanh_atTop.comp (Filter.tendsto_id.const_mul_atTop ha)).const_mul _
  simpa using hlim

/-! ### Ground state energy density (`\eqref{einf}`) -/

/-- Thermodynamic ground state energy density `\eqref{einf}`:
`e_∞ = -(sin(2γ) / 2) ∫ (sinh(2γω) / sinh(πω / 2)) / cosh((π - 4γ)ω / 2) dω`. -/
theorem groundEnergyDensity_eq {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) :
    groundEnergyDensity γ = -(Real.sin (2 * γ) / 2) *
      ∫ ω : ℝ, (Real.sinh (2 * γ * ω) / Real.sinh (Real.pi * ω / 2)) /
        Real.cosh ((Real.pi - 4 * γ) * ω / 2) := by
  let f : ℝ → ℂ := fun x ↦ (psiDeriv (2 * γ) x : ℂ)
  let g : ℝ → ℂ := fun x ↦ (rootDensity γ x : ℂ)
  have hf_int : Integrable f := Complex.ofRealCLM.integrable_comp (integrable_psiDeriv hγ)
  have hf_L2 : MemLp f 2 volume := Complex.ofRealCLM.comp_memLp' (memLp_two_psiDeriv hγ)
  have hg_int : Integrable g := Complex.ofRealCLM.integrable_comp (integrable_rootDensity hγ)
  have hg_L2 : MemLp g 2 volume := Complex.ofRealCLM.comp_memLp' (memLp_two_rootDensity hγ)
  have hparseval := hf_int.integral_inner_bochnerFourier_eq hf_L2 hg_int hg_L2
  have hR : ∫ x : ℝ, ⟪f x, g x⟫_ℂ =
      ((∫ x : ℝ, psiDeriv (2 * γ) x * rootDensity γ x : ℝ) : ℂ) := by
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans (integral_ofReal (𝕜 := ℂ))
    dsimp only [f, g]
    rw [RCLike.inner_apply', Complex.conj_ofReal, ← Complex.ofReal_mul]
    rfl
  have hne0 : ∀ᵐ ω ∂(volume : Measure ℝ), ω ≠ 0 := ae_iff.mpr (by simp)
  have hL : ∫ ω : ℝ, ⟪bochnerFourier f ω, bochnerFourier g ω⟫_ℂ =
      ((∫ ω : ℝ, (1 / 2 : ℝ) * ((Real.sinh (2 * γ * ω) / Real.sinh (Real.pi * ω / 2)) /
        Real.cosh ((Real.pi - 4 * γ) * ω / 2)) : ℝ) : ℂ) := by
    refine (integral_congr_ae ?_).trans (integral_ofReal (𝕜 := ℂ))
    filter_upwards [hne0] with ω hω
    have hα : 4 * γ ∈ Set.Ioo (-Real.pi) Real.pi := four_mul_mem_Ioo_neg_pi_pi hγ
    have h4γ : 2 * (2 * γ) = 4 * γ := by ring
    have hfω : bochnerFourier f ω =
        ((√(2 * Real.pi) * Real.sinh (2 * γ * ω) / Real.sinh (Real.pi * ω / 2) : ℝ) : ℂ) := by
      have h := Real.bochnerFourier_sin_div_cosh_add_cos hα hω
      simpa only [f, psiDeriv_def, h4γ, show 4 * γ * ω / 2 = 2 * γ * ω by ring] using h
    have hgω : bochnerFourier g ω =
        ((2 * √(2 * Real.pi) * Real.cosh ((Real.pi - 4 * γ) * ω / 2))⁻¹ : ℂ) :=
      bochnerFourier_rootDensity hγ ω
    rw [hfω, hgω, RCLike.inner_apply', Complex.conj_ofReal]
    have hsqrt_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hch_pos : 0 < Real.cosh ((Real.pi - 4 * γ) * ω / 2) := Real.cosh_pos _
    have hs_ne : Real.sinh (Real.pi * ω / 2) ≠ 0 := sinh_pi_mul_half_ne_zero hω
    have hr : (√(2 * Real.pi) * Real.sinh (2 * γ * ω) / Real.sinh (Real.pi * ω / 2)) *
        (2 * √(2 * Real.pi) * Real.cosh ((Real.pi - 4 * γ) * ω / 2))⁻¹ =
        1 / 2 * (Real.sinh (2 * γ * ω) / Real.sinh (Real.pi * ω / 2) /
          Real.cosh ((Real.pi - 4 * γ) * ω / 2)) := by
      field_simp [hsqrt_pos.ne', hch_pos.ne', hs_ne]
    have hrC := congrArg Complex.ofReal hr
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_one] at hrC
    change _ = Complex.ofReal _
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
    exact hrC
  have hreal : ∫ x : ℝ, psiDeriv (2 * γ) x * rootDensity γ x =
      (1 / 2 : ℝ) * ∫ ω : ℝ, (Real.sinh (2 * γ * ω) / Real.sinh (Real.pi * ω / 2)) /
        Real.cosh ((Real.pi - 4 * γ) * ω / 2) := by
    have hC := hL.symm.trans (hparseval.trans hR)
    rw [Complex.ofReal_inj] at hC
    rw [← hC, integral_const_mul]
  rw [groundEnergyDensity_def]
  have hbare : (fun x : ℝ ↦ bareEnergyX0 γ x * rootDensity γ x) =
      fun x : ℝ ↦ (-Real.sin (2 * γ)) * (psiDeriv (2 * γ) x * rootDensity γ x) := by
    ext x; rw [bareEnergyX0_eq hγ, mul_assoc]
  rw [hbare, integral_const_mul, hreal]
  ring

end Papers.arxiv_2307_11511
