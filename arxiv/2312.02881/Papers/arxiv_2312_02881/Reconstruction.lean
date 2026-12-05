module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Alexander Kurganov, Michael
   Redle, Vladimir Zeitlin, "Divergence-Free Flux Globalization Based Well-Balanced
   Path-Conservative Central-Upwind Schemes for Rotating Shallow Water Magnetohydrodynamics",
   arXiv:2312.02881 (v1), https://arxiv.org/abs/2312.02881. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.FiniteVolume.WENO
public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2312_02881.Defs

import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generalized Minmod, WENO-Z5, Cubic Depth Solver, and WB PCCU Numerical Flux

Spatial reconstruction operators, nonlinear cubic water-depth root selection, and well-balanced
path-conservative central-upwind (WB PCCU) numerical fluxes for the 1-D and 2-D MRSW schemes in
Alina Chertock, Alexander Kurganov, Michael Redle, and Vladimir Zeitlin (`arXiv:2312.02881v1`),
formalized under standard Lean axioms.

## Main declarations
- Generalized minmod: `minmod3`, `genMinmodSlope1D`, `reconLinear1D`, `reconMinus1D`,
  `reconPlus1D`, `genMinmodSlope2DX`, `genMinmodSlope2DY`, `reconE`, `reconW`, `reconN`, `reconS`.
- Fifth-order WENO-Z: `wenoZ5Parabolic`, `wenoZ5Beta`, `wenoZ5Tau`, `wenoZ5LinearWeight`,
  `wenoZ5Alpha`, `wenoZ5Omega`, `wenoZ5InterpMinus`, `wenoZ5InterpPlus`.
- Cubic depth & PCCU: `depthCubicLHS`, `IsPositiveDepthRoot`, `depthCrit`, `solveDepthCubic`,
  `wbPccuFlux`, `localSpeedPlus`, `localSpeedMinus`.

## Source correspondence
- `main-v.tex` (`arXiv:2312.02881v1`): `\label{2.18}`,
  `\label{2.29}`, `\label{2.44}` (lines 480–570); `\label{3.17}`, `\label{3.33}`–`\label{3.36}`
  (lines 838–1000); `\label{appxA}` (lines 1822–1880); `\label{appB}` (lines 1881–1917).
-/
public section
namespace Papers.arxiv_2312_02881
open NumericalAnalysis.FiniteVolume
/-! ### 1. 1-D and 2-D Generalized Minmod Piecewise Linear Reconstruction -/
/-- Three-argument `minmod` limiter on `ℝ`. -/
noncomputable def minmod3 (c₁ c₂ c₃ : ℝ) : ℝ :=
  if 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ then min c₁ (min c₂ c₃)
  else if c₁ < 0 ∧ c₂ < 0 ∧ c₃ < 0 then max c₁ (max c₂ c₃) else 0
theorem minmod3_def (c₁ c₂ c₃ : ℝ) :
    minmod3 c₁ c₂ c₃ = if 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ then min c₁ (min c₂ c₃)
      else if c₁ < 0 ∧ c₂ < 0 ∧ c₃ < 0 then max c₁ (max c₂ c₃) else 0 := by rfl
private lemma minmod3_eq_max_min (c₁ c₂ c₃ : ℝ) :
    minmod3 c₁ c₂ c₃ = max (min c₁ (min c₂ c₃)) (min 0 (max c₁ (max c₂ c₃))) := by
  rw [minmod3_def]; simp only [min_def, max_def]; grind
/-- Composition identity expressing `minmod3` via `NumericalAnalysis.FiniteVolume.minmod`. -/
theorem minmod3_eq_minmod (c₁ c₂ c₃ : ℝ) : minmod3 c₁ c₂ c₃ = minmod (minmod c₁ c₂) c₃ := by
  rw [minmod3_def, minmod_def, minmod_def]; simp only [min_def, max_def]; grind
/-- Closed-form lattice representation of `minmod3` without conditional branches. -/
theorem minmod3_eq_max_add_min (c₁ c₂ c₃ : ℝ) :
    minmod3 c₁ c₂ c₃ = max 0 (min c₁ (min c₂ c₃)) + min 0 (max c₁ (max c₂ c₃)) := by
  rw [minmod3_def]; simp only [min_def, max_def]; grind
@[simp, grind =] theorem minmod3_self (c : ℝ) : minmod3 c c c = c := by
  rw [minmod3_eq_minmod, minmod_self, minmod_self]
@[grind =] theorem minmod3_zero : minmod3 0 0 0 = 0 := minmod3_self 0
private lemma minmod3_swap13 (c₁ c₂ c₃ : ℝ) : minmod3 c₁ c₂ c₃ = minmod3 c₃ c₂ c₁ := by
  rw [minmod3_def, minmod3_def]; simp only [min_def, max_def]; grind
/-- Oddness of `minmod3` under simultaneous negation of its arguments. -/
theorem minmod3_neg (c₁ c₂ c₃ : ℝ) : minmod3 (-c₁) (-c₂) (-c₃) = -minmod3 c₁ c₂ c₃ := by
  rw [minmod3_eq_minmod, minmod3_eq_minmod, minmod_neg, minmod_neg]
/-- Positive homogeneity of `minmod3` for $\alpha \ge 0$. -/
theorem minmod3_mul_of_nonneg {α : ℝ} (hα : 0 ≤ α) (c₁ c₂ c₃ : ℝ) :
    minmod3 (α * c₁) (α * c₂) (α * c₃) = α * minmod3 c₁ c₂ c₃ := by
  rw [minmod3_eq_minmod, minmod3_eq_minmod, minmod_mul_of_nonneg hα, minmod_mul_of_nonneg hα]
/-- Contraction bound $|\mathrm{minmod}(c_1, c_2, c_3)| \le \min(|c_1|, |c_2|, |c_3|)$. -/
theorem abs_minmod3_le (c₁ c₂ c₃ : ℝ) : |minmod3 c₁ c₂ c₃| ≤ min |c₁| (min |c₂| |c₃|) := by
  rw [minmod3_eq_minmod, ← min_assoc]
  exact (abs_minmod_le_min _ c₃).trans (min_le_min_right |c₃| (abs_minmod_le_min c₁ c₂))
/-- $\ell^\infty$-nonexpansiveness (1-Lipschitz bound) of `minmod3`. -/
theorem abs_minmod3_sub_le (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    |minmod3 a₁ a₂ a₃ - minmod3 b₁ b₂ b₃| ≤ max |a₁ - b₁| (max |a₂ - b₂| |a₃ - b₃|) := by
  rw [minmod3_eq_max_min, minmod3_eq_max_min]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ((abs_min_sub_min_le_max _ _ _ _).trans
    (max_le_max_left _ (abs_min_sub_min_le_max _ _ _ _))) ((abs_min_sub_min_le_max _ _ _ _).trans
    (max_le ?_ ((abs_max_sub_max_le_max _ _ _ _).trans
      (max_le_max_left _ (abs_max_sub_max_le_max _ _ _ _))))))
  simp only [sub_self, abs_zero]; exact (abs_nonneg _).trans (le_max_left _ _)
/-- Nonexpansive sum bound $|\mathrm{minmod}(a) + \mathrm{minmod}(b)| \le \max_i |a_i + b_i|$. -/
theorem abs_minmod3_add_le (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    |minmod3 a₁ a₂ a₃ + minmod3 b₁ b₂ b₃| ≤ max |a₁ + b₁| (max |a₂ + b₂| |a₃ + b₃|) := by
  simpa only [minmod3_neg, sub_neg_eq_add] using abs_minmod3_sub_le a₁ a₂ a₃ (-b₁) (-b₂) (-b₃)
private lemma minmod3_scale_self {Θ : ℝ} (hΘ : 1 ≤ Θ) (c : ℝ) :
    minmod3 (Θ * c) c (Θ * c) = c := by
  rw [minmod3_eq_max_min]; rcases le_total 0 c with hc | hc
  · have hΘc : c ≤ Θ * c := by nlinarith
    simp only [min_def, max_def]; grind
  · have hΘc : Θ * c ≤ c := by nlinarith
    simp only [min_def, max_def]; grind
private lemma minmod3_bounds_of_first (c₁ c₂ c₃ : ℝ) :
    min 0 c₁ ≤ minmod3 c₁ c₂ c₃ ∧ minmod3 c₁ c₂ c₃ ≤ max 0 c₁ := by
  rw [minmod3_def]; simp only [min_def, max_def]; grind
/-- 1-D generalized minmod slope $(\psi_y)_k$ with parameter $\Theta$ and spacing $\Delta y$. -/
noncomputable def genMinmodSlope1D (Θ dy : ℝ) (ψ : ℤ → ℝ) (k : ℤ) : ℝ :=
  minmod3 (Θ * (ψ (k + 1) - ψ k) / dy) ((ψ (k + 1) - ψ (k - 1)) / (2 * dy))
    (Θ * (ψ k - ψ (k - 1)) / dy)
/-- 1-D piecewise linear reconstruction $\widetilde\psi(y)$ inside cell $C_k$. -/
noncomputable def reconLinear1D (Θ dy y0 : ℝ) (ψ : ℤ → ℝ) (k : ℤ) (y : ℝ) : ℝ :=
  ψ k + genMinmodSlope1D Θ dy ψ k * (y - (y0 + ((k : ℝ) + 1 / 2) * dy))
/-- Left-sided reconstructed point value $\psi^-_{k+1/2}$ at interface $y_{k+1/2}$. -/
noncomputable def reconMinus1D (Θ dy : ℝ) (ψ : ℤ → ℝ) (k : ℤ) : ℝ :=
  ψ k + dy / 2 * genMinmodSlope1D Θ dy ψ k
/-- Right-sided reconstructed point value $\psi^+_{k+1/2}$ at interface $y_{k+1/2}$. -/
noncomputable def reconPlus1D (Θ dy : ℝ) (ψ : ℤ → ℝ) (k : ℤ) : ℝ :=
  ψ (k + 1) - dy / 2 * genMinmodSlope1D Θ dy ψ (k + 1)
theorem genMinmodSlope1D_def (Θ dy : ℝ) (ψ : ℤ → ℝ) (k : ℤ) :
    genMinmodSlope1D Θ dy ψ k = minmod3 (Θ * (ψ (k + 1) - ψ k) / dy)
      ((ψ (k + 1) - ψ (k - 1)) / (2 * dy)) (Θ * (ψ k - ψ (k - 1)) / dy) := by rfl
theorem reconLinear1D_def (Θ dy y0 : ℝ) (ψ : ℤ → ℝ) (k : ℤ) (y : ℝ) :
    reconLinear1D Θ dy y0 ψ k y =
      ψ k + genMinmodSlope1D Θ dy ψ k * (y - (y0 + ((k : ℝ) + 1 / 2) * dy)) := by rfl
theorem reconMinus1D_def (Θ dy : ℝ) (ψ : ℤ → ℝ) (k : ℤ) :
    reconMinus1D Θ dy ψ k = ψ k + dy / 2 * genMinmodSlope1D Θ dy ψ k := by rfl
theorem reconPlus1D_def (Θ dy : ℝ) (ψ : ℤ → ℝ) (k : ℤ) :
    reconPlus1D Θ dy ψ k = ψ (k + 1) - dy / 2 * genMinmodSlope1D Θ dy ψ (k + 1) := by rfl
/-- Expression of `genMinmodSlope1D` via `forwardDiff`, `centralDiff`, and `backwardDiff`. -/
theorem genMinmodSlope1D_eq_minmod3_diff (Θ dy : ℝ) (ψ : ℤ → ℝ) (k : ℤ) :
    genMinmodSlope1D Θ dy ψ k = minmod3 (Θ * forwardDiff dy ψ k) (centralDiff dy ψ k)
      (Θ * backwardDiff dy ψ k) := by
  rw [genMinmodSlope1D_def, forwardDiff_def, centralDiff_def, backwardDiff_def]
  simp only [smul_eq_mul, div_eq_mul_inv]; congr 1 <;> ring
/-- At $\Theta = 1$, `genMinmodSlope1D` equals `NumericalAnalysis.FiniteVolume.minmodSlope`. -/
theorem genMinmodSlope1D_one (dy : ℝ) (ψ : ℤ → ℝ) (k : ℤ) :
    genMinmodSlope1D 1 dy ψ k = minmodSlope dy (ψ (k - 1)) (ψ k) (ψ (k + 1)) := by
  rw [genMinmodSlope1D_def, minmodSlope_def]
  set a := (ψ k - ψ (k - 1)) / dy; set b := (ψ (k + 1) - ψ k) / dy
  have hmid : (ψ (k + 1) - ψ (k - 1)) / (2 * dy) = (a + b) / 2 := by
    simp only [a, b, div_eq_mul_inv, mul_inv_rev]; ring
  rw [one_mul, one_mul, hmid, minmod3_def, minmod_def]; simp only [min_def, max_def]; grind
@[simp] theorem genMinmodSlope1D_const (Θ dy c : ℝ) (k : ℤ) :
    genMinmodSlope1D Θ dy (fun _ ↦ c) k = 0 := by simp [genMinmodSlope1D_def]
@[simp] theorem reconMinus1D_const (Θ dy c : ℝ) (k : ℤ) :
    reconMinus1D Θ dy (fun _ ↦ c) k = c := by simp [reconMinus1D_def]
@[simp] theorem reconPlus1D_const (Θ dy c : ℝ) (k : ℤ) :
    reconPlus1D Θ dy (fun _ ↦ c) k = c := by simp [reconPlus1D_def]
/-- Oddness of `genMinmodSlope1D` under field negation. -/
theorem genMinmodSlope1D_neg (Θ dy : ℝ) (ψ : ℤ → ℝ) (k : ℤ) :
    genMinmodSlope1D Θ dy (fun m ↦ -ψ m) k = -genMinmodSlope1D Θ dy ψ k := by
  rw [genMinmodSlope1D_def, genMinmodSlope1D_def, ← minmod3_neg]; congr 1 <;> ring
private lemma reconPlus1D_eq_reconMinus1D_reflect (Θ dy : ℝ) (ψ : ℤ → ℝ) (k : ℤ) :
    reconPlus1D Θ dy ψ k = reconMinus1D Θ dy (fun m ↦ ψ (2 * k + 1 - m)) k := by
  rw [reconPlus1D_def, reconMinus1D_def]
  have hslope : genMinmodSlope1D Θ dy (fun m ↦ ψ (2 * k + 1 - m)) k =
      -genMinmodSlope1D Θ dy ψ (k + 1) := by
    rw [genMinmodSlope1D_def, genMinmodSlope1D_def, minmod3_swap13, ← minmod3_neg,
      show 2 * k + 1 - k = k + 1 by omega, show 2 * k + 1 - (k + 1) = k by omega,
      show 2 * k + 1 - (k - 1) = k + 1 + 1 by omega, show k + 1 - 1 = k by omega]
    congr 1 <;> ring
  rw [hslope, show 2 * k + 1 - k = k + 1 by omega]; ring
/-- Exact slope recovery on affine grid profiles ($\Theta \ge 1$, $\Delta y > 0$). -/
theorem genMinmodSlope1D_affine {Θ dy y0 c₀ c₁ : ℝ} (hΘ : 1 ≤ Θ) (hdy : 0 < dy)
    {ψ : ℤ → ℝ} (hψ : ∀ m : ℤ, ψ m = c₀ + c₁ * (y0 + ((m : ℝ) + 1 / 2) * dy)) (k : ℤ) :
    genMinmodSlope1D Θ dy ψ k = c₁ := by
  rw [genMinmodSlope1D_def, hψ (k + 1), hψ k, hψ (k - 1)]; push_cast
  convert minmod3_scale_self hΘ c₁ using 2 <;> (field_simp [hdy.ne']; ring)
/-- Exact evaluation of `reconMinus1D` on affine profiles ($\Theta \ge 1$, $\Delta y > 0$). -/
theorem reconMinus1D_affine {Θ dy y0 c₀ c₁ : ℝ} (hΘ : 1 ≤ Θ) (hdy : 0 < dy)
    {ψ : ℤ → ℝ} (hψ : ∀ m : ℤ, ψ m = c₀ + c₁ * (y0 + ((m : ℝ) + 1 / 2) * dy)) (k : ℤ) :
    reconMinus1D Θ dy ψ k = c₀ + c₁ * (y0 + ((k : ℝ) + 1) * dy) := by
  rw [reconMinus1D_def, genMinmodSlope1D_affine hΘ hdy hψ k, hψ k]; ring
/-- Exact evaluation of `reconPlus1D` on affine profiles ($\Theta \ge 1$, $\Delta y > 0$). -/
theorem reconPlus1D_affine {Θ dy y0 c₀ c₁ : ℝ} (hΘ : 1 ≤ Θ) (hdy : 0 < dy)
    {ψ : ℤ → ℝ} (hψ : ∀ m : ℤ, ψ m = c₀ + c₁ * (y0 + ((m : ℝ) + 1 / 2) * dy)) (k : ℤ) :
    reconPlus1D Θ dy ψ k = c₀ + c₁ * (y0 + ((k : ℝ) + 1) * dy) := by
  rw [reconPlus1D_def, genMinmodSlope1D_affine hΘ hdy hψ (k + 1), hψ (k + 1)]; push_cast; ring
/-- Interface range preservation for `reconMinus1D` ($0 \le \Theta \le 2$, $\Delta y > 0$). -/
theorem reconMinus1D_mem_uIcc {Θ dy : ℝ} (hΘ0 : 0 ≤ Θ) (hΘ2 : Θ ≤ 2) (hdy : 0 < dy)
    (ψ : ℤ → ℝ) (k : ℤ) :
    min (ψ k) (ψ (k + 1)) ≤ reconMinus1D Θ dy ψ k ∧
      reconMinus1D Θ dy ψ k ≤ max (ψ k) (ψ (k + 1)) := by
  have hscale : dy / 2 * genMinmodSlope1D Θ dy ψ k =
      minmod3 (Θ / 2 * (ψ (k + 1) - ψ k)) ((ψ (k + 1) - ψ (k - 1)) / 4)
        (Θ / 2 * (ψ k - ψ (k - 1))) := by
    rw [genMinmodSlope1D_def, ← minmod3_mul_of_nonneg (by linarith : 0 ≤ dy / 2)]
    congr 1 <;> [field_simp [hdy.ne']; (field_simp [hdy.ne']; ring); field_simp [hdy.ne']]
  obtain ⟨hlo, hhi⟩ := minmod3_bounds_of_first (Θ / 2 * (ψ (k + 1) - ψ k))
    ((ψ (k + 1) - ψ (k - 1)) / 4) (Θ / 2 * (ψ k - ψ (k - 1)))
  rw [reconMinus1D_def, hscale]; rcases le_total (ψ k) (ψ (k + 1)) with hle | hle
  · have hΘd0 : 0 ≤ Θ / 2 * (ψ (k + 1) - ψ k) := mul_nonneg (by linarith) (sub_nonneg.mpr hle)
    rw [min_eq_left hΘd0] at hlo; rw [max_eq_right hΘd0] at hhi
    rw [min_eq_left hle, max_eq_right hle]; exact ⟨by linarith, by nlinarith⟩
  · have hΘd0 : Θ / 2 * (ψ (k + 1) - ψ k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hle)
    rw [min_eq_right hΘd0] at hlo; rw [max_eq_left hΘd0] at hhi
    rw [min_eq_right hle, max_eq_left hle]; exact ⟨by nlinarith, by linarith⟩
/-- Interface range preservation for `reconPlus1D` ($0 \le \Theta \le 2$, $\Delta y > 0$). -/
theorem reconPlus1D_mem_uIcc {Θ dy : ℝ} (hΘ0 : 0 ≤ Θ) (hΘ2 : Θ ≤ 2) (hdy : 0 < dy)
    (ψ : ℤ → ℝ) (k : ℤ) :
    min (ψ k) (ψ (k + 1)) ≤ reconPlus1D Θ dy ψ k ∧
      reconPlus1D Θ dy ψ k ≤ max (ψ k) (ψ (k + 1)) := by
  rw [reconPlus1D_eq_reconMinus1D_reflect]
  have h := reconMinus1D_mem_uIcc hΘ0 hΘ2 hdy (fun m ↦ ψ (2 * k + 1 - m)) k
  rwa [show 2 * k + 1 - k = k + 1 by omega, show 2 * k + 1 - (k + 1) = k by omega,
    min_comm, max_comm] at h
private lemma abs_recon1D_pm_add_le (Θ h : ℝ) (a b : ℤ → ℝ) (k : ℤ) :
    |(a k + h / 2 * genMinmodSlope1D Θ h a k) + (b k + h / 2 * genMinmodSlope1D Θ h b k)| ≤
      (1 + max |Θ| (1 / 2)) *
        max |a (k - 1) + b (k - 1)| (max |a k + b k| |a (k + 1) + b (k + 1)|) ∧
    |(a k - h / 2 * genMinmodSlope1D Θ h a k) + (b k - h / 2 * genMinmodSlope1D Θ h b k)| ≤
      (1 + max |Θ| (1 / 2)) *
        max |a (k - 1) + b (k - 1)| (max |a k + b k| |a (k + 1) + b (k + 1)|) := by
  set M := max |a (k - 1) + b (k - 1)| (max |a k + b k| |a (k + 1) + b (k + 1)|)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have hMm1 : |a (k - 1) + b (k - 1)| ≤ M := le_max_left _ _
  have hM1 : |a k + b k| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMp1 : |a (k + 1) + b (k + 1)| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  set S := h / 2 * (genMinmodSlope1D Θ h a k + genMinmodSlope1D Θ h b k)
  have hdiv (z : ℝ) : |h| / 2 * |z / h| ≤ |z| / 2 := by
    by_cases hh : h = 0
    · rw [hh, abs_zero, zero_div, zero_mul]; positivity
    · rw [abs_div]; field_simp [abs_ne_zero.mpr hh]; rfl
  have hterm (u v : ℝ) (hu : |u| ≤ M) (hv : |v| ≤ M) :
      |h| / 2 * |(Θ * (u - v)) / h| ≤ max |Θ| (1 / 2) * M := by
    refine (hdiv _).trans ?_; rw [abs_mul]
    exact (by nlinarith [abs_nonneg Θ, abs_sub u v] : |Θ| * |u - v| / 2 ≤ |Θ| * M).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0)
  have hS : |S| ≤ max |Θ| (1 / 2) * M := by
    dsimp only [S]; rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left (abs_minmod3_add_le _ _ _ _ _ _) (by positivity)).trans ?_
    rw [mul_max_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (by positivity)]
    refine max_le (by rw [show Θ * (a (k + 1) - a k) / h + Θ * (b (k + 1) - b k) / h =
        (Θ * ((a (k + 1) + b (k + 1)) - (a k + b k))) / h by ring]; exact hterm _ _ hMp1 hM1)
      (max_le ?_ (by rw [show Θ * (a k - a (k - 1)) / h + Θ * (b k - b (k - 1)) / h =
        (Θ * ((a k + b k) - (a (k - 1) + b (k - 1)))) / h by ring]; exact hterm _ _ hM1 hMm1))
    rw [show (a (k + 1) - a (k - 1)) / (2 * h) + (b (k + 1) - b (k - 1)) / (2 * h) =
        (((a (k + 1) + b (k + 1)) - (a (k - 1) + b (k - 1))) / 2) / h by ring]
    refine (hdiv _).trans ((?_ : _ ≤ (1 / 2) * M).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hM0))
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub (a (k + 1) + b (k + 1)) (a (k - 1) + b (k - 1))]
  exact ⟨by rw [show (a k + h / 2 * genMinmodSlope1D Θ h a k) +
      (b k + h / 2 * genMinmodSlope1D Θ h b k) = (a k + b k) + S by dsimp [S]; ring]
            linarith [abs_add_le (a k + b k) S],
    by rw [show (a k - h / 2 * genMinmodSlope1D Θ h a k) +
        (b k - h / 2 * genMinmodSlope1D Θ h b k) = (a k + b k) - S by dsimp [S]; ring]
       linarith [abs_sub (a k + b k) S]⟩
/-- 2-D $x$-directional generalized minmod slope $(\psi_x)_{j,k}$. -/
noncomputable def genMinmodSlope2DX (Θ dx : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  minmod3 (Θ * (ψ j k - ψ (j - 1) k) / dx) ((ψ (j + 1) k - ψ (j - 1) k) / (2 * dx))
    (Θ * (ψ (j + 1) k - ψ j k) / dx)
/-- 2-D $y$-directional generalized minmod slope $(\psi_y)_{j,k}$. -/
noncomputable def genMinmodSlope2DY (Θ dy : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  minmod3 (Θ * (ψ j k - ψ j (k - 1)) / dy) ((ψ j (k + 1) - ψ j (k - 1)) / (2 * dy))
    (Θ * (ψ j (k + 1) - ψ j k) / dy)
/-- East interface reconstructed value $\psi^{\mathrm{E}}_{j,k}$. -/
noncomputable def reconE (Θ dx : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  ψ j k + dx / 2 * genMinmodSlope2DX Θ dx ψ j k
/-- West interface reconstructed value $\psi^{\mathrm{W}}_{j,k}$. -/
noncomputable def reconW (Θ dx : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  ψ j k - dx / 2 * genMinmodSlope2DX Θ dx ψ j k
/-- North interface reconstructed value $\psi^{\mathrm{N}}_{j,k}$. -/
noncomputable def reconN (Θ dy : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  ψ j k + dy / 2 * genMinmodSlope2DY Θ dy ψ j k
/-- South interface reconstructed value $\psi^{\mathrm{S}}_{j,k}$. -/
noncomputable def reconS (Θ dy : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  ψ j k - dy / 2 * genMinmodSlope2DY Θ dy ψ j k
theorem genMinmodSlope2DX_def (Θ dx : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) :
    genMinmodSlope2DX Θ dx ψ j k = minmod3 (Θ * (ψ j k - ψ (j - 1) k) / dx)
      ((ψ (j + 1) k - ψ (j - 1) k) / (2 * dx)) (Θ * (ψ (j + 1) k - ψ j k) / dx) := by rfl
theorem genMinmodSlope2DY_def (Θ dy : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) :
    genMinmodSlope2DY Θ dy ψ j k = minmod3 (Θ * (ψ j k - ψ j (k - 1)) / dy)
      ((ψ j (k + 1) - ψ j (k - 1)) / (2 * dy)) (Θ * (ψ j (k + 1) - ψ j k) / dy) := by rfl
theorem reconE_def (Θ dx : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) :
    reconE Θ dx ψ j k = ψ j k + dx / 2 * genMinmodSlope2DX Θ dx ψ j k := by rfl
theorem reconW_def (Θ dx : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) :
    reconW Θ dx ψ j k = ψ j k - dx / 2 * genMinmodSlope2DX Θ dx ψ j k := by rfl
theorem reconN_def (Θ dy : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) :
    reconN Θ dy ψ j k = ψ j k + dy / 2 * genMinmodSlope2DY Θ dy ψ j k := by rfl
theorem reconS_def (Θ dy : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) :
    reconS Θ dy ψ j k = ψ j k - dy / 2 * genMinmodSlope2DY Θ dy ψ j k := by rfl
private lemma genMinmodSlope2DX_eq_1D (Θ dx : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) :
    genMinmodSlope2DX Θ dx ψ j k = genMinmodSlope1D Θ dx (fun m ↦ ψ m k) j := by
  rw [genMinmodSlope2DX_def, genMinmodSlope1D_def, minmod3_swap13]
private lemma genMinmodSlope2DY_eq_1D (Θ dy : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) :
    genMinmodSlope2DY Θ dy ψ j k = genMinmodSlope1D Θ dy (ψ j) k := by
  rw [genMinmodSlope2DY_def, genMinmodSlope1D_def, minmod3_swap13]
@[simp] theorem genMinmodSlope2DX_const (Θ dx c : ℝ) (j k : ℤ) :
    genMinmodSlope2DX Θ dx (fun _ _ ↦ c) j k = 0 := by simp [genMinmodSlope2DX_eq_1D]
@[simp] theorem genMinmodSlope2DY_const (Θ dy c : ℝ) (j k : ℤ) :
    genMinmodSlope2DY Θ dy (fun _ _ ↦ c) j k = 0 := by simp [genMinmodSlope2DY_eq_1D]
@[simp] theorem reconE_const (Θ dx c : ℝ) (j k : ℤ) :
    reconE Θ dx (fun _ _ ↦ c) j k = c := by simp [reconE_def]
@[simp] theorem reconW_const (Θ dx c : ℝ) (j k : ℤ) :
    reconW Θ dx (fun _ _ ↦ c) j k = c := by simp [reconW_def]
@[simp] theorem reconN_const (Θ dy c : ℝ) (j k : ℤ) :
    reconN Θ dy (fun _ _ ↦ c) j k = c := by simp [reconN_def]
@[simp] theorem reconS_const (Θ dy c : ℝ) (j k : ℤ) :
    reconS Θ dy (fun _ _ ↦ c) j k = c := by simp [reconS_def]
/-- Oddness of `genMinmodSlope2DX` under negation of the 2-D field. -/
theorem genMinmodSlope2DX_neg (Θ dx : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) :
    genMinmodSlope2DX Θ dx (fun m n ↦ -ψ m n) j k = -genMinmodSlope2DX Θ dx ψ j k := by
  rw [genMinmodSlope2DX_eq_1D, genMinmodSlope2DX_eq_1D, genMinmodSlope1D_neg]
/-- Oddness of `genMinmodSlope2DY` under negation of the 2-D field. -/
theorem genMinmodSlope2DY_neg (Θ dy : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) :
    genMinmodSlope2DY Θ dy (fun m n ↦ -ψ m n) j k = -genMinmodSlope2DY Θ dy ψ j k := by
  rw [genMinmodSlope2DY_eq_1D, genMinmodSlope2DY_eq_1D, genMinmodSlope1D_neg]
/-- Oddness of `reconE` under negation of the 2-D field. -/
theorem reconE_neg (Θ dx : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) :
    reconE Θ dx (fun m n ↦ -ψ m n) j k = -reconE Θ dx ψ j k := by
  rw [reconE_def, reconE_def, genMinmodSlope2DX_neg]; ring
/-- Oddness of `reconW` under negation of the 2-D field. -/
theorem reconW_neg (Θ dx : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) :
    reconW Θ dx (fun m n ↦ -ψ m n) j k = -reconW Θ dx ψ j k := by
  rw [reconW_def, reconW_def, genMinmodSlope2DX_neg]; ring
/-- Oddness of `reconN` under negation of the 2-D field. -/
theorem reconN_neg (Θ dy : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) :
    reconN Θ dy (fun m n ↦ -ψ m n) j k = -reconN Θ dy ψ j k := by
  rw [reconN_def, reconN_def, genMinmodSlope2DY_neg]; ring
/-- Oddness of `reconS` under negation of the 2-D field. -/
theorem reconS_neg (Θ dy : ℝ) (ψ : ℤ → ℤ → ℝ) (j k : ℤ) :
    reconS Θ dy (fun m n ↦ -ψ m n) j k = -reconS Θ dy ψ j k := by
  rw [reconS_def, reconS_def, genMinmodSlope2DY_neg]; ring
/-- Directional affine exactness along $x$ ($\Theta \ge 1$, $\Delta x > 0$). -/
theorem reconE_eq_reconW_of_affineX {Θ dx x0 c₀ c₁ : ℝ} (hΘ : 1 ≤ Θ) (hdx : 0 < dx)
    {ψ : ℤ → ℤ → ℝ} {k : ℤ}
    (hψ : ∀ m : ℤ, ψ m k = c₀ + c₁ * (x0 + ((m : ℝ) + 1 / 2) * dx)) (j : ℤ) :
    reconE Θ dx ψ j k = c₀ + c₁ * (x0 + ((j : ℝ) + 1) * dx) ∧
      reconW Θ dx ψ (j + 1) k = c₀ + c₁ * (x0 + ((j : ℝ) + 1) * dx) := by
  rw [reconE_def, reconW_def, genMinmodSlope2DX_eq_1D, genMinmodSlope2DX_eq_1D]
  exact ⟨reconMinus1D_affine hΘ hdx hψ j, reconPlus1D_affine hΘ hdx hψ j⟩
/-- Directional affine exactness along $y$ ($\Theta \ge 1$, $\Delta y > 0$). -/
theorem reconN_eq_reconS_of_affineY {Θ dy y0 c₀ c₁ : ℝ} (hΘ : 1 ≤ Θ) (hdy : 0 < dy)
    {ψ : ℤ → ℤ → ℝ} {j : ℤ}
    (hψ : ∀ m : ℤ, ψ j m = c₀ + c₁ * (y0 + ((m : ℝ) + 1 / 2) * dy)) (k : ℤ) :
    reconN Θ dy ψ j k = c₀ + c₁ * (y0 + ((k : ℝ) + 1) * dy) ∧
      reconS Θ dy ψ j (k + 1) = c₀ + c₁ * (y0 + ((k : ℝ) + 1) * dy) := by
  rw [reconN_def, reconS_def, genMinmodSlope2DY_eq_1D, genMinmodSlope2DY_eq_1D]
  exact ⟨reconMinus1D_affine hΘ hdy hψ k, reconPlus1D_affine hΘ hdy hψ k⟩
/-- Sum Lipschitz bound for `reconE` in terms of the three-point stencil of $A + B$. -/
theorem abs_reconE_add_le (Θ dx : ℝ) (A B : ℤ → ℤ → ℝ) (j k : ℤ) :
    |reconE Θ dx A j k + reconE Θ dx B j k| ≤ (1 + max |Θ| (1 / 2)) *
      max |A (j - 1) k + B (j - 1) k| (max |A j k + B j k| |A (j + 1) k + B (j + 1) k|) := by
  rw [reconE_def, reconE_def, genMinmodSlope2DX_eq_1D, genMinmodSlope2DX_eq_1D]
  exact (abs_recon1D_pm_add_le Θ dx (fun m ↦ A m k) (fun m ↦ B m k) j).1
/-- Sum Lipschitz bound for `reconW` in terms of the three-point stencil of $A + B$. -/
theorem abs_reconW_add_le (Θ dx : ℝ) (A B : ℤ → ℤ → ℝ) (j k : ℤ) :
    |reconW Θ dx A j k + reconW Θ dx B j k| ≤ (1 + max |Θ| (1 / 2)) *
      max |A (j - 1) k + B (j - 1) k| (max |A j k + B j k| |A (j + 1) k + B (j + 1) k|) := by
  rw [reconW_def, reconW_def, genMinmodSlope2DX_eq_1D, genMinmodSlope2DX_eq_1D]
  exact (abs_recon1D_pm_add_le Θ dx (fun m ↦ A m k) (fun m ↦ B m k) j).2
/-- Sum Lipschitz bound for `reconN` in terms of the three-point stencil of $A + B$. -/
theorem abs_reconN_add_le (Θ dy : ℝ) (A B : ℤ → ℤ → ℝ) (j k : ℤ) :
    |reconN Θ dy A j k + reconN Θ dy B j k| ≤ (1 + max |Θ| (1 / 2)) *
      max |A j (k - 1) + B j (k - 1)| (max |A j k + B j k| |A j (k + 1) + B j (k + 1)|) := by
  rw [reconN_def, reconN_def, genMinmodSlope2DY_eq_1D, genMinmodSlope2DY_eq_1D]
  exact (abs_recon1D_pm_add_le Θ dy (A j) (B j) k).1
/-- Sum Lipschitz bound for `reconS` in terms of the three-point stencil of $A + B$. -/
theorem abs_reconS_add_le (Θ dy : ℝ) (A B : ℤ → ℤ → ℝ) (j k : ℤ) :
    |reconS Θ dy A j k + reconS Θ dy B j k| ≤ (1 + max |Θ| (1 / 2)) *
      max |A j (k - 1) + B j (k - 1)| (max |A j k + B j k| |A j (k + 1) + B j (k + 1)|) := by
  rw [reconS_def, reconS_def, genMinmodSlope2DY_eq_1D, genMinmodSlope2DY_eq_1D]
  exact (abs_recon1D_pm_add_le Θ dy (A j) (B j) k).2

/-! ### 2. 1-D Fifth-Order WENO-Z Point Interpolant -/
/-- Parabolic point-value interpolants $\mathcal{P}_{k,\ell}(y_{k+1/2})$ ($\ell = 0, 1, 2$). -/
noncomputable def wenoZ5Parabolic (ψ : ℤ → ℝ) (k : ℤ) : Fin 3 → ℝ
  | 0 => (3 / 8 : ℝ) * ψ (k - 2) - (5 / 4 : ℝ) * ψ (k - 1) + (15 / 8 : ℝ) * ψ k
  | 1 => -(1 / 8 : ℝ) * ψ (k - 1) + (3 / 4 : ℝ) * ψ k + (3 / 8 : ℝ) * ψ (k + 1)
  | 2 => (3 / 8 : ℝ) * ψ k + (3 / 4 : ℝ) * ψ (k + 1) - (1 / 8 : ℝ) * ψ (k + 2)
/-- Jiang–Shu smoothness indicators $\beta_{k,\ell}$ ($\ell = 0, 1, 2$) for WENO-Z5. -/
noncomputable def wenoZ5Beta (ψ : ℤ → ℝ) (k : ℤ) : Fin 3 → ℝ
  | 0 => (13 / 12 : ℝ) * (ψ (k - 2) - 2 * ψ (k - 1) + ψ k) ^ 2 +
      (1 / 4 : ℝ) * (ψ (k - 2) - 4 * ψ (k - 1) + 3 * ψ k) ^ 2
  | 1 => (13 / 12 : ℝ) * (ψ (k - 1) - 2 * ψ k + ψ (k + 1)) ^ 2 +
      (1 / 4 : ℝ) * (ψ (k - 1) - ψ (k + 1)) ^ 2
  | 2 => (13 / 12 : ℝ) * (ψ k - 2 * ψ (k + 1) + ψ (k + 2)) ^ 2 +
      (1 / 4 : ℝ) * (3 * ψ k - 4 * ψ (k + 1) + ψ (k + 2)) ^ 2
/-- Fifth-order global oscillation indicator $\tau_{k,5} = |\beta_{k,2} - \beta_{k,0}|$. -/
noncomputable def wenoZ5Tau (ψ : ℤ → ℝ) (k : ℤ) : ℝ := |wenoZ5Beta ψ k 2 - wenoZ5Beta ψ k 0|
/-- Optimal linear weights $(d_0, d_1, d_2) = (1/16, 5/8, 5/16)$ for point interpolation. -/
noncomputable def wenoZ5LinearWeight : Fin 3 → ℝ | 0 => 1 / 16 | 1 => 5 / 8 | 2 => 5 / 16
/-- Unnormalized WENO-Z5 weights $\alpha_{k,\ell}$. -/
noncomputable def wenoZ5Alpha (r : ℕ) (ε : ℝ) (ψ : ℤ → ℝ) (k : ℤ) (l : Fin 3) : ℝ :=
  wenoZ5LinearWeight l * (1 + (wenoZ5Tau ψ k / (wenoZ5Beta ψ k l + ε)) ^ r)
/-- Normalized WENO-Z5 weights $\omega_{k,\ell} = \alpha_{k,\ell} / \sum_m \alpha_{k,m}$. -/
noncomputable def wenoZ5Omega (r : ℕ) (ε : ℝ) (ψ : ℤ → ℝ) (k : ℤ) (l : Fin 3) : ℝ :=
  wenoZ5Alpha r ε ψ k l / ∑ m : Fin 3, wenoZ5Alpha r ε ψ k m
/-- Left-sided fifth-order WENO-Z point interpolant $\psi^-_{k+1/2}$ at $y_{k+1/2}$. -/
noncomputable def wenoZ5InterpMinus (r : ℕ) (ε : ℝ) (ψ : ℤ → ℝ) (k : ℤ) : ℝ :=
  wenoZBlend (wenoZ5Omega r ε ψ k) (wenoZ5Parabolic ψ k)
/-- Mirror-symmetric right-sided fifth-order WENO-Z point interpolant $\psi^+_{k+1/2}$. -/
noncomputable def wenoZ5InterpPlus (r : ℕ) (ε : ℝ) (ψ : ℤ → ℝ) (k : ℤ) : ℝ :=
  wenoZ5InterpMinus r ε (fun m ↦ ψ (2 * k + 1 - m)) k
theorem wenoZ5Tau_def (ψ : ℤ → ℝ) (k : ℤ) :
    wenoZ5Tau ψ k = |wenoZ5Beta ψ k 2 - wenoZ5Beta ψ k 0| := by rfl
theorem wenoZ5Alpha_def (r : ℕ) (ε : ℝ) (ψ : ℤ → ℝ) (k : ℤ) (l : Fin 3) : wenoZ5Alpha r ε ψ k l =
    wenoZ5LinearWeight l * (1 + (wenoZ5Tau ψ k / (wenoZ5Beta ψ k l + ε)) ^ r) := by rfl
theorem wenoZ5Omega_def (r : ℕ) (ε : ℝ) (ψ : ℤ → ℝ) (k : ℤ) (l : Fin 3) :
    wenoZ5Omega r ε ψ k l = wenoZ5Alpha r ε ψ k l / ∑ m : Fin 3, wenoZ5Alpha r ε ψ k m := by rfl
theorem wenoZ5InterpMinus_def (r : ℕ) (ε : ℝ) (ψ : ℤ → ℝ) (k : ℤ) :
    wenoZ5InterpMinus r ε ψ k = wenoZBlend (wenoZ5Omega r ε ψ k) (wenoZ5Parabolic ψ k) := by rfl
theorem wenoZ5InterpPlus_def (r : ℕ) (ε : ℝ) (ψ : ℤ → ℝ) (k : ℤ) :
    wenoZ5InterpPlus r ε ψ k = wenoZ5InterpMinus r ε (fun m ↦ ψ (2 * k + 1 - m)) k := by rfl
/-- Nonnegativity of every Jiang–Shu smoothness indicator $\beta_{k,\ell}$. -/
theorem wenoZ5Beta_nonneg (ψ : ℤ → ℝ) (k : ℤ) (l : Fin 3) : 0 ≤ wenoZ5Beta ψ k l := by
  fin_cases l <;> dsimp [wenoZ5Beta] <;> positivity
@[simp, grind =] theorem sum_wenoZ5LinearWeight : ∑ l : Fin 3, wenoZ5LinearWeight l = 1 := by
  simp only [Fin.sum_univ_three, wenoZ5LinearWeight]; norm_num
/-- At $r = 1$, `wenoZ5Alpha` coincides with `NumericalAnalysis.FiniteVolume.wenoZRawWeight`. -/
theorem wenoZ5Alpha_one (ε : ℝ) (ψ : ℤ → ℝ) (k : ℤ) (l : Fin 3) : wenoZ5Alpha 1 ε ψ k l =
    wenoZRawWeight ε (wenoZ5Tau ψ k) wenoZ5LinearWeight (wenoZ5Beta ψ k) l := by
  rw [wenoZ5Alpha_def, wenoZRawWeight_def, pow_one, add_comm (wenoZ5Beta ψ k l) ε]
private lemma wenoZ5Alpha_pos (r : ℕ) {ε : ℝ} (hε : 0 < ε) (ψ : ℤ → ℝ) (k : ℤ) (l : Fin 3) :
    0 < wenoZ5Alpha r ε ψ k l := by
  rw [wenoZ5Alpha_def, wenoZ5Tau_def]
  have hlw : 0 < wenoZ5LinearWeight l := by
    fin_cases l <;> dsimp [wenoZ5LinearWeight] <;> norm_num
  have hden : 0 < wenoZ5Beta ψ k l + ε := add_pos_of_nonneg_of_pos (wenoZ5Beta_nonneg ψ k l) hε
  have hpow : 0 ≤ (|wenoZ5Beta ψ k 2 - wenoZ5Beta ψ k 0| / (wenoZ5Beta ψ k l + ε)) ^ r :=
    pow_nonneg (div_nonneg (abs_nonneg _) hden.le) r
  exact mul_pos hlw (by linarith)
/-- Strict positivity of every normalized WENO-Z5 weight for $\varepsilon > 0$. -/
theorem wenoZ5Omega_pos (r : ℕ) {ε : ℝ} (hε : 0 < ε) (ψ : ℤ → ℝ) (k : ℤ) (l : Fin 3) :
    0 < wenoZ5Omega r ε ψ k l := div_pos (wenoZ5Alpha_pos r hε ψ k l)
  (Finset.sum_pos (fun m _ ↦ wenoZ5Alpha_pos r hε ψ k m) Finset.univ_nonempty)
/-- Partition-of-unity property $\sum_{\ell=0}^2 \omega_{k,\ell} = 1$ for $\varepsilon > 0$. -/
theorem sum_wenoZ5Omega_eq_one (r : ℕ) {ε : ℝ} (hε : 0 < ε) (ψ : ℤ → ℝ) (k : ℤ) :
    ∑ l : Fin 3, wenoZ5Omega r ε ψ k l = 1 := by
  simp only [wenoZ5Omega_def, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun m _ ↦ wenoZ5Alpha_pos r hε ψ k m) Finset.univ_nonempty).ne'
/-- Exactness of each parabolic substencil interpolant on quadratic grid profiles. -/
theorem wenoZ5Parabolic_quadratic (y0 dy c₀ c₁ c₂ : ℝ) {ψ : ℤ → ℝ}
    (hψ : ∀ m : ℤ, ψ m = c₀ + c₁ * (y0 + ((m : ℝ) + 1 / 2) * dy) +
      c₂ * (y0 + ((m : ℝ) + 1 / 2) * dy) ^ 2) (k : ℤ) (l : Fin 3) :
    wenoZ5Parabolic ψ k l =
      c₀ + c₁ * (y0 + ((k : ℝ) + 1) * dy) + c₂ * (y0 + ((k : ℝ) + 1) * dy) ^ 2 := by
  fin_cases l <;> (dsimp [wenoZ5Parabolic]; simp only [hψ]; push_cast; ring)
/-- Exactness of `wenoZ5InterpMinus` on arbitrary quadratic profiles ($\varepsilon > 0$). -/
theorem wenoZ5InterpMinus_quadratic (r : ℕ) {ε : ℝ} (hε : 0 < ε) (y0 dy c₀ c₁ c₂ : ℝ)
    {ψ : ℤ → ℝ} (hψ : ∀ m : ℤ, ψ m = c₀ + c₁ * (y0 + ((m : ℝ) + 1 / 2) * dy) +
      c₂ * (y0 + ((m : ℝ) + 1 / 2) * dy) ^ 2) (k : ℤ) :
    wenoZ5InterpMinus r ε ψ k =
      c₀ + c₁ * (y0 + ((k : ℝ) + 1) * dy) + c₂ * (y0 + ((k : ℝ) + 1) * dy) ^ 2 := by
  rw [wenoZ5InterpMinus_def, show wenoZ5Parabolic ψ k =
    fun _ ↦ c₀ + c₁ * (y0 + ((k : ℝ) + 1) * dy) + c₂ * (y0 + ((k : ℝ) + 1) * dy) ^ 2 from
      funext (wenoZ5Parabolic_quadratic y0 dy c₀ c₁ c₂ hψ k)]
  exact wenoZBlend_const (sum_wenoZ5Omega_eq_one r hε ψ k) _
/-- Exactness of `wenoZ5InterpPlus` on arbitrary quadratic profiles ($\varepsilon > 0$). -/
theorem wenoZ5InterpPlus_quadratic (r : ℕ) {ε : ℝ} (hε : 0 < ε) (y0 dy c₀ c₁ c₂ : ℝ)
    {ψ : ℤ → ℝ} (hψ : ∀ m : ℤ, ψ m = c₀ + c₁ * (y0 + ((m : ℝ) + 1 / 2) * dy) +
      c₂ * (y0 + ((m : ℝ) + 1 / 2) * dy) ^ 2) (k : ℤ) :
    wenoZ5InterpPlus r ε ψ k =
      c₀ + c₁ * (y0 + ((k : ℝ) + 1) * dy) + c₂ * (y0 + ((k : ℝ) + 1) * dy) ^ 2 := by
  rw [wenoZ5InterpPlus_def]; set Y := y0 + ((k : ℝ) + 1) * dy
  have hrefl (m : ℤ) : ψ (2 * k + 1 - m) = (c₀ + c₁ * (2 * Y) + c₂ * (2 * Y) ^ 2) +
      (-(c₁ + 4 * c₂ * Y)) * (y0 + ((m : ℝ) + 1 / 2) * dy) +
      c₂ * (y0 + ((m : ℝ) + 1 / 2) * dy) ^ 2 := by rw [hψ]; dsimp [Y]; push_cast; ring
  rw [wenoZ5InterpMinus_quadratic r hε y0 dy _ _ _ hrefl k]; dsimp [Y]; ring

/-! ### 3. Cubic Water-Depth Equation and Root Selection -/
/-- Left-hand side $\frac{C}{2 h^2} + g(h + Z) + P$ of the cubic water-depth equation. -/
noncomputable def depthCubicLHS (C g Z P h : ℝ) : ℝ := C / (2 * h ^ 2) + g * (h + Z) + P
/-- Predicate stating that $h > 0$ is a positive root of `depthCubicLHS C g Z P h = E`. -/
def IsPositiveDepthRoot (C g Z P E h : ℝ) : Prop := 0 < h ∧ depthCubicLHS C g Z P h = E
theorem depthCubicLHS_def (C g Z P h : ℝ) :
    depthCubicLHS C g Z P h = C / (2 * h ^ 2) + g * (h + Z) + P := by rfl
@[simp, grind =] theorem depthCubicLHS_apply (C g Z P h : ℝ) :
    depthCubicLHS C g Z P h = C / (2 * h ^ 2) + g * (h + Z) + P := by rfl
theorem isPositiveDepthRoot_def (C g Z P E h : ℝ) :
    IsPositiveDepthRoot C g Z P E h = (0 < h ∧ depthCubicLHS C g Z P h = E) := by rfl
@[simp, grind =] theorem isPositiveDepthRoot_iff (C g Z P E h : ℝ) :
    IsPositiveDepthRoot C g Z P E h ↔ 0 < h ∧ depthCubicLHS C g Z P h = E := by rfl
private lemma depthCubicLHS_sub (C g Z P : ℝ) {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    depthCubicLHS C g Z P h₂ - depthCubicLHS C g Z P h₁ =
      (h₂ - h₁) * (g - C * (h₁ + h₂) / (2 * h₁ ^ 2 * h₂ ^ 2)) := by
  rw [depthCubicLHS_def, depthCubicLHS_def]; field_simp [hh₁, hh₂]; ring
/-- Strict monotonicity of `depthCubicLHS C g Z P` on $(0, \infty)$ for $C \le 0$ and $g > 0$. -/
theorem depthCubicLHS_strictMono_of_neg {C g : ℝ} (hC : C ≤ 0) (hg : 0 < g) (Z P : ℝ) :
    StrictMonoOn (depthCubicLHS C g Z P) (Set.Ioi 0) := fun h₁ hh₁ h₂ hh₂ hlt ↦ by
  rw [Set.mem_Ioi] at hh₁ hh₂; rw [← sub_pos, depthCubicLHS_sub C g Z P hh₁.ne' hh₂.ne']
  have hq : C * (h₁ + h₂) / (2 * h₁ ^ 2 * h₂ ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hC (by linarith)) (by positivity)
  exact mul_pos (sub_pos.mpr hlt) (by linarith)
/-- Unconditional existence and uniqueness of a positive depth root when $C < 0$ and $g > 0$. -/
theorem existsUnique_isPositiveDepthRoot_of_neg {C g : ℝ} (hC : C < 0) (hg : 0 < g)
    (Z P E : ℝ) : ∃! h : ℝ, IsPositiveDepthRoot C g Z P E h := by
  set D := E - g * Z - P; set M := g + |D| - C + 1; have hM : 0 < M := by linarith [abs_nonneg D]
  set hlo := (-C) / (2 * M); set hhi := max 1 ((|D| - C + 1) / g)
  have hhlo_pos : 0 < hlo := div_pos (neg_pos.mpr hC) (by linarith)
  have hhlo_lt1 : hlo < 1 := (div_lt_one (by linarith)).mpr (by linarith [abs_nonneg D])
  have hhhi_ge1 : 1 ≤ hhi := le_max_left _ _; have hlt : hlo < hhi := hhlo_lt1.trans_le hhhi_ge1
  have hlo_val : depthCubicLHS C g Z P hlo < E := by
    have hdiv : C / (2 * hlo ^ 2) < C / (2 * hlo) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : hlo ^ 2 < hlo := by nlinarith [hhlo_pos, hhlo_lt1]
      nlinarith
    have heq : C / (2 * hlo) = -M := by dsimp only [hlo]; field_simp [hC.ne, hM.ne']
    rw [depthCubicLHS_def]
    linarith [mul_lt_mul_of_pos_left hhlo_lt1 hg, neg_abs_le D, heq ▸ hdiv]
  have hhi_val : E < depthCubicLHS C g Z P hhi := by
    have hgh : |D| - C + 1 ≤ hhi * g := (div_le_iff₀ hg).mp (le_max_right _ _)
    have hc_le : C ≤ C / (2 * hhi ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; have : 1 ≤ hhi ^ 2 := one_le_pow₀ hhhi_ge1; nlinarith
    rw [depthCubicLHS_def]; linarith [le_abs_self D]
  have hcont : ContinuousOn (depthCubicLHS C g Z P) (Set.Icc hlo hhi) := by
    refine ((continuousOn_const.div
      (continuousOn_const.mul (continuousOn_pow 2)) fun x hx ↦ ?_).add
      (continuousOn_const.mul (continuousOn_id.add continuousOn_const))).add continuousOn_const
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (hhlo_pos.trans_le hx.1).ne')
  obtain ⟨h, hh_mem, hh_eq⟩ := intermediate_value_Ioo hlt.le hcont ⟨hlo_val, hhi_val⟩
  exact ⟨h, ⟨hhlo_pos.trans hh_mem.1, hh_eq⟩, fun h' hh' ↦
    (depthCubicLHS_strictMono_of_neg hC.le hg Z P).injOn hh'.1 (hhlo_pos.trans hh_mem.1)
      (hh'.2.trans hh_eq.symm)⟩
/-- Unique positive depth root $(E - P) / g - Z$ when $C = 0$, $g > 0$, and $g Z + P < E$. -/
theorem existsUnique_isPositiveDepthRoot_zero {g Z P E : ℝ} (hg : 0 < g) (hE : g * Z + P < E) :
    ∃! h : ℝ, IsPositiveDepthRoot 0 g Z P E h := by
  refine ⟨(E - P) / g - Z, ⟨by linarith [(lt_div_iff₀ hg).mpr (by linarith : Z * g < E - P)],
    by rw [depthCubicLHS_def]; field_simp [hg.ne']; ring⟩, fun h ⟨_, heq⟩ ↦ ?_⟩
  rw [depthCubicLHS_def, zero_div, zero_add] at heq
  apply mul_left_cancel₀ hg.ne'; field_simp [hg.ne']; linarith
/-- Critical depth $h_{\mathrm{crit}} = (C / g)^{1/3}$ for super-Alfvénic flow. -/
noncomputable def depthCrit (C g : ℝ) : ℝ := (C / g) ^ (1 / 3 : ℝ)
theorem depthCrit_def (C g : ℝ) : depthCrit C g = (C / g) ^ (1 / 3 : ℝ) := by rfl
/-- Positivity and cube identity $h_{\mathrm{crit}}^3 = C / g$ for $C > 0$ and $g > 0$. -/
theorem depthCrit_pos_and_pow_three {C g : ℝ} (hC : 0 < C) (hg : 0 < g) :
    0 < depthCrit C g ∧ depthCrit C g ^ 3 = C / g := by
  have hCg : 0 < C / g := div_pos hC hg
  exact ⟨Real.rpow_pos_of_pos hCg _,
    by rw [depthCrit_def, ← Real.rpow_natCast, ← Real.rpow_mul hCg.le]; norm_num⟩
/-- Strict decrease of `depthCubicLHS` on $(0, h_{\mathrm{crit}}]$ for $C > 0$, $g > 0$. -/
theorem depthCubicLHS_strictAntiOn_of_pos {C g : ℝ} (hC : 0 < C) (hg : 0 < g) (Z P : ℝ) :
    StrictAntiOn (depthCubicLHS C g Z P) (Set.Ioc 0 (depthCrit C g)) :=
  fun h₁ ⟨hh₁, hle₁⟩ h₂ ⟨hh₂, hle₂⟩ hlt ↦ by
    obtain ⟨hc_pos, hpow⟩ := depthCrit_pos_and_pow_three hC hg; set hc := depthCrit C g
    have hCeq : C = g * hc ^ 3 := by rw [hpow, mul_div_cancel₀ _ hg.ne']
    have h1 : h₁ ^ 2 * h₂ < hc ^ 3 := by
      rw [show hc ^ 3 = hc ^ 2 * hc by ring]; exact (mul_le_mul_of_nonneg_left hle₂
        (sq_nonneg h₁)).trans_lt (mul_lt_mul_of_pos_right (by nlinarith) hc_pos)
    have h2 : h₁ * h₂ ^ 2 < hc ^ 3 := by
      rw [show hc ^ 3 = hc * hc ^ 2 by ring]; exact (mul_le_mul_of_nonneg_left
        (by nlinarith : h₂ ^ 2 ≤ hc ^ 2) hh₁.le).trans_lt
        (mul_lt_mul_of_pos_right (hlt.trans_le hle₂) (sq_pos_of_pos hc_pos))
    rw [← sub_neg, depthCubicLHS_sub C g Z P hh₁.ne' hh₂.ne']
    refine mul_neg_of_pos_of_neg (sub_pos.mpr hlt) ?_
    rw [sub_neg, lt_div_iff₀ (by positivity), hCeq]
    nlinarith [mul_lt_mul_of_pos_right h1 hh₂, mul_lt_mul_of_pos_left h2 hh₁]
/-- Strict increase of `depthCubicLHS` on $[h_{\mathrm{crit}}, \infty)$ for $C > 0$, $g > 0$. -/
theorem depthCubicLHS_strictMonoOn_of_pos {C g : ℝ} (hC : 0 < C) (hg : 0 < g) (Z P : ℝ) :
    StrictMonoOn (depthCubicLHS C g Z P) (Set.Ici (depthCrit C g)) :=
  fun h₁ hh₁ h₂ hh₂ hlt ↦ by
    rw [Set.mem_Ici] at hh₁ hh₂
    obtain ⟨hc_pos, hpow⟩ := depthCrit_pos_and_pow_three hC hg; set hc := depthCrit C g
    have hh₁_pos : 0 < h₁ := hc_pos.trans_le hh₁; have hh₂_pos : 0 < h₂ := hh₁_pos.trans hlt
    have hCeq : C = g * hc ^ 3 := by rw [hpow, mul_div_cancel₀ _ hg.ne']
    have h1 : hc ^ 3 < h₁ ^ 2 * h₂ := by
      rw [show hc ^ 3 = hc ^ 2 * hc by ring]; exact (mul_le_mul_of_nonneg_right
        (by nlinarith : hc ^ 2 ≤ h₁ ^ 2) hc_pos.le).trans_lt
        (mul_lt_mul_of_pos_left (hh₁.trans_lt hlt) (sq_pos_of_pos hh₁_pos))
    have h2 : hc ^ 3 < h₁ * h₂ ^ 2 := by
      rw [show hc ^ 3 = hc * hc ^ 2 by ring]; exact (mul_le_mul_of_nonneg_right hh₁
        (sq_nonneg hc)).trans_lt (mul_lt_mul_of_pos_left (by nlinarith) hh₁_pos)
    rw [← sub_pos, depthCubicLHS_sub C g Z P hh₁_pos.ne' hh₂_pos.ne']
    refine mul_pos (sub_pos.mpr hlt) ?_; rw [sub_pos, div_lt_iff₀ (by positivity), hCeq]
    nlinarith [mul_lt_mul_of_pos_right h1 hh₂_pos, mul_lt_mul_of_pos_left h2 hh₁_pos]
/-- For $g > 0$, if $h_1 < h_2$ are positive depth roots, any positive root is $h_1$ or $h_2$. -/
theorem eq_or_eq_of_two_isPositiveDepthRoot {C g Z P E h₁ h₂ h : ℝ} (hg : 0 < g) (h12 : h₁ < h₂)
    (hr₁ : IsPositiveDepthRoot C g Z P E h₁) (hr₂ : IsPositiveDepthRoot C g Z P E h₂)
    (hr : IsPositiveDepthRoot C g Z P E h) : h = h₁ ∨ h = h₂ := by
  rcases le_or_gt C 0 with hC | hC
  · exact absurd ((depthCubicLHS_strictMono_of_neg hC hg Z P) hr₁.1 hr₂.1 h12)
      (by rw [hr₁.2, hr₂.2]; exact lt_irrefl E)
  · have h₁_le : h₁ ≤ depthCrit C g := by
      by_contra hc; push Not at hc
      exact absurd ((depthCubicLHS_strictMonoOn_of_pos hC hg Z P) hc.le (hc.trans h12).le h12)
        (by rw [hr₁.2, hr₂.2]; exact lt_irrefl E)
    have h₂_ge : depthCrit C g ≤ h₂ := by
      by_contra hc; push Not at hc
      have habs := (depthCubicLHS_strictAntiOn_of_pos hC hg Z P) ⟨hr₁.1, h₁_le⟩ ⟨hr₂.1, hc.le⟩ h12
      rw [hr₁.2, hr₂.2] at habs; exact lt_irrefl E habs
    rcases le_or_gt h (depthCrit C g) with hh | hh
    · left; exact (depthCubicLHS_strictAntiOn_of_pos hC hg Z P).injOn ⟨hr.1, hh⟩ ⟨hr₁.1, h₁_le⟩
        (hr.2.trans hr₁.2.symm)
    · right; exact (depthCubicLHS_strictMonoOn_of_pos hC hg Z P).injOn hh.le h₂_ge
        (hr.2.trans hr₂.2.symm)
private lemma existsUnique_pair_of_not_existsUnique {C g Z P E : ℝ} (hg : 0 < g)
    (hex : ∃ h, IsPositiveDepthRoot C g Z P E h)
    (hnu : ¬ ∃! h, IsPositiveDepthRoot C g Z P E h) :
    ∃! p : ℝ × ℝ, p.1 < p.2 ∧ IsPositiveDepthRoot C g Z P E p.1 ∧
      IsPositiveDepthRoot C g Z P E p.2 := by
  obtain ⟨r₁, hr₁⟩ := hex
  have ⟨r₂, hr₂, hne⟩ : ∃ r₂, IsPositiveDepthRoot C g Z P E r₂ ∧ r₂ ≠ r₁ := by
    by_contra h; push Not at h; exact hnu ⟨r₁, hr₁, h⟩
  have hab : min r₁ r₂ < max r₁ r₂ := min_lt_max.mpr hne.symm
  have ha : IsPositiveDepthRoot C g Z P E (min r₁ r₂) := by
    rcases min_choice r₁ r₂ with h | h <;> rwa [h]
  have hb : IsPositiveDepthRoot C g Z P E (max r₁ r₂) := by
    rcases max_choice r₁ r₂ with h | h <;> rwa [h]
  refine ⟨(min r₁ r₂, max r₁ r₂), ⟨hab, ha, hb⟩, fun q ⟨hqlt, hq1, hq2⟩ ↦ ?_⟩
  rcases eq_or_eq_of_two_isPositiveDepthRoot hg hab ha hb hq1 with h1 | h1 <;>
    rcases eq_or_eq_of_two_isPositiveDepthRoot hg hab ha hb hq2 with h2 | h2 <;>
    first | exact Prod.ext h1 h2 | linarith
/-- Deterministic positive root selector for the cubic water-depth equation. -/
noncomputable def solveDepthCubic (C g Z P E hRef : ℝ) : ℝ := by
  classical
  exact if h1 : ∃! h, IsPositiveDepthRoot C g Z P E h then h1.choose
    else if h2 : ∃! p : ℝ × ℝ, p.1 < p.2 ∧ IsPositiveDepthRoot C g Z P E p.1 ∧
        IsPositiveDepthRoot C g Z P E p.2 then
      if |h2.choose.1 - hRef| < |h2.choose.2 - hRef| then h2.choose.1 else h2.choose.2
    else if h3 : ∃ h, IsPositiveDepthRoot C g Z P E h then
      if IsPositiveDepthRoot C g Z P E hRef then hRef else h3.choose
    else hRef
/-- Fallback behavior of `solveDepthCubic` when no positive root exists. -/
theorem solveDepthCubic_of_not_exists {C g Z P E : ℝ}
    (hno : ¬ ∃ h, IsPositiveDepthRoot C g Z P E h) (hRef : ℝ) :
    solveDepthCubic C g Z P E hRef = hRef := by
  classical
  have h1 : ¬ ∃! h, IsPositiveDepthRoot C g Z P E h := fun ⟨h, hh, _⟩ ↦ hno ⟨h, hh⟩
  have h2 : ¬ ∃! p : ℝ × ℝ, p.1 < p.2 ∧ IsPositiveDepthRoot C g Z P E p.1 ∧
      IsPositiveDepthRoot C g Z P E p.2 := fun ⟨p, hp, _⟩ ↦ hno ⟨p.1, hp.2.1⟩
  rw [solveDepthCubic]; simp only [h1, h2, hno, ↓reduceDIte]
/-- Under unique solvability, `solveDepthCubic` is independent of `hRef` and returns that root. -/
theorem solveDepthCubic_eq_of_existsUnique {C g Z P E : ℝ}
    (hu : ∃! h, IsPositiveDepthRoot C g Z P E h) (hRef₁ hRef₂ : ℝ) :
    solveDepthCubic C g Z P E hRef₁ = solveDepthCubic C g Z P E hRef₂ ∧
      IsPositiveDepthRoot C g Z P E (solveDepthCubic C g Z P E hRef₁) := by
  classical rw [solveDepthCubic, solveDepthCubic]; simp only [hu, ↓reduceDIte]
  exact ⟨trivial, hu.choose_spec.1⟩
/-- For $C < 0$ and $g > 0$, `solveDepthCubic` always returns the unique positive root. -/
theorem solveDepthCubic_pos_of_neg {C g : ℝ} (hC : C < 0) (hg : 0 < g) (Z P E hRef : ℝ) :
    IsPositiveDepthRoot C g Z P E (solveDepthCubic C g Z P E hRef) :=
  (solveDepthCubic_eq_of_existsUnique (existsUnique_isPositiveDepthRoot_of_neg hC hg Z P E)
    hRef hRef).2
/-- For $C < 0$ and $g > 0$, `solveDepthCubic` is independent of the reference depth `hRef`. -/
theorem solveDepthCubic_indep_hRef_of_neg {C g : ℝ} (hC : C < 0) (hg : 0 < g)
    (Z P E hRef₁ hRef₂ : ℝ) :
    solveDepthCubic C g Z P E hRef₁ = solveDepthCubic C g Z P E hRef₂ :=
  (solveDepthCubic_eq_of_existsUnique (existsUnique_isPositiveDepthRoot_of_neg hC hg Z P E)
    hRef₁ hRef₂).1
/-- Whenever at least one positive root exists, `solveDepthCubic` returns a positive root. -/
theorem isPositiveDepthRoot_solveDepthCubic {C g Z P E : ℝ}
    (hex : ∃ h, IsPositiveDepthRoot C g Z P E h) (hRef : ℝ) :
    IsPositiveDepthRoot C g Z P E (solveDepthCubic C g Z P E hRef) := by
  classical rw [solveDepthCubic]; split_ifs with h1 h2 hlt href <;>
    [exact h1.choose_spec.1; exact h2.choose_spec.1.2.1; exact h2.choose_spec.1.2.2;
     exact href; exact hex.choose_spec]
/-- Exactness of `solveDepthCubic` when the reference depth `h` is itself a positive root. -/
theorem solveDepthCubic_eq_self {C g Z P E h : ℝ} (hg : 0 < g)
    (hr : IsPositiveDepthRoot C g Z P E h) : solveDepthCubic C g Z P E h = h := by
  classical rw [solveDepthCubic]; by_cases h1 : ∃! r, IsPositiveDepthRoot C g Z P E r
  · simp only [h1, ↓reduceDIte]; exact (h1.choose_spec.2 h hr).symm
  · have h2 := existsUnique_pair_of_not_existsUnique hg ⟨h, hr⟩ h1
    simp only [h1, h2, ↓reduceDIte]; obtain ⟨hlt, hr1, hr2⟩ := h2.choose_spec.1
    rcases eq_or_eq_of_two_isPositiveDepthRoot hg hlt hr1 hr2 hr with rfl | rfl
    · simp only [sub_self, abs_zero, abs_pos.mpr (sub_ne_zero.mpr hlt.ne'), ↓reduceIte]
    · simp only [sub_self, abs_zero, not_lt_of_ge (abs_nonneg _), ↓reduceIte]
/-- Existence of a positive depth root in $(a, b)$ when `depthCubicLHS` strictly crosses $E$ across
$[a, b] \subset (0, \infty)$. -/
theorem exists_isPositiveDepthRoot_mem_Ioo {C g Z P E a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hcross : (depthCubicLHS C g Z P a < E ∧ E < depthCubicLHS C g Z P b) ∨
      (depthCubicLHS C g Z P b < E ∧ E < depthCubicLHS C g Z P a)) :
    ∃ r ∈ Set.Ioo a b, IsPositiveDepthRoot C g Z P E r := by
  have hcont : ContinuousOn (depthCubicLHS C g Z P) (Set.Icc a b) := by
    refine ((continuousOn_const.div
      (continuousOn_const.mul (continuousOn_pow 2)) fun x hx ↦ ?_).add
      (continuousOn_const.mul (continuousOn_id.add continuousOn_const))).add continuousOn_const
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (ha.trans_le hx.1).ne')
  rcases hcross with h1 | h2
  · obtain ⟨r, hr, heq⟩ := intermediate_value_Ioo hab.le hcont h1
    exact ⟨r, hr, ha.trans hr.1, heq⟩
  · obtain ⟨r, hr, heq⟩ := intermediate_value_Ioo' hab.le hcont h2
    exact ⟨r, hr, ha.trans hr.1, heq⟩
/-- Selection rule of `solveDepthCubic` when two distinct positive roots $h_1 < h_2$ exist: returns
$h_1$ if $|h_1 - h_{\mathrm{ref}}| < |h_2 - h_{\mathrm{ref}}|$, and $h_2$ otherwise. -/
theorem solveDepthCubic_of_two_isPositiveDepthRoot {C g Z P E h₁ h₂ : ℝ} (hg : 0 < g)
    (hlt : h₁ < h₂) (hr₁ : IsPositiveDepthRoot C g Z P E h₁)
    (hr₂ : IsPositiveDepthRoot C g Z P E h₂) (hRef : ℝ) :
    solveDepthCubic C g Z P E hRef = if |h₁ - hRef| < |h₂ - hRef| then h₁ else h₂ := by
  have hnu : ¬ ∃! h, IsPositiveDepthRoot C g Z P E h :=
    fun ⟨_, _, hu⟩ ↦ hlt.ne ((hu h₁ hr₁).trans (hu h₂ hr₂).symm)
  have h2 := existsUnique_pair_of_not_existsUnique hg ⟨h₁, hr₁⟩ hnu
  have hp : h2.choose = (h₁, h₂) := (h2.choose_spec.2 (h₁, h₂) ⟨hlt, hr₁, hr₂⟩).symm
  classical rw [solveDepthCubic]; simp only [hnu, h2, ↓reduceDIte, hp]

/-! ### 4. Well-Balanced PCCU Numerical Flux and Local Wave Speeds -/
/-- Well-balanced path-conservative central-upwind (WB PCCU) numerical flux. -/
noncomputable def wbPccuFlux {n : ℕ} (sPlus sMinus : ℝ)
    (Hminus Hplus WminusHat WplusHat : Fin n → ℝ) (i : Fin n) : ℝ :=
  (sPlus * Hminus i - sMinus * Hplus i) / (sPlus - sMinus) +
    sPlus * sMinus / (sPlus - sMinus) * (WplusHat i - WminusHat i)
theorem wbPccuFlux_def {n : ℕ} (sPlus sMinus : ℝ)
    (Hminus Hplus WminusHat WplusHat : Fin n → ℝ) (i : Fin n) :
    wbPccuFlux sPlus sMinus Hminus Hplus WminusHat WplusHat i =
      (sPlus * Hminus i - sMinus * Hplus i) / (sPlus - sMinus) +
        sPlus * sMinus / (sPlus - sMinus) * (WplusHat i - WminusHat i) := by rfl
@[simp, grind =] theorem wbPccuFlux_apply {n : ℕ} (sPlus sMinus : ℝ)
    (Hminus Hplus WminusHat WplusHat : Fin n → ℝ) (i : Fin n) :
    wbPccuFlux sPlus sMinus Hminus Hplus WminusHat WplusHat i =
      (sPlus * Hminus i - sMinus * Hplus i) / (sPlus - sMinus) +
        sPlus * sMinus / (sPlus - sMinus) * (WplusHat i - WminusHat i) := by rfl
/-- Exact identity equating `wbPccuFlux` with `NumericalAnalysis.FiniteVolume.hllStarFlux`. -/
theorem wbPccuFlux_eq_hllStarFlux {n : ℕ} (sPlus sMinus : ℝ)
    (Hminus Hplus WminusHat WplusHat : Fin n → ℝ) :
    wbPccuFlux sPlus sMinus Hminus Hplus WminusHat WplusHat =
      hllStarFlux sMinus sPlus WminusHat WplusHat Hminus Hplus := by
  ext i; rw [wbPccuFlux_def, hllStarFlux_def]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv]; ring
/-- Steady-state consistency of `wbPccuFlux` when $s^+ - s^- \ne 0$. -/
theorem wbPccuFlux_eq_of_steady {n : ℕ} {sPlus sMinus : ℝ} (hs : sPlus - sMinus ≠ 0)
    {Hminus Hplus WminusHat WplusHat H₀ : Fin n → ℝ}
    (hHm : Hminus = H₀) (hHp : Hplus = H₀) (hW : WminusHat = WplusHat) :
    wbPccuFlux sPlus sMinus Hminus Hplus WminusHat WplusHat = H₀ := by
  rw [wbPccuFlux_eq_hllStarFlux, hHm, hHp, hW]
  exact hllStarFlux_self (fun h ↦ hs (sub_eq_zero.mpr h.symm)) WplusHat H₀
/-- Right-going local magnetogravity propagation speed $s^+$. -/
noncomputable def localSpeedPlus (g hMinus vMinus bMinus hPlus vPlus bPlus : ℝ) : ℝ :=
  max (max (vMinus + Real.sqrt (bMinus ^ 2 + g * hMinus))
    (vPlus + Real.sqrt (bPlus ^ 2 + g * hPlus))) 0
/-- Left-going local magnetogravity propagation speed $s^-$. -/
noncomputable def localSpeedMinus (g hMinus vMinus bMinus hPlus vPlus bPlus : ℝ) : ℝ :=
  min (min (vMinus - Real.sqrt (bMinus ^ 2 + g * hMinus))
    (vPlus - Real.sqrt (bPlus ^ 2 + g * hPlus))) 0
theorem localSpeedPlus_def (g hMinus vMinus bMinus hPlus vPlus bPlus : ℝ) :
    localSpeedPlus g hMinus vMinus bMinus hPlus vPlus bPlus =
      max (max (vMinus + Real.sqrt (bMinus ^ 2 + g * hMinus))
        (vPlus + Real.sqrt (bPlus ^ 2 + g * hPlus))) 0 := by rfl
theorem localSpeedMinus_def (g hMinus vMinus bMinus hPlus vPlus bPlus : ℝ) :
    localSpeedMinus g hMinus vMinus bMinus hPlus vPlus bPlus =
      min (min (vMinus - Real.sqrt (bMinus ^ 2 + g * hMinus))
        (vPlus - Real.sqrt (bPlus ^ 2 + g * hPlus))) 0 := by rfl
/-- Nonnegativity of `localSpeedPlus` and nonpositivity of `localSpeedMinus`. -/
theorem localSpeed_signs (g hMinus vMinus bMinus hPlus vPlus bPlus : ℝ) :
    0 ≤ localSpeedPlus g hMinus vMinus bMinus hPlus vPlus bPlus ∧
      localSpeedMinus g hMinus vMinus bMinus hPlus vPlus bPlus ≤ 0 :=
  ⟨le_max_right _ 0, min_le_right _ 0⟩
/-- Strict positivity of `localSpeedPlus` when either side has $v + \sqrt{b^2 + g h} > 0$. -/
theorem localSpeedPlus_pos {g hMinus vMinus bMinus hPlus vPlus bPlus : ℝ}
    (hv : -Real.sqrt (bMinus ^ 2 + g * hMinus) < vMinus ∨
      -Real.sqrt (bPlus ^ 2 + g * hPlus) < vPlus) :
    0 < localSpeedPlus g hMinus vMinus bMinus hPlus vPlus bPlus := by
  rw [localSpeedPlus_def]; rcases hv with h | h
  · exact (by linarith : 0 < vMinus + Real.sqrt (bMinus ^ 2 + g * hMinus)).trans_le
      ((le_max_left _ _).trans (le_max_left _ 0))
  · exact (by linarith : 0 < vPlus + Real.sqrt (bPlus ^ 2 + g * hPlus)).trans_le
      ((le_max_right _ _).trans (le_max_left _ 0))
/-- Strict negativity of `localSpeedMinus` when either side has $v - \sqrt{b^2 + g h} < 0$. -/
theorem localSpeedMinus_neg {g hMinus vMinus bMinus hPlus vPlus bPlus : ℝ}
    (hv : vMinus < Real.sqrt (bMinus ^ 2 + g * hMinus) ∨
      vPlus < Real.sqrt (bPlus ^ 2 + g * hPlus)) :
    localSpeedMinus g hMinus vMinus bMinus hPlus vPlus bPlus < 0 := by
  rw [localSpeedMinus_def]; rcases hv with h | h
  · exact ((min_le_left _ 0).trans (min_le_left _ _)).trans_lt (by linarith)
  · exact ((min_le_left _ 0).trans (min_le_right _ _)).trans_lt (by linarith)
/-- Unconditional strict positivity $s^+ - s^- > 0$ when $g > 0$ and $h^- > 0$ or $h^+ > 0$. -/
theorem localSpeedPlus_sub_localSpeedMinus_pos {g hMinus hPlus : ℝ} (hg : 0 < g)
    (hh : 0 < hMinus ∨ 0 < hPlus) (vMinus bMinus vPlus bPlus : ℝ) :
    0 < localSpeedPlus g hMinus vMinus bMinus hPlus vPlus bPlus -
      localSpeedMinus g hMinus vMinus bMinus hPlus vPlus bPlus := by
  rw [localSpeedPlus_def, localSpeedMinus_def]
  set cM := Real.sqrt (bMinus ^ 2 + g * hMinus); set cP := Real.sqrt (bPlus ^ 2 + g * hPlus)
  rcases hh with hm | hp
  · have hc : 0 < cM := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hg hm))
    linarith [(le_max_left (vMinus + cM) (vPlus + cP)).trans (le_max_left _ 0),
      (min_le_left _ 0).trans (min_le_left (vMinus - cM) (vPlus - cP))]
  · have hc : 0 < cP := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hg hp))
    linarith [(le_max_right (vMinus + cM) (vPlus + cP)).trans (le_max_left _ 0),
      (min_le_left _ 0).trans (min_le_right (vMinus - cM) (vPlus - cP))]

end Papers.arxiv_2312_02881
