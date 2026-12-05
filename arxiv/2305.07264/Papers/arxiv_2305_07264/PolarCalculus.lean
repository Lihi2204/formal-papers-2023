module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Wu, "Simple blow-up solutions of
   singular Liouville equations", arXiv:2305.07264v1, https://arxiv.org/abs/2305.07264v1, DOI:
   https://doi.org/10.1090/proc/16639. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Planar Polar Calculus, Green's Identity, and Distributional Singularity Removal

Polar-coordinate differential calculus, logarithmic gradient and Laplacian identities, Green's
second identity against test functions, and a continuous removable-singularity theorem for the
distributional Laplacian on open subsets of $\mathbb{C}$. All results are proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.07264».cosMode`, `Papers.«arxiv-2305.07264».sinMode`: planar angular
  Fourier modes $\cos(l\theta)$ and $\sin(l\theta)$ via $\mathrm{Re}((z/|z|)^l)$ and
  $\mathrm{Im}((z/|z|)^l)$, with evaluation on `circleMap`, unit bounds, low-mode formulas, and
  $C^\infty$ regularity away from $0$.
* `Papers.«arxiv-2305.07264».laplacian_radial_of_contDiffAt`,
  `Papers.«arxiv-2305.07264».laplacian_radial_cosMode`,
  `Papers.«arxiv-2305.07264».laplacian_radial_sinMode`: polar Laplacian formulas for radial
  functions $\varphi(|z|)$ and mode-$l$ products $\varphi(|z|)\cos(l\theta)$ and
  $\varphi(|z|)\sin(l\theta)$ on $\mathbb{C}\setminus\{0\}$.
* `Papers.«arxiv-2305.07264».contDiffOn_radial_ball_of_derivWithin_zero`,
  `Papers.«arxiv-2305.07264».contDiffOn_radial_ball_of_deriv_zero`: $C^2$ regularity at the
  origin for radial functions $\varphi(|w|)$ with vanishing radial derivative at $0$ and the
  formula $\Delta(\varphi(|\cdot|))(0) = 2\varphi''(0)$.
* `Papers.«arxiv-2305.07264».gradient_log_comp_at`,
  `Papers.«arxiv-2305.07264».laplacian_log_comp_at`: gradient and Laplacian of $\log h$.
* `Papers.«arxiv-2305.07264».integral_laplacian_mul_eq_integral_mul_laplacian`,
  `Papers.«arxiv-2305.07264».distributional_laplacian_punctured_to_full`: Green's second identity
  on open subsets of $\mathbb{C}$ and removable-point extension of a distributional Laplacian
  equation across $\{0\}$ for continuous functions.

## Source correspondence

Supports the polar-coordinate ODE reductions, harmonic-mode computations, and $C^2$ /
distributional PDE verifications in `main.tex` (`arXiv:2305.07264`),
§§1–3.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_07264

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Distributions Gradient RealInnerProductSpace

/-! ### Angular Fourier Modes on `ℂ` -/

/-- Angular cosine mode `cos (l * θ)` on `ℂ`, defined by `((z / (‖z‖ : ℂ)) ^ l).re`. -/
def cosMode (l : ℕ) (z : ℂ) : ℝ := ((z / (‖z‖ : ℂ)) ^ l).re

/-- Angular sine mode `sin (l * θ)` on `ℂ`, defined by `((z / (‖z‖ : ℂ)) ^ l).im`. -/
def sinMode (l : ℕ) (z : ℂ) : ℝ := ((z / (‖z‖ : ℂ)) ^ l).im

private lemma circleMap_div_norm {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    circleMap 0 r θ / (‖circleMap 0 r θ‖ : ℂ) = Complex.exp (θ * Complex.I) := by
  have hnorm : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
  rw [hnorm, circleMap_zero, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]

/-- Evaluation of `cosMode l` on a circle `circleMap 0 r θ` of radius `0 < r`. -/
theorem cosMode_circleMap (l : ℕ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    cosMode l (circleMap 0 r θ) = Real.cos (l * θ) := by
  rw [cosMode, circleMap_div_norm hr θ, ← Complex.exp_nat_mul, ← mul_assoc,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Evaluation of `sinMode l` on a circle `circleMap 0 r θ` of radius `0 < r`. -/
theorem sinMode_circleMap (l : ℕ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    sinMode l (circleMap 0 r θ) = Real.sin (l * θ) := by
  rw [sinMode, circleMap_div_norm hr θ, ← Complex.exp_nat_mul, ← mul_assoc,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]

private lemma norm_div_norm_pow_le_one (l : ℕ) (z : ℂ) : ‖(z / (‖z‖ : ℂ)) ^ l‖ ≤ 1 := by
  by_cases hz : z = 0
  · subst hz; rcases eq_or_ne l 0 with rfl | hl <;> simp [zero_pow, *]
  · have hn : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
    rw [norm_pow, hn, one_pow]

/-- Uniform bound `|cosMode l z| ≤ 1` for all `l : ℕ` and `z : ℂ`. -/
theorem abs_cosMode_le_one (l : ℕ) (z : ℂ) : |cosMode l z| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_div_norm_pow_le_one l z)

/-- Uniform bound `|sinMode l z| ≤ 1` for all `l : ℕ` and `z : ℂ`. -/
theorem abs_sinMode_le_one (l : ℕ) (z : ℂ) : |sinMode l z| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans (norm_div_norm_pow_le_one l z)

/-- At mode `l = 0`, `cosMode 0 z = 1`. -/
@[simp]
theorem cosMode_zero (z : ℂ) : cosMode 0 z = 1 := by simp [cosMode]

/-- At mode `l = 0`, `sinMode 0 z = 0`. -/
@[simp]
theorem sinMode_zero (z : ℂ) : sinMode 0 z = 0 := by simp [sinMode]

/-- At mode `l = 1`, `cosMode 1 z = z.re / ‖z‖`. -/
theorem cosMode_one (z : ℂ) : cosMode 1 z = z.re / ‖z‖ := by
  simp [cosMode, Complex.div_ofReal_re]

/-- At mode `l = 1`, `sinMode 1 z = z.im / ‖z‖`. -/
theorem sinMode_one (z : ℂ) : sinMode 1 z = z.im / ‖z‖ := by
  simp [sinMode, Complex.div_ofReal_im]

private lemma contDiffAt_unitComplex {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ⊤ (fun w : ℂ ↦ w / (‖w‖ : ℂ)) z := by
  have heq : (fun w : ℂ ↦ w / (‖w‖ : ℂ)) = fun w : ℂ ↦ ‖w‖⁻¹ • w := by
    funext w; rw [div_eq_inv_mul, ← Complex.ofReal_inv, Complex.real_smul]
  rw [heq]
  exact ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id

/-- Smoothness of `cosMode l` on the punctured plane `{0}ᶜ`. -/
theorem contDiffOn_cosMode (l : ℕ) : ContDiffOn ℝ ⊤ (cosMode l) {0}ᶜ := fun z hz ↦
  (Complex.reCLM.contDiff.contDiffAt.comp z ((contDiffAt_unitComplex hz).pow l)).contDiffWithinAt

/-- Smoothness of `sinMode l` on the punctured plane `{0}ᶜ`. -/
theorem contDiffOn_sinMode (l : ℕ) : ContDiffOn ℝ ⊤ (sinMode l) {0}ᶜ := fun z hz ↦
  (Complex.imCLM.contDiff.contDiffAt.comp z ((contDiffAt_unitComplex hz).pow l)).contDiffWithinAt

/-! ### Radial and Radial-Angular Laplacian Formulas on `ℂ \ {0}` -/

/-- Away from `0`, the planar Laplacian of a radial `C²` function `w ↦ φ ‖w‖` is
`φ'' ‖z‖ + ‖z‖⁻¹ * φ' ‖z‖`. -/
theorem laplacian_radial_of_contDiffAt {φ : ℝ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ ‖z‖)
    (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ φ ‖w‖) z ∧
      Laplacian.laplacian (fun w : ℂ ↦ φ ‖w‖) z = deriv (deriv φ) ‖z‖ + ‖z‖⁻¹ * deriv φ ‖z‖ := by
  refine ⟨hφ.comp z (contDiffAt_norm ℝ hz), ?_⟩
  rw [hφ.laplacian_comp_norm hz, Complex.finrank_real_complex]
  ring

private lemma fderiv_clm_pow_apply_self (L : ℂ →L[ℝ] ℝ) (l : ℕ) (w : ℂ) :
    fderiv ℝ (fun u : ℂ ↦ L (u ^ l)) w w = (l : ℝ) * L (w ^ l) := by
  have hd : HasFDerivAt (fun u : ℂ ↦ u ^ l)
      (((l : ℂ) * w ^ (l - 1)) • ContinuousLinearMap.id ℂ ℂ) w := by
    simpa [nsmul_eq_mul] using hasFDerivAt_pow (𝕜 := ℂ) l (x := w)
  have hdL : HasFDerivAt (fun u : ℂ ↦ L (u ^ l))
      (L.comp ((((l : ℂ) * w ^ (l - 1)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) w :=
    L.hasFDerivAt.comp w (hd.restrictScalars ℝ)
  rw [hdL.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  rcases eq_or_ne l 0 with rfl | hl
  · simp
  · have hpow : w ^ (l - 1) * w = w ^ l := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hl)]
    rw [mul_assoc, hpow, ← Complex.ofReal_natCast, ← Complex.real_smul, L.map_smul, smul_eq_mul]

private lemma radial_harmonic_mul_laplacian {φ : ℝ → ℝ} (l : ℕ) {g : ℂ → ℝ} {z : ℂ}
    (hφ : ContDiffAt ℝ 2 φ ‖z‖) (hz : z ≠ 0) (hg : HarmonicAt g z)
    (hg_hom : fderiv ℝ g z z = (l : ℝ) * g z) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ (φ ‖w‖ * ‖w‖ ^ (-(l : ℝ))) * g w) z ∧
      Laplacian.laplacian (fun w : ℂ ↦ (φ ‖w‖ * ‖w‖ ^ (-(l : ℝ))) * g w) z =
        (deriv (deriv φ) ‖z‖ + ‖z‖⁻¹ * deriv φ ‖z‖ -
          (l : ℝ) ^ 2 * ‖z‖⁻¹ ^ 2 * φ ‖z‖) * (‖z‖ ^ (-(l : ℝ)) * g z) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let ψ : ℝ → ℝ := fun r ↦ φ r * r ^ (-(l : ℝ))
  have hψ : ContDiffAt ℝ 2 ψ ‖z‖ := hφ.mul (Real.contDiffAt_rpow_const_of_ne hz_pos.ne')
  have hrad_cd : ContDiffAt ℝ 2 (fun w : ℂ ↦ ψ ‖w‖) z := hψ.comp z (contDiffAt_norm ℝ hz)
  refine ⟨hrad_cd.mul hg.1, ?_⟩
  have hΔg : Laplacian.laplacian g z = 0 := hg.2.eq_of_nhds
  have hgrad_ψ : ∇ (fun w : ℂ ↦ ψ ‖w‖) z = (deriv ψ ‖z‖ * ‖z‖⁻¹) • z := by
    have h1 : HasDerivAt ψ (deriv ψ ‖z‖) ‖z‖ := (hψ.differentiableAt two_ne_zero).hasDerivAt
    have h2 : HasGradientAt (fun w : ℂ ↦ ‖w‖) (‖z‖⁻¹ • z) z :=
      hasGradientAt_iff_hasFDerivAt.mpr
        ((TauCeti.hasFDerivAt_norm_of_ne hz).congr_fderiv (by
          ext v; simp [innerSL_apply_apply, Complex.inner]; ring))
    have hcomp := h1.comp_hasGradientAt h2
    rw [show (fun w : ℂ ↦ ψ ‖w‖) = ψ ∘ norm from rfl, hcomp.gradient, smul_smul]
  have hinner : ⟪∇ (fun w : ℂ ↦ ψ ‖w‖) z, ∇ g z⟫_ℝ =
      deriv ψ ‖z‖ * ‖z‖⁻¹ * ((l : ℝ) * g z) := by
    rw [hgrad_ψ, real_inner_smul_left, inner_gradient_right, conj_trivial, hg_hom]
  have hmul := hrad_cd.laplacian_fun_mul hg.1
  rw [hΔg, mul_zero, zero_add, hinner, hψ.laplacian_comp_norm hz, Complex.finrank_real_complex]
    at hmul
  have hd_rpow : ∀ᶠ r in 𝓝 ‖z‖,
      HasDerivAt (fun t : ℝ ↦ t ^ (-(l : ℝ))) ((-(l : ℝ)) * r ^ (-(l : ℝ) - 1)) r := by
    filter_upwards [Ioi_mem_nhds hz_pos] with r hr
    exact Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hφ_ev : ∀ᶠ r in 𝓝 ‖z‖, DifferentiableAt ℝ φ r :=
    (hφ.eventually (by simp)).mono fun r hr ↦ hr.differentiableAt (by simp)
  have hψ_deriv_ev : deriv ψ =ᶠ[𝓝 ‖z‖]
      fun r : ℝ ↦ deriv φ r * r ^ (-(l : ℝ)) + φ r * (-(l : ℝ) * r ^ (-(l : ℝ) - 1)) := by
    filter_upwards [hφ_ev, hd_rpow] with r hφr hrpow
    exact (hφr.hasDerivAt.mul hrpow).deriv
  have hd_pow2 : HasDerivAt (fun r : ℝ ↦ r ^ (-(l : ℝ) - 1))
      ((-(l : ℝ) - 1) * ‖z‖ ^ (-(l : ℝ) - 1 - 1)) ‖z‖ :=
    Real.hasDerivAt_rpow_const (Or.inl hz_pos.ne')
  have hd_rpow0 : HasDerivAt (fun r : ℝ ↦ r ^ (-(l : ℝ)))
      ((-(l : ℝ)) * ‖z‖ ^ (-(l : ℝ) - 1)) ‖z‖ :=
    Real.hasDerivAt_rpow_const (Or.inl hz_pos.ne')
  have hφ'd : HasDerivAt (deriv φ) (deriv (deriv φ) ‖z‖) ‖z‖ :=
    ((hφ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hφd : HasDerivAt φ (deriv φ ‖z‖) ‖z‖ := (hφ.differentiableAt two_ne_zero).hasDerivAt
  have hψ'_deriv : HasDerivAt (fun r : ℝ ↦
        deriv φ r * r ^ (-(l : ℝ)) + φ r * (-(l : ℝ) * r ^ (-(l : ℝ) - 1))) _ ‖z‖ :=
    (hφ'd.mul hd_rpow0).add (hφd.mul (hd_pow2.const_mul _))
  have hψ1 : deriv ψ ‖z‖ =
      deriv φ ‖z‖ * ‖z‖ ^ (-(l : ℝ)) + φ ‖z‖ * (-(l : ℝ) * ‖z‖ ^ (-(l : ℝ) - 1)) :=
    hψ_deriv_ev.self_of_nhds
  have hψ2 : deriv (deriv ψ) ‖z‖ =
      deriv (deriv φ) ‖z‖ * ‖z‖ ^ (-(l : ℝ)) +
        deriv φ ‖z‖ * (-(l : ℝ) * ‖z‖ ^ (-(l : ℝ) - 1)) +
      (deriv φ ‖z‖ * (-(l : ℝ) * ‖z‖ ^ (-(l : ℝ) - 1)) +
        φ ‖z‖ * (-(l : ℝ) * ((-(l : ℝ) - 1) * ‖z‖ ^ (-(l : ℝ) - 1 - 1)))) := by
    rw [hψ_deriv_ev.deriv_eq, hψ'_deriv.deriv]
  have hp1 : ‖z‖ ^ (-(l : ℝ) - 1) = ‖z‖ ^ (-(l : ℝ)) * ‖z‖⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hz_pos, Real.rpow_neg_one]
  have hp2 : ‖z‖ ^ (-(l : ℝ) - 1 - 1) = ‖z‖ ^ (-(l : ℝ)) * ‖z‖⁻¹ ^ 2 := by
    rw [show -(l : ℝ) - 1 - 1 = -(l : ℝ) + ((-2 : ℤ) : ℝ) by ring, Real.rpow_add hz_pos,
      Real.rpow_intCast, zpow_neg, zpow_two, inv_pow, ← sq]
  change Laplacian.laplacian (fun w : ℂ ↦ ψ ‖w‖ * g w) z = _ at hmul
  rw [hmul, hψ1, hψ2, hp1, hp2]
  change _ = (deriv (deriv φ) ‖z‖ + ‖z‖⁻¹ * deriv φ ‖z‖ -
    (l : ℝ) ^ 2 * ‖z‖⁻¹ ^ 2 * φ ‖z‖) * (‖z‖ ^ (-(l : ℝ)) * g z)
  ring

private lemma radial_mode_eq_nhds {φ : ℝ → ℝ} (L : ℂ →L[ℝ] ℝ) (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (fun w : ℂ ↦ φ ‖w‖ * L ((w / (‖w‖ : ℂ)) ^ l)) =ᶠ[𝓝 z]
      (fun w : ℂ ↦ (φ ‖w‖ * ‖w‖ ^ (-(l : ℝ))) * L (w ^ l)) := by
  filter_upwards [eventually_ne_nhds hz] with w hw
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hpow : L ((w / (‖w‖ : ℂ)) ^ l) = ‖w‖ ^ (-(l : ℝ)) * L (w ^ l) := by
    rw [div_pow, ← Complex.ofReal_pow, div_eq_inv_mul, ← Complex.ofReal_inv,
      ← Complex.real_smul, L.map_smul, smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_neg hw_pos.le]
  rw [hpow]; ring

/-- Away from `0`, `w ↦ φ ‖w‖ * cosMode l w` is `C²` at `z` and its Laplacian equals
`(φ'' ‖z‖ + ‖z‖⁻¹ * φ' ‖z‖ - l^2 * ‖z‖⁻¹^2 * φ ‖z‖) * cosMode l z`. -/
theorem laplacian_radial_cosMode (l : ℕ) {φ : ℝ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ ‖z‖)
    (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ φ ‖w‖ * cosMode l w) z ∧
      Laplacian.laplacian (fun w : ℂ ↦ φ ‖w‖ * cosMode l w) z =
        (deriv (deriv φ) ‖z‖ + ‖z‖⁻¹ * deriv φ ‖z‖ - (l : ℝ) ^ 2 * ‖z‖⁻¹ ^ 2 * φ ‖z‖) *
          cosMode l z := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have haux := radial_harmonic_mul_laplacian l hφ hz (analyticAt_id.pow l).harmonicAt_re
    (fderiv_clm_pow_apply_self Complex.reCLM l z)
  have hev : (fun w : ℂ ↦ φ ‖w‖ * cosMode l w) =ᶠ[𝓝 z]
      (fun w : ℂ ↦ (φ ‖w‖ * ‖w‖ ^ (-(l : ℝ))) * ((id ^ l : ℂ → ℂ) w).re) :=
    radial_mode_eq_nhds (φ := φ) Complex.reCLM l hz
  refine ⟨haux.1.congr_of_eventuallyEq hev, ?_⟩
  have hcos : cosMode l z = ‖z‖ ^ (-(l : ℝ)) * (z ^ l).re := by
    rw [cosMode, div_pow, ← Complex.ofReal_pow, div_eq_inv_mul, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, ← Real.rpow_natCast, ← Real.rpow_neg hz_pos.le]
  rw [(laplacian_congr_nhds hev).eq_of_nhds, haux.2, hcos]; rfl

/-- Away from `0`, `w ↦ φ ‖w‖ * sinMode l w` is `C²` at `z` and its Laplacian equals
`(φ'' ‖z‖ + ‖z‖⁻¹ * φ' ‖z‖ - l^2 * ‖z‖⁻¹^2 * φ ‖z‖) * sinMode l z`. -/
theorem laplacian_radial_sinMode (l : ℕ) {φ : ℝ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ ‖z‖)
    (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ φ ‖w‖ * sinMode l w) z ∧
      Laplacian.laplacian (fun w : ℂ ↦ φ ‖w‖ * sinMode l w) z =
        (deriv (deriv φ) ‖z‖ + ‖z‖⁻¹ * deriv φ ‖z‖ - (l : ℝ) ^ 2 * ‖z‖⁻¹ ^ 2 * φ ‖z‖) *
          sinMode l z := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have haux := radial_harmonic_mul_laplacian l hφ hz (analyticAt_id.pow l).harmonicAt_im
    (fderiv_clm_pow_apply_self Complex.imCLM l z)
  have hev : (fun w : ℂ ↦ φ ‖w‖ * sinMode l w) =ᶠ[𝓝 z]
      (fun w : ℂ ↦ (φ ‖w‖ * ‖w‖ ^ (-(l : ℝ))) * ((id ^ l : ℂ → ℂ) w).im) :=
    radial_mode_eq_nhds (φ := φ) Complex.imCLM l hz
  refine ⟨haux.1.congr_of_eventuallyEq hev, ?_⟩
  have hsin : sinMode l z = ‖z‖ ^ (-(l : ℝ)) * (z ^ l).im := by
    rw [sinMode, div_pow, ← Complex.ofReal_pow, div_eq_inv_mul, ← Complex.ofReal_inv,
      Complex.im_ofReal_mul, ← Real.rpow_natCast, ← Real.rpow_neg hz_pos.le]
  rw [(laplacian_congr_nhds hev).eq_of_nhds, haux.2, hsin]; rfl

/-! ### Regularity at the Origin for Radial Functions -/

private lemma derivWithin_Ico_eq_deriv {R r : ℝ} (hr0 : 0 < r) (hrR : r < R) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ico 0 R)) :
    deriv f r = derivWithin f (Set.Ico 0 R) r := by
  rw [← derivWithin_of_isOpen isOpen_Ioo ⟨hr0, hrR⟩]
  exact ((hf r ⟨hr0.le, hrR⟩).hasDerivWithinAt.mono Ioo_subset_Ico_self).derivWithin
    (isOpen_Ioo.uniqueDiffOn r ⟨hr0, hrR⟩) |>.symm ▸ rfl

private lemma tendsto_norm_nhdsNE_nhdsGT :
    Tendsto (fun w : ℂ ↦ ‖w‖) (𝓝[≠] (0 : ℂ)) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [norm_zero] using
        ((continuous_norm (E := ℂ)).continuousAt (x := (0 : ℂ))).tendsto.mono_left
          (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := {(0 : ℂ)}ᶜ)),
      eventually_nhdsWithin_of_forall fun _ hw ↦ norm_pos_iff.mpr hw⟩

private lemma radial_fderiv_tendsto_zero {R : ℝ} {φ : ℝ → ℝ} (hR : 0 < R)
    (hφ : ContDiffOn ℝ 2 φ (Set.Ico 0 R)) (hφ'0 : derivWithin φ (Set.Ico 0 R) 0 = 0) :
    let dφ : ℝ → ℝ := derivWithin φ (Set.Ico 0 R)
    let c₂ : ℝ := iteratedDerivWithin 2 φ (Set.Ico 0 R) 0
    let g : ℂ → (ℂ →L[ℝ] ℝ) := fun w ↦ if w = 0 then 0 else (dφ ‖w‖ / ‖w‖) • innerSL ℝ w
    HasFDerivAt g (c₂ • innerSL ℝ) 0 ∧
      Tendsto (fderiv ℝ g) (𝓝[≠] 0) (𝓝 (c₂ • innerSL ℝ)) := by
  intro dφ c₂ g
  have hs_u : UniqueDiffOn ℝ (Set.Ico 0 R) := uniqueDiffOn_Ico 0 R
  have hdφ_c1 : ContDiffOn ℝ 1 dφ (Set.Ico 0 R) := hφ.derivWithin hs_u (by norm_num)
  have hdφ_diff : DifferentiableWithinAt ℝ dφ (Set.Ico 0 R) 0 :=
    (hdφ_c1.differentiableOn one_ne_zero) 0 (left_mem_Ico.mpr hR)
  have hc₂_eq : derivWithin dφ (Set.Ico 0 R) 0 = c₂ := by
    rw [show c₂ = iteratedDerivWithin (1 + 1) φ (Set.Ico 0 R) 0 from rfl,
      iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Ico 0 R] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hR]; exact nhdsWithin_mono 0 Ioo_subset_Ico_self
  have hdφ_tend : Tendsto (fun t : ℝ ↦ dφ t / t) (𝓝[>] 0) (𝓝 c₂) := by
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hdφ_diff.hasDerivWithinAt
    rw [show Set.Ico 0 R \ {0} = Set.Ioo 0 R by ext t; simp [lt_iff_le_and_ne, ne_comm],
      nhdsWithin_Ioo_eq_nhdsGT hR] at hslope
    refine (hc₂_eq ▸ hslope).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _ht
    rw [slope_def_field, sub_zero]; change (dφ t - dφ 0) / t = dφ t / t; simp [dφ, hφ'0]
  have hdφ'_tend : Tendsto (derivWithin dφ (Set.Ico 0 R)) (𝓝[>] 0) (𝓝 c₂) := by
    rw [← hc₂_eq]
    exact ((hdφ_c1.continuousOn_derivWithin hs_u le_rfl) 0 (left_mem_Ico.mpr hR)).tendsto.mono_left
      hle_nhds
  have hlim1 : Tendsto (fun w : ℂ ↦ |dφ ‖w‖ / ‖w‖ - c₂|) (𝓝[≠] 0) (𝓝 (0 : ℝ)) := by
    simpa [sub_self, abs_zero] using ((hdφ_tend.comp tendsto_norm_nhdsNE_nhdsGT).sub_const c₂).abs
  have hlim2 : Tendsto (fun w : ℂ ↦ |derivWithin dφ (Set.Ico 0 R) ‖w‖ - c₂|)
      (𝓝[≠] 0) (𝓝 (0 : ℝ)) := by
    simpa [sub_self, abs_zero] using ((hdφ'_tend.comp tendsto_norm_nhdsNE_nhdsGT).sub_const c₂).abs
  refine ⟨?_, ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    have hmem : {w : ℂ | |dφ ‖w‖ / ‖w‖ - c₂| < ε} ∈ 𝓝[≠] (0 : ℂ) :=
      hlim1.eventually (gt_mem_nhds hε)
    filter_upwards [eventually_nhdsWithin_iff.mp hmem] with w hw
    by_cases hw0 : w = 0
    · subst hw0; simp [g]
    · have hdiff : g w - g 0 - (c₂ • innerSL ℝ) w = (dφ ‖w‖ / ‖w‖ - c₂) • innerSL ℝ w := by
        simp [g, hw0, sub_smul]
      rw [zero_add, hdiff, norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
      exact mul_le_mul_of_nonneg_right (hw hw0).le (norm_nonneg w)
  · rw [Metric.tendsto_nhds]; intro ε hε
    have hmem1 : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), 0 < ‖w‖ ∧ ‖w‖ < min R 1 := by
      filter_upwards [eventually_nhdsWithin_of_forall (s := {(0 : ℂ)}ᶜ) fun _ hw ↦
        norm_pos_iff.mpr hw, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ)
        (lt_min hR zero_lt_one))] with w hw0 hwB
      exact ⟨hw0, by simpa [Metric.mem_ball] using hwB⟩
    filter_upwards [hmem1, hlim1.eventually (gt_mem_nhds (div_pos hε (by norm_num : (0 : ℝ) < 3))),
      hlim2.eventually (gt_mem_nhds (div_pos hε (by norm_num : (0 : ℝ) < 3)))] with w hw h1 h2
    have hwR : ‖w‖ < R := hw.2.trans_le (min_le_left R 1)
    have hw1 : ‖w‖ < 1 := hw.2.trans_le (min_le_right R 1)
    have hw0 : w ≠ 0 := norm_pos_iff.mp hw.1
    have hIoo : Set.Ioo 0 R ∈ 𝓝 ‖w‖ := isOpen_Ioo.mem_nhds ⟨hw.1, hwR⟩
    have hdφ_w : DifferentiableAt ℝ dφ ‖w‖ :=
      ((hdφ_c1.mono Ioo_subset_Ico_self).differentiableOn one_ne_zero).differentiableAt hIoo
    have hdφ_eq := derivWithin_Ico_eq_deriv hw.1 hwR (hdφ_c1.differentiableOn one_ne_zero)
    have hrad_fderiv : HasFDerivAt (fun u : ℂ ↦ dφ ‖u‖ / ‖u‖)
        ((derivWithin dφ (Set.Ico 0 R) ‖w‖ * ‖w‖⁻¹ - dφ ‖w‖ * (‖w‖ ^ 2)⁻¹) •
          (‖w‖⁻¹ • innerSL ℝ w)) w := by
      have hnum : HasFDerivAt (fun u : ℂ ↦ dφ ‖u‖)
          (derivWithin dφ (Set.Ico 0 R) ‖w‖ • (‖w‖⁻¹ • innerSL ℝ w)) w := by
        rw [← hdφ_eq]
        exact hdφ_w.hasDerivAt.comp_hasFDerivAt w (TauCeti.hasFDerivAt_norm_of_ne hw0)
      have hinv : HasFDerivAt (fun u : ℂ ↦ ‖u‖⁻¹) (-(‖w‖ ^ 2)⁻¹ • (‖w‖⁻¹ • innerSL ℝ w)) w :=
        (hasDerivAt_inv hw.1.ne').comp_hasFDerivAt w (TauCeti.hasFDerivAt_norm_of_ne hw0)
      have hmul : HasFDerivAt (fun u : ℂ ↦ dφ ‖u‖ * ‖u‖⁻¹)
          (dφ ‖w‖ • (-(‖w‖ ^ 2)⁻¹ • (‖w‖⁻¹ • innerSL ℝ w)) +
            ‖w‖⁻¹ • (derivWithin dφ (Set.Ico 0 R) ‖w‖ • (‖w‖⁻¹ • innerSL ℝ w))) w :=
        hnum.mul hinv
      simp_rw [div_eq_mul_inv]
      refine hmul.congr_fderiv ?_
      ext v; simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]; ring
    have hg_eq : g =ᶠ[𝓝 w] fun u : ℂ ↦ (dφ ‖u‖ / ‖u‖) • innerSL ℝ u := by
      filter_upwards [eventually_ne_nhds hw0] with u hu; simp [g, hu]
    let inR : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) := innerSL ℝ
    have hin_eq (u v : ℂ) : inR u v = ⟪u, v⟫_ℝ := innerSL_apply_apply (𝕜 := ℝ) u v
    have hg_fd : HasFDerivAt g
        ((derivWithin dφ (Set.Ico 0 R) ‖w‖ - dφ ‖w‖ / ‖w‖) •
          ((‖w‖⁻¹ • innerSL ℝ w).smulRight (‖w‖⁻¹ • innerSL ℝ w)) +
          (dφ ‖w‖ / ‖w‖) • inR) w := by
      have hsm := hrad_fderiv.smul (inR.hasFDerivAt (x := w))
      refine (hsm.congr_of_eventuallyEq hg_eq).congr_fderiv ?_
      ext v₁ v₂
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        coe_innerSL_apply, hin_eq, smul_eq_mul]
      field_simp [hw.1.ne']; ring
    rw [dist_eq_norm, hg_fd.fderiv]
    let d₁ : ℝ := derivWithin dφ (Set.Ico 0 R) ‖w‖ - dφ ‖w‖ / ‖w‖
    let d₂ : ℝ := dφ ‖w‖ / ‖w‖ - c₂
    let K : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (‖w‖⁻¹ • innerSL ℝ w).smulRight (‖w‖⁻¹ • innerSL ℝ w)
    have hsplit : d₁ • K + (dφ ‖w‖ / ‖w‖) • inR - c₂ • inR = d₁ • K + d₂ • inR := by
      ext v₁ v₂; simp only [d₁, d₂, sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
    rw [hsplit]
    have hnorm_K : ‖K‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v₁ ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, norm_smul, smul_apply,
        innerSL_apply_apply, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hw.1.le), innerSL_apply_norm]
      have hcs := abs_real_inner_le_norm w v₁
      calc (‖w‖⁻¹ * |⟪w, v₁⟫_ℝ|) * (‖w‖⁻¹ * ‖w‖)
          ≤ (‖w‖⁻¹ * (‖w‖ * ‖v₁‖)) * (‖w‖⁻¹ * ‖w‖) := by gcongr
        _ = 1 * ‖v₁‖ := by field_simp [hw.1.ne']
    have hnorm_in2 : ‖inR‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v₁ ↦ by
        simp only [inR]; rw [innerSL_apply_norm, one_mul]
    have hd1_le : |d₁| ≤ |derivWithin dφ (Set.Ico 0 R) ‖w‖ - c₂| + |dφ ‖w‖ / ‖w‖ - c₂| := by
      simpa only [d₁, abs_sub_comm (dφ ‖w‖ / ‖w‖) c₂] using
        abs_sub_le (derivWithin dφ (Set.Ico 0 R) ‖w‖) c₂ (dφ ‖w‖ / ‖w‖)
    have ht1 : ‖d₁ • K‖ ≤
        |derivWithin dφ (Set.Ico 0 R) ‖w‖ - c₂| + |dφ ‖w‖ / ‖w‖ - c₂| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg d₁) hnorm_K).trans hd1_le
    have ht2 : ‖d₂ • inR‖ ≤ |dφ ‖w‖ / ‖w‖ - c₂| := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg d₂) hnorm_in2
    calc ‖d₁ • K + d₂ • inR‖
        ≤ ‖d₁ • K‖ + ‖d₂ • inR‖ := norm_add_le _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

private lemma contDiffAt_one_of_tendsto_fderiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℂ → F} {L : ℂ →L[ℝ] F}
    (hg_c1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ 1 g w)
    (hg0 : HasFDerivAt g L 0) (hgtend : Tendsto (fderiv ℝ g) (𝓝[≠] 0) (𝓝 L)) :
    ContDiffAt ℝ 1 g 0 := by
  have hfd_nhds : ∀ᶠ w in 𝓝 (0 : ℂ), HasFDerivAt g (fderiv ℝ g w) w := by
    filter_upwards [eventually_nhdsWithin_iff.mp hg_c1] with w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact hg0.fderiv.symm ▸ hg0
    · exact ((hw hw0).differentiableAt one_ne_zero).hasFDerivAt
  have hcont0 : ContinuousAt (fderiv ℝ g) 0 := by
    rw [ContinuousAt, hg0.fderiv, Filter.tendsto_def]
    intro s hs
    filter_upwards [eventually_nhdsWithin_iff.mp (hgtend.eventually hs)] with w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simpa [hg0.fderiv] using mem_of_mem_nhds hs
    · exact hw hw0
  have hcont_nhds : ∀ᶠ w in 𝓝 (0 : ℂ), ContinuousAt (fderiv ℝ g) w := by
    filter_upwards [eventually_nhdsWithin_iff.mp hg_c1] with w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact hcont0
    · exact ((hw hw0).fderiv_right (m := 0) le_rfl).continuousAt
  have hcd0 : ContDiffAt ℝ 0 (fderiv ℝ g) 0 := by
    obtain ⟨u, hu, hu_open, h0u⟩ := _root_.eventually_nhds_iff.mp hcont_nhds
    exact contDiffAt_zero.2 ⟨u, hu_open.mem_nhds h0u, fun w hw ↦ (hu w hw).continuousWithinAt⟩
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiffAt_succ_iff_hasFDerivAt]
  exact ⟨fderiv ℝ g, ⟨_, hfd_nhds, fun _ h ↦ h⟩, hcd0⟩

/-- If `0 < R`, `φ` is `C²` on `[0, R)`, and its right derivative `derivWithin φ (Ico 0 R) 0`
vanishes, then `w ↦ φ ‖w‖` is `C²` on the whole open disc `Metric.ball 0 R` and its Laplacian at
`0` equals `2 * iteratedDerivWithin 2 φ (Ico 0 R) 0`. -/
theorem contDiffOn_radial_ball_of_derivWithin_zero {R : ℝ} {φ : ℝ → ℝ} (hR : 0 < R)
    (hφ : ContDiffOn ℝ 2 φ (Set.Ico 0 R)) (hφ'0 : derivWithin φ (Set.Ico 0 R) 0 = 0) :
    ContDiffOn ℝ 2 (fun w : ℂ ↦ φ ‖w‖) (Metric.ball 0 R) ∧
      Laplacian.laplacian (fun w : ℂ ↦ φ ‖w‖) 0 = 2 * iteratedDerivWithin 2 φ (Set.Ico 0 R) 0 := by
  let f : ℂ → ℝ := fun w ↦ φ ‖w‖
  let dφ : ℝ → ℝ := derivWithin φ (Set.Ico 0 R)
  let c₂ : ℝ := iteratedDerivWithin 2 φ (Set.Ico 0 R) 0
  let g : ℂ → (ℂ →L[ℝ] ℝ) := fun w ↦ if w = 0 then 0 else (dφ ‖w‖ / ‖w‖) • innerSL ℝ w
  have hs_u : UniqueDiffOn ℝ (Set.Ico 0 R) := uniqueDiffOn_Ico 0 R
  have hdφ_c1 : ContDiffOn ℝ 1 dφ (Set.Ico 0 R) := hφ.derivWithin hs_u (by norm_num)
  have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Ico 0 R] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hR]; exact nhdsWithin_mono 0 Ioo_subset_Ico_self
  have hf_zero : HasFDerivAt f (0 : ℂ →L[ℝ] ℝ) (0 : ℂ) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hd0 : HasDerivWithinAt φ 0 (Set.Ico 0 R) 0 := by
      have hdw := (hφ.differentiableOn two_ne_zero 0 (left_mem_Ico.mpr hR)).hasDerivWithinAt
      rwa [hφ'0] at hdw
    have ho : (fun t : ℝ ↦ φ t - φ 0) =o[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t := by
      simpa only [sub_zero, smul_zero] using (hasDerivWithinAt_iff_isLittleO.mp hd0).mono hle_nhds
    have hcomp := ho.comp_tendsto tendsto_norm_nhdsNE_nhdsGT
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    have hmem : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), |φ ‖w‖ - φ 0| ≤ c * ‖w‖ := by
      have hlo := Asymptotics.isLittleO_iff.mp hcomp hc
      filter_upwards [hlo, self_mem_nhdsWithin] with w hw _
      simpa only [Function.comp_apply, Real.norm_eq_abs, abs_norm] using hw
    filter_upwards [eventually_nhdsWithin_iff.mp hmem] with w hw
    by_cases hw0 : w = 0
    · subst hw0; simp [f]
    · simpa [f] using hw hw0
  have hf_ball_ne : ∀ w ∈ Metric.ball (0 : ℂ) R \ {0},
      ContDiffAt ℝ 2 f w ∧ HasFDerivAt f (g w) w := by
    intro w ⟨hwR, hw0⟩
    have hw_mem : ‖w‖ ∈ Set.Ico 0 R := ⟨norm_nonneg w, by simpa [Metric.mem_ball] using hwR⟩
    have hIoo : Set.Ioo 0 R ∈ 𝓝 ‖w‖ := isOpen_Ioo.mem_nhds ⟨norm_pos_iff.mpr hw0, hw_mem.2⟩
    have hφ_w : ContDiffAt ℝ 2 φ ‖w‖ := (hφ.mono Ioo_subset_Ico_self).contDiffAt hIoo
    have hderiv_eq := derivWithin_Ico_eq_deriv (norm_pos_iff.mpr hw0) hw_mem.2
      (hφ.differentiableOn (by norm_num))
    refine ⟨hφ_w.comp w (contDiffAt_norm ℝ hw0), ?_⟩
    have hd1 : HasDerivAt φ (dφ ‖w‖) ‖w‖ := by
      dsimp only [dφ]; rw [← hderiv_eq]; exact (hφ_w.differentiableAt two_ne_zero).hasDerivAt
    refine (hd1.comp_hasFDerivAt w (TauCeti.hasFDerivAt_norm_of_ne hw0)).congr_fderiv ?_
    dsimp only [g]
    split_ifs with h
    · exact (hw0 h).elim
    · rw [smul_smul, div_eq_mul_inv, mul_comm]
  obtain ⟨hg_zero, hg_tend⟩ := radial_fderiv_tendsto_zero hR hφ hφ'0
  have hg_c1_ne : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ 1 g w := by
    filter_upwards [eventually_nhdsWithin_of_forall fun _ hw ↦ hw,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hR)] with w hw0 hwR
    have hIoo : Set.Ioo 0 R ∈ 𝓝 ‖w‖ :=
      isOpen_Ioo.mem_nhds ⟨norm_pos_iff.mpr hw0, by simpa [Metric.mem_ball] using hwR⟩
    have hnorm_w : ContDiffAt ℝ 1 (fun u : ℂ ↦ ‖u‖) w := contDiffAt_norm ℝ hw0
    have hg_eq : g =ᶠ[𝓝 w] fun u : ℂ ↦ (dφ ‖u‖ / ‖u‖) • innerSL ℝ u := by
      filter_upwards [eventually_ne_nhds hw0] with u hu; simp [g, hu]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hg_eq
    exact ((((hdφ_c1.mono Ioo_subset_Ico_self).contDiffAt hIoo).comp w hnorm_w).div hnorm_w
      (norm_ne_zero_iff.mpr hw0)).smul (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).contDiff.contDiffAt
  have hf_diff : DifferentiableOn ℝ f (Metric.ball 0 R) := fun w hw ↦ by
    rcases eq_or_ne w 0 with rfl | hw0
    · exact hf_zero.differentiableAt.differentiableWithinAt
    · exact (hf_ball_ne w ⟨hw, hw0⟩).2.differentiableAt.differentiableWithinAt
  have hf_fderiv_eq : EqOn (fderiv ℝ f) g (Metric.ball 0 R) := fun w hw ↦ by
    rcases eq_or_ne w 0 with rfl | hw0
    · simp [g, hf_zero.fderiv]
    · exact (hf_ball_ne w ⟨hw, hw0⟩).2.fderiv
  have hg_c1_ball : ContDiffOn ℝ 1 g (Metric.ball 0 R) := fun w hw ↦ by
    rcases eq_or_ne w 0 with rfl | hw0
    · exact (contDiffAt_one_of_tendsto_fderiv hg_c1_ne hg_zero hg_tend).contDiffWithinAt
    · exact (((hf_ball_ne w ⟨hw, hw0⟩).1.fderiv_right (m := 1) le_rfl).congr_of_eventuallyEq
        (by
          filter_upwards [Metric.isOpen_ball.mem_nhds hw, eventually_ne_nhds hw0] with u hu _
          exact (hf_fderiv_eq hu).symm)).contDiffWithinAt
  have hf_c2 : ContDiffOn ℝ 2 f (Metric.ball 0 R) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    exact ⟨hf_diff, fun h ↦ by simp at h, hg_c1_ball.congr fun _ hw ↦ hf_fderiv_eq hw⟩
  refine ⟨hf_c2, ?_⟩
  have hf'_eq : fderiv ℝ f =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [Metric.ball_mem_nhds 0 hR] with w hw; exact hf_fderiv_eq hw
  have hhess : fderiv ℝ (fderiv ℝ f) 0 = c₂ • innerSL ℝ := by
    rw [hf'_eq.fderiv_eq, hg_zero.fderiv]
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
    ((hf_c2.contDiffAt (Metric.ball_mem_nhds 0 hR)).fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hf'_diff]
  have hdir (e : ℂ) : fderiv ℝ (fun w : ℂ ↦ fderiv ℝ f w e) 0 e = c₂ * ‖e‖ ^ 2 := by
    have hin : (innerSL ℝ e : ℂ →L[ℝ] ℝ) e = ‖e‖ ^ 2 := by
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    rw [(hf'_diff.hasFDerivAt.clm_apply (hasFDerivAt_const e 0)).fderiv]
    simp [hhess, hin]
  rw [hdir 1, hdir Complex.I]; simp; ring

/-- If `0 < R`, `φ` is `C²` on `[0, R)`, `ContDiffAt ℝ 2 φ 0`, and `deriv φ 0 = 0`, then
`w ↦ φ ‖w‖` is `C²` on `Metric.ball 0 R` and `Laplacian.laplacian (fun w ↦ φ ‖w‖) 0 =
2 * deriv (deriv φ) 0`. -/
theorem contDiffOn_radial_ball_of_deriv_zero {R : ℝ} {φ : ℝ → ℝ} (hR : 0 < R)
    (hφ : ContDiffOn ℝ 2 φ (Set.Ico 0 R)) (hφ0 : ContDiffAt ℝ 2 φ 0) (hφ'0 : deriv φ 0 = 0) :
    ContDiffOn ℝ 2 (fun w : ℂ ↦ φ ‖w‖) (Metric.ball 0 R) ∧
      Laplacian.laplacian (fun w : ℂ ↦ φ ‖w‖) 0 = 2 * deriv (deriv φ) 0 := by
  have hs_u : UniqueDiffOn ℝ (Set.Ico 0 R) := uniqueDiffOn_Ico 0 R
  have hd0 : derivWithin φ (Set.Ico 0 R) 0 = 0 := by
    rw [((hφ0.differentiableAt two_ne_zero).hasDerivAt.hasDerivWithinAt).derivWithin
      (hs_u 0 (left_mem_Ico.mpr hR)), hφ'0]
  have hres := contDiffOn_radial_ball_of_derivWithin_zero hR hφ hd0
  have hd2 : iteratedDerivWithin 2 φ (Set.Ico 0 R) 0 = deriv (deriv φ) 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hs_u hφ0 (left_mem_Ico.mpr hR),
      iteratedDeriv_succ, iteratedDeriv_one]
  simpa only [hd2] using hres

/-! ### Logarithmic Gradient and Laplacian Formulas -/

/-- Chain rule for the gradient of `Real.log ∘ h` at a point `x` where `h` is differentiable and
`0 < h x`. -/
theorem gradient_log_comp_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {x : E} (hh : DifferentiableAt ℝ h x) (hx : 0 < h x) :
    gradient (fun y ↦ Real.log (h y)) x = (h x)⁻¹ • gradient h x :=
  ((Real.hasDerivAt_log hx.ne').comp_hasGradientAt hh.hasGradientAt).gradient

/-- Chain rule for the Laplacian of `Real.log ∘ h` at a point `x` where `h` is `C²` and
`0 < h x`. -/
theorem laplacian_log_comp_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h : E → ℝ} {x : E} (hh : ContDiffAt ℝ 2 h x) (hx : 0 < h x) :
    Laplacian.laplacian (fun y ↦ Real.log (h y)) x =
      Laplacian.laplacian h x / h x - ‖gradient h x‖ ^ 2 / (h x) ^ 2 := by
  have hd2 : deriv (deriv Real.log) (h x) = -((h x) ^ 2)⁻¹ := by
    have hev : deriv Real.log =ᶠ[𝓝 (h x)] Inv.inv := by
      filter_upwards [isOpen_ne.mem_nhds hx.ne'] with t _ht; exact Real.deriv_log t
    rw [hev.deriv_eq, (hasDerivAt_inv hx.ne').deriv]
  have hcomp : Laplacian.laplacian (fun y ↦ Real.log (h y)) x =
      deriv (deriv Real.log) (h x) * ‖gradient h x‖ ^ 2 +
        deriv Real.log (h x) * Laplacian.laplacian h x :=
    (Real.contDiffAt_log.mpr hx.ne').laplacian_comp hh
  rw [hcomp, Real.deriv_log (h x), hd2]; ring

/-! ### Green's Identity and Continuous Removable-Point Lemma -/

/-- Green's second identity against test functions on an open set `U : Opens ℂ`. -/
theorem integral_laplacian_mul_eq_integral_mul_laplacian (U : TopologicalSpace.Opens ℂ)
    {w : ℂ → ℝ} (hw : ContDiffOn ℝ 2 w U) (φ : 𝓓(U, ℝ)) :
    ∫ x : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) x * w x =
      ∫ x : ℂ, (φ : ℂ → ℝ) x * Laplacian.laplacian w x := by
  simpa only [smul_eq_mul] using hw.integral_laplacian_smul_eq_integral_smul_laplacian φ

private lemma integrable_mul_of_tsupport_subset (U : TopologicalSpace.Opens ℂ) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ U) {g w : ℂ → ℝ} (hg : Continuous g) (hw : ContinuousOn w U)
    (hsupp : Function.support (fun x : ℂ ↦ g x * w x) ⊆ K) :
    Integrable (fun x : ℂ ↦ g x * w x) volume := by
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  exact (hg.continuousOn.mul (hw.mono hKU)).integrableOn_compact hK

private lemma eventually_two_mul_inv_add_one_lt_norm {x : ℂ} (hx0 : x ≠ 0) :
    ∀ᶠ n : ℕ in atTop, 2 * ((n : ℝ) + 1)⁻¹ < ‖x‖ := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos (norm_pos_iff.mpr hx0) two_pos)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hle : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  have hN' : 2 * ((N : ℝ) + 1)⁻¹ < ‖x‖ := by
    rw [one_div, lt_div_iff₀ two_pos, mul_comm] at hN; exact hN
  exact (mul_le_mul_of_nonneg_left hle two_pos.le).trans_lt hN'

private lemma ae_ne_zero_complex : ∀ᵐ x ∂(volume : Measure ℂ), x ≠ 0 := by
  rw [ae_iff]; simp

private lemma tendsto_ball_laplacian_cutoff_mul {χ : ℕ → ℂ → ℝ} {r : ℕ → ℝ} {C : ℝ}
    (hr_pos : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hχ0 : ∀ n x, 2 * r n < ‖x‖ → χ n =ᶠ[𝓝 x] fun _ ↦ 0)
    (hχΔ : ∀ n x, ‖Laplacian.laplacian (χ n) x‖ ≤ C / (r n) ^ 2)
    {g : ℂ → ℝ} (hg0 : ContinuousAt g 0) (hg_val : g 0 = 0) :
    Tendsto (fun n : ℕ ↦ ∫ x : ℂ, Laplacian.laplacian (χ n) x * g x) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let C' : ℝ := max C 0
  let V : ℝ := (volume : Measure ℂ).real (Metric.closedBall (0 : ℂ) 1)
  have hC' : 0 ≤ C' := le_max_right C 0
  have hV : 0 ≤ V := measureReal_nonneg
  let ε' : ℝ := ε / (4 * V * C' + 1)
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hg0 ε' hε'
  filter_upwards [(hr_lim.eventually (gt_mem_nhds (div_pos hδ0 two_pos)))] with n hn
  have h2r_lt : 2 * r n < δ := by linarith
  let bnd : ℂ → ℝ := (Metric.closedBall (0 : ℂ) (2 * r n)).indicator fun _ ↦ C' / (r n) ^ 2 * ε'
  have hbnd_int : Integrable bnd volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hpt : ∀ x : ℂ, ‖Laplacian.laplacian (χ n) x * g x‖ ≤ bnd x := fun x ↦ by
    have hb0 : 0 ≤ bnd x := Set.indicator_nonneg (fun _ _ ↦ by positivity) x
    by_cases hx_out : 2 * r n < ‖x‖
    · rw [(laplacian_congr_nhds (hχ0 n x hx_out)).eq_of_nhds, laplacian_const, Pi.zero_apply,
        zero_mul, norm_zero]
      exact hb0
    · have hxb : x ∈ Metric.closedBall (0 : ℂ) (2 * r n) :=
        mem_closedBall_zero_iff.mpr (not_lt.mp hx_out)
      have hgx : |g x| ≤ ε' := by
        have hxδ : dist x 0 < δ := by
          rw [dist_zero_right]; exact (not_lt.mp hx_out).trans_lt h2r_lt
        have hdist := hδ hxδ; rw [hg_val, Real.dist_eq, sub_zero] at hdist; exact hdist.le
      dsimp only [bnd]; rw [Set.indicator_of_mem hxb, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul ((hχΔ n x).trans (div_le_div_of_nonneg_right (le_max_left C 0)
        (sq_nonneg (r n)))) hgx (abs_nonneg _) (by positivity)
  have hbnd_val : ∫ x : ℂ, bnd x = 4 * V * C' * ε' := by
    rw [integral_indicator_const _ measurableSet_closedBall,
      Measure.addHaar_real_closedBall' volume _ (by linarith [hr_pos n]),
      Complex.finrank_real_complex, smul_eq_mul]
    have hrn : r n ≠ 0 := (hr_pos n).ne'
    field_simp [hrn]; ring
  rw [dist_zero_right]
  calc ‖∫ x : ℂ, Laplacian.laplacian (χ n) x * g x‖
      ≤ ∫ x : ℂ, bnd x := norm_integral_le_of_norm_le hbnd_int (.of_forall hpt)
    _ = 4 * V * C' * ε' := hbnd_val
    _ < ε := by
        dsimp only [ε']; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hV) hC']

private lemma tendsto_ball_grad_mul_grad_cutoff {χ : ℕ → ℂ → ℝ} {r : ℕ → ℝ} {C : ℝ}
    (hr_pos : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hχ0 : ∀ n x, 2 * r n < ‖x‖ → χ n =ᶠ[𝓝 x] fun _ ↦ 0)
    (hχgrad : ∀ n x, ‖fderiv ℝ (χ n) x‖ ≤ C / r n)
    (U : TopologicalSpace.Opens ℂ) {w : ℂ → ℝ} (hw : ContinuousOn w U) (φ : 𝓓(U, ℝ)) :
    Tendsto (fun n : ℕ ↦ ∫ x : ℂ, (2 * ⟪∇ (χ n) x, ∇ (φ : ℂ → ℝ) x⟫_ℝ) * w x) atTop (𝓝 0) := by
  have hφ_cd : ContDiff ℝ 2 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
  obtain ⟨M₁, hM₁⟩ :=
    (hφ_cd.continuous_gradient two_ne_zero).bounded_above_of_compact_support
      φ.hasCompactSupport.gradient
  obtain ⟨M₂, hM₂⟩ :=
    φ.hasCompactSupport.exists_bound_of_continuousOn (hw.mono φ.tsupport_subset)
  let M₁' : ℝ := max M₁ 0
  let M₂' : ℝ := max M₂ 0
  let C' : ℝ := max C 0
  let V : ℝ := (volume : Measure ℂ).real (Metric.closedBall (0 : ℂ) 1)
  have hC'0 : 0 ≤ C' := le_max_right C 0
  have hM₁'0 : 0 ≤ M₁' := le_max_right M₁ 0
  have hM₂'0 : 0 ≤ M₂' := le_max_right M₂ 0
  have hbound : ∀ n : ℕ,
      |∫ x : ℂ, (2 * ⟪∇ (χ n) x, ∇ (φ : ℂ → ℝ) x⟫_ℝ) * w x| ≤
        8 * V * C' * M₁' * M₂' * r n := fun n ↦ by
    let g : ℂ → ℝ :=
      (Metric.closedBall (0 : ℂ) (2 * r n)).indicator fun _ ↦ 2 * (C' / r n) * M₁' * M₂'
    have hg_int : Integrable g volume :=
      (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    have hpt : ∀ x : ℂ, ‖(2 * ⟪∇ (χ n) x, ∇ (φ : ℂ → ℝ) x⟫_ℝ) * w x‖ ≤ g x := fun x ↦ by
      have hg0 : 0 ≤ g x := Set.indicator_nonneg (fun _ _ ↦ by
        exact mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (div_nonneg hC'0 (hr_pos n).le))
          hM₁'0) hM₂'0) x
      by_cases hx_out : 2 * r n < ‖x‖
      · have hgr0 : ∇ (χ n) x = 0 := by
          rw [gradient, ((hχ0 n x hx_out).fderiv_eq)]; simp [fderiv_const_apply]
        rw [hgr0, inner_zero_left, mul_zero, zero_mul, norm_zero]; exact hg0
      · have hxb : x ∈ Metric.closedBall (0 : ℂ) (2 * r n) :=
          mem_closedBall_zero_iff.mpr (not_lt.mp hx_out)
        dsimp only [g]; rw [Set.indicator_of_mem hxb]
        by_cases hxφ : x ∈ tsupport (φ : ℂ → ℝ)
        · have hgr_le : ‖∇ (χ n) x‖ ≤ C' / r n := by
            rw [TauCeti.norm_gradient_eq_norm_fderiv]
            exact (hχgrad n x).trans (div_le_div_of_nonneg_right (le_max_left C 0) (hr_pos n).le)
          have hw_le : |w x| ≤ M₂' :=
            le_trans (by simpa only [Real.norm_eq_abs] using hM₂ x hxφ) (le_max_left M₂ 0)
          calc ‖(2 * ⟪∇ (χ n) x, ∇ (φ : ℂ → ℝ) x⟫_ℝ) * w x‖
              = 2 * |⟪∇ (χ n) x, ∇ (φ : ℂ → ℝ) x⟫_ℝ| * |w x| := by simp [Real.norm_eq_abs]
            _ ≤ 2 * (‖∇ (χ n) x‖ * ‖∇ (φ : ℂ → ℝ) x‖) * |w x| := by
                gcongr; exact abs_real_inner_le_norm _ _
            _ ≤ 2 * ((C' / r n) * M₁') * M₂' := by
                have hφ_le : ‖∇ (φ : ℂ → ℝ) x‖ ≤ M₁' := (hM₁ x).trans (le_max_left M₁ 0)
                have hmul1 : ‖∇ (χ n) x‖ * ‖∇ (φ : ℂ → ℝ) x‖ ≤ (C' / r n) * M₁' :=
                  mul_le_mul hgr_le hφ_le (norm_nonneg _) (div_nonneg hC'0 (hr_pos n).le)
                exact mul_le_mul (mul_le_mul_of_nonneg_left hmul1 two_pos.le) hw_le (abs_nonneg _)
                  (mul_nonneg two_pos.le (mul_nonneg (div_nonneg hC'0 (hr_pos n).le) hM₁'0))
            _ = 2 * (C' / r n) * M₁' * M₂' := by ring
        · rw [TauCeti.gradient_of_notMem_tsupport hxφ, inner_zero_right, mul_zero, zero_mul,
            norm_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (div_nonneg hC'0 (hr_pos n).le))
            hM₁'0) hM₂'0
    have hg_val : ∫ x : ℂ, g x = 8 * V * C' * M₁' * M₂' * r n := by
      rw [integral_indicator_const _ measurableSet_closedBall,
        Measure.addHaar_real_closedBall' volume _ (mul_pos two_pos (hr_pos n)).le,
        Complex.finrank_real_complex, smul_eq_mul]
      have hrn : r n ≠ 0 := (hr_pos n).ne'; field_simp [hrn]; ring
    calc |∫ x : ℂ, (2 * ⟪∇ (χ n) x, ∇ (φ : ℂ → ℝ) x⟫_ℝ) * w x|
        = ‖∫ x : ℂ, (2 * ⟪∇ (χ n) x, ∇ (φ : ℂ → ℝ) x⟫_ℝ) * w x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x : ℂ, g x := norm_integral_le_of_norm_le hg_int (.of_forall hpt)
      _ = 8 * V * C' * M₁' * M₂' * r n := hg_val
  have h0_tend : Tendsto (fun n : ℕ ↦ 8 * V * C' * M₁' * M₂' * r n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hr_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h0_tend.neg) h0_tend
    (.of_forall fun n ↦ neg_le_of_abs_le (hbound n))
    (.of_forall fun n ↦ le_of_abs_le (hbound n))

/-- Continuous removable-singularity theorem for the distributional Laplacian on `U : Opens ℂ`:
if `w` is continuous on `U`, `f` is locally integrable on `U`, and `w` satisfies the distributional
Poisson equation `Δw = f` on `U \ {0}` (tested against all `ψ : 𝓓(U \ {0}, ℝ)`), then the
identity holds for all test functions `φ : 𝓓(U, ℝ)`. -/
theorem distributional_laplacian_punctured_to_full (U : TopologicalSpace.Opens ℂ) {w f : ℂ → ℝ}
    (hw : ContinuousOn w U) (hf : LocallyIntegrableOn f U volume)
    (hdist : ∀ ψ : 𝓓(⟨(U : Set ℂ) \ {0}, U.isOpen.sdiff isClosed_singleton⟩, ℝ),
      ∫ x : ℂ, Laplacian.laplacian (ψ : ℂ → ℝ) x * w x = ∫ x : ℂ, (ψ : ℂ → ℝ) x * f x)
    (φ : 𝓓(U, ℝ)) :
    ∫ x : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) x * w x = ∫ x : ℂ, (φ : ℂ → ℝ) x * f x := by
  by_cases h0 : (0 : ℂ) ∈ (U : Set ℂ)
  · obtain ⟨C, hC⟩ :=
      TauCeti.exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := ℂ)
    let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hR : ∀ n : ℕ, 0 < r n := fun n ↦ by positivity
    let χ : ℕ → ℂ → ℝ := fun n ↦ Classical.choose (hC (r n) (hR n))
    have hχ_spec : ∀ n : ℕ, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
        (∀ x, ‖x‖ < r n → χ n =ᶠ[𝓝 x] fun _ ↦ 1) ∧
        (∀ x, 2 * r n < ‖x‖ → χ n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
        (∀ x, ‖fderiv ℝ (χ n) x‖ ≤ C / r n) ∧
        (∀ x, ‖Laplacian.laplacian (χ n) x‖ ≤ C / (r n) ^ 2) ∧
        ∀ x, χ n x ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ Classical.choose_spec (hC (r n) (hR n))
    let U0 : TopologicalSpace.Opens ℂ := ⟨(U : Set ℂ) \ {0}, U.isOpen.sdiff isClosed_singleton⟩
    let ψ : ℕ → 𝓓(U0, ℝ) := fun n ↦
      ⟨fun x ↦ (1 - χ n x) * (φ : ℂ → ℝ) x,
        (contDiff_const.sub (hχ_spec n).1).mul φ.contDiff,
        φ.hasCompactSupport.mul_left,
        by
          have hsub : Function.support (fun x ↦ (1 - χ n x) * (φ : ℂ → ℝ) x) ⊆
              tsupport (φ : ℂ → ℝ) \ Metric.ball (0 : ℂ) (r n) := by
            intro x hx
            refine ⟨subset_tsupport _ (right_ne_zero_of_mul hx), fun hxb ↦ hx ?_⟩
            rw [Metric.mem_ball, dist_zero_right] at hxb
            simp [((hχ_spec n).2.2.1 x hxb).self_of_nhds]
          refine (closure_minimal hsub ((isClosed_tsupport _).sdiff Metric.isOpen_ball)).trans ?_
          intro x ⟨hxφ, hxb⟩; refine ⟨φ.tsupport_subset hxφ, ?_⟩
          rintro rfl; exact hxb (Metric.mem_ball_self (hR n))⟩
    have hr_tend : Tendsto r atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hRHS_lim : Tendsto (fun n : ℕ ↦ ∫ x : ℂ, (ψ n : ℂ → ℝ) x * f x) atTop
        (𝓝 (∫ x : ℂ, (φ : ℂ → ℝ) x * f x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖(φ : ℂ → ℝ) x * f x‖)
        (fun n ↦ by simpa only [smul_eq_mul] using
          ((ψ n).integrable_smul (hf.mono_set Set.sdiff_subset)).aestronglyMeasurable)
        (by simpa only [smul_eq_mul] using (φ.integrable_smul hf).norm)
        (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
      · change ‖((1 - χ n x) * (φ : ℂ → ℝ) x) * f x‖ ≤ ‖(φ : ℂ → ℝ) x * f x‖
        have hIcc := (hχ_spec n).2.2.2.2.2.2 x
        rw [mul_assoc, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr hIcc.2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hIcc.1])
      · filter_upwards [ae_ne_zero_complex] with x hx0
        refine tendsto_const_nhds.congr'
          ((eventually_two_mul_inv_add_one_lt_norm hx0).mono fun n h ↦ ?_)
        have hχ0 : χ n x = 0 := ((hχ_spec n).2.2.2.1 x h).self_of_nhds
        change (φ : ℂ → ℝ) x * f x = ((1 - χ n x) * (φ : ℂ → ℝ) x) * f x
        rw [hχ0, sub_zero, one_mul]
    have hφ_cd : ContDiff ℝ 2 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
    have hLHS_split : ∀ n : ℕ,
        (∫ x : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) x * w x) -
          (∫ x : ℂ, Laplacian.laplacian (ψ n : ℂ → ℝ) x * w x) =
        ∫ x : ℂ, Laplacian.laplacian (fun y : ℂ ↦ χ n y * (φ : ℂ → ℝ) y) x * w x := fun n ↦ by
      have hψ_cd : ContDiff ℝ 2 (ψ n : ℂ → ℝ) := (ψ n).contDiff.of_le (by simp)
      have hI1 : Integrable (fun x : ℂ ↦ Laplacian.laplacian (φ : ℂ → ℝ) x * w x) volume :=
        integrable_mul_of_tsupport_subset U φ.hasCompactSupport φ.tsupport_subset
          hφ_cd.continuous_laplacian hw (fun _ hx ↦
            TauCeti.tsupport_laplacian_subset _ (subset_tsupport _ (left_ne_zero_of_mul hx)))
      have hI2 : Integrable (fun x : ℂ ↦ Laplacian.laplacian (ψ n : ℂ → ℝ) x * w x) volume :=
        integrable_mul_of_tsupport_subset U (ψ n).hasCompactSupport
          ((ψ n).tsupport_subset.trans Set.sdiff_subset) hψ_cd.continuous_laplacian hw (fun _ hx ↦
            TauCeti.tsupport_laplacian_subset _ (subset_tsupport _ (left_ne_zero_of_mul hx)))
      rw [← integral_sub hI1 hI2]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hfun : (fun y : ℂ ↦ (φ : ℂ → ℝ) y - (ψ n : ℂ → ℝ) y) =
          fun y : ℂ ↦ χ n y * (φ : ℂ → ℝ) y := funext fun y ↦ by
        change (φ : ℂ → ℝ) y - (1 - χ n y) * (φ : ℂ → ℝ) y = _; ring
      have hΔsub : Laplacian.laplacian (fun y : ℂ ↦ (φ : ℂ → ℝ) y - (ψ n : ℂ → ℝ) y) x =
          Laplacian.laplacian (φ : ℂ → ℝ) x - Laplacian.laplacian (ψ n : ℂ → ℝ) x := by
        have hd1 : DifferentiableAt ℝ (fderiv ℝ (φ : ℂ → ℝ)) x :=
          (hφ_cd.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
        have hd2 : DifferentiableAt ℝ (fderiv ℝ (ψ n : ℂ → ℝ)) x :=
          (hψ_cd.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
        have hfd : fderiv ℝ (fun y : ℂ ↦ (φ : ℂ → ℝ) y - (ψ n : ℂ → ℝ) y) =
            fun y ↦ fderiv ℝ (φ : ℂ → ℝ) y - fderiv ℝ (ψ n : ℂ → ℝ) y := funext fun y ↦
          fderiv_sub (hφ_cd.differentiable two_ne_zero y) (hψ_cd.differentiable two_ne_zero y)
        rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
          ← map_sub, hfd, ← Pi.sub_def, fderiv_sub hd1 hd2]
      have hmul : Laplacian.laplacian (φ : ℂ → ℝ) x * w x -
          Laplacian.laplacian (ψ n : ℂ → ℝ) x * w x =
          Laplacian.laplacian (fun y : ℂ ↦ (φ : ℂ → ℝ) y - (ψ n : ℂ → ℝ) y) x * w x := by
        rw [hΔsub, sub_mul]
      exact hmul.trans (congrArg (fun fn : ℂ → ℝ ↦ Laplacian.laplacian fn x * w x) hfun)
    let T₁ : ℕ → ℝ := fun n ↦ ∫ x : ℂ, (χ n x * Laplacian.laplacian (φ : ℂ → ℝ) x) * w x
    let T₂ : ℕ → ℝ := fun n ↦ ∫ x : ℂ, (2 * ⟪∇ (χ n) x, ∇ (φ : ℂ → ℝ) x⟫_ℝ) * w x
    let T₃ : ℕ → ℝ := fun n ↦ ∫ x : ℂ, (Laplacian.laplacian (χ n) x * (φ : ℂ → ℝ) x) * w x
    have h_split_int : ∀ n : ℕ,
        ∫ x : ℂ, Laplacian.laplacian (fun y : ℂ ↦ χ n y * (φ : ℂ → ℝ) y) x * w x =
          T₁ n + T₂ n + T₃ n := fun n ↦ by
      have hχ_cd : ContDiff ℝ 2 (χ n) := (hχ_spec n).1.of_le (by simp)
      have hI1 :
          Integrable (fun x : ℂ ↦ (χ n x * Laplacian.laplacian (φ : ℂ → ℝ) x) * w x) volume :=
        integrable_mul_of_tsupport_subset U φ.hasCompactSupport φ.tsupport_subset
          (hχ_cd.continuous.mul hφ_cd.continuous_laplacian) hw
          (fun _ hx ↦ TauCeti.tsupport_laplacian_subset _
            (subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hx))))
      have hI2 :
          Integrable (fun x : ℂ ↦ (2 * ⟪∇ (χ n) x, ∇ (φ : ℂ → ℝ) x⟫_ℝ) * w x) volume :=
        integrable_mul_of_tsupport_subset U φ.hasCompactSupport φ.tsupport_subset
          (continuous_const.mul ((hχ_cd.continuous_gradient two_ne_zero).inner
            (hφ_cd.continuous_gradient two_ne_zero))) hw (fun x hx ↦ by
              by_contra hnot
              exact hx (by simp [TauCeti.gradient_of_notMem_tsupport hnot]))
      have hI3 : Integrable (fun x : ℂ ↦ (Laplacian.laplacian (χ n) x * (φ : ℂ → ℝ) x) * w x)
          volume :=
        integrable_mul_of_tsupport_subset U φ.hasCompactSupport φ.tsupport_subset
          (hχ_cd.continuous_laplacian.mul φ.continuous) hw
          (fun _ hx ↦ subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hx)))
      have hpt : (fun x : ℂ ↦ Laplacian.laplacian (fun y : ℂ ↦ χ n y * (φ : ℂ → ℝ) y) x * w x) =
          fun x : ℂ ↦ ((χ n x * Laplacian.laplacian (φ : ℂ → ℝ) x) * w x +
            (2 * ⟪∇ (χ n) x, ∇ (φ : ℂ → ℝ) x⟫_ℝ) * w x) +
            (Laplacian.laplacian (χ n) x * (φ : ℂ → ℝ) x) * w x := funext fun x ↦ by
        rw [hχ_cd.contDiffAt.laplacian_fun_mul hφ_cd.contDiffAt]; ring
      have hadd := (integral_add (hI1.add hI2) hI3).trans
        (congrArg (· + T₃ n) (integral_add hI1 hI2))
      exact (congrArg (integral volume) hpt).trans hadd
    have hT₁_lim : Tendsto T₁ atTop (𝓝 0) := by
      have hint_bound : Integrable
          (fun x : ℂ ↦ ‖Laplacian.laplacian (φ : ℂ → ℝ) x * w x‖) volume :=
        (integrable_mul_of_tsupport_subset U φ.hasCompactSupport φ.tsupport_subset
          hφ_cd.continuous_laplacian hw
          (fun _ hx ↦ TauCeti.tsupport_laplacian_subset _
            (subset_tsupport _ (left_ne_zero_of_mul hx)))).norm
      have hlim : Tendsto T₁ atTop (𝓝 (∫ _ : ℂ, (0 : ℝ))) :=
        tendsto_integral_of_dominated_convergence
          (fun x : ℂ ↦ ‖Laplacian.laplacian (φ : ℂ → ℝ) x * w x‖)
          (fun n ↦ (integrable_mul_of_tsupport_subset U φ.hasCompactSupport φ.tsupport_subset
            (((hχ_spec n).1.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).continuous.mul
              hφ_cd.continuous_laplacian)
            hw (fun _ hx ↦ TauCeti.tsupport_laplacian_subset _
              (subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hx)))))
            |>.aestronglyMeasurable)
          hint_bound (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
      · simpa only [integral_zero] using hlim
      · have hIcc := (hχ_spec n).2.2.2.2.2.2 x
        rw [mul_assoc, norm_mul, Real.norm_of_nonneg hIcc.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hIcc.2
      · filter_upwards [ae_ne_zero_complex] with x hx0
        refine tendsto_const_nhds.congr'
          ((eventually_two_mul_inv_add_one_lt_norm hx0).mono fun n h ↦ ?_)
        dsimp only
        rw [((hχ_spec n).2.2.2.1 x h).self_of_nhds, zero_mul, zero_mul]
    have hT₂_lim : Tendsto T₂ atTop (𝓝 0) :=
      tendsto_ball_grad_mul_grad_cutoff hR hr_tend (fun n ↦ (hχ_spec n).2.2.2.1)
        (fun n ↦ (hχ_spec n).2.2.2.2.1) U hw φ
    have hT₃_lim : Tendsto T₃ atTop (𝓝 0) := by
      let pw : ℂ → ℝ := fun x ↦ (φ : ℂ → ℝ) x * w x
      have hpw_cont : ContinuousAt (fun x : ℂ ↦ pw x - pw 0) 0 :=
        ((φ.continuous.continuousAt).mul (hw.continuousAt (U.isOpen.mem_nhds h0))).sub_const (pw 0)
      have h_eq : ∀ n : ℕ, T₃ n = ∫ x : ℂ, Laplacian.laplacian (χ n) x * (pw x - pw 0) := by
        intro n
        have hχ_cd : ContDiff ℝ 2 (χ n) := (hχ_spec n).1.of_le (by simp)
        have h_zero : ∫ x : ℂ, Laplacian.laplacian (χ n) x * pw 0 = 0 := by
          rw [integral_mul_const,
            TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport hχ_cd (hχ_spec n).2.1, zero_mul]
        have hI_pw : Integrable (fun x : ℂ ↦ Laplacian.laplacian (χ n) x * pw x) volume := by
          have heq : (fun x : ℂ ↦ Laplacian.laplacian (χ n) x * pw x) =
              fun x : ℂ ↦ (Laplacian.laplacian (χ n) x * (φ : ℂ → ℝ) x) * w x := by
            ext x; simp only [pw]; ring
          rw [heq]
          exact integrable_mul_of_tsupport_subset U φ.hasCompactSupport φ.tsupport_subset
            (hχ_cd.continuous_laplacian.mul φ.continuous) hw
            (fun _ hx ↦ subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hx)))
        have hI_c : Integrable (fun x : ℂ ↦ Laplacian.laplacian (χ n) x * pw 0) volume :=
          (hχ_cd.continuous_laplacian.mul continuous_const).integrable_of_hasCompactSupport
            (hχ_spec n).2.1.laplacian.mul_right
        have hT₃_pw : T₃ n = ∫ x : ℂ, Laplacian.laplacian (χ n) x * pw x :=
          integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [pw]; ring)
        rw [hT₃_pw, ← sub_zero (∫ x : ℂ, Laplacian.laplacian (χ n) x * pw x), ← h_zero,
          ← integral_sub hI_pw hI_c]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      have hfun_eq : T₃ =
          fun n : ℕ ↦ ∫ x : ℂ, Laplacian.laplacian (χ n) x * (pw x - pw 0) := funext h_eq
      rw [hfun_eq]
      exact tendsto_ball_laplacian_cutoff_mul hR hr_tend (fun n ↦ (hχ_spec n).2.2.2.1)
        (fun n ↦ (hχ_spec n).2.2.2.2.2.1) hpw_cont (sub_self _)
    have hLHS_lim : Tendsto (fun n : ℕ ↦ ∫ x : ℂ, Laplacian.laplacian (ψ n : ℂ → ℝ) x * w x)
        atTop (𝓝 (∫ x : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) x * w x)) := by
      have hdiff_lim : Tendsto (fun n : ℕ ↦
          (∫ x : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) x * w x) -
            (∫ x : ℂ, Laplacian.laplacian (ψ n : ℂ → ℝ) x * w x)) atTop (𝓝 0) := by
        have heq : (fun n : ℕ ↦
            (∫ x : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) x * w x) -
              (∫ x : ℂ, Laplacian.laplacian (ψ n : ℂ → ℝ) x * w x)) =
            fun n : ℕ ↦ T₁ n + T₂ n + T₃ n := funext fun n ↦ (hLHS_split n).trans (h_split_int n)
        rw [heq]; simpa only [add_zero] using (hT₁_lim.add hT₂_lim).add hT₃_lim
      have hsub :=
        (tendsto_const_nhds (x := ∫ x : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) x * w x)).sub hdiff_lim
      rw [sub_zero] at hsub
      exact hsub.congr fun n ↦ sub_sub_cancel _ _
    have hLHS_lim' : Tendsto (fun n : ℕ ↦ ∫ x : ℂ, (ψ n : ℂ → ℝ) x * f x) atTop
        (𝓝 (∫ x : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) x * w x)) :=
      hLHS_lim.congr (fun n ↦ hdist (ψ n))
    exact tendsto_nhds_unique hLHS_lim' hRHS_lim
  · let ψ : 𝓓(⟨(U : Set ℂ) \ {0}, U.isOpen.sdiff isClosed_singleton⟩, ℝ) :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, fun x hx ↦ ⟨φ.tsupport_subset hx, by
        rintro rfl; exact h0 (φ.tsupport_subset hx)⟩⟩
    exact hdist ψ

end Papers.arxiv_2305_07264
