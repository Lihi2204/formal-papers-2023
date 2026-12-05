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

public import Papers.arxiv_2309_09926.DispersivePDEs

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Linear Airy and KdV Numerical Benchmark Examples (Examples 1–4)

Exact solution verifications, periodicity, soliton asymptotic decay, non-constancy, and initial
datum continuity/discontinuity results for Examples 1–4 in Section 4 (`arXiv:2309.09926`).

## Main declarations

- Example 1 (`lines 700–711`): `Papers.arxiv_2309_09926.airySol`,
  `Papers.arxiv_2309_09926.contDiff_airySol`, `Papers.arxiv_2309_09926.airySol_zero`,
  `Papers.arxiv_2309_09926.airySol_periodic`,
  `Papers.arxiv_2309_09926.isPrototypeDispersiveSol_airySol`.
- Example 2 (`lines 785–791`): `Papers.arxiv_2309_09926.airySol2D`,
  `Papers.arxiv_2309_09926.airySol2D_zero`, `Papers.arxiv_2309_09926.airySol2D_periodic_x`,
  `Papers.arxiv_2309_09926.airySol2D_periodic_y`,
  `Papers.arxiv_2309_09926.isPrototypeDispersiveSol2D_airySol2D`.
- Example 3 (`lines 872–883`): `Papers.arxiv_2309_09926.kdvSolitonEx3`,
  `Papers.arxiv_2309_09926.kdvSolitonEx3_eq_tauCeti`,
  `Papers.arxiv_2309_09926.isKdVSol_kdvSolitonEx3`,
  `Papers.arxiv_2309_09926.isPrototypeDispersiveSol_kdvSolitonEx3`,
  `Papers.arxiv_2309_09926.tendsto_kdvSolitonEx3_atTop`,
  `Papers.arxiv_2309_09926.tendsto_kdvSolitonEx3_atBot`,
  `Papers.arxiv_2309_09926.kdvSolitonEx3_nonconstant`.
- Example 4 (`lines 1009–1030`): `Papers.arxiv_2309_09926.zeroDispContIC`,
  `Papers.arxiv_2309_09926.zeroDispTopHatIC`,
  `Papers.arxiv_2309_09926.continuous_zeroDispContIC`,
  `Papers.arxiv_2309_09926.not_continuousAt_zeroDispTopHatIC`.

## Source correspondence

`Dispersive_LR.tex`: `\label{example:1}` (700–713),
`\label{example:2D}` (785–791), `\label{example:2}` (872–883), and
`\label{example:3}` / `\label{eqn:3a}` / `\label{eqn:3b}` (1009–1029).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2309_09926

/-! #### Example 1: 1D Linear Airy Dispersion (`lines 700–711`) -/

/-- Exact 1D Airy traveling wave $u(t, x) = \sin(x + t)$. -/
noncomputable def airySol (t x : ℝ) : ℝ := Real.sin (x + t)

lemma airySol_def (t x : ℝ) : airySol t x = Real.sin (x + t) := by rfl

@[simp, grind =] lemma airySol_apply (t x : ℝ) : airySol t x = Real.sin (x + t) := by rfl

/-- Joint $C^\infty$ smoothness of `airySol`. -/
theorem contDiff_airySol : ContDiff ℝ ⊤ (Function.uncurry airySol) := by
  change ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sin (p.2 + p.1)); fun_prop

@[grind =] theorem airySol_zero (x : ℝ) : airySol 0 x = Real.sin x := by simp

/-- Spatial $2\pi$-periodicity of `airySol t`. -/
theorem airySol_periodic (t : ℝ) : Function.Periodic (airySol t) (2 * Real.pi) := fun x ↦ by
  simp only [airySol_apply]
  rw [show x + 2 * Real.pi + t = x + t + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- `airySol` solves $u_t + u_{xxx} = 0$ globally. -/
theorem isPrototypeDispersiveSol_airySol : IsPrototypeDispersiveSol (fun _ ↦ 0) id airySol := by
  rw [isPrototypeDispersiveSol_iff]
  intro t x
  have hdt : HasDerivAt (fun s ↦ airySol s x) (Real.cos (x + t)) t := by
    simpa [airySol_apply, add_comm] using hasDerivAt_sin_linear 1 x t
  have hdx3 : iteratedDeriv 3 (fun y ↦ id (airySol t y)) x = -Real.cos (x + t) := by
    simpa [airySol_apply] using iteratedDeriv_three_sin_linear 1 t x
  refine ⟨hdt.differentiableAt, contDiff_const.contDiffAt, ?_, ?_⟩
  · change ContDiffAt ℝ 3 (fun y ↦ Real.sin (y + t)) x; fun_prop
  · rw [hdt.deriv, deriv_const, hdx3]; ring

/-! #### Example 2: 2D Linear Airy Dispersion (`lines 785–791`) -/

/-- Exact 2D Airy traveling wave $u(t, x, y) = \sin(x + y + 2t)$. -/
noncomputable def airySol2D (t x y : ℝ) : ℝ := Real.sin (x + y + 2 * t)

lemma airySol2D_def (t x y : ℝ) : airySol2D t x y = Real.sin (x + y + 2 * t) := by rfl

@[simp, grind =] lemma airySol2D_apply (t x y : ℝ) :
    airySol2D t x y = Real.sin (x + y + 2 * t) := by rfl

@[grind =] theorem airySol2D_zero (x y : ℝ) : airySol2D 0 x y = Real.sin (x + y) := by simp

/-- Spatial $2\pi$-periodicity of `airySol2D` in `x`. -/
theorem airySol2D_periodic_x (t y : ℝ) :
    Function.Periodic (fun x ↦ airySol2D t x y) (2 * Real.pi) := fun x ↦ by
  simp only [airySol2D_apply]
  rw [show x + 2 * Real.pi + y + 2 * t = x + y + 2 * t + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- Spatial $2\pi$-periodicity of `airySol2D` in `y`. -/
theorem airySol2D_periodic_y (t x : ℝ) :
    Function.Periodic (fun y ↦ airySol2D t x y) (2 * Real.pi) := fun y ↦ by
  simp only [airySol2D_apply]
  rw [show x + (y + 2 * Real.pi) + 2 * t = x + y + 2 * t + 2 * Real.pi by ring,
    Real.sin_add_two_pi]

/-- `airySol2D` solves $u_t + u_{xxx} + u_{yyy} = 0$ globally. -/
theorem isPrototypeDispersiveSol2D_airySol2D : IsPrototypeDispersiveSol2D airySol2D := by
  rw [isPrototypeDispersiveSol2D_iff]
  intro t x y
  have hdt : HasDerivAt (fun s ↦ airySol2D s x y) (2 * Real.cos (x + y + 2 * t)) t := by
    simpa [airySol2D_apply, add_comm, add_left_comm, add_assoc] using
      hasDerivAt_sin_linear 2 (x + y) t
  have hdx3 : iteratedDeriv 3 (fun ξ ↦ airySol2D t ξ y) x = -Real.cos (x + y + 2 * t) := by
    simpa [airySol2D_apply, add_assoc] using iteratedDeriv_three_sin_linear 1 (y + 2 * t) x
  have hdy3 : iteratedDeriv 3 (fun η ↦ airySol2D t x η) y = -Real.cos (x + y + 2 * t) := by
    simpa [airySol2D_apply, add_left_comm, add_assoc] using
      iteratedDeriv_three_sin_linear 1 (x + 2 * t) y
  refine ⟨hdt.differentiableAt, ?_, ?_, ?_⟩
  · change ContDiffAt ℝ 3 (fun ξ ↦ Real.sin (ξ + y + 2 * t)) x; fun_prop
  · change ContDiffAt ℝ 3 (fun η ↦ Real.sin (x + η + 2 * t)) y; fun_prop
  · rw [hdt.deriv, hdx3, hdy3]; ring

/-! #### Example 3: Nonlinear KdV Soliton (`lines 872–883`) -/

/-- Nonlinear KdV soliton $u(t, x) = -2\,\mathrm{sech}^2(x - 4t)$. -/
noncomputable def kdvSolitonEx3 (t x : ℝ) : ℝ := -2 * (Real.cosh (x - 4 * t))⁻¹ ^ 2

lemma kdvSolitonEx3_def (t x : ℝ) :
    kdvSolitonEx3 t x = -2 * (Real.cosh (x - 4 * t))⁻¹ ^ 2 := by rfl

@[simp, grind =] lemma kdvSolitonEx3_apply (t x : ℝ) :
    kdvSolitonEx3 t x = -2 * (Real.cosh (x - 4 * t))⁻¹ ^ 2 := by rfl

/-- Identification of `kdvSolitonEx3` with `PaperLib.PDE.kdvSoliton 1 (-6) 1 0`. -/
theorem kdvSolitonEx3_eq_tauCeti : kdvSolitonEx3 = PaperLib.PDE.kdvSoliton 1 (-6) 1 0 := by
  ext t x; rw [kdvSolitonEx3_apply, PaperLib.PDE.kdvSoliton_apply]; ring_nf

/-- `kdvSolitonEx3` solves `IsKdVSol (-6)`. -/
theorem isKdVSol_kdvSolitonEx3 : IsKdVSol (-6) kdvSolitonEx3 := by
  rw [isKdVSol_iff_tauCeti, kdvSolitonEx3_eq_tauCeti]
  exact PaperLib.PDE.isKdVSolution_kdvSoliton (by norm_num)

/-- `kdvSolitonEx3` solves $u_t - 3(u^2)_x + u_{xxx} = 0$. -/
theorem isPrototypeDispersiveSol_kdvSolitonEx3 :
    IsPrototypeDispersiveSol (fun y ↦ -3 * y ^ 2) id kdvSolitonEx3 := by
  have hc3 : ∀ t : ℝ, ContDiff ℝ 3 (kdvSolitonEx3 t) := fun t ↦ by
    rw [kdvSolitonEx3_eq_tauCeti]
    exact (PaperLib.PDE.isKdVSolution_iff.mp
      (PaperLib.PDE.isKdVSolution_kdvSoliton (by norm_num))).2.1 t
  simpa [show (-6 / 2 : ℝ) = -3 by norm_num] using
    (isKdVSol_iff_prototype (-6) hc3).mp isKdVSol_kdvSolitonEx3

@[grind =] theorem kdvSolitonEx3_zero (x : ℝ) :
    kdvSolitonEx3 0 x = -2 * (Real.cosh x)⁻¹ ^ 2 := by simp

/-- Spatial decay `kdvSolitonEx3 t x → 0` as `x → +∞`. -/
theorem tendsto_kdvSolitonEx3_atTop (t : ℝ) : Tendsto (kdvSolitonEx3 t) atTop (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ ↦ (Real.cosh (x - 4 * t))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_cosh_atTop.comp (tendsto_atTop_add_const_right atTop (-(4 * t)) tendsto_id))
  have hlim := (hinv.pow 2).const_mul (-2 : ℝ)
  rwa [zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hlim

/-- Spatial decay `kdvSolitonEx3 t x → 0` as `x → -∞`. -/
theorem tendsto_kdvSolitonEx3_atBot (t : ℝ) : Tendsto (kdvSolitonEx3 t) atBot (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ ↦ (Real.cosh (x - 4 * t))⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_cosh_atBot.comp (tendsto_atBot_add_const_right atBot (-(4 * t)) tendsto_id))
  have hlim := (hinv.pow 2).const_mul (-2 : ℝ)
  rwa [zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hlim

/-- Strict spatial and temporal non-constancy of `kdvSolitonEx3`. -/
theorem kdvSolitonEx3_nonconstant :
    (∀ t : ℝ, ∃ x₁ x₂ : ℝ, kdvSolitonEx3 t x₁ ≠ kdvSolitonEx3 t x₂) ∧
      (∀ x : ℝ, ∃ t₁ t₂ : ℝ, kdvSolitonEx3 t₁ x ≠ kdvSolitonEx3 t₂ x) := by
  rw [kdvSolitonEx3_eq_tauCeti]
  exact (PaperLib.PDE.kdvSoliton_nonconstant one_ne_zero (by norm_num) one_ne_zero 0).2

/-! #### Example 4: Zero-Dispersion KdV Initial Conditions (`lines 1009–1030`) -/

/-- Continuous initial datum $2 + \frac{1}{2}\sin(2\pi x)$ (`eqn:3a`). -/
noncomputable def zeroDispContIC (x : ℝ) : ℝ := 2 + (1 / 2) * Real.sin (2 * Real.pi * x)

lemma zeroDispContIC_def (x : ℝ) :
    zeroDispContIC x = 2 + (1 / 2) * Real.sin (2 * Real.pi * x) := by rfl

@[simp, grind =] lemma zeroDispContIC_apply (x : ℝ) :
    zeroDispContIC x = 2 + (1 / 2) * Real.sin (2 * Real.pi * x) := by rfl

/-- Global continuity of `zeroDispContIC`. -/
theorem continuous_zeroDispContIC : Continuous zeroDispContIC := by
  change Continuous fun x ↦ 2 + (1 / 2) * Real.sin (2 * Real.pi * x); fun_prop

/-- Discontinuous top-hat initial datum (`eqn:3b`): `1` on `(1 / 4, 4)` and `0` elsewhere. -/
noncomputable def zeroDispTopHatIC (x : ℝ) : ℝ :=
  if (1 / 4 : ℝ) < x ∧ x < 4 then 1 else 0

lemma zeroDispTopHatIC_def (x : ℝ) :
    zeroDispTopHatIC x = if (1 / 4 : ℝ) < x ∧ x < 4 then 1 else 0 := by rfl

@[grind =] lemma zeroDispTopHatIC_of_mem {x : ℝ} (hx₁ : (1 / 4 : ℝ) < x) (hx₂ : x < 4) :
    zeroDispTopHatIC x = 1 := by
  simp only [zeroDispTopHatIC_def, hx₁, hx₂, and_self, ↓reduceIte]

@[grind =] lemma zeroDispTopHatIC_of_not_mem {x : ℝ} (hx : ¬ ((1 / 4 : ℝ) < x ∧ x < 4)) :
    zeroDispTopHatIC x = 0 := by
  simp only [zeroDispTopHatIC_def, hx, ↓reduceIte]

/-- Discontinuity of `zeroDispTopHatIC` at `x = 1 / 4`. -/
theorem not_continuousAt_zeroDispTopHatIC : ¬ ContinuousAt zeroDispTopHatIC (1 / 4) := by
  intro hcont
  have hval : zeroDispTopHatIC (1 / 4) = 0 := zeroDispTopHatIC_of_not_mem (by norm_num)
  have hlt : Tendsto zeroDispTopHatIC (𝓝 (1 / 4)) (𝓝 0) := hval ▸ hcont
  have hev : ∀ᶠ x in 𝓝 (1 / 4 : ℝ), zeroDispTopHatIC x < 1 / 2 :=
    hlt.eventually (Iio_mem_nhds (by norm_num))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  set δ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hε) one_pos
  have hdist : dist (1 / 4 + δ) (1 / 4 : ℝ) < ε := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hlt1 := hball hdist
  rw [zeroDispTopHatIC_of_mem (by linarith) (by linarith [min_le_right (ε / 2) 1])] at hlt1
  norm_num at hlt1

end Papers.arxiv_2309_09926
