module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Mémin, Long Li, Noé Lahaye, Gilles
   Tissot, Bertrand Chapron, "Linear wave solutions of a stochastic shallow water model",
   arXiv:2304.10183 (v1), https://arxiv.org/abs/2304.10183. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10183.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess

/-!
# Shallow Water Potential Vorticity Dynamics and Geostrophic Adjustment

Formalization of Section 5 of Mémin, Li, Lahaye, Tissot, and Chapron (2023) proved under standard
Lean axioms: relative, absolute, and potential vorticity definitions; planar curl identities for
the nonlinear RSW-LU momentum equation (including the exact inhomogeneous tensor-diffusion
commutator and a polynomial counterexample to the raw second-derivative commutator expression in
eq. `eqs:omega-h`); the Itô chain rule for inverse water thickness `h⁻¹`; the product rule for
stochastic transport; the stochastic potential vorticity evolution equations; path-wise PV
conservation under noise-velocity alignment; and flux-form conservation of mean PV under
homogeneous incompressible noise.

## Main declarations

- `Papers.arxiv_2304_10183.relativeVorticity`, `absoluteVorticity`, `potentialVorticity`:
  planar relative vorticity `ξ = ∇ × u`, absolute vorticity `ξ + f₀`, and PV `q = (ξ + f₀) / h`.
- `Papers.arxiv_2304_10183.curl2_coriolis`, `curl2_pressure`, `curl2_advection`,
  `curl2_noise_advection`, `curl2_diffusion_homogeneous`: curl identities yielding the stochastic
  vorticity equation.
- `Papers.arxiv_2304_10183.curl2_diffusion_commutator_inhomogeneous`,
  `errata_eq51a_inhomogeneous_diffusion_counterexample`: exact inhomogeneous diffusion curl
  commutator and counterexample showing `∑ i j, ∂_{x_i} ∂_{x_j} (∇a_{ij} × u)` differs by a factor
  of `2` on mixed terms when `∇a_{ij} ≠ 0`.
- `Papers.arxiv_2304_10183.inv_height_stochTransport`: Itô chain rule `𝔻_t(h⁻¹) = h⁻¹ (∇·u) dt`.
- `Papers.arxiv_2304_10183.stochTransport_mul_rule`: product rule for stochastic transport with
  Itô quadratic covariation cancellation.
- `Papers.arxiv_2304_10183.pv_drift_stretching_cancellation`, `pv_evolution_homogeneous`,
  `pv_pathwise_conserved_of_aligned_noise`, `mean_pv_flux_conservation`: PV dynamics and
  geostrophic adjustment conservation results.

## Source correspondence

- `rswlu_wave_arxiv.tex`, Section 5 (`eqs:omega-h`, eqs. 5.1a–5.4,
  lines 770–814).

## Formalization Notes

- In `eqs:omega-h` (line 779), the inhomogeneous tensor-diffusion curl commutator is printed as
  `½ ∑_{i,j} ∂_{x_i} ∂_{x_j} (∇a_{ij} × u)` rather than `½ ∑_{i,j} ∂_{x_i} (∇a_{ij} × ∂_{x_j} u)`;
  see `errata_eq51a_inhomogeneous_diffusion_counterexample` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_10183

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### 1. Differential Calculus Helpers on `Vec2` -/

/-- Coordinate partial derivative `∂_{x_i} f(x)` (`i = 0` for `∂_x`, `i = 1` for `∂_y`). -/
noncomputable def pdDir (i : Fin 2) (f : Vec2 → ℝ) (x : Vec2) : ℝ :=
  if i = 0 then pdX f x else pdY f x

/-- Pointwise formula for `pdDir`. -/
theorem pdDir_def (i : Fin 2) (f : Vec2 → ℝ) (x : Vec2) :
    pdDir i f x = if i = 0 then pdX f x else pdY f x := by unfold pdDir; rfl

/-- First coordinate directional derivative `pdDir 0` equals `pdX`. -/
@[simp]
theorem pdDir_zero (f : Vec2 → ℝ) (x : Vec2) : pdDir 0 f x = pdX f x := by unfold pdDir; rfl

/-- Second coordinate directional derivative `pdDir 1` equals `pdY`. -/
@[simp]
theorem pdDir_one (f : Vec2 → ℝ) (x : Vec2) : pdDir 1 f x = pdY f x := by unfold pdDir; rfl

private lemma pdDir_const (i : Fin 2) (c : ℝ) (x : Vec2) : pdDir i (fun _ : Vec2 ↦ c) x = 0 := by
  fin_cases i <;> simp [pdX_def, pdY_def]

private lemma pdDir_add (i : Fin 2) (f g : Vec2 → ℝ) {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pdDir i (fun y ↦ f y + g y) x = pdDir i f x + pdDir i g x := by
  fin_cases i <;> simp [pdX_def, pdY_def, fderiv_fun_add hf hg]

private lemma pdDir_sub (i : Fin 2) (f g : Vec2 → ℝ) {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pdDir i (fun y ↦ f y - g y) x = pdDir i f x - pdDir i g x := by
  fin_cases i <;> simp [pdX_def, pdY_def, fderiv_fun_sub hf hg]

private lemma pdDir_const_mul (i : Fin 2) (c : ℝ) (f : Vec2 → ℝ) {x : Vec2}
    (hf : DifferentiableAt ℝ f x) : pdDir i (fun y ↦ c * f y) x = c * pdDir i f x := by
  fin_cases i <;> simp [pdX_def, pdY_def, (hf.hasFDerivAt.const_mul c).fderiv]

private lemma pdDir_mul (i : Fin 2) (f g : Vec2 → ℝ) {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pdDir i (fun y ↦ f y * g y) x = f x * pdDir i g x + g x * pdDir i f x := by
  fin_cases i <;> simp [pdX_def, pdY_def, fderiv_fun_mul hf hg]

private lemma pdDir_inv (i : Fin 2) (h : Vec2 → ℝ) {x : Vec2}
    (hh : DifferentiableAt ℝ h x) (hhx : h x ≠ 0) :
    pdDir i (fun y ↦ (h y)⁻¹) x = -(h x ^ 2)⁻¹ * pdDir i h x := by
  have hd : HasFDerivAt (fun y ↦ (h y)⁻¹) (-(h x ^ 2)⁻¹ • fderiv ℝ h x) x :=
    (hasDerivAt_inv hhx).comp_hasFDerivAt x hh.hasFDerivAt
  fin_cases i <;> simp [pdX_def, pdY_def, hd.fderiv]

private lemma pdDir_inv_sq (i : Fin 2) (h : Vec2 → ℝ) {x : Vec2}
    (hh : DifferentiableAt ℝ h x) (hhx : h x ≠ 0) :
    pdDir i (fun y ↦ -((h y ^ 2)⁻¹)) x = 2 * (h x ^ 3)⁻¹ * pdDir i h x := by
  have hinv : DifferentiableAt ℝ (fun y ↦ (h y)⁻¹) x := hh.inv hhx
  have heq : (fun y ↦ -((h y ^ 2)⁻¹)) = fun y ↦ (-1 : ℝ) * ((h y)⁻¹ * (h y)⁻¹) := by ext y; ring
  rw [heq, pdDir_const_mul i (-1) (fun y ↦ (h y)⁻¹ * (h y)⁻¹) (hinv.mul hinv),
    pdDir_mul i (fun y ↦ (h y)⁻¹) (fun y ↦ (h y)⁻¹) hinv hinv, pdDir_inv i h hh hhx]
  field_simp [hhx]; ring

private lemma contDiff_comp_vec2 {u : Vec2 → Vec2} {n : WithTop ℕ∞} (hu : ContDiff ℝ n u)
    (i : Fin 2) : ContDiff ℝ n (fun y ↦ u y i) := by
  exact (ContinuousLinearMap.proj i).contDiff.comp hu

private lemma contDiff_pdDir1 {f : Vec2 → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 2) :
    ContDiff ℝ 1 (pdDir i f) := by
  have hdir : pdDir i f = if i = 0 then pdX f else pdY f := by
    ext x; rw [pdDir_def]; split_ifs <;> rfl
  rw [hdir]; split_ifs
  · have hpd : pdX f = fun y ↦
        (ContinuousLinearMap.apply ℝ ℝ (![1, 0] : Vec2)) (fderiv ℝ f y) := by
      ext y; rw [pdX_def]; rfl
    rw [hpd]
    exact (ContinuousLinearMap.apply ℝ ℝ (![1, 0] : Vec2)).contDiff.comp (hf.fderiv_right le_rfl)
  · have hpd : pdY f = fun y ↦
        (ContinuousLinearMap.apply ℝ ℝ (![0, 1] : Vec2)) (fderiv ℝ f y) := by
      ext y; rw [pdY_def]; rfl
    rw [hpd]
    exact (ContinuousLinearMap.apply ℝ ℝ (![0, 1] : Vec2)).contDiff.comp (hf.fderiv_right le_rfl)

private lemma contDiff_pdDir2 {f : Vec2 → ℝ} (hf : ContDiff ℝ 3 f) (i : Fin 2) :
    ContDiff ℝ 2 (pdDir i f) := by
  have hdir : pdDir i f = if i = 0 then pdX f else pdY f := by
    ext x; rw [pdDir_def]; split_ifs <;> rfl
  rw [hdir]; split_ifs
  · have hpd : pdX f = fun y ↦
        (ContinuousLinearMap.apply ℝ ℝ (![1, 0] : Vec2)) (fderiv ℝ f y) := by
      ext y; rw [pdX_def]; rfl
    rw [hpd]
    exact (ContinuousLinearMap.apply ℝ ℝ (![1, 0] : Vec2)).contDiff.comp (hf.fderiv_right le_rfl)
  · have hpd : pdY f = fun y ↦
        (ContinuousLinearMap.apply ℝ ℝ (![0, 1] : Vec2)) (fderiv ℝ f y) := by
      ext y; rw [pdY_def]; rfl
    rw [hpd]
    exact (ContinuousLinearMap.apply ℝ ℝ (![0, 1] : Vec2)).contDiff.comp (hf.fderiv_right le_rfl)

private lemma diffAt1 {f : Vec2 → ℝ} (hf : ContDiff ℝ 1 f) (x : Vec2) : DifferentiableAt ℝ f x :=
  hf.differentiable one_ne_zero x

private lemma diffAt2 {f : Vec2 → ℝ} (hf : ContDiff ℝ 2 f) (x : Vec2) : DifferentiableAt ℝ f x :=
  hf.differentiable (by norm_num) x

private lemma pdDir_comm {f : Vec2 → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 2) (x : Vec2) :
    pdDir i (pdDir j f) x = pdDir j (pdDir i f) x := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact pdX_pdY_comm hf x
  · exact (pdX_pdY_comm hf x).symm
  · rfl

private lemma pdDir_sum4 (d : Fin 2) (F : Fin 2 → Fin 2 → Vec2 → ℝ) {x : Vec2}
    (hF : ∀ i j, DifferentiableAt ℝ (F i j) x) :
    pdDir d (fun y ↦ ∑ i : Fin 2, ∑ j : Fin 2, F i j y) x =
      ∑ i : Fin 2, ∑ j : Fin 2, pdDir d (F i j) x := by
  simp only [Fin.sum_univ_two]
  rw [pdDir_add d (fun y ↦ F 0 0 y + F 0 1 y) (fun y ↦ F 1 0 y + F 1 1 y)
      ((hF 0 0).add (hF 0 1)) ((hF 1 0).add (hF 1 1)),
    pdDir_add d (F 0 0) (F 0 1) (hF 0 0) (hF 0 1),
    pdDir_add d (F 1 0) (F 1 1) (hF 1 0) (hF 1 1)]

/-! ### 2. Relative, Absolute, and Potential Vorticity Definitions -/

/-- Relative vorticity `ξ = ∇ × u = ∂_x v - ∂_y u`. -/
noncomputable def relativeVorticity (u : Vec2 → Vec2) (x : Vec2) : ℝ := curl2 u x

/-- Pointwise formula for `relativeVorticity` in terms of `curl2`. -/
theorem relativeVorticity_def (u : Vec2 → Vec2) (x : Vec2) :
    relativeVorticity u x = curl2 u x := by unfold relativeVorticity; rfl

/-- Coordinate partial-derivative expansion of `relativeVorticity`. -/
theorem relativeVorticity_eq_pd (u : Vec2 → Vec2) (x : Vec2) :
    relativeVorticity u x = pdX (fun y ↦ u y 1) x - pdY (fun y ↦ u y 0) x := by
  rw [relativeVorticity_def, curl2_def]

/-- Absolute vorticity `ξ + f₀` under constant Coriolis parameter `f₀`. -/
noncomputable def absoluteVorticity (f₀ : ℝ) (u : Vec2 → Vec2) (x : Vec2) : ℝ :=
  relativeVorticity u x + f₀

/-- Pointwise formula for `absoluteVorticity`. -/
theorem absoluteVorticity_def (f₀ : ℝ) (u : Vec2 → Vec2) (x : Vec2) :
    absoluteVorticity f₀ u x = relativeVorticity u x + f₀ := by unfold absoluteVorticity; rfl

/-- Shallow-water potential vorticity `q = (ξ + f₀) / h`. -/
noncomputable def potentialVorticity (f₀ : ℝ) (u : Vec2 → Vec2) (h : Vec2 → ℝ) (x : Vec2) : ℝ :=
  absoluteVorticity f₀ u x / h x

/-- Pointwise formula for `potentialVorticity`. -/
theorem potentialVorticity_def (f₀ : ℝ) (u : Vec2 → Vec2) (h : Vec2 → ℝ) (x : Vec2) :
    potentialVorticity f₀ u h x = absoluteVorticity f₀ u x / h x := by
  unfold potentialVorticity; rfl

/-- Factorization `q = h⁻¹ * (ξ + f₀)` for potential vorticity. -/
theorem potentialVorticity_eq_mul_inv (f₀ : ℝ) (u : Vec2 → Vec2) (h : Vec2 → ℝ) (x : Vec2) :
    potentialVorticity f₀ u h x = (h x)⁻¹ * absoluteVorticity f₀ u x := by
  rw [potentialVorticity_def, div_eq_inv_mul]

private lemma contDiff_relativeVorticity1 {u : Vec2 → Vec2} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (relativeVorticity u) := by
  have heq : relativeVorticity u = fun y ↦ pdDir 0 (fun z ↦ u z 1) y - pdDir 1 (fun z ↦ u z 0) y :=
    funext (relativeVorticity_eq_pd u)
  rw [heq]
  exact (contDiff_pdDir1 (contDiff_comp_vec2 hu 1) 0).sub
    (contDiff_pdDir1 (contDiff_comp_vec2 hu 0) 1)

private lemma contDiff_relativeVorticity2 {u : Vec2 → Vec2} (hu : ContDiff ℝ 3 u) :
    ContDiff ℝ 2 (relativeVorticity u) := by
  have heq : relativeVorticity u = fun y ↦ pdDir 0 (fun z ↦ u z 1) y - pdDir 1 (fun z ↦ u z 0) y :=
    funext (relativeVorticity_eq_pd u)
  rw [heq]
  exact (contDiff_pdDir2 (contDiff_comp_vec2 hu 1) 0).sub
    (contDiff_pdDir2 (contDiff_comp_vec2 hu 0) 1)

private lemma contDiff_absoluteVorticity2 (f₀ : ℝ) {u : Vec2 → Vec2} (hu : ContDiff ℝ 3 u) :
    ContDiff ℝ 2 (absoluteVorticity f₀ u) := by
  have heq : absoluteVorticity f₀ u = fun y ↦ relativeVorticity u y + f₀ :=
    funext (absoluteVorticity_def f₀ u)
  rw [heq]; exact (contDiff_relativeVorticity2 hu).add contDiff_const

private lemma grad2_absoluteVorticity (f₀ : ℝ) {u : Vec2 → Vec2} (hu : ContDiff ℝ 2 u) (x : Vec2) :
    grad2 (absoluteVorticity f₀ u) x = grad2 (relativeVorticity u) x := by
  have hξ : DifferentiableAt ℝ (relativeVorticity u) x := diffAt1 (contDiff_relativeVorticity1 hu) x
  have habs : absoluteVorticity f₀ u = fun y ↦ relativeVorticity u y + f₀ :=
    funext (absoluteVorticity_def f₀ u)
  ext i; fin_cases i
  · simp [grad2_zero, habs, ← pdDir_zero,
      pdDir_add 0 (relativeVorticity u) (fun _ ↦ f₀) hξ (differentiableAt_const f₀), pdDir_const]
  · simp [grad2_one, habs, ← pdDir_one,
      pdDir_add 1 (relativeVorticity u) (fun _ ↦ f₀) hξ (differentiableAt_const f₀), pdDir_const]

/-! ### 3. Planar Curl Identities for the Nonlinear RSW-LU Momentum Equation -/

/-- Curl of the Coriolis acceleration `∇ × (f₀ u⊥) = f₀ (∇ · u)` for `C¹` velocity fields `u`. -/
theorem curl2_coriolis (f₀ : ℝ) {u : Vec2 → Vec2} (hu : ContDiff ℝ 1 u) (x : Vec2) :
    curl2 (fun y ↦ f₀ • perp2 (u y)) x = f₀ * div2 u x := by
  have hu0 : DifferentiableAt ℝ (fun y ↦ u y 0) x := diffAt1 (contDiff_comp_vec2 hu 0) x
  have hu1 : DifferentiableAt ℝ (fun y ↦ u y 1) x := diffAt1 (contDiff_comp_vec2 hu 1) x
  have h1 : (fun y ↦ (f₀ • perp2 (u y)) 1) = fun y ↦ f₀ * u y 0 := by ext y; simp
  have h0 : (fun y ↦ (f₀ • perp2 (u y)) 0) = fun y ↦ (-f₀) * u y 1 := by ext y; simp
  rw [curl2_def, div2_def, h1, h0, ← pdDir_zero, ← pdDir_one,
    pdDir_const_mul 0 f₀ (fun y ↦ u y 0) hu0, pdDir_const_mul 1 (-f₀) (fun y ↦ u y 1) hu1,
    pdDir_zero, pdDir_one]
  ring

/-- Curl of the hydrostatic pressure gradient `∇ × (-g ∇η) = 0` for `C²` free-surface height `η`. -/
theorem curl2_pressure (g : ℝ) {η : Vec2 → ℝ} (hη : ContDiff ℝ 2 η) (x : Vec2) :
    curl2 (fun y ↦ (-g) • grad2 η y) x = 0 := by
  have h0 : DifferentiableAt ℝ (pdDir 0 η) x := diffAt1 (contDiff_pdDir1 hη 0) x
  have h1 : DifferentiableAt ℝ (pdDir 1 η) x := diffAt1 (contDiff_pdDir1 hη 1) x
  have hc1 : (fun y ↦ ((-g) • grad2 η y) 1) = fun y ↦ (-g) * pdDir 1 η y := by ext y; simp
  have hc0 : (fun y ↦ ((-g) • grad2 η y) 0) = fun y ↦ (-g) * pdDir 0 η y := by ext y; simp
  rw [curl2_def, hc1, hc0, ← pdDir_zero, ← pdDir_one,
    pdDir_const_mul 0 (-g) (pdDir 1 η) h1, pdDir_const_mul 1 (-g) (pdDir 0 η) h0,
    pdDir_comm hη 0 1 x]
  ring

/-- Planar vorticity stretching identity `∇ × ((u · ∇) u) = (u · ∇) ξ + ξ (∇ · u)` for `C²`
velocity fields `u`. -/
theorem curl2_advection {u : Vec2 → Vec2} (hu : ContDiff ℝ 2 u) (x : Vec2) :
    curl2 (advectVec2 u u) x =
      advectScalar2 u (relativeVorticity u) x + relativeVorticity u x * div2 u x := by
  have hu0c : ContDiff ℝ 2 (fun y ↦ u y 0) := contDiff_comp_vec2 hu 0
  have hu1c : ContDiff ℝ 2 (fun y ↦ u y 1) := contDiff_comp_vec2 hu 1
  have hu0 : DifferentiableAt ℝ (fun y ↦ u y 0) x := diffAt2 hu0c x
  have hu1 : DifferentiableAt ℝ (fun y ↦ u y 1) x := diffAt2 hu1c x
  have hd : ∀ i k : Fin 2, DifferentiableAt ℝ (pdDir i (fun y ↦ u y k)) x := fun i k ↦
    diffAt1 (contDiff_pdDir1 (contDiff_comp_vec2 hu k) i) x
  have hc : ∀ k : Fin 2, (fun y ↦ advectVec2 u u y k) =
      fun y ↦ u y 0 * pdDir 0 (fun z ↦ u z k) y + u y 1 * pdDir 1 (fun z ↦ u z k) y := fun k ↦ by
    ext y; fin_cases k <;> simp [advectScalar2_def, dotProduct, Fin.sum_univ_two]
  have hξ : relativeVorticity u = fun y ↦ pdDir 0 (fun z ↦ u z 1) y - pdDir 1 (fun z ↦ u z 0) y :=
    funext (relativeVorticity_eq_pd u)
  rw [curl2_def, hc 1, hc 0, ← pdDir_zero, ← pdDir_one,
    pdDir_add 0 (fun y ↦ u y 0 * pdDir 0 (fun z ↦ u z 1) y)
      (fun y ↦ u y 1 * pdDir 1 (fun z ↦ u z 1) y) (hu0.mul (hd 0 1)) (hu1.mul (hd 1 1)),
    pdDir_add 1 (fun y ↦ u y 0 * pdDir 0 (fun z ↦ u z 0) y)
      (fun y ↦ u y 1 * pdDir 1 (fun z ↦ u z 0) y) (hu0.mul (hd 0 0)) (hu1.mul (hd 1 0)),
    pdDir_mul 0 (fun y ↦ u y 0) (pdDir 0 (fun z ↦ u z 1)) hu0 (hd 0 1),
    pdDir_mul 0 (fun y ↦ u y 1) (pdDir 1 (fun z ↦ u z 1)) hu1 (hd 1 1),
    pdDir_mul 1 (fun y ↦ u y 0) (pdDir 0 (fun z ↦ u z 0)) hu0 (hd 0 0),
    pdDir_mul 1 (fun y ↦ u y 1) (pdDir 1 (fun z ↦ u z 0)) hu1 (hd 1 0),
    advectScalar2_def, dotProduct, Fin.sum_univ_two, grad2_zero, grad2_one,
    ← pdDir_zero, ← pdDir_one, hξ,
    pdDir_sub 0 (pdDir 0 (fun z ↦ u z 1)) (pdDir 1 (fun z ↦ u z 0)) (hd 0 1) (hd 1 0),
    pdDir_sub 1 (pdDir 0 (fun z ↦ u z 1)) (pdDir 1 (fun z ↦ u z 0)) (hd 0 1) (hd 1 0),
    div2_def, ← pdDir_zero, ← pdDir_one, pdDir_comm hu0c 0 1 x, pdDir_comm hu1c 0 1 x]
  ring

/-- Curl of noise advection `∇ × ((σ · ∇) u) = (σ · ∇) ξ - [∇⊥ u, ∇σ]_F` for `C²` `u, σ`
with `∇ · σ = 0` at `x`. -/
theorem curl2_noise_advection {u σ : Vec2 → Vec2} (hu : ContDiff ℝ 2 u) (hσ : ContDiff ℝ 2 σ)
    {x : Vec2} (hdivσ : div2 σ x = 0) :
    curl2 (advectVec2 σ u) x =
      advectScalar2 σ (relativeVorticity u) x -
        frobeniusInner2 (perpGradMat2 u x) (gradMat2 σ x) := by
  have hu0c : ContDiff ℝ 2 (fun y ↦ u y 0) := contDiff_comp_vec2 hu 0
  have hu1c : ContDiff ℝ 2 (fun y ↦ u y 1) := contDiff_comp_vec2 hu 1
  have hσ0 : DifferentiableAt ℝ (fun y ↦ σ y 0) x := diffAt2 (contDiff_comp_vec2 hσ 0) x
  have hσ1 : DifferentiableAt ℝ (fun y ↦ σ y 1) x := diffAt2 (contDiff_comp_vec2 hσ 1) x
  have hd : ∀ i k : Fin 2, DifferentiableAt ℝ (pdDir i (fun y ↦ u y k)) x := fun i k ↦
    diffAt1 (contDiff_pdDir1 (contDiff_comp_vec2 hu k) i) x
  have hc : ∀ k : Fin 2, (fun y ↦ advectVec2 σ u y k) =
      fun y ↦ σ y 0 * pdDir 0 (fun z ↦ u z k) y + σ y 1 * pdDir 1 (fun z ↦ u z k) y := fun k ↦ by
    ext y; fin_cases k <;> simp [advectScalar2_def, dotProduct, Fin.sum_univ_two]
  have hξ : relativeVorticity u = fun y ↦ pdDir 0 (fun z ↦ u z 1) y - pdDir 1 (fun z ↦ u z 0) y :=
    funext (relativeVorticity_eq_pd u)
  rw [div2_def, ← pdDir_zero, ← pdDir_one] at hdivσ
  rw [curl2_def, hc 1, hc 0, ← pdDir_zero, ← pdDir_one,
    pdDir_add 0 (fun y ↦ σ y 0 * pdDir 0 (fun z ↦ u z 1) y)
      (fun y ↦ σ y 1 * pdDir 1 (fun z ↦ u z 1) y) (hσ0.mul (hd 0 1)) (hσ1.mul (hd 1 1)),
    pdDir_add 1 (fun y ↦ σ y 0 * pdDir 0 (fun z ↦ u z 0) y)
      (fun y ↦ σ y 1 * pdDir 1 (fun z ↦ u z 0) y) (hσ0.mul (hd 0 0)) (hσ1.mul (hd 1 0)),
    pdDir_mul 0 (fun y ↦ σ y 0) (pdDir 0 (fun z ↦ u z 1)) hσ0 (hd 0 1),
    pdDir_mul 0 (fun y ↦ σ y 1) (pdDir 1 (fun z ↦ u z 1)) hσ1 (hd 1 1),
    pdDir_mul 1 (fun y ↦ σ y 0) (pdDir 0 (fun z ↦ u z 0)) hσ0 (hd 0 0),
    pdDir_mul 1 (fun y ↦ σ y 1) (pdDir 1 (fun z ↦ u z 0)) hσ1 (hd 1 0),
    advectScalar2_def, dotProduct, Fin.sum_univ_two, grad2_zero, grad2_one,
    ← pdDir_zero, ← pdDir_one, hξ,
    pdDir_sub 0 (pdDir 0 (fun z ↦ u z 1)) (pdDir 1 (fun z ↦ u z 0)) (hd 0 1) (hd 1 0),
    pdDir_sub 1 (pdDir 0 (fun z ↦ u z 1)) (pdDir 1 (fun z ↦ u z 0)) (hd 0 1) (hd 1 0),
    frobeniusInner2_def, pdDir_comm hu0c 0 1 x, pdDir_comm hu1c 0 1 x]
  simp only [Fin.sum_univ_two, perpGradMat2_apply, gradMat2_apply, ↓reduceIte, one_ne_zero,
    ← pdDir_zero, ← pdDir_one]
  linear_combination (-pdDir 1 (fun y ↦ u y 0) x + pdDir 0 (fun y ↦ u y 1) x) * hdivσ

private lemma diffOp2_eq_sum {a : Vec2 → Mat2} {f : Vec2 → ℝ}
    (ha : ∀ i j : Fin 2, ContDiff ℝ 1 (fun y ↦ a y i j)) (hf : ContDiff ℝ 2 f) (x : Vec2) :
    diffOp2 a f x = ∑ i : Fin 2, ∑ j : Fin 2, pdDir i (fun y ↦ a y i j * pdDir j f y) x := by
  have haij : ∀ i j : Fin 2, DifferentiableAt ℝ (fun y ↦ a y i j) x :=
    fun i j ↦ diffAt1 (ha i j) x
  have hfj : ∀ j : Fin 2, DifferentiableAt ℝ (pdDir j f) x :=
    fun j ↦ diffAt1 (contDiff_pdDir1 hf j) x
  have h0 : (fun y ↦ (a y).mulVec (grad2 f y) 0) =
      fun y ↦ a y 0 0 * pdDir 0 f y + a y 0 1 * pdDir 1 f y := by
    ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (fun y ↦ (a y).mulVec (grad2 f y) 1) =
      fun y ↦ a y 1 0 * pdDir 0 f y + a y 1 1 * pdDir 1 f y := by
    ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [diffOp2_def, div2_def, h0, h1, ← pdDir_zero, ← pdDir_one,
    pdDir_add 0 (fun y ↦ a y 0 0 * pdDir 0 f y) (fun y ↦ a y 0 1 * pdDir 1 f y)
      ((haij 0 0).mul (hfj 0)) ((haij 0 1).mul (hfj 1)),
    pdDir_add 1 (fun y ↦ a y 1 0 * pdDir 0 f y) (fun y ↦ a y 1 1 * pdDir 1 f y)
      ((haij 1 0).mul (hfj 0)) ((haij 1 1).mul (hfj 1)),
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]

/-- Exact inhomogeneous tensor-diffusion curl commutator:
`∇ × (∇ · (a ∇u)) - ∇ · (a ∇ξ) = ∑_{i,j} ∂_{x_i} ((∇a_{ij}) × ∂_{x_j} u)` for componentwise `C²`
`a` and `C³` `u`. -/
theorem curl2_diffusion_commutator_inhomogeneous {a : Vec2 → Mat2} {u : Vec2 → Vec2}
    (ha : ∀ i j : Fin 2, ContDiff ℝ 2 (fun y ↦ a y i j)) (hu : ContDiff ℝ 3 u) (x : Vec2) :
    curl2 (vecDiffOp2 a u) x - diffOp2 a (relativeVorticity u) x =
      ∑ i : Fin 2, ∑ j : Fin 2,
        pdDir i (fun y ↦ cross2 (grad2 (fun z ↦ a z i j) y) (fun k ↦ gradMat2 u y j k)) x := by
  have hu0c : ContDiff ℝ 3 (fun y ↦ u y 0) := contDiff_comp_vec2 hu 0
  have hu1c : ContDiff ℝ 3 (fun y ↦ u y 1) := contDiff_comp_vec2 hu 1
  have ha1 : ∀ i j : Fin 2, ContDiff ℝ 1 (fun y ↦ a y i j) :=
    fun i j ↦ (ha i j).of_le (by norm_num)
  have hξc : ContDiff ℝ 2 (relativeVorticity u) := contDiff_relativeVorticity2 hu
  have hterm : ∀ i j : Fin 2,
      pdDir 0 (fun y ↦ pdDir i (fun z ↦ a z i j * pdDir j (fun w ↦ u w 1) z) y) x -
      pdDir 1 (fun y ↦ pdDir i (fun z ↦ a z i j * pdDir j (fun w ↦ u w 0) z) y) x -
      pdDir i (fun y ↦ a y i j * pdDir j (relativeVorticity u) y) x =
      pdDir i (fun y ↦ cross2 (grad2 (fun z ↦ a z i j) y) (fun k ↦ gradMat2 u y j k)) x := by
    intro i j
    rw [pdDir_comm ((ha i j).mul (contDiff_pdDir2 hu1c j)) 0 i x,
      pdDir_comm ((ha i j).mul (contDiff_pdDir2 hu0c j)) 1 i x]
    have hinner : ∀ y,
        pdDir 0 (fun z ↦ a z i j * pdDir j (fun w ↦ u w 1) z) y -
        pdDir 1 (fun z ↦ a z i j * pdDir j (fun w ↦ u w 0) z) y -
        a y i j * pdDir j (relativeVorticity u) y =
        cross2 (grad2 (fun z ↦ a z i j) y) (fun k ↦ gradMat2 u y j k) := by
      intro y
      have had : DifferentiableAt ℝ (fun z ↦ a z i j) y := diffAt2 (ha i j) y
      have hu1d : DifferentiableAt ℝ (pdDir j (fun w ↦ u w 1)) y :=
        diffAt2 (contDiff_pdDir2 hu1c j) y
      have hu0d : DifferentiableAt ℝ (pdDir j (fun w ↦ u w 0)) y :=
        diffAt2 (contDiff_pdDir2 hu0c j) y
      have hξeq : pdDir j (relativeVorticity u) y =
          pdDir 0 (pdDir j (fun w ↦ u w 1)) y - pdDir 1 (pdDir j (fun w ↦ u w 0)) y := by
        have hξf : relativeVorticity u =
            fun z ↦ pdDir 0 (fun w ↦ u w 1) z - pdDir 1 (fun w ↦ u w 0) z :=
          funext (relativeVorticity_eq_pd u)
        rw [hξf, pdDir_sub j (pdDir 0 (fun w ↦ u w 1)) (pdDir 1 (fun w ↦ u w 0))
          (diffAt1 (contDiff_pdDir1 (hu1c.of_le (by norm_num)) 0) y)
          (diffAt1 (contDiff_pdDir1 (hu0c.of_le (by norm_num)) 1) y),
          pdDir_comm (hu1c.of_le (by norm_num)) j 0 y,
          pdDir_comm (hu0c.of_le (by norm_num)) j 1 y]
      rw [pdDir_mul 0 (fun z ↦ a z i j) (pdDir j (fun w ↦ u w 1)) had hu1d,
        pdDir_mul 1 (fun z ↦ a z i j) (pdDir j (fun w ↦ u w 0)) had hu0d, hξeq, cross2_def,
        grad2_zero, grad2_one]
      simp only [gradMat2_apply, ← pdDir_zero, ← pdDir_one]
      fin_cases j <;> simp <;> ring
    have hd1 : DifferentiableAt ℝ (pdDir 0 (fun z ↦ a z i j * pdDir j (fun w ↦ u w 1) z)) x :=
      diffAt1 (contDiff_pdDir1 ((ha i j).mul (contDiff_pdDir2 hu1c j)) 0) x
    have hd0 : DifferentiableAt ℝ (pdDir 1 (fun z ↦ a z i j * pdDir j (fun w ↦ u w 0) z)) x :=
      diffAt1 (contDiff_pdDir1 ((ha i j).mul (contDiff_pdDir2 hu0c j)) 1) x
    have hda : DifferentiableAt ℝ (fun y ↦ a y i j * pdDir j (relativeVorticity u) y) x :=
      (diffAt2 (ha i j) x).mul (diffAt1 (contDiff_pdDir1 hξc j) x)
    have hcongr := congrArg (fun f ↦ pdDir i f x) (funext hinner)
    rw [pdDir_sub i
      (fun y ↦ pdDir 0 (fun z ↦ a z i j * pdDir j (fun w ↦ u w 1) z) y -
        pdDir 1 (fun z ↦ a z i j * pdDir j (fun w ↦ u w 0) z) y)
      (fun y ↦ a y i j * pdDir j (relativeVorticity u) y) (hd1.sub hd0) hda,
      pdDir_sub i (pdDir 0 (fun z ↦ a z i j * pdDir j (fun w ↦ u w 1) z))
      (pdDir 1 (fun z ↦ a z i j * pdDir j (fun w ↦ u w 0) z)) hd1 hd0] at hcongr
    exact hcongr
  have hc : ∀ k : Fin 2, (fun y ↦ vecDiffOp2 a u y k) =
      fun y ↦ ∑ i : Fin 2, ∑ j : Fin 2,
        pdDir i (fun z ↦ a z i j * pdDir j (fun w ↦ u w k) z) y := fun k ↦ by
    ext y; fin_cases k <;>
      simp [vecDiffOp2_zero, vecDiffOp2_one,
        diffOp2_eq_sum ha1 ((contDiff_comp_vec2 hu _).of_le (by norm_num)) y]
  have hd_term : ∀ k i j : Fin 2,
      DifferentiableAt ℝ (pdDir i (fun z ↦ a z i j * pdDir j (fun w ↦ u w k) z)) x := fun k i j ↦
    diffAt1 (contDiff_pdDir1 ((ha i j).mul (contDiff_pdDir2 (contDiff_comp_vec2 hu k) j)) i) x
  rw [curl2_def, hc 1, hc 0, diffOp2_eq_sum ha1 hξc x, ← pdDir_zero, ← pdDir_one,
    pdDir_sum4 0 _ (hd_term 1), pdDir_sum4 1 _ (hd_term 0)]
  simp only [Fin.sum_univ_two]
  have h00 := hterm 0 0; have h01 := hterm 0 1; have h10 := hterm 1 0; have h11 := hterm 1 1
  linarith

/-- Commutation of curl and anisotropic diffusion `∇ × (∇ · (a ∇u)) = ∇ · (a ∇ξ)` when the
quadratic variation tensor `a` is spatially homogeneous (`∀ y, a y = a₀`) and `u` is `C³`. -/
theorem curl2_diffusion_homogeneous {a : Vec2 → Mat2} {a₀ : Mat2} (ha : ∀ y, a y = a₀)
    {u : Vec2 → Vec2} (hu : ContDiff ℝ 3 u) (x : Vec2) :
    matDiv2 a x = 0 ∧ curl2 (vecDiffOp2 a u) x = diffOp2 a (relativeVorticity u) x := by
  have haconst : a = fun _ ↦ a₀ := funext ha
  have hdiv : matDiv2 a x = 0 := by
    ext i; fin_cases i
    all_goals simp [matDiv2_zero, matDiv2_one, haconst, ← pdDir_zero, ← pdDir_one, pdDir_const]
  refine ⟨hdiv, ?_⟩
  have hcomm := curl2_diffusion_commutator_inhomogeneous
    (fun i j ↦ by
      have hij : (fun y ↦ a y i j) = fun _ ↦ a₀ i j := by
        ext y; exact congrFun (congrFun (ha y) i) j
      rw [hij]; exact contDiff_const) hu x
  have hzero : ∀ i j : Fin 2,
      pdDir i (fun y ↦ cross2 (grad2 (fun z ↦ a z i j) y) (fun k ↦ gradMat2 u y j k)) x = 0 := by
    intro i j
    have hij : (fun z ↦ a z i j) = fun _ ↦ a₀ i j := by
      ext z; exact congrFun (congrFun (ha z) i) j
    have hfn : (fun y ↦ cross2 (grad2 (fun z ↦ a z i j) y) (fun k ↦ gradMat2 u y j k)) =
        fun _ ↦ (0 : ℝ) := by
      ext y; simp [hij, grad2_def, ← pdDir_zero, ← pdDir_one, pdDir_const, cross2_def]
    rw [hfn, pdDir_const]
  simp only [hzero, Finset.sum_const_zero] at hcomm
  linarith

private lemma pdDir_coord0 (i : Fin 2) (y : Vec2) :
    pdDir i (fun z : Vec2 ↦ z 0) y = if i = 0 then 1 else 0 := by
  have hd : HasFDerivAt (fun z : Vec2 ↦ z 0) (ContinuousLinearMap.proj 0) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  fin_cases i <;> simp [pdX_def, pdY_def, hd.fderiv]

private lemma pdDir_coord0_sq (i : Fin 2) (y : Vec2) :
    pdDir i (fun z : Vec2 ↦ z 0 ^ 2) y = if i = 0 then 2 * y 0 else 0 := by
  have hd : DifferentiableAt ℝ (fun z : Vec2 ↦ z 0) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
  have hsq : (fun z : Vec2 ↦ z 0 ^ 2) = fun z ↦ z 0 * z 0 := by ext z; ring
  rw [hsq, pdDir_mul i (fun z ↦ z 0) (fun z ↦ z 0) hd hd, pdDir_coord0]
  fin_cases i <;> simp; ring

/-- Polynomial counterexample showing that the second-derivative expression
`∑_{i,j} ∂_{x_i} ∂_{x_j} (∇a_{ij} × u)` differs by a factor of `2` from the exact commutator
`curl2 (vecDiffOp2 a u) - diffOp2 a ξ` for `a(x, y) = diag(x² / 2, 0)` and `u(x, y) = [0, x]ᵀ`. -/
theorem errata_eq51a_inhomogeneous_diffusion_counterexample :
    let a : Vec2 → Mat2 := fun y ↦ Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then (1 / 2 : ℝ) * y 0 ^ 2 else 0
    let u : Vec2 → Vec2 := fun y ↦ ![0, y 0]
    let x : Vec2 := ![0, 0]
    curl2 (vecDiffOp2 a u) x - diffOp2 a (relativeVorticity u) x = 1 ∧
      (∑ i : Fin 2, ∑ j : Fin 2,
        pdDir i (pdDir j (fun y ↦ cross2 (grad2 (fun z ↦ a z i j) y) (u y))) x) = 2 := by
  intro a u x
  have hd0 : ∀ y, DifferentiableAt ℝ (fun z : Vec2 ↦ z 0) y := fun y ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
  have hξ : relativeVorticity u = fun _ ↦ (1 : ℝ) := by
    ext y; rw [relativeVorticity_eq_pd, ← pdDir_zero, ← pdDir_one]
    have h1 : pdDir 0 (fun z ↦ u z 1) y = 1 := by simpa [u] using pdDir_coord0 0 y
    have h0 : pdDir 1 (fun z ↦ u z 0) y = 0 := by simpa [u] using pdDir_const 1 0 y
    rw [h1, h0]; ring
  have hdiffξ : diffOp2 a (relativeVorticity u) x = 0 := by
    rw [diffOp2_def, div2_def, hξ]
    have h0 : (fun y ↦ (a y).mulVec (grad2 (fun _ ↦ (1 : ℝ)) y) 0) = fun _ ↦ (0 : ℝ) := by
      ext y; simp [grad2_def, ← pdDir_zero, ← pdDir_one, pdDir_const, Matrix.mulVec, dotProduct]
    have h1 : (fun y ↦ (a y).mulVec (grad2 (fun _ ↦ (1 : ℝ)) y) 1) = fun _ ↦ (0 : ℝ) := by
      ext y; simp [grad2_def, ← pdDir_zero, ← pdDir_one, pdDir_const, Matrix.mulVec, dotProduct]
    rw [h0, h1, ← pdDir_zero, ← pdDir_one, pdDir_const, pdDir_const]; ring
  have hv0 : (fun y ↦ vecDiffOp2 a u y 0) = fun _ ↦ (0 : ℝ) := by
    ext y; rw [vecDiffOp2_zero, diffOp2_def, div2_def]
    have g0 : (fun z ↦ (a z).mulVec (grad2 (fun w ↦ u w 0) z) 0) = fun _ ↦ (0 : ℝ) := by
      ext z; simp [u, grad2_def, ← pdDir_zero, ← pdDir_one, pdDir_const, Matrix.mulVec, dotProduct]
    have g1 : (fun z ↦ (a z).mulVec (grad2 (fun w ↦ u w 0) z) 1) = fun _ ↦ (0 : ℝ) := by
      ext z; simp [u, grad2_def, ← pdDir_zero, ← pdDir_one, pdDir_const, Matrix.mulVec, dotProduct]
    rw [g0, g1, ← pdDir_zero, ← pdDir_one, pdDir_const, pdDir_const]; ring
  have hv1 : (fun y ↦ vecDiffOp2 a u y 1) = fun y ↦ y 0 := by
    ext y; rw [vecDiffOp2_one, diffOp2_def, div2_def]
    have g0 : (fun z ↦ (a z).mulVec (grad2 (fun w ↦ u w 1) z) 0) =
        fun z ↦ (1 / 2 : ℝ) * z 0 ^ 2 := by
      ext z
      have hu1x : pdDir 0 (fun w ↦ u w 1) z = 1 := by simpa [u] using pdDir_coord0 0 z
      have hu1y : pdDir 1 (fun w ↦ u w 1) z = 0 := by simpa [u] using pdDir_coord0 1 z
      simp [a, grad2_def, ← pdDir_zero, ← pdDir_one, hu1x, hu1y, Matrix.mulVec, dotProduct]
    have g1 : (fun z ↦ (a z).mulVec (grad2 (fun w ↦ u w 1) z) 1) = fun _ ↦ (0 : ℝ) := by
      ext z; simp [a, Matrix.mulVec, dotProduct]
    rw [g0, g1, ← pdDir_zero, ← pdDir_one,
      pdDir_const_mul 0 (1 / 2 : ℝ) (fun z : Vec2 ↦ z 0 ^ 2) ((hd0 y).pow 2),
      pdDir_coord0_sq 0 y, pdDir_const]
    simp
  refine ⟨?_, ?_⟩
  · rw [curl2_def, hv1, hv0, hdiffξ, ← pdDir_zero, ← pdDir_one, pdDir_coord0, pdDir_const]; simp
  · have hzero_ij : ∀ i j : Fin 2, ¬(i = 0 ∧ j = 0) →
        pdDir i (pdDir j (fun y ↦ cross2 (grad2 (fun z ↦ a z i j) y) (u y))) x = 0 := by
      intro i j hij
      have hfn : (fun y ↦ cross2 (grad2 (fun z ↦ a z i j) y) (u y)) = fun _ ↦ (0 : ℝ) := by
        ext y; simp [a, hij, grad2_def, ← pdDir_zero, ← pdDir_one, pdDir_const, cross2_def]
      have hinner : pdDir j (fun _ : Vec2 ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := funext (pdDir_const j 0)
      rw [hfn, hinner, pdDir_const]
    have h00_fn : (fun y ↦ cross2 (grad2 (fun z ↦ a z 0 0) y) (u y)) = fun y ↦ y 0 ^ 2 := by
      ext y
      have ha00 : (fun z ↦ a z 0 0) = fun z ↦ (1 / 2 : ℝ) * z 0 ^ 2 := by ext z; simp [a]
      have hax : pdDir 0 (fun z ↦ a z 0 0) y = y 0 := by
        rw [ha00, pdDir_const_mul 0 (1 / 2 : ℝ) (fun z : Vec2 ↦ z 0 ^ 2) ((hd0 y).pow 2),
          pdDir_coord0_sq 0 y]; simp
      have hay : pdDir 1 (fun z ↦ a z 0 0) y = 0 := by
        rw [ha00, pdDir_const_mul 1 (1 / 2 : ℝ) (fun z : Vec2 ↦ z 0 ^ 2) ((hd0 y).pow 2),
          pdDir_coord0_sq 1 y]; simp
      simp [cross2_def, grad2_zero, grad2_one, ← pdDir_zero, ← pdDir_one, hax, hay, u]; ring
    have h00_val : pdDir 0 (pdDir 0 (fun y ↦ cross2 (grad2 (fun z ↦ a z 0 0) y) (u y))) x = 2 := by
      have h1 : pdDir 0 (fun y : Vec2 ↦ y 0 ^ 2) = fun y ↦ 2 * y 0 := by
        ext y; simpa using pdDir_coord0_sq 0 y
      rw [h00_fn, h1, pdDir_const_mul 0 2 (fun z : Vec2 ↦ z 0) (hd0 x), pdDir_coord0 0 x]; simp
    simp only [Fin.sum_univ_two]
    rw [h00_val, hzero_ij 0 1 (by decide), hzero_ij 1 0 (by decide), hzero_ij 1 1 (by decide)]
    ring

/-! ### 4. Chain Rule for Inverse Water Thickness `h⁻¹` -/

/-- Chain rule for inverse water thickness `h⁻¹` under stochastic transport: if `h_t(x) > 0`
solves the RSW-LU mass equation `𝔻_t h + h (∇·u) dt = 0` with quadratic variation
`(σ · ∇h)² = (∇h)ᵀ a ∇h`, then `𝔻_t(h⁻¹) = h⁻¹ (∇·u) dt`. -/
theorem inv_height_stochTransport {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {u σ : ℝ≥0 → Ω → Vec2 → Vec2} {a : ℝ≥0 → Ω → Vec2 → Mat2}
    {h : ℝ≥0 → Ω → Vec2 → ℝ} {x : Vec2}
    (hh_mass : IsItoProcess ℱ W P (fun t ω ↦ h t ω x)
      (fun t ω ↦ -stoTransportDrift (u t ω) (a t ω) (h t ω) x - h t ω x * div2 (u t ω) x)
      (fun t ω ↦ -advectScalar2 (σ t ω) (h t ω) x))
    (hh_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < h t ω x)
    (hh_smooth : ∀ t ω, ContDiff ℝ 2 (h t ω))
    (hh_pos_pt : ∀ t ω y, 0 < h t ω y)
    (ha_smooth : ∀ t ω i j, ContDiff ℝ 1 (fun y ↦ a t ω y i j))
    (hqv : ∀ t ω, (advectScalar2 (σ t ω) (h t ω) x) ^ 2 =
      dotProduct (grad2 (h t ω) x) ((a t ω x).mulVec (grad2 (h t ω) x))) :
    IsItoProcess ℱ W P (fun t ω ↦ (h t ω x)⁻¹)
      (fun t ω ↦ -stoTransportDrift (u t ω) (a t ω) (fun y ↦ (h t ω y)⁻¹) x +
        (h t ω x)⁻¹ * div2 (u t ω) x)
      (fun t ω ↦ -advectScalar2 (σ t ω) (fun y ↦ (h t ω y)⁻¹) x) := by
  have hF : ContDiffOn ℝ 2 (fun y : ℝ ↦ y⁻¹) (Set.Ioi 0) :=
    (contDiffOn_inv (𝕜 := ℝ) (n := 2)).mono fun _ hy ↦ ne_of_gt hy
  have hito := hh_mass.comp_contDiffOn isOpen_Ioi hF measurable_inv hh_pos
  have hd2 : ∀ y : ℝ, y ≠ 0 → deriv (deriv (fun z : ℝ ↦ z⁻¹)) y = 2 * (y ^ 3)⁻¹ := by
    intro y hy
    have heq : deriv (fun z : ℝ ↦ z⁻¹) = fun z : ℝ ↦ -(z ^ 2)⁻¹ := funext fun _ ↦ deriv_inv
    rw [heq]
    have h1 : HasDerivAt (fun z : ℝ ↦ -(z ^ 2)⁻¹) (-(-(2 * y ^ 1) / (y ^ 2) ^ 2)) y :=
      ((hasDerivAt_pow 2 y).inv (pow_ne_zero 2 hy)).neg
    rw [h1.deriv]; field_simp [hy]
  have hgrad_inv : ∀ t ω y,
      grad2 (fun z ↦ (h t ω z)⁻¹) y = -((h t ω y) ^ 2)⁻¹ • grad2 (h t ω) y := by
    intro t ω y
    ext i; fin_cases i <;>
      simp [grad2_zero, grad2_one, ← pdDir_zero, ← pdDir_one,
        pdDir_inv _ _ (diffAt2 (hh_smooth t ω) y) (ne_of_gt (hh_pos_pt t ω y))]
  have hdrift_eq : (fun t ω ↦
      deriv (fun z : ℝ ↦ z⁻¹) (h t ω x) *
        (-stoTransportDrift (u t ω) (a t ω) (h t ω) x - h t ω x * div2 (u t ω) x) +
      (1 / 2) * deriv (deriv (fun z : ℝ ↦ z⁻¹)) (h t ω x) *
        (-advectScalar2 (σ t ω) (h t ω) x) ^ 2) =
      fun t ω ↦ -stoTransportDrift (u t ω) (a t ω) (fun y ↦ (h t ω y)⁻¹) x +
        (h t ω x)⁻¹ * div2 (u t ω) x := by
    ext t ω
    have hpos : h t ω x ≠ 0 := ne_of_gt (hh_pos_pt t ω x)
    have hhs := hh_smooth t ω
    have hhd : DifferentiableAt ℝ (h t ω) x := diffAt2 hhs x
    have hinv_c : ContDiff ℝ 2 (fun y ↦ (h t ω y)⁻¹) := hhs.inv fun y ↦ ne_of_gt (hh_pos_pt t ω y)
    have hdiff_inv : diffOp2 (a t ω) (fun y ↦ (h t ω y)⁻¹) x =
        -((h t ω x) ^ 2)⁻¹ * diffOp2 (a t ω) (h t ω) x +
          2 * ((h t ω x) ^ 3)⁻¹ *
            dotProduct (grad2 (h t ω) x) ((a t ω x).mulVec (grad2 (h t ω) x)) := by
      rw [diffOp2_eq_sum (ha_smooth t ω) hinv_c x, diffOp2_eq_sum (ha_smooth t ω) hhs x]
      have hterm : ∀ i j : Fin 2,
          pdDir i (fun y ↦ a t ω y i j * pdDir j (fun z ↦ (h t ω z)⁻¹) y) x =
          -((h t ω x) ^ 2)⁻¹ * pdDir i (fun y ↦ a t ω y i j * pdDir j (h t ω) y) x +
            2 * ((h t ω x) ^ 3)⁻¹ * (pdDir i (h t ω) x * (a t ω x i j * pdDir j (h t ω) x)) := by
        intro i j
        have heq : (fun y ↦ a t ω y i j * pdDir j (fun z ↦ (h t ω z)⁻¹) y) =
            fun y ↦ -((h t ω y ^ 2)⁻¹) * (a t ω y i j * pdDir j (h t ω) y) := by
          ext y; rw [pdDir_inv j _ (diffAt2 hhs y) (ne_of_gt (hh_pos_pt t ω y))]; ring
        have hflux : DifferentiableAt ℝ (fun y ↦ a t ω y i j * pdDir j (h t ω) y) x :=
          (diffAt1 (ha_smooth t ω i j) x).mul (diffAt1 (contDiff_pdDir1 hhs j) x)
        have hinv2 : DifferentiableAt ℝ (fun y ↦ -((h t ω y ^ 2)⁻¹)) x :=
          ((hhd.pow 2).inv (pow_ne_zero 2 hpos)).neg
        rw [heq, pdDir_mul i _ _ hinv2 hflux, pdDir_inv_sq i _ hhd hpos]; ring
      simp only [hterm, Fin.sum_univ_two, dotProduct, Matrix.mulVec, grad2_zero, grad2_one,
        ← pdDir_zero, ← pdDir_one]
      ring
    rw [deriv_inv, hd2 (h t ω x) hpos, neg_sq, hqv t ω,
      stoTransportDrift_def, stoTransportDrift_def, advectScalar2_def, advectScalar2_def,
      hgrad_inv t ω x, hdiff_inv, dotProduct_smul, smul_eq_mul]
    field_simp [hpos]; ring
  have hdiff_eq : (fun t ω ↦
      deriv (fun z : ℝ ↦ z⁻¹) (h t ω x) * (-advectScalar2 (σ t ω) (h t ω) x)) =
      fun t ω ↦ -advectScalar2 (σ t ω) (fun y ↦ (h t ω y)⁻¹) x := by
    ext t ω
    rw [deriv_inv, advectScalar2_def, advectScalar2_def, hgrad_inv t ω x, dotProduct_smul,
      smul_eq_mul]
    ring
  rwa [hdrift_eq, hdiff_eq] at hito

/-! ### 5. Product Rule for Stochastic Transport and PV Evolution -/

private lemma isItoProcess_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ σ : ℝ≥0 → Ω → ℝ} (c : ℝ) (hX : IsItoProcess ℱ W P X μ σ) :
    IsItoProcess ℱ W P (fun t ω ↦ c * X t ω) (fun t ω ↦ c * μ t ω) (fun t ω ↦ c * σ t ω) := by
  have hlin : ContDiff ℝ 2 (fun y : ℝ ↦ c * y) := contDiff_const.mul contDiff_id
  have hito := hX.comp_contDiff hlin
  have hd1 : deriv (fun y : ℝ ↦ c * y) = fun _ : ℝ ↦ c := by ext y; simp
  have hd2 : deriv (fun _ : ℝ ↦ c) = fun _ : ℝ ↦ (0 : ℝ) := by ext y; simp
  simp only [hd1] at hito; simp only [hd2] at hito; simpa using hito

private lemma isItoProcess_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X₁ μ₁ σ₁ X₂ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoProcess ℱ W P X₁ μ₁ σ₁) (h₂ : IsItoProcess ℱ W P X₂ μ₂ σ₂) :
    IsItoProcess ℱ W P (fun t ω ↦ X₁ t ω * X₂ t ω)
      (fun t ω ↦ X₁ t ω * μ₂ t ω + X₂ t ω * μ₁ t ω + σ₁ t ω * σ₂ t ω)
      (fun t ω ↦ X₁ t ω * σ₂ t ω + X₂ t ω * σ₁ t ω) := by
  have hsq : ContDiff ℝ 2 (fun y : ℝ ↦ y ^ 2) := contDiff_id.pow 2
  have hd1 : deriv (fun y : ℝ ↦ y ^ 2) = fun y : ℝ ↦ 2 * y := by ext y; simp
  have hd2 : deriv (fun y : ℝ ↦ 2 * y) = fun _ : ℝ ↦ (2 : ℝ) := by ext y; simp
  have h12 := (h₁.add h₂).comp_contDiff hsq
  have h1s := h₁.comp_contDiff hsq
  have h2s := h₂.comp_contDiff hsq
  simp only [hd1] at h12 h1s h2s; simp only [hd2] at h12 h1s h2s
  have hpol := isItoProcess_const_mul (1 / 2 : ℝ)
    (h12.add ((isItoProcess_const_mul (-1 : ℝ) h1s).add (isItoProcess_const_mul (-1 : ℝ) h2s)))
  simp only [Pi.add_apply] at hpol
  have hX : (fun t ω ↦ (1 / 2 : ℝ) * ((X₁ t ω + X₂ t ω) ^ 2 +
      (-1 * (X₁ t ω) ^ 2 + -1 * (X₂ t ω) ^ 2))) = fun t ω ↦ X₁ t ω * X₂ t ω := by
    ext t ω; ring
  have hμ : (fun t ω ↦ (1 / 2 : ℝ) *
      ((2 * (X₁ t ω + X₂ t ω) * (μ₁ t ω + μ₂ t ω) + (1 / 2) * 2 * (σ₁ t ω + σ₂ t ω) ^ 2) +
        (-1 * (2 * X₁ t ω * μ₁ t ω + (1 / 2) * 2 * (σ₁ t ω) ^ 2) +
          -1 * (2 * X₂ t ω * μ₂ t ω + (1 / 2) * 2 * (σ₂ t ω) ^ 2)))) =
      fun t ω ↦ X₁ t ω * μ₂ t ω + X₂ t ω * μ₁ t ω + σ₁ t ω * σ₂ t ω := by
    ext t ω; ring
  have hσ : (fun t ω ↦ (1 / 2 : ℝ) *
      (2 * (X₁ t ω + X₂ t ω) * (σ₁ t ω + σ₂ t ω) +
        (-1 * (2 * X₁ t ω * σ₁ t ω) + -1 * (2 * X₂ t ω * σ₂ t ω)))) =
      fun t ω ↦ X₁ t ω * σ₂ t ω + X₂ t ω * σ₁ t ω := by
    ext t ω; ring
  rwa [hX, hμ, hσ] at hpol

private lemma stoTransportDrift_mul {u : Vec2 → Vec2} {a : Vec2 → Mat2} {θ ζ : Vec2 → ℝ}
    (hθ : ContDiff ℝ 2 θ) (hζ : ContDiff ℝ 2 ζ)
    (ha : ∀ i j : Fin 2, ContDiff ℝ 1 (fun y ↦ a y i j))
    (hasymm : ∀ x, (a x).IsSymm) (x : Vec2) :
    stoTransportDrift u a (fun y ↦ θ y * ζ y) x =
      θ x * stoTransportDrift u a ζ x + ζ x * stoTransportDrift u a θ x -
        dotProduct (grad2 θ x) ((a x).mulVec (grad2 ζ x)) := by
  have hθd : DifferentiableAt ℝ θ x := diffAt2 hθ x
  have hζd : DifferentiableAt ℝ ζ x := diffAt2 hζ x
  have hgrad_mul : grad2 (fun y ↦ θ y * ζ y) x = θ x • grad2 ζ x + ζ x • grad2 θ x := by
    ext i; fin_cases i <;>
      simp [grad2_zero, grad2_one, ← pdDir_zero, ← pdDir_one, pdDir_mul _ θ ζ hθd hζd]
  have hdiff_mul : diffOp2 a (fun y ↦ θ y * ζ y) x =
      θ x * diffOp2 a ζ x + ζ x * diffOp2 a θ x +
        2 * dotProduct (grad2 θ x) ((a x).mulVec (grad2 ζ x)) := by
    rw [diffOp2_eq_sum ha (hθ.mul hζ) x, diffOp2_eq_sum ha hζ x, diffOp2_eq_sum ha hθ x]
    have hterm : ∀ i j : Fin 2,
        pdDir i (fun y ↦ a y i j * pdDir j (fun z ↦ θ z * ζ z) y) x =
        θ x * pdDir i (fun y ↦ a y i j * pdDir j ζ y) x +
          ζ x * pdDir i (fun y ↦ a y i j * pdDir j θ y) x +
          (pdDir i θ x * (a x i j * pdDir j ζ x) + pdDir i ζ x * (a x i j * pdDir j θ x)) := by
      intro i j
      have heq : (fun y ↦ a y i j * pdDir j (fun z ↦ θ z * ζ z) y) =
          fun y ↦ θ y * (a y i j * pdDir j ζ y) + ζ y * (a y i j * pdDir j θ y) := by
        ext y; rw [pdDir_mul j θ ζ (diffAt2 hθ y) (diffAt2 hζ y)]; ring
      have hfζ : DifferentiableAt ℝ (fun y ↦ a y i j * pdDir j ζ y) x :=
        (diffAt1 (ha i j) x).mul (diffAt1 (contDiff_pdDir1 hζ j) x)
      have hfθ : DifferentiableAt ℝ (fun y ↦ a y i j * pdDir j θ y) x :=
        (diffAt1 (ha i j) x).mul (diffAt1 (contDiff_pdDir1 hθ j) x)
      rw [heq, pdDir_add i (fun y ↦ θ y * (a y i j * pdDir j ζ y))
          (fun y ↦ ζ y * (a y i j * pdDir j θ y)) (hθd.mul hfζ) (hζd.mul hfθ),
        pdDir_mul i θ (fun y ↦ a y i j * pdDir j ζ y) hθd hfζ,
        pdDir_mul i ζ (fun y ↦ a y i j * pdDir j θ y) hζd hfθ]
      ring
    have hsym : a x 1 0 = a x 0 1 := congrFun (congrFun (hasymm x) 0) 1
    simp only [hterm, Fin.sum_univ_two, dotProduct, Matrix.mulVec, grad2_zero, grad2_one,
      ← pdDir_zero, ← pdDir_one, hsym]
    ring
  rw [stoTransportDrift_def, stoTransportDrift_def, stoTransportDrift_def,
    advectScalar2_def, advectScalar2_def, advectScalar2_def,
    hgrad_mul, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    hdiff_mul]
  ring

/-- Product rule for stochastic transport equations: if `𝔻_t θ = Θ dt` and
`𝔻_t ζ = Z dt + Σ dW_t`, then
`𝔻_t (θ ζ) = θ 𝔻_t ζ + ζ 𝔻_t θ - d⟨∫ σ_s dW_s · ∇θ, ∫ Σ dW_s⟩_t`, where the Itô quadratic
covariation `(σ · ∇θ)(σ · ∇ζ)` cancels `-½ (2 (∇θ)ᵀ a ∇ζ)` from `-½ ∇ · (a ∇(θζ))`. -/
theorem stochTransport_mul_rule {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {u σ : ℝ≥0 → Ω → Vec2 → Vec2} {a : ℝ≥0 → Ω → Vec2 → Mat2}
    {θ ζ : ℝ≥0 → Ω → Vec2 → ℝ} {Θ Z «Σ» : ℝ≥0 → Ω → ℝ} {x : Vec2}
    (hθ : IsItoProcess ℱ W P (fun t ω ↦ θ t ω x)
      (fun t ω ↦ -stoTransportDrift (u t ω) (a t ω) (θ t ω) x + Θ t ω)
      (fun t ω ↦ -advectScalar2 (σ t ω) (θ t ω) x))
    (hζ : IsItoProcess ℱ W P (fun t ω ↦ ζ t ω x)
      (fun t ω ↦ -stoTransportDrift (u t ω) (a t ω) (ζ t ω) x + Z t ω)
      (fun t ω ↦ -advectScalar2 (σ t ω) (ζ t ω) x + «Σ» t ω))
    (hθ_smooth : ∀ t ω, ContDiff ℝ 2 (θ t ω))
    (hζ_smooth : ∀ t ω, ContDiff ℝ 2 (ζ t ω))
    (ha_smooth : ∀ t ω i j, ContDiff ℝ 1 (fun y ↦ a t ω y i j))
    (ha_symm : ∀ t ω y, (a t ω y).IsSymm)
    (hqv : ∀ t ω, advectScalar2 (σ t ω) (θ t ω) x * advectScalar2 (σ t ω) (ζ t ω) x =
      dotProduct (grad2 (θ t ω) x) ((a t ω x).mulVec (grad2 (ζ t ω) x))) :
    IsItoProcess ℱ W P (fun t ω ↦ θ t ω x * ζ t ω x)
      (fun t ω ↦ -stoTransportDrift (u t ω) (a t ω) (fun y ↦ θ t ω y * ζ t ω y) x +
        θ t ω x * Z t ω + ζ t ω x * Θ t ω - advectScalar2 (σ t ω) (θ t ω) x * «Σ» t ω)
      (fun t ω ↦ -advectScalar2 (σ t ω) (fun y ↦ θ t ω y * ζ t ω y) x +
        θ t ω x * «Σ» t ω) := by
  have hmul := isItoProcess_mul hθ hζ
  have hdrift_eq : (fun t ω ↦
      θ t ω x * (-stoTransportDrift (u t ω) (a t ω) (ζ t ω) x + Z t ω) +
      ζ t ω x * (-stoTransportDrift (u t ω) (a t ω) (θ t ω) x + Θ t ω) +
      (-advectScalar2 (σ t ω) (θ t ω) x) * (-advectScalar2 (σ t ω) (ζ t ω) x + «Σ» t ω)) =
      fun t ω ↦ -stoTransportDrift (u t ω) (a t ω) (fun y ↦ θ t ω y * ζ t ω y) x +
        θ t ω x * Z t ω + ζ t ω x * Θ t ω - advectScalar2 (σ t ω) (θ t ω) x * «Σ» t ω := by
    ext t ω
    have hst := stoTransportDrift_mul (u := u t ω) (hθ_smooth t ω) (hζ_smooth t ω)
      (ha_smooth t ω) (ha_symm t ω) x
    have hcov := hqv t ω; linarith
  have hdiff_eq : (fun t ω ↦
      θ t ω x * (-advectScalar2 (σ t ω) (ζ t ω) x + «Σ» t ω) +
      ζ t ω x * (-advectScalar2 (σ t ω) (θ t ω) x)) =
      fun t ω ↦ -advectScalar2 (σ t ω) (fun y ↦ θ t ω y * ζ t ω y) x +
        θ t ω x * «Σ» t ω := by
    ext t ω
    rw [advectScalar2_def, advectScalar2_def, advectScalar2_def]
    simp only [dotProduct, Fin.sum_univ_two, grad2_zero, grad2_one, ← pdDir_zero, ← pdDir_one,
      pdDir_mul _ (θ t ω) (ζ t ω) (diffAt2 (hθ_smooth t ω) x) (diffAt2 (hζ_smooth t ω) x)]
    ring
  rwa [hdrift_eq, hdiff_eq] at hmul

/-- Exact cancellation of the horizontal divergence stretching terms in the potential vorticity
drift. -/
theorem pv_drift_stretching_cancellation (f₀ : ℝ) (u : Vec2 → Vec2) (h : Vec2 → ℝ) (x : Vec2) :
    (h x)⁻¹ * (-absoluteVorticity f₀ u x * div2 u x) +
      absoluteVorticity f₀ u x * ((h x)⁻¹ * div2 u x) = 0 := by ring

/-- Stochastic evolution of potential vorticity `q = (ξ + f₀) / h` under spatially homogeneous
noise:
`𝔻_t q = h⁻¹ [∇⊥ u, ∇σ dW_t]_F - d⟨∫ σ_s dW_s · ∇(h⁻¹), ∫ [∇⊥ u, ∇σ_s dW_s]_F⟩_t`. -/
theorem pv_evolution_homogeneous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {f₀ : ℝ}
    {u σ : ℝ≥0 → Ω → Vec2 → Vec2} {a : ℝ≥0 → Ω → Vec2 → Mat2}
    {h : ℝ≥0 → Ω → Vec2 → ℝ} {x : Vec2}
    (hh_mass : IsItoProcess ℱ W P (fun t ω ↦ h t ω x)
      (fun t ω ↦ -stoTransportDrift (u t ω) (a t ω) (h t ω) x - h t ω x * div2 (u t ω) x)
      (fun t ω ↦ -advectScalar2 (σ t ω) (h t ω) x))
    (hξ_vort : IsItoProcess ℱ W P (fun t ω ↦ absoluteVorticity f₀ (u t ω) x)
      (fun t ω ↦ -stoTransportDrift (u t ω) (a t ω) (absoluteVorticity f₀ (u t ω)) x -
        absoluteVorticity f₀ (u t ω) x * div2 (u t ω) x)
      (fun t ω ↦ -advectScalar2 (σ t ω) (absoluteVorticity f₀ (u t ω)) x +
        frobeniusInner2 (perpGradMat2 (u t ω) x) (gradMat2 (σ t ω) x)))
    (hh_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < h t ω x)
    (hh_smooth : ∀ t ω, ContDiff ℝ 2 (h t ω))
    (hh_pos_pt : ∀ t ω y, 0 < h t ω y)
    (hu_smooth : ∀ t ω, ContDiff ℝ 3 (u t ω))
    (ha_smooth : ∀ t ω i j, ContDiff ℝ 1 (fun y ↦ a t ω y i j))
    (ha_symm : ∀ t ω y, (a t ω y).IsSymm)
    (hqv_h : ∀ t ω, (advectScalar2 (σ t ω) (h t ω) x) ^ 2 =
      dotProduct (grad2 (h t ω) x) ((a t ω x).mulVec (grad2 (h t ω) x)))
    (hqv_hξ : ∀ t ω,
      advectScalar2 (σ t ω) (h t ω) x * advectScalar2 (σ t ω) (relativeVorticity (u t ω)) x =
        dotProduct (grad2 (h t ω) x) ((a t ω x).mulVec (grad2 (relativeVorticity (u t ω)) x))) :
    IsItoProcess ℱ W P (fun t ω ↦ potentialVorticity f₀ (u t ω) (h t ω) x)
      (fun t ω ↦ -stoTransportDrift (u t ω) (a t ω) (potentialVorticity f₀ (u t ω) (h t ω)) x -
        advectScalar2 (σ t ω) (fun y ↦ (h t ω y)⁻¹) x *
          frobeniusInner2 (perpGradMat2 (u t ω) x) (gradMat2 (σ t ω) x))
      (fun t ω ↦ -advectScalar2 (σ t ω) (potentialVorticity f₀ (u t ω) (h t ω)) x +
        (h t ω x)⁻¹ * frobeniusInner2 (perpGradMat2 (u t ω) x) (gradMat2 (σ t ω) x)) := by
  have hinv := inv_height_stochTransport hh_mass hh_pos hh_smooth hh_pos_pt ha_smooth hqv_h
  have hinv_smooth : ∀ t ω, ContDiff ℝ 2 (fun y ↦ (h t ω y)⁻¹) := fun t ω ↦
    (hh_smooth t ω).inv fun y ↦ ne_of_gt (hh_pos_pt t ω y)
  have hξ_smooth : ∀ t ω, ContDiff ℝ 2 (absoluteVorticity f₀ (u t ω)) := fun t ω ↦
    contDiff_absoluteVorticity2 f₀ (hu_smooth t ω)
  have hqv_prod : ∀ t ω,
      advectScalar2 (σ t ω) (fun y ↦ (h t ω y)⁻¹) x *
        advectScalar2 (σ t ω) (absoluteVorticity f₀ (u t ω)) x =
      dotProduct (grad2 (fun y ↦ (h t ω y)⁻¹) x)
        ((a t ω x).mulVec (grad2 (absoluteVorticity f₀ (u t ω)) x)) := by
    intro t ω
    have hgrad_inv : grad2 (fun y ↦ (h t ω y)⁻¹) x = -((h t ω x) ^ 2)⁻¹ • grad2 (h t ω) x := by
      ext i; fin_cases i <;>
        simp [grad2_zero, grad2_one, ← pdDir_zero, ← pdDir_one,
          pdDir_inv _ _ (diffAt2 (hh_smooth t ω) x) (ne_of_gt (hh_pos_pt t ω x))]
    have hbase := hqv_hξ t ω
    rw [advectScalar2_def, advectScalar2_def] at hbase
    simp only [grad2_absoluteVorticity f₀ ((hu_smooth t ω).of_le (by norm_num)) x,
      advectScalar2_def, hgrad_inv, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [mul_assoc (-((h t ω x) ^ 2)⁻¹), hbase]
  have hprod := stochTransport_mul_rule hinv hξ_vort hinv_smooth hξ_smooth
    ha_smooth ha_symm hqv_prod
  have hq_fn : (fun t ω ↦ (h t ω x)⁻¹ * absoluteVorticity f₀ (u t ω) x) =
      fun t ω ↦ potentialVorticity f₀ (u t ω) (h t ω) x := by
    ext t ω; exact (potentialVorticity_eq_mul_inv f₀ (u t ω) (h t ω) x).symm
  have hq_y : ∀ t ω, (fun y ↦ (h t ω y)⁻¹ * absoluteVorticity f₀ (u t ω) y) =
      potentialVorticity f₀ (u t ω) (h t ω) := fun t ω ↦
    funext fun y ↦ (potentialVorticity_eq_mul_inv f₀ (u t ω) (h t ω) y).symm
  have hdrift_eq : (fun t ω ↦
      -stoTransportDrift (u t ω) (a t ω) (fun y ↦ (h t ω y)⁻¹ * absoluteVorticity f₀ (u t ω) y) x +
      (h t ω x)⁻¹ * -(absoluteVorticity f₀ (u t ω) x * div2 (u t ω) x) +
      absoluteVorticity f₀ (u t ω) x * ((h t ω x)⁻¹ * div2 (u t ω) x) -
      advectScalar2 (σ t ω) (fun y ↦ (h t ω y)⁻¹) x *
        frobeniusInner2 (perpGradMat2 (u t ω) x) (gradMat2 (σ t ω) x)) =
      fun t ω ↦ -stoTransportDrift (u t ω) (a t ω) (potentialVorticity f₀ (u t ω) (h t ω)) x -
        advectScalar2 (σ t ω) (fun y ↦ (h t ω y)⁻¹) x *
          frobeniusInner2 (perpGradMat2 (u t ω) x) (gradMat2 (σ t ω) x) := by
    ext t ω; rw [hq_y t ω]; ring
  have hdiff_eq : (fun t ω ↦
      -advectScalar2 (σ t ω) (fun y ↦ (h t ω y)⁻¹ * absoluteVorticity f₀ (u t ω) y) x +
      (h t ω x)⁻¹ * frobeniusInner2 (perpGradMat2 (u t ω) x) (gradMat2 (σ t ω) x)) =
      fun t ω ↦ -advectScalar2 (σ t ω) (potentialVorticity f₀ (u t ω) (h t ω)) x +
        (h t ω x)⁻¹ * frobeniusInner2 (perpGradMat2 (u t ω) x) (gradMat2 (σ t ω) x) := by
    ext t ω; rw [hq_y t ω]
  rwa [hq_fn, hdrift_eq, hdiff_eq] at hprod

/-- Gradient matrix invariance under scalar rescaling and uniform spatial translation: if
`σ(y) = c • u(y) + v₀` for a `C¹` velocity field `u`, then `∇σ(x) = c • ∇u(x)`. -/
theorem gradMat2_smul_add_const (c : ℝ) (v₀ : Vec2) {u : Vec2 → Vec2} (hu : ContDiff ℝ 1 u)
    (x : Vec2) :
    gradMat2 (fun y ↦ c • u y + v₀) x = c • gradMat2 u x := by
  ext i j
  have huj : DifferentiableAt ℝ (fun y ↦ u y j) x := diffAt1 (contDiff_comp_vec2 hu j) x
  have hcomp : (fun y ↦ (c • u y + v₀) j) = fun y ↦ c * u y j + v₀ j := by ext y; simp
  simp only [gradMat2_apply, Matrix.smul_apply, smul_eq_mul, hcomp, ← pdDir_zero, ← pdDir_one]
  split_ifs
  · rw [pdDir_add 0 (fun y ↦ c * u y j) (fun _ ↦ v₀ j) (huj.const_mul c) (differentiableAt_const _),
      pdDir_const_mul 0 c (fun y ↦ u y j) huj, pdDir_const, add_zero]
  · rw [pdDir_add 1 (fun y ↦ c * u y j) (fun _ ↦ v₀ j) (huj.const_mul c) (differentiableAt_const _),
      pdDir_const_mul 1 c (fun y ↦ u y j) huj, pdDir_const, add_zero]

/-- Vanishing of the Frobenius vorticity-noise production `[∇⊥ u, ∇σ]_F = 0` when `∇σ = c • ∇u`. -/
theorem frobeniusInner2_perpGradMat2_of_aligned (c : ℝ) {u σ : Vec2 → Vec2}
    (halign : ∀ x, gradMat2 σ x = c • gradMat2 u x) (x : Vec2) :
    frobeniusInner2 (perpGradMat2 u x) (gradMat2 σ x) = 0 := by
  rw [halign x, frobeniusInner2_smul_right, frobeniusInner2_perpGradMat2_gradMat2, mul_zero]

/-- Path-wise potential vorticity conservation (`𝔻_t q = 0`) under spatially homogeneous noise
aligned with the velocity field up to a spatially uniform vector field (`∇σ_t(x) = c_t • ∇u_t(x)`).
-/
theorem pv_pathwise_conserved_of_aligned_noise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {f₀ : ℝ}
    {u σ : ℝ≥0 → Ω → Vec2 → Vec2} {a : ℝ≥0 → Ω → Vec2 → Mat2}
    {h : ℝ≥0 → Ω → Vec2 → ℝ} {c : ℝ≥0 → Ω → ℝ} {x : Vec2}
    (hh_mass : IsItoProcess ℱ W P (fun t ω ↦ h t ω x)
      (fun t ω ↦ -stoTransportDrift (u t ω) (a t ω) (h t ω) x - h t ω x * div2 (u t ω) x)
      (fun t ω ↦ -advectScalar2 (σ t ω) (h t ω) x))
    (hξ_vort : IsItoProcess ℱ W P (fun t ω ↦ absoluteVorticity f₀ (u t ω) x)
      (fun t ω ↦ -stoTransportDrift (u t ω) (a t ω) (absoluteVorticity f₀ (u t ω)) x -
        absoluteVorticity f₀ (u t ω) x * div2 (u t ω) x)
      (fun t ω ↦ -advectScalar2 (σ t ω) (absoluteVorticity f₀ (u t ω)) x +
        frobeniusInner2 (perpGradMat2 (u t ω) x) (gradMat2 (σ t ω) x)))
    (hh_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < h t ω x)
    (hh_smooth : ∀ t ω, ContDiff ℝ 2 (h t ω))
    (hh_pos_pt : ∀ t ω y, 0 < h t ω y)
    (hu_smooth : ∀ t ω, ContDiff ℝ 3 (u t ω))
    (ha_smooth : ∀ t ω i j, ContDiff ℝ 1 (fun y ↦ a t ω y i j))
    (ha_symm : ∀ t ω y, (a t ω y).IsSymm)
    (hqv_h : ∀ t ω, (advectScalar2 (σ t ω) (h t ω) x) ^ 2 =
      dotProduct (grad2 (h t ω) x) ((a t ω x).mulVec (grad2 (h t ω) x)))
    (hqv_hξ : ∀ t ω,
      advectScalar2 (σ t ω) (h t ω) x * advectScalar2 (σ t ω) (relativeVorticity (u t ω)) x =
        dotProduct (grad2 (h t ω) x) ((a t ω x).mulVec (grad2 (relativeVorticity (u t ω)) x)))
    (halign : ∀ t ω y, gradMat2 (σ t ω) y = c t ω • gradMat2 (u t ω) y) :
    IsStochTransported ℱ W P u σ a
      (fun t ω y ↦ potentialVorticity f₀ (u t ω) (h t ω) y) x := by
  have hpv := pv_evolution_homogeneous hh_mass hξ_vort hh_pos hh_smooth hh_pos_pt
    hu_smooth ha_smooth ha_symm hqv_h hqv_hξ
  have hzero : ∀ t ω,
      frobeniusInner2 (perpGradMat2 (u t ω) x) (gradMat2 (σ t ω) x) = 0 := fun t ω ↦
    frobeniusInner2_perpGradMat2_of_aligned (c t ω) (halign t ω) x
  rw [isStochTransported_iff]; simpa [hzero] using hpv

/-- Flux-form conservation of mean potential vorticity: for homogeneous incompressible noise
(`∇ · a = 0`) and non-divergent flow (`∇ · u = 0`), the stochastic transport drift of a `C²`
scalar field `q̄` (such as `𝔼[q]`) is an exact spatial divergence `∇ · (q̄ u - ½ a ∇q̄)`. -/
theorem mean_pv_flux_conservation {u : Vec2 → Vec2} (hu : ContDiff ℝ 1 u)
    {qBar : Vec2 → ℝ} (hq : ContDiff ℝ 2 qBar) {a : Vec2 → Mat2}
    (ha_smooth : ∀ i j : Fin 2, ContDiff ℝ 1 (fun y ↦ a y i j)) {x : Vec2}
    (ha_div : matDiv2 a x = 0) (hu_div : div2 u x = 0) :
    stoTransportDrift u a qBar x =
      div2 (fun y ↦ qBar y • u y - (1 / 2 : ℝ) • (a y).mulVec (grad2 qBar y)) x := by
  have hqd : DifferentiableAt ℝ qBar x := diffAt2 hq x
  have hu0 : DifferentiableAt ℝ (fun y ↦ u y 0) x := diffAt1 (contDiff_comp_vec2 hu 0) x
  have hu1 : DifferentiableAt ℝ (fun y ↦ u y 1) x := diffAt1 (contDiff_comp_vec2 hu 1) x
  have hflux : ∀ k : Fin 2, DifferentiableAt ℝ (fun y ↦ (a y).mulVec (grad2 qBar y) k) x := by
    intro k
    have heq : (fun y ↦ (a y).mulVec (grad2 qBar y) k) =
        fun y ↦ a y k 0 * pdDir 0 qBar y + a y k 1 * pdDir 1 qBar y := by
      ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]; exact ((diffAt1 (ha_smooth k 0) x).mul (diffAt1 (contDiff_pdDir1 hq 0) x)).add
      ((diffAt1 (ha_smooth k 1) x).mul (diffAt1 (contDiff_pdDir1 hq 1) x))
  have hc0 : (fun y ↦ (qBar y • u y - (1 / 2 : ℝ) • (a y).mulVec (grad2 qBar y)) 0) =
      fun y ↦ qBar y * u y 0 - (1 / 2 : ℝ) * ((a y).mulVec (grad2 qBar y) 0) := by ext y; simp
  have hc1 : (fun y ↦ (qBar y • u y - (1 / 2 : ℝ) • (a y).mulVec (grad2 qBar y)) 1) =
      fun y ↦ qBar y * u y 1 - (1 / 2 : ℝ) * ((a y).mulVec (grad2 qBar y) 1) := by ext y; simp
  have hadv_eq : advectScalar2 (fun y ↦ u y - (1 / 2 : ℝ) • matDiv2 a y) qBar x =
      advectScalar2 u qBar x := by rw [advectScalar2_def, advectScalar2_def]; simp [ha_div]
  rw [stoTransportDrift_def, hadv_eq, diffOp2_def,
    div2_def (fun y ↦ qBar y • u y - (1 / 2 : ℝ) • (a y).mulVec (grad2 qBar y)) x,
    hc0, hc1, ← pdDir_zero, ← pdDir_one,
    pdDir_sub 0 (fun y ↦ qBar y * u y 0) (fun y ↦ (1 / 2 : ℝ) * ((a y).mulVec (grad2 qBar y) 0))
      (hqd.mul hu0) ((hflux 0).const_mul (1 / 2 : ℝ)),
    pdDir_sub 1 (fun y ↦ qBar y * u y 1) (fun y ↦ (1 / 2 : ℝ) * ((a y).mulVec (grad2 qBar y) 1))
      (hqd.mul hu1) ((hflux 1).const_mul (1 / 2 : ℝ)),
    pdDir_mul 0 qBar (fun y ↦ u y 0) hqd hu0, pdDir_mul 1 qBar (fun y ↦ u y 1) hqd hu1,
    pdDir_const_mul 0 (1 / 2 : ℝ) (fun y ↦ (a y).mulVec (grad2 qBar y) 0) (hflux 0),
    pdDir_const_mul 1 (1 / 2 : ℝ) (fun y ↦ (a y).mulVec (grad2 qBar y) 1) (hflux 1),
    advectScalar2_def, dotProduct, Fin.sum_univ_two, grad2_zero, grad2_one,
    div2_def (fun y ↦ (a y).mulVec (grad2 qBar y)) x]
  rw [div2_def, ← pdDir_zero, ← pdDir_one] at hu_div
  simp only [← pdDir_zero, ← pdDir_one]
  linear_combination -(qBar x) * hu_div

end Papers.arxiv_2304_10183
