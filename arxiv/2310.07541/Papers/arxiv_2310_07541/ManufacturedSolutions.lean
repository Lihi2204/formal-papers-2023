/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis P. A. Papadopoulos, Timon S.
   Gutleb, Richard M. Slevinsky, Sheehan Olver, "Building Hierarchies of Semiclassical Jacobi
   Polynomials for Spectral Methods in Annuli", arXiv:2310.07541v2,
   https://arxiv.org/abs/2310.07541v2, DOI: https://doi.org/10.1137/23m160846x. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Exact Manufactured Solutions for Planar Disk and Annular Poisson and Helmholtz Benchmarks

Formalization of the manufactured solutions and discontinuous-coefficient PDE benchmarks from
`annulus-ops.tex` (Section 7) on `EuclideanSpace ℝ (Fin 2)` under
standard Lean axioms.

## Main declarations

* Gaussian bump (`eq:manufactured-gaussian`): `gaussianBump`, `gaussianBumpPoissonRHS`,
  `contDiff_gaussianBump`, `gradient_gaussianBump`, `laplacian_gaussianBump_eq`.
* Radial factor (`sec:disc-data`, `eq:u-element`): `radialJumpCoeff`, `radialPiecewiseFactor`,
  `radialPiecewiseFactorDeriv`, `radialPiecewiseFactor_one_eq_zero`,
  `continuous_radialPiecewiseFactor`, `contDiff_one_radialPiecewiseFactor`,
  `contDiffOn_one_radialPiecewiseFactor`, `contDiff_one_radialPiecewiseFactor_norm`,
  `laplacian_radialPiecewiseFactor_norm_eq`.
* Manufactured solution (`eq:spectral-poisson`, `eq:spectral-helmholtz`, `eq:f-element1`,
  `eq:f-element2`): `multiGaussianEnvelope`, `laplacian_multiGaussianEnvelope`,
  `piecewiseManufacturedSol`, `contDiff_one_piecewiseManufacturedSol`,
  `printedPiecewisePoissonRHS`, `printedPiecewiseHelmholtzRHS`, `repairedPiecewisePoissonRHS`,
  `repairedPiecewiseHelmholtzRHS`, `laplacian_piecewiseManufacturedSol_eq`,
  `laplacian_add_helmholtz_piecewiseManufacturedSol_eq`.
* Benchmarks & discrepancy repairs (`sec:disc-data`, `sec:example:disc-ann`): `diskDataD`,
  `diskDataA`, `diskDataB`, `diskDataC`, `annulusDataD`, `annulusDataA`, `annulusDataB`,
  `annulusDataC`, `laplacian_piecewiseManufacturedSol_ne_printedPiecewisePoissonRHS`,
  `laplacian_add_helmholtz_ne_printedPiecewiseHelmholtzRHS`, `diskData_outer_witness`,
  `diskData_boundary_witness`, `annulusData_helmholtz_witness`.

## Source correspondence

`annulus-ops.tex` (`arXiv:2310.07541v2`): `eq:manufactured-gaussian`
(Section 7.2), `sec:disc-data`/`eq:u-element`/`eq:spectral-poisson`/`eq:spectral-helmholtz`/
`eq:f-element1`/`eq:f-element2` (Section 7.3), `sec:example:disc-ann` (Section 7.4).

## Formalization notes

* Missing radial factor and cross-gradient terms (Section 7.3, forcing definitions $f_1$ and
  $f_2$, lines 1859–1869): the printed formula for $f_1$ writes $(\Delta G) + \kappa(r) G$,
  omitting $\psi(r)$ on $\Delta G$ and $2 \langle \nabla G, \nabla \psi \rangle$, which propagates
  to $f_2$; refuted at $p = 0$ for the disk benchmark parameters and repaired via the product rule
  for $\Delta(G \cdot \psi)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_07541

open Filter InnerProductSpace Laplacian
open scoped Gradient RealInnerProductSpace Topology

/-! ### Private Euclidean space helpers -/

private lemma finrank_euclideanSpace_fin_two :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
  finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)
private lemma norm_sq_sub_euclideanSpace_fin_two (p : EuclideanSpace ℝ (Fin 2)) (b c : ℝ) :
    ‖p - !₂[b, c]‖ ^ 2 = (p 0 - b) ^ 2 + (p 1 - c) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
private lemma norm_sq_euclideanSpace_fin_two (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
private lemma inner_sub_self_euclideanSpace_fin_two (p : EuclideanSpace ℝ (Fin 2)) (b c : ℝ) :
    ⟪p - !₂[b, c], p⟫_ℝ = (p 0 - b) * p 0 + (p 1 - c) * p 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma norm_vec2_zero {x : ℝ} (hx : 0 ≤ x) :
    ‖(!₂[x, 0] : EuclideanSpace ℝ (Fin 2))‖ = x := by
  have hsq : ‖(!₂[x, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = x ^ 2 := by
    rw [norm_sq_euclideanSpace_fin_two]; simp
  nlinarith [norm_nonneg (!₂[x, 0] : EuclideanSpace ℝ (Fin 2))]
private lemma hasGradientAt_norm_of_ne {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    HasGradientAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ ‖q‖) (‖p‖⁻¹ • p) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert TauCeti.hasFDerivAt_norm_of_ne hp using 1; ext v; simp

/-! ### Modified Gaussian bump -/

/-- The modified Gaussian bump `u(x, y) = exp(-a ((x - b)^2 + (y - c)^2))` on `ℝ²`. -/
def gaussianBump (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-a * ((p 0 - b) ^ 2 + (p 1 - c) ^ 2))

theorem gaussianBump_def (a b c : ℝ) :
    gaussianBump a b c = fun p ↦ Real.exp (-a * ((p 0 - b) ^ 2 + (p 1 - c) ^ 2)) := by rfl
@[simp, grind =] theorem gaussianBump_apply (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    gaussianBump a b c p = Real.exp (-a * ((p 0 - b) ^ 2 + (p 1 - c) ^ 2)) := by rfl
/-- `gaussianBump` is strictly positive everywhere on `ℝ²`. -/
theorem gaussianBump_pos (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    0 < gaussianBump a b c p := by
  rw [gaussianBump_apply]; exact Real.exp_pos _
/-- Coordinate-free form of `gaussianBump` in terms of `‖p - !₂[b, c]‖ ^ 2`. -/
theorem gaussianBump_eq_exp_neg_mul_norm_sq (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    gaussianBump a b c p = Real.exp (-a * ‖p - !₂[b, c]‖ ^ 2) := by
  rw [gaussianBump_apply, norm_sq_sub_euclideanSpace_fin_two]

/-- Exact planar Poisson right-hand side for `gaussianBump`. -/
def gaussianBumpPoissonRHS (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -4 * a * Real.exp (-a * ((p 0 - b) ^ 2 + (p 1 - c) ^ 2)) *
    (-a * (b ^ 2 - 2 * b * p 0 + c ^ 2 - 2 * c * p 1 + p 0 ^ 2 + p 1 ^ 2) + 1)

theorem gaussianBumpPoissonRHS_def (a b c : ℝ) :
    gaussianBumpPoissonRHS a b c = fun p ↦ -4 * a * Real.exp (-a * ((p 0 - b) ^ 2 +
      (p 1 - c) ^ 2)) * (-a * (b ^ 2 - 2 * b * p 0 + c ^ 2 - 2 * c * p 1 + p 0 ^ 2 +
      p 1 ^ 2) + 1) := by rfl
@[simp, grind =] theorem gaussianBumpPoissonRHS_apply (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    gaussianBumpPoissonRHS a b c p = -4 * a * Real.exp (-a * ((p 0 - b) ^ 2 +
      (p 1 - c) ^ 2)) * (-a * (b ^ 2 - 2 * b * p 0 + c ^ 2 - 2 * c * p 1 + p 0 ^ 2 +
      p 1 ^ 2) + 1) := by rfl

/-- `gaussianBump` is real-analytic (`C^ω`) on `ℝ²`. -/
theorem contDiff_gaussianBump (a b c : ℝ) : ContDiff ℝ ⊤ (gaussianBump a b c) := by
  rw [show gaussianBump a b c = fun p ↦ Real.exp (-a * ‖p - !₂[b, c]‖ ^ 2) from
    funext (gaussianBump_eq_exp_neg_mul_norm_sq a b c)]
  exact Real.contDiff_exp.comp
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))

/-- Exact gradient relation for `gaussianBump` at `p`. -/
theorem hasGradientAt_gaussianBump (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (gaussianBump a b c) ((-2 * a * gaussianBump a b c p) • (p - !₂[b, c])) p := by
  have hfn : gaussianBump a b c =
      (fun s : ℝ ↦ Real.exp (-a * s)) ∘ (fun q : EuclideanSpace ℝ (Fin 2) ↦ ‖q - !₂[b, c]‖ ^ 2) :=
    funext fun q ↦ gaussianBump_eq_exp_neg_mul_norm_sq a b c q
  have hmul : HasDerivAt (fun s : ℝ ↦ -a * s) (-a) (‖p - !₂[b, c]‖ ^ 2) :=
    ((hasDerivAt_id (‖p - !₂[b, c]‖ ^ 2)).const_mul (-a)).congr_deriv (mul_one _)
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s)) (-a * Real.exp (-a * ‖p - !₂[b, c]‖ ^ 2))
      ((fun q : EuclideanSpace ℝ (Fin 2) ↦ ‖q - !₂[b, c]‖ ^ 2) p) :=
    ((Real.hasDerivAt_exp (-a * ‖p - !₂[b, c]‖ ^ 2)).comp _ hmul).congr_deriv (mul_comm _ _)
  have hcomp := HasDerivAt.comp_hasGradientAt (g := fun q : EuclideanSpace ℝ (Fin 2) ↦
    ‖q - !₂[b, c]‖ ^ 2) h1 (TauCeti.hasGradientAt_norm_sq_sub !₂[b, c] p)
  have hvec : (-a * Real.exp (-a * ‖p - !₂[b, c]‖ ^ 2)) • ((2 : ℝ) • (p - !₂[b, c])) =
      (-2 * a * gaussianBump a b c p) • (p - !₂[b, c]) := by
    rw [smul_smul, gaussianBump_eq_exp_neg_mul_norm_sq]; congr 1; ring
  rwa [hvec, ← hfn] at hcomp

/-- Gradient of `gaussianBump` at `p`. -/
theorem gradient_gaussianBump (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ∇ (gaussianBump a b c) p = (-2 * a * gaussianBump a b c p) • (p - !₂[b, c]) :=
  (hasGradientAt_gaussianBump a b c p).gradient

/-- Exact planar Laplacian of `gaussianBump`: `Δ (gaussianBump a b c) p = gaussianBumpPoissonRHS a
b c p`. -/
theorem laplacian_gaussianBump_eq (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (gaussianBump a b c) p = gaussianBumpPoissonRHS a b c p := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (-a * s)
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y - !₂[b, c]‖ ^ 2
  have hF : ContDiffAt ℝ 2 F (q p) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hq : ContDiffAt ℝ 2 q p := ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
  have hd1 : ∀ s, deriv F s = -a * Real.exp (-a * s) := fun s ↦
    (((Real.hasDerivAt_exp (-a * s)).comp s (((hasDerivAt_id s).const_mul (-a)).congr_deriv
      (mul_one _))).congr_deriv (mul_comm _ _)).deriv
  have hd2 : deriv (deriv F) (q p) = a ^ 2 * Real.exp (-a * q p) := by
    rw [show deriv F = fun s ↦ -a * Real.exp (-a * s) from funext hd1]
    exact (((Real.hasDerivAt_exp (-a * q p)).comp (q p) (((hasDerivAt_id (q p)).const_mul
      (-a)).congr_deriv (mul_one _))).const_mul (-a)).deriv.trans (by ring)
  have hΔq : Δ q p = 4 := by
    rw [show q = fun y ↦ ‖y + (-!₂[b, c])‖ ^ 2 from funext fun y ↦ by simp only [q, sub_eq_add_neg],
      TauCeti.laplacian_comp_add_right (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) (-!₂[b, c])]
    dsimp only; rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin_two]; norm_num
  have hgradq : ‖∇ q p‖ ^ 2 = 4 * q p := by
    rw [show q = fun y ↦ ‖y - !₂[b, c]‖ ^ 2 from rfl, TauCeti.gradient_norm_sq_sub,
      norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; norm_num [q]
  rw [show gaussianBump a b c = F ∘ q from
      funext fun y ↦ gaussianBump_eq_exp_neg_mul_norm_sq a b c y,
    hF.laplacian_comp hq, hd2, hd1, hΔq, hgradq]
  dsimp only [q]; rw [norm_sq_sub_euclideanSpace_fin_two, gaussianBumpPoissonRHS_apply]; ring

/-! ### Discontinuous radial coefficient and piecewise radial factor -/

/-- Piecewise constant radial jump coefficient `κ(r)` (`κ₀` for `r ≤ ρ`, `κ₁` for `r > ρ`). -/
def radialJumpCoeff (ρ κ₀ κ₁ r : ℝ) : ℝ := if r ≤ ρ then κ₀ else κ₁

theorem radialJumpCoeff_def (ρ κ₀ κ₁ : ℝ) :
    radialJumpCoeff ρ κ₀ κ₁ = fun r ↦ if r ≤ ρ then κ₀ else κ₁ := by rfl
@[simp, grind =] theorem radialJumpCoeff_apply (ρ κ₀ κ₁ r : ℝ) :
    radialJumpCoeff ρ κ₀ κ₁ r = if r ≤ ρ then κ₀ else κ₁ := by rfl
theorem radialJumpCoeff_of_le {ρ : ℝ} (κ₀ κ₁ : ℝ) {r : ℝ} (hr : r ≤ ρ) :
    radialJumpCoeff ρ κ₀ κ₁ r = κ₀ := by simp [hr]
theorem radialJumpCoeff_of_lt {ρ : ℝ} (κ₀ κ₁ : ℝ) {r : ℝ} (hr : r < ρ) :
    radialJumpCoeff ρ κ₀ κ₁ r = κ₀ := radialJumpCoeff_of_le κ₀ κ₁ hr.le
theorem radialJumpCoeff_of_gt {ρ : ℝ} (κ₀ κ₁ : ℝ) {r : ℝ} (hr : ρ < r) :
    radialJumpCoeff ρ κ₀ κ₁ r = κ₁ := by simp [not_le.mpr hr]

/-- The `C¹`-matched piecewise radial factor `ψ(r)` with `Δψ = κ` off `r = ρ` and `ψ(1) = 0`. -/
def radialPiecewiseFactor (ρ κ₀ κ₁ r : ℝ) : ℝ :=
  if r ≤ ρ then
    κ₀ * r ^ 2 / 4 + (κ₁ - κ₀) * ρ ^ 2 / 4 - κ₁ / 4 + (κ₀ - κ₁) * ρ ^ 2 * Real.log ρ / 2
  else κ₁ * r ^ 2 / 4 - κ₁ / 4 + (κ₀ - κ₁) * ρ ^ 2 * Real.log r / 2

theorem radialPiecewiseFactor_def (ρ κ₀ κ₁ : ℝ) :
    radialPiecewiseFactor ρ κ₀ κ₁ = fun r ↦ if r ≤ ρ then
        κ₀ * r ^ 2 / 4 + (κ₁ - κ₀) * ρ ^ 2 / 4 - κ₁ / 4 + (κ₀ - κ₁) * ρ ^ 2 * Real.log ρ / 2
      else κ₁ * r ^ 2 / 4 - κ₁ / 4 + (κ₀ - κ₁) * ρ ^ 2 * Real.log r / 2 := by rfl
@[simp, grind =] theorem radialPiecewiseFactor_apply (ρ κ₀ κ₁ r : ℝ) :
    radialPiecewiseFactor ρ κ₀ κ₁ r = if r ≤ ρ then
        κ₀ * r ^ 2 / 4 + (κ₁ - κ₀) * ρ ^ 2 / 4 - κ₁ / 4 + (κ₀ - κ₁) * ρ ^ 2 * Real.log ρ / 2
      else κ₁ * r ^ 2 / 4 - κ₁ / 4 + (κ₀ - κ₁) * ρ ^ 2 * Real.log r / 2 := by rfl
theorem radialPiecewiseFactor_of_le {ρ : ℝ} (κ₀ κ₁ : ℝ) {r : ℝ} (hr : r ≤ ρ) :
    radialPiecewiseFactor ρ κ₀ κ₁ r = κ₀ * r ^ 2 / 4 + (κ₁ - κ₀) * ρ ^ 2 / 4 - κ₁ / 4 +
      (κ₀ - κ₁) * ρ ^ 2 * Real.log ρ / 2 := by simp [hr]
theorem radialPiecewiseFactor_of_lt {ρ : ℝ} (κ₀ κ₁ : ℝ) {r : ℝ} (hr : r < ρ) :
    radialPiecewiseFactor ρ κ₀ κ₁ r = κ₀ * r ^ 2 / 4 + (κ₁ - κ₀) * ρ ^ 2 / 4 - κ₁ / 4 +
      (κ₀ - κ₁) * ρ ^ 2 * Real.log ρ / 2 := radialPiecewiseFactor_of_le κ₀ κ₁ hr.le
theorem radialPiecewiseFactor_of_gt {ρ : ℝ} (κ₀ κ₁ : ℝ) {r : ℝ} (hr : ρ < r) :
    radialPiecewiseFactor ρ κ₀ κ₁ r =
      κ₁ * r ^ 2 / 4 - κ₁ / 4 + (κ₀ - κ₁) * ρ ^ 2 * Real.log r / 2 := by simp [not_le.mpr hr]
private lemma radialPiecewiseFactor_at_radius (ρ κ₀ κ₁ : ℝ) :
    κ₀ * ρ ^ 2 / 4 + (κ₁ - κ₀) * ρ ^ 2 / 4 - κ₁ / 4 + (κ₀ - κ₁) * ρ ^ 2 * Real.log ρ / 2 =
      κ₁ * ρ ^ 2 / 4 - κ₁ / 4 + (κ₀ - κ₁) * ρ ^ 2 * Real.log ρ / 2 := by ring

/-- At `r = ρ`, `radialPiecewiseFactor` agrees with its outer branch expression. -/
theorem radialPiecewiseFactor_eq_outer_at_radius (ρ κ₀ κ₁ : ℝ) :
    radialPiecewiseFactor ρ κ₀ κ₁ ρ =
      κ₁ * ρ ^ 2 / 4 - κ₁ / 4 + (κ₀ - κ₁) * ρ ^ 2 * Real.log ρ / 2 := by
  rw [radialPiecewiseFactor_of_le κ₀ κ₁ le_rfl]; ring

/-- Radial derivative `ψ'(r)` of `radialPiecewiseFactor`. -/
def radialPiecewiseFactorDeriv (ρ κ₀ κ₁ r : ℝ) : ℝ :=
  if r ≤ ρ then κ₀ * r / 2 else κ₁ * r / 2 + (κ₀ - κ₁) * ρ ^ 2 / (2 * r)

theorem radialPiecewiseFactorDeriv_def (ρ κ₀ κ₁ : ℝ) :
    radialPiecewiseFactorDeriv ρ κ₀ κ₁ = fun r ↦
      if r ≤ ρ then κ₀ * r / 2 else κ₁ * r / 2 + (κ₀ - κ₁) * ρ ^ 2 / (2 * r) := by rfl
@[simp, grind =] theorem radialPiecewiseFactorDeriv_apply (ρ κ₀ κ₁ r : ℝ) :
    radialPiecewiseFactorDeriv ρ κ₀ κ₁ r =
      if r ≤ ρ then κ₀ * r / 2 else κ₁ * r / 2 + (κ₀ - κ₁) * ρ ^ 2 / (2 * r) := by rfl
private lemma radialPiecewiseFactorDeriv_at_radius {ρ : ℝ} (hρ : ρ ≠ 0) (κ₀ κ₁ : ℝ) :
    κ₁ * ρ / 2 + (κ₀ - κ₁) * ρ ^ 2 / (2 * ρ) = κ₀ * ρ / 2 := by field_simp; ring

/-- Homogeneous Dirichlet boundary condition `ψ(1) = 0` for `ρ ≤ 1`. -/
theorem radialPiecewiseFactor_one_eq_zero {ρ : ℝ} (hρ : ρ ≤ 1) (κ₀ κ₁ : ℝ) :
    radialPiecewiseFactor ρ κ₀ κ₁ 1 = 0 := by
  rcases eq_or_lt_of_le hρ with rfl | hlt
  · simp; ring
  · rw [radialPiecewiseFactor_of_gt κ₀ κ₁ hlt, Real.log_one]; ring

/-- `p ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖p‖` vanishes on `Metric.sphere 0 1` for `ρ ≤ 1`. -/
theorem radialPiecewiseFactor_norm_eq_zero_of_mem_sphere {ρ : ℝ} (hρ : ρ ≤ 1) (κ₀ κ₁ : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    radialPiecewiseFactor ρ κ₀ κ₁ ‖p‖ = 0 := by
  rw [Metric.mem_sphere, dist_zero_right] at hp; rw [hp, radialPiecewiseFactor_one_eq_zero hρ]

/-- For `0 < ρ`, `radialPiecewiseFactor ρ κ₀ κ₁` is continuous on `ℝ`. -/
theorem continuous_radialPiecewiseFactor {ρ : ℝ} (hρ : 0 < ρ) (κ₀ κ₁ : ℝ) :
    Continuous (radialPiecewiseFactor ρ κ₀ κ₁) := by
  rw [radialPiecewiseFactor_def]
  refine continuous_if_le continuous_id continuous_const (by fun_prop) ?_ ?_
  · refine ((continuous_const.mul (continuous_id.pow 2) |>.div_const 4 |>.sub
      continuous_const).continuousOn).add ?_
    exact (continuousOn_const.mul (Real.continuousOn_log.mono fun r hr ↦
      ne_of_gt (lt_of_lt_of_le hρ hr))).div_const 2
  · intro r hr; subst hr; exact radialPiecewiseFactor_at_radius r κ₀ κ₁

/-- For `0 < ρ`, `p ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖p‖` is continuous on `ℝ²`. -/
theorem continuous_radialPiecewiseFactor_norm {ρ : ℝ} (hρ : 0 < ρ) (κ₀ κ₁ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖p‖) :=
  (continuous_radialPiecewiseFactor hρ κ₀ κ₁).comp continuous_norm

private lemma hasDerivAt_radialOuter (ρ κ₀ κ₁ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ κ₁ * t ^ 2 / 4 - κ₁ / 4 + (κ₀ - κ₁) * ρ ^ 2 * Real.log t / 2)
      (κ₁ * r / 2 + (κ₀ - κ₁) * ρ ^ 2 / (2 * r)) r := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  refine ((((hsq.const_mul κ₁).div_const 4).sub_const (κ₁ / 4)).add
    (((Real.hasDerivAt_log hr.ne').const_mul ((κ₀ - κ₁) * ρ ^ 2)).div_const 2)).congr_deriv ?_
  rw [div_eq_mul_inv]; ring

private lemma radialPiecewiseFactor_norm_eventuallyEq_inner {ρ : ℝ} (κ₀ κ₁ : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ < ρ) :
    (fun q : EuclideanSpace ℝ (Fin 2) ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖q‖) =ᶠ[𝓝 p]
      (fun q ↦ (κ₀ / 4) • ‖q‖ ^ 2 +
        ((κ₁ - κ₀) * ρ ^ 2 / 4 - κ₁ / 4 + (κ₀ - κ₁) * ρ ^ 2 * Real.log ρ / 2)) := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hp] with q hq
  rw [radialPiecewiseFactor_of_lt κ₀ κ₁ hq, smul_eq_mul]; ring

/-- Derivative of `radialPiecewiseFactor` on `r < ρ`. -/
theorem hasDerivAt_radialPiecewiseFactor_of_lt {ρ κ₀ κ₁ r : ℝ} (hr : r < ρ) :
    HasDerivAt (radialPiecewiseFactor ρ κ₀ κ₁) (κ₀ * r / 2) r := by
  let c : ℝ := (κ₁ - κ₀) * ρ ^ 2 / 4 - κ₁ / 4 + (κ₀ - κ₁) * ρ ^ 2 * Real.log ρ / 2
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  refine ((((hsq.const_mul κ₀).div_const 4).congr_deriv (by ring)).add_const
    c).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Iio.mem_nhds hr] with t ht
  rw [radialPiecewiseFactor_of_lt κ₀ κ₁ ht]; dsimp only [c]; ring

/-- Derivative of `radialPiecewiseFactor` at the interface `r = ρ > 0`. -/
theorem hasDerivAt_radialPiecewiseFactor_at_radius {ρ : ℝ} (hρ : 0 < ρ) (κ₀ κ₁ : ℝ) :
    HasDerivAt (radialPiecewiseFactor ρ κ₀ κ₁) (κ₀ * ρ / 2) ρ := by
  let c : ℝ := (κ₁ - κ₀) * ρ ^ 2 / 4 - κ₁ / 4 + (κ₀ - κ₁) * ρ ^ 2 * Real.log ρ / 2
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * ρ) ρ := by simpa using hasDerivAt_pow 2 ρ
  have hfIn := (((hsq.const_mul κ₀).div_const 4).add_const c).congr_deriv (by ring : _ = κ₀ * ρ / 2)
  have hfOut := (hasDerivAt_radialOuter ρ κ₀ κ₁ hρ).congr_deriv
    (radialPiecewiseFactorDeriv_at_radius hρ.ne' κ₀ κ₁)
  have hLeft : HasDerivWithinAt (radialPiecewiseFactor ρ κ₀ κ₁) (κ₀ * ρ / 2) (Set.Iic ρ) ρ :=
    hfIn.hasDerivWithinAt.congr
      (fun t ht ↦ by rw [radialPiecewiseFactor_of_le κ₀ κ₁ ht]; dsimp only [c]; ring)
      (by rw [radialPiecewiseFactor_of_le κ₀ κ₁ le_rfl]; dsimp only [c]; ring)
  have hRight : HasDerivWithinAt (radialPiecewiseFactor ρ κ₀ κ₁) (κ₀ * ρ / 2) (Set.Ici ρ) ρ :=
    hfOut.hasDerivWithinAt.congr (fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | hlt
      · exact radialPiecewiseFactor_eq_outer_at_radius ρ κ₀ κ₁
      · exact radialPiecewiseFactor_of_gt κ₀ κ₁ hlt)
      (radialPiecewiseFactor_eq_outer_at_radius ρ κ₀ κ₁)
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := ρ)]; exact hLeft.union hRight

/-- Derivative of `radialPiecewiseFactor` on `ρ < r` (for `0 < ρ`). -/
theorem hasDerivAt_radialPiecewiseFactor_of_gt {ρ : ℝ} (hρ : 0 < ρ) (κ₀ κ₁ : ℝ) {r : ℝ}
    (hr : ρ < r) :
    HasDerivAt (radialPiecewiseFactor ρ κ₀ κ₁) (κ₁ * r / 2 + (κ₀ - κ₁) * ρ ^ 2 / (2 * r)) r := by
  refine (hasDerivAt_radialOuter ρ κ₀ κ₁ (hρ.trans hr)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
  exact radialPiecewiseFactor_of_gt κ₀ κ₁ ht

/-- For `0 < ρ`, `radialPiecewiseFactor` is differentiable everywhere with derivative
`radialPiecewiseFactorDeriv`. -/
theorem hasDerivAt_radialPiecewiseFactor {ρ : ℝ} (hρ : 0 < ρ) (κ₀ κ₁ r : ℝ) :
    HasDerivAt (radialPiecewiseFactor ρ κ₀ κ₁) (radialPiecewiseFactorDeriv ρ κ₀ κ₁ r) r := by
  rcases lt_trichotomy r ρ with hlt | rfl | hgt
  · simpa [radialPiecewiseFactorDeriv_apply, hlt.le] using
      hasDerivAt_radialPiecewiseFactor_of_lt (κ₀ := κ₀) (κ₁ := κ₁) hlt
  · simpa [radialPiecewiseFactorDeriv_apply] using
      hasDerivAt_radialPiecewiseFactor_at_radius hρ κ₀ κ₁
  · simpa [radialPiecewiseFactorDeriv_apply, not_le.mpr hgt] using
      hasDerivAt_radialPiecewiseFactor_of_gt hρ κ₀ κ₁ hgt

/-- For `0 < ρ`, `radialPiecewiseFactor ρ κ₀ κ₁` is `C¹` on `ℝ`. -/
theorem contDiff_one_radialPiecewiseFactor {ρ : ℝ} (hρ : 0 < ρ) (κ₀ κ₁ : ℝ) :
    ContDiff ℝ 1 (radialPiecewiseFactor ρ κ₀ κ₁) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_radialPiecewiseFactor hρ κ₀ κ₁ r).differentiableAt, ?_⟩
  rw [show deriv (radialPiecewiseFactor ρ κ₀ κ₁) = radialPiecewiseFactorDeriv ρ κ₀ κ₁ from
    funext fun r ↦ (hasDerivAt_radialPiecewiseFactor hρ κ₀ κ₁ r).deriv,
    radialPiecewiseFactorDeriv_def]
  refine continuous_if_le continuous_id continuous_const (by fun_prop) ?_ ?_
  · refine (continuous_const.mul continuous_id |>.div_const 2).continuousOn.add ?_
    exact ContinuousOn.div continuousOn_const (continuous_const.mul continuous_id).continuousOn
      fun r hr ↦ mul_ne_zero two_ne_zero (lt_of_lt_of_le hρ hr).ne'
  · intro r hr; subst hr; exact (radialPiecewiseFactorDeriv_at_radius hρ.ne' κ₀ κ₁).symm

/-- For `0 < ρ`, `radialPiecewiseFactor ρ κ₀ κ₁` is `C¹` on `(0, ∞)`. -/
theorem contDiffOn_one_radialPiecewiseFactor {ρ : ℝ} (hρ : 0 < ρ) (κ₀ κ₁ : ℝ) :
    ContDiffOn ℝ 1 (radialPiecewiseFactor ρ κ₀ κ₁) (Set.Ioi 0) :=
  (contDiff_one_radialPiecewiseFactor hρ κ₀ κ₁).contDiffOn

/-- For `0 < ρ`, `p ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖p‖` is globally `C¹` on `ℝ²`. -/
theorem contDiff_one_radialPiecewiseFactor_norm {ρ : ℝ} (hρ : 0 < ρ) (κ₀ κ₁ : ℝ) :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖p‖) := by
  refine contDiff_iff_contDiffAt.2 fun p ↦ ?_
  by_cases hp : p = 0
  · subst hp
    let c : ℝ := (κ₁ - κ₀) * ρ ^ 2 / 4 - κ₁ / 4 + (κ₀ - κ₁) * ρ ^ 2 * Real.log ρ / 2
    refine (((contDiff_norm_sq ℝ (n := 1)).const_smul (κ₀ / 4)).add
      (contDiff_const (c := c))).contDiffAt.congr_of_eventuallyEq
      (radialPiecewiseFactor_norm_eventuallyEq_inner κ₀ κ₁ (by simpa using hρ))
  · exact ((contDiff_one_radialPiecewiseFactor hρ κ₀ κ₁).contDiffAt).comp p (contDiffAt_norm ℝ hp)

/-- Gradient relation for `q ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖q‖` on `‖p‖ ≤ ρ`. -/
theorem hasGradientAt_radialPiecewiseFactor_norm_of_le {ρ : ℝ} (hρ : 0 < ρ) (κ₀ κ₁ : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ ρ) :
    HasGradientAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖q‖)
      ((κ₀ / 2) • p) p := by
  by_cases hp0 : p = 0
  · subst hp0
    let c : ℝ := (κ₁ - κ₀) * ρ ^ 2 / 4 - κ₁ / 4 + (κ₀ - κ₁) * ρ ^ 2 * Real.log ρ / 2
    refine (TauCeti.hasGradientAt_mul_norm_sq_add (κ₀ / 2) c 0).congr_of_eventuallyEq ?_
    filter_upwards [radialPiecewiseFactor_norm_eventuallyEq_inner κ₀ κ₁
      (by simpa using hρ)] with q hq
    rw [hq, smul_eq_mul]; dsimp only [c]; ring
  · have hcomp := (hasDerivAt_radialPiecewiseFactor hρ κ₀ κ₁ ‖p‖).comp_hasGradientAt
      (hasGradientAt_norm_of_ne hp0)
    have hvec : radialPiecewiseFactorDeriv ρ κ₀ κ₁ ‖p‖ • (‖p‖⁻¹ • p) = (κ₀ / 2) • p := by
      have hne : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp0
      simp only [radialPiecewiseFactorDeriv_apply, hp, ↓reduceIte, smul_smul]; congr 1; field_simp
    rwa [hvec] at hcomp

/-- Gradient relation for `q ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖q‖` on `ρ < ‖p‖`. -/
theorem hasGradientAt_radialPiecewiseFactor_norm_of_gt {ρ : ℝ} (hρ : 0 < ρ) (κ₀ κ₁ : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ρ < ‖p‖) :
    HasGradientAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖q‖)
      ((κ₁ / 2 + (κ₀ - κ₁) * ρ ^ 2 / (2 * ‖p‖ ^ 2)) • p) p := by
  have hp0 : p ≠ 0 := norm_pos_iff.mp (hρ.trans hp)
  have hcomp := (hasDerivAt_radialPiecewiseFactor hρ κ₀ κ₁ ‖p‖).comp_hasGradientAt
    (hasGradientAt_norm_of_ne hp0)
  have hvec : radialPiecewiseFactorDeriv ρ κ₀ κ₁ ‖p‖ • (‖p‖⁻¹ • p) =
      (κ₁ / 2 + (κ₀ - κ₁) * ρ ^ 2 / (2 * ‖p‖ ^ 2)) • p := by
    have hne : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp0
    simp only [radialPiecewiseFactorDeriv_apply, not_le.mpr hp, ↓reduceIte, smul_smul]
    congr 1; field_simp
  rwa [hvec] at hcomp

/-- Gradient of `q ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖q‖` on `‖p‖ ≤ ρ`. -/
theorem gradient_radialPiecewiseFactor_norm_of_le {ρ : ℝ} (hρ : 0 < ρ) (κ₀ κ₁ : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ ρ) :
    ∇ (fun q : EuclideanSpace ℝ (Fin 2) ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖q‖) p = (κ₀ / 2) • p :=
  (hasGradientAt_radialPiecewiseFactor_norm_of_le hρ κ₀ κ₁ hp).gradient

/-- Gradient of `q ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖q‖` on `ρ < ‖p‖`. -/
theorem gradient_radialPiecewiseFactor_norm_of_gt {ρ : ℝ} (hρ : 0 < ρ) (κ₀ κ₁ : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ρ < ‖p‖) :
    ∇ (fun q : EuclideanSpace ℝ (Fin 2) ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖q‖) p =
      (κ₁ / 2 + (κ₀ - κ₁) * ρ ^ 2 / (2 * ‖p‖ ^ 2)) • p :=
  (hasGradientAt_radialPiecewiseFactor_norm_of_gt hρ κ₀ κ₁ hp).gradient

private lemma contDiffAt_radialPiecewiseFactor_norm_of_lt {ρ : ℝ} (κ₀ κ₁ : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ < ρ) :
    ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖q‖) p := by
  let c : ℝ := (κ₁ - κ₀) * ρ ^ 2 / 4 - κ₁ / 4 + (κ₀ - κ₁) * ρ ^ 2 * Real.log ρ / 2
  exact (((contDiff_norm_sq ℝ (n := 2)).const_smul (κ₀ / 4)).add
    (contDiff_const (c := c))).contDiffAt.congr_of_eventuallyEq
    (radialPiecewiseFactor_norm_eventuallyEq_inner κ₀ κ₁ hp)

private lemma contDiffAt_radialPiecewiseFactor_norm_of_gt {ρ : ℝ} (hρ : 0 < ρ) (κ₀ κ₁ : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ρ < ‖p‖) :
    ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖q‖) p := by
  have hp0 : p ≠ 0 := norm_pos_iff.mp (hρ.trans hp)
  have hlog : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖q‖) p :=
    (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hp0)).comp p (contDiffAt_norm ℝ hp0)
  refine ((((contDiff_const (c := κ₁)).mul (contDiff_norm_sq ℝ)).div_const 4 |>.sub
      (contDiff_const (c := κ₁ / 4))).contDiffAt.add
      (((contDiffAt_const (c := (κ₀ - κ₁) * ρ ^ 2)).mul hlog).div_const
      2)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hp] with q hq
  exact radialPiecewiseFactor_of_gt κ₀ κ₁ hq

/-- Inside the open inner disk `‖p‖ < ρ`, `Δ (ψ ∘ ‖·‖) p = κ₀`. -/
theorem laplacian_radialPiecewiseFactor_norm_of_lt {ρ : ℝ} (κ₀ κ₁ : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ < ρ) :
    Δ (fun q : EuclideanSpace ℝ (Fin 2) ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖q‖) p = κ₀ := by
  let f1 : EuclideanSpace ℝ (Fin 2) → ℝ := (κ₀ / 4) • fun q ↦ ‖q‖ ^ 2
  let f2 : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun _ ↦ (κ₁ - κ₀) * ρ ^ 2 / 4 - κ₁ / 4 + (κ₀ - κ₁) * ρ ^ 2 * Real.log ρ / 2
  have h1 : ContDiffAt ℝ 2 f1 p := (contDiff_norm_sq ℝ (n := 2)).contDiffAt.const_smul (κ₀ / 4)
  rw [(laplacian_congr_nhds (radialPiecewiseFactor_norm_eventuallyEq_inner κ₀ κ₁ hp)).eq_of_nhds,
    show (fun q ↦ (κ₀ / 4) • ‖q‖ ^ 2 + ((κ₁ - κ₀) * ρ ^ 2 / 4 - κ₁ / 4 +
      (κ₀ - κ₁) * ρ ^ 2 * Real.log ρ / 2)) = f1 + f2 from rfl,
    h1.laplacian_add contDiffAt_const, laplacian_const, Pi.zero_apply, add_zero,
    laplacian_smul _ (contDiff_norm_sq ℝ (n := 2)).contDiffAt,
    TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin_two, smul_eq_mul]
  norm_num

/-- Outside the interface `ρ < ‖p‖` (for `0 < ρ`), `Δ (ψ ∘ ‖·‖) p = κ₁`. -/
theorem laplacian_radialPiecewiseFactor_norm_of_gt {ρ : ℝ} (hρ : 0 < ρ) (κ₀ κ₁ : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ρ < ‖p‖) :
    Δ (fun q : EuclideanSpace ℝ (Fin 2) ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖q‖) p = κ₁ := by
  have hp0 : p ≠ 0 := norm_pos_iff.mp (hρ.trans hp)
  let f1 : EuclideanSpace ℝ (Fin 2) → ℝ := (κ₁ / 4) • fun q ↦ ‖q‖ ^ 2
  let f2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -(κ₁ / 4)
  let f3 : EuclideanSpace ℝ (Fin 2) → ℝ := ((κ₀ - κ₁) * ρ ^ 2 / 2) • fun q ↦ Real.log ‖q‖
  have hev : (fun q : EuclideanSpace ℝ (Fin 2) ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖q‖) =ᶠ[𝓝 p]
      (f1 + f2) + f3 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hp] with q hq
    dsimp only [f1, f2, f3]
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      radialPiecewiseFactor_of_gt κ₀ κ₁ hq]; ring
  have h1 : ContDiffAt ℝ 2 f1 p := (contDiff_norm_sq ℝ (n := 2)).contDiffAt.const_smul (κ₁ / 4)
  have h2 : ContDiffAt ℝ 2 f2 p := contDiffAt_const
  have h12 : ContDiffAt ℝ 2 (f1 + f2) p := h1.add h2
  have hlog : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖q‖) p :=
    (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hp0)).comp p (contDiffAt_norm ℝ hp0)
  have h3 : ContDiffAt ℝ 2 f3 p := hlog.const_smul ((κ₀ - κ₁) * ρ ^ 2 / 2)
  rw [(laplacian_congr_nhds hev).eq_of_nhds, h12.laplacian_add h3, h1.laplacian_add h2,
    laplacian_const, Pi.zero_apply, add_zero,
    laplacian_smul _ (contDiff_norm_sq ℝ (n := 2)).contDiffAt, laplacian_smul _ hlog,
    TauCeti.laplacian_norm_sq, TauCeti.laplacian_log_norm_of_ne hp0,
    finrank_euclideanSpace_fin_two, smul_eq_mul, smul_eq_mul]
  norm_num

/-- Away from the jump circle `‖p‖ = ρ` (for `0 < ρ`), `Δ (ψ ∘ ‖·‖) p = κ(‖p‖)`. -/
theorem laplacian_radialPiecewiseFactor_norm_eq {ρ : ℝ} (hρ : 0 < ρ) (κ₀ κ₁ : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≠ ρ) :
    Δ (fun q : EuclideanSpace ℝ (Fin 2) ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖q‖) p =
      radialJumpCoeff ρ κ₀ κ₁ ‖p‖ := by
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · rw [laplacian_radialPiecewiseFactor_norm_of_lt κ₀ κ₁ hlt, radialJumpCoeff_of_lt κ₀ κ₁ hlt]
  · rw [laplacian_radialPiecewiseFactor_norm_of_gt hρ κ₀ κ₁ hgt, radialJumpCoeff_of_gt κ₀ κ₁ hgt]

/-! ### Multi-Gaussian envelope, piecewise manufactured solution, and repaired PDEs -/

/-- Finite linear combination of modified Gaussian bumps. -/
def multiGaussianEnvelope {ι : Type*} [Fintype ι] (d a b c : ι → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ∑ i : ι, d i * gaussianBump (a i) (b i) (c i) p

theorem multiGaussianEnvelope_def {ι : Type*} [Fintype ι] (d a b c : ι → ℝ) :
    multiGaussianEnvelope d a b c =
      fun p ↦ ∑ i : ι, d i * gaussianBump (a i) (b i) (c i) p := by rfl
@[simp, grind =] theorem multiGaussianEnvelope_apply {ι : Type*} [Fintype ι] (d a b c : ι → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    multiGaussianEnvelope d a b c p = ∑ i : ι, d i * gaussianBump (a i) (b i) (c i) p := by rfl

/-- `multiGaussianEnvelope` is real-analytic (`C^ω`) on `ℝ²`. -/
theorem contDiff_multiGaussianEnvelope {ι : Type*} [Fintype ι] (d a b c : ι → ℝ) :
    ContDiff ℝ ⊤ (multiGaussianEnvelope d a b c) := by
  rw [multiGaussianEnvelope_def]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_gaussianBump (a i) (b i) (c i))

/-- Exact gradient relation for `multiGaussianEnvelope` at `p`. -/
theorem hasGradientAt_multiGaussianEnvelope {ι : Type*} [Fintype ι] (d a b c : ι → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (multiGaussianEnvelope d a b c)
      (∑ i : ι, (-2 * d i * a i * gaussianBump (a i) (b i) (c i) p) • (p - !₂[b i, c i])) p := by
  rw [multiGaussianEnvelope_def, hasGradientAt_iff_hasFDerivAt, map_sum]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  refine (((hasGradientAt_gaussianBump (a i) (b i) (c i) p).hasFDerivAt).const_mul
    (d i)).congr_fderiv ?_
  ext v; simp only [smul_apply, toDual_apply_apply, smul_eq_mul, real_inner_smul_left]; ring

/-- Gradient of `multiGaussianEnvelope` at `p`. -/
theorem gradient_multiGaussianEnvelope {ι : Type*} [Fintype ι] (d a b c : ι → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ∇ (multiGaussianEnvelope d a b c) p =
      ∑ i : ι, (-2 * d i * a i * gaussianBump (a i) (b i) (c i) p) • (p - !₂[b i, c i]) :=
  (hasGradientAt_multiGaussianEnvelope d a b c p).gradient

/-- Exact planar Laplacian of `multiGaussianEnvelope` at `p`. -/
theorem laplacian_multiGaussianEnvelope {ι : Type*} [Fintype ι] (d a b c : ι → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (multiGaussianEnvelope d a b c) p =
      ∑ i : ι, d i * gaussianBumpPoissonRHS (a i) (b i) (c i) p := by
  have hterm : ∀ i : ι, ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦
      d i * gaussianBump (a i) (b i) (c i) q) p := fun i ↦
    ((contDiff_const.mul (contDiff_gaussianBump (a i) (b i) (c i))).of_le le_top).contDiffAt
  have hlap : ∀ s : Finset ι, Δ (fun q : EuclideanSpace ℝ (Fin 2) ↦ ∑ i ∈ s, d i * gaussianBump
      (a i) (b i) (c i) q) p = ∑ i ∈ s, Δ (fun q : EuclideanSpace ℝ (Fin 2) ↦
      d i * gaussianBump (a i) (b i) (c i) q) p := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) p = 0; simp
    | @insert i s hi ih =>
      rw [show (fun q : EuclideanSpace ℝ (Fin 2) ↦ ∑ j ∈ insert i s, d j * gaussianBump (a j)
            (b j) (c j) q) = (fun q ↦ d i * gaussianBump (a i) (b i) (c i) q) +
            (fun q ↦ ∑ j ∈ s, d j * gaussianBump (a j) (b j) (c j) q) from
          funext fun q ↦ Finset.sum_insert hi,
        Finset.sum_insert hi, (hterm i).laplacian_add (ContDiffAt.sum fun j _ ↦ hterm j), ih]
  rw [multiGaussianEnvelope_def, hlap Finset.univ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change Δ ((d i) • gaussianBump (a i) (b i) (c i)) p = _
  rw [laplacian_smul (d i) ((contDiff_gaussianBump (a i) (b i) (c i)).of_le le_top).contDiffAt,
    smul_eq_mul, laplacian_gaussianBump_eq]

/-- Piecewise manufactured solution `u(p) = G(p) · ψ(‖p‖)`. -/
def piecewiseManufacturedSol {ι : Type*} [Fintype ι] (ρ κ₀ κ₁ : ℝ)
    (d a b c : ι → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  multiGaussianEnvelope d a b c p * radialPiecewiseFactor ρ κ₀ κ₁ ‖p‖

theorem piecewiseManufacturedSol_def {ι : Type*} [Fintype ι] (ρ κ₀ κ₁ : ℝ) (d a b c : ι → ℝ) :
    piecewiseManufacturedSol ρ κ₀ κ₁ d a b c = fun p ↦
      multiGaussianEnvelope d a b c p * radialPiecewiseFactor ρ κ₀ κ₁ ‖p‖ := by rfl
@[simp, grind =] theorem piecewiseManufacturedSol_apply {ι : Type*} [Fintype ι] (ρ κ₀ κ₁ : ℝ)
    (d a b c : ι → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    piecewiseManufacturedSol ρ κ₀ κ₁ d a b c p =
      multiGaussianEnvelope d a b c p * radialPiecewiseFactor ρ κ₀ κ₁ ‖p‖ := by rfl

/-- For `0 < ρ`, `piecewiseManufacturedSol` is globally `C¹` on `ℝ²`. -/
theorem contDiff_one_piecewiseManufacturedSol {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : 0 < ρ)
    (κ₀ κ₁ : ℝ) (d a b c : ι → ℝ) :
    ContDiff ℝ 1 (piecewiseManufacturedSol ρ κ₀ κ₁ d a b c) := by
  rw [piecewiseManufacturedSol_def]
  exact ((contDiff_multiGaussianEnvelope d a b c).of_le le_top).mul
    (contDiff_one_radialPiecewiseFactor_norm hρ κ₀ κ₁)

/-- For `0 < ρ`, `piecewiseManufacturedSol` is continuous on `ℝ²`. -/
theorem continuous_piecewiseManufacturedSol {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : 0 < ρ)
    (κ₀ κ₁ : ℝ) (d a b c : ι → ℝ) :
    Continuous (piecewiseManufacturedSol ρ κ₀ κ₁ d a b c) :=
  (contDiff_one_piecewiseManufacturedSol hρ κ₀ κ₁ d a b c).continuous

/-- For `0 < ρ`, `piecewiseManufacturedSol` is continuous on `Metric.closedBall 0 1`. -/
theorem continuousOn_closedBall_piecewiseManufacturedSol {ι : Type*} [Fintype ι] {ρ : ℝ}
    (hρ : 0 < ρ) (κ₀ κ₁ : ℝ) (d a b c : ι → ℝ) :
    ContinuousOn (piecewiseManufacturedSol ρ κ₀ κ₁ d a b c)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (continuous_piecewiseManufacturedSol hρ κ₀ κ₁ d a b c).continuousOn

/-- Homogeneous Dirichlet boundary condition on `Metric.sphere 0 1` when `ρ ≤ 1`. -/
theorem piecewiseManufacturedSol_eq_zero_of_mem_sphere {ι : Type*} [Fintype ι] {ρ : ℝ}
    (hρ : ρ ≤ 1) (κ₀ κ₁ : ℝ) (d a b c : ι → ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    piecewiseManufacturedSol ρ κ₀ κ₁ d a b c p = 0 := by
  rw [piecewiseManufacturedSol_apply,
    radialPiecewiseFactor_norm_eq_zero_of_mem_sphere hρ κ₀ κ₁ hp, mul_zero]

/-- Printed Poisson right-hand side omitting `ψ(‖p‖)` on `ΔG` and `2 ⟪∇G, ∇ψ⟫`. -/
def printedPiecewisePoissonRHS {ι : Type*} [Fintype ι] (ρ κ₀ κ₁ : ℝ)
    (d a b c : ι → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : ι, d i * gaussianBump (a i) (b i) (c i) p * (-4 * a i * (-a i * ((b i) ^ 2 -
    2 * b i * p 0 + (c i) ^ 2 - 2 * c i * p 1 + p 0 ^ 2 + p 1 ^ 2) + 1) +
    radialJumpCoeff ρ κ₀ κ₁ ‖p‖)

theorem printedPiecewisePoissonRHS_def {ι : Type*} [Fintype ι] (ρ κ₀ κ₁ : ℝ) (d a b c : ι → ℝ) :
    printedPiecewisePoissonRHS ρ κ₀ κ₁ d a b c = fun p ↦ ∑ i : ι, d i * gaussianBump (a i) (b i)
      (c i) p * (-4 * a i * (-a i * ((b i) ^ 2 - 2 * b i * p 0 + (c i) ^ 2 - 2 * c i * p 1 +
      p 0 ^ 2 + p 1 ^ 2) + 1) + radialJumpCoeff ρ κ₀ κ₁ ‖p‖) := by rfl
@[simp, grind =] theorem printedPiecewisePoissonRHS_apply {ι : Type*} [Fintype ι] (ρ κ₀ κ₁ : ℝ)
    (d a b c : ι → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    printedPiecewisePoissonRHS ρ κ₀ κ₁ d a b c p = ∑ i : ι, d i * gaussianBump (a i) (b i)
      (c i) p * (-4 * a i * (-a i * ((b i) ^ 2 - 2 * b i * p 0 + (c i) ^ 2 - 2 * c i * p 1 +
      p 0 ^ 2 + p 1 ^ 2) + 1) + radialJumpCoeff ρ κ₀ κ₁ ‖p‖) := by rfl

/-- Structural decomposition of `printedPiecewisePoissonRHS` as `ΔG + κ G`. -/
theorem printedPiecewisePoissonRHS_eq {ι : Type*} [Fintype ι] (ρ κ₀ κ₁ : ℝ) (d a b c : ι → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    printedPiecewisePoissonRHS ρ κ₀ κ₁ d a b c p =
      Δ (multiGaussianEnvelope d a b c) p +
        multiGaussianEnvelope d a b c p * radialJumpCoeff ρ κ₀ κ₁ ‖p‖ := by
  rw [printedPiecewisePoissonRHS_apply, laplacian_multiGaussianEnvelope,
    multiGaussianEnvelope_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gaussianBump_apply, gaussianBumpPoissonRHS_apply]; ring

/-- Printed variable-coefficient Helmholtz right-hand side `f₁ + κ u`. -/
def printedPiecewiseHelmholtzRHS {ι : Type*} [Fintype ι] (ρ κ₀ κ₁ : ℝ)
    (d a b c : ι → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  printedPiecewisePoissonRHS ρ κ₀ κ₁ d a b c p +
    radialJumpCoeff ρ κ₀ κ₁ ‖p‖ * piecewiseManufacturedSol ρ κ₀ κ₁ d a b c p

theorem printedPiecewiseHelmholtzRHS_def {ι : Type*} [Fintype ι] (ρ κ₀ κ₁ : ℝ) (d a b c : ι → ℝ) :
    printedPiecewiseHelmholtzRHS ρ κ₀ κ₁ d a b c = fun p ↦ printedPiecewisePoissonRHS ρ κ₀ κ₁ d a b
      c p + radialJumpCoeff ρ κ₀ κ₁ ‖p‖ * piecewiseManufacturedSol ρ κ₀ κ₁ d a b c p := by rfl
@[simp, grind =] theorem printedPiecewiseHelmholtzRHS_apply {ι : Type*} [Fintype ι] (ρ κ₀ κ₁ : ℝ)
    (d a b c : ι → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    printedPiecewiseHelmholtzRHS ρ κ₀ κ₁ d a b c p = printedPiecewisePoissonRHS ρ κ₀ κ₁ d a b c p +
      radialJumpCoeff ρ κ₀ κ₁ ‖p‖ * piecewiseManufacturedSol ρ κ₀ κ₁ d a b c p := by rfl

/-- Repaired Poisson right-hand side `(ΔG) ψ + 2 ⟪∇G, ∇ψ⟫ + G κ` off `‖p‖ = ρ`. -/
def repairedPiecewisePoissonRHS {ι : Type*} [Fintype ι] (ρ κ₀ κ₁ : ℝ)
    (d a b c : ι → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Δ (multiGaussianEnvelope d a b c) p * radialPiecewiseFactor ρ κ₀ κ₁ ‖p‖ + 2 * ⟪∇
    (multiGaussianEnvelope d a b c) p, ∇ (fun q : EuclideanSpace ℝ (Fin 2) ↦
    radialPiecewiseFactor ρ κ₀ κ₁ ‖q‖) p⟫_ℝ + multiGaussianEnvelope d a b c p *
    radialJumpCoeff ρ κ₀ κ₁ ‖p‖

theorem repairedPiecewisePoissonRHS_def {ι : Type*} [Fintype ι] (ρ κ₀ κ₁ : ℝ) (d a b c : ι → ℝ) :
    repairedPiecewisePoissonRHS ρ κ₀ κ₁ d a b c = fun p ↦ Δ (multiGaussianEnvelope d a b c) p *
      radialPiecewiseFactor ρ κ₀ κ₁ ‖p‖ + 2 * ⟪∇ (multiGaussianEnvelope d a b c) p,
      ∇ (fun q : EuclideanSpace ℝ (Fin 2) ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖q‖) p⟫_ℝ +
      multiGaussianEnvelope d a b c p * radialJumpCoeff ρ κ₀ κ₁ ‖p‖ := by rfl
@[simp, grind =] theorem repairedPiecewisePoissonRHS_apply {ι : Type*} [Fintype ι] (ρ κ₀ κ₁ : ℝ)
    (d a b c : ι → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    repairedPiecewisePoissonRHS ρ κ₀ κ₁ d a b c p = Δ (multiGaussianEnvelope d a b c) p *
      radialPiecewiseFactor ρ κ₀ κ₁ ‖p‖ + 2 * ⟪∇ (multiGaussianEnvelope d a b c) p,
      ∇ (fun q : EuclideanSpace ℝ (Fin 2) ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖q‖) p⟫_ℝ +
      multiGaussianEnvelope d a b c p * radialJumpCoeff ρ κ₀ κ₁ ‖p‖ := by rfl

/-- Closed-form algebraic evaluation of `repairedPiecewisePoissonRHS` on `‖p‖ < ρ`. -/
theorem repairedPiecewisePoissonRHS_of_norm_lt {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : 0 < ρ)
    (κ₀ κ₁ : ℝ) (d a b c : ι → ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ < ρ) :
    repairedPiecewisePoissonRHS ρ κ₀ κ₁ d a b c p =
      (∑ i : ι, d i * gaussianBumpPoissonRHS (a i) (b i) (c i) p) *
          (κ₀ * (p 0 ^ 2 + p 1 ^ 2) / 4 + (κ₁ - κ₀) * ρ ^ 2 / 4 - κ₁ / 4 +
            (κ₀ - κ₁) * ρ ^ 2 * Real.log ρ / 2) +
        (∑ i : ι, (-2 * d i * a i * κ₀ * gaussianBump (a i) (b i) (c i) p) *
          ((p 0 - b i) * p 0 + (p 1 - c i) * p 1)) +
        (∑ i : ι, d i * gaussianBump (a i) (b i) (c i) p) * κ₀ := by
  rw [repairedPiecewisePoissonRHS_apply, laplacian_multiGaussianEnvelope,
    radialPiecewiseFactor_of_lt κ₀ κ₁ hp, norm_sq_euclideanSpace_fin_two,
    gradient_multiGaussianEnvelope, gradient_radialPiecewiseFactor_norm_of_le hρ κ₀ κ₁ hp.le,
    sum_inner, multiGaussianEnvelope_apply, radialJumpCoeff_of_lt κ₀ κ₁ hp, Finset.mul_sum]
  congr 1; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_sub_self_euclideanSpace_fin_two]; ring

/-- Closed-form algebraic evaluation of `repairedPiecewisePoissonRHS` on `ρ < ‖p‖`. -/
theorem repairedPiecewisePoissonRHS_of_norm_gt {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : 0 < ρ)
    (κ₀ κ₁ : ℝ) (d a b c : ι → ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hp : ρ < ‖p‖) :
    repairedPiecewisePoissonRHS ρ κ₀ κ₁ d a b c p =
      (∑ i : ι, d i * gaussianBumpPoissonRHS (a i) (b i) (c i) p) *
          (κ₁ * (p 0 ^ 2 + p 1 ^ 2) / 4 - κ₁ / 4 +
            (κ₀ - κ₁) * ρ ^ 2 * Real.log √(p 0 ^ 2 + p 1 ^ 2) / 2) +
        (∑ i : ι, (-2 * d i * a i * (κ₁ + (κ₀ - κ₁) * ρ ^ 2 / (p 0 ^ 2 + p 1 ^ 2)) *
            gaussianBump (a i) (b i) (c i) p) *
          ((p 0 - b i) * p 0 + (p 1 - c i) * p 1)) +
        (∑ i : ι, d i * gaussianBump (a i) (b i) (c i) p) * κ₁ := by
  have hp0 : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by
    rw [← norm_sq_euclideanSpace_fin_two]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (norm_pos_iff.mp (hρ.trans hp)))
  have hnorm : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  rw [repairedPiecewisePoissonRHS_apply, laplacian_multiGaussianEnvelope,
    radialPiecewiseFactor_of_gt κ₀ κ₁ hp, norm_sq_euclideanSpace_fin_two,
    gradient_multiGaussianEnvelope, gradient_radialPiecewiseFactor_norm_of_gt hρ κ₀ κ₁ hp,
    norm_sq_euclideanSpace_fin_two, sum_inner, multiGaussianEnvelope_apply,
    radialJumpCoeff_of_gt κ₀ κ₁ hp, hnorm, Finset.mul_sum]
  congr 1; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_sub_self_euclideanSpace_fin_two]; field_simp [hp0]

/-- Repaired variable-coefficient Helmholtz right-hand side `Δu + κ u` off `‖p‖ = ρ`. -/
def repairedPiecewiseHelmholtzRHS {ι : Type*} [Fintype ι] (ρ κ₀ κ₁ : ℝ)
    (d a b c : ι → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  repairedPiecewisePoissonRHS ρ κ₀ κ₁ d a b c p +
    radialJumpCoeff ρ κ₀ κ₁ ‖p‖ * piecewiseManufacturedSol ρ κ₀ κ₁ d a b c p

theorem repairedPiecewiseHelmholtzRHS_def {ι : Type*} [Fintype ι] (ρ κ₀ κ₁ : ℝ) (d a b c : ι → ℝ) :
    repairedPiecewiseHelmholtzRHS ρ κ₀ κ₁ d a b c = fun p ↦ repairedPiecewisePoissonRHS ρ κ₀ κ₁ d
      a b c p + radialJumpCoeff ρ κ₀ κ₁ ‖p‖ * piecewiseManufacturedSol ρ κ₀ κ₁ d a b c p := by rfl
@[simp, grind =] theorem repairedPiecewiseHelmholtzRHS_apply {ι : Type*} [Fintype ι]
    (ρ κ₀ κ₁ : ℝ) (d a b c : ι → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    repairedPiecewiseHelmholtzRHS ρ κ₀ κ₁ d a b c p =
      repairedPiecewisePoissonRHS ρ κ₀ κ₁ d a b c p +
        radialJumpCoeff ρ κ₀ κ₁ ‖p‖ * piecewiseManufacturedSol ρ κ₀ κ₁ d a b c p := by rfl

/-- Exact planar Poisson equation satisfied by `piecewiseManufacturedSol` off `‖p‖ = ρ`. -/
theorem laplacian_piecewiseManufacturedSol_eq {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : 0 < ρ)
    (κ₀ κ₁ : ℝ) (d a b c : ι → ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≠ ρ) :
    Δ (piecewiseManufacturedSol ρ κ₀ κ₁ d a b c) p =
      repairedPiecewisePoissonRHS ρ κ₀ κ₁ d a b c p := by
  have hG : ContDiffAt ℝ 2 (multiGaussianEnvelope d a b c) p :=
    ((contDiff_multiGaussianEnvelope d a b c).of_le le_top).contDiffAt
  have hψ : ContDiffAt ℝ 2
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ radialPiecewiseFactor ρ κ₀ κ₁ ‖q‖) p := by
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · exact contDiffAt_radialPiecewiseFactor_norm_of_lt κ₀ κ₁ hlt
    · exact contDiffAt_radialPiecewiseFactor_norm_of_gt hρ κ₀ κ₁ hgt
  rw [piecewiseManufacturedSol_def, hG.laplacian_fun_mul hψ,
    laplacian_radialPiecewiseFactor_norm_eq hρ κ₀ κ₁ hp, repairedPiecewisePoissonRHS_apply]; ring

/-- Exact variable-coefficient Helmholtz equation satisfied by `piecewiseManufacturedSol` off
`‖p‖ = ρ`. -/
theorem laplacian_add_helmholtz_piecewiseManufacturedSol_eq {ι : Type*} [Fintype ι] {ρ : ℝ}
    (hρ : 0 < ρ) (κ₀ κ₁ : ℝ) (d a b c : ι → ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≠ ρ) :
    Δ (piecewiseManufacturedSol ρ κ₀ κ₁ d a b c) p +
        radialJumpCoeff ρ κ₀ κ₁ ‖p‖ * piecewiseManufacturedSol ρ κ₀ κ₁ d a b c p =
      repairedPiecewiseHelmholtzRHS ρ κ₀ κ₁ d a b c p := by
  rw [laplacian_piecewiseManufacturedSol_eq hρ κ₀ κ₁ d a b c hp,
    repairedPiecewiseHelmholtzRHS_apply]

/-! ### Benchmark parameter tuples, counterexamples to printed formulas, and active witnesses -/

/-- Disk benchmark amplitudes `d_i = 1`. -/
def diskDataD : Fin 5 → ℝ := fun _ ↦ 1
/-- Disk benchmark Gaussian exponents `a_i = -10(i + 1)`. -/
def diskDataA : Fin 5 → ℝ := fun i ↦ -10 * ((i : ℝ) + 1)
/-- Disk benchmark horizontal Gaussian centers `b_i`. -/
def diskDataB : Fin 5 → ℝ := ![(1 / 2 : ℝ) * Real.cos 0, (1 / 2 : ℝ) * Real.cos (Real.pi / 2),
  (1 / 2 : ℝ) * Real.cos (Real.pi / 3), (1 / 2 : ℝ) * Real.cos (5 * Real.pi / 4),
  (9 / 10 : ℝ) * Real.cos (3 * Real.pi / 4)]
/-- Disk benchmark vertical Gaussian centers `c_i`. -/
def diskDataC : Fin 5 → ℝ := ![(1 / 2 : ℝ) * Real.sin 0, (1 / 2 : ℝ) * Real.sin (Real.pi / 2),
  (1 / 2 : ℝ) * Real.sin (Real.pi / 3), (1 / 2 : ℝ) * Real.sin (5 * Real.pi / 4),
  (9 / 10 : ℝ) * Real.sin (3 * Real.pi / 4)]

theorem diskDataD_def : diskDataD = fun _ : Fin 5 ↦ (1 : ℝ) := by rfl
@[simp, grind =] theorem diskDataD_apply (i : Fin 5) : diskDataD i = 1 := by rfl
theorem diskDataA_def : diskDataA = fun i : Fin 5 ↦ -10 * ((i : ℝ) + 1) := by rfl
@[simp, grind =] theorem diskDataA_apply (i : Fin 5) : diskDataA i = -10 * ((i : ℝ) + 1) := by rfl
theorem diskDataB_def : diskDataB = ![(1 / 2 : ℝ) * Real.cos 0, (1 / 2 : ℝ) * Real.cos
    (Real.pi / 2), (1 / 2 : ℝ) * Real.cos (Real.pi / 3), (1 / 2 : ℝ) * Real.cos (5 * Real.pi / 4),
    (9 / 10 : ℝ) * Real.cos (3 * Real.pi / 4)] := by rfl
@[simp, grind =] theorem diskDataB_apply (i : Fin 5) : diskDataB i = ![(1 / 2 : ℝ) * Real.cos 0,
    (1 / 2 : ℝ) * Real.cos (Real.pi / 2), (1 / 2 : ℝ) * Real.cos (Real.pi / 3),
    (1 / 2 : ℝ) * Real.cos (5 * Real.pi / 4), (9 / 10 : ℝ) * Real.cos (3 * Real.pi / 4)] i := by rfl
theorem diskDataC_def : diskDataC = ![(1 / 2 : ℝ) * Real.sin 0, (1 / 2 : ℝ) * Real.sin
    (Real.pi / 2), (1 / 2 : ℝ) * Real.sin (Real.pi / 3), (1 / 2 : ℝ) * Real.sin (5 * Real.pi / 4),
    (9 / 10 : ℝ) * Real.sin (3 * Real.pi / 4)] := by rfl
@[simp, grind =] theorem diskDataC_apply (i : Fin 5) : diskDataC i = ![(1 / 2 : ℝ) * Real.sin 0,
    (1 / 2 : ℝ) * Real.sin (Real.pi / 2), (1 / 2 : ℝ) * Real.sin (Real.pi / 3),
    (1 / 2 : ℝ) * Real.sin (5 * Real.pi / 4), (9 / 10 : ℝ) * Real.sin (3 * Real.pi / 4)] i := by rfl

private lemma laplacian_multiGaussianEnvelope_diskData_zero_pos :
    0 < Δ (multiGaussianEnvelope diskDataD diskDataA diskDataB diskDataC) 0 := by
  rw [laplacian_multiGaussianEnvelope]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  rw [diskDataD_apply, one_mul, gaussianBumpPoissonRHS_apply]
  have ha : diskDataA i < 0 := by
    rw [diskDataA_apply]; linarith [show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i]
  simp only [PiLp.zero_apply, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, zero_sub, neg_sq]
  have hnonneg : 0 ≤ -diskDataA i * (diskDataB i ^ 2 + diskDataC i ^ 2) :=
    mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact mul_pos (mul_pos (by linarith) (Real.exp_pos _)) (by linarith)

/-- At `p = 0`, the repaired and printed Poisson right-hand sides differ strictly for the disk
benchmark parameters. -/
theorem repairedPiecewisePoissonRHS_ne_printedPiecewisePoissonRHS_at_zero :
    repairedPiecewisePoissonRHS (1 / 2) 100 1 diskDataD diskDataA diskDataB diskDataC 0 ≠
      printedPiecewisePoissonRHS (1 / 2) 100 1 diskDataD diskDataA diskDataB diskDataC 0 := by
  have hgrad0 : ∇ (fun q : EuclideanSpace ℝ (Fin 2) ↦
      radialPiecewiseFactor (1 / 2) 100 1 ‖q‖) 0 = 0 := by
    rw [gradient_radialPiecewiseFactor_norm_of_le (by norm_num) 100 1 (by norm_num), smul_zero]
  have hψ0 : radialPiecewiseFactor (1 / 2) 100 1 0 < 1 := by
    rw [radialPiecewiseFactor_of_le 100 1 (by norm_num)]
    nlinarith [Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)]
  have hΔG := laplacian_multiGaussianEnvelope_diskData_zero_pos
  rw [repairedPiecewisePoissonRHS_apply, printedPiecewisePoissonRHS_eq, hgrad0, inner_zero_right,
    mul_zero, add_zero, norm_zero]
  intro heq
  rcases mul_eq_zero.mp (show Δ (multiGaussianEnvelope diskDataD diskDataA diskDataB diskDataC) 0 *
      (radialPiecewiseFactor (1 / 2) 100 1 0 - 1) = 0 by linarith) with hzero | hzero <;>
    linarith

/-- Printed Poisson formula counterexample at `p = 0` for the disk benchmark parameters. -/
theorem laplacian_piecewiseManufacturedSol_ne_printedPiecewisePoissonRHS :
    Δ (piecewiseManufacturedSol (1 / 2) 100 1 diskDataD diskDataA diskDataB diskDataC) 0 ≠
      printedPiecewisePoissonRHS (1 / 2) 100 1 diskDataD diskDataA diskDataB diskDataC 0 := by
  rw [laplacian_piecewiseManufacturedSol_eq (by norm_num) 100 1 diskDataD diskDataA diskDataB
    diskDataC (by simp)]
  exact repairedPiecewisePoissonRHS_ne_printedPiecewisePoissonRHS_at_zero

/-- Printed Helmholtz formula counterexample at `p = 0` for the disk benchmark parameters. -/
theorem laplacian_add_helmholtz_ne_printedPiecewiseHelmholtzRHS :
    Δ (piecewiseManufacturedSol (1 / 2) 100 1 diskDataD diskDataA diskDataB diskDataC) 0 +
        radialJumpCoeff (1 / 2) 100 1 ‖(0 : EuclideanSpace ℝ (Fin 2))‖ *
          piecewiseManufacturedSol (1 / 2) 100 1 diskDataD diskDataA diskDataB diskDataC 0 ≠
      printedPiecewiseHelmholtzRHS (1 / 2) 100 1 diskDataD diskDataA diskDataB diskDataC 0 := by
  rw [printedPiecewiseHelmholtzRHS_apply]
  intro heq; exact laplacian_piecewiseManufacturedSol_ne_printedPiecewisePoissonRHS (by linarith)

/-- Active witness in `1/2 < ‖p‖ < 1` for the disk benchmark Poisson equation. -/
theorem diskData_outer_witness :
    let p : EuclideanSpace ℝ (Fin 2) := !₂[3 / 4, 0]
    (1 / 2 : ℝ) < ‖p‖ ∧ ‖p‖ < 1 ∧
      Δ (piecewiseManufacturedSol (1 / 2) 100 1 diskDataD diskDataA diskDataB diskDataC) p =
        repairedPiecewisePoissonRHS (1 / 2) 100 1 diskDataD diskDataA diskDataB diskDataC p := by
  intro p; have hnorm : ‖p‖ = 3 / 4 := by simpa [p] using norm_vec2_zero (by norm_num)
  exact ⟨by linarith, by linarith, laplacian_piecewiseManufacturedSol_eq (by norm_num) 100 1
    diskDataD diskDataA diskDataB diskDataC (by linarith)⟩

/-- Boundary vanishing witness on `Metric.sphere 0 1` for the disk benchmark solution. -/
theorem diskData_boundary_witness :
    let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      piecewiseManufacturedSol (1 / 2) 100 1 diskDataD diskDataA diskDataB diskDataC p = 0 := by
  intro p
  have hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]; simpa [p] using norm_vec2_zero zero_le_one
  exact ⟨hp, piecewiseManufacturedSol_eq_zero_of_mem_sphere (by norm_num) 100 1 diskDataD
    diskDataA diskDataB diskDataC hp⟩

/-- Annular benchmark amplitudes `(1, 1, 1, 1, 10)`. -/
def annulusDataD : Fin 5 → ℝ := ![1, 1, 1, 1, 10]
/-- Annular benchmark Gaussian exponents `(-10, -20, -30, -40, 80)`. -/
def annulusDataA : Fin 5 → ℝ := ![-10, -20, -30, -40, 80]
/-- Annular benchmark horizontal Gaussian centers `b_i`. -/
def annulusDataB : Fin 5 → ℝ := ![(1 / 2 : ℝ) * Real.cos 0, (1 / 2 : ℝ) * Real.cos (Real.pi / 2),
  (1 / 2 : ℝ) * Real.cos (Real.pi / 3), (1 / 2 : ℝ) * Real.cos (5 * Real.pi / 4), (-19 / 20 : ℝ)]
/-- Annular benchmark vertical Gaussian centers `c_i`. -/
def annulusDataC : Fin 5 → ℝ := ![(1 / 2 : ℝ) * Real.sin 0, (1 / 2 : ℝ) * Real.sin (Real.pi / 2),
  (1 / 2 : ℝ) * Real.sin (Real.pi / 3), (1 / 2 : ℝ) * Real.sin (5 * Real.pi / 4), (0 : ℝ)]

theorem annulusDataD_def : annulusDataD = ![1, 1, 1, 1, 10] := by rfl
@[simp, grind =]
theorem annulusDataD_apply (i : Fin 5) : annulusDataD i = ![1, 1, 1, 1, 10] i := by rfl
theorem annulusDataA_def : annulusDataA = ![-10, -20, -30, -40, 80] := by rfl
@[simp, grind =]
theorem annulusDataA_apply (i : Fin 5) : annulusDataA i = ![-10, -20, -30, -40, 80] i := by rfl
theorem annulusDataB_def : annulusDataB = ![(1 / 2 : ℝ) * Real.cos 0, (1 / 2 : ℝ) * Real.cos
    (Real.pi / 2), (1 / 2 : ℝ) * Real.cos (Real.pi / 3), (1 / 2 : ℝ) * Real.cos (5 * Real.pi / 4),
    (-19 / 20 : ℝ)] := by rfl
@[simp, grind =] theorem annulusDataB_apply (i : Fin 5) : annulusDataB i = ![(1 / 2 : ℝ) *
    Real.cos 0, (1 / 2 : ℝ) * Real.cos (Real.pi / 2), (1 / 2 : ℝ) * Real.cos (Real.pi / 3),
    (1 / 2 : ℝ) * Real.cos (5 * Real.pi / 4), (-19 / 20 : ℝ)] i := by rfl
theorem annulusDataC_def : annulusDataC = ![(1 / 2 : ℝ) * Real.sin 0, (1 / 2 : ℝ) * Real.sin
    (Real.pi / 2), (1 / 2 : ℝ) * Real.sin (Real.pi / 3), (1 / 2 : ℝ) * Real.sin (5 * Real.pi / 4),
    (0 : ℝ)] := by rfl
@[simp, grind =] theorem annulusDataC_apply (i : Fin 5) : annulusDataC i = ![(1 / 2 : ℝ) *
    Real.sin 0, (1 / 2 : ℝ) * Real.sin (Real.pi / 2), (1 / 2 : ℝ) * Real.sin (Real.pi / 3),
    (1 / 2 : ℝ) * Real.sin (5 * Real.pi / 4), (0 : ℝ)] i := by rfl

/-- Active witness on `1/10 < ‖p‖ < 1/2` for the annular benchmark Helmholtz equation. -/
theorem annulusData_helmholtz_witness :
    let p : EuclideanSpace ℝ (Fin 2) := !₂[1 / 4, 0]
    (1 / 10 : ℝ) < ‖p‖ ∧ ‖p‖ < 1 / 2 ∧
      Δ (piecewiseManufacturedSol (1 / 2) 100 1 annulusDataD annulusDataA annulusDataB
            annulusDataC) p +
          radialJumpCoeff (1 / 2) 100 1 ‖p‖ *
            piecewiseManufacturedSol (1 / 2) 100 1 annulusDataD annulusDataA annulusDataB
              annulusDataC p =
        repairedPiecewiseHelmholtzRHS (1 / 2) 100 1 annulusDataD annulusDataA annulusDataB
          annulusDataC p := by
  intro p; have hnorm : ‖p‖ = 1 / 4 := by simpa [p] using norm_vec2_zero (by norm_num)
  exact ⟨by linarith, by linarith, laplacian_add_helmholtz_piecewiseManufacturedSol_eq
    (by norm_num) 100 1 annulusDataD annulusDataA annulusDataB annulusDataC (by linarith)⟩

end Papers.arxiv_2310_07541
