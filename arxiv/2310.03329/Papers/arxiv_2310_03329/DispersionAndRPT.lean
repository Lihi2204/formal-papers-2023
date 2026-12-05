module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasanta Chatterjee, Uday Narayan Ghosh,
   Snehalata Nasipuri, M. Ruhul Amin, "Nonextensive Effect on the Lump Soliton Structures in
   Dusty Plasma", arXiv:2310.03329 (v1), https://arxiv.org/abs/2310.03329. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.KadomtsevPetviashvili
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2310_03329.GoverningModel

import all Papers.arxiv_2310_03329.GoverningModel

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Linearized Dispersion Relation and Reductive Perturbation Derivation of the KP Equation

Formalizes Section 4, Subsection 4.1, and Subsection 4.2 (Eqs. (4.1)–(4.5), Eq. (4.6) on lines
138–145, Eq. (4.7), Eqs. (4.8)–(4.10), Eqs. (4.11)–(4.15), Eqs. (4.16)–(4.20), Eq. (4.21),
Eq. (4.22), Eq. (4.23)) of Chatterjee, Ghosh, Nasipuri, and Amin (`arXiv:2310.03329v1`).

## Main declarations

- `Papers.«arxiv-2310.03329».reduced2dResiduals`,
  `Papers.«arxiv-2310.03329».normalized_to_reduced2d_of_y_indep`: 2D (`x-z`) reduced system
  (Eqs. (4.1)–(4.5)) and equivalence with the 3D system for `y`-independent fields.
- `Papers.«arxiv-2310.03329».dispersionMatrix`, `Papers.«arxiv-2310.03329».det_dispersionMatrix`,
  `Papers.«arxiv-2310.03329».lowFreqDispersion_of_det_eq_zero`,
  `Papers.«arxiv-2310.03329».lowFreqPhaseVelocitySq_tendsto`: `5 × 5` dispersion determinant
  (lines 138–145), low-frequency dispersion relation (Eq. (4.7)), and long-wavelength limit.
- `Papers.«arxiv-2310.03329».stretchedCoords`, `Papers.«arxiv-2310.03329».stretchedSystemResiduals`,
  `Papers.«arxiv-2310.03329».reduced2d_to_stretched_system`: stretched coordinates
  (Eqs. (4.8)–(4.10)) and transformed PDE system (Eqs. (4.16)–(4.20)).
- `Papers.«arxiv-2310.03329».kpPhaseVelocitySq`, `Papers.«arxiv-2310.03329».kpPhaseVelocity`,
  `Papers.«arxiv-2310.03329».kpCoeffA`, `Papers.«arxiv-2310.03329».kpCoeffB`,
  `Papers.«arxiv-2310.03329».kpCoeffC`, `Papers.«arxiv-2310.03329».unscaledKpResidual`,
  `Papers.«arxiv-2310.03329».stretched_rpt_order_expansion`,
  `Papers.«arxiv-2310.03329».rpt_kp_derivation`: KP coefficients (Eq. (4.21)), order-by-order
  RPT expansion (Eqs. (4.11)–(4.15)), and elimination yielding
  `∂_ξ(∂_τ φ₁ + A φ₁ ∂_ξ φ₁ + B ∂_ξ³ φ₁) + C ∂_χ² φ₁ = 0`.
- `Papers.«arxiv-2310.03329».unscaled_to_standard_kp`,
  `Papers.«arxiv-2310.03329».unscaled_to_standard_kp_I`: rescaling equivalence (Eq. (4.22))
  to the canonical KP equation (Eq. (4.23)).

## Source correspondence

- `ruhul-amin-3-10-23.tex`:
  - Eqs. (4.1)–(4.5), lines 122–134: `reduced2dResiduals`,
    `normalized_to_reduced2d_of_y_indep`.
  - Lines 138–145 & Eq. (4.7), line 149: `dispersionMatrix`, `det_dispersionMatrix`,
    `lowFreqDispersion_of_det_eq_zero`, `lowFreqPhaseVelocitySq_tendsto`.
  - Eqs. (4.8)–(4.10), lines 154–160 & Eqs. (4.16)–(4.20),
    lines 181–193: `stretchedCoords`, `stretchedSystemResiduals`, `reduced2d_to_stretched_system`.
  - Eqs. (4.11)–(4.15), lines 165–177 & Eq. (4.21), lines 197–200:
    `kpPhaseVelocitySq`, `kpPhaseVelocity`, `kpCoeffA`, `kpCoeffB`, `kpCoeffC`,
    `unscaledKpResidual`, `stretched_rpt_order_expansion`, `rpt_kp_derivation`.
  - Eqs. (4.22)–(4.23), lines 212–221: `unscaled_to_standard_kp`,
    `unscaled_to_standard_kp_I`.
-/

public section

namespace Papers.arxiv_2310_03329

open KadomtsevPetviashvili

/-! ### Smoothness and Coordinate Partial Derivative Helpers -/

private abbrev IsSmooth3 (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)

private lemma isSmooth3_const_mul {f : ℝ → ℝ → ℝ → ℝ} (c : ℝ) (hf : IsSmooth3 f) :
    IsSmooth3 (fun s y t ↦ c * f s y t) := contDiff_const.mul hf

private lemma isSmooth3_add {f g : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hg : IsSmooth3 g) :
    IsSmooth3 (fun s y t ↦ f s y t + g s y t) := hf.add hg

private lemma isSmooth3_mul {f g : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hg : IsSmooth3 g) :
    IsSmooth3 (fun s y t ↦ f s y t * g s y t) := hf.mul hg

private lemma partialXi_congr {f g : ℝ → ℝ → ℝ → ℝ} (h : ∀ s y t, f s y t = g s y t)
    (ξ χ τ : ℝ) : partialXi f ξ χ τ = partialXi g ξ χ τ := by simp only [partialXi_apply, h]

private lemma partialChi_congr {f g : ℝ → ℝ → ℝ → ℝ} (h : ∀ s y t, f s y t = g s y t)
    (ξ χ τ : ℝ) : partialChi f ξ χ τ = partialChi g ξ χ τ := by simp only [partialChi_apply, h]

private lemma partialTau_congr {f g : ℝ → ℝ → ℝ → ℝ} (h : ∀ s y t, f s y t = g s y t)
    (ξ χ τ : ℝ) : partialTau f ξ χ τ = partialTau g ξ χ τ := by simp only [partialTau_apply, h]

private lemma partialXi_eq_zero {f : ℝ → ℝ → ℝ → ℝ} (h : ∀ s y t, f s y t = 0) (ξ χ τ : ℝ) :
    partialXi f ξ χ τ = 0 := by simp [partialXi_apply, h]

private lemma partialXi_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (s y t : ℝ) :
    partialXi f s y t = fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (s, y, t) (1, 0, 0) := by
  have hγ : HasDerivAt (fun r ↦ (r, y, t)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) s :=
    HasFDerivAtFilter.prodMk (hasDerivAt_id s)
      (HasFDerivAtFilter.prodMk (hasDerivAt_const s y) (hasDerivAt_const s t))
  exact ((hf.differentiable (by decide) (s, y, t)).hasFDerivAt.comp_hasDerivAt s hγ).deriv

private lemma partialChi_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (s y t : ℝ) :
    partialChi f s y t = fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (s, y, t) (0, 1, 0) := by
  have hγ : HasDerivAt (fun r ↦ (s, r, t)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) y :=
    HasFDerivAtFilter.prodMk (hasDerivAt_const y s)
      (HasFDerivAtFilter.prodMk (hasDerivAt_id y) (hasDerivAt_const y t))
  exact ((hf.differentiable (by decide) (s, y, t)).hasFDerivAt.comp_hasDerivAt y hγ).deriv

private lemma partialTau_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (s y t : ℝ) :
    partialTau f s y t = fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (s, y, t) (0, 0, 1) := by
  have hγ : HasDerivAt (fun r ↦ (s, y, r)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) t :=
    HasFDerivAtFilter.prodMk (hasDerivAt_const t s)
      (HasFDerivAtFilter.prodMk (hasDerivAt_const t y) (hasDerivAt_id t))
  exact ((hf.differentiable (by decide) (s, y, t)).hasFDerivAt.comp_hasDerivAt t hγ).deriv

private lemma isSmooth3_partialXi {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) :
    IsSmooth3 (partialXi f) := by
  rw [IsSmooth3, show (fun p : ℝ × ℝ × ℝ ↦ partialXi f p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p (1, 0, 0) from
    funext fun p ↦ partialXi_eq_fderiv hf p.1 p.2.1 p.2.2]
  exact (hf.fderiv_right le_top).clm_apply contDiff_const

private lemma isSmooth3_partialChi {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) :
    IsSmooth3 (partialChi f) := by
  rw [IsSmooth3, show (fun p : ℝ × ℝ × ℝ ↦ partialChi f p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p (0, 1, 0) from
    funext fun p ↦ partialChi_eq_fderiv hf p.1 p.2.1 p.2.2]
  exact (hf.fderiv_right le_top).clm_apply contDiff_const

private lemma isSmooth3_partialTau {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) :
    IsSmooth3 (partialTau f) := by
  rw [IsSmooth3, show (fun p : ℝ × ℝ × ℝ ↦ partialTau f p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p (0, 0, 1) from
    funext fun p ↦ partialTau_eq_fderiv hf p.1 p.2.1 p.2.2]
  exact (hf.fderiv_right le_top).clm_apply contDiff_const

private lemma hasDerivAt_xi {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (ξ χ τ : ℝ) :
    HasDerivAt (fun s ↦ g s χ τ) (partialXi g ξ χ τ) ξ :=
  ((hg.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).differentiable
    (by decide) ξ).hasDerivAt

private lemma hasDerivAt_chi {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (ξ χ τ : ℝ) :
    HasDerivAt (fun y ↦ g ξ y τ) (partialChi g ξ χ τ) χ :=
  ((hg.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
    (by decide) χ).hasDerivAt

private lemma hasDerivAt_tau {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (ξ χ τ : ℝ) :
    HasDerivAt (fun t ↦ g ξ χ t) (partialTau g ξ χ τ) τ :=
  ((hg.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
    (by decide) τ).hasDerivAt

private lemma partialXi_const_mul {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (c ξ χ τ : ℝ) :
    partialXi (fun s y t ↦ c * g s y t) ξ χ τ = c * partialXi g ξ χ τ :=
  ((hasDerivAt_xi hg ξ χ τ).const_mul c).deriv

private lemma partialChi_const_mul {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (c ξ χ τ : ℝ) :
    partialChi (fun s y t ↦ c * g s y t) ξ χ τ = c * partialChi g ξ χ τ :=
  ((hasDerivAt_chi hg ξ χ τ).const_mul c).deriv

private lemma partialTau_const_mul {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (c ξ χ τ : ℝ) :
    partialTau (fun s y t ↦ c * g s y t) ξ χ τ = c * partialTau g ξ χ τ :=
  ((hasDerivAt_tau hg ξ χ τ).const_mul c).deriv

private lemma partialXi_add {f g : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hg : IsSmooth3 g)
    (ξ χ τ : ℝ) :
    partialXi (fun s y t ↦ f s y t + g s y t) ξ χ τ = partialXi f ξ χ τ + partialXi g ξ χ τ :=
  ((hasDerivAt_xi hf ξ χ τ).add (hasDerivAt_xi hg ξ χ τ)).deriv

private lemma partialXi_sub {f g : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hg : IsSmooth3 g)
    (ξ χ τ : ℝ) :
    partialXi (fun s y t ↦ f s y t - g s y t) ξ χ τ = partialXi f ξ χ τ - partialXi g ξ χ τ :=
  ((hasDerivAt_xi hf ξ χ τ).sub (hasDerivAt_xi hg ξ χ τ)).deriv

private lemma partialXi_lin2 {f₁ f₂ : ℝ → ℝ → ℝ → ℝ} (h1 : IsSmooth3 f₁) (h2 : IsSmooth3 f₂)
    (c₁ c₂ ξ χ τ : ℝ) :
    partialXi (fun s y t ↦ c₁ * f₁ s y t + c₂ * f₂ s y t) ξ χ τ =
      c₁ * partialXi f₁ ξ χ τ + c₂ * partialXi f₂ ξ χ τ := by
  rw [partialXi_add (isSmooth3_const_mul c₁ h1) (isSmooth3_const_mul c₂ h2),
    partialXi_const_mul h1 c₁, partialXi_const_mul h2 c₂]

private lemma partialXi_lin3 {f₁ f₂ f₃ : ℝ → ℝ → ℝ → ℝ} (h1 : IsSmooth3 f₁)
    (h2 : IsSmooth3 f₂) (h3 : IsSmooth3 f₃) (c₁ c₂ c₃ ξ χ τ : ℝ) :
    partialXi (fun s y t ↦ c₁ * f₁ s y t + c₂ * f₂ s y t + c₃ * f₃ s y t) ξ χ τ =
      c₁ * partialXi f₁ ξ χ τ + c₂ * partialXi f₂ ξ χ τ + c₃ * partialXi f₃ ξ χ τ := by
  rw [partialXi_add ((isSmooth3_const_mul c₁ h1).add (isSmooth3_const_mul c₂ h2))
      (isSmooth3_const_mul c₃ h3), partialXi_lin2 h1 h2 c₁ c₂, partialXi_const_mul h3 c₃]

private lemma partialXi_sq {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (ξ χ τ : ℝ) :
    partialXi (fun s y t ↦ f s y t ^ 2) ξ χ τ = 2 * f ξ χ τ * partialXi f ξ χ τ := by
  have hd : HasDerivAt (fun u ↦ f u χ τ * f u χ τ)
      (partialXi f ξ χ τ * f ξ χ τ + f ξ χ τ * partialXi f ξ χ τ) ξ :=
    (hasDerivAt_xi hf ξ χ τ).mul (hasDerivAt_xi hf ξ χ τ)
  rw [partialXi_apply,
    show (fun s ↦ f s χ τ ^ 2) = fun u ↦ f u χ τ * f u χ τ from funext fun u ↦ sq _, hd.deriv]
  ring

private lemma partialXi_partialChi_comm {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (ξ χ τ : ℝ) :
    partialXi (partialChi f) ξ χ τ = partialChi (partialXi f) ξ χ τ := by
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ f p.1 p.2.1 p.2.2
  have hd : DifferentiableAt ℝ (fderiv ℝ F) (ξ, χ, τ) :=
    (hf.fderiv_right le_top).differentiable WithTop.top_ne_zero (ξ, χ, τ)
  have heval : ∀ v w : ℝ × ℝ × ℝ,
      fderiv ℝ (fun q ↦ fderiv ℝ F q v) (ξ, χ, τ) w = fderiv ℝ (fderiv ℝ F) (ξ, χ, τ) w v :=
    fun v w ↦ by
      simpa using congrFun (congrArg DFunLike.coe
        (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v (ξ, χ, τ))).fderiv) w
  rw [partialXi_eq_fderiv (isSmooth3_partialChi hf), partialChi_eq_fderiv (isSmooth3_partialXi hf),
    show (fun q : ℝ × ℝ × ℝ ↦ partialChi f q.1 q.2.1 q.2.2) =
      fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ F q (0, 1, 0) from
      funext fun q ↦ partialChi_eq_fderiv hf q.1 q.2.1 q.2.2,
    show (fun q : ℝ × ℝ × ℝ ↦ partialXi f q.1 q.2.1 q.2.2) =
      fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ F q (1, 0, 0) from
      funext fun q ↦ partialXi_eq_fderiv hf q.1 q.2.1 q.2.2, heval, heval]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

/-! ### Reduced 2D System in the `x-z` Plane (Eqs. (4.1)–(4.5)) -/

/-- Residuals of the `y`-independent normalized dusty-plasma system (Eqs. (4.1)–(4.5))
evaluated at `(x, z, t)` with cubic Tsallis electron density `tsallisTaylor3 P.q φ`. -/
@[expose] noncomputable def reduced2dResiduals (P : NormalizedPlasmaParams)
    (n vx vy vz φ : ℝ → ℝ → ℝ → ℝ) (x z t : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (partialTau n x z t + partialXi (fun a b c ↦ n a b c * vx a b c) x z t +
      partialChi (fun a b c ↦ n a b c * vz a b c) x z t,
   partialTau vx x z t + (vx x z t * partialXi vx x z t + vz x z t * partialChi vx x z t) +
      partialXi φ x z t - vy x z t,
   partialTau vy x z t +
      (vx x z t * partialXi vy x z t + vz x z t * partialChi vy x z t) + vx x z t,
   partialTau vz x z t + (vx x z t * partialXi vz x z t + vz x z t * partialChi vz x z t) +
      partialChi φ x z t,
   partialXi (partialXi φ) x z t + partialChi (partialChi φ) x z t -
      P.β * (tsallisTaylor3 P.q (φ x z t) - P.δ₁ * n x z t + P.δ₂))

/-- Unapplied definitional equation for `reduced2dResiduals`. -/
theorem reduced2dResiduals_def (P : NormalizedPlasmaParams) (n vx vy vz φ : ℝ → ℝ → ℝ → ℝ) :
    reduced2dResiduals P n vx vy vz φ = fun x z t ↦
      (partialTau n x z t + partialXi (fun a b c ↦ n a b c * vx a b c) x z t +
          partialChi (fun a b c ↦ n a b c * vz a b c) x z t,
       partialTau vx x z t + (vx x z t * partialXi vx x z t + vz x z t * partialChi vx x z t) +
          partialXi φ x z t - vy x z t,
       partialTau vy x z t +
          (vx x z t * partialXi vy x z t + vz x z t * partialChi vy x z t) + vx x z t,
       partialTau vz x z t + (vx x z t * partialXi vz x z t + vz x z t * partialChi vz x z t) +
          partialChi φ x z t,
       partialXi (partialXi φ) x z t + partialChi (partialChi φ) x z t -
          P.β * (tsallisTaylor3 P.q (φ x z t) - P.δ₁ * n x z t + P.δ₂)) := rfl

/-- Pointwise evaluation of `reduced2dResiduals`. -/
@[simp] theorem reduced2dResiduals_apply (P : NormalizedPlasmaParams)
    (n vx vy vz φ : ℝ → ℝ → ℝ → ℝ) (x z t : ℝ) :
    reduced2dResiduals P n vx vy vz φ x z t =
      (partialTau n x z t + partialXi (fun a b c ↦ n a b c * vx a b c) x z t +
          partialChi (fun a b c ↦ n a b c * vz a b c) x z t,
       partialTau vx x z t + (vx x z t * partialXi vx x z t + vz x z t * partialChi vx x z t) +
          partialXi φ x z t - vy x z t,
       partialTau vy x z t +
          (vx x z t * partialXi vy x z t + vz x z t * partialChi vy x z t) + vx x z t,
       partialTau vz x z t + (vx x z t * partialXi vz x z t + vz x z t * partialChi vz x z t) +
          partialChi φ x z t,
       partialXi (partialXi φ) x z t + partialChi (partialChi φ) x z t -
          P.β * (tsallisTaylor3 P.q (φ x z t) - P.δ₁ * n x z t + P.δ₂)) := rfl

/-- Equivalence between the 3D normalized governing residuals (Eqs. (3.1)–(3.3)) and the
reduced 2D residuals (Eqs. (4.1)–(4.5)) for `y`-independent fields. -/
theorem normalized_to_reduced2d_of_y_indep (P : NormalizedPlasmaParams)
    (n vx vy vz φ : ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    let n3 : ℝ → ℝ → ℝ → ℝ → ℝ := fun a _ c d ↦ n a c d
    let v3 : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℝ := fun a _ c d ↦ (vx a c d, vy a c d, vz a c d)
    let φ3 : ℝ → ℝ → ℝ → ℝ → ℝ := fun a _ c d ↦ φ a c d
    let ne3 : ℝ → ℝ → ℝ → ℝ → ℝ := fun a _ c d ↦ tsallisTaylor3 P.q (φ a c d)
    let r := reduced2dResiduals P n vx vy vz φ x z t
    normalizedContinuityResidual n3 v3 x y z t = r.1 ∧
    normalizedMomentumResidual v3 φ3 x y z t = (r.2.1, r.2.2.1, r.2.2.2.1) ∧
    normalizedPoissonResidual P.β P.δ₁ P.δ₂ ne3 n3 φ3 x y z t = r.2.2.2.2 := by
  have h0 : ∀ a : ℝ, deriv (fun _ : ℝ ↦ a) y = 0 := fun a ↦ congrFun (deriv_const' a) y
  have hz6 : deriv (fun y' : ℝ ↦ deriv (fun _ : ℝ ↦ φ x z t) y') y = 0 := by
    rw [show (fun y' : ℝ ↦ deriv (fun _ : ℝ ↦ φ x z t) y') = fun _ ↦ (0 : ℝ) from
      funext fun y' ↦ congrFun (deriv_const' _) y']
    exact h0 0
  simp only [reduced2dResiduals_apply, partialXi_apply, partialChi_apply, partialTau_apply]
  change (deriv (fun t' ↦ n x z t') t + deriv (fun s ↦ n s z t * vx s z t) x +
      deriv (fun _ : ℝ ↦ n x z t * vy x z t) y + deriv (fun z' ↦ n x z' t * vz x z' t) z = _) ∧
    ((deriv (fun t' ↦ vx x z t') t + (vx x z t * deriv (fun s ↦ vx s z t) x +
        vy x z t * deriv (fun _ : ℝ ↦ vx x z t) y + vz x z t * deriv (fun z' ↦ vx x z' t) z) +
        deriv (fun s ↦ φ s z t) x - vy x z t,
      deriv (fun t' ↦ vy x z t') t + (vx x z t * deriv (fun s ↦ vy s z t) x +
        vy x z t * deriv (fun _ : ℝ ↦ vy x z t) y + vz x z t * deriv (fun z' ↦ vy x z' t) z) +
        deriv (fun _ : ℝ ↦ φ x z t) y + vx x z t,
      deriv (fun t' ↦ vz x z t') t + (vx x z t * deriv (fun s ↦ vz s z t) x +
        vy x z t * deriv (fun _ : ℝ ↦ vz x z t) y + vz x z t * deriv (fun z' ↦ vz x z' t) z) +
        deriv (fun z' ↦ φ x z' t) z) = _) ∧
    (deriv (fun s ↦ deriv (fun s' ↦ φ s' z t) s) x +
      deriv (fun y' ↦ deriv (fun _ : ℝ ↦ φ x z t) y') y +
      deriv (fun z' ↦ deriv (fun z'' ↦ φ x z'' t) z') z -
      P.β * (tsallisTaylor3 P.q (φ x z t) - P.δ₁ * n x z t + P.δ₂) = _)
  rw [h0 (n x z t * vy x z t), h0 (vx x z t), h0 (vy x z t), h0 (vz x z t), h0 (φ x z t), hz6]
  refine ⟨by ring, ?_, by ring⟩; ext <;> ring

/-! ### Linearized `5 × 5` Dispersion Matrix and Low-Frequency Dispersion (Eq. (4.7)) -/

/-- The `5 × 5` complex linearized dispersion matrix (lines 138–144 of `arXiv:2310.03329v1`) for
perturbations proportional to `exp(i (k_x x + k_z z - ω t))`. -/
@[expose] def dispersionMatrix (a₁ β δ₁ kx kz ω : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -Complex.I * ω | 0, 1 => Complex.I * kx | 0, 3 => Complex.I * kz
    | 1, 1 => -Complex.I * ω | 1, 2 => -1 | 1, 4 => Complex.I * kx
    | 2, 1 => 1 | 2, 2 => -Complex.I * ω
    | 3, 3 => -Complex.I * ω | 3, 4 => Complex.I * kz
    | 4, 0 => β * δ₁ | 4, 4 => -(kx ^ 2 + kz ^ 2 + a₁ * β)
    | _, _ => 0

/-- Exact closed-form evaluation of the `5 × 5` linearized dispersion determinant
(lines 138–145). -/
theorem det_dispersionMatrix (a₁ β δ₁ kx kz ω : ℂ) :
    Matrix.det (dispersionMatrix a₁ β δ₁ kx kz ω) =
      ω ^ 2 * (1 - ω ^ 2) * (kx ^ 2 + kz ^ 2 + a₁ * β) +
        β * δ₁ * ω ^ 2 * kx ^ 2 - β * δ₁ * kz ^ 2 * (1 - ω ^ 2) := by
  have hdet3 : ∀ (A : Matrix (Fin 3) (Fin 3) ℂ), A.det =
      A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) - A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
        A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) := fun A ↦ by rw [Matrix.det_fin_three]; ring
  have hdet4 : ∀ (A : Matrix (Fin 4) (Fin 4) ℂ), A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
        A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
        A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
        A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
        A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
    intro A; rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, hdet3, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl, Fin.succAbove]
    norm_num; ring
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl, hdet4,
    Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 4).succ = 3 from rfl, show (3 : Fin 4).succ = 4 from rfl, Fin.succAbove,
    dispersionMatrix, Matrix.of_apply]
  norm_num
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  ring_nf; rw [hI4, Complex.I_sq]; ring

/-- Low-frequency (`ω² ≪ 1`, replacing `1 - ω²` by `1`) dispersion relation derived from the
vanishing of `det_dispersionMatrix` (Eq. (4.7)). Note that in printed Eq. (4.7) on line
149, the coefficient of `k_z²` is written as `1 + 1/(β δ₁)` rather than `1/(β δ₁)`; both share
the identical long-wavelength phase velocity limit `ω² / k_z² → δ₁ / a₁` as `(k_x, k_z) → 0`. -/
theorem lowFreqDispersion_of_det_eq_zero {a₁ β δ₁ kx kz ω : ℝ} (hβ : β ≠ 0) (hδ₁ : δ₁ ≠ 0)
    (hlow : ω ^ 2 * 1 * (kx ^ 2 + kz ^ 2 + a₁ * β) +
      β * δ₁ * ω ^ 2 * kx ^ 2 - β * δ₁ * kz ^ 2 * 1 = 0) :
    ω ^ 2 * (a₁ / δ₁ + (1 + 1 / (β * δ₁)) * kx ^ 2 + (1 / (β * δ₁)) * kz ^ 2) = kz ^ 2 := by
  have h1 : β * δ₁ * (ω ^ 2 * (a₁ / δ₁ + (1 + 1 / (β * δ₁)) * kx ^ 2 +
      (1 / (β * δ₁)) * kz ^ 2) - kz ^ 2) = 0 := by
    calc β * δ₁ * (ω ^ 2 * (a₁ / δ₁ + (1 + 1 / (β * δ₁)) * kx ^ 2 +
            (1 / (β * δ₁)) * kz ^ 2) - kz ^ 2)
        = ω ^ 2 * 1 * (kx ^ 2 + kz ^ 2 + a₁ * β) + β * δ₁ * ω ^ 2 * kx ^ 2 -
            β * δ₁ * kz ^ 2 * 1 := by field_simp; ring
      _ = 0 := hlow
  rcases mul_eq_zero.mp h1 with hβδ | hres
  · exact absurd hβδ (mul_ne_zero hβ hδ₁)
  · exact sub_eq_zero.mp hres

/-- Long-wavelength (`(k_x, k_z) → (0, 0)`) phase velocity limit `ω² / k_z² → δ₁ / a₁`, shared by
both the exact low-frequency dispersion relation and the printed Eq. (4.7) form. -/
theorem lowFreqPhaseVelocitySq_tendsto {a₁ β δ₁ c_z : ℝ} (ha₁ : a₁ ≠ 0) (hδ₁ : δ₁ ≠ 0) :
    Filter.Tendsto
      (fun k : ℝ × ℝ ↦ (a₁ / δ₁ + (1 + 1 / (β * δ₁)) * k.1 ^ 2 + c_z * k.2 ^ 2)⁻¹)
      (nhds (0, 0)) (nhds (δ₁ / a₁)) := by
  have hcont : Continuous
      (fun k : ℝ × ℝ ↦ a₁ / δ₁ + (1 + 1 / (β * δ₁)) * k.1 ^ 2 + c_z * k.2 ^ 2) := by fun_prop
  have hlim : Filter.Tendsto
      (fun k : ℝ × ℝ ↦ a₁ / δ₁ + (1 + 1 / (β * δ₁)) * k.1 ^ 2 + c_z * k.2 ^ 2)
      (nhds (0, 0)) (nhds (a₁ / δ₁)) := by simpa using hcont.tendsto (0, 0)
  simpa [inv_div] using hlim.inv₀ (div_ne_zero ha₁ hδ₁)

/-! ### Gardner–Morikawa Stretched Coordinates (Eqs. (4.8)–(4.10)) and Stretched PDE System
(Eqs. (4.16)–(4.20)) -/

/-- Stretched coordinates `(ξ, χ, τ) = (ε (z - V t), ε² x, ε³ t)` (Eqs. (4.8)–(4.10)). -/
@[expose] def stretchedCoords (V ε x z t : ℝ) : ℝ × ℝ × ℝ := (ε * (z - V * t), ε ^ 2 * x, ε ^ 3 * t)

/-- Unapplied definitional equation for `stretchedCoords`. -/
theorem stretchedCoords_def (V ε : ℝ) :
    stretchedCoords V ε = fun x z t ↦ (ε * (z - V * t), ε ^ 2 * x, ε ^ 3 * t) := rfl

/-- Pointwise evaluation of `stretchedCoords`. -/
@[simp] theorem stretchedCoords_apply (V ε x z t : ℝ) :
    stretchedCoords V ε x z t = (ε * (z - V * t), ε ^ 2 * x, ε ^ 3 * t) := rfl

/-- Residuals of the reduced 2D system transformed into the stretched coordinates `(ξ, χ, τ)`
(Eqs. (4.16)–(4.20), lines 181–193). -/
@[expose] noncomputable def stretchedSystemResiduals (P : NormalizedPlasmaParams) (V ε : ℝ)
    (n vx vy vz φ : ℝ → ℝ → ℝ → ℝ) (ξ χ τ : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (-ε * V * partialXi n ξ χ τ + ε ^ 3 * partialTau n ξ χ τ +
      ε ^ 2 * partialChi (fun s y t ↦ n s y t * vx s y t) ξ χ τ +
      ε * partialXi (fun s y t ↦ n s y t * vz s y t) ξ χ τ,
   -ε * V * partialXi vx ξ χ τ + ε ^ 3 * partialTau vx ξ χ τ + ε ^ 2 * partialChi φ ξ χ τ +
      (ε ^ 2 * vx ξ χ τ * partialChi vx ξ χ τ + ε * vz ξ χ τ * partialXi vx ξ χ τ) - vy ξ χ τ,
   -ε * V * partialXi vy ξ χ τ + ε ^ 3 * partialTau vy ξ χ τ + vx ξ χ τ +
      (ε ^ 2 * vx ξ χ τ * partialChi vy ξ χ τ + ε * vz ξ χ τ * partialXi vy ξ χ τ),
   -ε * V * partialXi vz ξ χ τ + ε ^ 3 * partialTau vz ξ χ τ + ε * partialXi φ ξ χ τ +
      (ε ^ 2 * vx ξ χ τ * partialChi vz ξ χ τ + ε * vz ξ χ τ * partialXi vz ξ χ τ),
   ε ^ 4 * partialChi (partialChi φ) ξ χ τ + ε ^ 2 * partialXi (partialXi φ) ξ χ τ -
      P.β * (tsallisTaylor3 P.q (φ ξ χ τ) - P.δ₁ * n ξ χ τ + P.δ₂))

/-- Unapplied definitional equation for `stretchedSystemResiduals`. -/
theorem stretchedSystemResiduals_def (P : NormalizedPlasmaParams) (V ε : ℝ)
    (n vx vy vz φ : ℝ → ℝ → ℝ → ℝ) :
    stretchedSystemResiduals P V ε n vx vy vz φ = fun ξ χ τ ↦
      (-ε * V * partialXi n ξ χ τ + ε ^ 3 * partialTau n ξ χ τ +
          ε ^ 2 * partialChi (fun s y t ↦ n s y t * vx s y t) ξ χ τ +
          ε * partialXi (fun s y t ↦ n s y t * vz s y t) ξ χ τ,
       -ε * V * partialXi vx ξ χ τ + ε ^ 3 * partialTau vx ξ χ τ + ε ^ 2 * partialChi φ ξ χ τ +
          (ε ^ 2 * vx ξ χ τ * partialChi vx ξ χ τ + ε * vz ξ χ τ * partialXi vx ξ χ τ) - vy ξ χ τ,
       -ε * V * partialXi vy ξ χ τ + ε ^ 3 * partialTau vy ξ χ τ + vx ξ χ τ +
          (ε ^ 2 * vx ξ χ τ * partialChi vy ξ χ τ + ε * vz ξ χ τ * partialXi vy ξ χ τ),
       -ε * V * partialXi vz ξ χ τ + ε ^ 3 * partialTau vz ξ χ τ + ε * partialXi φ ξ χ τ +
          (ε ^ 2 * vx ξ χ τ * partialChi vz ξ χ τ + ε * vz ξ χ τ * partialXi vz ξ χ τ),
       ε ^ 4 * partialChi (partialChi φ) ξ χ τ + ε ^ 2 * partialXi (partialXi φ) ξ χ τ -
          P.β * (tsallisTaylor3 P.q (φ ξ χ τ) - P.δ₁ * n ξ χ τ + P.δ₂)) := rfl

/-- Pointwise evaluation of `stretchedSystemResiduals`. -/
@[simp] theorem stretchedSystemResiduals_apply (P : NormalizedPlasmaParams) (V ε : ℝ)
    (n vx vy vz φ : ℝ → ℝ → ℝ → ℝ) (ξ χ τ : ℝ) :
    stretchedSystemResiduals P V ε n vx vy vz φ ξ χ τ =
      (-ε * V * partialXi n ξ χ τ + ε ^ 3 * partialTau n ξ χ τ +
          ε ^ 2 * partialChi (fun s y t ↦ n s y t * vx s y t) ξ χ τ +
          ε * partialXi (fun s y t ↦ n s y t * vz s y t) ξ χ τ,
       -ε * V * partialXi vx ξ χ τ + ε ^ 3 * partialTau vx ξ χ τ + ε ^ 2 * partialChi φ ξ χ τ +
          (ε ^ 2 * vx ξ χ τ * partialChi vx ξ χ τ + ε * vz ξ χ τ * partialXi vx ξ χ τ) - vy ξ χ τ,
       -ε * V * partialXi vy ξ χ τ + ε ^ 3 * partialTau vy ξ χ τ + vx ξ χ τ +
          (ε ^ 2 * vx ξ χ τ * partialChi vy ξ χ τ + ε * vz ξ χ τ * partialXi vy ξ χ τ),
       -ε * V * partialXi vz ξ χ τ + ε ^ 3 * partialTau vz ξ χ τ + ε * partialXi φ ξ χ τ +
          (ε ^ 2 * vx ξ χ τ * partialChi vz ξ χ τ + ε * vz ξ χ τ * partialXi vz ξ χ τ),
       ε ^ 4 * partialChi (partialChi φ) ξ χ τ + ε ^ 2 * partialXi (partialXi φ) ξ χ τ -
          P.β * (tsallisTaylor3 P.q (φ ξ χ τ) - P.δ₁ * n ξ χ τ + P.δ₂)) := rfl

private lemma partialXi_pullback {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (V ε x z t : ℝ) :
    partialXi (fun a b c ↦ g (ε * (b - V * c)) (ε ^ 2 * a) (ε ^ 3 * c)) x z t =
      ε ^ 2 * partialChi g (ε * (z - V * t)) (ε ^ 2 * x) (ε ^ 3 * t) := by
  have hline : HasDerivAt (fun s : ℝ ↦ ε ^ 2 * s) (ε ^ 2) x := by
    simpa using (hasDerivAt_id x).const_mul (ε ^ 2)
  have hd : HasDerivAt (fun a ↦ g (ε * (z - V * t)) (ε ^ 2 * a) (ε ^ 3 * t))
      (partialChi g (ε * (z - V * t)) (ε ^ 2 * x) (ε ^ 3 * t) * ε ^ 2) x :=
    (hasDerivAt_chi hg (ε * (z - V * t)) (ε ^ 2 * x) (ε ^ 3 * t)).comp x hline
  rw [partialXi_apply, hd.deriv]; ring

private lemma partialChi_pullback {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (V ε x z t : ℝ) :
    partialChi (fun a b c ↦ g (ε * (b - V * c)) (ε ^ 2 * a) (ε ^ 3 * c)) x z t =
      ε * partialXi g (ε * (z - V * t)) (ε ^ 2 * x) (ε ^ 3 * t) := by
  have hline : HasDerivAt (fun b : ℝ ↦ ε * (b - V * t)) ε z := by
    simpa using ((hasDerivAt_id z).sub_const (V * t)).const_mul ε
  have hd : HasDerivAt ((fun u ↦ g u (ε ^ 2 * x) (ε ^ 3 * t)) ∘ fun b ↦ ε * (b - V * t))
      (partialXi g (ε * (z - V * t)) (ε ^ 2 * x) (ε ^ 3 * t) * ε) z :=
    (hasDerivAt_xi hg (ε * (z - V * t)) (ε ^ 2 * x) (ε ^ 3 * t)).comp z hline
  rw [partialChi_apply, show (fun b ↦ g (ε * (b - V * t)) (ε ^ 2 * x) (ε ^ 3 * t)) =
    (fun u ↦ g u (ε ^ 2 * x) (ε ^ 3 * t)) ∘ fun b ↦ ε * (b - V * t) from rfl, hd.deriv]; ring

private lemma partialTau_pullback {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (V ε x z t : ℝ) :
    partialTau (fun a b c ↦ g (ε * (b - V * c)) (ε ^ 2 * a) (ε ^ 3 * c)) x z t =
      -ε * V * partialXi g (ε * (z - V * t)) (ε ^ 2 * x) (ε ^ 3 * t) +
        ε ^ 3 * partialTau g (ε * (z - V * t)) (ε ^ 2 * x) (ε ^ 3 * t) := by
  let F : ℝ × ℝ × ℝ → ℝ := fun q ↦ g q.1 q.2.1 q.2.2
  let γ : ℝ → ℝ × ℝ × ℝ := fun c ↦ (ε * (z - V * c), ε ^ 2 * x, ε ^ 3 * c)
  have h1 : HasDerivAt (fun c : ℝ ↦ ε * (z - V * c)) (-ε * V) t := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (((hasDerivAt_id t).const_mul V).const_sub z).const_mul ε
  have h3 : HasDerivAt (fun c : ℝ ↦ ε ^ 3 * c) (ε ^ 3) t := by
    simpa using (hasDerivAt_id t).const_mul (ε ^ 3)
  have hγ : HasDerivAt γ (-ε * V, 0, ε ^ 3) t :=
    HasFDerivAtFilter.prodMk h1 (HasFDerivAtFilter.prodMk (hasDerivAt_const t (ε ^ 2 * x)) h3)
  have hd : HasDerivAt (F ∘ γ) (fderiv ℝ F (γ t) (-ε * V, 0, ε ^ 3)) t :=
    (hg.differentiable (by decide) (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
  have hvec : ((-ε * V : ℝ), (0 : ℝ), ε ^ 3) =
      (-ε * V) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + ε ^ 3 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  change deriv (F ∘ γ) t = _
  rw [hd.deriv, hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialXi_eq_fderiv hg, ← partialTau_eq_fderiv hg]

/-- Exact chain-rule transformation between the reduced 2D system (Eqs. (4.1)–(4.5)) and the
stretched-coordinate system (Eqs. (4.16)–(4.20)) for smooth fields and `ε ≠ 0`. -/
theorem reduced2d_to_stretched_system (P : NormalizedPlasmaParams) (V ε : ℝ)
    (n vx vy vz φ : ℝ → ℝ → ℝ → ℝ)
    (hn : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ n p.1 p.2.1 p.2.2))
    (hvx : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ vx p.1 p.2.1 p.2.2))
    (hvy : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ vy p.1 p.2.1 p.2.2))
    (hvz : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ vz p.1 p.2.1 p.2.2))
    (hφ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ φ p.1 p.2.1 p.2.2)) (hε : ε ≠ 0) :
    let pb (g : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
      fun x z t ↦ g (ε * (z - V * t)) (ε ^ 2 * x) (ε ^ 3 * t)
    (∀ x z t : ℝ,
      reduced2dResiduals P (pb n) (pb vx) (pb vy) (pb vz) (pb φ) x z t =
        stretchedSystemResiduals P V ε n vx vy vz φ
          (ε * (z - V * t)) (ε ^ 2 * x) (ε ^ 3 * t)) ∧
    ((∀ x z t : ℝ, reduced2dResiduals P (pb n) (pb vx) (pb vy) (pb vz) (pb φ) x z t = 0) ↔
      (∀ ξ χ τ : ℝ, stretchedSystemResiduals P V ε n vx vy vz φ ξ χ τ = 0)) := by
  intro pb
  have hpb_smooth : ∀ {g : ℝ → ℝ → ℝ → ℝ}, IsSmooth3 g → IsSmooth3 (pb g) := fun hg ↦
    hg.comp ((contDiff_const.mul
      (contDiff_snd.fst.sub (contDiff_const.mul contDiff_snd.snd))).prodMk
        ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd.snd)))
  have hpt : ∀ x z t : ℝ,
      reduced2dResiduals P (pb n) (pb vx) (pb vy) (pb vz) (pb φ) x z t =
        stretchedSystemResiduals P V ε n vx vy vz φ
          (ε * (z - V * t)) (ε ^ 2 * x) (ε ^ 3 * t) := by
    intro x z t
    have h2x : partialXi (partialXi (pb φ)) x z t =
        ε ^ 4 * partialChi (partialChi φ) (ε * (z - V * t)) (ε ^ 2 * x) (ε ^ 3 * t) := by
      rw [partialXi_congr (fun a b c ↦ partialXi_pullback hφ V ε a b c),
        partialXi_const_mul (hpb_smooth (isSmooth3_partialChi hφ)),
        partialXi_pullback (isSmooth3_partialChi hφ)]; ring
    have h2z : partialChi (partialChi (pb φ)) x z t =
        ε ^ 2 * partialXi (partialXi φ) (ε * (z - V * t)) (ε ^ 2 * x) (ε ^ 3 * t) := by
      rw [partialChi_congr (fun a b c ↦ partialChi_pullback hφ V ε a b c),
        partialChi_const_mul (hpb_smooth (isSmooth3_partialXi hφ)),
        partialChi_pullback (isSmooth3_partialXi hφ)]; ring
    simp only [reduced2dResiduals_apply, stretchedSystemResiduals_apply]
    rw [partialTau_pullback hn, partialXi_pullback (isSmooth3_mul hn hvx),
      partialChi_pullback (isSmooth3_mul hn hvz),
      partialTau_pullback hvx, partialXi_pullback hvx, partialChi_pullback hvx,
      partialXi_pullback hφ,
      partialTau_pullback hvy, partialXi_pullback hvy, partialChi_pullback hvy,
      partialTau_pullback hvz, partialXi_pullback hvz, partialChi_pullback hvz,
      partialChi_pullback hφ, h2x, h2z]
    dsimp only [pb]; ext <;> ring
  refine ⟨hpt, ⟨fun h ξ χ τ ↦ ?_, fun h x z t ↦ by rw [hpt]; exact h _ _ _⟩⟩
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  have hε3 : ε ^ 3 ≠ 0 := pow_ne_zero 3 hε
  have h0 := h (χ / ε ^ 2) (ξ / ε + V * (τ / ε ^ 3)) (τ / ε ^ 3)
  rw [hpt] at h0
  rwa [show ε * (ξ / ε + V * (τ / ε ^ 3) - V * (τ / ε ^ 3)) = ξ by field_simp; ring,
    show ε ^ 2 * (χ / ε ^ 2) = χ by field_simp, show ε ^ 3 * (τ / ε ^ 3) = τ by field_simp] at h0

/-! ### Dusty-Plasma KP Coefficients (Eq. (4.21), lines 199–200) and RPT Derivation
(Eqs. (4.11)–(4.15)) -/

/-- Squared linear ion-acoustic phase velocity `V² = δ₁ / a₁` (line 200). -/
@[expose] noncomputable def kpPhaseVelocitySq (P : NormalizedPlasmaParams) : ℝ :=
  P.δ₁ / tsallisCoeffA1 P.q

/-- Linear ion-acoustic phase velocity `V = √(δ₁ / a₁)` (line 200). -/
@[expose] noncomputable def kpPhaseVelocity (P : NormalizedPlasmaParams) : ℝ :=
  Real.sqrt (kpPhaseVelocitySq P)

/-- Nonlinearity coefficient `A = (-2 b₁ V² + 3 a₁) / (2 a₁ V)` (Eq. (4.21), line 199). -/
@[expose] noncomputable def kpCoeffA (P : NormalizedPlasmaParams) : ℝ :=
  (-2 * tsallisCoeffB1 P.q * kpPhaseVelocitySq P + 3 * tsallisCoeffA1 P.q) /
    (2 * tsallisCoeffA1 P.q * kpPhaseVelocity P)

/-- Longitudinal dispersion coefficient `B = V / (2 a₁ β)` (Eq. (4.21), line 199). -/
@[expose] noncomputable def kpCoeffB (P : NormalizedPlasmaParams) : ℝ :=
  kpPhaseVelocity P / (2 * tsallisCoeffA1 P.q * P.β)

/-- Transverse diffraction coefficient `C = V / 2` (Eq. (4.21), line 199). -/
@[expose] noncomputable def kpCoeffC (P : NormalizedPlasmaParams) : ℝ :=
  kpPhaseVelocity P / 2

theorem kpPhaseVelocitySq_pos (P : NormalizedPlasmaParams) : 0 < kpPhaseVelocitySq P :=
  div_pos P.hδ₁ (tsallisCoeffA1_pos P.hq)

theorem kpPhaseVelocity_sq (P : NormalizedPlasmaParams) :
    (kpPhaseVelocity P) ^ 2 = kpPhaseVelocitySq P :=
  Real.sq_sqrt (kpPhaseVelocitySq_pos P).le

theorem kpPhaseVelocity_pos (P : NormalizedPlasmaParams) : 0 < kpPhaseVelocity P :=
  Real.sqrt_pos.mpr (kpPhaseVelocitySq_pos P)

theorem kpCoeffB_pos (P : NormalizedPlasmaParams) : 0 < kpCoeffB P :=
  div_pos (kpPhaseVelocity_pos P)
    (mul_pos (mul_pos (by norm_num) (tsallisCoeffA1_pos P.hq)) P.hβ)

theorem kpCoeffC_pos (P : NormalizedPlasmaParams) : 0 < kpCoeffC P :=
  half_pos (kpPhaseVelocity_pos P)

/-- Closed-form expression for `kpCoeffA P` in terms of `q` and `δ₁` when
`a₁ = (q + 1) / 2` and `b₁ = (q + 1)(3 - q) / 8`. -/
theorem kpCoeffA_eq (P : NormalizedPlasmaParams)
    (ha₁ : tsallisCoeffA1 P.q = (P.q + 1) / 2)
    (hb₁ : tsallisCoeffB1 P.q = (P.q + 1) * (3 - P.q) / 8) :
    kpCoeffA P =
      (3 * (P.q + 1) - (3 - P.q) * P.δ₁) /
        (2 * (P.q + 1) * Real.sqrt (2 * P.δ₁ / (P.q + 1))) := by
  have hq1 : P.q + 1 ≠ 0 := by linarith [P.hq]
  have hsq : kpPhaseVelocitySq P = 2 * P.δ₁ / (P.q + 1) := by
    simp only [kpPhaseVelocitySq, ha₁]; field_simp
  simp only [kpCoeffA, kpPhaseVelocity, hsq, ha₁, hb₁]; field_simp; ring

/-- Unscaled Kadomtsev–Petviashvili differential residual (Eq. (4.21), line 197):
`∂_ξ(∂_τ φ₁ + A φ₁ ∂_ξ φ₁ + B ∂_ξ³ φ₁) - C ∂_χ² φ₁`. -/
@[expose] noncomputable def unscaledKpResidual (A B C : ℝ) (φ₁ : ℝ → ℝ → ℝ → ℝ) (ξ χ τ : ℝ) : ℝ :=
  partialXi (fun s y t ↦ partialTau φ₁ s y t + A * φ₁ s y t * partialXi φ₁ s y t +
    B * partialXi (partialXi (partialXi φ₁)) s y t) ξ χ τ - C * partialChi (partialChi φ₁) ξ χ τ

/-- Unapplied definitional equation for `unscaledKpResidual`. -/
theorem unscaledKpResidual_def (A B C : ℝ) (φ₁ : ℝ → ℝ → ℝ → ℝ) :
    unscaledKpResidual A B C φ₁ = fun ξ χ τ ↦
      partialXi (fun s y t ↦ partialTau φ₁ s y t + A * φ₁ s y t * partialXi φ₁ s y t +
        B * partialXi (partialXi (partialXi φ₁)) s y t) ξ χ τ -
      C * partialChi (partialChi φ₁) ξ χ τ := rfl

/-- Pointwise evaluation of `unscaledKpResidual`. -/
@[simp] theorem unscaledKpResidual_apply (A B C : ℝ) (φ₁ : ℝ → ℝ → ℝ → ℝ) (ξ χ τ : ℝ) :
    unscaledKpResidual A B C φ₁ ξ χ τ =
      partialXi (fun s y t ↦ partialTau φ₁ s y t + A * φ₁ s y t * partialXi φ₁ s y t +
        B * partialXi (partialXi (partialXi φ₁)) s y t) ξ χ τ -
      C * partialChi (partialChi φ₁) ξ χ τ := rfl

/-- Truncated RPT ion density expansion `n = 1 + ε² n₁ + ε⁴ n₂` (Eq. (4.11), line 165). -/
@[expose] def rptDensity (n₁ n₂ : ℝ → ℝ → ℝ → ℝ) (ε ξ χ τ : ℝ) : ℝ :=
  1 + ε ^ 2 * n₁ ξ χ τ + ε ^ 4 * n₂ ξ χ τ

/-- Truncated RPT `x`-velocity expansion `v_x = ε³ vx₁ + ε⁵ vx₂` (Eq. (4.12), line 168). -/
@[expose] def rptVelX (vx₁ vx₂ : ℝ → ℝ → ℝ → ℝ) (ε ξ χ τ : ℝ) : ℝ :=
  ε ^ 3 * vx₁ ξ χ τ + ε ^ 5 * vx₂ ξ χ τ

/-- Truncated RPT `y`-velocity expansion `v_y = ε³ vy₁ + ε⁵ vy₂` (Eq. (4.13), line 171). -/
@[expose] def rptVelY (vy₁ vy₂ : ℝ → ℝ → ℝ → ℝ) (ε ξ χ τ : ℝ) : ℝ :=
  ε ^ 3 * vy₁ ξ χ τ + ε ^ 5 * vy₂ ξ χ τ

/-- Truncated RPT `z`-velocity expansion `v_z = ε² vz₁ + ε⁴ vz₂` (Eq. (4.14), line 174). -/
@[expose] def rptVelZ (vz₁ vz₂ : ℝ → ℝ → ℝ → ℝ) (ε ξ χ τ : ℝ) : ℝ :=
  ε ^ 2 * vz₁ ξ χ τ + ε ^ 4 * vz₂ ξ χ τ

/-- Truncated RPT electrostatic potential expansion `ϕ = ε² ϕ₁ + ε⁴ ϕ₂`
(Eq. (4.15), line 177). -/
@[expose] def rptPotential (φ₁ φ₂ : ℝ → ℝ → ℝ → ℝ) (ε ξ χ τ : ℝ) : ℝ :=
  ε ^ 2 * φ₁ ξ χ τ + ε ^ 4 * φ₂ ξ χ τ

private lemma partialChi_add {f g : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hg : IsSmooth3 g)
    (ξ χ τ : ℝ) :
    partialChi (fun s y t ↦ f s y t + g s y t) ξ χ τ =
      partialChi f ξ χ τ + partialChi g ξ χ τ :=
  ((hasDerivAt_chi hf ξ χ τ).add (hasDerivAt_chi hg ξ χ τ)).deriv

private lemma partialTau_add {f g : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hg : IsSmooth3 g)
    (ξ χ τ : ℝ) :
    partialTau (fun s y t ↦ f s y t + g s y t) ξ χ τ =
      partialTau f ξ χ τ + partialTau g ξ χ τ :=
  ((hasDerivAt_tau hf ξ χ τ).add (hasDerivAt_tau hg ξ χ τ)).deriv

/-- Order-by-order expansion of the stretched system (Eqs. (4.16)–(4.20)) under the RPT
ansatz (Eqs. (4.11)–(4.15)): extracts the exact `O(ε²)`, `O(ε³)`, `O(ε⁴)`, and `O(ε⁵)`
coefficients of continuity, `x`-momentum, `z`-momentum, and Poisson's equation, showing in
particular that `O(ε⁴)` of `x`-momentum (Eq. (4.17)) gives `-V ∂_ξ vx₁ + ∂_χ φ₁ = 0`. -/
theorem stretched_rpt_order_expansion (P : NormalizedPlasmaParams) (V : ℝ)
    (n₁ vx₁ vy₁ vz₁ n₂ vx₂ vy₂ vz₂ φ₁ φ₂ : ℝ → ℝ → ℝ → ℝ)
    (hn₁ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ n₁ p.1 p.2.1 p.2.2))
    (hvx₁ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ vx₁ p.1 p.2.1 p.2.2))
    (hvy₁ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ vy₁ p.1 p.2.1 p.2.2))
    (hvz₁ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ vz₁ p.1 p.2.1 p.2.2))
    (hn₂ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ n₂ p.1 p.2.1 p.2.2))
    (hvx₂ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ vx₂ p.1 p.2.1 p.2.2))
    (hvy₂ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ vy₂ p.1 p.2.1 p.2.2))
    (hvz₂ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ vz₂ p.1 p.2.1 p.2.2))
    (hφ₁ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ φ₁ p.1 p.2.1 p.2.2))
    (hφ₂ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ φ₂ p.1 p.2.1 p.2.2))
    (ξ χ τ : ℝ) :
    ∃ R₁ R₂ R₄ R₅ : ℝ → ℝ, ∀ ε : ℝ,
      let res := stretchedSystemResiduals P V ε
        (rptDensity n₁ n₂ ε) (rptVelX vx₁ vx₂ ε) (rptVelY vy₁ vy₂ ε)
        (rptVelZ vz₁ vz₂ ε) (rptPotential φ₁ φ₂ ε) ξ χ τ
      res.1 = ε ^ 3 * (-V * partialXi n₁ ξ χ τ + partialXi vz₁ ξ χ τ) +
        ε ^ 5 * (-V * partialXi n₂ ξ χ τ + partialTau n₁ ξ χ τ + partialChi vx₁ ξ χ τ +
          partialXi (fun s y t ↦ vz₂ s y t + n₁ s y t * vz₁ s y t) ξ χ τ) + ε ^ 7 * R₁ ε ∧
      res.2.1 = ε ^ 3 * (-vy₁ ξ χ τ) +
        ε ^ 4 * (-V * partialXi vx₁ ξ χ τ + partialChi φ₁ ξ χ τ) + ε ^ 5 * R₂ ε ∧
      res.2.2.2.1 = ε ^ 3 * (-V * partialXi vz₁ ξ χ τ + partialXi φ₁ ξ χ τ) +
        ε ^ 5 * (-V * partialXi vz₂ ξ χ τ + partialTau vz₁ ξ χ τ +
          vz₁ ξ χ τ * partialXi vz₁ ξ χ τ + partialXi φ₂ ξ χ τ) + ε ^ 7 * R₄ ε ∧
      res.2.2.2.2 = ε ^ 2 * (-P.β * (tsallisCoeffA1 P.q * φ₁ ξ χ τ - P.δ₁ * n₁ ξ χ τ)) +
        ε ^ 4 * (partialXi (partialXi φ₁) ξ χ τ -
          P.β * (tsallisCoeffA1 P.q * φ₂ ξ χ τ +
            tsallisCoeffB1 P.q * (φ₁ ξ χ τ) ^ 2 - P.δ₁ * n₂ ξ χ τ)) + ε ^ 6 * R₅ ε := by
  have _ := hvy₁; have _ := hvx₂; have _ := hvy₂
  have h1 : ∀ ε : ℝ,
      (stretchedSystemResiduals P V ε (rptDensity n₁ n₂ ε) (rptVelX vx₁ vx₂ ε)
        (rptVelY vy₁ vy₂ ε) (rptVelZ vz₁ vz₂ ε) (rptPotential φ₁ φ₂ ε) ξ χ τ).1 =
      ε ^ 3 * (-V * partialXi n₁ ξ χ τ + partialXi vz₁ ξ χ τ) +
        ε ^ 5 * (-V * partialXi n₂ ξ χ τ + partialTau n₁ ξ χ τ + partialChi vx₁ ξ χ τ +
          partialXi (fun s y t ↦ vz₂ s y t + n₁ s y t * vz₁ s y t) ξ χ τ) +
        ε ^ 7 * (partialTau n₂ ξ χ τ +
          partialChi (fun s y t ↦ n₁ s y t * vx₁ s y t + vx₂ s y t) ξ χ τ +
          ε ^ 2 * partialChi (fun s y t ↦ n₂ s y t * vx₁ s y t + n₁ s y t * vx₂ s y t) ξ χ τ +
          ε ^ 4 * partialChi (fun s y t ↦ n₂ s y t * vx₂ s y t) ξ χ τ +
          partialXi (fun s y t ↦ n₂ s y t * vz₁ s y t + n₁ s y t * vz₂ s y t) ξ χ τ +
          ε ^ 2 * partialXi (fun s y t ↦ n₂ s y t * vz₂ s y t) ξ χ τ) := by
    intro ε
    simp only [stretchedSystemResiduals_apply]
    have h_n_xi : partialXi (rptDensity n₁ n₂ ε) ξ χ τ =
        ε ^ 2 * partialXi n₁ ξ χ τ + ε ^ 4 * partialXi n₂ ξ χ τ := by
      have hfn : rptDensity n₁ n₂ ε = fun s y t ↦
          ((1 : ℝ) + ε ^ 2 * n₁ s y t) + ε ^ 4 * n₂ s y t := rfl
      rw [hfn, partialXi_add (isSmooth3_add contDiff_const (isSmooth3_const_mul _ hn₁))
        (isSmooth3_const_mul _ hn₂), partialXi_add contDiff_const (isSmooth3_const_mul _ hn₁),
        partialXi_const_mul hn₁, partialXi_const_mul hn₂]
      simp [partialXi_apply]
    have h_n_tau : partialTau (rptDensity n₁ n₂ ε) ξ χ τ =
        ε ^ 2 * partialTau n₁ ξ χ τ + ε ^ 4 * partialTau n₂ ξ χ τ := by
      have hfn : rptDensity n₁ n₂ ε = fun s y t ↦
          ((1 : ℝ) + ε ^ 2 * n₁ s y t) + ε ^ 4 * n₂ s y t := rfl
      rw [hfn, partialTau_add (isSmooth3_add contDiff_const (isSmooth3_const_mul _ hn₁))
        (isSmooth3_const_mul _ hn₂), partialTau_add contDiff_const (isSmooth3_const_mul _ hn₁),
        partialTau_const_mul hn₁, partialTau_const_mul hn₂]
      simp [partialTau_apply]
    have h_nvx_chi : partialChi (fun s y t ↦ rptDensity n₁ n₂ ε s y t * rptVelX vx₁ vx₂ ε s y t)
        ξ χ τ =
        ε ^ 3 * partialChi vx₁ ξ χ τ +
        ε ^ 5 * partialChi (fun s y t ↦ n₁ s y t * vx₁ s y t + vx₂ s y t) ξ χ τ +
        ε ^ 7 * partialChi (fun s y t ↦ n₂ s y t * vx₁ s y t + n₁ s y t * vx₂ s y t) ξ χ τ +
        ε ^ 9 * partialChi (fun s y t ↦ n₂ s y t * vx₂ s y t) ξ χ τ := by
      have hfn : (fun s y t ↦ rptDensity n₁ n₂ ε s y t * rptVelX vx₁ vx₂ ε s y t) =
          fun s y t ↦
            ((ε ^ 3 * vx₁ s y t + ε ^ 5 * (n₁ s y t * vx₁ s y t + vx₂ s y t)) +
              ε ^ 7 * (n₂ s y t * vx₁ s y t + n₁ s y t * vx₂ s y t)) +
              ε ^ 9 * (n₂ s y t * vx₂ s y t) := by
        ext s y t; simp [rptDensity, rptVelX]; ring
      have sA := isSmooth3_const_mul (ε ^ 3) hvx₁
      have sB := isSmooth3_const_mul (ε ^ 5) (isSmooth3_add (isSmooth3_mul hn₁ hvx₁) hvx₂)
      have sC := isSmooth3_const_mul (ε ^ 7)
        (isSmooth3_add (isSmooth3_mul hn₂ hvx₁) (isSmooth3_mul hn₁ hvx₂))
      have sD := isSmooth3_const_mul (ε ^ 9) (isSmooth3_mul hn₂ hvx₂)
      rw [hfn, partialChi_add (isSmooth3_add (isSmooth3_add sA sB) sC) sD,
        partialChi_add (isSmooth3_add sA sB) sC,
        partialChi_add sA sB, partialChi_const_mul hvx₁,
        partialChi_const_mul (isSmooth3_add (isSmooth3_mul hn₁ hvx₁) hvx₂),
        partialChi_const_mul (isSmooth3_add (isSmooth3_mul hn₂ hvx₁) (isSmooth3_mul hn₁ hvx₂)),
        partialChi_const_mul (isSmooth3_mul hn₂ hvx₂)]
    have h_nvz_xi : partialXi (fun s y t ↦ rptDensity n₁ n₂ ε s y t * rptVelZ vz₁ vz₂ ε s y t)
        ξ χ τ =
        ε ^ 2 * partialXi vz₁ ξ χ τ +
        ε ^ 4 * partialXi (fun s y t ↦ vz₂ s y t + n₁ s y t * vz₁ s y t) ξ χ τ +
        ε ^ 6 * partialXi (fun s y t ↦ n₂ s y t * vz₁ s y t + n₁ s y t * vz₂ s y t) ξ χ τ +
        ε ^ 8 * partialXi (fun s y t ↦ n₂ s y t * vz₂ s y t) ξ χ τ := by
      have hfn : (fun s y t ↦ rptDensity n₁ n₂ ε s y t * rptVelZ vz₁ vz₂ ε s y t) =
          fun s y t ↦
            ((ε ^ 2 * vz₁ s y t + ε ^ 4 * (vz₂ s y t + n₁ s y t * vz₁ s y t)) +
              ε ^ 6 * (n₂ s y t * vz₁ s y t + n₁ s y t * vz₂ s y t)) +
              ε ^ 8 * (n₂ s y t * vz₂ s y t) := by
        ext s y t; simp [rptDensity, rptVelZ]; ring
      have sA := isSmooth3_const_mul (ε ^ 2) hvz₁
      have sB := isSmooth3_const_mul (ε ^ 4) (isSmooth3_add hvz₂ (isSmooth3_mul hn₁ hvz₁))
      have sC := isSmooth3_const_mul (ε ^ 6)
        (isSmooth3_add (isSmooth3_mul hn₂ hvz₁) (isSmooth3_mul hn₁ hvz₂))
      have sD := isSmooth3_const_mul (ε ^ 8) (isSmooth3_mul hn₂ hvz₂)
      rw [hfn, partialXi_add (isSmooth3_add (isSmooth3_add sA sB) sC) sD,
        partialXi_add (isSmooth3_add sA sB) sC,
        partialXi_add sA sB, partialXi_const_mul hvz₁,
        partialXi_const_mul (isSmooth3_add hvz₂ (isSmooth3_mul hn₁ hvz₁)),
        partialXi_const_mul (isSmooth3_add (isSmooth3_mul hn₂ hvz₁) (isSmooth3_mul hn₁ hvz₂)),
        partialXi_const_mul (isSmooth3_mul hn₂ hvz₂)]
    rw [h_n_xi, h_n_tau, h_nvx_chi, h_nvz_xi]
    ring
  have h2 : ∀ ε : ℝ,
      (stretchedSystemResiduals P V ε (rptDensity n₁ n₂ ε) (rptVelX vx₁ vx₂ ε)
        (rptVelY vy₁ vy₂ ε) (rptVelZ vz₁ vz₂ ε) (rptPotential φ₁ φ₂ ε) ξ χ τ).2.1 =
      ε ^ 3 * (-vy₁ ξ χ τ) +
        ε ^ 4 * (-V * partialXi vx₁ ξ χ τ + partialChi φ₁ ξ χ τ) +
        ε ^ 5 * (-vy₂ ξ χ τ +
          ε * (partialTau vx₁ ξ χ τ + partialChi φ₂ ξ χ τ - V * partialXi vx₂ ξ χ τ +
            (vz₁ ξ χ τ + ε ^ 2 * vz₂ ξ χ τ) *
              (partialXi vx₁ ξ χ τ + ε ^ 2 * partialXi vx₂ ξ χ τ) +
            ε ^ 2 * (vx₁ ξ χ τ + ε ^ 2 * vx₂ ξ χ τ) *
              (partialChi vx₁ ξ χ τ + ε ^ 2 * partialChi vx₂ ξ χ τ) +
            ε ^ 2 * partialTau vx₂ ξ χ τ)) := by
    intro ε
    simp only [stretchedSystemResiduals_apply]
    have h_vx_xi : partialXi (rptVelX vx₁ vx₂ ε) ξ χ τ =
        ε ^ 3 * partialXi vx₁ ξ χ τ + ε ^ 5 * partialXi vx₂ ξ χ τ := by
      have hfn : rptVelX vx₁ vx₂ ε = fun s y t ↦ ε ^ 3 * vx₁ s y t + ε ^ 5 * vx₂ s y t := rfl
      rw [hfn, partialXi_add (isSmooth3_const_mul _ hvx₁) (isSmooth3_const_mul _ hvx₂),
        partialXi_const_mul hvx₁, partialXi_const_mul hvx₂]
    have h_vx_tau : partialTau (rptVelX vx₁ vx₂ ε) ξ χ τ =
        ε ^ 3 * partialTau vx₁ ξ χ τ + ε ^ 5 * partialTau vx₂ ξ χ τ := by
      have hfn : rptVelX vx₁ vx₂ ε = fun s y t ↦ ε ^ 3 * vx₁ s y t + ε ^ 5 * vx₂ s y t := rfl
      rw [hfn, partialTau_add (isSmooth3_const_mul _ hvx₁) (isSmooth3_const_mul _ hvx₂),
        partialTau_const_mul hvx₁, partialTau_const_mul hvx₂]
    have h_vx_chi : partialChi (rptVelX vx₁ vx₂ ε) ξ χ τ =
        ε ^ 3 * partialChi vx₁ ξ χ τ + ε ^ 5 * partialChi vx₂ ξ χ τ := by
      have hfn : rptVelX vx₁ vx₂ ε = fun s y t ↦ ε ^ 3 * vx₁ s y t + ε ^ 5 * vx₂ s y t := rfl
      rw [hfn, partialChi_add (isSmooth3_const_mul _ hvx₁) (isSmooth3_const_mul _ hvx₂),
        partialChi_const_mul hvx₁, partialChi_const_mul hvx₂]
    have h_φ_chi : partialChi (rptPotential φ₁ φ₂ ε) ξ χ τ =
        ε ^ 2 * partialChi φ₁ ξ χ τ + ε ^ 4 * partialChi φ₂ ξ χ τ := by
      have hfn : rptPotential φ₁ φ₂ ε = fun s y t ↦ ε ^ 2 * φ₁ s y t + ε ^ 4 * φ₂ s y t := rfl
      rw [hfn, partialChi_add (isSmooth3_const_mul _ hφ₁) (isSmooth3_const_mul _ hφ₂),
        partialChi_const_mul hφ₁, partialChi_const_mul hφ₂]
    rw [h_vx_xi, h_vx_tau, h_vx_chi, h_φ_chi]
    simp only [rptVelY, rptVelZ, rptVelX]
    ring
  have h4 : ∀ ε : ℝ,
      (stretchedSystemResiduals P V ε (rptDensity n₁ n₂ ε) (rptVelX vx₁ vx₂ ε)
        (rptVelY vy₁ vy₂ ε) (rptVelZ vz₁ vz₂ ε) (rptPotential φ₁ φ₂ ε) ξ χ τ).2.2.2.1 =
      ε ^ 3 * (-V * partialXi vz₁ ξ χ τ + partialXi φ₁ ξ χ τ) +
        ε ^ 5 * (-V * partialXi vz₂ ξ χ τ + partialTau vz₁ ξ χ τ +
          vz₁ ξ χ τ * partialXi vz₁ ξ χ τ + partialXi φ₂ ξ χ τ) +
        ε ^ 7 * (partialTau vz₂ ξ χ τ +
          (vx₁ ξ χ τ + ε ^ 2 * vx₂ ξ χ τ) *
            (partialChi vz₁ ξ χ τ + ε ^ 2 * partialChi vz₂ ξ χ τ) +
          vz₁ ξ χ τ * partialXi vz₂ ξ χ τ + vz₂ ξ χ τ * partialXi vz₁ ξ χ τ +
          ε ^ 2 * vz₂ ξ χ τ * partialXi vz₂ ξ χ τ) := by
    intro ε
    simp only [stretchedSystemResiduals_apply]
    have h_vz_xi : partialXi (rptVelZ vz₁ vz₂ ε) ξ χ τ =
        ε ^ 2 * partialXi vz₁ ξ χ τ + ε ^ 4 * partialXi vz₂ ξ χ τ := by
      have hfn : rptVelZ vz₁ vz₂ ε = fun s y t ↦ ε ^ 2 * vz₁ s y t + ε ^ 4 * vz₂ s y t := rfl
      rw [hfn, partialXi_add (isSmooth3_const_mul _ hvz₁) (isSmooth3_const_mul _ hvz₂),
        partialXi_const_mul hvz₁, partialXi_const_mul hvz₂]
    have h_vz_tau : partialTau (rptVelZ vz₁ vz₂ ε) ξ χ τ =
        ε ^ 2 * partialTau vz₁ ξ χ τ + ε ^ 4 * partialTau vz₂ ξ χ τ := by
      have hfn : rptVelZ vz₁ vz₂ ε = fun s y t ↦ ε ^ 2 * vz₁ s y t + ε ^ 4 * vz₂ s y t := rfl
      rw [hfn, partialTau_add (isSmooth3_const_mul _ hvz₁) (isSmooth3_const_mul _ hvz₂),
        partialTau_const_mul hvz₁, partialTau_const_mul hvz₂]
    have h_vz_chi : partialChi (rptVelZ vz₁ vz₂ ε) ξ χ τ =
        ε ^ 2 * partialChi vz₁ ξ χ τ + ε ^ 4 * partialChi vz₂ ξ χ τ := by
      have hfn : rptVelZ vz₁ vz₂ ε = fun s y t ↦ ε ^ 2 * vz₁ s y t + ε ^ 4 * vz₂ s y t := rfl
      rw [hfn, partialChi_add (isSmooth3_const_mul _ hvz₁) (isSmooth3_const_mul _ hvz₂),
        partialChi_const_mul hvz₁, partialChi_const_mul hvz₂]
    have h_φ_xi : partialXi (rptPotential φ₁ φ₂ ε) ξ χ τ =
        ε ^ 2 * partialXi φ₁ ξ χ τ + ε ^ 4 * partialXi φ₂ ξ χ τ := by
      have hfn : rptPotential φ₁ φ₂ ε = fun s y t ↦ ε ^ 2 * φ₁ s y t + ε ^ 4 * φ₂ s y t := rfl
      rw [hfn, partialXi_add (isSmooth3_const_mul _ hφ₁) (isSmooth3_const_mul _ hφ₂),
        partialXi_const_mul hφ₁, partialXi_const_mul hφ₂]
    rw [h_vz_xi, h_vz_tau, h_vz_chi, h_φ_xi]
    simp only [rptVelZ, rptVelX]
    ring
  have h5 : ∀ ε : ℝ,
      (stretchedSystemResiduals P V ε (rptDensity n₁ n₂ ε) (rptVelX vx₁ vx₂ ε)
        (rptVelY vy₁ vy₂ ε) (rptVelZ vz₁ vz₂ ε) (rptPotential φ₁ φ₂ ε) ξ χ τ).2.2.2.2 =
      ε ^ 2 * (-P.β * (tsallisCoeffA1 P.q * φ₁ ξ χ τ - P.δ₁ * n₁ ξ χ τ)) +
        ε ^ 4 * (partialXi (partialXi φ₁) ξ χ τ -
          P.β * (tsallisCoeffA1 P.q * φ₂ ξ χ τ +
            tsallisCoeffB1 P.q * (φ₁ ξ χ τ) ^ 2 - P.δ₁ * n₂ ξ χ τ)) +
        ε ^ 6 * (partialChi (partialChi φ₁) ξ χ τ + partialXi (partialXi φ₂) ξ χ τ -
          P.β * (2 * tsallisCoeffB1 P.q * φ₁ ξ χ τ * φ₂ ξ χ τ +
            tsallisCoeffC1 P.q * (φ₁ ξ χ τ) ^ 3 +
            ε ^ 2 * (-partialChi (partialChi φ₂) ξ χ τ / P.β +
              tsallisCoeffB1 P.q * (φ₂ ξ χ τ) ^ 2 +
              3 * tsallisCoeffC1 P.q * (φ₁ ξ χ τ) ^ 2 * φ₂ ξ χ τ +
              ε ^ 2 * (3 * tsallisCoeffC1 P.q * φ₁ ξ χ τ * (φ₂ ξ χ τ) ^ 2 +
                ε ^ 2 * tsallisCoeffC1 P.q * (φ₂ ξ χ τ) ^ 3)))) := by
    intro ε
    simp only [stretchedSystemResiduals_apply]
    have h_taylor : ∀ x : ℝ, tsallisTaylor3 P.q x =
        1 + tsallisCoeffA1 P.q * x + tsallisCoeffB1 P.q * x ^ 2 +
          tsallisCoeffC1 P.q * x ^ 3 := fun _ ↦ rfl
    rw [h_taylor]
    have h_φ_xx : partialXi (partialXi (rptPotential φ₁ φ₂ ε)) ξ χ τ =
        ε ^ 2 * partialXi (partialXi φ₁) ξ χ τ + ε ^ 4 * partialXi (partialXi φ₂) ξ χ τ := by
      have hfn : partialXi (rptPotential φ₁ φ₂ ε) =
          fun s y t ↦ ε ^ 2 * partialXi φ₁ s y t + ε ^ 4 * partialXi φ₂ s y t := by
        ext s y t
        have hfn0 : rptPotential φ₁ φ₂ ε = fun u v w ↦ ε ^ 2 * φ₁ u v w + ε ^ 4 * φ₂ u v w := rfl
        rw [hfn0, partialXi_add (isSmooth3_const_mul _ hφ₁) (isSmooth3_const_mul _ hφ₂),
          partialXi_const_mul hφ₁, partialXi_const_mul hφ₂]
      rw [hfn, partialXi_add (isSmooth3_const_mul _ (isSmooth3_partialXi hφ₁))
        (isSmooth3_const_mul _ (isSmooth3_partialXi hφ₂)),
        partialXi_const_mul (isSmooth3_partialXi hφ₁),
        partialXi_const_mul (isSmooth3_partialXi hφ₂)]
    have h_φ_cc : partialChi (partialChi (rptPotential φ₁ φ₂ ε)) ξ χ τ =
        ε ^ 2 * partialChi (partialChi φ₁) ξ χ τ + ε ^ 4 * partialChi (partialChi φ₂) ξ χ τ := by
      have hfn : partialChi (rptPotential φ₁ φ₂ ε) =
          fun s y t ↦ ε ^ 2 * partialChi φ₁ s y t + ε ^ 4 * partialChi φ₂ s y t := by
        ext s y t
        have hfn0 : rptPotential φ₁ φ₂ ε = fun u v w ↦ ε ^ 2 * φ₁ u v w + ε ^ 4 * φ₂ u v w := rfl
        rw [hfn0, partialChi_add (isSmooth3_const_mul _ hφ₁) (isSmooth3_const_mul _ hφ₂),
          partialChi_const_mul hφ₁, partialChi_const_mul hφ₂]
      rw [hfn, partialChi_add (isSmooth3_const_mul _ (isSmooth3_partialChi hφ₁))
        (isSmooth3_const_mul _ (isSmooth3_partialChi hφ₂)),
        partialChi_const_mul (isSmooth3_partialChi hφ₁),
        partialChi_const_mul (isSmooth3_partialChi hφ₂)]
    have hneut : 1 - P.δ₁ + P.δ₂ = 0 := by linarith [P.neutrality]
    have hβne : P.β ≠ 0 := P.hβ.ne'
    rw [h_φ_xx, h_φ_cc]
    simp only [rptDensity, rptPotential]
    field_simp [hβne]
    linear_combination -P.β * hneut
  exact ⟨_, _, _, _, fun ε ↦ ⟨h1 ε, h2 ε, h4 ε, h5 ε⟩⟩

/-- Reductive perturbation derivation (Eqs. (4.11)–(4.15), Eqs. (4.16)–(4.20),
Eq. (4.21)): given smooth perturbation coefficients `(n₁, vx₁, vz₁, n₂, vz₂, φ₁, φ₂)`
satisfying the order-by-order RPT equations extracted in `stretched_rpt_order_expansion`
(including the exact `O(ε⁴)` `x`-momentum relation `-V ∂_ξ vx₁ + ∂_χ φ₁ = 0` from Eq. (4.17)),
eliminating `(n₁, vx₁, vz₁, n₂, vz₂, φ₂)` yields
`unscaledKpResidual (kpCoeffA P) (kpCoeffB P) (-kpCoeffC P) φ₁ = 0`
(i.e. `∂_ξ(∂_τ φ₁ + A φ₁ ∂_ξ φ₁ + B ∂_ξ³ φ₁) + C ∂_χ² φ₁ = 0`). -/
theorem rpt_kp_derivation (P : NormalizedPlasmaParams)
    (n₁ vx₁ vz₁ n₂ vz₂ φ₁ φ₂ : ℝ → ℝ → ℝ → ℝ)
    (hn₁ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ n₁ p.1 p.2.1 p.2.2))
    (hvx₁ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ vx₁ p.1 p.2.1 p.2.2))
    (hvz₁ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ vz₁ p.1 p.2.1 p.2.2))
    (hn₂ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ n₂ p.1 p.2.1 p.2.2))
    (hvz₂ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ vz₂ p.1 p.2.1 p.2.2))
    (hφ₁ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ φ₁ p.1 p.2.1 p.2.2))
    (hφ₂ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ φ₂ p.1 p.2.1 p.2.2))
    (h_poiss2 : ∀ ξ χ τ : ℝ, P.β * (tsallisCoeffA1 P.q * φ₁ ξ χ τ - P.δ₁ * n₁ ξ χ τ) = 0)
    (h_vz1 : ∀ ξ χ τ : ℝ, vz₁ ξ χ τ = kpPhaseVelocity P * n₁ ξ χ τ)
    (h_momx4 : ∀ ξ χ τ : ℝ, -kpPhaseVelocity P * partialXi vx₁ ξ χ τ + partialChi φ₁ ξ χ τ = 0)
    (h_poiss4 : ∀ ξ χ τ : ℝ,
      partialXi (partialXi φ₁) ξ χ τ -
        P.β * (tsallisCoeffA1 P.q * φ₂ ξ χ τ +
          tsallisCoeffB1 P.q * (φ₁ ξ χ τ) ^ 2 - P.δ₁ * n₂ ξ χ τ) = 0)
    (h_cont5 : ∀ ξ χ τ : ℝ,
      -kpPhaseVelocity P * partialXi n₂ ξ χ τ + partialTau n₁ ξ χ τ + partialChi vx₁ ξ χ τ +
        partialXi (fun s y t ↦ vz₂ s y t + n₁ s y t * vz₁ s y t) ξ χ τ = 0)
    (h_momz4 : ∀ ξ χ τ : ℝ,
      -kpPhaseVelocity P * partialXi vz₂ ξ χ τ + partialTau vz₁ ξ χ τ +
        vz₁ ξ χ τ * partialXi vz₁ ξ χ τ + partialXi φ₂ ξ χ τ = 0)
    (ξ χ τ : ℝ) :
    unscaledKpResidual (kpCoeffA P) (kpCoeffB P) (-kpCoeffC P) φ₁ ξ χ τ = 0 := by
  let V := kpPhaseVelocity P
  let a₁ := tsallisCoeffA1 P.q
  let b₁ := tsallisCoeffB1 P.q
  have hV_ne : V ≠ 0 := (kpPhaseVelocity_pos P).ne'
  have ha₁_ne : a₁ ≠ 0 := (tsallisCoeffA1_pos P.hq).ne'
  have hβ_ne : P.β ≠ 0 := P.hβ.ne'
  have hδ₁_ne : P.δ₁ ≠ 0 := P.hδ₁.ne'
  have hV2 : V ^ 2 = P.δ₁ / a₁ := kpPhaseVelocity_sq P
  have hn1_eq : ∀ s y t : ℝ, n₁ s y t = (1 / V ^ 2) * φ₁ s y t := fun s y t ↦ by
    rcases mul_eq_zero.mp (h_poiss2 s y t) with hβ0 | hlin
    · exact absurd hβ0 hβ_ne
    · have h1 : a₁ * φ₁ s y t = P.δ₁ * n₁ s y t := sub_eq_zero.mp hlin
      rw [hV2]; calc n₁ s y t = (P.δ₁ * n₁ s y t) / P.δ₁ := by field_simp
        _ = (a₁ * φ₁ s y t) / P.δ₁ := by rw [h1]
        _ = (1 / (P.δ₁ / a₁)) * φ₁ s y t := by field_simp
  have hvz1_eq : ∀ s y t : ℝ, vz₁ s y t = (1 / V) * φ₁ s y t := fun s y t ↦ by
    rw [h_vz1 s y t, hn1_eq s y t]; change V * ((1 / V ^ 2) * φ₁ s y t) = (1 / V) * φ₁ s y t
    field_simp
  have hφ1_1 := isSmooth3_partialXi hφ₁
  have hφ1_2 := isSmooth3_partialXi hφ1_1
  have hφ1_3 := isSmooth3_partialXi hφ1_2
  have hn2_1 := isSmooth3_partialXi hn₂
  have hn1_tau := isSmooth3_partialTau hn₁
  have hvx1_chi := isSmooth3_partialChi hvx₁
  have hprod_1_xi := isSmooth3_partialXi (isSmooth3_add hvz₂ (isSmooth3_mul hn₁ hvz₁))
  have hcont5_expanded :
      -V * partialXi (partialXi n₂) ξ χ τ + partialXi (partialTau n₁) ξ χ τ +
        partialXi (partialChi vx₁) ξ χ τ +
        partialXi (partialXi (fun u v w ↦ vz₂ u v w + n₁ u v w * vz₁ u v w)) ξ χ τ = 0 := by
    have h0 := partialXi_eq_zero h_cont5 ξ χ τ
    rwa [partialXi_add (((isSmooth3_const_mul (-V) hn2_1).add hn1_tau).add hvx1_chi) hprod_1_xi,
      partialXi_add ((isSmooth3_const_mul (-V) hn2_1).add hn1_tau) hvx1_chi,
      partialXi_add (isSmooth3_const_mul (-V) hn2_1) hn1_tau, partialXi_const_mul hn2_1 (-V)] at h0
  have h_n1_xtau : partialXi (partialTau n₁) ξ χ τ =
      (1 / V ^ 2) * partialXi (partialTau φ₁) ξ χ τ := by
    rw [partialXi_congr (fun s y t ↦ by rw [partialTau_congr hn1_eq, partialTau_const_mul hφ₁]),
      partialXi_const_mul (isSmooth3_partialTau hφ₁)]
  have h_vx1_xchi : partialXi (partialChi vx₁) ξ χ τ =
      (1 / V) * partialChi (partialChi φ₁) ξ χ τ := by
    have htr : ∀ s y t, partialXi vx₁ s y t = (1 / V) * partialChi φ₁ s y t := fun s y t ↦ by
      have h1 : V * partialXi vx₁ s y t = partialChi φ₁ s y t := by linarith [h_momx4 s y t]
      calc partialXi vx₁ s y t = (V * partialXi vx₁ s y t) / V := by field_simp
        _ = partialChi φ₁ s y t / V := by rw [h1]
        _ = (1 / V) * partialChi φ₁ s y t := by field_simp
    rw [partialXi_partialChi_comm hvx₁, partialChi_congr htr,
      partialChi_const_mul (isSmooth3_partialChi hφ₁)]
  have h_vz2_xx : partialXi (partialXi vz₂) ξ χ τ =
      (1 / V ^ 2) * partialXi (partialTau φ₁) ξ χ τ +
        (1 / V ^ 3) * partialXi (fun s y t ↦ φ₁ s y t * partialXi φ₁ s y t) ξ χ τ +
        (1 / V) * partialXi (partialXi φ₂) ξ χ τ := by
    have hvz2_x : ∀ s y t, partialXi vz₂ s y t = (1 / V ^ 2) * partialTau φ₁ s y t +
        (1 / V ^ 3) * (φ₁ s y t * partialXi φ₁ s y t) +
        (1 / V) * partialXi φ₂ s y t := fun s y t ↦ by
      have h0 := h_momz4 s y t
      rw [hvz1_eq, partialTau_congr hvz1_eq, partialTau_const_mul hφ₁,
        partialXi_congr hvz1_eq, partialXi_const_mul hφ₁] at h0
      calc partialXi vz₂ s y t = (V * partialXi vz₂ s y t) / V := by field_simp
        _ = ((1 / V) * partialTau φ₁ s y t + (1 / V) * φ₁ s y t * ((1 / V) * partialXi φ₁ s y t) +
              partialXi φ₂ s y t) / V := by congr 1; linarith
        _ = (1 / V ^ 2) * partialTau φ₁ s y t + (1 / V ^ 3) * (φ₁ s y t * partialXi φ₁ s y t) +
              (1 / V) * partialXi φ₂ s y t := by field_simp
    rw [partialXi_congr hvz2_x, partialXi_lin3 (isSmooth3_partialTau hφ₁)
      (isSmooth3_mul hφ₁ hφ1_1) (isSmooth3_partialXi hφ₂)]
  have h_n1vz1_xx : partialXi (partialXi (fun u v w ↦ n₁ u v w * vz₁ u v w)) ξ χ τ =
      (2 / V ^ 3) * partialXi (fun s y t ↦ φ₁ s y t * partialXi φ₁ s y t) ξ χ τ := by
    have h1 : ∀ s y t, partialXi (fun u v w ↦ n₁ u v w * vz₁ u v w) s y t =
        (2 / V ^ 3) * (φ₁ s y t * partialXi φ₁ s y t) := fun s y t ↦ by
      rw [partialXi_congr (fun a b c ↦
          show n₁ a b c * vz₁ a b c = (1 / V ^ 3) * φ₁ a b c ^ 2 by rw [hn1_eq, hvz1_eq]; ring),
        partialXi_const_mul (hφ₁.pow 2), partialXi_sq hφ₁]; ring
    rw [partialXi_congr h1, partialXi_const_mul (isSmooth3_mul hφ₁ hφ1_1)]
  have h_prod_xx : partialXi (partialXi (fun u v w ↦ vz₂ u v w + n₁ u v w * vz₁ u v w)) ξ χ τ =
      partialXi (partialXi vz₂) ξ χ τ +
        partialXi (partialXi (fun u v w ↦ n₁ u v w * vz₁ u v w)) ξ χ τ := by
    rw [partialXi_congr (fun s y t ↦ partialXi_add hvz₂ (isSmooth3_mul hn₁ hvz₁) s y t),
      partialXi_add (isSmooth3_partialXi hvz₂) (isSmooth3_partialXi (isSmooth3_mul hn₁ hvz₁))]
  have h_n2_xx : partialXi (partialXi n₂) ξ χ τ =
      (1 / V ^ 2) * partialXi (partialXi φ₂) ξ χ τ +
        (2 * b₁ / (a₁ * V ^ 2)) * partialXi (fun s y t ↦ φ₁ s y t * partialXi φ₁ s y t) ξ χ τ -
        (1 / (a₁ * P.β * V ^ 2)) * partialXi (partialXi (partialXi (partialXi φ₁))) ξ χ τ := by
    have hn2_x : ∀ s y t, partialXi n₂ s y t = (1 / V ^ 2) * partialXi φ₂ s y t +
        (2 * b₁ / (a₁ * V ^ 2)) * (φ₁ s y t * partialXi φ₁ s y t) -
        (1 / (a₁ * P.β * V ^ 2)) * partialXi (partialXi (partialXi φ₁)) s y t := fun s y t ↦ by
      have h0 := partialXi_eq_zero h_poiss4 s y t
      have hφ1_sq : IsSmooth3 (fun u v w ↦ b₁ * (φ₁ u v w) ^ 2) :=
        isSmooth3_const_mul b₁ (hφ₁.pow 2)
      have hbr := ((isSmooth3_const_mul a₁ hφ₂).add hφ1_sq).sub (isSmooth3_const_mul P.δ₁ hn₂)
      rw [partialXi_sub hφ1_2 (isSmooth3_const_mul P.β hbr), partialXi_const_mul hbr P.β,
        partialXi_sub ((isSmooth3_const_mul a₁ hφ₂).add hφ1_sq) (isSmooth3_const_mul P.δ₁ hn₂),
        partialXi_lin2 hφ₂ (hφ₁.pow 2) a₁ b₁, partialXi_const_mul hn₂ P.δ₁,
        partialXi_sq hφ₁] at h0
      rw [hV2]
      have h1 : P.β * P.δ₁ * partialXi n₂ s y t = P.β * a₁ * partialXi φ₂ s y t +
          2 * P.β * b₁ * (φ₁ s y t * partialXi φ₁ s y t) -
          partialXi (partialXi (partialXi φ₁)) s y t := by linarith
      calc partialXi n₂ s y t = (P.β * P.δ₁ * partialXi n₂ s y t) / (P.β * P.δ₁) := by field_simp
        _ = (1 / (P.δ₁ / a₁)) * partialXi φ₂ s y t +
              (2 * b₁ / (a₁ * (P.δ₁ / a₁))) * (φ₁ s y t * partialXi φ₁ s y t) -
              (1 / (a₁ * P.β * (P.δ₁ / a₁))) * partialXi (partialXi (partialXi φ₁)) s y t := by
            rw [h1]; field_simp
    rw [partialXi_congr hn2_x, partialXi_sub (isSmooth3_add
          (isSmooth3_const_mul (1 / V ^ 2) (isSmooth3_partialXi hφ₂))
          (isSmooth3_const_mul (2 * b₁ / (a₁ * V ^ 2)) (isSmooth3_mul hφ₁ hφ1_1)))
        (isSmooth3_const_mul (1 / (a₁ * P.β * V ^ 2)) hφ1_3),
      partialXi_lin2 (isSmooth3_partialXi hφ₂) (isSmooth3_mul hφ₁ hφ1_1)
        (1 / V ^ 2) (2 * b₁ / (a₁ * V ^ 2)),
      partialXi_const_mul hφ1_3 (1 / (a₁ * P.β * V ^ 2))]
  rw [h_n2_xx, h_n1_xtau, h_vx1_xchi, h_prod_xx, h_vz2_xx, h_n1vz1_xx] at hcont5_expanded
  simp only [unscaledKpResidual_apply]
  have hassoc :
      (fun s y t ↦ partialTau φ₁ s y t + kpCoeffA P * φ₁ s y t * partialXi φ₁ s y t +
        kpCoeffB P * partialXi (partialXi (partialXi φ₁)) s y t) =
      fun s y t ↦ 1 * partialTau φ₁ s y t + kpCoeffA P * (φ₁ s y t * partialXi φ₁ s y t) +
        kpCoeffB P * partialXi (partialXi (partialXi φ₁)) s y t := by ext s y t; ring
  rw [hassoc, partialXi_lin3 (isSmooth3_partialTau hφ₁) (isSmooth3_mul hφ₁ hφ1_1) hφ1_3, one_mul]
  have hA_def : kpCoeffA P = (-2 * b₁ * V ^ 2 + 3 * a₁) / (2 * a₁ * V) := by
    simp only [kpCoeffA, kpPhaseVelocity_sq, V, a₁, b₁]
  rw [hA_def, show kpCoeffB P = V / (2 * a₁ * P.β) from rfl, show kpCoeffC P = V / 2 from rfl]
  generalize partialXi (partialTau φ₁) ξ χ τ = T1,
    partialXi (fun s y t ↦ φ₁ s y t * partialXi φ₁ s y t) ξ χ τ = T2,
    partialXi (partialXi (partialXi (partialXi φ₁))) ξ χ τ = T3,
    partialChi (partialChi φ₁) ξ χ τ = T4, partialXi (partialXi φ₂) ξ χ τ = T5 at hcont5_expanded ⊢
  have hlin : T1 + (-2 * b₁ * V ^ 2 + 3 * a₁) / (2 * a₁ * V) * T2 +
      V / (2 * a₁ * P.β) * T3 - -(V / 2) * T4 =
      (V ^ 2 / 2) * (-V * ((1 / V ^ 2) * T5 + (2 * b₁ / (a₁ * V ^ 2)) * T2 -
          (1 / (a₁ * P.β * V ^ 2)) * T3) + (1 / V ^ 2) * T1 + (1 / V) * T4 +
        ((1 / V ^ 2) * T1 + (1 / V ^ 3) * T2 + (1 / V) * T5 + (2 / V ^ 3) * T2)) := by
    field_simp; ring
  rw [hlin, hcont5_expanded, mul_zero]

/-! ### Rescaling Equivalence to the Standard KP Equation (Eq. (4.22), Eq. (4.23)) -/

private lemma partialXi_rescaled {φbar : ℝ → ℝ → ℝ → ℝ} (hφ : IsSmooth3 φbar) (c sξ sχ ξ χ τ : ℝ) :
    partialXi (fun a b t ↦ c * φbar (a / sξ) (b / sχ) t) ξ χ τ =
      (c / sξ) * partialXi φbar (ξ / sξ) (χ / sχ) τ := by
  have hd : HasDerivAt (fun y ↦ c * ((fun u ↦ φbar u (χ / sχ) τ) ∘ (fun a ↦ a / sξ)) y)
      (c * (partialXi φbar (ξ / sξ) (χ / sχ) τ * (1 / sξ))) ξ :=
    ((hasDerivAt_xi hφ (ξ / sξ) (χ / sχ) τ).comp ξ
      (by simpa [one_div] using (hasDerivAt_id ξ).div_const sξ)).const_mul c
  rw [partialXi_apply, show (fun a ↦ c * φbar (a / sξ) (χ / sχ) τ) =
    fun y ↦ c * ((fun u ↦ φbar u (χ / sχ) τ) ∘ (fun a ↦ a / sξ)) y from rfl, hd.deriv]; ring

private lemma partialChi_rescaled {φbar : ℝ → ℝ → ℝ → ℝ} (hφ : IsSmooth3 φbar)
    (c sξ sχ ξ χ τ : ℝ) :
    partialChi (fun a b t ↦ c * φbar (a / sξ) (b / sχ) t) ξ χ τ =
      (c / sχ) * partialChi φbar (ξ / sξ) (χ / sχ) τ := by
  have hd : HasDerivAt (fun y ↦ c * ((fun v ↦ φbar (ξ / sξ) v τ) ∘ (fun b ↦ b / sχ)) y)
      (c * (partialChi φbar (ξ / sξ) (χ / sχ) τ * (1 / sχ))) χ :=
    ((hasDerivAt_chi hφ (ξ / sξ) (χ / sχ) τ).comp χ
      (by simpa [one_div] using (hasDerivAt_id χ).div_const sχ)).const_mul c
  rw [partialChi_apply, show (fun b ↦ c * φbar (ξ / sξ) (b / sχ) τ) =
    fun y ↦ c * ((fun v ↦ φbar (ξ / sξ) v τ) ∘ (fun b ↦ b / sχ)) y from rfl, hd.deriv]; ring

private lemma partialTau_rescaled {φbar : ℝ → ℝ → ℝ → ℝ} (hφ : IsSmooth3 φbar)
    (c sξ sχ ξ χ τ : ℝ) :
    partialTau (fun a b t ↦ c * φbar (a / sξ) (b / sχ) t) ξ χ τ =
      c * partialTau φbar (ξ / sξ) (χ / sχ) τ :=
  ((hasDerivAt_tau hφ (ξ / sξ) (χ / sχ) τ).const_mul c).deriv

/-- Exact coordinate and amplitude rescaling equivalence (Eq. (4.22), line 212) between the
unscaled KP equation (Eq. (4.21)) and the canonical KP equation (Eq. (4.23)). -/
theorem unscaled_to_standard_kp {A B C σ : ℝ}
    (hA : A ≠ 0) (hB : 0 < B) (hC : 0 < C) (hσ : 0 < σ)
    (φbar : ℝ → ℝ → ℝ → ℝ) (hφ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ φbar p.1 p.2.1 p.2.2))
    (ξbar χbar τbar : ℝ) :
    let sξ : ℝ := B ^ ((1 : ℝ) / 3)
    let sχ : ℝ := (1 / Real.sqrt σ) * B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)
    let cφ : ℝ := 6 * (B ^ ((1 : ℝ) / 3) / A)
    let φ₁ : ℝ → ℝ → ℝ → ℝ := fun a b t ↦ cφ * φbar (a / sξ) (b / sχ) t
    let ξ : ℝ := ξbar * B ^ ((1 : ℝ) / 3)
    let χ : ℝ := (1 / Real.sqrt σ) * χbar * B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)
    let τ : ℝ := τbar
    unscaledKpResidual A B C φ₁ ξ χ τ =
      (6 / A) * KadomtsevPetviashvili.kpResidual σ φbar ξbar χbar τbar := by
  intro sξ sχ cφ φ₁ ξ χ τ
  have hsξ_ne : sξ ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
  have hsχ_ne : sχ ≠ 0 := (mul_pos (mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hσ))
    (Real.rpow_pos_of_pos hB _)) (Real.rpow_pos_of_pos hC _)).ne'
  have hξ_div : ξ / sξ = ξbar := mul_div_cancel_right₀ ξbar hsξ_ne
  have hχ_div : χ / sχ = χbar := by
    rw [show χ = χbar * sχ by dsimp only [χ, sχ]; ring]; exact mul_div_cancel_right₀ χbar hsχ_ne
  have hφ1 := isSmooth3_partialXi hφ
  have hφ2 := isSmooth3_partialXi hφ1
  have hφ3 := isSmooth3_partialXi hφ2
  have h1 : ∀ a b t, partialXi φ₁ a b t = (cφ / sξ) * partialXi φbar (a / sξ) (b / sχ) t :=
    fun a b t ↦ partialXi_rescaled hφ cφ sξ sχ a b t
  have h2 : ∀ a b t, partialXi (partialXi φ₁) a b t =
      (cφ / sξ ^ 2) * partialXi (partialXi φbar) (a / sξ) (b / sχ) t := fun a b t ↦ by
    rw [partialXi_congr h1, partialXi_rescaled hφ1 (cφ / sξ) sξ sχ a b t]; ring
  have h3 : ∀ a b t, partialXi (partialXi (partialXi φ₁)) a b t =
      (cφ / sξ ^ 3) * partialXi (partialXi (partialXi φbar)) (a / sξ) (b / sχ) t := fun a b t ↦ by
    rw [partialXi_congr h2, partialXi_rescaled hφ2 (cφ / sξ ^ 2) sξ sχ a b t]; ring
  have hχ1 : ∀ a b t, partialChi φ₁ a b t = (cφ / sχ) * partialChi φbar (a / sξ) (b / sχ) t :=
    fun a b t ↦ partialChi_rescaled hφ cφ sξ sχ a b t
  have hχ2 : partialChi (partialChi φ₁) ξ χ τ =
      (cφ / sχ ^ 2) * partialChi (partialChi φbar) ξbar χbar τbar := by
    rw [partialChi_congr hχ1, partialChi_rescaled (isSmooth3_partialChi hφ) (cφ / sχ) sξ sχ ξ χ τ,
      hξ_div, hχ_div]; ring
  have hB_pow : B = sξ ^ 3 := by
    dsimp only [sξ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le]; norm_num
  have hinner : (fun a b t ↦ partialTau φ₁ a b t + A * φ₁ a b t * partialXi φ₁ a b t +
        B * partialXi (partialXi (partialXi φ₁)) a b t) =
      fun a b t ↦ cφ * (partialTau φbar (a / sξ) (b / sχ) t +
        6 * φbar (a / sξ) (b / sχ) t * partialXi φbar (a / sξ) (b / sχ) t +
        partialXi (partialXi (partialXi φbar)) (a / sξ) (b / sχ) t) := by
    ext a b t; rw [partialTau_rescaled hφ cφ sξ sχ a b t, h1, h3]; dsimp only [φ₁]
    rw [show cφ = 6 * (sξ / A) from rfl, hB_pow]; field_simp
  have houter_smooth : IsSmooth3 (fun a b t ↦ partialTau φbar a b t +
      6 * φbar a b t * partialXi φbar a b t + partialXi (partialXi (partialXi φbar)) a b t) :=
    ((isSmooth3_partialTau hφ).add ((contDiff_const.mul hφ).mul hφ1)).add hφ3
  have houter := partialXi_rescaled houter_smooth cφ sξ sχ ξ χ τ
  rw [hξ_div, hχ_div] at houter
  have hsχ_sq : sχ ^ 2 = (B ^ ((1 : ℝ) / 3) * C) / σ := by
    have h16 : (B ^ ((1 : ℝ) / 6)) ^ 2 = B ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le]; norm_num
    have h12 : (C ^ ((1 : ℝ) / 2)) ^ 2 = C := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le]; norm_num
    rw [show sχ ^ 2 = (1 / (Real.sqrt σ) ^ 2) * (B ^ ((1 : ℝ) / 6)) ^ 2 *
      (C ^ ((1 : ℝ) / 2)) ^ 2 by dsimp only [sχ]; ring, Real.sq_sqrt hσ.le, h16, h12]; ring
  simp only [unscaledKpResidual_apply, KadomtsevPetviashvili.kpResidual_apply]
  rw [hinner, houter, hχ2, show cφ / sξ = 6 / A by dsimp only [cφ, sξ]; field_simp]
  have hC_ratio : C * (cφ / sχ ^ 2) = (6 / A) * σ := by
    rw [hsχ_sq]; dsimp only [cφ]
    have hB13_ne : B ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
    have hC_ne := hC.ne'; have hσ_ne := hσ.ne'; field_simp
  linear_combination -partialChi (partialChi φbar) ξbar χbar τbar * hC_ratio

/-- Specialization of `unscaled_to_standard_kp` to the KP-I equation (`σ = 1`). -/
theorem unscaled_to_standard_kp_I {A B C : ℝ}
    (hA : A ≠ 0) (hB : 0 < B) (hC : 0 < C)
    (φbar : ℝ → ℝ → ℝ → ℝ) (hφ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ φbar p.1 p.2.1 p.2.2))
    (ξbar χbar τbar : ℝ) :
    let sξ : ℝ := B ^ ((1 : ℝ) / 3)
    let sχ : ℝ := B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)
    let cφ : ℝ := 6 * (B ^ ((1 : ℝ) / 3) / A)
    let φ₁ : ℝ → ℝ → ℝ → ℝ := fun a b t ↦ cφ * φbar (a / sξ) (b / sχ) t
    unscaledKpResidual A B C φ₁ (ξbar * B ^ ((1 : ℝ) / 3))
        (χbar * B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)) τbar =
      (6 / A) * KadomtsevPetviashvili.kpResidual 1 φbar ξbar χbar τbar := by
  have h := unscaled_to_standard_kp hA hB hC zero_lt_one φbar hφ ξbar χbar τbar
  simpa only [Real.sqrt_one, div_one, one_mul] using h

end Papers.arxiv_2310_03329
