module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lezhi Tan, Jianfeng Lu, "Accelerate
   Langevin Sampling with Birth-Death Process and Exploration Component", arXiv:2305.05529 (v1),
   https://arxiv.org/abs/2305.05529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.Diffusion.LangevinFokkerPlanck.Basic
public import Papers.arxiv_2305_05529.Algorithm
public import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Continuous-Time BDEC PDEs, $\chi^2$-Divergence, Exploration Rate, and Operator Bridges

This module formalizes under standard Lean axioms the continuous-time mean-field BDEC density and
relative-density PDEs, bridges to canonical `PaperLib` Langevin Fokker–Planck / generator and
Pearson $\chi^2$-divergence operators, and the exploration-rate lower bound on
`EuclideanSpace ℝ (Fin d)`:

1. **Continuous-time BDEC PDEs**: `relativeDensity`, `meanRelativeDensitySq`, `birthDeathRate`,
   `bdecDensityRHS`, `bdecRelativeRHS`, local open-domain Fokker–Planck/Gauss–Green identities
   (`eucDiv_langevinFlux_eq_of_isOpen`, `eucDiv_g_smul_pi_smul_eucGrad_eq_at`), bridges to
   `ProbabilityTheory.langevinFokkerPlanck` and `ProbabilityTheory.langevinGenerator`, the exact
   equivalence `bdecDensityRHS_eq_pi_mul_bdecRelativeRHS`, and instantaneous support expansion
   `bdecDensityRHS_outside_support_pos`.
2. **$\chi^2$-divergence and exploration rate**: `chiSqDivergence` (bridged to
   `InformationTheory.chiSqDiv` via `toReal_chiSqDiv_eq_chiSqDivergence`), `explorationRate`,
   `infDensityRatio`, `bdecKappa1`, `bdecKappa2`, and the Cauchy–Schwarz exploration lower bound
   `one_le_chiSqDivergence_add_one_mul_explorationRate` ($(D_t + 1) Z_t \ge 1$).

## Source correspondence

Corresponds to Section 3.1 (`\label{sec:mainresults}`, Eqs. (6)–(10), lines 391–453 and
490–494) and Section 3.2 (`\label{defG}`, lines 503–516) of
`BDEC.tex` (`arXiv:2305.05529v1`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_05529

local notation:max "Euc" d:max => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

private lemma setIntegral_eq_of_subset_of_eq_zero_diff {Ω Ω_t : Set (Euc d)} {f : Euc d → ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_t : MeasurableSet Ω_t) (hsub : Ω_t ⊆ Ω)
    (hzero : ∀ x ∈ Ω \ Ω_t, f x = 0) :
    ∫ x in Ω, f x ∂volume = ∫ x in Ω_t, f x ∂volume := by
  rw [← integral_indicator hΩ, ← integral_indicator hΩ_t]
  congr 1; ext x
  by_cases hx_t : x ∈ Ω_t
  · rw [indicator_of_mem (hsub hx_t), indicator_of_mem hx_t]
  · rw [indicator_of_notMem hx_t]
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, hzero x ⟨hx, hx_t⟩]
    · rw [indicator_of_notMem hx]

private lemma eucDiv_congr_nhds {F G : Euc d → Euc d} {x : Euc d}
    (hFG : F =ᶠ[𝓝 x] G) : eucDiv F x = eucDiv G x := by
  rw [eucDiv_apply, eucDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : (fun y ↦ F y i) =ᶠ[𝓝 x] (fun y ↦ G y i) :=
    hFG.mono fun _ hy ↦ congrArg (fun v ↦ v i) hy
  rw [eucPartial_apply, eucPartial_apply, hcomp.fderiv_eq]

private lemma differentiableAt_eucGrad_coord_at {g : Euc d → ℝ} {x : Euc d}
    (hg : ContDiffAt ℝ 2 g x) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ eucGrad g y i) x := by
  have hg1 : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right (m := 1) (by norm_num)
  have hfdiff : DifferentiableAt ℝ (fderiv ℝ g) x := hg1.differentiableAt one_ne_zero
  have hcoord : (fun y ↦ eucGrad g y i) = fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1) := by
    ext y; rw [eucGrad_coord, eucPartial_apply]
  rw [hcoord]
  exact hfdiff.clm_apply (differentiableAt_const _)

/-! ### 1. Continuous-Time BDEC Density and Relative-Density PDEs -/

section ContinuousPDE

/-- Relative density $g_t(x) = \rho_t(x) / \pi(x)$. -/
def relativeDensity (π ρ : Euc d → ℝ) (x : Euc d) : ℝ := ρ x / π x

/-- Definitional unfolding of `relativeDensity`. -/
theorem relativeDensity_def (π ρ : Euc d → ℝ) : relativeDensity π ρ = fun x ↦ ρ x / π x := by rfl

/-- Pointwise evaluation of `relativeDensity`. -/
@[simp, grind =]
theorem relativeDensity_apply (π ρ : Euc d → ℝ) (x : Euc d) :
    relativeDensity π ρ x = ρ x / π x := by rfl

/-- Nonnegativity of `relativeDensity` when $\pi(x) \ge 0$ and $\rho(x) \ge 0$. -/
theorem relativeDensity_nonneg {π ρ : Euc d → ℝ} {x : Euc d} (hπ : 0 ≤ π x) (hρ : 0 ≤ ρ x) :
    0 ≤ relativeDensity π ρ x := div_nonneg hρ hπ

/-- Multiplying `relativeDensity π ρ x` by $\pi(x) \ne 0$ recovers $\rho(x)$. -/
theorem mul_relativeDensity {π ρ : Euc d → ℝ} {x : Euc d} (hπ : π x ≠ 0) :
    π x * relativeDensity π ρ x = ρ x := mul_div_cancel₀ (ρ x) hπ

/-- Multiplying `relativeDensity π ρ x` on the right by $\pi(x) \ne 0$ recovers $\rho(x)$. -/
theorem relativeDensity_mul_cancel {π ρ : Euc d → ℝ} {x : Euc d} (hπ : π x ≠ 0) :
    relativeDensity π ρ x * π x = ρ x := div_mul_cancel₀ (ρ x) hπ

/-- The relative density of $y \mapsto \pi(y) g(y)$ with respect to $\pi$ equals $g(x)$. -/
theorem relativeDensity_mul_left {π g : Euc d → ℝ} {x : Euc d} (hπ : π x ≠ 0) :
    relativeDensity π (fun y ↦ π y * g y) x = g x := mul_div_cancel_left₀ (g x) hπ

/-- At the stationary target density $\rho = \pi$, the relative density equals $1$. -/
theorem relativeDensity_self {π : Euc d → ℝ} {x : Euc d} (hπ : π x ≠ 0) :
    relativeDensity π π x = 1 := div_self hπ

/-- Target-weighted second moment $\bar{g}_t = \int_\Omega g_t(x)^2 \pi(x)\,dx$. -/
def meanRelativeDensitySq (Ω : Set (Euc d)) (π g : Euc d → ℝ) : ℝ :=
  ∫ x in Ω, (g x) ^ 2 * π x ∂volume

/-- Definitional unfolding of `meanRelativeDensitySq`. -/
theorem meanRelativeDensitySq_def (Ω : Set (Euc d)) (π g : Euc d → ℝ) :
    meanRelativeDensitySq Ω π g = ∫ x in Ω, (g x) ^ 2 * π x ∂volume := by rfl

/-- Nonnegativity of `meanRelativeDensitySq` when $\pi \ge 0$ on $\Omega$. -/
theorem meanRelativeDensitySq_nonneg {Ω : Set (Euc d)} {π g : Euc d → ℝ}
    (hΩ : MeasurableSet Ω) (hπ : ∀ x ∈ Ω, 0 ≤ π x) :
    0 ≤ meanRelativeDensitySq Ω π g :=
  setIntegral_nonneg hΩ fun x hx ↦ mul_nonneg (sq_nonneg _) (hπ x hx)

/-- Weighted second moment `meanRelativeDensitySq` of `relativeDensity π ρ`. -/
theorem meanRelativeDensitySq_relativeDensity_eq {Ω : Set (Euc d)} {π ρ : Euc d → ℝ}
    (hΩ : MeasurableSet Ω) (hπ : ∀ x ∈ Ω, π x ≠ 0) :
    meanRelativeDensitySq Ω π (relativeDensity π ρ) = ∫ x in Ω, (ρ x) ^ 2 / π x ∂volume := by
  rw [meanRelativeDensitySq_def]
  refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
  have hne := hπ x hx
  simp only [relativeDensity_apply]; field_simp [hne]

/-- Localization of `meanRelativeDensitySq` to the support $\Omega_t \subseteq \Omega$. -/
theorem meanRelativeDensitySq_eq_setIntegral_support {Ω Ω_t : Set (Euc d)} {π g : Euc d → ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_t : MeasurableSet Ω_t) (hsub : Ω_t ⊆ Ω)
    (hg_zero : ∀ x ∈ Ω \ Ω_t, g x = 0) :
    meanRelativeDensitySq Ω π g = meanRelativeDensitySq Ω_t π g :=
  setIntegral_eq_of_subset_of_eq_zero_diff hΩ hΩ_t hsub fun x hx ↦ by
    rw [hg_zero x hx, sq, zero_mul, zero_mul]

/-- Continuous-time birth-death rate $\alpha_t(x) = \frac{\rho_t(x)}{\pi(x)} - \int_{\Omega_t}
\frac{\rho_t(y)^2}{\pi(y)}\,dy$. -/
def birthDeathRate (Ω_t : Set (Euc d)) (π ρ : Euc d → ℝ) (x : Euc d) : ℝ :=
  ρ x / π x - ∫ y in Ω_t, (ρ y) ^ 2 / π y ∂volume

/-- Definitional unfolding of `birthDeathRate`. -/
theorem birthDeathRate_def (Ω_t : Set (Euc d)) (π ρ : Euc d → ℝ) :
    birthDeathRate Ω_t π ρ = fun x ↦ ρ x / π x - ∫ y in Ω_t, (ρ y) ^ 2 / π y ∂volume := by rfl

/-- Pointwise evaluation of `birthDeathRate`. -/
@[simp, grind =]
theorem birthDeathRate_apply (Ω_t : Set (Euc d)) (π ρ : Euc d → ℝ) (x : Euc d) :
    birthDeathRate Ω_t π ρ x = ρ x / π x - ∫ y in Ω_t, (ρ y) ^ 2 / π y ∂volume := by rfl

/-- Representation of `birthDeathRate` in terms of the relative density $g$. -/
theorem birthDeathRate_eq_sub_meanRelativeDensitySq {Ω_t : Set (Euc d)} {π g : Euc d → ℝ}
    {x : Euc d} (hΩ_t : MeasurableSet Ω_t) (hπ_ne : ∀ y ∈ Ω_t, π y ≠ 0) (hπx : π x ≠ 0) :
    birthDeathRate Ω_t π (fun y ↦ π y * g y) x = g x - meanRelativeDensitySq Ω_t π g := by
  rw [birthDeathRate_apply, mul_div_cancel_left₀ (g x) hπx, meanRelativeDensitySq_def]
  congr 1; refine setIntegral_congr_fun hΩ_t fun y hy ↦ ?_
  have hne := hπ_ne y hy; field_simp [hne]

/-- Mass conservation of the birth-death reaction term on $\Omega_t$. -/
theorem setIntegral_birthDeathRate_mul_eq_zero {Ω_t : Set (Euc d)} {π ρ : Euc d → ℝ}
    (hρ_int : IntegrableOn ρ Ω_t volume)
    (hρ2_int : IntegrableOn (fun x ↦ (ρ x) ^ 2 / π x) Ω_t volume)
    (hρ_mass : ∫ x in Ω_t, ρ x ∂volume = 1) :
    ∫ x in Ω_t, birthDeathRate Ω_t π ρ x * ρ x ∂volume = 0 := by
  have heq : (fun x ↦ birthDeathRate Ω_t π ρ x * ρ x) =
      fun x ↦ (ρ x) ^ 2 / π x - (∫ y in Ω_t, (ρ y) ^ 2 / π y ∂volume) * ρ x := by
    ext x; simp only [birthDeathRate_apply]; ring
  rw [heq, integral_sub hρ2_int (hρ_int.const_mul _), integral_const_mul, hρ_mass, mul_one,
    sub_self]

/-- Right-hand side of the continuous-time BDEC sampler density evolution equation (Eq. (6)):
$\nabla \cdot (\rho \nabla V + \nabla \rho)(x) - \tau_1 \alpha_t(x) \rho(x) +
\tau_2 \int_\Omega R(x, y)(\pi(x)\rho(y) - \pi(y)\rho(x))\,dy$. -/
def bdecDensityRHS (V π : Euc d → ℝ) (Ω Ω_t : Set (Euc d)) (τ₁ τ₂ : ℝ)
    (ρ ρHat : Euc d → ℝ) (x : Euc d) : ℝ :=
  eucDiv (fun y ↦ ρ y • eucGrad V y + eucGrad ρ y) x -
    τ₁ * birthDeathRate Ω_t π ρ x * ρ x +
    τ₂ * ∫ y in Ω, mhSymmetricRate π ρHat x y * (π x * ρ y - π y * ρ x) ∂volume

/-- Definitional unfolding of `bdecDensityRHS`. -/
theorem bdecDensityRHS_def (V π : Euc d → ℝ) (Ω Ω_t : Set (Euc d)) (τ₁ τ₂ : ℝ)
    (ρ ρHat : Euc d → ℝ) :
    bdecDensityRHS V π Ω Ω_t τ₁ τ₂ ρ ρHat = fun x ↦
      eucDiv (fun y ↦ ρ y • eucGrad V y + eucGrad ρ y) x -
        τ₁ * birthDeathRate Ω_t π ρ x * ρ x +
        τ₂ * ∫ y in Ω, mhSymmetricRate π ρHat x y * (π x * ρ y - π y * ρ x) ∂volume := by rfl

/-- Pointwise evaluation of `bdecDensityRHS`. -/
@[simp, grind =]
theorem bdecDensityRHS_apply (V π : Euc d → ℝ) (Ω Ω_t : Set (Euc d)) (τ₁ τ₂ : ℝ)
    (ρ ρHat : Euc d → ℝ) (x : Euc d) :
    bdecDensityRHS V π Ω Ω_t τ₁ τ₂ ρ ρHat x =
      eucDiv (fun y ↦ ρ y • eucGrad V y + eucGrad ρ y) x -
        τ₁ * birthDeathRate Ω_t π ρ x * ρ x +
        τ₂ * ∫ y in Ω, mhSymmetricRate π ρHat x y * (π x * ρ y - π y * ρ x) ∂volume := by rfl

/-- Right-hand side of the continuous-time BDEC relative-density evolution equation (Eq. (7)):
$-\langle \nabla V(x), \nabla g(x) \rangle + \Delta g(x) - \tau_1 (g(x) - \bar{g})\,g(x) +
\tau_2 \int_\Omega \min(\hat{g}(x), \hat{g}(y))(g(y) - g(x))\,\pi(y)\,dy$. -/
def bdecRelativeRHS (V π : Euc d → ℝ) (Ω : Set (Euc d)) (τ₁ τ₂ : ℝ)
    (g gHat : Euc d → ℝ) (x : Euc d) : ℝ :=
  -⟪eucGrad V x, eucGrad g x⟫ + eucLaplacian g x -
    τ₁ * (g x - meanRelativeDensitySq Ω π g) * g x +
    τ₂ * ∫ y in Ω, min (gHat x) (gHat y) * (g y - g x) * π y ∂volume

/-- Definitional unfolding of `bdecRelativeRHS`. -/
theorem bdecRelativeRHS_def (V π : Euc d → ℝ) (Ω : Set (Euc d)) (τ₁ τ₂ : ℝ)
    (g gHat : Euc d → ℝ) :
    bdecRelativeRHS V π Ω τ₁ τ₂ g gHat = fun x ↦
      -⟪eucGrad V x, eucGrad g x⟫ + eucLaplacian g x -
        τ₁ * (g x - meanRelativeDensitySq Ω π g) * g x +
        τ₂ * ∫ y in Ω, min (gHat x) (gHat y) * (g y - g x) * π y ∂volume := by rfl

/-- Pointwise evaluation of `bdecRelativeRHS`. -/
@[simp, grind =]
theorem bdecRelativeRHS_apply (V π : Euc d → ℝ) (Ω : Set (Euc d)) (τ₁ τ₂ : ℝ)
    (g gHat : Euc d → ℝ) (x : Euc d) :
    bdecRelativeRHS V π Ω τ₁ τ₂ g gHat x =
      -⟪eucGrad V x, eucGrad g x⟫ + eucLaplacian g x -
        τ₁ * (g x - meanRelativeDensitySq Ω π g) * g x +
        τ₂ * ∫ y in Ω, min (gHat x) (gHat y) * (g y - g x) * π y ∂volume := by rfl

/-- Bridge expressing the Fokker–Planck drift-diffusion term in `bdecDensityRHS` via the
canonical `ProbabilityTheory.langevinFokkerPlanck V 2 ρ x` operator from
`PaperLib.Probability.Diffusion.LangevinFokkerPlanck.Basic`. -/
theorem eucDiv_langevinFlux_eq_langevinFokkerPlanck {V ρ : Euc d → ℝ} {x : Euc d}
    (hV : ContDiffAt ℝ 2 V x) (hρ : ContDiffAt ℝ 2 ρ x) :
    eucDiv (fun y ↦ ρ y • eucGrad V y + eucGrad ρ y) x =
      ProbabilityTheory.langevinFokkerPlanck V 2 ρ x := by
  have h1 : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (ρ y • eucGrad V y) i) x := fun i ↦ by
    have hρ_diff : DifferentiableAt ℝ ρ x := hρ.differentiableAt (by norm_num)
    have hfun : (fun y ↦ (ρ y • eucGrad V y) i) = fun y ↦ ρ y * eucGrad V y i := by
      ext y; simp only [PiLp.smul_apply, smul_eq_mul]
    rw [hfun]
    exact hρ_diff.mul (differentiableAt_eucGrad_coord_at hV i)
  have h2 : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ eucGrad ρ y i) x :=
    differentiableAt_eucGrad_coord_at hρ
  rw [ProbabilityTheory.langevinFokkerPlanck_apply, show (2 : ℝ) / 2 = 1 by norm_num, one_mul,
    eucLaplacian_eq_eucDiv_eucGrad, eucDiv_apply, eucDiv_apply, eucDiv_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hadd : (fun y ↦ (ρ y • eucGrad V y + eucGrad ρ y) i) =
      fun y ↦ (ρ y • eucGrad V y) i + eucGrad ρ y i := by
    ext y; simp only [PiLp.add_apply]
  rw [hadd]
  exact eucPartial_add i (h1 i) (h2 i)

/-- Bridge expressing the backward generator term in `bdecRelativeRHS` via the canonical
`ProbabilityTheory.langevinGenerator V 2 g x` operator from
`PaperLib.Probability.Diffusion.LangevinFokkerPlanck.Basic`. -/
theorem bdecRelativeRHS_eq_langevinGenerator_sub_add (V π : Euc d → ℝ) (Ω : Set (Euc d))
    (τ₁ τ₂ : ℝ) (g gHat : Euc d → ℝ) (x : Euc d) :
    bdecRelativeRHS V π Ω τ₁ τ₂ g gHat x =
      ProbabilityTheory.langevinGenerator V 2 g x -
        τ₁ * (g x - meanRelativeDensitySq Ω π g) * g x +
        τ₂ * ∫ y in Ω, min (gHat x) (gHat y) * (g y - g x) * π y ∂volume := by
  rw [bdecRelativeRHS_apply, ProbabilityTheory.langevinGenerator_apply]
  norm_num

/-- Product rule for the Euclidean Riesz gradient. -/
theorem eucGrad_mul {u v : Euc d → ℝ} {x : Euc d} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    eucGrad (fun y ↦ u y * v y) x = v x • eucGrad u x + u x • eucGrad v x := by
  apply ext_inner_right ℝ; intro w; rw [inner_eucGrad]
  change fderiv ℝ (u * v) x w = _
  rw [(hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, inner_add_left, inner_smul_left, inner_eucGrad,
    RCLike.conj_to_real]; ring

/-- Pointwise Langevin flux identity for $\rho = \pi g$. -/
theorem langevinFlux_mul_eq_smul_eucGrad {V π g : Euc d → ℝ} {y : Euc d}
    (hπ : DifferentiableAt ℝ π y) (hg : DifferentiableAt ℝ g y)
    (hgrad_π : eucGrad π y = -π y • eucGrad V y) :
    (π y * g y) • eucGrad V y + eucGrad (fun z ↦ π z * g z) y = π y • eucGrad g y := by
  rw [eucGrad_mul hπ hg, hgrad_π, smul_smul]; ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Pointwise Langevin flux identity for a Gibbs target density $\pi(y) = \exp(-V(y)) / Z$. -/
theorem langevinFlux_exp_neg_div_eq_smul_eucGrad {V g : Euc d → ℝ} {y : Euc d} (Z : ℝ)
    (hV : DifferentiableAt ℝ V y) (hg : DifferentiableAt ℝ g y) :
    ((Real.exp (-V y) / Z) * g y) • eucGrad V y +
        eucGrad (fun z ↦ (Real.exp (-V z) / Z) * g z) y =
      (Real.exp (-V y) / Z) • eucGrad g y :=
  langevinFlux_mul_eq_smul_eucGrad ((differentiableAt_id.neg.exp.div_const Z).comp y hV) hg
    (eucGrad_exp_neg_div Z hV)

/-- Pointwise divergence identity for the weighted relative gradient $\pi \nabla g$ at any point
where $\pi$ is differentiable, $g$ is $C^2$, and $\nabla \pi(x) = -\pi(x) \nabla V(x)$. -/
theorem eucDiv_smul_eucGrad_eq_at {V π g : Euc d → ℝ} {x : Euc d}
    (hπ : DifferentiableAt ℝ π x) (hg : ContDiffAt ℝ 2 g x)
    (hgrad_π : eucGrad π x = -π x • eucGrad V x) :
    eucDiv (fun y ↦ π y • eucGrad g y) x =
      π x * (-⟪eucGrad V x, eucGrad g x⟫ + eucLaplacian g x) := by
  rw [eucDiv_smul hπ (differentiableAt_eucGrad_coord_at hg), ← eucLaplacian_eq_eucDiv_eucGrad,
    hgrad_π, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Local Gauss–Green integration-by-parts algebraic identity at $x$:
$\nabla\cdot(\pi g \nabla g)(x) = \pi(x) \|\nabla g(x)\|^2 + g(x) \nabla\cdot(\pi \nabla g)(x)$. -/
theorem eucDiv_g_smul_pi_smul_eucGrad_eq_at {π g : Euc d → ℝ} {x : Euc d}
    (hπ : DifferentiableAt ℝ π x) (hg : ContDiffAt ℝ 2 g x) :
    eucDiv (fun y ↦ (π y * g y) • eucGrad g y) x =
      π x * ‖eucGrad g x‖ ^ 2 + g x * eucDiv (fun y ↦ π y • eucGrad g y) x := by
  have hvec : (fun y ↦ (π y * g y) • eucGrad g y) =
      fun y ↦ g y • (π y • eucGrad g y) := by
    ext y i; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  have hdiff_F : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (π y • eucGrad g y) i) x := fun i ↦ by
    have hfun : (fun y ↦ (π y • eucGrad g y) i) = fun y ↦ π y * eucGrad g y i := by
      ext y; simp only [PiLp.smul_apply, smul_eq_mul]
    rw [hfun]
    exact hπ.mul (differentiableAt_eucGrad_coord_at hg i)
  rw [hvec, eucDiv_smul (hg.differentiableAt (by norm_num)) hdiff_F, real_inner_smul_right,
    real_inner_self_eq_norm_sq]

/-- Local Fokker–Planck divergence identity on an open domain $\Omega$: for $\rho = \pi g$ with
$C^2$ relative density $g$ on $\Omega$, $\nabla\cdot(\rho\nabla V + \nabla\rho)(x) =
\nabla\cdot(\pi \nabla g)(x) = \pi(x)(-\langle \nabla V(x), \nabla g(x) \rangle + \Delta g(x))$
at every $x \in \Omega$. -/
theorem eucDiv_langevinFlux_eq_of_isOpen {Ω : Set (Euc d)} {V π g : Euc d → ℝ} {x : Euc d}
    (hΩ : IsOpen Ω) (hx : x ∈ Ω) (hπ : ∀ y ∈ Ω, DifferentiableAt ℝ π y)
    (hg : ∀ y ∈ Ω, ContDiffAt ℝ 2 g y)
    (hgrad_π : ∀ y ∈ Ω, eucGrad π y = -π y • eucGrad V y) :
    eucDiv (fun y ↦ (π y * g y) • eucGrad V y + eucGrad (fun z ↦ π z * g z) y) x =
      π x * (-⟪eucGrad V x, eucGrad g x⟫ + eucLaplacian g x) := by
  have hnhds : (fun y ↦ (π y * g y) • eucGrad V y + eucGrad (fun z ↦ π z * g z) y) =ᶠ[𝓝 x]
      fun y ↦ π y • eucGrad g y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact langevinFlux_mul_eq_smul_eucGrad (hπ y hy)
      ((hg y hy).differentiableAt (by norm_num)) (hgrad_π y hy)
  rw [eucDiv_congr_nhds hnhds]
  exact eucDiv_smul_eucGrad_eq_at (hπ x hx) (hg x hx) (hgrad_π x hx)

/-- Global Fokker–Planck divergence identity for $\rho = \pi g$ on $\mathbb{R}^d$. -/
theorem eucDiv_langevinFlux_eq {V π g : Euc d → ℝ} {x : Euc d}
    (hπ : ∀ y, DifferentiableAt ℝ π y) (hg : ContDiff ℝ 2 g)
    (hgrad_π : ∀ y, eucGrad π y = -π y • eucGrad V y) :
    eucDiv (fun y ↦ (π y * g y) • eucGrad V y + eucGrad (fun z ↦ π z * g z) y) x =
      π x * (-⟪eucGrad V x, eucGrad g x⟫ + eucLaplacian g x) :=
  eucDiv_langevinFlux_eq_of_isOpen isOpen_univ (Set.mem_univ x) (fun y _ ↦ hπ y)
    (fun _ _ ↦ hg.contDiffAt) (fun y _ ↦ hgrad_π y)

/-- Full Fokker–Planck divergence identity for a Gibbs target density
$\pi(y) = \exp(-V(y)) / Z$ and $\rho = \pi g$. -/
theorem eucDiv_langevinFlux_exp_neg_div_eq {V g : Euc d → ℝ} {x : Euc d} (Z : ℝ)
    (hV : ∀ y, DifferentiableAt ℝ V y) (hg : ContDiff ℝ 2 g) :
    eucDiv (fun y ↦ ((Real.exp (-V y) / Z) * g y) • eucGrad V y +
        eucGrad (fun z ↦ (Real.exp (-V z) / Z) * g z) y) x =
      (Real.exp (-V x) / Z) * (-⟪eucGrad V x, eucGrad g x⟫ + eucLaplacian g x) :=
  eucDiv_langevinFlux_eq (fun y ↦ (differentiableAt_id.neg.exp.div_const Z).comp y (hV y)) hg
    (fun y ↦ eucGrad_exp_neg_div Z (hV y))

/-- Equivalence of `bdecDensityRHS` (Eq. (6)) and `bdecRelativeRHS` (Eq. (7)) when $\rho = \pi g$
and $\hat{\rho} = \pi \hat{g}$. -/
theorem bdecDensityRHS_eq_pi_mul_bdecRelativeRHS {V π g gHat : Euc d → ℝ} {Ω Ω_t : Set (Euc d)}
    {τ₁ τ₂ : ℝ} {x : Euc d} (hΩ : MeasurableSet Ω) (hΩ_t : MeasurableSet Ω_t) (hsub : Ω_t ⊆ Ω)
    (hg_zero : ∀ y ∈ Ω \ Ω_t, g y = 0) (hπ_pos : ∀ y ∈ Ω, 0 < π y) (hx : x ∈ Ω)
    (hdiv : eucDiv (fun y ↦ (π y * g y) • eucGrad V y + eucGrad (fun z ↦ π z * g z) y) x =
      π x * (-⟪eucGrad V x, eucGrad g x⟫ + eucLaplacian g x)) :
    bdecDensityRHS V π Ω Ω_t τ₁ τ₂ (fun y ↦ π y * g y) (fun y ↦ π y * gHat y) x =
      π x * bdecRelativeRHS V π Ω τ₁ τ₂ g gHat x := by
  have hπx_ne : π x ≠ 0 := (hπ_pos x hx).ne'
  have hπ_ne_t : ∀ y ∈ Ω_t, π y ≠ 0 := fun y hy ↦ (hπ_pos y (hsub hy)).ne'
  have hbd : birthDeathRate Ω_t π (fun y ↦ π y * g y) x =
      g x - meanRelativeDensitySq Ω π g := by
    rw [birthDeathRate_eq_sub_meanRelativeDensitySq hΩ_t hπ_ne_t hπx_ne,
      meanRelativeDensitySq_eq_setIntegral_support hΩ hΩ_t hsub hg_zero]
  have hmh : ∫ y in Ω, mhSymmetricRate π (fun z ↦ π z * gHat z) x y *
      (π x * (π y * g y) - π y * (π x * g x)) ∂volume =
      π x * ∫ y in Ω, min (gHat x) (gHat y) * (g y - g x) * π y ∂volume := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hΩ fun y hy ↦ ?_
    have hπy_ne : π y ≠ 0 := (hπ_pos y hy).ne'
    simp only [mhSymmetricRate_apply, mul_div_cancel_left₀ _ hπx_ne, mul_div_cancel_left₀ _ hπy_ne]
    ring
  rw [bdecDensityRHS_apply, bdecRelativeRHS_apply, hdiv, hbd, hmh]; ring

/-- Equivalence of `bdecDensityRHS` and `bdecRelativeRHS` for a Gibbs target density. -/
theorem bdecDensityRHS_eq_pi_mul_bdecRelativeRHS_of_gibbs {V g gHat : Euc d → ℝ}
    {Ω Ω_t : Set (Euc d)} {Z τ₁ τ₂ : ℝ} {x : Euc d} (hΩ : MeasurableSet Ω)
    (hΩ_t : MeasurableSet Ω_t) (hsub : Ω_t ⊆ Ω) (hg_zero : ∀ y ∈ Ω \ Ω_t, g y = 0)
    (hZ : 0 < Z) (hx : x ∈ Ω) (hV : ∀ y, DifferentiableAt ℝ V y) (hg : ContDiff ℝ 2 g) :
    let π := fun y ↦ Real.exp (-V y) / Z
    bdecDensityRHS V π Ω Ω_t τ₁ τ₂ (fun y ↦ π y * g y) (fun y ↦ π y * gHat y) x =
      π x * bdecRelativeRHS V π Ω τ₁ τ₂ g gHat x :=
  bdecDensityRHS_eq_pi_mul_bdecRelativeRHS hΩ hΩ_t hsub hg_zero
    (fun _ _ ↦ div_pos (Real.exp_pos _) hZ) hx (eucDiv_langevinFlux_exp_neg_div_eq Z hV hg)

/-- Outside $\Omega_t$ where $\rho(x) = 0$, `bdecDensityRHS` reduces to the MH inflow integral. -/
theorem bdecDensityRHS_of_rho_eq_zero {V π ρ ρHat : Euc d → ℝ} {Ω Ω_t : Set (Euc d)}
    {τ₁ τ₂ : ℝ} {x : Euc d} (hρx : ρ x = 0)
    (hdiv : eucDiv (fun y ↦ ρ y • eucGrad V y + eucGrad ρ y) x = 0) :
    bdecDensityRHS V π Ω Ω_t τ₁ τ₂ ρ ρHat x =
      τ₂ * ∫ y in Ω, mhSymmetricRate π ρHat x y * π x * ρ y ∂volume := by
  rw [bdecDensityRHS_apply, hdiv, hρx, mul_zero, sub_zero, zero_add]
  congr 1; congr 1; ext y; ring

/-- Instantaneous support-expansion lower bound outside $\Omega_t$ (line 492 of `BDEC.tex`). -/
theorem bdecDensityRHS_outside_support_ge {V π ρ ρHat : Euc d → ℝ} {Ω Ω_t : Set (Euc d)}
    {τ₁ τ₂ : ℝ} (c : ℝ) {x : Euc d} (hΩ : MeasurableSet Ω) (hτ₂ : 0 ≤ τ₂) (hx : x ∈ Ω)
    (hπx : 0 ≤ π x) (hc_le : ∀ y ∈ Ω, c ≤ ρHat y / π y) (hρ_nonneg : ∀ y ∈ Ω, 0 ≤ ρ y)
    (hρ_int : IntegrableOn ρ Ω volume) (hρ_mass : ∫ y in Ω, ρ y ∂volume = 1)
    (hmh_int : IntegrableOn (fun y ↦ mhSymmetricRate π ρHat x y * π x * ρ y) Ω volume)
    (hρx : ρ x = 0) (hdiv : eucDiv (fun y ↦ ρ y • eucGrad V y + eucGrad ρ y) x = 0) :
    τ₂ * c * π x ≤ bdecDensityRHS V π Ω Ω_t τ₁ τ₂ ρ ρHat x := by
  rw [bdecDensityRHS_of_rho_eq_zero hρx hdiv]
  have h1 : c * π x = ∫ y in Ω, (c * π x) * ρ y ∂volume := by
    rw [integral_const_mul, hρ_mass, mul_one]
  have h2 : ∫ y in Ω, (c * π x) * ρ y ∂volume ≤
      ∫ y in Ω, mhSymmetricRate π ρHat x y * π x * ρ y ∂volume := by
    refine setIntegral_mono_on (hρ_int.const_mul (c * π x)) hmh_int hΩ fun y hy ↦ ?_
    have hR : c ≤ mhSymmetricRate π ρHat x y := le_mhSymmetricRate c (hc_le x hx) (hc_le y hy)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR hπx) (hρ_nonneg y hy)
  calc τ₂ * c * π x = τ₂ * (c * π x) := by ring
    _ ≤ τ₂ * ∫ y in Ω, mhSymmetricRate π ρHat x y * π x * ρ y ∂volume :=
        mul_le_mul_of_nonneg_left (h1.trans_le h2) hτ₂

/-- Strict positivity of the instantaneous density growth rate outside $\Omega_t$ when
$\tau_2, c, \pi(x) > 0$. -/
theorem bdecDensityRHS_outside_support_pos {V π ρ ρHat : Euc d → ℝ} {Ω Ω_t : Set (Euc d)}
    {τ₁ τ₂ : ℝ} (c : ℝ) {x : Euc d} (hΩ : MeasurableSet Ω) (hτ₂ : 0 < τ₂) (hc : 0 < c)
    (hx : x ∈ Ω) (hπx : 0 < π x) (hc_le : ∀ y ∈ Ω, c ≤ ρHat y / π y)
    (hρ_nonneg : ∀ y ∈ Ω, 0 ≤ ρ y) (hρ_int : IntegrableOn ρ Ω volume)
    (hρ_mass : ∫ y in Ω, ρ y ∂volume = 1)
    (hmh_int : IntegrableOn (fun y ↦ mhSymmetricRate π ρHat x y * π x * ρ y) Ω volume)
    (hρx : ρ x = 0) (hdiv : eucDiv (fun y ↦ ρ y • eucGrad V y + eucGrad ρ y) x = 0) :
    0 < bdecDensityRHS V π Ω Ω_t τ₁ τ₂ ρ ρHat x :=
  (mul_pos (mul_pos hτ₂ hc) hπx).trans_le
    (bdecDensityRHS_outside_support_ge c hΩ hτ₂.le hx hπx.le hc_le hρ_nonneg hρ_int hρ_mass
      hmh_int hρx hdiv)

end ContinuousPDE

/-! ### 2. $\chi^2$-Divergence, Exploration Rate, Infimum Ratios, and Lower Bound -/

section DivergenceAndExploration

/-- $\chi^2$-divergence $D_t = \int_\Omega \frac{\rho_t(x)^2}{\pi(x)}\,dx - 1$ (Eq. (8)). -/
def chiSqDivergence (Ω : Set (Euc d)) (π ρ : Euc d → ℝ) : ℝ :=
  (∫ x in Ω, (ρ x) ^ 2 / π x ∂volume) - 1

/-- Definitional unfolding of `chiSqDivergence`. -/
theorem chiSqDivergence_def (Ω : Set (Euc d)) (π ρ : Euc d → ℝ) :
    chiSqDivergence Ω π ρ = (∫ x in Ω, (ρ x) ^ 2 / π x ∂volume) - 1 := by rfl

/-- Adding $1$ to `chiSqDivergence Ω π ρ` recovers $\int_\Omega \frac{\rho(x)^2}{\pi(x)}\,dx$. -/
theorem chiSqDivergence_add_one (Ω : Set (Euc d)) (π ρ : Euc d → ℝ) :
    chiSqDivergence Ω π ρ + 1 = ∫ x in Ω, (ρ x) ^ 2 / π x ∂volume := sub_add_cancel _ 1

/-- Exact bridge between the paper's integral formula `chiSqDivergence Ω π ρ` and the canonical
measure-theoretic Pearson $\chi^2$-divergence `InformationTheory.chiSqDiv` applied to the
probability measures on $\Omega$ with densities $\rho$ and $\pi$. -/
theorem toReal_chiSqDiv_eq_chiSqDivergence {Ω : Set (Euc d)} {π ρ : Euc d → ℝ}
    (hΩ : MeasurableSet Ω) (hπ_pos : ∀ x ∈ Ω, 0 < π x) (hρ_nn : ∀ x ∈ Ω, 0 ≤ ρ x)
    (hπ_int : IntegrableOn π Ω volume) (hρ_int : IntegrableOn ρ Ω volume)
    (hρ2_int : IntegrableOn (fun x ↦ (ρ x) ^ 2 / π x) Ω volume)
    (hπ_mass : ∫ x in Ω, π x ∂volume = 1) (hρ_mass : ∫ x in Ω, ρ x ∂volume = 1) :
    let μ := (volume : Measure (Euc d)).restrict Ω
    let P := μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x))
    let Q := μ.withDensity (fun x ↦ ENNReal.ofReal (π x))
    (InformationTheory.chiSqDiv P Q).toReal = chiSqDivergence Ω π ρ := by
  intro μ P Q
  have hQ_univ : Q Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hπ_ae : 0 ≤ᵐ[μ] π :=
      (ae_restrict_iff' hΩ).mpr (Eventually.of_forall fun x hx ↦ (hπ_pos x hx).le)
    rw [← ofReal_integral_eq_lintegral_ofReal hπ_int hπ_ae, hπ_mass, ENNReal.ofReal_one]
  have : IsFiniteMeasure Q := ⟨by rw [hQ_univ]; exact ENNReal.one_lt_top⟩
  have hπ_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (π x)) μ :=
    hπ_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hrat_aem : AEMeasurable (fun x ↦ ρ x / π x) μ :=
    hρ_int.aestronglyMeasurable.aemeasurable.div hπ_int.aestronglyMeasurable.aemeasurable
  have hg_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (ρ x / π x)) μ :=
    hrat_aem.ennreal_ofReal
  have hP_eq : P = Q.withDensity (fun x ↦ ENNReal.ofReal (ρ x / π x)) := by
    change μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) =
      (μ.withDensity (fun x ↦ ENNReal.ofReal (π x))).withDensity
        (fun x ↦ ENNReal.ofReal (ρ x / π x))
    rw [← withDensity_mul₀ hπ_aem hg_aem]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ] with x hx
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hπ_pos x hx).le, mul_div_cancel₀ (ρ x) (hπ_pos x hx).ne']
  have hPQ : P ≪ Q := by
    rw [hP_eq]; exact withDensity_absolutelyContinuous Q _
  have hg_aem_Q : AEMeasurable (fun x ↦ ENNReal.ofReal (ρ x / π x)) Q :=
    hg_aem.mono_ac (withDensity_absolutelyContinuous μ _)
  have hrn : P.rnDeriv Q =ᵐ[Q] fun x ↦ ENNReal.ofReal (ρ x / π x) := by
    rw [hP_eq]; exact Measure.rnDeriv_withDensity₀ Q hg_aem_Q
  have hae_Q : ∀ᵐ x ∂Q, (P.rnDeriv Q x).toReal = ρ x / π x := by
    have hΩ_Q : ∀ᵐ x ∂Q, x ∈ Ω :=
      (withDensity_absolutelyContinuous μ _) (ae_restrict_mem hΩ)
    filter_upwards [hrn, hΩ_Q] with x hrx hxΩ
    rw [hrx, ENNReal.toReal_ofReal (div_nonneg (hρ_nn x hxΩ) (hπ_pos x hxΩ).le)]
  have hsq_eq : ∀ x ∈ Ω, (ρ x / π x - 1) ^ 2 * π x = (ρ x) ^ 2 / π x - 2 * ρ x + π x := by
    intro x hx; have hne := (hπ_pos x hx).ne'; field_simp [hne]; ring
  have hsub_int : Integrable (fun x ↦ (ρ x) ^ 2 / π x - 2 * ρ x) μ :=
    hρ2_int.sub (hρ_int.const_mul 2)
  have hint_prod : Integrable (fun x ↦ (ρ x / π x - 1) ^ 2 * π x) μ := by
    refine (hsub_int.add hπ_int).congr ?_
    filter_upwards [ae_restrict_mem hΩ] with x hx; exact (hsq_eq x hx).symm
  have hchi_eq : InformationTheory.chiSqDiv P Q =
      ENNReal.ofReal (∫ x, (ρ x / π x - 1) ^ 2 * π x ∂μ) := by
    rw [InformationTheory.chiSqDiv_of_ac hPQ]
    have hl1 : ∫⁻ x, ENNReal.ofReal (((P.rnDeriv Q x).toReal - 1) ^ 2) ∂Q =
        ∫⁻ x, ENNReal.ofReal ((ρ x / π x - 1) ^ 2) ∂Q := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_Q] with x hx; rw [hx]
    have hsq_aem : AEMeasurable (fun x ↦ ENNReal.ofReal ((ρ x / π x - 1) ^ 2)) μ :=
      ((hrat_aem.sub aemeasurable_const).pow_const 2).ennreal_ofReal
    rw [hl1]
    change ∫⁻ x, ENNReal.ofReal ((ρ x / π x - 1) ^ 2) ∂(μ.withDensity fun y ↦
      ENNReal.ofReal (π y)) = _
    rw [lintegral_withDensity_eq_lintegral_mul₀ hπ_aem hsq_aem]
    have hm_ae : (fun x ↦ ENNReal.ofReal (π x) * ENNReal.ofReal ((ρ x / π x - 1) ^ 2)) =ᵐ[μ]
        fun x ↦ ENNReal.ofReal ((ρ x / π x - 1) ^ 2 * π x) := by
      filter_upwards [ae_restrict_mem hΩ] with x hx
      rw [← ENNReal.ofReal_mul (hπ_pos x hx).le, mul_comm (π x)]
    simp only [Pi.mul_apply]
    rw [lintegral_congr_ae hm_ae, ← ofReal_integral_eq_lintegral_ofReal hint_prod]
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact mul_nonneg (sq_nonneg _) (hπ_pos x hx).le
  have hint_val : ∫ x, (ρ x / π x - 1) ^ 2 * π x ∂μ = chiSqDivergence Ω π ρ := by
    have hcongr : ∫ x, (ρ x / π x - 1) ^ 2 * π x ∂μ =
        ∫ x in Ω, ((ρ x) ^ 2 / π x - 2 * ρ x) + π x ∂volume :=
      setIntegral_congr_fun hΩ hsq_eq
    rw [hcongr, integral_add hsub_int hπ_int,
      integral_sub hρ2_int (hρ_int.const_mul 2), integral_const_mul, hρ_mass, hπ_mass,
      chiSqDivergence_def]
    ring
  have hnonneg : 0 ≤ chiSqDivergence Ω π ρ := by
    rw [← hint_val]
    exact integral_nonneg_of_ae ((ae_restrict_iff' hΩ).mpr (Eventually.of_forall fun x hx ↦
      mul_nonneg (sq_nonneg _) (hπ_pos x hx).le))
  rw [hchi_eq, hint_val, ENNReal.toReal_ofReal hnonneg]

/-- At the stationary target density $\rho = \pi$ with $\int_\Omega \pi = 1$ and $\pi \ne 0$ on
$\Omega$, the $\chi^2$-divergence vanishes. -/
theorem chiSqDivergence_self_eq_zero {Ω : Set (Euc d)} {π : Euc d → ℝ}
    (hΩ : MeasurableSet Ω) (hπ_ne : ∀ x ∈ Ω, π x ≠ 0)
    (hπ_mass : ∫ x in Ω, π x ∂volume = 1) :
    chiSqDivergence Ω π π = 0 := by
  rw [chiSqDivergence_def]
  have hcongr : ∫ x in Ω, (π x) ^ 2 / π x ∂volume = ∫ x in Ω, π x ∂volume :=
    setIntegral_congr_fun hΩ fun x hx ↦ by rw [sq, mul_div_cancel_right₀ _ (hπ_ne x hx)]
  rw [hcongr, hπ_mass, sub_self]

/-- Support localization of $\chi^2$-divergence. -/
theorem chiSqDivergence_eq_setIntegral_support {Ω Ω_t : Set (Euc d)} {π ρ : Euc d → ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_t : MeasurableSet Ω_t) (hsub : Ω_t ⊆ Ω)
    (hρ_zero : ∀ x ∈ Ω \ Ω_t, ρ x = 0) :
    chiSqDivergence Ω π ρ = chiSqDivergence Ω_t π ρ := by
  simp only [chiSqDivergence_def]
  rw [setIntegral_eq_of_subset_of_eq_zero_diff hΩ hΩ_t hsub fun x hx ↦ by
    rw [hρ_zero x hx, sq, zero_mul, zero_div]]

/-- Representation of `chiSqDivergence` in terms of `meanRelativeDensitySq`. -/
theorem chiSqDivergence_eq_meanRelativeDensitySq_sub_one {Ω_t : Set (Euc d)} {π ρ : Euc d → ℝ}
    (hΩ_t : MeasurableSet Ω_t) (hπ_ne : ∀ x ∈ Ω_t, π x ≠ 0) :
    chiSqDivergence Ω_t π ρ = meanRelativeDensitySq Ω_t π (relativeDensity π ρ) - 1 := by
  rw [chiSqDivergence_def, meanRelativeDensitySq_relativeDensity_eq hΩ_t hπ_ne]

/-- Representation of `chiSqDivergence` when $\rho = g \pi$ on $\Omega_t$ with $\pi \ne 0$. -/
theorem chiSqDivergence_of_eq_mul_pi {Ω_t : Set (Euc d)} {π ρ g : Euc d → ℝ}
    (hΩ_t : MeasurableSet Ω_t) (hπ_ne : ∀ x ∈ Ω_t, π x ≠ 0)
    (hρ : ∀ x ∈ Ω_t, ρ x = g x * π x) :
    chiSqDivergence Ω_t π ρ = meanRelativeDensitySq Ω_t π g - 1 := by
  rw [chiSqDivergence_def, meanRelativeDensitySq_def]
  congr 1; refine setIntegral_congr_fun hΩ_t fun x hx ↦ ?_
  have hne := hπ_ne x hx; rw [hρ x hx]; field_simp [hne]

/-- Exploration rate $Z_t = \int_{\Omega_t} \pi(x)\,dx$ measuring the target probability mass. -/
def explorationRate (Ω_t : Set (Euc d)) (π : Euc d → ℝ) : ℝ := ∫ x in Ω_t, π x ∂volume

/-- Definitional unfolding of `explorationRate`. -/
theorem explorationRate_def (Ω_t : Set (Euc d)) (π : Euc d → ℝ) :
    explorationRate Ω_t π = ∫ x in Ω_t, π x ∂volume := by rfl

/-- Nonnegativity of the exploration rate $Z_t$ when $\pi \ge 0$ on $\Omega_t$. -/
theorem explorationRate_nonneg {Ω_t : Set (Euc d)} {π : Euc d → ℝ}
    (hΩ_t : MeasurableSet Ω_t) (hπ : ∀ x ∈ Ω_t, 0 ≤ π x) :
    0 ≤ explorationRate Ω_t π := setIntegral_nonneg hΩ_t hπ

/-- Monotonicity of the exploration rate $Z_t$ under expansion $\Omega_s \subseteq \Omega_t$. -/
theorem explorationRate_mono {Ω_s Ω_t : Set (Euc d)} {π : Euc d → ℝ}
    (hΩ_t : MeasurableSet Ω_t) (hsub : Ω_s ⊆ Ω_t) (hπ_nonneg : ∀ x ∈ Ω_t, 0 ≤ π x)
    (hπ_int : IntegrableOn π Ω_t volume) :
    explorationRate Ω_s π ≤ explorationRate Ω_t π :=
  setIntegral_mono_set hπ_int ((ae_restrict_iff' hΩ_t).mpr (Eventually.of_forall hπ_nonneg))
    hsub.eventuallySubset

/-- On the full target support $\Omega$ with $\int_\Omega \pi = 1$, the exploration rate is $1$. -/
theorem explorationRate_self_eq_one {Ω : Set (Euc d)} {π : Euc d → ℝ}
    (hπ_mass : ∫ x in Ω, π x ∂volume = 1) : explorationRate Ω π = 1 := hπ_mass

/-- Upper bound $Z_t \le 1$. -/
theorem explorationRate_le_one {Ω Ω_t : Set (Euc d)} {π : Euc d → ℝ} (hΩ : MeasurableSet Ω)
    (hsub : Ω_t ⊆ Ω) (hπ_nonneg : ∀ x ∈ Ω, 0 ≤ π x) (hπ_int : IntegrableOn π Ω volume)
    (hπ_mass : ∫ x in Ω, π x ∂volume = 1) : explorationRate Ω_t π ≤ 1 := by
  rw [← explorationRate_self_eq_one hπ_mass]; exact explorationRate_mono hΩ hsub hπ_nonneg hπ_int

/-- Infimum density ratio $\inf_{x \in S} \frac{\rho(x)}{\pi(x)}$ over a domain
$S \subseteq \mathbb{R}^d$. -/
def infDensityRatio (S : Set (Euc d)) (π ρ : Euc d → ℝ) : ℝ :=
  sInf ((fun x ↦ ρ x / π x) '' S)

/-- Definitional unfolding of `infDensityRatio`. -/
theorem infDensityRatio_def (S : Set (Euc d)) (π ρ : Euc d → ℝ) :
    infDensityRatio S π ρ = sInf ((fun x ↦ ρ x / π x) '' S) := by rfl

/-- Nonnegativity of `infDensityRatio S π ρ` whenever $\rho(x) / \pi(x) \ge 0$ on $S$. -/
theorem infDensityRatio_nonneg {S : Set (Euc d)} {π ρ : Euc d → ℝ}
    (h0 : ∀ x ∈ S, 0 ≤ ρ x / π x) : 0 ≤ infDensityRatio S π ρ :=
  Real.sInf_nonneg fun _ ⟨x, hx, hr⟩ ↦ hr ▸ h0 x hx

/-- Pointwise lower bound `infDensityRatio S π ρ ≤ ρ x / π x` for $x \in S$ when bounded below. -/
theorem infDensityRatio_le {S : Set (Euc d)} {π ρ : Euc d → ℝ} {x : Euc d} (hx : x ∈ S)
    (hbdd : BddBelow ((fun y ↦ ρ y / π y) '' S)) :
    infDensityRatio S π ρ ≤ ρ x / π x := csInf_le hbdd ⟨x, hx, rfl⟩

/-- Pointwise lower bound `infDensityRatio S π ρ ≤ ρ x / π x` for $x \in S$ when
$\rho / \pi \ge 0$ on $S$. -/
theorem infDensityRatio_le_of_nonneg {S : Set (Euc d)} {π ρ : Euc d → ℝ} {x : Euc d}
    (hx : x ∈ S) (h0 : ∀ y ∈ S, 0 ≤ ρ y / π y) :
    infDensityRatio S π ρ ≤ ρ x / π x :=
  infDensityRatio_le hx ⟨0, fun _ ⟨y, hy, hr⟩ ↦ hr ▸ h0 y hy⟩

/-- Pointwise product bound `(infDensityRatio S π ρ) * π x ≤ ρ x` for $x \in S$ when $\pi > 0$
and $\rho \ge 0$ on $S$. -/
theorem infDensityRatio_mul_le {S : Set (Euc d)} {π ρ : Euc d → ℝ} {x : Euc d} (hx : x ∈ S)
    (hπ : ∀ y ∈ S, 0 < π y) (hρ : ∀ y ∈ S, 0 ≤ ρ y) :
    infDensityRatio S π ρ * π x ≤ ρ x :=
  (le_div_iff₀ (hπ x hx)).mp
    (infDensityRatio_le_of_nonneg hx fun y hy ↦ div_nonneg (hρ y hy) (hπ y hy).le)

/-- Universal lower bound characterization `c ≤ infDensityRatio S π ρ` on a nonempty domain $S$. -/
theorem le_infDensityRatio {S : Set (Euc d)} {π ρ : Euc d → ℝ} (c : ℝ) (hS : S.Nonempty)
    (hc : ∀ x ∈ S, c ≤ ρ x / π x) : c ≤ infDensityRatio S π ρ :=
  le_csInf (hS.image _) fun _ ⟨x, hx, hr⟩ ↦ hr ▸ hc x hx

/-- Primary exponential convergence rate constant $\kappa_1 = 2 \tau_1 + 2 c \tau_2$. -/
def bdecKappa1 (τ₁ τ₂ c : ℝ) : ℝ := 2 * τ₁ + 2 * c * τ₂

/-- Definitional unfolding of `bdecKappa1`. -/
theorem bdecKappa1_def (τ₁ τ₂ c : ℝ) : bdecKappa1 τ₁ τ₂ c = 2 * τ₁ + 2 * c * τ₂ := by rfl

/-- Strict positivity of $\kappa_1 = 2 \tau_1 + 2 c \tau_2$. -/
theorem bdecKappa1_pos {τ₁ τ₂ c : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 ≤ τ₂) (hc : 0 ≤ c) :
    0 < bdecKappa1 τ₁ τ₂ c := by
  rw [bdecKappa1_def]; positivity

/-- Secondary transient convergence constant
$\kappa_2 = \frac{2 \tau_1 (1 - G_{t_0})}{\tau_2 c}$. -/
def bdecKappa2 (τ₁ τ₂ c G_t0 : ℝ) : ℝ := 2 * τ₁ * (1 - G_t0) / (τ₂ * c)

/-- Definitional unfolding of `bdecKappa2`. -/
theorem bdecKappa2_def (τ₁ τ₂ c G_t0 : ℝ) :
    bdecKappa2 τ₁ τ₂ c G_t0 = 2 * τ₁ * (1 - G_t0) / (τ₂ * c) := by rfl

/-- Nonnegativity of $\kappa_2$ when $\tau_1 \ge 0$, $\tau_2 > 0$, $c > 0$, and $G_{t_0} \le 1$. -/
theorem bdecKappa2_nonneg {τ₁ τ₂ c G_t0 : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 < τ₂) (hc : 0 < c)
    (hG : G_t0 ≤ 1) : 0 ≤ bdecKappa2 τ₁ τ₂ c G_t0 :=
  div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hG)) (mul_pos hτ₂ hc).le

/-- Cauchy–Schwarz exploration lower bound $(D_t + 1) Z_t \ge 1$ (Eq. (10)). -/
theorem one_le_chiSqDivergence_add_one_mul_explorationRate {Ω Ω_t : Set (Euc d)}
    {π ρ : Euc d → ℝ} (hΩ : MeasurableSet Ω) (hΩ_t : MeasurableSet Ω_t) (hsub : Ω_t ⊆ Ω)
    (hρ_zero : ∀ x ∈ Ω \ Ω_t, ρ x = 0) (hπ_pos : ∀ x ∈ Ω_t, 0 < π x)
    (hρ_mass : ∫ x in Ω_t, ρ x ∂volume = 1)
    (hA_lp : MemLp (fun x ↦ ρ x / Real.sqrt (π x)) 2 (volume.restrict Ω_t))
    (hB_lp : MemLp (fun x ↦ Real.sqrt (π x)) 2 (volume.restrict Ω_t)) :
    1 ≤ (chiSqDivergence Ω π ρ + 1) * explorationRate Ω_t π := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hA_lp hB_lp
  have hmul : ∫ x in Ω_t, (ρ x / Real.sqrt (π x)) * Real.sqrt (π x) ∂volume = 1 := by
    rw [← hρ_mass]
    exact setIntegral_congr_fun hΩ_t fun x hx ↦
      div_mul_cancel₀ (ρ x) (Real.sqrt_pos.mpr (hπ_pos x hx)).ne'
  have hA2 : ∫ x in Ω_t, (ρ x / Real.sqrt (π x)) ^ 2 ∂volume = chiSqDivergence Ω π ρ + 1 := by
    rw [chiSqDivergence_eq_setIntegral_support hΩ hΩ_t hsub hρ_zero, chiSqDivergence_add_one]
    exact setIntegral_congr_fun hΩ_t fun x hx ↦ by rw [div_pow, Real.sq_sqrt (hπ_pos x hx).le]
  have hB2 : ∫ x in Ω_t, (Real.sqrt (π x)) ^ 2 ∂volume = explorationRate Ω_t π :=
    setIntegral_congr_fun hΩ_t fun x hx ↦ Real.sq_sqrt (hπ_pos x hx).le
  rw [hmul, one_pow, hA2, hB2] at hcs; exact hcs

/-- The $\chi^2$-divergence is always bounded below by $1 / Z_t - 1$. -/
theorem inv_explorationRate_sub_one_le_chiSqDivergence {Ω Ω_t : Set (Euc d)} {π ρ : Euc d → ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_t : MeasurableSet Ω_t) (hsub : Ω_t ⊆ Ω)
    (hρ_zero : ∀ x ∈ Ω \ Ω_t, ρ x = 0) (hπ_pos : ∀ x ∈ Ω_t, 0 < π x)
    (hZ_pos : 0 < explorationRate Ω_t π) (hρ_mass : ∫ x in Ω_t, ρ x ∂volume = 1)
    (hA_lp : MemLp (fun x ↦ ρ x / Real.sqrt (π x)) 2 (volume.restrict Ω_t))
    (hB_lp : MemLp (fun x ↦ Real.sqrt (π x)) 2 (volume.restrict Ω_t)) :
    1 / explorationRate Ω_t π - 1 ≤ chiSqDivergence Ω π ρ := by
  have h1 := one_le_chiSqDivergence_add_one_mul_explorationRate hΩ hΩ_t hsub hρ_zero hπ_pos
    hρ_mass hA_lp hB_lp
  have h2 : 1 / explorationRate Ω_t π ≤ chiSqDivergence Ω π ρ + 1 := (div_le_iff₀ hZ_pos).mpr h1
  linarith

/-- Nonnegativity of the exploration-adjusted $\chi^2$-divergence $D_t + 1 - 1 / Z_t \ge 0$. -/
theorem zero_le_chiSqDivergence_add_one_sub_inv_explorationRate {Ω Ω_t : Set (Euc d)}
    {π ρ : Euc d → ℝ} (hΩ : MeasurableSet Ω) (hΩ_t : MeasurableSet Ω_t) (hsub : Ω_t ⊆ Ω)
    (hρ_zero : ∀ x ∈ Ω \ Ω_t, ρ x = 0) (hπ_pos : ∀ x ∈ Ω_t, 0 < π x)
    (hZ_pos : 0 < explorationRate Ω_t π) (hρ_mass : ∫ x in Ω_t, ρ x ∂volume = 1)
    (hA_lp : MemLp (fun x ↦ ρ x / Real.sqrt (π x)) 2 (volume.restrict Ω_t))
    (hB_lp : MemLp (fun x ↦ Real.sqrt (π x)) 2 (volume.restrict Ω_t)) :
    0 ≤ chiSqDivergence Ω π ρ + 1 - 1 / explorationRate Ω_t π := by
  have h := inv_explorationRate_sub_one_le_chiSqDivergence hΩ hΩ_t hsub hρ_zero hπ_pos hZ_pos
    hρ_mass hA_lp hB_lp
  linarith

/-- Remark 1.1 (`BDEC.tex:455-457`): while $D_{t_0} + 1 - 1/Z_{t_0} \ge 0$ always holds,
$D_t + 1 - 1/Z_{t_0}$ becomes strictly negative when $0 < Z_{t_0} < Z_t$ and $\rho_t$ equals the
support-restricted target density $\mathbf{1}_{\Omega_t}(x)\pi(x)/Z_t$. -/
theorem chiSqDivergence_add_one_sub_inv_explorationRate_neg_of_lt
    {Ω Ω_t0 Ω_t : Set (Euc d)} {π : Euc d → ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_t : MeasurableSet Ω_t) (hsub : Ω_t ⊆ Ω)
    (hπ_pos : ∀ x ∈ Ω, 0 < π x) (hZ0_pos : 0 < explorationRate Ω_t0 π)
    (hZ_lt : explorationRate Ω_t0 π < explorationRate Ω_t π) :
    let ρ : Euc d → ℝ := Ω_t.indicator (fun x ↦ π x / explorationRate Ω_t π)
    chiSqDivergence Ω π ρ + 1 - 1 / explorationRate Ω_t0 π < 0 := by
  intro ρ
  have hZ_pos : 0 < explorationRate Ω_t π := hZ0_pos.trans hZ_lt
  have hρ_zero : ∀ x ∈ Ω \ Ω_t, ρ x = 0 := fun x hx ↦ Set.indicator_of_notMem hx.2 _
  have hD : chiSqDivergence Ω π ρ + 1 = 1 / explorationRate Ω_t π := by
    rw [chiSqDivergence_eq_setIntegral_support hΩ hΩ_t hsub hρ_zero, chiSqDivergence_add_one]
    have hcongr : ∫ x in Ω_t, (ρ x) ^ 2 / π x ∂volume =
        ∫ x in Ω_t, π x / (explorationRate Ω_t π) ^ 2 ∂volume := by
      refine setIntegral_congr_fun hΩ_t fun x hx ↦ ?_
      have hπne : π x ≠ 0 := (hπ_pos x (hsub hx)).ne'
      simp only [ρ, Set.indicator_of_mem hx]; field_simp
    rw [hcongr]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, ← explorationRate_def]
    field_simp
  rw [hD, sub_lt_zero]
  exact one_div_lt_one_div_of_lt hZ0_pos hZ_lt

end DivergenceAndExploration

end Papers.arxiv_2305_05529
