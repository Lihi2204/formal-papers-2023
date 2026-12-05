module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis do A. Soares, Amaro G. Barreto,
   Frederico W. Tavares, "Exponential Integrators for Phase-Field Equations using
   Pseudo-spectral Methods: A Python Implementation", arXiv:2305.08998,
   https://arxiv.org/abs/2305.08998. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08998.SpectralDuhamel
public import PaperLib.Analysis.Sobolev.PeriodicBox.Regularity

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix A: 1D Advection–Diffusion Equation and 1D Viscous Burgers' Equation

Formalization of Appendix A ("Other Examples", Sections A.1 and A.2) of
Elvis do A. Soares, Amaro G. Barreto Jr., and Frederico W. Tavares (`arXiv:2305.08998`):

1. **1D Advection–Diffusion Equation (Appendix A.1)**:
   - Linear Fourier symbol `advDiffLinearSymbol u D k = -((u * k : ℂ) * I + (D * k ^ 2 : ℂ))`
     and 1D periodic spatial derivative `periodicDeriv1D`.
   - Two-way Fourier equivalence `advectionDiffusion_pde_iff_spectral_ode` between the PDE
     `∂_t η = -u * ∂_x η + D * ∂_x^2 η` and the decoupled modal ODE in Fourier space.
   - Exact modal exponential solution `advectionDiffusion_modal_exact` and modal norm decay
     `advectionDiffusion_mode_norm_decay` for `D ≥ 0`, `t ≥ 0`.
   - Conservation of total mass `advectionDiffusion_mass_conserved` and `L²` energy dissipation
     `advectionDiffusion_l2_energy_deriv` (`≤ 0` for `D ≥ 0`).
   - Top-hat initial profile `topHatProfile`, paper parameters (`u = 5`, `D = 0.01`, `L = 2π`,
     `N = 4096`, `l = 0.2`, `η₀ = 1`, `x₀ = -π`), total integral `topHatProfile_integral`, and
     exact Fourier transform formula `topHatProfile_boxFourierIntegral`.
2. **1D Viscous Burgers' Equation (Appendix A.2)**:
   - Linear symbol `burgersLinearSymbol ν k = -((ν * k ^ 2 : ℂ))` and conservative nonlinear
     symbol `burgersNonlinearSymbol k F_sq = -((1 / 2 : ℂ) * I * (k : ℂ) * F_sq)`.
   - Conservative flux identity `burgers_nonlinear_flux_identity`:
     `f x * deriv f x = (1 / 2) * deriv (fun y ↦ f y ^ 2) x`.
   - Two-way Fourier equivalence `burgers_pde_iff_spectral_ode` between
     `∂_t η = -η * ∂_x η + ν * ∂_x^2 η` and its spectral ODE formulation.
   - Conservation of total mass/momentum `burgers_mass_conserved` and viscous energy dissipation
     `burgers_energy_dissipation` (`≤ 0` for `ν ≥ 0`).
   - Gaussian initial profile `burgersGaussianInit x = exp(-10 * (x / 2)^2)`, paper parameters
     (`ν = 0.001`, `L = 2π`, `N = 4096`), positivity, even symmetry, and upper bound `≤ 1`.

## Main declarations

* `Papers.arxiv_2305_08998.advDiffLinearSymbol`,
  `Papers.arxiv_2305_08998.periodicDeriv1D`,
  `Papers.arxiv_2305_08998.advectionDiffusion_pde_iff_spectral_ode`,
  `Papers.arxiv_2305_08998.advectionDiffusion_modal_exact`,
  `Papers.arxiv_2305_08998.advectionDiffusion_mode_norm_decay`,
  `Papers.arxiv_2305_08998.advectionDiffusion_mass_conserved`,
  `Papers.arxiv_2305_08998.advectionDiffusion_l2_energy_deriv`,
  `Papers.arxiv_2305_08998.topHatProfile`,
  `Papers.arxiv_2305_08998.topHatProfile_integral`,
  `Papers.arxiv_2305_08998.topHatProfile_boxFourierIntegral`.
* `Papers.arxiv_2305_08998.burgersLinearSymbol`,
  `Papers.arxiv_2305_08998.burgersNonlinearSymbol`,
  `Papers.arxiv_2305_08998.burgers_nonlinear_flux_identity`,
  `Papers.arxiv_2305_08998.burgers_pde_iff_spectral_ode`,
  `Papers.arxiv_2305_08998.burgers_mass_conserved`,
  `Papers.arxiv_2305_08998.burgers_energy_dissipation`,
  `Papers.arxiv_2305_08998.burgersGaussianInit`,
  `Papers.arxiv_2305_08998.burgersGaussianInit_pos`,
  `Papers.arxiv_2305_08998.burgersGaussianInit_even`,
  `Papers.arxiv_2305_08998.burgersGaussianInit_le_one`.

## Source correspondence

* `main.tex` (Appendix A):
  * Section A.1 (`1D Advection-Diffusion Equation`, lines 510–539):
    `advDiffLinearSymbol`, `periodicDeriv1D`, `advectionDiffusion_pde_iff_spectral_ode`,
    `advectionDiffusion_modal_exact`, `advectionDiffusion_mode_norm_decay`,
    `advectionDiffusion_mass_conserved`, `advectionDiffusion_l2_energy_deriv`,
    `adPaperU`, `adPaperD`, `adPaperL`, `adPaperN`, `adPaperWidth`, `adPaperAmp`, `adPaperX0`,
    `topHatProfile`, `topHatProfile_integral`, `topHatProfile_boxFourierIntegral`.
  * Section A.2 (`1D Burgers' Equation`, lines 541–564):
    `burgersLinearSymbol`, `burgersNonlinearSymbol`, `burgers_nonlinear_flux_identity`,
    `burgers_pde_iff_spectral_ode`, `burgers_mass_conserved`, `burgers_energy_dissipation`,
    `burgersPaperNu`, `burgersPaperL`, `burgersPaperN`, `burgersGaussianInit`,
    `burgersGaussianInit_pos`, `burgersGaussianInit_even`, `burgersGaussianInit_le_one`.

## Formalization Notes

None for Appendix A (for the general Fourier normalization convention used throughout the paper,
see `Papers/arxiv_2305_08998/SpectralDuhamel.lean` and `README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory Topology
open scoped ContDiff

namespace Papers.arxiv_2305_08998

/-! ### 1. 1D Periodic Differential Calculus and Box Fourier Helpers -/

section Periodic1DHelpers

/-- Spatial derivative of a 1D field `η : (Fin 1 → ℝ) → ℝ` along the single coordinate. -/
@[expose] noncomputable def periodicDeriv1D (η : (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ) : ℝ :=
  deriv (fun y ↦ η (fun _ ↦ y)) (x 0)

/-- Definitional formula for `periodicDeriv1D`. -/
theorem periodicDeriv1D_def (η : (Fin 1 → ℝ) → ℝ) :
    periodicDeriv1D η = fun x ↦ deriv (fun y ↦ η (fun _ ↦ y)) (x 0) :=
  rfl

/-- Evaluation formula for `periodicDeriv1D`. -/
@[simp, grind =]
theorem periodicDeriv1D_apply (η : (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ) :
    periodicDeriv1D η x = deriv (fun y ↦ η (fun _ ↦ y)) (x 0) :=
  rfl

private theorem periodicDeriv1D_eq_fderiv {f : (Fin 1 → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (x : Fin 1 → ℝ) :
    periodicDeriv1D f x = fderiv ℝ f x (Pi.single 0 1) := by
  have hγ : HasDerivAt (fun y : ℝ ↦ (fun _ : Fin 1 ↦ y)) (Pi.single 0 1) (x 0) := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    exact hasDerivAt_id (x 0)
  have hx : (fun _ : Fin 1 ↦ x 0) = x := by ext i; fin_cases i; rfl
  have hf' : HasFDerivAt f (fderiv ℝ f x) (fun _ : Fin 1 ↦ x 0) := by
    rw [hx]; exact (hf.differentiable one_ne_zero x).hasFDerivAt
  simpa [periodicDeriv1D_apply, Function.comp_def] using (hf'.comp_hasDerivAt (x 0) hγ).deriv

private theorem contDiff_periodicDeriv1D {k : ℕ} {f : (Fin 1 → ℝ) → ℝ}
    (hf : ContDiff ℝ (k + 1 : ℕ) f) : ContDiff ℝ k (periodicDeriv1D f) := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
  have hfn : periodicDeriv1D f = fun x ↦ fderiv ℝ f x (Pi.single 0 1) :=
    funext (periodicDeriv1D_eq_fderiv h1)
  rw [hfn]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1)).contDiff.comp
    (hf.fderiv_right (m := k) (by exact_mod_cast le_rfl))

private theorem periodic_periodicDeriv1D (L : ℝ) {f : (Fin 1 → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hper : ∀ x (n : Fin 1 → ℤ), f (fun i ↦ x i + (n i : ℝ) * L) = f x) :
    ∀ x (n : Fin 1 → ℤ), periodicDeriv1D f (fun i ↦ x i + (n i : ℝ) * L) = periodicDeriv1D f x := by
  intro x n
  rw [periodicDeriv1D_eq_fderiv hf, periodicDeriv1D_eq_fderiv hf]
  let shift : Fin 1 → ℝ := fun i ↦ (n i : ℝ) * L
  have hdiff := (hf.differentiable one_ne_zero (x + shift)).hasFDerivAt
  have hd0 := hdiff.comp x ((hasFDerivAt_id x).add_const shift)
  rw [ContinuousLinearMap.comp_id] at hd0
  have hfun : (f ∘ fun y ↦ id y + shift) = f := funext fun y ↦ hper y n
  rw [hfun] at hd0
  exact DFunLike.congr_fun
    (hd0.fderiv.symm.trans (hf.differentiable one_ne_zero x).hasFDerivAt.fderiv) (Pi.single 0 1)

private theorem boxFourierIntegral_periodicDeriv1D {L : ℝ} (hL : 0 < L) {f : (Fin 1 → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hper : ∀ x (n : Fin 1 → ℤ), f (fun i ↦ x i + (n i : ℝ) * L) = f x) (m : Fin 1 → ℤ) :
    boxFourierIntegral L (periodicDeriv1D f) m =
      Complex.I * (PeriodicBox.freq (fun _ ↦ L) m 0 : ℂ) * boxFourierIntegral L f m := by
  have hfn : periodicDeriv1D f = fun x ↦ fderiv ℝ f x (Pi.single 0 1) :=
    funext (periodicDeriv1D_eq_fderiv hf)
  rw [hfn]; exact boxFourierIntegral_partialDeriv hL hf hper 0 m

private theorem boxFourierIntegral_periodicDeriv1D_two {L : ℝ} (hL : 0 < L) {f : (Fin 1 → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hper : ∀ x (n : Fin 1 → ℤ), f (fun i ↦ x i + (n i : ℝ) * L) = f x) (m : Fin 1 → ℤ) :
    boxFourierIntegral L (periodicDeriv1D (periodicDeriv1D f)) m =
      -((PeriodicBox.freq (fun _ ↦ L) m 0 : ℂ) ^ 2) * boxFourierIntegral L f m := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf1 : ContDiff ℝ 1 (periodicDeriv1D f) := contDiff_periodicDeriv1D (k := 1) hf
  rw [boxFourierIntegral_periodicDeriv1D hL hf1 (periodic_periodicDeriv1D L h1 hper) m,
    boxFourierIntegral_periodicDeriv1D hL h1 hper m]
  ring_nf; rw [Complex.I_sq]; ring

private theorem integrableOn_boxDomain1D_of_continuous {E : Type*} [NormedAddCommGroup E]
    (L : ℝ) {f : (Fin 1 → ℝ) → E} (hf : Continuous f) :
    IntegrableOn f (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume := by
  by_cases hL : 0 < L
  · let K : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 L
    have hsub : PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L) ⊆ K := fun x hx j _ ↦
      Set.Ioo_subset_Icc_self (PeriodicBox.mem_boxDomain.1 hx j)
    exact (hf.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set hsub
  · have hempty : PeriodicBox.boxDomain (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ L) = ∅ := by
      ext x
      simp only [PeriodicBox.mem_boxDomain, Set.mem_empty_iff_false, iff_false, not_forall, not_and]
      exact ⟨0, fun h0 ↦ by linarith⟩
    rw [hempty]; exact integrableOn_empty

private theorem hasDerivAt_boxFourierIntegral_spaceTime {L : ℝ} (hL : 0 < L)
    {η : (Fin 1 → ℝ) → ℝ → ℝ} (hη : ContDiff ℝ ∞ (Function.uncurry η))
    (t₀ : ℝ) (m : Fin 1 → ℤ) :
    HasDerivAt (fun t ↦ boxFourierIntegral L (fun x ↦ η x t) m)
      (boxFourierIntegral L (fun x ↦ deriv (fun τ ↦ η x τ) t₀) m) t₀ := by
  let D : Set (Fin 1 → ℝ) := PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)
  let μ : Measure (Fin 1 → ℝ) := volume.restrict D
  have : IsFiniteMeasure μ := PeriodicBox.isFiniteMeasure_boxDomain (fun _ ↦ hL)
  let F : ℝ → (Fin 1 → ℝ) → ℂ := fun t x ↦
    Complex.ofRealCLM (η x t) * starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x)
  let F' : ℝ → (Fin 1 → ℝ) → ℂ := fun t x ↦
    Complex.ofRealCLM (deriv (fun τ ↦ η x τ) t) *
      starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x)
  have hη1 : ContDiff ℝ 1 (Function.uncurry η) := hη.of_le (by simp)
  have hderiv_eq (t : ℝ) (x : Fin 1 → ℝ) :
      HasDerivAt (fun τ ↦ η x τ) (fderiv ℝ (Function.uncurry η) (x, t) (0, 1)) t :=
    (hη1.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hdt_val (t : ℝ) (x : Fin 1 → ℝ) :
      deriv (fun τ ↦ η x τ) t = fderiv ℝ (Function.uncurry η) (x, t) (0, 1) :=
    (hderiv_eq t x).deriv
  have hcont_dt : Continuous fun p : (Fin 1 → ℝ) × ℝ ↦ deriv (fun τ ↦ η p.1 τ) p.2 := by
    simp_rw [hdt_val]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : Fin 1 → ℝ), (1 : ℝ))).continuous.comp
      (hη1.continuous_fderiv one_ne_zero)
  let K : Set ((Fin 1 → ℝ) × ℝ) :=
    (Set.univ.pi fun _ ↦ Set.Icc 0 L) ×ˢ Set.Icc (t₀ - 1) (t₀ + 1)
  have hK_compact : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, t₀), fun _ _ ↦ ⟨le_rfl, hL.le⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨p₀, _, hp₀⟩ := hK_compact.exists_isMaxOn hK_ne hcont_dt.norm.continuousOn
  let M : ℝ := ‖deriv (fun τ ↦ η p₀.1 τ) p₀.2‖
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) μ :=
    Eventually.of_forall fun t ↦
      ((Complex.continuous_ofReal.comp (hη1.continuous.comp
        (continuous_id.prodMk (continuous_const (y := t))))).mul
        (Complex.continuous_conj.comp (PeriodicBox.continuous_boxChar _ _ m))).aestronglyMeasurable
  have hF_int : Integrable (F t₀) μ :=
    integrableOn_boxDomain1D_of_continuous L
      ((Complex.continuous_ofReal.comp (hη1.continuous.comp
        (continuous_id.prodMk (continuous_const (y := t₀))))).mul
        (Complex.continuous_conj.comp (PeriodicBox.continuous_boxChar _ _ m)))
  have hF'_cont : Continuous (F' t₀) :=
    (Complex.continuous_ofReal.comp
      (hcont_dt.comp (continuous_id.prodMk (continuous_const (y := t₀))))).mul
      (Complex.continuous_conj.comp (PeriodicBox.continuous_boxChar _ _ m))
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ 1, ‖F' t x‖ ≤ M := by
    filter_upwards [ae_restrict_mem (PeriodicBox.measurableSet_boxDomain _ _)] with x hx t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have hnorm : ‖F' t x‖ = ‖deriv (fun τ ↦ η x τ) t‖ := by
      dsimp only [F']
      rw [norm_mul, Complex.norm_conj, PeriodicBox.norm_boxChar, mul_one]
      exact Complex.norm_real _
    rw [hnorm]
    exact hp₀ (a := (x, t)) ⟨fun j _ ↦ ⟨(PeriodicBox.mem_boxDomain.1 hx j).1.le,
      (PeriodicBox.mem_boxDomain.1 hx j).2.le⟩, ⟨by linarith, by linarith⟩⟩
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ 1, HasDerivAt (F · x) (F' t x) t :=
    Eventually.of_forall fun x t _ ↦
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        ((hderiv_eq t x).congr_deriv (hdt_val t x).symm)).mul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ one_pos)
    hF_meas hF_int hF'_cont.aestronglyMeasurable h_bound (integrable_const M) h_diff).2

private theorem boxFourierIntegral_eq_zero_imp {L : ℝ} (hL : 0 < L) {g : (Fin 1 → ℝ) → ℝ}
    (hg : ContDiff ℝ 1 g)
    (hper : ∀ x (n : Fin 1 → ℤ), g (fun i ↦ x i + (n i : ℝ) * L) = g x)
    (hzero : ∀ m : Fin 1 → ℤ, boxFourierIntegral L g m = 0) (x : Fin 1 → ℝ) :
    g x = 0 := by
  let gc : (Fin 1 → ℝ) → ℂ := fun y ↦ (g y : ℂ)
  have hgc : ContDiff ℝ 1 gc := Complex.ofRealCLM.contDiff.comp hg
  have hperc : ∀ y (n : Fin 1 → ℤ), gc (fun i ↦ y i + (n i : ℝ) * (L - 0)) = gc y := fun y n ↦ by
    simp only [sub_zero]; exact congrArg Complex.ofReal (hper y n)
  have hab : ∀ j : Fin 1, (0 : ℝ) < (fun _ : Fin 1 ↦ L) j := fun _ ↦ hL
  have hm : ((1 : ℕ) : ℝ) / 2 < (1 : ℕ) := by norm_num
  let u := PeriodicBox.ofContDiffPeriodic (fun _ ↦ 0) (fun _ ↦ L) hab 1 hgc hperc
  have hu0 : u = 0 := by
    ext k
    have hk := hzero k
    have ha0 : (0 : Fin 1 → ℝ) = fun _ ↦ 0 := rfl
    rw [boxFourierIntegral_eq_boxVol_mul_boxFourierCoeff hL g k, ha0] at hk
    rw [mul_eq_zero] at hk
    have hcoeff : PeriodicBox.boxFourierCoeff (fun _ ↦ 0) (fun _ ↦ L) gc k = 0 :=
      hk.resolve_left (pow_ne_zero 1 (Complex.ofReal_ne_zero.2 hL.ne'))
    dsimp only [u]
    exact (PeriodicBox.ofContDiffPeriodic_coeff (fun _ ↦ 0) (fun _ ↦ L) hab 1 hgc hperc k).trans
      hcoeff
  have heval := PeriodicBox.eval_ofContDiffPeriodic (fun _ ↦ 0) (fun _ ↦ L) hab hm hgc hperc x
  change PeriodicBox.eval (fun _ ↦ 0) (fun _ ↦ L) u x = gc x at heval
  rw [hu0] at heval
  simp [PeriodicBox.eval_def] at heval
  exact Complex.ofReal_eq_zero.1 heval.symm

private theorem contDiff_timeDeriv_of_smooth {η : (Fin 1 → ℝ) → ℝ → ℝ}
    (hη : ContDiff ℝ ∞ (Function.uncurry η)) (t : ℝ) :
    ContDiff ℝ 1 (fun x : Fin 1 → ℝ ↦ deriv (fun τ ↦ η x τ) t) := by
  have hη2 : ContDiff ℝ 2 (Function.uncurry η) := hη.of_le (by simp)
  have hfn : (fun x : Fin 1 → ℝ ↦ deriv (fun τ ↦ η x τ) t) =
      fun x ↦ fderiv ℝ (Function.uncurry η) (x, t) (0, 1) := funext fun x ↦
    ((hη2.differentiable (by norm_num) (x, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv
  rw [hfn]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : Fin 1 → ℝ), (1 : ℝ))).contDiff.comp
    ((hη2.fderiv_right (m := 1) (by norm_num)).comp (contDiff_id.prodMk contDiff_const))

private theorem contDiff_space_of_smooth {η : (Fin 1 → ℝ) → ℝ → ℝ}
    (hη : ContDiff ℝ ∞ (Function.uncurry η)) (t : ℝ) {k : ℕ} :
    ContDiff ℝ k (fun x : Fin 1 → ℝ ↦ η x t) :=
  (hη.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem contDiff_space1D_of_smooth {η : (Fin 1 → ℝ) → ℝ → ℝ}
    (hη : ContDiff ℝ ∞ (Function.uncurry η)) (t : ℝ) {k : ℕ} :
    ContDiff ℝ k (fun y : ℝ ↦ η (fun _ ↦ y) t) :=
  (contDiff_space_of_smooth hη t (k := k)).comp (contDiff_pi.2 fun _ ↦ contDiff_id)

private theorem contDiff_one_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hfn : deriv f = fun x ↦ fderiv ℝ f x 1 := funext fun x ↦ by
    have hd :=
      DFunLike.congr_fun ((h1.differentiable one_ne_zero x).hasDerivAt.hasFDerivAt.fderiv) 1
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hd.symm
  rw [hfn]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))

private theorem hasDerivAt_intervalIntegral_spaceTime {L : ℝ} (hL : 0 < L)
    {Φ : ℝ → ℝ → ℝ} (hΦ : ContDiff ℝ 1 (Function.uncurry Φ)) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..L, Φ x t)
      (∫ x in (0 : ℝ)..L, deriv (fun τ ↦ Φ x τ) t₀) t₀ := by
  simp_rw [intervalIntegral.integral_of_le hL.le]
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hderiv_eq (t x : ℝ) :
      HasDerivAt (fun τ ↦ Φ x τ) (fderiv ℝ (Function.uncurry Φ) (x, t) (0, 1)) t :=
    (hΦ.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hdt_val (t x : ℝ) :
      deriv (fun τ ↦ Φ x τ) t = fderiv ℝ (Function.uncurry Φ) (x, t) (0, 1) :=
    (hderiv_eq t x).deriv
  have hcont_dt : Continuous fun p : ℝ × ℝ ↦ deriv (fun τ ↦ Φ p.1 τ) p.2 := by
    simp_rw [hdt_val]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
      (hΦ.continuous_fderiv one_ne_zero)
  let K : Set (ℝ × ℝ) := Set.Icc 0 L ×ˢ Set.Icc (t₀ - 1) (t₀ + 1)
  have hK_ne : K.Nonempty := ⟨(0, t₀), ⟨le_rfl, hL.le⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne
    hcont_dt.norm.continuousOn
  let M : ℝ := ‖deriv (fun τ ↦ Φ p₀.1 τ) p₀.2‖
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun x ↦ Φ x t) μ :=
    Eventually.of_forall fun t ↦
      (hΦ.continuous.comp (continuous_id.prodMk (continuous_const (y := t)))).aestronglyMeasurable
  have hF_int : Integrable (fun x ↦ Φ x t₀) μ :=
    (hΦ.continuous.comp (continuous_id.prodMk (continuous_const (y := t₀)))).integrableOn_Ioc
  have hF'_cont : Continuous fun x : ℝ ↦ deriv (fun τ ↦ Φ x τ) t₀ :=
    hcont_dt.comp (continuous_id.prodMk (continuous_const (y := t₀)))
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ 1, ‖deriv (fun τ ↦ Φ x τ) t‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact hp₀ (a := (x, t)) ⟨Set.Ioc_subset_Icc_self hx, ⟨by linarith, by linarith⟩⟩
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun τ ↦ Φ x τ) (deriv (fun τ ↦ Φ x τ) t) t :=
    Eventually.of_forall fun x t _ ↦ (hderiv_eq t x).congr_deriv (hdt_val t x).symm
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ one_pos)
    hF_meas hF_int hF'_cont.aestronglyMeasurable h_bound (integrable_const M) h_diff).2

private theorem intervalIntegral_deriv_eq_zero_of_periodic {L : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : f L = f 0) :
    ∫ x in (0 : ℝ)..L, deriv f x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (hf.differentiable one_ne_zero x).hasDerivAt)
    ((hf.continuous_deriv (by norm_num)).intervalIntegrable 0 L), hper, sub_self]

private theorem intervalIntegral_mul_deriv_eq_zero_of_periodic {L : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : f L = f 0) :
    ∫ x in (0 : ℝ)..L, f x * deriv f x = 0 := by
  have hfun : (fun x ↦ f x * deriv f x) = fun x ↦ (1 / 2 : ℝ) * deriv (fun y ↦ f y ^ 2) x := by
    ext x
    have hd : HasDerivAt (fun y ↦ f y ^ 2) (2 * f x ^ (2 - 1) * deriv f x) x :=
      (hf.differentiable one_ne_zero x).hasDerivAt.pow 2
    rw [hd.deriv]; ring
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral_deriv_eq_zero_of_periodic (hf.pow 2) (by simp [hper]), mul_zero]

private theorem intervalIntegral_sq_mul_deriv_eq_zero_of_periodic {L : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : f L = f 0) :
    ∫ x in (0 : ℝ)..L, f x ^ 2 * deriv f x = 0 := by
  have hfun : (fun x ↦ f x ^ 2 * deriv f x) =
      fun x ↦ (1 / 3 : ℝ) * deriv (fun y ↦ f y ^ 3) x := by
    ext x
    have hd : HasDerivAt (fun y ↦ f y ^ 3) (3 * f x ^ (3 - 1) * deriv f x) x :=
      (hf.differentiable one_ne_zero x).hasDerivAt.pow 3
    rw [hd.deriv]; ring
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral_deriv_eq_zero_of_periodic (hf.pow 3) (by simp [hper]), mul_zero]

private theorem intervalIntegral_mul_second_deriv_eq_neg_sq_of_periodic {L : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hper0 : f L = f 0) (hper1 : deriv f L = deriv f 0) :
    ∫ x in (0 : ℝ)..L, f x * deriv (deriv f) x = -∫ x in (0 : ℝ)..L, deriv f x ^ 2 := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv f) := contDiff_one_deriv hf
  have hprod : ∀ x ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun y ↦ f y * deriv f y) (deriv f x ^ 2 + f x * deriv (deriv f) x) x :=
    fun x _ ↦ ((h1.differentiable one_ne_zero x).hasDerivAt.mul
      (hd1.differentiable one_ne_zero x).hasDerivAt).congr_deriv (by ring)
  have hint1 : IntervalIntegrable (fun x ↦ deriv f x ^ 2) volume 0 L :=
    ((h1.continuous_deriv (by norm_num)).pow 2).intervalIntegrable 0 L
  have hint2 : IntervalIntegrable (fun x ↦ f x * deriv (deriv f) x) volume 0 L :=
    (h1.continuous.mul (hd1.continuous_deriv (by norm_num))).intervalIntegrable 0 L
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.add hint2)
  rw [hper0, hper1, sub_self, intervalIntegral.integral_add hint1 hint2] at hftc
  linarith

private theorem hasDerivAt_periodic1D_mass_of_rhs {L : ℝ} (hL : 0 < L)
    {η : (Fin 1 → ℝ) → ℝ → ℝ} (hη : ContDiff ℝ ∞ (Function.uncurry η))
    (hper : ∀ t x (n : Fin 1 → ℤ), η (fun i ↦ x i + (n i : ℝ) * L) t = η x t)
    (t D_coeff : ℝ) (N_term : ℝ → ℝ)
    (hN_int : IntervalIntegrable N_term volume 0 L)
    (hN_zero : ∫ x in (0 : ℝ)..L, N_term x = 0)
    (hpde : ∀ x : Fin 1 → ℝ,
      deriv (fun τ ↦ η x τ) t =
        N_term (x 0) + D_coeff * periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t)) x) :
    HasDerivAt (fun τ ↦ ∫ x in (0 : ℝ)..L, η (fun _ ↦ x) τ) 0 t := by
  have hΦ : ContDiff ℝ 1 (Function.uncurry fun x τ ↦ η (fun _ ↦ x) τ) :=
    (hη.of_le (by simp)).comp ((contDiff_pi.2 fun _ ↦ contDiff_fst).prodMk contDiff_snd)
  have hd := hasDerivAt_intervalIntegral_spaceTime hL hΦ t
  let f : ℝ → ℝ := fun x ↦ η (fun _ ↦ x) t
  have hf2 : ContDiff ℝ 2 f := contDiff_space1D_of_smooth hη t
  have hd1 : ContDiff ℝ 1 (deriv f) := contDiff_one_deriv hf2
  have hper1 : deriv f L = deriv f 0 := by
    have hp := periodic_periodicDeriv1D L (contDiff_space_of_smooth hη t (k := 1)) (hper t)
      (fun _ ↦ 0) (fun _ ↦ 1)
    simpa [f, periodicDeriv1D_apply] using hp
  have hint2 : IntervalIntegrable (fun x ↦ D_coeff * deriv (deriv f) x) volume 0 L :=
    (continuous_const.mul (hd1.continuous_deriv (by norm_num))).intervalIntegrable 0 L
  have hcongr : (∫ x in (0 : ℝ)..L, deriv (fun τ ↦ η (fun _ ↦ x) τ) t) =
      ∫ x in (0 : ℝ)..L, (N_term x + D_coeff * deriv (deriv f) x) :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [hpde (fun _ ↦ x)]; rfl
  rw [hcongr, intervalIntegral.integral_add hN_int hint2,
    intervalIntegral.integral_const_mul, hN_zero,
    intervalIntegral_deriv_eq_zero_of_periodic hd1 hper1, mul_zero, add_zero] at hd
  exact hd

private theorem hasDerivAt_periodic1D_l2_half_of_rhs {L : ℝ} (hL : 0 < L)
    {η : (Fin 1 → ℝ) → ℝ → ℝ} (hη : ContDiff ℝ ∞ (Function.uncurry η))
    (hper : ∀ t x (n : Fin 1 → ℤ), η (fun i ↦ x i + (n i : ℝ) * L) t = η x t)
    (t D_coeff : ℝ) (hD : 0 ≤ D_coeff) (N_term : ℝ → ℝ)
    (hN_int : IntervalIntegrable (fun x ↦ η (fun _ ↦ x) t * N_term x) volume 0 L)
    (hN_zero : ∫ x in (0 : ℝ)..L, η (fun _ ↦ x) t * N_term x = 0)
    (hpde : ∀ x : Fin 1 → ℝ,
      deriv (fun τ ↦ η x τ) t =
        N_term (x 0) + D_coeff * periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t)) x) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, η (fun _ ↦ x) τ ^ 2)
        (-D_coeff * ∫ x in (0 : ℝ)..L, periodicDeriv1D (fun y ↦ η y t) (fun _ ↦ x) ^ 2) t ∧
      -D_coeff * ∫ x in (0 : ℝ)..L, periodicDeriv1D (fun y ↦ η y t) (fun _ ↦ x) ^ 2 ≤ 0 := by
  have hΦ0 : ContDiff ℝ 1 (Function.uncurry fun x τ ↦ η (fun _ ↦ x) τ) :=
    (hη.of_le (by simp)).comp ((contDiff_pi.2 fun _ ↦ contDiff_fst).prodMk contDiff_snd)
  have hΦ : ContDiff ℝ 1 (Function.uncurry fun x τ ↦ η (fun _ ↦ x) τ ^ 2) := hΦ0.pow 2
  have hd := (hasDerivAt_intervalIntegral_spaceTime hL hΦ t).const_mul (1 / 2 : ℝ)
  let f : ℝ → ℝ := fun x ↦ η (fun _ ↦ x) t
  have hf2 : ContDiff ℝ 2 f := contDiff_space1D_of_smooth hη t
  have hf1 : ContDiff ℝ 1 f := hf2.of_le (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv f) := contDiff_one_deriv hf2
  have hper0 : f L = f 0 := by simpa [f] using hper t (fun _ ↦ 0) (fun _ ↦ 1)
  have hper1 : deriv f L = deriv f 0 := by
    have hp := periodic_periodicDeriv1D L (contDiff_space_of_smooth hη t (k := 1)) (hper t)
      (fun _ ↦ 0) (fun _ ↦ 1)
    simpa [f, periodicDeriv1D_apply] using hp
  have hint2 : IntervalIntegrable (fun x ↦ D_coeff * (f x * deriv (deriv f) x)) volume 0 L :=
    (continuous_const.mul
      (hf1.continuous.mul (hd1.continuous_deriv (by norm_num)))).intervalIntegrable 0 L
  have hcongr :
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, deriv (fun τ ↦ η (fun _ ↦ x) τ ^ 2) t) =
        ∫ x in (0 : ℝ)..L,
          (η (fun _ ↦ x) t * N_term x + D_coeff * (f x * deriv (deriv f) x)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have ht1_raw := (hΦ0.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    have ht1 : HasDerivAt (fun τ ↦ η (fun _ ↦ x) τ) (deriv (fun τ ↦ η (fun _ ↦ x) τ) t) t :=
      ht1_raw.congr_deriv ht1_raw.deriv.symm
    have hsq : HasDerivAt (fun τ ↦ η (fun _ ↦ x) τ ^ 2)
        (2 * η (fun _ ↦ x) t ^ (2 - 1) * deriv (fun τ ↦ η (fun _ ↦ x) τ) t) t :=
      ht1.pow 2
    rw [hsq.deriv, hpde (fun _ ↦ x)]
    dsimp only [f, periodicDeriv1D_apply]; ring
  rw [hcongr, intervalIntegral.integral_add hN_int hint2,
    intervalIntegral.integral_const_mul, hN_zero,
    intervalIntegral_mul_second_deriv_eq_neg_sq_of_periodic hf2 hper0 hper1, zero_add] at hd
  have hval : D_coeff * -∫ x in (0 : ℝ)..L, deriv f x ^ 2 =
      -D_coeff * ∫ x in (0 : ℝ)..L, periodicDeriv1D (fun y ↦ η y t) (fun _ ↦ x) ^ 2 := by
    dsimp only [f, periodicDeriv1D_apply]; ring
  rw [hval] at hd
  refine ⟨hd, ?_⟩
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..L, periodicDeriv1D (fun y ↦ η y t) (fun _ ↦ x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le fun x _ ↦ sq_nonneg _
  nlinarith

end Periodic1DHelpers

/-! ### 2. 1D Advection–Diffusion Equation (Appendix A.1) -/

section AdvectionDiffusion

/-- Linear Fourier symbol `-(i u k + D k^2)` of the 1D advection–diffusion equation
`∂_t η = -u ∂_x η + D ∂_x^2 η`. -/
@[expose] def advDiffLinearSymbol (u D k : ℝ) : ℂ :=
  -((u * k : ℂ) * Complex.I + (D * k ^ 2 : ℂ))

/-- Definitional formula for `advDiffLinearSymbol`. -/
theorem advDiffLinearSymbol_def (u D k : ℝ) :
    advDiffLinearSymbol u D k = -((u * k : ℂ) * Complex.I + (D * k ^ 2 : ℂ)) :=
  rfl

/-- Evaluation formula for `advDiffLinearSymbol`. -/
@[simp, grind =]
theorem advDiffLinearSymbol_apply (u D k : ℝ) :
    advDiffLinearSymbol u D k = -((u * k : ℂ) * Complex.I + (D * k ^ 2 : ℂ)) :=
  rfl

/-- Two-way Fourier equivalence for the 1D advection–diffusion equation: a smooth `L`-periodic
field `η(x, t)` (`L > 0`) satisfies `∂_t η(x, t) = -u * ∂_x η(x, t) + D * ∂_x^2 η(x, t)` iff
every Fourier mode `m : Fin 1 → ℤ` satisfies
`d/dt \tilde{η}_m(t) = advDiffLinearSymbol u D k_m * \tilde{η}_m(t)`. -/
theorem advectionDiffusion_pde_iff_spectral_ode {L : ℝ} (hL : 0 < L) (u D : ℝ)
    {η : (Fin 1 → ℝ) → ℝ → ℝ} (hη : ContDiff ℝ ∞ (Function.uncurry η))
    (hper : ∀ t x (n : Fin 1 → ℤ), η (fun i ↦ x i + (n i : ℝ) * L) t = η x t) (t : ℝ) :
    (∀ x : Fin 1 → ℝ,
      deriv (fun τ ↦ η x τ) t =
        -u * periodicDeriv1D (fun y ↦ η y t) x +
          D * periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t)) x) ↔
    ∀ m : Fin 1 → ℤ,
      HasDerivAt (fun τ ↦ boxFourierIntegral L (fun x ↦ η x τ) m)
        (advDiffLinearSymbol u D (PeriodicBox.freq (fun _ ↦ L) m 0) *
          boxFourierIntegral L (fun x ↦ η x t) m) t := by
  have hη1 : ContDiff ℝ 1 (fun x ↦ η x t) := contDiff_space_of_smooth hη t
  have hη2 : ContDiff ℝ 2 (fun x ↦ η x t) := contDiff_space_of_smooth hη t
  have hη3 : ContDiff ℝ 3 (fun x ↦ η x t) := contDiff_space_of_smooth hη t
  have h_rhs_hat (m : Fin 1 → ℤ) :
      boxFourierIntegral L
          (fun x ↦ -u * periodicDeriv1D (fun y ↦ η y t) x +
            D * periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t)) x) m =
        advDiffLinearSymbol u D (PeriodicBox.freq (fun _ ↦ L) m 0) *
          boxFourierIntegral L (fun x ↦ η x t) m := by
    have hint1 : IntegrableOn (fun x ↦ -u * periodicDeriv1D (fun y ↦ η y t) x)
        (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
      integrableOn_boxDomain1D_of_continuous L
        (continuous_const.mul (contDiff_periodicDeriv1D (k := 0) hη1).continuous)
    have hint2 : IntegrableOn (fun x ↦ D * periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t)) x)
        (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
      integrableOn_boxDomain1D_of_continuous L
        (continuous_const.mul
          (contDiff_periodicDeriv1D (k := 0) (contDiff_periodicDeriv1D (k := 1) hη2)).continuous)
    have h1 : boxFourierIntegral L (fun x ↦ -u * periodicDeriv1D (fun y ↦ η y t) x) m =
        (-u : ℂ) * (Complex.I * (PeriodicBox.freq (fun _ ↦ L) m 0 : ℂ) *
          boxFourierIntegral L (fun x ↦ η x t) m) := by
      change boxFourierIntegral L ((-u) • periodicDeriv1D (fun y ↦ η y t)) m = _
      rw [boxFourierIntegral_smul, boxFourierIntegral_periodicDeriv1D hL hη1 (hper t) m]
      simp only [Complex.ofReal_neg]
    have h2 : boxFourierIntegral L
          (fun x ↦ D * periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t)) x) m =
        (D : ℂ) * (-((PeriodicBox.freq (fun _ ↦ L) m 0 : ℂ) ^ 2) *
          boxFourierIntegral L (fun x ↦ η x t) m) := by
      change boxFourierIntegral L (D • periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t))) m = _
      rw [boxFourierIntegral_smul, boxFourierIntegral_periodicDeriv1D_two hL hη2 (hper t) m]
    change boxFourierIntegral L
        ((fun x ↦ -u * periodicDeriv1D (fun y ↦ η y t) x) +
          fun x ↦ D * periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t)) x) m = _
    rw [boxFourierIntegral_add L hint1 hint2 m, h1, h2, advDiffLinearSymbol_apply]
    ring
  constructor
  · intro hpde m
    have hd := hasDerivAt_boxFourierIntegral_spaceTime hL hη t m
    have hfun : (fun x ↦ deriv (fun τ ↦ η x τ) t) =
        fun x ↦ -u * periodicDeriv1D (fun y ↦ η y t) x +
          D * periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t)) x := funext hpde
    rw [hfun, h_rhs_hat m] at hd
    exact hd
  · intro hmode x
    let R : (Fin 1 → ℝ) → ℝ := fun y ↦
      deriv (fun τ ↦ η y τ) t -
        (-u * periodicDeriv1D (fun z ↦ η z t) y +
          D * periodicDeriv1D (periodicDeriv1D (fun z ↦ η z t)) y)
    have hR_reg : ContDiff ℝ 1 R :=
      (contDiff_timeDeriv_of_smooth hη t).sub
        ((contDiff_const.mul (contDiff_periodicDeriv1D (k := 1) hη2)).add
          (contDiff_const.mul
            (contDiff_periodicDeriv1D (k := 1) (contDiff_periodicDeriv1D (k := 2) hη3))))
    have hR_per : ∀ y (n : Fin 1 → ℤ), R (fun i ↦ y i + (n i : ℝ) * L) = R y := fun y n ↦ by
      dsimp only [R]
      rw [show deriv (fun τ ↦ η (fun i ↦ y i + (n i : ℝ) * L) τ) t = deriv (fun τ ↦ η y τ) t from
          congrArg (fun g : ℝ → ℝ ↦ deriv g t) (funext fun τ ↦ hper τ y n),
        periodic_periodicDeriv1D L hη1 (hper t) y n,
        periodic_periodicDeriv1D L (contDiff_periodicDeriv1D (k := 1) hη2)
          (periodic_periodicDeriv1D L hη1 (hper t)) y n]
    have hR_hat : ∀ m : Fin 1 → ℤ, boxFourierIntegral L R m = 0 := fun m ↦ by
      have hd1 := hasDerivAt_boxFourierIntegral_spaceTime hL hη t m
      have hhat_eq : boxFourierIntegral L (fun y ↦ deriv (fun τ ↦ η y τ) t) m =
          boxFourierIntegral L
            (fun y ↦ -u * periodicDeriv1D (fun z ↦ η z t) y +
              D * periodicDeriv1D (periodicDeriv1D (fun z ↦ η z t)) y) m := by
        rw [hd1.unique (hmode m), h_rhs_hat m]
      have hR_eq : R = (fun y ↦ deriv (fun τ ↦ η y τ) t) +
          (-1 : ℝ) • fun y ↦ -u * periodicDeriv1D (fun z ↦ η z t) y +
            D * periodicDeriv1D (periodicDeriv1D (fun z ↦ η z t)) y := by
        ext y; simp [R, sub_eq_add_neg]
      have hint_dt : IntegrableOn (fun y ↦ deriv (fun τ ↦ η y τ) t)
          (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
        integrableOn_boxDomain1D_of_continuous L (contDiff_timeDeriv_of_smooth hη t).continuous
      have hint_rhs : IntegrableOn
          ((-1 : ℝ) • fun y ↦ -u * periodicDeriv1D (fun z ↦ η z t) y +
            D * periodicDeriv1D (periodicDeriv1D (fun z ↦ η z t)) y)
          (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
        integrableOn_boxDomain1D_of_continuous L
          (continuous_const.mul
            ((continuous_const.mul (contDiff_periodicDeriv1D (k := 0) hη1).continuous).add
              (continuous_const.mul
                (contDiff_periodicDeriv1D (k := 0)
                  (contDiff_periodicDeriv1D (k := 1) hη2)).continuous)))
      rw [hR_eq, boxFourierIntegral_add L hint_dt hint_rhs m, boxFourierIntegral_smul, hhat_eq]
      push_cast; ring
    exact sub_eq_zero.1 (boxFourierIntegral_eq_zero_imp hL hR_reg hR_per hR_hat x)

/-- Analytical modal solution of the 1D advection–diffusion equation: any solution `ηHat` of
`d/dt ηHat(t) = advDiffLinearSymbol u D k * ηHat(t)` satisfies
`ηHat(t) = ηHat(0) * Complex.exp (advDiffLinearSymbol u D k * t)`. -/
theorem advectionDiffusion_modal_exact (u D k : ℝ) {ηHat : ℝ → ℂ}
    (hsol : ∀ t : ℝ, HasDerivAt ηHat (advDiffLinearSymbol u D k * ηHat t) t) (t : ℝ) :
    ηHat t = ηHat 0 * Complex.exp (advDiffLinearSymbol u D k * (t : ℂ)) := by
  have hmod : IsModalODESolution (advDiffLinearSymbol u D k) 0 ηHat := fun s ↦ by
    simpa using hsol s
  rw [(pure_linear_modal_solution_iff (advDiffLinearSymbol u D k) ηHat).1 hmod t, mul_comm (t : ℂ)]

/-- Exponential modulus decay of advection–diffusion Fourier modes for `D ≥ 0` and `t ≥ 0`:
`‖ηHat(t)‖ = ‖ηHat(0)‖ * exp(-D * k^2 * t) ≤ ‖ηHat(0)‖`. -/
theorem advectionDiffusion_mode_norm_decay (u : ℝ) {D : ℝ} (hD : 0 ≤ D) (k : ℝ)
    {ηHat : ℝ → ℂ} (hsol : ∀ t : ℝ, HasDerivAt ηHat (advDiffLinearSymbol u D k * ηHat t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖ηHat t‖ = ‖ηHat 0‖ * Real.exp (-D * k ^ 2 * t) ∧ ‖ηHat t‖ ≤ ‖ηHat 0‖ := by
  rw [advectionDiffusion_modal_exact u D k hsol t, norm_mul, Complex.norm_exp]
  have hre : (advDiffLinearSymbol u D k * (t : ℂ)).re = -D * k ^ 2 * t := by
    simp only [advDiffLinearSymbol_apply, neg_mul, Complex.neg_re, Complex.add_re, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
    ring
  rw [hre]
  refine ⟨rfl, mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)⟩
  have hnonneg : 0 ≤ D * k ^ 2 * t := mul_nonneg (mul_nonneg hD (sq_nonneg k)) ht
  linarith

/-- Mass conservation for the 1D advection–diffusion equation on `(0, L)`:
`d/dt ∫_{x in 0..L} η(x, t) dx = 0`. -/
theorem advectionDiffusion_mass_conserved {L : ℝ} (hL : 0 < L) (u D : ℝ)
    {η : (Fin 1 → ℝ) → ℝ → ℝ} (hη : ContDiff ℝ ∞ (Function.uncurry η))
    (hper : ∀ t x (n : Fin 1 → ℤ), η (fun i ↦ x i + (n i : ℝ) * L) t = η x t)
    (hpde : ∀ t (x : Fin 1 → ℝ),
      deriv (fun τ ↦ η x τ) t =
        -u * periodicDeriv1D (fun y ↦ η y t) x +
          D * periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t)) x)
    (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ x in (0 : ℝ)..L, η (fun _ ↦ x) τ) 0 t := by
  let f : ℝ → ℝ := fun x ↦ η (fun _ ↦ x) t
  have hf1 : ContDiff ℝ 1 f := contDiff_space1D_of_smooth hη t
  have hper0 : f L = f 0 := by simpa [f] using hper t (fun _ ↦ 0) (fun _ ↦ 1)
  refine hasDerivAt_periodic1D_mass_of_rhs hL hη hper t D (fun x ↦ -u * deriv f x)
    ((continuous_const.mul (hf1.continuous_deriv (by norm_num))).intervalIntegrable 0 L) ?_
    (fun x ↦ hpde t x)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_deriv_eq_zero_of_periodic hf1 hper0, mul_zero]

/-- `L²` energy dissipation for the 1D advection–diffusion equation on `(0, L)`:
`d/dt ((1 / 2) * ∫_{x in 0..L} η(x, t)^2 dx) = -D * ∫_{x in 0..L} (∂_x η(x, t))^2 dx ≤ 0`
for `D ≥ 0`. -/
theorem advectionDiffusion_l2_energy_deriv {L : ℝ} (hL : 0 < L) (u : ℝ) {D : ℝ} (hD : 0 ≤ D)
    {η : (Fin 1 → ℝ) → ℝ → ℝ} (hη : ContDiff ℝ ∞ (Function.uncurry η))
    (hper : ∀ t x (n : Fin 1 → ℤ), η (fun i ↦ x i + (n i : ℝ) * L) t = η x t)
    (hpde : ∀ t (x : Fin 1 → ℝ),
      deriv (fun τ ↦ η x τ) t =
        -u * periodicDeriv1D (fun y ↦ η y t) x +
          D * periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t)) x)
    (t : ℝ) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, η (fun _ ↦ x) τ ^ 2)
        (-D * ∫ x in (0 : ℝ)..L, periodicDeriv1D (fun y ↦ η y t) (fun _ ↦ x) ^ 2) t ∧
      -D * ∫ x in (0 : ℝ)..L, periodicDeriv1D (fun y ↦ η y t) (fun _ ↦ x) ^ 2 ≤ 0 := by
  let f : ℝ → ℝ := fun x ↦ η (fun _ ↦ x) t
  have hf1 : ContDiff ℝ 1 f := contDiff_space1D_of_smooth hη t
  have hper0 : f L = f 0 := by simpa [f] using hper t (fun _ ↦ 0) (fun _ ↦ 1)
  refine hasDerivAt_periodic1D_l2_half_of_rhs hL hη hper t D hD (fun x ↦ -u * deriv f x)
    ((hf1.continuous.mul
      (continuous_const.mul (hf1.continuous_deriv (by norm_num)))).intervalIntegrable 0 L) ?_
    (fun x ↦ hpde t x)
  have hfun : (fun x ↦ η (fun _ ↦ x) t * (-u * deriv f x)) = fun x ↦ (-u) * (f x * deriv f x) := by
    ext x; dsimp only [f]; ring
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral_mul_deriv_eq_zero_of_periodic hf1 hper0, mul_zero]

/-- Advection velocity `u = 5` in Appendix A.1 (`main.tex` line 530). -/
def adPaperU : ℝ := 5

/-- Diffusion coefficient `D = 0.01 = 1 / 100` in Appendix A.1 (`main.tex` line 530). -/
noncomputable def adPaperD : ℝ := 1 / 100

/-- Spatial domain length `L = 2π` in Appendix A.1 (`main.tex` line 530). -/
noncomputable def adPaperL : ℝ := 2 * Real.pi

/-- Number of spatial grid points `N = 2^{12} = 4096` in Appendix A.1 (`main.tex` line 530). -/
def adPaperN : ℕ := 4096

/-- Top-hat width `l = 0.2 = 1 / 5` in Appendix A.1 (`main.tex` line 530). -/
noncomputable def adPaperWidth : ℝ := 1 / 5

/-- Top-hat amplitude `η₀ = 1` in Appendix A.1 (`main.tex` line 530). -/
def adPaperAmp : ℝ := 1

/-- Top-hat start position `x₀ = -π` in Appendix A.1 (`main.tex` line 530). -/
noncomputable def adPaperX0 : ℝ := -Real.pi

/-- Top-hat initial profile `η₀` on `[x₀, x₀ + l]` and `0` elsewhere (`main.tex` line 530). -/
@[expose] noncomputable def topHatProfile (x₀ l η₀ x : ℝ) : ℝ :=
  if x₀ ≤ x ∧ x ≤ x₀ + l then η₀ else 0

/-- Definitional formula for `topHatProfile`. -/
theorem topHatProfile_def (x₀ l η₀ : ℝ) :
    topHatProfile x₀ l η₀ = fun x ↦ if x₀ ≤ x ∧ x ≤ x₀ + l then η₀ else 0 :=
  rfl

/-- Evaluation formula for `topHatProfile`. -/
@[simp, grind =]
theorem topHatProfile_apply (x₀ l η₀ x : ℝ) :
    topHatProfile x₀ l η₀ x = if x₀ ≤ x ∧ x ≤ x₀ + l then η₀ else 0 :=
  rfl

/-- Integral of `topHatProfile x₀ l η₀` over `[x₀, x₀ + l]` for `0 ≤ l`. -/
theorem topHatProfile_integral {x₀ l : ℝ} (hl : 0 ≤ l) (η₀ : ℝ) :
    ∫ x in x₀..(x₀ + l), topHatProfile x₀ l η₀ x = η₀ * l := by
  have hcongr : (∫ x in x₀..(x₀ + l), topHatProfile x₀ l η₀ x) = ∫ _ in x₀..(x₀ + l), η₀ :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hx
      simp [topHatProfile_apply, hx.1, hx.2]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Explicit Fourier integral of `topHatProfile x₀ l η₀` on `(0, L)` (`0 ≤ x₀`, `0 ≤ l`,
`x₀ + l ≤ L`). -/
theorem topHatProfile_boxFourierIntegral {L x₀ l : ℝ} (hL : 0 < L) (hx0 : 0 ≤ x₀) (hl : 0 ≤ l)
    (hxb : x₀ + l ≤ L) (η₀ : ℝ) (m : Fin 1 → ℤ) :
    boxFourierIntegral L (fun x ↦ topHatProfile x₀ l η₀ (x 0)) m =
      if m 0 = 0 then (η₀ : ℂ) * (l : ℂ)
      else ((Complex.I * (η₀ : ℂ)) / (PeriodicBox.freq (fun _ ↦ L) m 0 : ℂ)) *
        (Complex.exp
            (-Complex.I * (PeriodicBox.freq (fun _ ↦ L) m 0 : ℂ) * ((x₀ + l : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * (PeriodicBox.freq (fun _ ↦ L) m 0 : ℂ) * (x₀ : ℂ))) := by
  let g : ℝ → ℂ := fun y ↦
    (topHatProfile x₀ l η₀ y : ℂ) *
      PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) (-m) (fun _ ↦ y)
  have hbox_eq : boxFourierIntegral L (fun x ↦ topHatProfile x₀ l η₀ (x 0)) m =
      ∫ y in (0 : ℝ)..L, g y := by
    rw [boxFourierIntegral_apply]
    let e : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
    have hem : MeasurePreserving e volume volume := (volume_preserving_funUnique (Fin 1) ℝ).symm
    have he_pre : e ⁻¹' PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L) = Set.Ioo 0 L := by
      ext y
      simp only [Set.mem_preimage, PeriodicBox.mem_boxDomain, Set.mem_Ioo]
      exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
    rw [← hem.setIntegral_preimage_emb e.measurableEmbedding _
      (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)), he_pre,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hL.le]
    rfl
  rw [hbox_eq]
  have hae0 : ∀ᵐ y ∂volume, y ≠ x₀ := by
    rw [ae_iff]; simp
  have hint_left : IntervalIntegrable g volume 0 x₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx0]
    refine (integrableOn_zero (μ := volume) (s := Set.Ioc 0 x₀)).congr_fun_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae0] with y hmem hy
    simp [g, topHatProfile_apply, not_le.2 (lt_of_le_of_ne hmem.2 hy)]
  have hint_mid : IntervalIntegrable g volume x₀ (x₀ + l) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hcont : Continuous fun y : ℝ ↦
        (η₀ : ℂ) * PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) (-m) (fun _ ↦ y) :=
      (continuous_const (y := (η₀ : ℂ))).mul
        ((PeriodicBox.continuous_boxChar (fun _ ↦ 0) (fun _ ↦ L) (-m)).comp
          (continuous_pi fun _ ↦ continuous_id))
    refine (hcont.integrableOn_Ioc).congr_fun (fun y hy ↦ ?_) measurableSet_Ioc
    simp [g, topHatProfile_apply, hy.1.le, hy.2]
  have hint_right : IntervalIntegrable g volume (x₀ + l) L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxb]
    refine (integrableOn_zero (μ := volume) (s := Set.Ioc (x₀ + l) L)).congr_fun (fun y hy ↦ ?_)
      measurableSet_Ioc
    simp [g, topHatProfile_apply, not_le.2 hy.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_left.trans hint_mid) hint_right,
    ← intervalIntegral.integral_add_adjacent_intervals hint_left hint_mid]
  have h1 : ∫ y in (0 : ℝ)..x₀, g y = 0 := by
    rw [intervalIntegral.integral_congr_ae ?_, intervalIntegral.integral_zero]
    filter_upwards [hae0] with y hy hmem
    rw [Set.uIoc_of_le hx0] at hmem
    simp [g, topHatProfile_apply, not_le.2 (lt_of_le_of_ne hmem.2 hy)]
  have h3 : ∫ y in (x₀ + l)..L, g y = 0 := by
    rw [intervalIntegral.integral_congr_ae ?_, intervalIntegral.integral_zero]
    filter_upwards with y hmem
    rw [Set.uIoc_of_le hxb] at hmem
    simp [g, topHatProfile_apply, not_le.2 hmem.1]
  rw [h1, h3, zero_add, add_zero]
  split_ifs with hm0
  · have hm_eq : m = 0 := by ext i; fin_cases i; exact hm0
    have hcongr : ∫ y in x₀..(x₀ + l), g y = ∫ _ in x₀..(x₀ + l), (η₀ : ℂ) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hy
        simp [g, topHatProfile_apply, hy.1, hy.2, hm_eq]
    rw [hcongr, intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring
  · let k : ℝ := PeriodicBox.freq (fun _ ↦ L) m 0
    have hk_ne : (k : ℂ) ≠ 0 := by
      dsimp only [k]; rw [PeriodicBox.freq_of_pos hL]
      exact Complex.ofReal_ne_zero.2
        (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
          (Int.cast_ne_zero.2 hm0)) hL.ne')
    let c : ℂ := -Complex.I * (k : ℂ)
    have hc_ne : c ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hk_ne
    let F : ℝ → ℂ := fun y ↦ ((η₀ : ℂ) / c) * Complex.exp ((y : ℂ) * c)
    have hF_deriv : ∀ y ∈ Set.uIcc x₀ (x₀ + l), HasDerivAt F (g y) y := fun y hy ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hy
      have hlin : HasDerivAt (fun z : ℝ ↦ (z : ℂ) * c) c y := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).mul_const c
      have hd := ((Complex.hasDerivAt_exp ((y : ℂ) * c)).scomp y hlin).const_mul ((η₀ : ℂ) / c)
      refine hd.congr_deriv ?_
      have hfreq : PeriodicBox.freq (fun _ ↦ L) (-m) 0 = -k := by
        simp only [k, PeriodicBox.freq_def, Pi.neg_apply, Int.cast_neg]
        ring
      have hgy : g y = (η₀ : ℂ) * Complex.exp ((y : ℂ) * c) := by
        simp only [g, topHatProfile_apply, hy.1, hy.2, and_self, ↓reduceIte,
          PeriodicBox.boxChar_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          hfreq, sub_zero, c]
        congr 2; push_cast; ring
      rw [hgy, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hc_ne]
    have hg_cont : ContinuousOn g (Set.uIcc x₀ (x₀ + l)) :=
      ContinuousOn.congr
        ((continuous_const (y := (η₀ : ℂ))).mul
          ((PeriodicBox.continuous_boxChar (fun _ ↦ 0) (fun _ ↦ L) (-m)).comp
            (continuous_pi fun _ ↦ continuous_id))).continuousOn fun y hy ↦ by
          rw [Set.uIcc_of_le (by linarith)] at hy
          simp [g, topHatProfile_apply, hy.1, hy.2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hg_cont.intervalIntegrable]
    dsimp only [F]
    have hcoeff : (η₀ : ℂ) / c = (Complex.I * (η₀ : ℂ)) / (k : ℂ) := by
      dsimp only [c]; rw [div_eq_div_iff hc_ne hk_ne]
      calc (η₀ : ℂ) * (k : ℂ) = -(Complex.I ^ 2) * (η₀ : ℂ) * (k : ℂ) := by
            rw [Complex.I_sq]; ring
        _ = Complex.I * (η₀ : ℂ) * (-Complex.I * (k : ℂ)) := by ring
    rw [← mul_sub, hcoeff]
    congr 2 <;> (dsimp only [c, k]; ring_nf)

end AdvectionDiffusion

/-! ### 3. 1D Viscous Burgers' Equation (Appendix A.2) -/

section BurgersEquation

/-- Linear viscous Fourier symbol `-ν k^2` of the 1D Burgers' equation
`∂_t η = -η ∂_x η + ν ∂_x^2 η` (`main.tex` line 550). -/
@[expose] def burgersLinearSymbol (ν k : ℝ) : ℂ :=
  -((ν * k ^ 2 : ℂ))

/-- Definitional formula for `burgersLinearSymbol`. -/
theorem burgersLinearSymbol_def (ν k : ℝ) :
    burgersLinearSymbol ν k = -((ν * k ^ 2 : ℂ)) :=
  rfl

/-- Evaluation formula for `burgersLinearSymbol`. -/
@[simp, grind =]
theorem burgersLinearSymbol_apply (ν k : ℝ) :
    burgersLinearSymbol ν k = -((ν * k ^ 2 : ℂ)) :=
  rfl

/-- Conservative nonlinear Fourier symbol `-(1 / 2) i k \mathcal{F}{η^2}_k` of the 1D Burgers'
equation (`main.tex` line 551). -/
@[expose] noncomputable def burgersNonlinearSymbol (k : ℝ) (F_sq : ℂ) : ℂ :=
  -((1 / 2 : ℂ) * Complex.I * (k : ℂ) * F_sq)

/-- Definitional formula for `burgersNonlinearSymbol`. -/
theorem burgersNonlinearSymbol_def (k : ℝ) (F_sq : ℂ) :
    burgersNonlinearSymbol k F_sq = -((1 / 2 : ℂ) * Complex.I * (k : ℂ) * F_sq) :=
  rfl

/-- Evaluation formula for `burgersNonlinearSymbol`. -/
@[simp, grind =]
theorem burgersNonlinearSymbol_apply (k : ℝ) (F_sq : ℂ) :
    burgersNonlinearSymbol k F_sq = -((1 / 2 : ℂ) * Complex.I * (k : ℂ) * F_sq) :=
  rfl

/-- Conservative nonlinear flux identity (`main.tex` line 548):
`f x * deriv f x = (1 / 2) * deriv (fun y ↦ f y ^ 2) x` for any differentiable 1D function `f`. -/
theorem burgers_nonlinear_flux_identity {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    f x * deriv f x = (1 / 2 : ℝ) * deriv (fun y ↦ f y ^ 2) x := by
  have hd : HasDerivAt (fun y ↦ f y ^ 2) (2 * f x ^ (2 - 1) * deriv f x) x :=
    hf.hasDerivAt.pow 2
  rw [hd.deriv]; ring

/-- Two-way Fourier equivalence for the 1D viscous Burgers' equation
(`\label{eq:burgers}`, line 545): a smooth `L`-periodic field `η(x, t)` (`L > 0`) satisfies
`∂_t η(x, t) = -η(x, t) * ∂_x η(x, t) + ν * ∂_x^2 η(x, t)` iff every Fourier mode `m : Fin 1 → ℤ`
satisfies `d/dt \tilde{η}_m(t) = burgersLinearSymbol ν k_m * \tilde{η}_m(t) +
burgersNonlinearSymbol k_m \mathcal{F}{η^2}_m`. -/
theorem burgers_pde_iff_spectral_ode {L : ℝ} (hL : 0 < L) (ν : ℝ)
    {η : (Fin 1 → ℝ) → ℝ → ℝ} (hη : ContDiff ℝ ∞ (Function.uncurry η))
    (hper : ∀ t x (n : Fin 1 → ℤ), η (fun i ↦ x i + (n i : ℝ) * L) t = η x t) (t : ℝ) :
    (∀ x : Fin 1 → ℝ,
      deriv (fun τ ↦ η x τ) t =
        -(η x t * periodicDeriv1D (fun y ↦ η y t) x) +
          ν * periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t)) x) ↔
    ∀ m : Fin 1 → ℤ,
      HasDerivAt (fun τ ↦ boxFourierIntegral L (fun x ↦ η x τ) m)
        (burgersLinearSymbol ν (PeriodicBox.freq (fun _ ↦ L) m 0) *
            boxFourierIntegral L (fun x ↦ η x t) m +
          burgersNonlinearSymbol (PeriodicBox.freq (fun _ ↦ L) m 0)
            (boxFourierIntegral L (fun x ↦ η x t ^ 2) m)) t := by
  have hη1 : ContDiff ℝ 1 (fun x ↦ η x t) := contDiff_space_of_smooth hη t
  have hη2 : ContDiff ℝ 2 (fun x ↦ η x t) := contDiff_space_of_smooth hη t
  have hη3 : ContDiff ℝ 3 (fun x ↦ η x t) := contDiff_space_of_smooth hη t
  have hsq1 : ContDiff ℝ 1 (fun x ↦ η x t ^ 2) := hη1.pow 2
  have hsq_per : ∀ x (n : Fin 1 → ℤ),
      (fun y ↦ η y t ^ 2) (fun i ↦ x i + (n i : ℝ) * L) = (fun y ↦ η y t ^ 2) x := fun x n ↦ by
    dsimp only; rw [hper t x n]
  have hflux (x : Fin 1 → ℝ) :
      -(η x t * periodicDeriv1D (fun y ↦ η y t) x) =
        -(1 / 2 : ℝ) * periodicDeriv1D (fun y ↦ η y t ^ 2) x := by
    have hf1 : DifferentiableAt ℝ (fun y : ℝ ↦ η (fun _ ↦ y) t) (x 0) :=
      ((contDiff_space1D_of_smooth hη t (k := 1)).differentiable one_ne_zero).differentiableAt
    have hx : (fun _ : Fin 1 ↦ x 0) = x := by ext i; fin_cases i; rfl
    have hid := burgers_nonlinear_flux_identity hf1
    rw [hx] at hid
    simp only [periodicDeriv1D_apply]
    linarith
  have h_rhs_hat (m : Fin 1 → ℤ) :
      boxFourierIntegral L
          (fun x ↦ -(η x t * periodicDeriv1D (fun y ↦ η y t) x) +
            ν * periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t)) x) m =
        burgersLinearSymbol ν (PeriodicBox.freq (fun _ ↦ L) m 0) *
            boxFourierIntegral L (fun x ↦ η x t) m +
          burgersNonlinearSymbol (PeriodicBox.freq (fun _ ↦ L) m 0)
            (boxFourierIntegral L (fun x ↦ η x t ^ 2) m) := by
    have hfun_nl : (fun x ↦ -(η x t * periodicDeriv1D (fun y ↦ η y t) x)) =
        (-(1 / 2 : ℝ)) • periodicDeriv1D (fun y ↦ η y t ^ 2) := funext hflux
    have hint1 : IntegrableOn (fun x ↦ -(η x t * periodicDeriv1D (fun y ↦ η y t) x))
        (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume := by
      rw [hfun_nl]
      exact integrableOn_boxDomain1D_of_continuous L
        (continuous_const.mul (contDiff_periodicDeriv1D (k := 0) hsq1).continuous)
    have hint2 : IntegrableOn (fun x ↦ ν * periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t)) x)
        (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
      integrableOn_boxDomain1D_of_continuous L
        (continuous_const.mul
          (contDiff_periodicDeriv1D (k := 0) (contDiff_periodicDeriv1D (k := 1) hη2)).continuous)
    have h1 : boxFourierIntegral L (fun x ↦ -(η x t * periodicDeriv1D (fun y ↦ η y t) x)) m =
        burgersNonlinearSymbol (PeriodicBox.freq (fun _ ↦ L) m 0)
          (boxFourierIntegral L (fun x ↦ η x t ^ 2) m) := by
      rw [hfun_nl, boxFourierIntegral_smul,
        boxFourierIntegral_periodicDeriv1D hL hsq1 hsq_per m, burgersNonlinearSymbol_apply]
      push_cast; ring
    have h2 : boxFourierIntegral L
          (fun x ↦ ν * periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t)) x) m =
        burgersLinearSymbol ν (PeriodicBox.freq (fun _ ↦ L) m 0) *
          boxFourierIntegral L (fun x ↦ η x t) m := by
      change boxFourierIntegral L (ν • periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t))) m = _
      rw [boxFourierIntegral_smul, boxFourierIntegral_periodicDeriv1D_two hL hη2 (hper t) m,
        burgersLinearSymbol_apply]
      ring
    change boxFourierIntegral L
        ((fun x ↦ -(η x t * periodicDeriv1D (fun y ↦ η y t) x)) +
          fun x ↦ ν * periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t)) x) m = _
    rw [boxFourierIntegral_add L hint1 hint2 m, h1, h2, add_comm]
  constructor
  · intro hpde m
    have hd := hasDerivAt_boxFourierIntegral_spaceTime hL hη t m
    have hfun : (fun x ↦ deriv (fun τ ↦ η x τ) t) =
        fun x ↦ -(η x t * periodicDeriv1D (fun y ↦ η y t) x) +
          ν * periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t)) x := funext hpde
    rw [hfun, h_rhs_hat m] at hd
    exact hd
  · intro hmode x
    let R : (Fin 1 → ℝ) → ℝ := fun y ↦
      deriv (fun τ ↦ η y τ) t -
        (-(η y t * periodicDeriv1D (fun z ↦ η z t) y) +
          ν * periodicDeriv1D (periodicDeriv1D (fun z ↦ η z t)) y)
    have hR_reg : ContDiff ℝ 1 R :=
      (contDiff_timeDeriv_of_smooth hη t).sub
        ((hη1.mul (contDiff_periodicDeriv1D (k := 1) hη2)).neg.add
          (contDiff_const.mul
            (contDiff_periodicDeriv1D (k := 1) (contDiff_periodicDeriv1D (k := 2) hη3))))
    have hR_per : ∀ y (n : Fin 1 → ℤ), R (fun i ↦ y i + (n i : ℝ) * L) = R y := fun y n ↦ by
      dsimp only [R]
      rw [show deriv (fun τ ↦ η (fun i ↦ y i + (n i : ℝ) * L) τ) t = deriv (fun τ ↦ η y τ) t from
          congrArg (fun g : ℝ → ℝ ↦ deriv g t) (funext fun τ ↦ hper τ y n),
        hper t y n, periodic_periodicDeriv1D L hη1 (hper t) y n,
        periodic_periodicDeriv1D L (contDiff_periodicDeriv1D (k := 1) hη2)
          (periodic_periodicDeriv1D L hη1 (hper t)) y n]
    have hR_hat : ∀ m : Fin 1 → ℤ, boxFourierIntegral L R m = 0 := fun m ↦ by
      have hd1 := hasDerivAt_boxFourierIntegral_spaceTime hL hη t m
      have hhat_eq : boxFourierIntegral L (fun y ↦ deriv (fun τ ↦ η y τ) t) m =
          boxFourierIntegral L
            (fun y ↦ -(η y t * periodicDeriv1D (fun z ↦ η z t) y) +
              ν * periodicDeriv1D (periodicDeriv1D (fun z ↦ η z t)) y) m := by
        rw [hd1.unique (hmode m), h_rhs_hat m]
      have hR_eq : R = (fun y ↦ deriv (fun τ ↦ η y τ) t) +
          (-1 : ℝ) • fun y ↦ -(η y t * periodicDeriv1D (fun z ↦ η z t) y) +
            ν * periodicDeriv1D (periodicDeriv1D (fun z ↦ η z t)) y := by
        ext y; simp [R, sub_eq_add_neg]
      have hint_dt : IntegrableOn (fun y ↦ deriv (fun τ ↦ η y τ) t)
          (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
        integrableOn_boxDomain1D_of_continuous L (contDiff_timeDeriv_of_smooth hη t).continuous
      have hint_rhs : IntegrableOn
          ((-1 : ℝ) • fun y ↦ -(η y t * periodicDeriv1D (fun z ↦ η z t) y) +
            ν * periodicDeriv1D (periodicDeriv1D (fun z ↦ η z t)) y)
          (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
        integrableOn_boxDomain1D_of_continuous L
          (continuous_const.mul
            ((hη1.continuous.mul (contDiff_periodicDeriv1D (k := 0) hη1).continuous).neg.add
              (continuous_const.mul
                (contDiff_periodicDeriv1D (k := 0)
                  (contDiff_periodicDeriv1D (k := 1) hη2)).continuous)))
      rw [hR_eq, boxFourierIntegral_add L hint_dt hint_rhs m, boxFourierIntegral_smul, hhat_eq]
      push_cast; ring
    exact sub_eq_zero.1 (boxFourierIntegral_eq_zero_imp hL hR_reg hR_per hR_hat x)

/-- Momentum/mass conservation for the 1D viscous Burgers' equation on `(0, L)`:
`d/dt ∫_{x in 0..L} η(x, t) dx = 0`. -/
theorem burgers_mass_conserved {L : ℝ} (hL : 0 < L) (ν : ℝ)
    {η : (Fin 1 → ℝ) → ℝ → ℝ} (hη : ContDiff ℝ ∞ (Function.uncurry η))
    (hper : ∀ t x (n : Fin 1 → ℤ), η (fun i ↦ x i + (n i : ℝ) * L) t = η x t)
    (hpde : ∀ t (x : Fin 1 → ℝ),
      deriv (fun τ ↦ η x τ) t =
        -(η x t * periodicDeriv1D (fun y ↦ η y t) x) +
          ν * periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t)) x)
    (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ x in (0 : ℝ)..L, η (fun _ ↦ x) τ) 0 t := by
  let f : ℝ → ℝ := fun x ↦ η (fun _ ↦ x) t
  have hf1 : ContDiff ℝ 1 f := contDiff_space1D_of_smooth hη t
  have hper0 : f L = f 0 := by simpa [f] using hper t (fun _ ↦ 0) (fun _ ↦ 1)
  refine hasDerivAt_periodic1D_mass_of_rhs hL hη hper t ν (fun x ↦ -(f x * deriv f x))
    ((hf1.continuous.mul (hf1.continuous_deriv (by norm_num))).neg.intervalIntegrable 0 L) ?_
    (fun x ↦ by
      have hx : (fun _ : Fin 1 ↦ x 0) = x := by ext i; fin_cases i; rfl
      simpa only [f, periodicDeriv1D_apply, hx] using hpde t x)
  rw [intervalIntegral.integral_neg,
    intervalIntegral_mul_deriv_eq_zero_of_periodic hf1 hper0, neg_zero]

/-- Viscous energy dissipation for the 1D Burgers' equation on `(0, L)`:
`d/dt ((1 / 2) * ∫_{x in 0..L} η(x, t)^2 dx) = -ν * ∫_{x in 0..L} (∂_x η(x, t))^2 dx ≤ 0`
for `ν ≥ 0` (using `∫_0^L η^2 ∂_x η dx = (1 / 3) (η(L)^3 - η(0)^3) = 0`). -/
theorem burgers_energy_dissipation {L : ℝ} (hL : 0 < L) {ν : ℝ} (hν : 0 ≤ ν)
    {η : (Fin 1 → ℝ) → ℝ → ℝ} (hη : ContDiff ℝ ∞ (Function.uncurry η))
    (hper : ∀ t x (n : Fin 1 → ℤ), η (fun i ↦ x i + (n i : ℝ) * L) t = η x t)
    (hpde : ∀ t (x : Fin 1 → ℝ),
      deriv (fun τ ↦ η x τ) t =
        -(η x t * periodicDeriv1D (fun y ↦ η y t) x) +
          ν * periodicDeriv1D (periodicDeriv1D (fun y ↦ η y t)) x)
    (t : ℝ) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, η (fun _ ↦ x) τ ^ 2)
        (-ν * ∫ x in (0 : ℝ)..L, periodicDeriv1D (fun y ↦ η y t) (fun _ ↦ x) ^ 2) t ∧
      -ν * ∫ x in (0 : ℝ)..L, periodicDeriv1D (fun y ↦ η y t) (fun _ ↦ x) ^ 2 ≤ 0 := by
  let f : ℝ → ℝ := fun x ↦ η (fun _ ↦ x) t
  have hf1 : ContDiff ℝ 1 f := contDiff_space1D_of_smooth hη t
  have hper0 : f L = f 0 := by simpa [f] using hper t (fun _ ↦ 0) (fun _ ↦ 1)
  refine hasDerivAt_periodic1D_l2_half_of_rhs hL hη hper t ν hν (fun x ↦ -(f x * deriv f x))
    ((hf1.continuous.mul
      (hf1.continuous.mul (hf1.continuous_deriv (by norm_num))).neg).intervalIntegrable 0 L) ?_
    (fun x ↦ by
      have hx : (fun _ : Fin 1 ↦ x 0) = x := by ext i; fin_cases i; rfl
      simpa only [f, periodicDeriv1D_apply, hx] using hpde t x)
  have hfun : (fun x ↦ η (fun _ ↦ x) t * -(f x * deriv f x)) = fun x ↦ -(f x ^ 2 * deriv f x) := by
    ext x; dsimp only [f]; ring
  rw [hfun, intervalIntegral.integral_neg,
    intervalIntegral_sq_mul_deriv_eq_zero_of_periodic hf1 hper0, neg_zero]

/-- Viscosity coefficient `ν = 0.001 = 1 / 1000` in Appendix A.2 (`main.tex` line 554). -/
noncomputable def burgersPaperNu : ℝ := 1 / 1000

/-- Spatial domain length `L = 2π` in Appendix A.2 (`main.tex` line 554). -/
noncomputable def burgersPaperL : ℝ := 2 * Real.pi

/-- Number of spatial grid points `N = 2^{12} = 4096` in Appendix A.2 (`main.tex` line 554). -/
def burgersPaperN : ℕ := 4096

/-- Gaussian initial profile `η₀(x) = exp(-10 (x / 2)^2)` in Appendix A.2 (`main.tex` line 554). -/
@[expose] noncomputable def burgersGaussianInit (x : ℝ) : ℝ :=
  Real.exp (-10 * (x / 2) ^ 2)

/-- Definitional formula for `burgersGaussianInit`. -/
theorem burgersGaussianInit_def :
    burgersGaussianInit = fun x ↦ Real.exp (-10 * (x / 2) ^ 2) :=
  rfl

/-- Evaluation formula for `burgersGaussianInit`. -/
@[simp, grind =]
theorem burgersGaussianInit_apply (x : ℝ) :
    burgersGaussianInit x = Real.exp (-10 * (x / 2) ^ 2) :=
  rfl

/-- Positivity of `burgersGaussianInit`. -/
theorem burgersGaussianInit_pos (x : ℝ) : 0 < burgersGaussianInit x :=
  Real.exp_pos _

/-- Even symmetry `burgersGaussianInit (-x) = burgersGaussianInit x`. -/
theorem burgersGaussianInit_even (x : ℝ) :
    burgersGaussianInit (-x) = burgersGaussianInit x := by
  simp only [burgersGaussianInit_apply]; ring_nf

/-- Global upper bound `burgersGaussianInit x ≤ 1`. -/
theorem burgersGaussianInit_le_one (x : ℝ) : burgersGaussianInit x ≤ 1 := by
  rw [burgersGaussianInit_apply, Real.exp_le_one_iff]
  have hsq : 0 ≤ (x / 2) ^ 2 := sq_nonneg _
  linarith

end BurgersEquation

end Papers.arxiv_2305_08998
