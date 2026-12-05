module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dianming Hou, Lili Ju, Zhonghua Qiao,
   "Energy-Dissipative Spectral Renormalization Exponential Integrator Method for Gradient Flow
   Problems", arXiv:2310.00824, https://arxiv.org/abs/2310.00824, DOI:
   https://doi.org/10.1137/23m158190x. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Embeddings
public import Papers.arxiv_2310_00824.PFCEnergy
public import Papers.arxiv_2310_00824.PeriodicScheme

/-!
# Fully Discrete Phase-Field Crystal TDSR-ETD Scheme, Erratum 4, and Picard Iteration

This module formalizes the fully discrete $(r + 1)$-th order Fourier spectral Time-Dependent
Spectral Renormalization Exponential Time Differencing (TDSR-ETD) scheme for the Phase-Field Crystal
(PFC) equation, the stationary consistency counterexample and $\theta = 0$ step non-existence
theorem for the $L^2$ dissipation quadrature printed at line 566 (**Erratum 4**), the sharp $H^{-1}$
Dirichlet-gradient repair preserving all constant equilibria, unconditional modified energy
dissipation, uniform $(R^n)^2$ coercivity bounds, exact discrete mass conservation, Algorithm 1
Picard decoupling with callback-free Step (i) scalar solvability ($\theta > 0$) and unique Step (ii)
mode solvability ($R_{m+1} \ne 0$), and genuinely spatially non-constant positive and negative
witnesses from Sections 2.1, 3.2, 4.1, and 4.2 of Dianming Hou, Lili Ju, and Zhonghua Qiao,
*Energy-Dissipative Spectral Renormalization Exponential Integrator Method for Gradient Flow
Problems* (`arXiv:2310.00824`, `ETD-TDSR.tex`).

## Main declarations

* **Spectral PFC nonlinearity, discrete chemical potential, and step predicates**:
  * `pfcSpectralNonlinL2`, `pfcSpectralNonlinL2_cosCoeff`, `pfcSpectralNonlinL2_sinCoeff`,
    `pfcSpectralNonlinL2_zero_mode`, `pfcSpectralNonlinL2_const`:
    spectral nonlinear forcing $\Pi_{FS}\mathcal{N}_p(\phi) =
    -\Delta \Pi_{FS}(\phi^3 - (s + \delta)\phi)$ built on `fourierBoxLift`.
  * `pfcDiscreteChemPotH1`, `pfcDiscreteChemPotH1_eq_of_mem_sobolev`, `pfcDiscreteChemPotH1_const`,
    `pfcDiscreteDissipation`, `pfcDiscreteDissipation_nonneg`, `pfcDiscreteDissipation_const`,
    `pfcModifiedEnergy`, `IsPFCTDSRETDStep`, `IsPFCTDSRETDStepL2Bug`.
* **Constant equilibrium preservation and Erratum 4 counterexamples**:
  * `isPFCTDSRETDStep_const_equilibrium`: exact preservation of every constant state $(1, c)$ under
    `IsPFCTDSRETDStep`.
  * `erratum4_pfc_l2_dissipation_stationary_counterexample`: stationary consistency failure of order
    $\tau_1 L^d c^2(\sigma^2 - \delta + c^2)^2 > 0$ for `IsPFCTDSRETDStepL2Bug` whenever
    $\delta < \sigma^2$ and $c \ne 0$.
  * `erratum4_pfc_l2_dissipation_no_solution`: complete non-existence of step solutions for
    `IsPFCTDSRETDStepL2Bug` from $(1, c)$ at $\theta = 0, N = 0, r = 0$.
* **Discrete energy dissipation, coercivity, mass conservation, Picard solvability, and witnesses**:
  * `pfc_energy_le_of_step_zero`, `pfc_modifiedEnergy_le_of_step`, `pfc_modifiedEnergy_antitone`,
    `pfc_bddAbove_energy_and_modified_of_steps`, `pfc_factor_sq_le_of_steps`,
    `pfc_periodicMean_eq_of_step`, `pfc_periodicMean_eq_initial_of_steps`,
    `pfc_integral_eq_of_step`, `pfc_integral_eq_initial_of_steps`.
  * `IsPFCTDSRETDStepPicard`, `isPFCTDSRETDStepPicard_self_iff`,
    `exists_nonneg_pfcPicardScalarStep_of_theta_pos`,
    `existsUnique_pfcPicardModeStep_of_ne_zero`, `exists_pfcPicardStep_of_theta_pos`.
  * `exists_isPFCTDSRETDStep_and_not_witness`, `exists_isPFCTDSRETDStepPicard_and_not_witness`.

## Source correspondence

* `ETD-TDSR.tex`:
  * Section 3.2 (`\label{PFC}`, lines 551--573):
    `pfcSpectralNonlinL2`, `pfcDiscreteChemPotH1`, `pfcDiscreteDissipation`, `pfcModifiedEnergy`,
    `IsPFCTDSRETDStep`, `IsPFCTDSRETDStepL2Bug`, `isPFCTDSRETDStep_const_equilibrium`,
    `erratum4_pfc_l2_dissipation_stationary_counterexample`,
    `erratum4_pfc_l2_dissipation_no_solution`, `pfc_energy_le_of_step_zero`,
    `pfc_modifiedEnergy_le_of_step`, `pfc_modifiedEnergy_antitone`,
    `pfc_bddAbove_energy_and_modified_of_steps`, `pfc_factor_sq_le_of_steps`,
    `pfc_periodicMean_eq_of_step`, `pfc_integral_eq_of_step`, `pfc_integral_eq_initial_of_steps`.
  * Section 2.1, Algorithm 1 (`\label{sol1}`, lines 295--312), Section 4.1,
    Example 4.3 (`\label{expl3}`, lines 690--706), and Section 4.2.3
    (`\label{adp}`, lines 820--867):
    `IsPFCTDSRETDStepPicard`, `isPFCTDSRETDStepPicard_self_iff`,
    `exists_nonneg_pfcPicardScalarStep_of_theta_pos`,
    `existsUnique_pfcPicardModeStep_of_ne_zero`, `exists_pfcPicardStep_of_theta_pos`,
    `exists_isPFCTDSRETDStep_and_not_witness`, `exists_isPFCTDSRETDStepPicard_and_not_witness`.

## Formalization Notes

* **Erratum 4 (`arXiv:2310.00824`, `ETD-TDSR.tex`, Section 3.2, line 566)**:
  1. In `\eqref{full-ds-pfc2}` (line 556), the discrete scalar energy balance discretizes the
     continuous $H^{-1}$ conserved energy law
     $\frac{d}{dt}(E_p[R\psi] + \theta R^2) = -\|\nabla \mu_p(R\psi)\|^2$ of `\eqref{PFC1}`
     (line 544; cf. `\eqref{PFC}`, line 531).
  2. Line 566 writes the quadrature functional with the MBE superscript $\mu_M$ and the $L^2$ norm
     squared $\sum_{j=-1}^{r-1} \beta^{(r, j)} \|\mu_p(R^{n-j}\psi_N^{n-j})\|^2$ (matching line 508
     of the $L^2$-flow MBE scheme) rather than the $H^{-1}$ Dirichlet gradient seminorm squared
     $\|\nabla \mu_p(R^{n-j}\psi_N^{n-j})\|^2$.
  3. On any nonzero spatially constant periodic state $\phi \equiv c \ne 0$ with $\delta < \sigma^2$
     (line 528), $\mu_p(c) = c(\sigma^2 - \delta + c^2) \ne 0$ while $\nabla \mu_p(c) = 0$, so
     $(R, \psi) \equiv (1, c)$ is an exact stationary equilibrium of `\eqref{PFC}` and
     `\eqref{PFC1}`, yet $\|\mu_p(c)\|_{L^2([0, L]^d)}^2 = L^d c^2 (\sigma^2 - \delta + c^2)^2 > 0$
     yields a nonzero quadrature value $\tau_1 L^d c^2 (\sigma^2 - \delta + c^2)^2 > 0$ in
     `\eqref{full-ds-pfc2}` (`erratum4_pfc_l2_dissipation_stationary_counterexample`) and admits no
     step solution $(R^{n+1}, \psi_N^{n+1})$ at $\theta = 0, N = 0, r = 0$
     (`erratum4_pfc_l2_dissipation_no_solution`).
  4. Replacing $\|\mu_p\|^2$ at line 566 by $\|\nabla \mu_p\|^2$ (`pfcDiscreteDissipation`,
     `IsPFCTDSRETDStep`) restores exact preservation of all spatially constant equilibria
     (`isPFCTDSRETDStep_const_equilibrium`), unconditional modified energy dissipation
     (`pfc_modifiedEnergy_le_of_step`), and exact discrete mass conservation
     (`pfc_integral_eq_initial_of_steps`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric NumericalAnalysis Set Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_00824

/-! ### 1. Spectral PFC Nonlinearity, Discrete Chemical Potential, and Step Predicates -/

section DiscretePFCDefinitions

/-- Spectral Phase-Field Crystal nonlinear forcing
$\Pi_{FS}\mathcal{N}_p(\phi) = -\Delta \Pi_{FS}\bigl(\phi^3 - (s + \delta)\phi\bigr) \in
L^2([0, L]^d)$ on $H^4_{\mathrm{per}}([0, L]^d)$ ($d \le 3$), defined via `fourierBoxLift`. -/
def pfcSpectralNonlinL2 (d : ℕ) (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)] (N : ℕ) (s δ : ℝ)
    (φ : PeriodicSobolev d L 4) : Lp ℝ 2 (periodicBoxMeasure d L) :=
  -PeriodicSobolev.toL2 (periodicLaplacianL d L 0
    (fourierBoxLift d L 2 N
      (periodicCubeL2 hd (PeriodicSobolev.toLower (by decide : 1 ≤ 4) φ) -
        (s + δ) • PeriodicSobolev.toL2 φ)))

/-- Definitional unfolding of `pfcSpectralNonlinL2`. -/
theorem pfcSpectralNonlinL2_def (d : ℕ) (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)] (N : ℕ) (s δ : ℝ)
    (φ : PeriodicSobolev d L 4) :
    pfcSpectralNonlinL2 d hd L N s δ φ =
      -PeriodicSobolev.toL2 (periodicLaplacianL d L 0
        (fourierBoxLift d L 2 N
          (periodicCubeL2 hd (PeriodicSobolev.toLower (by decide : 1 ≤ 4) φ) -
            (s + δ) • PeriodicSobolev.toL2 φ))) := by rfl

@[simp]
theorem pfcSpectralNonlinL2_cosCoeff {d : ℕ} (hd : d ≤ 3) {L : ℝ} [hL : Fact (0 < L)]
    {N : ℕ} (s δ : ℝ) (φ : PeriodicSobolev d L 4) (k : Fin d → ℤ) :
    torusCosCoeff (pfcSpectralNonlinL2 d hd L N s δ φ) k =
      if k ∈ fourierBoxModes d N then
        periodicFreqSq L k *
          torusCosCoeff (periodicCubeL2 hd (PeriodicSobolev.toLower (by decide : 1 ≤ 4) φ) -
            (s + δ) • PeriodicSobolev.toL2 φ) k
      else 0 := by
  rw [pfcSpectralNonlinL2_def, torusCosCoeff_neg_periodic hL.out, PeriodicSobolev.toL2_apply,
    torusCosCoeff_periodicLaplacianL, torusCosCoeff_fourierBoxLift]
  split_ifs <;> ring

@[simp]
theorem pfcSpectralNonlinL2_sinCoeff {d : ℕ} (hd : d ≤ 3) {L : ℝ} [hL : Fact (0 < L)]
    {N : ℕ} (s δ : ℝ) (φ : PeriodicSobolev d L 4) (k : Fin d → ℤ) :
    torusSinCoeff (pfcSpectralNonlinL2 d hd L N s δ φ) k =
      if k ∈ fourierBoxModes d N then
        periodicFreqSq L k *
          torusSinCoeff (periodicCubeL2 hd (PeriodicSobolev.toLower (by decide : 1 ≤ 4) φ) -
            (s + δ) • PeriodicSobolev.toL2 φ) k
      else 0 := by
  rw [pfcSpectralNonlinL2_def, torusSinCoeff_neg_periodic hL.out, PeriodicSobolev.toL2_apply,
    torusSinCoeff_periodicLaplacianL, torusSinCoeff_fourierBoxLift]
  split_ifs <;> ring

/-- Zero-wavevector cosine Fourier coefficient of `pfcSpectralNonlinL2` vanishes identically. -/
theorem pfcSpectralNonlinL2_zero_mode {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    {N : ℕ} (s δ : ℝ) (φ : PeriodicSobolev d L 4) :
    torusCosCoeff (pfcSpectralNonlinL2 d hd L N s δ φ) 0 = 0 := by
  rw [pfcSpectralNonlinL2_cosCoeff]; simp

@[simp, grind =]
theorem pfcSpectralNonlinL2_const {d : ℕ} (hd : d ≤ 3) {L : ℝ} [hL : Fact (0 < L)]
    {N : ℕ} (s δ c : ℝ) :
    pfcSpectralNonlinL2 d hd L N s δ (periodicConstSobolev d L 4 c) = 0 := by
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [pfcSpectralNonlinL2_cosCoeff, torusCosCoeff_zero_periodic hL.out,
      periodicConstSobolev_toLower, periodicCubeL2_const, torusCosCoeff_sub_periodic hL.out,
      torusCosCoeff_smul_periodic hL.out]
    simp only [PeriodicSobolev.toL2_apply, torusCosCoeff_periodicConstSobolev]
    by_cases hk : k = 0 <;> simp [hk]
  · rw [pfcSpectralNonlinL2_sinCoeff, torusSinCoeff_zero_periodic hL.out,
      periodicConstSobolev_toLower, periodicCubeL2_const, torusSinCoeff_sub_periodic hL.out,
      torusSinCoeff_smul_periodic hL.out]; simp

/-- Exact $H^1_{\mathrm{per}}([0, L]^d)$ representative of $\mu_p(\phi)$ on the cubic-product
wavevector box `fourierBoxModes d (3 * N)` via `fourierBoxLift`. -/
def pfcDiscreteChemPotH1 (d : ℕ) (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)] (N : ℕ) (σ δ : ℝ)
    (φ : PeriodicSobolev d L 4) : PeriodicSobolev d L 1 :=
  fourierBoxLift d L 1 (3 * N) (pfcChemicalPotentialL2 d hd L σ δ φ)

/-- Definitional unfolding of `pfcDiscreteChemPotH1`. -/
theorem pfcDiscreteChemPotH1_def (d : ℕ) (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)] (N : ℕ) (σ δ : ℝ)
    (φ : PeriodicSobolev d L 4) :
    pfcDiscreteChemPotH1 d hd L N σ δ φ =
      fourierBoxLift d L 1 (3 * N) (pfcChemicalPotentialL2 d hd L σ δ φ) := by rfl

/-- Exactness of `pfcDiscreteChemPotH1` on any $\mu \in H^1_{\mathrm{per}}([0, L]^d)$ representing
`pfcChemicalPotentialL2 d hd L σ δ φ` and supported in `fourierBoxModes d (3 * N)`. -/
theorem pfcDiscreteChemPotH1_eq_of_mem_sobolev {d : ℕ} (hd : d ≤ 3) {L : ℝ} [hL : Fact (0 < L)]
    {N : ℕ} {σ δ : ℝ} {φ : PeriodicSobolev d L 4} {μ : PeriodicSobolev d L 1}
    (hμ : PeriodicSobolev.toL2 μ = pfcChemicalPotentialL2 d hd L σ δ φ)
    (hsupp : fourierBoxProj d L 1 (3 * N) μ = μ) :
    pfcDiscreteChemPotH1 d hd L N σ δ φ = μ := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · have hk := congrArg (fun v : PeriodicSobolev d L 1 ↦ torusCosCoeff v.val k) hsupp
    rw [torusCosCoeff_fourierBoxProj] at hk
    rw [pfcDiscreteChemPotH1_def, torusCosCoeff_fourierBoxLift, ← hμ, PeriodicSobolev.toL2_apply,
      hk]
  · have hk := congrArg (fun v : PeriodicSobolev d L 1 ↦ torusSinCoeff v.val k) hsupp
    rw [torusSinCoeff_fourierBoxProj] at hk
    rw [pfcDiscreteChemPotH1_def, torusSinCoeff_fourierBoxLift, ← hμ, PeriodicSobolev.toL2_apply,
      hk]

@[simp, grind =]
theorem pfcDiscreteChemPotH1_const (d : ℕ) (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)] (N : ℕ)
    (σ δ c : ℝ) :
    pfcDiscreteChemPotH1 d hd L N σ δ (periodicConstSobolev d L 4 c) =
      periodicConstSobolev d L 1 (c * (σ ^ 2 - δ + c ^ 2)) :=
  pfcDiscreteChemPotH1_eq_of_mem_sobolev hd
    (by rw [pfcChemicalPotentialL2_const, PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply,
      periodicConstSobolev_def, periodicConstSobolev_def])
    (fourierBoxProj_periodicConstSobolev _)

/-- Discrete $H^{-1}$ PFC Dirichlet-gradient dissipation functional
$\|\nabla \mu_p(\phi)\|_{L^2([0, L]^d)}^2$ on $H^4_{\mathrm{per}}([0, L]^d)$ ($d \le 3$). -/
def pfcDiscreteDissipation (d : ℕ) (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)] (N : ℕ) (σ δ : ℝ)
    (φ : PeriodicSobolev d L 4) : ℝ :=
  pfcContinuousDissipation d L (pfcDiscreteChemPotH1 d hd L N σ δ φ)

/-- Definitional unfolding of `pfcDiscreteDissipation`. -/
theorem pfcDiscreteDissipation_def (d : ℕ) (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)] (N : ℕ) (σ δ : ℝ)
    (φ : PeriodicSobolev d L 4) :
    pfcDiscreteDissipation d hd L N σ δ φ =
      pfcContinuousDissipation d L (pfcDiscreteChemPotH1 d hd L N σ δ φ) := by rfl

/-- Nonnegativity $0 \le \mathrm{pfcDiscreteDissipation}$ for all $\phi \in
H^4_{\mathrm{per}}([0, L]^d)$. -/
theorem pfcDiscreteDissipation_nonneg (d : ℕ) (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)] (N : ℕ)
    (σ δ : ℝ) (φ : PeriodicSobolev d L 4) :
    0 ≤ pfcDiscreteDissipation d hd L N σ δ φ := pfcContinuousDissipation_nonneg d L _

@[simp, grind =]
theorem pfcDiscreteDissipation_const (d : ℕ) (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)] (N : ℕ)
    (σ δ c : ℝ) :
    pfcDiscreteDissipation d hd L N σ δ (periodicConstSobolev d L 4 c) = 0 := by
  rw [pfcDiscreteDissipation_def, pfcDiscreteChemPotH1_const, pfcContinuousDissipation_const]

/-- Modified discrete PFC energy $E_p[\phi] + \theta (R^2 - 1)$ on $H^4_{\mathrm{per}}([0, L]^d)$.
-/
def pfcModifiedEnergy (d : ℕ) (L σ δ θ R : ℝ) [Fact (0 < L)] (φ : PeriodicSobolev d L 4) : ℝ :=
  modifiedTDSREnergy
    (fun u : PeriodicSobolev d L 4 ↦ pfcFreeEnergy d L σ δ
      (PeriodicSobolev.toLower (by decide : 2 ≤ 4) u))
    θ R φ

/-- Explicit expansion of `pfcModifiedEnergy`. -/
theorem pfcModifiedEnergy_def (d : ℕ) (L σ δ θ R : ℝ) [Fact (0 < L)]
    (φ : PeriodicSobolev d L 4) :
    pfcModifiedEnergy d L σ δ θ R φ =
      pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) φ) + θ * (R ^ 2 - 1) :=
  modifiedTDSREnergy_def _ θ R φ

@[simp, grind =]
theorem pfcModifiedEnergy_zero_theta (d : ℕ) (L σ δ R : ℝ) [Fact (0 < L)]
    (φ : PeriodicSobolev d L 4) :
    pfcModifiedEnergy d L σ δ 0 R φ =
      pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) φ) := by
  simp [pfcModifiedEnergy_def]

@[simp, grind =]
theorem pfcModifiedEnergy_one_factor (d : ℕ) (L σ δ θ : ℝ) [Fact (0 < L)]
    (φ : PeriodicSobolev d L 4) :
    pfcModifiedEnergy d L σ δ θ 1 φ =
      pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) φ) := by
  simp [pfcModifiedEnergy_def]

section PFCStepDefs

variable (d : ℕ) (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)] (N : ℕ) {r : ℕ}
  (σ δ s θ tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
  (R_prev R_next : ℝ) (ψ_prev ψ_next : PeriodicSobolev d L 4)
  (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L 4)

/-- **Fully discrete $(r + 1)$-th order $H^{-1}$-consistent Phase-Field Crystal TDSR-ETD step** on
$H^4_{\mathrm{per}}([0, L]^d)$ ($d \le 3$) using the Dirichlet gradient dissipation
`pfcDiscreteDissipation`. -/
def IsPFCTDSRETDStep : Prop :=
  IsPeriodicTDSRETDStep d L 4 N (pfcSymbol L σ s) (pfcSpectralNonlinL2 d hd L N s δ)
    (fun φ ↦ pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) φ))
    (pfcDiscreteDissipation d hd L N σ δ)
    θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past

/-- Definitional unfolding of `IsPFCTDSRETDStep`. -/
theorem isPFCTDSRETDStep_def :
    IsPFCTDSRETDStep d hd L N σ δ s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past =
      IsPeriodicTDSRETDStep d L 4 N (pfcSymbol L σ s) (pfcSpectralNonlinL2 d hd L N s δ)
        (fun φ ↦ pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) φ))
        (pfcDiscreteDissipation d hd L N σ δ)
        θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past := by rfl

@[simp, grind =]
theorem isPFCTDSRETDStep_iff :
    IsPFCTDSRETDStep d hd L N σ δ s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past ↔
      IsPeriodicTDSRETDStep d L 4 N (pfcSymbol L σ s) (pfcSpectralNonlinL2 d hd L N s δ)
        (fun φ ↦ pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) φ))
        (pfcDiscreteDissipation d hd L N σ δ)
        θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past := by rfl

/-- Unmodified $L^2$-dissipation PFC step predicate substituting $\|\mu_p(\phi)\|_{L^2([0, L]^d)}^2$
for $\|\nabla \mu_p(\phi)\|_{L^2([0, L]^d)}^2$ in the scalar energy balance. -/
def IsPFCTDSRETDStepL2Bug : Prop :=
  IsPeriodicTDSRETDStep d L 4 N (pfcSymbol L σ s) (pfcSpectralNonlinL2 d hd L N s δ)
    (fun φ ↦ pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) φ))
    (fun φ ↦ ‖pfcChemicalPotentialL2 d hd L σ δ φ‖ ^ 2)
    θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past

/-- Definitional unfolding of `IsPFCTDSRETDStepL2Bug`. -/
theorem isPFCTDSRETDStepL2Bug_def :
    IsPFCTDSRETDStepL2Bug d hd L N σ δ s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past =
      IsPeriodicTDSRETDStep d L 4 N (pfcSymbol L σ s) (pfcSpectralNonlinL2 d hd L N s δ)
        (fun φ ↦ pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) φ))
        (fun φ ↦ ‖pfcChemicalPotentialL2 d hd L σ δ φ‖ ^ 2)
        θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past := by rfl

@[simp, grind =]
theorem isPFCTDSRETDStepL2Bug_iff :
    IsPFCTDSRETDStepL2Bug d hd L N σ δ s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past ↔
      IsPeriodicTDSRETDStep d L 4 N (pfcSymbol L σ s) (pfcSpectralNonlinL2 d hd L N s δ)
        (fun φ ↦ pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) φ))
        (fun φ ↦ ‖pfcChemicalPotentialL2 d hd L σ δ φ‖ ^ 2)
        θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past := by rfl

end PFCStepDefs

end DiscretePFCDefinitions

/-! ### 2. Constant Equilibria and Stationary Counterexamples for $L^2$ Dissipation -/

section ConstantEquilibriaAndCounterexamples

/-- **Exact preservation of spatially constant equilibria** $(R, \psi) = (1, c)$ under
`IsPFCTDSRETDStep` for every $c \in \mathbb{R}$. -/
theorem isPFCTDSRETDStep_const_equilibrium {d : ℕ} (hd : d ≤ 3) {L : ℝ} [hL : Fact (0 < L)]
    (N : ℕ) {r : ℕ} (σ δ s θ tₙ τ₁ c : ℝ) (nodes : Fin (r + 1) → ℝ) :
    IsPFCTDSRETDStep d hd L N σ δ s θ tₙ τ₁ nodes 1 1
      (periodicConstSobolev d L 4 c) (periodicConstSobolev d L 4 c)
      (fun _ ↦ 1) (fun _ ↦ periodicConstSobolev d L 4 c) := by
  rw [isPFCTDSRETDStep_iff, isPeriodicTDSRETDStep_iff]
  have hcons (j : Fin (r + 1)) :
      ((Fin.cons (1 : ℝ) (fun _ : Fin r ↦ (1 : ℝ)) : Fin (r + 1) → ℝ) j) •
        ((Fin.cons (periodicConstSobolev d L 4 c)
          (fun _ : Fin r ↦ periodicConstSobolev d L 4 c) : Fin (r + 1) → _) j) =
        periodicConstSobolev d L 4 c := by cases j using Fin.cases <;> simp
  refine ⟨fourierBoxProj_periodicConstSobolev c, fun k _ ↦ ⟨?_, ?_⟩, ?_⟩
  · simp only [hcons, pfcSpectralNonlinL2_const, torusCosCoeff_zero_periodic hL.out,
      etdModeQuad_def, mul_zero, Finset.sum_const_zero, sub_zero,
      torusCosCoeff_periodicConstSobolev]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp [hk0]
  · simp only [hcons, pfcSpectralNonlinL2_const, torusSinCoeff_zero_periodic hL.out,
      etdModeQuad_def, mul_zero, Finset.sum_const_zero, sub_zero,
      torusSinCoeff_periodicConstSobolev, mul_zero]
  · simp only [one_smul, sub_self, mul_zero, add_zero, hcons, pfcDiscreteDissipation_const,
      etdScalarQuad_def, Finset.sum_const_zero, max_self, neg_zero]

private theorem norm_sq_pfcChemicalPotentialL2_const {d : ℕ} (hd : d ≤ 3) {L : ℝ}
    [hL : Fact (0 < L)] (σ δ c : ℝ) :
    ‖pfcChemicalPotentialL2 d hd L σ δ (periodicConstSobolev d L 4 c)‖ ^ 2 =
      L ^ d * (c * (σ ^ 2 - δ + c ^ 2)) ^ 2 := by
  rw [pfcChemicalPotentialL2_const, PeriodicSobolev.toL2_apply]
  refine (hasSum_norm_sq_periodicBoxMeasure hL.out _).unique
    ((hasSum_ite_eq 0 (L ^ d * (c * (σ ^ 2 - δ + c ^ 2)) ^ 2)).congr_fun fun k ↦ ?_)
  rw [torusCosCoeff_periodicConstSobolev, torusSinCoeff_periodicConstSobolev]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

/-- **Stationary consistency counterexample for $L^2$ PFC dissipation**: whenever $\delta <
\sigma^2$, $c \ne 0$, $0 < \tau_1$, and `nodes` is injective, the spatially constant equilibrium
$(R, \psi) = (1, c)$ satisfies `IsPFCTDSRETDStep`, whereas the $L^2$ chemical-potential quadrature
equals $\tau_1 L^d (c (\sigma^2 - \delta + c^2))^2 > 0$ so $(1, c)$ fails `IsPFCTDSRETDStepL2Bug`.
-/
theorem erratum4_pfc_l2_dissipation_stationary_counterexample {d : ℕ} (hd : d ≤ 3) {L : ℝ}
    [hL : Fact (0 < L)] (N : ℕ) {r : ℕ} {σ δ : ℝ} (hδ_lt : δ < σ ^ 2)
    (s θ tₙ : ℝ) {τ₁ c : ℝ} (hτ₁ : 0 < τ₁) (hc : c ≠ 0) {nodes : Fin (r + 1) → ℝ}
    (hnodes : Function.Injective nodes) :
    IsPFCTDSRETDStep d hd L N σ δ s θ tₙ τ₁ nodes 1 1
        (periodicConstSobolev d L 4 c) (periodicConstSobolev d L 4 c)
        (fun _ ↦ 1) (fun _ ↦ periodicConstSobolev d L 4 c) ∧
      etdScalarQuad tₙ (tₙ + τ₁) nodes
        (fun _ ↦ ‖pfcChemicalPotentialL2 d hd L σ δ (periodicConstSobolev d L 4 c)‖ ^ 2) =
          τ₁ * (L ^ d * (c * (σ ^ 2 - δ + c ^ 2)) ^ 2) ∧
      0 < τ₁ * (L ^ d * (c * (σ ^ 2 - δ + c ^ 2)) ^ 2) ∧
      ¬ IsPFCTDSRETDStepL2Bug d hd L N σ δ s θ tₙ τ₁ nodes 1 1
          (periodicConstSobolev d L 4 c) (periodicConstSobolev d L 4 c)
          (fun _ ↦ 1) (fun _ ↦ periodicConstSobolev d L 4 c) := by
  have hcons (j : Fin (r + 1)) :
      ((Fin.cons (1 : ℝ) (fun _ : Fin r ↦ (1 : ℝ)) : Fin (r + 1) → ℝ) j) •
        ((Fin.cons (periodicConstSobolev d L 4 c)
          (fun _ : Fin r ↦ periodicConstSobolev d L 4 c) : Fin (r + 1) → _) j) =
        periodicConstSobolev d L 4 c := by cases j using Fin.cases <;> simp
  have hquad : etdScalarQuad tₙ (tₙ + τ₁) nodes
      (fun _ ↦ ‖pfcChemicalPotentialL2 d hd L σ δ (periodicConstSobolev d L 4 c)‖ ^ 2) =
      τ₁ * (L ^ d * (c * (σ ^ 2 - δ + c ^ 2)) ^ 2) := by
    rw [etdScalarQuad_def, norm_sq_pfcChemicalPotentialL2_const hd σ δ c, ← Finset.sum_mul,
      sum_lagrangeQuadWeight tₙ (tₙ + τ₁) hnodes, add_sub_cancel_left]
  have hfac_ne : c * (σ ^ 2 - δ + c ^ 2) ≠ 0 := mul_ne_zero hc (by nlinarith [sq_nonneg c])
  have hpos : 0 < τ₁ * (L ^ d * (c * (σ ^ 2 - δ + c ^ 2)) ^ 2) :=
    mul_pos hτ₁ (mul_pos (pow_pos hL.out d) (sq_pos_of_ne_zero hfac_ne))
  refine ⟨isPFCTDSRETDStep_const_equilibrium hd N σ δ s θ tₙ τ₁ c nodes, hquad, hpos, ?_⟩
  rw [isPFCTDSRETDStepL2Bug_iff, isPeriodicTDSRETDStep_iff]
  rintro ⟨-, -, hbal⟩
  simp only [one_smul, sub_self, mul_zero, add_zero, hcons] at hbal
  rw [hquad, max_eq_left hpos.le] at hbal
  linarith

/-- **Complete step non-existence for `IsPFCTDSRETDStepL2Bug` at $\theta = 0, N = 0, r = 0$**:
whenever $\delta < \sigma^2$, $c \ne 0$, and $0 < \tau_1$, no pair $(R_{\mathrm{next}},
\psi_{\mathrm{next}})$ satisfies `IsPFCTDSRETDStepL2Bug` from the nonzero constant initial state
$(1, c)$. -/
theorem erratum4_pfc_l2_dissipation_no_solution {d : ℕ} (hd : d ≤ 3) {L : ℝ} [hL : Fact (0 < L)]
    {σ δ : ℝ} (hδ_lt : δ < σ ^ 2) (s tₙ : ℝ) {τ₁ c : ℝ} (hτ₁ : 0 < τ₁) (hc : c ≠ 0) :
    ¬ ∃ (R_next : ℝ) (ψ_next : PeriodicSobolev d L 4),
      IsPFCTDSRETDStepL2Bug d hd L 0 σ δ s 0 tₙ τ₁ (etdAMNodes0 tₙ τ₁) 1 R_next
        (periodicConstSobolev d L 4 c) ψ_next ![] ![] := by
  rintro ⟨R_next, ψ_next, hstep⟩
  rw [isPFCTDSRETDStepL2Bug_iff, isPeriodicTDSRETDStep_iff] at hstep
  obtain ⟨hproj, hmodes, hbal⟩ := hstep
  have hm0 := (hmodes 0 (zero_mem_fourierBoxModes d 0)).1
  simp only [pfcSymbol_zero_mode, mul_zero, Real.exp_zero, one_mul,
    torusCosCoeff_periodicConstSobolev, ↓reduceIte, pfcSpectralNonlinL2_zero_mode, etdModeQuad_def,
    Finset.sum_const_zero, sub_zero] at hm0
  have hnot_mem {k : Fin d → ℤ} (hk : k ≠ 0) : k ∉ fourierBoxModes d 0 := by
    rw [mem_fourierBoxModes]; push Not
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := Function.ne_iff.1 hk
    exact ⟨i, fun _ ↦ by omega⟩
  have hφ_eq : R_next • ψ_next = periodicConstSobolev d L 4 c := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out,
        torusCosCoeff_periodicConstSobolev]
      by_cases hk : k = 0
      · subst hk; simpa using hm0
      · have hpk := congrArg (fun v : PeriodicSobolev d L 4 ↦ torusCosCoeff v.val k) hproj
        rw [torusCosCoeff_fourierBoxProj, ite_eq_right_iff.2 fun h ↦ (hnot_mem hk h).elim] at hpk
        rw [← hpk, mul_zero, ite_eq_right_iff.2 fun h ↦ (hk h).elim]
    · rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic hL.out,
        torusSinCoeff_periodicConstSobolev]
      have hpk := congrArg (fun v : PeriodicSobolev d L 4 ↦ torusSinCoeff v.val k) hproj
      rw [torusSinCoeff_fourierBoxProj] at hpk
      by_cases hk : k = 0
      · subst hk; simp
      · rw [ite_eq_right_iff.2 fun h ↦ (hnot_mem hk h).elim] at hpk; rw [← hpk, mul_zero]
  simp only [one_smul, zero_mul, add_zero, hφ_eq, sub_self] at hbal
  rw [etdScalarQuad_etdAMNodes0] at hbal
  simp only [Fin.cons_zero] at hbal
  rw [hφ_eq, norm_sq_pfcChemicalPotentialL2_const hd σ δ c] at hbal
  have hfac_ne : c * (σ ^ 2 - δ + c ^ 2) ≠ 0 := mul_ne_zero hc (by nlinarith [sq_nonneg c])
  have hpos : 0 < τ₁ * (L ^ d * (c * (σ ^ 2 - δ + c ^ 2)) ^ 2) :=
    mul_pos hτ₁ (mul_pos (pow_pos hL.out d) (sq_pos_of_ne_zero hfac_ne))
  rw [max_eq_left hpos.le] at hbal
  linarith

end ConstantEquilibriaAndCounterexamples

/-! ### 3. Discrete Energy Dissipation, Coercivity, and Mass Conservation -/

section PFCTrajectoryLaws

variable {d : ℕ} {hd : d ≤ 3} {L : ℝ} [hL : Fact (0 < L)] {N : ℕ} {σ δ s θ : ℝ}

/-- Unenforced ($\theta = 0$) discrete PFC original-energy decay $E_p[R_{\mathrm{next}}
\psi_{\mathrm{next}}] \le E_p[R_{\mathrm{prev}}\psi_{\mathrm{prev}}]$. -/
theorem pfc_energy_le_of_step_zero {r : ℕ} {tₙ τ₁ : ℝ} {nodes : Fin (r + 1) → ℝ}
    {R_prev R_next : ℝ} {ψ_prev ψ_next : PeriodicSobolev d L 4}
    {R_past : Fin r → ℝ} {ψ_past : Fin r → PeriodicSobolev d L 4}
    (hstep : IsPFCTDSRETDStep d hd L N σ δ s 0 tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) :
    pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) (R_next • ψ_next)) ≤
      pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) (R_prev • ψ_prev)) :=
  energy_le_of_isPeriodicTDSRETDStep_zero hstep

/-- **Modified discrete PFC energy dissipation law**: every step of `IsPFCTDSRETDStep` decreases
`pfcModifiedEnergy` for any enforcing parameter $\theta \in \mathbb{R}$. -/
theorem pfc_modifiedEnergy_le_of_step {r : ℕ} {tₙ τ₁ : ℝ} {nodes : Fin (r + 1) → ℝ}
    {R_prev R_next : ℝ} {ψ_prev ψ_next : PeriodicSobolev d L 4}
    {R_past : Fin r → ℝ} {ψ_past : Fin r → PeriodicSobolev d L 4}
    (hstep : IsPFCTDSRETDStep d hd L N σ δ s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) :
    pfcModifiedEnergy d L σ δ θ R_next (R_next • ψ_next) ≤
      pfcModifiedEnergy d L σ δ θ R_prev (R_prev • ψ_prev) :=
  modifiedTDSREnergy_le_of_isPeriodicTDSRETDStep hstep

/-- Multi-step monotonicity of `pfcModifiedEnergy` along any trajectory of `IsPFCTDSRETDStep`. -/
theorem pfc_modifiedEnergy_antitone {r : ℕ → ℕ} {t τ : ℕ → ℝ}
    {nodes : (k : ℕ) → Fin (r k + 1) → ℝ} {R : ℕ → ℝ} {ψ : ℕ → PeriodicSobolev d L 4}
    {R_past : (k : ℕ) → Fin (r k) → ℝ} {ψ_past : (k : ℕ) → Fin (r k) → PeriodicSobolev d L 4}
    (hsteps : ∀ k, IsPFCTDSRETDStep d hd L N σ δ s θ (t k) (τ k) (nodes k)
      (R k) (R (k + 1)) (ψ k) (ψ (k + 1)) (R_past k) (ψ_past k)) :
    Antitone (fun n ↦ pfcModifiedEnergy d L σ δ θ (R n) (R n • ψ n)) :=
  antitone_nat_of_succ_le fun k ↦ pfc_modifiedEnergy_le_of_step (hsteps k)

/-- For $0 \le \theta$, both `pfcModifiedEnergy` and the original PFC free energy `pfcFreeEnergy`
are unconditionally bounded above along any trajectory of `IsPFCTDSRETDStep`. -/
theorem pfc_bddAbove_energy_and_modified_of_steps (hθ : 0 ≤ θ) {r : ℕ → ℕ} {t τ : ℕ → ℝ}
    {nodes : (k : ℕ) → Fin (r k + 1) → ℝ} {R : ℕ → ℝ} {ψ : ℕ → PeriodicSobolev d L 4}
    {R_past : (k : ℕ) → Fin (r k) → ℝ} {ψ_past : (k : ℕ) → Fin (r k) → PeriodicSobolev d L 4}
    (hsteps : ∀ k, IsPFCTDSRETDStep d hd L N σ δ s θ (t k) (τ k) (nodes k)
      (R k) (R (k + 1)) (ψ k) (ψ (k + 1)) (R_past k) (ψ_past k)) :
    BddAbove (Set.range fun n ↦ pfcModifiedEnergy d L σ δ θ (R n) (R n • ψ n)) ∧
      BddAbove (Set.range fun n ↦
        pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) (R n • ψ n))) := by
  dsimp only [pfcModifiedEnergy]
  have h := bddAbove_energy_and_modified_of_dissipative (R := R) (φ := fun k ↦ R k • ψ k) hθ
    (fun k ↦ pfc_modifiedEnergy_le_of_step (hsteps k))
  exact ⟨h.1, h.2.1⟩

/-- **Uniform coercivity bound on $(R^n)^2$ for $0 < \theta$ ($d \le 3$)** along any trajectory of
`IsPFCTDSRETDStep`. -/
theorem pfc_factor_sq_le_of_steps (hθ : 0 < θ) {r : ℕ → ℕ} {t τ : ℕ → ℝ}
    {nodes : (k : ℕ) → Fin (r k + 1) → ℝ} {R : ℕ → ℝ} {ψ : ℕ → PeriodicSobolev d L 4}
    {R_past : (k : ℕ) → Fin (r k) → ℝ} {ψ_past : (k : ℕ) → Fin (r k) → PeriodicSobolev d L 4}
    (hsteps : ∀ k, IsPFCTDSRETDStep d hd L N σ δ s θ (t k) (τ k) (nodes k)
      (R k) (R (k + 1)) (ψ k) (ψ (k + 1)) (R_past k) (ψ_past k)) (n : ℕ) :
    (R n) ^ 2 ≤ 1 + (pfcModifiedEnergy d L σ δ θ (R 0) (R 0 • ψ 0) -
      (-(δ ^ 2 / 4) * L ^ d)) / θ := by
  dsimp only [pfcModifiedEnergy]
  exact factor_sq_le_of_dissipative (R := R) (φ := fun k ↦ R k • ψ k) hθ
    (fun φ ↦ pfcFreeEnergy_lower_bound hd σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) φ))
    (fun k ↦ pfc_modifiedEnergy_le_of_step (hsteps k)) n

/-- **Single-step discrete spatial mean conservation** for `IsPFCTDSRETDStep`. -/
theorem pfc_periodicMean_eq_of_step {r : ℕ} {tₙ τ₁ : ℝ} {nodes : Fin (r + 1) → ℝ}
    {R_prev R_next : ℝ} {ψ_prev ψ_next : PeriodicSobolev d L 4}
    {R_past : Fin r → ℝ} {ψ_past : Fin r → PeriodicSobolev d L 4}
    (hstep : IsPFCTDSRETDStep d hd L N σ δ s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) :
    periodicMean (PeriodicSobolev.toL2 (R_next • ψ_next)) =
      periodicMean (PeriodicSobolev.toL2 (R_prev • ψ_prev)) := by
  rw [isPFCTDSRETDStep_iff, isPeriodicTDSRETDStep_iff] at hstep
  have hm0 := (hstep.2.1 0 (zero_mem_fourierBoxModes d N)).1
  simp only [pfcSymbol_zero_mode, mul_zero, Real.exp_zero, one_mul,
    pfcSpectralNonlinL2_zero_mode, etdModeQuad_def, Finset.sum_const_zero, sub_zero] at hm0
  rw [periodicMean_def, periodicMean_def, PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply,
    PeriodicSobolev.val_smul, PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out,
    torusCosCoeff_smul_periodic hL.out]
  exact hm0

/-- Multi-step discrete spatial mean conservation along any trajectory of `IsPFCTDSRETDStep`. -/
theorem pfc_periodicMean_eq_initial_of_steps {r : ℕ → ℕ} {t τ : ℕ → ℝ}
    {nodes : (k : ℕ) → Fin (r k + 1) → ℝ} {R : ℕ → ℝ} {ψ : ℕ → PeriodicSobolev d L 4}
    {R_past : (k : ℕ) → Fin (r k) → ℝ} {ψ_past : (k : ℕ) → Fin (r k) → PeriodicSobolev d L 4}
    (hsteps : ∀ k, IsPFCTDSRETDStep d hd L N σ δ s θ (t k) (τ k) (nodes k)
      (R k) (R (k + 1)) (ψ k) (ψ (k + 1)) (R_past k) (ψ_past k)) (n : ℕ) :
    periodicMean (PeriodicSobolev.toL2 (R n • ψ n)) =
      periodicMean (PeriodicSobolev.toL2 (R 0 • ψ 0)) := by
  induction n with
  | zero => rfl
  | succ k ih => exact (pfc_periodicMean_eq_of_step (hsteps k)).trans ih

/-- **Single-step discrete mass conservation** for `IsPFCTDSRETDStep`. -/
theorem pfc_integral_eq_of_step {r : ℕ} {tₙ τ₁ : ℝ} {nodes : Fin (r + 1) → ℝ}
    {R_prev R_next : ℝ} {ψ_prev ψ_next : PeriodicSobolev d L 4}
    {R_past : Fin r → ℝ} {ψ_past : Fin r → PeriodicSobolev d L 4}
    (hstep : IsPFCTDSRETDStep d hd L N σ δ s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) :
    ∫ x, (R_next • ψ_next).val x ∂(periodicBoxMeasure d L) =
      ∫ x, (R_prev • ψ_prev).val x ∂(periodicBoxMeasure d L) := by
  have hm := pfc_periodicMean_eq_of_step hstep
  rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply,
    periodicMean_eq_inv_mul_integral hL.out, periodicMean_eq_inv_mul_integral hL.out] at hm
  exact mul_left_cancel₀ (inv_ne_zero (pow_pos hL.out d).ne') hm

/-- **Multi-step discrete mass conservation** along any trajectory of `IsPFCTDSRETDStep`. -/
theorem pfc_integral_eq_initial_of_steps {r : ℕ → ℕ} {t τ : ℕ → ℝ}
    {nodes : (k : ℕ) → Fin (r k + 1) → ℝ} {R : ℕ → ℝ} {ψ : ℕ → PeriodicSobolev d L 4}
    {R_past : (k : ℕ) → Fin (r k) → ℝ} {ψ_past : (k : ℕ) → Fin (r k) → PeriodicSobolev d L 4}
    (hsteps : ∀ k, IsPFCTDSRETDStep d hd L N σ δ s θ (t k) (τ k) (nodes k)
      (R k) (R (k + 1)) (ψ k) (ψ (k + 1)) (R_past k) (ψ_past k)) (n : ℕ) :
    ∫ x, (R n • ψ n).val x ∂(periodicBoxMeasure d L) =
      ∫ x, (R 0 • ψ 0).val x ∂(periodicBoxMeasure d L) := by
  induction n with
  | zero => rfl
  | succ k ih => exact (pfc_integral_eq_of_step (hsteps k)).trans ih

end PFCTrajectoryLaws

/-! ### 4. Picard Iteration Decoupling, Solvability, and Spatially Non-Constant Witnesses -/

section PFCPicardAndWitnesses

section PFCPicardDefs

variable (d : ℕ) (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)] (N : ℕ) {r : ℕ}
  (σ δ s θ tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
  (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L 4)
  (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L 4)
  (R_m : ℝ) (ψ_m : PeriodicSobolev d L 4) (R_m1 : ℝ) (ψ_m1 : PeriodicSobolev d L 4)

/-- Decoupled Picard iteration step specialized to `IsPFCTDSRETDStep` on
$H^4_{\mathrm{per}}([0, L]^d)$ ($d \le 3$). -/
def IsPFCTDSRETDStepPicard : Prop :=
  IsPicardStep d L 4 N (pfcSymbol L σ s) (pfcSpectralNonlinL2 d hd L N s δ)
    (fun φ ↦ pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) φ))
    (pfcDiscreteDissipation d hd L N σ δ)
    θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past R_m ψ_m R_m1 ψ_m1

/-- Definitional unfolding of `IsPFCTDSRETDStepPicard`. -/
theorem isPFCTDSRETDStepPicard_def :
    IsPFCTDSRETDStepPicard d hd L N σ δ s θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past
        R_m ψ_m R_m1 ψ_m1 =
      IsPicardStep d L 4 N (pfcSymbol L σ s) (pfcSpectralNonlinL2 d hd L N s δ)
        (fun φ ↦ pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) φ))
        (pfcDiscreteDissipation d hd L N σ δ)
        θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past R_m ψ_m R_m1 ψ_m1 := by rfl

@[simp, grind =]
theorem isPFCTDSRETDStepPicard_iff :
    IsPFCTDSRETDStepPicard d hd L N σ δ s θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past
        R_m ψ_m R_m1 ψ_m1 ↔
      IsPicardStep d L 4 N (pfcSymbol L σ s) (pfcSpectralNonlinL2 d hd L N s δ)
        (fun φ ↦ pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) φ))
        (pfcDiscreteDissipation d hd L N σ δ)
        θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past R_m ψ_m R_m1 ψ_m1 := by rfl

end PFCPicardDefs

/-- **Picard fixed-point equivalence for PFC**: $(R_*, \psi_*)$ is a fixed point of
`IsPFCTDSRETDStepPicard` if and only if $(R_*, \psi_*)$ solves `IsPFCTDSRETDStep`. -/
theorem isPFCTDSRETDStepPicard_self_iff (d : ℕ) (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)] (N : ℕ)
    {r : ℕ} (σ δ s θ tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L 4)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L 4)
    (R_star : ℝ) (ψ_star : PeriodicSobolev d L 4) :
    IsPFCTDSRETDStepPicard d hd L N σ δ s θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past
        R_star ψ_star R_star ψ_star ↔
      IsPFCTDSRETDStep d hd L N σ δ s θ tₙ τ₁ nodes R_prev R_star ψ_prev ψ_star R_past ψ_past := by
  rw [isPFCTDSRETDStepPicard_iff, isPFCTDSRETDStep_iff]
  exact isPicardStep_self_iff_isPeriodicTDSRETDStep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **Callback-free scalar Picard solvability for PFC ($0 < \theta$, $d \le 3$)**: whenever $0 <
\theta$ and the frozen modified-energy right-hand side is nonnegative, there exists $R_{m+1} \ge 0$
solving `IsPicardScalarStep` for `pfcFreeEnergy` and `pfcDiscreteDissipation`. -/
theorem exists_nonneg_pfcPicardScalarStep_of_theta_pos {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    (N : ℕ) {r : ℕ} (σ δ : ℝ) {θ : ℝ} (hθ : 0 < θ) (tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L 4)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L 4)
    (R_m : ℝ) (ψ_m : PeriodicSobolev d L 4)
    (hrhs : 0 ≤ pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4)
        (R_prev • ψ_prev)) + θ * R_prev ^ 2 -
      max (etdScalarQuad tₙ (tₙ + τ₁) nodes
        (fun j ↦ pfcDiscreteDissipation d hd L N σ δ
          (((Fin.cons R_m R_past : Fin (r + 1) → ℝ) j) •
            ((Fin.cons ψ_m ψ_past : Fin (r + 1) → _) j)))) 0) :
    ∃ R_m1 ≥ 0, IsPicardScalarStep
      (fun φ : PeriodicSobolev d L 4 ↦
        pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) φ))
      (pfcDiscreteDissipation d hd L N σ δ)
      θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past R_m ψ_m R_m1 := by
  have hcont_ray : Continuous (fun R : ℝ ↦
      pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) (R • ψ_m))) :=
    (continuous_pfcFreeEnergy hd σ δ).comp
      ((PeriodicSobolev.toLower (by decide : 2 ≤ 4)).continuous.comp
        (continuous_id.smul continuous_const))
  exact exists_nonneg_picardScalarRoot_of_theta_pos hθ hcont_ray.continuousOn
    (fun R _ ↦ pfcFreeEnergy_lower_bound hd σ δ
      (PeriodicSobolev.toLower (by decide : 2 ≤ 4) (R • ψ_m)))
    (by simpa only [map_zero, pfcFreeEnergy_zero] using hrhs)

/-- **Unique linear mode solvability of Picard Step (ii) for PFC whenever $R_{m+1} \ne 0$**: for
any $R_{m+1} \ne 0$, there exists a unique $\psi_{m+1} \in H^4_{\mathrm{per}}([0, L]^d)$ solving
the decoupled Fourier mode step `IsPicardModeStep` with symbol `pfcSymbol` and forcing
`pfcSpectralNonlinL2`. -/
theorem existsUnique_pfcPicardModeStep_of_ne_zero (d : ℕ) (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)]
    (N : ℕ) {r : ℕ} (σ δ s tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L 4)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L 4)
    (ψ_m : PeriodicSobolev d L 4) {R_m1 : ℝ} (hR : R_m1 ≠ 0) :
    ∃! ψ_m1 : PeriodicSobolev d L 4,
      IsPicardModeStep d L 4 N (pfcSymbol L σ s) (pfcSpectralNonlinL2 d hd L N s δ)
        tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past ψ_m R_m1 ψ_m1 :=
  existsUnique_picardModeStep_of_ne_zero d L 4 N (fun k _ ↦ pfcSymbol_neg_k L σ s k)
    (pfcSpectralNonlinL2 d hd L N s δ) tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past ψ_m hR

/-- **Combined Picard step solvability for PFC ($0 < \theta$, $d \le 3$)**: whenever $0 < \theta$
and the Step (i) modified-energy right-hand side is strictly positive, there exist $R_{m+1} > 0$ and
$\psi_{m+1} \in H^4_{\mathrm{per}}([0, L]^d)$ satisfying `IsPFCTDSRETDStepPicard`. -/
theorem exists_pfcPicardStep_of_theta_pos {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    (N : ℕ) {r : ℕ} (σ δ s : ℝ) {θ : ℝ} (hθ : 0 < θ) (tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L 4)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L 4)
    (R_m : ℝ) (ψ_m : PeriodicSobolev d L 4)
    (hrhs : 0 < pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4)
        (R_prev • ψ_prev)) + θ * R_prev ^ 2 -
      max (etdScalarQuad tₙ (tₙ + τ₁) nodes
        (fun j ↦ pfcDiscreteDissipation d hd L N σ δ
          (((Fin.cons R_m R_past : Fin (r + 1) → ℝ) j) •
            ((Fin.cons ψ_m ψ_past : Fin (r + 1) → _) j)))) 0) :
    ∃ (R_m1 : ℝ) (ψ_m1 : PeriodicSobolev d L 4),
      0 < R_m1 ∧ IsPFCTDSRETDStepPicard d hd L N σ δ s θ tₙ τ₁ nodes
        R_prev ψ_prev R_past ψ_past R_m ψ_m R_m1 ψ_m1 := by
  obtain ⟨R_m1, hR_nn, hsc⟩ := exists_nonneg_pfcPicardScalarStep_of_theta_pos hd N σ δ hθ tₙ τ₁
    nodes R_prev ψ_prev R_past ψ_past R_m ψ_m hrhs.le
  have hR_ne : R_m1 ≠ 0 := by
    intro h0
    subst h0
    rw [isPicardScalarStep_iff, zero_smul, map_zero, pfcFreeEnergy_zero, zero_pow two_ne_zero,
      mul_zero, add_zero] at hsc
    linarith
  have hR_pos : 0 < R_m1 := lt_of_le_of_ne hR_nn hR_ne.symm
  obtain ⟨ψ_m1, hmode, -⟩ := existsUnique_pfcPicardModeStep_of_ne_zero d hd L N σ δ s tₙ τ₁ nodes
    R_prev ψ_prev R_past ψ_past ψ_m hR_ne
  refine ⟨R_m1, ψ_m1, hR_pos, ?_⟩
  rw [isPFCTDSRETDStepPicard_iff, isPicardStep_iff]
  exact ⟨hsc, hmode⟩

/-- **Spatially non-constant positive and negative witnesses for `IsPFCTDSRETDStep`** on
$H^4_{\mathrm{per}}([0, 2\pi]^2)$ with crystal parameters $(\sigma, \delta, s, N) =
(1, 1/40, 1/40, 8)$: constructs nonzero oscillatory zero-mean profile `ψPos` and nonzero `ψNeg`
together with `0 < θ` and `0 < RPos` such that `IsPFCTDSRETDStep` holds at `(RPos, ψPos)` and fails
at `(RPos, ψNeg)`. -/
theorem exists_isPFCTDSRETDStep_and_not_witness :
    ∃ (θ RPos : ℝ) (ψPrev ψPos ψNeg : PeriodicSobolev 2 (2 * Real.pi) 4),
      0 < θ ∧ 0 < RPos ∧ ψPos ≠ 0 ∧ ψNeg ≠ 0 ∧
      IsPeriodicZeroMean (PeriodicSobolev.toL2 ψPos) ∧
      IsPFCTDSRETDStep 2 (by decide) (2 * Real.pi) 8 1 (1 / 40) (1 / 40) θ 0 (1 / 10)
        (etdAMNodes0 0 (1 / 10)) 1 RPos ψPrev ψPos ![] ![] ∧
      ¬ IsPFCTDSRETDStep 2 (by decide) (2 * Real.pi) 8 1 (1 / 40) (1 / 40) θ 0 (1 / 10)
          (etdAMNodes0 0 (1 / 10)) 1 RPos ψPrev ψNeg ![] ![] := by
  let φ₁ : PeriodicSobolev 2 (2 * Real.pi) 4 :=
    fourierBoxLift 2 (2 * Real.pi) 4 8 (PeriodicSobolev.toL2 allenCahnInitMode)
  have hw_mem : allenCahnWavevec ∈ fourierBoxModes 2 8 := by
    rw [mem_fourierBoxModes]; intro i; fin_cases i <;> simp [allenCahnWavevec_def]
  have hφ₁_cos_w : torusCosCoeff φ₁.val allenCahnWavevec = 1 := by
    dsimp only [φ₁]
    rw [torusCosCoeff_fourierBoxLift, PeriodicSobolev.toL2_apply, torusCosCoeff_allenCahnInitMode]
    simp [hw_mem]
  have hφ₁_ne : φ₁ ≠ 0 := by
    intro h0
    have hc := congrArg
      (fun v : PeriodicSobolev 2 (2 * Real.pi) 4 ↦ torusCosCoeff v.val allenCahnWavevec) h0
    rw [hφ₁_cos_w, PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic Real.two_pi_pos] at hc
    norm_num at hc
  have hφ₁_zm : torusCosCoeff φ₁.val 0 = 0 := by
    dsimp only [φ₁]
    rw [torusCosCoeff_fourierBoxLift, PeriodicSobolev.toL2_apply, torusCosCoeff_allenCahnInitMode]
    have h0ne : (0 : Fin 2 → ℤ) ≠ allenCahnWavevec := by
      intro h; have := congrFun h 0; simp [allenCahnWavevec_def] at this
    have h0neneg : (0 : Fin 2 → ℤ) ≠ -allenCahnWavevec := by
      intro h; exact h0ne (by simpa using congrArg Neg.neg h)
    simp [h0ne, h0neneg]
  have hφ₁_proj : fourierBoxProj 2 (2 * Real.pi) 4 8 φ₁ = φ₁ := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · dsimp only [φ₁]
      rw [torusCosCoeff_fourierBoxProj, torusCosCoeff_fourierBoxLift]; split_ifs <;> rfl
    · dsimp only [φ₁]
      rw [torusSinCoeff_fourierBoxProj, torusSinCoeff_fourierBoxLift]; split_ifs <;> rfl
  let nl := pfcSpectralNonlinL2 2 (by decide) (2 * Real.pi) 8 (1 / 40) (1 / 40) φ₁
  let lam := pfcSymbol (d := 2) (2 * Real.pi) 1 (1 / 40)
  let cPrev : (Fin 2 → ℤ) → ℝ := fun k ↦
    if k ∈ fourierBoxModes 2 8 then
      Real.exp (-((1 / 10 : ℝ) * lam k)) *
        (torusCosCoeff φ₁.val k + etdMoment 0 (1 / 10) (lam k) * torusCosCoeff nl k)
    else 0
  let sPrev : (Fin 2 → ℤ) → ℝ := fun k ↦
    if k ∈ fourierBoxModes 2 8 then
      Real.exp (-((1 / 10 : ℝ) * lam k)) *
        (torusSinCoeff φ₁.val k + etdMoment 0 (1 / 10) (lam k) * torusSinCoeff nl k)
    else 0
  have hc_even (k : Fin 2 → ℤ) : cPrev (-k) = cPrev k := by
    by_cases hk : k ∈ fourierBoxModes 2 8
    · have hnk : -k ∈ fourierBoxModes 2 8 := neg_mem_fourierBoxModes.2 hk
      simp only [cPrev, hk, hnk, ↓reduceIte, lam, pfcSymbol_neg_k, torusCosCoeff_neg]
    · have hnk : -k ∉ fourierBoxModes 2 8 := mt neg_mem_fourierBoxModes.1 hk
      simp only [cPrev, hk, hnk, ↓reduceIte]
  have hs_odd (k : Fin 2 → ℤ) : sPrev (-k) = -sPrev k := by
    by_cases hk : k ∈ fourierBoxModes 2 8
    · have hnk : -k ∈ fourierBoxModes 2 8 := neg_mem_fourierBoxModes.2 hk
      simp only [sPrev, hk, hnk, ↓reduceIte, lam, pfcSymbol_neg_k, torusSinCoeff_neg]
      ring
    · have hnk : -k ∉ fourierBoxModes 2 8 := mt neg_mem_fourierBoxModes.1 hk
      simp only [sPrev, hk, hnk, ↓reduceIte, neg_zero]
  have hsum : Summable fun k : Fin 2 → ℤ ↦
      (1 + periodicFreqSq (2 * Real.pi) k) ^ 4 * (cPrev k ^ 2 + sPrev k ^ 2) :=
    summable_of_ne_finset_zero (s := fourierBoxModes 2 8) fun k hk ↦ by
      simp only [cPrev, sPrev, hk, ↓reduceIte]; ring
  let ψPrev : PeriodicSobolev 2 (2 * Real.pi) 4 :=
    PeriodicSobolev.ofRealFourierCoeffs cPrev sPrev hc_even hs_odd hsum
  let E₀ := pfcFreeEnergy 2 (2 * Real.pi) 1 (1 / 40)
    (PeriodicSobolev.toLower (by decide : 2 ≤ 4) ψPrev)
  let E₁ := pfcFreeEnergy 2 (2 * Real.pi) 1 (1 / 40)
    (PeriodicSobolev.toLower (by decide : 2 ≤ 4) φ₁)
  let D₁ := pfcDiscreteDissipation 2 (by decide) (2 * Real.pi) 8 1 (1 / 40) φ₁
  have hD₁_nn : 0 ≤ D₁ := pfcDiscreteDissipation_nonneg 2 (by decide) (2 * Real.pi) 8 1 (1 / 40) φ₁
  let ΔE := E₁ - E₀ + (1 / 10 : ℝ) * D₁
  let θ := |ΔE| + 1
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hnum_pos : 0 < θ - ΔE := by dsimp only [θ]; linarith [le_abs_self ΔE]
  let RPos := Real.sqrt ((θ - ΔE) / θ)
  have hRPos_pos : 0 < RPos := Real.sqrt_pos.2 (div_pos hnum_pos hθ_pos)
  have hRPos_sq : RPos ^ 2 = (θ - ΔE) / θ := Real.sq_sqrt (div_nonneg hnum_pos.le hθ_pos.le)
  let ψPos : PeriodicSobolev 2 (2 * Real.pi) 4 := RPos⁻¹ • φ₁
  have hprod : RPos • ψPos = φ₁ := by
    dsimp only [ψPos]; rw [smul_smul, mul_inv_cancel₀ hRPos_pos.ne', one_smul]
  have hψPos_ne : ψPos ≠ 0 := smul_ne_zero (inv_ne_zero hRPos_pos.ne') hφ₁_ne
  have hψPos_zm : IsPeriodicZeroMean (PeriodicSobolev.toL2 ψPos) := by
    rw [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply, PeriodicSobolev.val_smul,
      torusCosCoeff_smul_periodic Real.two_pi_pos, hφ₁_zm, mul_zero]
  let ψNeg : PeriodicSobolev 2 (2 * Real.pi) 4 :=
    ψPos + periodicConstSobolev 2 (2 * Real.pi) 4 1
  have hψNeg_mean : periodicMean (PeriodicSobolev.toL2 ψNeg) = 1 := by
    rw [periodicMean_def, PeriodicSobolev.toL2_apply, PeriodicSobolev.val_add,
      torusCosCoeff_add_periodic Real.two_pi_pos]
    have hzm0 : torusCosCoeff ψPos.val 0 = 0 := by
      simpa [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply] using hψPos_zm
    rw [hzm0, torusCosCoeff_periodicConstSobolev]; simp
  have hψNeg_ne : ψNeg ≠ 0 := by
    intro h0
    have hm := congrArg (fun v ↦ periodicMean (PeriodicSobolev.toL2 v)) h0
    rw [hψNeg_mean, map_zero, periodicMean_def, torusCosCoeff_zero_periodic Real.two_pi_pos] at hm
    norm_num at hm
  have hstep : IsPFCTDSRETDStep 2 (by decide) (2 * Real.pi) 8 1 (1 / 40) (1 / 40) θ 0 (1 / 10)
      (etdAMNodes0 0 (1 / 10)) 1 RPos ψPrev ψPos ![] ![] := by
    rw [isPFCTDSRETDStep_iff, isPeriodicTDSRETDStep_iff]
    refine ⟨?_, fun k hk ↦ ⟨?_, ?_⟩, ?_⟩
    · dsimp only [ψPos]; rw [map_smul, hφ₁_proj]
    · rw [etdModeQuad_etdAMNodes0, Fin.cons_zero, Fin.cons_zero, hprod, one_mul,
        ← torusCosCoeff_smul_periodic Real.two_pi_pos, ← PeriodicSobolev.val_smul, hprod]
      have hcp : torusCosCoeff ψPrev.val k = cPrev k :=
        PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k
      rw [hcp]; simp only [cPrev, hk, ↓reduceIte, nl, lam]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]; ring
    · rw [etdModeQuad_etdAMNodes0, Fin.cons_zero, Fin.cons_zero, hprod, one_mul,
        ← torusSinCoeff_smul_periodic Real.two_pi_pos, ← PeriodicSobolev.val_smul, hprod]
      have hsp : torusSinCoeff ψPrev.val k = sPrev k :=
        PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k
      rw [hsp]; simp only [sPrev, hk, ↓reduceIte, nl, lam]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]; ring
    · rw [etdScalarQuad_etdAMNodes0, Fin.cons_zero, Fin.cons_zero, hprod, one_smul,
        max_eq_left (mul_nonneg (by norm_num) hD₁_nn)]
      have hθR : θ * (RPos ^ 2 - 1 ^ 2) = -ΔE := by
        rw [hRPos_sq, one_pow, mul_sub, mul_div_cancel₀ _ hθ_pos.ne']; ring
      dsimp only [ΔE, E₀, E₁, D₁] at hθR ⊢
      linarith
  refine ⟨θ, RPos, ψPrev, ψPos, ψNeg, hθ_pos, hRPos_pos, hψPos_ne, hψNeg_ne, hψPos_zm, hstep,
    fun hbad ↦ ?_⟩
  have hm_prev : periodicMean (PeriodicSobolev.toL2 ((1 : ℝ) • ψPrev)) = 0 := by
    rw [one_smul, periodicMean_def, PeriodicSobolev.toL2_apply,
      PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
    simp only [cPrev, zero_mem_fourierBoxModes, ↓reduceIte, hφ₁_zm, nl,
      pfcSpectralNonlinL2_zero_mode, mul_zero, add_zero]
  have hm_eq := (pfc_periodicMean_eq_of_step hbad).trans hm_prev
  rw [map_smul, periodicMean_def, torusCosCoeff_smul_periodic Real.two_pi_pos,
    ← periodicMean_def, hψNeg_mean, mul_one] at hm_eq
  exact hRPos_pos.ne' hm_eq

/-- **Spatially non-constant positive and negative witnesses for `IsPFCTDSRETDStepPicard`** on
$H^4_{\mathrm{per}}([0, 2\pi]^2)$ with $(\sigma, \delta, s, N) = (1, 1/40, 1/40, 8)$. -/
theorem exists_isPFCTDSRETDStepPicard_and_not_witness :
    ∃ (θ RPos : ℝ) (ψPrev ψPos ψNeg : PeriodicSobolev 2 (2 * Real.pi) 4),
      0 < θ ∧ 0 < RPos ∧ ψPos ≠ 0 ∧ ψNeg ≠ 0 ∧
      IsPeriodicZeroMean (PeriodicSobolev.toL2 ψPos) ∧
      IsPFCTDSRETDStepPicard 2 (by decide) (2 * Real.pi) 8 1 (1 / 40) (1 / 40) θ 0 (1 / 10)
        (etdAMNodes0 0 (1 / 10)) 1 ψPrev ![] ![] RPos ψPos RPos ψPos ∧
      ¬ IsPFCTDSRETDStepPicard 2 (by decide) (2 * Real.pi) 8 1 (1 / 40) (1 / 40) θ 0 (1 / 10)
          (etdAMNodes0 0 (1 / 10)) 1 ψPrev ![] ![] RPos ψNeg RPos ψNeg := by
  obtain ⟨θ, RPos, ψPrev, ψPos, ψNeg, hθ, hR, hPos, hNeg, hzm, hstep, hnstep⟩ :=
    exists_isPFCTDSRETDStep_and_not_witness
  refine ⟨θ, RPos, ψPrev, ψPos, ψNeg, hθ, hR, hPos, hNeg, hzm, ?_, ?_⟩ <;>
    rwa [isPFCTDSRETDStepPicard_self_iff]

/-- Scoped positivity instance `0 < 32` for the Example 4.3 periodic box $\Omega = (0, 32)^2$. -/
scoped instance instFactThirtyTwoPos : Fact ((0 : ℝ) < 32) := ⟨by norm_num⟩

private def ex43Wave1 : Fin 2 → ℤ := ![1, 1]
private def ex43Wave2 : Fin 2 → ℤ := ![1, -1]

private def ex43MatchNeg (k : Fin 2 → ℤ) : Prop := k = ex43Wave1 ∨ k = ex43Wave2
private def ex43MatchPos (k : Fin 2 → ℤ) : Prop := k = -ex43Wave1 ∨ k = -ex43Wave2

private theorem ex43_disjoint {k : Fin 2 → ℤ} (hn : ex43MatchNeg k) (hp : ex43MatchPos k) :
    False := by
  have h1 : k 0 = 1 := by rcases hn with rfl | rfl <;> rfl
  have h2 : k 0 = -1 := by rcases hp with rfl | rfl <;> rfl
  omega

private def ex43SinCoeff (k : Fin 2 → ℤ) : ℝ := by
  classical exact if ex43MatchNeg k then -(1 / 4) else if ex43MatchPos k then 1 / 4 else 0

private theorem ex43SinCoeff_odd (k : Fin 2 → ℤ) : ex43SinCoeff (-k) = -ex43SinCoeff k := by
  classical
  have hnp : ex43MatchNeg (-k) ↔ ex43MatchPos k :=
    ⟨fun h ↦ h.imp neg_eq_iff_eq_neg.1 neg_eq_iff_eq_neg.1,
      fun h ↦ h.imp neg_eq_iff_eq_neg.2 neg_eq_iff_eq_neg.2⟩
  have hpn : ex43MatchPos (-k) ↔ ex43MatchNeg k :=
    ⟨fun h ↦ h.imp neg_inj.1 neg_inj.1, fun h ↦ h.imp (congrArg Neg.neg) (congrArg Neg.neg)⟩
  unfold ex43SinCoeff
  by_cases hn : ex43MatchNeg k
  · have hp : ¬ ex43MatchPos k := ex43_disjoint hn
    simp [hn, hnp.not.2 hp, hpn.2 hn]
  · by_cases hp : ex43MatchPos k
    · simp [hn, hp, hnp.2 hp]
    · simp [hn, hp, hnp.not.2 hp, hpn.not.2 hn]

/-- **Example 4.3 periodic Phase-Field Crystal initial profile** (`ETD-TDSR.tex`, `\eqref{ex33}`,
line 697): $\phi_0(x, y) = \sin\bigl(\frac{\pi x}{16}\bigr)\cos\bigl(\frac{\pi y}{16}\bigr) =
\frac{1}{2}\Bigl(\sin\bigl(\frac{2\pi(x + y)}{32}\bigr) + \sin\bigl(\frac{2\pi(x - y)}{32}\bigr)
\Bigr)$ on $\Omega = (0, 32)^2$ in `PeriodicSobolev 2 32 4` (setting $s(\mathbf{w}) = -1/4$ on
$(1, \pm 1)$ so $-2 s(\mathbf{w})\sin(2\pi \mathbf{w}\cdot\mathbf{x}/32) =
\frac{1}{2}\sin(2\pi \mathbf{w}\cdot\mathbf{x}/32)$). -/
def pfcExample43InitMode : PeriodicSobolev 2 32 4 :=
  PeriodicSobolev.ofRealFourierCoeffs (fun _ ↦ 0) ex43SinCoeff (fun _ ↦ rfl) ex43SinCoeff_odd
    (summable_of_ne_finset_zero
      (s := {ex43Wave1, -ex43Wave1, ex43Wave2, -ex43Wave2}) fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        obtain ⟨h1, h2, h3, h4⟩ := hk
        have hn : ¬ ex43MatchNeg k := by unfold ex43MatchNeg; tauto
        have hp : ¬ ex43MatchPos k := by unfold ex43MatchPos; tauto
        unfold ex43SinCoeff; simp [hn, hp])

/-- `pfcExample43InitMode` is nonzero in `PeriodicSobolev 2 32 4`. -/
theorem pfcExample43InitMode_ne_zero : pfcExample43InitMode ≠ 0 := fun h0 ↦ by
  have hs := congrArg
    (fun w : PeriodicSobolev 2 32 4 ↦ torusSinCoeff w.val ex43Wave1) h0
  rw [pfcExample43InitMode, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
    PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic (by norm_num)] at hs
  have hn : ex43MatchNeg ex43Wave1 := Or.inl rfl
  unfold ex43SinCoeff at hs; simp [hn] at hs

/-- `pfcExample43InitMode` has zero spatial mean on `[0, 32]²`. -/
@[simp]
theorem periodicMean_pfcExample43InitMode :
    periodicMean pfcExample43InitMode.val = 0 := by
  rw [periodicMean_def, pfcExample43InitMode, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]

/-- Exact $L^2((0, 32)^2)$ norm-squared identity
$\|\sin(\pi x / 16)\cos(\pi y / 16)\|_{L^2((0, 32)^2)}^2 = 256$ for `pfcExample43InitMode`. -/
theorem norm_sq_pfcExample43InitMode_val :
    ‖pfcExample43InitMode.val‖ ^ 2 = 256 := by
  rw [← (hasSum_norm_sq_periodicBoxMeasure (by norm_num : (0 : ℝ) < 32)
    pfcExample43InitMode.val).tsum_eq]
  rw [tsum_eq_sum (s := {ex43Wave1, -ex43Wave1, ex43Wave2, -ex43Wave2}) fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    obtain ⟨h1, h2, h3, h4⟩ := hk
    have hn : ¬ ex43MatchNeg k := by unfold ex43MatchNeg; tauto
    have hp : ¬ ex43MatchPos k := by unfold ex43MatchPos; tauto
    rw [pfcExample43InitMode, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
      PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
    unfold ex43SinCoeff; simp [hn, hp]]
  have hd1 : ex43Wave1 ∉ ({-ex43Wave1, ex43Wave2, -ex43Wave2} : Finset (Fin 2 → ℤ)) := by decide
  have hd2 : -ex43Wave1 ∉ ({ex43Wave2, -ex43Wave2} : Finset (Fin 2 → ℤ)) := by decide
  have hd3 : ex43Wave2 ≠ -ex43Wave2 := by decide
  rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_pair hd3]
  simp only [pfcExample43InitMode, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
    PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
  have hw1 : ex43SinCoeff ex43Wave1 = -(1 / 4) := by
    unfold ex43SinCoeff; simp [show ex43MatchNeg ex43Wave1 from Or.inl rfl]
  have hw2 : ex43SinCoeff (-ex43Wave1) = 1 / 4 := by rw [ex43SinCoeff_odd, hw1]; ring
  have hw3 : ex43SinCoeff ex43Wave2 = -(1 / 4) := by
    unfold ex43SinCoeff; simp [show ex43MatchNeg ex43Wave2 from Or.inr rfl]
  have hw4 : ex43SinCoeff (-ex43Wave2) = 1 / 4 := by rw [ex43SinCoeff_odd, hw3]; ring
  rw [hw1, hw2, hw3, hw4]; ring

end PFCPicardAndWitnesses

end Papers.arxiv_2310_00824
