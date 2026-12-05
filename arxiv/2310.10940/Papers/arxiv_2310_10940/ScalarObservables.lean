module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Joshua Burby, "A BBGKY-like
   Hierarchy for Quantum Field Theories", arXiv:2310.10940 (v1),
   https://arxiv.org/abs/2310.10940v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Papers.arxiv_2310_10940.QuantumPhaseSpace
public import Papers.arxiv_2310_10940.ScalarFieldDynamics

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Scalar Field Observable Densities and Non-Relativistic Limit

Formalization of the momentum-space and position-space observable densities, spatial Hamiltonian
expectation identity, repaired free Klein–Gordon spatial energy density, non-relativistic limit,
and Newton–Wigner spatial particle number density in Section 5 of Michael Updike and Joshua Burby,
*A BBGKY-like Hierarchy for Quantum Field Theories*, `arXiv:2310.10940v1`, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2310_10940.momentumParticleDensity`,
  `Papers.arxiv_2310_10940.momentumParticleDensity_coherent`: multi-species momentum-space
  expected particle density $D_I(\mathbf{p})$ and nonnegativity on coherent states.
* `Papers.arxiv_2310_10940.spatialEnergyDistribution`,
  `Papers.arxiv_2310_10940.spatialHamiltonian_expectation_integral`,
  `Papers.arxiv_2310_10940.setIntegral_spatialEnergyDistribution`: spatial energy distribution
  $\mathcal{E}(\mathbf{x}) = \langle \rho, \mathcal{H}(\mathbf{x}) \rangle$ on
  `HermitianTraceClass H` and Bochner-integral interchange
  $\langle \rho, \int \mathcal{H}(\mathbf{x})\, d^3\mathbf{x} \rangle =
  \int \mathcal{E}(\mathbf{x})\, d^3\mathbf{x}$ globally and on spatial regions.
* `Papers.arxiv_2310_10940.freeScalarEnergyDensity`,
  `Papers.arxiv_2310_10940.freeScalarEnergyDensity_coherent_eq_classical`,
  `Papers.arxiv_2310_10940.freeScalarEnergyDensity_coherent_im_zero_and_nonneg`,
  `Papers.arxiv_2310_10940.integral_freeScalarEnergyDensity_coherent_eq`: repaired free
  Klein–Gordon spatial energy density, classical field square decomposition, real-valuedness and
  nonnegativity, and Bochner–Plancherel total energy identity.
* `Papers.arxiv_2310_10940.erratum_printed_energy_kernel_anti_diagonal_ne_zero`,
  `Papers.arxiv_2310_10940.printedEnergyDensity`,
  `Papers.arxiv_2310_10940.erratum_printed_energy_density_not_real`: compiling counterexamples
  showing that the printed Klein–Gordon spatial energy density has nonzero anti-diagonal pair
  kernel and nonzero imaginary part on Schwartz coherent states.
* `Papers.arxiv_2310_10940.tendsto_kgDiagKernel_nonrel_ratio`,
  `Papers.arxiv_2310_10940.tendsto_kgPairKernel_nonrel_ratio`,
  `Papers.arxiv_2310_10940.spatialNumberDensity`,
  `Papers.arxiv_2310_10940.spatialNumberDensity_coherent_eq_norm_sq_bochnerFourierInv`,
  `Papers.arxiv_2310_10940.norm_sq_numberOpSqrt_lorentzCoherentState`,
  `Papers.arxiv_2310_10940.integral_spatialNumberDensity_eq_total_number`,
  `Papers.arxiv_2310_10940.bochnerPlancherel_conjugate_numberOp`,
  `Papers.arxiv_2310_10940.scalar_field_intended_domain_nonvacuity`: non-relativistic kernel
  limits, Newton–Wigner spatial number density, Bochner–Plancherel total particle number identity,
  operator-level Plancherel invariance of `numberOp`, and joint non-vacuity witness.

## Source correspondence

* `Arxiv_Draft.tex` (`arXiv:2310.10940v1`):
  * Lines 220–223: momentum-space particle density $D_I(\mathbf{p})$.
  * Lines 226–239: spatial Hamiltonian integral $H = \int d^3\mathbf{x}\, \mathcal{H}(\mathbf{x})$
    and spatial energy distribution $\mathcal{E}(\mathbf{x}) = \langle \mathcal{H}(\mathbf{x})
    \rangle$.
  * Lines 240–243: free Klein–Gordon spatial energy density in terms of low-order RDMs.
  * Lines 244–256: non-relativistic limit, Newton–Wigner
    expected spatial particle density $N(\mathbf{x})$, and total number operator integral.

## Formalization Notes

One statement discrepancy in compiled Section 5 of `arXiv:2310.10940v1` is paired with its repaired
statement and compiling counterexamples on genuine carriers:

* **Free Klein–Gordon spatial energy density (Section 5, lines 241–243)**: the compiled display
  omits $\Gamma^{(0,2)}$ and $\frac{1}{2}$ and prints $+\mathbf{p}\cdot\mathbf{k}$ instead of
  $-\mathbf{p}\cdot\mathbf{k}$, making it non-real (`erratum_printed_energy_density_not_real`)
  with nonzero anti-diagonal kernel (`erratum_printed_energy_kernel_anti_diagonal_ne_zero`),
  repaired in `freeScalarEnergyDensity` and `integral_freeScalarEnergyDensity_coherent_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_10940

open Complex Filter MeasureTheory PaperLib.SymmetricFock Set Submodule SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace SchwartzMap Topology

private theorem finrank_momentum3D : Module.finrank ℝ Momentum3D = 3 :=
  finrank_euclideanSpace_fin

private theorem integral_neg_momentum3D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Momentum3D → E) : (∫ p : Momentum3D, f (-p)) = ∫ p : Momentum3D, f p := by
  have h := Measure.integral_comp_smul (volume : Measure Momentum3D) f (-1 : ℝ)
  rw [finrank_momentum3D] at h
  have habs : |((-1 : ℝ) ^ 3)⁻¹| = 1 := by norm_num
  rw [habs, one_smul] at h
  simpa only [neg_one_smul] using h

private theorem inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

private theorem integrable_conj {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : Integrable (fun x ↦ conj (f x)) μ :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp hf

private theorem memLp_conj {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    {p : ℝ≥0∞} (hf : MemLp f p μ) : MemLp (fun x ↦ conj (f x)) p μ :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf

private theorem integrable_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → Momentum3D → E} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → Momentum3D → E} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ x : Momentum3D, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : Momentum3D, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun x : Momentum3D ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integral_add₃ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : Momentum3D → E} (hf : Integrable f volume) (hg : Integrable g volume)
    (hh : Integrable h volume) :
    (∫ x : Momentum3D, f x + g x + h x) =
      (∫ x : Momentum3D, f x) + (∫ x : Momentum3D, g x) + (∫ x : Momentum3D, h x) := by
  have hfg : Integrable (fun x ↦ f x + g x) volume := hf.add hg
  rw [integral_add hfg hh, integral_add hf hg]

/-! ### 1. Momentum Particle Density, Spatial Hamiltonian Integral, and Repaired Energy Density -/

/-- Momentum-space particle density
$D_I(\mathbf{p}) = \frac{1}{(2\pi)^3 (2 E_{\mathbf{p}})} \Gamma^{(1,1)}_{(I,I)}(\mathbf{p};
\mathbf{p})$. -/
def momentumParticleDensity {I : Type*} (m : ℝ)
    (Γ11 : I × I → Momentum3D → Momentum3D → ℂ) (idx : I) (p : Momentum3D) : ℂ :=
  (lorentzWeight m p : ℂ) * Γ11 (idx, idx) p p

theorem momentumParticleDensity_def {I : Type*} (m : ℝ)
    (Γ11 : I × I → Momentum3D → Momentum3D → ℂ) (idx : I) (p : Momentum3D) :
    momentumParticleDensity m Γ11 idx p = (lorentzWeight m p : ℂ) * Γ11 (idx, idx) p p := (rfl)

theorem momentumParticleDensity_coherent (m : ℝ) (α : Momentum3D → ℂ) (p : Momentum3D) :
    momentumParticleDensity m (fun _ q r ↦ conj (α r) * α q) () p =
      ((lorentzWeight m p * ‖α p‖ ^ 2 : ℝ) : ℂ) ∧
    0 ≤ (momentumParticleDensity m (fun _ q r ↦ conj (α r) * α q) () p).re := by
  have heq : momentumParticleDensity m (fun _ q r ↦ conj (α r) * α q) () p =
      ((lorentzWeight m p * ‖α p‖ ^ 2 : ℝ) : ℂ) := by
    rw [momentumParticleDensity_def, mul_comm (conj (α p)), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  refine ⟨heq, ?_⟩
  rw [heq, Complex.ofReal_re]
  exact mul_nonneg (lorentzWeight_nonneg m p) (sq_nonneg _)

/-- Continuous `ℝ`-linear state expectation functional `A ↦ ⟨ρ, A⟩` on `HermitianOp H` induced by
a trace-class state `ρ : HermitianTraceClass H`. -/
def tracePairingRightCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : HermitianTraceClass H) : HermitianOp H →L[ℝ] ℝ :=
  LinearMap.mkContinuous (tracePairing ρ) ‖ρ‖ fun A ↦ by
    simpa only [Real.norm_eq_abs] using abs_tracePairing_le ρ A

@[simp, grind =]
theorem tracePairingRightCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : HermitianTraceClass H) (A : HermitianOp H) :
    tracePairingRightCLM ρ A = tracePairing ρ A := (rfl)

/-- Spatial energy distribution $\mathcal{E}(\mathbf{x}) = \langle \rho, \mathcal{H}(\mathbf{x})
\rangle$ associated with a Hermitian Hamiltonian operator density $\mathcal{H} : \mathbb{R}^3 \to
\mathfrak{g}$ and quantum state $\rho \in \mathfrak{d}$. -/
def spatialEnergyDistribution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (𝓗 : Momentum3D → HermitianOp H) (ρ : HermitianTraceClass H)
    (x : Momentum3D) : ℝ :=
  tracePairing ρ (𝓗 x)

theorem spatialEnergyDistribution_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (𝓗 : Momentum3D → HermitianOp H) (ρ : HermitianTraceClass H) :
    spatialEnergyDistribution 𝓗 ρ = fun x ↦ tracePairing ρ (𝓗 x) := (rfl)

@[simp, grind =]
theorem spatialEnergyDistribution_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (𝓗 : Momentum3D → HermitianOp H) (ρ : HermitianTraceClass H)
    (x : Momentum3D) :
    spatialEnergyDistribution 𝓗 ρ x = tracePairing ρ (𝓗 x) := (rfl)

/-- **Spatial Hamiltonian Expectation Integral Identity**: for any Bochner-integrable Hamiltonian
operator density $\mathcal{H} : \mathbb{R}^3 \to \mathrm{HermitianOp}\; H$ and trace-class state
$\rho : \mathrm{HermitianTraceClass}\; H$, the expectation of $H = \int_{\mathbb{R}^3}
\mathcal{H}(\mathbf{x})\, d^3\mathbf{x}$ equals the spatial integral of $\mathcal{E}(\mathbf{x}) =
\langle \rho, \mathcal{H}(\mathbf{x}) \rangle$. -/
theorem spatialHamiltonian_expectation_integral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : HermitianTraceClass H)
    {𝓗 : Momentum3D → HermitianOp H} (h𝓗 : Integrable 𝓗 volume) :
    tracePairing ρ (∫ x : Momentum3D, 𝓗 x) = ∫ x : Momentum3D, tracePairing ρ (𝓗 x) :=
  ((tracePairingRightCLM ρ).integral_comp_comm h𝓗).symm

/-- Regional energy expectation identity over any spatial region $S \subseteq \mathbb{R}^3$:
$\langle \rho, \int_S \mathcal{H}(\mathbf{x})\, d^3\mathbf{x} \rangle =
\int_S \mathcal{E}(\mathbf{x})\, d^3\mathbf{x}$. -/
theorem setIntegral_spatialEnergyDistribution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : HermitianTraceClass H)
    {𝓗 : Momentum3D → HermitianOp H} {S : Set Momentum3D} (h𝓗 : IntegrableOn 𝓗 S volume) :
    tracePairing ρ (∫ x in S, 𝓗 x) = ∫ x in S, spatialEnergyDistribution 𝓗 ρ x :=
  ((tracePairingRightCLM ρ).integral_comp_comm h𝓗).symm

/-- Klein–Gordon pair-creation/annihilation kernel
$m^2 - E_{\mathbf{p}} E_{\mathbf{k}} - \langle \mathbf{p}, \mathbf{k}\rangle$. -/
def kgPairKernel (m : ℝ) (p k : Momentum3D) : ℝ :=
  m ^ 2 - dispersionEnergy m p * dispersionEnergy m k - ⟪p, k⟫_ℝ

theorem kgPairKernel_def (m : ℝ) (p k : Momentum3D) :
    kgPairKernel m p k = m ^ 2 - dispersionEnergy m p * dispersionEnergy m k - ⟪p, k⟫_ℝ := (rfl)

/-- Klein–Gordon number-conserving kernel
$m^2 + E_{\mathbf{p}} E_{\mathbf{k}} + \langle \mathbf{p}, \mathbf{k}\rangle$. -/
def kgDiagKernel (m : ℝ) (p k : Momentum3D) : ℝ :=
  m ^ 2 + dispersionEnergy m p * dispersionEnergy m k + ⟪p, k⟫_ℝ

theorem kgDiagKernel_def (m : ℝ) (p k : Momentum3D) :
    kgDiagKernel m p k = m ^ 2 + dispersionEnergy m p * dispersionEnergy m k + ⟪p, k⟫_ℝ := (rfl)

@[simp]
theorem kgPairKernel_neg_right (m : ℝ) (p : Momentum3D) : kgPairKernel m p (-p) = 0 := by
  rw [kgPairKernel_def, dispersionEnergy_neg, ← sq, dispersionEnergy_sq, inner_neg_right,
    real_inner_self_eq_norm_sq]
  ring

@[simp]
theorem kgDiagKernel_self (m : ℝ) (p : Momentum3D) :
    kgDiagKernel m p p = 2 * dispersionEnergy m p ^ 2 := by
  rw [kgDiagKernel_def, ← sq, real_inner_self_eq_norm_sq, dispersionEnergy_sq]
  ring

/-- **Repaired Free Klein–Gordon Spatial Energy Density** (normal-ordered expectation of
$\frac{1}{2}:(\pi^2 + \|\nabla\phi\|^2 + m^2 \phi^2):$). -/
def freeScalarEnergyDensity (m : ℝ)
    (Γ20 Γ02 Γ11 : Momentum3D → Momentum3D → ℂ) (x : Momentum3D) : ℂ :=
  ∫ k : Momentum3D, ∫ p : Momentum3D,
    (lorentzWeight m k : ℂ) * (lorentzWeight m p : ℂ) *
      (((kgPairKernel m p k / 2 : ℝ) : ℂ) *
          (Complex.exp ((⟪x, k + p⟫_ℝ : ℂ) * Complex.I) * Γ20 k p +
           Complex.exp (-((⟪x, k + p⟫_ℝ : ℂ) * Complex.I)) * Γ02 k p) +
       (kgDiagKernel m p k : ℂ) *
          Complex.exp (-((⟪x, k - p⟫_ℝ : ℂ) * Complex.I)) * Γ11 p k)

theorem freeScalarEnergyDensity_def (m : ℝ)
    (Γ20 Γ02 Γ11 : Momentum3D → Momentum3D → ℂ) (x : Momentum3D) :
    freeScalarEnergyDensity m Γ20 Γ02 Γ11 x =
      ∫ k : Momentum3D, ∫ p : Momentum3D,
        (lorentzWeight m k : ℂ) * (lorentzWeight m p : ℂ) *
          (((kgPairKernel m p k / 2 : ℝ) : ℂ) *
              (Complex.exp ((⟪x, k + p⟫_ℝ : ℂ) * Complex.I) * Γ20 k p +
               Complex.exp (-((⟪x, k + p⟫_ℝ : ℂ) * Complex.I)) * Γ02 k p) +
           (kgDiagKernel m p k : ℂ) *
              Complex.exp (-((⟪x, k - p⟫_ℝ : ℂ) * Complex.I)) * Γ11 p k) := (rfl)

/-- Classical real Klein–Gordon field amplitude $\phi_{\mathrm{cl}}(\mathbf{x})$ of a coherent
state. -/
def kgClassicalField (m : ℝ) (α : Momentum3D → ℂ) (x : Momentum3D) : ℝ :=
  2 * (∫ p : Momentum3D,
    (lorentzWeight m p : ℂ) * Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) * α p).re

theorem kgClassicalField_def (m : ℝ) (α : Momentum3D → ℂ) (x : Momentum3D) :
    kgClassicalField m α x =
      2 * (∫ p : Momentum3D,
        (lorentzWeight m p : ℂ) * Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) * α p).re := (rfl)

/-- Classical real Klein–Gordon conjugate momentum amplitude $\pi_{\mathrm{cl}}(\mathbf{x})$. -/
def kgClassicalMomentum (m : ℝ) (α : Momentum3D → ℂ) (x : Momentum3D) : ℝ :=
  2 * (∫ p : Momentum3D,
    (lorentzWeight m p : ℂ) * (-Complex.I * (dispersionEnergy m p : ℂ)) *
      Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) * α p).re

theorem kgClassicalMomentum_def (m : ℝ) (α : Momentum3D → ℂ) (x : Momentum3D) :
    kgClassicalMomentum m α x =
      2 * (∫ p : Momentum3D,
        (lorentzWeight m p : ℂ) * (-Complex.I * (dispersionEnergy m p : ℂ)) *
          Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) * α p).re := (rfl)

/-- Classical real Klein–Gordon spatial gradient component $\partial_{x_j}
\phi_{\mathrm{cl}}(\mathbf{x})$. -/
def kgClassicalGrad (m : ℝ) (α : Momentum3D → ℂ) (x : Momentum3D) (j : Fin 3) : ℝ :=
  2 * (∫ p : Momentum3D,
    (lorentzWeight m p : ℂ) * (Complex.I * (p j : ℂ)) *
      Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) * α p).re

theorem kgClassicalGrad_def (m : ℝ) (α : Momentum3D → ℂ) (x : Momentum3D) (j : Fin 3) :
    kgClassicalGrad m α x j =
      2 * (∫ p : Momentum3D,
        (lorentzWeight m p : ℂ) * (Complex.I * (p j : ℂ)) *
          Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) * α p).re := (rfl)

private theorem integrable_lorentz_poly {m : ℝ} (hm : 0 < m) (α : 𝓢(Momentum3D, ℂ))
    {w : Momentum3D → ℂ} (hw_cont : Continuous w) {C : ℝ}
    (hw_bound : ∀ p, ‖w p‖ ≤ C * (1 + ‖p‖)) :
    Integrable (fun p : Momentum3D ↦ (lorentzWeight m p : ℂ) * w p * α p) volume := by
  let M : ℝ := ((2 * Real.pi) ^ 3 * (2 * m))⁻¹ * C
  have h1 : Integrable (fun p : Momentum3D ↦ ‖p‖ * ‖α p‖) volume := by
    simpa [norm_iteratedFDeriv_zero] using
      α.integrable_pow_mul_norm_iteratedFDeriv (μ := volume) 1 0
  have hcont : Continuous (fun p : Momentum3D ↦ (lorentzWeight m p : ℂ) * w p * α p) := by
    have hL := continuous_lorentzWeight hm
    fun_prop
  refine ((α.integrable.norm.add h1).const_mul M).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (lorentzWeight_nonneg m p)]
  have hprod : lorentzWeight m p * ‖w p‖ ≤ ((2 * Real.pi) ^ 3 * (2 * m))⁻¹ * (C * (1 + ‖p‖)) :=
    mul_le_mul (lorentzWeight_le hm p) (hw_bound p) (norm_nonneg _) (by positivity)
  calc
    lorentzWeight m p * ‖w p‖ * ‖α p‖
      ≤ ((2 * Real.pi) ^ 3 * (2 * m))⁻¹ * (C * (1 + ‖p‖)) * ‖α p‖ :=
          mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
    _ = M * ((fun x ↦ ‖α x‖) + fun p ↦ ‖p‖ * ‖α p‖) p := by
          simp only [Pi.add_apply, M]; ring

private theorem memLp_lorentz_poly {m : ℝ} (hm : 0 < m) (α : 𝓢(Momentum3D, ℂ))
    {w : Momentum3D → ℂ} (hw_cont : Continuous w) {C : ℝ}
    (hw_bound : ∀ p, ‖w p‖ ≤ C * (1 + ‖p‖)) :
    MemLp (fun p : Momentum3D ↦ (lorentzWeight m p : ℂ) * w p * α p) 2 volume := by
  have hcont : Continuous (fun p : Momentum3D ↦ (lorentzWeight m p : ℂ) * w p * α p) := by
    have hL := continuous_lorentzWeight hm
    fun_prop
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  let M : ℝ := (((2 * Real.pi) ^ 3 * (2 * m))⁻¹ * C) ^ 2 * 2
  have h0 : Integrable (fun p : Momentum3D ↦ ‖α p‖ ^ 2) volume := by
    simpa using α.integrable_norm_pow_mul_norm_sq (μ := volume) 0
  have h2 : Integrable (fun p : Momentum3D ↦ ‖p‖ ^ 2 * ‖α p‖ ^ 2) volume := by
    simpa using α.integrable_norm_pow_mul_norm_sq (μ := volume) 2
  refine ((h0.add h2).const_mul M).mono' ((continuous_norm.comp hcont).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (lorentzWeight_nonneg m p)]
  have hprod : lorentzWeight m p * ‖w p‖ ≤ ((2 * Real.pi) ^ 3 * (2 * m))⁻¹ * (C * (1 + ‖p‖)) :=
    mul_le_mul (lorentzWeight_le hm p) (hw_bound p) (norm_nonneg _) (by positivity)
  have h1 : lorentzWeight m p * ‖w p‖ * ‖α p‖ ≤
      ((2 * Real.pi) ^ 3 * (2 * m))⁻¹ * C * (1 + ‖p‖) * ‖α p‖ := by
    calc
      lorentzWeight m p * ‖w p‖ * ‖α p‖
        ≤ ((2 * Real.pi) ^ 3 * (2 * m))⁻¹ * (C * (1 + ‖p‖)) * ‖α p‖ :=
            mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      _ = _ := by ring
  have h2sq : (1 + ‖p‖) ^ 2 ≤ 2 * (1 + ‖p‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖p‖)]
  calc
    (lorentzWeight m p * ‖w p‖ * ‖α p‖) ^ 2
      ≤ (((2 * Real.pi) ^ 3 * (2 * m))⁻¹ * C * (1 + ‖p‖) * ‖α p‖) ^ 2 :=
          pow_le_pow_left₀
            (mul_nonneg (mul_nonneg (lorentzWeight_nonneg m p) (norm_nonneg _)) (norm_nonneg _))
            h1 2
    _ = (((2 * Real.pi) ^ 3 * (2 * m))⁻¹ * C) ^ 2 * (1 + ‖p‖) ^ 2 * ‖α p‖ ^ 2 := by ring
    _ ≤ (((2 * Real.pi) ^ 3 * (2 * m))⁻¹ * C) ^ 2 * (2 * (1 + ‖p‖ ^ 2)) * ‖α p‖ ^ 2 := by
          gcongr
    _ = M * ((fun p ↦ ‖α p‖ ^ 2) + fun p ↦ ‖p‖ ^ 2 * ‖α p‖ ^ 2) p := by
          simp only [Pi.add_apply, M]; ring

private theorem complex_two_re_sq_div_two (z : ℂ) :
    (((2 * z.re) ^ 2 / 2 : ℝ) : ℂ) = (z ^ 2 + conj z ^ 2) / 2 + conj z * z := by
  apply Complex.ext <;> simp [sq] <;> ring

private theorem inner_prod_split (F G : Momentum3D → ℂ) :
    (∫ k : Momentum3D, ∫ p : Momentum3D, F k * G p) =
      (∫ k : Momentum3D, F k) * (∫ p : Momentum3D, G p) := by
  simp_rw [integral_const_mul, integral_mul_const]

private theorem double_integral_re_sq_div_two {F : Momentum3D → ℂ} (hF : Integrable F volume) :
    (∫ k : Momentum3D, ∫ p : Momentum3D,
        ((F k * F p + conj (F k) * conj (F p)) / 2 + conj (F k) * F p)) =
      (((2 * (∫ p, F p).re) ^ 2 / 2 : ℝ) : ℂ) := by
  rw [complex_two_re_sq_div_two]
  have hFc := integrable_conj hF
  have hinner : ∀ k : Momentum3D,
      (∫ p : Momentum3D, ((F k * F p + conj (F k) * conj (F p)) / 2 + conj (F k) * F p)) =
        F k * (∫ p, F p) / 2 + conj (F k) * (∫ p, conj (F p)) / 2 +
          conj (F k) * (∫ p, F p) := fun k ↦ by
    have hrew : (fun p ↦ ((F k * F p + conj (F k) * conj (F p)) / 2 + conj (F k) * F p)) =
        fun p ↦ F k * F p / 2 + conj (F k) * conj (F p) / 2 + conj (F k) * F p := by
      ext p; ring
    rw [hrew, integral_add₃ ((hF.const_mul (F k)).div_const 2)
        ((hFc.const_mul (conj (F k))).div_const 2) (hF.const_mul (conj (F k))),
      integral_div, integral_div, integral_const_mul, integral_const_mul, integral_const_mul]
  simp_rw [hinner]
  rw [integral_add₃ ((hF.mul_const _).div_const 2) ((hFc.mul_const _).div_const 2)
      (hFc.mul_const _),
    integral_div, integral_div, integral_mul_const, integral_mul_const, integral_mul_const,
    integral_conj]
  ring

private theorem integrable_re_sq_kernel_outer {F : Momentum3D → ℂ} (hF : Integrable F volume) :
    Integrable (fun k ↦ ∫ p : Momentum3D,
        ((F k * F p + conj (F k) * conj (F p)) / 2 + conj (F k) * F p)) volume := by
  have hFc := integrable_conj hF
  have hinner : ∀ k : Momentum3D,
      (∫ p : Momentum3D, ((F k * F p + conj (F k) * conj (F p)) / 2 + conj (F k) * F p)) =
        F k * (∫ p, F p) / 2 + conj (F k) * (∫ p, conj (F p)) / 2 +
          conj (F k) * (∫ p, F p) := fun k ↦ by
    have hrew : (fun p ↦ ((F k * F p + conj (F k) * conj (F p)) / 2 + conj (F k) * F p)) =
        fun p ↦ F k * F p / 2 + conj (F k) * conj (F p) / 2 + conj (F k) * F p := by
      ext p; ring
    rw [hrew, integral_add₃ ((hF.const_mul (F k)).div_const 2)
        ((hFc.const_mul (conj (F k))).div_const 2) (hF.const_mul (conj (F k))),
      integral_div, integral_div, integral_const_mul, integral_const_mul, integral_const_mul]
  simp_rw [hinner]
  exact (((hF.mul_const _).div_const 2).add ((hFc.mul_const _).div_const 2)).add (hFc.mul_const _)

private theorem integrable_re_sq_kernel_inner {F : Momentum3D → ℂ} (hF : Integrable F volume)
    (k : Momentum3D) :
    Integrable (fun p ↦ ((F k * F p + conj (F k) * conj (F p)) / 2 + conj (F k) * F p)) volume := by
  have hFc := integrable_conj hF
  have hrew : (fun p ↦ ((F k * F p + conj (F k) * conj (F p)) / 2 + conj (F k) * F p)) =
      fun p ↦ (F k * F p / 2 + conj (F k) * conj (F p) / 2) + conj (F k) * F p := by ext p; ring
  rw [hrew]
  exact (((hF.const_mul (F k)).div_const 2).add ((hFc.const_mul (conj (F k))).div_const 2)).add
    (hF.const_mul (conj (F k)))

/-- **Exact Classical Field Decomposition of Repaired Free Klein–Gordon Energy Density**:
on any Schwartz coherent state $\alpha$ ($m > 0$),
$$\mathcal{E}_{\mathrm{free}}(\mathbf{x}) = \frac{1}{2}\Big(\pi_{\mathrm{cl}}(\mathbf{x})^2 +
\sum_{j=0}^2 (\partial_{x_j}\phi_{\mathrm{cl}}(\mathbf{x}))^2 +
m^2 \phi_{\mathrm{cl}}(\mathbf{x})^2\Big) \in \mathbb{R}_{\ge 0}.$$ -/
theorem freeScalarEnergyDensity_coherent_eq_classical {m : ℝ} (hm : 0 < m)
    (α : 𝓢(Momentum3D, ℂ)) (x : Momentum3D) :
    freeScalarEnergyDensity m
        (fun k p ↦ α k * α p) (fun k p ↦ conj (α k) * conj (α p))
        (fun p k ↦ conj (α k) * α p) x =
      (((kgClassicalMomentum m α x ^ 2 +
          (∑ j : Fin 3, kgClassicalGrad m α x j ^ 2) +
          m ^ 2 * kgClassicalField m α x ^ 2) / 2 : ℝ) : ℂ) := by
  let A : Momentum3D → ℂ := fun p ↦
    (lorentzWeight m p : ℂ) * Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) * α p
  let B : Momentum3D → ℂ := fun p ↦
    (lorentzWeight m p : ℂ) * (-Complex.I * (dispersionEnergy m p : ℂ)) *
      Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) * α p
  let G : Fin 3 → Momentum3D → ℂ := fun j p ↦
    (lorentzWeight m p : ℂ) * (Complex.I * (p j : ℂ)) *
      Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) * α p
  have hA_int : Integrable A volume :=
    integrable_lorentz_poly hm α (w := fun p ↦ Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I))
      (C := 1) (by fun_prop) fun p ↦ by
        rw [Complex.norm_exp_ofReal_mul_I, one_mul]; linarith [norm_nonneg p]
  have hB_int : Integrable B volume := by
    have hEq : B = fun p ↦ (lorentzWeight m p : ℂ) *
        ((-Complex.I * (dispersionEnergy m p : ℂ)) *
          Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I)) * α p := by ext p; dsimp [B]; ring
    rw [hEq]
    refine integrable_lorentz_poly hm α (C := max 1 |m|)
      (by have hE := continuous_dispersionEnergy m; fun_prop) fun p ↦ ?_
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (dispersionEnergy_nonneg m p), Complex.norm_exp_ofReal_mul_I, mul_one]
    have hE := dispersionEnergy_le_norm_add_abs m p
    nlinarith [le_max_left (1 : ℝ) |m|, le_max_right (1 : ℝ) |m|, norm_nonneg p, abs_nonneg m]
  have hG_int : ∀ j : Fin 3, Integrable (G j) volume := fun j ↦ by
    have hEq : G j = fun p ↦ (lorentzWeight m p : ℂ) *
        ((Complex.I * (p j : ℂ)) * Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I)) * α p := by
      ext p; dsimp [G]; ring
    rw [hEq]
    refine integrable_lorentz_poly hm α (C := 1) (by fun_prop) fun p ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, mul_one, one_mul]
    have hcoord : ‖p j‖ ≤ ‖p‖ := PiLp.norm_apply_le p j
    rw [Real.norm_eq_abs] at hcoord ⊢
    linarith
  have hsplit : (((kgClassicalMomentum m α x ^ 2 +
      (∑ j : Fin 3, kgClassicalGrad m α x j ^ 2) +
      m ^ 2 * kgClassicalField m α x ^ 2) / 2 : ℝ) : ℂ) =
      (((2 * (∫ p, B p).re) ^ 2 / 2 : ℝ) : ℂ) +
      (∑ j : Fin 3, (((2 * (∫ p, G j p).re) ^ 2 / 2 : ℝ) : ℂ)) +
      (m ^ 2 : ℂ) * (((2 * (∫ p, A p).re) ^ 2 / 2 : ℝ) : ℂ) := by
    rw [kgClassicalMomentum_def, kgClassicalField_def]
    simp_rw [kgClassicalGrad_def]
    have hsum : (∑ j : Fin 3, (2 * (∫ p, G j p).re) ^ 2 / 2) =
        (∑ j : Fin 3, (2 * (∫ p, G j p).re) ^ 2) / 2 := (Finset.sum_div _ _ _).symm
    have hR : ((2 * (∫ p, B p).re) ^ 2 + (∑ j : Fin 3, (2 * (∫ p, G j p).re) ^ 2) +
        m ^ 2 * (2 * (∫ p, A p).re) ^ 2) / 2 =
        (2 * (∫ p, B p).re) ^ 2 / 2 + (∑ j : Fin 3, (2 * (∫ p, G j p).re) ^ 2 / 2) +
        m ^ 2 * ((2 * (∫ p, A p).re) ^ 2 / 2) := by rw [hsum]; ring
    dsimp only [A, B, G] at hR
    rw [hR]
    push_cast
    rfl
  rw [hsplit, ← double_integral_re_sq_div_two hB_int, ← double_integral_re_sq_div_two hA_int]
  simp_rw [← fun j ↦ double_integral_re_sq_div_two (hG_int j)]
  rw [← integral_const_mul,
    ← integral_finset_sum_aux Finset.univ (fun j _ ↦ integrable_re_sq_kernel_outer (hG_int j)),
    ← integral_add₃ (integrable_re_sq_kernel_outer hB_int)
      (integrable_finset_sum_aux Finset.univ
        (fun j _ ↦ integrable_re_sq_kernel_outer (hG_int j)))
      ((integrable_re_sq_kernel_outer hA_int).const_mul ((m : ℂ) ^ 2)),
    freeScalarEnergyDensity_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [← integral_const_mul,
    ← integral_finset_sum_aux Finset.univ (fun j _ ↦ integrable_re_sq_kernel_inner (hG_int j) k),
    ← integral_add₃ (integrable_re_sq_kernel_inner hB_int k)
      (integrable_finset_sum_aux Finset.univ
        (fun j _ ↦ integrable_re_sq_kernel_inner (hG_int j) k))
      ((integrable_re_sq_kernel_inner hA_int k).const_mul ((m : ℂ) ^ 2))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  have hdot : (∑ j : Fin 3, (p j : ℂ) * (k j : ℂ)) = (⟪p, k⟫_ℝ : ℂ) := by
    rw [PiLp.inner_apply]; simp [mul_comm]
  have hexp_add : Complex.exp ((⟪x, k + p⟫_ℝ : ℂ) * Complex.I) =
      Complex.exp ((⟪x, k⟫_ℝ : ℂ) * Complex.I) * Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, inner_add_right]; push_cast; ring_nf
  have hexp_neg : Complex.exp (-((⟪x, k + p⟫_ℝ : ℂ) * Complex.I)) =
      conj (Complex.exp ((⟪x, k⟫_ℝ : ℂ) * Complex.I)) *
        conj (Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add, inner_add_right]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring_nf
  have hexp_sub : Complex.exp (-((⟪x, k - p⟫_ℝ : ℂ) * Complex.I)) =
      conj (Complex.exp ((⟪x, k⟫_ℝ : ℂ) * Complex.I)) *
        Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj, ← Complex.exp_add, inner_sub_right]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring_nf
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hsum_G : (∑ j : Fin 3,
      ((G j k * G j p + conj (G j k) * conj (G j p)) / 2 + conj (G j k) * G j p)) =
      (lorentzWeight m k : ℂ) * (lorentzWeight m p : ℂ) * (⟪p, k⟫_ℝ : ℂ) *
        (-((Complex.exp ((⟪x, k⟫_ℝ : ℂ) * Complex.I) * Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) *
            (α k * α p) +
          conj (Complex.exp ((⟪x, k⟫_ℝ : ℂ) * Complex.I)) *
            conj (Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I)) * (conj (α k) * conj (α p))) / 2) +
          conj (Complex.exp ((⟪x, k⟫_ℝ : ℂ) * Complex.I)) *
            Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) * (conj (α k) * α p)) := by
    rw [← hdot, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [G]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    linear_combination
      (-(lorentzWeight m k : ℂ) * (lorentzWeight m p : ℂ) * (p j : ℂ) * (k j : ℂ) *
        (Complex.exp ((⟪x, k⟫_ℝ : ℂ) * Complex.I) * Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) *
          (α k * α p) +
        conj (Complex.exp ((⟪x, k⟫_ℝ : ℂ) * Complex.I)) *
          conj (Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I)) * (conj (α k) * conj (α p))) / 2 +
      (lorentzWeight m k : ℂ) * (lorentzWeight m p : ℂ) * (p j : ℂ) * (k j : ℂ) *
        conj (Complex.exp ((⟪x, k⟫_ℝ : ℂ) * Complex.I)) *
        Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) * (conj (α k) * α p)) * (-hI2)
  rw [hsum_G, hexp_add, hexp_neg, hexp_sub, kgPairKernel_def, kgDiagKernel_def]
  dsimp only [A, B]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Real-valuedness and point-wise nonnegativity of the repaired free Klein–Gordon energy density
on every Schwartz coherent state. -/
theorem freeScalarEnergyDensity_coherent_im_zero_and_nonneg {m : ℝ} (hm : 0 < m)
    (α : 𝓢(Momentum3D, ℂ)) (x : Momentum3D) :
    (freeScalarEnergyDensity m
        (fun k p ↦ α k * α p) (fun k p ↦ conj (α k) * conj (α p))
        (fun p k ↦ conj (α k) * α p) x).im = 0 ∧
    0 ≤ (freeScalarEnergyDensity m
        (fun k p ↦ α k * α p) (fun k p ↦ conj (α k) * conj (α p))
        (fun p k ↦ conj (α k) * α p) x).re := by
  rw [freeScalarEnergyDensity_coherent_eq_classical hm α x, Complex.ofReal_im, Complex.ofReal_re]
  have hsum : 0 ≤ ∑ j : Fin 3, kgClassicalGrad m α x j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ⟨rfl, by positivity⟩

private theorem real_integral_two_re_bochnerFourierInv_sq {f : Momentum3D → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∫ x : Momentum3D, (2 * (bochnerFourierInv f x).re) ^ 2 =
      2 * (∫ p : Momentum3D, ‖f p‖ ^ 2) + 2 * (∫ p : Momentum3D, f (-p) * f p).re := by
  have hF_mem : MemLp (bochnerFourierInv f) 2 volume := by
    rw [show bochnerFourierInv f = fun x ↦ bochnerFourier f (-x) from
      funext (bochnerFourierInv_eq_bochnerFourier_neg f)]
    simpa using (hf.memLp_bochnerFourier_two hf₂).unitaryDilate (c := (-1 : ℝ)) (by norm_num)
  have hF_sq_int : Integrable (fun x : Momentum3D ↦ ‖bochnerFourierInv f x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hF_mem.aestronglyMeasurable).mp hF_mem
  have hF_neg_mem : MemLp (fun p : Momentum3D ↦ conj (f (-p))) 2 volume :=
    memLp_conj (show MemLp (fun p : Momentum3D ↦ f (-p)) 2 volume by
      simpa using hf₂.unitaryDilate (c := (-1 : ℝ)) (by norm_num))
  have hF_neg_int : Integrable (fun p : Momentum3D ↦ conj (f (-p))) volume :=
    integrable_conj ((hf.comp_smul (show (-1 : ℝ) ≠ 0 by norm_num)).congr
      (Filter.Eventually.of_forall fun p ↦ by dsimp only; rw [neg_one_smul]))
  have hconj_bf : ∀ ξ : Momentum3D,
      bochnerFourier (fun p : Momentum3D ↦ conj (f (-p))) ξ = conj (bochnerFourier f ξ) := by
    intro ξ
    rw [bochnerFourier_def, bochnerFourier_def, Complex.real_smul, Complex.real_smul, map_mul,
      Complex.conj_ofReal, ← integral_conj]
    congr 1
    rw [← integral_neg_momentum3D]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    simp only [smul_eq_mul, neg_neg, map_mul, ← Complex.exp_conj,
      inner_neg_left, map_neg, Complex.conj_ofReal, Complex.conj_I]
    congr 2
    push_cast
    ring
  have hnorm_bf : ∫ x : Momentum3D, ‖bochnerFourierInv f x‖ ^ 2 = ∫ p : Momentum3D, ‖f p‖ ^ 2 := by
    calc
      (∫ x : Momentum3D, ‖bochnerFourierInv f x‖ ^ 2)
        = ∫ x : Momentum3D, ‖bochnerFourier f (-x)‖ ^ 2 :=
            integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
              dsimp only; rw [bochnerFourierInv_eq_bochnerFourier_neg])
      _ = ∫ x : Momentum3D, ‖bochnerFourier f x‖ ^ 2 :=
            integral_neg_momentum3D (fun x ↦ ‖bochnerFourier f x‖ ^ 2)
      _ = ∫ p : Momentum3D, ‖f p‖ ^ 2 := hf.integral_norm_sq_bochnerFourier_eq hf₂
  have hsq_bf : ∫ x : Momentum3D, (bochnerFourierInv f x) ^ 2 =
      ∫ p : Momentum3D, f (-p) * f p := by
    have hL : (∫ ξ : Momentum3D,
        ⟪bochnerFourier (fun p ↦ conj (f (-p))) ξ, bochnerFourier f ξ⟫_ℂ) =
        ∫ x : Momentum3D, (bochnerFourierInv f x) ^ 2 := by
      rw [← integral_neg_momentum3D]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hconj_bf (-x), RCLike.inner_apply, Complex.conj_conj,
        ← bochnerFourierInv_eq_bochnerFourier_neg, sq]
    have hR : (∫ p : Momentum3D, ⟪conj (f (-p)), f p⟫_ℂ) = ∫ p : Momentum3D, f (-p) * f p :=
      integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
        dsimp only; rw [RCLike.inner_apply, Complex.conj_conj, mul_comm])
    rw [← hL, ← hR]
    exact Integrable.integral_inner_bochnerFourier_eq hF_neg_int hF_neg_mem hf hf₂
  have hF_sq_c_int : Integrable (fun x : Momentum3D ↦ (bochnerFourierInv f x) ^ 2) volume :=
    hF_sq_int.mono' (hF_mem.aestronglyMeasurable.pow 2)
      (Filter.Eventually.of_forall fun x ↦ by rw [norm_pow])
  have hF_sq_re_int :
      Integrable (fun x : Momentum3D ↦ ((bochnerFourierInv f x) ^ 2).re) volume :=
    Complex.reCLM.integrable_comp hF_sq_c_int
  have hre_eq : (∫ x : Momentum3D, ((bochnerFourierInv f x) ^ 2).re) =
      (∫ x : Momentum3D, (bochnerFourierInv f x) ^ 2).re :=
    Complex.reCLM.integral_comp_comm hF_sq_c_int
  have hpt : ∀ x : Momentum3D,
      (2 * (bochnerFourierInv f x).re) ^ 2 =
        2 * ‖bochnerFourierInv f x‖ ^ 2 + 2 * ((bochnerFourierInv f x) ^ 2).re := fun x ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sq, Complex.mul_re]
    ring
  simp_rw [hpt]
  rw [integral_add (hF_sq_int.const_mul 2) (hF_sq_re_int.const_mul 2),
    integral_const_mul, integral_const_mul, hre_eq, hnorm_bf, hsq_bf]

private theorem integrable_two_re_bochnerFourierInv_sq {f : Momentum3D → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    Integrable (fun x : Momentum3D ↦ (2 * (bochnerFourierInv f x).re) ^ 2) volume := by
  have hF_mem : MemLp (bochnerFourierInv f) 2 volume := by
    rw [show bochnerFourierInv f = fun x ↦ bochnerFourier f (-x) from
      funext (bochnerFourierInv_eq_bochnerFourier_neg f)]
    simpa using (hf.memLp_bochnerFourier_two hf₂).unitaryDilate (c := (-1 : ℝ)) (by norm_num)
  have hsq := (memLp_two_iff_integrable_sq_norm hF_mem.aestronglyMeasurable).mp hF_mem
  have hmeas : AEStronglyMeasurable
      (fun x : Momentum3D ↦ (2 * (bochnerFourierInv f x).re) ^ 2) volume :=
    ((Complex.reCLM.continuous.comp_aestronglyMeasurable hF_mem.aestronglyMeasurable).const_mul
      2).pow 2
  refine (hsq.const_mul 4).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hle := pow_le_pow_left₀ (abs_nonneg _)
    (Complex.abs_re_le_norm (bochnerFourierInv f x)) 2
  rw [sq_abs] at hle
  exact mul_le_mul_of_nonneg_left hle (by positivity)

private theorem integrable_neg_mul_of_memLp {f : Momentum3D → ℂ} (hf₂ : MemLp f 2 volume) :
    Integrable (fun p : Momentum3D ↦ f (-p) * f p) volume :=
  (show MemLp (fun p : Momentum3D ↦ f (-p)) 2 volume by
    simpa using hf₂.unitaryDilate (c := (-1 : ℝ)) (by norm_num)).integrable_mul hf₂

/-- **Total Free Klein–Gordon Spatial Energy Identity**: integrating the repaired spatial energy
density over $\mathbb{R}^3$ reproduces the exact free Hamiltonian expectation via
Bochner–Plancherel. -/
theorem integral_freeScalarEnergyDensity_coherent_eq {m : ℝ} (hm : 0 < m)
    (α : 𝓢(Momentum3D, ℂ)) :
    (∫ x : Momentum3D,
      (freeScalarEnergyDensity m
        (fun k p ↦ α k * α p) (fun k p ↦ conj (α k) * conj (α p))
        (fun p k ↦ conj (α k) * α p) x).re) =
      ∫ p : Momentum3D, lorentzWeight m p * dispersionEnergy m p * ‖α p‖ ^ 2 := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let c : ℝ := (2 * Real.pi) ^ ((3 : ℝ) / 2)
  have hc_sq : c ^ 2 = (2 * Real.pi) ^ 3 := by
    dsimp [c]
    rw [← Real.rpow_natCast ((2 * Real.pi) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hpi_pos.le]
    norm_num
  have hscale_inv : (2 * Real.pi) ^ (-(3 : ℝ) / 2) * c = 1 := by
    dsimp [c]
    rw [← Real.rpow_add hpi_pos, show -(3 : ℝ) / 2 + (3 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  let fA : Momentum3D → ℂ := fun p ↦ (lorentzWeight m p : ℂ) * (1 : ℂ) * α p
  let fB : Momentum3D → ℂ := fun p ↦
    (lorentzWeight m p : ℂ) * (-Complex.I * (dispersionEnergy m p : ℂ)) * α p
  let fG : Fin 3 → Momentum3D → ℂ := fun j p ↦
    (lorentzWeight m p : ℂ) * (Complex.I * (p j : ℂ)) * α p
  have hwB : ∀ p : Momentum3D, ‖-Complex.I * (dispersionEnergy m p : ℂ)‖ ≤
      max 1 |m| * (1 + ‖p‖) := fun p ↦ by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (dispersionEnergy_nonneg m p)]
    have hE := dispersionEnergy_le_norm_add_abs m p
    nlinarith [le_max_left (1 : ℝ) |m|, le_max_right (1 : ℝ) |m|, norm_nonneg p, abs_nonneg m]
  have hwG : ∀ (j : Fin 3) (p : Momentum3D), ‖Complex.I * (p j : ℂ)‖ ≤ 1 * (1 + ‖p‖) :=
    fun j p ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, one_mul]
      have hcoord : ‖p j‖ ≤ ‖p‖ := PiLp.norm_apply_le p j
      rw [Real.norm_eq_abs] at hcoord ⊢
      linarith
  have hwA : ∀ p : Momentum3D, ‖(1 : ℂ)‖ ≤ 1 * (1 + ‖p‖) := fun p ↦ by
    rw [norm_one, one_mul]; linarith [norm_nonneg p]
  have hfA_int : Integrable fA volume :=
    integrable_lorentz_poly hm α (w := fun _ ↦ (1 : ℂ)) (C := 1) continuous_const hwA
  have hfA_mem : MemLp fA 2 volume :=
    memLp_lorentz_poly hm α (w := fun _ ↦ (1 : ℂ)) (C := 1) continuous_const hwA
  have hfB_int : Integrable fB volume :=
    integrable_lorentz_poly hm α (by have := continuous_dispersionEnergy m; fun_prop) hwB
  have hfB_mem : MemLp fB 2 volume :=
    memLp_lorentz_poly hm α (by have := continuous_dispersionEnergy m; fun_prop) hwB
  have hfG_int : ∀ j : Fin 3, Integrable (fG j) volume := fun j ↦
    integrable_lorentz_poly hm α (by fun_prop) (hwG j)
  have hfG_mem : ∀ j : Fin 3, MemLp (fG j) 2 volume := fun j ↦
    memLp_lorentz_poly hm α (by fun_prop) (hwG j)
  have hrel : ∀ (f : Momentum3D → ℂ) (x : Momentum3D),
      (∫ p : Momentum3D, Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) * f p) =
        (c : ℂ) * bochnerFourierInv f x := fun f x ↦ by
    rw [bochnerFourierInv_def, finrank_momentum3D]
    simp only [Nat.cast_ofNat, Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_comm c, hscale_inv, Complex.ofReal_one, one_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
      dsimp only; rw [real_inner_comm x p])
  have hcl_phi : ∀ x, kgClassicalField m α x = c * (2 * (bochnerFourierInv fA x).re) := fun x ↦ by
    rw [kgClassicalField_def]
    have hi : (∫ p, (lorentzWeight m p : ℂ) * Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) * α p) =
        (c : ℂ) * bochnerFourierInv fA x := by
      rw [← hrel fA x]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by dsimp [fA]; ring)
    rw [hi, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hcl_pi : ∀ x, kgClassicalMomentum m α x = c * (2 * (bochnerFourierInv fB x).re) :=
    fun x ↦ by
      rw [kgClassicalMomentum_def]
      have hi : (∫ p, (lorentzWeight m p : ℂ) * (-Complex.I * (dispersionEnergy m p : ℂ)) *
          Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) * α p) =
          (c : ℂ) * bochnerFourierInv fB x := by
        rw [← hrel fB x]
        exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by dsimp [fB]; ring)
      rw [hi, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
  have hcl_grad : ∀ j x, kgClassicalGrad m α x j = c * (2 * (bochnerFourierInv (fG j) x).re) :=
    fun j x ↦ by
      rw [kgClassicalGrad_def]
      have hi : (∫ p, (lorentzWeight m p : ℂ) * (Complex.I * (p j : ℂ)) *
          Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) * α p) =
          (c : ℂ) * bochnerFourierInv (fG j) x := by
        rw [← hrel (fG j) x]
        exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by dsimp [fG]; ring)
      rw [hi, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
  have hI_pi := (integrable_two_re_bochnerFourierInv_sq hfB_int hfB_mem).const_mul (c ^ 2)
  have hI_grad : ∀ j : Fin 3,
      Integrable (fun x ↦ c ^ 2 * (2 * (bochnerFourierInv (fG j) x).re) ^ 2) volume :=
    fun j ↦ (integrable_two_re_bochnerFourierInv_sq (hfG_int j) (hfG_mem j)).const_mul (c ^ 2)
  have hI_phi :=
    ((integrable_two_re_bochnerFourierInv_sq hfA_int hfA_mem).const_mul (c ^ 2)).const_mul (m ^ 2)
  have hpt : (fun x : Momentum3D ↦
      (freeScalarEnergyDensity m
        (fun k p ↦ α k * α p) (fun k p ↦ conj (α k) * conj (α p))
        (fun p k ↦ conj (α k) * α p) x).re) =
      fun x ↦ ((c ^ 2 * (2 * (bochnerFourierInv fB x).re) ^ 2 +
        (∑ j : Fin 3, c ^ 2 * (2 * (bochnerFourierInv (fG j) x).re) ^ 2)) +
        m ^ 2 * (c ^ 2 * (2 * (bochnerFourierInv fA x).re) ^ 2)) / 2 := by
    ext x
    rw [freeScalarEnergyDensity_coherent_eq_classical hm α x, Complex.ofReal_re,
      hcl_pi x, hcl_phi x]
    simp_rw [hcl_grad, mul_pow]
  rw [hpt, integral_div,
    integral_add₃ hI_pi (integrable_finset_sum_aux Finset.univ fun j _ ↦ hI_grad j) hI_phi,
    integral_finset_sum_aux Finset.univ (fun j _ ↦ hI_grad j),
    integral_const_mul, integral_const_mul, integral_const_mul]
  simp_rw [integral_const_mul, real_integral_two_re_bochnerFourierInv_sq hfB_int hfB_mem,
    real_integral_two_re_bochnerFourierInv_sq hfA_int hfA_mem,
    fun j ↦ real_integral_two_re_bochnerFourierInv_sq (hfG_int j) (hfG_mem j)]
  have hpair_B := integrable_neg_mul_of_memLp hfB_mem
  have hpair_A := integrable_neg_mul_of_memLp hfA_mem
  have hpair_G : ∀ j : Fin 3, Integrable (fun p ↦ fG j (-p) * fG j p) volume :=
    fun j ↦ integrable_neg_mul_of_memLp (hfG_mem j)
  have hpair_cancel :
      (∫ p : Momentum3D, fB (-p) * fB p).re +
        (∑ j : Fin 3, (∫ p : Momentum3D, fG j (-p) * fG j p).re) +
        m ^ 2 * (∫ p : Momentum3D, fA (-p) * fA p).re = 0 := by
    have hreB : (∫ p : Momentum3D, fB (-p) * fB p).re =
        ∫ p : Momentum3D, (fB (-p) * fB p).re :=
      (Complex.reCLM.integral_comp_comm hpair_B).symm
    have hreA : (∫ p : Momentum3D, fA (-p) * fA p).re =
        ∫ p : Momentum3D, (fA (-p) * fA p).re :=
      (Complex.reCLM.integral_comp_comm hpair_A).symm
    have hreG : ∀ j : Fin 3, (∫ p : Momentum3D, fG j (-p) * fG j p).re =
        ∫ p : Momentum3D, (fG j (-p) * fG j p).re :=
      fun j ↦ (Complex.reCLM.integral_comp_comm (hpair_G j)).symm
    have hint_B : Integrable (fun p ↦ (fB (-p) * fB p).re) volume :=
      Complex.reCLM.integrable_comp hpair_B
    have hint_A : Integrable (fun p ↦ (fA (-p) * fA p).re) volume :=
      Complex.reCLM.integrable_comp hpair_A
    have hint_G : ∀ j : Fin 3, Integrable (fun p ↦ (fG j (-p) * fG j p).re) volume :=
      fun j ↦ Complex.reCLM.integrable_comp (hpair_G j)
    rw [hreB, hreA]
    simp_rw [hreG]
    rw [← integral_const_mul,
      ← integral_finset_sum_aux Finset.univ (fun j _ ↦ hint_G j),
      ← integral_add₃ hint_B (integrable_finset_sum_aux Finset.univ (fun j _ ↦ hint_G j))
        (hint_A.const_mul (m ^ 2))]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)).trans
      (integral_zero Momentum3D ℝ)
    rw [← Complex.re_sum,
      show m ^ 2 * (fA (-p) * fA p).re = ((m ^ 2 : ℂ) * (fA (-p) * fA p)).re by
        simp [← Complex.ofReal_pow, Complex.mul_re],
      ← Complex.add_re, ← Complex.add_re]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hGsum : (∑ j : Fin 3, fG j (-p) * fG j p) =
        (lorentzWeight m p : ℂ) ^ 2 * ((‖p‖ ^ 2 : ℝ) : ℂ) * (α (-p) * α p) := by
      rw [EuclideanSpace.real_norm_sq_eq]; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [fG]; rw [lorentzWeight_neg, PiLp.neg_apply]; push_cast
      linear_combination ((lorentzWeight m p : ℂ) ^ 2 * (p j : ℂ) ^ 2 * (α (-p) * α p)) * (-hI2)
    have hEsq : ((dispersionEnergy m p : ℂ) ^ 2) = ((‖p‖ ^ 2 : ℝ) : ℂ) + (m : ℂ) ^ 2 := by
      exact_mod_cast dispersionEnergy_sq m p
    have hzero : fB (-p) * fB p + (∑ j : Fin 3, fG j (-p) * fG j p) +
        (m ^ 2 : ℂ) * (fA (-p) * fA p) = 0 := by
      rw [hGsum]; dsimp only [fB, fA]; rw [lorentzWeight_neg, dispersionEnergy_neg]
      linear_combination (-(lorentzWeight m p : ℂ) ^ 2 * (α (-p) * α p)) * hEsq +
        ((lorentzWeight m p : ℂ) ^ 2 * (dispersionEnergy m p : ℂ) ^ 2 * (α (-p) * α p)) * hI2
    rw [hzero, Complex.zero_re]
  have hdiag_sum :
      c ^ 2 * ((∫ p : Momentum3D, ‖fB p‖ ^ 2) +
        (∑ j : Fin 3, ∫ p : Momentum3D, ‖fG j p‖ ^ 2) +
        m ^ 2 * (∫ p : Momentum3D, ‖fA p‖ ^ 2)) =
      ∫ p : Momentum3D, lorentzWeight m p * dispersionEnergy m p * ‖α p‖ ^ 2 := by
    have hB2 := (memLp_two_iff_integrable_sq_norm hfB_mem.aestronglyMeasurable).mp hfB_mem
    have hA2 := (memLp_two_iff_integrable_sq_norm hfA_mem.aestronglyMeasurable).mp hfA_mem
    have hG2 : ∀ j : Fin 3, Integrable (fun p ↦ ‖fG j p‖ ^ 2) volume :=
      fun j ↦ (memLp_two_iff_integrable_sq_norm (hfG_mem j).aestronglyMeasurable).mp (hfG_mem j)
    rw [← integral_const_mul, ← integral_finset_sum_aux Finset.univ (fun j _ ↦ hG2 j),
      ← integral_add₃ hB2 (integrable_finset_sum_aux Finset.univ (fun j _ ↦ hG2 j))
        (hA2.const_mul (m ^ 2)), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    have hGn : (∑ j : Fin 3, ‖fG j p‖ ^ 2) = lorentzWeight m p ^ 2 * ‖p‖ ^ 2 * ‖α p‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [fG]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (lorentzWeight_nonneg m p), Complex.norm_I, one_mul,
        Complex.norm_real, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
    have hBn : ‖fB p‖ ^ 2 = lorentzWeight m p ^ 2 * dispersionEnergy m p ^ 2 * ‖α p‖ ^ 2 := by
      dsimp only [fB]
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (lorentzWeight_nonneg m p), Complex.norm_real,
        Real.norm_of_nonneg (dispersionEnergy_nonneg m p), mul_pow, mul_pow]
    have hAn : ‖fA p‖ ^ 2 = lorentzWeight m p ^ 2 * ‖α p‖ ^ 2 := by
      dsimp only [fA]
      rw [mul_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (lorentzWeight_nonneg m p), mul_pow]
    rw [hGn, hBn, hAn, hc_sq]
    have hEsq := dispersionEnergy_sq m p
    have hlw : (2 * Real.pi) ^ 3 * (lorentzWeight m p ^ 2 * (2 * dispersionEnergy m p ^ 2)) =
        lorentzWeight m p * dispersionEnergy m p := by
      rw [lorentzWeight_def]
      have hE := (dispersionEnergy_pos hm p).ne'
      field_simp [hpi_pos.ne', hE]
    calc
      (2 * Real.pi) ^ 3 *
          (lorentzWeight m p ^ 2 * dispersionEnergy m p ^ 2 * ‖α p‖ ^ 2 +
            lorentzWeight m p ^ 2 * ‖p‖ ^ 2 * ‖α p‖ ^ 2 +
            m ^ 2 * (lorentzWeight m p ^ 2 * ‖α p‖ ^ 2))
        = ((2 * Real.pi) ^ 3 *
            (lorentzWeight m p ^ 2 * (dispersionEnergy m p ^ 2 + (‖p‖ ^ 2 + m ^ 2)))) *
            ‖α p‖ ^ 2 := by ring
      _ = ((2 * Real.pi) ^ 3 * (lorentzWeight m p ^ 2 * (2 * dispersionEnergy m p ^ 2))) *
            ‖α p‖ ^ 2 := by rw [← hEsq]; ring
      _ = lorentzWeight m p * dispersionEnergy m p * ‖α p‖ ^ 2 := by rw [hlw]
  have hsum_split :
      (∑ j : Fin 3,
          c ^ 2 * (2 * (∫ p : Momentum3D, ‖fG j p‖ ^ 2) +
            2 * (∫ p : Momentum3D, fG j (-p) * fG j p).re)) =
        2 * c ^ 2 * (∑ j : Fin 3, ∫ p : Momentum3D, ‖fG j p‖ ^ 2) +
        2 * c ^ 2 * (∑ j : Fin 3, (∫ p : Momentum3D, fG j (-p) * fG j p).re) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_split]
  have halg :
      (c ^ 2 * (2 * (∫ p : Momentum3D, ‖fB p‖ ^ 2) +
            2 * (∫ p : Momentum3D, fB (-p) * fB p).re) +
          (2 * c ^ 2 * (∑ j : Fin 3, ∫ p : Momentum3D, ‖fG j p‖ ^ 2) +
            2 * c ^ 2 * (∑ j : Fin 3, (∫ p : Momentum3D, fG j (-p) * fG j p).re)) +
          m ^ 2 * (c ^ 2 * (2 * (∫ p : Momentum3D, ‖fA p‖ ^ 2) +
            2 * (∫ p : Momentum3D, fA (-p) * fA p).re))) / 2 =
        c ^ 2 * ((∫ p : Momentum3D, ‖fB p‖ ^ 2) +
            (∑ j : Fin 3, ∫ p : Momentum3D, ‖fG j p‖ ^ 2) +
            m ^ 2 * (∫ p : Momentum3D, ‖fA p‖ ^ 2)) +
          c ^ 2 * ((∫ p : Momentum3D, fB (-p) * fB p).re +
            (∑ j : Fin 3, (∫ p : Momentum3D, fG j (-p) * fG j p).re) +
            m ^ 2 * (∫ p : Momentum3D, fA (-p) * fA p).re) := by ring
  rw [halg, hdiag_sum, hpair_cancel, mul_zero, add_zero]

/-- **Counterexample 1 to Printed Spatial Energy Density**: on the anti-diagonal $\mathbf{k} =
-\mathbf{p}$ ($\mathbf{p} \ne 0$), the printed pair kernel equals $-2\|\mathbf{p}\|^2 \ne 0$,
whereas `kgPairKernel m p (-p) = 0`. -/
theorem erratum_printed_energy_kernel_anti_diagonal_ne_zero (m : ℝ)
    {p : Momentum3D} (hp : p ≠ 0) :
    m ^ 2 - dispersionEnergy m p * dispersionEnergy m (-p) + ⟪p, -p⟫_ℝ = -(2 * ‖p‖ ^ 2) ∧
    m ^ 2 - dispersionEnergy m p * dispersionEnergy m (-p) + ⟪p, -p⟫_ℝ ≠ 0 ∧
    kgPairKernel m p (-p) = 0 := by
  have heq : m ^ 2 - dispersionEnergy m p * dispersionEnergy m (-p) + ⟪p, -p⟫_ℝ =
      -(2 * ‖p‖ ^ 2) := by
    rw [dispersionEnergy_neg, ← sq, dispersionEnergy_sq, inner_neg_right,
      real_inner_self_eq_norm_sq]
    ring
  have hp2 : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
  exact ⟨heq, by linarith, kgPairKernel_neg_right m p⟩

/-- Unrepaired Klein–Gordon spatial energy density integral omitting the conjugate pair term and
the factor of $\frac{1}{2}$ and reversing the sign of $\langle \mathbf{p}, \mathbf{k}\rangle$. -/
def printedEnergyDensity (m : ℝ) (Γ20 Γ11 : Momentum3D → Momentum3D → ℂ) (x : Momentum3D) : ℂ :=
  ∫ k : Momentum3D, ∫ p : Momentum3D,
    (lorentzWeight m k : ℂ) * (lorentzWeight m p : ℂ) *
      (((m ^ 2 - dispersionEnergy m p * dispersionEnergy m k + ⟪p, k⟫_ℝ : ℝ) : ℂ) *
          Complex.exp ((⟪x, k + p⟫_ℝ : ℂ) * Complex.I) * Γ20 k p +
       (kgDiagKernel m p k : ℂ) *
          Complex.exp (-((⟪x, k - p⟫_ℝ : ℂ) * Complex.I)) * Γ11 p k)

theorem printedEnergyDensity_def (m : ℝ) (Γ20 Γ11 : Momentum3D → Momentum3D → ℂ)
    (x : Momentum3D) :
    printedEnergyDensity m Γ20 Γ11 x =
      ∫ k : Momentum3D, ∫ p : Momentum3D,
        (lorentzWeight m k : ℂ) * (lorentzWeight m p : ℂ) *
          (((m ^ 2 - dispersionEnergy m p * dispersionEnergy m k + ⟪p, k⟫_ℝ : ℝ) : ℂ) *
              Complex.exp ((⟪x, k + p⟫_ℝ : ℂ) * Complex.I) * Γ20 k p +
           (kgDiagKernel m p k : ℂ) *
              Complex.exp (-((⟪x, k - p⟫_ℝ : ℂ) * Complex.I)) * Γ11 p k) := (rfl)

/-- Explicit smooth compactly supported radial bump wavepacket $\varphi_0 \in
\mathcal{S}(\mathbb{R}^3; \mathbb{C})$ with $\varphi_0(0) = 1$ and $\varphi_0 \ge 0$. -/
def radialBumpSchwartz : 𝓢(Momentum3D, ℂ) :=
  let b : ContDiffBump (0 : Momentum3D) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

/-- **Counterexample 2 to Printed Spatial Energy Density**: for every $m > 0$, the nonzero Schwartz
coherent state $\alpha = (1 + i)\varphi_0$ gives `(printedEnergyDensity ... 0).im ≠ 0`, violating
Hermiticity of $\mathcal{H}_{\mathrm{free}}(0)$. -/
theorem erratum_printed_energy_density_not_real {m : ℝ} (hm : 0 < m) :
    ∃ α : 𝓢(Momentum3D, ℂ), α ≠ 0 ∧
      (printedEnergyDensity m
        (fun k p ↦ α k * α p) (fun p k ↦ conj (α k) * α p) 0).im ≠ 0 := by
  let b : ContDiffBump (0 : Momentum3D) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let c₀ : ℂ := 1 + Complex.I
  let α : 𝓢(Momentum3D, ℂ) := c₀ • radialBumpSchwartz
  have hα_val : ∀ p : Momentum3D, α p = c₀ * (b p : ℂ) := fun _ ↦ rfl
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun f : 𝓢(Momentum3D, ℂ) ↦ f 0) h0
    rw [hα_val 0, b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one),
      Complex.ofReal_one, mul_one] at hval
    have him := congrArg Complex.im hval
    simp [c₀] at him
  refine ⟨α, hα_ne, ?_⟩
  let u : Momentum3D → ℝ := fun p ↦ lorentzWeight m p * b p
  let v : Momentum3D → ℝ := fun p ↦ lorentzWeight m p * dispersionEnergy m p * b p
  let w : Fin 3 → Momentum3D → ℝ := fun j p ↦ lorentzWeight m p * p j * b p
  have hb_int : Integrable (fun p : Momentum3D ↦ b p) volume :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hu_int : Integrable u volume :=
    (hb_int.const_mul (((2 * Real.pi) ^ 3 * (2 * m))⁻¹)).mono'
      ((continuous_lorentzWeight hm).mul b.continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (lorentzWeight_nonneg m p) b.nonneg)]
        exact mul_le_mul_of_nonneg_right (lorentzWeight_le hm p) b.nonneg)
  have hv_int : Integrable v volume :=
    (hb_int.const_mul (((2 * Real.pi) ^ 3 * 2)⁻¹)).mono'
      (((continuous_lorentzWeight hm).mul (continuous_dispersionEnergy m)).mul
        b.continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg
          (mul_nonneg (lorentzWeight_nonneg m p) (dispersionEnergy_nonneg m p)) b.nonneg)]
        have hcancel : lorentzWeight m p * dispersionEnergy m p = ((2 * Real.pi) ^ 3 * 2)⁻¹ := by
          rw [lorentzWeight_def]
          have hE := (dispersionEnergy_pos hm p).ne'
          have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          field_simp [hE, hpi]
        rw [hcancel])
  have hw_int : ∀ j : Fin 3, Integrable (w j) volume := fun j ↦ by
    have hcont : Continuous (w j) := by
      have hL := continuous_lorentzWeight hm
      have hb : Continuous b := b.continuous
      dsimp only [w]
      fun_prop
    exact hcont.integrable_of_hasCompactSupport b.hasCompactSupport.mul_left
  have hw_zero : ∀ j : Fin 3, (∫ p : Momentum3D, w j p) = 0 := fun j ↦ by
    have hneg : (∫ p : Momentum3D, w j (-p)) = -(∫ p : Momentum3D, w j p) := by
      rw [← integral_neg]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [w]; rw [lorentzWeight_neg, PiLp.neg_apply, b.neg p]; ring)
    linarith [integral_neg_momentum3D (w j)]
  let K : Momentum3D → Momentum3D → ℂ := fun k p ↦
    (lorentzWeight m k : ℂ) * (lorentzWeight m p : ℂ) *
      (((m ^ 2 - dispersionEnergy m p * dispersionEnergy m k + ⟪p, k⟫_ℝ : ℝ) : ℂ) *
          Complex.exp ((⟪(0 : Momentum3D), k + p⟫_ℝ : ℂ) * Complex.I) * (α k * α p) +
       (kgDiagKernel m p k : ℂ) *
          Complex.exp (-((⟪(0 : Momentum3D), k - p⟫_ℝ : ℂ) * Complex.I)) * (conj (α k) * α p))
  have hK_im : ∀ k p, (K k p).im =
      2 * (m ^ 2 * (u k * u p) - v k * v p + ∑ j : Fin 3, w j k * w j p) := fun k p ↦ by
    dsimp only [K]
    rw [inner_zero_left, inner_zero_left, Complex.ofReal_zero, zero_mul, neg_zero,
      Complex.exp_zero, mul_one, mul_one, hα_val k, hα_val p]
    have hc2 : c₀ * c₀ = 2 * Complex.I := by dsimp [c₀]; apply Complex.ext <;> simp; ring
    have hcc : conj c₀ * c₀ = 2 := by dsimp [c₀]; apply Complex.ext <;> simp; ring
    have h1 : (c₀ * (b k : ℂ)) * (c₀ * (b p : ℂ)) = (2 * Complex.I) * ((b k * b p : ℝ) : ℂ) := by
      rw [← hc2, Complex.ofReal_mul]; ring
    have h2 : conj (c₀ * (b k : ℂ)) * (c₀ * (b p : ℂ)) = ((2 * (b k * b p) : ℝ) : ℂ) := by
      rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      calc conj c₀ * (b k : ℂ) * (c₀ * (b p : ℂ))
          = (conj c₀ * c₀) * ((b k : ℂ) * (b p : ℂ)) := by ring
        _ = 2 * ((b k : ℂ) * (b p : ℂ)) := by rw [hcc]
    rw [h1, h2]
    have hreal :
        (lorentzWeight m k : ℂ) * (lorentzWeight m p : ℂ) *
          (((m ^ 2 - dispersionEnergy m p * dispersionEnergy m k + ⟪p, k⟫_ℝ : ℝ) : ℂ) *
              ((2 * Complex.I) * ((b k * b p : ℝ) : ℂ)) +
           (kgDiagKernel m p k : ℂ) * ((2 * (b k * b p) : ℝ) : ℂ)) =
        ((lorentzWeight m k * lorentzWeight m p * kgDiagKernel m p k * (2 * (b k * b p)) : ℝ) : ℂ) +
        ((2 * (lorentzWeight m k * lorentzWeight m p *
            (m ^ 2 - dispersionEnergy m p * dispersionEnergy m k + ⟪p, k⟫_ℝ) *
            (b k * b p)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hreal, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero,
      show ⟪p, k⟫_ℝ = ∑ j : Fin 3, p j * k j by rw [PiLp.inner_apply]; simp [mul_comm]]
    dsimp only [u, v, w]
    have hsum : (∑ j : Fin 3, lorentzWeight m k * k j * b k * (lorentzWeight m p * p j * b p)) =
        lorentzWeight m k * lorentzWeight m p * (∑ j : Fin 3, p j * k j) * (b k * b p) := by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]
    ring
  have hK_prod_int : Integrable (fun kp : Momentum3D × Momentum3D ↦ K kp.1 kp.2)
      ((volume : Measure Momentum3D).prod (volume : Measure Momentum3D)) := by
    have hcont : Continuous (fun kp : Momentum3D × Momentum3D ↦ K kp.1 kp.2) := by
      have hE := continuous_dispersionEnergy m
      have hL := continuous_lorentzWeight hm
      have hD : Continuous (fun kp : Momentum3D × Momentum3D ↦ kgDiagKernel m kp.2 kp.1) := by
        change Continuous fun kp : Momentum3D × Momentum3D ↦
          m ^ 2 + dispersionEnergy m kp.2 * dispersionEnergy m kp.1 + ⟪kp.2, kp.1⟫_ℝ
        fun_prop
      dsimp only [K]
      fun_prop
    have hcomp : HasCompactSupport (fun kp : Momentum3D × Momentum3D ↦ K kp.1 kp.2) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (b.hasCompactSupport.prod b.hasCompactSupport) fun kp hkp ↦ ?_
      by_contra hnot
      apply hkp
      have h0 : b kp.1 = 0 ∨ b kp.2 = 0 := by
        by_contra hb
        push Not at hb
        exact hnot ⟨subset_tsupport _ hb.1, subset_tsupport _ hb.2⟩
      rcases h0 with h0 | h0 <;> simp [K, hα_val, h0]
    exact hcont.integrable_of_hasCompactSupport hcomp
  have hK_inner_int : ∀ k, Integrable (K k) volume := fun k ↦ by
    have hcont : Continuous (K k) := by
      have hE := continuous_dispersionEnergy m
      have hL := continuous_lorentzWeight hm
      have hD : Continuous (fun p ↦ kgDiagKernel m p k) := by
        change Continuous fun p : Momentum3D ↦
          m ^ 2 + dispersionEnergy m p * dispersionEnergy m k + ⟪p, k⟫_ℝ
        fun_prop
      dsimp only [K]
      fun_prop
    have hcomp : HasCompactSupport (K k) := by
      refine HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport fun p hp ↦ ?_
      by_contra hbp
      apply hp
      have hb0 : b p = 0 := by by_contra hne; exact hbp (subset_tsupport _ hne)
      simp [K, hα_val p, hb0]
    exact hcont.integrable_of_hasCompactSupport hcomp
  have hprinted_im :
      (printedEnergyDensity m (fun k p ↦ α k * α p) (fun p k ↦ conj (α k) * α p) 0).im =
        2 * (m ^ 2 * (∫ p : Momentum3D, u p) ^ 2 - (∫ p : Momentum3D, v p) ^ 2) := by
    rw [printedEnergyDensity_def]
    change (∫ k : Momentum3D, ∫ p : Momentum3D, K k p).im = _
    have houter_im : (∫ k : Momentum3D, ∫ p : Momentum3D, K k p).im =
        ∫ k : Momentum3D, (∫ p : Momentum3D, K k p).im :=
      (Complex.imCLM.integral_comp_comm hK_prod_int.integral_prod_left).symm
    rw [houter_im]
    have hrew : (fun k ↦ (∫ p : Momentum3D, K k p).im) =
        fun k ↦ 2 * (m ^ 2 * (u k * ∫ p, u p) - v k * ∫ p, v p) := by
      ext k
      have hinner_im : (∫ p : Momentum3D, K k p).im = ∫ p : Momentum3D, (K k p).im :=
        (Complex.imCLM.integral_comp_comm (hK_inner_int k)).symm
      have hsub : Integrable (fun p ↦ m ^ 2 * (u k * u p) - v k * v p) volume :=
        ((hu_int.const_mul (u k)).const_mul (m ^ 2)).sub (hv_int.const_mul (v k))
      rw [hinner_im]
      simp_rw [hK_im]
      rw [integral_const_mul,
        integral_add hsub
          (integrable_finset_sum_aux Finset.univ fun j _ ↦ (hw_int j).const_mul (w j k)),
        integral_sub ((hu_int.const_mul (u k)).const_mul (m ^ 2)) (hv_int.const_mul (v k)),
        integral_finset_sum_aux Finset.univ (fun j _ ↦ (hw_int j).const_mul (w j k)),
        integral_const_mul, integral_const_mul, integral_const_mul]
      simp_rw [integral_const_mul, hw_zero, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hrew, integral_const_mul,
      integral_sub ((hu_int.mul_const _).const_mul (m ^ 2)) (hv_int.mul_const _),
      integral_const_mul, integral_mul_const, integral_mul_const]
    ring
  rw [hprinted_im]
  have hlt : m * (∫ p : Momentum3D, u p) < ∫ p : Momentum3D, v p := by
    rw [← integral_const_mul]
    have hdiff_pos : 0 < ∫ p : Momentum3D, (v p - m * u p) := by
      let p₀ : Momentum3D := EuclideanSpace.single 0 (1 : ℝ)
      have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ by
        have := congrArg (fun x : Momentum3D ↦ x 0) h0; simp [p₀] at this
      have hp₀_ball : p₀ ∈ Metric.closedBall (0 : Momentum3D) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (show ‖p₀‖ = 1 by dsimp [p₀]; rw [PiLp.norm_single, norm_one]).le
      refine integral_pos_of_integrable_nonneg_ne_zero (x := p₀)
        ((((continuous_lorentzWeight hm).mul (continuous_dispersionEnergy m)).mul b.continuous).sub
          (continuous_const.mul ((continuous_lorentzWeight hm).mul b.continuous)))
        (hv_int.sub (hu_int.const_mul m))
        (fun p ↦ by
          simp only [Pi.zero_apply, u, v]
          calc (0 : ℝ) ≤ (lorentzWeight m p * b p) * (dispersionEnergy m p - m) :=
                mul_nonneg (mul_nonneg (lorentzWeight_nonneg m p) b.nonneg)
                  (sub_nonneg.mpr (le_dispersionEnergy hm.le p))
            _ = lorentzWeight m p * dispersionEnergy m p * b p -
                  m * (lorentzWeight m p * b p) := by ring)
        (by
          dsimp only [u, v]
          rw [b.one_of_mem_closedBall hp₀_ball, mul_one, mul_one]
          nlinarith [lt_dispersionEnergy_of_ne_zero hm hp₀_ne, lorentzWeight_pos hm p₀])
    rw [integral_sub hv_int (hu_int.const_mul m)] at hdiff_pos
    linarith
  have hu_pos : 0 < ∫ p : Momentum3D, u p :=
    integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Momentum3D))
      ((continuous_lorentzWeight hm).mul b.continuous) hu_int
      (fun p ↦ mul_nonneg (lorentzWeight_nonneg m p) b.nonneg)
      (by
        dsimp only [u]
        rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), mul_one]
        exact (lorentzWeight_pos hm 0).ne')
  have hmu_pos : 0 < m * (∫ p : Momentum3D, u p) := mul_pos hm hu_pos
  nlinarith

/-! ### 2. Non-Relativistic Limit and Newton–Wigner Spatial Particle Number Density -/

/-- Non-relativistic limit of the Klein–Gordon number-conserving kernel ratio:
$\frac{m^2 + E_{\mathbf{p}} E_{\mathbf{k}} + \langle\mathbf{p}, \mathbf{k}\rangle}
{2 m \sqrt{E_{\mathbf{k}} E_{\mathbf{p}}}} \to 1$ as $(\mathbf{p}, \mathbf{k}) \to (0, 0)$. -/
theorem tendsto_kgDiagKernel_nonrel_ratio {m : ℝ} (hm : 0 < m) :
    Tendsto (fun q : Momentum3D × Momentum3D ↦
        kgDiagKernel m q.1 q.2 /
          (2 * m * Real.sqrt (dispersionEnergy m q.2 * dispersionEnergy m q.1)))
      (𝓝 ((0 : Momentum3D), (0 : Momentum3D))) (𝓝 1) := by
  have hcont : ContinuousAt (fun q : Momentum3D × Momentum3D ↦
      kgDiagKernel m q.1 q.2 /
        (2 * m * Real.sqrt (dispersionEnergy m q.2 * dispersionEnergy m q.1)))
      ((0 : Momentum3D), (0 : Momentum3D)) := by
    have hE := continuous_dispersionEnergy m
    have hnum : Continuous (fun q : Momentum3D × Momentum3D ↦ kgDiagKernel m q.1 q.2) := by
      change Continuous fun q : Momentum3D × Momentum3D ↦
        m ^ 2 + dispersionEnergy m q.1 * dispersionEnergy m q.2 + ⟪q.1, q.2⟫_ℝ
      fun_prop
    refine hnum.continuousAt.div (by fun_prop) ?_
    simp only [dispersionEnergy_zero_momentum hm.le, ← sq, Real.sqrt_sq hm.le]
    positivity
  have hval : kgDiagKernel m 0 0 /
      (2 * m * Real.sqrt (dispersionEnergy m 0 * dispersionEnergy m 0)) = 1 := by
    rw [kgDiagKernel_self, dispersionEnergy_zero_momentum hm.le, ← sq, Real.sqrt_sq hm.le]
    field_simp [hm.ne']
  rw [← hval]
  exact hcont.tendsto

/-- Non-relativistic vanishing of the Klein–Gordon pair kernel ratio:
$\frac{m^2 - E_{\mathbf{p}} E_{\mathbf{k}} - \langle\mathbf{p}, \mathbf{k}\rangle}
{2 m \sqrt{E_{\mathbf{k}} E_{\mathbf{p}}}} \to 0$ as $(\mathbf{p}, \mathbf{k}) \to (0, 0)$. -/
theorem tendsto_kgPairKernel_nonrel_ratio {m : ℝ} (hm : 0 < m) :
    Tendsto (fun q : Momentum3D × Momentum3D ↦
        kgPairKernel m q.1 q.2 /
          (2 * m * Real.sqrt (dispersionEnergy m q.2 * dispersionEnergy m q.1)))
      (𝓝 ((0 : Momentum3D), (0 : Momentum3D))) (𝓝 0) := by
  have hcont : ContinuousAt (fun q : Momentum3D × Momentum3D ↦
      kgPairKernel m q.1 q.2 /
        (2 * m * Real.sqrt (dispersionEnergy m q.2 * dispersionEnergy m q.1)))
      ((0 : Momentum3D), (0 : Momentum3D)) := by
    have hE := continuous_dispersionEnergy m
    have hnum : Continuous (fun q : Momentum3D × Momentum3D ↦ kgPairKernel m q.1 q.2) := by
      change Continuous fun q : Momentum3D × Momentum3D ↦
        m ^ 2 - dispersionEnergy m q.1 * dispersionEnergy m q.2 - ⟪q.1, q.2⟫_ℝ
      fun_prop
    refine hnum.continuousAt.div (by fun_prop) ?_
    simp only [dispersionEnergy_zero_momentum hm.le, ← sq, Real.sqrt_sq hm.le]
    positivity
  have hval : kgPairKernel m 0 0 /
      (2 * m * Real.sqrt (dispersionEnergy m 0 * dispersionEnergy m 0)) = 0 := by
    rw [show kgPairKernel m 0 0 = 0 by simpa using kgPairKernel_neg_right m 0, zero_div]
  rw [← hval]
  exact hcont.tendsto

/-- Newton–Wigner spatial particle number density:
$N(\mathbf{x}) = \int \frac{d^3\mathbf{k}}{(2\pi)^3 \sqrt{2 E_{\mathbf{k}}}}
\int \frac{d^3\mathbf{p}}{(2\pi)^3 \sqrt{2 E_{\mathbf{p}}}}
e^{-i\langle\mathbf{x}, \mathbf{k} - \mathbf{p}\rangle} \Gamma^{(1,1)}(\mathbf{p}; \mathbf{k})$.
-/
def spatialNumberDensity (m : ℝ) (Γ11 : Momentum3D → Momentum3D → ℂ) (x : Momentum3D) : ℂ :=
  ∫ k : Momentum3D, ∫ p : Momentum3D,
    (((2 * Real.pi) ^ 3 * Real.sqrt (2 * dispersionEnergy m k))⁻¹ : ℝ) *
    (((2 * Real.pi) ^ 3 * Real.sqrt (2 * dispersionEnergy m p))⁻¹ : ℝ) *
    Complex.exp (-((⟪x, k - p⟫_ℝ : ℂ) * Complex.I)) * Γ11 p k

theorem spatialNumberDensity_def (m : ℝ) (Γ11 : Momentum3D → Momentum3D → ℂ)
    (x : Momentum3D) :
    spatialNumberDensity m Γ11 x =
      ∫ k : Momentum3D, ∫ p : Momentum3D,
        (((2 * Real.pi) ^ 3 * Real.sqrt (2 * dispersionEnergy m k))⁻¹ : ℝ) *
        (((2 * Real.pi) ^ 3 * Real.sqrt (2 * dispersionEnergy m p))⁻¹ : ℝ) *
        Complex.exp (-((⟪x, k - p⟫_ℝ : ℂ) * Complex.I)) * Γ11 p k := (rfl)

/-- Exact Newton–Wigner coherent-state evaluation:
$N(\mathbf{x}) = |\mathrm{bochnerFourierInv}(\chi_\alpha)(\mathbf{x})|^2 \in \mathbb{R}_{\ge 0}$.
-/
theorem spatialNumberDensity_coherent_eq_norm_sq_bochnerFourierInv {m : ℝ} (hm : 0 < m)
    (α : 𝓢(Momentum3D, ℂ)) (x : Momentum3D) :
    spatialNumberDensity m (fun p k ↦ conj (α k) * α p) x =
      ((‖bochnerFourierInv (lorentzCoherentParamFun m α) x‖ ^ 2 : ℝ) : ℂ) := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hscale : ∀ p : Momentum3D,
      (((2 * Real.pi) ^ 3 * Real.sqrt (2 * dispersionEnergy m p))⁻¹ : ℝ) =
        (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.sqrt (lorentzWeight m p) := fun p ↦ by
    have hE := dispersionEnergy_pos hm p
    rw [lorentzWeight_def, Real.sqrt_inv,
      Real.sqrt_mul (show 0 ≤ (2 * Real.pi) ^ 3 by positivity) (2 * dispersionEnergy m p),
      mul_inv, mul_inv]
    have hpow : ((2 * Real.pi) ^ 3)⁻¹ =
        (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ := by
      have hsq : Real.sqrt ((2 * Real.pi) ^ 3) = (2 * Real.pi) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 * Real.pi) 3, ← Real.rpow_mul hpi_pos.le]
        norm_num
      rw [hsq, ← Real.rpow_neg hpi_pos.le, ← Real.rpow_add hpi_pos,
        show -(3 : ℝ) / 2 + -((3 : ℝ) / 2) = -(3 : ℝ) by ring, Real.rpow_neg hpi_pos.le,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow, mul_assoc]
  let F : Momentum3D → ℂ := fun p ↦
    (((2 * Real.pi) ^ 3 * Real.sqrt (2 * dispersionEnergy m p))⁻¹ : ℝ) *
      Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) * α p
  have hF_eq : ∀ p : Momentum3D,
      F p = ((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) *
        (Complex.exp ((⟪p, x⟫_ℝ : ℂ) * Complex.I) * lorentzCoherentParamFun m α p) := fun p ↦ by
    dsimp only [F]
    rw [hscale p, lorentzCoherentParamFun_def, real_inner_comm x p]
    push_cast
    ring
  have hbf : bochnerFourierInv (lorentzCoherentParamFun m α) x = ∫ p : Momentum3D, F p := by
    rw [bochnerFourierInv_def, finrank_momentum3D]
    simp only [Nat.cast_ofNat, Complex.real_smul, smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ (hF_eq p).symm)
  rw [hbf, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, spatialNumberDensity_def,
    ← integral_conj, ← inner_prod_split (fun k ↦ conj (F k)) F]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [F]
  have hexp_sub : Complex.exp (-((⟪x, k - p⟫_ℝ : ℂ) * Complex.I)) =
      conj (Complex.exp ((⟪x, k⟫_ℝ : ℂ) * Complex.I)) *
        Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj, ← Complex.exp_add, inner_sub_right]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring_nf
  rw [hexp_sub]
  simp only [map_mul, Complex.conj_ofReal]
  ring

/-- **Fock Number Expectation of a Coherent State**:
$\|N^{1/2}|\alpha\rangle\|^2 = \int_{\mathbb{R}^3} D(\mathbf{p})\, d^3\mathbf{p}$. -/
theorem norm_sq_numberOpSqrt_lorentzCoherentState {m : ℝ} (hm : 0 < m)
    (α : 𝓢(Momentum3D, ℂ)) :
    ‖numberOpSqrt ⟨lorentzCoherentState m hm α,
        lorentzCoherentState_mem_numberOpSqrt_domain m hm α⟩‖ ^ 2 =
      ∫ p : Momentum3D,
        (momentumParticleDensity m (fun _ q r ↦ conj (α r) * α q) () p).re := by
  set χ := lorentzCoherentParam m hm α
  have hsub : (⟨lorentzCoherentState m hm α,
      lorentzCoherentState_mem_numberOpSqrt_domain m hm α⟩ :
      (numberOpSqrt (H := ModeSpace3D)).domain) =
      Complex.exp (-((‖χ‖ ^ 2 : ℝ) : ℂ) / 2) • ⟨expVec χ, expVec_mem_numberOpSqrt_domain χ⟩ :=
    Subtype.ext (by
      change lorentzCoherentState m hm α = Complex.exp (-((‖χ‖ ^ 2 : ℝ) : ℂ) / 2) • expVec χ
      rw [lorentzCoherentState_def, coherentState_def])
  have hnorm : ‖numberOpSqrt ⟨lorentzCoherentState m hm α,
        lorentzCoherentState_mem_numberOpSqrt_domain m hm α⟩‖ ^ 2 = ‖χ‖ ^ 2 := by
    rw [hsub, numberOpSqrt.map_smul, norm_smul, mul_pow, Complex.norm_exp,
      show (-((‖χ‖ ^ 2 : ℝ) : ℂ) / 2).re = -(‖χ‖ ^ 2 / 2) by
        rw [show -((‖χ‖ ^ 2 : ℝ) : ℂ) / 2 = ((-(‖χ‖ ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re],
      ← Real.exp_nat_mul, show (2 : ℕ) * -(‖χ‖ ^ 2 / 2) = -(‖χ‖ ^ 2) by push_cast; ring]
    have hexp_N : ‖numberOpSqrt ⟨expVec χ, expVec_mem_numberOpSqrt_domain χ⟩‖ ^ 2 =
        ‖χ‖ ^ 2 * Real.exp (‖χ‖ ^ 2) := by
      have hi := inner_numberOpSqrt_expVec χ χ
      rw [inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul] at hi
      exact Complex.ofReal_injective hi
    rw [hexp_N, ← mul_assoc, mul_comm (Real.exp (-(‖χ‖ ^ 2))) (‖χ‖ ^ 2), mul_assoc,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hnorm, norm_sq_lorentzCoherentParam]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
    dsimp only; rw [(momentumParticleDensity_coherent m α p).1, Complex.ofReal_re])

/-- **Total Spatial Number Integral Identity**: via Bochner–Plancherel,
$$\int_{\mathbb{R}^3} N(\mathbf{x})\, d^3\mathbf{x} =
\int_{\mathbb{R}^3} D(\mathbf{p})\, d^3\mathbf{p} =
\|N^{1/2}|\alpha\rangle\|^2.$$ -/
theorem integral_spatialNumberDensity_eq_total_number {m : ℝ} (hm : 0 < m)
    (α : 𝓢(Momentum3D, ℂ)) :
    (∫ x : Momentum3D, (spatialNumberDensity m (fun p k ↦ conj (α k) * α p) x).re) =
      (∫ p : Momentum3D,
        (momentumParticleDensity m (fun _ q r ↦ conj (α r) * α q) () p).re) ∧
    (∫ x : Momentum3D, (spatialNumberDensity m (fun p k ↦ conj (α k) * α p) x).re) =
      ‖numberOpSqrt ⟨lorentzCoherentState m hm α,
        lorentzCoherentState_mem_numberOpSqrt_domain m hm α⟩‖ ^ 2 := by
  have h1 : (∫ x : Momentum3D, (spatialNumberDensity m (fun p k ↦ conj (α k) * α p) x).re) =
      ∫ p : Momentum3D, lorentzWeight m p * ‖α p‖ ^ 2 := by
    calc
      (∫ x : Momentum3D, (spatialNumberDensity m (fun p k ↦ conj (α k) * α p) x).re)
        = ∫ x : Momentum3D, ‖bochnerFourier (lorentzCoherentParamFun m α) (-x)‖ ^ 2 :=
            integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
              dsimp only
              rw [spatialNumberDensity_coherent_eq_norm_sq_bochnerFourierInv hm α x,
                Complex.ofReal_re, bochnerFourierInv_eq_bochnerFourier_neg])
      _ = ∫ x : Momentum3D, ‖bochnerFourier (lorentzCoherentParamFun m α) x‖ ^ 2 :=
            integral_neg_momentum3D
              (fun x ↦ ‖bochnerFourier (lorentzCoherentParamFun m α) x‖ ^ 2)
      _ = ∫ p : Momentum3D, ‖lorentzCoherentParamFun m α p‖ ^ 2 :=
            (integrable_lorentzCoherentParamFun hm α).integral_norm_sq_bochnerFourier_eq
              (memLp_lorentzCoherentParamFun hm α)
      _ = ∫ p : Momentum3D, lorentzWeight m p * ‖α p‖ ^ 2 :=
            integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
              dsimp only
              rw [lorentzCoherentParamFun_def, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
                Real.sq_sqrt (lorentzWeight_nonneg m p)])
  have hD : (∫ p : Momentum3D,
        (momentumParticleDensity m (fun _ q r ↦ conj (α r) * α q) () p).re) =
      ∫ p : Momentum3D, lorentzWeight m p * ‖α p‖ ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
      dsimp only; rw [(momentumParticleDensity_coherent m α p).1, Complex.ofReal_re])
  rw [h1, hD, norm_sq_numberOpSqrt_lorentzCoherentState hm α, hD]
  exact ⟨rfl, rfl⟩

/-- **Operator-Level Plancherel Invariance of Total Particle Number**: conjugating the
one-particle identity by `Lp.bochnerPlancherelEquiv Momentum3D ℂ` recovers `numberOp`. -/
theorem bochnerPlancherel_conjugate_numberOp :
    let U := Lp.bochnerPlancherelEquiv Momentum3D ℂ
    dGamma (((U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (1 : ModeSpace3D →L[ℂ] ModeSpace3D) ∘L
        U.toContinuousLinearEquiv.toContinuousLinearMap : ModeSpace3D →L[ℂ] ModeSpace3D) :
        ModeSpace3D →ₗ[ℂ] ModeSpace3D).toPMap ⊤)
      (LinearPMap.isSelfAdjoint_toPMap_top (by
        have hcomp : U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            (1 : ModeSpace3D →L[ℂ] ModeSpace3D) ∘L
            U.toContinuousLinearEquiv.toContinuousLinearMap = 1 := by ext f; simp
        rw [hcomp]; exact IsSelfAdjoint.one (ModeSpace3D →L[ℂ] ModeSpace3D))) =
      numberOp (H := ModeSpace3D) := by
  intro U
  have hcomp : U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (1 : ModeSpace3D →L[ℂ] ModeSpace3D) ∘L
      U.toContinuousLinearEquiv.toContinuousLinearMap = 1 := by ext f; simp
  simp_rw [hcomp]
  exact dGamma_one_eq_numberOp

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

/-- **Joint Intended-Domain Non-Vacuity Witness**: for every mass $m > 0$, `radialBumpSchwartz`
constructs a nontrivial bosonic Fock coherent state on `BosonicFock3D` with strictly positive
total particle number and strictly positive total free Klein–Gordon energy. -/
theorem scalar_field_intended_domain_nonvacuity {m : ℝ} (hm : 0 < m) :
    let α := radialBumpSchwartz
    α ≠ 0 ∧
    lorentzCoherentState m hm α ≠ vacuum ∧
    0 < ‖numberOpSqrt ⟨lorentzCoherentState m hm α,
        lorentzCoherentState_mem_numberOpSqrt_domain m hm α⟩‖ ^ 2 ∧
    0 < ∫ p : Momentum3D, lorentzWeight m p * dispersionEnergy m p * ‖α p‖ ^ 2 := by
  intro α
  have hα0 : α 0 = 1 := by
    change ((⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : Momentum3D)) 0 : ℂ) = 1
    rw [(⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : Momentum3D)).one_of_mem_closedBall
      (Metric.mem_closedBall_self zero_le_one), Complex.ofReal_one]
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    have := congrArg (fun f : 𝓢(Momentum3D, ℂ) ↦ f 0) h0
    rw [hα0] at this
    exact one_ne_zero this
  have h0_int : Integrable (fun p : Momentum3D ↦ ‖α p‖ ^ 2) volume := by
    simpa using α.integrable_norm_pow_mul_norm_sq (μ := volume) 0
  have hN_pos : 0 < ∫ p : Momentum3D, lorentzWeight m p * ‖α p‖ ^ 2 :=
    integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Momentum3D))
      ((continuous_lorentzWeight hm).mul (by fun_prop))
      ((h0_int.const_mul (((2 * Real.pi) ^ 3 * (2 * m))⁻¹)).mono'
        ((continuous_lorentzWeight hm).mul (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (lorentzWeight_nonneg m p) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (lorentzWeight_le hm p) (sq_nonneg _)))
      (fun p ↦ mul_nonneg (lorentzWeight_nonneg m p) (sq_nonneg _))
      (by rw [hα0, norm_one, one_pow, mul_one]; exact (lorentzWeight_pos hm 0).ne')
  have hE_pos : 0 < ∫ p : Momentum3D, lorentzWeight m p * dispersionEnergy m p * ‖α p‖ ^ 2 :=
    integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Momentum3D))
      (((continuous_lorentzWeight hm).mul (continuous_dispersionEnergy m)).mul (by fun_prop))
      ((h0_int.const_mul (((2 * Real.pi) ^ 3 * 2)⁻¹)).mono'
        (((continuous_lorentzWeight hm).mul (continuous_dispersionEnergy m)).mul
          (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg
            (mul_nonneg (lorentzWeight_nonneg m p) (dispersionEnergy_nonneg m p)) (sq_nonneg _))]
          have hcancel : lorentzWeight m p * dispersionEnergy m p = ((2 * Real.pi) ^ 3 * 2)⁻¹ := by
            rw [lorentzWeight_def]
            have hEp := (dispersionEnergy_pos hm p).ne'
            have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
            field_simp [hEp, hpi]
          rw [hcancel]))
      (fun p ↦ mul_nonneg
        (mul_nonneg (lorentzWeight_nonneg m p) (dispersionEnergy_nonneg m p)) (sq_nonneg _))
      (by rw [hα0, norm_one, one_pow, mul_one]
          exact mul_ne_zero (lorentzWeight_pos hm 0).ne' (dispersionEnergy_pos hm 0).ne')
  have hnum_eq : ‖numberOpSqrt ⟨lorentzCoherentState m hm α,
      lorentzCoherentState_mem_numberOpSqrt_domain m hm α⟩‖ ^ 2 =
      ∫ p : Momentum3D, lorentzWeight m p * ‖α p‖ ^ 2 := by
    rw [norm_sq_numberOpSqrt_lorentzCoherentState hm α]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
      dsimp only; rw [(momentumParticleDensity_coherent m α p).1, Complex.ofReal_re])
  refine ⟨hα_ne, fun hvac ↦ ?_, by rwa [hnum_eq], hE_pos⟩
  have h0 : ‖numberOpSqrt ⟨lorentzCoherentState m hm α,
      lorentzCoherentState_mem_numberOpSqrt_domain m hm α⟩‖ ^ 2 = 0 := by
    have hsub : (⟨lorentzCoherentState m hm α,
        lorentzCoherentState_mem_numberOpSqrt_domain m hm α⟩ :
        (numberOpSqrt (H := ModeSpace3D)).domain) =
        ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ := Subtype.ext hvac
    rw [hsub]
    have hnv : numberOpSqrt (H := ModeSpace3D) ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ = 0 :=
      lp.ext (funext fun n ↦ by cases n <;> simp [numberOpSqrt_apply])
    rw [hnv, norm_zero, zero_pow two_ne_zero]
  linarith

end Papers.arxiv_2310_10940

end
