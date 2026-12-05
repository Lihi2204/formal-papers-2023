/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The quantum vortices
   dynamics: spatio-temporal scale hierarchy and origin of turbulence", arXiv:2309.01085,
   https://arxiv.org/abs/2309.01085, DOI: https://doi.org/10.1088/1402-4896/ad8d90. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01085.BargmannCasimir
public import Papers.arxiv_2309_01085.BargmannGalilei
public import Papers.arxiv_2309_01085.CanonicalVariables
public import Papers.arxiv_2309_01085.CirculationScales
public import Papers.arxiv_2309_01085.CylindricalModes
public import Papers.arxiv_2309_01085.FilamentGeometry
public import Papers.arxiv_2309_01085.FockTurbulence
public import Papers.arxiv_2309_01085.KelvinWaves
public import Papers.arxiv_2309_01085.SingleVortexSpace
public import Papers.arxiv_2309_01085.VortexBasis

/-!
# The Quantum Vortices Dynamics: Spatio-Temporal Scale Hierarchy and Origin of Turbulence

Formalization under standard Lean axioms of S. V. Talalov, *The quantum vortices dynamics:
spatio-temporal scale hierarchy and origin of turbulence*, `arXiv:2309.01085` (*Physica Scripta*
90 (2024) 125232, DOI: `10.1088/1402-4896/ad8d90`; staged source
`Talalov_oct24.tex`).

## Module organization and source correspondence

* `Papers.arxiv_2309_01085.BargmannGalilei` (Section 1, lines 80–91):
  eleven-dimensional centrally extended Galilei (Bargmann) Lie algebra $\widetilde{\mathfrak{g}}_3$
  and its universal enveloping algebra $U(\widetilde{\mathfrak{g}}_3)$.
* `Papers.arxiv_2309_01085.BargmannCasimir` (Section 1, lines 80–106):
  universal and unit-central Casimir invariants $\hat{C}_1, \hat{C}_2, \hat{C}_3$, Galilean energy
  decomposition, and faithful infinite-dimensional spinful Schrödinger
  representation.
* `Papers.arxiv_2309_01085.FilamentGeometry` (Section 2, lines 107–240):
  three-dimensional Euclidean cross-product calculus (`TauCeti.euclidCross`), dimensional and
  core-flow perturbed Local Induction Equation, closed-curve floor kernel and centered Bernoulli
  repair, and circular vortex-ring cylindrical frame.
* `Papers.arxiv_2309_01085.KelvinWaves` (Section 2, lines 241–339):
  continuous Heisenberg spin chain, unperturbed and core-flow perturbed
  linearized Kelvin equations,
  Fourier-mode solution and conjugation reciprocity,
  dispersion relation, and excess radius.
* `Papers.arxiv_2309_01085.CanonicalVariables` (Section 3, lines 340–512):
  continuum and closed-filament hydrodynamic impulse, transverse momentum variation and independence
  constraint, mode excitations, and canonical harmonic-oscillator
  variables.
* `Papers.arxiv_2309_01085.CylindricalModes` (Section 4, lines 579–635):
  Bessel zero order monotonicity, Watson's large-order ratio limit $j_{\ell,k}/\ell \to 1$,
  three-dimensional cylindrical and periodic-torus Bessel–Fourier Laplacian eigenmodes in $L^2$,
  and Bessel zero asymptotic comparisons.
* `Papers.arxiv_2309_01085.SingleVortexSpace` (Section 4, lines 530–575, 643–648):
  single-vortex composite Hilbert space
  $\boldsymbol{H}_1 = \boldsymbol{H}_{pq} \mathbin{\hat{\otimes}} \boldsymbol{H}_b
  \mathbin{\hat{\otimes}} \boldsymbol{H}_j$, harmonic oscillator
  quadratures, and physical spatio-temporal scales.
* `Papers.arxiv_2309_01085.VortexBasis` (Sections 4–5, lines 545–590, 802–832):
  orthonormal cylindrical Bessel–Fourier position kets $\lvert m, \ell, k\rangle$, multi-mode
  Kelvin occupation kets $\lvert n_1, \dots, n_M\rangle$, and composite cutoff basis
  `confinedVortexBasisKet` indexed by `VortexModeCutoff K M`.
* `Papers.arxiv_2309_01085.CirculationScales` (Section 4, lines 568–705):
  circulation spectral problem, linear and
  $\mathcal{O}(\hbar^2)$ anomalous asymptotics, quasi-classical $1/s$ regime,
  quantized radius cutoff $R_s \le R_0$, minimal circulation,
  $\mathcal{O}(\hbar^2)$ level spacing, and spatio-temporal scale hierarchy.
* `Papers.arxiv_2309_01085.FockTurbulence` (Section 5, lines 708–845):
  many-vortex bosonic Fock space $\mathfrak{H} = \mathrm{SymFock}(\boldsymbol{H}_1)$, free
  Hamiltonian $\hat{H}_0 = \mathrm{d}\Gamma(\hat{h}_1)$, many-body reconnection series, random
  $0 \leftrightarrow 1$ creation-annihilation Hamiltonian, interaction-picture coherent states,
  Poisson Fock-sector occupation statistics, and multi-mode $(\mathbb{S}^1)^\iota$ Haar-averaged
  trace-class density operator $\hat{\rho}(t)$.

## Main declarations

* `excessRadius_quantizedRadius_sq`: connects quantized vortex radii $R_s$ (`Section 4`) to the
  classical excess-radius variable $\Delta R = \sqrt{R^2 - R_f^2}$ (`\label{Delta_R}`, `Section 2`).
* `galileanEnergy_vortexMomentum_ringTangent₀`: evaluates the Galilean energy decomposition
  (`\label{E_general}`, `Section 1`) on the hydrodynamic impulse (`\label{p_Gamma}`, `Section 3`).
* `talalovVortexHierarchy_joint_nonvacuity`: end-to-end joint intended-domain benchmark theorem
  simultaneously inhabiting the Bargmann representation (`Section 1`), helical Kelvin-wave dynamics
  and canonical impulse constraint (`Sections 2–3`), confined cylindrical circulation spectrum and
  spatio-temporal scale hierarchy (`Section 4`), and strictly mixed, scale-decohered Poisson Fock
  density operator on `confinedVortexBasisKet` (`Section 5`).

## Formalization notes

Statement discrepancies identified in the compiled source (each accompanied by a compiling
counterexample on genuine carriers and a proved sharp repair) are documented in
`Papers/arxiv_2309_01085/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_01085

open MeasureTheory PaperLib.SymmetricFock SymmetricFock TauCeti
open scoped InnerProductSpace

/-- Squared excess radius `excessRadius (quantizedRadius Rf σ s) Rf ^ 2` at the `s`-th oscillator
eigenstate equals `Rf ^ 2 * σ ^ 2 * ((s : ℝ) + 1 / 2)`, linking `\label{Delta_R}` (`Section 2`)
with the quantized radius spectrum (`Section 4`, lines 644–648). -/
theorem excessRadius_quantizedRadius_sq {Rf : ℝ} (hRf : 0 ≤ Rf) (σ : ℝ) (s : ℕ) :
    excessRadius (quantizedRadius Rf σ s) Rf ^ 2 = Rf ^ 2 * σ ^ 2 * ((s : ℝ) + 1 / 2) := by
  have hle : Rf ≤ quantizedRadius Rf σ s := le_quantizedRadius hRf σ s
  have hsq := excessRadius_sq_add_sq hRf hle
  rw [sq_quantizedRadius, quantizedRadiusSq_def, oscRadiusFactor_def] at hsq
  linarith

/-- Galilean energy (`\label{E_general}`, `Section 1`) evaluated on the circular-ring hydrodynamic
impulse `vortexMomentum ϱ₀ R Γ (ringTangent₀ φ₀)` (`\label{p_Gamma}`, `Section 3`). -/
theorem galileanEnergy_vortexMomentum_ringTangent₀
    (μ₀ ϱ₀ R Γ φ₀ c₃ : ℝ) :
    galileanEnergy μ₀ (vortexMomentum ϱ₀ R Γ (ringTangent₀ φ₀)) c₃ =
      (Real.pi ^ 2 * ϱ₀ ^ 2 * R ^ 4 * Γ ^ 2) / (2 * μ₀) + c₃ := by
  rw [galileanEnergy_def, norm_vortexMomentum_ringTangent₀_sq]

/-- Joint cross-section intended-domain benchmark theorem simultaneously verifying:
1. Faithful infinite-dimensional Bargmann--Galilei representation with non-zero Casimirs (`Sec. 1`);
2. Closed helical Kelvin wave (`m = 2`) with zero transverse impulse shift (`Secs. 2–3`);
3. Confined cylindrical circulation eigenvalue (`s = 1 ≤ N`), positive scale hierarchy
   `𝔗_{[w]} ∈ (0, 𝔗_{max})`, unit-speed dimensional LIE loop, and positive quantized Kelvin
   frequency (`Sec. 4`);
4. Orthonormal composite cutoff basis `confinedVortexBasisKet R₀ R₁ 1 2` and unit-trace, strictly
   mixed, inter-scale decohered torus-averaged Poisson density operator on `ConfinedVortexFockSpace`
   (`Sec. 5`). -/
theorem talalovVortexHierarchy_joint_nonvacuity :
    let ℏ : ℝ := 1
    let ϱ₀ : ℝ := 1
    let Rf : ℝ := 1
    let R₀ : ℝ := 4
    let R₁ : ℝ := 8
    let μ₀ : ℝ := 2
    let v₀ : ℝ := 1
    let β₁ : ℝ := 1
    let ε : ℝ := 1 / 4
    let t : ℝ := 1
    let t₀ : ℝ := vortexTimeScale Rf v₀
    let E₀ : ℝ := vortexEnergyScale μ₀ v₀
    let σ : ℝ := quantumScaleSigma ℏ t₀ E₀
    let μTilde : ℝ := naturalVortexMass ϱ₀ Rf
    let R_s : ℝ := quantizedRadius Rf σ 1
    let Γ_w : ℝ := circulationEigenvalue ℏ Rf μTilde σ R₀ R₁ 1 1 0 1
    let T_w : ℝ := vortexStateTimeScale Rf σ Γ_w 1
    let jHel : ℤ →₀ ℂ := mkKelvinCoeffs 0 0 (Finsupp.single 2 1)
    let h₁ := confinedModeHamiltonian R₀ R₁ 1 0 1 0 2
    let hsa := isSelfAdjoint_confinedModeHamiltonian R₀ R₁ 1 0 1 0 2
    let e := confinedVortexBasisKet R₀ R₁ 1 2
    let ρ := uniformPhaseDensityOp h₁ hsa ℏ ε e t
    let u : VortexModeCutoff 1 2 → ConfinedVortexFockSpace R₀ R₁ 2 := fun w ↦
      sectorIncl 1 (symPow 1 (pvmUnitaryEquiv h₁ hsa (t / ℏ) (e w)))
    Function.Injective (spinSchrodingerRep μ₀ 1) ∧
      UniversalEnvelopingAlgebra.lift ℝ (spinSchrodingerRep μ₀ 1) (casimirC2 μ₀) ≠ 0 ∧
      SatisfiesLinearizedKelvin 0 β₁ 0 (pertVecOfComplex 0 (kelvinComplexSol β₁ 0 jHel)) ∧
      HasZeroMeanTangent (fun ξ ↦ pertVecOfComplex 0 (kelvinComplexSol β₁ 0 jHel) 0 ξ) ∧
      momentumVariation ϱ₀ R_s Γ_w 0
        (fun ξ ↦ pertVecOfComplex 0 (kelvinComplexSol β₁ 0 jHel) 0 ξ) = 0 ∧
      Rf < R_s ∧ R_s ≤ R₀ ∧
      (∀ x ∈ cylinderDomain R₀ R₁,
        circulationSpectralOp ℏ ϱ₀ Γ_w Rf σ
          (cylindricalDirichletMode R₀ R₁ 1 0 1) (oscCoreKet 1) x = 0) ∧
      circulationMin ℏ ϱ₀ R₀ < Γ_w ∧
      T_w ∈ Set.Ioo 0 (maxVortexTimeScale ℏ ϱ₀ R₀) ∧
      SatisfiesDimensionalLIE Γ_w β₁
        (repairedQuantizedLoop R_s T_w (ringCurve₀ 0 R_s β₁ 0)) ∧
      0 < quantizedKelvinDispersion ℏ Rf μTilde σ R₀ R₁ β₁ 1 1 0 1 2 ∧
      Orthonormal ℂ e ∧
      traceClassTraceCLM ℂ (ConfinedVortexFockSpace R₀ R₁ 2) ρ = 1 ∧
      ρ.toContinuousLinearMap ^ 2 ≠ ρ.toContinuousLinearMap ∧
      ∃ w₁ w₂ : VortexModeCutoff 1 2, w₁ ≠ w₂ ∧
        ⟪u w₁, ρ.toContinuousLinearMap (u w₂)⟫_ℂ = 0 ∧
        0 < (⟪u w₁, ρ.toContinuousLinearMap (u w₁)⟫_ℂ).re := by
  intro ℏ ϱ₀ Rf R₀ R₁ μ₀ v₀ β₁ ε t t₀ E₀ σ μTilde R_s Γ_w T_w jHel h₁ hsa e ρ u
  have hcas := spinSchrodingerRep_casimir_nontrivial (μ₀ := μ₀) (c₃ := 1) (by norm_num) one_ne_zero
  have hconj : SatisfiesKelvinConjRelation jHel := satisfiesKelvinConjRelation_mkKelvinCoeffs 0 0 _
  have hσ_sq : σ ^ 2 = 1 / 2 := by
    dsimp [σ, t₀, E₀]
    rw [sq_quantumScaleSigma (by norm_num)
      (vortexTimeScale_pos (by norm_num) (by norm_num)).le
      (vortexEnergyScale_pos (by norm_num) (by norm_num)).le,
      vortexTimeScale_def, vortexEnergyScale_def]
    norm_num
  have hσ_ne : σ ≠ 0 := fun h0 ↦ by rw [h0] at hσ_sq; norm_num at hσ_sq
  have hRf_lt : Rf < R_s := by
    have h01 : quantizedRadius Rf σ 0 < quantizedRadius Rf σ 1 :=
      quantizedRadius_strictMono (by norm_num : (0 : ℝ) < Rf) hσ_ne Nat.zero_lt_one
    exact (le_quantizedRadius (by norm_num : (0 : ℝ) ≤ Rf) σ 0).trans_lt h01
  have hRs_le : R_s ≤ R₀ := by
    have hsq : R_s ^ 2 ≤ R₀ ^ 2 := by
      rw [sq_quantizedRadius, quantizedRadiusSq_def, oscRadiusFactor_def, hσ_sq]
      dsimp [Rf, R₀]; norm_num
    exact le_of_sq_le_sq hsq (by dsimp [R₀]; norm_num)
  have hRs_pos : 0 < R_s := quantizedRadius_pos (by norm_num) σ 1
  have hμTilde_pos : 0 < μTilde := naturalVortexMass_pos (by norm_num) (by norm_num)
  have hΓ_pos : 0 < Γ_w :=
    circulationEigenvalue_pos σ R₁ 1 1 0 (by norm_num) (by norm_num) hμTilde_pos
      (by norm_num) le_rfl
  have hspec : ∀ x ∈ cylinderDomain R₀ R₁,
      circulationSpectralOp ℏ ϱ₀ Γ_w Rf σ
        (cylindricalDirichletMode R₀ R₁ 1 0 1) (oscCoreKet 1) x = 0 :=
    (circulationSpectralOp_cylindricalDirichletMode_eq_zero_iff ℏ
      (ϱ₀ := ϱ₀) (Rf := Rf) (R₀ := R₀) (R₁ := R₁) Γ_w σ 1 (m := 1) 0 (k := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl).mpr (Or.inl rfl)
  have hΓ_gt : circulationMin ℏ ϱ₀ R₀ < Γ_w :=
    (circulationMin_lt_circulationEigenvalue (ℏ := ℏ) (ϱ₀ := ϱ₀) (Rf := Rf)
      (R₀ := R₀) (R₁ := R₁) σ 1 (m := 1) 0 (k := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl hRs_le).1
  have hTw_mem : T_w ∈ Set.Ioo 0 (maxVortexTimeScale ℏ ϱ₀ R₀) :=
    (vortexStateTimeScale_mem_Ioo (ℏ := ℏ) (ϱ₀ := ϱ₀) (Rf := Rf) (R₀ := R₀) (R₁ := R₁)
      σ 1 (m := 1) 0 (k := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl hRs_le).1
  have hring_dimless : SatisfiesDimensionlessLIE β₁ (ringCurve₀ 0 R_s β₁ 0) :=
    (satisfiesPerturbedLIE_zero_eps_iff β₁ 0 (ringCurve₀ 0 R_s β₁ 0)).mp
      (satisfiesPerturbedLIE_ringCurve₀ 0 R_s β₁ 0 0) |>.1
  have hLIE : SatisfiesDimensionalLIE Γ_w β₁
      (repairedQuantizedLoop R_s T_w (ringCurve₀ 0 R_s β₁ 0)) :=
    (satisfiesDimensionalLIE_repairedQuantizedLoop_iff β₁ hRs_pos hΓ_pos.ne'
      (ringCurve₀ 0 R_s β₁ 0)).mpr hring_dimless
  have hdisp : 0 < quantizedKelvinDispersion ℏ Rf μTilde σ R₀ R₁ β₁ 1 1 0 1 2 :=
    (quantizedKelvinDispersion_pos σ R₁ 1 1 0 (by norm_num) (by norm_num) hμTilde_pos
      (by norm_num) (by norm_num) le_rfl (by decide)).2
  have hmom0 : momentumVariation ϱ₀ R_s Γ_w 0
      (fun ξ ↦ pertVecOfComplex 0 (kelvinComplexSol β₁ 0 jHel) 0 ξ) = 0 :=
    (momentumVariation_kelvinComplexSol_eq_zero_iff hconj (by norm_num : ϱ₀ ≠ 0) hRs_pos.ne'
      hΓ_pos.ne' 0 β₁ 0 0).mpr (by simp [jHel])
  obtain ⟨_, he, _, htr, hmix, hdecoh⟩ :=
    confinedVortexTurbulence_nonvacuous (R₀ := R₀) (R₁ := R₁) (ℏ := ℏ) (ε := ε) (t := t)
      (K := 1) le_rfl 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  exact ⟨hcas.1, hcas.2.2.2.2.1,
    satisfiesLinearizedKelvin_kelvinComplexSol hconj 0 β₁ 0,
    hasZeroMeanTangent_kelvinComplexSol hconj 0 β₁ 0 0, hmom0, hRf_lt, hRs_le, hspec, hΓ_gt,
    hTw_mem, hLIE, hdisp, he, htr, hmix, hdecoh⟩

end Papers.arxiv_2309_01085

end
