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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2309_01085.KelvinWaves
public import Papers.arxiv_2309_01085.SingleVortexSpace

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Circulation Spectrum, Asymptotic Regimes, and Spatio-Temporal Scale Hierarchy

Formalizes Section 4B of S. V. Talalov (`arXiv:2309.01085`, `Talalov_oct24.tex`, lines 568–705)
under standard Lean axioms, with disproofs and repairs for **Erratum 7** and **Erratum 9**.

## Main declarations
* `oscRadiusFactor`, `oscRadiusFactorOp`, `circulationSpectralOp`, `circulationEigenvalue`,
  `paperCirculationEigenvalue`, `effectiveMassAxial`, `effectiveMassRadial`,
  `effectiveMassAzimuthal`, `circulationAnomalyCoeff`, `isBigO_circulationEigenvalue_sub_linear`.
* `quantizedRadiusSq`, `quantizedRadius`, `circulationMin`, `paperCirculationMin`,
  `circulationLevelGap`, `paperCirculationLevelGap`, `conditionalTime`, `vortexStateTimeScale`,
  `maxVortexTimeScale`, `paperMaxVortexTimeScale`, `repairedQuantizedLoop`, `paperQuantizedLoop`,
  `quantizedRingVelocity`, `quantizedRingSpeed`, `quantizedKelvinDispersion`.

## Source correspondence
* `\label{for_Gamma1}`, `\label{circ_t}` (568–596): `oscRadiusFactor`, `oscRadiusFactorOp`,
  `circulationSpectralOp`, `circulationEigenvalue`, `paperCirculationEigenvalue`.
* `\label{conv_circ}`, large-`s` (621–640): `effectiveMassAxial`, `effectiveMassRadial`,
  `effectiveMassAzimuthal`, `circulationAnomalyCoeff`, `isBigO_circulationEigenvalue_sub_linear`,
  `tendsto_half_shift_mul_circulationEigenvalue`.
* `\label{Gamma_min}`, `\label{quant_min}` (642–675): `quantizedRadiusSq`, `quantizedRadius`,
  `circulationMin`, `paperCirculationMin`, `circulationLevelGap`, `paperCirculationLevelGap`.
* `\label{r_scales}`, `𝔗_{[w]}`, `𝔗_{max}`, `𝔳_{[w]}`, `ω_{[w]}` (681–705): `conditionalTime`,
  `vortexStateTimeScale`, `maxVortexTimeScale`, `paperMaxVortexTimeScale`,
  `repairedQuantizedLoop`, `paperQuantizedLoop`, `quantizedRingVelocity`, `quantizedRingSpeed`,
  `quantizedKelvinDispersion`.

## Formalization Notes
* **Erratum 7 (`\label{for_Gamma1}` vs `\label{circ_t}`)**: at `μ̃₀ = ϱ₀ R_f³`,
  `circulationEigenvalue` includes `1 / π`; omitting `π` leaves residual `(π² - 1) ℏ² λ² ≠ 0`.
* **Erratum 9 (`\label{r_scales}` vs `\label{tau_s}`)**: `repairedQuantizedLoop` (`S / R_s`) has
  `‖∂_S r‖ = 1`; `paperQuantizedLoop` (`S / (2π R_s)`) gives `‖∂_S r_paper‖ = 1 / (2π) ≠ 1`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2309_01085
open Asymptotics Filter MeasureTheory Set
open scoped Laplacian Topology

/-- Dimensionless oscillator factor `1 + σ² (s + 1 / 2)` (`Talalov_oct24.tex`, lines 593, 647). -/
def oscRadiusFactor (σ : ℝ) (s : ℕ) : ℝ := 1 + σ ^ 2 * ((s : ℝ) + 1 / 2)
lemma oscRadiusFactor_def (σ : ℝ) (s : ℕ) :
    oscRadiusFactor σ s = 1 + σ ^ 2 * ((s : ℝ) + 1 / 2) := rfl
@[simp, grind =] theorem oscRadiusFactor_zero_left (s : ℕ) : oscRadiusFactor 0 s = 1 := by
  simp [oscRadiusFactor]
theorem one_le_oscRadiusFactor (σ : ℝ) (s : ℕ) : 1 ≤ oscRadiusFactor σ s := by
  rw [oscRadiusFactor]; linarith [mul_nonneg (sq_nonneg σ) (by positivity : 0 ≤ (s : ℝ) + 1 / 2)]
theorem oscRadiusFactor_pos (σ : ℝ) (s : ℕ) : 0 < oscRadiusFactor σ s :=
  zero_lt_one.trans_le (one_le_oscRadiusFactor σ s)
theorem oscRadiusFactor_succ (σ : ℝ) (s : ℕ) :
    oscRadiusFactor σ (s + 1) = oscRadiusFactor σ s + σ ^ 2 := by
  simp only [oscRadiusFactor]; push_cast; ring
theorem oscRadiusFactor_strictMono {σ : ℝ} (hσ : σ ≠ 0) : StrictMono (oscRadiusFactor σ) :=
  strictMono_nat_of_lt_succ fun s ↦ by rw [oscRadiusFactor_succ]; linarith [sq_pos_of_ne_zero hσ]
/-- Core operator `1 + χ̂(σ)² + ϖ̂(σ)² = 1 + σ² (b̂⁺ b̂ + 1 / 2)` (`lines 572, 645`). -/
def oscRadiusFactorOp (σ : ℝ) : OscillatorCore →ₗ[ℂ] OscillatorCore :=
  1 + oscChi σ ^ 2 + oscVarpi σ ^ 2
/-- Number-operator identity `oscRadiusFactorOp σ = 1 + σ² (b̂⁺ b̂ + 1 / 2)` (`line 572`). -/
theorem oscRadiusFactorOp_eq_one_add_number (σ : ℝ) : oscRadiusFactorOp σ =
    1 + ((σ ^ 2 : ℝ) : ℂ) • (oscCreate * oscAnnihil + ((1 / 2 : ℝ) : ℂ) • 1) := by
  rw [oscRadiusFactorOp, add_assoc, oscChi_sq_add_oscVarpi_sq]
@[simp, grind =] theorem oscRadiusFactorOp_oscCoreKet (σ : ℝ) (s : ℕ) :
    oscRadiusFactorOp σ (oscCoreKet s) = ((oscRadiusFactor σ s : ℝ) : ℂ) • oscCoreKet s := by
  rw [oscRadiusFactorOp, add_assoc, LinearMap.add_apply, one_apply_eq_self,
    oscChi_sq_add_oscVarpi_sq_oscCoreKet, oscRadiusFactor]
  nth_rw 1 [← one_smul ℂ (oscCoreKet s)]; rw [← add_smul]; congr 1; push_cast; ring
@[simp, grind =] theorem oscRadiusFactorOp_sq_oscCoreKet (σ : ℝ) (s : ℕ) :
    (oscRadiusFactorOp σ ^ 2) (oscCoreKet s) =
      ((oscRadiusFactor σ s ^ 2 : ℝ) : ℂ) • oscCoreKet s := by
  rw [sq, mul_apply_eq_comp, oscRadiusFactorOp_oscCoreKet, map_smul, oscRadiusFactorOp_oscCoreKet,
    smul_smul, ← Complex.ofReal_mul, ← sq]
/-- Pointwise spectral residual of `\label{for_Gamma1}` (`lines 571–574`) in `OscillatorSpace`. -/
def circulationSpectralOp (ℏ ϱ₀ Γ Rf σ : ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (u : OscillatorCore) (x : EuclideanSpace ℝ (Fin 3)) : OscillatorSpace :=
  ((ℏ ^ 2 : ℝ) : ℂ) • (Δ ψ x • (u : OscillatorSpace)) + ((Real.pi ^ 2 * ϱ₀ ^ 2 * Γ ^ 2 * Rf ^ 4 :
    ℝ) : ℂ) • (ψ x • (((oscRadiusFactorOp σ ^ 2) u : OscillatorCore) : OscillatorSpace))
private lemma circulationSpectralOp_eigenmode (ℏ ϱ₀ Γ Rf σ lamSq : ℝ)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)} (hΔ : Δ ψ x = -lamSq • ψ x)
    (s : ℕ) : circulationSpectralOp ℏ ϱ₀ Γ Rf σ ψ (oscCoreKet s) x = (((Real.pi ^ 2 * ϱ₀ ^ 2 *
      Γ ^ 2 * Rf ^ 4 * oscRadiusFactor σ s ^ 2 - ℏ ^ 2 * lamSq : ℝ) : ℂ) * ψ x) •
        oscillatorKet s := by
  rw [circulationSpectralOp, hΔ, oscRadiusFactorOp_sq_oscCoreKet, Submodule.coe_smul,
    coe_oscCoreKet, Complex.real_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
  congr 1; push_cast; ring
/-- Repaired circulation eigenvalue (**Erratum 7**, repairing `\label{circ_t}`, line 593). -/
def circulationEigenvalue (ℏ Rf μTilde σ R₀ R₁ : ℝ) (s m ℓ k : ℕ) : ℝ :=
  ℏ * Rf * cylindricalEigenvalue R₀ R₁ m ℓ k / (Real.pi * μTilde * oscRadiusFactor σ s)
/-- Literal circulation formula `ℏ R_f λ_{m, ℓ, k} / (μ̃₀ (1 + σ² (s + 1 / 2)))` (`line 593`). -/
def paperCirculationEigenvalue (ℏ Rf μTilde σ R₀ R₁ : ℝ) (s m ℓ k : ℕ) : ℝ :=
  ℏ * Rf * cylindricalEigenvalue R₀ R₁ m ℓ k / (μTilde * oscRadiusFactor σ s)
theorem paperCirculationEigenvalue_eq_pi_mul (ℏ Rf μTilde σ R₀ R₁ : ℝ) (s m ℓ k : ℕ) :
    paperCirculationEigenvalue ℏ Rf μTilde σ R₀ R₁ s m ℓ k =
      Real.pi * circulationEigenvalue ℏ Rf μTilde σ R₀ R₁ s m ℓ k := by
  rw [paperCirculationEigenvalue, circulationEigenvalue, mul_assoc Real.pi, ← mul_div_assoc,
    mul_div_mul_left _ _ Real.pi_ne_zero]
theorem circulationEigenvalue_pos {ℏ Rf μTilde R₀ : ℝ} (σ R₁ : ℝ) (s m ℓ : ℕ) {k : ℕ} (hℏ : 0 < ℏ)
    (hRf : 0 < Rf) (hμ : 0 < μTilde) (hR₀ : 0 < R₀) (hk : 1 ≤ k) :
    0 < circulationEigenvalue ℏ Rf μTilde σ R₀ R₁ s m ℓ k :=
  div_pos (mul_pos (mul_pos hℏ hRf) (cylindricalEigenvalue_pos R₁ m ℓ hR₀ hk))
    (mul_pos (mul_pos Real.pi_pos hμ) (oscRadiusFactor_pos σ s))
theorem circulationEigenvalue_naturalVortexMass (ℏ ϱ₀ : ℝ) {Rf : ℝ} (hRf : Rf ≠ 0) (σ R₀ R₁ : ℝ)
    (s m ℓ k : ℕ) : circulationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k =
      ℏ * cylindricalEigenvalue R₀ R₁ m ℓ k / (Real.pi * ϱ₀ * Rf ^ 2 * oscRadiusFactor σ s) := by
  rw [circulationEigenvalue, naturalVortexMass_def]; field_simp [hRf]
private lemma exists_mem_cyl_ne_zero {R₀ R₁ : ℝ} {ψ : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hmem : MemLp ψ 2 (volume.restrict (cylinderDomain R₀ R₁))) (hne : hmem.toLp ψ ≠ 0) :
    ∃ x ∈ cylinderDomain R₀ R₁, ψ x ≠ 0 := by
  by_contra! hall; refine hne (Lp.ext ?_); filter_upwards [hmem.coeFn_toLp,
    Lp.coeFn_zero ℂ 2 (volume.restrict (cylinderDomain R₀ R₁)),
    ae_restrict_of_forall_mem (measurableSet_cylinderDomain R₀ R₁) hall] with x hx1 hx2 hx3
  rw [hx1, hx2]; exact hx3
private lemma spectral_char_of_eigenmode (ℏ : ℝ) {ϱ₀ Rf R₀ R₁ : ℝ} (Γ σ : ℝ) (s m ℓ k : ℕ)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hϱ₀ : 0 < ϱ₀) (hRf : 0 < Rf)
    (hΔ : ∀ x, Δ ψ x = -cylindricalEigenSq R₀ R₁ m ℓ k • ψ x)
    (hex : ∃ x ∈ cylinderDomain R₀ R₁, ψ x ≠ 0) :
    (∀ x ∈ cylinderDomain R₀ R₁, circulationSpectralOp ℏ ϱ₀ Γ Rf σ ψ (oscCoreKet s) x = 0) ↔
      Γ = circulationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k ∨
        Γ = -circulationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k := by
  set Γ₀ := circulationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k
  have hΓ₀_sq : Real.pi ^ 2 * ϱ₀ ^ 2 * Rf ^ 4 * oscRadiusFactor σ s ^ 2 * Γ₀ ^ 2 =
      ℏ ^ 2 * cylindricalEigenSq R₀ R₁ m ℓ k := by
    rw [show Γ₀ = _ from circulationEigenvalue_naturalVortexMass ℏ ϱ₀ hRf.ne' σ R₀ R₁ s m ℓ k,
      div_pow, mul_pow, sq_cylindricalEigenvalue]
    field_simp [Real.pi_ne_zero, hϱ₀.ne', hRf.ne', (oscRadiusFactor_pos σ s).ne']
  rw [← sq_eq_sq_iff_eq_or_eq_neg]; refine ⟨fun hall ↦ ?_, fun hsq x _ ↦ ?_⟩
  · obtain ⟨x, hx, hψx⟩ := hex; have hx0 := hall x hx
    rw [circulationSpectralOp_eigenmode ℏ ϱ₀ Γ Rf σ _ (hΔ x) s, smul_eq_zero_iff_left
      (oscillatorKet_ne_zero s), mul_eq_zero, or_iff_left hψx, Complex.ofReal_eq_zero] at hx0
    nlinarith [show 0 < Real.pi ^ 2 * ϱ₀ ^ 2 * Rf ^ 4 * oscRadiusFactor σ s ^ 2 by
      have := oscRadiusFactor_pos σ s; positivity, hΓ₀_sq]
  · rw [circulationSpectralOp_eigenmode ℏ ϱ₀ Γ Rf σ _ (hΔ x) s,
      show Real.pi ^ 2 * ϱ₀ ^ 2 * Γ ^ 2 * Rf ^ 4 * oscRadiusFactor σ s ^ 2 -
        ℏ ^ 2 * cylindricalEigenSq R₀ R₁ m ℓ k = 0 by rw [hsq]; linarith [hΓ₀_sq],
      Complex.ofReal_zero, zero_mul, zero_smul]
/-- Residual `(π² - 1) ℏ² λ_{m, ℓ, k}² ≠ 0` at `±paperCirculationEigenvalue` (**Erratum 7**). -/
theorem circulationSpectralOp_paperCirculationEigenvalue_eq {ℏ ϱ₀ Rf R₀ R₁ Γ : ℝ} (σ : ℝ)
    (s m ℓ : ℕ) {k : ℕ} {ψ : EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hℏ : 0 < ℏ) (hϱ₀ : 0 < ϱ₀) (hRf : 0 < Rf) (hR₀ : 0 < R₀) (hk : 1 ≤ k)
    (hΔ : Δ ψ x = -cylindricalEigenSq R₀ R₁ m ℓ k • ψ x)
    (hΓ : Γ = paperCirculationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k ∨
      Γ = -paperCirculationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k) :
    circulationSpectralOp ℏ ϱ₀ Γ Rf σ ψ (oscCoreKet s) x =
        ((((Real.pi ^ 2 - 1) * ℏ ^ 2 * cylindricalEigenSq R₀ R₁ m ℓ k : ℝ) : ℂ) * ψ x) •
          oscillatorKet s ∧ (Real.pi ^ 2 - 1) * ℏ ^ 2 * cylindricalEigenSq R₀ R₁ m ℓ k ≠ 0 := by
  have hπ : 0 < Real.pi ^ 2 - 1 := by nlinarith [Real.pi_gt_three]
  have hres := mul_pos (mul_pos hπ (sq_pos_of_pos hℏ)) (cylindricalEigenSq_pos R₁ m ℓ hR₀ hk)
  refine ⟨?_, hres.ne'⟩; rw [circulationSpectralOp_eigenmode ℏ ϱ₀ Γ Rf σ _ hΔ s]
  have hp : Real.pi ^ 2 * ϱ₀ ^ 2 * Γ ^ 2 * Rf ^ 4 * oscRadiusFactor σ s ^ 2 =
      Real.pi ^ 2 * ℏ ^ 2 * cylindricalEigenSq R₀ R₁ m ℓ k := by
    rw [sq_eq_sq_iff_eq_or_eq_neg.mpr hΓ, paperCirculationEigenvalue, naturalVortexMass_def,
      div_pow, mul_pow, mul_pow, sq_cylindricalEigenvalue]
    field_simp [hϱ₀.ne', hRf.ne', (oscRadiusFactor_pos σ s).ne']
  congr 2; rw [hp]; push_cast; ring
/-- Exact circulation eigenvalue characterization on `cylindricalDirichletMode` (`1 ≤ m, k`). -/
theorem circulationSpectralOp_cylindricalDirichletMode_eq_zero_iff (ℏ : ℝ) {ϱ₀ Rf R₀ R₁ : ℝ}
    (Γ σ : ℝ) (s : ℕ) {m : ℕ} (ℓ : ℕ) {k : ℕ} (hϱ₀ : 0 < ϱ₀) (hRf : 0 < Rf) (hR₀ : 0 < R₀)
    (hR₁ : 0 < R₁) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (∀ x ∈ cylinderDomain R₀ R₁, circulationSpectralOp ℏ ϱ₀ Γ Rf σ
      (cylindricalDirichletMode R₀ R₁ m ℓ k) (oscCoreKet s) x = 0) ↔
      Γ = circulationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k ∨
        Γ = -circulationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k :=
  spectral_char_of_eigenmode ℏ Γ σ s m ℓ k hϱ₀ hRf
    (laplacian_cylindricalDirichletMode R₀ R₁ m ℓ k) (exists_mem_cyl_ne_zero
      (memLp_cylindricalDirichletMode R₀ R₁ m ℓ k)
      (by simpa [← cylindricalDirichletModeLp_def] using
        cylindricalDirichletModeLp_ne_zero hR₀ hR₁ hm hk))
/-- Exact circulation eigenvalue characterization on `cylindricalNeumannMode` (`1 ≤ k`). -/
theorem circulationSpectralOp_cylindricalNeumannMode_eq_zero_iff (ℏ : ℝ) {ϱ₀ Rf R₀ R₁ : ℝ}
    (Γ σ : ℝ) (s m ℓ : ℕ) {k : ℕ} (hϱ₀ : 0 < ϱ₀) (hRf : 0 < Rf) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hk : 1 ≤ k) : (∀ x ∈ cylinderDomain R₀ R₁, circulationSpectralOp ℏ ϱ₀ Γ Rf σ
      (cylindricalNeumannMode R₀ R₁ m ℓ k) (oscCoreKet s) x = 0) ↔
      Γ = circulationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k ∨
        Γ = -circulationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k :=
  spectral_char_of_eigenmode ℏ Γ σ s m ℓ k hϱ₀ hRf (laplacian_cylindricalNeumannMode R₀ R₁ m ℓ k)
    (exists_mem_cyl_ne_zero (memLp_cylindricalNeumannMode R₀ R₁ m ℓ k) (by
      simpa [← cylindricalNeumannModeLp_def] using cylindricalNeumannModeLp_ne_zero m hR₀ hR₁ hk))
/-- **Erratum 7 disproof (Dirichlet)**: `±paperCirculationEigenvalue` fails. -/
theorem exists_circulationSpectralOp_paperCirculationEigenvalue_dirichlet_ne_zero
    {ℏ ϱ₀ Rf R₀ R₁ Γ : ℝ} (σ : ℝ) (s : ℕ) {m : ℕ} (ℓ : ℕ) {k : ℕ} (hℏ : 0 < ℏ) (hϱ₀ : 0 < ϱ₀)
    (hRf : 0 < Rf) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hΓ : Γ = paperCirculationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k ∨
      Γ = -paperCirculationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k) :
    ∃ x ∈ cylinderDomain R₀ R₁, circulationSpectralOp ℏ ϱ₀ Γ Rf σ
      (cylindricalDirichletMode R₀ R₁ m ℓ k) (oscCoreKet s) x ≠ 0 :=
  let ⟨x, hx, hψx⟩ := exists_mem_cyl_ne_zero (memLp_cylindricalDirichletMode R₀ R₁ m ℓ k)
    (by simpa [← cylindricalDirichletModeLp_def] using
      cylindricalDirichletModeLp_ne_zero hR₀ hR₁ hm hk)
  let ⟨heq, hres⟩ := circulationSpectralOp_paperCirculationEigenvalue_eq σ s m ℓ hℏ hϱ₀ hRf hR₀ hk
    (laplacian_cylindricalDirichletMode R₀ R₁ m ℓ k x) hΓ
  ⟨x, hx, heq ▸ smul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hres) hψx)
    (oscillatorKet_ne_zero s)⟩
/-- **Erratum 7 disproof (Neumann)**: `±paperCirculationEigenvalue` fails. -/
theorem exists_circulationSpectralOp_paperCirculationEigenvalue_neumann_ne_zero
    {ℏ ϱ₀ Rf R₀ R₁ Γ : ℝ} (σ : ℝ) (s m ℓ : ℕ) {k : ℕ} (hℏ : 0 < ℏ) (hϱ₀ : 0 < ϱ₀) (hRf : 0 < Rf)
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hk : 1 ≤ k)
    (hΓ : Γ = paperCirculationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k ∨
      Γ = -paperCirculationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k) :
    ∃ x ∈ cylinderDomain R₀ R₁, circulationSpectralOp ℏ ϱ₀ Γ Rf σ
      (cylindricalNeumannMode R₀ R₁ m ℓ k) (oscCoreKet s) x ≠ 0 :=
  let ⟨x, hx, hψx⟩ := exists_mem_cyl_ne_zero (memLp_cylindricalNeumannMode R₀ R₁ m ℓ k) (by
    simpa [← cylindricalNeumannModeLp_def] using cylindricalNeumannModeLp_ne_zero m hR₀ hR₁ hk)
  let ⟨heq, hres⟩ := circulationSpectralOp_paperCirculationEigenvalue_eq σ s m ℓ hℏ hϱ₀ hRf hR₀ hk
    (laplacian_cylindricalNeumannMode R₀ R₁ m ℓ k x) hΓ
  ⟨x, hx, heq ▸ smul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hres) hψx)
    (oscillatorKet_ne_zero s)⟩

/-- Effective mass `μ₁^{(m)} = 2π R₁ μ̃₀ (1 + σ² (s + 1 / 2)) / R_f`. -/
def effectiveMassAxial (Rf μTilde σ R₁ : ℝ) (s : ℕ) : ℝ :=
  2 * Real.pi * R₁ * μTilde * oscRadiusFactor σ s / Rf
/-- Effective mass `μ₁^{(k)} = R₀ μ̃₀ (1 + σ² (s + 1 / 2)) / R_f`. -/
def effectiveMassRadial (Rf μTilde σ R₀ : ℝ) (s : ℕ) : ℝ := R₀ * μTilde * oscRadiusFactor σ s / Rf
/-- Effective mass `μ₁^{(ℓ)} = π R₀ μ̃₀ (1 + σ² (s + 1 / 2)) / R_f`. -/
def effectiveMassAzimuthal (Rf μTilde σ R₀ : ℝ) (s : ℕ) : ℝ :=
  Real.pi * R₀ * μTilde * oscRadiusFactor σ s / Rf
theorem effectiveMassAxial_pos {Rf μTilde R₁ : ℝ} (σ : ℝ) (s : ℕ) (hRf : 0 < Rf) (hμ : 0 < μTilde)
    (hR₁ : 0 < R₁) : 0 < effectiveMassAxial Rf μTilde σ R₁ s :=
  div_pos (mul_pos (mul_pos (mul_pos (by positivity) hR₁) hμ) (oscRadiusFactor_pos σ s)) hRf
theorem effectiveMassRadial_pos {Rf μTilde R₀ : ℝ} (σ : ℝ) (s : ℕ) (hRf : 0 < Rf)
    (hμ : 0 < μTilde) (hR₀ : 0 < R₀) : 0 < effectiveMassRadial Rf μTilde σ R₀ s :=
  div_pos (mul_pos (mul_pos hR₀ hμ) (oscRadiusFactor_pos σ s)) hRf
theorem effectiveMassAzimuthal_pos {Rf μTilde R₀ : ℝ} (σ : ℝ) (s : ℕ) (hRf : 0 < Rf)
    (hμ : 0 < μTilde) (hR₀ : 0 < R₀) : 0 < effectiveMassAzimuthal Rf μTilde σ R₀ s :=
  div_pos (mul_pos (mul_pos (mul_pos Real.pi_pos hR₀) hμ) (oscRadiusFactor_pos σ s)) hRf
private lemma tendsto_scaled_eigenvalue (ℏ Rf μTilde σ : ℝ) (s : ℕ) {lam : ℕ → ℝ} {c mEff : ℝ}
    (ht : Tendsto (fun i : ℕ ↦ lam i / (i : ℝ)) atTop (𝓝 c))
    (hc : ℏ * Rf / (Real.pi * μTilde * oscRadiusFactor σ s) * c = ℏ / mEff) :
    Tendsto (fun i : ℕ ↦ (ℏ * Rf * lam i / (Real.pi * μTilde * oscRadiusFactor σ s)) / (i : ℝ))
      atTop (𝓝 (ℏ / mEff)) :=
  (hc ▸ ht.const_mul (ℏ * Rf / (Real.pi * μTilde * oscRadiusFactor σ s))).congr fun _ ↦ by ring
/-- Large-`m` linear scaling `Γ_{s; m, ℓ, k} / m → ℏ / μ₁^{(m)}`. -/
theorem tendsto_circulationEigenvalue_div_m (ℏ Rf μTilde σ R₀ : ℝ) {R₁ : ℝ} (hR₁ : 0 < R₁)
    (s ℓ k : ℕ) : Tendsto (fun m : ℕ ↦ circulationEigenvalue ℏ Rf μTilde σ R₀ R₁ s m ℓ k /
      (m : ℝ)) atTop (𝓝 (ℏ / effectiveMassAxial Rf μTilde σ R₁ s)) :=
  tendsto_scaled_eigenvalue ℏ Rf μTilde σ s (tendsto_cylindricalEigenvalue_div_m R₀ hR₁ ℓ k)
    (by rw [effectiveMassAxial, div_div_eq_mul_div]; ring)
/-- Large-`k` linear scaling `Γ_{s; m, ℓ, k} / k → ℏ / μ₁^{(k)}`. -/
theorem tendsto_circulationEigenvalue_div_k (ℏ Rf μTilde σ : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀) (R₁ : ℝ)
    (s m ℓ : ℕ) : Tendsto (fun k : ℕ ↦ circulationEigenvalue ℏ Rf μTilde σ R₀ R₁ s m ℓ k /
      (k : ℝ)) atTop (𝓝 (ℏ / effectiveMassRadial Rf μTilde σ R₀ s)) :=
  tendsto_scaled_eigenvalue ℏ Rf μTilde σ s (tendsto_cylindricalEigenvalue_div_k hR₀ R₁ m ℓ)
    (by rw [effectiveMassRadial, div_div_eq_mul_div]; field_simp [Real.pi_ne_zero])
/-- Large-`ℓ` linear scaling `Γ_{s; m, ℓ, k} / ℓ → ℏ / μ₁^{(ℓ)}`. -/
theorem tendsto_circulationEigenvalue_div_order (ℏ Rf μTilde σ : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (R₁ : ℝ) (s m : ℕ) {k : ℕ} (hk : 1 ≤ k) : Tendsto (fun ℓ : ℕ ↦ circulationEigenvalue ℏ Rf
      μTilde σ R₀ R₁ s m ℓ k / (ℓ : ℝ)) atTop (𝓝 (ℏ / effectiveMassAzimuthal Rf μTilde σ R₀ s)) :=
  tendsto_scaled_eigenvalue ℏ Rf μTilde σ s (tendsto_cylindricalEigenvalue_div_order hR₀ R₁ m hk)
    (by rw [effectiveMassAzimuthal, div_div_eq_mul_div]; ring)

/-- Leading `ℏ²` quantum-anomaly coefficient at `σ(ℏ) = quantumScaleSigma ℏ t₀ E₀`. -/
def circulationAnomalyCoeff (Rf μTilde t₀ E₀ R₀ R₁ : ℝ) (s m ℓ k : ℕ) : ℝ :=
  -(Rf * cylindricalEigenvalue R₀ R₁ m ℓ k * ((s : ℝ) + 1 / 2) / (Real.pi * μTilde * t₀ * E₀))
theorem circulationAnomalyCoeff_ne_zero {Rf μTilde t₀ E₀ R₀ : ℝ} (R₁ : ℝ) (s m ℓ : ℕ) {k : ℕ}
    (hRf : 0 < Rf) (hμ : 0 < μTilde) (ht₀ : 0 < t₀) (hE₀ : 0 < E₀) (hR₀ : 0 < R₀) (hk : 1 ≤ k) :
    circulationAnomalyCoeff Rf μTilde t₀ E₀ R₀ R₁ s m ℓ k ≠ 0 := by
  rw [circulationAnomalyCoeff, neg_ne_zero]
  exact (div_pos (mul_pos (mul_pos hRf (cylindricalEigenvalue_pos R₁ m ℓ hR₀ hk)) (by positivity))
    (mul_pos (mul_pos (mul_pos Real.pi_pos hμ) ht₀) hE₀)).ne'
theorem circulationEigenvalue_sub_linear_eq {ℏ t₀ E₀ : ℝ} (Rf μTilde R₀ R₁ : ℝ) (s m ℓ k : ℕ)
    (hℏ : 0 ≤ ℏ) (ht₀ : 0 < t₀) (hE₀ : 0 < E₀) :
    circulationEigenvalue ℏ Rf μTilde (quantumScaleSigma ℏ t₀ E₀) R₀ R₁ s m ℓ k -
        (Rf * cylindricalEigenvalue R₀ R₁ m ℓ k / (Real.pi * μTilde)) * ℏ =
      (circulationAnomalyCoeff Rf μTilde t₀ E₀ R₀ R₁ s m ℓ k /
        oscRadiusFactor (quantumScaleSigma ℏ t₀ E₀) s) * ℏ ^ 2 := by
  have hosc := (oscRadiusFactor_pos (quantumScaleSigma ℏ t₀ E₀) s).ne'
  have hfactor : t₀ * E₀ * oscRadiusFactor (quantumScaleSigma ℏ t₀ E₀) s =
      t₀ * E₀ + ℏ * ((s : ℝ) + 1 / 2) := by
    rw [oscRadiusFactor, sq_quantumScaleSigma hℏ ht₀.le hE₀.le]; field_simp [ht₀.ne', hE₀.ne']
  rw [circulationEigenvalue, circulationAnomalyCoeff]; by_cases hμ : μTilde = 0; · simp [hμ]
  · field_simp [hosc, hμ, Real.pi_ne_zero, ht₀.ne', hE₀.ne']
    linear_combination -2 * Rf * cylindricalEigenvalue R₀ R₁ m ℓ k * ℏ * hfactor
/-- **Regime 1B `O(ℏ²)` quantum anomaly bound (`\label{conv_circ}`, lines 629–632)**. -/
theorem isBigO_circulationEigenvalue_sub_linear (Rf μTilde : ℝ) {t₀ E₀ : ℝ} (ht₀ : 0 < t₀)
    (hE₀ : 0 < E₀) (R₀ R₁ : ℝ) (s m ℓ k : ℕ) :
    (fun ℏ : ℝ ↦ circulationEigenvalue ℏ Rf μTilde (quantumScaleSigma ℏ t₀ E₀) R₀ R₁ s m ℓ k -
      (Rf * cylindricalEigenvalue R₀ R₁ m ℓ k / (Real.pi * μTilde)) * ℏ)
      =O[𝓝[≥] (0 : ℝ)] (fun ℏ : ℝ ↦ ℏ ^ 2) := by
  refine IsBigO.of_bound |circulationAnomalyCoeff Rf μTilde t₀ E₀ R₀ R₁ s m ℓ k| ?_
  filter_upwards [self_mem_nhdsWithin] with ℏ (hℏ : 0 ≤ ℏ)
  rw [circulationEigenvalue_sub_linear_eq Rf μTilde R₀ R₁ s m ℓ k hℏ ht₀ hE₀, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (oscRadiusFactor_pos _ s)]
  exact mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) (one_le_oscRadiusFactor _ s))
    (abs_nonneg _)
/-- Exact `ℏ → 0⁺` limit of the `ℏ²`-rescaled quantum anomaly. -/
theorem tendsto_circulationEigenvalue_sub_linear_div_sq (Rf μTilde : ℝ) {t₀ E₀ : ℝ}
    (ht₀ : 0 < t₀) (hE₀ : 0 < E₀) (R₀ R₁ : ℝ) (s m ℓ k : ℕ) :
    Tendsto (fun ℏ : ℝ ↦ (circulationEigenvalue ℏ Rf μTilde (quantumScaleSigma ℏ t₀ E₀) R₀ R₁ s
      m ℓ k - (Rf * cylindricalEigenvalue R₀ R₁ m ℓ k / (Real.pi * μTilde)) * ℏ) / ℏ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (circulationAnomalyCoeff Rf μTilde t₀ E₀ R₀ R₁ s m ℓ k)) := by
  have hcont : ContinuousAt (fun ℏ : ℝ ↦ 1 + (ℏ / (t₀ * E₀)) * ((s : ℝ) + 1 / 2)) 0 := by fun_prop
  have h0 : (1 : ℝ) + ((0 : ℝ) / (t₀ * E₀)) * ((s : ℝ) + 1 / 2) = 1 := by ring
  have hden : Tendsto (fun ℏ : ℝ ↦ oscRadiusFactor (quantumScaleSigma ℏ t₀ E₀) s)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := ((h0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds).congr' (by
    filter_upwards [self_mem_nhdsWithin] with ℏ (hℏ : 0 < ℏ)
    rw [oscRadiusFactor, sq_quantumScaleSigma hℏ.le ht₀.le hE₀.le])
  have hquot := Tendsto.div (tendsto_const_nhds (x := circulationAnomalyCoeff Rf μTilde t₀ E₀ R₀
    R₁ s m ℓ k)) hden one_ne_zero; rw [div_one] at hquot; refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ℏ (hℏ : 0 < ℏ)
  rw [Pi.div_apply, circulationEigenvalue_sub_linear_eq Rf μTilde R₀ R₁ s m ℓ k hℏ.le ht₀ hE₀,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 hℏ.ne')]
private lemma tendsto_half_shift_div_oscRadiusFactor {σ : ℝ} (hσ : σ ≠ 0) :
    Tendsto (fun s : ℕ ↦ ((s : ℝ) + 1 / 2) / oscRadiusFactor σ s) atTop (𝓝 (1 / σ ^ 2)) := by
  have hinv : Tendsto (fun s : ℕ ↦ 1 / ((s : ℝ) + 1 / 2) + σ ^ 2) atTop (𝓝 (0 + σ ^ 2)) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).add tendsto_const_nhds
  rw [zero_add] at hinv; refine (Tendsto.div (tendsto_const_nhds (x := (1 : ℝ))) hinv
    (pow_ne_zero 2 hσ)).congr fun s ↦ ?_
  rw [Pi.div_apply, oscRadiusFactor]; field_simp [(by positivity : ((s : ℝ) + 1 / 2) ≠ 0)]
/-- **Regime 2 (lines 633–640)**: `(s + 1 / 2) Γ_s → t₀ ℰ₀ R_f λ_{m, ℓ, k} / (π μ̃₀)`. -/
theorem tendsto_half_shift_mul_circulationEigenvalue {ℏ t₀ E₀ : ℝ} (hℏ : 0 < ℏ) (ht₀ : 0 < t₀)
    (hE₀ : 0 < E₀) (Rf μTilde R₀ R₁ : ℝ) (m ℓ k : ℕ) : Tendsto (fun s : ℕ ↦ ((s : ℝ) + 1 / 2) *
        circulationEigenvalue ℏ Rf μTilde (quantumScaleSigma ℏ t₀ E₀) R₀ R₁ s m ℓ k)
      atTop (𝓝 ((t₀ * E₀ * Rf * cylindricalEigenvalue R₀ R₁ m ℓ k) / (Real.pi * μTilde))) ∧
    Tendsto (fun s : ℕ ↦ ((s : ℝ) + 1 / 2) *
        paperCirculationEigenvalue ℏ Rf μTilde (quantumScaleSigma ℏ t₀ E₀) R₀ R₁ s m ℓ k)
      atTop (𝓝 ((t₀ * E₀ * Rf * cylindricalEigenvalue R₀ R₁ m ℓ k) / μTilde)) := by
  let σ := quantumScaleSigma ℏ t₀ E₀; let L := t₀ * E₀ * Rf * cylindricalEigenvalue R₀ R₁ m ℓ k
  have hlim := (tendsto_half_shift_div_oscRadiusFactor (quantumScaleSigma_pos hℏ ht₀ hE₀).ne'
    |>.const_mul (ℏ * Rf * cylindricalEigenvalue R₀ R₁ m ℓ k / (Real.pi * μTilde)))
  have heval : ℏ * Rf * cylindricalEigenvalue R₀ R₁ m ℓ k / (Real.pi * μTilde) * (1 / σ ^ 2) =
      L / (Real.pi * μTilde) := by
    dsimp only [σ, L]; rw [sq_quantumScaleSigma hℏ.le ht₀.le hE₀.le]
    by_cases hμ : μTilde = 0; · simp [hμ]
    · field_simp [hℏ.ne', ht₀.ne', hE₀.ne', Real.pi_ne_zero, hμ]
  rw [heval] at hlim; have h1 : Tendsto (fun s : ℕ ↦ ((s : ℝ) + 1 / 2) *
      circulationEigenvalue ℏ Rf μTilde σ R₀ R₁ s m ℓ k) atTop (𝓝 (L / (Real.pi * μTilde))) :=
    hlim.congr fun s ↦ by rw [circulationEigenvalue]; ring
  have h2 := h1.const_mul Real.pi
  rw [← mul_div_assoc, mul_div_mul_left _ _ Real.pi_ne_zero] at h2
  exact ⟨h1, h2.congr fun s ↦ by rw [paperCirculationEigenvalue_eq_pi_mul]; ring⟩
/-- Asymptotic `1 / s` scaling `s * Γ_s → t₀ ℰ₀ R_f λ_{m, ℓ, k} / (π μ̃₀)` (`line 639`). -/
theorem tendsto_natCast_mul_circulationEigenvalue {ℏ t₀ E₀ : ℝ} (hℏ : 0 < ℏ) (ht₀ : 0 < t₀)
    (hE₀ : 0 < E₀) (Rf μTilde R₀ R₁ : ℝ) (m ℓ k : ℕ) : Tendsto (fun s : ℕ ↦ (s : ℝ) *
      circulationEigenvalue ℏ Rf μTilde (quantumScaleSigma ℏ t₀ E₀) R₀ R₁ s m ℓ k)
      atTop (𝓝 ((t₀ * E₀ * Rf * cylindricalEigenvalue R₀ R₁ m ℓ k) / (Real.pi * μTilde))) := by
  have hden : Tendsto (fun s : ℕ ↦ 1 + (1 / 2 : ℝ) / (s : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hden
  have hq := Tendsto.div (tendsto_const_nhds (x := (1 : ℝ))) hden one_ne_zero; rw [div_one] at hq
  have hrat : Tendsto (fun s : ℕ ↦ (s : ℝ) / ((s : ℝ) + 1 / 2)) atTop (𝓝 1) := hq.congr' (by
    filter_upwards [eventually_ge_atTop 1] with s hs
    rw [Pi.div_apply]; field_simp [Nat.cast_ne_zero.mpr (by omega : s ≠ 0)])
  have hprod := hrat.mul
    (tendsto_half_shift_mul_circulationEigenvalue hℏ ht₀ hE₀ Rf μTilde R₀ R₁ m ℓ k).1
  rw [one_mul] at hprod
  exact hprod.congr fun s ↦ by field_simp [(by positivity : ((s : ℝ) + 1 / 2) ≠ 0)]
/-- Accumulation `circulationEigenvalue ... s ... → 0` as `s → ∞` when `σ ≠ 0` (`line 639`). -/
theorem tendsto_circulationEigenvalue_atTop (ℏ Rf μTilde : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (R₀ R₁ : ℝ)
    (m ℓ k : ℕ) : Tendsto (fun s : ℕ ↦ circulationEigenvalue ℏ Rf μTilde σ R₀ R₁ s m ℓ k)
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun s : ℕ ↦ 1 / ((s : ℝ) + 1 / 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hprod := (h0.mul (tendsto_half_shift_div_oscRadiusFactor hσ)).const_mul
    (ℏ * Rf * cylindricalEigenvalue R₀ R₁ m ℓ k / (Real.pi * μTilde))
  simp only [zero_mul, mul_zero] at hprod; refine hprod.congr fun s ↦ ?_
  rw [circulationEigenvalue]; field_simp [(by positivity : ((s : ℝ) + 1 / 2) ≠ 0)]
/-- Strict decreasing monotonicity of `circulationEigenvalue` in `s` (`σ ≠ 0`, `1 ≤ k`). -/
theorem circulationEigenvalue_strictAnti_s {ℏ Rf μTilde σ R₀ : ℝ} (R₁ : ℝ) (m ℓ : ℕ) {k : ℕ}
    (hℏ : 0 < ℏ) (hRf : 0 < Rf) (hμ : 0 < μTilde) (hσ : σ ≠ 0) (hR₀ : 0 < R₀) (hk : 1 ≤ k) :
    StrictAnti (fun s : ℕ ↦ circulationEigenvalue ℏ Rf μTilde σ R₀ R₁ s m ℓ k) := fun s₁ _ hs ↦
  div_lt_div_of_pos_left (mul_pos (mul_pos hℏ hRf) (cylindricalEigenvalue_pos R₁ m ℓ hR₀ hk))
    (mul_pos (mul_pos Real.pi_pos hμ) (oscRadiusFactor_pos σ s₁))
    (mul_lt_mul_of_pos_left (oscRadiusFactor_strictMono hσ hs) (mul_pos Real.pi_pos hμ))

/-- Quantized squared vortex radius `R_s² = R_f² (1 + σ² (s + 1 / 2))` (`lines 644–645`). -/
def quantizedRadiusSq (Rf σ : ℝ) (s : ℕ) : ℝ := Rf ^ 2 * oscRadiusFactor σ s
lemma quantizedRadiusSq_def (Rf σ : ℝ) (s : ℕ) :
    quantizedRadiusSq Rf σ s = Rf ^ 2 * oscRadiusFactor σ s := rfl
/-- Eigenvalue identity `R_f² • oscRadiusFactorOp σ |s⟩ = R_s² • |s⟩` (`lines 644–645`). -/
theorem quantizedRadiusSq_oscCoreKet (Rf σ : ℝ) (s : ℕ) : ((Rf ^ 2 : ℝ) : ℂ) •
    oscRadiusFactorOp σ (oscCoreKet s) = ((quantizedRadiusSq Rf σ s : ℝ) : ℂ) • oscCoreKet s := by
  rw [oscRadiusFactorOp_oscCoreKet, smul_smul, ← Complex.ofReal_mul, quantizedRadiusSq]
/-- Quantized vortex loop radius `R_s = R_f √(1 + σ² (s + 1 / 2))` (`lines 647–648`). -/
def quantizedRadius (Rf σ : ℝ) (s : ℕ) : ℝ := Rf * Real.sqrt (oscRadiusFactor σ s)
@[simp, grind =] theorem sq_quantizedRadius (Rf σ : ℝ) (s : ℕ) :
    quantizedRadius Rf σ s ^ 2 = quantizedRadiusSq Rf σ s := by
  rw [quantizedRadius, quantizedRadiusSq, mul_pow, Real.sq_sqrt (oscRadiusFactor_pos σ s).le]
theorem le_quantizedRadius {Rf : ℝ} (hRf : 0 ≤ Rf) (σ : ℝ) (s : ℕ) :
    Rf ≤ quantizedRadius Rf σ s :=
  le_mul_of_one_le_right hRf (Real.one_le_sqrt.mpr (one_le_oscRadiusFactor σ s))
theorem quantizedRadius_pos {Rf : ℝ} (hRf : 0 < Rf) (σ : ℝ) (s : ℕ) :
    0 < quantizedRadius Rf σ s := mul_pos hRf (Real.sqrt_pos.mpr (oscRadiusFactor_pos σ s))
theorem quantizedRadius_strictMono {Rf σ : ℝ} (hRf : 0 < Rf) (hσ : σ ≠ 0) :
    StrictMono (quantizedRadius Rf σ) := fun _ _ hs ↦ mul_lt_mul_of_pos_left
  (Real.sqrt_lt_sqrt (oscRadiusFactor_pos _ _).le (oscRadiusFactor_strictMono hσ hs)) hRf
/-- Finiteness of `{s : ℕ | quantizedRadius Rf σ s ≤ R₀}` (`lines 648–650`). -/
theorem finite_quantizedRadius_le {Rf σ : ℝ} (hRf : 0 < Rf) (hσ : σ ≠ 0) (R₀ : ℝ) :
    {s : ℕ | quantizedRadius Rf σ s ≤ R₀}.Finite := by
  refine (Set.finite_Iic ⌊(R₀ ^ 2 / Rf ^ 2) / σ ^ 2⌋₊).subset fun s hs ↦ Nat.le_floor ?_
  have hsq := pow_le_pow_left₀ (quantizedRadius_pos hRf σ s).le hs 2
  rw [sq_quantizedRadius, quantizedRadiusSq, oscRadiusFactor] at hsq
  rw [le_div_iff₀ (sq_pos_of_ne_zero hσ), le_div_iff₀ (sq_pos_of_pos hRf)]
  nlinarith [sq_pos_of_pos hRf]
/-- Repaired minimal circulation `Γ_{min} = ℏ ζ^{(0)}_1 / (π ϱ₀ R₀³)` (**Erratum 7**). -/
def circulationMin (ℏ ϱ₀ R₀ : ℝ) : ℝ := ℏ * Real.besselJNatZero 0 1 / (Real.pi * ϱ₀ * R₀ ^ 3)
/-- Literal minimal circulation `ℏ ζ^{(0)}_1 / (ϱ₀ R₀³)` (`\label{Gamma_min}`, line 655). -/
def paperCirculationMin (ℏ ϱ₀ R₀ : ℝ) : ℝ := ℏ * Real.besselJNatZero 0 1 / (ϱ₀ * R₀ ^ 3)
theorem paperCirculationMin_eq_pi_mul (ℏ ϱ₀ R₀ : ℝ) :
    paperCirculationMin ℏ ϱ₀ R₀ = Real.pi * circulationMin ℏ ϱ₀ R₀ := by
  rw [paperCirculationMin, circulationMin, mul_assoc Real.pi, ← mul_div_assoc,
    mul_div_mul_left _ _ Real.pi_ne_zero]
theorem circulationMin_pos {ℏ ϱ₀ R₀ : ℝ} (hℏ : 0 < ℏ) (hϱ₀ : 0 < ϱ₀) (hR₀ : 0 < R₀) :
    0 < circulationMin ℏ ϱ₀ R₀ := div_pos (mul_pos hℏ (Real.besselJNatZero_pos 0 le_rfl))
  (mul_pos (mul_pos Real.pi_pos hϱ₀) (pow_pos hR₀ 3))
private lemma circulationMin_rel_of_lam {ℏ ϱ₀ Rf R₀ : ℝ} (σ R₁ : ℝ) (s m ℓ k : ℕ) (hℏ : 0 < ℏ)
    (hϱ₀ : 0 < ϱ₀) (hRf : 0 < Rf) (hR₀ : 0 < R₀) (hconf : quantizedRadius Rf σ s ≤ R₀) :
    (Real.besselJNatZero 0 1 / R₀ ≤ cylindricalEigenvalue R₀ R₁ m ℓ k → circulationMin ℏ ϱ₀ R₀ ≤
      circulationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k) ∧
    (Real.besselJNatZero 0 1 / R₀ < cylindricalEigenvalue R₀ R₁ m ℓ k → circulationMin ℏ ϱ₀ R₀ <
      circulationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k) := by
  have hden := mul_pos (mul_pos (mul_pos Real.pi_pos hϱ₀) (sq_pos_of_pos hRf))
    (oscRadiusFactor_pos σ s)
  have hsq := pow_le_pow_left₀ (quantizedRadius_pos hRf σ s).le hconf 2
  rw [sq_quantizedRadius, quantizedRadiusSq] at hsq
  have hbase : circulationMin ℏ ϱ₀ R₀ ≤
      ℏ * (Real.besselJNatZero 0 1 / R₀) / (Real.pi * ϱ₀ * Rf ^ 2 * oscRadiusFactor σ s) := by
    rw [circulationMin, show ℏ * Real.besselJNatZero 0 1 / (Real.pi * ϱ₀ * R₀ ^ 3) =
      ℏ * (Real.besselJNatZero 0 1 / R₀) / (Real.pi * ϱ₀ * R₀ ^ 2) by field_simp [hR₀.ne']]
    exact div_le_div_of_nonneg_left (mul_nonneg hℏ.le
      (div_nonneg (Real.besselJNatZero_pos 0 le_rfl).le hR₀.le)) hden
      (by nlinarith [mul_pos Real.pi_pos hϱ₀, hsq])
  rw [circulationEigenvalue_naturalVortexMass ℏ ϱ₀ hRf.ne' σ R₀ R₁ s m ℓ k]
  exact ⟨fun h ↦ hbase.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hℏ.le)
      hden.le),
    fun h ↦ hbase.trans_lt (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h hℏ) hden)⟩
/-- Minimal circulation bound `circulationMin ≤ circulationEigenvalue`. -/
theorem circulationMin_le_circulationEigenvalue {ℏ ϱ₀ Rf R₀ : ℝ} (σ R₁ : ℝ) (s m ℓ : ℕ) {k : ℕ}
    (hℏ : 0 < ℏ) (hϱ₀ : 0 < ϱ₀) (hRf : 0 < Rf) (hR₀ : 0 < R₀) (hk : 1 ≤ k)
    (hconf : quantizedRadius Rf σ s ≤ R₀) : circulationMin ℏ ϱ₀ R₀ ≤
        circulationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k ∧
      paperCirculationMin ℏ ϱ₀ R₀ ≤
        paperCirculationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k := by
  have hlam := cylindricalEigenvalue_ground_zero_le R₀ R₁ m (ℓ := ℓ) hk
  rw [cylindricalEigenvalue_zero_zero_one R₁ hR₀.le] at hlam
  have hle := (circulationMin_rel_of_lam σ R₁ s m ℓ k hℏ hϱ₀ hRf hR₀ hconf).1 hlam
  refine ⟨hle, ?_⟩; rw [paperCirculationMin_eq_pi_mul, paperCirculationEigenvalue_eq_pi_mul]
  exact mul_le_mul_of_nonneg_left hle Real.pi_pos.le
/-- Strict inequality `circulationMin < circulationEigenvalue` for Dirichlet modes (`1 ≤ m`). -/
theorem circulationMin_lt_circulationEigenvalue {ℏ ϱ₀ Rf R₀ R₁ : ℝ} (σ : ℝ) (s : ℕ) {m : ℕ}
    (ℓ : ℕ) {k : ℕ} (hℏ : 0 < ℏ) (hϱ₀ : 0 < ϱ₀) (hRf : 0 < Rf) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hconf : quantizedRadius Rf σ s ≤ R₀) : circulationMin ℏ ϱ₀ R₀ <
        circulationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k ∧
      paperCirculationMin ℏ ϱ₀ R₀ <
        paperCirculationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k := by
  have hlam : Real.besselJNatZero 0 1 / R₀ < cylindricalEigenvalue R₀ R₁ m ℓ k := by
    rw [← cylindricalEigenvalue_zero_zero_one R₁ hR₀.le, cylindricalEigenvalue_def,
      cylindricalEigenvalue_def]
    refine Real.sqrt_lt_sqrt (cylindricalEigenSq_nonneg R₀ R₁ 0 0 1) ?_
    have h0 := cylindricalEigenSq_ground_zero_le R₀ R₁ 0 (ℓ := ℓ) hk
    rw [cylindricalEigenSq_zero_left, cylindricalEigenSq_zero_left] at h0
    rw [cylindricalEigenSq_zero_left, cylindricalEigenSq_def]
    linarith [sq_pos_of_pos (div_pos (Nat.cast_pos.mpr hm) (by positivity : 0 < 2 * R₁))]
  have hlt := (circulationMin_rel_of_lam σ R₁ s m ℓ k hℏ hϱ₀ hRf hR₀ hconf).2 hlam
  refine ⟨hlt, ?_⟩; rw [paperCirculationMin_eq_pi_mul, paperCirculationEigenvalue_eq_pi_mul]
  exact mul_lt_mul_of_pos_left hlt Real.pi_pos

/-- Adjacent `s`-level spacing `|Γ_{s; m, ℓ, k} - Γ_{s + 1; m, ℓ, k}|` (repaired; line 666). -/
def circulationLevelGap (ℏ Rf μTilde σ R₀ R₁ : ℝ) (s m ℓ k : ℕ) : ℝ :=
  |circulationEigenvalue ℏ Rf μTilde σ R₀ R₁ s m ℓ k -
    circulationEigenvalue ℏ Rf μTilde σ R₀ R₁ (s + 1) m ℓ k|
/-- Adjacent `s`-level spacing for `paperCirculationEigenvalue`. -/
def paperCirculationLevelGap (ℏ Rf μTilde σ R₀ R₁ : ℝ) (s m ℓ k : ℕ) : ℝ :=
  |paperCirculationEigenvalue ℏ Rf μTilde σ R₀ R₁ s m ℓ k -
    paperCirculationEigenvalue ℏ Rf μTilde σ R₀ R₁ (s + 1) m ℓ k|
theorem paperCirculationLevelGap_eq_pi_mul (ℏ Rf μTilde σ R₀ R₁ : ℝ) (s m ℓ k : ℕ) :
    paperCirculationLevelGap ℏ Rf μTilde σ R₀ R₁ s m ℓ k =
      Real.pi * circulationLevelGap ℏ Rf μTilde σ R₀ R₁ s m ℓ k := by
  rw [paperCirculationLevelGap, circulationLevelGap, paperCirculationEigenvalue_eq_pi_mul,
    paperCirculationEigenvalue_eq_pi_mul, ← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
private lemma circulationLevelGap_eq_mul_eigenvalue (ℏ Rf μTilde σ R₀ R₁ : ℝ) (s m ℓ k : ℕ) :
    circulationLevelGap ℏ Rf μTilde σ R₀ R₁ s m ℓ k = (|ℏ * Rf / (Real.pi * μTilde)| *
      (σ ^ 2 / (oscRadiusFactor σ s * oscRadiusFactor σ (s + 1)))) *
        cylindricalEigenvalue R₀ R₁ m ℓ k := by
  have hs := oscRadiusFactor_pos σ s; have hs1 := oscRadiusFactor_pos σ (s + 1)
  have hdiff : 1 / oscRadiusFactor σ s - 1 / oscRadiusFactor σ (s + 1) =
      σ ^ 2 / (oscRadiusFactor σ s * oscRadiusFactor σ (s + 1)) := by
    rw [div_sub_div _ _ hs.ne' hs1.ne', oscRadiusFactor_succ]; ring
  rw [circulationLevelGap, show circulationEigenvalue ℏ Rf μTilde σ R₀ R₁ s m ℓ k -
      circulationEigenvalue ℏ Rf μTilde σ R₀ R₁ (s + 1) m ℓ k = (ℏ * Rf / (Real.pi * μTilde)) *
        (1 / oscRadiusFactor σ s - 1 / oscRadiusFactor σ (s + 1)) *
        cylindricalEigenvalue R₀ R₁ m ℓ k by
    rw [circulationEigenvalue, circulationEigenvalue]; ring,
    hdiff, abs_mul, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg σ) (mul_pos hs hs1).le),
    abs_of_nonneg (cylindricalEigenvalue_nonneg R₀ R₁ m ℓ k)]
private lemma levelGap_le_of_eigenvalue_le (ℏ Rf μTilde σ R₀ R₁ : ℝ) (s m₀ m ℓ k : ℕ)
    (hlam : cylindricalEigenvalue R₀ R₁ m₀ 0 1 ≤ cylindricalEigenvalue R₀ R₁ m ℓ k) :
    circulationLevelGap ℏ Rf μTilde σ R₀ R₁ s m₀ 0 1 ≤
        circulationLevelGap ℏ Rf μTilde σ R₀ R₁ s m ℓ k ∧
      paperCirculationLevelGap ℏ Rf μTilde σ R₀ R₁ s m₀ 0 1 ≤
        paperCirculationLevelGap ℏ Rf μTilde σ R₀ R₁ s m ℓ k := by
  have hle : circulationLevelGap ℏ Rf μTilde σ R₀ R₁ s m₀ 0 1 ≤
      circulationLevelGap ℏ Rf μTilde σ R₀ R₁ s m ℓ k := by
    rw [circulationLevelGap_eq_mul_eigenvalue, circulationLevelGap_eq_mul_eigenvalue]
    exact mul_le_mul_of_nonneg_left hlam
      (by have := oscRadiusFactor_pos σ s; have := oscRadiusFactor_pos σ (s + 1); positivity)
  refine ⟨hle, ?_⟩; rw [paperCirculationLevelGap_eq_pi_mul, paperCirculationLevelGap_eq_pi_mul]
  exact mul_le_mul_of_nonneg_left hle Real.pi_pos.le
/-- Mode `(0, 0, 1)` minimizes `circulationLevelGap` over `0 ≤ m, ℓ` and `1 ≤ k` (`line 666`). -/
theorem circulationLevelGap_ground_zero_le (ℏ Rf μTilde σ R₀ R₁ : ℝ) (s m ℓ : ℕ) {k : ℕ}
    (hk : 1 ≤ k) : circulationLevelGap ℏ Rf μTilde σ R₀ R₁ s 0 0 1 ≤
        circulationLevelGap ℏ Rf μTilde σ R₀ R₁ s m ℓ k ∧
      paperCirculationLevelGap ℏ Rf μTilde σ R₀ R₁ s 0 0 1 ≤
        paperCirculationLevelGap ℏ Rf μTilde σ R₀ R₁ s m ℓ k :=
  levelGap_le_of_eigenvalue_le ℏ Rf μTilde σ R₀ R₁ s 0 m ℓ k
    (cylindricalEigenvalue_ground_zero_le R₀ R₁ m hk)
/-- Mode `(1, 0, 1)` minimizes `circulationLevelGap` over `1 ≤ m`, `0 ≤ ℓ`, `1 ≤ k`. -/
theorem circulationLevelGap_ground_one_le (ℏ Rf μTilde σ R₀ R₁ : ℝ) (s : ℕ) {m : ℕ} (ℓ : ℕ)
    {k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) : circulationLevelGap ℏ Rf μTilde σ R₀ R₁ s 1 0 1 ≤
        circulationLevelGap ℏ Rf μTilde σ R₀ R₁ s m ℓ k ∧
      paperCirculationLevelGap ℏ Rf μTilde σ R₀ R₁ s 1 0 1 ≤
        paperCirculationLevelGap ℏ Rf μTilde σ R₀ R₁ s m ℓ k :=
  levelGap_le_of_eigenvalue_le ℏ Rf μTilde σ R₀ R₁ s 1 m ℓ k
    (cylindricalEigenvalue_ground_one_le R₀ R₁ hm hk)
/-- Boundary level-spacing identity at `quantizedRadius Rf σ s = R₀`. -/
theorem paperCirculationLevelGap_boundary_eq {ℏ ϱ₀ Rf σ R₀ : ℝ} (R₁ : ℝ) (s : ℕ) (hℏ : 0 ≤ ℏ)
    (hϱ₀ : 0 < ϱ₀) (hRf : 0 < Rf) (hR₀ : 0 < R₀) (hRs : quantizedRadius Rf σ s = R₀) :
    paperCirculationLevelGap ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s 0 0 1 =
      (ℏ / naturalVortexMass ϱ₀ Rf) * σ ^ 2 * Real.besselJNatZero 0 1 * (Rf / R₀) ^ 5 *
        (1 / (1 + σ ^ 2 / oscRadiusFactor σ s)) := by
  have hμ := naturalVortexMass_pos hϱ₀ hRf; have hosc := oscRadiusFactor_pos σ s
  have hosc_eq : oscRadiusFactor σ s = (R₀ / Rf) ^ 2 := by
    have hsq := congrArg (· ^ 2) hRs; rw [sq_quantizedRadius, quantizedRadiusSq] at hsq
    field_simp [hRf.ne']; linarith
  have hsucc : oscRadiusFactor σ (s + 1) =
      oscRadiusFactor σ s * (1 + σ ^ 2 / oscRadiusFactor σ s) := by
    rw [oscRadiusFactor_succ]; field_simp [hosc.ne']
  rw [paperCirculationLevelGap_eq_pi_mul, circulationLevelGap_eq_mul_eigenvalue,
    cylindricalEigenvalue_zero_zero_one R₁ hR₀.le,
    abs_of_nonneg (div_nonneg (mul_nonneg hℏ hRf.le) (mul_pos Real.pi_pos hμ).le), hsucc,
    show oscRadiusFactor σ s * (oscRadiusFactor σ s * (1 + σ ^ 2 / oscRadiusFactor σ s)) =
      oscRadiusFactor σ s ^ 2 * (1 + σ ^ 2 / oscRadiusFactor σ s) by ring, hosc_eq]
  field_simp [Real.pi_ne_zero, hμ.ne', hRf.ne', hR₀.ne',
    (by positivity : 1 + σ ^ 2 / (R₀ / Rf) ^ 2 ≠ 0)]
/-- Repaired boundary level-spacing (`1 / π` times `\label{quant_min}`, **Erratum 7**). -/
theorem circulationLevelGap_boundary_eq {ℏ ϱ₀ Rf σ R₀ : ℝ} (R₁ : ℝ) (s : ℕ) (hℏ : 0 ≤ ℏ)
    (hϱ₀ : 0 < ϱ₀) (hRf : 0 < Rf) (hR₀ : 0 < R₀) (hRs : quantizedRadius Rf σ s = R₀) :
    circulationLevelGap ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s 0 0 1 =
      (1 / Real.pi) * ((ℏ / naturalVortexMass ϱ₀ Rf) * σ ^ 2 * Real.besselJNatZero 0 1 *
        (Rf / R₀) ^ 5 * (1 / (1 + σ ^ 2 / oscRadiusFactor σ s))) := by
  have hp := paperCirculationLevelGap_boundary_eq R₁ s hℏ hϱ₀ hRf hR₀ hRs
  rw [paperCirculationLevelGap_eq_pi_mul] at hp; rw [← hp]; field_simp [Real.pi_ne_zero]
/-- `1 + O(1 / s)` bound on the boundary level-gap correction factor. -/
theorem isBigO_levelGapCorrection_sub_one (σ : ℝ) : (fun s : ℕ ↦
    1 / (1 + σ ^ 2 / oscRadiusFactor σ s) - 1) =O[atTop] (fun s : ℕ ↦ 1 / (s : ℝ)) := by
  refine IsBigO.of_bound 1 ?_; filter_upwards [eventually_ge_atTop 1] with s hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs; have hosc := oscRadiusFactor_pos σ s
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hs_pos),
    show 1 / (1 + σ ^ 2 / oscRadiusFactor σ s) - 1 = -(σ ^ 2 / (oscRadiusFactor σ s + σ ^ 2)) by
      field_simp [hosc.ne', (by positivity : oscRadiusFactor σ s + σ ^ 2 ≠ 0)]; ring,
    abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg σ) (by positivity))]
  by_cases hσ : σ = 0; · simp [hσ, hs_pos.le]
  · have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    refine (div_le_div_of_nonneg_left hσ2.le (mul_pos hσ2 hs_pos) ?_).trans_eq
      (by field_simp [hσ2.ne']); rw [oscRadiusFactor]; nlinarith
/-- `O(ℏ²)` scaling of `circulationLevelGap` and `paperCirculationLevelGap` (`line 671`). -/
theorem isBigO_circulationLevelGap_quantumScaleSigma (Rf μTilde : ℝ) {t₀ E₀ : ℝ}
    (ht₀ : 0 < t₀) (hE₀ : 0 < E₀) (R₀ R₁ : ℝ) (s m ℓ k : ℕ) :
    ((fun ℏ : ℝ ↦ circulationLevelGap ℏ Rf μTilde (quantumScaleSigma ℏ t₀ E₀) R₀ R₁ s m ℓ k)
        =O[𝓝[≥] (0 : ℝ)] (fun ℏ : ℝ ↦ ℏ ^ 2)) ∧ ((fun ℏ : ℝ ↦ paperCirculationLevelGap ℏ Rf μTilde
          (quantumScaleSigma ℏ t₀ E₀) R₀ R₁ s m ℓ k) =O[𝓝[≥] (0 : ℝ)] (fun ℏ : ℝ ↦ ℏ ^ 2)) := by
  have hb : (fun ℏ : ℝ ↦ circulationLevelGap ℏ Rf μTilde
      (quantumScaleSigma ℏ t₀ E₀) R₀ R₁ s m ℓ k) =O[𝓝[≥] (0 : ℝ)] (fun ℏ : ℝ ↦ ℏ ^ 2) := by
    refine IsBigO.of_bound (|Rf / (Real.pi * μTilde)| * cylindricalEigenvalue R₀ R₁ m ℓ k /
      (t₀ * E₀)) ?_; filter_upwards [self_mem_nhdsWithin] with ℏ (hℏ : 0 ≤ ℏ)
    set σ := quantumScaleSigma ℏ t₀ E₀
    have hdiv : (ℏ / (t₀ * E₀)) / (oscRadiusFactor σ s * oscRadiusFactor σ (s + 1)) ≤
        ℏ / (t₀ * E₀) := div_le_self (div_nonneg hℏ (mul_pos ht₀ hE₀).le)
      (one_le_mul_of_one_le_of_one_le (one_le_oscRadiusFactor σ s) (one_le_oscRadiusFactor σ _))
    rw [Real.norm_of_nonneg (by rw [circulationLevelGap]; positivity),
      Real.norm_of_nonneg (sq_nonneg ℏ), circulationLevelGap_eq_mul_eigenvalue,
      show ℏ * Rf / (Real.pi * μTilde) = ℏ * (Rf / (Real.pi * μTilde)) by ring,
      abs_mul, abs_of_nonneg hℏ, sq_quantumScaleSigma hℏ ht₀.le hE₀.le]
    have hle := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hdiv (cylindricalEigenvalue_nonneg R₀ R₁ m ℓ k))
      (mul_nonneg hℏ (abs_nonneg (Rf / (Real.pi * μTilde))))
    linarith [show (ℏ * |Rf / (Real.pi * μTilde)|) *
      (ℏ / (t₀ * E₀)) * cylindricalEigenvalue R₀ R₁ m ℓ k =
      (|Rf / (Real.pi * μTilde)| * cylindricalEigenvalue R₀ R₁ m ℓ k / (t₀ * E₀)) * ℏ ^ 2 by ring]
  exact ⟨hb, by simpa only [paperCirculationLevelGap_eq_pi_mul] using hb.const_mul_left Real.pi⟩

/-- Conditional vortex evolution time `t̃ = t₀ τ` (`Talalov_oct24.tex`, line 682). -/
def conditionalTime (t₀ τ : ℝ) : ℝ := t₀ * τ
/-- Pure-state vortex time scale `𝔗_{[w]} = 4π R_s² / Γ` (`Talalov_oct24.tex`, line 692). -/
def vortexStateTimeScale (Rf σ Γ : ℝ) (s : ℕ) : ℝ := 4 * Real.pi * quantizedRadius Rf σ s ^ 2 / Γ
theorem vortexStateTimeScale_pos {Rf Γ : ℝ} (σ : ℝ) (s : ℕ) (hRf : 0 < Rf) (hΓ : 0 < Γ) :
    0 < vortexStateTimeScale Rf σ Γ s :=
  div_pos (mul_pos (by positivity) (sq_pos_of_pos (quantizedRadius_pos hRf σ s))) hΓ
/-- Repaired maximal domain time scale `𝔗_{max} = 4π² ϱ₀ R₀⁵ / (ℏ ζ^{(0)}_1)` (**Erratum 7**). -/
def maxVortexTimeScale (ℏ ϱ₀ R₀ : ℝ) : ℝ :=
  4 * Real.pi ^ 2 * ϱ₀ * R₀ ^ 5 / (ℏ * Real.besselJNatZero 0 1)
/-- Literal maximal domain time scale `4π ϱ₀ R₀⁵ / (ℏ ζ^{(0)}_1)` (`line 696`). -/
def paperMaxVortexTimeScale (ℏ ϱ₀ R₀ : ℝ) : ℝ :=
  4 * Real.pi * ϱ₀ * R₀ ^ 5 / (ℏ * Real.besselJNatZero 0 1)
theorem maxVortexTimeScale_eq_pi_mul (ℏ ϱ₀ R₀ : ℝ) :
    maxVortexTimeScale ℏ ϱ₀ R₀ = Real.pi * paperMaxVortexTimeScale ℏ ϱ₀ R₀ := by
  rw [maxVortexTimeScale, paperMaxVortexTimeScale]; ring
private lemma four_pi_R₀_sq_div_circulationMin {ℏ ϱ₀ R₀ : ℝ} (hℏ : 0 < ℏ) (hϱ₀ : 0 < ϱ₀)
    (hR₀ : 0 < R₀) : 4 * Real.pi * R₀ ^ 2 / circulationMin ℏ ϱ₀ R₀ = maxVortexTimeScale ℏ ϱ₀ R₀ :=
  by rw [circulationMin, maxVortexTimeScale]
     have hz := (Real.besselJNatZero_pos 0 le_rfl).ne'
     field_simp [hℏ.ne', hϱ₀.ne', hR₀.ne', Real.pi_ne_zero, hz]
/-- Under `quantizedRadius Rf σ s ≤ R₀` and `1 ≤ k`, `vortexStateTimeScale ∈ (0, 𝔗_{max}]`. -/
theorem vortexStateTimeScale_mem_Ioc {ℏ ϱ₀ Rf R₀ : ℝ} (σ R₁ : ℝ) (s m ℓ : ℕ) {k : ℕ}
    (hℏ : 0 < ℏ) (hϱ₀ : 0 < ϱ₀) (hRf : 0 < Rf) (hR₀ : 0 < R₀) (hk : 1 ≤ k)
    (hconf : quantizedRadius Rf σ s ≤ R₀) : vortexStateTimeScale Rf σ
        (circulationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k) s ∈
      Set.Ioc 0 (maxVortexTimeScale ℏ ϱ₀ R₀) ∧ vortexStateTimeScale Rf σ
        (paperCirculationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k) s ∈
      Set.Ioc 0 (paperMaxVortexTimeScale ℏ ϱ₀ R₀) := by
  have hpos := vortexStateTimeScale_pos σ s hRf
    (circulationEigenvalue_pos σ R₁ s m ℓ hℏ hRf (naturalVortexMass_pos hϱ₀ hRf) hR₀ hk)
  have hRs2 := pow_le_pow_left₀ (quantizedRadius_pos hRf σ s).le hconf 2
  have hle : vortexStateTimeScale Rf σ (circulationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀
      R₁ s m ℓ k) s ≤ maxVortexTimeScale ℏ ϱ₀ R₀ := by
    rw [vortexStateTimeScale, ← four_pi_R₀_sq_div_circulationMin hℏ hϱ₀ hR₀]
    exact div_le_div₀ (by positivity) (by nlinarith [Real.pi_pos]) (circulationMin_pos hℏ hϱ₀ hR₀)
      (circulationMin_le_circulationEigenvalue σ R₁ s m ℓ hℏ hϱ₀ hRf hR₀ hk hconf).1
  have hp : vortexStateTimeScale Rf σ (paperCirculationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ
      R₀ R₁ s m ℓ k) s = vortexStateTimeScale Rf σ (circulationEigenvalue ℏ Rf
        (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k) s / Real.pi := by
    rw [vortexStateTimeScale, vortexStateTimeScale, paperCirculationEigenvalue_eq_pi_mul]; ring
  rw [hp]; exact ⟨⟨hpos, hle⟩, div_pos hpos Real.pi_pos,
    by rwa [div_le_iff₀ Real.pi_pos, mul_comm, ← maxVortexTimeScale_eq_pi_mul]⟩
/-- For Dirichlet modes (`1 ≤ m`, `0 < R₁`), `vortexStateTimeScale ∈ (0, 𝔗_{max})` (line 694). -/
theorem vortexStateTimeScale_mem_Ioo {ℏ ϱ₀ Rf R₀ R₁ : ℝ} (σ : ℝ) (s : ℕ) {m : ℕ} (ℓ : ℕ) {k : ℕ}
    (hℏ : 0 < ℏ) (hϱ₀ : 0 < ϱ₀) (hRf : 0 < Rf) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hconf : quantizedRadius Rf σ s ≤ R₀) : vortexStateTimeScale Rf σ
        (circulationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k) s ∈
      Set.Ioo 0 (maxVortexTimeScale ℏ ϱ₀ R₀) ∧ vortexStateTimeScale Rf σ
        (paperCirculationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k) s ∈
      Set.Ioo 0 (paperMaxVortexTimeScale ℏ ϱ₀ R₀) := by
  have hΓ := circulationEigenvalue_pos σ R₁ s m ℓ hℏ hRf (naturalVortexMass_pos hϱ₀ hRf) hR₀ hk
  have hpos := vortexStateTimeScale_pos σ s hRf hΓ
  have hRs2 := pow_le_pow_left₀ (quantizedRadius_pos hRf σ s).le hconf 2
  have hlt : vortexStateTimeScale Rf σ (circulationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ R₀
      R₁ s m ℓ k) s < maxVortexTimeScale ℏ ϱ₀ R₀ := by
    rw [vortexStateTimeScale, ← four_pi_R₀_sq_div_circulationMin hℏ hϱ₀ hR₀]
    exact (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hΓ.le).trans_lt
      (div_lt_div_of_pos_left (by positivity) (circulationMin_pos hℏ hϱ₀ hR₀)
        (circulationMin_lt_circulationEigenvalue σ s ℓ hℏ hϱ₀ hRf hR₀ hR₁ hm hk hconf).1)
  have hp : vortexStateTimeScale Rf σ (paperCirculationEigenvalue ℏ Rf (naturalVortexMass ϱ₀ Rf) σ
      R₀ R₁ s m ℓ k) s = vortexStateTimeScale Rf σ (circulationEigenvalue ℏ Rf
        (naturalVortexMass ϱ₀ Rf) σ R₀ R₁ s m ℓ k) s / Real.pi := by
    rw [vortexStateTimeScale, vortexStateTimeScale, paperCirculationEigenvalue_eq_pi_mul]; ring
  rw [hp]; exact ⟨⟨hpos, hlt⟩, div_pos hpos Real.pi_pos,
    by rwa [div_lt_iff₀ Real.pi_pos, mul_comm, ← maxVortexTimeScale_eq_pi_mul]⟩

/-- Repaired quantized loop `r(t, S) = R_s • 𝔯(t / T_w, S / R_s)` (**Erratum 9**, line 689). -/
def repairedQuantizedLoop (R_s T_w : ℝ) (𝔯 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (t S : ℝ) :
    EuclideanSpace ℝ (Fin 3) := R_s • 𝔯 (t / T_w) (S / R_s)
/-- Literal loop `r_paper(t, S) = R_s • 𝔯(t / T_w, S / (2π R_s))`. -/
def paperQuantizedLoop (R_s T_w : ℝ) (𝔯 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (t S : ℝ) :
    EuclideanSpace ℝ (Fin 3) := R_s • 𝔯 (t / T_w) (S / (2 * Real.pi * R_s))
private lemma norm_deriv_rescaled_loop {R_s L : ℝ} (hR : 0 ≤ R_s) (hL : 0 < L)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {S : ℝ} (hdiff : DifferentiableAt ℝ γ (S / L))
    (hunit : ‖deriv γ (S / L)‖ = 1) : ‖deriv (fun u ↦ R_s • γ (u / L)) S‖ = R_s / L := by
  have hd_in : HasDerivAt (fun u : ℝ ↦ u / L) (1 / L) S := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id S).div_const L
  have hd := (hdiff.hasDerivAt.scomp S hd_in).const_smul R_s
  change HasDerivAt (fun u ↦ R_s • γ (u / L)) _ S at hd; rw [hd.deriv, smul_smul, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hR (one_div_nonneg.mpr hL.le)), hunit, mul_one, mul_one_div]
/-- Unit-speed tangent `‖∂_S r(t, S)‖ = 1` for `repairedQuantizedLoop` (`0 < R_s`). -/
theorem norm_deriv_repairedQuantizedLoop {R_s : ℝ} (hRs : 0 < R_s) (T_w : ℝ)
    {𝔯 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (t S : ℝ)
    (hdiff : DifferentiableAt ℝ (𝔯 (t / T_w)) (S / R_s))
    (hunit : ‖deriv (𝔯 (t / T_w)) (S / R_s)‖ = 1) :
    ‖deriv (repairedQuantizedLoop R_s T_w 𝔯 t) S‖ = 1 :=
  (norm_deriv_rescaled_loop hRs.le hRs hdiff hunit).trans (div_self hRs.ne')
/-- Spatial `2π R_s`-periodicity of `repairedQuantizedLoop` (`R_s ≠ 0`). -/
theorem periodic_repairedQuantizedLoop {R_s : ℝ} (hRs : R_s ≠ 0) (T_w : ℝ)
    {𝔯 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (t : ℝ)
    (hper : Function.Periodic (𝔯 (t / T_w)) (2 * Real.pi)) :
    Function.Periodic (repairedQuantizedLoop R_s T_w 𝔯 t) (2 * Real.pi * R_s) := fun S ↦ by
  rw [repairedQuantizedLoop, repairedQuantizedLoop, add_div, mul_div_cancel_right₀ _ hRs, hper _]
/-- Equivalence of `SatisfiesDimensionalLIE` on `repairedQuantizedLoop` and dimensionless LIE. -/
theorem satisfiesDimensionalLIE_repairedQuantizedLoop_iff {Γ R_s : ℝ} (β₁ : ℝ)
    (hRs : 0 < R_s) (hΓ : Γ ≠ 0) (𝔯 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesDimensionalLIE Γ β₁ (repairedQuantizedLoop R_s (4 * Real.pi * R_s ^ 2 / Γ) 𝔯) ↔
      SatisfiesDimensionlessLIE β₁ 𝔯 := by
  have heq : repairedQuantizedLoop R_s (4 * Real.pi * R_s ^ 2 / Γ) 𝔯 =
      fun t S ↦ R_s • 𝔯 (dimlessTau Γ R_s t) (dimlessXi R_s S) := by
    ext t S i; rw [repairedQuantizedLoop, dimlessTau_def, dimlessXi_def, div_div_eq_mul_div,
      mul_comm t Γ]
  rw [heq]; exact satisfiesDimensionalLIE_rescale_iff hRs hΓ 𝔯
theorem norm_deriv_paperQuantizedLoop {R_s : ℝ} (hRs : 0 < R_s) (T_w : ℝ)
    {𝔯 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (t S : ℝ)
    (hdiff : DifferentiableAt ℝ (𝔯 (t / T_w)) (S / (2 * Real.pi * R_s)))
    (hunit : ‖deriv (𝔯 (t / T_w)) (S / (2 * Real.pi * R_s))‖ = 1) :
    ‖deriv (paperQuantizedLoop R_s T_w 𝔯 t) S‖ = 1 / (2 * Real.pi) :=
  (norm_deriv_rescaled_loop hRs.le (by positivity) hdiff hunit).trans
    (by field_simp [hRs.ne', Real.pi_ne_zero])
/-- **Erratum 9 arc-length disproof** on `ringCurve₀`: `‖∂_S r_paper‖ = 1 / (2π) ≠ 1`. -/
theorem norm_deriv_paperQuantizedLoop_ringCurve₀ (q : EuclideanSpace ℝ (Fin 3)) {R_s : ℝ}
    (hRs : 0 < R_s) (T_w β₁ φ₀ t S : ℝ) :
    ‖deriv (paperQuantizedLoop R_s T_w (ringCurve₀ q R_s β₁ φ₀) t) S‖ = 1 / (2 * Real.pi) ∧
      ‖deriv (paperQuantizedLoop R_s T_w (ringCurve₀ q R_s β₁ φ₀) t) S‖ ≠ 1 := by
  have hlie := (satisfiesPerturbedLIE_zero_eps_iff β₁ 0 (ringCurve₀ q R_s β₁ φ₀)).mp
    (satisfiesPerturbedLIE_ringCurve₀ q R_s β₁ φ₀ 0) |>.1
  have hn := norm_deriv_paperQuantizedLoop hRs T_w t S (hlie.2.1 (t / T_w) _) (hlie.2.2.2.1 _ _)
  exact ⟨hn, fun h1 ↦ by
    rw [hn, div_eq_one_iff_eq (by positivity)] at h1; linarith [Real.pi_gt_three]⟩
/-- **Erratum 9 PDE disproof**: `paperQuantizedLoop` on `ringCurve₀` fails dimensional LIE. -/
theorem not_satisfiesDimensionalLIE_paperQuantizedLoop_ringCurve₀ (q : EuclideanSpace ℝ (Fin 3))
    {R_s : ℝ} (hRs : 0 < R_s) (Γ T_w β₁ φ₀ : ℝ) :
    ¬ SatisfiesDimensionalLIE Γ β₁ (paperQuantizedLoop R_s T_w (ringCurve₀ q R_s β₁ φ₀)) :=
  fun h ↦ (norm_deriv_paperQuantizedLoop_ringCurve₀ q hRs T_w β₁ φ₀ 0 0).2 (h.2.2.2.1 0 0)
/-- Signed axial propagation velocity `β₁ R_s / T_w` of the quantized vortex ring (`line 699`). -/
def quantizedRingVelocity (β₁ R_s T_w : ℝ) : ℝ := β₁ * R_s / T_w
/-- Propagation speed `𝔳_{[w]} = |β₁| R_s / T_w` of the quantized vortex ring (`line 699`). -/
def quantizedRingSpeed (β₁ R_s T_w : ℝ) : ℝ := |β₁| * R_s / T_w
theorem deriv_repairedQuantizedLoop_rotatingRingCurve_z (q : EuclideanSpace ℝ (Fin 3))
    {R_s T_w : ℝ} (hRs : R_s ≠ 0) (β₁ φ₀ ε ω t S : ℝ) : deriv (fun u ↦ repairedQuantizedLoop R_s
      T_w (rotatingRingCurve q R_s β₁ φ₀ ε ω) u S 2) t = quantizedRingVelocity β₁ R_s T_w := by
  have hfun : (fun u ↦ repairedQuantizedLoop R_s T_w (rotatingRingCurve q R_s β₁ φ₀ ε ω) u S 2) =
      fun u ↦ q 2 + quantizedRingVelocity β₁ R_s T_w * u := by
    ext u; simp only [repairedQuantizedLoop, rotatingRingCurve_def, ringCurve₀_def,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, cylEx_apply_two, cylEy_apply_two,
      cylEz_apply_two, quantizedRingVelocity]; field_simp [hRs]; ring
  rw [hfun]; exact (((hasDerivAt_id t).const_mul (quantizedRingVelocity β₁ R_s T_w)).const_add
    (q 2) |>.congr_deriv (by ring)).deriv
/-- Absolute axial speed `|∂_t r_z| = |β₁| R_s / T_w` on `rotatingRingCurve` and `ringCurve₀`. -/
theorem abs_deriv_repairedQuantizedLoop_rotatingRingCurve_z (q : EuclideanSpace ℝ (Fin 3))
    {R_s T_w : ℝ} (hRs : 0 < R_s) (hTw : 0 < T_w) (β₁ φ₀ ε ω t S : ℝ) :
    |deriv (fun u ↦ repairedQuantizedLoop R_s T_w (rotatingRingCurve q R_s β₁ φ₀ ε ω) u S 2) t| =
        quantizedRingSpeed β₁ R_s T_w ∧
      |deriv (fun u ↦ repairedQuantizedLoop R_s T_w (ringCurve₀ q R_s β₁ φ₀) u S 2) t| =
        quantizedRingSpeed β₁ R_s T_w := by
  have hrot : ∀ ε' ω', |deriv (fun u ↦ repairedQuantizedLoop R_s T_w
      (rotatingRingCurve q R_s β₁ φ₀ ε' ω') u S 2) t| = quantizedRingSpeed β₁ R_s T_w :=
    fun ε' ω' ↦ by rw [deriv_repairedQuantizedLoop_rotatingRingCurve_z q hRs.ne' β₁ φ₀ ε' ω' t S,
      quantizedRingVelocity, quantizedRingSpeed, abs_div, abs_mul, abs_of_pos hRs, abs_of_pos hTw]
  have heq : rotatingRingCurve q R_s β₁ φ₀ 0 0 = ringCurve₀ q R_s β₁ φ₀ := by
    ext τ ξ i; simp [rotatingRingCurve_def]
  exact ⟨hrot ε ω, heq ▸ hrot 0 0⟩
/-- Quantized Kelvin-wave dispersion hierarchy `ω_{[w]}(k_n)` (`Talalov_oct24.tex`, line 702) for a
pure vortex state `[w] = (s, m, ℓ, k)`, evaluating `kelvinDispersion` at the quantized radius
`R_s = quantizedRadius Rf σ s`, circulation `circulationEigenvalue ℏ Rf μTilde σ R₀ R₁ s m ℓ k`,
and wavenumber `k_n = kelvinWaveNumber R_s n`. -/
def quantizedKelvinDispersion (ℏ Rf μTilde σ R₀ R₁ β₁ : ℝ) (s m ℓ k n : ℕ) : ℝ :=
  kelvinDispersion (quantizedRadius Rf σ s) β₁
    (circulationEigenvalue ℏ Rf μTilde σ R₀ R₁ s m ℓ k)
    (kelvinWaveNumber (quantizedRadius Rf σ s) n)
theorem quantizedKelvinDispersion_def (ℏ Rf μTilde σ R₀ R₁ β₁ : ℝ) (s m ℓ k n : ℕ) :
    quantizedKelvinDispersion ℏ Rf μTilde σ R₀ R₁ β₁ s m ℓ k n =
      kelvinDispersion (quantizedRadius Rf σ s) β₁
        (circulationEigenvalue ℏ Rf μTilde σ R₀ R₁ s m ℓ k)
        (kelvinWaveNumber (quantizedRadius Rf σ s) n) := rfl
/-- Closed-form mode frequency of `quantizedKelvinDispersion` (`line 702`). -/
theorem quantizedKelvinDispersion_eq {Rf : ℝ} (hRf : 0 < Rf)
    (ℏ μTilde σ R₀ R₁ β₁ : ℝ) (s m ℓ k n : ℕ) :
    quantizedKelvinDispersion ℏ Rf μTilde σ R₀ R₁ β₁ s m ℓ k n =
      (β₁ * circulationEigenvalue ℏ Rf μTilde σ R₀ R₁ s m ℓ k /
        (4 * Real.pi * quantizedRadius Rf σ s ^ 2)) * kelvinFreqCoeff (n : ℤ) :=
  kelvinDispersion_waveNumber (quantizedRadius_pos hRf σ s) β₁ _ n
/-- Strict positivity of `R_s² k_n² - 1` and `quantizedKelvinDispersion` (`2 ≤ n`, line 702). -/
theorem quantizedKelvinDispersion_pos {ℏ Rf μTilde R₀ β₁ : ℝ} (σ R₁ : ℝ) (s m ℓ : ℕ)
    {k n : ℕ} (hℏ : 0 < ℏ) (hRf : 0 < Rf) (hμ : 0 < μTilde) (hR₀ : 0 < R₀) (hβ₁ : 0 < β₁)
    (hk : 1 ≤ k) (hn : 2 ≤ n) :
    0 < quantizedRadius Rf σ s ^ 2 * (kelvinWaveNumber (quantizedRadius Rf σ s) n) ^ 2 - 1 ∧
      0 < quantizedKelvinDispersion ℏ Rf μTilde σ R₀ R₁ β₁ s m ℓ k n := by
  have hRs : 0 < quantizedRadius Rf σ s := quantizedRadius_pos hRf σ s
  have hΓ : 0 < circulationEigenvalue ℏ Rf μTilde σ R₀ R₁ s m ℓ k :=
    circulationEigenvalue_pos σ R₁ s m ℓ hℏ hRf hμ hR₀ hk
  have hrad := kelvinDispersion_radicand_pos hRs hn
  refine ⟨hrad, ?_⟩
  rw [quantizedKelvinDispersion_def, kelvinDispersion_def, kelvinWaveNumber_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact mul_pos (mul_pos (div_pos (mul_pos hβ₁ hΓ) (by positivity)) (div_pos hn_pos hRs))
    (Real.sqrt_pos.mpr hrad)
end Papers.arxiv_2309_01085
end
