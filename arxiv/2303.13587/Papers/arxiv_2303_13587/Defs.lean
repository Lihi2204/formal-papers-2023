module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruge Lin, "Entanglement Trajectory and its
   Boundary", arXiv:2303.13587v5, https://arxiv.org/abs/2303.13587, DOI:
   https://doi.org/10.22331/q-2024-03-14-1282. Original paper copyright (c) 2023 Ruge Lin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.Renyi.Entropy
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Core Definitions for Entanglement Trajectory and its Boundary

Core quantum information, spectral, boundary curve, asymptotic Rényi/gap, discrete Fourier
transform, and almost-prime state definitions for Ruge Lin's paper *Entanglement Trajectory and
its Boundary* (`arXiv:2303.13587v5`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `Papers.«arxiv-2303.13587»`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_13587

open scoped BigOperators ComplexOrder ENNReal Matrix

/-! ### Section 1: Quantum State, Reduced Density Matrix, Eigenvalues & Gap -/

section QuantumState

/-- Pure-state density matrix `|ψ⟩⟨ψ|` associated with a state vector `ψ : ι → ℂ`. -/
def pureDensityMatrix {ι : Type*} (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec ψ (star ψ)

theorem pureDensityMatrix_def {ι : Type*} (ψ : ι → ℂ) :
    pureDensityMatrix ψ = Matrix.vecMulVec ψ (star ψ) := by rfl

@[simp] theorem pureDensityMatrix_apply {ι : Type*} (ψ : ι → ℂ) (i j : ι) :
    pureDensityMatrix ψ i j = ψ i * star (ψ j) := by rfl

theorem isHermitian_pureDensityMatrix {ι : Type*} (ψ : ι → ℂ) :
    (pureDensityMatrix ψ).IsHermitian := by
  ext i j; simp [pureDensityMatrix_apply, mul_comm]

theorem posSemidef_pureDensityMatrix {ι : Type*} [Finite ι] (ψ : ι → ℂ) :
    (pureDensityMatrix ψ).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star ψ

theorem trace_pureDensityMatrix {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    (pureDensityMatrix ψ).trace = ((∑ i, ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  simp [Matrix.trace, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem isDensityMatrix_pureDensityMatrix {ι : Type*} [Fintype ι] {ψ : ι → ℂ}
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) : (pureDensityMatrix ψ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨posSemidef_pureDensityMatrix ψ, by rw [trace_pureDensityMatrix, hψ, Complex.ofReal_one]⟩

/-- Reduced density matrix `ρ_A = Tr_B(|ψ⟩⟨ψ|)` of a bipartite vector `ψ : α × β → ℂ`. -/
def reducedDensityMatrix {α β : Type*} [Fintype β] (ψ : α × β → ℂ) : Matrix α α ℂ :=
  (pureDensityMatrix ψ).partialTraceRight

theorem reducedDensityMatrix_def {α β : Type*} [Fintype β] (ψ : α × β → ℂ) :
    reducedDensityMatrix ψ = (pureDensityMatrix ψ).partialTraceRight := by rfl

@[simp] theorem reducedDensityMatrix_apply {α β : Type*} [Fintype β] (ψ : α × β → ℂ)
    (a₁ a₂ : α) : reducedDensityMatrix ψ a₁ a₂ = ∑ b : β, ψ (a₁, b) * star (ψ (a₂, b)) := by
  simp [reducedDensityMatrix_def, Matrix.partialTraceRight_apply]

theorem isHermitian_reducedDensityMatrix {α β : Type*} [Fintype β] (ψ : α × β → ℂ) :
    (reducedDensityMatrix ψ).IsHermitian := by
  rw [Matrix.IsHermitian, reducedDensityMatrix_def, ← Matrix.partialTraceRight_conjTranspose,
    (isHermitian_pureDensityMatrix ψ).eq]

theorem posSemidef_reducedDensityMatrix {α β : Type*} [Finite α] [Fintype β]
    (ψ : α × β → ℂ) : (reducedDensityMatrix ψ).PosSemidef :=
  (posSemidef_pureDensityMatrix ψ).partialTraceRight

theorem trace_reducedDensityMatrix {α β : Type*} [Fintype α] [Fintype β] (ψ : α × β → ℂ) :
    (reducedDensityMatrix ψ).trace = ((∑ p : α × β, ‖ψ p‖ ^ 2 : ℝ) : ℂ) := by
  rw [reducedDensityMatrix_def, Matrix.trace_partialTraceRight, trace_pureDensityMatrix]

theorem isDensityMatrix_reducedDensityMatrix {α β : Type*} [Fintype α] [Fintype β]
    {ψ : α × β → ℂ} (hψ : ∑ p : α × β, ‖ψ p‖ ^ 2 = 1) :
    (reducedDensityMatrix ψ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_reducedDensityMatrix ψ,
    by rw [trace_reducedDensityMatrix, hψ, Complex.ofReal_one]⟩

/-- Matrix product factorization `reducedDensityMatrix ψ = Z * Zᴴ` with `Z a b = ψ (a, b)`. -/
theorem reducedDensityMatrix_eq_mul_conjTranspose {α β : Type*} [Fintype β] (ψ : α × β → ℂ) :
    reducedDensityMatrix ψ =
      (Matrix.of fun a b ↦ ψ (a, b)) * (Matrix.of fun a b ↦ ψ (a, b))ᴴ := by
  ext a₁ a₂; simp [Matrix.mul_apply]

/-- Dominant (largest) eigenvalue `λ₀` of a Hermitian matrix `ρ` on a nonempty index type. -/
def dominantEigenvalue {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (ρ : Matrix α α ℂ) (hρ : ρ.IsHermitian) : ℝ :=
  hρ.eigenvalues₀ ⟨0, Fintype.card_pos⟩

theorem dominantEigenvalue_def {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (ρ : Matrix α α ℂ) (hρ : ρ.IsHermitian) :
    dominantEigenvalue ρ hρ = hρ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by rfl

theorem dominantEigenvalue_nonneg {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) : 0 ≤ dominantEigenvalue ρ hρ.isHermitian :=
  hρ.eigenvalues₀_nonneg ⟨0, Fintype.card_pos⟩

theorem eigenvalues₀_le_dominantEigenvalue {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsHermitian) (i : Fin (Fintype.card α)) :
    hρ.eigenvalues₀ i ≤ dominantEigenvalue ρ hρ :=
  hρ.eigenvalues₀_antitone (Fin.zero_le i)

theorem eigenvalues_le_dominantEigenvalue {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsHermitian) (i : α) :
    hρ.eigenvalues i ≤ dominantEigenvalue ρ hρ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card α))
  rw [← e.apply_symm_apply i, hρ.eigenvalues_apply_equivOfCardEq]
  exact hρ.eigenvalues₀_antitone (Fin.zero_le _)

/-- Subdominant (second-largest) eigenvalue `λ₁` of a Hermitian matrix `ρ` when `2 ≤ |α|`. -/
def subdominantEigenvalue {α : Type*} [Fintype α] [DecidableEq α] (hα : 2 ≤ Fintype.card α)
    (ρ : Matrix α α ℂ) (hρ : ρ.IsHermitian) : ℝ :=
  hρ.eigenvalues₀ ⟨1, by omega⟩

theorem subdominantEigenvalue_def {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 2 ≤ Fintype.card α) (ρ : Matrix α α ℂ) (hρ : ρ.IsHermitian) :
    subdominantEigenvalue hα ρ hρ = hρ.eigenvalues₀ ⟨1, by omega⟩ := by rfl

theorem subdominantEigenvalue_le_dominantEigenvalue {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (hα : 2 ≤ Fintype.card α) {ρ : Matrix α α ℂ} (hρ : ρ.IsHermitian) :
    subdominantEigenvalue hα ρ hρ ≤ dominantEigenvalue ρ hρ :=
  hρ.eigenvalues₀_antitone (by simp)

theorem subdominantEigenvalue_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 2 ≤ Fintype.card α) {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ subdominantEigenvalue hα ρ hρ.isHermitian :=
  hρ.eigenvalues₀_nonneg ⟨1, by omega⟩

/-- Entanglement spectrum energy level `ξ(x) = -ln x`. -/
def entanglementEnergy (x : ℝ) : ℝ := -Real.log x

theorem entanglementEnergy_def : entanglementEnergy = fun x ↦ -Real.log x := by rfl

@[simp] theorem entanglementEnergy_apply (x : ℝ) : entanglementEnergy x = -Real.log x := by rfl

/-- Entanglement gap `δξ = ln λ₀ - ln λ₁` between dominant and subdominant eigenvalues. -/
def entanglementGap {α : Type*} [Fintype α] [DecidableEq α] (hα : 2 ≤ Fintype.card α)
    (ρ : Matrix α α ℂ) (hρ : ρ.IsHermitian) : ℝ :=
  let _ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  Real.log (dominantEigenvalue ρ hρ) - Real.log (subdominantEigenvalue hα ρ hρ)

theorem entanglementGap_def {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (hα : 2 ≤ Fintype.card α) (ρ : Matrix α α ℂ) (hρ : ρ.IsHermitian) :
    entanglementGap hα ρ hρ =
      Real.log (dominantEigenvalue ρ hρ) - Real.log (subdominantEigenvalue hα ρ hρ) := by rfl

theorem entanglementGap_eq_sub_energy {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (hα : 2 ≤ Fintype.card α) (ρ : Matrix α α ℂ) (hρ : ρ.IsHermitian) :
    entanglementGap hα ρ hρ =
      entanglementEnergy (subdominantEigenvalue hα ρ hρ) -
        entanglementEnergy (dominantEigenvalue ρ hρ) := by
  rw [entanglementGap_def, entanglementEnergy_apply, entanglementEnergy_apply]; ring

end QuantumState

/-! ### Section 2: Rényi Entropy and Spectral PMF Bridge -/

section RenyiEntropy

private theorem sum_eigenvalues_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    ∑ i, hρ.eigenvalues i = 1 := by
  have h := hρ.trace_eq_sum_eigenvalues; rw [htr] at h
  simpa using (congr_arg Complex.re h).symm

/-- Probability mass function on `α` formed from the eigenvalues of a density matrix `ρ`. -/
def spectralPMF {α : Type*} [Fintype α] [DecidableEq α] (ρ : Matrix α α ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) : PMF α :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (hρ.isHermitian.eigenvalues i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hρ.eigenvalues_nonneg i),
      sum_eigenvalues_eq_one hρ.isHermitian htr, ENNReal.ofReal_one])

theorem spectralPMF_def {α : Type*} [Fintype α] [DecidableEq α] (ρ : Matrix α α ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (spectralPMF ρ hρ htr : α → ℝ≥0∞) =
      fun i ↦ ENNReal.ofReal (hρ.isHermitian.eigenvalues i) := by rfl

@[simp] theorem spectralPMF_apply {α : Type*} [Fintype α] [DecidableEq α] (ρ : Matrix α α ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (i : α) :
    spectralPMF ρ hρ htr i = ENNReal.ofReal (hρ.isHermitian.eigenvalues i) := by rfl

theorem toReal_spectralPMF_apply {α : Type*} [Fintype α] [DecidableEq α] (ρ : Matrix α α ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (i : α) :
    (spectralPMF ρ hρ htr i).toReal = hρ.isHermitian.eigenvalues i := by
  rw [spectralPMF_apply, ENNReal.toReal_ofReal (hρ.eigenvalues_nonneg i)]

/-- Matrix Rényi entropy `E_d(ρ)` of degree `d` (`E_0 = ln |α|`, `E_1 = vonNeumannEntropy`). -/
def matrixRenyiEntropy {α : Type*} [Fintype α] [DecidableEq α] (d : ℝ)
    (ρ : Matrix α α ℂ) (hρ : ρ.IsHermitian) : ℝ :=
  if d = 0 then Real.log (Fintype.card α)
  else if d = 1 then ρ.vonNeumannEntropy
  else (1 - d)⁻¹ * Real.log (∑ i : α, (hρ.eigenvalues i) ^ d)

theorem matrixRenyiEntropy_def {α : Type*} [Fintype α] [DecidableEq α] (d : ℝ)
    (ρ : Matrix α α ℂ) (hρ : ρ.IsHermitian) :
    matrixRenyiEntropy d ρ hρ = if d = 0 then Real.log (Fintype.card α) else
      if d = 1 then ρ.vonNeumannEntropy
      else (1 - d)⁻¹ * Real.log (∑ i : α, (hρ.eigenvalues i) ^ d) := by rfl

@[simp] theorem matrixRenyiEntropy_zero {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : Matrix α α ℂ) (hρ : ρ.IsHermitian) :
    matrixRenyiEntropy 0 ρ hρ = Real.log (Fintype.card α) := by simp [matrixRenyiEntropy_def]

@[simp] theorem matrixRenyiEntropy_one {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : Matrix α α ℂ) (hρ : ρ.IsHermitian) :
    matrixRenyiEntropy 1 ρ hρ = ρ.vonNeumannEntropy := by simp [matrixRenyiEntropy_def]

theorem matrixRenyiEntropy_of_ne {α : Type*} [Fintype α] [DecidableEq α] {d : ℝ}
    (hd0 : d ≠ 0) (hd1 : d ≠ 1) (ρ : Matrix α α ℂ) (hρ : ρ.IsHermitian) :
    matrixRenyiEntropy d ρ hρ = (1 - d)⁻¹ * Real.log (∑ i : α, (hρ.eigenvalues i) ^ d) := by
  simp [matrixRenyiEntropy_def, hd0, hd1]

/-- For a density matrix `ρ`, `matrixRenyiEntropy 1` agrees with `pmfShannonEntropy`. -/
theorem matrixRenyiEntropy_one_eq_toReal_pmfShannonEntropy {α : Type*} [Fintype α]
    [DecidableEq α] {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    matrixRenyiEntropy 1 ρ hρ.isHermitian =
      (InformationTheory.pmfShannonEntropy (spectralPMF ρ hρ htr)).toReal := by
  have htr_re : RCLike.re ρ.trace = 1 := by rw [htr, RCLike.one_re]
  have hnonneg : 0 ≤ ρ.vonNeumannEntropy := hρ.vonNeumannEntropy_nonneg htr_re.le
  rw [hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog] at hnonneg
  have hnonneg' : 0 ≤ ∑ x : α,
      -(spectralPMF ρ hρ htr x).toReal * Real.log (spectralPMF ρ hρ htr x).toReal := by
    refine hnonneg.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [toReal_spectralPMF_apply, Real.negMulLog, neg_mul]
  rw [matrixRenyiEntropy_one, InformationTheory.pmfShannonEntropy_fintype,
    ENNReal.toReal_ofReal hnonneg', hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toReal_spectralPMF_apply, Real.negMulLog, neg_mul]

/-- For `0 < d` and `d ≠ 1`, `matrixRenyiEntropy` matches `InformationTheory.pmfRenyiEntropy`. -/
theorem matrixRenyiEntropy_eq_pmfRenyiEntropy {α : Type*} [Fintype α] [DecidableEq α]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≠ 1) {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) :
    matrixRenyiEntropy d ρ hρ.isHermitian =
      (InformationTheory.pmfRenyiEntropy (ENNReal.ofReal d) (spectralPMF ρ hρ htr)).toReal := by
  have hα0 : ENNReal.ofReal d ≠ 0 := by simpa [ENNReal.ofReal_eq_zero] using hd0
  have hα1 : ENNReal.ofReal d ≠ 1 := fun h ↦
    hd1 (by simpa [ENNReal.toReal_ofReal hd0.le] using congr_arg ENNReal.toReal h)
  have hsum_eig : ∑ i, hρ.isHermitian.eigenvalues i = 1 :=
    sum_eigenvalues_eq_one hρ.isHermitian htr
  have hle_one (i : α) : hρ.isHermitian.eigenvalues i ≤ 1 :=
    hsum_eig ▸ Finset.single_le_sum (fun j _ ↦ hρ.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hpos_eig : ∃ i : α, 0 < hρ.isHermitian.eigenvalues i := by
    by_contra hnone; push Not at hnone
    have : ∑ i, hρ.isHermitian.eigenvalues i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hnone i
    linarith
  obtain ⟨i₀, hi₀⟩ := hpos_eig
  have hpow_pos : 0 < ∑ i : α, (hρ.isHermitian.eigenvalues i) ^ d :=
    (Real.rpow_pos_of_pos hi₀ d).trans_le (Finset.single_le_sum
      (fun i _ ↦ Real.rpow_nonneg (hρ.eigenvalues_nonneg i) d) (Finset.mem_univ i₀))
  have hrhs_nonneg : 0 ≤ (1 - d)⁻¹ * Real.log (∑ i : α, (hρ.isHermitian.eigenvalues i) ^ d) := by
    rcases lt_or_gt_of_ne hd1 with hd_lt | hd_gt
    · have hge1 : 1 ≤ ∑ i : α, (hρ.isHermitian.eigenvalues i) ^ d := by
        rw [← hsum_eig]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa using Real.rpow_le_rpow_of_exponent_ge'
          (hρ.eigenvalues_nonneg i) (hle_one i) hd0.le hd_lt.le
      exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hd_lt.le)) (Real.log_nonneg hge1)
    · have hle1 : ∑ i : α, (hρ.isHermitian.eigenvalues i) ^ d ≤ 1 := by
        rw [← hsum_eig]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa using Real.rpow_le_rpow_of_exponent_ge'
          (hρ.eigenvalues_nonneg i) (hle_one i) zero_le_one hd_gt.le
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hd_gt.le))
        (Real.log_nonpos hpow_pos.le hle1)
  rw [matrixRenyiEntropy_of_ne hd0.ne' hd1,
    InformationTheory.pmfRenyiEntropy_fintype hα0 hα1 ENNReal.ofReal_ne_top]
  simp_rw [ENNReal.toReal_ofReal hd0.le, toReal_spectralPMF_apply]
  rw [ENNReal.toReal_ofReal hrhs_nonneg]

end RenyiEntropy

/-! ### Section 3: Tight Boundary & Shor Curve Functions -/

section BoundaryCurves

/-- Tight binary lower bound `f₁(λ₀) = -λ₀ ln λ₀ - (1 - λ₀) ln(1 - λ₀)`. -/
def tightLowerBinary (lam₀ : ℝ) : ℝ :=
  -lam₀ * Real.log lam₀ - (1 - lam₀) * Real.log (1 - lam₀)

theorem tightLowerBinary_def :
    tightLowerBinary = fun lam₀ ↦ -lam₀ * Real.log lam₀ - (1 - lam₀) * Real.log (1 - lam₀) := by
  rfl

@[simp] theorem tightLowerBinary_apply (lam₀ : ℝ) :
    tightLowerBinary lam₀ = -(lam₀ * Real.log lam₀) - (1 - lam₀) * Real.log (1 - lam₀) := by
  simp [tightLowerBinary, neg_mul]

theorem tightLowerBinary_eq_binEntropy (lam₀ : ℝ) :
    tightLowerBinary lam₀ = Real.binEntropy lam₀ := by
  rw [tightLowerBinary_apply, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog]
  ring

/-- Tight flat lower bound `f₂(λ₀) = -ln λ₀` attained at uniform spectra. -/
def tightLowerFlat (lam₀ : ℝ) : ℝ := -Real.log lam₀

theorem tightLowerFlat_def : tightLowerFlat = fun lam₀ ↦ -Real.log lam₀ := by rfl

@[simp] theorem tightLowerFlat_apply (lam₀ : ℝ) : tightLowerFlat lam₀ = -Real.log lam₀ := by rfl

/-- Tight piecewise lower bound between `1 / w` and `1 / (w - 1)` for integer `w ≥ 2`. -/
def tightLowerPiecewise (w : ℕ) (lam₀ : ℝ) : ℝ :=
  -((w : ℝ) - 1) * lam₀ * Real.log lam₀ -
    (1 - ((w : ℝ) - 1) * lam₀) * Real.log (1 - ((w : ℝ) - 1) * lam₀)

theorem tightLowerPiecewise_def :
    tightLowerPiecewise = fun (w : ℕ) (lam₀ : ℝ) ↦
      -((w : ℝ) - 1) * lam₀ * Real.log lam₀ -
        (1 - ((w : ℝ) - 1) * lam₀) * Real.log (1 - ((w : ℝ) - 1) * lam₀) := by rfl

@[simp] theorem tightLowerPiecewise_apply (w : ℕ) (lam₀ : ℝ) :
    tightLowerPiecewise w lam₀ =
      -(((w : ℝ) - 1) * lam₀ * Real.log lam₀) -
        (1 - ((w : ℝ) - 1) * lam₀) * Real.log (1 - ((w : ℝ) - 1) * lam₀) := by
  rw [tightLowerPiecewise]; ring

/-- Exact tight upper bound on von Neumann entropy for dimension `α ≥ 2`. -/
def tightUpperExact (α : ℕ) (lam₀ : ℝ) : ℝ :=
  -(lam₀ * Real.log lam₀) - (1 - lam₀) * Real.log ((1 - lam₀) / ((α : ℝ) - 1))

theorem tightUpperExact_def :
    tightUpperExact = fun (α : ℕ) (lam₀ : ℝ) ↦
      -(lam₀ * Real.log lam₀) - (1 - lam₀) * Real.log ((1 - lam₀) / ((α : ℝ) - 1)) := by rfl

@[simp] theorem tightUpperExact_apply (α : ℕ) (lam₀ : ℝ) :
    tightUpperExact α lam₀ =
      -(lam₀ * Real.log lam₀) - (1 - lam₀) * Real.log ((1 - lam₀) / ((α : ℝ) - 1)) := by rfl

/-- Asymptotic tight upper bound `f₃(α, λ₀) = (1 - λ₀) ln α + f₁(λ₀)`. -/
def tightUpperApprox (α : ℕ) (lam₀ : ℝ) : ℝ :=
  (1 - lam₀) * Real.log (α : ℝ) + tightLowerBinary lam₀

theorem tightUpperApprox_def :
    tightUpperApprox = fun (α : ℕ) (lam₀ : ℝ) ↦
      (1 - lam₀) * Real.log (α : ℝ) + tightLowerBinary lam₀ := by rfl

@[simp] theorem tightUpperApprox_apply (α : ℕ) (lam₀ : ℝ) :
    tightUpperApprox α lam₀ = (1 - lam₀) * Real.log (α : ℝ) +
      (-(lam₀ * Real.log lam₀) - (1 - lam₀) * Real.log (1 - lam₀)) := by
  simp [tightUpperApprox]

theorem tightUpperApprox_eq (α : ℕ) (lam₀ : ℝ) :
    tightUpperApprox α lam₀ = (1 - lam₀) * Real.log (α : ℝ) + tightLowerBinary lam₀ := by rfl

/-- Semi-classical Shor trajectory curve `f_shor(x) = -x ln x - (1 - x) ln(x - 1/2)`. -/
def shorCurve (x : ℝ) : ℝ := -x * Real.log x - (1 - x) * Real.log (x - 1 / 2)

theorem shorCurve_def :
    shorCurve = fun x ↦ -x * Real.log x - (1 - x) * Real.log (x - 1 / 2) := by rfl

@[simp] theorem shorCurve_apply (x : ℝ) :
    shorCurve x = -(x * Real.log x) - (1 - x) * Real.log (x - 2⁻¹) := by
  simp [shorCurve, neg_mul]

/-- Tight lower bound on entanglement gap `g₁(λ₀) = ln λ₀ - ln(1 - λ₀)`. -/
def gapLowerBinary (lam₀ : ℝ) : ℝ := Real.log lam₀ - Real.log (1 - lam₀)

theorem gapLowerBinary_def :
    gapLowerBinary = fun lam₀ ↦ Real.log lam₀ - Real.log (1 - lam₀) := by rfl

@[simp] theorem gapLowerBinary_apply (lam₀ : ℝ) :
    gapLowerBinary lam₀ = Real.log lam₀ - Real.log (1 - lam₀) := by rfl

/-- Tight flat lower bound on entanglement gap `g₂ = 0`. -/
def gapLowerFlat : ℝ := 0

theorem gapLowerFlat_def : gapLowerFlat = 0 := by rfl

@[simp] theorem gapLowerFlat_eq_zero : gapLowerFlat = 0 := by rfl

/-- Exact tight upper bound on entanglement gap for dimension `α ≥ 2`. -/
def gapUpperExact (α : ℕ) (lam₀ : ℝ) : ℝ :=
  Real.log lam₀ - Real.log ((1 - lam₀) / ((α : ℝ) - 1))

theorem gapUpperExact_def :
    gapUpperExact = fun (α : ℕ) (lam₀ : ℝ) ↦
      Real.log lam₀ - Real.log ((1 - lam₀) / ((α : ℝ) - 1)) := by rfl

@[simp] theorem gapUpperExact_apply (α : ℕ) (lam₀ : ℝ) :
    gapUpperExact α lam₀ = Real.log lam₀ - Real.log ((1 - lam₀) / ((α : ℝ) - 1)) := by rfl

/-- Asymptotic tight upper bound on entanglement gap `g₃(α, λ₀) = ln λ₀ - ln((1 - λ₀)/α)`. -/
def gapUpperApprox (α : ℕ) (lam₀ : ℝ) : ℝ := Real.log lam₀ - Real.log ((1 - lam₀) / (α : ℝ))

theorem gapUpperApprox_def :
    gapUpperApprox = fun (α : ℕ) (lam₀ : ℝ) ↦
      Real.log lam₀ - Real.log ((1 - lam₀) / (α : ℝ)) := by rfl

@[simp] theorem gapUpperApprox_apply (α : ℕ) (lam₀ : ℝ) :
    gapUpperApprox α lam₀ = Real.log lam₀ - Real.log ((1 - lam₀) / (α : ℝ)) := by rfl

/-- Semi-classical Shor gap trajectory curve `g_shor(x) = ln x + ln 2 - ln(2x - 1)`. -/
def gapShorCurve (x : ℝ) : ℝ := Real.log x + Real.log 2 - Real.log (2 * x - 1)

theorem gapShorCurve_def :
    gapShorCurve = fun x ↦ Real.log x + Real.log 2 - Real.log (2 * x - 1) := by rfl

@[simp] theorem gapShorCurve_apply (x : ℝ) :
    gapShorCurve x = Real.log x + Real.log 2 - Real.log (2 * x - 1) := by rfl

end BoundaryCurves

/-! ### Section 4: Asymptotic Entropy, Gap & Rényi Functions -/

section AsymptoticFunctions

/-- Marchenko–Pastur bulk entrywise variance `σ_γ² = (1 - λ₀) / α`. -/
def mpBulkVariance (α : ℕ) (lam₀ : ℝ) : ℝ := (1 - lam₀) / (α : ℝ)

theorem mpBulkVariance_def :
    mpBulkVariance = fun (α : ℕ) (lam₀ : ℝ) ↦ (1 - lam₀) / (α : ℝ) := by rfl

@[simp] theorem mpBulkVariance_apply (α : ℕ) (lam₀ : ℝ) :
    mpBulkVariance α lam₀ = (1 - lam₀) / (α : ℝ) := by rfl

/-- Asymptotic Page entropy `E_MP(α, β) = ln α - α / (2β)`. -/
def asymptoticEntropyMP (α β : ℝ) : ℝ := Real.log α - α / (2 * β)

theorem asymptoticEntropyMP_def :
    asymptoticEntropyMP = fun α β ↦ Real.log α - α / (2 * β) := by rfl

@[simp] theorem asymptoticEntropyMP_apply (α β : ℝ) :
    asymptoticEntropyMP α β = Real.log α - α / (2 * β) := by rfl

/-- Asymptotic flexible boundary entropy `E_{λ₀}(α, β, λ₀)` for fixed `λ₀`. -/
def asymptoticEntropy (α β lam₀ : ℝ) : ℝ :=
  (1 - lam₀) * (Real.log α - Real.log (1 - lam₀) - α / (2 * β)) - lam₀ * Real.log lam₀

theorem asymptoticEntropy_def :
    asymptoticEntropy = fun α β lam₀ ↦
      (1 - lam₀) * (Real.log α - Real.log (1 - lam₀) - α / (2 * β)) -
        lam₀ * Real.log lam₀ := by rfl

@[simp] theorem asymptoticEntropy_apply (α β lam₀ : ℝ) :
    asymptoticEntropy α β lam₀ =
      (1 - lam₀) * (Real.log α - Real.log (1 - lam₀) - α / (2 * β)) -
        lam₀ * Real.log lam₀ := by rfl

/-- Asymptotic Marchenko–Pastur entanglement gap `δξ_{MP}(α, β, λ₀)`. -/
def asymptoticGap (α β lam₀ : ℝ) : ℝ :=
  Real.log lam₀ - Real.log ((1 - lam₀) / α * (1 + Real.sqrt (α / β)) ^ 2)

theorem asymptoticGap_def :
    asymptoticGap = fun α β lam₀ ↦
      Real.log lam₀ - Real.log ((1 - lam₀) / α * (1 + Real.sqrt (α / β)) ^ 2) := by rfl

@[simp] theorem asymptoticGap_apply (α β lam₀ : ℝ) :
    asymptoticGap α β lam₀ =
      Real.log lam₀ - Real.log ((1 - lam₀) / α * (1 + Real.sqrt (α / β)) ^ 2) := by rfl

/-- Asymptotic Rényi collision entropy (`d = 2`, `α = β`) as a function of `α` and `λ₀`. -/
def asymptoticCollisionEntropy (α lam₀ : ℝ) : ℝ :=
  -Real.log ((lam₀ ^ 2 * (α + 2) - 4 * lam₀ + 2) / α)

theorem asymptoticCollisionEntropy_def :
    asymptoticCollisionEntropy = fun α lam₀ ↦
      -Real.log ((lam₀ ^ 2 * (α + 2) - 4 * lam₀ + 2) / α) := by rfl

@[simp] theorem asymptoticCollisionEntropy_apply (α lam₀ : ℝ) :
    asymptoticCollisionEntropy α lam₀ =
      -Real.log ((lam₀ ^ 2 * (α + 2) - 4 * lam₀ + 2) / α) := by rfl

end AsymptoticFunctions

/-! ### Section 5: QFT Matrix, Almost-Prime Sets & Bipartition States -/

section QFTAndAlmostPrime

/-- `N`-point quantum Fourier transform matrix with `(i, j)`-entry
`N^(-1/2) * exp (-2πi ij / N)`. -/
def qftUnitary (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun (i j : Fin N) ↦ ((N : ℝ)⁻¹.sqrt : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * ((i : ℕ) : ℂ) * ((j : ℕ) : ℂ) / (N : ℂ))

theorem qftUnitary_def (N : ℕ) :
    qftUnitary N = Matrix.of fun (i j : Fin N) ↦ ((N : ℝ)⁻¹.sqrt : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ((i : ℕ) : ℂ) * ((j : ℕ) : ℂ) / (N : ℂ)) := by rfl

@[simp] theorem qftUnitary_apply (N : ℕ) (i j : Fin N) :
    qftUnitary N i j = ((N : ℝ)⁻¹.sqrt : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ((i : ℕ) : ℂ) * ((j : ℕ) : ℂ) / (N : ℂ)) := by rfl

theorem qftUnitary_transpose (N : ℕ) : (qftUnitary N)ᵀ = qftUnitary N := by
  ext i j; simp only [Matrix.transpose_apply, qftUnitary_apply]; congr 2; ring

private theorem natCast_val_eq_finEquiv {N : ℕ} [NeZero N] (j : Fin N) :
    ((j : ℕ) : ZMod N) = ZMod.finEquiv N j := by
  cases N with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ m => exact ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) j)

private theorem qftUnitary_entry_eq_stdAddChar {N : ℕ} [NeZero N] (i j : Fin N) :
    qftUnitary N i j =
      ((N : ℝ)⁻¹.sqrt : ℂ) * ZMod.stdAddChar (-((i : ℕ) : ZMod N) * ((j : ℕ) : ZMod N)) := by
  have hz : (-((i : ℕ) : ZMod N) * ((j : ℕ) : ZMod N)) =
      ((-(i.val : ℤ) * (j.val : ℤ) : ℤ) : ZMod N) := by push_cast; ring
  rw [hz, ZMod.stdAddChar_coe, qftUnitary_apply]
  congr 2; push_cast; ring

private theorem star_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [← Int.cast_neg, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, Complex.star_def,
    ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

/-- Right unitarity `qftUnitary N * (qftUnitary N)ᴴ = 1` for `0 < N`. -/
theorem qftUnitary_mul_conjTranspose {N : ℕ} (hN : 0 < N) :
    qftUnitary N * (qftUnitary N)ᴴ = 1 := by
  have hne_zero : NeZero N := ⟨hN.ne'⟩
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext i k; rw [Matrix.mul_apply]
  have hterm (j : Fin N) : qftUnitary N i j * (qftUnitary N)ᴴ j k = (N : ℂ)⁻¹ *
      ZMod.stdAddChar ((((k : ℕ) : ZMod N) - ((i : ℕ) : ZMod N)) * ((j : ℕ) : ZMod N)) := by
    rw [Matrix.conjTranspose_apply, qftUnitary_entry_eq_stdAddChar,
      qftUnitary_entry_eq_stdAddChar, star_mul, star_stdAddChar, Complex.star_def,
      Complex.conj_ofReal]
    have hsqrt : (((N : ℝ)⁻¹.sqrt : ℝ) : ℂ) * (((N : ℝ)⁻¹.sqrt : ℝ) : ℂ) = (N : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg N)),
        Complex.ofReal_inv, Complex.ofReal_natCast]
    calc (((N : ℝ)⁻¹.sqrt : ℝ) : ℂ) *
          ZMod.stdAddChar (-((i : ℕ) : ZMod N) * ((j : ℕ) : ZMod N)) *
          (ZMod.stdAddChar (-(-((k : ℕ) : ZMod N) * ((j : ℕ) : ZMod N))) *
            (((N : ℝ)⁻¹.sqrt : ℝ) : ℂ))
        = ((((N : ℝ)⁻¹.sqrt : ℝ) : ℂ) * (((N : ℝ)⁻¹.sqrt : ℝ) : ℂ)) *
            (ZMod.stdAddChar (-((i : ℕ) : ZMod N) * ((j : ℕ) : ZMod N)) *
              ZMod.stdAddChar (((k : ℕ) : ZMod N) * ((j : ℕ) : ZMod N))) := by
          simp only [neg_mul, neg_neg]; ring
      _ = (N : ℂ)⁻¹ *
            ZMod.stdAddChar ((((k : ℕ) : ZMod N) - ((i : ℕ) : ZMod N)) * ((j : ℕ) : ZMod N)) := by
          rw [hsqrt, ← AddChar.map_add_eq_mul]; congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have heq : (∑ j : Fin N,
      ZMod.stdAddChar ((((k : ℕ) : ZMod N) - ((i : ℕ) : ZMod N)) * ((j : ℕ) : ZMod N))) =
      ∑ j : ZMod N, ZMod.stdAddChar ((((k : ℕ) : ZMod N) - ((i : ℕ) : ZMod N)) * j) := by
    refine Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun j ↦ ?_
    rw [natCast_val_eq_finEquiv j]; rfl
  rw [heq]
  by_cases hik : i = k
  · subst hik; simp [hN_ne]
  · have hne : ((k : ℕ) : ZMod N) - ((i : ℕ) : ZMod N) ≠ 0 := by
      intro h0
      have hval := congr_arg ZMod.val (sub_eq_zero.mp h0).symm
      rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt k.isLt] at hval
      exact hik (Fin.ext hval)
    have hsum0 :
        ∑ j : ZMod N, ZMod.stdAddChar ((((k : ℕ) : ZMod N) - ((i : ℕ) : ZMod N)) * j) = 0 := by
      simpa using AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hne)
    rw [hsum0, mul_zero, Matrix.one_apply_ne hik]

/-- Left unitarity `(qftUnitary N)ᴴ * qftUnitary N = 1` for `0 < N`. -/
theorem qftUnitary_conjTranspose_mul {N : ℕ} (hN : 0 < N) :
    (qftUnitary N)ᴴ * qftUnitary N = 1 := by
  have hT := congr_arg Matrix.transpose (qftUnitary_mul_conjTranspose hN)
  rw [Matrix.transpose_mul, Matrix.transpose_one, qftUnitary_transpose] at hT
  have hH : ((qftUnitary N)ᴴ)ᵀ = (qftUnitary N)ᴴ := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, qftUnitary_apply]
    congr 3; ring
  simpa [hH] using hT

/-- Action of `qftUnitary N` on a vector equals `N^(-1/2)` times `ZMod.dft`. -/
theorem qftUnitary_mulVec_eq_dft {N : ℕ} [NeZero N] (ψ : Fin N → ℂ) (i : Fin N) :
    (qftUnitary N *ᵥ ψ) i =
      ((N : ℝ)⁻¹.sqrt : ℂ) * ZMod.dft (ψ ∘ (ZMod.finEquiv N).symm) (ZMod.finEquiv N i) := by
  rw [Matrix.mulVec, dotProduct, ZMod.dft_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun j ↦ ?_
  rw [qftUnitary_entry_eq_stdAddChar, mul_assoc]; congr 1
  simp only [Function.comp_apply, smul_eq_mul]
  change ZMod.stdAddChar (-((i : ℕ) : ZMod N) * ((j : ℕ) : ZMod N)) * ψ j =
    ZMod.stdAddChar (-(ZMod.finEquiv N j * ZMod.finEquiv N i)) *
      ψ ((ZMod.finEquiv N).symm (ZMod.finEquiv N j))
  rw [natCast_val_eq_finEquiv i, natCast_val_eq_finEquiv j, (ZMod.finEquiv N).symm_apply_apply,
    neg_mul, mul_comm (ZMod.finEquiv N i)]

/-- Set `S_k(n)` of natural numbers `< 2 ^ n` with `k` prime factors with multiplicity. -/
def almostPrimeSet (n k : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ n)).filter (fun m ↦ ArithmeticFunction.cardFactors m = k)

theorem almostPrimeSet_def (n k : ℕ) : almostPrimeSet n k =
    (Finset.range (2 ^ n)).filter (fun m ↦ ArithmeticFunction.cardFactors m = k) := by rfl

@[simp] theorem mem_almostPrimeSet {n k m : ℕ} :
    m ∈ almostPrimeSet n k ↔ m < 2 ^ n ∧ ArithmeticFunction.cardFactors m = k := by
  simp [almostPrimeSet]

theorem almostPrimeSet_subset_range (n k : ℕ) : almostPrimeSet n k ⊆ Finset.range (2 ^ n) :=
  Finset.filter_subset _ _

/-- Union `U_k(n)` of `i`-almost prime numbers `< 2 ^ n` for `1 ≤ i ≤ k`. -/
def almostPrimeUnionSet (n k : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ n)).filter
    (fun m ↦ 1 ≤ ArithmeticFunction.cardFactors m ∧ ArithmeticFunction.cardFactors m ≤ k)

theorem almostPrimeUnionSet_def (n k : ℕ) :
    almostPrimeUnionSet n k = (Finset.range (2 ^ n)).filter
      (fun m ↦ 1 ≤ ArithmeticFunction.cardFactors m ∧ ArithmeticFunction.cardFactors m ≤ k) := by
  rfl

@[simp] theorem mem_almostPrimeUnionSet {n k m : ℕ} : m ∈ almostPrimeUnionSet n k ↔
    m < 2 ^ n ∧ 1 ≤ ArithmeticFunction.cardFactors m ∧ ArithmeticFunction.cardFactors m ≤ k := by
  simp [almostPrimeUnionSet]

theorem almostPrimeUnionSet_subset_range (n k : ℕ) :
    almostPrimeUnionSet n k ⊆ Finset.range (2 ^ n) :=
  Finset.filter_subset _ _

theorem almostPrimeUnionSet_one (n : ℕ) : almostPrimeUnionSet n 1 = almostPrimeSet n 1 := by
  ext m; simp only [mem_almostPrimeUnionSet, mem_almostPrimeSet]; omega

theorem almostPrimeSet_subset_almostPrimeUnionSet (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    almostPrimeSet n k ⊆ almostPrimeUnionSet n k := by
  intro m hm; rw [mem_almostPrimeSet] at hm; rw [mem_almostPrimeUnionSet]
  exact ⟨hm.1, hm.2 ▸ hk, hm.2.le⟩

/-- Equal superposition quantum state `|S⟩ = S.card^(-1/2) ∑_{i ∈ S} |i⟩` in `Fin N → ℂ`. -/
def subsetState {N : ℕ} (S : Finset ℕ) : Fin N → ℂ :=
  fun i ↦ if i.val ∈ S then ((S.card : ℝ)⁻¹.sqrt : ℂ) else 0

theorem subsetState_def {N : ℕ} (S : Finset ℕ) : subsetState (N := N) S =
    fun i ↦ if i.val ∈ S then ((S.card : ℝ)⁻¹.sqrt : ℂ) else 0 := by rfl

@[simp] theorem subsetState_apply {N : ℕ} (S : Finset ℕ) (i : Fin N) :
    subsetState S i = if i.val ∈ S then ((S.card : ℝ)⁻¹.sqrt : ℂ) else 0 := by rfl

theorem normSq_subsetState_of_subset {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range N)
    (hne : S.Nonempty) : ∑ i : Fin N, ‖subsetState (N := N) S i‖ ^ 2 = 1 := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_ne_zero
  have hterm (i : Fin N) :
      ‖subsetState (N := N) S i‖ ^ 2 = if i.val ∈ S then (S.card : ℝ)⁻¹ else 0 := by
    by_cases hi : i.val ∈ S <;> simp [hi]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ if m ∈ S then (S.card : ℝ)⁻¹ else 0),
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS,
    Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]

/-- Index bound `i.val * 2 ^ b + j.val < 2 ^ (a + b)` for `bipartiteSplit`. -/
theorem bipartiteSplit_bound {a b : ℕ} (i : Fin (2 ^ a)) (j : Fin (2 ^ b)) :
    i.val * 2 ^ b + j.val < 2 ^ (a + b) := by
  calc i.val * 2 ^ b + j.val < i.val * 2 ^ b + 2 ^ b := Nat.add_lt_add_left j.isLt _
    _ = (i.val + 1) * 2 ^ b := by ring
    _ ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_right _ i.isLt
    _ = 2 ^ (a + b) := (pow_add 2 a b).symm

/-- Reindex a state vector on `a + b` qubits into a bipartite state on `a` and `b` qubits. -/
def bipartiteSplit (a b : ℕ) (ψ : Fin (2 ^ (a + b)) → ℂ) : Fin (2 ^ a) × Fin (2 ^ b) → ℂ :=
  fun p ↦ ψ ⟨p.1.val * 2 ^ b + p.2.val, bipartiteSplit_bound p.1 p.2⟩

theorem bipartiteSplit_def (a b : ℕ) (ψ : Fin (2 ^ (a + b)) → ℂ) : bipartiteSplit a b ψ =
    fun p ↦ ψ ⟨p.1.val * 2 ^ b + p.2.val, bipartiteSplit_bound p.1 p.2⟩ := by rfl

@[simp] theorem bipartiteSplit_apply (a b : ℕ) (ψ : Fin (2 ^ (a + b)) → ℂ) (i : Fin (2 ^ a))
    (j : Fin (2 ^ b)) :
    bipartiteSplit a b ψ (i, j) = ψ ⟨i.val * 2 ^ b + j.val, bipartiteSplit_bound i j⟩ := by rfl

theorem sum_normSq_bipartiteSplit (a b : ℕ) (ψ : Fin (2 ^ (a + b)) → ℂ) :
    ∑ p : Fin (2 ^ a) × Fin (2 ^ b), ‖bipartiteSplit a b ψ p‖ ^ 2 =
      ∑ k : Fin (2 ^ (a + b)), ‖ψ k‖ ^ 2 := by
  let e : Fin (2 ^ a) × Fin (2 ^ b) ≃ Fin (2 ^ (a + b)) :=
    finProdFinEquiv.trans (finCongr (pow_add 2 a b).symm)
  refine Fintype.sum_equiv e _ _ fun p ↦ ?_
  have he : e p = ⟨p.1.val * 2 ^ b + p.2.val, bipartiteSplit_bound p.1 p.2⟩ := by
    ext; dsimp [e, finProdFinEquiv]; ring
  rw [bipartiteSplit_apply, he]

/-- `k`-almost prime state `|ℙ_k⟩` on `n` qubits. -/
def almostPrimeState (n k : ℕ) : Fin (2 ^ n) → ℂ := subsetState (almostPrimeSet n k)

theorem almostPrimeState_def (n k : ℕ) :
    almostPrimeState n k = subsetState (almostPrimeSet n k) := by rfl

theorem almostPrimeState_apply (n k : ℕ) (i : Fin (2 ^ n)) : almostPrimeState n k i =
    if i.val ∈ almostPrimeSet n k then (((almostPrimeSet n k).card : ℝ)⁻¹.sqrt : ℂ) else 0 := by
  rfl

/-- Union `k`-almost prime state `|𝕌_k⟩` on `n` qubits. -/
def almostPrimeUnionState (n k : ℕ) : Fin (2 ^ n) → ℂ :=
  subsetState (almostPrimeUnionSet n k)

theorem almostPrimeUnionState_def (n k : ℕ) :
    almostPrimeUnionState n k = subsetState (almostPrimeUnionSet n k) := by rfl

theorem almostPrimeUnionState_apply (n k : ℕ) (i : Fin (2 ^ n)) :
    almostPrimeUnionState n k i = if i.val ∈ almostPrimeUnionSet n k then
      (((almostPrimeUnionSet n k).card : ℝ)⁻¹.sqrt : ℂ) else 0 := by rfl

end QFTAndAlmostPrime

end Papers.arxiv_2303_13587
