module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Laskin, "Stretched Coherent States",
   arXiv:2302.07563 (v1), https://arxiv.org/abs/2302.07563v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07563.StretchedCoherent

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hilbert Space Representation and Transformation Laws (`arXiv:2302.07563v1`, §6)

Formalizes Section 6 (`eq30`–`eq36`) of Nick Laskin, *Stretched Coherent States*
(`arXiv:2302.07563v1`) under standard Lean axioms, using the Klauder covering-space resolution
of unity from `Papers.arxiv_2302_07563.ResolutionOfUnity`:
* `eq31`–`eq32`: stretched coherent state wavefunction representatives `⟨φ | ζ⟩_σ` and
  `⟨ζ|_σ |ψ⟩` together with their covering-space lifts `coveringWaveLeft` and
  `coveringWaveRight`.
* `eq30`: repaired covering-space inner product `coveringInnerProd` (without the spurious `1 / π`
  factor), together with the `1 / π`-scaled `sourceInnerProdWithPiFactor` converging to
  `(1 / π) * ⟪φ, ψ⟫_ℂ`.
* `eq33`–`eq34`: covering-space vector and operator transformation laws for bounded operators
  `A, A₁, A₂ : SymFock ℂ →L[ℂ] SymFock ℂ`.
* `eq35`: vector decomposition law both weakly on all of `SymFock ℂ` and strongly as a
  norm-convergent Bochner integral `coveringVectorApprox` on `FiniteParticleSubmodule ℂ`.
* `eq36`: double covering-space operator decomposition law `coveringOperatorForm`, proved for
  all `A : SymFock ℂ →L[ℂ] SymFock ℂ` and `φ, ψ : SymFock ℂ` under the iterated, product, and
  diagonal limits.

## Main declarations

* `Papers.arxiv_2302_07563.hasSum_inner_left_stretchedCoherentState`,
  `Papers.arxiv_2302_07563.inner_left_stretchedCoherentState_eq_tsum`,
  `Papers.arxiv_2302_07563.coveringWaveLeft`, `Papers.arxiv_2302_07563.coveringWaveRight`
* `Papers.arxiv_2302_07563.coveringInnerProd`,
  `Papers.arxiv_2302_07563.sourceInnerProdWithPiFactor`,
  `Papers.arxiv_2302_07563.tendsto_coveringInnerProd`,
  `Papers.arxiv_2302_07563.tendsto_sourceInnerProdWithPiFactor`
* `Papers.arxiv_2302_07563.tendsto_vectorTransform`,
  `Papers.arxiv_2302_07563.tendsto_vectorTransform_coveringCoherentState`,
  `Papers.arxiv_2302_07563.tendsto_operatorTransform`,
  `Papers.arxiv_2302_07563.tendsto_operatorTransform_coveringCoherentState`
* `Papers.arxiv_2302_07563.coveringVectorApprox`,
  `Papers.arxiv_2302_07563.coveringVectorApprox_integrableOn`,
  `Papers.arxiv_2302_07563.tendsto_coveringVectorApprox`,
  `Papers.arxiv_2302_07563.tendsto_coveringVectorApprox_weak`
* `Papers.arxiv_2302_07563.coveringOperatorForm`,
  `Papers.arxiv_2302_07563.tendsto_coveringOperatorForm_fst`,
  `Papers.arxiv_2302_07563.tendsto_coveringOperatorForm_prod`,
  `Papers.arxiv_2302_07563.tendsto_coveringOperatorForm_diag`

## Source correspondence

* Section 6 (`eq30`–`eq36`) of `N_Laskin_Stretched_Coherent_States_20230215.tex`
  (`arXiv:2302.07563v1`).

## Formalization Notes

* Equation `eq30` in the source paper includes an extraneous `1 / π` prefactor alongside
  `coveringWeight σ (|ζ|²) = 2 σ |ζ|^{2σ - 2}`; `coveringInnerProd` omits that factor and
  converges to `⟪φ, ψ⟫_ℂ`, while `sourceInnerProdWithPiFactor` preserves the `1 / π` factor and
  converges to `(1 / π) * ⟪φ, ψ⟫_ℂ`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory PaperLib.SymmetricFock Set Submodule SymmetricFock
open scoped ComplexConjugate InnerProductSpace Topology

namespace Papers.arxiv_2302_07563

/-! ### 1. Wavefunction Representatives (`eq31`, `eq32`) and Covering-Space Lifts -/

private theorem inner_fockNumberVec_expVec_hl (n : ℕ) (z : ℂ) :
    ⟪fockNumberVec n, expVec z⟫_ℂ = z ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) := by
  rw [fockNumberVec_def, inner_sectorIncl_left, expVec_apply, inner_smul_right, inner_symPow]
  simp only [RCLike.inner_apply, map_one, mul_one, Complex.ofReal_inv]
  ring

private theorem inner_numberState_coveringCoherentState_hl {σ r : ℝ} (hr : 0 ≤ r) (θ : ℝ)
    (n : ℕ) :
    ⟪numberState n, coveringCoherentState σ r θ⟫_ℂ =
      Complex.exp (-((r ^ (2 * σ) : ℝ) : ℂ) / 2) *
        ((((r ^ ((n : ℝ) * σ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((n : ℝ) * σ * θ : ℝ) : ℂ))) /
          ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) := by
  have hrpow : (r ^ σ) ^ n = r ^ ((n : ℝ) * σ) := by
    rw [← Real.rpow_natCast (r ^ σ) n, ← Real.rpow_mul hr, mul_comm σ (n : ℝ)]
  have hr2 : (r ^ σ) ^ 2 = r ^ (2 * σ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hr]; congr 1; ring
  rw [numberState_def, coveringCoherentState_def, coherentState_def, inner_smul_right,
    inner_fockNumberVec_expVec_hl, norm_coveringParam hr θ, hr2, coveringParam_def, mul_pow,
    ← Complex.ofReal_pow, hrpow, ← Complex.exp_nat_mul]
  congr 4; push_cast; ring

/-- Series expansion of `⟨φ | ζ⟩_σ` in the Fock number basis (`eq31`). -/
theorem hasSum_inner_left_stretchedCoherentState (σ : ℝ) (ζ : ℂ) (φ : SymFock ℂ) :
    HasSum
      (fun n : ℕ ↦
        Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
          ((ζ ^ (σ : ℂ)) ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
          ⟪φ, numberState n⟫_ℂ)
      ⟪φ, stretchedCoherentState σ ζ⟫_ℂ := by
  have hs := (innerSL ℂ φ).hasSum (hasSum_stretchedCoherentState_numberState σ ζ)
  refine hs.congr_fun fun n ↦ ?_
  change _ = ⟪φ, _ • numberState n⟫_ℂ
  rw [inner_smul_right, cpow_natCast_mul_eq]

/-- Wavefunction representative `⟨φ | ζ⟩_σ = exp(-‖ζ‖^{2σ}/2) * ∑' n, ...` (`eq31`). -/
theorem inner_left_stretchedCoherentState_eq_tsum (σ : ℝ) (ζ : ℂ) (φ : SymFock ℂ) :
    ⟪φ, stretchedCoherentState σ ζ⟫_ℂ =
      Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
        ∑' n : ℕ,
          ((ζ ^ (σ : ℂ)) ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
            ⟪φ, numberState n⟫_ℂ := by
  have hs0 : HasSum
      (fun n : ℕ ↦
        ((ζ ^ (σ : ℂ)) ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
          ⟪φ, numberState n⟫_ℂ)
      ⟪φ, expVec (ζ ^ (σ : ℂ))⟫_ℂ := by
    have hs := (innerSL ℂ φ).hasSum (hasSum_fockNumberVec (expVec (ζ ^ (σ : ℂ))))
    refine hs.congr_fun fun n ↦ ?_
    change _ = ⟪φ, ⟪fockNumberVec n, expVec (ζ ^ (σ : ℂ))⟫_ℂ • fockNumberVec n⟫_ℂ
    rw [inner_smul_right, inner_fockNumberVec_expVec_hl, ← numberState_def]
  rw [stretchedCoherentState_def, coherentState_def, inner_smul_right, norm_cpow_ofReal_sq,
    hs0.tsum_eq]

/-- Wavefunction representative `⟨φ | ζ⟩_σ` written with `ζ ^ ((σ : ℂ) * n)` (`eq31`). -/
theorem inner_left_stretchedCoherentState_eq_tsum_cpow (σ : ℝ) (ζ : ℂ) (φ : SymFock ℂ) :
    ⟪φ, stretchedCoherentState σ ζ⟫_ℂ =
      Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
        ∑' n : ℕ,
          (ζ ^ ((σ : ℂ) * n) / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
            ⟪φ, numberState n⟫_ℂ := by
  rw [inner_left_stretchedCoherentState_eq_tsum]
  simp_rw [cpow_natCast_mul_eq]

/-- Series expansion of `⟨ζ|_σ |ψ⟩` in the Fock number basis (`eq32`). -/
theorem hasSum_inner_right_stretchedCoherentState (σ : ℝ) (ζ : ℂ) (ψ : SymFock ℂ) :
    HasSum
      (fun n : ℕ ↦
        Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
          ((conj (ζ ^ (σ : ℂ))) ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
          ⟪numberState n, ψ⟫_ℂ)
      ⟪stretchedCoherentState σ ζ, ψ⟫_ℂ :=
  hasSum_inner_stretchedCoherentState σ ζ ψ

/-- Adjoint wavefunction representative `⟨ζ|_σ |ψ⟩` (`eq32`). -/
theorem inner_right_stretchedCoherentState_eq_tsum (σ : ℝ) (ζ : ℂ) (ψ : SymFock ℂ) :
    ⟪stretchedCoherentState σ ζ, ψ⟫_ℂ =
      Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
        ∑' n : ℕ,
          ((conj (ζ ^ (σ : ℂ))) ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
            ⟪numberState n, ψ⟫_ℂ :=
  inner_stretchedCoherentState_eq_tsum σ ζ ψ

/-- Covering-space left wavefunction representative `⟨φ | r, θ⟩_σ`. -/
def coveringWaveLeft (σ r θ : ℝ) (φ : SymFock ℂ) : ℂ :=
  ⟪φ, coveringCoherentState σ r θ⟫_ℂ

/-- Unfolding lemma for `coveringWaveLeft`. -/
theorem coveringWaveLeft_def (σ r θ : ℝ) (φ : SymFock ℂ) :
    coveringWaveLeft σ r θ φ = ⟪φ, coveringCoherentState σ r θ⟫_ℂ := by
  rfl

/-- Covering-space right wavefunction representative `⟨r, θ|_σ |ψ⟩`. -/
def coveringWaveRight (σ r θ : ℝ) (ψ : SymFock ℂ) : ℂ :=
  ⟪coveringCoherentState σ r θ, ψ⟫_ℂ

/-- Unfolding lemma for `coveringWaveRight`. -/
theorem coveringWaveRight_def (σ r θ : ℝ) (ψ : SymFock ℂ) :
    coveringWaveRight σ r θ ψ = ⟪coveringCoherentState σ r θ, ψ⟫_ℂ := by
  rfl

@[simp]
theorem coveringWaveLeft_zero (σ r θ : ℝ) : coveringWaveLeft σ r θ 0 = 0 := by
  simp [coveringWaveLeft_def]

@[simp]
theorem coveringWaveRight_zero (σ r θ : ℝ) : coveringWaveRight σ r θ 0 = 0 := by
  simp [coveringWaveRight_def]

theorem coveringWaveLeft_conj_coveringWaveRight (σ r θ : ℝ) (φ : SymFock ℂ) :
    conj (coveringWaveRight σ r θ φ) = coveringWaveLeft σ r θ φ := by
  rw [coveringWaveRight_def, coveringWaveLeft_def, inner_conj_symm]

theorem coveringWaveLeft_eq_stretched {σ r θ : ℝ} (hr : 0 ≤ r) (hσ : 0 < σ)
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) (φ : SymFock ℂ) :
    coveringWaveLeft σ r θ φ =
      ⟪φ, stretchedCoherentState σ ((r : ℂ) * Complex.exp (Complex.I * θ))⟫_ℂ := by
  rw [coveringWaveLeft_def, coveringCoherentState_eq_stretchedCoherentState hr hσ hθ]

theorem coveringWaveRight_eq_stretched {σ r θ : ℝ} (hr : 0 ≤ r) (hσ : 0 < σ)
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) (ψ : SymFock ℂ) :
    coveringWaveRight σ r θ ψ =
      ⟪stretchedCoherentState σ ((r : ℂ) * Complex.exp (Complex.I * θ)), ψ⟫_ℂ := by
  rw [coveringWaveRight_def, coveringCoherentState_eq_stretchedCoherentState hr hσ hθ]

/-- Series expansion of `coveringWaveLeft` in the Fock number basis (`eq31`). -/
theorem hasSum_coveringWaveLeft (σ : ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (φ : SymFock ℂ) :
    HasSum
      (fun n : ℕ ↦
        Complex.exp (-((r ^ (2 * σ) : ℝ) : ℂ) / 2) *
          ((((r ^ ((n : ℝ) * σ) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((n : ℝ) * σ * θ : ℝ) : ℂ))) /
            ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
          ⟪φ, numberState n⟫_ℂ)
      (coveringWaveLeft σ r θ φ) := by
  have hs := (innerSL ℂ φ).hasSum (hasSum_fockNumberVec (coveringCoherentState σ r θ))
  refine hs.congr_fun fun n ↦ ?_
  change _ = ⟪φ, ⟪fockNumberVec n, coveringCoherentState σ r θ⟫_ℂ • fockNumberVec n⟫_ℂ
  rw [inner_smul_right, ← numberState_def, inner_numberState_coveringCoherentState_hl hr θ n]

/-- Fock-state expansion of `coveringWaveLeft` (`eq31`). -/
theorem coveringWaveLeft_eq_tsum (σ : ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (φ : SymFock ℂ) :
    coveringWaveLeft σ r θ φ =
      Complex.exp (-((r ^ (2 * σ) : ℝ) : ℂ) / 2) *
        ∑' n : ℕ,
          ((((r ^ ((n : ℝ) * σ) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((n : ℝ) * σ * θ : ℝ) : ℂ))) /
            ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
          ⟪φ, numberState n⟫_ℂ := by
  have hts :
      HasSum
        (fun n : ℕ ↦
          ((((r ^ ((n : ℝ) * σ) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((n : ℝ) * σ * θ : ℝ) : ℂ))) /
            ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
          ⟪φ, numberState n⟫_ℂ)
        ⟪φ, expVec (coveringParam σ r θ)⟫_ℂ := by
    have hs := (innerSL ℂ φ).hasSum (hasSum_fockNumberVec (expVec (coveringParam σ r θ)))
    refine hs.congr_fun fun n ↦ ?_
    change _ = ⟪φ, ⟪fockNumberVec n, expVec (coveringParam σ r θ)⟫_ℂ • fockNumberVec n⟫_ℂ
    have hrpow : (r ^ σ) ^ n = r ^ ((n : ℝ) * σ) := by
      rw [← Real.rpow_natCast (r ^ σ) n, ← Real.rpow_mul hr, mul_comm σ (n : ℝ)]
    rw [inner_smul_right, inner_fockNumberVec_expVec_hl, coveringParam_def, mul_pow,
      ← Complex.ofReal_pow, hrpow, ← Complex.exp_nat_mul, ← numberState_def]
    congr 4; push_cast; ring
  have hr2 : (r ^ σ) ^ 2 = r ^ (2 * σ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hr]; congr 1; ring
  rw [coveringWaveLeft_def, coveringCoherentState_def, coherentState_def, inner_smul_right,
    norm_coveringParam hr θ, hr2, hts.tsum_eq]

/-- Series expansion of `coveringWaveRight` in the Fock number basis (`eq32`). -/
theorem hasSum_coveringWaveRight (σ : ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (ψ : SymFock ℂ) :
    HasSum
      (fun n : ℕ ↦
        Complex.exp (-((r ^ (2 * σ) : ℝ) : ℂ) / 2) *
          ((((r ^ ((n : ℝ) * σ) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (((n : ℝ) * σ * θ : ℝ) : ℂ))) /
            ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
          ⟪numberState n, ψ⟫_ℂ)
      (coveringWaveRight σ r θ ψ) := by
  have hs := (innerSL ℂ (coveringCoherentState σ r θ)).hasSum (hasSum_inner_numberState_smul ψ)
  refine hs.congr_fun fun n ↦ ?_
  change _ = ⟪coveringCoherentState σ r θ, ⟪numberState n, ψ⟫_ℂ • numberState n⟫_ℂ
  rw [inner_smul_right, ← inner_conj_symm (coveringCoherentState σ r θ) (numberState n),
    inner_numberState_coveringCoherentState_hl hr θ n]
  simp only [map_mul, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, map_ofNat,
    Complex.conj_I]
  push_cast; ring

/-- Fock-state expansion of `coveringWaveRight` (`eq32`). -/
theorem coveringWaveRight_eq_tsum (σ : ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (ψ : SymFock ℂ) :
    coveringWaveRight σ r θ ψ =
      Complex.exp (-((r ^ (2 * σ) : ℝ) : ℂ) / 2) *
        ∑' n : ℕ,
          ((((r ^ ((n : ℝ) * σ) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (((n : ℝ) * σ * θ : ℝ) : ℂ))) /
            ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
          ⟪numberState n, ψ⟫_ℂ := by
  have hts := (hasSum_coveringWaveRight σ hr θ ψ).tsum_eq
  rw [← hts, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  ring

/-! ### 2. Covering-Space Inner Product (`eq30`) -/

/-- Repaired covering-space inner product without the spurious `1 / π` prefactor (`eq30`). -/
def coveringInnerProd (σ Φ : ℝ) (φ ψ : SymFock ℂ) : ℂ :=
  coveringResolutionForm σ Φ φ ψ

/-- Unfolding lemma for `coveringInnerProd`. -/
theorem coveringInnerProd_def (σ Φ : ℝ) (φ ψ : SymFock ℂ) :
    coveringInnerProd σ Φ φ ψ = coveringResolutionForm σ Φ φ ψ := by
  rfl

/-- Source paper's `1 / π`-scaled covering-space inner product from `eq30`. -/
def sourceInnerProdWithPiFactor (σ Φ : ℝ) (φ ψ : SymFock ℂ) : ℂ :=
  ((1 / Real.pi : ℝ) : ℂ) * coveringResolutionForm σ Φ φ ψ

/-- Unfolding lemma for `sourceInnerProdWithPiFactor`. -/
theorem sourceInnerProdWithPiFactor_def (σ Φ : ℝ) (φ ψ : SymFock ℂ) :
    sourceInnerProdWithPiFactor σ Φ φ ψ =
      ((1 / Real.pi : ℝ) : ℂ) * coveringResolutionForm σ Φ φ ψ := by
  rfl

@[simp]
theorem coveringInnerProd_zero_left (σ Φ : ℝ) (ψ : SymFock ℂ) :
    coveringInnerProd σ Φ 0 ψ = 0 := by
  simp [coveringInnerProd_def]

@[simp]
theorem coveringInnerProd_zero_right (σ Φ : ℝ) (φ : SymFock ℂ) :
    coveringInnerProd σ Φ φ 0 = 0 := by
  simp [coveringInnerProd_def]

/-- Conjugate symmetry of `coveringResolutionForm`. -/
theorem coveringResolutionForm_conj_symm (σ Φ : ℝ) (φ ψ : SymFock ℂ) :
    conj (coveringResolutionForm σ Φ ψ φ) = coveringResolutionForm σ Φ φ ψ := by
  rw [coveringResolutionForm_def, coveringResolutionForm_def, map_mul, Complex.conj_ofReal,
    ← integral_conj]
  congr 1
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ ↦ ?_
  simp only [map_mul, Complex.conj_ofReal, inner_conj_symm]
  ring

theorem coveringInnerProd_conj_symm (σ Φ : ℝ) (φ ψ : SymFock ℂ) :
    conj (coveringInnerProd σ Φ ψ φ) = coveringInnerProd σ Φ φ ψ :=
  coveringResolutionForm_conj_symm σ Φ φ ψ

theorem coveringInnerProd_add_left {σ : ℝ} (hσ : 0 < σ) (Φ : ℝ) (φ₁ φ₂ ψ : SymFock ℂ) :
    coveringInnerProd σ Φ (φ₁ + φ₂) ψ =
      coveringInnerProd σ Φ φ₁ ψ + coveringInnerProd σ Φ φ₂ ψ :=
  coveringResolutionForm_add_left hσ Φ φ₁ φ₂ ψ

theorem coveringInnerProd_add_right {σ : ℝ} (hσ : 0 < σ) (Φ : ℝ) (φ ψ₁ ψ₂ : SymFock ℂ) :
    coveringInnerProd σ Φ φ (ψ₁ + ψ₂) =
      coveringInnerProd σ Φ φ ψ₁ + coveringInnerProd σ Φ φ ψ₂ :=
  coveringResolutionForm_add_right hσ Φ φ ψ₁ ψ₂

theorem coveringInnerProd_smul_left (σ Φ : ℝ) (c : ℂ) (φ ψ : SymFock ℂ) :
    coveringInnerProd σ Φ (c • φ) ψ = conj c * coveringInnerProd σ Φ φ ψ :=
  coveringResolutionForm_smul_left σ Φ c φ ψ

theorem coveringInnerProd_smul_right (σ Φ : ℝ) (c : ℂ) (φ ψ : SymFock ℂ) :
    coveringInnerProd σ Φ φ (c • ψ) = c * coveringInnerProd σ Φ φ ψ :=
  coveringResolutionForm_smul_right σ Φ c φ ψ

theorem coveringInnerProd_norm_le {σ Φ : ℝ} (hσ : 0 < σ) (hΦ : 0 < Φ) (φ ψ : SymFock ℂ) :
    ‖coveringInnerProd σ Φ φ ψ‖ ≤ (1 + Real.pi / (σ * Φ)) * ‖φ‖ * ‖ψ‖ :=
  coveringResolutionForm_norm_le hσ hΦ φ ψ

theorem coveringInnerProd_eq_iterated {σ Φ : ℝ} (hσ : 0 < σ) (hΦ : 0 ≤ Φ)
    (φ ψ : SymFock ℂ) :
    coveringInnerProd σ Φ φ ψ =
      ((1 / (2 * Φ) : ℝ) : ℂ) *
        ∫ θ in (-Φ)..Φ, ∫ r in Set.Ioi (0 : ℝ),
          ((r * coveringWeight σ (r ^ 2) : ℝ) : ℂ) *
            (coveringWaveLeft σ r θ φ * coveringWaveRight σ r θ ψ) := by
  simpa only [coveringInnerProd_def, coveringWaveLeft_def, coveringWaveRight_def] using
    coveringResolutionForm_eq_iterated hσ hΦ φ ψ

/-- Repaired covering-space inner product limit (`eq30` without `1 / π`). -/
theorem tendsto_coveringInnerProd {σ : ℝ} (hσ : 0 < σ) (φ ψ : SymFock ℂ) :
    Tendsto (fun Φ : ℝ ↦ coveringInnerProd σ Φ φ ψ) atTop (𝓝 ⟪φ, ψ⟫_ℂ) :=
  tendsto_coveringResolutionForm hσ φ ψ

/-- Limit of the paper's `1 / π`-scaled `eq30` integral (`(1 / π) * ⟪φ, ψ⟫_ℂ`). -/
theorem tendsto_sourceInnerProdWithPiFactor {σ : ℝ} (hσ : 0 < σ) (φ ψ : SymFock ℂ) :
    Tendsto (fun Φ : ℝ ↦ sourceInnerProdWithPiFactor σ Φ φ ψ) atTop
      (𝓝 (((1 / Real.pi : ℝ) : ℂ) * ⟪φ, ψ⟫_ℂ)) := by
  simpa only [sourceInnerProdWithPiFactor_def] using
    (tendsto_coveringResolutionForm hσ φ ψ).const_mul ((1 / Real.pi : ℝ) : ℂ)

/-! ### 3. Vector and Operator Transformation Laws (`eq33`, `eq34`) -/

/-- Integrability of the covering-space vector transformation integrand (`eq33`). -/
theorem integrableOn_vectorTransform {σ : ℝ} (hσ : 0 < σ) (Φ : ℝ)
    (A : SymFock ℂ →L[ℂ] SymFock ℂ) (φ ψ : SymFock ℂ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦
        ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) *
          (⟪φ, A (coveringCoherentState σ p.1 p.2)⟫_ℂ *
            ⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ) := by
  refine (coveringResolutionForm_integrableOn hσ Φ (A.adjoint φ) ψ).congr_fun (fun p _ ↦ ?_)
    (measurableSet_Ioi.prod measurableSet_Ioo)
  dsimp only
  rw [A.adjoint_inner_left]

/-- Exact identification of the vector transformation integral via `A.adjoint`. -/
theorem coveringResolutionForm_adjoint_left (σ Φ : ℝ) (A : SymFock ℂ →L[ℂ] SymFock ℂ)
    (φ ψ : SymFock ℂ) :
    coveringResolutionForm σ Φ (A.adjoint φ) ψ =
      ((1 / (2 * Φ) : ℝ) : ℂ) *
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ,
          ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) *
            (⟪φ, A (coveringCoherentState σ p.1 p.2)⟫_ℂ *
              ⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ) := by
  rw [coveringResolutionForm_def]
  congr 1
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ ↦ ?_
  rw [A.adjoint_inner_left]

/-- Iterated integral form of `coveringResolutionForm_adjoint_left`. -/
theorem coveringResolutionForm_adjoint_left_eq_iterated {σ Φ : ℝ} (hσ : 0 < σ) (hΦ : 0 ≤ Φ)
    (A : SymFock ℂ →L[ℂ] SymFock ℂ) (φ ψ : SymFock ℂ) :
    ((1 / (2 * Φ) : ℝ) : ℂ) *
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ,
        ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) *
          (⟪φ, A (coveringCoherentState σ p.1 p.2)⟫_ℂ *
            ⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ) =
      ((1 / (2 * Φ) : ℝ) : ℂ) *
        ∫ θ in (-Φ)..Φ, ∫ r in Set.Ioi (0 : ℝ),
          ((r * coveringWeight σ (r ^ 2) : ℝ) : ℂ) *
            (⟪φ, A (coveringCoherentState σ r θ)⟫_ℂ *
              ⟪coveringCoherentState σ r θ, ψ⟫_ℂ) := by
  rw [← coveringResolutionForm_adjoint_left, coveringResolutionForm_eq_iterated hσ hΦ]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [A.adjoint_inner_left]

/-- **Vector Transformation Law (`eq33`)**, general vector form. -/
theorem tendsto_vectorTransform {σ : ℝ} (hσ : 0 < σ) (A : SymFock ℂ →L[ℂ] SymFock ℂ)
    (φ ψ : SymFock ℂ) :
    Tendsto
      (fun Φ : ℝ ↦
        ((1 / (2 * Φ) : ℝ) : ℂ) *
          ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ,
            ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) *
              (⟪φ, A (coveringCoherentState σ p.1 p.2)⟫_ℂ *
                ⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ))
      atTop (𝓝 ⟪φ, A ψ⟫_ℂ) := by
  rw [← A.adjoint_inner_left]
  exact (tendsto_coveringResolutionForm hσ (A.adjoint φ) ψ).congr fun Φ ↦
    coveringResolutionForm_adjoint_left σ Φ A φ ψ

/-- **Vector Transformation Law (`eq33`)** at a covering coherent state `|r, θ⟩_σ`. -/
theorem tendsto_vectorTransform_coveringCoherentState {σ : ℝ} (hσ : 0 < σ)
    (A : SymFock ℂ →L[ℂ] SymFock ℂ) (r θ : ℝ) (ψ : SymFock ℂ) :
    Tendsto
      (fun Φ : ℝ ↦
        ((1 / (2 * Φ) : ℝ) : ℂ) *
          ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ,
            ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) *
              (⟪coveringCoherentState σ r θ, A (coveringCoherentState σ p.1 p.2)⟫_ℂ *
                ⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ))
      atTop (𝓝 ⟪coveringCoherentState σ r θ, A ψ⟫_ℂ) :=
  tendsto_vectorTransform hσ A (coveringCoherentState σ r θ) ψ

/-- Iterated integral version of `tendsto_vectorTransform_coveringCoherentState` (`eq33`). -/
theorem tendsto_vectorTransform_coveringCoherentState_iterated {σ : ℝ} (hσ : 0 < σ)
    (A : SymFock ℂ →L[ℂ] SymFock ℂ) (r θ : ℝ) (ψ : SymFock ℂ) :
    Tendsto
      (fun Φ : ℝ ↦
        ((1 / (2 * Φ) : ℝ) : ℂ) *
          ∫ θ' in (-Φ)..Φ, ∫ r' in Set.Ioi (0 : ℝ),
            ((r' * coveringWeight σ (r' ^ 2) : ℝ) : ℂ) *
              (⟪coveringCoherentState σ r θ, A (coveringCoherentState σ r' θ')⟫_ℂ *
                ⟪coveringCoherentState σ r' θ', ψ⟫_ℂ))
      atTop (𝓝 ⟪coveringCoherentState σ r θ, A ψ⟫_ℂ) := by
  refine (tendsto_vectorTransform_coveringCoherentState hσ A r θ ψ).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Φ hΦ
  exact coveringResolutionForm_adjoint_left_eq_iterated hσ hΦ A
    (coveringCoherentState σ r θ) ψ

/-- Integrability of the covering-space operator transformation integrand (`eq34`). -/
theorem integrableOn_operatorTransform {σ : ℝ} (hσ : 0 < σ) (Φ : ℝ)
    (A₁ A₂ : SymFock ℂ →L[ℂ] SymFock ℂ) (φ ψ : SymFock ℂ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦
        ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) *
          (⟪φ, A₁ (coveringCoherentState σ p.1 p.2)⟫_ℂ *
            ⟪coveringCoherentState σ p.1 p.2, A₂ ψ⟫_ℂ))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ) :=
  integrableOn_vectorTransform hσ Φ A₁ φ (A₂ ψ)

/-- **Operator Transformation Law (`eq34`)**, general vector matrix element form. -/
theorem tendsto_operatorTransform {σ : ℝ} (hσ : 0 < σ)
    (A₁ A₂ : SymFock ℂ →L[ℂ] SymFock ℂ) (φ ψ : SymFock ℂ) :
    Tendsto
      (fun Φ : ℝ ↦
        ((1 / (2 * Φ) : ℝ) : ℂ) *
          ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ,
            ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) *
              (⟪φ, A₁ (coveringCoherentState σ p.1 p.2)⟫_ℂ *
                ⟪coveringCoherentState σ p.1 p.2, A₂ ψ⟫_ℂ))
      atTop (𝓝 ⟪φ, (A₁.comp A₂) ψ⟫_ℂ) :=
  tendsto_vectorTransform hσ A₁ φ (A₂ ψ)

/-- **Operator Transformation Law (`eq34`)** between covering coherent states. -/
theorem tendsto_operatorTransform_coveringCoherentState {σ : ℝ} (hσ : 0 < σ)
    (A₁ A₂ : SymFock ℂ →L[ℂ] SymFock ℂ) (r θ r' θ' : ℝ) :
    Tendsto
      (fun Φ : ℝ ↦
        ((1 / (2 * Φ) : ℝ) : ℂ) *
          ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ,
            ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) *
              (⟪coveringCoherentState σ r θ, A₁ (coveringCoherentState σ p.1 p.2)⟫_ℂ *
                ⟪coveringCoherentState σ p.1 p.2, A₂ (coveringCoherentState σ r' θ')⟫_ℂ))
      atTop (𝓝 ⟪coveringCoherentState σ r θ, (A₁.comp A₂) (coveringCoherentState σ r' θ')⟫_ℂ) :=
  tendsto_operatorTransform hσ A₁ A₂ (coveringCoherentState σ r θ) (coveringCoherentState σ r' θ')

/-- Iterated integral version of `tendsto_operatorTransform_coveringCoherentState` (`eq34`). -/
theorem tendsto_operatorTransform_coveringCoherentState_iterated {σ : ℝ} (hσ : 0 < σ)
    (A₁ A₂ : SymFock ℂ →L[ℂ] SymFock ℂ) (r θ r' θ' : ℝ) :
    Tendsto
      (fun Φ : ℝ ↦
        ((1 / (2 * Φ) : ℝ) : ℂ) *
          ∫ θ'' in (-Φ)..Φ, ∫ r'' in Set.Ioi (0 : ℝ),
            ((r'' * coveringWeight σ (r'' ^ 2) : ℝ) : ℂ) *
              (⟪coveringCoherentState σ r θ, A₁ (coveringCoherentState σ r'' θ'')⟫_ℂ *
                ⟪coveringCoherentState σ r'' θ'', A₂ (coveringCoherentState σ r' θ')⟫_ℂ))
      atTop (𝓝 ⟪coveringCoherentState σ r θ, (A₁.comp A₂) (coveringCoherentState σ r' θ')⟫_ℂ) :=
  tendsto_vectorTransform_coveringCoherentState_iterated hσ A₁ r θ
    (A₂ (coveringCoherentState σ r' θ'))

/-! ### 4. Vector Decomposition Law (`eq35`) -/

/-- Covering-space Bochner integral approximant to a vector `ψ : SymFock ℂ` (`eq35`). -/
def coveringVectorApprox (σ Φ : ℝ) (ψ : SymFock ℂ) : SymFock ℂ :=
  ((1 / (2 * Φ) : ℝ) : ℂ) •
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ,
      ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) •
        (⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ • coveringCoherentState σ p.1 p.2)

/-- Unfolding lemma for `coveringVectorApprox`. -/
theorem coveringVectorApprox_def (σ Φ : ℝ) (ψ : SymFock ℂ) :
    coveringVectorApprox σ Φ ψ =
      ((1 / (2 * Φ) : ℝ) : ℂ) •
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ,
          ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) •
            (⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ • coveringCoherentState σ p.1 p.2) := by
  rfl

@[simp]
theorem coveringVectorApprox_zero (σ Φ : ℝ) : coveringVectorApprox σ Φ 0 = 0 := by
  simp [coveringVectorApprox_def]

private theorem integrableOn_Ioi_rpow_mul_exp_neg_half_rpow {p q : ℝ} (hp : 0 < p)
    (hq : -1 < q) :
    IntegrableOn (fun r : ℝ ↦ r ^ q * Real.exp (-r ^ p / 2)) (Set.Ioi 0) := by
  let s : ℝ := (q + 1) / p
  have hs : 0 < s := div_pos (by linarith) hp
  have hGamma : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent hs
  have him : (fun r : ℝ ↦ r ^ p / 2) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact div_pos (Real.rpow_pos_of_pos hr p) two_pos
    · intro hu
      refine ⟨(2 * u) ^ (1 / p), Real.rpow_pos_of_pos (mul_pos two_pos hu) _, ?_⟩
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
      ring
  rw [← him] at hGamma
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ x ^ p / 2) (p * r ^ (p - 1) / 2) (Set.Ioi 0) r :=
    fun r hr ↦ ((Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hr).ne')).div_const 2)
      |>.hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ ↦ x ^ p / 2) (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hpow : x ^ p = y ^ p := by linarith
    exact (Real.rpow_left_injOn hp.ne') (mem_Ioi.mp hx).le (mem_Ioi.mp hy).le hpow
  have hpull :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1))).mp hGamma
  let c : ℝ := p / 2 * (2 : ℝ) ^ (-(s - 1))
  have hc : c ≠ 0 := by positivity
  have hcongr :
      IntegrableOn (fun r : ℝ ↦ c * (r ^ q * Real.exp (-r ^ p / 2))) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun hpull (fun r hr ↦ ?_) measurableSet_Ioi
    have hr0 : 0 < r := mem_Ioi.mp hr
    rw [smul_eq_mul, abs_of_pos (div_pos (mul_pos hp (Real.rpow_pos_of_pos hr0 _)) two_pos),
      Real.div_rpow (Real.rpow_nonneg hr0.le p) zero_le_two, ← Real.rpow_mul hr0.le]
    simp only [div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
    have hexp : p - 1 + p * (s - 1) = q := by
      dsimp only [s]; field_simp [hp.ne']; ring
    have hrpow_q : r ^ (p - 1) * r ^ (p * (s - 1)) = r ^ q := by
      rw [← Real.rpow_add hr0, hexp]
    dsimp only [c]
    calc
      p * r ^ (p - 1) / 2 * (Real.exp (-(r ^ p / 2)) * (r ^ (p * (s - 1)) * (2 : ℝ) ^ (-(s - 1))))
        = (p / 2 * (2 : ℝ) ^ (-(s - 1))) *
            ((r ^ (p - 1) * r ^ (p * (s - 1))) * Real.exp (-r ^ p / 2)) := by
          rw [neg_div]; ring
      _ = (p / 2 * (2 : ℝ) ^ (-(s - 1))) * (r ^ q * Real.exp (-r ^ p / 2)) := by rw [hrpow_q]
  exact IntegrableOn.congr_fun (hcongr.const_mul c⁻¹)
    (fun r _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]) measurableSet_Ioi

private theorem continuousOn_coveringCoherentState_hl (σ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ coveringCoherentState σ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have hcp : (fun p : ℝ × ℝ ↦ coveringParam σ p.1 p.2) =
      fun p : ℝ × ℝ ↦ ((p.1 ^ σ : ℝ) : ℂ) * Complex.exp (Complex.I * (σ * p.2)) :=
    funext fun p ↦ coveringParam_def σ p.1 p.2
  have hcont_cp : ContinuousOn (fun p : ℝ × ℝ ↦ coveringParam σ p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
    rw [hcp]
    refine ContinuousOn.mul ?_ ?_
    · refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact continuous_fst.continuousOn.rpow_const fun p hp ↦ Or.inl (mem_Ioi.mp hp.1).ne'
    · exact ContinuousOn.cexp (continuousOn_const.mul (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn continuousOn_snd)))
  have hcoh : (fun z : ℂ ↦ coherentState z) =
      fun z : ℂ ↦ Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2) • expVec z :=
    funext coherentState_def
  have hcont_coh : Continuous (fun z : ℂ ↦ coherentState z) := by
    rw [hcoh]
    have hscalar : Continuous (fun z : ℂ ↦ Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2)) :=
      Continuous.cexp ((Continuous.neg (Complex.continuous_ofReal.comp
        ((continuous_norm : Continuous fun z : ℂ ↦ ‖z‖).pow 2))).div_const 2)
    exact hscalar.smul (continuous_expVec (H := ℂ))
  have hcov : (fun p : ℝ × ℝ ↦ coveringCoherentState σ p.1 p.2) =
      fun p : ℝ × ℝ ↦ coherentState (coveringParam σ p.1 p.2) :=
    funext fun p ↦ coveringCoherentState_def σ p.1 p.2
  rw [hcov]
  exact hcont_coh.comp_continuousOn hcont_cp

private theorem continuousOn_coveringWeight_sq_hl (σ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * coveringWeight σ (p.1 ^ 2))
      (Set.Ioi 0 ×ˢ Set.univ) := by
  refine ContinuousOn.mul continuous_fst.continuousOn ?_
  have hcw : (fun p : ℝ × ℝ ↦ coveringWeight σ (p.1 ^ 2)) =
      fun p : ℝ × ℝ ↦ 2 * σ * (p.1 ^ 2) ^ (σ - 1) :=
    funext fun p ↦ coveringWeight_def σ (p.1 ^ 2)
  rw [hcw]
  exact ContinuousOn.mul continuousOn_const <|
    (continuous_fst.pow 2).continuousOn.rpow_const fun p hp ↦
      Or.inl (pow_ne_zero 2 (mem_Ioi.mp hp.1).ne')

/-- Bochner integrability of the `eq35` integrand on `(0, ∞) × (-Φ, Φ)` for `numberState n`. -/
theorem coveringVectorApprox_integrableOn_numberState {σ : ℝ} (hσ : 0 < σ) (Φ : ℝ) (n : ℕ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦
        ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) •
          (⟪coveringCoherentState σ p.1 p.2, numberState n⟫_ℂ •
            coveringCoherentState σ p.1 p.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ) := by
  by_cases hΦ : Φ ≤ 0
  · rw [Set.Ioo_eq_empty (by linarith), Set.prod_empty]
    exact integrableOn_empty
  · push Not at hΦ
    let F : ℝ × ℝ → SymFock ℂ := fun p ↦
      ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) •
        (⟪coveringCoherentState σ p.1 p.2, numberState n⟫_ℂ • coveringCoherentState σ p.1 p.2)
    have hinner_cont :
        ContinuousOn (fun p : ℝ × ℝ ↦ ⟪coveringCoherentState σ p.1 p.2, numberState n⟫_ℂ)
          (Set.Ioi 0 ×ˢ Set.univ) :=
      (continuousOn_coveringCoherentState_hl σ).inner continuousOn_const
    have hF_cont : ContinuousOn F (Set.Ioi 0 ×ˢ Set.univ) :=
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_coveringWeight_sq_hl σ)).smul
        (hinner_cont.smul (continuousOn_coveringCoherentState_hl σ))
    have hF_aesm : AEStronglyMeasurable F (volume.restrict (Set.Ioi 0 ×ˢ Set.Ioo (-Φ) Φ)) :=
      (hF_cont.mono (Set.prod_mono_right (Set.subset_univ _))).aestronglyMeasurable
        (measurableSet_Ioi.prod measurableSet_Ioo)
    let g : ℝ → ℝ := fun r ↦
      (Real.sqrt (n.factorial : ℝ))⁻¹ *
        (r ^ ((n : ℝ) * σ + 1) * coveringWeight σ (r ^ 2) * Real.exp (-r ^ (2 * σ) / 2))
    have h2σ : 0 < 2 * σ := by positivity
    have hq : -1 < (n : ℝ) * σ + 2 * σ - 1 := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) * σ := by positivity
      linarith
    have hg_int : IntegrableOn g (Set.Ioi 0) := by
      have hi := (integrableOn_Ioi_rpow_mul_exp_neg_half_rpow h2σ hq).const_mul
        ((Real.sqrt (n.factorial : ℝ))⁻¹ * (2 * σ))
      refine IntegrableOn.congr_fun hi (fun r hr ↦ ?_) measurableSet_Ioi
      have hr0 : 0 < r := mem_Ioi.mp hr
      dsimp only [g]
      rw [coveringWeight_def, ← Real.rpow_two, ← Real.rpow_mul hr0.le]
      have hpow : r ^ ((n : ℝ) * σ + 1) * r ^ (2 * (σ - 1)) =
          r ^ ((n : ℝ) * σ + 2 * σ - 1) := by
        rw [← Real.rpow_add hr0]
        congr 1; ring
      calc
        (Real.sqrt (n.factorial : ℝ))⁻¹ * (2 * σ) *
            (r ^ ((n : ℝ) * σ + 2 * σ - 1) * Real.exp (-r ^ (2 * σ) / 2))
          = (Real.sqrt (n.factorial : ℝ))⁻¹ *
              ((r ^ ((n : ℝ) * σ + 1) * r ^ (2 * (σ - 1))) * (2 * σ) *
                Real.exp (-r ^ (2 * σ) / 2)) := by
              rw [hpow]; ring
        _ = (Real.sqrt (n.factorial : ℝ))⁻¹ *
              (r ^ ((n : ℝ) * σ + 1) * (2 * σ * r ^ (2 * (σ - 1))) *
                Real.exp (-r ^ (2 * σ) / 2)) := by ring
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (-Φ) Φ)) := ⟨by simp⟩
    have hg_prod : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ) := by
      have hp := hg_int.integrable.comp_fst (volume.restrict (Set.Ioo (-Φ) Φ))
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at hp
    refine hg_prod.mono' hF_aesm ?_
    refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
    refine le_of_eq ?_
    have hr0 : 0 < p.1 := mem_Ioi.mp hp.1
    have hw_nn : 0 ≤ p.1 * coveringWeight σ (p.1 ^ 2) :=
      mul_nonneg hr0.le (coveringWeight_pos hσ (sq_pos_of_pos hr0)).le
    have hnorm_in :
        ‖⟪coveringCoherentState σ p.1 p.2, numberState n⟫_ℂ‖ =
          (Real.sqrt (n.factorial : ℝ))⁻¹ *
            (p.1 ^ ((n : ℝ) * σ) * Real.exp (-p.1 ^ (2 * σ) / 2)) := by
      rw [← inner_conj_symm (coveringCoherentState σ p.1 p.2) (numberState n),
        Complex.norm_conj, inner_numberState_coveringCoherentState_hl hr0.le p.2 n,
        norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _),
        show Complex.I * (((n : ℝ) * σ * p.2 : ℝ) : ℂ) =
            (((n : ℝ) * σ * p.2 : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        show -((p.1 ^ (2 * σ) : ℝ) : ℂ) / 2 = ((-p.1 ^ (2 * σ) / 2 : ℝ) : ℂ) by
          push_cast; ring,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      ring
    dsimp only [F, g]
    rw [norm_smul, norm_smul, norm_coveringCoherentState, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hw_nn, hnorm_in]
    have hpow : p.1 * p.1 ^ ((n : ℝ) * σ) = p.1 ^ ((n : ℝ) * σ + 1) := by
      nth_rw 1 [← Real.rpow_one p.1]
      rw [← Real.rpow_add hr0]
      congr 1; ring
    calc
      p.1 * coveringWeight σ (p.1 ^ 2) *
          ((Real.sqrt (n.factorial : ℝ))⁻¹ *
            (p.1 ^ ((n : ℝ) * σ) * Real.exp (-p.1 ^ (2 * σ) / 2)))
        = (Real.sqrt (n.factorial : ℝ))⁻¹ *
            ((p.1 * p.1 ^ ((n : ℝ) * σ)) * coveringWeight σ (p.1 ^ 2) *
              Real.exp (-p.1 ^ (2 * σ) / 2)) := by ring
      _ = (Real.sqrt (n.factorial : ℝ))⁻¹ *
            (p.1 ^ ((n : ℝ) * σ + 1) * coveringWeight σ (p.1 ^ 2) *
              Real.exp (-p.1 ^ (2 * σ) / 2)) := by rw [hpow]

private theorem eq_sum_numberState_of_mem_finiteParticle {ψ : SymFock ℂ}
    (hψ : ψ ∈ FiniteParticleSubmodule ℂ) :
    ψ = ∑ n ∈ (mem_finiteParticleSubmodule_iff.mp hψ).toFinset,
      ⟪numberState n, ψ⟫_ℂ • numberState n := by
  let sψ := (mem_finiteParticleSubmodule_iff.mp hψ).toFinset
  have hs := hasSum_inner_numberState_smul ψ
  refine (hasSum_sum_of_ne_finset_zero (f := fun n ↦ ⟪numberState n, ψ⟫_ℂ • numberState n)
    (s := sψ) fun n hn ↦ ?_).unique hs |>.symm
  have h0 : ψ n = 0 := by
    by_contra hne
    exact hn ((mem_finiteParticleSubmodule_iff.mp hψ).mem_toFinset.mpr hne)
  rw [numberState_def, fockNumberVec_def, inner_sectorIncl_left, h0, inner_zero_right, zero_smul]

/-- Bochner integrability of the `eq35` integrand on `(0, ∞) × (-Φ, Φ)` for all
`ψ ∈ FiniteParticleSubmodule ℂ`. -/
theorem coveringVectorApprox_integrableOn {σ : ℝ} (hσ : 0 < σ) (Φ : ℝ) {ψ : SymFock ℂ}
    (hψ : ψ ∈ FiniteParticleSubmodule ℂ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦
        ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) •
          (⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ • coveringCoherentState σ p.1 p.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ) := by
  let sψ := (mem_finiteParticleSubmodule_iff.mp hψ).toFinset
  have hψ_eq := eq_sum_numberState_of_mem_finiteParticle hψ
  have hsum_int :
      IntegrableOn
        (fun p : ℝ × ℝ ↦
          ∑ n ∈ sψ, ⟪numberState n, ψ⟫_ℂ •
            (((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) •
              (⟪coveringCoherentState σ p.1 p.2, numberState n⟫_ℂ •
                coveringCoherentState σ p.1 p.2)))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ) :=
    integrable_finsetSum sψ fun n _ ↦
      (coveringVectorApprox_integrableOn_numberState hσ Φ n).smul ⟪numberState n, ψ⟫_ℂ
  refine hsum_int.congr_fun (fun p _ ↦ ?_) (measurableSet_Ioi.prod measurableSet_Ioo)
  dsimp only
  conv_rhs => rw [hψ_eq]
  rw [inner_sum, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [inner_smul_right, mul_smul, smul_comm]

/-- Iterated Bochner integral form of `coveringVectorApprox` on `FiniteParticleSubmodule ℂ`. -/
theorem coveringVectorApprox_eq_iterated {σ Φ : ℝ} (hσ : 0 < σ) (hΦ : 0 ≤ Φ) {ψ : SymFock ℂ}
    (hψ : ψ ∈ FiniteParticleSubmodule ℂ) :
    coveringVectorApprox σ Φ ψ =
      ((1 / (2 * Φ) : ℝ) : ℂ) •
        ∫ θ in (-Φ)..Φ, ∫ r in Set.Ioi (0 : ℝ),
          ((r * coveringWeight σ (r ^ 2) : ℝ) : ℂ) •
            (⟪coveringCoherentState σ r θ, ψ⟫_ℂ • coveringCoherentState σ r θ) := by
  rw [coveringVectorApprox_def, Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
  have hi : IntegrableOn
      (fun p : ℝ × ℝ ↦ ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) •
        (⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ • coveringCoherentState σ p.1 p.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ) (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod] using coveringVectorApprox_integrableOn hσ Φ hψ
  have hi_swap : IntegrableOn
      (fun z : ℝ × ℝ ↦ ((z.swap.1 * coveringWeight σ (z.swap.1 ^ 2) : ℝ) : ℂ) •
        (⟪coveringCoherentState σ z.swap.1 z.swap.2, ψ⟫_ℂ •
          coveringCoherentState σ z.swap.1 z.swap.2))
      (Set.Ioo (-Φ) Φ ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume) := hi.swap
  rw [← MeasureTheory.setIntegral_prod_swap (Set.Ioi (0 : ℝ)) (Set.Ioo (-Φ) Φ),
    setIntegral_prod _ hi_swap, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  simp only [Prod.swap_prod_mk]

/-- Weak pairing identity `⟪φ, coveringVectorApprox σ Φ ψ⟫_ℂ = coveringResolutionForm σ Φ φ ψ`
for `ψ ∈ FiniteParticleSubmodule ℂ`. -/
theorem inner_coveringVectorApprox_eq {σ : ℝ} (hσ : 0 < σ) (Φ : ℝ) (φ : SymFock ℂ)
    {ψ : SymFock ℂ} (hψ : ψ ∈ FiniteParticleSubmodule ℂ) :
    ⟪φ, coveringVectorApprox σ Φ ψ⟫_ℂ = coveringResolutionForm σ Φ φ ψ := by
  rw [coveringVectorApprox_def, coveringResolutionForm_def, inner_smul_right]
  have hint := (innerSL ℂ φ).integral_comp_comm (coveringVectorApprox_integrableOn hσ Φ hψ)
  have hinner : ⟪φ, ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ,
      ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) •
        (⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ • coveringCoherentState σ p.1 p.2)⟫_ℂ =
      (innerSL ℂ φ) (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ) Φ,
        ((p.1 * coveringWeight σ (p.1 ^ 2) : ℝ) : ℂ) •
          (⟪coveringCoherentState σ p.1 p.2, ψ⟫_ℂ • coveringCoherentState σ p.1 p.2)) := rfl
  rw [hinner, ← hint]
  congr 1
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ ↦ ?_
  change ⟪φ, _⟫_ℂ = _
  rw [inner_smul_right, inner_smul_right]
  ring

/-- Left pairing identity `⟪coveringVectorApprox σ Φ φ, ψ⟫_ℂ = coveringResolutionForm σ Φ φ ψ`
for `φ ∈ FiniteParticleSubmodule ℂ`. -/
theorem coveringVectorApprox_inner_eq {σ : ℝ} (hσ : 0 < σ) (Φ : ℝ) {φ : SymFock ℂ}
    (hφ : φ ∈ FiniteParticleSubmodule ℂ) (ψ : SymFock ℂ) :
    ⟪coveringVectorApprox σ Φ φ, ψ⟫_ℂ = coveringResolutionForm σ Φ φ ψ := by
  rw [← inner_conj_symm, inner_coveringVectorApprox_eq hσ Φ ψ hφ,
    coveringResolutionForm_conj_symm]

/-- Operator-free norm bound `‖coveringVectorApprox σ Φ ψ‖ ≤ (1 + π / (σ Φ)) * ‖ψ‖`
on `FiniteParticleSubmodule ℂ`. -/
theorem coveringVectorApprox_norm_le {σ Φ : ℝ} (hσ : 0 < σ) (hΦ : 0 < Φ) {ψ : SymFock ℂ}
    (hψ : ψ ∈ FiniteParticleSubmodule ℂ) :
    ‖coveringVectorApprox σ Φ ψ‖ ≤ (1 + Real.pi / (σ * Φ)) * ‖ψ‖ := by
  by_cases h0 : ‖coveringVectorApprox σ Φ ψ‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖coveringVectorApprox σ Φ ψ‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hsq : ‖coveringVectorApprox σ Φ ψ‖ * ‖coveringVectorApprox σ Φ ψ‖ ≤
        ((1 + Real.pi / (σ * Φ)) * ‖ψ‖) * ‖coveringVectorApprox σ Φ ψ‖ := by
      calc
        ‖coveringVectorApprox σ Φ ψ‖ * ‖coveringVectorApprox σ Φ ψ‖
          = ‖coveringVectorApprox σ Φ ψ‖ ^ 2 := (sq _).symm
        _ = ‖⟪coveringVectorApprox σ Φ ψ, coveringVectorApprox σ Φ ψ⟫_ℂ‖ := by
            rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
              abs_of_nonneg (norm_nonneg _)]
        _ = ‖coveringResolutionForm σ Φ (coveringVectorApprox σ Φ ψ) ψ‖ := by
            rw [inner_coveringVectorApprox_eq hσ Φ _ hψ]
        _ ≤ (1 + Real.pi / (σ * Φ)) * ‖coveringVectorApprox σ Φ ψ‖ * ‖ψ‖ :=
            coveringResolutionForm_norm_le hσ hΦ _ ψ
        _ = ((1 + Real.pi / (σ * Φ)) * ‖ψ‖) * ‖coveringVectorApprox σ Φ ψ‖ := by ring
    exact le_of_mul_le_mul_right hsq hpos

/-- **Vector Decomposition Law (`eq35`, strong Bochner integral form)**:
for `ψ ∈ FiniteParticleSubmodule ℂ`, `coveringVectorApprox σ Φ ψ → ψ` in norm in `SymFock ℂ`. -/
theorem tendsto_coveringVectorApprox {σ : ℝ} (hσ : 0 < σ) {ψ : SymFock ℂ}
    (hψ : ψ ∈ FiniteParticleSubmodule ℂ) :
    Tendsto (fun Φ : ℝ ↦ coveringVectorApprox σ Φ ψ) atTop (𝓝 ψ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_lim : Tendsto (fun Φ : ℝ ↦ ‖coveringVectorApprox σ Φ ψ - ψ‖ ^ 2) atTop (𝓝 0) := by
    let upper : ℝ → ℝ := fun Φ ↦
      ((1 + Real.pi / (σ * Φ)) * ‖ψ‖) ^ 2 - 2 * (coveringResolutionForm σ Φ ψ ψ).re + ‖ψ‖ ^ 2
    have hup_lim : Tendsto upper atTop (𝓝 (‖ψ‖ ^ 2 - 2 * ‖ψ‖ ^ 2 + ‖ψ‖ ^ 2)) := by
      have h1 : Tendsto (fun Φ : ℝ ↦ ((1 + Real.pi / (σ * Φ)) * ‖ψ‖) ^ 2) atTop
          (𝓝 (((1 + 0) * ‖ψ‖) ^ 2)) := by
        refine (((tendsto_const_nhds.div_atTop
          (tendsto_id.const_mul_atTop hσ)).const_add 1).mul_const ‖ψ‖).pow 2
      have h2 : Tendsto (fun Φ : ℝ ↦ 2 * (coveringResolutionForm σ Φ ψ ψ).re) atTop
          (𝓝 (2 * ‖ψ‖ ^ 2)) := by
        have hre := (Complex.reCLM.continuous.tendsto _).comp
          (tendsto_coveringResolutionForm hσ ψ ψ)
        have hinner : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
          rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
        simpa only [Function.comp_def, Complex.reCLM_apply, hinner] using hre.const_mul 2
      simpa only [add_zero, one_mul] using (h1.sub h2).add tendsto_const_nhds
    have hzero : ‖ψ‖ ^ 2 - 2 * ‖ψ‖ ^ 2 + ‖ψ‖ ^ 2 = 0 := by ring
    rw [hzero] at hup_lim
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hup_lim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Φ hΦ
    rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_eq_complex_re,
      coveringVectorApprox_inner_eq hσ Φ hψ ψ]
    have hle := coveringVectorApprox_norm_le hσ hΦ hψ
    have hsq_le : ‖coveringVectorApprox σ Φ ψ‖ ^ 2 ≤ ((1 + Real.pi / (σ * Φ)) * ‖ψ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    dsimp only [upper]
    linarith
  have hsqrt := hsq_lim.sqrt
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun Φ ↦ Real.sqrt_sq (norm_nonneg _)

/-- Strong Bochner integral convergence (`eq35`) on every Fock number state `|n⟩`. -/
theorem tendsto_coveringVectorApprox_numberState {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    Tendsto (fun Φ : ℝ ↦ coveringVectorApprox σ Φ (numberState n)) atTop (𝓝 (numberState n)) := by
  have hn : numberState n ∈ FiniteParticleSubmodule ℂ := by
    rw [numberState_def, fockNumberVec_def]
    exact sectorIncl_mem_finiteParticleSubmodule n (symPow n (1 : ℂ))
  exact tendsto_coveringVectorApprox hσ hn

/-- **Vector Decomposition Law (`eq35`, weak form)** for all `φ, ψ : SymFock ℂ`. -/
theorem tendsto_coveringVectorApprox_weak {σ : ℝ} (hσ : 0 < σ) (φ ψ : SymFock ℂ) :
    Tendsto (fun Φ : ℝ ↦ coveringResolutionForm σ Φ φ ψ) atTop (𝓝 ⟪φ, ψ⟫_ℂ) :=
  tendsto_coveringResolutionForm hσ φ ψ

/-! ### 5. Operator Decomposition Law (`eq36`) -/

/-- Double covering-space sesquilinear operator decomposition integral (`eq36`). -/
def coveringOperatorForm (σ Φ₁ Φ₂ : ℝ) (A : SymFock ℂ →L[ℂ] SymFock ℂ)
    (φ ψ : SymFock ℂ) : ℂ :=
  ((1 / (2 * Φ₁) : ℝ) : ℂ) *
    ∫ p₁ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ₁) Φ₁,
      ((p₁.1 * coveringWeight σ (p₁.1 ^ 2) : ℝ) : ℂ) *
        (⟪φ, coveringCoherentState σ p₁.1 p₁.2⟫_ℂ *
          (((1 / (2 * Φ₂) : ℝ) : ℂ) *
            ∫ p₂ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ₂) Φ₂,
              ((p₂.1 * coveringWeight σ (p₂.1 ^ 2) : ℝ) : ℂ) *
                (⟪coveringCoherentState σ p₁.1 p₁.2,
                    A (coveringCoherentState σ p₂.1 p₂.2)⟫_ℂ *
                  ⟪coveringCoherentState σ p₂.1 p₂.2, ψ⟫_ℂ)))

/-- Unfolding lemma for `coveringOperatorForm`. -/
theorem coveringOperatorForm_def (σ Φ₁ Φ₂ : ℝ) (A : SymFock ℂ →L[ℂ] SymFock ℂ)
    (φ ψ : SymFock ℂ) :
    coveringOperatorForm σ Φ₁ Φ₂ A φ ψ =
      ((1 / (2 * Φ₁) : ℝ) : ℂ) *
        ∫ p₁ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ₁) Φ₁,
          ((p₁.1 * coveringWeight σ (p₁.1 ^ 2) : ℝ) : ℂ) *
            (⟪φ, coveringCoherentState σ p₁.1 p₁.2⟫_ℂ *
              (((1 / (2 * Φ₂) : ℝ) : ℂ) *
                ∫ p₂ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ₂) Φ₂,
                  ((p₂.1 * coveringWeight σ (p₂.1 ^ 2) : ℝ) : ℂ) *
                    (⟪coveringCoherentState σ p₁.1 p₁.2,
                        A (coveringCoherentState σ p₂.1 p₂.2)⟫_ℂ *
                      ⟪coveringCoherentState σ p₂.1 p₂.2, ψ⟫_ℂ))) := by
  rfl

@[simp]
theorem coveringOperatorForm_zero_left (σ Φ₁ Φ₂ : ℝ) (A : SymFock ℂ →L[ℂ] SymFock ℂ)
    (ψ : SymFock ℂ) :
    coveringOperatorForm σ Φ₁ Φ₂ A 0 ψ = 0 := by
  simp [coveringOperatorForm_def]

@[simp]
theorem coveringOperatorForm_zero_right (σ Φ₁ Φ₂ : ℝ) (A : SymFock ℂ →L[ℂ] SymFock ℂ)
    (φ : SymFock ℂ) :
    coveringOperatorForm σ Φ₁ Φ₂ A φ 0 = 0 := by
  simp [coveringOperatorForm_def]

private def coveringOperatorRiesz {σ : ℝ} (hσ : 0 < σ) (Φ₂ : ℝ)
    (A : SymFock ℂ →L[ℂ] SymFock ℂ) (ψ : SymFock ℂ) : SymFock ℂ :=
  let M : ℝ := if 0 < Φ₂ then (1 + Real.pi / (σ * Φ₂)) * ‖A‖ * ‖ψ‖ else 0
  let F : SymFock ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦ conj (coveringResolutionForm σ Φ₂ (A.adjoint u) ψ)
      map_add' := fun u₁ u₂ ↦ by
        rw [map_add, coveringResolutionForm_add_left hσ, map_add]
      map_smul' := fun c u ↦ by
        rw [map_smul, coveringResolutionForm_smul_left]
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, smul_eq_mul] }
  let L : SymFock ℂ →L[ℂ] ℂ := F.mkContinuous M fun u ↦ by
    change ‖conj (coveringResolutionForm σ Φ₂ (A.adjoint u) ψ)‖ ≤ M * ‖u‖
    dsimp only [M]
    rw [Complex.norm_conj]
    split_ifs with hΦ₂
    · calc
        ‖coveringResolutionForm σ Φ₂ (A.adjoint u) ψ‖
          ≤ (1 + Real.pi / (σ * Φ₂)) * ‖A.adjoint u‖ * ‖ψ‖ :=
            coveringResolutionForm_norm_le hσ hΦ₂ _ ψ
        _ ≤ (1 + Real.pi / (σ * Φ₂)) * (‖A.adjoint‖ * ‖u‖) * ‖ψ‖ := by
            gcongr
            exact (A.adjoint).le_opNorm u
        _ = (1 + Real.pi / (σ * Φ₂)) * ‖A‖ * ‖ψ‖ * ‖u‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]; ring
    · have hle : Φ₂ ≤ 0 := not_lt.mp hΦ₂
      have hempty : Set.Ioo (-Φ₂) Φ₂ = ∅ := Set.Ioo_eq_empty (by linarith)
      simp only [coveringResolutionForm_def, hempty, Set.prod_empty, setIntegral_empty,
        mul_zero, norm_zero, zero_mul, le_refl]
  (InnerProductSpace.toDual ℂ (SymFock ℂ)).symm L

private theorem inner_coveringOperatorRiesz {σ : ℝ} (hσ : 0 < σ) (Φ₂ : ℝ)
    (A : SymFock ℂ →L[ℂ] SymFock ℂ) (ψ u : SymFock ℂ) :
    ⟪u, coveringOperatorRiesz hσ Φ₂ A ψ⟫_ℂ =
      coveringResolutionForm σ Φ₂ (A.adjoint u) ψ := by
  have h1 : ⟪coveringOperatorRiesz hσ Φ₂ A ψ, u⟫_ℂ =
      conj (coveringResolutionForm σ Φ₂ (A.adjoint u) ψ) := by
    dsimp only [coveringOperatorRiesz]
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  rw [← inner_conj_symm, h1, Complex.conj_conj]

private theorem norm_coveringOperatorRiesz_le {σ Φ₂ : ℝ} (hσ : 0 < σ) (hΦ₂ : 0 < Φ₂)
    (A : SymFock ℂ →L[ℂ] SymFock ℂ) (ψ : SymFock ℂ) :
    ‖coveringOperatorRiesz hσ Φ₂ A ψ‖ ≤ (1 + Real.pi / (σ * Φ₂)) * ‖A‖ * ‖ψ‖ := by
  have hnorm : ‖coveringOperatorRiesz hσ Φ₂ A ψ‖ ≤
      if 0 < Φ₂ then (1 + Real.pi / (σ * Φ₂)) * ‖A‖ * ‖ψ‖ else 0 := by
    dsimp only [coveringOperatorRiesz]
    rw [LinearIsometryEquiv.norm_map]
    refine LinearMap.mkContinuous_norm_le _ (by split_ifs; positivity) _
  rwa [ite_eq_left_iff.mpr (fun h ↦ (h hΦ₂).elim)] at hnorm

/-- Outer integrability of `coveringOperatorForm` on `(0, ∞) × (-Φ₁, Φ₁)` for all
`A : SymFock ℂ →L[ℂ] SymFock ℂ` and `φ, ψ : SymFock ℂ`. -/
theorem coveringOperatorForm_integrableOn_outer {σ : ℝ} (hσ : 0 < σ) (Φ₁ Φ₂ : ℝ)
    (A : SymFock ℂ →L[ℂ] SymFock ℂ) (φ ψ : SymFock ℂ) :
    IntegrableOn
      (fun p₁ : ℝ × ℝ ↦
        ((p₁.1 * coveringWeight σ (p₁.1 ^ 2) : ℝ) : ℂ) *
          (⟪φ, coveringCoherentState σ p₁.1 p₁.2⟫_ℂ *
            (((1 / (2 * Φ₂) : ℝ) : ℂ) *
              ∫ p₂ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ₂) Φ₂,
                ((p₂.1 * coveringWeight σ (p₂.1 ^ 2) : ℝ) : ℂ) *
                  (⟪coveringCoherentState σ p₁.1 p₁.2,
                      A (coveringCoherentState σ p₂.1 p₂.2)⟫_ℂ *
                    ⟪coveringCoherentState σ p₂.1 p₂.2, ψ⟫_ℂ))))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Φ₁) Φ₁) := by
  refine (coveringResolutionForm_integrableOn hσ Φ₁ φ
    (coveringOperatorRiesz hσ Φ₂ A ψ)).congr_fun (fun p₁ _ ↦ ?_)
    (measurableSet_Ioi.prod measurableSet_Ioo)
  dsimp only
  rw [inner_coveringOperatorRiesz hσ Φ₂ A ψ (coveringCoherentState σ p₁.1 p₁.2),
    coveringResolutionForm_adjoint_left]

/-- Exact representation of `coveringOperatorForm` via `coveringVectorApprox` when
`ψ ∈ FiniteParticleSubmodule ℂ`. -/
theorem coveringOperatorForm_eq_vectorApprox {σ : ℝ} (hσ : 0 < σ) (Φ₁ Φ₂ : ℝ)
    (A : SymFock ℂ →L[ℂ] SymFock ℂ) (φ : SymFock ℂ) {ψ : SymFock ℂ}
    (hψ : ψ ∈ FiniteParticleSubmodule ℂ) :
    coveringOperatorForm σ Φ₁ Φ₂ A φ ψ =
      coveringResolutionForm σ Φ₁ φ (A (coveringVectorApprox σ Φ₂ ψ)) := by
  rw [coveringOperatorForm_def, coveringResolutionForm_def]
  congr 1
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p₁ _ ↦ ?_
  rw [← coveringResolutionForm_adjoint_left, ← A.adjoint_inner_left,
    inner_coveringVectorApprox_eq hσ Φ₂ _ hψ, coveringResolutionForm_adjoint_left]

/-- Iterated 4-fold integral representation of `coveringOperatorForm`. -/
theorem coveringOperatorForm_eq_iterated {σ Φ₁ Φ₂ : ℝ} (hσ : 0 < σ) (hΦ₁ : 0 ≤ Φ₁)
    (hΦ₂ : 0 ≤ Φ₂) (A : SymFock ℂ →L[ℂ] SymFock ℂ) (φ ψ : SymFock ℂ) :
    coveringOperatorForm σ Φ₁ Φ₂ A φ ψ =
      ((1 / (2 * Φ₁) : ℝ) : ℂ) *
        ∫ θ₁ in (-Φ₁)..Φ₁, ∫ r₁ in Set.Ioi (0 : ℝ),
          ((r₁ * coveringWeight σ (r₁ ^ 2) : ℝ) : ℂ) *
            (⟪φ, coveringCoherentState σ r₁ θ₁⟫_ℂ *
              (((1 / (2 * Φ₂) : ℝ) : ℂ) *
                ∫ θ₂ in (-Φ₂)..Φ₂, ∫ r₂ in Set.Ioi (0 : ℝ),
                  ((r₂ * coveringWeight σ (r₂ ^ 2) : ℝ) : ℂ) *
                    (⟪coveringCoherentState σ r₁ θ₁,
                        A (coveringCoherentState σ r₂ θ₂)⟫_ℂ *
                      ⟪coveringCoherentState σ r₂ θ₂, ψ⟫_ℂ))) := by
  have h1 : coveringOperatorForm σ Φ₁ Φ₂ A φ ψ =
      coveringResolutionForm σ Φ₁ φ (coveringOperatorRiesz hσ Φ₂ A ψ) := by
    rw [coveringOperatorForm_def, coveringResolutionForm_def]
    congr 1
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p₁ _ ↦ ?_
    rw [inner_coveringOperatorRiesz, coveringResolutionForm_adjoint_left]
  rw [h1, coveringResolutionForm_eq_iterated hσ hΦ₁]
  congr 1
  refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun r₁ _ ↦ ?_
  rw [inner_coveringOperatorRiesz, coveringResolutionForm_eq_iterated hσ hΦ₂]
  congr 3
  refine intervalIntegral.integral_congr fun θ₂ _ ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun r₂ _ ↦ ?_
  rw [A.adjoint_inner_left]

/-- **Operator Decomposition Law (`eq36`, inner-iterated limit)**:
as `Φ₁ → ∞` for fixed `Φ₂`, `coveringOperatorForm σ Φ₁ Φ₂ A φ ψ` converges to
`coveringResolutionForm σ Φ₂ (A.adjoint φ) ψ`. -/
theorem tendsto_coveringOperatorForm_fst {σ : ℝ} (hσ : 0 < σ) (Φ₂ : ℝ)
    (A : SymFock ℂ →L[ℂ] SymFock ℂ) (φ ψ : SymFock ℂ) :
    Tendsto (fun Φ₁ : ℝ ↦ coveringOperatorForm σ Φ₁ Φ₂ A φ ψ) atTop
      (𝓝 (coveringResolutionForm σ Φ₂ (A.adjoint φ) ψ)) := by
  have hcongr : ∀ Φ₁ : ℝ,
      coveringOperatorForm σ Φ₁ Φ₂ A φ ψ =
        coveringResolutionForm σ Φ₁ φ (coveringOperatorRiesz hσ Φ₂ A ψ) := fun Φ₁ ↦ by
    rw [coveringOperatorForm_def, coveringResolutionForm_def]
    congr 1
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p₁ _ ↦ ?_
    rw [inner_coveringOperatorRiesz, coveringResolutionForm_adjoint_left]
  rw [← inner_coveringOperatorRiesz hσ Φ₂ A ψ φ]
  exact (tendsto_coveringResolutionForm hσ φ _).congr fun Φ₁ ↦ (hcongr Φ₁).symm

/-- **Operator Decomposition Law (`eq36`, second iterated limit)**:
as `Φ₂ → ∞`, the `Φ₁`-limit `coveringResolutionForm σ Φ₂ (A.adjoint φ) ψ` converges to
`⟪φ, A ψ⟫_ℂ`. -/
theorem tendsto_coveringOperatorForm_iterated_snd {σ : ℝ} (hσ : 0 < σ)
    (A : SymFock ℂ →L[ℂ] SymFock ℂ) (φ ψ : SymFock ℂ) :
    Tendsto (fun Φ₂ : ℝ ↦ coveringResolutionForm σ Φ₂ (A.adjoint φ) ψ) atTop
      (𝓝 ⟪φ, A ψ⟫_ℂ) := by
  rw [← A.adjoint_inner_left]
  exact tendsto_coveringResolutionForm hσ (A.adjoint φ) ψ

/-- **Operator Decomposition Law (`eq36`, joint product limit)** for all bounded
`A : SymFock ℂ →L[ℂ] SymFock ℂ` and all `φ, ψ : SymFock ℂ`. -/
theorem tendsto_coveringOperatorForm_prod {σ : ℝ} (hσ : 0 < σ)
    (A : SymFock ℂ →L[ℂ] SymFock ℂ) (φ ψ : SymFock ℂ) :
    Tendsto (fun p : ℝ × ℝ ↦ coveringOperatorForm σ p.1 p.2 A φ ψ)
      (atTop ×ˢ atTop) (𝓝 ⟪φ, A ψ⟫_ℂ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := 2 * ‖A‖ * ‖ψ‖ + 1
  have hC : 0 < C := by positivity
  let δ : ℝ := ε / (9 * C)
  have hδ : 0 < δ := by positivity
  have hφ_lim : Tendsto
      (fun K : ℕ ↦ ∑ n ∈ Finset.range K, ⟪numberState n, φ⟫_ℂ • numberState n)
      atTop (𝓝 φ) :=
    (hasSum_inner_numberState_smul φ).tendsto_sum_nat
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hφ_lim δ hδ
  let φ₀ : SymFock ℂ := ∑ n ∈ Finset.range K, ⟪numberState n, φ⟫_ℂ • numberState n
  have hφ₀_dist : ‖φ - φ₀‖ < δ := by
    rw [← dist_eq_norm, dist_comm]
    exact hK K le_rfl
  have hφ₀_mem : φ₀ ∈ FiniteParticleSubmodule ℂ := by
    refine Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ ?_
    rw [numberState_def, fockNumberVec_def]
    exact sectorIncl_mem_finiteParticleSubmodule n (symPow n (1 : ℂ))
  obtain ⟨M₁₀, hM₁₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_coveringVectorApprox hσ hφ₀_mem) (ε / (3 * C)) (by positivity)
  obtain ⟨M₂₀, hM₂₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_coveringOperatorForm_iterated_snd hσ A φ ψ) (ε / 3) (by positivity)
  let M₁ : ℝ := max M₁₀ (Real.pi / σ)
  let M₂ : ℝ := max M₂₀ (Real.pi / σ)
  refine Filter.eventually_prod_iff.mpr ⟨fun Φ₁ ↦ M₁ ≤ Φ₁, eventually_ge_atTop M₁,
    fun Φ₂ ↦ M₂ ≤ Φ₂, eventually_ge_atTop M₂, fun {Φ₁} hΦ₁ {Φ₂} hΦ₂ ↦ ?_⟩
  have hΦ₁_ge_M₁₀ : M₁₀ ≤ Φ₁ := (le_max_left _ _).trans hΦ₁
  have hΦ₁_ge_pi : Real.pi / σ ≤ Φ₁ := (le_max_right _ _).trans hΦ₁
  have hΦ₂_ge_M₂₀ : M₂₀ ≤ Φ₂ := (le_max_left _ _).trans hΦ₂
  have hΦ₂_ge_pi : Real.pi / σ ≤ Φ₂ := (le_max_right _ _).trans hΦ₂
  have hΦ₁_pos : 0 < Φ₁ := lt_of_lt_of_le (div_pos Real.pi_pos hσ) hΦ₁_ge_pi
  have hΦ₂_pos : 0 < Φ₂ := lt_of_lt_of_le (div_pos Real.pi_pos hσ) hΦ₂_ge_pi
  have hC₁ : 1 + Real.pi / (σ * Φ₁) ≤ 2 := by
    have : Real.pi / (σ * Φ₁) ≤ 1 := by
      rw [div_le_one (mul_pos hσ hΦ₁_pos), ← div_le_iff₀' hσ]
      exact hΦ₁_ge_pi
    linarith
  have hC₂ : 1 + Real.pi / (σ * Φ₂) ≤ 2 := by
    have : Real.pi / (σ * Φ₂) ≤ 1 := by
      rw [div_le_one (mul_pos hσ hΦ₂_pos), ← div_le_iff₀' hσ]
      exact hΦ₂_ge_pi
    linarith
  let w : SymFock ℂ := coveringOperatorRiesz hσ Φ₂ A ψ
  have hw_le : ‖w‖ ≤ C := by
    have hw := norm_coveringOperatorRiesz_le hσ hΦ₂_pos A ψ
    have hmul : (1 + Real.pi / (σ * Φ₂)) * ‖A‖ * ‖ψ‖ ≤ 2 * ‖A‖ * ‖ψ‖ := by gcongr
    dsimp only [C]
    linarith
  have hop_eq : coveringOperatorForm σ Φ₁ Φ₂ A φ ψ = coveringResolutionForm σ Φ₁ φ w := by
    rw [coveringOperatorForm_def, coveringResolutionForm_def]
    congr 1
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p₁ _ ↦ ?_
    rw [inner_coveringOperatorRiesz, coveringResolutionForm_adjoint_left]
  have hsplit :
      coveringOperatorForm σ Φ₁ Φ₂ A φ ψ - ⟪φ, A ψ⟫_ℂ =
        (coveringResolutionForm σ Φ₁ (φ - φ₀) w - ⟪φ - φ₀, w⟫_ℂ) +
          ⟪coveringVectorApprox σ Φ₁ φ₀ - φ₀, w⟫_ℂ +
          (coveringResolutionForm σ Φ₂ (A.adjoint φ) ψ - ⟪φ, A ψ⟫_ℂ) := by
    have hφ_eq : φ = (φ - φ₀) + φ₀ := (sub_add_cancel φ φ₀).symm
    have h1 : coveringResolutionForm σ Φ₁ φ w =
        coveringResolutionForm σ Φ₁ (φ - φ₀) w + coveringResolutionForm σ Φ₁ φ₀ w := by
      nth_rw 1 [hφ_eq]
      exact coveringResolutionForm_add_left hσ Φ₁ (φ - φ₀) φ₀ w
    have h2 : ⟪φ, w⟫_ℂ = ⟪φ - φ₀, w⟫_ℂ + ⟪φ₀, w⟫_ℂ := by
      nth_rw 1 [hφ_eq]
      exact inner_add_left _ _ _
    have h3 : coveringResolutionForm σ Φ₁ φ₀ w - ⟪φ₀, w⟫_ℂ =
        ⟪coveringVectorApprox σ Φ₁ φ₀ - φ₀, w⟫_ℂ := by
      rw [inner_sub_left, coveringVectorApprox_inner_eq hσ Φ₁ hφ₀_mem w]
    have h4 : ⟪φ, w⟫_ℂ = coveringResolutionForm σ Φ₂ (A.adjoint φ) ψ :=
      inner_coveringOperatorRiesz hσ Φ₂ A ψ φ
    rw [hop_eq, h1]
    calc
      coveringResolutionForm σ Φ₁ (φ - φ₀) w + coveringResolutionForm σ Φ₁ φ₀ w - ⟪φ, A ψ⟫_ℂ
        = (coveringResolutionForm σ Φ₁ (φ - φ₀) w - ⟪φ - φ₀, w⟫_ℂ) +
            (coveringResolutionForm σ Φ₁ φ₀ w - ⟪φ₀, w⟫_ℂ) +
            (⟪φ, w⟫_ℂ - ⟪φ, A ψ⟫_ℂ) := by rw [h2]; ring
      _ = _ := by rw [h3, h4]
  have ht1 : ‖coveringResolutionForm σ Φ₁ (φ - φ₀) w - ⟪φ - φ₀, w⟫_ℂ‖ < ε / 3 := by
    have hres : ‖coveringResolutionForm σ Φ₁ (φ - φ₀) w‖ ≤ 2 * ‖φ - φ₀‖ * ‖w‖ := by
      calc
        ‖coveringResolutionForm σ Φ₁ (φ - φ₀) w‖
          ≤ (1 + Real.pi / (σ * Φ₁)) * ‖φ - φ₀‖ * ‖w‖ :=
            coveringResolutionForm_norm_le hσ hΦ₁_pos _ _
        _ ≤ 2 * ‖φ - φ₀‖ * ‖w‖ := by gcongr
    have hlt : 3 * ‖φ - φ₀‖ * C < ε / 3 := by
      calc
        3 * ‖φ - φ₀‖ * C < 3 * δ * C := by gcongr
        _ = ε / 3 := by
            dsimp only [δ]
            field_simp [hC.ne']
            ring
    calc
      ‖coveringResolutionForm σ Φ₁ (φ - φ₀) w - ⟪φ - φ₀, w⟫_ℂ‖
        ≤ ‖coveringResolutionForm σ Φ₁ (φ - φ₀) w‖ + ‖⟪φ - φ₀, w⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ 2 * ‖φ - φ₀‖ * ‖w‖ + ‖φ - φ₀‖ * ‖w‖ := add_le_add hres (norm_inner_le_norm _ _)
      _ = 3 * ‖φ - φ₀‖ * ‖w‖ := by ring
      _ ≤ 3 * ‖φ - φ₀‖ * C := by gcongr
      _ < ε / 3 := hlt
  have ht2 : ‖⟪coveringVectorApprox σ Φ₁ φ₀ - φ₀, w⟫_ℂ‖ < ε / 3 := by
    have happrox : ‖coveringVectorApprox σ Φ₁ φ₀ - φ₀‖ < ε / (3 * C) := by
      rw [← dist_eq_norm]
      exact hM₁₀ Φ₁ hΦ₁_ge_M₁₀
    calc
      ‖⟪coveringVectorApprox σ Φ₁ φ₀ - φ₀, w⟫_ℂ‖
        ≤ ‖coveringVectorApprox σ Φ₁ φ₀ - φ₀‖ * ‖w‖ := norm_inner_le_norm _ _
      _ ≤ ‖coveringVectorApprox σ Φ₁ φ₀ - φ₀‖ * C := by gcongr
      _ < (ε / (3 * C)) * C := by gcongr
      _ = ε / 3 := by field_simp [hC.ne']
  have ht3 : ‖coveringResolutionForm σ Φ₂ (A.adjoint φ) ψ - ⟪φ, A ψ⟫_ℂ‖ < ε / 3 := by
    rw [← dist_eq_norm]
    exact hM₂₀ Φ₂ hΦ₂_ge_M₂₀
  rw [dist_eq_norm, hsplit]
  calc
    ‖(coveringResolutionForm σ Φ₁ (φ - φ₀) w - ⟪φ - φ₀, w⟫_ℂ) +
        ⟪coveringVectorApprox σ Φ₁ φ₀ - φ₀, w⟫_ℂ +
        (coveringResolutionForm σ Φ₂ (A.adjoint φ) ψ - ⟪φ, A ψ⟫_ℂ)‖
      ≤ ‖coveringResolutionForm σ Φ₁ (φ - φ₀) w - ⟪φ - φ₀, w⟫_ℂ‖ +
          ‖⟪coveringVectorApprox σ Φ₁ φ₀ - φ₀, w⟫_ℂ‖ +
          ‖coveringResolutionForm σ Φ₂ (A.adjoint φ) ψ - ⟪φ, A ψ⟫_ℂ‖ := by
        grw [norm_add_le, norm_add_le]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [ht1, ht2, ht3]
    _ = ε := by ring

/-- **Operator Decomposition Law (`eq36`, diagonal limit `Φ₁ = Φ₂ = Φ`)** for all bounded
`A : SymFock ℂ →L[ℂ] SymFock ℂ` and all `φ, ψ : SymFock ℂ`. -/
theorem tendsto_coveringOperatorForm_diag {σ : ℝ} (hσ : 0 < σ)
    (A : SymFock ℂ →L[ℂ] SymFock ℂ) (φ ψ : SymFock ℂ) :
    Tendsto (fun Φ : ℝ ↦ coveringOperatorForm σ Φ Φ A φ ψ) atTop (𝓝 ⟪φ, A ψ⟫_ℂ) :=
  (tendsto_coveringOperatorForm_prod hσ A φ ψ).comp (tendsto_id.prodMk tendsto_id)

end Papers.arxiv_2302_07563
