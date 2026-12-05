module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Laskin, "Stretched Coherent States",
   arXiv:2302.07563 (v1), https://arxiv.org/abs/2302.07563v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SymmetricFock.Squeezing
public import PaperLib.Analysis.SymmetricFock.WeylConjugation
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerreGenerating

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Core Definitions for Stretched Coherent States (`arXiv:2302.07563v1`)

Defines the single-mode Fock space carriers, stretched coherent states, Klauder covering-space
states and weights, photon-number probabilities, Mandel parameter, stretched displacement and
modified stretched displacement operators, and displaced/modified stretched states from Nick
Laskin, *Stretched Coherent States* (`arXiv:2302.07563v1`), Sections 2–6, together with their
basic `@[simp]` and unfolding APIs.

## Main declarations

* `Papers.arxiv_2302_07563.annihil`, `Papers.arxiv_2302_07563.create`,
  `Papers.arxiv_2302_07563.photonNumber`, `Papers.arxiv_2302_07563.numberState`,
  `Papers.arxiv_2302_07563.vacuumState`: single-mode creation, annihilation, number operator,
  and Fock number states on `SymmetricFock.SymFock ℂ`.
* `Papers.arxiv_2302_07563.stretchedCoherentState`,
  `Papers.arxiv_2302_07563.coveringParam`,
  `Papers.arxiv_2302_07563.coveringCoherentState`: stretched coherent states `|ζ⟩_σ` and
  Klauder covering-space lift `|r, φ⟩_σ`.
* `Papers.arxiv_2302_07563.photonProb`, `Papers.arxiv_2302_07563.coveringWeight`,
  `Papers.arxiv_2302_07563.timeEvolution`, `Papers.arxiv_2302_07563.meanPhotonNumber`,
  `Papers.arxiv_2302_07563.secondPhotonMoment`, `Papers.arxiv_2302_07563.mandelParam`:
  photon-number distribution, resolution-of-unity weight `W_σ`, harmonic evolution, and Mandel
  parameter `Q_σ`.
* `Papers.arxiv_2302_07563.stretchedDisplacement`,
  `Papers.arxiv_2302_07563.stretchedDisplacedNumberState`,
  `Papers.arxiv_2302_07563.modifiedStretchedDisplacement`,
  `Papers.arxiv_2302_07563.modifiedStretchedCoherentState`: stretched displacement operators and
  displaced/modified stretched states.

## Source correspondence

* Sections 2–6 of `N_Laskin_Stretched_Coherent_States_20230215.tex` (`arXiv:2302.07563v1`):
  `eq7.17`, `eq7.18`, `eq.7.18_1`, `eq8.1`, `eq8.9a`, `eq8.12`, `eq8.13`, `eq8.14`, `eq8.15`,
  `eq7.24`, `eq7.24_1`, `eq10.3a`, `eq10.7`, `eq10.8`.

## Formalization Notes

None in the definitions themselves; downstream statement discrepancies and their counterexamples
are formalized in `Papers.arxiv-2302.07563.Errata`.
-/

public section

noncomputable section

open Complex PaperLib.SymmetricFock SymmetricFock
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2302_07563

/-! ### 1. Single-Mode Fock Space Operators and Number Basis -/

/-- Single-mode photon annihilation operator `a = annihilOp 1` on `SymFock ℂ`. -/
def annihil : SymFock ℂ →ₗ.[ℂ] SymFock ℂ := annihilOp (1 : ℂ)

/-- Unfolding lemma for `annihil`. -/
theorem annihil_def : annihil = annihilOp (1 : ℂ) := by rfl

/-- Single-mode photon creation operator `a† = createOp 1` on `SymFock ℂ`. -/
def create : SymFock ℂ →ₗ.[ℂ] SymFock ℂ := createOp (1 : ℂ)

/-- Unfolding lemma for `create`. -/
theorem create_def : create = createOp (1 : ℂ) := by rfl

/-- Photon number operator `n̂ = a† a = numberOp` on `SymFock ℂ`. -/
def photonNumber : SymFock ℂ →ₗ.[ℂ] SymFock ℂ := numberOp

/-- Unfolding lemma for `photonNumber`. -/
theorem photonNumber_def : photonNumber = numberOp := by rfl

/-- Normalized `n`-photon number state `|n⟩` in `SymFock ℂ`. -/
def numberState (n : ℕ) : SymFock ℂ := fockNumberVec n

/-- Unfolding lemma for `numberState`. -/
theorem numberState_def (n : ℕ) : numberState n = fockNumberVec n := by rfl

/-- Vacuum state `|0⟩` in `SymFock ℂ`. -/
def vacuumState : SymFock ℂ := vacuum

/-- Unfolding lemma for `vacuumState`. -/
theorem vacuumState_def : vacuumState = (vacuum : SymFock ℂ) := by rfl

@[simp]
theorem numberState_zero : numberState 0 = vacuumState := by
  rw [numberState_def, vacuumState_def, fockNumberVec_zero]

@[simp]
theorem norm_numberState (n : ℕ) : ‖numberState n‖ = 1 := by
  rw [numberState_def, norm_fockNumberVec]

@[simp]
theorem inner_numberState (m n : ℕ) :
    ⟪numberState m, numberState n⟫_ℂ = if m = n then 1 else 0 := by
  rw [numberState_def, numberState_def, inner_fockNumberVec]

theorem numberState_mem_numberOp_domain (n : ℕ) :
    numberState n ∈ (numberOp (H := ℂ)).domain := by
  rw [numberState_def]
  exact fockNumberVec_mem_numberOp_domain n

theorem numberState_mem_numberOpSqrt_domain (n : ℕ) :
    numberState n ∈ (numberOpSqrt (H := ℂ)).domain := by
  rw [numberState_def]
  exact fockNumberVec_mem_numberOpSqrt_domain n

/-! ### 2. Stretched Coherent States and Covering-Space Lift -/

/-- Stretched coherent state `|ζ⟩_σ = coherentState (ζ ^ (σ : ℂ))` (`eq7.17`). -/
def stretchedCoherentState (σ : ℝ) (ζ : ℂ) : SymFock ℂ :=
  coherentState (ζ ^ (σ : ℂ))

/-- Unfolding lemma for `stretchedCoherentState`. -/
theorem stretchedCoherentState_def (σ : ℝ) (ζ : ℂ) :
    stretchedCoherentState σ ζ = coherentState (ζ ^ (σ : ℂ)) := by
  rfl

@[simp]
theorem stretchedCoherentState_zero {σ : ℝ} (hσ : 0 < σ) :
    stretchedCoherentState σ 0 = vacuumState := by
  rw [stretchedCoherentState_def, vacuumState_def,
    Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hσ.ne'), coherentState_zero]

@[simp]
theorem stretchedCoherentState_one (ζ : ℂ) :
    stretchedCoherentState 1 ζ = coherentState ζ := by
  rw [stretchedCoherentState_def, Complex.ofReal_one, Complex.cpow_one]

@[simp]
theorem norm_stretchedCoherentState (σ : ℝ) (ζ : ℂ) :
    ‖stretchedCoherentState σ ζ‖ = 1 := by
  rw [stretchedCoherentState_def, norm_coherentState]

/-- Polar covering-space parameter `r ^ σ * exp (i * σ * φ)` avoiding the principal branch cut.
-/
def coveringParam (σ r φ : ℝ) : ℂ :=
  ((r ^ σ : ℝ) : ℂ) * Complex.exp (Complex.I * (σ * φ))

/-- Unfolding lemma for `coveringParam`. -/
theorem coveringParam_def (σ r φ : ℝ) :
    coveringParam σ r φ = ((r ^ σ : ℝ) : ℂ) * Complex.exp (Complex.I * (σ * φ)) := by
  rfl

@[simp]
theorem coveringParam_zero_rad {σ : ℝ} (hσ : 0 < σ) (φ : ℝ) :
    coveringParam σ 0 φ = 0 := by
  rw [coveringParam_def, Real.zero_rpow hσ.ne', Complex.ofReal_zero, zero_mul]

@[simp]
theorem norm_coveringParam {σ r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    ‖coveringParam σ r φ‖ = r ^ σ := by
  rw [coveringParam_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr σ),
    show Complex.I * ((σ : ℂ) * (φ : ℂ)) = (((σ * φ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- On the principal polar sector `φ ∈ (-π, π]`, `coveringParam σ r φ` equals `(r e^{i φ}) ^ σ`.
-/
theorem coveringParam_eq_cpow {σ r φ : ℝ} (hr : 0 ≤ r) (hσ : 0 < σ)
    (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) :
    coveringParam σ r φ = ((r : ℂ) * Complex.exp (Complex.I * φ)) ^ (σ : ℂ) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [coveringParam_zero_rad hσ, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hσ.ne')]
  · have harg : Complex.arg ((r : ℂ) * Complex.exp (Complex.I * φ)) = φ := by
      rw [Complex.arg_real_mul _ hr_pos,
        show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
        Complex.arg_exp_mul_I]
      exact toIocMod_eq_self Real.two_pi_pos |>.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * φ)‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
        show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hne : (r : ℂ) * Complex.exp (Complex.I * φ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
    rw [coveringParam_def, Complex.cpow_def_of_ne_zero hne, Complex.log, hnorm, harg,
      Real.rpow_def_of_pos hr_pos, Complex.ofReal_exp, Complex.ofReal_mul, ← Complex.exp_add]
    congr 1; ring

/-- Klauder covering-space stretched coherent state `|r, φ⟩_σ` (`eq8.4`). -/
def coveringCoherentState (σ r φ : ℝ) : SymFock ℂ :=
  coherentState (coveringParam σ r φ)

/-- Unfolding lemma for `coveringCoherentState`. -/
theorem coveringCoherentState_def (σ r φ : ℝ) :
    coveringCoherentState σ r φ = coherentState (coveringParam σ r φ) := by
  rfl

@[simp]
theorem norm_coveringCoherentState (σ r φ : ℝ) :
    ‖coveringCoherentState σ r φ‖ = 1 := by
  rw [coveringCoherentState_def, norm_coherentState]

theorem coveringCoherentState_eq_stretchedCoherentState {σ r φ : ℝ} (hr : 0 ≤ r) (hσ : 0 < σ)
    (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) :
    coveringCoherentState σ r φ =
      stretchedCoherentState σ ((r : ℂ) * Complex.exp (Complex.I * φ)) := by
  rw [coveringCoherentState_def, stretchedCoherentState_def, coveringParam_eq_cpow hr hσ hφ]

/-! ### 3. Photon Probabilities, Weight, Evolution, and Mandel Parameter -/

/-- Photon-number probability `P_σ(n, ζ) = |⟨n | ζ⟩_σ|²` (`eq8.1`). -/
def photonProb (σ : ℝ) (n : ℕ) (ζ : ℂ) : ℝ :=
  ‖⟪numberState n, stretchedCoherentState σ ζ⟫_ℂ‖ ^ 2

/-- Unfolding lemma for `photonProb`. -/
theorem photonProb_def (σ : ℝ) (n : ℕ) (ζ : ℂ) :
    photonProb σ n ζ = ‖⟪numberState n, stretchedCoherentState σ ζ⟫_ℂ‖ ^ 2 := by
  rfl

/-- Resolution-of-unity weight function `W_σ(x) = 2 * σ * x ^ (σ - 1)` (`eq8.9a`). -/
def coveringWeight (σ x : ℝ) : ℝ := 2 * σ * x ^ (σ - 1)

/-- Unfolding lemma for `coveringWeight`. -/
theorem coveringWeight_def (σ x : ℝ) :
    coveringWeight σ x = 2 * σ * x ^ (σ - 1) := by
  rfl

@[simp]
theorem coveringWeight_one (x : ℝ) : coveringWeight 1 x = 2 := by
  rw [coveringWeight_def, sub_self, Real.rpow_zero, mul_one, mul_one]

theorem coveringWeight_pos {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) :
    0 < coveringWeight σ x := by
  rw [coveringWeight_def]
  exact mul_pos (mul_pos two_pos hσ) (Real.rpow_pos_of_pos hx _)

/-- Harmonic oscillator time evolution `exp(-i H t / ħ) = exp(-i ω t N)` (`eq8.12`). -/
def timeEvolution (ω t : ℝ) : SymFock ℂ ≃ₗᵢ[ℂ] SymFock ℂ :=
  phaseOp (-ω * t)

/-- Unfolding lemma for `timeEvolution`. -/
theorem timeEvolution_def (ω t : ℝ) : timeEvolution ω t = phaseOp (-ω * t) := by rfl

@[simp]
theorem timeEvolution_numberState (ω t : ℝ) (n : ℕ) :
    timeEvolution ω t (numberState n) =
      (Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ)) ^ n) • numberState n := by
  rw [timeEvolution_def, numberState_def, phaseOp_fockNumberVec]
  congr 3; push_cast; ring

/-- Mean photon number `∑' n, n * P_σ(n, ζ)` (`eq8.13`). -/
def meanPhotonNumber (σ : ℝ) (ζ : ℂ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * photonProb σ n ζ

/-- Unfolding lemma for `meanPhotonNumber`. -/
theorem meanPhotonNumber_def (σ : ℝ) (ζ : ℂ) :
    meanPhotonNumber σ ζ = ∑' n : ℕ, (n : ℝ) * photonProb σ n ζ := by
  rfl

/-- Second factorial/ordinary photon moment `∑' n, n² * P_σ(n, ζ)` (`eq8.14`). -/
def secondPhotonMoment (σ : ℝ) (ζ : ℂ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ 2 * photonProb σ n ζ

/-- Unfolding lemma for `secondPhotonMoment`. -/
theorem secondPhotonMoment_def (σ : ℝ) (ζ : ℂ) :
    secondPhotonMoment σ ζ = ∑' n : ℕ, (n : ℝ) ^ 2 * photonProb σ n ζ := by
  rfl

/-- Mandel parameter `Q_σ = (⟨n̂²⟩ - ⟨n̂⟩²) / ⟨n̂⟩ - 1` (`eq8.15`). -/
def mandelParam (σ : ℝ) (ζ : ℂ) : ℝ :=
  (secondPhotonMoment σ ζ - (meanPhotonNumber σ ζ) ^ 2) / meanPhotonNumber σ ζ - 1

/-- Unfolding lemma for `mandelParam`. -/
theorem mandelParam_def (σ : ℝ) (ζ : ℂ) :
    mandelParam σ ζ =
      (secondPhotonMoment σ ζ - (meanPhotonNumber σ ζ) ^ 2) / meanPhotonNumber σ ζ - 1 := by
  rfl

/-! ### 4. Stretched Displacement and Modified Displacement Operators -/

/-- Stretched displacement operator `D_σ(ζ) = weylOp (ζ ^ (σ : ℂ))` (`eq7.24`). -/
def stretchedDisplacement (σ : ℝ) (ζ : ℂ) : SymFock ℂ ≃ₗᵢ[ℂ] SymFock ℂ :=
  weylOp (ζ ^ (σ : ℂ))

/-- Unfolding lemma for `stretchedDisplacement`. -/
theorem stretchedDisplacement_def (σ : ℝ) (ζ : ℂ) :
    stretchedDisplacement σ ζ = weylOp (ζ ^ (σ : ℂ)) := by
  rfl

@[simp]
theorem stretchedDisplacement_one (ζ : ℂ) :
    stretchedDisplacement 1 ζ = weylOp ζ := by
  rw [stretchedDisplacement_def, Complex.ofReal_one, Complex.cpow_one]

@[simp]
theorem stretchedDisplacement_zero {σ : ℝ} (hσ : 0 < σ) :
    stretchedDisplacement σ 0 = LinearIsometryEquiv.refl ℂ (SymFock ℂ) := by
  rw [stretchedDisplacement_def, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hσ.ne'), weylOp_zero]

@[simp]
theorem stretchedDisplacement_vacuum (σ : ℝ) (ζ : ℂ) :
    stretchedDisplacement σ ζ vacuumState = stretchedCoherentState σ ζ := by
  rw [stretchedDisplacement_def, vacuumState_def, stretchedCoherentState_def,
    weylOp_vacuum_eq_coherentState]

/-- Stretched displaced number state `|ζ, n⟩_σ = D_σ(ζ) |n⟩` (`eq10.3a`). -/
def stretchedDisplacedNumberState (σ : ℝ) (ζ : ℂ) (n : ℕ) : SymFock ℂ :=
  stretchedDisplacement σ ζ (numberState n)

/-- Unfolding lemma for `stretchedDisplacedNumberState`. -/
theorem stretchedDisplacedNumberState_def (σ : ℝ) (ζ : ℂ) (n : ℕ) :
    stretchedDisplacedNumberState σ ζ n = stretchedDisplacement σ ζ (numberState n) := by
  rfl

@[simp]
theorem stretchedDisplacedNumberState_zero (σ : ℝ) (ζ : ℂ) :
    stretchedDisplacedNumberState σ ζ 0 = stretchedCoherentState σ ζ := by
  rw [stretchedDisplacedNumberState_def, numberState_zero, stretchedDisplacement_vacuum]

/-- Modified stretched displacement operator `D_σ(α, ζ) = D_σ(ζ) D_σ(α) D_σ(ζ)⁺` (`eq10.7`). -/
def modifiedStretchedDisplacement (σ : ℝ) (α ζ : ℂ) : SymFock ℂ ≃ₗᵢ[ℂ] SymFock ℂ :=
  (stretchedDisplacement σ ζ).symm.trans
    ((stretchedDisplacement σ α).trans (stretchedDisplacement σ ζ))

/-- Unfolding lemma for `modifiedStretchedDisplacement`. -/
theorem modifiedStretchedDisplacement_def (σ : ℝ) (α ζ : ℂ) :
    modifiedStretchedDisplacement σ α ζ =
      (stretchedDisplacement σ ζ).symm.trans
        ((stretchedDisplacement σ α).trans (stretchedDisplacement σ ζ)) := by
  rfl

/-- Modified stretched coherent state `|α, ζ⟩_σ = D_σ(α, ζ) |ζ⟩_σ` (`eq10.8`). -/
def modifiedStretchedCoherentState (σ : ℝ) (α ζ : ℂ) : SymFock ℂ :=
  modifiedStretchedDisplacement σ α ζ (stretchedCoherentState σ ζ)

/-- Unfolding lemma for `modifiedStretchedCoherentState`. -/
theorem modifiedStretchedCoherentState_def (σ : ℝ) (α ζ : ℂ) :
    modifiedStretchedCoherentState σ α ζ =
      modifiedStretchedDisplacement σ α ζ (stretchedCoherentState σ ζ) := by
  rfl

end Papers.arxiv_2302_07563
