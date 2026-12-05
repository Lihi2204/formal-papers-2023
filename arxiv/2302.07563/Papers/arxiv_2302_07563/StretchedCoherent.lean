module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Laskin, "Stretched Coherent States",
   arXiv:2302.07563 (v1), https://arxiv.org/abs/2302.07563v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07563.Defs
public import Papers.arxiv_2302_07563.ResolutionOfUnity

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Stretched Coherent States and Fundamental Properties (`arXiv:2302.07563v1`, §§2–3)

Formalizes Sections 2 and 3 of Nick Laskin, *Stretched Coherent States* (`arXiv:2302.07563v1`),
under standard Lean axioms (with the covering-space resolution-of-unity development in
`Papers.arxiv_2302_07563.ResolutionOfUnity` and re-exported here):
* Section 2 (`eq7.17`–`eq7.22`): Fock-state expansion of `|ζ⟩_σ` and `⟨ζ|_σ`, ladder and
  number-operator actions, canonical commutation relations on `photonNumber.domain`, annihilation
  eigenstate identity `a |ζ⟩_σ = ζ^σ |ζ⟩_σ`, iterated creation representation of `|n⟩`, and the
  repaired `1 / n!` expansion of `|ζ⟩_σ` in terms of `(a†)^n |0⟩`.
* Section 3 (`eq8.1`–`eq8.15`): Poisson photon-number probabilities `P_σ(n, ζ)`, Cesàro angular
  orthogonality, radial moment identity for `coveringWeight`, Fock completeness, Klauder
  covering-space resolution of unity on all of `SymFock ℂ` (via `ResolutionOfUnity`), temporal
  stability under harmonic evolution, photon-number moments, and vanishing Mandel parameter
  `Q_σ = 0` for `ζ ≠ 0`.

## Main declarations

* `Papers.arxiv_2302_07563.hasSum_stretchedCoherentState_numberState`,
  `Papers.arxiv_2302_07563.stretchedCoherentState_eq_tsum`: Fock expansion (`eq7.17`).
* `Papers.arxiv_2302_07563.inner_stretchedCoherentState_eq_tsum`: adjoint expansion (`eq7.18`).
* `Papers.arxiv_2302_07563.annihil_stretchedCoherentState`: eigenstate identity (`eq7.20`).
* `Papers.arxiv_2302_07563.numberState_eq_iterCreate_vacuum`,
  `Papers.arxiv_2302_07563.hasSum_stretchedCoherentState_iterCreate`: `eq7.21` and repaired
  `eq7.22`.
* `Papers.arxiv_2302_07563.photonProb_eq`, `Papers.arxiv_2302_07563.tsum_photonProb_eq_one`:
  photon-number distribution (`eq8.1`–`eq8.2`).
* `Papers.arxiv_2302_07563.timeEvolution_coveringCoherentState`,
  `Papers.arxiv_2302_07563.timeEvolution_stretchedCoherentState`: temporal stability (`eq8.12`).
* `Papers.arxiv_2302_07563.meanPhotonNumber_eq`,
  `Papers.arxiv_2302_07563.secondPhotonMoment_eq`,
  `Papers.arxiv_2302_07563.mandelParam_eq_zero`: photon statistics and Mandel parameter
  (`eq8.13`–`eq8.15`).

## Source correspondence

* Section 2 (`eq7.17`–`eq7.22`) and Section 3 (`eq8.1`–`eq8.15`, with `eq8.4`–`eq8.11` in
  `ResolutionOfUnity`) of `N_Laskin_Stretched_Coherent_States_20230215.tex`
  (`arXiv:2302.07563v1`).

## Formalization Notes

* Equation `eq7.22` in the source paper omits the second `1 / √(n!)` factor coming from `eq7.21`
  and writes `1 / √(n!)` instead of `1 / n!`; `hasSum_stretchedCoherentState_iterCreate`
  formalizes the corrected `1 / n!` coefficient.
-/

public section

noncomputable section

open Complex PaperLib.SymmetricFock Set Submodule SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2302_07563

/-! ### 1. Complex-Power Identities and Operator Domain Plumbing -/

private theorem linearPMap_apply_eq {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] {T S : E →ₗ.[ℂ] F} (h : T = S) {x : E}
    (hx : x ∈ T.domain) : T ⟨x, hx⟩ = S ⟨x, h ▸ hx⟩ := by
  subst h; rfl

/-- Complex power identity `(ζ ^ (σ : ℂ)) ^ n = ζ ^ ((σ : ℂ) * n)` for real `σ`. -/
theorem cpow_natCast_mul_eq (σ : ℝ) (ζ : ℂ) (n : ℕ) :
    (ζ ^ (σ : ℂ)) ^ n = ζ ^ ((σ : ℂ) * n) := by
  cases n with
  | zero => simp
  | succ m =>
    by_cases hζ : ζ = 0
    · by_cases hσ : σ = 0
      · subst hσ; simp [hζ]
      · have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
        have hmC : (σ : ℂ) * ((m + 1 : ℕ) : ℂ) ≠ 0 :=
          mul_ne_zero hσC (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
        rw [hζ, Complex.zero_cpow hσC, zero_pow (Nat.succ_ne_zero m), Complex.zero_cpow hmC]
    · rw [Complex.cpow_def_of_ne_zero hζ, ← Complex.exp_nat_mul, Complex.cpow_def_of_ne_zero hζ]
      congr 1; ring

/-- Squared norm of a real power `ζ ^ (σ : ℂ)` equals `‖ζ‖ ^ (2 * σ)`. -/
theorem norm_cpow_ofReal_sq (σ : ℝ) (ζ : ℂ) :
    ‖ζ ^ (σ : ℂ)‖ ^ 2 = ‖ζ‖ ^ (2 * σ) := by
  by_cases hζ : ζ = 0
  · by_cases hσ : σ = 0
    · subst hσ; simp [hζ]
    · have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
      have h2σ : 2 * σ ≠ 0 := mul_ne_zero two_ne_zero hσ
      rw [hζ, Complex.zero_cpow hσC, norm_zero, zero_pow two_ne_zero, Real.zero_rpow h2σ]
  · have hnorm : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
    rw [Complex.norm_cpow_of_ne_zero hζ (σ : ℂ), Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, Real.exp_zero, div_one, ← Real.rpow_two, ← Real.rpow_mul hnorm.le]
    congr 1; ring

/-- Domain of `annihil` equals `(numberOpSqrt (H := ℂ)).domain`. -/
theorem annihil_domain : annihil.domain = (numberOpSqrt (H := ℂ)).domain := by
  rw [annihil_def, annihilOp_domain]

/-- Domain of `create` equals `(numberOpSqrt (H := ℂ)).domain`. -/
theorem create_domain : create.domain = (numberOpSqrt (H := ℂ)).domain := by
  rw [create_def, createOp_domain]

/-- Domain of `photonNumber` equals `(numberOp (H := ℂ)).domain`. -/
theorem photonNumber_domain : photonNumber.domain = (numberOp (H := ℂ)).domain := by
  rw [photonNumber_def]

/-- Inclusion `photonNumber.domain ≤ annihil.domain`. -/
theorem photonNumber_domain_le_annihil_domain : photonNumber.domain ≤ annihil.domain := by
  rw [photonNumber_domain, annihil_domain]
  exact numberOp_domain_le_numberOpSqrt_domain

/-- Inclusion `photonNumber.domain ≤ create.domain`. -/
theorem photonNumber_domain_le_create_domain : photonNumber.domain ≤ create.domain := by
  rw [photonNumber_domain, create_domain]
  exact numberOp_domain_le_numberOpSqrt_domain

/-- Every number state `numberState n` belongs to `annihil.domain`. -/
theorem numberState_mem_annihil_domain (n : ℕ) : numberState n ∈ annihil.domain :=
  annihil_domain ▸ numberState_mem_numberOpSqrt_domain n

/-- Every number state `numberState n` belongs to `create.domain`. -/
theorem numberState_mem_create_domain (n : ℕ) : numberState n ∈ create.domain :=
  create_domain ▸ numberState_mem_numberOpSqrt_domain n

/-- Every number state `numberState n` belongs to `photonNumber.domain`. -/
theorem numberState_mem_photonNumber_domain (n : ℕ) : numberState n ∈ photonNumber.domain :=
  photonNumber_domain ▸ numberState_mem_numberOp_domain n

/-- Every finite-particle vector belongs to `photonNumber.domain`. -/
theorem finiteParticleSubmodule_le_photonNumber_domain :
    FiniteParticleSubmodule ℂ ≤ photonNumber.domain := by
  intro Ψ hΨ
  rw [photonNumber_domain, mem_numberOp_domain_iff]
  rw [mem_finiteParticleSubmodule_iff] at hΨ
  refine summable_of_ne_finset_zero (s := hΨ.toFinset) fun n hn ↦ ?_
  have h0 : Ψ n = 0 := by
    by_contra hne
    exact hn (hΨ.mem_toFinset.mpr hne)
  rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero]

/-- Every finite-particle vector belongs to `annihil.domain`. -/
theorem finiteParticleSubmodule_le_annihil_domain :
    FiniteParticleSubmodule ℂ ≤ annihil.domain :=
  finiteParticleSubmodule_le_photonNumber_domain.trans photonNumber_domain_le_annihil_domain

/-- Every finite-particle vector belongs to `create.domain`. -/
theorem finiteParticleSubmodule_le_create_domain :
    FiniteParticleSubmodule ℂ ≤ create.domain :=
  finiteParticleSubmodule_le_photonNumber_domain.trans photonNumber_domain_le_create_domain

/-- The vacuum state `vacuumState` belongs to `FiniteParticleSubmodule ℂ`. -/
theorem vacuumState_mem_finiteParticleSubmodule :
    vacuumState ∈ FiniteParticleSubmodule ℂ := by
  rw [← numberState_zero, numberState_def, fockNumberVec_def]
  exact sectorIncl_mem_finiteParticleSubmodule 0 (symPow 0 (1 : ℂ))

/-- `annihil` maps `photonNumber.domain` into `create.domain`. -/
theorem annihil_mem_create_domain {Ψ : SymFock ℂ} (hΨ : Ψ ∈ photonNumber.domain) :
    annihil ⟨Ψ, photonNumber_domain_le_annihil_domain hΨ⟩ ∈ create.domain := by
  rw [create_domain, linearPMap_apply_eq annihil_def]
  exact annihilOp_mem_numberOpSqrt_domain (1 : ℂ) (photonNumber_domain ▸ hΨ)

/-- `create` maps `photonNumber.domain` into `annihil.domain`. -/
theorem create_mem_annihil_domain {Ψ : SymFock ℂ} (hΨ : Ψ ∈ photonNumber.domain) :
    create ⟨Ψ, photonNumber_domain_le_create_domain hΨ⟩ ∈ annihil.domain := by
  rw [annihil_domain, linearPMap_apply_eq create_def]
  exact createOp_mem_numberOpSqrt_domain (1 : ℂ) (photonNumber_domain ▸ hΨ)

/-- `annihil` maps `photonNumber.domain` into `annihil.domain`. -/
theorem annihil_mem_annihil_domain {Ψ : SymFock ℂ} (hΨ : Ψ ∈ photonNumber.domain) :
    annihil ⟨Ψ, photonNumber_domain_le_annihil_domain hΨ⟩ ∈ annihil.domain :=
  (congrArg (annihil ⟨Ψ, photonNumber_domain_le_annihil_domain hΨ⟩ ∈ ·)
    (annihil_domain.trans create_domain.symm)).mpr (annihil_mem_create_domain hΨ)

/-- `create` maps `photonNumber.domain` into `create.domain`. -/
theorem create_mem_create_domain {Ψ : SymFock ℂ} (hΨ : Ψ ∈ photonNumber.domain) :
    create ⟨Ψ, photonNumber_domain_le_create_domain hΨ⟩ ∈ create.domain :=
  (congrArg (create ⟨Ψ, photonNumber_domain_le_create_domain hΨ⟩ ∈ ·)
    (create_domain.trans annihil_domain.symm)).mpr (create_mem_annihil_domain hΨ)

/-! ### 2. Section 2: Stretched Coherent States and Ladder Identities (`eq7.17`–`eq7.22`) -/

private theorem inner_fockNumberVec_expVec (n : ℕ) (z : ℂ) :
    ⟪fockNumberVec n, expVec z⟫_ℂ = z ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) := by
  rw [fockNumberVec_def, inner_sectorIncl_left, expVec_apply, inner_smul_right, inner_symPow]
  simp only [RCLike.inner_apply, map_one, mul_one, Complex.ofReal_inv]
  ring

/-- Inner product `⟨n | ζ⟩_σ` (`eq7.17` component formula). -/
theorem inner_numberState_stretchedCoherentState (σ : ℝ) (ζ : ℂ) (n : ℕ) :
    ⟪numberState n, stretchedCoherentState σ ζ⟫_ℂ =
      Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
        (ζ ^ ((σ : ℂ) * n) / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) := by
  rw [numberState_def, stretchedCoherentState_def, coherentState_def, inner_smul_right,
    inner_fockNumberVec_expVec, norm_cpow_ofReal_sq, cpow_natCast_mul_eq]

/-- Inner product `⟨ζ|_σ |n⟩` (`eq7.18` component formula). -/
theorem inner_stretchedCoherentState_numberState (σ : ℝ) (ζ : ℂ) (n : ℕ) :
    ⟪stretchedCoherentState σ ζ, numberState n⟫_ℂ =
      Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
        ((conj (ζ ^ (σ : ℂ))) ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) := by
  rw [← inner_conj_symm, inner_numberState_stretchedCoherentState, ← cpow_natCast_mul_eq,
    map_mul, map_div₀, ← Complex.exp_conj]
  simp only [map_div₀, map_neg, Complex.conj_ofReal, map_ofNat, map_pow]

/-- Series convergence for `|ζ⟩_σ` in the Fock number basis (`eq7.17`). -/
theorem hasSum_stretchedCoherentState_numberState (σ : ℝ) (ζ : ℂ) :
    HasSum
      (fun n : ℕ ↦
        (Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
          (ζ ^ ((σ : ℂ) * n) / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ))) • numberState n)
      (stretchedCoherentState σ ζ) := by
  have hs := hasSum_fockNumberVec (stretchedCoherentState σ ζ)
  refine hs.congr_fun fun n ↦ ?_
  rw [← numberState_def, inner_numberState_stretchedCoherentState]

/-- Fock-state expansion of `|ζ⟩_σ` (`eq7.17`). -/
theorem stretchedCoherentState_eq_tsum (σ : ℝ) (ζ : ℂ) :
    stretchedCoherentState σ ζ =
      Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) •
        ∑' n : ℕ, (ζ ^ ((σ : ℂ) * n) / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) •
          numberState n := by
  have hs : HasSum
      (fun n : ℕ ↦
        (ζ ^ ((σ : ℂ) * n) / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) • numberState n)
      (expVec (ζ ^ (σ : ℂ))) := by
    refine (hasSum_fockNumberVec (expVec (ζ ^ (σ : ℂ)))).congr_fun fun n ↦ ?_
    rw [numberState_def, inner_fockNumberVec_expVec, cpow_natCast_mul_eq]
  rw [stretchedCoherentState_def, coherentState_def, norm_cpow_ofReal_sq, hs.tsum_eq]

/-- Series expansion of `⟨ζ|_σ ψ⟩` in the Fock number basis (`eq7.18`). -/
theorem hasSum_inner_stretchedCoherentState (σ : ℝ) (ζ : ℂ) (ψ : SymFock ℂ) :
    HasSum
      (fun n : ℕ ↦
        Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
          ((conj (ζ ^ (σ : ℂ))) ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
          ⟪numberState n, ψ⟫_ℂ)
      ⟪stretchedCoherentState σ ζ, ψ⟫_ℂ := by
  have hs := (innerSL ℂ (stretchedCoherentState σ ζ)).hasSum (hasSum_fockNumberVec ψ)
  refine hs.congr_fun fun n ↦ ?_
  change _ = ⟪stretchedCoherentState σ ζ, ⟪fockNumberVec n, ψ⟫_ℂ • fockNumberVec n⟫_ℂ
  rw [inner_smul_right, ← numberState_def, inner_stretchedCoherentState_numberState]
  ring

/-- Adjoint expansion `⟨ζ|_σ ψ⟩ = exp(-‖ζ‖^{2σ}/2) * ∑' n, ...` (`eq7.18`). -/
theorem inner_stretchedCoherentState_eq_tsum (σ : ℝ) (ζ : ℂ) (ψ : SymFock ℂ) :
    ⟪stretchedCoherentState σ ζ, ψ⟫_ℂ =
      Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
        ∑' n : ℕ,
          ((conj (ζ ^ (σ : ℂ))) ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
            ⟪numberState n, ψ⟫_ℂ := by
  have hs0 : HasSum
      (fun n : ℕ ↦
        ((conj (ζ ^ (σ : ℂ))) ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) *
          ⟪numberState n, ψ⟫_ℂ)
      ⟪expVec (ζ ^ (σ : ℂ)), ψ⟫_ℂ := by
    have hs := (innerSL ℂ (expVec (ζ ^ (σ : ℂ)))).hasSum (hasSum_fockNumberVec ψ)
    refine hs.congr_fun fun n ↦ ?_
    change _ = ⟪expVec (ζ ^ (σ : ℂ)), ⟪fockNumberVec n, ψ⟫_ℂ • fockNumberVec n⟫_ℂ
    rw [inner_smul_right, ← inner_conj_symm (expVec _) (fockNumberVec n),
      inner_fockNumberVec_expVec, map_div₀, Complex.conj_ofReal, map_pow, ← numberState_def]
    ring
  rw [stretchedCoherentState_def, coherentState_def, inner_smul_left, ← Complex.exp_conj,
    norm_cpow_ofReal_sq]
  simp only [map_div₀, map_neg, Complex.conj_ofReal, map_ofNat]
  rw [hs0.tsum_eq]

/-- Eigenvalue equation `n̂ |n⟩ = n |n⟩` (`eq.7.18_1`). -/
theorem photonNumber_numberState (n : ℕ) :
    photonNumber ⟨numberState n, numberState_mem_photonNumber_domain n⟩ =
      (n : ℂ) • numberState n := by
  rw [linearPMap_apply_eq photonNumber_def]
  simpa only [numberState_def] using numberOp_fockNumberVec n

/-- Factorization `a† a = n̂` on `photonNumber.domain`. -/
theorem create_annihil_eq_photonNumber {Ψ : SymFock ℂ} (hΨ : Ψ ∈ photonNumber.domain) :
    create ⟨annihil ⟨Ψ, photonNumber_domain_le_annihil_domain hΨ⟩,
      annihil_mem_create_domain hΨ⟩ = photonNumber ⟨Ψ, hΨ⟩ := by
  have h1 :
      create ⟨annihil ⟨Ψ, photonNumber_domain_le_annihil_domain hΨ⟩,
        annihil_mem_create_domain hΨ⟩ =
      createOp (1 : ℂ) ⟨annihilOp (1 : ℂ)
        ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain (photonNumber_domain ▸ hΨ)⟩,
        annihilOp_mem_numberOpSqrt_domain (1 : ℂ) (photonNumber_domain ▸ hΨ)⟩ := by
    rw [linearPMap_apply_eq create_def]
    congr 1; exact Subtype.ext (linearPMap_apply_eq annihil_def _)
  rw [h1, createOp_annihilOp_eq_numberOp (photonNumber_domain ▸ hΨ),
    linearPMap_apply_eq photonNumber_def]

/-- Annihilation of the 0-photon state `a |0⟩ = 0` (`eq7.18a`). -/
theorem annihil_numberState_zero :
    annihil ⟨numberState 0, numberState_mem_annihil_domain 0⟩ = 0 := by
  rw [linearPMap_apply_eq annihil_def]
  simpa only [numberState_def] using annihilOp_fockNumberVec_zero

/-- Annihilation ladder action `a |n + 1⟩ = √(n + 1) |n⟩` (`eq7.18a`). -/
theorem annihil_numberState_succ (n : ℕ) :
    annihil ⟨numberState (n + 1), numberState_mem_annihil_domain (n + 1)⟩ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • numberState n := by
  rw [linearPMap_apply_eq annihil_def]
  simpa only [numberState_def] using annihilOp_fockNumberVec_succ n

/-- Creation ladder action `a† |n⟩ = √(n + 1) |n + 1⟩` (`eq7.18a`). -/
theorem create_numberState (n : ℕ) :
    create ⟨numberState n, numberState_mem_create_domain n⟩ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • numberState (n + 1) := by
  rw [linearPMap_apply_eq create_def]
  simpa only [numberState_def] using createOp_fockNumberVec n

/-- Canonical commutation relation `[a, a†] Ψ = Ψ` on `photonNumber.domain`. -/
theorem annihil_create_comm_photonNumber {Ψ : SymFock ℂ} (hΨ : Ψ ∈ photonNumber.domain) :
    annihil ⟨create ⟨Ψ, photonNumber_domain_le_create_domain hΨ⟩, create_mem_annihil_domain hΨ⟩ -
      create ⟨annihil ⟨Ψ, photonNumber_domain_le_annihil_domain hΨ⟩,
        annihil_mem_create_domain hΨ⟩ = Ψ := by
  have h1 :
      annihil ⟨create ⟨Ψ, photonNumber_domain_le_create_domain hΨ⟩,
        create_mem_annihil_domain hΨ⟩ =
      annihilOp (1 : ℂ) ⟨createOp (1 : ℂ)
        ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain (photonNumber_domain ▸ hΨ)⟩,
        createOp_mem_numberOpSqrt_domain (1 : ℂ) (photonNumber_domain ▸ hΨ)⟩ := by
    rw [linearPMap_apply_eq annihil_def]
    congr 1; exact Subtype.ext (linearPMap_apply_eq create_def _)
  have h2 :
      create ⟨annihil ⟨Ψ, photonNumber_domain_le_annihil_domain hΨ⟩,
        annihil_mem_create_domain hΨ⟩ =
      createOp (1 : ℂ) ⟨annihilOp (1 : ℂ)
        ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain (photonNumber_domain ▸ hΨ)⟩,
        annihilOp_mem_numberOpSqrt_domain (1 : ℂ) (photonNumber_domain ▸ hΨ)⟩ := by
    rw [linearPMap_apply_eq create_def]
    congr 1; exact Subtype.ext (linearPMap_apply_eq annihil_def _)
  rw [h1, h2, annihilOp_createOp_sub_createOp_annihilOp (1 : ℂ) (1 : ℂ)
    (photonNumber_domain ▸ hΨ)]
  simp

/-- Self-commutator `[a, a] Ψ = 0` on `photonNumber.domain`. -/
theorem annihil_comm_photonNumber {Ψ : SymFock ℂ} (hΨ : Ψ ∈ photonNumber.domain) :
    annihil ⟨annihil ⟨Ψ, photonNumber_domain_le_annihil_domain hΨ⟩,
      annihil_mem_annihil_domain hΨ⟩ -
      annihil ⟨annihil ⟨Ψ, photonNumber_domain_le_annihil_domain hΨ⟩,
        annihil_mem_annihil_domain hΨ⟩ = 0 :=
  sub_self _

/-- Self-commutator `[a†, a†] Ψ = 0` on `photonNumber.domain`. -/
theorem create_comm_photonNumber {Ψ : SymFock ℂ} (hΨ : Ψ ∈ photonNumber.domain) :
    create ⟨create ⟨Ψ, photonNumber_domain_le_create_domain hΨ⟩, create_mem_create_domain hΨ⟩ -
      create ⟨create ⟨Ψ, photonNumber_domain_le_create_domain hΨ⟩,
        create_mem_create_domain hΨ⟩ = 0 :=
  sub_self _

/-- Every stretched coherent state belongs to `photonNumber.domain`. -/
theorem stretchedCoherentState_mem_photonNumber_domain (σ : ℝ) (ζ : ℂ) :
    stretchedCoherentState σ ζ ∈ photonNumber.domain := by
  rw [photonNumber_domain, stretchedCoherentState_def, coherentState_def]
  exact Submodule.smul_mem _ _ (expVec_mem_numberOp_domain _)

/-- Every stretched coherent state belongs to `annihil.domain`. -/
theorem stretchedCoherentState_mem_annihil_domain (σ : ℝ) (ζ : ℂ) :
    stretchedCoherentState σ ζ ∈ annihil.domain :=
  photonNumber_domain_le_annihil_domain (stretchedCoherentState_mem_photonNumber_domain σ ζ)

/-- Every stretched coherent state belongs to `create.domain`. -/
theorem stretchedCoherentState_mem_create_domain (σ : ℝ) (ζ : ℂ) :
    stretchedCoherentState σ ζ ∈ create.domain :=
  photonNumber_domain_le_create_domain (stretchedCoherentState_mem_photonNumber_domain σ ζ)

/-- Stretched coherent states are exact eigenstates of `annihil` (`eq7.20`, `eq.7.20a`). -/
theorem annihil_stretchedCoherentState (σ : ℝ) (ζ : ℂ) :
    annihil ⟨stretchedCoherentState σ ζ, stretchedCoherentState_mem_annihil_domain σ ζ⟩ =
      (ζ ^ (σ : ℂ)) • stretchedCoherentState σ ζ := by
  let c : ℂ := Complex.exp (-((‖ζ ^ (σ : ℂ)‖ ^ 2 : ℝ) : ℂ) / 2)
  have hmem : expVec (ζ ^ (σ : ℂ)) ∈ (annihilOp (1 : ℂ)).domain :=
    (annihilOp_domain (1 : ℂ)).symm ▸ expVec_mem_numberOpSqrt_domain _
  have h1 :
      (⟨stretchedCoherentState σ ζ, annihil_def ▸
        stretchedCoherentState_mem_annihil_domain σ ζ⟩ : (annihilOp (1 : ℂ)).domain) =
      c • ⟨expVec (ζ ^ (σ : ℂ)), hmem⟩ := by
    apply Subtype.ext
    dsimp only
    rw [stretchedCoherentState_def, coherentState_def]
    rfl
  rw [linearPMap_apply_eq annihil_def, h1, LinearPMap.map_smul, annihilOp_expVec]
  simp only [RCLike.inner_apply, map_one, mul_one]
  rw [stretchedCoherentState_def, coherentState_def, smul_smul, mul_comm, ← smul_smul]

/-- Intermediate shifted-series expansion of `a |ζ⟩_σ` (`eq7.20`). -/
theorem hasSum_annihil_stretchedCoherentState (σ : ℝ) (ζ : ℂ) :
    HasSum
      (fun n : ℕ ↦
        (Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
          (ζ ^ ((σ : ℂ) * ((n + 1 : ℕ) : ℂ)) / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ))) •
          numberState n)
      (annihil ⟨stretchedCoherentState σ ζ, stretchedCoherentState_mem_annihil_domain σ ζ⟩) := by
  rw [annihil_stretchedCoherentState]
  have hs := (hasSum_stretchedCoherentState_numberState σ ζ).const_smul (ζ ^ (σ : ℂ))
  refine hs.congr_fun fun n ↦ ?_
  rw [smul_smul]; congr 1
  rw [← cpow_natCast_mul_eq, ← cpow_natCast_mul_eq, pow_succ']
  ring

/-- Expectation value `⟨ζ|_σ a |ζ⟩_σ = ζ ^ σ` (Section 2, L191–195). -/
theorem inner_stretchedCoherentState_annihil (σ : ℝ) (ζ : ℂ) :
    ⟪stretchedCoherentState σ ζ,
      annihil ⟨stretchedCoherentState σ ζ,
        stretchedCoherentState_mem_annihil_domain σ ζ⟩⟫_ℂ = ζ ^ (σ : ℂ) := by
  rw [annihil_stretchedCoherentState, inner_smul_right, inner_self_eq_norm_sq_to_K,
    norm_stretchedCoherentState]
  simp

/-- Expectation value `⟨ζ|_σ a† |ζ⟩_σ = conj (ζ ^ σ)` (Section 2, L191–195). -/
theorem inner_stretchedCoherentState_create (σ : ℝ) (ζ : ℂ) :
    ⟪stretchedCoherentState σ ζ,
      create ⟨stretchedCoherentState σ ζ,
        stretchedCoherentState_mem_create_domain σ ζ⟩⟫_ℂ = conj (ζ ^ (σ : ℂ)) := by
  have h1 :
      ⟪stretchedCoherentState σ ζ,
        create ⟨stretchedCoherentState σ ζ, stretchedCoherentState_mem_create_domain σ ζ⟩⟫_ℂ =
      ⟪annihil ⟨stretchedCoherentState σ ζ, stretchedCoherentState_mem_annihil_domain σ ζ⟩,
        stretchedCoherentState σ ζ⟫_ℂ := by
    rw [linearPMap_apply_eq create_def, linearPMap_apply_eq annihil_def]
    exact (inner_annihilOp_eq_inner_createOp (1 : ℂ)
      ⟨stretchedCoherentState σ ζ,
        annihil_domain ▸ stretchedCoherentState_mem_annihil_domain σ ζ⟩
      ⟨stretchedCoherentState σ ζ,
        create_domain ▸ stretchedCoherentState_mem_create_domain σ ζ⟩).symm
  rw [h1, ← inner_conj_symm, inner_stretchedCoherentState_annihil]

private theorem create_mem_finiteParticleSubmodule {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ FiniteParticleSubmodule ℂ) :
    create ⟨Ψ, finiteParticleSubmodule_le_create_domain hΨ⟩ ∈ FiniteParticleSubmodule ℂ := by
  rw [mem_finiteParticleSubmodule_iff] at hΨ ⊢
  refine (hΨ.image (· + 1)).subset fun m hm ↦ ?_
  cases m with
  | zero =>
    exfalso; apply hm
    rw [linearPMap_apply_eq create_def]; exact createOp_apply_zero _ _
  | succ k =>
    refine ⟨k, fun hk ↦ hm ?_, rfl⟩
    rw [linearPMap_apply_eq create_def]
    change createSector k (1 : ℂ) (Ψ k) = 0
    rw [hk, map_zero]

/-- Creation operator restricted to `FiniteParticleSubmodule ℂ`. -/
def createFinite : FiniteParticleSubmodule ℂ →ₗ[ℂ] FiniteParticleSubmodule ℂ where
  toFun Ψ := ⟨create ⟨(Ψ : SymFock ℂ), finiteParticleSubmodule_le_create_domain Ψ.2⟩,
    create_mem_finiteParticleSubmodule Ψ.2⟩
  map_add' Ψ Φ := Subtype.ext <| by
    have hsub :
        (⟨((Ψ + Φ : FiniteParticleSubmodule ℂ) : SymFock ℂ),
          finiteParticleSubmodule_le_create_domain (Ψ + Φ).2⟩ : create.domain) =
        ⟨(Ψ : SymFock ℂ), finiteParticleSubmodule_le_create_domain Ψ.2⟩ +
          ⟨(Φ : SymFock ℂ), finiteParticleSubmodule_le_create_domain Φ.2⟩ :=
      Subtype.ext rfl
    exact (congrArg create.toFun hsub).trans (map_add create.toFun _ _)
  map_smul' c Ψ := Subtype.ext <| by
    have hsub :
        (⟨((c • Ψ : FiniteParticleSubmodule ℂ) : SymFock ℂ),
          finiteParticleSubmodule_le_create_domain (c • Ψ).2⟩ : create.domain) =
        c • ⟨(Ψ : SymFock ℂ), finiteParticleSubmodule_le_create_domain Ψ.2⟩ :=
      Subtype.ext rfl
    exact (congrArg create.toFun hsub).trans (map_smul create.toFun _ _)

@[simp]
theorem coe_createFinite (Ψ : FiniteParticleSubmodule ℂ) :
    ((createFinite Ψ : FiniteParticleSubmodule ℂ) : SymFock ℂ) =
      create ⟨(Ψ : SymFock ℂ), finiteParticleSubmodule_le_create_domain Ψ.2⟩ := by
  rfl

/-- Iterated creation operator `(a†)^n` on `FiniteParticleSubmodule ℂ`. -/
def iterCreate (n : ℕ) : FiniteParticleSubmodule ℂ →ₗ[ℂ] SymFock ℂ :=
  (FiniteParticleSubmodule ℂ).subtype.comp (createFinite ^ n)

/-- Unfolding lemma for `iterCreate`. -/
theorem iterCreate_def (n : ℕ) (Ψ : FiniteParticleSubmodule ℂ) :
    iterCreate n Ψ = (((createFinite ^ n) Ψ : FiniteParticleSubmodule ℂ) : SymFock ℂ) := by
  rfl

@[simp]
theorem iterCreate_zero (Ψ : FiniteParticleSubmodule ℂ) :
    iterCreate 0 Ψ = (Ψ : SymFock ℂ) := by
  rw [iterCreate_def, pow_zero, one_apply_eq_self]

theorem iterCreate_mem_finiteParticleSubmodule (n : ℕ) (Ψ : FiniteParticleSubmodule ℂ) :
    iterCreate n Ψ ∈ FiniteParticleSubmodule ℂ :=
  ((createFinite ^ n) Ψ).2

theorem iterCreate_mem_create_domain (n : ℕ) (Ψ : FiniteParticleSubmodule ℂ) :
    iterCreate n Ψ ∈ create.domain :=
  finiteParticleSubmodule_le_create_domain (iterCreate_mem_finiteParticleSubmodule n Ψ)

@[simp]
theorem iterCreate_succ (n : ℕ) (Ψ : FiniteParticleSubmodule ℂ) :
    iterCreate (n + 1) Ψ =
      create ⟨iterCreate n Ψ, iterCreate_mem_create_domain n Ψ⟩ := by
  rw [iterCreate_def, pow_succ', mul_apply_eq_comp, coe_createFinite]; rfl

/-- The vacuum vector `vacuumState` viewed in `FiniteParticleSubmodule ℂ`. -/
def vacuumFinite : FiniteParticleSubmodule ℂ :=
  ⟨vacuumState, vacuumState_mem_finiteParticleSubmodule⟩

@[simp]
theorem coe_vacuumFinite : (vacuumFinite : SymFock ℂ) = vacuumState := by
  rfl

/-- Iterated creation representation `|n⟩ = ((√(n!))⁻¹) • (a†)^n |0⟩` (`eq7.21`). -/
theorem numberState_eq_iterCreate_vacuum (n : ℕ) :
    numberState n =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) • iterCreate n vacuumFinite := by
  have hiter : ∀ k : ℕ, iterCreate k vacuumFinite =
      ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) • numberState k := by
    intro k
    induction k with
    | zero => simp [numberState_zero]
    | succ m ih =>
      rw [iterCreate_succ]
      have hm :
          (⟨iterCreate m vacuumFinite, iterCreate_mem_create_domain m vacuumFinite⟩ :
            create.domain) =
          ((Real.sqrt (m.factorial : ℝ) : ℝ) : ℂ) •
            ⟨numberState m, numberState_mem_create_domain m⟩ :=
        Subtype.ext ih
      have hlin : create
          (((Real.sqrt (m.factorial : ℝ) : ℝ) : ℂ) •
            ⟨numberState m, numberState_mem_create_domain m⟩) =
          ((Real.sqrt (m.factorial : ℝ) : ℝ) : ℂ) •
            create ⟨numberState m, numberState_mem_create_domain m⟩ :=
        map_smul create.toFun _ _
      rw [hm, hlin, create_numberState, smul_smul, Nat.factorial_succ]
      congr 1; push_cast
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
      congr 2; ring
  rw [hiter n, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)).ne',
    Complex.ofReal_one, one_smul]

/-- Repaired `eq7.22`: `|ζ⟩_σ` expanded in terms of `(a†)^n |0⟩` with the corrected `1 / n!`
coefficient (replacing the `1 / √(n!)` typo in the source paper). -/
theorem hasSum_stretchedCoherentState_iterCreate (σ : ℝ) (ζ : ℂ) :
    HasSum
      (fun n : ℕ ↦
        (Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
          (ζ ^ (σ : ℂ)) ^ n / (n.factorial : ℂ)) • iterCreate n vacuumFinite)
      (stretchedCoherentState σ ζ) := by
  refine (hasSum_stretchedCoherentState_numberState σ ζ).congr_fun fun n ↦ ?_
  rw [numberState_eq_iterCreate_vacuum n, smul_smul, cpow_natCast_mul_eq]
  congr 1
  have hpos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  have hsq : ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) *
      ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hpos.le
  rw [← hsq, Complex.ofReal_inv]
  field_simp

/-- Repaired `eq7.22` as a `tsum` equality. -/
theorem stretchedCoherentState_eq_tsum_iterCreate (σ : ℝ) (ζ : ℂ) :
    stretchedCoherentState σ ζ =
      Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) •
        ∑' n : ℕ, ((ζ ^ (σ : ℂ)) ^ n / (n.factorial : ℂ)) • iterCreate n vacuumFinite := by
  have hs : HasSum
      (fun n : ℕ ↦ ((ζ ^ (σ : ℂ)) ^ n / (n.factorial : ℂ)) • iterCreate n vacuumFinite)
      (expVec (ζ ^ (σ : ℂ))) := by
    refine (hasSum_fockNumberVec (expVec (ζ ^ (σ : ℂ)))).congr_fun fun n ↦ ?_
    rw [inner_fockNumberVec_expVec, ← numberState_def, numberState_eq_iterCreate_vacuum n,
      smul_smul]
    congr 1
    have hpos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
    have hsq : ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) = (n.factorial : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hpos.le
    rw [← hsq, Complex.ofReal_inv]
    field_simp
  rw [stretchedCoherentState_def, coherentState_def, norm_cpow_ofReal_sq, hs.tsum_eq]

/-! ### 3. Photon Distribution, Temporal Stability, and Mandel Parameter (`eq8.1`–`eq8.15`) -/

private theorem rpow_two_mul_pow (x : ℝ) (hx : 0 ≤ x) (σ : ℝ) (n : ℕ) :
    (x ^ (2 * σ)) ^ n = x ^ (2 * σ * n) := by
  rw [← Real.rpow_natCast (x ^ (2 * σ)) n, ← Real.rpow_mul hx, mul_assoc]

private theorem norm_sq_exp_neg_half (x : ℝ) :
    ‖Complex.exp (-((x : ℝ) : ℂ) / 2)‖ ^ 2 = Real.exp (-x) := by
  rw [show -((x : ℝ) : ℂ) / 2 = ((-(x / 2) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal, ← Real.exp_nat_mul]
  congr 1; ring

/-- Photon-number probability distribution `P_σ(n, ζ)` (`eq8.1`). -/
theorem photonProb_eq (σ : ℝ) (n : ℕ) (ζ : ℂ) :
    photonProb σ n ζ =
      ‖ζ‖ ^ (2 * σ * n) / (n.factorial : ℝ) * Real.exp (-‖ζ‖ ^ (2 * σ)) := by
  rw [photonProb_def, inner_numberState_stretchedCoherentState, ← cpow_natCast_mul_eq,
    norm_mul, norm_div, norm_pow, mul_pow, div_pow, norm_sq_exp_neg_half, ← pow_mul,
    mul_comm n 2, pow_mul, norm_cpow_ofReal_sq, rpow_two_mul_pow ‖ζ‖ (norm_nonneg ζ) σ n,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

/-- Summability and normalization `∑' n, P_σ(n, ζ) = 1` (`eq8.2`). -/
theorem hasSum_photonProb (σ : ℝ) (ζ : ℂ) :
    HasSum (fun n : ℕ ↦ photonProb σ n ζ) 1 := by
  have hs :=
    (NormedSpace.expSeries_div_hasSum_exp (‖ζ‖ ^ (2 * σ))).mul_right
      (Real.exp (-‖ζ‖ ^ (2 * σ)))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [photonProb_eq, rpow_two_mul_pow ‖ζ‖ (norm_nonneg ζ) σ n]

/-- Normalization condition `∑' n, P_σ(n, ζ) = 1` (`eq8.2`). -/
theorem tsum_photonProb_eq_one (σ : ℝ) (ζ : ℂ) :
    ∑' n : ℕ, photonProb σ n ζ = 1 :=
  (hasSum_photonProb σ ζ).tsum_eq

private theorem phaseOp_coherentState (θ : ℝ) (z : ℂ) :
    phaseOp θ (coherentState z) = coherentState (Complex.exp (Complex.I * θ) * z) := by
  have hnorm : ‖Complex.exp (Complex.I * θ) * z‖ = ‖z‖ := by
    rw [norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [coherentState_def, coherentState_def, map_smul, phaseOp_def, secondQuantUnitary_expVec,
    phaseUnitEquiv_apply, hnorm]

/-- Harmonic time evolution of an ordinary coherent state. -/
theorem timeEvolution_coherentState (ω t : ℝ) (z : ℂ) :
    timeEvolution ω t (coherentState z) =
      coherentState (Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ)) * z) := by
  rw [timeEvolution_def, phaseOp_coherentState]
  congr 3; push_cast; ring

/-- Covering-space temporal stability under harmonic evolution (`eq8.12`). -/
theorem timeEvolution_coveringCoherentState {σ : ℝ} (hσ : σ ≠ 0) (ω t r φ : ℝ) :
    timeEvolution ω t (coveringCoherentState σ r φ) =
      coveringCoherentState σ r (φ - ω * t / σ) := by
  rw [coveringCoherentState_def, timeEvolution_coherentState, coveringCoherentState_def]
  congr 1
  rw [coveringParam_def, coveringParam_def]
  calc
    Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ)) *
        (((r ^ σ : ℝ) : ℂ) * Complex.exp (Complex.I * ((σ : ℂ) * (φ : ℂ))))
      = ((r ^ σ : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((σ : ℂ) * (φ : ℂ)))) := by ring
    _ = ((r ^ σ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((σ : ℂ) * ((φ - ω * t / σ : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]
      congr 2; push_cast; field_simp [hσ]; ring

/-- Principal-sector temporal stability of stretched coherent states (`eq8.12`). -/
theorem timeEvolution_stretchedCoherentState {σ : ℝ} (hσ : 0 < σ) (ω t : ℝ) {ζ : ℂ}
    (hζ : ζ = 0 ∨ Complex.arg ζ - ω * t / σ ∈ Set.Ioc (-Real.pi) Real.pi) :
    timeEvolution ω t (stretchedCoherentState σ ζ) =
      stretchedCoherentState σ (Complex.exp (-Complex.I * (ω * t / σ)) * ζ) := by
  by_cases hζ0 : ζ = 0
  · subst hζ0
    rw [mul_zero, stretchedCoherentState_zero hσ, ← numberState_zero, timeEvolution_numberState,
      pow_zero, one_smul]
  · have harg : Complex.arg ζ - ω * t / σ ∈ Set.Ioc (-Real.pi) Real.pi :=
      hζ.resolve_left hζ0
    have hζ_polar : (‖ζ‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg ζ : ℂ)) = ζ := by
      rw [mul_comm Complex.I (Complex.arg ζ : ℂ)]
      exact Complex.norm_mul_exp_arg_mul_I ζ
    have hcov1 :
        stretchedCoherentState σ ζ = coveringCoherentState σ ‖ζ‖ (Complex.arg ζ) := by
      rw [coveringCoherentState_eq_stretchedCoherentState (norm_nonneg ζ) hσ
        (Complex.arg_mem_Ioc ζ), hζ_polar]
    have hcov2 :
        coveringCoherentState σ ‖ζ‖ (Complex.arg ζ - ω * t / σ) =
        stretchedCoherentState σ (Complex.exp (-Complex.I * (ω * t / σ)) * ζ) := by
      rw [coveringCoherentState_eq_stretchedCoherentState (norm_nonneg ζ) hσ harg]
      congr 1
      calc
        ((‖ζ‖ : ℂ) * Complex.exp (Complex.I * ((Complex.arg ζ - ω * t / σ : ℝ) : ℂ)))
          = ((‖ζ‖ : ℂ) * (Complex.exp (-Complex.I * (ω * t / σ)) *
              Complex.exp (Complex.I * (Complex.arg ζ : ℂ)))) := by
            congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring
        _ = Complex.exp (-Complex.I * (ω * t / σ)) * ζ := by
            rw [← mul_assoc, mul_comm (‖ζ‖ : ℂ) _, mul_assoc, hζ_polar]
    rw [hcov1, timeEvolution_coveringCoherentState hσ.ne', hcov2]

private theorem hasSum_mul_photonProb (σ : ℝ) (ζ : ℂ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * photonProb σ n ζ) (‖ζ‖ ^ (2 * σ)) := by
  let x : ℝ := ‖ζ‖ ^ (2 * σ)
  have hs0 : HasSum (fun m : ℕ ↦ x * (x ^ m / (m.factorial : ℝ) * Real.exp (-x))) x := by
    have h := (NormedSpace.expSeries_div_hasSum_exp x).mul_right (Real.exp (-x))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    simpa only [mul_one] using h.mul_left x
  have hs1 : HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * photonProb σ (m + 1) ζ) x := by
    refine hs0.congr_fun fun m ↦ ?_
    rw [photonProb_eq, ← rpow_two_mul_pow ‖ζ‖ (norm_nonneg ζ) σ (m + 1)]
    change ((m + 1 : ℕ) : ℝ) * (x ^ (m + 1) / ((m + 1).factorial : ℝ) * Real.exp (-x)) =
      x * (x ^ m / (m.factorial : ℝ) * Real.exp (-x))
    rw [Nat.factorial_succ, pow_succ]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hm1]
  refine (hasSum_nat_add_iff' 1).mp ?_
  simpa using hs1

/-- Mean photon number `⟨n̂⟩ = ‖ζ‖ ^ (2 * σ)` (`eq8.13`). -/
theorem meanPhotonNumber_eq (σ : ℝ) (ζ : ℂ) :
    meanPhotonNumber σ ζ = ‖ζ‖ ^ (2 * σ) := by
  rw [meanPhotonNumber_def]
  exact (hasSum_mul_photonProb σ ζ).tsum_eq

private theorem inner_create_eq_annihil {x y : SymFock ℂ}
    (hx : x ∈ create.domain) (hy : y ∈ annihil.domain) :
    ⟪y, create ⟨x, hx⟩⟫_ℂ = ⟪annihil ⟨y, hy⟩, x⟫_ℂ := by
  rw [linearPMap_apply_eq create_def, linearPMap_apply_eq annihil_def]
  have hx' : x ∈ (createOp (1 : ℂ)).domain := create_def ▸ hx
  have hy' : y ∈ (annihilOp (1 : ℂ)).domain := annihil_def ▸ hy
  exact (inner_annihilOp_eq_inner_createOp (1 : ℂ)
    ⟨y, annihilOp_domain (1 : ℂ) ▸ hy'⟩ ⟨x, createOp_domain (1 : ℂ) ▸ hx'⟩).symm

/-- Operator expectation value `⟨ζ|_σ n̂ |ζ⟩_σ = ‖ζ‖ ^ (2 * σ)` (`eq8.13`). -/
theorem inner_stretchedCoherentState_photonNumber_eq (σ : ℝ) (ζ : ℂ) :
    ⟪stretchedCoherentState σ ζ,
      photonNumber ⟨stretchedCoherentState σ ζ,
        stretchedCoherentState_mem_photonNumber_domain σ ζ⟩⟫_ℂ =
      ((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) := by
  have hΨ := stretchedCoherentState_mem_photonNumber_domain σ ζ
  rw [← create_annihil_eq_photonNumber hΨ,
    inner_create_eq_annihil (annihil_mem_create_domain hΨ)
      (photonNumber_domain_le_annihil_domain hΨ),
    annihil_stretchedCoherentState, inner_smul_left, inner_smul_right,
    inner_self_eq_norm_sq_to_K, norm_stretchedCoherentState]
  simp only [Complex.coe_algebraMap, ofReal_one, one_pow, mul_one]
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_cpow_ofReal_sq]

/-- Second photon moment `∑' n, n² * P_σ(n, ζ) = ‖ζ‖ ^ (2 * σ) + ‖ζ‖ ^ (4 * σ)` (`eq8.14`). -/
theorem secondPhotonMoment_eq (σ : ℝ) (ζ : ℂ) :
    secondPhotonMoment σ ζ = ‖ζ‖ ^ (2 * σ) + ‖ζ‖ ^ (4 * σ) := by
  let x : ℝ := ‖ζ‖ ^ (2 * σ)
  have hx2 : x ^ 2 = ‖ζ‖ ^ (4 * σ) := by
    dsimp only [x]
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg ζ)]
    congr 1; ring
  have hs_sum :
      HasSum (fun m : ℕ ↦ ((m : ℝ) + 1) * photonProb σ m ζ) (x + 1) :=
    ((hasSum_mul_photonProb σ ζ).add (hasSum_photonProb σ ζ)).congr_fun fun m ↦ by ring
  have hs1 :
      HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * photonProb σ (m + 1) ζ) (x * (x + 1)) := by
    refine (hs_sum.mul_left x).congr_fun fun m ↦ ?_
    rw [photonProb_eq, photonProb_eq, ← rpow_two_mul_pow ‖ζ‖ (norm_nonneg ζ) σ m,
      ← rpow_two_mul_pow ‖ζ‖ (norm_nonneg ζ) σ (m + 1)]
    change ((m + 1 : ℕ) : ℝ) ^ 2 * (x ^ (m + 1) / ((m + 1).factorial : ℝ) * Real.exp (-x)) =
      x * (((m : ℝ) + 1) * (x ^ m / (m.factorial : ℝ) * Real.exp (-x)))
    rw [Nat.factorial_succ, pow_succ]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hm1]; ring
  have hs_full : HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * photonProb σ n ζ) (x * (x + 1)) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simpa using hs1
  rw [secondPhotonMoment_def, hs_full.tsum_eq, ← hx2]
  ring

private theorem norm_sq_stretchedCoherentState_apply (σ : ℝ) (ζ : ℂ) (n : ℕ) :
    ‖stretchedCoherentState σ ζ n‖ ^ 2 = photonProb σ n ζ := by
  rw [stretchedCoherentState_def, coherentState_def, lp.coeFn_smul, Pi.smul_apply, expVec_apply,
    smul_smul, norm_smul, norm_mul, norm_symPow, mul_pow, mul_pow, norm_sq_exp_neg_half,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), norm_cpow_ofReal_sq, ← pow_mul, mul_comm n 2, pow_mul,
    norm_cpow_ofReal_sq, rpow_two_mul_pow ‖ζ‖ (norm_nonneg ζ) σ n, photonProb_eq]
  ring

/-- `photonNumber |ζ⟩_σ` remains in `photonNumber.domain`. -/
theorem photonNumber_stretchedCoherentState_mem_photonNumber_domain (σ : ℝ) (ζ : ℂ) :
    photonNumber ⟨stretchedCoherentState σ ζ,
      stretchedCoherentState_mem_photonNumber_domain σ ζ⟩ ∈ photonNumber.domain := by
  rw [linearPMap_apply_eq photonNumber_def, photonNumber_domain, mem_numberOp_domain_iff]
  have hmem : stretchedCoherentState σ ζ ∈ fockWeightDomain (fun n : ℕ ↦ ((n : ℂ) ^ 2)) := by
    rw [stretchedCoherentState_def, coherentState_def]
    refine Submodule.smul_mem _ _ (expVec_mem_fockWeightDomain_of_exp_bound (C := 1) (R := 4)
      (fun n ↦ ?_) _)
    rw [one_mul, norm_pow, Complex.norm_natCast]
    have hn : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    calc
      (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) hn.le 2
      _ = (4 : ℝ) ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  rw [mem_fockWeightDomain_iff_summable] at hmem
  refine hmem.congr fun n ↦ ?_
  dsimp only
  rw [numberOp_apply, norm_smul, Complex.norm_natCast, norm_pow, Complex.norm_natCast, mul_pow,
    ← pow_mul]
  ring

/-- Operator square expectation `‖n̂ |ζ⟩_σ‖² = ‖ζ‖ ^ (2 * σ) + ‖ζ‖ ^ (4 * σ)` (`eq8.14`). -/
theorem norm_sq_photonNumber_stretchedCoherentState_eq (σ : ℝ) (ζ : ℂ) :
    ‖photonNumber ⟨stretchedCoherentState σ ζ,
      stretchedCoherentState_mem_photonNumber_domain σ ζ⟩‖ ^ 2 =
      ‖ζ‖ ^ (2 * σ) + ‖ζ‖ ^ (4 * σ) := by
  rw [linearPMap_apply_eq photonNumber_def]
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (numberOp ⟨stretchedCoherentState σ ζ,
      photonNumber_domain ▸ stretchedCoherentState_mem_photonNumber_domain σ ζ⟩)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
  rw [h1, ← secondPhotonMoment_eq σ ζ, secondPhotonMoment_def]
  refine tsum_congr fun n ↦ ?_
  rw [numberOp_apply, norm_smul, Complex.norm_natCast, mul_pow,
    norm_sq_stretchedCoherentState_apply]

private theorem inner_photonNumber_right_eq_left {x y : SymFock ℂ}
    (hx : x ∈ photonNumber.domain) (hy : y ∈ photonNumber.domain) :
    ⟪x, photonNumber ⟨y, hy⟩⟫_ℂ = ⟪photonNumber ⟨x, hx⟩, y⟫_ℂ := by
  rw [linearPMap_apply_eq photonNumber_def, linearPMap_apply_eq photonNumber_def]
  exact (isSelfAdjoint_numberOp.isFormalAdjoint
    ⟨x, photonNumber_domain ▸ hx⟩ ⟨y, photonNumber_domain ▸ hy⟩).symm

/-- Operator expectation value `⟨ζ|_σ n̂² |ζ⟩_σ = ‖ζ‖ ^ (2 * σ) + ‖ζ‖ ^ (4 * σ)` (`eq8.14`). -/
theorem inner_stretchedCoherentState_photonNumber_sq_eq (σ : ℝ) (ζ : ℂ) :
    ⟪stretchedCoherentState σ ζ,
      photonNumber ⟨photonNumber ⟨stretchedCoherentState σ ζ,
        stretchedCoherentState_mem_photonNumber_domain σ ζ⟩,
        photonNumber_stretchedCoherentState_mem_photonNumber_domain σ ζ⟩⟫_ℂ =
      ((‖ζ‖ ^ (2 * σ) + ‖ζ‖ ^ (4 * σ) : ℝ) : ℂ) := by
  rw [inner_photonNumber_right_eq_left
    (stretchedCoherentState_mem_photonNumber_domain σ ζ)
    (photonNumber_stretchedCoherentState_mem_photonNumber_domain σ ζ),
    inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow,
    norm_sq_photonNumber_stretchedCoherentState_eq]

/-- Vanishing Mandel parameter `Q_σ = 0` for `ζ ≠ 0` (`eq8.15`). -/
theorem mandelParam_eq_zero {σ : ℝ} {ζ : ℂ} (hζ : ζ ≠ 0) :
    mandelParam σ ζ = 0 := by
  have hpos : 0 < ‖ζ‖ ^ (2 * σ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hζ) _
  have hsq : (‖ζ‖ ^ (2 * σ)) ^ 2 = ‖ζ‖ ^ (4 * σ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg ζ)]
    congr 1; ring
  rw [mandelParam_def, meanPhotonNumber_eq, secondPhotonMoment_eq, ← hsq]
  field_simp [hpos.ne']
  ring

end Papers.arxiv_2302_07563
