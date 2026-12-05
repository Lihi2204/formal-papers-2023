module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Laskin, "Stretched Coherent States",
   arXiv:2302.07563 (v1), https://arxiv.org/abs/2302.07563v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07563.Displacement
public import Papers.arxiv_2302_07563.StretchedCoherent
public import PaperLib.Analysis.SymmetricFock.SqueezingUnitary

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Stretched Squeezing Operator and Stretched Squeezed Coherent States (`arXiv:2302.07563v1`, §§3, 5)

Formalizes Klauder criterion (i) continuity (Section 3, L225–228) and Section 5 (`eq9.1`–`eq9.6`,
`eq9.11`–`eq9.13`) of Nick Laskin, *Stretched Coherent States* (`arXiv:2302.07563v1`), under
standard Lean axioms:
* Section 3 (criterion (i), L225–228): continuity of `coveringCoherentState` on
  `Set.Ici 0 × ℝ`, continuity of `stretchedCoherentState` on `Complex.slitPlane`, and continuity
  at `0` for `0 < σ`.
* Section 5 (`eq9.1`–`eq9.13`): stretched squeezing operator `stretchedSqueezeOp`, Stone/complex
  generators (`eq9.1`), unitarity (`eq9.11`), general and polar Bogoliubov transformations
  (`eq9.12`, `eq9.13`), and domain preservation of `weylOp`, `stretchedDisplacement`, and
  `stretchedSqueezeOp` on `photonNumber.domain`.
* Section 5 (`eq9.1a`–`eq9.6`): stretched squeezed stretched coherent states (`eq9.1a`–`eq9.1e`)
  and expectation values of `a` (`eq9.4_1`, `eq9.4_2`), `a²` (repaired `eq9.5`), and `n̂` (`eq9.6`).

## Main declarations

* `Papers.arxiv_2302_07563.continuous_coveringCoherentState`,
  `Papers.arxiv_2302_07563.continuousOn_coveringCoherentState_Ioi`,
  `Papers.arxiv_2302_07563.continuousOn_stretchedCoherentState_slitPlane`,
  `Papers.arxiv_2302_07563.continuousAt_stretchedCoherentState_zero`: Klauder criterion (i).
* `Papers.arxiv_2302_07563.stretchedSqueezeOp`,
  `Papers.arxiv_2302_07563.stretchedSqueezeOp_polar`,
  `Papers.arxiv_2302_07563.hasDerivAt_stretchedSqueezeOp_line`,
  `Papers.arxiv_2302_07563.stretchedSqueezeOp_symm_create_stretchedSqueezeOp_polar`,
  `Papers.arxiv_2302_07563.stretchedSqueezeOp_symm_annihil_stretchedSqueezeOp_polar`:
  stretched squeezing unitary, generator (`eq9.1`), and Bogoliubov identities (`eq9.12`–`eq9.13`).
* `Papers.arxiv_2302_07563.stretchedSqueezedStretchedCoherentState`,
  `Papers.arxiv_2302_07563.squeezedCoherentState`,
  `Papers.arxiv_2302_07563.stretchedSqueezedCoherentState`,
  `Papers.arxiv_2302_07563.squeezedStretchedCoherentState`,
  `Papers.arxiv_2302_07563.inner_stretchedSqueezedStretchedCoherentState_annihil`,
  `Papers.arxiv_2302_07563.inner_stretchedSqueezedStretchedCoherentState_annihil_sq`,
  `Papers.arxiv_2302_07563.inner_stretchedSqueezedStretchedCoherentState_photonNumber`:
  stretched squeezed stretched coherent states (`eq9.1a`–`eq9.6`).

## Source correspondence

* Section 3 (L225–228) and Section 5 (`eq9.1a`–`eq9.6`, `eq9.11`–`eq9.13`) of
  `N_Laskin_Stretched_Coherent_States_20230215.tex` (`arXiv:2302.07563v1`).

## Formalization Notes

* Equation `eq9.5` in the source paper writes `|ζ|^{2σ} - e^{2 i υ θ} sinh(ρ^υ) cosh(ρ^υ)`
  instead of `(ζ^σ)² - e^{i υ θ} sinh(ρ^υ) cosh(ρ^υ)`. Here
  `inner_stretchedSqueezedStretchedCoherentState_annihil_sq` and its `_polar` specialization prove
  the exact expectation value.
-/

public section

noncomputable section

open Complex Filter PaperLib.SymmetricFock Set Submodule SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace Nat Topology

namespace Papers.arxiv_2302_07563

/-! ### 1. Klauder Criterion (i): Continuity of Stretched and Covering Coherent States -/

private theorem continuous_coherentState : Continuous (fun z : ℂ ↦ coherentState z) := by
  have hcoh : (fun z : ℂ ↦ coherentState z) =
      fun z : ℂ ↦ Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2) • expVec z :=
    funext coherentState_def
  rw [hcoh]
  have hscalar : Continuous (fun z : ℂ ↦ Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2)) :=
    Continuous.cexp ((Continuous.neg (Complex.continuous_ofReal.comp
      ((continuous_norm : Continuous fun z : ℂ ↦ ‖z‖).pow 2))).div_const 2)
  exact hscalar.smul (continuous_expVec (H := ℂ))

/-- Norm of `ζ ^ (σ : ℂ)` equals `‖ζ‖ ^ σ` for real `σ`. -/
theorem norm_cpow_ofReal (σ : ℝ) (ζ : ℂ) : ‖ζ ^ (σ : ℂ)‖ = ‖ζ‖ ^ σ := by
  by_cases hζ : ζ = 0
  · subst hζ
    by_cases hσ : σ = 0
    · subst hσ; simp
    · rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hσ), norm_zero, Real.zero_rpow hσ]
  · rw [Complex.norm_cpow_of_ne_zero hζ (σ : ℂ), Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, Real.exp_zero, div_one]

/-- Klauder criterion (i): `coveringCoherentState σ` is jointly continuous on `[0, ∞) × ℝ` for
`0 < σ`. -/
theorem continuous_coveringCoherentState (σ : ℝ) (hσ : 0 < σ) :
    Continuous (fun p : Set.Ici (0 : ℝ) × ℝ ↦ coveringCoherentState σ p.1 p.2) := by
  have hcov : (fun p : Set.Ici (0 : ℝ) × ℝ ↦ coveringCoherentState σ p.1 p.2) =
      fun p : Set.Ici (0 : ℝ) × ℝ ↦ coherentState (coveringParam σ p.1 p.2) :=
    funext fun p ↦ coveringCoherentState_def σ p.1 p.2
  have hpow : Continuous (fun r : ℝ ↦ r ^ σ) :=
    continuousOn_univ.mp (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hσ.le)
  have hparam : Continuous (fun p : Set.Ici (0 : ℝ) × ℝ ↦ coveringParam σ p.1 p.2) := by
    have hfun : (fun p : Set.Ici (0 : ℝ) × ℝ ↦ coveringParam σ p.1 p.2) =
        fun p : Set.Ici (0 : ℝ) × ℝ ↦
          (((p.1 : ℝ) ^ σ : ℝ) : ℂ) * Complex.exp (Complex.I * (σ * p.2)) :=
      funext fun p ↦ coveringParam_def σ p.1 p.2
    rw [hfun]
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp (hpow.comp (continuous_subtype_val.comp continuous_fst))
    · exact Continuous.cexp (continuous_const.mul (continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_snd)))
  rw [hcov]
  exact continuous_coherentState.comp hparam

/-- Continuity of `coveringCoherentState σ` on the open polar strip `(0, ∞) × ℝ`. -/
theorem continuousOn_coveringCoherentState_Ioi (σ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ coveringCoherentState σ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have hcov : (fun p : ℝ × ℝ ↦ coveringCoherentState σ p.1 p.2) =
      fun p : ℝ × ℝ ↦ coherentState (coveringParam σ p.1 p.2) :=
    funext fun p ↦ coveringCoherentState_def σ p.1 p.2
  have hparam : ContinuousOn (fun p : ℝ × ℝ ↦ coveringParam σ p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
    have hfun : (fun p : ℝ × ℝ ↦ coveringParam σ p.1 p.2) =
        fun p : ℝ × ℝ ↦ ((p.1 ^ σ : ℝ) : ℂ) * Complex.exp (Complex.I * (σ * p.2)) :=
      funext fun p ↦ coveringParam_def σ p.1 p.2
    rw [hfun]
    refine ContinuousOn.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp_continuousOn
        (continuous_fst.continuousOn.rpow_const fun p hp ↦ Or.inl (mem_Ioi.mp hp.1).ne')
    · exact ContinuousOn.cexp (continuousOn_const.mul (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn continuousOn_snd)))
  rw [hcov]
  exact continuous_coherentState.comp_continuousOn hparam

/-- Continuity of `stretchedCoherentState σ` away from the branch cut, on `Complex.slitPlane`. -/
theorem continuousOn_stretchedCoherentState_slitPlane (σ : ℝ) :
    ContinuousOn (stretchedCoherentState σ) Complex.slitPlane := by
  have hfun : stretchedCoherentState σ = fun ζ : ℂ ↦ coherentState (ζ ^ (σ : ℂ)) :=
    funext (stretchedCoherentState_def σ)
  rw [hfun]
  exact continuous_coherentState.comp_continuousOn
    (continuousOn_id.cpow_const fun _ hz ↦ hz)

/-- Continuity of `stretchedCoherentState σ` at `ζ = 0` for `0 < σ`. -/
theorem continuousAt_stretchedCoherentState_zero {σ : ℝ} (hσ : 0 < σ) :
    ContinuousAt (stretchedCoherentState σ) 0 := by
  have hfun : stretchedCoherentState σ = fun ζ : ℂ ↦ coherentState (ζ ^ (σ : ℂ)) :=
    funext (stretchedCoherentState_def σ)
  have hpow : Continuous (fun r : ℝ ↦ r ^ σ) :=
    continuousOn_univ.mp (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hσ.le)
  have hcpow : Tendsto (fun ζ : ℂ ↦ ζ ^ (σ : ℂ)) (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_cpow_ofReal]
    have ht : Tendsto (fun ζ : ℂ ↦ ‖ζ‖ ^ σ) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ ^ σ)) :=
      (hpow.comp continuous_norm).continuousAt.tendsto
    simpa only [norm_zero, Real.zero_rpow hσ.ne'] using ht
  rw [hfun, ContinuousAt, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hσ.ne')]
  exact continuous_coherentState.continuousAt.tendsto.comp hcpow

/-! ### 2. Stretched Squeezing Operator, Generators, and Bogoliubov Identities (`eq9.1`–`eq9.13`) -/

/-- Stretched squeezing unitary operator `S_υ(ξ) = squeezeOp (ξ ^ (υ : ℂ))` (`eq9.1`). -/
def stretchedSqueezeOp (υ : ℝ) (ξ : ℂ) : SymFock ℂ ≃ₗᵢ[ℂ] SymFock ℂ :=
  squeezeOp (ξ ^ (υ : ℂ))

/-- Unfolding lemma for `stretchedSqueezeOp`. -/
theorem stretchedSqueezeOp_def (υ : ℝ) (ξ : ℂ) :
    stretchedSqueezeOp υ ξ = squeezeOp (ξ ^ (υ : ℂ)) := by
  rfl

/-- At `υ = 1`, `stretchedSqueezeOp 1 ξ` reduces to the standard squeezing unitary (`eq9.1c`). -/
@[simp]
theorem stretchedSqueezeOp_one (ξ : ℂ) :
    stretchedSqueezeOp 1 ξ = squeezeOp ξ := by
  rw [stretchedSqueezeOp_def, Complex.ofReal_one, Complex.cpow_one]

/-- At `ξ = 0` (`0 < υ`), `stretchedSqueezeOp υ 0` is the identity unitary. -/
@[simp]
theorem stretchedSqueezeOp_zero {υ : ℝ} (hυ : 0 < υ) :
    stretchedSqueezeOp υ 0 = LinearIsometryEquiv.refl ℂ (SymFock ℂ) := by
  rw [stretchedSqueezeOp_def, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hυ.ne'),
    squeezeOp_zero]

/-- Adjoint/inverse of `stretchedSqueezeOp υ ξ` is `squeezeOp (-(ξ ^ (υ : ℂ)))`. -/
@[simp]
theorem stretchedSqueezeOp_symm (υ : ℝ) (ξ : ℂ) :
    (stretchedSqueezeOp υ ξ).symm = squeezeOp (-(ξ ^ (υ : ℂ))) := by
  rw [stretchedSqueezeOp_def, squeezeOp_symm]

/-- Polar expression of `stretchedSqueezeOp υ` for `ξ = ρ * exp(i θ)` (`0 ≤ ρ`, `0 < υ`,
`θ ∈ (-π, π]`). -/
theorem stretchedSqueezeOp_polar {υ ρ θ : ℝ} (hρ : 0 ≤ ρ) (hυ : 0 < υ)
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    stretchedSqueezeOp υ ((ρ : ℂ) * Complex.exp (Complex.I * θ)) =
      squeezePolarOp (ρ ^ υ) (υ * θ) := by
  rw [stretchedSqueezeOp_def, ← coveringParam_eq_cpow hρ hυ hθ, coveringParam_def,
    show Complex.I * ((υ : ℂ) * (θ : ℂ)) = Complex.I * (((υ * θ : ℝ) : ℂ)) by push_cast; ring,
    squeezeOp_polar]

theorem stretchedSqueezeOp_adjoint (υ : ℝ) (ξ : ℂ) :
    (stretchedSqueezeOp υ ξ).toContinuousLinearEquiv.toContinuousLinearMap.adjoint =
      (stretchedSqueezeOp υ ξ).symm.toContinuousLinearEquiv.toContinuousLinearMap :=
  LinearIsometryEquiv.adjoint_eq_symm (stretchedSqueezeOp υ ξ)

/-- Left unitarity `S_υ⁺(ξ) S_υ(ξ) Ψ = Ψ` (`eq9.11`). -/
theorem stretchedSqueezeOp_unitary_left (υ : ℝ) (ξ : ℂ) (Ψ : SymFock ℂ) :
    (stretchedSqueezeOp υ ξ).symm (stretchedSqueezeOp υ ξ Ψ) = Ψ :=
  (stretchedSqueezeOp υ ξ).symm_apply_apply Ψ

/-- Right unitarity `S_υ(ξ) S_υ⁺(ξ) Ψ = Ψ` (`eq9.11`). -/
theorem stretchedSqueezeOp_unitary_right (υ : ℝ) (ξ : ℂ) (Ψ : SymFock ℂ) :
    stretchedSqueezeOp υ ξ ((stretchedSqueezeOp υ ξ).symm Ψ) = Ψ :=
  (stretchedSqueezeOp υ ξ).apply_symm_apply Ψ

/-- Operator-level unitarity `S_υ⁺(ξ) S_υ(ξ) = 1` (`eq9.11`). -/
theorem stretchedSqueezeOp_adjoint_comp_self (υ : ℝ) (ξ : ℂ) :
    (stretchedSqueezeOp υ ξ).toContinuousLinearEquiv.toContinuousLinearMap.adjoint.comp
        (stretchedSqueezeOp υ ξ).toContinuousLinearEquiv.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (SymFock ℂ) := by
  refine ContinuousLinearMap.ext fun Ψ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, stretchedSqueezeOp_adjoint]
  exact stretchedSqueezeOp_unitary_left υ ξ Ψ

/-- Operator-level unitarity `S_υ(ξ) S_υ⁺(ξ) = 1` (`eq9.11`). -/
theorem stretchedSqueezeOp_self_comp_adjoint (υ : ℝ) (ξ : ℂ) :
    (stretchedSqueezeOp υ ξ).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (stretchedSqueezeOp υ ξ).toContinuousLinearEquiv.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℂ (SymFock ℂ) := by
  refine ContinuousLinearMap.ext fun Ψ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, stretchedSqueezeOp_adjoint]
  exact stretchedSqueezeOp_unitary_right υ ξ Ψ

private theorem annihilOp_eq_annihil_of_eq {x y : SymFock ℂ} (hxy : x = y)
    (hx : x ∈ (numberOpSqrt (H := ℂ)).domain) (hy : y ∈ annihil.domain) :
    annihilOp (1 : ℂ) ⟨x, hx⟩ = annihil ⟨y, hy⟩ := by
  subst hxy; exact (annihil_apply_eq hy hx).symm

private theorem createOp_eq_create_of_eq {x y : SymFock ℂ} (hxy : x = y)
    (hx : x ∈ (numberOpSqrt (H := ℂ)).domain) (hy : y ∈ create.domain) :
    createOp (1 : ℂ) ⟨x, hx⟩ = create ⟨y, hy⟩ := by
  subst hxy; exact (create_apply_eq hy hx).symm

private theorem annihilOp_annihilOp_eq {Ψ : SymFock ℂ} (hΨ : Ψ ∈ photonNumber.domain) :
    annihilOp (1 : ℂ)
        ⟨annihilOp (1 : ℂ)
            ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain (photonNumber_domain ▸ hΨ)⟩,
          annihilOp_mem_numberOpSqrt_domain (1 : ℂ) (photonNumber_domain ▸ hΨ)⟩ =
      annihil ⟨annihil ⟨Ψ, photonNumber_domain_le_annihil_domain hΨ⟩,
        annihil_mem_annihil_domain hΨ⟩ :=
  annihilOp_eq_annihil_of_eq
    (annihil_apply_eq (photonNumber_domain_le_annihil_domain hΨ)
      (numberOp_domain_le_numberOpSqrt_domain (photonNumber_domain ▸ hΨ))).symm
    (annihilOp_mem_numberOpSqrt_domain (1 : ℂ) (photonNumber_domain ▸ hΨ))
    (annihil_mem_annihil_domain hΨ)

private theorem createOp_createOp_eq {Ψ : SymFock ℂ} (hΨ : Ψ ∈ photonNumber.domain) :
    createOp (1 : ℂ)
        ⟨createOp (1 : ℂ)
            ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain (photonNumber_domain ▸ hΨ)⟩,
          createOp_mem_numberOpSqrt_domain (1 : ℂ) (photonNumber_domain ▸ hΨ)⟩ =
      create ⟨create ⟨Ψ, photonNumber_domain_le_create_domain hΨ⟩,
        create_mem_create_domain hΨ⟩ :=
  createOp_eq_create_of_eq
    (create_apply_eq (photonNumber_domain_le_create_domain hΨ)
      (numberOp_domain_le_numberOpSqrt_domain (photonNumber_domain ▸ hΨ))).symm
    (createOp_mem_numberOpSqrt_domain (1 : ℂ) (photonNumber_domain ▸ hΨ))
    (create_mem_create_domain hΨ)

/-- Differential equation along `t ↦ S(t ξ^υ) Ψ` (`eq9.1` generator). -/
theorem hasDerivAt_stretchedSqueezeOp_line (υ : ℝ) (ξ : ℂ)
    (Ψ : photonNumber.domain) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ squeezeOp ((t : ℂ) * (ξ ^ (υ : ℂ))) (Ψ : SymFock ℂ))
      (squeezeOp ((t₀ : ℂ) * (ξ ^ (υ : ℂ)))
        ((1 / 2 : ℂ) •
          (conj (ξ ^ (υ : ℂ)) •
              annihil ⟨annihil ⟨Ψ, photonNumber_domain_le_annihil_domain Ψ.2⟩,
                annihil_mem_annihil_domain Ψ.2⟩ -
            (ξ ^ (υ : ℂ)) •
              create ⟨create ⟨Ψ, photonNumber_domain_le_create_domain Ψ.2⟩,
                create_mem_create_domain Ψ.2⟩))) t₀ := by
  have hd := hasDerivAt_squeezeOp_line (ξ ^ (υ : ℂ)) ⟨Ψ, photonNumber_domain ▸ Ψ.2⟩ t₀
  rwa [annihilOp_annihilOp_eq Ψ.2, createOp_createOp_eq Ψ.2] at hd

/-- Complex generator of the stretched squeezing group (`eq9.1`). -/
theorem stretchedSqueezeGroup_complexGenerator_apply (υ : ℝ) (ξ : ℂ)
    (Ψ : photonNumber.domain) :
    (squeezeGroup (ξ ^ (υ : ℂ))).complexGenerator
        (isUnitary_squeezeGroup (ξ ^ (υ : ℂ)))
        ⟨Ψ, by rw [(squeezeGroup (ξ ^ (υ : ℂ))).complexGenerator_domain]
               exact numberOp_domain_le_squeezeGroup_complexDomain _ (photonNumber_domain ▸ Ψ.2)⟩ =
      (1 / 2 : ℂ) •
        (conj (ξ ^ (υ : ℂ)) •
            annihil ⟨annihil ⟨Ψ, photonNumber_domain_le_annihil_domain Ψ.2⟩,
              annihil_mem_annihil_domain Ψ.2⟩ -
          (ξ ^ (υ : ℂ)) •
            create ⟨create ⟨Ψ, photonNumber_domain_le_create_domain Ψ.2⟩,
              create_mem_create_domain Ψ.2⟩) := by
  have hg := squeezeGroup_complexGenerator_apply (ξ ^ (υ : ℂ)) ⟨Ψ, photonNumber_domain ▸ Ψ.2⟩
  rwa [annihilOp_annihilOp_eq Ψ.2, createOp_createOp_eq Ψ.2] at hg

/-- Stone self-adjoint generator of the stretched squeezing group (`eq9.1`). -/
theorem stretchedSqueezeGroup_stoneGenerator_apply (υ : ℝ) (ξ : ℂ)
    (Ψ : photonNumber.domain) :
    (squeezeGroup (ξ ^ (υ : ℂ))).stoneGenerator
        (isUnitary_squeezeGroup (ξ ^ (υ : ℂ)))
        ⟨Ψ, by rw [(squeezeGroup (ξ ^ (υ : ℂ))).stoneGenerator_domain]
               exact numberOp_domain_le_squeezeGroup_complexDomain _ (photonNumber_domain ▸ Ψ.2)⟩ =
      (Complex.I / 2 : ℂ) •
        ((ξ ^ (υ : ℂ)) •
            create ⟨create ⟨Ψ, photonNumber_domain_le_create_domain Ψ.2⟩,
              create_mem_create_domain Ψ.2⟩ -
          conj (ξ ^ (υ : ℂ)) •
            annihil ⟨annihil ⟨Ψ, photonNumber_domain_le_annihil_domain Ψ.2⟩,
              annihil_mem_annihil_domain Ψ.2⟩) := by
  have hg := squeezeGroup_stoneGenerator_apply (ξ ^ (υ : ℂ)) ⟨Ψ, photonNumber_domain ▸ Ψ.2⟩
  rwa [annihilOp_annihilOp_eq Ψ.2, createOp_createOp_eq Ψ.2] at hg

/-! #### Domain Invariance for `stretchedSqueezeOp` and `weylOp` -/

private def sectorEval (m : ℕ) : SymFock ℂ →L[ℂ] SymSector ℂ m :=
  LinearMap.mkContinuous
    { toFun := fun Ψ ↦ Ψ m, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun Ψ ↦ by dsimp; rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) Ψ m)

private theorem sector_eq_inner_fockNumberVec (n : ℕ) (Ψ : SymFock ℂ) :
    Ψ n = ⟪fockNumberVec n, Ψ⟫_ℂ • symPow n (1 : ℂ) := by
  have h := (hasSum_fockNumberVec Ψ).mapL (sectorEval n)
  have h1 : (∑' m : ℕ, (sectorEval n) (⟪fockNumberVec m, Ψ⟫_ℂ • fockNumberVec m)) =
      ⟪fockNumberVec n, Ψ⟫_ℂ • symPow n (1 : ℂ) := by
    rw [tsum_eq_single n]
    · change (⟪fockNumberVec n, Ψ⟫_ℂ • fockNumberVec n) n = _
      rw [lp.coeFn_smul, Pi.smul_apply, fockNumberVec_apply_same]
    · intro m hm
      change (⟪fockNumberVec m, Ψ⟫_ℂ • fockNumberVec m) n = 0
      rw [lp.coeFn_smul, Pi.smul_apply, fockNumberVec_apply_of_ne hm.symm, smul_zero]
  exact h.tsum_eq.symm.trans h1

/-- Sector norm `‖Ψ n‖` equals `‖⟪numberState n, Ψ⟫_ℂ‖`. -/
theorem norm_apply_eq_norm_inner_numberState (n : ℕ) (Ψ : SymFock ℂ) :
    ‖Ψ n‖ = ‖⟪numberState n, Ψ⟫_ℂ‖ := by
  rw [numberState_def, sector_eq_inner_fockNumberVec n Ψ, norm_smul, norm_symPow, norm_one,
    one_pow, mul_one]

private theorem norm_sq_annihilOp_apply {X : SymFock ℂ}
    (hX : X ∈ (numberOpSqrt (H := ℂ)).domain) (n : ℕ) :
    ‖annihilOp (1 : ℂ) ⟨X, hX⟩ n‖ ^ 2 = ((n + 1 : ℕ) : ℝ) * ‖X (n + 1)‖ ^ 2 := by
  have h1 : ⟪fockNumberVec n, annihilOp (1 : ℂ) ⟨X, hX⟩⟫_ℂ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * ⟪fockNumberVec (n + 1), X⟫_ℂ := by
    have hadj := inner_annihilOp_eq_inner_createOp (1 : ℂ) ⟨X, hX⟩
      ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩
    dsimp only at hadj
    calc ⟪fockNumberVec n, annihilOp (1 : ℂ) ⟨X, hX⟩⟫_ℂ
        = conj ⟪annihilOp (1 : ℂ) ⟨X, hX⟩, fockNumberVec n⟫_ℂ := (inner_conj_symm _ _).symm
      _ = conj ⟪X, createOp (1 : ℂ) ⟨fockNumberVec n,
            fockNumberVec_mem_numberOpSqrt_domain n⟩⟫_ℂ :=
          congrArg (starRingEnd ℂ) hadj
      _ = ⟪createOp (1 : ℂ) ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩, X⟫_ℂ :=
          inner_conj_symm _ _
      _ = _ := by rw [createOp_fockNumberVec, inner_smul_left, Complex.conj_ofReal]
  rw [norm_apply_eq_norm_inner_numberState n _, norm_apply_eq_norm_inner_numberState (n + 1) X,
    numberState_def, numberState_def, h1, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
  push_cast; rfl

private theorem mem_numberOp_domain_of_annihilOp_mem {X : SymFock ℂ}
    (hX : X ∈ (numberOpSqrt (H := ℂ)).domain)
    (haX : annihilOp (1 : ℂ) ⟨X, hX⟩ ∈ (numberOpSqrt (H := ℂ)).domain) :
    X ∈ (numberOp (H := ℂ)).domain := by
  rw [mem_numberOp_domain_iff, ← summable_nat_add_iff 1]
  have hs1 := (mem_numberOpSqrt_domain_iff _).mp haX
  have hs2 := (summable_nat_add_iff 1).mpr ((mem_numberOpSqrt_domain_iff _).mp hX)
  refine (hs1.add hs2).congr fun n ↦ ?_
  rw [norm_sq_annihilOp_apply hX n]
  push_cast; ring

/-- Weyl displacement `weylOp f` preserves `(numberOp (H := ℂ)).domain`. -/
theorem weylOp_mem_numberOp_domain (f : ℂ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOp (H := ℂ)).domain) :
    weylOp f Ψ ∈ (numberOp (H := ℂ)).domain := by
  have hsqrt : weylOp f Ψ ∈ (numberOpSqrt (H := ℂ)).domain :=
    weylOp_mem_numberOpSqrt_domain f (numberOp_domain_le_numberOpSqrt_domain hΨ)
  refine mem_numberOp_domain_of_annihilOp_mem hsqrt ?_
  have hbog := congrArg (weylOp f)
    (weylOp_symm_annihilOp_weylOp f (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩)
  rw [LinearIsometryEquiv.apply_symm_apply, RCLike.inner_apply, map_one, mul_one] at hbog
  rw [hbog]
  exact weylOp_mem_numberOpSqrt_domain f (Submodule.add_mem _
    (annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ)
    (Submodule.smul_mem _ _ (numberOp_domain_le_numberOpSqrt_domain hΨ)))

/-- Stretched displacement `stretchedDisplacement σ ζ` preserves `photonNumber.domain`. -/
theorem stretchedDisplacement_mem_photonNumber_domain (σ : ℝ) (ζ : ℂ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ photonNumber.domain) :
    stretchedDisplacement σ ζ Ψ ∈ photonNumber.domain := by
  rw [photonNumber_domain, stretchedDisplacement_def]
  exact weylOp_mem_numberOp_domain (ζ ^ (σ : ℂ)) (photonNumber_domain ▸ hΨ)

/-- Stretched squeezing `stretchedSqueezeOp υ ξ` preserves `(numberOpSqrt (H := ℂ)).domain`. -/
theorem stretchedSqueezeOp_mem_numberOpSqrt_domain (υ : ℝ) (ξ : ℂ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) :
    stretchedSqueezeOp υ ξ Ψ ∈ (numberOpSqrt (H := ℂ)).domain := by
  rw [stretchedSqueezeOp_def]
  exact squeezeOp_mem_numberOpSqrt_domain (ξ ^ (υ : ℂ)) hΨ

/-- Stretched squeezing `stretchedSqueezeOp υ ξ` preserves `annihil.domain`. -/
theorem stretchedSqueezeOp_mem_annihil_domain (υ : ℝ) (ξ : ℂ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ annihil.domain) :
    stretchedSqueezeOp υ ξ Ψ ∈ annihil.domain :=
  annihil_domain ▸ stretchedSqueezeOp_mem_numberOpSqrt_domain υ ξ (annihil_domain ▸ hΨ)

/-- Stretched squeezing `stretchedSqueezeOp υ ξ` preserves `create.domain`. -/
theorem stretchedSqueezeOp_mem_create_domain (υ : ℝ) (ξ : ℂ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ create.domain) :
    stretchedSqueezeOp υ ξ Ψ ∈ create.domain :=
  create_domain ▸ stretchedSqueezeOp_mem_numberOpSqrt_domain υ ξ (create_domain ▸ hΨ)

/-- Stretched squeezing `stretchedSqueezeOp υ ξ` preserves `photonNumber.domain`. -/
theorem stretchedSqueezeOp_mem_photonNumber_domain (υ : ℝ) (ξ : ℂ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ photonNumber.domain) :
    stretchedSqueezeOp υ ξ Ψ ∈ photonNumber.domain := by
  rw [photonNumber_domain, stretchedSqueezeOp_def]
  exact squeezeOp_mem_numberOp_domain (ξ ^ (υ : ℂ)) (photonNumber_domain ▸ hΨ)

/-! #### Bogoliubov Identities (`eq9.12`, `eq9.13`) -/

private theorem annihilOp_congr_eq {E F : SymFock ℂ ≃ₗᵢ[ℂ] SymFock ℂ}
    (Ψ : (numberOpSqrt (H := ℂ)).domain)
    {hE : E (Ψ : SymFock ℂ) ∈ (numberOpSqrt (H := ℂ)).domain}
    {hF : F (Ψ : SymFock ℂ) ∈ (numberOpSqrt (H := ℂ)).domain} (h : E = F) :
    E.symm (annihilOp (1 : ℂ) ⟨E Ψ, hE⟩) = F.symm (annihilOp (1 : ℂ) ⟨F Ψ, hF⟩) := by
  subst h; rfl

private theorem createOp_congr_eq {E F : SymFock ℂ ≃ₗᵢ[ℂ] SymFock ℂ}
    (Ψ : (numberOpSqrt (H := ℂ)).domain)
    {hE : E (Ψ : SymFock ℂ) ∈ (numberOpSqrt (H := ℂ)).domain}
    {hF : F (Ψ : SymFock ℂ) ∈ (numberOpSqrt (H := ℂ)).domain} (h : E = F) :
    E.symm (createOp (1 : ℂ) ⟨E Ψ, hE⟩) = F.symm (createOp (1 : ℂ) ⟨F Ψ, hF⟩) := by
  subst h; rfl

/-- General Bogoliubov transformation of `create` under `stretchedSqueezeOp υ ξ` (`eq9.12`). -/
theorem stretchedSqueezeOp_symm_create_stretchedSqueezeOp (υ : ℝ) (ξ : ℂ)
    {Ψ : SymFock ℂ} (hΨ : Ψ ∈ create.domain) :
    (stretchedSqueezeOp υ ξ).symm
        (create ⟨stretchedSqueezeOp υ ξ Ψ, stretchedSqueezeOp_mem_create_domain υ ξ hΨ⟩) =
      (Real.cosh (‖ξ‖ ^ υ) : ℂ) • create ⟨Ψ, hΨ⟩ -
        ((Real.sinh (‖ξ‖ ^ υ) : ℂ) *
          Complex.exp (-Complex.I * Complex.arg (ξ ^ (υ : ℂ)))) •
          annihil ⟨Ψ, annihil_domain ▸ (create_domain ▸ hΨ)⟩ := by
  have hΨ' : Ψ ∈ (numberOpSqrt (H := ℂ)).domain := create_domain ▸ hΨ
  have hbog := squeezeOp_symm_createOp_squeezeOp (ξ ^ (υ : ℂ)) ⟨Ψ, hΨ'⟩
  rw [norm_cpow_ofReal] at hbog
  rw [create_apply_eq (stretchedSqueezeOp_mem_create_domain υ ξ hΨ)
      (stretchedSqueezeOp_mem_numberOpSqrt_domain υ ξ hΨ'),
    create_apply_eq hΨ hΨ', annihil_apply_eq _ hΨ']
  exact (createOp_congr_eq ⟨Ψ, hΨ'⟩ (stretchedSqueezeOp_def υ ξ)).trans hbog

/-- General Bogoliubov transformation of `annihil` under `stretchedSqueezeOp υ ξ` (`eq9.13`). -/
theorem stretchedSqueezeOp_symm_annihil_stretchedSqueezeOp (υ : ℝ) (ξ : ℂ)
    {Ψ : SymFock ℂ} (hΨ : Ψ ∈ annihil.domain) :
    (stretchedSqueezeOp υ ξ).symm
        (annihil ⟨stretchedSqueezeOp υ ξ Ψ, stretchedSqueezeOp_mem_annihil_domain υ ξ hΨ⟩) =
      (Real.cosh (‖ξ‖ ^ υ) : ℂ) • annihil ⟨Ψ, hΨ⟩ -
        ((Real.sinh (‖ξ‖ ^ υ) : ℂ) *
          Complex.exp (Complex.I * Complex.arg (ξ ^ (υ : ℂ)))) •
          create ⟨Ψ, create_domain ▸ (annihil_domain ▸ hΨ)⟩ := by
  have hΨ' : Ψ ∈ (numberOpSqrt (H := ℂ)).domain := annihil_domain ▸ hΨ
  have hbog := squeezeOp_symm_annihilOp_squeezeOp (ξ ^ (υ : ℂ)) ⟨Ψ, hΨ'⟩
  rw [norm_cpow_ofReal] at hbog
  rw [annihil_apply_eq (stretchedSqueezeOp_mem_annihil_domain υ ξ hΨ)
      (stretchedSqueezeOp_mem_numberOpSqrt_domain υ ξ hΨ'),
    annihil_apply_eq hΨ hΨ', create_apply_eq _ hΨ']
  exact (annihilOp_congr_eq ⟨Ψ, hΨ'⟩ (stretchedSqueezeOp_def υ ξ)).trans hbog

/-- Polar Bogoliubov transformation of `create` under `S_υ(ρ e^{iθ})` (`eq9.12`). -/
theorem stretchedSqueezeOp_symm_create_stretchedSqueezeOp_polar {υ ρ θ : ℝ}
    (hρ : 0 ≤ ρ) (hυ : 0 < υ) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi)
    {Ψ : SymFock ℂ} (hΨ : Ψ ∈ create.domain) :
    (stretchedSqueezeOp υ ((ρ : ℂ) * Complex.exp (Complex.I * θ))).symm
        (create ⟨stretchedSqueezeOp υ ((ρ : ℂ) * Complex.exp (Complex.I * θ)) Ψ,
          stretchedSqueezeOp_mem_create_domain υ _ hΨ⟩) =
      (Real.cosh (ρ ^ υ) : ℂ) • create ⟨Ψ, hΨ⟩ -
        ((Real.sinh (ρ ^ υ) : ℂ) * Complex.exp (-Complex.I * (υ * θ))) •
          annihil ⟨Ψ, annihil_domain ▸ (create_domain ▸ hΨ)⟩ := by
  have hΨ' : Ψ ∈ (numberOpSqrt (H := ℂ)).domain := create_domain ▸ hΨ
  have hpolar :
      stretchedSqueezeOp υ ((ρ : ℂ) * Complex.exp (Complex.I * θ)) =
        squeezeOp (((ρ ^ υ : ℝ) : ℂ) * Complex.exp (Complex.I * ((υ * θ : ℝ) : ℂ))) := by
    rw [stretchedSqueezeOp_polar hρ hυ hθ, squeezeOp_polar]
  have hbog := squeezeOp_symm_createOp_squeezeOp_polar (ρ ^ υ) (υ * θ) ⟨Ψ, hΨ'⟩
  rw [create_apply_eq (stretchedSqueezeOp_mem_create_domain υ _ hΨ)
      (stretchedSqueezeOp_mem_numberOpSqrt_domain υ _ hΨ'),
    create_apply_eq hΨ hΨ', annihil_apply_eq _ hΨ', ← Complex.ofReal_mul]
  exact (createOp_congr_eq ⟨Ψ, hΨ'⟩ hpolar).trans hbog

/-- Polar Bogoliubov transformation of `annihil` under `S_υ(ρ e^{iθ})` (`eq9.13`). -/
theorem stretchedSqueezeOp_symm_annihil_stretchedSqueezeOp_polar {υ ρ θ : ℝ}
    (hρ : 0 ≤ ρ) (hυ : 0 < υ) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi)
    {Ψ : SymFock ℂ} (hΨ : Ψ ∈ annihil.domain) :
    (stretchedSqueezeOp υ ((ρ : ℂ) * Complex.exp (Complex.I * θ))).symm
        (annihil ⟨stretchedSqueezeOp υ ((ρ : ℂ) * Complex.exp (Complex.I * θ)) Ψ,
          stretchedSqueezeOp_mem_annihil_domain υ _ hΨ⟩) =
      (Real.cosh (ρ ^ υ) : ℂ) • annihil ⟨Ψ, hΨ⟩ -
        ((Real.sinh (ρ ^ υ) : ℂ) * Complex.exp (Complex.I * (υ * θ))) •
          create ⟨Ψ, create_domain ▸ (annihil_domain ▸ hΨ)⟩ := by
  have hΨ' : Ψ ∈ (numberOpSqrt (H := ℂ)).domain := annihil_domain ▸ hΨ
  have hpolar :
      stretchedSqueezeOp υ ((ρ : ℂ) * Complex.exp (Complex.I * θ)) =
        squeezeOp (((ρ ^ υ : ℝ) : ℂ) * Complex.exp (Complex.I * ((υ * θ : ℝ) : ℂ))) := by
    rw [stretchedSqueezeOp_polar hρ hυ hθ, squeezeOp_polar]
  have hbog := squeezeOp_symm_annihilOp_squeezeOp_polar (ρ ^ υ) (υ * θ) ⟨Ψ, hΨ'⟩
  rw [annihil_apply_eq (stretchedSqueezeOp_mem_annihil_domain υ _ hΨ)
      (stretchedSqueezeOp_mem_numberOpSqrt_domain υ _ hΨ'),
    annihil_apply_eq hΨ hΨ', create_apply_eq _ hΨ', ← Complex.ofReal_mul]
  exact (annihilOp_congr_eq ⟨Ψ, hΨ'⟩ hpolar).trans hbog

/-! ### 3. Stretched Squeezed Stretched Coherent States and Expectations (`eq9.1a`–`eq9.6`) -/

/-- Stretched squeezed stretched coherent state `|ζ, ξ⟩_{σ,υ} = D_σ(ζ) S_υ(ξ) |0⟩`
(`eq9.1a`). -/
def stretchedSqueezedStretchedCoherentState (σ υ : ℝ) (ζ ξ : ℂ) : SymFock ℂ :=
  stretchedDisplacement σ ζ (stretchedSqueezeOp υ ξ vacuumState)

/-- Unfolding lemma for `stretchedSqueezedStretchedCoherentState`. -/
theorem stretchedSqueezedStretchedCoherentState_def (σ υ : ℝ) (ζ ξ : ℂ) :
    stretchedSqueezedStretchedCoherentState σ υ ζ ξ =
      stretchedDisplacement σ ζ (stretchedSqueezeOp υ ξ vacuumState) := by
  rfl

/-- Standard squeezed coherent state `|ζ, ξ⟩ = D(ζ) S(ξ) |0⟩` (`eq9.1b`). -/
def squeezedCoherentState (ζ ξ : ℂ) : SymFock ℂ :=
  weylOp ζ (squeezeOp ξ vacuumState)

/-- Unfolding lemma for `squeezedCoherentState`. -/
theorem squeezedCoherentState_def (ζ ξ : ℂ) :
    squeezedCoherentState ζ ξ = weylOp ζ (squeezeOp ξ vacuumState) := by
  rfl

/-- Stretched squeezed coherent state `|ζ, ξ⟩_υ = D(ζ) S_υ(ξ) |0⟩` (`eq9.1d`). -/
def stretchedSqueezedCoherentState (υ : ℝ) (ζ ξ : ℂ) : SymFock ℂ :=
  weylOp ζ (stretchedSqueezeOp υ ξ vacuumState)

/-- Unfolding lemma for `stretchedSqueezedCoherentState`. -/
theorem stretchedSqueezedCoherentState_def (υ : ℝ) (ζ ξ : ℂ) :
    stretchedSqueezedCoherentState υ ζ ξ = weylOp ζ (stretchedSqueezeOp υ ξ vacuumState) := by
  rfl

/-- Squeezed stretched coherent state `|ζ, ξ⟩_σ = D_σ(ζ) S(ξ) |0⟩` (`eq9.1e`). -/
def squeezedStretchedCoherentState (σ : ℝ) (ζ ξ : ℂ) : SymFock ℂ :=
  stretchedDisplacement σ ζ (squeezeOp ξ vacuumState)

/-- Unfolding lemma for `squeezedStretchedCoherentState`. -/
theorem squeezedStretchedCoherentState_def (σ : ℝ) (ζ ξ : ℂ) :
    squeezedStretchedCoherentState σ ζ ξ = stretchedDisplacement σ ζ (squeezeOp ξ vacuumState) := by
  rfl

@[simp]
theorem norm_stretchedSqueezedStretchedCoherentState (σ υ : ℝ) (ζ ξ : ℂ) :
    ‖stretchedSqueezedStretchedCoherentState σ υ ζ ξ‖ = 1 := by
  rw [stretchedSqueezedStretchedCoherentState_def, norm_stretchedDisplacement,
    (stretchedSqueezeOp υ ξ).norm_map, vacuumState_def, norm_vacuum]

theorem stretchedSqueezedStretchedCoherentState_one_one (ζ ξ : ℂ) :
    stretchedSqueezedStretchedCoherentState 1 1 ζ ξ = squeezedCoherentState ζ ξ := by
  rw [stretchedSqueezedStretchedCoherentState_def, stretchedDisplacement_one,
    stretchedSqueezeOp_one, squeezedCoherentState_def]

@[simp]
theorem stretchedSqueezedStretchedCoherentState_one_left (υ : ℝ) (ζ ξ : ℂ) :
    stretchedSqueezedStretchedCoherentState 1 υ ζ ξ = stretchedSqueezedCoherentState υ ζ ξ := by
  rw [stretchedSqueezedStretchedCoherentState_def, stretchedDisplacement_one,
    stretchedSqueezedCoherentState_def]

@[simp]
theorem stretchedSqueezedStretchedCoherentState_one_right (σ : ℝ) (ζ ξ : ℂ) :
    stretchedSqueezedStretchedCoherentState σ 1 ζ ξ = squeezedStretchedCoherentState σ ζ ξ := by
  rw [stretchedSqueezedStretchedCoherentState_def, stretchedSqueezeOp_one,
    squeezedStretchedCoherentState_def]

@[simp]
theorem stretchedSqueezedStretchedCoherentState_zero_left {σ : ℝ} (hσ : 0 < σ)
    (υ : ℝ) (ξ : ℂ) :
    stretchedSqueezedStretchedCoherentState σ υ 0 ξ = stretchedSqueezeOp υ ξ vacuumState := by
  rw [stretchedSqueezedStretchedCoherentState_def, stretchedDisplacement_zero hσ]
  rfl

@[simp]
theorem stretchedSqueezedStretchedCoherentState_zero_right (σ : ℝ) {υ : ℝ} (hυ : 0 < υ)
    (ζ : ℂ) :
    stretchedSqueezedStretchedCoherentState σ υ ζ 0 = stretchedCoherentState σ ζ := by
  rw [stretchedSqueezedStretchedCoherentState_def, stretchedSqueezeOp_zero hυ]
  simp

theorem stretchedSqueezedStretchedCoherentState_mem_photonNumber_domain
    (σ υ : ℝ) (ζ ξ : ℂ) :
    stretchedSqueezedStretchedCoherentState σ υ ζ ξ ∈ photonNumber.domain :=
  stretchedDisplacement_mem_photonNumber_domain σ ζ
    (stretchedSqueezeOp_mem_photonNumber_domain υ ξ
      (numberState_zero ▸ numberState_mem_photonNumber_domain 0))

theorem stretchedSqueezedStretchedCoherentState_mem_annihil_domain
    (σ υ : ℝ) (ζ ξ : ℂ) :
    stretchedSqueezedStretchedCoherentState σ υ ζ ξ ∈ annihil.domain :=
  photonNumber_domain_le_annihil_domain
    (stretchedSqueezedStretchedCoherentState_mem_photonNumber_domain σ υ ζ ξ)

theorem stretchedSqueezedStretchedCoherentState_mem_create_domain
    (σ υ : ℝ) (ζ ξ : ℂ) :
    stretchedSqueezedStretchedCoherentState σ υ ζ ξ ∈ create.domain :=
  photonNumber_domain_le_create_domain
    (stretchedSqueezedStretchedCoherentState_mem_photonNumber_domain σ υ ζ ξ)

theorem stretchedSqueezeOp_vacuum_mem_annihil_domain (υ : ℝ) (ξ : ℂ) :
    stretchedSqueezeOp υ ξ vacuumState ∈ annihil.domain :=
  stretchedSqueezeOp_mem_annihil_domain υ ξ (numberState_zero ▸ numberState_mem_annihil_domain 0)

theorem stretchedSqueezeOp_vacuum_mem_create_domain (υ : ℝ) (ξ : ℂ) :
    stretchedSqueezeOp υ ξ vacuumState ∈ create.domain :=
  stretchedSqueezeOp_mem_create_domain υ ξ (numberState_zero ▸ numberState_mem_create_domain 0)

private theorem annihilOp_one_congr_ss {X Y : SymFock ℂ}
    (hX : X ∈ (numberOpSqrt (H := ℂ)).domain) (hY : Y ∈ (numberOpSqrt (H := ℂ)).domain)
    (h : X = Y) : annihilOp (1 : ℂ) ⟨X, hX⟩ = annihilOp (1 : ℂ) ⟨Y, hY⟩ := by subst h; rfl

private theorem createOp_one_congr_ss {X Y : SymFock ℂ}
    (hX : X ∈ (numberOpSqrt (H := ℂ)).domain) (hY : Y ∈ (numberOpSqrt (H := ℂ)).domain)
    (h : X = Y) : createOp (1 : ℂ) ⟨X, hX⟩ = createOp (1 : ℂ) ⟨Y, hY⟩ := by subst h; rfl

private theorem annihil_vacuum_eq (hv : vacuumState ∈ annihil.domain) :
    annihil ⟨vacuumState, hv⟩ = 0 := by
  rw [annihil_apply_eq hv (annihil_domain ▸ hv),
    annihilOp_one_congr_ss _ (fockNumberVec_mem_numberOpSqrt_domain 0)
      (vacuumState_def.trans fockNumberVec_zero.symm),
    annihilOp_fockNumberVec_zero]

private theorem create_vacuum_eq (hv : vacuumState ∈ create.domain) :
    create ⟨vacuumState, hv⟩ = numberState 1 := by
  rw [create_apply_eq hv (create_domain ▸ hv),
    createOp_one_congr_ss _ (fockNumberVec_mem_numberOpSqrt_domain 0)
      (vacuumState_def.trans fockNumberVec_zero.symm),
    createOp_fockNumberVec]
  simp [numberState_def]

private theorem stretchedSqueezeOp_symm_annihil_vacuum (υ : ℝ) (ξ : ℂ) :
    (stretchedSqueezeOp υ ξ).symm
        (annihil ⟨stretchedSqueezeOp υ ξ vacuumState,
          stretchedSqueezeOp_vacuum_mem_annihil_domain υ ξ⟩) =
      -((Real.sinh (‖ξ‖ ^ υ) : ℂ) * Complex.exp (Complex.I * Complex.arg (ξ ^ (υ : ℂ)))) •
        numberState 1 := by
  have hbog := stretchedSqueezeOp_symm_annihil_stretchedSqueezeOp υ ξ
    (numberState_zero ▸ numberState_mem_annihil_domain 0)
  rw [hbog, annihil_vacuum_eq, smul_zero, zero_sub, create_vacuum_eq, neg_smul]

private theorem stretchedSqueezeOp_symm_create_vacuum (υ : ℝ) (ξ : ℂ) :
    (stretchedSqueezeOp υ ξ).symm
        (create ⟨stretchedSqueezeOp υ ξ vacuumState,
          stretchedSqueezeOp_vacuum_mem_create_domain υ ξ⟩) =
      (Real.cosh (‖ξ‖ ^ υ) : ℂ) • numberState 1 := by
  have hbog := stretchedSqueezeOp_symm_create_stretchedSqueezeOp υ ξ
    (numberState_zero ▸ numberState_mem_create_domain 0)
  rw [hbog, create_vacuum_eq, annihil_vacuum_eq, smul_zero, sub_zero]

/-- Intermediate expectation identity `⟨0| S_υ⁺(ξ) (a + ζ^σ) S_υ(ξ) |0⟩` (`eq9.4_1`). -/
theorem inner_stretchedSqueezedStretchedCoherentState_annihil_intermediate
    (σ υ : ℝ) (ζ ξ : ℂ) :
    ⟪stretchedSqueezedStretchedCoherentState σ υ ζ ξ,
      annihil ⟨stretchedSqueezedStretchedCoherentState σ υ ζ ξ,
        stretchedSqueezedStretchedCoherentState_mem_annihil_domain σ υ ζ ξ⟩⟫_ℂ =
      ⟪vacuumState,
        (stretchedSqueezeOp υ ξ).symm
          (annihil ⟨stretchedSqueezeOp υ ξ vacuumState,
              stretchedSqueezeOp_vacuum_mem_annihil_domain υ ξ⟩ +
            (ζ ^ (σ : ℂ)) • stretchedSqueezeOp υ ξ vacuumState)⟫_ℂ := by
  have hΦ := stretchedSqueezeOp_vacuum_mem_annihil_domain υ ξ
  have hD : stretchedDisplacement σ ζ (stretchedSqueezeOp υ ξ vacuumState) ∈ annihil.domain :=
    stretchedSqueezedStretchedCoherentState_mem_annihil_domain σ υ ζ ξ
  have hconj := stretchedDisplacement_symm_annihil_stretchedDisplacement σ ζ (annihil_domain ▸ hΦ)
  change ⟪stretchedDisplacement σ ζ (stretchedSqueezeOp υ ξ vacuumState),
      annihil ⟨stretchedDisplacement σ ζ (stretchedSqueezeOp υ ξ vacuumState), hD⟩⟫_ℂ = _
  calc
    ⟪stretchedDisplacement σ ζ (stretchedSqueezeOp υ ξ vacuumState),
        annihil ⟨stretchedDisplacement σ ζ (stretchedSqueezeOp υ ξ vacuumState), hD⟩⟫_ℂ
      = ⟪stretchedSqueezeOp υ ξ vacuumState,
          (stretchedDisplacement σ ζ).symm
            (annihil ⟨stretchedDisplacement σ ζ (stretchedSqueezeOp υ ξ vacuumState), hD⟩)⟫_ℂ := by
          rw [← (stretchedDisplacement σ ζ).symm.inner_map_map,
            (stretchedDisplacement σ ζ).symm_apply_apply]
    _ = ⟪stretchedSqueezeOp υ ξ vacuumState,
          annihil ⟨stretchedSqueezeOp υ ξ vacuumState, hΦ⟩ +
            (ζ ^ (σ : ℂ)) • stretchedSqueezeOp υ ξ vacuumState⟫_ℂ := by
          rw [hconj]
    _ = ⟪vacuumState,
          (stretchedSqueezeOp υ ξ).symm
            (annihil ⟨stretchedSqueezeOp υ ξ vacuumState, hΦ⟩ +
              (ζ ^ (σ : ℂ)) • stretchedSqueezeOp υ ξ vacuumState)⟫_ℂ := by
          rw [← (stretchedSqueezeOp υ ξ).symm.inner_map_map,
            (stretchedSqueezeOp υ ξ).symm_apply_apply]

/-- Expectation value of `a` in `|ζ, ξ⟩_{σ,υ}` equals `ζ ^ σ` (`eq9.4_2`). -/
theorem inner_stretchedSqueezedStretchedCoherentState_annihil
    (σ υ : ℝ) (ζ ξ : ℂ) :
    ⟪stretchedSqueezedStretchedCoherentState σ υ ζ ξ,
      annihil ⟨stretchedSqueezedStretchedCoherentState σ υ ζ ξ,
        stretchedSqueezedStretchedCoherentState_mem_annihil_domain σ υ ζ ξ⟩⟫_ℂ =
      ζ ^ (σ : ℂ) := by
  rw [inner_stretchedSqueezedStretchedCoherentState_annihil_intermediate, map_add, map_smul,
    (stretchedSqueezeOp υ ξ).symm_apply_apply, stretchedSqueezeOp_symm_annihil_vacuum,
    inner_add_right, inner_smul_right, inner_smul_right, ← numberState_zero, inner_numberState,
    inner_numberState]
  simp

private theorem inner_annihil_eq_create {x y : SymFock ℂ}
    (hx : x ∈ annihil.domain) (hy : y ∈ create.domain) :
    ⟪annihil ⟨x, hx⟩, y⟫_ℂ = ⟪x, create ⟨y, hy⟩⟫_ℂ := by
  rw [annihil_apply_eq hx (annihil_domain ▸ hx), create_apply_eq hy (create_domain ▸ hy)]
  exact inner_annihilOp_eq_inner_createOp (1 : ℂ) ⟨x, annihil_domain ▸ hx⟩ ⟨y, create_domain ▸ hy⟩

private theorem inner_stretchedDisplacement_annihil_sq (σ : ℝ) (ζ : ℂ) {Φ : SymFock ℂ}
    (hΦn : Φ ∈ photonNumber.domain) (hΦ_norm : ‖Φ‖ = 1) :
    ⟪stretchedDisplacement σ ζ Φ,
      annihil ⟨annihil ⟨stretchedDisplacement σ ζ Φ,
          photonNumber_domain_le_annihil_domain
            (stretchedDisplacement_mem_photonNumber_domain σ ζ hΦn)⟩,
        annihil_mem_annihil_domain
          (stretchedDisplacement_mem_photonNumber_domain σ ζ hΦn)⟩⟫_ℂ =
      (ζ ^ (σ : ℂ)) ^ 2 +
        2 * (ζ ^ (σ : ℂ)) * ⟪Φ, annihil ⟨Φ, photonNumber_domain_le_annihil_domain hΦn⟩⟫_ℂ +
        ⟪create ⟨Φ, photonNumber_domain_le_create_domain hΦn⟩,
          annihil ⟨Φ, photonNumber_domain_le_annihil_domain hΦn⟩⟫_ℂ := by
  have hΦa : Φ ∈ annihil.domain := photonNumber_domain_le_annihil_domain hΦn
  have hΦc : Φ ∈ create.domain := photonNumber_domain_le_create_domain hΦn
  have hΨn := stretchedDisplacement_mem_photonNumber_domain σ ζ hΦn
  have hΨa := photonNumber_domain_le_annihil_domain hΨn
  have hΨc := photonNumber_domain_le_create_domain hΨn
  have ha_eq :
      ⟪stretchedDisplacement σ ζ Φ,
        annihil ⟨annihil ⟨stretchedDisplacement σ ζ Φ, hΨa⟩,
          annihil_mem_annihil_domain hΨn⟩⟫_ℂ =
      ⟪create ⟨stretchedDisplacement σ ζ Φ, hΨc⟩,
        annihil ⟨stretchedDisplacement σ ζ Φ, hΨa⟩⟫_ℂ := by
    rw [← inner_conj_symm, inner_annihil_eq_create (annihil_mem_annihil_domain hΨn) hΨc,
      inner_conj_symm]
  have hc_conj := stretchedDisplacement_symm_create_stretchedDisplacement σ ζ (create_domain ▸ hΦc)
  have ha_conj :=
    stretchedDisplacement_symm_annihil_stretchedDisplacement σ ζ (annihil_domain ▸ hΦa)
  have hc_vac : ⟪create ⟨Φ, hΦc⟩, Φ⟫_ℂ = ⟪Φ, annihil ⟨Φ, hΦa⟩⟫_ℂ := by
    rw [← inner_conj_symm, ← inner_annihil_eq_create hΦa hΦc, inner_conj_symm]
  have hnormΦ : ⟪Φ, Φ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΦ_norm]; simp
  rw [ha_eq, ← (stretchedDisplacement σ ζ).symm.inner_map_map]
  change ⟪(stretchedDisplacement σ ζ).symm (create ⟨stretchedDisplacement σ ζ Φ, _⟩),
    (stretchedDisplacement σ ζ).symm (annihil ⟨stretchedDisplacement σ ζ Φ, _⟩)⟫_ℂ = _
  rw [hc_conj, ha_conj, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
    inner_smul_left, inner_smul_right, inner_smul_right, Complex.conj_conj, hc_vac, hnormΦ]
  ring

/-- Repaired `eq9.5` (general `ξ`):
`⟨ζ, ξ|_{σ,υ} a² |ζ, ξ⟩_{σ,υ} = (ζ^σ)² - exp(i arg(ξ^υ)) sinh(‖ξ‖^υ) cosh(‖ξ‖^υ)`. -/
theorem inner_stretchedSqueezedStretchedCoherentState_annihil_sq
    (σ υ : ℝ) (ζ ξ : ℂ) :
    ⟪stretchedSqueezedStretchedCoherentState σ υ ζ ξ,
      annihil ⟨annihil ⟨stretchedSqueezedStretchedCoherentState σ υ ζ ξ,
          stretchedSqueezedStretchedCoherentState_mem_annihil_domain σ υ ζ ξ⟩,
        annihil_mem_annihil_domain
          (stretchedSqueezedStretchedCoherentState_mem_photonNumber_domain σ υ ζ ξ)⟩⟫_ℂ =
      (ζ ^ (σ : ℂ)) ^ 2 -
        Complex.exp (Complex.I * Complex.arg (ξ ^ (υ : ℂ))) *
          Real.sinh (‖ξ‖ ^ υ) * Real.cosh (‖ξ‖ ^ υ) := by
  let Φ := stretchedSqueezeOp υ ξ vacuumState
  have hΦn : Φ ∈ photonNumber.domain :=
    stretchedSqueezeOp_mem_photonNumber_domain υ ξ
      (numberState_zero ▸ numberState_mem_photonNumber_domain 0)
  have hΦ_norm : ‖Φ‖ = 1 := by
    rw [show Φ = stretchedSqueezeOp υ ξ vacuumState from rfl, (stretchedSqueezeOp υ ξ).norm_map,
      vacuumState_def, norm_vacuum]
  have ha_vac : ⟪Φ, annihil ⟨Φ, photonNumber_domain_le_annihil_domain hΦn⟩⟫_ℂ = 0 := by
    rw [← (stretchedSqueezeOp υ ξ).symm.inner_map_map,
      (stretchedSqueezeOp υ ξ).symm_apply_apply, stretchedSqueezeOp_symm_annihil_vacuum,
      inner_smul_right, ← numberState_zero, inner_numberState]
    simp
  have hca_eq :
      ⟪create ⟨Φ, photonNumber_domain_le_create_domain hΦn⟩,
        annihil ⟨Φ, photonNumber_domain_le_annihil_domain hΦn⟩⟫_ℂ =
      -(Complex.exp (Complex.I * Complex.arg (ξ ^ (υ : ℂ))) *
        Real.sinh (‖ξ‖ ^ υ) * Real.cosh (‖ξ‖ ^ υ)) := by
    rw [← (stretchedSqueezeOp υ ξ).symm.inner_map_map, stretchedSqueezeOp_symm_create_vacuum,
      stretchedSqueezeOp_symm_annihil_vacuum, inner_smul_left, inner_smul_right, inner_numberState]
    simp only [↓reduceIte, mul_one, Complex.conj_ofReal]
    ring
  change ⟪stretchedDisplacement σ ζ Φ,
      annihil ⟨annihil ⟨stretchedDisplacement σ ζ Φ, _⟩, _⟩⟫_ℂ = _
  rw [inner_stretchedDisplacement_annihil_sq σ ζ hΦn hΦ_norm, ha_vac, hca_eq]
  ring

/-- Repaired `eq9.5` specialized at `ξ = 0` (`0 < υ`). -/
theorem inner_stretchedSqueezedStretchedCoherentState_annihil_sq_zero
    (σ : ℝ) {υ : ℝ} (hυ : 0 < υ) (ζ : ℂ) :
    ⟪stretchedSqueezedStretchedCoherentState σ υ ζ 0,
      annihil ⟨annihil ⟨stretchedSqueezedStretchedCoherentState σ υ ζ 0,
          stretchedSqueezedStretchedCoherentState_mem_annihil_domain σ υ ζ 0⟩,
        annihil_mem_annihil_domain
          (stretchedSqueezedStretchedCoherentState_mem_photonNumber_domain σ υ ζ 0)⟩⟫_ℂ =
      (ζ ^ (σ : ℂ)) ^ 2 := by
  rw [inner_stretchedSqueezedStretchedCoherentState_annihil_sq, norm_zero, Real.zero_rpow hυ.ne',
    Real.sinh_zero, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]

/-- Repaired `eq9.5` in polar form for `ξ = ρ * exp(i θ)` (`0 ≤ ρ`, `0 < υ`, `θ ∈ (-π, π]`):
`⟨ζ, ξ|_{σ,υ} a² |ζ, ξ⟩_{σ,υ} = (ζ^σ)² - exp(i υ θ) sinh(ρ^υ) cosh(ρ^υ)`. -/
theorem inner_stretchedSqueezedStretchedCoherentState_annihil_sq_polar
    (σ : ℝ) {υ ρ θ : ℝ} (hρ : 0 ≤ ρ) (hυ : 0 < υ) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi)
    (ζ : ℂ) :
    ⟪stretchedSqueezedStretchedCoherentState σ υ ζ ((ρ : ℂ) * Complex.exp (Complex.I * θ)),
      annihil ⟨annihil ⟨stretchedSqueezedStretchedCoherentState σ υ ζ
            ((ρ : ℂ) * Complex.exp (Complex.I * θ)),
          stretchedSqueezedStretchedCoherentState_mem_annihil_domain σ υ ζ _⟩,
        annihil_mem_annihil_domain
          (stretchedSqueezedStretchedCoherentState_mem_photonNumber_domain σ υ ζ _)⟩⟫_ℂ =
      (ζ ^ (σ : ℂ)) ^ 2 -
        Complex.exp (Complex.I * (υ * θ)) * Real.sinh (ρ ^ υ) * Real.cosh (ρ ^ υ) := by
  let ξ : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * θ)
  let Φ := stretchedSqueezeOp υ ξ vacuumState
  have hΦn : Φ ∈ photonNumber.domain :=
    stretchedSqueezeOp_mem_photonNumber_domain υ ξ
      (numberState_zero ▸ numberState_mem_photonNumber_domain 0)
  have hΦ_norm : ‖Φ‖ = 1 := by
    rw [show Φ = stretchedSqueezeOp υ ξ vacuumState from rfl, (stretchedSqueezeOp υ ξ).norm_map,
      vacuumState_def, norm_vacuum]
  have ha_polar :
      (stretchedSqueezeOp υ ξ).symm
          (annihil ⟨Φ, photonNumber_domain_le_annihil_domain hΦn⟩) =
        -((Real.sinh (ρ ^ υ) : ℂ) * Complex.exp (Complex.I * (υ * θ))) • numberState 1 := by
    have hbog := stretchedSqueezeOp_symm_annihil_stretchedSqueezeOp_polar hρ hυ hθ
      (numberState_zero ▸ numberState_mem_annihil_domain 0)
    simpa [Φ, ξ, annihil_vacuum_eq, create_vacuum_eq] using hbog
  have hc_polar :
      (stretchedSqueezeOp υ ξ).symm
          (create ⟨Φ, photonNumber_domain_le_create_domain hΦn⟩) =
        (Real.cosh (ρ ^ υ) : ℂ) • numberState 1 := by
    have hbog := stretchedSqueezeOp_symm_create_stretchedSqueezeOp_polar hρ hυ hθ
      (numberState_zero ▸ numberState_mem_create_domain 0)
    simpa [Φ, ξ, annihil_vacuum_eq, create_vacuum_eq] using hbog
  have ha_vac : ⟪Φ, annihil ⟨Φ, photonNumber_domain_le_annihil_domain hΦn⟩⟫_ℂ = 0 := by
    rw [← (stretchedSqueezeOp υ ξ).symm.inner_map_map,
      (stretchedSqueezeOp υ ξ).symm_apply_apply, ha_polar, inner_smul_right,
      ← numberState_zero, inner_numberState]
    simp
  have hca_eq :
      ⟪create ⟨Φ, photonNumber_domain_le_create_domain hΦn⟩,
        annihil ⟨Φ, photonNumber_domain_le_annihil_domain hΦn⟩⟫_ℂ =
      -(Complex.exp (Complex.I * (υ * θ)) * Real.sinh (ρ ^ υ) * Real.cosh (ρ ^ υ)) := by
    rw [← (stretchedSqueezeOp υ ξ).symm.inner_map_map, hc_polar, ha_polar,
      inner_smul_left, inner_smul_right, inner_numberState]
    simp only [↓reduceIte, mul_one, Complex.conj_ofReal]
    ring
  change ⟪stretchedDisplacement σ ζ Φ,
      annihil ⟨annihil ⟨stretchedDisplacement σ ζ Φ, _⟩, _⟩⟫_ℂ = _
  rw [inner_stretchedDisplacement_annihil_sq σ ζ hΦn hΦ_norm, ha_vac, hca_eq]
  ring

/-- Mean photon number in `|ζ, ξ⟩_{σ,υ}` equals `‖ζ‖ ^ (2 * σ) + sinh(‖ξ‖^υ)²` (`eq9.6`). -/
theorem inner_stretchedSqueezedStretchedCoherentState_photonNumber
    (σ υ : ℝ) (ζ ξ : ℂ) :
    ⟪stretchedSqueezedStretchedCoherentState σ υ ζ ξ,
      photonNumber ⟨stretchedSqueezedStretchedCoherentState σ υ ζ ξ,
        stretchedSqueezedStretchedCoherentState_mem_photonNumber_domain σ υ ζ ξ⟩⟫_ℂ =
      ((‖ζ‖ ^ (2 * σ) + Real.sinh (‖ξ‖ ^ υ) ^ 2 : ℝ) : ℂ) := by
  let Φ := stretchedSqueezeOp υ ξ vacuumState
  have hΨn := stretchedSqueezedStretchedCoherentState_mem_photonNumber_domain σ υ ζ ξ
  have hΦa := stretchedSqueezeOp_vacuum_mem_annihil_domain υ ξ
  rw [← create_annihil_eq_photonNumber hΨn, ← inner_annihil_eq_create
    (photonNumber_domain_le_annihil_domain hΨn) (annihil_mem_create_domain hΨn)]
  rw [← (stretchedDisplacement σ ζ).symm.inner_map_map,
    ← (stretchedSqueezeOp υ ξ).symm.inner_map_map]
  have h1 : (stretchedDisplacement σ ζ).symm
      (annihil ⟨stretchedSqueezedStretchedCoherentState σ υ ζ ξ,
        photonNumber_domain_le_annihil_domain hΨn⟩) =
      annihil ⟨Φ, hΦa⟩ + (ζ ^ (σ : ℂ)) • Φ :=
    stretchedDisplacement_symm_annihil_stretchedDisplacement σ ζ (annihil_domain ▸ hΦa)
  have h2 : (stretchedSqueezeOp υ ξ).symm (annihil ⟨Φ, hΦa⟩ + (ζ ^ (σ : ℂ)) • Φ) =
      (ζ ^ (σ : ℂ)) • numberState 0 -
        ((Real.sinh (‖ξ‖ ^ υ) : ℂ) * Complex.exp (Complex.I * Complex.arg (ξ ^ (υ : ℂ)))) •
          numberState 1 := by
    rw [map_add, map_smul, (stretchedSqueezeOp υ ξ).symm_apply_apply,
      stretchedSqueezeOp_symm_annihil_vacuum, numberState_zero, neg_smul]
    abel
  rw [h1, h2]
  have hcs : ‖(Real.sinh (‖ξ‖ ^ υ) : ℂ) *
      Complex.exp (Complex.I * Complex.arg (ξ ^ (υ : ℂ)))‖ ^ 2 = Real.sinh (‖ξ‖ ^ υ) ^ 2 := by
    rw [norm_mul, Complex.norm_real,
      show Complex.I * (Complex.arg (ξ ^ (υ : ℂ)) : ℂ) =
        (Complex.arg (ξ ^ (υ : ℂ)) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, sq_abs]
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [inner_smul_left, inner_smul_right, inner_numberState, ↓reduceIte, mul_one,
    zero_ne_one, mul_zero, sub_zero, one_ne_zero, zero_sub, sub_neg_eq_add]
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    norm_cpow_ofReal_sq, hcs, Complex.ofReal_add]

/-- Polar specialization of `eq9.6` for `ξ = ρ * exp(i θ)` (`0 ≤ ρ`). -/
theorem inner_stretchedSqueezedStretchedCoherentState_photonNumber_polar
    (σ υ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) (ζ : ℂ) :
    ⟪stretchedSqueezedStretchedCoherentState σ υ ζ ((ρ : ℂ) * Complex.exp (Complex.I * θ)),
      photonNumber ⟨stretchedSqueezedStretchedCoherentState σ υ ζ
            ((ρ : ℂ) * Complex.exp (Complex.I * θ)),
          stretchedSqueezedStretchedCoherentState_mem_photonNumber_domain σ υ ζ _⟩⟫_ℂ =
      ((‖ζ‖ ^ (2 * σ) + Real.sinh (ρ ^ υ) ^ 2 : ℝ) : ℂ) := by
  have hnorm : ‖(ρ : ℂ) * Complex.exp (Complex.I * θ)‖ = ρ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ,
      show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  simpa only [hnorm] using
    inner_stretchedSqueezedStretchedCoherentState_photonNumber σ υ ζ
      ((ρ : ℂ) * Complex.exp (Complex.I * θ))

end Papers.arxiv_2302_07563
