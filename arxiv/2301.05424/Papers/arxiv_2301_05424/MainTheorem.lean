module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "A Causal Formulation
   of Dissipative Relativistic Fluid Dynamics with or without Diffusion", arXiv:2301.05424 (v1),
   https://arxiv.org/abs/2301.05424v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05424.CausalitySpectrum
public import Papers.arxiv_2301_05424.EntropyProduction

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Theorem 1 Unification and Non-Vacuity Witnesses

Top-level formalization of Theorem 1 of `arXiv:2301.05424v1` (both the active-diffusion case
`μ > 0` and the diffusion-free case `μ = 0`), together with explicit non-degenerate witnesses
verifying joint satisfiability of all hypotheses on boosted 4-velocities (`U ≠ restVelocity`),
non-zero strain/acceleration (`du ≠ 0`, `uDot ≠ 0`), and a genuinely non-polytropic `C²`
equation of state `p(θ, ψ)` satisfying Eulerian balance laws.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2301_05424

open Asymptotics Filter PseudoEuclidean TauCeti.Manifold
open scoped BigOperators Matrix Topology

/-! ### 1. Automatic Ideal-Polytropic Enthalpy and Denominator Bounds -/

section Theorem1

private theorem poly_enthalpy_bounds {m γ : ℝ} (hpoly : IsPolytropicParams m γ)
    {ρ p n θ : ℝ → ℝ}
    (heos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPolytropicEOS m γ (ρ ε) (p ε) (n ε))
    (hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ε = n ε * θ ε)
    (hn_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < n ε)
    (hθ_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < θ ε) :
    let h := fun ε ↦ specificEnthalpy (ρ ε) (p ε) (n ε)
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), m < h ε) ∧
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), h ε ≠ 0) ∧
    ((fun ε ↦ (h ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ))) ∧
    ((fun ε ↦ (polyDenom γ m (h ε))⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ))) := by
  intro h
  rcases (isPolytropicParams_iff m γ).mp hpoly with ⟨hm, hγ1, hγ2⟩
  have hmh_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), m < h ε := by
    filter_upwards [heos, hp, hn_pos, hθ_pos] with ε heosε hpε hnε hθε
    exact lt_specificEnthalpy_idealPolytropic heosε hpε hnε.ne' hγ1 hθε
  have hh_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), h ε ≠ 0 :=
    hmh_ev.mono fun _ hlt ↦ (lt_trans hm hlt).ne'
  have hh_inv : (fun ε ↦ (h ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    rw [isBigO_iff]
    refine ⟨m⁻¹, hmh_ev.mono fun ε hlt ↦ ?_⟩
    have hh_pos : 0 < h ε := lt_trans hm hlt
    rw [Real.norm_eq_abs, norm_one, mul_one, abs_of_pos (inv_pos.mpr hh_pos)]
    exact (inv_lt_inv₀ hh_pos hm).mpr hlt |>.le
  have hden_inv : (fun ε ↦ (polyDenom γ m (h ε))⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    rw [isBigO_iff]
    have h2γ : 0 < 2 - γ := sub_pos.mpr hγ2
    refine ⟨(2 - γ)⁻¹, hmh_ev.mono fun ε hlt ↦ ?_⟩
    have hh_pos : 0 < h ε := lt_trans hm hlt
    have hterm : 0 < (γ - 1) * (m / h ε) := mul_pos (sub_pos.mpr hγ1) (div_pos hm hh_pos)
    have hsplit : polyDenom γ m (h ε) = (2 - γ) + (γ - 1) * (m / h ε) := by
      rw [polyDenom_apply]; ring
    have hden_gt : 2 - γ < polyDenom γ m (h ε) := by linarith
    have hden_pos : 0 < polyDenom γ m (h ε) := lt_trans h2γ hden_gt
    rw [Real.norm_eq_abs, norm_one, mul_one, abs_of_pos (inv_pos.mpr hden_pos)]
    exact (inv_lt_inv₀ hden_pos h2γ).mpr hden_gt |>.le
  exact ⟨hmh_ev, hh_ne, hh_inv, hden_inv⟩

/-- Theorem 1 of `arXiv:2301.05424v1` (active diffusion `μ > 0`):
in the ideal polytropic regime with `O(ε)` dissipation coefficients `(η, ζ, χ, μ)`,
bounded positive temperature `θ, θ⁻¹ = O(1)`, `O(1)` field gradients, and `O(ε)` Eulerian
gradient-reexpression residuals, the proposed five-field formulation satisfies:
1. `O(ε²)` first-order equivalence with the Eckart and Landau models with diffusion;
2. unconditional symmetry of `symbolFullSymm` and `symbolMat`, plus HKM definiteness iff
   `χ < chiMaxHKM` (with `0 < chiStar < chiMaxHKM`);
3. causality iff `tildeZeta ≥ -(1 / 3) η` iff `χ ≤ chiStar`, sharp causality iff `χ = chiStar`,
   causality implies HKM definiteness (`σ > 0`), and on the HKM-hyperbolic domain `σ > 0`, all
   characteristic speeds along any unit spatial `N ⟂ U` satisfy `|λ| ≤ 1` iff `χ ≤ chiStar`
   and `|λ| = 1` iff `χ = chiStar`;
4. entropy production agrees with Eckart's to `O(ε²)` and is non-negative up to `O(ε²)`. -/
theorem theorem1 {m γ : ℝ} (hpoly : IsPolytropicParams m γ)
    {η ζ χ μ ρ p n θ θDot ψDot : ℝ → ℝ}
    {gradθ uDot : ℝ → Fin 3 → ℝ} {du : ℝ → Fin 3 → Fin 3 → ℝ}
    {gradψ : ℝ → Fin 3 → ℝ} {U : ℝ → Fin 4 → ℝ}
    (heos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPolytropicEOS m γ (ρ ε) (p ε) (n ε))
    (hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ε = n ε * θ ε)
    (hn_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < n ε)
    (hθ_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < θ ε)
    (hθ_bdd : θ =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hθ_inv : (fun ε ↦ (θ ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hη : η =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) (hζ : ζ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hχ : χ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) (hμ : μ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hact : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsDissipationActive (η ε) (ζ ε) (χ ε) (μ ε))
    (hU : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsUnitTimelike (U ε))
    (hgradθ : ∀ i : Fin 3, (fun ε ↦ gradθ ε i) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (huDot : ∀ i : Fin 3, (fun ε ↦ uDot ε i) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hdu : ∀ i j : Fin 3, (fun ε ↦ du ε i j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hgradψ : ∀ j : Fin 3, (fun ε ↦ gradψ ε j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hrθ : (fun ε ↦ θDot ε + (γ - 1) * θ ε * ∑ k, du ε k k) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hrψ : (fun ε ↦ ψDot ε - (γ - 1) * (m / θ ε) * ∑ k, du ε k k) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hrg : ∀ j : Fin 3,
      (fun ε ↦ (gradθ ε j + θ ε * uDot ε j) / θ ε ^ 2 +
        gradψ ε j / specificEnthalpy (ρ ε) (p ε) (n ε)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) :
    let h := fun ε ↦ specificEnthalpy (ρ ε) (p ε) (n ε)
    let σ := fun ε ↦ sigmaCoeff m γ (θ ε) (h ε) (η ε) (ζ ε) (χ ε) (μ ε)
    let tz := fun ε ↦ tildeZeta m γ (θ ε) (h ε) (η ε) (ζ ε) (χ ε) (μ ε)
    let proposedMat := fun ε ↦ restFrameDissipationMat (η ε) (tz ε) (σ ε) (χ ε) (μ ε)
      (tildeSigma (σ ε) (χ ε) (θ ε) (h ε)) (θDot ε) (gradθ ε) (uDot ε) (du ε) (ψDot ε) (gradψ ε)
    let eckartMat := fun ε ↦ eckartDiffMat (η ε) (ζ ε) (χ ε) (μ ε) (θ ε)
      (gradθ ε) (uDot ε) (du ε) (gradψ ε)
    let landauMat := fun ε ↦ landauDiffMat (η ε) (ζ ε) (χ ε) (μ ε) (θ ε) (h ε) (du ε) (gradψ ε)
    let Δρ := fun ε ↦ eckartToProposedDeltaRho γ (σ ε) (χ ε) (θ ε) (du ε)
    let Δp := fun ε ↦ eckartToProposedDeltaP m γ (θ ε) (h ε) (σ ε) (χ ε) (μ ε) (du ε) (ψDot ε)
    let Δn := fun ε ↦ eckartToProposedDeltaN (σ ε) (χ ε) (θ ε) (h ε) (μ ε) (du ε) (ψDot ε)
    let Q_proposed := fun ε ↦ negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
      (ψDot ε) (gradψ ε) (proposedMat ε)
    let Q_eckart := fun ε ↦ eckartEntropyProd (η ε) (ζ ε) (χ ε) (μ ε) (θ ε)
      (gradθ ε) (uDot ε) (du ε) (gradψ ε)
    (σ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPolyThermoShiftCompat m γ (Δρ ε) (Δp ε) (Δn ε)) ∧
      (∀ (a : Fin 5) (b : Fin 4), (fun ε ↦ (proposedMat ε - (eckartMat ε +
          velocityShiftMat (h ε) (eckartToProposedVelShift (σ ε) (χ ε) (θ ε) (uDot ε)) +
          thermoShiftMat (Δρ ε) (Δp ε) (Δn ε))) a b) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) ∧
      (∀ (a : Fin 5) (b : Fin 4), (fun ε ↦ (landauMat ε - (eckartMat ε +
          velocityShiftMat (h ε) (fun j ↦ -χ ε * (gradθ ε j + θ ε * uDot ε j)))) a b)
        =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) ∧
      (∀ (a : Fin 5) (b : Fin 4), (fun ε ↦ (landauMat ε - (proposedMat ε +
          velocityShiftMat (h ε) (fun j ↦ -(χ ε * gradθ ε j - σ ε * uDot ε j)) +
          thermoShiftMat (-Δρ ε) (-Δp ε) (-Δn ε))) a b) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2))) ∧
    ((∀ ε (a : Fin 5) (β : Fin 4) (c : Fin 5) (δ : Fin 4),
        symbolFullSymm (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) a β c δ =
          symbolFullSymm (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) c β a δ) ∧
      (∀ ε ξ, (symbolMat (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) ξ).IsHermitian)) ∧
    (∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < chiStar m γ (θ ε) (h ε) (η ε) (ζ ε) (μ ε) ∧
      chiStar m γ (θ ε) (h ε) (η ε) (ζ ε) (μ ε) <
        chiMaxHKM m γ (θ ε) (h ε) (η ε) (ζ ε) (μ ε) ∧
      (IsHKMDefinite (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) ↔
        χ ε < chiMaxHKM m γ (θ ε) (h ε) (η ε) (ζ ε) (μ ε)) ∧
      (IsCausalSymbol (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) ↔
        -(1 / 3) * η ε ≤ tz ε) ∧
      (IsCausalSymbol (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) ↔
        χ ε ≤ chiStar m γ (θ ε) (h ε) (η ε) (ζ ε) (μ ε)) ∧
      ((IsCausalSymbol (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) ∧
          (∀ ξ : Fin 4 → ℝ, IsSpacelikeVec minkowskiBilin ξ →
            (symbolMat (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) ξ).PosDef) ∧
          (∀ ξ : Fin 4 → ℝ, IsNullVec minkowskiBilin ξ →
            symbolMat (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) ξ = 0)) ↔
        χ ε = chiStar m γ (θ ε) (h ε) (η ε) (ζ ε) (μ ε)) ∧
      (IsCausalSymbol (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) →
        IsHKMDefinite (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) ∧ 0 < σ ε) ∧
      (0 < σ ε → ∀ N : Fin 4 → ℝ,
        minkowskiInner (U ε) N = 0 → minkowskiInner N N = 1 →
          ((∀ lam : ℝ,
              CharSpeed (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) N lam → |lam| ≤ 1) ↔
            χ ε ≤ chiStar m γ (θ ε) (h ε) (η ε) (ζ ε) (μ ε)) ∧
          ((∀ lam : ℝ,
              CharSpeed (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) N lam → |lam| = 1) ↔
            χ ε = chiStar m γ (θ ε) (h ε) (η ε) (ζ ε) (μ ε)))) ∧
    ((fun ε ↦ Q_proposed ε - Q_eckart ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
      ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ Q_proposed ε + C * ε ^ 2) := by
  intro h σ tz proposedMat eckartMat landauMat Δρ Δp Δn Q_proposed Q_eckart
  rcases (isPolytropicParams_iff m γ).mp hpoly with ⟨hm, hγ1, hγ2⟩
  have hγ : γ ≠ 1 := hγ1.ne'
  obtain ⟨hmh_ev, hh_ne, hh_inv, hden_inv⟩ :=
    poly_enthalpy_bounds hpoly heos hp hn_pos hθ_pos
  have hθ_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ ε ≠ 0 := hθ_pos.mono fun _ hθε ↦ hθε.ne'
  have hdiss : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsDissipationNonneg (η ε) (ζ ε) (χ ε) (μ ε) :=
    hact.mono fun _ hε ↦ hε.isDissipationNonneg
  have hEquiv := proposed_firstOrderEquiv_eckart_and_landau hγ hη hζ hχ hμ hθ_bdd hθ_inv
    hh_inv hden_inv hθ_ne hh_ne hrθ hrψ hrg
  have hSymm : (∀ ε (a : Fin 5) (β : Fin 4) (c : Fin 5) (δ : Fin 4),
        symbolFullSymm (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) a β c δ =
          symbolFullSymm (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) c β a δ) ∧
      (∀ ε ξ, (symbolMat (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) ξ).IsHermitian) :=
    ⟨fun ε a β c δ ↦ symbolFullSymm_symm (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) a β c δ,
      fun ε ξ ↦ symbolMat_isHermitian (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) ξ⟩
  have hEnt := proposed_poly_entropyProd_nonneg_leadingOrder hγ hη hζ hχ hμ hdiss hθ_pos
    hθ_bdd hθ_inv hh_inv hden_inv hh_ne hgradθ huDot hdu hgradψ hrθ hrψ hrg
  refine ⟨hEquiv, hSymm, ?_, hEnt⟩
  filter_upwards [hmh_ev, hθ_pos, hact, hU] with ε hmhε hθε hactε hUε
  rcases (isDissipationActive_iff _ _ _ _).mp hactε with ⟨hηε, hζε, hχε, hμε⟩
  have hstar_pos := chiStar_pos hθε hm hmhε hγ1 hγ2 hηε hζε hμε.le
  have hstar_lt := chiStar_lt_chiMaxHKM (ζ := ζ ε) (μ := μ ε) hθε hm hmhε hγ1 hγ2 hηε
  have hhkm := isHKMDefinite_polytropic_iff hpoly hmhε hθε hUε hactε
  have hctz := isCausalSymbol_polytropic_iff_tildeZeta hpoly hmhε hθε hUε hactε
  have hcchi := isCausalSymbol_polytropic_iff hpoly hmhε hθε hUε hactε
  have hsharp := sharpCausality_polytropic_iff hpoly hmhε hθε hUε hactε
  have hc_hkm : IsCausalSymbol (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) →
      IsHKMDefinite (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) ∧ 0 < σ ε := fun hC ↦ by
    have hD := hC.isHKMDefinite hUε hθε hηε hχε hμε (sigmaCoeff_eq hγ1 hγ2 hm hmhε)
    have hσ : 0 < σ ε :=
      (isHKMDefinite_iff_sigma_pos hUε hθε hηε hχε hμε (sigmaCoeff_eq hγ1 hγ2 hm hmhε)).mp hD
    exact ⟨hD, hσ⟩
  refine ⟨hstar_pos, hstar_lt, hhkm, hctz, hcchi, hsharp, hc_hkm, fun hσ N hUN hNN ↦ ?_⟩
  have hsub := all_charSpeed_subluminal_iff (tildeZeta := tz ε) (χ := χ ε) (μ := μ ε)
    hUε hUN hNN hθε hηε hχε hμε hσ (sigmaCoeff_eq hγ1 hγ2 hm hmhε)
  have hlum := all_charSpeed_luminal_iff (tildeZeta := tz ε) (χ := χ ε) (μ := μ ε)
    hUε hUN hNN hθε hηε hχε hμε hσ (sigmaCoeff_eq hγ1 hγ2 hm hmhε)
  have hsub' : η ε ≤ σ ε ↔ χ ε ≤ chiStar m γ (θ ε) (h ε) (η ε) (ζ ε) (μ ε) := by
    rw [← tildeZeta_ge_neg_third_iff_sigmaCoeff hγ1 hγ2 hm hmhε,
      tildeZeta_ge_neg_third_iff hθε hm hmhε hγ1 hγ2]
  have hlum' : σ ε = η ε ↔ χ ε = chiStar m γ (θ ε) (h ε) (η ε) (ζ ε) (μ ε) := by
    rw [← tildeZeta_eq_neg_third_iff_sigmaCoeff hγ1 hγ2 hm hmhε,
      tildeZeta_eq_neg_third_iff hθε hm hmhε hγ1 hγ2]
  exact ⟨hsub.trans hsub', hlum.trans hlum'⟩

/-- Theorem 1 of `arXiv:2301.05424v1` in the diffusion-free regime (`μ = 0`):
all four claims hold for the 4×4 fluid symbol `symbolFluidMat` with `μ = 0 = O(ε)`
derived automatically from `IsDissipationNoDiff`. -/
theorem theorem1_noDiffusion {m γ : ℝ} (hpoly : IsPolytropicParams m γ)
    {η ζ χ μ ρ p n θ θDot ψDot : ℝ → ℝ}
    {gradθ uDot : ℝ → Fin 3 → ℝ} {du : ℝ → Fin 3 → Fin 3 → ℝ}
    {gradψ : ℝ → Fin 3 → ℝ} {U : ℝ → Fin 4 → ℝ}
    (heos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPolytropicEOS m γ (ρ ε) (p ε) (n ε))
    (hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ε = n ε * θ ε)
    (hn_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < n ε)
    (hθ_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < θ ε)
    (hθ_bdd : θ =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hθ_inv : (fun ε ↦ (θ ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hη : η =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) (hζ : ζ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hχ : χ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hnd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsDissipationNoDiff (η ε) (ζ ε) (χ ε) (μ ε))
    (hU : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsUnitTimelike (U ε))
    (hgradθ : ∀ i : Fin 3, (fun ε ↦ gradθ ε i) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (huDot : ∀ i : Fin 3, (fun ε ↦ uDot ε i) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hdu : ∀ i j : Fin 3, (fun ε ↦ du ε i j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hgradψ : ∀ j : Fin 3, (fun ε ↦ gradψ ε j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
    (hrθ : (fun ε ↦ θDot ε + (γ - 1) * θ ε * ∑ k, du ε k k) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hrψ : (fun ε ↦ ψDot ε - (γ - 1) * (m / θ ε) * ∑ k, du ε k k) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hrg : ∀ j : Fin 3,
      (fun ε ↦ (gradθ ε j + θ ε * uDot ε j) / θ ε ^ 2 +
        gradψ ε j / specificEnthalpy (ρ ε) (p ε) (n ε)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) :
    let h := fun ε ↦ specificEnthalpy (ρ ε) (p ε) (n ε)
    let σ := fun ε ↦ sigmaCoeff m γ (θ ε) (h ε) (η ε) (ζ ε) (χ ε) (μ ε)
    let tz := fun ε ↦ tildeZeta m γ (θ ε) (h ε) (η ε) (ζ ε) (χ ε) (μ ε)
    let proposedMat := fun ε ↦ restFrameDissipationMat (η ε) (tz ε) (σ ε) (χ ε) (μ ε)
      (tildeSigma (σ ε) (χ ε) (θ ε) (h ε)) (θDot ε) (gradθ ε) (uDot ε) (du ε) (ψDot ε) (gradψ ε)
    let eckartMat := fun ε ↦ eckartDiffMat (η ε) (ζ ε) (χ ε) (μ ε) (θ ε)
      (gradθ ε) (uDot ε) (du ε) (gradψ ε)
    let landauMat := fun ε ↦ landauDiffMat (η ε) (ζ ε) (χ ε) (μ ε) (θ ε) (h ε) (du ε) (gradψ ε)
    let Δρ := fun ε ↦ eckartToProposedDeltaRho γ (σ ε) (χ ε) (θ ε) (du ε)
    let Δp := fun ε ↦ eckartToProposedDeltaP m γ (θ ε) (h ε) (σ ε) (χ ε) (μ ε) (du ε) (ψDot ε)
    let Δn := fun ε ↦ eckartToProposedDeltaN (σ ε) (χ ε) (θ ε) (h ε) (μ ε) (du ε) (ψDot ε)
    let Q_proposed := fun ε ↦ negatedMatEntropyProd (θ ε) (θDot ε) (gradθ ε) (uDot ε) (du ε)
      (ψDot ε) (gradψ ε) (proposedMat ε)
    let Q_eckart := fun ε ↦ eckartEntropyProd (η ε) (ζ ε) (χ ε) (μ ε) (θ ε)
      (gradθ ε) (uDot ε) (du ε) (gradψ ε)
    (σ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPolyThermoShiftCompat m γ (Δρ ε) (Δp ε) (Δn ε)) ∧
      (∀ (a : Fin 5) (b : Fin 4), (fun ε ↦ (proposedMat ε - (eckartMat ε +
          velocityShiftMat (h ε) (eckartToProposedVelShift (σ ε) (χ ε) (θ ε) (uDot ε)) +
          thermoShiftMat (Δρ ε) (Δp ε) (Δn ε))) a b) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) ∧
      (∀ (a : Fin 5) (b : Fin 4), (fun ε ↦ (landauMat ε - (eckartMat ε +
          velocityShiftMat (h ε) (fun j ↦ -χ ε * (gradθ ε j + θ ε * uDot ε j)))) a b)
        =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) ∧
      (∀ (a : Fin 5) (b : Fin 4), (fun ε ↦ (landauMat ε - (proposedMat ε +
          velocityShiftMat (h ε) (fun j ↦ -(χ ε * gradθ ε j - σ ε * uDot ε j)) +
          thermoShiftMat (-Δρ ε) (-Δp ε) (-Δn ε))) a b) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2))) ∧
    ((∀ ε (a : Fin 5) (β : Fin 4) (c : Fin 5) (δ : Fin 4),
        symbolFullSymm (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) a β c δ =
          symbolFullSymm (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) c β a δ) ∧
      (∀ ε ξ, (symbolFluidMat (η ε) (tz ε) (σ ε) (χ ε) (θ ε) (U ε) ξ).IsHermitian)) ∧
    (∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < chiStar m γ (θ ε) (h ε) (η ε) (ζ ε) (μ ε) ∧
      chiStar m γ (θ ε) (h ε) (η ε) (ζ ε) (μ ε) <
        chiMaxHKM m γ (θ ε) (h ε) (η ε) (ζ ε) (μ ε) ∧
      (IsHKMFluidDefinite (η ε) (tz ε) (σ ε) (χ ε) (θ ε) (U ε) ↔
        χ ε < chiMaxHKM m γ (θ ε) (h ε) (η ε) (ζ ε) (μ ε)) ∧
      (IsCausalFluidSymbol (η ε) (tz ε) (σ ε) (χ ε) (θ ε) (U ε) ↔
        -(1 / 3) * η ε ≤ tz ε) ∧
      (IsCausalFluidSymbol (η ε) (tz ε) (σ ε) (χ ε) (θ ε) (U ε) ↔
        χ ε ≤ chiStar m γ (θ ε) (h ε) (η ε) (ζ ε) (μ ε)) ∧
      ((IsCausalFluidSymbol (η ε) (tz ε) (σ ε) (χ ε) (θ ε) (U ε) ∧
          (∀ ξ : Fin 4 → ℝ, IsSpacelikeVec minkowskiBilin ξ →
            (symbolFluidMat (η ε) (tz ε) (σ ε) (χ ε) (θ ε) (U ε) ξ).PosDef) ∧
          (∀ ξ : Fin 4 → ℝ, IsNullVec minkowskiBilin ξ →
            symbolFluidMat (η ε) (tz ε) (σ ε) (χ ε) (θ ε) (U ε) ξ = 0)) ↔
        χ ε = chiStar m γ (θ ε) (h ε) (η ε) (ζ ε) (μ ε)) ∧
      (IsCausalFluidSymbol (η ε) (tz ε) (σ ε) (χ ε) (θ ε) (U ε) →
        IsHKMFluidDefinite (η ε) (tz ε) (σ ε) (χ ε) (θ ε) (U ε) ∧ 0 < σ ε) ∧
      (0 < σ ε → ∀ N : Fin 4 → ℝ,
        minkowskiInner (U ε) N = 0 → minkowskiInner N N = 1 →
          ((∀ lam : ℝ,
              CharFluidSpeed (η ε) (tz ε) (σ ε) (χ ε) (θ ε) (U ε) N lam → |lam| ≤ 1) ↔
            χ ε ≤ chiStar m γ (θ ε) (h ε) (η ε) (ζ ε) (μ ε)) ∧
          ((∀ lam : ℝ,
              CharFluidSpeed (η ε) (tz ε) (σ ε) (χ ε) (θ ε) (U ε) N lam → |lam| = 1) ↔
            χ ε = chiStar m γ (θ ε) (h ε) (η ε) (ζ ε) (μ ε)))) ∧
    ((fun ε ↦ Q_proposed ε - Q_eckart ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
      ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ Q_proposed ε + C * ε ^ 2) := by
  intro h σ tz proposedMat eckartMat landauMat Δρ Δp Δn Q_proposed Q_eckart
  rcases (isPolytropicParams_iff m γ).mp hpoly with ⟨hm, hγ1, hγ2⟩
  have hγ : γ ≠ 1 := hγ1.ne'
  obtain ⟨hmh_ev, hh_ne, hh_inv, hden_inv⟩ :=
    poly_enthalpy_bounds hpoly heos hp hn_pos hθ_pos
  have hθ_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ ε ≠ 0 := hθ_pos.mono fun _ hθε ↦ hθε.ne'
  have hμ0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), μ ε = 0 :=
    hnd.mono fun _ hε ↦ ((isDissipationNoDiff_iff ..).mp hε).2.2.2
  have hμ : μ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) :=
    (isBigO_zero (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).congr' (hμ0.mono fun _ hε ↦ hε.symm)
      EventuallyEq.rfl
  have hdiss : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsDissipationNonneg (η ε) (ζ ε) (χ ε) (μ ε) :=
    hnd.mono fun _ hε ↦ hε.isDissipationNonneg
  have hEquiv := proposed_firstOrderEquiv_eckart_and_landau hγ hη hζ hχ hμ hθ_bdd hθ_inv
    hh_inv hden_inv hθ_ne hh_ne hrθ hrψ hrg
  have hSymm : (∀ ε (a : Fin 5) (β : Fin 4) (c : Fin 5) (δ : Fin 4),
        symbolFullSymm (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) a β c δ =
          symbolFullSymm (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) c β a δ) ∧
      (∀ ε ξ, (symbolFluidMat (η ε) (tz ε) (σ ε) (χ ε) (θ ε) (U ε) ξ).IsHermitian) :=
    ⟨fun ε a β c δ ↦ symbolFullSymm_symm (η ε) (tz ε) (σ ε) (χ ε) (μ ε) (θ ε) (U ε) a β c δ,
      fun ε ξ ↦ symbolFluidMat_isHermitian (η ε) (tz ε) (σ ε) (χ ε) (θ ε) (U ε) ξ⟩
  have hEnt := proposed_poly_entropyProd_nonneg_leadingOrder hγ hη hζ hχ hμ hdiss hθ_pos
    hθ_bdd hθ_inv hh_inv hden_inv hh_ne hgradθ huDot hdu hgradψ hrθ hrψ hrg
  refine ⟨hEquiv, hSymm, ?_, hEnt⟩
  filter_upwards [hmh_ev, hθ_pos, hnd, hU] with ε hmhε hθε hndε hUε
  rcases (isDissipationNoDiff_iff _ _ _ _).mp hndε with ⟨hηε, hζε, hχε, hμε⟩
  dsimp only [σ, tz]
  simp only [hμε]
  have hnd0 : IsDissipationNoDiff (η ε) (ζ ε) (χ ε) 0 := by simpa [hμε] using hndε
  have hstar_pos := chiStar_pos hθε hm hmhε hγ1 hγ2 hηε hζε le_rfl
  have hstar_lt := chiStar_lt_chiMaxHKM (ζ := ζ ε) (μ := 0) hθε hm hmhε hγ1 hγ2 hηε
  have hhkm := isHKMFluidDefinite_polytropic_iff hpoly hmhε hθε hUε hnd0
  have hctz := isCausalFluidSymbol_polytropic_iff_tildeZeta hpoly hmhε hθε hUε hnd0
  have hcchi := isCausalFluidSymbol_polytropic_iff hpoly hmhε hθε hUε hnd0
  have hsharp := sharpCausality_fluid_polytropic_iff hpoly hmhε hθε hUε hnd0
  have hc_hkm : IsCausalFluidSymbol (η ε) (tildeZeta m γ (θ ε) (h ε) (η ε) (ζ ε) (χ ε) 0)
        (sigmaCoeff m γ (θ ε) (h ε) (η ε) (ζ ε) (χ ε) 0) (χ ε) (θ ε) (U ε) →
      IsHKMFluidDefinite (η ε) (tildeZeta m γ (θ ε) (h ε) (η ε) (ζ ε) (χ ε) 0)
          (sigmaCoeff m γ (θ ε) (h ε) (η ε) (ζ ε) (χ ε) 0) (χ ε) (θ ε) (U ε) ∧
        0 < sigmaCoeff m γ (θ ε) (h ε) (η ε) (ζ ε) (χ ε) 0 := fun hC ↦ by
    have hD := hC.isHKMFluidDefinite hUε hθε hηε hχε (sigmaCoeff_eq hγ1 hγ2 hm hmhε)
    have hσ : 0 < sigmaCoeff m γ (θ ε) (h ε) (η ε) (ζ ε) (χ ε) 0 :=
      (isHKMFluidDefinite_iff_sigma_pos hUε hθε hηε hχε
        (sigmaCoeff_eq hγ1 hγ2 hm hmhε)).mp hD
    exact ⟨hD, hσ⟩
  refine ⟨hstar_pos, hstar_lt, hhkm, hctz, hcchi, hsharp, hc_hkm, fun hσ N hUN hNN ↦ ?_⟩
  have hsub := all_charFluidSpeed_subluminal_iff
    (tildeZeta := tildeZeta m γ (θ ε) (h ε) (η ε) (ζ ε) (χ ε) 0) (χ := χ ε)
    hUε hUN hNN hθε hηε hχε hσ (sigmaCoeff_eq hγ1 hγ2 hm hmhε)
  have hlum := all_charFluidSpeed_luminal_iff
    (tildeZeta := tildeZeta m γ (θ ε) (h ε) (η ε) (ζ ε) (χ ε) 0) (χ := χ ε)
    hUε hUN hNN hθε hηε hχε hσ (sigmaCoeff_eq hγ1 hγ2 hm hmhε)
  have hsub' : η ε ≤ sigmaCoeff m γ (θ ε) (h ε) (η ε) (ζ ε) (χ ε) 0 ↔
      χ ε ≤ chiStar m γ (θ ε) (h ε) (η ε) (ζ ε) 0 := by
    rw [← tildeZeta_ge_neg_third_iff_sigmaCoeff hγ1 hγ2 hm hmhε,
      tildeZeta_ge_neg_third_iff hθε hm hmhε hγ1 hγ2]
  have hlum' : sigmaCoeff m γ (θ ε) (h ε) (η ε) (ζ ε) (χ ε) 0 = η ε ↔
      χ ε = chiStar m γ (θ ε) (h ε) (η ε) (ζ ε) 0 := by
    rw [← tildeZeta_eq_neg_third_iff_sigmaCoeff hγ1 hγ2 hm hmhε,
      tildeZeta_eq_neg_third_iff hθε hm hmhε hγ1 hγ2]
  exact ⟨hsub.trans hsub', hlum.trans hlum'⟩

end Theorem1

/-! ### 2. Non-Vacuity Witnesses (Boosted Frame, Sharp Causality, General C² EOS Fields) -/

section NonVacuityWitnesses

private theorem isBigO_const_mul_id (c : ℝ) :
    (fun ε : ℝ ↦ c * ε) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
  (isBigO_refl (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).const_mul_left c

private theorem isBigO_zero_one :
    (fun _ : ℝ ↦ (0 : ℝ)) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := isBigO_zero _ _

private theorem boosted_U_unitTimelike :
    IsUnitTimelike (![5 / 4, 3 / 4, 0, 0] : Fin 4 → ℝ) := by
  rw [isUnitTimelike_iff]; norm_num

private theorem boosted_U_ne_rest :
    (![5 / 4, 3 / 4, 0, 0] : Fin 4 → ℝ) ≠ restVelocity := by
  intro h; have h0 := congrFun h 0; revert h0; norm_num [restVelocity_zero]

private theorem boosted_N_orth :
    minkowskiInner (![5 / 4, 3 / 4, 0, 0] : Fin 4 → ℝ) ![3 / 4, 5 / 4, 0, 0] = 0 := by
  rw [minkowskiInner_apply]; norm_num

private theorem boosted_N_unit :
    minkowskiInner (![3 / 4, 5 / 4, 0, 0] : Fin 4 → ℝ) ![3 / 4, 5 / 4, 0, 0] = 1 := by
  rw [minkowskiInner_apply]; norm_num

/-- Joint non-vacuity witness for Theorem 1 (`μ > 0`): concrete boosted state (`U ≠ restVelocity`,
`du ≠ 0`, `uDot ≠ 0`) verifying that all `theorem1` hypotheses hold simultaneously in both the
strictly causal regime (`χ = (1 / 2) * chiStar`, `IsCausalSymbol`, `IsHKMDefinite`) and the
sharply causal regime (`χ = chiStar`, all characteristic speeds along `N ⟂ U` strictly luminal
`|λ| = 1`). -/
theorem theorem1_boosted_witness :
    let m : ℝ := 1
    let γ : ℝ := 3 / 2
    let U : ℝ → Fin 4 → ℝ := fun _ ↦ ![5 / 4, 3 / 4, 0, 0]
    let N : Fin 4 → ℝ := ![3 / 4, 5 / 4, 0, 0]
    let ρ : ℝ → ℝ := fun _ ↦ 3
    let p : ℝ → ℝ := fun _ ↦ 1
    let n : ℝ → ℝ := fun _ ↦ 1
    let θ : ℝ → ℝ := fun _ ↦ 1
    let η : ℝ → ℝ := fun ε ↦ ε
    let ζ : ℝ → ℝ := fun _ ↦ 0
    let μ : ℝ → ℝ := fun ε ↦ ε
    let χ_strict : ℝ → ℝ := fun ε ↦ (23 / 18) * ε
    let χ_sharp : ℝ → ℝ := fun ε ↦ (23 / 9) * ε
    let du : ℝ → Fin 3 → Fin 3 → ℝ := fun _ ↦ Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
    let uDot : ℝ → Fin 3 → ℝ := fun _ ↦ ![1, 0, 0]
    let gradθ : ℝ → Fin 3 → ℝ := fun _ ↦ ![-1 / 2, 0, 0]
    let gradψ : ℝ → Fin 3 → ℝ := fun _ ↦ ![-2, 0, 0]
    let θDot : ℝ → ℝ := fun _ ↦ -(1 / 2)
    let ψDot : ℝ → ℝ := fun _ ↦ 1 / 2
    IsPolytropicParams m γ ∧
      U 1 ≠ restVelocity ∧ IsUnitTimelike (U 1) ∧
      minkowskiInner (U 1) N = 0 ∧ minkowskiInner N N = 1 ∧
      du 1 ≠ 0 ∧ uDot 1 ≠ 0 ∧
      (∀ ε, θDot ε + (γ - 1) * θ ε * ∑ k, du ε k k = 0) ∧
      (∀ ε, ψDot ε - (γ - 1) * (m / θ ε) * ∑ k, du ε k k = 0) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IsDissipationActive (η ε) (ζ ε) (χ_strict ε) (μ ε) ∧
        IsCausalSymbol (η ε)
          (tildeZeta m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε)
            (χ_strict ε) (μ ε))
          (sigmaCoeff m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε)
            (χ_strict ε) (μ ε))
          (χ_strict ε) (μ ε) (θ ε) (U ε) ∧
        IsHKMDefinite (η ε)
          (tildeZeta m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε)
            (χ_strict ε) (μ ε))
          (sigmaCoeff m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε)
            (χ_strict ε) (μ ε))
          (χ_strict ε) (μ ε) (θ ε) (U ε) ∧
        (∀ lam : ℝ, CharSpeed (η ε)
          (tildeZeta m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε)
            (χ_strict ε) (μ ε))
          (sigmaCoeff m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε)
            (χ_strict ε) (μ ε))
          (χ_strict ε) (μ ε) (θ ε) (U ε) N lam → |lam| ≤ 1) ∧
        0 < eckartEntropyProd (η ε) (ζ ε) (χ_strict ε) (μ ε) (θ ε)
          (gradθ ε) (uDot ε) (du ε) (gradψ ε)) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IsDissipationActive (η ε) (ζ ε) (χ_sharp ε) (μ ε) ∧
        (∀ lam : ℝ, CharSpeed (η ε)
          (tildeZeta m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε)
            (χ_sharp ε) (μ ε))
          (sigmaCoeff m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε)
            (χ_sharp ε) (μ ε))
          (χ_sharp ε) (μ ε) (θ ε) (U ε) N lam → |lam| = 1)) := by
  intro m γ U N ρ p n θ η ζ μ χ_strict χ_sharp du uDot gradθ gradψ θDot ψDot
  have hpoly : IsPolytropicParams m γ := by rw [isPolytropicParams_iff]; norm_num
  have heos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPolytropicEOS m γ (ρ ε) (p ε) (n ε) :=
    Eventually.of_forall fun _ ↦ by rw [isPolytropicEOS_iff]; norm_num
  have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ε = n ε * θ ε := Eventually.of_forall fun _ ↦ by norm_num
  have hn_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < n ε := Eventually.of_forall fun _ ↦ one_pos
  have hθ_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < θ ε := Eventually.of_forall fun _ ↦ one_pos
  have hθ_bdd : θ =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := isBigO_refl _ _
  have hθ_inv : (fun ε ↦ (θ ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    simpa [θ] using isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] (0 : ℝ))
  have hη : η =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := isBigO_refl _ _
  have hζ : ζ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := isBigO_zero _ _
  have hμ : μ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := isBigO_refl _ _
  have hχ1 : χ_strict =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := isBigO_const_mul_id _
  have hχ2 : χ_sharp =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := isBigO_const_mul_id _
  have hpos_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε :=
    Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦ h.1
  have hact1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsDissipationActive (η ε) (ζ ε) (χ_strict ε) (μ ε) :=
    hpos_ev.mono fun ε hε ↦ by
      rw [isDissipationActive_iff]; refine ⟨hε, le_rfl, by positivity, hε⟩
  have hact2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsDissipationActive (η ε) (ζ ε) (χ_sharp ε) (μ ε) :=
    hpos_ev.mono fun ε hε ↦ by
      rw [isDissipationActive_iff]; refine ⟨hε, le_rfl, by positivity, hε⟩
  have hU_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsUnitTimelike (U ε) :=
    Eventually.of_forall fun _ ↦ boosted_U_unitTimelike
  have hgradθ : ∀ i : Fin 3, (fun ε ↦ gradθ ε i) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := fun i ↦ by
    fin_cases i
    · exact isBigO_const_one _ _ _
    · exact isBigO_zero_one
    · exact isBigO_zero_one
  have huDot : ∀ i : Fin 3, (fun ε ↦ uDot ε i) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := fun i ↦ by
    fin_cases i
    · exact isBigO_const_one _ _ _
    · exact isBigO_zero_one
    · exact isBigO_zero_one
  have hdu : ∀ i j : Fin 3, (fun ε ↦ du ε i j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := fun i j ↦ by
    dsimp only [du]; exact isBigO_const_one _ _ _
  have hgradψ : ∀ j : Fin 3, (fun ε ↦ gradψ ε j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := fun j ↦ by
    fin_cases j
    · exact isBigO_const_one _ _ _
    · exact isBigO_zero_one
    · exact isBigO_zero_one
  have hzθ : ∀ ε, θDot ε + (γ - 1) * θ ε * ∑ k, du ε k k = 0 := fun _ ↦ by
    simp [θDot, γ, θ, du, Fin.sum_univ_three]; norm_num
  have hrθ : (fun ε ↦ θDot ε + (γ - 1) * θ ε * ∑ k, du ε k k) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) :=
    (isBigO_zero (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).congr_left fun ε ↦ (hzθ ε).symm
  have hzψ : ∀ ε, ψDot ε - (γ - 1) * (m / θ ε) * ∑ k, du ε k k = 0 := fun _ ↦ by
    simp [ψDot, γ, m, θ, du, Fin.sum_univ_three]; norm_num
  have hrψ : (fun ε ↦ ψDot ε - (γ - 1) * (m / θ ε) * ∑ k, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε) :=
    (isBigO_zero (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).congr_left fun ε ↦ (hzψ ε).symm
  have hrg : ∀ j : Fin 3,
      (fun ε ↦ (gradθ ε j + θ ε * uDot ε j) / θ ε ^ 2 +
        gradψ ε j / specificEnthalpy (ρ ε) (p ε) (n ε)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) :=
    fun j ↦ by
      have hz : ∀ ε, (gradθ ε j + θ ε * uDot ε j) / θ ε ^ 2 +
          gradψ ε j / specificEnthalpy (ρ ε) (p ε) (n ε) = 0 := fun _ ↦ by
        fin_cases j <;> simp [gradθ, θ, uDot, gradψ, specificEnthalpy_apply, ρ, p, n]; norm_num
      exact (isBigO_zero (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).congr_left fun ε ↦ (hz ε).symm
  have hT1 := theorem1 hpoly heos hp hn_pos hθ_pos hθ_bdd hθ_inv hη hζ hχ1 hμ hact1 hU_ev
    hgradθ huDot hdu hgradψ hrθ hrψ hrg
  have hT2 := theorem1 hpoly heos hp hn_pos hθ_pos hθ_bdd hθ_inv hη hζ hχ2 hμ hact2 hU_ev
    hgradθ huDot hdu hgradψ hrθ hrψ hrg
  have hdu_ne : du 1 ≠ 0 := by
    intro h0; have h00 := congrFun (congrFun h0 0) 0; revert h00; simp [du]
  have huDot_ne : uDot 1 ≠ 0 := by
    intro h0; have h00 := congrFun h0 0; revert h00; simp [uDot]
  have hh_val : ∀ ε, specificEnthalpy (ρ ε) (p ε) (n ε) = 4 := fun _ ↦ by
    rw [specificEnthalpy_apply]; norm_num
  refine ⟨hpoly, boosted_U_ne_rest, boosted_U_unitTimelike, boosted_N_orth, boosted_N_unit,
    hdu_ne, huDot_ne, hzθ, hzψ, ?_, ?_⟩
  · filter_upwards [hpos_ev, hact1, hT1.2.2.1] with ε hε ha ⟨_, _, _, _, hc, _, hchk, hsp⟩
    have hstar : chiStar m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε) (μ ε) =
        (23 / 9) * ε := by
      rw [hh_val ε, chiStar_apply]; simp [m, γ, θ, η, ζ, μ]; norm_num; ring
    have hle : χ_strict ε ≤
        chiStar m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε) (μ ε) := by
      dsimp only [χ_strict]; rw [hstar]; linarith
    have hσ_pos : 0 < sigmaCoeff m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε))
        (η ε) (ζ ε) (χ_strict ε) (μ ε) := by
      rw [hh_val ε, sigmaCoeff_apply]; simp [m, γ, θ, η, ζ, χ_strict, μ]; norm_num; linarith
    have hC := hc.mpr hle
    have hHKM := (hchk hC).1
    have hspec := (hsp hσ_pos N boosted_N_orth boosted_N_unit).1.mpr hle
    have hQ : 0 < eckartEntropyProd (η ε) (ζ ε) (χ_strict ε) (μ ε) (θ ε)
        (gradθ ε) (uDot ε) (du ε) (gradψ ε) := by
      rw [eckartEntropyProd_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, χ_strict, η, ζ, μ, θ, gradθ, uDot, du, gradψ]
      norm_num; linarith
    exact ⟨ha, hC, hHKM, hspec, hQ⟩
  · filter_upwards [hpos_ev, hact2, hT2.2.2.1] with ε hε ha ⟨_, _, _, _, _, _, _, hsp⟩
    have hstar : chiStar m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε) (μ ε) =
        (23 / 9) * ε := by
      rw [hh_val ε, chiStar_apply]; simp [m, γ, θ, η, ζ, μ]; norm_num; ring
    have heq : χ_sharp ε =
        chiStar m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε) (μ ε) := by
      dsimp only [χ_sharp]; rw [hstar]
    have hσ_pos : 0 < sigmaCoeff m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε))
        (η ε) (ζ ε) (χ_sharp ε) (μ ε) := by
      rw [hh_val ε, sigmaCoeff_apply]; simp [m, γ, θ, η, ζ, χ_sharp, μ]; norm_num; linarith
    exact ⟨ha, (hsp hσ_pos N boosted_N_orth boosted_N_unit).2.mpr heq⟩

/-- Joint non-vacuity witness for the diffusion-free theorem `theorem1_noDiffusion` (`μ = 0`):
same boosted velocity (`U ≠ restVelocity`) and non-zero gradients (`du ≠ 0`, `uDot ≠ 0`) with
`IsDissipationNoDiff`, yielding `IsCausalFluidSymbol`, `IsHKMFluidDefinite`, subluminal
`CharFluidSpeed`, and positive leading-order Eckart entropy production. -/
theorem theorem1_noDiffusion_boosted_witness :
    let m : ℝ := 1
    let γ : ℝ := 3 / 2
    let U : ℝ → Fin 4 → ℝ := fun _ ↦ ![5 / 4, 3 / 4, 0, 0]
    let N : Fin 4 → ℝ := ![3 / 4, 5 / 4, 0, 0]
    let ρ : ℝ → ℝ := fun _ ↦ 3
    let p : ℝ → ℝ := fun _ ↦ 1
    let n : ℝ → ℝ := fun _ ↦ 1
    let θ : ℝ → ℝ := fun _ ↦ 1
    let η : ℝ → ℝ := fun ε ↦ ε
    let ζ : ℝ → ℝ := fun _ ↦ 0
    let μ : ℝ → ℝ := fun _ ↦ 0
    let χ : ℝ → ℝ := fun ε ↦ (17 / 18) * ε
    let du : ℝ → Fin 3 → Fin 3 → ℝ := fun _ ↦ Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
    let uDot : ℝ → Fin 3 → ℝ := fun _ ↦ ![1, 0, 0]
    let gradθ : ℝ → Fin 3 → ℝ := fun _ ↦ ![-1 / 2, 0, 0]
    let gradψ : ℝ → Fin 3 → ℝ := fun _ ↦ ![-2, 0, 0]
    let θDot : ℝ → ℝ := fun _ ↦ -(1 / 2)
    let ψDot : ℝ → ℝ := fun _ ↦ 1 / 2
    IsPolytropicParams m γ ∧
      U 1 ≠ restVelocity ∧ IsUnitTimelike (U 1) ∧ du 1 ≠ 0 ∧ uDot 1 ≠ 0 ∧
      (∀ ε, θDot ε + (γ - 1) * θ ε * ∑ k, du ε k k = 0) ∧
      (∀ ε, ψDot ε - (γ - 1) * (m / θ ε) * ∑ k, du ε k k = 0) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IsDissipationNoDiff (η ε) (ζ ε) (χ ε) (μ ε) ∧
        IsCausalFluidSymbol (η ε)
          (tildeZeta m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε) (χ ε) (μ ε))
          (sigmaCoeff m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε) (χ ε) (μ ε))
          (χ ε) (θ ε) (U ε) ∧
        IsHKMFluidDefinite (η ε)
          (tildeZeta m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε) (χ ε) (μ ε))
          (sigmaCoeff m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε) (χ ε) (μ ε))
          (χ ε) (θ ε) (U ε) ∧
        (∀ lam : ℝ, CharFluidSpeed (η ε)
          (tildeZeta m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε) (χ ε) (μ ε))
          (sigmaCoeff m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε) (χ ε) (μ ε))
          (χ ε) (θ ε) (U ε) N lam → |lam| ≤ 1) ∧
        0 < eckartEntropyProd (η ε) (ζ ε) (χ ε) (μ ε) (θ ε)
          (gradθ ε) (uDot ε) (du ε) (gradψ ε)) := by
  intro m γ U N ρ p n θ η ζ μ χ du uDot gradθ gradψ θDot ψDot
  have hpoly : IsPolytropicParams m γ := by rw [isPolytropicParams_iff]; norm_num
  have heos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPolytropicEOS m γ (ρ ε) (p ε) (n ε) :=
    Eventually.of_forall fun _ ↦ by rw [isPolytropicEOS_iff]; norm_num
  have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ε = n ε * θ ε := Eventually.of_forall fun _ ↦ by norm_num
  have hn_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < n ε := Eventually.of_forall fun _ ↦ one_pos
  have hθ_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < θ ε := Eventually.of_forall fun _ ↦ one_pos
  have hθ_bdd : θ =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := isBigO_refl _ _
  have hθ_inv : (fun ε ↦ (θ ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    simpa [θ] using isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] (0 : ℝ))
  have hη : η =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := isBigO_refl _ _
  have hζ : ζ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := isBigO_zero _ _
  have hχ : χ =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := isBigO_const_mul_id _
  have hpos_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε :=
    Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦ h.1
  have hnd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsDissipationNoDiff (η ε) (ζ ε) (χ ε) (μ ε) :=
    hpos_ev.mono fun ε hε ↦ by
      rw [isDissipationNoDiff_iff]; refine ⟨hε, le_rfl, by positivity, rfl⟩
  have hU_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsUnitTimelike (U ε) :=
    Eventually.of_forall fun _ ↦ boosted_U_unitTimelike
  have hgradθ : ∀ i : Fin 3, (fun ε ↦ gradθ ε i) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := fun i ↦ by
    fin_cases i
    · exact isBigO_const_one _ _ _
    · exact isBigO_zero_one
    · exact isBigO_zero_one
  have huDot : ∀ i : Fin 3, (fun ε ↦ uDot ε i) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := fun i ↦ by
    fin_cases i
    · exact isBigO_const_one _ _ _
    · exact isBigO_zero_one
    · exact isBigO_zero_one
  have hdu : ∀ i j : Fin 3, (fun ε ↦ du ε i j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := fun i j ↦ by
    dsimp only [du]; exact isBigO_const_one _ _ _
  have hgradψ : ∀ j : Fin 3, (fun ε ↦ gradψ ε j) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := fun j ↦ by
    fin_cases j
    · exact isBigO_const_one _ _ _
    · exact isBigO_zero_one
    · exact isBigO_zero_one
  have hzθ : ∀ ε, θDot ε + (γ - 1) * θ ε * ∑ k, du ε k k = 0 := fun _ ↦ by
    simp [θDot, γ, θ, du, Fin.sum_univ_three]; norm_num
  have hrθ : (fun ε ↦ θDot ε + (γ - 1) * θ ε * ∑ k, du ε k k) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) :=
    (isBigO_zero (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).congr_left fun ε ↦ (hzθ ε).symm
  have hzψ : ∀ ε, ψDot ε - (γ - 1) * (m / θ ε) * ∑ k, du ε k k = 0 := fun _ ↦ by
    simp [ψDot, γ, m, θ, du, Fin.sum_univ_three]; norm_num
  have hrψ : (fun ε ↦ ψDot ε - (γ - 1) * (m / θ ε) * ∑ k, du ε k k) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε) :=
    (isBigO_zero (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).congr_left fun ε ↦ (hzψ ε).symm
  have hrg : ∀ j : Fin 3,
      (fun ε ↦ (gradθ ε j + θ ε * uDot ε j) / θ ε ^ 2 +
        gradψ ε j / specificEnthalpy (ρ ε) (p ε) (n ε)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) :=
    fun j ↦ by
      have hz : ∀ ε, (gradθ ε j + θ ε * uDot ε j) / θ ε ^ 2 +
          gradψ ε j / specificEnthalpy (ρ ε) (p ε) (n ε) = 0 := fun _ ↦ by
        fin_cases j <;> simp [gradθ, θ, uDot, gradψ, specificEnthalpy_apply, ρ, p, n]; norm_num
      exact (isBigO_zero (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).congr_left fun ε ↦ (hz ε).symm
  have hT := theorem1_noDiffusion hpoly heos hp hn_pos hθ_pos hθ_bdd hθ_inv hη hζ hχ hnd hU_ev
    hgradθ huDot hdu hgradψ hrθ hrψ hrg
  have hdu_ne : du 1 ≠ 0 := by
    intro h0; have h00 := congrFun (congrFun h0 0) 0; revert h00; simp [du]
  have huDot_ne : uDot 1 ≠ 0 := by
    intro h0; have h00 := congrFun h0 0; revert h00; simp [uDot]
  have hh_val : ∀ ε, specificEnthalpy (ρ ε) (p ε) (n ε) = 4 := fun _ ↦ by
    rw [specificEnthalpy_apply]; norm_num
  refine ⟨hpoly, boosted_U_ne_rest, boosted_U_unitTimelike, hdu_ne, huDot_ne, hzθ, hzψ, ?_⟩
  filter_upwards [hpos_ev, hnd, hT.2.2.1] with ε hε hndε ⟨_, _, _, _, hc, _, hchk, hsp⟩
  have hstar : chiStar m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε) (μ ε) =
      (17 / 9) * ε := by
    rw [hh_val ε, chiStar_apply]; simp [m, γ, θ, η, ζ, μ]; norm_num; ring
  have hle : χ ε ≤ chiStar m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε)) (η ε) (ζ ε) (μ ε) := by
    dsimp only [χ]; rw [hstar]; linarith
  have hσ_pos : 0 < sigmaCoeff m γ (θ ε) (specificEnthalpy (ρ ε) (p ε) (n ε))
      (η ε) (ζ ε) (χ ε) (μ ε) := by
    rw [hh_val ε, sigmaCoeff_apply]; simp [m, γ, θ, η, ζ, χ, μ]; norm_num; linarith
  have hC := hc.mpr hle
  have hHKM := (hchk hC).1
  have hspec := (hsp hσ_pos N boosted_N_orth boosted_N_unit).1.mpr hle
  have hQ : 0 < eckartEntropyProd (η ε) (ζ ε) (χ ε) (μ ε) (θ ε)
      (gradθ ε) (uDot ε) (du ε) (gradψ ε) := by
    rw [eckartEntropyProd_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, χ, η, ζ, μ, θ, gradθ, uDot, du, gradψ]
    norm_num; linarith
  exact ⟨hndε, hC, hHKM, hspec, hQ⟩

private theorem witness_p_contDiff :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2 / 2) :=
  (contDiff_fst.pow 2).add ((contDiff_snd.pow 2).div_const 2)

private theorem witness_p_fderiv (z : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 / 2) z =
      (2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
      ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have hf : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hsq : (fun q : ℝ × ℝ ↦ q.1 ^ 2) = fun q ↦ q.1 * q.1 := funext fun q ↦ sq q.1
    rw [hsq]
    simpa [two_mul, add_smul] using hf.fun_mul hf
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2 / 2)
      (z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have hg : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hmul := (hg.fun_mul hg).const_mul (1 / 2 : ℝ)
    convert hmul using 1
    · funext q; ring
    · apply ContinuousLinearMap.ext; intro v; simp; ring
  exact (h1.fun_add h2).fderiv

private theorem witness_p_snd_fderiv (z : ℝ × ℝ) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 / 2)) z v w =
      2 * v.1 * w.1 + v.2 * w.2 := by
  let L : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hfun : fderiv ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 / 2) = fun q ↦ L q := by
    funext q
    apply ContinuousLinearMap.ext
    intro u
    rw [witness_p_fderiv q]
    simp [L, smul_eq_mul]
  rw [hfun, L.hasFDerivAt.fderiv]
  simp [L, smul_eq_mul]

private theorem witness_U_unit (y : Fin 4 → ℝ) :
    IsUnitTimelike (![Real.sqrt (1 + y 1 ^ 2 + y 0 ^ 2), y 1, y 0, 0] : Fin 4 → ℝ) := by
  rw [isUnitTimelike_iff]
  have hpos : 0 ≤ 1 + y 1 ^ 2 + y 0 ^ 2 := by positivity
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsq : Real.sqrt (1 + y 1 ^ 2 + y 0 ^ 2) * Real.sqrt (1 + y 1 ^ 2 + y 0 ^ 2) =
      1 + y 1 ^ 2 + y 0 ^ 2 := Real.mul_self_sqrt hpos
  nlinarith

private theorem witness_U_zero_rest :
    (![Real.sqrt (1 + (0 : Fin 4 → ℝ) 1 ^ 2 + (0 : Fin 4 → ℝ) 0 ^ 2),
      (0 : Fin 4 → ℝ) 1, (0 : Fin 4 → ℝ) 0, 0] : Fin 4 → ℝ) = restVelocity := by
  ext α; fin_cases α <;> simp [restVelocity_apply]

private theorem witness_U_diff_at_zero :
    HasFDerivAt (fun y : Fin 4 → ℝ ↦
        (![Real.sqrt (1 + y 1 ^ 2 + y 0 ^ 2), y 1, y 0, 0] : Fin 4 → ℝ))
      (ContinuousLinearMap.pi ![
        (0 : (Fin 4 → ℝ) →L[ℝ] ℝ),
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1,
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0,
        (0 : (Fin 4 → ℝ) →L[ℝ] ℝ)]) 0 := by
  rw [hasFDerivAt_pi]
  intro α
  have h1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).hasFDerivAt
  have h0 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).hasFDerivAt
  have hsqrt : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Real.sqrt (1 + y 1 ^ 2 + y 0 ^ 2))
      (0 : (Fin 4 → ℝ) →L[ℝ] ℝ) (0 : Fin 4 → ℝ) := by
    have hg : HasFDerivAt (fun y : Fin 4 → ℝ ↦ 1 + y 1 ^ 2 + y 0 ^ 2)
        (0 : (Fin 4 → ℝ) →L[ℝ] ℝ) (0 : Fin 4 → ℝ) := by
      have hs1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 1 ^ 2)
          (0 : (Fin 4 → ℝ) →L[ℝ] ℝ) (0 : Fin 4 → ℝ) := by
        have hs1' : (fun y : Fin 4 → ℝ ↦ y 1 ^ 2) = fun y ↦ y 1 * y 1 := funext fun y ↦ sq (y 1)
        rw [hs1']
        simpa using h1.fun_mul h1
      have hs0 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 0 ^ 2)
          (0 : (Fin 4 → ℝ) →L[ℝ] ℝ) (0 : Fin 4 → ℝ) := by
        have hs0' : (fun y : Fin 4 → ℝ ↦ y 0 ^ 2) = fun y ↦ y 0 * y 0 := funext fun y ↦ sq (y 0)
        rw [hs0']
        simpa using h0.fun_mul h0
      convert ((hasFDerivAt_const (1 : ℝ) (0 : Fin 4 → ℝ)).fun_add hs1).fun_add hs0 using 1
      simp
    have houter : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (1 + (0 : Fin 4 → ℝ) 1 ^ 2 +
        (0 : Fin 4 → ℝ) 0 ^ 2))) (1 + (0 : Fin 4 → ℝ) 1 ^ 2 + (0 : Fin 4 → ℝ) 0 ^ 2) :=
      Real.hasDerivAt_sqrt (by norm_num)
    have hc := houter.comp_hasFDerivAt 0 hg
    simp only [smul_zero] at hc
    exact hc
  fin_cases α <;> simp only [Fin.isValue]
  · exact hsqrt
  · exact h1
  · exact h0
  · exact hasFDerivAt_const (0 : ℝ) 0

private theorem witness_theta_diff_at_zero :
    HasFDerivAt (fun y : Fin 4 → ℝ ↦ 1 - 3 * y 0 + y 1)
      ((-3 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1) 0 := by
  have h0 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).hasFDerivAt
  convert ((hasFDerivAt_const (1 : ℝ) (0 : Fin 4 → ℝ)).fun_sub (h0.const_mul 3)).fun_add h1 using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [neg_smul]

private theorem witness_psi_diff_at_zero :
    HasFDerivAt (fun y : Fin 4 → ℝ ↦ 1 - 4 * y 0 - 2 * y 1 - 2 * y 2)
      ((-4 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0 +
        (-2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1 +
        (-2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2) 0 := by
  have h0 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).hasFDerivAt
  convert (((hasFDerivAt_const (1 : ℝ) (0 : Fin 4 → ℝ)).fun_sub (h0.const_mul 4)).fun_sub
    (h1.const_mul 2)).fun_sub (h2.const_mul 2) using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [sub_eq_add_neg, neg_smul, add_assoc]

/-- Non-vacuity witness for the general `C²` EOS Proposition 1 pipeline
(`prop1_thermoShift_of_fields_isBigO`, `eos_gradReexpr_momentum_isBigO`,
`deltaTheta_deltaPsi_isBigO_of_deltaRho_deltaN`, and `prop1_entropyProd_change_isBigO`):
explicit everywhere-timelike `C^∞` 4-velocity `U(y)` with `U 0 = restVelocity`, `∇·u(0) = 1 ≠ 0`,
`uDot(0) ≠ 0`, coupled with a genuinely non-polytropic `C^∞` EOS `p(θ, ψ) = θ² + ψ² / 2` having
`det(∂(ρ, n) / ∂(θ, ψ)) = 1 ≠ 0`, fields `θ(y), ψ(y)` solving the Eulerian balance laws at `0`,
and non-zero `O(ε)` velocity and EOS-compatible thermodynamic shifts. -/
theorem eulerian_fields_thermoShift_witness :
    let p : ℝ × ℝ → ℝ := fun z ↦ z.1 ^ 2 + z.2 ^ 2 / 2
    let U : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ ![Real.sqrt (1 + y 1 ^ 2 + y 0 ^ 2), y 1, y 0, 0]
    let θ : (Fin 4 → ℝ) → ℝ := fun y ↦ 1 - 3 * y 0 + y 1
    let ψ : (Fin 4 → ℝ) → ℝ := fun y ↦ 1 - 4 * y 0 - 2 * y 1 - 2 * y 2
    let θDot : ℝ := spacetimeDeriv θ 0 0
    let gradθ : Fin 3 → ℝ := fun i ↦ spacetimeDeriv θ 0 i.succ
    let uDot : Fin 3 → ℝ := fun i ↦ spacetimeVecDeriv U 0 0 i.succ
    let du : Fin 3 → Fin 3 → ℝ := fun j i ↦ spacetimeVecDeriv U 0 j.succ i.succ
    let ψDot : ℝ := spacetimeDeriv ψ 0 0
    let gradψ : Fin 3 → ℝ := fun j ↦ spacetimeDeriv ψ 0 j.succ
    let h0 := specificEnthalpy (eosRho p (θ 0) (ψ 0)) (p (θ 0, ψ 0)) (eosN p (θ 0) (ψ 0))
    let M₁ : ℝ → Matrix (Fin 5) (Fin 4) ℝ := fun ε ↦
      eckartDiffMat ε 0 ε ε (θ 0) gradθ uDot du gradψ
    let M₂ : ℝ → Matrix (Fin 5) (Fin 4) ℝ := fun ε ↦
      M₁ ε + velocityShiftMat h0 (fun j ↦ ε * gradψ j) + thermoShiftMat (3 * ε) ε (-2 * ε)
    (∀ y, IsUnitTimelike (U y)) ∧
      U 0 = restVelocity ∧
      ∑ k : Fin 3, du k k = 1 ∧
      uDot ≠ 0 ∧
      ¬ (∃ m γ, IsPolytropicParams m γ ∧
        ∀ θ' ψ', 0 < θ' → IsPolytropicEOS m γ (eosRho p θ' ψ') (p (θ', ψ')) (eosN p θ' ψ')) ∧
      (eosJacobian p (θ 0) (ψ 0)).det = 1 ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IsGeneralEOSThermoShiftCompat p (θ 0) (ψ 0) ε (-ε) (3 * ε) ε (-2 * ε)) ∧
      ((fun ε ↦ negatedMatEntropyProd (θ 0) θDot gradθ uDot du ψDot gradψ (M₂ ε) -
        negatedMatEntropyProd (θ 0) θDot gradθ uDot du ψDot gradψ (M₁ ε))
        =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) := by
  intro p U θ ψ θDot gradθ uDot du ψDot gradψ h0 M₁ M₂
  have hp_cd : ContDiff ℝ ⊤ p := witness_p_contDiff
  have hθ0 : θ 0 = 1 := by simp [θ]
  have hψ0 : ψ 0 = 1 := by simp [ψ]
  have hU_diff : DifferentiableAt ℝ U 0 := witness_U_diff_at_zero.differentiableAt
  have hθ_diff : DifferentiableAt ℝ θ 0 := witness_theta_diff_at_zero.differentiableAt
  have hψ_diff : DifferentiableAt ℝ ψ 0 := witness_psi_diff_at_zero.differentiableAt
  have hU_deriv : ∀ δ γ : Fin 4, spacetimeVecDeriv U 0 δ γ =
      (ContinuousLinearMap.pi ![
        (0 : (Fin 4 → ℝ) →L[ℝ] ℝ),
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1,
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0,
        (0 : (Fin 4 → ℝ) →L[ℝ] ℝ)]) (Pi.single δ 1) γ := fun δ γ ↦ by
    rw [spacetimeVecDeriv_apply, witness_U_diff_at_zero.fderiv]
  have hθ_deriv : ∀ δ : Fin 4, spacetimeDeriv θ 0 δ =
      ((-3 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1) (Pi.single δ 1) :=
    fun δ ↦ by rw [spacetimeDeriv_apply, witness_theta_diff_at_zero.fderiv]
  have hψ_deriv : ∀ δ : Fin 4, spacetimeDeriv ψ 0 δ =
      ((-4 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0 +
        (-2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1 +
        (-2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2) (Pi.single δ 1) :=
    fun δ ↦ by rw [spacetimeDeriv_apply, witness_psi_diff_at_zero.fderiv]
  have hdiv : ∑ k : Fin 3, du k k = 1 := by
    simp only [du, Fin.sum_univ_three, hU_deriv, ContinuousLinearMap.pi_apply]
    norm_num [Pi.single_apply]
  have huDot_1 : uDot 1 = 1 := by
    simp only [uDot, hU_deriv, ContinuousLinearMap.pi_apply]; norm_num [Pi.single_apply]
  have huDot_ne : uDot ≠ 0 := fun h0' ↦ by
    have h1 := congrFun h0' 1; rw [huDot_1] at h1; norm_num at h1
  have hnonpoly : ¬ (∃ m γ, IsPolytropicParams m γ ∧
      ∀ θ' ψ', 0 < θ' → IsPolytropicEOS m γ (eosRho p θ' ψ') (p (θ', ψ')) (eosN p θ' ψ')) := by
    rintro ⟨m, γ, hpoly, hall⟩
    have hp_val : ∀ θ' ψ', p (θ', ψ') = θ' ^ 2 + ψ' ^ 2 / 2 := fun _ _ ↦ rfl
    have hrho : ∀ θ' ψ', eosRho p θ' ψ' = θ' ^ 2 - ψ' ^ 2 / 2 := fun θ' ψ' ↦ by
      rw [eosRho_apply, witness_p_fderiv]; simp [p, smul_eq_mul]; ring
    have hn_val : ∀ θ' ψ', eosN p θ' ψ' = ψ' / θ' := fun θ' ψ' ↦ by
      rw [eosN_apply, witness_p_fderiv]; simp [smul_eq_mul]
    have h11 := (isPolytropicEOS_iff ..).mp (hall 1 1 one_pos)
    have h12 := (isPolytropicEOS_iff ..).mp (hall 1 2 one_pos)
    rw [hrho, hp_val, hn_val] at h11 h12
    norm_num at h11 h12
    have hdiv : (3 / 2 : ℝ) / (γ - 1) = (3 / (γ - 1)) / 2 := by ring
    linarith
  have heosJ : ∀ θ' ψ', θ' ≠ 0 →
      eosJacobian p θ' ψ' 0 0 = 2 * θ' ∧
      eosJacobian p θ' ψ' 0 1 = -ψ' ∧
      eosJacobian p θ' ψ' 1 0 = -(ψ' / θ' ^ 2) ∧
      eosJacobian p θ' ψ' 1 1 = 1 / θ' := fun θ' ψ' _ ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eosJacobian_zero_zero, eosSecondPartial_apply, witness_p_snd_fderiv]; ring
    · rw [eosJacobian_zero_one, eosSecondPartial_apply, eosPartialPsi_apply,
        witness_p_snd_fderiv, witness_p_fderiv]; simp [smul_eq_mul]
    · rw [eosJacobian_one_zero, eosSecondPartial_apply, eosPartialPsi_apply,
        witness_p_snd_fderiv, witness_p_fderiv]; simp [smul_eq_mul]; ring
    · rw [eosJacobian_one_one, eosSecondPartial_apply, witness_p_snd_fderiv]; simp
  have hdet1 : (eosJacobian p (θ 0) (ψ 0)).det = 1 := by
    rw [hθ0, hψ0, Matrix.det_fin_two]
    obtain ⟨h00, h01, h10, h11⟩ := heosJ 1 1 one_ne_zero
    rw [h00, h01, h10, h11]; norm_num
  have hcompat : ∀ ε : ℝ,
      IsGeneralEOSThermoShiftCompat p (θ 0) (ψ 0) ε (-ε) (3 * ε) ε (-2 * ε) := fun ε ↦ by
    rw [isGeneralEOSThermoShiftCompat_eq, hθ0, hψ0]
    obtain ⟨h00, h01, h10, h11⟩ := heosJ 1 1 one_ne_zero
    rw [h00, h01, h10, h11, eosPartialTheta_apply, eosPartialPsi_apply, witness_p_fderiv]
    simp only [smul_apply, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    refine ⟨by ring, by ring, by ring⟩
  have hdU0 : ∀ δ : Fin 4, spacetimeVecDeriv U 0 δ 0 = 0 := fun δ ↦
    deriv_isUnitTimelike_orth_restVelocity hU_diff witness_U_unit witness_U_zero_rest δ
  have hE0 : ∑ β : Fin 4, spacetimeDeriv (fun y ↦ eulerStressEnergy
      (eosRho p (θ y) (ψ y)) (p (θ y, ψ y)) (U y) 0 β) 0 β = 0 := by
    have hp_at : ContDiffAt ℝ 2 p (θ 0, ψ 0) := hp_cd.contDiffAt.of_le (by simp)
    have hρd := eosRho_differentiableAt hp_at hθ_diff hψ_diff
    have hpd : DifferentiableAt ℝ (fun y ↦ p (θ y, ψ y)) 0 :=
      DifferentiableAt.fun_comp' 0 (hp_at.differentiableAt (by simp)) (hθ_diff.prodMk hψ_diff)
    rw [restFrame_euler_energy_div hρd hpd hU_diff witness_U_zero_rest hdU0,
      spacetimeDeriv_eosRho hp_at hθ_diff hψ_diff 0, hdiv, hθ0, hψ0]
    obtain ⟨h00, h01, _, _⟩ := heosJ 1 1 one_ne_zero
    have hρv : eosRho p 1 1 = 1 / 2 := by
      rw [eosRho_apply, witness_p_fderiv]; simp [p, smul_eq_mul]; norm_num
    have hpv : p (1, 1) = 3 / 2 := by simp [p]; norm_num
    have hθt : spacetimeDeriv θ 0 0 = -3 := by rw [hθ_deriv]; simp
    have hψt : spacetimeDeriv ψ 0 0 = -4 := by rw [hψ_deriv]; simp
    rw [h00, h01, hρv, hpv, hθt, hψt]; norm_num
  have hN0 : ∑ β : Fin 4, spacetimeDeriv (fun y ↦ eulerNumberCurrent
      (eosN p (θ y) (ψ y)) (U y) β) 0 β = 0 := by
    have hp_at : ContDiffAt ℝ 2 p (θ 0, ψ 0) := hp_cd.contDiffAt.of_le (by simp)
    have hnd := eosN_differentiableAt hp_at hθ_diff hψ_diff (by rw [hθ0]; exact one_ne_zero)
    rw [restFrame_euler_number_div hnd hU_diff witness_U_zero_rest hdU0,
      spacetimeDeriv_eosN hp_at hθ_diff hψ_diff (by rw [hθ0]; exact one_ne_zero) 0,
      hdiv, hθ0, hψ0]
    obtain ⟨_, _, h10, h11⟩ := heosJ 1 1 one_ne_zero
    have hnv : eosN p 1 1 = 1 := by
      rw [eosN_apply, witness_p_fderiv]; simp [smul_eq_mul]
    have hθt : spacetimeDeriv θ 0 0 = -3 := by rw [hθ_deriv]; simp
    have hψt : spacetimeDeriv ψ 0 0 = -4 := by rw [hψ_deriv]; simp
    rw [h10, h11, hnv, hθt, hψt]; norm_num
  have hmom0 : ∀ j : Fin 3, ∑ β : Fin 4, spacetimeDeriv (fun y ↦ eulerStressEnergy
      (eosRho p (θ y) (ψ y)) (p (θ y, ψ y)) (U y) j.succ β) 0 β = 0 := fun j ↦ by
    have hp_at : ContDiffAt ℝ 2 p (θ 0, ψ 0) := hp_cd.contDiffAt.of_le (by simp)
    rw [restFrame_euler_momentum_eos_mul hp_at hθ_diff hψ_diff hU_diff witness_U_zero_rest
      (by rw [hθ0]; exact one_ne_zero) j, hθ0, hψ0]
    have hρv : eosRho p 1 1 = 1 / 2 := by
      rw [eosRho_apply, witness_p_fderiv]; simp [p, smul_eq_mul]; norm_num
    have hpv : p (1, 1) = 3 / 2 := by simp [p]; norm_num
    have hnv : eosN p 1 1 = 1 := by rw [eosN_apply, witness_p_fderiv]; simp [smul_eq_mul]
    rw [hρv, hpv, hnv]
    (fin_cases j <;> (dsimp only; rw [hθ_deriv, hψ_deriv, hU_deriv]; simp)); all_goals norm_num
  have hh0_val : h0 = 2 := by
    dsimp only [h0]
    rw [hθ0, hψ0, specificEnthalpy_apply, eosRho_apply, eosN_apply, witness_p_fderiv]
    simp [p, smul_eq_mul]
  have hrg : ∀ j : Fin 3,
      (fun _ : ℝ ↦ (gradθ j + θ 0 * uDot j) / θ 0 ^ 2 + gradψ j / h0) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ε) := fun j ↦ by
    have hmomj : (fun _ : ℝ ↦ ∑ β : Fin 4, spacetimeDeriv (fun y ↦ eulerStressEnergy
        (eosRho p (θ y) (ψ y)) (p (θ y, ψ y)) (U y) j.succ β) 0 β) =O[𝓝[>] (0 : ℝ)]
          (fun ε ↦ ε) :=
      (isBigO_zero (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).congr_left fun _ ↦ (hmom0 j).symm
    have hp_at : ContDiffAt ℝ 2 p (θ 0, ψ 0) := hp_cd.contDiffAt.of_le (by simp)
    have hρp_ne : eosRho p (θ 0) (ψ 0) + p (θ 0, ψ 0) ≠ 0 := by
      rw [hθ0, hψ0, eosRho_apply, witness_p_fderiv]; simp [p, smul_eq_mul]
    exact eos_gradReexpr_momentum_isBigO (Eventually.of_forall fun _ ↦ hp_at)
      (Eventually.of_forall fun _ ↦ hθ_diff) (Eventually.of_forall fun _ ↦ hψ_diff)
      (Eventually.of_forall fun _ ↦ hU_diff) (Eventually.of_forall fun _ ↦ witness_U_zero_rest)
      (Eventually.of_forall fun _ ↦ by rw [hθ0]; exact one_ne_zero)
      (Eventually.of_forall fun _ ↦ hρp_ne) (isBigO_const_one _ _ _)
      (fun k ↦ (isBigO_zero (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).congr_left fun _ ↦ (hmom0 k).symm) j
  have hT_diff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 2 p (θ 0, ψ 0) :=
    Eventually.of_forall fun _ ↦ hp_cd.contDiffAt.of_le (by simp)
  have hbalE : (fun _ : ℝ ↦ spacetimeDeriv (fun y ↦ eosRho p (θ y) (ψ y)) 0 0 +
      (eosRho p (θ 0) (ψ 0) + p (θ 0, ψ 0)) * ∑ k : Fin 3, du k k) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ε) := by
    have hz : spacetimeDeriv (fun y ↦ eosRho p (θ y) (ψ y)) 0 0 +
        (eosRho p (θ 0) (ψ 0) + p (θ 0, ψ 0)) * ∑ k : Fin 3, du k k = 0 := by
      have hp_at : ContDiffAt ℝ 2 p (θ 0, ψ 0) := hp_cd.contDiffAt.of_le (by simp)
      have hρd := eosRho_differentiableAt hp_at hθ_diff hψ_diff
      have hpd : DifferentiableAt ℝ (fun y ↦ p (θ y, ψ y)) 0 :=
        DifferentiableAt.fun_comp' 0 (hp_at.differentiableAt (by simp)) (hθ_diff.prodMk hψ_diff)
      rw [← restFrame_euler_energy_div hρd hpd hU_diff witness_U_zero_rest hdU0, hE0]
    exact (isBigO_zero (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).congr_left fun _ ↦ hz.symm
  have hbalN : (fun _ : ℝ ↦ spacetimeDeriv (fun y ↦ eosN p (θ y) (ψ y)) 0 0 +
      eosN p (θ 0) (ψ 0) * ∑ k : Fin 3, du k k) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
    have hz : spacetimeDeriv (fun y ↦ eosN p (θ y) (ψ y)) 0 0 +
        eosN p (θ 0) (ψ 0) * ∑ k : Fin 3, du k k = 0 := by
      have hp_at : ContDiffAt ℝ 2 p (θ 0, ψ 0) := hp_cd.contDiffAt.of_le (by simp)
      have hnd := eosN_differentiableAt hp_at hθ_diff hψ_diff (by rw [hθ0]; exact one_ne_zero)
      rw [← restFrame_euler_number_div hnd hU_diff witness_U_zero_rest hdU0, hN0]
    exact (isBigO_zero (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).congr_left fun _ ↦ hz.symm
  have hQ : (fun ε ↦ negatedMatEntropyProd (θ 0) θDot gradθ uDot du ψDot gradψ (M₂ ε) -
      negatedMatEntropyProd (θ 0) θDot gradθ uDot du ψDot gradψ (M₁ ε))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
    have hp_at : ContDiffAt ℝ 2 p (θ 0, ψ 0) := hp_cd.contDiffAt.of_le (by simp)
    have hρDot : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        spacetimeDeriv (fun y ↦ eosRho p (θ y) (ψ y)) 0 0 =
          eosJacobian p (θ 0) (ψ 0) 0 0 * θDot + eosJacobian p (θ 0) (ψ 0) 0 1 * ψDot :=
      Eventually.of_forall fun _ ↦ spacetimeDeriv_eosRho hp_at hθ_diff hψ_diff 0
    have hnDot : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        spacetimeDeriv (fun y ↦ eosN p (θ y) (ψ y)) 0 0 =
          eosJacobian p (θ 0) (ψ 0) 1 0 * θDot + eosJacobian p (θ 0) (ψ 0) 1 1 * ψDot :=
      Eventually.of_forall fun _ ↦
        spacetimeDeriv_eosN hp_at hθ_diff hψ_diff (by rw [hθ0]; exact one_ne_zero) 0
    have hR : ∀ (a : Fin 5) (b : Fin 4),
        (fun ε ↦ (M₂ ε - (M₁ ε + velocityShiftMat h0 (fun j ↦ ε * gradψ j) +
          thermoShiftMat (3 * ε) ε (-2 * ε))) a b) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
      fun a b ↦ by
        have hz : ∀ ε, (M₂ ε - (M₁ ε + velocityShiftMat h0 (fun j ↦ ε * gradψ j) +
            thermoShiftMat (3 * ε) ε (-2 * ε))) a b = 0 := fun ε ↦ by
          dsimp only [M₂]; rw [sub_self, Matrix.zero_apply]
        exact (isBigO_zero (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] (0 : ℝ))).congr_left fun ε ↦ (hz ε).symm
    exact prop1_entropyProd_change_isBigO hT_diff
      (Eventually.of_forall fun _ ↦ by rw [hθ0]; exact one_ne_zero)
      (isBigO_const_one _ _ _) (isBigO_const_one _ _ _) (isBigO_const_one _ _ _)
      (fun _ ↦ isBigO_const_one _ _ _) (fun _ ↦ isBigO_const_one _ _ _)
      (fun _ _ ↦ isBigO_const_one _ _ _) (isBigO_const_one _ _ _)
      (fun _ ↦ isBigO_const_one _ _ _) hρDot hnDot
      (Eventually.of_forall hcompat) hrg hbalE hbalN
      (fun j ↦ ((isBigO_refl (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).const_mul_left (gradψ j)).congr_left
        fun ε ↦ mul_comm _ _)
      (isBigO_refl _ _) (isBigO_const_mul_id (-1) |>.congr_left fun _ ↦ by ring) hR
  refine ⟨witness_U_unit, witness_U_zero_rest, hdiv, huDot_ne, hnonpoly, hdet1,
    Eventually.of_forall hcompat, hQ⟩

end NonVacuityWitnesses

end Papers.arxiv_2301_05424

end
