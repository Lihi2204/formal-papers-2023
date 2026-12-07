module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manabendra Sharma, Gustavo S. Vicente,
   Leila L. Graef, Rudnei O. Ramos, Anzhong Wang, "Quantum geometric formulation of Brans-Dicke
   theory for Bianchi I spacetime", arXiv:2309.01080 (v3), https://arxiv.org/abs/2309.01080v3,
   DOI: https://doi.org/10.1103/PhysRevD.111.043501. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2309_01080.BianchiISpacetime
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Loop Quantum Effective Dynamics of Bianchi I Brans-Dicke Theory in the $\bar{\mu}_A$ Scheme

Formalization of Section 4.1 (`arXiv:2309.01080v3`) on `BianchiIMatterPhaseSpace`:
* `areaGap`, `muBarA`, `polyTermA` (`𝒢_I`), `effectiveHamiltonianA` (`C_eff`),
  `matterEnergyDensity` (`ρ`), classical limits `Δ → 0⁺` and `p → +∞`, and `ρ + p_I ∂ρ/∂p_I = 0`.
* `effectiveHamiltonianADeriv`, `hamiltonianVectorField_effectiveHamiltonianA`, all five quantum
  Hamilton equations via `poissonBracket`, and conservation of `C_eff` and `P_Φ` on integral curves.
* `geomAvgScaleFactor`, `avgHubbleA`, `H₁ + H₂ + H₃ = (∑ ṗ_I/p_I)/2`, and discrepancy witnesses
  for `Eqs. 4.10` and `4.11`.
* Conservation of `𝒢_I = mathcalGA`, on-shell `γ² p₁ p₂ p₃ ρ_eff = 𝒢₁ 𝒢₂ + 𝒢₂ 𝒢₃ + 𝒢₁ 𝒢₃`, and the
  singularity-avoidance lower bound `(|𝒢_I| √Δ)^(2/3) ≤ p_I`.

## Formalization Notes
* `Eq. 4.6` writes `c_I` instead of `\tilde{c}_I` in the cosine factor.
* `Eq. 4.10` writes `H = (H₁ + H₂ + H₃) / 3` with `a = √(a₁ a₂ a₃)` rather than
  `(a₁ a₂ a₃)^(1/3)` (`paperAvgScaleFactor_hubble_counterexample`).
* `Eq. 4.11` carries an extra `1 / √(p₁ p₂ p₃)` factor on `φ̇ / (6φ)`
  (`paperAvgHubbleEq411_counterexample`).
-/

public section

namespace Papers.arxiv_2309_01080

open Filter Topology

/-! ### 1. Polymerization, Effective Hamiltonian, Matter Density, and Classical Limits -/

/-- Minimum nonzero eigenvalue of the LQG area operator, `Δ = 4 π √3 γ l_Pl²`. -/
@[nolint defsWithUnderscore]
noncomputable def areaGap (γ lPl : ℝ) : ℝ := 4 * Real.pi * Real.sqrt 3 * γ * lPl ^ 2

theorem areaGap_def (γ lPl : ℝ) :
    areaGap γ lPl = 4 * Real.pi * Real.sqrt 3 * γ * lPl ^ 2 := by unfold areaGap; rfl

/-- Positivity of `areaGap` for `γ > 0` and `l_Pl ≠ 0`. -/
theorem areaGap_pos {γ lPl : ℝ} (hγ : 0 < γ) (hlPl : lPl ≠ 0) : 0 < areaGap γ lPl := by
  rw [areaGap_def]; have hsq : 0 < lPl ^ 2 := sq_pos_of_ne_zero hlPl; positivity

/-- Polymerization scale parameter `μ̄_I = √(Δ / p_I)` (`Eq. 4.2`). -/
@[nolint defsWithUnderscore]
noncomputable def muBarA (Δ p : ℝ) : ℝ := Real.sqrt (Δ / p)

theorem muBarA_def (Δ p : ℝ) : muBarA Δ p = Real.sqrt (Δ / p) := by unfold muBarA; rfl

/-- Positivity of `μ̄_A(Δ, p)` for `Δ > 0` and `p > 0`. -/
theorem muBarA_pos {Δ p : ℝ} (hΔ : 0 < Δ) (hp : 0 < p) : 0 < muBarA Δ p :=
  Real.sqrt_pos.mpr (div_pos hΔ hp)

/-- Nonvanishing of `μ̄_A(Δ, p)` for `Δ > 0` and `p > 0`. -/
theorem muBarA_ne_zero {Δ p : ℝ} (hΔ : 0 < Δ) (hp : 0 < p) : muBarA Δ p ≠ 0 :=
  (muBarA_pos hΔ hp).ne'

/-- Defining area-gap relation `μ̄_A(Δ, p)² * p = Δ` for `0 ≤ Δ` and `0 < p`. -/
theorem muBarA_sq_mul {Δ p : ℝ} (hΔ : 0 ≤ Δ) (hp : 0 < p) : muBarA Δ p ^ 2 * p = Δ := by
  rw [muBarA_def, Real.sq_sqrt (div_nonneg hΔ hp.le)]; exact div_mul_cancel₀ Δ hp.ne'

/-- Factorization `μ̄_A(Δ, p) = √Δ / √p` for `0 ≤ Δ`. -/
theorem muBarA_eq_sqrt_div_sqrt {Δ : ℝ} (hΔ : 0 ≤ Δ) (p : ℝ) :
    muBarA Δ p = Real.sqrt Δ / Real.sqrt p := by rw [muBarA_def, Real.sqrt_div hΔ]

/-- Polymerized connection-triad factor `p sin(μ̄_A(Δ, p) c) / μ̄_A(Δ, p)`. -/
@[nolint defsWithUnderscore]
noncomputable def polyTermA (Δ c p : ℝ) : ℝ := p * (Real.sin (muBarA Δ p * c) / muBarA Δ p)

theorem polyTermA_def (Δ c p : ℝ) :
    polyTermA Δ c p = p * (Real.sin (muBarA Δ p * c) / muBarA Δ p) := by unfold polyTermA; rfl

/-- Power-law factorization `p^(3/2) / √Δ * sin(μ̄_A(Δ, p) c)` for `0 < Δ` and `0 < p`. -/
theorem polyTermA_eq_rpow {Δ : ℝ} (hΔ : 0 < Δ) (c : ℝ) {p : ℝ} (hp : 0 < p) :
    polyTermA Δ c p = p ^ ((3 : ℝ) / 2) / Real.sqrt Δ * Real.sin (muBarA Δ p * c) := by
  rw [polyTermA_def, muBarA_eq_sqrt_div_sqrt hΔ.le p]
  have hp32 : p ^ ((3 : ℝ) / 2) = p * Real.sqrt p := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hp, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hsqrtΔ : Real.sqrt Δ ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  have hsqrtp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  rw [hp32]; field_simp [hsqrtΔ, hsqrtp]

/-- Effective loop-quantum Brans-Dicke Hamiltonian constraint `C_eff` (`Eq. 4.3`) on
`BianchiIMatterPhaseSpace`. -/
@[nolint defsWithUnderscore]
noncomputable def effectiveHamiltonianA (ωBD γ Δ : ℝ) (z : BianchiIMatterPhaseSpace) : ℝ :=
  let g0 := polyTermA Δ (coordConn 0 z.1) (coordArea 0 z.1)
  let g1 := polyTermA Δ (coordConn 1 z.1) (coordArea 1 z.1)
  let g2 := polyTermA Δ (coordConn 2 z.1) (coordArea 2 z.1)
  (-(1 / (γ ^ 2 * coordPhi z.1))) * (g0 * g1 + g1 * g2 + g0 * g2) +
    (1 / ((3 + 2 * ωBD) * γ ^ 2 * coordPhi z.1)) *
      (g0 + g1 + g2 + γ * coordPiPhi z.1 * coordPhi z.1) ^ 2 +
    coordPiMatterPhi z ^ 2 / 2

theorem effectiveHamiltonianA_def (ωBD γ Δ : ℝ) (z : BianchiIMatterPhaseSpace) :
    effectiveHamiltonianA ωBD γ Δ z =
      -(1 / (γ ^ 2 * coordPhi z.1)) *
          (polyTermA Δ (coordConn 0 z.1) (coordArea 0 z.1) *
              polyTermA Δ (coordConn 1 z.1) (coordArea 1 z.1) +
            polyTermA Δ (coordConn 1 z.1) (coordArea 1 z.1) *
              polyTermA Δ (coordConn 2 z.1) (coordArea 2 z.1) +
            polyTermA Δ (coordConn 0 z.1) (coordArea 0 z.1) *
              polyTermA Δ (coordConn 2 z.1) (coordArea 2 z.1)) +
        (1 / ((3 + 2 * ωBD) * γ ^ 2 * coordPhi z.1)) *
          (polyTermA Δ (coordConn 0 z.1) (coordArea 0 z.1) +
            polyTermA Δ (coordConn 1 z.1) (coordArea 1 z.1) +
            polyTermA Δ (coordConn 2 z.1) (coordArea 2 z.1) +
            γ * coordPiPhi z.1 * coordPhi z.1) ^ 2 +
        coordPiMatterPhi z ^ 2 / 2 := by unfold effectiveHamiltonianA; rfl

/-- Classical limit `Δ → 0⁺` of `polyTermA Δ c p` for `p > 0`: `polyTermA Δ c p → c p`. -/
theorem tendsto_polyTermA_nhdsGT_zero (c : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun Δ ↦ polyTermA Δ c p) (𝓝[>] (0 : ℝ)) (𝓝 (c * p)) := by
  by_cases hc : c = 0
  · subst hc; simp only [polyTermA_def, mul_zero, zero_mul, Real.sin_zero, zero_div]
    exact tendsto_const_nhds (x := (0 : ℝ))
  · have hdiv : Tendsto (fun Δ : ℝ ↦ Δ / p) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using ((continuous_id.div_const p).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hμ0 : Tendsto (fun Δ ↦ muBarA Δ p) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa [muBarA_def, Real.sqrt_zero, Function.comp_def] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
    have harg0 : Tendsto (fun Δ ↦ muBarA Δ p * c) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa [zero_mul] using hμ0.mul_const c, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with Δ hΔ
      exact mul_ne_zero (muBarA_ne_zero hΔ hp) hc
    have hev : (fun Δ ↦ (c * p) * (Real.sin (muBarA Δ p * c) / (muBarA Δ p * c))) =ᶠ[𝓝[>] 0]
        fun Δ ↦ polyTermA Δ c p := by
      filter_upwards [self_mem_nhdsWithin] with Δ hΔ
      have hμ := muBarA_ne_zero hΔ hp; rw [polyTermA_def]; field_simp [hμ, hc]
    simpa [mul_one, Function.comp_def] using
      ((Real.tendsto_sin_div_nhdsNE_zero.comp harg0).const_mul (c * p)).congr' hev

/-- Classical limit `Δ → 0⁺` of `effectiveHamiltonianA ωBD γ Δ z` when `∀ i, 0 < p_i`. -/
theorem tendsto_effectiveHamiltonianA_nhdsGT_zero (ωBD γ : ℝ) {z : BianchiIMatterPhaseSpace}
    (hp : ∀ i, 0 < coordArea i z.1) :
    let c := fun i ↦ coordConn i z.1; let p := fun i ↦ coordArea i z.1
    let φ := coordPhi z.1; let πφ := coordPiPhi z.1
    Tendsto (fun Δ ↦ effectiveHamiltonianA ωBD γ Δ z) (𝓝[>] (0 : ℝ))
      (𝓝 (-(1 / (γ ^ 2 * φ)) *
          (c 0 * p 0 * (c 1 * p 1) + c 1 * p 1 * (c 2 * p 2) + c 0 * p 0 * (c 2 * p 2)) +
        (1 / ((3 + 2 * ωBD) * γ ^ 2 * φ)) *
          (c 0 * p 0 + c 1 * p 1 + c 2 * p 2 + γ * πφ * φ) ^ 2 +
        coordPiMatterPhi z ^ 2 / 2)) := by
  have hg0 := tendsto_polyTermA_nhdsGT_zero (coordConn 0 z.1) (hp 0)
  have hg1 := tendsto_polyTermA_nhdsGT_zero (coordConn 1 z.1) (hp 1)
  have hg2 := tendsto_polyTermA_nhdsGT_zero (coordConn 2 z.1) (hp 2)
  have h1 := ((hg0.mul hg1).add (hg1.mul hg2)).add (hg0.mul hg2)
  have h2 := ((((hg0.add hg1).add hg2).add
      (tendsto_const_nhds (x := γ * coordPiPhi z.1 * coordPhi z.1))).pow 2).const_mul
    (1 / ((3 + 2 * ωBD) * γ ^ 2 * coordPhi z.1))
  have hlim := ((h1.const_mul (-(1 / (γ ^ 2 * coordPhi z.1)))).add h2).add
    (tendsto_const_nhds (x := coordPiMatterPhi z ^ 2 / 2))
  simpa only [effectiveHamiltonianA_def] using hlim

/-- Under `γ ≠ 0`, `3 + 2ω ≠ 0`, `φ ≠ 0`, `∀ i, 0 < p_i`, the `Δ → 0⁺` limit of
`effectiveHamiltonianA` equals `bianchiISmearedHamiltonian` (with `N = √(p₀ p₁ p₂)`) plus
`P_Φ² / 2`. -/
theorem tendsto_effectiveHamiltonianA_nhdsGT_zero_eq_smeared {ωBD γ : ℝ}
    {z : BianchiIMatterPhaseSpace} (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0) (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ i, 0 < coordArea i z.1) :
    let c := fun i ↦ coordConn i z.1; let p := fun i ↦ coordArea i z.1
    let N := Real.sqrt (p 0 * p 1 * p 2)
    Tendsto (fun Δ ↦ effectiveHamiltonianA ωBD γ Δ z) (𝓝[>] (0 : ℝ))
      (𝓝 (bianchiISmearedHamiltonian ωBD γ N (coordPhi z.1) (coordPiPhi z.1) c p +
        coordPiMatterPhi z ^ 2 / 2)) := by
  have hlim := tendsto_effectiveHamiltonianA_nhdsGT_zero ωBD γ hp; dsimp only at hlim
  have hsqrt0 : Real.sqrt (coordArea 0 z.1 * coordArea 1 z.1 * coordArea 2 z.1) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (mul_pos (hp 0) (hp 1)) (hp 2))).ne'
  have hlimEq :
      (-(1 / (γ ^ 2 * coordPhi z.1)) *
          (coordConn 0 z.1 * coordArea 0 z.1 * (coordConn 1 z.1 * coordArea 1 z.1) +
            coordConn 1 z.1 * coordArea 1 z.1 * (coordConn 2 z.1 * coordArea 2 z.1) +
            coordConn 0 z.1 * coordArea 0 z.1 * (coordConn 2 z.1 * coordArea 2 z.1)) +
        (1 / ((3 + 2 * ωBD) * γ ^ 2 * coordPhi z.1)) *
          (coordConn 0 z.1 * coordArea 0 z.1 + coordConn 1 z.1 * coordArea 1 z.1 +
            coordConn 2 z.1 * coordArea 2 z.1 + γ * coordPiPhi z.1 * coordPhi z.1) ^ 2 +
        coordPiMatterPhi z ^ 2 / 2) =
      bianchiISmearedHamiltonian ωBD γ
        (Real.sqrt (coordArea 0 z.1 * coordArea 1 z.1 * coordArea 2 z.1))
        (coordPhi z.1) (coordPiPhi z.1) (fun i ↦ coordConn i z.1) (fun i ↦ coordArea i z.1) +
        coordPiMatterPhi z ^ 2 / 2 := by
    rw [bianchiISmearedHamiltonian_def]; field_simp [hγ, hβ, hφ, hsqrt0]; ring
  dsimp only; rwa [hlimEq] at hlim

/-- Large-volume limit `p → +∞` of `μ̄_A(Δ, p) → 0` for `0 ≤ Δ`. -/
theorem tendsto_muBarA_atTop {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Tendsto (fun p ↦ muBarA Δ p) atTop (𝓝 0) := by
  have hsqrt : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 1 ^ 2, fun p hp ↦
      le_trans (le_max_left b 1)
        ((Real.le_sqrt' (lt_of_lt_of_le zero_lt_one (le_max_right b 1))).mpr hp)⟩
  simp_rw [muBarA_eq_sqrt_div_sqrt hΔ]
  exact tendsto_const_nhds.div_atTop hsqrt

/-- Large-volume limit `p → +∞` of `polyTermA Δ c p / p → c` for `Δ > 0`. -/
theorem tendsto_polyTermA_div_atTop {Δ : ℝ} (hΔ : 0 < Δ) (c : ℝ) :
    Tendsto (fun p ↦ polyTermA Δ c p / p) atTop (𝓝 c) := by
  by_cases hc : c = 0
  · subst hc; simp only [polyTermA_def, mul_zero, Real.sin_zero, zero_div]; exact tendsto_const_nhds
  · have harg0 : Tendsto (fun p ↦ muBarA Δ p * c) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa [zero_mul] using (tendsto_muBarA_atTop hΔ.le).mul_const c, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
      exact mul_ne_zero (muBarA_ne_zero hΔ hp) hc
    have hev : (fun p ↦ c * (Real.sin (muBarA Δ p * c) / (muBarA Δ p * c))) =ᶠ[atTop]
        fun p ↦ polyTermA Δ c p / p := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
      have hμ := muBarA_ne_zero hΔ hp; rw [polyTermA_def]; field_simp [hμ, hp.ne', hc]
    simpa [mul_one, Function.comp_def] using
      ((Real.tendsto_sin_div_nhdsNE_zero.comp harg0).const_mul c).congr' hev

/-- Massless scalar matter energy density `ρ = P_Φ² / (2 p₁ p₂ p₃)` (`Eq. 4.4`). -/
@[nolint defsWithUnderscore]
noncomputable def matterEnergyDensity (PPhi : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  PPhi ^ 2 / (2 * p 0 * p 1 * p 2)

theorem matterEnergyDensity_def (PPhi : ℝ) (p : Fin 3 → ℝ) :
    matterEnergyDensity PPhi p = PPhi ^ 2 / (2 * p 0 * p 1 * p 2) := by
  unfold matterEnergyDensity; rfl

/-- Nonnegativity of `matterEnergyDensity` whenever `0 ≤ p₀ p₁ p₂`. -/
theorem matterEnergyDensity_nonneg {PPhi : ℝ} {p : Fin 3 → ℝ} (hp : 0 ≤ p 0 * p 1 * p 2) :
    0 ≤ matterEnergyDensity PPhi p := by
  rw [matterEnergyDensity_def]; have hden : 0 ≤ 2 * p 0 * p 1 * p 2 := by nlinarith
  exact div_nonneg (sq_nonneg PPhi) hden

private lemma hasDerivAt_const_mul_inv {c x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ c * s⁻¹) (-(c / x ^ 2)) x := by
  convert (hasDerivAt_inv hx).const_mul c using 1; ring

/-- Derivative of `s ↦ matterEnergyDensity PPhi (Function.update p i s)` at `p i ≠ 0`. -/
theorem hasDerivAt_matterEnergyDensity_update (PPhi : ℝ) {p : Fin 3 → ℝ}
    (hp : ∀ j, p j ≠ 0) (i : Fin 3) :
    HasDerivAt (fun s ↦ matterEnergyDensity PPhi (Function.update p i s))
      (-(matterEnergyDensity PPhi p / p i)) (p i) := by
  fin_cases i
  · have heq : (fun s ↦ matterEnergyDensity PPhi (Function.update p 0 s)) =
        fun s ↦ (PPhi ^ 2 / (2 * p 1 * p 2)) * s⁻¹ := by
      ext s; simp [matterEnergyDensity_def]; ring
    rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, heq]
    convert hasDerivAt_const_mul_inv (c := PPhi ^ 2 / (2 * p 1 * p 2)) (hp 0) using 1
    rw [matterEnergyDensity_def]; field_simp [hp 0, hp 1, hp 2]
  · have heq : (fun s ↦ matterEnergyDensity PPhi (Function.update p 1 s)) =
        fun s ↦ (PPhi ^ 2 / (2 * p 0 * p 2)) * s⁻¹ := by
      ext s; simp [matterEnergyDensity_def]; ring
    rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, heq]
    convert hasDerivAt_const_mul_inv (c := PPhi ^ 2 / (2 * p 0 * p 2)) (hp 1) using 1
    rw [matterEnergyDensity_def]; field_simp [hp 0, hp 1, hp 2]
  · have heq : (fun s ↦ matterEnergyDensity PPhi (Function.update p 2 s)) =
        fun s ↦ (PPhi ^ 2 / (2 * p 0 * p 1)) * s⁻¹ := by
      ext s; simp [matterEnergyDensity_def]; ring
    rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, heq]
    convert hasDerivAt_const_mul_inv (c := PPhi ^ 2 / (2 * p 0 * p 1)) (hp 2) using 1
    rw [matterEnergyDensity_def]; field_simp [hp 0, hp 1, hp 2]

/-- Homogeneous Euler identity `ρ + p_I ∂ρ/∂p_I = 0` (`Eq. 4.16`). -/
theorem matterEnergyDensity_euler_identity (PPhi : ℝ) {p : Fin 3 → ℝ}
    (hp : ∀ j, p j ≠ 0) (i : Fin 3) :
    matterEnergyDensity PPhi p +
      p i * deriv (fun s ↦ matterEnergyDensity PPhi (Function.update p i s)) (p i) = 0 := by
  rw [(hasDerivAt_matterEnergyDensity_update PPhi hp i).deriv]; field_simp [hp i]; ring

/-! ### 2. Fréchet Derivative, Hamiltonian Vector Field, and Quantum EOMs -/

private noncomputable def bianchi11 : BianchiIMatterPhaseSpace →L[ℝ]
    EuclideanSpace ℝ (Fin 3) × StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (ContinuousLinearMap.fst ℝ
    (EuclideanSpace ℝ (Fin 3) × StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
    (ℝ × StrongDual ℝ ℝ)).comp (ContinuousLinearMap.fst ℝ BianchiIPhaseSpace (ℝ × StrongDual ℝ ℝ))

private noncomputable def bianchi12 : BianchiIMatterPhaseSpace →L[ℝ] ℝ × StrongDual ℝ ℝ :=
  (ContinuousLinearMap.snd ℝ
    (EuclideanSpace ℝ (Fin 3) × StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
    (ℝ × StrongDual ℝ ℝ)).comp (ContinuousLinearMap.fst ℝ BianchiIPhaseSpace (ℝ × StrongDual ℝ ℝ))

private noncomputable def connM (i : Fin 3) : BianchiIMatterPhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
    (StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))).comp bianchi11)

private noncomputable def areaM (i : Fin 3) : BianchiIMatterPhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
      (StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))).comp bianchi11)

private noncomputable def phiM : BianchiIMatterPhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (StrongDual ℝ ℝ)).comp bianchi12

private noncomputable def piPhiM : BianchiIMatterPhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (StrongDual ℝ ℝ)).comp bianchi12)

private noncomputable def piMatterPhiM : BianchiIMatterPhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp ((ContinuousLinearMap.snd ℝ ℝ (StrongDual ℝ ℝ)).comp
    (ContinuousLinearMap.snd ℝ BianchiIPhaseSpace (ℝ × StrongDual ℝ ℝ)))

private lemma connM_apply (i : Fin 3) (z : BianchiIMatterPhaseSpace) :
    connM i z = coordConn i z.1 := by simp [connM, bianchi11]

private lemma areaM_apply (i : Fin 3) (z : BianchiIMatterPhaseSpace) :
    areaM i z = coordArea i z.1 := by simp [areaM, bianchi11]

private lemma phiM_apply (z : BianchiIMatterPhaseSpace) :
    phiM z = coordPhi z.1 := by simp [phiM, bianchi12]

private lemma piPhiM_apply (z : BianchiIMatterPhaseSpace) :
    piPhiM z = coordPiPhi z.1 := by simp [piPhiM, bianchi12]

private lemma piMatterPhiM_apply (z : BianchiIMatterPhaseSpace) :
    piMatterPhiM z = coordPiMatterPhi z := by simp [piMatterPhiM]

private lemma hasDerivAt_mul_sqrt {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun x : ℝ ↦ x * Real.sqrt x) ((3 / 2 : ℝ) * Real.sqrt p) p := by
  have hsqrtp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  refine ((hasDerivAt_id p).mul (Real.hasDerivAt_sqrt hp.ne')).congr_deriv ?_
  rw [id, one_mul]; field_simp [hsqrtp]; rw [Real.sq_sqrt hp.le]; ring

private lemma hasDerivAt_inv_sqrt {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (-(1 / (2 * p * Real.sqrt p))) p := by
  have hsqrtp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  refine ((hasDerivAt_inv hsqrtp).comp p (Real.hasDerivAt_sqrt hp.ne')).congr_deriv ?_
  field_simp [hsqrtp]; rw [Real.sq_sqrt hp.le]

private lemma hasFDerivAt_polyTermA_phaseSpace {Δ : ℝ} (hΔ : 0 < Δ) (i : Fin 3)
    {z : BianchiIMatterPhaseSpace} (hp : 0 < coordArea i z.1) :
    let c := coordConn i z.1; let p := coordArea i z.1
    HasFDerivAt (fun x : BianchiIMatterPhaseSpace ↦ polyTermA Δ (coordConn i x.1) (coordArea i x.1))
      ((p * Real.cos (muBarA Δ p * c)) • connM i +
        ((3 / 2 : ℝ) * (Real.sin (muBarA Δ p * c) / muBarA Δ p) -
          (c / 2) * Real.cos (muBarA Δ p * c)) • areaM i) z := by
  have hc : HasFDerivAt (fun x : BianchiIMatterPhaseSpace ↦ coordConn i x.1) (connM i) z := by
    rw [show (fun x : BianchiIMatterPhaseSpace ↦ coordConn i x.1) = fun x ↦ connM i x from
      funext fun x ↦ (connM_apply i x).symm]
    exact (connM i).hasFDerivAt
  have hpF : HasFDerivAt (fun x : BianchiIMatterPhaseSpace ↦ coordArea i x.1) (areaM i) z := by
    rw [show (fun x : BianchiIMatterPhaseSpace ↦ coordArea i x.1) = fun x ↦ areaM i x from
      funext fun x ↦ (areaM_apply i x).symm]
    exact (areaM i).hasFDerivAt
  have hsqrtΔ : Real.sqrt Δ ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  have hsqrtp : Real.sqrt (coordArea i z.1) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hpre := ((hasDerivAt_mul_sqrt hp).comp_hasFDerivAt z hpF).const_mul (Real.sqrt Δ)⁻¹
  have harg := (hc.mul ((hasDerivAt_inv_sqrt hp).comp_hasFDerivAt z hpF)).const_mul (Real.sqrt Δ)
  have hev : (fun x : BianchiIMatterPhaseSpace ↦
      polyTermA Δ (coordConn i x.1) (coordArea i x.1)) =ᶠ[𝓝 z]
      fun x ↦ ((Real.sqrt Δ)⁻¹ * (coordArea i x.1 * Real.sqrt (coordArea i x.1))) *
        Real.sin (Real.sqrt Δ * (coordConn i x.1 * (Real.sqrt (coordArea i x.1))⁻¹)) := by
    have hcont : Continuous fun x : BianchiIMatterPhaseSpace ↦ coordArea i x.1 := by
      rw [show (fun x : BianchiIMatterPhaseSpace ↦ coordArea i x.1) = fun x ↦ areaM i x from
        funext fun x ↦ (areaM_apply i x).symm]
      exact (areaM i).continuous
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hp] with x hx
    have hsx : Real.sqrt (coordArea i x.1) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    rw [polyTermA_def, muBarA_eq_sqrt_div_sqrt hΔ.le (coordArea i x.1),
      show (Real.sqrt Δ / Real.sqrt (coordArea i x.1)) * coordConn i x.1 =
        Real.sqrt Δ * (coordConn i x.1 * (Real.sqrt (coordArea i x.1))⁻¹) by ring]
    field_simp [hsqrtΔ, hsx]
  refine ((hpre.mul harg.sin).congr_of_eventuallyEq hev).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  dsimp only [Function.comp_def, Pi.mul_apply]
  simp only [add_apply, smul_apply, smul_eq_mul, connM_apply, areaM_apply]
  rw [muBarA_eq_sqrt_div_sqrt hΔ.le (coordArea i z.1),
    show (Real.sqrt Δ / Real.sqrt (coordArea i z.1)) * coordConn i z.1 =
      Real.sqrt Δ * (coordConn i z.1 * (Real.sqrt (coordArea i z.1))⁻¹) by ring]
  field_simp [hsqrtΔ, hsqrtp, hp.ne']; ring

private noncomputable def hamConnCoeff (ωBD γ Δ : ℝ) (z : BianchiIMatterPhaseSpace)
    (i : Fin 3) : ℝ :=
  let g := fun j ↦ polyTermA Δ (coordConn j z.1) (coordArea j z.1)
  let sG := g 0 + g 1 + g 2; let θ := sG + γ * coordPiPhi z.1 * coordPhi z.1
  (-(1 / (γ ^ 2 * coordPhi z.1))) * ((sG - g i) - (2 / (3 + 2 * ωBD)) * θ) *
    (coordArea i z.1 * Real.cos (muBarA Δ (coordArea i z.1) * coordConn i z.1))

private noncomputable def hamAreaCoeff (ωBD γ Δ : ℝ) (z : BianchiIMatterPhaseSpace)
    (i : Fin 3) : ℝ :=
  let g := fun j ↦ polyTermA Δ (coordConn j z.1) (coordArea j z.1)
  let sG := g 0 + g 1 + g 2; let θ := sG + γ * coordPiPhi z.1 * coordPhi z.1
  let c := coordConn i z.1; let p := coordArea i z.1
  (-(1 / (γ ^ 2 * coordPhi z.1))) * ((sG - g i) - (2 / (3 + 2 * ωBD)) * θ) *
    ((3 / 2 : ℝ) * (Real.sin (muBarA Δ p * c) / muBarA Δ p) - (c / 2) * Real.cos (muBarA Δ p * c))

private noncomputable def hamPhiCoeff (ωBD γ Δ : ℝ) (z : BianchiIMatterPhaseSpace) : ℝ :=
  let g := fun j ↦ polyTermA Δ (coordConn j z.1) (coordArea j z.1); let sG := g 0 + g 1 + g 2
  (1 / (γ ^ 2 * coordPhi z.1 ^ 2)) * ((g 0 * g 1 + g 1 * g 2 + g 0 * g 2) +
    (γ * coordPiPhi z.1 * coordPhi z.1) ^ 2 / (3 + 2 * ωBD) - sG ^ 2 / (3 + 2 * ωBD))

private noncomputable def hamPiPhiCoeff (ωBD γ Δ : ℝ) (z : BianchiIMatterPhaseSpace) : ℝ :=
  let g := fun j ↦ polyTermA Δ (coordConn j z.1) (coordArea j z.1)
  (2 / (γ * (3 + 2 * ωBD))) * (g 0 + g 1 + g 2 + γ * coordPiPhi z.1 * coordPhi z.1)

/-- Explicit Fréchet derivative 1-form `dC_eff(z)` of `effectiveHamiltonianA ωBD γ Δ` at `z`. -/
@[nolint defsWithUnderscore]
noncomputable def effectiveHamiltonianADeriv (ωBD γ Δ : ℝ) (z : BianchiIMatterPhaseSpace) :
    BianchiIMatterPhaseSpace →L[ℝ] ℝ :=
  (∑ i : Fin 3, (hamConnCoeff ωBD γ Δ z i • connM i + hamAreaCoeff ωBD γ Δ z i • areaM i)) +
    hamPhiCoeff ωBD γ Δ z • phiM + hamPiPhiCoeff ωBD γ Δ z • piPhiM +
    coordPiMatterPhi z • piMatterPhiM

theorem effectiveHamiltonianADeriv_apply (ωBD γ Δ : ℝ) (z v : BianchiIMatterPhaseSpace) :
    let g := fun j ↦ polyTermA Δ (coordConn j z.1) (coordArea j z.1)
    let sG := g 0 + g 1 + g 2; let θ := sG + γ * coordPiPhi z.1 * coordPhi z.1
    effectiveHamiltonianADeriv ωBD γ Δ z v =
      (∑ i : Fin 3,
        ((-(1 / (γ ^ 2 * coordPhi z.1)) * ((sG - g i) - (2 / (3 + 2 * ωBD)) * θ) *
            (coordArea i z.1 * Real.cos (muBarA Δ (coordArea i z.1) * coordConn i z.1))) *
            coordConn i v.1 +
          (-(1 / (γ ^ 2 * coordPhi z.1)) * ((sG - g i) - (2 / (3 + 2 * ωBD)) * θ) *
            ((3 / 2 : ℝ) * (Real.sin (muBarA Δ (coordArea i z.1) * coordConn i z.1) /
                muBarA Δ (coordArea i z.1)) -
              (coordConn i z.1 / 2) *
                Real.cos (muBarA Δ (coordArea i z.1) * coordConn i z.1))) *
            coordArea i v.1)) +
        ((1 / (γ ^ 2 * coordPhi z.1 ^ 2)) * ((g 0 * g 1 + g 1 * g 2 + g 0 * g 2) +
            (γ * coordPiPhi z.1 * coordPhi z.1) ^ 2 / (3 + 2 * ωBD) - sG ^ 2 / (3 + 2 * ωBD))) *
          coordPhi v.1 +
        ((2 / (γ * (3 + 2 * ωBD))) * θ) * coordPiPhi v.1 +
        coordPiMatterPhi z * coordPiMatterPhi v := by
  unfold effectiveHamiltonianADeriv; dsimp only
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, connM_apply, areaM_apply, phiM_apply,
    piPhiM_apply, piMatterPhiM_apply, hamConnCoeff, hamAreaCoeff, hamPhiCoeff, hamPiPhiCoeff]

/-- Explicit Fréchet differentiability of `effectiveHamiltonianA ωBD γ Δ` on the regular locus. -/
theorem hasFDerivAt_effectiveHamiltonianA {ωBD γ Δ : ℝ} {z : BianchiIMatterPhaseSpace}
    (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0) (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ i, 0 < coordArea i z.1) :
    HasFDerivAt (effectiveHamiltonianA ωBD γ Δ) (effectiveHamiltonianADeriv ωBD γ Δ z) z := by
  have hg0 := hasFDerivAt_polyTermA_phaseSpace hΔ 0 (hp 0)
  have hg1 := hasFDerivAt_polyTermA_phaseSpace hΔ 1 (hp 1)
  have hg2 := hasFDerivAt_polyTermA_phaseSpace hΔ 2 (hp 2)
  have hphiF : HasFDerivAt (fun x : BianchiIMatterPhaseSpace ↦ coordPhi x.1) phiM z := by
    rw [show (fun x : BianchiIMatterPhaseSpace ↦ coordPhi x.1) = fun x ↦ phiM x from
      funext fun x ↦ (phiM_apply x).symm]; exact phiM.hasFDerivAt
  have hpiPhiF : HasFDerivAt (fun x : BianchiIMatterPhaseSpace ↦ coordPiPhi x.1) piPhiM z := by
    rw [show (fun x : BianchiIMatterPhaseSpace ↦ coordPiPhi x.1) = fun x ↦ piPhiM x from
      funext fun x ↦ (piPhiM_apply x).symm]; exact piPhiM.hasFDerivAt
  have hpMatterF : HasFDerivAt coordPiMatterPhi piMatterPhiM z := by
    rw [show coordPiMatterPhi = fun x ↦ piMatterPhiM x from
      funext fun x ↦ (piMatterPhiM_apply x).symm]; exact piMatterPhiM.hasFDerivAt
  have hinvPhi := (hasDerivAt_inv hφ).comp_hasFDerivAt z hphiF
  have hA := ((hg0.mul hg1).add (hg1.mul hg2)).add (hg0.mul hg2)
  have hθ := ((hg0.add hg1).add hg2).add ((hpiPhiF.mul hphiF).const_mul γ)
  have hsum := (((hinvPhi.mul hA).const_mul (-(1 / γ ^ 2))).add
    ((hinvPhi.mul (hθ.pow 2)).const_mul (1 / ((3 + 2 * ωBD) * γ ^ 2)))).add
    ((hpMatterF.pow 2).const_mul (1 / 2 : ℝ))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  · dsimp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    rw [effectiveHamiltonianA_def]; simp only [one_div, mul_inv_rev]; ring
  · rw [effectiveHamiltonianADeriv_apply]
    dsimp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    simp only [add_apply, smul_apply, smul_eq_mul, connM_apply, areaM_apply, phiM_apply,
      piPhiM_apply, piMatterPhiM_apply, Fin.sum_univ_three]
    field_simp [hγ, hβ, hφ]; ring

/-- Differentiability of `effectiveHamiltonianA ωBD γ Δ` on the regular locus. -/
theorem differentiableAt_effectiveHamiltonianA {ωBD γ Δ : ℝ} {z : BianchiIMatterPhaseSpace}
    (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0) (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ i, 0 < coordArea i z.1) :
    DifferentiableAt ℝ (effectiveHamiltonianA ωBD γ Δ) z :=
  (hasFDerivAt_effectiveHamiltonianA hΔ hγ hβ hφ hp).differentiableAt

private noncomputable def phaseSpaceVec (γ : ℝ) (dc dp : Fin 3 → ℝ)
    (dphi dpiPhi dPhi dPiPhi : ℝ) : BianchiIMatterPhaseSpace :=
  (((WithLp.toLp 2 (fun i ↦ γ * dp i),
      ∑ i : Fin 3, (-(γ * dc i)) • EuclideanSpace.proj i),
    (dpiPhi, (-dphi) • ContinuousLinearMap.id ℝ ℝ)),
   (dPiPhi, (-dPhi) • ContinuousLinearMap.id ℝ ℝ))

private lemma dual_real_apply (f : StrongDual ℝ ℝ) (x : ℝ) : f x = x * f 1 := by
  simpa [smul_eq_mul] using map_smul f x (1 : ℝ)

private lemma toLp_eq_sum_basis (f : Fin 3 → ℝ) :
    WithLp.toLp 2 f = ∑ i : Fin 3, f i • EuclideanSpace.basisFun (Fin 3) ℝ i := by
  ext j; fin_cases j <;> simp [Fin.sum_univ_three, EuclideanSpace.basisFun_apply]

private lemma hamiltonianVectorField_eq_phaseSpaceVec {γ : ℝ} (hγ : γ ≠ 0)
    {H : BianchiIMatterPhaseSpace → ℝ} {L : BianchiIMatterPhaseSpace →L[ℝ] ℝ}
    {z : BianchiIMatterPhaseSpace} (hH : HasFDerivAt H L z)
    (dc dp : Fin 3 → ℝ) (dphi dpiPhi dPhi dPiPhi : ℝ)
    (hL : ∀ v : BianchiIMatterPhaseSpace,
      L v = (∑ i : Fin 3, (dc i * coordConn i v.1 + dp i * coordArea i v.1)) +
        dphi * coordPhi v.1 + dpiPhi * coordPiPhi v.1 +
        dPhi * coordMatterPhi v + dPiPhi * coordPiMatterPhi v) :
    (bianchiIMatterSymplecticForm hγ).hamiltonianVectorField H z =
      phaseSpaceVec γ dc dp dphi dpiPhi dPhi dPiPhi := by
  symm; rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]; intro v
  rw [hH.fderiv, hL v, bianchiIMatterSymplecticForm_apply hγ, bianchiISymplecticForm_apply hγ]
  have h1 : v.1.1.2 (WithLp.toLp 2 (fun i ↦ γ * dp i)) =
      ∑ i : Fin 3, γ * dp i * coordArea i v.1 := by
    rw [toLp_eq_sum_basis, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, coordArea_apply]
  have h2 : (∑ i : Fin 3, (-(γ * dc i)) • EuclideanSpace.proj i) v.1.1.1 =
      ∑ i : Fin 3, -(γ * dc i) * coordConn i v.1 := by
    simp only [sum_apply, smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply,
      coordConn_apply]
  have h3 : v.1.2.2 dpiPhi = dpiPhi * coordPiPhi v.1 := by rw [dual_real_apply, coordPiPhi_apply]
  have h4 : ((-dphi) • ContinuousLinearMap.id ℝ ℝ) v.1.2.1 = -(dphi * coordPhi v.1) := by
    simp [smul_eq_mul, coordPhi_apply]
  have h5 : v.2.2 dPiPhi = dPiPhi * coordPiMatterPhi v := by
    rw [dual_real_apply, coordPiMatterPhi_apply]
  have h6 : ((-dPhi) • ContinuousLinearMap.id ℝ ℝ) v.2.1 = -(dPhi * coordMatterPhi v) := by
    simp [smul_eq_mul, coordMatterPhi_apply]
  change γ⁻¹ * (v.1.1.2 (WithLp.toLp 2 (fun i ↦ γ * dp i)) -
      (∑ i : Fin 3, (-(γ * dc i)) • EuclideanSpace.proj i) v.1.1.1) +
      (v.1.2.2 dpiPhi - ((-dphi) • ContinuousLinearMap.id ℝ ℝ) v.1.2.1) +
      (v.2.2 dPiPhi - ((-dPhi) • ContinuousLinearMap.id ℝ ℝ) v.2.1) = _
  rw [h1, h2, h3, h4, h5, h6]; simp only [Fin.sum_univ_three]; field_simp [hγ]; ring

private lemma fderiv_conn_fst (i : Fin 3) (z v : BianchiIMatterPhaseSpace) :
    fderiv ℝ (fun x : BianchiIMatterPhaseSpace ↦ coordConn i x.1) z v = coordConn i v.1 := by
  rw [show (fun x : BianchiIMatterPhaseSpace ↦ coordConn i x.1) = fun x ↦ connM i x from
    funext fun x ↦ (connM_apply i x).symm, ContinuousLinearMap.fderiv, connM_apply]

private lemma fderiv_area_fst (i : Fin 3) (z v : BianchiIMatterPhaseSpace) :
    fderiv ℝ (fun x : BianchiIMatterPhaseSpace ↦ coordArea i x.1) z v = coordArea i v.1 := by
  rw [show (fun x : BianchiIMatterPhaseSpace ↦ coordArea i x.1) = fun x ↦ areaM i x from
    funext fun x ↦ (areaM_apply i x).symm, ContinuousLinearMap.fderiv, areaM_apply]

private lemma fderiv_phi_fst (z v : BianchiIMatterPhaseSpace) :
    fderiv ℝ (fun x : BianchiIMatterPhaseSpace ↦ coordPhi x.1) z v = coordPhi v.1 := by
  rw [show (fun x : BianchiIMatterPhaseSpace ↦ coordPhi x.1) = fun x ↦ phiM x from
    funext fun x ↦ (phiM_apply x).symm, ContinuousLinearMap.fderiv, phiM_apply]

private lemma fderiv_piPhi_fst (z v : BianchiIMatterPhaseSpace) :
    fderiv ℝ (fun x : BianchiIMatterPhaseSpace ↦ coordPiPhi x.1) z v = coordPiPhi v.1 := by
  rw [show (fun x : BianchiIMatterPhaseSpace ↦ coordPiPhi x.1) = fun x ↦ piPhiM x from
    funext fun x ↦ (piPhiM_apply x).symm, ContinuousLinearMap.fderiv, piPhiM_apply]

/-- Explicit Hamiltonian vector field `X_{C_eff}(z)` of `effectiveHamiltonianA` on
`BianchiIMatterPhaseSpace`. -/
theorem hamiltonianVectorField_effectiveHamiltonianA {ωBD γ Δ : ℝ} {z : BianchiIMatterPhaseSpace}
    (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0) (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ i, 0 < coordArea i z.1) :
    let c := fun m ↦ coordConn m z.1; let p := fun m ↦ coordArea m z.1
    let g := fun m ↦ polyTermA Δ (c m) (p m)
    let φ := coordPhi z.1; let πφ := coordPiPhi z.1
    let sG := g 0 + g 1 + g 2; let θ := sG + γ * πφ * φ
    let X := (bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
      (effectiveHamiltonianA ωBD γ Δ) z
    (∀ i, coordConn i X.1 = -(1 / (γ * φ)) * ((sG - g i) - (2 / (3 + 2 * ωBD)) * θ) *
        ((3 / 2 : ℝ) * (Real.sin (muBarA Δ (p i) * c i) / muBarA Δ (p i)) -
          (c i / 2) * Real.cos (muBarA Δ (p i) * c i))) ∧
      (∀ i, coordArea i X.1 = (p i / (γ * φ)) * Real.cos (muBarA Δ (p i) * c i) *
          ((sG - g i) - (2 / (3 + 2 * ωBD)) * θ)) ∧
      coordPhi X.1 = (2 / (γ * (3 + 2 * ωBD))) * θ ∧
      coordPiPhi X.1 = -(1 / (γ ^ 2 * φ ^ 2)) *
        (g 0 * g 1 + g 1 * g 2 + g 0 * g 2 + (γ * πφ * φ) ^ 2 / (3 + 2 * ωBD) -
          sG ^ 2 / (3 + 2 * ωBD)) ∧
      coordMatterPhi X = coordPiMatterPhi z ∧ coordPiMatterPhi X = 0 := by
  have hX := hamiltonianVectorField_eq_phaseSpaceVec hγ
    (hasFDerivAt_effectiveHamiltonianA hΔ hγ hβ hφ hp)
    (hamConnCoeff ωBD γ Δ z) (hamAreaCoeff ωBD γ Δ z) (hamPhiCoeff ωBD γ Δ z)
    (hamPiPhiCoeff ωBD γ Δ z) 0 (coordPiMatterPhi z) fun v ↦ by
      rw [effectiveHamiltonianADeriv_apply]
      simp only [hamConnCoeff, hamAreaCoeff, hamPhiCoeff, hamPiPhiCoeff]; ring
  dsimp only; rw [hX]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_, ?_⟩
  · simp only [phaseSpaceVec, coordConn_apply, hamAreaCoeff]; field_simp [hγ]
  · rw [coordArea_apply]
    change (∑ j : Fin 3, (-(γ * hamConnCoeff ωBD γ Δ z j)) • EuclideanSpace.proj j)
        (EuclideanSpace.basisFun (Fin 3) ℝ i) = _
    simp only [sum_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hamConnCoeff]
    field_simp [hγ]
  · simp [phaseSpaceVec, hamPiPhiCoeff]
  · simp [phaseSpaceVec, hamPhiCoeff]
  · simp [phaseSpaceVec]
  · simp [phaseSpaceVec]

private lemma sum_erase_eq_sub {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (g : Fin 3 → ℝ) : g 0 + g 1 + g 2 - g i = g j + g k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring

private lemma sum_three_perm {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (g : Fin 3 → ℝ) : g 0 + g 1 + g 2 = g i + g j + g k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring

/-- Conservation of the massless scalar matter momentum: `P_Φ' = {P_Φ, C_eff} = 0` (`Eq. 4.5`).
-/
theorem poissonBracket_piMatterPhi_effectiveHamiltonianA {ωBD γ Δ : ℝ}
    {z : BianchiIMatterPhaseSpace} (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0)
    (hφ : coordPhi z.1 ≠ 0) (hp : ∀ i, 0 < coordArea i z.1) :
    (bianchiIMatterSymplecticForm hγ).poissonBracket coordPiMatterPhi
      (effectiveHamiltonianA ωBD γ Δ) z = 0 := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_coordPiMatterPhi_apply,
    ← coordPiMatterPhi_apply]
  exact (hamiltonianVectorField_effectiveHamiltonianA hΔ hγ hβ hφ hp).2.2.2.2.2

/-- Massless scalar field equation of motion: `Φ' = {Φ, C_eff} = P_Φ`. -/
theorem poissonBracket_matterPhi_effectiveHamiltonianA {ωBD γ Δ : ℝ}
    {z : BianchiIMatterPhaseSpace} (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0)
    (hφ : coordPhi z.1 ≠ 0) (hp : ∀ i, 0 < coordArea i z.1) :
    (bianchiIMatterSymplecticForm hγ).poissonBracket coordMatterPhi
      (effectiveHamiltonianA ωBD γ Δ) z = coordPiMatterPhi z := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_coordMatterPhi_apply,
    ← coordMatterPhi_apply]
  exact (hamiltonianVectorField_effectiveHamiltonianA hΔ hγ hβ hφ hp).2.2.2.2.1

/-- Quantum-corrected Hamilton equation `c̃_I' = {c̃_I, C_eff}` (`Eq. 4.6`). -/
theorem poissonBracket_conn_effectiveHamiltonianA {ωBD γ Δ : ℝ} {z : BianchiIMatterPhaseSpace}
    (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0) (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ m, 0 < coordArea m z.1) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    let c := fun m ↦ coordConn m z.1; let p := fun m ↦ coordArea m z.1
    let g := fun m ↦ polyTermA Δ (c m) (p m)
    let φ := coordPhi z.1; let πφ := coordPiPhi z.1
    (bianchiIMatterSymplecticForm hγ).poissonBracket (fun x ↦ coordConn i x.1)
        (effectiveHamiltonianA ωBD γ Δ) z =
      -(1 / (γ * φ)) *
        ((3 * Real.sin (muBarA Δ (p i) * c i) / (2 * muBarA Δ (p i)) -
            c i * Real.cos (muBarA Δ (p i) * c i) / 2) *
          (g j + g k - (2 / (3 + 2 * ωBD)) * (g i + g j + g k + γ * πφ * φ))) := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_conn_fst,
    (hamiltonianVectorField_effectiveHamiltonianA hΔ hγ hβ hφ hp).1 i]
  let g := fun m ↦ polyTermA Δ (coordConn m z.1) (coordArea m z.1)
  dsimp only; rw [sum_erase_eq_sub hij hik hjk g, sum_three_perm hij hik hjk g]; ring

/-- Equivalence of `poissonBracket_conn_effectiveHamiltonianA` with the matter-density Euler form
including `+ γ p_J p_K (ρ + p_I ∂ρ/∂p_I)` (`Eq. 4.6` + `Eq. 4.16`). -/
theorem poissonBracket_conn_effectiveHamiltonianA_euler {ωBD γ Δ : ℝ}
    {z : BianchiIMatterPhaseSpace} (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0)
    (hφ : coordPhi z.1 ≠ 0) (hp : ∀ m, 0 < coordArea m z.1) {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    let c := fun m ↦ coordConn m z.1; let p := fun m ↦ coordArea m z.1
    let g := fun m ↦ polyTermA Δ (c m) (p m)
    let φ := coordPhi z.1; let πφ := coordPiPhi z.1; let PΦ := coordPiMatterPhi z
    (bianchiIMatterSymplecticForm hγ).poissonBracket (fun x ↦ coordConn i x.1)
        (effectiveHamiltonianA ωBD γ Δ) z =
      -(1 / (γ * φ)) *
          ((3 * Real.sin (muBarA Δ (p i) * c i) / (2 * muBarA Δ (p i)) -
              c i * Real.cos (muBarA Δ (p i) * c i) / 2) *
            (g j + g k - (2 / (3 + 2 * ωBD)) * (g i + g j + g k + γ * πφ * φ))) +
        γ * p j * p k * (matterEnergyDensity PΦ p +
          p i * deriv (fun s ↦ matterEnergyDensity PΦ (Function.update p i s)) (p i)) := by
  have heul := matterEnergyDensity_euler_identity (coordPiMatterPhi z) (fun m ↦ (hp m).ne') i
  rw [poissonBracket_conn_effectiveHamiltonianA hΔ hγ hβ hφ hp hij hik hjk]
  simp only [heul, mul_zero, add_zero]

/-- Quantum-corrected Hamilton equation `p_I' = {p_I, C_eff}` (`Eq. 4.7`). -/
theorem poissonBracket_area_effectiveHamiltonianA {ωBD γ Δ : ℝ} {z : BianchiIMatterPhaseSpace}
    (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0) (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ m, 0 < coordArea m z.1) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    let c := fun m ↦ coordConn m z.1; let p := fun m ↦ coordArea m z.1
    let g := fun m ↦ polyTermA Δ (c m) (p m)
    let φ := coordPhi z.1; let πφ := coordPiPhi z.1
    (bianchiIMatterSymplecticForm hγ).poissonBracket (fun x ↦ coordArea i x.1)
        (effectiveHamiltonianA ωBD γ Δ) z =
      (p i / (φ * γ)) * Real.cos (muBarA Δ (p i) * c i) *
        (g j + g k - (2 / (3 + 2 * ωBD)) * (g i + g j + g k + γ * πφ * φ)) := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_area_fst,
    (hamiltonianVectorField_effectiveHamiltonianA hΔ hγ hβ hφ hp).2.1 i]
  let g := fun m ↦ polyTermA Δ (coordConn m z.1) (coordArea m z.1)
  dsimp only; rw [sum_erase_eq_sub hij hik hjk g, sum_three_perm hij hik hjk g]; ring

/-- Quantum-corrected Hamilton equation `φ' = {φ, C_eff}` (`Eq. 4.8`). -/
theorem poissonBracket_phi_effectiveHamiltonianA {ωBD γ Δ : ℝ} {z : BianchiIMatterPhaseSpace}
    (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0) (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ m, 0 < coordArea m z.1) :
    let g := fun m ↦ polyTermA Δ (coordConn m z.1) (coordArea m z.1)
    (bianchiIMatterSymplecticForm hγ).poissonBracket (fun x ↦ coordPhi x.1)
        (effectiveHamiltonianA ωBD γ Δ) z =
      (2 / (γ * (3 + 2 * ωBD))) * (g 0 + g 1 + g 2 + γ * coordPiPhi z.1 * coordPhi z.1) := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_phi_fst]
  exact (hamiltonianVectorField_effectiveHamiltonianA hΔ hγ hβ hφ hp).2.2.1

/-- Quantum-corrected Hamilton equation `π_φ' = {π_φ, C_eff}` (`Eq. 4.9`). -/
theorem poissonBracket_piPhi_effectiveHamiltonianA {ωBD γ Δ : ℝ} {z : BianchiIMatterPhaseSpace}
    (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0) (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ m, 0 < coordArea m z.1) :
    let g := fun m ↦ polyTermA Δ (coordConn m z.1) (coordArea m z.1)
    let φ := coordPhi z.1; let πφ := coordPiPhi z.1
    (bianchiIMatterSymplecticForm hγ).poissonBracket (fun x ↦ coordPiPhi x.1)
        (effectiveHamiltonianA ωBD γ Δ) z =
      -(1 / (γ ^ 2 * φ ^ 2)) *
        (g 0 * g 1 + g 1 * g 2 + g 0 * g 2 + (γ * πφ * φ) ^ 2 / (3 + 2 * ωBD) -
          (g 0 + g 1 + g 2) ^ 2 / (3 + 2 * ωBD)) := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_piPhi_fst]
  exact (hamiltonianVectorField_effectiveHamiltonianA hΔ hγ hβ hφ hp).2.2.2.1

private lemma const_on_preconnected_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hf : ∀ τ ∈ s, HasDerivWithinAt f 0 s τ)
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ s) (hτ : τ ∈ s) : f τ = f τ₀ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := fun _ ↦ 0)
    (C := 0) hf (fun _ _ ↦ by simp) (isPreconnected_iff_ordConnected.1 hs).convex hτ₀ hτ
  simpa [sub_eq_zero] using h

/-- Conservation of `effectiveHamiltonianA` and `P_Φ` and pointwise validity of the five
quantum Hamilton ODEs along any integral curve on a preconnected time domain `s`. -/
theorem integralCurve_effectiveHamiltonianA_eoms {ωBD γ Δ : ℝ} {z : ℝ → BianchiIMatterPhaseSpace}
    {s : Set ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0) (hs : IsPreconnected s)
    (hz : ∀ τ ∈ s, HasDerivWithinAt z
      ((bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
        (effectiveHamiltonianA ωBD γ Δ) (z τ)) s τ)
    (hreg : ∀ τ ∈ s, coordPhi (z τ).1 ≠ 0 ∧ ∀ m, 0 < coordArea m (z τ).1) :
    (∀ τ₀ ∈ s, ∀ τ ∈ s,
        effectiveHamiltonianA ωBD γ Δ (z τ) = effectiveHamiltonianA ωBD γ Δ (z τ₀)) ∧
      (∀ τ₀ ∈ s, ∀ τ ∈ s, coordPiMatterPhi (z τ) = coordPiMatterPhi (z τ₀)) ∧
      (∀ τ ∈ s, HasDerivWithinAt (fun t ↦ coordPiMatterPhi (z t)) 0 s τ) ∧
      (∀ τ ∈ s, ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
        HasDerivWithinAt (fun t ↦ coordConn i (z t).1)
          ((bianchiIMatterSymplecticForm hγ).poissonBracket (fun x ↦ coordConn i x.1)
            (effectiveHamiltonianA ωBD γ Δ) (z τ)) s τ ∧
        HasDerivWithinAt (fun t ↦ coordArea i (z t).1)
          ((bianchiIMatterSymplecticForm hγ).poissonBracket (fun x ↦ coordArea i x.1)
            (effectiveHamiltonianA ωBD γ Δ) (z τ)) s τ) ∧
      (∀ τ ∈ s,
        HasDerivWithinAt (fun t ↦ coordPhi (z t).1)
          ((bianchiIMatterSymplecticForm hγ).poissonBracket (fun x ↦ coordPhi x.1)
            (effectiveHamiltonianA ωBD γ Δ) (z τ)) s τ ∧
        HasDerivWithinAt (fun t ↦ coordPiPhi (z t).1)
          ((bianchiIMatterSymplecticForm hγ).poissonBracket (fun x ↦ coordPiPhi x.1)
            (effectiveHamiltonianA ωBD γ Δ) (z τ)) s τ) := by
  have hP : ∀ τ ∈ s, HasDerivWithinAt (fun t ↦ coordPiMatterPhi (z t)) 0 s τ := fun τ hτ ↦ by
    have hd := (differentiableAt_coordPiMatterPhi (z τ)).hasFDerivAt.comp_hasDerivWithinAt τ
      (hz τ hτ)
    have h0 := poissonBracket_piMatterPhi_effectiveHamiltonianA hΔ hγ hβ
      (hreg τ hτ).1 (hreg τ hτ).2
    rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv] at h0
    simpa only [Function.comp_def, h0] using hd
  refine ⟨fun τ₀ hτ₀ τ hτ ↦ ?_, fun τ₀ hτ₀ τ hτ ↦ ?_, hP, fun τ hτ {i j k} _ _ _ ↦ ?_,
      fun τ hτ ↦ ?_⟩
  · exact (bianchiIMatterSymplecticForm hγ).apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
      hs hz (fun t ht ↦ differentiableAt_effectiveHamiltonianA hΔ hγ hβ
        (hreg t ht).1 (hreg t ht).2) hτ₀ hτ
  · exact const_on_preconnected_of_hasDerivWithinAt_zero hs hP hτ₀ hτ
  · have hc := ((differentiableAt_coordConn i (z τ).1).comp (z τ)
      differentiableAt_fst).hasFDerivAt.comp_hasDerivWithinAt τ (hz τ hτ)
    have ha := ((differentiableAt_coordArea i (z τ).1).comp (z τ)
      differentiableAt_fst).hasFDerivAt.comp_hasDerivWithinAt τ (hz τ hτ)
    simp only [TauCeti.SymplecticForm.poissonBracket_eq_fderiv]
    exact ⟨by simpa only [Function.comp_def] using hc, by simpa only [Function.comp_def] using ha⟩
  · have hφ := ((differentiableAt_coordPhi (z τ).1).comp (z τ)
      differentiableAt_fst).hasFDerivAt.comp_hasDerivWithinAt τ (hz τ hτ)
    have hπ := ((differentiableAt_coordPiPhi (z τ).1).comp (z τ)
      differentiableAt_fst).hasFDerivAt.comp_hasDerivWithinAt τ (hz τ hτ)
    simp only [TauCeti.SymplecticForm.poissonBracket_eq_fderiv]
    exact ⟨by simpa only [Function.comp_def] using hφ, by simpa only [Function.comp_def] using hπ⟩

/-! ### 3. Average Scale Factor and Average Hubble Parameter -/

/-- Geometric mean scale factor `a = (a₁ a₂ a₃)^(1/3)` whose logarithmic derivative equals `H`. -/
@[nolint defsWithUnderscore]
noncomputable def geomAvgScaleFactor (a : Fin 3 → ℝ) : ℝ := (a 0 * a 1 * a 2) ^ ((1 : ℝ) / 3)

theorem geomAvgScaleFactor_def (a : Fin 3 → ℝ) :
    geomAvgScaleFactor a = (a 0 * a 1 * a 2) ^ ((1 : ℝ) / 3) := by
  unfold geomAvgScaleFactor; rfl

/-- Source-paper scale-factor expression `√(a₁ a₂ a₃)` (`Eq. 4.10`). -/
@[nolint defsWithUnderscore]
noncomputable def paperAvgScaleFactor (a : Fin 3 → ℝ) : ℝ := Real.sqrt (a 0 * a 1 * a 2)

theorem paperAvgScaleFactor_def (a : Fin 3 → ℝ) :
    paperAvgScaleFactor a = Real.sqrt (a 0 * a 1 * a 2) := by
  unfold paperAvgScaleFactor; rfl

/-- Exact relation `H₁ + H₂ + H₃ = (ṗ₁/p₁ + ṗ₂/p₂ + ṗ₃/p₃) / 2` under `p_I = a_J a_K l₀²`. -/
theorem sum_hubble_eq_half_sum_area_logDeriv {a a' p p' : Fin 3 → ℝ → ℝ} {l₀ t : ℝ}
    (hl₀ : l₀ ≠ 0) (haPos : ∀ i, 0 < a i t) (ha : ∀ i, HasDerivAt (a i) (a' i t) t)
    (hp0 : ∀ s, p 0 s = a 1 s * a 2 s * l₀ ^ 2)
    (hp1 : ∀ s, p 1 s = a 0 s * a 2 s * l₀ ^ 2)
    (hp2 : ∀ s, p 2 s = a 0 s * a 1 s * l₀ ^ 2)
    (hpDeriv : ∀ i, HasDerivAt (p i) (p' i t) t) :
    let h := fun i ↦ a' i t / a i t
    h 0 + h 1 + h 2 = (p' 0 t / p 0 t + p' 1 t / p 1 t + p' 2 t / p 2 t) / 2 ∧
      (h 0 + h 1 + h 2) / 3 = (p' 0 t / p 0 t + p' 1 t / p 1 t + p' 2 t / p 2 t) / 6 := by
  have heq0 := (hpDeriv 0).unique (by rw [funext hp0]; exact ((ha 1).mul (ha 2)).mul_const (l₀ ^ 2))
  have heq1 := (hpDeriv 1).unique (by rw [funext hp1]; exact ((ha 0).mul (ha 2)).mul_const (l₀ ^ 2))
  have heq2 := (hpDeriv 2).unique (by rw [funext hp2]; exact ((ha 0).mul (ha 1)).mul_const (l₀ ^ 2))
  rw [heq0, heq1, heq2, hp0 t, hp1 t, hp2 t]
  have hmain : a' 0 t / a 0 t + a' 1 t / a 1 t + a' 2 t / a 2 t =
      ((a' 1 t * a 2 t + a 1 t * a' 2 t) * l₀ ^ 2 / (a 1 t * a 2 t * l₀ ^ 2) +
       (a' 0 t * a 2 t + a 0 t * a' 2 t) * l₀ ^ 2 / (a 0 t * a 2 t * l₀ ^ 2) +
       (a' 0 t * a 1 t + a 0 t * a' 1 t) * l₀ ^ 2 / (a 0 t * a 1 t * l₀ ^ 2)) / 2 := by
    field_simp [hl₀, (haPos 0).ne', (haPos 1).ne', (haPos 2).ne']; ring
  exact ⟨hmain, by linarith⟩

/-- Logarithmic derivative of `geomAvgScaleFactor` equals `(H₁ + H₂ + H₃) / 3`. -/
theorem hasDerivAt_geomAvgScaleFactor {a : Fin 3 → ℝ → ℝ} {a' : Fin 3 → ℝ} {t : ℝ}
    (haPos : ∀ i, 0 < a i t) (ha : ∀ i, HasDerivAt (a i) (a' i) t) :
    let avgA := geomAvgScaleFactor (fun i ↦ a i t)
    let avgH := (a' 0 / a 0 t + a' 1 / a 1 t + a' 2 / a 2 t) / 3
    HasDerivAt (fun s ↦ geomAvgScaleFactor (fun i ↦ a i s)) (avgA * avgH) t ∧
      deriv (fun s ↦ geomAvgScaleFactor (fun i ↦ a i s)) t / avgA = avgH := by
  have hprodPos : 0 < a 0 t * a 1 t * a 2 t := mul_pos (mul_pos (haPos 0) (haPos 1)) (haPos 2)
  let hcomp := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 3) (Or.inl hprodPos.ne')).comp t
    (((ha 0).mul (ha 1)).mul (ha 2))
  have hpowsub : (a 0 t * a 1 t * a 2 t) ^ ((1 : ℝ) / 3 - 1) =
      (a 0 t * a 1 t * a 2 t) ^ ((1 : ℝ) / 3) / (a 0 t * a 1 t * a 2 t) := by
    rw [Real.rpow_sub hprodPos, Real.rpow_one]
  have hderiv : HasDerivAt (fun s ↦ geomAvgScaleFactor (fun i ↦ a i s))
      (geomAvgScaleFactor (fun i ↦ a i t) *
        ((a' 0 / a 0 t + a' 1 / a 1 t + a' 2 / a 2 t) / 3)) t := by
    rw [show (fun s ↦ geomAvgScaleFactor (fun i ↦ a i s)) =
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3)) ∘ fun s ↦ a 0 s * a 1 s * a 2 s from rfl]
    refine hcomp.congr_deriv ?_
    simp only [Pi.mul_apply]; rw [geomAvgScaleFactor_def, hpowsub]
    field_simp [(haPos 0).ne', (haPos 1).ne', (haPos 2).ne']
  refine ⟨hderiv, ?_⟩; rw [hderiv.deriv]
  have havgPos : 0 < geomAvgScaleFactor (fun i ↦ a i t) := by
    rw [geomAvgScaleFactor_def]; exact Real.rpow_pos_of_pos hprodPos ((1 : ℝ) / 3)
  field_simp [havgPos.ne']

/-- Logarithmic derivative of `√(a₁ a₂ a₃)` equals `(3 / 2) * (H₁ + H₂ + H₃) / 3`. -/
theorem hasDerivAt_paperAvgScaleFactor {a : Fin 3 → ℝ → ℝ} {a' : Fin 3 → ℝ} {t : ℝ}
    (haPos : ∀ i, 0 < a i t) (ha : ∀ i, HasDerivAt (a i) (a' i) t) :
    let pA := paperAvgScaleFactor (fun i ↦ a i t)
    let avgH := (a' 0 / a 0 t + a' 1 / a 1 t + a' 2 / a 2 t) / 3
    HasDerivAt (fun s ↦ paperAvgScaleFactor (fun i ↦ a i s)) (pA * ((3 / 2 : ℝ) * avgH)) t ∧
      deriv (fun s ↦ paperAvgScaleFactor (fun i ↦ a i s)) t / pA = (3 / 2 : ℝ) * avgH := by
  have hprodPos : 0 < a 0 t * a 1 t * a 2 t := mul_pos (mul_pos (haPos 0) (haPos 1)) (haPos 2)
  let hcomp := (Real.hasDerivAt_sqrt hprodPos.ne').comp t (((ha 0).mul (ha 1)).mul (ha 2))
  have hpA0 : Real.sqrt (a 0 t * a 1 t * a 2 t) ≠ 0 := (Real.sqrt_pos.mpr hprodPos).ne'
  have hderiv : HasDerivAt (fun s ↦ paperAvgScaleFactor (fun i ↦ a i s))
      (paperAvgScaleFactor (fun i ↦ a i t) *
        ((3 / 2 : ℝ) * ((a' 0 / a 0 t + a' 1 / a 1 t + a' 2 / a 2 t) / 3))) t := by
    rw [show (fun s ↦ paperAvgScaleFactor (fun i ↦ a i s)) =
      Real.sqrt ∘ fun s ↦ a 0 s * a 1 s * a 2 s from rfl]
    refine hcomp.congr_deriv ?_
    simp only [Pi.mul_apply]; rw [paperAvgScaleFactor_def]
    field_simp [hpA0, (haPos 0).ne', (haPos 1).ne', (haPos 2).ne']
    rw [Real.sq_sqrt hprodPos.le]
  refine ⟨hderiv, ?_⟩; rw [hderiv.deriv, paperAvgScaleFactor_def]; field_simp [hpA0]

/-- Concrete witness that `√(a₁ a₂ a₃)` has logarithmic derivative `1 / 2 ≠ 1 / 3 = H`. -/
theorem paperAvgScaleFactor_hubble_counterexample :
    let a : Fin 3 → ℝ → ℝ := ![fun s ↦ s + 1, fun _ ↦ 1, fun _ ↦ 1]
    deriv (fun s ↦ paperAvgScaleFactor (fun i ↦ a i s)) 0 /
        paperAvgScaleFactor (fun i ↦ a i 0) = 1 / 2 ∧
      ((deriv (a 0) 0 / a 0 0 + deriv (a 1) 0 / a 1 0 + deriv (a 2) 0 / a 2 0) / 3 : ℝ) = 1 / 3 ∧
      deriv (fun s ↦ paperAvgScaleFactor (fun i ↦ a i s)) 0 /
          paperAvgScaleFactor (fun i ↦ a i 0) ≠
        (deriv (a 0) 0 / a 0 0 + deriv (a 1) 0 / a 1 0 + deriv (a 2) 0 / a 2 0) / 3 := by
  let a : Fin 3 → ℝ → ℝ := ![fun s ↦ s + 1, fun _ ↦ 1, fun _ ↦ 1]
  have haPos : ∀ i, 0 < a i 0 := fun i ↦ by fin_cases i <;> norm_num [a]
  have ha0 : HasDerivAt (a 0) 1 0 := by simpa [a] using (hasDerivAt_id (0 : ℝ)).add_const 1
  have ha1 : HasDerivAt (a 1) 0 0 := hasDerivAt_const 0 1
  have ha2 : HasDerivAt (a 2) 0 0 := hasDerivAt_const 0 1
  have ha : ∀ i, HasDerivAt (a i) (![1, 0, 0] i) 0 := fun i ↦ by
    fin_cases i; exacts [ha0, ha1, ha2]
  have hratio : deriv (fun s ↦ paperAvgScaleFactor (fun i ↦ a i s)) 0 /
      paperAvgScaleFactor (fun i ↦ a i 0) = 1 / 2 := by
    rw [(hasDerivAt_paperAvgScaleFactor haPos ha).2]; norm_num [a]
  have hH : (deriv (a 0) 0 / a 0 0 + deriv (a 1) 0 / a 1 0 + deriv (a 2) 0 / a 2 0) / 3 =
      1 / 3 := by rw [ha0.deriv, ha1.deriv, ha2.deriv]; norm_num [a]
  exact ⟨hratio, hH, by rw [hratio, hH]; norm_num⟩

/-- Corrected average Hubble parameter `H = (ṗ₁/p₁ + ṗ₂/p₂ + ṗ₃/p₃) / 6` in the `μ̄_A` scheme. -/
@[nolint defsWithUnderscore]
noncomputable def avgHubbleA (γ Δ φ φdot : ℝ) (c p : Fin 3 → ℝ) : ℝ :=
  let g0 := polyTermA Δ (c 0) (p 0); let g1 := polyTermA Δ (c 1) (p 1)
  let g2 := polyTermA Δ (c 2) (p 2); let sqrtP := Real.sqrt (p 0 * p 1 * p 2)
  (1 / (6 * γ * φ * sqrtP)) *
      ((g1 + g2) * Real.cos (muBarA Δ (p 0) * c 0) +
        (g0 + g2) * Real.cos (muBarA Δ (p 1) * c 1) +
        (g1 + g0) * Real.cos (muBarA Δ (p 2) * c 2)) -
    (φdot / (6 * φ)) *
      (Real.cos (muBarA Δ (p 0) * c 0) + Real.cos (muBarA Δ (p 1) * c 1) +
        Real.cos (muBarA Δ (p 2) * c 2))

theorem avgHubbleA_def (γ Δ φ φdot : ℝ) (c p : Fin 3 → ℝ) :
    avgHubbleA γ Δ φ φdot c p =
      (1 / (6 * γ * φ * Real.sqrt (p 0 * p 1 * p 2))) *
          ((polyTermA Δ (c 1) (p 1) + polyTermA Δ (c 2) (p 2)) *
              Real.cos (muBarA Δ (p 0) * c 0) +
            (polyTermA Δ (c 0) (p 0) + polyTermA Δ (c 2) (p 2)) *
              Real.cos (muBarA Δ (p 1) * c 1) +
            (polyTermA Δ (c 1) (p 1) + polyTermA Δ (c 0) (p 0)) *
              Real.cos (muBarA Δ (p 2) * c 2)) -
        (φdot / (6 * φ)) *
          (Real.cos (muBarA Δ (p 0) * c 0) + Real.cos (muBarA Δ (p 1) * c 1) +
            Real.cos (muBarA Δ (p 2) * c 2)) := by
  unfold avgHubbleA; rfl

/-- Literal `Eq. (4.11)` expression with the extra `1 / √(p₁ p₂ p₃)` factor on `φ̇ / (6φ)`. -/
@[nolint defsWithUnderscore]
noncomputable def paperAvgHubbleEq411 (γ Δ φ φdot : ℝ) (c p : Fin 3 → ℝ) : ℝ :=
  let g0 := polyTermA Δ (c 0) (p 0); let g1 := polyTermA Δ (c 1) (p 1)
  let g2 := polyTermA Δ (c 2) (p 2); let sqrtP := Real.sqrt (p 0 * p 1 * p 2)
  (1 / (6 * γ * φ * sqrtP)) *
      ((g1 + g2) * Real.cos (muBarA Δ (p 0) * c 0) +
        (g0 + g2) * Real.cos (muBarA Δ (p 1) * c 1) +
        (g1 + g0) * Real.cos (muBarA Δ (p 2) * c 2)) -
    (φdot / (6 * φ * sqrtP)) *
      (Real.cos (muBarA Δ (p 0) * c 0) + Real.cos (muBarA Δ (p 1) * c 1) +
        Real.cos (muBarA Δ (p 2) * c 2))

theorem paperAvgHubbleEq411_def (γ Δ φ φdot : ℝ) (c p : Fin 3 → ℝ) :
    paperAvgHubbleEq411 γ Δ φ φdot c p =
      (1 / (6 * γ * φ * Real.sqrt (p 0 * p 1 * p 2))) *
          ((polyTermA Δ (c 1) (p 1) + polyTermA Δ (c 2) (p 2)) *
              Real.cos (muBarA Δ (p 0) * c 0) +
            (polyTermA Δ (c 0) (p 0) + polyTermA Δ (c 2) (p 2)) *
              Real.cos (muBarA Δ (p 1) * c 1) +
            (polyTermA Δ (c 1) (p 1) + polyTermA Δ (c 0) (p 0)) *
              Real.cos (muBarA Δ (p 2) * c 2)) -
        (φdot / (6 * φ * Real.sqrt (p 0 * p 1 * p 2))) *
          (Real.cos (muBarA Δ (p 0) * c 0) + Real.cos (muBarA Δ (p 1) * c 1) +
            Real.cos (muBarA Δ (p 2) * c 2)) := by
  rfl

/-- Derivation of `avgHubbleA` from the Hamilton equations under lapse `N = √(p₁ p₂ p₃)`. -/
theorem avgHubbleA_eq_of_hamiltonEOM {ωBD γ Δ : ℝ} {z : BianchiIMatterPhaseSpace}
    (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0) (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ i, 0 < coordArea i z.1) :
    let c := fun i ↦ coordConn i z.1; let p := fun i ↦ coordArea i z.1
    let sqrtP := Real.sqrt (p 0 * p 1 * p 2)
    let pDot := fun i ↦
      (bianchiIMatterSymplecticForm hγ).poissonBracket (fun x ↦ coordArea i x.1)
        (effectiveHamiltonianA ωBD γ Δ) z / sqrtP
    let φdot :=
      (bianchiIMatterSymplecticForm hγ).poissonBracket (fun x ↦ coordPhi x.1)
        (effectiveHamiltonianA ωBD γ Δ) z / sqrtP
    (pDot 0 / p 0 + pDot 1 / p 1 + pDot 2 / p 2) / 6 =
      avgHubbleA γ Δ (coordPhi z.1) φdot c p := by
  have h0 := poissonBracket_area_effectiveHamiltonianA hΔ hγ hβ hφ hp
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
  have h1 := poissonBracket_area_effectiveHamiltonianA hΔ hγ hβ hφ hp
    (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
  have h2 := poissonBracket_area_effectiveHamiltonianA hΔ hγ hβ hφ hp
    (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)
  have hphi := poissonBracket_phi_effectiveHamiltonianA hΔ hγ hβ hφ hp
  have hsqrt0 : Real.sqrt (coordArea 0 z.1 * coordArea 1 z.1 * coordArea 2 z.1) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (mul_pos (hp 0) (hp 1)) (hp 2))).ne'
  have hp0 := (hp 0).ne'; have hp1 := (hp 1).ne'; have hp2 := (hp 2).ne'
  dsimp only; dsimp only at h0 h1 h2 hphi; rw [h0, h1, h2, hphi, avgHubbleA_def]
  have cancel : ∀ {a b c d e : ℝ}, a ≠ 0 → a / b * c * d / e / a = c * d / b / e := fun ha ↦ by
    field_simp [ha]
  rw [cancel hp0, cancel hp1, cancel hp2]
  field_simp [hγ, hβ, hφ, hsqrt0]; ring

/-- Average Hubble parameter `(H₁ + H₂ + H₃) / 3 = avgHubbleA` along scale factors `a_I`
satisfying `p_I = a_J a_K l₀²` and the Hamilton equations. -/
theorem avgHubbleA_eq_of_scaleFactors {ωBD γ Δ l₀ t : ℝ} {z : BianchiIMatterPhaseSpace}
    {a a' p p' : Fin 3 → ℝ → ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0)
    (hφ : coordPhi z.1 ≠ 0) (hpPos : ∀ i, 0 < coordArea i z.1) (hl₀ : l₀ ≠ 0)
    (haPos : ∀ i, 0 < a i t) (ha : ∀ i, HasDerivAt (a i) (a' i t) t)
    (hp0 : ∀ s, p 0 s = a 1 s * a 2 s * l₀ ^ 2) (hp1 : ∀ s, p 1 s = a 0 s * a 2 s * l₀ ^ 2)
    (hp2 : ∀ s, p 2 s = a 0 s * a 1 s * l₀ ^ 2) (hpDeriv : ∀ i, HasDerivAt (p i) (p' i t) t)
    (hpMatch : ∀ i, p i t = coordArea i z.1)
    (hpDot : ∀ i, p' i t =
      (bianchiIMatterSymplecticForm hγ).poissonBracket (fun x ↦ coordArea i x.1)
        (effectiveHamiltonianA ωBD γ Δ) z / Real.sqrt (p 0 t * p 1 t * p 2 t)) :
    let c := fun i ↦ coordConn i z.1
    let sqrtP := Real.sqrt (coordArea 0 z.1 * coordArea 1 z.1 * coordArea 2 z.1)
    let φdot :=
      (bianchiIMatterSymplecticForm hγ).poissonBracket (fun x ↦ coordPhi x.1)
        (effectiveHamiltonianA ωBD γ Δ) z / sqrtP
    (a' 0 t / a 0 t + a' 1 t / a 1 t + a' 2 t / a 2 t) / 3 =
      avgHubbleA γ Δ (coordPhi z.1) φdot c (fun i ↦ coordArea i z.1) := by
  have hrel := (sum_hubble_eq_half_sum_area_logDeriv hl₀ haPos ha hp0 hp1 hp2 hpDeriv).2
  have heom := avgHubbleA_eq_of_hamiltonEOM hΔ hγ hβ hφ hpPos
  rw [hrel]; simpa only [hpMatch 0, hpMatch 1, hpMatch 2, hpDot 0, hpDot 1, hpDot 2] using heom

/-- Discrepancy theorem: `paperAvgHubbleEq411 ≠ avgHubbleA` whenever `φ ≠ 0`, `φdot ≠ 0`,
`p_i > 0`, `p₁ p₂ p₃ ≠ 1`, and `∑ cos(μ̄_I c̃_I) ≠ 0`. -/
theorem paperAvgHubbleEq411_ne_avgHubbleA {γ Δ φ φdot : ℝ} {c p : Fin 3 → ℝ}
    (hφ : φ ≠ 0) (hφdot : φdot ≠ 0) (hp : ∀ i, 0 < p i) (hp1 : p 0 * p 1 * p 2 ≠ 1)
    (hcos : Real.cos (muBarA Δ (p 0) * c 0) + Real.cos (muBarA Δ (p 1) * c 1) +
      Real.cos (muBarA Δ (p 2) * c 2) ≠ 0) :
    paperAvgHubbleEq411 γ Δ φ φdot c p ≠ avgHubbleA γ Δ φ φdot c p := by
  have hpProd : 0 < p 0 * p 1 * p 2 := mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)
  have hsqrtPos : 0 < Real.sqrt (p 0 * p 1 * p 2) := Real.sqrt_pos.mpr hpProd
  have hsqrtNe1 : Real.sqrt (p 0 * p 1 * p 2) ≠ 1 := fun h1 ↦ hp1 <| by
    calc p 0 * p 1 * p 2 = Real.sqrt (p 0 * p 1 * p 2) ^ 2 := (Real.sq_sqrt hpProd.le).symm
      _ = 1 := by rw [h1, one_pow]
  intro heq
  have hdiff : paperAvgHubbleEq411 γ Δ φ φdot c p - avgHubbleA γ Δ φ φdot c p = 0 :=
    sub_eq_zero.mpr heq
  simp only [paperAvgHubbleEq411_def, avgHubbleA_def] at hdiff
  have hfac : (φdot * (Real.cos (muBarA Δ (p 0) * c 0) + Real.cos (muBarA Δ (p 1) * c 1) +
      Real.cos (muBarA Δ (p 2) * c 2)) * (Real.sqrt (p 0 * p 1 * p 2) - 1)) /
      (6 * φ * Real.sqrt (p 0 * p 1 * p 2)) = 0 := by
    convert hdiff using 1; field_simp [hφ, hsqrtPos.ne']; ring
  have hnum := (div_eq_zero_iff.mp hfac).resolve_right (by positivity [hφ, hsqrtPos.ne'])
  rcases mul_eq_zero.mp hnum with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact hφdot h1
    · exact hcos h2
  · exact hsqrtNe1 (sub_eq_zero.mp h3)

/-- Concrete on-shell counterexample (`ω = 5/2, γ = 1, Δ = 1, φ = 1, p_i = 4, P_Φ = 8, C_eff = 0`)
showing `paperAvgHubbleEq411 = 31 / 96 ≠ 1 / 4 = avgHubbleA`. -/
theorem paperAvgHubbleEq411_counterexample :
    let ωBD : ℝ := 5 / 2; let γ : ℝ := 1; let Δ : ℝ := 1
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.pi, Real.pi, 0]
    let p : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
      4 • EuclideanSpace.proj 0 + 4 • EuclideanSpace.proj 1 + 4 • EuclideanSpace.proj 2
    let z : BianchiIMatterPhaseSpace := (((c, p), (1, 0)), (0, 8 • ContinuousLinearMap.id ℝ ℝ))
    let sqrtP := Real.sqrt (coordArea 0 z.1 * coordArea 1 z.1 * coordArea 2 z.1)
    let φdot :=
      (bianchiIMatterSymplecticForm (by norm_num : γ ≠ 0)).poissonBracket
        (fun x ↦ coordPhi x.1) (effectiveHamiltonianA ωBD γ Δ) z / sqrtP
    effectiveHamiltonianA ωBD γ Δ z = 0 ∧
      avgHubbleA γ Δ (coordPhi z.1) φdot (fun i ↦ coordConn i z.1) (fun i ↦ coordArea i z.1) =
        1 / 4 ∧
      paperAvgHubbleEq411 γ Δ (coordPhi z.1) φdot
        (fun i ↦ coordConn i z.1) (fun i ↦ coordArea i z.1) = 31 / 96 ∧
      paperAvgHubbleEq411 γ Δ (coordPhi z.1) φdot
        (fun i ↦ coordConn i z.1) (fun i ↦ coordArea i z.1) ≠
        avgHubbleA γ Δ (coordPhi z.1) φdot
          (fun i ↦ coordConn i z.1) (fun i ↦ coordArea i z.1) := by
  let ωBD : ℝ := 5 / 2; let γ : ℝ := 1; let Δ : ℝ := 1
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.pi, Real.pi, 0]
  let p : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
    4 • EuclideanSpace.proj 0 + 4 • EuclideanSpace.proj 1 + 4 • EuclideanSpace.proj 2
  let z : BianchiIMatterPhaseSpace := (((c, p), (1, 0)), (0, 8 • ContinuousLinearMap.id ℝ ℝ))
  have hc0 : coordConn 0 z.1 = Real.pi := by simp [z, c]
  have hc1 : coordConn 1 z.1 = Real.pi := by simp [z, c]
  have hc2 : coordConn 2 z.1 = 0 := by simp [z, c]
  have hp_eq : ∀ i : Fin 3, coordArea i z.1 = 4 := fun i ↦ by
    rw [coordArea_apply]; change p (EuclideanSpace.basisFun (Fin 3) ℝ i) = 4; dsimp only [p]
    simp only [add_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
      EuclideanSpace.basisFun_apply]
    fin_cases i <;> norm_num
  have hp0 := hp_eq 0; have hp1 := hp_eq 1; have hp2 := hp_eq 2
  have hφ : coordPhi z.1 = 1 := by simp [z]
  have hπ : coordPiPhi z.1 = 0 := by simp [z]
  have hP : coordPiMatterPhi z = 8 := by simp [z]
  have hμ : muBarA Δ 4 = 1 / 2 := by
    rw [muBarA_def, show Δ / (4 : ℝ) = (1 / 2) ^ 2 by norm_num [Δ], Real.sqrt_sq (by norm_num)]
  have hg0 : polyTermA Δ (coordConn 0 z.1) (coordArea 0 z.1) = 8 := by
    rw [polyTermA_def, hc0, hp0, hμ, show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring,
      Real.sin_pi_div_two]; norm_num
  have hg1 : polyTermA Δ (coordConn 1 z.1) (coordArea 1 z.1) = 8 := by
    rw [polyTermA_def, hc1, hp1, hμ, show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring,
      Real.sin_pi_div_two]; norm_num
  have hg2 : polyTermA Δ (coordConn 2 z.1) (coordArea 2 z.1) = 0 := by
    rw [polyTermA_def, hc2, hp2, hμ]; simp
  have hHam : effectiveHamiltonianA ωBD γ Δ z = 0 := by
    rw [effectiveHamiltonianA_def, hg0, hg1, hg2, hφ, hπ, hP]; norm_num [ωBD, γ]
  have hsqrtP : Real.sqrt (coordArea 0 z.1 * coordArea 1 z.1 * coordArea 2 z.1) = 8 := by
    rw [hp0, hp1, hp2, show (4 : ℝ) * 4 * 4 = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpPos : ∀ i, 0 < coordArea i z.1 := fun i ↦ by rw [hp_eq i]; norm_num
  have hphiDot : (bianchiIMatterSymplecticForm (by norm_num : γ ≠ 0)).poissonBracket
      (fun x ↦ coordPhi x.1) (effectiveHamiltonianA ωBD γ Δ) z /
      Real.sqrt (coordArea 0 z.1 * coordArea 1 z.1 * coordArea 2 z.1) = 1 / 2 := by
    have hpb := poissonBracket_phi_effectiveHamiltonianA (ωBD := ωBD) (γ := γ) (Δ := Δ)
      (by norm_num) (by norm_num) (by norm_num [ωBD]) (by rw [hφ]; norm_num) hpPos
    dsimp only at hpb; rw [hpb, hg0, hg1, hg2, hφ, hπ, hsqrtP]; norm_num [ωBD, γ]
  have hcos0 : Real.cos (muBarA Δ (coordArea 0 z.1) * coordConn 0 z.1) = 0 := by
    rw [hp0, hc0, hμ, show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hcos1 : Real.cos (muBarA Δ (coordArea 1 z.1) * coordConn 1 z.1) = 0 := by
    rw [hp1, hc1, hμ, show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hcos2 : Real.cos (muBarA Δ (coordArea 2 z.1) * coordConn 2 z.1) = 1 := by
    rw [hp2, hc2, hμ]; simp
  have htrue : avgHubbleA γ Δ (coordPhi z.1) (1 / 2)
      (fun i ↦ coordConn i z.1) (fun i ↦ coordArea i z.1) = 1 / 4 := by
    simp only [avgHubbleA_def, hg0, hg1, hg2, hφ, hsqrtP, hcos0, hcos1, hcos2]; norm_num [γ]
  have hpaper : paperAvgHubbleEq411 γ Δ (coordPhi z.1) (1 / 2)
      (fun i ↦ coordConn i z.1) (fun i ↦ coordArea i z.1) = 31 / 96 := by
    simp only [paperAvgHubbleEq411_def, hg0, hg1, hg2, hφ, hsqrtP, hcos0, hcos1, hcos2]
    norm_num [γ]
  dsimp only; rw [hphiDot]
  exact ⟨hHam, htrue, hpaper, by rw [htrue, hpaper]; norm_num⟩

/-! ### 4. Conservation of $\mathcal{G}_I$, Effective Energy Density, and Singularity Avoidance -/

/-- Polymerized triad-connection invariant `𝒢_I = p_I sin(μ̄_I c̃_I) / μ̄_I` (`Eq. 4.12`). -/
@[nolint defsWithUnderscore]
noncomputable def mathcalGA (Δ c p : ℝ) : ℝ := polyTermA Δ c p

theorem mathcalGA_def (Δ c p : ℝ) : mathcalGA Δ c p = polyTermA Δ c p := by unfold mathcalGA; rfl

/-- Vanishing Poisson bracket `{𝒢_I, C_eff} = 0` (`Eq. 4.13`). -/
theorem poissonBracket_mathcalGA_effectiveHamiltonianA {ωBD γ Δ : ℝ}
    {z : BianchiIMatterPhaseSpace} (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0)
    (hφ : coordPhi z.1 ≠ 0) (hp : ∀ j, 0 < coordArea j z.1) (i : Fin 3) :
    (bianchiIMatterSymplecticForm hγ).poissonBracket
      (fun x ↦ mathcalGA Δ (coordConn i x.1) (coordArea i x.1))
      (effectiveHamiltonianA ωBD γ Δ) z = 0 := by
  have hg : HasFDerivAt (fun x : BianchiIMatterPhaseSpace ↦
      mathcalGA Δ (coordConn i x.1) (coordArea i x.1))
      ((coordArea i z.1 * Real.cos (muBarA Δ (coordArea i z.1) * coordConn i z.1)) • connM i +
        ((3 / 2 : ℝ) * (Real.sin (muBarA Δ (coordArea i z.1) * coordConn i z.1) /
            muBarA Δ (coordArea i z.1)) -
          (coordConn i z.1 / 2) * Real.cos (muBarA Δ (coordArea i z.1) * coordConn i z.1)) •
          areaM i) z := by
    simpa only [mathcalGA_def] using hasFDerivAt_polyTermA_phaseSpace hΔ i (hp i)
  have hX := hamiltonianVectorField_effectiveHamiltonianA hΔ hγ hβ hφ hp; dsimp only at hX
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hg.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, connM_apply, areaM_apply]
  rw [hX.1 i, hX.2.1 i]; ring

/-- Algebraic verification of the intermediate `𝒢_I'` formula with the Euler scaling factor
`γ cos(μ̄_I c̃_I) p₁ p₂ p₃ (ρ + p_I ∂ρ/∂p_I) = 0` (`Eqs. 4.13, 4.16`). -/
theorem mathcalGA_deriv_euler_product {ωBD γ Δ : ℝ} {z : BianchiIMatterPhaseSpace}
    (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0) (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ m, 0 < coordArea m z.1) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    let c := fun m ↦ coordConn m z.1; let p := fun m ↦ coordArea m z.1
    let PΦ := coordPiMatterPhi z
    let cDot := (bianchiIMatterSymplecticForm hγ).poissonBracket (fun x ↦ coordConn i x.1)
      (effectiveHamiltonianA ωBD γ Δ) z
    let pDot := (bianchiIMatterSymplecticForm hγ).poissonBracket (fun x ↦ coordArea i x.1)
      (effectiveHamiltonianA ωBD γ Δ) z
    let euler := matterEnergyDensity PΦ p +
      p i * deriv (fun s ↦ matterEnergyDensity PΦ (Function.update p i s)) (p i)
    p i * Real.cos (muBarA Δ (p i) * c i) * (cDot + γ * p j * p k * euler) +
        ((3 / 2 : ℝ) * (Real.sin (muBarA Δ (p i) * c i) / muBarA Δ (p i)) -
          (c i / 2) * Real.cos (muBarA Δ (p i) * c i)) * pDot =
      γ * Real.cos (muBarA Δ (p i) * c i) * (p 0 * p 1 * p 2) * euler ∧
      γ * Real.cos (muBarA Δ (p i) * c i) * (p 0 * p 1 * p 2) * euler = 0 := by
  have heul := matterEnergyDensity_euler_identity (coordPiMatterPhi z) (fun m ↦ (hp m).ne') i
  have hc := poissonBracket_conn_effectiveHamiltonianA hΔ hγ hβ hφ hp hij hik hjk
  have ha := poissonBracket_area_effectiveHamiltonianA hΔ hγ hβ hφ hp hij hik hjk
  dsimp only; rw [hc, ha, heul]; refine ⟨?_, by ring⟩; field_simp [hγ, hβ, hφ]; ring

/-- Strict constancy of `𝒢_I = mathcalGA` along every integral curve on a preconnected domain. -/
theorem mathcalGA_const_along_integralCurve {ωBD γ Δ : ℝ} {z : ℝ → BianchiIMatterPhaseSpace}
    {s : Set ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0) (hs : IsPreconnected s)
    (hz : ∀ τ ∈ s, HasDerivWithinAt z
      ((bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
        (effectiveHamiltonianA ωBD γ Δ) (z τ)) s τ)
    (hreg : ∀ τ ∈ s, coordPhi (z τ).1 ≠ 0 ∧ ∀ m, 0 < coordArea m (z τ).1)
    (i : Fin 3) {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ s) (hτ : τ ∈ s) :
    mathcalGA Δ (coordConn i (z τ).1) (coordArea i (z τ).1) =
      mathcalGA Δ (coordConn i (z τ₀).1) (coordArea i (z τ₀).1) := by
  refine const_on_preconnected_of_hasDerivWithinAt_zero
    (f := fun τ ↦ mathcalGA Δ (coordConn i (z τ).1) (coordArea i (z τ).1)) hs
    (fun t ht ↦ ?_) hτ₀ hτ
  have hg : HasFDerivAt (fun x : BianchiIMatterPhaseSpace ↦
      mathcalGA Δ (coordConn i x.1) (coordArea i x.1))
      (fderiv ℝ (fun x : BianchiIMatterPhaseSpace ↦
        mathcalGA Δ (coordConn i x.1) (coordArea i x.1)) (z t)) (z t) := by
    have hbase := hasFDerivAt_polyTermA_phaseSpace hΔ i ((hreg t ht).2 i)
    simp only [← mathcalGA_def] at hbase; exact hbase.differentiableAt.hasFDerivAt
  have h0 := poissonBracket_mathcalGA_effectiveHamiltonianA hΔ hγ hβ
    (hreg t ht).1 (hreg t ht).2 i
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv] at h0
  simpa only [Function.comp_def, h0] using hg.comp_hasDerivWithinAt t (hz t ht)

/-- Effective Brans-Dicke energy density `ρ_eff = (3 + 2ω) φ̇² / 4 + ρ φ` (`Eq. 4.15`). -/
@[nolint defsWithUnderscore]
noncomputable def effectiveEnergyDensityA (ωBD φ φdot PPhi : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  (3 + 2 * ωBD) * φdot ^ 2 / 4 + matterEnergyDensity PPhi p * φ

theorem effectiveEnergyDensityA_def (ωBD φ φdot PPhi : ℝ) (p : Fin 3 → ℝ) :
    effectiveEnergyDensityA ωBD φ φdot PPhi p =
      (3 + 2 * ωBD) * φdot ^ 2 / 4 + matterEnergyDensity PPhi p * φ := by
  unfold effectiveEnergyDensityA; rfl

/-- On-shell identity `γ² p₁ p₂ p₃ ρ_eff = 𝒢₁ 𝒢₂ + 𝒢₂ 𝒢₃ + 𝒢₁ 𝒢₃` on `effectiveHamiltonianA = 0`
(`Eq. 4.14`). -/
theorem onShell_effectiveEnergyDensityA_eq {ωBD γ Δ : ℝ} {z : BianchiIMatterPhaseSpace}
    (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0) (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ i, 0 < coordArea i z.1) (hOnShell : effectiveHamiltonianA ωBD γ Δ z = 0) :
    let p := fun i ↦ coordArea i z.1
    let g := fun i ↦ mathcalGA Δ (coordConn i z.1) (coordArea i z.1)
    let φdot :=
      (bianchiIMatterSymplecticForm hγ).poissonBracket (fun x ↦ coordPhi x.1)
        (effectiveHamiltonianA ωBD γ Δ) z / Real.sqrt (p 0 * p 1 * p 2)
    γ ^ 2 * (p 0 * p 1 * p 2) *
        effectiveEnergyDensityA ωBD (coordPhi z.1) φdot (coordPiMatterPhi z) p =
      g 0 * g 1 + g 1 * g 2 + g 0 * g 2 := by
  have hpProd : 0 < coordArea 0 z.1 * coordArea 1 z.1 * coordArea 2 z.1 :=
    mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)
  have hsq : Real.sqrt (coordArea 0 z.1 * coordArea 1 z.1 * coordArea 2 z.1) ^ 2 =
      coordArea 0 z.1 * coordArea 1 z.1 * coordArea 2 z.1 := Real.sq_sqrt hpProd.le
  have hsqrt0 : Real.sqrt (coordArea 0 z.1 * coordArea 1 z.1 * coordArea 2 z.1) ≠ 0 :=
    (Real.sqrt_pos.mpr hpProd).ne'
  have hphi := poissonBracket_phi_effectiveHamiltonianA hΔ hγ hβ hφ hp
  dsimp only; dsimp only at hphi
  rw [hphi, effectiveEnergyDensityA_def, matterEnergyDensity_def, mathcalGA_def, mathcalGA_def,
    mathcalGA_def]
  rw [effectiveHamiltonianA_def] at hOnShell
  set g0 := polyTermA Δ (coordConn 0 z.1) (coordArea 0 z.1)
  set g1 := polyTermA Δ (coordConn 1 z.1) (coordArea 1 z.1)
  set g2 := polyTermA Δ (coordConn 2 z.1) (coordArea 2 z.1)
  have hsolve : (3 + 2 * ωBD) * (g0 * g1 + g1 * g2 + g0 * g2) =
      (g0 + g1 + g2 + γ * coordPiPhi z.1 * coordPhi z.1) ^ 2 +
      (3 + 2 * ωBD) * γ ^ 2 * coordPhi z.1 * (coordPiMatterPhi z ^ 2 / 2) := by
    have hmul : -(γ ^ 2 * coordPhi z.1 * (3 + 2 * ωBD)) *
        (-(1 / (γ ^ 2 * coordPhi z.1)) * (g0 * g1 + g1 * g2 + g0 * g2) +
          1 / ((3 + 2 * ωBD) * γ ^ 2 * coordPhi z.1) *
            (g0 + g1 + g2 + γ * coordPiPhi z.1 * coordPhi z.1) ^ 2 +
          coordPiMatterPhi z ^ 2 / 2) = 0 := by rw [hOnShell, mul_zero]
    rw [← sub_eq_zero, ← hmul]; field_simp [hγ, hβ, hφ]; ring
  rw [div_pow, hsq]
  have hp0 := (hp 0).ne'; have hp1 := (hp 1).ne'; have hp2 := (hp 2).ne'
  have hLHS : γ ^ 2 * (coordArea 0 z.1 * coordArea 1 z.1 * coordArea 2 z.1) *
      ((3 + 2 * ωBD) * ((2 / (γ * (3 + 2 * ωBD)) *
          (g0 + g1 + g2 + γ * coordPiPhi z.1 * coordPhi z.1)) ^ 2 /
        (coordArea 0 z.1 * coordArea 1 z.1 * coordArea 2 z.1)) / 4 +
        coordPiMatterPhi z ^ 2 / (2 * coordArea 0 z.1 * coordArea 1 z.1 * coordArea 2 z.1) *
          coordPhi z.1) =
      ((g0 + g1 + g2 + γ * coordPiPhi z.1 * coordPhi z.1) ^ 2 +
        (3 + 2 * ωBD) * γ ^ 2 * coordPhi z.1 * (coordPiMatterPhi z ^ 2 / 2)) /
        (3 + 2 * ωBD) := by
    field_simp [hγ, hβ, hφ, hsqrt0, hp0, hp1, hp2]; ring
  rw [hLHS, ← hsolve]; exact mul_div_cancel_left₀ _ hβ

/-- Singularity-avoidance lower bound `(|𝒢_I| √Δ)^(2/3) ≤ p_I` (`Eq. 4.17`). -/
theorem area_lower_bound_of_mathcalGA {Δ c p : ℝ} (hΔ : 0 ≤ Δ) (hp : 0 ≤ p) :
    (|mathcalGA Δ c p| * Real.sqrt Δ) ^ ((2 : ℝ) / 3) ≤ p := by
  rw [mathcalGA_def]
  rcases eq_or_lt_of_le hΔ with rfl | hΔPos
  · simp [Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0), hp]
  · rcases eq_or_lt_of_le hp with rfl | hpPos
    · simp [polyTermA_def, Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0)]
    · have hsqrtΔ : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔPos
      have hpow : 0 ≤ p ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hp ((3 : ℝ) / 2)
      have hle : |polyTermA Δ c p| * Real.sqrt Δ ≤ p ^ ((3 : ℝ) / 2) := by
        rw [polyTermA_eq_rpow hΔPos c hpPos, abs_mul,
          abs_of_nonneg (div_nonneg hpow hsqrtΔ.le)]
        calc
          p ^ ((3 : ℝ) / 2) / Real.sqrt Δ * |Real.sin (muBarA Δ p * c)| * Real.sqrt Δ
              = p ^ ((3 : ℝ) / 2) * |Real.sin (muBarA Δ p * c)| := by field_simp [hsqrtΔ.ne']
          _ ≤ p ^ ((3 : ℝ) / 2) * 1 := by gcongr; exact Real.abs_sin_le_one _
          _ = p ^ ((3 : ℝ) / 2) := mul_one _
      have hrpow := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have hcancel : (p ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) = p := by
        rw [← Real.rpow_mul hp]; norm_num
      rwa [hcancel] at hrpow

/-- Singularity-avoidance lower bound along integral curves: `(|𝒢_I(τ₀)| √Δ)^(2/3) ≤ p_I(τ)`. -/
theorem area_lower_bound_along_integralCurve {ωBD γ Δ : ℝ} {z : ℝ → BianchiIMatterPhaseSpace}
    {s : Set ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0) (hs : IsPreconnected s)
    (hz : ∀ τ ∈ s, HasDerivWithinAt z
      ((bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
        (effectiveHamiltonianA ωBD γ Δ) (z τ)) s τ)
    (hreg : ∀ τ ∈ s, coordPhi (z τ).1 ≠ 0 ∧ ∀ m, 0 < coordArea m (z τ).1)
    (i : Fin 3) {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ s) (hτ : τ ∈ s) :
    (|mathcalGA Δ (coordConn i (z τ₀).1) (coordArea i (z τ₀).1)| * Real.sqrt Δ) ^
        ((2 : ℝ) / 3) ≤ coordArea i (z τ).1 := by
  rw [← mathcalGA_const_along_integralCurve hΔ hγ hβ hs hz hreg i hτ₀ hτ]
  exact area_lower_bound_of_mathcalGA hΔ.le ((hreg τ hτ).2 i).le

/-- Strict positive uniform bound `0 < (|𝒢_I(τ₀)| √Δ)^(2/3) ≤ p_I(τ)` when `𝒢_I(τ₀) ≠ 0`. -/
theorem area_pos_uniform_bound_along_integralCurve {ωBD γ Δ : ℝ}
    {z : ℝ → BianchiIMatterPhaseSpace} {s : Set ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) (hs : IsPreconnected s)
    (hz : ∀ τ ∈ s, HasDerivWithinAt z
      ((bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
        (effectiveHamiltonianA ωBD γ Δ) (z τ)) s τ)
    (hreg : ∀ τ ∈ s, coordPhi (z τ).1 ≠ 0 ∧ ∀ m, 0 < coordArea m (z τ).1)
    (i : Fin 3) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ s)
    (hG : mathcalGA Δ (coordConn i (z τ₀).1) (coordArea i (z τ₀).1) ≠ 0) :
    0 < (|mathcalGA Δ (coordConn i (z τ₀).1) (coordArea i (z τ₀).1)| * Real.sqrt Δ) ^
        ((2 : ℝ) / 3) ∧
      ∀ τ ∈ s, (|mathcalGA Δ (coordConn i (z τ₀).1) (coordArea i (z τ₀).1)| *
          Real.sqrt Δ) ^ ((2 : ℝ) / 3) ≤ coordArea i (z τ).1 := by
  have hpos : 0 < |mathcalGA Δ (coordConn i (z τ₀).1) (coordArea i (z τ₀).1)| * Real.sqrt Δ :=
    mul_pos (abs_pos.mpr hG) (Real.sqrt_pos.mpr hΔ)
  exact ⟨Real.rpow_pos_of_pos hpos ((2 : ℝ) / 3),
    fun τ hτ ↦ area_lower_bound_along_integralCurve hΔ hγ hβ hs hz hreg i hτ₀ hτ⟩

end Papers.arxiv_2309_01080
