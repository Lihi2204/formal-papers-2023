module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daria Bolbot, Dimitrios Mitsotakis,
   Athanasios E. Tzavaras, "Dispersive shocks in diffusive-dispersive approximations of
   elasticity and quantum-hydrodynamics", arXiv:2301.00197, https://arxiv.org/abs/2301.00197.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00197.QHDConvergence
public import Papers.arxiv_2301_00197.QHDReduction

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Galilean-Boosted QHD Convergence and Figure 4 Polytropic Witness

This module completes Section 4.3 (`Theorem 7`, lines 1419–1473) of
Bolbot–Mitsotakis–Tzavaras (`arXiv:2301.00197`) on top of the direct-frame convergence theorems in
`QHDConvergence.lean`:

1. **Galilean-boosted Theorem 7 (`TQHD`)**: `qhd_twoShock_galilean_convergence` (boosting by
   `κ = -uᵣ` so `s' = s - uᵣ > 0`) and `qhd_oneShock_galilean_convergence` (boosting by `κ = -uₗ`
   so `s' = s - uₗ < 0`), paired with explicit nonexistence of fixed-frame QHD traveling waves
   when `s ≤ 0` (2-shocks) or `s ≥ 0` (1-shocks).
2. **Figure 4 polytropic witness**: `qhd_polytropic_twoShock_convergence_witness` for
   `p(ρ) = ρ^{7/5}`, `ρₗ = 3/2`, `ρᵣ = 1`, `uᵣ = 0`, `δ(ε) = ε^{3/2}` as `ε → 0⁺`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Source: `mod-disp.tex` (Section 4.3, lines 1419–1473).
* Theorem 7 (`\label{TQHD}`, Galilean boost & speed-sign split):
  `qhd_twoShock_galilean_convergence`, `qhd_oneShock_galilean_convergence`.
* Figure 4 (`\label{fig:PSqhd}`, lines 1465–1473): `qhd_polytropic_twoShock_convergence_witness`.

## Formalization Notes

* Fixed-frame Theorem 7 (`TQHD`, lines 1457–1463) omits the speed sign requirement `0 < s`
  (2-shocks) and `s < 0` (1-shocks): because line 1438 erroneously assumes fixed-`ε` Galilean
  invariance, fixed-frame QHD traveling waves do not exist at all for Lax 2-shocks with `s ≤ 0` or
  Lax 1-shocks with `s ≥ 0` (`qhd_twoShock_nonexistence_of_nonpos_speed`,
  `qhd_oneShock_nonexistence_of_nonneg_speed`; see `ErrataQHD.lean`). The theorems below state both
  boosted-frame convergence (`s' = s - uᵣ > 0` / `s - uₗ < 0`) and fixed-frame nonexistence.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2301_00197

/-! ### 4. Galilean-Boosted Theorem 7 (`TQHD`) -/

section GalileanConvergence

private lemma galilean_twoShock_boost {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₗ uₗ ρᵣ uᵣ s : ℝ} (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s) :
    0 < s - uᵣ ∧
      IsEulerRankineHugoniot p ρₗ (uₗ - uᵣ) ρᵣ 0 (s - uᵣ) ∧
      IsEulerLaxTwoShock p ρₗ (uₗ - uᵣ) ρᵣ 0 (s - uᵣ) := by
  obtain ⟨_, _, _, _, _, hu_lt, hls⟩ := (euler_lax_twoShock_consequences hp hgn hrh).2 hL
  obtain ⟨_, hrh_iff, _, hL_iff⟩ := euler_galilean_invariance (p := p) (-uᵣ)
    (ρₗ := ρₗ) (uₗ := uₗ) (ρᵣ := ρᵣ) (uᵣ := uᵣ) (s := s)
  simp only [← sub_eq_add_neg, sub_self] at hrh_iff hL_iff
  exact ⟨by linarith only [hu_lt, hls], hrh_iff.mpr hrh, hL_iff.mpr hL⟩

private lemma galilean_oneShock_boost {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₗ uₗ ρᵣ uᵣ s : ℝ} (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxOneShock p ρₗ uₗ ρᵣ uᵣ s) :
    s - uₗ < 0 ∧
      IsEulerRankineHugoniot p ρₗ 0 ρᵣ (uᵣ - uₗ) (s - uₗ) ∧
      IsEulerLaxOneShock p ρₗ 0 ρᵣ (uᵣ - uₗ) (s - uₗ) := by
  obtain ⟨_, _, _, _, _, hsl, hu_lt⟩ := (euler_lax_oneShock_consequences hp hgn hrh).2 hL
  obtain ⟨_, hrh_iff, hL_iff, _⟩ := euler_galilean_invariance (p := p) (-uₗ)
    (ρₗ := ρₗ) (uₗ := uₗ) (ρᵣ := ρᵣ) (uᵣ := uᵣ) (s := s)
  simp only [← sub_eq_add_neg, sub_self] at hrh_iff hL_iff
  exact ⟨by linarith only [hsl, hu_lt], hrh_iff.mpr hrh, hL_iff.mpr hL⟩

/-- **Galilean-boosted Theorem 7 (`TQHD`) for arbitrary-speed Lax 2-shocks**: boosting by
`κ = -uᵣ` yields `s' = s - uᵣ > 0` and a unique midpoint-normalized boosted QHD traveling wave
converging strongly as `ε, δ → 0` with `δ = o(ε)` to the boosted Euler 2-shock
`(ρₗ, uₗ - uᵣ) → (ρᵣ, 0)` of speed `s - uᵣ`. When `0 < s`, fixed-frame waves map via viscosity
rescaling `s' * ε₂ = s * ε₁`; when `s ≤ 0`, no fixed-frame QHD traveling wave exists. -/
theorem qhd_twoShock_galilean_convergence {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₗ uₗ ρᵣ uᵣ s : ℝ} (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s) :
    let s' := s - uᵣ
    let uₗ' := uₗ - uᵣ
    0 < s' ∧ IsEulerRankineHugoniot p ρₗ uₗ' ρᵣ 0 s' ∧ IsEulerLaxTwoShock p ρₗ uₗ' ρᵣ 0 s' ∧
      (0 < s → ∀ {ε₁ ε₂ δ : ℝ} {ρ j : ℝ → ℝ}, 0 < ε₁ → 0 < ε₂ → 0 < δ → s' * ε₂ = s * ε₁ →
        (IsQHDTravelingWave p ε₂ δ s' ρₗ uₗ' ρᵣ 0 ρ (fun τ ↦ j τ - uᵣ * ρ τ) ↔
          IsQHDTravelingWave p ε₁ δ s ρₗ uₗ ρᵣ uᵣ ρ j)) ∧
      (s ≤ 0 → ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
        ¬ ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j) ∧
      ∃ C_ρ C_j C_u kₗ kᵣ : ℝ, 0 < C_ρ ∧ 0 < C_j ∧ 0 < C_u ∧ 0 < kₗ ∧ 0 < kᵣ ∧
        (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
          ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ s' ρₗ uₗ' ρᵣ 0 ρ j ∧
            ρ 0 = Real.sqrt (ρₗ * ρᵣ) ∧ (∀ τ ≤ 0, Real.sqrt (ρₗ * ρᵣ) ≤ ρ τ) ∧
            (∀ τ ≤ 0, deriv ρ τ < 0) ∧
            (∀ ρ' j' : ℝ → ℝ, IsQHDTravelingWave p ε δ s' ρₗ uₗ' ρᵣ 0 ρ' j' →
              ρ' 0 = Real.sqrt (ρₗ * ρᵣ) → (∀ τ ≤ 0, deriv ρ' τ < 0) →
              ρ' = ρ ∧ j' = j)) ∧
        (∀ {ε δ : ℝ} {ρ j : ℝ → ℝ}, 0 < ε → 0 < δ →
          IsQHDTravelingWave p ε δ s' ρₗ uₗ' ρᵣ 0 ρ j →
          ρ 0 = Real.sqrt (ρₗ * ρᵣ) → (∀ τ ≤ 0, deriv ρ τ < 0) →
          let R_md := min (2 * s' * (ε / δ)) (1 / (2 * s' * ε))
          (∀ x t : ℝ,
            |ρ ((x - s' * t) / Real.sqrt δ) - elShockWave ρₗ ρᵣ s' x t| ≤
              (if x < s' * t then C_ρ * Real.exp (kₗ * R_md * (x - s' * t))
              else C_ρ * Real.exp (-kᵣ * R_md * (x - s' * t))) ∧
            |j ((x - s' * t) / Real.sqrt δ) - elShockWave (ρₗ * uₗ') 0 s' x t| ≤
              (if x < s' * t then C_j * Real.exp (kₗ * R_md * (x - s' * t))
              else C_j * Real.exp (-kᵣ * R_md * (x - s' * t))) ∧
            |j ((x - s' * t) / Real.sqrt δ) / ρ ((x - s' * t) / Real.sqrt δ) -
                elShockWave uₗ' 0 s' x t| ≤
              (if x < s' * t then C_u * Real.exp (kₗ * R_md * (x - s' * t))
              else C_u * Real.exp (-kᵣ * R_md * (x - s' * t)))) ∧
          (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
            (∫ x in a..b, |ρ ((x - s' * t) / Real.sqrt δ) - elShockWave ρₗ ρᵣ s' x t| ^ q ≤
              C_ρ ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))) ∧
            (∫ x in a..b,
                |j ((x - s' * t) / Real.sqrt δ) - elShockWave (ρₗ * uₗ') 0 s' x t| ^ q ≤
              C_j ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))) ∧
            (∫ x in a..b, |j ((x - s' * t) / Real.sqrt δ) / ρ ((x - s' * t) / Real.sqrt δ) -
                elShockWave uₗ' 0 s' x t| ^ q ≤
              C_u ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))))) ∧
        (∀ {l : Filter (ℝ × ℝ)} {ρ j : ℝ × ℝ → ℝ → ℝ},
          (∀ᶠ z in l, 0 < z.1 ∧ 0 < z.2 ∧
            IsQHDTravelingWave p z.1 z.2 s' ρₗ uₗ' ρᵣ 0 (ρ z) (j z) ∧
            ρ z 0 = Real.sqrt (ρₗ * ρᵣ) ∧ (∀ τ ≤ 0, deriv (ρ z) τ < 0)) →
          Tendsto Prod.fst l (𝓝 0) → Tendsto (fun z : ℝ × ℝ ↦ z.2 / z.1) l (𝓝 0) →
          (∀ {x t : ℝ}, x ≠ s' * t →
            Tendsto (fun z ↦ ρ z ((x - s' * t) / Real.sqrt z.2))
              l (𝓝 (elShockWave ρₗ ρᵣ s' x t)) ∧
            Tendsto (fun z ↦ j z ((x - s' * t) / Real.sqrt z.2))
              l (𝓝 (elShockWave (ρₗ * uₗ') 0 s' x t)) ∧
            Tendsto (fun z ↦ j z ((x - s' * t) / Real.sqrt z.2) /
                ρ z ((x - s' * t) / Real.sqrt z.2))
              l (𝓝 (elShockWave uₗ' 0 s' x t))) ∧
          (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
            Tendsto (fun z ↦ ∫ x in a..b,
                |ρ z ((x - s' * t) / Real.sqrt z.2) - elShockWave ρₗ ρᵣ s' x t| ^ q) l (𝓝 0) ∧
            Tendsto (fun z ↦ ∫ x in a..b,
                |j z ((x - s' * t) / Real.sqrt z.2) -
                  elShockWave (ρₗ * uₗ') 0 s' x t| ^ q) l (𝓝 0) ∧
            Tendsto (fun z ↦ ∫ x in a..b,
                |j z ((x - s' * t) / Real.sqrt z.2) / ρ z ((x - s' * t) / Real.sqrt z.2) -
                  elShockWave uₗ' 0 s' x t| ^ q) l (𝓝 0))) := by
  intro s' uₗ'
  obtain ⟨hs', hrh', hL'⟩ := galilean_twoShock_boost hp hgn hrh hL
  refine ⟨hs', hrh', hL', fun _ {ε₁ ε₂ δ ρ j} hε₁ hε₂ hδ hdamp ↦ ?_,
    fun hs_le {ε δ} hε hδ ↦ qhd_twoShock_nonexistence_of_nonpos_speed hp hgn hrh hL hs_le hε hδ,
    ?_⟩
  · have hgal := isQHDTravelingWave_galilean_iff (p := p) (hp.of_le (by norm_num))
      hε₁ hε₂ hδ (κ := -uᵣ) (s := s) (ρₗ := ρₗ) (uₗ := uₗ) (ρᵣ := ρᵣ) (uᵣ := uᵣ)
      (ρ := ρ) (j := j) (by simpa [s', ← sub_eq_add_neg] using hdamp)
    simpa only [← sub_eq_add_neg, sub_self, neg_mul] using hgal
  · simpa only [mul_zero] using qhd_twoShock_midpoint_convergence hp hgn hrh' hL' hs'

/-- **Galilean-boosted Theorem 7 (`TQHD`) for arbitrary-speed Lax 1-shocks**: boosting by
`κ = -uₗ` yields `s' = s - uₗ < 0` and a unique midpoint-normalized boosted QHD traveling wave
converging strongly as `ε, δ → 0` with `δ = o(ε)` to the boosted Euler 1-shock
`(ρₗ, 0) → (ρᵣ, uᵣ - uₗ)` of speed `s - uₗ`. When `s < 0`, fixed-frame waves map via viscosity
rescaling `s' * ε₂ = s * ε₁`; when `0 ≤ s`, no fixed-frame QHD traveling wave exists. -/
theorem qhd_oneShock_galilean_convergence {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₗ uₗ ρᵣ uᵣ s : ℝ} (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxOneShock p ρₗ uₗ ρᵣ uᵣ s) :
    let s' := s - uₗ
    let uᵣ' := uᵣ - uₗ
    s' < 0 ∧ IsEulerRankineHugoniot p ρₗ 0 ρᵣ uᵣ' s' ∧ IsEulerLaxOneShock p ρₗ 0 ρᵣ uᵣ' s' ∧
      (s < 0 → ∀ {ε₁ ε₂ δ : ℝ} {ρ j : ℝ → ℝ}, 0 < ε₁ → 0 < ε₂ → 0 < δ → s' * ε₂ = s * ε₁ →
        (IsQHDTravelingWave p ε₂ δ s' ρₗ 0 ρᵣ uᵣ' ρ (fun τ ↦ j τ - uₗ * ρ τ) ↔
          IsQHDTravelingWave p ε₁ δ s ρₗ uₗ ρᵣ uᵣ ρ j)) ∧
      (0 ≤ s → ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
        ¬ ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j) ∧
      ∃ C_ρ C_j C_u kₗ kᵣ : ℝ, 0 < C_ρ ∧ 0 < C_j ∧ 0 < C_u ∧ 0 < kₗ ∧ 0 < kᵣ ∧
        (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
          ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ s' ρₗ 0 ρᵣ uᵣ' ρ j ∧
            ρ 0 = Real.sqrt (ρₗ * ρᵣ) ∧ (∀ τ ≥ 0, Real.sqrt (ρₗ * ρᵣ) ≤ ρ τ) ∧
            (∀ τ ≥ 0, 0 < deriv ρ τ) ∧
            (∀ ρ' j' : ℝ → ℝ, IsQHDTravelingWave p ε δ s' ρₗ 0 ρᵣ uᵣ' ρ' j' →
              ρ' 0 = Real.sqrt (ρₗ * ρᵣ) → (∀ τ ≥ 0, 0 < deriv ρ' τ) →
              ρ' = ρ ∧ j' = j)) ∧
        (∀ {ε δ : ℝ} {ρ j : ℝ → ℝ}, 0 < ε → 0 < δ →
          IsQHDTravelingWave p ε δ s' ρₗ 0 ρᵣ uᵣ' ρ j →
          ρ 0 = Real.sqrt (ρₗ * ρᵣ) → (∀ τ ≥ 0, 0 < deriv ρ τ) →
          let R_md := min (2 * (-s') * (ε / δ)) (1 / (2 * (-s') * ε))
          (∀ x t : ℝ,
            |ρ ((x - s' * t) / Real.sqrt δ) - elShockWave ρₗ ρᵣ s' x t| ≤
              (if x < s' * t then C_ρ * Real.exp (kₗ * R_md * (x - s' * t))
              else C_ρ * Real.exp (-kᵣ * R_md * (x - s' * t))) ∧
            |j ((x - s' * t) / Real.sqrt δ) - elShockWave 0 (ρᵣ * uᵣ') s' x t| ≤
              (if x < s' * t then C_j * Real.exp (kₗ * R_md * (x - s' * t))
              else C_j * Real.exp (-kᵣ * R_md * (x - s' * t))) ∧
            |j ((x - s' * t) / Real.sqrt δ) / ρ ((x - s' * t) / Real.sqrt δ) -
                elShockWave 0 uᵣ' s' x t| ≤
              (if x < s' * t then C_u * Real.exp (kₗ * R_md * (x - s' * t))
              else C_u * Real.exp (-kᵣ * R_md * (x - s' * t)))) ∧
          (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
            (∫ x in a..b, |ρ ((x - s' * t) / Real.sqrt δ) - elShockWave ρₗ ρᵣ s' x t| ^ q ≤
              C_ρ ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))) ∧
            (∫ x in a..b,
                |j ((x - s' * t) / Real.sqrt δ) - elShockWave 0 (ρᵣ * uᵣ') s' x t| ^ q ≤
              C_j ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))) ∧
            (∫ x in a..b, |j ((x - s' * t) / Real.sqrt δ) / ρ ((x - s' * t) / Real.sqrt δ) -
                elShockWave 0 uᵣ' s' x t| ^ q ≤
              C_u ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))))) ∧
        (∀ {l : Filter (ℝ × ℝ)} {ρ j : ℝ × ℝ → ℝ → ℝ},
          (∀ᶠ z in l, 0 < z.1 ∧ 0 < z.2 ∧
            IsQHDTravelingWave p z.1 z.2 s' ρₗ 0 ρᵣ uᵣ' (ρ z) (j z) ∧
            ρ z 0 = Real.sqrt (ρₗ * ρᵣ) ∧ (∀ τ ≥ 0, 0 < deriv (ρ z) τ)) →
          Tendsto Prod.fst l (𝓝 0) → Tendsto (fun z : ℝ × ℝ ↦ z.2 / z.1) l (𝓝 0) →
          (∀ {x t : ℝ}, x ≠ s' * t →
            Tendsto (fun z ↦ ρ z ((x - s' * t) / Real.sqrt z.2))
              l (𝓝 (elShockWave ρₗ ρᵣ s' x t)) ∧
            Tendsto (fun z ↦ j z ((x - s' * t) / Real.sqrt z.2))
              l (𝓝 (elShockWave 0 (ρᵣ * uᵣ') s' x t)) ∧
            Tendsto (fun z ↦ j z ((x - s' * t) / Real.sqrt z.2) /
                ρ z ((x - s' * t) / Real.sqrt z.2))
              l (𝓝 (elShockWave 0 uᵣ' s' x t))) ∧
          (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
            Tendsto (fun z ↦ ∫ x in a..b,
                |ρ z ((x - s' * t) / Real.sqrt z.2) - elShockWave ρₗ ρᵣ s' x t| ^ q) l (𝓝 0) ∧
            Tendsto (fun z ↦ ∫ x in a..b,
                |j z ((x - s' * t) / Real.sqrt z.2) -
                  elShockWave 0 (ρᵣ * uᵣ') s' x t| ^ q) l (𝓝 0) ∧
            Tendsto (fun z ↦ ∫ x in a..b,
                |j z ((x - s' * t) / Real.sqrt z.2) / ρ z ((x - s' * t) / Real.sqrt z.2) -
                  elShockWave 0 uᵣ' s' x t| ^ q) l (𝓝 0))) := by
  intro s' uᵣ'
  obtain ⟨hs', hrh', hL'⟩ := galilean_oneShock_boost hp hgn hrh hL
  refine ⟨hs', hrh', hL', fun _ {ε₁ ε₂ δ ρ j} hε₁ hε₂ hδ hdamp ↦ ?_,
    fun hs_ge {ε δ} hε hδ ↦ qhd_oneShock_nonexistence_of_nonneg_speed hp hgn hrh hL hs_ge hε hδ,
    ?_⟩
  · have hgal := isQHDTravelingWave_galilean_iff (p := p) (hp.of_le (by norm_num))
      hε₁ hε₂ hδ (κ := -uₗ) (s := s) (ρₗ := ρₗ) (uₗ := uₗ) (ρᵣ := ρᵣ) (uᵣ := uᵣ)
      (ρ := ρ) (j := j) (by simpa [s', ← sub_eq_add_neg] using hdamp)
    simpa only [← sub_eq_add_neg, sub_self, neg_mul] using hgal
  · simpa only [mul_zero] using qhd_oneShock_midpoint_convergence hp hgn hrh' hL' hs'

end GalileanConvergence

/-! ### 5. Figure 4 Concrete Polytropic Convergence Witness -/

section PolytropicConvergenceWitness

/-- **Concrete Figure 4 convergence witness** (`mod-disp.tex` lines 1465–1473): for polytropic
pressure `p(ρ) = ρ^{7/5}`, end states `ρₗ = 3/2`, `ρᵣ = 1`, `uᵣ = 0`, and moderate dispersion
`δ(ε) = ε^{3/2}`, both the midpoint-normalized and small-`ε` `firstMin`-normalized QHD traveling
waves exist uniquely and converge strongly (pointwise outside `x = s t` and in `L^q_loc`) to
`elShockWave` as `ε → 0⁺`. -/
theorem qhd_polytropic_twoShock_convergence_witness :
    let p : ℝ → ℝ := fun ρ ↦ ρ ^ (7 / 5 : ℝ)
    let ρₗ : ℝ := 3 / 2
    let ρᵣ : ℝ := 1
    let uᵣ : ℝ := 0
    let δ : ℝ → ℝ := fun ε ↦ ε ^ (3 / 2 : ℝ)
    ∃ uₗ s : ℝ, 0 < uₗ ∧ uₗ < s ∧
      IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s ∧
      IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s ∧
      (∃ ρ_mid j_mid : ℝ → ℝ → ℝ,
        (∀ {ε : ℝ}, 0 < ε →
          IsQHDTravelingWave p ε (δ ε) s ρₗ uₗ ρᵣ uᵣ (ρ_mid ε) (j_mid ε) ∧
          ρ_mid ε 0 = Real.sqrt (ρₗ * ρᵣ) ∧ (∀ τ ≤ 0, deriv (ρ_mid ε) τ < 0)) ∧
        (∀ {x t : ℝ}, x ≠ s * t →
          Tendsto (fun ε ↦ ρ_mid ε ((x - s * t) / Real.sqrt (δ ε)))
            (𝓝[>] 0) (𝓝 (elShockWave ρₗ ρᵣ s x t)) ∧
          Tendsto (fun ε ↦ j_mid ε ((x - s * t) / Real.sqrt (δ ε)))
            (𝓝[>] 0) (𝓝 (elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t)) ∧
          Tendsto (fun ε ↦ j_mid ε ((x - s * t) / Real.sqrt (δ ε)) /
              ρ_mid ε ((x - s * t) / Real.sqrt (δ ε)))
            (𝓝[>] 0) (𝓝 (elShockWave uₗ uᵣ s x t))) ∧
        (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
          Tendsto (fun ε ↦ ∫ x in a..b,
              |ρ_mid ε ((x - s * t) / Real.sqrt (δ ε)) - elShockWave ρₗ ρᵣ s x t| ^ q)
            (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε ↦ ∫ x in a..b,
              |j_mid ε ((x - s * t) / Real.sqrt (δ ε)) -
                elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ^ q)
            (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε ↦ ∫ x in a..b,
              |j_mid ε ((x - s * t) / Real.sqrt (δ ε)) /
                  ρ_mid ε ((x - s * t) / Real.sqrt (δ ε)) - elShockWave uₗ uᵣ s x t| ^ q)
            (𝓝[>] 0) (𝓝 0))) ∧
      (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ ρ_fm j_fm : ℝ → ℝ → ℝ,
        (∀ {ε : ℝ}, ε ∈ Ioo 0 ε₀ →
          IsQHDTravelingWave p ε (δ ε) s ρₗ uₗ ρᵣ uᵣ (ρ_fm ε) (j_fm ε) ∧
          deriv (ρ_fm ε) 0 = 0 ∧ ρ_fm ε 0 < ρᵣ ∧ (∀ τ < 0, deriv (ρ_fm ε) τ < 0)) ∧
        (∀ {x t : ℝ}, x ≠ s * t →
          Tendsto (fun ε ↦ ρ_fm ε ((x - s * t) / Real.sqrt (δ ε)))
            (𝓝[>] 0) (𝓝 (elShockWave ρₗ ρᵣ s x t)) ∧
          Tendsto (fun ε ↦ j_fm ε ((x - s * t) / Real.sqrt (δ ε)))
            (𝓝[>] 0) (𝓝 (elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t)) ∧
          Tendsto (fun ε ↦ j_fm ε ((x - s * t) / Real.sqrt (δ ε)) /
              ρ_fm ε ((x - s * t) / Real.sqrt (δ ε)))
            (𝓝[>] 0) (𝓝 (elShockWave uₗ uᵣ s x t))) ∧
        (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
          Tendsto (fun ε ↦ ∫ x in a..b,
              |ρ_fm ε ((x - s * t) / Real.sqrt (δ ε)) - elShockWave ρₗ ρᵣ s x t| ^ q)
            (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε ↦ ∫ x in a..b,
              |j_fm ε ((x - s * t) / Real.sqrt (δ ε)) -
                elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ^ q)
            (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε ↦ ∫ x in a..b,
              |j_fm ε ((x - s * t) / Real.sqrt (δ ε)) /
                  ρ_fm ε ((x - s * t) / Real.sqrt (δ ε)) - elShockWave uₗ uᵣ s x t| ^ q)
            (𝓝[>] 0) (𝓝 0))) := by
  intro p ρₗ ρᵣ uᵣ δ
  obtain ⟨hp_cd, hgn⟩ := hasEulerGenuineNonlinearity_rpow (by norm_num : (0 : ℝ) < 7 / 5)
  obtain ⟨uₗ, s, huₗ, huls, hrh, hL, _, _⟩ := qhd_polytropic_twoShock_witness
  have hs : 0 < s := huₗ.trans huls
  have hpos_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ 0 < δ ε :=
    eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ⟨hε, Real.rpow_pos_of_pos hε _⟩
  have hε_lim : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
  have hδ_o : Tendsto (fun ε : ℝ ↦ δ ε / ε) (𝓝[>] 0) (𝓝 0) := by
    have heq : (fun ε : ℝ ↦ δ ε / ε) =ᶠ[𝓝[>] 0] fun ε : ℝ ↦ ε ^ (1 / 2 : ℝ) :=
      eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ by
        dsimp [δ]
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hε, Real.rpow_one,
          mul_div_cancel_left₀ _ hε.ne']
    have hcont : ContinuousAt (fun ε : ℝ ↦ ε ^ (1 / 2 : ℝ)) 0 :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt
    have hlim : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact hlim.congr' heq.symm
  have hweak : Tendsto (fun ε : ℝ ↦ ε / Real.sqrt (δ ε)) (𝓝[>] 0) (𝓝 0) := by
    have heq : (fun ε : ℝ ↦ ε / Real.sqrt (δ ε)) =ᶠ[𝓝[>] 0] fun ε : ℝ ↦ ε ^ (1 / 4 : ℝ) :=
      eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ by
        dsimp [δ]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]
        have hmul : ε ^ (1 / 4 : ℝ) * ε ^ (3 / 2 * (1 / 2) : ℝ) = ε := by
          rw [← Real.rpow_add hε]; norm_num
        exact (div_eq_iff (Real.rpow_pos_of_pos hε _).ne').mpr hmul.symm
    have hcont : ContinuousAt (fun ε : ℝ ↦ ε ^ (1 / 4 : ℝ)) 0 :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousAt
    have hlim : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact hlim.congr' heq.symm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hex_mid, _⟩ :=
    qhd_twoShock_midpoint_convergence hp_cd hgn hrh hL hs
  let ρ_mid : ℝ → ℝ → ℝ := fun ε ↦
    if hε : 0 < ε then Classical.choose (hex_mid hε (Real.rpow_pos_of_pos hε (3 / 2 : ℝ)))
    else fun _ ↦ 1
  let j_mid : ℝ → ℝ → ℝ := fun ε ↦
    if hε : 0 < ε then
      Classical.choose (Classical.choose_spec
        (hex_mid hε (Real.rpow_pos_of_pos hε (3 / 2 : ℝ))))
    else fun _ ↦ 0
  have hmid_spec : ∀ {ε : ℝ} (hε : 0 < ε),
      IsQHDTravelingWave p ε (δ ε) s ρₗ uₗ ρᵣ uᵣ (ρ_mid ε) (j_mid ε) ∧
      ρ_mid ε 0 = Real.sqrt (ρₗ * ρᵣ) ∧ (∀ τ ≤ 0, deriv (ρ_mid ε) τ < 0) := fun hε ↦ by
    have hs1 := Classical.choose_spec
      (Classical.choose_spec (hex_mid hε (Real.rpow_pos_of_pos hε (3 / 2 : ℝ))))
    dsimp [ρ_mid, j_mid, δ]; rw [dite_eq_left hε, dite_eq_left hε]
    exact ⟨hs1.1, hs1.2.1, hs1.2.2.2.1⟩
  have hmid_conv := qhd_twoShock_midpoint_tendsto hp_cd hgn hrh hL hs hpos_ev
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ hmid_spec hε) hε_lim hδ_o
  obtain ⟨c₀, _, _, _, _, _, hc₀, _, _, _, _, _, hex_fm, _⟩ :=
    qhd_twoShock_firstMax_convergence hp_cd hgn hrh hL hs
  have hlt_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 2 * s * ε / Real.sqrt (δ ε) < c₀ := by
    have hlim : Tendsto (fun ε : ℝ ↦ 2 * s * (ε / Real.sqrt (δ ε))) (𝓝[>] 0) (𝓝 0) := by
      simpa using hweak.const_mul (2 * s)
    exact (hlim.eventually (Iio_mem_nhds hc₀)).mono fun ε hε ↦ by
      simpa [mul_div_assoc] using hε
  obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := Metric.mem_nhdsWithin_iff.mp hlt_ev
  have hε₀_sub : ∀ {ε : ℝ}, ε ∈ Ioo 0 ε₀ → 2 * s * ε / Real.sqrt (δ ε) < c₀ := fun {ε} hε ↦
    hε₀_ball ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2),
      hε.1⟩
  let ρ_fm : ℝ → ℝ → ℝ := fun ε ↦
    if hε : ε ∈ Ioo 0 ε₀ then
      Classical.choose (hex_fm hε.1 (Real.rpow_pos_of_pos hε.1 (3 / 2 : ℝ)) (hε₀_sub hε))
    else fun _ ↦ 1
  let j_fm : ℝ → ℝ → ℝ := fun ε ↦
    if hε : ε ∈ Ioo 0 ε₀ then
      Classical.choose (Classical.choose_spec
        (hex_fm hε.1 (Real.rpow_pos_of_pos hε.1 (3 / 2 : ℝ)) (hε₀_sub hε)))
    else fun _ ↦ 0
  have hfm_spec : ∀ {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀),
      IsQHDTravelingWave p ε (δ ε) s ρₗ uₗ ρᵣ uᵣ (ρ_fm ε) (j_fm ε) ∧
      deriv (ρ_fm ε) 0 = 0 ∧ ρ_fm ε 0 < ρᵣ ∧ (∀ τ < 0, deriv (ρ_fm ε) τ < 0) := fun hε ↦ by
    have hs1 := Classical.choose_spec
      (Classical.choose_spec (hex_fm hε.1 (Real.rpow_pos_of_pos hε.1 (3 / 2 : ℝ)) (hε₀_sub hε)))
    dsimp [ρ_fm, j_fm, δ]; rw [dite_eq_left hε, dite_eq_left hε]
    exact ⟨hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1⟩
  have hfm_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      IsQHDTravelingWave p ε (δ ε) s ρₗ uₗ ρᵣ uᵣ (ρ_fm ε) (j_fm ε) ∧
      deriv (ρ_fm ε) 0 = 0 ∧ ρ_fm ε 0 < ρᵣ ∧ (∀ τ < 0, deriv (ρ_fm ε) τ < 0) :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hε₀_pos) fun ε hε ↦ hfm_spec hε
  have hfm_conv := qhd_twoShock_firstMax_tendsto hp_cd hgn hrh hL hs hpos_ev hfm_ev
    hε_lim hδ_o hweak
  exact ⟨uₗ, s, huₗ, huls, hrh, hL,
    ⟨ρ_mid, j_mid, fun {ε} hε ↦ hmid_spec hε, hmid_conv.1, hmid_conv.2⟩,
    ⟨ε₀, hε₀_pos, ρ_fm, j_fm, fun {ε} hε ↦ hfm_spec hε, hfm_conv.1, hfm_conv.2⟩⟩

end PolytropicConvergenceWitness

end Papers.arxiv_2301_00197
