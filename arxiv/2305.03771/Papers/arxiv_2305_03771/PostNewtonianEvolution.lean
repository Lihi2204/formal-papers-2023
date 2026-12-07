module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayak Datta, "Horizon fluxes of binary
   black holes in eccentric orbits", arXiv:2305.03771 (v2), https://arxiv.org/abs/2305.03771v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03771.TidalMoments
public import Papers.arxiv_2305_03771.EccentricityPerturbation
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Post-Newtonian Eccentricity Evolution and 1.5PN Integrating Factors

Formalizes Section 5B (Equations (21) and (28)–(40)) of Sayak Datta,
*Horizon fluxes of binary black holes in eccentric orbits* (`arXiv:2305.03771v2`), under
standard Lean axioms: 1.5PN evolution coefficients `(𝒩_n, 𝒩_1, 𝒩_hered, ℰ_n, ℰ_1, ℰ_hered)`,
the dissipative ODEs `dn/dt`, `dξ/dt`, `de_t/dt`, partial derivatives of `ξ(e_t, ξ_ϕ)` and
total chain rule for `de_t/dξ_ϕ`, 1.5PN expansions of `f₁(ξ_ϕ)` and `f₃(ξ_ϕ)`, explicit 1.5PN
integrating factors `A(ξ_ϕ)`, `A₂(ξ_ϕ)`, `B(ξ_ϕ)`, and `A(ξ_ϕ) B(ξ_ϕ)` connected to
`EccentricityPerturbation`, and a formal refutation of the prose typo `x = ξ^{2/3}` in favor of
the repaired `x = ξ_ϕ^{2/3}` convention.
-/

public section

namespace Papers.arxiv_2305_03771

open Filter MeasureTheory Set
open scoped Asymptotics Topology

/-! ## 1.5PN Evolution Coefficients (Eqs. 30–36) -/

/-- Newtonian mean-motion flux coefficient `𝒩_n(e_t) = (96 + 292 e_t^2 + 37 e_t^4) / 5`. -/
noncomputable def arunNn (eₜ : ℝ) : ℝ := (1 / 5 : ℝ) * (96 + 292 * eₜ ^ 2 + 37 * eₜ ^ 4)
theorem arunNn_def : arunNn = fun eₜ ↦ (1 / 5 : ℝ) * (96 + 292 * eₜ ^ 2 + 37 * eₜ ^ 4) := by rfl
@[simp, grind =] theorem arunNn_apply (eₜ : ℝ) :
    arunNn eₜ = (1 / 5 : ℝ) * (96 + 292 * eₜ ^ 2 + 37 * eₜ ^ 4) := by rfl
/-- Positivity of `arunNn` for all eccentricities. -/
theorem arunNn_pos (eₜ : ℝ) : 0 < arunNn eₜ := by rw [arunNn_apply]; positivity
/-- Non-vanishing of `arunNn` for all eccentricities. -/
theorem arunNn_ne_zero (eₜ : ℝ) : arunNn eₜ ≠ 0 := (arunNn_pos eₜ).ne'

/-- 1PN mean-motion flux coefficient `𝒩₁(η, e_t)`. -/
noncomputable def arunN1 (η eₜ : ℝ) : ℝ :=
  (-(4846 / 35 : ℝ) - 264 * η / 5 + eₜ ^ 2 * (5001 / 35 - 570 * η) +
    eₜ ^ 4 * (2489 / 4 - 5061 * η / 10) + eₜ ^ 6 * (11717 / 280 - 148 * η / 5)) / (1 - eₜ ^ 2)
theorem arunN1_def : arunN1 = fun η eₜ ↦ (-(4846 / 35 : ℝ) - 264 * η / 5 +
    eₜ ^ 2 * (5001 / 35 - 570 * η) + eₜ ^ 4 * (2489 / 4 - 5061 * η / 10) +
    eₜ ^ 6 * (11717 / 280 - 148 * η / 5)) / (1 - eₜ ^ 2) := by rfl
@[simp, grind =] theorem arunN1_apply (η eₜ : ℝ) : arunN1 η eₜ = (-(4846 / 35 : ℝ) -
    264 * η / 5 + eₜ ^ 2 * (5001 / 35 - 570 * η) + eₜ ^ 4 * (2489 / 4 - 5061 * η / 10) +
    eₜ ^ 6 * (11717 / 280 - 148 * η / 5)) / (1 - eₜ ^ 2) := by rfl

/-- Slow-eccentricity hereditary enhancement function `φ(e_t)` truncated at `O(e_t^4)`. -/
noncomputable def heredEnhancementN (eₜ : ℝ) : ℝ :=
  1 + (2335 / 192 : ℝ) * eₜ ^ 2 + (42955 / 768 : ℝ) * eₜ ^ 4
theorem heredEnhancementN_def : heredEnhancementN = fun eₜ ↦
    1 + (2335 / 192 : ℝ) * eₜ ^ 2 + (42955 / 768 : ℝ) * eₜ ^ 4 := by rfl
@[simp, grind =] theorem heredEnhancementN_apply (eₜ : ℝ) :
    heredEnhancementN eₜ = 1 + (2335 / 192 : ℝ) * eₜ ^ 2 + (42955 / 768 : ℝ) * eₜ ^ 4 := by rfl

/-- Hereditary 1.5PN mean-motion flux coefficient `𝒩_hered(e_t)`. -/
noncomputable def arunNhered (eₜ : ℝ) : ℝ :=
  4 * Real.pi * (96 * (1 - eₜ ^ 2) ^ (7 / 2 : ℝ) / 5) * heredEnhancementN eₜ
theorem arunNhered_def : arunNhered = fun eₜ ↦
    4 * Real.pi * (96 * (1 - eₜ ^ 2) ^ (7 / 2 : ℝ) / 5) * heredEnhancementN eₜ := by rfl
@[simp, grind =] theorem arunNhered_apply (eₜ : ℝ) : arunNhered eₜ =
    4 * Real.pi * (96 * (1 - eₜ ^ 2) ^ (7 / 2 : ℝ) / 5) * heredEnhancementN eₜ := by rfl

/-- Combined 1.5PN mean-motion factor `𝒩_n + x 𝒩_1 + x^{3/2} 𝒩_hered`. -/
noncomputable def arunNTotal (η eₜ x : ℝ) : ℝ :=
  arunNn eₜ + x * arunN1 η eₜ + x ^ (3 / 2 : ℝ) * arunNhered eₜ
theorem arunNTotal_def : arunNTotal = fun η eₜ x ↦
    arunNn eₜ + x * arunN1 η eₜ + x ^ (3 / 2 : ℝ) * arunNhered eₜ := by rfl
@[simp, grind =] theorem arunNTotal_apply (η eₜ x : ℝ) : arunNTotal η eₜ x =
    arunNn eₜ + x * arunN1 η eₜ + x ^ (3 / 2 : ℝ) * arunNhered eₜ := by rfl

/-- Newtonian eccentricity flux coefficient `ℰ_n(e_t) = (304 + 121 e_t^2) / 15`. -/
noncomputable def arunEn (eₜ : ℝ) : ℝ := (304 / 15 : ℝ) + (121 / 15 : ℝ) * eₜ ^ 2
theorem arunEn_def : arunEn = fun eₜ ↦ (304 / 15 : ℝ) + (121 / 15 : ℝ) * eₜ ^ 2 := by rfl
@[simp, grind =] theorem arunEn_apply (eₜ : ℝ) :
    arunEn eₜ = (304 / 15 : ℝ) + (121 / 15 : ℝ) * eₜ ^ 2 := by rfl
/-- Positivity of `arunEn` for all eccentricities. -/
theorem arunEn_pos (eₜ : ℝ) : 0 < arunEn eₜ := by rw [arunEn_apply]; positivity
/-- Non-vanishing of `arunEn` for all eccentricities. -/
theorem arunEn_ne_zero (eₜ : ℝ) : arunEn eₜ ≠ 0 := (arunEn_pos eₜ).ne'

/-- 1PN eccentricity flux coefficient `ℰ₁(η, e_t)`. -/
noncomputable def arunE1 (η eₜ : ℝ) : ℝ :=
  (-(939 / 35 : ℝ) - 4084 * η / 45 + eₜ ^ 2 * (29917 / 105 - 7753 * η / 30) +
    eₜ ^ 4 * (13929 / 280 - 1664 * η / 45)) / (1 - eₜ ^ 2)
theorem arunE1_def : arunE1 = fun η eₜ ↦ (-(939 / 35 : ℝ) - 4084 * η / 45 +
    eₜ ^ 2 * (29917 / 105 - 7753 * η / 30) + eₜ ^ 4 * (13929 / 280 - 1664 * η / 45)) /
    (1 - eₜ ^ 2) := by rfl
@[simp, grind =] theorem arunE1_apply (η eₜ : ℝ) : arunE1 η eₜ = (-(939 / 35 : ℝ) -
    4084 * η / 45 + eₜ ^ 2 * (29917 / 105 - 7753 * η / 30) +
    eₜ ^ 4 * (13929 / 280 - 1664 * η / 45)) / (1 - eₜ ^ 2) := by rfl

/-- Slow-eccentricity hereditary enhancement function `φ_e(e_t)` truncated at `O(e_t^4)`. -/
noncomputable def heredEnhancementE (eₜ : ℝ) : ℝ :=
  1 + (21729 / 3940 : ℝ) * eₜ ^ 2 - (7007 / 788 : ℝ) * eₜ ^ 4
theorem heredEnhancementE_def : heredEnhancementE = fun eₜ ↦
    1 + (21729 / 3940 : ℝ) * eₜ ^ 2 - (7007 / 788 : ℝ) * eₜ ^ 4 := by rfl
@[simp, grind =] theorem heredEnhancementE_apply (eₜ : ℝ) :
    heredEnhancementE eₜ = 1 + (21729 / 3940 : ℝ) * eₜ ^ 2 - (7007 / 788 : ℝ) * eₜ ^ 4 := by rfl

/-- Hereditary 1.5PN eccentricity flux coefficient `ℰ_hered(e_t)`. -/
noncomputable def arunEhered (eₜ : ℝ) : ℝ :=
  (32 / 5 : ℝ) * (985 * (1 - eₜ ^ 2) ^ (5 / 2 : ℝ) / 48) * Real.pi * heredEnhancementE eₜ
theorem arunEhered_def : arunEhered = fun eₜ ↦ (32 / 5 : ℝ) *
    (985 * (1 - eₜ ^ 2) ^ (5 / 2 : ℝ) / 48) * Real.pi * heredEnhancementE eₜ := by rfl
@[simp, grind =] theorem arunEhered_apply (eₜ : ℝ) : arunEhered eₜ = (32 / 5 : ℝ) *
    (985 * (1 - eₜ ^ 2) ^ (5 / 2 : ℝ) / 48) * Real.pi * heredEnhancementE eₜ := by rfl

/-- Combined 1.5PN eccentricity factor `ℰ_n + x ℰ_1 + x^{3/2} ℰ_hered`. -/
noncomputable def arunETotal (η eₜ x : ℝ) : ℝ :=
  arunEn eₜ + x * arunE1 η eₜ + x ^ (3 / 2 : ℝ) * arunEhered eₜ
theorem arunETotal_def : arunETotal = fun η eₜ x ↦
    arunEn eₜ + x * arunE1 η eₜ + x ^ (3 / 2 : ℝ) * arunEhered eₜ := by rfl
@[simp, grind =] theorem arunETotal_apply (η eₜ x : ℝ) : arunETotal η eₜ x =
    arunEn eₜ + x * arunE1 η eₜ + x ^ (3 / 2 : ℝ) * arunEhered eₜ := by rfl

private lemma one_sub_sq_pos {eₜ : ℝ} (he : |eₜ| < 1) : 0 < 1 - eₜ ^ 2 := by
  have ⟨h1, h2⟩ := abs_lt.mp he; nlinarith

private lemma tendsto_rpow_pos_of_pos {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ξ : ℝ ↦ ξ ^ p) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow hp.ne'] using
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds

private lemma rpow_two_thirds_three_halves {ξ : ℝ} (hξ : 0 < ξ) :
    (ξ ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = ξ := by rw [← Real.rpow_mul hξ.le]; norm_num

private lemma arunTotal_pos_eventually {c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀) : ∀ᶠ ξϕ : ℝ in 𝓝[>] 0,
    0 < c₀ + ξϕ ^ (2 / 3 : ℝ) * c₁ + (ξϕ ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) * c₂ := by
  have ht : Tendsto (fun ξϕ : ℝ ↦ c₀ + ξϕ ^ (2 / 3 : ℝ) * c₁ + ξϕ * c₂) (𝓝[>] 0) (𝓝 c₀) := by
    simpa using (tendsto_const_nhds.add ((tendsto_rpow_pos_of_pos
      (by norm_num : (0 : ℝ) < 2 / 3)).mul_const c₁)).add
      (((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul_const c₂)
  filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds hc₀)] with ξϕ hξ hpos
  rwa [rpow_two_thirds_three_halves hξ]

/-- Eventual positivity of `arunNTotal η eₜ (ξ_ϕ^{2/3})` as `ξ_ϕ → 0⁺`. -/
theorem arunNTotal_pos_eventually (η eₜ : ℝ) :
    ∀ᶠ ξϕ in 𝓝[>] 0, 0 < arunNTotal η eₜ (ξϕ ^ (2 / 3 : ℝ)) := by
  simpa only [arunNTotal_apply] using arunTotal_pos_eventually (arunNn_pos eₜ)

/-- Eventual non-vanishing of `arunNTotal η eₜ (ξ_ϕ^{2/3})` as `ξ_ϕ → 0⁺`. -/
theorem arunNTotal_ne_zero_eventually (η eₜ : ℝ) :
    ∀ᶠ ξϕ in 𝓝[>] 0, arunNTotal η eₜ (ξϕ ^ (2 / 3 : ℝ)) ≠ 0 :=
  (arunNTotal_pos_eventually η eₜ).mono fun _ h ↦ h.ne'

/-- Eventual positivity of `arunETotal η eₜ (ξ_ϕ^{2/3})` as `ξ_ϕ → 0⁺`. -/
theorem arunETotal_pos_eventually (η eₜ : ℝ) :
    ∀ᶠ ξϕ in 𝓝[>] 0, 0 < arunETotal η eₜ (ξϕ ^ (2 / 3 : ℝ)) := by
  simpa only [arunETotal_apply] using arunTotal_pos_eventually (arunEn_pos eₜ)

/-- Eventual non-vanishing of `arunETotal η eₜ (ξ_ϕ^{2/3})` as `ξ_ϕ → 0⁺`. -/
theorem arunETotal_ne_zero_eventually (η eₜ : ℝ) :
    ∀ᶠ ξϕ in 𝓝[>] 0, arunETotal η eₜ (ξϕ ^ (2 / 3 : ℝ)) ≠ 0 :=
  (arunETotal_pos_eventually η eₜ).mono fun _ h ↦ h.ne'

/-! ## Dissipative Evolution ODEs and Implicit Chain Rule (Eqs. 21, 28–29) -/

/-- Dissipative mean-motion evolution rate `dn/dt`. -/
noncomputable def meanMotionRate (m η eₜ x : ℝ) : ℝ :=
  η * x ^ (11 / 2 : ℝ) / (m ^ 2 * (1 - eₜ ^ 2) ^ (7 / 2 : ℝ)) * arunNTotal η eₜ x
theorem meanMotionRate_def : meanMotionRate = fun m η eₜ x ↦
    η * x ^ (11 / 2 : ℝ) / (m ^ 2 * (1 - eₜ ^ 2) ^ (7 / 2 : ℝ)) * arunNTotal η eₜ x := by rfl
@[simp, grind =] theorem meanMotionRate_apply (m η eₜ x : ℝ) : meanMotionRate m η eₜ x =
    η * x ^ (11 / 2 : ℝ) / (m ^ 2 * (1 - eₜ ^ 2) ^ (7 / 2 : ℝ)) * arunNTotal η eₜ x := by rfl

/-- Dissipative dimensionless radial-frequency evolution rate `dξ/dt = m (dn/dt)`. -/
noncomputable def radialFreqRate (m η eₜ x : ℝ) : ℝ := m * meanMotionRate m η eₜ x
theorem radialFreqRate_def : radialFreqRate = fun m η eₜ x ↦ m * meanMotionRate m η eₜ x := by rfl
@[simp, grind =] theorem radialFreqRate_apply (m η eₜ x : ℝ) :
    radialFreqRate m η eₜ x = m * meanMotionRate m η eₜ x := by rfl

/-- Dissipative time-eccentricity evolution rate `de_t/dt`. -/
noncomputable def eccentricityRate (m η eₜ x : ℝ) : ℝ :=
  -eₜ * η * x ^ 4 / (m * (1 - eₜ ^ 2) ^ (5 / 2 : ℝ)) * arunETotal η eₜ x
theorem eccentricityRate_def : eccentricityRate = fun m η eₜ x ↦
    -eₜ * η * x ^ 4 / (m * (1 - eₜ ^ 2) ^ (5 / 2 : ℝ)) * arunETotal η eₜ x := by rfl
@[simp, grind =] theorem eccentricityRate_apply (m η eₜ x : ℝ) : eccentricityRate m η eₜ x =
    -eₜ * η * x ^ 4 / (m * (1 - eₜ ^ 2) ^ (5 / 2 : ℝ)) * arunETotal η eₜ x := by rfl

/-- Partial derivative `∂ξ/∂ξ_ϕ` of `radialFreqOfAzimuthal η eₜ ξϕ`. -/
noncomputable def dRadialFreq_dAzimuthal (η eₜ ξϕ : ℝ) : ℝ :=
  1 - 5 * ξϕ ^ (2 / 3 : ℝ) / (1 - eₜ ^ 2) -
    7 * (18 - 28 * η + (51 - 26 * η) * eₜ ^ 2) * ξϕ ^ (4 / 3 : ℝ) / (12 * (1 - eₜ ^ 2) ^ 2)
theorem dRadialFreq_dAzimuthal_def : dRadialFreq_dAzimuthal = fun η eₜ ξϕ ↦ 1 -
    5 * ξϕ ^ (2 / 3 : ℝ) / (1 - eₜ ^ 2) - 7 * (18 - 28 * η + (51 - 26 * η) * eₜ ^ 2) *
    ξϕ ^ (4 / 3 : ℝ) / (12 * (1 - eₜ ^ 2) ^ 2) := by rfl
@[simp, grind =] theorem dRadialFreq_dAzimuthal_apply (η eₜ ξϕ : ℝ) :
    dRadialFreq_dAzimuthal η eₜ ξϕ = 1 - 5 * ξϕ ^ (2 / 3 : ℝ) / (1 - eₜ ^ 2) - 7 *
    (18 - 28 * η + (51 - 26 * η) * eₜ ^ 2) * ξϕ ^ (4 / 3 : ℝ) / (12 * (1 - eₜ ^ 2) ^ 2) := by rfl

/-- Partial derivative `∂ξ/∂e_t` of `radialFreqOfAzimuthal η eₜ ξϕ`. -/
noncomputable def dRadialFreq_dEcc (η eₜ ξϕ : ℝ) : ℝ :=
  -eₜ * ξϕ * (6 * ξϕ ^ (2 / 3 : ℝ) / (1 - eₜ ^ 2) ^ 2 +
    (87 - 82 * η + (51 - 26 * η) * eₜ ^ 2) * ξϕ ^ (4 / 3 : ℝ) / (2 * (1 - eₜ ^ 2) ^ 3))
theorem dRadialFreq_dEcc_def : dRadialFreq_dEcc = fun η eₜ ξϕ ↦ -eₜ * ξϕ *
    (6 * ξϕ ^ (2 / 3 : ℝ) / (1 - eₜ ^ 2) ^ 2 + (87 - 82 * η + (51 - 26 * η) * eₜ ^ 2) *
      ξϕ ^ (4 / 3 : ℝ) / (2 * (1 - eₜ ^ 2) ^ 3)) := by rfl
@[simp, grind =] theorem dRadialFreq_dEcc_apply (η eₜ ξϕ : ℝ) : dRadialFreq_dEcc η eₜ ξϕ =
    -eₜ * ξϕ * (6 * ξϕ ^ (2 / 3 : ℝ) / (1 - eₜ ^ 2) ^ 2 +
      (87 - 82 * η + (51 - 26 * η) * eₜ ^ 2) * ξϕ ^ (4 / 3 : ℝ) /
        (2 * (1 - eₜ ^ 2) ^ 3)) := by rfl

private lemma hasDerivAt_rpow_pt (p : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ s ^ p) (p * x ^ (p - 1)) x := by
  simpa using (hasDerivAt_id x).rpow_const (Or.inl hx)

private lemma mul_rpow_sub_one {x p : ℝ} (hx : 0 < x) : x * x ^ (p - 1) = x ^ p := by
  conv_lhs => arg 1; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]; congr 1; ring

private lemma hasDerivAt_mul_rpow_pt {f : ℝ → ℝ} {t f' : ℝ} (p : ℝ) (hf : HasDerivAt f f' t)
    (hf_pos : 0 < f t) : HasDerivAt (fun s ↦ f s * f s ^ p) ((p + 1) * f t ^ p * f') t := by
  refine (hf.mul (hf.rpow_const (Or.inl hf_pos.ne'))).congr_deriv ?_
  rw [show f' * f t ^ p + f t * (f' * p * f t ^ (p - 1)) =
    (p * (f t * f t ^ (p - 1)) + f t ^ p) * f' by ring, mul_rpow_sub_one hf_pos]; ring

private lemma hasDerivAt_ecc_terms {e : ℝ → ℝ} {t η e' : ℝ} (he_lt : |e t| < 1)
    (he : HasDerivAt e e' t) :
    HasDerivAt (fun s ↦ (1 - e s ^ 2)⁻¹) (2 * e t * e' / (1 - e t ^ 2) ^ 2) t ∧
      HasDerivAt (fun s ↦ (18 - 28 * η + (51 - 26 * η) * e s ^ 2) / (4 * (1 - e s ^ 2) ^ 2))
        (((51 - 26 * η) * (2 * e t * e') * (4 * (1 - e t ^ 2) ^ 2) -
          (18 - 28 * η + (51 - 26 * η) * e t ^ 2) * (4 * (2 * (1 - e t ^ 2) * (-2 * e t * e')))) /
          (4 * (1 - e t ^ 2) ^ 2) ^ 2) t := by
  have h1e : 1 - e t ^ 2 ≠ 0 := (one_sub_sq_pos he_lt).ne'
  have hd_u : HasDerivAt (fun s ↦ 1 - e s ^ 2) (-2 * e t * e') t :=
    ((he.pow 2).const_sub 1).congr_deriv (by norm_num)
  exact ⟨(hd_u.inv h1e).congr_deriv (by ring),
    ((((he.pow 2).const_mul (51 - 26 * η)).const_add (18 - 28 * η)).congr_deriv
      (by norm_num)).div (((hd_u.pow 2).const_mul 4).congr_deriv (by norm_num)) (by positivity)⟩

/-- Derivative of `radialFreqOfAzimuthal` with respect to `ξ_ϕ` for `0 < ξ_ϕ`. -/
theorem hasDerivAt_radialFreqOfAzimuthal_xiPhi (η eₜ : ℝ) {ξϕ : ℝ} (hξ : 0 < ξϕ) :
    HasDerivAt (fun s ↦ radialFreqOfAzimuthal η eₜ s) (dRadialFreq_dAzimuthal η eₜ ξϕ) ξϕ := by
  have h1 := hasDerivAt_id ξϕ
  refine ((((h1.sub ((hasDerivAt_mul_rpow_pt (2 / 3) h1 hξ).mul_const (3 / (1 - eₜ ^ 2)))).sub
    ((hasDerivAt_mul_rpow_pt (4 / 3) h1 hξ).mul_const
      ((18 - 28 * η + (51 - 26 * η) * eₜ ^ 2) / (4 * (1 - eₜ ^ 2) ^ 2)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by
        simp only [radialFreqOfAzimuthal_apply, radialToAzimuthalFreqRatio_apply,
          Pi.sub_apply, id, div_eq_mul_inv, mul_inv]; ring)).congr_deriv (by
        simp only [dRadialFreq_dAzimuthal_apply, id, div_eq_mul_inv, mul_inv]; ring))

/-- Derivative of `radialFreqOfAzimuthal` with respect to `e_t` for `|e_t| < 1`. -/
theorem hasDerivAt_radialFreqOfAzimuthal_ecc (η ξϕ : ℝ) {eₜ : ℝ} (he : |eₜ| < 1) :
    HasDerivAt (fun e ↦ radialFreqOfAzimuthal η e ξϕ) (dRadialFreq_dEcc η eₜ ξϕ) eₜ := by
  have ⟨hd_inv, hd_q⟩ := hasDerivAt_ecc_terms (η := η) he (hasDerivAt_id eₜ)
  refine ((((hasDerivAt_const eₜ ξϕ).sub (hd_inv.const_mul (3 * ξϕ * ξϕ ^ (2 / 3 : ℝ)))).sub
    (hd_q.const_mul (ξϕ * ξϕ ^ (4 / 3 : ℝ)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by
      simp only [radialFreqOfAzimuthal_apply, radialToAzimuthalFreqRatio_apply, Pi.sub_apply, id,
        div_eq_mul_inv, mul_inv]; ring)).congr_deriv (by
      simp only [dRadialFreq_dEcc_apply, id]; field_simp [(one_sub_sq_pos he).ne']; ring)

/-- Total chain rule for `radialFreqOfAzimuthal η (eₜ t) (ξϕ t)` along differentiable curves. -/
theorem hasDerivAt_radialFreqOfAzimuthal_comp {eₜ ξϕ : ℝ → ℝ} {t η eₜ' ξϕ' : ℝ}
    (he_lt : |eₜ t| < 1) (hξ_pos : 0 < ξϕ t) (he : HasDerivAt eₜ eₜ' t)
    (hξ : HasDerivAt ξϕ ξϕ' t) : HasDerivAt (fun s ↦ radialFreqOfAzimuthal η (eₜ s) (ξϕ s))
      (dRadialFreq_dAzimuthal η (eₜ t) (ξϕ t) * ξϕ' +
        dRadialFreq_dEcc η (eₜ t) (ξϕ t) * eₜ') t := by
  have ⟨hd_inv, hd_q⟩ := hasDerivAt_ecc_terms (η := η) he_lt he
  refine ((hξ.sub (((hasDerivAt_mul_rpow_pt (2 / 3) hξ hξ_pos).mul hd_inv).const_mul 3)).sub
    ((hasDerivAt_mul_rpow_pt (4 / 3) hξ hξ_pos).mul hd_q)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by
      simp only [radialFreqOfAzimuthal_apply, radialToAzimuthalFreqRatio_apply,
        Pi.sub_apply, Pi.mul_apply]; ring) |>.congr_deriv (by
      simp only [dRadialFreq_dAzimuthal_apply, dRadialFreq_dEcc_apply]
      field_simp [(one_sub_sq_pos he_lt).ne']; ring)

/-- General implicit evolution rate `de_t/dξ_ϕ` for PN expansion variable `x`. -/
noncomputable def pnEccDerivOfX (η eₜ ξϕ x : ℝ) : ℝ :=
  dRadialFreq_dAzimuthal η eₜ ξϕ * (-eₜ * (1 - eₜ ^ 2) * arunETotal η eₜ x) /
    (x ^ (3 / 2 : ℝ) * arunNTotal η eₜ x +
      dRadialFreq_dEcc η eₜ ξϕ * eₜ * (1 - eₜ ^ 2) * arunETotal η eₜ x)
theorem pnEccDerivOfX_def : pnEccDerivOfX = fun η eₜ ξϕ x ↦
    dRadialFreq_dAzimuthal η eₜ ξϕ * (-eₜ * (1 - eₜ ^ 2) * arunETotal η eₜ x) /
      (x ^ (3 / 2 : ℝ) * arunNTotal η eₜ x +
        dRadialFreq_dEcc η eₜ ξϕ * eₜ * (1 - eₜ ^ 2) * arunETotal η eₜ x) := by rfl
@[simp, grind =] theorem pnEccDerivOfX_apply (η eₜ ξϕ x : ℝ) : pnEccDerivOfX η eₜ ξϕ x =
    dRadialFreq_dAzimuthal η eₜ ξϕ * (-eₜ * (1 - eₜ ^ 2) * arunETotal η eₜ x) /
      (x ^ (3 / 2 : ℝ) * arunNTotal η eₜ x +
        dRadialFreq_dEcc η eₜ ξϕ * eₜ * (1 - eₜ ^ 2) * arunETotal η eₜ x) := by rfl

/-- Evolution rate `de_t/dξ_ϕ` under the repaired `x = ξ_ϕ^{2/3}` convention. -/
noncomputable def pnEccDerivOfAzimuthal (η eₜ ξϕ : ℝ) : ℝ :=
  pnEccDerivOfX η eₜ ξϕ (ξϕ ^ (2 / 3 : ℝ))
theorem pnEccDerivOfAzimuthal_def : pnEccDerivOfAzimuthal = fun η eₜ ξϕ ↦
    pnEccDerivOfX η eₜ ξϕ (ξϕ ^ (2 / 3 : ℝ)) := by rfl
@[simp, grind =] theorem pnEccDerivOfAzimuthal_apply (η eₜ ξϕ : ℝ) :
    pnEccDerivOfAzimuthal η eₜ ξϕ = pnEccDerivOfX η eₜ ξϕ (ξϕ ^ (2 / 3 : ℝ)) := by rfl

/-- Evolution rate `de_t/dξ_ϕ` under the literal `L297` prose `x = ξ^{2/3}` convention. -/
noncomputable def pnEccDerivLiteral (η eₜ ξϕ : ℝ) : ℝ :=
  pnEccDerivOfX η eₜ ξϕ (radialFreqOfAzimuthal η eₜ ξϕ ^ (2 / 3 : ℝ))
theorem pnEccDerivLiteral_def : pnEccDerivLiteral = fun η eₜ ξϕ ↦
    pnEccDerivOfX η eₜ ξϕ (radialFreqOfAzimuthal η eₜ ξϕ ^ (2 / 3 : ℝ)) := by rfl
@[simp, grind =] theorem pnEccDerivLiteral_apply (η eₜ ξϕ : ℝ) : pnEccDerivLiteral η eₜ ξϕ =
    pnEccDerivOfX η eₜ ξϕ (radialFreqOfAzimuthal η eₜ ξϕ ^ (2 / 3 : ℝ)) := by rfl

private lemma radialFreqRate_factor {m η eₜ x : ℝ} (hm : m ≠ 0) (hx : 0 < x) :
    radialFreqRate m η eₜ x =
      (η / m * x ^ 4 / (1 - eₜ ^ 2) ^ (7 / 2 : ℝ)) * (x ^ (3 / 2 : ℝ) * arunNTotal η eₜ x) := by
  have hx11 : x ^ 4 * x ^ (3 / 2 : ℝ) = x ^ (11 / 2 : ℝ) := by
    rw [← Real.rpow_natCast x 4, ← Real.rpow_add hx]; congr 1; norm_num
  rw [radialFreqRate_apply, meanMotionRate_apply, ← hx11]; field_simp [hm]

private lemma eccentricityRate_factor {m η eₜ x : ℝ} (hm : m ≠ 0) (he : |eₜ| < 1) :
    eccentricityRate m η eₜ x = (η / m * x ^ 4 / (1 - eₜ ^ 2) ^ (7 / 2 : ℝ)) *
      (-eₜ * (1 - eₜ ^ 2) * arunETotal η eₜ x) := by
  have h1e := one_sub_sq_pos he
  have hpow : (1 - eₜ ^ 2) ^ (5 / 2 : ℝ) * (1 - eₜ ^ 2) = (1 - eₜ ^ 2) ^ (7 / 2 : ℝ) := by
    rw [← Real.rpow_add_one h1e.ne']; congr 1; norm_num
  rw [eccentricityRate_apply, ← hpow]; field_simp [hm, (Real.rpow_pos_of_pos h1e _).ne', h1e.ne']

/-- Total-derivative chain rule `de_t/dt = (de_t/dξ_ϕ) (dξ_ϕ/dt)` for general parameter `x`. -/
theorem pnEccDerivOfX_mul_deriv {eₜ ξϕ : ℝ → ℝ} {t m η x : ℝ}
    (hm : 0 < m) (he_lt : |eₜ t| < 1) (hξ_pos : 0 < ξϕ t) (hx : 0 < x)
    (he : HasDerivAt eₜ (eccentricityRate m η (eₜ t) x) t) (hξϕ : DifferentiableAt ℝ ξϕ t)
    (hξ : HasDerivAt (fun s ↦ radialFreqOfAzimuthal η (eₜ s) (ξϕ s))
      (radialFreqRate m η (eₜ t) x) t)
    (hdA : dRadialFreq_dAzimuthal η (eₜ t) (ξϕ t) ≠ 0) (hξϕ' : deriv ξϕ t ≠ 0) :
    deriv eₜ t = pnEccDerivOfX η (eₜ t) (ξϕ t) x * deriv ξϕ t := by
  have hchain := hξ.unique (hasDerivAt_radialFreqOfAzimuthal_comp (η := η) he_lt hξ_pos he
    hξϕ.hasDerivAt)
  have hmatch : dRadialFreq_dAzimuthal η (eₜ t) (ξϕ t) * deriv ξϕ t =
      (η / m * x ^ 4 / (1 - eₜ t ^ 2) ^ (7 / 2 : ℝ)) * (x ^ (3 / 2 : ℝ) * arunNTotal η (eₜ t) x +
        dRadialFreq_dEcc η (eₜ t) (ξϕ t) * eₜ t * (1 - eₜ t ^ 2) * arunETotal η (eₜ t) x) := by
    rw [eq_sub_of_add_eq hchain.symm, radialFreqRate_factor hm.ne' hx,
      eccentricityRate_factor hm.ne' he_lt]; ring
  have hden : x ^ (3 / 2 : ℝ) * arunNTotal η (eₜ t) x +
      dRadialFreq_dEcc η (eₜ t) (ξϕ t) * eₜ t * (1 - eₜ t ^ 2) * arunETotal η (eₜ t) x ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmatch; exact mul_ne_zero hdA hξϕ' hmatch
  rw [he.deriv, eccentricityRate_factor hm.ne' he_lt, pnEccDerivOfX_apply,
    mul_comm _ (deriv ξϕ t), ← mul_div_assoc, eq_div_iff hden]
  linear_combination (-(-eₜ t * (1 - eₜ t ^ 2) * arunETotal η (eₜ t) x)) * hmatch

/-- Total-derivative chain rule under the repaired `x = ξ_ϕ^{2/3}` convention. -/
theorem pnEccDerivOfAzimuthal_mul_deriv {eₜ ξϕ : ℝ → ℝ} {t m η : ℝ}
    (hm : 0 < m) (he_lt : |eₜ t| < 1) (hξ_pos : 0 < ξϕ t)
    (he : HasDerivAt eₜ (eccentricityRate m η (eₜ t) (ξϕ t ^ (2 / 3 : ℝ))) t)
    (hξϕ : DifferentiableAt ℝ ξϕ t) (hξ : HasDerivAt (fun s ↦ radialFreqOfAzimuthal η (eₜ s)
      (ξϕ s)) (radialFreqRate m η (eₜ t) (ξϕ t ^ (2 / 3 : ℝ))) t)
    (hdA : dRadialFreq_dAzimuthal η (eₜ t) (ξϕ t) ≠ 0) (hξϕ' : deriv ξϕ t ≠ 0) :
    deriv eₜ t = pnEccDerivOfAzimuthal η (eₜ t) (ξϕ t) * deriv ξϕ t :=
  pnEccDerivOfX_mul_deriv hm he_lt hξ_pos (Real.rpow_pos_of_pos hξ_pos _) he hξϕ hξ hdA hξϕ'

/-- Total-derivative chain rule under the literal `L297` `x = ξ^{2/3}` convention. -/
theorem pnEccDerivLiteral_mul_deriv {eₜ ξϕ : ℝ → ℝ} {t m η : ℝ}
    (hm : 0 < m) (he_lt : |eₜ t| < 1) (hξ_pos : 0 < ξϕ t)
    (hr_pos : 0 < radialFreqOfAzimuthal η (eₜ t) (ξϕ t))
    (he : HasDerivAt eₜ (eccentricityRate m η (eₜ t)
      (radialFreqOfAzimuthal η (eₜ t) (ξϕ t) ^ (2 / 3 : ℝ))) t) (hξϕ : DifferentiableAt ℝ ξϕ t)
    (hξ : HasDerivAt (fun s ↦ radialFreqOfAzimuthal η (eₜ s) (ξϕ s))
      (radialFreqRate m η (eₜ t) (radialFreqOfAzimuthal η (eₜ t) (ξϕ t) ^ (2 / 3 : ℝ))) t)
    (hdA : dRadialFreq_dAzimuthal η (eₜ t) (ξϕ t) ≠ 0) (hξϕ' : deriv ξϕ t ≠ 0) :
    deriv eₜ t = pnEccDerivLiteral η (eₜ t) (ξϕ t) * deriv ξϕ t :=
  pnEccDerivOfX_mul_deriv hm he_lt hξ_pos (Real.rpow_pos_of_pos hr_pos _) he hξϕ hξ hdA hξϕ'

/-! ## 1.5PN Series Expansion and L297 Erratum (Eqs. 22, 37–40) -/

private lemma isBigO_rpow_le_rpow {p q : ℝ} (hpq : q ≤ p) :
    (fun ξ : ℝ ↦ ξ ^ p) =O[𝓝[>] 0] fun ξ ↦ ξ ^ q := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ξ ⟨h0, h1⟩
  simpa [Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)] using
    Real.rpow_le_rpow_of_exponent_ge h0 h1.le hpq
private lemma isBigO_rpow_two_thirds_mul_self :
    (fun ξ : ℝ ↦ ξ ^ (2 / 3 : ℝ) * ξ ^ (2 / 3 : ℝ)) =O[𝓝[>] 0] fun ξ ↦ ξ ^ (4 / 3 : ℝ) :=
  (Asymptotics.isBigO_refl _ _).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun _ hξ ↦ by
    dsimp only; rw [← Real.rpow_add hξ]; norm_num) EventuallyEq.rfl

private noncomputable def pn15Poly (c₀ c₂ c₃ ξϕ : ℝ) : ℝ := c₀ + c₂ * ξϕ ^ (2 / 3 : ℝ) + c₃ * ξϕ
private lemma tendsto_pn15Poly (c₀ c₂ c₃ : ℝ) : Tendsto (pn15Poly c₀ c₂ c₃) (𝓝[>] 0) (𝓝 c₀) := by
  change Tendsto (fun ξϕ ↦ c₀ + c₂ * ξϕ ^ (2 / 3 : ℝ) + c₃ * ξϕ) (𝓝[>] 0) (𝓝 c₀)
  simpa using ((tendsto_const_nhds (x := c₀)).add
    ((tendsto_rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).const_mul c₂)).add
    (((continuous_id.tendsto (0 : ℝ)).const_mul c₃).mono_left nhdsWithin_le_nhds)
private lemma isBigO_pn15_poly (a₀ a₂ a₃ : ℝ) :
    (fun ξϕ ↦ a₀ + ξϕ ^ (2 / 3 : ℝ) * a₂ + ξϕ * a₃ - pn15Poly a₀ a₂ a₃ ξϕ) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  (Asymptotics.isBigO_zero _ (𝓝[>] 0)).congr_left fun _ ↦ by simp only [pn15Poly]; ring
private lemma isBigO_pn15_rpow43 (c : ℝ) :
    (fun ξϕ ↦ c * ξϕ ^ (4 / 3 : ℝ) - pn15Poly 0 0 0 ξϕ) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := by
  simpa [pn15Poly] using (Asymptotics.isBigO_refl _ _).const_mul_left c
private lemma isBigO_pn15_add {f g : ℝ → ℝ} {a₀ a₂ a₃ b₀ b₂ b₃ : ℝ}
    (hf : (fun ξϕ ↦ f ξϕ - pn15Poly a₀ a₂ a₃ ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ))
    (hg : (fun ξϕ ↦ g ξϕ - pn15Poly b₀ b₂ b₃ ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) :
    (fun ξϕ ↦ f ξϕ + g ξϕ - pn15Poly (a₀ + b₀) (a₂ + b₂) (a₃ + b₃) ξϕ) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  (hf.add hg).congr_left fun _ ↦ by simp only [pn15Poly]; ring
private lemma isBigO_pn15_sub {f g : ℝ → ℝ} {a₀ a₂ a₃ b₀ b₂ b₃ : ℝ}
    (hf : (fun ξϕ ↦ f ξϕ - pn15Poly a₀ a₂ a₃ ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ))
    (hg : (fun ξϕ ↦ g ξϕ - pn15Poly b₀ b₂ b₃ ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) :
    (fun ξϕ ↦ f ξϕ - g ξϕ - pn15Poly (a₀ - b₀) (a₂ - b₂) (a₃ - b₃) ξϕ) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  (hf.sub hg).congr_left fun _ ↦ by simp only [pn15Poly]; ring
private lemma isBigO_pn15_neg {f : ℝ → ℝ} {a₀ a₂ a₃ : ℝ}
    (hf : (fun ξϕ ↦ f ξϕ - pn15Poly a₀ a₂ a₃ ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) :
    (fun ξϕ ↦ -f ξϕ - pn15Poly (-a₀) (-a₂) (-a₃) ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  hf.neg_left.congr_left fun _ ↦ by simp only [pn15Poly]; ring
private lemma isBigO_pn15_const_mul (c : ℝ) {f : ℝ → ℝ} {a₀ a₂ a₃ : ℝ}
    (hf : (fun ξϕ ↦ f ξϕ - pn15Poly a₀ a₂ a₃ ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) :
    (fun ξϕ ↦ c * f ξϕ - pn15Poly (c * a₀) (c * a₂) (c * a₃) ξϕ) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  (hf.const_mul_left c).congr_left fun _ ↦ by simp only [pn15Poly]; ring
private lemma isBigO_pn15_tail (c₂ c₃ : ℝ) :
    (fun ξϕ ↦ c₂ * ξϕ ^ (2 / 3 : ℝ) + c₃ * ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (2 / 3 : ℝ) :=
  ((Asymptotics.isBigO_refl _ _).const_mul_left c₂).add (((isBigO_rpow_le_rpow
    (by norm_num : (2 / 3 : ℝ) ≤ 1)).congr_left fun ξϕ ↦ Real.rpow_one ξϕ).const_mul_left c₃)
private lemma tendsto_pn15 {f : ℝ → ℝ} {a₀ a₂ a₃ : ℝ}
    (hf : (fun ξϕ ↦ f ξϕ - pn15Poly a₀ a₂ a₃ ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) :
    Tendsto f (𝓝[>] 0) (𝓝 a₀) := by
  simpa using (hf.trans_tendsto (tendsto_rpow_pos_of_pos (by norm_num))).add
    (tendsto_pn15Poly a₀ a₂ a₃)
private lemma isBigO_pn15_mul {f g : ℝ → ℝ} {a₀ a₂ a₃ b₀ b₂ b₃ : ℝ}
    (hf : (fun ξϕ ↦ f ξϕ - pn15Poly a₀ a₂ a₃ ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ))
    (hg : (fun ξϕ ↦ g ξϕ - pn15Poly b₀ b₂ b₃ ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) :
    (fun ξϕ ↦ f ξϕ * g ξϕ - pn15Poly (a₀ * b₀) (a₀ * b₂ + a₂ * b₀) (a₀ * b₃ + a₃ * b₀) ξϕ) =O[
      𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  ((((hf.mul ((tendsto_pn15 hg).isBigO_one ℝ)).congr_right fun _ ↦ mul_one _).add
    ((((tendsto_pn15Poly a₀ a₂ a₃).isBigO_one ℝ).mul hg).congr_right fun _ ↦ one_mul _)).add
    (((isBigO_pn15_tail a₂ a₃).mul (isBigO_pn15_tail b₂ b₃)).trans
      isBigO_rpow_two_thirds_mul_self)).congr_left fun _ ↦ by simp only [pn15Poly]; ring
private lemma isBigO_pn15_div {f g : ℝ → ℝ} {a₀ a₂ a₃ b₀ b₂ b₃ : ℝ} (hb₀ : b₀ ≠ 0)
    (hf : (fun ξϕ ↦ f ξϕ - pn15Poly a₀ a₂ a₃ ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ))
    (hg : (fun ξϕ ↦ g ξϕ - pn15Poly b₀ b₂ b₃ ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)) :
    (fun ξϕ ↦ f ξϕ / g ξϕ - pn15Poly (a₀ / b₀) ((a₂ - (a₀ / b₀) * b₂) / b₀)
      ((a₃ - (a₀ / b₀) * b₃) / b₀) ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := by
  let q₀ := a₀ / b₀; let q₂ := (a₂ - q₀ * b₂) / b₀; let q₃ := (a₃ - q₀ * b₃) / b₀
  have hg_tend := tendsto_pn15 hg
  have hnum : (fun ξϕ ↦ f ξϕ - pn15Poly q₀ q₂ q₃ ξϕ * g ξϕ) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
    (hf.sub (isBigO_pn15_mul ((Asymptotics.isBigO_zero _ _).congr_left fun ξϕ ↦
      (sub_self (pn15Poly q₀ q₂ q₃ ξϕ)).symm) hg)).congr_left fun _ ↦ by
      simp only [pn15Poly, q₀, q₂, q₃]; field_simp [hb₀]; ring
  exact ((hnum.mul ((hg_tend.inv₀ hb₀).isBigO_one ℝ)).congr_right fun _ ↦ mul_one _).congr'
    ((hg_tend.eventually_ne hb₀).mono fun _ hgne ↦ by
      dsimp only; simp only [pn15Poly, q₀, q₂, q₃]; field_simp [hb₀, hgne]) EventuallyEq.rfl

private lemma isBigO_taylor1_lin (a₀ a₁ : ℝ) :
    (fun t : ℝ ↦ (a₀ + a₁ * t) - (a₀ + a₁ * t)) =O[𝓝 0] fun t ↦ t ^ 2 := by
  simpa [sub_self] using Asymptotics.isBigO_zero _ (𝓝 (0 : ℝ))
private lemma isBigO_taylor1_quad (a₀ a₁ a₂ : ℝ) :
    (fun t : ℝ ↦ (a₀ + a₁ * t + a₂ * t ^ 2) - (a₀ + a₁ * t)) =O[𝓝 0] fun t ↦ t ^ 2 :=
  ((Asymptotics.isBigO_refl _ (𝓝 0)).const_mul_left a₂).congr_left fun _ ↦ by ring
private lemma isBigO_taylor1_add {f g : ℝ → ℝ} {a₀ a₁ b₀ b₁ : ℝ}
    (hf : (fun t ↦ f t - (a₀ + a₁ * t)) =O[𝓝 0] fun t ↦ t ^ 2)
    (hg : (fun t ↦ g t - (b₀ + b₁ * t)) =O[𝓝 0] fun t ↦ t ^ 2) :
    (fun t ↦ f t + g t - (a₀ + b₀ + (a₁ + b₁) * t)) =O[𝓝 0] fun t ↦ t ^ 2 :=
  (hf.add hg).congr_left fun _ ↦ by ring
private lemma isBigO_taylor1_sub {f g : ℝ → ℝ} {a₀ a₁ b₀ b₁ : ℝ}
    (hf : (fun t ↦ f t - (a₀ + a₁ * t)) =O[𝓝 0] fun t ↦ t ^ 2)
    (hg : (fun t ↦ g t - (b₀ + b₁ * t)) =O[𝓝 0] fun t ↦ t ^ 2) :
    (fun t ↦ f t - g t - (a₀ - b₀ + (a₁ - b₁) * t)) =O[𝓝 0] fun t ↦ t ^ 2 :=
  (hf.sub hg).congr_left fun _ ↦ by ring
private lemma isBigO_taylor1_neg {f : ℝ → ℝ} {a₀ a₁ : ℝ}
    (hf : (fun t ↦ f t - (a₀ + a₁ * t)) =O[𝓝 0] fun t ↦ t ^ 2) :
    (fun t ↦ -f t - (-a₀ + (-a₁) * t)) =O[𝓝 0] fun t ↦ t ^ 2 :=
  hf.neg_left.congr_left fun _ ↦ by ring
private lemma isBigO_taylor1_const_mul (c : ℝ) {f : ℝ → ℝ} {a₀ a₁ : ℝ}
    (hf : (fun t ↦ f t - (a₀ + a₁ * t)) =O[𝓝 0] fun t ↦ t ^ 2) :
    (fun t ↦ c * f t - (c * a₀ + c * a₁ * t)) =O[𝓝 0] fun t ↦ t ^ 2 :=
  (hf.const_mul_left c).congr_left fun _ ↦ by ring
private lemma tendsto_taylor1_lin (a₀ a₁ : ℝ) :
    Tendsto (fun t : ℝ ↦ a₀ + a₁ * t) (𝓝 0) (𝓝 a₀) := by
  simpa using (tendsto_const_nhds (x := a₀)).add ((continuous_id.const_mul a₁).tendsto 0)
private lemma tendsto_taylor1 {f : ℝ → ℝ} {a₀ a₁ : ℝ}
    (hf : (fun t ↦ f t - (a₀ + a₁ * t)) =O[𝓝 0] fun t ↦ t ^ 2) : Tendsto f (𝓝 0) (𝓝 a₀) := by
  simpa using (hf.trans_tendsto (by simpa using (continuous_pow 2).tendsto (0 : ℝ))).add
    (tendsto_taylor1_lin a₀ a₁)
private lemma isBigO_taylor1_mul {f g : ℝ → ℝ} {a₀ a₁ b₀ b₁ : ℝ}
    (hf : (fun t ↦ f t - (a₀ + a₁ * t)) =O[𝓝 0] fun t ↦ t ^ 2)
    (hg : (fun t ↦ g t - (b₀ + b₁ * t)) =O[𝓝 0] fun t ↦ t ^ 2) :
    (fun t ↦ f t * g t - (a₀ * b₀ + (a₀ * b₁ + a₁ * b₀) * t)) =O[𝓝 0] fun t ↦ t ^ 2 :=
  ((((hf.mul ((tendsto_taylor1 hg).isBigO_one ℝ)).congr_right fun _ ↦ mul_one _).add
    ((((tendsto_taylor1_lin a₀ a₁).isBigO_one ℝ).mul hg).congr_right fun _ ↦ one_mul _)).add
    ((Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 2) (𝓝 0)).const_mul_left
      (a₁ * b₁))).congr_left fun _ ↦ by ring
private lemma isBigO_taylor1_div {f g : ℝ → ℝ} {a₀ a₁ b₀ b₁ : ℝ} (hb₀ : b₀ ≠ 0)
    (hf : (fun t ↦ f t - (a₀ + a₁ * t)) =O[𝓝 0] fun t ↦ t ^ 2)
    (hg : (fun t ↦ g t - (b₀ + b₁ * t)) =O[𝓝 0] fun t ↦ t ^ 2) :
    (fun t ↦ f t / g t - (a₀ / b₀ + (a₁ * b₀ - a₀ * b₁) / b₀ ^ 2 * t)) =O[𝓝 0] fun t ↦ t ^ 2 := by
  let q₀ := a₀ / b₀; let q₁ := (a₁ * b₀ - a₀ * b₁) / b₀ ^ 2; have hg_tend := tendsto_taylor1 hg
  have hnum : (fun t ↦ f t - (q₀ + q₁ * t) * g t) =O[𝓝 0] fun t ↦ t ^ 2 :=
    (hf.sub (isBigO_taylor1_mul (isBigO_taylor1_lin q₀ q₁) hg)).congr_left fun _ ↦ by
      simp only [q₀, q₁]; field_simp [hb₀]; ring
  exact ((hnum.mul ((hg_tend.inv₀ hb₀).isBigO_one ℝ)).congr_right fun _ ↦ mul_one _).congr'
    ((hg_tend.eventually_ne hb₀).mono fun _ hgt ↦ by
      dsimp only; simp only [q₀, q₁]; field_simp [hb₀, hgt]) EventuallyEq.rfl

private lemma sqrt_one_sub_taylor1 :
    (fun t : ℝ ↦ Real.sqrt (1 - t) - (1 + (-(1 / 2 : ℝ)) * t)) =O[𝓝 0] fun t ↦ t ^ 2 := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  have habs := (abs_le.mp (mem_ball_zero_iff.mp ht).le).2
  have hden : (3 / 4 : ℝ) ≤ Real.sqrt (1 - t) + (1 - t / 2) := by
    linarith [Real.sqrt_nonneg (1 - t)]
  rw [show Real.sqrt (1 - t) - (1 + (-(1 / 2 : ℝ)) * t) =
      -(t ^ 2) / (4 * (Real.sqrt (1 - t) + (1 - t / 2))) by
      have hsq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
      apply eq_div_of_mul_eq (by linarith); linear_combination 4 * hsq,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos (by linarith : 0 < 4 * (Real.sqrt (1 - t) + (1 - t / 2))), abs_sq, one_mul]
  exact div_le_self (sq_nonneg t) (by linarith)
private lemma inv_one_sub_taylor1 :
    (fun t : ℝ ↦ (1 - t)⁻¹ - (1 + 1 * t)) =O[𝓝 0] fun t ↦ t ^ 2 := by
  refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  have h1t : (1 / 2 : ℝ) ≤ 1 - t := by linarith [(abs_le.mp (mem_ball_zero_iff.mp ht).le).2]
  rw [show (1 - t)⁻¹ - (1 + 1 * t) = t ^ 2 / (1 - t) by
      field_simp [(by linarith : 1 - t ≠ 0)]; ring,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 1 - t), abs_sq]
  exact (div_le_div_of_nonneg_left (sq_nonneg t) (by norm_num) h1t).trans_eq (by ring)
private lemma id_cube_isBigO_sq : (fun t : ℝ ↦ t ^ 3) =O[𝓝 0] fun t ↦ t ^ 2 :=
  ((Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 2) (𝓝 0)).mul ((continuous_id.tendsto 0).isBigO_one
    ℝ)).congr (fun _ ↦ by dsimp only [id]; ring) fun _ ↦ mul_one _
private lemma rpow_seven_halves_one_sub_taylor1 :
    (fun t : ℝ ↦ (1 - t) ^ (7 / 2 : ℝ) - (1 + (-(7 / 2 : ℝ)) * t)) =O[𝓝 0] fun t ↦ t ^ 2 := by
  have hcube : (fun t : ℝ ↦ (1 - t) ^ 3 - (1 + (-3) * t)) =O[𝓝 0] fun t ↦ t ^ 2 :=
    ((isBigO_taylor1_quad 1 (-3) 3).sub id_cube_isBigO_sq).congr_left fun _ ↦ by ring
  refine (isBigO_taylor1_mul hcube sqrt_one_sub_taylor1).congr'
    (Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) one_pos) fun t ht ↦ ?_) EventuallyEq.rfl
  have h1t : 0 < 1 - t := by linarith [(abs_lt.mp (mem_ball_zero_iff.mp ht)).2]
  dsimp only; rw [show (1 - t) ^ (7 / 2 : ℝ) = (1 - t) ^ 3 * Real.sqrt (1 - t) by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_add h1t]; congr 1; norm_num]; ring
private lemma exp_sub_one_add_isBigO :
    (fun t : ℝ ↦ Real.exp t - (1 + t)) =O[𝓝 0] fun t ↦ t ^ 2 := by
  refine Asymptotics.isBigO_iff.mpr ⟨3 / 4, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
  have hb := Real.exp_bound (mem_ball_zero_iff.mp ht).le (by norm_num : (0 : ℕ) < 2)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
  norm_num at hb; simpa [Real.norm_eq_abs, abs_sq, mul_comm] using hb

/-- Explicit 1.5PN linear eccentricity coefficient `f₁(ξ_ϕ)`. -/
noncomputable def pnF1 (η ξϕ : ℝ) : ℝ := -(19 / 18 : ℝ) / ξϕ +
  (2 / 3 : ℝ) * (197 * η / 72 - 2833 / 2016) * ξϕ ^ (-(1 / 3 : ℝ)) - 377 * Real.pi / 144
theorem pnF1_def : pnF1 = fun η ξϕ ↦ -(19 / 18 : ℝ) / ξϕ + (2 / 3 : ℝ) *
    (197 * η / 72 - 2833 / 2016) * ξϕ ^ (-(1 / 3 : ℝ)) - 377 * Real.pi / 144 := by rfl
@[simp, grind =] theorem pnF1_apply (η ξϕ : ℝ) : pnF1 η ξϕ = -(19 / 18 : ℝ) / ξϕ +
    (2 / 3 : ℝ) * (197 * η / 72 - 2833 / 2016) * ξϕ ^ (-(1 / 3 : ℝ)) -
    377 * Real.pi / 144 := by rfl

/-- Antiderivative `F₁(ξ_ϕ)` of `pnF1`. -/
noncomputable def pnF1AntiDeriv (η ξϕ : ℝ) : ℝ := -(19 / 18 : ℝ) * Real.log ξϕ +
  (197 * η / 72 - 2833 / 2016) * ξϕ ^ (2 / 3 : ℝ) - 377 * Real.pi * ξϕ / 144
theorem pnF1AntiDeriv_def : pnF1AntiDeriv = fun η ξϕ ↦ -(19 / 18 : ℝ) * Real.log ξϕ +
    (197 * η / 72 - 2833 / 2016) * ξϕ ^ (2 / 3 : ℝ) - 377 * Real.pi * ξϕ / 144 := by rfl
@[simp, grind =] theorem pnF1AntiDeriv_apply (η ξϕ : ℝ) : pnF1AntiDeriv η ξϕ =
    -(19 / 18 : ℝ) * Real.log ξϕ + (197 * η / 72 - 2833 / 2016) * ξϕ ^ (2 / 3 : ℝ) -
      377 * Real.pi * ξϕ / 144 := by rfl

private lemma hasDerivAt_pnF1Form (c₂ c₃ : ℝ) {ξϕ : ℝ} (hξ : 0 < ξϕ) :
    HasDerivAt (fun s ↦ -(19 / 18 : ℝ) * Real.log s + c₂ * s ^ (2 / 3 : ℝ) - c₃ * s)
      (-(19 / 18 : ℝ) / ξϕ + (2 / 3 : ℝ) * c₂ * ξϕ ^ (-(1 / 3 : ℝ)) - c₃) ξϕ := by
  have h1 : HasDerivAt (fun s ↦ -(19 / 18 : ℝ) * Real.log s) (-(19 / 18 : ℝ) / ξϕ) ξϕ := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hξ.ne').const_mul (-(19 / 18 : ℝ))
  refine ((h1.add ((hasDerivAt_rpow_pt (2 / 3) hξ.ne').const_mul c₂)).sub
    ((hasDerivAt_id ξϕ).const_mul c₃)).congr_deriv ?_
  rw [show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num]; ring

/-- Fundamental derivative relation `F₁'(ξ_ϕ) = f₁(ξ_ϕ)` for `0 < ξ_ϕ`. -/
theorem hasDerivAt_pnF1AntiDeriv (η : ℝ) {ξϕ : ℝ} (hξ : 0 < ξϕ) :
    HasDerivAt (pnF1AntiDeriv η) (pnF1 η ξϕ) ξϕ := by
  rw [show pnF1AntiDeriv η = fun s ↦ -(19 / 18 : ℝ) * Real.log s +
      (197 * η / 72 - 2833 / 2016) * s ^ (2 / 3 : ℝ) - (377 * Real.pi / 144) * s by
    ext s; simp only [pnF1AntiDeriv_apply]; ring, pnF1_apply]
  exact hasDerivAt_pnF1Form _ _ hξ

/-- Explicit 1.5PN cubic eccentricity coefficient `f₃(ξ_ϕ)`. -/
noncomputable def pnF3 (η ξϕ : ℝ) : ℝ := (3323 / 864 : ℝ) / ξϕ +
  (472943 / 41472 - 163307 * η / 10368) * ξϕ ^ (-(1 / 3 : ℝ)) + 53107 * Real.pi / 3456
theorem pnF3_def : pnF3 = fun η ξϕ ↦ (3323 / 864 : ℝ) / ξϕ +
    (472943 / 41472 - 163307 * η / 10368) * ξϕ ^ (-(1 / 3 : ℝ)) +
    53107 * Real.pi / 3456 := by rfl
@[simp, grind =] theorem pnF3_apply (η ξϕ : ℝ) : pnF3 η ξϕ = (3323 / 864 : ℝ) / ξϕ +
    (472943 / 41472 - 163307 * η / 10368) * ξϕ ^ (-(1 / 3 : ℝ)) +
    53107 * Real.pi / 3456 := by rfl

/-- Exact `e_t^1` Taylor coefficient of `pnEccDerivOfAzimuthal` at `e_t = 0`. -/
noncomputable def pnF1Exact (η ξϕ : ℝ) : ℝ :=
  -(dRadialFreq_dAzimuthal η 0 ξϕ * arunETotal η 0 (ξϕ ^ (2 / 3 : ℝ))) /
    (ξϕ * arunNTotal η 0 (ξϕ ^ (2 / 3 : ℝ)))
theorem pnF1Exact_def : pnF1Exact = fun η ξϕ ↦ -(dRadialFreq_dAzimuthal η 0 ξϕ *
    arunETotal η 0 (ξϕ ^ (2 / 3 : ℝ))) / (ξϕ * arunNTotal η 0 (ξϕ ^ (2 / 3 : ℝ))) := by rfl
@[simp, grind =] theorem pnF1Exact_apply (η ξϕ : ℝ) : pnF1Exact η ξϕ =
    -(dRadialFreq_dAzimuthal η 0 ξϕ * arunETotal η 0 (ξϕ ^ (2 / 3 : ℝ))) /
      (ξϕ * arunNTotal η 0 (ξϕ ^ (2 / 3 : ℝ))) := by rfl

/-- Exact `e_t^3` Taylor coefficient of `pnEccDerivOfAzimuthal` at `e_t = 0`. -/
noncomputable def pnF3Exact (η ξϕ : ℝ) : ℝ :=
  let x := ξϕ ^ (2 / 3 : ℝ); let a0 := dRadialFreq_dAzimuthal η 0 ξϕ
  let a2 := -5 * x - 7 * (87 - 82 * η) * x ^ 2 / 12; let e0 := arunETotal η 0 x
  let e2 := -(61 / 5 : ℝ) + x * (29917 / 105 - 7753 * η / 30) + ξϕ * (7939 * Real.pi / 30)
  let d0 := arunNTotal η 0 x; let d2 := (292 / 5 : ℝ) + x * (31 / 7 - 3114 * η / 5) +
    ξϕ * (3326 * Real.pi / 5) - (6 * x + (87 - 82 * η) * x ^ 2 / 2) * e0
  (-((a0 * e2 + a2 * e0) * d0 - (a0 * e0) * d2)) / (ξϕ * d0 ^ 2)
theorem pnF3Exact_def : pnF3Exact = fun η ξϕ ↦ let x := ξϕ ^ (2 / 3 : ℝ)
    let a0 := dRadialFreq_dAzimuthal η 0 ξϕ; let a2 := -5 * x - 7 * (87 - 82 * η) * x ^ 2 / 12
    let e0 := arunETotal η 0 x; let e2 := -(61 / 5 : ℝ) + x * (29917 / 105 - 7753 * η / 30) +
      ξϕ * (7939 * Real.pi / 30); let d0 := arunNTotal η 0 x; let d2 := (292 / 5 : ℝ) +
      x * (31 / 7 - 3114 * η / 5) + ξϕ * (3326 * Real.pi / 5) -
      (6 * x + (87 - 82 * η) * x ^ 2 / 2) * e0
    (-((a0 * e2 + a2 * e0) * d0 - (a0 * e0) * d2)) / (ξϕ * d0 ^ 2) := by rfl
@[simp, grind =] theorem pnF3Exact_apply (η ξϕ : ℝ) : pnF3Exact η ξϕ = let x := ξϕ ^ (2 / 3 : ℝ)
    let a0 := dRadialFreq_dAzimuthal η 0 ξϕ; let a2 := -5 * x - 7 * (87 - 82 * η) * x ^ 2 / 12
    let e0 := arunETotal η 0 x; let e2 := -(61 / 5 : ℝ) + x * (29917 / 105 - 7753 * η / 30) +
      ξϕ * (7939 * Real.pi / 30); let d0 := arunNTotal η 0 x; let d2 := (292 / 5 : ℝ) +
      x * (31 / 7 - 3114 * η / 5) + ξϕ * (3326 * Real.pi / 5) -
      (6 * x + (87 - 82 * η) * x ^ 2 / 2) * e0
    (-((a0 * e2 + a2 * e0) * d0 - (a0 * e0) * d2)) / (ξϕ * d0 ^ 2) := by rfl

/-- `e_t → 0` expansion of `pnEccDerivOfAzimuthal` up to `O(e_t^5)`. -/
theorem pnEccDerivOfAzimuthal_isBigO (η ξϕ : ℝ) (hξ : 0 < ξϕ)
    (hN : arunNTotal η 0 (ξϕ ^ (2 / 3 : ℝ)) ≠ 0) :
    (fun eₜ ↦ pnEccDerivOfAzimuthal η eₜ ξϕ -
      (eₜ * pnF1Exact η ξϕ + eₜ ^ 3 * pnF3Exact η ξϕ)) =O[𝓝 0] fun eₜ ↦ eₜ ^ 5 := by
  let x := ξϕ ^ (2 / 3 : ℝ); have hx32 : x ^ (3 / 2 : ℝ) = ξϕ := rpow_two_thirds_three_halves hξ
  have hx2 : x ^ 2 = ξϕ ^ (4 / 3 : ℝ) := by
    simp only [x, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hξ.le]; norm_num
  have hinv2 : (fun t : ℝ ↦ (1 - t)⁻¹ ^ 2 - (1 + 2 * t)) =O[𝓝 0] fun t ↦ t ^ 2 :=
    (isBigO_taylor1_mul inv_one_sub_taylor1 inv_one_sub_taylor1).congr_left fun _ ↦ by ring
  have hinv3 : (fun t : ℝ ↦ (1 - t)⁻¹ ^ 3 - (1 + 3 * t)) =O[𝓝 0] fun t ↦ t ^ 2 :=
    (isBigO_taylor1_mul inv_one_sub_taylor1 hinv2).congr_left fun _ ↦ by ring
  let fA : ℝ → ℝ := fun t ↦ 1 - 5 * x / (1 - t) -
    7 * (18 - 28 * η + (51 - 26 * η) * t) * x ^ 2 / (12 * (1 - t) ^ 2)
  have ha0 : dRadialFreq_dAzimuthal η 0 ξϕ = 1 - 5 * x - 7 * (18 - 28 * η) * x ^ 2 / 12 := by
    simp only [dRadialFreq_dAzimuthal_apply, hx2, x]; norm_num
  have hfA : (fun t ↦ fA t - (dRadialFreq_dAzimuthal η 0 ξϕ +
      (-5 * x - 7 * (87 - 82 * η) * x ^ 2 / 12) * t)) =O[𝓝 0] fun t ↦ t ^ 2 :=
    (isBigO_taylor1_sub (isBigO_taylor1_sub (isBigO_taylor1_lin 1 0)
      (isBigO_taylor1_const_mul (5 * x) inv_one_sub_taylor1)) (isBigO_taylor1_const_mul
      (7 * x ^ 2 / 12) (isBigO_taylor1_mul (isBigO_taylor1_lin (18 - 28 * η) (51 - 26 * η))
        hinv2))).congr_left fun _ ↦ by simp only [fA, ha0, div_eq_mul_inv, mul_inv, inv_pow]; ring
  let fE : ℝ → ℝ := fun t ↦ (1 - t) * ((304 / 15 : ℝ) + (121 / 15 : ℝ) * t) +
    x * (-(939 / 35 : ℝ) - 4084 * η / 45 + t * (29917 / 105 - 7753 * η / 30) +
      t ^ 2 * (13929 / 280 - 1664 * η / 45)) + ξϕ * ((32 / 5 : ℝ) *
      (985 * (1 - t) ^ (7 / 2 : ℝ) / 48) * Real.pi *
      (1 + (21729 / 3940 : ℝ) * t - (7007 / 788 : ℝ) * t ^ 2))
  let e0 := arunETotal η 0 x
  let e2 := -(61 / 5 : ℝ) + x * (29917 / 105 - 7753 * η / 30) + ξϕ * (7939 * Real.pi / 30)
  have hfE : (fun t ↦ fE t - (e0 + e2 * t)) =O[𝓝 0] fun t ↦ t ^ 2 :=
    (isBigO_taylor1_add (isBigO_taylor1_add (isBigO_taylor1_quad (304 / 15 : ℝ) (-(61 / 5 : ℝ))
      (-(121 / 15 : ℝ))) (isBigO_taylor1_const_mul x (isBigO_taylor1_quad
        (-(939 / 35 : ℝ) - 4084 * η / 45) (29917 / 105 - 7753 * η / 30)
        (13929 / 280 - 1664 * η / 45)))) (isBigO_taylor1_const_mul (ξϕ * (394 * Real.pi / 3))
      (isBigO_taylor1_mul rpow_seven_halves_one_sub_taylor1 (isBigO_taylor1_quad 1
        (21729 / 3940 : ℝ) (-(7007 / 788 : ℝ)))))).congr_left fun _ ↦ by
      simp only [fE, e0, e2, arunETotal_apply, arunEn_apply, arunE1_apply, arunEhered_apply,
        heredEnhancementE_apply, hx32]; ring
  let fN : ℝ → ℝ := fun t ↦ (1 / 5 : ℝ) * (96 + 292 * t + 37 * t ^ 2) +
    x * (-(4846 / 35 : ℝ) - 264 * η / 5 + t * (5001 / 35 - 570 * η) +
      t ^ 2 * (2489 / 4 - 5061 * η / 10) + t ^ 3 * (11717 / 280 - 148 * η / 5)) * (1 - t)⁻¹ +
    ξϕ * (4 * Real.pi * (96 * (1 - t) ^ (7 / 2 : ℝ) / 5) *
      (1 + (2335 / 192 : ℝ) * t + (42955 / 768 : ℝ) * t ^ 2))
  let d0 := arunNTotal η 0 x; let d2_n := (292 / 5 : ℝ) + x * (31 / 7 - 3114 * η / 5) +
    ξϕ * (3326 * Real.pi / 5)
  have hfN : (fun t ↦ fN t - (d0 + d2_n * t)) =O[𝓝 0] fun t ↦ t ^ 2 := by
    have hn1_num : (fun t : ℝ ↦ (-(4846 / 35 : ℝ) - 264 * η / 5 + t * (5001 / 35 - 570 * η) +
        t ^ 2 * (2489 / 4 - 5061 * η / 10) + t ^ 3 * (11717 / 280 - 148 * η / 5)) -
        ((-(4846 / 35 : ℝ) - 264 * η / 5) + (5001 / 35 - 570 * η) * t)) =O[𝓝 0] fun t ↦ t ^ 2 :=
      (((Asymptotics.isBigO_refl _ (𝓝 0)).const_mul_left (2489 / 4 - 5061 * η / 10)).add
        (id_cube_isBigO_sq.const_mul_left (11717 / 280 - 148 * η / 5))).congr_left fun _ ↦ by ring
    refine (isBigO_taylor1_add (isBigO_taylor1_add (isBigO_taylor1_quad (96 / 5 : ℝ) (292 / 5 : ℝ)
      (37 / 5 : ℝ)) (isBigO_taylor1_const_mul x (isBigO_taylor1_mul hn1_num
      inv_one_sub_taylor1))) (isBigO_taylor1_const_mul (ξϕ * (384 * Real.pi / 5))
      (isBigO_taylor1_mul rpow_seven_halves_one_sub_taylor1
        (isBigO_taylor1_quad 1 (2335 / 192 : ℝ) (42955 / 768 : ℝ))))).congr_left fun _ ↦ ?_
    simp only [fN, d0, d2_n, arunNTotal_apply, arunNn_apply, arunN1_apply, arunNhered_apply,
      heredEnhancementN_apply, hx32]; ring
  let fD_ecc : ℝ → ℝ := fun t ↦
    -(6 * x / (1 - t) ^ 2 + (87 - 82 * η + (51 - 26 * η) * t) * x ^ 2 / (2 * (1 - t) ^ 3))
  let c₁ := -(6 * x + (87 - 82 * η) * x ^ 2 / 2)
  let c₂ := -(12 * x + (312 - 272 * η) * x ^ 2 / 2)
  have hfD_ecc : (fun t ↦ fD_ecc t - (c₁ + c₂ * t)) =O[𝓝 0] fun t ↦ t ^ 2 :=
    (isBigO_taylor1_neg (isBigO_taylor1_add (isBigO_taylor1_const_mul (6 * x) hinv2)
      (isBigO_taylor1_const_mul (x ^ 2 / 2) (isBigO_taylor1_mul
        (isBigO_taylor1_lin (87 - 82 * η) (51 - 26 * η)) hinv3)))).congr_left fun _ ↦ by
      simp only [fD_ecc, c₁, c₂, div_eq_mul_inv, mul_inv, inv_pow]; ring
  have hfD_mul : (fun t ↦ fD_ecc t * fE t * t - (0 + c₁ * e0 * t)) =O[𝓝 0] fun t ↦ t ^ 2 :=
    ((((isBigO_taylor1_mul hfD_ecc hfE).trans (Asymptotics.isLittleO_pow_id
      (by norm_num : 1 < 2)).isBigO).add ((Asymptotics.isBigO_refl id (𝓝 0)).const_mul_left
        (c₁ * e2 + c₂ * e0))).mul (Asymptotics.isBigO_refl id (𝓝 0))).congr
      (fun _ ↦ by dsimp only [id]; ring) (fun _ ↦ by dsimp only [id]; ring)
  let fD : ℝ → ℝ := fun t ↦ fN t + fD_ecc t * fE t * t; let d2 := d2_n + c₁ * e0
  have hfD : (fun t ↦ fD t - (d0 + d2 * t)) =O[𝓝 0] fun t ↦ t ^ 2 :=
    (isBigO_taylor1_add hfN hfD_mul).congr_left fun _ ↦ by simp only [fD, d2]; ring
  have hcomp := (isBigO_taylor1_div hN (isBigO_taylor1_neg (isBigO_taylor1_mul hfA hfE))
    hfD).comp_tendsto
      (by simpa using (continuous_pow 2 : Continuous (fun e : ℝ ↦ e ^ 2)).tendsto 0)
  refine (((Asymptotics.isBigO_refl id (𝓝 0)).mul hcomp).const_mul_left ξϕ⁻¹).congr'
    (Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) one_pos) fun eₜ he ↦ ?_)
    (EventuallyEq.of_eq (funext fun eₜ ↦ by dsimp only [Function.comp_def, id]; ring))
  have h1e := one_sub_sq_pos (mem_ball_zero_iff.mp he)
  have he52 : (1 - eₜ ^ 2) ^ (7 / 2 : ℝ) = (1 - eₜ ^ 2) * (1 - eₜ ^ 2) ^ (5 / 2 : ℝ) := by
    rw [show (7 / 2 : ℝ) = 1 + 5 / 2 by norm_num, Real.rpow_one_add' h1e.le (by norm_num)]
  have hmatch_num : -(fA (eₜ ^ 2) * fE (eₜ ^ 2)) * eₜ =
      dRadialFreq_dAzimuthal η eₜ ξϕ * (-eₜ * (1 - eₜ ^ 2) * arunETotal η eₜ x) := by
    simp only [fA, fE, dRadialFreq_dAzimuthal_apply, arunETotal_apply, arunEn_apply, arunE1_apply,
      arunEhered_apply, heredEnhancementE_apply, hx32, ← hx2]
    rw [he52]; field_simp [h1e.ne']; ring
  have hmatch_den : ξϕ * fD (eₜ ^ 2) = x ^ (3 / 2 : ℝ) * arunNTotal η eₜ x +
      dRadialFreq_dEcc η eₜ ξϕ * eₜ * (1 - eₜ ^ 2) * arunETotal η eₜ x := by
    simp only [fD, fN, fD_ecc, fE, arunNTotal_apply, arunNn_apply, arunN1_apply, arunNhered_apply,
      heredEnhancementN_apply, dRadialFreq_dEcc_apply, arunETotal_apply, arunEn_apply,
      arunE1_apply, arunEhered_apply, heredEnhancementE_apply, hx32, ← hx2]
    rw [he52]; field_simp [h1e.ne']; ring
  dsimp only [Function.comp_def, id]
  rw [pnEccDerivOfAzimuthal_apply, pnEccDerivOfX_apply, ← hmatch_num, ← hmatch_den]
  simp only [pnF1Exact_apply, pnF3Exact_apply, x, e0, e2, d2, d2_n, c₁]; field_simp [hξ.ne']; ring

/-- First-derivative characterization `pnF1Exact η ξϕ = (d/de_t)|_{0} pnEccDerivOfAzimuthal`. -/
theorem hasDerivAt_pnEccDerivOfAzimuthal_zero (η ξϕ : ℝ) (hξ : 0 < ξϕ)
    (hN : arunNTotal η 0 (ξϕ ^ (2 / 3 : ℝ)) ≠ 0) :
    HasDerivAt (fun eₜ ↦ pnEccDerivOfAzimuthal η eₜ ξϕ) (pnF1Exact η ξϕ) 0 := by
  have h3 : (fun eₜ : ℝ ↦ eₜ ^ 3 * pnF3Exact η ξϕ) =o[𝓝 0] id :=
    ((Asymptotics.isLittleO_pow_id (by norm_num : 1 < 3)).const_mul_left _).congr_left
      fun _ ↦ mul_comm _ _
  have hlit : (fun eₜ ↦ pnEccDerivOfAzimuthal η eₜ ξϕ - eₜ * pnF1Exact η ξϕ) =o[𝓝 0] id :=
    (((pnEccDerivOfAzimuthal_isBigO η ξϕ hξ hN).trans_isLittleO
      (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 5))).add h3).congr_left fun _ ↦ by ring
  refine hasDerivAt_iff_isLittleO_nhds_zero.mpr (hlit.congr_left fun _ ↦ ?_)
  rw [zero_add, show pnEccDerivOfAzimuthal η 0 ξϕ = 0 by simp, sub_zero, smul_eq_mul]

private lemma dRadialFreq_dAzimuthal_zero_isBigO (η : ℝ) :
    (fun ξϕ ↦ dRadialFreq_dAzimuthal η 0 ξϕ - pn15Poly 1 (-5) 0 ξϕ) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  (isBigO_pn15_rpow43 (-(7 * (18 - 28 * η) / 12))).congr_left fun _ ↦ by
    simp only [dRadialFreq_dAzimuthal_apply, pn15Poly]; ring
private lemma arunETotal_zero_isBigO (η : ℝ) :
    (fun ξϕ ↦ arunETotal η 0 (ξϕ ^ (2 / 3 : ℝ)) -
      pn15Poly (304 / 15) (-(939 / 35) - 4084 * η / 45) (394 * Real.pi / 3) ξϕ) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  (Asymptotics.isBigO_zero _ (𝓝[>] 0)).congr' (Filter.Eventually.mono self_mem_nhdsWithin
    fun _ hξ ↦ by dsimp only; rw [arunETotal_apply, arunEn_apply, arunE1_apply, arunEhered_apply,
      heredEnhancementE_apply, rpow_two_thirds_three_halves hξ]; simp only [pn15Poly]; ring)
    EventuallyEq.rfl
private lemma arunNTotal_zero_isBigO (η : ℝ) :
    (fun ξϕ ↦ arunNTotal η 0 (ξϕ ^ (2 / 3 : ℝ)) -
      pn15Poly (96 / 5) (-(4846 / 35) - 264 * η / 5) (384 * Real.pi / 5) ξϕ) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  (Asymptotics.isBigO_zero _ (𝓝[>] 0)).congr' (Filter.Eventually.mono self_mem_nhdsWithin
    fun _ hξ ↦ by dsimp only; rw [arunNTotal_apply, arunNn_apply, arunN1_apply, arunNhered_apply,
      heredEnhancementN_apply, rpow_two_thirds_three_halves hξ]; simp only [pn15Poly]; ring)
    EventuallyEq.rfl
private lemma mul_rpow_neg_one_third {ξϕ : ℝ} (hξ : 0 < ξϕ) :
    ξϕ * ξϕ ^ (-(1 / 3 : ℝ)) = ξϕ ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_one_add' hξ.le (by norm_num)]; congr 1; norm_num
private lemma mul_pnLin (c₀ c₂ c₃ : ℝ) {ξϕ : ℝ} (hξ : 0 < ξϕ) :
    ξϕ * (c₀ / ξϕ + c₂ * ξϕ ^ (-(1 / 3 : ℝ)) + c₃) = c₀ + c₂ * ξϕ ^ (2 / 3 : ℝ) + c₃ * ξϕ := by
  rw [mul_add, mul_add, mul_div_cancel₀ _ hξ.ne', show ξϕ * (c₂ * ξϕ ^ (-(1 / 3 : ℝ))) =
    c₂ * (ξϕ * ξϕ ^ (-(1 / 3 : ℝ))) by ring, mul_rpow_neg_one_third hξ]; ring
private lemma mul_div_mul_cancel_left' {ξϕ : ℝ} (hξ : ξϕ ≠ 0) (a b : ℝ) :
    ξϕ * (a / (ξϕ * b)) = a / b := by
  by_cases hb : b = 0 <;> [simp [hb]; field_simp [hξ, hb]]

/-- 1.5PN asymptotic agreement of `pnF1Exact` and `pnF1` as `ξ_ϕ → 0⁺`. -/
theorem pnF1Exact_sub_pnF1_isBigO (η : ℝ) :
    (fun ξϕ ↦ ξϕ * (pnF1Exact η ξϕ - pnF1 η ξϕ)) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := by
  refine (isBigO_pn15_div (by norm_num : (96 / 5 : ℝ) ≠ 0) (isBigO_pn15_neg (isBigO_pn15_mul
    (dRadialFreq_dAzimuthal_zero_isBigO η) (arunETotal_zero_isBigO η)))
    (arunNTotal_zero_isBigO η)).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦ ?_)
    EventuallyEq.rfl
  dsimp only; simp only [pn15Poly]
  rw [pnF1Exact_apply, pnF1_apply, mul_sub ξϕ, mul_div_mul_cancel_left' hξ.ne',
    sub_eq_add_neg _ (377 * Real.pi / 144), mul_pnLin _ _ _ hξ]; ring

private lemma isBigO_pn15_quad (c₁ c₂ : ℝ) :
    (fun ξϕ ↦ c₁ * ξϕ ^ (2 / 3 : ℝ) + c₂ * (ξϕ ^ (2 / 3 : ℝ)) ^ 2 - pn15Poly 0 c₁ 0 ξϕ) =O[
      𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  (isBigO_pn15_rpow43 c₂).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun _ hξ ↦ by
    dsimp only; rw [sq, ← Real.rpow_add hξ]; norm_num; simp only [pn15Poly]; ring)
    EventuallyEq.rfl

/-- 1.5PN asymptotic agreement of `pnF3Exact` and `pnF3` as `ξ_ϕ → 0⁺`. -/
theorem pnF3Exact_sub_pnF3_isBigO (η : ℝ) :
    (fun ξϕ ↦ ξϕ * (pnF3Exact η ξϕ - pnF3 η ξϕ)) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := by
  have ha0 := dRadialFreq_dAzimuthal_zero_isBigO η
  have he0 := arunETotal_zero_isBigO η; have hd0 := arunNTotal_zero_isBigO η
  have ha2 : (fun ξϕ ↦ (-5 * ξϕ ^ (2 / 3 : ℝ) - 7 * (87 - 82 * η) * (ξϕ ^ (2 / 3 : ℝ)) ^ 2 / 12) -
      pn15Poly 0 (-5) 0 ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
    (isBigO_pn15_quad (-5) (-(7 * (87 - 82 * η) / 12))).congr_left fun _ ↦ by ring
  have hshift : (fun ξϕ ↦ (6 * ξϕ ^ (2 / 3 : ℝ) + (87 - 82 * η) * (ξϕ ^ (2 / 3 : ℝ)) ^ 2 / 2) -
      pn15Poly 0 6 0 ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
    (isBigO_pn15_quad 6 ((87 - 82 * η) / 2)).congr_left fun _ ↦ by ring
  have he2 := isBigO_pn15_poly (-(61 / 5)) (29917 / 105 - 7753 * η / 30) (7939 * Real.pi / 30)
  have hd2_n := isBigO_pn15_poly (292 / 5) (31 / 7 - 3114 * η / 5) (3326 * Real.pi / 5)
  have hd_sub := isBigO_pn15_sub hd2_n (isBigO_pn15_mul hshift he0)
  have hnum := isBigO_pn15_sub (isBigO_pn15_mul (isBigO_pn15_add (isBigO_pn15_mul ha0 he2)
    (isBigO_pn15_mul ha2 he0)) hd0) (isBigO_pn15_mul (isBigO_pn15_mul ha0 he0) hd_sub)
  refine (isBigO_pn15_div (by norm_num : (96 / 5 : ℝ) * (96 / 5) ≠ 0) (isBigO_pn15_neg hnum)
    (isBigO_pn15_mul hd0 hd0)).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦ ?_)
    EventuallyEq.rfl
  dsimp only; simp only [pn15Poly]; rw [pnF3Exact_apply, pnF3_apply]; dsimp only
  rw [sq, mul_sub ξϕ, mul_div_mul_cancel_left' hξ.ne', mul_pnLin _ _ _ hξ]; ring

/-- 1.5PN linear coefficient `f₁^{lit}(ξ_ϕ)` obtained under literal `x = ξ^{2/3}`. -/
noncomputable def pnF1Literal (η ξϕ : ℝ) : ℝ := -(19 / 18 : ℝ) / ξϕ +
  (2 / 3 : ℝ) * (197 * η / 72 - 12409 / 2016) * ξϕ ^ (-(1 / 3 : ℝ)) - 377 * Real.pi / 144
theorem pnF1Literal_def : pnF1Literal = fun η ξϕ ↦ -(19 / 18 : ℝ) / ξϕ + (2 / 3 : ℝ) *
    (197 * η / 72 - 12409 / 2016) * ξϕ ^ (-(1 / 3 : ℝ)) - 377 * Real.pi / 144 := by rfl
@[simp, grind =] theorem pnF1Literal_apply (η ξϕ : ℝ) : pnF1Literal η ξϕ = -(19 / 18 : ℝ) / ξϕ +
    (2 / 3 : ℝ) * (197 * η / 72 - 12409 / 2016) * ξϕ ^ (-(1 / 3 : ℝ)) -
    377 * Real.pi / 144 := by rfl

/-- Antiderivative `F₁^{lit}(ξ_ϕ)` of `pnF1Literal`. -/
noncomputable def pnF1LiteralAntiDeriv (η ξϕ : ℝ) : ℝ := -(19 / 18 : ℝ) * Real.log ξϕ +
  (197 * η / 72 - 12409 / 2016) * ξϕ ^ (2 / 3 : ℝ) - 377 * Real.pi * ξϕ / 144
theorem pnF1LiteralAntiDeriv_def : pnF1LiteralAntiDeriv = fun η ξϕ ↦
    -(19 / 18 : ℝ) * Real.log ξϕ + (197 * η / 72 - 12409 / 2016) * ξϕ ^ (2 / 3 : ℝ) -
      377 * Real.pi * ξϕ / 144 := by rfl
@[simp, grind =] theorem pnF1LiteralAntiDeriv_apply (η ξϕ : ℝ) : pnF1LiteralAntiDeriv η ξϕ =
    -(19 / 18 : ℝ) * Real.log ξϕ + (197 * η / 72 - 12409 / 2016) * ξϕ ^ (2 / 3 : ℝ) -
      377 * Real.pi * ξϕ / 144 := by rfl

/-- Fundamental derivative relation `(F₁^{lit})'(ξ_ϕ) = f₁^{lit}(ξ_ϕ)` for `0 < ξ_ϕ`. -/
theorem hasDerivAt_pnF1LiteralAntiDeriv (η : ℝ) {ξϕ : ℝ} (hξ : 0 < ξϕ) :
    HasDerivAt (pnF1LiteralAntiDeriv η) (pnF1Literal η ξϕ) ξϕ := by
  rw [show pnF1LiteralAntiDeriv η = fun s ↦ -(19 / 18 : ℝ) * Real.log s +
      (197 * η / 72 - 12409 / 2016) * s ^ (2 / 3 : ℝ) - (377 * Real.pi / 144) * s by
    ext s; simp only [pnF1LiteralAntiDeriv_apply]; ring, pnF1Literal_apply]
  exact hasDerivAt_pnF1Form _ _ hξ

/-- Exact `e_t^1` Taylor coefficient of `pnEccDerivLiteral` at `e_t = 0`. -/
noncomputable def pnF1LiteralExact (η ξϕ : ℝ) : ℝ :=
  let x := radialFreqOfAzimuthal η 0 ξϕ ^ (2 / 3 : ℝ)
  (-(dRadialFreq_dAzimuthal η 0 ξϕ * arunETotal η 0 x)) / (x ^ (3 / 2 : ℝ) * arunNTotal η 0 x)
theorem pnF1LiteralExact_def : pnF1LiteralExact = fun η ξϕ ↦
    let x := radialFreqOfAzimuthal η 0 ξϕ ^ (2 / 3 : ℝ)
    (-(dRadialFreq_dAzimuthal η 0 ξϕ * arunETotal η 0 x)) /
      (x ^ (3 / 2 : ℝ) * arunNTotal η 0 x) := by rfl
@[simp, grind =] theorem pnF1LiteralExact_apply (η ξϕ : ℝ) : pnF1LiteralExact η ξϕ =
    let x := radialFreqOfAzimuthal η 0 ξϕ ^ (2 / 3 : ℝ)
    (-(dRadialFreq_dAzimuthal η 0 ξϕ * arunETotal η 0 x)) /
      (x ^ (3 / 2 : ℝ) * arunNTotal η 0 x) := by rfl

/-- `e_t → 0` expansion of `pnEccDerivLiteral` up to `O(e_t^3)`. -/
theorem pnEccDerivLiteral_isBigO (η ξϕ : ℝ) (hr : 0 < radialFreqOfAzimuthal η 0 ξϕ)
    (hN : arunNTotal η 0 (radialFreqOfAzimuthal η 0 ξϕ ^ (2 / 3 : ℝ)) ≠ 0) :
    (fun eₜ ↦ pnEccDerivLiteral η eₜ ξϕ - eₜ * pnF1LiteralExact η ξϕ) =O[𝓝 0]
      fun eₜ ↦ eₜ ^ 3 := by
  let r : ℝ → ℝ := fun t ↦ ξϕ * (1 - 3 * ξϕ ^ (2 / 3 : ℝ) / (1 - t) -
    (18 - 28 * η + (51 - 26 * η) * t) * ξϕ ^ (4 / 3 : ℝ) / (4 * (1 - t) ^ 2))
  let xfn : ℝ → ℝ := fun t ↦ r t ^ (2 / 3 : ℝ)
  let gA : ℝ → ℝ := fun t ↦ 1 - 5 * ξϕ ^ (2 / 3 : ℝ) / (1 - t) -
    7 * (18 - 28 * η + (51 - 26 * η) * t) * ξϕ ^ (4 / 3 : ℝ) / (12 * (1 - t) ^ 2)
  let gE : ℝ → ℝ := fun t ↦ (1 - t) * ((304 / 15 : ℝ) + (121 / 15 : ℝ) * t + xfn t *
    ((-(939 / 35 : ℝ) - 4084 * η / 45 + t * (29917 / 105 - 7753 * η / 30) +
      t ^ 2 * (13929 / 280 - 1664 * η / 45)) / (1 - t)) + xfn t ^ (3 / 2 : ℝ) *
    ((32 / 5 : ℝ) * (985 * (1 - t) ^ (5 / 2 : ℝ) / 48) * Real.pi *
      (1 + (21729 / 3940 : ℝ) * t - (7007 / 788 : ℝ) * t ^ 2)))
  let gD_ecc : ℝ → ℝ := fun t ↦ -(6 * ξϕ ^ (2 / 3 : ℝ) / (1 - t) ^ 2 +
    (87 - 82 * η + (51 - 26 * η) * t) * ξϕ ^ (4 / 3 : ℝ) / (2 * (1 - t) ^ 3))
  let gN : ℝ → ℝ := fun t ↦ xfn t ^ (3 / 2 : ℝ) * ((1 / 5 : ℝ) * (96 + 292 * t + 37 * t ^ 2) +
    xfn t * ((-(4846 / 35 : ℝ) - 264 * η / 5 + t * (5001 / 35 - 570 * η) +
      t ^ 2 * (2489 / 4 - 5061 * η / 10) + t ^ 3 * (11717 / 280 - 148 * η / 5)) / (1 - t)) +
    xfn t ^ (3 / 2 : ℝ) * (4 * Real.pi * (96 * (1 - t) ^ (7 / 2 : ℝ) / 5) *
      (1 + (2335 / 192 : ℝ) * t + (42955 / 768 : ℝ) * t ^ 2))) + ξϕ * gD_ecc t * gE t * t
  let H : ℝ → ℝ := fun t ↦ -(gA t * gE t) / gN t
  have hr0 : r 0 = radialFreqOfAzimuthal η 0 ξϕ := by
    simp only [r, radialFreqOfAzimuthal_apply, radialToAzimuthalFreqRatio_apply]; ring
  have hxfn0 : 0 < xfn 0 := by simp only [xfn, hr0]; exact Real.rpow_pos_of_pos hr _
  have hr_diff : DifferentiableAt ℝ r 0 := by fun_prop (disch := norm_num)
  have hxfn_diff : DifferentiableAt ℝ xfn 0 := hr_diff.rpow_const (Or.inl (hr0 ▸ hr).ne')
  have h1m_diff : DifferentiableAt ℝ (fun t : ℝ ↦ 1 - t) 0 := by fun_prop
  have hxfn32_diff : DifferentiableAt ℝ (fun t : ℝ ↦ xfn t ^ (3 / 2 : ℝ)) 0 :=
    hxfn_diff.rpow_const (Or.inl hxfn0.ne')
  have h52_diff : DifferentiableAt ℝ (fun t : ℝ ↦ (1 - t) ^ (5 / 2 : ℝ)) 0 :=
    h1m_diff.rpow_const (Or.inl (by norm_num))
  have h72_diff : DifferentiableAt ℝ (fun t : ℝ ↦ (1 - t) ^ (7 / 2 : ℝ)) 0 :=
    h1m_diff.rpow_const (Or.inl (by norm_num))
  have hgA_diff : DifferentiableAt ℝ gA 0 := by fun_prop (disch := norm_num)
  have hgE_diff : DifferentiableAt ℝ gE 0 := by fun_prop (disch := norm_num)
  have hgN_diff : DifferentiableAt ℝ gN 0 := by fun_prop (disch := norm_num)
  have hgN0 : gN 0 ≠ 0 := by
    rw [show gN 0 = (radialFreqOfAzimuthal η 0 ξϕ ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) * arunNTotal η 0
        (radialFreqOfAzimuthal η 0 ξϕ ^ (2 / 3 : ℝ)) by
      simp only [gN, xfn, hr0, arunNTotal_apply, arunNn_apply, arunN1_apply, arunNhered_apply,
        heredEnhancementN_apply]; ring]
    exact mul_ne_zero (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hr _) _).ne' hN
  have hcomp := (((hgA_diff.mul hgE_diff).neg.div hgN_diff hgN0).hasDerivAt.isBigO_sub.congr_right
    fun _ ↦ sub_zero _).comp_tendsto (by
      simpa using (continuous_pow 2 : Continuous (fun e : ℝ ↦ e ^ 2)).tendsto 0)
  refine ((Asymptotics.isBigO_refl id (𝓝 0)).mul hcomp).congr'
    (Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) one_pos) fun eₜ he ↦ ?_)
    (EventuallyEq.of_eq (funext fun eₜ ↦ by simp only [Function.comp_def, id]; ring))
  have h1e := one_sub_sq_pos (mem_ball_zero_iff.mp he)
  have hgE_eq : gE (eₜ ^ 2) = (1 - eₜ ^ 2) * arunETotal η eₜ (xfn (eₜ ^ 2)) := by
    simp only [gE, arunETotal_apply, arunEn_apply, arunE1_apply, arunEhered_apply,
      heredEnhancementE_apply]; field_simp [h1e.ne']
  have hgN_eq : gN (eₜ ^ 2) = xfn (eₜ ^ 2) ^ (3 / 2 : ℝ) * arunNTotal η eₜ (xfn (eₜ ^ 2)) +
      dRadialFreq_dEcc η eₜ ξϕ * eₜ * (1 - eₜ ^ 2) * arunETotal η eₜ (xfn (eₜ ^ 2)) := by
    simp only [gN, arunNTotal_apply, arunNn_apply, arunN1_apply, arunNhered_apply,
      heredEnhancementN_apply, hgE_eq, gD_ecc, dRadialFreq_dEcc_apply]; field_simp [h1e.ne']
  have hH0 : H 0 = pnF1LiteralExact η ξϕ := by
    simp only [H, gA, gE, gN, xfn, hr0, pnF1LiteralExact_apply, dRadialFreq_dAzimuthal_apply,
      arunETotal_apply, arunEn_apply, arunE1_apply, arunEhered_apply, heredEnhancementE_apply,
      arunNTotal_apply, arunNn_apply, arunN1_apply, arunNhered_apply, heredEnhancementN_apply]
    ring
  have hHe : eₜ * H (eₜ ^ 2) = pnEccDerivLiteral η eₜ ξϕ := by
    rw [pnEccDerivLiteral_apply, pnEccDerivOfX_apply]; dsimp only [H]
    rw [show gA (eₜ ^ 2) = dRadialFreq_dAzimuthal η eₜ ξϕ by
        simp [gA, dRadialFreq_dAzimuthal_apply],
      hgE_eq, hgN_eq, show xfn (eₜ ^ 2) = radialFreqOfAzimuthal η eₜ ξϕ ^ (2 / 3 : ℝ) by
        simp only [xfn, r, radialFreqOfAzimuthal_apply, radialToAzimuthalFreqRatio_apply]]
    ring
  change eₜ * (H (eₜ ^ 2) - H 0) = _; rw [mul_sub, hH0, hHe]

private lemma rpow_one_sub_two_thirds_isBigO {f : ℝ → ℝ}
    (hf : f =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (2 / 3 : ℝ)) :
    (fun ξϕ ↦ (1 - f ξϕ) ^ (2 / 3 : ℝ) - 1) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (2 / 3 : ℝ) := by
  have hd : (fun u : ℝ ↦ (1 - u) ^ (2 / 3 : ℝ) - (1 - 0 : ℝ) ^ (2 / 3 : ℝ)) =O[𝓝 0]
      fun u ↦ u - 0 := (((hasDerivAt_id (0 : ℝ)).const_sub 1).rpow_const
    (Or.inl (by norm_num : (1 - 0 : ℝ) ≠ 0))).isBigO_sub
  exact ((hd.comp_tendsto (hf.trans_tendsto (tendsto_rpow_pos_of_pos (by norm_num)))).congr
    (fun _ ↦ by simp) fun _ ↦ sub_zero _).trans hf

/-- 1.5PN asymptotic agreement of `pnF1LiteralExact` and `pnF1Literal` as `ξ_ϕ → 0⁺`. -/
theorem pnF1LiteralExact_sub_pnF1Literal_isBigO (η : ℝ) :
    (fun ξϕ ↦ ξϕ * (pnF1LiteralExact η ξϕ - pnF1Literal η ξϕ)) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := by
  have hr0 : (fun ξϕ ↦ radialToAzimuthalFreqRatio η 0 ξϕ - pn15Poly 1 (-3) 0 ξϕ) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := (isBigO_pn15_rpow43 (-(18 - 28 * η) / 4)).congr_left
    fun _ ↦ by simp only [radialToAzimuthalFreqRatio_apply, pn15Poly]; ring
  have hr_pos := (radialToAzimuthalFreqRatio_tendsto_one η 0).eventually (lt_mem_nhds one_pos)
  have hf_sub : (fun ξϕ ↦ 1 - radialToAzimuthalFreqRatio η 0 ξϕ) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (2 / 3 : ℝ) :=
    ((hr0.neg_left.trans (isBigO_rpow_le_rpow (by norm_num : (2 / 3 : ℝ) ≤ 4 / 3))).add
      ((Asymptotics.isBigO_refl (fun ξϕ : ℝ ↦ ξϕ ^ (2 / 3 : ℝ)) (𝓝[>] 0)).const_mul_left 3)
      ).congr_left fun _ ↦ by simp only [pn15Poly]; ring
  have hr23 : (fun ξϕ ↦ radialToAzimuthalFreqRatio η 0 ξϕ ^ (2 / 3 : ℝ) - 1) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (2 / 3 : ℝ) :=
    (rpow_one_sub_two_thirds_isBigO hf_sub).congr_left fun _ ↦ by rw [sub_sub_cancel]
  have hx_lit : (fun ξϕ ↦ radialFreqOfAzimuthal η 0 ξϕ ^ (2 / 3 : ℝ) - pn15Poly 0 1 0 ξϕ) =O[
      𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := by
    refine (((Asymptotics.isBigO_refl _ (𝓝[>] 0)).mul hr23).trans
      isBigO_rpow_two_thirds_mul_self).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin, hr_pos] with ξϕ hξ hr
    dsimp only [pn15Poly]; rw [radialFreqOfAzimuthal_apply, Real.mul_rpow hξ.le hr.le]; ring
  have hx_lit32 : (fun ξϕ ↦ (radialFreqOfAzimuthal η 0 ξϕ ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) -
      pn15Poly 0 0 1 ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := by
    have hq := ((Asymptotics.isBigO_refl (fun ξϕ : ℝ ↦ ξϕ ^ (2 / 3 : ℝ)) (𝓝[>] 0)).const_mul_left
      (-3)).add ((isBigO_rpow_le_rpow (by norm_num : (2 / 3 : ℝ) ≤ 4 / 3)).const_mul_left
        (-(18 - 28 * η) / 4))
    refine ((((isBigO_rpow_le_rpow (by norm_num : (2 / 3 : ℝ) ≤ 1)).congr_left
      fun ξϕ ↦ Real.rpow_one ξϕ).mul hq).trans isBigO_rpow_two_thirds_mul_self).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin, hr_pos] with ξϕ hξ hr; dsimp only [pn15Poly]
    rw [rpow_two_thirds_three_halves (by rw [radialFreqOfAzimuthal_apply]; exact mul_pos hξ hr),
      radialFreqOfAzimuthal_apply, radialToAzimuthalFreqRatio_zero_ecc]; ring
  have hcomb (c₀ c₁ c₂ : ℝ) : (fun ξϕ ↦ c₀ + c₁ * radialFreqOfAzimuthal η 0 ξϕ ^ (2 / 3 : ℝ) +
      c₂ * (radialFreqOfAzimuthal η 0 ξϕ ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) -
      pn15Poly c₀ c₁ c₂ ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := by
    refine (isBigO_pn15_add (isBigO_pn15_add ((Asymptotics.isBigO_zero _ _).congr_left fun ξϕ ↦
      (sub_self (pn15Poly c₀ 0 0 ξϕ)).symm) (isBigO_pn15_const_mul c₁ hx_lit))
      (isBigO_pn15_const_mul c₂ hx_lit32)).congr_left fun _ ↦ ?_
    simp only [pn15Poly]; ring
  have he0 : (fun ξϕ ↦ arunETotal η 0 (radialFreqOfAzimuthal η 0 ξϕ ^ (2 / 3 : ℝ)) -
      pn15Poly (304 / 15) (-(939 / 35) - 4084 * η / 45) (394 * Real.pi / 3) ξϕ) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
    (hcomb (304 / 15) (-(939 / 35) - 4084 * η / 45) (394 * Real.pi / 3)).congr_left fun _ ↦ by
      simp only [arunETotal_apply, arunEn_apply, arunE1_apply, arunEhered_apply,
        heredEnhancementE_apply, pn15Poly]; ring
  have hn0 : (fun ξϕ ↦ arunNTotal η 0 (radialFreqOfAzimuthal η 0 ξϕ ^ (2 / 3 : ℝ)) -
      pn15Poly (96 / 5) (-(4846 / 35) - 264 * η / 5) (384 * Real.pi / 5) ξϕ) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
    (hcomb (96 / 5) (-(4846 / 35) - 264 * η / 5) (384 * Real.pi / 5)).congr_left fun _ ↦ by
      simp only [arunNTotal_apply, arunNn_apply, arunN1_apply, arunNhered_apply,
        heredEnhancementN_apply, pn15Poly]; ring
  refine (isBigO_pn15_div (by norm_num : 1 * (96 / 5 : ℝ) ≠ 0) (isBigO_pn15_neg (isBigO_pn15_mul
    (dRadialFreq_dAzimuthal_zero_isBigO η) he0)) (isBigO_pn15_mul hr0 hn0)).congr' ?_
    EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, hr_pos] with ξϕ hξ hr
  rw [pnF1LiteralExact_apply, pnF1Literal_apply]; dsimp only
  rw [rpow_two_thirds_three_halves (by rw [radialFreqOfAzimuthal_apply]; exact mul_pos hξ hr),
    radialFreqOfAzimuthal_apply, mul_sub ξϕ, mul_assoc ξϕ, mul_div_mul_cancel_left' hξ.ne',
    sub_eq_add_neg _ (377 * Real.pi / 144), mul_pnLin _ _ _ hξ]; simp only [pn15Poly]; ring

/-- Erratum theorem: the literal `x = ξ^{2/3}` convention shifts the 1PN (`ξ_ϕ^{2/3}`)
antiderivative coefficient from `197 η / 72 - 2833 / 2016` to `197 η / 72 - 12409 / 2016`
(difference `-19 / 4 ≠ 0`), shifting `pnF1` by `-(19 / 6) ξ_ϕ^{-1/3}` and `pnF1AntiDeriv` by
`-(19 / 4) ξ_ϕ^{2/3}`. -/
theorem l297_literal_x_differs_from_eq37 (η : ℝ) :
    (197 * η / 72 - 12409 / 2016 : ℝ) - (197 * η / 72 - 2833 / 2016) = -(19 / 4 : ℝ) ∧
      (-(19 / 4 : ℝ) ≠ 0) ∧
      (∀ {ξϕ : ℝ}, 0 < ξϕ →
        pnF1Literal η ξϕ - pnF1 η ξϕ = -(19 / 6 : ℝ) * ξϕ ^ (-(1 / 3 : ℝ)) ∧
          pnF1Literal η ξϕ ≠ pnF1 η ξϕ ∧
          pnF1LiteralAntiDeriv η ξϕ - pnF1AntiDeriv η ξϕ = -(19 / 4 : ℝ) * ξϕ ^ (2 / 3 : ℝ)) := by
  refine ⟨by ring, by norm_num, fun {ξϕ} hξ ↦ ?_⟩
  have hdiff : pnF1Literal η ξϕ - pnF1 η ξϕ = -(19 / 6 : ℝ) * ξϕ ^ (-(1 / 3 : ℝ)) := by
    simp only [pnF1Literal_apply, pnF1_apply]; ring
  exact ⟨hdiff, sub_ne_zero.mp (hdiff ▸ mul_ne_zero (by norm_num)
    (Real.rpow_pos_of_pos hξ _).ne'), by
      simp only [pnF1LiteralAntiDeriv_apply, pnF1AntiDeriv_apply]; ring⟩

/-- Asymptotic limit `ξ_ϕ^{1/3} (f₁^{lit,exact}(ξ_ϕ) - f₁^{exact}(ξ_ϕ)) → -19/6` as `ξ_ϕ → 0⁺`. -/
theorem tendsto_pnF1LiteralExact_sub_pnF1Exact (η : ℝ) :
    Tendsto (fun ξϕ ↦ ξϕ ^ (1 / 3 : ℝ) * (pnF1LiteralExact η ξϕ - pnF1Exact η ξϕ))
      (𝓝[>] 0) (𝓝 (-(19 / 6 : ℝ))) := by
  have hdiff : (fun ξϕ ↦ ξϕ * (pnF1LiteralExact η ξϕ - pnF1Exact η ξϕ) -
      (-(19 / 6 : ℝ)) * ξϕ ^ (2 / 3 : ℝ)) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := by
    refine ((pnF1LiteralExact_sub_pnF1Literal_isBigO η).sub (pnF1Exact_sub_pnF1_isBigO η)).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦ ?_) EventuallyEq.rfl
    have hmul : ξϕ * (pnF1Literal η ξϕ - pnF1 η ξϕ) = -(19 / 6 : ℝ) * ξϕ ^ (2 / 3 : ℝ) := by
      rw [((l297_literal_x_differs_from_eq37 η).2.2 hξ).1, mul_left_comm,
        mul_rpow_neg_one_third hξ]
    dsimp only; linarith
  have hrem : (fun ξϕ ↦ ξϕ ^ (1 / 3 : ℝ) * (pnF1LiteralExact η ξϕ - pnF1Exact η ξϕ) -
      (-(19 / 6 : ℝ))) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (2 / 3 : ℝ) :=
    (hdiff.mul (Asymptotics.isBigO_refl (fun ξϕ : ℝ ↦ ξϕ ^ (-(2 / 3 : ℝ))) (𝓝[>] 0))).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦ by
        dsimp only; rw [sub_mul, mul_right_comm ξϕ _ (ξϕ ^ (-(2 / 3 : ℝ))),
          show ξϕ * ξϕ ^ (-(2 / 3 : ℝ)) = ξϕ ^ (1 / 3 : ℝ) by
            rw [← Real.rpow_one_add' hξ.le (by norm_num)]; congr 1; norm_num,
          mul_assoc, show ξϕ ^ (2 / 3 : ℝ) * ξϕ ^ (-(2 / 3 : ℝ)) = 1 by
            rw [← Real.rpow_add hξ, add_neg_cancel, Real.rpow_zero], mul_one])
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ hξ ↦ by
        dsimp only; rw [← Real.rpow_add hξ]; norm_num)
  simpa using (hrem.trans_tendsto (tendsto_rpow_pos_of_pos (by norm_num))).add
    (tendsto_const_nhds (x := -(19 / 6 : ℝ)))

private lemma rpow23_bounds {a lo hi : ℝ} (ha : 0 < a) (hlon : 0 ≤ lo) (hhin : 0 ≤ hi)
    (hlo : lo ^ 3 < a ^ 2) (hhi : a ^ 2 < hi ^ 3) : lo < a ^ (2 / 3 : ℝ) ∧ a ^ (2 / 3 : ℝ) < hi :=
  have h3 : (a ^ (2 / 3 : ℝ)) ^ 3 = a ^ 2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul ha.le]; norm_num
  have hp := (Real.rpow_pos_of_pos ha (2 / 3 : ℝ)).le
  ⟨by rw [← pow_lt_pow_iff_left₀ hlon hp (by norm_num : 3 ≠ 0), h3]; exact hlo,
   by rw [← pow_lt_pow_iff_left₀ hp hhin (by norm_num : 3 ≠ 0), h3]; exact hhi⟩

/-- Concrete witness of the literal `x = ξ^{2/3}` erratum at `η = 1/4`, `ξ_ϕ = 1/100`. -/
theorem l297_literal_x_witness :
    pnF1Literal (1 / 4) (1 / 100) < pnF1 (1 / 4) (1 / 100) ∧
      pnF1LiteralExact (1 / 4) (1 / 100) < pnF1Exact (1 / 4) (1 / 100) ∧
      pnF1LiteralExact (1 / 4) (1 / 100) ≠ pnF1Exact (1 / 4) (1 / 100) := by
  have hξ : (0 : ℝ) < 1 / 100 := by norm_num
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  let x : ℝ := (1 / 100 : ℝ) ^ (2 / 3 : ℝ)
  have ⟨hx_lo, hx_hi⟩ := rpow23_bounds (lo := 46 / 1000) (hi := 47 / 1000)
    hξ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx2 : (1 / 100 : ℝ) ^ (4 / 3 : ℝ) = x ^ 2 := by
    simp only [x, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hξ.le]; norm_num
  have hx32 : x ^ (3 / 2 : ℝ) = 1 / 100 := rpow_two_thirds_three_halves hξ
  let r_rat := radialToAzimuthalFreqRatio (1 / 4) 0 (1 / 100)
  have hr_rat : r_rat = 1 - 3 * x - 11 / 4 * x ^ 2 := by
    simp only [r_rat, radialToAzimuthalFreqRatio_zero_ecc, hx2, x]; ring
  have hr_rat_lo : (85 / 100 : ℝ) < r_rat := by rw [hr_rat]; nlinarith
  have hr_rat_hi : r_rat < 86 / 100 := by rw [hr_rat]; nlinarith
  let r0 := radialFreqOfAzimuthal (1 / 4) 0 (1 / 100)
  have hr0_eq : r0 = (1 / 100 : ℝ) * r_rat := radialFreqOfAzimuthal_apply _ _ _
  have hr0_pos : 0 < r0 := by rw [hr0_eq]; positivity
  let xl := r0 ^ (2 / 3 : ℝ)
  have ⟨hxl_lo, hxl_hi⟩ := rpow23_bounds (lo := 41 / 1000) (hi := 43 / 1000)
    hr0_pos (by norm_num) (by norm_num) (by rw [hr0_eq]; nlinarith) (by rw [hr0_eq]; nlinarith)
  have hxl32 : xl ^ (3 / 2 : ℝ) = (1 / 100 : ℝ) * r_rat := by
    rw [← hr0_eq]; exact rpow_two_thirds_three_halves hr0_pos
  let A0 := dRadialFreq_dAzimuthal (1 / 4) 0 (1 / 100)
  let E0 := arunETotal (1 / 4) 0 x; let N0 := arunNTotal (1 / 4) 0 x
  let El := arunETotal (1 / 4) 0 xl; let Nl := arunNTotal (1 / 4) 0 xl
  have ha0 : 0 < A0 := by
    rw [show A0 = 1 - 5 * x - 7 * (18 - 28 * (1 / 4)) * x ^ 2 / 12 by
      simp only [A0, dRadialFreq_dAzimuthal_apply, hx2, x]; ring]; nlinarith
  have hE_hi : E0 < 222 / 10 := by
    rw [show E0 = 304 / 15 - (15598 / 315) * x + 197 * Real.pi / 150 by
      simp only [E0, arunETotal_apply, arunEn_apply, arunE1_apply, arunEhered_apply,
        heredEnhancementE_apply, hx32]; norm_num [Real.one_rpow]; ring]; linarith
  have hN_lo : 144 / 10 < N0 := by
    rw [show N0 = 96 / 5 - (5308 / 35) * x + 96 * Real.pi / 125 by
      simp only [N0, arunNTotal_apply, arunNn_apply, arunN1_apply, arunNhered_apply,
        heredEnhancementN_apply, hx32]; norm_num [Real.one_rpow]; ring]; linarith
  have hEl_lo : 216 / 10 < El := by
    rw [show El = 304 / 15 - (15598 / 315) * xl + 197 * (r_rat * Real.pi) / 150 by
      simp only [El, arunETotal_apply, arunEn_apply, arunE1_apply, arunEhered_apply,
        heredEnhancementE_apply, hxl32]; norm_num [Real.one_rpow]; ring]; nlinarith
  have hNl_eq : Nl = 96 / 5 - (5308 / 35) * xl + 96 * (r_rat * Real.pi) / 125 := by
    simp only [Nl, arunNTotal_apply, arunNn_apply, arunN1_apply, arunNhered_apply,
      heredEnhancementN_apply, hxl32]; norm_num [Real.one_rpow]; ring
  have hNl_hi : Nl < 151 / 10 := by rw [hNl_eq]; nlinarith
  have hNl_pos : 0 < Nl := by rw [hNl_eq]; nlinarith
  have h1 : pnF1Literal (1 / 4) (1 / 100) < pnF1 (1 / 4) (1 / 100) := by
    linarith [((l297_literal_x_differs_from_eq37 (1 / 4)).2.2 hξ).1,
      Real.rpow_pos_of_pos hξ (-(1 / 3 : ℝ))]
  have h2 : pnF1LiteralExact (1 / 4) (1 / 100) < pnF1Exact (1 / 4) (1 / 100) := by
    rw [pnF1LiteralExact_apply, pnF1Exact_apply]; dsimp only
    change -(A0 * El) / (xl ^ (3 / 2 : ℝ) * Nl) < -(A0 * E0) / ((1 / 100 : ℝ) * N0)
    rw [hxl32]
    have hA := div_lt_div₀ hE_hi hN_lo.le (by norm_num) (by norm_num)
    have hB := div_lt_div₀ hEl_lo (mul_le_mul hr_rat_hi.le hNl_hi.le hNl_pos.le (by norm_num))
      (by linarith) (mul_pos (by linarith) hNl_pos)
    have hsc := div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (by linarith : E0 / N0 < El / (r_rat * Nl)) ha0) hξ
    linarith [show -(A0 * El) / ((1 / 100 : ℝ) * r_rat * Nl) =
        -(A0 * (El / (r_rat * Nl)) / (1 / 100 : ℝ)) by ring,
      show -(A0 * E0) / ((1 / 100 : ℝ) * N0) = -(A0 * (E0 / N0) / (1 / 100 : ℝ)) by ring]
  exact ⟨h1, h2, h2.ne⟩

/-! ## Integrating Factors to 1.5PN (Eqs. 37–40) -/

/-- Explicit 1.5PN integrating factor `A(ξ_ϕ)`. -/
noncomputable def pnA (η ξϕ : ℝ) : ℝ := ξϕ ^ (-(19 / 18 : ℝ)) *
  (1 + (197 * η / 72 - 2833 / 2016) * ξϕ ^ (2 / 3 : ℝ) - 377 * Real.pi * ξϕ / 144)
theorem pnA_def : pnA = fun η ξϕ ↦ ξϕ ^ (-(19 / 18 : ℝ)) * (1 +
    (197 * η / 72 - 2833 / 2016) * ξϕ ^ (2 / 3 : ℝ) - 377 * Real.pi * ξϕ / 144) := by rfl
@[simp, grind =] theorem pnA_apply (η ξϕ : ℝ) : pnA η ξϕ = ξϕ ^ (-(19 / 18 : ℝ)) *
    (1 + (197 * η / 72 - 2833 / 2016) * ξϕ ^ (2 / 3 : ℝ) - 377 * Real.pi * ξϕ / 144) := by rfl

/-- Explicit 1.5PN squared integrating factor `A₂(ξ_ϕ)`. -/
noncomputable def pnA2 (η ξϕ : ℝ) : ℝ := ξϕ ^ (-(19 / 9 : ℝ)) *
  (1 + (197 * η / 36 - 2833 / 1008) * ξϕ ^ (2 / 3 : ℝ) - 377 * Real.pi * ξϕ / 72)
theorem pnA2_def : pnA2 = fun η ξϕ ↦ ξϕ ^ (-(19 / 9 : ℝ)) * (1 +
    (197 * η / 36 - 2833 / 1008) * ξϕ ^ (2 / 3 : ℝ) - 377 * Real.pi * ξϕ / 72) := by rfl
@[simp, grind =] theorem pnA2_apply (η ξϕ : ℝ) : pnA2 η ξϕ = ξϕ ^ (-(19 / 9 : ℝ)) *
    (1 + (197 * η / 36 - 2833 / 1008) * ξϕ ^ (2 / 3 : ℝ) - 377 * Real.pi * ξϕ / 72) := by rfl

/-- Explicit 1.5PN third-order integrating factor `B(ξ_ϕ)`. -/
noncomputable def pnB (η ξϕ : ℝ) : ℝ := -(3323 / 1824 : ℝ) * ξϕ ^ (-(19 / 9 : ℝ)) *
  (1 + 19 * (576485 * η + 64718) * ξϕ ^ (2 / 3 : ℝ) / 5443074 -
    1128011 * Real.pi * ξϕ / 478512)
theorem pnB_def : pnB = fun η ξϕ ↦ -(3323 / 1824 : ℝ) * ξϕ ^ (-(19 / 9 : ℝ)) *
    (1 + 19 * (576485 * η + 64718) * ξϕ ^ (2 / 3 : ℝ) / 5443074 -
      1128011 * Real.pi * ξϕ / 478512) := by rfl
@[simp, grind =] theorem pnB_apply (η ξϕ : ℝ) : pnB η ξϕ = -(3323 / 1824 : ℝ) *
    ξϕ ^ (-(19 / 9 : ℝ)) * (1 + 19 * (576485 * η + 64718) * ξϕ ^ (2 / 3 : ℝ) / 5443074 -
      1128011 * Real.pi * ξϕ / 478512) := by rfl

/-- Explicit 1.5PN product `A(ξ_ϕ) B(ξ_ϕ)`. -/
noncomputable def pnAB (η ξϕ : ℝ) : ℝ := -(3323 / 1824 : ℝ) * ξϕ ^ (-(19 / 6 : ℝ)) *
  (1 + (137845708 * η - 34236165) * ξϕ ^ (2 / 3 : ℝ) / 29029728 -
    396797 * Real.pi * ξϕ / 79752)
theorem pnAB_def : pnAB = fun η ξϕ ↦ -(3323 / 1824 : ℝ) * ξϕ ^ (-(19 / 6 : ℝ)) *
    (1 + (137845708 * η - 34236165) * ξϕ ^ (2 / 3 : ℝ) / 29029728 -
      396797 * Real.pi * ξϕ / 79752) := by rfl
@[simp, grind =] theorem pnAB_apply (η ξϕ : ℝ) : pnAB η ξϕ = -(3323 / 1824 : ℝ) *
    ξϕ ^ (-(19 / 6 : ℝ)) * (1 + (137845708 * η - 34236165) * ξϕ ^ (2 / 3 : ℝ) / 29029728 -
      396797 * Real.pi * ξϕ / 79752) := by rfl

/-- Explicit derivative `B'(ξ_ϕ)` for `0 < ξ_ϕ`. -/
noncomputable def pnBDeriv (η ξϕ : ℝ) : ℝ := -(3323 / 1824 : ℝ) * ξϕ ^ (-(28 / 9 : ℝ)) *
  (-(19 / 9 : ℝ) - (13 / 9 : ℝ) * (19 * (576485 * η + 64718) / 5443074) * ξϕ ^ (2 / 3 : ℝ) +
    (10 / 9 : ℝ) * (1128011 * Real.pi / 478512) * ξϕ)
theorem pnBDeriv_def : pnBDeriv = fun η ξϕ ↦ -(3323 / 1824 : ℝ) * ξϕ ^ (-(28 / 9 : ℝ)) *
    (-(19 / 9 : ℝ) - (13 / 9 : ℝ) * (19 * (576485 * η + 64718) / 5443074) * ξϕ ^ (2 / 3 : ℝ) +
      (10 / 9 : ℝ) * (1128011 * Real.pi / 478512) * ξϕ) := by rfl
@[simp, grind =] theorem pnBDeriv_apply (η ξϕ : ℝ) : pnBDeriv η ξϕ = -(3323 / 1824 : ℝ) *
    ξϕ ^ (-(28 / 9 : ℝ)) * (-(19 / 9 : ℝ) - (13 / 9 : ℝ) * (19 * (576485 * η + 64718) /
      5443074) * ξϕ ^ (2 / 3 : ℝ) + (10 / 9 : ℝ) * (1128011 * Real.pi / 478512) * ξϕ) := by rfl

private lemma exp_log_pn15_isBigO (k c₂ c₃ : ℝ) :
    (fun ξϕ ↦ (Real.exp (k * Real.log ξϕ + c₂ * ξϕ ^ (2 / 3 : ℝ) + c₃ * ξϕ) -
      ξϕ ^ k * (1 + c₂ * ξϕ ^ (2 / 3 : ℝ) + c₃ * ξϕ)) / ξϕ ^ k) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := by
  let ht := isBigO_pn15_tail c₂ c₃
  have hexp : (fun ξϕ : ℝ ↦ Real.exp (c₂ * ξϕ ^ (2 / 3 : ℝ) + c₃ * ξϕ) -
      (1 + c₂ * ξϕ ^ (2 / 3 : ℝ) + c₃ * ξϕ)) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
    ((exp_sub_one_add_isBigO.comp_tendsto (ht.trans_tendsto (tendsto_rpow_pos_of_pos
      (by norm_num)))).trans (((ht.mul ht).trans isBigO_rpow_two_thirds_mul_self).congr_left
        fun _ ↦ (sq _).symm)).congr_left fun _ ↦ by simp only [Function.comp_def]; ring
  refine hexp.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦ ?_)
    EventuallyEq.rfl
  dsimp only
  have hexp_mul : Real.exp (k * Real.log ξϕ + c₂ * ξϕ ^ (2 / 3 : ℝ) + c₃ * ξϕ) =
      ξϕ ^ k * Real.exp (c₂ * ξϕ ^ (2 / 3 : ℝ) + c₃ * ξϕ) := by
    rw [show k * Real.log ξϕ + c₂ * ξϕ ^ (2 / 3 : ℝ) + c₃ * ξϕ =
        Real.log ξϕ * k + (c₂ * ξϕ ^ (2 / 3 : ℝ) + c₃ * ξϕ) by ring,
      Real.exp_add, ← Real.rpow_def_of_pos hξ]
  rw [hexp_mul, ← mul_sub, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hξ k).ne']

/-- 1.5PN approximation `eccFactorA (pnF1AntiDeriv η) = pnA` up to `O(ξ_ϕ^{4/3})`. -/
theorem eccFactorA_pnF1AntiDeriv_isBigO (η : ℝ) :
    (fun ξϕ ↦ (eccFactorA (pnF1AntiDeriv η) ξϕ - pnA η ξϕ) / ξϕ ^ (-(19 / 18 : ℝ))) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := by
  refine (exp_log_pn15_isBigO (-(19 / 18 : ℝ)) (197 * η / 72 - 2833 / 2016)
    (-(377 * Real.pi / 144))).congr' (Filter.Eventually.of_forall fun ξϕ ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [eccFactorA_apply, pnF1AntiDeriv_apply, pnA_apply]; ring_nf

/-- 1.5PN approximation `eccFactorA2 (pnF1AntiDeriv η) = pnA2` up to `O(ξ_ϕ^{4/3})`. -/
theorem eccFactorA2_pnF1AntiDeriv_isBigO (η : ℝ) :
    (fun ξϕ ↦ (eccFactorA2 (pnF1AntiDeriv η) ξϕ - pnA2 η ξϕ) / ξϕ ^ (-(19 / 9 : ℝ))) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := by
  refine (exp_log_pn15_isBigO (-(19 / 9 : ℝ)) (197 * η / 36 - 2833 / 1008)
    (-(377 * Real.pi / 72))).congr' (Filter.Eventually.of_forall fun ξϕ ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [eccFactorA2_apply, pnF1AntiDeriv_apply, pnA2_apply]; ring_nf

/-- Consistency `pnA^2 = pnA2` up to `O(ξ_ϕ^{4/3})` relative error. -/
theorem pnA_sq_sub_pnA2_isBigO (η : ℝ) :
    (fun ξϕ ↦ (pnA η ξϕ ^ 2 - pnA2 η ξϕ) / ξϕ ^ (-(19 / 9 : ℝ))) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := by
  have ht := isBigO_pn15_tail (197 * η / 72 - 2833 / 2016) (-(377 * Real.pi / 144))
  refine ((ht.mul ht).trans isBigO_rpow_two_thirds_mul_self).congr'
    (Filter.Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [pnA_apply, pnA2_apply, mul_pow, show (ξϕ ^ (-(19 / 18 : ℝ))) ^ 2 =
    ξϕ ^ (-(19 / 9 : ℝ)) by rw [sq, ← Real.rpow_add hξ]; congr 1; norm_num]
  field_simp [(Real.rpow_pos_of_pos hξ (-(19 / 9 : ℝ))).ne']; ring

private lemma rpow_neg19_9 {ξϕ : ℝ} (hξ : 0 < ξϕ) :
    ξϕ ^ (-(19 / 9 : ℝ)) = ξϕ ^ (-(28 / 9 : ℝ)) * ξϕ := by
  rw [← Real.rpow_add_one hξ.ne']; congr 1; norm_num

/-- Derivative `B'(ξ_ϕ) = pnBDeriv η ξϕ` for `0 < ξ_ϕ`. -/
theorem hasDerivAt_pnB (η : ℝ) {ξϕ : ℝ} (hξ : 0 < ξϕ) :
    HasDerivAt (pnB η) (pnBDeriv η ξϕ) ξϕ := by
  let b2 : ℝ := 19 * (576485 * η + 64718) / 5443074; let b3 : ℝ := -(1128011 * Real.pi / 478512)
  have h2 := ((hasDerivAt_const ξϕ (1 : ℝ)).add
    ((hasDerivAt_rpow_pt (2 / 3) hξ.ne').const_mul b2)).add ((hasDerivAt_id ξϕ).const_mul b3)
  refine ((((hasDerivAt_rpow_pt (-(19 / 9 : ℝ)) hξ.ne').mul h2).const_mul
    (-(3323 / 1824 : ℝ))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      simp only [pnB_apply, b2, b3, Pi.mul_apply, Pi.add_apply, id]; ring)).congr_deriv ?_
  dsimp only [Pi.add_apply, id]; rw [show ξϕ ^ (-(19 / 9 : ℝ) - 1) = ξϕ ^ (-(28 / 9 : ℝ)) by
    congr 1; norm_num, rpow_neg19_9 hξ, pnBDeriv_apply]
  linear_combination (-(3323 / 1824 : ℝ)) * (2 / 3 : ℝ) * b2 * ξϕ ^ (-(28 / 9 : ℝ)) *
    mul_rpow_sub_one (p := (2 / 3 : ℝ)) hξ

/-- 1.5PN ODE matching `B'(ξ_ϕ) - A₂(ξ_ϕ) f₃(ξ_ϕ) = O(ξ_ϕ^{-16/9})` as `ξ_ϕ → 0⁺`. -/
theorem deriv_pnB_sub_A2_mul_F3_isBigO (η : ℝ) :
    (fun ξϕ ↦ (deriv (pnB η) ξϕ - eccFactorA2 (pnF1AntiDeriv η) ξϕ * pnF3 η ξϕ) /
      ξϕ ^ (-(28 / 9 : ℝ))) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := by
  let a₂ : ℝ := 197 * η / 36 - 2833 / 1008; let a₃ : ℝ := -(377 * Real.pi / 72)
  let f₃₂ : ℝ := 472943 / 41472 - 163307 * η / 10368; let f₃₃ : ℝ := 53107 * Real.pi / 3456
  have hB_poly : (fun ξϕ ↦ (pnBDeriv η ξϕ - pnA2 η ξϕ * pnF3 η ξϕ) /
      ξϕ ^ (-(28 / 9 : ℝ))) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := by
    refine (((isBigO_pn15_tail a₂ a₃).mul (isBigO_pn15_tail f₃₂ f₃₃)).trans
      isBigO_rpow_two_thirds_mul_self).neg_left.congr' (Filter.Eventually.mono self_mem_nhdsWithin
        fun ξϕ hξ ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [pnA2_apply, pnBDeriv_apply, rpow_neg19_9 hξ,
      show ξϕ ^ (-(28 / 9 : ℝ)) * ξϕ * (1 + (197 * η / 36 - 2833 / 1008) * ξϕ ^ (2 / 3 : ℝ) -
        377 * Real.pi * ξϕ / 72) * pnF3 η ξϕ = ξϕ ^ (-(28 / 9 : ℝ)) *
        ((1 + a₂ * ξϕ ^ (2 / 3 : ℝ) + a₃ * ξϕ) * (ξϕ * pnF3 η ξϕ)) by simp only [a₂, a₃]; ring,
      pnF3_apply, mul_pnLin _ _ _ hξ]
    field_simp [(Real.rpow_pos_of_pos hξ (-(28 / 9 : ℝ))).ne']; simp only [a₂, a₃, f₃₂, f₃₃]; ring
  have hA2_err : (fun ξϕ ↦ (pnA2 η ξϕ - eccFactorA2 (pnF1AntiDeriv η) ξϕ) * pnF3 η ξϕ /
      ξϕ ^ (-(28 / 9 : ℝ))) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := by
    have hF3 : (fun ξϕ ↦ ξϕ * pnF3 η ξϕ) =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ) :=
      ((tendsto_pn15Poly (3323 / 864) f₃₂ f₃₃).congr' (Filter.Eventually.mono self_mem_nhdsWithin
        fun ξϕ hξ ↦ by dsimp only [pn15Poly]; rw [pnF3_apply, mul_pnLin _ _ _ hξ])).isBigO_one ℝ
    refine (((eccFactorA2_pnF1AntiDeriv_isBigO η).neg_left.mul hF3).congr_right
      fun _ ↦ mul_one _).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦ ?_)
      EventuallyEq.rfl
    dsimp only; rw [rpow_neg19_9 hξ]
    field_simp [(Real.rpow_pos_of_pos hξ (-(28 / 9 : ℝ))).ne', hξ.ne']; ring
  refine (hB_poly.add hA2_err).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦ ?_)
    EventuallyEq.rfl
  dsimp only; rw [(hasDerivAt_pnB η hξ).deriv]; ring

private lemma continuousOn_rpow_Icc (p : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun s : ℝ ↦ s ^ p) (Icc a b) :=
  continuousOn_id.rpow_const fun _ hs ↦ Or.inl (ha.trans_le hs.1).ne'
private lemma continuousOn_pnBDeriv {a b : ℝ} (ha : 0 < a) (η : ℝ) :
    ContinuousOn (pnBDeriv η) (Icc a b) :=
  (continuousOn_const.mul (continuousOn_rpow_Icc _ ha)).mul ((continuousOn_const.sub
    (continuousOn_const.mul (continuousOn_rpow_Icc _ ha))).add (continuousOn_const.mul
      continuousOn_id))
private lemma continuousOn_pnF1AntiDeriv {a b : ℝ} (ha : 0 < a) (η : ℝ) :
    ContinuousOn (pnF1AntiDeriv η) (Icc a b) :=
  ((continuousOn_const.mul (Real.continuousOn_log.mono fun (_ : ℝ) (hs : _ ∈ Icc a b) ↦
    (ha.trans_le hs.1).ne')).add (continuousOn_const.mul (continuousOn_rpow_Icc _ ha))).sub
    ((continuousOn_const.mul continuousOn_id).div_const 144)
private lemma continuousOn_pnF3 {a b : ℝ} (ha : 0 < a) (η : ℝ) :
    ContinuousOn (pnF3 η) (Icc a b) :=
  ((continuousOn_const.div continuousOn_id fun (_ : ℝ) (hs : _ ∈ Icc a b) ↦
    (ha.trans_le hs.1).ne').add (continuousOn_const.mul (continuousOn_rpow_Icc _ ha))).add
    continuousOn_const
private lemma continuousOn_eccFactorA2_pnF3 {a b : ℝ} (ha : 0 < a) (η : ℝ) :
    ContinuousOn (fun s ↦ eccFactorA2 (pnF1AntiDeriv η) s * pnF3 η s) (Icc a b) :=
  ((Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := (2 : ℝ))).mul
    (continuousOn_pnF1AntiDeriv ha η))).mul (continuousOn_pnF3 ha η)).congr fun _ _ ↦ by
    simp only [Function.comp_def, Pi.mul_apply, eccFactorA2_apply]

/-- Integral identity linking `pnB` increments to `eccFactorBSub` on `[a, b] ⊂ (0, ∞)`. -/
theorem pnB_sub_eccFactorBSub_eq_integral {a b ξ₀ ξ : ℝ} (ha : 0 < a)
    (hξ₀ : ξ₀ ∈ Icc a b) (hξ : ξ ∈ Icc a b) (η : ℝ) :
    (pnB η ξ - pnB η ξ₀) - eccFactorBSub (pnF1AntiDeriv η) (pnF3 η) ξ₀ ξ =
      ∫ s in ξ₀..ξ, (pnBDeriv η s - eccFactorA2 (pnF1AntiDeriv η) s * pnF3 η s) := by
  have hu := uIcc_subset_Icc hξ₀ hξ; have hcont_B := continuousOn_pnBDeriv (b := b) ha η
  have hftc : pnB η ξ - pnB η ξ₀ = ∫ s in ξ₀..ξ, pnBDeriv η s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hasDerivAt_pnB η
      (ha.trans_le (hu hs).1)) (hcont_B.mono hu).intervalIntegrable).symm
  rw [hftc, eccFactorBSub_apply]; simp_rw [← eccFactorA2_apply]
  rw [← intervalIntegral.integral_sub (hcont_B.mono hu).intervalIntegrable
    ((continuousOn_eccFactorA2_pnF3 ha η).mono hu).intervalIntegrable]

/-- Integral comparison between `pnB` and any exact antiderivative `B` of `A₂ f₃`. -/
theorem pnB_sub_antideriv_eq_integral {a b ξ₀ ξ : ℝ} (ha : 0 < a)
    (hξ₀ : ξ₀ ∈ Icc a b) (hξ : ξ ∈ Icc a b) (η : ℝ) {B : ℝ → ℝ}
    (hB : ∀ s ∈ Icc a b, HasDerivAt B (Real.exp (2 * pnF1AntiDeriv η s) * pnF3 η s) s) :
    (pnB η ξ - pnB η ξ₀) - (B ξ - B ξ₀) =
      ∫ s in ξ₀..ξ, (pnBDeriv η s - eccFactorA2 (pnF1AntiDeriv η) s * pnF3 η s) := by
  rw [antideriv_sub_eq_eccFactorBSub hξ₀ hξ (continuousOn_pnF1AntiDeriv ha η)
    (continuousOn_pnF3 ha η) hB]
  exact pnB_sub_eccFactorBSub_eq_integral ha hξ₀ hξ η

/-- Asymptotic `O(ξ_ϕ^{4/3})` consistency between `pnB` and `eccFactorBSub` as `ξ_ϕ → 0⁺`. -/
theorem pnB_sub_eccFactorBSub_isBigO (η : ℝ) {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) :
    (fun ξϕ ↦ ((pnB η ξϕ - pnB η ξ₀) - eccFactorBSub (pnF1AntiDeriv η) (pnF3 η) ξ₀ ξϕ) /
      ξϕ ^ (-(19 / 9 : ℝ))) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (deriv_pnB_sub_A2_mul_F3_isBigO η)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhdsWithin_iff.mp hC
  let δ : ℝ := min (δ₀ / 2) (ξ₀ / 2)
  have hδ_le_ξ₀ : δ ≤ ξ₀ := (min_le_right _ _).trans (half_le_self hξ₀.le)
  let g : ℝ → ℝ := fun s ↦ pnBDeriv η s - eccFactorA2 (pnF1AntiDeriv η) s * pnF3 η s
  have hg_bound : ∀ s ∈ Ioc 0 δ, |g s| ≤ C * s ^ (-(16 / 9 : ℝ)) := fun s ⟨hs0, hsδ⟩ ↦ by
    have hcs := hδ₀ ⟨mem_ball_zero_iff.mpr (by
      rw [Real.norm_eq_abs, abs_of_pos hs0]
      exact hsδ.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀_pos))), hs0⟩
    simp only [Set.mem_ofPred_eq] at hcs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hs0 _),
      abs_of_pos (Real.rpow_pos_of_pos hs0 _)] at hcs
    have hp : s ^ (4 / 3 : ℝ) * s ^ (-(28 / 9 : ℝ)) = s ^ (-(16 / 9 : ℝ)) := by
      rw [← Real.rpow_add hs0]; congr 1; norm_num
    simpa [g, (hasDerivAt_pnB η hs0).deriv, mul_assoc, hp] using
      (div_le_iff₀ (Real.rpow_pos_of_pos hs0 (-(28 / 9 : ℝ)))).mp hcs
  have hg_cont {a b : ℝ} (ha : 0 < a) : ContinuousOn g (Icc a b) :=
    (continuousOn_pnBDeriv ha η).sub (continuousOn_eccFactorA2_pnF3 ha η)
  have hmain : (fun ξϕ : ℝ ↦ (|∫ s in ξ₀..δ, g s| + 9 / 7 * max C 0 * ξϕ ^ (-(7 / 9 : ℝ))) /
      ξϕ ^ (-(19 / 9 : ℝ))) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
    (((isBigO_rpow_le_rpow (by norm_num : (4 / 3 : ℝ) ≤ 19 / 9)).const_mul_left
      |∫ s in ξ₀..δ, g s|).add ((Asymptotics.isBigO_refl _ _).const_mul_left
      (9 / 7 * max C 0))).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦ by
      dsimp only; rw [add_div, mul_div_assoc, show ξϕ ^ (-(7 / 9 : ℝ)) / ξϕ ^ (-(19 / 9 : ℝ)) =
          ξϕ ^ (4 / 3 : ℝ) by rw [← Real.rpow_sub hξ]; congr 1; norm_num,
        div_eq_mul_inv |∫ s in ξ₀..δ, g s|, ← show ξϕ ^ (19 / 9 : ℝ) = (ξϕ ^ (-(19 / 9 : ℝ)))⁻¹
          by rw [← Real.rpow_neg hξ.le, neg_neg]]) EventuallyEq.rfl
  refine Asymptotics.IsBigO.trans ?_ hmain
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hδ₀_pos) (half_pos hξ₀))] with ξϕ ⟨hξ, hξδ⟩
  have hξ_le_ξ₀ : ξϕ ≤ ξ₀ := hξδ.le.trans hδ_le_ξ₀
  have hid := pnB_sub_eccFactorBSub_eq_integral hξ (right_mem_Icc.mpr hξ_le_ξ₀)
    (left_mem_Icc.mpr hξ_le_ξ₀) η
  change (pnB η ξϕ - pnB η ξ₀) - eccFactorBSub (pnF1AntiDeriv η) (pnF3 η) ξ₀ ξϕ =
    ∫ s in ξ₀..ξϕ, g s at hid
  have hadd : ∫ s in ξ₀..ξϕ, g s = (∫ s in ξ₀..δ, g s) + ∫ s in δ..ξϕ, g s :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont (hξ.trans_le hξδ.le)).intervalIntegrable_of_Icc hδ_le_ξ₀).symm
      ((hg_cont hξ).intervalIntegrable_of_Icc hξδ.le).symm).symm
  have htail_le : |∫ s in δ..ξϕ, g s| ≤ 9 / 7 * max C 0 * ξϕ ^ (-(7 / 9 : ℝ)) := by
    rw [intervalIntegral.integral_symm, abs_neg]
    have hpow_int : IntervalIntegrable (fun s : ℝ ↦ max C 0 * s ^ (-(16 / 9 : ℝ))) volume ξϕ δ :=
      (continuousOn_const.mul (continuousOn_rpow_Icc _ hξ)).intervalIntegrable_of_Icc hξδ.le
    have hmono := (intervalIntegral.abs_integral_le_integral_abs hξδ.le).trans
      (intervalIntegral.integral_mono_on hξδ.le ((hg_cont hξ).abs.intervalIntegrable_of_Icc
        hξδ.le) hpow_int fun s hs ↦ (hg_bound s ⟨hξ.trans_le hs.1, hs.2⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hξ.trans_le hs.1).le _)))
    have hftc_pow : ∫ s in ξϕ..δ, max C 0 * s ^ (-(16 / 9 : ℝ)) = max C 0 *
        (-(9 / 7 : ℝ) * δ ^ (-(7 / 9 : ℝ))) - max C 0 * (-(9 / 7 : ℝ) * ξϕ ^ (-(7 / 9 : ℝ))) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ max C 0 *
        (-(9 / 7 : ℝ) * s ^ (-(7 / 9 : ℝ)))) (fun s hs ↦ by
        convert ((hasDerivAt_rpow_pt (-(7 / 9 : ℝ)) (hξ.trans_le
          (uIcc_of_le hξδ.le ▸ hs).1).ne').const_mul (-(9 / 7 : ℝ))).const_mul (max C 0) using 1
        rw [show (-(7 / 9 : ℝ) - 1 : ℝ) = -(16 / 9 : ℝ) by norm_num]; ring) hpow_int
    linarith [hmono.trans_eq hftc_pow, (by positivity : 0 ≤ 9 / 7 * max C 0 * δ ^ (-(7 / 9 : ℝ)))]
  rw [hid, hadd, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos (Real.rpow_pos_of_pos hξ _), abs_of_nonneg (div_nonneg
      (add_nonneg (abs_nonneg _) (by positivity)) (Real.rpow_pos_of_pos hξ _).le)]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl htail_le))
    (Real.rpow_pos_of_pos hξ _).le

/-- 1.5PN product `pnA * pnB = pnAB` up to `O(ξ_ϕ^{4/3})`. -/
theorem pnA_mul_pnB_sub_pnAB_isBigO (η : ℝ) :
    (fun ξϕ ↦ (pnA η ξϕ * pnB η ξϕ - pnAB η ξϕ) / ξϕ ^ (-(19 / 6 : ℝ))) =O[𝓝[>] 0]
      fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := by
  let a₂ : ℝ := 197 * η / 72 - 2833 / 2016; let a₃ : ℝ := -(377 * Real.pi / 144)
  let b₂ : ℝ := 19 * (576485 * η + 64718) / 5443074; let b₃ : ℝ := -(1128011 * Real.pi / 478512)
  refine (((isBigO_pn15_tail a₂ a₃).mul (isBigO_pn15_tail b₂ b₃)).trans
    isBigO_rpow_two_thirds_mul_self).const_mul_left (-(3323 / 1824 : ℝ)) |>.congr'
    (Filter.Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [pnA_apply, pnB_apply, pnAB_apply, ← show ξϕ ^ (-(19 / 18 : ℝ)) *
    ξϕ ^ (-(19 / 9 : ℝ)) = ξϕ ^ (-(19 / 6 : ℝ)) by rw [← Real.rpow_add hξ]; congr 1; norm_num]
  field_simp [(Real.rpow_pos_of_pos hξ _).ne', (Real.rpow_pos_of_pos hξ _).ne']
  simp only [a₂, a₃, b₂, b₃]; ring

private lemma tendsto_pnFactor_div_rpow (f : ℝ → ℝ) (c₀ c₂ c₃ p : ℝ)
    (hf : ∀ ξϕ : ℝ, f ξϕ = c₀ * ξϕ ^ p * (1 + c₂ * ξϕ ^ (2 / 3 : ℝ) + c₃ * ξϕ)) :
    Tendsto (fun ξϕ ↦ f ξϕ / ξϕ ^ p) (𝓝[>] 0) (𝓝 c₀) := by
  have ht := (tendsto_pn15Poly 1 c₂ c₃).const_mul c₀; rw [mul_one] at ht
  refine ht.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦ ?_)
  dsimp only [pn15Poly]; rw [hf ξϕ, mul_assoc, mul_comm (ξϕ ^ p), ← mul_assoc,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hξ p).ne']

private lemma rpow_mul_pos_eventually {f : ℝ → ℝ} {p c₀ : ℝ} (hc₀ : 0 < c₀)
    (ht : Tendsto (fun ξϕ ↦ f ξϕ / ξϕ ^ p) (𝓝[>] 0) (𝓝 c₀)) : ∀ᶠ ξϕ in 𝓝[>] 0, 0 < f ξϕ := by
  filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds hc₀)] with ξϕ hξ hpos
  rw [← div_mul_cancel₀ (f ξϕ) (Real.rpow_pos_of_pos hξ p).ne']
  exact mul_pos hpos (Real.rpow_pos_of_pos hξ _)

/-- Leading-order asymptotic limit `pnA η ξϕ / ξϕ^{-19/18} → 1` as `ξ_ϕ → 0⁺`. -/
theorem tendsto_pnA_div_rpow (η : ℝ) :
    Tendsto (fun ξϕ ↦ pnA η ξϕ / ξϕ ^ (-(19 / 18 : ℝ))) (𝓝[>] 0) (𝓝 1) :=
  tendsto_pnFactor_div_rpow (pnA η) 1 (197 * η / 72 - 2833 / 2016) (-(377 * Real.pi / 144))
    (-(19 / 18 : ℝ)) fun ξϕ ↦ by rw [pnA_apply]; ring
/-- Eventual positivity of `pnA` as `ξ_ϕ → 0⁺`. -/
theorem pnA_pos_eventually (η : ℝ) : ∀ᶠ ξϕ in 𝓝[>] 0, 0 < pnA η ξϕ :=
  rpow_mul_pos_eventually one_pos (tendsto_pnA_div_rpow η)
/-- Eventual non-vanishing of `pnA` as `ξ_ϕ → 0⁺`. -/
theorem pnA_ne_zero_eventually (η : ℝ) : ∀ᶠ ξϕ in 𝓝[>] 0, pnA η ξϕ ≠ 0 :=
  (pnA_pos_eventually η).mono fun _ h ↦ h.ne'

/-- Leading-order asymptotic limit `pnA2 η ξϕ / ξϕ^{-19/9} → 1` as `ξ_ϕ → 0⁺`. -/
theorem tendsto_pnA2_div_rpow (η : ℝ) :
    Tendsto (fun ξϕ ↦ pnA2 η ξϕ / ξϕ ^ (-(19 / 9 : ℝ))) (𝓝[>] 0) (𝓝 1) :=
  tendsto_pnFactor_div_rpow (pnA2 η) 1 (197 * η / 36 - 2833 / 1008) (-(377 * Real.pi / 72))
    (-(19 / 9 : ℝ)) fun ξϕ ↦ by rw [pnA2_apply]; ring
/-- Eventual positivity of `pnA2` as `ξ_ϕ → 0⁺`. -/
theorem pnA2_pos_eventually (η : ℝ) : ∀ᶠ ξϕ in 𝓝[>] 0, 0 < pnA2 η ξϕ :=
  rpow_mul_pos_eventually one_pos (tendsto_pnA2_div_rpow η)
/-- Eventual non-vanishing of `pnA2` as `ξ_ϕ → 0⁺`. -/
theorem pnA2_ne_zero_eventually (η : ℝ) : ∀ᶠ ξϕ in 𝓝[>] 0, pnA2 η ξϕ ≠ 0 :=
  (pnA2_pos_eventually η).mono fun _ h ↦ h.ne'

/-- Leading-order asymptotic limit `pnB η ξϕ / ξϕ^{-19/9} → -3323/1824` as `ξ_ϕ → 0⁺`. -/
theorem tendsto_pnB_div_rpow (η : ℝ) :
    Tendsto (fun ξϕ ↦ pnB η ξϕ / ξϕ ^ (-(19 / 9 : ℝ))) (𝓝[>] 0) (𝓝 (-(3323 / 1824 : ℝ))) :=
  tendsto_pnFactor_div_rpow (pnB η) (-(3323 / 1824 : ℝ)) (19 * (576485 * η + 64718) / 5443074)
    (-(1128011 * Real.pi / 478512)) (-(19 / 9 : ℝ)) fun ξϕ ↦ by rw [pnB_apply]; ring
/-- Eventual negativity of `pnB` as `ξ_ϕ → 0⁺`. -/
theorem pnB_neg_eventually (η : ℝ) : ∀ᶠ ξϕ in 𝓝[>] 0, pnB η ξϕ < 0 := by
  have ht : Tendsto (fun ξϕ ↦ -pnB η ξϕ / ξϕ ^ (-(19 / 9 : ℝ))) (𝓝[>] 0)
      (𝓝 (3323 / 1824 : ℝ)) := by simpa [neg_div] using (tendsto_pnB_div_rpow η).neg
  exact (rpow_mul_pos_eventually (by norm_num : (0 : ℝ) < 3323 / 1824) ht).mono
    fun _ h ↦ neg_pos.mp h
/-- Eventual non-vanishing of `pnB` as `ξ_ϕ → 0⁺`. -/
theorem pnB_ne_zero_eventually (η : ℝ) : ∀ᶠ ξϕ in 𝓝[>] 0, pnB η ξϕ ≠ 0 :=
  (pnB_neg_eventually η).mono fun _ h ↦ h.ne

/-- Circular / 0PN ratio limit `pnB η ξϕ / pnA2 η ξϕ → -3323/1824` as `ξ_ϕ → 0⁺`. -/
theorem tendsto_pnB_div_pnA2 (η : ℝ) :
    Tendsto (fun ξϕ ↦ pnB η ξϕ / pnA2 η ξϕ) (𝓝[>] 0) (𝓝 (-(3323 / 1824 : ℝ))) := by
  have ht := (tendsto_pnB_div_rpow η).div (tendsto_pnA2_div_rpow η) (by norm_num)
  rw [div_one] at ht
  exact ht.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ξϕ hξ ↦
    div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hξ _).ne' _ _)

end Papers.arxiv_2305_03771

end
