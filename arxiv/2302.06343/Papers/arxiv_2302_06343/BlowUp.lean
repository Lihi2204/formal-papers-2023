module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Jelbart, Christian Kuehn, "A Formal
   Geometric Blow-up Method for Pattern Forming Systems", arXiv:2302.06343 (v1),
   https://arxiv.org/abs/2302.06343. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2302_06343.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Weighted Geometric Blow-up, Coordinate Charts, and Desingularized Pullbacks

Formalization of Section 4.1 (`\label{sub:geometric_blow_up}`, Step (I): Geometric blow-up) of
Samuel Jelbart and Christian Kuehn, *A Formal Geometric Blow-up Method for Pattern Forming Systems*
(`arXiv:2302.06343v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_06343.unitCirclePoint`, `blowUpMap`, `chartK1Map`, `chartK2Map`,
  `chartK3Map`: weighted blow-up map `Φ : ℝ × 𝒳 × S¹ → 𝒳 × ℝ × ℝ` on the Euclidean unit circle
  `S¹ ⊂ ℝ²` and directional coordinate charts `K₁`, `K₂`, `K₃`.
- `Papers.arxiv_2302_06343.kappa12`, `kappa21`, `kappa23`, `kappa32`: chart transition maps and
  mutual-inverse / chart-compatibility theorems.
- `Papers.arxiv_2302_06343.r1Sol`, `eps1Sol`, `mu2Sol`, `r3Sol`, `eps3Sol`: explicit ODE
  solutions in charts `K₁`, `K₂`, `K₃` together with `HasDerivAt` and Picard--Lindelöf uniqueness.
- `Papers.arxiv_2302_06343.hasDerivAt_blownUpPDE`, `hasDerivAt_chartK1_eqns`,
  `hasDerivAt_chartK2_eqns`, `hasDerivAt_chartK3_eqns`: blown-up PDE pullback and chart equations.
- `Papers.arxiv_2302_06343.chartK1DriftCoeff`, `chartK2DriftCoeff`, `chartK3DriftCoeff`:
  chart expressions for the linear drift term `μ̄(t̄) - r(t̄)⁻¹ ∂_{t̄} r(t̄)`.

## Source correspondence

- `\eqref{eq:general_blow-up}`--`\eqref{eq:general_desingularization}`, Remark 4.3
  (`arXiv_version.tex` L993--1032): `blowUpMap`, `blowUpMap_static_slice` (evaluating at
  `(μ̄, ε̄) = (1, 0) ∈ S¹`, written in reversed pair order `(ε̄, μ̄) = (0, 1)` on L1031).
- `\eqref{eq:psi_eqn}` (L1050--1053): `hasDerivAt_blownUpPDE`.
- `\eqref{eq:coordinates}`--`\eqref{eq:K3_eqns}` (L1074--1110): `chartK1Map`--`chartK3Map`,
  `hasDerivAt_chartK1_eqns`--`hasDerivAt_chartK3_eqns`.
- `\eqref{eq:kappa_ij}` (L1118--1123): `kappa12`, `kappa21`, `kappa23`, `kappa32`,
  `chartK1Map_comp_kappa12`, `chartK2Map_comp_kappa23`, `kappa21_kappa12`--`kappa23_kappa32`.
- `\eqref{eq:ode_solutions}` (L1126--1134): `r1Sol`, `eps1Sol`, `mu2Sol`, `r3Sol`, `eps3Sol`,
  `r1Sol_eps1Sol_unique`, `mu2Sol_unique`, `r3Sol_eps3Sol_unique`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_06343

open Filter Metric Set Topology

section GeometricBlowUp

variable {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]

/-- Point `(μ̄, ε̄)` on the Euclidean plane `ℝ²` (`TauCeti.CoordinateSpace 2`). -/
noncomputable def planePair (μbar εbar : ℝ) : TauCeti.CoordinateSpace 2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ![μbar, εbar]

@[simp] theorem planePair_zero (μbar εbar : ℝ) : planePair μbar εbar 0 = μbar := rfl

@[simp] theorem planePair_one (μbar εbar : ℝ) : planePair μbar εbar 1 = εbar := rfl

/-- Membership on the Euclidean unit circle `S¹ = Metric.sphere (0 : CoordinateSpace 2) 1` is
equivalent to `μ̄^2 + ε̄^2 = 1`. -/
theorem mem_unitCircle_iff (v : TauCeti.CoordinateSpace 2) :
    v ∈ Metric.sphere (0 : TauCeti.CoordinateSpace 2) 1 ↔ (v 0) ^ 2 + (v 1) ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hnorm : ‖v‖ = 1 ↔ ‖v‖ ^ 2 = 1 :=
    ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg v]⟩
  rw [hnorm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Constructs a point `(μ̄, ε̄)` on the Euclidean unit circle `S¹ ⊂ ℝ²` from `μ̄^2 + ε̄^2 = 1`. -/
noncomputable def unitCirclePoint (μbar εbar : ℝ) (h : μbar ^ 2 + εbar ^ 2 = 1) :
    Metric.sphere (0 : TauCeti.CoordinateSpace 2) 1 :=
  ⟨planePair μbar εbar, (mem_unitCircle_iff _).mpr h⟩

@[simp] theorem unitCirclePoint_mu (μbar εbar : ℝ) (h : μbar ^ 2 + εbar ^ 2 = 1) :
    (unitCirclePoint μbar εbar h).1 0 = μbar := rfl

@[simp] theorem unitCirclePoint_eps (μbar εbar : ℝ) (h : μbar ^ 2 + εbar ^ 2 = 1) :
    (unitCirclePoint μbar εbar h).1 1 = εbar := rfl

/-- Weighted geometric blow-up map `Φ(r, ψ, (μ̄, ε̄)) = (r • ψ, r^2 μ̄, r^{2+β} ε̄)` on the
Euclidean unit circle `S¹ ⊂ ℝ²`. -/
def blowUpMap (β : ℕ) (p : ℝ × 𝒳 × Metric.sphere (0 : TauCeti.CoordinateSpace 2) 1) :
    𝒳 × ℝ × ℝ :=
  (p.1 • p.2.1, p.1 ^ 2 * p.2.2.1 0, p.1 ^ (2 + β) * p.2.2.1 1)

@[simp] theorem blowUpMap_apply (β : ℕ) (r : ℝ) (ψ : 𝒳)
    (s : Metric.sphere (0 : TauCeti.CoordinateSpace 2) 1) :
    blowUpMap β (r, ψ, s) = (r • ψ, r ^ 2 * s.1 0, r ^ (2 + β) * s.1 1) := rfl

/-- The blow-up map collapses the cylinder `r = 0` to `(0, 0, 0)`. -/
theorem blowUpMap_zero (β : ℕ) (ψ : 𝒳)
    (s : Metric.sphere (0 : TauCeti.CoordinateSpace 2) 1) :
    blowUpMap β (0, ψ, s) = (0, 0, 0) := by
  simp

/-- Restriction of `blowUpMap` to `(μ̄, ε̄) = (1, 0) ∈ S¹` with `r = δ` recovers the static scaling
`(u, μ, ε) = (δ • ψ, δ^2, 0)`. -/
theorem blowUpMap_static_slice (β : ℕ) (δ : ℝ) (ψ : 𝒳) :
    blowUpMap β (δ, ψ, unitCirclePoint 1 0 (by norm_num)) = (δ • ψ, δ ^ 2, 0) := by
  simp

/-- Entry chart `K₁ : μ̄ = -1`, mapping `(r₁, ψ₁, ε₁) ↦ (r₁ • ψ₁, -r₁^2, r₁^{2+β} ε₁)`. -/
def chartK1Map (β : ℕ) (p : ℝ × 𝒳 × ℝ) : 𝒳 × ℝ × ℝ :=
  (p.1 • p.2.1, -p.1 ^ 2, p.1 ^ (2 + β) * p.2.2)

/-- Rescaling chart `K₂ : ε̄ = 1`, mapping `(r₂, ψ₂, μ₂) ↦ (r₂ • ψ₂, r₂^2 μ₂, r₂^{2+β})`. -/
def chartK2Map (β : ℕ) (p : ℝ × 𝒳 × ℝ) : 𝒳 × ℝ × ℝ :=
  (p.1 • p.2.1, p.1 ^ 2 * p.2.2, p.1 ^ (2 + β))

/-- Exit chart `K₃ : μ̄ = 1`, mapping `(r₃, ψ₃, ε₃) ↦ (r₃ • ψ₃, r₃^2, r₃^{2+β} ε₃)`. -/
def chartK3Map (β : ℕ) (p : ℝ × 𝒳 × ℝ) : 𝒳 × ℝ × ℝ :=
  (p.1 • p.2.1, p.1 ^ 2, p.1 ^ (2 + β) * p.2.2)

@[simp] theorem chartK1Map_apply (β : ℕ) (r₁ : ℝ) (ψ₁ : 𝒳) (ε₁ : ℝ) :
    chartK1Map β (r₁, ψ₁, ε₁) = (r₁ • ψ₁, -r₁ ^ 2, r₁ ^ (2 + β) * ε₁) := rfl

@[simp] theorem chartK2Map_apply (β : ℕ) (r₂ : ℝ) (ψ₂ : 𝒳) (μ₂ : ℝ) :
    chartK2Map β (r₂, ψ₂, μ₂) = (r₂ • ψ₂, r₂ ^ 2 * μ₂, r₂ ^ (2 + β)) := rfl

@[simp] theorem chartK3Map_apply (β : ℕ) (r₃ : ℝ) (ψ₃ : 𝒳) (ε₃ : ℝ) :
    chartK3Map β (r₃, ψ₃, ε₃) = (r₃ • ψ₃, r₃ ^ 2, r₃ ^ (2 + β) * ε₃) := rfl

/-- Directional projection from the hemisphere `μ̄ < 0` on `S¹` into chart `K₁` intertwines
`blowUpMap` and `chartK1Map`. -/
theorem blowUpMap_eq_chartK1Map (β : ℕ) (r : ℝ) (ψ : 𝒳)
    (s : Metric.sphere (0 : TauCeti.CoordinateSpace 2) 1) (hμ : s.1 0 < 0) :
    blowUpMap β (r, ψ, s) =
      chartK1Map β (r * Real.sqrt (-s.1 0), (Real.sqrt (-s.1 0))⁻¹ • ψ,
        s.1 1 / (Real.sqrt (-s.1 0)) ^ (2 + β)) := by
  have hneg : 0 < -s.1 0 := neg_pos.mpr hμ
  have hsqrt : Real.sqrt (-s.1 0) ≠ 0 := (Real.sqrt_pos.mpr hneg).ne'
  simp only [blowUpMap_apply, chartK1Map_apply, smul_smul, mul_pow]
  ext <;> dsimp only
  · rw [mul_assoc, mul_inv_cancel₀ hsqrt, mul_one]
  · rw [Real.sq_sqrt hneg.le]; ring
  · rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero (2 + β) hsqrt)]

/-- Directional projection from the upper semicircle `ε̄ > 0` on `S¹` into chart `K₂` intertwines
`blowUpMap` and `chartK2Map`. -/
theorem blowUpMap_eq_chartK2Map (β : ℕ) (r : ℝ) (ψ : 𝒳)
    (s : Metric.sphere (0 : TauCeti.CoordinateSpace 2) 1) (hε : 0 < s.1 1) :
    blowUpMap β (r, ψ, s) =
      chartK2Map β (r * (s.1 1) ^ ((1 : ℝ) / (2 + β)),
        (s.1 1) ^ (-((1 : ℝ) / (2 + β))) • ψ,
        s.1 0 * (s.1 1) ^ (-((2 : ℝ) / (2 + β)))) := by
  have hβ : (2 + β : ℝ) ≠ 0 := by positivity
  have hr1 : ((s.1 1) ^ ((1 : ℝ) / (2 + β))) ^ (2 + β) = s.1 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, show (1 : ℝ) / (2 + β) * ↑(2 + β) = 1 by
      push_cast; field_simp, Real.rpow_one]
  have hr2 : ((s.1 1) ^ ((1 : ℝ) / (2 + β))) ^ 2 * (s.1 1) ^ (-((2 : ℝ) / (2 + β))) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
    convert Real.rpow_zero (s.1 1); push_cast; ring
  have hr0 : (s.1 1) ^ ((1 : ℝ) / (2 + β)) * (s.1 1) ^ (-((1 : ℝ) / (2 + β))) = 1 := by
    rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
  simp only [blowUpMap_apply, chartK2Map_apply, smul_smul, mul_pow]
  ext <;> dsimp only
  · rw [mul_assoc, hr0, mul_one]
  · rw [show r ^ 2 * ((s.1 1) ^ ((1 : ℝ) / (2 + β))) ^ 2 *
        (s.1 0 * (s.1 1) ^ (-((2 : ℝ) / (2 + β)))) =
        r ^ 2 * s.1 0 * (((s.1 1) ^ ((1 : ℝ) / (2 + β))) ^ 2 *
          (s.1 1) ^ (-((2 : ℝ) / (2 + β)))) by ring, hr2, mul_one]
  · rw [hr1]

/-- Directional projection from the hemisphere `μ̄ > 0` on `S¹` into chart `K₃` intertwines
`blowUpMap` and `chartK3Map`. -/
theorem blowUpMap_eq_chartK3Map (β : ℕ) (r : ℝ) (ψ : 𝒳)
    (s : Metric.sphere (0 : TauCeti.CoordinateSpace 2) 1) (hμ : 0 < s.1 0) :
    blowUpMap β (r, ψ, s) =
      chartK3Map β (r * Real.sqrt (s.1 0), (Real.sqrt (s.1 0))⁻¹ • ψ,
        s.1 1 / (Real.sqrt (s.1 0)) ^ (2 + β)) := by
  have hsqrt : Real.sqrt (s.1 0) ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  simp only [blowUpMap_apply, chartK3Map_apply, smul_smul, mul_pow]
  ext <;> dsimp only
  · rw [mul_assoc, mul_inv_cancel₀ hsqrt, mul_one]
  · rw [Real.sq_sqrt hμ.le]
  · rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero (2 + β) hsqrt)]

/-- Transition map `κ₁₂` from chart `K₂` (`μ₂ < 0`) to chart `K₁` (`ε₁ > 0`). -/
noncomputable def kappa12 (β : ℕ) (p : ℝ × 𝒳 × ℝ) : ℝ × 𝒳 × ℝ :=
  (p.1 * Real.sqrt (-p.2.2), (Real.sqrt (-p.2.2))⁻¹ • p.2.1, (-p.2.2) ^ (-((2 + β : ℝ) / 2)))

/-- Inverse transition map `κ₂₁` from chart `K₁` (`ε₁ > 0`) to chart `K₂` (`μ₂ < 0`). -/
noncomputable def kappa21 (β : ℕ) (p : ℝ × 𝒳 × ℝ) : ℝ × 𝒳 × ℝ :=
  (p.1 * p.2.2 ^ ((1 : ℝ) / (2 + β)), p.2.2 ^ (-((1 : ℝ) / (2 + β))) • p.2.1,
    -(p.2.2 ^ (-((2 : ℝ) / (2 + β)))))

/-- Transition map `κ₂₃` from chart `K₃` (`ε₃ > 0`) to chart `K₂` (`μ₂ > 0`). -/
noncomputable def kappa23 (β : ℕ) (p : ℝ × 𝒳 × ℝ) : ℝ × 𝒳 × ℝ :=
  (p.1 * p.2.2 ^ ((1 : ℝ) / (2 + β)), p.2.2 ^ (-((1 : ℝ) / (2 + β))) • p.2.1,
    p.2.2 ^ (-((2 : ℝ) / (2 + β))))

/-- Inverse transition map `κ₃₂` from chart `K₂` (`μ₂ > 0`) to chart `K₃` (`ε₃ > 0`). -/
noncomputable def kappa32 (β : ℕ) (p : ℝ × 𝒳 × ℝ) : ℝ × 𝒳 × ℝ :=
  (p.1 * Real.sqrt p.2.2, (Real.sqrt p.2.2)⁻¹ • p.2.1, p.2.2 ^ (-((2 + β : ℝ) / 2)))

@[simp] theorem kappa12_apply (β : ℕ) (r₂ : ℝ) (ψ₂ : 𝒳) (μ₂ : ℝ) :
    kappa12 β (r₂, ψ₂, μ₂) =
      (r₂ * Real.sqrt (-μ₂), (Real.sqrt (-μ₂))⁻¹ • ψ₂, (-μ₂) ^ (-((2 + β : ℝ) / 2))) := rfl

@[simp] theorem kappa21_apply (β : ℕ) (r₁ : ℝ) (ψ₁ : 𝒳) (ε₁ : ℝ) :
    kappa21 β (r₁, ψ₁, ε₁) =
      (r₁ * ε₁ ^ ((1 : ℝ) / (2 + β)), ε₁ ^ (-((1 : ℝ) / (2 + β))) • ψ₁,
        -(ε₁ ^ (-((2 : ℝ) / (2 + β))))) := rfl

@[simp] theorem kappa23_apply (β : ℕ) (r₃ : ℝ) (ψ₃ : 𝒳) (ε₃ : ℝ) :
    kappa23 β (r₃, ψ₃, ε₃) =
      (r₃ * ε₃ ^ ((1 : ℝ) / (2 + β)), ε₃ ^ (-((1 : ℝ) / (2 + β))) • ψ₃,
        ε₃ ^ (-((2 : ℝ) / (2 + β)))) := rfl

@[simp] theorem kappa32_apply (β : ℕ) (r₂ : ℝ) (ψ₂ : 𝒳) (μ₂ : ℝ) :
    kappa32 β (r₂, ψ₂, μ₂) =
      (r₂ * Real.sqrt μ₂, (Real.sqrt μ₂)⁻¹ • ψ₂, μ₂ ^ (-((2 + β : ℝ) / 2))) := rfl

private lemma rpow_add0 {a p q : ℝ} (ha : 0 < a) (h : p + q = 0) : a ^ p * a ^ q = 1 := by
  rw [← Real.rpow_add ha, h, Real.rpow_zero]

private lemma rpow_mul1 {a p q : ℝ} (ha : 0 < a) (h : p * q = 1) : (a ^ p) ^ q = a := by
  rw [← Real.rpow_mul ha.le, h, Real.rpow_one]

private lemma rpow_chart_identities (β : ℕ) {a : ℝ} (ha : 0 < a) :
    (Real.sqrt a ^ (2 + β) * a ^ (-((2 + β : ℝ) / 2)) = 1) ∧
    ((a ^ ((1 : ℝ) / (2 + β))) ^ (2 + β) = a) ∧
    ((a ^ ((1 : ℝ) / (2 + β))) ^ 2 * a ^ (-((2 : ℝ) / (2 + β))) = 1) ∧
    ((a ^ (-((2 + β : ℝ) / 2))) ^ ((1 : ℝ) / (2 + β)) = (Real.sqrt a)⁻¹) ∧
    ((a ^ (-((2 + β : ℝ) / 2))) ^ (-((1 : ℝ) / (2 + β))) = Real.sqrt a) ∧
    ((a ^ (-((2 + β : ℝ) / 2))) ^ (-((2 : ℝ) / (2 + β))) = a) ∧
    (Real.sqrt (a ^ (-((2 : ℝ) / (2 + β)))) = a ^ (-((1 : ℝ) / (2 + β)))) ∧
    ((a ^ (-((2 : ℝ) / (2 + β)))) ^ (-((2 + β : ℝ) / 2)) = a) := by
  have hβ : (2 + β : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast (Real.sqrt a), Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le]
    exact rpow_add0 ha (by push_cast; ring)
  · rw [← Real.rpow_natCast (a ^ _)]; exact rpow_mul1 ha (by push_cast; field_simp)
  · rw [← Real.rpow_natCast (a ^ _), ← Real.rpow_mul ha.le]
    exact rpow_add0 ha (by push_cast; field_simp; ring)
  · rw [← Real.rpow_mul ha.le, Real.sqrt_eq_rpow, ← Real.rpow_neg ha.le]; congr 1; field_simp
  · rw [← Real.rpow_mul ha.le, Real.sqrt_eq_rpow]; congr 1; field_simp
  · exact rpow_mul1 ha (by field_simp)
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le]; congr 1; ring
  · exact rpow_mul1 ha (by field_simp)

/-- Compatibility `chartK1Map ∘ κ₁₂ = chartK2Map` on `{μ₂ < 0}`. -/
theorem chartK1Map_comp_kappa12 (β : ℕ) {r₂ : ℝ} {ψ₂ : 𝒳} {μ₂ : ℝ} (hμ : μ₂ < 0) :
    chartK1Map β (kappa12 β (r₂, ψ₂, μ₂)) = chartK2Map β (r₂, ψ₂, μ₂) := by
  have hneg : 0 < -μ₂ := neg_pos.mpr hμ
  obtain ⟨h0, _⟩ := rpow_chart_identities β hneg
  simp only [chartK1Map_apply, chartK2Map_apply, kappa12, smul_smul, mul_pow]
  ext <;> dsimp only <;> [rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hneg).ne', mul_one];
    (rw [Real.sq_sqrt hneg.le]; ring); rw [mul_assoc, h0, mul_one]]

/-- Compatibility `chartK2Map ∘ κ₂₃ = chartK3Map` on `{ε₃ > 0}`. -/
theorem chartK2Map_comp_kappa23 (β : ℕ) {r₃ : ℝ} {ψ₃ : 𝒳} {ε₃ : ℝ} (hε : 0 < ε₃) :
    chartK2Map β (kappa23 β (r₃, ψ₃, ε₃)) = chartK3Map β (r₃, ψ₃, ε₃) := by
  obtain ⟨_, h1, h2, _⟩ := rpow_chart_identities β hε
  simp only [chartK2Map_apply, chartK3Map_apply, kappa23, smul_smul, mul_pow]
  ext <;> dsimp only <;> [rw [mul_assoc, rpow_add0 hε (add_neg_cancel _), mul_one];
    rw [mul_assoc, h2, mul_one]; rw [h1]]

/-- Mutual inverse `κ₂₁ (κ₁₂ p) = p` on `{μ₂ < 0}`. -/
theorem kappa21_kappa12 (β : ℕ) {r₂ : ℝ} {ψ₂ : 𝒳} {μ₂ : ℝ} (hμ : μ₂ < 0) :
    kappa21 β (kappa12 β (r₂, ψ₂, μ₂)) = (r₂, ψ₂, μ₂) := by
  have hneg : 0 < -μ₂ := neg_pos.mpr hμ
  obtain ⟨_, _, _, h3, h4, h5, _⟩ := rpow_chart_identities β hneg
  simp only [kappa12, kappa21, smul_smul]
  ext <;> dsimp only <;>
    [rw [h3, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hneg).ne', mul_one];
     rw [h4, mul_inv_cancel₀ (Real.sqrt_pos.mpr hneg).ne', one_smul];
     rw [h5, neg_neg]]

/-- Mutual inverse `κ₁₂ (κ₂₁ p) = p` on `{ε₁ > 0}`. -/
theorem kappa12_kappa21 (β : ℕ) {r₁ : ℝ} {ψ₁ : 𝒳} {ε₁ : ℝ} (hε : 0 < ε₁) :
    kappa12 β (kappa21 β (r₁, ψ₁, ε₁)) = (r₁, ψ₁, ε₁) := by
  obtain ⟨_, _, _, _, _, _, h6, h7⟩ := rpow_chart_identities β hε
  simp only [kappa12, kappa21, neg_neg, h6, smul_smul]
  ext <;> dsimp only <;>
    [rw [mul_assoc, rpow_add0 hε (add_neg_cancel _), mul_one];
     rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hε _).ne', one_smul];
     exact h7]

/-- Mutual inverse `κ₃₂ (κ₂₃ p) = p` on `{ε₃ > 0}`. -/
theorem kappa32_kappa23 (β : ℕ) {r₃ : ℝ} {ψ₃ : 𝒳} {ε₃ : ℝ} (hε : 0 < ε₃) :
    kappa32 β (kappa23 β (r₃, ψ₃, ε₃)) = (r₃, ψ₃, ε₃) := by
  obtain ⟨_, _, _, _, _, _, h6, h7⟩ := rpow_chart_identities β hε
  simp only [kappa32, kappa23, h6, smul_smul]
  ext <;> dsimp only <;>
    [rw [mul_assoc, rpow_add0 hε (add_neg_cancel _), mul_one];
     rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hε _).ne', one_smul];
     exact h7]

/-- Mutual inverse `κ₂₃ (κ₃₂ p) = p` on `{μ₂ > 0}`. -/
theorem kappa23_kappa32 (β : ℕ) {r₂ : ℝ} {ψ₂ : 𝒳} {μ₂ : ℝ} (hμ : 0 < μ₂) :
    kappa23 β (kappa32 β (r₂, ψ₂, μ₂)) = (r₂, ψ₂, μ₂) := by
  obtain ⟨_, _, _, h3, h4, h5, _⟩ := rpow_chart_identities β hμ
  simp only [kappa23, kappa32, smul_smul]
  ext <;> dsimp only <;>
    [rw [h3, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hμ).ne', mul_one];
     rw [h4, mul_inv_cancel₀ (Real.sqrt_pos.mpr hμ).ne', one_smul];
     exact h5]

/-- Explicit ODE solution `r₁(t₁)` in chart `K₁`. -/
noncomputable def r1Sol (β : ℕ) (r₀ ε₀ t : ℝ) : ℝ :=
  r₀ / (2 : ℝ) ^ ((1 : ℝ) / (2 + β)) * (2 - (2 + β : ℝ) * ε₀ * t) ^ ((1 : ℝ) / (2 + β))

/-- Explicit ODE solution `ε₁(t₁)` in chart `K₁`. -/
noncomputable def eps1Sol (β : ℕ) (ε₀ t : ℝ) : ℝ :=
  2 * ε₀ / (2 - (2 + β : ℝ) * ε₀ * t)

/-- Explicit ODE solution `μ₂(t₂)` in chart `K₂`. -/
def mu2Sol (μ₀ t : ℝ) : ℝ := μ₀ + t

/-- Explicit ODE solution `r₃(t₃)` in chart `K₃`. -/
noncomputable def r3Sol (β : ℕ) (r₀ ε₀ t : ℝ) : ℝ :=
  r₀ / (2 : ℝ) ^ ((1 : ℝ) / (2 + β)) * (2 + (2 + β : ℝ) * ε₀ * t) ^ ((1 : ℝ) / (2 + β))

/-- Explicit ODE solution `ε₃(t₃)` in chart `K₃`. -/
noncomputable def eps3Sol (β : ℕ) (ε₀ t : ℝ) : ℝ :=
  2 * ε₀ / (2 + (2 + β : ℝ) * ε₀ * t)

theorem r1Sol_def (β : ℕ) (r₀ ε₀ t : ℝ) :
    r1Sol β r₀ ε₀ t =
      r₀ / (2 : ℝ) ^ ((1 : ℝ) / (2 + β)) * (2 - (2 + β : ℝ) * ε₀ * t) ^ ((1 : ℝ) / (2 + β)) := rfl

theorem eps1Sol_def (β : ℕ) (ε₀ t : ℝ) :
    eps1Sol β ε₀ t = 2 * ε₀ / (2 - (2 + β : ℝ) * ε₀ * t) := rfl

theorem mu2Sol_def (μ₀ t : ℝ) : mu2Sol μ₀ t = μ₀ + t := rfl

theorem r3Sol_def (β : ℕ) (r₀ ε₀ t : ℝ) :
    r3Sol β r₀ ε₀ t =
      r₀ / (2 : ℝ) ^ ((1 : ℝ) / (2 + β)) * (2 + (2 + β : ℝ) * ε₀ * t) ^ ((1 : ℝ) / (2 + β)) := rfl

theorem eps3Sol_def (β : ℕ) (ε₀ t : ℝ) :
    eps3Sol β ε₀ t = 2 * ε₀ / (2 + (2 + β : ℝ) * ε₀ * t) := rfl

@[simp] theorem r1Sol_zero (β : ℕ) (r₀ ε₀ : ℝ) : r1Sol β r₀ ε₀ 0 = r₀ := by
  simp only [r1Sol, mul_zero, sub_zero]; exact div_mul_cancel₀ _ (by positivity)

@[simp] theorem eps1Sol_zero (β : ℕ) (ε₀ : ℝ) : eps1Sol β ε₀ 0 = ε₀ := by simp [eps1Sol]

@[simp] theorem mu2Sol_zero (μ₀ : ℝ) : mu2Sol μ₀ 0 = μ₀ := add_zero μ₀

@[simp] theorem r3Sol_zero (β : ℕ) (r₀ ε₀ : ℝ) : r3Sol β r₀ ε₀ 0 = r₀ := by
  simp only [r3Sol, mul_zero, add_zero]; exact div_mul_cancel₀ _ (by positivity)

@[simp] theorem eps3Sol_zero (β : ℕ) (ε₀ : ℝ) : eps3Sol β ε₀ 0 = ε₀ := by simp [eps3Sol]

private lemma hasDerivAt_epsSol_aux (β : ℕ) (s ε₀ t : ℝ)
    (hpos : 0 < 2 + s * (2 + β : ℝ) * ε₀ * t) :
    HasDerivAt (fun τ ↦ 2 * ε₀ / (2 + s * (2 + β : ℝ) * ε₀ * τ))
      (-s * ((2 + β : ℝ) / 2) * (2 * ε₀ / (2 + s * (2 + β : ℝ) * ε₀ * t)) ^ 2) t :=
  ((hasDerivAt_const t (2 * ε₀)).fun_div (by simpa [mul_assoc] using
    ((hasDerivAt_id t).const_mul (s * (2 + β : ℝ) * ε₀)).const_add 2) hpos.ne').congr_deriv
    (by field_simp [hpos.ne']; ring)

private lemma hasDerivAt_rSol_aux (β : ℕ) (s r₀ ε₀ t : ℝ)
    (hpos : 0 < 2 + s * (2 + β : ℝ) * ε₀ * t) :
    HasDerivAt (fun τ ↦ r₀ / (2 : ℝ) ^ ((1 : ℝ) / (2 + β)) *
        (2 + s * (2 + β : ℝ) * ε₀ * τ) ^ ((1 : ℝ) / (2 + β)))
      (s * (1 / 2 : ℝ) * (r₀ / (2 : ℝ) ^ ((1 : ℝ) / (2 + β)) *
        (2 + s * (2 + β : ℝ) * ε₀ * t) ^ ((1 : ℝ) / (2 + β))) *
        (2 * ε₀ / (2 + s * (2 + β : ℝ) * ε₀ * t))) t := by
  have hu : HasDerivAt (fun τ ↦ 2 + s * (2 + β : ℝ) * ε₀ * τ) (s * (2 + β : ℝ) * ε₀) t := by
    simpa [mul_assoc] using ((hasDerivAt_id t).const_mul (s * (2 + β : ℝ) * ε₀)).const_add 2
  exact ((hu.rpow_const (p := (1 : ℝ) / (2 + β)) (Or.inl hpos.ne')).const_mul
    (r₀ / (2 : ℝ) ^ ((1 : ℝ) / (2 + β)))).congr_deriv (by
      have hβ : (2 + β : ℝ) ≠ 0 := by positivity
      rw [show (1 : ℝ) / (2 + β) - 1 = (1 : ℝ) / (2 + β) + (-1) from sub_eq_add_neg _ _,
        Real.rpow_add hpos, Real.rpow_neg_one]
      field_simp [hpos.ne', hβ])

/-- `eps1Sol` satisfies `ε̇₁ = ((2 + β)/2) ε₁^2` on `0 < 2 - (2 + β) ε₀ t`. -/
theorem hasDerivAt_eps1Sol (β : ℕ) (ε₀ t : ℝ) (hpos : 0 < 2 - (2 + β : ℝ) * ε₀ * t) :
    HasDerivAt (eps1Sol β ε₀) (((2 + β : ℝ) / 2) * (eps1Sol β ε₀ t) ^ 2) t := by
  rw [show eps1Sol β ε₀ = fun τ ↦ 2 * ε₀ / (2 + (-1) * (2 + β : ℝ) * ε₀ * τ) from by
    ext τ; simp only [eps1Sol]; ring_nf]
  exact (hasDerivAt_epsSol_aux β (-1) ε₀ t (by linarith)).congr_deriv (by ring)

/-- `r1Sol` satisfies `ṙ₁ = -(1/2) r₁ ε₁` on `0 < 2 - (2 + β) ε₀ t`. -/
theorem hasDerivAt_r1Sol (β : ℕ) (r₀ ε₀ t : ℝ) (hpos : 0 < 2 - (2 + β : ℝ) * ε₀ * t) :
    HasDerivAt (r1Sol β r₀ ε₀) (-(1 / 2 : ℝ) * r1Sol β r₀ ε₀ t * eps1Sol β ε₀ t) t := by
  rw [show r1Sol β r₀ ε₀ = fun τ ↦ r₀ / (2 : ℝ) ^ ((1 : ℝ) / (2 + β)) *
    (2 + (-1) * (2 + β : ℝ) * ε₀ * τ) ^ ((1 : ℝ) / (2 + β)) from by
      ext τ; simp only [r1Sol]; congr 2; ring]
  exact (hasDerivAt_rSol_aux β (-1) r₀ ε₀ t (by linarith)).congr_deriv
    (by simp only [eps1Sol]; congr 2 <;> [congr 2; skip] <;> ring)

/-- `mu2Sol` satisfies `μ̇₂ = 1`. -/
theorem hasDerivAt_mu2Sol (μ₀ t : ℝ) : HasDerivAt (mu2Sol μ₀) 1 t :=
  (hasDerivAt_id t).const_add μ₀

/-- `eps3Sol` satisfies `ε̇₃ = -((2 + β)/2) ε₃^2` on `0 < 2 + (2 + β) ε₀ t`. -/
theorem hasDerivAt_eps3Sol (β : ℕ) (ε₀ t : ℝ) (hpos : 0 < 2 + (2 + β : ℝ) * ε₀ * t) :
    HasDerivAt (eps3Sol β ε₀) (-((2 + β : ℝ) / 2) * (eps3Sol β ε₀ t) ^ 2) t := by
  rw [show eps3Sol β ε₀ = fun τ ↦ 2 * ε₀ / (2 + 1 * (2 + β : ℝ) * ε₀ * τ) from by
    ext τ; simp only [eps3Sol]; ring_nf]
  exact (hasDerivAt_epsSol_aux β 1 ε₀ t (by linarith)).congr_deriv (by ring)

/-- `r3Sol` satisfies `ṙ₃ = (1/2) r₃ ε₃` on `0 < 2 + (2 + β) ε₀ t`. -/
theorem hasDerivAt_r3Sol (β : ℕ) (r₀ ε₀ t : ℝ) (hpos : 0 < 2 + (2 + β : ℝ) * ε₀ * t) :
    HasDerivAt (r3Sol β r₀ ε₀) ((1 / 2 : ℝ) * r3Sol β r₀ ε₀ t * eps3Sol β ε₀ t) t := by
  rw [show r3Sol β r₀ ε₀ = fun τ ↦ r₀ / (2 : ℝ) ^ ((1 : ℝ) / (2 + β)) *
    (2 + 1 * (2 + β : ℝ) * ε₀ * τ) ^ ((1 : ℝ) / (2 + β)) from by
      ext τ; simp only [r3Sol]; congr 2; ring]
  exact (hasDerivAt_rSol_aux β 1 r₀ ε₀ t (by linarith)).congr_deriv
    (by simp only [eps3Sol]; congr 2 <;> [congr 2; skip] <;> ring)

private lemma quad_ode_unique_nonneg (c : ℝ) {t : ℝ} (ht : 0 ≤ t) {f g : ℝ → ℝ} (hf0 : f 0 = g 0)
    (hf : ∀ s ∈ Icc 0 t, HasDerivAt f (c * (f s) ^ 2) s)
    (hg : ∀ s ∈ Icc 0 t, HasDerivAt g (c * (g s) ^ 2) s) : f t = g t := by
  have hfc : ContinuousOn f (Icc 0 t) := fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 t) := fun s hs ↦ (hg s hs).continuousAt.continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  let M := max (max M₁ M₂) 0
  have hlip : LipschitzOnWith ⟨|c| * (2 * M), by positivity⟩ (fun y : ℝ ↦ c * y ^ 2)
      (closedBall (0 : ℝ) M) := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    have hxy : |x + y| ≤ M + M := (abs_add_le x y).trans (add_le_add
      (by simpa [mem_closedBall, dist_zero_right] using hx)
      (by simpa [mem_closedBall, dist_zero_right] using hy))
    calc |c * x ^ 2 - c * y ^ 2| = |c| * |x + y| * |x - y| := by
          rw [show c * x ^ 2 - c * y ^ 2 = c * ((x + y) * (x - y)) by ring,
            abs_mul, abs_mul, mul_assoc]
      _ ≤ |c| * (M + M) * |x - y| := by gcongr
      _ = (⟨|c| * (2 * M), by positivity⟩ : NNReal) * |x - y| := by simp [two_mul]
  exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hlip) hfc
    (fun s hs ↦ (hf s (Ico_subset_Icc_self hs)).hasDerivWithinAt.mono (subset_univ _))
    (fun s hs ↦ by
      rw [mem_closedBall, dist_zero_right]
      exact (hM₁ s (Ico_subset_Icc_self hs)).trans
        ((le_max_left M₁ M₂).trans (le_max_left _ 0)))
    hgc (fun s hs ↦ (hg s (Ico_subset_Icc_self hs)).hasDerivWithinAt.mono (subset_univ _))
    (fun s hs ↦ by
      rw [mem_closedBall, dist_zero_right]
      exact (hM₂ s (Ico_subset_Icc_self hs)).trans
        ((le_max_right M₁ M₂).trans (le_max_left _ 0)))
    hf0 (right_mem_Icc.mpr ht)

private lemma chartK13_sol_unique {β : ℕ} {s r₀ ε₀ : ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    (h0 : (0 : ℝ) ∈ J) (hpos : ∀ t ∈ J, 0 < 2 + s * (2 + β : ℝ) * ε₀ * t) {r ε : ℝ → ℝ}
    (hr0 : r 0 = r₀) (hε0 : ε 0 = ε₀) (hr : ∀ t ∈ J, HasDerivAt r (s * (1 / 2 : ℝ) * r t * ε t) t)
    (hε : ∀ t ∈ J, HasDerivAt ε (-s * ((2 + β : ℝ) / 2) * (ε t) ^ 2) t) :
    ∀ t ∈ J, r t = r₀ / (2 : ℝ) ^ ((1 : ℝ) / (2 + β)) *
        (2 + s * (2 + β : ℝ) * ε₀ * t) ^ ((1 : ℝ) / (2 + β)) ∧
      ε t = 2 * ε₀ / (2 + s * (2 + β : ℝ) * ε₀ * t) := by
  let εsol := fun t ↦ 2 * ε₀ / (2 + s * (2 + β : ℝ) * ε₀ * t)
  let r1 := fun t ↦ (1 : ℝ) / (2 : ℝ) ^ ((1 : ℝ) / (2 + β)) *
    (2 + s * (2 + β : ℝ) * ε₀ * t) ^ ((1 : ℝ) / (2 + β))
  have hε_eq : ∀ t ∈ J, ε t = εsol t := fun t ht ↦ by
    rcases le_or_gt 0 t with hle | hlt
    · have hsub : Icc 0 t ⊆ J :=
        fun τ hτ ↦ hJ.segment_subset h0 ht ((segment_eq_Icc hle).symm ▸ hτ)
      exact quad_ode_unique_nonneg (-s * ((2 + β : ℝ) / 2)) hle (by simp [εsol, hε0])
        (fun τ hτ ↦ hε τ (hsub hτ)) (fun τ hτ ↦ hasDerivAt_epsSol_aux β s ε₀ τ (hpos τ (hsub hτ)))
    · have hsub : Icc t 0 ⊆ J :=
        fun τ hτ ↦ hJ.segment_subset ht h0 ((segment_eq_Icc hlt.le).symm ▸ hτ)
      simpa using quad_ode_unique_nonneg (-(-s * ((2 + β : ℝ) / 2))) (neg_nonneg.mpr hlt.le)
        (f := fun τ ↦ ε (-τ)) (g := fun τ ↦ εsol (-τ)) (by simp [εsol, hε0])
        (fun τ hτ ↦ by
          simpa [Function.comp_def] using (hε (-τ) (hsub ⟨by linarith [hτ.2],
            by linarith [hτ.1]⟩)).comp τ (hasDerivAt_neg τ))
        (fun τ hτ ↦ ((hasDerivAt_epsSol_aux β s ε₀ (-τ) (hpos (-τ)
          (hsub ⟨by linarith [hτ.2], by linarith [hτ.1]⟩))).comp τ
          (hasDerivAt_neg τ)).congr_deriv (by simp [εsol]))
  intro t ht
  refine ⟨?_, hε_eq t ht⟩
  have hu_pos : ∀ τ ∈ J, 0 < r1 τ := fun τ hτ ↦ by dsimp [r1]; positivity [hpos τ hτ]
  have heq := eq_const_of_hasDerivAt_zero hJ (fun τ hτ ↦
    ((hr τ hτ).fun_div (hasDerivAt_rSol_aux β s 1 ε₀ τ (hpos τ hτ))
      (hu_pos τ hτ).ne').congr_deriv (by rw [hε_eq τ hτ]; ring)) h0 ht
  change r t / r1 t = r 0 / r1 0 at heq
  have hr10 : r1 0 = 1 := by
    simp only [r1, mul_zero, add_zero]; exact div_mul_cancel₀ _ (by positivity)
  rw [hr0, hr10, div_one] at heq
  rw [← div_mul_cancel₀ (r t) (hu_pos t ht).ne', heq]
  dsimp [r1]; ring

/-- Uniqueness of solutions to the chart `K₁` ODE system `(ṙ₁, ε̇₁)`. -/
theorem r1Sol_eps1Sol_unique {β : ℕ} {r₀ ε₀ : ℝ} {J : Set ℝ} (hJ : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hpos : ∀ t ∈ J, 0 < 2 - (2 + β : ℝ) * ε₀ * t) {r₁ ε₁ : ℝ → ℝ} (hr0 : r₁ 0 = r₀)
    (hε0 : ε₁ 0 = ε₀) (hr : ∀ t ∈ J, HasDerivAt r₁ (-(1 / 2 : ℝ) * r₁ t * ε₁ t) t)
    (hε : ∀ t ∈ J, HasDerivAt ε₁ (((2 + β : ℝ) / 2) * (ε₁ t) ^ 2) t) :
    ∀ t ∈ J, r₁ t = r1Sol β r₀ ε₀ t ∧ ε₁ t = eps1Sol β ε₀ t := fun t ht ↦ by
  obtain ⟨hr_eq, hε_eq⟩ := chartK13_sol_unique (s := -1) hJ h0
    (fun τ hτ ↦ by linarith [hpos τ hτ]) hr0 hε0
    (fun τ hτ ↦ (hr τ hτ).congr_deriv (by ring))
    (fun τ hτ ↦ (hε τ hτ).congr_deriv (by ring)) t ht
  exact ⟨by rw [hr_eq]; simp only [r1Sol]; congr 2; ring,
    by rw [hε_eq]; simp only [eps1Sol]; ring⟩

/-- Uniqueness of solutions to the chart `K₂` ODE `μ̇₂ = 1`. -/
theorem mu2Sol_unique {μ₀ : ℝ} {J : Set ℝ} (hJ : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    {μ₂ : ℝ → ℝ} (hμ0 : μ₂ 0 = μ₀) (hμ : ∀ t ∈ J, HasDerivAt μ₂ 1 t) :
    ∀ t ∈ J, μ₂ t = mu2Sol μ₀ t := fun t ht ↦ by
  have hdiff : ∀ s ∈ J, HasDerivAt (fun τ ↦ μ₂ τ - mu2Sol μ₀ τ) 0 s :=
    fun s hs ↦ by simpa using (hμ s hs).fun_sub (hasDerivAt_mu2Sol μ₀ s)
  linarith [eq_const_of_hasDerivAt_zero hJ hdiff h0 ht, hμ0, mu2Sol_zero μ₀]

/-- Uniqueness of solutions to the chart `K₃` ODE system `(ṙ₃, ε̇₃)`. -/
theorem r3Sol_eps3Sol_unique {β : ℕ} {r₀ ε₀ : ℝ} {J : Set ℝ} (hJ : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hpos : ∀ t ∈ J, 0 < 2 + (2 + β : ℝ) * ε₀ * t) {r₃ ε₃ : ℝ → ℝ} (hr0 : r₃ 0 = r₀)
    (hε0 : ε₃ 0 = ε₀) (hr : ∀ t ∈ J, HasDerivAt r₃ ((1 / 2 : ℝ) * r₃ t * ε₃ t) t)
    (hε : ∀ t ∈ J, HasDerivAt ε₃ (-((2 + β : ℝ) / 2) * (ε₃ t) ^ 2) t) :
    ∀ t ∈ J, r₃ t = r3Sol β r₀ ε₀ t ∧ ε₃ t = eps3Sol β ε₀ t := fun t ht ↦ by
  obtain ⟨hr_eq, hε_eq⟩ := chartK13_sol_unique (s := 1) hJ h0
    (fun τ hτ ↦ by linarith [hpos τ hτ]) hr0 hε0
    (fun τ hτ ↦ (hr τ hτ).congr_deriv (by ring))
    (fun τ hτ ↦ (hε τ hτ).congr_deriv (by ring)) t ht
  exact ⟨by rw [hr_eq]; simp only [r3Sol]; congr 2; ring,
    by rw [hε_eq]; simp only [eps3Sol]; ring⟩

/-- Blown-up PDE pullback under desingularized time `dt/dt̄ = r(t̄)^{-β}` (`∂_t = r^β ∂_{t̄}`). -/
theorem hasDerivAt_blownUpPDE {n m N : ℕ} (S : PatternPDE n m N) (β : ℕ)
    {tMap r μbar εbar : ℝ → ℝ} {u ψ : TauCeti.CoordinateSpace n → ℝ → Fin N → ℝ}
    {x : TauCeti.CoordinateSpace n} {tbar dr : ℝ} {dψ : Fin N → ℝ} (hr_pos : 0 < r tbar)
    (ht : HasDerivAt tMap ((r tbar ^ β)⁻¹) tbar) (hr : HasDerivAt r dr tbar)
    (hψ : HasDerivAt (fun s ↦ ψ x s) dψ tbar)
    (hu_eq : ∀ y, ∀ᶠ s in 𝓝 tbar, u y (tMap s) = r s • ψ y s)
    (hu_pde : HasDerivAt (fun t ↦ u x t) (S.rhs (fun y ↦ u y (tMap tbar)) (r tbar ^ 2 * μbar tbar)
      (r tbar ^ (2 + β) * εbar tbar) x) (tMap tbar)) :
    HasDerivAt (fun s ↦ ψ x s) ((r tbar ^ β)⁻¹ • (S.constMat.mulVec (ψ x tbar) +
      S.diffOp.apply (fun y ↦ ψ y tbar) x) - (r tbar)⁻¹ • (dr • ψ x tbar) +
      (r tbar ^ (1 + β))⁻¹ • S.nonlin (fun y ↦ r tbar • ψ y tbar) (r tbar ^ 2 * μbar tbar)
        (r tbar ^ (2 + β) * εbar tbar) x) tbar := by
  have heq := (by simpa [add_comm] using (hr.fun_smul hψ).congr_of_eventuallyEq (hu_eq x) :
    HasDerivAt (fun s ↦ u x (tMap s)) (dr • ψ x tbar + r tbar • dψ) tbar).unique
    (by simpa [Function.comp_def] using hu_pde.scomp tbar ht)
  have happly : S.diffOp.apply (fun y ↦ r tbar • ψ y tbar) x =
      r tbar • S.diffOp.apply (fun y ↦ ψ y tbar) x :=
    S.diffOp.apply_smul (r tbar) (fun y ↦ ψ y tbar) x
  rw [show (fun y ↦ u y (tMap tbar)) = fun y ↦ r tbar • ψ y tbar from
    funext fun y ↦ mem_of_mem_nhds (hu_eq y), PatternPDE.rhs_def, Matrix.mulVec_smul, happly] at heq
  have hr_ne : r tbar ≠ 0 := hr_pos.ne'
  have hpow_ne : r tbar ^ β ≠ 0 := pow_ne_zero β hr_ne
  refine hψ.congr_deriv ?_
  have hinv := congrArg ((r tbar)⁻¹ • ·) (eq_sub_of_add_eq' heq)
  simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hr_ne, one_smul] at hinv
  rw [hinv]
  ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_add, pow_one]
  field_simp [hr_ne, hpow_ne]; ring

private lemma hasDerivAt_chartK13_aux {n m N : ℕ} (S : PatternPDE n m N) (β : ℕ) (sign : ℝ)
    (hsign : sign ^ 2 = 1) {tMap r εbar μ ε : ℝ → ℝ}
    {u ψ : TauCeti.CoordinateSpace n → ℝ → Fin N → ℝ} {x : TauCeti.CoordinateSpace n}
    {tbar dr dεbar : ℝ} {dψ : Fin N → ℝ} (hr_pos : 0 < r tbar)
    (ht : HasDerivAt tMap ((r tbar ^ β)⁻¹) tbar) (hr : HasDerivAt r dr tbar)
    (hεbar : HasDerivAt εbar dεbar tbar) (hψ : HasDerivAt (fun s ↦ ψ x s) dψ tbar)
    (hu_eq : ∀ y, ∀ᶠ s in 𝓝 tbar, u y (tMap s) = r s • ψ y s)
    (hμ_eq : ∀ᶠ s in 𝓝 tbar, μ (tMap s) = sign * r s ^ 2)
    (hε_eq : ∀ᶠ s in 𝓝 tbar, ε (tMap s) = r s ^ (2 + β) * εbar s)
    (hu_pde : HasDerivAt (fun t ↦ u x t) (S.rhs (fun y ↦ u y (tMap tbar)) (μ (tMap tbar))
      (ε (tMap tbar)) x) (tMap tbar))
    (hμ_ode : HasDerivAt μ (ε (tMap tbar)) (tMap tbar))
    (hε_ode : HasDerivAt ε 0 (tMap tbar)) :
    HasDerivAt r (sign * (1 / 2 : ℝ) * r tbar * εbar tbar) tbar ∧
      HasDerivAt εbar (-sign * ((2 + β : ℝ) / 2) * (εbar tbar) ^ 2) tbar ∧
      HasDerivAt (fun s ↦ ψ x s) ((r tbar ^ β)⁻¹ • (S.constMat.mulVec (ψ x tbar) +
        S.diffOp.apply (fun y ↦ ψ y tbar) x) - (sign * (1 / 2 : ℝ) * εbar tbar) • ψ x tbar +
        (r tbar ^ (1 + β))⁻¹ • S.nonlin (fun y ↦ r tbar • ψ y tbar) (sign * r tbar ^ 2)
          (r tbar ^ (2 + β) * εbar tbar) x) tbar := by
  have hr_ne : r tbar ≠ 0 := hr_pos.ne'
  have hpow_ne : r tbar ^ β ≠ 0 := pow_ne_zero β hr_ne
  have hdr : dr = sign * (1 / 2 : ℝ) * r tbar * εbar tbar := by
    have huniq := ((by simpa [mul_assoc] using (hr.fun_pow 2).const_mul sign :
      HasDerivAt (fun s ↦ sign * r s ^ 2) (sign * (2 * r tbar * dr)) tbar).congr_of_eventuallyEq
      hμ_eq).unique (by simpa [Function.comp_def, smul_eq_mul] using hμ_ode.comp tbar ht)
    rw [mem_of_mem_nhds hε_eq, pow_add] at huniq
    have hmul : sign * (2 * r tbar * dr) = r tbar ^ 2 * εbar tbar := by
      calc _ = r tbar ^ 2 * r tbar ^ β * εbar tbar * (r tbar ^ β)⁻¹ := huniq
        _ = _ := by field_simp [hpow_ne]
    have hmul' := congrArg (sign * ·) hmul
    rw [← mul_assoc, ← sq, hsign, one_mul] at hmul'
    linarith [mul_left_cancel₀ hr_ne
      (by linarith : r tbar * (2 * dr) = r tbar * (sign * r tbar * εbar tbar))]
  have hdε : dεbar = -sign * ((2 + β : ℝ) / 2) * (εbar tbar) ^ 2 := by
    have huniq := (((hr.fun_pow (2 + β)).fun_mul hεbar).congr_of_eventuallyEq hε_eq).unique
      (by simpa [Function.comp_def, smul_eq_mul] using hε_ode.comp tbar ht)
    rw [hdr, show 2 + β - 1 = 1 + β by omega] at huniq
    have hpow : r tbar ^ (2 + β) = r tbar * r tbar ^ (1 + β) := by
      rw [show 2 + β = 1 + (1 + β) by omega, pow_add, pow_one]
    have hfac : r tbar ^ (2 + β) * (dεbar + sign * ((2 + β : ℝ) / 2) * (εbar tbar) ^ 2) = 0 := by
      calc _ = (2 + β : ℝ) * (r tbar * r tbar ^ (1 + β)) * (sign * (1 / 2 : ℝ)) * (εbar tbar) ^ 2 +
            r tbar ^ (2 + β) * dεbar := by rw [← hpow]; ring
        _ = 0 := by push_cast at huniq; linarith
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero (2 + β) hr_ne) |> fun h ↦ by linarith
  rw [mem_of_mem_nhds hμ_eq, mem_of_mem_nhds hε_eq] at hu_pde
  refine ⟨hdr ▸ hr, hdε ▸ hεbar,
    (hasDerivAt_blownUpPDE S β (μbar := fun _ ↦ sign) (εbar := εbar) hr_pos ht hr hψ hu_eq
      (by simpa [mul_comm sign] using hu_pde)).congr_deriv (by
        ext k; simp only [hdr, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          mul_comm sign]
        field_simp [hr_ne])⟩

/-- Pullback of the extended fast-slow PDE into entry chart `K₁`, deriving `ṙ₁`, `ε̇₁`, and
`∂_{t₁} ψ₁`. -/
theorem hasDerivAt_chartK1_eqns {n m N : ℕ} (S : PatternPDE n m N) (β : ℕ)
    {tMap r₁ ε₁ μ ε : ℝ → ℝ} {u ψ₁ : TauCeti.CoordinateSpace n → ℝ → Fin N → ℝ}
    {x : TauCeti.CoordinateSpace n} {t₁ dr₁ dε₁ : ℝ} {dψ₁ : Fin N → ℝ} (hr_pos : 0 < r₁ t₁)
    (ht : HasDerivAt tMap ((r₁ t₁ ^ β)⁻¹) t₁) (hr : HasDerivAt r₁ dr₁ t₁)
    (hε₁ : HasDerivAt ε₁ dε₁ t₁) (hψ : HasDerivAt (fun s ↦ ψ₁ x s) dψ₁ t₁)
    (hu_eq : ∀ y, ∀ᶠ s in 𝓝 t₁, u y (tMap s) = r₁ s • ψ₁ y s)
    (hμ_eq : ∀ᶠ s in 𝓝 t₁, μ (tMap s) = -(r₁ s) ^ 2)
    (hε_eq : ∀ᶠ s in 𝓝 t₁, ε (tMap s) = r₁ s ^ (2 + β) * ε₁ s)
    (hu_pde : HasDerivAt (fun t ↦ u x t) (S.rhs (fun y ↦ u y (tMap t₁)) (μ (tMap t₁))
      (ε (tMap t₁)) x) (tMap t₁))
    (hμ_ode : HasDerivAt μ (ε (tMap t₁)) (tMap t₁))
    (hε_ode : HasDerivAt ε 0 (tMap t₁)) :
    HasDerivAt r₁ (-(1 / 2 : ℝ) * r₁ t₁ * ε₁ t₁) t₁ ∧
      HasDerivAt ε₁ (((2 + β : ℝ) / 2) * (ε₁ t₁) ^ 2) t₁ ∧
      HasDerivAt (fun s ↦ ψ₁ x s) ((r₁ t₁ ^ β)⁻¹ • (S.constMat.mulVec (ψ₁ x t₁) +
        S.diffOp.apply (fun y ↦ ψ₁ y t₁) x) + ((1 / 2 : ℝ) * ε₁ t₁) • ψ₁ x t₁ +
        (r₁ t₁ ^ (1 + β))⁻¹ • S.nonlin (fun y ↦ r₁ t₁ • ψ₁ y t₁) (-(r₁ t₁) ^ 2)
          (r₁ t₁ ^ (2 + β) * ε₁ t₁) x) t₁ := by
  simpa [sub_eq_add_neg, neg_smul] using hasDerivAt_chartK13_aux S β (-1) (by norm_num)
    hr_pos ht hr hε₁ hψ hu_eq (by simpa [neg_one_mul] using hμ_eq) hε_eq hu_pde hμ_ode hε_ode

/-- Pullback of the extended fast-slow PDE into rescaling chart `K₂`, deriving `ṙ₂ = 0`, `μ̇₂ = 1`,
and `∂_{t₂} ψ₂`. -/
theorem hasDerivAt_chartK2_eqns {n m N : ℕ} (S : PatternPDE n m N) (β : ℕ)
    {tMap r₂ μ₂ μ ε : ℝ → ℝ} {u ψ₂ : TauCeti.CoordinateSpace n → ℝ → Fin N → ℝ}
    {x : TauCeti.CoordinateSpace n} {t₂ dr₂ dμ₂ : ℝ} {dψ₂ : Fin N → ℝ} (hr_pos : 0 < r₂ t₂)
    (ht : HasDerivAt tMap ((r₂ t₂ ^ β)⁻¹) t₂) (hr : HasDerivAt r₂ dr₂ t₂)
    (hμ₂ : HasDerivAt μ₂ dμ₂ t₂) (hψ : HasDerivAt (fun s ↦ ψ₂ x s) dψ₂ t₂)
    (hu_eq : ∀ y, ∀ᶠ s in 𝓝 t₂, u y (tMap s) = r₂ s • ψ₂ y s)
    (hμ_eq : ∀ᶠ s in 𝓝 t₂, μ (tMap s) = r₂ s ^ 2 * μ₂ s)
    (hε_eq : ∀ᶠ s in 𝓝 t₂, ε (tMap s) = r₂ s ^ (2 + β))
    (hu_pde : HasDerivAt (fun t ↦ u x t) (S.rhs (fun y ↦ u y (tMap t₂)) (μ (tMap t₂))
      (ε (tMap t₂)) x) (tMap t₂))
    (hμ_ode : HasDerivAt μ (ε (tMap t₂)) (tMap t₂))
    (hε_ode : HasDerivAt ε 0 (tMap t₂)) :
    HasDerivAt r₂ 0 t₂ ∧ HasDerivAt μ₂ 1 t₂ ∧
      HasDerivAt (fun s ↦ ψ₂ x s) ((r₂ t₂ ^ β)⁻¹ • (S.constMat.mulVec (ψ₂ x t₂) +
        S.diffOp.apply (fun y ↦ ψ₂ y t₂) x) + (r₂ t₂ ^ (1 + β))⁻¹ •
        S.nonlin (fun y ↦ r₂ t₂ • ψ₂ y t₂) (r₂ t₂ ^ 2 * μ₂ t₂) (r₂ t₂ ^ (2 + β)) x) t₂ := by
  have hr_ne : r₂ t₂ ≠ 0 := hr_pos.ne'
  have hpow_ne : r₂ t₂ ^ β ≠ 0 := pow_ne_zero β hr_ne
  have hdr : dr₂ = 0 := (mul_eq_zero.mp (((hr.fun_pow (2 + β)).congr_of_eventuallyEq hε_eq).unique
    (by simpa [Function.comp_def, smul_eq_mul] using hε_ode.comp t₂ ht))).resolve_left
    (by positivity)
  have hdμ : dμ₂ = 1 := by
    have huniq := ((by simpa using (hr.fun_pow 2).fun_mul hμ₂ :
      HasDerivAt (fun s ↦ r₂ s ^ 2 * μ₂ s) (2 * r₂ t₂ ^ (2 - 1) * dr₂ * μ₂ t₂ + r₂ t₂ ^ 2 * dμ₂)
        t₂).congr_of_eventuallyEq hμ_eq).unique
      (by simpa [Function.comp_def, smul_eq_mul] using hμ_ode.comp t₂ ht)
    rw [hdr, mem_of_mem_nhds hε_eq, mul_zero, zero_mul, zero_add, pow_add] at huniq
    exact mul_left_cancel₀ (pow_ne_zero 2 hr_ne) (by
      calc r₂ t₂ ^ 2 * dμ₂ = r₂ t₂ ^ 2 * r₂ t₂ ^ β * (r₂ t₂ ^ β)⁻¹ := huniq
        _ = r₂ t₂ ^ 2 * 1 := by field_simp [hpow_ne])
  rw [mem_of_mem_nhds hμ_eq, mem_of_mem_nhds hε_eq] at hu_pde
  exact ⟨hdr ▸ hr, hdμ ▸ hμ₂, (hasDerivAt_blownUpPDE S β (μbar := μ₂) (εbar := fun _ ↦ 1)
    hr_pos ht hr hψ hu_eq (by simpa using hu_pde)).congr_deriv (by simp [hdr])⟩

/-- Pullback of the extended fast-slow PDE into exit chart `K₃`, deriving `ṙ₃`, `ε̇₃`, and
`∂_{t₃} ψ₃`. -/
theorem hasDerivAt_chartK3_eqns {n m N : ℕ} (S : PatternPDE n m N) (β : ℕ)
    {tMap r₃ ε₃ μ ε : ℝ → ℝ} {u ψ₃ : TauCeti.CoordinateSpace n → ℝ → Fin N → ℝ}
    {x : TauCeti.CoordinateSpace n} {t₃ dr₃ dε₃ : ℝ} {dψ₃ : Fin N → ℝ} (hr_pos : 0 < r₃ t₃)
    (ht : HasDerivAt tMap ((r₃ t₃ ^ β)⁻¹) t₃) (hr : HasDerivAt r₃ dr₃ t₃)
    (hε₃ : HasDerivAt ε₃ dε₃ t₃) (hψ : HasDerivAt (fun s ↦ ψ₃ x s) dψ₃ t₃)
    (hu_eq : ∀ y, ∀ᶠ s in 𝓝 t₃, u y (tMap s) = r₃ s • ψ₃ y s)
    (hμ_eq : ∀ᶠ s in 𝓝 t₃, μ (tMap s) = r₃ s ^ 2)
    (hε_eq : ∀ᶠ s in 𝓝 t₃, ε (tMap s) = r₃ s ^ (2 + β) * ε₃ s)
    (hu_pde : HasDerivAt (fun t ↦ u x t) (S.rhs (fun y ↦ u y (tMap t₃)) (μ (tMap t₃))
      (ε (tMap t₃)) x) (tMap t₃))
    (hμ_ode : HasDerivAt μ (ε (tMap t₃)) (tMap t₃))
    (hε_ode : HasDerivAt ε 0 (tMap t₃)) :
    HasDerivAt r₃ ((1 / 2 : ℝ) * r₃ t₃ * ε₃ t₃) t₃ ∧
      HasDerivAt ε₃ (-((2 + β : ℝ) / 2) * (ε₃ t₃) ^ 2) t₃ ∧
      HasDerivAt (fun s ↦ ψ₃ x s) ((r₃ t₃ ^ β)⁻¹ • (S.constMat.mulVec (ψ₃ x t₃) +
        S.diffOp.apply (fun y ↦ ψ₃ y t₃) x) - ((1 / 2 : ℝ) * ε₃ t₃) • ψ₃ x t₃ +
        (r₃ t₃ ^ (1 + β))⁻¹ • S.nonlin (fun y ↦ r₃ t₃ • ψ₃ y t₃) (r₃ t₃ ^ 2)
          (r₃ t₃ ^ (2 + β) * ε₃ t₃) x) t₃ := by
  simpa using hasDerivAt_chartK13_aux S β 1 (by norm_num)
    hr_pos ht hr hε₃ hψ hu_eq (by simpa [one_mul] using hμ_eq) hε_eq hu_pde hμ_ode hε_ode

/-- Positivity of `r1Sol β r₀ ε₀ t` when `0 < r₀` and `0 < 2 - (2 + β) ε₀ t`. -/
theorem r1Sol_pos (β : ℕ) {r₀ ε₀ t : ℝ} (hr₀ : 0 < r₀) (hpos : 0 < 2 - (2 + β : ℝ) * ε₀ * t) :
    0 < r1Sol β r₀ ε₀ t := by
  rw [r1Sol]; positivity

/-- Positivity of `r3Sol β r₀ ε₀ t` when `0 < r₀` and `0 < 2 + (2 + β) ε₀ t`. -/
theorem r3Sol_pos (β : ℕ) {r₀ ε₀ t : ℝ} (hr₀ : 0 < r₀) (hpos : 0 < 2 + (2 + β : ℝ) * ε₀ * t) :
    0 < r3Sol β r₀ ε₀ t := by
  rw [r3Sol]; positivity

/-- Linear drift coefficient `-1 + ε₁(t₁) / 2` in chart `K₁`. -/
noncomputable def chartK1DriftCoeff (β : ℕ) (ε₀ t₁ : ℝ) : ℝ :=
  -1 + eps1Sol β ε₀ t₁ / 2

/-- Linear drift coefficient `μ₂(t₂)` in chart `K₂`. -/
def chartK2DriftCoeff (μ₀ t₂ : ℝ) : ℝ :=
  mu2Sol μ₀ t₂

/-- Linear drift coefficient `1 - ε₃(t₃) / 2` in chart `K₃`. -/
noncomputable def chartK3DriftCoeff (β : ℕ) (ε₀ t₃ : ℝ) : ℝ :=
  1 - eps3Sol β ε₀ t₃ / 2

@[simp] theorem chartK1DriftCoeff_apply (β : ℕ) (ε₀ t₁ : ℝ) :
    chartK1DriftCoeff β ε₀ t₁ = -1 + eps1Sol β ε₀ t₁ / 2 := rfl

@[simp] theorem chartK2DriftCoeff_apply (μ₀ t₂ : ℝ) :
    chartK2DriftCoeff μ₀ t₂ = mu2Sol μ₀ t₂ := rfl

@[simp] theorem chartK3DriftCoeff_apply (β : ℕ) (ε₀ t₃ : ℝ) :
    chartK3DriftCoeff β ε₀ t₃ = 1 - eps3Sol β ε₀ t₃ / 2 := rfl

/-- Evaluation of `μ̄ - r₁⁻¹ ṙ₁` along `(r1Sol, eps1Sol)` in chart `K₁`. -/
theorem chartK1DriftCoeff_eq (β : ℕ) {r₀ ε₀ t₁ : ℝ} (hr₀ : 0 < r₀)
    (hpos : 0 < 2 - (2 + β : ℝ) * ε₀ * t₁) :
    (-1 : ℝ) - (r1Sol β r₀ ε₀ t₁)⁻¹ * (-(1 / 2 : ℝ) * r1Sol β r₀ ε₀ t₁ * eps1Sol β ε₀ t₁) =
      chartK1DriftCoeff β ε₀ t₁ := by
  have hr : r1Sol β r₀ ε₀ t₁ ≠ 0 := (r1Sol_pos β hr₀ hpos).ne'
  rw [chartK1DriftCoeff]; field_simp [hr]; ring

/-- Evaluation of `μ̄ - r₃⁻¹ ṙ₃` along `(r3Sol, eps3Sol)` in chart `K₃`. -/
theorem chartK3DriftCoeff_eq (β : ℕ) {r₀ ε₀ t₃ : ℝ} (hr₀ : 0 < r₀)
    (hpos : 0 < 2 + (2 + β : ℝ) * ε₀ * t₃) :
    (1 : ℝ) - (r3Sol β r₀ ε₀ t₃)⁻¹ * ((1 / 2 : ℝ) * r3Sol β r₀ ε₀ t₃ * eps3Sol β ε₀ t₃) =
      chartK3DriftCoeff β ε₀ t₃ := by
  have hr : r3Sol β r₀ ε₀ t₃ ≠ 0 := (r3Sol_pos β hr₀ hpos).ne'
  rw [chartK3DriftCoeff]; field_simp [hr]

end GeometricBlowUp

end Papers.arxiv_2302_06343
