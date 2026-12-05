module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Adriana C. Briozzo,
   Stanislav N. Kharin, Targyn A. Nauryz, "Mathematical modeling of heat process in a
   cylindrical domain with nonlinear thermal coefficients and a heat source on the axis",
   arXiv:2311.03086v1, https://arxiv.org/abs/2311.03086. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Cylindrical Stefan Problem: Definitions and Integral Formulation

Core physical constants, growth and Lipschitz exponent bounds, Banach function space carriers,
integral kernels `E1`, `F1`, `E2`, `F2`, `F2Inf`, and contraction/interface bounds for the
one-dimensional cylindrical two-phase Stefan problem with a heat source on the axis.

## Main declarations

* `ThermalConstants`: Positive physical thermal parameters (`θm`, `Q₀`, `lam0`, `c₀`, `γ₀`, `lm`,
  `γm`) and derived constants `a`, `DStar`, `MStar`.
* `GrowthExponents`: Positive power-law exponents and bound/Lipschitz coefficients (`e36`)–(`e43`).
* `C0`, `Cb`, `targetSubset`, `calK`: Canonical Banach spaces `C[0, α₀]`, `C_b[α₀, +∞)`, and
  the closed nonempty subset `ℳ` and product `𝒦` via `BoundedContinuousFunction`.
* `HasFixedAlphaBounds`, `HasIntervalBounds`: Hypotheses (`e36`)–(`e43`) for fixed and varying
  interface parameters `α₀`.
* `E1`, `F1`, `E2`, `F2`, `F2Inf`, `E1Bar`, `F1Bar`, `E2Bar`, `F2Bar`, `phi`, `phiHat`, `Phi`,
  `Phi1Paper`, `Phi2Paper`, `Phi1`, `Phi2`: Integral kernels and explicit bound functions.

## Source correspondence

Formalizes the definitions of Sections 2–3 of `BoBrKhNa-ArXiv-6-11-23.tex` (`arXiv:2311.03086v1`,
equations `e24`–`e31`, `e34`–`e43`, `e53`–`e57`, `eq61`, `ePhi1`, `ePhi2`).

## Formalization notes

See `Papers/arxiv_2311_03086/README.md#formalization-notes`. In particular, `Phi1Paper`/`Phi2Paper`
omit the factor `α₀ ^ (μ - ν) / (μ - ν + 1)` from Lemma 1 (`e44`), and `Phi1`/`Phi2` supply the
corrected bounds.
-/

public section

namespace Papers.arxiv_2311_03086

open Filter MeasureTheory Set

open scoped BoundedContinuousFunction Topology

/-- Positive physical thermal constants of the cylindrical two-phase Stefan problem. -/
structure ThermalConstants where
  /-- Melting temperature `θ_m > 0`. -/
  θm : ℝ
  /-- Power of the heat source on the axis `Q₀ > 0`. -/
  Q₀ : ℝ
  /-- Reference thermal conductivity `λ₀ > 0`. -/
  lam0 : ℝ
  /-- Reference specific heat `c₀ > 0`. -/
  c₀ : ℝ
  /-- Reference mass density `γ₀ > 0`. -/
  γ₀ : ℝ
  /-- Latent heat of melting `l_m > 0`. -/
  lm : ℝ
  /-- Mass density at melting `γ_m > 0`. -/
  γm : ℝ
  θm_pos : 0 < θm
  Q₀_pos : 0 < Q₀
  lam0_pos : 0 < lam0
  c₀_pos : 0 < c₀
  γ₀_pos : 0 < γ₀
  lm_pos : 0 < lm
  γm_pos : 0 < γm

namespace ThermalConstants

/-- Reference thermal diffusivity `a = λ₀ / (c₀ * γ₀)`. -/
noncomputable def a (tc : ThermalConstants) : ℝ :=
  tc.lam0 / (tc.c₀ * tc.γ₀)

theorem a_def (tc : ThermalConstants) : tc.a = tc.lam0 / (tc.c₀ * tc.γ₀) := by
  unfold a; rfl

theorem a_pos (tc : ThermalConstants) : 0 < tc.a := by
  unfold a
  exact div_pos tc.lam0_pos (mul_pos tc.c₀_pos tc.γ₀_pos)

/-- Dimensionless heat-source coefficient `D^* = Q₀ / (4 π λ₀ θ_m)`. -/
noncomputable def DStar (tc : ThermalConstants) : ℝ :=
  tc.Q₀ / (4 * Real.pi * tc.lam0 * tc.θm)

theorem DStar_def (tc : ThermalConstants) :
    tc.DStar = tc.Q₀ / (4 * Real.pi * tc.lam0 * tc.θm) := by
  unfold DStar; rfl

theorem DStar_pos (tc : ThermalConstants) : 0 < tc.DStar := by
  unfold DStar
  exact div_pos tc.Q₀_pos
    (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) tc.lam0_pos) tc.θm_pos)

/-- Dimensionless Stefan number coefficient `M^* = l_m γ_m a² / (λ₀ θ_m)`. -/
noncomputable def MStar (tc : ThermalConstants) : ℝ :=
  tc.lm * tc.γm * tc.a ^ 2 / (tc.lam0 * tc.θm)

theorem MStar_def (tc : ThermalConstants) :
    tc.MStar = tc.lm * tc.γm * tc.a ^ 2 / (tc.lam0 * tc.θm) := by
  unfold MStar; rfl

theorem MStar_pos (tc : ThermalConstants) : 0 < tc.MStar := by
  unfold MStar
  exact div_pos (mul_pos (mul_pos tc.lm_pos tc.γm_pos) (sq_pos_of_pos tc.a_pos))
    (mul_pos tc.lam0_pos tc.θm_pos)

end ThermalConstants

/-- Positive exponents, power-law comparison constants, and Lipschitz constants (`e36`–`e43`). -/
structure GrowthExponents where
  /-- Liquid-phase conductivity power exponent `μ > max(1, ν)`. -/
  μ : ℝ
  /-- Liquid-phase heat-capacity power exponent `ν > 0`. -/
  ν : ℝ
  /-- Solid-phase conductivity power exponent `β > σ + 2`. -/
  β : ℝ
  /-- Solid-phase heat-capacity power exponent `σ > 0`. -/
  σ : ℝ
  /-- Liquid-phase conductivity lower coefficient `L₁ₘ > 0` (`e36`). -/
  L1m : ℝ
  /-- Liquid-phase conductivity upper coefficient `L₁ₘ ≤ L₁M` (`e36`). -/
  L1M : ℝ
  /-- Liquid-phase heat-capacity lower coefficient `N₁ₘ > 0` (`e37`). -/
  N1m : ℝ
  /-- Liquid-phase heat-capacity upper coefficient `N₁ₘ ≤ N₁M` (`e37`). -/
  N1M : ℝ
  /-- Solid-phase conductivity lower coefficient `L₂ₘ > 0` (`e38`). -/
  L2m : ℝ
  /-- Solid-phase conductivity upper coefficient `L₂ₘ ≤ L₂M` (`e38`). -/
  L2M : ℝ
  /-- Solid-phase heat-capacity lower coefficient `N₂ₘ > 0` (`e39`). -/
  N2m : ℝ
  /-- Solid-phase heat-capacity upper coefficient `N₂ₘ ≤ N₂M` (`e39`). -/
  N2M : ℝ
  /-- Liquid-phase conductivity Lipschitz constant `L̄₁ ≥ 0` (`e40`). -/
  L1Bar : ℝ
  /-- Liquid-phase heat-capacity Lipschitz constant `N̄₁ ≥ 0` (`e41`). -/
  N1Bar : ℝ
  /-- Solid-phase conductivity Lipschitz constant `L̄₂ ≥ 0` (`e42`). -/
  L2Bar : ℝ
  /-- Solid-phase heat-capacity Lipschitz constant `N̄₂ ≥ 0` (`e43`). -/
  N2Bar : ℝ
  one_lt_μ : 1 < μ
  ν_pos : 0 < ν
  ν_lt_μ : ν < μ
  σ_pos : 0 < σ
  σ_add_two_lt_β : σ + 2 < β
  L1m_pos : 0 < L1m
  L1m_le_L1M : L1m ≤ L1M
  N1m_pos : 0 < N1m
  N1m_le_N1M : N1m ≤ N1M
  L2m_pos : 0 < L2m
  L2m_le_L2M : L2m ≤ L2M
  N2m_pos : 0 < N2m
  N2m_le_N2M : N2m ≤ N2M
  L1Bar_nonneg : 0 ≤ L1Bar
  N1Bar_nonneg : 0 ≤ N1Bar
  L1Bar_add_N1Bar_pos : 0 < L1Bar + N1Bar
  L2Bar_nonneg : 0 ≤ L2Bar
  N2Bar_nonneg : 0 ≤ N2Bar
  L2Bar_add_N2Bar_pos : 0 < L2Bar + N2Bar

namespace GrowthExponents

theorem μ_pos (c : GrowthExponents) : 0 < c.μ := lt_trans zero_lt_one c.one_lt_μ

theorem β_pos (c : GrowthExponents) : 0 < c.β := by linarith [c.σ_pos, c.σ_add_two_lt_β]

theorem two_lt_β (c : GrowthExponents) : 2 < c.β := by linarith [c.σ_pos, c.σ_add_two_lt_β]

theorem one_lt_β_sub_σ (c : GrowthExponents) : 1 < c.β - c.σ - 1 := by
  linarith [c.σ_add_two_lt_β]

theorem L1M_pos (c : GrowthExponents) : 0 < c.L1M := lt_of_lt_of_le c.L1m_pos c.L1m_le_L1M

theorem N1M_pos (c : GrowthExponents) : 0 < c.N1M := lt_of_lt_of_le c.N1m_pos c.N1m_le_N1M

theorem L2M_pos (c : GrowthExponents) : 0 < c.L2M := lt_of_lt_of_le c.L2m_pos c.L2m_le_L2M

theorem N2M_pos (c : GrowthExponents) : 0 < c.N2M := lt_of_lt_of_le c.N2m_pos c.N2m_le_N2M

end GrowthExponents

/-- Canonical Banach space `C[0, α₀]` of continuous real functions on `[0, α₀]`. -/
abbrev C0 (α₀ : ℝ) : Type :=
  Set.Icc (0 : ℝ) α₀ →ᵇ ℝ

/-- Canonical Banach space `C_b[α₀, +∞)` of bounded continuous real functions on `[α₀, +∞)`. -/
abbrev Cb (α₀ : ℝ) : Type :=
  Set.Ici α₀ →ᵇ ℝ

/-- Closed subset `ℳ = {f₂ ∈ C_b[α₀, +∞) : f₂(α₀) = 0, lim_{ξ → ∞} f₂(ξ) = -1}` (`e33`). -/
def targetSubset (α₀ : ℝ) : Set (Cb α₀) :=
  {f : Cb α₀ | f ⟨α₀, le_rfl⟩ = 0 ∧ Tendsto f atTop (𝓝 (-1 : ℝ))}

theorem mem_targetSubset_iff {α₀ : ℝ} {f : Cb α₀} :
    f ∈ targetSubset α₀ ↔ f ⟨α₀, le_rfl⟩ = 0 ∧ Tendsto f atTop (𝓝 (-1 : ℝ)) := by
  unfold targetSubset; rfl

/-- Product subset `𝒦 = C[0, α₀] × ℳ` inside `C[0, α₀] × C_b[α₀, +∞)`. -/
def calK (α₀ : ℝ) : Set (C0 α₀ × Cb α₀) :=
  Set.univ ×ˢ targetSubset α₀

@[simp]
theorem mem_calK_iff {α₀ : ℝ} {p : C0 α₀ × Cb α₀} :
    p ∈ calK α₀ ↔ p.2 ∈ targetSubset α₀ := by
  unfold calK; simp

/-- `targetSubset α₀` is closed in `C_b[α₀, +∞)`. -/
theorem isClosed_targetSubset (α₀ : ℝ) : IsClosed (targetSubset α₀) := by
  unfold targetSubset
  have h1 : IsClosed {f : Cb α₀ | f ⟨α₀, le_rfl⟩ = 0} :=
    isClosed_eq (continuous_eval_const (⟨α₀, le_rfl⟩ : Set.Ici α₀)) continuous_const
  have h2 : IsClosed {f : Cb α₀ | Tendsto f atTop (𝓝 (-1 : ℝ))} := by
    rw [← isSeqClosed_iff_isClosed]
    intro fn f hfn hlim
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
    have hdistN : dist (fn N) f < ε / 2 := hN N le_rfl
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (hfn N) (ε / 2) (half_pos hε)
    refine ⟨M, fun x hx => ?_⟩
    calc
      dist (f x) (-1) ≤ dist (f x) (fn N x) + dist (fn N x) (-1) := dist_triangle _ _ _
      _ ≤ dist f (fn N) + dist (fn N x) (-1) :=
        add_le_add (BoundedContinuousFunction.dist_coe_le_dist x) le_rfl
      _ = dist (fn N) f + dist (fn N x) (-1) := by rw [dist_comm]
      _ < ε / 2 + ε / 2 := add_lt_add hdistN (hM x hx)
      _ = ε := add_halves ε
  exact h1.inter h2

/-- `targetSubset α₀` is complete in `C_b[α₀, +∞)`. -/
theorem isComplete_targetSubset (α₀ : ℝ) : IsComplete (targetSubset α₀) :=
  (isClosed_targetSubset α₀).isComplete

/-- `targetSubset α₀` is nonempty, witnessed by `ξ ↦ exp(α₀ - ξ) - 1`. -/
theorem nonempty_targetSubset (α₀ : ℝ) : (targetSubset α₀).Nonempty := by
  let f₀ : Set.Ici α₀ → ℝ := fun x => Real.exp (α₀ - x.1) - 1
  have hcont : Continuous f₀ :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_subtype_val)).sub continuous_const
  have hbd : ∀ x y : Set.Ici α₀, dist (f₀ x) (f₀ y) ≤ 1 := fun x y => by
    have hx0 : 0 < Real.exp (α₀ - x.1) := Real.exp_pos _
    have hx1 : Real.exp (α₀ - x.1) ≤ 1 := Real.exp_le_one_iff.2 (sub_nonpos.2 x.2)
    have hy0 : 0 < Real.exp (α₀ - y.1) := Real.exp_pos _
    have hy1 : Real.exp (α₀ - y.1) ≤ 1 := Real.exp_le_one_iff.2 (sub_nonpos.2 y.2)
    rw [Real.dist_eq]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨f₀, hcont⟩ 1 hbd, ?_, ?_⟩
  · simp [f₀]
  · have hsub : Tendsto (fun x : Set.Ici α₀ => α₀ - x.1) atTop atBot := by
      rw [tendsto_atBot]
      intro b
      rw [eventually_atTop]
      refine ⟨⟨max α₀ (α₀ - b), le_max_left _ _⟩, fun x hx => ?_⟩
      have : α₀ - b ≤ x.1 := le_trans (le_max_right _ _) hx
      linarith
    have hexp : Tendsto (fun x : Set.Ici α₀ => Real.exp (α₀ - x.1)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hsub
    simpa [f₀] using hexp.sub_const (1 : ℝ)

/-- `calK α₀` is complete in `C[0, α₀] × C_b[α₀, +∞)`. -/
theorem isComplete_calK (α₀ : ℝ) : IsComplete (calK α₀) := by
  unfold calK
  exact (isClosed_univ.prod (isClosed_targetSubset α₀)).isComplete

/-- `calK α₀` is nonempty. -/
theorem nonempty_calK (α₀ : ℝ) : (calK α₀).Nonempty := by
  obtain ⟨f₂, hf₂⟩ := nonempty_targetSubset α₀
  exact ⟨(0, f₂), by simp [hf₂]⟩

/-- Hypotheses (`e36`)–(`e43`) together with continuity of `L₁, N₁, L₂, N₂` for a fixed `α₀ > 0`. -/
structure HasFixedAlphaBounds (c : GrowthExponents) (L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ)
    (α₀ : ℝ) (hα₀ : 0 < α₀) : Prop where
  L1_cont : ∀ f₁ : C0 α₀,
    ContinuousOn (L₁ (Set.IccExtend hα₀.le f₁)) (Set.Ioc 0 α₀)
  N1_cont : ∀ f₁ : C0 α₀,
    ContinuousOn (N₁ (Set.IccExtend hα₀.le f₁)) (Set.Ioc 0 α₀)
  L2_cont : ∀ f₂ ∈ targetSubset α₀,
    ContinuousOn (L₂ (Set.IciExtend f₂)) (Set.Ici α₀)
  N2_cont : ∀ f₂ ∈ targetSubset α₀,
    ContinuousOn (N₂ (Set.IciExtend f₂)) (Set.Ici α₀)
  L1_bounds : ∀ f₁ : C0 α₀, ∀ η ∈ Set.Ioc 0 α₀,
    c.L1m * η ^ (-c.μ) ≤ L₁ (Set.IccExtend hα₀.le f₁) η ∧
      L₁ (Set.IccExtend hα₀.le f₁) η ≤ c.L1M * η ^ (-c.μ)
  N1_bounds : ∀ f₁ : C0 α₀, ∀ η ∈ Set.Ioc 0 α₀,
    c.N1m * η ^ (-c.ν) ≤ N₁ (Set.IccExtend hα₀.le f₁) η ∧
      N₁ (Set.IccExtend hα₀.le f₁) η ≤ c.N1M * η ^ (-c.ν)
  L2_bounds : ∀ f₂ ∈ targetSubset α₀, ∀ ξ ∈ Set.Ici α₀,
    c.L2m * ξ ^ c.β ≤ L₂ (Set.IciExtend f₂) ξ ∧
      L₂ (Set.IciExtend f₂) ξ ≤ c.L2M * ξ ^ c.β
  N2_bounds : ∀ f₂ ∈ targetSubset α₀, ∀ ξ ∈ Set.Ici α₀,
    c.N2m * ξ ^ c.σ ≤ N₂ (Set.IciExtend f₂) ξ ∧
      N₂ (Set.IciExtend f₂) ξ ≤ c.N2M * ξ ^ c.σ
  L1_lip : ∀ f₁ f₁' : C0 α₀, ∀ η ∈ Set.Ioc 0 α₀,
    |L₁ (Set.IccExtend hα₀.le f₁) η - L₁ (Set.IccExtend hα₀.le f₁') η| ≤
      c.L1Bar * dist f₁ f₁'
  N1_lip : ∀ f₁ f₁' : C0 α₀, ∀ η ∈ Set.Ioc 0 α₀,
    |N₁ (Set.IccExtend hα₀.le f₁) η - N₁ (Set.IccExtend hα₀.le f₁') η| ≤
      c.N1Bar * dist f₁ f₁'
  L2_lip : ∀ f₂ ∈ targetSubset α₀, ∀ f₂' ∈ targetSubset α₀, ∀ ξ ∈ Set.Ici α₀,
    |L₂ (Set.IciExtend f₂) ξ - L₂ (Set.IciExtend f₂') ξ| ≤ c.L2Bar * dist f₂ f₂'
  N2_lip : ∀ f₂ ∈ targetSubset α₀, ∀ f₂' ∈ targetSubset α₀, ∀ ξ ∈ Set.Ici α₀,
    |N₂ (Set.IciExtend f₂) ξ - N₂ (Set.IciExtend f₂') ξ| ≤ c.N2Bar * dist f₂ f₂'

/-- Uniform power, continuity, and local-Lipschitz conditions (`e36`)–(`e43`) on an interval
`[αmin, αmax]` across continuous functions on `[0, α₀]` and bounded continuous functions on
`[α₀, +∞)`. -/
structure HasIntervalBounds (c : GrowthExponents) (L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ)
    (αmin αmax : ℝ) : Prop where
  L1_cont : ∀ α₀ ∈ Set.Icc αmin αmax, ∀ f₁ : ℝ → ℝ, ContinuousOn f₁ (Set.Icc 0 α₀) →
    ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀)
  N1_cont : ∀ α₀ ∈ Set.Icc αmin αmax, ∀ f₁ : ℝ → ℝ, ContinuousOn f₁ (Set.Icc 0 α₀) →
    ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀)
  L2_cont : ∀ α₀ ∈ Set.Icc αmin αmax, ∀ f₂ : ℝ → ℝ, ContinuousOn f₂ (Set.Ici α₀) →
    BddAbove ((fun τ => |f₂ τ|) '' Set.Ici α₀) → ContinuousOn (L₂ f₂) (Set.Ici α₀)
  N2_cont : ∀ α₀ ∈ Set.Icc αmin αmax, ∀ f₂ : ℝ → ℝ, ContinuousOn f₂ (Set.Ici α₀) →
    BddAbove ((fun τ => |f₂ τ|) '' Set.Ici α₀) → ContinuousOn (N₂ f₂) (Set.Ici α₀)
  L1_bounds : ∀ α₀ ∈ Set.Icc αmin αmax, ∀ f₁ : ℝ → ℝ, ContinuousOn f₁ (Set.Icc 0 α₀) →
    ∀ η ∈ Set.Ioc 0 α₀, c.L1m * η ^ (-c.μ) ≤ L₁ f₁ η ∧ L₁ f₁ η ≤ c.L1M * η ^ (-c.μ)
  N1_bounds : ∀ α₀ ∈ Set.Icc αmin αmax, ∀ f₁ : ℝ → ℝ, ContinuousOn f₁ (Set.Icc 0 α₀) →
    ∀ η ∈ Set.Ioc 0 α₀, c.N1m * η ^ (-c.ν) ≤ N₁ f₁ η ∧ N₁ f₁ η ≤ c.N1M * η ^ (-c.ν)
  L2_bounds : ∀ α₀ ∈ Set.Icc αmin αmax, ∀ f₂ : ℝ → ℝ, ContinuousOn f₂ (Set.Ici α₀) →
    BddAbove ((fun τ => |f₂ τ|) '' Set.Ici α₀) →
    ∀ ξ ∈ Set.Ici α₀, c.L2m * ξ ^ c.β ≤ L₂ f₂ ξ ∧ L₂ f₂ ξ ≤ c.L2M * ξ ^ c.β
  N2_bounds : ∀ α₀ ∈ Set.Icc αmin αmax, ∀ f₂ : ℝ → ℝ, ContinuousOn f₂ (Set.Ici α₀) →
    BddAbove ((fun τ => |f₂ τ|) '' Set.Ici α₀) →
    ∀ ξ ∈ Set.Ici α₀, c.N2m * ξ ^ c.σ ≤ N₂ f₂ ξ ∧ N₂ f₂ ξ ≤ c.N2M * ξ ^ c.σ
  L1_lip : ∀ α₀ ∈ Set.Icc αmin αmax, ∀ f₁ g₁ : ℝ → ℝ,
    ContinuousOn f₁ (Set.Icc 0 α₀) → ContinuousOn g₁ (Set.Icc 0 α₀) →
    ∀ η ∈ Set.Ioc 0 α₀,
      |L₁ f₁ η - L₁ g₁ η| ≤ c.L1Bar * sSup ((fun τ => |f₁ τ - g₁ τ|) '' Set.Icc 0 α₀)
  N1_lip : ∀ α₀ ∈ Set.Icc αmin αmax, ∀ f₁ g₁ : ℝ → ℝ,
    ContinuousOn f₁ (Set.Icc 0 α₀) → ContinuousOn g₁ (Set.Icc 0 α₀) →
    ∀ η ∈ Set.Ioc 0 α₀,
      |N₁ f₁ η - N₁ g₁ η| ≤ c.N1Bar * sSup ((fun τ => |f₁ τ - g₁ τ|) '' Set.Icc 0 α₀)
  L2_lip : ∀ α₀ ∈ Set.Icc αmin αmax, ∀ f₂ g₂ : ℝ → ℝ,
    ContinuousOn f₂ (Set.Ici α₀) → ContinuousOn g₂ (Set.Ici α₀) →
    BddAbove ((fun τ => |f₂ τ|) '' Set.Ici α₀) →
    BddAbove ((fun τ => |g₂ τ|) '' Set.Ici α₀) →
    ∀ ξ ∈ Set.Ici α₀,
      |L₂ f₂ ξ - L₂ g₂ ξ| ≤ c.L2Bar * sSup ((fun τ => |f₂ τ - g₂ τ|) '' Set.Ici α₀)
  N2_lip : ∀ α₀ ∈ Set.Icc αmin αmax, ∀ f₂ g₂ : ℝ → ℝ,
    ContinuousOn f₂ (Set.Ici α₀) → ContinuousOn g₂ (Set.Ici α₀) →
    BddAbove ((fun τ => |f₂ τ|) '' Set.Ici α₀) →
    BddAbove ((fun τ => |g₂ τ|) '' Set.Ici α₀) →
    ∀ ξ ∈ Set.Ici α₀,
      |N₂ f₂ ξ - N₂ g₂ ξ| ≤ c.N2Bar * sSup ((fun τ => |f₂ τ - g₂ τ|) '' Set.Ici α₀)

/-- `HasIntervalBounds` implies `HasFixedAlphaBounds` at every `α₀ ∈ [αmin, αmax]` with `0 < α₀`. -/
theorem HasIntervalBounds.toFixed {c : GrowthExponents} {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ}
    {αmin αmax α₀ : ℝ} (h : HasIntervalBounds c L₁ N₁ L₂ N₂ αmin αmax)
    (hmem : α₀ ∈ Set.Icc αmin αmax) (hα₀ : 0 < α₀) :
    HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀ := by
  have hc1 : ∀ f₁ : C0 α₀, ContinuousOn (Set.IccExtend hα₀.le f₁) (Set.Icc 0 α₀) := by
    intro f₁
    have hp : Continuous (Set.projIcc (0 : ℝ) α₀ hα₀.le) :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
    exact (f₁.continuous.comp hp).continuousOn
  have hc2 : ∀ f₂ : Cb α₀, ContinuousOn (Set.IciExtend f₂) (Set.Ici α₀) := by
    intro f₂
    have hp : Continuous (Set.projIci α₀) :=
      Continuous.subtype_mk (continuous_const.max continuous_id) _
    exact (f₂.continuous.comp hp).continuousOn
  have hbdd1 : ∀ f₂ : Cb α₀,
      BddAbove ((fun τ => |Set.IciExtend f₂ τ|) '' Set.Ici α₀) := by
    intro f₂
    refine ⟨‖f₂‖, ?_⟩
    rintro y ⟨τ, _, rfl⟩
    dsimp only
    rw [Set.IciExtend_apply, ← Real.norm_eq_abs]
    exact BoundedContinuousFunction.norm_coe_le_norm f₂ _
  have hsSup1 : ∀ f₁ f₁' : C0 α₀,
      sSup ((fun τ => |Set.IccExtend hα₀.le f₁ τ - Set.IccExtend hα₀.le f₁' τ|) ''
        Set.Icc 0 α₀) ≤ dist f₁ f₁' := by
    intro f₁ f₁'
    refine csSup_le ⟨_, ⟨0, Set.left_mem_Icc.2 hα₀.le, rfl⟩⟩ ?_
    rintro y ⟨τ, hτ, rfl⟩
    dsimp only
    rw [Set.IccExtend_of_mem hα₀.le f₁ hτ, Set.IccExtend_of_mem hα₀.le f₁' hτ, ← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  have hmem2 : ∀ f₂ f₂' : Cb α₀, ∀ y ∈ (fun τ => |Set.IciExtend f₂ τ - Set.IciExtend f₂' τ|) ''
      Set.Ici α₀, y ≤ dist f₂ f₂' := by
    intro f₂ f₂' y hy
    rcases hy with ⟨τ, hτ, rfl⟩
    dsimp only
    rw [Set.IciExtend_of_mem f₂ hτ, Set.IciExtend_of_mem f₂' hτ, ← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  have hsSup2 : ∀ f₂ f₂' : Cb α₀,
      sSup ((fun τ => |Set.IciExtend f₂ τ - Set.IciExtend f₂' τ|) '' Set.Ici α₀) ≤
        dist f₂ f₂' :=
    fun f₂ f₂' => csSup_le ⟨_, ⟨α₀, le_rfl, rfl⟩⟩ (hmem2 f₂ f₂')
  exact
    { L1_cont := fun f₁ => h.L1_cont α₀ hmem _ (hc1 f₁)
      N1_cont := fun f₁ => h.N1_cont α₀ hmem _ (hc1 f₁)
      L2_cont := fun f₂ _ => h.L2_cont α₀ hmem _ (hc2 f₂) (hbdd1 f₂)
      N2_cont := fun f₂ _ => h.N2_cont α₀ hmem _ (hc2 f₂) (hbdd1 f₂)
      L1_bounds := fun f₁ => h.L1_bounds α₀ hmem _ (hc1 f₁)
      N1_bounds := fun f₁ => h.N1_bounds α₀ hmem _ (hc1 f₁)
      L2_bounds := fun f₂ _ => h.L2_bounds α₀ hmem _ (hc2 f₂) (hbdd1 f₂)
      N2_bounds := fun f₂ _ => h.N2_bounds α₀ hmem _ (hc2 f₂) (hbdd1 f₂)
      L1_lip := fun f₁ f₁' η hη => (h.L1_lip α₀ hmem _ _ (hc1 f₁) (hc1 f₁') η hη).trans
        (mul_le_mul_of_nonneg_left (hsSup1 f₁ f₁') c.L1Bar_nonneg)
      N1_lip := fun f₁ f₁' η hη => (h.N1_lip α₀ hmem _ _ (hc1 f₁) (hc1 f₁') η hη).trans
        (mul_le_mul_of_nonneg_left (hsSup1 f₁ f₁') c.N1Bar_nonneg)
      L2_lip := fun f₂ _ f₂' _ ξ hξ =>
        (h.L2_lip α₀ hmem _ _ (hc2 f₂) (hc2 f₂') (hbdd1 f₂) (hbdd1 f₂') ξ hξ).trans
          (mul_le_mul_of_nonneg_left (hsSup2 f₂ f₂') c.L2Bar_nonneg)
      N2_lip := fun f₂ _ f₂' _ ξ hξ =>
        (h.N2_lip α₀ hmem _ _ (hc2 f₂) (hc2 f₂') (hbdd1 f₂) (hbdd1 f₂') ξ hξ).trans
          (mul_le_mul_of_nonneg_left (hsSup2 f₂ f₂') c.N2Bar_nonneg) }

/-- Liquid-phase exponential integrating factor `E₁(0, η, f₁)` (`e29`). -/
noncomputable def E1 (L₁ N₁ : (ℝ → ℝ) → ℝ → ℝ) (a α₀ η : ℝ) (f₁ : ℝ → ℝ) : ℝ :=
  Real.exp (-α₀ * a * ∫ s in (0 : ℝ)..η, N₁ f₁ s / L₁ f₁ s)

theorem E1_def (L₁ N₁ : (ℝ → ℝ) → ℝ → ℝ) (a α₀ η : ℝ) (f₁ : ℝ → ℝ) :
    E1 L₁ N₁ a α₀ η f₁ = Real.exp (-α₀ * a * ∫ s in (0 : ℝ)..η, N₁ f₁ s / L₁ f₁ s) := by
  unfold E1; rfl

@[simp]
theorem E1_zero (L₁ N₁ : (ℝ → ℝ) → ℝ → ℝ) (a α₀ : ℝ) (f₁ : ℝ → ℝ) :
    E1 L₁ N₁ a α₀ 0 f₁ = 1 := by
  simp [E1]

theorem E1_pos (L₁ N₁ : (ℝ → ℝ) → ℝ → ℝ) (a α₀ η : ℝ) (f₁ : ℝ → ℝ) :
    0 < E1 L₁ N₁ a α₀ η f₁ := by
  unfold E1; exact Real.exp_pos _

/-- Liquid-phase integral `F₁(0, η, f₁)` (`e27`). -/
noncomputable def F1 (L₁ N₁ : (ℝ → ℝ) → ℝ → ℝ) (a α₀ η : ℝ) (f₁ : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..η, E1 L₁ N₁ a α₀ s f₁ / (s * L₁ f₁ s)

theorem F1_def (L₁ N₁ : (ℝ → ℝ) → ℝ → ℝ) (a α₀ η : ℝ) (f₁ : ℝ → ℝ) :
    F1 L₁ N₁ a α₀ η f₁ = ∫ s in (0 : ℝ)..η, E1 L₁ N₁ a α₀ s f₁ / (s * L₁ f₁ s) := by
  unfold F1; rfl

@[simp]
theorem F1_zero (L₁ N₁ : (ℝ → ℝ) → ℝ → ℝ) (a α₀ : ℝ) (f₁ : ℝ → ℝ) :
    F1 L₁ N₁ a α₀ 0 f₁ = 0 := by
  simp [F1]

/-- Solid-phase exponential integrating factor `E₂(α₀, ξ, f₂)` (`e30`). -/
noncomputable def E2 (L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ) (a α₀ ξ : ℝ) (f₂ : ℝ → ℝ) : ℝ :=
  Real.exp (-α₀ * a * ∫ s in α₀..ξ, N₂ f₂ s / L₂ f₂ s)

theorem E2_def (L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ) (a α₀ ξ : ℝ) (f₂ : ℝ → ℝ) :
    E2 L₂ N₂ a α₀ ξ f₂ = Real.exp (-α₀ * a * ∫ s in α₀..ξ, N₂ f₂ s / L₂ f₂ s) := by
  unfold E2; rfl

@[simp]
theorem E2_self (L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ) (a α₀ : ℝ) (f₂ : ℝ → ℝ) :
    E2 L₂ N₂ a α₀ α₀ f₂ = 1 := by
  simp [E2]

theorem E2_pos (L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ) (a α₀ ξ : ℝ) (f₂ : ℝ → ℝ) :
    0 < E2 L₂ N₂ a α₀ ξ f₂ := by
  unfold E2; exact Real.exp_pos _

/-- Solid-phase finite integral `F₂(α₀, ξ, f₂)` (`e28`). -/
noncomputable def F2 (L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ) (a α₀ ξ : ℝ) (f₂ : ℝ → ℝ) : ℝ :=
  ∫ s in α₀..ξ, E2 L₂ N₂ a α₀ s f₂ / (s * L₂ f₂ s)

theorem F2_def (L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ) (a α₀ ξ : ℝ) (f₂ : ℝ → ℝ) :
    F2 L₂ N₂ a α₀ ξ f₂ = ∫ s in α₀..ξ, E2 L₂ N₂ a α₀ s f₂ / (s * L₂ f₂ s) := by
  unfold F2; rfl

@[simp]
theorem F2_self (L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ) (a α₀ : ℝ) (f₂ : ℝ → ℝ) :
    F2 L₂ N₂ a α₀ α₀ f₂ = 0 := by
  simp [F2]

/-- Solid-phase improper integral `F₂(α₀, +∞, f₂)` over `(α₀, +∞)` (`e26`, `e28`). -/
noncomputable def F2Inf (L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ) (a α₀ : ℝ) (f₂ : ℝ → ℝ) : ℝ :=
  ∫ s in Set.Ioi α₀, E2 L₂ N₂ a α₀ s f₂ / (s * L₂ f₂ s)

theorem F2Inf_def (L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ) (a α₀ : ℝ) (f₂ : ℝ → ℝ) :
    F2Inf L₂ N₂ a α₀ f₂ = ∫ s in Set.Ioi α₀, E2 L₂ N₂ a α₀ s f₂ / (s * L₂ f₂ s) := by
  unfold F2Inf; rfl

/-- Lipschitz constant `Ē₁(α₀)` for `E₁` (`e53`). -/
noncomputable def E1Bar (c : GrowthExponents) (a α₀ : ℝ) : ℝ :=
  (α₀ * a / c.L1m) *
    (c.N1Bar * α₀ ^ (c.μ + 1) / (c.μ + 1) +
      (c.L1Bar * c.N1M / c.L1m) * α₀ ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1))

theorem E1Bar_def (c : GrowthExponents) (a α₀ : ℝ) :
    E1Bar c a α₀ = (α₀ * a / c.L1m) *
      (c.N1Bar * α₀ ^ (c.μ + 1) / (c.μ + 1) +
        (c.L1Bar * c.N1M / c.L1m) * α₀ ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1)) := by
  unfold E1Bar; rfl

/-- Lipschitz constant `F̄₁(α₀)` for `F₁` (`e55`). -/
noncomputable def F1Bar (c : GrowthExponents) (a α₀ : ℝ) : ℝ :=
  (α₀ * a / c.L1m ^ 2) *
      (c.N1Bar * α₀ ^ (2 * c.μ + 1) / ((c.μ + 1) * (2 * c.μ + 1)) +
        (c.L1Bar * c.N1M / c.L1m) * α₀ ^ (3 * c.μ - c.ν + 1) /
          ((2 * c.μ - c.ν + 1) * (3 * c.μ - c.ν + 1))) +
    (c.L1Bar / c.L1m ^ 2) * (α₀ ^ (2 * c.μ) / (2 * c.μ))

theorem F1Bar_def (c : GrowthExponents) (a α₀ : ℝ) :
    F1Bar c a α₀ = (α₀ * a / c.L1m ^ 2) *
        (c.N1Bar * α₀ ^ (2 * c.μ + 1) / ((c.μ + 1) * (2 * c.μ + 1)) +
          (c.L1Bar * c.N1M / c.L1m) * α₀ ^ (3 * c.μ - c.ν + 1) /
            ((2 * c.μ - c.ν + 1) * (3 * c.μ - c.ν + 1))) +
      (c.L1Bar / c.L1m ^ 2) * (α₀ ^ (2 * c.μ) / (2 * c.μ)) := by
  unfold F1Bar; rfl

/-- Lipschitz constant `Ē₂(α₀)` for `E₂` (`e54`). -/
noncomputable def E2Bar (c : GrowthExponents) (a α₀ : ℝ) : ℝ :=
  (α₀ * a / c.L2m) *
    (c.N2Bar / (c.β - 1) / α₀ ^ (c.β - 1) +
      (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) / α₀ ^ (2 * c.β - c.σ - 1))

theorem E2Bar_def (c : GrowthExponents) (a α₀ : ℝ) :
    E2Bar c a α₀ = (α₀ * a / c.L2m) *
      (c.N2Bar / (c.β - 1) / α₀ ^ (c.β - 1) +
        (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) / α₀ ^ (2 * c.β - c.σ - 1)) := by
  unfold E2Bar; rfl

/-- Lipschitz constant `F̄₂(α₀)` for `F₂` (`e56`). -/
noncomputable def F2Bar (c : GrowthExponents) (a α₀ : ℝ) : ℝ :=
  (α₀ * a / (c.β * c.L2m ^ 2)) *
      (c.N2Bar / (c.β - 1) / α₀ ^ (c.β - 1) +
        (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) / α₀ ^ (2 * c.β - c.σ - 1)) /
      α₀ ^ c.β +
    c.L2Bar / (2 * c.β * c.L2m ^ 2) / α₀ ^ (2 * c.β)

theorem F2Bar_def (c : GrowthExponents) (a α₀ : ℝ) :
    F2Bar c a α₀ = (α₀ * a / (c.β * c.L2m ^ 2)) *
        (c.N2Bar / (c.β - 1) / α₀ ^ (c.β - 1) +
          (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) / α₀ ^ (2 * c.β - c.σ - 1)) /
        α₀ ^ c.β +
      c.L2Bar / (2 * c.β * c.L2m ^ 2) / α₀ ^ (2 * c.β) := by
  unfold F2Bar; rfl

/-- Contraction bound `φ(α₀) = 2 D^* F̄₁(α₀)` for `U^{α₀}` (`e56`). -/
noncomputable def phi (tc : ThermalConstants) (c : GrowthExponents) (α₀ : ℝ) : ℝ :=
  2 * tc.DStar * F1Bar c tc.a α₀

theorem phi_def (tc : ThermalConstants) (c : GrowthExponents) (α₀ : ℝ) :
    phi tc c α₀ = 2 * tc.DStar * F1Bar c tc.a α₀ := by
  unfold phi; rfl

/-- Contraction bound `φ̂(α₀)` for `W^{α₀}` (`e57`). -/
noncomputable def phiHat (tc : ThermalConstants) (c : GrowthExponents) (α₀ : ℝ) : ℝ :=
  2 * c.L2M * α₀ ^ c.β * c.β * F2Bar c tc.a α₀ *
    Real.exp (tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1))) / α₀ ^ (c.β - (c.σ + 2)))

theorem phiHat_def (tc : ThermalConstants) (c : GrowthExponents) (α₀ : ℝ) :
    phiHat tc c α₀ = 2 * c.L2M * α₀ ^ c.β * c.β * F2Bar c tc.a α₀ *
      Real.exp (tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1))) / α₀ ^ (c.β - (c.σ + 2))) := by
  unfold phiHat; rfl

/-- Interface heat-balance operator `Φ(α₀, f₁, f₂)` (`eq61`). -/
noncomputable def Phi (tc : ThermalConstants) (L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ) (α₀ : ℝ)
    (f₁ f₂ : ℝ → ℝ) : ℝ :=
  tc.DStar * E1 L₁ N₁ tc.a α₀ α₀ f₁ - 1 / F2Inf L₂ N₂ tc.a α₀ f₂

theorem Phi_def (tc : ThermalConstants) (L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ) (α₀ : ℝ)
    (f₁ f₂ : ℝ → ℝ) :
    Phi tc L₁ N₁ L₂ N₂ α₀ f₁ f₂ =
      tc.DStar * E1 L₁ N₁ tc.a α₀ α₀ f₁ - 1 / F2Inf L₂ N₂ tc.a α₀ f₂ := by
  unfold Phi; rfl

/-- Original lower bound `Φ₁` stated in `BoBrKhNa-ArXiv-6-11-23.tex` (`ePhi1`),
which omits `α₀ ^ (μ - ν) / (μ - ν + 1)` in the `exp` argument. -/
noncomputable def Phi1Paper (tc : ThermalConstants) (c : GrowthExponents) (α₀ : ℝ) : ℝ :=
  tc.DStar * Real.exp (-(α₀ ^ 2 * tc.a * c.N1M / c.L1m)) -
    c.L2M * c.β * α₀ ^ c.β *
      Real.exp (tc.a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / α₀ ^ (c.β - c.σ - 2))

theorem Phi1Paper_def (tc : ThermalConstants) (c : GrowthExponents) (α₀ : ℝ) :
    Phi1Paper tc c α₀ =
      tc.DStar * Real.exp (-(α₀ ^ 2 * tc.a * c.N1M / c.L1m)) -
        c.L2M * c.β * α₀ ^ c.β *
          Real.exp (tc.a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / α₀ ^ (c.β - c.σ - 2)) := by
  unfold Phi1Paper; rfl

/-- Original upper bound `Φ₂` stated in `BoBrKhNa-ArXiv-6-11-23.tex` (`ePhi2`),
which omits `α₀ ^ (μ - ν) / (μ - ν + 1)` in the `exp` argument. -/
noncomputable def Phi2Paper (tc : ThermalConstants) (c : GrowthExponents) (α₀ : ℝ) : ℝ :=
  tc.DStar * Real.exp (-(α₀ ^ 2 * tc.a * c.N1m / c.L1M))

theorem Phi2Paper_def (tc : ThermalConstants) (c : GrowthExponents) (α₀ : ℝ) :
    Phi2Paper tc c α₀ = tc.DStar * Real.exp (-(α₀ ^ 2 * tc.a * c.N1m / c.L1M)) := by
  unfold Phi2Paper; rfl

/-- Corrected sharp lower bound `Φ₁(α₀)` for `Φ(α₀, f₁, f₂)` (`lemCotasPhi`). -/
noncomputable def Phi1 (tc : ThermalConstants) (c : GrowthExponents) (α₀ : ℝ) : ℝ :=
  tc.DStar * Real.exp (-(tc.a * c.N1M / c.L1m * α₀ ^ (c.μ - c.ν + 2) / (c.μ - c.ν + 1))) -
    c.L2M * c.β * α₀ ^ c.β *
      Real.exp (tc.a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / α₀ ^ (c.β - c.σ - 2))

theorem Phi1_def (tc : ThermalConstants) (c : GrowthExponents) (α₀ : ℝ) :
    Phi1 tc c α₀ =
      tc.DStar * Real.exp (-(tc.a * c.N1M / c.L1m * α₀ ^ (c.μ - c.ν + 2) / (c.μ - c.ν + 1))) -
        c.L2M * c.β * α₀ ^ c.β *
          Real.exp (tc.a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / α₀ ^ (c.β - c.σ - 2)) := by
  unfold Phi1; rfl

/-- Corrected sharp upper bound `Φ₂(α₀)` for `Φ(α₀, f₁, f₂)` (`lemCotasPhi`). -/
noncomputable def Phi2 (tc : ThermalConstants) (c : GrowthExponents) (α₀ : ℝ) : ℝ :=
  tc.DStar * Real.exp (-(tc.a * c.N1m / c.L1M * α₀ ^ (c.μ - c.ν + 2) / (c.μ - c.ν + 1)))

theorem Phi2_def (tc : ThermalConstants) (c : GrowthExponents) (α₀ : ℝ) :
    Phi2 tc c α₀ =
      tc.DStar * Real.exp (-(tc.a * c.N1m / c.L1M * α₀ ^ (c.μ - c.ν + 2) / (c.μ - c.ν + 1))) := by
  unfold Phi2; rfl

end Papers.arxiv_2311_03086

end
