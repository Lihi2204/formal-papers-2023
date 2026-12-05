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

public import Papers.arxiv_2311_03086.CrossAlphaBounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Solid-Phase Cross-`α₀` Estimates and Lipschitz Continuity of `Φ`

Cross-`α₀` bounds for `E₂`, `F₂`, `F₂Inf`, `f₂^{α₀}`, and `1 / F₂(α₀, +∞, f₂^{α₀})` on compact
subintervals `[αmin, αmax] ⊆ (alpha01, alpha02)`, yielding explicit Lipschitz continuity of the
interface heat-balance function `α₀ ↦ Φ(α₀, f₁^{α₀}, f₂^{α₀})`.

## Main declarations

* `f2Sol_cross_lip`: Uniform cross-`α₀` Lipschitz estimate for `f₂^{α₀}` on `[α₀', +∞)`.
* `inv_F2Inf_sol_cross_lip`: Repaired cross-`α₀` bound `H₂ ≤ B₂* |α₀ - α₀'|`.
* `Phi_sol_lip_on_Icc`: Explicit Lipschitz constant `D^* B₁* + B₂*` for `Φ` on `[αmin, αmax]`.

## Source correspondence

Supports the corrected proofs of Section 3.2, Theorems 2 and 3
of `BoBrKhNa-ArXiv-6-11-23.tex` (`arXiv:2311.03086v1`).

## Formalization notes

See `Papers/arxiv_2311_03086/README.md#formalization-notes` (`A2 < 1` contradiction and repaired
`B2Sharp`).
-/

public section

namespace Papers.arxiv_2311_03086

open Filter MeasureTheory Set

open scoped BoundedContinuousFunction Topology

section Helpers

private theorem intervalIntegrable_pos_rpow {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ => s ^ r) volume a b := by
  refine intervalIntegral.intervalIntegrable_rpow (Or.inr fun hmem => ?_)
  rw [Set.uIcc_of_le hab] at hmem
  linarith [hmem.1]

private theorem integral_pos_rpow_of_lt {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hr : r < -1) :
    ∫ s in a..b, s ^ r = (1 / a ^ (-(r + 1)) - 1 / b ^ (-(r + 1))) / (-(r + 1)) := by
  have hnot : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]; intro hmem; linarith [hmem.1]
  rw [integral_rpow (Or.inr ⟨hr.ne, hnot⟩)]
  have hb := lt_of_lt_of_le ha hab
  have h1 : a ^ (r + 1) = 1 / a ^ (-(r + 1)) := by rw [one_div, ← Real.rpow_neg ha.le, neg_neg]
  have h2 : b ^ (r + 1) = 1 / b ^ (-(r + 1)) := by rw [one_div, ← Real.rpow_neg hb.le, neg_neg]
  rw [h1, h2]
  have hne : -(r + 1) ≠ 0 := by linarith
  field_simp [hne]
  ring

private theorem continuousOn_IccExtend {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (f₁ : C0 α₀) :
    ContinuousOn (Set.IccExtend hα₀ f₁) (Set.Icc 0 α₀) := by
  have hp : Continuous (Set.projIcc (0 : ℝ) α₀ hα₀) :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  exact (f₁.continuous.comp hp).continuousOn

private theorem continuousOn_IciExtend {α₀ : ℝ} (f₂ : Cb α₀) :
    ContinuousOn (Set.IciExtend f₂) (Set.Ici α₀) := by
  have hp : Continuous (Set.projIci α₀) :=
    Continuous.subtype_mk (continuous_const.max continuous_id) _
  exact (f₂.continuous.comp hp).continuousOn

private theorem bddAbove_abs_IciExtend {α₀ : ℝ} (f₂ : Cb α₀) (ξ₀ : ℝ) :
    BddAbove ((fun τ => |Set.IciExtend f₂ τ|) '' Set.Ici ξ₀) := by
  refine ⟨‖f₂‖, ?_⟩
  rintro y ⟨τ, _, rfl⟩
  dsimp only
  rw [Set.IciExtend_apply, ← Real.norm_eq_abs]
  exact BoundedContinuousFunction.norm_coe_le_norm f₂ _

private theorem bddAbove_abs_sub_IciExtend {α₀ α₀' : ℝ} (f₂ : Cb α₀) (g₂ : Cb α₀') (ξ₀ : ℝ) :
    BddAbove ((fun τ => |Set.IciExtend f₂ τ - Set.IciExtend g₂ τ|) '' Set.Ici ξ₀) := by
  refine ⟨‖f₂‖ + ‖g₂‖, ?_⟩
  rintro y ⟨τ, _, rfl⟩
  have h1 : |Set.IciExtend f₂ τ| ≤ ‖f₂‖ := by
    rw [Set.IciExtend_apply, ← Real.norm_eq_abs]
    exact BoundedContinuousFunction.norm_coe_le_norm f₂ _
  have h2 : |Set.IciExtend g₂ τ| ≤ ‖g₂‖ := by
    rw [Set.IciExtend_apply, ← Real.norm_eq_abs]
    exact BoundedContinuousFunction.norm_coe_le_norm g₂ _
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private theorem E2_le_one_of_raw {c : GrowthExponents} {L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ} {a α₀ : ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ)
    {s : ℝ} (hs : α₀ ≤ s) :
    E2 L₂ N₂ a α₀ s f₂ ≤ 1 := by
  refine (E2_bounds_of_raw ha hα₀ f₂ hLcont hNcont hL hN hs).2.trans (Real.exp_le_one_iff.2 ?_)
  have hsub : 0 ≤ 1 / α₀ ^ (c.β - c.σ - 1) - 1 / s ^ (c.β - c.σ - 1) := by
    have := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hα₀ (c.β - c.σ - 1))
      (Real.rpow_le_rpow hα₀.le hs (by linarith [c.σ_add_two_lt_β]))
    linarith
  have hcoef : 0 ≤ α₀ * a / (c.β - c.σ - 1) * (c.N2m / c.L2M) :=
    mul_nonneg (div_nonneg (mul_nonneg hα₀.le ha.le) (by linarith [c.σ_add_two_lt_β]))
      (div_nonneg c.N2m_pos.le c.L2M_pos.le)
  linarith [mul_nonneg hcoef hsub]

end Helpers

section SolidCrossAlpha

variable {c : GrowthExponents} {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ}

private theorem N2_div_L2_lip_pt {a α₀' : ℝ} (ha : 0 < a) (hα₀' : 0 < α₀') (f₂ g₂ : ℝ → ℝ)
    (hLf : ContinuousOn (L₂ f₂) (Set.Ici α₀')) (hNf : ContinuousOn (N₂ f₂) (Set.Ici α₀'))
    (hLg : ContinuousOn (L₂ g₂) (Set.Ici α₀')) (hNg : ContinuousOn (N₂ g₂) (Set.Ici α₀'))
    (hLfb : ∀ s ∈ Set.Ici α₀', c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hNfb : ∀ s ∈ Set.Ici α₀', c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ)
    (hLgb : ∀ s ∈ Set.Ici α₀', c.L2m * s ^ c.β ≤ L₂ g₂ s ∧ L₂ g₂ s ≤ c.L2M * s ^ c.β)
    (hNgb : ∀ s ∈ Set.Ici α₀', c.N2m * s ^ c.σ ≤ N₂ g₂ s ∧ N₂ g₂ s ≤ c.N2M * s ^ c.σ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hLlip : ∀ s ∈ Set.Ici α₀', |L₂ f₂ s - L₂ g₂ s| ≤ c.L2Bar * δ)
    (hNlip : ∀ s ∈ Set.Ici α₀', |N₂ f₂ s - N₂ g₂ s| ≤ c.N2Bar * δ)
    {ξ : ℝ} (hξ : α₀' ≤ ξ) :
    α₀' * a * ∫ s in α₀'..ξ, |N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s| ≤ E2Bar c a α₀' * δ := by
  have hintf := intervalIntegrable_N2_div_L2 hα₀' f₂ hLf hNf hLfb hNfb hξ
  have hintg := intervalIntegrable_N2_div_L2 hα₀' g₂ hLg hNg hLgb hNgb hξ
  have hint_diff :
      IntervalIntegrable (fun s => |N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s|) volume α₀' ξ :=
    (hintf.sub hintg).abs
  have hr1 : -c.β < -1 := by linarith [c.two_lt_β]
  have hr2 : c.σ - 2 * c.β < -1 := by linarith [c.σ_add_two_lt_β, c.β_pos]
  have hmaj : IntervalIntegrable (fun s =>
      (c.N2Bar * δ / c.L2m) * s ^ (-c.β) +
        (c.L2Bar * δ * c.N2M / c.L2m ^ 2) * s ^ (c.σ - 2 * c.β)) volume α₀' ξ :=
    ((intervalIntegrable_pos_rpow hα₀' hξ).const_mul _).add
      ((intervalIntegrable_pos_rpow hα₀' hξ).const_mul _)
  have hpt : ∫ s in α₀'..ξ, |N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s| ≤
      ∫ s in α₀'..ξ,
        (c.N2Bar * δ / c.L2m) * s ^ (-c.β) +
          (c.L2Bar * δ * c.N2M / c.L2m ^ 2) * s ^ (c.σ - 2 * c.β) := by
    refine intervalIntegral.integral_mono_on hξ hint_diff hmaj fun s hs => ?_
    have hs0 := hα₀'.trans_le hs.1
    have hLfpos := lt_of_lt_of_le (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)) (hLfb s hs.1).1
    have hLgpos := lt_of_lt_of_le (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)) (hLgb s hs.1).1
    have hNg_nn : 0 ≤ N₂ g₂ s :=
      le_trans (mul_pos c.N2m_pos (Real.rpow_pos_of_pos hs0 _)).le (hNgb s hs.1).1
    have hdiff : N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s =
        (N₂ f₂ s - N₂ g₂ s) / L₂ f₂ s + N₂ g₂ s * (L₂ g₂ s - L₂ f₂ s) / (L₂ f₂ s * L₂ g₂ s) := by
      field_simp [hLfpos.ne', hLgpos.ne']; ring
    rw [hdiff]
    calc
      |(N₂ f₂ s - N₂ g₂ s) / L₂ f₂ s + N₂ g₂ s * (L₂ g₂ s - L₂ f₂ s) / (L₂ f₂ s * L₂ g₂ s)| ≤
          |N₂ f₂ s - N₂ g₂ s| / L₂ f₂ s +
            N₂ g₂ s * |L₂ f₂ s - L₂ g₂ s| / (L₂ f₂ s * L₂ g₂ s) := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_div, abs_of_pos hLfpos, abs_div, abs_mul, abs_of_nonneg hNg_nn,
          abs_sub_comm (L₂ g₂ s), abs_of_pos (mul_pos hLfpos hLgpos)]
      _ ≤ (c.N2Bar * δ) / (c.L2m * s ^ c.β) +
            (c.N2M * s ^ c.σ) * (c.L2Bar * δ) / ((c.L2m * s ^ c.β) * (c.L2m * s ^ c.β)) := by
        refine add_le_add ?_ ?_
        · exact div_le_div₀ (mul_nonneg c.N2Bar_nonneg hδ) (hNlip s hs.1)
            (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)) (hLfb s hs.1).1
        · exact div_le_div₀ (mul_nonneg (mul_nonneg c.N2M_pos.le (Real.rpow_nonneg hs0.le _))
            (mul_nonneg c.L2Bar_nonneg hδ))
            (mul_le_mul (hNgb s hs.1).2 (hLlip s hs.1)
              (abs_nonneg _) (mul_nonneg c.N2M_pos.le (Real.rpow_nonneg hs0.le _)))
            (mul_pos (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _))
              (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)))
            (mul_le_mul (hLfb s hs.1).1 (hLgb s hs.1).1
              (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)).le hLfpos.le)
      _ = (c.N2Bar * δ / c.L2m) * s ^ (-c.β) +
            (c.L2Bar * δ * c.N2M / c.L2m ^ 2) * s ^ (c.σ - 2 * c.β) := by
        rw [Real.rpow_neg hs0.le]
        have h2b : s ^ (c.σ - 2 * c.β) = s ^ c.σ / (s ^ c.β * s ^ c.β) := by
          rw [Real.rpow_sub hs0, show 2 * c.β = c.β + c.β by ring, Real.rpow_add hs0]
        rw [h2b]
        have hbet : s ^ c.β ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
        field_simp [hbet]
  have hneg1 : -(-c.β + 1) = c.β - 1 := by ring
  have hneg2 : -(c.σ - 2 * c.β + 1) = 2 * c.β - c.σ - 1 := by ring
  have h2 : ∫ s in α₀'..ξ, |N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s| ≤
      ((c.N2Bar / (c.L2m * (c.β - 1))) / α₀' ^ (c.β - 1) +
        (c.L2Bar * c.N2M / (c.L2m ^ 2 * (2 * c.β - c.σ - 1))) /
          α₀' ^ (2 * c.β - c.σ - 1)) * δ := by
    refine hpt.trans ?_
    rw [intervalIntegral.integral_add ((intervalIntegrable_pos_rpow hα₀' hξ).const_mul _)
      ((intervalIntegrable_pos_rpow hα₀' hξ).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pos_rpow_of_lt hα₀' hξ hr1, integral_pos_rpow_of_lt hα₀' hξ hr2, hneg1, hneg2]
    have hξ0 : 0 < ξ := hα₀'.trans_le hξ
    have hd1 : 1 / α₀' ^ (c.β - 1) - 1 / ξ ^ (c.β - 1) ≤ 1 / α₀' ^ (c.β - 1) := by
      have : 0 ≤ 1 / ξ ^ (c.β - 1) := one_div_nonneg.2 (Real.rpow_nonneg hξ0.le _)
      linarith
    have hd2 : 1 / α₀' ^ (2 * c.β - c.σ - 1) - 1 / ξ ^ (2 * c.β - c.σ - 1) ≤
        1 / α₀' ^ (2 * c.β - c.σ - 1) := by
      have : 0 ≤ 1 / ξ ^ (2 * c.β - c.σ - 1) := one_div_nonneg.2 (Real.rpow_nonneg hξ0.le _)
      linarith
    have hc1 : 0 ≤ c.N2Bar * δ / c.L2m / (c.β - 1) :=
      div_nonneg (div_nonneg (mul_nonneg c.N2Bar_nonneg hδ) c.L2m_pos.le)
        (by linarith [c.two_lt_β])
    have hc2 : 0 ≤ c.L2Bar * δ * c.N2M / c.L2m ^ 2 / (2 * c.β - c.σ - 1) :=
      div_nonneg (div_nonneg (mul_nonneg (mul_nonneg c.L2Bar_nonneg hδ) c.N2M_pos.le)
        (sq_nonneg _)) (by linarith [c.σ_add_two_lt_β, c.β_pos])
    have hL2m : c.L2m ≠ 0 := c.L2m_pos.ne'
    have hbm1 : c.β - 1 ≠ 0 := by linarith [c.two_lt_β]
    have h2bs : 2 * c.β - c.σ - 1 ≠ 0 := by linarith [c.σ_add_two_lt_β, c.β_pos]
    have ha1 : α₀' ^ (c.β - 1) ≠ 0 := (Real.rpow_pos_of_pos hα₀' _).ne'
    have ha2 : α₀' ^ (2 * c.β - c.σ - 1) ≠ 0 := (Real.rpow_pos_of_pos hα₀' _).ne'
    calc
      c.N2Bar * δ / c.L2m * ((1 / α₀' ^ (c.β - 1) - 1 / ξ ^ (c.β - 1)) / (c.β - 1)) +
          c.L2Bar * δ * c.N2M / c.L2m ^ 2 *
            ((1 / α₀' ^ (2 * c.β - c.σ - 1) - 1 / ξ ^ (2 * c.β - c.σ - 1)) /
              (2 * c.β - c.σ - 1)) =
          (c.N2Bar * δ / c.L2m / (c.β - 1)) * (1 / α₀' ^ (c.β - 1) - 1 / ξ ^ (c.β - 1)) +
            (c.L2Bar * δ * c.N2M / c.L2m ^ 2 / (2 * c.β - c.σ - 1)) *
              (1 / α₀' ^ (2 * c.β - c.σ - 1) - 1 / ξ ^ (2 * c.β - c.σ - 1)) := by
        field_simp [hL2m, hbm1, h2bs]
      _ ≤ (c.N2Bar * δ / c.L2m / (c.β - 1)) * (1 / α₀' ^ (c.β - 1)) +
            (c.L2Bar * δ * c.N2M / c.L2m ^ 2 / (2 * c.β - c.σ - 1)) *
              (1 / α₀' ^ (2 * c.β - c.σ - 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left hd1 hc1) (mul_le_mul_of_nonneg_left hd2 hc2)
      _ = ((c.N2Bar / (c.L2m * (c.β - 1))) / α₀' ^ (c.β - 1) +
            (c.L2Bar * c.N2M / (c.L2m ^ 2 * (2 * c.β - c.σ - 1))) /
              α₀' ^ (2 * c.β - c.σ - 1)) * δ := by
        field_simp [hL2m, hbm1, h2bs, ha1, ha2]
  calc
    α₀' * a * ∫ s in α₀'..ξ, |N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s| ≤
        α₀' * a * (((c.N2Bar / (c.L2m * (c.β - 1))) / α₀' ^ (c.β - 1) +
          (c.L2Bar * c.N2M / (c.L2m ^ 2 * (2 * c.β - c.σ - 1))) /
            α₀' ^ (2 * c.β - c.σ - 1)) * δ) :=
      mul_le_mul_of_nonneg_left h2 (mul_pos hα₀' ha).le
    _ = E2Bar c a α₀' * δ := by
      have hL2m : c.L2m ≠ 0 := c.L2m_pos.ne'
      have hbm1 : c.β - 1 ≠ 0 := by linarith [c.two_lt_β]
      have h2bs : 2 * c.β - c.σ - 1 ≠ 0 := by linarith [c.σ_add_two_lt_β, c.β_pos]
      have ha1 : α₀' ^ (c.β - 1) ≠ 0 := (Real.rpow_pos_of_pos hα₀' _).ne'
      have ha2 : α₀' ^ (2 * c.β - c.σ - 1) ≠ 0 := (Real.rpow_pos_of_pos hα₀' _).ne'
      rw [E2Bar_def]
      field_simp [hL2m, hbm1, h2bs, ha1, ha2]

/-- Pointwise cross-`α₀` difference bound on `E₂(α₀, ξ, f₂) - E₂(α₀', ξ, g₂)` for `ξ ≥ α₀'`. -/
private theorem E2_cross_pt (tc : ThermalConstants) {αmin αmax α₀ α₀' : ℝ}
    (hmin : 0 < αmin) (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ αmin αmax)
    (hmem₀ : α₀ ∈ Set.Icc αmin αmax) (hmem₁ : α₀' ∈ Set.Icc αmin αmax) (hα : α₀ ≤ α₀')
    (f₂ g₂ : ℝ → ℝ) (hf₂c : ContinuousOn f₂ (Set.Ici α₀))
    (hg₂c : ContinuousOn g₂ (Set.Ici α₀'))
    (hf₂b : BddAbove ((fun τ => |f₂ τ|) '' Set.Ici α₀))
    (hg₂b : BddAbove ((fun τ => |g₂ τ|) '' Set.Ici α₀'))
    (hbdd : BddAbove ((fun τ => |f₂ τ - g₂ τ|) '' Set.Ici α₀'))
    {ξ : ℝ} (hξ : α₀' ≤ ξ) :
    |E2 L₂ N₂ tc.a α₀ ξ f₂ - E2 L₂ N₂ tc.a α₀' ξ g₂| ≤
      E2Bar c tc.a α₀' * sSup ((fun τ => |f₂ τ - g₂ τ|) '' Set.Ici α₀') +
        crossE2Const tc c αmin * |α₀ - α₀'| := by
  have hα₀ : 0 < α₀ := hmin.trans_le hmem₀.1
  have hα₀' : 0 < α₀' := hmin.trans_le hmem₁.1
  have hf₂c1 : ContinuousOn f₂ (Set.Ici α₀') := hf₂c.mono (Set.Ici_subset_Ici.2 hα)
  have hf₂b1 : BddAbove ((fun τ => |f₂ τ|) '' Set.Ici α₀') :=
    hf₂b.mono (Set.image_mono (Set.Ici_subset_Ici.2 hα))
  have hLf0 := hInt.L2_cont α₀ hmem₀ f₂ hf₂c hf₂b
  have hNf0 := hInt.N2_cont α₀ hmem₀ f₂ hf₂c hf₂b
  have hLfb0 := hInt.L2_bounds α₀ hmem₀ f₂ hf₂c hf₂b
  have hNfb0 := hInt.N2_bounds α₀ hmem₀ f₂ hf₂c hf₂b
  have hLf1 := hInt.L2_cont α₀' hmem₁ f₂ hf₂c1 hf₂b1
  have hNf1 := hInt.N2_cont α₀' hmem₁ f₂ hf₂c1 hf₂b1
  have hLfb1 := hInt.L2_bounds α₀' hmem₁ f₂ hf₂c1 hf₂b1
  have hNfb1 := hInt.N2_bounds α₀' hmem₁ f₂ hf₂c1 hf₂b1
  have hLg1 := hInt.L2_cont α₀' hmem₁ g₂ hg₂c hg₂b
  have hNg1 := hInt.N2_cont α₀' hmem₁ g₂ hg₂c hg₂b
  have hLgb1 := hInt.L2_bounds α₀' hmem₁ g₂ hg₂c hg₂b
  have hNgb1 := hInt.N2_bounds α₀' hmem₁ g₂ hg₂c hg₂b
  have hint_f01 := intervalIntegrable_N2_div_L2 hα₀ f₂ hLf0 hNf0 hLfb0 hNfb0 hα
  have hint_f1x := intervalIntegrable_N2_div_L2 hα₀' f₂ hLf1 hNf1 hLfb1 hNfb1 hξ
  have hint_g1x := intervalIntegrable_N2_div_L2 hα₀' g₂ hLg1 hNg1 hLgb1 hNgb1 hξ
  set δ₂ := sSup ((fun τ => |f₂ τ - g₂ τ|) '' Set.Ici α₀')
  have hδ₂ : 0 ≤ δ₂ := le_trans (abs_nonneg (f₂ α₀' - g₂ α₀'))
    (le_csSup hbdd ⟨α₀', le_rfl, rfl⟩)
  have hnn_f : 0 ≤ α₀ * tc.a * ∫ s in α₀..ξ, N₂ f₂ s / L₂ f₂ s := by
    refine mul_nonneg (mul_nonneg hα₀.le tc.a_pos.le) ?_
    refine intervalIntegral.integral_nonneg (hα.trans hξ) fun s hs => ?_
    have hs0 := hα₀.trans_le hs.1
    exact div_nonneg (le_trans (mul_pos c.N2m_pos (Real.rpow_pos_of_pos hs0 _)).le
      (hNfb0 s hs.1).1) (le_trans (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)).le
      (hLfb0 s hs.1).1)
  have hnn_g : 0 ≤ α₀' * tc.a * ∫ s in α₀'..ξ, N₂ g₂ s / L₂ g₂ s := by
    refine mul_nonneg (mul_nonneg hα₀'.le tc.a_pos.le) ?_
    refine intervalIntegral.integral_nonneg hξ fun s hs => ?_
    have hs0 := hα₀'.trans_le hs.1
    exact div_nonneg (le_trans (mul_pos c.N2m_pos (Real.rpow_pos_of_pos hs0 _)).le
      (hNgb1 s hs.1).1) (le_trans (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)).le
      (hLgb1 s hs.1).1)
  have hnn_f01 : 0 ≤ ∫ s in α₀..α₀', N₂ f₂ s / L₂ f₂ s := by
    refine intervalIntegral.integral_nonneg hα fun s hs => ?_
    have hs0 := hα₀.trans_le hs.1
    exact div_nonneg (le_trans (mul_pos c.N2m_pos (Real.rpow_pos_of_pos hs0 _)).le
      (hNfb0 s hs.1).1) (le_trans (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)).le
      (hLfb0 s hs.1).1)
  have hnn_g1x : 0 ≤ ∫ s in α₀'..ξ, N₂ g₂ s / L₂ g₂ s := by
    refine intervalIntegral.integral_nonneg hξ fun s hs => ?_
    have hs0 := hα₀'.trans_le hs.1
    exact div_nonneg (le_trans (mul_pos c.N2m_pos (Real.rpow_pos_of_pos hs0 _)).le
      (hNgb1 s hs.1).1) (le_trans (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)).le
      (hLgb1 s hs.1).1)
  have hsplit_f : (∫ s in α₀..ξ, N₂ f₂ s / L₂ f₂ s) =
      (∫ s in α₀..α₀', N₂ f₂ s / L₂ f₂ s) + ∫ s in α₀'..ξ, N₂ f₂ s / L₂ f₂ s :=
    (intervalIntegral.integral_add_adjacent_intervals hint_f01 hint_f1x).symm
  have hsub_int : (∫ s in α₀'..ξ, N₂ f₂ s / L₂ f₂ s) - ∫ s in α₀'..ξ, N₂ g₂ s / L₂ g₂ s =
      ∫ s in α₀'..ξ, (N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s) :=
    (intervalIntegral.integral_sub hint_f1x hint_g1x).symm
  have halg : (α₀ * tc.a * ∫ s in α₀..ξ, N₂ f₂ s / L₂ f₂ s) -
        α₀' * tc.a * ∫ s in α₀'..ξ, N₂ g₂ s / L₂ g₂ s =
      (α₀ * tc.a * ∫ s in α₀..α₀', N₂ f₂ s / L₂ f₂ s) +
        (α₀ * tc.a * ∫ s in α₀'..ξ, (N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s)) +
        (α₀ - α₀') * tc.a * ∫ s in α₀'..ξ, N₂ g₂ s / L₂ g₂ s := by
    rw [hsplit_f, ← hsub_int]; ring
  have h1 : |E2 L₂ N₂ tc.a α₀ ξ f₂ - E2 L₂ N₂ tc.a α₀' ξ g₂| ≤
      (α₀ * tc.a * ∫ s in α₀..α₀', N₂ f₂ s / L₂ f₂ s) +
        (α₀ * tc.a * ∫ s in α₀'..ξ, |N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s|) +
        |α₀ - α₀'| * tc.a * ∫ s in α₀'..ξ, N₂ g₂ s / L₂ g₂ s := by
    calc
      |E2 L₂ N₂ tc.a α₀ ξ f₂ - E2 L₂ N₂ tc.a α₀' ξ g₂| =
          |Real.exp (-(α₀ * tc.a * ∫ s in α₀..ξ, N₂ f₂ s / L₂ f₂ s)) -
            Real.exp (-(α₀' * tc.a * ∫ s in α₀'..ξ, N₂ g₂ s / L₂ g₂ s))| := by
        rw [E2_def, E2_def]; simp only [neg_mul]
      _ ≤ |(α₀ * tc.a * ∫ s in α₀..ξ, N₂ f₂ s / L₂ f₂ s) -
            α₀' * tc.a * ∫ s in α₀'..ξ, N₂ g₂ s / L₂ g₂ s| :=
        abs_exp_neg_sub_exp_neg_le hnn_f hnn_g
      _ = |(α₀ * tc.a * ∫ s in α₀..α₀', N₂ f₂ s / L₂ f₂ s) +
            (α₀ * tc.a * ∫ s in α₀'..ξ, (N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s)) +
            (α₀ - α₀') * tc.a * ∫ s in α₀'..ξ, N₂ g₂ s / L₂ g₂ s| := by rw [halg]
      _ ≤ |(α₀ * tc.a * ∫ s in α₀..α₀', N₂ f₂ s / L₂ f₂ s) +
            (α₀ * tc.a * ∫ s in α₀'..ξ, (N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s))| +
            |(α₀ - α₀') * tc.a * ∫ s in α₀'..ξ, N₂ g₂ s / L₂ g₂ s| := abs_add_le _ _
      _ ≤ (|α₀ * tc.a * ∫ s in α₀..α₀', N₂ f₂ s / L₂ f₂ s| +
            |α₀ * tc.a * ∫ s in α₀'..ξ, (N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s)|) +
            |(α₀ - α₀') * tc.a * ∫ s in α₀'..ξ, N₂ g₂ s / L₂ g₂ s| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (α₀ * tc.a * ∫ s in α₀..α₀', N₂ f₂ s / L₂ f₂ s) +
            (α₀ * tc.a * ∫ s in α₀'..ξ, |N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s|) +
            |α₀ - α₀'| * tc.a * ∫ s in α₀'..ξ, N₂ g₂ s / L₂ g₂ s := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · rw [abs_of_nonneg (mul_nonneg (mul_nonneg hα₀.le tc.a_pos.le) hnn_f01)]
        · rw [abs_mul, abs_of_pos (mul_pos hα₀ tc.a_pos)]
          exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hξ)
            (mul_pos hα₀ tc.a_pos).le
        · rw [abs_mul, abs_mul, abs_of_pos tc.a_pos, abs_of_nonneg hnn_g1x]
  have hterm1 : α₀ * tc.a * ∫ s in α₀..α₀', N₂ f₂ s / L₂ f₂ s ≤
      tc.a * (c.N2M / c.L2m) * αmin ^ (c.σ - c.β + 1) * |α₀ - α₀'| := by
    have hint_le : ∫ s in α₀..α₀', N₂ f₂ s / L₂ f₂ s ≤
        ∫ _ in α₀..α₀', (c.N2M / c.L2m) * α₀ ^ (c.σ - c.β) := by
      refine intervalIntegral.integral_mono_on hα hint_f01 intervalIntegrable_const fun s hs => ?_
      have hs0 := hα₀.trans_le hs.1
      calc
        N₂ f₂ s / L₂ f₂ s ≤ (c.N2M * s ^ c.σ) / (c.L2m * s ^ c.β) :=
          div_le_div₀ (mul_nonneg c.N2M_pos.le (Real.rpow_nonneg hs0.le _)) (hNfb0 s hs.1).2
            (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)) (hLfb0 s hs.1).1
        _ = (c.N2M / c.L2m) * s ^ (c.σ - c.β) := by
          rw [mul_div_mul_comm, ← Real.rpow_sub hs0]
        _ ≤ (c.N2M / c.L2m) * α₀ ^ (c.σ - c.β) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg c.N2M_pos.le c.L2m_pos.le)
          exact Real.rpow_le_rpow_of_nonpos hα₀ hs.1 (by linarith [c.σ_add_two_lt_β])
    have hconst : ∫ _ in α₀..α₀', (c.N2M / c.L2m) * α₀ ^ (c.σ - c.β) =
        (c.N2M / c.L2m) * α₀ ^ (c.σ - c.β) * |α₀ - α₀'| := by
      rw [intervalIntegral.integral_const, smul_eq_mul, ← abs_of_nonneg (sub_nonneg.2 hα),
        abs_sub_comm]
      ring
    have hpow : α₀ * α₀ ^ (c.σ - c.β) = α₀ ^ (c.σ - c.β + 1) := by
      rw [add_comm (c.σ - c.β) 1, Real.rpow_add hα₀, Real.rpow_one]
    have hpow_min : α₀ ^ (c.σ - c.β + 1) ≤ αmin ^ (c.σ - c.β + 1) :=
      Real.rpow_le_rpow_of_nonpos hmin hmem₀.1 (by linarith [c.σ_add_two_lt_β])
    calc
      α₀ * tc.a * ∫ s in α₀..α₀', N₂ f₂ s / L₂ f₂ s ≤
          α₀ * tc.a * ((c.N2M / c.L2m) * α₀ ^ (c.σ - c.β) * |α₀ - α₀'|) :=
        mul_le_mul_of_nonneg_left (hint_le.trans_eq hconst) (mul_pos hα₀ tc.a_pos).le
      _ = tc.a * (c.N2M / c.L2m) * (α₀ * α₀ ^ (c.σ - c.β)) * |α₀ - α₀'| := by ring
      _ = tc.a * (c.N2M / c.L2m) * α₀ ^ (c.σ - c.β + 1) * |α₀ - α₀'| := by rw [hpow]
      _ ≤ tc.a * (c.N2M / c.L2m) * αmin ^ (c.σ - c.β + 1) * |α₀ - α₀'| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_min
            (mul_nonneg tc.a_pos.le (div_nonneg c.N2M_pos.le c.L2m_pos.le)))
          (abs_nonneg _)
  have hterm2 : α₀ * tc.a * ∫ s in α₀'..ξ, |N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s| ≤
      E2Bar c tc.a α₀' * δ₂ := by
    have hmul : α₀ * tc.a * ∫ s in α₀'..ξ, |N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s| ≤
        α₀' * tc.a * ∫ s in α₀'..ξ, |N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s| := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα tc.a_pos.le) ?_
      exact intervalIntegral.integral_nonneg hξ fun _ _ => abs_nonneg _
    exact hmul.trans (N2_div_L2_lip_pt tc.a_pos hα₀' f₂ g₂ hLf1 hNf1 hLg1 hNg1 hLfb1 hNfb1
      hLgb1 hNgb1 hδ₂ (hInt.L2_lip α₀' hmem₁ f₂ g₂ hf₂c1 hg₂c hf₂b1 hg₂b)
      (hInt.N2_lip α₀' hmem₁ f₂ g₂ hf₂c1 hg₂c hf₂b1 hg₂b) hξ)
  have hterm3 : |α₀ - α₀'| * tc.a * ∫ s in α₀'..ξ, N₂ g₂ s / L₂ g₂ s ≤
      tc.a * (c.N2M / c.L2m) * (1 / (c.β - c.σ - 1)) * αmin ^ (c.σ - c.β + 1) * |α₀ - α₀'| := by
    have hr : c.σ - c.β < -1 := by linarith [c.σ_add_two_lt_β]
    have hneg : -(c.σ - c.β + 1) = c.β - c.σ - 1 := by ring
    have hint_hi : IntervalIntegrable (fun s => (c.N2M / c.L2m) * s ^ (c.σ - c.β)) volume α₀' ξ :=
      (intervalIntegrable_pos_rpow hα₀' hξ).const_mul _
    have hint_le : ∫ s in α₀'..ξ, N₂ g₂ s / L₂ g₂ s ≤
        (c.N2M / c.L2m) * ((1 / α₀' ^ (c.β - c.σ - 1) - 1 / ξ ^ (c.β - c.σ - 1)) /
          (c.β - c.σ - 1)) := by
      rw [← hneg, ← integral_pos_rpow_of_lt hα₀' hξ hr, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hξ hint_g1x hint_hi fun s hs => ?_
      have hs0 := hα₀'.trans_le hs.1
      calc
        N₂ g₂ s / L₂ g₂ s ≤ (c.N2M * s ^ c.σ) / (c.L2m * s ^ c.β) :=
          div_le_div₀ (mul_nonneg c.N2M_pos.le (Real.rpow_nonneg hs0.le _)) (hNgb1 s hs.1).2
            (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)) (hLgb1 s hs.1).1
        _ = (c.N2M / c.L2m) * s ^ (c.σ - c.β) := by
          rw [mul_div_mul_comm, ← Real.rpow_sub hs0]
    have hξ0 : 0 < ξ := hα₀'.trans_le hξ
    have hdrop : 1 / α₀' ^ (c.β - c.σ - 1) - 1 / ξ ^ (c.β - c.σ - 1) ≤
        1 / α₀' ^ (c.β - c.σ - 1) := by
      have : 0 ≤ 1 / ξ ^ (c.β - c.σ - 1) := one_div_nonneg.2 (Real.rpow_nonneg hξ0.le _)
      linarith
    have hpow_eq : 1 / α₀' ^ (c.β - c.σ - 1) = α₀' ^ (c.σ - c.β + 1) := by
      rw [one_div, ← Real.rpow_neg hα₀'.le]; congr 1; ring
    have hpow_min : α₀' ^ (c.σ - c.β + 1) ≤ αmin ^ (c.σ - c.β + 1) :=
      Real.rpow_le_rpow_of_nonpos hmin hmem₁.1 (by linarith [c.σ_add_two_lt_β])
    have hc_int : ∫ s in α₀'..ξ, N₂ g₂ s / L₂ g₂ s ≤
        (c.N2M / c.L2m) * (1 / (c.β - c.σ - 1)) * αmin ^ (c.σ - c.β + 1) := by
      calc
        ∫ s in α₀'..ξ, N₂ g₂ s / L₂ g₂ s ≤
            (c.N2M / c.L2m) * ((1 / α₀' ^ (c.β - c.σ - 1) - 1 / ξ ^ (c.β - c.σ - 1)) /
              (c.β - c.σ - 1)) := hint_le
        _ ≤ (c.N2M / c.L2m) * ((1 / α₀' ^ (c.β - c.σ - 1)) / (c.β - c.σ - 1)) := by
          refine mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hdrop (by linarith [c.σ_add_two_lt_β]))
            (div_nonneg c.N2M_pos.le c.L2m_pos.le)
        _ = (c.N2M / c.L2m) * (1 / (c.β - c.σ - 1)) * α₀' ^ (c.σ - c.β + 1) := by
          rw [hpow_eq]; ring
        _ ≤ (c.N2M / c.L2m) * (1 / (c.β - c.σ - 1)) * αmin ^ (c.σ - c.β + 1) := by
          exact mul_le_mul_of_nonneg_left hpow_min
            (mul_nonneg (div_nonneg c.N2M_pos.le c.L2m_pos.le)
              (div_nonneg zero_le_one (by linarith [c.σ_add_two_lt_β])))
    calc
      |α₀ - α₀'| * tc.a * ∫ s in α₀'..ξ, N₂ g₂ s / L₂ g₂ s ≤
          |α₀ - α₀'| * tc.a *
            ((c.N2M / c.L2m) * (1 / (c.β - c.σ - 1)) * αmin ^ (c.σ - c.β + 1)) :=
        mul_le_mul_of_nonneg_left hc_int (mul_nonneg (abs_nonneg _) tc.a_pos.le)
      _ = tc.a * (c.N2M / c.L2m) * (1 / (c.β - c.σ - 1)) * αmin ^ (c.σ - c.β + 1) *
            |α₀ - α₀'| := by ring
  calc
    |E2 L₂ N₂ tc.a α₀ ξ f₂ - E2 L₂ N₂ tc.a α₀' ξ g₂| ≤
        (α₀ * tc.a * ∫ s in α₀..α₀', N₂ f₂ s / L₂ f₂ s) +
          (α₀ * tc.a * ∫ s in α₀'..ξ, |N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s|) +
          |α₀ - α₀'| * tc.a * ∫ s in α₀'..ξ, N₂ g₂ s / L₂ g₂ s := h1
    _ ≤ tc.a * (c.N2M / c.L2m) * αmin ^ (c.σ - c.β + 1) * |α₀ - α₀'| +
          E2Bar c tc.a α₀' * δ₂ +
          tc.a * (c.N2M / c.L2m) * (1 / (c.β - c.σ - 1)) * αmin ^ (c.σ - c.β + 1) *
            |α₀ - α₀'| :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = E2Bar c tc.a α₀' * δ₂ + crossE2Const tc c αmin * |α₀ - α₀'| := by
        rw [crossE2Const_def]; ring

/-- Cross-`α₀` bound on `F₂(α₀, ξ, f₂) - F₂(α₀', ξ, g₂)` for `ξ ≥ α₀'`. -/
private theorem F2_cross_bound (tc : ThermalConstants) {αmin αmax α₀ α₀' : ℝ}
    (hmin : 0 < αmin) (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ αmin αmax)
    (hmem₀ : α₀ ∈ Set.Icc αmin αmax) (hmem₁ : α₀' ∈ Set.Icc αmin αmax) (hα : α₀ ≤ α₀')
    (f₂ g₂ : ℝ → ℝ) (hf₂c : ContinuousOn f₂ (Set.Ici α₀))
    (hg₂c : ContinuousOn g₂ (Set.Ici α₀'))
    (hf₂b : BddAbove ((fun τ => |f₂ τ|) '' Set.Ici α₀))
    (hg₂b : BddAbove ((fun τ => |g₂ τ|) '' Set.Ici α₀'))
    (hbdd : BddAbove ((fun τ => |f₂ τ - g₂ τ|) '' Set.Ici α₀'))
    {ξ : ℝ} (hξ : α₀' ≤ ξ) :
    |F2 L₂ N₂ tc.a α₀ ξ f₂ - F2 L₂ N₂ tc.a α₀' ξ g₂| ≤
      F2Bar c tc.a α₀' * sSup ((fun τ => |f₂ τ - g₂ τ|) '' Set.Ici α₀') +
        crossF2Const tc c αmin * |α₀ - α₀'| := by
  have hα₀ : 0 < α₀ := hmin.trans_le hmem₀.1
  have hα₀' : 0 < α₀' := hmin.trans_le hmem₁.1
  have hf₂c1 : ContinuousOn f₂ (Set.Ici α₀') := hf₂c.mono (Set.Ici_subset_Ici.2 hα)
  have hf₂b1 : BddAbove ((fun τ => |f₂ τ|) '' Set.Ici α₀') :=
    hf₂b.mono (Set.image_mono (Set.Ici_subset_Ici.2 hα))
  have hLf0 := hInt.L2_cont α₀ hmem₀ f₂ hf₂c hf₂b
  have hNf0 := hInt.N2_cont α₀ hmem₀ f₂ hf₂c hf₂b
  have hLfb0 := hInt.L2_bounds α₀ hmem₀ f₂ hf₂c hf₂b
  have hNfb0 := hInt.N2_bounds α₀ hmem₀ f₂ hf₂c hf₂b
  have hLf1 := hInt.L2_cont α₀' hmem₁ f₂ hf₂c1 hf₂b1
  have hNf1 := hInt.N2_cont α₀' hmem₁ f₂ hf₂c1 hf₂b1
  have hLfb1 := hInt.L2_bounds α₀' hmem₁ f₂ hf₂c1 hf₂b1
  have hNfb1 := hInt.N2_bounds α₀' hmem₁ f₂ hf₂c1 hf₂b1
  have hLg1 := hInt.L2_cont α₀' hmem₁ g₂ hg₂c hg₂b
  have hNg1 := hInt.N2_cont α₀' hmem₁ g₂ hg₂c hg₂b
  have hLgb1 := hInt.L2_bounds α₀' hmem₁ g₂ hg₂c hg₂b
  have hNgb1 := hInt.N2_bounds α₀' hmem₁ g₂ hg₂c hg₂b
  have hint_f01 := intervalIntegrable_F2_integrand tc.a_pos hα₀ f₂ hLf0 hNf0 hLfb0 hNfb0 hα
  have hint_f0x := intervalIntegrable_F2_integrand tc.a_pos hα₀ f₂ hLf0 hNf0 hLfb0 hNfb0
    (hα.trans hξ)
  have hint_f1x : IntervalIntegrable (fun s => E2 L₂ N₂ tc.a α₀ s f₂ / (s * L₂ f₂ s))
      volume α₀' ξ := hint_f01.symm.trans hint_f0x
  have hint_g1x := intervalIntegrable_F2_integrand tc.a_pos hα₀' g₂ hLg1 hNg1 hLgb1 hNgb1 hξ
  set δ₂ := sSup ((fun τ => |f₂ τ - g₂ τ|) '' Set.Ici α₀')
  have hδ₂ : 0 ≤ δ₂ := le_trans (abs_nonneg (f₂ α₀' - g₂ α₀'))
    (le_csSup hbdd ⟨α₀', le_rfl, rfl⟩)
  have hsplit_F2 : F2 L₂ N₂ tc.a α₀ ξ f₂ - F2 L₂ N₂ tc.a α₀' ξ g₂ =
      (∫ s in α₀..α₀', E2 L₂ N₂ tc.a α₀ s f₂ / (s * L₂ f₂ s)) +
        ∫ s in α₀'..ξ,
          (E2 L₂ N₂ tc.a α₀ s f₂ / (s * L₂ f₂ s) - E2 L₂ N₂ tc.a α₀' s g₂ / (s * L₂ g₂ s)) := by
    rw [F2_def, F2_def, ← intervalIntegral.integral_add_adjacent_intervals hint_f01 hint_f1x,
      add_sub_assoc, ← intervalIntegral.integral_sub hint_f1x hint_g1x]
  have hnn_tail : 0 ≤ ∫ s in α₀..α₀', E2 L₂ N₂ tc.a α₀ s f₂ / (s * L₂ f₂ s) := by
    refine intervalIntegral.integral_nonneg hα fun s hs => ?_
    have hs0 := hα₀.trans_le hs.1
    have hLpos := lt_of_lt_of_le (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _))
      (hLfb0 s hs.1).1
    exact div_nonneg (E2_pos _ _ _ _ _ _).le (mul_pos hs0 hLpos).le
  have h1 : |F2 L₂ N₂ tc.a α₀ ξ f₂ - F2 L₂ N₂ tc.a α₀' ξ g₂| ≤
      (∫ s in α₀..α₀', E2 L₂ N₂ tc.a α₀ s f₂ / (s * L₂ f₂ s)) +
        ∫ s in α₀'..ξ,
          |E2 L₂ N₂ tc.a α₀ s f₂ / (s * L₂ f₂ s) - E2 L₂ N₂ tc.a α₀' s g₂ / (s * L₂ g₂ s)| := by
    rw [hsplit_F2]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg hnn_tail]
    · exact intervalIntegral.abs_integral_le_integral_abs hξ
  have htail : ∫ s in α₀..α₀', E2 L₂ N₂ tc.a α₀ s f₂ / (s * L₂ f₂ s) ≤
      1 / (c.L2m * αmin ^ (c.β + 1)) * |α₀ - α₀'| := by
    have hle : ∫ s in α₀..α₀', E2 L₂ N₂ tc.a α₀ s f₂ / (s * L₂ f₂ s) ≤
        ∫ _ in α₀..α₀', 1 / (c.L2m * αmin ^ (c.β + 1)) := by
      refine intervalIntegral.integral_mono_on hα hint_f01 intervalIntegrable_const fun s hs => ?_
      have hs0 := hα₀.trans_le hs.1
      have hE2 := E2_le_one_of_raw tc.a_pos hα₀ f₂ hLf0 hNf0 hLfb0 hNfb0 hs.1
      have hs_min : αmin ≤ s := hmem₀.1.trans hs.1
      have hpow_le : αmin ^ (c.β + 1) ≤ s ^ (c.β + 1) :=
        Real.rpow_le_rpow hmin.le hs_min (by linarith [c.β_pos])
      have hden_le : c.L2m * αmin ^ (c.β + 1) ≤ s * L₂ f₂ s := by
        calc
          c.L2m * αmin ^ (c.β + 1) ≤ c.L2m * s ^ (c.β + 1) :=
            mul_le_mul_of_nonneg_left hpow_le c.L2m_pos.le
          _ = s * (c.L2m * s ^ c.β) := by
            rw [Real.rpow_add hs0, Real.rpow_one]; ring
          _ ≤ s * L₂ f₂ s := mul_le_mul_of_nonneg_left (hLfb0 s hs.1).1 hs0.le
      exact div_le_div₀ zero_le_one hE2
        (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hmin _)) hden_le
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, ← abs_of_nonneg (sub_nonneg.2 hα),
      abs_sub_comm]
    ring
  set m1 := (E2Bar c tc.a α₀' * δ₂ + crossE2Const tc c αmin * |α₀ - α₀'|) / c.L2m
  set m2 := c.L2Bar * δ₂ / c.L2m ^ 2
  have hm1_nn : 0 ≤ m1 :=
    div_nonneg (add_nonneg (mul_nonneg (E2Bar_nonneg tc.a_pos.le hα₀'.le) hδ₂)
      (mul_nonneg (crossE2Const_nonneg tc c hmin.le) (abs_nonneg _))) c.L2m_pos.le
  have hm2_nn : 0 ≤ m2 := div_nonneg (mul_nonneg c.L2Bar_nonneg hδ₂) (sq_nonneg _)
  have hint_diff : IntervalIntegrable (fun s =>
      |E2 L₂ N₂ tc.a α₀ s f₂ / (s * L₂ f₂ s) -
        E2 L₂ N₂ tc.a α₀' s g₂ / (s * L₂ g₂ s)|) volume α₀' ξ :=
    (hint_f1x.sub hint_g1x).abs
  have hmaj : IntervalIntegrable (fun s =>
      m1 * s ^ (-(c.β + 1)) + m2 * s ^ (-(2 * c.β + 1))) volume α₀' ξ :=
    ((intervalIntegrable_pos_rpow hα₀' hξ).const_mul _).add
      ((intervalIntegrable_pos_rpow hα₀' hξ).const_mul _)
  have h2 : ∫ s in α₀'..ξ,
        |E2 L₂ N₂ tc.a α₀ s f₂ / (s * L₂ f₂ s) - E2 L₂ N₂ tc.a α₀' s g₂ / (s * L₂ g₂ s)| ≤
      ∫ s in α₀'..ξ, m1 * s ^ (-(c.β + 1)) + m2 * s ^ (-(2 * c.β + 1)) := by
    refine intervalIntegral.integral_mono_on hξ hint_diff hmaj fun s hs => ?_
    have hs0 := hα₀'.trans_le hs.1
    have hLfpos := lt_of_lt_of_le (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)) (hLfb1 s hs.1).1
    have hLgpos := lt_of_lt_of_le (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)) (hLgb1 s hs.1).1
    have hE2g_le := E2_le_one_of_raw tc.a_pos hα₀' g₂ hLg1 hNg1 hLgb1 hNgb1 hs.1
    have hE2_pt :=
      E2_cross_pt tc hmin hInt hmem₀ hmem₁ hα f₂ g₂ hf₂c hg₂c hf₂b hg₂b hbdd hs.1
    have hdiff : E2 L₂ N₂ tc.a α₀ s f₂ / (s * L₂ f₂ s) - E2 L₂ N₂ tc.a α₀' s g₂ / (s * L₂ g₂ s) =
        (E2 L₂ N₂ tc.a α₀ s f₂ - E2 L₂ N₂ tc.a α₀' s g₂) / (s * L₂ f₂ s) +
          E2 L₂ N₂ tc.a α₀' s g₂ * (L₂ g₂ s - L₂ f₂ s) / (s * L₂ f₂ s * L₂ g₂ s) := by
      field_simp [hs0.ne', hLfpos.ne', hLgpos.ne']; ring
    have ht1 : |E2 L₂ N₂ tc.a α₀ s f₂ - E2 L₂ N₂ tc.a α₀' s g₂| / (s * L₂ f₂ s) ≤
        m1 * s ^ (-(c.β + 1)) := by
      have hnum_nn : 0 ≤ E2Bar c tc.a α₀' * δ₂ + crossE2Const tc c αmin * |α₀ - α₀'| :=
        add_nonneg (mul_nonneg (E2Bar_nonneg tc.a_pos.le hα₀'.le) hδ₂)
          (mul_nonneg (crossE2Const_nonneg tc c hmin.le) (abs_nonneg _))
      calc
        |E2 L₂ N₂ tc.a α₀ s f₂ - E2 L₂ N₂ tc.a α₀' s g₂| / (s * L₂ f₂ s) ≤
            (E2Bar c tc.a α₀' * δ₂ + crossE2Const tc c αmin * |α₀ - α₀'|) /
              (s * (c.L2m * s ^ c.β)) :=
          div_le_div₀ hnum_nn hE2_pt (mul_pos hs0 (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)))
            (mul_le_mul_of_nonneg_left (hLfb1 s hs.1).1 hs0.le)
        _ = m1 * s ^ (-(c.β + 1)) := by
          rw [Real.rpow_neg hs0.le, Real.rpow_add hs0, Real.rpow_one]
          have hsne : s ≠ 0 := hs0.ne'
          have hbet : s ^ c.β ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
          dsimp only [m1]
          field_simp [hsne, hbet]
    have ht2 : |E2 L₂ N₂ tc.a α₀' s g₂ * (L₂ g₂ s - L₂ f₂ s) / (s * L₂ f₂ s * L₂ g₂ s)| ≤
        m2 * s ^ (-(2 * c.β + 1)) := by
      rw [abs_div, abs_mul, abs_of_pos (E2_pos _ _ _ _ _ _),
        abs_sub_comm (L₂ g₂ s), abs_of_pos (mul_pos (mul_pos hs0 hLfpos) hLgpos)]
      have hLlip := hInt.L2_lip α₀' hmem₁ f₂ g₂ hf₂c1 hg₂c hf₂b1 hg₂b s hs.1
      calc
        E2 L₂ N₂ tc.a α₀' s g₂ * |L₂ f₂ s - L₂ g₂ s| / (s * L₂ f₂ s * L₂ g₂ s) ≤
            1 * (c.L2Bar * δ₂) / (s * (c.L2m * s ^ c.β) * (c.L2m * s ^ c.β)) :=
          div_le_div₀ (mul_nonneg zero_le_one (mul_nonneg c.L2Bar_nonneg hδ₂))
            (mul_le_mul hE2g_le hLlip (abs_nonneg _) zero_le_one)
            (mul_pos (mul_pos hs0 (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)))
              (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)))
            (mul_le_mul (mul_le_mul_of_nonneg_left (hLfb1 s hs.1).1 hs0.le) (hLgb1 s hs.1).1
              (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)).le (mul_pos hs0 hLfpos).le)
        _ = m2 * s ^ (-(2 * c.β + 1)) := by
          rw [Real.rpow_neg hs0.le, Real.rpow_add hs0, Real.rpow_one,
            show 2 * c.β = c.β + c.β by ring, Real.rpow_add hs0]
          have hsne : s ≠ 0 := hs0.ne'
          have hbet : s ^ c.β ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
          dsimp only [m2]
          field_simp [hsne, hbet]
    rw [hdiff]
    calc
      |(E2 L₂ N₂ tc.a α₀ s f₂ - E2 L₂ N₂ tc.a α₀' s g₂) / (s * L₂ f₂ s) +
          E2 L₂ N₂ tc.a α₀' s g₂ * (L₂ g₂ s - L₂ f₂ s) / (s * L₂ f₂ s * L₂ g₂ s)| ≤
          |(E2 L₂ N₂ tc.a α₀ s f₂ - E2 L₂ N₂ tc.a α₀' s g₂) / (s * L₂ f₂ s)| +
            |E2 L₂ N₂ tc.a α₀' s g₂ * (L₂ g₂ s - L₂ f₂ s) / (s * L₂ f₂ s * L₂ g₂ s)| :=
        abs_add_le _ _
      _ = |E2 L₂ N₂ tc.a α₀ s f₂ - E2 L₂ N₂ tc.a α₀' s g₂| / (s * L₂ f₂ s) +
            |E2 L₂ N₂ tc.a α₀' s g₂ * (L₂ g₂ s - L₂ f₂ s) / (s * L₂ f₂ s * L₂ g₂ s)| := by
        rw [abs_div, abs_of_pos (mul_pos hs0 hLfpos)]
      _ ≤ m1 * s ^ (-(c.β + 1)) + m2 * s ^ (-(2 * c.β + 1)) := add_le_add ht1 ht2
  have hr1 : -(c.β + 1) < -1 := by linarith [c.two_lt_β]
  have hr2 : -(2 * c.β + 1) < -1 := by linarith [c.two_lt_β]
  have hneg1 : -(-(c.β + 1) + 1) = c.β := by ring
  have hneg2 : -(-(2 * c.β + 1) + 1) = 2 * c.β := by ring
  have h3 : ∫ s in α₀'..ξ, m1 * s ^ (-(c.β + 1)) + m2 * s ^ (-(2 * c.β + 1)) ≤
      m1 / (c.β * α₀' ^ c.β) + m2 / (2 * c.β * α₀' ^ (2 * c.β)) := by
    rw [intervalIntegral.integral_add ((intervalIntegrable_pos_rpow hα₀' hξ).const_mul _)
        ((intervalIntegrable_pos_rpow hα₀' hξ).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pos_rpow_of_lt hα₀' hξ hr1, integral_pos_rpow_of_lt hα₀' hξ hr2, hneg1, hneg2]
    have hξ0 : 0 < ξ := hα₀'.trans_le hξ
    have hd1 : 1 / α₀' ^ c.β - 1 / ξ ^ c.β ≤ 1 / α₀' ^ c.β := by
      have : 0 ≤ 1 / ξ ^ c.β := one_div_nonneg.2 (Real.rpow_nonneg hξ0.le _)
      linarith
    have hd2 : 1 / α₀' ^ (2 * c.β) - 1 / ξ ^ (2 * c.β) ≤ 1 / α₀' ^ (2 * c.β) := by
      have : 0 ≤ 1 / ξ ^ (2 * c.β) := one_div_nonneg.2 (Real.rpow_nonneg hξ0.le _)
      linarith
    calc
      m1 * ((1 / α₀' ^ c.β - 1 / ξ ^ c.β) / c.β) +
          m2 * ((1 / α₀' ^ (2 * c.β) - 1 / ξ ^ (2 * c.β)) / (2 * c.β)) =
          (m1 / c.β) * (1 / α₀' ^ c.β - 1 / ξ ^ c.β) +
            (m2 / (2 * c.β)) * (1 / α₀' ^ (2 * c.β) - 1 / ξ ^ (2 * c.β)) := by ring
      _ ≤ (m1 / c.β) * (1 / α₀' ^ c.β) + (m2 / (2 * c.β)) * (1 / α₀' ^ (2 * c.β)) :=
        add_le_add (mul_le_mul_of_nonneg_left hd1 (div_nonneg hm1_nn c.β_pos.le))
          (mul_le_mul_of_nonneg_left hd2 (div_nonneg hm2_nn (by linarith [c.β_pos])))
      _ = m1 / (c.β * α₀' ^ c.β) + m2 / (2 * c.β * α₀' ^ (2 * c.β)) := by ring
  have hpow_min : αmin ^ c.β ≤ α₀' ^ c.β :=
    Real.rpow_le_rpow hmin.le hmem₁.1 c.β_pos.le
  have hcross_mono :
      crossE2Const tc c αmin * |α₀ - α₀'| / c.L2m / (c.β * α₀' ^ c.β) ≤
        crossE2Const tc c αmin / (c.L2m * c.β * αmin ^ c.β) * |α₀ - α₀'| := by
    have hc_nn : 0 ≤ crossE2Const tc c αmin * |α₀ - α₀'| :=
      mul_nonneg (crossE2Const_nonneg tc c hmin.le) (abs_nonneg _)
    have hden_le : c.L2m * c.β * αmin ^ c.β ≤ c.L2m * c.β * α₀' ^ c.β :=
      mul_le_mul_of_nonneg_left hpow_min (mul_pos c.L2m_pos c.β_pos).le
    calc
      crossE2Const tc c αmin * |α₀ - α₀'| / c.L2m / (c.β * α₀' ^ c.β) =
          crossE2Const tc c αmin * |α₀ - α₀'| / (c.L2m * c.β * α₀' ^ c.β) := by ring
      _ ≤ crossE2Const tc c αmin * |α₀ - α₀'| / (c.L2m * c.β * αmin ^ c.β) :=
        div_le_div_of_nonneg_left hc_nn
          (mul_pos (mul_pos c.L2m_pos c.β_pos) (Real.rpow_pos_of_pos hmin _)) hden_le
      _ = crossE2Const tc c αmin / (c.L2m * c.β * αmin ^ c.β) * |α₀ - α₀'| := by ring
  have hcomb :
      1 / (c.L2m * αmin ^ (c.β + 1)) * |α₀ - α₀'| +
          (m1 / (c.β * α₀' ^ c.β) + m2 / (2 * c.β * α₀' ^ (2 * c.β))) ≤
        F2Bar c tc.a α₀' * δ₂ + crossF2Const tc c αmin * |α₀ - α₀'| := by
    have hm12_eq : m1 / (c.β * α₀' ^ c.β) + m2 / (2 * c.β * α₀' ^ (2 * c.β)) =
        F2Bar c tc.a α₀' * δ₂ +
          crossE2Const tc c αmin * |α₀ - α₀'| / c.L2m / (c.β * α₀' ^ c.β) := by
      have hL2m : c.L2m ≠ 0 := c.L2m_pos.ne'
      have hbet : c.β ≠ 0 := c.β_pos.ne'
      have hbm1 : c.β - 1 ≠ 0 := by linarith [c.two_lt_β]
      have h2bs : 2 * c.β - c.σ - 1 ≠ 0 := by linarith [c.σ_add_two_lt_β, c.β_pos]
      have ha1 : α₀' ^ (c.β - 1) ≠ 0 := (Real.rpow_pos_of_pos hα₀' _).ne'
      have ha2 : α₀' ^ (2 * c.β - c.σ - 1) ≠ 0 := (Real.rpow_pos_of_pos hα₀' _).ne'
      have hab : α₀' ^ c.β ≠ 0 := (Real.rpow_pos_of_pos hα₀' _).ne'
      have ha2b : α₀' ^ (2 * c.β) ≠ 0 := (Real.rpow_pos_of_pos hα₀' _).ne'
      dsimp only [m1, m2]
      rw [F2Bar_def, E2Bar_def]
      field_simp [hL2m, hbet, hbm1, h2bs, ha1, ha2, hab, ha2b]
      ring
    rw [hm12_eq]
    calc
      1 / (c.L2m * αmin ^ (c.β + 1)) * |α₀ - α₀'| +
          (F2Bar c tc.a α₀' * δ₂ +
            crossE2Const tc c αmin * |α₀ - α₀'| / c.L2m / (c.β * α₀' ^ c.β)) ≤
          1 / (c.L2m * αmin ^ (c.β + 1)) * |α₀ - α₀'| +
            (F2Bar c tc.a α₀' * δ₂ +
              crossE2Const tc c αmin / (c.L2m * c.β * αmin ^ c.β) * |α₀ - α₀'|) :=
        add_le_add le_rfl (add_le_add le_rfl hcross_mono)
      _ = F2Bar c tc.a α₀' * δ₂ + crossF2Const tc c αmin * |α₀ - α₀'| := by
        rw [crossF2Const_def]; ring
  exact h1.trans ((add_le_add htail (h2.trans h3)).trans hcomb)

/-- Cross-`α₀` bound on `F₂(α₀, +∞, f₂) - F₂(α₀', +∞, g₂)` for `α₀ ≤ α₀'`. -/
private theorem F2Inf_cross_bound (tc : ThermalConstants) {αmin αmax α₀ α₀' : ℝ}
    (hmin : 0 < αmin) (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ αmin αmax)
    (hmem₀ : α₀ ∈ Set.Icc αmin αmax) (hmem₁ : α₀' ∈ Set.Icc αmin αmax) (hα : α₀ ≤ α₀')
    (f₂ g₂ : ℝ → ℝ) (hf₂c : ContinuousOn f₂ (Set.Ici α₀))
    (hg₂c : ContinuousOn g₂ (Set.Ici α₀'))
    (hf₂b : BddAbove ((fun τ => |f₂ τ|) '' Set.Ici α₀))
    (hg₂b : BddAbove ((fun τ => |g₂ τ|) '' Set.Ici α₀'))
    (hbdd : BddAbove ((fun τ => |f₂ τ - g₂ τ|) '' Set.Ici α₀')) :
    |F2Inf L₂ N₂ tc.a α₀ f₂ - F2Inf L₂ N₂ tc.a α₀' g₂| ≤
      F2Bar c tc.a α₀' * sSup ((fun τ => |f₂ τ - g₂ τ|) '' Set.Ici α₀') +
        crossF2Const tc c αmin * |α₀ - α₀'| := by
  have hα₀ : 0 < α₀ := hmin.trans_le hmem₀.1
  have hα₀' : 0 < α₀' := hmin.trans_le hmem₁.1
  have htf := tendsto_F2_F2Inf tc.a_pos hα₀ f₂ (hInt.L2_cont α₀ hmem₀ f₂ hf₂c hf₂b)
    (hInt.N2_cont α₀ hmem₀ f₂ hf₂c hf₂b) (hInt.L2_bounds α₀ hmem₀ f₂ hf₂c hf₂b)
    (hInt.N2_bounds α₀ hmem₀ f₂ hf₂c hf₂b)
  have htg := tendsto_F2_F2Inf tc.a_pos hα₀' g₂ (hInt.L2_cont α₀' hmem₁ g₂ hg₂c hg₂b)
    (hInt.N2_cont α₀' hmem₁ g₂ hg₂c hg₂b) (hInt.L2_bounds α₀' hmem₁ g₂ hg₂c hg₂b)
    (hInt.N2_bounds α₀' hmem₁ g₂ hg₂c hg₂b)
  have hlim : Tendsto (fun ξ => |F2 L₂ N₂ tc.a α₀ ξ f₂ - F2 L₂ N₂ tc.a α₀' ξ g₂|) atTop
      (𝓝 |F2Inf L₂ N₂ tc.a α₀ f₂ - F2Inf L₂ N₂ tc.a α₀' g₂|) := (htf.sub htg).abs
  refine le_of_tendsto hlim ((eventually_ge_atTop α₀').mono fun ξ hξ => ?_)
  exact F2_cross_bound tc hmin hInt hmem₀ hmem₁ hα f₂ g₂ hf₂c hg₂c hf₂b hg₂b hbdd hξ

private theorem inv_F2Inf_le_self (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (f₂ : ℝ → ℝ) (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ) :
    1 / F2Inf L₂ N₂ tc.a α₀ f₂ ≤
      c.L2M * c.β * α₀ ^ c.β *
        Real.exp (tc.a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / α₀ ^ (c.β - c.σ - 2)) := by
  have hbd := (F2Inf_bounds_of_raw tc.a_pos hα₀ f₂ hLcont hNcont hL hN).1
  have hlo_pos : 0 < Real.exp (-(tc.a / (c.β - c.σ - 1) * (c.N2M / c.L2m) /
      α₀ ^ (c.β - c.σ - 2))) / (c.L2M * c.β * α₀ ^ c.β) :=
    div_pos (Real.exp_pos _) (mul_pos (mul_pos c.L2M_pos c.β_pos) (Real.rpow_pos_of_pos hα₀ _))
  refine (one_div_le_one_div_of_le hlo_pos hbd).trans_eq ?_
  rw [one_div_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg]

private theorem inv_F2Inf_upper (tc : ThermalConstants) {αmin αmax α₀ : ℝ}
    (hmin : 0 < αmin) (hmem : α₀ ∈ Set.Icc αmin αmax) (f₂ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀)) (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ) :
    1 / F2Inf L₂ N₂ tc.a α₀ f₂ ≤ invF2InfUpper tc c αmin αmax := by
  have hα₀ : 0 < α₀ := hmin.trans_le hmem.1
  have hself := inv_F2Inf_le_self tc hα₀ f₂ hLcont hNcont hL hN
  refine hself.trans ?_
  rw [invF2InfUpper_def]
  have hpow1 : α₀ ^ c.β ≤ αmax ^ c.β := Real.rpow_le_rpow hα₀.le hmem.2 c.β_pos.le
  have hpow2 : αmin ^ (c.β - c.σ - 2) ≤ α₀ ^ (c.β - c.σ - 2) :=
    Real.rpow_le_rpow hmin.le hmem.1 (by linarith [c.σ_add_two_lt_β])
  have hexp_le :
      Real.exp (tc.a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / α₀ ^ (c.β - c.σ - 2)) ≤
        Real.exp (tc.a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / αmin ^ (c.β - c.σ - 2)) := by
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_left ?_
      (Real.rpow_pos_of_pos hmin _) hpow2)
    exact mul_nonneg (div_nonneg tc.a_pos.le (by linarith [c.σ_add_two_lt_β]))
      (div_nonneg c.N2M_pos.le c.L2m_pos.le)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left hpow1 (mul_pos c.L2M_pos c.β_pos).le)
    hexp_le (Real.exp_pos _).le
    (mul_nonneg (mul_pos c.L2M_pos c.β_pos).le (Real.rpow_nonneg (hα₀.trans_le hmem.2).le _))

/-- Cross-`α₀` Lipschitz bound for `f₂^{α₀}` on `[α₀', +∞)` (`alpha01 < αmin ≤ α₀ ≤ α₀' ≤ αmax`). -/
theorem f2Sol_cross_lip (tc : ThermalConstants) {αmin αmax α₀ α₀' : ℝ}
    (hmin_gt : alpha01 tc c < αmin) (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ αmin αmax)
    (hmem₀ : α₀ ∈ Set.Icc αmin αmax) (hmem₁ : α₀' ∈ Set.Icc αmin αmax) (hα : α₀ ≤ α₀') :
    sSup ((fun τ =>
      |Set.IciExtend (f2Sol tc (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hmem₀.1))
          (hmin_gt.trans_le hmem₀.1)
          (hInt.toFixed hmem₀ (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hmem₀.1)))).1 τ -
        Set.IciExtend (f2Sol tc (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hmem₁.1))
          (hmin_gt.trans_le hmem₁.1)
          (hInt.toFixed hmem₁ (lt_trans (alpha01_pos tc c)
            (hmin_gt.trans_le hmem₁.1)))).1 τ|) '' Set.Ici α₀') ≤
      crossDelta2Const tc c αmin αmax * |α₀ - α₀'| := by
  have hmin : 0 < αmin := lt_trans (alpha01_pos tc c) hmin_gt
  have hα₀ : 0 < α₀ := hmin.trans_le hmem₀.1
  have hα₀' : 0 < α₀' := hmin.trans_le hmem₁.1
  have hgt₀ : alpha01 tc c < α₀ := hmin_gt.trans_le hmem₀.1
  have hgt₁ : alpha01 tc c < α₀' := hmin_gt.trans_le hmem₁.1
  have hb₀ := hInt.toFixed hmem₀ hα₀
  have hb₁ := hInt.toFixed hmem₁ hα₀'
  set sol₀ := f2Sol tc hα₀ hgt₀ hb₀
  set sol₁ := f2Sol tc hα₀' hgt₁ hb₁
  set f₂ := Set.IciExtend sol₀.1
  set g₂ := Set.IciExtend sol₁.1
  have hf₂c : ContinuousOn f₂ (Set.Ici α₀) := continuousOn_IciExtend sol₀.1
  have hg₂c : ContinuousOn g₂ (Set.Ici α₀') := continuousOn_IciExtend sol₁.1
  have hf₂b : BddAbove ((fun τ => |f₂ τ|) '' Set.Ici α₀) := bddAbove_abs_IciExtend sol₀.1 α₀
  have hg₂b : BddAbove ((fun τ => |g₂ τ|) '' Set.Ici α₀') := bddAbove_abs_IciExtend sol₁.1 α₀'
  have hbdd : BddAbove ((fun τ => |f₂ τ - g₂ τ|) '' Set.Ici α₀') :=
    bddAbove_abs_sub_IciExtend sol₀.1 sol₁.1 α₀'
  set δ₂ := sSup ((fun τ => |f₂ τ - g₂ τ|) '' Set.Ici α₀')
  have hLf0 := hInt.L2_cont α₀ hmem₀ f₂ hf₂c hf₂b
  have hNf0 := hInt.N2_cont α₀ hmem₀ f₂ hf₂c hf₂b
  have hLfb0 := hInt.L2_bounds α₀ hmem₀ f₂ hf₂c hf₂b
  have hNfb0 := hInt.N2_bounds α₀ hmem₀ f₂ hf₂c hf₂b
  have hLg1 := hInt.L2_cont α₀' hmem₁ g₂ hg₂c hg₂b
  have hNg1 := hInt.N2_cont α₀' hmem₁ g₂ hg₂c hg₂b
  have hLgb1 := hInt.L2_bounds α₀' hmem₁ g₂ hg₂c hg₂b
  have hNgb1 := hInt.N2_bounds α₀' hmem₁ g₂ hg₂c hg₂b
  have hpos0 := F2Inf_pos_of_raw tc.a_pos hα₀ f₂ hLf0 hNf0 hLfb0 hNfb0
  have hpos1 := F2Inf_pos_of_raw tc.a_pos hα₀' g₂ hLg1 hNg1 hLgb1 hNgb1
  have hinv_self := inv_F2Inf_le_self tc hα₀' g₂ hLg1 hNg1 hLgb1 hNgb1
  have hinv_up := inv_F2Inf_upper tc hmin hmem₁ g₂ hLg1 hNg1 hLgb1 hNgb1
  have hF2Inf_cross :=
    F2Inf_cross_bound tc hmin hInt hmem₀ hmem₁ hα f₂ g₂ hf₂c hg₂c hf₂b hg₂b hbdd
  have hpt : ∀ ξ ∈ Set.Ici α₀', |f₂ ξ - g₂ ξ| ≤
      phiHat tc c αmin * δ₂ +
        2 * invF2InfUpper tc c αmin αmax * crossF2Const tc c αmin * |α₀ - α₀'| := by
    intro ξ hξ
    have hξ0 : α₀ ≤ ξ := hα.trans hξ
    have hfξ : f₂ ξ = -F2 L₂ N₂ tc.a α₀ ξ f₂ / F2Inf L₂ N₂ tc.a α₀ f₂ := by
      dsimp only [f₂]
      rw [Set.IciExtend_of_mem sol₀.1 hξ0]
      exact f2Sol_coe_apply tc hα₀ hgt₀ hb₀ ⟨ξ, hξ0⟩
    have hgξ : g₂ ξ = -F2 L₂ N₂ tc.a α₀' ξ g₂ / F2Inf L₂ N₂ tc.a α₀' g₂ := by
      dsimp only [g₂]
      rw [Set.IciExtend_of_mem sol₁.1 hξ]
      exact f2Sol_coe_apply tc hα₀' hgt₁ hb₁ ⟨ξ, hξ⟩
    have hF_bd := F2_nonneg_and_le_F2Inf tc.a_pos hα₀ f₂ hLf0 hNf0 hLfb0 hNfb0 hξ0
    have hr0 : 0 ≤ F2 L₂ N₂ tc.a α₀ ξ f₂ / F2Inf L₂ N₂ tc.a α₀ f₂ :=
      div_nonneg hF_bd.1 hpos0.le
    have hr1 : F2 L₂ N₂ tc.a α₀ ξ f₂ / F2Inf L₂ N₂ tc.a α₀ f₂ ≤ 1 :=
      (div_le_one hpos0).2 hF_bd.2
    have hF2_cross :=
      F2_cross_bound tc hmin hInt hmem₀ hmem₁ hα f₂ g₂ hf₂c hg₂c hf₂b hg₂b hbdd hξ
    have hdiff : f₂ ξ - g₂ ξ =
        (F2 L₂ N₂ tc.a α₀' ξ g₂ - F2 L₂ N₂ tc.a α₀ ξ f₂) / F2Inf L₂ N₂ tc.a α₀' g₂ +
          (F2 L₂ N₂ tc.a α₀ ξ f₂ / F2Inf L₂ N₂ tc.a α₀ f₂) *
            ((F2Inf L₂ N₂ tc.a α₀ f₂ - F2Inf L₂ N₂ tc.a α₀' g₂) /
              F2Inf L₂ N₂ tc.a α₀' g₂) := by
      rw [hfξ, hgξ]
      field_simp [hpos0.ne', hpos1.ne']
      ring
    have h1 : |f₂ ξ - g₂ ξ| ≤
        2 * (1 / F2Inf L₂ N₂ tc.a α₀' g₂) *
          (F2Bar c tc.a α₀' * δ₂ + crossF2Const tc c αmin * |α₀ - α₀'|) := by
      rw [hdiff]
      calc
        |(F2 L₂ N₂ tc.a α₀' ξ g₂ - F2 L₂ N₂ tc.a α₀ ξ f₂) / F2Inf L₂ N₂ tc.a α₀' g₂ +
            (F2 L₂ N₂ tc.a α₀ ξ f₂ / F2Inf L₂ N₂ tc.a α₀ f₂) *
              ((F2Inf L₂ N₂ tc.a α₀ f₂ - F2Inf L₂ N₂ tc.a α₀' g₂) /
                F2Inf L₂ N₂ tc.a α₀' g₂)| ≤
            |F2 L₂ N₂ tc.a α₀' ξ g₂ - F2 L₂ N₂ tc.a α₀ ξ f₂| / F2Inf L₂ N₂ tc.a α₀' g₂ +
              (F2 L₂ N₂ tc.a α₀ ξ f₂ / F2Inf L₂ N₂ tc.a α₀ f₂) *
                (|F2Inf L₂ N₂ tc.a α₀ f₂ - F2Inf L₂ N₂ tc.a α₀' g₂| /
                  F2Inf L₂ N₂ tc.a α₀' g₂) := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_div, abs_of_pos hpos1, abs_mul, abs_of_nonneg hr0, abs_div, abs_of_pos hpos1]
        _ ≤ (F2Bar c tc.a α₀' * δ₂ + crossF2Const tc c αmin * |α₀ - α₀'|) /
              F2Inf L₂ N₂ tc.a α₀' g₂ +
            1 * ((F2Bar c tc.a α₀' * δ₂ + crossF2Const tc c αmin * |α₀ - α₀'|) /
              F2Inf L₂ N₂ tc.a α₀' g₂) := by
          refine add_le_add (div_le_div_of_nonneg_right ?_ hpos1.le)
            (mul_le_mul hr1 (div_le_div_of_nonneg_right hF2Inf_cross hpos1.le)
              (div_nonneg (abs_nonneg _) hpos1.le) zero_le_one)
          rw [abs_sub_comm]
          exact hF2_cross
        _ = 2 * (1 / F2Inf L₂ N₂ tc.a α₀' g₂) *
              (F2Bar c tc.a α₀' * δ₂ + crossF2Const tc c αmin * |α₀ - α₀'|) := by ring
    have hδ₂_nn : 0 ≤ δ₂ := le_trans (abs_nonneg (f₂ α₀' - g₂ α₀'))
      (le_csSup hbdd ⟨α₀', le_rfl, rfl⟩)
    have hphiHat_le :
        2 * (1 / F2Inf L₂ N₂ tc.a α₀' g₂) * (F2Bar c tc.a α₀' * δ₂) ≤ phiHat tc c αmin * δ₂ := by
      have hterm :
          2 * (1 / F2Inf L₂ N₂ tc.a α₀' g₂) * F2Bar c tc.a α₀' ≤ phiHat tc c α₀' := by
        have hF2b_nn := @F2Bar_nonneg c tc.a α₀' tc.a_pos.le hα₀'.le
        calc
          2 * (1 / F2Inf L₂ N₂ tc.a α₀' g₂) * F2Bar c tc.a α₀' ≤
              2 * (c.L2M * c.β * α₀' ^ c.β *
                Real.exp (tc.a / (c.β - c.σ - 1) * (c.N2M / c.L2m) /
                  α₀' ^ (c.β - c.σ - 2))) * F2Bar c tc.a α₀' :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv_self zero_le_two) hF2b_nn
          _ = phiHat tc c α₀' := by
            rw [phiHat_def]
            have hL2m : c.L2m ≠ 0 := c.L2m_pos.ne'
            have hbm1 : c.β - c.σ - 1 ≠ 0 := by linarith [c.σ_add_two_lt_β]
            have hpow : α₀' ^ (c.β - c.σ - 2) = α₀' ^ (c.β - (c.σ + 2)) := by
              congr 1; ring
            have hbs : c.β - (c.σ + 1) = c.β - c.σ - 1 := by ring
            rw [hpow, hbs]
            field_simp [hL2m, hbm1]
      have hanti : phiHat tc c α₀' ≤ phiHat tc c αmin := by
        rcases eq_or_lt_of_le hmem₁.1 with h | h
        · rw [← h]
        · exact ((strictAntiOn_phiHat tc c) hmin hα₀' h).le
      calc
        2 * (1 / F2Inf L₂ N₂ tc.a α₀' g₂) * (F2Bar c tc.a α₀' * δ₂) =
            (2 * (1 / F2Inf L₂ N₂ tc.a α₀' g₂) * F2Bar c tc.a α₀') * δ₂ := by ring
        _ ≤ phiHat tc c α₀' * δ₂ := mul_le_mul_of_nonneg_right hterm hδ₂_nn
        _ ≤ phiHat tc c αmin * δ₂ := mul_le_mul_of_nonneg_right hanti hδ₂_nn
    have hrem_le :
        2 * (1 / F2Inf L₂ N₂ tc.a α₀' g₂) * (crossF2Const tc c αmin * |α₀ - α₀'|) ≤
          2 * invF2InfUpper tc c αmin αmax * crossF2Const tc c αmin * |α₀ - α₀'| := by
      have hc_nn : 0 ≤ crossF2Const tc c αmin * |α₀ - α₀'| :=
        mul_nonneg (crossF2Const_nonneg tc c hmin) (abs_nonneg _)
      calc
        2 * (1 / F2Inf L₂ N₂ tc.a α₀' g₂) * (crossF2Const tc c αmin * |α₀ - α₀'|) ≤
            2 * invF2InfUpper tc c αmin αmax * (crossF2Const tc c αmin * |α₀ - α₀'|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_up zero_le_two) hc_nn
        _ = _ := by ring
    calc
      |f₂ ξ - g₂ ξ| ≤ 2 * (1 / F2Inf L₂ N₂ tc.a α₀' g₂) *
            (F2Bar c tc.a α₀' * δ₂ + crossF2Const tc c αmin * |α₀ - α₀'|) := h1
      _ = 2 * (1 / F2Inf L₂ N₂ tc.a α₀' g₂) * (F2Bar c tc.a α₀' * δ₂) +
            2 * (1 / F2Inf L₂ N₂ tc.a α₀' g₂) * (crossF2Const tc c αmin * |α₀ - α₀'|) := by ring
      _ ≤ phiHat tc c αmin * δ₂ +
            2 * invF2InfUpper tc c αmin αmax * crossF2Const tc c αmin * |α₀ - α₀'| :=
        add_le_add hphiHat_le hrem_le
  have hsup : δ₂ ≤ phiHat tc c αmin * δ₂ +
      2 * invF2InfUpper tc c αmin αmax * crossF2Const tc c αmin * |α₀ - α₀'| := by
    refine csSup_le ⟨|f₂ α₀' - g₂ α₀'|, ⟨α₀', le_rfl, rfl⟩⟩ ?_
    rintro y ⟨ξ, hξ, rfl⟩
    exact hpt ξ hξ
  have hden : 0 < 1 - phiHat tc c αmin := by linarith [(phiHat_lt_one_iff tc c hmin).2 hmin_gt]
  have hle : δ₂ * (1 - phiHat tc c αmin) ≤
      2 * invF2InfUpper tc c αmin αmax * crossF2Const tc c αmin * |α₀ - α₀'| := by
    linarith
  rw [crossDelta2Const_def, div_mul_eq_mul_div]
  exact (le_div_iff₀ hden).2 hle

/-- Cross-`α₀` bound `H₂ ≤ B₂* |α₀ - α₀'|` on `1 / F₂(α₀, +∞, f₂^{α₀})` for `α₀ ≤ α₀'`. -/
theorem inv_F2Inf_sol_cross_lip (tc : ThermalConstants) {αmin αmax α₀ α₀' : ℝ}
    (hmin_gt : alpha01 tc c < αmin) (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ αmin αmax)
    (hmem₀ : α₀ ∈ Set.Icc αmin αmax) (hmem₁ : α₀' ∈ Set.Icc αmin αmax) (hα : α₀ ≤ α₀') :
    |1 / F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend
        (f2Sol tc (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hmem₀.1))
          (hmin_gt.trans_le hmem₀.1)
          (hInt.toFixed hmem₀ (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hmem₀.1)))).1) -
      1 / F2Inf L₂ N₂ tc.a α₀' (Set.IciExtend
        (f2Sol tc (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hmem₁.1))
          (hmin_gt.trans_le hmem₁.1)
          (hInt.toFixed hmem₁ (lt_trans (alpha01_pos tc c)
            (hmin_gt.trans_le hmem₁.1)))).1)| ≤
      B2Sharp tc c αmin αmax * |α₀ - α₀'| := by
  have hmin : 0 < αmin := lt_trans (alpha01_pos tc c) hmin_gt
  have hα₀ : 0 < α₀ := hmin.trans_le hmem₀.1
  have hα₀' : 0 < α₀' := hmin.trans_le hmem₁.1
  have hgt₀ : alpha01 tc c < α₀ := hmin_gt.trans_le hmem₀.1
  have hgt₁ : alpha01 tc c < α₀' := hmin_gt.trans_le hmem₁.1
  have hb₀ := hInt.toFixed hmem₀ hα₀
  have hb₁ := hInt.toFixed hmem₁ hα₀'
  set sol₀ := f2Sol tc hα₀ hgt₀ hb₀
  set sol₁ := f2Sol tc hα₀' hgt₁ hb₁
  set f₂ := Set.IciExtend sol₀.1
  set g₂ := Set.IciExtend sol₁.1
  have hf₂c : ContinuousOn f₂ (Set.Ici α₀) := continuousOn_IciExtend sol₀.1
  have hg₂c : ContinuousOn g₂ (Set.Ici α₀') := continuousOn_IciExtend sol₁.1
  have hf₂b : BddAbove ((fun τ => |f₂ τ|) '' Set.Ici α₀) := bddAbove_abs_IciExtend sol₀.1 α₀
  have hg₂b : BddAbove ((fun τ => |g₂ τ|) '' Set.Ici α₀') := bddAbove_abs_IciExtend sol₁.1 α₀'
  have hbdd : BddAbove ((fun τ => |f₂ τ - g₂ τ|) '' Set.Ici α₀') :=
    bddAbove_abs_sub_IciExtend sol₀.1 sol₁.1 α₀'
  have hLf0 := hInt.L2_cont α₀ hmem₀ f₂ hf₂c hf₂b
  have hNf0 := hInt.N2_cont α₀ hmem₀ f₂ hf₂c hf₂b
  have hLfb0 := hInt.L2_bounds α₀ hmem₀ f₂ hf₂c hf₂b
  have hNfb0 := hInt.N2_bounds α₀ hmem₀ f₂ hf₂c hf₂b
  have hLg1 := hInt.L2_cont α₀' hmem₁ g₂ hg₂c hg₂b
  have hNg1 := hInt.N2_cont α₀' hmem₁ g₂ hg₂c hg₂b
  have hLgb1 := hInt.L2_bounds α₀' hmem₁ g₂ hg₂c hg₂b
  have hNgb1 := hInt.N2_bounds α₀' hmem₁ g₂ hg₂c hg₂b
  have hpos0 := F2Inf_pos_of_raw tc.a_pos hα₀ f₂ hLf0 hNf0 hLfb0 hNfb0
  have hpos1 := F2Inf_pos_of_raw tc.a_pos hα₀' g₂ hLg1 hNg1 hLgb1 hNgb1
  have hinv0 := inv_F2Inf_upper tc hmin hmem₀ f₂ hLf0 hNf0 hLfb0 hNfb0
  have hinv1 := inv_F2Inf_upper tc hmin hmem₁ g₂ hLg1 hNg1 hLgb1 hNgb1
  have hF2Inf_cross :=
    F2Inf_cross_bound tc hmin hInt hmem₀ hmem₁ hα f₂ g₂ hf₂c hg₂c hf₂b hg₂b hbdd
  have hδ₂_lip := f2Sol_cross_lip tc hmin_gt hInt hmem₀ hmem₁ hα
  have hF2Bar_le : F2Bar c tc.a α₀' ≤ F2Bar c tc.a αmin :=
    F2Bar_anti tc.a_pos.le hmin hmem₁.1
  have hF2Bar_nn := @F2Bar_nonneg c tc.a αmin tc.a_pos.le hmin.le
  have hδ₂_nn : 0 ≤ sSup ((fun τ => |f₂ τ - g₂ τ|) '' Set.Ici α₀') :=
    le_trans (abs_nonneg (f₂ α₀' - g₂ α₀')) (le_csSup hbdd ⟨α₀', le_rfl, rfl⟩)
  have hnum : |F2Inf L₂ N₂ tc.a α₀' g₂ - F2Inf L₂ N₂ tc.a α₀ f₂| ≤
      (F2Bar c tc.a αmin * crossDelta2Const tc c αmin αmax + crossF2Const tc c αmin) *
        |α₀ - α₀'| := by
    rw [abs_sub_comm]
    calc
      |F2Inf L₂ N₂ tc.a α₀ f₂ - F2Inf L₂ N₂ tc.a α₀' g₂| ≤
          F2Bar c tc.a α₀' * sSup ((fun τ => |f₂ τ - g₂ τ|) '' Set.Ici α₀') +
            crossF2Const tc c αmin * |α₀ - α₀'| := hF2Inf_cross
      _ ≤ F2Bar c tc.a αmin * (crossDelta2Const tc c αmin αmax * |α₀ - α₀'|) +
            crossF2Const tc c αmin * |α₀ - α₀'| :=
        add_le_add (mul_le_mul hF2Bar_le hδ₂_lip hδ₂_nn hF2Bar_nn) le_rfl
      _ = (F2Bar c tc.a αmin * crossDelta2Const tc c αmin αmax + crossF2Const tc c αmin) *
            |α₀ - α₀'| := by ring
  have hprod_inv :
      1 / F2Inf L₂ N₂ tc.a α₀ f₂ * (1 / F2Inf L₂ N₂ tc.a α₀' g₂) ≤
        (invF2InfUpper tc c αmin αmax) ^ 2 := by
    rw [sq]
    exact mul_le_mul hinv0 hinv1 (one_div_nonneg.2 hpos1.le)
      (invF2InfUpper_nonneg tc c (hmin.le.trans (hmem₀.1.trans hmem₀.2)))
  have hnum_nn : 0 ≤ (F2Bar c tc.a αmin * crossDelta2Const tc c αmin αmax +
      crossF2Const tc c αmin) * |α₀ - α₀'| :=
    mul_nonneg (add_nonneg (mul_nonneg hF2Bar_nn
      (crossDelta2Const_nonneg tc c hmin hmin_gt (hmin.le.trans (hmem₀.1.trans hmem₀.2))))
      (crossF2Const_nonneg tc c hmin)) (abs_nonneg _)
  have hid : 1 / F2Inf L₂ N₂ tc.a α₀ f₂ - 1 / F2Inf L₂ N₂ tc.a α₀' g₂ =
      (F2Inf L₂ N₂ tc.a α₀' g₂ - F2Inf L₂ N₂ tc.a α₀ f₂) *
        (1 / F2Inf L₂ N₂ tc.a α₀ f₂ * (1 / F2Inf L₂ N₂ tc.a α₀' g₂)) := by
    field_simp [hpos0.ne', hpos1.ne']
  rw [hid, abs_mul, abs_of_pos (mul_pos (one_div_pos.2 hpos0) (one_div_pos.2 hpos1)), B2Sharp_def]
  calc
    |F2Inf L₂ N₂ tc.a α₀' g₂ - F2Inf L₂ N₂ tc.a α₀ f₂| *
        (1 / F2Inf L₂ N₂ tc.a α₀ f₂ * (1 / F2Inf L₂ N₂ tc.a α₀' g₂)) ≤
        ((F2Bar c tc.a αmin * crossDelta2Const tc c αmin αmax + crossF2Const tc c αmin) *
          |α₀ - α₀'|) * (invF2InfUpper tc c αmin αmax) ^ 2 :=
      mul_le_mul hnum hprod_inv
        (mul_pos (one_div_pos.2 hpos0) (one_div_pos.2 hpos1)).le hnum_nn
    _ = (F2Bar c tc.a αmin * crossDelta2Const tc c αmin αmax + crossF2Const tc c αmin) *
          (invF2InfUpper tc c αmin αmax) ^ 2 * |α₀ - α₀'| := by ring

/-- Explicit Lipschitz continuity of `α₀ ↦ Φ(α₀, f₁^{α₀}, f₂^{α₀})` on
`[αmin, αmax] ⊆ (alpha01, alpha02)`. -/
theorem Phi_sol_lip_on_Icc (tc : ThermalConstants) {αmin αmax α₀ α₀' : ℝ}
    (hmin_gt : alpha01 tc c < αmin) (hmax_lt : αmax < alpha02 tc c)
    (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ αmin αmax)
    (hmem₀ : α₀ ∈ Set.Icc αmin αmax) (hmem₁ : α₀' ∈ Set.Icc αmin αmax) :
    |Phi tc L₁ N₁ L₂ N₂ α₀
        (Set.IccExtend (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hmem₀.1)).le
          (f1Sol tc (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hmem₀.1))
            (hmem₀.2.trans_lt hmax_lt)
            (hInt.toFixed hmem₀ (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hmem₀.1)))))
        (Set.IciExtend (f2Sol tc (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hmem₀.1))
          (hmin_gt.trans_le hmem₀.1)
          (hInt.toFixed hmem₀ (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hmem₀.1)))).1) -
      Phi tc L₁ N₁ L₂ N₂ α₀'
        (Set.IccExtend (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hmem₁.1)).le
          (f1Sol tc (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hmem₁.1))
            (hmem₁.2.trans_lt hmax_lt)
            (hInt.toFixed hmem₁ (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hmem₁.1)))))
        (Set.IciExtend (f2Sol tc (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hmem₁.1))
          (hmin_gt.trans_le hmem₁.1)
          (hInt.toFixed hmem₁ (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hmem₁.1)))).1)| ≤
      (tc.DStar * B1Sharp tc c αmax + B2Sharp tc c αmin αmax) * |α₀ - α₀'| := by
  have hmin : 0 < αmin := lt_trans (alpha01_pos tc c) hmin_gt
  suffices key : ∀ {x y : ℝ} (hx : x ∈ Set.Icc αmin αmax) (hy : y ∈ Set.Icc αmin αmax),
      x ≤ y →
      |Phi tc L₁ N₁ L₂ N₂ x
          (Set.IccExtend (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hx.1)).le
            (f1Sol tc (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hx.1))
              (hx.2.trans_lt hmax_lt)
              (hInt.toFixed hx (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hx.1)))))
          (Set.IciExtend (f2Sol tc (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hx.1))
            (hmin_gt.trans_le hx.1)
            (hInt.toFixed hx (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hx.1)))).1) -
        Phi tc L₁ N₁ L₂ N₂ y
          (Set.IccExtend (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hy.1)).le
            (f1Sol tc (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hy.1))
              (hy.2.trans_lt hmax_lt)
              (hInt.toFixed hy (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hy.1)))))
          (Set.IciExtend (f2Sol tc (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hy.1))
            (hmin_gt.trans_le hy.1)
            (hInt.toFixed hy (lt_trans (alpha01_pos tc c) (hmin_gt.trans_le hy.1)))).1)| ≤
        (tc.DStar * B1Sharp tc c αmax + B2Sharp tc c αmin αmax) * |x - y| by
    rcases le_total α₀ α₀' with hle | hle
    · exact key hmem₀ hmem₁ hle
    · rw [abs_sub_comm, abs_sub_comm α₀ α₀']
      exact key hmem₁ hmem₀ hle
  intro x y hx hy hxy
  rw [Phi_def, Phi_def]
  have hid : ∀ a1 a2 b1 b2 : ℝ, (tc.DStar * a1 - b1) - (tc.DStar * a2 - b2) =
      tc.DStar * (a1 - a2) + (b2 - b1) := fun _ _ _ _ => by ring
  rw [hid]
  have hE1 := E1_sol_cross_lip tc hmin hmax_lt hInt hx hy hxy
  have hF2 := inv_F2Inf_sol_cross_lip tc hmin_gt hInt hx hy hxy
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos tc.DStar_pos, abs_sub_comm (1 / F2Inf L₂ N₂ tc.a y _)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hE1 tc.DStar_pos.le) hF2).trans_eq (by ring)

end SolidCrossAlpha

end Papers.arxiv_2311_03086

end
