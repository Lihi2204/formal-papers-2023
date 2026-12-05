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

public import Papers.arxiv_2311_03086.FixedPoint

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cross-`α₀` Lipschitz Estimates for Fixed-Point Solutions

Uniform Lipschitz continuity estimates comparing `(f1Sol α₀, f2Sol α₀)` and `Phi α₀` across
different interface parameters `α₀ ≤ α̃₀` inside `[αmin, αmax] ⊆ (alpha01, alpha02)`. These
estimates resolve both the continuity gap in Theorem 2 (`thmExistenciaalpha0`) and the repaired
uniqueness inequalities (`B1Sharp`, `B2Sharp`) replacing the defective `(A2)`, `(B1)`, `(B2)`
conditions in Theorem 3.

## Main declarations

* `crossF1Const`, `crossDelta1Const`, `B1Sharp`: Repaired cross-`α₀` liquid-phase Lipschitz
  constants on `[αmin, αmax]`.
* `crossE2Const`, `crossF2Const`, `invF2InfUpper`, `crossDelta2Const`, `B2Sharp`: Repaired
  cross-`α₀` solid-phase Lipschitz constants on `[αmin, αmax]`.
* `Phi_sol_lip_on_Icc`: Explicit Lipschitz bound for `α₀ ↦ Phi ... α₀ (f1Sol α₀) (f2Sol α₀)` on
  any compact subinterval `[αmin, αmax] ⊆ (alpha01, alpha02)`.

## Source correspondence

Supports the corrected proofs of Section 3.2, Theorems 2 and 3
of `BoBrKhNa-ArXiv-6-11-23.tex` (`arXiv:2311.03086v1`).

## Formalization notes

See `Papers/arxiv_2311_03086/README.md#formalization-notes` (Theorem 2 continuity and Theorem 3
cross-`α₀` terms).
-/

public section

namespace Papers.arxiv_2311_03086

open Filter MeasureTheory Set

open scoped BoundedContinuousFunction Topology

section ConstantsAndMonotonicity

/-- Cross-`α₀` Lipschitz remainder constant for `F₁` on `[αmin, αmax]`. -/
noncomputable def crossF1Const (tc : ThermalConstants) (c : GrowthExponents)
    (αmax : ℝ) : ℝ :=
  (tc.a * c.N1M / (c.L1m ^ 2 * (c.μ - c.ν + 1) * (2 * c.μ - c.ν + 1))) *
    αmax ^ (2 * c.μ - c.ν + 1)

theorem crossF1Const_def (tc : ThermalConstants) (c : GrowthExponents) (αmax : ℝ) :
    crossF1Const tc c αmax =
      (tc.a * c.N1M / (c.L1m ^ 2 * (c.μ - c.ν + 1) * (2 * c.μ - c.ν + 1))) *
        αmax ^ (2 * c.μ - c.ν + 1) := by
  unfold crossF1Const; rfl

/-- Cross-`α₀` Lipschitz constant for `f₁^{α₀}` on `[αmin, αmax]` (`αmax < α₀₂`). -/
noncomputable def crossDelta1Const (tc : ThermalConstants) (c : GrowthExponents)
    (αmax : ℝ) : ℝ :=
  (2 * tc.DStar * crossF1Const tc c αmax + tc.DStar * αmax ^ (c.μ - 1) / c.L1m) /
    (1 - phi tc c αmax)

theorem crossDelta1Const_def (tc : ThermalConstants) (c : GrowthExponents) (αmax : ℝ) :
    crossDelta1Const tc c αmax =
      (2 * tc.DStar * crossF1Const tc c αmax + tc.DStar * αmax ^ (c.μ - 1) / c.L1m) /
        (1 - phi tc c αmax) := by
  unfold crossDelta1Const; rfl

/-- Repaired liquid-phase cross-`α₀` constant `B₁*` for `H₁ ≤ B₁* |α₀ - α̃₀|`. -/
noncomputable def B1Sharp (tc : ThermalConstants) (c : GrowthExponents) (αmax : ℝ) : ℝ :=
  E1Bar c tc.a αmax * crossDelta1Const tc c αmax +
    tc.a * (c.N1M / c.L1m) * (1 / (c.μ - c.ν + 1) + 1) * αmax ^ (c.μ - c.ν + 1)

theorem B1Sharp_def (tc : ThermalConstants) (c : GrowthExponents) (αmax : ℝ) :
    B1Sharp tc c αmax = E1Bar c tc.a αmax * crossDelta1Const tc c αmax +
      tc.a * (c.N1M / c.L1m) * (1 / (c.μ - c.ν + 1) + 1) * αmax ^ (c.μ - c.ν + 1) := by
  unfold B1Sharp; rfl

/-- Cross-`α₀` Lipschitz remainder constant for `E₂` on `[αmin, αmax]`. -/
noncomputable def crossE2Const (tc : ThermalConstants) (c : GrowthExponents)
    (αmin : ℝ) : ℝ :=
  tc.a * (c.N2M / c.L2m) * (1 + 1 / (c.β - c.σ - 1)) * αmin ^ (c.σ - c.β + 1)

theorem crossE2Const_def (tc : ThermalConstants) (c : GrowthExponents) (αmin : ℝ) :
    crossE2Const tc c αmin =
      tc.a * (c.N2M / c.L2m) * (1 + 1 / (c.β - c.σ - 1)) * αmin ^ (c.σ - c.β + 1) := by
  unfold crossE2Const; rfl

/-- Cross-`α₀` Lipschitz remainder constant for `F₂` and `F₂(·, +∞)` on `[αmin, αmax]`. -/
noncomputable def crossF2Const (tc : ThermalConstants) (c : GrowthExponents)
    (αmin : ℝ) : ℝ :=
  1 / (c.L2m * αmin ^ (c.β + 1)) +
    crossE2Const tc c αmin / (c.L2m * c.β * αmin ^ c.β)

theorem crossF2Const_def (tc : ThermalConstants) (c : GrowthExponents) (αmin : ℝ) :
    crossF2Const tc c αmin = 1 / (c.L2m * αmin ^ (c.β + 1)) +
      crossE2Const tc c αmin / (c.L2m * c.β * αmin ^ c.β) := by
  unfold crossF2Const; rfl

/-- Uniform upper bound on `1 / F₂(α₀, +∞, f₂)` for `α₀ ∈ [αmin, αmax]`. -/
noncomputable def invF2InfUpper (tc : ThermalConstants) (c : GrowthExponents)
    (αmin αmax : ℝ) : ℝ :=
  c.L2M * c.β * αmax ^ c.β *
    Real.exp (tc.a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / αmin ^ (c.β - c.σ - 2))

theorem invF2InfUpper_def (tc : ThermalConstants) (c : GrowthExponents) (αmin αmax : ℝ) :
    invF2InfUpper tc c αmin αmax = c.L2M * c.β * αmax ^ c.β *
      Real.exp (tc.a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / αmin ^ (c.β - c.σ - 2)) := by
  unfold invF2InfUpper; rfl

/-- Cross-`α₀` Lipschitz constant for `f₂^{α₀}` on `[αmin, αmax]` (`α₀₁ < αmin`). -/
noncomputable def crossDelta2Const (tc : ThermalConstants) (c : GrowthExponents)
    (αmin αmax : ℝ) : ℝ :=
  2 * invF2InfUpper tc c αmin αmax * crossF2Const tc c αmin / (1 - phiHat tc c αmin)

theorem crossDelta2Const_def (tc : ThermalConstants) (c : GrowthExponents)
    (αmin αmax : ℝ) :
    crossDelta2Const tc c αmin αmax =
      2 * invF2InfUpper tc c αmin αmax * crossF2Const tc c αmin /
        (1 - phiHat tc c αmin) := by
  unfold crossDelta2Const; rfl

/-- Repaired solid-phase cross-`α₀` constant `B₂*` for `H₂ ≤ B₂* |α₀ - α̃₀|`. -/
noncomputable def B2Sharp (tc : ThermalConstants) (c : GrowthExponents)
    (αmin αmax : ℝ) : ℝ :=
  (F2Bar c tc.a αmin * crossDelta2Const tc c αmin αmax + crossF2Const tc c αmin) *
    (invF2InfUpper tc c αmin αmax) ^ 2

theorem B2Sharp_def (tc : ThermalConstants) (c : GrowthExponents) (αmin αmax : ℝ) :
    B2Sharp tc c αmin αmax =
      (F2Bar c tc.a αmin * crossDelta2Const tc c αmin αmax + crossF2Const tc c αmin) *
        (invF2InfUpper tc c αmin αmax) ^ 2 := by
  unfold B2Sharp; rfl

theorem crossF1Const_nonneg (tc : ThermalConstants) (c : GrowthExponents) {αmax : ℝ}
    (h : 0 ≤ αmax) : 0 ≤ crossF1Const tc c αmax := by
  rw [crossF1Const_def]
  exact mul_nonneg (div_nonneg (mul_nonneg tc.a_pos.le c.N1M_pos.le)
    (mul_pos (mul_pos (sq_pos_of_pos c.L1m_pos) (by linarith [c.ν_lt_μ]))
      (by linarith [c.one_lt_μ, c.ν_lt_μ])).le) (Real.rpow_nonneg h _)

theorem crossDelta1Const_nonneg (tc : ThermalConstants) (c : GrowthExponents) {αmax : ℝ}
    (h0 : 0 ≤ αmax) (hlt : αmax < alpha02 tc c) :
    0 ≤ crossDelta1Const tc c αmax := by
  rw [crossDelta1Const_def]
  have hden : 0 < 1 - phi tc c αmax := by
    rcases eq_or_lt_of_le h0 with rfl | hpos
    · rw [phi_zero]; norm_num
    · linarith [(phi_lt_one_iff tc c hpos).2 hlt]
  exact div_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two tc.DStar_pos.le)
    (crossF1Const_nonneg tc c h0)) (div_nonneg (mul_nonneg tc.DStar_pos.le
    (Real.rpow_nonneg h0 _)) c.L1m_pos.le)) hden.le

theorem B1Sharp_nonneg (tc : ThermalConstants) (c : GrowthExponents) {αmax : ℝ}
    (h0 : 0 ≤ αmax) (hlt : αmax < alpha02 tc c) : 0 ≤ B1Sharp tc c αmax := by
  rw [B1Sharp_def]
  exact add_nonneg (mul_nonneg (E1Bar_nonneg tc.a_pos.le h0) (crossDelta1Const_nonneg tc c h0 hlt))
    (mul_nonneg (mul_nonneg (mul_nonneg tc.a_pos.le (div_nonneg c.N1M_pos.le c.L1m_pos.le))
      (add_nonneg (div_nonneg zero_le_one (by linarith [c.ν_lt_μ])) zero_le_one))
      (Real.rpow_nonneg h0 _))

theorem crossE2Const_nonneg (tc : ThermalConstants) (c : GrowthExponents) {αmin : ℝ}
    (h0 : 0 ≤ αmin) : 0 ≤ crossE2Const tc c αmin := by
  rw [crossE2Const_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg tc.a_pos.le (div_nonneg c.N2M_pos.le c.L2m_pos.le))
    (add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith [c.σ_add_two_lt_β]))))
    (Real.rpow_nonneg h0 _)

theorem crossF2Const_nonneg (tc : ThermalConstants) (c : GrowthExponents) {αmin : ℝ}
    (h0 : 0 < αmin) : 0 ≤ crossF2Const tc c αmin := by
  rw [crossF2Const_def]
  exact add_nonneg
    (div_nonneg zero_le_one (mul_nonneg c.L2m_pos.le (Real.rpow_nonneg h0.le _)))
    (div_nonneg (crossE2Const_nonneg tc c h0.le)
      (mul_nonneg (mul_nonneg c.L2m_pos.le c.β_pos.le) (Real.rpow_nonneg h0.le _)))

theorem invF2InfUpper_nonneg (tc : ThermalConstants) (c : GrowthExponents) {αmin αmax : ℝ}
    (hmax : 0 ≤ αmax) : 0 ≤ invF2InfUpper tc c αmin αmax := by
  rw [invF2InfUpper_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg c.L2M_pos.le c.β_pos.le)
    (Real.rpow_nonneg hmax _)) (Real.exp_pos _).le

theorem crossDelta2Const_nonneg (tc : ThermalConstants) (c : GrowthExponents)
    {αmin αmax : ℝ} (hmin : 0 < αmin) (hgt : alpha01 tc c < αmin) (hmax : 0 ≤ αmax) :
    0 ≤ crossDelta2Const tc c αmin αmax := by
  rw [crossDelta2Const_def]
  have hden : 0 < 1 - phiHat tc c αmin := by
    linarith [(phiHat_lt_one_iff tc c hmin).2 hgt]
  exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (invF2InfUpper_nonneg tc c hmax))
    (crossF2Const_nonneg tc c hmin)) hden.le

theorem B2Sharp_nonneg (tc : ThermalConstants) (c : GrowthExponents) {αmin αmax : ℝ}
    (hmin : 0 < αmin) (hgt : alpha01 tc c < αmin) (hmax : 0 ≤ αmax) :
    0 ≤ B2Sharp tc c αmin αmax := by
  rw [B2Sharp_def]
  exact mul_nonneg (add_nonneg (mul_nonneg (F2Bar_nonneg tc.a_pos.le hmin.le)
    (crossDelta2Const_nonneg tc c hmin hgt hmax)) (crossF2Const_nonneg tc c hmin))
    (sq_nonneg _)

theorem E1Bar_mono {c : GrowthExponents} {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hxy : x ≤ y) : E1Bar c a x ≤ E1Bar c a y := by
  rw [E1Bar_def, E1Bar_def]
  have h1 : x ^ (c.μ + 1) ≤ y ^ (c.μ + 1) :=
    Real.rpow_le_rpow hx hxy (by linarith [c.μ_pos])
  have h2 : x ^ (2 * c.μ - c.ν + 1) ≤ y ^ (2 * c.μ - c.ν + 1) :=
    Real.rpow_le_rpow hx hxy (by linarith [c.one_lt_μ, c.ν_lt_μ])
  have hya : 0 ≤ y * a / c.L1m := div_nonneg (mul_nonneg (hx.trans hxy) ha) c.L1m_pos.le
  have hL : 0 ≤ x * a / c.L1m := div_nonneg (mul_nonneg hx ha) c.L1m_pos.le
  have hLxy : x * a / c.L1m ≤ y * a / c.L1m :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxy ha) c.L1m_pos.le
  have hp1 : c.N1Bar * x ^ (c.μ + 1) / (c.μ + 1) ≤ c.N1Bar * y ^ (c.μ + 1) / (c.μ + 1) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 c.N1Bar_nonneg)
      (by linarith [c.μ_pos])
  have hp2 :
      (c.L1Bar * c.N1M / c.L1m) * x ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1) ≤
      (c.L1Bar * c.N1M / c.L1m) * y ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2
      (div_nonneg (mul_nonneg c.L1Bar_nonneg c.N1M_pos.le) c.L1m_pos.le))
      (by linarith [c.one_lt_μ, c.ν_lt_μ])
  have hsum_nn : 0 ≤ c.N1Bar * x ^ (c.μ + 1) / (c.μ + 1) +
      (c.L1Bar * c.N1M / c.L1m) * x ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1) :=
    add_nonneg (div_nonneg (mul_nonneg c.N1Bar_nonneg (Real.rpow_nonneg hx _))
      (by linarith [c.μ_pos]))
      (div_nonneg (mul_nonneg (div_nonneg (mul_nonneg c.L1Bar_nonneg c.N1M_pos.le) c.L1m_pos.le)
        (Real.rpow_nonneg hx _)) (by linarith [c.one_lt_μ, c.ν_lt_μ]))
  exact mul_le_mul hLxy (add_le_add hp1 hp2) hsum_nn hya

private theorem E2Bar_eq_rpow {c : GrowthExponents} {a x : ℝ} (hx : 0 < x) :
    E2Bar c a x = (a / c.L2m) *
      (c.N2Bar / (c.β - 1) * x ^ (-(c.β - 2)) +
        (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) * x ^ (-(2 * c.β - c.σ - 2))) := by
  rw [E2Bar_def]
  have h1 : x / x ^ (c.β - 1) = x ^ (-(c.β - 2)) := by
    calc
      x / x ^ (c.β - 1) = x ^ (1 : ℝ) / x ^ (c.β - 1) := by rw [Real.rpow_one]
      _ = x ^ (-(c.β - 2)) := by rw [← Real.rpow_sub hx]; congr 1; ring
  have h2 : x / x ^ (2 * c.β - c.σ - 1) = x ^ (-(2 * c.β - c.σ - 2)) := by
    calc
      x / x ^ (2 * c.β - c.σ - 1) = x ^ (1 : ℝ) / x ^ (2 * c.β - c.σ - 1) := by rw [Real.rpow_one]
      _ = x ^ (-(2 * c.β - c.σ - 2)) := by rw [← Real.rpow_sub hx]; congr 1; ring
  rw [← h1, ← h2]; ring

theorem E2Bar_anti {c : GrowthExponents} {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x)
    (hxy : x ≤ y) : E2Bar c a y ≤ E2Bar c a x := by
  have hy := lt_of_lt_of_le hx hxy
  rw [E2Bar_eq_rpow hx, E2Bar_eq_rpow hy]
  have hp1 : y ^ (-(c.β - 2)) ≤ x ^ (-(c.β - 2)) :=
    Real.rpow_le_rpow_of_nonpos hx hxy (by linarith [c.two_lt_β])
  have hp2 : y ^ (-(2 * c.β - c.σ - 2)) ≤ x ^ (-(2 * c.β - c.σ - 2)) :=
    Real.rpow_le_rpow_of_nonpos hx hxy (by linarith [c.σ_add_two_lt_β, c.β_pos])
  have hc0 : 0 ≤ a / c.L2m := div_nonneg ha c.L2m_pos.le
  have hc1 : 0 ≤ c.N2Bar / (c.β - 1) := div_nonneg c.N2Bar_nonneg (by linarith [c.two_lt_β])
  have hc2 : 0 ≤ c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1)) :=
    div_nonneg (mul_nonneg c.L2Bar_nonneg c.N2M_pos.le)
      (mul_pos c.L2m_pos (by linarith [c.σ_add_two_lt_β, c.β_pos])).le
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hp1 hc1) (mul_le_mul_of_nonneg_left hp2 hc2)) hc0

private theorem F2Bar_eq_rpow {c : GrowthExponents} {a x : ℝ} (hx : 0 < x) :
    F2Bar c a x = (a / (c.β * c.L2m ^ 2)) *
        (c.N2Bar / (c.β - 1) * x ^ (-(2 * c.β - 2)) +
          (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) *
            x ^ (-(3 * c.β - c.σ - 2))) +
      c.L2Bar / (2 * c.β * c.L2m ^ 2) * x ^ (-(2 * c.β)) := by
  rw [F2Bar_def]
  have h1 : x / x ^ (c.β - 1) / x ^ c.β = x ^ (-(2 * c.β - 2)) := by
    rw [div_div, ← Real.rpow_add hx]
    calc
      x / x ^ (c.β - 1 + c.β) = x ^ (1 : ℝ) / x ^ (c.β - 1 + c.β) := by rw [Real.rpow_one]
      _ = x ^ (-(2 * c.β - 2)) := by rw [← Real.rpow_sub hx]; congr 1; ring
  have h2 : x / x ^ (2 * c.β - c.σ - 1) / x ^ c.β = x ^ (-(3 * c.β - c.σ - 2)) := by
    rw [div_div, ← Real.rpow_add hx]
    calc
      x / x ^ (2 * c.β - c.σ - 1 + c.β) =
          x ^ (1 : ℝ) / x ^ (2 * c.β - c.σ - 1 + c.β) := by rw [Real.rpow_one]
      _ = x ^ (-(3 * c.β - c.σ - 2)) := by rw [← Real.rpow_sub hx]; congr 1; ring
  have h3 : 1 / x ^ (2 * c.β) = x ^ (-(2 * c.β)) := by rw [Real.rpow_neg hx.le, one_div]
  have hxb : x ^ c.β ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  rw [← h1, ← h2, ← h3]
  field_simp [hxb]

theorem F2Bar_anti {c : GrowthExponents} {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x)
    (hxy : x ≤ y) : F2Bar c a y ≤ F2Bar c a x := by
  have hy := lt_of_lt_of_le hx hxy
  rw [F2Bar_eq_rpow hx, F2Bar_eq_rpow hy]
  have hp1 : y ^ (-(2 * c.β - 2)) ≤ x ^ (-(2 * c.β - 2)) :=
    Real.rpow_le_rpow_of_nonpos hx hxy (by linarith [c.two_lt_β])
  have hp2 : y ^ (-(3 * c.β - c.σ - 2)) ≤ x ^ (-(3 * c.β - c.σ - 2)) :=
    Real.rpow_le_rpow_of_nonpos hx hxy (by linarith [c.σ_add_two_lt_β, c.β_pos])
  have hp3 : y ^ (-(2 * c.β)) ≤ x ^ (-(2 * c.β)) :=
    Real.rpow_le_rpow_of_nonpos hx hxy (by linarith [c.two_lt_β])
  have hc0 : 0 ≤ a / (c.β * c.L2m ^ 2) :=
    div_nonneg ha (mul_pos c.β_pos (sq_pos_of_pos c.L2m_pos)).le
  have hc1 : 0 ≤ c.N2Bar / (c.β - 1) := div_nonneg c.N2Bar_nonneg (by linarith [c.two_lt_β])
  have hc2 : 0 ≤ c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1)) :=
    div_nonneg (mul_nonneg c.L2Bar_nonneg c.N2M_pos.le)
      (mul_pos c.L2m_pos (by linarith [c.σ_add_two_lt_β, c.β_pos])).le
  have hc3 : 0 ≤ c.L2Bar / (2 * c.β * c.L2m ^ 2) :=
    div_nonneg c.L2Bar_nonneg (mul_pos (by linarith [c.β_pos]) (sq_pos_of_pos c.L2m_pos)).le
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hp1 hc1) (mul_le_mul_of_nonneg_left hp2 hc2)) hc0)
    (mul_le_mul_of_nonneg_left hp3 hc3)

end ConstantsAndMonotonicity

section Helpers

private theorem integral_zero_rpow {η r : ℝ} (hr : -1 < r) :
    ∫ s in (0 : ℝ)..η, s ^ r = η ^ (r + 1) / (r + 1) := by
  rw [integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]

private theorem intervalIntegrable_zero_rpow {η r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun s : ℝ => s ^ r) volume 0 η :=
  intervalIntegral.intervalIntegrable_rpow' hr

private theorem continuousOn_IccExtend {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (f₁ : C0 α₀) :
    ContinuousOn (Set.IccExtend hα₀ f₁) (Set.Icc 0 α₀) := by
  have hp : Continuous (Set.projIcc (0 : ℝ) α₀ hα₀) :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  exact (f₁.continuous.comp hp).continuousOn

end Helpers

section LiquidCrossAlpha

variable {c : GrowthExponents} {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ}

private theorem N1_div_L1_lip_pt {a α₀ : ℝ} (ha : 0 < a) (hα₀ : 0 < α₀) (f₁ g₁ : ℝ → ℝ)
    (hLf : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀)) (hNf : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hLg : ContinuousOn (L₁ g₁) (Set.Ioc 0 α₀)) (hNg : ContinuousOn (N₁ g₁) (Set.Ioc 0 α₀))
    (hLfb : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hNfb : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ f₁ s ∧ N₁ f₁ s ≤ c.N1M * s ^ (-c.ν))
    (hLgb : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ g₁ s ∧ L₁ g₁ s ≤ c.L1M * s ^ (-c.μ))
    (hNgb : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ g₁ s ∧ N₁ g₁ s ≤ c.N1M * s ^ (-c.ν))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hLlip : ∀ s ∈ Set.Ioc 0 α₀, |L₁ f₁ s - L₁ g₁ s| ≤ c.L1Bar * δ)
    (hNlip : ∀ s ∈ Set.Ioc 0 α₀, |N₁ f₁ s - N₁ g₁ s| ≤ c.N1Bar * δ)
    {η : ℝ} (hη0 : 0 ≤ η) (hηα : η ≤ α₀) :
    α₀ * a * ∫ s in (0 : ℝ)..η, |N₁ f₁ s / L₁ f₁ s - N₁ g₁ s / L₁ g₁ s| ≤
      (α₀ * a / c.L1m * (c.N1Bar * η ^ (c.μ + 1) / (c.μ + 1) +
        (c.L1Bar * c.N1M / c.L1m) * η ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1))) * δ := by
  have hintf := intervalIntegrable_N1_div_L1 f₁ hLf hNf hLfb hNfb hη0 hηα
  have hintg := intervalIntegrable_N1_div_L1 g₁ hLg hNg hLgb hNgb hη0 hηα
  have hint_diff :
      IntervalIntegrable (fun s => |N₁ f₁ s / L₁ f₁ s - N₁ g₁ s / L₁ g₁ s|) volume 0 η :=
    (hintf.sub hintg).abs
  have hr1 : -1 < c.μ := by linarith [c.μ_pos]
  have hr2 : -1 < 2 * c.μ - c.ν := by linarith [c.one_lt_μ, c.ν_lt_μ]
  have hmaj : IntervalIntegrable (fun s =>
      ((c.N1Bar * δ / c.L1m) * s ^ c.μ +
        (c.L1Bar * δ * c.N1M / c.L1m ^ 2) * s ^ (2 * c.μ - c.ν))) volume 0 η :=
    ((intervalIntegrable_zero_rpow hr1).const_mul _).add
      ((intervalIntegrable_zero_rpow hr2).const_mul _)
  have hpt : ∫ s in (0 : ℝ)..η, |N₁ f₁ s / L₁ f₁ s - N₁ g₁ s / L₁ g₁ s| ≤
      ∫ s in (0 : ℝ)..η,
        ((c.N1Bar * δ / c.L1m) * s ^ c.μ +
          (c.L1Bar * δ * c.N1M / c.L1m ^ 2) * s ^ (2 * c.μ - c.ν)) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hη0 hint_diff hmaj fun s hs => ?_
    have hs0 := hs.1
    have hsm : s ∈ Set.Ioc 0 α₀ := ⟨hs0, hs.2.le.trans hηα⟩
    have hLfpos := lt_of_lt_of_le (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)) (hLfb s hsm).1
    have hLgpos := lt_of_lt_of_le (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)) (hLgb s hsm).1
    have hNg_nn : 0 ≤ N₁ g₁ s :=
      le_trans (mul_pos c.N1m_pos (Real.rpow_pos_of_pos hs0 _)).le (hNgb s hsm).1
    have hdiff : N₁ f₁ s / L₁ f₁ s - N₁ g₁ s / L₁ g₁ s =
        (N₁ f₁ s - N₁ g₁ s) / L₁ f₁ s + N₁ g₁ s * (L₁ g₁ s - L₁ f₁ s) / (L₁ f₁ s * L₁ g₁ s) := by
      field_simp [hLfpos.ne', hLgpos.ne']; ring
    rw [hdiff]
    calc
      |(N₁ f₁ s - N₁ g₁ s) / L₁ f₁ s + N₁ g₁ s * (L₁ g₁ s - L₁ f₁ s) / (L₁ f₁ s * L₁ g₁ s)| ≤
          |N₁ f₁ s - N₁ g₁ s| / L₁ f₁ s +
            N₁ g₁ s * |L₁ f₁ s - L₁ g₁ s| / (L₁ f₁ s * L₁ g₁ s) := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_div, abs_of_pos hLfpos, abs_div, abs_mul, abs_of_nonneg hNg_nn,
          abs_sub_comm (L₁ g₁ s), abs_of_pos (mul_pos hLfpos hLgpos)]
      _ ≤ (c.N1Bar * δ) / (c.L1m * s ^ (-c.μ)) +
            (c.N1M * s ^ (-c.ν)) * (c.L1Bar * δ) /
              ((c.L1m * s ^ (-c.μ)) * (c.L1m * s ^ (-c.μ))) := by
        refine add_le_add ?_ ?_
        · exact div_le_div₀ (mul_nonneg c.N1Bar_nonneg hδ) (hNlip s hsm)
            (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)) (hLfb s hsm).1
        · exact div_le_div₀ (mul_nonneg (mul_nonneg c.N1M_pos.le (Real.rpow_nonneg hs0.le _))
            (mul_nonneg c.L1Bar_nonneg hδ))
            (mul_le_mul (hNgb s hsm).2 (hLlip s hsm)
              (abs_nonneg _) (mul_nonneg c.N1M_pos.le (Real.rpow_nonneg hs0.le _)))
            (mul_pos (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _))
              (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)))
            (mul_le_mul (hLfb s hsm).1 (hLgb s hsm).1
              (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)).le hLfpos.le)
      _ = (c.N1Bar * δ / c.L1m) * s ^ c.μ +
            (c.L1Bar * δ * c.N1M / c.L1m ^ 2) * s ^ (2 * c.μ - c.ν) := by
        have h1 : s ^ (-c.μ) = (s ^ c.μ)⁻¹ := Real.rpow_neg hs0.le _
        have h2' : s ^ (-c.ν) / (s ^ (-c.μ) * s ^ (-c.μ)) = s ^ (2 * c.μ - c.ν) := by
          rw [← Real.rpow_add hs0, ← Real.rpow_sub hs0]; congr 1; ring
        have hmu : s ^ c.μ ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
        calc
          (c.N1Bar * δ) / (c.L1m * s ^ (-c.μ)) +
              (c.N1M * s ^ (-c.ν)) * (c.L1Bar * δ) /
                ((c.L1m * s ^ (-c.μ)) * (c.L1m * s ^ (-c.μ))) =
              (c.N1Bar * δ / c.L1m) * s ^ c.μ +
                (c.L1Bar * δ * c.N1M / c.L1m ^ 2) *
                  (s ^ (-c.ν) / (s ^ (-c.μ) * s ^ (-c.μ))) := by rw [h1]; field_simp [hmu]
          _ = _ := by rw [h2']
  have hev : ∫ s in (0 : ℝ)..η,
        ((c.N1Bar * δ / c.L1m) * s ^ c.μ +
          (c.L1Bar * δ * c.N1M / c.L1m ^ 2) * s ^ (2 * c.μ - c.ν)) =
      ((c.N1Bar / c.L1m) * (η ^ (c.μ + 1) / (c.μ + 1)) +
        (c.L1Bar * c.N1M / c.L1m ^ 2) * (η ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1))) *
          δ := by
    rw [intervalIntegral.integral_add ((intervalIntegrable_zero_rpow hr1).const_mul _)
      ((intervalIntegrable_zero_rpow hr2).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_zero_rpow hr1, integral_zero_rpow hr2]
    ring
  calc
    α₀ * a * ∫ s in (0 : ℝ)..η, |N₁ f₁ s / L₁ f₁ s - N₁ g₁ s / L₁ g₁ s| ≤
        α₀ * a * (((c.N1Bar / c.L1m) * (η ^ (c.μ + 1) / (c.μ + 1)) +
          (c.L1Bar * c.N1M / c.L1m ^ 2) *
            (η ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1))) * δ) :=
      mul_le_mul_of_nonneg_left (hpt.trans_eq hev) (mul_pos hα₀ ha).le
    _ = _ := by ring

/-- Pointwise cross-`α₀` difference bound on `E₁(0, s, f₁) - E₁(0, s, g₁)` for `α₀ ≤ α₀'`. -/
private theorem E1_cross_pointwise (tc : ThermalConstants) {αmin αmax α₀ α₀' : ℝ}
    (hmin : 0 < αmin) (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ αmin αmax)
    (hmem₀ : α₀ ∈ Set.Icc αmin αmax) (hmem₁ : α₀' ∈ Set.Icc αmin αmax) (hα : α₀ ≤ α₀')
    (f₁ g₁ : ℝ → ℝ) (hf₁c : ContinuousOn f₁ (Set.Icc 0 α₀))
    (hg₁c : ContinuousOn g₁ (Set.Icc 0 α₀'))
    {s : ℝ} (hs0 : 0 ≤ s) (hsα : s ≤ α₀) :
    |E1 L₁ N₁ tc.a α₀ s f₁ - E1 L₁ N₁ tc.a α₀' s g₁| ≤
      (α₀ * tc.a / c.L1m * (c.N1Bar * s ^ (c.μ + 1) / (c.μ + 1) +
        (c.L1Bar * c.N1M / c.L1m) * s ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1))) *
          sSup ((fun τ => |f₁ τ - g₁ τ|) '' Set.Icc 0 α₀) +
        (tc.a * c.N1M / (c.L1m * (c.μ - c.ν + 1))) * s ^ (c.μ - c.ν + 1) * |α₀ - α₀'| := by
  have hα₀ : 0 < α₀ := hmin.trans_le hmem₀.1
  have hα₀' : 0 < α₀' := hmin.trans_le hmem₁.1
  have hg₁c0 : ContinuousOn g₁ (Set.Icc 0 α₀) := hg₁c.mono (Set.Icc_subset_Icc_right hα)
  have hLf := hInt.L1_cont α₀ hmem₀ f₁ hf₁c
  have hNf := hInt.N1_cont α₀ hmem₀ f₁ hf₁c
  have hLg0 := hInt.L1_cont α₀ hmem₀ g₁ hg₁c0
  have hNg0 := hInt.N1_cont α₀ hmem₀ g₁ hg₁c0
  have hLfb := hInt.L1_bounds α₀ hmem₀ f₁ hf₁c
  have hNfb := hInt.N1_bounds α₀ hmem₀ f₁ hf₁c
  have hLgb0 := hInt.L1_bounds α₀ hmem₀ g₁ hg₁c0
  have hNgb0 := hInt.N1_bounds α₀ hmem₀ g₁ hg₁c0
  have hintf := intervalIntegrable_N1_div_L1 f₁ hLf hNf hLfb hNfb hs0 hsα
  have hintg := intervalIntegrable_N1_div_L1 g₁ hLg0 hNg0 hLgb0 hNgb0 hs0 hsα
  set δ₁ := sSup ((fun τ => |f₁ τ - g₁ τ|) '' Set.Icc 0 α₀)
  have hδ₁ : 0 ≤ δ₁ := le_trans (abs_nonneg (f₁ 0 - g₁ 0))
    (le_csSup (isCompact_Icc.image_of_continuousOn ((hf₁c.sub hg₁c0).abs)).bddAbove
      ⟨0, Set.left_mem_Icc.2 hα₀.le, rfl⟩)
  have hnn_f : 0 ≤ α₀ * tc.a * ∫ τ in (0 : ℝ)..s, N₁ f₁ τ / L₁ f₁ τ := by
    refine mul_nonneg (mul_nonneg hα₀.le tc.a_pos.le) ?_
    rw [intervalIntegral.integral_of_le hs0]
    refine setIntegral_nonneg measurableSet_Ioc fun τ hτ => ?_
    have hτm : τ ∈ Set.Ioc 0 α₀ := ⟨hτ.1, hτ.2.trans hsα⟩
    exact div_nonneg (le_trans (mul_pos c.N1m_pos (Real.rpow_pos_of_pos hτ.1 _)).le
      (hNfb τ hτm).1) (le_trans (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hτ.1 _)).le
      (hLfb τ hτm).1)
  have hnn_g : 0 ≤ α₀' * tc.a * ∫ τ in (0 : ℝ)..s, N₁ g₁ τ / L₁ g₁ τ := by
    refine mul_nonneg (mul_nonneg hα₀'.le tc.a_pos.le) ?_
    rw [intervalIntegral.integral_of_le hs0]
    refine setIntegral_nonneg measurableSet_Ioc fun τ hτ => ?_
    have hτm : τ ∈ Set.Ioc 0 α₀ := ⟨hτ.1, hτ.2.trans hsα⟩
    exact div_nonneg (le_trans (mul_pos c.N1m_pos (Real.rpow_pos_of_pos hτ.1 _)).le
      (hNgb0 τ hτm).1) (le_trans (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hτ.1 _)).le
      (hLgb0 τ hτm).1)
  have h1 : |E1 L₁ N₁ tc.a α₀ s f₁ - E1 L₁ N₁ tc.a α₀' s g₁| ≤
      (α₀ * tc.a * ∫ τ in (0 : ℝ)..s, |N₁ f₁ τ / L₁ f₁ τ - N₁ g₁ τ / L₁ g₁ τ|) +
        |α₀ - α₀'| * tc.a * ∫ τ in (0 : ℝ)..s, N₁ g₁ τ / L₁ g₁ τ := by
    have hsplit : (α₀ * tc.a * ∫ τ in (0 : ℝ)..s, N₁ f₁ τ / L₁ f₁ τ) -
          α₀' * tc.a * ∫ τ in (0 : ℝ)..s, N₁ g₁ τ / L₁ g₁ τ =
        (α₀ * tc.a * ∫ τ in (0 : ℝ)..s, (N₁ f₁ τ / L₁ f₁ τ - N₁ g₁ τ / L₁ g₁ τ)) +
          (α₀ - α₀') * tc.a * ∫ τ in (0 : ℝ)..s, N₁ g₁ τ / L₁ g₁ τ := by
      rw [intervalIntegral.integral_sub hintf hintg]; ring
    have hint_g_nn : 0 ≤ ∫ τ in (0 : ℝ)..s, N₁ g₁ τ / L₁ g₁ τ := by
      rw [intervalIntegral.integral_of_le hs0]
      refine setIntegral_nonneg measurableSet_Ioc fun τ hτ => ?_
      have hτm : τ ∈ Set.Ioc 0 α₀ := ⟨hτ.1, hτ.2.trans hsα⟩
      exact div_nonneg (le_trans (mul_pos c.N1m_pos (Real.rpow_pos_of_pos hτ.1 _)).le
        (hNgb0 τ hτm).1) (le_trans (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hτ.1 _)).le
        (hLgb0 τ hτm).1)
    rw [E1_def, E1_def]
    calc
      |Real.exp (-α₀ * tc.a * ∫ τ in (0 : ℝ)..s, N₁ f₁ τ / L₁ f₁ τ) -
            Real.exp (-α₀' * tc.a * ∫ τ in (0 : ℝ)..s, N₁ g₁ τ / L₁ g₁ τ)| =
          |Real.exp (-(α₀ * tc.a * ∫ τ in (0 : ℝ)..s, N₁ f₁ τ / L₁ f₁ τ)) -
            Real.exp (-(α₀' * tc.a * ∫ τ in (0 : ℝ)..s, N₁ g₁ τ / L₁ g₁ τ))| := by
        simp only [neg_mul]
      _ ≤ |(α₀ * tc.a * ∫ τ in (0 : ℝ)..s, N₁ f₁ τ / L₁ f₁ τ) -
            α₀' * tc.a * ∫ τ in (0 : ℝ)..s, N₁ g₁ τ / L₁ g₁ τ| :=
        abs_exp_neg_sub_exp_neg_le hnn_f hnn_g
      _ = |(α₀ * tc.a * ∫ τ in (0 : ℝ)..s, (N₁ f₁ τ / L₁ f₁ τ - N₁ g₁ τ / L₁ g₁ τ)) +
            (α₀ - α₀') * tc.a * ∫ τ in (0 : ℝ)..s, N₁ g₁ τ / L₁ g₁ τ| := by rw [hsplit]
      _ ≤ |α₀ * tc.a * ∫ τ in (0 : ℝ)..s, (N₁ f₁ τ / L₁ f₁ τ - N₁ g₁ τ / L₁ g₁ τ)| +
            |(α₀ - α₀') * tc.a * ∫ τ in (0 : ℝ)..s, N₁ g₁ τ / L₁ g₁ τ| := abs_add_le _ _
      _ ≤ (α₀ * tc.a * ∫ τ in (0 : ℝ)..s, |N₁ f₁ τ / L₁ f₁ τ - N₁ g₁ τ / L₁ g₁ τ|) +
            |α₀ - α₀'| * tc.a * ∫ τ in (0 : ℝ)..s, N₁ g₁ τ / L₁ g₁ τ := by
        refine add_le_add ?_ ?_
        · rw [abs_mul, abs_of_pos (mul_pos hα₀ tc.a_pos)]
          exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hs0)
            (mul_pos hα₀ tc.a_pos).le
        · rw [abs_mul, abs_mul, abs_of_pos tc.a_pos, abs_of_nonneg hint_g_nn]
  have h2 := N1_div_L1_lip_pt tc.a_pos hα₀ f₁ g₁ hLf hNf hLg0 hNg0 hLfb hNfb hLgb0 hNgb0 hδ₁
    (hInt.L1_lip α₀ hmem₀ f₁ g₁ hf₁c hg₁c0) (hInt.N1_lip α₀ hmem₀ f₁ g₁ hf₁c hg₁c0) hs0 hsα
  have hr : -1 < c.μ - c.ν := by linarith [c.ν_lt_μ]
  have h3 : ∫ τ in (0 : ℝ)..s, N₁ g₁ τ / L₁ g₁ τ ≤
      (c.N1M / c.L1m) * (s ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1)) := by
    rw [← integral_zero_rpow hr, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hs0 hintg
      ((intervalIntegrable_zero_rpow hr).const_mul _) fun τ hτ => ?_
    have hτm : τ ∈ Set.Ioc 0 α₀ := ⟨hτ.1, hτ.2.le.trans hsα⟩
    calc
      N₁ g₁ τ / L₁ g₁ τ ≤ (c.N1M * τ ^ (-c.ν)) / (c.L1m * τ ^ (-c.μ)) :=
        div_le_div₀ (mul_nonneg c.N1M_pos.le (Real.rpow_nonneg hτ.1.le _)) (hNgb0 τ hτm).2
          (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hτ.1 _)) (hLgb0 τ hτm).1
      _ = (c.N1M / c.L1m) * τ ^ (c.μ - c.ν) := by
        rw [mul_div_mul_comm, ← Real.rpow_sub hτ.1, neg_sub_neg]
  have h3' : |α₀ - α₀'| * tc.a * ∫ τ in (0 : ℝ)..s, N₁ g₁ τ / L₁ g₁ τ ≤
      (tc.a * c.N1M / (c.L1m * (c.μ - c.ν + 1))) * s ^ (c.μ - c.ν + 1) * |α₀ - α₀'| := by
    calc
      |α₀ - α₀'| * tc.a * ∫ τ in (0 : ℝ)..s, N₁ g₁ τ / L₁ g₁ τ ≤
          |α₀ - α₀'| * tc.a * ((c.N1M / c.L1m) * (s ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1))) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (abs_nonneg _) tc.a_pos.le)
      _ = _ := by
        have hL1m : c.L1m ≠ 0 := c.L1m_pos.ne'
        have hmn : c.μ - c.ν + 1 ≠ 0 := by linarith [c.ν_lt_μ]
        field_simp [hL1m, hmn]
  exact h1.trans (add_le_add h2 h3')

private theorem F1_cross_bound (tc : ThermalConstants) {αmin αmax α₀ α₀' : ℝ}
    (hmin : 0 < αmin) (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ αmin αmax)
    (hmem₀ : α₀ ∈ Set.Icc αmin αmax) (hmem₁ : α₀' ∈ Set.Icc αmin αmax) (hα : α₀ ≤ α₀')
    (f₁ g₁ : ℝ → ℝ) (hf₁c : ContinuousOn f₁ (Set.Icc 0 α₀))
    (hg₁c : ContinuousOn g₁ (Set.Icc 0 α₀'))
    {η : ℝ} (hη0 : 0 ≤ η) (hηα : η ≤ α₀) :
    |F1 L₁ N₁ tc.a α₀ η f₁ - F1 L₁ N₁ tc.a α₀' η g₁| ≤
      F1Bar c tc.a αmax * sSup ((fun τ => |f₁ τ - g₁ τ|) '' Set.Icc 0 α₀) +
        crossF1Const tc c αmax * |α₀ - α₀'| := by
  have hα₀ : 0 < α₀ := hmin.trans_le hmem₀.1
  have hα₀' : 0 < α₀' := hmin.trans_le hmem₁.1
  have hg₁c0 : ContinuousOn g₁ (Set.Icc 0 α₀) := hg₁c.mono (Set.Icc_subset_Icc_right hα)
  have hLf := hInt.L1_cont α₀ hmem₀ f₁ hf₁c
  have hNf := hInt.N1_cont α₀ hmem₀ f₁ hf₁c
  have hLg0 := hInt.L1_cont α₀ hmem₀ g₁ hg₁c0
  have hNg0 := hInt.N1_cont α₀ hmem₀ g₁ hg₁c0
  have hLfb := hInt.L1_bounds α₀ hmem₀ f₁ hf₁c
  have hNfb := hInt.N1_bounds α₀ hmem₀ f₁ hf₁c
  have hLgb0 := hInt.L1_bounds α₀ hmem₀ g₁ hg₁c0
  have hNgb0 := hInt.N1_bounds α₀ hmem₀ g₁ hg₁c0
  have hintf := intervalIntegrable_F1_integrand tc.a_pos hα₀ f₁ hLf hNf hLfb hNfb hη0 hηα
  have hintg := intervalIntegrable_F1_integrand tc.a_pos hα₀' g₁
    (hInt.L1_cont α₀' hmem₁ g₁ hg₁c) (hInt.N1_cont α₀' hmem₁ g₁ hg₁c)
    (hInt.L1_bounds α₀' hmem₁ g₁ hg₁c) (hInt.N1_bounds α₀' hmem₁ g₁ hg₁c) hη0 (hηα.trans hα)
  have hint_diff : IntervalIntegrable (fun s =>
      |E1 L₁ N₁ tc.a α₀ s f₁ / (s * L₁ f₁ s) - E1 L₁ N₁ tc.a α₀' s g₁ / (s * L₁ g₁ s)|)
      volume 0 η := (hintf.sub hintg).abs
  set δ₁ := sSup ((fun τ => |f₁ τ - g₁ τ|) '' Set.Icc 0 α₀)
  set k1 := α₀ * tc.a / c.L1m ^ 2 * (c.N1Bar * δ₁ / (c.μ + 1))
  set k2 := α₀ * tc.a / c.L1m ^ 2 * (c.L1Bar * δ₁ * c.N1M / (c.L1m * (2 * c.μ - c.ν + 1)))
  set k3 := c.L1Bar * δ₁ / c.L1m ^ 2
  set k4 := tc.a * c.N1M / (c.L1m ^ 2 * (c.μ - c.ν + 1)) * |α₀ - α₀'|
  have hr1 : -1 < 2 * c.μ := by linarith [c.one_lt_μ]
  have hr2 : -1 < 3 * c.μ - c.ν := by linarith [c.one_lt_μ, c.ν_lt_μ]
  have hr3 : -1 < 2 * c.μ - 1 := by linarith [c.one_lt_μ]
  have hr4 : -1 < 2 * c.μ - c.ν := by linarith [c.one_lt_μ, c.ν_lt_μ]
  have hmaj : IntervalIntegrable (fun s =>
      (k1 * s ^ (2 * c.μ) + k2 * s ^ (3 * c.μ - c.ν) + k3 * s ^ (2 * c.μ - 1)) +
        k4 * s ^ (2 * c.μ - c.ν)) volume 0 η :=
    ((((intervalIntegrable_zero_rpow hr1).const_mul _).add
      ((intervalIntegrable_zero_rpow hr2).const_mul _)).add
      ((intervalIntegrable_zero_rpow hr3).const_mul _)).add
      ((intervalIntegrable_zero_rpow hr4).const_mul _)
  have h1 : |F1 L₁ N₁ tc.a α₀ η f₁ - F1 L₁ N₁ tc.a α₀' η g₁| ≤
      ∫ s in (0 : ℝ)..η, |E1 L₁ N₁ tc.a α₀ s f₁ / (s * L₁ f₁ s) -
        E1 L₁ N₁ tc.a α₀' s g₁ / (s * L₁ g₁ s)| := by
    rw [F1_def, F1_def, ← intervalIntegral.integral_sub hintf hintg]
    exact intervalIntegral.abs_integral_le_integral_abs hη0
  have hδ₁ : 0 ≤ δ₁ := le_trans (abs_nonneg (f₁ 0 - g₁ 0))
    (le_csSup (isCompact_Icc.image_of_continuousOn ((hf₁c.sub hg₁c0).abs)).bddAbove
      ⟨0, Set.left_mem_Icc.2 hα₀.le, rfl⟩)
  have h2 : ∫ s in (0 : ℝ)..η, |E1 L₁ N₁ tc.a α₀ s f₁ / (s * L₁ f₁ s) -
        E1 L₁ N₁ tc.a α₀' s g₁ / (s * L₁ g₁ s)| ≤
      ∫ s in (0 : ℝ)..η,
        (k1 * s ^ (2 * c.μ) + k2 * s ^ (3 * c.μ - c.ν) + k3 * s ^ (2 * c.μ - 1)) +
          k4 * s ^ (2 * c.μ - c.ν) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hη0 hint_diff hmaj fun s hs => ?_
    have hs0 := hs.1
    have hsm : s ∈ Set.Ioc 0 α₀ := ⟨hs0, hs.2.le.trans hηα⟩
    have hsm1 : s ∈ Set.Ioc 0 α₀' := ⟨hs0, hsm.2.trans hα⟩
    have hLfpos := lt_of_lt_of_le (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)) (hLfb s hsm).1
    have hLgpos := lt_of_lt_of_le (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)) (hLgb0 s hsm).1
    have hE1g_le : E1 L₁ N₁ tc.a α₀' s g₁ ≤ 1 :=
      (E1_bounds_of_raw tc.a_pos hα₀' g₁ (hInt.L1_cont α₀' hmem₁ g₁ hg₁c)
        (hInt.N1_cont α₀' hmem₁ g₁ hg₁c) (hInt.L1_bounds α₀' hmem₁ g₁ hg₁c)
        (hInt.N1_bounds α₀' hmem₁ g₁ hg₁c) hs0.le hsm1.2).2.trans
        (Real.exp_le_one_iff.2 (by
          have : 0 ≤ α₀' * tc.a * c.N1m / c.L1M * (s ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1)) :=
            mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hα₀'.le tc.a_pos.le) c.N1m_pos.le)
              c.L1M_pos.le) (div_nonneg (Real.rpow_nonneg hs0.le _) (by linarith [c.ν_lt_μ]))
          linarith))
    have hE1_pt := E1_cross_pointwise tc hmin hInt hmem₀ hmem₁ hα f₁ g₁ hf₁c hg₁c hs0.le hsm.2
    have hdiff : E1 L₁ N₁ tc.a α₀ s f₁ / (s * L₁ f₁ s) -
          E1 L₁ N₁ tc.a α₀' s g₁ / (s * L₁ g₁ s) =
        (E1 L₁ N₁ tc.a α₀ s f₁ - E1 L₁ N₁ tc.a α₀' s g₁) / (s * L₁ f₁ s) +
          E1 L₁ N₁ tc.a α₀' s g₁ * (L₁ g₁ s - L₁ f₁ s) / (s * L₁ f₁ s * L₁ g₁ s) := by
      field_simp [hs0.ne', hLfpos.ne', hLgpos.ne']; ring
    have htr : |E1 L₁ N₁ tc.a α₀ s f₁ - E1 L₁ N₁ tc.a α₀' s g₁| / (s * L₁ f₁ s) ≤
        k1 * s ^ (2 * c.μ) + k2 * s ^ (3 * c.μ - c.ν) + k4 * s ^ (2 * c.μ - c.ν) := by
      have hnum_nn : 0 ≤ (α₀ * tc.a / c.L1m * (c.N1Bar * s ^ (c.μ + 1) / (c.μ + 1) +
            (c.L1Bar * c.N1M / c.L1m) * s ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1))) *
              δ₁ +
            (tc.a * c.N1M / (c.L1m * (c.μ - c.ν + 1))) * s ^ (c.μ - c.ν + 1) * |α₀ - α₀'| := by
        refine add_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hα₀.le tc.a_pos.le)
          c.L1m_pos.le) (add_nonneg (div_nonneg (mul_nonneg c.N1Bar_nonneg
          (Real.rpow_nonneg hs0.le _)) (by linarith [c.μ_pos]))
          (div_nonneg (mul_nonneg (div_nonneg (mul_nonneg c.L1Bar_nonneg c.N1M_pos.le)
            c.L1m_pos.le) (Real.rpow_nonneg hs0.le _))
            (by linarith [c.one_lt_μ, c.ν_lt_μ])))) hδ₁)
          (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg tc.a_pos.le c.N1M_pos.le)
            (mul_pos c.L1m_pos (by linarith [c.ν_lt_μ])).le) (Real.rpow_nonneg hs0.le _))
            (abs_nonneg _))
      have hd := div_le_div₀ hnum_nn hE1_pt
        (mul_pos hs0 (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)))
        (mul_le_mul_of_nonneg_left (hLfb s hsm).1 hs0.le)
      refine hd.trans_eq ?_
      have hsne : s ≠ 0 := hs0.ne'
      have hmu : s ^ c.μ ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
      have hsmu : s ^ (-c.μ) ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
      have hp1 : s ^ (c.μ + 1) / (s * s ^ (-c.μ)) = s ^ (2 * c.μ) := by
        rw [Real.rpow_add hs0, Real.rpow_one, Real.rpow_neg hs0.le]
        have h2mu : s ^ c.μ * s ^ c.μ = s ^ (2 * c.μ) := by
          rw [← Real.rpow_add hs0]; congr 1; ring
        rw [← h2mu]; field_simp [hsne, hmu]
      have hp2 : s ^ (2 * c.μ - c.ν + 1) / (s * s ^ (-c.μ)) = s ^ (3 * c.μ - c.ν) := by
        rw [Real.rpow_add hs0, Real.rpow_one, Real.rpow_neg hs0.le]
        have hc : s ^ (2 * c.μ - c.ν) * s ^ c.μ = s ^ (3 * c.μ - c.ν) := by
          rw [← Real.rpow_add hs0]; congr 1; ring
        calc
          s ^ (2 * c.μ - c.ν) * s / (s * (s ^ c.μ)⁻¹) = s ^ (2 * c.μ - c.ν) * s ^ c.μ := by
            field_simp [hsne, hmu]
          _ = _ := hc
      have hp4 : s ^ (c.μ - c.ν + 1) / (s * s ^ (-c.μ)) = s ^ (2 * c.μ - c.ν) := by
        rw [Real.rpow_add hs0, Real.rpow_one, Real.rpow_neg hs0.le]
        have hc : s ^ (c.μ - c.ν) * s ^ c.μ = s ^ (2 * c.μ - c.ν) := by
          rw [← Real.rpow_add hs0]; congr 1; ring
        calc
          s ^ (c.μ - c.ν) * s / (s * (s ^ c.μ)⁻¹) = s ^ (c.μ - c.ν) * s ^ c.μ := by
            field_simp [hsne, hmu]
          _ = _ := hc
      have hL1m : c.L1m ≠ 0 := c.L1m_pos.ne'
      have hm1 : c.μ + 1 ≠ 0 := by linarith [c.μ_pos]
      have h2mn : 2 * c.μ - c.ν + 1 ≠ 0 := by linarith [c.one_lt_μ, c.ν_lt_μ]
      have hmn : c.μ - c.ν + 1 ≠ 0 := by linarith [c.ν_lt_μ]
      calc
        ((α₀ * tc.a / c.L1m * (c.N1Bar * s ^ (c.μ + 1) / (c.μ + 1) +
              (c.L1Bar * c.N1M / c.L1m) * s ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1))) *
                δ₁ +
              (tc.a * c.N1M / (c.L1m * (c.μ - c.ν + 1))) * s ^ (c.μ - c.ν + 1) * |α₀ - α₀'|) /
            (s * (c.L1m * s ^ (-c.μ))) =
            k1 * (s ^ (c.μ + 1) / (s * s ^ (-c.μ))) +
              k2 * (s ^ (2 * c.μ - c.ν + 1) / (s * s ^ (-c.μ))) +
              k4 * (s ^ (c.μ - c.ν + 1) / (s * s ^ (-c.μ))) := by
          dsimp only [k1, k2, k4]; field_simp [hL1m, hm1, h2mn, hmn, hsne, hsmu]
        _ = _ := by rw [hp1, hp2, hp4]
    have htr2 : |E1 L₁ N₁ tc.a α₀' s g₁ * (L₁ g₁ s - L₁ f₁ s) / (s * L₁ f₁ s * L₁ g₁ s)| ≤
        k3 * s ^ (2 * c.μ - 1) := by
      rw [abs_div, abs_mul, abs_of_pos (E1_pos _ _ _ _ _ _),
        abs_sub_comm (L₁ g₁ s), abs_of_pos (mul_pos (mul_pos hs0 hLfpos) hLgpos)]
      calc
        E1 L₁ N₁ tc.a α₀' s g₁ * |L₁ f₁ s - L₁ g₁ s| / (s * L₁ f₁ s * L₁ g₁ s) ≤
            1 * (c.L1Bar * δ₁) / (s * (c.L1m * s ^ (-c.μ)) * (c.L1m * s ^ (-c.μ))) :=
          div_le_div₀ (mul_nonneg zero_le_one (mul_nonneg c.L1Bar_nonneg hδ₁))
            (mul_le_mul hE1g_le (hInt.L1_lip α₀ hmem₀ f₁ g₁ hf₁c hg₁c0 s hsm)
              (abs_nonneg _) zero_le_one)
            (mul_pos (mul_pos hs0 (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)))
              (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)))
            (mul_le_mul (mul_le_mul_of_nonneg_left (hLfb s hsm).1 hs0.le) (hLgb0 s hsm).1
              (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)).le (mul_pos hs0 hLfpos).le)
        _ = k3 * s ^ (2 * c.μ - 1) := by
          rw [Real.rpow_sub hs0, Real.rpow_one, Real.rpow_neg hs0.le]
          have h2mu : s ^ (2 * c.μ) = s ^ c.μ * s ^ c.μ := by
            rw [← Real.rpow_add hs0]; congr 1; ring
          rw [h2mu]
          have hsne : s ≠ 0 := hs0.ne'
          have hmu : s ^ c.μ ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
          dsimp only [k3]; field_simp [hsne, hmu]
    rw [hdiff]
    calc
      |(E1 L₁ N₁ tc.a α₀ s f₁ - E1 L₁ N₁ tc.a α₀' s g₁) / (s * L₁ f₁ s) +
          E1 L₁ N₁ tc.a α₀' s g₁ * (L₁ g₁ s - L₁ f₁ s) / (s * L₁ f₁ s * L₁ g₁ s)| ≤
          |E1 L₁ N₁ tc.a α₀ s f₁ - E1 L₁ N₁ tc.a α₀' s g₁| / (s * L₁ f₁ s) +
            |E1 L₁ N₁ tc.a α₀' s g₁ * (L₁ g₁ s - L₁ f₁ s) / (s * L₁ f₁ s * L₁ g₁ s)| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_div, abs_of_pos (mul_pos hs0 hLfpos)]
      _ ≤ (k1 * s ^ (2 * c.μ) + k2 * s ^ (3 * c.μ - c.ν) + k4 * s ^ (2 * c.μ - c.ν)) +
            k3 * s ^ (2 * c.μ - 1) := add_le_add htr htr2
      _ = _ := by ring
  have h3 : ∫ s in (0 : ℝ)..η,
        (k1 * s ^ (2 * c.μ) + k2 * s ^ (3 * c.μ - c.ν) + k3 * s ^ (2 * c.μ - 1)) +
          k4 * s ^ (2 * c.μ - c.ν) =
      (k1 * (η ^ (2 * c.μ + 1) / (2 * c.μ + 1)) +
        k2 * (η ^ (3 * c.μ - c.ν + 1) / (3 * c.μ - c.ν + 1)) +
        k3 * (η ^ (2 * c.μ) / (2 * c.μ))) +
        k4 * (η ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1)) := by
    rw [intervalIntegral.integral_add
        ((((intervalIntegrable_zero_rpow hr1).const_mul _).add
          ((intervalIntegrable_zero_rpow hr2).const_mul _)).add
          ((intervalIntegrable_zero_rpow hr3).const_mul _))
        ((intervalIntegrable_zero_rpow hr4).const_mul _),
      intervalIntegral.integral_add
        (((intervalIntegrable_zero_rpow hr1).const_mul _).add
          ((intervalIntegrable_zero_rpow hr2).const_mul _))
        ((intervalIntegrable_zero_rpow hr3).const_mul _),
      intervalIntegral.integral_add ((intervalIntegrable_zero_rpow hr1).const_mul _)
        ((intervalIntegrable_zero_rpow hr2).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_zero_rpow hr1, integral_zero_rpow hr2, integral_zero_rpow hr3,
      integral_zero_rpow hr4, show 2 * c.μ - 1 + 1 = 2 * c.μ by ring]
  have hηmax : η ≤ αmax := hηα.trans hmem₀.2
  have h4 : (k1 * (η ^ (2 * c.μ + 1) / (2 * c.μ + 1)) +
        k2 * (η ^ (3 * c.μ - c.ν + 1) / (3 * c.μ - c.ν + 1)) +
        k3 * (η ^ (2 * c.μ) / (2 * c.μ))) +
        k4 * (η ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1)) ≤
      F1Bar c tc.a αmax * δ₁ + crossF1Const tc c αmax * |α₀ - α₀'| := by
    have hp1 : η ^ (2 * c.μ + 1) ≤ αmax ^ (2 * c.μ + 1) :=
      Real.rpow_le_rpow hη0 hηmax (by linarith [c.μ_pos])
    have hp2 : η ^ (3 * c.μ - c.ν + 1) ≤ αmax ^ (3 * c.μ - c.ν + 1) :=
      Real.rpow_le_rpow hη0 hηmax (by linarith [c.one_lt_μ, c.ν_lt_μ])
    have hp3 : η ^ (2 * c.μ) ≤ αmax ^ (2 * c.μ) :=
      Real.rpow_le_rpow hη0 hηmax (by linarith [c.μ_pos])
    have hp4 : η ^ (2 * c.μ - c.ν + 1) ≤ αmax ^ (2 * c.μ - c.ν + 1) :=
      Real.rpow_le_rpow hη0 hηmax (by linarith [c.one_lt_μ, c.ν_lt_μ])
    have hk1 : 0 ≤ k1 := mul_nonneg (div_nonneg (mul_nonneg hα₀.le tc.a_pos.le) (sq_nonneg _))
      (div_nonneg (mul_nonneg c.N1Bar_nonneg hδ₁) (by linarith [c.μ_pos]))
    have hk2 : 0 ≤ k2 := mul_nonneg (div_nonneg (mul_nonneg hα₀.le tc.a_pos.le) (sq_nonneg _))
      (div_nonneg (mul_nonneg (mul_nonneg c.L1Bar_nonneg hδ₁) c.N1M_pos.le)
        (mul_pos c.L1m_pos (by linarith [c.one_lt_μ, c.ν_lt_μ])).le)
    have hk3 : 0 ≤ k3 := div_nonneg (mul_nonneg c.L1Bar_nonneg hδ₁) (sq_nonneg _)
    have hk4 : 0 ≤ k4 := mul_nonneg (div_nonneg (mul_nonneg tc.a_pos.le c.N1M_pos.le)
      (mul_pos (sq_pos_of_pos c.L1m_pos) (by linarith [c.ν_lt_μ])).le) (abs_nonneg _)
    have hA : k1 * (η ^ (2 * c.μ + 1) / (2 * c.μ + 1)) +
          k2 * (η ^ (3 * c.μ - c.ν + 1) / (3 * c.μ - c.ν + 1)) +
          k3 * (η ^ (2 * c.μ) / (2 * c.μ)) ≤ F1Bar c tc.a αmax * δ₁ := by
      have hαmax0 : α₀ ≤ αmax := hmem₀.2
      have ha0 := tc.a_pos.le
      have hN1b := c.N1Bar_nonneg
      have hL1b := c.L1Bar_nonneg
      have hN1m := c.N1M_pos.le
      have hL1m := c.L1m_pos.le
      have hm1 : 0 ≤ c.μ + 1 := by linarith [c.μ_pos]
      have hm21 : 0 ≤ 2 * c.μ + 1 := by linarith [c.μ_pos]
      have h2mn : 0 ≤ 2 * c.μ - c.ν + 1 := by linarith [c.one_lt_μ, c.ν_lt_μ]
      have h3mn : 0 ≤ 3 * c.μ - c.ν + 1 := by linarith [c.one_lt_μ, c.ν_lt_μ]
      have h2m : 0 ≤ 2 * c.μ := by linarith [c.μ_pos]
      have hp1_nn : 0 ≤ αmax ^ (2 * c.μ + 1) / (2 * c.μ + 1) :=
        div_nonneg (Real.rpow_nonneg (hα₀.trans_le hmem₀.2).le _) hm21
      have hp2_nn : 0 ≤ αmax ^ (3 * c.μ - c.ν + 1) / (3 * c.μ - c.ν + 1) :=
        div_nonneg (Real.rpow_nonneg (hα₀.trans_le hmem₀.2).le _) h3mn
      calc
        k1 * (η ^ (2 * c.μ + 1) / (2 * c.μ + 1)) +
            k2 * (η ^ (3 * c.μ - c.ν + 1) / (3 * c.μ - c.ν + 1)) +
            k3 * (η ^ (2 * c.μ) / (2 * c.μ)) ≤
            k1 * (αmax ^ (2 * c.μ + 1) / (2 * c.μ + 1)) +
              k2 * (αmax ^ (3 * c.μ - c.ν + 1) / (3 * c.μ - c.ν + 1)) +
              k3 * (αmax ^ (2 * c.μ) / (2 * c.μ)) := by gcongr
        _ ≤ (αmax * tc.a / c.L1m ^ 2 * (c.N1Bar * δ₁ / (c.μ + 1))) *
              (αmax ^ (2 * c.μ + 1) / (2 * c.μ + 1)) +
            (αmax * tc.a / c.L1m ^ 2 *
              (c.L1Bar * δ₁ * c.N1M / (c.L1m * (2 * c.μ - c.ν + 1)))) *
              (αmax ^ (3 * c.μ - c.ν + 1) / (3 * c.μ - c.ν + 1)) +
            k3 * (αmax ^ (2 * c.μ) / (2 * c.μ)) := by dsimp only [k1, k2]; gcongr
        _ = F1Bar c tc.a αmax * δ₁ := by
          have hLne : c.L1m ≠ 0 := c.L1m_pos.ne'
          have hmu : c.μ ≠ 0 := c.μ_pos.ne'
          have hm1' : c.μ + 1 ≠ 0 := by linarith [c.μ_pos]
          have hm21' : 2 * c.μ + 1 ≠ 0 := by linarith [c.μ_pos]
          have h2mn' : 2 * c.μ - c.ν + 1 ≠ 0 := by linarith [c.one_lt_μ, c.ν_lt_μ]
          have h3mn' : 3 * c.μ - c.ν + 1 ≠ 0 := by linarith [c.one_lt_μ, c.ν_lt_μ]
          dsimp only [k3]; rw [F1Bar_def]; field_simp [hLne, hmu, hm1', hm21', h2mn', h3mn']
    have hB : k4 * (η ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1)) ≤
        crossF1Const tc c αmax * |α₀ - α₀'| := by
      have h2mn : 0 ≤ 2 * c.μ - c.ν + 1 := by linarith [c.one_lt_μ, c.ν_lt_μ]
      calc
        k4 * (η ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1)) ≤
            k4 * (αmax ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1)) := by gcongr
        _ = crossF1Const tc c αmax * |α₀ - α₀'| := by
          have hLne : c.L1m ≠ 0 := c.L1m_pos.ne'
          have hmn' : c.μ - c.ν + 1 ≠ 0 := by linarith [c.ν_lt_μ]
          have h2mn' : 2 * c.μ - c.ν + 1 ≠ 0 := by linarith [c.one_lt_μ, c.ν_lt_μ]
          dsimp only [k4]; rw [crossF1Const_def]; field_simp [hLne, hmn', h2mn']
    exact add_le_add hA hB
  exact (h1.trans h2).trans (h3 ▸ h4)

/-- Cross-`α₀` bound for `f₁^{α₀}` on `[0, α₀]` (`αmin ≤ α₀ ≤ α₀' ≤ αmax < α₀₂`). -/
theorem f1Sol_cross_lip (tc : ThermalConstants) {αmin αmax α₀ α₀' : ℝ}
    (hmin : 0 < αmin) (hmax_lt : αmax < alpha02 tc c)
    (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ αmin αmax)
    (hmem₀ : α₀ ∈ Set.Icc αmin αmax) (hmem₁ : α₀' ∈ Set.Icc αmin αmax) (hα : α₀ ≤ α₀') :
    sSup ((fun τ =>
      |Set.IccExtend (hmin.trans_le hmem₀.1).le
          (f1Sol tc (hmin.trans_le hmem₀.1) (hmem₀.2.trans_lt hmax_lt)
            (hInt.toFixed hmem₀ (hmin.trans_le hmem₀.1))) τ -
        Set.IccExtend (hmin.trans_le hmem₁.1).le
          (f1Sol tc (hmin.trans_le hmem₁.1) (hmem₁.2.trans_lt hmax_lt)
            (hInt.toFixed hmem₁ (hmin.trans_le hmem₁.1))) τ|) '' Set.Icc 0 α₀) ≤
      crossDelta1Const tc c αmax * |α₀ - α₀'| := by
  have hα₀ : 0 < α₀ := hmin.trans_le hmem₀.1
  have hα₀' : 0 < α₀' := hmin.trans_le hmem₁.1
  have hb₀ := hInt.toFixed hmem₀ hα₀
  have hb₁ := hInt.toFixed hmem₁ hα₀'
  set f₁ := Set.IccExtend hα₀.le
    (f1Sol tc hα₀ (hmem₀.2.trans_lt hmax_lt) hb₀)
  set g₁ := Set.IccExtend hα₀'.le
    (f1Sol tc hα₀' (hmem₁.2.trans_lt hmax_lt) hb₁)
  have hf₁c : ContinuousOn f₁ (Set.Icc 0 α₀) := continuousOn_IccExtend hα₀.le _
  have hg₁c : ContinuousOn g₁ (Set.Icc 0 α₀') := continuousOn_IccExtend hα₀'.le _
  set δ₁ := sSup ((fun τ => |f₁ τ - g₁ τ|) '' Set.Icc 0 α₀)
  have htail : |F1 L₁ N₁ tc.a α₀' α₀' g₁ - F1 L₁ N₁ tc.a α₀' α₀ g₁| ≤
      (αmax ^ (c.μ - 1) / c.L1m) * |α₀ - α₀'| := by
    have hLg := hInt.L1_cont α₀' hmem₁ g₁ hg₁c
    have hNg := hInt.N1_cont α₀' hmem₁ g₁ hg₁c
    have hLgb := hInt.L1_bounds α₀' hmem₁ g₁ hg₁c
    have hNgb := hInt.N1_bounds α₀' hmem₁ g₁ hg₁c
    have hint1 := intervalIntegrable_F1_integrand tc.a_pos hα₀' g₁ hLg hNg hLgb hNgb hα₀'.le le_rfl
    have hint0 := intervalIntegrable_F1_integrand tc.a_pos hα₀' g₁ hLg hNg hLgb hNgb hα₀.le hα
    rw [F1_def, F1_def, intervalIntegral.integral_interval_sub_left hint1 hint0]
    have hI : IntervalIntegrable (fun s => E1 L₁ N₁ tc.a α₀' s g₁ / (s * L₁ g₁ s))
        volume α₀ α₀' := hint0.symm.trans hint1
    have hmono : ∫ s in α₀..α₀', E1 L₁ N₁ tc.a α₀' s g₁ / (s * L₁ g₁ s) ≤
        ∫ _ in α₀..α₀', αmax ^ (c.μ - 1) / c.L1m := by
      refine intervalIntegral.integral_mono_on hα hI intervalIntegrable_const fun s hs => ?_
      have hs0 := hα₀.trans_le hs.1
      have hsm : s ∈ Set.Ioc 0 α₀' := ⟨hs0, hs.2⟩
      have hE1_le : E1 L₁ N₁ tc.a α₀' s g₁ ≤ 1 :=
        (E1_bounds_of_raw tc.a_pos hα₀' g₁ hLg hNg hLgb hNgb hs0.le hs.2).2.trans
          (Real.exp_le_one_iff.2 (by
            have : 0 ≤ α₀' * tc.a * c.N1m / c.L1M * (s ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1)) :=
              mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hα₀'.le tc.a_pos.le) c.N1m_pos.le)
                c.L1M_pos.le) (div_nonneg (Real.rpow_nonneg hs0.le _) (by linarith [c.ν_lt_μ]))
            linarith))
      have hs_pow : s ^ (c.μ - 1) ≤ αmax ^ (c.μ - 1) :=
        Real.rpow_le_rpow hs0.le (hs.2.trans hmem₁.2) (by linarith [c.one_lt_μ])
      calc
        E1 L₁ N₁ tc.a α₀' s g₁ / (s * L₁ g₁ s) ≤ 1 / (s * (c.L1m * s ^ (-c.μ))) :=
          div_le_div₀ zero_le_one hE1_le
            (mul_pos hs0 (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)))
            (mul_le_mul_of_nonneg_left (hLgb s hsm).1 hs0.le)
        _ = s ^ (c.μ - 1) / c.L1m := by
          rw [Real.rpow_sub hs0, Real.rpow_one, Real.rpow_neg hs0.le]
          have hsne : s ≠ 0 := hs0.ne'
          have hmu : s ^ c.μ ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
          field_simp [hsne, hmu]
        _ ≤ αmax ^ (c.μ - 1) / c.L1m :=
          div_le_div_of_nonneg_right hs_pow c.L1m_pos.le
    have hnn : 0 ≤ ∫ s in α₀..α₀', E1 L₁ N₁ tc.a α₀' s g₁ / (s * L₁ g₁ s) := by
      refine intervalIntegral.integral_nonneg hα fun s hs => ?_
      have hs0 := hα₀.trans_le hs.1
      have hLpos := lt_of_lt_of_le (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _))
        (hLgb s ⟨hs0, hs.2⟩).1
      exact div_nonneg (E1_pos _ _ _ _ _ _).le (mul_pos hs0 hLpos).le
    rw [abs_of_nonneg hnn]
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, ← abs_of_nonneg (sub_nonneg.2 hα),
      abs_sub_comm]
    ring
  have hpt : ∀ τ ∈ Set.Icc 0 α₀, |f₁ τ - g₁ τ| ≤
      phi tc c αmax * δ₁ +
        (2 * tc.DStar * crossF1Const tc c αmax + tc.DStar * αmax ^ (c.μ - 1) / c.L1m) *
          |α₀ - α₀'| := by
    intro τ hτ
    have hτ1 : τ ∈ Set.Icc 0 α₀' := ⟨hτ.1, hτ.2.trans hα⟩
    have hfτ : f₁ τ = tc.DStar * (F1 L₁ N₁ tc.a α₀ α₀ f₁ - F1 L₁ N₁ tc.a α₀ τ f₁) := by
      dsimp only [f₁]
      rw [Set.IccExtend_of_mem hα₀.le _ hτ, f1Sol_apply]
    have hgτ : g₁ τ = tc.DStar * (F1 L₁ N₁ tc.a α₀' α₀' g₁ - F1 L₁ N₁ tc.a α₀' τ g₁) := by
      dsimp only [g₁]
      rw [Set.IccExtend_of_mem hα₀'.le _ hτ1, f1Sol_apply]
    have hFα := F1_cross_bound tc hmin hInt hmem₀ hmem₁ hα f₁ g₁ hf₁c hg₁c hα₀.le le_rfl
    have hFτ := F1_cross_bound tc hmin hInt hmem₀ hmem₁ hα f₁ g₁ hf₁c hg₁c hτ.1 hτ.2
    have hid : (F1 L₁ N₁ tc.a α₀ α₀ f₁ - F1 L₁ N₁ tc.a α₀ τ f₁) -
          (F1 L₁ N₁ tc.a α₀' α₀' g₁ - F1 L₁ N₁ tc.a α₀' τ g₁) =
        (F1 L₁ N₁ tc.a α₀ α₀ f₁ - F1 L₁ N₁ tc.a α₀' α₀ g₁) -
          (F1 L₁ N₁ tc.a α₀ τ f₁ - F1 L₁ N₁ tc.a α₀' τ g₁) -
          (F1 L₁ N₁ tc.a α₀' α₀' g₁ - F1 L₁ N₁ tc.a α₀' α₀ g₁) := by ring
    rw [hfτ, hgτ, ← mul_sub, abs_mul, abs_of_pos tc.DStar_pos, hid]
    calc
      tc.DStar * |(F1 L₁ N₁ tc.a α₀ α₀ f₁ - F1 L₁ N₁ tc.a α₀' α₀ g₁) -
            (F1 L₁ N₁ tc.a α₀ τ f₁ - F1 L₁ N₁ tc.a α₀' τ g₁) -
            (F1 L₁ N₁ tc.a α₀' α₀' g₁ - F1 L₁ N₁ tc.a α₀' α₀ g₁)| ≤
          tc.DStar * ((|F1 L₁ N₁ tc.a α₀ α₀ f₁ - F1 L₁ N₁ tc.a α₀' α₀ g₁| +
              |F1 L₁ N₁ tc.a α₀ τ f₁ - F1 L₁ N₁ tc.a α₀' τ g₁|) +
            |F1 L₁ N₁ tc.a α₀' α₀' g₁ - F1 L₁ N₁ tc.a α₀' α₀ g₁|) :=
        mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl))
          tc.DStar_pos.le
      _ ≤ tc.DStar * ((F1Bar c tc.a αmax * δ₁ + crossF1Const tc c αmax * |α₀ - α₀'| +
            (F1Bar c tc.a αmax * δ₁ + crossF1Const tc c αmax * |α₀ - α₀'|)) +
            (αmax ^ (c.μ - 1) / c.L1m) * |α₀ - α₀'|) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hFα hFτ) htail) tc.DStar_pos.le
      _ = phi tc c αmax * δ₁ +
            (2 * tc.DStar * crossF1Const tc c αmax + tc.DStar * αmax ^ (c.μ - 1) / c.L1m) *
              |α₀ - α₀'| := by
        rw [phi_def]; ring
  have hsup : δ₁ ≤ phi tc c αmax * δ₁ +
      (2 * tc.DStar * crossF1Const tc c αmax + tc.DStar * αmax ^ (c.μ - 1) / c.L1m) *
        |α₀ - α₀'| := by
    refine csSup_le ⟨|f₁ 0 - g₁ 0|, ⟨0, Set.left_mem_Icc.2 hα₀.le, rfl⟩⟩ ?_
    rintro y ⟨τ, hτ, rfl⟩
    exact hpt τ hτ
  have hαmax : 0 < αmax := hα₀.trans_le hmem₀.2
  have hden : 0 < 1 - phi tc c αmax := by linarith [(phi_lt_one_iff tc c hαmax).2 hmax_lt]
  have hle : δ₁ * (1 - phi tc c αmax) ≤
      (2 * tc.DStar * crossF1Const tc c αmax + tc.DStar * αmax ^ (c.μ - 1) / c.L1m) *
        |α₀ - α₀'| := by
    linarith
  rw [crossDelta1Const_def, div_mul_eq_mul_div]
  exact (le_div_iff₀ hden).2 hle

/-- Cross-`α₀` bound `H₁ ≤ B₁* |α₀ - α₀'|` for `E₁(0, α₀, f₁^{α₀}) - E₁(0, α₀', f₁^{α₀'})`. -/
theorem E1_sol_cross_lip (tc : ThermalConstants) {αmin αmax α₀ α₀' : ℝ}
    (hmin : 0 < αmin) (hmax_lt : αmax < alpha02 tc c)
    (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ αmin αmax)
    (hmem₀ : α₀ ∈ Set.Icc αmin αmax) (hmem₁ : α₀' ∈ Set.Icc αmin αmax) (hα : α₀ ≤ α₀') :
    |E1 L₁ N₁ tc.a α₀ α₀ (Set.IccExtend (hmin.trans_le hmem₀.1).le
        (f1Sol tc (hmin.trans_le hmem₀.1) (hmem₀.2.trans_lt hmax_lt)
          (hInt.toFixed hmem₀ (hmin.trans_le hmem₀.1)))) -
      E1 L₁ N₁ tc.a α₀' α₀' (Set.IccExtend (hmin.trans_le hmem₁.1).le
        (f1Sol tc (hmin.trans_le hmem₁.1) (hmem₁.2.trans_lt hmax_lt)
          (hInt.toFixed hmem₁ (hmin.trans_le hmem₁.1))))| ≤
      B1Sharp tc c αmax * |α₀ - α₀'| := by
  have hα₀ : 0 < α₀ := hmin.trans_le hmem₀.1
  have hα₀' : 0 < α₀' := hmin.trans_le hmem₁.1
  have hb₀ := hInt.toFixed hmem₀ hα₀
  have hb₁ := hInt.toFixed hmem₁ hα₀'
  set f₁ := Set.IccExtend hα₀.le (f1Sol tc hα₀ (hmem₀.2.trans_lt hmax_lt) hb₀)
  set g₁ := Set.IccExtend hα₀'.le (f1Sol tc hα₀' (hmem₁.2.trans_lt hmax_lt) hb₁)
  have hf₁c : ContinuousOn f₁ (Set.Icc 0 α₀) := continuousOn_IccExtend hα₀.le _
  have hg₁c : ContinuousOn g₁ (Set.Icc 0 α₀') := continuousOn_IccExtend hα₀'.le _
  have hLg := hInt.L1_cont α₀' hmem₁ g₁ hg₁c
  have hNg := hInt.N1_cont α₀' hmem₁ g₁ hg₁c
  have hLgb := hInt.L1_bounds α₀' hmem₁ g₁ hg₁c
  have hNgb := hInt.N1_bounds α₀' hmem₁ g₁ hg₁c
  have hint_g1 := intervalIntegrable_N1_div_L1 g₁ hLg hNg hLgb hNgb hα₀'.le le_rfl
  have hint_g0 := intervalIntegrable_N1_div_L1 g₁ hLg hNg hLgb hNgb hα₀.le hα
  have hnn_g0 : 0 ≤ α₀' * tc.a * ∫ τ in (0 : ℝ)..α₀, N₁ g₁ τ / L₁ g₁ τ := by
    refine mul_nonneg (mul_nonneg hα₀'.le tc.a_pos.le) ?_
    rw [intervalIntegral.integral_of_le hα₀.le]
    refine setIntegral_nonneg measurableSet_Ioc fun τ hτ => ?_
    have hτm : τ ∈ Set.Ioc 0 α₀' := ⟨hτ.1, hτ.2.trans hα⟩
    exact div_nonneg (le_trans (mul_pos c.N1m_pos (Real.rpow_pos_of_pos hτ.1 _)).le
      (hNgb τ hτm).1) (le_trans (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hτ.1 _)).le
      (hLgb τ hτm).1)
  have hnn_g1 : 0 ≤ α₀' * tc.a * ∫ τ in (0 : ℝ)..α₀', N₁ g₁ τ / L₁ g₁ τ := by
    refine mul_nonneg (mul_nonneg hα₀'.le tc.a_pos.le) ?_
    rw [intervalIntegral.integral_of_le hα₀'.le]
    refine setIntegral_nonneg measurableSet_Ioc fun τ hτ => ?_
    exact div_nonneg (le_trans (mul_pos c.N1m_pos (Real.rpow_pos_of_pos hτ.1 _)).le
      (hNgb τ hτ).1) (le_trans (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hτ.1 _)).le
      (hLgb τ hτ).1)
  have hint_tail_nn : 0 ≤ ∫ τ in α₀..α₀', N₁ g₁ τ / L₁ g₁ τ := by
    refine intervalIntegral.integral_nonneg hα fun τ hτ => ?_
    have hτ0 := hα₀.trans_le hτ.1
    have hτm : τ ∈ Set.Ioc 0 α₀' := ⟨hτ0, hτ.2⟩
    exact div_nonneg (le_trans (mul_pos c.N1m_pos (Real.rpow_pos_of_pos hτ0 _)).le
      (hNgb τ hτm).1) (le_trans (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hτ0 _)).le
      (hLgb τ hτm).1)
  have hdiff2 : |E1 L₁ N₁ tc.a α₀' α₀ g₁ - E1 L₁ N₁ tc.a α₀' α₀' g₁| ≤
      α₀' * tc.a * ∫ τ in α₀..α₀', N₁ g₁ τ / L₁ g₁ τ := by
    have hsplit : (∫ τ in (0 : ℝ)..α₀', N₁ g₁ τ / L₁ g₁ τ) =
        (∫ τ in (0 : ℝ)..α₀, N₁ g₁ τ / L₁ g₁ τ) + ∫ τ in α₀..α₀', N₁ g₁ τ / L₁ g₁ τ :=
      (intervalIntegral.integral_add_adjacent_intervals hint_g0
        (hint_g0.symm.trans hint_g1)).symm
    have heq : (α₀' * tc.a * ∫ τ in (0 : ℝ)..α₀, N₁ g₁ τ / L₁ g₁ τ) -
          α₀' * tc.a * ∫ τ in (0 : ℝ)..α₀', N₁ g₁ τ / L₁ g₁ τ =
        -(α₀' * tc.a * ∫ τ in α₀..α₀', N₁ g₁ τ / L₁ g₁ τ) := by
      rw [hsplit]; ring
    calc
      |E1 L₁ N₁ tc.a α₀' α₀ g₁ - E1 L₁ N₁ tc.a α₀' α₀' g₁| =
          |Real.exp (-(α₀' * tc.a * ∫ τ in (0 : ℝ)..α₀, N₁ g₁ τ / L₁ g₁ τ)) -
            Real.exp (-(α₀' * tc.a * ∫ τ in (0 : ℝ)..α₀', N₁ g₁ τ / L₁ g₁ τ))| := by
        rw [E1_def, E1_def]; simp only [neg_mul]
      _ ≤ |(α₀' * tc.a * ∫ τ in (0 : ℝ)..α₀, N₁ g₁ τ / L₁ g₁ τ) -
            α₀' * tc.a * ∫ τ in (0 : ℝ)..α₀', N₁ g₁ τ / L₁ g₁ τ| :=
        abs_exp_neg_sub_exp_neg_le hnn_g0 hnn_g1
      _ = α₀' * tc.a * ∫ τ in α₀..α₀', N₁ g₁ τ / L₁ g₁ τ := by
        rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg hα₀'.le tc.a_pos.le) hint_tail_nn)]
  have htail_bd : α₀' * tc.a * ∫ τ in α₀..α₀', N₁ g₁ τ / L₁ g₁ τ ≤
      tc.a * (c.N1M / c.L1m) * αmax ^ (c.μ - c.ν + 1) * |α₀ - α₀'| := by
    have hint_le : ∫ τ in α₀..α₀', N₁ g₁ τ / L₁ g₁ τ ≤
        ∫ _ in α₀..α₀', (c.N1M / c.L1m) * αmax ^ (c.μ - c.ν) := by
      refine intervalIntegral.integral_mono_on hα (hint_g0.symm.trans hint_g1)
        intervalIntegrable_const fun τ hτ => ?_
      have hτ0 := hα₀.trans_le hτ.1
      have hτm : τ ∈ Set.Ioc 0 α₀' := ⟨hτ0, hτ.2⟩
      calc
        N₁ g₁ τ / L₁ g₁ τ ≤ (c.N1M * τ ^ (-c.ν)) / (c.L1m * τ ^ (-c.μ)) :=
          div_le_div₀ (mul_nonneg c.N1M_pos.le (Real.rpow_nonneg hτ0.le _)) (hNgb τ hτm).2
            (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hτ0 _)) (hLgb τ hτm).1
        _ = (c.N1M / c.L1m) * τ ^ (c.μ - c.ν) := by
          rw [mul_div_mul_comm, ← Real.rpow_sub hτ0, neg_sub_neg]
        _ ≤ (c.N1M / c.L1m) * αmax ^ (c.μ - c.ν) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg c.N1M_pos.le c.L1m_pos.le)
          exact Real.rpow_le_rpow hτ0.le (hτ.2.trans hmem₁.2) (by linarith [c.ν_lt_μ])
    have hconst : ∫ _ in α₀..α₀', (c.N1M / c.L1m) * αmax ^ (c.μ - c.ν) =
        (c.N1M / c.L1m) * αmax ^ (c.μ - c.ν) * |α₀ - α₀'| := by
      rw [intervalIntegral.integral_const, smul_eq_mul, ← abs_of_nonneg (sub_nonneg.2 hα),
        abs_sub_comm]
      ring
    have hαmax : 0 < αmax := hα₀'.trans_le hmem₁.2
    have hpow : αmax * αmax ^ (c.μ - c.ν) = αmax ^ (c.μ - c.ν + 1) := by
      rw [add_comm (c.μ - c.ν) 1, Real.rpow_add hαmax, Real.rpow_one]
    have hc_nn : 0 ≤ (c.N1M / c.L1m) * αmax ^ (c.μ - c.ν) * |α₀ - α₀'| :=
      mul_nonneg (mul_nonneg (div_nonneg c.N1M_pos.le c.L1m_pos.le)
        (Real.rpow_nonneg hαmax.le _)) (abs_nonneg _)
    calc
      α₀' * tc.a * ∫ τ in α₀..α₀', N₁ g₁ τ / L₁ g₁ τ ≤
          α₀' * tc.a * ((c.N1M / c.L1m) * αmax ^ (c.μ - c.ν) * |α₀ - α₀'|) :=
        mul_le_mul_of_nonneg_left (hint_le.trans_eq hconst) (mul_pos hα₀' tc.a_pos).le
      _ ≤ αmax * tc.a * ((c.N1M / c.L1m) * αmax ^ (c.μ - c.ν) * |α₀ - α₀'|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmem₁.2 tc.a_pos.le) hc_nn
      _ = tc.a * (c.N1M / c.L1m) * (αmax * αmax ^ (c.μ - c.ν)) * |α₀ - α₀'| := by ring
      _ = tc.a * (c.N1M / c.L1m) * αmax ^ (c.μ - c.ν + 1) * |α₀ - α₀'| := by rw [hpow]
  have hdiff1 := E1_cross_pointwise tc hmin hInt hmem₀ hmem₁ hα f₁ g₁ hf₁c hg₁c hα₀.le le_rfl
  have hδ := f1Sol_cross_lip tc hmin hmax_lt hInt hmem₀ hmem₁ hα
  have hE1Bar_le : E1Bar c tc.a α₀ ≤ E1Bar c tc.a αmax :=
    E1Bar_mono tc.a_pos.le hα₀.le hmem₀.2
  have hE1Bar_nn : 0 ≤ E1Bar c tc.a αmax :=
    E1Bar_nonneg tc.a_pos.le (hα₀.trans_le hmem₀.2).le
  have hδ_nn : 0 ≤ sSup ((fun τ => |f₁ τ - g₁ τ|) '' Set.Icc 0 α₀) :=
    le_trans (abs_nonneg (f₁ 0 - g₁ 0))
      (le_csSup (isCompact_Icc.image_of_continuousOn
        ((hf₁c.sub (hg₁c.mono (Set.Icc_subset_Icc_right hα))).abs)).bddAbove
        ⟨0, Set.left_mem_Icc.2 hα₀.le, rfl⟩)
  have hpow0 : α₀ ^ (c.μ - c.ν + 1) ≤ αmax ^ (c.μ - c.ν + 1) :=
    Real.rpow_le_rpow hα₀.le hmem₀.2 (by linarith [c.ν_lt_μ])
  have hcoef1 : 0 ≤ tc.a * c.N1M / (c.L1m * (c.μ - c.ν + 1)) :=
    div_nonneg (mul_nonneg tc.a_pos.le c.N1M_pos.le)
      (mul_pos c.L1m_pos (show (0 : ℝ) < c.μ - c.ν + 1 by linarith [c.ν_lt_μ])).le
  calc
    |E1 L₁ N₁ tc.a α₀ α₀ f₁ - E1 L₁ N₁ tc.a α₀' α₀' g₁| ≤
        |E1 L₁ N₁ tc.a α₀ α₀ f₁ - E1 L₁ N₁ tc.a α₀' α₀ g₁| +
          |E1 L₁ N₁ tc.a α₀' α₀ g₁ - E1 L₁ N₁ tc.a α₀' α₀' g₁| := abs_sub_le _ _ _
    _ ≤ (E1Bar c tc.a α₀ * sSup ((fun τ => |f₁ τ - g₁ τ|) '' Set.Icc 0 α₀) +
          (tc.a * c.N1M / (c.L1m * (c.μ - c.ν + 1))) * α₀ ^ (c.μ - c.ν + 1) * |α₀ - α₀'|) +
          tc.a * (c.N1M / c.L1m) * αmax ^ (c.μ - c.ν + 1) * |α₀ - α₀'| := by
        refine add_le_add ?_ (hdiff2.trans htail_bd)
        simpa [E1Bar_def] using hdiff1
    _ ≤ (E1Bar c tc.a αmax * (crossDelta1Const tc c αmax * |α₀ - α₀'|) +
          (tc.a * c.N1M / (c.L1m * (c.μ - c.ν + 1))) * αmax ^ (c.μ - c.ν + 1) * |α₀ - α₀'|) +
          tc.a * (c.N1M / c.L1m) * αmax ^ (c.μ - c.ν + 1) * |α₀ - α₀'| := by gcongr
    _ = B1Sharp tc c αmax * |α₀ - α₀'| := by
        rw [B1Sharp_def]
        have hL1m : c.L1m ≠ 0 := c.L1m_pos.ne'
        have hmn : c.μ - c.ν + 1 ≠ 0 := by linarith [c.ν_lt_μ]
        field_simp [hL1m, hmn]
        ring

end LiquidCrossAlpha

end Papers.arxiv_2311_03086

end
