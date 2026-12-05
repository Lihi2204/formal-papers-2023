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

public import Papers.arxiv_2311_03086.Bounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lipschitz Estimates (Lemma 2) for the Cylindrical Stefan Operators

Complete proof of Lemma 2 (`lem2`, equations `e49`–`e56`) giving Lipschitz dependence of `E1`,
`F1`, `E2`, `F2`, and `F2Inf` on the temperature profile `f₁` or `f₂`.

## Main declarations

* Nonnegativity of Lipschitz constants: `E1Bar_nonneg`, `F1Bar_nonneg`, `E2Bar_nonneg`,
  `F2Bar_nonneg`.
* Lemma 2 (`e49`–`e52`): `E1_lip_pointwise_of_raw`, `E1_lip_of_raw`, `E1_lip`, `F1_lip_of_raw`,
  `F1_lip`, `E2_lip_of_raw`, `E2_lip`, `F2_lip_of_raw`, `F2_lip`, `F2Inf_lip_of_raw`, `F2Inf_lip`.

## Source correspondence

Formalizes Section 3.1, Lemma 2 (`\label{lem2}`, equations `e49`–`e56`) of
`BoBrKhNa-ArXiv-6-11-23.tex` (`arXiv:2311.03086v1`).

## Formalization Notes

None for Lemma 2.
-/

public section

namespace Papers.arxiv_2311_03086

open Filter MeasureTheory Set

open scoped BoundedContinuousFunction Topology

section Helpers

private theorem integral_zero_rpow {η r : ℝ} (hr : -1 < r) :
    ∫ s in (0 : ℝ)..η, s ^ r = η ^ (r + 1) / (r + 1) := by
  rw [integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]

private theorem intervalIntegrable_zero_rpow {η r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun s : ℝ => s ^ r) volume 0 η :=
  intervalIntegral.intervalIntegrable_rpow' hr

private theorem intervalIntegrable_pos_rpow {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ => s ^ r) volume a b := by
  refine intervalIntegral.intervalIntegrable_rpow ?_
  right
  intro hmem
  rw [Set.uIcc_of_le hab] at hmem
  linarith [hmem.1]

private theorem integral_pos_rpow_of_lt {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hr : r < -1) :
    ∫ s in a..b, s ^ r = (1 / a ^ (-(r + 1)) - 1 / b ^ (-(r + 1))) / (-(r + 1)) := by
  have hnot : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    intro hmem
    linarith [hmem.1]
  rw [integral_rpow (Or.inr ⟨hr.ne, hnot⟩)]
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : a ^ (r + 1) = 1 / a ^ (-(r + 1)) := by
    rw [one_div, ← Real.rpow_neg ha.le, neg_neg]
  have h2 : b ^ (r + 1) = 1 / b ^ (-(r + 1)) := by
    rw [one_div, ← Real.rpow_neg hb.le, neg_neg]
  rw [h1, h2]
  have hne : -(r + 1) ≠ 0 := by linarith
  field_simp [hne]
  ring

theorem E1Bar_nonneg {c : GrowthExponents} {a α₀ : ℝ} (ha : 0 ≤ a) (hα₀ : 0 ≤ α₀) :
    0 ≤ E1Bar c a α₀ := by
  rw [E1Bar_def]
  exact mul_nonneg (div_nonneg (mul_nonneg hα₀ ha) c.L1m_pos.le)
    (add_nonneg
      (div_nonneg (mul_nonneg c.N1Bar_nonneg (Real.rpow_nonneg hα₀ _)) (by linarith [c.μ_pos]))
      (div_nonneg (mul_nonneg (div_nonneg (mul_nonneg c.L1Bar_nonneg c.N1M_pos.le) c.L1m_pos.le)
        (Real.rpow_nonneg hα₀ _)) (by linarith [c.one_lt_μ, c.ν_lt_μ])))

theorem F1Bar_nonneg {c : GrowthExponents} {a α₀ : ℝ} (ha : 0 ≤ a) (hα₀ : 0 ≤ α₀) :
    0 ≤ F1Bar c a α₀ := by
  rw [F1Bar_def]
  refine add_nonneg (mul_nonneg (div_nonneg (mul_nonneg hα₀ ha) (sq_nonneg _)) ?_)
    (mul_nonneg (div_nonneg c.L1Bar_nonneg (sq_nonneg _))
      (div_nonneg (Real.rpow_nonneg hα₀ _) (by linarith [c.μ_pos])))
  exact add_nonneg
    (div_nonneg (mul_nonneg c.N1Bar_nonneg (Real.rpow_nonneg hα₀ _))
      (mul_pos (by linarith [c.μ_pos]) (by linarith [c.μ_pos])).le)
    (div_nonneg (mul_nonneg (div_nonneg (mul_nonneg c.L1Bar_nonneg c.N1M_pos.le) c.L1m_pos.le)
      (Real.rpow_nonneg hα₀ _))
      (mul_pos (by linarith [c.one_lt_μ, c.ν_lt_μ]) (by linarith [c.one_lt_μ, c.ν_lt_μ])).le)

theorem E2Bar_nonneg {c : GrowthExponents} {a α₀ : ℝ} (ha : 0 ≤ a) (hα₀ : 0 ≤ α₀) :
    0 ≤ E2Bar c a α₀ := by
  rw [E2Bar_def]
  refine mul_nonneg (div_nonneg (mul_nonneg hα₀ ha) c.L2m_pos.le) ?_
  exact add_nonneg
    (div_nonneg (div_nonneg c.N2Bar_nonneg (by linarith [c.two_lt_β]))
      (Real.rpow_nonneg hα₀ _))
    (div_nonneg (div_nonneg (mul_nonneg c.L2Bar_nonneg c.N2M_pos.le)
      (mul_pos c.L2m_pos (by linarith [c.σ_add_two_lt_β, c.β_pos])).le)
      (Real.rpow_nonneg hα₀ _))

theorem F2Bar_nonneg {c : GrowthExponents} {a α₀ : ℝ} (ha : 0 ≤ a) (hα₀ : 0 ≤ α₀) :
    0 ≤ F2Bar c a α₀ := by
  rw [F2Bar_def]
  refine add_nonneg (div_nonneg (mul_nonneg (div_nonneg (mul_nonneg hα₀ ha)
      (mul_pos c.β_pos (sq_pos_of_pos c.L2m_pos)).le) ?_) (Real.rpow_nonneg hα₀ _))
    (div_nonneg (div_nonneg c.L2Bar_nonneg
      (mul_pos (by linarith [c.β_pos]) (sq_pos_of_pos c.L2m_pos)).le) (Real.rpow_nonneg hα₀ _))
  exact add_nonneg
    (div_nonneg (div_nonneg c.N2Bar_nonneg (by linarith [c.two_lt_β])) (Real.rpow_nonneg hα₀ _))
    (div_nonneg (div_nonneg (mul_nonneg c.L2Bar_nonneg c.N2M_pos.le)
      (mul_pos c.L2m_pos (by linarith [c.σ_add_two_lt_β, c.β_pos])).le)
      (Real.rpow_nonneg hα₀ _))

end Helpers

section Lemma2

variable {c : GrowthExponents} {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ} {a α₀ : ℝ}

/-- Pointwise bound on `|E₁(0, η, f₁) - E₁(0, η, f₁')|` as a function of `η` (`lem2` proof). -/
theorem E1_lip_pointwise_of_raw (ha : 0 < a) (hα₀ : 0 < α₀) (f₁ g₁ : ℝ → ℝ)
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
    |E1 L₁ N₁ a α₀ η f₁ - E1 L₁ N₁ a α₀ η g₁| ≤
      (α₀ * a / c.L1m * (c.N1Bar * η ^ (c.μ + 1) / (c.μ + 1) +
        (c.L1Bar * c.N1M / c.L1m) * η ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1))) * δ := by
  have hintf := intervalIntegrable_N1_div_L1 f₁ hLf hNf hLfb hNfb hη0 hηα
  have hintg := intervalIntegrable_N1_div_L1 g₁ hLg hNg hLgb hNgb hη0 hηα
  have hnn_f : 0 ≤ α₀ * a * ∫ s in (0 : ℝ)..η, N₁ f₁ s / L₁ f₁ s := by
    refine mul_nonneg (mul_nonneg hα₀.le ha.le) ?_
    rw [intervalIntegral.integral_of_le hη0]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
    have hsm : s ∈ Set.Ioc 0 α₀ := ⟨hs.1, hs.2.trans hηα⟩
    exact div_nonneg (le_trans (mul_pos c.N1m_pos (Real.rpow_pos_of_pos hs.1 _)).le (hNfb s hsm).1)
      (le_trans (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs.1 _)).le (hLfb s hsm).1)
  have hnn_g : 0 ≤ α₀ * a * ∫ s in (0 : ℝ)..η, N₁ g₁ s / L₁ g₁ s := by
    refine mul_nonneg (mul_nonneg hα₀.le ha.le) ?_
    rw [intervalIntegral.integral_of_le hη0]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
    have hsm : s ∈ Set.Ioc 0 α₀ := ⟨hs.1, hs.2.trans hηα⟩
    exact div_nonneg (le_trans (mul_pos c.N1m_pos (Real.rpow_pos_of_pos hs.1 _)).le (hNgb s hsm).1)
      (le_trans (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs.1 _)).le (hLgb s hsm).1)
  have h1 : |E1 L₁ N₁ a α₀ η f₁ - E1 L₁ N₁ a α₀ η g₁| ≤
      α₀ * a * ∫ s in (0 : ℝ)..η, |N₁ f₁ s / L₁ f₁ s - N₁ g₁ s / L₁ g₁ s| := by
    rw [E1_def, E1_def]
    calc
      |Real.exp (-α₀ * a * ∫ s in (0 : ℝ)..η, N₁ f₁ s / L₁ f₁ s) -
          Real.exp (-α₀ * a * ∫ s in (0 : ℝ)..η, N₁ g₁ s / L₁ g₁ s)| =
          |Real.exp (-(α₀ * a * ∫ s in (0 : ℝ)..η, N₁ f₁ s / L₁ f₁ s)) -
            Real.exp (-(α₀ * a * ∫ s in (0 : ℝ)..η, N₁ g₁ s / L₁ g₁ s))| := by
        simp only [neg_mul]
      _ ≤ |(α₀ * a * ∫ s in (0 : ℝ)..η, N₁ f₁ s / L₁ f₁ s) -
            (α₀ * a * ∫ s in (0 : ℝ)..η, N₁ g₁ s / L₁ g₁ s)| :=
        abs_exp_neg_sub_exp_neg_le hnn_f hnn_g
      _ = α₀ * a * |∫ s in (0 : ℝ)..η, (N₁ f₁ s / L₁ f₁ s - N₁ g₁ s / L₁ g₁ s)| := by
        rw [← mul_sub, abs_mul, abs_of_pos (mul_pos hα₀ ha),
          intervalIntegral.integral_sub hintf hintg]
      _ ≤ α₀ * a * ∫ s in (0 : ℝ)..η, |N₁ f₁ s / L₁ f₁ s - N₁ g₁ s / L₁ g₁ s| := by
        gcongr
        exact intervalIntegral.abs_integral_le_integral_abs hη0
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
  have h2 : ∫ s in (0 : ℝ)..η, |N₁ f₁ s / L₁ f₁ s - N₁ g₁ s / L₁ g₁ s| ≤
      ((c.N1Bar / c.L1m) * (η ^ (c.μ + 1) / (c.μ + 1)) +
        (c.L1Bar * c.N1M / c.L1m ^ 2) * (η ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1))) * δ := by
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
        field_simp [hLfpos.ne', hLgpos.ne']
        ring
      rw [hdiff]
      calc
        |(N₁ f₁ s - N₁ g₁ s) / L₁ f₁ s + N₁ g₁ s * (L₁ g₁ s - L₁ f₁ s) / (L₁ f₁ s * L₁ g₁ s)| ≤
            |(N₁ f₁ s - N₁ g₁ s) / L₁ f₁ s| +
              |N₁ g₁ s * (L₁ g₁ s - L₁ f₁ s) / (L₁ f₁ s * L₁ g₁ s)| := abs_add_le _ _
        _ = |N₁ f₁ s - N₁ g₁ s| / L₁ f₁ s +
              N₁ g₁ s * |L₁ f₁ s - L₁ g₁ s| / (L₁ f₁ s * L₁ g₁ s) := by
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
            rw [← Real.rpow_add hs0, ← Real.rpow_sub hs0]
            congr 1; ring
          have hmu : s ^ c.μ ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
          calc
            (c.N1Bar * δ) / (c.L1m * s ^ (-c.μ)) +
                (c.N1M * s ^ (-c.ν)) * (c.L1Bar * δ) /
                  ((c.L1m * s ^ (-c.μ)) * (c.L1m * s ^ (-c.μ))) =
                (c.N1Bar * δ / c.L1m) * s ^ c.μ +
                  (c.L1Bar * δ * c.N1M / c.L1m ^ 2) *
                    (s ^ (-c.ν) / (s ^ (-c.μ) * s ^ (-c.μ))) := by
              rw [h1]
              field_simp [hmu]
            _ = (c.N1Bar * δ / c.L1m) * s ^ c.μ +
                  (c.L1Bar * δ * c.N1M / c.L1m ^ 2) * s ^ (2 * c.μ - c.ν) := by rw [h2']
    refine hpt.trans_eq ?_
    rw [intervalIntegral.integral_add ((intervalIntegrable_zero_rpow hr1).const_mul _)
      ((intervalIntegrable_zero_rpow hr2).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_zero_rpow hr1, integral_zero_rpow hr2]
    ring
  calc
    |E1 L₁ N₁ a α₀ η f₁ - E1 L₁ N₁ a α₀ η g₁| ≤
        α₀ * a * (((c.N1Bar / c.L1m) * (η ^ (c.μ + 1) / (c.μ + 1)) +
          (c.L1Bar * c.N1M / c.L1m ^ 2) * (η ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1))) *
            δ) := h1.trans (mul_le_mul_of_nonneg_left h2 (mul_pos hα₀ ha).le)
    _ = (α₀ * a / c.L1m * (c.N1Bar * η ^ (c.μ + 1) / (c.μ + 1) +
          (c.L1Bar * c.N1M / c.L1m) * η ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1))) * δ := by
      ring

/-- **Lemma 2 (`e49`)**: `|E₁(0, η, f₁) - E₁(0, η, f₁^*)| ≤ Ē₁(α₀) δ`. -/
theorem E1_lip_of_raw (ha : 0 < a) (hα₀ : 0 < α₀) (f₁ g₁ : ℝ → ℝ)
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
    |E1 L₁ N₁ a α₀ η f₁ - E1 L₁ N₁ a α₀ η g₁| ≤ E1Bar c a α₀ * δ := by
  have h1 := E1_lip_pointwise_of_raw ha hα₀ f₁ g₁ hLf hNf hLg hNg hLfb hNfb hLgb hNgb hδ
    hLlip hNlip hη0 hηα
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hδ)
  rw [E1Bar_def]
  have hp1 : η ^ (c.μ + 1) ≤ α₀ ^ (c.μ + 1) :=
    Real.rpow_le_rpow hη0 hηα (by linarith [c.μ_pos])
  have hp2 : η ^ (2 * c.μ - c.ν + 1) ≤ α₀ ^ (2 * c.μ - c.ν + 1) :=
    Real.rpow_le_rpow hη0 hηα (by linarith [c.one_lt_μ, c.ν_lt_μ])
  have hc0 : 0 ≤ α₀ * a / c.L1m := div_nonneg (mul_nonneg hα₀.le ha.le) c.L1m_pos.le
  have hμ1 : 0 ≤ c.μ + 1 := by linarith [c.μ_pos]
  have hμν1 : 0 ≤ 2 * c.μ - c.ν + 1 := by linarith [c.one_lt_μ, c.ν_lt_μ]
  have hN1b := c.N1Bar_nonneg
  have hLN := div_nonneg (mul_nonneg c.L1Bar_nonneg c.N1M_pos.le) c.L1m_pos.le
  gcongr

/-- **Lemma 2 (`e49`)** for `f₁, f₁' : C0 α₀`. -/
theorem E1_lip (ha : 0 < a) (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) (f₁ f₁' : C0 α₀)
    {η : ℝ} (hη0 : 0 ≤ η) (hηα : η ≤ α₀) :
    |E1 L₁ N₁ a α₀ η (Set.IccExtend hα₀.le f₁) - E1 L₁ N₁ a α₀ η (Set.IccExtend hα₀.le f₁')| ≤
      E1Bar c a α₀ * dist f₁ f₁' :=
  E1_lip_of_raw ha hα₀ _ _ (hb.L1_cont f₁) (hb.N1_cont f₁) (hb.L1_cont f₁') (hb.N1_cont f₁')
    (hb.L1_bounds f₁) (hb.N1_bounds f₁) (hb.L1_bounds f₁') (hb.N1_bounds f₁') dist_nonneg
    (hb.L1_lip f₁ f₁') (hb.N1_lip f₁ f₁') hη0 hηα

/-- **Lemma 2 (`e50`)**: `|F₁(0, η, f₁) - F₁(0, η, f₁^*)| ≤ F̄₁(α₀) δ`. -/
theorem F1_lip_of_raw (ha : 0 < a) (hα₀ : 0 < α₀) (f₁ g₁ : ℝ → ℝ)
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
    |F1 L₁ N₁ a α₀ η f₁ - F1 L₁ N₁ a α₀ η g₁| ≤ F1Bar c a α₀ * δ := by
  have hintf := intervalIntegrable_F1_integrand ha hα₀ f₁ hLf hNf hLfb hNfb hη0 hηα
  have hintg := intervalIntegrable_F1_integrand ha hα₀ g₁ hLg hNg hLgb hNgb hη0 hηα
  have hint_diff : IntervalIntegrable (fun s =>
      |E1 L₁ N₁ a α₀ s f₁ / (s * L₁ f₁ s) - E1 L₁ N₁ a α₀ s g₁ / (s * L₁ g₁ s)|) volume 0 η :=
    (hintf.sub hintg).abs
  have hr1 : -1 < 2 * c.μ := by linarith [c.one_lt_μ]
  have hr2 : -1 < 3 * c.μ - c.ν := by linarith [c.one_lt_μ, c.ν_lt_μ]
  have hr3 : -1 < 2 * c.μ - 1 := by linarith [c.one_lt_μ]
  set k1 := α₀ * a / c.L1m ^ 2 * (c.N1Bar * δ / (c.μ + 1))
  set k2 := α₀ * a / c.L1m ^ 2 * (c.L1Bar * δ * c.N1M / (c.L1m * (2 * c.μ - c.ν + 1)))
  set k3 := c.L1Bar * δ / c.L1m ^ 2
  have hmaj : IntervalIntegrable (fun s =>
      k1 * s ^ (2 * c.μ) + k2 * s ^ (3 * c.μ - c.ν) + k3 * s ^ (2 * c.μ - 1)) volume 0 η :=
    (((intervalIntegrable_zero_rpow hr1).const_mul _).add
      ((intervalIntegrable_zero_rpow hr2).const_mul _)).add
      ((intervalIntegrable_zero_rpow hr3).const_mul _)
  have h1 : |F1 L₁ N₁ a α₀ η f₁ - F1 L₁ N₁ a α₀ η g₁| ≤
      ∫ s in (0 : ℝ)..η, |E1 L₁ N₁ a α₀ s f₁ / (s * L₁ f₁ s) -
        E1 L₁ N₁ a α₀ s g₁ / (s * L₁ g₁ s)| := by
    rw [F1_def, F1_def, ← intervalIntegral.integral_sub hintf hintg]
    exact intervalIntegral.abs_integral_le_integral_abs hη0
  have h2 : ∫ s in (0 : ℝ)..η, |E1 L₁ N₁ a α₀ s f₁ / (s * L₁ f₁ s) -
        E1 L₁ N₁ a α₀ s g₁ / (s * L₁ g₁ s)| ≤
      ∫ s in (0 : ℝ)..η,
        k1 * s ^ (2 * c.μ) + k2 * s ^ (3 * c.μ - c.ν) + k3 * s ^ (2 * c.μ - 1) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hη0 hint_diff hmaj fun s hs => ?_
    have hs0 := hs.1
    have hsm : s ∈ Set.Ioc 0 α₀ := ⟨hs0, hs.2.le.trans hηα⟩
    have hLfpos := lt_of_lt_of_le (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)) (hLfb s hsm).1
    have hLgpos := lt_of_lt_of_le (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)) (hLgb s hsm).1
    have hdiff : E1 L₁ N₁ a α₀ s f₁ / (s * L₁ f₁ s) - E1 L₁ N₁ a α₀ s g₁ / (s * L₁ g₁ s) =
        (E1 L₁ N₁ a α₀ s f₁ - E1 L₁ N₁ a α₀ s g₁) / (s * L₁ f₁ s) +
          E1 L₁ N₁ a α₀ s g₁ * (L₁ g₁ s - L₁ f₁ s) / (s * L₁ f₁ s * L₁ g₁ s) := by
      field_simp [hs0.ne', hLfpos.ne', hLgpos.ne']
      ring
    have hE1g_le : E1 L₁ N₁ a α₀ s g₁ ≤ 1 :=
      (E1_bounds_of_raw ha hα₀ g₁ hLg hNg hLgb hNgb hs0.le hsm.2).2.trans
        (Real.exp_le_one_iff.2 (by
          have : 0 ≤ α₀ * a * c.N1m / c.L1M * (s ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1)) :=
            mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hα₀.le ha.le) c.N1m_pos.le)
              c.L1M_pos.le) (div_nonneg (Real.rpow_nonneg hs0.le _) (by linarith [c.ν_lt_μ]))
          linarith))
    have hE1_pt := E1_lip_pointwise_of_raw ha hα₀ f₁ g₁ hLf hNf hLg hNg hLfb hNfb hLgb hNgb hδ
      hLlip hNlip hs0.le hsm.2
    rw [hdiff]
    have htr : |E1 L₁ N₁ a α₀ s f₁ - E1 L₁ N₁ a α₀ s g₁| / (s * L₁ f₁ s) ≤
        k1 * s ^ (2 * c.μ) + k2 * s ^ (3 * c.μ - c.ν) := by
      calc
        |E1 L₁ N₁ a α₀ s f₁ - E1 L₁ N₁ a α₀ s g₁| / (s * L₁ f₁ s) ≤
            ((α₀ * a / c.L1m * (c.N1Bar * s ^ (c.μ + 1) / (c.μ + 1) +
              (c.L1Bar * c.N1M / c.L1m) * s ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1))) * δ) /
              (s * (c.L1m * s ^ (-c.μ))) := by
          have hnum_nn : 0 ≤ (α₀ * a / c.L1m * (c.N1Bar * s ^ (c.μ + 1) / (c.μ + 1) +
              (c.L1Bar * c.N1M / c.L1m) * s ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1))) *
                δ := by
            refine mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hα₀.le ha.le) c.L1m_pos.le)
              (add_nonneg ?_ ?_)) hδ
            · exact div_nonneg (mul_nonneg c.N1Bar_nonneg (Real.rpow_nonneg hs0.le _))
                (by linarith [c.μ_pos])
            · exact div_nonneg (mul_nonneg (div_nonneg (mul_nonneg c.L1Bar_nonneg c.N1M_pos.le)
                c.L1m_pos.le) (Real.rpow_nonneg hs0.le _)) (by linarith [c.one_lt_μ, c.ν_lt_μ])
          exact div_le_div₀ hnum_nn hE1_pt
            (mul_pos hs0 (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)))
            (mul_le_mul_of_nonneg_left (hLfb s hsm).1 hs0.le)
        _ = k1 * s ^ (2 * c.μ) + k2 * s ^ (3 * c.μ - c.ν) := by
          have hsne : s ≠ 0 := hs0.ne'
          have h1 : s ^ (c.μ + 1) / (s * s ^ (-c.μ)) = s ^ (2 * c.μ) := by
            rw [Real.rpow_add hs0, Real.rpow_one, Real.rpow_neg hs0.le]
            have hmu : s ^ c.μ ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
            have h2mu : s ^ c.μ * s ^ c.μ = s ^ (2 * c.μ) := by
              rw [← Real.rpow_add hs0]; congr 1; ring
            rw [← h2mu]
            field_simp [hsne, hmu]
          have h2' : s ^ (2 * c.μ - c.ν + 1) / (s * s ^ (-c.μ)) = s ^ (3 * c.μ - c.ν) := by
            rw [Real.rpow_add hs0, Real.rpow_one, Real.rpow_neg hs0.le]
            have hmu : s ^ c.μ ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
            have hcomb : s ^ (2 * c.μ - c.ν) * s ^ c.μ = s ^ (3 * c.μ - c.ν) := by
              rw [← Real.rpow_add hs0]; congr 1; ring
            calc
              s ^ (2 * c.μ - c.ν) * s / (s * (s ^ c.μ)⁻¹) =
                  s ^ (2 * c.μ - c.ν) * s ^ c.μ := by field_simp [hsne, hmu]
              _ = s ^ (3 * c.μ - c.ν) := hcomb
          calc
            ((α₀ * a / c.L1m * (c.N1Bar * s ^ (c.μ + 1) / (c.μ + 1) +
                (c.L1Bar * c.N1M / c.L1m) * s ^ (2 * c.μ - c.ν + 1) / (2 * c.μ - c.ν + 1))) *
                  δ) / (s * (c.L1m * s ^ (-c.μ))) =
                k1 * (s ^ (c.μ + 1) / (s * s ^ (-c.μ))) +
                  k2 * (s ^ (2 * c.μ - c.ν + 1) / (s * s ^ (-c.μ))) := by
              have hL1m : c.L1m ≠ 0 := c.L1m_pos.ne'
              have h2mn : 2 * c.μ - c.ν + 1 ≠ 0 := by linarith [c.one_lt_μ, c.ν_lt_μ]
              have hm1 : c.μ + 1 ≠ 0 := by linarith [c.μ_pos]
              have hs_pos : s ≠ 0 := hs0.ne'
              have hsmu : s ^ (-c.μ) ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
              dsimp only [k1, k2]
              field_simp [hL1m, h2mn, hm1, hs_pos, hsmu]
            _ = k1 * s ^ (2 * c.μ) + k2 * s ^ (3 * c.μ - c.ν) := by rw [h1, h2']
    have htr2 : |E1 L₁ N₁ a α₀ s g₁ * (L₁ g₁ s - L₁ f₁ s) / (s * L₁ f₁ s * L₁ g₁ s)| ≤
        k3 * s ^ (2 * c.μ - 1) := by
      rw [abs_div, abs_mul, abs_of_pos (E1_pos _ _ _ _ _ _),
        abs_sub_comm (L₁ g₁ s), abs_of_pos (mul_pos (mul_pos hs0 hLfpos) hLgpos)]
      calc
        E1 L₁ N₁ a α₀ s g₁ * |L₁ f₁ s - L₁ g₁ s| / (s * L₁ f₁ s * L₁ g₁ s) ≤
            1 * (c.L1Bar * δ) / (s * (c.L1m * s ^ (-c.μ)) * (c.L1m * s ^ (-c.μ))) :=
          div_le_div₀ (mul_nonneg zero_le_one (mul_nonneg c.L1Bar_nonneg hδ))
            (mul_le_mul hE1g_le (hLlip s hsm) (abs_nonneg _) zero_le_one)
            (mul_pos (mul_pos hs0 (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)))
              (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)))
            (mul_le_mul (mul_le_mul_of_nonneg_left (hLfb s hsm).1 hs0.le) (hLgb s hsm).1
              (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)).le (mul_pos hs0 hLfpos).le)
        _ = k3 * s ^ (2 * c.μ - 1) := by
          rw [Real.rpow_sub hs0, Real.rpow_one, Real.rpow_neg hs0.le]
          have h2mu : s ^ (2 * c.μ) = s ^ c.μ * s ^ c.μ := by
            rw [← Real.rpow_add hs0]; congr 1; ring
          rw [h2mu]
          have hsne : s ≠ 0 := hs0.ne'
          have hmu : s ^ c.μ ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
          dsimp only [k3]
          field_simp [hsne, hmu]
    calc
      |(E1 L₁ N₁ a α₀ s f₁ - E1 L₁ N₁ a α₀ s g₁) / (s * L₁ f₁ s) +
          E1 L₁ N₁ a α₀ s g₁ * (L₁ g₁ s - L₁ f₁ s) / (s * L₁ f₁ s * L₁ g₁ s)| ≤
          |(E1 L₁ N₁ a α₀ s f₁ - E1 L₁ N₁ a α₀ s g₁) / (s * L₁ f₁ s)| +
            |E1 L₁ N₁ a α₀ s g₁ * (L₁ g₁ s - L₁ f₁ s) / (s * L₁ f₁ s * L₁ g₁ s)| := abs_add_le _ _
      _ = |E1 L₁ N₁ a α₀ s f₁ - E1 L₁ N₁ a α₀ s g₁| / (s * L₁ f₁ s) +
            |E1 L₁ N₁ a α₀ s g₁ * (L₁ g₁ s - L₁ f₁ s) / (s * L₁ f₁ s * L₁ g₁ s)| := by
          rw [abs_div, abs_of_pos (mul_pos hs0 hLfpos)]
      _ ≤ (k1 * s ^ (2 * c.μ) + k2 * s ^ (3 * c.μ - c.ν)) + k3 * s ^ (2 * c.μ - 1) :=
          add_le_add htr htr2
  have h3 : ∫ s in (0 : ℝ)..η,
        k1 * s ^ (2 * c.μ) + k2 * s ^ (3 * c.μ - c.ν) + k3 * s ^ (2 * c.μ - 1) =
      k1 * (η ^ (2 * c.μ + 1) / (2 * c.μ + 1)) +
        k2 * (η ^ (3 * c.μ - c.ν + 1) / (3 * c.μ - c.ν + 1)) +
        k3 * (η ^ (2 * c.μ) / (2 * c.μ)) := by
    rw [intervalIntegral.integral_add
        (((intervalIntegrable_zero_rpow hr1).const_mul _).add
          ((intervalIntegrable_zero_rpow hr2).const_mul _))
        ((intervalIntegrable_zero_rpow hr3).const_mul _),
      intervalIntegral.integral_add
        ((intervalIntegrable_zero_rpow hr1).const_mul _)
        ((intervalIntegrable_zero_rpow hr2).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_zero_rpow hr1,
      integral_zero_rpow hr2, integral_zero_rpow hr3, show 2 * c.μ - 1 + 1 = 2 * c.μ by ring]
  have h4 : k1 * (η ^ (2 * c.μ + 1) / (2 * c.μ + 1)) +
        k2 * (η ^ (3 * c.μ - c.ν + 1) / (3 * c.μ - c.ν + 1)) +
        k3 * (η ^ (2 * c.μ) / (2 * c.μ)) ≤ F1Bar c a α₀ * δ := by
    have hp1 : η ^ (2 * c.μ + 1) ≤ α₀ ^ (2 * c.μ + 1) :=
      Real.rpow_le_rpow hη0 hηα (by linarith [c.μ_pos])
    have hp2 : η ^ (3 * c.μ - c.ν + 1) ≤ α₀ ^ (3 * c.μ - c.ν + 1) :=
      Real.rpow_le_rpow hη0 hηα (by linarith [c.one_lt_μ, c.ν_lt_μ])
    have hp3 : η ^ (2 * c.μ) ≤ α₀ ^ (2 * c.μ) :=
      Real.rpow_le_rpow hη0 hηα (by linarith [c.μ_pos])
    have hk1 : 0 ≤ k1 := mul_nonneg (div_nonneg (mul_nonneg hα₀.le ha.le) (sq_nonneg _))
      (div_nonneg (mul_nonneg c.N1Bar_nonneg hδ) (by linarith [c.μ_pos]))
    have hk2 : 0 ≤ k2 := mul_nonneg (div_nonneg (mul_nonneg hα₀.le ha.le) (sq_nonneg _))
      (div_nonneg (mul_nonneg (mul_nonneg c.L1Bar_nonneg hδ) c.N1M_pos.le)
        (mul_pos c.L1m_pos (by linarith [c.one_lt_μ, c.ν_lt_μ])).le)
    have hk3 : 0 ≤ k3 := div_nonneg (mul_nonneg c.L1Bar_nonneg hδ) (sq_nonneg _)
    have hμ0 : 0 ≤ 2 * c.μ + 1 := by linarith [c.μ_pos]
    have h3μ : 0 ≤ 3 * c.μ - c.ν + 1 := by linarith [c.one_lt_μ, c.ν_lt_μ]
    have h2μ : 0 ≤ 2 * c.μ := by linarith [c.μ_pos]
    calc
      k1 * (η ^ (2 * c.μ + 1) / (2 * c.μ + 1)) +
          k2 * (η ^ (3 * c.μ - c.ν + 1) / (3 * c.μ - c.ν + 1)) +
          k3 * (η ^ (2 * c.μ) / (2 * c.μ)) ≤
          k1 * (α₀ ^ (2 * c.μ + 1) / (2 * c.μ + 1)) +
            k2 * (α₀ ^ (3 * c.μ - c.ν + 1) / (3 * c.μ - c.ν + 1)) +
            k3 * (α₀ ^ (2 * c.μ) / (2 * c.μ)) := by gcongr
      _ = F1Bar c a α₀ * δ := by
          have hL1m : c.L1m ≠ 0 := c.L1m_pos.ne'
          have hmu : c.μ ≠ 0 := c.μ_pos.ne'
          have hm1 : c.μ + 1 ≠ 0 := by linarith [c.μ_pos]
          have hm21 : 2 * c.μ + 1 ≠ 0 := by linarith [c.μ_pos]
          have h2mn : 2 * c.μ - c.ν + 1 ≠ 0 := by linarith [c.one_lt_μ, c.ν_lt_μ]
          have h3mn : 3 * c.μ - c.ν + 1 ≠ 0 := by linarith [c.one_lt_μ, c.ν_lt_μ]
          dsimp only [k1, k2, k3]
          rw [F1Bar_def]
          field_simp [hL1m, hmu, hm1, hm21, h2mn, h3mn]
  exact (h1.trans h2).trans (h3 ▸ h4)

/-- **Lemma 2 (`e50`)** for `f₁, f₁' : C0 α₀`. -/
theorem F1_lip (ha : 0 < a) (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) (f₁ f₁' : C0 α₀)
    {η : ℝ} (hη0 : 0 ≤ η) (hηα : η ≤ α₀) :
    |F1 L₁ N₁ a α₀ η (Set.IccExtend hα₀.le f₁) - F1 L₁ N₁ a α₀ η (Set.IccExtend hα₀.le f₁')| ≤
      F1Bar c a α₀ * dist f₁ f₁' :=
  F1_lip_of_raw ha hα₀ _ _ (hb.L1_cont f₁) (hb.N1_cont f₁) (hb.L1_cont f₁') (hb.N1_cont f₁')
    (hb.L1_bounds f₁) (hb.N1_bounds f₁) (hb.L1_bounds f₁') (hb.N1_bounds f₁') dist_nonneg
    (hb.L1_lip f₁ f₁') (hb.N1_lip f₁ f₁') hη0 hηα

/-- **Lemma 2 (`e51`)**: `|E₂(α₀, ξ, f₂) - E₂(α₀, ξ, f₂^*)| ≤ Ē₂(α₀) δ` for `ξ ≥ α₀`. -/
theorem E2_lip_of_raw (ha : 0 < a) (hα₀ : 0 < α₀) (f₂ g₂ : ℝ → ℝ)
    (hLf : ContinuousOn (L₂ f₂) (Set.Ici α₀)) (hNf : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hLg : ContinuousOn (L₂ g₂) (Set.Ici α₀)) (hNg : ContinuousOn (N₂ g₂) (Set.Ici α₀))
    (hLfb : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hNfb : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ)
    (hLgb : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ g₂ s ∧ L₂ g₂ s ≤ c.L2M * s ^ c.β)
    (hNgb : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ g₂ s ∧ N₂ g₂ s ≤ c.N2M * s ^ c.σ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hLlip : ∀ s ∈ Set.Ici α₀, |L₂ f₂ s - L₂ g₂ s| ≤ c.L2Bar * δ)
    (hNlip : ∀ s ∈ Set.Ici α₀, |N₂ f₂ s - N₂ g₂ s| ≤ c.N2Bar * δ)
    {ξ : ℝ} (hξ : α₀ ≤ ξ) :
    |E2 L₂ N₂ a α₀ ξ f₂ - E2 L₂ N₂ a α₀ ξ g₂| ≤ E2Bar c a α₀ * δ := by
  have hintf := intervalIntegrable_N2_div_L2 hα₀ f₂ hLf hNf hLfb hNfb hξ
  have hintg := intervalIntegrable_N2_div_L2 hα₀ g₂ hLg hNg hLgb hNgb hξ
  have hnn_f : 0 ≤ α₀ * a * ∫ s in α₀..ξ, N₂ f₂ s / L₂ f₂ s := by
    refine mul_nonneg (mul_nonneg hα₀.le ha.le) ?_
    refine intervalIntegral.integral_nonneg hξ fun s hs => ?_
    have hs0 := hα₀.trans_le hs.1
    exact div_nonneg (le_trans (mul_pos c.N2m_pos (Real.rpow_pos_of_pos hs0 _)).le (hNfb s hs.1).1)
      (le_trans (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)).le (hLfb s hs.1).1)
  have hnn_g : 0 ≤ α₀ * a * ∫ s in α₀..ξ, N₂ g₂ s / L₂ g₂ s := by
    refine mul_nonneg (mul_nonneg hα₀.le ha.le) ?_
    refine intervalIntegral.integral_nonneg hξ fun s hs => ?_
    have hs0 := hα₀.trans_le hs.1
    exact div_nonneg (le_trans (mul_pos c.N2m_pos (Real.rpow_pos_of_pos hs0 _)).le (hNgb s hs.1).1)
      (le_trans (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)).le (hLgb s hs.1).1)
  have h1 : |E2 L₂ N₂ a α₀ ξ f₂ - E2 L₂ N₂ a α₀ ξ g₂| ≤
      α₀ * a * ∫ s in α₀..ξ, |N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s| := by
    rw [E2_def, E2_def]
    calc
      |Real.exp (-α₀ * a * ∫ s in α₀..ξ, N₂ f₂ s / L₂ f₂ s) -
          Real.exp (-α₀ * a * ∫ s in α₀..ξ, N₂ g₂ s / L₂ g₂ s)| =
          |Real.exp (-(α₀ * a * ∫ s in α₀..ξ, N₂ f₂ s / L₂ f₂ s)) -
            Real.exp (-(α₀ * a * ∫ s in α₀..ξ, N₂ g₂ s / L₂ g₂ s))| := by
        simp only [neg_mul]
      _ ≤ |(α₀ * a * ∫ s in α₀..ξ, N₂ f₂ s / L₂ f₂ s) -
            (α₀ * a * ∫ s in α₀..ξ, N₂ g₂ s / L₂ g₂ s)| :=
        abs_exp_neg_sub_exp_neg_le hnn_f hnn_g
      _ = α₀ * a * |∫ s in α₀..ξ, (N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s)| := by
        rw [← mul_sub, abs_mul, abs_of_pos (mul_pos hα₀ ha),
          intervalIntegral.integral_sub hintf hintg]
      _ ≤ α₀ * a * ∫ s in α₀..ξ, |N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s| := by
        gcongr; exact intervalIntegral.abs_integral_le_integral_abs hξ
  have hint_diff :
      IntervalIntegrable (fun s => |N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s|) volume α₀ ξ :=
    (hintf.sub hintg).abs
  have hr1 : -c.β < -1 := by linarith [c.two_lt_β]
  have hr2 : c.σ - 2 * c.β < -1 := by linarith [c.σ_add_two_lt_β, c.β_pos]
  have hmaj : IntervalIntegrable (fun s =>
      (c.N2Bar * δ / c.L2m) * s ^ (-c.β) +
        (c.L2Bar * δ * c.N2M / c.L2m ^ 2) * s ^ (c.σ - 2 * c.β)) volume α₀ ξ :=
    ((intervalIntegrable_pos_rpow hα₀ hξ).const_mul _).add
      ((intervalIntegrable_pos_rpow hα₀ hξ).const_mul _)
  have h2 : ∫ s in α₀..ξ, |N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s| ≤
      ((c.N2Bar / (c.L2m * (c.β - 1))) / α₀ ^ (c.β - 1) +
        (c.L2Bar * c.N2M / (c.L2m ^ 2 * (2 * c.β - c.σ - 1))) /
          α₀ ^ (2 * c.β - c.σ - 1)) * δ := by
    have hpt : ∫ s in α₀..ξ, |N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s| ≤
        ∫ s in α₀..ξ,
          (c.N2Bar * δ / c.L2m) * s ^ (-c.β) +
            (c.L2Bar * δ * c.N2M / c.L2m ^ 2) * s ^ (c.σ - 2 * c.β) := by
      refine intervalIntegral.integral_mono_on hξ hint_diff hmaj fun s hs => ?_
      have hs0 := hα₀.trans_le hs.1
      have hLfpos := lt_of_lt_of_le (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)) (hLfb s hs.1).1
      have hLgpos := lt_of_lt_of_le (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)) (hLgb s hs.1).1
      have hNg_nn : 0 ≤ N₂ g₂ s :=
        le_trans (mul_pos c.N2m_pos (Real.rpow_pos_of_pos hs0 _)).le (hNgb s hs.1).1
      have hdiff : N₂ f₂ s / L₂ f₂ s - N₂ g₂ s / L₂ g₂ s =
          (N₂ f₂ s - N₂ g₂ s) / L₂ f₂ s + N₂ g₂ s * (L₂ g₂ s - L₂ f₂ s) / (L₂ f₂ s * L₂ g₂ s) := by
        field_simp [hLfpos.ne', hLgpos.ne']
        ring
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
    refine hpt.trans ?_
    rw [intervalIntegral.integral_add ((intervalIntegrable_pos_rpow hα₀ hξ).const_mul _)
      ((intervalIntegrable_pos_rpow hα₀ hξ).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pos_rpow_of_lt hα₀ hξ hr1, integral_pos_rpow_of_lt hα₀ hξ hr2, hneg1, hneg2]
    have hξ0 : 0 < ξ := hα₀.trans_le hξ
    have hd1 : 1 / α₀ ^ (c.β - 1) - 1 / ξ ^ (c.β - 1) ≤ 1 / α₀ ^ (c.β - 1) := by
      have : 0 ≤ 1 / ξ ^ (c.β - 1) := one_div_nonneg.2 (Real.rpow_nonneg hξ0.le _)
      linarith
    have hd2 : 1 / α₀ ^ (2 * c.β - c.σ - 1) - 1 / ξ ^ (2 * c.β - c.σ - 1) ≤
        1 / α₀ ^ (2 * c.β - c.σ - 1) := by
      have : 0 ≤ 1 / ξ ^ (2 * c.β - c.σ - 1) := one_div_nonneg.2 (Real.rpow_nonneg hξ0.le _)
      linarith
    have hc1 : 0 ≤ c.N2Bar * δ / c.L2m / (c.β - 1) :=
      div_nonneg (div_nonneg (mul_nonneg c.N2Bar_nonneg hδ) c.L2m_pos.le) (by linarith [c.two_lt_β])
    have hc2 : 0 ≤ c.L2Bar * δ * c.N2M / c.L2m ^ 2 / (2 * c.β - c.σ - 1) :=
      div_nonneg (div_nonneg (mul_nonneg (mul_nonneg c.L2Bar_nonneg hδ) c.N2M_pos.le)
        (sq_nonneg _)) (by linarith [c.σ_add_two_lt_β, c.β_pos])
    have hL2m : c.L2m ≠ 0 := c.L2m_pos.ne'
    have hbm1 : c.β - 1 ≠ 0 := by linarith [c.two_lt_β]
    have h2bs : 2 * c.β - c.σ - 1 ≠ 0 := by linarith [c.σ_add_two_lt_β, c.β_pos]
    have ha1 : α₀ ^ (c.β - 1) ≠ 0 := (Real.rpow_pos_of_pos hα₀ _).ne'
    have ha2 : α₀ ^ (2 * c.β - c.σ - 1) ≠ 0 := (Real.rpow_pos_of_pos hα₀ _).ne'
    calc
      c.N2Bar * δ / c.L2m * ((1 / α₀ ^ (c.β - 1) - 1 / ξ ^ (c.β - 1)) / (c.β - 1)) +
          c.L2Bar * δ * c.N2M / c.L2m ^ 2 *
            ((1 / α₀ ^ (2 * c.β - c.σ - 1) - 1 / ξ ^ (2 * c.β - c.σ - 1)) /
              (2 * c.β - c.σ - 1)) =
          (c.N2Bar * δ / c.L2m / (c.β - 1)) * (1 / α₀ ^ (c.β - 1) - 1 / ξ ^ (c.β - 1)) +
            (c.L2Bar * δ * c.N2M / c.L2m ^ 2 / (2 * c.β - c.σ - 1)) *
              (1 / α₀ ^ (2 * c.β - c.σ - 1) - 1 / ξ ^ (2 * c.β - c.σ - 1)) := by
        field_simp [hL2m, hbm1, h2bs]
      _ ≤ (c.N2Bar * δ / c.L2m / (c.β - 1)) * (1 / α₀ ^ (c.β - 1)) +
            (c.L2Bar * δ * c.N2M / c.L2m ^ 2 / (2 * c.β - c.σ - 1)) *
              (1 / α₀ ^ (2 * c.β - c.σ - 1)) := by gcongr
      _ = ((c.N2Bar / (c.L2m * (c.β - 1))) / α₀ ^ (c.β - 1) +
            (c.L2Bar * c.N2M / (c.L2m ^ 2 * (2 * c.β - c.σ - 1))) /
              α₀ ^ (2 * c.β - c.σ - 1)) * δ := by
        field_simp [hL2m, hbm1, h2bs, ha1, ha2]
  calc
    |E2 L₂ N₂ a α₀ ξ f₂ - E2 L₂ N₂ a α₀ ξ g₂| ≤
        α₀ * a * (((c.N2Bar / (c.L2m * (c.β - 1))) / α₀ ^ (c.β - 1) +
          (c.L2Bar * c.N2M / (c.L2m ^ 2 * (2 * c.β - c.σ - 1))) /
            α₀ ^ (2 * c.β - c.σ - 1)) * δ) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (mul_pos hα₀ ha).le)
    _ = E2Bar c a α₀ * δ := by
      have hL2m : c.L2m ≠ 0 := c.L2m_pos.ne'
      have hbm1 : c.β - 1 ≠ 0 := by linarith [c.two_lt_β]
      have h2bs : 2 * c.β - c.σ - 1 ≠ 0 := by linarith [c.σ_add_two_lt_β, c.β_pos]
      have ha1 : α₀ ^ (c.β - 1) ≠ 0 := (Real.rpow_pos_of_pos hα₀ _).ne'
      have ha2 : α₀ ^ (2 * c.β - c.σ - 1) ≠ 0 := (Real.rpow_pos_of_pos hα₀ _).ne'
      rw [E2Bar_def]
      field_simp [hL2m, hbm1, h2bs, ha1, ha2]

/-- **Lemma 2 (`e51`)** for `f₂, f₂' ∈ targetSubset α₀`. -/
theorem E2_lip (ha : 0 < a) (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) {f₂ f₂' : Cb α₀}
    (hf₂ : f₂ ∈ targetSubset α₀) (hf₂' : f₂' ∈ targetSubset α₀) {ξ : ℝ} (hξ : α₀ ≤ ξ) :
    |E2 L₂ N₂ a α₀ ξ (Set.IciExtend f₂) - E2 L₂ N₂ a α₀ ξ (Set.IciExtend f₂')| ≤
      E2Bar c a α₀ * dist f₂ f₂' :=
  E2_lip_of_raw ha hα₀ _ _ (hb.L2_cont f₂ hf₂) (hb.N2_cont f₂ hf₂)
    (hb.L2_cont f₂' hf₂') (hb.N2_cont f₂' hf₂') (hb.L2_bounds f₂ hf₂) (hb.N2_bounds f₂ hf₂)
    (hb.L2_bounds f₂' hf₂') (hb.N2_bounds f₂' hf₂') dist_nonneg
    (hb.L2_lip f₂ hf₂ f₂' hf₂') (hb.N2_lip f₂ hf₂ f₂' hf₂') hξ

/-- **Lemma 2 (`e52`)**: `|F₂(α₀, ξ, f₂) - F₂(α₀, ξ, f₂^*)| ≤ F̄₂(α₀) δ` for `ξ ≥ α₀`. -/
theorem F2_lip_of_raw (ha : 0 < a) (hα₀ : 0 < α₀) (f₂ g₂ : ℝ → ℝ)
    (hLf : ContinuousOn (L₂ f₂) (Set.Ici α₀)) (hNf : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hLg : ContinuousOn (L₂ g₂) (Set.Ici α₀)) (hNg : ContinuousOn (N₂ g₂) (Set.Ici α₀))
    (hLfb : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hNfb : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ)
    (hLgb : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ g₂ s ∧ L₂ g₂ s ≤ c.L2M * s ^ c.β)
    (hNgb : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ g₂ s ∧ N₂ g₂ s ≤ c.N2M * s ^ c.σ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hLlip : ∀ s ∈ Set.Ici α₀, |L₂ f₂ s - L₂ g₂ s| ≤ c.L2Bar * δ)
    (hNlip : ∀ s ∈ Set.Ici α₀, |N₂ f₂ s - N₂ g₂ s| ≤ c.N2Bar * δ)
    {ξ : ℝ} (hξ : α₀ ≤ ξ) :
    |F2 L₂ N₂ a α₀ ξ f₂ - F2 L₂ N₂ a α₀ ξ g₂| ≤ F2Bar c a α₀ * δ := by
  have hintf := intervalIntegrable_F2_integrand ha hα₀ f₂ hLf hNf hLfb hNfb hξ
  have hintg := intervalIntegrable_F2_integrand ha hα₀ g₂ hLg hNg hLgb hNgb hξ
  have hint_diff : IntervalIntegrable (fun s =>
      |E2 L₂ N₂ a α₀ s f₂ / (s * L₂ f₂ s) - E2 L₂ N₂ a α₀ s g₂ / (s * L₂ g₂ s)|) volume α₀ ξ :=
    (hintf.sub hintg).abs
  have hr1 : -(c.β + 1) < -1 := by linarith [c.two_lt_β]
  have hr2 : -(2 * c.β + 1) < -1 := by linarith [c.two_lt_β]
  set m1 := E2Bar c a α₀ * δ / c.L2m
  set m2 := c.L2Bar * δ / c.L2m ^ 2
  have hE2Bar_nn : 0 ≤ E2Bar c a α₀ := E2Bar_nonneg ha.le hα₀.le
  have hmaj : IntervalIntegrable (fun s =>
      m1 * s ^ (-(c.β + 1)) + m2 * s ^ (-(2 * c.β + 1))) volume α₀ ξ :=
    ((intervalIntegrable_pos_rpow hα₀ hξ).const_mul _).add
      ((intervalIntegrable_pos_rpow hα₀ hξ).const_mul _)
  have h1 : |F2 L₂ N₂ a α₀ ξ f₂ - F2 L₂ N₂ a α₀ ξ g₂| ≤
      ∫ s in α₀..ξ, |E2 L₂ N₂ a α₀ s f₂ / (s * L₂ f₂ s) -
        E2 L₂ N₂ a α₀ s g₂ / (s * L₂ g₂ s)| := by
    rw [F2_def, F2_def, ← intervalIntegral.integral_sub hintf hintg]
    exact intervalIntegral.abs_integral_le_integral_abs hξ
  have h2 : ∫ s in α₀..ξ, |E2 L₂ N₂ a α₀ s f₂ / (s * L₂ f₂ s) -
        E2 L₂ N₂ a α₀ s g₂ / (s * L₂ g₂ s)| ≤
      ∫ s in α₀..ξ, m1 * s ^ (-(c.β + 1)) + m2 * s ^ (-(2 * c.β + 1)) := by
    refine intervalIntegral.integral_mono_on hξ hint_diff hmaj fun s hs => ?_
    have hs0 := hα₀.trans_le hs.1
    have hLfpos := lt_of_lt_of_le (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)) (hLfb s hs.1).1
    have hLgpos := lt_of_lt_of_le (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)) (hLgb s hs.1).1
    have hE2g_le : E2 L₂ N₂ a α₀ s g₂ ≤ 1 := by
      refine (E2_bounds_of_raw ha hα₀ g₂ hLg hNg hLgb hNgb hs.1).2.trans
        (Real.exp_le_one_iff.2 ?_)
      have hsub : 0 ≤ 1 / α₀ ^ (c.β - c.σ - 1) - 1 / s ^ (c.β - c.σ - 1) := by
        have := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hα₀ (c.β - c.σ - 1))
          (Real.rpow_le_rpow hα₀.le hs.1 (by linarith [c.σ_add_two_lt_β]))
        linarith
      have hcoef : 0 ≤ α₀ * a / (c.β - c.σ - 1) * (c.N2m / c.L2M) :=
        mul_nonneg (div_nonneg (mul_nonneg hα₀.le ha.le) (by linarith [c.σ_add_two_lt_β]))
          (div_nonneg c.N2m_pos.le c.L2M_pos.le)
      linarith [mul_nonneg hcoef hsub]
    have hE2_lip := E2_lip_of_raw ha hα₀ f₂ g₂ hLf hNf hLg hNg hLfb hNfb hLgb hNgb hδ
      hLlip hNlip hs.1
    have hdiff : E2 L₂ N₂ a α₀ s f₂ / (s * L₂ f₂ s) - E2 L₂ N₂ a α₀ s g₂ / (s * L₂ g₂ s) =
        (E2 L₂ N₂ a α₀ s f₂ - E2 L₂ N₂ a α₀ s g₂) / (s * L₂ f₂ s) +
          E2 L₂ N₂ a α₀ s g₂ * (L₂ g₂ s - L₂ f₂ s) / (s * L₂ f₂ s * L₂ g₂ s) := by
      field_simp [hs0.ne', hLfpos.ne', hLgpos.ne']
      ring
    rw [hdiff]
    have ht1 : |E2 L₂ N₂ a α₀ s f₂ - E2 L₂ N₂ a α₀ s g₂| / (s * L₂ f₂ s) ≤
        m1 * s ^ (-(c.β + 1)) := by
      calc
        |E2 L₂ N₂ a α₀ s f₂ - E2 L₂ N₂ a α₀ s g₂| / (s * L₂ f₂ s) ≤
            (E2Bar c a α₀ * δ) / (s * (c.L2m * s ^ c.β)) :=
          div_le_div₀ (mul_nonneg hE2Bar_nn hδ) hE2_lip
            (mul_pos hs0 (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)))
            (mul_le_mul_of_nonneg_left (hLfb s hs.1).1 hs0.le)
        _ = m1 * s ^ (-(c.β + 1)) := by
          rw [Real.rpow_neg hs0.le, Real.rpow_add hs0, Real.rpow_one]
          have hsne : s ≠ 0 := hs0.ne'
          have hbet : s ^ c.β ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
          dsimp only [m1]
          field_simp [hsne, hbet]
    have ht2 : |E2 L₂ N₂ a α₀ s g₂ * (L₂ g₂ s - L₂ f₂ s) / (s * L₂ f₂ s * L₂ g₂ s)| ≤
        m2 * s ^ (-(2 * c.β + 1)) := by
      rw [abs_div, abs_mul, abs_of_pos (E2_pos _ _ _ _ _ _),
        abs_sub_comm (L₂ g₂ s), abs_of_pos (mul_pos (mul_pos hs0 hLfpos) hLgpos)]
      calc
        E2 L₂ N₂ a α₀ s g₂ * |L₂ f₂ s - L₂ g₂ s| / (s * L₂ f₂ s * L₂ g₂ s) ≤
            1 * (c.L2Bar * δ) / (s * (c.L2m * s ^ c.β) * (c.L2m * s ^ c.β)) :=
          div_le_div₀ (mul_nonneg zero_le_one (mul_nonneg c.L2Bar_nonneg hδ))
            (mul_le_mul hE2g_le (hLlip s hs.1) (abs_nonneg _) zero_le_one)
            (mul_pos (mul_pos hs0 (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)))
              (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)))
            (mul_le_mul (mul_le_mul_of_nonneg_left (hLfb s hs.1).1 hs0.le) (hLgb s hs.1).1
              (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)).le (mul_pos hs0 hLfpos).le)
        _ = m2 * s ^ (-(2 * c.β + 1)) := by
          rw [Real.rpow_neg hs0.le, Real.rpow_add hs0, Real.rpow_one,
            show 2 * c.β = c.β + c.β by ring, Real.rpow_add hs0]
          have hsne : s ≠ 0 := hs0.ne'
          have hbet : s ^ c.β ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
          dsimp only [m2]
          field_simp [hsne, hbet]
    calc
      |(E2 L₂ N₂ a α₀ s f₂ - E2 L₂ N₂ a α₀ s g₂) / (s * L₂ f₂ s) +
          E2 L₂ N₂ a α₀ s g₂ * (L₂ g₂ s - L₂ f₂ s) / (s * L₂ f₂ s * L₂ g₂ s)| ≤
          |(E2 L₂ N₂ a α₀ s f₂ - E2 L₂ N₂ a α₀ s g₂) / (s * L₂ f₂ s)| +
            |E2 L₂ N₂ a α₀ s g₂ * (L₂ g₂ s - L₂ f₂ s) / (s * L₂ f₂ s * L₂ g₂ s)| := abs_add_le _ _
      _ = |E2 L₂ N₂ a α₀ s f₂ - E2 L₂ N₂ a α₀ s g₂| / (s * L₂ f₂ s) +
            |E2 L₂ N₂ a α₀ s g₂ * (L₂ g₂ s - L₂ f₂ s) / (s * L₂ f₂ s * L₂ g₂ s)| := by
          rw [abs_div, abs_of_pos (mul_pos hs0 hLfpos)]
      _ ≤ m1 * s ^ (-(c.β + 1)) + m2 * s ^ (-(2 * c.β + 1)) := add_le_add ht1 ht2
  have hneg1 : -(-(c.β + 1) + 1) = c.β := by ring
  have hneg2 : -(-(2 * c.β + 1) + 1) = 2 * c.β := by ring
  have h3 : ∫ s in α₀..ξ, m1 * s ^ (-(c.β + 1)) + m2 * s ^ (-(2 * c.β + 1)) =
      m1 * ((1 / α₀ ^ c.β - 1 / ξ ^ c.β) / c.β) +
        m2 * ((1 / α₀ ^ (2 * c.β) - 1 / ξ ^ (2 * c.β)) / (2 * c.β)) := by
    rw [intervalIntegral.integral_add ((intervalIntegrable_pos_rpow hα₀ hξ).const_mul _)
        ((intervalIntegrable_pos_rpow hα₀ hξ).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pos_rpow_of_lt hα₀ hξ hr1, integral_pos_rpow_of_lt hα₀ hξ hr2, hneg1, hneg2]
  have h4 : m1 * ((1 / α₀ ^ c.β - 1 / ξ ^ c.β) / c.β) +
        m2 * ((1 / α₀ ^ (2 * c.β) - 1 / ξ ^ (2 * c.β)) / (2 * c.β)) ≤ F2Bar c a α₀ * δ := by
    have hξ0 : 0 < ξ := hα₀.trans_le hξ
    have hd1 : 1 / α₀ ^ c.β - 1 / ξ ^ c.β ≤ 1 / α₀ ^ c.β := by
      have : 0 ≤ 1 / ξ ^ c.β := one_div_nonneg.2 (Real.rpow_nonneg hξ0.le _)
      linarith
    have hd2 : 1 / α₀ ^ (2 * c.β) - 1 / ξ ^ (2 * c.β) ≤ 1 / α₀ ^ (2 * c.β) := by
      have : 0 ≤ 1 / ξ ^ (2 * c.β) := one_div_nonneg.2 (Real.rpow_nonneg hξ0.le _)
      linarith
    have hm1 : 0 ≤ m1 / c.β :=
      div_nonneg (div_nonneg (mul_nonneg hE2Bar_nn hδ) c.L2m_pos.le) c.β_pos.le
    have hm2 : 0 ≤ m2 / (2 * c.β) :=
      div_nonneg (div_nonneg (mul_nonneg c.L2Bar_nonneg hδ) (sq_nonneg _)) (by linarith [c.β_pos])
    calc
      m1 * ((1 / α₀ ^ c.β - 1 / ξ ^ c.β) / c.β) +
          m2 * ((1 / α₀ ^ (2 * c.β) - 1 / ξ ^ (2 * c.β)) / (2 * c.β)) =
          (m1 / c.β) * (1 / α₀ ^ c.β - 1 / ξ ^ c.β) +
            (m2 / (2 * c.β)) * (1 / α₀ ^ (2 * c.β) - 1 / ξ ^ (2 * c.β)) := by ring
      _ ≤ (m1 / c.β) * (1 / α₀ ^ c.β) + (m2 / (2 * c.β)) * (1 / α₀ ^ (2 * c.β)) := by gcongr
      _ = F2Bar c a α₀ * δ := by
          have hL2m : c.L2m ≠ 0 := c.L2m_pos.ne'
          have hbet : c.β ≠ 0 := c.β_pos.ne'
          have hbm1 : c.β - 1 ≠ 0 := by linarith [c.two_lt_β]
          have h2bs : 2 * c.β - c.σ - 1 ≠ 0 := by linarith [c.σ_add_two_lt_β, c.β_pos]
          have ha1 : α₀ ^ (c.β - 1) ≠ 0 := (Real.rpow_pos_of_pos hα₀ _).ne'
          have ha2 : α₀ ^ (2 * c.β - c.σ - 1) ≠ 0 := (Real.rpow_pos_of_pos hα₀ _).ne'
          have hab : α₀ ^ c.β ≠ 0 := (Real.rpow_pos_of_pos hα₀ _).ne'
          have ha2b : α₀ ^ (2 * c.β) ≠ 0 := (Real.rpow_pos_of_pos hα₀ _).ne'
          dsimp only [m1, m2]
          rw [F2Bar_def, E2Bar_def]
          field_simp [hL2m, hbet, hbm1, h2bs, ha1, ha2, hab, ha2b]
  exact (h1.trans h2).trans (h3 ▸ h4)

/-- **Lemma 2 (`e52`)** for `f₂, f₂' ∈ targetSubset α₀`. -/
theorem F2_lip (ha : 0 < a) (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) {f₂ f₂' : Cb α₀}
    (hf₂ : f₂ ∈ targetSubset α₀) (hf₂' : f₂' ∈ targetSubset α₀) {ξ : ℝ} (hξ : α₀ ≤ ξ) :
    |F2 L₂ N₂ a α₀ ξ (Set.IciExtend f₂) - F2 L₂ N₂ a α₀ ξ (Set.IciExtend f₂')| ≤
      F2Bar c a α₀ * dist f₂ f₂' :=
  F2_lip_of_raw ha hα₀ _ _ (hb.L2_cont f₂ hf₂) (hb.N2_cont f₂ hf₂)
    (hb.L2_cont f₂' hf₂') (hb.N2_cont f₂' hf₂') (hb.L2_bounds f₂ hf₂) (hb.N2_bounds f₂ hf₂)
    (hb.L2_bounds f₂' hf₂') (hb.N2_bounds f₂' hf₂') dist_nonneg
    (hb.L2_lip f₂ hf₂ f₂' hf₂') (hb.N2_lip f₂ hf₂ f₂' hf₂') hξ

/-- Limit of Lemma 2 (`e52`) as `ξ → +∞`: Lipschitz bound on `F₂(α₀, +∞, f₂)`. -/
theorem F2Inf_lip_of_raw (ha : 0 < a) (hα₀ : 0 < α₀) (f₂ g₂ : ℝ → ℝ)
    (hLf : ContinuousOn (L₂ f₂) (Set.Ici α₀)) (hNf : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hLg : ContinuousOn (L₂ g₂) (Set.Ici α₀)) (hNg : ContinuousOn (N₂ g₂) (Set.Ici α₀))
    (hLfb : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hNfb : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ)
    (hLgb : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ g₂ s ∧ L₂ g₂ s ≤ c.L2M * s ^ c.β)
    (hNgb : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ g₂ s ∧ N₂ g₂ s ≤ c.N2M * s ^ c.σ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hLlip : ∀ s ∈ Set.Ici α₀, |L₂ f₂ s - L₂ g₂ s| ≤ c.L2Bar * δ)
    (hNlip : ∀ s ∈ Set.Ici α₀, |N₂ f₂ s - N₂ g₂ s| ≤ c.N2Bar * δ) :
    |F2Inf L₂ N₂ a α₀ f₂ - F2Inf L₂ N₂ a α₀ g₂| ≤ F2Bar c a α₀ * δ := by
  have htf := tendsto_F2_F2Inf ha hα₀ f₂ hLf hNf hLfb hNfb
  have htg := tendsto_F2_F2Inf ha hα₀ g₂ hLg hNg hLgb hNgb
  have hlim : Tendsto (fun ξ => |F2 L₂ N₂ a α₀ ξ f₂ - F2 L₂ N₂ a α₀ ξ g₂|) atTop
      (𝓝 |F2Inf L₂ N₂ a α₀ f₂ - F2Inf L₂ N₂ a α₀ g₂|) := (htf.sub htg).abs
  refine le_of_tendsto hlim ((eventually_ge_atTop α₀).mono fun ξ hξ => ?_)
  exact F2_lip_of_raw ha hα₀ f₂ g₂ hLf hNf hLg hNg hLfb hNfb hLgb hNgb hδ hLlip hNlip hξ

/-- Limit of Lemma 2 (`e52`) as `ξ → +∞` for `f₂, f₂' ∈ targetSubset α₀`. -/
theorem F2Inf_lip (ha : 0 < a) (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) {f₂ f₂' : Cb α₀}
    (hf₂ : f₂ ∈ targetSubset α₀) (hf₂' : f₂' ∈ targetSubset α₀) :
    |F2Inf L₂ N₂ a α₀ (Set.IciExtend f₂) - F2Inf L₂ N₂ a α₀ (Set.IciExtend f₂')| ≤
      F2Bar c a α₀ * dist f₂ f₂' :=
  F2Inf_lip_of_raw ha hα₀ _ _ (hb.L2_cont f₂ hf₂) (hb.N2_cont f₂ hf₂)
    (hb.L2_cont f₂' hf₂') (hb.N2_cont f₂' hf₂') (hb.L2_bounds f₂ hf₂) (hb.N2_bounds f₂ hf₂)
    (hb.L2_bounds f₂' hf₂') (hb.N2_bounds f₂' hf₂') dist_nonneg
    (hb.L2_lip f₂ hf₂ f₂' hf₂') (hb.N2_lip f₂ hf₂ f₂' hf₂')

end Lemma2

end Papers.arxiv_2311_03086

end
