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

public import Papers.arxiv_2311_03086.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousOn

/-!
# Integral Estimates and Lemma 1 Bounds for the Cylindrical Stefan System

Integrability, continuity, asymptotic limit properties for `E1`, `F1`, `E2`, `F2`, and `F2Inf`,
and complete proofs of Lemma 1 (`lem1`) of `BoBrKhNa-ArXiv-6-11-23`.

## Main declarations

* `abs_exp_neg_sub_exp_neg_le`: Exponential Lipschitz bound `|exp(-x) - exp(-y)| ≤ |x - y|`.
* Integrability and continuity: `intervalIntegrable_N1_div_L1`, `continuousOn_E1`,
  `intervalIntegrable_F1_integrand`, `continuousOn_F1`, `integrableOn_N2_div_L2`,
  `intervalIntegrable_N2_div_L2`, `continuousOn_E2`, `integrableOn_F2Inf_integrand`,
  `intervalIntegrable_F2_integrand`, `continuousOn_F2`, `tendsto_F2_F2Inf`.
* Lemma 1 (`e44`–`e47`): `E1_bounds`, `F1_bounds`, `E2_bounds`, `F2_bounds`, `F2Inf_bounds`
  (with `*_of_raw` variants for varying interface intervals), `F2Inf_pos_of_raw`,
  `F2_nonneg_and_le_F2Inf`.

## Source correspondence

Formalizes Section 3.1, Lemma 1 (`\label{lem1}`, equations `e44`–`e47`) of
`BoBrKhNa-ArXiv-6-11-23.tex` (`arXiv:2311.03086v1`).
-/

public section

namespace Papers.arxiv_2311_03086

open Filter MeasureTheory Set

open scoped BoundedContinuousFunction Topology

section Elementary

/-- For `x, y ≥ 0`, `|exp(-x) - exp(-y)| ≤ |x - y|`. -/
theorem abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have hconv : Convex ℝ (Set.Iic (0 : ℝ)) := convex_Iic 0
  have hdiff : ∀ t ∈ Set.Iic (0 : ℝ), DifferentiableAt ℝ Real.exp t := fun _ _ =>
    Real.differentiableAt_exp
  have hnorm : ∀ t ∈ Set.Iic (0 : ℝ), ‖deriv Real.exp t‖ ≤ (1 : ℝ) := by
    intro t ht
    rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos t).le]
    exact Real.exp_le_one_iff.2 ht
  have hmvt := hconv.norm_image_sub_le_of_norm_deriv_le hdiff hnorm
    (show -y ∈ Set.Iic (0 : ℝ) from neg_nonpos.2 hy)
    (show -x ∈ Set.Iic (0 : ℝ) from neg_nonpos.2 hx)
  simp only [Real.norm_eq_abs, one_mul] at hmvt
  rw [show (-x - -y : ℝ) = -(x - y) by ring, abs_neg] at hmvt
  exact hmvt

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

private theorem intervalIntegrable_of_cont_bound_Ioc {α₀ η : ℝ} (hη0 : 0 ≤ η) (hηα : η ≤ α₀)
    {g bnd : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ioc 0 α₀))
    (hbnd_int : IntervalIntegrable bnd volume 0 η)
    (hg_bd : ∀ s ∈ Set.Ioc 0 α₀, ‖g s‖ ≤ bnd s) :
    IntervalIntegrable g volume 0 η := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hη0]
  have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 η)) :=
    (hg_cont.mono (Set.Ioc_subset_Ioc_right hηα)).aestronglyMeasurable measurableSet_Ioc
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hη0).1 hbnd_int).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hg_bd s ⟨hs.1, hs.2.trans hηα⟩

end Elementary

section IntegrabilityAndContinuity

variable {c : GrowthExponents} {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ} {a α₀ : ℝ}

/-- On `(0, α₀]`, `s ↦ N₁ f₁ s / L₁ f₁ s` is integrable on `0..η` for `η ∈ [0, α₀]`. -/
theorem intervalIntegrable_N1_div_L1 (f₁ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀))
    (hNcont : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hL : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hN : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ f₁ s ∧ N₁ f₁ s ≤ c.N1M * s ^ (-c.ν))
    {η : ℝ} (hη0 : 0 ≤ η) (hηα : η ≤ α₀) :
    IntervalIntegrable (fun s => N₁ f₁ s / L₁ f₁ s) volume 0 η := by
  have hcont : ContinuousOn (fun s => N₁ f₁ s / L₁ f₁ s) (Set.Ioc 0 α₀) := by
    refine hNcont.div hLcont fun s hs => ?_
    exact ne_of_gt (lt_of_lt_of_le (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs.1 _)) (hL s hs).1)
  have hbd : ∀ s ∈ Set.Ioc 0 α₀, ‖N₁ f₁ s / L₁ f₁ s‖ ≤ (c.N1M / c.L1m) * s ^ (c.μ - c.ν) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hLpos : 0 < L₁ f₁ s :=
      lt_of_lt_of_le (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)) (hL s hs).1
    have hNnn : 0 ≤ N₁ f₁ s :=
      le_trans (mul_pos c.N1m_pos (Real.rpow_pos_of_pos hs0 _)).le (hN s hs).1
    rw [Real.norm_of_nonneg (div_nonneg hNnn hLpos.le)]
    calc
      N₁ f₁ s / L₁ f₁ s ≤ (c.N1M * s ^ (-c.ν)) / (c.L1m * s ^ (-c.μ)) :=
        div_le_div₀ (mul_nonneg c.N1M_pos.le (Real.rpow_nonneg hs0.le _)) (hN s hs).2
          (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)) (hL s hs).1
      _ = (c.N1M / c.L1m) * s ^ (c.μ - c.ν) := by
        rw [mul_div_mul_comm, ← Real.rpow_sub hs0, neg_sub_neg]
  have hint : IntervalIntegrable (fun s => (c.N1M / c.L1m) * s ^ (c.μ - c.ν)) volume 0 η :=
    (intervalIntegrable_zero_rpow (by linarith [c.ν_lt_μ])).const_mul _
  exact intervalIntegrable_of_cont_bound_Ioc hη0 hηα hcont hint hbd

/-- `η ↦ E1 L₁ N₁ a α₀ η f₁` is continuous on `[0, α₀]`. -/
theorem continuousOn_E1 (hα₀ : 0 < α₀) (f₁ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀))
    (hNcont : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hL : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hN : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ f₁ s ∧ N₁ f₁ s ≤ c.N1M * s ^ (-c.ν)) :
    ContinuousOn (fun η => E1 L₁ N₁ a α₀ η f₁) (Set.Icc 0 α₀) := by
  have hint : IntervalIntegrable (fun s => N₁ f₁ s / L₁ f₁ s) volume 0 α₀ :=
    intervalIntegrable_N1_div_L1 f₁ hLcont hNcont hL hN hα₀.le le_rfl
  have hcont_int : ContinuousOn (fun η => ∫ s in (0 : ℝ)..η, N₁ f₁ s / L₁ f₁ s) (Set.Icc 0 α₀) := by
    rw [← Set.uIcc_of_le hα₀.le]
    exact intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
  simp_rw [E1_def]
  exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hcont_int)

/-- On `(0, α₀]`, `s ↦ E1 L₁ N₁ a α₀ s f₁ / (s * L₁ f₁ s)` is integrable on `0..η`. -/
theorem intervalIntegrable_F1_integrand (ha : 0 < a) (hα₀ : 0 < α₀) (f₁ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀))
    (hNcont : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hL : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hN : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ f₁ s ∧ N₁ f₁ s ≤ c.N1M * s ^ (-c.ν))
    {η : ℝ} (hη0 : 0 ≤ η) (hηα : η ≤ α₀) :
    IntervalIntegrable (fun s => E1 L₁ N₁ a α₀ s f₁ / (s * L₁ f₁ s)) volume 0 η := by
  have hEcont := (continuousOn_E1 (a := a) hα₀ f₁ hLcont hNcont hL hN).mono Set.Ioc_subset_Icc_self
  have hcont : ContinuousOn (fun s => E1 L₁ N₁ a α₀ s f₁ / (s * L₁ f₁ s)) (Set.Ioc 0 α₀) := by
    refine hEcont.div (continuousOn_id.mul hLcont) fun s hs => ?_
    have hLpos := lt_of_lt_of_le (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs.1 _)) (hL s hs).1
    exact mul_ne_zero hs.1.ne' hLpos.ne'
  have hbd : ∀ s ∈ Set.Ioc 0 α₀,
      ‖E1 L₁ N₁ a α₀ s f₁ / (s * L₁ f₁ s)‖ ≤ (1 / c.L1m) * s ^ (c.μ - 1) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hLpos := lt_of_lt_of_le (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)) (hL s hs).1
    have hE1_le : E1 L₁ N₁ a α₀ s f₁ ≤ 1 := by
      rw [E1_def, Real.exp_le_one_iff, neg_mul, neg_mul, neg_nonpos]
      have hint_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..s, N₁ f₁ τ / L₁ f₁ τ := by
        rw [intervalIntegral.integral_of_le hs0.le]
        refine setIntegral_nonneg measurableSet_Ioc fun τ hτ => ?_
        have hτm : τ ∈ Set.Ioc 0 α₀ := ⟨hτ.1, hτ.2.trans hs.2⟩
        exact div_nonneg
          (le_trans (mul_pos c.N1m_pos (Real.rpow_pos_of_pos hτ.1 _)).le (hN τ hτm).1)
          (le_trans (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hτ.1 _)).le (hL τ hτm).1)
      exact mul_nonneg (mul_nonneg hα₀.le ha.le) hint_nonneg
    rw [Real.norm_of_nonneg (div_nonneg (E1_pos _ _ _ _ _ _).le (mul_pos hs0 hLpos).le)]
    calc
      E1 L₁ N₁ a α₀ s f₁ / (s * L₁ f₁ s) ≤ 1 / (s * (c.L1m * s ^ (-c.μ))) :=
        div_le_div₀ zero_le_one hE1_le
          (mul_pos hs0 (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)))
          (mul_le_mul_of_nonneg_left (hL s hs).1 hs0.le)
      _ = (1 / c.L1m) * s ^ (c.μ - 1) := by
        rw [Real.rpow_sub hs0, Real.rpow_one, Real.rpow_neg hs0.le]
        have hsne : s ≠ 0 := hs0.ne'
        have hmu : s ^ c.μ ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
        field_simp [hsne, hmu]
  have hint : IntervalIntegrable (fun s => (1 / c.L1m) * s ^ (c.μ - 1)) volume 0 η :=
    (intervalIntegrable_zero_rpow (by linarith [c.one_lt_μ])).const_mul _
  exact intervalIntegrable_of_cont_bound_Ioc hη0 hηα hcont hint hbd

/-- `η ↦ F1 L₁ N₁ a α₀ η f₁` is continuous on `[0, α₀]`. -/
theorem continuousOn_F1 (ha : 0 < a) (hα₀ : 0 < α₀) (f₁ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀))
    (hNcont : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hL : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hN : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ f₁ s ∧ N₁ f₁ s ≤ c.N1M * s ^ (-c.ν)) :
    ContinuousOn (fun η => F1 L₁ N₁ a α₀ η f₁) (Set.Icc 0 α₀) := by
  have hint := intervalIntegrable_F1_integrand ha hα₀ f₁ hLcont hNcont hL hN hα₀.le le_rfl
  have hcont : ContinuousOn (fun η => ∫ s in (0 : ℝ)..η, E1 L₁ N₁ a α₀ s f₁ / (s * L₁ f₁ s))
      (Set.Icc 0 α₀) := by
    rw [← Set.uIcc_of_le hα₀.le]
    exact intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
  exact hcont.congr fun η _ => by rw [F1_def]

/-- On `[α₀, +∞)`, `s ↦ N₂ f₂ s / L₂ f₂ s` is integrable on `Ioi α₀`. -/
theorem integrableOn_N2_div_L2 (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ) :
    IntegrableOn (fun s => N₂ f₂ s / L₂ f₂ s) (Set.Ioi α₀) := by
  have hcont : ContinuousOn (fun s => N₂ f₂ s / L₂ f₂ s) (Set.Ici α₀) := by
    refine hNcont.div hLcont fun s hs => ?_
    exact ne_of_gt (lt_of_lt_of_le (mul_pos c.L2m_pos (Real.rpow_pos_of_pos (hα₀.trans_le hs) _))
      (hL s hs).1)
  have hmeas : AEStronglyMeasurable (fun s => N₂ f₂ s / L₂ f₂ s) (volume.restrict (Set.Ioi α₀)) :=
    (hcont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hmaj : IntegrableOn (fun s => (c.N2M / c.L2m) * s ^ (c.σ - c.β)) (Set.Ioi α₀) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith [c.σ_add_two_lt_β]) hα₀).const_mul _
  refine hmaj.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := hα₀.trans hs
  have hLpos := lt_of_lt_of_le (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)) (hL s hs.le).1
  have hNnn := le_trans (mul_pos c.N2m_pos (Real.rpow_pos_of_pos hs0 _)).le (hN s hs.le).1
  rw [Real.norm_of_nonneg (div_nonneg hNnn hLpos.le)]
  calc
    N₂ f₂ s / L₂ f₂ s ≤ (c.N2M * s ^ c.σ) / (c.L2m * s ^ c.β) :=
      div_le_div₀ (mul_nonneg c.N2M_pos.le (Real.rpow_nonneg hs0.le _)) (hN s hs.le).2
        (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)) (hL s hs.le).1
    _ = (c.N2M / c.L2m) * s ^ (c.σ - c.β) := by
      rw [mul_div_mul_comm, ← Real.rpow_sub hs0]

theorem intervalIntegrable_N2_div_L2 (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ)
    {ξ : ℝ} (hξ : α₀ ≤ ξ) :
    IntervalIntegrable (fun s => N₂ f₂ s / L₂ f₂ s) volume α₀ ξ :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hξ).2
    ((integrableOn_N2_div_L2 hα₀ f₂ hLcont hNcont hL hN).mono_set Set.Ioc_subset_Ioi_self)

/-- `ξ ↦ E2 L₂ N₂ a α₀ ξ f₂` is continuous on `[α₀, +∞)`. -/
theorem continuousOn_E2 (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ) :
    ContinuousOn (fun ξ => E2 L₂ N₂ a α₀ ξ f₂) (Set.Ici α₀) := by
  have hcont_int : ContinuousOn (fun ξ => ∫ s in α₀..ξ, N₂ f₂ s / L₂ f₂ s) (Set.Ici α₀) := by
    intro x hx
    have hmem : Set.Icc α₀ (x + 1) ∈ 𝓝[Set.Ici α₀] x :=
      mem_of_superset (inter_mem_nhdsWithin (Set.Ici α₀) (Iio_mem_nhds (lt_add_one x)))
        fun _ hy => ⟨hy.1, hy.2.le⟩
    have hint : IntervalIntegrable (fun s => N₂ f₂ s / L₂ f₂ s) volume α₀ (x + 1) :=
      intervalIntegrable_N2_div_L2 hα₀ f₂ hLcont hNcont hL hN (by linarith [hx.out])
    have hcontIcc : ContinuousOn (fun ξ => ∫ s in α₀..ξ, N₂ f₂ s / L₂ f₂ s)
        (Set.Icc α₀ (x + 1)) := by
      rw [← Set.uIcc_of_le (show α₀ ≤ x + 1 by linarith [hx.out])]
      exact intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
    exact (hcontIcc x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin hmem
  simp_rw [E2_def]
  exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hcont_int)

/-- On `(α₀, +∞)`, `s ↦ E2 L₂ N₂ a α₀ s f₂ / (s * L₂ f₂ s)` is integrable on `Ioi α₀`. -/
theorem integrableOn_F2Inf_integrand (ha : 0 < a) (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ) :
    IntegrableOn (fun s => E2 L₂ N₂ a α₀ s f₂ / (s * L₂ f₂ s)) (Set.Ioi α₀) := by
  have hEcont := (continuousOn_E2 (a := a) hα₀ f₂ hLcont hNcont hL hN).mono Set.Ioi_subset_Ici_self
  have hcont : ContinuousOn (fun s => E2 L₂ N₂ a α₀ s f₂ / (s * L₂ f₂ s)) (Set.Ioi α₀) := by
    refine hEcont.div (continuousOn_id.mul (hLcont.mono Set.Ioi_subset_Ici_self)) fun s hs => ?_
    have hs0 := hα₀.trans hs
    have hLpos := lt_of_lt_of_le (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)) (hL s hs.le).1
    exact mul_ne_zero hs0.ne' hLpos.ne'
  have hmeas := hcont.aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have hmaj : IntegrableOn (fun s => (1 / c.L2m) * s ^ (-(c.β + 1))) (Set.Ioi α₀) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith [c.two_lt_β]) hα₀).const_mul _
  refine hmaj.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := hα₀.trans hs
  have hLpos := lt_of_lt_of_le (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)) (hL s hs.le).1
  have hE2_le : E2 L₂ N₂ a α₀ s f₂ ≤ 1 := by
    rw [E2_def, Real.exp_le_one_iff, neg_mul, neg_mul, neg_nonpos]
    have hint_nn : 0 ≤ ∫ τ in α₀..s, N₂ f₂ τ / L₂ f₂ τ := by
      refine intervalIntegral.integral_nonneg hs.le fun τ hτ => ?_
      have hτ0 := hα₀.trans_le hτ.1
      exact div_nonneg (le_trans (mul_pos c.N2m_pos (Real.rpow_pos_of_pos hτ0 _)).le
          (hN τ hτ.1).1)
        (le_trans (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hτ0 _)).le (hL τ hτ.1).1)
    exact mul_nonneg (mul_nonneg hα₀.le ha.le) hint_nn
  rw [Real.norm_of_nonneg (div_nonneg (E2_pos _ _ _ _ _ _).le (mul_pos hs0 hLpos).le)]
  calc
    E2 L₂ N₂ a α₀ s f₂ / (s * L₂ f₂ s) ≤ 1 / (s * (c.L2m * s ^ c.β)) :=
      div_le_div₀ zero_le_one hE2_le
        (mul_pos hs0 (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)))
        (mul_le_mul_of_nonneg_left (hL s hs.le).1 hs0.le)
    _ = (1 / c.L2m) * s ^ (-(c.β + 1)) := by
      rw [Real.rpow_neg hs0.le, Real.rpow_add hs0, Real.rpow_one]
      have hsne : s ≠ 0 := hs0.ne'
      have hbet : s ^ c.β ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
      field_simp [hsne, hbet]

theorem intervalIntegrable_F2_integrand (ha : 0 < a) (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ)
    {ξ : ℝ} (hξ : α₀ ≤ ξ) :
    IntervalIntegrable (fun s => E2 L₂ N₂ a α₀ s f₂ / (s * L₂ f₂ s)) volume α₀ ξ :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hξ).2
    ((integrableOn_F2Inf_integrand ha hα₀ f₂ hLcont hNcont hL hN).mono_set
      Set.Ioc_subset_Ioi_self)

/-- `ξ ↦ F2 L₂ N₂ a α₀ ξ f₂` is continuous on `[α₀, +∞)`. -/
theorem continuousOn_F2 (ha : 0 < a) (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ) :
    ContinuousOn (fun ξ => F2 L₂ N₂ a α₀ ξ f₂) (Set.Ici α₀) := by
  intro x hx
  have hmem : Set.Icc α₀ (x + 1) ∈ 𝓝[Set.Ici α₀] x :=
    mem_of_superset (inter_mem_nhdsWithin (Set.Ici α₀) (Iio_mem_nhds (lt_add_one x)))
      fun _ hy => ⟨hy.1, hy.2.le⟩
  have hint := intervalIntegrable_F2_integrand ha hα₀ f₂ hLcont hNcont hL hN
    (show α₀ ≤ x + 1 by linarith [hx.out])
  have hcontIcc : ContinuousOn (fun ξ => F2 L₂ N₂ a α₀ ξ f₂) (Set.Icc α₀ (x + 1)) := by
    have hp : ContinuousOn (fun ξ => ∫ s in α₀..ξ, E2 L₂ N₂ a α₀ s f₂ / (s * L₂ f₂ s))
        (Set.Icc α₀ (x + 1)) := by
      rw [← Set.uIcc_of_le (show α₀ ≤ x + 1 by linarith [hx.out])]
      exact intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
    exact hp.congr fun ξ _ => by rw [F2_def]
  exact (hcontIcc x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- As `ξ → +∞`, `F2 L₂ N₂ a α₀ ξ f₂ → F2Inf L₂ N₂ a α₀ f₂`. -/
theorem tendsto_F2_F2Inf (ha : 0 < a) (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ) :
    Tendsto (fun ξ => F2 L₂ N₂ a α₀ ξ f₂) atTop (𝓝 (F2Inf L₂ N₂ a α₀ f₂)) := by
  simp_rw [F2_def, F2Inf_def]
  exact intervalIntegral_tendsto_integral_Ioi α₀
    (integrableOn_F2Inf_integrand ha hα₀ f₂ hLcont hNcont hL hN) tendsto_id

end IntegrabilityAndContinuity

section Lemma1

variable {c : GrowthExponents} {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ} {a α₀ : ℝ}

/-- **Lemma 1 (`e44`)**: upper and lower exponential bounds on `E₁(0, η, f₁)` for `0 ≤ η ≤ α₀`. -/
theorem E1_bounds_of_raw (ha : 0 < a) (hα₀ : 0 < α₀) (f₁ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀))
    (hNcont : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hL : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hN : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ f₁ s ∧ N₁ f₁ s ≤ c.N1M * s ^ (-c.ν))
    {η : ℝ} (hη0 : 0 ≤ η) (hηα : η ≤ α₀) :
    Real.exp (-(α₀ * a * c.N1M / c.L1m * (η ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1)))) ≤
        E1 L₁ N₁ a α₀ η f₁ ∧
      E1 L₁ N₁ a α₀ η f₁ ≤
        Real.exp (-(α₀ * a * c.N1m / c.L1M * (η ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1)))) := by
  have hint := intervalIntegrable_N1_div_L1 f₁ hLcont hNcont hL hN hη0 hηα
  have hr : -1 < c.μ - c.ν := by linarith [c.ν_lt_μ]
  have hint_lo : IntervalIntegrable (fun s => (c.N1m / c.L1M) * s ^ (c.μ - c.ν)) volume 0 η :=
    (intervalIntegrable_zero_rpow hr).const_mul _
  have hint_hi : IntervalIntegrable (fun s => (c.N1M / c.L1m) * s ^ (c.μ - c.ν)) volume 0 η :=
    (intervalIntegrable_zero_rpow hr).const_mul _
  have hlo : (c.N1m / c.L1M) * (η ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1)) ≤
      ∫ s in (0 : ℝ)..η, N₁ f₁ s / L₁ f₁ s := by
    rw [← integral_zero_rpow hr, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hη0 hint_lo hint fun s hs => ?_
    have hs0 := hs.1
    have hsm : s ∈ Set.Ioc 0 α₀ := ⟨hs.1, hs.2.le.trans hηα⟩
    have hLpos : 0 < L₁ f₁ s :=
      lt_of_lt_of_le (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)) (hL s hsm).1
    have hNnn : 0 ≤ N₁ f₁ s :=
      le_trans (mul_pos c.N1m_pos (Real.rpow_pos_of_pos hs0 _)).le (hN s hsm).1
    calc
      c.N1m / c.L1M * s ^ (c.μ - c.ν) = (c.N1m * s ^ (-c.ν)) / (c.L1M * s ^ (-c.μ)) := by
        rw [mul_div_mul_comm, ← Real.rpow_sub hs0, neg_sub_neg]
      _ ≤ N₁ f₁ s / L₁ f₁ s := div_le_div₀ hNnn (hN s hsm).1 hLpos (hL s hsm).2
  have hhi : ∫ s in (0 : ℝ)..η, N₁ f₁ s / L₁ f₁ s ≤
      (c.N1M / c.L1m) * (η ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1)) := by
    rw [← integral_zero_rpow hr, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hη0 hint hint_hi fun s hs => ?_
    have hs0 := hs.1
    have hsm : s ∈ Set.Ioc 0 α₀ := ⟨hs.1, hs.2.le.trans hηα⟩
    calc
      N₁ f₁ s / L₁ f₁ s ≤ (c.N1M * s ^ (-c.ν)) / (c.L1m * s ^ (-c.μ)) :=
        div_le_div₀ (mul_nonneg c.N1M_pos.le (Real.rpow_nonneg hs0.le _)) (hN s hsm).2
          (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)) (hL s hsm).1
      _ = c.N1M / c.L1m * s ^ (c.μ - c.ν) := by
        rw [mul_div_mul_comm, ← Real.rpow_sub hs0, neg_sub_neg]
  rw [E1_def]
  constructor <;> apply Real.exp_le_exp.2
  · rw [neg_mul, neg_mul, neg_le_neg_iff]
    calc
      α₀ * a * ∫ s in (0 : ℝ)..η, N₁ f₁ s / L₁ f₁ s ≤
          α₀ * a * ((c.N1M / c.L1m) * (η ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1))) :=
        mul_le_mul_of_nonneg_left hhi (mul_pos hα₀ ha).le
      _ = α₀ * a * c.N1M / c.L1m * (η ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1)) := by ring
  · rw [neg_mul, neg_mul, neg_le_neg_iff]
    calc
      α₀ * a * c.N1m / c.L1M * (η ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1)) =
          α₀ * a * ((c.N1m / c.L1M) * (η ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1))) := by ring
      _ ≤ α₀ * a * ∫ s in (0 : ℝ)..η, N₁ f₁ s / L₁ f₁ s :=
        mul_le_mul_of_nonneg_left hlo (mul_pos hα₀ ha).le

/-- **Lemma 1 (`e44`)** for `f₁ : C0 α₀`. -/
theorem E1_bounds (ha : 0 < a) (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) (f₁ : C0 α₀)
    {η : ℝ} (hη0 : 0 ≤ η) (hηα : η ≤ α₀) :
    Real.exp (-(α₀ * a * c.N1M / c.L1m * (η ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1)))) ≤
        E1 L₁ N₁ a α₀ η (Set.IccExtend hα₀.le f₁) ∧
      E1 L₁ N₁ a α₀ η (Set.IccExtend hα₀.le f₁) ≤
        Real.exp (-(α₀ * a * c.N1m / c.L1M * (η ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1)))) :=
  E1_bounds_of_raw ha hα₀ _ (hb.L1_cont f₁) (hb.N1_cont f₁) (hb.L1_bounds f₁)
    (hb.N1_bounds f₁) hη0 hηα

/-- **Lemma 1 (`e46`)**: lower and upper bounds on `F₁(0, η, f₁)` for `0 ≤ η ≤ α₀`. -/
theorem F1_bounds_of_raw (ha : 0 < a) (hα₀ : 0 < α₀) (f₁ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀))
    (hNcont : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hL : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hN : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ f₁ s ∧ N₁ f₁ s ≤ c.N1M * s ^ (-c.ν))
    {η : ℝ} (hη0 : 0 ≤ η) (hηα : η ≤ α₀) :
    Real.exp (-(α₀ * a * c.N1M / c.L1m * (η ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1)))) *
          η ^ c.μ / (c.L1M * c.μ) ≤ F1 L₁ N₁ a α₀ η f₁ ∧
      F1 L₁ N₁ a α₀ η f₁ ≤ η ^ c.μ / (c.L1m * c.μ) := by
  have hint := intervalIntegrable_F1_integrand ha hα₀ f₁ hLcont hNcont hL hN hη0 hηα
  have hr : -1 < c.μ - 1 := by linarith [c.one_lt_μ]
  have hE1_bd := fun (s : ℝ) hs0 hsα =>
    E1_bounds_of_raw ha hα₀ f₁ hLcont hNcont hL hN (η := s) hs0 hsα
  set C0_exp := Real.exp (-(α₀ * a * c.N1M / c.L1m * (η ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1))))
  have hint_lo : IntervalIntegrable (fun s => (C0_exp / c.L1M) * s ^ (c.μ - 1)) volume 0 η :=
    (intervalIntegrable_zero_rpow hr).const_mul _
  have hint_hi : IntervalIntegrable (fun s => (1 / c.L1m) * s ^ (c.μ - 1)) volume 0 η :=
    (intervalIntegrable_zero_rpow hr).const_mul _
  have hlo : (C0_exp / c.L1M) * (η ^ c.μ / c.μ) ≤ F1 L₁ N₁ a α₀ η f₁ := by
    rw [← show c.μ - 1 + 1 = c.μ by ring, ← integral_zero_rpow hr,
      ← intervalIntegral.integral_const_mul, F1_def]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hη0 hint_lo hint fun s hs => ?_
    have hs0 := hs.1
    have hsm : s ∈ Set.Ioc 0 α₀ := ⟨hs.1, hs.2.le.trans hηα⟩
    have hpow_le : s ^ (c.μ - c.ν + 1) ≤ η ^ (c.μ - c.ν + 1) :=
      Real.rpow_le_rpow hs0.le hs.2.le (by linarith [c.ν_lt_μ])
    have hC0_le : C0_exp ≤ E1 L₁ N₁ a α₀ s f₁ := by
      refine le_trans (Real.exp_le_exp.2 ?_) (hE1_bd s hs0.le hsm.2).1
      have hcoef : 0 ≤ α₀ * a * c.N1M / c.L1m :=
        div_nonneg (mul_nonneg (mul_nonneg hα₀.le ha.le) c.N1M_pos.le) c.L1m_pos.le
      have hdiv : s ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1) ≤
          η ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1) :=
        div_le_div_of_nonneg_right hpow_le (by linarith [c.ν_lt_μ])
      nlinarith
    have hLpos := lt_of_lt_of_le (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)) (hL s hsm).1
    calc
      C0_exp / c.L1M * s ^ (c.μ - 1) = C0_exp / (s * (c.L1M * s ^ (-c.μ))) := by
        rw [Real.rpow_sub hs0, Real.rpow_one, Real.rpow_neg hs0.le]
        have hsne : s ≠ 0 := hs0.ne'
        have hmu : s ^ c.μ ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
        field_simp [hsne, hmu]
      _ ≤ E1 L₁ N₁ a α₀ s f₁ / (s * L₁ f₁ s) :=
        div_le_div₀ (E1_pos _ _ _ _ _ _).le hC0_le (mul_pos hs0 hLpos)
          (mul_le_mul_of_nonneg_left (hL s hsm).2 hs0.le)
  have hhi : F1 L₁ N₁ a α₀ η f₁ ≤ (1 / c.L1m) * (η ^ c.μ / c.μ) := by
    rw [← show c.μ - 1 + 1 = c.μ by ring, ← integral_zero_rpow hr,
      ← intervalIntegral.integral_const_mul, F1_def]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hη0 hint hint_hi fun s hs => ?_
    have hs0 := hs.1
    have hsm : s ∈ Set.Ioc 0 α₀ := ⟨hs.1, hs.2.le.trans hηα⟩
    have hE1_le : E1 L₁ N₁ a α₀ s f₁ ≤ 1 := by
      refine (hE1_bd s hs0.le hsm.2).2.trans (Real.exp_le_one_iff.2 ?_)
      have : 0 ≤ α₀ * a * c.N1m / c.L1M * (s ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1)) :=
        mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hα₀.le ha.le) c.N1m_pos.le) c.L1M_pos.le)
          (div_nonneg (Real.rpow_nonneg hs0.le _) (by linarith [c.ν_lt_μ]))
      linarith
    calc
      E1 L₁ N₁ a α₀ s f₁ / (s * L₁ f₁ s) ≤ 1 / (s * (c.L1m * s ^ (-c.μ))) :=
        div_le_div₀ zero_le_one hE1_le
          (mul_pos hs0 (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs0 _)))
          (mul_le_mul_of_nonneg_left (hL s hsm).1 hs0.le)
      _ = 1 / c.L1m * s ^ (c.μ - 1) := by
        rw [Real.rpow_sub hs0, Real.rpow_one, Real.rpow_neg hs0.le]
        have hsne : s ≠ 0 := hs0.ne'
        have hmu : s ^ c.μ ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
        field_simp [hsne, hmu]
  refine ⟨?_, ?_⟩
  · calc
      C0_exp * η ^ c.μ / (c.L1M * c.μ) = (C0_exp / c.L1M) * (η ^ c.μ / c.μ) := by ring
      _ ≤ F1 L₁ N₁ a α₀ η f₁ := hlo
  · calc
      F1 L₁ N₁ a α₀ η f₁ ≤ (1 / c.L1m) * (η ^ c.μ / c.μ) := hhi
      _ = η ^ c.μ / (c.L1m * c.μ) := by ring

/-- **Lemma 1 (`e46`)** for `f₁ : C0 α₀`. -/
theorem F1_bounds (ha : 0 < a) (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) (f₁ : C0 α₀)
    {η : ℝ} (hη0 : 0 ≤ η) (hηα : η ≤ α₀) :
    Real.exp (-(α₀ * a * c.N1M / c.L1m * (η ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1)))) *
          η ^ c.μ / (c.L1M * c.μ) ≤ F1 L₁ N₁ a α₀ η (Set.IccExtend hα₀.le f₁) ∧
      F1 L₁ N₁ a α₀ η (Set.IccExtend hα₀.le f₁) ≤ η ^ c.μ / (c.L1m * c.μ) :=
  F1_bounds_of_raw ha hα₀ _ (hb.L1_cont f₁) (hb.N1_cont f₁) (hb.L1_bounds f₁)
    (hb.N1_bounds f₁) hη0 hηα

/-- **Lemma 1 (`e45`, `e45-1`)**: lower and upper bounds on `E₂(α₀, ξ, f₂)` for `ξ ≥ α₀`. -/
theorem E2_bounds_of_raw (ha : 0 < a) (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ)
    {ξ : ℝ} (hξ : α₀ ≤ ξ) :
    Real.exp (-(α₀ * a / (c.β - c.σ - 1) * (c.N2M / c.L2m) *
          (1 / α₀ ^ (c.β - c.σ - 1) - 1 / ξ ^ (c.β - c.σ - 1)))) ≤
        E2 L₂ N₂ a α₀ ξ f₂ ∧
      E2 L₂ N₂ a α₀ ξ f₂ ≤
        Real.exp (-(α₀ * a / (c.β - c.σ - 1) * (c.N2m / c.L2M) *
          (1 / α₀ ^ (c.β - c.σ - 1) - 1 / ξ ^ (c.β - c.σ - 1)))) := by
  have hint := intervalIntegrable_N2_div_L2 hα₀ f₂ hLcont hNcont hL hN hξ
  have hr : c.σ - c.β < -1 := by linarith [c.σ_add_two_lt_β]
  have hneg : -(c.σ - c.β + 1) = c.β - c.σ - 1 := by ring
  have hint_lo : IntervalIntegrable (fun s => (c.N2m / c.L2M) * s ^ (c.σ - c.β)) volume α₀ ξ :=
    (intervalIntegrable_pos_rpow hα₀ hξ).const_mul _
  have hint_hi : IntervalIntegrable (fun s => (c.N2M / c.L2m) * s ^ (c.σ - c.β)) volume α₀ ξ :=
    (intervalIntegrable_pos_rpow hα₀ hξ).const_mul _
  have hlo : (c.N2m / c.L2M) * ((1 / α₀ ^ (c.β - c.σ - 1) - 1 / ξ ^ (c.β - c.σ - 1)) /
      (c.β - c.σ - 1)) ≤ ∫ s in α₀..ξ, N₂ f₂ s / L₂ f₂ s := by
    rw [← hneg, ← integral_pos_rpow_of_lt hα₀ hξ hr, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hξ hint_lo hint fun s hs => ?_
    have hs0 := hα₀.trans_le hs.1
    have hLpos : 0 < L₂ f₂ s :=
      lt_of_lt_of_le (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)) (hL s hs.1).1
    have hNnn : 0 ≤ N₂ f₂ s :=
      le_trans (mul_pos c.N2m_pos (Real.rpow_pos_of_pos hs0 _)).le (hN s hs.1).1
    calc
      c.N2m / c.L2M * s ^ (c.σ - c.β) = (c.N2m * s ^ c.σ) / (c.L2M * s ^ c.β) := by
        rw [mul_div_mul_comm, ← Real.rpow_sub hs0]
      _ ≤ N₂ f₂ s / L₂ f₂ s := div_le_div₀ hNnn (hN s hs.1).1 hLpos (hL s hs.1).2
  have hhi : ∫ s in α₀..ξ, N₂ f₂ s / L₂ f₂ s ≤
      (c.N2M / c.L2m) * ((1 / α₀ ^ (c.β - c.σ - 1) - 1 / ξ ^ (c.β - c.σ - 1)) /
        (c.β - c.σ - 1)) := by
    rw [← hneg, ← integral_pos_rpow_of_lt hα₀ hξ hr, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hξ hint hint_hi fun s hs => ?_
    have hs0 := hα₀.trans_le hs.1
    calc
      N₂ f₂ s / L₂ f₂ s ≤ (c.N2M * s ^ c.σ) / (c.L2m * s ^ c.β) :=
        div_le_div₀ (mul_nonneg c.N2M_pos.le (Real.rpow_nonneg hs0.le _)) (hN s hs.1).2
          (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)) (hL s hs.1).1
      _ = c.N2M / c.L2m * s ^ (c.σ - c.β) := by
        rw [mul_div_mul_comm, ← Real.rpow_sub hs0]
  rw [E2_def]
  constructor <;> apply Real.exp_le_exp.2
  · rw [neg_mul, neg_mul, neg_le_neg_iff]
    calc
      α₀ * a * ∫ s in α₀..ξ, N₂ f₂ s / L₂ f₂ s ≤
          α₀ * a * ((c.N2M / c.L2m) *
            ((1 / α₀ ^ (c.β - c.σ - 1) - 1 / ξ ^ (c.β - c.σ - 1)) / (c.β - c.σ - 1))) :=
        mul_le_mul_of_nonneg_left hhi (mul_pos hα₀ ha).le
      _ = α₀ * a / (c.β - c.σ - 1) * (c.N2M / c.L2m) *
            (1 / α₀ ^ (c.β - c.σ - 1) - 1 / ξ ^ (c.β - c.σ - 1)) := by ring
  · rw [neg_mul, neg_mul, neg_le_neg_iff]
    calc
      α₀ * a / (c.β - c.σ - 1) * (c.N2m / c.L2M) *
            (1 / α₀ ^ (c.β - c.σ - 1) - 1 / ξ ^ (c.β - c.σ - 1)) =
          α₀ * a * ((c.N2m / c.L2M) *
            ((1 / α₀ ^ (c.β - c.σ - 1) - 1 / ξ ^ (c.β - c.σ - 1)) / (c.β - c.σ - 1))) := by ring
      _ ≤ α₀ * a * ∫ s in α₀..ξ, N₂ f₂ s / L₂ f₂ s :=
        mul_le_mul_of_nonneg_left hlo (mul_pos hα₀ ha).le

/-- **Lemma 1 (`e45`, `e45-1`)** for `f₂ ∈ targetSubset α₀`. -/
theorem E2_bounds (ha : 0 < a) (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) {f₂ : Cb α₀} (hf₂ : f₂ ∈ targetSubset α₀)
    {ξ : ℝ} (hξ : α₀ ≤ ξ) :
    Real.exp (-(α₀ * a / (c.β - c.σ - 1) * (c.N2M / c.L2m) *
          (1 / α₀ ^ (c.β - c.σ - 1) - 1 / ξ ^ (c.β - c.σ - 1)))) ≤
        E2 L₂ N₂ a α₀ ξ (Set.IciExtend f₂) ∧
      E2 L₂ N₂ a α₀ ξ (Set.IciExtend f₂) ≤
        Real.exp (-(α₀ * a / (c.β - c.σ - 1) * (c.N2m / c.L2M) *
          (1 / α₀ ^ (c.β - c.σ - 1) - 1 / ξ ^ (c.β - c.σ - 1)))) :=
  E2_bounds_of_raw ha hα₀ _ (hb.L2_cont f₂ hf₂) (hb.N2_cont f₂ hf₂)
    (hb.L2_bounds f₂ hf₂) (hb.N2_bounds f₂ hf₂) hξ

/-- Simplifies `α₀ / α₀ ^ (β - σ - 1)` to `1 / α₀ ^ (β - σ - 2)` for `0 < α₀`. -/
theorem alpha_div_rpow_eq {α₀ β σ : ℝ} (hα₀ : 0 < α₀) :
    α₀ / α₀ ^ (β - σ - 1) = 1 / α₀ ^ (β - σ - 2) := by
  have h1 : α₀ ^ (β - σ - 1) = α₀ * α₀ ^ (β - σ - 2) := by
    conv_lhs => rw [show β - σ - 1 = 1 + (β - σ - 2) by ring, Real.rpow_add hα₀, Real.rpow_one]
  rw [h1, div_mul_eq_div_div, div_self hα₀.ne']

/-- **Lemma 1 (`e47`)**: lower and upper bounds on `F₂(α₀, ξ, f₂)` for `ξ ≥ α₀`. -/
theorem F2_bounds_of_raw (ha : 0 < a) (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ)
    {ξ : ℝ} (hξ : α₀ ≤ ξ) :
    Real.exp (-(a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / α₀ ^ (c.β - c.σ - 2))) /
          (c.L2M * c.β) * (1 / α₀ ^ c.β - 1 / ξ ^ c.β) ≤ F2 L₂ N₂ a α₀ ξ f₂ ∧
      F2 L₂ N₂ a α₀ ξ f₂ ≤ 1 / (c.β * c.L2m) * (1 / α₀ ^ c.β - 1 / ξ ^ c.β) := by
  have hint := intervalIntegrable_F2_integrand ha hα₀ f₂ hLcont hNcont hL hN hξ
  have hr : -(c.β + 1) < -1 := by linarith [c.two_lt_β]
  have hneg : -(-(c.β + 1) + 1) = c.β := by ring
  have hE2_bd := fun (s : ℝ) hs => E2_bounds_of_raw ha hα₀ f₂ hLcont hNcont hL hN (ξ := s) hs
  set C2_exp :=
    Real.exp (-(a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / α₀ ^ (c.β - c.σ - 2)))
  have hC2_le : ∀ s ≥ α₀, C2_exp ≤ E2 L₂ N₂ a α₀ s f₂ := by
    intro s hs
    refine le_trans (Real.exp_le_exp.2 ?_) (hE2_bd s hs).1
    have hsub : 1 / α₀ ^ (c.β - c.σ - 1) - 1 / s ^ (c.β - c.σ - 1) ≤
        1 / α₀ ^ (c.β - c.σ - 1) := by
      have : 0 ≤ 1 / s ^ (c.β - c.σ - 1) :=
        one_div_nonneg.2 (Real.rpow_nonneg (hα₀.trans_le hs).le _)
      linarith
    have hcoef : 0 ≤ α₀ * a / (c.β - c.σ - 1) * (c.N2M / c.L2m) :=
      mul_nonneg (div_nonneg (mul_nonneg hα₀.le ha.le) (by linarith [c.σ_add_two_lt_β]))
        (div_nonneg c.N2M_pos.le c.L2m_pos.le)
    have h1 := mul_le_mul_of_nonneg_left hsub hcoef
    have h2 : α₀ * a / (c.β - c.σ - 1) * (c.N2M / c.L2m) * (1 / α₀ ^ (c.β - c.σ - 1)) =
        a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / α₀ ^ (c.β - c.σ - 2) := by
      calc
        α₀ * a / (c.β - c.σ - 1) * (c.N2M / c.L2m) * (1 / α₀ ^ (c.β - c.σ - 1)) =
            a / (c.β - c.σ - 1) * (c.N2M / c.L2m) * (α₀ / α₀ ^ (c.β - c.σ - 1)) := by ring
        _ = a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / α₀ ^ (c.β - c.σ - 2) := by
            rw [alpha_div_rpow_eq hα₀, mul_one_div]
    linarith
  have hint_lo :
      IntervalIntegrable (fun s => (C2_exp / c.L2M) * s ^ (-(c.β + 1))) volume α₀ ξ :=
    (intervalIntegrable_pos_rpow hα₀ hξ).const_mul _
  have hint_hi :
      IntervalIntegrable (fun s => (1 / c.L2m) * s ^ (-(c.β + 1))) volume α₀ ξ :=
    (intervalIntegrable_pos_rpow hα₀ hξ).const_mul _
  have hlo : (C2_exp / c.L2M) * ((1 / α₀ ^ c.β - 1 / ξ ^ c.β) / c.β) ≤
      F2 L₂ N₂ a α₀ ξ f₂ := by
    rw [← hneg, ← integral_pos_rpow_of_lt hα₀ hξ hr, ← intervalIntegral.integral_const_mul, F2_def]
    refine intervalIntegral.integral_mono_on hξ hint_lo hint fun s hs => ?_
    have hs0 := hα₀.trans_le hs.1
    have hLpos := lt_of_lt_of_le (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)) (hL s hs.1).1
    calc
      C2_exp / c.L2M * s ^ (-(c.β + 1)) = C2_exp / (s * (c.L2M * s ^ c.β)) := by
        rw [Real.rpow_neg hs0.le, Real.rpow_add hs0, Real.rpow_one]
        have hsne : s ≠ 0 := hs0.ne'
        have hbet : s ^ c.β ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
        field_simp [hsne, hbet]
      _ ≤ E2 L₂ N₂ a α₀ s f₂ / (s * L₂ f₂ s) :=
        div_le_div₀ (E2_pos _ _ _ _ _ _).le (hC2_le s hs.1) (mul_pos hs0 hLpos)
          (mul_le_mul_of_nonneg_left (hL s hs.1).2 hs0.le)
  have hhi : F2 L₂ N₂ a α₀ ξ f₂ ≤ (1 / c.L2m) * ((1 / α₀ ^ c.β - 1 / ξ ^ c.β) / c.β) := by
    rw [← hneg, ← integral_pos_rpow_of_lt hα₀ hξ hr, ← intervalIntegral.integral_const_mul, F2_def]
    refine intervalIntegral.integral_mono_on hξ hint hint_hi fun s hs => ?_
    have hs0 := hα₀.trans_le hs.1
    have hE2_le : E2 L₂ N₂ a α₀ s f₂ ≤ 1 := by
      refine (hE2_bd s hs.1).2.trans (Real.exp_le_one_iff.2 ?_)
      have hsub : 0 ≤ 1 / α₀ ^ (c.β - c.σ - 1) - 1 / s ^ (c.β - c.σ - 1) := by
        have := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hα₀ (c.β - c.σ - 1))
          (Real.rpow_le_rpow hα₀.le hs.1 (by linarith [c.σ_add_two_lt_β]))
        linarith
      have hcoef : 0 ≤ α₀ * a / (c.β - c.σ - 1) * (c.N2m / c.L2M) :=
        mul_nonneg (div_nonneg (mul_nonneg hα₀.le ha.le) (by linarith [c.σ_add_two_lt_β]))
          (div_nonneg c.N2m_pos.le c.L2M_pos.le)
      linarith [mul_nonneg hcoef hsub]
    calc
      E2 L₂ N₂ a α₀ s f₂ / (s * L₂ f₂ s) ≤ 1 / (s * (c.L2m * s ^ c.β)) :=
        div_le_div₀ zero_le_one hE2_le
          (mul_pos hs0 (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)))
          (mul_le_mul_of_nonneg_left (hL s hs.1).1 hs0.le)
      _ = 1 / c.L2m * s ^ (-(c.β + 1)) := by
        rw [Real.rpow_neg hs0.le, Real.rpow_add hs0, Real.rpow_one]
        have hsne : s ≠ 0 := hs0.ne'
        have hbet : s ^ c.β ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
        field_simp [hsne, hbet]
  refine ⟨?_, ?_⟩
  · calc
      C2_exp / (c.L2M * c.β) * (1 / α₀ ^ c.β - 1 / ξ ^ c.β) =
          (C2_exp / c.L2M) * ((1 / α₀ ^ c.β - 1 / ξ ^ c.β) / c.β) := by ring
      _ ≤ F2 L₂ N₂ a α₀ ξ f₂ := hlo
  · calc
      F2 L₂ N₂ a α₀ ξ f₂ ≤ (1 / c.L2m) * ((1 / α₀ ^ c.β - 1 / ξ ^ c.β) / c.β) := hhi
      _ = 1 / (c.β * c.L2m) * (1 / α₀ ^ c.β - 1 / ξ ^ c.β) := by ring

/-- **Lemma 1 (`e47`)** for `f₂ ∈ targetSubset α₀`. -/
theorem F2_bounds (ha : 0 < a) (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) {f₂ : Cb α₀} (hf₂ : f₂ ∈ targetSubset α₀)
    {ξ : ℝ} (hξ : α₀ ≤ ξ) :
    Real.exp (-(a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / α₀ ^ (c.β - c.σ - 2))) /
          (c.L2M * c.β) * (1 / α₀ ^ c.β - 1 / ξ ^ c.β) ≤ F2 L₂ N₂ a α₀ ξ (Set.IciExtend f₂) ∧
      F2 L₂ N₂ a α₀ ξ (Set.IciExtend f₂) ≤ 1 / (c.β * c.L2m) * (1 / α₀ ^ c.β - 1 / ξ ^ c.β) :=
  F2_bounds_of_raw ha hα₀ _ (hb.L2_cont f₂ hf₂) (hb.N2_cont f₂ hf₂)
    (hb.L2_bounds f₂ hf₂) (hb.N2_bounds f₂ hf₂) hξ

/-- Lower and upper bounds on `F₂(α₀, +∞, f₂)` obtained from Lemma 1 (`e47`) as `ξ → +∞`. -/
theorem F2Inf_bounds_of_raw (ha : 0 < a) (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ) :
    Real.exp (-(a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / α₀ ^ (c.β - c.σ - 2))) /
          (c.L2M * c.β * α₀ ^ c.β) ≤ F2Inf L₂ N₂ a α₀ f₂ ∧
      F2Inf L₂ N₂ a α₀ f₂ ≤ 1 / (c.β * c.L2m * α₀ ^ c.β) := by
  have ht := tendsto_F2_F2Inf ha hα₀ f₂ hLcont hNcont hL hN
  have hinv : Tendsto (fun ξ : ℝ => 1 / α₀ ^ c.β - 1 / ξ ^ c.β) atTop (𝓝 (1 / α₀ ^ c.β)) := by
    have h0 : Tendsto (fun ξ : ℝ => 1 / ξ ^ c.β) atTop (𝓝 0) := by
      refine (tendsto_rpow_neg_atTop c.β_pos).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with ξ hξ
      rw [Real.rpow_neg hξ, one_div]
    simpa using tendsto_const_nhds.sub h0
  have hbd : ∀ᶠ ξ in atTop,
      Real.exp (-(a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / α₀ ^ (c.β - c.σ - 2))) /
          (c.L2M * c.β) * (1 / α₀ ^ c.β - 1 / ξ ^ c.β) ≤ F2 L₂ N₂ a α₀ ξ f₂ ∧
        F2 L₂ N₂ a α₀ ξ f₂ ≤ 1 / (c.β * c.L2m) * (1 / α₀ ^ c.β - 1 / ξ ^ c.β) :=
    (eventually_ge_atTop α₀).mono fun ξ hξ =>
      F2_bounds_of_raw ha hα₀ f₂ hLcont hNcont hL hN hξ
  constructor
  · have h1 := le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hinv) ht (hbd.mono fun _ h => h.1)
    refine le_trans (le_of_eq ?_) h1
    ring
  · have h2 := le_of_tendsto_of_tendsto ht (tendsto_const_nhds.mul hinv) (hbd.mono fun _ h => h.2)
    refine le_trans h2 (le_of_eq ?_)
    ring

/-- Lower and upper bounds on `F₂(α₀, +∞, f₂)` for `f₂ ∈ targetSubset α₀`. -/
theorem F2Inf_bounds (ha : 0 < a) (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) {f₂ : Cb α₀} (hf₂ : f₂ ∈ targetSubset α₀) :
    Real.exp (-(a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / α₀ ^ (c.β - c.σ - 2))) /
          (c.L2M * c.β * α₀ ^ c.β) ≤ F2Inf L₂ N₂ a α₀ (Set.IciExtend f₂) ∧
      F2Inf L₂ N₂ a α₀ (Set.IciExtend f₂) ≤ 1 / (c.β * c.L2m * α₀ ^ c.β) :=
  F2Inf_bounds_of_raw ha hα₀ _ (hb.L2_cont f₂ hf₂) (hb.N2_cont f₂ hf₂)
    (hb.L2_bounds f₂ hf₂) (hb.N2_bounds f₂ hf₂)

theorem F2Inf_pos_of_raw (ha : 0 < a) (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ) :
    0 < F2Inf L₂ N₂ a α₀ f₂ := by
  have hlo := (F2Inf_bounds_of_raw ha hα₀ f₂ hLcont hNcont hL hN).1
  have hpos : 0 < Real.exp (-(a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / α₀ ^ (c.β - c.σ - 2))) /
      (c.L2M * c.β * α₀ ^ c.β) :=
    div_pos (Real.exp_pos _) (mul_pos (mul_pos c.L2M_pos c.β_pos) (Real.rpow_pos_of_pos hα₀ _))
  exact lt_of_lt_of_le hpos hlo

/-- Monotonicity: `0 ≤ F2 α₀ ξ f₂ ≤ F2Inf α₀ f₂` for `α₀ ≤ ξ`. -/
theorem F2_nonneg_and_le_F2Inf (ha : 0 < a) (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ)
    {ξ : ℝ} (hξ : α₀ ≤ ξ) :
    0 ≤ F2 L₂ N₂ a α₀ ξ f₂ ∧ F2 L₂ N₂ a α₀ ξ f₂ ≤ F2Inf L₂ N₂ a α₀ f₂ := by
  have h1 : 0 ≤ F2 L₂ N₂ a α₀ ξ f₂ := by
    rw [F2_def]
    refine intervalIntegral.integral_nonneg hξ fun s hs => ?_
    have hs0 := hα₀.trans_le hs.1
    have hLpos := lt_of_lt_of_le (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _)) (hL s hs.1).1
    exact div_nonneg (E2_pos _ _ _ _ _ _).le (mul_pos hs0 hLpos).le
  have h2 : F2 L₂ N₂ a α₀ ξ f₂ ≤ F2Inf L₂ N₂ a α₀ f₂ := by
    have hint := integrableOn_F2Inf_integrand ha hα₀ f₂ hLcont hNcont hL hN
    have hsub : F2Inf L₂ N₂ a α₀ f₂ - ∫ s in Set.Ioi ξ, E2 L₂ N₂ a α₀ s f₂ / (s * L₂ f₂ s) =
        F2 L₂ N₂ a α₀ ξ f₂ := by
      rw [F2Inf_def, F2_def]
      exact intervalIntegral.integral_Ioi_sub_Ioi hint hξ
    have htail : 0 ≤ ∫ s in Set.Ioi ξ, E2 L₂ N₂ a α₀ s f₂ / (s * L₂ f₂ s) := by
      refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
      have hs0 := hα₀.trans_le (hξ.trans hs.le)
      have hLpos := lt_of_lt_of_le (mul_pos c.L2m_pos (Real.rpow_pos_of_pos hs0 _))
        (hL s (hξ.trans hs.le)).1
      exact div_nonneg (E2_pos _ _ _ _ _ _).le (mul_pos hs0 hLpos).le
    linarith
  exact ⟨h1, h2⟩

end Lemma1

end Papers.arxiv_2311_03086

end
