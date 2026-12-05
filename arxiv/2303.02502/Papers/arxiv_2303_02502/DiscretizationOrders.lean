module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_02502/README.md.
-/

public import Papers.arxiv_2303_02502.DiscretizationErrorRates

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Scaling `r ≍ h ^ μ` and Quantitative Convergence Orders

Establishes the algebraic scaling analysis `r ≍ h ^ μ` (`0 < μ ≤ 1`) for the unified error scale
`discErrRate` across Cases (i)–(iii) of `\label{subsec:orders}` and transfers those optimal
orders to `discreteFracPLapInt` and `discreteFracPLapMid` on `ball x₀ (R / 2)` under standard Lean
axioms.

## Main declarations

* `eventually_small_mesh_of_rpow_asymp`, `discErrRate_le_const_mul_rpow_of_rpow_asymp`:
  generic scaling dominance reductions.
* `discErrRate_case_supercubic_ge_two`, `discErrRate_case_supercubic_lt_two`,
  `discErrRate_case_supercubic_lt_two_opt`, `discErrRate_case_intermediate_ge_two`,
  `discErrRate_case_intermediate_ge_two_opt`, `discErrRate_case_intermediate_lt_two`,
  `discErrRate_case_intermediate_lt_two_opt`, `discErrRate_case_subquadratic`,
  `discErrRate_case_subquadratic_opt`: explicit rate exponents across Cases (i)–(iii).
* `eventually_discreteOp_sub_fracPLaplacianPV_le_of_discErrRate`,
  `discreteFracPLapInt_unif_supercubic_ge_two_order_one`,
  `discreteFracPLapMid_unif_supercubic_ge_two_order_one`,
  `discreteFracPLap_noncrit_lt_two_opt`,
  `discreteFracPLap_unif_intermediate_ge_two_order_one`,
  `discreteFracPLap_noncrit_subquadratic_opt`,
  `discreteFracPLap_one_dim_subquadratic_opt`: operator-level scaling theorems.

## Source correspondence

* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  Subsection `\ref{subsec:orders}` Cases (i)–(iii) (lines 1310–1350).

## Formalization notes

* `\label{estT1}` and `\label{estT2}` require global Lipschitz regularity when
  `p ≥ 2 / (1 - s)` (`not_estT1_without_global_lipschitz`), and `\label{lem:ballorig}` /
  `\label{estT1}` require non-vanishing gradient for `1 < p < 2`
  (`not_symmBallIntegral_sub_tilingBallIntegral_without_noncrit`,
  `not_tailIntegral_sub_tilingTailIntegral_without_noncrit`). Operator-level scaling theorems carry
  `LipschitzWith L_φ φ` (and `0 < gradInfNorm` when `1 < p < 2`).
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

/-! ### Scaling `r ≍ h ^ μ` and Precise Orders -/

section ScalingOrders

variable {d : ℕ}

/-- When `r(h) ≍ h ^ μ` with `0 < μ ≤ 1` (`κ_h ≤ c₁` if `μ = 1`), eventually on `𝓝[>] 0` we
have `0 < r h < min R_lim 1`, `0 < h < 1`, and `κ_h * h ≤ r h`. -/
theorem eventually_small_mesh_of_rpow_asymp {r : ℝ → ℝ} {μ c₁ c₂ R_lim κ_h : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hc₁ : 0 < c₁) (hR : 0 < R_lim) (hκ : 0 < κ_h)
    (hκ_c1 : μ = 1 → κ_h ≤ c₁)
    (hr_asymp : ∀ᶠ h in 𝓝[>] 0, c₁ * h ^ μ ≤ r h ∧ r h ≤ c₂ * h ^ μ) :
    ∀ᶠ h in 𝓝[>] 0, 0 < r h ∧ r h < min R_lim 1 ∧ 0 < h ∧ h < 1 ∧ κ_h * h ≤ r h := by
  have hIoo : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  have hr_lim : Tendsto (fun h : ℝ ↦ c₂ * h ^ μ) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun h : ℝ ↦ h ^ μ) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hμ0.ne'] using
        ((Real.continuous_rpow_const hμ0.le).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using hpow.const_mul c₂
  have hR_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), c₂ * h ^ μ < min R_lim 1 :=
    hr_lim.eventually (Iio_mem_nhds (lt_min hR one_pos))
  have hmesh_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), κ_h * h ≤ c₁ * h ^ μ := by
    rcases eq_or_lt_of_le hμ1 with rfl | hμ_lt1
    · filter_upwards [hIoo] with h hh
      simpa only [Real.rpow_one] using mul_le_mul_of_nonneg_right (hκ_c1 rfl) hh.1.le
    · have hdiff_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt1
      have hpow : Tendsto (fun h : ℝ ↦ h ^ (1 - μ)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hdiff_pos.ne'] using
          ((Real.continuous_rpow_const hdiff_pos.le).tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [hIoo, hpow.eventually (Iic_mem_nhds (div_pos hc₁ hκ))] with h hh hle
      calc κ_h * h = κ_h * h ^ (μ + (1 - μ)) := by
            rw [show μ + (1 - μ) = 1 by ring, Real.rpow_one]
        _ = (κ_h * h ^ μ) * h ^ (1 - μ) := by rw [Real.rpow_add hh.1]; ring
        _ ≤ (κ_h * h ^ μ) * (c₁ / κ_h) :=
            mul_le_mul_of_nonneg_left hle (mul_nonneg hκ.le (Real.rpow_nonneg hh.1.le _))
        _ = c₁ * h ^ μ := by field_simp [hκ.ne']
  filter_upwards [hr_asymp, hIoo, hR_ev, hmesh_ev] with h ⟨hlo, hhi⟩ ⟨hh0, hh1⟩ hR_lt hmesh
  have hr_pos : 0 < r h := lt_of_lt_of_le (mul_pos hc₁ (Real.rpow_pos_of_pos hh0 μ)) hlo
  exact ⟨hr_pos, hhi.trans_lt hR_lt, hh0, hh1, hmesh.trans hlo⟩

private lemma rpow_le_const_mul_rpow_of_asymp {r h μ c₁ c₂ α : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hh0 : 0 < h) (hlo : c₁ * h ^ μ ≤ r) (hhi : r ≤ c₂ * h ^ μ) :
    r ^ α ≤ max (c₁ ^ α) (c₂ ^ α) * h ^ (μ * α) := by
  have hrp_pos : 0 < h ^ μ := Real.rpow_pos_of_pos hh0 μ
  have hr0 : 0 < r := lt_of_lt_of_le (mul_pos hc₁ hrp_pos) hlo
  have hmul : (h ^ μ) ^ α = h ^ (μ * α) := (Real.rpow_mul hh0.le μ α).symm
  rcases le_total 0 α with hα | hα
  · calc r ^ α ≤ (c₂ * h ^ μ) ^ α := Real.rpow_le_rpow hr0.le hhi hα
      _ = c₂ ^ α * h ^ (μ * α) := by rw [Real.mul_rpow (hc₁.trans_le hc₁₂).le hrp_pos.le, hmul]
      _ ≤ max (c₁ ^ α) (c₂ ^ α) * h ^ (μ * α) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hh0.le _)
  · calc r ^ α ≤ (c₁ * h ^ μ) ^ α :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ hrp_pos) hlo hα
      _ = c₁ ^ α * h ^ (μ * α) := by rw [Real.mul_rpow hc₁.le hrp_pos.le, hmul]
      _ ≤ max (c₁ ^ α) (c₂ ^ α) * h ^ (μ * α) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hh0.le _)

/-- Generic scaling dominance lemma reducing `discErrRate p s γ r h ≤ K * h ^ θ` under
`c₁ * h ^ μ ≤ r ≤ c₂ * h ^ μ` (`0 < h < 1`) to linear/nonlinear inequalities on the branch
exponents. -/
theorem discErrRate_le_const_mul_rpow_of_rpow_asymp {p s γ μ c₁ c₂ θ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (h1 : 3 < p → θ ≤ μ * (p * (1 - s) - 3) + 2 ∧
      θ ≤ μ * min 0 (p * (1 - s) - 2) + 1 ∧ θ ≤ μ * (γ + p * (1 - s)))
    (h2 : ¬ (3 < p) → 2 ≤ p → θ ≤ (p - 1) - s * p * μ ∧
      θ ≤ μ * min 0 (p * (1 - s) - 2) + 1 ∧ θ ≤ μ * (γ + p * (1 - s)))
    (h3 : p < 2 → θ ≤ (p - 1) - s * p * μ ∧ θ ≤ μ * (γ + p * (1 - s))) :
    ∃ K > 0, ∀ {r h : ℝ}, 0 < h → h < 1 → c₁ * h ^ μ ≤ r → r ≤ c₂ * h ^ μ →
      discErrRate p s γ r h ≤ K * h ^ θ := by
  let M_exp (α : ℝ) : ℝ := max (c₁ ^ α) (c₂ ^ α)
  have hM_pos : ∀ α : ℝ, 0 < M_exp α := fun α ↦
    lt_max_of_lt_left (Real.rpow_pos_of_pos hc₁ α)
  let K : ℝ := M_exp (p * (1 - s) - 3) + M_exp (-s * p) +
    M_exp (min 0 (p * (1 - s) - 2)) + M_exp (γ + p * (1 - s))
  refine ⟨K, by positivity, fun {r h} hh0 hh1 hlo hhi ↦ ?_⟩
  have hstep : ∀ α β ψ : ℝ, ψ ≤ μ * α + β →
      r ^ α * h ^ β ≤ M_exp α * h ^ ψ := fun α β ψ hle ↦ by
    have hr := rpow_le_const_mul_rpow_of_asymp (α := α) hc₁ hc₁₂ hh0 hlo hhi
    have hpow : h ^ (μ * α + β) ≤ h ^ ψ := Real.rpow_le_rpow_of_exponent_ge hh0 hh1.le hle
    calc r ^ α * h ^ β ≤ (M_exp α * h ^ (μ * α)) * h ^ β :=
          mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hh0.le _)
      _ = M_exp α * (h ^ (μ * α) * h ^ β) := by ring
      _ = M_exp α * h ^ (μ * α + β) := by rw [← Real.rpow_add hh0]
      _ ≤ M_exp α * h ^ ψ := mul_le_mul_of_nonneg_left hpow (hM_pos α).le
  have hstep_min : ∀ α : ℝ, θ ≤ μ * α + 1 → r ^ α * h ≤ M_exp α * h ^ θ := fun α hle ↦ by
    simpa [Real.rpow_one] using hstep α 1 θ hle
  have hstep_zero : ∀ α : ℝ, θ ≤ μ * α → r ^ α ≤ M_exp α * h ^ θ := fun α hle ↦ by
    simpa [Real.rpow_zero] using hstep α 0 θ (by simpa using hle)
  have hstep_sym : ∀ α β ψ : ℝ, ψ ≤ β + μ * α →
      h ^ β * r ^ α ≤ M_exp α * h ^ ψ := fun α β ψ hle ↦ by
    rw [mul_comm (h ^ β)]; exact hstep α β ψ (by linarith)
  by_cases hp3 : 3 < p
  · obtain ⟨e1, e2, e3⟩ := h1 hp3
    have t1 : r ^ (p * (1 - s) - 3) * h ^ 2 ≤ M_exp (p * (1 - s) - 3) * h ^ θ := by
      simpa [Real.rpow_two] using hstep (p * (1 - s) - 3) 2 θ e1
    have t2 := hstep_min (min 0 (p * (1 - s) - 2)) e2
    have t3 := hstep_zero (γ + p * (1 - s)) e3
    rw [discErrRate_of_three_lt hp3]
    calc _ ≤ M_exp (p * (1 - s) - 3) * h ^ θ + M_exp (min 0 (p * (1 - s) - 2)) * h ^ θ +
            M_exp (γ + p * (1 - s)) * h ^ θ := add_le_add (add_le_add t1 t2) t3
      _ ≤ K * h ^ θ := by
          dsimp [K]; nlinarith [hM_pos (-s * p), Real.rpow_nonneg hh0.le θ]
  · by_cases hp2 : 2 ≤ p
    · obtain ⟨e1, e2, e3⟩ := h2 hp3 hp2
      have t1 := hstep_sym (-s * p) (p - 1) θ (by linarith)
      have t2 := hstep_min (min 0 (p * (1 - s) - 2)) e2
      have t3 := hstep_zero (γ + p * (1 - s)) e3
      rw [discErrRate_of_two_le_three hp2 (not_lt.mp hp3)]
      calc _ ≤ M_exp (-s * p) * h ^ θ + M_exp (min 0 (p * (1 - s) - 2)) * h ^ θ +
              M_exp (γ + p * (1 - s)) * h ^ θ := add_le_add (add_le_add t1 t2) t3
        _ ≤ K * h ^ θ := by
            dsimp [K]; nlinarith [hM_pos (p * (1 - s) - 3), Real.rpow_nonneg hh0.le θ]
    · obtain ⟨e1, e3⟩ := h3 (not_le.mp hp2)
      have t1 := hstep_sym (-s * p) (p - 1) θ (by linarith)
      have t3 := hstep_zero (γ + p * (1 - s)) e3
      rw [discErrRate_of_lt_two (not_le.mp hp2)]
      calc _ ≤ M_exp (-s * p) * h ^ θ + M_exp (γ + p * (1 - s)) * h ^ θ := add_le_add t1 t3
        _ ≤ K * h ^ θ := by
            dsimp [K]
            nlinarith [hM_pos (p * (1 - s) - 3), hM_pos (min 0 (p * (1 - s) - 2)),
              Real.rpow_nonneg hh0.le θ]

/-! #### Case (i): `3 < p` (`\label{subsec:orders}` (i)) -/

/-- Case (i.a) (`3 < p`, `2 ≤ p * (1 - s)`): any `0 < μ ≤ 1` yields algebraic convergence in
`h`, and `μ = 1` achieves first-order `O(h)` error. -/
theorem discErrRate_case_supercubic_ge_two {p s γ μ c₁ c₂ : ℝ}
    (hp : 3 < p) (hs₁ : s < 1) (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hge : 2 ≤ p * (1 - s)) :
    let θ := min (1 : ℝ) (μ * (γ + p * (1 - s)))
    0 < θ ∧ (μ = 1 → θ = 1) ∧
      ∃ K > 0, ∀ {r h : ℝ}, 0 < h → h < 1 → c₁ * h ^ μ ≤ r → r ≤ c₂ * h ^ μ →
        discErrRate p s γ r h ≤ K * h ^ θ := by
  intro θ
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hp_pos : 0 < p := by linarith
  have hθ_pos : 0 < θ := lt_min one_pos (mul_pos hμ0 (by nlinarith))
  refine ⟨hθ_pos, fun hμ_eq ↦ min_eq_left (by rw [hμ_eq, one_mul]; nlinarith), ?_⟩
  exact discErrRate_le_const_mul_rpow_of_rpow_asymp hc₁ hc₁₂
    (fun _ ↦ ⟨(min_le_left _ _).trans (by nlinarith),
      by rw [min_eq_left (sub_nonneg.mpr hge), mul_zero, zero_add]; exact min_le_left _ _,
      min_le_right _ _⟩)
    (fun hnot _ ↦ absurd hp hnot) (fun hlt ↦ absurd hp (by linarith))

/-- Case (i.b) (`3 < p`, `p * (1 - s) < 2`): convergence holds for all `0 < μ ≤ 1` with
`μ < 1 / (2 - p * (1 - s))`, with rate `min (1 - μ * (2 - p * (1 - s))) (μ * (γ + p * (1 - s)))`.
-/
theorem discErrRate_case_supercubic_lt_two {p s γ μ c₁ c₂ : ℝ}
    (hp : 3 < p) (hs₁ : s < 1) (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hlt : p * (1 - s) < 2)
    (hμ_lt : μ < 1 / (2 - p * (1 - s))) :
    let θ := min (1 - μ * (2 - p * (1 - s))) (μ * (γ + p * (1 - s)))
    0 < θ ∧
      ∃ K > 0, ∀ {r h : ℝ}, 0 < h → h < 1 → c₁ * h ^ μ ≤ r → r ≤ c₂ * h ^ μ →
        discErrRate p s γ r h ≤ K * h ^ θ := by
  intro θ
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hden_pos : 0 < 2 - p * (1 - s) := sub_pos.mpr hlt
  have hμ_prod : μ * (2 - p * (1 - s)) < 1 := (lt_div_iff₀ hden_pos).mp hμ_lt
  have hθ_pos : 0 < θ := lt_min (sub_pos.mpr hμ_prod) (mul_pos hμ0 (by nlinarith))
  refine ⟨hθ_pos, discErrRate_le_const_mul_rpow_of_rpow_asymp hc₁ hc₁₂ ?_
    (fun hnot _ ↦ absurd hp hnot) (fun hlt2 ↦ absurd hp (by linarith))⟩
  intro _
  have e2_eq : μ * min 0 (p * (1 - s) - 2) + 1 = 1 - μ * (2 - p * (1 - s)) := by
    rw [min_eq_right (sub_nonpos.mpr hlt.le)]; ring
  have e1_ge : 1 - μ * (2 - p * (1 - s)) ≤ μ * (p * (1 - s) - 3) + 2 := by
    have : 1 - μ * (2 - p * (1 - s)) = μ * (p * (1 - s) - 3) + 2 - (1 - μ) := by ring
    linarith [sub_nonneg.mpr hμ1]
  exact ⟨(min_le_left _ _).trans e1_ge, e2_eq ▸ min_le_left _ _, min_le_right _ _⟩

/-- Optimal scaling `μ = 1 / (γ + 2)` in Case (i.b) (`3 < p`, `p * (1 - s) < 2`). -/
theorem discErrRate_case_supercubic_lt_two_opt {p s γ c₁ c₂ : ℝ}
    (hp : 3 < p) (hs₁ : s < 1) (hγ : 0 < γ) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hlt : p * (1 - s) < 2) :
    let μ := 1 / (γ + 2)
    let θ := (γ + p * (1 - s)) / (γ + 2)
    0 < μ ∧ μ < 1 ∧ μ < 1 / (2 - p * (1 - s)) ∧ 0 < θ ∧ θ < 1 ∧
      (1 < γ → 1 / 3 < θ) ∧ (γ = 2 → 1 / 2 < θ) ∧
      ∃ K > 0, ∀ {r h : ℝ}, 0 < h → h < 1 → c₁ * h ^ μ ≤ r → r ≤ c₂ * h ^ μ →
        discErrRate p s γ r h ≤ K * h ^ θ := by
  intro μ θ
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hpsp : 0 < p * (1 - s) := by nlinarith
  have hγ2 : 0 < γ + 2 := by linarith
  have hμ0 : 0 < μ := by dsimp [μ]; positivity
  have hμ1 : μ < 1 := by dsimp [μ]; rw [div_lt_one hγ2]; linarith
  have hμ_lt : μ < 1 / (2 - p * (1 - s)) := by
    dsimp [μ]; exact one_div_lt_one_div_of_lt (sub_pos.mpr hlt) (by linarith)
  have hθ_eq : min (1 - μ * (2 - p * (1 - s))) (μ * (γ + p * (1 - s))) = θ := by
    have h1 : 1 - μ * (2 - p * (1 - s)) = θ := by dsimp [μ, θ]; field_simp [hγ2.ne']; ring
    have h2 : μ * (γ + p * (1 - s)) = θ := by dsimp [μ, θ]; ring
    rw [h1, h2, min_self]
  obtain ⟨_, K, hK, hbd⟩ :=
    discErrRate_case_supercubic_lt_two hp hs₁ hγ hμ0 hμ1.le hc₁ hc₁₂ hlt hμ_lt
  refine ⟨hμ0, hμ1, hμ_lt, by dsimp [θ]; positivity, by dsimp [θ]; rw [div_lt_one hγ2]; linarith,
    fun hγ1 ↦ by dsimp [θ]; rw [lt_div_iff₀ hγ2]; linarith,
    fun hγ2_eq ↦ by dsimp [θ]; rw [hγ2_eq, lt_div_iff₀ (by norm_num)]; linarith,
    K, hK, fun {r h} hh0 hh1 hlo hhi ↦ ?_⟩
  simpa only [hθ_eq] using hbd hh0 hh1 hlo hhi

/-! #### Case (ii): `2 ≤ p ≤ 3` (`\label{subsec:orders}` (ii)) -/

/-- Case (ii.a) (`2 ≤ p ≤ 3`, `2 ≤ p * (1 - s)`): for every `0 < μ ≤ 1` (automatically
`μ < (p - 1) / (s * p)`), `discErrRate` converges as a positive power of `h`. -/
theorem discErrRate_case_intermediate_ge_two {p s γ μ c₁ c₂ : ℝ}
    (hp2 : 2 ≤ p) (hp3 : p ≤ 3) (hs₀ : 0 < s) (hs₁ : s < 1) (hγ : 0 < γ)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hge : 2 ≤ p * (1 - s)) :
    let θ := min ((p - 1) - s * p * μ) (min (1 : ℝ) (μ * (γ + p * (1 - s))))
    1 < (p - 1) / (s * p) ∧ 0 < θ ∧
      ∃ K > 0, ∀ {r h : ℝ}, 0 < h → h < 1 → c₁ * h ^ μ ≤ r → r ≤ c₂ * h ^ μ →
        discErrRate p s γ r h ≤ K * h ^ θ := by
  intro θ
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hsp_pos : 0 < s * p := mul_pos hs₀ (by linarith)
  have hsp_lt : s * p < p - 1 := by nlinarith
  have hratio : 1 < (p - 1) / (s * p) := (one_lt_div hsp_pos).mpr hsp_lt
  have h1_pos : 0 < (p - 1) - s * p * μ := by nlinarith
  have hθ_pos : 0 < θ := lt_min h1_pos (lt_min one_pos (mul_pos hμ0 (by nlinarith)))
  refine ⟨hratio, hθ_pos, discErrRate_le_const_mul_rpow_of_rpow_asymp hc₁ hc₁₂
    (fun hlt3 ↦ absurd hp3 (not_le.mpr hlt3)) ?_ (fun hlt2 ↦ absurd hp2 (not_le.mpr hlt2))⟩
  intro _ _
  refine ⟨min_le_left _ _, ?_, (min_le_right _ _).trans (min_le_right _ _)⟩
  rw [min_eq_left (sub_nonneg.mpr hge), mul_zero, zero_add]
  exact (min_le_right _ _).trans (min_le_left _ _)

/-- Optimal scaling `μ = 1 / (γ + p * (1 - s))` in Case (ii.a) (`2 ≤ p ≤ 3`, `2 ≤ p * (1 - s)`),
yielding first-order `O(h)` error. -/
theorem discErrRate_case_intermediate_ge_two_opt {p s γ c₁ c₂ : ℝ}
    (hp2 : 2 ≤ p) (hp3 : p ≤ 3) (hs₀ : 0 < s) (hs₁ : s < 1) (hγ : 0 < γ)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hge : 2 ≤ p * (1 - s)) :
    let μ := 1 / (γ + p * (1 - s))
    0 < μ ∧ μ < 1 ∧ μ < (p - 1) / (s * p) ∧
      ∃ K > 0, ∀ {r h : ℝ}, 0 < h → h < 1 → c₁ * h ^ μ ≤ r → r ≤ c₂ * h ^ μ →
        discErrRate p s γ r h ≤ K * h := by
  intro μ
  have hden : 1 < γ + p * (1 - s) := by linarith
  have hμ0 : 0 < μ := by dsimp [μ]; positivity
  have hμ1 : μ < 1 := by dsimp [μ]; exact (div_lt_one (by positivity)).mpr hden
  obtain ⟨hratio, _, K, hK, hbd⟩ :=
    discErrRate_case_intermediate_ge_two hp2 hp3 hs₀ hs₁ hγ hμ0 hμ1.le hc₁ hc₁₂ hge
  have hθ_eq : min ((p - 1) - s * p * μ) (min (1 : ℝ) (μ * (γ + p * (1 - s)))) = 1 := by
    have hμ_prod : μ * (γ + p * (1 - s)) = 1 := by
      dsimp [μ]; field_simp [(by linarith : γ + p * (1 - s) ≠ 0)]
    have h1_ge : 1 ≤ (p - 1) - s * p * μ := by
      have hsp_le : s * p ≤ p - 2 := by linarith
      have hμ_le : s * p * μ ≤ s * p := mul_le_of_le_one_right (by positivity) hμ1.le
      linarith
    rw [hμ_prod, min_self, min_eq_right h1_ge]
  refine ⟨hμ0, hμ1, hμ1.trans hratio, K, hK, fun {r h} hh0 hh1 hlo hhi ↦ ?_⟩
  simpa only [hθ_eq, Real.rpow_one] using hbd hh0 hh1 hlo hhi

/-- Case (ii.b) (`2 ≤ p ≤ 3`, `p * (1 - s) < 2`): convergence holds for all `0 < μ ≤ 1` with
`μ < 1 / (2 - p * (1 - s))`, with rate `min (1 - μ * (2 - p * (1 - s))) (μ * (γ + p * (1 - s)))`.
-/
theorem discErrRate_case_intermediate_lt_two {p s γ μ c₁ c₂ : ℝ}
    (hp2 : 2 ≤ p) (hp3 : p ≤ 3) (hs₁ : s < 1) (hγ : 0 < γ)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hlt : p * (1 - s) < 2) (hμ_lt : μ < 1 / (2 - p * (1 - s))) :
    let θ := min (1 - μ * (2 - p * (1 - s))) (μ * (γ + p * (1 - s)))
    0 < θ ∧
      ∃ K > 0, ∀ {r h : ℝ}, 0 < h → h < 1 → c₁ * h ^ μ ≤ r → r ≤ c₂ * h ^ μ →
        discErrRate p s γ r h ≤ K * h ^ θ := by
  intro θ
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hden_pos : 0 < 2 - p * (1 - s) := sub_pos.mpr hlt
  have hμ_prod : μ * (2 - p * (1 - s)) < 1 := (lt_div_iff₀ hden_pos).mp hμ_lt
  have hθ_pos : 0 < θ := lt_min (sub_pos.mpr hμ_prod) (mul_pos hμ0 (by nlinarith))
  refine ⟨hθ_pos, discErrRate_le_const_mul_rpow_of_rpow_asymp hc₁ hc₁₂
    (fun hlt3 ↦ absurd hp3 (not_le.mpr hlt3)) ?_ (fun hlt2 ↦ absurd hp2 (not_le.mpr hlt2))⟩
  intro _ _
  have e1_ge : 1 - μ * (2 - p * (1 - s)) ≤ (p - 1) - s * p * μ := by
    have : (p - 1) - s * p * μ = (1 - μ * (2 - p * (1 - s))) + (p - 2) * (1 - μ) := by ring
    nlinarith [sub_nonneg.mpr hp2, sub_nonneg.mpr hμ1]
  have e2_eq : μ * min 0 (p * (1 - s) - 2) + 1 = 1 - μ * (2 - p * (1 - s)) := by
    rw [min_eq_right (sub_nonpos.mpr hlt.le)]; ring
  exact ⟨(min_le_left _ _).trans e1_ge, e2_eq ▸ min_le_left _ _, min_le_right _ _⟩

/-- Optimal scaling `μ = 1 / (γ + 2)` in Case (ii.b) (`2 ≤ p ≤ 3`, `p * (1 - s) < 2`), giving
`O(h ^ ((γ + p * (1 - s)) / (γ + 2)))` and strictly exceeding `1 / 3` whenever `1 < γ`. -/
theorem discErrRate_case_intermediate_lt_two_opt {p s γ c₁ c₂ : ℝ}
    (hp2 : 2 ≤ p) (hp3 : p ≤ 3) (hs₁ : s < 1) (hγ : 0 < γ)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hlt : p * (1 - s) < 2) :
    let μ := 1 / (γ + 2)
    let θ := (γ + p * (1 - s)) / (γ + 2)
    0 < μ ∧ μ < 1 ∧ μ < 1 / (2 - p * (1 - s)) ∧ 0 < θ ∧ θ < 1 ∧ (1 < γ → 1 / 3 < θ) ∧
      ∃ K > 0, ∀ {r h : ℝ}, 0 < h → h < 1 → c₁ * h ^ μ ≤ r → r ≤ c₂ * h ^ μ →
        discErrRate p s γ r h ≤ K * h ^ θ := by
  intro μ θ
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hpsp : 0 < p * (1 - s) := by nlinarith
  have hγ2 : 0 < γ + 2 := by linarith
  have hμ0 : 0 < μ := by dsimp [μ]; positivity
  have hμ1 : μ < 1 := by dsimp [μ]; rw [div_lt_one hγ2]; linarith
  have hμ_lt : μ < 1 / (2 - p * (1 - s)) := by
    dsimp [μ]; exact one_div_lt_one_div_of_lt (sub_pos.mpr hlt) (by linarith)
  have hθ_eq : min (1 - μ * (2 - p * (1 - s))) (μ * (γ + p * (1 - s))) = θ := by
    have h1 : 1 - μ * (2 - p * (1 - s)) = θ := by dsimp [μ, θ]; field_simp [hγ2.ne']; ring
    have h2 : μ * (γ + p * (1 - s)) = θ := by dsimp [μ, θ]; ring
    rw [h1, h2, min_self]
  obtain ⟨_, K, hK, hbd⟩ :=
    discErrRate_case_intermediate_lt_two hp2 hp3 hs₁ hγ hμ0 hμ1.le hc₁ hc₁₂ hlt hμ_lt
  refine ⟨hμ0, hμ1, hμ_lt, by dsimp [θ]; positivity, by dsimp [θ]; rw [div_lt_one hγ2]; linarith,
    fun hγ1 ↦ by dsimp [θ]; rw [lt_div_iff₀ hγ2]; linarith,
    K, hK, fun {r h} hh0 hh1 hlo hhi ↦ ?_⟩
  simpa only [hθ_eq] using hbd hh0 hh1 hlo hhi

/-! #### Case (iii): `1 < p < 2` (`\label{subsec:orders}` (iii)) -/

/-- Case (iii) (`1 < p < 2`): convergence holds for all `0 < μ ≤ 1` with `μ < (p - 1) / (s * p)`
with rate `min ((p - 1) - s * p * μ) (μ * (γ + p * (1 - s)))`. -/
theorem discErrRate_case_subquadratic {p s γ μ c₁ c₂ : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hs₀ : 0 < s) (hs₁ : s < 1) (hγ : 0 < γ)
    (hμ0 : 0 < μ) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hμ_lt : μ < (p - 1) / (s * p)) :
    let θ := min ((p - 1) - s * p * μ) (μ * (γ + p * (1 - s)))
    0 < θ ∧
      ∃ K > 0, ∀ {r h : ℝ}, 0 < h → h < 1 → c₁ * h ^ μ ≤ r → r ≤ c₂ * h ^ μ →
        discErrRate p s γ r h ≤ K * h ^ θ := by
  intro θ
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hsp_pos : 0 < s * p := mul_pos hs₀ (by linarith)
  have hsp_prod : s * p * μ < p - 1 := by
    rw [mul_comm]; exact (lt_div_iff₀ hsp_pos).mp hμ_lt
  have hθ_pos : 0 < θ := lt_min (sub_pos.mpr hsp_prod) (mul_pos hμ0 (by nlinarith))
  refine ⟨hθ_pos, discErrRate_le_const_mul_rpow_of_rpow_asymp hc₁ hc₁₂
    (fun hlt3 ↦ absurd hp2 (by linarith)) (fun _ hge2 ↦ absurd hp2 (not_lt.mpr hge2))
    (fun _ ↦ ⟨min_le_left _ _, min_le_right _ _⟩)⟩

/-- Optimal scaling `μ = (p - 1) / (γ + p)` in Case (iii) (`1 < p < 2`), yielding order
`(p - 1) * (1 - s * p / (γ + p))`. -/
theorem discErrRate_case_subquadratic_opt {p s γ c₁ c₂ : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hs₀ : 0 < s) (hs₁ : s < 1) (hγ : 0 < γ)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    let μ := (p - 1) / (γ + p)
    let θ := (p - 1) * (1 - s * p / (γ + p))
    0 < μ ∧ μ < 1 ∧ μ < (p - 1) / (s * p) ∧ 0 < θ ∧
      ∃ K > 0, ∀ {r h : ℝ}, 0 < h → h < 1 → c₁ * h ^ μ ≤ r → r ≤ c₂ * h ^ μ →
        discErrRate p s γ r h ≤ K * h ^ θ := by
  intro μ θ
  have hγp_pos : 0 < γ + p := by linarith
  have hsp_pos : 0 < s * p := mul_pos hs₀ (by linarith)
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hμ0 : 0 < μ := by dsimp [μ]; positivity
  have hμ1 : μ < 1 := by dsimp [μ]; rw [div_lt_one hγp_pos]; linarith
  have hsp_lt : s * p < γ + p := by nlinarith
  have hμ_lt : μ < (p - 1) / (s * p) := by
    dsimp [μ]; exact div_lt_div_of_pos_left hp1_pos hsp_pos hsp_lt
  have hθ_eq : min ((p - 1) - s * p * μ) (μ * (γ + p * (1 - s))) = θ := by
    have h1 : (p - 1) - s * p * μ = θ := by dsimp [μ, θ]; ring
    have h2 : μ * (γ + p * (1 - s)) = θ := by
      dsimp [μ, θ]; field_simp [hγp_pos.ne']; ring
    rw [h1, h2, min_self]
  obtain ⟨_, K, hK, hbd⟩ :=
    discErrRate_case_subquadratic hp1 hp2 hs₀ hs₁ hγ hμ0 hc₁ hc₁₂ hμ_lt
  refine ⟨hμ0, hμ1, hμ_lt, ?_, K, hK, fun {r h} hh0 hh1 hlo hhi ↦ ?_⟩
  · dsimp [θ]; exact mul_pos hp1_pos (sub_pos.mpr ((div_lt_one hγp_pos).mpr hsp_lt))
  · simpa only [hθ_eq] using hbd hh0 hh1 hlo hhi

/-! #### Operator-Level `r ≍ h ^ μ` Convergence Rates (`discreteFracPLap{Int,Mid}`) -/

/-- General operator-level transfer: from a quantitative `C * discErrRate p s γ r h` bound
under `h ≤ r / κ_h` and an `r ≍ h ^ μ` power bound `discErrRate ≤ K * h ^ θ`, we obtain
`∀ᶠ h in 𝓝[>] 0, ∀ x ∈ ball x₀ (R / 2), |T_op h (r h) φ x - fracPLaplacianPV s p φ x| ≤ C' * h ^ θ`.
-/
theorem eventually_discreteOp_sub_fracPLaplacianPV_le_of_discErrRate
    {p s γ μ c₁ c₂ R_lim κ_h θ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {T_op : ℝ → ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {r : ℝ → ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hc₁ : 0 < c₁) (hR_lim : 0 < R_lim) (hκ : 0 < κ_h)
    (hκ_c1 : μ = 1 → κ_h ≤ c₁)
    (hr_asymp : ∀ᶠ h in 𝓝[>] 0, c₁ * h ^ μ ≤ r h ∧ r h ≤ c₂ * h ^ μ)
    (hop : ∃ C > 0, ∀ {r₀ h : ℝ}, 0 < r₀ → r₀ < R_lim → 0 < h → h ≤ r₀ / κ_h →
      ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
        |T_op h r₀ φ x - fracPLaplacianPV s p φ x| ≤ C * discErrRate p s γ r₀ h)
    (hrate : ∃ K > 0, ∀ {r₀ h : ℝ}, 0 < h → h < 1 → c₁ * h ^ μ ≤ r₀ → r₀ ≤ c₂ * h ^ μ →
      discErrRate p s γ r₀ h ≤ K * h ^ θ) :
    ∃ C' > 0, ∀ᶠ h in 𝓝[>] 0, ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
      |T_op h (r h) φ x - fracPLaplacianPV s p φ x| ≤ C' * h ^ θ := by
  obtain ⟨C, hC_pos, hC⟩ := hop
  obtain ⟨K, hK_pos, hK⟩ := hrate
  have hev := eventually_small_mesh_of_rpow_asymp hμ0 hμ1 hc₁ hR_lim hκ hκ_c1 hr_asymp
  refine ⟨C * K, mul_pos hC_pos hK_pos, ?_⟩
  filter_upwards [hr_asymp, hev] with h ⟨hlo, hhi⟩ ⟨hr0, hr_lt, hh0, hh1, hmesh⟩
  intro x hx
  have hrR : r h < R_lim := hr_lt.trans_le (min_le_left _ _)
  have hh_le : h ≤ r h / κ_h := (le_div_iff₀ hκ).mpr (by linarith)
  calc |T_op h (r h) φ x - fracPLaplacianPV s p φ x|
      ≤ C * discErrRate p s γ (r h) h := hC hr0 hrR hh0 hh_le hx
    _ ≤ C * (K * h ^ θ) := mul_le_mul_of_nonneg_left (hK hh0 hh1 hlo hhi) hC_pos.le
    _ = (C * K) * h ^ θ := by ring

/-- Uniform-regime (`2 ≤ p`) `O(h)` first-order rate for `discreteFracPLapInt` when
`3 < p`, `2 ≤ p * (1 - s)`, and `r ≍ h` (`4 ≤ c₁`, e.g. `r h = 4 * h`). -/
theorem discreteFracPLapInt_unif_supercubic_ge_two_order_one (hd : 1 ≤ d) {s p c₁ c₂ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 3 < p) (hge : 2 ≤ p * (1 - s))
    (hc₁ : 4 ≤ c₁) (hc₁₂ : c₁ ≤ c₂) {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ) {r : ℝ → ℝ}
    (hr_asymp : ∀ᶠ h in 𝓝[>] 0, c₁ * h ≤ r h ∧ r h ≤ c₂ * h) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] 0, ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
      |discreteFracPLapInt s p h (r h) φ x - fracPLaplacianPV s p φ x| ≤ C * h := by
  have hc₁_pos : 0 < c₁ := by linarith
  have hγ_pos : 0 < unifConvOrder p := unifConvOrder_pos (by linarith)
  have hr' : ∀ᶠ h in 𝓝[>] 0, c₁ * h ^ (1 : ℝ) ≤ r h ∧ r h ≤ c₂ * h ^ (1 : ℝ) := by
    simpa [Real.rpow_one] using hr_asymp
  obtain ⟨_, hθ1, K, hK_pos, hK⟩ :=
    discErrRate_case_supercubic_ge_two (γ := unifConvOrder p) hp hs₁ hγ_pos zero_lt_one le_rfl
      hc₁_pos hc₁₂ hge
  have hR_lim : 0 < R / (2 * (1 + Real.sqrt d / 8)) := by positivity
  simpa only [Real.rpow_one] using
    eventually_discreteOp_sub_fracPLaplacianPV_le_of_discErrRate (φ := φ) (θ := 1)
      (T_op := fun h r₀ φ x ↦ discreteFracPLapInt s p h r₀ φ x)
      zero_lt_one le_rfl hc₁_pos hR_lim (by norm_num : (0 : ℝ) < 4) (fun _ ↦ hc₁) hr'
      (abs_discreteFracPLapInt_sub_fracPLaplacianPV_unif_le hd hs₀ hs₁ (by linarith) hR0 hR1
        hφ hbdd hlip)
      ⟨K, hK_pos, fun {r₀ h} hh0 hh1 hlo hhi ↦ by
        simpa only [hθ1 rfl, Real.rpow_one] using hK hh0 hh1 hlo hhi⟩

/-- Uniform-regime (`2 ≤ p`) `O(h)` first-order rate for `discreteFracPLapMid` when
`3 < p`, `2 ≤ p * (1 - s)`, and `r ≍ h` (`4 * √d ≤ c₁`, e.g. `r h = 4 * √d * h`). -/
theorem discreteFracPLapMid_unif_supercubic_ge_two_order_one (hd : 1 ≤ d) {s p c₁ c₂ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 3 < p) (hge : 2 ≤ p * (1 - s))
    (hc₁ : 4 * Real.sqrt d ≤ c₁) (hc₁₂ : c₁ ≤ c₂) {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ) {r : ℝ → ℝ}
    (hr_asymp : ∀ᶠ h in 𝓝[>] 0, c₁ * h ≤ r h ∧ r h ≤ c₂ * h) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] 0, ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
      |discreteFracPLapMid s p h (r h) φ x - fracPLaplacianPV s p φ x| ≤ C * h := by
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hc₁_pos : 0 < c₁ := by linarith
  have hγ_pos : 0 < unifConvOrder p := unifConvOrder_pos (by linarith)
  have hr' : ∀ᶠ h in 𝓝[>] 0, c₁ * h ^ (1 : ℝ) ≤ r h ∧ r h ≤ c₂ * h ^ (1 : ℝ) := by
    simpa [Real.rpow_one] using hr_asymp
  obtain ⟨_, hθ1, K, hK_pos, hK⟩ :=
    discErrRate_case_supercubic_ge_two (γ := unifConvOrder p) hp hs₁ hγ_pos zero_lt_one le_rfl
      hc₁_pos hc₁₂ hge
  have hR_lim : 0 < R / (2 * (1 + Real.sqrt d / 8)) := by positivity
  simpa only [Real.rpow_one] using
    eventually_discreteOp_sub_fracPLaplacianPV_le_of_discErrRate (φ := φ) (θ := 1)
      (T_op := fun h r₀ φ x ↦ discreteFracPLapMid s p h r₀ φ x)
      zero_lt_one le_rfl hc₁_pos hR_lim (by positivity : 0 < 4 * Real.sqrt d) (fun _ ↦ hc₁) hr'
      (abs_discreteFracPLapMid_sub_fracPLaplacianPV_unif_le hd hs₀ hs₁ (by linarith) hR0 hR1
        hφ hbdd hlip)
      ⟨K, hK_pos, fun {r₀ h} hh0 hh1 hlo hhi ↦ by
        simpa only [hθ1 rfl, Real.rpow_one] using hK hh0 hh1 hlo hhi⟩

/-- Optimal non-critical (`IsNoncritConvOrder p γ`) convergence rate for both
`discreteFracPLapInt` and `discreteFracPLapMid` in Case (i.b) (`3 < p`, `p * (1 - s) < 2`)
and Case (ii.b) (`2 ≤ p ≤ 3`, `p * (1 - s) < 2`), with `μ = 1 / (γ + 2)` giving
`O(h ^ ((γ + p * (1 - s)) / (γ + 2)))` (exceeding `1 / 3` whenever `1 < γ`, and `1 / 2` when
`γ = 2`). -/
theorem discreteFracPLap_noncrit_lt_two_opt (hd : 1 ≤ d) {s p γ c₁ c₂ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 ≤ p) (hlt : p * (1 - s) < 2)
    (hγ : IsNoncritConvOrder p γ) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ)
    {r : ℝ → ℝ} (hr_asymp : ∀ᶠ h in 𝓝[>] 0,
      c₁ * h ^ (1 / (γ + 2)) ≤ r h ∧ r h ≤ c₂ * h ^ (1 / (γ + 2))) :
    1 / 3 < (γ + p * (1 - s)) / (γ + 2) ∧
      ∃ C > 0, ∀ᶠ h in 𝓝[>] 0, ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
        |discreteFracPLapInt s p h (r h) φ x - fracPLaplacianPV s p φ x| ≤
          C * h ^ ((γ + p * (1 - s)) / (γ + 2)) ∧
        |discreteFracPLapMid s p h (r h) φ x - fracPLaplacianPV s p φ x| ≤
          C * h ^ ((γ + p * (1 - s)) / (γ + 2)) := by
  have hγ_pos : 0 < γ := hγ.one_lt_and_pos.2
  have hγ_gt1 : 1 < γ := by
    rcases hγ with ⟨_, rfl⟩ | ⟨_, _, h1, _⟩ | ⟨_, hp_lt2, _, _⟩
    · norm_num
    · exact h1
    · linarith
  have hR_nc : 0 < noncritRadius x₀ R φ := noncritRadius_pos hR0 hgrad
  have hR_lim : 0 < min (noncritRadius x₀ R φ) (R / (2 * (1 + Real.sqrt d / 8))) :=
    lt_min hR_nc (by positivity)
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  obtain ⟨hgt, ⟨C₁, hC₁_pos, hbd₁⟩, ⟨C₂, hC₂_pos, hbd₂⟩⟩ :
      1 / 3 < (γ + p * (1 - s)) / (γ + 2) ∧
      (∃ C > 0, ∀ᶠ h in 𝓝[>] 0, ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
        |discreteFracPLapInt s p h (r h) φ x - fracPLaplacianPV s p φ x| ≤
          C * h ^ ((γ + p * (1 - s)) / (γ + 2))) ∧
      (∃ C > 0, ∀ᶠ h in 𝓝[>] 0, ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
        |discreteFracPLapMid s p h (r h) φ x - fracPLaplacianPV s p φ x| ≤
          C * h ^ ((γ + p * (1 - s)) / (γ + 2))) := by
    by_cases hp3 : 3 < p
    · obtain ⟨hμ0, hμ1, _, _, _, h13, _, K, hK_pos, hK⟩ :=
        discErrRate_case_supercubic_lt_two_opt hp3 hs₁ hγ_pos hc₁ hc₁₂ hlt
      exact ⟨h13 hγ_gt1,
        eventually_discreteOp_sub_fracPLaplacianPV_le_of_discErrRate (φ := φ)
          (T_op := fun h r₀ φ x ↦ discreteFracPLapInt s p h r₀ φ x)
          hμ0 hμ1.le hc₁ hR_lim (by norm_num) (fun h1 ↦ absurd h1 hμ1.ne) hr_asymp
          (abs_discreteFracPLapInt_sub_fracPLaplacianPV_noncrit_le hd hs₀ hs₁ hγ hR0 hR1
            hφ hbdd hlip hgrad) ⟨K, hK_pos, hK⟩,
        eventually_discreteOp_sub_fracPLaplacianPV_le_of_discErrRate (φ := φ)
          (T_op := fun h r₀ φ x ↦ discreteFracPLapMid s p h r₀ φ x)
          hμ0 hμ1.le hc₁ hR_lim (by positivity : 0 < 4 * Real.sqrt d)
          (fun h1 ↦ absurd h1 hμ1.ne) hr_asymp
          (abs_discreteFracPLapMid_sub_fracPLaplacianPV_noncrit_le hd hs₀ hs₁ hγ hR0 hR1
            hφ hbdd hlip hgrad) ⟨K, hK_pos, hK⟩⟩
    · obtain ⟨hμ0, hμ1, _, _, _, h13, K, hK_pos, hK⟩ :=
        discErrRate_case_intermediate_lt_two_opt hp (not_lt.mp hp3) hs₁ hγ_pos hc₁ hc₁₂ hlt
      exact ⟨h13 hγ_gt1,
        eventually_discreteOp_sub_fracPLaplacianPV_le_of_discErrRate (φ := φ)
          (T_op := fun h r₀ φ x ↦ discreteFracPLapInt s p h r₀ φ x)
          hμ0 hμ1.le hc₁ hR_lim (by norm_num) (fun h1 ↦ absurd h1 hμ1.ne) hr_asymp
          (abs_discreteFracPLapInt_sub_fracPLaplacianPV_noncrit_le hd hs₀ hs₁ hγ hR0 hR1
            hφ hbdd hlip hgrad) ⟨K, hK_pos, hK⟩,
        eventually_discreteOp_sub_fracPLaplacianPV_le_of_discErrRate (φ := φ)
          (T_op := fun h r₀ φ x ↦ discreteFracPLapMid s p h r₀ φ x)
          hμ0 hμ1.le hc₁ hR_lim (by positivity : 0 < 4 * Real.sqrt d)
          (fun h1 ↦ absurd h1 hμ1.ne) hr_asymp
          (abs_discreteFracPLapMid_sub_fracPLaplacianPV_noncrit_le hd hs₀ hs₁ hγ hR0 hR1
            hφ hbdd hlip hgrad) ⟨K, hK_pos, hK⟩⟩
  refine ⟨hgt, max C₁ C₂, lt_max_of_lt_left hC₁_pos, ?_⟩
  filter_upwards [hbd₁, hbd₂, Ioo_mem_nhdsGT zero_lt_one] with h h1 h2 ⟨hh0, _⟩
  intro x hx
  exact ⟨(h1 hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hh0.le _)),
    (h2 hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hh0.le _))⟩

/-- Optimal Case (ii.a) (`2 ≤ p ≤ 3`, `2 ≤ p * (1 - s)`) `O(h)` first-order rate for both
`discreteFracPLapInt` and `discreteFracPLapMid` at `μ = 1 / (γ + p * (1 - s))`. -/
theorem discreteFracPLap_unif_intermediate_ge_two_order_one (hd : 1 ≤ d) {s p c₁ c₂ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp2 : 2 ≤ p) (hp3 : p ≤ 3) (hge : 2 ≤ p * (1 - s))
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ) {r : ℝ → ℝ}
    (hr_asymp : ∀ᶠ h in 𝓝[>] 0,
      c₁ * h ^ (1 / (unifConvOrder p + p * (1 - s))) ≤ r h ∧
        r h ≤ c₂ * h ^ (1 / (unifConvOrder p + p * (1 - s)))) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] 0, ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
      |discreteFracPLapInt s p h (r h) φ x - fracPLaplacianPV s p φ x| ≤ C * h ∧
      |discreteFracPLapMid s p h (r h) φ x - fracPLaplacianPV s p φ x| ≤ C * h := by
  have hγ_pos : 0 < unifConvOrder p := unifConvOrder_pos hp2
  obtain ⟨hμ0, hμ1, _, K, hK_pos, hK⟩ :=
    discErrRate_case_intermediate_ge_two_opt hp2 hp3 hs₀ hs₁ hγ_pos hc₁ hc₁₂ hge
  have hR_lim : 0 < R / (2 * (1 + Real.sqrt d / 8)) := by positivity
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  obtain ⟨C₁, hC₁_pos, hbd₁⟩ :=
    eventually_discreteOp_sub_fracPLaplacianPV_le_of_discErrRate (φ := φ) (θ := 1)
      (T_op := fun h r₀ φ x ↦ discreteFracPLapInt s p h r₀ φ x)
      hμ0 hμ1.le hc₁ hR_lim (by norm_num) (fun h1 ↦ absurd h1 hμ1.ne) hr_asymp
      (abs_discreteFracPLapInt_sub_fracPLaplacianPV_unif_le hd hs₀ hs₁ hp2 hR0 hR1 hφ hbdd hlip)
      ⟨K, hK_pos, fun {r₀ h} hh0 hh1 hlo hhi ↦ by
        simpa only [Real.rpow_one] using hK hh0 hh1 hlo hhi⟩
  obtain ⟨C₂, _, hbd₂⟩ :=
    eventually_discreteOp_sub_fracPLaplacianPV_le_of_discErrRate (φ := φ) (θ := 1)
      (T_op := fun h r₀ φ x ↦ discreteFracPLapMid s p h r₀ φ x)
      hμ0 hμ1.le hc₁ hR_lim (by positivity : 0 < 4 * Real.sqrt d) (fun h1 ↦ absurd h1 hμ1.ne)
      hr_asymp
      (abs_discreteFracPLapMid_sub_fracPLaplacianPV_unif_le hd hs₀ hs₁ hp2 hR0 hR1 hφ hbdd hlip)
      ⟨K, hK_pos, fun {r₀ h} hh0 hh1 hlo hhi ↦ by
        simpa only [Real.rpow_one] using hK hh0 hh1 hlo hhi⟩
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁_pos, ?_⟩
  filter_upwards [hbd₁, hbd₂, Ioo_mem_nhdsGT zero_lt_one] with h h1 h2 ⟨hh0, _⟩
  intro x hx
  have ha : |discreteFracPLapInt s p h (r h) φ x - fracPLaplacianPV s p φ x| ≤ max C₁ C₂ * h := by
    simpa only [Real.rpow_one] using
      (h1 hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hh0.le 1))
  have hb : |discreteFracPLapMid s p h (r h) φ x - fracPLaplacianPV s p φ x| ≤ max C₁ C₂ * h := by
    simpa only [Real.rpow_one] using
      (h2 hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hh0.le 1))
  exact ⟨ha, hb⟩

/-- Optimal Case (iii) (`1 < p < 2`) rate for both `discreteFracPLapInt` and
`discreteFracPLapMid` away from critical points at `μ = (p - 1) / (γ + p)`. -/
theorem discreteFracPLap_noncrit_subquadratic_opt (hd : 1 ≤ d) {s p γ c₁ c₂ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp1 : 1 < p) (hp2 : p < 2)
    (hγ : IsNoncritConvOrder p γ) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ)
    {r : ℝ → ℝ} (hr_asymp : ∀ᶠ h in 𝓝[>] 0,
      c₁ * h ^ ((p - 1) / (γ + p)) ≤ r h ∧ r h ≤ c₂ * h ^ ((p - 1) / (γ + p))) :
    0 < (p - 1) * (1 - s * p / (γ + p)) ∧
      ∃ C > 0, ∀ᶠ h in 𝓝[>] 0, ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
        |discreteFracPLapInt s p h (r h) φ x - fracPLaplacianPV s p φ x| ≤
          C * h ^ ((p - 1) * (1 - s * p / (γ + p))) ∧
        |discreteFracPLapMid s p h (r h) φ x - fracPLaplacianPV s p φ x| ≤
          C * h ^ ((p - 1) * (1 - s * p / (γ + p))) := by
  have hγ_pos : 0 < γ := hγ.one_lt_and_pos.2
  obtain ⟨hμ0, hμ1, _, hθ_pos, K, hK_pos, hK⟩ :=
    discErrRate_case_subquadratic_opt hp1 hp2 hs₀ hs₁ hγ_pos hc₁ hc₁₂
  have hR_nc : 0 < noncritRadius x₀ R φ := noncritRadius_pos hR0 hgrad
  have hR_lim : 0 < min (noncritRadius x₀ R φ) (R / (2 * (1 + Real.sqrt d / 8))) :=
    lt_min hR_nc (by positivity)
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  obtain ⟨C₁, hC₁_pos, hbd₁⟩ :=
    eventually_discreteOp_sub_fracPLaplacianPV_le_of_discErrRate (φ := φ)
      (T_op := fun h r₀ φ x ↦ discreteFracPLapInt s p h r₀ φ x)
      hμ0 hμ1.le hc₁ hR_lim (by norm_num) (fun h1 ↦ absurd h1 hμ1.ne) hr_asymp
      (abs_discreteFracPLapInt_sub_fracPLaplacianPV_noncrit_le hd hs₀ hs₁ hγ hR0 hR1
        hφ hbdd hlip hgrad) ⟨K, hK_pos, hK⟩
  obtain ⟨C₂, _, hbd₂⟩ :=
    eventually_discreteOp_sub_fracPLaplacianPV_le_of_discErrRate (φ := φ)
      (T_op := fun h r₀ φ x ↦ discreteFracPLapMid s p h r₀ φ x)
      hμ0 hμ1.le hc₁ hR_lim (by positivity : 0 < 4 * Real.sqrt d) (fun h1 ↦ absurd h1 hμ1.ne)
      hr_asymp
      (abs_discreteFracPLapMid_sub_fracPLaplacianPV_noncrit_le hd hs₀ hs₁ hγ hR0 hR1
        hφ hbdd hlip hgrad) ⟨K, hK_pos, hK⟩
  refine ⟨hθ_pos, max C₁ C₂, lt_max_of_lt_left hC₁_pos, ?_⟩
  filter_upwards [hbd₁, hbd₂, Ioo_mem_nhdsGT zero_lt_one] with h h1 h2 ⟨hh0, _⟩
  intro x hx
  exact ⟨(h1 hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hh0.le _)),
    (h2 hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hh0.le _))⟩

/-- Optimal `1D` (`d = 1`) Case (iii) (`1 < p < 2`) rate for both `discreteFracPLapInt` and
`discreteFracPLapMid` away from critical points at `μ = (p - 1) / (2 + p)`, giving order
`(p - 1) * (1 - s * p / (2 + p))`. -/
theorem discreteFracPLap_one_dim_subquadratic_opt {s p c₁ c₂ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp1 : 1 < p) (hp2 : p < 2)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    {x₀ : EuclideanSpace ℝ (Fin 1)} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {φ : EuclideanSpace ℝ (Fin 1) → ℝ} (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ)
    {r : ℝ → ℝ} (hr_asymp : ∀ᶠ h in 𝓝[>] 0,
      c₁ * h ^ ((p - 1) / (2 + p)) ≤ r h ∧ r h ≤ c₂ * h ^ ((p - 1) / (2 + p))) :
    0 < (p - 1) * (1 - s * p / (2 + p)) ∧
      ∃ C > 0, ∀ᶠ h in 𝓝[>] 0, ∀ {x : EuclideanSpace ℝ (Fin 1)}, x ∈ Metric.ball x₀ (R / 2) →
        |discreteFracPLapInt s p h (r h) φ x - fracPLaplacianPV s p φ x| ≤
          C * h ^ ((p - 1) * (1 - s * p / (2 + p))) ∧
        |discreteFracPLapMid s p h (r h) φ x - fracPLaplacianPV s p φ x| ≤
          C * h ^ ((p - 1) * (1 - s * p / (2 + p))) := by
  obtain ⟨hμ0, hμ1, _, hθ_pos, K, hK_pos, hK⟩ :=
    discErrRate_case_subquadratic_opt (γ := 2) hp1 hp2 hs₀ hs₁ two_pos hc₁ hc₁₂
  have hR_nc : 0 < noncritRadius1D x₀ R φ := noncritRadius1D_pos hR0 hgrad
  have hR_lim : 0 < min (noncritRadius1D x₀ R φ) (R / (2 * (1 + Real.sqrt (1 : ℕ) / 8))) :=
    lt_min hR_nc (by positivity)
  obtain ⟨C₁, hC₁_pos, hbd₁⟩ :=
    eventually_discreteOp_sub_fracPLaplacianPV_le_of_discErrRate (φ := φ)
      (T_op := fun h r₀ φ x ↦ discreteFracPLapInt s p h r₀ φ x)
      hμ0 hμ1.le hc₁ hR_lim (by norm_num) (fun h1 ↦ absurd h1 hμ1.ne) hr_asymp
      (abs_discreteFracPLapInt_sub_fracPLaplacianPV_one_dim_le hs₀ hs₁ hp1 hR0 hR1 hφ hbdd
        hlip hgrad) ⟨K, hK_pos, hK⟩
  obtain ⟨C₂, _, hbd₂⟩ :=
    eventually_discreteOp_sub_fracPLaplacianPV_le_of_discErrRate (φ := φ)
      (T_op := fun h r₀ φ x ↦ discreteFracPLapMid s p h r₀ φ x)
      hμ0 hμ1.le hc₁ hR_lim (by positivity : 0 < 4 * Real.sqrt (1 : ℕ))
      (fun h1 ↦ absurd h1 hμ1.ne) hr_asymp
      (abs_discreteFracPLapMid_sub_fracPLaplacianPV_one_dim_le hs₀ hs₁ hp1 hR0 hR1 hφ hbdd
        hlip hgrad) ⟨K, hK_pos, hK⟩
  refine ⟨hθ_pos, max C₁ C₂, lt_max_of_lt_left hC₁_pos, ?_⟩
  filter_upwards [hbd₁, hbd₂, Ioo_mem_nhdsGT zero_lt_one] with h h1 h2 ⟨hh0, _⟩
  intro x hx
  exact ⟨(h1 hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hh0.le _)),
    (h2 hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hh0.le _))⟩

end ScalingOrders

end Papers.arxiv_2303_02502

end
