module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chung-Han Hsieh, "On Data-Driven Drawdown Control with Restart Mechanism in Trading",
arXiv:2303.02613 (v1, submitted 2023-03-05; DOI: 10.1016/j.ifacol.2023.10.219),
https://arxiv.org/abs/2303.02613. Original paper copyright (c) 2023 Chung-Han Hsieh, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2303_02613.ModulationPolicy
public import Mathlib.Analysis.Convex.Basic

/-!
# Optimal Drawdown Control and Non-Convexity

Formalization of the optimal drawdown control problem, expected total return objective, existence of
maximizing gains on compact feasible sets (both general and cash-financed), fractional gain
shrinking, and a two-state non-convexity counterexample from Section 3.2 of Chung-Han Hsieh,
*On Data-Driven Drawdown Control with Restart Mechanism in Trading* (`arXiv:2303.02613v1`).

## Main declarations

- **Total return and expected total return**:
  - `Papers.arxiv_2303_02613.totalReturn`,
    `Papers.arxiv_2303_02613.totalReturn_zero`,
    `Papers.arxiv_2303_02613.totalReturn_eq_unit_value`,
    `Papers.arxiv_2303_02613.totalReturn_eq_prod`,
    `Papers.arxiv_2303_02613.totalReturn_pos`,
    `Papers.arxiv_2303_02613.totalReturn_le_pow`,
    `Papers.arxiv_2303_02613.expectedTotalReturn`,
    `Papers.arxiv_2303_02613.expectedTotalReturn_eq_unit_value`,
    `Papers.arxiv_2303_02613.expectedTotalReturn_eq_integral_prod`.
- **Measurability, continuity, and existence of optimal drawdown gains**:
  - `Papers.arxiv_2303_02613.cashFinancedGainSet`,
    `Papers.arxiv_2303_02613.isCompact_feasibleGainSet`,
    `Papers.arxiv_2303_02613.nonempty_feasibleGainSet`,
    `Papers.arxiv_2303_02613.isCompact_cashFinancedGainSet`,
    `Papers.arxiv_2303_02613.nonempty_cashFinancedGainSet`,
    `Papers.arxiv_2303_02613.measurable_modulationState`,
    `Papers.arxiv_2303_02613.measurable_modulationValue`,
    `Papers.arxiv_2303_02613.measurable_totalReturn`,
    `Papers.arxiv_2303_02613.aemeasurable_modulationState`,
    `Papers.arxiv_2303_02613.aemeasurable_modulationValue`,
    `Papers.arxiv_2303_02613.aemeasurable_totalReturn`,
    `Papers.arxiv_2303_02613.continuousOn_modulationState`,
    `Papers.arxiv_2303_02613.continuousOn_totalReturn`,
    `Papers.arxiv_2303_02613.integrable_totalReturn`,
    `Papers.arxiv_2303_02613.continuousOn_expectedTotalReturn`,
    `Papers.arxiv_2303_02613.exists_maximizer_expectedTotalReturn`,
    `Papers.arxiv_2303_02613.exists_maximizer_expectedTotalReturn_cashFinanced`,
    `Papers.arxiv_2303_02613.fractionalGain_mem_feasibleGainSet`,
    `Papers.arxiv_2303_02613.maxPercentageDrawdown_modulationValue_le_fractional`.
- **Non-convexity witness**:
  - `Papers.arxiv_2303_02613.exists_expectedTotalReturn_not_concaveOn_and_not_convexOn`.

## Source correspondence

- Section 3.2, Problem (2) (`IFAC_drawdown_restart_submitted_ver.tex:369-376`):
  `totalReturn`, `totalReturn_eq_prod`,
  `expectedTotalReturn`, `expectedTotalReturn_eq_integral_prod`,
  `exists_maximizer_expectedTotalReturn`, `exists_maximizer_expectedTotalReturn_cashFinanced`,
  `fractionalGain_mem_feasibleGainSet`, `maxPercentageDrawdown_modulationValue_le_fractional`.
- Section 3.2 (Remark 3.2, Non-Convexity):
  `exists_expectedTotalReturn_not_concaveOn_and_not_convexOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_02613

open MeasureTheory ProbabilityTheory

/-! ### Total return and expected total return -/

/-- Total return ratio `R_γ(N) = V(N) / V(0)` of the drawdown modulation trajectory up to terminal
stage `N`. -/
noncomputable def totalReturn (v₀ dmax : ℝ) (X rf γ : ℕ → ℝ) (N : ℕ) : ℝ :=
  modulationValue v₀ dmax X rf γ N / v₀

/-- Unfolding lemma for `totalReturn`. -/
theorem totalReturn_def (v₀ dmax : ℝ) (X rf γ : ℕ → ℝ) (N : ℕ) :
    totalReturn v₀ dmax X rf γ N = modulationValue v₀ dmax X rf γ N / v₀ :=
  (rfl)

@[simp, grind =]
theorem totalReturn_zero {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (dmax : ℝ) (X rf γ : ℕ → ℝ) :
    totalReturn v₀ dmax X rf γ 0 = 1 := by
  rw [totalReturn_def, modulationValue_zero, div_self hv₀]

/-- For strictly positive initial wealth `v₀ > 0`, `totalReturn` equals the unit-wealth trajectory
`modulationValue 1 dmax X rf γ N` and is therefore independent of `v₀`. -/
theorem totalReturn_eq_unit_value {v₀ : ℝ} (hv₀ : 0 < v₀) (dmax : ℝ) (X rf γ : ℕ → ℝ) (N : ℕ) :
    totalReturn v₀ dmax X rf γ N = modulationValue 1 dmax X rf γ N := by
  rw [totalReturn_def, modulationValue_eq_mul_one hv₀, mul_div_cancel_left₀ _ hv₀.ne']

/-- Closed-form product representation of `totalReturn` matching
`V(N) / V(0) = ∏_{k=0}^{N-1} [1 + r_f(k) + γ(k) M(k) (X(k) - r_f(k))]` when `v₀ ≠ 0`. -/
theorem totalReturn_eq_prod {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (dmax : ℝ) (X rf γ : ℕ → ℝ) (N : ℕ) :
    totalReturn v₀ dmax X rf γ N =
      ∏ k ∈ Finset.range N,
        (1 + rf k +
          γ k * drawdownModulator dmax (percentageDrawdown (modulationValue v₀ dmax X rf γ) k) *
            (X k - rf k)) := by
  rw [totalReturn_def, modulationValue_eq_mul_prod, mul_div_cancel_left₀ _ hv₀]

/-- Under the standing market assumptions and a feasible gain `γ ∈ feasibleGainSet`, the terminal
total return `totalReturn` is strictly positive. -/
theorem totalReturn_pos {v₀ Xmin Xmax dmax rfMin rfMax γ : ℝ} {X rf : ℕ → ℝ} {N : ℕ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrfMin : 0 ≤ rfMin) (hrfMax : rfMax < Xmax)
    (hγ : γ ∈ feasibleGainSet Xmin Xmax rfMin rfMax)
    (hX : ∀ k < N, X k ∈ Set.Icc Xmin Xmax) (hrf : ∀ k < N, rf k ∈ Set.Icc rfMin rfMax) :
    0 < totalReturn v₀ dmax X rf (fun _ ↦ γ) N := by
  have hmax := maxPercentageDrawdown_modulationValue_le hv₀ hXmin_lt hdmax hrfMin hrfMax hγ hX hrf
  have hdN : percentageDrawdown (modulationValue v₀ dmax X rf (fun _ ↦ γ)) N < 1 :=
    lt_of_le_of_lt (maxPercentageDrawdown_le_iff.mp hmax N le_rfl) hdmax.2
  have hVN := pos_of_percentageDrawdown_lt_one (by simpa using hv₀) hdN
  rw [totalReturn_def]
  exact div_pos hVN hv₀

private lemma one_add_rf_add_mod_mul_le {Xmin Xmax dmax rfMin rfMax γ x r d : ℝ}
    (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrfMin : 0 ≤ rfMin) (hrf_le : rfMin ≤ rfMax) (hrfMax : rfMax < Xmax)
    (hγ : γ ∈ feasibleGainSet Xmin Xmax rfMin rfMax)
    (hd : d ≤ dmax) (hd0 : 0 ≤ d)
    (hx : x ∈ Set.Icc Xmin Xmax) (hr : r ∈ Set.Icc rfMin rfMax) :
    0 ≤ 1 + r + γ * drawdownModulator dmax d * (x - r) ∧
      1 + r + γ * drawdownModulator dmax d * (x - r) ≤
        1 + rfMax + max (1 / (Xmax - rfMin)) (1 / (|Xmin| + rfMax)) * dmax * (Xmax - Xmin) := by
  have hd1 : d < 1 := lt_of_le_of_lt hd hdmax.2
  have hM0 : 0 ≤ drawdownModulator dmax d := drawdownModulator_nonneg hd hd1
  have hM_le : drawdownModulator dmax d ≤ dmax := drawdownModulator_le_self hd0 hd1 hdmax.2.le
  have hγ' : γ ∈ feasibleGainSetAt Xmin Xmax r :=
    feasibleGainSet_subset_feasibleGainSetAt hXmin_lt hrfMin hr.1 hr.2 hrfMax hγ
  rw [mem_feasibleGainSetAt_iff] at hγ'
  have hpos1 : 0 < Xmax - r := by linarith [hr.2, hrfMax]
  have hpos2 : 0 < |Xmin| + r := by rw [abs_of_neg hXmin_lt]; linarith [hrfMin, hr.1]
  have hr_nonneg : 0 ≤ r := hrfMin.trans hr.1
  have hM_lt : drawdownModulator dmax d < 1 := drawdownModulator_lt_one hdmax.2 hd1
  have hnonneg : 0 ≤ 1 + r + γ * drawdownModulator dmax d * (x - r) := by
    by_cases hxr : 0 ≤ x - r
    · by_cases hγ0 : 0 ≤ γ
      · have h1 : 0 ≤ γ * drawdownModulator dmax d * (x - r) :=
          mul_nonneg (mul_nonneg hγ0 hM0) hxr
        linarith
      · push Not at hγ0
        have h1 : -1 ≤ -((x - r) / (Xmax - r)) := by
          rw [neg_le_neg_iff, div_le_one hpos1]
          linarith [hx.2]
        have h2 : -1 / (Xmax - r) * (x - r) ≤ γ * (x - r) :=
          mul_le_mul_of_nonneg_right hγ'.1 hxr
        have h3 : -(drawdownModulator dmax d) ≤ γ * drawdownModulator dmax d * (x - r) := by
          calc
            -(drawdownModulator dmax d)
                ≤ drawdownModulator dmax d * (-1 / (Xmax - r) * (x - r)) := by
                  have hle : -1 ≤ -1 / (Xmax - r) * (x - r) := by
                    rw [neg_div, one_div, neg_mul]
                    simpa [div_eq_inv_mul, neg_mul] using h1
                  simpa [mul_neg, mul_one] using mul_le_mul_of_nonneg_left hle hM0
            _ ≤ drawdownModulator dmax d * (γ * (x - r)) :=
                mul_le_mul_of_nonneg_left h2 hM0
            _ = γ * drawdownModulator dmax d * (x - r) := by ring
        linarith
    · push Not at hxr
      by_cases hγ0 : 0 ≤ γ
      · have h1 : -1 ≤ 1 / (|Xmin| + r) * (x - r) := by
          rw [abs_of_neg hXmin_lt] at hpos2 ⊢
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos2]
          linarith [hx.1]
        have h2 : 1 / (|Xmin| + r) * (x - r) ≤ γ * (x - r) :=
          mul_le_mul_of_nonpos_right hγ'.2 hxr.le
        have h3 : -(drawdownModulator dmax d) ≤ γ * drawdownModulator dmax d * (x - r) := by
          have h4 : -1 ≤ γ * (x - r) := h1.trans h2
          calc
            -(drawdownModulator dmax d)
                = drawdownModulator dmax d * (-1) := by ring
            _ ≤ drawdownModulator dmax d * (γ * (x - r)) :=
                mul_le_mul_of_nonneg_left h4 hM0
            _ = γ * drawdownModulator dmax d * (x - r) := by ring
        linarith
      · push Not at hγ0
        have h1 : 0 ≤ γ * drawdownModulator dmax d * (x - r) :=
          mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hγ0.le hM0) hxr.le
        linarith
  have hC : |γ| ≤ max (1 / (Xmax - rfMin)) (1 / (|Xmin| + rfMax)) := by
    rw [mem_feasibleGainSet_iff] at hγ
    rw [abs_le]
    have hp1 : 0 < Xmax - rfMin := by linarith [hrf_le, hrfMax]
    have hp2 : 0 < |Xmin| + rfMax := by rw [abs_of_neg hXmin_lt]; linarith [hrfMin, hrf_le]
    constructor
    · have h1 : -(1 / (Xmax - rfMin)) ≤ γ := by simpa [neg_div] using hγ.1
      linarith [le_max_left (1 / (Xmax - rfMin)) (1 / (|Xmin| + rfMax))]
    · exact hγ.2.trans (le_max_right _ _)
  have hxr_abs : |x - r| ≤ Xmax - Xmin := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hr.1, hr.2, hrfMin, hrfMax]
  have hprod_le : γ * drawdownModulator dmax d * (x - r) ≤
      max (1 / (Xmax - rfMin)) (1 / (|Xmin| + rfMax)) * dmax * (Xmax - Xmin) := by
    calc
      γ * drawdownModulator dmax d * (x - r)
          ≤ |γ * drawdownModulator dmax d * (x - r)| := le_abs_self _
      _ = |γ| * drawdownModulator dmax d * |x - r| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hM0]
      _ ≤ max (1 / (Xmax - rfMin)) (1 / (|Xmin| + rfMax)) * dmax * (Xmax - Xmin) := by
          refine mul_le_mul (mul_le_mul hC hM_le hM0 ?_) hxr_abs (abs_nonneg _) ?_
          · exact le_max_of_le_left (div_nonneg zero_le_one (by linarith [hrf_le, hrfMax]))
          · exact mul_nonneg
              (le_max_of_le_left (div_nonneg zero_le_one (by linarith [hrf_le, hrfMax])))
              hdmax.1.le
  refine ⟨hnonneg, ?_⟩
  linarith [hr.2]

/-- Uniform polynomial upper bound on `totalReturn` over all feasible gains
`γ ∈ feasibleGainSet Xmin Xmax rfMin rfMax` and bounded trajectories. -/
theorem totalReturn_le_pow {v₀ Xmin Xmax dmax rfMin rfMax γ : ℝ} {X rf : ℕ → ℝ} {N : ℕ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrfMin : 0 ≤ rfMin) (hrf_le : rfMin ≤ rfMax) (hrfMax : rfMax < Xmax)
    (hγ : γ ∈ feasibleGainSet Xmin Xmax rfMin rfMax)
    (hX : ∀ k < N, X k ∈ Set.Icc Xmin Xmax) (hrf : ∀ k < N, rf k ∈ Set.Icc rfMin rfMax) :
    totalReturn v₀ dmax X rf (fun _ ↦ γ) N ≤
      (1 + rfMax + max (1 / (Xmax - rfMin)) (1 / (|Xmin| + rfMax)) * dmax * (Xmax - Xmin)) ^ N := by
  set B : ℝ := 1 + rfMax + max (1 / (Xmax - rfMin)) (1 / (|Xmin| + rfMax)) * dmax * (Xmax - Xmin)
  have hmax : ∀ k ≤ N,
      percentageDrawdown (modulationValue v₀ dmax X rf (fun _ ↦ γ)) k ≤ dmax := fun k hk ↦
    maxPercentageDrawdown_le_iff.mp
      (maxPercentageDrawdown_modulationValue_le hv₀ hXmin_lt hdmax hrfMin hrfMax hγ
        (fun j hj ↦ hX j (hj.trans_le hk)) (fun j hj ↦ hrf j (hj.trans_le hk)))
      k le_rfl
  rw [totalReturn_eq_prod hv₀.ne']
  calc
    ∏ k ∈ Finset.range N,
        (1 + rf k +
          γ * drawdownModulator dmax
            (percentageDrawdown (modulationValue v₀ dmax X rf (fun _ ↦ γ)) k) *
            (X k - rf k))
        ≤ ∏ _k ∈ Finset.range N, B := by
          refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) (fun k hk ↦ ?_)
          · have hkN : k < N := Finset.mem_range.mp hk
            have hdk : percentageDrawdown (modulationValue v₀ dmax X rf (fun _ ↦ γ)) k ≤ dmax :=
              hmax k hkN.le
            have hd0 : 0 ≤ percentageDrawdown (modulationValue v₀ dmax X rf (fun _ ↦ γ)) k :=
              percentageDrawdown_nonneg (by simpa using hv₀) k
            exact (one_add_rf_add_mod_mul_le hXmin_lt hdmax hrfMin hrf_le hrfMax hγ hdk hd0
              (hX k hkN) (hrf k hkN)).1
          · have hkN : k < N := Finset.mem_range.mp hk
            have hdk : percentageDrawdown (modulationValue v₀ dmax X rf (fun _ ↦ γ)) k ≤ dmax :=
              hmax k hkN.le
            have hd0 : 0 ≤ percentageDrawdown (modulationValue v₀ dmax X rf (fun _ ↦ γ)) k :=
              percentageDrawdown_nonneg (by simpa using hv₀) k
            exact (one_add_rf_add_mod_mul_le hXmin_lt hdmax hrfMin hrf_le hrfMax hγ hdk hd0
              (hX k hkN) (hrf k hkN)).2
    _ = B ^ N := by simp

/-- Expected total return objective `J(γ) = E[R_γ(N)]` of the drawdown modulation policy with
constant gain `γ` over horizon `N`. -/
noncomputable def expectedTotalReturn {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (v₀ dmax : ℝ) (X rf : ℕ → Ω → ℝ) (γ : ℝ) (N : ℕ) : ℝ :=
  ∫ ω, totalReturn v₀ dmax (X · ω) (rf · ω) (fun _ ↦ γ) N ∂P

/-- Unfolding lemma for `expectedTotalReturn`. -/
theorem expectedTotalReturn_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (v₀ dmax : ℝ) (X rf : ℕ → Ω → ℝ) (γ : ℝ) (N : ℕ) :
    expectedTotalReturn P v₀ dmax X rf γ N =
      ∫ ω, totalReturn v₀ dmax (X · ω) (rf · ω) (fun _ ↦ γ) N ∂P :=
  (rfl)

/-- For strictly positive initial wealth `v₀ > 0`, `expectedTotalReturn` is independent of `v₀`. -/
theorem expectedTotalReturn_eq_unit_value {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {v₀ : ℝ} (hv₀ : 0 < v₀) (dmax : ℝ) (X rf : ℕ → Ω → ℝ) (γ : ℝ) (N : ℕ) :
    expectedTotalReturn P v₀ dmax X rf γ N =
      expectedTotalReturn P 1 dmax X rf γ N := by
  simp only [expectedTotalReturn_def, totalReturn_eq_unit_value hv₀, totalReturn_def, div_one]

/-- Equivalent product form of the optimal drawdown control objective:
`J(γ) = E[∏_{k=0}^{N-1} (1 + r_f(k) + γ M(k) (X(k) - r_f(k)))]` when `v₀ ≠ 0`. -/
theorem expectedTotalReturn_eq_integral_prod {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (dmax : ℝ) (X rf : ℕ → Ω → ℝ) (γ : ℝ) (N : ℕ) :
    expectedTotalReturn P v₀ dmax X rf γ N =
      ∫ ω, ∏ k ∈ Finset.range N,
        (1 + rf k ω +
          γ * drawdownModulator dmax
            (percentageDrawdown (modulationValue v₀ dmax (X · ω) (rf · ω) (fun _ ↦ γ)) k) *
            (X k ω - rf k ω)) ∂P := by
  simp only [expectedTotalReturn_def, totalReturn_eq_prod hv₀]

/-! ### Compact feasible sets, measurability, continuity, and existence of optimal gains -/

/-- Cash-financed feasible gain interval `Γ ∩ [-1 / dmax, 1 / dmax]`. -/
noncomputable def cashFinancedGainSet (Xmin Xmax rfMin rfMax dmax : ℝ) : Set ℝ :=
  feasibleGainSet Xmin Xmax rfMin rfMax ∩ Set.Icc (-1 / dmax) (1 / dmax)

/-- Unfolding lemma for `cashFinancedGainSet`. -/
theorem cashFinancedGainSet_def (Xmin Xmax rfMin rfMax dmax : ℝ) :
    cashFinancedGainSet Xmin Xmax rfMin rfMax dmax =
      feasibleGainSet Xmin Xmax rfMin rfMax ∩ Set.Icc (-1 / dmax) (1 / dmax) :=
  (rfl)

/-- The uniform feasible gain set `feasibleGainSet` is compact. -/
theorem isCompact_feasibleGainSet (Xmin Xmax rfMin rfMax : ℝ) :
    IsCompact (feasibleGainSet Xmin Xmax rfMin rfMax) := by
  rw [feasibleGainSet_def]
  exact isCompact_Icc

/-- Zero belongs to `feasibleGainSet` whenever `Xmin < 0` and `0 ≤ rfMin ≤ rfMax < Xmax`. -/
theorem zero_mem_feasibleGainSet {Xmin Xmax rfMin rfMax : ℝ}
    (hXmin_lt : Xmin < 0) (hrfMin : 0 ≤ rfMin) (hrf_le : rfMin ≤ rfMax) (hrfMax : rfMax < Xmax) :
    (0 : ℝ) ∈ feasibleGainSet Xmin Xmax rfMin rfMax := by
  rw [mem_feasibleGainSet_iff, neg_div]
  refine ⟨neg_nonpos.mpr (div_nonneg zero_le_one (by linarith)),
    div_nonneg zero_le_one (by rw [abs_of_neg hXmin_lt]; linarith)⟩

/-- `feasibleGainSet` is nonempty whenever `Xmin < 0` and `0 ≤ rfMin ≤ rfMax < Xmax`. -/
theorem nonempty_feasibleGainSet {Xmin Xmax rfMin rfMax : ℝ}
    (hXmin_lt : Xmin < 0) (hrfMin : 0 ≤ rfMin) (hrf_le : rfMin ≤ rfMax) (hrfMax : rfMax < Xmax) :
    (feasibleGainSet Xmin Xmax rfMin rfMax).Nonempty :=
  ⟨0, zero_mem_feasibleGainSet hXmin_lt hrfMin hrf_le hrfMax⟩

/-- `cashFinancedGainSet` is compact. -/
theorem isCompact_cashFinancedGainSet (Xmin Xmax rfMin rfMax dmax : ℝ) :
    IsCompact (cashFinancedGainSet Xmin Xmax rfMin rfMax dmax) := by
  rw [cashFinancedGainSet_def, feasibleGainSet_def]
  exact isCompact_Icc.inter isCompact_Icc

/-- `cashFinancedGainSet` is nonempty whenever `Xmin < 0`, `0 ≤ rfMin ≤ rfMax < Xmax`, and
`0 < dmax`. -/
theorem nonempty_cashFinancedGainSet {Xmin Xmax rfMin rfMax dmax : ℝ}
    (hXmin_lt : Xmin < 0) (hrfMin : 0 ≤ rfMin) (hrf_le : rfMin ≤ rfMax) (hrfMax : rfMax < Xmax)
    (hdmax : 0 < dmax) :
    (cashFinancedGainSet Xmin Xmax rfMin rfMax dmax).Nonempty := by
  refine ⟨0, zero_mem_feasibleGainSet hXmin_lt hrfMin hrf_le hrfMax, ?_⟩
  rw [Set.mem_Icc, neg_div]
  exact ⟨neg_nonpos.mpr (div_nonneg zero_le_one hdmax.le), div_nonneg zero_le_one hdmax.le⟩

/-- Measurability of `modulationState` at stage `k` when `X j` and `rf j` are measurable for all
`j < k`. -/
theorem measurable_modulationState {Ω : Type*} [MeasurableSpace Ω] {v₀ dmax : ℝ}
    {X rf : ℕ → Ω → ℝ} {γ : ℕ → ℝ} {k : ℕ}
    (hX : ∀ j < k, Measurable (X j)) (hrf : ∀ j < k, Measurable (rf j)) :
    Measurable (fun ω ↦ modulationState v₀ dmax (X · ω) (rf · ω) γ k) := by
  induction k with
  | zero => simp [modulationState_zero]
  | succ k ih =>
    have hlt : ∀ {j}, j < k → j < k + 1 := Nat.lt_succ_of_lt
    have hprev := ih (fun j hj ↦ hX j (hlt hj)) (fun j hj ↦ hrf j (hlt hj))
    have hv : Measurable (fun ω ↦ (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1) :=
      measurable_fst.comp hprev
    have hm : Measurable (fun ω ↦ (modulationState v₀ dmax (X · ω) (rf · ω) γ k).2) :=
      measurable_snd.comp hprev
    have hd : Measurable (fun ω ↦
        ((modulationState v₀ dmax (X · ω) (rf · ω) γ k).2 -
          (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1) /
        (modulationState v₀ dmax (X · ω) (rf · ω) γ k).2) :=
      (hm.sub hv).div hm
    have hM : Measurable (fun ω ↦
        drawdownModulator dmax
          (((modulationState v₀ dmax (X · ω) (rf · ω) γ k).2 -
            (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1) /
          (modulationState v₀ dmax (X · ω) (rf · ω) γ k).2)) := by
      simp only [drawdownModulator_def]
      exact (measurable_const.sub hd).div (measurable_const.sub hd)
    have hu : Measurable (fun ω ↦
        γ k *
          drawdownModulator dmax
            (((modulationState v₀ dmax (X · ω) (rf · ω) γ k).2 -
              (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1) /
            (modulationState v₀ dmax (X · ω) (rf · ω) γ k).2) *
          (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1) :=
      (measurable_const.mul hM).mul hv
    have hv' : Measurable (fun ω ↦
        (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1 +
          (γ k *
            drawdownModulator dmax
              (((modulationState v₀ dmax (X · ω) (rf · ω) γ k).2 -
                (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1) /
              (modulationState v₀ dmax (X · ω) (rf · ω) γ k).2) *
            (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1) * X k ω +
          ((modulationState v₀ dmax (X · ω) (rf · ω) γ k).1 -
            γ k *
              drawdownModulator dmax
                (((modulationState v₀ dmax (X · ω) (rf · ω) γ k).2 -
                  (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1) /
                (modulationState v₀ dmax (X · ω) (rf · ω) γ k).2) *
              (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1) * rf k ω) :=
      (hv.add (hu.mul (hX k (Nat.lt_succ_self k)))).add
        ((hv.sub hu).mul (hrf k (Nat.lt_succ_self k)))
    simpa only [modulationState_succ] using hv'.prodMk (hm.max hv')

/-- Measurability of `modulationValue` at stage `k`. -/
theorem measurable_modulationValue {Ω : Type*} [MeasurableSpace Ω] {v₀ dmax : ℝ}
    {X rf : ℕ → Ω → ℝ} {γ : ℕ → ℝ} {k : ℕ}
    (hX : ∀ j < k, Measurable (X j)) (hrf : ∀ j < k, Measurable (rf j)) :
    Measurable (fun ω ↦ modulationValue v₀ dmax (X · ω) (rf · ω) γ k) := by
  simp only [modulationValue_def]
  exact measurable_fst.comp (measurable_modulationState hX hrf)

/-- Measurability of `totalReturn` at stage `N`. -/
theorem measurable_totalReturn {Ω : Type*} [MeasurableSpace Ω] {v₀ dmax : ℝ}
    {X rf : ℕ → Ω → ℝ} {γ : ℕ → ℝ} {N : ℕ}
    (hX : ∀ j < N, Measurable (X j)) (hrf : ∀ j < N, Measurable (rf j)) :
    Measurable (fun ω ↦ totalReturn v₀ dmax (X · ω) (rf · ω) γ N) :=
  (measurable_modulationValue hX hrf).div_const v₀

/-- Almost-everywhere measurability of `modulationState` at stage `k` when `X j` and `rf j` are
almost-everywhere measurable for all `j < k`. -/
theorem aemeasurable_modulationState {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v₀ dmax : ℝ}
    {X rf : ℕ → Ω → ℝ} {γ : ℕ → ℝ} {k : ℕ}
    (hX : ∀ j < k, AEMeasurable (X j) P) (hrf : ∀ j < k, AEMeasurable (rf j) P) :
    AEMeasurable (fun ω ↦ modulationState v₀ dmax (X · ω) (rf · ω) γ k) P := by
  induction k with
  | zero => simp [modulationState_zero, aemeasurable_const]
  | succ k ih =>
    have hlt : ∀ {j}, j < k → j < k + 1 := Nat.lt_succ_of_lt
    have hprev := ih (fun j hj ↦ hX j (hlt hj)) (fun j hj ↦ hrf j (hlt hj))
    have hv : AEMeasurable (fun ω ↦ (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1) P :=
      hprev.fst
    have hm : AEMeasurable (fun ω ↦ (modulationState v₀ dmax (X · ω) (rf · ω) γ k).2) P :=
      hprev.snd
    have hd : AEMeasurable (fun ω ↦
        ((modulationState v₀ dmax (X · ω) (rf · ω) γ k).2 -
          (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1) /
        (modulationState v₀ dmax (X · ω) (rf · ω) γ k).2) P :=
      (hm.sub hv).div hm
    have hM : AEMeasurable (fun ω ↦
        drawdownModulator dmax
          (((modulationState v₀ dmax (X · ω) (rf · ω) γ k).2 -
            (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1) /
          (modulationState v₀ dmax (X · ω) (rf · ω) γ k).2)) P := by
      simp only [drawdownModulator_def]
      exact (hd.const_sub dmax).div (hd.const_sub 1)
    have hu : AEMeasurable (fun ω ↦
        γ k *
          drawdownModulator dmax
            (((modulationState v₀ dmax (X · ω) (rf · ω) γ k).2 -
              (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1) /
            (modulationState v₀ dmax (X · ω) (rf · ω) γ k).2) *
          (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1) P :=
      (hM.const_mul (γ k)).mul hv
    have hv' : AEMeasurable (fun ω ↦
        (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1 +
          (γ k *
            drawdownModulator dmax
              (((modulationState v₀ dmax (X · ω) (rf · ω) γ k).2 -
                (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1) /
              (modulationState v₀ dmax (X · ω) (rf · ω) γ k).2) *
            (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1) * X k ω +
          ((modulationState v₀ dmax (X · ω) (rf · ω) γ k).1 -
            γ k *
              drawdownModulator dmax
                (((modulationState v₀ dmax (X · ω) (rf · ω) γ k).2 -
                  (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1) /
                (modulationState v₀ dmax (X · ω) (rf · ω) γ k).2) *
              (modulationState v₀ dmax (X · ω) (rf · ω) γ k).1) * rf k ω) P :=
      (hv.add (hu.mul (hX k (Nat.lt_succ_self k)))).add
        ((hv.sub hu).mul (hrf k (Nat.lt_succ_self k)))
    simpa only [modulationState_succ] using hv'.prodMk (hm.max hv')

/-- Almost-everywhere measurability of `modulationValue` at stage `k`. -/
theorem aemeasurable_modulationValue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v₀ dmax : ℝ}
    {X rf : ℕ → Ω → ℝ} {γ : ℕ → ℝ} {k : ℕ}
    (hX : ∀ j < k, AEMeasurable (X j) P) (hrf : ∀ j < k, AEMeasurable (rf j) P) :
    AEMeasurable (fun ω ↦ modulationValue v₀ dmax (X · ω) (rf · ω) γ k) P := by
  simp only [modulationValue_def]
  exact (aemeasurable_modulationState hX hrf).fst

/-- Almost-everywhere measurability of `totalReturn` at stage `N`. -/
theorem aemeasurable_totalReturn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v₀ dmax : ℝ}
    {X rf : ℕ → Ω → ℝ} {γ : ℕ → ℝ} {N : ℕ}
    (hX : ∀ j < N, AEMeasurable (X j) P) (hrf : ∀ j < N, AEMeasurable (rf j) P) :
    AEMeasurable (fun ω ↦ totalReturn v₀ dmax (X · ω) (rf · ω) γ N) P :=
  (aemeasurable_modulationValue hX hrf).div_const v₀

/-- Continuity of `γ ↦ modulationState v₀ dmax X rf (fun _ ↦ γ) k` on `feasibleGainSet` along
any bounded path `(X, rf)`. -/
theorem continuousOn_modulationState {v₀ Xmin Xmax dmax rfMin rfMax : ℝ}
    {X rf : ℕ → ℝ} {k : ℕ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrfMin : 0 ≤ rfMin) (hrfMax : rfMax < Xmax)
    (hX : ∀ j < k, X j ∈ Set.Icc Xmin Xmax) (hrf : ∀ j < k, rf j ∈ Set.Icc rfMin rfMax) :
    ContinuousOn (fun γ ↦ modulationState v₀ dmax X rf (fun _ ↦ γ) k)
      (feasibleGainSet Xmin Xmax rfMin rfMax) := by
  induction k with
  | zero =>
    simp only [modulationState_zero]
    exact continuousOn_const
  | succ k ih =>
    have hlt : ∀ {j}, j < k → j < k + 1 := Nat.lt_succ_of_lt
    have hprev := ih (fun j hj ↦ hX j (hlt hj)) (fun j hj ↦ hrf j (hlt hj))
    have hv : ContinuousOn (fun γ ↦ (modulationState v₀ dmax X rf (fun _ ↦ γ) k).1)
        (feasibleGainSet Xmin Xmax rfMin rfMax) :=
      continuous_fst.continuousOn.comp hprev (Set.mapsTo_univ _ _)
    have hm : ContinuousOn (fun γ ↦ (modulationState v₀ dmax X rf (fun _ ↦ γ) k).2)
        (feasibleGainSet Xmin Xmax rfMin rfMax) :=
      continuous_snd.continuousOn.comp hprev (Set.mapsTo_univ _ _)
    have hm_ne : ∀ γ ∈ feasibleGainSet Xmin Xmax rfMin rfMax,
        (modulationState v₀ dmax X rf (fun _ ↦ γ) k).2 ≠ 0 := by
      intro γ _
      rw [modulationState_snd_eq_runningMax]
      exact (runningMax_pos (by simpa using hv₀) k).ne'
    have hd : ContinuousOn (fun γ ↦
        ((modulationState v₀ dmax X rf (fun _ ↦ γ) k).2 -
          (modulationState v₀ dmax X rf (fun _ ↦ γ) k).1) /
        (modulationState v₀ dmax X rf (fun _ ↦ γ) k).2)
        (feasibleGainSet Xmin Xmax rfMin rfMax) :=
      (hm.sub hv).div hm hm_ne
    have h1d_ne : ∀ γ ∈ feasibleGainSet Xmin Xmax rfMin rfMax,
        1 - ((modulationState v₀ dmax X rf (fun _ ↦ γ) k).2 -
          (modulationState v₀ dmax X rf (fun _ ↦ γ) k).1) /
        (modulationState v₀ dmax X rf (fun _ ↦ γ) k).2 ≠ 0 := by
      intro γ hγ
      rw [modulationState_snd_eq_runningMax, ← modulationValue_def, ← percentageDrawdown_def]
      have hmax := maxPercentageDrawdown_modulationValue_le hv₀ hXmin_lt hdmax hrfMin hrfMax hγ
        (fun j hj ↦ hX j (hlt hj)) (fun j hj ↦ hrf j (hlt hj))
      have hd1 : percentageDrawdown (modulationValue v₀ dmax X rf (fun _ ↦ γ)) k < 1 :=
        lt_of_le_of_lt (maxPercentageDrawdown_le_iff.mp hmax k le_rfl) hdmax.2
      exact sub_ne_zero.mpr hd1.ne'
    have hM : ContinuousOn (fun γ ↦
        drawdownModulator dmax
          (((modulationState v₀ dmax X rf (fun _ ↦ γ) k).2 -
            (modulationState v₀ dmax X rf (fun _ ↦ γ) k).1) /
          (modulationState v₀ dmax X rf (fun _ ↦ γ) k).2))
        (feasibleGainSet Xmin Xmax rfMin rfMax) := by
      simp only [drawdownModulator_def]
      exact (continuousOn_const.sub hd).div (continuousOn_const.sub hd) h1d_ne
    have hu : ContinuousOn (fun γ ↦
        γ *
          drawdownModulator dmax
            (((modulationState v₀ dmax X rf (fun _ ↦ γ) k).2 -
              (modulationState v₀ dmax X rf (fun _ ↦ γ) k).1) /
            (modulationState v₀ dmax X rf (fun _ ↦ γ) k).2) *
          (modulationState v₀ dmax X rf (fun _ ↦ γ) k).1)
        (feasibleGainSet Xmin Xmax rfMin rfMax) :=
      (continuousOn_id.mul hM).mul hv
    have hv' : ContinuousOn (fun γ ↦
        (modulationState v₀ dmax X rf (fun _ ↦ γ) k).1 +
          (γ *
            drawdownModulator dmax
              (((modulationState v₀ dmax X rf (fun _ ↦ γ) k).2 -
                (modulationState v₀ dmax X rf (fun _ ↦ γ) k).1) /
              (modulationState v₀ dmax X rf (fun _ ↦ γ) k).2) *
            (modulationState v₀ dmax X rf (fun _ ↦ γ) k).1) * X k +
          ((modulationState v₀ dmax X rf (fun _ ↦ γ) k).1 -
            γ *
              drawdownModulator dmax
                (((modulationState v₀ dmax X rf (fun _ ↦ γ) k).2 -
                  (modulationState v₀ dmax X rf (fun _ ↦ γ) k).1) /
                (modulationState v₀ dmax X rf (fun _ ↦ γ) k).2) *
              (modulationState v₀ dmax X rf (fun _ ↦ γ) k).1) * rf k)
        (feasibleGainSet Xmin Xmax rfMin rfMax) :=
      (hv.add (hu.mul continuousOn_const)).add ((hv.sub hu).mul continuousOn_const)
    simpa only [modulationState_succ] using
      hv'.prodMk (by simpa only [Function.comp_def] using
        continuous_sup.comp_continuousOn (hm.prodMk hv'))

/-- Continuity of `γ ↦ totalReturn v₀ dmax X rf (fun _ ↦ γ) N` on `feasibleGainSet` along any
bounded path `(X, rf)`. -/
theorem continuousOn_totalReturn {v₀ Xmin Xmax dmax rfMin rfMax : ℝ} {X rf : ℕ → ℝ} {N : ℕ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrfMin : 0 ≤ rfMin) (hrfMax : rfMax < Xmax)
    (hX : ∀ j < N, X j ∈ Set.Icc Xmin Xmax) (hrf : ∀ j < N, rf j ∈ Set.Icc rfMin rfMax) :
    ContinuousOn (fun γ ↦ totalReturn v₀ dmax X rf (fun _ ↦ γ) N)
      (feasibleGainSet Xmin Xmax rfMin rfMax) := by
  simp only [totalReturn_def, modulationValue_def]
  exact (continuous_fst.continuousOn.comp
    (continuousOn_modulationState hv₀ hXmin_lt hdmax hrfMin hrfMax hX hrf)
    (Set.mapsTo_univ _ _)).div_const v₀

/-- Integrability of `totalReturn` on a finite-measure space under almost-everywhere measurable
and almost-surely bounded returns and interest rates. -/
theorem integrable_totalReturn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {v₀ Xmin Xmax dmax rfMin rfMax γ : ℝ} {X rf : ℕ → Ω → ℝ} {N : ℕ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrfMin : 0 ≤ rfMin) (hrf_le : rfMin ≤ rfMax) (hrfMax : rfMax < Xmax)
    (hγ : γ ∈ feasibleGainSet Xmin Xmax rfMin rfMax)
    (hX_meas : ∀ j < N, AEMeasurable (X j) P) (hrf_meas : ∀ j < N, AEMeasurable (rf j) P)
    (hX : ∀ᵐ ω ∂P, ∀ j < N, X j ω ∈ Set.Icc Xmin Xmax)
    (hrf : ∀ᵐ ω ∂P, ∀ j < N, rf j ω ∈ Set.Icc rfMin rfMax) :
    Integrable (fun ω ↦ totalReturn v₀ dmax (X · ω) (rf · ω) (fun _ ↦ γ) N) P := by
  set B : ℝ :=
    1 + rfMax + max (1 / (Xmax - rfMin)) (1 / (|Xmin| + rfMax)) * dmax * (Xmax - Xmin)
  refine Integrable.of_bound (aemeasurable_totalReturn hX_meas hrf_meas).aestronglyMeasurable
    (B ^ N) ?_
  filter_upwards [hX, hrf] with ω hXω hrfω
  have hpos := totalReturn_pos hv₀ hXmin_lt hdmax hrfMin hrfMax hγ hXω hrfω
  have hle := totalReturn_le_pow hv₀ hXmin_lt hdmax hrfMin hrf_le hrfMax hγ hXω hrfω
  rw [Real.norm_eq_abs, abs_of_pos hpos]
  exact hle

/-- Continuity of the expected total return `γ ↦ expectedTotalReturn P v₀ dmax X rf γ N` on
`feasibleGainSet`, proved via dominated convergence under almost-sure market bounds. -/
theorem continuousOn_expectedTotalReturn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {v₀ Xmin Xmax dmax rfMin rfMax : ℝ} {X rf : ℕ → Ω → ℝ} {N : ℕ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrfMin : 0 ≤ rfMin) (hrf_le : rfMin ≤ rfMax) (hrfMax : rfMax < Xmax)
    (hX_meas : ∀ j < N, AEMeasurable (X j) P) (hrf_meas : ∀ j < N, AEMeasurable (rf j) P)
    (hX : ∀ᵐ ω ∂P, ∀ j < N, X j ω ∈ Set.Icc Xmin Xmax)
    (hrf : ∀ᵐ ω ∂P, ∀ j < N, rf j ω ∈ Set.Icc rfMin rfMax) :
    ContinuousOn (fun γ ↦ expectedTotalReturn P v₀ dmax X rf γ N)
      (feasibleGainSet Xmin Xmax rfMin rfMax) := by
  set B : ℝ :=
    1 + rfMax + max (1 / (Xmax - rfMin)) (1 / (|Xmin| + rfMax)) * dmax * (Xmax - Xmin)
  refine continuousOn_of_dominated (bound := fun _ ↦ B ^ N) ?_ ?_ (integrable_const (B ^ N)) ?_
  · intro _ _
    exact (aemeasurable_totalReturn hX_meas hrf_meas).aestronglyMeasurable
  · intro γ hγ
    filter_upwards [hX, hrf] with ω hXω hrfω
    have hpos := totalReturn_pos hv₀ hXmin_lt hdmax hrfMin hrfMax hγ hXω hrfω
    have hle := totalReturn_le_pow hv₀ hXmin_lt hdmax hrfMin hrf_le hrfMax hγ hXω hrfω
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    exact hle
  · filter_upwards [hX, hrf] with ω hXω hrfω
    exact continuousOn_totalReturn hv₀ hXmin_lt hdmax hrfMin hrfMax hXω hrfω

/-- Existence of a maximizer `γ_star ∈ feasibleGainSet Xmin Xmax rfMin rfMax` for the optimal
drawdown control problem `max_{γ ∈ Γ} E[R_γ(N)]` under almost-sure market bounds. -/
theorem exists_maximizer_expectedTotalReturn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {v₀ Xmin Xmax dmax rfMin rfMax : ℝ} {X rf : ℕ → Ω → ℝ} {N : ℕ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrfMin : 0 ≤ rfMin) (hrf_le : rfMin ≤ rfMax) (hrfMax : rfMax < Xmax)
    (hX_meas : ∀ j < N, AEMeasurable (X j) P) (hrf_meas : ∀ j < N, AEMeasurable (rf j) P)
    (hX : ∀ᵐ ω ∂P, ∀ j < N, X j ω ∈ Set.Icc Xmin Xmax)
    (hrf : ∀ᵐ ω ∂P, ∀ j < N, rf j ω ∈ Set.Icc rfMin rfMax) :
    ∃ γ_star ∈ feasibleGainSet Xmin Xmax rfMin rfMax,
      IsMaxOn (fun γ ↦ expectedTotalReturn P v₀ dmax X rf γ N)
        (feasibleGainSet Xmin Xmax rfMin rfMax) γ_star :=
  (isCompact_feasibleGainSet Xmin Xmax rfMin rfMax).exists_isMaxOn
    (nonempty_feasibleGainSet hXmin_lt hrfMin hrf_le hrfMax)
    (continuousOn_expectedTotalReturn hv₀ hXmin_lt hdmax hrfMin hrf_le hrfMax
      hX_meas hrf_meas hX hrf)

/-- Existence of a maximizer `γ_star ∈ cashFinancedGainSet Xmin Xmax rfMin rfMax dmax` under the
cash-financing restriction `|u(k)| ≤ V(k)` and almost-sure market bounds. -/
theorem exists_maximizer_expectedTotalReturn_cashFinanced {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {v₀ Xmin Xmax dmax rfMin rfMax : ℝ} {X rf : ℕ → Ω → ℝ}
    {N : ℕ} (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrfMin : 0 ≤ rfMin) (hrf_le : rfMin ≤ rfMax) (hrfMax : rfMax < Xmax)
    (hX_meas : ∀ j < N, AEMeasurable (X j) P) (hrf_meas : ∀ j < N, AEMeasurable (rf j) P)
    (hX : ∀ᵐ ω ∂P, ∀ j < N, X j ω ∈ Set.Icc Xmin Xmax)
    (hrf : ∀ᵐ ω ∂P, ∀ j < N, rf j ω ∈ Set.Icc rfMin rfMax) :
    ∃ γ_star ∈ cashFinancedGainSet Xmin Xmax rfMin rfMax dmax,
      IsMaxOn (fun γ ↦ expectedTotalReturn P v₀ dmax X rf γ N)
        (cashFinancedGainSet Xmin Xmax rfMin rfMax dmax) γ_star :=
  (isCompact_cashFinancedGainSet Xmin Xmax rfMin rfMax dmax).exists_isMaxOn
    (nonempty_cashFinancedGainSet hXmin_lt hrfMin hrf_le hrfMax hdmax.1)
    ((continuousOn_expectedTotalReturn hv₀ hXmin_lt hdmax hrfMin hrf_le hrfMax
      hX_meas hrf_meas hX hrf).mono Set.inter_subset_left)

/-- Shrinking any feasible gain `γ_star ∈ feasibleGainSet Xmin Xmax rfMin rfMax` by a fraction
`α ∈ (0, 1]` preserves membership in `feasibleGainSet`. -/
theorem fractionalGain_mem_feasibleGainSet {Xmin Xmax rfMin rfMax γ_star α : ℝ}
    (hXmin_lt : Xmin < 0) (hrfMin : 0 ≤ rfMin) (hrf_le : rfMin ≤ rfMax) (hrfMax : rfMax < Xmax)
    (hγ : γ_star ∈ feasibleGainSet Xmin Xmax rfMin rfMax) (hα : α ∈ Set.Ioc 0 1) :
    α * γ_star ∈ feasibleGainSet Xmin Xmax rfMin rfMax := by
  rw [mem_feasibleGainSet_iff] at hγ ⊢
  have hlo : -1 / (Xmax - rfMin) ≤ 0 := by
    rw [neg_div]
    exact neg_nonpos.mpr (div_nonneg zero_le_one (by linarith))
  have hhi : 0 ≤ 1 / (|Xmin| + rfMax) :=
    div_nonneg zero_le_one (by rw [abs_of_neg hXmin_lt]; linarith)
  by_cases hγ0 : 0 ≤ γ_star
  · exact ⟨hlo.trans (mul_nonneg hα.1.le hγ0), (mul_le_of_le_one_left hγ0 hα.2).trans hγ.2⟩
  · push Not at hγ0
    exact ⟨hγ.1.trans (by simpa using mul_le_mul_of_nonpos_right hα.2 hγ0.le),
      (mul_nonpos_of_nonneg_of_nonpos hα.1.le hγ0.le).trans hhi⟩

/-- Maximum percentage drawdown protection under fractional gain shrinking `α * γ_star` for
`α ∈ (0, 1]`. -/
theorem maxPercentageDrawdown_modulationValue_le_fractional
    {v₀ Xmin Xmax dmax rfMin rfMax γ_star α : ℝ} {X rf : ℕ → ℝ} {N : ℕ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrfMin : 0 ≤ rfMin) (hrf_le : rfMin ≤ rfMax) (hrfMax : rfMax < Xmax)
    (hγ : γ_star ∈ feasibleGainSet Xmin Xmax rfMin rfMax) (hα : α ∈ Set.Ioc 0 1)
    (hX : ∀ k < N, X k ∈ Set.Icc Xmin Xmax) (hrf : ∀ k < N, rf k ∈ Set.Icc rfMin rfMax) :
    maxPercentageDrawdown (modulationValue v₀ dmax X rf (fun _ ↦ α * γ_star)) N ≤ dmax :=
  maxPercentageDrawdown_modulationValue_le hv₀ hXmin_lt hdmax hrfMin hrfMax
    (fractionalGain_mem_feasibleGainSet hXmin_lt hrfMin hrf_le hrfMax hγ hα) hX hrf

/-! ### Non-convexity of the optimal drawdown control objective -/

private lemma bool_two_stage_values :
    let X1 : ℕ → ℝ := fun _ ↦ 1
    let X2 : ℕ → ℝ := fun | 0 => -1 / 2 | _ + 1 => 1
    let rf : ℕ → ℝ := fun _ ↦ 0
    (totalReturn 1 (1 / 2) X1 rf (fun _ ↦ -1) 2 = 1 / 2 ∧
     totalReturn 1 (1 / 2) X1 rf (fun _ ↦ 0) 2 = 1 ∧
     totalReturn 1 (1 / 2) X1 rf (fun _ ↦ 1) 2 = 9 / 4 ∧
     totalReturn 1 (1 / 2) X1 rf (fun _ ↦ 2) 2 = 4) ∧
    (totalReturn 1 (1 / 2) X2 rf (fun _ ↦ -1) 2 = 5 / 8 ∧
     totalReturn 1 (1 / 2) X2 rf (fun _ ↦ 0) 2 = 1 ∧
     totalReturn 1 (1 / 2) X2 rf (fun _ ↦ 1) 2 = 1 ∧
     totalReturn 1 (1 / 2) X2 rf (fun _ ↦ 2) 2 = 1 / 2) := by
  intro X1 X2 rf
  have hV1 : ∀ γ : ℝ,
      modulationValue 1 (1 / 2) X1 rf (fun _ ↦ γ) 1 = 1 + γ / 2 := fun γ ↦ by
    rw [modulationValue_succ_eq_mul,
      percentageDrawdown_zero (by rw [modulationValue_zero]; exact one_ne_zero),
      drawdownModulator_zero, modulationValue_zero]
    simp only [X1, rf]
    ring
  have h1_neg1 : totalReturn 1 (1 / 2) X1 rf (fun _ ↦ -1) 2 = 1 / 2 := by
    have hV1val : modulationValue 1 (1 / 2) X1 rf (fun _ ↦ -1) 1 = 1 / 2 := by
      rw [hV1]; norm_num
    have hd1 : percentageDrawdown (modulationValue 1 (1 / 2) X1 rf (fun _ ↦ -1)) 1 = 1 / 2 := by
      rw [percentageDrawdown_def, runningMax_succ, runningMax_zero, modulationValue_zero, hV1val]
      norm_num
    rw [totalReturn_def, modulationValue_succ_eq_mul, hd1, drawdownModulator_self (by norm_num),
      hV1val]
    norm_num [rf]
  have h1_zero : totalReturn 1 (1 / 2) X1 rf (fun _ ↦ 0) 2 = 1 := by
    rw [totalReturn_def, modulationValue_succ_eq_mul, hV1]
    norm_num [rf]
  have h1_one : totalReturn 1 (1 / 2) X1 rf (fun _ ↦ 1) 2 = 9 / 4 := by
    have hV1val : modulationValue 1 (1 / 2) X1 rf (fun _ ↦ 1) 1 = 3 / 2 := by
      rw [hV1]; norm_num
    have hd1 : percentageDrawdown (modulationValue 1 (1 / 2) X1 rf (fun _ ↦ 1)) 1 = 0 := by
      rw [percentageDrawdown_def, runningMax_succ, runningMax_zero, modulationValue_zero, hV1val]
      norm_num
    rw [totalReturn_def, modulationValue_succ_eq_mul, hd1, drawdownModulator_zero, hV1val]
    norm_num [X1, rf]
  have h1_two : totalReturn 1 (1 / 2) X1 rf (fun _ ↦ 2) 2 = 4 := by
    have hV1val : modulationValue 1 (1 / 2) X1 rf (fun _ ↦ 2) 1 = 2 := by
      rw [hV1]; norm_num
    have hd1 : percentageDrawdown (modulationValue 1 (1 / 2) X1 rf (fun _ ↦ 2)) 1 = 0 := by
      rw [percentageDrawdown_def, runningMax_succ, runningMax_zero, modulationValue_zero, hV1val]
      norm_num
    rw [totalReturn_def, modulationValue_succ_eq_mul, hd1, drawdownModulator_zero, hV1val]
    norm_num [X1, rf]
  have hV2 : ∀ γ : ℝ,
      modulationValue 1 (1 / 2) X2 rf (fun _ ↦ γ) 1 = 1 - γ / 4 := fun γ ↦ by
    rw [modulationValue_succ_eq_mul,
      percentageDrawdown_zero (by rw [modulationValue_zero]; exact one_ne_zero),
      drawdownModulator_zero, modulationValue_zero]
    have hX20 : X2 0 = -1 / 2 := rfl
    rw [hX20]
    simp only [rf]
    ring
  have h2_neg1 : totalReturn 1 (1 / 2) X2 rf (fun _ ↦ -1) 2 = 5 / 8 := by
    have hV2val : modulationValue 1 (1 / 2) X2 rf (fun _ ↦ -1) 1 = 5 / 4 := by
      rw [hV2]; norm_num
    have hd1 : percentageDrawdown (modulationValue 1 (1 / 2) X2 rf (fun _ ↦ -1)) 1 = 0 := by
      rw [percentageDrawdown_def, runningMax_succ, runningMax_zero, modulationValue_zero, hV2val]
      norm_num
    rw [totalReturn_def, modulationValue_succ_eq_mul, hd1, drawdownModulator_zero, hV2val]
    have hX21 : X2 1 = 1 := rfl
    rw [hX21]
    norm_num [rf]
  have h2_zero : totalReturn 1 (1 / 2) X2 rf (fun _ ↦ 0) 2 = 1 := by
    rw [totalReturn_def, modulationValue_succ_eq_mul, hV2]
    norm_num [rf]
  have h2_one : totalReturn 1 (1 / 2) X2 rf (fun _ ↦ 1) 2 = 1 := by
    have hV2val : modulationValue 1 (1 / 2) X2 rf (fun _ ↦ 1) 1 = 3 / 4 := by
      rw [hV2]; norm_num
    have hd1 : percentageDrawdown (modulationValue 1 (1 / 2) X2 rf (fun _ ↦ 1)) 1 = 1 / 4 := by
      rw [percentageDrawdown_def, runningMax_succ, runningMax_zero, modulationValue_zero, hV2val]
      norm_num
    rw [totalReturn_def, modulationValue_succ_eq_mul, hd1, drawdownModulator_def, hV2val]
    have hX21 : X2 1 = 1 := rfl
    rw [hX21]
    norm_num [rf]
  have h2_two : totalReturn 1 (1 / 2) X2 rf (fun _ ↦ 2) 2 = 1 / 2 := by
    have hV2val : modulationValue 1 (1 / 2) X2 rf (fun _ ↦ 2) 1 = 1 / 2 := by
      rw [hV2]; norm_num
    have hd1 : percentageDrawdown (modulationValue 1 (1 / 2) X2 rf (fun _ ↦ 2)) 1 = 1 / 2 := by
      rw [percentageDrawdown_def, runningMax_succ, runningMax_zero, modulationValue_zero, hV2val]
      norm_num
    rw [totalReturn_def, modulationValue_succ_eq_mul, hd1, drawdownModulator_self (by norm_num),
      hV2val]
    norm_num [rf]
  exact ⟨⟨h1_neg1, h1_zero, h1_one, h1_two⟩, ⟨h2_neg1, h2_zero, h2_one, h2_two⟩⟩

/-- Existence of a concrete two-state probability space and bounded market parameters on which
the expected total return `γ ↦ expectedTotalReturn μ v₀ dmax X rf γ N` is neither concave nor
convex on `feasibleGainSet Xmin Xmax rfMin rfMax`. -/
theorem exists_expectedTotalReturn_not_concaveOn_and_not_convexOn :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (N : ℕ) (v₀ Xmin Xmax dmax rfMin rfMax : ℝ)
      (X rf : ℕ → Bool → ℝ),
      0 < N ∧ 0 < v₀ ∧ -1 < Xmin ∧ Xmin < 0 ∧ 0 < Xmax ∧ dmax ∈ Set.Ioo 0 1 ∧
      0 ≤ rfMin ∧ rfMin ≤ rfMax ∧ rfMax < Xmax ∧
      (∀ k, Measurable (X k)) ∧ (∀ k, Measurable (rf k)) ∧
      (∀ k ω, X k ω ∈ Set.Icc Xmin Xmax) ∧ (∀ k ω, rf k ω ∈ Set.Icc rfMin rfMax) ∧
      ¬ ConcaveOn ℝ (feasibleGainSet Xmin Xmax rfMin rfMax)
        (fun γ ↦ expectedTotalReturn μ v₀ dmax X rf γ N) ∧
      ¬ ConvexOn ℝ (feasibleGainSet Xmin Xmax rfMin rfMax)
        (fun γ ↦ expectedTotalReturn μ v₀ dmax X rf γ N) := by
  let μ : Measure Bool := ((2 : ENNReal) / 5) • Measure.dirac true +
    ((3 : ENNReal) / 5) • Measure.dirac false
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      mul_one]
    rw [← ENNReal.add_div, show (2 + 3 : ENNReal) = 5 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  let X : ℕ → Bool → ℝ := fun k b ↦
    if b then 1 else match k with | 0 => -1 / 2 | _ + 1 => 1
  let rf : ℕ → Bool → ℝ := fun _ _ ↦ 0
  have hΓ : feasibleGainSet (-1 / 2 : ℝ) 1 0 0 = Set.Icc (-1 : ℝ) 2 := by
    rw [feasibleGainSet_def, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
    norm_num
  have hJ : ∀ γ : ℝ, expectedTotalReturn μ 1 (1 / 2) X rf γ 2 =
      (2 / 5 : ℝ) * totalReturn 1 (1 / 2) (X · true) (rf · true) (fun _ ↦ γ) 2 +
      (3 / 5 : ℝ) * totalReturn 1 (1 / 2) (X · false) (rf · false) (fun _ ↦ γ) 2 := fun γ ↦ by
    have hfin1 : IsFiniteMeasure (((2 : ENNReal) / 5) • Measure.dirac true) :=
      ⟨by simp [ENNReal.div_lt_top (by norm_num : (2 : ENNReal) ≠ ⊤)
        (by norm_num : (5 : ENNReal) ≠ 0)]⟩
    have hfin2 : IsFiniteMeasure (((3 : ENNReal) / 5) • Measure.dirac false) :=
      ⟨by simp [ENNReal.div_lt_top (by norm_num : (3 : ENNReal) ≠ ⊤)
        (by norm_num : (5 : ENNReal) ≠ 0)]⟩
    rw [expectedTotalReturn_def, integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · simp [ENNReal.toReal_div]
    · exact Integrable.of_finite
    · exact Integrable.of_finite
  have hXt : (fun k ↦ X k true) = fun _ ↦ 1 := rfl
  have hXf : (fun k ↦ X k false) = fun | 0 => -1 / 2 | _ + 1 => 1 := by
    ext k; cases k <;> rfl
  have hrft : (fun k ↦ rf k true) = fun _ ↦ 0 := rfl
  have hrff : (fun k ↦ rf k false) = fun _ ↦ 0 := rfl
  obtain ⟨⟨ht_neg1, ht_zero, ht_one, ht_two⟩, ⟨hf_neg1, hf_zero, hf_one, hf_two⟩⟩ :=
    bool_two_stage_values
  have hJ_neg1 : expectedTotalReturn μ 1 (1 / 2) X rf (-1) 2 = 23 / 40 := by
    rw [hJ, hXt, hXf, hrft, hrff, ht_neg1, hf_neg1]; norm_num
  have hJ_zero : expectedTotalReturn μ 1 (1 / 2) X rf 0 2 = 1 := by
    rw [hJ, hXt, hXf, hrft, hrff, ht_zero, hf_zero]; norm_num
  have hJ_one : expectedTotalReturn μ 1 (1 / 2) X rf 1 2 = 3 / 2 := by
    rw [hJ, hXt, hXf, hrft, hrff, ht_one, hf_one]; norm_num
  have hJ_two : expectedTotalReturn μ 1 (1 / 2) X rf 2 2 = 19 / 10 := by
    rw [hJ, hXt, hXf, hrft, hrff, ht_two, hf_two]; norm_num
  have hX_mem : ∀ k ω, X k ω ∈ Set.Icc (-1 / 2 : ℝ) 1 := by
    intro k ω
    cases ω
    · cases k <;> simp only [X] <;> constructor <;> norm_num
    · simp only [X]; constructor <;> norm_num
  refine ⟨μ, hμ_prob, 2, 1, -1 / 2, 1, 1 / 2, 0, 0, X, rf,
    by norm_num, zero_lt_one, by norm_num, by norm_num, zero_lt_one, ⟨by norm_num, by norm_num⟩,
    le_rfl, le_rfl, zero_lt_one, fun _ ↦ Measurable.of_discrete, fun _ ↦ Measurable.of_discrete,
    hX_mem, fun _ _ ↦ ⟨le_rfl, le_rfl⟩, ?_, ?_⟩
  · intro hconc
    have hmid := hconc.2 (by rw [hΓ]; constructor <;> norm_num : (-1 : ℝ) ∈ _)
      (by rw [hΓ]; constructor <;> norm_num : (1 : ℝ) ∈ _)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp only at hmid
    rw [show (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 by norm_num,
      smul_eq_mul, smul_eq_mul, hJ_neg1, hJ_one, hJ_zero] at hmid
    norm_num at hmid
  · intro hconv
    have hmid := hconv.2 (by rw [hΓ]; constructor <;> norm_num : (0 : ℝ) ∈ _)
      (by rw [hΓ]; constructor <;> norm_num : (2 : ℝ) ∈ _)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp only at hmid
    rw [show (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ) = 1 by norm_num,
      smul_eq_mul, smul_eq_mul, hJ_zero, hJ_two, hJ_one] at hmid
    norm_num at hmid

end Papers.arxiv_2303_02613
