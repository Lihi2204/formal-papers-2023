module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samarth Gupta, Saurabh Amin, "Uncertainty
   Informed Optimal Resource Allocation with Gaussian Process based Bayesian Inference",
   arXiv:2307.00032 (v1), https://arxiv.org/abs/2307.00032. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00032.CompartmentalModels

/-!
# Multi-Population Vaccine Allocation Definitions, Constraints, and Dynamics

This module defines the shared mathematical objects for the nominal ($\mathcal{NF}$) and stochastic
($\mathcal{SF}$) optimal vaccine allocation formulations of Samarth Gupta and Saurabh Amin,
*Uncertainty Informed Optimal Resource Allocation with Gaussian Process based Bayesian Inference*
(`arXiv:2307.00032v1`):

1. **Temporal onset sigmoid**: `onsetSigmoid` modeling sub-population pandemic onset modulation
   $u_k(t) = (1 + e^{-c_1^k (t - c_2^k)})^{-1}$, with positivity, upper bound $1$, monotonicity,
   and continuity.
2. **Vaccine policies and budget constraints**: `VaccinePolicy`, `noVaccinePolicy`
   ($\mathcal{V}_\phi$), budget feasibility `IsBudgetFeasiblePolicy` (total daily budget,
   sub-population box bounds, and support inside the vaccination window), convexity of the
   budget-feasible set, and grid constraint violation `budgetViolation`.
3. **Multi-population SEIRM ODE and peak infection objective**: `multiPopSimplex`, `multiPopBox`,
   `seirmField` on `EuclideanSpace ℝ (Fin K × Fin 5)`, per-subpopulation mass conservation
   `sum_seirmField_eq_zero`, solution predicate `IsSEIRMSolOn`, `totalInfected`, `peakInfected`
   (with exact epigraph characterization), and `stochasticPeakObjective`.
4. **Multi-population SEPIHRM ODE and peak hospitalization objective**: `sepihrmFieldPrinted`
   (matching the printed equations lacking $-\eta V_k(t)$ in $\dot{S}_k$), mass-conserving
   `sepihrmField`, `IsSEPIHRMSolOn`, `totalHospitalized`, `peakHospitalized`, and
   `baseMobilityMatrix` ($M_{\mathbb{K}}$).

## Main declarations

- `onsetSigmoid`, `onsetSigmoid_pos`, `onsetSigmoid_lt_one`, `monotone_onsetSigmoid`
- `VaccinePolicy`, `noVaccinePolicy`, `IsBudgetFeasiblePolicy`, `convex_isBudgetFeasiblePolicy`,
  `budgetViolation`, `budgetViolation_eq_zero_iff`
- `multiPopSimplex`, `multiPopBox`, `seirmField`, `sum_seirmField_eq_zero`, `seirmMaxHazard`,
  `IsSEIRMSolOn`, `totalInfected`, `peakInfected`, `peakInfected_le_iff_of_continuousOn`,
  `stochasticPeakObjective`
- `sepihrmFieldPrinted`, `sum_sepihrmFieldPrinted_eq`, `sepihrmField`, `sum_sepihrmField_eq_zero`,
  `sepihrmMaxHazard`, `IsSEPIHRMSolOn`, `totalHospitalized`, `peakHospitalized`,
  `baseMobilityMatrix`

## Source correspondence

- `opt_vacc_alloc.tex`, Section 5 (`sec:vacc_allocation`):
  - `eq:seirm` and lines 40–45: `onsetSigmoid`, `seirmField`, `sum_seirmField_eq_zero`.
  - `eq:opt_prob_nom` (`eq:nominal_obj`–`eq:nominal_v_0`) and
    `eq:opt_prob_stoc` (`eq:stoc_obj`–`eq:stoc_budget_v`):
    `VaccinePolicy`, `IsBudgetFeasiblePolicy`, `IsSEIRMSolOn`, `totalInfected`, `peakInfected`,
    `peakInfected_le_iff_of_continuousOn`, `stochasticPeakObjective`.
  - Definition (lines 128–129) and Algorithm 1 (`algo:1`, lines 191–192): `VaccinePolicy`,
    `budgetViolation`.
- `exp_results.tex`, Section 6 (line 8): `noVaccinePolicy` ($\mathcal{V}_\phi$).
- `supplement_icml.tex`, Section 5 (lines 55–78): `baseMobilityMatrix`.
- `supplement_icml.tex`, Section 8 (`si_sec:sepihr_modelling`, lines 275–359):
  `sepihrmFieldPrinted`, `sum_sepihrmFieldPrinted_eq`, `sepihrmField`, `sum_sepihrmField_eq_zero`,
  `IsSEPIHRMSolOn`, `totalHospitalized`, `peakHospitalized`.

## Formalization notes

- **Omitted $-\eta V_k(t)$ outflow term in printed SEPIHRM $\dot{S}_k(t)$ (`arXiv:2307.00032v1`,
  `supplement_icml.tex:281,309,348`)**: `sepihrmFieldPrinted` omits $-\eta V_k(t)$ from
  $\dot{S}_k(t)$ while retaining $+\eta V_k(t)$ in $\dot{M}_k(t)$, giving
  `sum_sepihrmFieldPrinted_eq` $= \eta V_k(t) \neq 0$; `sepihrmField` restores the $-\eta V_k(t)$
  term so total sub-population mass is conserved (`sum_sepihrmField_eq_zero`).
-/

public section

open Function Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2307_00032

/-! ## Temporal Onset Sigmoid -/

section OnsetSigmoid

/-- Temporal onset sigmoid modulation $u_k(t) = (1 + \exp(-c_1 (t - c_2)))^{-1}$. -/
noncomputable def onsetSigmoid (c₁ c₂ t : ℝ) : ℝ :=
  (1 + Real.exp (-c₁ * (t - c₂)))⁻¹

/-- Defining equality for `onsetSigmoid`. -/
theorem onsetSigmoid_def (c₁ c₂ t : ℝ) :
    onsetSigmoid c₁ c₂ t = (1 + Real.exp (-c₁ * (t - c₂)))⁻¹ := by rfl

/-- `onsetSigmoid` is strictly positive everywhere. -/
theorem onsetSigmoid_pos (c₁ c₂ t : ℝ) : 0 < onsetSigmoid c₁ c₂ t := by
  rw [onsetSigmoid_def]
  exact inv_pos.mpr (by linarith [Real.exp_pos (-c₁ * (t - c₂))])

/-- `onsetSigmoid` is nonnegative everywhere. -/
theorem onsetSigmoid_nonneg (c₁ c₂ t : ℝ) : 0 ≤ onsetSigmoid c₁ c₂ t :=
  (onsetSigmoid_pos c₁ c₂ t).le

/-- `onsetSigmoid` is strictly bounded above by `1`. -/
theorem onsetSigmoid_lt_one (c₁ c₂ t : ℝ) : onsetSigmoid c₁ c₂ t < 1 := by
  rw [onsetSigmoid_def]
  exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-c₁ * (t - c₂))])

/-- `onsetSigmoid` is bounded above by `1`. -/
theorem onsetSigmoid_le_one (c₁ c₂ t : ℝ) : onsetSigmoid c₁ c₂ t ≤ 1 :=
  (onsetSigmoid_lt_one c₁ c₂ t).le

@[simp, grind =]
theorem onsetSigmoid_self (c₁ c₂ : ℝ) : onsetSigmoid c₁ c₂ c₂ = 1 / 2 := by
  rw [onsetSigmoid_def]
  simp only [sub_self, mul_zero, Real.exp_zero, one_div]
  norm_num

/-- `onsetSigmoid c₁ c₂` is continuous in time. -/
theorem continuous_onsetSigmoid (c₁ c₂ : ℝ) : Continuous (onsetSigmoid c₁ c₂) := by
  have hfun : onsetSigmoid c₁ c₂ = fun t ↦ (1 + Real.exp (-c₁ * (t - c₂)))⁻¹ :=
    funext (onsetSigmoid_def c₁ c₂)
  rw [hfun]
  refine Continuous.inv₀ (by fun_prop) fun t ↦ ?_
  linarith [Real.exp_pos (-c₁ * (t - c₂))]

/-- When `0 ≤ c₁`, `onsetSigmoid c₁ c₂` is monotone nondecreasing in time. -/
theorem monotone_onsetSigmoid {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (c₂ : ℝ) :
    Monotone (onsetSigmoid c₁ c₂) := by
  intro t₁ t₂ ht
  rw [onsetSigmoid_def, onsetSigmoid_def]
  have hpos : 0 < 1 + Real.exp (-c₁ * (t₂ - c₂)) := by
    linarith [Real.exp_pos (-c₁ * (t₂ - c₂))]
  refine inv_anti₀ hpos ?_
  have hexp : -c₁ * (t₂ - c₂) ≤ -c₁ * (t₁ - c₂) := by nlinarith
  linarith [Real.exp_le_exp.mpr hexp]

/-- When `0 ≤ c₁` and `c₂ ≤ t`, `onsetSigmoid c₁ c₂ t ≥ 1 / 2`. -/
theorem half_le_onsetSigmoid {c₁ c₂ t : ℝ} (hc₁ : 0 ≤ c₁) (ht : c₂ ≤ t) :
    1 / 2 ≤ onsetSigmoid c₁ c₂ t := by
  rw [← onsetSigmoid_self c₁ c₂]
  exact monotone_onsetSigmoid hc₁ c₂ ht

end OnsetSigmoid

/-! ## Vaccine Policies and Budget Constraints -/

section VaccinePolicies

/-- Continuous-time vaccine allocation policy `V : Fin K → ℝ → ℝ` specifying the vaccination rate
$V_k(t)$ in each sub-population `k : Fin K` at time `t : ℝ`. -/
abbrev VaccinePolicy (K : ℕ) : Type :=
  Fin K → ℝ → ℝ

/-- Zero (no-vaccination) benchmark policy $\mathcal{V}_\phi$ with $V_k(t) = 0$ identically. -/
def noVaccinePolicy (K : ℕ) : VaccinePolicy K :=
  fun _ _ ↦ 0

/-- Defining equality for `noVaccinePolicy`. -/
theorem noVaccinePolicy_def (K : ℕ) : noVaccinePolicy K = fun _ _ ↦ 0 := by rfl

@[simp, grind =]
theorem noVaccinePolicy_apply (K : ℕ) (k : Fin K) (t : ℝ) : noVaccinePolicy K k t = 0 := by rfl

/-- Budget feasibility of a vaccine policy `V` on time horizon `[0, T]` with vaccination window
`[tStart, tEnd]`, total daily budget `B`, and per-subpopulation capacity caps `U`. -/
def IsBudgetFeasiblePolicy {K : ℕ} (T tStart tEnd : ℝ) (B : ℝ → ℝ) (U : Fin K → ℝ → ℝ)
    (V : VaccinePolicy K) : Prop :=
  (∀ t ∈ Icc tStart tEnd, ∑ k : Fin K, V k t ≤ B t) ∧
    (∀ k : Fin K, ∀ t ∈ Icc tStart tEnd, 0 ≤ V k t ∧ V k t ≤ U k t) ∧
    (∀ k : Fin K, ∀ t ∈ Icc 0 T, t ∉ Icc tStart tEnd → V k t = 0)

/-- Defining equality for `IsBudgetFeasiblePolicy`. -/
theorem isBudgetFeasiblePolicy_def {K : ℕ} (T tStart tEnd : ℝ) (B : ℝ → ℝ) (U : Fin K → ℝ → ℝ)
    (V : VaccinePolicy K) :
    IsBudgetFeasiblePolicy T tStart tEnd B U V =
      ((∀ t ∈ Icc tStart tEnd, ∑ k : Fin K, V k t ≤ B t) ∧
        (∀ k : Fin K, ∀ t ∈ Icc tStart tEnd, 0 ≤ V k t ∧ V k t ≤ U k t) ∧
        (∀ k : Fin K, ∀ t ∈ Icc 0 T, t ∉ Icc tStart tEnd → V k t = 0)) := by rfl

@[simp, grind =]
theorem isBudgetFeasiblePolicy_iff {K : ℕ} {T tStart tEnd : ℝ} {B : ℝ → ℝ} {U : Fin K → ℝ → ℝ}
    {V : VaccinePolicy K} :
    IsBudgetFeasiblePolicy T tStart tEnd B U V ↔
      (∀ t ∈ Icc tStart tEnd, ∑ k : Fin K, V k t ≤ B t) ∧
        (∀ k : Fin K, ∀ t ∈ Icc tStart tEnd, 0 ≤ V k t ∧ V k t ≤ U k t) ∧
        (∀ k : Fin K, ∀ t ∈ Icc 0 T, t ∉ Icc tStart tEnd → V k t = 0) := by rfl

/-- Any budget-feasible policy is nonnegative throughout `[0, T]`. -/
theorem IsBudgetFeasiblePolicy.nonneg_on_Icc {K : ℕ} {T tStart tEnd : ℝ} {B : ℝ → ℝ}
    {U : Fin K → ℝ → ℝ} {V : VaccinePolicy K}
    (hV : IsBudgetFeasiblePolicy T tStart tEnd B U V) (k : Fin K) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ V k t := by
  by_cases htv : t ∈ Icc tStart tEnd
  · exact (hV.2.1 k t htv).1
  · rw [hV.2.2 k t ht htv]

/-- Any budget-feasible policy is uniformly bounded on `[0, T]` by any nonnegative ceiling `Ubar`
dominating `U` on the vaccination window `[tStart, tEnd]`. -/
theorem IsBudgetFeasiblePolicy.le_bound_on_Icc {K : ℕ} {T tStart tEnd : ℝ} {B : ℝ → ℝ}
    {U : Fin K → ℝ → ℝ} {Ubar : Fin K → ℝ} {V : VaccinePolicy K}
    (hV : IsBudgetFeasiblePolicy T tStart tEnd B U V)
    (hUbar_nn : ∀ k, 0 ≤ Ubar k) (hUbar : ∀ k, ∀ t ∈ Icc tStart tEnd, U k t ≤ Ubar k)
    (k : Fin K) {t : ℝ} (ht : t ∈ Icc 0 T) :
    V k t ≤ Ubar k := by
  by_cases htv : t ∈ Icc tStart tEnd
  · exact (hV.2.1 k t htv).2.trans (hUbar k t htv)
  · rw [hV.2.2 k t ht htv]
    exact hUbar_nn k

/-- The no-vaccination policy `noVaccinePolicy K` is budget-feasible whenever `B` and `U` are
nonnegative on `[tStart, tEnd]`. -/
theorem isBudgetFeasiblePolicy_noVaccinePolicy {K : ℕ} {T tStart tEnd : ℝ} {B : ℝ → ℝ}
    {U : Fin K → ℝ → ℝ} (hB : ∀ t ∈ Icc tStart tEnd, 0 ≤ B t)
    (hU : ∀ k, ∀ t ∈ Icc tStart tEnd, 0 ≤ U k t) :
    IsBudgetFeasiblePolicy T tStart tEnd B U (noVaccinePolicy K) := by
  refine ⟨fun t ht ↦ ?_, fun k t ht ↦ ?_, fun _ _ _ _ ↦ rfl⟩
  · simpa only [noVaccinePolicy_apply, Finset.sum_const_zero] using hB t ht
  · simpa only [noVaccinePolicy_apply] using ⟨le_rfl, hU k t ht⟩

/-- The set of budget-feasible vaccine policies is convex over `ℝ`. -/
theorem convex_isBudgetFeasiblePolicy {K : ℕ} (T tStart tEnd : ℝ) (B : ℝ → ℝ)
    (U : Fin K → ℝ → ℝ) :
    Convex ℝ {V : VaccinePolicy K | IsBudgetFeasiblePolicy T tStart tEnd B U V} := by
  intro V₁ hV₁ V₂ hV₂ a b ha hb hab
  refine ⟨fun t ht ↦ ?_, fun k t ht ↦ ?_, fun k t ht hnot ↦ ?_⟩
  · have hsum : (∑ k : Fin K, (a • V₁ + b • V₂) k t) =
        a * (∑ k : Fin K, V₁ k t) + b * (∑ k : Fin K, V₂ k t) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    calc a * (∑ k : Fin K, V₁ k t) + b * (∑ k : Fin K, V₂ k t)
      _ ≤ a * B t + b * B t := add_le_add
          (mul_le_mul_of_nonneg_left (hV₁.1 t ht) ha)
          (mul_le_mul_of_nonneg_left (hV₂.1 t ht) hb)
      _ = (a + b) * B t := (add_mul a b (B t)).symm
      _ = B t := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha (hV₁.2.1 k t ht).1) (mul_nonneg hb (hV₂.2.1 k t ht).1), ?_⟩
    calc a * V₁ k t + b * V₂ k t
      _ ≤ a * U k t + b * U k t := add_le_add
          (mul_le_mul_of_nonneg_left (hV₁.2.1 k t ht).2 ha)
          (mul_le_mul_of_nonneg_left (hV₂.2.1 k t ht).2 hb)
      _ = (a + b) * U k t := (add_mul a b (U k t)).symm
      _ = U k t := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hV₁.2.2 k t ht hnot,
      hV₂.2.2 k t ht hnot, mul_zero, add_zero]

/-- Aggregate budget-constraint violation $C(\mathcal{V}) \ge 0$ evaluated on a finite time grid
`grid : Fin m → ℝ`. -/
noncomputable def budgetViolation {K m : ℕ} (tStart tEnd : ℝ) (B : ℝ → ℝ) (U : Fin K → ℝ → ℝ)
    (grid : Fin m → ℝ) (V : VaccinePolicy K) : ℝ :=
  ∑ j : Fin m,
    if grid j ∈ Icc tStart tEnd then
      max 0 ((∑ k : Fin K, V k (grid j)) - B (grid j)) +
        ∑ k : Fin K, (max 0 (-V k (grid j)) + max 0 (V k (grid j) - U k (grid j)))
    else
      ∑ k : Fin K, |V k (grid j)|

/-- Defining equality for `budgetViolation`. -/
theorem budgetViolation_def {K m : ℕ} (tStart tEnd : ℝ) (B : ℝ → ℝ) (U : Fin K → ℝ → ℝ)
    (grid : Fin m → ℝ) (V : VaccinePolicy K) :
    budgetViolation tStart tEnd B U grid V =
      ∑ j : Fin m,
        if grid j ∈ Icc tStart tEnd then
          max 0 ((∑ k : Fin K, V k (grid j)) - B (grid j)) +
            ∑ k : Fin K, (max 0 (-V k (grid j)) + max 0 (V k (grid j) - U k (grid j)))
        else
          ∑ k : Fin K, |V k (grid j)| := by rfl

/-- `budgetViolation` is always nonnegative. -/
theorem budgetViolation_nonneg {K m : ℕ} (tStart tEnd : ℝ) (B : ℝ → ℝ) (U : Fin K → ℝ → ℝ)
    (grid : Fin m → ℝ) (V : VaccinePolicy K) :
    0 ≤ budgetViolation tStart tEnd B U grid V := by
  rw [budgetViolation_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact add_nonneg (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ ↦ add_nonneg (le_max_left _ _) (le_max_left _ _))
  · exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `budgetViolation` vanishes if and only if every grid timestamp satisfies the vaccination-window
budget constraints (inside `[tStart, tEnd]`) or vanishes (outside `[tStart, tEnd]`). -/
theorem budgetViolation_eq_zero_iff {K m : ℕ} (tStart tEnd : ℝ) (B : ℝ → ℝ) (U : Fin K → ℝ → ℝ)
    (grid : Fin m → ℝ) (V : VaccinePolicy K) :
    budgetViolation tStart tEnd B U grid V = 0 ↔
      ∀ j : Fin m,
        (grid j ∈ Icc tStart tEnd →
          (∑ k : Fin K, V k (grid j) ≤ B (grid j)) ∧
            ∀ k : Fin K, 0 ≤ V k (grid j) ∧ V k (grid j) ≤ U k (grid j)) ∧
        (grid j ∉ Icc tStart tEnd → ∀ k : Fin K, V k (grid j) = 0) := by
  rw [budgetViolation_def, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ ?_]
  · constructor
    · intro h j
      have hj := h j (Finset.mem_univ j)
      constructor
      · intro hmem
        simp only [hmem, ↓reduceIte] at hj
        have htot : max 0 ((∑ k : Fin K, V k (grid j)) - B (grid j)) = 0 := by
          have h1 : 0 ≤ max 0 ((∑ k : Fin K, V k (grid j)) - B (grid j)) := le_max_left _ _
          have h2 : 0 ≤ ∑ k : Fin K,
              (max 0 (-V k (grid j)) + max 0 (V k (grid j) - U k (grid j))) :=
            Finset.sum_nonneg fun _ _ ↦ add_nonneg (le_max_left _ _) (le_max_left _ _)
          linarith
        have hbox : ∑ k : Fin K,
            (max 0 (-V k (grid j)) + max 0 (V k (grid j) - U k (grid j))) = 0 := by
          linarith
        rw [Finset.sum_eq_zero_iff_of_nonneg
          fun _ _ ↦ add_nonneg (le_max_left _ _) (le_max_left _ _)] at hbox
        refine ⟨sub_nonpos.mp (max_eq_left_iff.mp htot), fun k ↦ ?_⟩
        have hk := hbox k (Finset.mem_univ k)
        have hlo : max 0 (-V k (grid j)) = 0 := by
          linarith [le_max_left 0 (-V k (grid j)), le_max_left 0 (V k (grid j) - U k (grid j))]
        have hhi : max 0 (V k (grid j) - U k (grid j)) = 0 := by linarith
        exact ⟨neg_nonpos.mp (max_eq_left_iff.mp hlo), sub_nonpos.mp (max_eq_left_iff.mp hhi)⟩
      · intro hnot k
        simp only [hnot, ↓reduceIte] at hj
        rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at hj
        exact abs_eq_zero.mp (hj k (Finset.mem_univ k))
    · intro h j _
      by_cases hmem : grid j ∈ Icc tStart tEnd
      · simp only [hmem, ↓reduceIte]
        obtain ⟨htot, hbox⟩ := (h j).1 hmem
        have h1 : max 0 ((∑ k : Fin K, V k (grid j)) - B (grid j)) = 0 :=
          max_eq_left (sub_nonpos.mpr htot)
        have h2 : ∑ k : Fin K,
            (max 0 (-V k (grid j)) + max 0 (V k (grid j) - U k (grid j))) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            rw [max_eq_left (neg_nonpos.mpr (hbox k).1),
              max_eq_left (sub_nonpos.mpr (hbox k).2), add_zero]
        rw [h1, h2, add_zero]
      · simp only [hmem, ↓reduceIte]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [(h j).2 hmem k, abs_zero]
  · split_ifs
    · exact add_nonneg (le_max_left _ _)
        (Finset.sum_nonneg fun _ _ ↦ add_nonneg (le_max_left _ _) (le_max_left _ _))
    · exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Every budget-feasible policy has zero `budgetViolation` on any time grid contained in `[0, T]`.
-/
theorem budgetViolation_eq_zero_of_isBudgetFeasiblePolicy {K m : ℕ} {T tStart tEnd : ℝ}
    {B : ℝ → ℝ} {U : Fin K → ℝ → ℝ} {grid : Fin m → ℝ}
    (hgrid : ∀ j, grid j ∈ Icc 0 T) {V : VaccinePolicy K}
    (hV : IsBudgetFeasiblePolicy T tStart tEnd B U V) :
    budgetViolation tStart tEnd B U grid V = 0 :=
  (budgetViolation_eq_zero_iff tStart tEnd B U grid V).mpr fun j ↦
    ⟨fun hmem ↦ ⟨hV.1 _ hmem, fun k ↦ hV.2.1 k _ hmem⟩,
      fun hnot k ↦ hV.2.2 k _ (hgrid j) hnot⟩

end VaccinePolicies

/-! ## Multi-Population State Simplexes and Boxes -/

section MultiPopState

/-- Multi-population mass simplex on `EuclideanSpace ℝ (Fin K × Fin C)`: every compartment is
nonnegative and sub-population `k`'s compartments sum to `N k`. -/
def multiPopSimplex (K C : ℕ) (N : Fin K → ℝ) : Set (EuclideanSpace ℝ (Fin K × Fin C)) :=
  {x | (∀ k c, 0 ≤ x (k, c)) ∧ ∀ k, ∑ c : Fin C, x (k, c) = N k}

/-- Defining equality for `multiPopSimplex`. -/
theorem multiPopSimplex_def (K C : ℕ) (N : Fin K → ℝ) :
    multiPopSimplex K C N =
      {x | (∀ k c, 0 ≤ x (k, c)) ∧ ∀ k, ∑ c : Fin C, x (k, c) = N k} := by rfl

@[simp, grind =]
theorem mem_multiPopSimplex_iff {K C : ℕ} {N : Fin K → ℝ}
    {x : EuclideanSpace ℝ (Fin K × Fin C)} :
    x ∈ multiPopSimplex K C N ↔
      (∀ k c, 0 ≤ x (k, c)) ∧ ∀ k, ∑ c : Fin C, x (k, c) = N k := by rfl

/-- Every state in `multiPopSimplex K C N` lies in `ODE.nonnegOrthant (Fin K × Fin C)`. -/
theorem multiPopSimplex_subset_nonnegOrthant (K C : ℕ) (N : Fin K → ℝ) :
    multiPopSimplex K C N ⊆ ODE.nonnegOrthant (Fin K × Fin C) := fun _ hx p ↦
  hx.1 p.1 p.2

/-- Every compartment of a state in `multiPopSimplex K C N` is bounded above by `N k`. -/
theorem coord_le_of_mem_multiPopSimplex {K C : ℕ} {N : Fin K → ℝ}
    {x : EuclideanSpace ℝ (Fin K × Fin C)} (hx : x ∈ multiPopSimplex K C N)
    (k : Fin K) (c : Fin C) :
    x (k, c) ≤ N k := by
  rw [← hx.2 k]
  exact Finset.single_le_sum (fun c' _ ↦ hx.1 k c') (Finset.mem_univ c)

/-- Coordinatewise rectangular box `{x | ∀ p, l p ≤ x p ∧ x p ≤ u p}` in
`EuclideanSpace ℝ (Fin K × Fin C)`. -/
def multiPopBox (K C : ℕ) (l u : Fin K × Fin C → ℝ) : Set (EuclideanSpace ℝ (Fin K × Fin C)) :=
  {x | ∀ p, l p ≤ x p ∧ x p ≤ u p}

/-- Defining equality for `multiPopBox`. -/
theorem multiPopBox_def (K C : ℕ) (l u : Fin K × Fin C → ℝ) :
    multiPopBox K C l u = {x | ∀ p, l p ≤ x p ∧ x p ≤ u p} := by rfl

@[simp, grind =]
theorem mem_multiPopBox_iff {K C : ℕ} {l u : Fin K × Fin C → ℝ}
    {x : EuclideanSpace ℝ (Fin K × Fin C)} :
    x ∈ multiPopBox K C l u ↔ ∀ p, l p ≤ x p ∧ x p ≤ u p := by rfl

/-- Every state in `multiPopSimplex K C N` lies in the box `[0, N k]` for every `(k, c)`. -/
theorem multiPopSimplex_subset_multiPopBox (K C : ℕ) (N : Fin K → ℝ) :
    multiPopSimplex K C N ⊆ multiPopBox K C (fun _ ↦ 0) (fun p ↦ N p.1) := fun _ hx p ↦
  ⟨hx.1 p.1 p.2, coord_le_of_mem_multiPopSimplex hx p.1 p.2⟩

end MultiPopState

/-! ## Multi-Population SEIRM Dynamics and Peak Infection Objectives -/

section SEIRMDynamics

/-- Right-hand side vector field of the coupled `K`-subpopulation SEIRM ODE on
`EuclideanSpace ℝ (Fin K × Fin 5)` with compartments `(0 = S, 1 = E, 2 = I, 3 = R, 4 = M)`. -/
noncomputable def seirmField {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEIRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 5)) : EuclideanSpace ℝ (Fin K × Fin 5) :=
  WithLp.toLp 2 fun p : Fin K × Fin 5 ↦
    let k := p.1
    let infForce := (onsetSigmoid (c₁ k) (c₂ k) t * θ.α / N k) *
      (x (k, 0) - η * V k t) * (∑ r : Fin K, lam r k * x (r, 2))
    match p.2 with
    | ⟨0, _⟩ => -η * V k t - infForce
    | ⟨1, _⟩ => infForce - θ.β * x (k, 1)
    | ⟨2, _⟩ => θ.β * x (k, 1) - θ.γ * x (k, 2)
    | ⟨3, _⟩ => θ.γ * x (k, 2)
    | ⟨4, _⟩ => η * V k t

/-- Defining equality for `seirmField`. -/
theorem seirmField_def {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEIRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 5)) :
    seirmField N lam c₁ c₂ η θ V t x =
      WithLp.toLp 2 fun p : Fin K × Fin 5 ↦
        let k := p.1
        let infForce := (onsetSigmoid (c₁ k) (c₂ k) t * θ.α / N k) *
          (x (k, 0) - η * V k t) * (∑ r : Fin K, lam r k * x (r, 2))
        match p.2 with
        | ⟨0, _⟩ => -η * V k t - infForce
        | ⟨1, _⟩ => infForce - θ.β * x (k, 1)
        | ⟨2, _⟩ => θ.β * x (k, 1) - θ.γ * x (k, 2)
        | ⟨3, _⟩ => θ.γ * x (k, 2)
        | ⟨4, _⟩ => η * V k t := by rfl

@[simp, grind =]
theorem seirmField_apply_S {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEIRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 5)) (k : Fin K) :
    seirmField N lam c₁ c₂ η θ V t x (k, 0) =
      -η * V k t - (onsetSigmoid (c₁ k) (c₂ k) t * θ.α / N k) *
        (x (k, 0) - η * V k t) * (∑ r : Fin K, lam r k * x (r, 2)) := by rfl

@[simp, grind =]
theorem seirmField_apply_E {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEIRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 5)) (k : Fin K) :
    seirmField N lam c₁ c₂ η θ V t x (k, 1) =
      (onsetSigmoid (c₁ k) (c₂ k) t * θ.α / N k) *
        (x (k, 0) - η * V k t) * (∑ r : Fin K, lam r k * x (r, 2)) - θ.β * x (k, 1) := by rfl

@[simp, grind =]
theorem seirmField_apply_I {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEIRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 5)) (k : Fin K) :
    seirmField N lam c₁ c₂ η θ V t x (k, 2) = θ.β * x (k, 1) - θ.γ * x (k, 2) := by rfl

@[simp, grind =]
theorem seirmField_apply_R {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEIRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 5)) (k : Fin K) :
    seirmField N lam c₁ c₂ η θ V t x (k, 3) = θ.γ * x (k, 2) := by rfl

@[simp, grind =]
theorem seirmField_apply_M {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEIRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 5)) (k : Fin K) :
    seirmField N lam c₁ c₂ η θ V t x (k, 4) = η * V k t := by rfl

/-- Exact per-subpopulation mass conservation for `seirmField`: for every `k : Fin K`, the five
compartment derivatives `S_k, E_k, I_k, R_k, M_k` sum identically to `0`. -/
theorem sum_seirmField_eq_zero {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEIRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 5)) (k : Fin K) :
    ∑ c : Fin 5, seirmField N lam c₁ c₂ η θ V t x (k, c) = 0 := by
  rw [Fin.sum_univ_five]
  simp only [seirmField_apply_S, seirmField_apply_E, seirmField_apply_I,
    seirmField_apply_R, seirmField_apply_M]
  ring

/-- Time continuity of `seirmField` on `Icc a b` for fixed state `x` whenever each vaccination
schedule `V k` is continuous on `Icc a b`. -/
theorem continuousOn_seirmField_time {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEIRParam) {V : VaccinePolicy K} {a b : ℝ}
    (hV : ∀ k, ContinuousOn (V k) (Icc a b)) (x : EuclideanSpace ℝ (Fin K × Fin 5)) :
    ContinuousOn (fun t ↦ seirmField N lam c₁ c₂ η θ V t x) (Icc a b) := by
  rw [show (fun t ↦ seirmField N lam c₁ c₂ η θ V t x) =
      (EuclideanSpace.equiv (Fin K × Fin 5) ℝ).symm ∘
        fun t p ↦ seirmField N lam c₁ c₂ η θ V t x p from rfl]
  refine (EuclideanSpace.equiv (Fin K × Fin 5) ℝ).symm.continuous.comp_continuousOn ?_
  rw [continuousOn_pi]
  intro ⟨k, c⟩
  have hVk := hV k
  have hu : ContinuousOn (onsetSigmoid (c₁ k) (c₂ k)) (Icc a b) :=
    (continuous_onsetSigmoid (c₁ k) (c₂ k)).continuousOn
  fin_cases c
  · simp only [Fin.zero_eta, seirmField_apply_S]; fun_prop
  · simp only [Fin.mk_one, seirmField_apply_E]; fun_prop
  · simp only [Fin.reduceFinMk, seirmField_apply_I]; exact continuousOn_const
  · simp only [Fin.reduceFinMk, seirmField_apply_R]; exact continuousOn_const
  · simp only [Fin.reduceFinMk, seirmField_apply_M]; fun_prop

/-- Upper bound `(α / N_k) * ∑ r, λ_r^k N_r` on the per-susceptible infection hazard rate in
sub-population `k` across `multiPopSimplex K 5 N`. -/
noncomputable def seirmMaxHazard {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (θ : SEIRParam) (k : Fin K) : ℝ :=
  (θ.α / N k) * ∑ r : Fin K, lam r k * N r

/-- Defining equality for `seirmMaxHazard`. -/
theorem seirmMaxHazard_def {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (θ : SEIRParam) (k : Fin K) :
    seirmMaxHazard N lam θ k = (θ.α / N k) * ∑ r : Fin K, lam r k * N r := by rfl

/-- `seirmMaxHazard` is nonnegative for positive populations, nonnegative mobility, and `0 ≤ θ.α`.
-/
theorem seirmMaxHazard_nonneg {K : ℕ} {N : Fin K → ℝ} (hN : ∀ k, 0 < N k)
    {lam : Fin K → Fin K → ℝ} (hlam : ∀ r k, 0 ≤ lam r k)
    {θ : SEIRParam} (hα : 0 ≤ θ.α) (k : Fin K) :
    0 ≤ seirmMaxHazard N lam θ k :=
  mul_nonneg (div_nonneg hα (hN k).le)
    (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hlam r k) (hN r).le)

/-- Solution predicate for the multi-population SEIRM ODE on `[0, T]` with initial condition `x₀`.
-/
def IsSEIRMSolOn {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEIRParam) (V : VaccinePolicy K)
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin K × Fin 5))
    (x : ℝ → EuclideanSpace ℝ (Fin K × Fin 5)) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt x (seirmField N lam c₁ c₂ η θ V t (x t)) (Icc 0 T) t) ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt x (seirmField N lam c₁ c₂ η θ V t (x t)) t)

/-- Defining equality for `IsSEIRMSolOn`. -/
theorem isSEIRMSolOn_def {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEIRParam) (V : VaccinePolicy K)
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin K × Fin 5))
    (x : ℝ → EuclideanSpace ℝ (Fin K × Fin 5)) :
    IsSEIRMSolOn N lam c₁ c₂ η θ V T x₀ x =
      (ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt x (seirmField N lam c₁ c₂ η θ V t (x t)) (Icc 0 T) t) ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt x (seirmField N lam c₁ c₂ η θ V t (x t)) t)) := by rfl

@[simp, grind =]
theorem isSEIRMSolOn_iff {K : ℕ} {N : Fin K → ℝ} {lam : Fin K → Fin K → ℝ}
    {c₁ c₂ : Fin K → ℝ} {η : ℝ} {θ : SEIRParam} {V : VaccinePolicy K}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin K × Fin 5)}
    {x : ℝ → EuclideanSpace ℝ (Fin K × Fin 5)} :
    IsSEIRMSolOn N lam c₁ c₂ η θ V T x₀ x ↔
      ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt x (seirmField N lam c₁ c₂ η θ V t (x t)) (Icc 0 T) t) ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt x (seirmField N lam c₁ c₂ η θ V t (x t)) t) := by rfl

/-- Every continuous SEIRM solution conserves total population in every sub-population `k`. -/
theorem IsSEIRMSolOn.sum_eq_const {K : ℕ} {N : Fin K → ℝ} {lam : Fin K → Fin K → ℝ}
    {c₁ c₂ : Fin K → ℝ} {η : ℝ} {θ : SEIRParam} {V : VaccinePolicy K}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin K × Fin 5)}
    {x : ℝ → EuclideanSpace ℝ (Fin K × Fin 5)}
    (hx : IsSEIRMSolOn N lam c₁ c₂ η θ V T x₀ x) (k : Fin K) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ c : Fin 5, x t (k, c) = ∑ c : Fin 5, x₀ (k, c) := by
  let proj : EuclideanSpace ℝ (Fin K × Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
    (EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun c : Fin 5 ↦ EuclideanSpace.proj (k, c))
  have hproj_apply : ∀ (z : EuclideanSpace ℝ (Fin K × Fin 5)) (c : Fin 5),
      proj z c = z (k, c) := fun _ _ ↦ rfl
  have hcont : ContinuousOn (fun s ↦ proj (x s)) (Icc 0 T) :=
    proj.continuous.comp_continuousOn hx.1
  have hderiv : ∀ s ∈ Ioo 0 T,
      HasDerivAt (fun r ↦ proj (x r)) (proj (seirmField N lam c₁ c₂ η θ V s (x s))) s :=
    fun s hs ↦ proj.hasFDerivAt.comp_hasDerivAt s (hx.2.2.2 s hs)
  have hsum := ODE.sum_eq_const_of_sum_deriv_eq_zero hcont hderiv
    (fun s _ ↦ sum_seirmField_eq_zero N lam c₁ c₂ η θ V s (x s) k) t ht
  simpa only [hproj_apply, hx.2.1] using hsum

/-- Total infected count $\tilde{I}(t) = \sum_{k=1}^{\mathbb{K}} I_k(t)$ across all sub-populations
at time `t`. -/
def totalInfected {K : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin K × Fin 5)) (t : ℝ) : ℝ :=
  ∑ k : Fin K, x t (k, 2)

/-- Defining equality for `totalInfected`. -/
theorem totalInfected_def {K : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin K × Fin 5)) (t : ℝ) :
    totalInfected x t = ∑ k : Fin K, x t (k, 2) := by rfl

@[simp, grind =]
theorem totalInfected_apply {K : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin K × Fin 5)) (t : ℝ) :
    totalInfected x t = ∑ k : Fin K, x t (k, 2) := by rfl

/-- Continuity of `totalInfected x` on `Icc 0 T` whenever `x` is continuous on `Icc 0 T`. -/
theorem continuousOn_totalInfected {K : ℕ} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin K × Fin 5)} (hx : ContinuousOn x (Icc 0 T)) :
    ContinuousOn (totalInfected x) (Icc 0 T) := by
  have hcoord : ∀ k : Fin K, ContinuousOn (fun t ↦ x t (k, 2)) (Icc 0 T) := fun k ↦
    (EuclideanSpace.proj (k, (2 : Fin 5))).continuous.comp_continuousOn hx
  change ContinuousOn (fun t ↦ ∑ k : Fin K, x t (k, 2)) (Icc 0 T)
  fun_prop

/-- Peak total infection $\mathcal{I} = \sup_{t \in [0, T]} \tilde{I}(t)$ over the horizon
`[0, T]`. -/
noncomputable def peakInfected {K : ℕ} (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin K × Fin 5)) : ℝ :=
  sSup (totalInfected x '' Icc 0 T)

/-- Defining equality for `peakInfected`. -/
theorem peakInfected_def {K : ℕ} (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin K × Fin 5)) :
    peakInfected T x = sSup (totalInfected x '' Icc 0 T) := by rfl

/-- For a continuous SEIRM trajectory on `[0, T]` (`0 ≤ T`), `totalInfected x` attains its maximum
`peakInfected T x` at some time `t ∈ Icc 0 T`. -/
theorem exists_time_totalInfected_eq_peakInfected {K : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin K × Fin 5)} (hx : ContinuousOn x (Icc 0 T)) :
    ∃ t ∈ Icc 0 T, totalInfected x t = peakInfected T x := by
  obtain ⟨tStar, htStar, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT)
    (continuousOn_totalInfected hx)
  refine ⟨tStar, htStar, ?_⟩
  rw [peakInfected_def]
  have hG : IsGreatest (totalInfected x '' Icc 0 T) (totalInfected x tStar) :=
    ⟨⟨tStar, htStar, rfl⟩, by rintro _ ⟨t, ht, rfl⟩; exact isMaxOn_iff.mp hmax t ht⟩
  exact hG.csSup_eq.symm

/-- Every timestamp `t ∈ Icc 0 T` satisfies `totalInfected x t ≤ peakInfected T x` for continuous
trajectories on `[0, T]`. -/
theorem totalInfected_le_peakInfected {K : ℕ} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin K × Fin 5)} (hx : ContinuousOn x (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    totalInfected x t ≤ peakInfected T x := by
  rw [peakInfected_def]
  exact le_csSup (isCompact_Icc.image_of_continuousOn (continuousOn_totalInfected hx)).bddAbove
    ⟨t, ht, rfl⟩

/-- Exact epigraph characterization of `peakInfected`: for a continuous trajectory on `[0, T]`
(`0 ≤ T`), a scalar `M` dominates `totalInfected x t` for all `t ∈ Icc 0 T` if and only if
`peakInfected T x ≤ M`. -/
theorem peakInfected_le_iff_of_continuousOn {K : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin K × Fin 5)} (hx : ContinuousOn x (Icc 0 T)) (M : ℝ) :
    peakInfected T x ≤ M ↔ ∀ t ∈ Icc 0 T, totalInfected x t ≤ M := by
  constructor
  · intro hM t ht
    exact (totalInfected_le_peakInfected hx ht).trans hM
  · intro hall
    obtain ⟨tStar, htStar, hEq⟩ := exists_time_totalInfected_eq_peakInfected hT hx
    rw [← hEq]
    exact hall tStar htStar

/-- Expected peak objective $\sum_{\omega \in \Omega} p_\omega \mathcal{I}_\omega$ of the
stochastic vaccine allocation problem $\mathcal{SF}$. -/
def stochasticPeakObjective {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (peak : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, p ω * peak ω

/-- Defining equality for `stochasticPeakObjective`. -/
theorem stochasticPeakObjective_def {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (peak : Ω → ℝ) :
    stochasticPeakObjective p peak = ∑ ω : Ω, p ω * peak ω := by rfl

@[simp, grind =]
theorem stochasticPeakObjective_apply {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (peak : Ω → ℝ) :
    stochasticPeakObjective p peak = ∑ ω : Ω, p ω * peak ω := by rfl

/-- Monotonicity of `stochasticPeakObjective` in scenario peaks under nonnegative weights. -/
theorem stochasticPeakObjective_mono {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) {peak₁ peak₂ : Ω → ℝ} (hle : ∀ ω, peak₁ ω ≤ peak₂ ω) :
    stochasticPeakObjective p peak₁ ≤ stochasticPeakObjective p peak₂ :=
  Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hle ω) (hp ω)

/-- For a probability weight vector summing to `1`, a constant scenario peak `c` has expected value
`c`. -/
theorem stochasticPeakObjective_const {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∑ ω : Ω, p ω = 1) (c : ℝ) :
    stochasticPeakObjective p (fun _ ↦ c) = c := by
  rw [stochasticPeakObjective_def, ← Finset.sum_mul, hp, one_mul]

end SEIRMDynamics

/-! ## Multi-Population SEPIHRM Dynamics and Base Mobility Matrices -/

section SEPIHRMDynamics

/-- Printed multi-population SEPIHRM vector field on `EuclideanSpace ℝ (Fin K × Fin 7)` with
compartments `(0 = S, 1 = E, 2 = P, 3 = I, 4 = H, 5 = R, 6 = M)`, matching the printed equations
that omit $-\eta V_k(t)$ from $\dot{S}_k(t)$. -/
noncomputable def sepihrmFieldPrinted {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEPIHRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 7)) : EuclideanSpace ℝ (Fin K × Fin 7) :=
  WithLp.toLp 2 fun p : Fin K × Fin 7 ↦
    let k := p.1
    let infForce := (onsetSigmoid (c₁ k) (c₂ k) t * θ.α / N k) *
      (x (k, 0) - η * V k t) * (∑ r : Fin K, lam r k * x (r, 3))
    match p.2 with
    | ⟨0, _⟩ => -infForce
    | ⟨1, _⟩ => infForce - (θ.β + θ.δ₁) * x (k, 1)
    | ⟨2, _⟩ => θ.δ₁ * x (k, 1) - (θ.δ₂ + θ.γ₂) * x (k, 2)
    | ⟨3, _⟩ => θ.β * x (k, 1) - (θ.γ₁ + θ.δ₃) * x (k, 3)
    | ⟨4, _⟩ => θ.δ₂ * x (k, 2) + θ.δ₃ * x (k, 3) - θ.γ₃ * x (k, 4)
    | ⟨5, _⟩ => θ.γ₁ * x (k, 3) + θ.γ₂ * x (k, 2) + θ.γ₃ * x (k, 4)
    | ⟨6, _⟩ => η * V k t

/-- Defining equality for `sepihrmFieldPrinted`. -/
theorem sepihrmFieldPrinted_def {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEPIHRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 7)) :
    sepihrmFieldPrinted N lam c₁ c₂ η θ V t x =
      WithLp.toLp 2 fun p : Fin K × Fin 7 ↦
        let k := p.1
        let infForce := (onsetSigmoid (c₁ k) (c₂ k) t * θ.α / N k) *
          (x (k, 0) - η * V k t) * (∑ r : Fin K, lam r k * x (r, 3))
        match p.2 with
        | ⟨0, _⟩ => -infForce
        | ⟨1, _⟩ => infForce - (θ.β + θ.δ₁) * x (k, 1)
        | ⟨2, _⟩ => θ.δ₁ * x (k, 1) - (θ.δ₂ + θ.γ₂) * x (k, 2)
        | ⟨3, _⟩ => θ.β * x (k, 1) - (θ.γ₁ + θ.δ₃) * x (k, 3)
        | ⟨4, _⟩ => θ.δ₂ * x (k, 2) + θ.δ₃ * x (k, 3) - θ.γ₃ * x (k, 4)
        | ⟨5, _⟩ => θ.γ₁ * x (k, 3) + θ.γ₂ * x (k, 2) + θ.γ₃ * x (k, 4)
        | ⟨6, _⟩ => η * V k t := by rfl

/-- Mass-conservation discrepancy of `sepihrmFieldPrinted`: the seven compartment derivatives of
sub-population `k` sum to `η * V k t`, failing mass conservation whenever `η * V k t ≠ 0`. -/
theorem sum_sepihrmFieldPrinted_eq {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEPIHRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 7)) (k : Fin K) :
    ∑ c : Fin 7, sepihrmFieldPrinted N lam c₁ c₂ η θ V t x (k, c) = η * V k t := by
  rw [Fin.sum_univ_seven]
  simp only [sepihrmFieldPrinted_def, PiLp.toLp_apply]
  ring

/-- Mass-conserving coupled `K`-subpopulation SEPIHRM vector field on
`EuclideanSpace ℝ (Fin K × Fin 7)` with compartments `(0 = S, 1 = E, 2 = P, 3 = I, 4 = H, 5 = R,
6 = M)`, restoring the vaccination outflow term $-\eta V_k(t)$ in $\dot{S}_k(t)$. -/
noncomputable def sepihrmField {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEPIHRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 7)) : EuclideanSpace ℝ (Fin K × Fin 7) :=
  WithLp.toLp 2 fun p : Fin K × Fin 7 ↦
    let k := p.1
    let infForce := (onsetSigmoid (c₁ k) (c₂ k) t * θ.α / N k) *
      (x (k, 0) - η * V k t) * (∑ r : Fin K, lam r k * x (r, 3))
    match p.2 with
    | ⟨0, _⟩ => -η * V k t - infForce
    | ⟨1, _⟩ => infForce - (θ.β + θ.δ₁) * x (k, 1)
    | ⟨2, _⟩ => θ.δ₁ * x (k, 1) - (θ.δ₂ + θ.γ₂) * x (k, 2)
    | ⟨3, _⟩ => θ.β * x (k, 1) - (θ.γ₁ + θ.δ₃) * x (k, 3)
    | ⟨4, _⟩ => θ.δ₂ * x (k, 2) + θ.δ₃ * x (k, 3) - θ.γ₃ * x (k, 4)
    | ⟨5, _⟩ => θ.γ₁ * x (k, 3) + θ.γ₂ * x (k, 2) + θ.γ₃ * x (k, 4)
    | ⟨6, _⟩ => η * V k t

/-- Defining equality for `sepihrmField`. -/
theorem sepihrmField_def {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEPIHRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 7)) :
    sepihrmField N lam c₁ c₂ η θ V t x =
      WithLp.toLp 2 fun p : Fin K × Fin 7 ↦
        let k := p.1
        let infForce := (onsetSigmoid (c₁ k) (c₂ k) t * θ.α / N k) *
          (x (k, 0) - η * V k t) * (∑ r : Fin K, lam r k * x (r, 3))
        match p.2 with
        | ⟨0, _⟩ => -η * V k t - infForce
        | ⟨1, _⟩ => infForce - (θ.β + θ.δ₁) * x (k, 1)
        | ⟨2, _⟩ => θ.δ₁ * x (k, 1) - (θ.δ₂ + θ.γ₂) * x (k, 2)
        | ⟨3, _⟩ => θ.β * x (k, 1) - (θ.γ₁ + θ.δ₃) * x (k, 3)
        | ⟨4, _⟩ => θ.δ₂ * x (k, 2) + θ.δ₃ * x (k, 3) - θ.γ₃ * x (k, 4)
        | ⟨5, _⟩ => θ.γ₁ * x (k, 3) + θ.γ₂ * x (k, 2) + θ.γ₃ * x (k, 4)
        | ⟨6, _⟩ => η * V k t := by rfl

@[simp, grind =]
theorem sepihrmField_apply_S {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEPIHRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 7)) (k : Fin K) :
    sepihrmField N lam c₁ c₂ η θ V t x (k, 0) =
      -η * V k t - (onsetSigmoid (c₁ k) (c₂ k) t * θ.α / N k) *
        (x (k, 0) - η * V k t) * (∑ r : Fin K, lam r k * x (r, 3)) := by rfl

@[simp, grind =]
theorem sepihrmField_apply_E {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEPIHRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 7)) (k : Fin K) :
    sepihrmField N lam c₁ c₂ η θ V t x (k, 1) =
      (onsetSigmoid (c₁ k) (c₂ k) t * θ.α / N k) *
        (x (k, 0) - η * V k t) * (∑ r : Fin K, lam r k * x (r, 3)) -
        (θ.β + θ.δ₁) * x (k, 1) := by rfl

@[simp, grind =]
theorem sepihrmField_apply_P {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEPIHRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 7)) (k : Fin K) :
    sepihrmField N lam c₁ c₂ η θ V t x (k, 2) =
      θ.δ₁ * x (k, 1) - (θ.δ₂ + θ.γ₂) * x (k, 2) := by rfl

@[simp, grind =]
theorem sepihrmField_apply_I {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEPIHRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 7)) (k : Fin K) :
    sepihrmField N lam c₁ c₂ η θ V t x (k, 3) =
      θ.β * x (k, 1) - (θ.γ₁ + θ.δ₃) * x (k, 3) := by rfl

@[simp, grind =]
theorem sepihrmField_apply_H {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEPIHRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 7)) (k : Fin K) :
    sepihrmField N lam c₁ c₂ η θ V t x (k, 4) =
      θ.δ₂ * x (k, 2) + θ.δ₃ * x (k, 3) - θ.γ₃ * x (k, 4) := by rfl

@[simp, grind =]
theorem sepihrmField_apply_R {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEPIHRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 7)) (k : Fin K) :
    sepihrmField N lam c₁ c₂ η θ V t x (k, 5) =
      θ.γ₁ * x (k, 3) + θ.γ₂ * x (k, 2) + θ.γ₃ * x (k, 4) := by rfl

@[simp, grind =]
theorem sepihrmField_apply_M {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEPIHRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 7)) (k : Fin K) :
    sepihrmField N lam c₁ c₂ η θ V t x (k, 6) = η * V k t := by rfl

/-- Exact per-subpopulation mass conservation for the corrected `sepihrmField`. -/
theorem sum_sepihrmField_eq_zero {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEPIHRParam) (V : VaccinePolicy K)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin 7)) (k : Fin K) :
    ∑ c : Fin 7, sepihrmField N lam c₁ c₂ η θ V t x (k, c) = 0 := by
  rw [Fin.sum_univ_seven]
  simp only [sepihrmField_apply_S, sepihrmField_apply_E, sepihrmField_apply_P,
    sepihrmField_apply_I, sepihrmField_apply_H, sepihrmField_apply_R, sepihrmField_apply_M]
  ring

/-- Time continuity of `sepihrmField` on `Icc a b` for fixed state `x` whenever each vaccination
schedule `V k` is continuous on `Icc a b`. -/
theorem continuousOn_sepihrmField_time {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEPIHRParam) {V : VaccinePolicy K} {a b : ℝ}
    (hV : ∀ k, ContinuousOn (V k) (Icc a b)) (x : EuclideanSpace ℝ (Fin K × Fin 7)) :
    ContinuousOn (fun t ↦ sepihrmField N lam c₁ c₂ η θ V t x) (Icc a b) := by
  rw [show (fun t ↦ sepihrmField N lam c₁ c₂ η θ V t x) =
      (EuclideanSpace.equiv (Fin K × Fin 7) ℝ).symm ∘
        fun t p ↦ sepihrmField N lam c₁ c₂ η θ V t x p from rfl]
  refine (EuclideanSpace.equiv (Fin K × Fin 7) ℝ).symm.continuous.comp_continuousOn ?_
  rw [continuousOn_pi]
  intro ⟨k, c⟩
  have hVk := hV k
  have hu : ContinuousOn (onsetSigmoid (c₁ k) (c₂ k)) (Icc a b) :=
    (continuous_onsetSigmoid (c₁ k) (c₂ k)).continuousOn
  fin_cases c
  · simp only [Fin.zero_eta, sepihrmField_apply_S]; fun_prop
  · simp only [Fin.mk_one, sepihrmField_apply_E]; fun_prop
  · simp only [Fin.reduceFinMk, sepihrmField_apply_P]; exact continuousOn_const
  · simp only [Fin.reduceFinMk, sepihrmField_apply_I]; exact continuousOn_const
  · simp only [Fin.reduceFinMk, sepihrmField_apply_H]; exact continuousOn_const
  · simp only [Fin.reduceFinMk, sepihrmField_apply_R]; exact continuousOn_const
  · simp only [Fin.reduceFinMk, sepihrmField_apply_M]; fun_prop

/-- Upper bound `(α / N_k) * ∑ r, λ_r^k N_r` on the per-susceptible SEPIHRM infection hazard rate
in sub-population `k` across `multiPopSimplex K 7 N`. -/
noncomputable def sepihrmMaxHazard {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (θ : SEPIHRParam) (k : Fin K) : ℝ :=
  (θ.α / N k) * ∑ r : Fin K, lam r k * N r

/-- Defining equality for `sepihrmMaxHazard`. -/
theorem sepihrmMaxHazard_def {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (θ : SEPIHRParam) (k : Fin K) :
    sepihrmMaxHazard N lam θ k = (θ.α / N k) * ∑ r : Fin K, lam r k * N r := by rfl

/-- `sepihrmMaxHazard` is nonnegative for positive populations, nonnegative mobility, and `0 ≤ θ.α`.
-/
theorem sepihrmMaxHazard_nonneg {K : ℕ} {N : Fin K → ℝ} (hN : ∀ k, 0 < N k)
    {lam : Fin K → Fin K → ℝ} (hlam : ∀ r k, 0 ≤ lam r k)
    {θ : SEPIHRParam} (hα : 0 ≤ θ.α) (k : Fin K) :
    0 ≤ sepihrmMaxHazard N lam θ k :=
  mul_nonneg (div_nonneg hα (hN k).le)
    (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hlam r k) (hN r).le)

/-- Solution predicate for the mass-conserving multi-population SEPIHRM ODE on `[0, T]`. -/
def IsSEPIHRMSolOn {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEPIHRParam) (V : VaccinePolicy K)
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin K × Fin 7))
    (x : ℝ → EuclideanSpace ℝ (Fin K × Fin 7)) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt x (sepihrmField N lam c₁ c₂ η θ V t (x t)) (Icc 0 T) t) ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt x (sepihrmField N lam c₁ c₂ η θ V t (x t)) t)

/-- Defining equality for `IsSEPIHRMSolOn`. -/
theorem isSEPIHRMSolOn_def {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEPIHRParam) (V : VaccinePolicy K)
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin K × Fin 7))
    (x : ℝ → EuclideanSpace ℝ (Fin K × Fin 7)) :
    IsSEPIHRMSolOn N lam c₁ c₂ η θ V T x₀ x =
      (ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt x (sepihrmField N lam c₁ c₂ η θ V t (x t)) (Icc 0 T) t) ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt x (sepihrmField N lam c₁ c₂ η θ V t (x t)) t)) := by rfl

@[simp, grind =]
theorem isSEPIHRMSolOn_iff {K : ℕ} {N : Fin K → ℝ} {lam : Fin K → Fin K → ℝ}
    {c₁ c₂ : Fin K → ℝ} {η : ℝ} {θ : SEPIHRParam} {V : VaccinePolicy K}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin K × Fin 7)}
    {x : ℝ → EuclideanSpace ℝ (Fin K × Fin 7)} :
    IsSEPIHRMSolOn N lam c₁ c₂ η θ V T x₀ x ↔
      ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt x (sepihrmField N lam c₁ c₂ η θ V t (x t)) (Icc 0 T) t) ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt x (sepihrmField N lam c₁ c₂ η θ V t (x t)) t) := by rfl

/-- Every continuous SEPIHRM solution conserves total population in every sub-population `k`. -/
theorem IsSEPIHRMSolOn.sum_eq_const {K : ℕ} {N : Fin K → ℝ} {lam : Fin K → Fin K → ℝ}
    {c₁ c₂ : Fin K → ℝ} {η : ℝ} {θ : SEPIHRParam} {V : VaccinePolicy K}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin K × Fin 7)}
    {x : ℝ → EuclideanSpace ℝ (Fin K × Fin 7)}
    (hx : IsSEPIHRMSolOn N lam c₁ c₂ η θ V T x₀ x) (k : Fin K) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ c : Fin 7, x t (k, c) = ∑ c : Fin 7, x₀ (k, c) := by
  let proj : EuclideanSpace ℝ (Fin K × Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
    (EuclideanSpace.equiv (Fin 7) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun c : Fin 7 ↦ EuclideanSpace.proj (k, c))
  have hproj_apply : ∀ (z : EuclideanSpace ℝ (Fin K × Fin 7)) (c : Fin 7),
      proj z c = z (k, c) := fun _ _ ↦ rfl
  have hcont : ContinuousOn (fun s ↦ proj (x s)) (Icc 0 T) :=
    proj.continuous.comp_continuousOn hx.1
  have hderiv : ∀ s ∈ Ioo 0 T,
      HasDerivAt (fun r ↦ proj (x r)) (proj (sepihrmField N lam c₁ c₂ η θ V s (x s))) s :=
    fun s hs ↦ proj.hasFDerivAt.comp_hasDerivAt s (hx.2.2.2 s hs)
  have hsum := ODE.sum_eq_const_of_sum_deriv_eq_zero hcont hderiv
    (fun s _ ↦ sum_sepihrmField_eq_zero N lam c₁ c₂ η θ V s (x s) k) t ht
  simpa only [hproj_apply, hx.2.1] using hsum

/-- Total hospitalized count $\tilde{H}(t) = \sum_{k=1}^{\mathbb{K}} H_k(t)$ across all
sub-populations at time `t`. -/
def totalHospitalized {K : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin K × Fin 7)) (t : ℝ) : ℝ :=
  ∑ k : Fin K, x t (k, 4)

/-- Defining equality for `totalHospitalized`. -/
theorem totalHospitalized_def {K : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin K × Fin 7)) (t : ℝ) :
    totalHospitalized x t = ∑ k : Fin K, x t (k, 4) := by rfl

@[simp, grind =]
theorem totalHospitalized_apply {K : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin K × Fin 7)) (t : ℝ) :
    totalHospitalized x t = ∑ k : Fin K, x t (k, 4) := by rfl

/-- Continuity of `totalHospitalized x` on `Icc 0 T` whenever `x` is continuous on `Icc 0 T`. -/
theorem continuousOn_totalHospitalized {K : ℕ} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin K × Fin 7)} (hx : ContinuousOn x (Icc 0 T)) :
    ContinuousOn (totalHospitalized x) (Icc 0 T) := by
  have hcoord : ∀ k : Fin K, ContinuousOn (fun t ↦ x t (k, 4)) (Icc 0 T) := fun k ↦
    (EuclideanSpace.proj (k, (4 : Fin 7))).continuous.comp_continuousOn hx
  change ContinuousOn (fun t ↦ ∑ k : Fin K, x t (k, 4)) (Icc 0 T)
  fun_prop

/-- Peak total hospitalizations $\mathcal{H} = \sup_{t \in [0, T]} \tilde{H}(t)$ over `[0, T]`. -/
noncomputable def peakHospitalized {K : ℕ} (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin K × Fin 7)) : ℝ :=
  sSup (totalHospitalized x '' Icc 0 T)

/-- Defining equality for `peakHospitalized`. -/
theorem peakHospitalized_def {K : ℕ} (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin K × Fin 7)) :
    peakHospitalized T x = sSup (totalHospitalized x '' Icc 0 T) := by rfl

/-- For a continuous SEPIHRM trajectory on `[0, T]` (`0 ≤ T`), `totalHospitalized x` attains its
maximum `peakHospitalized T x` at some time `t ∈ Icc 0 T`. -/
theorem exists_time_totalHospitalized_eq_peakHospitalized {K : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin K × Fin 7)} (hx : ContinuousOn x (Icc 0 T)) :
    ∃ t ∈ Icc 0 T, totalHospitalized x t = peakHospitalized T x := by
  obtain ⟨tStar, htStar, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT)
    (continuousOn_totalHospitalized hx)
  refine ⟨tStar, htStar, ?_⟩
  rw [peakHospitalized_def]
  have hG : IsGreatest (totalHospitalized x '' Icc 0 T) (totalHospitalized x tStar) :=
    ⟨⟨tStar, htStar, rfl⟩, by rintro _ ⟨t, ht, rfl⟩; exact isMaxOn_iff.mp hmax t ht⟩
  exact hG.csSup_eq.symm

/-- Every timestamp `t ∈ Icc 0 T` satisfies `totalHospitalized x t ≤ peakHospitalized T x`. -/
theorem totalHospitalized_le_peakHospitalized {K : ℕ} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin K × Fin 7)} (hx : ContinuousOn x (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    totalHospitalized x t ≤ peakHospitalized T x := by
  rw [peakHospitalized_def]
  exact le_csSup (isCompact_Icc.image_of_continuousOn (continuousOn_totalHospitalized hx)).bddAbove
    ⟨t, ht, rfl⟩

/-- Exact epigraph characterization of `peakHospitalized` on `[0, T]` (`0 ≤ T`). -/
theorem peakHospitalized_le_iff_of_continuousOn {K : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin K × Fin 7)} (hx : ContinuousOn x (Icc 0 T)) (M : ℝ) :
    peakHospitalized T x ≤ M ↔ ∀ t ∈ Icc 0 T, totalHospitalized x t ≤ M := by
  constructor
  · intro hM t ht
    exact (totalHospitalized_le_peakHospitalized hx ht).trans hM
  · intro hall
    obtain ⟨tStar, htStar, hEq⟩ := exists_time_totalHospitalized_eq_peakHospitalized hT hx
    rw [← hEq]
    exact hall tStar htStar

/-- Base inter-population mobility matrix $M_{\mathbb{K}}$ with diagonal entries `1` and
off-diagonal entries `10⁻⁴`. -/
noncomputable def baseMobilityMatrix (K : ℕ) (r k : Fin K) : ℝ :=
  if r = k then 1 else (10 : ℝ)⁻¹ ^ 4

/-- Defining equality for `baseMobilityMatrix`. -/
theorem baseMobilityMatrix_def (K : ℕ) (r k : Fin K) :
    baseMobilityMatrix K r k = if r = k then 1 else (10 : ℝ)⁻¹ ^ 4 := by rfl

@[simp, grind =]
theorem baseMobilityMatrix_diag (K : ℕ) (k : Fin K) : baseMobilityMatrix K k k = 1 := by
  simp [baseMobilityMatrix_def]

/-- Off-diagonal entries of `baseMobilityMatrix K` equal `10⁻⁴`. -/
theorem baseMobilityMatrix_offDiag {K : ℕ} {r k : Fin K} (hne : r ≠ k) :
    baseMobilityMatrix K r k = (10 : ℝ)⁻¹ ^ 4 := by
  simp [baseMobilityMatrix_def, hne]

/-- Every entry of `baseMobilityMatrix K` is nonnegative. -/
theorem baseMobilityMatrix_nonneg (K : ℕ) (r k : Fin K) : 0 ≤ baseMobilityMatrix K r k := by
  rw [baseMobilityMatrix_def]
  split_ifs <;> positivity

/-- `baseMobilityMatrix K` is symmetric. -/
theorem baseMobilityMatrix_symm (K : ℕ) (r k : Fin K) :
    baseMobilityMatrix K r k = baseMobilityMatrix K k r := by
  simp only [baseMobilityMatrix_def, eq_comm]

end SEPIHRMDynamics

end Papers.arxiv_2307_00032
