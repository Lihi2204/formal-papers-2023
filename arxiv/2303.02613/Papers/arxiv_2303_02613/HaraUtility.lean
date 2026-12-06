module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chung-Han Hsieh, "On Data-Driven Drawdown Control with Restart Mechanism in Trading",
arXiv:2303.02613 (v1, submitted 2023-03-05; DOI: 10.1016/j.ifacol.2023.10.219),
https://arxiv.org/abs/2303.02613. Original paper copyright (c) 2023 Chung-Han Hsieh, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2303_02613.OptimalControl
public import Mathlib.Analysis.Convex.Deriv

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Consumption-Investment Objectives and HARA Expected Utility

Formalization of the finite-horizon consumption-investment objective, general expected-utility
drawdown control existence theorem, and the hyperbolic absolute risk aversion (HARA) utility class
(including Arrow–Pratt absolute risk aversion, strict monotonicity and strict concavity on its
natural positivity domain, quadratic, isoelastic, and exponential special cases, and a domain
counterexample) from Section 5 of Chung-Han Hsieh,
*On Data-Driven Drawdown Control with Restart Mechanism in Trading* (`arXiv:2303.02613v1`).

## Main declarations

- **Consumption-investment and general expected utility**:
  - `Papers.arxiv_2303_02613.consumptionInvestmentObjective`,
    `Papers.arxiv_2303_02613.consumptionInvestmentObjective_zero`,
    `Papers.arxiv_2303_02613.accountValueWithConsumption`,
    `Papers.arxiv_2303_02613.consumptionModulationState`,
    `Papers.arxiv_2303_02613.consumptionModulationValue`,
    `Papers.arxiv_2303_02613.consumptionModulationPolicy`,
    `Papers.arxiv_2303_02613.consumptionModulationValue_eq_accountValueWithConsumption`,
    `Papers.arxiv_2303_02613.consumptionModulationValue_eq_prod_mul`,
    `Papers.arxiv_2303_02613.expectedConsumptionInvestment`,
    `Papers.arxiv_2303_02613.expectedConsumptionInvestment_zero`,
    `Papers.arxiv_2303_02613.exists_maximizer_expectedConsumptionInvestment`,
    `Papers.arxiv_2303_02613.expectedUtility`,
    `Papers.arxiv_2303_02613.exists_maximizer_expectedUtility`.
- **HARA utility, calculus, Arrow–Pratt risk aversion, and special cases**:
  - `Papers.arxiv_2303_02613.haraUtility`, `Papers.arxiv_2303_02613.haraUtility_theta_zero`,
    `Papers.arxiv_2303_02613.haraDomain`,
    `Papers.arxiv_2303_02613.mem_haraDomain_iff`,
    `Papers.arxiv_2303_02613.Ici_zero_subset_haraDomain`,
    `Papers.arxiv_2303_02613.haraUtility_hasDerivAt`,
    `Papers.arxiv_2303_02613.continuousOn_haraUtility`,
    `Papers.arxiv_2303_02613.haraUtility_absRiskAversion`,
    `Papers.arxiv_2303_02613.strictMonoOn_haraUtility`,
    `Papers.arxiv_2303_02613.strictConcaveOn_haraUtility`,
    `Papers.arxiv_2303_02613.concaveOn_haraUtility`,
    `Papers.arxiv_2303_02613.exists_maximizer_expectedHaraUtility`,
    `Papers.arxiv_2303_02613.haraUtility_quadratic_eq`,
    `Papers.arxiv_2303_02613.strictMonoOn_haraUtility_quadratic`,
    `Papers.arxiv_2303_02613.strictConcaveOn_haraUtility_quadratic`,
    `Papers.arxiv_2303_02613.haraUtility_isoelastic_eq`,
    `Papers.arxiv_2303_02613.tendsto_haraUtility_isoelastic`,
    `Papers.arxiv_2303_02613.strictMonoOn_haraUtility_isoelastic`,
    `Papers.arxiv_2303_02613.strictConcaveOn_haraUtility_isoelastic`,
    `Papers.arxiv_2303_02613.tendsto_haraUtility_exponential`,
    `Papers.arxiv_2303_02613.exists_haraUtility_not_monotone_on_univ`.

## Source correspondence

- Section 5, Concluding Remarks (`IFAC_drawdown_restart_submitted_ver.tex:568-590`):
  `consumptionInvestmentObjective`, `accountValueWithConsumption`,
  `consumptionModulationValue`, `expectedConsumptionInvestment`,
  `exists_maximizer_expectedConsumptionInvestment`, `expectedUtility`,
  `exists_maximizer_expectedUtility`, `haraUtility`, `haraUtility_theta_zero`, `haraDomain`,
  `haraUtility_absRiskAversion`, `strictMonoOn_haraUtility`, `strictConcaveOn_haraUtility`,
  `exists_maximizer_expectedHaraUtility`, `haraUtility_quadratic_eq`,
  `haraUtility_isoelastic_eq`, `tendsto_haraUtility_isoelastic`,
  `tendsto_haraUtility_exponential`, `exists_haraUtility_not_monotone_on_univ`.

## Formalization Notes

- **Domain and parameter restrictions for HARA utility (`arXiv:2303.02613v1`, Section 5)**:
  Section 5 writes $U : \mathbb{R} \to \mathbb{R}$ as
  $U(x) = \frac{1-\theta}{\theta}\left(\frac{ax}{1-\theta}+b\right)^\theta$ for $a, b > 0$ and
  $\theta < 1$. For $\theta < 1$ with $\theta \neq 0$, the expression changes sign / loses
  monotonicity and concavity outside the positivity half-line $ax/(1-\theta) + b > 0$
  (`exists_haraUtility_not_monotone_on_univ`, with quadratic $\theta = 2 > 1$ also lying outside
  $\theta < 1$). Restricted to `haraDomain a b θ = Set.Ioi (-b * (1 - θ) / a)` (which contains
  `[0, ∞)`, and hence all terminal account values $V(N) > 0$), `strictMonoOn_haraUtility` and
  `strictConcaveOn_haraUtility` establish strict monotonicity and strict concavity for all
  $a, b > 0$ and $\theta < 1$ with $\theta \neq 0$, while quadratic utility ($\theta = 2$),
  isoelastic utility ($b \to 0^+$ / $b = 0$), and exponential utility ($\theta \to -\infty$) hold
  on their natural domains.
-/

public section

namespace Papers.arxiv_2303_02613

open MeasureTheory ProbabilityTheory

/-! ### Consumption-investment, expected utility, and HARA utility -/

/-- Finite-horizon expected consumption-investment objective
`E[∑_{k=0}^{T-1} U₁(c(k)) + U₂(V(N))]`. -/
noncomputable def consumptionInvestmentObjective {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U₁ U₂ : ℝ → ℝ) (c V : ℕ → Ω → ℝ) (T N : ℕ) : ℝ :=
  ∫ ω, (∑ k ∈ Finset.range T, U₁ (c k ω)) + U₂ (V N ω) ∂P

/-- Unfolding lemma for `consumptionInvestmentObjective`. -/
theorem consumptionInvestmentObjective_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U₁ U₂ : ℝ → ℝ) (c V : ℕ → Ω → ℝ) (T N : ℕ) :
    consumptionInvestmentObjective P U₁ U₂ c V T N =
      ∫ ω, (∑ k ∈ Finset.range T, U₁ (c k ω)) + U₂ (V N ω) ∂P :=
  (rfl)

/-- Expected terminal utility `E[U(V_γ(N))]` under the drawdown modulation policy with constant
gain `γ`. -/
noncomputable def expectedUtility {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : ℝ → ℝ) (v₀ dmax : ℝ) (X rf : ℕ → Ω → ℝ) (γ : ℝ) (N : ℕ) : ℝ :=
  ∫ ω, U (modulationValue v₀ dmax (X · ω) (rf · ω) (fun _ ↦ γ) N) ∂P

/-- Unfolding lemma for `expectedUtility`. -/
theorem expectedUtility_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : ℝ → ℝ) (v₀ dmax : ℝ) (X rf : ℕ → Ω → ℝ) (γ : ℝ) (N : ℕ) :
    expectedUtility P U v₀ dmax X rf γ N =
      ∫ ω, U (modulationValue v₀ dmax (X · ω) (rf · ω) (fun _ ↦ γ) N) ∂P :=
  (rfl)

/-- When the consumption horizon is zero (`T = 0`), `consumptionInvestmentObjective` along
`modulationValue` specializes directly to `expectedUtility`. -/
theorem consumptionInvestmentObjective_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U₁ U₂ : ℝ → ℝ) (c : ℕ → Ω → ℝ)
    (v₀ dmax : ℝ) (X rf : ℕ → Ω → ℝ) (γ : ℝ) (N : ℕ) :
    consumptionInvestmentObjective P U₁ U₂ c
        (fun k ω ↦ modulationValue v₀ dmax (X · ω) (rf · ω) (fun _ ↦ γ) k) 0 N =
      expectedUtility P U₂ v₀ dmax X rf γ N := by
  simp [consumptionInvestmentObjective_def, expectedUtility_def]

/-- Discrete-time two-asset account value recursion with stage consumption `c(k)` withdrawn
prior to portfolio rebalancing at stages `k < T`. -/
def accountValueWithConsumption (v₀ : ℝ) (X rf u c : ℕ → ℝ) (T : ℕ) : ℕ → ℝ
  | 0 => v₀
  | k + 1 =>
    let v := accountValueWithConsumption v₀ X rf u c T k
    let vPost := if k < T then v - c k else v
    vPost + u k * X k + (vPost - u k) * rf k

@[simp, grind =]
theorem accountValueWithConsumption_zero (v₀ : ℝ) (X rf u c : ℕ → ℝ) (T : ℕ) :
    accountValueWithConsumption v₀ X rf u c T 0 = v₀ :=
  (rfl)

@[simp, grind =]
theorem accountValueWithConsumption_succ (v₀ : ℝ) (X rf u c : ℕ → ℝ) (T k : ℕ) :
    accountValueWithConsumption v₀ X rf u c T (k + 1) =
      let v := accountValueWithConsumption v₀ X rf u c T k
      let vPost := if k < T then v - c k else v
      vPost + u k * X k + (vPost - u k) * rf k :=
  (rfl)

/-- Coupled state `(V(k), m(k))` for the drawdown modulation policy with proportional stage
consumption `c(k) = cRate(k) * V(k)` withdrawn prior to rebalancing at stages `k < T`. -/
noncomputable def consumptionModulationState (v₀ dmax : ℝ) (cRate : ℕ → ℝ)
    (X rf γ : ℕ → ℝ) (T : ℕ) : ℕ → ℝ × ℝ
  | 0 => (v₀, v₀)
  | k + 1 =>
    let (v, m) := consumptionModulationState v₀ dmax cRate X rf γ T k
    let factor := if k < T then 1 - cRate k else 1
    let vPost := factor * v
    let mPost := factor * m
    let d := (mPost - vPost) / mPost
    let u := γ k * drawdownModulator dmax d * vPost
    let v' := vPost + u * X k + (vPost - u) * rf k
    (v', max mPost v')

/-- Account value sequence `V_cons(k)` generated by the drawdown modulation policy with
proportional stage consumption `cRate`. -/
noncomputable def consumptionModulationValue (v₀ dmax : ℝ) (cRate : ℕ → ℝ)
    (X rf γ : ℕ → ℝ) (T k : ℕ) : ℝ :=
  (consumptionModulationState v₀ dmax cRate X rf γ T k).1

/-- Unfolding lemma for `consumptionModulationValue`. -/
theorem consumptionModulationValue_def (v₀ dmax : ℝ) (cRate : ℕ → ℝ)
    (X rf γ : ℕ → ℝ) (T k : ℕ) :
    consumptionModulationValue v₀ dmax cRate X rf γ T k =
      (consumptionModulationState v₀ dmax cRate X rf γ T k).1 :=
  (rfl)

@[simp, grind =]
theorem consumptionModulationValue_zero (v₀ dmax : ℝ) (cRate : ℕ → ℝ)
    (X rf γ : ℕ → ℝ) (T : ℕ) :
    consumptionModulationValue v₀ dmax cRate X rf γ T 0 = v₀ :=
  (rfl)

/-- Risky dollar allocation `u(k)` of the drawdown modulation policy with proportional stage
consumption `cRate`. -/
noncomputable def consumptionModulationPolicy (v₀ dmax : ℝ) (cRate : ℕ → ℝ)
    (X rf γ : ℕ → ℝ) (T k : ℕ) : ℝ :=
  let (v, m) := consumptionModulationState v₀ dmax cRate X rf γ T k
  let factor := if k < T then 1 - cRate k else 1
  let vPost := factor * v
  let mPost := factor * m
  γ k * drawdownModulator dmax ((mPost - vPost) / mPost) * vPost

/-- `consumptionModulationValue` satisfies the `accountValueWithConsumption` recursion under stage
consumption `c(k) = cRate(k) * V_cons(k)` and risky allocation
`u(k) = consumptionModulationPolicy ... k`. -/
theorem consumptionModulationValue_eq_accountValueWithConsumption (v₀ dmax : ℝ) (cRate : ℕ → ℝ)
    (X rf γ : ℕ → ℝ) (T k : ℕ) :
    consumptionModulationValue v₀ dmax cRate X rf γ T k =
      accountValueWithConsumption v₀ X rf
        (consumptionModulationPolicy v₀ dmax cRate X rf γ T)
        (fun j ↦ cRate j * consumptionModulationValue v₀ dmax cRate X rf γ T j) T k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [consumptionModulationValue_def, consumptionModulationState,
      accountValueWithConsumption_succ, ← ih]
    dsimp only [consumptionModulationPolicy, consumptionModulationValue]
    split_ifs <;> ring_nf

private lemma consumptionModulationState_eq_prod_mul {v₀ dmax : ℝ} {cRate : ℕ → ℝ}
    {X rf γ : ℕ → ℝ} {T : ℕ} (hcRate : ∀ j < T, cRate j ≤ 1) (k : ℕ) :
    consumptionModulationState v₀ dmax cRate X rf γ T k =
      ((∏ j ∈ Finset.range (min k T), (1 - cRate j)) * (modulationState v₀ dmax X rf γ k).1,
       (∏ j ∈ Finset.range (min k T), (1 - cRate j)) * (modulationState v₀ dmax X rf γ k).2) := by
  induction k with
  | zero => simp [consumptionModulationState, modulationState_zero]
  | succ k ih =>
    let P : ℕ → ℝ := fun n ↦ ∏ j ∈ Finset.range (min n T), (1 - cRate j)
    let factor : ℝ := if k < T then 1 - cRate k else 1
    have hP_nonneg : ∀ n, 0 ≤ P n := fun n ↦ Finset.prod_nonneg fun j hj ↦
      sub_nonneg.mpr (hcRate j ((Finset.mem_range.mp hj).trans_le (min_le_right n T)))
    have hP_succ : P (k + 1) = factor * P k := by
      dsimp only [P, factor]
      by_cases hk : k < T
      · have hmin1 : min (k + 1) T = k + 1 := Nat.min_eq_left hk
        have hmin2 : min k T = k := Nat.min_eq_left hk.le
        simp only [hk, ↓reduceIte, hmin1, hmin2, Finset.prod_range_succ, mul_comm]
      · have hkT : T ≤ k := Nat.le_of_not_lt hk
        have hmin1 : min (k + 1) T = T := Nat.min_eq_right (hkT.trans (Nat.le_succ k))
        have hmin2 : min k T = T := Nat.min_eq_right hkT
        simp only [hk, ↓reduceIte, hmin1, hmin2, one_mul]
    rw [consumptionModulationState, ih]
    dsimp only
    change (let vPost := factor * (P k * (modulationState v₀ dmax X rf γ k).1)
      let mPost := factor * (P k * (modulationState v₀ dmax X rf γ k).2)
      let d := (mPost - vPost) / mPost
      let u := γ k * drawdownModulator dmax d * vPost
      let v' := vPost + u * X k + (vPost - u) * rf k
      (v', max mPost v')) =
      (P (k + 1) * (modulationState v₀ dmax X rf γ (k + 1)).1,
       P (k + 1) * (modulationState v₀ dmax X rf γ (k + 1)).2)
    have hvPost : factor * (P k * (modulationState v₀ dmax X rf γ k).1) =
        P (k + 1) * (modulationState v₀ dmax X rf γ k).1 := by rw [hP_succ, mul_assoc]
    have hmPost : factor * (P k * (modulationState v₀ dmax X rf γ k).2) =
        P (k + 1) * (modulationState v₀ dmax X rf γ k).2 := by rw [hP_succ, mul_assoc]
    rw [hvPost, hmPost]
    dsimp only
    by_cases hP0 : P (k + 1) = 0
    · simp [hP0]
    · have h_dd : (P (k + 1) * (modulationState v₀ dmax X rf γ k).2 -
          P (k + 1) * (modulationState v₀ dmax X rf γ k).1) /
          (P (k + 1) * (modulationState v₀ dmax X rf γ k).2) =
          ((modulationState v₀ dmax X rf γ k).2 - (modulationState v₀ dmax X rf γ k).1) /
            (modulationState v₀ dmax X rf γ k).2 := by
        rw [← mul_sub, mul_div_mul_left _ _ hP0]
      rw [h_dd, modulationState_succ]
      dsimp only
      refine Prod.ext (by ring) ?_
      have hv' : P (k + 1) * (modulationState v₀ dmax X rf γ k).1 +
          γ k * drawdownModulator dmax
            (((modulationState v₀ dmax X rf γ k).2 - (modulationState v₀ dmax X rf γ k).1) /
              (modulationState v₀ dmax X rf γ k).2) *
            (P (k + 1) * (modulationState v₀ dmax X rf γ k).1) * X k +
          (P (k + 1) * (modulationState v₀ dmax X rf γ k).1 -
            γ k * drawdownModulator dmax
              (((modulationState v₀ dmax X rf γ k).2 - (modulationState v₀ dmax X rf γ k).1) /
                (modulationState v₀ dmax X rf γ k).2) *
              (P (k + 1) * (modulationState v₀ dmax X rf γ k).1)) * rf k =
          P (k + 1) * ((modulationState v₀ dmax X rf γ k).1 +
            γ k * drawdownModulator dmax
              (((modulationState v₀ dmax X rf γ k).2 - (modulationState v₀ dmax X rf γ k).1) /
                (modulationState v₀ dmax X rf γ k).2) *
              (modulationState v₀ dmax X rf γ k).1 * X k +
            ((modulationState v₀ dmax X rf γ k).1 -
              γ k * drawdownModulator dmax
                (((modulationState v₀ dmax X rf γ k).2 - (modulationState v₀ dmax X rf γ k).1) /
                  (modulationState v₀ dmax X rf γ k).2) *
                (modulationState v₀ dmax X rf γ k).1) * rf k) := by ring
      rw [hv', ← mul_max_of_nonneg _ _ (hP_nonneg (k + 1))]

/-- For consumption rates `cRate j ≤ 1` (`j < T`), `consumptionModulationValue` equals the
cumulative post-consumption retention factor `∏_{j < min k T} (1 - cRate j)` times the unreduced
`modulationValue`. -/
theorem consumptionModulationValue_eq_prod_mul {v₀ dmax : ℝ} {cRate : ℕ → ℝ}
    {X rf γ : ℕ → ℝ} {T : ℕ} (hcRate : ∀ j < T, cRate j ≤ 1) (k : ℕ) :
    consumptionModulationValue v₀ dmax cRate X rf γ T k =
      (∏ j ∈ Finset.range (min k T), (1 - cRate j)) * modulationValue v₀ dmax X rf γ k := by
  rw [consumptionModulationValue_def, modulationValue_def,
    consumptionModulationState_eq_prod_mul hcRate]

/-- Finite-horizon expected consumption-investment objective under the drawdown modulation policy
with proportional stage consumption `c(k) = cRate(k) * V_cons(k)` withdrawn prior to rebalancing at
each stage `k < T`. -/
noncomputable def expectedConsumptionInvestment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U₁ U₂ : ℝ → ℝ) (cRate : ℕ → ℝ)
    (v₀ dmax : ℝ) (X rf : ℕ → Ω → ℝ) (γ : ℝ) (T N : ℕ) : ℝ :=
  consumptionInvestmentObjective P U₁ U₂
    (fun k ω ↦
      cRate k * consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T k)
    (fun k ω ↦
      consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T k) T N

/-- Unfolding lemma for `expectedConsumptionInvestment`. -/
theorem expectedConsumptionInvestment_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U₁ U₂ : ℝ → ℝ) (cRate : ℕ → ℝ)
    (v₀ dmax : ℝ) (X rf : ℕ → Ω → ℝ) (γ : ℝ) (T N : ℕ) :
    expectedConsumptionInvestment P U₁ U₂ cRate v₀ dmax X rf γ T N =
      ∫ ω, (∑ k ∈ Finset.range T,
          U₁ (cRate k *
            consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T k)) +
        U₂ (consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T N) ∂P :=
  (rfl)

/-- When the consumption horizon is zero (`T = 0`), `expectedConsumptionInvestment` reduces directly
to `expectedUtility`. -/
theorem expectedConsumptionInvestment_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U₁ U₂ : ℝ → ℝ) (cRate : ℕ → ℝ)
    (v₀ dmax : ℝ) (X rf : ℕ → Ω → ℝ) (γ : ℝ) (N : ℕ) :
    expectedConsumptionInvestment P U₁ U₂ cRate v₀ dmax X rf γ 0 N =
      expectedUtility P U₂ v₀ dmax X rf γ N := by
  have hV : ∀ ω, consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) 0 N =
      modulationValue v₀ dmax (X · ω) (rf · ω) (fun _ ↦ γ) N := fun ω ↦ by
    rw [consumptionModulationValue_eq_prod_mul (fun j hj ↦ (Nat.not_lt_zero j hj).elim)]
    simp
  simp [expectedConsumptionInvestment_def, expectedUtility_def, hV]

/-- Existence of a maximizer `γ_star ∈ feasibleGainSet Xmin Xmax rfMin rfMax` for the
consumption-investment drawdown control objective with `T ≤ N` and proportional consumption rates
`cRate k ∈ [0, 1]` when `U₁` and `U₂` are continuous on `[0, ∞)`, under almost-sure market bounds.
-/
theorem exists_maximizer_expectedConsumptionInvestment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {U₁ U₂ : ℝ → ℝ}
    (hU₁ : ContinuousOn U₁ (Set.Ici 0)) (hU₂ : ContinuousOn U₂ (Set.Ici 0))
    {T N : ℕ} {cRate : ℕ → ℝ} (hcRate : ∀ k < T, cRate k ∈ Set.Icc 0 1) (hTN : T ≤ N)
    {v₀ Xmin Xmax dmax rfMin rfMax : ℝ} {X rf : ℕ → Ω → ℝ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrfMin : 0 ≤ rfMin) (hrf_le : rfMin ≤ rfMax) (hrfMax : rfMax < Xmax)
    (hX_meas : ∀ j < N, AEMeasurable (X j) P) (hrf_meas : ∀ j < N, AEMeasurable (rf j) P)
    (hX : ∀ᵐ ω ∂P, ∀ j < N, X j ω ∈ Set.Icc Xmin Xmax)
    (hrf : ∀ᵐ ω ∂P, ∀ j < N, rf j ω ∈ Set.Icc rfMin rfMax) :
    ∃ γ_star ∈ feasibleGainSet Xmin Xmax rfMin rfMax,
      IsMaxOn (fun γ ↦ expectedConsumptionInvestment P U₁ U₂ cRate v₀ dmax X rf γ T N)
        (feasibleGainSet Xmin Xmax rfMin rfMax) γ_star := by
  set B : ℝ :=
    1 + rfMax + max (1 / (Xmax - rfMin)) (1 / (|Xmin| + rfMax)) * dmax * (Xmax - Xmin)
  have hB_ge1 : 1 ≤ B := by
    have h1 : 0 ≤ max (1 / (Xmax - rfMin)) (1 / (|Xmin| + rfMax)) :=
      le_max_of_le_left (div_nonneg zero_le_one (by linarith [hrf_le, hrfMax]))
    have h2 : 0 ≤ max (1 / (Xmax - rfMin)) (1 / (|Xmin| + rfMax)) * dmax * (Xmax - Xmin) :=
      mul_nonneg (mul_nonneg h1 hdmax.1.le) (by linarith [hXmin_lt, hrfMax])
    linarith [hrfMin.trans hrf_le]
  let retention : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range (min k T), (1 - cRate j)
  have hprod_mem : ∀ m ≤ T, (∏ j ∈ Finset.range m, (1 - cRate j)) ∈ Set.Icc (0 : ℝ) 1 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ]
      have ihm := ih (Nat.le_of_lt hm)
      have hm_mem : 1 - cRate m ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (hcRate m hm).2, by linarith [(hcRate m hm).1]⟩
      exact ⟨mul_nonneg ihm.1 hm_mem.1, by nlinarith [ihm.1, ihm.2, hm_mem.1, hm_mem.2]⟩
  have hret_mem : ∀ k, retention k ∈ Set.Icc 0 1 := fun k ↦ hprod_mem (min k T) (min_le_right k T)
  have hV_eq_ret : ∀ ω γ k,
      consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T k =
        retention k * modulationValue v₀ dmax (X · ω) (rf · ω) (fun _ ↦ γ) k :=
    fun ω γ k ↦ consumptionModulationValue_eq_prod_mul (fun j hj ↦ (hcRate j hj).2) k
  let upper : ℝ := v₀ * B ^ N
  have hV_mem_stage : ∀ {ω : Ω} {γ : ℝ} {k : ℕ}, k ≤ N →
      (∀ j < N, X j ω ∈ Set.Icc Xmin Xmax) → (∀ j < N, rf j ω ∈ Set.Icc rfMin rfMax) →
      γ ∈ feasibleGainSet Xmin Xmax rfMin rfMax →
      consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T k ∈
        Set.Icc 0 upper := by
    intro ω γ k hk hXω hrfω hγ
    have hpos := totalReturn_pos hv₀ hXmin_lt hdmax hrfMin hrfMax hγ
      (fun j hj ↦ hXω j (hj.trans_le hk)) (fun j hj ↦ hrfω j (hj.trans_le hk))
    have hle := totalReturn_le_pow hv₀ hXmin_lt hdmax hrfMin hrf_le hrfMax hγ
      (fun j hj ↦ hXω j (hj.trans_le hk)) (fun j hj ↦ hrfω j (hj.trans_le hk))
    rw [totalReturn_def, lt_div_iff₀ hv₀, zero_mul] at hpos
    rw [totalReturn_def, div_le_iff₀ hv₀] at hle
    have hmod_le : modulationValue v₀ dmax (X · ω) (rf · ω) (fun _ ↦ γ) k ≤ upper := by
      refine hle.trans ?_
      rw [mul_comm (B ^ k) v₀]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB_ge1 hk) hv₀.le
    rw [hV_eq_ret]
    refine ⟨mul_nonneg (hret_mem k).1 hpos.le, ?_⟩
    exact (mul_le_of_le_one_left hpos.le (hret_mem k).2).trans hmod_le
  have hK₁ : IsCompact (U₁ '' Set.Icc 0 upper) :=
    isCompact_Icc.image_of_continuousOn (hU₁.mono Set.Icc_subset_Ici_self)
  have hK₂ : IsCompact (U₂ '' Set.Icc 0 upper) :=
    isCompact_Icc.image_of_continuousOn (hU₂.mono Set.Icc_subset_Ici_self)
  obtain ⟨M₁, hM₁⟩ := hK₁.bddAbove; obtain ⟨m₁, hm₁⟩ := hK₁.bddBelow
  obtain ⟨M₂, hM₂⟩ := hK₂.bddAbove; obtain ⟨m₂, hm₂⟩ := hK₂.bddBelow
  let C₁ : ℝ := max |m₁| |M₁|; let C₂ : ℝ := max |m₂| |M₂|
  let bound : ℝ := (T : ℝ) * C₁ + C₂
  have hcont : ContinuousOn
      (fun γ ↦ expectedConsumptionInvestment P U₁ U₂ cRate v₀ dmax X rf γ T N)
      (feasibleGainSet Xmin Xmax rfMin rfMax) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ bound) ?_ ?_ (integrable_const bound) ?_
    · intro γ hγ
      have hdom₁ : Continuous ((Set.Ici (0 : ℝ)).domRestrict U₁) :=
        continuousOn_iff_continuous_domRestrict.mp hU₁
      have hdom₂ : Continuous ((Set.Ici (0 : ℝ)).domRestrict U₂) :=
        continuousOn_iff_continuous_domRestrict.mp hU₂
      have hterm_meas : ∀ k ∈ Finset.range T, AEMeasurable (fun ω ↦
          U₁ (max (cRate k *
            consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T k) 0)) P := by
        intro k hk
        have hkN : k < N := (Finset.mem_range.mp hk).trans_le hTN
        have hV := ((aemeasurable_modulationValue (fun j hj ↦ hX_meas j (hj.trans hkN))
          (fun j hj ↦ hrf_meas j (hj.trans hkN)) (v₀ := v₀) (dmax := dmax)
          (γ := fun _ ↦ γ)).const_mul (retention k)).const_mul (cRate k)
        have hV' : AEMeasurable (fun ω ↦ cRate k *
            consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T k) P := by
          simpa only [hV_eq_ret] using hV
        have hmem : ∀ ω, max (cRate k *
            consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T k) 0 ∈
            Set.Ici (0 : ℝ) := fun ω ↦ le_max_right _ _
        have hsub : AEMeasurable (Set.codRestrict (fun ω ↦
            max (cRate k *
              consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T k) 0)
            (Set.Ici (0 : ℝ)) hmem) P :=
          (hV'.max aemeasurable_const).subtype_mk
        exact hdom₁.measurable.comp_aemeasurable hsub
      have hmeas_sum : AEMeasurable (fun ω ↦ ∑ k ∈ Finset.range T,
          U₁ (max (cRate k *
            consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T k) 0)) P :=
        Finset.aemeasurable_fun_sum (Finset.range T) hterm_meas
      have hV_N : AEMeasurable (fun ω ↦
          consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T N) P := by
        simpa only [hV_eq_ret] using (aemeasurable_modulationValue hX_meas hrf_meas (v₀ := v₀)
          (dmax := dmax) (γ := fun _ ↦ γ)).const_mul (retention N)
      have hmem₂ : ∀ ω, max
          (consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T N) 0 ∈
          Set.Ici (0 : ℝ) := fun ω ↦ le_max_right _ _
      have hsub₂ : AEMeasurable (Set.codRestrict (fun ω ↦
          max (consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T N) 0)
          (Set.Ici (0 : ℝ)) hmem₂) P :=
        (hV_N.max aemeasurable_const).subtype_mk
      have hmeas₂ : AEMeasurable (fun ω ↦
          U₂ (max
            (consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T N) 0)) P :=
        hdom₂.measurable.comp_aemeasurable hsub₂
      have hmeas_ext : AEStronglyMeasurable (fun ω ↦
          (∑ k ∈ Finset.range T,
            U₁ (max (cRate k *
              consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T k) 0)) +
          U₂ (max
            (consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T N) 0)) P :=
        (hmeas_sum.add hmeas₂).aestronglyMeasurable
      refine hmeas_ext.congr ?_
      filter_upwards [hX, hrf] with ω hXω hrfω
      have hV_nonneg : ∀ k ≤ N,
          0 ≤ consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T k :=
        fun k hk ↦ (hV_mem_stage hk hXω hrfω hγ).1
      rw [Finset.sum_congr rfl fun k hk ↦ ?_, max_eq_left (hV_nonneg N le_rfl)]
      have hkT := Finset.mem_range.mp hk
      rw [max_eq_left (mul_nonneg (hcRate k hkT).1 (hV_nonneg k (hkT.le.trans hTN)))]
    · intro γ hγ
      filter_upwards [hX, hrf] with ω hXω hrfω
      have hterm1 : ∀ k ∈ Finset.range T,
          ‖U₁ (cRate k *
            consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T k)‖ ≤ C₁ := by
        intro k hk
        have hkT := Finset.mem_range.mp hk
        have hkmem := hV_mem_stage (hkT.le.trans hTN) hXω hrfω hγ
        have hprod_le : cRate k *
            consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T k ≤ upper :=
          (mul_le_of_le_one_left hkmem.1 (hcRate k hkT).2).trans hkmem.2
        have hUmem : U₁ (cRate k *
            consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T k) ∈
            U₁ '' Set.Icc 0 upper :=
          ⟨_, ⟨mul_nonneg (hcRate k hkT).1 hkmem.1, hprod_le⟩, rfl⟩
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hm₁ hUmem, neg_abs_le m₁, le_max_left |m₁| |M₁|],
          by linarith [hM₁ hUmem, le_abs_self M₁, le_max_right |m₁| |M₁|]⟩
      have hU2mem :
          U₂ (consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T N) ∈
            U₂ '' Set.Icc 0 upper := ⟨_, hV_mem_stage le_rfl hXω hrfω hγ, rfl⟩
      have hterm2 :
          ‖U₂ (consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T N)‖ ≤
            C₂ := by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hm₂ hU2mem, neg_abs_le m₂, le_max_left |m₂| |M₂|],
          by linarith [hM₂ hU2mem, le_abs_self M₂, le_max_right |m₂| |M₂|]⟩
      have hsum_norm : ‖∑ k ∈ Finset.range T,
          U₁ (cRate k *
            consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T k)‖ ≤
          (T : ℝ) * C₁ :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm1).trans_eq (by simp))
      exact (norm_add_le _ _).trans (add_le_add hsum_norm hterm2)
    · filter_upwards [hX, hrf] with ω hXω hrfω
      have hcont_stage : ∀ k ≤ N, ContinuousOn
          (fun γ ↦ consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T k)
          (feasibleGainSet Xmin Xmax rfMin rfMax) := fun k hk ↦ by
        simp only [hV_eq_ret, modulationValue_def]
        exact continuousOn_const.mul (continuous_fst.continuousOn.comp
          (continuousOn_modulationState hv₀ hXmin_lt hdmax hrfMin hrfMax
            (fun j hj ↦ hXω j (hj.trans_le hk)) (fun j hj ↦ hrfω j (hj.trans_le hk)))
          (Set.mapsTo_univ _ _))
      have hcont_sum : ∀ m ≤ T, ContinuousOn (fun γ ↦ ∑ k ∈ Finset.range m,
          U₁ (cRate k *
            consumptionModulationValue v₀ dmax cRate (X · ω) (rf · ω) (fun _ ↦ γ) T k))
          (feasibleGainSet Xmin Xmax rfMin rfMax) := by
        intro m hm
        induction m with
        | zero => simp [continuousOn_const]
        | succ m ih =>
          simp only [Finset.sum_range_succ]
          refine (ih (Nat.le_of_lt hm)).add ?_
          have hmT : m < T := hm
          exact hU₁.comp (continuousOn_const.mul (hcont_stage m (hmT.le.trans hTN)))
            fun γ hγ ↦ mul_nonneg (hcRate m hmT).1
              (hV_mem_stage (hmT.le.trans hTN) hXω hrfω hγ).1
      exact (hcont_sum T le_rfl).add
        (hU₂.comp (hcont_stage N le_rfl) fun γ hγ ↦ (hV_mem_stage le_rfl hXω hrfω hγ).1)
  exact (isCompact_feasibleGainSet Xmin Xmax rfMin rfMax).exists_isMaxOn
    (nonempty_feasibleGainSet hXmin_lt hrfMin hrf_le hrfMax) hcont

/-- Existence of a maximizer `γ_star ∈ feasibleGainSet Xmin Xmax rfMin rfMax` for the expected
utility drawdown control problem `max_{γ ∈ Γ} E[U(V_γ(N))]` for any utility function `U`
continuous on `[0, ∞)`, under almost-sure market bounds. -/
theorem exists_maximizer_expectedUtility {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U : ℝ → ℝ} (hU : ContinuousOn U (Set.Ici 0))
    {v₀ Xmin Xmax dmax rfMin rfMax : ℝ} {X rf : ℕ → Ω → ℝ} {N : ℕ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrfMin : 0 ≤ rfMin) (hrf_le : rfMin ≤ rfMax) (hrfMax : rfMax < Xmax)
    (hX_meas : ∀ j < N, AEMeasurable (X j) P) (hrf_meas : ∀ j < N, AEMeasurable (rf j) P)
    (hX : ∀ᵐ ω ∂P, ∀ j < N, X j ω ∈ Set.Icc Xmin Xmax)
    (hrf : ∀ᵐ ω ∂P, ∀ j < N, rf j ω ∈ Set.Icc rfMin rfMax) :
    ∃ γ_star ∈ feasibleGainSet Xmin Xmax rfMin rfMax,
      IsMaxOn (fun γ ↦ expectedUtility P U v₀ dmax X rf γ N)
        (feasibleGainSet Xmin Xmax rfMin rfMax) γ_star := by
  set B : ℝ :=
    1 + rfMax + max (1 / (Xmax - rfMin)) (1 / (|Xmin| + rfMax)) * dmax * (Xmax - Xmin)
  have hK : IsCompact (U '' Set.Icc 0 (v₀ * B ^ N)) :=
    isCompact_Icc.image_of_continuousOn (hU.mono Set.Icc_subset_Ici_self)
  obtain ⟨M_U, hM_U⟩ := hK.bddAbove; obtain ⟨m_U, hm_U⟩ := hK.bddBelow
  let C_U : ℝ := max |m_U| |M_U|
  have hV_mem : ∀ {ω : Ω} {γ : ℝ},
      (∀ j < N, X j ω ∈ Set.Icc Xmin Xmax) → (∀ j < N, rf j ω ∈ Set.Icc rfMin rfMax) →
      γ ∈ feasibleGainSet Xmin Xmax rfMin rfMax →
      modulationValue v₀ dmax (X · ω) (rf · ω) (fun _ ↦ γ) N ∈ Set.Icc 0 (v₀ * B ^ N) := by
    intro ω γ hXω hrfω hγ
    have hpos := totalReturn_pos hv₀ hXmin_lt hdmax hrfMin hrfMax hγ hXω hrfω
    have hle := totalReturn_le_pow hv₀ hXmin_lt hdmax hrfMin hrf_le hrfMax hγ hXω hrfω
    rw [totalReturn_def, lt_div_iff₀ hv₀, zero_mul] at hpos
    rw [totalReturn_def, div_le_iff₀ hv₀] at hle
    exact ⟨hpos.le, by simpa [B, mul_comm v₀] using hle⟩
  have hcont : ContinuousOn (fun γ ↦ expectedUtility P U v₀ dmax X rf γ N)
      (feasibleGainSet Xmin Xmax rfMin rfMax) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ C_U) ?_ ?_ (integrable_const C_U) ?_
    · intro γ hγ
      have hmeasV := aemeasurable_modulationValue hX_meas hrf_meas (v₀ := v₀) (dmax := dmax)
        (γ := fun _ ↦ γ)
      have hdom := continuousOn_iff_continuous_domRestrict.mp hU
      have hmem : ∀ ω, max (modulationValue v₀ dmax (X · ω) (rf · ω) (fun _ ↦ γ) N) 0 ∈
          Set.Ici (0 : ℝ) := fun ω ↦ le_max_right _ _
      have hsub : AEMeasurable (Set.codRestrict (fun ω ↦
          max (modulationValue v₀ dmax (X · ω) (rf · ω) (fun _ ↦ γ) N) 0)
          (Set.Ici (0 : ℝ)) hmem) P :=
        (hmeasV.max aemeasurable_const).subtype_mk
      have hcomp : AEStronglyMeasurable
          (fun ω ↦ U (max (modulationValue v₀ dmax (X · ω) (rf · ω) (fun _ ↦ γ) N) 0)) P :=
        (hdom.measurable.comp_aemeasurable hsub).aestronglyMeasurable
      refine hcomp.congr ?_
      filter_upwards [hX, hrf] with ω hXω hrfω
      rw [max_eq_left (hV_mem hXω hrfω hγ).1]
    · intro γ hγ
      filter_upwards [hX, hrf] with ω hXω hrfω
      have hUmem : U (modulationValue v₀ dmax (X · ω) (rf · ω) (fun _ ↦ γ) N) ∈
          U '' Set.Icc 0 (v₀ * B ^ N) := ⟨_, hV_mem hXω hrfω hγ, rfl⟩
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hm_U hUmem, neg_abs_le m_U, le_max_left |m_U| |M_U|],
        by linarith [hM_U hUmem, le_abs_self M_U, le_max_right |m_U| |M_U|]⟩
    · filter_upwards [hX, hrf] with ω hXω hrfω
      have hcontV : ContinuousOn
          (fun γ ↦ modulationValue v₀ dmax (X · ω) (rf · ω) (fun _ ↦ γ) N)
          (feasibleGainSet Xmin Xmax rfMin rfMax) := by
        simp only [modulationValue_def]
        exact continuous_fst.continuousOn.comp
          (continuousOn_modulationState hv₀ hXmin_lt hdmax hrfMin hrfMax hXω hrfω)
          (Set.mapsTo_univ _ _)
      exact hU.comp hcontV fun γ hγ ↦ (hV_mem hXω hrfω hγ).1
  exact (isCompact_feasibleGainSet Xmin Xmax rfMin rfMax).exists_isMaxOn
    (nonempty_feasibleGainSet hXmin_lt hrfMin hrf_le hrfMax) hcont

/-- Hyperbolic absolute risk aversion (HARA) utility function
`U(x) = ((1 - θ) / θ) * ((a * x) / (1 - θ) + b) ^ θ`. -/
noncomputable def haraUtility (a b θ x : ℝ) : ℝ :=
  ((1 - θ) / θ) * ((a * x) / (1 - θ) + b) ^ θ

/-- Unfolding lemma for `haraUtility`. -/
theorem haraUtility_def (a b θ x : ℝ) :
    haraUtility a b θ x = ((1 - θ) / θ) * ((a * x) / (1 - θ) + b) ^ θ := (rfl)

/-- At `θ = 0`, the literal HARA formula degenerates to `0` under Lean's totalized division. -/
@[simp, grind =]
theorem haraUtility_theta_zero (a b x : ℝ) : haraUtility a b 0 x = 0 := by
  simp [haraUtility_def]

/-- Natural open positivity domain `{x : ℝ | -b * (1 - θ) / a < x}` on which
`(a * x) / (1 - θ) + b > 0` for `a > 0` and `θ < 1`. -/
noncomputable def haraDomain (a b θ : ℝ) : Set ℝ := Set.Ioi (-b * (1 - θ) / a)

@[simp, grind =]
theorem mem_haraDomain_iff {a b θ x : ℝ} : x ∈ haraDomain a b θ ↔ -b * (1 - θ) / a < x := Iff.rfl

/-- For `a > 0`, `b > 0`, and `θ < 1`, `[0, ∞)` is contained in `haraDomain a b θ`. -/
theorem Ici_zero_subset_haraDomain {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ : θ < 1) :
    Set.Ici 0 ⊆ haraDomain a b θ := fun _ hx ↦ by
  rw [mem_haraDomain_iff, neg_mul, neg_div]
  linarith [div_pos (mul_pos hb (sub_pos.mpr hθ)) ha, Set.mem_Ici.mp hx]

private lemma hara_inner_pos {a b θ x : ℝ} (ha : 0 < a) (hθ : θ < 1)
    (hx : x ∈ haraDomain a b θ) : 0 < (a * x) / (1 - θ) + b := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  rw [mem_haraDomain_iff, neg_mul, neg_div, neg_lt] at hx
  have hx' : -x * a < b * (1 - θ) := by rwa [lt_div_iff₀ ha] at hx
  have hdiv : -b < (a * x) / (1 - θ) := by rw [lt_div_iff₀ h1θ]; linarith
  linarith

/-- First derivative of `haraUtility a b θ`:
`U'(x) = a * ((a * x) / (1 - θ) + b) ^ (θ - 1)` on `haraDomain a b θ` whenever `a > 0`, `θ < 1`,
and `θ ≠ 0`. -/
theorem haraUtility_hasDerivAt {a b θ x : ℝ} (ha : 0 < a) (hθ : θ < 1) (hθ0 : θ ≠ 0)
    (hx : x ∈ haraDomain a b θ) :
    HasDerivAt (haraUtility a b θ) (a * ((a * x) / (1 - θ) + b) ^ (θ - 1)) x := by
  have h1θ : 1 - θ ≠ 0 := (sub_pos.mpr hθ).ne'
  have hlin : HasDerivAt (fun t ↦ (a * t) / (1 - θ) + b) (a / (1 - θ)) x := by
    have hfun : (fun t : ℝ ↦ (a / (1 - θ)) * t + b) = fun t ↦ (a * t) / (1 - θ) + b := by
      ext t; ring
    simpa only [id, mul_one, hfun] using ((hasDerivAt_id x).const_mul (a / (1 - θ))).add_const b
  have hpow := HasDerivAt.comp x
    (Real.hasDerivAt_rpow_const (p := θ) (Or.inl (hara_inner_pos ha hθ hx).ne')) hlin
  have hcoeff : ((1 - θ) / θ) * (θ * ((a * x) / (1 - θ) + b) ^ (θ - 1) * (a / (1 - θ))) =
      a * ((a * x) / (1 - θ) + b) ^ (θ - 1) := by field_simp [hθ0, h1θ]
  have hmul : HasDerivAt (fun t ↦ ((1 - θ) / θ) * ((a * t) / (1 - θ) + b) ^ θ)
      (a * ((a * x) / (1 - θ) + b) ^ (θ - 1)) x := by
    simpa only [Function.comp_def, hcoeff] using hpow.const_mul ((1 - θ) / θ)
  exact hmul

/-- Continuity of `haraUtility a b θ` on `haraDomain a b θ`. -/
theorem continuousOn_haraUtility {a b θ : ℝ} (ha : 0 < a) (hθ : θ < 1) (hθ0 : θ ≠ 0) :
    ContinuousOn (haraUtility a b θ) (haraDomain a b θ) :=
  fun _ hx ↦ (haraUtility_hasDerivAt ha hθ hθ0 hx).continuousAt.continuousWithinAt

private lemma haraUtility_deriv2_eq {a b θ x : ℝ} (ha : 0 < a) (hθ : θ < 1) (hθ0 : θ ≠ 0)
    (hx : x ∈ haraDomain a b θ) :
    deriv (deriv (haraUtility a b θ)) x = -(a ^ 2 * ((a * x) / (1 - θ) + b) ^ (θ - 2)) := by
  have h1θ : 1 - θ ≠ 0 := (sub_pos.mpr hθ).ne'
  have hlin : HasDerivAt (fun t ↦ (a * t) / (1 - θ) + b) (a / (1 - θ)) x := by
    have hfun : (fun t : ℝ ↦ (a / (1 - θ)) * t + b) = fun t ↦ (a * t) / (1 - θ) + b := by
      ext t; ring
    simpa only [id, mul_one, hfun] using ((hasDerivAt_id x).const_mul (a / (1 - θ))).add_const b
  have hpow := HasDerivAt.comp x
    (Real.hasDerivAt_rpow_const (p := θ - 1) (Or.inl (hara_inner_pos ha hθ hx).ne')) hlin
  have heq : a * ((θ - 1) * ((a * x) / (1 - θ) + b) ^ (θ - 1 - 1) * (a / (1 - θ))) =
      -(a ^ 2 * ((a * x) / (1 - θ) + b) ^ (θ - 2)) := by
    rw [show θ - 1 - 1 = θ - 2 by ring]; field_simp [h1θ]; ring
  have h1 : HasDerivAt (fun t ↦ a * ((a * t) / (1 - θ) + b) ^ (θ - 1))
      (-(a ^ 2 * ((a * x) / (1 - θ) + b) ^ (θ - 2))) x := by
    simpa only [Function.comp_def, heq] using hpow.const_mul a
  have hfeq : deriv (haraUtility a b θ) =ᶠ[nhds x]
      fun t ↦ a * ((a * t) / (1 - θ) + b) ^ (θ - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact (haraUtility_hasDerivAt ha hθ hθ0 ht).deriv
  exact (HasDerivAt.congr_of_eventuallyEq h1 hfeq).deriv

/-- Arrow–Pratt absolute risk aversion of `haraUtility a b θ` on `haraDomain a b θ`:
`-U''(x) / U'(x) = a / ((a * x) / (1 - θ) + b)` (its reciprocal is affine in `x`, hence HARA). -/
theorem haraUtility_absRiskAversion {a b θ x : ℝ} (ha : 0 < a) (hθ : θ < 1) (hθ0 : θ ≠ 0)
    (hx : x ∈ haraDomain a b θ) :
    -deriv (deriv (haraUtility a b θ)) x / deriv (haraUtility a b θ) x =
      a / ((a * x) / (1 - θ) + b) := by
  have hpos : 0 < (a * x) / (1 - θ) + b := hara_inner_pos ha hθ hx
  rw [(haraUtility_hasDerivAt ha hθ hθ0 hx).deriv, haraUtility_deriv2_eq ha hθ hθ0 hx, neg_neg,
    show θ - 2 = (θ - 1) + (-1) by ring, Real.rpow_add hpos, Real.rpow_neg hpos.le,
    Real.rpow_one]
  set r : ℝ := ((a * x) / (1 - θ) + b) ^ (θ - 1)
  have hr : r ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  rw [show a ^ 2 * (r * ((a * x) / (1 - θ) + b)⁻¹) / (a * r) =
      (a * r) * (a * ((a * x) / (1 - θ) + b)⁻¹) / (a * r) by ring,
    mul_div_cancel_left₀ _ (mul_ne_zero ha.ne' hr), ← div_eq_mul_inv]

/-- Strict monotonicity of `haraUtility a b θ` on `haraDomain a b θ` for `a > 0`, `θ < 1`, and
`θ ≠ 0`. -/
theorem strictMonoOn_haraUtility {a b θ : ℝ} (ha : 0 < a) (hθ : θ < 1) (hθ0 : θ ≠ 0) :
    StrictMonoOn (haraUtility a b θ) (haraDomain a b θ) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi _) (continuousOn_haraUtility ha hθ hθ0)
    (f' := fun x ↦ a * ((a * x) / (1 - θ) + b) ^ (θ - 1)) ?_ ?_
  · intro x hx
    exact (haraUtility_hasDerivAt ha hθ hθ0 (by simpa [haraDomain, interior_Ioi] using hx)
      ).hasDerivWithinAt
  · intro x hx
    exact mul_pos ha (Real.rpow_pos_of_pos
      (hara_inner_pos ha hθ (by simpa [haraDomain, interior_Ioi] using hx)) _)

/-- Strict concavity of `haraUtility a b θ` on `haraDomain a b θ` for `a > 0`, `θ < 1`, and
`θ ≠ 0`. -/
theorem strictConcaveOn_haraUtility {a b θ : ℝ} (ha : 0 < a) (hθ : θ < 1) (hθ0 : θ ≠ 0) :
    StrictConcaveOn ℝ (haraDomain a b θ) (haraUtility a b θ) := by
  refine strictConcaveOn_of_deriv2_neg' (convex_Ioi _) (continuousOn_haraUtility ha hθ hθ0) ?_
  intro x hx
  change deriv (deriv (haraUtility a b θ)) x < 0
  rw [haraUtility_deriv2_eq ha hθ hθ0 hx, neg_lt_zero]
  exact mul_pos (sq_pos_of_pos ha) (Real.rpow_pos_of_pos (hara_inner_pos ha hθ hx) _)

/-- Concavity of `haraUtility a b θ` on `haraDomain a b θ` for `a > 0`, `θ < 1`, and `θ ≠ 0`. -/
theorem concaveOn_haraUtility {a b θ : ℝ} (ha : 0 < a) (hθ : θ < 1) (hθ0 : θ ≠ 0) :
    ConcaveOn ℝ (haraDomain a b θ) (haraUtility a b θ) :=
  (strictConcaveOn_haraUtility ha hθ hθ0).concaveOn

/-- Existence of a maximizer `γ_star ∈ feasibleGainSet Xmin Xmax rfMin rfMax` for the HARA
expected-utility drawdown control problem `max_{γ ∈ Γ} E[U_HARA(V_γ(N))]`, under almost-sure
market bounds. -/
theorem exists_maximizer_expectedHaraUtility {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ : θ < 1) (hθ0 : θ ≠ 0)
    {v₀ Xmin Xmax dmax rfMin rfMax : ℝ} {X rf : ℕ → Ω → ℝ} {N : ℕ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrfMin : 0 ≤ rfMin) (hrf_le : rfMin ≤ rfMax) (hrfMax : rfMax < Xmax)
    (hX_meas : ∀ j < N, AEMeasurable (X j) P) (hrf_meas : ∀ j < N, AEMeasurable (rf j) P)
    (hX : ∀ᵐ ω ∂P, ∀ j < N, X j ω ∈ Set.Icc Xmin Xmax)
    (hrf : ∀ᵐ ω ∂P, ∀ j < N, rf j ω ∈ Set.Icc rfMin rfMax) :
    ∃ γ_star ∈ feasibleGainSet Xmin Xmax rfMin rfMax,
      IsMaxOn (fun γ ↦ expectedUtility P (haraUtility a b θ) v₀ dmax X rf γ N)
        (feasibleGainSet Xmin Xmax rfMin rfMax) γ_star :=
  exists_maximizer_expectedUtility
    ((continuousOn_haraUtility ha hθ hθ0).mono (Ici_zero_subset_haraDomain ha hb hθ))
    hv₀ hXmin_lt hdmax hrfMin hrf_le hrfMax hX_meas hrf_meas hX hrf

/-- Quadratic special case of HARA utility (`θ = 2`):
`haraUtility a b 2 x = -((b - a * x) ^ 2) / 2`. -/
theorem haraUtility_quadratic_eq (a b x : ℝ) :
    haraUtility a b 2 x = -((b - a * x) ^ 2) / 2 := by
  have h1 : (1 - (2 : ℝ)) / 2 = -1 / 2 := by norm_num
  have h2 : (a * x) / (1 - (2 : ℝ)) + b = b - a * x := by ring
  rw [haraUtility_def, h1, h2, Real.rpow_two]; ring

private lemma quadratic_deriv_hasDerivAt (a b t : ℝ) :
    HasDerivAt (fun s ↦ -((b - a * s) ^ 2) / 2) (a * (b - a * t)) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ b - a * s) (-a) t := by
    simpa [sub_eq_add_neg, neg_mul] using ((hasDerivAt_id t).const_mul (-a)).const_add b
  convert ((h0.pow 2).neg).div_const 2 using 1; ring

/-- Strict monotonicity of quadratic HARA utility (`θ = 2`) below the bliss point `b / a`. -/
theorem strictMonoOn_haraUtility_quadratic {a b : ℝ} (ha : 0 < a) :
    StrictMonoOn (haraUtility a b 2) (Set.Iio (b / a)) := by
  rw [show haraUtility a b 2 = fun x ↦ -((b - a * x) ^ 2) / 2 from
    funext (haraUtility_quadratic_eq a b)]
  have hcont : ContinuousOn (fun x ↦ -((b - a * x) ^ 2) / 2) (Set.Iio (b / a)) :=
    (((continuous_const.sub (continuous_const.mul continuous_id)).pow 2).neg.div_const 2
      ).continuousOn
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Iio _) hcont
    (f' := fun x ↦ a * (b - a * x)) (fun x _ ↦ (quadratic_deriv_hasDerivAt a b x).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Iio, Set.mem_Iio, lt_div_iff₀ ha] at hx
  exact mul_pos ha (by linarith)

/-- Strict concavity of quadratic HARA utility (`θ = 2`) below the bliss point `b / a`. -/
theorem strictConcaveOn_haraUtility_quadratic {a b : ℝ} (ha : 0 < a) :
    StrictConcaveOn ℝ (Set.Iio (b / a)) (haraUtility a b 2) := by
  rw [show haraUtility a b 2 = fun x ↦ -((b - a * x) ^ 2) / 2 from
    funext (haraUtility_quadratic_eq a b)]
  have hcont : ContinuousOn (fun x ↦ -((b - a * x) ^ 2) / 2) (Set.Iio (b / a)) :=
    (((continuous_const.sub (continuous_const.mul continuous_id)).pow 2).neg.div_const 2
      ).continuousOn
  refine strictConcaveOn_of_deriv2_neg' (convex_Iio _) hcont fun x _ ↦ ?_
  have heq : deriv (fun s ↦ -((b - a * s) ^ 2) / 2) = fun s ↦ a * (b - a * s) :=
    funext fun s ↦ (quadratic_deriv_hasDerivAt a b s).deriv
  have hd2 : HasDerivAt (fun s : ℝ ↦ a * (b - a * s)) (-a ^ 2) x := by
    have h0 : HasDerivAt (fun s : ℝ ↦ b - a * s) (-a) x := by
      simpa [sub_eq_add_neg, neg_mul] using ((hasDerivAt_id x).const_mul (-a)).const_add b
    convert h0.const_mul a using 1; ring
  change deriv (deriv (fun s ↦ -((b - a * s) ^ 2) / 2)) x < 0
  rw [heq, hd2.deriv]; exact neg_lt_zero.mpr (sq_pos_of_pos ha)

/-- Isoelastic (CRRA) special case of HARA utility (`b = 0`): for `a > 0`, `θ < 1`, and `0 ≤ x`,
`haraUtility a 0 θ x = ((1 - θ) / θ) * (a / (1 - θ)) ^ θ * x ^ θ`, and when `a = 1 - θ`,
`haraUtility (1 - θ) 0 θ x = ((1 - θ) / θ) * x ^ θ`. -/
theorem haraUtility_isoelastic_eq {a θ x : ℝ} (ha : 0 < a) (hθ : θ < 1) (hx : 0 ≤ x) :
    haraUtility a 0 θ x = ((1 - θ) / θ) * (a / (1 - θ)) ^ θ * x ^ θ ∧
    haraUtility (1 - θ) 0 θ x = ((1 - θ) / θ) * x ^ θ := by
  have h1θ : 1 - θ ≠ 0 := (sub_pos.mpr hθ).ne'
  refine ⟨?_, ?_⟩
  · rw [haraUtility_def, add_zero, mul_div_right_comm,
      Real.mul_rpow (div_nonneg ha.le (sub_pos.mpr hθ).le) hx, mul_assoc]
  · rw [haraUtility_def, add_zero, mul_div_cancel_left₀ _ h1θ]

/-- Convergence of `haraUtility a b θ x` to the isoelastic utility `haraUtility a 0 θ x` as
`b → 0⁺` for `a > 0`, `θ < 1`, and `x > 0`. -/
theorem tendsto_haraUtility_isoelastic {a θ x : ℝ} (ha : 0 < a) (hθ : θ < 1) (hx : 0 < x) :
    Filter.Tendsto (fun b ↦ haraUtility a b θ x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (haraUtility a 0 θ x)) := by
  have hpos : 0 < (a * x) / (1 - θ) + 0 := by
    rw [add_zero]; exact div_pos (mul_pos ha hx) (sub_pos.mpr hθ)
  have hcont : ContinuousAt (fun b ↦ haraUtility a b θ x) 0 :=
    ContinuousAt.mul continuousAt_const
      ((continuousAt_const.add continuousAt_id).rpow continuousAt_const (Or.inl hpos.ne'))
  exact hcont.continuousWithinAt

/-- Strict monotonicity of isoelastic HARA utility (`b = 0`) on `(0, ∞)` for `a > 0`, `θ < 1`,
and `θ ≠ 0`. -/
theorem strictMonoOn_haraUtility_isoelastic {a θ : ℝ} (ha : 0 < a) (hθ : θ < 1) (hθ0 : θ ≠ 0) :
    StrictMonoOn (haraUtility a 0 θ) (Set.Ioi 0) := by
  simpa [haraDomain] using strictMonoOn_haraUtility (a := a) (b := 0) (θ := θ) ha hθ hθ0

/-- Strict concavity of isoelastic HARA utility (`b = 0`) on `(0, ∞)` for `a > 0`, `θ < 1`,
and `θ ≠ 0`. -/
theorem strictConcaveOn_haraUtility_isoelastic {a θ : ℝ} (ha : 0 < a) (hθ : θ < 1) (hθ0 : θ ≠ 0) :
    StrictConcaveOn ℝ (Set.Ioi 0) (haraUtility a 0 θ) := by
  simpa [haraDomain] using strictConcaveOn_haraUtility (a := a) (b := 0) (θ := θ) ha hθ hθ0

/-- Exponential (CARA) limit of HARA utility (`b = 1`, `θ → -∞`): for every `a, x : ℝ`,
`haraUtility a 1 θ x → -exp (-a * x)`. -/
theorem tendsto_haraUtility_exponential (a x : ℝ) :
    Filter.Tendsto (fun θ ↦ haraUtility a 1 θ x) Filter.atBot (nhds (-Real.exp (-a * x))) := by
  have ht : Filter.Tendsto (fun θ : ℝ ↦ 1 - θ) Filter.atBot Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro b
    filter_upwards [Filter.eventually_le_atBot (1 - b)] with θ hθ; linarith
  have hpow := Real.tendsto_one_add_div_rpow_exp (a * x)
  have hbase : Filter.Tendsto (fun t : ℝ ↦ 1 + (a * x) / t) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (Filter.tendsto_id (α := ℝ)))
  have hnegpow : Filter.Tendsto (fun t : ℝ ↦ (1 + (a * x) / t) ^ (1 - t)) Filter.atTop
      (nhds (Real.exp (-a * x))) := by
    have hinv := hbase.mul (hpow.inv₀ (Real.exp_ne_zero _))
    rw [one_mul, ← Real.exp_neg, neg_mul_eq_neg_mul] at hinv
    refine hinv.congr' ?_
    filter_upwards [hbase.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))] with t htpos
    rw [sub_eq_add_neg, Real.rpow_add htpos, Real.rpow_one, Real.rpow_neg htpos.le]
  have hcomp : Filter.Tendsto (fun θ : ℝ ↦ ((a * x) / (1 - θ) + 1) ^ θ) Filter.atBot
      (nhds (Real.exp (-a * x))) := by
    refine (hnegpow.comp ht).congr' ?_
    filter_upwards with θ; simp [add_comm, sub_sub_cancel]
  have hcoeff : Filter.Tendsto (fun θ : ℝ ↦ (1 - θ) / θ) Filter.atBot (nhds (-1)) := by
    have h0 := ((tendsto_const_nhds (x := (1 : ℝ))).div_atBot Filter.tendsto_id).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_sub] at h0
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ne_atBot (0 : ℝ)] with θ hθ
    simp only [id, sub_div, div_self hθ]
  simpa [haraUtility_def] using hcoeff.mul hcomp

/-- Counterexample showing that `haraUtility a b θ` is neither monotone nor concave on all of `ℝ`
when `x` leaves `haraDomain a b θ`: for `a = 1`, `b = 1`, `θ = -1`,
`haraUtility 1 1 (-1) (-3) = 4 > -2 = haraUtility 1 1 (-1) 0` despite `-3 < 0`, and
`¬ ConcaveOn ℝ Set.univ (haraUtility 1 1 (-1))`. -/
theorem exists_haraUtility_not_monotone_on_univ :
    (-3 : ℝ) < 0 ∧
      haraUtility 1 1 (-1) 0 < haraUtility 1 1 (-1) (-3) ∧
      ¬ ConcaveOn ℝ Set.univ (haraUtility 1 1 (-1)) := by
  refine ⟨by norm_num, by simp only [haraUtility_def]; norm_num, fun hconc ↦ ?_⟩
  have hmid := hconc.2 (Set.mem_univ (-3 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
  have hcomb : (1 / 4 : ℝ) • (-3 : ℝ) + (3 / 4 : ℝ) • (1 : ℝ) = 0 := by norm_num
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hmid
  have h1 : haraUtility 1 1 (-1) (-3) = 4 := by simp [haraUtility_def]; norm_num
  have h2 : haraUtility 1 1 (-1) 1 = -4 / 3 := by simp [haraUtility_def]; norm_num
  have h3 : haraUtility 1 1 (-1) 0 = -2 := by simp [haraUtility_def]; norm_num
  rw [h1, h2, h3] at hmid
  norm_num at hmid

end Papers.arxiv_2303_02613
