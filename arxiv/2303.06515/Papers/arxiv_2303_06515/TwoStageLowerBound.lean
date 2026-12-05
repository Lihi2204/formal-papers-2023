module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Kimberly Villalobos
   Carballo, "Multistage Stochastic Optimization via Kernels", arXiv:2303.06515,
   https://arxiv.org/abs/2303.06515. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06515.InventoryControl
public import Papers.arxiv_2303_06515.GaussianNewsvendor
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Analytic Relaxation Lower Bounds and Two-Stage Dynamic Programming Solution

Formalizes the constraint-relaxation lower bound and exact two-stage ($T = 2$) dynamic programming
solution from Appendix D of Dimitris Bertsimas and Kimberly Villalobos
Carballo, *"Multistage Stochastic Optimization via Kernels"* (`arXiv:2303.06515v1`).

## Main declarations

* `Papers.arxiv_2303_06515.IsInventoryRelaxedFeasible`,
  `Papers.arxiv_2303_06515.inventoryRelaxedOptVal`,
  `Papers.arxiv_2303_06515.inventoryRelaxedOptVal_le_inventoryOptVal`.
* `Papers.arxiv_2303_06515.u₂Star`, `Papers.arxiv_2303_06515.u₁StarCapped`,
  `Papers.arxiv_2303_06515.u₁StarUnconstrained`, `Papers.arxiv_2303_06515.u₂Star_shift_eq_min`,
  `Papers.arxiv_2303_06515.u₂Star_state_eq_min`,
  `Papers.arxiv_2303_06515.u₂Star_conditional_optimality`.
* `Papers.arxiv_2303_06515.twoStageRelaxedCost`,
  `Papers.arxiv_2303_06515.expectedTwoStageCost`,
  `Papers.arxiv_2303_06515.expectedTwoStageCost_capped_le`,
  `Papers.arxiv_2303_06515.expectedTwoStageCost_unconstrained_le`.
* `Papers.arxiv_2303_06515.erratum_appendixD_backorder_sign_typo`,
  `Papers.arxiv_2303_06515.erratum_appendixD_unconstrained_u1_strict_lt`.

## Source correspondence

* Appendix D (`\label{lower_bound}`, lines 1086–1121, `\eqref{lowerbound_constraint}`,
  `\eqref{upperbound_constraint}`, `\eqref{lower_bound_problem}`): relaxation inequality and
  closed-form two-stage dynamic programming solution.

## Formalization Notes

* **Appendix D, lines 1098 and 1111 (`arXiv:2303.06515v1`, backorder sign parenthesization)**:
  For $s_t = \sum_{i=1}^t (u_i - \alpha_i x_0 - \epsilon_i)$, $[-s_t]^+$ equals
  $[\sum_{i=1}^t (\alpha_i x_0 + \epsilon_i - u_i)]^+$ whereas lines 1098 and 1111 omit
  parentheses after the leading minus sign (`erratum_appendixD_backorder_sign_typo`).
* **Appendix D, lines 1098–1100 vs. lines 1117–1121 (`arXiv:2303.06515v1`, stage-1 cap)**:
  In the relaxed problem `\eqref{lower_bound_problem}` (lines 1098–1100, with $u_2 \ge 0$ dropped),
  $u_1^{**}(x_0) = \alpha_1 x_0 + a_0$ paired with $u_2^*(x_0, \epsilon_1)$ satisfies
  $u_1 + u_2^* \le 200$ for all $u_1 \in \mathbb{R}$ and strictly outperforms the capped
  policy $u_1^*(x_0) = \min(\alpha_1 x_0 + a_0, 200)$ whenever $\alpha_1 x_0 + a_0 > 200$
  (`erratum_appendixD_unconstrained_u1_strict_lt`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped BigOperators Topology NNReal

namespace Papers.arxiv_2303_06515

/-- Relaxed inventory constraint retaining only the consecutive-period capacity inequality
$\mathbf{u}_t + \mathbf{u}_{t+1} \le \ell\mathbf{1}$. -/
def IsInventoryRelaxedFeasible {T r : ℕ} (ell : ℝ) (u : Fin T → Fin r → ℝ) : Prop :=
  ∀ (t : Fin T) (ht : t.1 + 1 < T) (j : Fin r), u t j + u ⟨t.1 + 1, ht⟩ j ≤ ell

@[simp, grind =]
theorem isInventoryRelaxedFeasible_iff {T r : ℕ} (ell : ℝ) (u : Fin T → Fin r → ℝ) :
    IsInventoryRelaxedFeasible ell u ↔
      ∀ (t : Fin T) (ht : t.1 + 1 < T) (j : Fin r), u t j + u ⟨t.1 + 1, ht⟩ j ≤ ell := Iff.rfl

/-- Every schedule feasible for the full constraints is feasible for the relaxed problem. -/
theorem IsInventoryFeasible.relaxed {T r : ℕ} {L ell : ℝ} {u : Fin T → Fin r → ℝ}
    (hu : IsInventoryFeasible L ell u) : IsInventoryRelaxedFeasible ell u :=
  ((isInventoryFeasible_def L ell u).mp hu).2.2

/-- Optimal expected $T$-stage cost of the relaxed inventory problem over causal measurable
policies with integrable total cost and consecutive-period bound $\ell$. -/
def inventoryRelaxedOptVal {X : Type*} [MeasurableSpace X] {T r q : ℕ}
    (h b : Fin T → ℝ) (ell : ℝ) (x₀ : X)
    (μ : Measure (Fin T → Fin q → ℝ)) : ℝ :=
  sInf ((fun pol : (t : Fin T) → X → (Fin t.1 → Fin q → ℝ) → Fin r → ℝ ↦
      ∫ w, inventoryTotalCost h b (evalInventoryPolicy pol x₀ w) w ∂μ) ''
    {pol | (∀ t, Measurable (Function.uncurry (pol t))) ∧
      Integrable (fun w ↦ inventoryTotalCost h b (evalInventoryPolicy pol x₀ w) w) μ ∧
      ∀ x w, IsInventoryRelaxedFeasible ell (evalInventoryPolicy pol x w)})

theorem inventoryRelaxedOptVal_def {X : Type*} [MeasurableSpace X] {T r q : ℕ}
    (h b : Fin T → ℝ) (ell : ℝ) (x₀ : X)
    (μ : Measure (Fin T → Fin q → ℝ)) :
    inventoryRelaxedOptVal (r := r) h b ell x₀ μ =
      sInf ((fun pol : (t : Fin T) → X → (Fin t.1 → Fin q → ℝ) → Fin r → ℝ ↦
          ∫ w, inventoryTotalCost h b (evalInventoryPolicy pol x₀ w) w ∂μ) ''
        {pol | (∀ t, Measurable (Function.uncurry (pol t))) ∧
          Integrable (fun w ↦ inventoryTotalCost h b (evalInventoryPolicy pol x₀ w) w) μ ∧
          ∀ x w, IsInventoryRelaxedFeasible ell (evalInventoryPolicy pol x w)}) := by
  rw [inventoryRelaxedOptVal]

/-- **Relaxation lower bound**: dropping the box bounds $0 \le u_{t,j} \le L$ while keeping
$u_{t,j} + u_{t+1,j} \le \ell$ yields a valid lower bound on `inventoryOptVal`. -/
theorem inventoryRelaxedOptVal_le_inventoryOptVal {X : Type*} [MeasurableSpace X] {T r q : ℕ}
    {h b : Fin T → ℝ} (hh : ∀ t, 0 ≤ h t) (hb : ∀ t, 0 ≤ b t)
    {L ell : ℝ} (hL : 0 ≤ L) (hell : 0 ≤ ell) (x₀ : X)
    {μ : Measure (Fin T → Fin q → ℝ)} [IsFiniteMeasure μ]
    (hw_int : ∀ t, Integrable (fun w : Fin T → Fin q → ℝ ↦ totalDemand w t) μ) :
    inventoryRelaxedOptVal (r := r) h b ell x₀ μ ≤
      inventoryOptVal (r := r) h b L ell x₀ μ := by
  rw [inventoryRelaxedOptVal_def, inventoryOptVal_def]
  refine csInf_le_csInf ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ integral_nonneg fun w ↦
    inventoryTotalCost_nonneg hh hb _ _⟩
    ⟨_, ⟨fun _ _ _ _ ↦ 0, ⟨fun _ ↦ measurable_const, fun x w ↦ by
      have hz : evalInventoryPolicy (r := r) (fun _ _ _ _ ↦ (0 : ℝ)) x w = 0 := by
        ext t j; simp
      rw [hz]
      exact isInventoryFeasible_zero hL hell⟩, rfl⟩⟩ ?_
  rintro _ ⟨pol, ⟨hmeas, hfeas⟩, rfl⟩
  exact ⟨pol, ⟨hmeas,
    integrable_inventoryTotalCost_of_feasible h b x₀ hw_int hmeas (hfeas x₀),
    fun x w ↦ (hfeas x w).relaxed⟩, rfl⟩

/-- Counterexample witnessing that for $s_t = \sum_{i \le t} (u_i - \alpha_i x_0 - \epsilon_i)$ on
the standing parameter regime $T = 2$, $\alpha_1 = \alpha_2 = 50$, $x_0 = 2 \in [0, 6]$, and
feasible controls $u_1 = u_2 = 50 \in [0, 150]$ with $u_1 + u_2 = 100 \le 200$, $[-s_t]^+$ equals
$[\sum_{i \le t} (\alpha_i x_0 + \epsilon_i - u_i)]^+$ rather than
$[-\sum_{i \le t} u_i - \alpha_i x_0 - \epsilon_i]^+$. -/
theorem erratum_appendixD_backorder_sign_typo :
    let u : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 50
    let α : Fin 2 → ℝ := fun _ ↦ 50
    let x₀ : ℝ := 2
    let ε : Fin 2 → ℝ := fun _ ↦ 0
    let w : Fin 2 → Fin 1 → ℝ := fun t _ ↦ α t * x₀ + ε t
    IsInventoryFeasible 150 200 u ∧
      (∀ t : Fin 2, max (-inventoryState u w t) 0 =
        max (∑ i ∈ Finset.univ.filter (· ≤ t), (α i * x₀ + ε i - u i 0)) 0) ∧
      max (-inventoryState u w 1) 0 ≠
        max (∑ i ∈ Finset.univ.filter (· ≤ (1 : Fin 2)), (-u i 0 - α i * x₀ - ε i)) 0 := by
  dsimp only
  refine ⟨(isInventoryFeasible_def 150 200 _).mpr ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    fun _ _ _ ↦ by norm_num⟩, fun t ↦ ?_, ?_⟩
  · rw [inventoryState_def, ← Finset.sum_neg_distrib]
    exact congrArg (max · 0) (Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; ring)
  · have hfilter : (Finset.univ.filter (· ≤ (1 : Fin 2))) = Finset.univ := by
      ext i; fin_cases i <;> simp
    rw [inventoryState_def, hfilter]
    simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    norm_num

/-- Optimal second-stage procurement decision rule at $T = 2$:
$u_2^*(x_0, \epsilon_1) = \min\{(\alpha_1 + \alpha_2)x_0 + \epsilon_1 - u_1 + a_0, 200 - u_1\}$.
-/
def u₂Star (x₀ α₁ α₂ u₁ e₁ : ℝ) : ℝ :=
  min ((α₁ + α₂) * x₀ + e₁ - u₁ + optimalNewsvendorQuantile) (200 - u₁)

theorem u₂Star_def (x₀ α₁ α₂ u₁ e₁ : ℝ) :
    u₂Star x₀ α₁ α₂ u₁ e₁ =
      min ((α₁ + α₂) * x₀ + e₁ - u₁ + optimalNewsvendorQuantile) (200 - u₁) := by
  rw [u₂Star]

/-- Optimal first-stage order $u_1^*(x_0) = \min\{\alpha_1 x_0 + a_0, 200\}$ under $u_1 \le 200$.
-/
def u₁StarCapped (x₀ α₁ : ℝ) : ℝ :=
  min (α₁ * x₀ + optimalNewsvendorQuantile) 200

theorem u₁StarCapped_def (x₀ α₁ : ℝ) :
    u₁StarCapped x₀ α₁ = min (α₁ * x₀ + optimalNewsvendorQuantile) 200 := by
  rw [u₁StarCapped]

/-- Unconstrained optimal first-stage order $u_1^{**}(x_0) = \alpha_1 x_0 + a_0$. -/
def u₁StarUnconstrained (x₀ α₁ : ℝ) : ℝ :=
  α₁ * x₀ + optimalNewsvendorQuantile

theorem u₁StarUnconstrained_def (x₀ α₁ : ℝ) :
    u₁StarUnconstrained x₀ α₁ = α₁ * x₀ + optimalNewsvendorQuantile := by
  rw [u₁StarUnconstrained]

/-- Pointwise feasibility $u_1 + u_2^*(x_0, \epsilon_1) \le 200$ for all $u_1, \epsilon_1$. -/
theorem add_u₂Star_le_twoHundred (x₀ α₁ α₂ u₁ e₁ : ℝ) :
    u₁ + u₂Star x₀ α₁ α₂ u₁ e₁ ≤ 200 := by
  have h := min_le_right ((α₁ + α₂) * x₀ + e₁ - u₁ + optimalNewsvendorQuantile) (200 - u₁)
  rw [u₂Star_def]; linarith

/-- **Independence identity (pre-noise form)**: the stage-2 pre-noise inventory shift evaluated at
$u_2^*(x_0, \epsilon_1)$ equals $\min\{a_0, 200 - (\alpha_1 + \alpha_2)x_0 - \epsilon_1\}$,
independent of $u_1$. -/
@[simp, grind =]
theorem u₂Star_shift_eq_min (x₀ α₁ α₂ u₁ e₁ : ℝ) :
    u₁ + u₂Star x₀ α₁ α₂ u₁ e₁ - (α₁ + α₂) * x₀ - e₁ =
      min optimalNewsvendorQuantile (200 - (α₁ + α₂) * x₀ - e₁) := by
  rw [u₂Star_def]
  rcases le_total
      ((α₁ + α₂) * x₀ + e₁ - u₁ + optimalNewsvendorQuantile) (200 - u₁) with hle | hge
  · rw [min_eq_left hle, min_eq_left (by linarith)]; ring
  · rw [min_eq_right hge, min_eq_right (by linarith)]; ring

/-- **Independence identity (post-noise state form)**: at $u_2^*(x_0, \epsilon_1)$, the stage-2
inventory state is
$\min(a_0 - \epsilon_2, 200 - (\alpha_1 + \alpha_2)x_0 - \epsilon_1 - \epsilon_2)$,
independent of $u_1$. -/
theorem u₂Star_state_eq_min (x₀ α₁ α₂ u₁ e₁ e₂ : ℝ) :
    u₁ + u₂Star x₀ α₁ α₂ u₁ e₁ - (α₁ + α₂) * x₀ - e₁ - e₂ =
      min (optimalNewsvendorQuantile - e₂) (200 - (α₁ + α₂) * x₀ - e₁ - e₂) := by
  have h := u₂Star_shift_eq_min x₀ α₁ α₂ u₁ e₁
  have hsub : u₁ + u₂Star x₀ α₁ α₂ u₁ e₁ - (α₁ + α₂) * x₀ - e₁ - e₂ =
      (u₁ + u₂Star x₀ α₁ α₂ u₁ e₁ - (α₁ + α₂) * x₀ - e₁) - e₂ := by ring
  rcases le_total optimalNewsvendorQuantile (200 - (α₁ + α₂) * x₀ - e₁) with hle | hge
  · rw [hsub, h, min_eq_left hle, min_eq_left (by linarith)]
  · rw [hsub, h, min_eq_right hge, min_eq_right (by linarith)]

/-- Pointwise optimality of $u_2^*(x_0, \epsilon_1)$ for the conditional stage-2 expected cost over
all $v \le 200 - u_1$, with strict inequality whenever $v \ne u_2^*(x_0, \epsilon_1)$. -/
theorem u₂Star_conditional_optimality (x₀ α₁ α₂ u₁ e₁ : ℝ) {v : ℝ} (hv : v ≤ 200 - u₁) :
    (∫ e₂, (2 * max (u₁ + u₂Star x₀ α₁ α₂ u₁ e₁ - (α₁ + α₂) * x₀ - e₁ - e₂) 0 +
        max ((α₁ + α₂) * x₀ + e₁ + e₂ - u₁ - u₂Star x₀ α₁ α₂ u₁ e₁) 0) ∂(gaussianReal 0 1)) ≤
      (∫ e₂, (2 * max (u₁ + v - (α₁ + α₂) * x₀ - e₁ - e₂) 0 +
        max ((α₁ + α₂) * x₀ + e₁ + e₂ - u₁ - v) 0) ∂(gaussianReal 0 1)) ∧
    (v ≠ u₂Star x₀ α₁ α₂ u₁ e₁ →
      (∫ e₂, (2 * max (u₁ + u₂Star x₀ α₁ α₂ u₁ e₁ - (α₁ + α₂) * x₀ - e₁ - e₂) 0 +
          max ((α₁ + α₂) * x₀ + e₁ + e₂ - u₁ - u₂Star x₀ α₁ α₂ u₁ e₁) 0) ∂(gaussianReal 0 1)) <
        (∫ e₂, (2 * max (u₁ + v - (α₁ + α₂) * x₀ - e₁ - e₂) 0 +
          max ((α₁ + α₂) * x₀ + e₁ + e₂ - u₁ - v) 0) ∂(gaussianReal 0 1))) := by
  have hrew (w : ℝ) : (∫ e₂, (2 * max (u₁ + w - (α₁ + α₂) * x₀ - e₁ - e₂) 0 +
      max ((α₁ + α₂) * x₀ + e₁ + e₂ - u₁ - w) 0) ∂(gaussianReal 0 1)) =
    gaussianNewsvendorObj (u₁ + w - (α₁ + α₂) * x₀ - e₁) := by
    rw [gaussianNewsvendorObj_def]
    refine integral_congr_ae (ae_of_all _ fun e₂ ↦ ?_)
    dsimp only; rw [show (α₁ + α₂) * x₀ + e₁ + e₂ - u₁ - w =
      e₂ - (u₁ + w - (α₁ + α₂) * x₀ - e₁) by ring]
  rw [hrew, hrew, u₂Star_shift_eq_min]
  have hv' : u₁ + v - (α₁ + α₂) * x₀ - e₁ ≤ 200 - (α₁ + α₂) * x₀ - e₁ := by linarith
  exact ⟨gaussianNewsvendorObj_min_le_of_le hv', fun hne ↦
    gaussianNewsvendorObj_min_lt_of_le_of_ne hv' fun heq ↦
      hne (by linarith [u₂Star_shift_eq_min x₀ α₁ α₂ u₁ e₁])⟩

/-- Sample-path two-stage inventory cost under linear demand $w_t = \alpha_t x_0 + \epsilon_t$
with holding cost $2$ and backorder cost $1$. -/
def twoStageRelaxedCost (x₀ α₁ α₂ u₁ : ℝ) (u₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (2 * max (u₁ - α₁ * x₀ - p.1) 0 + max (α₁ * x₀ + p.1 - u₁) 0) +
    (2 * max (u₁ + u₂ p.1 - (α₁ + α₂) * x₀ - p.1 - p.2) 0 +
      max ((α₁ + α₂) * x₀ + p.1 + p.2 - u₁ - u₂ p.1) 0)

theorem twoStageRelaxedCost_def (x₀ α₁ α₂ u₁ : ℝ) (u₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    twoStageRelaxedCost x₀ α₁ α₂ u₁ u₂ p =
      (2 * max (u₁ - α₁ * x₀ - p.1) 0 + max (α₁ * x₀ + p.1 - u₁) 0) +
        (2 * max (u₁ + u₂ p.1 - (α₁ + α₂) * x₀ - p.1 - p.2) 0 +
          max ((α₁ + α₂) * x₀ + p.1 + p.2 - u₁ - u₂ p.1) 0) := by
  rw [twoStageRelaxedCost]

/-- Exact agreement between `twoStageRelaxedCost` and `inventoryTotalCost` for
$T = 2, r = q = 1, h_t = 2, b_t = 1$, and $w_t = \alpha_t x_0 + \epsilon_t$. -/
theorem twoStageRelaxedCost_eq_inventoryTotalCost (x₀ α₁ α₂ u₁ : ℝ) (u₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    twoStageRelaxedCost x₀ α₁ α₂ u₁ u₂ p =
      inventoryTotalCost (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ 1)
        (![fun _ : Fin 1 ↦ u₁, fun _ : Fin 1 ↦ u₂ p.1])
        (![fun _ : Fin 1 ↦ α₁ * x₀ + p.1, fun _ : Fin 1 ↦ α₂ * x₀ + p.2]) := by
  have h1 : (Finset.univ.filter (· ≤ (1 : Fin 2))) = Finset.univ := by ext i; fin_cases i <;> simp
  rw [inventoryTotalCost_def, Fin.sum_univ_two, inventoryState_zero, inventoryState_def, h1,
    Fin.sum_univ_two, inventoryStageCost_def, inventoryStageCost_def, twoStageRelaxedCost_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (by congr 2; ring) (by congr 1; ring))
    (congrArg₂ (· + ·) (by congr 2; ring) (by congr 1; ring))

/-- Expected two-stage inventory cost under independent standard normal shocks
$(\epsilon_1, \epsilon_2) \sim \mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$. -/
def expectedTwoStageCost (x₀ α₁ α₂ u₁ : ℝ) (u₂ : ℝ → ℝ) : ℝ :=
  ∫ p, twoStageRelaxedCost x₀ α₁ α₂ u₁ u₂ p ∂((gaussianReal 0 1).prod (gaussianReal 0 1))

theorem expectedTwoStageCost_def (x₀ α₁ α₂ u₁ : ℝ) (u₂ : ℝ → ℝ) :
    expectedTwoStageCost x₀ α₁ α₂ u₁ u₂ =
      ∫ p, twoStageRelaxedCost x₀ α₁ α₂ u₁ u₂ p
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  rw [expectedTwoStageCost]

/-- Joint integrability of `twoStageRelaxedCost` at `u₂Star` under
$\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$ for all $x_0, \alpha_1, \alpha_2, u_1$. -/
theorem integrable_twoStageRelaxedCost_u₂Star (x₀ α₁ α₂ u₁ : ℝ) :
    Integrable (twoStageRelaxedCost x₀ α₁ α₂ u₁ (u₂Star x₀ α₁ α₂ u₁))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  set C : ℝ := |u₁ - α₁ * x₀| + |optimalNewsvendorQuantile| + |200 - (α₁ + α₂) * x₀|
  have hdom : Integrable (fun p : ℝ × ℝ ↦ 6 * C + 6 * (|p.1| + |p.2|))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_const (6 * C)).add
      ((TauCeti.Probability.integrable_abs_add_abs_gaussianReal 0 0 1 1).const_mul 6)
  have hmeas : Measurable (twoStageRelaxedCost x₀ α₁ α₂ u₁ (u₂Star x₀ α₁ α₂ u₁)) := by
    unfold twoStageRelaxedCost u₂Star; fun_prop
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by rw [twoStageRelaxedCost_def]; positivity),
    twoStageRelaxedCost_def]
  set s₁ := u₁ - α₁ * x₀ - p.1
  set a₂ := u₁ + u₂Star x₀ α₁ α₂ u₁ p.1 - (α₁ + α₂) * x₀ - p.1
  have hs₁ : |s₁| ≤ |u₁ - α₁ * x₀| + |p.1| := abs_sub _ _
  have ha₂ : |a₂| ≤ |optimalNewsvendorQuantile| + |200 - (α₁ + α₂) * x₀| + |p.1| := by
    rw [show a₂ = min optimalNewsvendorQuantile (200 - (α₁ + α₂) * x₀ - p.1) from
      u₂Star_shift_eq_min x₀ α₁ α₂ u₁ p.1]
    have hmin : |min optimalNewsvendorQuantile (200 - (α₁ + α₂) * x₀ - p.1)| ≤
        |optimalNewsvendorQuantile| + |200 - (α₁ + α₂) * x₀ - p.1| := by
      rcases min_choice optimalNewsvendorQuantile (200 - (α₁ + α₂) * x₀ - p.1) with h | h <;> rw [h]
      · exact le_add_of_nonneg_right (abs_nonneg _)
      · exact le_add_of_nonneg_left (abs_nonneg _)
    linarith [abs_sub (200 - (α₁ + α₂) * x₀) p.1]
  have hs₂ : |a₂ - p.2| ≤ |optimalNewsvendorQuantile| + |200 - (α₁ + α₂) * x₀| + |p.1| + |p.2| :=
    (abs_sub a₂ p.2).trans (add_le_add_left ha₂ _)
  have hpiece (z : ℝ) : 2 * max z 0 + max (-z) 0 ≤ 3 * |z| := by
    linarith [max_le (le_abs_self z) (abs_nonneg z), max_le (neg_le_abs z) (abs_nonneg z)]
  have hm1 : 2 * max s₁ 0 + max (α₁ * x₀ + p.1 - u₁) 0 ≤ 3 * |s₁| := by
    simpa [show α₁ * x₀ + p.1 - u₁ = -s₁ by dsimp [s₁]; ring] using hpiece s₁
  have hm2 : 2 * max (a₂ - p.2) 0 + max ((α₁ + α₂) * x₀ + p.1 + p.2 - u₁ -
        u₂Star x₀ α₁ α₂ u₁ p.1) 0 ≤ 3 * |a₂ - p.2| := by
    simpa [show (α₁ + α₂) * x₀ + p.1 + p.2 - u₁ - u₂Star x₀ α₁ α₂ u₁ p.1 = -(a₂ - p.2) by
      dsimp [a₂]; ring] using hpiece (a₂ - p.2)
  linarith [abs_nonneg p.1, abs_nonneg p.2, abs_nonneg (u₁ - α₁ * x₀),
    abs_nonneg optimalNewsvendorQuantile, abs_nonneg (200 - (α₁ + α₂) * x₀)]

private lemma integral_snd_twoStageRelaxedCost (x₀ α₁ α₂ u₁ : ℝ) (u₂ : ℝ → ℝ) (e₁ : ℝ) :
    (∫ e₂, twoStageRelaxedCost x₀ α₁ α₂ u₁ u₂ (e₁, e₂) ∂(gaussianReal 0 1)) =
      (2 * max (u₁ - α₁ * x₀ - e₁) 0 + max (α₁ * x₀ + e₁ - u₁) 0) +
        gaussianNewsvendorObj (u₁ + u₂ e₁ - (α₁ + α₂) * x₀ - e₁) := by
  set c₁ := 2 * max (u₁ - α₁ * x₀ - e₁) 0 + max (α₁ * x₀ + e₁ - u₁) 0
  set a₂ := u₁ + u₂ e₁ - (α₁ + α₂) * x₀ - e₁
  have hfun : (fun e₂ : ℝ ↦ twoStageRelaxedCost x₀ α₁ α₂ u₁ u₂ (e₁, e₂)) =
      fun e₂ ↦ c₁ + (2 * max (a₂ - e₂) 0 + max (e₂ - a₂) 0) := by
    ext e₂; rw [twoStageRelaxedCost_def]; congr 3; dsimp [a₂]; ring
  rw [hfun, integral_add (integrable_const c₁) (integrable_gaussianNewsvendorIntegrand a₂),
    integral_const, probReal_univ, one_smul, gaussianNewsvendorObj_def]

/-- Exact separable decomposition of the expected two-stage cost under $u_2^*$: the stage-1
expectation is `gaussianNewsvendorObj (u₁ - α₁ * x₀)` and the stage-2 expectation is independent
of $u_1$. -/
theorem expectedTwoStageCost_u₂Star_eq (x₀ α₁ α₂ u₁ : ℝ) :
    expectedTwoStageCost x₀ α₁ α₂ u₁ (u₂Star x₀ α₁ α₂ u₁) =
      gaussianNewsvendorObj (u₁ - α₁ * x₀) +
        ∫ e₁, gaussianNewsvendorObj
          (min optimalNewsvendorQuantile (200 - (α₁ + α₂) * x₀ - e₁)) ∂(gaussianReal 0 1) := by
  rw [expectedTwoStageCost_def, integral_prod _ (integrable_twoStageRelaxedCost_u₂Star x₀ α₁ α₂ u₁)]
  have hcongr : (fun e₁ : ℝ ↦
        ∫ e₂, twoStageRelaxedCost x₀ α₁ α₂ u₁ (u₂Star x₀ α₁ α₂ u₁) (e₁, e₂) ∂(gaussianReal 0 1)) =
      fun e₁ ↦ (2 * max ((u₁ - α₁ * x₀) - e₁) 0 + max (e₁ - (u₁ - α₁ * x₀)) 0) +
        gaussianNewsvendorObj (min optimalNewsvendorQuantile (200 - (α₁ + α₂) * x₀ - e₁)) := by
    ext e₁
    rw [integral_snd_twoStageRelaxedCost, u₂Star_shift_eq_min,
      show α₁ * x₀ + e₁ - u₁ = e₁ - (u₁ - α₁ * x₀) by ring]
  have hint_total := (integrable_twoStageRelaxedCost_u₂Star x₀ α₁ α₂ u₁).integral_prod_left
  rw [hcongr] at hint_total ⊢
  have hint1 := integrable_gaussianNewsvendorIntegrand (u₁ - α₁ * x₀)
  have hint2 : Integrable (fun e₁ : ℝ ↦
      gaussianNewsvendorObj (min optimalNewsvendorQuantile (200 - (α₁ + α₂) * x₀ - e₁)))
      (gaussianReal 0 1) :=
    (hint_total.sub hint1).congr (ae_of_all _ fun e₁ ↦ by simp)
  rw [integral_add hint1 hint2, gaussianNewsvendorObj_def]

/-- For fixed $u_1 \in \mathbb{R}$, $u_2^*(x_0, \epsilon_1)$ minimizes `expectedTwoStageCost`
over all integrable second-stage policies $u_2$ satisfying $u_1 + u_2(\epsilon_1) \le 200$. -/
theorem expectedTwoStageCost_u₂Star_le (x₀ α₁ α₂ u₁ : ℝ) {u₂ : ℝ → ℝ}
    (hcap : ∀ e₁, u₁ + u₂ e₁ ≤ 200)
    (hint : Integrable (twoStageRelaxedCost x₀ α₁ α₂ u₁ u₂)
      ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    expectedTwoStageCost x₀ α₁ α₂ u₁ (u₂Star x₀ α₁ α₂ u₁) ≤
      expectedTwoStageCost x₀ α₁ α₂ u₁ u₂ := by
  rw [expectedTwoStageCost_def, expectedTwoStageCost_def,
    integral_prod _ (integrable_twoStageRelaxedCost_u₂Star x₀ α₁ α₂ u₁), integral_prod _ hint]
  refine integral_mono
    (integrable_twoStageRelaxedCost_u₂Star x₀ α₁ α₂ u₁).integral_prod_left
    hint.integral_prod_left fun e₁ ↦ ?_
  rw [integral_snd_twoStageRelaxedCost, integral_snd_twoStageRelaxedCost, u₂Star_shift_eq_min]
  exact add_le_add_right (gaussianNewsvendorObj_min_le_of_le (by linarith [hcap e₁])) _

/-- **Exact optimality for the capped $T = 2$ subproblem**: among all $(u_1, u_2)$ with
$u_1 \le 200$, $u_1 + u_2(\epsilon_1) \le 200$, and integrable two-stage cost,
$(u_1^*(x_0), u_2^*(x_0, \cdot))$ with $u_1^*(x_0) = \min\{\alpha_1 x_0 + a_0, 200\}$ achieves the
minimum expected cost, with strict inequality whenever $u_1 \ne u_1^*(x_0)$. -/
theorem expectedTwoStageCost_capped_le (x₀ α₁ α₂ : ℝ) {u₁ : ℝ} {u₂ : ℝ → ℝ}
    (hu₁ : u₁ ≤ 200) (hcap : ∀ e₁, u₁ + u₂ e₁ ≤ 200)
    (hint : Integrable (twoStageRelaxedCost x₀ α₁ α₂ u₁ u₂)
      ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    expectedTwoStageCost x₀ α₁ α₂ (u₁StarCapped x₀ α₁)
        (u₂Star x₀ α₁ α₂ (u₁StarCapped x₀ α₁)) ≤
      expectedTwoStageCost x₀ α₁ α₂ u₁ u₂ ∧
    (u₁ ≠ u₁StarCapped x₀ α₁ →
      expectedTwoStageCost x₀ α₁ α₂ (u₁StarCapped x₀ α₁)
          (u₂Star x₀ α₁ α₂ (u₁StarCapped x₀ α₁)) <
        expectedTwoStageCost x₀ α₁ α₂ u₁ u₂) := by
  have hu₁_shift : u₁StarCapped x₀ α₁ - α₁ * x₀ =
      min optimalNewsvendorQuantile (200 - α₁ * x₀) := by
    rw [u₁StarCapped_def]
    rcases le_total (α₁ * x₀ + optimalNewsvendorQuantile) 200 with hle | hge
    · rw [min_eq_left hle, min_eq_left (by linarith)]; ring
    · rw [min_eq_right hge, min_eq_right (by linarith)]
  have hle_u₂ := expectedTwoStageCost_u₂Star_le x₀ α₁ α₂ u₁ hcap hint
  have hbase : expectedTwoStageCost x₀ α₁ α₂ (u₁StarCapped x₀ α₁)
      (u₂Star x₀ α₁ α₂ (u₁StarCapped x₀ α₁)) ≤
    expectedTwoStageCost x₀ α₁ α₂ u₁ (u₂Star x₀ α₁ α₂ u₁) := by
    rw [expectedTwoStageCost_u₂Star_eq, expectedTwoStageCost_u₂Star_eq, hu₁_shift]
    exact add_le_add_left (gaussianNewsvendorObj_min_le_of_le (sub_le_sub_right hu₁ _)) _
  refine ⟨hbase.trans hle_u₂, fun hne ↦ lt_of_lt_of_le ?_ hle_u₂⟩
  rw [expectedTwoStageCost_u₂Star_eq, expectedTwoStageCost_u₂Star_eq, hu₁_shift]
  have hlt := gaussianNewsvendorObj_min_lt_of_le_of_ne (sub_le_sub_right hu₁ (α₁ * x₀))
    fun heq ↦ hne (by linarith [hu₁_shift])
  linarith

/-- **Exact optimality for the unconstrained-$u_1$ two-stage relaxation**: when only
$u_1 + u_2(\epsilon_1) \le 200$ is imposed, $u_1^{**}(x_0) = \alpha_1 x_0 + a_0$ paired with
$u_2^*(x_0, \cdot)$ is feasible and minimizes expected cost over all $u_1 \in \mathbb{R}$, with
strict inequality whenever $u_1 \ne \alpha_1 x_0 + a_0$. -/
theorem expectedTwoStageCost_unconstrained_le (x₀ α₁ α₂ : ℝ) (u₁ : ℝ) {u₂ : ℝ → ℝ}
    (hcap : ∀ e₁, u₁ + u₂ e₁ ≤ 200)
    (hint : Integrable (twoStageRelaxedCost x₀ α₁ α₂ u₁ u₂)
      ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    expectedTwoStageCost x₀ α₁ α₂ (u₁StarUnconstrained x₀ α₁)
        (u₂Star x₀ α₁ α₂ (u₁StarUnconstrained x₀ α₁)) ≤
      expectedTwoStageCost x₀ α₁ α₂ u₁ u₂ ∧
    (u₁ ≠ u₁StarUnconstrained x₀ α₁ →
      expectedTwoStageCost x₀ α₁ α₂ (u₁StarUnconstrained x₀ α₁)
          (u₂Star x₀ α₁ α₂ (u₁StarUnconstrained x₀ α₁)) <
        expectedTwoStageCost x₀ α₁ α₂ u₁ u₂) := by
  have hle_u₂ := expectedTwoStageCost_u₂Star_le x₀ α₁ α₂ u₁ hcap hint
  have hshift : u₁StarUnconstrained x₀ α₁ - α₁ * x₀ = optimalNewsvendorQuantile := by
    rw [u₁StarUnconstrained_def]; ring
  have hbase : expectedTwoStageCost x₀ α₁ α₂ (u₁StarUnconstrained x₀ α₁)
      (u₂Star x₀ α₁ α₂ (u₁StarUnconstrained x₀ α₁)) ≤
    expectedTwoStageCost x₀ α₁ α₂ u₁ (u₂Star x₀ α₁ α₂ u₁) := by
    rw [expectedTwoStageCost_u₂Star_eq, expectedTwoStageCost_u₂Star_eq, hshift]
    exact add_le_add_left (gaussianNewsvendorObj_optimal_le (u₁ - α₁ * x₀)) _
  refine ⟨hbase.trans hle_u₂, fun hne ↦ lt_of_lt_of_le ?_ hle_u₂⟩
  rw [expectedTwoStageCost_u₂Star_eq, expectedTwoStageCost_u₂Star_eq, hshift]
  have hlt := gaussianNewsvendorObj_strict_min (a := u₁ - α₁ * x₀) fun heq ↦
    hne (by rw [u₁StarUnconstrained_def]; linarith)
  linarith

/-- On the standing parameter regime $\alpha_1 = \alpha_2 = 50$ and $x_0 = 5 \in [0, 6]$,
$\alpha_1 x_0 + a_0 > 200$, so $(u_1^{**}(x_0), u_2^*(x_0, \cdot))$ satisfies
$u_1^{**}(x_0) + u_2^*(x_0, \epsilon_1) \le 200$ for all $\epsilon_1 \in \mathbb{R}$ and achieves a
strictly smaller expected two-stage cost than the $u_1 \le 200$-capped solution. -/
theorem erratum_appendixD_unconstrained_u1_strict_lt :
    (5 : ℝ) ∈ Icc 0 6 ∧
      200 < (50 : ℝ) * 5 + optimalNewsvendorQuantile ∧
      (∀ e₁ : ℝ,
        u₁StarUnconstrained 5 50 + u₂Star 5 50 50 (u₁StarUnconstrained 5 50) e₁ ≤ 200) ∧
      gaussianNewsvendorObj (u₁StarUnconstrained 5 50 - 50 * 5) <
        gaussianNewsvendorObj (min (50 * 5 + optimalNewsvendorQuantile) 200 - 50 * 5) ∧
      expectedTwoStageCost 5 50 50 (u₁StarUnconstrained 5 50)
          (u₂Star 5 50 50 (u₁StarUnconstrained 5 50)) <
        expectedTwoStageCost 5 50 50 (u₁StarCapped 5 50)
          (u₂Star 5 50 50 (u₁StarCapped 5 50)) := by
  have ha₀ := optimalNewsvendorQuantile_bounds.1
  have hgt : (200 : ℝ) < 50 * 5 + optimalNewsvendorQuantile := by linarith
  have hne : u₁StarCapped 5 50 ≠ u₁StarUnconstrained 5 50 := by
    rw [u₁StarCapped_def, u₁StarUnconstrained_def, min_eq_right hgt.le]; linarith
  refine ⟨⟨by norm_num, by norm_num⟩, hgt,
    add_u₂Star_le_twoHundred 5 50 50 (u₁StarUnconstrained 5 50), ?_, ?_⟩
  · rw [u₁StarUnconstrained_def, show (50 : ℝ) * 5 + optimalNewsvendorQuantile - 50 * 5 =
      optimalNewsvendorQuantile by ring]
    exact gaussianNewsvendorObj_strict_min (by rw [min_eq_right hgt.le]; linarith)
  · exact ((expectedTwoStageCost_unconstrained_le 5 50 50 (u₁StarCapped 5 50)
      (add_u₂Star_le_twoHundred 5 50 50 (u₁StarCapped 5 50))
      (integrable_twoStageRelaxedCost_u₂Star 5 50 50 (u₁StarCapped 5 50))).2 hne)

end Papers.arxiv_2303_06515
