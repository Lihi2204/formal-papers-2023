module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Cominetti, Valerio Dose, Marco
   Scarsini, "Monotonicity of Equilibria in Nonatomic Congestion Games", arXiv:2308.00434 (v2),
   https://arxiv.org/abs/2308.00434, DOI: https://doi.org/10.1016/j.ejor.2024.01.050. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00434.Defs
public import Papers.arxiv_2308_00434.Continuity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field

/-!
# Monotonicity in Singleton Congestion Games

This module formalizes Section 3 of Roberto Cominetti, Valerio Dose, and Marco Scarsini,
*"Monotonicity of Equilibria in Nonatomic Congestion Games"* (`arXiv:2308.00434v2`),
proving that every singleton congestion game admits a monotonic equilibrium selection (MES)
via strictly increasing cost monotonicity and Tikhonov regularization.

## Main declarations

- `Papers.arxiv_2308_00434.CongestionGame.IsSingletonGame.strategyCost_singleton`,
  `Papers.arxiv_2308_00434.CongestionGame.IsSingletonGame.eqResourceCost_singleton`,
  `Papers.arxiv_2308_00434.CongestionGame.IsSingletonGame.eqCost_le_eqResourceCost`,
  `Papers.arxiv_2308_00434.CongestionGame.IsSingletonGame.eqResourceCost_eq_eqCost_of_pos`,
  `Papers.arxiv_2308_00434.CongestionGame.IsSingletonGame.flowLoad_eq_sum_singleton`:
  singleton congestion game API for strategy costs, equilibrium costs, and resource loads.
- `Papers.arxiv_2308_00434.CongestionGame.eq_eqLoad_of_isEquilibriumLoad_of_strictMonoOn`,
  `CongestionGame.IsSingletonGame.le_of_isEquilibriumLoad_of_strictMonoOn`:
  uniqueness and global demand monotonicity of equilibrium loads under strictly increasing
  resource costs.
- `Papers.arxiv_2308_00434.CongestionGame.R0`,
  `Papers.arxiv_2308_00434.CongestionGame.R0Plus`,
  `Papers.arxiv_2308_00434.CongestionGame.R0Minus`,
  `Papers.arxiv_2308_00434.CongestionGame.R0Eq`,
  `Papers.arxiv_2308_00434.CongestionGame.IsSingletonGame.R0Minus_eq_empty_of_strictMonoOn`:
  the equal-cost resource set `R₀` and its directional perturbation partition `R₀⁺, R₀⁻, R₀⁼`.
- `Papers.arxiv_2308_00434.loadNormSq`,
  `Papers.arxiv_2308_00434.CongestionGame.perturbedGame`,
  `Papers.arxiv_2308_00434.CongestionGame.perturbedGame_beckmannPotential`:
  squared Euclidean norm of load profiles and Tikhonov-regularized congestion games.
- `Papers.arxiv_2308_00434.CongestionGame.IsEquilibriumLoad.convex_combination`,
  `Papers.arxiv_2308_00434.CongestionGame.minNormEqLoad`,
  `Papers.arxiv_2308_00434.CongestionGame.isEquilibriumLoad_minNormEqLoad`,
  `Papers.arxiv_2308_00434.CongestionGame.tendsto_perturbedGame_eqLoad_minNormEqLoad`:
  convexity and compactness of the equilibrium load set, minimal-norm equilibrium load selection,
  and Tikhonov convergence as `ε ↓ 0`.
- `Papers.arxiv_2308_00434.CongestionGame.IsSingletonGame.minNormEqLoad_mono`,
  `Papers.arxiv_2308_00434.CongestionGame.IsSingletonGame.isMES_minNormEqLoad`,
  `Papers.arxiv_2308_00434.CongestionGame.IsSingletonGame.hasMES`:
  monotonicity of the minimal-norm equilibrium load and existence of a monotonic equilibrium
  selection in every singleton congestion game.

## Source correspondence

- Section 3, Theorem 6:
  `IsSingletonGame.le_of_isEquilibriumLoad_of_strictMonoOn`,
  `IsSingletonGame.minNormEqLoad_mono`, `IsSingletonGame.isMES_minNormEqLoad`,
  `IsSingletonGame.hasMES`.
- Eqs. (3.1)–(3.3):
  `R0`, `R0Plus`, `R0Minus`, `R0Eq`, `IsSingletonGame.R0Minus_eq_empty_of_strictMonoOn`.
- Eq. (3.4):
  `loadNormSq`, `perturbedGame`, `perturbedGame_resourcePotential`,
  `perturbedGame_beckmannPotential`, `minNormEqLoad`,
  `tendsto_perturbedGame_eqLoad_minNormEqLoad`.
-/

public section

namespace Papers.arxiv_2308_00434

open scoped BigOperators Topology

attribute [local instance] Classical.propDecidable

private theorem continuous_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Squared Euclidean Norm of Load Profiles -/

/-- The squared Euclidean norm `‖x‖² = ∑_{r ∈ R} x_r²` of a resource load vector `x : R → ℝ`. -/
def loadNormSq {R : Type*} [Fintype R] (x : R → ℝ) : ℝ :=
  ∑ r : R, (x r) ^ 2

theorem loadNormSq_def {R : Type*} [Fintype R] (x : R → ℝ) :
    loadNormSq x = ∑ r : R, (x r) ^ 2 := by rfl

theorem loadNormSq_nonneg {R : Type*} [Fintype R] (x : R → ℝ) :
    0 ≤ loadNormSq x :=
  Finset.sum_nonneg fun r _ ↦ sq_nonneg (x r)

@[simp]
theorem loadNormSq_zero {R : Type*} [Fintype R] :
    loadNormSq (0 : R → ℝ) = 0 := by
  simp [loadNormSq]

theorem loadNormSq_eq_zero_iff {R : Type*} [Fintype R] {x : R → ℝ} :
    loadNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext r
    have hnonneg : ∀ r' ∈ (Finset.univ : Finset R), 0 ≤ (x r') ^ 2 :=
      fun r' _ ↦ sq_nonneg (x r')
    have hr : (x r) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h r (Finset.mem_univ r)
    exact sq_eq_zero_iff.mp hr
  · rintro rfl
    exact loadNormSq_zero

theorem continuous_loadNormSq {R : Type*} [Fintype R] :
    Continuous (loadNormSq : (R → ℝ) → ℝ) := by
  unfold loadNormSq
  refine continuous_sum Finset.univ _ fun r _ ↦ ?_
  exact (continuous_apply r).pow 2

/-- Parallelogram midpoint identity for `loadNormSq`:
`‖(1/2) x₁ + (1/2) x₂‖² = (1/2) ‖x₁‖² + (1/2) ‖x₂‖² - (1/4) ‖x₁ - x₂‖²`. -/
theorem loadNormSq_midpoint {R : Type*} [Fintype R] (x₁ x₂ : R → ℝ) :
    loadNormSq (fun r ↦ (1 / 2 : ℝ) * x₁ r + (1 / 2 : ℝ) * x₂ r) =
      (1 / 2 : ℝ) * loadNormSq x₁ + (1 / 2 : ℝ) * loadNormSq x₂ -
        (1 / 4 : ℝ) * loadNormSq (x₁ - x₂) := by
  unfold loadNormSq
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Pi.sub_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

namespace CongestionGame

variable {R H : Type*}

/-! ### Singleton Congestion Game API -/

/-- The strategy cost of a singleton `{r}` under a load vector `x` is `G.cost r (x r)`. -/
@[simp]
theorem loadStrategyCost_singleton (G : CongestionGame R H) (x : R → ℝ) (r : R) :
    G.loadStrategyCost x {r} = G.cost r (x r) := by
  rw [G.loadStrategyCost_def, Finset.sum_singleton]

/-- The strategy cost of a singleton `{r}` under a flow `f` is `G.cost r (G.flowLoad f r)`. -/
@[simp]
theorem strategyCost_singleton [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (f : H → Finset R → ℝ) (r : R) :
    G.strategyCost f {r} = G.cost r (G.flowLoad f r) := by
  rw [G.strategyCost_def, Finset.sum_singleton]

/-- In a singleton congestion game, the strategy cost of `{r}` under `f` is
`G.cost r (G.flowLoad f r)`. -/
theorem IsSingletonGame.strategyCost_singleton [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (_hG : G.IsSingletonGame) (f : H → Finset R → ℝ) (r : R) :
    G.strategyCost f {r} = G.cost r (G.flowLoad f r) :=
  G.strategyCost_singleton f r

/-- The sum of equilibrium resource costs over a singleton `{r}` is `G.eqResourceCost μ r`. -/
theorem eqResourceCost_singleton [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (μ : H → ℝ) (r : R) :
    (∑ r' ∈ ({r} : Finset R), G.eqResourceCost μ r') = G.eqResourceCost μ r :=
  Finset.sum_singleton (f := G.eqResourceCost μ) r

/-- In a singleton congestion game, the sum of equilibrium resource costs over `{r}` is
`G.eqResourceCost μ r`. -/
theorem IsSingletonGame.eqResourceCost_singleton [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (_hG : G.IsSingletonGame) (μ : H → ℝ) (r : R) :
    (∑ r' ∈ ({r} : Finset R), G.eqResourceCost μ r') = G.eqResourceCost μ r :=
  Finset.sum_singleton _ _

/-- In a singleton congestion game, summing over strategies `s ∈ G.strategies h` is equivalent to
summing over singleton resources `r ∈ G.singletonResources h`. -/
theorem IsSingletonGame.sum_strategies_eq [DecidableEq R] {α : Type*} [AddCommMonoid α]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) (h : H) (g : Finset R → α) :
    ∑ s ∈ G.strategies h, g s = ∑ r ∈ G.singletonResources h, g {r} := by
  refine (Finset.sum_bij (fun r _ ↦ ({r} : Finset R)) ?_ ?_ ?_ ?_).symm
  · intro r hr
    exact (hG.singleton_mem_strategies_iff h r).mpr hr
  · intro r₁ _ r₂ _ h12
    exact Finset.singleton_injective h12
  · intro s hs
    obtain ⟨r, hr, rfl⟩ := (hG.mem_strategies_iff h s).mp hs
    exact ⟨r, hr, rfl⟩
  · intro r _
    rfl

/-- In a singleton congestion game, the equilibrium cost of commodity `h` is at most the
equilibrium resource cost of every resource `r ∈ G.singletonResources h`. -/
theorem IsSingletonGame.eqCost_le_eqResourceCost [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) (μ : H → ℝ) {h : H} {r : R}
    (hr : r ∈ G.singletonResources h) :
    G.eqCost μ h ≤ G.eqResourceCost μ r := by
  have hs : {r} ∈ G.strategies h := (hG.singleton_mem_strategies_iff h r).mpr hr
  simpa using G.eqCost_le_sum_eqResourceCost μ hs

/-- In a singleton congestion game, for any equilibrium load profile `x` at demand `μ` and any
resource `r ∈ G.singletonResources h`, `G.eqCost μ h ≤ G.cost r (x r)`. -/
theorem IsSingletonGame.eqCost_le_cost_of_isEquilibriumLoad
    [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {μ : H → ℝ} {x : R → ℝ}
    (hx : G.IsEquilibriumLoad μ x) {h : H} {r : R} (hr : r ∈ G.singletonResources h) :
    G.eqCost μ h ≤ G.cost r (x r) := by
  rw [← G.eqResourceCost_eq_of_isEquilibriumLoad hx r]
  exact hG.eqCost_le_eqResourceCost μ hr

/-- In a singleton congestion game, every commodity `h` has at least one feasible resource
`r ∈ G.singletonResources h` achieving `G.eqResourceCost μ r = G.eqCost μ h`. -/
theorem IsSingletonGame.exists_mem_singletonResources_eqResourceCost_eq_eqCost
    [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) (μ : H → ℝ) (h : H) :
    ∃ r ∈ G.singletonResources h, G.eqResourceCost μ r = G.eqCost μ h := by
  obtain ⟨s, hs, heq⟩ := G.exists_mem_strategies_sum_eqResourceCost_eq_eqCost μ h
  obtain ⟨r, hr, rfl⟩ := (hG.mem_strategies_iff h s).mp hs
  exact ⟨r, hr, by simpa using heq⟩

/-- In a singleton congestion game, for any equilibrium load `x` at demand `μ`, every commodity
`h` has at least one feasible resource `r ∈ G.singletonResources h` achieving
`G.cost r (x r) = G.eqCost μ h`. -/
theorem IsSingletonGame.exists_mem_singletonResources_cost_eq_eqCost
    [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {μ : H → ℝ} {x : R → ℝ}
    (hx : G.IsEquilibriumLoad μ x) (h : H) :
    ∃ r ∈ G.singletonResources h, G.cost r (x r) = G.eqCost μ h := by
  obtain ⟨r, hr, heq⟩ := hG.exists_mem_singletonResources_eqResourceCost_eq_eqCost μ h
  rw [G.eqResourceCost_eq_of_isEquilibriumLoad hx r] at heq
  exact ⟨r, hr, heq⟩

/-- In a singleton congestion game, if a feasible flow `f` assigns positive flow to `{r}` for
commodity `h`, then `r ∈ G.singletonResources h`. -/
theorem IsSingletonGame.mem_singletonResources_of_pos [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsFeasibleFlow μ f) {h : H} {r : R} (hpos : 0 < f h {r}) :
    r ∈ G.singletonResources h := by
  rw [← hG.singleton_mem_strategies_iff]
  by_contra hnot
  exact hpos.ne' (hf.eq_zero_of_not_mem hnot)

/-- In a singleton congestion game, if a feasible flow `f` assigns flow to `{r}` for `r` outside
`G.singletonResources h`, that flow is zero. -/
theorem IsSingletonGame.eq_zero_of_not_mem_singletonResources [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsFeasibleFlow μ f) {h : H} {r : R} (hr : r ∉ G.singletonResources h) :
    f h {r} = 0 := by
  apply hf.eq_zero_of_not_mem
  rwa [hG.singleton_mem_strategies_iff]

/-- In a singleton congestion game, if a Wardrop equilibrium flow `f` assigns positive flow
`0 < f h {r}`, then `r ∈ G.singletonResources h`, `G.cost r (G.flowLoad f r) = G.eqCost μ h`,
and `G.eqResourceCost μ r = G.eqCost μ h`. -/
theorem IsSingletonGame.eqResourceCost_eq_eqCost_of_pos
    [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsWardropEquilibrium μ f) {h : H} {r : R} (hpos : 0 < f h {r}) :
    r ∈ G.singletonResources h ∧
      G.cost r (G.flowLoad f r) = G.eqCost μ h ∧
      G.eqResourceCost μ r = G.eqCost μ h := by
  have hr : r ∈ G.singletonResources h :=
    hG.mem_singletonResources_of_pos hf.isFeasibleFlow hpos
  have hs : {r} ∈ G.strategies h := (hG.singleton_mem_strategies_iff h r).mpr hr
  have hcost : G.cost r (G.flowLoad f r) = G.eqCost μ h := by
    simpa using G.strategyCost_eq_eqCost_of_pos hf hs hpos
  refine ⟨hr, hcost, ?_⟩
  rw [G.eqResourceCost_eq_of_isWardropEquilibrium hf r, hcost]

/-- In a singleton congestion game, for any feasible flow `f` and resource `r`, the induced load
is `G.flowLoad f r = ∑_{h ∈ H} f h {r}`. -/
theorem IsSingletonGame.flowLoad_eq_sum_singleton [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsFeasibleFlow μ f) (r : R) :
    G.flowLoad f r = ∑ h : H, f h {r} := by
  rw [G.flowLoad_def]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [hG.sum_strategies_eq h]
  simp only [Finset.mem_singleton, Finset.sum_ite_eq]
  split_ifs with hr
  · rfl
  · exact (hG.eq_zero_of_not_mem_singletonResources hf hr).symm

/-- In a singleton congestion game, for any feasible flow `f` and commodity `h`,
`∑_{r ∈ R^h} f h {r} = μ h`. -/
theorem IsSingletonGame.sum_singletonResources_eq [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsFeasibleFlow μ f) (h : H) :
    ∑ r ∈ G.singletonResources h, f h {r} = μ h := by
  rw [← hG.sum_strategies_eq h (f h), hf.sum_eq h]

/-- In a singleton congestion game, for any feasible flow `f` and commodity `h`,
`∑_{r ∈ R} f h {r} = μ h`. -/
theorem IsSingletonGame.sum_univ_singleton_eq [Fintype R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsFeasibleFlow μ f) (h : H) :
    ∑ r : R, f h {r} = μ h := by
  classical
  rw [← hG.sum_singletonResources_eq hf h]
  refine (Finset.sum_subset (Finset.subset_univ (G.singletonResources h)) ?_).symm
  intro r _ hr
  exact hG.eq_zero_of_not_mem_singletonResources hf hr

/-! ### Uniqueness and Monotonicity of Equilibrium Loads for Strictly Increasing Costs -/

/-- If all resource cost functions are strictly increasing on `[0, ∞)`, then any equilibrium load
profile `x` for demand `μ` coincides with `G.eqLoad μ`. -/
theorem eq_eqLoad_of_isEquilibriumLoad_of_strictMonoOn [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hstrict : ∀ r, StrictMonoOn (G.cost r) (Set.Ici 0))
    {μ : H → ℝ} {x : R → ℝ} (hx : G.IsEquilibriumLoad μ x) :
    x = G.eqLoad μ :=
  G.eq_of_isEquilibriumLoad_of_strictMonoOn hstrict hx (G.isEquilibriumLoad_eqLoad hx.isDemand)

/-- In a singleton congestion game with strictly increasing resource costs on `[0, ∞)`,
equilibrium resource loads and equilibrium commodity costs are globally monotone with respect
to demand: if `μ₁ ≤ μ₂`, `hx₁ : G.IsEquilibriumLoad μ₁ x₁`, and `hx₂ : G.IsEquilibriumLoad μ₂ x₂`,
then `x₁ r ≤ x₂ r` for every `r ∈ R` and `G.eqCost μ₁ h ≤ G.eqCost μ₂ h` for every `h ∈ H`. -/
theorem IsSingletonGame.le_of_isEquilibriumLoad_of_strictMonoOn
    [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame)
    (hstrict : ∀ r, StrictMonoOn (G.cost r) (Set.Ici 0))
    {μ₁ μ₂ : H → ℝ} (hμ₁₂ : μ₁ ≤ μ₂) {x₁ x₂ : R → ℝ}
    (hx₁ : G.IsEquilibriumLoad μ₁ x₁) (hx₂ : G.IsEquilibriumLoad μ₂ x₂) :
    (∀ r : R, x₁ r ≤ x₂ r) ∧ (∀ h : H, G.eqCost μ₁ h ≤ G.eqCost μ₂ h) := by
  cases nonempty_fintype R
  rcases (G.isEquilibriumLoad_def μ₁ x₁).mp hx₁ with ⟨f₁, hf₁, rfl⟩
  rcases (G.isEquilibriumLoad_def μ₂ x₂).mp hx₂ with ⟨f₂, hf₂, rfl⟩
  have hx₁_eq : G.IsEquilibriumLoad μ₁ (G.flowLoad f₁) :=
    (G.isEquilibriumLoad_def μ₁ (G.flowLoad f₁)).mpr ⟨f₁, hf₁, rfl⟩
  have hx₂_eq : G.IsEquilibriumLoad μ₂ (G.flowLoad f₂) :=
    (G.isEquilibriumLoad_def μ₂ (G.flowLoad f₂)).mpr ⟨f₂, hf₂, rfl⟩
  let R_neg : Finset R := {r : R | G.flowLoad f₂ r < G.flowLoad f₁ r}
  let H_neg : Finset H := {h : H | G.eqCost μ₂ h < G.eqCost μ₁ h}
  -- Claim 1: If `r ∈ R_neg` and `h ∉ H_neg`, then `f₁ h {r} = 0`.
  have hclaim1 : ∀ r ∈ R_neg, ∀ h : H, h ∉ H_neg → f₁ h {r} = 0 := by
    intro r hr h hh
    by_contra hne
    have hpos : 0 < f₁ h {r} :=
      lt_of_le_of_ne (hf₁.isFeasibleFlow.nonneg h {r}) (Ne.symm hne)
    obtain ⟨hr_mem, hcost₁, _⟩ := hG.eqResourceCost_eq_eqCost_of_pos hf₁ hpos
    have hlt_load : G.flowLoad f₂ r < G.flowLoad f₁ r := (Finset.mem_filter.mp hr).2
    have hlt_cost : G.cost r (G.flowLoad f₂ r) < G.cost r (G.flowLoad f₁ r) :=
      hstrict r (hx₂_eq.nonneg r) (hx₁_eq.nonneg r) hlt_load
    have hle_cost₂ : G.eqCost μ₂ h ≤ G.cost r (G.flowLoad f₂ r) :=
      hG.eqCost_le_cost_of_isEquilibriumLoad hx₂_eq hr_mem
    have hlt_eqCost : G.eqCost μ₂ h < G.eqCost μ₁ h := by
      linarith
    exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hlt_eqCost⟩)
  have hload₁_eq : ∀ r ∈ R_neg, G.flowLoad f₁ r = ∑ h ∈ H_neg, f₁ h {r} := by
    intro r hr
    rw [hG.flowLoad_eq_sum_singleton hf₁.isFeasibleFlow r]
    refine (Finset.sum_subset (Finset.subset_univ H_neg) ?_).symm
    intro h _ hh
    exact hclaim1 r hr h hh
  -- Claim 2: If `h ∈ H_neg` and `r ∉ R_neg`, then `f₂ h {r} = 0`.
  have hclaim2 : ∀ h ∈ H_neg, ∀ r : R, r ∉ R_neg → f₂ h {r} = 0 := by
    intro h hh r hr
    by_contra hne
    have hpos : 0 < f₂ h {r} :=
      lt_of_le_of_ne (hf₂.isFeasibleFlow.nonneg h {r}) (Ne.symm hne)
    obtain ⟨hr_mem, hcost₂, _⟩ := hG.eqResourceCost_eq_eqCost_of_pos hf₂ hpos
    have hlt_eqCost : G.eqCost μ₂ h < G.eqCost μ₁ h := (Finset.mem_filter.mp hh).2
    have hle_cost₁ : G.eqCost μ₁ h ≤ G.cost r (G.flowLoad f₁ r) :=
      hG.eqCost_le_cost_of_isEquilibriumLoad hx₁_eq hr_mem
    have hle_load : G.flowLoad f₁ r ≤ G.flowLoad f₂ r := by
      by_contra! hgt
      exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hgt⟩)
    have hmono_cost : G.cost r (G.flowLoad f₁ r) ≤ G.cost r (G.flowLoad f₂ r) :=
      G.cost_le_cost_of_le r (hx₁_eq.nonneg r) hle_load
    linarith
  have hdemand₂_eq : ∀ h ∈ H_neg, μ₂ h = ∑ r ∈ R_neg, f₂ h {r} := by
    intro h hh
    rw [← hG.sum_univ_singleton_eq hf₂.isFeasibleFlow h]
    refine (Finset.sum_subset (Finset.subset_univ R_neg) ?_).symm
    intro r _ hr
    exact hclaim2 h hh r hr
  -- Claim 3: Summing over `r ∈ R_neg` and `h ∈ H_neg`.
  have hsum_le : ∑ r ∈ R_neg, G.flowLoad f₁ r ≤ ∑ r ∈ R_neg, G.flowLoad f₂ r := by
    calc
      ∑ r ∈ R_neg, G.flowLoad f₁ r
        = ∑ r ∈ R_neg, ∑ h ∈ H_neg, f₁ h {r} :=
            Finset.sum_congr rfl fun r hr ↦ hload₁_eq r hr
      _ = ∑ h ∈ H_neg, ∑ r ∈ R_neg, f₁ h {r} := Finset.sum_comm
      _ ≤ ∑ h ∈ H_neg, ∑ r : R, f₁ h {r} := by
            refine Finset.sum_le_sum fun h _ ↦ ?_
            exact Finset.sum_le_univ_sum_of_nonneg fun r ↦ hf₁.isFeasibleFlow.nonneg h {r}
      _ = ∑ h ∈ H_neg, μ₁ h :=
            Finset.sum_congr rfl fun h _ ↦ hG.sum_univ_singleton_eq hf₁.isFeasibleFlow h
      _ ≤ ∑ h ∈ H_neg, μ₂ h := Finset.sum_le_sum fun h _ ↦ hμ₁₂ h
      _ = ∑ h ∈ H_neg, ∑ r ∈ R_neg, f₂ h {r} :=
            Finset.sum_congr rfl fun h hh ↦ hdemand₂_eq h hh
      _ = ∑ r ∈ R_neg, ∑ h ∈ H_neg, f₂ h {r} := Finset.sum_comm
      _ ≤ ∑ r ∈ R_neg, ∑ h : H, f₂ h {r} := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            exact Finset.sum_le_univ_sum_of_nonneg fun h ↦ hf₂.isFeasibleFlow.nonneg h {r}
      _ = ∑ r ∈ R_neg, G.flowLoad f₂ r :=
            Finset.sum_congr rfl fun r _ ↦
              (hG.flowLoad_eq_sum_singleton hf₂.isFeasibleFlow r).symm
  -- Claim 4: `R_neg = ∅`, hence `x₁ r ≤ x₂ r` for all `r` and `eqCost μ₁ h ≤ eqCost μ₂ h`.
  have hload_mono : ∀ r : R, G.flowLoad f₁ r ≤ G.flowLoad f₂ r := by
    intro r
    by_contra! hlt
    have hr : r ∈ R_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩
    have hsum_lt : ∑ r' ∈ R_neg, G.flowLoad f₂ r' < ∑ r' ∈ R_neg, G.flowLoad f₁ r' :=
      Finset.sum_lt_sum_of_nonempty ⟨r, hr⟩ fun r' hr' ↦ (Finset.mem_filter.mp hr').2
    exact not_lt_of_ge hsum_le hsum_lt
  refine ⟨hload_mono, fun h ↦ ?_⟩
  obtain ⟨r, hr, hcost₂⟩ := hG.exists_mem_singletonResources_cost_eq_eqCost hx₂_eq h
  calc
    G.eqCost μ₁ h ≤ G.cost r (G.flowLoad f₁ r) :=
      hG.eqCost_le_cost_of_isEquilibriumLoad hx₁_eq hr
    _ ≤ G.cost r (G.flowLoad f₂ r) :=
      G.cost_le_cost_of_le r (hx₁_eq.nonneg r) (hload_mono r)
    _ = G.eqCost μ₂ h := hcost₂

/-- In a singleton congestion game with strictly increasing resource costs on `[0, ∞)`,
`G.eqLoad` is monotone with respect to nonnegative demands. -/
theorem IsSingletonGame.eqLoad_mono_of_strictMonoOn
    [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame)
    (hstrict : ∀ r, StrictMonoOn (G.cost r) (Set.Ici 0))
    {μ₁ μ₂ : H → ℝ} (hμ₁ : IsDemand μ₁) (hμ₂ : IsDemand μ₂) (hμ₁₂ : μ₁ ≤ μ₂) (r : R) :
    G.eqLoad μ₁ r ≤ G.eqLoad μ₂ r :=
  (hG.le_of_isEquilibriumLoad_of_strictMonoOn hstrict hμ₁₂
    (G.isEquilibriumLoad_eqLoad hμ₁) (G.isEquilibriumLoad_eqLoad hμ₂)).1 r

/-- In a singleton congestion game with strictly increasing resource costs on `[0, ∞)`,
`G.eqLoad` is a monotonic equilibrium selection (MES). -/
theorem IsSingletonGame.isMES_eqLoad_of_strictMonoOn
    [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame)
    (hstrict : ∀ r, StrictMonoOn (G.cost r) (Set.Ici 0)) :
    G.IsMES G.eqLoad :=
  (G.isMES_def G.eqLoad).mpr
    ⟨fun _ hμ ↦ G.isEquilibriumLoad_eqLoad hμ,
     fun _ _ hμ₁ hμ₂ hle r ↦ hG.eqLoad_mono_of_strictMonoOn hstrict hμ₁ hμ₂ hle r⟩

/-! ### Equal-Cost Resource Set `R₀` and Directional Perturbation Partition `R₀⁺, R₀⁻, R₀⁼` -/

/-- The set `R₀(μ₀, h) = {r ∈ R | γ̂_r(μ₀) = λ^h(μ₀)}` of resources whose equilibrium resource
cost at demand `μ₀` equals the equilibrium cost of commodity `h`. -/
noncomputable def R0 [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ₀ : H → ℝ) (h : H) : Finset R :=
  {r : R | G.eqResourceCost μ₀ r = G.eqCost μ₀ h}

theorem R0_def [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ₀ : H → ℝ) (h : H) :
    G.R0 μ₀ h = ({r : R | G.eqResourceCost μ₀ r = G.eqCost μ₀ h} : Finset R) := by rfl

@[simp]
theorem mem_R0_iff [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ₀ : H → ℝ) (h : H) (r : R) :
    r ∈ G.R0 μ₀ h ↔ G.eqResourceCost μ₀ r = G.eqCost μ₀ h := by
  simp [G.R0_def]

/-- In a singleton congestion game, the active resources for commodity `h` at demand `μ₀` are
precisely the feasible resources in `G.singletonResources h` belonging to `G.R0 μ₀ h`. -/
theorem IsSingletonGame.activeResources_eq_inter_R0 [Fintype R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) (μ₀ : H → ℝ) (h : H) :
    G.activeResources μ₀ h = G.singletonResources h ∩ G.R0 μ₀ h := by
  ext r
  simp only [mem_activeResources_iff, mem_activeStrategies_iff, Finset.mem_inter, mem_R0_iff]
  constructor
  · rintro ⟨s, ⟨hs, hcost⟩, hrs⟩
    obtain ⟨r', hr', rfl⟩ := (hG.mem_strategies_iff h s).mp hs
    have hrr' : r = r' := Finset.mem_singleton.mp hrs
    subst hrr'
    exact ⟨hr', by simpa using hcost⟩
  · rintro ⟨hr, hcost⟩
    refine ⟨{r}, ⟨(hG.singleton_mem_strategies_iff h r).mpr hr, ?_⟩,
      Finset.mem_singleton_self r⟩
    simpa using hcost

/-- In a singleton congestion game, `G.activeResources μ₀ h ⊆ G.R0 μ₀ h`. -/
theorem IsSingletonGame.activeResources_subset_R0 [Fintype R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) (μ₀ : H → ℝ) (h : H) :
    G.activeResources μ₀ h ⊆ G.R0 μ₀ h := by
  rw [hG.activeResources_eq_inter_R0]
  exact Finset.inter_subset_right

/-- The subset `R₀⁺(μ₀, h, t) = {r ∈ R₀(μ₀, h) | x_r(μ₀ + t e^h) > x_r(μ₀)}` of resources in
`R₀(μ₀, h)` whose equilibrium load strictly increases under a demand perturbation `t` for
commodity `h`. -/
noncomputable def R0Plus [Fintype R] [Fintype H] [DecidableEq H] [DecidableEq R]
    (G : CongestionGame R H) (μ₀ : H → ℝ) (h : H) (t : ℝ) : Finset R :=
  {r ∈ G.R0 μ₀ h | G.eqLoad μ₀ r < G.eqLoad (Function.update μ₀ h (μ₀ h + t)) r}

/-- The subset `R₀⁻(μ₀, h, t) = {r ∈ R₀(μ₀, h) | x_r(μ₀ + t e^h) < x_r(μ₀)}` of resources in
`R₀(μ₀, h)` whose equilibrium load strictly decreases under a demand perturbation `t` for
commodity `h`. -/
noncomputable def R0Minus [Fintype R] [Fintype H] [DecidableEq H] [DecidableEq R]
    (G : CongestionGame R H) (μ₀ : H → ℝ) (h : H) (t : ℝ) : Finset R :=
  {r ∈ G.R0 μ₀ h | G.eqLoad (Function.update μ₀ h (μ₀ h + t)) r < G.eqLoad μ₀ r}

/-- The subset `R₀⁼(μ₀, h, t) = {r ∈ R₀(μ₀, h) | x_r(μ₀ + t e^h) = x_r(μ₀)}` of resources in
`R₀(μ₀, h)` whose equilibrium load stays unchanged under a demand perturbation `t` for
commodity `h`. -/
noncomputable def R0Eq [Fintype R] [Fintype H] [DecidableEq H] [DecidableEq R]
    (G : CongestionGame R H) (μ₀ : H → ℝ) (h : H) (t : ℝ) : Finset R :=
  {r ∈ G.R0 μ₀ h | G.eqLoad (Function.update μ₀ h (μ₀ h + t)) r = G.eqLoad μ₀ r}

@[simp]
theorem mem_R0Plus_iff [Fintype R] [Fintype H] [DecidableEq H] [DecidableEq R]
    (G : CongestionGame R H) (μ₀ : H → ℝ) (h : H) (t : ℝ) (r : R) :
    r ∈ G.R0Plus μ₀ h t ↔
      r ∈ G.R0 μ₀ h ∧ G.eqLoad μ₀ r < G.eqLoad (Function.update μ₀ h (μ₀ h + t)) r := by
  change r ∈ ({r ∈ G.R0 μ₀ h |
    G.eqLoad μ₀ r < G.eqLoad (Function.update μ₀ h (μ₀ h + t)) r} : Finset R) ↔ _
  exact Finset.mem_filter

@[simp]
theorem mem_R0Minus_iff [Fintype R] [Fintype H] [DecidableEq H] [DecidableEq R]
    (G : CongestionGame R H) (μ₀ : H → ℝ) (h : H) (t : ℝ) (r : R) :
    r ∈ G.R0Minus μ₀ h t ↔
      r ∈ G.R0 μ₀ h ∧ G.eqLoad (Function.update μ₀ h (μ₀ h + t)) r < G.eqLoad μ₀ r := by
  change r ∈ ({r ∈ G.R0 μ₀ h |
    G.eqLoad (Function.update μ₀ h (μ₀ h + t)) r < G.eqLoad μ₀ r} : Finset R) ↔ _
  exact Finset.mem_filter

@[simp]
theorem mem_R0Eq_iff [Fintype R] [Fintype H] [DecidableEq H] [DecidableEq R]
    (G : CongestionGame R H) (μ₀ : H → ℝ) (h : H) (t : ℝ) (r : R) :
    r ∈ G.R0Eq μ₀ h t ↔
      r ∈ G.R0 μ₀ h ∧ G.eqLoad (Function.update μ₀ h (μ₀ h + t)) r = G.eqLoad μ₀ r := by
  change r ∈ ({r ∈ G.R0 μ₀ h |
    G.eqLoad (Function.update μ₀ h (μ₀ h + t)) r = G.eqLoad μ₀ r} : Finset R) ↔ _
  exact Finset.mem_filter

/-- The subsets `R₀⁺`, `R₀⁻`, and `R₀⁼` partition `R₀(μ₀, h)`. -/
theorem R0Plus_union_R0Minus_union_R0Eq [Fintype R] [Fintype H] [DecidableEq H] [DecidableEq R]
    (G : CongestionGame R H) (μ₀ : H → ℝ) (h : H) (t : ℝ) :
    G.R0Plus μ₀ h t ∪ G.R0Minus μ₀ h t ∪ G.R0Eq μ₀ h t = G.R0 μ₀ h := by
  ext r
  simp only [Finset.mem_union, mem_R0Plus_iff, mem_R0Minus_iff, mem_R0Eq_iff]
  constructor
  · rintro ((⟨hr, _⟩ | ⟨hr, _⟩) | ⟨hr, _⟩) <;> exact hr
  · intro hr
    rcases lt_trichotomy (G.eqLoad μ₀ r)
        (G.eqLoad (Function.update μ₀ h (μ₀ h + t)) r) with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨hr, hlt⟩)
    · exact Or.inr ⟨hr, heq.symm⟩
    · exact Or.inl (Or.inr ⟨hr, hgt⟩)

/-- In a singleton congestion game with strictly increasing resource costs, increasing the demand
of commodity `h` by `t ≥ 0` yields `R₀⁻(μ₀, h, t) = ∅`. -/
theorem IsSingletonGame.R0Minus_eq_empty_of_strictMonoOn
    [Fintype R] [Fintype H] [DecidableEq H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame)
    (hstrict : ∀ r, StrictMonoOn (G.cost r) (Set.Ici 0))
    {μ₀ : H → ℝ} (hμ₀ : IsDemand μ₀) (h : H) {t : ℝ} (ht : 0 ≤ t) :
    G.R0Minus μ₀ h t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro r hr
  rw [mem_R0Minus_iff] at hr
  have hμ' : IsDemand (Function.update μ₀ h (μ₀ h + t)) :=
    hμ₀.update h (add_nonneg (hμ₀.nonneg h) ht)
  have hle : μ₀ ≤ Function.update μ₀ h (μ₀ h + t) := by
    intro h'
    by_cases hh : h' = h
    · subst hh
      simpa [Function.update_self] using ht
    · simp [Function.update_of_ne hh]
  have hmono := hG.eqLoad_mono_of_strictMonoOn hstrict hμ₀ hμ' hle r
  exact not_lt_of_ge hmono hr.2

/-! ### Tikhonov-Perturbed Congestion Game -/

/-- The Tikhonov-perturbed congestion game `G^ε = (R, c^ε, S)` with regularized resource cost
functions `c_r^ε(x) = c_r(x) + 2 ε x` for `ε ≥ 0`. -/
def perturbedGame (G : CongestionGame R H) (ε : ℝ) (hε : 0 ≤ ε) : CongestionGame R H where
  cost r x := G.cost r x + 2 * ε * x
  cost_continuousOn r :=
    (G.cost_continuousOn r).add ((continuousOn_const.mul continuousOn_const).mul continuousOn_id)
  cost_monotoneOn r := by
    intro x hx y hy hxy
    exact add_le_add (G.cost_monotoneOn r hx hy hxy)
      (mul_le_mul_of_nonneg_left hxy (by linarith))
  cost_nonneg r x hx :=
    add_nonneg (G.cost_nonneg r hx) (mul_nonneg (by linarith) hx)
  strategies := G.strategies
  strategies_nonempty := G.strategies_nonempty
  strategy_nonempty := G.strategy_nonempty

@[simp]
theorem perturbedGame_cost (G : CongestionGame R H) (ε : ℝ) (hε : 0 ≤ ε) (r : R) (x : ℝ) :
    (G.perturbedGame ε hε).cost r x = G.cost r x + 2 * ε * x := by rfl

@[simp]
theorem perturbedGame_strategies (G : CongestionGame R H) (ε : ℝ) (hε : 0 ≤ ε) :
    (G.perturbedGame ε hε).strategies = G.strategies := by rfl

@[simp]
theorem perturbedGame_isFeasibleFlow_iff (G : CongestionGame R H) (ε : ℝ) (hε : 0 ≤ ε)
    (μ : H → ℝ) (f : H → Finset R → ℝ) :
    (G.perturbedGame ε hε).IsFeasibleFlow μ f ↔ G.IsFeasibleFlow μ f := by
  simp only [isFeasibleFlow_def, perturbedGame_strategies]

@[simp]
theorem perturbedGame_flowLoad [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (ε : ℝ) (hε : 0 ≤ ε) (f : H → Finset R → ℝ) :
    (G.perturbedGame ε hε).flowLoad f = G.flowLoad f := by
  ext r
  simp only [flowLoad_def, perturbedGame_strategies]

@[simp]
theorem perturbedGame_isFeasibleLoad_iff [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (ε : ℝ) (hε : 0 ≤ ε) (μ : H → ℝ) (x : R → ℝ) :
    (G.perturbedGame ε hε).IsFeasibleLoad μ x ↔ G.IsFeasibleLoad μ x := by
  simp only [isFeasibleLoad_def, G.perturbedGame_isFeasibleFlow_iff, G.perturbedGame_flowLoad]

/-- If `G` is a singleton congestion game, then so is `G.perturbedGame ε hε`. -/
theorem perturbedGame_isSingletonGame {G : CongestionGame R H} {ε : ℝ} {hε : 0 ≤ ε}
    (hG : G.IsSingletonGame) :
    (G.perturbedGame ε hε).IsSingletonGame := by
  rw [isSingletonGame_def, perturbedGame_strategies]
  exact (G.isSingletonGame_def).mp hG

/-- For any `ε > 0`, every resource cost function of `G.perturbedGame ε hε.le` is strictly
increasing on `[0, ∞)`. -/
theorem perturbedGame_cost_strictMonoOn (G : CongestionGame R H) {ε : ℝ} (hε : 0 < ε) (r : R) :
    StrictMonoOn ((G.perturbedGame ε hε.le).cost r) (Set.Ici 0) := by
  intro x hx y hy hxy
  dsimp [perturbedGame]
  have h1 : G.cost r x ≤ G.cost r y := G.cost_monotoneOn r hx hy hxy.le
  have h2 : 2 * ε * x < 2 * ε * y := mul_lt_mul_of_pos_left hxy (by linarith)
  linarith

/-- For `x ≥ 0`, the individual resource potential of `G.perturbedGame ε hε` is
`C_r(x) + ε x²`. -/
theorem perturbedGame_resourcePotential (G : CongestionGame R H) {ε : ℝ} (hε : 0 ≤ ε)
    (r : R) {x : ℝ} (hx : 0 ≤ x) :
    (G.perturbedGame ε hε).resourcePotential r x = G.resourcePotential r x + ε * x ^ 2 := by
  rw [resourcePotential_def, resourcePotential_def]
  dsimp [perturbedGame]
  have hint₁ : IntervalIntegrable (G.cost r) MeasureTheory.volume 0 x :=
    G.cost_intervalIntegrable r le_rfl hx
  have hint₂ : IntervalIntegrable (fun z : ℝ ↦ 2 * ε * z) MeasureTheory.volume 0 x :=
    ((continuous_const.mul continuous_id).intervalIntegrable 0 x)
  rw [intervalIntegral.integral_add hint₁ hint₂]
  have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun t : ℝ ↦ ε * t ^ 2) (2 * ε * z) z := by
    intro z _
    have hd := (hasDerivAt_pow 2 z).const_mul ε
    convert hd using 1
    ring
  have hquad : (∫ z in (0 : ℝ)..x, 2 * ε * z) = ε * x ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint₂]
    ring
  rw [hquad]

/-- For any nonnegative load profile `x`, the Beckmann potential of `G.perturbedGame ε hε` is
`G.beckmannPotential x + ε ‖x‖²`. -/
theorem perturbedGame_beckmannPotential [Fintype R] (G : CongestionGame R H) {ε : ℝ} (hε : 0 ≤ ε)
    {x : R → ℝ} (hx : ∀ r, 0 ≤ x r) :
    (G.perturbedGame ε hε).beckmannPotential x = G.beckmannPotential x + ε * loadNormSq x := by
  rw [beckmannPotential_def, beckmannPotential_def, loadNormSq_def]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact G.perturbedGame_resourcePotential hε r (hx r)

/-! ### Convexity and Compactness of the Set of Equilibrium Loads -/

/-- Convex combinations of equilibrium load profiles for the same demand `μ` are equilibrium load
profiles, and resource costs are constant along the segment between any two equilibrium loads. -/
theorem IsEquilibriumLoad.convex_combination [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {μ : H → ℝ} {x₁ x₂ : R → ℝ}
    (hx₁ : G.IsEquilibriumLoad μ x₁) (hx₂ : G.IsEquilibriumLoad μ x₂)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    G.IsEquilibriumLoad μ (fun r ↦ (1 - t) * x₁ r + t * x₂ r) := by
  cases nonempty_fintype R
  let x : R → ℝ := fun r ↦ (1 - t) * x₁ r + t * x₂ r
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have hx_feas : G.IsFeasibleLoad μ x :=
    hx₁.isFeasibleLoad.convex_combination hx₂.isFeasibleLoad ht₀ ht₁
  have hcost_eq : ∀ r : R, G.cost r (x r) = G.cost r (x₁ r) := by
    intro r
    have h12 : G.cost r (x₁ r) = G.cost r (x₂ r) := G.cost_eq_of_isEquilibriumLoad hx₁ hx₂ r
    rcases le_total (x₁ r) (x₂ r) with hle | hle
    · have hlow : x₁ r ≤ x r := by
        dsimp [x]
        nlinarith
      have hhigh : x r ≤ x₂ r := by
        dsimp [x]
        nlinarith
      apply le_antisymm
      · rw [h12]
        exact G.cost_le_cost_of_le r (hx_feas.nonneg r) hhigh
      · exact G.cost_le_cost_of_le r (hx₁.nonneg r) hlow
    · have hlow : x₂ r ≤ x r := by
        dsimp [x]
        nlinarith
      have hhigh : x r ≤ x₁ r := by
        dsimp [x]
        nlinarith
      apply le_antisymm
      · exact G.cost_le_cost_of_le r (hx_feas.nonneg r) hhigh
      · rw [h12]
        exact G.cost_le_cost_of_le r (hx₂.nonneg r) hlow
  rw [G.isEquilibriumLoad_iff_variational]
  refine ⟨hx_feas, fun x' hx' ↦ ?_⟩
  have hv₁ := ((G.isEquilibriumLoad_iff_variational μ x₁).mp hx₁).2 x' hx'
  have hv₂ := ((G.isEquilibriumLoad_iff_variational μ x₂).mp hx₂).2 x' hx'
  have hsum : ∑ r : R, G.cost r (x r) * (x' r - x r) =
      (1 - t) * (∑ r : R, G.cost r (x₁ r) * (x' r - x₁ r)) +
        t * (∑ r : R, G.cost r (x₂ r) * (x' r - x₂ r)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h12 : G.cost r (x₁ r) = G.cost r (x₂ r) := G.cost_eq_of_isEquilibriumLoad hx₁ hx₂ r
    rw [hcost_eq r, ← h12]
    dsimp [x]
    ring
  rw [hsum]
  exact add_nonneg (mul_nonneg h1t hv₁) (mul_nonneg ht₀ hv₂)

/-- Globally continuous extension of the Beckmann potential obtained by composing each resource
potential with `max · 0`. -/
private noncomputable def beckmannPotentialExt [Fintype R]
    (G : CongestionGame R H) (x : R → ℝ) : ℝ :=
  ∑ r : R, G.resourcePotential r (max (x r) 0)

private theorem beckmannPotentialExt_eq_of_nonneg [Fintype R]
    (G : CongestionGame R H) {x : R → ℝ} (hx : ∀ r, 0 ≤ x r) :
    G.beckmannPotentialExt x = G.beckmannPotential x := by
  rw [beckmannPotentialExt, beckmannPotential_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [max_eq_left (hx r)]

private theorem continuous_beckmannPotentialExt [Fintype R] (G : CongestionGame R H) :
    Continuous G.beckmannPotentialExt := by
  unfold beckmannPotentialExt
  refine continuous_sum Finset.univ _ fun r _ ↦ ?_
  exact (G.resourcePotential_continuousOn r).comp_continuous
    ((continuous_apply r).max continuous_const) fun x ↦ le_max_right (x r) 0

/-- The set of feasible load profiles `{x | G.IsFeasibleLoad μ x}` is closed. -/
theorem isClosed_setOf_isFeasibleLoad [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) :
    IsClosed {x : R → ℝ | G.IsFeasibleLoad μ x} :=
  (G.isCompact_setOf_isFeasibleLoad μ).isClosed

/-- The set of equilibrium load profiles `{x | G.IsEquilibriumLoad μ x}` is closed. -/
theorem isClosed_setOf_isEquilibriumLoad [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) :
    IsClosed {x : R → ℝ | G.IsEquilibriumLoad μ x} := by
  cases nonempty_fintype R
  have heq : {x : R → ℝ | G.IsEquilibriumLoad μ x} =
      {x : R → ℝ | G.IsFeasibleLoad μ x} ∩
        ⋂ (x' : R → ℝ) (_ : G.IsFeasibleLoad μ x'),
          {x : R → ℝ | G.beckmannPotentialExt x ≤ G.beckmannPotential x'} := by
    ext x
    simp only [Set.mem_ofPred_eq, G.isEquilibriumLoad_iff_beckmannPotential_le, Set.mem_inter_iff,
      Set.mem_iInter]
    refine and_congr_right fun hx ↦ ?_
    rw [G.beckmannPotentialExt_eq_of_nonneg hx.nonneg]
  rw [heq]
  refine (G.isClosed_setOf_isFeasibleLoad μ).inter ?_
  exact isClosed_iInter fun x' ↦ isClosed_iInter fun _ ↦
    isClosed_le G.continuous_beckmannPotentialExt continuous_const

/-- The set of equilibrium load profiles `{x | G.IsEquilibriumLoad μ x}` is compact. -/
theorem isCompact_setOf_isEquilibriumLoad [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) :
    IsCompact {x : R → ℝ | G.IsEquilibriumLoad μ x} :=
  (G.isCompact_setOf_isFeasibleLoad μ).of_isClosed_subset
    (G.isClosed_setOf_isEquilibriumLoad μ) fun _ hx ↦ hx.isFeasibleLoad

/-! ### Minimal-Norm Equilibrium Load Selection -/

/-- For every nonnegative demand `μ`, there exists a unique equilibrium load profile minimizing
the squared Euclidean norm `loadNormSq`. -/
theorem exists_isEquilibriumLoad_min_loadNormSq [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) :
    ∃ x, G.IsEquilibriumLoad μ x ∧
      ∀ x', G.IsEquilibriumLoad μ x' → loadNormSq x ≤ loadNormSq x' := by
  have hcomp : IsCompact {x : R → ℝ | G.IsEquilibriumLoad μ x} :=
    G.isCompact_setOf_isEquilibriumLoad μ
  have hne : {x : R → ℝ | G.IsEquilibriumLoad μ x}.Nonempty :=
    G.exists_isEquilibriumLoad hμ
  obtain ⟨x, hx_mem, hx_min⟩ := hcomp.exists_isMinOn hne continuous_loadNormSq.continuousOn
  exact ⟨x, hx_mem, fun x' hx' ↦ hx_min hx'⟩

/-- Uniqueness of the minimal-norm equilibrium load profile: if `x₁` minimizes `loadNormSq` among
all equilibrium loads for `μ`, and `x₂` is an equilibrium load with
`loadNormSq x₂ ≤ loadNormSq x₁`, then `x₂ = x₁`. -/
theorem eq_of_isEquilibriumLoad_of_loadNormSq_le [Fintype R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {μ : H → ℝ} {x₁ x₂ : R → ℝ}
    (hx₁ : G.IsEquilibriumLoad μ x₁)
    (hmin₁ : ∀ y, G.IsEquilibriumLoad μ y → loadNormSq x₁ ≤ loadNormSq y)
    (hx₂ : G.IsEquilibriumLoad μ x₂) (hle : loadNormSq x₂ ≤ loadNormSq x₁) :
    x₂ = x₁ := by
  let m : R → ℝ := fun r ↦ (1 / 2 : ℝ) * x₁ r + (1 / 2 : ℝ) * x₂ r
  have hm : G.IsEquilibriumLoad μ m := by
    convert hx₁.convex_combination hx₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) using 2
    ring
  have hmin_m : loadNormSq x₁ ≤ loadNormSq m := hmin₁ m hm
  have hmid := loadNormSq_midpoint x₁ x₂
  have hdiff_nonneg : 0 ≤ loadNormSq (x₁ - x₂) := loadNormSq_nonneg (x₁ - x₂)
  have hdiff_zero : loadNormSq (x₁ - x₂) = 0 := by linarith
  exact (sub_eq_zero.mp (loadNormSq_eq_zero_iff.mp hdiff_zero)).symm

/-- The minimal-norm equilibrium load profile `x₀(μ)` of a congestion game `G` at demand `μ`,
defined as the unique equilibrium load minimizing the Euclidean norm `‖x‖²` (and defaulting to `0`
if no equilibrium load exists). -/
noncomputable def minNormEqLoad [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) : R → ℝ :=
  let _ : Fintype R := Fintype.ofFinite R
  if h : ∃ x, G.IsEquilibriumLoad μ x ∧
      ∀ x', G.IsEquilibriumLoad μ x' → loadNormSq x ≤ loadNormSq x'
  then Classical.choose h
  else 0

private theorem minNormEqLoad_spec [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) :
    G.IsEquilibriumLoad μ (G.minNormEqLoad μ) ∧
      ∀ x', G.IsEquilibriumLoad μ x' →
        loadNormSq (G.minNormEqLoad μ) ≤ loadNormSq x' := by
  have hinst : Fintype.ofFinite R = ‹Fintype R› := Subsingleton.elim _ _
  unfold minNormEqLoad
  rw [hinst]
  have hex : ∃ x, G.IsEquilibriumLoad μ x ∧
      ∀ x', G.IsEquilibriumLoad μ x' → loadNormSq x ≤ loadNormSq x' :=
    G.exists_isEquilibriumLoad_min_loadNormSq hμ
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- For any nonnegative demand `μ`, `G.minNormEqLoad μ` is an equilibrium load profile for `μ`. -/
theorem isEquilibriumLoad_minNormEqLoad [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) :
    G.IsEquilibriumLoad μ (G.minNormEqLoad μ) := by
  cases nonempty_fintype R
  exact (G.minNormEqLoad_spec hμ).1

/-- For any equilibrium load profile `x` at demand `μ`,
`loadNormSq (G.minNormEqLoad μ) ≤ loadNormSq x`. -/
theorem loadNormSq_minNormEqLoad_le [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {x : R → ℝ}
    (hx : G.IsEquilibriumLoad μ x) :
    loadNormSq (G.minNormEqLoad μ) ≤ loadNormSq x :=
  (G.minNormEqLoad_spec hx.isDemand).2 x hx

/-- If `x` is an equilibrium load profile for `μ` with
`loadNormSq x ≤ loadNormSq (G.minNormEqLoad μ)`, then `x = G.minNormEqLoad μ`. -/
theorem eq_minNormEqLoad_of_isEquilibriumLoad_of_loadNormSq_le
    [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {x : R → ℝ}
    (hx : G.IsEquilibriumLoad μ x)
    (hle : loadNormSq x ≤ loadNormSq (G.minNormEqLoad μ)) :
    x = G.minNormEqLoad μ :=
  G.eq_of_isEquilibriumLoad_of_loadNormSq_le
    (G.isEquilibriumLoad_minNormEqLoad hx.isDemand)
    (fun _ hy ↦ G.loadNormSq_minNormEqLoad_le hy) hx hle

/-! ### Tikhonov Regularization Convergence as `ε ↓ 0` and Theorem 6 -/

/-- For any nonnegative demand `μ` and `ε ≥ 0`, the equilibrium load of `G.perturbedGame ε hε` is
a feasible load for `G`. -/
theorem perturbedGame_eqLoad_isFeasibleLoad [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) {ε : ℝ} (hε : 0 ≤ ε) :
    G.IsFeasibleLoad μ ((G.perturbedGame ε hε).eqLoad μ) := by
  have hx := ((G.perturbedGame ε hε).isEquilibriumLoad_eqLoad hμ).isFeasibleLoad
  rwa [G.perturbedGame_isFeasibleLoad_iff ε hε] at hx

/-- For any nonnegative demand `μ` and `ε > 0`, the equilibrium load `x_ε` of the perturbed game
`G^ε` satisfies `loadNormSq x_ε ≤ loadNormSq (G.minNormEqLoad μ)` and
`G.beckmannPotential (G.minNormEqLoad μ) ≤ G.beckmannPotential x_ε ≤
  G.beckmannPotential (G.minNormEqLoad μ) + ε * loadNormSq (G.minNormEqLoad μ)`. -/
theorem perturbedGame_eqLoad_bounds [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) {ε : ℝ} (hε : 0 < ε) :
    loadNormSq ((G.perturbedGame ε hε.le).eqLoad μ) ≤ loadNormSq (G.minNormEqLoad μ) ∧
      G.beckmannPotential (G.minNormEqLoad μ) ≤
        G.beckmannPotential ((G.perturbedGame ε hε.le).eqLoad μ) ∧
      G.beckmannPotential ((G.perturbedGame ε hε.le).eqLoad μ) ≤
        G.beckmannPotential (G.minNormEqLoad μ) + ε * loadNormSq (G.minNormEqLoad μ) := by
  let x₀ := G.minNormEqLoad μ
  let xε := (G.perturbedGame ε hε.le).eqLoad μ
  have hx₀ : G.IsEquilibriumLoad μ x₀ := G.isEquilibriumLoad_minNormEqLoad hμ
  have hxε : (G.perturbedGame ε hε.le).IsEquilibriumLoad μ xε :=
    (G.perturbedGame ε hε.le).isEquilibriumLoad_eqLoad hμ
  have hx₀_feas_pert : (G.perturbedGame ε hε.le).IsFeasibleLoad μ x₀ := by
    rw [G.perturbedGame_isFeasibleLoad_iff]
    exact hx₀.isFeasibleLoad
  have hxε_feas : G.IsFeasibleLoad μ xε := G.perturbedGame_eqLoad_isFeasibleLoad hμ hε.le
  have hBeck_low : G.beckmannPotential x₀ ≤ G.beckmannPotential xε :=
    ((G.isEquilibriumLoad_iff_beckmannPotential_le μ x₀).mp hx₀).2 xε hxε_feas
  have hPert_le : (G.perturbedGame ε hε.le).beckmannPotential xε ≤
      (G.perturbedGame ε hε.le).beckmannPotential x₀ :=
    (((G.perturbedGame ε hε.le).isEquilibriumLoad_iff_beckmannPotential_le μ xε).mp hxε).2
      x₀ hx₀_feas_pert
  rw [G.perturbedGame_beckmannPotential hε.le hxε_feas.nonneg,
    G.perturbedGame_beckmannPotential hε.le hx₀.nonneg] at hPert_le
  have hmul_norm : ε * loadNormSq xε ≤ ε * loadNormSq x₀ := by linarith
  have hnorm_le : loadNormSq xε ≤ loadNormSq x₀ :=
    le_of_mul_le_mul_left hmul_norm hε
  have hnorm_nonneg : 0 ≤ ε * loadNormSq xε :=
    mul_nonneg hε.le (loadNormSq_nonneg xε)
  have hBeck_high : G.beckmannPotential xε ≤ G.beckmannPotential x₀ + ε * loadNormSq x₀ := by
    linarith
  exact ⟨hnorm_le, hBeck_low, hBeck_high⟩

/-- Tikhonov regularization convergence: as `ε ↓ 0`, the unique equilibrium load
`(G.perturbedGame (max ε 0) _).eqLoad μ` of the perturbed game converges to the minimal-norm
equilibrium load `G.minNormEqLoad μ` of the unperturbed game `G`. -/
theorem tendsto_perturbedGame_eqLoad_minNormEqLoad [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) :
    Filter.Tendsto
      (fun ε : ℝ ↦ (G.perturbedGame (max ε 0) (le_max_right ε 0)).eqLoad μ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (G.minNormEqLoad μ)) := by
  cases nonempty_fintype R
  let x₀ := G.minNormEqLoad μ
  let φ : ℝ → R → ℝ := fun ε ↦ (G.perturbedGame (max ε 0) (le_max_right ε 0)).eqLoad μ
  have hcomp : IsCompact {x : R → ℝ | G.IsFeasibleLoad μ x} :=
    G.isCompact_setOf_isFeasibleLoad μ
  have hmem : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      φ ε ∈ {x : R → ℝ | G.IsFeasibleLoad μ x} :=
    Filter.Eventually.of_forall fun ε ↦
      G.perturbedGame_eqLoad_isFeasibleLoad hμ (le_max_right ε 0)
  refine hcomp.tendsto_nhds_of_unique_mapClusterPt hmem ?_
  intro x hx_feas hclus
  have hnorm_closed : IsClosed {y : R → ℝ | loadNormSq y ≤ loadNormSq x₀} :=
    isClosed_le continuous_loadNormSq continuous_const
  have hnorm_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      φ ε ∈ {y : R → ℝ | loadNormSq y ≤ loadNormSq x₀} := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hmax : max ε 0 = ε := max_eq_left hε.le
    dsimp [φ]
    simp_rw [hmax]
    exact (G.perturbedGame_eqLoad_bounds hμ hε).1
  have hnorm_x : loadNormSq x ≤ loadNormSq x₀ :=
    hnorm_closed.mem_of_mapClusterPt hclus hnorm_ev
  have hBeck_le_add : ∀ δ : ℝ, 0 < δ →
      G.beckmannPotentialExt x ≤ G.beckmannPotential x₀ + δ := by
    intro δ hδ
    have hclosed_δ :
        IsClosed {y : R → ℝ | G.beckmannPotentialExt y ≤ G.beckmannPotential x₀ + δ} :=
      isClosed_le G.continuous_beckmannPotentialExt continuous_const
    let B : ℝ := loadNormSq x₀ + 1
    have hB_pos : 0 < B := add_pos_of_nonneg_of_pos (loadNormSq_nonneg x₀) zero_lt_one
    have hIoo : Set.Ioo (-(δ / B)) (δ / B) ∈ nhds (0 : ℝ) :=
      Ioo_mem_nhds (neg_lt_zero.mpr (div_pos hδ hB_pos)) (div_pos hδ hB_pos)
    have hev_δ : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        φ ε ∈ {y : R → ℝ | G.beckmannPotentialExt y ≤ G.beckmannPotential x₀ + δ} := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hIoo] with ε (hε : 0 < ε) hε_lt
      have hfeas_ε : G.IsFeasibleLoad μ (φ ε) :=
        G.perturbedGame_eqLoad_isFeasibleLoad hμ (le_max_right ε 0)
      rw [G.beckmannPotentialExt_eq_of_nonneg hfeas_ε.nonneg]
      have hmax : max ε 0 = ε := max_eq_left hε.le
      have hbound : G.beckmannPotential (φ ε) ≤
          G.beckmannPotential x₀ + ε * loadNormSq x₀ := by
        dsimp [φ]
        simp_rw [hmax]
        exact (G.perturbedGame_eqLoad_bounds hμ hε).2.2
      have hεB : ε * B < δ := (lt_div_iff₀ hB_pos).mp hε_lt.2
      have hε_norm : ε * loadNormSq x₀ ≤ ε * B := by
        dsimp [B]
        linarith
      linarith
    exact hclosed_δ.mem_of_mapClusterPt hclus hev_δ
  have hBeck_x : G.beckmannPotential x ≤ G.beckmannPotential x₀ := by
    rw [← G.beckmannPotentialExt_eq_of_nonneg hx_feas.nonneg]
    by_contra! hgt
    let δ := (G.beckmannPotentialExt x - G.beckmannPotential x₀) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hgt)
    have hle := hBeck_le_add δ hδ
    dsimp [δ] at hle
    linarith
  have hx₀ : G.IsEquilibriumLoad μ x₀ := G.isEquilibriumLoad_minNormEqLoad hμ
  have hx_eq : G.IsEquilibriumLoad μ x := by
    rw [G.isEquilibriumLoad_iff_beckmannPotential_le]
    refine ⟨hx_feas, fun x' hx' ↦ hBeck_x.trans ?_⟩
    exact ((G.isEquilibriumLoad_iff_beckmannPotential_le μ x₀).mp hx₀).2 x' hx'
  exact G.eq_minNormEqLoad_of_isEquilibriumLoad_of_loadNormSq_le hx_eq hnorm_x

/-- Subtype filter formulation of Tikhonov regularization convergence: as `ε : {ε : ℝ // 0 < ε}`
approaches `0`, `(G.perturbedGame ε.1 ε.2.le).eqLoad μ` converges to `G.minNormEqLoad μ`. -/
theorem tendsto_subtype_perturbedGame_eqLoad_minNormEqLoad [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) :
    Filter.Tendsto
      (fun ε : {ε : ℝ // 0 < ε} ↦ (G.perturbedGame ε.1 ε.2.le).eqLoad μ)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds (G.minNormEqLoad μ)) := by
  have hval : Filter.Tendsto (Subtype.val : {ε : ℝ // 0 < ε} → ℝ)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhdsWithin 0 (Set.Ioi 0)) := Filter.tendsto_comap
  have hcomp := (G.tendsto_perturbedGame_eqLoad_minNormEqLoad hμ).comp hval
  refine hcomp.congr fun ε ↦ ?_
  have hmax : max ε.1 0 = ε.1 := max_eq_left ε.2.le
  dsimp [Function.comp]
  congr 2

/-- In a singleton congestion game, the minimal-norm equilibrium load selection `G.minNormEqLoad`
is nondecreasing with respect to demand: if `μ₁ ≤ μ₂` are nonnegative demands, then
`G.minNormEqLoad μ₁ r ≤ G.minNormEqLoad μ₂ r` for every resource `r ∈ R`. -/
theorem IsSingletonGame.minNormEqLoad_mono [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame)
    {μ₁ μ₂ : H → ℝ} (hμ₁ : IsDemand μ₁) (hμ₂ : IsDemand μ₂) (hle : μ₁ ≤ μ₂) (r : R) :
    G.minNormEqLoad μ₁ r ≤ G.minNormEqLoad μ₂ r := by
  have ht₁ : Filter.Tendsto
      (fun ε : ℝ ↦ (G.perturbedGame (max ε 0) (le_max_right ε 0)).eqLoad μ₁ r)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (G.minNormEqLoad μ₁ r)) :=
    ((continuous_apply r).tendsto _).comp (G.tendsto_perturbedGame_eqLoad_minNormEqLoad hμ₁)
  have ht₂ : Filter.Tendsto
      (fun ε : ℝ ↦ (G.perturbedGame (max ε 0) (le_max_right ε 0)).eqLoad μ₂ r)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (G.minNormEqLoad μ₂ r)) :=
    ((continuous_apply r).tendsto _).comp (G.tendsto_perturbedGame_eqLoad_minNormEqLoad hμ₂)
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (G.perturbedGame (max ε 0) (le_max_right ε 0)).eqLoad μ₁ r ≤
        (G.perturbedGame (max ε 0) (le_max_right ε 0)).eqLoad μ₂ r := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hmax_pos : 0 < max ε 0 := lt_max_of_lt_left hε
    exact (G.perturbedGame_isSingletonGame hG).eqLoad_mono_of_strictMonoOn
      (G.perturbedGame_cost_strictMonoOn hmax_pos) hμ₁ hμ₂ hle r
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  exact le_of_tendsto_of_tendsto ht₁ ht₂ hev

/-- In a singleton congestion game, the minimal-norm equilibrium load selection `G.minNormEqLoad`
is a monotonic equilibrium selection (MES). -/
theorem IsSingletonGame.isMES_minNormEqLoad [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) :
    G.IsMES G.minNormEqLoad :=
  (G.isMES_def G.minNormEqLoad).mpr
    ⟨fun _ hμ ↦ G.isEquilibriumLoad_minNormEqLoad hμ,
     fun _ _ hμ₁ hμ₂ hle r ↦ hG.minNormEqLoad_mono hμ₁ hμ₂ hle r⟩

/-- Every singleton congestion game has a monotonic equilibrium selection (MES). -/
theorem IsSingletonGame.hasMES [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) :
    G.HasMES :=
  (G.hasMES_def).mpr ⟨G.minNormEqLoad, hG.isMES_minNormEqLoad⟩

/-- In a singleton congestion game, equilibrium commodity costs are nondecreasing with respect to
demand: if `μ₁ ≤ μ₂` are nonnegative demands, then `G.eqCost μ₁ h ≤ G.eqCost μ₂ h` for every
commodity `h ∈ H`. -/
theorem IsSingletonGame.eqCost_mono [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame)
    {μ₁ μ₂ : H → ℝ} (hμ₁ : IsDemand μ₁) (hμ₂ : IsDemand μ₂) (hle : μ₁ ≤ μ₂) (h : H) :
    G.eqCost μ₁ h ≤ G.eqCost μ₂ h := by
  have hx₁ : G.IsEquilibriumLoad μ₁ (G.minNormEqLoad μ₁) := G.isEquilibriumLoad_minNormEqLoad hμ₁
  have hx₂ : G.IsEquilibriumLoad μ₂ (G.minNormEqLoad μ₂) := G.isEquilibriumLoad_minNormEqLoad hμ₂
  obtain ⟨r, hr, hcost₂⟩ := hG.exists_mem_singletonResources_cost_eq_eqCost hx₂ h
  calc
    G.eqCost μ₁ h ≤ G.cost r (G.minNormEqLoad μ₁ r) :=
      hG.eqCost_le_cost_of_isEquilibriumLoad hx₁ hr
    _ ≤ G.cost r (G.minNormEqLoad μ₂ r) :=
      G.cost_le_cost_of_le r (hx₁.nonneg r) (hG.minNormEqLoad_mono hμ₁ hμ₂ hle r)
    _ = G.eqCost μ₂ h := hcost₂

end CongestionGame

export CongestionGame (
  loadStrategyCost_singleton strategyCost_singleton eqResourceCost_singleton
  eq_eqLoad_of_isEquilibriumLoad_of_strictMonoOn
  R0 R0_def mem_R0_iff
  R0Plus R0Minus R0Eq mem_R0Plus_iff mem_R0Minus_iff mem_R0Eq_iff
  R0Plus_union_R0Minus_union_R0Eq
  perturbedGame perturbedGame_cost perturbedGame_strategies
  perturbedGame_isFeasibleFlow_iff perturbedGame_flowLoad perturbedGame_isFeasibleLoad_iff
  perturbedGame_isSingletonGame perturbedGame_cost_strictMonoOn
  perturbedGame_resourcePotential perturbedGame_beckmannPotential
  isClosed_setOf_isFeasibleLoad isClosed_setOf_isEquilibriumLoad
  isCompact_setOf_isEquilibriumLoad
  exists_isEquilibriumLoad_min_loadNormSq eq_of_isEquilibriumLoad_of_loadNormSq_le
  minNormEqLoad isEquilibriumLoad_minNormEqLoad
  loadNormSq_minNormEqLoad_le eq_minNormEqLoad_of_isEquilibriumLoad_of_loadNormSq_le
  perturbedGame_eqLoad_isFeasibleLoad perturbedGame_eqLoad_bounds
  tendsto_perturbedGame_eqLoad_minNormEqLoad
  tendsto_subtype_perturbedGame_eqLoad_minNormEqLoad
)

attribute [nolint defsWithUnderscore] loadNormSq CongestionGame.R0 CongestionGame.R0Plus
  CongestionGame.R0Minus CongestionGame.R0Eq CongestionGame.perturbedGame
  CongestionGame.minNormEqLoad

end Papers.arxiv_2308_00434
