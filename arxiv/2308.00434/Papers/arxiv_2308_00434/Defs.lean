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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Constructions

/-!
# Nonatomic Congestion Games, Wardrop Equilibria, Monotonic Equilibrium Selection, Comonotonicity

This module formalizes the foundational definitions and preliminary results of
Roberto Cominetti, Valerio Dose, and Marco Scarsini,
*"Monotonicity of Equilibria in Nonatomic Congestion Games"* (`arXiv:2308.00434v2`),
covering Section 2 and Lemma 31 in Appendix A.

## Main declarations

- `Papers.arxiv_2308_00434.CongestionGame`, `Papers.arxiv_2308_00434.IsDemand`:
  nonatomic congestion game structures `G = (R, c, S)` and nonnegative demand profiles `μ : H → ℝ`.
- `Papers.arxiv_2308_00434.CongestionGame.IsFeasibleFlow`,
  `Papers.arxiv_2308_00434.CongestionGame.flowLoad`,
  `Papers.arxiv_2308_00434.CongestionGame.IsFeasibleLoad`,
  `Papers.arxiv_2308_00434.CongestionGame.loadStrategyCost`,
  `Papers.arxiv_2308_00434.CongestionGame.strategyCost`: feasible flows, induced resource loads,
  feasible load profiles, and strategy costs.
- `Papers.arxiv_2308_00434.CongestionGame.IsWardropEquilibriumWith`,
  `Papers.arxiv_2308_00434.CongestionGame.IsWardropEquilibrium`,
  `Papers.arxiv_2308_00434.CongestionGame.IsEquilibriumLoad`,
  `Papers.arxiv_2308_00434.CongestionGame.isWardropEquilibrium_iff_variational`,
  `Papers.arxiv_2308_00434.CongestionGame.isEquilibriumLoad_iff_variational`,
  `Papers.arxiv_2308_00434.CongestionGame.cost_eq_of_isEquilibriumLoad`: Wardrop equilibrium
  flows, equilibrium loads, variational inequality characterization, and uniqueness of equilibrium
  resource costs.
- `Papers.arxiv_2308_00434.CongestionGame.resourcePotential`,
  `Papers.arxiv_2308_00434.CongestionGame.beckmannPotential`,
  `Papers.arxiv_2308_00434.CongestionGame.isEquilibriumLoad_iff_beckmannPotential_le`,
  `Papers.arxiv_2308_00434.CongestionGame.exists_isWardropEquilibrium`,
  `Papers.arxiv_2308_00434.CongestionGame.exists_isEquilibriumLoad`: the Beckmann potential,
  its minimization characterization of equilibrium loads, and existence of equilibria.
- `Papers.arxiv_2308_00434.CongestionGame.eqLoad`,
  `Papers.arxiv_2308_00434.CongestionGame.eqResourceCost`,
  `Papers.arxiv_2308_00434.CongestionGame.eqCost`,
  `Papers.arxiv_2308_00434.CongestionGame.activeStrategies`,
  `Papers.arxiv_2308_00434.CongestionGame.activeResources`,
  `Papers.arxiv_2308_00434.CongestionGame.activeRegime`,
  `Papers.arxiv_2308_00434.CongestionGame.socialCost`: equilibrium resource and commodity costs,
  active strategies, active resources, active regimes, and social cost.
- `Papers.arxiv_2308_00434.CongestionGame.IsMES`,
  `Papers.arxiv_2308_00434.CongestionGame.HasMES`,
  `Papers.arxiv_2308_00434.CongestionGame.isMES_iff_coordwise`,
  `Papers.arxiv_2308_00434.CongestionGame.IsSingletonGame`,
  `Papers.arxiv_2308_00434.CongestionGame.singletonResources`: monotonic equilibrium selection
  (MES) and singleton congestion games.
- `Papers.arxiv_2308_00434.IsComonotonic`,
  `Papers.arxiv_2308_00434.isComonotonic_iff_exists_monotone_sum`: comonotonic families of real
  functions and their characterization via nondecreasing functions of the family sum.

## Source correspondence

- Section 2: `CongestionGame`, `IsDemand`, `IsFeasibleFlow`, `flowLoad`,
  `IsFeasibleLoad`, `loadStrategyCost`, `strategyCost`, `IsWardropEquilibriumWith`,
  `IsWardropEquilibrium`, `IsEquilibriumLoad`, `resourcePotential`, `beckmannPotential`,
  `isEquilibriumLoad_iff_beckmannPotential_le`, `exists_isWardropEquilibrium`,
  `exists_isEquilibriumLoad`, `eqLoad`, `eqResourceCost`, `eqCost`, `activeStrategies`,
  `activeResources`, `activeRegime`, `socialCost`.
- Definition 5: `IsMES`, `HasMES`, `isMES_iff_coordwise`.
- Eq. (2.7) & Lemma 31:
  `IsComonotonic`, `isComonotonic_iff_exists_monotone_sum`.
-/

public section

namespace Papers.arxiv_2308_00434

open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-! ### Nonatomic Congestion Game Structure -/

/-- A nonatomic congestion game structure `G = (R, c, S)` on a resource type `R` and commodity
type `H`, with continuous nondecreasing nonnegative resource cost functions on `[0, ∞)` and
nonempty finite strategy families of nonempty resource subsets for each commodity. -/
structure CongestionGame (R H : Type*) where
  /-- Cost function `c_r : ℝ → ℝ` of resource `r ∈ R`. -/
  cost : R → ℝ → ℝ
  /-- Each resource cost function is continuous on `[0, ∞)`. -/
  cost_continuousOn : ∀ r, ContinuousOn (cost r) (Set.Ici 0)
  /-- Each resource cost function is nondecreasing on `[0, ∞)`. -/
  cost_monotoneOn : ∀ r, MonotoneOn (cost r) (Set.Ici 0)
  /-- Each resource cost function is nonnegative on `[0, ∞)`. -/
  cost_nonneg : ∀ r ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ cost r x
  /-- Finite family of feasible strategies `S^h ⊆ 2^R \ {∅}` for each commodity `h ∈ H`. -/
  strategies : H → Finset (Finset R)
  /-- Every commodity has at least one feasible strategy. -/
  strategies_nonempty : ∀ h, (strategies h).Nonempty
  /-- Every feasible strategy is a nonempty subset of resources. -/
  strategy_nonempty : ∀ h, ∀ s ∈ strategies h, s.Nonempty

/-! ### Demands -/

/-- A demand vector `μ : H → ℝ` is nonnegative in every commodity component. -/
def IsDemand {H : Type*} (μ : H → ℝ) : Prop := ∀ h, 0 ≤ μ h

theorem isDemand_def {H : Type*} (μ : H → ℝ) : IsDemand μ ↔ ∀ h, 0 ≤ μ h := Iff.rfl

theorem IsDemand.nonneg {H : Type*} {μ : H → ℝ} (hμ : IsDemand μ) (h : H) : 0 ≤ μ h := hμ h

@[simp]
theorem isDemand_zero {H : Type*} : IsDemand (0 : H → ℝ) := fun _ ↦ le_rfl

theorem IsDemand.add {H : Type*} {μ₁ μ₂ : H → ℝ} (h₁ : IsDemand μ₁) (h₂ : IsDemand μ₂) :
    IsDemand (μ₁ + μ₂) := fun h ↦ add_nonneg (h₁ h) (h₂ h)

theorem IsDemand.smul {H : Type*} {μ : H → ℝ} {c : ℝ} (hc : 0 ≤ c) (hμ : IsDemand μ) :
    IsDemand (c • μ) := fun h ↦ mul_nonneg hc (hμ h)

theorem IsDemand.update {H : Type*} [DecidableEq H] {μ : H → ℝ} (hμ : IsDemand μ)
    (h : H) {v : ℝ} (hv : 0 ≤ v) : IsDemand (Function.update μ h v) := by
  intro h'
  by_cases hh : h' = h
  · subst hh
    simpa [Function.update_self] using hv
  · simpa [Function.update_of_ne hh] using hμ h'

namespace CongestionGame

variable {R H : Type*}

/-! ### Basic Monotonicity Properties of Resource Cost Functions -/

/-- Resource cost functions are nondecreasing on `[0, ∞)`. -/
theorem cost_le_cost_of_le (G : CongestionGame R H) (r : R) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : G.cost r x ≤ G.cost r y :=
  G.cost_monotoneOn r hx (hx.trans hxy) hxy

/-- Monotonicity of `c_r` implies `(c_r(x) - c_r(y)) (x - y) ≥ 0` for `x, y ≥ 0`. -/
theorem mul_sub_cost_nonneg (G : CongestionGame R H) (r : R) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ (G.cost r x - G.cost r y) * (x - y) := by
  rcases le_total y x with hyx | hxy
  · exact mul_nonneg (sub_nonneg.mpr (G.cost_le_cost_of_le r hy hyx)) (sub_nonneg.mpr hyx)
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (G.cost_le_cost_of_le r hx hxy)) (sub_nonpos.mpr hxy)

/-- If `(c_r(x) - c_r(y)) (x - y) ≤ 0` for `x, y ≥ 0`, then `c_r(x) = c_r(y)`. -/
theorem cost_eq_of_mul_sub_nonpos (G : CongestionGame R H) (r : R) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : (G.cost r x - G.cost r y) * (x - y) ≤ 0) :
    G.cost r x = G.cost r y := by
  have h0 : (G.cost r x - G.cost r y) * (x - y) = 0 :=
    le_antisymm h (G.mul_sub_cost_nonneg r hx hy)
  rcases mul_eq_zero.mp h0 with hcost | hxy
  · exact sub_eq_zero.mp hcost
  · rw [sub_eq_zero.mp hxy]

/-! ### Feasible Flows, Resource Loads, and Strategy Costs -/

/-- A flow profile `f : H → Finset R → ℝ` is feasible for demand `μ` if it is componentwise
nonnegative, vanishes outside `G.strategies h`, and sums to `μ h` on `G.strategies h` for each
commodity `h`. -/
def IsFeasibleFlow (G : CongestionGame R H) (μ : H → ℝ) (f : H → Finset R → ℝ) : Prop :=
  (∀ h s, 0 ≤ f h s) ∧
    (∀ h s, s ∉ G.strategies h → f h s = 0) ∧
    ∀ h, ∑ s ∈ G.strategies h, f h s = μ h

theorem isFeasibleFlow_def (G : CongestionGame R H) (μ : H → ℝ) (f : H → Finset R → ℝ) :
    G.IsFeasibleFlow μ f ↔
      (∀ h s, 0 ≤ f h s) ∧
        (∀ h s, s ∉ G.strategies h → f h s = 0) ∧
        ∀ h, ∑ s ∈ G.strategies h, f h s = μ h := by rfl

theorem IsFeasibleFlow.nonneg {G : CongestionGame R H} {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsFeasibleFlow μ f) (h : H) (s : Finset R) : 0 ≤ f h s := hf.1 h s

theorem IsFeasibleFlow.eq_zero_of_not_mem {G : CongestionGame R H} {μ : H → ℝ}
    {f : H → Finset R → ℝ} (hf : G.IsFeasibleFlow μ f) {h : H} {s : Finset R}
    (hs : s ∉ G.strategies h) : f h s = 0 := hf.2.1 h s hs

theorem IsFeasibleFlow.sum_eq {G : CongestionGame R H} {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsFeasibleFlow μ f) (h : H) : ∑ s ∈ G.strategies h, f h s = μ h := hf.2.2 h

theorem IsFeasibleFlow.isDemand {G : CongestionGame R H} {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsFeasibleFlow μ f) : IsDemand μ := by
  intro h
  rw [← hf.sum_eq h]
  exact Finset.sum_nonneg fun s _ ↦ hf.nonneg h s

theorem IsFeasibleFlow.le_demand {G : CongestionGame R H} {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsFeasibleFlow μ f) (h : H) (s : Finset R) : f h s ≤ μ h := by
  by_cases hs : s ∈ G.strategies h
  · rw [← hf.sum_eq h]
    exact Finset.single_le_sum (fun s' _ ↦ hf.nonneg h s') hs
  · rw [hf.eq_zero_of_not_mem hs]
    exact hf.isDemand h

/-- Every nonnegative demand vector admits at least one feasible flow, obtained by routing all
demand of each commodity on a single chosen strategy. -/
theorem exists_isFeasibleFlow (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) :
    ∃ f, G.IsFeasibleFlow μ f := by
  classical
  refine ⟨fun h s ↦ if s = (G.strategies_nonempty h).choose then μ h else 0, ?_, ?_, ?_⟩
  · intro h s
    dsimp only
    split_ifs
    · exact hμ h
    · exact le_rfl
  · intro h s hs
    have hne : s ≠ (G.strategies_nonempty h).choose := by
      rintro rfl
      exact hs (G.strategies_nonempty h).choose_spec
    simp [hne]
  · intro h
    simp [(G.strategies_nonempty h).choose_spec]

/-- Convex combinations of feasible flows for the same demand are feasible flows. -/
theorem IsFeasibleFlow.convex_combination {G : CongestionGame R H} {μ : H → ℝ}
    {f₁ f₂ : H → Finset R → ℝ} (hf₁ : G.IsFeasibleFlow μ f₁) (hf₂ : G.IsFeasibleFlow μ f₂)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    G.IsFeasibleFlow μ (fun h s ↦ (1 - t) * f₁ h s + t * f₂ h s) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  refine ⟨fun h s ↦ add_nonneg (mul_nonneg h1t (hf₁.nonneg h s))
    (mul_nonneg ht₀ (hf₂.nonneg h s)), ?_, ?_⟩
  · intro h s hs
    simp [hf₁.eq_zero_of_not_mem hs, hf₂.eq_zero_of_not_mem hs]
  · intro h
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hf₁.sum_eq h, hf₂.sum_eq h]
    ring

/-- The aggregate resource load `x_r = ∑_{h ∈ H} ∑_{s ∈ S^h} f_s^h 1_{r ∈ s}` induced by a flow
profile `f`. -/
def flowLoad [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (f : H → Finset R → ℝ) (r : R) : ℝ :=
  ∑ h : H, ∑ s ∈ G.strategies h, if r ∈ s then f h s else 0

theorem flowLoad_def [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (f : H → Finset R → ℝ) (r : R) :
    G.flowLoad f r = ∑ h : H, ∑ s ∈ G.strategies h, if r ∈ s then f h s else 0 := by rfl

theorem flowLoad_nonneg [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    {f : H → Finset R → ℝ} (hf : ∀ h s, 0 ≤ f h s) (r : R) : 0 ≤ G.flowLoad f r := by
  rw [G.flowLoad_def]
  refine Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun s _ ↦ ?_
  split_ifs
  · exact hf h s
  · exact le_rfl

theorem IsFeasibleFlow.flowLoad_nonneg [Fintype H] [DecidableEq R] {G : CongestionGame R H}
    {μ : H → ℝ} {f : H → Finset R → ℝ} (hf : G.IsFeasibleFlow μ f) (r : R) :
    0 ≤ G.flowLoad f r :=
  G.flowLoad_nonneg hf.nonneg r

/-- Double-sum exchange identity between resource loads and strategy sums:
`∑_{r ∈ R} x_r w_r = ∑_{h ∈ H} ∑_{s ∈ S^h} f_s^h (∑_{r ∈ s} w_r)`. -/
theorem sum_load_mul [Fintype R] [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (f : H → Finset R → ℝ) (w : R → ℝ) :
    ∑ r : R, G.flowLoad f r * w r =
      ∑ h : H, ∑ s ∈ G.strategies h, f h s * (∑ r ∈ s, w r) := by
  simp_rw [G.flowLoad_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun r _ ↦ rfl
  ext r
  simp

/-- A resource load vector `x : R → ℝ` is feasible for demand `μ` if it is induced by some
feasible flow `f`. -/
def IsFeasibleLoad [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (μ : H → ℝ) (x : R → ℝ) : Prop :=
  ∃ f, G.IsFeasibleFlow μ f ∧ G.flowLoad f = x

theorem isFeasibleLoad_def [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (μ : H → ℝ) (x : R → ℝ) :
    G.IsFeasibleLoad μ x ↔ ∃ f, G.IsFeasibleFlow μ f ∧ G.flowLoad f = x := by rfl

theorem IsFeasibleLoad.nonneg [Fintype H] [DecidableEq R] {G : CongestionGame R H}
    {μ : H → ℝ} {x : R → ℝ} (hx : G.IsFeasibleLoad μ x) (r : R) : 0 ≤ x r := by
  rcases hx with ⟨f, hf, rfl⟩
  exact hf.flowLoad_nonneg r

theorem IsFeasibleLoad.isDemand [Fintype H] [DecidableEq R] {G : CongestionGame R H}
    {μ : H → ℝ} {x : R → ℝ} (hx : G.IsFeasibleLoad μ x) : IsDemand μ := by
  rcases hx with ⟨f, hf, _⟩
  exact hf.isDemand

/-- Every nonnegative demand vector admits at least one feasible load profile. -/
theorem exists_isFeasibleLoad [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    {μ : H → ℝ} (hμ : IsDemand μ) : ∃ x, G.IsFeasibleLoad μ x := by
  rcases G.exists_isFeasibleFlow hμ with ⟨f, hf⟩
  exact ⟨G.flowLoad f, f, hf, rfl⟩

/-- Convex combinations of feasible load profiles for the same demand are feasible load profiles. -/
theorem IsFeasibleLoad.convex_combination [Fintype H] [DecidableEq R] {G : CongestionGame R H}
    {μ : H → ℝ} {x₁ x₂ : R → ℝ} (hx₁ : G.IsFeasibleLoad μ x₁) (hx₂ : G.IsFeasibleLoad μ x₂)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    G.IsFeasibleLoad μ (fun r ↦ (1 - t) * x₁ r + t * x₂ r) := by
  rcases hx₁ with ⟨f₁, hf₁, rfl⟩
  rcases hx₂ with ⟨f₂, hf₂, rfl⟩
  refine ⟨fun h s ↦ (1 - t) * f₁ h s + t * f₂ h s,
    hf₁.convex_combination hf₂ ht₀ ht₁, ?_⟩
  ext r
  unfold flowLoad
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> ring

/-- The cost `c_s(x) = ∑_{r ∈ s} c_r(x_r)` of a strategy `s` under a resource load profile `x`. -/
def loadStrategyCost (G : CongestionGame R H) (x : R → ℝ) (s : Finset R) : ℝ :=
  ∑ r ∈ s, G.cost r (x r)

theorem loadStrategyCost_def (G : CongestionGame R H) (x : R → ℝ) (s : Finset R) :
    G.loadStrategyCost x s = ∑ r ∈ s, G.cost r (x r) := by rfl

theorem loadStrategyCost_nonneg (G : CongestionGame R H) {x : R → ℝ}
    (hx : ∀ r, 0 ≤ x r) (s : Finset R) : 0 ≤ G.loadStrategyCost x s :=
  Finset.sum_nonneg fun r _ ↦ G.cost_nonneg r (hx r)

/-- The cost `c_s(f) = ∑_{r ∈ s} c_r(x_r)` of a strategy `s` under the resource loads induced by
a flow profile `f`. -/
def strategyCost [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (f : H → Finset R → ℝ) (s : Finset R) : ℝ :=
  G.loadStrategyCost (G.flowLoad f) s

theorem strategyCost_def [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (f : H → Finset R → ℝ) (s : Finset R) :
    G.strategyCost f s = ∑ r ∈ s, G.cost r (G.flowLoad f r) := by rfl

theorem strategyCost_nonneg [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    {f : H → Finset R → ℝ} (hf : ∀ h s, 0 ≤ f h s) (s : Finset R) :
    0 ≤ G.strategyCost f s :=
  G.loadStrategyCost_nonneg (G.flowLoad_nonneg hf) s

/-! ### Wardrop Equilibrium -/

/-- A flow profile `f` is a Wardrop equilibrium for demand `μ` with equilibrium cost vector
`lam : H → ℝ` if `f` is feasible, `lam ≥ 0`, every strategy `s ∈ S^h` carrying positive flow
has cost `c_s(f) = lam h`, and every strategy `s ∈ S^h` carrying zero flow has cost
`c_s(f) ≥ lam h`. -/
def IsWardropEquilibriumWith [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (μ : H → ℝ) (f : H → Finset R → ℝ) (lam : H → ℝ) : Prop :=
  G.IsFeasibleFlow μ f ∧
    (∀ h, 0 ≤ lam h) ∧
    (∀ h, ∀ s ∈ G.strategies h, 0 < f h s → G.strategyCost f s = lam h) ∧
    ∀ h, ∀ s ∈ G.strategies h, f h s = 0 → lam h ≤ G.strategyCost f s

theorem isWardropEquilibriumWith_def [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (μ : H → ℝ) (f : H → Finset R → ℝ) (lam : H → ℝ) :
    G.IsWardropEquilibriumWith μ f lam ↔
      G.IsFeasibleFlow μ f ∧
        (∀ h, 0 ≤ lam h) ∧
        (∀ h, ∀ s ∈ G.strategies h, 0 < f h s → G.strategyCost f s = lam h) ∧
        ∀ h, ∀ s ∈ G.strategies h, f h s = 0 → lam h ≤ G.strategyCost f s := by rfl

theorem IsWardropEquilibriumWith.isFeasibleFlow [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {μ : H → ℝ} {f : H → Finset R → ℝ} {lam : H → ℝ}
    (hf : G.IsWardropEquilibriumWith μ f lam) : G.IsFeasibleFlow μ f := hf.1

theorem IsWardropEquilibriumWith.lam_nonneg [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {μ : H → ℝ} {f : H → Finset R → ℝ} {lam : H → ℝ}
    (hf : G.IsWardropEquilibriumWith μ f lam) (h : H) : 0 ≤ lam h := hf.2.1 h

theorem IsWardropEquilibriumWith.strategyCost_eq [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {μ : H → ℝ} {f : H → Finset R → ℝ} {lam : H → ℝ}
    (hf : G.IsWardropEquilibriumWith μ f lam) {h : H} {s : Finset R}
    (hs : s ∈ G.strategies h) (hpos : 0 < f h s) : G.strategyCost f s = lam h :=
  hf.2.2.1 h s hs hpos

theorem IsWardropEquilibriumWith.lam_le_strategyCost [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {μ : H → ℝ} {f : H → Finset R → ℝ} {lam : H → ℝ}
    (hf : G.IsWardropEquilibriumWith μ f lam) {h : H} {s : Finset R}
    (hs : s ∈ G.strategies h) : lam h ≤ G.strategyCost f s := by
  rcases eq_or_lt_of_le (hf.isFeasibleFlow.nonneg h s) with hzero | hpos
  · exact hf.2.2.2 h s hs hzero.symm
  · exact (hf.strategyCost_eq hs hpos).symm.le

theorem IsWardropEquilibriumWith.sum_mul_strategyCost [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {μ : H → ℝ} {f : H → Finset R → ℝ} {lam : H → ℝ}
    (hf : G.IsWardropEquilibriumWith μ f lam) (h : H) :
    ∑ s ∈ G.strategies h, f h s * G.strategyCost f s = μ h * lam h := by
  calc
    ∑ s ∈ G.strategies h, f h s * G.strategyCost f s
      = ∑ s ∈ G.strategies h, f h s * lam h := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rcases eq_or_lt_of_le (hf.isFeasibleFlow.nonneg h s) with hzero | hpos
          · simp [← hzero]
          · rw [hf.strategyCost_eq hs hpos]
    _ = (∑ s ∈ G.strategies h, f h s) * lam h := by rw [← Finset.sum_mul]
    _ = μ h * lam h := by rw [hf.isFeasibleFlow.sum_eq h]

/-- A flow profile `f` is a Wardrop equilibrium for demand `μ` if `f` is feasible and every
strategy `s ∈ S^h` carrying positive flow has minimum cost among all feasible strategies in
`S^h`. -/
def IsWardropEquilibrium [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (μ : H → ℝ) (f : H → Finset R → ℝ) : Prop :=
  G.IsFeasibleFlow μ f ∧
    ∀ h, ∀ s ∈ G.strategies h, 0 < f h s →
      ∀ s' ∈ G.strategies h, G.strategyCost f s ≤ G.strategyCost f s'

theorem isWardropEquilibrium_def [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (μ : H → ℝ) (f : H → Finset R → ℝ) :
    G.IsWardropEquilibrium μ f ↔
      G.IsFeasibleFlow μ f ∧
        ∀ h, ∀ s ∈ G.strategies h, 0 < f h s →
          ∀ s' ∈ G.strategies h, G.strategyCost f s ≤ G.strategyCost f s' := by rfl

theorem IsWardropEquilibrium.isFeasibleFlow [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsWardropEquilibrium μ f) : G.IsFeasibleFlow μ f := hf.1

theorem IsWardropEquilibrium.strategyCost_le [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsWardropEquilibrium μ f) {h : H} {s : Finset R} (hs : s ∈ G.strategies h)
    (hpos : 0 < f h s) {s' : Finset R} (hs' : s' ∈ G.strategies h) :
    G.strategyCost f s ≤ G.strategyCost f s' :=
  hf.2 h s hs hpos s' hs'

theorem IsWardropEquilibriumWith.isWardropEquilibrium [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {μ : H → ℝ} {f : H → Finset R → ℝ} {lam : H → ℝ}
    (hf : G.IsWardropEquilibriumWith μ f lam) : G.IsWardropEquilibrium μ f := by
  refine ⟨hf.isFeasibleFlow, fun h s hs hpos s' hs' ↦ ?_⟩
  rw [hf.strategyCost_eq hs hpos]
  exact hf.lam_le_strategyCost hs'

/-- Any Wardrop equilibrium `f` satisfies the Wardrop equilibrium conditions with equilibrium cost
vector `lam h = min_{s ∈ S^h} c_s(f)`. -/
theorem IsWardropEquilibrium.isWardropEquilibriumWith_inf [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsWardropEquilibrium μ f) :
    G.IsWardropEquilibriumWith μ f
      (fun h ↦ (G.strategies h).inf' (G.strategies_nonempty h) (G.strategyCost f)) := by
  refine ⟨hf.isFeasibleFlow, ?_, ?_, ?_⟩
  · intro h
    rw [Finset.le_inf'_iff]
    intro s _
    exact G.strategyCost_nonneg hf.isFeasibleFlow.nonneg s
  · intro h s hs hpos
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro s' hs'
      exact hf.strategyCost_le hs hpos hs'
    · exact Finset.inf'_le (G.strategyCost f) hs
  · intro h s hs _
    exact Finset.inf'_le (G.strategyCost f) hs

/-- A flow profile `f` is a Wardrop equilibrium if and only if there exists a nonnegative cost
vector `lam : H → ℝ` satisfying `IsWardropEquilibriumWith`. -/
theorem isWardropEquilibrium_iff_exists_isWardropEquilibriumWith [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (f : H → Finset R → ℝ) :
    G.IsWardropEquilibrium μ f ↔ ∃ lam, G.IsWardropEquilibriumWith μ f lam :=
  ⟨fun hf ↦ ⟨_, hf.isWardropEquilibriumWith_inf⟩,
   fun ⟨_, hlam⟩ ↦ hlam.isWardropEquilibrium⟩

/-- For any commodity `h` with strictly positive demand `μ h > 0`, the equilibrium cost `lam h`
in `IsWardropEquilibriumWith` is uniquely determined as `min_{s ∈ S^h} c_s(f)`. -/
theorem IsWardropEquilibriumWith.lam_eq_inf_of_pos [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {μ : H → ℝ} {f : H → Finset R → ℝ} {lam : H → ℝ}
    (hf : G.IsWardropEquilibriumWith μ f lam) {h : H} (hμ : 0 < μ h) :
    lam h = (G.strategies h).inf' (G.strategies_nonempty h) (G.strategyCost f) := by
  have hsum : 0 < ∑ s ∈ G.strategies h, f h s := by
    rw [hf.isFeasibleFlow.sum_eq h]
    exact hμ
  obtain ⟨s, hs, hpos⟩ : ∃ s ∈ G.strategies h, 0 < f h s := by
    by_contra! hle
    have : ∑ s ∈ G.strategies h, f h s ≤ 0 :=
      Finset.sum_nonpos fun s hs ↦ hle s hs
    exact not_lt_of_ge this hsum
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro s' hs'
    exact hf.lam_le_strategyCost hs'
  · rw [← hf.strategyCost_eq hs hpos]
    exact Finset.inf'_le (G.strategyCost f) hs

/-- A resource load vector `x : R → ℝ` is an equilibrium load profile for demand `μ` if it is
induced by some Wardrop equilibrium flow `f`. -/
def IsEquilibriumLoad [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (μ : H → ℝ) (x : R → ℝ) : Prop :=
  ∃ f, G.IsWardropEquilibrium μ f ∧ G.flowLoad f = x

theorem isEquilibriumLoad_def [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (μ : H → ℝ) (x : R → ℝ) :
    G.IsEquilibriumLoad μ x ↔ ∃ f, G.IsWardropEquilibrium μ f ∧ G.flowLoad f = x := by rfl

theorem IsEquilibriumLoad.isFeasibleLoad [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {μ : H → ℝ} {x : R → ℝ}
    (hx : G.IsEquilibriumLoad μ x) : G.IsFeasibleLoad μ x := by
  rcases hx with ⟨f, hf, rfl⟩
  exact ⟨f, hf.isFeasibleFlow, rfl⟩

theorem IsEquilibriumLoad.nonneg [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {μ : H → ℝ} {x : R → ℝ}
    (hx : G.IsEquilibriumLoad μ x) (r : R) : 0 ≤ x r :=
  hx.isFeasibleLoad.nonneg r

theorem IsEquilibriumLoad.isDemand [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {μ : H → ℝ} {x : R → ℝ}
    (hx : G.IsEquilibriumLoad μ x) : IsDemand μ :=
  hx.isFeasibleLoad.isDemand

/-! ### Variational Inequality Characterization and Uniqueness of Equilibrium Resource Costs -/

/-- Variational inequality characterization of Wardrop equilibrium flows: a feasible flow `f`
is a Wardrop equilibrium if and only if `∑_{r ∈ R} c_r(x_r) (x'_r - x_r) ≥ 0` for every feasible
flow `f'` with load `x' = G.flowLoad f'`. -/
theorem isWardropEquilibrium_iff_variational [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (f : H → Finset R → ℝ) :
    G.IsWardropEquilibrium μ f ↔
      G.IsFeasibleFlow μ f ∧
        ∀ f', G.IsFeasibleFlow μ f' →
          0 ≤ ∑ r : R, G.cost r (G.flowLoad f r) * (G.flowLoad f' r - G.flowLoad f r) := by
  let m : H → ℝ := fun h ↦
    (G.strategies h).inf' (G.strategies_nonempty h) (G.strategyCost f)
  have hident : ∀ f' : H → Finset R → ℝ,
      ∑ r : R, G.cost r (G.flowLoad f r) * (G.flowLoad f' r - G.flowLoad f r) =
        (∑ h : H, ∑ s ∈ G.strategies h, f' h s * G.strategyCost f s) -
          (∑ h : H, ∑ s ∈ G.strategies h, f h s * G.strategyCost f s) := by
    intro f'
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm (G.cost _ _)]
    rw [G.sum_load_mul f', G.sum_load_mul f]
    rfl
  constructor
  · intro hf
    refine ⟨hf.isFeasibleFlow, fun f' hf' ↦ ?_⟩
    rw [hident f', sub_nonneg]
    have hwith := hf.isWardropEquilibriumWith_inf
    have hsum_f : ∑ h : H, ∑ s ∈ G.strategies h, f h s * G.strategyCost f s =
        ∑ h : H, μ h * m h :=
      Finset.sum_congr rfl fun h _ ↦ hwith.sum_mul_strategyCost h
    rw [hsum_f]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    calc
      μ h * m h = (∑ s ∈ G.strategies h, f' h s) * m h := by rw [hf'.sum_eq h]
      _ = ∑ s ∈ G.strategies h, f' h s * m h := by rw [Finset.sum_mul]
      _ ≤ ∑ s ∈ G.strategies h, f' h s * G.strategyCost f s := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (Finset.inf'_le (G.strategyCost f) hs) (hf'.nonneg h s)
  · rintro ⟨hf, hvar⟩
    refine ⟨hf, fun h s hs hpos s' hs' ↦ ?_⟩
    classical
    have hex : ∀ h' : H, ∃ s₀ ∈ G.strategies h', m h' = G.strategyCost f s₀ :=
      fun h' ↦ Finset.exists_mem_eq_inf' (G.strategies_nonempty h') (G.strategyCost f)
    choose s₀ hs₀_mem hs₀_eq using hex
    let f' : H → Finset R → ℝ := fun h' s'' ↦ if s'' = s₀ h' then μ h' else 0
    have hf' : G.IsFeasibleFlow μ f' := by
      refine ⟨?_, ?_, ?_⟩
      · intro h' s''
        dsimp [f']
        split_ifs
        · exact hf.isDemand h'
        · exact le_rfl
      · intro h' s'' hs''
        have hne : s'' ≠ s₀ h' := by
          rintro rfl
          exact hs'' (hs₀_mem h')
        simp [f', hne]
      · intro h'
        simp [f', hs₀_mem h']
    have hsum_f' : ∑ h' : H, ∑ s'' ∈ G.strategies h', f' h' s'' * G.strategyCost f s'' =
        ∑ h' : H, ∑ s'' ∈ G.strategies h', f h' s'' * m h' := by
      refine Finset.sum_congr rfl fun h' _ ↦ ?_
      simp [f', hs₀_mem h', ← hs₀_eq h', ← Finset.sum_mul, hf.sum_eq h']
    have hle : ∑ h' : H, ∑ s'' ∈ G.strategies h', f h' s'' * G.strategyCost f s'' ≤
        ∑ h' : H, ∑ s'' ∈ G.strategies h', f h' s'' * m h' := by
      have hv := hvar f' hf'
      rw [hident f', hsum_f', sub_nonneg] at hv
      exact hv
    have hterm_le : ∀ h' : H, ∀ s'' ∈ G.strategies h',
        f h' s'' * m h' ≤ f h' s'' * G.strategyCost f s'' :=
      fun h' s'' hs'' ↦ mul_le_mul_of_nonneg_left
        (Finset.inf'_le (G.strategyCost f) hs'') (hf.nonneg h' s'')
    have hsum_le : ∀ h' : H,
        ∑ s'' ∈ G.strategies h', f h' s'' * m h' ≤
          ∑ s'' ∈ G.strategies h', f h' s'' * G.strategyCost f s'' :=
      fun h' ↦ Finset.sum_le_sum (hterm_le h')
    have hsum_eq : ∑ h' : H, ∑ s'' ∈ G.strategies h', f h' s'' * m h' =
        ∑ h' : H, ∑ s'' ∈ G.strategies h', f h' s'' * G.strategyCost f s'' :=
      le_antisymm (Finset.sum_le_sum fun h' _ ↦ hsum_le h') hle
    have h_eq : ∑ s'' ∈ G.strategies h, f h s'' * m h =
        ∑ s'' ∈ G.strategies h, f h s'' * G.strategyCost f s'' :=
      (Finset.sum_eq_sum_iff_of_le fun h' _ ↦ hsum_le h').mp hsum_eq h (Finset.mem_univ h)
    have hs_eq : f h s * m h = f h s * G.strategyCost f s :=
      (Finset.sum_eq_sum_iff_of_le (hterm_le h)).mp h_eq s hs
    have hcost_eq : G.strategyCost f s = m h :=
      (mul_right_inj' hpos.ne').mp hs_eq.symm
    rw [hcost_eq]
    exact Finset.inf'_le (G.strategyCost f) hs'

/-- Whether a feasible flow is a Wardrop equilibrium depends only on its induced resource loads. -/
theorem isWardropEquilibrium_of_flowLoad_eq [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {μ : H → ℝ} {f₁ f₂ : H → Finset R → ℝ}
    (hf₁ : G.IsWardropEquilibrium μ f₁) (hf₂ : G.IsFeasibleFlow μ f₂)
    (hload : G.flowLoad f₁ = G.flowLoad f₂) :
    G.IsWardropEquilibrium μ f₂ := by
  cases nonempty_fintype R
  rw [G.isWardropEquilibrium_iff_variational] at hf₁ ⊢
  refine ⟨hf₂, fun f' hf' ↦ ?_⟩
  rw [← hload]
  exact hf₁.2 f' hf'

/-- Variational inequality characterization of equilibrium resource loads: a feasible load `x`
is an equilibrium load if and only if `∑_{r ∈ R} c_r(x_r) (x'_r - x_r) ≥ 0` for every feasible
load `x'`. -/
theorem isEquilibriumLoad_iff_variational [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (x : R → ℝ) :
    G.IsEquilibriumLoad μ x ↔
      G.IsFeasibleLoad μ x ∧
        ∀ x', G.IsFeasibleLoad μ x' → 0 ≤ ∑ r : R, G.cost r (x r) * (x' r - x r) := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [G.isWardropEquilibrium_iff_variational] at hf
    refine ⟨⟨f, hf.1, rfl⟩, ?_⟩
    rintro x' ⟨f', hf', rfl⟩
    exact hf.2 f' hf'
  · rintro ⟨⟨f, hf, rfl⟩, hvar⟩
    refine ⟨f, (G.isWardropEquilibrium_iff_variational μ f).mpr ⟨hf, fun f' hf' ↦ ?_⟩, rfl⟩
    exact hvar (G.flowLoad f') ⟨f', hf', rfl⟩

/-- For any two equilibrium load profiles `x₁, x₂` for the same demand `μ`,
`∑_{r ∈ R} (c_r(x_{1,r}) - c_r(x_{2,r})) (x_{1,r} - x_{2,r}) ≤ 0`. -/
theorem sum_sub_cost_mul_sub_nonpos_of_isEquilibriumLoad [Fintype R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {μ : H → ℝ} {x₁ x₂ : R → ℝ}
    (hx₁ : G.IsEquilibriumLoad μ x₁) (hx₂ : G.IsEquilibriumLoad μ x₂) :
    ∑ r : R, (G.cost r (x₁ r) - G.cost r (x₂ r)) * (x₁ r - x₂ r) ≤ 0 := by
  have hv₁ := ((G.isEquilibriumLoad_iff_variational μ x₁).mp hx₁).2 x₂ hx₂.isFeasibleLoad
  have hv₂ := ((G.isEquilibriumLoad_iff_variational μ x₂).mp hx₂).2 x₁ hx₁.isFeasibleLoad
  have hident : ∑ r : R, (G.cost r (x₁ r) - G.cost r (x₂ r)) * (x₁ r - x₂ r) =
      -((∑ r : R, G.cost r (x₁ r) * (x₂ r - x₁ r)) +
        (∑ r : R, G.cost r (x₂ r) * (x₁ r - x₂ r))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hident]
  linarith

/-- For any two equilibrium load profiles `x₁, x₂` for the same demand `μ`, every resource `r`
satisfies `(c_r(x_{1,r}) - c_r(x_{2,r})) (x_{1,r} - x_{2,r}) = 0`. -/
theorem mul_sub_cost_eq_zero_of_isEquilibriumLoad [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {μ : H → ℝ} {x₁ x₂ : R → ℝ}
    (hx₁ : G.IsEquilibriumLoad μ x₁) (hx₂ : G.IsEquilibriumLoad μ x₂) (r : R) :
    (G.cost r (x₁ r) - G.cost r (x₂ r)) * (x₁ r - x₂ r) = 0 := by
  cases nonempty_fintype R
  have hnonneg : ∀ r' ∈ (Finset.univ : Finset R),
      0 ≤ (G.cost r' (x₁ r') - G.cost r' (x₂ r')) * (x₁ r' - x₂ r') :=
    fun r' _ ↦ G.mul_sub_cost_nonneg r' (hx₁.nonneg r') (hx₂.nonneg r')
  have hsum : ∑ r' : R, (G.cost r' (x₁ r') - G.cost r' (x₂ r')) * (x₁ r' - x₂ r') = 0 :=
    le_antisymm (G.sum_sub_cost_mul_sub_nonpos_of_isEquilibriumLoad hx₁ hx₂)
      (Finset.sum_nonneg hnonneg)
  exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum r (Finset.mem_univ r)

/-- Uniqueness of equilibrium resource costs: any two equilibrium load profiles `x₁, x₂` for the
same demand `μ` induce identical resource costs `c_r(x_{1,r}) = c_r(x_{2,r})` on every resource
`r ∈ R`. -/
theorem cost_eq_of_isEquilibriumLoad [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {μ : H → ℝ} {x₁ x₂ : R → ℝ}
    (hx₁ : G.IsEquilibriumLoad μ x₁) (hx₂ : G.IsEquilibriumLoad μ x₂) (r : R) :
    G.cost r (x₁ r) = G.cost r (x₂ r) :=
  G.cost_eq_of_mul_sub_nonpos r (hx₁.nonneg r) (hx₂.nonneg r)
    (G.mul_sub_cost_eq_zero_of_isEquilibriumLoad hx₁ hx₂ r).le

/-! ### Beckmann Potential and Existence of Equilibria -/

/-- The individual resource potential `C_r(x) = ∫_0^x c_r(z) dz`. -/
noncomputable def resourcePotential (G : CongestionGame R H) (r : R) (x : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..x, G.cost r z

theorem resourcePotential_def (G : CongestionGame R H) (r : R) (x : ℝ) :
    G.resourcePotential r x = ∫ z in (0 : ℝ)..x, G.cost r z := by rfl

@[simp]
theorem resourcePotential_zero (G : CongestionGame R H) (r : R) :
    G.resourcePotential r 0 = 0 := by
  rw [G.resourcePotential_def]
  exact intervalIntegral.integral_same

/-- The total Beckmann potential `∑_{r ∈ R} C_r(x_r) = ∑_{r ∈ R} ∫_0^{x_r} c_r(z) dz`. -/
noncomputable def beckmannPotential [Fintype R] (G : CongestionGame R H) (x : R → ℝ) : ℝ :=
  ∑ r : R, G.resourcePotential r (x r)

theorem beckmannPotential_def [Fintype R] (G : CongestionGame R H) (x : R → ℝ) :
    G.beckmannPotential x = ∑ r : R, G.resourcePotential r (x r) := by rfl

/-- Each resource cost function `c_r` is interval integrable on `[a, b]` for all `a, b ≥ 0`. -/
theorem cost_intervalIntegrable (G : CongestionGame R H) (r : R) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (G.cost r) MeasureTheory.volume a b := by
  refine ((G.cost_continuousOn r).mono ?_).intervalIntegrable
  intro z hz
  rw [Set.mem_uIcc] at hz
  change 0 ≤ z
  rcases hz with ⟨h₁, _⟩ | ⟨h₁, _⟩
  · exact ha.trans h₁
  · exact hb.trans h₁

/-- Difference of resource potentials on `[0, ∞)` is the interval integral `∫_x^y c_r(z) dz`. -/
theorem resourcePotential_sub (G : CongestionGame R H) (r : R) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    G.resourcePotential r y - G.resourcePotential r x = ∫ z in x..y, G.cost r z := by
  unfold resourcePotential
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (G.cost_intervalIntegrable r le_rfl hx) (G.cost_intervalIntegrable r hx hy)
  linarith

private theorem resourcePotential_sub_bounds_of_le (G : CongestionGame R H) (r : R) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y - x) * G.cost r x ≤ G.resourcePotential r y - G.resourcePotential r x ∧
      G.resourcePotential r y - G.resourcePotential r x ≤ (y - x) * G.cost r y := by
  have hy : 0 ≤ y := hx.trans hxy
  rw [G.resourcePotential_sub r hx hy]
  have hint : IntervalIntegrable (G.cost r) MeasureTheory.volume x y :=
    G.cost_intervalIntegrable r hx hy
  have hconst_x : (∫ _ in x..y, G.cost r x) = (y - x) * G.cost r x := by simp [smul_eq_mul]
  have hconst_y : (∫ _ in x..y, G.cost r y) = (y - x) * G.cost r y := by simp [smul_eq_mul]
  constructor
  · rw [← hconst_x]
    exact intervalIntegral.integral_mono_on hxy intervalIntegrable_const hint
      fun z hz ↦ G.cost_monotoneOn r hx (hx.trans hz.1) hz.1
  · rw [← hconst_y]
    exact intervalIntegral.integral_mono_on hxy hint intervalIntegrable_const
      fun z hz ↦ G.cost_monotoneOn r (hx.trans hz.1) hy hz.2

/-- Convexity lower bound for `resourcePotential`:
`(y - x) c_r(x) ≤ C_r(y) - C_r(x)` for all `x, y ≥ 0`. -/
theorem mul_cost_le_resourcePotential_sub (G : CongestionGame R H) (r : R) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (y - x) * G.cost r x ≤ G.resourcePotential r y - G.resourcePotential r x := by
  rcases le_total x y with hxy | hyx
  · exact (G.resourcePotential_sub_bounds_of_le r hx hxy).1
  · linarith [(G.resourcePotential_sub_bounds_of_le r hy hyx).2]

/-- Convexity upper bound for `resourcePotential`:
`C_r(y) - C_r(x) ≤ (y - x) c_r(y)` for all `x, y ≥ 0`. -/
theorem resourcePotential_sub_le_mul_cost (G : CongestionGame R H) (r : R) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    G.resourcePotential r y - G.resourcePotential r x ≤ (y - x) * G.cost r y := by
  rcases le_total x y with hxy | hyx
  · exact (G.resourcePotential_sub_bounds_of_le r hx hxy).2
  · linarith [(G.resourcePotential_sub_bounds_of_le r hy hyx).1]

/-- The resource potential `C_r` has derivative `c_r(x)` within `[0, ∞)` at every `x ≥ 0`. -/
theorem hasDerivWithinAt_resourcePotential (G : CongestionGame R H) (r : R) {x : ℝ}
    (hx : 0 ≤ x) : HasDerivWithinAt (G.resourcePotential r) (G.cost r x) (Set.Ici 0) x := by
  rw [hasDerivWithinAt_iff_tendsto]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  rcases Metric.continuousWithinAt_iff.mp (G.cost_continuousOn r x hx) ε hε with ⟨δ, hδ, hball⟩
  refine Filter.eventually_inf_principal.mpr (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, ?_⟩)
  intro y hy hy_nonneg
  change 0 ≤ y at hy_nonneg
  have hcost_lt : |G.cost r y - G.cost r x| < ε := by
    simpa [Real.dist_eq] using hball hy_nonneg hy
  have hlow : 0 ≤ G.resourcePotential r y - G.resourcePotential r x - (y - x) * G.cost r x := by
    linarith [G.mul_cost_le_resourcePotential_sub r hx hy_nonneg]
  have hhigh : G.resourcePotential r y - G.resourcePotential r x - (y - x) * G.cost r x ≤
      (y - x) * (G.cost r y - G.cost r x) := by
    linarith [G.resourcePotential_sub_le_mul_cost r hx hy_nonneg]
  have habs_diff :
      |G.resourcePotential r y - G.resourcePotential r x - (y - x) * G.cost r x| ≤
        |y - x| * |G.cost r y - G.cost r x| := by
    rw [abs_of_nonneg hlow, ← abs_mul]
    exact hhigh.trans (le_abs_self _)
  simp only [dist_zero_right, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs]
  by_cases hyx : y = x
  · subst hyx
    simpa using hε
  · have hpos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
    calc
      |y - x|⁻¹ * |G.resourcePotential r y - G.resourcePotential r x - (y - x) * G.cost r x|
        ≤ |y - x|⁻¹ * (|y - x| * |G.cost r y - G.cost r x|) :=
          mul_le_mul_of_nonneg_left habs_diff (inv_nonneg.mpr hpos.le)
      _ = |G.cost r y - G.cost r x| := inv_mul_cancel_left₀ hpos.ne' _
      _ < ε := hcost_lt

/-- Each resource potential `C_r` is continuous on `[0, ∞)`. -/
theorem resourcePotential_continuousOn (G : CongestionGame R H) (r : R) :
    ContinuousOn (G.resourcePotential r) (Set.Ici 0) :=
  fun _ hx ↦ (G.hasDerivWithinAt_resourcePotential r hx).continuousWithinAt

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

private theorem continuousOn_sum {α ι : Type*} [TopologicalSpace α] {t : Set α} (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuousWithinAt_sum {α ι : Type*} [TopologicalSpace α] {t : Set α} {a : α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousWithinAt (f i) t a) :
    ContinuousWithinAt (fun x ↦ ∑ i ∈ s, f i x) t a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousWithinAt_const
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Beckmann's potential characterization of equilibrium loads: a load profile `x` is an
equilibrium load for demand `μ` if and only if `x` is feasible for `μ` and minimizes the
Beckmann potential `∑_{r ∈ R} C_r(x_r)` over all feasible loads `x'`. -/
theorem isEquilibriumLoad_iff_beckmannPotential_le [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (x : R → ℝ) :
    G.IsEquilibriumLoad μ x ↔
      G.IsFeasibleLoad μ x ∧
        ∀ x', G.IsFeasibleLoad μ x' → G.beckmannPotential x ≤ G.beckmannPotential x' := by
  rw [G.isEquilibriumLoad_iff_variational]
  constructor
  · rintro ⟨hx, hvar⟩
    refine ⟨hx, fun x' hx' ↦ ?_⟩
    have hv := hvar x' hx'
    have hle : ∑ r : R, G.cost r (x r) * (x' r - x r) ≤
        G.beckmannPotential x' - G.beckmannPotential x := by
      unfold beckmannPotential
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [mul_comm]
      exact G.mul_cost_le_resourcePotential_sub r (hx.nonneg r) (hx'.nonneg r)
    linarith
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, fun x' hx' ↦ ?_⟩
    let φ : ℝ → ℝ := fun t ↦ ∑ r : R, G.cost r ((1 - t) * x r + t * x' r) * (x' r - x r)
    have hφ_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ φ t := by
      rintro t ⟨ht₀, ht₁⟩
      let xt : R → ℝ := fun r ↦ (1 - t) * x r + t * x' r
      have hxt : G.IsFeasibleLoad μ xt := hx.convex_combination hx' ht₀.le ht₁.le
      have hle : 0 ≤ G.beckmannPotential xt - G.beckmannPotential x :=
        sub_nonneg.mpr (hmin xt hxt)
      have hup : G.beckmannPotential xt - G.beckmannPotential x ≤ t * φ t := by
        unfold beckmannPotential φ
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hbound := G.resourcePotential_sub_le_mul_cost r (hx.nonneg r) (hxt.nonneg r)
        have hdiff : xt r - x r = t * (x' r - x r) := by dsimp [xt]; ring
        rw [hdiff] at hbound
        linarith
      exact nonneg_of_mul_nonneg_right (hle.trans hup) ht₀
    have hφ_cont : ContinuousWithinAt φ (Set.Icc (0 : ℝ) 1) 0 := by
      unfold φ
      refine continuousWithinAt_sum Finset.univ _ fun r _ ↦ ?_
      refine ContinuousWithinAt.mul ?_ continuousWithinAt_const
      let g : ℝ → ℝ := fun t ↦ (1 - t) * x r + t * x' r
      have hlin : ContinuousWithinAt g (Set.Icc (0 : ℝ) 1) 0 := by dsimp [g]; fun_prop
      have hmaps : Set.MapsTo g (Set.Icc (0 : ℝ) 1) (Set.Ici 0) := by
        rintro t ⟨ht₀, ht₁⟩
        change 0 ≤ (1 - t) * x r + t * x' r
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) (hx.nonneg r))
          (mul_nonneg ht₀ (hx'.nonneg r))
      have hg0 : g 0 = x r := by dsimp [g]; ring
      have hcost_cont : ContinuousWithinAt (G.cost r) (Set.Ici 0) (g 0) := by
        rw [hg0]
        exact G.cost_continuousOn r (x r) (hx.nonneg r)
      exact ContinuousWithinAt.comp (g := G.cost r) (f := g) hcost_cont hlin hmaps
    have hφ0 : 0 ≤ φ 0 := by
      by_contra! hlt
      have hε : 0 < -φ 0 := neg_pos.mpr hlt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hφ_cont (-φ 0) hε
      let t : ℝ := min (1 / 2) (δ / 2)
      have ht₀ : 0 < t := lt_min (by norm_num) (half_pos hδ)
      have ht₁ : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have ht_dist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht₀]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ)
      have hclose : |φ t - φ 0| < -φ 0 := by
        simpa [Real.dist_eq] using hball ⟨ht₀.le, ht₁.le⟩ ht_dist
      have hpos := hφ_nonneg t ⟨ht₀, ht₁⟩
      linarith [(abs_lt.mp hclose).2]
    refine hφ0.trans_eq ?_
    dsimp [φ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring_nf

/-- The set of feasible flow profiles `{f | G.IsFeasibleFlow μ f}` is closed. -/
theorem isClosed_setOf_isFeasibleFlow (G : CongestionGame R H) (μ : H → ℝ) :
    IsClosed {f : H → Finset R → ℝ | G.IsFeasibleFlow μ f} := by
  have h1 : IsClosed {f : H → Finset R → ℝ | ∀ h s, 0 ≤ f h s} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun h ↦ isClosed_iInter fun s ↦
      isClosed_le continuous_const ((continuous_apply s).comp (continuous_apply h))
  have h2 : IsClosed {f : H → Finset R → ℝ | ∀ h s, s ∉ G.strategies h → f h s = 0} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun h ↦ isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((continuous_apply s).comp (continuous_apply h)) continuous_const
  have h3 : IsClosed {f : H → Finset R → ℝ | ∀ h, ∑ s ∈ G.strategies h, f h s = μ h} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun h ↦
      isClosed_eq (continuous_sum (G.strategies h) _ fun s _ ↦
        (continuous_apply s).comp (continuous_apply h)) continuous_const
  exact h1.inter (h2.inter h3)

/-- The set of feasible flow profiles `{f | G.IsFeasibleFlow μ f}` is compact. -/
theorem isCompact_setOf_isFeasibleFlow (G : CongestionGame R H) (μ : H → ℝ) :
    IsCompact {f : H → Finset R → ℝ | G.IsFeasibleFlow μ f} := by
  have hK : IsCompact (Set.pi Set.univ fun h : H ↦
      Set.pi Set.univ fun _ : Finset R ↦ Set.Icc (0 : ℝ) (μ h)) :=
    isCompact_univ_pi fun h ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hK.of_isClosed_subset (G.isClosed_setOf_isFeasibleFlow μ) ?_
  intro f hf h _ s _
  exact ⟨hf.nonneg h s, hf.le_demand h s⟩

/-- The induced load map `f ↦ G.flowLoad f` is continuous. -/
theorem continuous_flowLoad [Fintype H] [DecidableEq R] (G : CongestionGame R H) :
    Continuous G.flowLoad := by
  refine continuous_pi fun r ↦ ?_
  unfold flowLoad
  refine continuous_sum Finset.univ _ fun h _ ↦
    continuous_sum (G.strategies h) _ fun s _ ↦ ?_
  split_ifs
  · exact (continuous_apply s).comp (continuous_apply h)
  · exact continuous_const

/-- The set of feasible load profiles `{x | G.IsFeasibleLoad μ x}` is compact. -/
theorem isCompact_setOf_isFeasibleLoad [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) :
    IsCompact {x : R → ℝ | G.IsFeasibleLoad μ x} := by
  have heq : {x : R → ℝ | G.IsFeasibleLoad μ x} =
      G.flowLoad '' {f : H → Finset R → ℝ | G.IsFeasibleFlow μ f} := by
    ext x; simp [IsFeasibleLoad, Set.mem_image]
  rw [heq]
  exact (G.isCompact_setOf_isFeasibleFlow μ).image G.continuous_flowLoad

/-- The Beckmann potential is continuous on the set of nonnegative load vectors. -/
theorem beckmannPotential_continuousOn [Fintype R] (G : CongestionGame R H) :
    ContinuousOn G.beckmannPotential {x : R → ℝ | ∀ r, 0 ≤ x r} := by
  unfold beckmannPotential
  refine continuousOn_sum Finset.univ _ fun r _ ↦ ?_
  exact (G.resourcePotential_continuousOn r).comp (continuous_apply r).continuousOn
    fun x hx ↦ hx r

/-- Every nonnegative demand vector admits at least one equilibrium load profile. -/
theorem exists_isEquilibriumLoad [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) :
    ∃ x, G.IsEquilibriumLoad μ x := by
  cases nonempty_fintype R
  have hcomp : IsCompact {x : R → ℝ | G.IsFeasibleLoad μ x} := G.isCompact_setOf_isFeasibleLoad μ
  have hne : {x : R → ℝ | G.IsFeasibleLoad μ x}.Nonempty := G.exists_isFeasibleLoad hμ
  have hcont : ContinuousOn G.beckmannPotential {x : R → ℝ | G.IsFeasibleLoad μ x} :=
    G.beckmannPotential_continuousOn.mono fun x hx r ↦ hx.nonneg r
  obtain ⟨x, hx_mem, hx_min⟩ := hcomp.exists_isMinOn hne hcont
  exact ⟨x, (G.isEquilibriumLoad_iff_beckmannPotential_le μ x).mpr ⟨hx_mem, fun _ hx' ↦ hx_min hx'⟩⟩

/-- Every nonnegative demand vector admits at least one Wardrop equilibrium flow. -/
theorem exists_isWardropEquilibrium [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) :
    ∃ f, G.IsWardropEquilibrium μ f := by
  obtain ⟨_, f, hf, _⟩ := G.exists_isEquilibriumLoad hμ
  exact ⟨f, hf⟩

/-! ### Equilibrium Resource Costs, Equilibrium Commodity Costs, Active Regimes, and Social Cost -/

/-- A chosen equilibrium load profile for demand `μ` (defaulting to `0` if no equilibrium load
exists, i.e., when `μ` is not a nonnegative demand). -/
noncomputable def eqLoad [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) : R → ℝ :=
  if h : ∃ x, G.IsEquilibriumLoad μ x then Classical.choose h else 0

theorem eqLoad_def [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) :
    G.eqLoad μ = if h : ∃ x, G.IsEquilibriumLoad μ x then Classical.choose h else 0 := by rfl

/-- For any nonnegative demand `μ`, `G.eqLoad μ` is an equilibrium load profile for `μ`. -/
theorem isEquilibriumLoad_eqLoad [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) :
    G.IsEquilibriumLoad μ (G.eqLoad μ) := by
  have hex : ∃ x, G.IsEquilibriumLoad μ x := G.exists_isEquilibriumLoad hμ
  simp only [eqLoad, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

theorem eqLoad_nonneg [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (r : R) : 0 ≤ G.eqLoad μ r := by
  rw [G.eqLoad_def]
  split_ifs with hex
  · exact (Classical.choose_spec hex).nonneg r
  · exact le_rfl

/-- The uniquely defined equilibrium resource cost `γ̂_r(μ) = c_r(x̂_r)` of resource `r` at demand
`μ`. -/
noncomputable def eqResourceCost [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (r : R) : ℝ :=
  G.cost r (G.eqLoad μ r)

theorem eqResourceCost_def [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (r : R) :
    G.eqResourceCost μ r = G.cost r (G.eqLoad μ r) := by rfl

theorem eqResourceCost_nonneg [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (r : R) : 0 ≤ G.eqResourceCost μ r :=
  G.cost_nonneg r (G.eqLoad_nonneg μ r)

/-- For any equilibrium load profile `x` at demand `μ`, `G.eqResourceCost μ r = G.cost r (x r)`. -/
theorem eqResourceCost_eq_of_isEquilibriumLoad [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {x : R → ℝ}
    (hx : G.IsEquilibriumLoad μ x) (r : R) : G.eqResourceCost μ r = G.cost r (x r) :=
  G.cost_eq_of_isEquilibriumLoad (G.isEquilibriumLoad_eqLoad hx.isDemand) hx r

/-- For any Wardrop equilibrium flow `f` at demand `μ`,
`G.eqResourceCost μ r = G.cost r (G.flowLoad f r)`. -/
theorem eqResourceCost_eq_of_isWardropEquilibrium [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsWardropEquilibrium μ f) (r : R) :
    G.eqResourceCost μ r = G.cost r (G.flowLoad f r) :=
  G.eqResourceCost_eq_of_isEquilibriumLoad ⟨f, hf, rfl⟩ r

/-- Under any Wardrop equilibrium flow `f` for `(G, μ)`, the cost of any strategy `s` equals
`∑_{r ∈ s} G.eqResourceCost μ r`. -/
theorem sum_eqResourceCost_eq_strategyCost [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsWardropEquilibrium μ f) (s : Finset R) :
    (∑ r ∈ s, G.eqResourceCost μ r) = G.strategyCost f s :=
  Finset.sum_congr rfl fun r _ ↦ G.eqResourceCost_eq_of_isWardropEquilibrium hf r

/-- The equilibrium cost `λ^h(μ) = min_{s ∈ S^h} ∑_{r ∈ s} γ̂_r(μ)` of commodity `h` at demand
`μ`. -/
noncomputable def eqCost [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (h : H) : ℝ :=
  (G.strategies h).inf' (G.strategies_nonempty h) (fun s ↦ ∑ r ∈ s, G.eqResourceCost μ r)

theorem eqCost_def [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (h : H) :
    G.eqCost μ h =
      (G.strategies h).inf' (G.strategies_nonempty h)
        (fun s ↦ ∑ r ∈ s, G.eqResourceCost μ r) := by rfl

theorem eqCost_nonneg [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (h : H) : 0 ≤ G.eqCost μ h := by
  unfold eqCost
  rw [Finset.le_inf'_iff]
  intro s _
  exact Finset.sum_nonneg fun r _ ↦ G.eqResourceCost_nonneg μ r

theorem eqCost_le_sum_eqResourceCost [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) {h : H} {s : Finset R} (hs : s ∈ G.strategies h) :
    G.eqCost μ h ≤ ∑ r ∈ s, G.eqResourceCost μ r := by
  rw [G.eqCost_def]
  exact Finset.inf'_le _ hs

theorem exists_mem_strategies_sum_eqResourceCost_eq_eqCost [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (h : H) :
    ∃ s ∈ G.strategies h, (∑ r ∈ s, G.eqResourceCost μ r) = G.eqCost μ h := by
  obtain ⟨s, hs, heq⟩ :=
    Finset.exists_mem_eq_inf' (G.strategies_nonempty h) (fun s ↦ ∑ r ∈ s, G.eqResourceCost μ r)
  exact ⟨s, hs, heq.symm⟩

/-- Under any Wardrop equilibrium flow `f` for `(G, μ)`, `G.eqCost μ h` coincides with
`min_{s ∈ S^h} c_s(f)`. -/
theorem eqCost_eq_inf_strategyCost [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsWardropEquilibrium μ f) (h : H) :
    G.eqCost μ h = (G.strategies h).inf' (G.strategies_nonempty h) (G.strategyCost f) := by
  unfold eqCost
  exact Finset.inf'_congr (G.strategies_nonempty h) rfl fun s _ ↦
    G.sum_eqResourceCost_eq_strategyCost hf s

/-- Under any Wardrop equilibrium flow `f` for `(G, μ)`, `G.eqCost μ h ≤ G.strategyCost f s` for
every `s ∈ G.strategies h`. -/
theorem eqCost_le_strategyCost [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsWardropEquilibrium μ f) {h : H} {s : Finset R} (hs : s ∈ G.strategies h) :
    G.eqCost μ h ≤ G.strategyCost f s := by
  rw [G.eqCost_eq_inf_strategyCost hf h]
  exact Finset.inf'_le (G.strategyCost f) hs

/-- Under any Wardrop equilibrium flow `f` for `(G, μ)`, every strategy `s ∈ G.strategies h`
carrying positive flow `f h s > 0` has cost `G.strategyCost f s = G.eqCost μ h`. -/
theorem strategyCost_eq_eqCost_of_pos [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsWardropEquilibrium μ f) {h : H} {s : Finset R}
    (hs : s ∈ G.strategies h) (hpos : 0 < f h s) : G.strategyCost f s = G.eqCost μ h := by
  rw [G.eqCost_eq_inf_strategyCost hf h]
  exact hf.isWardropEquilibriumWith_inf.strategyCost_eq hs hpos

/-- Every Wardrop equilibrium flow `f` for `(G, μ)` satisfies `IsWardropEquilibriumWith` with the
canonical equilibrium cost vector `G.eqCost μ`. -/
theorem isWardropEquilibriumWith_eqCost [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsWardropEquilibrium μ f) : G.IsWardropEquilibriumWith μ f (G.eqCost μ) := by
  have heq : G.eqCost μ =
      fun h ↦ (G.strategies h).inf' (G.strategies_nonempty h) (G.strategyCost f) := by
    ext h; exact G.eqCost_eq_inf_strategyCost hf h
  rw [heq]
  exact hf.isWardropEquilibriumWith_inf

/-- The set of active strategies `{s ∈ S^h | ∑_{r ∈ s} γ̂_r(μ) = λ^h(μ)}` for commodity `h` at
demand `μ`. -/
noncomputable def activeStrategies [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (h : H) : Finset (Finset R) :=
  {s ∈ G.strategies h | (∑ r ∈ s, G.eqResourceCost μ r) = G.eqCost μ h}

theorem activeStrategies_def [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (h : H) :
    G.activeStrategies μ h =
      {s ∈ G.strategies h | (∑ r ∈ s, G.eqResourceCost μ r) = G.eqCost μ h} := by rfl

@[simp]
theorem mem_activeStrategies_iff [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (h : H) (s : Finset R) :
    s ∈ G.activeStrategies μ h ↔
      s ∈ G.strategies h ∧ (∑ r ∈ s, G.eqResourceCost μ r) = G.eqCost μ h := by
  rw [G.activeStrategies_def]
  exact Finset.mem_filter

theorem activeStrategies_subset_strategies [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (h : H) :
    G.activeStrategies μ h ⊆ G.strategies h := by
  rw [G.activeStrategies_def]
  exact Finset.filter_subset _ _

theorem activeStrategies_nonempty [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (h : H) : (G.activeStrategies μ h).Nonempty := by
  obtain ⟨s, hs, heq⟩ := G.exists_mem_strategies_sum_eqResourceCost_eq_eqCost μ h
  exact ⟨s, (G.mem_activeStrategies_iff μ h s).mpr ⟨hs, heq⟩⟩

theorem mem_activeStrategies_of_pos [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsWardropEquilibrium μ f) {h : H} {s : Finset R}
    (hs : s ∈ G.strategies h) (hpos : 0 < f h s) : s ∈ G.activeStrategies μ h := by
  rw [G.mem_activeStrategies_iff, G.sum_eqResourceCost_eq_strategyCost hf s]
  exact ⟨hs, G.strategyCost_eq_eqCost_of_pos hf hs hpos⟩

/-- The set of active resources `R̂^h(μ) = ⋃_{s ∈ activeStrategies μ h} s` for commodity `h` at
demand `μ`. -/
noncomputable def activeResources [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (h : H) : Finset R :=
  (G.activeStrategies μ h).biUnion id

theorem activeResources_def [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (h : H) :
    G.activeResources μ h = (G.activeStrategies μ h).biUnion id := by rfl

@[simp]
theorem mem_activeResources_iff [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (h : H) (r : R) :
    r ∈ G.activeResources μ h ↔ ∃ s ∈ G.activeStrategies μ h, r ∈ s := by
  simp [G.activeResources_def]

/-- The active regime `R̂(μ) = (R̂^h(μ))_{h ∈ H}` at demand `μ`. -/
noncomputable def activeRegime [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) : H → Finset R := G.activeResources μ

theorem activeRegime_def [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) : G.activeRegime μ = G.activeResources μ := by rfl

@[simp]
theorem activeRegime_apply [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (h : H) :
    G.activeRegime μ h = G.activeResources μ h := by rfl

/-- The social cost `SC(μ) = ∑_{h ∈ H} μ^h λ^h(μ)` at demand `μ`. -/
noncomputable def socialCost [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) : ℝ := ∑ h : H, μ h * G.eqCost μ h

theorem socialCost_def [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) : G.socialCost μ = ∑ h : H, μ h * G.eqCost μ h := by rfl

theorem socialCost_nonneg [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) : 0 ≤ G.socialCost μ :=
  Finset.sum_nonneg fun h _ ↦ mul_nonneg (hμ h) (G.eqCost_nonneg μ h)

/-- For any equilibrium load profile `x` at demand `μ`, the social cost equals the total resource
expenditure `∑_{r ∈ R} x_r c_r(x_r)`. -/
theorem socialCost_eq_sum_load_mul_cost [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {x : R → ℝ}
    (hx : G.IsEquilibriumLoad μ x) : G.socialCost μ = ∑ r : R, x r * G.cost r (x r) := by
  rcases hx with ⟨f, hf, rfl⟩
  have hwith := G.isWardropEquilibriumWith_eqCost hf
  unfold socialCost
  calc
    ∑ h : H, μ h * G.eqCost μ h
      = ∑ h : H, ∑ s ∈ G.strategies h, f h s * G.strategyCost f s :=
          Finset.sum_congr rfl fun h _ ↦ (hwith.sum_mul_strategyCost h).symm
    _ = ∑ r : R, G.flowLoad f r * G.cost r (G.flowLoad f r) :=
          (G.sum_load_mul f (fun r ↦ G.cost r (G.flowLoad f r))).symm

/-! ### Monotonic Equilibrium Selection (MES) -/

/-- A map `x : (H → ℝ) → R → ℝ` is a monotonic equilibrium selection (MES) for `G` if `x μ` is an
equilibrium load profile for every nonnegative demand `μ`, and `μ₁ ≤ μ₂` implies
`x μ₁ r ≤ x μ₂ r` for every resource `r ∈ R`. -/
def IsMES [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (x : (H → ℝ) → R → ℝ) : Prop :=
  (∀ μ, IsDemand μ → G.IsEquilibriumLoad μ (x μ)) ∧
    ∀ ⦃μ₁ μ₂⦄, IsDemand μ₁ → IsDemand μ₂ → μ₁ ≤ μ₂ → ∀ r, x μ₁ r ≤ x μ₂ r

theorem isMES_def [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (x : (H → ℝ) → R → ℝ) :
    G.IsMES x ↔
      (∀ μ, IsDemand μ → G.IsEquilibriumLoad μ (x μ)) ∧
        ∀ ⦃μ₁ μ₂⦄, IsDemand μ₁ → IsDemand μ₂ → μ₁ ≤ μ₂ → ∀ r, x μ₁ r ≤ x μ₂ r := by rfl

theorem IsMES.isEquilibriumLoad [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {x : (H → ℝ) → R → ℝ} (hx : G.IsMES x)
    {μ : H → ℝ} (hμ : IsDemand μ) : G.IsEquilibriumLoad μ (x μ) := hx.1 μ hμ

theorem IsMES.monotone [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {x : (H → ℝ) → R → ℝ} (hx : G.IsMES x)
    {μ₁ μ₂ : H → ℝ} (hμ₁ : IsDemand μ₁) (hμ₂ : IsDemand μ₂) (hle : μ₁ ≤ μ₂) (r : R) :
    x μ₁ r ≤ x μ₂ r := hx.2 hμ₁ hμ₂ hle r

/-- A congestion game structure `G` has a monotonic equilibrium selection (MES) if there exists a
selection `x : (H → ℝ) → R → ℝ` satisfying `G.IsMES x`. -/
def HasMES [Fintype H] [DecidableEq R] (G : CongestionGame R H) : Prop := ∃ x, G.IsMES x

theorem hasMES_def [Fintype H] [DecidableEq R] (G : CongestionGame R H) :
    G.HasMES ↔ ∃ x, G.IsMES x := by rfl

/-- Order-monotonicity in `IsMES` is equivalent to coordinatewise monotonicity with respect to
increases in each single commodity's demand. -/
theorem isMES_iff_coordwise [Fintype H] [DecidableEq H] [DecidableEq R]
    (G : CongestionGame R H) (x : (H → ℝ) → R → ℝ) :
    G.IsMES x ↔
      (∀ μ, IsDemand μ → G.IsEquilibriumLoad μ (x μ)) ∧
        ∀ μ, IsDemand μ → ∀ h : H, ∀ t : ℝ, 0 ≤ t →
          ∀ r : R, x μ r ≤ x (Function.update μ h (μ h + t)) r := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hmono μ hμ h t ht r
    have hμ' : IsDemand (Function.update μ h (μ h + t)) :=
      hμ.update h (add_nonneg (hμ h) ht)
    have hle : μ ≤ Function.update μ h (μ h + t) := by
      intro h'
      by_cases hh : h' = h
      · subst hh
        simpa [Function.update_self] using ht
      · simp [Function.update_of_ne hh]
    exact hmono hμ hμ' hle r
  · intro hcoord μ₁ μ₂ hμ₁ hμ₂ hle r
    let interp : Finset H → H → ℝ := fun s h ↦ if h ∈ s then μ₂ h else μ₁ h
    have hinterp_demand : ∀ s : Finset H, IsDemand (interp s) := by
      intro s h
      dsimp [interp]
      split_ifs
      · exact hμ₂ h
      · exact hμ₁ h
    have hstep : ∀ s : Finset H, x μ₁ r ≤ x (interp s) r := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h0 : interp ∅ = μ₁ := by ext h; simp [interp]
        rw [h0]
      | @insert h s hnotmem ih =>
        have hupd : interp (insert h s) =
            Function.update (interp s) h (interp s h + (μ₂ h - μ₁ h)) := by
          ext h'
          by_cases hh : h' = h
          · subst hh
            simp [interp, hnotmem]
          · simp [interp, hh]
        rw [hupd]
        exact ih.trans (hcoord (interp s) (hinterp_demand s) h (μ₂ h - μ₁ h)
          (sub_nonneg.mpr (hle h)) r)
    have huniv : interp Finset.univ = μ₂ := by ext h; simp [interp]
    simpa [huniv] using hstep Finset.univ

/-! ### Singleton Congestion Games -/

/-- A congestion game structure `G` is a singleton congestion game if every feasible strategy
`s ∈ S^h` of every commodity `h ∈ H` consists of a single resource (`s.card = 1`). -/
def IsSingletonGame (G : CongestionGame R H) : Prop :=
  ∀ h, ∀ s ∈ G.strategies h, s.card = 1

theorem isSingletonGame_def (G : CongestionGame R H) :
    G.IsSingletonGame ↔ ∀ h, ∀ s ∈ G.strategies h, s.card = 1 := by rfl

/-- In a singleton congestion game, `G.singletonResources h = ⋃_{s ∈ S^h} s` is the set of
resources `R^h ⊆ R` available as singleton strategies to commodity `h`. -/
def singletonResources [DecidableEq R] (G : CongestionGame R H) (h : H) : Finset R :=
  (G.strategies h).biUnion id

theorem singletonResources_def [DecidableEq R] (G : CongestionGame R H) (h : H) :
    G.singletonResources h = (G.strategies h).biUnion id := by rfl

/-- In a singleton congestion game, the strategies of commodity `h` are precisely the singletons
`{r}` for `r ∈ G.singletonResources h`. -/
theorem IsSingletonGame.mem_strategies_iff [DecidableEq R] {G : CongestionGame R H}
    (hG : G.IsSingletonGame) (h : H) (s : Finset R) :
    s ∈ G.strategies h ↔ ∃ r ∈ G.singletonResources h, s = {r} := by
  constructor
  · intro hs
    obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp (hG h s hs)
    refine ⟨r, ?_, rfl⟩
    rw [singletonResources, Finset.mem_biUnion]
    exact ⟨{r}, hs, Finset.mem_singleton_self r⟩
  · rintro ⟨r, hr, rfl⟩
    rw [singletonResources, Finset.mem_biUnion] at hr
    obtain ⟨s', hs', hrs'⟩ := hr
    obtain ⟨r', rfl⟩ := Finset.card_eq_one.mp (hG h s' hs')
    have hrr' : r = r' := Finset.mem_singleton.mp hrs'
    subst hrr'
    exact hs'

/-- In a singleton congestion game, `{r} ∈ G.strategies h` if and only if
`r ∈ G.singletonResources h`. -/
@[simp]
theorem IsSingletonGame.singleton_mem_strategies_iff [DecidableEq R] {G : CongestionGame R H}
    (hG : G.IsSingletonGame) (h : H) (r : R) :
    {r} ∈ G.strategies h ↔ r ∈ G.singletonResources h := by
  rw [hG.mem_strategies_iff]
  simp

/-- In a singleton congestion game, every commodity has a nonempty set of available singleton
resources. -/
theorem IsSingletonGame.singletonResources_nonempty [DecidableEq R] {G : CongestionGame R H}
    (hG : G.IsSingletonGame) (h : H) :
    (G.singletonResources h).Nonempty := by
  obtain ⟨s, hs⟩ := G.strategies_nonempty h
  obtain ⟨r, hr, _⟩ := (hG.mem_strategies_iff h s).mp hs
  exact ⟨r, hr⟩
attribute [nolint defsWithUnderscore] cost strategies IsFeasibleFlow flowLoad IsFeasibleLoad
  loadStrategyCost strategyCost IsWardropEquilibriumWith IsWardropEquilibrium IsEquilibriumLoad
  resourcePotential beckmannPotential eqLoad eqResourceCost eqCost activeStrategies
  activeResources activeRegime socialCost IsMES HasMES IsSingletonGame singletonResources

end CongestionGame

export CongestionGame (
  cost_le_cost_of_le mul_sub_cost_nonneg cost_eq_of_mul_sub_nonpos
  IsFeasibleFlow isFeasibleFlow_def exists_isFeasibleFlow
  flowLoad flowLoad_def flowLoad_nonneg sum_load_mul
  IsFeasibleLoad isFeasibleLoad_def exists_isFeasibleLoad
  loadStrategyCost loadStrategyCost_def loadStrategyCost_nonneg
  strategyCost strategyCost_def strategyCost_nonneg
  IsWardropEquilibriumWith isWardropEquilibriumWith_def
  IsWardropEquilibrium isWardropEquilibrium_def
  isWardropEquilibrium_iff_exists_isWardropEquilibriumWith
  IsEquilibriumLoad isEquilibriumLoad_def
  isWardropEquilibrium_iff_variational isWardropEquilibrium_of_flowLoad_eq
  isEquilibriumLoad_iff_variational sum_sub_cost_mul_sub_nonpos_of_isEquilibriumLoad
  mul_sub_cost_eq_zero_of_isEquilibriumLoad cost_eq_of_isEquilibriumLoad
  resourcePotential resourcePotential_def resourcePotential_zero
  beckmannPotential beckmannPotential_def cost_intervalIntegrable resourcePotential_sub
  mul_cost_le_resourcePotential_sub resourcePotential_sub_le_mul_cost
  hasDerivWithinAt_resourcePotential resourcePotential_continuousOn
  isEquilibriumLoad_iff_beckmannPotential_le
  isClosed_setOf_isFeasibleFlow isCompact_setOf_isFeasibleFlow
  continuous_flowLoad isCompact_setOf_isFeasibleLoad beckmannPotential_continuousOn
  exists_isEquilibriumLoad exists_isWardropEquilibrium
  eqLoad eqLoad_def isEquilibriumLoad_eqLoad eqLoad_nonneg
  eqResourceCost eqResourceCost_def eqResourceCost_nonneg
  eqResourceCost_eq_of_isEquilibriumLoad eqResourceCost_eq_of_isWardropEquilibrium
  sum_eqResourceCost_eq_strategyCost
  eqCost eqCost_def eqCost_nonneg eqCost_le_sum_eqResourceCost
  exists_mem_strategies_sum_eqResourceCost_eq_eqCost
  eqCost_eq_inf_strategyCost eqCost_le_strategyCost
  strategyCost_eq_eqCost_of_pos isWardropEquilibriumWith_eqCost
  activeStrategies activeStrategies_def mem_activeStrategies_iff
  activeStrategies_subset_strategies activeStrategies_nonempty mem_activeStrategies_of_pos
  activeResources activeResources_def mem_activeResources_iff
  activeRegime activeRegime_def activeRegime_apply
  socialCost socialCost_def socialCost_nonneg socialCost_eq_sum_load_mul_cost
  IsMES isMES_def HasMES hasMES_def isMES_iff_coordwise
  IsSingletonGame isSingletonGame_def singletonResources singletonResources_def
)

/-! ### Comonotonicity and Characterization via Monotone Functions of the Family Sum -/

/-- A family of real-valued functions `{ψ_i : Ω → ℝ}_{i ∈ A}` is comonotonic if
`(ψ_i(ω₁) - ψ_i(ω₂)) (ψ_j(ω₁) - ψ_j(ω₂)) ≥ 0` for all `i, j ∈ A` and `ω₁, ω₂ ∈ Ω`. -/
def IsComonotonic {Ω A : Type*} (ψ : A → Ω → ℝ) : Prop :=
  ∀ i j : A, ∀ ω₁ ω₂ : Ω, 0 ≤ (ψ i ω₁ - ψ i ω₂) * (ψ j ω₁ - ψ j ω₂)

theorem isComonotonic_def {Ω A : Type*} (ψ : A → Ω → ℝ) :
    IsComonotonic ψ ↔ ∀ i j : A, ∀ ω₁ ω₂ : Ω, 0 ≤ (ψ i ω₁ - ψ i ω₂) * (ψ j ω₁ - ψ j ω₂) :=
  Iff.rfl

/-- If `ψ` is comonotonic and `ψ i ω₂ < ψ i ω₁`, then `ψ j ω₂ ≤ ψ j ω₁` for every `j ∈ A`. -/
theorem IsComonotonic.le_of_lt {Ω A : Type*} {ψ : A → Ω → ℝ} (hψ : IsComonotonic ψ)
    {i : A} {ω₁ ω₂ : Ω} (hlt : ψ i ω₂ < ψ i ω₁) (j : A) :
    ψ j ω₂ ≤ ψ j ω₁ := by
  have hprod := hψ i j ω₁ ω₂
  have hpos : 0 < ψ i ω₁ - ψ i ω₂ := sub_pos.mpr hlt
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hpos)

/-- If `ψ` is a finite comonotonic family, then for all `i ∈ A` and `ω₁, ω₂ ∈ Ω`,
`ψ i ω₁ - ψ i ω₂ ≤ max 0 (∑ j, ψ j ω₁ - ∑ j, ψ j ω₂)`. -/
theorem IsComonotonic.sub_le_max_sub_sum {Ω A : Type*} [Fintype A] {ψ : A → Ω → ℝ}
    (hψ : IsComonotonic ψ) (i : A) (ω₁ ω₂ : Ω) :
    ψ i ω₁ - ψ i ω₂ ≤ max 0 ((∑ j : A, ψ j ω₁) - (∑ j : A, ψ j ω₂)) := by
  rcases le_or_gt (ψ i ω₁) (ψ i ω₂) with hle | hlt
  · exact (sub_nonpos.mpr hle).trans (le_max_left 0 _)
  · refine le_trans ?_ (le_max_right 0 _)
    rw [← Finset.sum_sub_distrib]
    exact Finset.single_le_sum
      (fun j _ ↦ sub_nonneg.mpr (hψ.le_of_lt hlt j)) (Finset.mem_univ i)

/-- If `ψ` is a finite comonotonic family and `∑ j, ψ j ω₁ ≤ ∑ j, ψ j ω₂`, then
`ψ i ω₁ ≤ ψ i ω₂` for every `i ∈ A`. -/
theorem IsComonotonic.le_of_sum_le {Ω A : Type*} [Fintype A] {ψ : A → Ω → ℝ}
    (hψ : IsComonotonic ψ) {ω₁ ω₂ : Ω}
    (hsum : (∑ j : A, ψ j ω₁) ≤ ∑ j : A, ψ j ω₂) (i : A) :
    ψ i ω₁ ≤ ψ i ω₂ := by
  have h := hψ.sub_le_max_sub_sum i ω₁ ω₂
  have hmax : max 0 ((∑ j : A, ψ j ω₁) - (∑ j : A, ψ j ω₂)) = 0 :=
    max_eq_left (sub_nonpos.mpr hsum)
  rw [hmax] at h
  exact sub_nonpos.mp h

/-- A finite family of functions `{ψ_i : Ω → ℝ}_{i ∈ A}` is comonotonic if and only if there
exist nondecreasing functions `F_i : ℝ → ℝ` such that `ψ_i(ω) = F_i(∑_{j ∈ A} ψ_j(ω))` for all
`i ∈ A` and `ω ∈ Ω`. -/
theorem isComonotonic_iff_exists_monotone_sum {Ω A : Type*} [Fintype A] (ψ : A → Ω → ℝ) :
    IsComonotonic ψ ↔
      ∃ F : A → ℝ → ℝ, (∀ i, Monotone (F i)) ∧ ∀ i ω, ψ i ω = F i (∑ j : A, ψ j ω) := by
  let s : Ω → ℝ := fun ω ↦ ∑ j : A, ψ j ω
  constructor
  · intro hψ
    rcases isEmpty_or_nonempty Ω with hΩ | hne
    · refine ⟨fun _ _ ↦ 0, fun _ _ _ _ ↦ le_rfl, fun _ ω ↦ hΩ.elim ω⟩
    · cases hne with | intro ω₀ =>
      let S : A → ℝ → Set ℝ := fun i z ↦ ψ i '' {ω : Ω | s ω ≤ z}
      let F : A → ℝ → ℝ := fun i z ↦
        if ∃ ω : Ω, s ω ≤ z then sSup (S i z) else sInf (Set.range (ψ i))
      have hBddAbove : ∀ i z, BddAbove (S i z) := by
        intro i z
        refine ⟨ψ i ω₀ + max 0 (z - s ω₀), ?_⟩
        rintro _ ⟨ω, hω : s ω ≤ z, rfl⟩
        have hbound := hψ.sub_le_max_sub_sum i ω ω₀
        have hmax : max 0 (s ω - s ω₀) ≤ max 0 (z - s ω₀) :=
          max_le_max le_rfl (sub_le_sub_right hω _)
        linarith
      have hBddBelow : ∀ i z, (¬ ∃ ω : Ω, s ω ≤ z) → BddBelow (Set.range (ψ i)) := by
        intro i z hnot
        push Not at hnot
        refine ⟨ψ i ω₀ - max 0 (s ω₀ - z), ?_⟩
        rintro _ ⟨ω, rfl⟩
        have hbound := hψ.sub_le_max_sub_sum i ω₀ ω
        have hmax : max 0 (s ω₀ - s ω) ≤ max 0 (s ω₀ - z) :=
          max_le_max le_rfl (sub_le_sub_left (hnot ω).le _)
        linarith
      refine ⟨F, ?_, ?_⟩
      · intro i z₁ z₂ hz
        dsimp [F]
        split_ifs with h₁ h₂ h₂
        · rcases h₁ with ⟨ω₁, hω₁⟩
          refine csSup_le_csSup (hBddAbove i z₂) ⟨ψ i ω₁, ⟨ω₁, hω₁, rfl⟩⟩ ?_
          rintro _ ⟨ω, hω : s ω ≤ z₁, rfl⟩
          exact ⟨ω, hω.trans hz, rfl⟩
        · rcases h₁ with ⟨ω₁, hω₁⟩
          exact False.elim (h₂ ⟨ω₁, hω₁.trans hz⟩)
        · rcases h₂ with ⟨ω₂, hω₂⟩
          have hlow : sInf (Set.range (ψ i)) ≤ ψ i ω₂ :=
            csInf_le (hBddBelow i z₁ h₁) ⟨ω₂, rfl⟩
          have hhigh : ψ i ω₂ ≤ sSup (S i z₂) :=
            le_csSup (hBddAbove i z₂) ⟨ω₂, hω₂, rfl⟩
          exact hlow.trans hhigh
        · exact le_rfl
      · intro i ω
        change ψ i ω = F i (s ω)
        dsimp [F]
        have hex : ∃ ω' : Ω, s ω' ≤ s ω := ⟨ω, le_rfl⟩
        simp only [hex, ↓reduceIte]
        apply le_antisymm
        · exact le_csSup (hBddAbove i (s ω)) ⟨ω, le_refl (s ω), rfl⟩
        · refine csSup_le ⟨ψ i ω, ⟨ω, le_refl (s ω), rfl⟩⟩ ?_
          rintro _ ⟨ω', hω' : s ω' ≤ s ω, rfl⟩
          exact hψ.le_of_sum_le hω' i
  · rintro ⟨F, hF, hFeq⟩ i j ω₁ ω₂
    rw [hFeq i ω₁, hFeq i ω₂, hFeq j ω₁, hFeq j ω₂]
    rcases le_total (s ω₂) (s ω₁) with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr (hF i hle)) (sub_nonneg.mpr (hF j hle))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hF i hle)) (sub_nonpos.mpr (hF j hle))

attribute [nolint defsWithUnderscore] IsDemand IsComonotonic
end Papers.arxiv_2308_00434
