module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Chen, Yongyuan Yu, "Convergence Analysis
   and Strategy Control of Evolutionary Games with Imitation Rule on Toroidal Grid: A Full
   Version", arXiv:2306.16628v1, https://arxiv.org/abs/2306.16628v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_16628/README.md.
-/

public import PaperLib.Combinatorics.Grid.ToroidalConnectivity
public import PaperLib.Probability.MarkovChain.UniformHitting
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Kernel.PMF

import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Evolutionary Games with Imitation Rules on Toroidal Grids

This module formalizes the core state spaces, payoff structure, equilibrium edge configurations,
deterministic controllable evolutionary game ($F$-CEG and CEG) dynamics, uniform finite-time
reachability (both feedback and open-loop characterizations), and synchronous stochastic
imitation Markov kernels and Ionescu–Tulcea trajectory laws ($F$-SEG and SEG) on the
$N \times M$ toroidal grid graph `SimpleGraph.toroidalGridGraph N M`.

## Main declarations

* `Papers.arxiv_2306_16628.Strategy`, `Papers.arxiv_2306_16628.StrategyConfig`,
  `Papers.arxiv_2306_16628.allC`, `Papers.arxiv_2306_16628.allD`,
  `Papers.arxiv_2306_16628.coopCount`, `Papers.arxiv_2306_16628.coopNeighborCount`:
  binary cooperation/defection strategies, toroidal grid configurations, and cooperator counts.
* `Papers.arxiv_2306_16628.PayoffMatrix`, `Papers.arxiv_2306_16628.payoff`,
  `Papers.arxiv_2306_16628.payoff_map_iso`: two-player symmetric payoff matrix and $4$-neighbor
  accumulated payoff function.
* `Papers.arxiv_2306_16628.IsEquilibriumEdgeConfig`, `Papers.arxiv_2306_16628.cegNodeUpdate`,
  `Papers.arxiv_2306_16628.fixedCegStep`, `Papers.arxiv_2306_16628.cegStep`,
  `Papers.arxiv_2306_16628.cegTraj`, `Papers.arxiv_2306_16628.FiniteTimeReachable`,
  `Papers.arxiv_2306_16628.finiteTimeReachable_iff_openLoop`: equilibrium edge set $\Omega^*$,
  deterministic controllable imitation dynamics, and uniform finite-time reachability.
* `Papers.arxiv_2306_16628.ImitationRule`, `Papers.arxiv_2306_16628.fixedSegKernel`,
  `Papers.arxiv_2306_16628.segKernel`, `Papers.arxiv_2306_16628.fixedSegTrajMeasure`,
  `Papers.arxiv_2306_16628.segTrajMeasure`: synchronous stochastic imitation Markov kernels
  and Ionescu–Tulcea path laws.

## Source correspondence

* `main.tex` (`arXiv:2306.16628v1`):
  * Section II: `Strategy`,
    `StrategyConfig`, `PayoffMatrix`, `payoff`, `ImitationRule`, `fixedSegKernel`, `segKernel`,
    `fixedSegTrajMeasure`, `segTrajMeasure`.
  * Section II.B: `cegNodeUpdate`, `fixedCegStep`,
    `cegStep`, `cegTraj`, `FiniteTimeReachable`, `finiteTimeReachable_iff_openLoop`.
  * Section III.B: `IsEquilibriumEdgeConfig`.
  * Section IV: fixed-strategy vertex set `F` in `fixedCegStep`,
    `FiniteTimeReachable`, `fixedSegKernel`, and `fixedSegTrajMeasure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16628

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Strategies and Toroidal Grid Configurations -/

section StrategiesAndConfigs

/-- Binary player strategy in an evolutionary game: cooperation (`C`) or defection (`D`). -/
inductive Strategy
  | C
  | D
  deriving DecidableEq, Repr, Inhabited

/-- Finite enumeration of `Strategy`. -/
instance instFintypeStrategy : Fintype Strategy where
  elems := {Strategy.C, Strategy.D}
  complete s := by cases s <;> simp

/-- Discrete measurable space on `Strategy`. -/
instance instMeasurableSpaceStrategy : MeasurableSpace Strategy := ⊤

/-- Measurable singletons on `Strategy`. -/
instance instMeasurableSingletonClassStrategy : MeasurableSingletonClass Strategy :=
  ⟨fun _ ↦ trivial⟩

/-- Strategy configuration assigning `Strategy.C` or `Strategy.D` to each vertex of an
$N \times M$ toroidal grid. -/
abbrev StrategyConfig (N M : ℕ) := Fin N × Fin M → Strategy

/-- The all-cooperation strategy configuration on an $N \times M$ toroidal grid. -/
def allC (N M : ℕ) : StrategyConfig N M := fun _ ↦ Strategy.C

/-- Definitional unfolding of `allC`. -/
theorem allC_def (N M : ℕ) : allC N M = fun _ ↦ Strategy.C := by rfl

/-- Pointwise evaluation of `allC`. -/
@[simp, grind =] theorem allC_apply (N M : ℕ) (u : Fin N × Fin M) : allC N M u = Strategy.C := by
  rfl

/-- The all-defection strategy configuration on an $N \times M$ toroidal grid. -/
def allD (N M : ℕ) : StrategyConfig N M := fun _ ↦ Strategy.D

/-- Definitional unfolding of `allD`. -/
theorem allD_def (N M : ℕ) : allD N M = fun _ ↦ Strategy.D := by rfl

/-- Pointwise evaluation of `allD`. -/
@[simp, grind =] theorem allD_apply (N M : ℕ) (u : Fin N × Fin M) : allD N M u = Strategy.D := by
  rfl

/-- On any nonempty $N \times M$ grid, `allC N M` and `allD N M` are distinct. -/
theorem allC_ne_allD {N M : ℕ} (hN : 0 < N) (hM : 0 < M) : allC N M ≠ allD N M := by
  intro h
  have hu := congrFun h (⟨0, hN⟩, ⟨0, hM⟩)
  simp only [allC_apply, allD_apply] at hu
  exact Strategy.noConfusion hu

/-- Total number of cooperating vertices in a strategy configuration `S`. -/
def coopCount {N M : ℕ} (S : StrategyConfig N M) : ℕ :=
  (Finset.univ.filter fun u ↦ S u = Strategy.C).card

/-- Definitional unfolding of `coopCount`. -/
theorem coopCount_def {N M : ℕ} (S : StrategyConfig N M) :
    coopCount S = (Finset.univ.filter fun u ↦ S u = Strategy.C).card := by rfl

/-- `coopCount` is bounded above by `N * M`. -/
theorem coopCount_le {N M : ℕ} (S : StrategyConfig N M) : coopCount S ≤ N * M := by
  rw [coopCount_def]
  calc (Finset.univ.filter fun u : Fin N × Fin M ↦ S u = Strategy.C).card
      ≤ (Finset.univ : Finset (Fin N × Fin M)).card := Finset.card_filter_le _ _
    _ = N * M := by simp

/-- The all-cooperation configuration has `N * M` cooperating vertices. -/
@[simp, grind =] theorem coopCount_allC (N M : ℕ) : coopCount (allC N M) = N * M := by
  rw [coopCount_def]; simp [allC_apply]

/-- The all-defection configuration has zero cooperating vertices. -/
@[simp, grind =] theorem coopCount_allD (N M : ℕ) : coopCount (allD N M) = 0 := by
  rw [coopCount_def]; simp [allD_apply]

/-- `coopCount S = 0` if and only if `S = allD N M`. -/
@[simp, grind =] theorem coopCount_eq_zero_iff {N M : ℕ} (S : StrategyConfig N M) :
    coopCount S = 0 ↔ S = allD N M := by
  rw [coopCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ funext fun u ↦ ?_, ?_⟩
  · have hu := h (Finset.mem_univ u)
    cases hSu : S u <;> [exact False.elim (hu hSu); rfl]
  · rintro rfl u _; simp [allD_apply]

/-- `coopCount S = N * M` if and only if `S = allC N M`. -/
@[simp, grind =] theorem coopCount_eq_card_iff {N M : ℕ} (S : StrategyConfig N M) :
    coopCount S = N * M ↔ S = allC N M := by
  rw [coopCount_def]
  have huniv : (Finset.univ : Finset (Fin N × Fin M)).card = N * M := by simp
  rw [← huniv, Finset.card_filter_eq_iff]
  exact ⟨fun h ↦ funext fun u ↦ h u (Finset.mem_univ u), fun h u _ ↦ h ▸ allC_apply N M u⟩

/-- Strict monotonicity of `coopCount` when every cooperator of `S₁` cooperates in `S₂` and at
least one vertex cooperates in `S₂` but defects in `S₁`. -/
theorem coopCount_lt_of_subset {N M : ℕ} {S₁ S₂ : StrategyConfig N M}
    (hsub : ∀ u, S₁ u = Strategy.C → S₂ u = Strategy.C)
    (hstrict : ∃ u, S₁ u = Strategy.D ∧ S₂ u = Strategy.C) :
    coopCount S₁ < coopCount S₂ := by
  rw [coopCount_def, coopCount_def]
  refine Finset.card_lt_card ⟨fun u hu ↦ ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hsub u hu
  · obtain ⟨u, hu1, hu2⟩ := hstrict
    intro hle
    have hu_mem := hle (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu2⟩)
    rw [Finset.mem_filter] at hu_mem
    exact Strategy.noConfusion (hu1.symm.trans hu_mem.2)

/-- Number of cooperating neighbors of vertex `u` in `SimpleGraph.toroidalGridGraph N M`. -/
@[expose]
def coopNeighborCount {N M : ℕ} (S : StrategyConfig N M) (u : Fin N × Fin M) : ℕ :=
  ((SimpleGraph.toroidalGridGraph N M).neighborFinset u |>.filter fun v ↦ S v = Strategy.C).card

/-- Definitional unfolding of `coopNeighborCount`. -/
theorem coopNeighborCount_def {N M : ℕ} (S : StrategyConfig N M) (u : Fin N × Fin M) :
    coopNeighborCount S u =
      ((SimpleGraph.toroidalGridGraph N M).neighborFinset u |>.filter
        fun v ↦ S v = Strategy.C).card := by rfl

/-- For $N, M \ge 3$, every vertex has at most $4$ cooperating neighbors. -/
theorem coopNeighborCount_le_four {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (S : StrategyConfig N M) (u : Fin N × Fin M) :
    coopNeighborCount S u ≤ 4 := by
  rw [coopNeighborCount_def]
  calc ((SimpleGraph.toroidalGridGraph N M).neighborFinset u |>.filter
        fun v ↦ S v = Strategy.C).card
      ≤ ((SimpleGraph.toroidalGridGraph N M).neighborFinset u).card := Finset.card_filter_le _ _
    _ = (SimpleGraph.toroidalGridGraph N M).degree u := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
    _ = 4 := SimpleGraph.toroidalGridGraph_degree hN hM u

/-- In `allC N M` with $N, M \ge 3$, every vertex has $4$ cooperating neighbors. -/
@[simp, grind =] theorem coopNeighborCount_allC {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (u : Fin N × Fin M) : coopNeighborCount (allC N M) u = 4 := by
  rw [coopNeighborCount_def]
  simp only [allC_apply, Finset.filter_true, SimpleGraph.card_neighborFinset_eq_degree]
  exact SimpleGraph.toroidalGridGraph_degree hN hM u

/-- In `allD N M`, every vertex has $0$ cooperating neighbors. -/
@[simp, grind =] theorem coopNeighborCount_allD {N M : ℕ} (u : Fin N × Fin M) :
    coopNeighborCount (allD N M) u = 0 := by
  rw [coopNeighborCount_def]; simp [allD_apply]

/-- Graph-isomorphism invariance of `coopNeighborCount`. -/
theorem coopNeighborCount_map_iso {N M N' M' : ℕ}
    (φ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M')
    (S : StrategyConfig N M) (u : Fin N × Fin M) :
    coopNeighborCount (S ∘ φ.symm) (φ u) = coopNeighborCount S u := by
  rw [coopNeighborCount_def, coopNeighborCount_def]
  refine (Finset.card_bij (fun v _ ↦ φ v) ?_ (fun _ _ _ _ h ↦ φ.injective h) ?_).symm
  · intro v hv
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Function.comp_apply,
      RelIso.symm_apply_apply] at hv ⊢
    exact ⟨φ.map_rel_iff.mpr hv.1, hv.2⟩
  · intro v' hv'
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Function.comp_apply] at hv'
    refine ⟨φ.symm v', Finset.mem_filter.mpr ⟨?_, hv'.2⟩, φ.apply_symm_apply v'⟩
    rw [SimpleGraph.mem_neighborFinset, ← φ.map_rel_iff, φ.apply_symm_apply]
    exact hv'.1

/-- A cooperating vertex adjacent to a defecting vertex has at most $3$ cooperating neighbors. -/
theorem coopNeighborCount_le_three_of_adj_defect {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (S : StrategyConfig N M) {u v : Fin N × Fin M}
    (huv : (SimpleGraph.toroidalGridGraph N M).Adj u v) (hv : S v = Strategy.D) :
    coopNeighborCount S u ≤ 3 := by
  rw [coopNeighborCount_def]
  set s := (SimpleGraph.toroidalGridGraph N M).neighborFinset u
  set f := s.filter fun w ↦ S w = Strategy.C
  have hvs : v ∈ s := (SimpleGraph.mem_neighborFinset _ _ _).mpr huv
  have hvf : v ∉ f := fun hmem ↦
    Strategy.noConfusion (hv.symm.trans (Finset.mem_filter.mp hmem).2)
  have hsub : insert v f ⊆ s := Finset.insert_subset_iff.mpr ⟨hvs, Finset.filter_subset _ s⟩
  have hcard : f.card + 1 ≤ 4 := by
    calc f.card + 1
        = (insert v f).card := (Finset.card_insert_of_notMem hvf).symm
      _ ≤ s.card := Finset.card_le_card hsub
      _ = (SimpleGraph.toroidalGridGraph N M).degree u := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
      _ = 4 := SimpleGraph.toroidalGridGraph_degree hN hM u
  omega

/-- A vertex adjacent to a cooperating vertex has at least $1$ cooperating neighbor. -/
theorem one_le_coopNeighborCount_of_adj_coop {N M : ℕ} (S : StrategyConfig N M)
    {u v : Fin N × Fin M} (huv : (SimpleGraph.toroidalGridGraph N M).Adj u v)
    (hu : S u = Strategy.C) : 1 ≤ coopNeighborCount S v := by
  rw [coopNeighborCount_def]
  exact Finset.card_pos.mpr
    ⟨u, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huv.symm, hu⟩⟩

end StrategiesAndConfigs

/-! ### 2. Payoff Matrix and Payoff Function -/

section Payoffs

/-- Symmetric two-player payoff matrix with entries `p1` for `(C, C)`, `p2` for `(C, D)`, `p3`
for `(D, C)`, and `p4` for `(D, D)`. -/
@[ext]
structure PayoffMatrix where
  /-- Payoff to a cooperator playing against a cooperator. -/
  p1 : ℝ
  /-- Payoff to a cooperator playing against a defector. -/
  p2 : ℝ
  /-- Payoff to a defector playing against a cooperator. -/
  p3 : ℝ
  /-- Payoff to a defector playing against a defector. -/
  p4 : ℝ

/-- Total payoff obtained by vertex `u` in configuration `S` under `pm` from playing against all
neighbors on the toroidal grid. -/
def payoff (pm : PayoffMatrix) {N M : ℕ} (S : StrategyConfig N M) (u : Fin N × Fin M) : ℝ :=
  let k : ℝ := coopNeighborCount S u
  match S u with
  | Strategy.C => k * pm.p1 + (4 - k) * pm.p2
  | Strategy.D => k * pm.p3 + (4 - k) * pm.p4

/-- Definitional unfolding of `payoff`. -/
theorem payoff_def (pm : PayoffMatrix) {N M : ℕ} (S : StrategyConfig N M) (u : Fin N × Fin M) :
    payoff pm S u =
      let k : ℝ := coopNeighborCount S u
      match S u with
      | Strategy.C => k * pm.p1 + (4 - k) * pm.p2
      | Strategy.D => k * pm.p3 + (4 - k) * pm.p4 := by rfl

/-- Payoff formula when vertex `u` adopts cooperation. -/
@[simp, grind =] theorem payoff_coop (pm : PayoffMatrix) {N M : ℕ} (S : StrategyConfig N M)
    (u : Fin N × Fin M) (hu : S u = Strategy.C) :
    payoff pm S u =
      (coopNeighborCount S u : ℝ) * pm.p1 + (4 - (coopNeighborCount S u : ℝ)) * pm.p2 := by
  rw [payoff_def, hu]

/-- Payoff formula when vertex `u` adopts defection. -/
@[simp, grind =] theorem payoff_defect (pm : PayoffMatrix) {N M : ℕ} (S : StrategyConfig N M)
    (u : Fin N × Fin M) (hu : S u = Strategy.D) :
    payoff pm S u =
      (coopNeighborCount S u : ℝ) * pm.p3 + (4 - (coopNeighborCount S u : ℝ)) * pm.p4 := by
  rw [payoff_def, hu]

/-- Graph-isomorphism invariance of `payoff`. -/
theorem payoff_map_iso (pm : PayoffMatrix) {N M N' M' : ℕ}
    (φ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M')
    (S : StrategyConfig N M) (u : Fin N × Fin M) :
    payoff pm (S ∘ φ.symm) (φ u) = payoff pm S u := by
  rw [payoff_def, payoff_def]
  simp only [Function.comp_apply, RelIso.symm_apply_apply, coopNeighborCount_map_iso]

/-- Upper bound on a cooperator's payoff when `p2 ≤ p1` and it has at least one defecting
neighbor. -/
theorem payoff_coop_le_of_adj_defect (pm : PayoffMatrix) {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hp : pm.p2 ≤ pm.p1) (S : StrategyConfig N M) {u v : Fin N × Fin M}
    (huv : (SimpleGraph.toroidalGridGraph N M).Adj u v)
    (hu : S u = Strategy.C) (hv : S v = Strategy.D) :
    payoff pm S u ≤ 3 * pm.p1 + pm.p2 := by
  rw [payoff_coop pm S u hu]
  have hk : (coopNeighborCount S u : ℝ) ≤ 3 := by
    exact_mod_cast coopNeighborCount_le_three_of_adj_defect hN hM S huv hv
  nlinarith

/-- Lower bound on a defector's payoff when `p4 ≤ p3` and it has at least one cooperating
neighbor. -/
theorem payoff_defect_ge_of_adj_coop (pm : PayoffMatrix) {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hq : pm.p4 ≤ pm.p3) (S : StrategyConfig N M) {u v : Fin N × Fin M}
    (huv : (SimpleGraph.toroidalGridGraph N M).Adj u v)
    (hu : S u = Strategy.C) (hv : S v = Strategy.D) :
    pm.p3 + 3 * pm.p4 ≤ payoff pm S v := by
  rw [payoff_defect pm S v hv]
  have hk1 : (1 : ℝ) ≤ coopNeighborCount S v := by
    exact_mod_cast one_le_coopNeighborCount_of_adj_coop S huv hu
  have hk4 : (coopNeighborCount S v : ℝ) ≤ 4 := by
    exact_mod_cast coopNeighborCount_le_four hN hM S v
  nlinarith

/-- Monotonicity of cooperator payoff with respect to cooperating neighbor count when `p2 ≤ p1`. -/
theorem payoff_coop_mono (pm : PayoffMatrix) (hp : pm.p2 ≤ pm.p1) {N₁ M₁ N₂ M₂ : ℕ}
    {S₁ : StrategyConfig N₁ M₁} {u₁ : Fin N₁ × Fin M₁}
    {S₂ : StrategyConfig N₂ M₂} {u₂ : Fin N₂ × Fin M₂}
    (h₁ : S₁ u₁ = Strategy.C) (h₂ : S₂ u₂ = Strategy.C)
    (hk : coopNeighborCount S₁ u₁ ≤ coopNeighborCount S₂ u₂) :
    payoff pm S₁ u₁ ≤ payoff pm S₂ u₂ := by
  rw [payoff_coop pm S₁ u₁ h₁, payoff_coop pm S₂ u₂ h₂]
  have : (coopNeighborCount S₁ u₁ : ℝ) ≤ coopNeighborCount S₂ u₂ := by exact_mod_cast hk
  nlinarith

/-- Strict monotonicity of cooperator payoff with respect to cooperating neighbor count when
`p2 < p1`. -/
theorem payoff_coop_strictMono (pm : PayoffMatrix) (hp : pm.p2 < pm.p1) {N₁ M₁ N₂ M₂ : ℕ}
    {S₁ : StrategyConfig N₁ M₁} {u₁ : Fin N₁ × Fin M₁}
    {S₂ : StrategyConfig N₂ M₂} {u₂ : Fin N₂ × Fin M₂}
    (h₁ : S₁ u₁ = Strategy.C) (h₂ : S₂ u₂ = Strategy.C)
    (hk : coopNeighborCount S₁ u₁ < coopNeighborCount S₂ u₂) :
    payoff pm S₁ u₁ < payoff pm S₂ u₂ := by
  rw [payoff_coop pm S₁ u₁ h₁, payoff_coop pm S₂ u₂ h₂]
  have : (coopNeighborCount S₁ u₁ : ℝ) < coopNeighborCount S₂ u₂ := by exact_mod_cast hk
  nlinarith

/-- Monotonicity of defector payoff with respect to cooperating neighbor count when `p4 ≤ p3`. -/
theorem payoff_defect_mono (pm : PayoffMatrix) (hq : pm.p4 ≤ pm.p3) {N₁ M₁ N₂ M₂ : ℕ}
    {S₁ : StrategyConfig N₁ M₁} {u₁ : Fin N₁ × Fin M₁}
    {S₂ : StrategyConfig N₂ M₂} {u₂ : Fin N₂ × Fin M₂}
    (h₁ : S₁ u₁ = Strategy.D) (h₂ : S₂ u₂ = Strategy.D)
    (hk : coopNeighborCount S₁ u₁ ≤ coopNeighborCount S₂ u₂) :
    payoff pm S₁ u₁ ≤ payoff pm S₂ u₂ := by
  rw [payoff_defect pm S₁ u₁ h₁, payoff_defect pm S₂ u₂ h₂]
  have : (coopNeighborCount S₁ u₁ : ℝ) ≤ coopNeighborCount S₂ u₂ := by exact_mod_cast hk
  nlinarith

/-- Strict monotonicity of defector payoff with respect to cooperating neighbor count when
`p4 < p3`. -/
theorem payoff_defect_strictMono (pm : PayoffMatrix) (hq : pm.p4 < pm.p3) {N₁ M₁ N₂ M₂ : ℕ}
    {S₁ : StrategyConfig N₁ M₁} {u₁ : Fin N₁ × Fin M₁}
    {S₂ : StrategyConfig N₂ M₂} {u₂ : Fin N₂ × Fin M₂}
    (h₁ : S₁ u₁ = Strategy.D) (h₂ : S₂ u₂ = Strategy.D)
    (hk : coopNeighborCount S₁ u₁ < coopNeighborCount S₂ u₂) :
    payoff pm S₁ u₁ < payoff pm S₂ u₂ := by
  rw [payoff_defect pm S₁ u₁ h₁, payoff_defect pm S₂ u₂ h₂]
  have : (coopNeighborCount S₁ u₁ : ℝ) < coopNeighborCount S₂ u₂ := by exact_mod_cast hk
  nlinarith

end Payoffs

/-! ### 3. Equilibrium Edge Set, Controllable Evolutionary Game ($F$-CEG), and Reachability -/

section ControllableGame

/-- Configuration `S` belongs to the equilibrium edge set $\Omega^*$ if every pair of adjacent
vertices with opposite strategies has equal payoff. -/
def IsEquilibriumEdgeConfig (pm : PayoffMatrix) {N M : ℕ} (S : StrategyConfig N M) : Prop :=
  ∀ u v, (SimpleGraph.toroidalGridGraph N M).Adj u v → S u ≠ S v → payoff pm S u = payoff pm S v

/-- Definitional unfolding of `IsEquilibriumEdgeConfig`. -/
theorem isEquilibriumEdgeConfig_def (pm : PayoffMatrix) {N M : ℕ} (S : StrategyConfig N M) :
    IsEquilibriumEdgeConfig pm S ↔
      ∀ u v, (SimpleGraph.toroidalGridGraph N M).Adj u v → S u ≠ S v →
        payoff pm S u = payoff pm S v := by rfl

/-- Characterization of `IsEquilibriumEdgeConfig`. -/
@[simp, grind =] theorem isEquilibriumEdgeConfig_iff {pm : PayoffMatrix} {N M : ℕ}
    {S : StrategyConfig N M} :
    IsEquilibriumEdgeConfig pm S ↔
      ∀ u v, (SimpleGraph.toroidalGridGraph N M).Adj u v → S u ≠ S v →
        payoff pm S u = payoff pm S v := by rfl

/-- `allC N M` satisfies `IsEquilibriumEdgeConfig`. -/
theorem isEquilibriumEdgeConfig_allC (pm : PayoffMatrix) (N M : ℕ) :
    IsEquilibriumEdgeConfig pm (allC N M) := by
  intro u v _ hne; simp only [allC_apply, ne_eq, not_true_eq_false] at hne

/-- `allD N M` satisfies `IsEquilibriumEdgeConfig`. -/
theorem isEquilibriumEdgeConfig_allD (pm : PayoffMatrix) (N M : ℕ) :
    IsEquilibriumEdgeConfig pm (allD N M) := by
  intro u v _ hne; simp only [allD_apply, ne_eq, not_true_eq_false] at hne

/-- Graph-isomorphism invariance of `IsEquilibriumEdgeConfig`. -/
theorem isEquilibriumEdgeConfig_map_iso (pm : PayoffMatrix) {N M N' M' : ℕ}
    (φ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M')
    (S : StrategyConfig N M) :
    IsEquilibriumEdgeConfig pm (S ∘ φ.symm) ↔ IsEquilibriumEdgeConfig pm S := by
  rw [isEquilibriumEdgeConfig_iff, isEquilibriumEdgeConfig_iff]
  refine ⟨fun h u v huv hne ↦ ?_, fun h u' v' huv' hne' ↦ ?_⟩
  · have h' := h (φ u) (φ v) (φ.map_rel_iff.mpr huv) (by simpa using hne)
    rwa [payoff_map_iso, payoff_map_iso] at h'
  · have huv : (SimpleGraph.toroidalGridGraph N M).Adj (φ.symm u') (φ.symm v') := by
      rw [← φ.map_rel_iff, φ.apply_symm_apply, φ.apply_symm_apply]; exact huv'
    have h' := h (φ.symm u') (φ.symm v') huv hne'
    nth_rw 1 [(φ.apply_symm_apply u').symm, (φ.apply_symm_apply v').symm]
    rwa [payoff_map_iso, payoff_map_iso]

/-- Single-vertex deterministic imitation update: vertex `u` adopts `S v` if `payoff pm S u <
payoff pm S v`, and keeps `S u` otherwise. -/
noncomputable def cegNodeUpdate (pm : PayoffMatrix) {N M : ℕ} (S : StrategyConfig N M)
    (u v : Fin N × Fin M) : Strategy :=
  if payoff pm S u < payoff pm S v then S v else S u

/-- Definitional unfolding of `cegNodeUpdate`. -/
theorem cegNodeUpdate_def (pm : PayoffMatrix) {N M : ℕ} (S : StrategyConfig N M)
    (u v : Fin N × Fin M) :
    cegNodeUpdate pm S u v = if payoff pm S u < payoff pm S v then S v else S u := by rfl

/-- Updating against oneself leaves a vertex's strategy unchanged. -/
@[simp, grind =] theorem cegNodeUpdate_self (pm : PayoffMatrix) {N M : ℕ} (S : StrategyConfig N M)
    (u : Fin N × Fin M) : cegNodeUpdate pm S u u = S u := by
  rw [cegNodeUpdate_def, ite_eq_right_iff]; exact fun h ↦ False.elim (lt_irrefl _ h)

/-- When `payoff pm S v ≤ payoff pm S u`, `cegNodeUpdate` preserves `S u`. -/
theorem cegNodeUpdate_of_le (pm : PayoffMatrix) {N M : ℕ} (S : StrategyConfig N M)
    {u v : Fin N × Fin M} (h : payoff pm S v ≤ payoff pm S u) : cegNodeUpdate pm S u v = S u := by
  rw [cegNodeUpdate_def, ite_eq_right_iff]; exact fun hlt ↦ False.elim ((not_lt.mpr h) hlt)

/-- When `payoff pm S u < payoff pm S v`, `cegNodeUpdate` adopts `S v`. -/
theorem cegNodeUpdate_of_lt (pm : PayoffMatrix) {N M : ℕ} (S : StrategyConfig N M)
    {u v : Fin N × Fin M} (h : payoff pm S u < payoff pm S v) : cegNodeUpdate pm S u v = S v := by
  rw [cegNodeUpdate_def, ite_eq_left_iff]; exact fun hnot ↦ False.elim (hnot h)

/-- Synchronous one-step update of the $F$-controlled evolutionary game ($F$-CEG), where vertices
in `F` keep their strategies fixed and vertices outside `F` imitate their control neighbor `c u`
when `c u` achieves strictly higher payoff. -/
noncomputable def fixedCegStep (pm : PayoffMatrix) {N M : ℕ} (F : Finset (Fin N × Fin M))
    (S : StrategyConfig N M) (c : Fin N × Fin M → Fin N × Fin M) : StrategyConfig N M :=
  fun u ↦ if u ∈ F then S u else cegNodeUpdate pm S u (c u)

/-- Definitional unfolding of `fixedCegStep`. -/
theorem fixedCegStep_def (pm : PayoffMatrix) {N M : ℕ} (F : Finset (Fin N × Fin M))
    (S : StrategyConfig N M) (c : Fin N × Fin M → Fin N × Fin M) :
    fixedCegStep pm F S c = fun u ↦ if u ∈ F then S u else cegNodeUpdate pm S u (c u) := by rfl

/-- Pointwise evaluation of `fixedCegStep`. -/
@[simp, grind =] theorem fixedCegStep_apply (pm : PayoffMatrix) {N M : ℕ}
    (F : Finset (Fin N × Fin M)) (S : StrategyConfig N M) (c : Fin N × Fin M → Fin N × Fin M)
    (u : Fin N × Fin M) :
    fixedCegStep pm F S c u = if u ∈ F then S u else cegNodeUpdate pm S u (c u) := by rfl

/-- Synchronous one-step update of the uncontrolled controllable evolutionary game (CEG). -/
noncomputable abbrev cegStep (pm : PayoffMatrix) {N M : ℕ} (S : StrategyConfig N M)
    (c : Fin N × Fin M → Fin N × Fin M) : StrategyConfig N M := fixedCegStep pm ∅ S c

/-- Definitional unfolding of `cegStep`. -/
theorem cegStep_def (pm : PayoffMatrix) {N M : ℕ} (S : StrategyConfig N M)
    (c : Fin N × Fin M → Fin N × Fin M) : cegStep pm S c = fixedCegStep pm ∅ S c := by rfl

/-- Pointwise evaluation of `cegStep`. -/
@[grind =] theorem cegStep_apply (pm : PayoffMatrix) {N M : ℕ} (S : StrategyConfig N M)
    (c : Fin N × Fin M → Fin N × Fin M) (u : Fin N × Fin M) :
    cegStep pm S c u = cegNodeUpdate pm S u (c u) := by simp

/-- Graph-isomorphism equivariance of `fixedCegStep`. -/
theorem fixedCegStep_map_iso (pm : PayoffMatrix) {N M N' M' : ℕ}
    (φ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M')
    (F : Finset (Fin N × Fin M)) (S : StrategyConfig N M)
    (c : Fin N × Fin M → Fin N × Fin M) :
    fixedCegStep pm (F.map φ.toEquiv.toEmbedding) (S ∘ φ.symm)
      (fun u' ↦ φ (c (φ.symm u'))) = (fixedCegStep pm F S c) ∘ φ.symm := by
  funext u'; simp only [fixedCegStep_apply, Function.comp_apply, Finset.mem_map,
    Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  have hmem : (∃ a ∈ F, φ a = u') ↔ φ.symm u' ∈ F :=
    ⟨by rintro ⟨a, ha, rfl⟩; simpa using ha, fun h ↦ ⟨φ.symm u', h, φ.apply_symm_apply u'⟩⟩
  rw [if_congr hmem rfl rfl]; split_ifs
  · rfl
  · have hp1 : payoff pm (S ∘ φ.symm) u' = payoff pm S (φ.symm u') := by
      simpa using payoff_map_iso pm φ S (φ.symm u')
    have hp2 := payoff_map_iso pm φ S (c (φ.symm u'))
    simp only [cegNodeUpdate_def, Function.comp_apply, RelIso.symm_apply_apply, hp1, hp2]

/-- Uniform finite-time reachability of `A₁` from `A₂` under $F$-CEG: there exists `tStar > 0`
such that every initial configuration `s₀ ∈ A₂` reaches `A₁` within `k ≤ tStar` valid neighbor
control steps. -/
def FiniteTimeReachable (pm : PayoffMatrix) {N M : ℕ} (F : Finset (Fin N × Fin M))
    (A₁ A₂ : Set (StrategyConfig N M)) : Prop :=
  ∃ tStar : ℕ, 0 < tStar ∧ ∀ s₀ ∈ A₂, ∃ k ≤ tStar,
    ∃ c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M,
      (∀ t s u, (SimpleGraph.toroidalGridGraph N M).Adj u (c t s u)) ∧
      Nat.rec s₀ (fun t s ↦ fixedCegStep pm F s (c t s)) k ∈ A₁

/-- Definitional unfolding of `FiniteTimeReachable`. -/
theorem finiteTimeReachable_def (pm : PayoffMatrix) {N M : ℕ} (F : Finset (Fin N × Fin M))
    (A₁ A₂ : Set (StrategyConfig N M)) :
    FiniteTimeReachable pm F A₁ A₂ ↔
      ∃ tStar : ℕ, 0 < tStar ∧ ∀ s₀ ∈ A₂, ∃ k ≤ tStar,
        ∃ c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M,
          (∀ t s u, (SimpleGraph.toroidalGridGraph N M).Adj u (c t s u)) ∧
          Nat.rec s₀ (fun t s ↦ fixedCegStep pm F s (c t s)) k ∈ A₁ := by rfl

/-- Deterministic $F$-CEG state trajectory starting at `s₀` under feedback control `c`. -/
noncomputable def cegTraj (pm : PayoffMatrix) {N M : ℕ} (F : Finset (Fin N × Fin M))
    (s₀ : StrategyConfig N M)
    (c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M) : ℕ → StrategyConfig N M
  | 0 => s₀
  | n + 1 => fixedCegStep pm F (cegTraj pm F s₀ c n) (c n (cegTraj pm F s₀ c n))

/-- Initial state of `cegTraj` at time `0`. -/
@[simp, grind =] theorem cegTraj_zero (pm : PayoffMatrix) {N M : ℕ} (F : Finset (Fin N × Fin M))
    (s₀ : StrategyConfig N M) (c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M) :
    cegTraj pm F s₀ c 0 = s₀ := by rfl

/-- One-step recursion of `cegTraj` at time `n + 1`. -/
@[simp, grind =] theorem cegTraj_succ (pm : PayoffMatrix) {N M : ℕ} (F : Finset (Fin N × Fin M))
    (s₀ : StrategyConfig N M) (c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M)
    (n : ℕ) : cegTraj pm F s₀ c (n + 1) =
      fixedCegStep pm F (cegTraj pm F s₀ c n) (c n (cegTraj pm F s₀ c n)) := by rfl

/-- Equivalence between `cegTraj` and `Nat.rec`. -/
theorem cegTraj_eq_rec (pm : PayoffMatrix) {N M : ℕ} (F : Finset (Fin N × Fin M))
    (s₀ : StrategyConfig N M) (c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M)
    (n : ℕ) : cegTraj pm F s₀ c n = Nat.rec s₀ (fun t s ↦ fixedCegStep pm F s (c t s)) n := by
  induction n with | zero => rfl | succ n ih => simp only [cegTraj, ih]

/-- Congruence of `cegTraj` when two control sequences agree on `[0, n)`. -/
theorem cegTraj_congr {pm : PayoffMatrix} {N M : ℕ} {F : Finset (Fin N × Fin M)}
    {s₀ : StrategyConfig N M} {c₁ c₂ : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M}
    (n : ℕ) (hc : ∀ t < n, c₁ t = c₂ t) : cegTraj pm F s₀ c₁ n = cegTraj pm F s₀ c₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cegTraj]; rw [ih fun t ht ↦ hc t (Nat.lt_succ_of_lt ht), hc n (Nat.lt_succ_self n)]

/-- Time-shift decomposition of `cegTraj` at step `k + m`. -/
theorem cegTraj_add {pm : PayoffMatrix} {N M : ℕ} {F : Finset (Fin N × Fin M)}
    (s₀ : StrategyConfig N M) (c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M)
    (k m : ℕ) : cegTraj pm F s₀ c (k + m) =
      cegTraj pm F (cegTraj pm F s₀ c k) (fun t s ↦ c (k + t) s) m := by
  induction m with | zero => rfl | succ m ih => rw [← Nat.add_assoc]; simp only [cegTraj, ih]

/-- Characterization of `FiniteTimeReachable` via open-loop time-indexed neighbor control
sequences `c : ℕ → Fin N × Fin M → Fin N × Fin M`. -/
theorem finiteTimeReachable_iff_openLoop (pm : PayoffMatrix) {N M : ℕ}
    (F : Finset (Fin N × Fin M)) (A₁ A₂ : Set (StrategyConfig N M)) :
    FiniteTimeReachable pm F A₁ A₂ ↔
      ∃ tStar : ℕ, 0 < tStar ∧ ∀ s₀ ∈ A₂, ∃ k ≤ tStar,
        ∃ c : ℕ → Fin N × Fin M → Fin N × Fin M,
          (∀ t u, (SimpleGraph.toroidalGridGraph N M).Adj u (c t u)) ∧
          Nat.rec s₀ (fun t s ↦ fixedCegStep pm F s (c t)) k ∈ A₁ := by
  rw [finiteTimeReachable_def]; constructor
  · rintro ⟨tStar, htStar, h⟩; refine ⟨tStar, htStar, fun s₀ hs₀ ↦ ?_⟩
    obtain ⟨k, hk, c_fb, hc_adj, hk_mem⟩ := h s₀ hs₀
    let c : ℕ → Fin N × Fin M → Fin N × Fin M := fun t u ↦ c_fb t (cegTraj pm F s₀ c_fb t) u
    have hrec : ∀ n, Nat.rec s₀ (fun t s ↦ fixedCegStep pm F s (c t)) n =
        cegTraj pm F s₀ c_fb n := fun n ↦ by
      induction n with | zero => rfl | succ n ih => exact congrArg (fixedCegStep pm F · (c n)) ih
    refine ⟨k, hk, c, fun t u ↦ hc_adj t (cegTraj pm F s₀ c_fb t) u, ?_⟩
    rwa [hrec k, cegTraj_eq_rec]
  · rintro ⟨tStar, htStar, h⟩; refine ⟨tStar, htStar, fun s₀ hs₀ ↦ ?_⟩
    obtain ⟨k, hk, c_ol, hc_adj, hk_mem⟩ := h s₀ hs₀
    exact ⟨k, hk, fun t _ u ↦ c_ol t u, fun t _ u ↦ hc_adj t u, hk_mem⟩

/-- Transport of `FiniteTimeReachable` across a toroidal grid graph isomorphism. -/
theorem finiteTimeReachable_map_iso (pm : PayoffMatrix) {N M N' M' : ℕ}
    (φ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M')
    (F : Finset (Fin N × Fin M))
    {A₁ A₂ : Set (StrategyConfig N M)} {A₁' A₂' : Set (StrategyConfig N' M')}
    (hA₁ : ∀ S, S ∈ A₁ → S ∘ φ.symm ∈ A₁') (hA₂ : ∀ S', S' ∈ A₂' → S' ∘ φ ∈ A₂)
    (hreach : FiniteTimeReachable pm F A₁ A₂) :
    FiniteTimeReachable pm (F.map φ.toEquiv.toEmbedding) A₁' A₂' := by
  obtain ⟨tStar, htStar, h⟩ := hreach; refine ⟨tStar, htStar, fun s₀' hs₀' ↦ ?_⟩
  obtain ⟨k, hk, c, hc_adj, hk_mem⟩ := h (s₀' ∘ φ) (hA₂ s₀' hs₀')
  let c' : ℕ → StrategyConfig N' M' → Fin N' × Fin M' → Fin N' × Fin M' :=
    fun t s' u' ↦ φ (c t (s' ∘ φ) (φ.symm u'))
  have hc'_adj : ∀ t s' u', (SimpleGraph.toroidalGridGraph N' M').Adj u' (c' t s' u') :=
    fun t s' u' ↦ by
      simpa [φ.apply_symm_apply] using φ.map_rel_iff.mpr (hc_adj t (s' ∘ φ) (φ.symm u'))
  have htraj : ∀ t, cegTraj pm (F.map φ.toEquiv.toEmbedding) s₀' c' t =
      (cegTraj pm F (s₀' ∘ φ) c t) ∘ φ.symm := fun t ↦ by
    induction t with
    | zero => funext u'; simp [cegTraj]
    | succ t ih =>
      simp only [cegTraj, ih]
      have hcomp_id : ((cegTraj pm F (s₀' ∘ φ) c t) ∘ φ.symm) ∘ φ =
          cegTraj pm F (s₀' ∘ φ) c t := by funext u; simp
      have hc'_eq : c' t ((cegTraj pm F (s₀' ∘ φ) c t) ∘ φ.symm) =
          fun u' ↦ φ (c t (cegTraj pm F (s₀' ∘ φ) c t) (φ.symm u')) := by
        funext u'; simp only [c', hcomp_id]
      rw [hc'_eq]; exact fixedCegStep_map_iso pm φ F _ _
  refine ⟨k, hk, c', hc'_adj, ?_⟩
  rw [← cegTraj_eq_rec, htraj k, cegTraj_eq_rec]; exact hA₁ _ hk_mem

/-- Transitivity of `FiniteTimeReachable`. -/
theorem finiteTimeReachable_trans (pm : PayoffMatrix) {N M : ℕ} (F : Finset (Fin N × Fin M))
    {A₁ A₂ A₃ : Set (StrategyConfig N M)}
    (h₁₂ : FiniteTimeReachable pm F A₁ A₂) (h₂₃ : FiniteTimeReachable pm F A₂ A₃) :
    FiniteTimeReachable pm F A₁ A₃ := by
  obtain ⟨t₁, ht₁, hreach₁⟩ := h₁₂; obtain ⟨t₂, ht₂, hreach₂⟩ := h₂₃
  refine ⟨t₁ + t₂, Nat.add_pos_left ht₁ t₂, fun s₀ hs₀ ↦ ?_⟩
  obtain ⟨k₂, hk₂, c₂, hc₂_adj, hk₂_mem⟩ := hreach₂ s₀ hs₀; rw [← cegTraj_eq_rec] at hk₂_mem
  let s₁ := cegTraj pm F s₀ c₂ k₂
  obtain ⟨k₁, hk₁, c₁, hc₁_adj, hk₁_mem⟩ := hreach₁ s₁ hk₂_mem; rw [← cegTraj_eq_rec] at hk₁_mem
  let c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M :=
    fun t s u ↦ if t < k₂ then c₂ t s u else c₁ (t - k₂) s u
  have hc_adj : ∀ t s u, (SimpleGraph.toroidalGridGraph N M).Adj u (c t s u) := fun t s u ↦ by
    dsimp only [c]; split_ifs <;> [exact hc₂_adj t s u; exact hc₁_adj (t - k₂) s u]
  have hpref : cegTraj pm F s₀ c k₂ = s₁ :=
    cegTraj_congr k₂ fun t ht ↦ by funext s u; simp [c, ht]
  have hsuff : cegTraj pm F s₀ c (k₂ + k₁) = cegTraj pm F s₁ c₁ k₁ := by
    rw [cegTraj_add, hpref]; refine cegTraj_congr k₁ fun t _ ↦ ?_
    funext s u; have hnot : ¬ k₂ + t < k₂ := by omega
    simp [c, hnot]
  refine ⟨k₂ + k₁, by omega, c, hc_adj, ?_⟩; rw [← cegTraj_eq_rec, hsuff]; exact hk₁_mem

end ControllableGame

/-! ### 4. Stochastic Imitation Rule, Markov Kernel, and Trajectory Laws -/

section StochasticDefs

/-- Stochastic imitation rule on an $N \times M$ toroidal grid with payoff matrix `payoff`,
imitation lower bound `delta > 0`, and pairwise imitation probability `prob t s u v ∈ [0, 1]`
when vertex `u` compares against neighbor `v` at time `t` in configuration `s`. -/
@[ext]
structure ImitationRule (N M : ℕ) where
  /-- Underlying two-player symmetric payoff matrix. -/
  payoff : PayoffMatrix
  /-- Uniform positive lower bound on the imitation probability when a neighbor has strictly higher
  payoff. -/
  delta : ℝ
  /-- Positivity of `delta`. -/
  deltaPos : 0 < delta
  /-- Imitation probability `prob t s u v` that vertex `u` adopts `s v` upon sampling neighbor `v`
  at time `t` in configuration `s` when `payoff s u < payoff s v`. -/
  prob : ℕ → StrategyConfig N M → (Fin N × Fin M) → (Fin N × Fin M) → ℝ
  /-- Nonnegativity of `prob`. -/
  nonneg : ∀ t s u v, 0 ≤ prob t s u v
  /-- Upper bound `prob ≤ 1`. -/
  leOne : ∀ t s u v, prob t s u v ≤ 1
  /-- Uniform lower bound `delta ≤ prob t s u v` whenever `u ~ v` and `v` has strictly higher
  payoff than `u`. -/
  imitateLowerBound : ∀ t s u v,
    (SimpleGraph.toroidalGridGraph N M).Adj u v →
    Papers.arxiv_2306_16628.payoff payoff s u <
      Papers.arxiv_2306_16628.payoff payoff s v →
    delta ≤ prob t s u v

/-- Pairwise imitation transition weight for vertex `u` sampling neighbor `v` in configuration `s`
at time `t` under `rule`, evaluated at candidate next strategy `strat`. -/
noncomputable def pairImitateWeight {N M : ℕ} (rule : ImitationRule N M)
    (t : ℕ) (s : StrategyConfig N M) (u v : Fin N × Fin M) (strat : Strategy) : ℝ≥0∞ :=
  if payoff rule.payoff s u < payoff rule.payoff s v then
    (if strat = s v then ENNReal.ofReal (rule.prob t s u v) else 0) +
      (if strat = s u then ENNReal.ofReal (1 - rule.prob t s u v) else 0)
  else if strat = s u then 1 else 0

/-- Definitional unfolding of `pairImitateWeight`. -/
theorem pairImitateWeight_def {N M : ℕ} (rule : ImitationRule N M)
    (t : ℕ) (s : StrategyConfig N M) (u v : Fin N × Fin M) (strat : Strategy) :
    pairImitateWeight rule t s u v strat =
      if payoff rule.payoff s u < payoff rule.payoff s v then
        (if strat = s v then ENNReal.ofReal (rule.prob t s u v) else 0) +
          (if strat = s u then ENNReal.ofReal (1 - rule.prob t s u v) else 0)
      else if strat = s u then 1 else 0 := by rfl

private lemma sum_strategy_eq_add (f : Strategy → ℝ≥0∞) :
    ∑ strat : Strategy, f strat = f Strategy.C + f Strategy.D :=
  Fintype.sum_eq_add Strategy.C Strategy.D Strategy.noConfusion
    (fun x ⟨hC, hD⟩ ↦ by cases x <;> contradiction)

/-- The pairwise imitation weights over `Strategy.C` and `Strategy.D` sum to `1`. -/
@[simp, grind =] theorem sum_pairImitateWeight {N M : ℕ} (rule : ImitationRule N M)
    (t : ℕ) (s : StrategyConfig N M) (u v : Fin N × Fin M) :
    ∑ strat : Strategy, pairImitateWeight rule t s u v strat = 1 := by
  rw [sum_strategy_eq_add]
  by_cases hlt : payoff rule.payoff s u < payoff rule.payoff s v
  · simp only [pairImitateWeight, ite_eq_left hlt]
    have hadd : ENNReal.ofReal (rule.prob t s u v) + ENNReal.ofReal (1 - rule.prob t s u v) = 1 :=
      by rw [← ENNReal.ofReal_add (rule.nonneg t s u v) (sub_nonneg.mpr (rule.leOne t s u v)),
        add_sub_cancel, ENNReal.ofReal_one]
    cases hsu : s u <;> cases hsv : s v <;> simp [hadd, add_comm]
  · simp only [pairImitateWeight, ite_eq_right hlt]; cases hsu : s u <;> simp

/-- Single-vertex one-step transition probability mass at vertex `u` in configuration `s` at time
`t` under the $F$-controlled stochastic imitation rule `rule`. -/
noncomputable def segNodeProb {N M : ℕ} (rule : ImitationRule N M)
    (F : Finset (Fin N × Fin M)) (t : ℕ) (s : StrategyConfig N M)
    (u : Fin N × Fin M) (strat : Strategy) : ℝ≥0∞ :=
  if u ∈ F then if strat = s u then 1 else 0
  else (∑ v ∈ (SimpleGraph.toroidalGridGraph N M).neighborFinset u,
      pairImitateWeight rule t s u v strat) / 4

/-- Definitional unfolding of `segNodeProb`. -/
theorem segNodeProb_def {N M : ℕ} (rule : ImitationRule N M)
    (F : Finset (Fin N × Fin M)) (t : ℕ) (s : StrategyConfig N M)
    (u : Fin N × Fin M) (strat : Strategy) :
    segNodeProb rule F t s u strat =
      if u ∈ F then if strat = s u then 1 else 0
      else (∑ v ∈ (SimpleGraph.toroidalGridGraph N M).neighborFinset u,
          pairImitateWeight rule t s u v strat) / 4 := by rfl

/-- Evaluation of `segNodeProb` on a fixed vertex `u ∈ F`. -/
@[simp, grind =] theorem segNodeProb_of_mem {N M : ℕ} (rule : ImitationRule N M)
    {F : Finset (Fin N × Fin M)} {u : Fin N × Fin M} (hu : u ∈ F)
    (t : ℕ) (s : StrategyConfig N M) (strat : Strategy) :
    segNodeProb rule F t s u strat = if strat = s u then 1 else 0 := by
  rw [segNodeProb_def, ite_eq_left hu]

/-- Single-vertex transition probabilities sum to `1` over `Strategy`. -/
theorem sum_segNodeProb {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M))
    (t : ℕ) (s : StrategyConfig N M) (u : Fin N × Fin M) :
    ∑ strat : Strategy, segNodeProb rule F t s u strat = 1 := by
  by_cases hu : u ∈ F
  · simp only [segNodeProb_of_mem rule hu, sum_strategy_eq_add]; cases hsu : s u <;> simp
  · simp only [segNodeProb_def, ite_eq_right hu, ← ENNReal.sum_div]; rw [Finset.sum_comm]
    simp only [sum_pairImitateWeight, Finset.sum_const, nsmul_one,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.toroidalGridGraph_degree hN hM u]
    exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Product transition weights over all grid configurations sum to `1`. -/
theorem sum_config_segNodeProb {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M))
    (t : ℕ) (s : StrategyConfig N M) :
    ∑ s' : StrategyConfig N M, ∏ u : Fin N × Fin M, segNodeProb rule F t s u (s' u) = 1 := by
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  simp only [sum_segNodeProb rule hN hM F t s, Finset.prod_const_one]

/-- One-step Markov kernel of the $F$-controlled stochastic evolutionary game ($F$-SEG) on an
$N \times M$ toroidal grid ($N, M \ge 3$): vertices in `F` retain their strategies, while each
vertex `u ∉ F` independently chooses a uniform random neighbor and imitates its strategy with
probability `rule.prob t s u v` whenever that neighbor achieves strictly higher payoff. -/
noncomputable def fixedSegKernel {N M : ℕ} (rule : ImitationRule N M) (hN : 3 ≤ N)
    (hM : 3 ≤ M) (F : Finset (Fin N × Fin M)) (t : ℕ) :
    ProbabilityTheory.Kernel (StrategyConfig N M) (StrategyConfig N M) :=
  ProbabilityTheory.Kernel.ofPMF fun s ↦
    PMF.ofFintype (fun s' ↦ ∏ u : Fin N × Fin M, segNodeProb rule F t s u (s' u))
      (sum_config_segNodeProb rule hN hM F t s)

/-- `fixedSegKernel` is a Markov kernel at every time `t`. -/
instance instIsMarkovKernelFixedSegKernel {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M)) (t : ℕ) :
    ProbabilityTheory.IsMarkovKernel (fixedSegKernel rule hN hM F t) := by
  rw [fixedSegKernel]; infer_instance

/-- Evaluation of `fixedSegKernel` on a set `B` as a finite indicator sum over configurations. -/
theorem fixedSegKernel_apply {N M : ℕ} (rule : ImitationRule N M) (hN : 3 ≤ N)
    (hM : 3 ≤ M) (F : Finset (Fin N × Fin M)) (t : ℕ)
    (s : StrategyConfig N M) (B : Set (StrategyConfig N M)) :
    fixedSegKernel rule hN hM F t s B =
      ∑ s' : StrategyConfig N M,
        B.indicator (fun s' ↦ ∏ u : Fin N × Fin M, segNodeProb rule F t s u (s' u)) s' := by
  rw [fixedSegKernel, ProbabilityTheory.Kernel.ofPMF_apply, PMF.toMeasure_apply_fintype]
  simp only [Set.indicator, PMF.ofFintype_apply]

/-- Singleton transition mass of `fixedSegKernel` factors as the product over grid vertices. -/
@[simp, grind =] theorem fixedSegKernel_apply_singleton {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M))
    (t : ℕ) (s s' : StrategyConfig N M) :
    fixedSegKernel rule hN hM F t s {s'} =
      ∏ u : Fin N × Fin M, segNodeProb rule F t s u (s' u) := by
  rw [fixedSegKernel, ProbabilityTheory.Kernel.ofPMF_apply_singleton, PMF.ofFintype_apply]

/-- One-step Markov kernel of the uncontrolled stochastic evolutionary game (SEG). -/
noncomputable abbrev segKernel {N M : ℕ} (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M) :
    ℕ → ProbabilityTheory.Kernel (StrategyConfig N M) (StrategyConfig N M) :=
  fixedSegKernel rule hN hM ∅

/-- Definitional unfolding of `segKernel`. -/
theorem segKernel_def {N M : ℕ} (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M) :
    segKernel rule hN hM = fixedSegKernel rule hN hM ∅ := by rfl

/-- Pointwise evaluation of `segKernel`. -/
@[simp, grind =] theorem segKernel_apply {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (t : ℕ) : segKernel rule hN hM t = fixedSegKernel rule hN hM ∅ t := by
  rfl

/-- Canonical Ionescu–Tulcea trajectory measure for $F$-SEG with initial distribution `μ₀`. -/
noncomputable def fixedSegTrajMeasure {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M))
    (μ₀ : Measure (StrategyConfig N M)) : Measure (ℕ → StrategyConfig N M) :=
  ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ StrategyConfig N M) μ₀
    (ProbabilityTheory.Kernel.markovStepKernel (fixedSegKernel rule hN hM F))

/-- Definitional unfolding of `fixedSegTrajMeasure`. -/
theorem fixedSegTrajMeasure_def {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M))
    (μ₀ : Measure (StrategyConfig N M)) :
    fixedSegTrajMeasure rule hN hM F μ₀ =
      ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ StrategyConfig N M) μ₀
        (ProbabilityTheory.Kernel.markovStepKernel (fixedSegKernel rule hN hM F)) := by rfl

/-- `fixedSegTrajMeasure` is a probability measure whenever `μ₀` is a probability measure. -/
instance instIsProbabilityMeasureFixedSegTrajMeasure {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M))
    (μ₀ : Measure (StrategyConfig N M)) [IsProbabilityMeasure μ₀] :
    IsProbabilityMeasure (fixedSegTrajMeasure rule hN hM F μ₀) := by
  rw [fixedSegTrajMeasure_def]; infer_instance

/-- Canonical Ionescu–Tulcea trajectory measure for SEG with initial distribution `μ₀`. -/
noncomputable abbrev segTrajMeasure {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (μ₀ : Measure (StrategyConfig N M)) :
    Measure (ℕ → StrategyConfig N M) := fixedSegTrajMeasure rule hN hM ∅ μ₀

/-- Definitional unfolding of `segTrajMeasure`. -/
theorem segTrajMeasure_def {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (μ₀ : Measure (StrategyConfig N M)) :
    segTrajMeasure rule hN hM μ₀ = fixedSegTrajMeasure rule hN hM ∅ μ₀ := by rfl

/-- Equivalence between `segTrajMeasure` and `fixedSegTrajMeasure` on `∅`. -/
@[simp, grind =] theorem segTrajMeasure_eq {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (μ₀ : Measure (StrategyConfig N M)) :
    segTrajMeasure rule hN hM μ₀ = fixedSegTrajMeasure rule hN hM ∅ μ₀ := by rfl

end StochasticDefs

end Papers.arxiv_2306_16628
