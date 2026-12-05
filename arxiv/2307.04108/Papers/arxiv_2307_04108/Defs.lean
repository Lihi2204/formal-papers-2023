module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoav Kolumbus, Menahem Levy, Noam Nisan,
   "Asynchronous Proportional Response Dynamics in Markets with Adversarial Scheduling",
   arXiv:2307.04108 (v1), https://arxiv.org/abs/2307.04108. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.PotentialGame
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Positivity

/-!
# Linear Fisher Markets, Trading Post Mechanism, and Associated Game Definitions

This module defines the foundational objects for Kolumbus, Levy, and Nisan (`arXiv:2307.04108v1`):
- `LinearFisherMarket`: finite buyers `B` and goods `G` with budgets `B i > 0`, normalized
  valuations `a i j ≥ 0` (`∑ j, a i j = 1`), and every good desired by at least one buyer.
- Market equilibrium (`IsMarketEquilibrium`, `IsMarketEquilibriumBid`) and bang-per-buck / NSW /
  Pareto properties.
- Trading post mechanism (`marketPrice`, `prePrice`, `tradingPostAlloc`, `buyerUtility`), feasible
  bid simplexes (`bidSet`, `effectiveBidSet`), and proportional response updates (`prdPlayerBid`,
  `prdStep`, `prdTrajectory`, `IsTLive`).
- The associated game utilities `associatedUtility` ($\tilde{u}_i$) and `logPriceUtility` ($u'_i$),
  exact potential `potentialPhi` ($\Phi$), genericity (`IsGeneric`), and bipartite support graph
  `bidGraph`.

## Source correspondence

- `\label{sec:model}`, `\label{def:ME}`: `LinearFisherMarket`, `IsMarketEquilibrium`,
  `marketPrice`, `tradingPostAlloc`, `buyerUtility`, `bidSet`, `effectiveBidSet`,
  `IsMarketEquilibriumBid`, `prdStep`, `prdTrajectory`.
- `\label{sec:associated-game}`: `associatedUtility`, `logPriceUtility`, `potentialPhi`.
- `\label{sec:generic-markets}`: `IsGeneric`, `bidGraph`.
- `\label{sec:convergence}`: `stableSet`, `IsTLive`.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for downstream theorem/proof notes.
-/

@[expose] public section

namespace Papers.arxiv_2307_04108

open Finset

/-! ### 1. Linear Fisher Market and Equilibria -/

/-- A linear Fisher market with finite buyer type `B` and good type `G`, strictly positive buyer
budgets `budget i > 0`, nonnegative valuations `val i j ≥ 0` normalized so `∑ j, val i j = 1`,
and every good desired by at least one buyer (`∃ i, 0 < val i j`). -/
@[ext]
structure LinearFisherMarket (B G : Type*) [Fintype B] [Fintype G] where
  /-- Buyer budgets. -/
  budget : B → ℝ
  /-- Buyer valuations for goods. -/
  val : B → G → ℝ
  /-- Every buyer has a strictly positive budget. -/
  budget_pos : ∀ i, 0 < budget i
  /-- Valuations are nonnegative. -/
  val_nonneg : ∀ i j, 0 ≤ val i j
  /-- Each buyer's valuations sum to `1`. -/
  val_sum_eq_one : ∀ i, ∑ j, val i j = 1
  /-- Every good is positively valued by at least one buyer. -/
  good_desired : ∀ j, ∃ i, 0 < val i j

attribute [simp] LinearFisherMarket.val_sum_eq_one

section BasicMarket

variable {B G : Type*} [Fintype B] [Fintype G]

/-- Total market budget `∑ i, M.budget i`. -/
def totalBudget (M : LinearFisherMarket B G) : ℝ := ∑ i, M.budget i

theorem totalBudget_def (M : LinearFisherMarket B G) : totalBudget M = ∑ i, M.budget i := rfl

lemma totalBudget_pos (M : LinearFisherMarket B G) [Nonempty B] : 0 < totalBudget M :=
  Finset.sum_pos (fun i _ ↦ M.budget_pos i) Finset.univ_nonempty

/-- Linear utility of buyer `i` from allocation bundle `x : G → ℝ`. -/
def bundleUtility (M : LinearFisherMarket B G) (i : B) (x : G → ℝ) : ℝ := ∑ j, M.val i j * x j

theorem bundleUtility_def (M : LinearFisherMarket B G) (i : B) (x : G → ℝ) :
    bundleUtility M i x = ∑ j, M.val i j * x j := rfl

/-- Competitive (Market) Equilibrium: an allocation matrix `X` (`0 ≤ X i j`)
and price vector `p` (`0 ≤ p j`) satisfying market clearing (`∑ i, X i j = 1`), budget feasibility
(`∑ j, X i j * p j ≤ M.budget i`), and utility maximization among all nonnegative bundles `y`
satisfying `∑ j, y j * p j ≤ M.budget i`. -/
def IsMarketEquilibrium (M : LinearFisherMarket B G) (X : B → G → ℝ) (p : G → ℝ) : Prop :=
  (∀ i j, 0 ≤ X i j) ∧
  (∀ j, 0 ≤ p j) ∧
  (∀ j, ∑ i, X i j = 1) ∧
  (∀ i, ∑ j, X i j * p j ≤ M.budget i) ∧
  (∀ i, ∀ y : G → ℝ, (∀ j, 0 ≤ y j) → (∑ j, y j * p j ≤ M.budget i) →
    bundleUtility M i y ≤ bundleUtility M i (X i))

theorem isMarketEquilibrium_def (M : LinearFisherMarket B G) (X : B → G → ℝ) (p : G → ℝ) :
    IsMarketEquilibrium M X p =
      ((∀ i j, 0 ≤ X i j) ∧ (∀ j, 0 ≤ p j) ∧ (∀ j, ∑ i, X i j = 1) ∧
        (∀ i, ∑ j, X i j * p j ≤ M.budget i) ∧
        (∀ i, ∀ y : G → ℝ, (∀ j, 0 ≤ y j) → (∑ j, y j * p j ≤ M.budget i) →
          bundleUtility M i y ≤ bundleUtility M i (X i))) := rfl

@[grind =]
theorem isMarketEquilibrium_iff {M : LinearFisherMarket B G} {X : B → G → ℝ} {p : G → ℝ} :
    IsMarketEquilibrium M X p ↔
      (∀ i j, 0 ≤ X i j) ∧ (∀ j, 0 ≤ p j) ∧ (∀ j, ∑ i, X i j = 1) ∧
        (∀ i, ∑ j, X i j * p j ≤ M.budget i) ∧
        (∀ i, ∀ y : G → ℝ, (∀ j, 0 ≤ y j) → (∑ j, y j * p j ≤ M.budget i) →
          bundleUtility M i y ≤ bundleUtility M i (X i)) := Iff.rfl

/-- Nash social welfare `∏ i, (bundleUtility M i (X i)) ^ (M.budget i)`. -/
noncomputable def nashSocialWelfare (M : LinearFisherMarket B G) (X : B → G → ℝ) : ℝ :=
  ∏ i, (bundleUtility M i (X i)) ^ (M.budget i)

theorem nashSocialWelfare_def (M : LinearFisherMarket B G) (X : B → G → ℝ) :
    nashSocialWelfare M X = ∏ i, (bundleUtility M i (X i)) ^ (M.budget i) := rfl

/-- Pareto efficiency of a nonnegative clearing allocation `X`. -/
def IsParetoEfficient (M : LinearFisherMarket B G) (X : B → G → ℝ) : Prop :=
  (∀ i j, 0 ≤ X i j) ∧ (∀ j, ∑ i, X i j = 1) ∧
    ¬ ∃ Y : B → G → ℝ, (∀ i j, 0 ≤ Y i j) ∧ (∀ j, ∑ i, Y i j = 1) ∧
      (∀ i, bundleUtility M i (X i) ≤ bundleUtility M i (Y i)) ∧
      (∃ i, bundleUtility M i (X i) < bundleUtility M i (Y i))

theorem isParetoEfficient_def (M : LinearFisherMarket B G) (X : B → G → ℝ) :
    IsParetoEfficient M X =
      ((∀ i j, 0 ≤ X i j) ∧ (∀ j, ∑ i, X i j = 1) ∧
        ¬ ∃ Y : B → G → ℝ, (∀ i j, 0 ≤ Y i j) ∧ (∀ j, ∑ i, Y i j = 1) ∧
          (∀ i, bundleUtility M i (X i) ≤ bundleUtility M i (Y i)) ∧
          (∃ i, bundleUtility M i (X i) < bundleUtility M i (Y i))) := rfl

/-! ### 2. Trading Post Mechanism, Strategy Simplices, and Equilibrium Bids -/

/-- Feasible bid simplex `S_i = {b_i ≥ 0 | ∑ j, b_i j = M.budget i}`. -/
def bidSet (M : LinearFisherMarket B G) (i : B) : Set (G → ℝ) :=
  {b_i | (∀ j, 0 ≤ b_i j) ∧ ∑ j, b_i j = M.budget i}

theorem bidSet_def (M : LinearFisherMarket B G) (i : B) :
    bidSet M i = {b_i | (∀ j, 0 ≤ b_i j) ∧ ∑ j, b_i j = M.budget i} := rfl

@[simp, grind =]
theorem mem_bidSet_iff {M : LinearFisherMarket B G} {i : B} {b_i : G → ℝ} :
    b_i ∈ bidSet M i ↔ (∀ j, 0 ≤ b_i j) ∧ ∑ j, b_i j = M.budget i := Iff.rfl

/-- Effective bid simplex `S_i^+ = {b_i ∈ S_i | ∀ j, M.val i j = 0 → b_i j = 0}`, which agrees
with `bidSet M i` whenever all valuations are strictly positive. -/
def effectiveBidSet (M : LinearFisherMarket B G) (i : B) : Set (G → ℝ) :=
  {b_i | (∀ j, 0 ≤ b_i j) ∧ (∑ j, b_i j = M.budget i) ∧
    (∀ j, M.val i j = 0 → b_i j = 0)}

theorem effectiveBidSet_def (M : LinearFisherMarket B G) (i : B) :
    effectiveBidSet M i =
      {b_i | (∀ j, 0 ≤ b_i j) ∧ (∑ j, b_i j = M.budget i) ∧
        (∀ j, M.val i j = 0 → b_i j = 0)} := rfl

@[simp, grind =]
theorem mem_effectiveBidSet_iff {M : LinearFisherMarket B G} {i : B} {b_i : G → ℝ} :
    b_i ∈ effectiveBidSet M i ↔
      (∀ j, 0 ≤ b_i j) ∧ (∑ j, b_i j = M.budget i) ∧ (∀ j, M.val i j = 0 → b_i j = 0) :=
  Iff.rfl

lemma effectiveBidSet_subset_bidSet (M : LinearFisherMarket B G) (i : B) :
    effectiveBidSet M i ⊆ bidSet M i :=
  fun _ h ↦ ⟨h.1, h.2.1⟩

lemma effectiveBidSet_eq_bidSet_of_pos (M : LinearFisherMarket B G) (hpos : ∀ i j, 0 < M.val i j)
    (i : B) :
    effectiveBidSet M i = bidSet M i := by
  ext b_i
  simp only [mem_effectiveBidSet_iff, mem_bidSet_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, fun j hj ↦ absurd hj (hpos i j).ne'⟩⟩

/-- Product bid profile set `S = ∏ i, S_i`. -/
def bidProfileSet (M : LinearFisherMarket B G) : Set (B → G → ℝ) := Set.pi Set.univ (bidSet M)

/-- Product effective bid profile set `S^+ = ∏ i, S_i^+`. -/
def effectiveBidProfileSet (M : LinearFisherMarket B G) : Set (B → G → ℝ) :=
  Set.pi Set.univ (effectiveBidSet M)

@[simp]
theorem mem_bidProfileSet_iff {M : LinearFisherMarket B G} {b : B → G → ℝ} :
    b ∈ bidProfileSet M ↔ ∀ i, b i ∈ bidSet M i := by
  simp [bidProfileSet]

@[simp]
theorem mem_effectiveBidProfileSet_iff {M : LinearFisherMarket B G} {b : B → G → ℝ} :
    b ∈ effectiveBidProfileSet M ↔ ∀ i, b i ∈ effectiveBidSet M i := by
  simp [effectiveBidProfileSet]

/-- Good prices induced by bid profile `b`: `p_j(b) = ∑ i, b i j`. -/
def marketPrice (b : B → G → ℝ) (j : G) : ℝ := ∑ i, b i j

omit [Fintype G] in
theorem marketPrice_def (b : B → G → ℝ) : marketPrice b = fun j ↦ ∑ i, b i j := rfl

omit [Fintype G] in
@[simp]
theorem marketPrice_apply (b : B → G → ℝ) (j : G) : marketPrice b j = ∑ i, b i j := rfl

/-- Pre-prices excluding buyer `i`: `θ_{ij}(b_{-i}) = ∑ k ≠ i, b k j`. -/
def prePrice [DecidableEq B] (i : B) (b : B → G → ℝ) (j : G) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, b k j

omit [Fintype G] in
theorem prePrice_def [DecidableEq B] (i : B) (b : B → G → ℝ) (j : G) :
    prePrice i b j = ∑ k ∈ Finset.univ.erase i, b k j := rfl

omit [Fintype G] in
lemma prePrice_add_bid [DecidableEq B] (i : B) (b : B → G → ℝ) (j : G) :
    prePrice i b j + b i j = marketPrice b j := by
  rw [prePrice_def, marketPrice_apply, Finset.sum_erase_add _ _ (Finset.mem_univ i)]

omit [Fintype G] in
lemma prePrice_update_self [DecidableEq B] (i : B) (b : B → G → ℝ) (b_i : G → ℝ) (j : G) :
    prePrice i (Function.update b i b_i) j = prePrice i b j := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact congrFun (Function.update_of_ne (Finset.ne_of_mem_erase hk) b_i b) j

omit [Fintype G] in
lemma marketPrice_update [DecidableEq B] (i : B) (b : B → G → ℝ) (b_i : G → ℝ) (j : G) :
    marketPrice (Function.update b i b_i) j = prePrice i b j + b_i j := by
  rw [← prePrice_add_bid i (Function.update b i b_i) j, prePrice_update_self, Function.update_self]

/-- Trading post proportional allocation: `x_{ij} = b_{ij} / p_j` when `b_{ij} > 0`, else `0`. -/
noncomputable def tradingPostAlloc (b : B → G → ℝ) (i : B) (j : G) : ℝ :=
  if 0 < b i j then b i j / marketPrice b j else 0

omit [Fintype G] in
theorem tradingPostAlloc_def (b : B → G → ℝ) (i : B) (j : G) :
    tradingPostAlloc b i j = if 0 < b i j then b i j / marketPrice b j else 0 := rfl

/-- Buyer `i`'s utility in the Shapley–Shubik market game `G`: `u_i(b) = ∑ j, a_{ij} x_{ij}(b)`. -/
noncomputable def buyerUtility (M : LinearFisherMarket B G) (b : B → G → ℝ) (i : B) : ℝ :=
  bundleUtility M i (tradingPostAlloc b i)

theorem buyerUtility_def (M : LinearFisherMarket B G) (b : B → G → ℝ) (i : B) :
    buyerUtility M b i = bundleUtility M i (tradingPostAlloc b i) := rfl

/-- Bid profile `b` is a market equilibrium bid profile if `b ∈ bidProfileSet M` and
`(tradingPostAlloc b, marketPrice b)` is a market equilibrium. -/
def IsMarketEquilibriumBid (M : LinearFisherMarket B G) (b : B → G → ℝ) : Prop :=
  b ∈ bidProfileSet M ∧ IsMarketEquilibrium M (tradingPostAlloc b) (marketPrice b)

theorem isMarketEquilibriumBid_def (M : LinearFisherMarket B G) (b : B → G → ℝ) :
    IsMarketEquilibriumBid M b =
      (b ∈ bidProfileSet M ∧ IsMarketEquilibrium M (tradingPostAlloc b) (marketPrice b)) := rfl

@[grind =]
theorem isMarketEquilibriumBid_iff {M : LinearFisherMarket B G} {b : B → G → ℝ} :
    IsMarketEquilibriumBid M b ↔
      b ∈ bidProfileSet M ∧ IsMarketEquilibrium M (tradingPostAlloc b) (marketPrice b) := Iff.rfl

/-! ### 3. Associated Game, Potential Function, and Genericity -/

/-- Associated utility of buyer `i`:
`ũ_i(b) = ∑ j, b_{ij} ln(a_{ij}) + ∑ j, p_j(b) (1 - ln(p_j(b)))`.
On `effectiveBidProfileSet`, `a_{ij} = 0` forces `b_{ij} = 0`, so `0 * log 0 = 0`, and
`p_j (1 - log p_j) = p_j + Real.negMulLog p_j` is continuous and strictly concave on `[0, ∞)`. -/
noncomputable def associatedUtility (M : LinearFisherMarket B G) (b : B → G → ℝ) (i : B) : ℝ :=
  (∑ j, b i j * Real.log (M.val i j)) +
    ∑ j, (marketPrice b j + Real.negMulLog (marketPrice b j))

theorem associatedUtility_def (M : LinearFisherMarket B G) (b : B → G → ℝ) (i : B) :
    associatedUtility M b i =
      (∑ j, b i j * Real.log (M.val i j)) +
        ∑ j, (marketPrice b j + Real.negMulLog (marketPrice b j)) := rfl

/-- Auxiliary log-price utility `u'_i(b) = ∑ j, a_{ij} ln(p_j(b))`. -/
noncomputable def logPriceUtility (M : LinearFisherMarket B G) (b : B → G → ℝ) (i : B) : ℝ :=
  ∑ j, M.val i j * Real.log (marketPrice b j)

theorem logPriceUtility_def (M : LinearFisherMarket B G) (b : B → G → ℝ) (i : B) :
    logPriceUtility M b i = ∑ j, M.val i j * Real.log (marketPrice b j) := rfl

/-- Exact potential function `\Phi(b) = ∑ i j, b_{ij} ln(a_{ij}) + ∑ j, p_j (1 - ln p_j)`. -/
noncomputable def potentialPhi (M : LinearFisherMarket B G) (b : B → G → ℝ) : ℝ :=
  (∑ i, ∑ j, b i j * Real.log (M.val i j)) +
    ∑ j, (marketPrice b j + Real.negMulLog (marketPrice b j))

theorem potentialPhi_def (M : LinearFisherMarket B G) (b : B → G → ℝ) :
    potentialPhi M b =
      (∑ i, ∑ j, b i j * Real.log (M.val i j)) +
        ∑ j, (marketPrice b j + Real.negMulLog (marketPrice b j)) := rfl

/-- A Fisher market is generic if the nonzero valuations `(a_{ij})` admit no nontrivial
multiplicative equality: for distinct nonempty subsets `K, K' ⊆ {(i, j) | 0 < a_{ij}}`,
`∏ p ∈ K, a_{p.1, p.2} ≠ ∏ p ∈ K', a_{p.1, p.2}`. -/
def IsGeneric (M : LinearFisherMarket B G) : Prop :=
  ∀ K K' : Finset (B × G), K.Nonempty → K'.Nonempty → K ≠ K' →
    (∀ p ∈ K, 0 < M.val p.1 p.2) → (∀ p ∈ K', 0 < M.val p.1 p.2) →
    ∏ p ∈ K, M.val p.1 p.2 ≠ ∏ p ∈ K', M.val p.1 p.2

theorem isGeneric_def (M : LinearFisherMarket B G) :
    IsGeneric M =
      (∀ K K' : Finset (B × G), K.Nonempty → K'.Nonempty → K ≠ K' →
        (∀ p ∈ K, 0 < M.val p.1 p.2) → (∀ p ∈ K', 0 < M.val p.1 p.2) →
        ∏ p ∈ K, M.val p.1 p.2 ≠ ∏ p ∈ K', M.val p.1 p.2) := rfl

/-- Bipartite support graph `Γ(b)` on `B ⊕ G` with edge `(inl i, inr j)` iff `0 < b i j`. -/
def bidGraph (b : B → G → ℝ) : SimpleGraph (B ⊕ G) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => 0 < b i j
    | Sum.inr j, Sum.inl i => 0 < b i j
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · cases h
    · exact h
    · exact h
    · cases h⟩
  loopless := ⟨fun u h ↦ by cases u <;> cases h⟩

omit [Fintype B] [Fintype G] in
@[simp]
theorem bidGraph_adj_inl_inr (b : B → G → ℝ) (i : B) (j : G) :
    (bidGraph b).Adj (Sum.inl i) (Sum.inr j) ↔ 0 < b i j := Iff.rfl

omit [Fintype B] [Fintype G] in
@[simp]
theorem bidGraph_adj_inr_inl (b : B → G → ℝ) (j : G) (i : B) :
    (bidGraph b).Adj (Sum.inr j) (Sum.inl i) ↔ 0 < b i j := Iff.rfl

omit [Fintype B] [Fintype G] in
@[simp]
theorem not_bidGraph_adj_inl_inl (b : B → G → ℝ) (i k : B) :
    ¬ (bidGraph b).Adj (Sum.inl i) (Sum.inl k) :=
  fun h ↦ by cases h

omit [Fintype B] [Fintype G] in
@[simp]
theorem not_bidGraph_adj_inr_inr (b : B → G → ℝ) (j l : G) :
    ¬ (bidGraph b).Adj (Sum.inr j) (Sum.inr l) :=
  fun h ↦ by cases h

/-! ### 4. Proportional Response Dynamics and Adversarial Activation -/

/-- Single-player proportional response update vector for buyer `i`:
`b'_{ij} = B_i * a_{ij} * x_{ij}(b) / u_i(b)`. -/
noncomputable def prdPlayerBid (M : LinearFisherMarket B G) (b : B → G → ℝ) (i : B) (j : G) :
    ℝ :=
  M.budget i * (M.val i j * tradingPostAlloc b i j) / buyerUtility M b i

theorem prdPlayerBid_def (M : LinearFisherMarket B G) (b : B → G → ℝ) (i : B) (j : G) :
    prdPlayerBid M b i j =
      M.budget i * (M.val i j * tradingPostAlloc b i j) / buyerUtility M b i := rfl

/-- Subset proportional response update `f_v(b)`: players `i ∈ v` update via `prdPlayerBid` and
players `i ∉ v` keep `b i`. -/
noncomputable def prdStep (M : LinearFisherMarket B G) [DecidableEq B] (v : Finset B)
    (b : B → G → ℝ) : B → G → ℝ :=
  fun i ↦ if i ∈ v then prdPlayerBid M b i else b i

theorem prdStep_def (M : LinearFisherMarket B G) [DecidableEq B] (v : Finset B) (b : B → G → ℝ) :
    prdStep M v b = fun i ↦ if i ∈ v then prdPlayerBid M b i else b i := rfl

theorem prdStep_apply_mem (M : LinearFisherMarket B G) [DecidableEq B] {v : Finset B}
    {b : B → G → ℝ} {i : B} (hi : i ∈ v) :
    prdStep M v b i = prdPlayerBid M b i := ite_eq_left_iff.mpr (fun h ↦ absurd hi h)

theorem prdStep_apply_notMem (M : LinearFisherMarket B G) [DecidableEq B] {v : Finset B}
    {b : B → G → ℝ} {i : B} (hi : i ∉ v) :
    prdStep M v b i = b i := ite_eq_right_iff.mpr (fun h ↦ absurd h hi)

/-- Asynchronous PRD trajectory starting at `b₀` under activation schedule `A : ℕ → Finset B`. -/
noncomputable def prdTrajectory (M : LinearFisherMarket B G) [DecidableEq B]
    (A : ℕ → Finset B) (b₀ : B → G → ℝ) : ℕ → B → G → ℝ
  | 0 => b₀
  | t + 1 => prdStep M (A t) (prdTrajectory M A b₀ t)

@[simp]
theorem prdTrajectory_zero (M : LinearFisherMarket B G) [DecidableEq B] (A : ℕ → Finset B)
    (b₀ : B → G → ℝ) :
    prdTrajectory M A b₀ 0 = b₀ := rfl

@[simp]
theorem prdTrajectory_succ (M : LinearFisherMarket B G) [DecidableEq B] (A : ℕ → Finset B)
    (b₀ : B → G → ℝ) (t : ℕ) :
    prdTrajectory M A b₀ (t + 1) = prdStep M (A t) (prdTrajectory M A b₀ t) := rfl

/-- An activation schedule `A : ℕ → Finset B` is `T`-live (`T ≥ 1`) if every buyer is activated
at least once in every window of `T` consecutive steps `[t, t + T)`. -/
def IsTLive {B : Type*} (T : ℕ) (A : ℕ → Finset B) : Prop :=
  0 < T ∧ ∀ (i : B) (t : ℕ), ∃ tStar, t ≤ tStar ∧ tStar < t + T ∧ i ∈ A tStar

omit [Fintype B] [Fintype G] in
theorem isTLive_def (T : ℕ) (A : ℕ → Finset B) :
    IsTLive T A =
      (0 < T ∧ ∀ (i : B) (t : ℕ), ∃ tStar, t ≤ tStar ∧ tStar < t + T ∧ i ∈ A tStar) := rfl

/-- Stable set `S(b)` of buyers for whom a single-player PRD step leaves `b` unchanged. -/
noncomputable def stableSet (M : LinearFisherMarket B G) [DecidableEq B] (b : B → G → ℝ) :
    Finset B := by
  classical
  exact Finset.univ.filter fun i ↦ prdStep M {i} b = b

theorem mem_stableSet_iff (M : LinearFisherMarket B G) [DecidableEq B] {b : B → G → ℝ} {i : B} :
    i ∈ stableSet M b ↔ prdStep M {i} b = b := by
  classical
  simp [stableSet]

/-! ### 5. Basic Equilibrium KKT, Positivity, NSW, and Pareto Facts -/

section BasicProperties

omit [Fintype G] in
lemma tradingPostAlloc_nonneg {b : B → G → ℝ} (hb : ∀ i j, 0 ≤ b i j) (i : B) (j : G) :
    0 ≤ tradingPostAlloc b i j := by
  rw [tradingPostAlloc_def]
  split_ifs with h
  · exact div_nonneg (hb i j) (Finset.sum_nonneg fun k _ ↦ hb k j)
  · exact le_rfl

omit [Fintype G] in
lemma tradingPostAlloc_le_one {b : B → G → ℝ} (hb : ∀ i j, 0 ≤ b i j) (i : B) (j : G) :
    tradingPostAlloc b i j ≤ 1 := by
  rw [tradingPostAlloc_def]
  split_ifs with h
  · have hle : b i j ≤ marketPrice b j :=
      Finset.single_le_sum (fun k _ ↦ hb k j) (Finset.mem_univ i)
    have hp : 0 < marketPrice b j := h.trans_le hle
    exact (div_le_one hp).mpr hle
  · exact zero_le_one

omit [Fintype G] in
lemma sum_tradingPostAlloc_eq_one_of_pos {b : B → G → ℝ} (hb : ∀ i j, 0 ≤ b i j)
    {j : G} (hp : 0 < marketPrice b j) :
    ∑ i, tradingPostAlloc b i j = 1 := by
  have hterm : ∀ i, tradingPostAlloc b i j = b i j / marketPrice b j := fun i ↦ by
    rw [tradingPostAlloc_def]
    split_ifs with hi
    · rfl
    · have hi0 : b i j = 0 := le_antisymm (not_lt.mp hi) (hb i j)
      simp [hi0]
  simp_rw [hterm, ← Finset.sum_div, ← marketPrice_apply, div_self hp.ne']

omit [Fintype G] in
lemma sum_tradingPostAlloc_mul_marketPrice [Fintype G] {b : B → G → ℝ} (hb : ∀ i j, 0 ≤ b i j)
    (i : B) :
    ∑ j, tradingPostAlloc b i j * marketPrice b j = ∑ j, b i j := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tradingPostAlloc_def]
  split_ifs with h
  · have hp : marketPrice b j ≠ 0 :=
      (h.trans_le (Finset.single_le_sum (fun k _ ↦ hb k j) (Finset.mem_univ i))).ne'
    exact div_mul_cancel₀ (b i j) hp
  · have hb0 : b i j = 0 := le_antisymm (not_lt.mp h) (hb i j)
    simp [hb0]

lemma buyerUtility_pos_of_mem_effectiveBidProfileSet (M : LinearFisherMarket B G)
    {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) (i : B) :
    0 < buyerUtility M b i := by
  have hbi := (mem_effectiveBidProfileSet_iff).mp hb i
  have hsum : ∑ j, b i j = M.budget i := hbi.2.1
  have hex : ∃ j, 0 < b i j := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ j, b i j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ le_antisymm (hnone j) (hbi.1 j)
    linarith [M.budget_pos i]
  obtain ⟨j, hj⟩ := hex
  have ha : 0 < M.val i j := by
    by_contra ha0
    have ha_eq : M.val i j = 0 := le_antisymm (not_lt.mp ha0) (M.val_nonneg i j)
    linarith [hbi.2.2 j ha_eq]
  have hp : 0 < marketPrice b j :=
    hj.trans_le (Finset.single_le_sum (fun k _ ↦ ((mem_effectiveBidProfileSet_iff).mp hb k).1 j)
      (Finset.mem_univ i))
  have hx : 0 < tradingPostAlloc b i j := by
    rw [tradingPostAlloc_def, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
    exact div_pos hj hp
  have hterm : 0 < M.val i j * tradingPostAlloc b i j := mul_pos ha hx
  exact hterm.trans_le (Finset.single_le_sum
    (fun k _ ↦ mul_nonneg (M.val_nonneg i k)
      (tradingPostAlloc_nonneg (fun k' j' ↦ ((mem_effectiveBidProfileSet_iff).mp hb k').1 j') i k))
    (Finset.mem_univ j))

lemma buyerUtility_le_one (M : LinearFisherMarket B G) {b : B → G → ℝ} (hb : ∀ i j, 0 ≤ b i j)
    (i : B) :
    buyerUtility M b i ≤ 1 := by
  calc
    buyerUtility M b i = ∑ j, M.val i j * tradingPostAlloc b i j := rfl
    _ ≤ ∑ j, M.val i j * 1 :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (tradingPostAlloc_le_one hb i j) (M.val_nonneg i j)
    _ = 1 := by simp [M.val_sum_eq_one i]

lemma prdPlayerBid_mem_effectiveBidSet (M : LinearFisherMarket B G) {b : B → G → ℝ}
    (hb : b ∈ effectiveBidProfileSet M) (i : B) :
    prdPlayerBid M b i ∈ effectiveBidSet M i := by
  have hb_nn : ∀ k j, 0 ≤ b k j := fun k j ↦ ((mem_effectiveBidProfileSet_iff).mp hb k).1 j
  have hu : 0 < buyerUtility M b i := buyerUtility_pos_of_mem_effectiveBidProfileSet M hb i
  refine ⟨fun j ↦ ?_, ?_, fun j hj ↦ ?_⟩
  · exact div_nonneg (mul_nonneg (M.budget_pos i).le
      (mul_nonneg (M.val_nonneg i j) (tradingPostAlloc_nonneg hb_nn i j))) hu.le
  · simp_rw [prdPlayerBid_def, ← Finset.sum_div, ← Finset.mul_sum]
    change M.budget i * buyerUtility M b i / buyerUtility M b i = M.budget i
    exact mul_div_cancel_right₀ (M.budget i) hu.ne'
  · simp [prdPlayerBid_def, hj]

lemma prdStep_mem_effectiveBidProfileSet (M : LinearFisherMarket B G) [DecidableEq B]
    {v : Finset B} {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) :
    prdStep M v b ∈ effectiveBidProfileSet M := by
  rw [mem_effectiveBidProfileSet_iff]
  intro i
  by_cases hi : i ∈ v
  · rw [prdStep_apply_mem M hi]
    exact prdPlayerBid_mem_effectiveBidSet M hb i
  · rw [prdStep_apply_notMem M hi]
    exact (mem_effectiveBidProfileSet_iff).mp hb i

/-- In any market equilibrium `(X, p)`, every price `p j` is strictly positive, every buyer spends
their full budget `∑ j, X i j * p j = M.budget i`, has strictly positive utility, and satisfies the
bang-per-buck optimality conditions (`a_{ij} / p_j ≤ u_i / B_i`, with equality if `X i j > 0`). -/
theorem IsMarketEquilibrium.pos_price_and_bangPerBuck {M : LinearFisherMarket B G}
    {X : B → G → ℝ} {p : G → ℝ} (hME : IsMarketEquilibrium M X p) :
    (∀ j, 0 < p j) ∧
    (∀ i, ∑ j, X i j * p j = M.budget i) ∧
    (∀ i, 0 < bundleUtility M i (X i)) ∧
    (∀ i j, M.val i j / p j ≤ bundleUtility M i (X i) / M.budget i) ∧
    (∀ i j, 0 < X i j → M.val i j / p j = bundleUtility M i (X i) / M.budget i) := by
  classical
  rcases hME with ⟨hX_nn, hp_nn, hclear, hbud, humax⟩
  have hp_pos : ∀ j, 0 < p j := by
    intro j
    by_contra hp0
    have hp_eq : p j = 0 := le_antisymm (not_lt.mp hp0) (hp_nn j)
    obtain ⟨i, hai⟩ := M.good_desired j
    let y : G → ℝ := fun k ↦ X i k + if k = j then 1 else 0
    have hy_nn : ∀ k, 0 ≤ y k := fun k ↦ add_nonneg (hX_nn i k) (by split_ifs <;> norm_num)
    have hy_bud : ∑ k, y k * p k ≤ M.budget i := by
      have hterm : ∀ k, y k * p k = X i k * p k := fun k ↦ by
        dsimp [y]
        split_ifs with hkj
        · subst hkj; simp [hp_eq]
        · simp
      simp_rw [hterm]
      exact hbud i
    have hle := humax i y hy_nn hy_bud
    have hu_eq : bundleUtility M i y = bundleUtility M i (X i) + M.val i j := by
      simp [bundleUtility_def, y, mul_add, Finset.sum_add_distrib]
    linarith
  have hbang : ∀ i j, M.val i j / p j ≤ bundleUtility M i (X i) / M.budget i := by
    intro i j
    let y : G → ℝ := fun k ↦ if k = j then M.budget i / p j else 0
    have hy_nn : ∀ k, 0 ≤ y k := fun k ↦ by
      dsimp [y]
      split_ifs
      · exact div_nonneg (M.budget_pos i).le (hp_pos j).le
      · exact le_rfl
    have hy_bud : ∑ k, y k * p k ≤ M.budget i := by
      rw [Finset.sum_eq_single j]
      · simp [y, div_mul_cancel₀ _ (hp_pos j).ne']
      · intro k _ hkj; simp [y, hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hle := humax i y hy_nn hy_bud
    have hyu : bundleUtility M i y = M.val i j * (M.budget i / p j) := by
      rw [bundleUtility_def, Finset.sum_eq_single j]
      · simp [y]
      · intro k _ hkj; simp [y, hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hyu] at hle
    rw [div_le_div_iff₀ (hp_pos j) (M.budget_pos i)]
    calc
      M.val i j * M.budget i = M.val i j * (M.budget i / p j) * p j := by
        field_simp [(hp_pos j).ne']
      _ ≤ bundleUtility M i (X i) * p j := mul_le_mul_of_nonneg_right hle (hp_pos j).le
  have hu_pos : ∀ i, 0 < bundleUtility M i (X i) := by
    intro i
    have hex : ∃ j, 0 < M.val i j := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ j, M.val i j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ le_antisymm (hnone j) (M.val_nonneg i j)
      linarith [M.val_sum_eq_one i]
    obtain ⟨j, hj⟩ := hex
    have hle := hbang i j
    have h1 : 0 < M.val i j / p j := div_pos hj (hp_pos j)
    exact (mul_pos (h1.trans_le hle) (M.budget_pos i)).trans_eq
      (div_mul_cancel₀ _ (M.budget_pos i).ne')
  have hbud_eq : ∀ i, ∑ j, X i j * p j = M.budget i := by
    intro i
    have hsum_bang :
        bundleUtility M i (X i) ≤
          (bundleUtility M i (X i) / M.budget i) * ∑ j, X i j * p j := by
      calc
        bundleUtility M i (X i) = ∑ j, X i j * (M.val i j / p j) * p j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          field_simp [(hp_pos j).ne']
        _ ≤ ∑ j, X i j * (bundleUtility M i (X i) / M.budget i) * p j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hbang i j) (hX_nn i j)) (hp_pos j).le
        _ = (bundleUtility M i (X i) / M.budget i) * ∑ j, X i j * p j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hdiv : M.budget i ≤ ∑ j, X i j * p j := by
      have hrate : 0 < bundleUtility M i (X i) / M.budget i :=
        div_pos (hu_pos i) (M.budget_pos i)
      nlinarith [div_mul_cancel₀ (bundleUtility M i (X i)) (M.budget_pos i).ne']
    exact le_antisymm (hbud i) hdiv
  have hsupp : ∀ i j, 0 < X i j → M.val i j / p j = bundleUtility M i (X i) / M.budget i := by
    intro i j hxij
    have hterm_le : ∀ k,
        X i k * p k * (bundleUtility M i (X i) / M.budget i - M.val i k / p k) ≥ 0 := fun k ↦
      mul_nonneg (mul_nonneg (hX_nn i k) (hp_pos k).le) (sub_nonneg.mpr (hbang i k))
    have hsum_zero :
        ∑ k, X i k * p k * (bundleUtility M i (X i) / M.budget i - M.val i k / p k) = 0 := by
      have h1 :
          ∑ k, X i k * p k * (bundleUtility M i (X i) / M.budget i) = bundleUtility M i (X i) := by
        rw [← Finset.sum_mul, hbud_eq i]
        exact mul_div_cancel₀ _ (M.budget_pos i).ne'
      have h2 : ∑ k, X i k * p k * (M.val i k / p k) = bundleUtility M i (X i) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        field_simp [(hp_pos k).ne']
      simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
    have hj_zero :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_le k).mp hsum_zero j (Finset.mem_univ j)
    have hxp : 0 < X i j * p j := mul_pos hxij (hp_pos j)
    rcases mul_eq_zero.mp hj_zero with h0 | hdiff
    · exact absurd h0 hxp.ne'
    · linarith
  exact ⟨hp_pos, hbud_eq, hu_pos, hbang, hsupp⟩

/-- Conversely, positive prices `p > 0` and clearing allocations `X ≥ 0` satisfying budget
equalities and the bang-per-buck condition form a market equilibrium. -/
theorem isMarketEquilibrium_of_bangPerBuck {M : LinearFisherMarket B G} {X : B → G → ℝ}
    {p : G → ℝ} (hX_nn : ∀ i j, 0 ≤ X i j) (hp_pos : ∀ j, 0 < p j) (hclear : ∀ j, ∑ i, X i j = 1)
    (hbud : ∀ i, ∑ j, X i j * p j = M.budget i)
    (hbang : ∀ i j, M.val i j / p j ≤ bundleUtility M i (X i) / M.budget i) :
    IsMarketEquilibrium M X p := by
  refine ⟨hX_nn, fun j ↦ (hp_pos j).le, hclear, fun i ↦ (hbud i).le, fun i y hy_nn hy_bud ↦ ?_⟩
  calc
    bundleUtility M i y = ∑ j, M.val i j * y j := rfl
    _ = ∑ j, (M.val i j / p j) * (y j * p j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [(hp_pos j).ne']
    _ ≤ ∑ j, (bundleUtility M i (X i) / M.budget i) * (y j * p j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hbang i j) (mul_nonneg (hy_nn j) (hp_pos j).le)
    _ = (bundleUtility M i (X i) / M.budget i) * ∑ j, y j * p j := by rw [← Finset.mul_sum]
    _ ≤ (bundleUtility M i (X i) / M.budget i) * M.budget i := by
      have hu_nn : 0 ≤ bundleUtility M i (X i) / M.budget i :=
        div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (M.val_nonneg i j) (hX_nn i j))
          (M.budget_pos i).le
      exact mul_le_mul_of_nonneg_left hy_bud hu_nn
    _ = bundleUtility M i (X i) := div_mul_cancel₀ _ (M.budget_pos i).ne'

/-- Every market equilibrium bid profile lies in `effectiveBidProfileSet M` and has strictly
positive market prices. -/
theorem IsMarketEquilibriumBid.mem_effectiveBidProfileSet {M : LinearFisherMarket B G}
    {b : B → G → ℝ} (hb : IsMarketEquilibriumBid M b) :
    b ∈ effectiveBidProfileSet M ∧ ∀ j, 0 < marketPrice b j := by
  obtain ⟨hp_pos, _, hu_pos, hbang, hsupp⟩ := hb.2.pos_price_and_bangPerBuck
  refine ⟨mem_effectiveBidProfileSet_iff.mpr fun i ↦ ?_, hp_pos⟩
  have hbi := mem_bidProfileSet_iff.mp hb.1 i
  refine ⟨hbi.1, hbi.2, fun j haj ↦ ?_⟩
  by_contra hbij
  have hbij_pos : 0 < b i j := lt_of_le_of_ne (hbi.1 j) (Ne.symm hbij)
  have hx_pos : 0 < tradingPostAlloc b i j := by
    rw [tradingPostAlloc_def, ite_eq_left_iff.mpr (fun h ↦ absurd hbij_pos h)]
    exact div_pos hbij_pos (hp_pos j)
  have heq := hsupp i j hx_pos
  rw [haj, zero_div] at heq
  exact (div_pos (hu_pos i) (M.budget_pos i)).ne' heq.symm

/-- First welfare theorem for linear Fisher markets: every market equilibrium allocation is Pareto
efficient. -/
theorem IsMarketEquilibrium.isParetoEfficient {M : LinearFisherMarket B G} {X : B → G → ℝ}
    {p : G → ℝ} (hME : IsMarketEquilibrium M X p) :
    IsParetoEfficient M X := by
  obtain ⟨hp_pos, hbud_eq, hu_pos, hbang, _⟩ := hME.pos_price_and_bangPerBuck
  refine ⟨hME.1, hME.2.2.1, ?_⟩
  rintro ⟨Y, hY_nn, hY_clear, hY_ge, i₀, hY_gt⟩
  have hcost_ge : ∀ i, M.budget i ≤ ∑ j, Y i j * p j := by
    intro i
    have hsum_le :
        bundleUtility M i (Y i) ≤
          (bundleUtility M i (X i) / M.budget i) * ∑ j, Y i j * p j := by
      calc
        bundleUtility M i (Y i) = ∑ j, (M.val i j / p j) * (Y i j * p j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          field_simp [(hp_pos j).ne']
        _ ≤ ∑ j, (bundleUtility M i (X i) / M.budget i) * (Y i j * p j) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hbang i j) (mul_nonneg (hY_nn i j) (hp_pos j).le)
        _ = (bundleUtility M i (X i) / M.budget i) * ∑ j, Y i j * p j := by
          rw [← Finset.mul_sum]
    have hrate : 0 < bundleUtility M i (X i) / M.budget i := div_pos (hu_pos i) (M.budget_pos i)
    have hu_le := (hY_ge i).trans hsum_le
    nlinarith [div_mul_cancel₀ (bundleUtility M i (X i)) (M.budget_pos i).ne']
  have hcost_gt : M.budget i₀ < ∑ j, Y i₀ j * p j := by
    have hsum_le :
        bundleUtility M i₀ (Y i₀) ≤
          (bundleUtility M i₀ (X i₀) / M.budget i₀) * ∑ j, Y i₀ j * p j := by
      calc
        bundleUtility M i₀ (Y i₀) = ∑ j, (M.val i₀ j / p j) * (Y i₀ j * p j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          field_simp [(hp_pos j).ne']
        _ ≤ ∑ j, (bundleUtility M i₀ (X i₀) / M.budget i₀) * (Y i₀ j * p j) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hbang i₀ j) (mul_nonneg (hY_nn i₀ j) (hp_pos j).le)
        _ = (bundleUtility M i₀ (X i₀) / M.budget i₀) * ∑ j, Y i₀ j * p j := by
          rw [← Finset.mul_sum]
    have hrate : 0 < bundleUtility M i₀ (X i₀) / M.budget i₀ :=
      div_pos (hu_pos i₀) (M.budget_pos i₀)
    have hu_lt := hY_gt.trans_le hsum_le
    nlinarith [div_mul_cancel₀ (bundleUtility M i₀ (X i₀)) (M.budget_pos i₀).ne']
  have htotal_Y : ∑ i, M.budget i < ∑ i, ∑ j, Y i j * p j :=
    Finset.sum_lt_sum (fun i _ ↦ hcost_ge i) ⟨i₀, Finset.mem_univ i₀, hcost_gt⟩
  have hsum_Y : ∑ i, ∑ j, Y i j * p j = ∑ j, p j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, hY_clear j, one_mul]
  have hsum_X : ∑ i, M.budget i = ∑ j, p j := by
    simp_rw [← hbud_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, hME.2.2.1 j, one_mul]
  linarith

end BasicProperties

end BasicMarket

end Papers.arxiv_2307_04108
