module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason DiCicco, Henry Poskanzer, Daniel
   Reichman, "Inoculation strategies for bounded degree graphs", arXiv:2304.12303,
   https://arxiv.org/abs/2304.12303. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Strategic.Nash
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Preliminaries for the Inoculation Game

Formalizes Section 1.1 (Preliminaries) of Mason DiCicco, Henry Poskanzer, and Daniel Reichman,
*Inoculation strategies for bounded degree graphs* (`arXiv:2304.12303`, `main.tex:117-240` and
Remark at `main.tex:400-402`).

## Main definitions

* `Papers.arxiv_2304_12303.expectedSocialCost`, `optCost`, `worstNashCost`, `priceOfAnarchy`:
  mixed-strategy social cost, social optimum, worst Nash cost, and Price of Anarchy for any finite
  Boolean-action `Cslib.GameTheory.CostGame`.
* `Papers.arxiv_2304_12303.attackGraph`, `attackComponents`: the attack graph `G \ I` induced by
  insecure nodes and its finite set of connected components.
* `Papers.arxiv_2304_12303.inoculationGame`: the Aspnes–Chang–Yampolskiy inoculation game as a
  `Cslib.GameTheory.CostGame V (fun _ ↦ Bool)`.
* `Papers.arxiv_2304_12303.expectedCompSize`, `infectionProb`: expected component size `S(i)` and
  infection probability `p_i(a)` conditioned on node `i` not inoculating.
* `Papers.arxiv_2304_12303.IsFractionalNash`: totally mixed Nash equilibrium (`a_i ∈ (0, 1)`).
* `Papers.arxiv_2304_12303.inoculationPoA`: the Price of Anarchy of the inoculation game on `G`.

## Main results

* `socialCost_pure_eq`: Theorem `th:costPure` (`main.tex:166-173`, Aspnes et al. 2006).
* `isMixedNash_inoculationGame_iff`: Theorem `th:nashchar` (`main.tex:193-202`).
* `expectedSocialCost_le_min_mul_card_of_isMixedNash`: Corollary `cor:simpleNashUB`
  (`main.tex:207-215`).
* `exists_pure_socialCost_eq_optCost`: Remark (`main.tex:400-402`) that social optimum is achieved
  by a pure strategy.
* `inoculationPoA_le_min_mul_card_div_optCost`: Equation `eq:poaUB` (`main.tex:236`).
-/

public section

namespace Papers.arxiv_2304_12303

open Finset Function Cslib.GameTheory

section ProfileHelpers

variable {V : Type*}

/-- Convert a vector of inoculation probabilities `a : V → ℝ` into a mixed-strategy profile on
`Bool` (`true` = inoculate, `false` = do not inoculate). -/
def profileOfProb (a : V → ℝ) : V → Bool → ℝ :=
  fun i b ↦ if b then a i else 1 - a i

/-- Evaluation of `profileOfProb` at `true`. -/
@[simp]
theorem profileOfProb_true (a : V → ℝ) (i : V) : profileOfProb a i true = a i := by
  unfold profileOfProb; rfl

/-- Evaluation of `profileOfProb` at `false`. -/
@[simp]
theorem profileOfProb_false (a : V → ℝ) (i : V) : profileOfProb a i false = 1 - a i := by
  unfold profileOfProb; rfl

/-- The weights of `profileOfProb a i` always sum to `1`. -/
theorem profileOfProb_sum_eq_one (a : V → ℝ) (i : V) : ∑ b : Bool, profileOfProb a i b = 1 := by
  rw [Fintype.sum_bool, profileOfProb_true, profileOfProb_false]
  ring

/-- `profileOfProb a i` is a valid mixed strategy iff `a i ∈ [0, 1]`. -/
theorem isMixedStrategy_profileOfProb_iff (a : V → ℝ) (i : V) :
    IsMixedStrategy (profileOfProb a i) ↔ a i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [isMixedStrategy_iff]
  constructor
  · rintro ⟨hnn, _⟩
    have h1 := hnn true
    have h0 := hnn false
    simp only [profileOfProb_true, profileOfProb_false] at h1 h0
    exact ⟨h1, by linarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨fun b ↦ ?_, ?_⟩
    · cases b <;> simp [profileOfProb] <;> linarith
    · simp [profileOfProb]

/-- Every mixed strategy profile on `Bool` equals `profileOfProb (fun i ↦ p i true)`. -/
theorem eq_profileOfProb_of_isMixedStrategy {p : V → Bool → ℝ}
    (hp : ∀ i, IsMixedStrategy (p i)) :
    p = profileOfProb (fun i ↦ p i true) := by
  funext i b
  have hsum : p i true + p i false = 1 := by
    have := (hp i).sum_eq_one
    rwa [Fintype.sum_bool] at this
  cases b
  · simp only [profileOfProb_false]; linarith
  · simp only [profileOfProb_true]

/-- The point-mass mixed strategy profile corresponding to a pure profile `s : V → Bool`. -/
def pureMixedProfile (s : V → Bool) : V → Bool → ℝ :=
  fun i ↦ Pi.single (s i) 1

/-- Every pure profile yields valid mixed strategies. -/
theorem isMixedStrategy_pureMixedProfile (s : V → Bool) (i : V) :
    IsMixedStrategy (pureMixedProfile s i) := by
  rw [isMixedStrategy_iff]
  refine ⟨fun b ↦ ?_, ?_⟩
  · unfold pureMixedProfile
    by_cases h : b = s i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · simp [pureMixedProfile]

end ProfileHelpers

section GeneralCostGamePoA

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Expected social cost of a mixed strategy profile `p` in a finite Boolean `CostGame`. -/
def expectedSocialCost (Γ : CostGame V (fun _ ↦ Bool)) (p : V → Bool → ℝ) : ℝ :=
  ∑ i : V, Γ.expectedCost p i

/-- Sum formula for `expectedSocialCost`. -/
theorem expectedSocialCost_eq_sum (Γ : CostGame V (fun _ ↦ Bool)) (p : V → Bool → ℝ) :
    expectedSocialCost Γ p = ∑ i : V, Γ.expectedCost p i := by unfold expectedSocialCost; rfl

/-- Expected social cost equals the expectation of pure social cost under `productWeight p`. -/
theorem expectedSocialCost_eq_sum_socialCost (Γ : CostGame V (fun _ ↦ Bool))
    (p : V → Bool → ℝ) :
    expectedSocialCost Γ p = ∑ s : V → Bool, productWeight p s * Γ.socialCost s := by
  unfold expectedSocialCost
  simp only [CostGame.expectedCost_def, CostGame.socialCost, mul_sum]
  rw [Finset.sum_comm]

/-- Expected social cost of a pure strategy equals its deterministic `socialCost`. -/
@[simp]
theorem expectedSocialCost_pureMixedProfile (Γ : CostGame V (fun _ ↦ Bool)) (s : V → Bool) :
    expectedSocialCost Γ (pureMixedProfile s) = Γ.socialCost s := by
  unfold expectedSocialCost pureMixedProfile
  simp [CostGame.expectedCost_single, CostGame.socialCost]

/-- Social optimum cost over all mixed strategy profiles. -/
noncomputable def optCost (Γ : CostGame V (fun _ ↦ Bool)) : ℝ :=
  sInf { c : ℝ | ∃ p : V → Bool → ℝ,
    (∀ i, IsMixedStrategy (p i)) ∧ c = expectedSocialCost Γ p }

/-- Worst-case Nash equilibrium social cost over all mixed Nash equilibria. -/
noncomputable def worstNashCost (Γ : CostGame V (fun _ ↦ Bool)) : ℝ :=
  sSup { c : ℝ | ∃ p : V → Bool → ℝ, Γ.IsMixedNash p ∧ c = expectedSocialCost Γ p }

/-- The Price of Anarchy of a finite Boolean `CostGame`: ratio of the worst Nash equilibrium
social cost to the socially optimal cost (`main.tex:224-229`). -/
noncomputable def priceOfAnarchy (Γ : CostGame V (fun _ ↦ Bool)) : ℝ :=
  worstNashCost Γ / optCost Γ

/-- Ratio characterization of `priceOfAnarchy`. -/
theorem priceOfAnarchy_eq_div (Γ : CostGame V (fun _ ↦ Bool)) :
    priceOfAnarchy Γ = worstNashCost Γ / optCost Γ := by unfold priceOfAnarchy; rfl

/-- Remark (`main.tex:400-402`): since every mixed strategy is a distribution over pure strategies,
the social optimum is realized by a pure strategy profile. -/
theorem exists_pure_socialCost_eq_optCost (Γ : CostGame V (fun _ ↦ Bool)) :
    ∃ s : V → Bool, Γ.socialCost s = optCost Γ ∧
      ∀ t : V → Bool, Γ.socialCost s ≤ Γ.socialCost t := by
  have huniv : (Finset.univ : Finset (V → Bool)).Nonempty :=
    ⟨fun _ ↦ false, Finset.mem_univ _⟩
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_min_image Finset.univ Γ.socialCost huniv
  refine ⟨s₀, ?_, fun t ↦ hs₀ t (Finset.mem_univ t)⟩
  let S := { c : ℝ | ∃ p : V → Bool → ℝ,
    (∀ i, IsMixedStrategy (p i)) ∧ c = expectedSocialCost Γ p }
  have hmem : Γ.socialCost s₀ ∈ S :=
    ⟨pureMixedProfile s₀, isMixedStrategy_pureMixedProfile s₀,
      (expectedSocialCost_pureMixedProfile Γ s₀).symm⟩
  have hlb : ∀ c ∈ S, Γ.socialCost s₀ ≤ c := by
    rintro c ⟨p, hp, rfl⟩
    rw [expectedSocialCost_eq_sum_socialCost]
    calc Γ.socialCost s₀
        = (∑ s : V → Bool, productWeight p s) * Γ.socialCost s₀ := by
          rw [sum_productWeight (fun i ↦ (hp i).sum_eq_one), one_mul]
      _ = ∑ s : V → Bool, productWeight p s * Γ.socialCost s₀ := Finset.sum_mul ..
      _ ≤ ∑ s : V → Bool, productWeight p s * Γ.socialCost s := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hs₀ s (Finset.mem_univ s))
            (productWeight_nonneg (fun i b ↦ (hp i).nonneg b) s)
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨Γ.socialCost s₀, hlb⟩ hmem)

/-- Every pure strategy profile has social cost at least `optCost`. -/
theorem optCost_le_socialCost (Γ : CostGame V (fun _ ↦ Bool)) (s : V → Bool) :
    optCost Γ ≤ Γ.socialCost s := by
  obtain ⟨s₀, hs₀_eq, hs₀_min⟩ := exists_pure_socialCost_eq_optCost Γ
  rw [← hs₀_eq]
  exact hs₀_min s

/-- Every valid mixed strategy profile has expected social cost at least `optCost`. -/
theorem optCost_le_expectedSocialCost (Γ : CostGame V (fun _ ↦ Bool)) {p : V → Bool → ℝ}
    (hp : ∀ i, IsMixedStrategy (p i)) :
    optCost Γ ≤ expectedSocialCost Γ p := by
  obtain ⟨s₀, hs₀_eq, hs₀_min⟩ := exists_pure_socialCost_eq_optCost Γ
  rw [← hs₀_eq, expectedSocialCost_eq_sum_socialCost]
  calc Γ.socialCost s₀
      = (∑ s : V → Bool, productWeight p s) * Γ.socialCost s₀ := by
        rw [sum_productWeight (fun i ↦ (hp i).sum_eq_one), one_mul]
    _ = ∑ s : V → Bool, productWeight p s * Γ.socialCost s₀ := Finset.sum_mul ..
    _ ≤ ∑ s : V → Bool, productWeight p s * Γ.socialCost s :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hs₀_min s)
          (productWeight_nonneg (fun i b ↦ (hp i).nonneg b) s)

/-- If every pure strategy has social cost at least `B`, then `B ≤ optCost Γ`. -/
theorem le_optCost_of_forall_pure (Γ : CostGame V (fun _ ↦ Bool)) {B : ℝ}
    (hB : ∀ s : V → Bool, B ≤ Γ.socialCost s) : B ≤ optCost Γ := by
  obtain ⟨s₀, hs₀_eq, _⟩ := exists_pure_socialCost_eq_optCost Γ
  rw [← hs₀_eq]
  exact hB s₀

/-- The set of mixed Nash equilibrium social costs is bounded above. -/
theorem bddAbove_nashSocialCosts (Γ : CostGame V (fun _ ↦ Bool)) :
    BddAbove { c : ℝ | ∃ p : V → Bool → ℝ, Γ.IsMixedNash p ∧ c = expectedSocialCost Γ p } := by
  have huniv : (Finset.univ : Finset (V → Bool)).Nonempty :=
    ⟨fun _ ↦ false, Finset.mem_univ _⟩
  obtain ⟨s₁, -, hs₁⟩ := Finset.exists_max_image Finset.univ Γ.socialCost huniv
  refine ⟨Γ.socialCost s₁, ?_⟩
  rintro c ⟨p, hp, rfl⟩
  rw [expectedSocialCost_eq_sum_socialCost]
  calc ∑ s : V → Bool, productWeight p s * Γ.socialCost s
      ≤ ∑ s : V → Bool, productWeight p s * Γ.socialCost s₁ :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hs₁ s (Finset.mem_univ s))
          (productWeight_nonneg (fun i b ↦ (hp.1 i).nonneg b) s)
    _ = (∑ s : V → Bool, productWeight p s) * Γ.socialCost s₁ := (Finset.sum_mul ..).symm
    _ = Γ.socialCost s₁ := by rw [sum_productWeight (fun i ↦ (hp.1 i).sum_eq_one), one_mul]

/-- Any mixed Nash equilibrium has expected social cost at most `worstNashCost`. -/
theorem expectedSocialCost_le_worstNashCost (Γ : CostGame V (fun _ ↦ Bool)) {p : V → Bool → ℝ}
    (hp : Γ.IsMixedNash p) : expectedSocialCost Γ p ≤ worstNashCost Γ :=
  le_csSup (bddAbove_nashSocialCosts Γ) ⟨p, hp, rfl⟩

/-- Any pure Nash equilibrium has social cost at most `worstNashCost`. -/
theorem socialCost_le_worstNashCost_of_isPureNash (Γ : CostGame V (fun _ ↦ Bool))
    {s : V → Bool} (hs : Γ.IsPureNash s) : Γ.socialCost s ≤ worstNashCost Γ := by
  have hmix : Γ.IsMixedNash (pureMixedProfile s) := hs.isMixedNash
  simpa using expectedSocialCost_le_worstNashCost Γ hmix

/-- If every mixed Nash equilibrium has expected social cost at most `U`, then
`worstNashCost Γ ≤ U`. -/
theorem worstNashCost_le_of_forall_isMixedNash (Γ : CostGame V (fun _ ↦ Bool)) {U : ℝ}
    (hU : ∀ p : V → Bool → ℝ, Γ.IsMixedNash p → expectedSocialCost Γ p ≤ U) :
    worstNashCost Γ ≤ U := by
  obtain ⟨p₀, hp₀⟩ := Γ.exists_isMixedNash
  exact csSup_le ⟨expectedSocialCost Γ p₀, p₀, hp₀, rfl⟩ (by rintro c ⟨p, hp, rfl⟩; exact hU p hp)

/-- Unilateral mixed-strategy deviation characterization of `IsMixedNash` on `Bool` actions
(Definition `def:nash`, `main.tex:179-188`). -/
theorem isMixedNash_iff_forall_update_prob (Γ : CostGame V (fun _ ↦ Bool))
    {a : V → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) :
    Γ.IsMixedNash (profileOfProb a) ↔
      ∀ i : V, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        Γ.expectedCost (profileOfProb a) i ≤
          Γ.expectedCost (profileOfProb (Function.update a i x)) i := by
  have hp : ∀ i, IsMixedStrategy (profileOfProb a i) :=
    fun i ↦ (isMixedStrategy_profileOfProb_iff a i).mpr (ha i)
  constructor
  · intro hNE i x hx
    have hupd : profileOfProb (Function.update a i x) =
        Function.update (profileOfProb a) i (profileOfProb (Function.update a i x) i) := by
      funext j b
      by_cases hj : j = i
      · subst hj; simp [Function.update_self]
      · simp [profileOfProb, Function.update_of_ne hj]
    rw [hupd]
    exact hNE.expectedCost_le_update i
      ((isMixedStrategy_profileOfProb_iff (Function.update a i x) i).mpr (by simpa using hx))
  · intro h
    refine ⟨hp, fun i b ↦ ?_⟩
    let xb : ℝ := if b then 1 else 0
    have hxb : xb ∈ Set.Icc (0 : ℝ) 1 := by cases b <;> simp [xb]
    have hupd_sum : ∑ c : Bool, profileOfProb (Function.update a i xb) i c = 1 :=
      ((isMixedStrategy_profileOfProb_iff _ i).mpr (by simpa using hxb)).sum_eq_one
    have hdev : Γ.deviationCost (profileOfProb a) i b =
        Γ.expectedCost (profileOfProb (Function.update a i xb)) i := by
      rw [← Γ.sum_mul_deviationCost_eq_expectedCost _ hupd_sum]
      have hsame : ∀ c : Bool,
          Γ.deviationCost (profileOfProb (Function.update a i xb)) i c =
            Γ.deviationCost (profileOfProb a) i c := by
        intro c
        have hEq : profileOfProb (Function.update a i xb) =
            Function.update (profileOfProb a) i (profileOfProb (Function.update a i xb) i) := by
          funext j d
          by_cases hj : j = i
          · subst hj; simp [Function.update_self]
          · simp [profileOfProb, Function.update_of_ne hj]
        rw [hEq, CostGame.deviationCost_update_self]
        rw [hupd_sum, (hp i).sum_eq_one]
      simp only [hsame, Fintype.sum_bool, profileOfProb_true, profileOfProb_false,
        Function.update_self]
      cases b <;> simp [xb]
    rw [hdev]
    exact h i xb hxb

end GeneralCostGamePoA

section AttackGraphBasics

variable {V : Type*}

/-- The attack graph `G_s = G \ I_s` induced by the set of insecure nodes (`main.tex:146-151`). -/
def attackGraph (G : SimpleGraph V) (s : V → Bool) : SimpleGraph {v : V // s v = false} :=
  G.induce {v : V | s v = false}

/-- Adjacency in `attackGraph G s`. -/
@[simp]
theorem attackGraph_adj (G : SimpleGraph V) (s : V → Bool)
    (u v : {v : V // s v = false}) : (attackGraph G s).Adj u v ↔ G.Adj u.1 v.1 := by
  unfold attackGraph; rfl

end AttackGraphBasics

section InoculationGameDefs

variable {V : Type*} [Fintype V]

/-- The set of inoculated (secure) nodes `I_s` under a pure strategy profile `s : V → Bool`. -/
def inoculatedSet (s : V → Bool) : Finset V :=
  Finset.univ.filter fun v ↦ s v = true

/-- Membership in `inoculatedSet s`. -/
@[simp]
theorem mem_inoculatedSet {s : V → Bool} {v : V} : v ∈ inoculatedSet s ↔ s v = true := by
  simp [inoculatedSet]

/-- The finite set of all connected components of `attackGraph G s`. -/
noncomputable def attackComponents (G : SimpleGraph V) (s : V → Bool) :
    Finset (attackGraph G s).ConnectedComponent :=
  have : Finite (attackGraph G s).ConnectedComponent :=
    Finite.of_surjective (attackGraph G s).connectedComponentMk Quot.exists_rep
  (Set.toFinite (Set.univ : Set (attackGraph G s).ConnectedComponent)).toFinset

/-- Every connected component of `attackGraph G s` belongs to `attackComponents G s`. -/
@[simp]
theorem mem_attackComponents (G : SimpleGraph V) (s : V → Bool)
    (K : (attackGraph G s).ConnectedComponent) : K ∈ attackComponents G s := by
  simp [attackComponents]

/-- Size of the connected component of node `i` in the attack graph `G_s` (or `0` if `i`
inoculates). -/
noncomputable def compSize (G : SimpleGraph V) (s : V → Bool) (i : V) : ℕ := by
  classical
  exact if h : s i = false then
    (Finset.univ.filter fun v : {v : V // s v = false} ↦
      (attackGraph G s).Reachable ⟨i, h⟩ v).card
  else 0

/-- If `s i = true`, then `compSize G s i = 0`. -/
@[simp]
theorem compSize_of_true (G : SimpleGraph V) {s : V → Bool} {i : V} (hi : s i = true) :
    compSize G s i = 0 := by
  classical
  simp [compSize, hi]

/-- If `s i = false`, `compSize G s i` equals the cardinality of the connected component of `i` in
`attackGraph G s`. -/
theorem compSize_eq_card_supp (G : SimpleGraph V) {s : V → Bool} {i : V} (hi : s i = false) :
    compSize G s i = ((attackGraph G s).connectedComponentMk ⟨i, hi⟩).supp.ncard := by
  classical
  simp only [compSize, hi, ↓reduceDIte]
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
    SimpleGraph.reachable_comm]

/-- If `s i = false`, then `1 ≤ compSize G s i`. -/
theorem one_le_compSize (G : SimpleGraph V) {s : V → Bool} {i : V} (hi : s i = false) :
    1 ≤ compSize G s i := by
  classical
  simp only [compSize, hi, ↓reduceDIte]
  exact Finset.card_pos.mpr ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩⟩

/-- If `s i = false` and every vertex reachable from `i` in `attackGraph G s` belongs to a finite
set `S`, then `compSize G s i ≤ S.card`. -/
theorem compSize_le_card_of_subset (G : SimpleGraph V) {s : V → Bool} {i : V}
    (hi : s i = false) {S : Finset V}
    (hS : ∀ v : {v : V // s v = false}, (attackGraph G s).Reachable ⟨i, hi⟩ v → v.1 ∈ S) :
    compSize G s i ≤ S.card := by
  classical
  simp only [compSize, hi, ↓reduceDIte]
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  refine Finset.card_le_card fun x hx ↦ ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  exact hS v (Finset.mem_filter.mp hv).2

/-- For any strategy `s` and vertex `i`, `compSize G s i ≤ Fintype.card V`. -/
theorem compSize_le_card (G : SimpleGraph V) (s : V → Bool) (i : V) :
    compSize G s i ≤ Fintype.card V := by
  classical
  unfold compSize
  split_ifs with hi
  · calc (Finset.univ.filter fun v : {v : V // s v = false} ↦
            (attackGraph G s).Reachable ⟨i, hi⟩ v).card
        ≤ Fintype.card {v : V // s v = false} := Finset.card_le_univ _
      _ ≤ Fintype.card V := Fintype.card_subtype_le _
  · exact Nat.zero_le _

/-- If `G` is connected and no node inoculates (`s = fun _ ↦ false`), every node's component has
size `Fintype.card V`. -/
theorem compSize_allFalse_of_connected {G : SimpleGraph V} (hG : G.Connected) (i : V) :
    compSize G (fun _ ↦ false) i = Fintype.card V := by
  classical
  simp only [compSize, ↓reduceDIte]
  let φ : G →g attackGraph G (fun _ ↦ false) :=
    ⟨fun x ↦ ⟨x, rfl⟩, fun h ↦ h⟩
  have hall : (Finset.univ.filter fun v : {v : V // (fun _ : V ↦ false) v = false} ↦
      (attackGraph G (fun _ ↦ false)).Reachable ⟨i, rfl⟩ v) = Finset.univ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨w⟩ := hG i v.1
    exact ⟨w.map φ⟩
  rw [hall, Finset.card_univ]
  exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ rfl)

/-- If every node except `i` inoculates, then `i`'s component in the attack graph has size `1`. -/
theorem compSize_update_allTrue [DecidableEq V] (G : SimpleGraph V) (i : V) :
    compSize G (Function.update (fun _ ↦ true) i false) i = 1 := by
  classical
  set s : V → Bool := Function.update (fun _ : V ↦ true) i false with hs_def
  have hi : s i = false := Function.update_self ..
  simp only [compSize, hi, ↓reduceDIte]
  have hsing : (Finset.univ.filter fun v : {v : V // s v = false} ↦
      (attackGraph G s).Reachable ⟨i, hi⟩ v) = {⟨i, hi⟩} := by
    ext ⟨v, hv⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Subtype.mk.injEq]
    constructor
    · intro _
      by_contra hne
      have hsv : s v = true := by simp [hs_def, Function.update_of_ne hne]
      rw [hsv] at hv
      exact Bool.noConfusion hv
    · rintro rfl
      exact .rfl
  rw [hsing, Finset.card_singleton]

/-- The inoculation game on `G` with inoculation cost `C` and infection cost `L`, formulated as a
`Cslib.GameTheory.CostGame` (`main.tex:125-145`). -/
noncomputable def inoculationGame (G : SimpleGraph V) (C L : ℝ) :
    CostGame V (fun _ ↦ Bool) where
  cost i s := if s i then C else L * (compSize G s i : ℝ) / (Fintype.card V : ℝ)

/-- Player cost formula in `inoculationGame` for a pure profile. -/
theorem inoculationGame_cost (G : SimpleGraph V) (C L : ℝ) (i : V) (s : V → Bool) :
    (inoculationGame G C L).cost i s =
      if s i then C else L * (compSize G s i : ℝ) / (Fintype.card V : ℝ) := by
  unfold inoculationGame; rfl

/-- **Theorem `th:costPure`** (`main.tex:166-173`, Aspnes et al. 2006): for a pure strategy profile
`s`, the social cost equals `C * |I_s| + (L / n) * ∑ k_j^2`, summing squared sizes over all
connected components of the attack graph `G_s`. -/
theorem socialCost_pure_eq (G : SimpleGraph V) (C L : ℝ) (s : V → Bool) :
    (inoculationGame G C L).socialCost s =
      C * ((inoculatedSet s).card : ℝ) +
        (L / (Fintype.card V : ℝ)) *
          ∑ K ∈ attackComponents G s, ((K.supp.ncard : ℝ) ^ 2) := by
  classical
  unfold CostGame.socialCost
  simp only [inoculationGame_cost]
  rw [Finset.sum_ite]
  have h1 : (∑ x ∈ Finset.univ.filter (fun x : V ↦ s x = true), C) =
      C * ((inoculatedSet s).card : ℝ) := by
    simp [inoculatedSet, mul_comm]
  rw [h1]
  congr 1
  have h2 : (∑ x ∈ Finset.univ.filter (fun x : V ↦ ¬ s x = true),
        L * (compSize G s x : ℝ) / (Fintype.card V : ℝ)) =
      (L / (Fintype.card V : ℝ)) *
        ∑ v : {v : V // s v = false},
          (((attackGraph G s).connectedComponentMk v).supp.ncard : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun x hx ↦ ⟨x, by
        have h := (Finset.mem_filter.mp hx).2
        cases hsx : s x <;> simp_all⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
    · intro ⟨x, hx⟩ _
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hx]⟩, rfl⟩
    · intro x hx
      have hfx : s x = false := by
        have h := (Finset.mem_filter.mp hx).2
        cases hsx : s x <;> simp_all
      rw [compSize_eq_card_supp G hfx]
      ring
  rw [h2]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := (attackGraph G s).connectedComponentMk) (t := attackComponents G s)
    (fun v _ ↦ mem_attackComponents G s _)]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  have hcard : (Finset.univ.filter (fun v : {v : V // s v = false} ↦
      (attackGraph G s).connectedComponentMk v = K)).card = K.supp.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
  calc ∑ x ∈ Finset.univ.filter (fun v : {v : V // s v = false} ↦
          (attackGraph G s).connectedComponentMk v = K),
          (((attackGraph G s).connectedComponentMk x).supp.ncard : ℝ)
      = ∑ _x ∈ Finset.univ.filter (fun v : {v : V // s v = false} ↦
          (attackGraph G s).connectedComponentMk v = K), (K.supp.ncard : ℝ) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [(Finset.mem_filter.mp hx).2]
    _ = ((Finset.univ.filter (fun v : {v : V // s v = false} ↦
          (attackGraph G s).connectedComponentMk v = K)).card : ℝ) * (K.supp.ncard : ℝ) := by
        simp
    _ = (K.supp.ncard : ℝ) ^ 2 := by rw [hcard, sq]

/-- Sum of component sizes in `attackGraph G s` equals `Fintype.card V - (inoculatedSet s).card`. -/
theorem sum_attackComponents_ncard (G : SimpleGraph V) (s : V → Bool) :
    ∑ K ∈ attackComponents G s, K.supp.ncard = Fintype.card V - (inoculatedSet s).card := by
  classical
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset {v : V // s v = false}))
    (t := attackComponents G s)
    (g := (attackGraph G s).connectedComponentMk)
    (f := fun _ ↦ (1 : ℕ))
    (fun v _ ↦ mem_attackComponents G s _)
  have hlhs : ∑ K ∈ attackComponents G s, K.supp.ncard =
      ∑ K ∈ attackComponents G s,
        ∑ _v ∈ Finset.univ.filter (fun v : {v : V // s v = false} ↦
          (attackGraph G s).connectedComponentMk v = K), 1 := by
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
  rw [hlhs, hfib]
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ]
  have hpart : Fintype.card {v : V // s v = false} + (inoculatedSet s).card = Fintype.card V := by
    rw [Fintype.card_subtype, inoculatedSet]
    have hcomp : Finset.univ.filter (fun v : V ↦ s v = false) =
        (Finset.univ.filter (fun v : V ↦ s v = true))ᶜ := by
      ext v; cases s v <;> simp
    rw [hcomp, Finset.card_compl_add_card]
  omega

end InoculationGameDefs

section InoculationGameMixed

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Expected size `S(i)` of the connected component containing node `i` in the attack graph
conditioned on `i` not inoculating (`main.tex:195`). -/
noncomputable def expectedCompSize (G : SimpleGraph V) (p : V → Bool → ℝ) (i : V) : ℝ :=
  ∑ s : V → Bool, productWeight p s * (compSize G (Function.update s i false) i : ℝ)

/-- Probability `p_i(a)` that node `i` becomes infected conditioned on `i` not inoculating
(`main.tex:141`). -/
noncomputable def infectionProb (G : SimpleGraph V) (p : V → Bool → ℝ) (i : V) : ℝ :=
  expectedCompSize G p i / (Fintype.card V : ℝ)

/-- Price of Anarchy of the inoculation game on `G` with costs `C, L` (`main.tex:224-229`). -/
noncomputable def inoculationPoA (G : SimpleGraph V) (C L : ℝ) : ℝ :=
  priceOfAnarchy (inoculationGame G C L)

/-- Ratio characterization of `inoculationPoA`. -/
theorem inoculationPoA_eq_div (G : SimpleGraph V) (C L : ℝ) :
    inoculationPoA G C L =
      worstNashCost (inoculationGame G C L) / optCost (inoculationGame G C L) := by
  unfold inoculationPoA priceOfAnarchy; rfl

/-- Sum formula for `expectedCompSize`. -/
theorem expectedCompSize_eq_sum (G : SimpleGraph V) (p : V → Bool → ℝ) (i : V) :
    expectedCompSize G p i =
      ∑ s : V → Bool, productWeight p s * (compSize G (Function.update s i false) i : ℝ) := by
  unfold expectedCompSize; rfl

/-- Division formula for `infectionProb`. -/
theorem infectionProb_eq_div (G : SimpleGraph V) (p : V → Bool → ℝ) (i : V) :
    infectionProb G p i = expectedCompSize G p i / (Fintype.card V : ℝ) := by
  unfold infectionProb; rfl

/-- A strategy profile is a **fractional Nash equilibrium** if it is a totally mixed Nash
equilibrium, i.e., every node inoculates with probability strictly in `(0, 1)` (`main.tex:303`). -/
def IsFractionalNash (G : SimpleGraph V) (C L : ℝ) (p : V → Bool → ℝ) : Prop :=
  (inoculationGame G C L).IsTotallyMixedNash p

/-- Equivalence between `IsFractionalNash` and `IsMixedNash` with strictly interior
probabilities. -/
theorem isFractionalNash_iff (G : SimpleGraph V) (C L : ℝ) (p : V → Bool → ℝ) :
    IsFractionalNash G C L p ↔
      (inoculationGame G C L).IsMixedNash p ∧ ∀ i : V, 0 < p i true ∧ p i true < 1 := by
  unfold IsFractionalNash CostGame.IsTotallyMixedNash
  constructor
  · rintro ⟨hNE, hpos⟩
    refine ⟨hNE, fun i ↦ ⟨hpos i true, ?_⟩⟩
    have hsum : p i true + p i false = 1 := by
      have := (hNE.1 i).sum_eq_one
      rwa [Fintype.sum_bool] at this
    linarith [hpos i false]
  · rintro ⟨hNE, hint⟩
    refine ⟨hNE, fun i b ↦ ?_⟩
    have hsum : p i true + p i false = 1 := by
      have := (hNE.1 i).sum_eq_one
      rwa [Fintype.sum_bool] at this
    cases b
    · linarith [(hint i).2]
    · exact (hint i).1

/-- For any mixed strategy profile `p`, `1 ≤ expectedCompSize G p i`. -/
theorem one_le_expectedCompSize (G : SimpleGraph V) {p : V → Bool → ℝ}
    (hp : ∀ j, IsMixedStrategy (p j)) (i : V) :
    1 ≤ expectedCompSize G p i := by
  unfold expectedCompSize
  calc (1 : ℝ)
      = ∑ s : V → Bool, productWeight p s * 1 := by
        simp [sum_productWeight (fun j ↦ (hp j).sum_eq_one)]
    _ ≤ ∑ s : V → Bool, productWeight p s * (compSize G (Function.update s i false) i : ℝ) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have h1 : (1 : ℝ) ≤ (compSize G (Function.update s i false) i : ℝ) := by
          exact_mod_cast one_le_compSize G (Function.update_self i false s)
        exact mul_le_mul_of_nonneg_left h1 (productWeight_nonneg (fun j b ↦ (hp j).nonneg b) s)

/-- For any mixed strategy profile `p`, `expectedCompSize G p i ≤ Fintype.card V`. -/
theorem expectedCompSize_le_card (G : SimpleGraph V) {p : V → Bool → ℝ}
    (hp : ∀ j, IsMixedStrategy (p j)) (i : V) :
    expectedCompSize G p i ≤ (Fintype.card V : ℝ) := by
  unfold expectedCompSize
  calc ∑ s : V → Bool, productWeight p s * (compSize G (Function.update s i false) i : ℝ)
      ≤ ∑ s : V → Bool, productWeight p s * (Fintype.card V : ℝ) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have hle : (compSize G (Function.update s i false) i : ℝ) ≤ (Fintype.card V : ℝ) := by
          exact_mod_cast compSize_le_card G (Function.update s i false) i
        exact mul_le_mul_of_nonneg_left hle (productWeight_nonneg (fun j b ↦ (hp j).nonneg b) s)
    _ = (∑ s : V → Bool, productWeight p s) * (Fintype.card V : ℝ) := (Finset.sum_mul ..).symm
    _ = (Fintype.card V : ℝ) := by rw [sum_productWeight (fun j ↦ (hp j).sum_eq_one), one_mul]

/-- Deviation cost of inoculating (`true`) in `inoculationGame` equals `C`. -/
theorem deviationCost_inoculationGame_true (G : SimpleGraph V) (C L : ℝ) {p : V → Bool → ℝ}
    (hp : ∀ j, ∑ b, p j b = 1) (i : V) :
    (inoculationGame G C L).deviationCost p i true = C := by
  rw [CostGame.deviationCost_def]
  simp only [inoculationGame_cost, Function.update_self, ↓reduceIte]
  rw [← Finset.sum_mul, sum_productWeight hp, one_mul]

/-- Deviation cost of not inoculating (`false`) in `inoculationGame` equals
`L * expectedCompSize G p i / n` (`= L * infectionProb G p i`). -/
theorem deviationCost_inoculationGame_false (G : SimpleGraph V) (C L : ℝ) (p : V → Bool → ℝ)
    (i : V) :
    (inoculationGame G C L).deviationCost p i false =
      L * expectedCompSize G p i / (Fintype.card V : ℝ) := by
  rw [CostGame.deviationCost_def]
  simp only [inoculationGame_cost, Function.update_self, Bool.false_eq_true, ↓reduceIte]
  unfold expectedCompSize
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Expected individual cost formula (`main.tex:138-140`):
`cost_i(p) = C * p_i(true) + L * p_i(false) * infectionProb G p i`. -/
theorem expectedCost_inoculationGame (G : SimpleGraph V) (C L : ℝ) {p : V → Bool → ℝ}
    (hp : ∀ j, ∑ b, p j b = 1) (i : V) :
    (inoculationGame G C L).expectedCost p i =
      C * p i true + L * p i false * infectionProb G p i := by
  rw [← CostGame.sum_mul_deviationCost_eq_expectedCost _ _ (hp i), Fintype.sum_bool,
    deviationCost_inoculationGame_true G C L hp i,
    deviationCost_inoculationGame_false G C L p i, infectionProb]
  ring

/-- **Theorem `th:nashchar`** (`main.tex:193-202`, Aspnes et al. 2006): characterization of Nash
equilibria in the inoculation game via the threshold `t = C * n / L` on expected component sizes
`S(i)`. -/
theorem isMixedNash_inoculationGame_iff [Nonempty V] (G : SimpleGraph V) {C L : ℝ} (hL : 0 < L)
    {p : V → Bool → ℝ} (hp : ∀ i, IsMixedStrategy (p i)) :
    (inoculationGame G C L).IsMixedNash p ↔
      ∀ i : V,
        (p i true = 0 → expectedCompSize G p i ≤ C * (Fintype.card V : ℝ) / L) ∧
        (p i true = 1 → C * (Fintype.card V : ℝ) / L ≤ expectedCompSize G p i) ∧
        (0 < p i true ∧ p i true < 1 →
          expectedCompSize G p i = C * (Fintype.card V : ℝ) / L) := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∀ j, ∑ b, p j b = 1 := fun j ↦ (hp j).sum_eq_one
  have hbool : ∀ i, p i true + p i false = 1 := fun i ↦ by
    have := hsum i; rwa [Fintype.sum_bool] at this
  have hpt_nn : ∀ i, 0 ≤ p i true := fun i ↦ (hp i).nonneg true
  have hpf_nn : ∀ i, 0 ≤ p i false := fun i ↦ (hp i).nonneg false
  have hle_iff : ∀ i, C ≤ L * expectedCompSize G p i / (Fintype.card V : ℝ) ↔
      C * (Fintype.card V : ℝ) / L ≤ expectedCompSize G p i := fun i ↦ by
    rw [le_div_iff₀ hn, div_le_iff₀ hL, mul_comm L]
  have hge_iff : ∀ i, L * expectedCompSize G p i / (Fintype.card V : ℝ) ≤ C ↔
      expectedCompSize G p i ≤ C * (Fintype.card V : ℝ) / L := fun i ↦ by
    rw [div_le_iff₀ hn, le_div_iff₀ hL, mul_comm L]
  have hrewrite : ∀ i,
      C * p i true + L * p i false * (expectedCompSize G p i / (Fintype.card V : ℝ)) =
        p i true * C + p i false * (L * expectedCompSize G p i / (Fintype.card V : ℝ)) :=
    fun i ↦ by ring
  constructor
  · intro hNE i
    have hT := hNE.2 i true
    have hF := hNE.2 i false
    rw [expectedCost_inoculationGame G C L hsum i,
      deviationCost_inoculationGame_true G C L hsum i, infectionProb, hrewrite i] at hT
    rw [expectedCost_inoculationGame G C L hsum i,
      deviationCost_inoculationGame_false G C L p i, infectionProb, hrewrite i] at hF
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun ⟨hpos, hlt⟩ ↦ ?_⟩
    · have hf1 : p i false = 1 := by linarith [hbool i]
      rw [h0, hf1] at hT
      exact (hge_iff i).mp (by linarith)
    · have hf0 : p i false = 0 := by linarith [hbool i]
      rw [h1, hf0] at hF
      exact (hle_iff i).mp (by linarith)
    · have hfpos : 0 < p i false := by linarith [hbool i]
      set x := L * expectedCompSize G p i / (Fintype.card V : ℝ)
      have hT' : p i false * (x - C) ≤ 0 := by
        have h1 : p i true * C + p i false * x - C = p i false * (x - C) := by
          rw [show p i true = 1 - p i false by linarith [hbool i]]; ring
        linarith
      have hF' : p i true * (C - x) ≤ 0 := by
        have h2 : p i true * C + p i false * x - x = p i true * (C - x) := by
          rw [show p i false = 1 - p i true by linarith [hbool i]]; ring
        linarith
      have hA : x ≤ C := by nlinarith
      have hB : C ≤ x := by nlinarith
      exact le_antisymm ((hge_iff i).mp hA) ((hle_iff i).mp hB)
  · intro hcond
    refine ⟨hp, fun i b ↦ ?_⟩
    obtain ⟨h0, h1, hint⟩ := hcond i
    rw [expectedCost_inoculationGame G C L hsum i, infectionProb, hrewrite i]
    have hle1 : p i true ≤ 1 := by linarith [hbool i, hpf_nn i]
    cases b
    · rw [deviationCost_inoculationGame_false G C L p i]
      rcases eq_or_lt_of_le (hpt_nn i) with hze | hpos
      · have hf1 : p i false = 1 := by linarith [hbool i]
        rw [← hze, hf1]; linarith
      · rcases eq_or_lt_of_le hle1 with hone | hlt
        · have hf0 : p i false = 0 := by linarith [hbool i]
          rw [hone, hf0]
          have := (hle_iff i).mpr (h1 hone)
          linarith
        · have heq := hint ⟨hpos, hlt⟩
          have hCL : C = L * expectedCompSize G p i / (Fintype.card V : ℝ) := by
            rw [heq]; field_simp
          rw [← hCL, ← add_mul, hbool i, one_mul]
    · rw [deviationCost_inoculationGame_true G C L hsum i]
      rcases eq_or_lt_of_le (hpt_nn i) with hze | hpos
      · have hf1 : p i false = 1 := by linarith [hbool i]
        rw [← hze, hf1]
        have := (hge_iff i).mpr (h0 hze.symm)
        linarith
      · rcases eq_or_lt_of_le hle1 with hone | hlt
        · have hf0 : p i false = 0 := by linarith [hbool i]
          rw [hone, hf0]; linarith
        · have heq := hint ⟨hpos, hlt⟩
          have hCL : C = L * expectedCompSize G p i / (Fintype.card V : ℝ) := by
            rw [heq]; field_simp
          rw [← hCL, ← add_mul, hbool i, one_mul]

/-- **Corollary `cor:simpleNashUB`** (`main.tex:207-215`, Aspnes et al. 2006): for any graph `G`
and costs `C, L > 0`, every Nash equilibrium has social cost at most `min C L * n`. -/
theorem expectedSocialCost_le_min_mul_card_of_isMixedNash [Nonempty V] (G : SimpleGraph V)
    {C L : ℝ} (hL : 0 < L) {p : V → Bool → ℝ} (hp : (inoculationGame G C L).IsMixedNash p) :
    expectedSocialCost (inoculationGame G C L) p ≤ min C L * (Fintype.card V : ℝ) := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∀ j, ∑ b, p j b = 1 := fun j ↦ (hp.1 j).sum_eq_one
  unfold expectedSocialCost
  calc ∑ i : V, (inoculationGame G C L).expectedCost p i
      ≤ ∑ _i : V, min C L := by
        refine Finset.sum_le_sum fun i _ ↦ le_min ?_ ?_
        · calc (inoculationGame G C L).expectedCost p i
              ≤ (inoculationGame G C L).deviationCost p i true := hp.2 i true
            _ = C := deviationCost_inoculationGame_true G C L hsum i
        · calc (inoculationGame G C L).expectedCost p i
              ≤ (inoculationGame G C L).deviationCost p i false := hp.2 i false
            _ = L * expectedCompSize G p i / (Fintype.card V : ℝ) :=
                deviationCost_inoculationGame_false G C L p i
            _ ≤ L * (Fintype.card V : ℝ) / (Fintype.card V : ℝ) := by
                gcongr
                exact expectedCompSize_le_card G hp.1 i
            _ = L := by field_simp
    _ = min C L * (Fintype.card V : ℝ) := by simp [mul_comm]

/-- Consequently, `worstNashCost (inoculationGame G C L) ≤ min C L * n`. -/
theorem worstNashCost_inoculationGame_le [Nonempty V] (G : SimpleGraph V) {C L : ℝ}
    (hL : 0 < L) :
    worstNashCost (inoculationGame G C L) ≤ min C L * (Fintype.card V : ℝ) :=
  worstNashCost_le_of_forall_isMixedNash _ fun _ hp ↦
    expectedSocialCost_le_min_mul_card_of_isMixedNash G hL hp

/-- When `C, L > 0` and `V` is nonempty, the optimal social cost of the inoculation game is
strictly positive (`main.tex:225`, footnote 2). -/
theorem optCost_inoculationGame_pos [Nonempty V] (G : SimpleGraph V) {C L : ℝ}
    (hC : 0 < C) (hL : 0 < L) :
    0 < optCost (inoculationGame G C L) := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : 0 < min C (L / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) :=
    mul_pos (lt_min hC (div_pos hL hn)) hn
  refine lt_of_lt_of_le hpos (le_optCost_of_forall_pure _ fun s ↦ ?_)
  unfold CostGame.socialCost
  calc min C (L / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)
      = ∑ _i : V, min C (L / (Fintype.card V : ℝ)) := by simp [mul_comm]
    _ ≤ ∑ i : V, (inoculationGame G C L).cost i s := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [inoculationGame_cost]
        split_ifs with hsi
        · exact min_le_left _ _
        · have hsf : s i = false := Bool.eq_false_iff.mpr hsi
          have h1 : (1 : ℝ) ≤ (compSize G s i : ℝ) := by
            exact_mod_cast one_le_compSize G hsf
          refine (min_le_right _ _).trans ?_
          rw [div_le_div_iff_of_pos_right hn]
          nlinarith

/-- **Equation `eq:poaUB`** (`main.tex:236`): `PoA(G) ≤ min C L * n / optCost`. -/
theorem inoculationPoA_le_min_mul_card_div_optCost [Nonempty V] (G : SimpleGraph V)
    {C L : ℝ} (hC : 0 < C) (hL : 0 < L) :
    inoculationPoA G C L ≤ min C L * (Fintype.card V : ℝ) / optCost (inoculationGame G C L) := by
  unfold inoculationPoA priceOfAnarchy
  exact div_le_div_of_nonneg_right (worstNashCost_inoculationGame_le G hL)
    (optCost_inoculationGame_pos G hC hL).le

/-- When `L ≤ C`, the all-zero pure strategy (no node inoculates) is a pure Nash equilibrium. -/
theorem isPureNash_allFalse_of_le [Nonempty V] (G : SimpleGraph V) {C L : ℝ}
    (hL : 0 < L) (hLC : L ≤ C) :
    (inoculationGame G C L).IsPureNash (fun _ ↦ false) := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  intro i b
  cases b
  · rw [Function.update_eq_self]
  · simp only [inoculationGame_cost, Bool.false_eq_true, ↓reduceIte, Function.update_self]
    calc L * (compSize G (fun _ ↦ false) i : ℝ) / (Fintype.card V : ℝ)
        ≤ L * (Fintype.card V : ℝ) / (Fintype.card V : ℝ) := by
          gcongr
          exact_mod_cast compSize_le_card G (fun _ ↦ false) i
      _ = L := by field_simp
      _ ≤ C := hLC

/-- On a connected graph with `L ≤ C`, the all-zero strategy has social cost `L * n` and realizes
`worstNashCost = L * n`. -/
theorem worstNashCost_eq_mul_card_of_connected_of_le {G : SimpleGraph V} (hG : G.Connected)
    {C L : ℝ} (hL : 0 < L) (hLC : L ≤ C) :
    worstNashCost (inoculationGame G C L) = L * (Fintype.card V : ℝ) := by
  have : Nonempty V := hG.nonempty
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply le_antisymm
  · calc worstNashCost (inoculationGame G C L)
        ≤ min C L * (Fintype.card V : ℝ) := worstNashCost_inoculationGame_le G hL
      _ = L * (Fintype.card V : ℝ) := by rw [min_eq_right hLC]
  · have hsc : (inoculationGame G C L).socialCost (fun _ ↦ false) = L * (Fintype.card V : ℝ) := by
      unfold CostGame.socialCost
      simp only [inoculationGame_cost, Bool.false_eq_true, ↓reduceIte,
        compSize_allFalse_of_connected hG]
      simp [mul_div_cancel_right₀ L hn, mul_comm]
    rw [← hsc]
    exact socialCost_le_worstNashCost_of_isPureNash _ (isPureNash_allFalse_of_le G hL hLC)

/-- When `C ≤ L / n`, the all-one pure strategy (every node inoculates) is a pure Nash equilibrium
of social cost `C * n` (`main.tex:300`). -/
theorem isPureNash_allTrue_of_le (G : SimpleGraph V) {C L : ℝ}
    (hCL : C ≤ L / (Fintype.card V : ℝ)) :
    (inoculationGame G C L).IsPureNash (fun _ ↦ true) := by
  intro i b
  cases b
  · simp only [inoculationGame_cost, ↓reduceIte, Function.update_self, Bool.false_eq_true,
      compSize_update_allTrue, Nat.cast_one, mul_one]
    exact hCL
  · rw [Function.update_eq_self]

/-- Lower bound on `inoculationPoA` on a connected graph with `L ≤ C` from any single pure strategy
profile `s`. -/
theorem inoculationPoA_ge_of_connected_of_pure {G : SimpleGraph V} (hG : G.Connected)
    {C L : ℝ} (hC : 0 < C) (hL : 0 < L) (hLC : L ≤ C) (s : V → Bool) :
    L * (Fintype.card V : ℝ) / (inoculationGame G C L).socialCost s ≤ inoculationPoA G C L := by
  have : Nonempty V := hG.nonempty
  unfold inoculationPoA priceOfAnarchy
  rw [worstNashCost_eq_mul_card_of_connected_of_le hG hL hLC]
  have hopt_pos : 0 < optCost (inoculationGame G C L) := optCost_inoculationGame_pos G hC hL
  exact div_le_div_of_nonneg_left (by positivity) hopt_pos (optCost_le_socialCost _ s)

end InoculationGameMixed

end Papers.arxiv_2304_12303
