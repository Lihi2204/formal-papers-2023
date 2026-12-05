module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Josh Ascher, Kirk Pruhs,
   "Resource Augmentation Analysis of the Greedy Algorithm for the Online Transportation
   Problem", arXiv:2307.08832, https://arxiv.org/abs/2307.08832. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Online Transportation Problem: Instances, Assignments, and Greedy Policy

This module defines instances of the online transportation problem in a (pseudo)metric space,
valid assignments with capacity augmentation factor `k`, the greedy online policy `GREEDY_k`,
and the offline optimal cost `OPT(I)`, matching Section 1 of Arndt, Ascher, and Pruhs
(`arXiv:2307.08832`).

## Main definitions

* `Papers.arxiv_2307_08832.TransportationInstance`: an instance of the online transportation
  problem consisting of server site locations, integer server capacities, and an ordered sequence
  of arriving requests in a metric space `M`.
* `Papers.arxiv_2307_08832.loadBefore`: number of requests strictly prior to `i` assigned to
  server site `j`.
* `Papers.arxiv_2307_08832.totalLoad`: total number of requests assigned to server site `j`.
* `Papers.arxiv_2307_08832.TransportationInstance.IsValidAssignment`: validity of an
  assignment under capacity augmentation factor `k`.
* `Papers.arxiv_2307_08832.TransportationInstance.IsGreedyAssignment`: the greedy online
  algorithm with resource augmentation factor `k`, assigning each request to a nearest unfull
  server site.
* `Papers.arxiv_2307_08832.TransportationInstance.cost`: total distance cost of an assignment.
* `Papers.arxiv_2307_08832.TransportationInstance.optCost`: offline optimal cost `OPT(I)`.

## Main results

* `Papers.arxiv_2307_08832.TransportationInstance.isFeasible_iff`: an instance admits a valid
  offline assignment if and only if the number of requests does not exceed total server capacity.
* `Papers.arxiv_2307_08832.TransportationInstance.exists_optAssignment`: every feasible
  instance attains its optimal offline cost `optCost`.
* `Papers.arxiv_2307_08832.TransportationInstance.exists_greedyAssignment`: every feasible
  instance admits a `k`-augmented greedy assignment for any `k ≥ 1`.
-/

public section

namespace Papers.arxiv_2307_08832

/-- An instance of the online transportation problem in a space `M`.
Server sites are indexed by `Fin numServers` with locations `serverLoc` and offline capacities
`serverCap`, and requests arrive sequentially indexed by `Fin numRequests` at locations `reqLoc`. -/
@[ext]
structure TransportationInstance (M : Type*) where
  /-- Number of server sites (`m`). -/
  numServers : ℕ
  /-- Number of arriving requests (`n`). -/
  numRequests : ℕ
  /-- Metric-space location of each server site `s_j`. -/
  serverLoc : Fin numServers → M
  /-- Offline capacity `a_j` of each server site `s_j`. -/
  serverCap : Fin numServers → ℕ
  /-- Metric-space location of each arriving request `r_i`. -/
  reqLoc : Fin numRequests → M

/-- The number of requests arriving strictly before `i` that assignment `σ` assigns to server
site `j`. -/
def loadBefore {n m : ℕ} (σ : Fin n → Fin m) (j : Fin m) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun p : Fin n ↦ p < i ∧ σ p = j).card

/-- The total number of requests that assignment `σ` assigns to server site `j`. -/
def totalLoad {n m : ℕ} (σ : Fin n → Fin m) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun p : Fin n ↦ σ p = j).card

/-- Explicit cardinality formula for `loadBefore`. -/
theorem loadBefore_eq_card {n m : ℕ} (σ : Fin n → Fin m) (j : Fin m) (i : Fin n) :
    loadBefore σ j i = (Finset.univ.filter fun p : Fin n ↦ p < i ∧ σ p = j).card := by
  rfl

/-- Explicit cardinality formula for `totalLoad`. -/
theorem totalLoad_eq_card {n m : ℕ} (σ : Fin n → Fin m) (j : Fin m) :
    totalLoad σ j = (Finset.univ.filter fun p : Fin n ↦ σ p = j).card := by
  rfl

/-- Prior load at site `j` before request `i` is bounded by total load at `j`. -/
theorem loadBefore_le_totalLoad {n m : ℕ} (σ : Fin n → Fin m) (j : Fin m) (i : Fin n) :
    loadBefore σ j i ≤ totalLoad σ j := by
  unfold loadBefore totalLoad
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact hp.2

/-- Prior load at the assigned site `σ i` before request `i` is strictly less than its total
load. -/
theorem loadBefore_lt_totalLoad {n m : ℕ} (σ : Fin n → Fin m) (i : Fin n) :
    loadBefore σ (σ i) i < totalLoad σ (σ i) := by
  unfold loadBefore totalLoad
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.2
  · intro heq
    have hi : i ∈ Finset.univ.filter (fun p : Fin n ↦ σ p = σ i) := by
      simp
    rw [← heq] at hi
    simp at hi

/-- Prior load is strictly increasing along requests assigned to the same server site. -/
theorem loadBefore_strictMono_on_fiber {n m : ℕ} (σ : Fin n → Fin m)
    {i₁ i₂ : Fin n} (hσ : σ i₁ = σ i₂) (hlt : i₁ < i₂) :
    loadBefore σ (σ i₁) i₁ < loadBefore σ (σ i₂) i₂ := by
  rw [hσ]
  unfold loadBefore
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨lt_trans hp.1 hlt, hp.2⟩
  · intro heq
    have hi₁ : i₁ ∈ Finset.univ.filter (fun p : Fin n ↦ p < i₂ ∧ σ p = σ i₂) := by
      simp [hlt, hσ]
    rw [← heq] at hi₁
    simp at hi₁

/-- Total loads across all server sites sum to the number of requests. -/
theorem sum_totalLoad {n m : ℕ} (σ : Fin n → Fin m) :
    ∑ j : Fin m, totalLoad σ j = n := by
  unfold totalLoad
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin m))) (f := σ) (fun _ _ ↦ Finset.mem_univ _)
  simpa using h.symm

/-- Prior loads before request `i` across all server sites sum to `i.1`. -/
theorem sum_loadBefore {n m : ℕ} (σ : Fin n → Fin m) (i : Fin n) :
    ∑ j : Fin m, loadBefore σ j i = i.1 := by
  have hpart :
      ∑ j : Fin m, loadBefore σ j i = (Finset.univ.filter fun p : Fin n ↦ p < i).card := by
    unfold loadBefore
    have h := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun p : Fin n ↦ p < i)
      (t := (Finset.univ : Finset (Fin m))) (f := σ) (fun _ _ ↦ Finset.mem_univ _)
    rw [h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    ext p
    simp [and_comm]
  rw [hpart]
  have hIio : (Finset.univ.filter fun p : Fin n ↦ p < i) = Finset.Iio i := by
    ext p
    simp
  rw [hIio, Fin.card_Iio]

/-- Capacity bounds on total loads are equivalent to every request arriving at a site whose prior
load is strictly below capacity. -/
theorem totalLoad_le_iff_loadBefore_lt {n m : ℕ} (σ : Fin n → Fin m) (cap : Fin m → ℕ) :
    (∀ j, totalLoad σ j ≤ cap j) ↔ ∀ i, loadBefore σ (σ i) i < cap (σ i) := by
  constructor
  · intro h i
    exact lt_of_lt_of_le (loadBefore_lt_totalLoad σ i) (h (σ i))
  · intro h j
    set S := Finset.univ.filter (fun p : Fin n ↦ σ p = j)
    by_cases hS : S.Nonempty
    · let imax := S.max' hS
      have himax_mem : imax ∈ S := S.max'_mem hS
      have hσimax : σ imax = j := (Finset.mem_filter.mp himax_mem).2
      have hlt : loadBefore σ j imax < cap j := by
        simpa [hσimax] using h imax
      have hsub : S.erase imax = Finset.univ.filter (fun p : Fin n ↦ p < imax ∧ σ p = j) := by
        ext p
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S]
        constructor
        · rintro ⟨hne, hσp⟩
          have hle : p ≤ imax := S.le_max' p (by simp [S, hσp])
          exact ⟨lt_of_le_of_ne hle hne, hσp⟩
        · rintro ⟨hp, hσp⟩
          exact ⟨ne_of_lt hp, hσp⟩
      have hcard : S.card = loadBefore σ j imax + 1 := by
        unfold loadBefore
        rw [← hsub, Finset.card_erase_add_one himax_mem]
      change S.card ≤ cap j
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      change S.card ≤ cap j
      simp [hS]

/-- Total load at most `1` at every server site is equivalent to injectivity of `τ`. -/
theorem totalLoad_le_one_iff_injective {n m : ℕ} (τ : Fin n → Fin m) :
    (∀ j, totalLoad τ j ≤ 1) ↔ Function.Injective τ := by
  constructor
  · intro h i₁ i₂ heq
    by_contra hne
    have hsub : ({i₁, i₂} : Finset (Fin n)) ⊆ Finset.univ.filter (fun p ↦ τ p = τ i₁) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · simp
      · simp [heq]
    have hcard : 2 ≤ totalLoad τ (τ i₁) := by
      calc
        2 = ({i₁, i₂} : Finset (Fin n)).card := (Finset.card_pair hne).symm
        _ ≤ totalLoad τ (τ i₁) := Finset.card_le_card hsub
    have hle := h (τ i₁)
    omega
  · intro hinj j
    unfold totalLoad
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hinj (ha.trans hb.symm)

namespace TransportationInstance

variable {M : Type*}

/-- An assignment `σ` is valid for instance `I` with capacity augmentation factor `k` if every
server site `j` receives at most `k * I.serverCap j` requests. -/
def IsValidAssignment (I : TransportationInstance M) (k : ℕ)
    (σ : Fin I.numRequests → Fin I.numServers) : Prop :=
  ∀ j : Fin I.numServers, totalLoad σ j ≤ k * I.serverCap j

/-- Characterization of `IsValidAssignment`. -/
theorem isValidAssignment_iff (I : TransportationInstance M) (k : ℕ)
    (σ : Fin I.numRequests → Fin I.numServers) :
    I.IsValidAssignment k σ ↔ ∀ j : Fin I.numServers, totalLoad σ j ≤ k * I.serverCap j := by
  rfl

/-- An instance is feasible if it admits at least one valid offline assignment (`k = 1`). -/
def IsFeasible (I : TransportationInstance M) : Prop :=
  ∃ τ : Fin I.numRequests → Fin I.numServers, I.IsValidAssignment 1 τ

/-- Validity of an assignment under augmentation `k` is equivalent to every request arriving at
an unfull server site. -/
theorem isValidAssignment_iff_loadBefore_lt (I : TransportationInstance M) (k : ℕ)
    (σ : Fin I.numRequests → Fin I.numServers) :
    I.IsValidAssignment k σ ↔ ∀ i, loadBefore σ (σ i) i < k * I.serverCap (σ i) :=
  totalLoad_le_iff_loadBefore_lt σ (fun j ↦ k * I.serverCap j)

/-- For a unit-capacity instance (`a_j = 1`), offline validity is equivalent to injectivity. -/
theorem isValidAssignment_unitCap_iff_injective (I : TransportationInstance M)
    (hcap : ∀ j, I.serverCap j = 1) (τ : Fin I.numRequests → Fin I.numServers) :
    I.IsValidAssignment 1 τ ↔ Function.Injective τ := by
  unfold IsValidAssignment
  simp only [one_mul, hcap]
  exact totalLoad_le_one_iff_injective τ

/-- Any instance whose request count does not exceed total server capacity is feasible, and
conversely. -/
theorem isFeasible_iff (I : TransportationInstance M) :
    I.IsFeasible ↔ I.numRequests ≤ ∑ j : Fin I.numServers, I.serverCap j := by
  constructor
  · rintro ⟨τ, hτ⟩
    calc
      I.numRequests = ∑ j : Fin I.numServers, totalLoad τ j := (sum_totalLoad τ).symm
      _ ≤ ∑ j : Fin I.numServers, 1 * I.serverCap j := Finset.sum_le_sum fun j _ ↦ hτ j
      _ = ∑ j : Fin I.numServers, I.serverCap j := by simp
  · intro hle
    let e : (Σ j : Fin I.numServers, Fin (I.serverCap j)) ≃
        Fin (∑ j : Fin I.numServers, I.serverCap j) :=
      (Fintype.equivFin (Σ j : Fin I.numServers, Fin (I.serverCap j))).trans
        (finCongr (by simp [Fintype.card_sigma]))
    let τ : Fin I.numRequests → Fin I.numServers :=
      fun i ↦ (e.symm (Fin.castLE hle i)).1
    refine ⟨τ, fun j ↦ ?_⟩
    rw [one_mul]
    have hcard : totalLoad τ j ≤ Fintype.card (Fin (I.serverCap j)) := by
      unfold totalLoad
      classical
      have hinj : Set.InjOn (fun i : Fin I.numRequests ↦ e.symm (Fin.castLE hle i))
          (Finset.univ.filter fun p ↦ τ p = j) := by
        intro a _ b _ hab
        have hcast : Fin.castLE hle a = Fin.castLE hle b := e.symm.injective hab
        exact Fin.ext (by simpa using congrArg Fin.val hcast)
      have hsub : (Finset.univ.filter fun p ↦ τ p = j).image
          (fun i ↦ e.symm (Fin.castLE hle i)) ⊆
          (Finset.univ : Finset (Fin (I.serverCap j))).image
            (fun t ↦ (⟨j, t⟩ : Σ j' : Fin I.numServers, Fin (I.serverCap j'))) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        have hτi : (e.symm (Fin.castLE hle i)).1 = j := (Finset.mem_filter.mp hi).2
        generalize hq : e.symm (Fin.castLE hle i) = q at hτi ⊢
        rcases q with ⟨j', t'⟩
        dsimp only at hτi
        subst hτi
        exact Finset.mem_image.mpr ⟨t', Finset.mem_univ _, rfl⟩
      calc
        (Finset.univ.filter fun p ↦ τ p = j).card
            = ((Finset.univ.filter fun p ↦ τ p = j).image
                (fun i ↦ e.symm (Fin.castLE hle i))).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.univ : Finset (Fin (I.serverCap j))).image
                (fun t ↦ (⟨j, t⟩ : Σ j' : Fin I.numServers, Fin (I.serverCap j')))).card :=
              Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin (I.serverCap j))).card := Finset.card_image_le
        _ = Fintype.card (Fin (I.serverCap j)) := Finset.card_univ
    simpa using hcard

section Metric

variable [PseudoMetricSpace M]

/-- The total distance cost incurred by assignment `σ` on instance `I`:
`∑ i, d(s_{σ(i)}, r_i)`. -/
def cost (I : TransportationInstance M) (σ : Fin I.numRequests → Fin I.numServers) : ℝ :=
  ∑ i : Fin I.numRequests, dist (I.serverLoc (σ i)) (I.reqLoc i)

/-- Explicit sum formula for assignment cost. -/
theorem cost_eq_sum (I : TransportationInstance M) (σ : Fin I.numRequests → Fin I.numServers) :
    I.cost σ = ∑ i : Fin I.numRequests, dist (I.serverLoc (σ i)) (I.reqLoc i) := by
  rfl

/-- The cost of any assignment is nonnegative. -/
theorem cost_nonneg (I : TransportationInstance M) (σ : Fin I.numRequests → Fin I.numServers) :
    0 ≤ I.cost σ :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- An assignment `σ` is a valid `k`-augmented greedy assignment (`GREEDY_k`) if it respects
the augmented capacities `k * a_j` and assigns every request `r_i` to a nearest server site
among those that still have unused capacity when `r_i` arrives. -/
def IsGreedyAssignment (I : TransportationInstance M) (k : ℕ)
    (σ : Fin I.numRequests → Fin I.numServers) : Prop :=
  I.IsValidAssignment k σ ∧
    ∀ (i : Fin I.numRequests) (j : Fin I.numServers),
      loadBefore σ j i < k * I.serverCap j →
      dist (I.serverLoc (σ i)) (I.reqLoc i) ≤ dist (I.serverLoc j) (I.reqLoc i)

/-- Characterization of `IsGreedyAssignment`. -/
theorem isGreedyAssignment_iff (I : TransportationInstance M) (k : ℕ)
    (σ : Fin I.numRequests → Fin I.numServers) :
    I.IsGreedyAssignment k σ ↔
      I.IsValidAssignment k σ ∧
        ∀ (i : Fin I.numRequests) (j : Fin I.numServers),
          loadBefore σ j i < k * I.serverCap j →
          dist (I.serverLoc (σ i)) (I.reqLoc i) ≤ dist (I.serverLoc j) (I.reqLoc i) := by
  rfl

/-- The set of costs of all valid offline assignments (`k = 1`). -/
def offlineCostSet (I : TransportationInstance M) : Set ℝ :=
  { c : ℝ | ∃ τ : Fin I.numRequests → Fin I.numServers, I.IsValidAssignment 1 τ ∧ c = I.cost τ }

/-- The offline optimal cost `OPT(I)` of instance `I`, defined as the infimum of `I.cost τ`
over all valid offline assignments `τ`. -/
noncomputable def optCost (I : TransportationInstance M) : ℝ :=
  sInf I.offlineCostSet

/-- The set of achievable offline costs is finite. -/
theorem offlineCostSet_finite (I : TransportationInstance M) : I.offlineCostSet.Finite := by
  refine (Set.toFinite (Set.range I.cost)).subset ?_
  rintro c ⟨τ, _, rfl⟩
  exact ⟨τ, rfl⟩

/-- The set of achievable offline costs is bounded below by `0`. -/
theorem offlineCostSet_bddBelow (I : TransportationInstance M) : BddBelow I.offlineCostSet :=
  ⟨0, by rintro c ⟨τ, _, rfl⟩; exact I.cost_nonneg τ⟩

/-- A feasible instance has a nonempty set of achievable offline costs. -/
theorem offlineCostSet_nonempty (I : TransportationInstance M) (hI : I.IsFeasible) :
    I.offlineCostSet.Nonempty := by
  rcases hI with ⟨τ, hτ⟩
  exact ⟨I.cost τ, τ, hτ, rfl⟩

/-- The optimal offline cost does not exceed the cost of any valid offline assignment. -/
theorem optCost_le (I : TransportationInstance M) {τ : Fin I.numRequests → Fin I.numServers}
    (hτ : I.IsValidAssignment 1 τ) : I.optCost ≤ I.cost τ :=
  csInf_le I.offlineCostSet_bddBelow ⟨τ, hτ, rfl⟩

/-- A lower bound on all valid offline assignments is a lower bound on `optCost`. -/
theorem le_optCost (I : TransportationInstance M) (hI : I.IsFeasible) {c : ℝ}
    (hc : ∀ τ, I.IsValidAssignment 1 τ → c ≤ I.cost τ) : c ≤ I.optCost :=
  le_csInf (I.offlineCostSet_nonempty hI) (by rintro _ ⟨τ, hτ, rfl⟩; exact hc τ hτ)

/-- The optimal offline cost of a feasible instance is nonnegative. -/
theorem optCost_nonneg (I : TransportationInstance M) (hI : I.IsFeasible) : 0 ≤ I.optCost :=
  I.le_optCost hI fun τ _ ↦ I.cost_nonneg τ

/-- Every feasible instance attains its offline optimal cost `optCost` at some valid offline
assignment `τ`. -/
theorem exists_optAssignment (I : TransportationInstance M) (hI : I.IsFeasible) :
    ∃ τ : Fin I.numRequests → Fin I.numServers, I.IsValidAssignment 1 τ ∧ I.cost τ = I.optCost := by
  classical
  let S : Finset ℝ := I.offlineCostSet_finite.toFinset
  have hS_ne : S.Nonempty := by
    rcases I.offlineCostSet_nonempty hI with ⟨c, hc⟩
    exact ⟨c, I.offlineCostSet_finite.mem_toFinset.mpr hc⟩
  let m : ℝ := S.min' hS_ne
  have hm_mem : m ∈ I.offlineCostSet :=
    I.offlineCostSet_finite.mem_toFinset.mp (S.min'_mem hS_ne)
  have hm_eq : m = I.optCost := by
    apply le_antisymm
    · refine le_csInf (I.offlineCostSet_nonempty hI) fun c hc ↦ ?_
      exact S.min'_le c (I.offlineCostSet_finite.mem_toFinset.mpr hc)
    · exact csInf_le I.offlineCostSet_bddBelow hm_mem
  rcases hm_mem with ⟨τ, hτ, hcost⟩
  exact ⟨τ, hτ, hcost.symm.trans hm_eq⟩

/-- Every feasible instance with augmentation factor `k ≥ 1` admits at least one greedy
assignment `σ`. -/
theorem exists_greedyAssignment (I : TransportationInstance M) (hI : I.IsFeasible)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ σ : Fin I.numRequests → Fin I.numServers, I.IsGreedyAssignment k σ := by
  classical
  have hsum : I.numRequests ≤ ∑ j : Fin I.numServers, k * I.serverCap j := by
    have hle := I.isFeasible_iff.mp hI
    calc
      I.numRequests ≤ ∑ j : Fin I.numServers, I.serverCap j := hle
      _ ≤ ∑ j : Fin I.numServers, k * I.serverCap j :=
        Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left _ (by omega)
  -- Construct prefix assignments for the first `t ≤ I.numRequests` requests by induction on `t`.
  suffices ∀ (t : ℕ) (ht : t ≤ I.numRequests),
      ∃ σ : Fin t → Fin I.numServers,
        (∀ j, (Finset.univ.filter fun p : Fin t ↦ σ p = j).card ≤ k * I.serverCap j) ∧
        (∀ (i : Fin t) (j : Fin I.numServers),
          (Finset.univ.filter fun p : Fin t ↦ p < i ∧ σ p = j).card < k * I.serverCap j →
          dist (I.serverLoc (σ i)) (I.reqLoc (Fin.castLE ht i)) ≤
            dist (I.serverLoc j) (I.reqLoc (Fin.castLE ht i))) by
    rcases this I.numRequests le_rfl with ⟨σ, hval, hgr⟩
    refine ⟨σ, hval, fun i j hj ↦ ?_⟩
    exact hgr i j hj
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun j ↦ by simp, fun i ↦ Fin.elim0 i⟩
  | succ t ih =>
    intro ht
    rcases ih (Nat.le_of_succ_le ht) with ⟨σ, hval, hgr⟩
    let load : Fin I.numServers → ℕ :=
      fun j ↦ (Finset.univ.filter fun p : Fin t ↦ σ p = j).card
    have hsum_load : ∑ j : Fin I.numServers, load j = t := sum_totalLoad σ
    let unfull : Finset (Fin I.numServers) :=
      Finset.univ.filter fun j ↦ load j < k * I.serverCap j
    have hunfull_nonempty : unfull.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall : ∀ j : Fin I.numServers, k * I.serverCap j ≤ load j := by
        intro j
        by_contra hlt
        push Not at hlt
        have hj : j ∈ unfull := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        rw [hempty] at hj
        exact Finset.notMem_empty _ hj
      have hge : ∑ j : Fin I.numServers, k * I.serverCap j ≤ t := by
        calc
          ∑ j : Fin I.numServers, k * I.serverCap j ≤ ∑ j : Fin I.numServers, load j :=
            Finset.sum_le_sum fun j _ ↦ hall j
          _ = t := hsum_load
      omega
    let req_t : Fin I.numRequests := ⟨t, ht⟩
    obtain ⟨j₀, hj₀_mem, hj₀_min⟩ :=
      Finset.exists_min_image unfull (fun j ↦ dist (I.serverLoc j) (I.reqLoc req_t))
        hunfull_nonempty
    let σ' : Fin (t + 1) → Fin I.numServers := Fin.snoc σ j₀
    have hload_prev : ∀ (j : Fin I.numServers) (i : Fin t),
        (Finset.univ.filter fun p : Fin (t + 1) ↦ p < i.castSucc ∧ σ' p = j).card =
          (Finset.univ.filter fun p : Fin t ↦ p < i ∧ σ p = j).card := by
      intro j i
      refine Finset.card_bij (fun p hp ↦ ⟨p.1, lt_trans (Finset.mem_filter.mp hp).2.1 i.2⟩)
        ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, hlt, hσp⟩
        have hcast : (⟨p.1, lt_trans hlt i.2⟩ : Fin t).castSucc = p := Fin.ext rfl
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩
        dsimp only [σ'] at hσp
        rw [← hcast, Fin.snoc_castSucc] at hσp
        exact hσp
      · intro p₁ _ p₂ _ heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, hlt, hσp⟩
        refine ⟨p.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩, Fin.ext rfl⟩
        simpa [σ'] using hσp
    have hload_last : ∀ j : Fin I.numServers,
        (Finset.univ.filter fun p : Fin (t + 1) ↦ p < Fin.last t ∧ σ' p = j).card = load j := by
      intro j
      refine Finset.card_bij (fun p hp ↦ ⟨p.1, (Finset.mem_filter.mp hp).2.1⟩) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, hlt, hσp⟩
        have hcast : (⟨p.1, hlt⟩ : Fin t).castSucc = p := Fin.ext rfl
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [σ'] at hσp
        rw [← hcast, Fin.snoc_castSucc] at hσp
        exact hσp
      · intro p₁ _ p₂ _ heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, hσp⟩
        refine ⟨p.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2, ?_⟩, Fin.ext rfl⟩
        simpa [σ'] using hσp
    refine ⟨σ', ?_, ?_⟩
    · intro j
      have hcard :
          (Finset.univ.filter fun p : Fin (t + 1) ↦ σ' p = j).card =
            load j + if j₀ = j then 1 else 0 := by
        rw [← hload_last j]
        have hsplit :
            (Finset.univ.filter fun p : Fin (t + 1) ↦ σ' p = j) =
              (Finset.univ.filter fun p : Fin (t + 1) ↦ p < Fin.last t ∧ σ' p = j) ∪
              (if j₀ = j then {Fin.last t} else ∅) := by
          ext p
          by_cases hlast : p = Fin.last t
          · subst hlast
            by_cases hjeq : j₀ = j <;> simp [σ', hjeq]
          · have hlt : p < Fin.last t := lt_of_le_of_ne (Fin.le_last p) hlast
            by_cases hjeq : j₀ = j <;> simp [hlt, hlast, hjeq]
        have hdisj : Disjoint
            (Finset.univ.filter fun p : Fin (t + 1) ↦ p < Fin.last t ∧ σ' p = j)
            (if j₀ = j then {Fin.last t} else ∅) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          by_cases hjeq : j₀ = j
          · simp only [hjeq, ite_true, Finset.mem_singleton] at hp2
            subst hp2
            simp at hp1
          · simp [hjeq] at hp2
        rw [hsplit, Finset.card_union_of_disjoint hdisj]
        by_cases hjeq : j₀ = j <;> simp [hjeq]
      rw [hcard]
      by_cases hjeq : j₀ = j
      · subst hjeq
        have hj₀_lt : load j₀ < k * I.serverCap j₀ := (Finset.mem_filter.mp hj₀_mem).2
        simp only [ite_true]
        omega
      · simp only [hjeq, ite_false, add_zero]
        exact hval j
    · intro i j
      refine Fin.lastCases ?_ ?_ i
      · intro hj
        rw [hload_last j] at hj
        have hj_mem : j ∈ unfull := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        have hmin :
            dist (I.serverLoc j₀) (I.reqLoc req_t) ≤ dist (I.serverLoc j) (I.reqLoc req_t) :=
          hj₀_min j hj_mem
        have hlast_eq : Fin.castLE ht (Fin.last t) = req_t := Fin.ext rfl
        rw [hlast_eq]
        dsimp only [σ']
        rw [Fin.snoc_last]
        exact hmin
      · intro i' hj
        rw [hload_prev j i'] at hj
        simpa [σ'] using hgr i' j hj

end Metric

end TransportationInstance

end Papers.arxiv_2307_08832
