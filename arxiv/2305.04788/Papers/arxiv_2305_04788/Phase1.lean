module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Jugal Garg, Kurt Mehlhorn, Ruta Mehta, "Fair and Efficient Allocation of Indivisible Chores
   with Surplus", arXiv:2305.04788, https://arxiv.org/abs/2305.04788. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04788.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 1 of Algorithm 1 (`fairAndEfficient`)

This module formalizes Phase 1 of Algorithm 1 (`\label{existence-alg}`, `main.tex:305-341`),
Observations 1 and 2 (`\label{lowe-p}`, `main.tex:365-382`), and
Lemma 2 (`\label{claim-3}`, `main.tex:384-405`) of *Fair and Efficient Allocation of Indivisible
Chores with Surplus* (`arXiv:2305.04788`).

## Main definitions

* `Papers.arxiv_2305_04788.surplusEps`: the approximation parameter `ε = 1 / (5 * n * m)`.
* `Papers.arxiv_2305_04788.Phase1State`, `Papers.arxiv_2305_04788.Phase1Inv`: state and
  maintained invariant of Phase 1.
* `Papers.arxiv_2305_04788.phase1Step1`, `Papers.arxiv_2305_04788.phase1Step2`,
  `Papers.arxiv_2305_04788.phase1`: Steps 1 and 2 and the `≤ m`-iteration Phase 1 loop.

## Main results

* `Papers.arxiv_2305_04788.phase1_income_ge`: Observation 1,
  `p(y_i) ≥ 1 - ε` throughout Phase 1.
* `Papers.arxiv_2305_04788.phase1_income_le`: Observation 2,
  `p(y_i) ≤ 1 + (2n - 1) ε` throughout Phase 1.
* `Papers.arxiv_2305_04788.phase1_choreNeighbors_nonempty`: Lemma 2,
  every unallocated chore has nonempty neighborhood (in fact at least two neighbors) before
  Phase 2.
-/

public section

namespace Papers.arxiv_2305_04788

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Approximation parameter, neighborhoods, and pigeonhole arithmetic -/

/-- The CEEI approximation parameter `ε = 1 / (5 * n * m)` used in Algorithm 1
(`main.tex:63, 323`). -/
@[expose] noncomputable def surplusEps (n m : ℕ) : ℝ :=
  1 / (5 * (n : ℝ) * (m : ℝ))

/-- Neighbor set `N_c = {i ∈ [n] | y i c > 0}` of chore `c` in `paymentGraph y`. -/
noncomputable def choreNeighbors {n m : ℕ} (y : Fin n → Fin m → ℝ)
    (c : Fin m) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ 0 < y i c

/-- Neighbor set `N_i = {c ∈ [m] | y i c > 0}` of agent `i` in `paymentGraph y`. -/
noncomputable def agentNeighbors {n m : ℕ} (y : Fin n → Fin m → ℝ)
    (i : Fin n) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun c ↦ 0 < y i c

/-- Membership characterization for `choreNeighbors`. -/
theorem mem_choreNeighbors {n m : ℕ} {y : Fin n → Fin m → ℝ} {c : Fin m} {i : Fin n} :
    i ∈ choreNeighbors y c ↔ 0 < y i c := by
  classical
  simp [choreNeighbors]

/-- Membership characterization for `agentNeighbors`. -/
theorem mem_agentNeighbors {n m : ℕ} {y : Fin n → Fin m → ℝ} {i : Fin n} {c : Fin m} :
    c ∈ agentNeighbors y i ↔ 0 < y i c := by
  classical
  simp [agentNeighbors]

/-- `surplusEps n m` is strictly positive for `0 < n` and `0 < m`. -/
theorem surplusEps_pos {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : 0 < surplusEps n m := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  dsimp only [surplusEps]
  positivity

/-- `surplusEps n m ≤ 1 / 5` (hence `< 1`) for `0 < n` and `0 < m`. -/
theorem surplusEps_le_one_fifth {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    surplusEps n m ≤ 1 / 5 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  dsimp only [surplusEps]
  have h5 : (5 : ℝ) ≤ 5 * (n : ℝ) * (m : ℝ) := by nlinarith
  exact one_div_le_one_div_of_le (by norm_num) h5

/-- `surplusEps n m * (5 * n * m) = 1` for `0 < n` and `0 < m`. -/
theorem surplusEps_mul_five_nm {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    surplusEps n m * (5 * (n : ℝ) * (m : ℝ)) = 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  dsimp only [surplusEps]
  exact one_div_mul_cancel (by positivity)

/-- Core arithmetic inequality used in Lemma 2 (`main.tex:400-402`) and Observation 6
(`main.tex:433-435`): for `0 ≤ ε ≤ 1 / (5 * n * m)`,
`((m - 1) / m) * (1 + (2 * n - 1) * ε) < 1 - ε`. -/
theorem pigeonhole_bound_lt {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ surplusEps n m) :
    ((m : ℝ) - 1) / (m : ℝ) * (1 + (2 * (n : ℝ) - 1) * ε) < 1 - ε := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have h5nm_pos : (0 : ℝ) < 5 * (n : ℝ) * (m : ℝ) := by positivity
  have hε_mul : ε * (5 * (n : ℝ) * (m : ℝ)) ≤ 1 := by
    have h1 := (le_div_iff₀ h5nm_pos).mp hε
    linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ hm_pos]
  nlinarith

/-- Pigeonhole principle on a nonempty finite set of chores `S`: there exists `c* ∈ S` whose
removal leaves payment at most `((m - 1) / m) * p(S)`. -/
theorem exists_erase_payment_le_pigeonhole {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ c, 0 ≤ p c) {S : Finset (Fin m)} (hS : S.Nonempty) :
    ∃ c ∈ S, bundlePayment p (S.erase c) ≤ ((m : ℝ) - 1) / (m : ℝ) * bundlePayment p S := by
  obtain ⟨c, hc_mem, hc_max⟩ := Finset.exists_max_image S p hS
  refine ⟨c, hc_mem, ?_⟩
  have hcard_le : (S.card : ℝ) ≤ m := by
    have h1 : S.card ≤ m := by simpa using Finset.card_le_univ S
    exact_mod_cast h1
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum_le : bundlePayment p S ≤ (S.card : ℝ) * p c := by
    calc
      bundlePayment p S = ∑ c' ∈ S, p c' := rfl
      _ ≤ ∑ _c' ∈ S, p c := Finset.sum_le_sum fun c' hc' ↦ hc_max c' hc'
      _ = (S.card : ℝ) * p c := by simp
  have hpc_ge : bundlePayment p S / (m : ℝ) ≤ p c := by
    rw [div_le_iff₀ hm_pos]
    have hpc_nn : 0 ≤ p c := hp c
    nlinarith
  have herase : bundlePayment p (S.erase c) + p c = bundlePayment p S :=
    bundlePayment_erase_add p hc_mem
  have hfrac : ((m : ℝ) - 1) / (m : ℝ) * bundlePayment p S =
      bundlePayment p S - bundlePayment p S / (m : ℝ) := by
    field_simp [hm_pos.ne']
  linarith

/-! ### Phase 1 state, Step 2 condition, and invariants -/

/-- State of Phase 1 of Algorithm 1: current fractional allocation `y` (defining active graph
`G = paymentGraph y`) and current integral bundles `Y`. -/
@[ext]
structure Phase1State (n m : ℕ) where
  /-- Current fractional allocation `y` determining active payment graph `G = paymentGraph y`. -/
  y : Fin n → Fin m → ℝ
  /-- Integral bundles `Y_i` allocated so far during Phase 1. -/
  Y : Fin n → Finset (Fin m)

/-- Edge deletion condition in Step 2 of Algorithm 1 (`main.tex:308, 334`): removing any chore
`c'` from `Y_i ∪ {c}` leaves payment strictly above `1 - ε`. -/
@[expose] def step2Cond {n m : ℕ} (p : Fin m → ℝ) (ε : ℝ)
    (Y : Fin n → Finset (Fin m)) (i : Fin n) (c : Fin m) : Prop :=
  ∀ c' ∈ insert c (Y i), 1 - ε < bundlePayment p ((insert c (Y i)).erase c')

/-- Negation characterization of `step2Cond`. -/
theorem not_step2Cond_iff {n m : ℕ} {p : Fin m → ℝ} {ε : ℝ}
    {Y : Fin n → Finset (Fin m)} {i : Fin n} {c : Fin m} :
    ¬ step2Cond p ε Y i c ↔
      ∃ c' ∈ insert c (Y i), bundlePayment p ((insert c (Y i)).erase c') ≤ 1 - ε := by
  dsimp only [step2Cond]
  push Not
  rfl

/-- Maintained invariant of Phase 1 starting from an acyclic `(1 - ε)`-CEEI `⟨x₀, p⟩`. -/
structure Phase1Inv {n m : ℕ} (p : Fin m → ℝ) (ε : ℝ) (x₀ : Fin n → Fin m → ℝ)
    (s : Phase1State n m) : Prop where
  /-- Current fractional allocation clears every chore and stays nonnegative. -/
  isFractional : IsFractionalAllocation s.y
  /-- Active edges are a subset of the initial support of `x₀`. -/
  support_sub : ∀ i c, 0 < s.y i c → 0 < x₀ i c
  /-- Every chore allocated to `Y_i` in Phase 1 is fully assigned to agent `i` in `s.y`. -/
  bundle_eq_one : ∀ i c, c ∈ s.Y i → s.y i c = 1
  /-- Observation 1: every agent earns at least `1 - ε` in `s.y`. -/
  income_ge : ∀ i, 1 - ε ≤ income p s.y i
  /-- If any initial edge of agent `i` has been deleted, `p(Y_i) > 1 - ε` already holds. -/
  deleted_implies_bundle_gt :
    ∀ i, (∃ c, 0 < x₀ i c ∧ ¬ 0 < s.y i c) → 1 - ε < bundlePayment p (s.Y i)

/-- Under `Phase1Inv`, every chore `c` has at least one neighbor in `s.y`. -/
theorem Phase1Inv.choreNeighbors_nonempty {n m : ℕ} {p : Fin m → ℝ} {ε : ℝ}
    {x₀ : Fin n → Fin m → ℝ} {s : Phase1State n m}
    (hinv : Phase1Inv p ε x₀ s) (c : Fin m) : (choreNeighbors s.y c).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum0 : ∑ i : Fin n, s.y i c = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : ¬ 0 < s.y i c := by
      intro hpos
      have hi : i ∈ choreNeighbors s.y c := mem_choreNeighbors.mpr hpos
      rw [h] at hi
      exact Finset.notMem_empty _ hi
    exact le_antisymm (not_lt.mp hnot) (hinv.isFractional.nonneg i c)
  linarith [hinv.isFractional.clears c]

/-- If `s.y i c = 1` under a clearing fractional allocation, then `i` is the unique neighbor of
`c`. -/
theorem choreNeighbors_eq_singleton_of_eq_one {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hy : IsFractionalAllocation y) {i : Fin n} {c : Fin m} (h1 : y i c = 1) :
    choreNeighbors y c = {i} := by
  ext j
  rw [mem_choreNeighbors, Finset.mem_singleton]
  constructor
  · intro hj
    by_contra hji
    have hsum : y i c + y j c ≤ ∑ k : Fin n, y k c := by
      have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hy.nonneg k c
      rwa [Finset.sum_pair (Ne.symm hji)] at hle
    linarith [hy.clears c]
  · rintro rfl
    linarith

/-- Conversely, if `choreNeighbors y c = {i}` under a clearing fractional allocation, then
`y i c = 1`. -/
theorem eq_one_of_choreNeighbors_eq_singleton {n m : ℕ} {y : Fin n → Fin m → ℝ}
    (hy : IsFractionalAllocation y) {i : Fin n} {c : Fin m}
    (hsingle : choreNeighbors y c = {i}) : y i c = 1 := by
  have hsum := hy.clears c
  rw [Finset.sum_eq_single i] at hsum
  · exact hsum
  · intro j _ hji
    have hnot : j ∉ choreNeighbors y c := by rw [hsingle]; simp [hji]
    rw [mem_choreNeighbors] at hnot
    exact le_antisymm (not_lt.mp hnot) (hy.nonneg j c)
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Under `Phase1Inv`, the Phase 1 bundles `s.Y i` are pairwise disjoint. -/
theorem Phase1Inv.bundles_pairwiseDisjoint {n m : ℕ} {p : Fin m → ℝ} {ε : ℝ}
    {x₀ : Fin n → Fin m → ℝ} {s : Phase1State n m}
    (hinv : Phase1Inv p ε x₀ s) : Pairwise fun i j ↦ Disjoint (s.Y i) (s.Y j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro c hci hcj
  have hi := choreNeighbors_eq_singleton_of_eq_one hinv.isFractional (hinv.bundle_eq_one i c hci)
  have hj := choreNeighbors_eq_singleton_of_eq_one hinv.isFractional (hinv.bundle_eq_one j c hcj)
  have heq : ({i} : Finset (Fin n)) = {j} := hi.symm.trans hj
  exact hij (Finset.singleton_injective heq)

/-- Under `Phase1Inv`, every subset `S` whose chores all have `s.y i c = 1` satisfies
`bundlePayment p S ≤ income p s.y i`. -/
theorem Phase1Inv.bundlePayment_le_income {n m : ℕ} {p : Fin m → ℝ} (hp : ∀ c, 0 ≤ p c)
    {ε : ℝ} {x₀ : Fin n → Fin m → ℝ} {s : Phase1State n m}
    (hinv : Phase1Inv p ε x₀ s) {i : Fin n} {S : Finset (Fin m)}
    (hS : ∀ c ∈ S, s.y i c = 1) :
    bundlePayment p S ≤ income p s.y i := by
  calc
    bundlePayment p S = ∑ c ∈ S, s.y i c * p c := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [hS c hc, one_mul]
    _ ≤ ∑ c : Fin m, s.y i c * p c :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ ↦
        mul_nonneg (hinv.isFractional.nonneg i c) (hp c)

/-- Observation 2 (`main.tex:372-382`): at any point during Phase 1,
every agent `i` has `income p s.y i ≤ 1 + (2n - 1) ε`. -/
theorem Phase1Inv.income_le {n m : ℕ} {p : Fin m → ℝ} {ε : ℝ}
    {x₀ : Fin n → Fin m → ℝ} {s : Phase1State n m}
    (hx₀ : IsFractionalAllocation x₀)
    (hx₀_le : ∀ j, income p x₀ j ≤ 1 + ε)
    (hinv : Phase1Inv p ε x₀ s) (i : Fin n) :
    income p s.y i ≤ 1 + (2 * (n : ℝ) - 1) * ε := by
  have hsum_eq : ∑ j : Fin n, income p s.y j = ∑ j : Fin n, income p x₀ j := by
    rw [sum_income_eq_sum_price hinv.isFractional p, sum_income_eq_sum_price hx₀ p]
  have hsum_ub : ∑ j : Fin n, income p s.y j ≤ (n : ℝ) * (1 + ε) := by
    rw [hsum_eq]
    calc
      ∑ j : Fin n, income p x₀ j ≤ ∑ _j : Fin n, (1 + ε) :=
        Finset.sum_le_sum fun j _ ↦ hx₀_le j
      _ = (n : ℝ) * (1 + ε) := by simp
  have hsplit : ∑ j : Fin n, income p s.y j =
      income p s.y i + ∑ j ∈ Finset.univ.erase i, income p s.y j :=
    (Finset.add_sum_erase Finset.univ (income p s.y) (Finset.mem_univ i)).symm
  have hrest_lb : ((n : ℝ) - 1) * (1 - ε) ≤ ∑ j ∈ Finset.univ.erase i, income p s.y j := by
    have hcard : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
      have hn : 1 ≤ n := Nat.succ_le_of_lt i.pos
      simp [Finset.card_erase_of_mem, hn]
    calc
      ((n : ℝ) - 1) * (1 - ε) = ∑ _j ∈ Finset.univ.erase i, (1 - ε) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ j ∈ Finset.univ.erase i, income p s.y j :=
        Finset.sum_le_sum fun j _ ↦ hinv.income_ge j
  linarith

/-- Key consequence of Observations 1 & 2 and Pigeonhole (core of Lemma 2 `\label{claim-3}`):
whenever `s.y i c = 1` (in particular, if `c ∈ s.Y i` or `|N_c| = 1`), the Step 2 edge-deletion
condition CANNOT hold for `(i, c)`. -/
theorem Phase1Inv.not_step2Cond_of_eq_one {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {p : Fin m → ℝ} (hp : ∀ c, 0 ≤ p c) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ surplusEps n m)
    {x₀ : Fin n → Fin m → ℝ} (hx₀ : IsFractionalAllocation x₀)
    (hx₀_le : ∀ j, income p x₀ j ≤ 1 + ε)
    {s : Phase1State n m} (hinv : Phase1Inv p ε x₀ s)
    {i : Fin n} {c : Fin m} (h1 : s.y i c = 1) :
    ¬ step2Cond p ε s.Y i c := by
  intro hcond
  have hall1 : ∀ c' ∈ insert c (s.Y i), s.y i c' = 1 := by
    intro c' hc'
    rcases Finset.mem_insert.mp hc' with rfl | hmem
    · exact h1
    · exact hinv.bundle_eq_one i c' hmem
  have hpay_le : bundlePayment p (insert c (s.Y i)) ≤ 1 + (2 * (n : ℝ) - 1) * ε :=
    (hinv.bundlePayment_le_income hp hall1).trans (hinv.income_le hx₀ hx₀_le i)
  obtain ⟨cStar, hcStar_mem, hcStar_le⟩ :=
    exists_erase_payment_le_pigeonhole hm hp (Finset.insert_nonempty c (s.Y i))
  have hfrac_nn : 0 ≤ ((m : ℝ) - 1) / (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < m := by linarith
    exact div_nonneg (by linarith) hm_pos.le
  have hlt := pigeonhole_bound_lt hn hm hε0 hε
  have hgt := hcond cStar hcStar_mem
  have hmul : ((m : ℝ) - 1) / (m : ℝ) * bundlePayment p (insert c (s.Y i)) ≤
      ((m : ℝ) - 1) / (m : ℝ) * (1 + (2 * (n : ℝ) - 1) * ε) :=
    mul_le_mul_of_nonneg_left hpay_le hfrac_nn
  linarith

/-- Any nonempty Phase 1 bundle `s.Y i` has a chore whose removal drops payment strictly below
`1 - ε` (used in Observation 6 `\label{upper-1}`, `main.tex:431-436`). -/
theorem Phase1Inv.exists_erase_bundle_lt {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {p : Fin m → ℝ} (hp : ∀ c, 0 ≤ p c) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ surplusEps n m)
    {x₀ : Fin n → Fin m → ℝ} (hx₀ : IsFractionalAllocation x₀)
    (hx₀_le : ∀ j, income p x₀ j ≤ 1 + ε)
    {s : Phase1State n m} (hinv : Phase1Inv p ε x₀ s)
    {i : Fin n} (hne : (s.Y i).Nonempty) :
    ∃ c ∈ s.Y i, bundlePayment p ((s.Y i).erase c) < 1 - ε := by
  have hpay_le : bundlePayment p (s.Y i) ≤ 1 + (2 * (n : ℝ) - 1) * ε :=
    (hinv.bundlePayment_le_income hp (hinv.bundle_eq_one i)).trans (hinv.income_le hx₀ hx₀_le i)
  obtain ⟨cStar, hcStar_mem, hcStar_le⟩ := exists_erase_payment_le_pigeonhole hm hp hne
  have hfrac_nn : 0 ≤ ((m : ℝ) - 1) / (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < m := by linarith
    exact div_nonneg (by linarith) hm_pos.le
  have hlt := pigeonhole_bound_lt hn hm hε0 hε
  have hmul : ((m : ℝ) - 1) / (m : ℝ) * bundlePayment p (s.Y i) ≤
      ((m : ℝ) - 1) / (m : ℝ) * (1 + (2 * (n : ℝ) - 1) * ε) :=
    mul_le_mul_of_nonneg_left hpay_le hfrac_nn
  exact ⟨cStar, hcStar_mem, by linarith⟩

/-! ### Phase 1 algorithm (Step 1, Step 2, and `≤ m`-iteration loop) -/

/-- Step 1 of Phase 1 (`main.tex:329-331`): for each agent `i`, set `Y_i := {c | y i c = 1}`. -/
noncomputable def phase1Step1 {n m : ℕ} (s : Phase1State n m) : Phase1State n m := by
  classical
  exact ⟨s.y, fun i ↦ Finset.univ.filter fun c ↦ s.y i c = 1⟩

/-- Step 1 preserves `Phase1Inv` and only enlarges bundles `s.Y i`. -/
theorem phase1Step1_inv {n m : ℕ} {p : Fin m → ℝ} (hp : ∀ c, 0 ≤ p c)
    {ε : ℝ} {x₀ : Fin n → Fin m → ℝ} {s : Phase1State n m}
    (hinv : Phase1Inv p ε x₀ s) :
    Phase1Inv p ε x₀ (phase1Step1 s) ∧ ∀ i, s.Y i ⊆ (phase1Step1 s).Y i := by
  classical
  have hsub : ∀ i, s.Y i ⊆ (phase1Step1 s).Y i := by
    intro i c hc
    simp only [phase1Step1, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hinv.bundle_eq_one i c hc
  refine ⟨⟨hinv.isFractional, hinv.support_sub, ?_, hinv.income_ge, ?_⟩, hsub⟩
  · intro i c hc
    simp only [phase1Step1, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact hc
  · intro i hdel
    exact lt_of_lt_of_le (hinv.deleted_implies_bundle_gt i hdel) (bundlePayment_mono hp (hsub i))

/-- Single edge check & update in Step 2 of Phase 1 (`main.tex:333-339`): if `0 < s.y i c` and
`step2Cond p ε s.Y i c` holds (and `c` has other neighbors), redistribute `s.y i c` equally
among `(choreNeighbors s.y c).erase i` and delete edge `(i, c)`. -/
noncomputable def phase1Step2Edge {n m : ℕ} (p : Fin m → ℝ) (ε : ℝ)
    (s : Phase1State n m) (e : Fin n × Fin m) : Phase1State n m := by
  classical
  let i := e.1
  let c := e.2
  let others := (choreNeighbors s.y c).erase i
  exact
    if 0 < s.y i c ∧ step2Cond p ε s.Y i c ∧ others.Nonempty then
      { y := fun j c' ↦
          if c' = c then
            if j = i then 0
            else if j ∈ others then s.y j c + s.y i c / (others.card : ℝ)
            else s.y j c
          else s.y j c'
        Y := s.Y }
    else s

/-- `phase1Step2Edge` preserves `Phase1Inv`, keeps `Y` unchanged, only shrinks active edges,
and ensures that if `e` survives (`0 < y' e.1 e.2`) then `¬ step2Cond p ε s.Y e.1 e.2`. -/
theorem phase1Step2Edge_spec {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {p : Fin m → ℝ} (hp : ∀ c, 0 < p c) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ surplusEps n m)
    {x₀ : Fin n → Fin m → ℝ} (hx₀ : IsFractionalAllocation x₀)
    (hx₀_le : ∀ j, income p x₀ j ≤ 1 + ε)
    {s : Phase1State n m} (hinv : Phase1Inv p ε x₀ s) (e : Fin n × Fin m) :
    let s' := phase1Step2Edge p ε s e
    Phase1Inv p ε x₀ s' ∧
    s'.Y = s.Y ∧
    (∀ j c', 0 < s'.y j c' → 0 < s.y j c') ∧
    (0 < s'.y e.1 e.2 → ¬ step2Cond p ε s.Y e.1 e.2) := by
  classical
  have hp_nn : ∀ c, 0 ≤ p c := fun c ↦ (hp c).le
  set i := e.1
  set c := e.2
  set others := (choreNeighbors s.y c).erase i
  dsimp only [phase1Step2Edge]
  split_ifs with htrig
  · rcases htrig with ⟨hy_pos, hcond, hoth_ne⟩
    have hcard_pos : (0 : ℝ) < others.card := Nat.cast_pos.mpr hoth_ne.card_pos
    have hc_notMem : c ∉ s.Y i := fun hmem ↦
      hinv.not_step2Cond_of_eq_one hn hm hp_nn hε0 hε hx₀ hx₀_le (hinv.bundle_eq_one i c hmem)
        hcond
    have hYi_gt : 1 - ε < bundlePayment p (s.Y i) := by
      have h1 := hcond c (Finset.mem_insert_self c (s.Y i))
      rwa [Finset.erase_insert hc_notMem] at h1
    have hnot_Y : ∀ j : Fin n, c ∉ s.Y j := by
      intro j hmem
      have hj1 := hinv.bundle_eq_one j c hmem
      have hsingle := choreNeighbors_eq_singleton_of_eq_one hinv.isFractional hj1
      have hi_mem : i ∈ choreNeighbors s.y c := mem_choreNeighbors.mpr hy_pos
      rw [hsingle, Finset.mem_singleton] at hi_mem
      subst hi_mem
      exact hc_notMem hmem
    let y' : Fin n → Fin m → ℝ := fun j c' ↦
      if c' = c then
        if j = i then 0
        else if j ∈ others then s.y j c + s.y i c / (others.card : ℝ)
        else s.y j c
      else s.y j c'
    have hy'_nn : ∀ j c', 0 ≤ y' j c' := by
      intro j c'
      dsimp only [y']
      split_ifs
      · exact le_rfl
      · exact add_nonneg (hinv.isFractional.nonneg j c) (div_nonneg hy_pos.le hcard_pos.le)
      · exact hinv.isFractional.nonneg j c
      · exact hinv.isFractional.nonneg j c'
    have hy'_clears : ∀ c', ∑ j : Fin n, y' j c' = 1 := by
      intro c'
      by_cases hcc : c' = c
      · rw [hcc]
        have hterm : ∀ j : Fin n, y' j c =
            s.y j c - (if j = i then s.y i c else 0) +
              (if j ∈ others then s.y i c / (others.card : ℝ) else 0) := by
          intro j
          dsimp only [y']
          by_cases hji : j = i
          · rw [hji]
            have hnot_oth : i ∉ others := Finset.notMem_erase i _
            simp [hnot_oth]
          · by_cases hj_oth : j ∈ others
            · simp [hji, hj_oth]
            · simp [hji, hj_oth]
        calc
          ∑ j : Fin n, y' j c
              = ∑ j : Fin n, (s.y j c - (if j = i then s.y i c else 0) +
                  (if j ∈ others then s.y i c / (others.card : ℝ) else 0)) :=
                Finset.sum_congr rfl fun j _ ↦ hterm j
          _ = (∑ j : Fin n, s.y j c) - (∑ j : Fin n, if j = i then s.y i c else 0) +
                (∑ j : Fin n, if j ∈ others then s.y i c / (others.card : ℝ) else 0) := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = 1 - s.y i c + (others.card : ℝ) * (s.y i c / (others.card : ℝ)) := by
                rw [hinv.isFractional.clears c, Finset.sum_ite_eq']
                simp
          _ = 1 := by
                rw [mul_div_cancel₀ _ hcard_pos.ne']
                ring
      · refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (hinv.isFractional.clears c')
        simp [y', hcc]
    have hy'_sub : ∀ j c', 0 < y' j c' → 0 < s.y j c' := by
      intro j c' hpos
      dsimp only [y'] at hpos
      split_ifs at hpos with hcc hji hj_oth
      · linarith
      · rw [hcc]; exact mem_choreNeighbors.mp (Finset.mem_of_mem_erase hj_oth)
      · rw [hcc]; exact hpos
      · exact hpos
    have hy'_Y : ∀ j c', c' ∈ s.Y j → y' j c' = 1 := by
      intro j c' hc'
      have hne : c' ≠ c := fun h ↦ hnot_Y j (h ▸ hc')
      simp [y', hne, hinv.bundle_eq_one j c' hc']
    have hy'_inc : ∀ j, 1 - ε ≤ income p y' j := by
      intro j
      by_cases hji : j = i
      · rw [hji]
        have hle : bundlePayment p (s.Y i) ≤ income p y' i := by
          calc
            bundlePayment p (s.Y i) = ∑ c' ∈ s.Y i, y' i c' * p c' := by
              refine Finset.sum_congr rfl fun c' hc' ↦ ?_
              rw [hy'_Y i c' hc', one_mul]
            _ ≤ ∑ c' : Fin m, y' i c' * p c' :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c' _ _ ↦
                mul_nonneg (hy'_nn i c') (hp c').le
        linarith
      · have hinc_ge : income p s.y j ≤ income p y' j := by
          refine Finset.sum_le_sum fun c' _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (hp c').le
          dsimp only [y']
          by_cases hcc : c' = c
          · rw [hcc, ite_eq_left rfl, ite_eq_right hji]
            split_ifs
            · linarith [div_nonneg hy_pos.le hcard_pos.le]
            · exact le_rfl
          · rw [ite_eq_right hcc]
        exact (hinv.income_ge j).trans hinc_ge
    have hy'_del : ∀ j, (∃ c', 0 < x₀ j c' ∧ ¬ 0 < y' j c') → 1 - ε < bundlePayment p (s.Y j) := by
      intro j ⟨c', hx0_pos, hy'_not⟩
      by_cases hji : j = i
      · subst hji; exact hYi_gt
      · refine hinv.deleted_implies_bundle_gt j ⟨c', hx0_pos, fun hs_pos ↦ hy'_not ?_⟩
        dsimp only [y']
        by_cases hcc : c' = c
        · rw [hcc] at hs_pos ⊢
          rw [ite_eq_left rfl, ite_eq_right hji]
          split_ifs
          · exact add_pos hs_pos (div_pos hy_pos hcard_pos)
          · exact hs_pos
        · rw [ite_eq_right hcc]
          exact hs_pos
    refine ⟨⟨⟨hy'_nn, hy'_clears⟩, fun j c' h ↦ hinv.support_sub j c' (hy'_sub j c' h),
      hy'_Y, hy'_inc, hy'_del⟩, rfl, hy'_sub, ?_⟩
    intro hpos
    simp [i, c] at hpos
  · refine ⟨hinv, rfl, fun _ _ h ↦ h, ?_⟩
    intro hpos hcond
    have hnot1 : s.y i c ≠ 1 := fun h1 ↦
      hinv.not_step2Cond_of_eq_one hn hm hp_nn hε0 hε hx₀ hx₀_le h1 hcond
    have hoth_ne : others.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsingle : choreNeighbors s.y c = {i} := by
        ext j
        rw [Finset.mem_singleton]
        constructor
        · intro hj
          by_contra hji
          have hmem : j ∈ others := Finset.mem_erase.mpr ⟨hji, hj⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty _ hmem
        · rintro rfl
          exact mem_choreNeighbors.mpr hpos
      exact hnot1 (eq_one_of_choreNeighbors_eq_singleton hinv.isFractional hsingle)
    exact htrig ⟨hpos, hcond, hoth_ne⟩

/-- Deterministic enumeration of all agent-chore pairs `(i, c) : Fin n × Fin m`. -/
def allAgentChorePairs (n m : ℕ) : List (Fin n × Fin m) :=
  (List.finRange n).flatMap fun i ↦ (List.finRange m).map fun c ↦ (i, c)

private lemma mem_allAgentChorePairs {n m : ℕ} (e : Fin n × Fin m) :
    e ∈ allAgentChorePairs n m := by
  simp only [allAgentChorePairs, List.mem_flatMap, List.mem_map]
  exact ⟨e.1, List.mem_finRange e.1, e.2, List.mem_finRange e.2, rfl⟩

/-- Step 2 of Phase 1 (`main.tex:333-340`): sweep all pairs `(i, c)` and delete every active
edge satisfying `step2Cond`. -/
noncomputable def phase1Step2 {n m : ℕ} (p : Fin m → ℝ) (ε : ℝ)
    (s : Phase1State n m) : Phase1State n m :=
  (allAgentChorePairs n m).foldl (phase1Step2Edge p ε) s

private lemma foldl_phase1Step2Edge_spec {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {p : Fin m → ℝ} (hp : ∀ c, 0 < p c) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ surplusEps n m)
    {x₀ : Fin n → Fin m → ℝ} (hx₀ : IsFractionalAllocation x₀)
    (hx₀_le : ∀ j, income p x₀ j ≤ 1 + ε) :
    ∀ (l : List (Fin n × Fin m)) (s : Phase1State n m),
      Phase1Inv p ε x₀ s →
      let s' := l.foldl (phase1Step2Edge p ε) s
      Phase1Inv p ε x₀ s' ∧
      s'.Y = s.Y ∧
      (∀ j c', 0 < s'.y j c' → 0 < s.y j c') ∧
      (∀ e ∈ l, 0 < s'.y e.1 e.2 → ¬ step2Cond p ε s.Y e.1 e.2)
  | [], s, hinv => ⟨hinv, rfl, fun _ _ h ↦ h, fun _ he ↦ by simp at he⟩
  | e :: l, s, hinv => by
    have h1 := phase1Step2Edge_spec hn hm hp hε0 hε hx₀ hx₀_le hinv e
    have h2 := foldl_phase1Step2Edge_spec hn hm hp hε0 hε hx₀ hx₀_le l
      (phase1Step2Edge p ε s e) h1.1
    refine ⟨h2.1, h2.2.1.trans h1.2.1,
      fun j c' h ↦ h1.2.2.1 j c' (h2.2.2.1 j c' h), fun e' he' hpos ↦ ?_⟩
    rcases List.mem_cons.mp he' with rfl | hmem
    · exact h1.2.2.2 (h2.2.2.1 e'.1 e'.2 hpos)
    · rw [← h1.2.1]
      exact h2.2.2.2 e' hmem hpos

/-- Step 2 preserves `Phase1Inv` and `Y`, only shrinks support, and leaves no active edge
satisfying `step2Cond`. -/
theorem phase1Step2_spec {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {p : Fin m → ℝ} (hp : ∀ c, 0 < p c) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ surplusEps n m)
    {x₀ : Fin n → Fin m → ℝ} (hx₀ : IsFractionalAllocation x₀)
    (hx₀_le : ∀ j, income p x₀ j ≤ 1 + ε)
    {s : Phase1State n m} (hinv : Phase1Inv p ε x₀ s) :
    let s' := phase1Step2 p ε s
    Phase1Inv p ε x₀ s' ∧
    s'.Y = s.Y ∧
    (∀ j c', 0 < s'.y j c' → 0 < s.y j c') ∧
    (∀ i c, 0 < s'.y i c → ¬ step2Cond p ε s.Y i c) := by
  have h := foldl_phase1Step2Edge_spec hn hm hp hε0 hε hx₀ hx₀_le (allAgentChorePairs n m) s hinv
  exact ⟨h.1, h.2.1, h.2.2.1, fun i c hpos ↦ h.2.2.2 (i, c) (mem_allAgentChorePairs (i, c)) hpos⟩

/-- Phase 1 termination condition (`main.tex:327`): there exists an unallocated chore `c*` with
`|N_{c*}| = 1`. -/
@[expose] def hasUnallocatedUnitChore {n m : ℕ} (s : Phase1State n m) : Prop :=
  ∃ c : Fin m, (∀ i : Fin n, c ∉ s.Y i) ∧ (choreNeighbors s.y c).card = 1

/-- Total number of chores allocated across all agents in Phase 1. -/
def totalAllocated {n m : ℕ} (Y : Fin n → Finset (Fin m)) : ℕ :=
  ∑ i : Fin n, (Y i).card

private lemma totalAllocated_le_m {n m : ℕ} {p : Fin m → ℝ} {ε : ℝ}
    {x₀ : Fin n → Fin m → ℝ} {s : Phase1State n m}
    (hinv : Phase1Inv p ε x₀ s) : totalAllocated s.Y ≤ m := by
  have hcard : (Finset.univ.biUnion s.Y).card = totalAllocated s.Y :=
    Finset.card_biUnion fun i _ j _ hij ↦ hinv.bundles_pairwiseDisjoint hij
  rw [← hcard]
  simpa using Finset.card_le_univ (Finset.univ.biUnion s.Y)

/-- Bounded recursion executing at most `k` outer iterations of Phase 1 (each non-halting
iteration allocates at least one new chore, so `k = m` suffices). -/
private noncomputable def phase1Loop {n m : ℕ} (p : Fin m → ℝ) (ε : ℝ) :
    ℕ → Phase1State n m → Phase1State n m
  | 0, s => s
  | k + 1, s => by
    classical
    exact
      if hasUnallocatedUnitChore s then
        phase1Loop p ε k (phase1Step2 p ε (phase1Step1 s))
      else s

/-- Complete Phase 1 of Algorithm 1 (`main.tex:326-341`), starting from initial empty bundles
`Y = ∅` and acyclic `(1 - ε)`-CEEI `x₀` and executing at most `m` iterations. -/
noncomputable def phase1 {n m : ℕ} (p : Fin m → ℝ) (ε : ℝ)
    (x₀ : Fin n → Fin m → ℝ) : Phase1State n m :=
  phase1Loop p ε m ⟨x₀, fun _ ↦ ∅⟩

private lemma phase1Loop_spec {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {p : Fin m → ℝ} (hp : ∀ c, 0 < p c) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ surplusEps n m)
    {x₀ : Fin n → Fin m → ℝ} (hx₀ : IsFractionalAllocation x₀)
    (hx₀_le : ∀ j, income p x₀ j ≤ 1 + ε) :
    ∀ (k : ℕ) (s : Phase1State n m),
      Phase1Inv p ε x₀ s →
      (∀ i c, 0 < s.y i c → ¬ step2Cond p ε s.Y i c) →
      m - totalAllocated s.Y ≤ k →
      let sEnd := phase1Loop p ε k s
      Phase1Inv p ε x₀ sEnd ∧
      ¬ hasUnallocatedUnitChore sEnd ∧
      (∀ i c, 0 < sEnd.y i c → ¬ step2Cond p ε sEnd.Y i c)
  | 0, s, hinv, hno_del, hfuel => by
    refine ⟨hinv, ?_, hno_del⟩
    intro ⟨c, hc_unalloc, _⟩
    have hcard_lt : totalAllocated s.Y < m := by
      have hcard : (Finset.univ.biUnion s.Y).card = totalAllocated s.Y :=
        Finset.card_biUnion fun i _ j _ hij ↦ hinv.bundles_pairwiseDisjoint hij
      rw [← hcard]
      have hnot_mem : c ∉ Finset.univ.biUnion s.Y := by
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
        exact hc_unalloc
      have hssub : Finset.univ.biUnion s.Y ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun heq ↦ hnot_mem (heq ▸ Finset.mem_univ c)
      simpa using Finset.card_lt_card hssub
    omega
  | k + 1, s, hinv, hno_del, hfuel => by
    dsimp only [phase1Loop]
    split_ifs with hcont
    · have h1 := phase1Step1_inv (fun c ↦ (hp c).le) hinv
      have h2 := phase1Step2_spec hn hm hp hε0 hε hx₀ hx₀_le h1.1
      -- Step 1 strictly increases totalAllocated because c* gets allocated
      obtain ⟨cStar, hcStar_unalloc, hcStar_deg1⟩ := hcont
      obtain ⟨iStar, hiStar_eq⟩ := Finset.card_eq_one.mp hcStar_deg1
      have hiStar_val : s.y iStar cStar = 1 :=
        eq_one_of_choreNeighbors_eq_singleton hinv.isFractional hiStar_eq
      have hmem_step1 : cStar ∈ (phase1Step1 s).Y iStar := by
        classical
        simp [phase1Step1, hiStar_val]
      have hcard_lt : totalAllocated s.Y < totalAllocated (phase1Step1 s).Y := by
        refine Finset.sum_lt_sum (fun i _ ↦ Finset.card_le_card (h1.2 i))
          ⟨iStar, Finset.mem_univ iStar, Finset.card_lt_card
            ⟨h1.2 iStar, fun hsub ↦ hcStar_unalloc iStar (hsub hmem_step1)⟩⟩
      have htot_eq : totalAllocated (phase1Step2 p ε (phase1Step1 s)).Y =
          totalAllocated (phase1Step1 s).Y := by
        rw [h2.2.1]
      have hle_m := totalAllocated_le_m h2.1
      have hfuel' : m - totalAllocated (phase1Step2 p ε (phase1Step1 s)).Y ≤ k := by omega
      have hno_del' : ∀ i c, 0 < (phase1Step2 p ε (phase1Step1 s)).y i c →
          ¬ step2Cond p ε (phase1Step2 p ε (phase1Step1 s)).Y i c := by
        rw [h2.2.1]
        exact h2.2.2.2
      exact phase1Loop_spec hn hm hp hε0 hε hx₀ hx₀_le k _ h2.1 hno_del' hfuel'
    · exact ⟨hinv, hcont, hno_del⟩

/-! ### Main Phase 1 theorems (Observations 1–2 and Lemma 2 `\label{claim-3}`) -/

/-- Master specification of Phase 1 (`phase1`): satisfies `Phase1Inv`, terminates with no
unallocated degree-1 chore, and leaves no active edge satisfying `step2Cond`. -/
theorem phase1_spec {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {d : AdditiveValuation n m ℝ} {ε : ℝ} {x₀ : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hε : ε ≤ surplusEps n m) (hceei : IsApproxCEEI hm d ε x₀ p) :
    let sEnd := phase1 p ε x₀
    Phase1Inv p ε x₀ sEnd ∧
    ¬ hasUnallocatedUnitChore sEnd ∧
    (∀ i c, 0 < sEnd.y i c → ¬ step2Cond p ε sEnd.Y i c) := by
  have hinit_inv : Phase1Inv p ε x₀ ⟨x₀, fun _ ↦ ∅⟩ :=
    { isFractional := hceei.isFractional
      support_sub := fun _ _ h ↦ h
      bundle_eq_one := fun _ _ hc ↦ absurd hc (Finset.notMem_empty _)
      income_ge := hceei.income_ge
      deleted_implies_bundle_gt := fun _ ⟨_, h1, h2⟩ ↦ absurd h1 h2 }
  have hinit_no_del : ∀ i c, 0 < x₀ i c → ¬ step2Cond p ε (fun _ ↦ ∅) i c := by
    intro i c _ hcond
    have h1 := hcond c (Finset.mem_insert_self c ∅)
    have hε_lt : ε < 1 := lt_of_le_of_lt (hε.trans (surplusEps_le_one_fifth hn hm)) (by norm_num)
    simp only [Finset.erase_insert (Finset.notMem_empty c), bundlePayment_empty] at h1
    linarith
  exact phase1Loop_spec hn hm hceei.price_pos hceei.eps_nonneg hε hceei.isFractional
    hceei.income_le m ⟨x₀, fun _ ↦ ∅⟩ hinit_inv hinit_no_del (Nat.sub_le m _)

/-- Observation 1 (`main.tex:365-370`): at termination of Phase 1 (and at
every intermediate step via `Phase1Inv.income_ge`), every agent earns `p(y_i) ≥ 1 - ε`. -/
theorem phase1_income_ge {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {d : AdditiveValuation n m ℝ} {ε : ℝ} {x₀ : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hε : ε ≤ surplusEps n m) (hceei : IsApproxCEEI hm d ε x₀ p) (i : Fin n) :
    1 - ε ≤ income p (phase1 p ε x₀).y i :=
  (phase1_spec hn hm hε hceei).1.income_ge i

/-- Observation 2 (`main.tex:372-382`): at termination of Phase 1 (and
at every intermediate step via `Phase1Inv.income_le`), every agent earns
`p(y_i) ≤ 1 + (2n - 1) ε`. -/
theorem phase1_income_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {d : AdditiveValuation n m ℝ} {ε : ℝ} {x₀ : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hε : ε ≤ surplusEps n m) (hceei : IsApproxCEEI hm d ε x₀ p) (i : Fin n) :
    income p (phase1 p ε x₀).y i ≤ 1 + (2 * (n : ℝ) - 1) * ε :=
  (phase1_spec hn hm hε hceei).1.income_le hceei.isFractional hceei.income_le i

/-- Lemma 2 (`main.tex:384-405`): before the execution of Phase 2, every
chore (in particular every unallocated chore) has a nonempty neighborhood `N_c ≠ ∅`. -/
theorem phase1_choreNeighbors_nonempty {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {d : AdditiveValuation n m ℝ} {ε : ℝ} {x₀ : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hε : ε ≤ surplusEps n m) (hceei : IsApproxCEEI hm d ε x₀ p) (c : Fin m) :
    (choreNeighbors (phase1 p ε x₀).y c).Nonempty :=
  (phase1_spec hn hm hε hceei).1.choreNeighbors_nonempty c

/-- Corollary of Lemma 2 and Phase 1 termination (`main.tex:311`): before Phase 2, every
unallocated chore `c` has at least two neighbors (`2 ≤ |N_c|`). -/
theorem phase1_unallocated_choreNeighbors_ge_two {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {d : AdditiveValuation n m ℝ} {ε : ℝ} {x₀ : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hε : ε ≤ surplusEps n m) (hceei : IsApproxCEEI hm d ε x₀ p)
    {c : Fin m} (hunalloc : ∀ i : Fin n, c ∉ (phase1 p ε x₀).Y i) :
    2 ≤ (choreNeighbors (phase1 p ε x₀).y c).card := by
  have hspec := phase1_spec hn hm hε hceei
  have hpos : 0 < (choreNeighbors (phase1 p ε x₀).y c).card :=
    (hspec.1.choreNeighbors_nonempty c).card_pos
  have hne1 : (choreNeighbors (phase1 p ε x₀).y c).card ≠ 1 :=
    fun h1 ↦ hspec.2.1 ⟨c, hunalloc, h1⟩
  omega

/-- `phase1Step1` leaves the fractional allocation `y` unchanged. -/
theorem phase1Step1_y {n m : ℕ} (s : Phase1State n m) : (phase1Step1 s).y = s.y := by rfl

/-- Membership characterization for bundles produced by `phase1Step1`. -/
theorem mem_phase1Step1_Y {n m : ℕ} (s : Phase1State n m) (i : Fin n) (c : Fin m) :
    c ∈ (phase1Step1 s).Y i ↔ s.y i c = 1 := by
  classical
  simp [phase1Step1]

/-- If no agent-chore pair satisfies `step2Cond`, then `phase1Step2` acts as the identity. -/
theorem phase1Step2_eq_of_forall_not_step2Cond {n m : ℕ} (p : Fin m → ℝ) (ε : ℝ)
    (s : Phase1State n m) (h : ∀ i c, ¬ step2Cond p ε s.Y i c) :
    phase1Step2 p ε s = s := by
  have hfold : ∀ l : List (Fin n × Fin m), l.foldl (phase1Step2Edge p ε) s = s := by
    intro l
    induction l with
    | nil => rfl
    | cons e rest ih =>
      dsimp only [List.foldl]
      have hed : phase1Step2Edge p ε s e = s := by
        dsimp only [phase1Step2Edge]
        rw [ite_eq_right (fun htrig ↦ h e.1 e.2 htrig.2.1)]
      rw [hed, ih]
  exact hfold (allAgentChorePairs n m)

/-- If the initial state has an unallocated degree-1 chore and one round of Step 1 + Step 2
removes all unallocated degree-1 chores, then `phase1` terminates after that single round. -/
theorem phase1_eq_of_one_step {n m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) (ε : ℝ)
    (x₀ : Fin n → Fin m → ℝ)
    (h1 : hasUnallocatedUnitChore ⟨x₀, fun _ ↦ ∅⟩)
    (h2 : ¬ hasUnallocatedUnitChore (phase1Step2 p ε (phase1Step1 ⟨x₀, fun _ ↦ ∅⟩))) :
    phase1 p ε x₀ = phase1Step2 p ε (phase1Step1 ⟨x₀, fun _ ↦ ∅⟩) := by
  have hgen : ∀ k : ℕ, 0 < k →
      phase1Loop p ε k ⟨x₀, fun _ ↦ ∅⟩ = phase1Step2 p ε (phase1Step1 ⟨x₀, fun _ ↦ ∅⟩) := by
    intro k hk
    cases k with
    | zero => omega
    | succ k' =>
      dsimp only [phase1Loop]
      rw [ite_eq_left h1]
      cases k' with
      | zero => rfl
      | succ k'' =>
        dsimp only [phase1Loop]
        rw [ite_eq_right h2]
  exact hgen m hm

end Papers.arxiv_2305_04788
