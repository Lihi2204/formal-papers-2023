module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kushagra Chatterjee, Biswadeep Sen, Yuhao
   Wang, "Online fair division with arbitrary entitlements", arXiv:2304.08864,
   https://arxiv.org/abs/2304.08864. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import CslibFrontier.Probability.PMF
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Fair Division with Arbitrary Entitlements: Core Definitions

Core mathematical definitions and online randomized allocation mechanisms for
*Online fair division with arbitrary entitlements* by Kushagra Chatterjee, Biswadeep Sen, and
Yuhao Wang (`arXiv:2304.08864`, Sections 2–4).

## Main definitions

* `Papers.arxiv_2304_08864.Entitlements`: strictly positive entitlement weights `w_i > 0` for
  `n` agents, with `Entitlements.equal` and `IsEqualEntitlements`.
* `Papers.arxiv_2304_08864.IsZeroOneValuation`, `sincereBids`, `bidders`: binary `0/1`
  valuations and sincere bidding over `Cslib.GameTheory.FairDivision.Indivisible.AdditiveValuation`.
* `Papers.arxiv_2304_08864.traceToAllocation`: injective map from round-by-round allocation
  traces `Fin m → Option (Fin n)` to `Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation`.
* `Papers.arxiv_2304_08864.weightedLikePMF` and `likePMF`: the Weighted LIKE and LIKE
  online randomized allocation mechanisms (`main.tex` Sections 3.1 and 4).
* `Papers.arxiv_2304_08864.weightedBalancedLikePMF` and `balancedLikePMF`: the Weighted
  Balanced LIKE and Balanced LIKE mechanisms (`main.tex` Sections 3.1 and 4).
* `Papers.arxiv_2304_08864.expectedUtility`, `IsStrategyProof`, `IsDominantStrategyProof`,
  `IsExAnteWeightedEnvyFree`, `IsExAnteBoundedWeightedEnvyFree`, `IsWEF1`, `IsExPostWEF1`,
  `IsExPostBoundedWeightedEnvyFree`: justice criteria from Sections 3.2, 5, and 6.
-/

public section

namespace Papers.arxiv_2304_08864

open Cslib.GameTheory.FairDivision.Indivisible
open scoped BigOperators ENNReal

/-! ### Entitlements, valuations, and sincere bidding -/

/-- A profile of strictly positive entitlement weights `w_i ∈ ℝ_{>0}` for `n` agents
(`main.tex`, Section 1.2 & Section 2). -/
@[ext]
structure Entitlements (n : ℕ) where
  /-- Entitlement weight `w_i` of agent `i`. -/
  weight : Fin n → ℝ
  /-- Every agent has strictly positive entitlement. -/
  weight_pos : ∀ i : Fin n, 0 < weight i

namespace Entitlements

/-- Uniform equal entitlements `w_i = 1` for all agents. -/
def equal (n : ℕ) : Entitlements n where
  weight _ := 1
  weight_pos _ := zero_lt_one

@[simp]
theorem equal_weight (n : ℕ) (i : Fin n) : (equal n).weight i = 1 := by rfl

/-- Constant entitlements `w_i = c` for a positive real `c > 0`. -/
def const (n : ℕ) (c : ℝ) (hc : 0 < c) : Entitlements n where
  weight _ := c
  weight_pos _ := hc

@[simp]
theorem const_weight (n : ℕ) (c : ℝ) (hc : 0 < c) (i : Fin n) :
    (const n c hc).weight i = c := by rfl

theorem weight_ne_zero {n : ℕ} (w : Entitlements n) (i : Fin n) : w.weight i ≠ 0 :=
  ne_of_gt (w.weight_pos i)

theorem weight_nonneg {n : ℕ} (w : Entitlements n) (i : Fin n) : 0 ≤ w.weight i :=
  le_of_lt (w.weight_pos i)

theorem sum_weight_pos {n : ℕ} (w : Entitlements n) {B : Finset (Fin n)} (hB : B.Nonempty) :
    0 < ∑ j ∈ B, w.weight j :=
  Finset.sum_pos (fun j _ ↦ w.weight_pos j) hB

end Entitlements

/-- An entitlement profile has equal entitlements if all agents have the same weight. -/
def IsEqualEntitlements {n : ℕ} (w : Entitlements n) : Prop :=
  ∀ i j : Fin n, w.weight i = w.weight j

theorem isEqualEntitlements_iff {n : ℕ} (w : Entitlements n) :
    IsEqualEntitlements w ↔ ∀ i j : Fin n, w.weight i = w.weight j := Iff.rfl

theorem isEqualEntitlements_equal (n : ℕ) : IsEqualEntitlements (Entitlements.equal n) :=
  fun _ _ ↦ rfl

theorem isEqualEntitlements_const (n : ℕ) (c : ℝ) (hc : 0 < c) :
    IsEqualEntitlements (Entitlements.const n c hc) :=
  fun _ _ ↦ rfl

/-- A nonnegative additive valuation profile has `0/1` utilities if every marginal item utility
lies in `{0, 1}`. -/
def IsZeroOneValuation {n m : ℕ} (W : AdditiveValuation n m ℝ) : Prop :=
  ∀ (i : Fin n) (k : Fin m), W.weight i k = 0 ∨ W.weight i k = 1

theorem isZeroOneValuation_iff {n m : ℕ} (W : AdditiveValuation n m ℝ) :
    IsZeroOneValuation W ↔ ∀ (i : Fin n) (k : Fin m), W.weight i k = 0 ∨ W.weight i k = 1 :=
  Iff.rfl

theorem IsZeroOneValuation.eq_one_of_pos {n m : ℕ} {W : AdditiveValuation n m ℝ}
    (h01 : IsZeroOneValuation W) {i : Fin n} {k : Fin m} (hpos : 0 < W.weight i k) :
    W.weight i k = 1 :=
  (h01 i k).resolve_left (ne_of_gt hpos)

theorem IsZeroOneValuation.eq_zero_of_not_pos {n m : ℕ} {W : AdditiveValuation n m ℝ}
    {i : Fin n} {k : Fin m} (hnp : ¬ 0 < W.weight i k) :
    W.weight i k = 0 :=
  le_antisymm (not_lt.1 hnp) (W.weight_nonneg i k)

/-- Build a `0/1` `AdditiveValuation` directly from a Boolean preference matrix. -/
def zeroOneValuationOfBool {n m : ℕ} (u : Fin n → Fin m → Bool) : AdditiveValuation n m ℝ where
  weight i k := if u i k then 1 else 0
  weight_nonneg i k := by
    cases u i k <;> simp

@[simp]
theorem zeroOneValuationOfBool_weight {n m : ℕ} (u : Fin n → Fin m → Bool) (i : Fin n)
    (k : Fin m) :
    (zeroOneValuationOfBool u).weight i k = if u i k then 1 else 0 := by rfl

theorem isZeroOneValuation_zeroOneValuationOfBool {n m : ℕ} (u : Fin n → Fin m → Bool) :
    IsZeroOneValuation (zeroOneValuationOfBool u) := by
  intro i k
  cases h : u i k <;> simp [h]

/-- A binary bidding profile: `bids i k = true` indicates that agent `i` bids for item `k`. -/
abbrev BidProfile (n m : ℕ) := Fin n → Fin m → Bool

/-- The set `B_k` of agents who bid for item `k` during round `k`. -/
def bidders {n m : ℕ} (bids : BidProfile n m) (k : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ bids i k = true

@[simp]
theorem mem_bidders {n m : ℕ} (bids : BidProfile n m) (k : Fin m) (i : Fin n) :
    i ∈ bidders bids k ↔ bids i k = true := by
  simp [bidders]

theorem bidders_ext {n m₁ m₂ : ℕ} {bids₁ : BidProfile n m₁} {bids₂ : BidProfile n m₂}
    {k₁ : Fin m₁} {k₂ : Fin m₂} (h : ∀ i : Fin n, bids₁ i k₁ = bids₂ i k₂) :
    bidders bids₁ k₁ = bidders bids₂ k₂ := by
  ext i
  simp [mem_bidders, h i]

/-- Sincere bidding for an additive valuation profile: agent `i` bids positively for item `k`
iff `u_i(F_k) > 0`. -/
noncomputable def sincereBids {n m : ℕ} (W : AdditiveValuation n m ℝ) : BidProfile n m :=
  fun i k ↦ @decide (0 < W.weight i k) (Classical.propDecidable _)

theorem sincereBids_eq_true_iff {n m : ℕ} (W : AdditiveValuation n m ℝ) (i : Fin n) (k : Fin m) :
    sincereBids W i k = true ↔ 0 < W.weight i k := by
  simp [sincereBids]

theorem sincereBids_eq_false_iff {n m : ℕ} (W : AdditiveValuation n m ℝ) (i : Fin n) (k : Fin m) :
    sincereBids W i k = false ↔ W.weight i k = 0 := by
  rw [Bool.eq_false_iff, ne_eq, sincereBids_eq_true_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm h (W.weight_nonneg i k), fun h ↦ h.le⟩

theorem sincereBids_zeroOneValuationOfBool {n m : ℕ} (u : Fin n → Fin m → Bool) :
    sincereBids (zeroOneValuationOfBool u) = u := by
  funext i k
  cases h : u i k
  · rw [sincereBids_eq_false_iff, zeroOneValuationOfBool_weight, h]
    simp
  · rw [sincereBids_eq_true_iff, zeroOneValuationOfBool_weight, h]
    simp

theorem mem_bidders_sincereBids {n m : ℕ} (W : AdditiveValuation n m ℝ) (k : Fin m) (i : Fin n) :
    i ∈ bidders (sincereBids W) k ↔ 0 < W.weight i k := by
  rw [mem_bidders, sincereBids_eq_true_iff]

/-! ### Execution traces and bundle allocations -/

/-- An online allocation trace `tr : Fin m → Option (Fin n)` recording which agent (if any)
received each item `k : Fin m`. -/
abbrev Trace (n m : ℕ) := Fin m → Option (Fin n)

/-- Convert an allocation trace to a genuine pairwise-disjoint `BundleAllocation n m`. -/
def traceToAllocation {n m : ℕ} (tr : Trace n m) : BundleAllocation n m where
  bundle i := Finset.univ.filter fun k ↦ tr k = some i
  pairwiseDisjoint i j hij := Finset.disjoint_left.2 fun k hi hj ↦ by
    have h1 : tr k = some i := (Finset.mem_filter.1 hi).2
    have h2 : tr k = some j := (Finset.mem_filter.1 hj).2
    exact hij (Option.some.inj (h1.symm.trans h2))

@[simp]
theorem mem_traceToAllocation_bundle {n m : ℕ} (tr : Trace n m) (i : Fin n) (k : Fin m) :
    k ∈ (traceToAllocation tr).bundle i ↔ tr k = some i := by
  simp [traceToAllocation]

theorem traceToAllocation_injective (n m : ℕ) :
    Function.Injective (traceToAllocation (n := n) (m := m)) := by
  intro tr₁ tr₂ h
  funext k
  cases hk₁ : tr₁ k with
  | none =>
    cases hk₂ : tr₂ k with
    | none => rfl
    | some j =>
      have hj : k ∈ (traceToAllocation tr₂).bundle j := by simp [hk₂]
      rw [← h, mem_traceToAllocation_bundle, hk₁] at hj
      cases hj
  | some i =>
    have hi : k ∈ (traceToAllocation tr₁).bundle i := by simp [hk₁]
    rw [h, mem_traceToAllocation_bundle] at hi
    exact hi.symm

theorem bundleVal_traceToAllocation {n m : ℕ} (tr : Trace n m)
    (W : AdditiveValuation n m ℝ) (i j : Fin n) :
    W.bundleVal i ((traceToAllocation tr).bundle j) =
      ∑ k : Fin m, if tr k = some j then W.weight i k else 0 := by
  simp [AdditiveValuation.bundleVal, traceToAllocation, Finset.sum_filter]

/-- Bundle count vector `c j = |{r < k | hist r = some j}|` induced by a length-`k` prefix. -/
def prefixCounts {n k : ℕ} (hist : Trace n k) : Fin n → ℕ :=
  fun j ↦ (Finset.univ.filter fun r : Fin k ↦ hist r = some j).card

@[simp]
theorem prefixCounts_zero {n : ℕ} (hist : Trace n 0) (j : Fin n) :
    prefixCounts hist j = 0 := by
  simp [prefixCounts]

theorem prefixCounts_snoc {n k : ℕ} (hist : Trace n k) (o : Option (Fin n)) (j : Fin n) :
    prefixCounts (Fin.snoc hist o) j =
      prefixCounts hist j + if o = some j then 1 else 0 := by
  classical
  simp only [prefixCounts]
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem prefixCounts_eq_card_bundle {n m : ℕ} (tr : Trace n m) (j : Fin n) :
    prefixCounts tr j = ((traceToAllocation tr).bundle j).card := by rfl

theorem prefixCounts_one {n : ℕ} (o : Option (Fin n)) (j : Fin n) :
    prefixCounts (fun _ : Fin 1 ↦ o) j = if o = some j then 1 else 0 := by
  have h := prefixCounts_snoc (Fin.elim0 : Trace n 0) o j
  have hfn : (Fin.snoc (Fin.elim0 : Trace n 0) o : Trace n 1) = fun _ ↦ o := by
    funext r
    fin_cases r
    rfl
  rw [hfn, prefixCounts_zero, zero_add] at h
  simpa using h

theorem prefixCounts_eq_card_filter {n k : ℕ} (hist : Trace n k) (j : Fin n) :
    prefixCounts hist j = (Finset.univ.filter fun r : Fin k ↦ hist r = some j).card := by rfl

/-! ### Expected utility and trace-level probability sums -/

/-- Expected utility `E[u_i(A_j)]` assigned by agent `i` to agent `j`'s bundle under a
randomized allocation `μ : PMF (BundleAllocation n m)`. -/
noncomputable def expectedUtility {n m : ℕ} (μ : PMF (BundleAllocation n m))
    (W : AdditiveValuation n m ℝ) (i j : Fin n) : ℝ :=
  ∑' A : BundleAllocation n m, (μ A).toReal * W.bundleVal i (A.bundle j)

/-- Marginal probability `P(F_k, j)` that agent `j` receives item `k` under a trace distribution. -/
noncomputable def itemWinProb {n m : ℕ} (τ : PMF (Trace n m)) (k : Fin m) (j : Fin n) : ℝ :=
  ∑ tr : Trace n m, if tr k = some j then (τ tr).toReal else 0

theorem itemWinProb_eq_sum {n m : ℕ} (τ : PMF (Trace n m)) (k : Fin m) (j : Fin n) :
    itemWinProb τ k j = ∑ tr : Trace n m, if tr k = some j then (τ tr).toReal else 0 := by rfl

theorem itemWinProb_eq_sum_filter {n m : ℕ} (τ : PMF (Trace n m)) (k : Fin m) (j : Fin n) :
    itemWinProb τ k j = ∑ tr ∈ Finset.univ.filter (fun tr : Trace n m ↦ tr k = some j),
      (τ tr).toReal := by
  rw [itemWinProb_eq_sum, Finset.sum_filter]

theorem itemWinProb_nonneg {n m : ℕ} (τ : PMF (Trace n m)) (k : Fin m) (j : Fin n) :
    0 ≤ itemWinProb τ k j := by
  refine Finset.sum_nonneg fun tr _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Expected utility of a trace-induced randomized allocation equals the finite sum over traces. -/
theorem expectedUtility_map_traceToAllocation {n m : ℕ} (τ : PMF (Trace n m))
    (W : AdditiveValuation n m ℝ) (i j : Fin n) :
    expectedUtility (τ.map traceToAllocation) W i j =
      ∑ tr : Trace n m, (τ tr).toReal * W.bundleVal i ((traceToAllocation tr).bundle j) := by
  classical
  have hinj := traceToAllocation_injective n m
  have hfin : Finite (BundleAllocation n m) :=
    Finite.of_injective BundleAllocation.bundle fun A B h ↦ BundleAllocation.ext h
  let _ : Fintype (BundleAllocation n m) := Fintype.ofFinite _
  rw [expectedUtility, tsum_fintype]
  have hmap : ∀ tr : Trace n m,
      (τ.map traceToAllocation) (traceToAllocation tr) = τ tr := fun tr ↦ by
    rw [PMF.map_apply, tsum_eq_single tr]
    · simp
    · intro tr' hne
      simp [hinj.ne hne.symm]
  have hzero : ∀ A : BundleAllocation n m,
      A ∉ Finset.univ.image traceToAllocation →
        (τ.map traceToAllocation A).toReal * W.bundleVal i (A.bundle j) = 0 := by
    intro A hA
    have hnot : ∀ tr : Trace n m, traceToAllocation tr ≠ A := fun tr heq ↦
      hA (Finset.mem_image.2 ⟨tr, Finset.mem_univ tr, heq⟩)
    have hpmf : τ.map traceToAllocation A = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_eq_zero fun tr _ ↦ by simp [Ne.symm (hnot tr)]
    simp [hpmf]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image traceToAllocation))
    (fun A _ hA ↦ hzero A hA),
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun tr _ ↦ ?_
  rw [hmap]

/-- Linearity of expectation across items: `E[u_i(A_j)] = ∑_k P(F_k, j) · u_i(F_k)`. -/
theorem expectedUtility_eq_sum_itemWinProb {n m : ℕ} (τ : PMF (Trace n m))
    (W : AdditiveValuation n m ℝ) (i j : Fin n) :
    expectedUtility (τ.map traceToAllocation) W i j =
      ∑ k : Fin m, itemWinProb τ k j * W.weight i k := by
  rw [expectedUtility_map_traceToAllocation]
  simp_rw [bundleVal_traceToAllocation, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [itemWinProb, Finset.sum_mul]
  refine Finset.sum_congr rfl fun tr _ ↦ ?_
  split_ifs <;> ring

theorem expectedUtility_nonneg {n m : ℕ} (τ : PMF (Trace n m))
    (W : AdditiveValuation n m ℝ) (i j : Fin n) :
    0 ≤ expectedUtility (τ.map traceToAllocation) W i j := by
  rw [expectedUtility_eq_sum_itemWinProb]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (itemWinProb_nonneg τ k j) (W.weight_nonneg i k)

/-! ### Generic round-by-round trace distribution builder -/

/-- Build a trace distribution over `m` rounds from a per-round conditional kernel
`step k hist : PMF (Option (Fin n))` depending on the round `k` and prefix `hist : Trace n k`. -/
noncomputable def buildTracePMF {n : ℕ} :
    ∀ {m : ℕ}, (∀ (k : Fin m), Trace n k.val → PMF (Option (Fin n))) → PMF (Trace n m)
  | 0, _ => PMF.pure Fin.elim0
  | m + 1, step =>
    let prev : PMF (Trace n m) :=
      buildTracePMF fun k hist ↦ step k.castSucc hist
    prev.bind fun hist ↦
      (step (Fin.last m) hist).map fun o ↦ Fin.snoc hist o

theorem buildTracePMF_zero {n : ℕ}
    (step : ∀ (k : Fin 0), Trace n k.val → PMF (Option (Fin n))) :
    buildTracePMF step = PMF.pure Fin.elim0 := by rfl

theorem buildTracePMF_succ_apply {n m : ℕ}
    (step : ∀ (k : Fin (m + 1)), Trace n k.val → PMF (Option (Fin n)))
    (tr : Trace n (m + 1)) :
    buildTracePMF step tr =
      buildTracePMF (fun k hist ↦ step k.castSucc hist) (Fin.init tr) *
        step (Fin.last m) (Fin.init tr) (tr (Fin.last m)) := by
  classical
  change ((buildTracePMF fun k hist ↦ step k.castSucc hist).bind fun hist ↦
      (step (Fin.last m) hist).map fun o ↦ (Fin.snoc hist o : Trace n (m + 1))) tr = _
  rw [PMF.bind_apply, tsum_eq_single (Fin.init tr)]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single (tr (Fin.last m))]
    · simp [Fin.snoc_init_self]
    · intro o ho
      have hne : (Fin.snoc (Fin.init tr) o : Trace n (m + 1)) ≠ tr := fun heq ↦ by
        apply ho
        have := congrFun heq (Fin.last m)
        simpa [Fin.snoc_last] using this
      simp [hne.symm]
  · intro hist hne
    have hmap : ((step (Fin.last m) hist).map fun o ↦ (Fin.snoc hist o : Trace n (m + 1))) tr =
        0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun o _ ↦ ?_
      have hne' : tr ≠ (Fin.snoc hist o : Trace n (m + 1)) := fun heq ↦ by
        apply hne
        funext r
        have := congrFun heq r.castSucc
        simpa [Fin.init, Fin.snoc_castSucc] using this.symm
      simp [hne']
    simp [hmap]

theorem buildTracePMF_succ_apply_toReal {n m : ℕ}
    (step : ∀ (k : Fin (m + 1)), Trace n k.val → PMF (Option (Fin n)))
    (tr : Trace n (m + 1)) :
    (buildTracePMF step tr).toReal =
      (buildTracePMF (fun k hist ↦ step k.castSucc hist) (Fin.init tr)).toReal *
        (step (Fin.last m) (Fin.init tr) (tr (Fin.last m))).toReal := by
  rw [buildTracePMF_succ_apply, ENNReal.toReal_mul]

/-- Marginalizing out the final round of `buildTracePMF` recovers the prefix distribution. -/
theorem buildTracePMF_map_init {n m : ℕ}
    (step : ∀ (k : Fin (m + 1)), Trace n k.val → PMF (Option (Fin n))) :
    (buildTracePMF step).map Fin.init =
      buildTracePMF (fun k hist ↦ step k.castSucc hist) := by
  change ((buildTracePMF fun k hist ↦ step k.castSucc hist).bind fun hist ↦
      (step (Fin.last m) hist).map fun o ↦ (Fin.snoc hist o : Trace n (m + 1))).map Fin.init = _
  rw [PMF.map_bind]
  have hconst : ∀ hist : Trace n m,
      ((step (Fin.last m) hist).map (fun o ↦ (Fin.snoc hist o : Trace n (m + 1)))).map Fin.init =
        PMF.pure hist := by
    intro hist
    rw [PMF.map_comp]
    have hfn : Fin.init ∘ (fun o : Option (Fin n) ↦ (Fin.snoc hist o : Trace n (m + 1))) =
        Function.const _ hist := by
      funext o r
      simp [Fin.init, Fin.snoc_castSucc]
    rw [hfn, PMF.map_const]
  simp_rw [hconst]
  exact PMF.bind_pure _

/-- Expected item-win probability for an earlier round `k.castSucc` equals its probability in the
prefix distribution. -/
theorem itemWinProb_buildTracePMF_castSucc {n m : ℕ}
    (step : ∀ (k : Fin (m + 1)), Trace n k.val → PMF (Option (Fin n)))
    (k : Fin m) (j : Fin n) :
    itemWinProb (buildTracePMF step) k.castSucc j =
      itemWinProb (buildTracePMF fun r hist ↦ step r.castSucc hist) k j := by
  classical
  have hmap := buildTracePMF_map_init step
  simp only [itemWinProb]
  rw [← hmap]
  have happly : ∀ hist : Trace n m,
      (((buildTracePMF step).map Fin.init) hist).toReal =
        ∑ tr : Trace n (m + 1), if hist = Fin.init tr then (buildTracePMF step tr).toReal else 0 :=
    fun hist ↦ by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top)]
      refine Finset.sum_congr rfl fun tr _ ↦ ?_
      split_ifs <;> simp
  simp_rw [happly]
  have h1 : ∑ hist : Trace n m,
      (if hist k = some j then
        ∑ tr : Trace n (m + 1), if hist = Fin.init tr then (buildTracePMF step tr).toReal else 0
      else 0) =
      ∑ hist : Trace n m, ∑ tr : Trace n (m + 1),
        if hist = Fin.init tr ∧ hist k = some j then (buildTracePMF step tr).toReal else 0 := by
    refine Finset.sum_congr rfl fun hist _ ↦ ?_
    split_ifs with hk
    · refine Finset.sum_congr rfl fun tr _ ↦ ?_
      simp [hk]
    · simp [hk]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun tr _ ↦ ?_
  rw [Finset.sum_eq_single (Fin.init tr)]
  · simp [Fin.init]
  · intro hist _ hne
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Support characterization for `buildTracePMF`: a trace has positive probability iff its prefix
and final transition both have positive probability. -/
theorem mem_support_buildTracePMF_succ {n m : ℕ}
    (step : ∀ (k : Fin (m + 1)), Trace n k.val → PMF (Option (Fin n)))
    (tr : Trace n (m + 1)) :
    tr ∈ (buildTracePMF step).support ↔
      Fin.init tr ∈ (buildTracePMF fun k hist ↦ step k.castSucc hist).support ∧
        tr (Fin.last m) ∈ (step (Fin.last m) (Fin.init tr)).support := by
  simp only [PMF.mem_support_iff, buildTracePMF_succ_apply, mul_ne_zero_iff]

/-! ### Weighted LIKE and LIKE mechanisms -/

private noncomputable def weightedLikeStepNonempty {n : ℕ} (w : Entitlements n)
    (B : Finset (Fin n)) (hB : B.Nonempty) : PMF (Option (Fin n)) :=
  ⟨fun o ↦ match o with
    | none => 0
    | some i => if i ∈ B then ENNReal.ofReal (w.weight i / ∑ l ∈ B, w.weight l) else 0,
   by
    have htot : 0 < ∑ l ∈ B, w.weight l := w.sum_weight_pos hB
    have hsum_eq : (∑ o : Option (Fin n), match o with
        | none => (0 : ℝ≥0∞)
        | some i => if i ∈ B then ENNReal.ofReal (w.weight i / ∑ l ∈ B, w.weight l) else 0) =
        1 := by
      rw [Fintype.sum_option, zero_add]
      have hsum : (∑ i : Fin n,
          if i ∈ B then ENNReal.ofReal (w.weight i / ∑ l ∈ B, w.weight l) else 0) =
          ∑ i ∈ B, ENNReal.ofReal (w.weight i / ∑ l ∈ B, w.weight l) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg (w.weight_nonneg i) htot.le),
        ← Finset.sum_div, div_self (ne_of_gt htot), ENNReal.ofReal_one]
    simpa only [← hsum_eq] using hasSum_fintype (fun o : Option (Fin n) ↦ match o with
      | none => (0 : ℝ≥0∞)
      | some i => if i ∈ B then ENNReal.ofReal (w.weight i / ∑ l ∈ B, w.weight l) else 0)⟩

/-- One-round probability distribution of the Weighted LIKE mechanism given positive entitlements
`w` and bidder set `B` (`main.tex`, Section 4). -/
noncomputable def weightedLikeStepPMF {n : ℕ} (w : Entitlements n) (B : Finset (Fin n)) :
    PMF (Option (Fin n)) :=
  if hB : B.Nonempty then weightedLikeStepNonempty w B hB else PMF.pure none

theorem weightedLikeStepPMF_empty {n : ℕ} (w : Entitlements n) :
    weightedLikeStepPMF w ∅ = PMF.pure none := by
  simp [weightedLikeStepPMF]

theorem weightedLikeStepPMF_apply_some_toReal {n : ℕ} (w : Entitlements n) (B : Finset (Fin n))
    (i : Fin n) :
    (weightedLikeStepPMF w B (some i)).toReal =
      if i ∈ B then w.weight i / ∑ l ∈ B, w.weight l else 0 := by
  by_cases hB : B.Nonempty
  · have htot : 0 < ∑ l ∈ B, w.weight l := w.sum_weight_pos hB
    rw [weightedLikeStepPMF, dite_eq_left hB]
    change (if i ∈ B then ENNReal.ofReal (w.weight i / ∑ l ∈ B, w.weight l) else 0).toReal = _
    split_ifs with hi
    · exact ENNReal.toReal_ofReal (div_nonneg (w.weight_nonneg i) htot.le)
    · simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    subst hB
    simp [weightedLikeStepPMF_empty]

theorem weightedLikeStepPMF_apply_none {n : ℕ} (w : Entitlements n) {B : Finset (Fin n)}
    (hB : B.Nonempty) :
    weightedLikeStepPMF w B none = 0 := by
  rw [weightedLikeStepPMF, dite_eq_left hB]
  rfl

theorem weightedLikeStepPMF_of_equal {n : ℕ} {w : Entitlements n} (heq : IsEqualEntitlements w)
    (B : Finset (Fin n)) :
    weightedLikeStepPMF w B = weightedLikeStepPMF (Entitlements.equal n) B := by
  by_cases hB : B.Nonempty
  · ext o
    rw [weightedLikeStepPMF, dite_eq_left hB, weightedLikeStepPMF, dite_eq_left hB]
    cases o with
    | none => rfl
    | some i =>
      change (if i ∈ B then ENNReal.ofReal (w.weight i / ∑ l ∈ B, w.weight l) else 0) =
        (if i ∈ B then ENNReal.ofReal (1 / ∑ l ∈ B, (1 : ℝ)) else 0)
      split_ifs with hi
      · congr 1
        have hconst : ∀ l ∈ B, w.weight l = w.weight i := fun l _ ↦ heq l i
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_const, nsmul_eq_mul, mul_one]
        have hne : w.weight i ≠ 0 := w.weight_ne_zero i
        field_simp [hne]
      · rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    subst hB
    simp [weightedLikeStepPMF_empty]

/-- Trace distribution of the Weighted LIKE mechanism over `m` rounds. -/
noncomputable def weightedLikeTracePMF {n m : ℕ} (w : Entitlements n) (bids : BidProfile n m) :
    PMF (Trace n m) :=
  buildTracePMF fun k _ ↦ weightedLikeStepPMF w (bidders bids k)

theorem weightedLikeTracePMF_zero {n : ℕ} (w : Entitlements n) (bids : BidProfile n 0) :
    weightedLikeTracePMF w bids = PMF.pure Fin.elim0 := by rfl

theorem mem_support_weightedLikeTracePMF_succ {n m : ℕ} (w : Entitlements n)
    (bids : BidProfile n (m + 1)) (tr : Trace n (m + 1)) :
    tr ∈ (weightedLikeTracePMF w bids).support ↔
      Fin.init tr ∈ (weightedLikeTracePMF w (fun i r ↦ bids i r.castSucc)).support ∧
        tr (Fin.last m) ∈ (weightedLikeStepPMF w (bidders bids (Fin.last m))).support :=
  mem_support_buildTracePMF_succ _ tr

/-- Randomized bundle allocation produced by the Weighted LIKE mechanism. -/
noncomputable def weightedLikePMF {n m : ℕ} (w : Entitlements n) (bids : BidProfile n m) :
    PMF (BundleAllocation n m) :=
  (weightedLikeTracePMF w bids).map traceToAllocation

theorem weightedLikePMF_eq_map {n m : ℕ} (w : Entitlements n) (bids : BidProfile n m) :
    weightedLikePMF w bids = (weightedLikeTracePMF w bids).map traceToAllocation := by rfl

/-- Randomized bundle allocation produced by the equal-entitlement LIKE mechanism. -/
noncomputable def likePMF {n m : ℕ} (bids : BidProfile n m) : PMF (BundleAllocation n m) :=
  weightedLikePMF (Entitlements.equal n) bids

theorem likePMF_eq {n m : ℕ} (bids : BidProfile n m) :
    likePMF bids = weightedLikePMF (Entitlements.equal n) bids := by rfl

theorem likePMF_eq_fun (n m : ℕ) :
    (likePMF (n := n) (m := m)) = weightedLikePMF (Entitlements.equal n) := by rfl

theorem weightedLikePMF_of_equal {n m : ℕ} {w : Entitlements n} (heq : IsEqualEntitlements w)
    (bids : BidProfile n m) :
    weightedLikePMF w bids = likePMF bids := by
  simp only [weightedLikePMF, likePMF, weightedLikeTracePMF]
  congr 2
  funext k _
  exact weightedLikeStepPMF_of_equal heq (bidders bids k)

/-- In Weighted LIKE, the marginal probability `P(F_k, j)` that agent `j` receives item `k`
depends only on the round-`k` bidders `B_k` and equals `w_j / ∑_{l ∈ B_k} w_l` if `j ∈ B_k`
(and `0` otherwise). -/
theorem itemWinProb_weightedLikeTracePMF {n : ℕ} :
    ∀ {m : ℕ} (w : Entitlements n) (bids : BidProfile n m) (k : Fin m) (j : Fin n),
      itemWinProb (weightedLikeTracePMF w bids) k j =
        if j ∈ bidders bids k then w.weight j / ∑ l ∈ bidders bids k, w.weight l else 0
  | 0, _, _, k, _ => k.elim0
  | m + 1, w, bids, k, j => by
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · -- Last item `Fin.last m`
      classical
      simp only [itemWinProb, weightedLikeTracePMF]
      have hsplit : ∀ tr : Trace n (m + 1),
          (if tr (Fin.last m) = some j then
            (buildTracePMF (fun r _ ↦ weightedLikeStepPMF w (bidders bids r)) tr).toReal
          else 0) =
          (if tr (Fin.last m) = some j then
            (buildTracePMF (fun r _ ↦ weightedLikeStepPMF w (bidders bids r.castSucc))
              (Fin.init tr)).toReal *
              (weightedLikeStepPMF w (bidders bids (Fin.last m)) (some j)).toReal
          else 0) := by
        intro tr
        split_ifs with h
        · rw [buildTracePMF_succ_apply_toReal, h]
        · rfl
      simp_rw [hsplit]
      have hbij : ∑ tr : Trace n (m + 1),
          (if tr (Fin.last m) = some j then
            (buildTracePMF (fun r _ ↦ weightedLikeStepPMF w (bidders bids r.castSucc))
              (Fin.init tr)).toReal *
              (weightedLikeStepPMF w (bidders bids (Fin.last m)) (some j)).toReal
          else 0) =
          ∑ hist : Trace n m,
            (buildTracePMF (fun r _ ↦ weightedLikeStepPMF w (bidders bids r.castSucc))
              hist).toReal *
              (weightedLikeStepPMF w (bidders bids (Fin.last m)) (some j)).toReal := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun tr _ ↦ Fin.init tr)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun tr₁ h₁ tr₂ h₂ heq ↦ by
            have hl₁ : tr₁ (Fin.last m) = some j := (Finset.mem_filter.1 h₁).2
            have hl₂ : tr₂ (Fin.last m) = some j := (Finset.mem_filter.1 h₂).2
            rw [← Fin.snoc_init_self tr₁, ← Fin.snoc_init_self tr₂, heq, hl₁, hl₂])
          (fun hist _ ↦ ⟨Fin.snoc hist (some j),
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.snoc_last _ _⟩,
            Fin.init_snoc _ _⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul,
        weightedLikeStepPMF_apply_some_toReal]
    · -- Earlier item `k'.castSucc`
      rw [weightedLikeTracePMF, itemWinProb_buildTracePMF_castSucc]
      exact itemWinProb_weightedLikeTracePMF w (fun i r ↦ bids i r.castSucc) k' j

theorem expectedUtility_weightedLike {n m : ℕ} (w : Entitlements n) (bids : BidProfile n m)
    (W : AdditiveValuation n m ℝ) (i j : Fin n) :
    expectedUtility (weightedLikePMF w bids) W i j =
      ∑ k : Fin m,
        (if j ∈ bidders bids k then w.weight j / ∑ l ∈ bidders bids k, w.weight l else 0) *
          W.weight i k := by
  rw [weightedLikePMF, expectedUtility_eq_sum_itemWinProb]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [itemWinProb_weightedLikeTracePMF]

/-! ### Weighted Balanced LIKE and Balanced LIKE mechanisms -/

/-- Minimum normalized load `min_{j ∈ B} (c_j / w_j)` among a nonempty set `B` of bidders. -/
noncomputable def minNormalizedLoad {n : ℕ} (w : Entitlements n) (c : Fin n → ℕ)
    (B : Finset (Fin n)) (hB : B.Nonempty) : ℝ :=
  (B.image fun j ↦ (c j : ℝ) / w.weight j).min' (hB.image _)

/-- Set of bidders in `B` achieving the minimum normalized load `c_j / w_j`. -/
noncomputable def minLoadBidders {n : ℕ} (w : Entitlements n) (c : Fin n → ℕ)
    (B : Finset (Fin n)) (hB : B.Nonempty) : Finset (Fin n) :=
  B.filter fun j ↦ (c j : ℝ) / w.weight j = minNormalizedLoad w c B hB

theorem minLoadBidders_subset {n : ℕ} (w : Entitlements n) (c : Fin n → ℕ)
    (B : Finset (Fin n)) (hB : B.Nonempty) :
    minLoadBidders w c B hB ⊆ B :=
  Finset.filter_subset _ _

theorem minLoadBidders_nonempty {n : ℕ} (w : Entitlements n) (c : Fin n → ℕ)
    (B : Finset (Fin n)) (hB : B.Nonempty) :
    (minLoadBidders w c B hB).Nonempty := by
  obtain ⟨j, hj, hmin⟩ :=
    Finset.mem_image.1 ((B.image fun j ↦ (c j : ℝ) / w.weight j).min'_mem (hB.image _))
  exact ⟨j, Finset.mem_filter.2 ⟨hj, hmin⟩⟩

theorem mem_minLoadBidders_iff {n : ℕ} (w : Entitlements n) (c : Fin n → ℕ)
    (B : Finset (Fin n)) (hB : B.Nonempty) (j : Fin n) :
    j ∈ minLoadBidders w c B hB ↔
      j ∈ B ∧ ∀ l ∈ B, (c j : ℝ) / w.weight j ≤ (c l : ℝ) / w.weight l := by
  rw [minLoadBidders, Finset.mem_filter, minNormalizedLoad]
  constructor
  · rintro ⟨hj, heq⟩
    refine ⟨hj, fun l hl ↦ ?_⟩
    rw [heq]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hl)
  · rintro ⟨hj, hle⟩
    refine ⟨hj, le_antisymm ?_ (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj))⟩
    rw [Finset.le_min'_iff]
    intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    exact hle l hl

theorem minLoadBidders_of_equal {n : ℕ} {w : Entitlements n} (heq : IsEqualEntitlements w)
    (c : Fin n → ℕ) (B : Finset (Fin n)) (hB : B.Nonempty) :
    minLoadBidders w c B hB = minLoadBidders (Entitlements.equal n) c B hB := by
  ext j
  rw [mem_minLoadBidders_iff, mem_minLoadBidders_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun l _ ↦ ?_
  rw [Entitlements.equal_weight, Entitlements.equal_weight, div_one, div_one, heq l j]
  exact div_le_div_iff_of_pos_right (w.weight_pos j)

/-- One-round probability distribution of the Weighted Balanced LIKE mechanism given entitlements
`w`, current bundle counts `c`, and bidder set `B` (`main.tex`, Section 4). -/
noncomputable def weightedBalancedLikeStepPMF {n : ℕ} (w : Entitlements n) (c : Fin n → ℕ)
    (B : Finset (Fin n)) : PMF (Option (Fin n)) :=
  if hB : B.Nonempty then
    (Cslib.Probability.PMF.uniformOfFinset (minLoadBidders w c B hB)
      (minLoadBidders_nonempty w c B hB)).map some
  else
    PMF.pure none

theorem weightedBalancedLikeStepPMF_empty {n : ℕ} (w : Entitlements n) (c : Fin n → ℕ) :
    weightedBalancedLikeStepPMF w c ∅ = PMF.pure none := by
  simp [weightedBalancedLikeStepPMF]

theorem weightedBalancedLikeStepPMF_apply_some_toReal {n : ℕ} (w : Entitlements n) (c : Fin n → ℕ)
    (B : Finset (Fin n)) (hB : B.Nonempty) (i : Fin n) :
    (weightedBalancedLikeStepPMF w c B (some i)).toReal =
      if i ∈ minLoadBidders w c B hB then ((minLoadBidders w c B hB).card : ℝ)⁻¹ else 0 := by
  rw [weightedBalancedLikeStepPMF, dite_eq_left hB]
  rw [PMF.map_apply, tsum_eq_single i]
  · simp only [↓reduceIte, Cslib.Probability.PMF.uniformOfFinset_apply]
    split_ifs
    · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · simp
  · intro j hj
    simp [hj.symm]

theorem mem_support_weightedBalancedLikeStepPMF_some {n : ℕ} (w : Entitlements n) (c : Fin n → ℕ)
    (B : Finset (Fin n)) (hB : B.Nonempty) (i : Fin n) :
    some i ∈ (weightedBalancedLikeStepPMF w c B).support ↔ i ∈ minLoadBidders w c B hB := by
  rw [weightedBalancedLikeStepPMF, dite_eq_left hB]
  simp only [PMF.support_map, Set.mem_image,
    Cslib.Probability.PMF.mem_support_uniformOfFinset_iff]
  exact ⟨fun ⟨j, hj, heq⟩ ↦ Option.some.inj heq ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩

theorem weightedBalancedLikeStepPMF_apply_none {n : ℕ} (w : Entitlements n) (c : Fin n → ℕ)
    {B : Finset (Fin n)} (hB : B.Nonempty) :
    weightedBalancedLikeStepPMF w c B none = 0 := by
  rw [weightedBalancedLikeStepPMF, dite_eq_left hB, PMF.map_apply, tsum_fintype]
  exact Finset.sum_eq_zero fun j _ ↦ by simp

theorem weightedBalancedLikeStepPMF_of_equal {n : ℕ} {w : Entitlements n}
    (heq : IsEqualEntitlements w) (c : Fin n → ℕ) (B : Finset (Fin n)) :
    weightedBalancedLikeStepPMF w c B =
      weightedBalancedLikeStepPMF (Entitlements.equal n) c B := by
  by_cases hB : B.Nonempty
  · rw [weightedBalancedLikeStepPMF, dite_eq_left hB, weightedBalancedLikeStepPMF, dite_eq_left hB]
    congr 1
    ext i
    simp [Cslib.Probability.PMF.uniformOfFinset_apply, minLoadBidders_of_equal heq c B hB]
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    subst hB
    simp [weightedBalancedLikeStepPMF_empty]

/-- Trace distribution of the Weighted Balanced LIKE mechanism over `m` rounds. -/
noncomputable def weightedBalancedLikeTracePMF {n m : ℕ} (w : Entitlements n)
    (bids : BidProfile n m) : PMF (Trace n m) :=
  buildTracePMF fun k hist ↦ weightedBalancedLikeStepPMF w (prefixCounts hist) (bidders bids k)

theorem weightedBalancedLikeTracePMF_zero {n : ℕ} (w : Entitlements n) (bids : BidProfile n 0) :
    weightedBalancedLikeTracePMF w bids = PMF.pure Fin.elim0 := by rfl

theorem weightedBalancedLikeTracePMF_succ_apply {n m : ℕ} (w : Entitlements n)
    (bids : BidProfile n (m + 1)) (tr : Trace n (m + 1)) :
    weightedBalancedLikeTracePMF w bids tr =
      weightedBalancedLikeTracePMF w (fun i r ↦ bids i r.castSucc) (Fin.init tr) *
        weightedBalancedLikeStepPMF w (prefixCounts (Fin.init tr))
          (bidders bids (Fin.last m)) (tr (Fin.last m)) := by
  rw [weightedBalancedLikeTracePMF, buildTracePMF_succ_apply]
  rfl

theorem weightedBalancedLikeTracePMF_succ_apply_toReal {n m : ℕ} (w : Entitlements n)
    (bids : BidProfile n (m + 1)) (tr : Trace n (m + 1)) :
    (weightedBalancedLikeTracePMF w bids tr).toReal =
      (weightedBalancedLikeTracePMF w (fun i r ↦ bids i r.castSucc) (Fin.init tr)).toReal *
        (weightedBalancedLikeStepPMF w (prefixCounts (Fin.init tr))
          (bidders bids (Fin.last m)) (tr (Fin.last m))).toReal := by
  rw [weightedBalancedLikeTracePMF, buildTracePMF_succ_apply_toReal]
  rfl

theorem itemWinProb_weightedBalancedLikeTracePMF_castSucc {n m : ℕ} (w : Entitlements n)
    (bids : BidProfile n (m + 1)) (k : Fin m) (j : Fin n) :
    itemWinProb (weightedBalancedLikeTracePMF w bids) k.castSucc j =
      itemWinProb (weightedBalancedLikeTracePMF w (fun i r ↦ bids i r.castSucc)) k j :=
  itemWinProb_buildTracePMF_castSucc _ k j

theorem mem_support_weightedBalancedLikeTracePMF_succ {n m : ℕ} (w : Entitlements n)
    (bids : BidProfile n (m + 1)) (tr : Trace n (m + 1)) :
    tr ∈ (weightedBalancedLikeTracePMF w bids).support ↔
      Fin.init tr ∈ (weightedBalancedLikeTracePMF w (fun i r ↦ bids i r.castSucc)).support ∧
        tr (Fin.last m) ∈
          (weightedBalancedLikeStepPMF w (prefixCounts (Fin.init tr))
            (bidders bids (Fin.last m))).support :=
  mem_support_buildTracePMF_succ _ tr

/-- Randomized bundle allocation produced by the Weighted Balanced LIKE mechanism. -/
noncomputable def weightedBalancedLikePMF {n m : ℕ} (w : Entitlements n) (bids : BidProfile n m) :
    PMF (BundleAllocation n m) :=
  (weightedBalancedLikeTracePMF w bids).map traceToAllocation

theorem weightedBalancedLikePMF_eq_map {n m : ℕ} (w : Entitlements n) (bids : BidProfile n m) :
    weightedBalancedLikePMF w bids = (weightedBalancedLikeTracePMF w bids).map traceToAllocation :=
  by rfl

/-- Randomized bundle allocation produced by the equal-entitlement Balanced LIKE mechanism. -/
noncomputable def balancedLikePMF {n m : ℕ} (bids : BidProfile n m) :
    PMF (BundleAllocation n m) :=
  weightedBalancedLikePMF (Entitlements.equal n) bids

theorem balancedLikePMF_eq {n m : ℕ} (bids : BidProfile n m) :
    balancedLikePMF bids = weightedBalancedLikePMF (Entitlements.equal n) bids := by rfl

theorem balancedLikePMF_eq_fun (n m : ℕ) :
    (balancedLikePMF (n := n) (m := m)) = weightedBalancedLikePMF (Entitlements.equal n) := by rfl

theorem weightedBalancedLikePMF_of_equal {n m : ℕ} {w : Entitlements n}
    (heq : IsEqualEntitlements w) (bids : BidProfile n m) :
    weightedBalancedLikePMF w bids = balancedLikePMF bids := by
  simp only [weightedBalancedLikePMF, balancedLikePMF, weightedBalancedLikeTracePMF]
  congr 2
  funext k hist
  exact weightedBalancedLikeStepPMF_of_equal heq (prefixCounts hist) (bidders bids k)

/-- Tail-conditioned trace distribution of Weighted Balanced LIKE starting from initial bundle
counts `c : Fin n → ℕ`. -/
noncomputable def wblFromCountsPMF {n : ℕ} (w : Entitlements n) :
    ∀ {m : ℕ}, (Fin n → ℕ) → BidProfile n m → PMF (Trace n m)
  | 0, _, _ => PMF.pure Fin.elim0
  | m + 1, c, bids =>
    (weightedBalancedLikeStepPMF w c (bidders bids 0)).bind fun o ↦
      let c' : Fin n → ℕ := fun a ↦ c a + if o = some a then 1 else 0
      (wblFromCountsPMF w c' (fun a r ↦ bids a r.succ)).map fun tail ↦
        (Fin.cons o tail : Trace n (m + 1))

private theorem wblFromCountsPMF_succ_apply {n m : ℕ} (w : Entitlements n) (c : Fin n → ℕ)
    (bids : BidProfile n (m + 1)) (tr : Trace n (m + 1)) :
    wblFromCountsPMF w c bids tr =
      weightedBalancedLikeStepPMF w c (bidders bids 0) (tr 0) *
        wblFromCountsPMF w (fun a ↦ c a + if tr 0 = some a then 1 else 0)
          (fun a r ↦ bids a r.succ) (Fin.tail tr) := by
  classical
  change ((weightedBalancedLikeStepPMF w c (bidders bids 0)).bind fun o ↦
    (wblFromCountsPMF w (fun a ↦ c a + if o = some a then 1 else 0)
      (fun a r ↦ bids a r.succ)).map fun tail ↦ (Fin.cons o tail : Trace n (m + 1))) tr = _
  rw [PMF.bind_apply, tsum_eq_single (tr 0)]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single (Fin.tail tr)]
    · simp [Fin.cons_self_tail]
    · intro tail hne
      have hne' : (Fin.cons (tr 0) tail : Trace n (m + 1)) ≠ tr := fun heq ↦ by
        apply hne
        funext r
        have := congrFun heq r.succ
        simpa [Fin.tail, Fin.cons_succ] using this
      simp [hne'.symm]
  · intro o ho
    have hmap : ((wblFromCountsPMF w (fun a ↦ c a + if o = some a then 1 else 0)
        (fun a r ↦ bids a r.succ)).map fun tail ↦ (Fin.cons o tail : Trace n (m + 1))) tr = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun tail _ ↦ ?_
      have hne' : tr ≠ (Fin.cons o tail : Trace n (m + 1)) := fun heq ↦ by
        apply ho
        have := congrFun heq 0
        simpa using this.symm
      simp [hne']
    simp [hmap]

/-- Starting from zero counts, `wblFromCountsPMF` equals `weightedBalancedLikeTracePMF`. -/
theorem wblFromCountsPMF_zero_eq_tracePMF {n m : ℕ} (w : Entitlements n)
    (bids : BidProfile n m) :
    wblFromCountsPMF w (fun _ ↦ 0) bids = weightedBalancedLikeTracePMF w bids := by
  have hprod_build : ∀ {k : ℕ} (c₀ : Fin n → ℕ) (b : BidProfile n k) (t : Trace n k),
      buildTracePMF (fun r hist ↦
          weightedBalancedLikeStepPMF w (fun a ↦ c₀ a + prefixCounts hist a) (bidders b r)) t =
        ∏ r : Fin k,
          weightedBalancedLikeStepPMF w
            (fun a ↦ c₀ a + (Finset.univ.filter fun s : Fin r.val ↦
              t (s.castLE r.isLt.le) = some a).card)
            (bidders b r) (t r) := by
    intro k
    induction k with
    | zero =>
      intro c₀ b t
      have ht : t = Fin.elim0 := Subsingleton.elim _ _
      subst ht
      simp [buildTracePMF]
    | succ k ih =>
      intro c₀ b t
      rw [buildTracePMF_succ_apply, Fin.prod_univ_castSucc]
      have hih := ih c₀ (fun a r ↦ b a r.castSucc) (Fin.init t)
      have h1 : (buildTracePMF fun r hist ↦
          weightedBalancedLikeStepPMF w (fun a ↦ c₀ a + prefixCounts hist a)
            (bidders b r.castSucc)) (Fin.init t) =
          ∏ r : Fin k,
            weightedBalancedLikeStepPMF w
              (fun a ↦ c₀ a + (Finset.univ.filter fun s : Fin r.val ↦
                t (s.castLE r.castSucc.isLt.le) = some a).card)
              (bidders b r.castSucc) (t r.castSucc) := by
        convert hih using 2
        · congr 1
        · rfl
      rw [h1]
      rfl
  have hprod_from : ∀ {k : ℕ} (c₀ : Fin n → ℕ) (b : BidProfile n k) (t : Trace n k),
      wblFromCountsPMF w c₀ b t =
        ∏ r : Fin k,
          weightedBalancedLikeStepPMF w
            (fun a ↦ c₀ a + (Finset.univ.filter fun s : Fin r.val ↦
              t (s.castLE r.isLt.le) = some a).card)
            (bidders b r) (t r) := by
    intro k
    induction k with
    | zero =>
      intro c₀ b t
      have ht : t = Fin.elim0 := Subsingleton.elim _ _
      subst ht
      simp [wblFromCountsPMF]
    | succ k ih =>
      intro c₀ b t
      rw [wblFromCountsPMF_succ_apply, ih _ _ (Fin.tail t), Fin.prod_univ_succ]
      have h0 : weightedBalancedLikeStepPMF w c₀ (bidders b 0) (t 0) =
          weightedBalancedLikeStepPMF w
            (fun a ↦ c₀ a + (Finset.univ.filter fun s : Fin (0 : Fin (k + 1)).val ↦
              t (s.castLE (0 : Fin (k + 1)).isLt.le) = some a).card)
            (bidders b 0) (t 0) := by
        have hf : c₀ = fun a ↦ c₀ a + (Finset.univ.filter fun s : Fin (0 : Fin (k + 1)).val ↦
            t (s.castLE (0 : Fin (k + 1)).isLt.le) = some a).card := by
          funext a
          have hempty : (Finset.univ.filter fun s : Fin (0 : Fin (k + 1)).val ↦
              t (s.castLE (0 : Fin (k + 1)).isLt.le) = some a) = ∅ := by
            ext s
            exact absurd s.isLt (Nat.not_lt_zero _)
          rw [hempty, Finset.card_empty, add_zero]
        rw [← hf]
      rw [h0]
      congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hcard : ∀ a : Fin n,
          (Finset.univ.filter fun s : Fin (r.succ.val) ↦
            t (s.castLE r.succ.isLt.le) = some a).card =
          (if t 0 = some a then 1 else 0) +
            (Finset.univ.filter fun s : Fin r.val ↦
              Fin.tail t (s.castLE r.isLt.le) = some a).card := by
        intro a
        classical
        rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter,
          Finset.sum_filter]
        change (∑ s : Fin (r.val + 1),
            if t (s.castLE r.succ.isLt.le) = some a then 1 else 0) = _
        rw [Fin.sum_univ_succ]
        rfl
      have hfn : (fun a ↦ (c₀ a + if t 0 = some a then 1 else 0) +
            (Finset.univ.filter fun s : Fin r.val ↦
              Fin.tail t (s.castLE r.isLt.le) = some a).card) =
          (fun a ↦ c₀ a + (Finset.univ.filter fun s : Fin (r.succ.val) ↦
            t (s.castLE r.succ.isLt.le) = some a).card) := by
        funext a
        rw [hcard a, add_assoc]
      rw [hfn]
      rfl
  ext tr
  rw [hprod_from, weightedBalancedLikeTracePMF]
  simpa using (hprod_build (fun _ ↦ 0) bids tr).symm

theorem expectedUtility_wblFromCounts_zero {n : ℕ} (w : Entitlements n)
    (c : Fin n → ℕ) (W : AdditiveValuation n 0 ℝ) (bids : BidProfile n 0) (i j : Fin n) :
    expectedUtility ((wblFromCountsPMF w c bids).map traceToAllocation) W i j = 0 := by
  rw [expectedUtility_map_traceToAllocation]
  simp [bundleVal_traceToAllocation]

theorem expectedUtility_wblFromCounts_succ {n m : ℕ} (w : Entitlements n)
    (c : Fin n → ℕ) (W : AdditiveValuation n (m + 1) ℝ) (bids : BidProfile n (m + 1))
    (i j : Fin n) :
    expectedUtility ((wblFromCountsPMF w c bids).map traceToAllocation) W i j =
      ∑ o : Option (Fin n),
        (weightedBalancedLikeStepPMF w c (bidders bids 0) o).toReal *
          ((if o = some j then W.weight i 0 else 0) +
            expectedUtility
              ((wblFromCountsPMF w (fun a ↦ c a + if o = some a then 1 else 0)
                (fun a r ↦ bids a r.succ)).map traceToAllocation)
              ⟨fun a r ↦ W.weight a r.succ, fun a r ↦ W.weight_nonneg a r.succ⟩ i j) := by
  classical
  rw [expectedUtility_map_traceToAllocation]
  have hdecomp : ∀ tr : Trace n (m + 1),
      (wblFromCountsPMF w c bids tr).toReal *
          W.bundleVal i ((traceToAllocation tr).bundle j) =
        (weightedBalancedLikeStepPMF w c (bidders bids 0) (tr 0)).toReal *
          (wblFromCountsPMF w (fun a ↦ c a + if tr 0 = some a then 1 else 0)
            (fun a r ↦ bids a r.succ) (Fin.tail tr)).toReal *
          ((if tr 0 = some j then W.weight i 0 else 0) +
            (AdditiveValuation.mk (fun a r ↦ W.weight a r.succ)
              (fun a r ↦ W.weight_nonneg a r.succ)).bundleVal i
              ((traceToAllocation (Fin.tail tr)).bundle j)) := by
    intro tr
    rw [wblFromCountsPMF_succ_apply, ENNReal.toReal_mul, bundleVal_traceToAllocation,
      Fin.sum_univ_succ, bundleVal_traceToAllocation]
    rfl
  simp_rw [hdecomp]
  let e : Trace n (m + 1) ≃ Option (Fin n) × Trace n m :=
    { toFun := fun tr ↦ (tr 0, Fin.tail tr)
      invFun := fun p ↦ (Fin.cons p.1 p.2 : Trace n (m + 1))
      left_inv := fun tr ↦ Fin.cons_self_tail tr
      right_inv := fun p ↦ Prod.ext (by simp) (by funext r; simp [Fin.tail]) }
  have hbij : ∑ tr : Trace n (m + 1),
      (weightedBalancedLikeStepPMF w c (bidders bids 0) (tr 0)).toReal *
        (wblFromCountsPMF w (fun a ↦ c a + if tr 0 = some a then 1 else 0)
          (fun a r ↦ bids a r.succ) (Fin.tail tr)).toReal *
        ((if tr 0 = some j then W.weight i 0 else 0) +
          (AdditiveValuation.mk (fun a r ↦ W.weight a r.succ)
            (fun a r ↦ W.weight_nonneg a r.succ)).bundleVal i
            ((traceToAllocation (Fin.tail tr)).bundle j)) =
      ∑ p : Option (Fin n) × Trace n m,
        (weightedBalancedLikeStepPMF w c (bidders bids 0) p.1).toReal *
          (wblFromCountsPMF w (fun a ↦ c a + if p.1 = some a then 1 else 0)
            (fun a r ↦ bids a r.succ) p.2).toReal *
          ((if p.1 = some j then W.weight i 0 else 0) +
            (AdditiveValuation.mk (fun a r ↦ W.weight a r.succ)
              (fun a r ↦ W.weight_nonneg a r.succ)).bundleVal i
              ((traceToAllocation p.2).bundle j)) :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [expectedUtility_map_traceToAllocation, mul_add]
  have h1 : ∑ tail : Trace n m,
      (weightedBalancedLikeStepPMF w c (bidders bids 0) o).toReal *
        (wblFromCountsPMF w (fun a ↦ c a + if o = some a then 1 else 0)
          (fun a r ↦ bids a r.succ) tail).toReal *
        ((if o = some j then W.weight i 0 else 0) +
          (AdditiveValuation.mk (fun a r ↦ W.weight a r.succ)
            (fun a r ↦ W.weight_nonneg a r.succ)).bundleVal i
            ((traceToAllocation tail).bundle j)) =
      (weightedBalancedLikeStepPMF w c (bidders bids 0) o).toReal *
        ((∑ tail : Trace n m,
          (wblFromCountsPMF w (fun a ↦ c a + if o = some a then 1 else 0)
            (fun a r ↦ bids a r.succ) tail).toReal) *
          (if o = some j then W.weight i 0 else 0)) +
      (weightedBalancedLikeStepPMF w c (bidders bids 0) o).toReal *
        ∑ tail : Trace n m,
          (wblFromCountsPMF w (fun a ↦ c a + if o = some a then 1 else 0)
            (fun a r ↦ bids a r.succ) tail).toReal *
            (AdditiveValuation.mk (fun a r ↦ W.weight a r.succ)
              (fun a r ↦ W.weight_nonneg a r.succ)).bundleVal i
              ((traceToAllocation tail).bundle j) := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun tail _ ↦ ?_
    ring
  rw [h1, Cslib.Probability.PMF.sum_toReal, one_mul]

/-! ### Justice criteria: strategy-proofness and envy-freeness -/

/-- An online randomized mechanism `mech : BidProfile n m → PMF (BundleAllocation n m)` is
strategy-proof on a valuation `W` if no agent `i` can strictly increase her expected utility
by misreporting her bid vector while all other agents bid sincerely (`main.tex`, Section 3.2.1). -/
def IsStrategyProofOn {n m : ℕ} (mech : BidProfile n m → PMF (BundleAllocation n m))
    (W : AdditiveValuation n m ℝ) : Prop :=
  ∀ (i : Fin n) (b_i : Fin m → Bool),
    expectedUtility (mech (Function.update (sincereBids W) i b_i)) W i i ≤
      expectedUtility (mech (sincereBids W)) W i i

theorem isStrategyProofOn_iff {n m : ℕ} (mech : BidProfile n m → PMF (BundleAllocation n m))
    (W : AdditiveValuation n m ℝ) :
    IsStrategyProofOn mech W ↔
      ∀ (i : Fin n) (b_i : Fin m → Bool),
        expectedUtility (mech (Function.update (sincereBids W) i b_i)) W i i ≤
          expectedUtility (mech (sincereBids W)) W i i := Iff.rfl

/-- Dominant-strategy incentive compatibility on a valuation `W`: sincere bidding maximizes
agent `i`'s expected utility regardless of the other agents' bid profile `bids`. -/
def IsDominantStrategyProofOn {n m : ℕ} (mech : BidProfile n m → PMF (BundleAllocation n m))
    (W : AdditiveValuation n m ℝ) : Prop :=
  ∀ (bids : BidProfile n m) (i : Fin n) (b_i : Fin m → Bool),
    expectedUtility (mech (Function.update bids i b_i)) W i i ≤
      expectedUtility (mech (Function.update bids i (sincereBids W i))) W i i

theorem isDominantStrategyProofOn_iff {n m : ℕ}
    (mech : BidProfile n m → PMF (BundleAllocation n m)) (W : AdditiveValuation n m ℝ) :
    IsDominantStrategyProofOn mech W ↔
      ∀ (bids : BidProfile n m) (i : Fin n) (b_i : Fin m → Bool),
        expectedUtility (mech (Function.update bids i b_i)) W i i ≤
          expectedUtility (mech (Function.update bids i (sincereBids W i))) W i i := Iff.rfl

theorem IsDominantStrategyProofOn.isStrategyProofOn {n m : ℕ}
    {mech : BidProfile n m → PMF (BundleAllocation n m)} {W : AdditiveValuation n m ℝ}
    (h : IsDominantStrategyProofOn mech W) : IsStrategyProofOn mech W := by
  intro i b_i
  have := h (sincereBids W) i b_i
  simpa [Function.update_eq_self] using this

/-- Ex-ante weighted envy-freeness (`main.tex`, Section 6): for all agents `i, j`,
`E[u_i(A_j)] / w_j ≤ E[u_i(A_i)] / w_i`. -/
def IsExAnteWeightedEnvyFree {n m : ℕ} (w : Entitlements n)
    (μ : PMF (BundleAllocation n m)) (W : AdditiveValuation n m ℝ) : Prop :=
  ∀ i j : Fin n,
    expectedUtility μ W i j / w.weight j ≤ expectedUtility μ W i i / w.weight i

theorem isExAnteWeightedEnvyFree_iff {n m : ℕ} (w : Entitlements n)
    (μ : PMF (BundleAllocation n m)) (W : AdditiveValuation n m ℝ) :
    IsExAnteWeightedEnvyFree w μ W ↔
      ∀ i j : Fin n,
        expectedUtility μ W i j / w.weight j ≤ expectedUtility μ W i i / w.weight i := Iff.rfl

/-- Ex-ante unweighted envy-freeness (`main.tex`, Section 3.2.2): `E[u_i(A_j)] ≤ E[u_i(A_i)]`. -/
def IsExAnteEnvyFree {n m : ℕ} (μ : PMF (BundleAllocation n m))
    (W : AdditiveValuation n m ℝ) : Prop :=
  ∀ i j : Fin n, expectedUtility μ W i j ≤ expectedUtility μ W i i

theorem isExAnteEnvyFree_iff {n m : ℕ} (μ : PMF (BundleAllocation n m))
    (W : AdditiveValuation n m ℝ) :
    IsExAnteEnvyFree μ W ↔
      ∀ i j : Fin n, expectedUtility μ W i j ≤ expectedUtility μ W i i := Iff.rfl

theorem isExAnteWeightedEnvyFree_equal_iff {n m : ℕ} (μ : PMF (BundleAllocation n m))
    (W : AdditiveValuation n m ℝ) :
    IsExAnteWeightedEnvyFree (Entitlements.equal n) μ W ↔ IsExAnteEnvyFree μ W := by
  simp [IsExAnteWeightedEnvyFree, IsExAnteEnvyFree]

/-- Ex-ante bounded weighted envy with additive bound `B`:
`E[u_i(A_j)] / w_j ≤ E[u_i(A_i)] / w_i + B`. -/
def IsExAnteBoundedWeightedEnvyFree {n m : ℕ} (w : Entitlements n)
    (μ : PMF (BundleAllocation n m)) (W : AdditiveValuation n m ℝ) (B : ℝ) : Prop :=
  ∀ i j : Fin n,
    expectedUtility μ W i j / w.weight j ≤ expectedUtility μ W i i / w.weight i + B

theorem isExAnteBoundedWeightedEnvyFree_iff {n m : ℕ} (w : Entitlements n)
    (μ : PMF (BundleAllocation n m)) (W : AdditiveValuation n m ℝ) (B : ℝ) :
    IsExAnteBoundedWeightedEnvyFree w μ W B ↔
      ∀ i j : Fin n,
        expectedUtility μ W i j / w.weight j ≤ expectedUtility μ W i i / w.weight i + B := Iff.rfl

/-- Weighted envy-freeness up to one item (`WEF1`, Chakraborty et al. 2021, cited in
`main.tex`, Section 1): for all `i, j`, either `i` does not weight-envy `j` or removing some
item `g ∈ A_j` eliminates the weighted envy. -/
def IsWEF1 {n m : ℕ} (w : Entitlements n) (W : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n,
    W.bundleVal i (A.bundle j) / w.weight j ≤ W.bundleVal i (A.bundle i) / w.weight i ∨
    ∃ g ∈ A.bundle j,
      W.bundleVal i (A.bundle j \ {g}) / w.weight j ≤ W.bundleVal i (A.bundle i) / w.weight i

theorem isWEF1_iff {n m : ℕ} (w : Entitlements n) (W : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) :
    IsWEF1 w W A ↔
      ∀ i j : Fin n,
        W.bundleVal i (A.bundle j) / w.weight j ≤ W.bundleVal i (A.bundle i) / w.weight i ∨
        ∃ g ∈ A.bundle j,
          W.bundleVal i (A.bundle j \ {g}) / w.weight j ≤ W.bundleVal i (A.bundle i) / w.weight i :=
  Iff.rfl

theorem isWEF1_equal_iff_isEF1 {n m : ℕ} (W : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) :
    IsWEF1 (Entitlements.equal n) W A ↔ W.toMonotoneValuation.IsEF1 A := by
  simp [IsWEF1, MonotoneValuation.IsEF1]

/-- Ex-post `WEF1`: every allocation in the support of `μ` satisfies `IsWEF1`. -/
def IsExPostWEF1 {n m : ℕ} (w : Entitlements n) (μ : PMF (BundleAllocation n m))
    (W : AdditiveValuation n m ℝ) : Prop :=
  ∀ A ∈ μ.support, IsWEF1 w W A

theorem isExPostWEF1_iff {n m : ℕ} (w : Entitlements n) (μ : PMF (BundleAllocation n m))
    (W : AdditiveValuation n m ℝ) :
    IsExPostWEF1 w μ W ↔ ∀ A ∈ μ.support, IsWEF1 w W A := Iff.rfl

/-- Additive-bounded weighted envy of a deterministic allocation `A` with bound `B`:
`u_i(A_j) / w_j ≤ u_i(A_i) / w_i + B`. -/
def IsBoundedWeightedEnvyFree {n m : ℕ} (w : Entitlements n) (W : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) (B : ℝ) : Prop :=
  ∀ i j : Fin n,
    W.bundleVal i (A.bundle j) / w.weight j ≤ W.bundleVal i (A.bundle i) / w.weight i + B

theorem isBoundedWeightedEnvyFree_iff {n m : ℕ} (w : Entitlements n) (W : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) (B : ℝ) :
    IsBoundedWeightedEnvyFree w W A B ↔
      ∀ i j : Fin n,
        W.bundleVal i (A.bundle j) / w.weight j ≤ W.bundleVal i (A.bundle i) / w.weight i + B :=
  Iff.rfl

/-- Ex-post bounded weighted envy with bound `B`: every allocation in the support of `μ` has
weighted envy at most `B`. -/
def IsExPostBoundedWeightedEnvyFree {n m : ℕ} (w : Entitlements n)
    (μ : PMF (BundleAllocation n m)) (W : AdditiveValuation n m ℝ) (B : ℝ) : Prop :=
  ∀ A ∈ μ.support, IsBoundedWeightedEnvyFree w W A B

theorem isExPostBoundedWeightedEnvyFree_iff {n m : ℕ} (w : Entitlements n)
    (μ : PMF (BundleAllocation n m)) (W : AdditiveValuation n m ℝ) (B : ℝ) :
    IsExPostBoundedWeightedEnvyFree w μ W B ↔
      ∀ A ∈ μ.support, IsBoundedWeightedEnvyFree w W A B := Iff.rfl

theorem isExPostBoundedWeightedEnvyFree_equal_iff {n m : ℕ} (μ : PMF (BundleAllocation n m))
    (W : AdditiveValuation n m ℝ) (B : ℝ) :
    IsExPostBoundedWeightedEnvyFree (Entitlements.equal n) μ W B ↔
      ∀ A ∈ μ.support, ∀ i j : Fin n,
        W.bundleVal i (A.bundle j) ≤ W.bundleVal i (A.bundle i) + B := by
  simp [IsExPostBoundedWeightedEnvyFree, IsBoundedWeightedEnvyFree]

end Papers.arxiv_2304_08864

