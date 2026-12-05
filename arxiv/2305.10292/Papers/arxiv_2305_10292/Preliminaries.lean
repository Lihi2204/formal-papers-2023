module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Canh V. Pham, Tan D. Tran, Dung T. K. Ha,
   My T. Thai, "Linear Query Approximation Algorithms for Non-monotone Submodular Maximization
   under Knapsack Constraint", arXiv:2305.10292, https://arxiv.org/abs/2305.10292. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Algorithms.Lean.Query.Submodular.ValueQuery
public import CslibFrontier.Algorithms.Lean.Query.SumQuery
public import Cslib.Algorithms.Lean.Query.Bounds
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Non-Monotone Submodular Maximization under Knapsack Constraint

This module formalizes Section 3 (`sec:preli`) of Pham, Tran, Ha, and Thai,
*Linear Query Approximation Algorithms for Non-monotone Submodular Maximization under Knapsack
Constraint* (`arXiv:2305.10292`), together with shared probability, submodular, and value-oracle
query infrastructure used across the formalization.

## Main definitions

* `Papers.arxiv_2305_10292.coinPMF`: Bernoulli `PMF Bool` with parameter `p ∈ [0, 1]`.
* `Papers.arxiv_2305_10292.CoinQuery`, `Papers.arxiv_2305_10292.RandValProg`:
  randomized value-oracle query programs built as `FreeM (SumQuery (ValueQuery α ℝ) CoinQuery)`
  with Bernoulli coin flips of arbitrary probability `p ∈ [0, 1]`.
* `Papers.arxiv_2305_10292.evalRandProg`, `Papers.arxiv_2305_10292.maxValueQueries`:
  PMF semantics and worst-case value-oracle query counter for randomized query programs.
* `Papers.arxiv_2305_10292.pmfExpect`: real-valued expectation `∑' b, (μ b).toReal * g b`
  under a `PMF`.
* `Papers.arxiv_2305_10292.feasibleSubsets`, `Papers.arxiv_2305_10292.optValue`:
  feasible knapsack subsets and optimal objective value `opt` for an SMK instance.
* `Papers.arxiv_2305_10292.prefixFinset`, `Papers.arxiv_2305_10292.suffixFinset`:
  prefix and suffix subsets of an ordered selection list.

## Main results

* `Papers.arxiv_2305_10292.le_union_add_union_of_disjoint`: Equation (2) (`ine:sub`),
  `f T ≤ f (T ∪ X) + f (T ∪ Y)` for nonnegative submodular `f` and disjoint `X, Y`.
* `Papers.arxiv_2305_10292.buchbinder_lemma_2_2`: Lemma 1 (`lem:sub2`; Buchbinder et al. 2014,
  Lemma 2.2), `(1 - p) * f ∅ ≤ E[f (A(p))]` when every element of `A` appears with probability
  at most `p`.
* `Papers.arxiv_2305_10292.buchbinder_lemma_2_2_union`: shifted form
  `(1 - p) * f T ≤ E[f (T ∪ A(p))]`.
-/

public section

open Cslib (FreeM)
open Cslib.Algorithms.Lean.Submodular
open Cslib.Query
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2305_10292

/-! ## Bernoulli `PMF` and randomized value-oracle query programs -/

/-- Bernoulli distribution on `Bool` returning `true` with probability `p ≤ 1` and `false` with
probability `1 - p`. -/
noncomputable def coinPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  ⟨fun b => if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞), by
    have hsum : ∑ b : Bool, (if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      norm_cast
      exact add_tsub_cancel_of_le hp
    exact hsum ▸ hasSum_fintype _⟩

@[simp] theorem coinPMF_true (p : ℝ≥0) (hp : p ≤ 1) :
    coinPMF p hp true = (p : ℝ≥0∞) := by
  change (if true then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) = (p : ℝ≥0∞)
  rfl

@[simp] theorem coinPMF_false (p : ℝ≥0) (hp : p ≤ 1) :
    coinPMF p hp false = ((1 - p : ℝ≥0) : ℝ≥0∞) := by
  change (if false then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) = ((1 - p : ℝ≥0) : ℝ≥0∞)
  rfl

/-- Query signature for independent Bernoulli coin flips with probability `p ∈ [0, 1]`. -/
inductive CoinQuery : Type → Type where
  /-- Draw a Bernoulli coin returning `true` with probability `p`. -/
  | bernoulli (p : ℝ≥0) (hp : p ≤ 1) : CoinQuery Bool

/-- A randomized algorithm accessing a real-valued set function via `ValueQuery α ℝ` and
independent Bernoulli coin flips via `CoinQuery`. -/
abbrev RandValProg (α : Type) (γ : Type) :=
  FreeM (SumQuery (ValueQuery α ℝ) CoinQuery) γ

/-- Query the value oracle on subset `S` inside a randomized value-oracle program. -/
abbrev askVal {α : Type} (S : Finset α) : RandValProg α ℝ :=
  SumQuery.liftInl (.value S)

/-- Flip an independent Bernoulli coin with probability `p ≤ 1` inside a randomized program. -/
abbrev flipCoin {α : Type} (p : ℝ≥0) (hp : p ≤ 1) : RandValProg α Bool :=
  SumQuery.liftInr (.bernoulli p hp)

/-- Interpret a randomized value-oracle program against a set function `f : Finset α → ℝ`,
producing the exact output `PMF`. -/
noncomputable def evalRandProg {α γ : Type} (f : Finset α → ℝ) : RandValProg α γ → PMF γ
  | .pure a => PMF.pure a
  | .liftBind (.inl (.value S)) cont => evalRandProg f (cont (f S))
  | .liftBind (.inr (.bernoulli p hp)) cont =>
      (coinPMF p hp).bind fun b => evalRandProg f (cont b)

/-- Worst-case number of `ValueQuery` calls made by a randomized program across all coin-flip
outcomes against a fixed value oracle `oracle`. -/
def maxValueQueries {α γ : Type} (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) :
    RandValProg α γ → ℕ
  | .pure _ => 0
  | .liftBind (.inl (.value S)) cont => 1 + maxValueQueries oracle (cont (oracle (.value S)))
  | .liftBind (.inr (.bernoulli _ _)) cont =>
      max (maxValueQueries oracle (cont true)) (maxValueQueries oracle (cont false))

@[simp] theorem evalRandProg_pure {α γ : Type} (f : Finset α → ℝ) (a : γ) :
    evalRandProg f (pure a : RandValProg α γ) = PMF.pure a := by
  rfl

@[simp] theorem evalRandProg_bind {α γ δ : Type} (f : Finset α → ℝ)
    (p : RandValProg α γ) (k : γ → RandValProg α δ) :
    evalRandProg f (p >>= k) = (evalRandProg f p).bind fun a => evalRandProg f (k a) := by
  induction p with
  | pure a =>
    change evalRandProg f (k a) = (PMF.pure a).bind fun x => evalRandProg f (k x)
    simp
  | liftBind op cont ih =>
    cases op with
    | inl q =>
      cases q with
      | value S =>
        change evalRandProg f (cont (f S) >>= k) =
          (evalRandProg f (cont (f S))).bind fun x => evalRandProg f (k x)
        exact ih (f S)
    | inr q =>
      cases q with
      | bernoulli q hq =>
        change (coinPMF q hq).bind (fun b => evalRandProg f (cont b >>= k)) =
          ((coinPMF q hq).bind fun b => evalRandProg f (cont b)).bind
            fun x => evalRandProg f (k x)
        rw [PMF.bind_bind]
        congr 1
        funext b
        exact ih b

@[simp] theorem evalRandProg_askVal {α : Type} (f : Finset α → ℝ) (S : Finset α) :
    evalRandProg f (askVal S) = PMF.pure (f S) := by
  rfl

@[simp] theorem evalRandProg_flipCoin {α : Type} (f : Finset α → ℝ) (p : ℝ≥0) (hp : p ≤ 1) :
    evalRandProg f (flipCoin p hp : RandValProg α Bool) = coinPMF p hp := by
  change (coinPMF p hp).bind PMF.pure = coinPMF p hp
  exact PMF.bind_pure _

/-- Every randomized value-oracle program produces a finitely supported `PMF`. -/
theorem evalRandProg_support_finite {α γ : Type} (f : Finset α → ℝ) (p : RandValProg α γ) :
    (evalRandProg f p).support.Finite := by
  induction p with
  | pure a =>
    simp [evalRandProg]
  | liftBind op cont ih =>
    cases op with
    | inl q =>
      cases q with
      | value S => exact ih (f S)
    | inr q =>
      cases q with
      | bernoulli r hr =>
        change ((coinPMF r hr).bind fun b => evalRandProg f (cont b)).support.Finite
        rw [PMF.support_bind]
        exact (Set.toFinite _).biUnion fun b _ => ih b

@[simp] theorem maxValueQueries_pure {α γ : Type}
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (a : γ) :
    maxValueQueries oracle (pure a : RandValProg α γ) = 0 := by
  rfl

@[simp] theorem maxValueQueries_askVal {α : Type}
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (S : Finset α) :
    maxValueQueries oracle (askVal S) = 1 := by
  rfl

@[simp] theorem maxValueQueries_flipCoin {α : Type}
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (p : ℝ≥0) (hp : p ≤ 1) :
    maxValueQueries oracle (flipCoin p hp : RandValProg α Bool) = 0 := by
  rfl

/-- Worst-case value queries along a sequential composition are bounded by the sum of the first
stage's worst-case queries and a uniform bound on the continuation. -/
theorem maxValueQueries_bind_le {α γ δ : Type}
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (p : RandValProg α γ) (k : γ → RandValProg α δ) (M : ℕ)
    (hk : ∀ a, maxValueQueries oracle (k a) ≤ M) :
    maxValueQueries oracle (p >>= k) ≤ maxValueQueries oracle p + M := by
  induction p with
  | pure a =>
    simpa [maxValueQueries] using hk a
  | liftBind op cont ih =>
    cases op with
    | inl q =>
      cases q with
      | value S =>
        change 1 + maxValueQueries oracle (cont (oracle (.value S)) >>= k) ≤
          1 + maxValueQueries oracle (cont (oracle (.value S))) + M
        have h := ih (oracle (.value S))
        omega
    | inr q =>
      cases q with
      | bernoulli _ _ =>
        change max (maxValueQueries oracle (cont true >>= k))
            (maxValueQueries oracle (cont false >>= k)) ≤
          max (maxValueQueries oracle (cont true)) (maxValueQueries oracle (cont false)) + M
        have ht := ih true
        have hf := ih false
        omega

/-- `maxValueQueries` upper-bounds `SumQuery.countInl` against every coin oracle `o₂`. -/
theorem countInl_le_maxValueQueries {α γ : Type}
    (o₁ : {ι : Type} → ValueQuery α ℝ ι → ι)
    (o₂ : {ι : Type} → CoinQuery ι → ι)
    (p : RandValProg α γ) :
    SumQuery.countInl (SumQuery.combine o₁ o₂) p ≤ maxValueQueries o₁ p := by
  induction p with
  | pure a => simp [maxValueQueries]
  | liftBind op cont ih =>
    cases op with
    | inl q =>
      cases q with
      | value S =>
        have h := ih (o₁ (.value S))
        change 1 + SumQuery.countInl (SumQuery.combine o₁ o₂) (cont (o₁ (.value S))) ≤
          1 + maxValueQueries o₁ (cont (o₁ (.value S)))
        omega
    | inr q =>
      cases q with
      | bernoulli r hr =>
        have h := ih (o₂ (.bernoulli r hr))
        change 0 + SumQuery.countInl (SumQuery.combine o₁ o₂) (cont (o₂ (.bernoulli r hr))) ≤
          max (maxValueQueries o₁ (cont true)) (maxValueQueries o₁ (cont false))
        cases hb : o₂ (.bernoulli r hr)
        · rw [hb] at h; omega
        · rw [hb] at h; omega

/-! ## Real-valued expectation under a PMF -/

/-- Real-valued expectation `∑' b, (μ b).toReal * g b` of `g : β → ℝ` under `μ : PMF β`. -/
noncomputable def pmfExpect {β : Type*} (μ : PMF β) (g : β → ℝ) : ℝ :=
  ∑' b, (μ b).toReal * g b

private theorem pmf_toReal_eq_zero_of_notMem_support {β : Type*} (μ : PMF β) {b : β}
    (hb : b ∉ μ.support) : (μ b).toReal = 0 := by
  rw [PMF.mem_support_iff, not_not] at hb
  simp [hb]

/-- On a `Finset` containing `μ.support`, `pmfExpect` reduces to a finite sum. -/
theorem pmfExpect_eq_finset_sum {β : Type*} (μ : PMF β) (g : β → ℝ)
    {s : Finset β} (hs : ∀ b ∈ μ.support, b ∈ s) :
    pmfExpect μ g = ∑ b ∈ s, (μ b).toReal * g b := by
  unfold pmfExpect
  refine tsum_eq_sum fun b hb => ?_
  have hnot : b ∉ μ.support := fun hmem => hb (hs b hmem)
  rw [pmf_toReal_eq_zero_of_notMem_support μ hnot, zero_mul]

/-- Any finitely supported `PMF` has `pmfExpect` equal to the finite sum over its support. -/
theorem pmfExpect_eq_sum_support {β : Type*} (μ : PMF β) (g : β → ℝ)
    (hfin : μ.support.Finite) :
    pmfExpect μ g = ∑ b ∈ hfin.toFinset, (μ b).toReal * g b :=
  pmfExpect_eq_finset_sum μ g fun _ hb => hfin.mem_toFinset.mpr hb

/-- Sum of `(μ b).toReal` over any `Finset` containing `μ.support` equals `1`. -/
theorem sum_toReal_of_support_subset {β : Type*} (μ : PMF β)
    {s : Finset β} (hs : ∀ b ∈ μ.support, b ∈ s) :
    ∑ b ∈ s, (μ b).toReal = 1 := by
  have h := Cslib.Probability.PMF.tsum_toReal μ
  rw [tsum_eq_sum (s := s)] at h
  · exact h
  · intro b hb
    exact pmf_toReal_eq_zero_of_notMem_support μ fun hmem => hb (hs b hmem)

/-- Expectation under a point mass `PMF.pure a`. -/
@[simp] theorem pmfExpect_pure {β : Type*} (a : β) (g : β → ℝ) :
    pmfExpect (PMF.pure a) g = g a := by
  classical
  rw [pmfExpect_eq_finset_sum (s := {a})]
  · simp
  · intro b hb
    simpa [PMF.support_pure] using hb

/-- Expectation of a constant function under any finitely supported `PMF`. -/
theorem pmfExpect_const {β : Type*} (μ : PMF β) (hfin : μ.support.Finite) (c : ℝ) :
    pmfExpect μ (fun _ => c) = c := by
  rw [pmfExpect_eq_sum_support μ _ hfin, ← Finset.sum_mul,
    sum_toReal_of_support_subset μ (fun _ hb => hfin.mem_toFinset.mpr hb), one_mul]

/-- Expectation under `coinPMF p hp`. -/
theorem pmfExpect_coinPMF (p : ℝ≥0) (hp : p ≤ 1) (g : Bool → ℝ) :
    pmfExpect (coinPMF p hp) g = (p : ℝ) * g true + (1 - (p : ℝ)) * g false := by
  rw [pmfExpect_eq_finset_sum (s := Finset.univ) _ _ (fun _ _ => Finset.mem_univ _),
    Fintype.sum_bool, coinPMF_true, coinPMF_false]
  have h1 : (((1 - p : ℝ≥0) : ℝ≥0∞)).toReal = 1 - (p : ℝ) := by
    rw [ENNReal.coe_toReal, NNReal.coe_sub hp, NNReal.coe_one]
  rw [ENNReal.coe_toReal, h1]

/-- Additivity of `pmfExpect` for finitely supported `PMF`s. -/
theorem pmfExpect_add {β : Type*} (μ : PMF β) (hfin : μ.support.Finite) (g h : β → ℝ) :
    pmfExpect μ (fun x => g x + h x) = pmfExpect μ g + pmfExpect μ h := by
  rw [pmfExpect_eq_sum_support μ _ hfin, pmfExpect_eq_sum_support μ g hfin,
    pmfExpect_eq_sum_support μ h hfin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Subtraction linearity of `pmfExpect` for finitely supported `PMF`s. -/
theorem pmfExpect_sub {β : Type*} (μ : PMF β) (hfin : μ.support.Finite) (g h : β → ℝ) :
    pmfExpect μ (fun x => g x - h x) = pmfExpect μ g - pmfExpect μ h := by
  rw [pmfExpect_eq_sum_support μ _ hfin, pmfExpect_eq_sum_support μ g hfin,
    pmfExpect_eq_sum_support μ h hfin, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Left scalar multiplication of `pmfExpect` for finitely supported `PMF`s. -/
theorem pmfExpect_mul_left {β : Type*} (μ : PMF β) (hfin : μ.support.Finite) (c : ℝ)
    (g : β → ℝ) :
    pmfExpect μ (fun x => c * g x) = c * pmfExpect μ g := by
  rw [pmfExpect_eq_sum_support μ _ hfin, pmfExpect_eq_sum_support μ g hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Linearity of `pmfExpect` across finite sums. -/
theorem pmfExpect_finset_sum {ι β : Type*} (μ : PMF β) (hfin : μ.support.Finite)
    (s : Finset ι) (g : ι → β → ℝ) :
    pmfExpect μ (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, pmfExpect μ (g i) := by
  rw [pmfExpect_eq_sum_support μ _ hfin]
  simp_rw [pmfExpect_eq_sum_support μ _ hfin, Finset.mul_sum]
  exact Finset.sum_comm

/-- Monotonicity of `pmfExpect` on the support of a finitely supported `PMF`. -/
theorem pmfExpect_mono_on_support {β : Type*} (μ : PMF β) (hfin : μ.support.Finite)
    {g h : β → ℝ} (hle : ∀ b ∈ μ.support, g b ≤ h b) :
    pmfExpect μ g ≤ pmfExpect μ h := by
  rw [pmfExpect_eq_sum_support μ g hfin, pmfExpect_eq_sum_support μ h hfin]
  refine Finset.sum_le_sum fun b hb => ?_
  exact mul_le_mul_of_nonneg_left (hle b (hfin.mem_toFinset.mp hb)) ENNReal.toReal_nonneg

/-- Congruence of `pmfExpect` on the support of a finitely supported `PMF`. -/
theorem pmfExpect_congr_on_support {β : Type*} (μ : PMF β) (hfin : μ.support.Finite)
    {g h : β → ℝ} (heq : ∀ b ∈ μ.support, g b = h b) :
    pmfExpect μ g = pmfExpect μ h := by
  rw [pmfExpect_eq_sum_support μ g hfin, pmfExpect_eq_sum_support μ h hfin]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [heq b (hfin.mem_toFinset.mp hb)]

/-- Nonnegativity of `pmfExpect` when `g` is nonnegative on `μ.support`. -/
theorem pmfExpect_nonneg {β : Type*} (μ : PMF β) (hfin : μ.support.Finite)
    {g : β → ℝ} (hg : ∀ b ∈ μ.support, 0 ≤ g b) :
    0 ≤ pmfExpect μ g := by
  rw [pmfExpect_eq_sum_support μ g hfin]
  exact Finset.sum_nonneg fun b hb =>
    mul_nonneg ENNReal.toReal_nonneg (hg b (hfin.mem_toFinset.mp hb))

/-- Iterated expectation (tower law) for `PMF.bind` when both stages have finite support. -/
theorem pmfExpect_bind {β γ : Type*} (μ : PMF β) (k : β → PMF γ)
    (hμ : μ.support.Finite) (hk : ∀ b ∈ μ.support, (k b).support.Finite) (g : γ → ℝ) :
    pmfExpect (μ.bind k) g = pmfExpect μ (fun b => pmfExpect (k b) g) := by
  classical
  have hbind_fin : (μ.bind k).support.Finite := by
    rw [PMF.support_bind]
    exact hμ.biUnion hk
  let sA : Finset β := hμ.toFinset
  let sB : Finset γ := hbind_fin.toFinset
  rw [pmfExpect_eq_finset_sum (μ.bind k) g (fun c hc => hbind_fin.mem_toFinset.mpr hc),
    pmfExpect_eq_finset_sum μ _ (fun b hb => hμ.mem_toFinset.mpr hb)]
  have hpoint : ∀ c ∈ sB,
      ((μ.bind k) c).toReal * g c = ∑ b ∈ sA, (μ b).toReal * ((k b c).toReal * g c) := by
    intro c _
    rw [Cslib.Probability.PMF.bind_apply_toReal_tsum]
    rw [tsum_eq_sum (s := sA)]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    · intro b hb
      have hnot : b ∉ μ.support := fun hmem => hb (hμ.mem_toFinset.mpr hmem)
      rw [pmf_toReal_eq_zero_of_notMem_support μ hnot, zero_mul]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← Finset.mul_sum]
  congr 1
  symm
  refine pmfExpect_eq_finset_sum (k b) g fun c hc => ?_
  refine hbind_fin.mem_toFinset.mpr ?_
  rw [PMF.mem_support_bind_iff]
  exact ⟨b, hμ.mem_toFinset.mp hb, hc⟩

/-- Expectation pushforward under `PMF.map` for a finitely supported `PMF`. -/
theorem pmfExpect_map {β γ : Type*} (μ : PMF β) (hμ : μ.support.Finite)
    (h : β → γ) (g : γ → ℝ) :
    pmfExpect (PMF.map h μ) g = pmfExpect μ (fun b => g (h b)) := by
  rw [← PMF.bind_pure_comp, pmfExpect_bind μ _ hμ (fun b _ => by simp [Function.comp_apply])]
  refine pmfExpect_congr_on_support μ hμ fun b _ => ?_
  simp [Function.comp_apply]

/-! ## Submodular inequalities and prefix/suffix list helpers -/

/-- Equation (2) (`ine:sub`, `main.tex:234-238`): for any nonnegative submodular `f`, any set `T`,
and any two disjoint sets `X, Y`, `f T ≤ f (T ∪ X) + f (T ∪ Y)`. -/
theorem le_union_add_union_of_disjoint {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf_sub : IsSubmodular f) (hf_nonneg : ∀ S, 0 ≤ f S)
    (T X Y : Finset α) (hXY : Disjoint X Y) :
    f T ≤ f (T ∪ X) + f (T ∪ Y) := by
  have hsub := hf_sub (T ∪ X) (T ∪ Y)
  have hinter : (T ∪ X) ∩ (T ∪ Y) = T := by
    rw [← Finset.union_inter_distrib_left, Finset.disjoint_iff_inter_eq_empty.mp hXY,
      Finset.union_empty]
  rw [hinter] at hsub
  have h0 : 0 ≤ f ((T ∪ X) ∪ (T ∪ Y)) := hf_nonneg _
  linarith

/-- Nonnegative submodular functions are subadditive: `f (A ∪ B) ≤ f A + f B`. -/
theorem union_le_add_of_map_empty {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf_sub : IsSubmodular f) (hf_nonneg : ∀ S, 0 ≤ f S)
    (A B : Finset α) :
    f (A ∪ B) ≤ f A + f B := by
  have h := hf_sub A B
  have h0 := hf_nonneg (A ∩ B)
  linarith

/-- For a normalized submodular function (`f ∅ = 0`) and disjoint sets `A, B`,
`f (A ∪ B) - f A ≤ f B`. -/
theorem sub_le_of_disjoint_of_map_empty {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf_sub : IsSubmodular f) (hf_empty : f ∅ = 0)
    {A B : Finset α} (hAB : Disjoint A B) :
    f (A ∪ B) - f A ≤ f B := by
  have h := hf_sub A B
  rw [Finset.disjoint_iff_inter_eq_empty.mp hAB, hf_empty, add_zero] at h
  linarith

/-- Shifted function `S ↦ f (T ∪ S)` preserves submodularity. -/
theorem isSubmodular_union_left {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf_sub : IsSubmodular f) (T : Finset α) :
    IsSubmodular (fun S => f (T ∪ S)) := by
  intro A B
  dsimp only
  have hu : T ∪ (A ∪ B) = (T ∪ A) ∪ (T ∪ B) := by
    ext x; simp [or_left_comm]
  have hi : T ∪ (A ∩ B) = (T ∪ A) ∩ (T ∪ B) := by
    ext x; simp [or_and_left]
  rw [hu, hi]
  exact hf_sub (T ∪ A) (T ∪ B)

/-- Prefix `Finset` consisting of the first `i` elements of a list `l`. -/
@[expose] def prefixFinset {α : Type*} [DecidableEq α] (l : List α) (i : ℕ) : Finset α :=
  (l.take i).toFinset

/-- Suffix `Finset` consisting of the last `j` elements of a list `l`. -/
@[expose] def suffixFinset {α : Type*} [DecidableEq α] (l : List α) (j : ℕ) : Finset α :=
  (l.drop (l.length - j)).toFinset

@[simp] theorem prefixFinset_zero {α : Type*} [DecidableEq α] (l : List α) :
    prefixFinset l 0 = ∅ := by
  simp [prefixFinset]

@[simp] theorem prefixFinset_length {α : Type*} [DecidableEq α] (l : List α) :
    prefixFinset l l.length = l.toFinset := by
  simp [prefixFinset]

@[simp] theorem suffixFinset_zero {α : Type*} [DecidableEq α] (l : List α) :
    suffixFinset l 0 = ∅ := by
  simp [suffixFinset]

@[simp] theorem suffixFinset_length {α : Type*} [DecidableEq α] (l : List α) :
    suffixFinset l l.length = l.toFinset := by
  simp [suffixFinset]

theorem suffixFinset_succ {α : Type*} [DecidableEq α] {l : List α} {j : ℕ} (hj : j < l.length) :
    suffixFinset l (j + 1) = insert (l[l.length - (j + 1)]'(by omega)) (suffixFinset l j) := by
  have hdrop : l.drop (l.length - (j + 1)) =
      l[l.length - (j + 1)]'(by omega) :: l.drop (l.length - j) := by
    have h1 : l.length - j = (l.length - (j + 1)) + 1 := by omega
    rw [h1]
    exact List.drop_eq_getElem_cons (by omega)
  simp [suffixFinset, hdrop]

theorem prefixFinset_append_of_le {α : Type*} [DecidableEq α] (l₁ l₂ : List α) {t : ℕ}
    (ht : t ≤ l₁.length) : prefixFinset (l₁ ++ l₂) t = prefixFinset l₁ t := by
  simp [prefixFinset, List.take_append_of_le_length ht]

@[simp] theorem prefixFinset_append_length {α : Type*} [DecidableEq α] (l₁ l₂ : List α) :
    prefixFinset (l₁ ++ l₂) l₁.length = l₁.toFinset := by
  rw [prefixFinset_append_of_le l₁ l₂ le_rfl, prefixFinset_length]

theorem getElem_mem_prefixFinset {α : Type*} [DecidableEq α] {l : List α} {k i : ℕ}
    (hki : k < i) (hkl : k < l.length) : l[k]'hkl ∈ prefixFinset l i := by
  rw [prefixFinset, List.mem_toFinset]
  have hlt : k < (l.take i).length := by rw [List.length_take]; omega
  have hget : (l.take i)[k]'hlt = l[k]'hkl := List.getElem_take
  rw [← hget]
  exact List.getElem_mem hlt

private theorem list_sum_toFinset_eq_range {α : Type*} [DecidableEq α]
    (g : α → ℝ) {l : List α} (hl : l.Nodup) :
    ∑ x ∈ l.toFinset, g x =
      ∑ k ∈ Finset.range l.length, if hk : k < l.length then g (l[k]'hk) else 0 := by
  rw [List.sum_toFinset g hl]
  clear hl
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih, Finset.sum_range_succ']
    simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have htr : t < rest.length := Finset.mem_range.mp ht
    have hts : t + 1 < rest.length + 1 := by omega
    simp only [htr, hts, ↓reduceDIte, List.getElem_cons_succ]

theorem modularSum_prefixFinset {α : Type*} [DecidableEq α]
    (c : α → ℝ) {l : List α} (hl : l.Nodup) {m : ℕ} (hm : m ≤ l.length) :
    modularSum c (prefixFinset l m) =
      ∑ t ∈ Finset.range m, if ht : t < m then c (l[t]'(by omega)) else 0 := by
  have hnodup_take : (l.take m).Nodup := hl.sublist (List.take_sublist m l)
  have hlen : (l.take m).length = m := List.length_take_of_le hm
  rw [modularSum, prefixFinset, list_sum_toFinset_eq_range c hnodup_take]
  refine Finset.sum_congr (by rw [hlen]) fun t ht => ?_
  have htm : t < m := Finset.mem_range.mp (hlen ▸ ht)
  have htlen : t < (l.take m).length := by omega
  simp only [htm, htlen, ↓reduceDIte, List.getElem_take]

theorem modularSum_suffixFinset {α : Type*} [DecidableEq α]
    (c : α → ℝ) {l : List α} (hl : l.Nodup) (j : ℕ) :
    modularSum c (suffixFinset l j) =
      ∑ i ∈ Finset.range (l.drop (l.length - j)).length,
        if hi : i < (l.drop (l.length - j)).length then
          c ((l.drop (l.length - j))[i]'hi)
        else 0 := by
  rw [modularSum, suffixFinset]
  exact list_sum_toFinset_eq_range c hl.drop

theorem prefixFinset_subset_of_le {α : Type*} [DecidableEq α] (l : List α) {i j : ℕ}
    (hij : i ≤ j) : prefixFinset l i ⊆ prefixFinset l j := by
  intro x hx
  simp only [prefixFinset, List.mem_toFinset] at hx ⊢
  exact List.take_subset_take_left l hij hx

theorem prefixFinset_subset_toFinset {α : Type*} [DecidableEq α] (l : List α) (i : ℕ) :
    prefixFinset l i ⊆ l.toFinset := by
  intro x hx
  simp only [prefixFinset, List.mem_toFinset] at hx ⊢
  exact List.mem_of_mem_take hx

theorem suffixFinset_subset_toFinset {α : Type*} [DecidableEq α] (l : List α) (j : ℕ) :
    suffixFinset l j ⊆ l.toFinset := by
  intro x hx
  simp only [suffixFinset, List.mem_toFinset] at hx ⊢
  exact List.mem_of_mem_drop hx

theorem prefixFinset_succ {α : Type*} [DecidableEq α] (l : List α) {i : ℕ} (hi : i < l.length) :
    prefixFinset l (i + 1) = insert l[i] (prefixFinset l i) := by
  ext x
  simp only [prefixFinset, List.mem_toFinset, Finset.mem_insert, List.take_add_one,
    List.getElem?_eq_getElem hi, Option.toList_some, List.mem_append, List.mem_singleton, or_comm]

theorem getElem_notMem_prefixFinset {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {i : ℕ} (hi : i < l.length) : l[i] ∉ prefixFinset l i := by
  intro hmem
  rw [prefixFinset, List.mem_toFinset] at hmem
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  rw [List.length_take] at hk
  have hki : k < i := lt_of_lt_of_le hk (Nat.min_le_left _ _)
  have hkl : k < l.length := lt_trans hki hi
  rw [List.getElem_take] at hget
  have heq := (List.Nodup.getElem_inj_iff hl).mp hget
  omega

/-- For a duplicate-free list `l`, `prefixFinset l (l.length - j)` and `suffixFinset l j` are
disjoint and their union is `l.toFinset`. -/
theorem disjoint_prefixFinset_suffixFinset {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (j : ℕ) :
    Disjoint (prefixFinset l (l.length - j)) (suffixFinset l j) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [prefixFinset, List.mem_toFinset] at hx1
  rw [suffixFinset, List.mem_toFinset] at hx2
  have hsplit : l = l.take (l.length - j) ++ l.drop (l.length - j) :=
    (List.take_append_drop _ _).symm
  rw [hsplit] at hl
  exact (List.nodup_append.mp hl).2.2 x hx1 x hx2 rfl

theorem prefixFinset_union_suffixFinset {α : Type*} [DecidableEq α] (l : List α) (j : ℕ) :
    prefixFinset l (l.length - j) ∪ suffixFinset l j = l.toFinset := by
  simp only [prefixFinset, suffixFinset, ← List.toFinset_append, List.take_append_drop]

/-- Telescoping sum of marginal gains along a list `l` from index `a` to index `b`
(`a ≤ b ≤ l.length`). -/
theorem sum_marginalGain_prefixFinset {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (l : List α) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ l.length) :
    (∑ k ∈ Finset.Ico a b,
        if hk : k < l.length then marginalGain f (prefixFinset l k) (l[k]'hk) else 0) =
      f (prefixFinset l b) - f (prefixFinset l a) := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    simp
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [Finset.sum_Ico_succ_top h, ih h (Nat.le_of_succ_le hb)]
      have hblt : b < l.length := Nat.lt_of_succ_le hb
      simp only [hblt, ↓reduceDIte, prefixFinset_succ l hblt, marginalGain]
      ring
    · have hab' : a = b + 1 := by omega
      subst hab'
      simp

/-! ## Knapsack feasibility and optimal value -/

/-- All subsets of `xs.toFinset` whose total cost under `c` is at most `B`. -/
noncomputable def feasibleSubsets {α : Type*} [DecidableEq α]
    (c : α → ℝ) (xs : List α) (B : ℝ) : Finset (Finset α) :=
  xs.toFinset.powerset.filter fun S => modularSum c S ≤ B

theorem mem_feasibleSubsets_iff {α : Type*} [DecidableEq α]
    {c : α → ℝ} {xs : List α} {B : ℝ} {S : Finset α} :
    S ∈ feasibleSubsets c xs B ↔ S ⊆ xs.toFinset ∧ modularSum c S ≤ B := by
  simp [feasibleSubsets]

theorem empty_mem_feasibleSubsets {α : Type*} [DecidableEq α]
    (c : α → ℝ) (xs : List α) {B : ℝ} (hB : 0 ≤ B) :
    ∅ ∈ feasibleSubsets c xs B := by
  simp [feasibleSubsets, hB]

/-- Optimal objective value `opt = max_{S ⊆ V, c(S) ≤ B} f(S)` for an SMK instance. -/
noncomputable def optValue {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (xs : List α) (B : ℝ) : ℝ :=
  @dite ℝ (feasibleSubsets c xs B).Nonempty (Classical.propDecidable _)
    (fun h => (feasibleSubsets c xs B).sup' h f)
    (fun _ => 0)

theorem le_optValue {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {xs : List α} {B : ℝ}
    {S : Finset α} (hS_sub : S ⊆ xs.toFinset) (hS_cost : modularSum c S ≤ B) :
    f S ≤ optValue f c xs B := by
  have hmem : S ∈ feasibleSubsets c xs B := mem_feasibleSubsets_iff.mpr ⟨hS_sub, hS_cost⟩
  have hne : (feasibleSubsets c xs B).Nonempty := ⟨S, hmem⟩
  simp only [optValue, hne, ↓reduceDIte]
  exact Finset.le_sup' f hmem

theorem exists_opt_subset {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (xs : List α) {B : ℝ} (hB : 0 ≤ B) :
    ∃ O ⊆ xs.toFinset, modularSum c O ≤ B ∧ f O = optValue f c xs B := by
  have hne : (feasibleSubsets c xs B).Nonempty := ⟨∅, empty_mem_feasibleSubsets c xs hB⟩
  obtain ⟨O, hO_mem, hO_max⟩ := Finset.exists_mem_eq_sup' hne f
  obtain ⟨hO_sub, hO_cost⟩ := mem_feasibleSubsets_iff.mp hO_mem
  refine ⟨O, hO_sub, hO_cost, ?_⟩
  simp only [optValue, hne, ↓reduceDIte, hO_max]

/-! ## Lemma 1 (Buchbinder et al. 2014, Lemma 2.2) -/

/-- Lovász-extension lower bound along any ordering `l` of a superset of `S`. -/
private theorem lovasz_lower_bound {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf_sub : IsSubmodular f)
    (l : List α) (hl : l.Nodup) :
    ∀ S : Finset α, S ⊆ l.toFinset →
      f ∅ + ∑ k ∈ Finset.range l.length,
          (if hk : k < l.length then
            (if l[k]'hk ∈ S then (1 : ℝ) else 0) * marginalGain f (prefixFinset l k) (l[k]'hk)
          else 0) ≤ f S := by
  induction l using List.reverseRecOn with
  | nil =>
    intro S hS
    have hSe : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    simp [hSe]
  | append_singleton xs a ih =>
    intro S hS
    have hnodup_xs : xs.Nodup := (List.nodup_append.mp hl).1
    have ha_notMem : a ∉ xs := by
      intro hmem
      exact (List.nodup_append.mp hl).2.2 a hmem a (by simp) rfl
    let S' : Finset α := S.erase a
    have hS'_sub : S' ⊆ xs.toFinset := by
      intro x hx
      have hne : x ≠ a := (Finset.mem_erase.mp hx).1
      have hxin : x ∈ (xs ++ [a]).toFinset := hS (Finset.mem_erase.mp hx).2
      simpa [hne] using hxin
    have hih := ih hnodup_xs S' hS'_sub
    have hrange : Finset.range (xs ++ [a]).length = Finset.range (xs.length + 1) := by simp
    rw [hrange, Finset.sum_range_succ]
    have hlast_lt : xs.length < (xs ++ [a]).length := by simp
    have hlast_get : (xs ++ [a])[xs.length]'hlast_lt = a := by simp
    have hlast_pref : prefixFinset (xs ++ [a]) xs.length = xs.toFinset := by
      simp [prefixFinset]
    have hsum_eq :
        (∑ k ∈ Finset.range xs.length,
          if hk : k < (xs ++ [a]).length then
            (if (xs ++ [a])[k]'hk ∈ S then (1 : ℝ) else 0) *
              marginalGain f (prefixFinset (xs ++ [a]) k) ((xs ++ [a])[k]'hk)
          else 0) =
        ∑ k ∈ Finset.range xs.length,
          if hk : k < xs.length then
            (if xs[k]'hk ∈ S' then (1 : ℝ) else 0) * marginalGain f (prefixFinset xs k) (xs[k]'hk)
          else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_xs : k < xs.length := Finset.mem_range.mp hk
      have hk_app : k < (xs ++ [a]).length := by simp; omega
      have hget : (xs ++ [a])[k]'hk_app = xs[k]'hk_xs := List.getElem_append_left hk_xs
      have hpref : prefixFinset (xs ++ [a]) k = prefixFinset xs k := by
        simp [prefixFinset, List.take_append_of_le_length (le_of_lt hk_xs)]
      have hne : xs[k]'hk_xs ≠ a := fun heq => ha_notMem (heq ▸ List.getElem_mem hk_xs)
      have hmem : (xs[k]'hk_xs ∈ S) ↔ (xs[k]'hk_xs ∈ S') := by
        simp [S', Finset.mem_erase, hne]
      simp only [hk_xs, hk_app, ↓reduceDIte, hget, hpref, hmem]
    rw [hsum_eq]
    simp only [hlast_lt, ↓reduceDIte, hlast_get, hlast_pref]
    by_cases haS : a ∈ S
    · have hS_eq : insert a S' = S := Finset.insert_erase haS
      have hmg : marginalGain f xs.toFinset a ≤ marginalGain f S' a :=
        hf_sub.marginalGain_le a hS'_sub (by simpa using ha_notMem)
      simp only [haS, ↓reduceIte, one_mul]
      have hgain : f S = f S' + marginalGain f S' a := by
        simp [marginalGain, hS_eq]
      linarith
    · have hS'_eq : S' = S := Finset.erase_eq_of_notMem haS
      simp only [haS, ↓reduceIte, zero_mul, add_zero]
      rw [hS'_eq] at hih
      simpa only [hS'_eq] using hih

/-- Summation by parts (Abel summation) for non-increasing weights `w : ℕ → ℝ` bounded above
by `p` and nonnegative sequence `g : ℕ → ℝ`. -/
private theorem abel_summation_nonneg {m : ℕ} {w : ℕ → ℝ} {g : ℕ → ℝ} {p : ℝ}
    (hp0 : 0 ≤ p)
    (hw_le : ∀ k < m, w k ≤ p)
    (hw_nonneg : ∀ k < m, 0 ≤ w k)
    (hw_anti : ∀ k, k + 1 < m → w (k + 1) ≤ w k)
    (hg_nonneg : ∀ k ≤ m, 0 ≤ g k) :
    (1 - p) * g 0 ≤ g 0 + ∑ k ∈ Finset.range m, w k * (g (k + 1) - g k) := by
  cases m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    have h0 := hg_nonneg 0 le_rfl
    nlinarith
  | succ m =>
    have habel : ∀ n : ℕ,
        g 0 + ∑ k ∈ Finset.range (n + 1), w k * (g (k + 1) - g k) =
          (1 - w 0) * g 0 + (∑ k ∈ Finset.range n, (w k - w (k + 1)) * g (k + 1)) +
            w n * g (n + 1) := by
      intro n
      induction n with
      | zero =>
        simp
        ring
      | succ n ihn =>
        rw [Finset.sum_range_succ, ← add_assoc, ihn, Finset.sum_range_succ]
        ring
    rw [habel m]
    have hterm1 : (1 - p) * g 0 ≤ (1 - w 0) * g 0 :=
      mul_le_mul_of_nonneg_right (by linarith [hw_le 0 (Nat.zero_lt_succ m)])
        (hg_nonneg 0 (Nat.zero_le _))
    have hterm2 : 0 ≤ ∑ k ∈ Finset.range m, (w k - w (k + 1)) * g (k + 1) := by
      refine Finset.sum_nonneg fun k hk => ?_
      have hkm : k < m := Finset.mem_range.mp hk
      exact mul_nonneg (sub_nonneg.mpr (hw_anti k (Nat.succ_lt_succ hkm)))
        (hg_nonneg (k + 1) (Nat.succ_le_succ (le_of_lt hkm)))
    have hterm3 : 0 ≤ w m * g (m + 1) :=
      mul_nonneg (hw_nonneg m (Nat.lt_succ_self m)) (hg_nonneg (m + 1) le_rfl)
    linarith

/-- **Lemma 1** (`lem:sub2`, `main.tex:240-243`; Buchbinder et al. 2014, Lemma 2.2):
Let `f : Finset α → ℝ` be nonnegative and submodular, and let `μ` be a probability distribution
supported on subsets of `A` such that every element `a ∈ A` appears with probability at most `p`
(not necessarily independently). Then `(1 - p) * f ∅ ≤ E[f]`. -/
theorem buchbinder_lemma_2_2 {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf_sub : IsSubmodular f) (hf_nonneg : ∀ S, 0 ≤ f S)
    (A : Finset α) (μ : PMF (Finset α))
    (hsupp : ∀ S ∈ μ.support, S ⊆ A)
    {p : ℝ} (hp0 : 0 ≤ p)
    (hmarg : ∀ a ∈ A, pmfExpect μ (fun S => if a ∈ S then 1 else 0) ≤ p) :
    (1 - p) * f ∅ ≤ pmfExpect μ f := by
  have hfin : μ.support.Finite :=
    A.powerset.finite_toSet.subset fun S hS => Finset.mem_powerset.mpr (hsupp S hS)
  let prob : α → ℝ := fun a => pmfExpect μ (fun S => if a ∈ S then 1 else 0)
  let l : List α := A.toList.mergeSort (fun x y => decide (prob y ≤ prob x))
  have hperm : l.Perm A.toList := List.mergeSort_perm A.toList _
  have hl_nodup : l.Nodup := hperm.nodup_iff.mpr A.nodup_toList
  have hl_toFinset : l.toFinset = A := by
    ext x
    rw [List.mem_toFinset, hperm.mem_iff, Finset.mem_toList]
  have hl_sorted : l.Pairwise (fun x y => prob y ≤ prob x) := by
    have hpw := List.pairwise_mergeSort (le := fun x y => decide (prob y ≤ prob x))
      (fun a b c hab hbc => by
        rw [decide_eq_true_eq] at hab hbc ⊢
        exact le_trans hbc hab)
      (fun a b => by
        simp [Bool.or_eq_true, le_total])
      A.toList
    exact hpw.imp fun h => of_decide_eq_true h
  have hpoint : ∀ S ∈ μ.support,
      f ∅ + ∑ k ∈ Finset.range l.length,
          (if hk : k < l.length then
            (if l[k]'hk ∈ S then (1 : ℝ) else 0) * marginalGain f (prefixFinset l k) (l[k]'hk)
          else 0) ≤ f S :=
    fun S hS => lovasz_lower_bound hf_sub l hl_nodup S (hl_toFinset ▸ hsupp S hS)
  have hexp_le := pmfExpect_mono_on_support μ hfin hpoint
  have hexp_eval :
      pmfExpect μ (fun S => f ∅ + ∑ k ∈ Finset.range l.length,
          (if hk : k < l.length then
            (if l[k]'hk ∈ S then (1 : ℝ) else 0) * marginalGain f (prefixFinset l k) (l[k]'hk)
          else 0)) =
        f ∅ + ∑ k ∈ Finset.range l.length,
          if hk : k < l.length then
            prob (l[k]'hk) * marginalGain f (prefixFinset l k) (l[k]'hk)
          else 0 := by
    rw [pmfExpect_add μ hfin, pmfExpect_const μ hfin, pmfExpect_finset_sum μ hfin]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkl : k < l.length := Finset.mem_range.mp hk
    simp only [hkl, ↓reduceDIte]
    have hcomm : (fun S : Finset α => (if l[k]'hkl ∈ S then (1 : ℝ) else 0) *
        marginalGain f (prefixFinset l k) (l[k]'hkl)) =
        (fun S : Finset α => marginalGain f (prefixFinset l k) (l[k]'hkl) *
          (if l[k]'hkl ∈ S then (1 : ℝ) else 0)) := by
      funext S; ring
    rw [hcomm, pmfExpect_mul_left μ hfin]
    ring
  let w : ℕ → ℝ := fun k => if hk : k < l.length then prob (l[k]'hk) else 0
  let g : ℕ → ℝ := fun k => f (prefixFinset l k)
  have hw_le : ∀ k < l.length, w k ≤ p := by
    intro k hk
    simp only [w, hk, ↓reduceDIte]
    exact hmarg l[k] (hl_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem hk))
  have hw_nonneg : ∀ k < l.length, 0 ≤ w k := by
    intro k hk
    simp only [w, hk, ↓reduceDIte]
    exact pmfExpect_nonneg μ hfin fun S _ => by split_ifs <;> norm_num
  have hw_anti : ∀ k, k + 1 < l.length → w (k + 1) ≤ w k := by
    intro k hk1
    have hk : k < l.length := Nat.lt_of_succ_lt hk1
    simp only [w, hk, hk1, ↓reduceDIte]
    exact List.pairwise_iff_getElem.mp hl_sorted k (k + 1) hk hk1 (Nat.lt_succ_self k)
  have habel := abel_summation_nonneg (m := l.length) (w := w) (g := g) hp0 hw_le hw_nonneg
    hw_anti (fun k _ => hf_nonneg _)
  have hg0 : g 0 = f ∅ := by simp [g]
  have hsum_match :
      ∑ k ∈ Finset.range l.length, w k * (g (k + 1) - g k) =
        ∑ k ∈ Finset.range l.length,
          if hk : k < l.length then
            prob (l[k]'hk) * marginalGain f (prefixFinset l k) (l[k]'hk)
          else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkl : k < l.length := Finset.mem_range.mp hk
    simp only [w, g, hkl, ↓reduceDIte, prefixFinset_succ l hkl, marginalGain]
  rw [hg0, hsum_match] at habel
  linarith

/-- Shifted corollary of Lemma 1 (`lem:sub2`): for nonnegative submodular `f`, any fixed set `T`,
and any distribution `μ` on subsets of `A` with element marginals `≤ p`,
`(1 - p) * f T ≤ E[f (T ∪ ·)]`. -/
theorem buchbinder_lemma_2_2_union {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf_sub : IsSubmodular f) (hf_nonneg : ∀ S, 0 ≤ f S)
    (T A : Finset α) (μ : PMF (Finset α))
    (hsupp : ∀ S ∈ μ.support, S ⊆ A)
    {p : ℝ} (hp0 : 0 ≤ p)
    (hmarg : ∀ a ∈ A, pmfExpect μ (fun S => if a ∈ S then 1 else 0) ≤ p) :
    (1 - p) * f T ≤ pmfExpect μ (fun S => f (T ∪ S)) := by
  simpa only [Finset.union_empty] using
    buchbinder_lemma_2_2 (isSubmodular_union_left hf_sub T) (fun S => hf_nonneg (T ∪ S))
      A μ hsupp hp0 hmarg

end Papers.arxiv_2305_10292
