module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoav Kolumbus, Menahem Levy, Noam Nisan,
   "Asynchronous Proportional Response Dynamics in Markets with Adversarial Scheduling",
   arXiv:2307.04108 (v2), https://arxiv.org/abs/2307.04108. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2307_04108.Defs

import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Simultaneous Play by Subsets of Agents and Potential Monotonicity

This module formalizes the subset proportional response analysis for Kolumbus, Levy, and Nisan
(`arXiv:2307.04108v2`) under standard Lean axioms:
- Coordinatewise and subset-bid Kullback–Leibler divergences (`InformationTheory.discreteKLDiv`,
  `bidKLDiv`) and Gibbs' equality/positivity characterizations on equal-sum nonnegative vectors
  with support domination (`discreteKLDiv_eq_zero_iff`, `discreteKLDiv_pos_of_ne`,
  `bidKLDiv_nonneg`, `bidKLDiv_eq_zero_iff`).
- First-order Taylor-Bregman decomposition of the exact potential `potentialPhi` along subset bid
  updates (`potentialLinearApprox`, `potentialPhi_eq_linearApprox_sub_priceKL`).
- Contraction of Kullback–Leibler divergence from subset bids to market prices
  (`priceKL_le_bidKLDiv`) together with its exact equality characterization
  (`priceKL_eq_bidKLDiv_iff`, `priceKL_eq_bidKLDiv_iff_eq_of_pos_outside`,
  `priceKL_eq_discreteKLDiv_iff_eq_of_prePrice_pos`).
- Exact variational characterization of `prdStep M v b'` as the unique maximizer of the penalized
  linearized potential `potentialLinearApprox M v b b' - bidKLDiv v b b'`
  (`linearApprox_sub_bidKLDiv_sub_prdStep`, `prdStep_isUniqueMax_linearApprox_sub_bidKLDiv`).
- Unconditional potential monotonicity and strict potential increase of non-stationary subset
  proportional response updates across all of `effectiveBidProfileSet M`
  (`potentialPhi_prdStep_sub`, `potentialPhi_le_prdStep`, `potentialPhi_lt_prdStep`,
  `potentialPhi_prdStep_eq_iff`), even when some goods currently have zero market price, together
  with fixed-point and trajectory corollaries.

## Source correspondence

- `\label{sec:player-subsets}`, `\label{lemma:subset-updates}`: `potentialPhi_prdStep_sub`,
  `potentialPhi_le_prdStep`, `potentialPhi_lt_prdStep`, `potentialPhi_prdStep_eq_iff`,
  `potentialPhi_lt_prdStep_of_pos_val`, `prdStep_eq_self_iff_forall_singleton`,
  `prdStep_eq_self_iff_subset_stableSet`, `associatedUtility_lt_prdStep_singleton`,
  `monotone_potentialPhi_prdTrajectory`.
- `\label{lemma:potential_linear_approx}`: `potentialLinearApprox`,
  `potentialPhi_eq_linearApprox_sub_priceKL`,
  `potentialPhi_eq_linearApprox_sub_priceKL_of_pos_price`.
- `\label{lemma:kl_div_bids}`: `bidKLDiv`, `priceKL_le_bidKLDiv`,
  `priceKL_le_bidKLDiv_of_mem_bidProfileSet`, `priceKL_eq_bidKLDiv_iff`,
  `priceKL_eq_bidKLDiv_iff_eq_of_pos_outside`, `priceKL_eq_discreteKLDiv_iff_eq_of_prePrice_pos`,
  `eq_of_priceKL_eq_bidKLDiv_of_marketPrice_eq`.
- `\label{lemma:prd_is_maximizer}`: `prdPlayerBid_pos_iff`, `prdStep_pos_iff`,
  `linearApprox_sub_bidKLDiv_sub_prdStep`, `prdStep_isUniqueMax_linearApprox_sub_bidKLDiv`,
  `prdStep_isUniqueMax_on_effectiveBidProfileSet`.

## Formalization Notes

In `\label{lemma:kl_div_bids}` (`arXiv:2307.04108v2`, Appendix C), the inequality
$D(p \Vert p') \le D(b_v \Vert b'_v)$ holds unconditionally on feasible bid profiles with support
domination, whereas the equality clause ("with equality only when $b_v = b'_v$") requires positive
outside-$v$ bid mass $\sum_{k \notin v} b'_{kj} > 0$ on goods where $b_v$ and $b'_v$ differ (for
example when $v = \mathcal{B}$ or $\theta_{vj} = 0$, column-proportional distinct profiles satisfy
$D(p \Vert p') = D(b_v \Vert b'_v)$). We prove the exact necessary and sufficient equality
characterization in `priceKL_eq_bidKLDiv_iff` and the positive outside-bid uniqueness criterion in
`priceKL_eq_bidKLDiv_iff_eq_of_pos_outside`. Crucially, `\label{lemma:subset-updates}` holds
unconditionally without extra positivity assumptions because strict potential increase for
$f_v(b) \ne b$ already follows from unique maximization in `\label{lemma:prd_is_maximizer}`. See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2307_04108

open Finset

/-! ### 1. Coordinatewise and Subset Bid Kullback–Leibler Divergences -/

private lemma mul_klFun_div_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    y * InformationTheory.klFun (x / y) = x * Real.log (x / y) + y - x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [InformationTheory.klFun_zero]
  · rw [InformationTheory.klFun_apply]
    have hcancel : y * (x / y) = x := mul_div_cancel₀ x hy.ne'
    linear_combination hcancel * Real.log (x / y) - hcancel

private lemma mul_log_div_add_sub_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hsupp : 0 < x → 0 < y) :
    0 ≤ x * Real.log (x / y) + y - x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simpa using hy
  · have hy_pos : 0 < y := hsupp hx_pos
    rw [← mul_klFun_div_eq hx hy_pos]
    exact mul_nonneg hy_pos.le (InformationTheory.klFun_nonneg (div_nonneg hx hy_pos.le))

private lemma mul_log_div_add_sub_eq_zero_iff {x y : ℝ} (hx : 0 ≤ x) (hsupp : 0 < x → 0 < y) :
    x * Real.log (x / y) + y - x = 0 ↔ x = y := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [eq_comm]
  · have hy_pos : 0 < y := hsupp hx_pos
    rw [← mul_klFun_div_eq hx hy_pos, mul_eq_zero, or_iff_right hy_pos.ne',
      InformationTheory.klFun_eq_zero_iff (div_nonneg hx hy_pos.le), div_eq_one_iff_eq hy_pos.ne']

private lemma scaled_kl_term_eq {x y r : ℝ} (hx : 0 ≤ x) (hsupp : 0 < x → 0 < y) (hr : 0 < r) :
    x * Real.log (x / y) - x * Real.log r + y * r - x =
      x * Real.log (x / (y * r)) + y * r - x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · rw [← div_div, Real.log_div (div_pos hx_pos (hsupp hx_pos)).ne' hr.ne']
    ring

private lemma scaled_kl_term_nonneg {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hsupp : 0 < x → 0 < y) (hr : 0 < r) :
    0 ≤ x * Real.log (x / y) - x * Real.log r + y * r - x := by
  rw [scaled_kl_term_eq hx hsupp hr]
  exact mul_log_div_add_sub_nonneg hx (mul_nonneg hy hr.le) fun h ↦ mul_pos (hsupp h) hr

private lemma scaled_kl_term_eq_zero_iff {x y r : ℝ} (hx : 0 ≤ x) (hsupp : 0 < x → 0 < y)
    (hr : 0 < r) :
    x * Real.log (x / y) - x * Real.log r + y * r - x = 0 ↔ x = y * r := by
  rw [scaled_kl_term_eq hx hsupp hr]
  exact mul_log_div_add_sub_eq_zero_iff hx fun h ↦ mul_pos (hsupp h) hr

private lemma discreteKLDiv_nonneg_of_pos_supp {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k) (hsupp : ∀ k, 0 < x k → 0 < y k)
    (hsum : ∑ k, x k = ∑ k, y k) :
    0 ≤ InformationTheory.discreteKLDiv x y :=
  InformationTheory.discreteKLDiv_nonneg_of_sum_le hx hy hsum.symm.le
    fun k hy0 ↦ le_antisymm (not_lt.mp fun hx_pos ↦ (hsupp k hx_pos).ne' hy0) (hx k)

/-- Equality case of Gibbs' inequality on equal-sum nonnegative vectors with support domination:
`InformationTheory.discreteKLDiv x y = 0 ↔ x = y`. -/
theorem discreteKLDiv_eq_zero_iff {ι : Type*} [Fintype ι] {x y : ι → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hy : ∀ k, 0 ≤ y k) (hsupp : ∀ k, 0 < x k → 0 < y k) (hsum : ∑ k, x k = ∑ k, y k) :
    InformationTheory.discreteKLDiv x y = 0 ↔ x = y := by
  have hrew : InformationTheory.discreteKLDiv x y =
      ∑ k, (x k * Real.log (x k / y k) + y k - x k) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum,
      InformationTheory.discreteKLDiv_eq_sum]
    ring
  rw [hrew, Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ mul_log_div_add_sub_nonneg (hx k) (hy k) (hsupp k))]
  simp only [Finset.mem_univ, forall_true_left, funext_iff]
  exact forall_congr' fun k ↦ mul_log_div_add_sub_eq_zero_iff (hx k) (hsupp k)

/-- Strict positivity of `InformationTheory.discreteKLDiv x y` for distinct equal-sum nonnegative
vectors with support domination. -/
theorem discreteKLDiv_pos_of_ne {ι : Type*} [Fintype ι] {x y : ι → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hy : ∀ k, 0 ≤ y k) (hsupp : ∀ k, 0 < x k → 0 < y k) (hsum : ∑ k, x k = ∑ k, y k)
    (hne : x ≠ y) :
    0 < InformationTheory.discreteKLDiv x y :=
  lt_of_le_of_ne (discreteKLDiv_nonneg_of_pos_supp hx hy hsupp hsum)
    (fun h ↦ hne ((discreteKLDiv_eq_zero_iff hx hy hsupp hsum).mp h.symm))

/-- Kullback–Leibler divergence between bid profiles restricted to an activated subset `v` of
buyers: `∑ i ∈ v, InformationTheory.discreteKLDiv (b i) (b' i)`. -/
noncomputable def bidKLDiv {B G : Type*} [Fintype G] (v : Finset B) (b b' : B → G → ℝ) : ℝ :=
  ∑ i ∈ v, InformationTheory.discreteKLDiv (b i) (b' i)

theorem bidKLDiv_eq_sum_discreteKLDiv {B G : Type*} [Fintype G] (v : Finset B)
    (b b' : B → G → ℝ) :
    bidKLDiv v b b' = ∑ i ∈ v, InformationTheory.discreteKLDiv (b i) (b' i) := rfl

theorem bidKLDiv_def {B G : Type*} [Fintype G] (v : Finset B) (b b' : B → G → ℝ) :
    bidKLDiv v b b' = ∑ i ∈ v, ∑ j, b i j * Real.log (b i j / b' i j) := by
  simp [bidKLDiv_eq_sum_discreteKLDiv, InformationTheory.discreteKLDiv_eq_sum]

@[simp]
theorem bidKLDiv_self {B G : Type*} [Fintype G] (v : Finset B) (b : B → G → ℝ) :
    bidKLDiv v b b = 0 := by
  simp [bidKLDiv_eq_sum_discreteKLDiv]

@[simp]
theorem bidKLDiv_empty {B G : Type*} [Fintype G] (b b' : B → G → ℝ) :
    bidKLDiv ∅ b b' = 0 := rfl

@[simp]
theorem bidKLDiv_singleton {B G : Type*} [Fintype G] (i : B) (b b' : B → G → ℝ) :
    bidKLDiv {i} b b' = InformationTheory.discreteKLDiv (b i) (b' i) := by
  simp [bidKLDiv_eq_sum_discreteKLDiv]

/-- Gibbs' inequality for subset bid divergence on equal-budget nonnegative rows. -/
theorem bidKLDiv_nonneg {B G : Type*} [Fintype G] {v : Finset B} {b b' : B → G → ℝ}
    (hb : ∀ i ∈ v, ∀ j, 0 ≤ b i j) (hb' : ∀ i ∈ v, ∀ j, 0 ≤ b' i j)
    (hsupp : ∀ i ∈ v, ∀ j, 0 < b i j → 0 < b' i j)
    (hsum : ∀ i ∈ v, ∑ j, b i j = ∑ j, b' i j) :
    0 ≤ bidKLDiv v b b' := by
  rw [bidKLDiv_eq_sum_discreteKLDiv]
  exact Finset.sum_nonneg fun i hi ↦
    discreteKLDiv_nonneg_of_pos_supp (hb i hi) (hb' i hi) (hsupp i hi) (hsum i hi)

/-- Equality characterization for subset bid divergence on equal-budget nonnegative rows. -/
theorem bidKLDiv_eq_zero_iff {B G : Type*} [Fintype G] {v : Finset B} {b b' : B → G → ℝ}
    (hb : ∀ i ∈ v, ∀ j, 0 ≤ b i j) (hb' : ∀ i ∈ v, ∀ j, 0 ≤ b' i j)
    (hsupp : ∀ i ∈ v, ∀ j, 0 < b i j → 0 < b' i j)
    (hsum : ∀ i ∈ v, ∑ j, b i j = ∑ j, b' i j) :
    bidKLDiv v b b' = 0 ↔ ∀ i ∈ v, b i = b' i := by
  rw [bidKLDiv_eq_sum_discreteKLDiv, Finset.sum_eq_zero_iff_of_nonneg
    (fun i hi ↦ discreteKLDiv_nonneg_of_pos_supp (hb i hi) (hb' i hi) (hsupp i hi) (hsum i hi))]
  exact forall₂_congr fun i hi ↦
    discreteKLDiv_eq_zero_iff (hb i hi) (hb' i hi) (hsupp i hi) (hsum i hi)

theorem bidKLDiv_eq_zero_iff_eq {B G : Type*} [Fintype G] {v : Finset B} {b b' : B → G → ℝ}
    (hb : ∀ i ∈ v, ∀ j, 0 ≤ b i j) (hb' : ∀ i ∈ v, ∀ j, 0 ≤ b' i j)
    (hsupp : ∀ i ∈ v, ∀ j, 0 < b i j → 0 < b' i j)
    (hsum : ∀ i ∈ v, ∑ j, b i j = ∑ j, b' i j) (hout : ∀ i ∉ v, b i = b' i) :
    bidKLDiv v b b' = 0 ↔ b = b' := by
  classical
  rw [bidKLDiv_eq_zero_iff hb hb' hsupp hsum, funext_iff]
  refine ⟨fun h i ↦ if hi : i ∈ v then h i hi else hout i hi, fun h i _ ↦ h i⟩

/-! ### 2. Subset Linear Approximation of the Potential Function -/

section MarketSubsetAnalysis

variable {B G : Type*} [Fintype B] [Fintype G]

/-- First-order linear approximation of `potentialPhi` at `b'` with respect to bids of players in
`v`: `Φ(b') + ∑ i ∈ v, ∑ j, ln(a_{ij} / p'_j) * (b_{ij} - b'_{ij})`. -/
noncomputable def potentialLinearApprox (M : LinearFisherMarket B G) (v : Finset B)
    (b b' : B → G → ℝ) : ℝ :=
  potentialPhi M b' +
    ∑ i ∈ v, ∑ j, Real.log (M.val i j / marketPrice b' j) * (b i j - b' i j)

theorem potentialLinearApprox_def (M : LinearFisherMarket B G) (v : Finset B)
    (b b' : B → G → ℝ) :
    potentialLinearApprox M v b b' =
      potentialPhi M b' +
        ∑ i ∈ v, ∑ j, Real.log (M.val i j / marketPrice b' j) * (b i j - b' i j) := rfl

@[simp]
theorem potentialLinearApprox_self (M : LinearFisherMarket B G) (v : Finset B) (b : B → G → ℝ) :
    potentialLinearApprox M v b b = potentialPhi M b := by
  simp [potentialLinearApprox_def]

@[simp]
theorem potentialLinearApprox_empty (M : LinearFisherMarket B G) (b b' : B → G → ℝ) :
    potentialLinearApprox M ∅ b b' = potentialPhi M b' := by
  simp [potentialLinearApprox_def]

lemma sum_marketPrice_eq_totalBudget {M : LinearFisherMarket B G} {b : B → G → ℝ}
    (hb : b ∈ bidProfileSet M) :
    ∑ j, marketPrice b j = totalBudget M := by
  simp_rw [marketPrice_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (mem_bidProfileSet_iff.mp hb i).2

omit [Fintype G] in
lemma marketPrice_eq_zero_iff_forall_eq_zero {b : B → G → ℝ} (hb : ∀ i j, 0 ≤ b i j) (j : G) :
    marketPrice b j = 0 ↔ ∀ i, b i j = 0 := by
  rw [marketPrice_apply, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hb i j)]
  simp

omit [Fintype G] in
private lemma sum_sub_outside_zero {v : Finset B} {f g : B → ℝ} (hout : ∀ i ∉ v, f i = g i) :
    (∑ i, f i) - ∑ i, g i = ∑ i ∈ v, (f i - g i) := by
  classical
  rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ v)]
  intro i _ hi
  simp [hout i hi]

/-- Exact Bregman-KL decomposition of the potential function along subset bid changes: for any
`b, b' ∈ effectiveBidProfileSet M` agreeing outside `v` such that `marketPrice b` is supported on
the support of `marketPrice b'`, `Φ(b) = ℓ_Φ(b; b') - D(p ‖ p')`. No normalization of
`totalBudget M` is required. -/
theorem potentialPhi_eq_linearApprox_sub_priceKL (M : LinearFisherMarket B G) (v : Finset B)
    {b b' : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M)
    (hb' : b' ∈ effectiveBidProfileSet M) (hout : ∀ i ∉ v, b i = b' i)
    (hp_supp : ∀ j, 0 < marketPrice b j → 0 < marketPrice b' j) :
    potentialPhi M b =
      potentialLinearApprox M v b b' -
        InformationTheory.discreteKLDiv (marketPrice b) (marketPrice b') := by
  have hb_bid : b ∈ bidProfileSet M :=
    fun i hi ↦ effectiveBidSet_subset_bidSet M i (hb i hi)
  have hb'_bid : b' ∈ bidProfileSet M :=
    fun i hi ↦ effectiveBidSet_subset_bidSet M i (hb' i hi)
  have hb_nn : ∀ i j, 0 ≤ b i j := fun i j ↦ (mem_effectiveBidProfileSet_iff.mp hb i).1 j
  have hb'_nn : ∀ i j, 0 ≤ b' i j := fun i j ↦ (mem_effectiveBidProfileSet_iff.mp hb' i).1 j
  have hp_sum : ∑ j, marketPrice b j = ∑ j, marketPrice b' j := by
    rw [sum_marketPrice_eq_totalBudget hb_bid, sum_marketPrice_eq_totalBudget hb'_bid]
  have hval_diff : (∑ i, ∑ j, b i j * Real.log (M.val i j)) -
      (∑ i, ∑ j, b' i j * Real.log (M.val i j)) =
      ∑ j, ∑ i ∈ v, (b i j - b' i j) * Real.log (M.val i j) := by
    rw [sum_sub_outside_zero (fun i hi ↦ by rw [hout i hi])]
    simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
    exact Finset.sum_comm
  have hgrad_comm : ∑ i ∈ v, ∑ j, Real.log (M.val i j / marketPrice b' j) * (b i j - b' i j) =
      ∑ j, ∑ i ∈ v, Real.log (M.val i j / marketPrice b' j) * (b i j - b' i j) := Finset.sum_comm
  suffices hgood : ∀ j,
      (∑ i ∈ v, (b i j - b' i j) * Real.log (M.val i j)) +
        (Real.negMulLog (marketPrice b j) - Real.negMulLog (marketPrice b' j)) -
        (∑ i ∈ v, Real.log (M.val i j / marketPrice b' j) * (b i j - b' i j)) =
      -(marketPrice b j * Real.log (marketPrice b j / marketPrice b' j)) by
    have hsum_good := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hgood j
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum_good
    rw [potentialLinearApprox_def, potentialPhi_def, potentialPhi_def,
      InformationTheory.discreteKLDiv_eq_sum, hgrad_comm]
    simp only [Finset.sum_add_distrib]
    linarith
  intro j
  have hp'_nn : 0 ≤ marketPrice b' j := Finset.sum_nonneg fun i _ ↦ hb'_nn i j
  have hp_nn : 0 ≤ marketPrice b j := Finset.sum_nonneg fun i _ ↦ hb_nn i j
  rcases hp'_nn.eq_or_lt with hp'0 | hp'_pos
  · have hp0 : marketPrice b j = 0 := by
      by_contra hne
      exact (hp_supp j (lt_of_le_of_ne hp_nn (Ne.symm hne))).ne hp'0
    have hb0 := (marketPrice_eq_zero_iff_forall_eq_zero hb_nn j).mp hp0
    have hb'0 := (marketPrice_eq_zero_iff_forall_eq_zero hb'_nn j).mp hp'0.symm
    simp [hb0, hb'0]
  · have hcancel_a : ∀ i ∈ v,
        (b i j - b' i j) * Real.log (M.val i j) -
          Real.log (M.val i j / marketPrice b' j) * (b i j - b' i j) =
        (b i j - b' i j) * Real.log (marketPrice b' j) := by
      intro i _
      rcases (M.val_nonneg i j).eq_or_lt with ha0 | ha_pos
      · have hbij0 := (mem_effectiveBidProfileSet_iff.mp hb i).2.2 j ha0.symm
        have hb'ij0 := (mem_effectiveBidProfileSet_iff.mp hb' i).2.2 j ha0.symm
        simp [hbij0, hb'ij0]
      · rw [Real.log_div ha_pos.ne' hp'_pos.ne']
        ring
    have hsum_v : ∑ i ∈ v, (b i j - b' i j) = marketPrice b j - marketPrice b' j :=
      (sum_sub_outside_zero (f := fun i ↦ b i j) (g := fun i ↦ b' i j)
        (fun i hi ↦ congrFun (hout i hi) j)).symm
    have hdiff_v : (∑ i ∈ v, (b i j - b' i j) * Real.log (M.val i j)) -
        (∑ i ∈ v, Real.log (M.val i j / marketPrice b' j) * (b i j - b' i j)) =
        (marketPrice b j - marketPrice b' j) * Real.log (marketPrice b' j) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hcancel_a, ← Finset.sum_mul, hsum_v]
    have hneg_b := congrFun Real.negMulLog_eq_neg (marketPrice b j)
    have hneg_b' := congrFun Real.negMulLog_eq_neg (marketPrice b' j)
    rcases hp_nn.eq_or_lt with hp0 | hp_pos
    · rw [← hp0] at hdiff_v hneg_b ⊢
      simp only [Real.negMulLog_zero, zero_mul, neg_zero] at hneg_b ⊢
      linarith
    · rw [Real.log_div hp_pos.ne' hp'_pos.ne']
      linarith

/-- Specialization of `potentialPhi_eq_linearApprox_sub_priceKL` when all prices under `b'` are
strictly positive. -/
theorem potentialPhi_eq_linearApprox_sub_priceKL_of_pos_price (M : LinearFisherMarket B G)
    (v : Finset B) {b b' : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M)
    (hb' : b' ∈ effectiveBidProfileSet M) (hout : ∀ i ∉ v, b i = b' i)
    (hp' : ∀ j, 0 < marketPrice b' j) :
    potentialPhi M b =
      potentialLinearApprox M v b b' -
        InformationTheory.discreteKLDiv (marketPrice b) (marketPrice b') :=
  potentialPhi_eq_linearApprox_sub_priceKL M v hb hb' hout fun j _ ↦ hp' j

/-! ### 3. Price vs. Subset Bid KL Contraction and Sharp Equality Characterization -/

omit [Fintype G] in
private lemma marketPrice_split_subset [DecidableEq B] (v : Finset B) {b b' : B → G → ℝ}
    (hout : ∀ i ∉ v, b i = b' i) (j : G) :
    marketPrice b j = (∑ i ∈ v, b i j) + ∑ k ∈ Finset.univ \ v, b' k j := by
  have h1 : marketPrice b j = (∑ i ∈ v, b i j) + ∑ k ∈ Finset.univ \ v, b k j := by
    rw [marketPrice_apply, add_comm]
    exact (Finset.sum_sdiff (Finset.subset_univ v)).symm
  rw [h1]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ congrFun (hout k (Finset.mem_sdiff.mp hk).2) j

omit [Fintype G] in
private lemma marketPrice_pos_of_support {v : Finset B} {b b' : B → G → ℝ}
    (hb : ∀ i j, 0 ≤ b i j) (hb' : ∀ i j, 0 ≤ b' i j) (hout : ∀ i ∉ v, b i = b' i)
    (hsupp : ∀ i ∈ v, ∀ j, 0 < b i j → 0 < b' i j) {j : G} (hp : 0 < marketPrice b j) :
    0 < marketPrice b' j := by
  obtain ⟨i, _, hbij⟩ := (Finset.sum_pos_iff_of_nonneg fun i _ ↦ hb i j).mp hp
  have hb'ij : 0 < b' i j := by
    by_cases hi : i ∈ v
    · exact hsupp i hi j hbij
    · rwa [← congrFun (hout i hi) j]
  exact hb'ij.trans_le (Finset.single_le_sum (fun k _ ↦ hb' k j) (Finset.mem_univ i))

omit [Fintype G] in
private lemma good_bidKL_sub_priceKL_decomp [DecidableEq B] {v : Finset B} {b b' : B → G → ℝ}
    (hb : ∀ i j, 0 ≤ b i j) (hb' : ∀ i j, 0 ≤ b' i j) (hout : ∀ i ∉ v, b i = b' i)
    (hsupp : ∀ i ∈ v, ∀ j, 0 < b i j → 0 < b' i j) {j : G} (hp : 0 < marketPrice b j) :
    (∑ i ∈ v, b i j * Real.log (b i j / b' i j)) -
        marketPrice b j * Real.log (marketPrice b j / marketPrice b' j) =
      (let θ := ∑ k ∈ Finset.univ \ v, b' k j
       let r := marketPrice b j / marketPrice b' j
       (θ * Real.log (θ / θ) - θ * Real.log r + θ * r - θ) +
         ∑ i ∈ v,
           (b i j * Real.log (b i j / b' i j) - b i j * Real.log r + b' i j * r - b i j)) := by
  have hp' : 0 < marketPrice b' j := marketPrice_pos_of_support hb hb' hout hsupp hp
  set θ := ∑ k ∈ Finset.univ \ v, b' k j
  set r := marketPrice b j / marketPrice b' j
  have hp_b : marketPrice b j = (∑ i ∈ v, b i j) + θ := marketPrice_split_subset v hout j
  have hp_b' : marketPrice b' j = (∑ i ∈ v, b' i j) + θ :=
    marketPrice_split_subset v (b := b') (b' := b') (fun _ _ ↦ rfl) j
  have hθ_self : θ * Real.log (θ / θ) = 0 := by by_cases hθ : θ = 0 <;> simp [hθ]
  have hpr : marketPrice b' j * r = marketPrice b j := mul_div_cancel₀ _ hp'.ne'
  have h1 : marketPrice b j * Real.log r = (∑ i ∈ v, b i j) * Real.log r + θ * Real.log r := by
    rw [hp_b, add_mul]
  have h2 : (∑ i ∈ v, b' i j) * r + θ * r = marketPrice b j := by
    rw [← add_mul, ← hp_b', hpr]
  dsimp only
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hθ_self]
  linarith

omit [Fintype G] in
private lemma good_priceKL_le_bidKL {v : Finset B} {b b' : B → G → ℝ}
    (hb : ∀ i j, 0 ≤ b i j) (hb' : ∀ i j, 0 ≤ b' i j) (hout : ∀ i ∉ v, b i = b' i)
    (hsupp : ∀ i ∈ v, ∀ j, 0 < b i j → 0 < b' i j) (j : G) :
    marketPrice b j * Real.log (marketPrice b j / marketPrice b' j) ≤
      ∑ i ∈ v, b i j * Real.log (b i j / b' i j) := by
  classical
  have hp_nn : 0 ≤ marketPrice b j := Finset.sum_nonneg fun i _ ↦ hb i j
  rcases hp_nn.eq_or_lt with hp0 | hp_pos
  · have hb0 := (marketPrice_eq_zero_iff_forall_eq_zero hb j).mp hp0.symm
    simp [hb0]
  · have hp'_pos : 0 < marketPrice b' j := marketPrice_pos_of_support hb hb' hout hsupp hp_pos
    have hr_pos : 0 < marketPrice b j / marketPrice b' j := div_pos hp_pos hp'_pos
    have hθ_nn : 0 ≤ ∑ k ∈ Finset.univ \ v, b' k j := Finset.sum_nonneg fun k _ ↦ hb' k j
    suffices 0 ≤ (∑ i ∈ v, b i j * Real.log (b i j / b' i j)) -
        marketPrice b j * Real.log (marketPrice b j / marketPrice b' j) by linarith
    rw [good_bidKL_sub_priceKL_decomp hb hb' hout hsupp hp_pos]
    refine add_nonneg (scaled_kl_term_nonneg hθ_nn hθ_nn (fun h ↦ h) hr_pos) ?_
    exact Finset.sum_nonneg fun i hi ↦
      scaled_kl_term_nonneg (hb i j) (hb' i j) (hsupp i hi j) hr_pos

/-- Unconditional price-to-bid KL contraction: for any subset `v` of buyers and nonnegative bid
profiles `b, b'` agreeing outside `v` with support domination on `v`,
`InformationTheory.discreteKLDiv (marketPrice b) (marketPrice b') ≤ bidKLDiv v b b'`. -/
theorem priceKL_le_bidKLDiv {v : Finset B} {b b' : B → G → ℝ}
    (hb : ∀ i j, 0 ≤ b i j) (hb' : ∀ i j, 0 ≤ b' i j) (hout : ∀ i ∉ v, b i = b' i)
    (hsupp : ∀ i ∈ v, ∀ j, 0 < b i j → 0 < b' i j) :
    InformationTheory.discreteKLDiv (marketPrice b) (marketPrice b') ≤ bidKLDiv v b b' := by
  rw [InformationTheory.discreteKLDiv_eq_sum, bidKLDiv_def, Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ ↦ good_priceKL_le_bidKL hb hb' hout hsupp j

/-- Specialization of `priceKL_le_bidKLDiv` to feasible bid profiles in `bidProfileSet M`. -/
theorem priceKL_le_bidKLDiv_of_mem_bidProfileSet (M : LinearFisherMarket B G) {v : Finset B}
    {b b' : B → G → ℝ} (hb : b ∈ bidProfileSet M) (hb' : b' ∈ bidProfileSet M)
    (hout : ∀ i ∉ v, b i = b' i) (hsupp : ∀ i ∈ v, ∀ j, 0 < b i j → 0 < b' i j) :
    InformationTheory.discreteKLDiv (marketPrice b) (marketPrice b') ≤ bidKLDiv v b b' :=
  priceKL_le_bidKLDiv (fun i j ↦ (mem_bidProfileSet_iff.mp hb i).1 j)
    (fun i j ↦ (mem_bidProfileSet_iff.mp hb' i).1 j) hout hsupp

/-- Exact necessary and sufficient condition for equality in `priceKL_le_bidKLDiv`: equality holds
if and only if `b` and `b'` agree on `v` for every good with positive outside-`v` bid sum and are
column-proportional to market prices across `v` on all goods. -/
theorem priceKL_eq_bidKLDiv_iff [DecidableEq B] {v : Finset B} {b b' : B → G → ℝ}
    (hb : ∀ i j, 0 ≤ b i j) (hb' : ∀ i j, 0 ≤ b' i j) (hout : ∀ i ∉ v, b i = b' i)
    (hsupp : ∀ i ∈ v, ∀ j, 0 < b i j → 0 < b' i j) :
    InformationTheory.discreteKLDiv (marketPrice b) (marketPrice b') = bidKLDiv v b b' ↔
      (∀ j, 0 < ∑ k ∈ Finset.univ \ v, b' k j → ∀ i ∈ v, b i j = b' i j) ∧
        (∀ i ∈ v, ∀ j, b i j * marketPrice b' j = b' i j * marketPrice b j) := by
  have hdiff_nn : ∀ j, 0 ≤ (∑ i ∈ v, b i j * Real.log (b i j / b' i j)) -
      marketPrice b j * Real.log (marketPrice b j / marketPrice b' j) :=
    fun j ↦ sub_nonneg.mpr (good_priceKL_le_bidKL hb hb' hout hsupp j)
  have hsum_zero :
      InformationTheory.discreteKLDiv (marketPrice b) (marketPrice b') = bidKLDiv v b b' ↔
      ∀ j, (∑ i ∈ v, b i j * Real.log (b i j / b' i j)) -
        marketPrice b j * Real.log (marketPrice b j / marketPrice b' j) = 0 := by
    calc
      InformationTheory.discreteKLDiv (marketPrice b) (marketPrice b') = bidKLDiv v b b' ↔
          ∑ j, ((∑ i ∈ v, b i j * Real.log (b i j / b' i j)) -
            marketPrice b j * Real.log (marketPrice b j / marketPrice b' j)) = 0 := by
        rw [InformationTheory.discreteKLDiv_eq_sum, bidKLDiv_def, Finset.sum_comm,
          Finset.sum_sub_distrib]
        constructor <;> intro h <;> linarith
      _ ↔ ∀ j, (∑ i ∈ v, b i j * Real.log (b i j / b' i j)) -
            marketPrice b j * Real.log (marketPrice b j / marketPrice b' j) = 0 := by
        rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hdiff_nn j]
        exact ⟨fun h j ↦ h j (Finset.mem_univ j), fun h j _ ↦ h j⟩
  rw [hsum_zero]
  suffices hgood : ∀ j,
      ((∑ i ∈ v, b i j * Real.log (b i j / b' i j)) -
        marketPrice b j * Real.log (marketPrice b j / marketPrice b' j) = 0) ↔
      (0 < ∑ k ∈ Finset.univ \ v, b' k j → ∀ i ∈ v, b i j = b' i j) ∧
        (∀ i ∈ v, b i j * marketPrice b' j = b' i j * marketPrice b j) by
    simp only [hgood, forall_and]
    exact and_congr Iff.rfl ⟨fun h i hi j ↦ h j i hi, fun h j i hi ↦ h i hi j⟩
  intro j
  set θ := ∑ k ∈ Finset.univ \ v, b' k j
  have hp_nn : 0 ≤ marketPrice b j := Finset.sum_nonneg fun i _ ↦ hb i j
  rcases hp_nn.eq_or_lt with hp0 | hp_pos
  · have hb0 := (marketPrice_eq_zero_iff_forall_eq_zero hb j).mp hp0.symm
    have hθ0 : θ = 0 := by
      have hp_split := marketPrice_split_subset v hout j
      have hB_nn : 0 ≤ ∑ i ∈ v, b i j := Finset.sum_nonneg fun i _ ↦ hb i j
      have hθ_nn : 0 ≤ θ := Finset.sum_nonneg fun k _ ↦ hb' k j
      linarith
    simp [hb0, hθ0]
  · have hp'_pos : 0 < marketPrice b' j := marketPrice_pos_of_support hb hb' hout hsupp hp_pos
    set r := marketPrice b j / marketPrice b' j
    have hr_pos : 0 < r := div_pos hp_pos hp'_pos
    have hθ_nn : 0 ≤ θ := Finset.sum_nonneg fun k _ ↦ hb' k j
    rw [good_bidKL_sub_priceKL_decomp hb hb' hout hsupp hp_pos]
    dsimp only
    rw [add_eq_zero_iff_of_nonneg (scaled_kl_term_nonneg hθ_nn hθ_nn (fun h ↦ h) hr_pos)
      (Finset.sum_nonneg fun i hi ↦
        scaled_kl_term_nonneg (hb i j) (hb' i j) (hsupp i hi j) hr_pos),
      scaled_kl_term_eq_zero_iff hθ_nn (fun h ↦ h) hr_pos,
      Finset.sum_eq_zero_iff_of_nonneg (fun i hi ↦
        scaled_kl_term_nonneg (hb i j) (hb' i j) (hsupp i hi j) hr_pos)]
    have hprop_iff : (∀ i ∈ v,
        b i j * Real.log (b i j / b' i j) - b i j * Real.log r + b' i j * r - b i j = 0) ↔
        ∀ i ∈ v, b i j * marketPrice b' j = b' i j * marketPrice b j := by
      refine forall₂_congr fun i hi ↦ ?_
      rw [scaled_kl_term_eq_zero_iff (hb i j) (hsupp i hi j) hr_pos]
      dsimp only [r]
      rw [mul_div_assoc', eq_div_iff hp'_pos.ne']
    rw [hprop_iff]
    refine ⟨fun ⟨hθr, hprop⟩ ↦ ⟨fun hθ_pos i hi ↦ ?_, hprop⟩, fun ⟨hagree, hprop⟩ ↦ ⟨?_, hprop⟩⟩
    · have hr1 : r = 1 := mul_left_cancel₀ hθ_pos.ne' (by linarith)
      have hp_eq : marketPrice b j = marketPrice b' j := (div_eq_one_iff_eq hp'_pos.ne').mp hr1
      have h := hprop i hi
      rw [hp_eq] at h
      exact mul_right_cancel₀ hp'_pos.ne' h
    · rcases hθ_nn.eq_or_lt with hθ0 | hθ_pos
      · simp [← hθ0]
      · have hp_eq : marketPrice b j = marketPrice b' j := by
          rw [marketPrice_split_subset v hout j,
            marketPrice_split_subset v (b := b') (b' := b') (fun _ _ ↦ rfl) j]
          congr 1
          exact Finset.sum_congr rfl fun i hi ↦ hagree hθ_pos i hi
        dsimp only [r]
        rw [hp_eq, div_self hp'_pos.ne', mul_one]

/-- When every good on which `b` and `b'` differ in `v` carries strictly positive bid sum outside
`v`, price KL divergence equals subset bid KL divergence if and only if `b = b'`. -/
theorem priceKL_eq_bidKLDiv_iff_eq_of_pos_outside [DecidableEq B] {v : Finset B}
    {b b' : B → G → ℝ} (hb : ∀ i j, 0 ≤ b i j) (hb' : ∀ i j, 0 ≤ b' i j)
    (hout : ∀ i ∉ v, b i = b' i) (hsupp : ∀ i ∈ v, ∀ j, 0 < b i j → 0 < b' i j)
    (hpos_out : ∀ j, (∃ i ∈ v, b i j ≠ b' i j) → 0 < ∑ k ∈ Finset.univ \ v, b' k j) :
    InformationTheory.discreteKLDiv (marketPrice b) (marketPrice b') = bidKLDiv v b b' ↔
      b = b' := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp⟩
  obtain ⟨hagree, _⟩ := (priceKL_eq_bidKLDiv_iff hb hb' hout hsupp).mp heq
  ext i j
  by_cases hi : i ∈ v
  · by_contra hne
    exact hne (hagree j (hpos_out j ⟨i, hi, hne⟩) i hi)
  · exact congrFun (hout i hi) j

/-- Single-player specialization of `priceKL_eq_bidKLDiv_iff_eq_of_pos_outside` using `prePrice`. -/
theorem priceKL_eq_discreteKLDiv_iff_eq_of_prePrice_pos [DecidableEq B] {i : B}
    {b b' : B → G → ℝ} (hb : ∀ k j, 0 ≤ b k j) (hb' : ∀ k j, 0 ≤ b' k j)
    (hout : ∀ k ≠ i, b k = b' k) (hsupp : ∀ j, 0 < b i j → 0 < b' i j)
    (hpre : ∀ j, b i j ≠ b' i j → 0 < prePrice i b' j) :
    InformationTheory.discreteKLDiv (marketPrice b) (marketPrice b') =
        InformationTheory.discreteKLDiv (b i) (b' i) ↔
      b = b' := by
  rw [← bidKLDiv_singleton i b b']
  refine priceKL_eq_bidKLDiv_iff_eq_of_pos_outside hb hb'
    (fun k hk ↦ hout k (Finset.notMem_singleton.mp hk))
    (fun k hk j hpos ↦
      (Finset.mem_singleton.mp hk) ▸ hsupp j ((Finset.mem_singleton.mp hk) ▸ hpos))
    fun j ⟨k, hk, hne⟩ ↦ ?_
  rw [Finset.mem_singleton.mp hk] at hne
  have hsdiff : Finset.univ \ ({i} : Finset B) = Finset.univ.erase i := by
    ext k
    simp [and_comm]
  rw [hsdiff, ← prePrice_def]
  exact hpre j hne

/-- Whenever `InformationTheory.discreteKLDiv (marketPrice b) (marketPrice b') = bidKLDiv v b b'`
and `marketPrice b = marketPrice b'`, the bid profiles themselves must coincide (`b = b'`). -/
theorem eq_of_priceKL_eq_bidKLDiv_of_marketPrice_eq {v : Finset B} {b b' : B → G → ℝ}
    (hb : ∀ i j, 0 ≤ b i j) (hb' : ∀ i j, 0 ≤ b' i j) (hout : ∀ i ∉ v, b i = b' i)
    (hsupp : ∀ i ∈ v, ∀ j, 0 < b i j → 0 < b' i j)
    (heq : InformationTheory.discreteKLDiv (marketPrice b) (marketPrice b') = bidKLDiv v b b')
    (hp : marketPrice b = marketPrice b') :
    b = b' := by
  classical
  obtain ⟨_, hprop⟩ := (priceKL_eq_bidKLDiv_iff hb hb' hout hsupp).mp heq
  ext i j
  by_cases hi : i ∈ v
  · have hp_nn : 0 ≤ marketPrice b' j := Finset.sum_nonneg fun k _ ↦ hb' k j
    rcases hp_nn.eq_or_lt with hp0 | hp_pos
    · have hb'0 := (marketPrice_eq_zero_iff_forall_eq_zero hb' j).mp hp0.symm i
      have hb0 := (marketPrice_eq_zero_iff_forall_eq_zero hb j).mp (hp ▸ hp0.symm) i
      rw [hb0, hb'0]
    · have h := hprop i hi j
      rw [hp] at h
      exact mul_right_cancel₀ hp_pos.ne' h
  · exact congrFun (hout i hi) j

/-! ### 4. Support Invariance and Unique Maximization of Subset PRD Updates -/

/-- On `effectiveBidProfileSet M`, `prdPlayerBid M b i j` has the exact same strict support as
`b i j`. -/
theorem prdPlayerBid_pos_iff (M : LinearFisherMarket B G) {b : B → G → ℝ}
    (hb : b ∈ effectiveBidProfileSet M) (i : B) (j : G) :
    0 < prdPlayerBid M b i j ↔ 0 < b i j := by
  have hbi := mem_effectiveBidProfileSet_iff.mp hb i
  have hb_nn : ∀ k l, 0 ≤ b k l := fun k l ↦ (mem_effectiveBidProfileSet_iff.mp hb k).1 l
  have hu : 0 < buyerUtility M b i := buyerUtility_pos_of_mem_effectiveBidProfileSet M hb i
  rw [prdPlayerBid_def, tradingPostAlloc_def]
  split_ifs with hbij
  · simp only [hbij, iff_true]
    have ha : 0 < M.val i j := lt_of_le_of_ne (M.val_nonneg i j)
      (fun ha0 ↦ hbij.ne' (hbi.2.2 j ha0.symm))
    have hp : 0 < marketPrice b j :=
      hbij.trans_le (Finset.single_le_sum (fun k _ ↦ hb_nn k j) (Finset.mem_univ i))
    exact div_pos (mul_pos (M.budget_pos i) (mul_pos ha (div_pos hbij hp))) hu
  · simp [hbij]

theorem prdPlayerBid_eq_zero_iff (M : LinearFisherMarket B G) {b : B → G → ℝ}
    (hb : b ∈ effectiveBidProfileSet M) (i : B) (j : G) :
    prdPlayerBid M b i j = 0 ↔ b i j = 0 := by
  have hb_nn := (mem_effectiveBidProfileSet_iff.mp hb i).1 j
  have hq_nn := (prdPlayerBid_mem_effectiveBidSet M hb i).1 j
  rw [← not_iff_not]
  exact ⟨fun hq ↦ ((prdPlayerBid_pos_iff M hb i j).mp (lt_of_le_of_ne hq_nn (Ne.symm hq))).ne',
    fun hbij ↦ ((prdPlayerBid_pos_iff M hb i j).mpr (lt_of_le_of_ne hb_nn (Ne.symm hbij))).ne'⟩

/-- On `effectiveBidProfileSet M`, `prdStep M v b` preserves the exact strict bid support of `b`. -/
theorem prdStep_pos_iff (M : LinearFisherMarket B G) [DecidableEq B] (v : Finset B)
    {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) (i : B) (j : G) :
    0 < prdStep M v b i j ↔ 0 < b i j := by
  by_cases hi : i ∈ v
  · rw [prdStep_apply_mem M hi]
    exact prdPlayerBid_pos_iff M hb i j
  · rw [prdStep_apply_notMem M hi]

/-- On `effectiveBidProfileSet M`, `prdStep M v b` preserves the exact set of positively priced
goods. -/
theorem marketPrice_prdStep_pos_iff (M : LinearFisherMarket B G) [DecidableEq B] (v : Finset B)
    {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) (j : G) :
    0 < marketPrice (prdStep M v b) j ↔ 0 < marketPrice b j := by
  have hb_nn : ∀ i l, 0 ≤ b i l := fun i l ↦ (mem_effectiveBidProfileSet_iff.mp hb i).1 l
  have hq := prdStep_mem_effectiveBidProfileSet M (v := v) hb
  have hq_nn : ∀ i l, 0 ≤ prdStep M v b i l :=
    fun i l ↦ (mem_effectiveBidProfileSet_iff.mp hq i).1 l
  simp only [marketPrice_apply, Finset.sum_pos_iff_of_nonneg (fun i _ ↦ hq_nn i j),
    Finset.sum_pos_iff_of_nonneg (fun i _ ↦ hb_nn i j)]
  exact exists_congr fun i ↦ and_congr_right fun _ ↦ prdStep_pos_iff M v hb i j

/-- Exact variational identity for subset proportional response updates: relative to
`prdStep M v b'`, the objective `potentialLinearApprox M v b b' - bidKLDiv v b b'` differs by
`- bidKLDiv v b (prdStep M v b')` across all `b ∈ effectiveBidProfileSet M` supported within the
bid support of `b'` on `v`. -/
theorem linearApprox_sub_bidKLDiv_sub_prdStep (M : LinearFisherMarket B G) [DecidableEq B]
    (v : Finset B) {b b' : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M)
    (hb' : b' ∈ effectiveBidProfileSet M)
    (hsupp : ∀ i ∈ v, ∀ j, 0 < b i j → 0 < b' i j) :
    (potentialLinearApprox M v b b' - bidKLDiv v b b') -
        (potentialLinearApprox M v (prdStep M v b') b' - bidKLDiv v (prdStep M v b') b') =
      - bidKLDiv v b (prdStep M v b') := by
  set q := prdStep M v b'
  have hq : q ∈ effectiveBidProfileSet M := prdStep_mem_effectiveBidProfileSet M hb'
  have hb_nn : ∀ i j, 0 ≤ b i j := fun i j ↦ (mem_effectiveBidProfileSet_iff.mp hb i).1 j
  have hb'_nn : ∀ i j, 0 ≤ b' i j := fun i j ↦ (mem_effectiveBidProfileSet_iff.mp hb' i).1 j
  suffices hrow : ∀ i ∈ v,
      (∑ j, (Real.log (M.val i j / marketPrice b' j) * (b i j - b' i j) -
          b i j * Real.log (b i j / b' i j))) -
        (∑ j, (Real.log (M.val i j / marketPrice b' j) * (q i j - b' i j) -
          q i j * Real.log (q i j / b' i j))) =
      -(∑ j, b i j * Real.log (b i j / q i j)) by
    rw [potentialLinearApprox_def, potentialLinearApprox_def, bidKLDiv_def, bidKLDiv_def,
      bidKLDiv_def]
    have hsum := Finset.sum_congr rfl hrow
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hsum
    linarith
  intro i hi
  have hqi_eq : q i = prdPlayerBid M b' i := prdStep_apply_mem M hi
  have hu' : 0 < buyerUtility M b' i := buyerUtility_pos_of_mem_effectiveBidProfileSet M hb' i
  have hBi : 0 < M.budget i := M.budget_pos i
  set c := buyerUtility M b' i / M.budget i
  have hc_pos : 0 < c := div_pos hu' hBi
  have hbud_b : ∑ j, b i j = M.budget i := (mem_effectiveBidProfileSet_iff.mp hb i).2.1
  have hbud_q : ∑ j, q i j = M.budget i := (mem_effectiveBidProfileSet_iff.mp hq i).2.1
  have hterm : ∀ j,
      (Real.log (M.val i j / marketPrice b' j) * (b i j - b' i j) -
          b i j * Real.log (b i j / b' i j)) -
        (Real.log (M.val i j / marketPrice b' j) * (q i j - b' i j) -
          q i j * Real.log (q i j / b' i j)) =
      (b i j - q i j) * Real.log c - b i j * Real.log (b i j / q i j) := by
    intro j
    rcases (hb'_nn i j).eq_or_lt with hb'0 | hb'_pos
    · have hbij0 : b i j = 0 :=
        le_antisymm (not_lt.mp fun hpos ↦ (hsupp i hi j hpos).ne hb'0) (hb_nn i j)
      have hqij0 : q i j = 0 := by
        rw [hqi_eq]
        exact (prdPlayerBid_eq_zero_iff M hb' i j).mpr hb'0.symm
      simp [hbij0, hqij0]
    · have ha_pos : 0 < M.val i j := lt_of_le_of_ne (M.val_nonneg i j)
        (fun ha0 ↦ hb'_pos.ne' ((mem_effectiveBidProfileSet_iff.mp hb' i).2.2 j ha0.symm))
      have hp'_pos : 0 < marketPrice b' j :=
        hb'_pos.trans_le (Finset.single_le_sum (fun k _ ↦ hb'_nn k j) (Finset.mem_univ i))
      have hqij_pos : 0 < q i j := (prdStep_pos_iff M v hb' i j).mpr hb'_pos
      have hq_formula : q i j / b' i j = (M.val i j / marketPrice b' j) / c := by
        rw [hqi_eq, prdPlayerBid_def, tradingPostAlloc_def,
          ite_eq_left_iff.mpr (fun h ↦ absurd hb'_pos h)]
        dsimp [c]
        have := hb'_pos.ne'; have := hp'_pos.ne'; have := hu'.ne'; have := hBi.ne'
        field_simp
      have hq_log : Real.log (q i j / b' i j) =
          Real.log (M.val i j / marketPrice b' j) - Real.log c := by
        rw [hq_formula, Real.log_div (div_pos ha_pos hp'_pos).ne' hc_pos.ne']
      rcases (hb_nn i j).eq_or_lt with hbij0 | hbij_pos
      · rw [← hbij0, hq_log]
        ring
      · have hb_log : Real.log (b i j / b' i j) =
            Real.log (b i j / q i j) + Real.log (M.val i j / marketPrice b' j) - Real.log c := by
          have hmul : b i j / b' i j = (b i j / q i j) * (q i j / b' i j) := by
            have := hqij_pos.ne'; have := hb'_pos.ne'
            field_simp
          rw [hmul, Real.log_mul (div_pos hbij_pos hqij_pos).ne' (div_pos hqij_pos hb'_pos).ne',
            hq_log]
          ring
        rw [hq_log, hb_log]
        ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib,
    ← Finset.sum_mul, Finset.sum_sub_distrib, hbud_b, hbud_q, sub_self, zero_mul, zero_sub]

/-- Subset proportional response `prdStep M v b'` is the unique maximizer of
`b ↦ potentialLinearApprox M v b b' - bidKLDiv v b b'` over all `b ∈ effectiveBidProfileSet M`
agreeing with `b'` outside `v` and supported within `b'` on `v`. -/
theorem prdStep_isUniqueMax_linearApprox_sub_bidKLDiv (M : LinearFisherMarket B G) [DecidableEq B]
    (v : Finset B) {b b' : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M)
    (hb' : b' ∈ effectiveBidProfileSet M) (hout : ∀ i ∉ v, b i = b' i)
    (hsupp : ∀ i ∈ v, ∀ j, 0 < b i j → 0 < b' i j) :
    (potentialLinearApprox M v b b' - bidKLDiv v b b' ≤
        potentialLinearApprox M v (prdStep M v b') b' - bidKLDiv v (prdStep M v b') b') ∧
      (potentialLinearApprox M v b b' - bidKLDiv v b b' =
          potentialLinearApprox M v (prdStep M v b') b' - bidKLDiv v (prdStep M v b') b' ↔
        b = prdStep M v b') := by
  set q := prdStep M v b'
  have hq : q ∈ effectiveBidProfileSet M := prdStep_mem_effectiveBidProfileSet M hb'
  have hb_nn : ∀ i ∈ v, ∀ j, 0 ≤ b i j := fun i _ j ↦ (mem_effectiveBidProfileSet_iff.mp hb i).1 j
  have hq_nn : ∀ i ∈ v, ∀ j, 0 ≤ q i j := fun i _ j ↦ (mem_effectiveBidProfileSet_iff.mp hq i).1 j
  have hb_q_supp : ∀ i ∈ v, ∀ j, 0 < b i j → 0 < q i j :=
    fun i hi j hpos ↦ (prdStep_pos_iff M v hb' i j).mpr (hsupp i hi j hpos)
  have hsum_eq : ∀ i ∈ v, ∑ j, b i j = ∑ j, q i j := fun i _ ↦ by
    rw [(mem_effectiveBidProfileSet_iff.mp hb i).2.1, (mem_effectiveBidProfileSet_iff.mp hq i).2.1]
  have hout_q : ∀ i ∉ v, b i = q i := fun i hi ↦ (hout i hi).trans (prdStep_apply_notMem M hi).symm
  have hdiff := linearApprox_sub_bidKLDiv_sub_prdStep M v hb hb' hsupp
  have hkl_nn := bidKLDiv_nonneg hb_nn hq_nn hb_q_supp hsum_eq
  rw [← bidKLDiv_eq_zero_iff_eq hb_nn hq_nn hb_q_supp hsum_eq hout_q]
  exact ⟨by linarith, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

/-- When `b'` places strictly positive bids on all positively valued goods of buyers in `v`,
`prdStep M v b'` uniquely maximizes `potentialLinearApprox M v b b' - bidKLDiv v b b'` over the
full slice `{b ∈ effectiveBidProfileSet M | ∀ i ∉ v, b i = b' i}`. -/
theorem prdStep_isUniqueMax_on_effectiveBidProfileSet (M : LinearFisherMarket B G) [DecidableEq B]
    (v : Finset B) {b b' : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M)
    (hb' : b' ∈ effectiveBidProfileSet M) (hout : ∀ i ∉ v, b i = b' i)
    (hb'_pos : ∀ i ∈ v, ∀ j, 0 < M.val i j → 0 < b' i j) :
    (potentialLinearApprox M v b b' - bidKLDiv v b b' ≤
        potentialLinearApprox M v (prdStep M v b') b' - bidKLDiv v (prdStep M v b') b') ∧
      (potentialLinearApprox M v b b' - bidKLDiv v b b' =
          potentialLinearApprox M v (prdStep M v b') b' - bidKLDiv v (prdStep M v b') b' ↔
        b = prdStep M v b') := by
  refine prdStep_isUniqueMax_linearApprox_sub_bidKLDiv M v hb hb' hout fun i hi j hbij ↦ ?_
  have ha_pos : 0 < M.val i j := lt_of_le_of_ne (M.val_nonneg i j)
    (fun ha0 ↦ hbij.ne' ((mem_effectiveBidProfileSet_iff.mp hb i).2.2 j ha0.symm))
  exact hb'_pos i hi j ha_pos

/-! ### 5. Potential Monotonicity of Subset PRD Steps and Fixed-Point Corollaries -/

/-- Exact potential gain formula for a subset proportional response step on
`effectiveBidProfileSet M`: `Φ(f_v(b)) - Φ(b)` decomposes into the nonnegative price-to-bid KL
contraction gap `D(f_v(b)_v ‖ b_v) - D(p(f_v(b)) ‖ p(b))` plus the nonnegative reverse bid KL
divergence `D(b_v ‖ f_v(b)_v)`. -/
theorem potentialPhi_prdStep_sub (M : LinearFisherMarket B G) [DecidableEq B] (v : Finset B)
    {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) :
    potentialPhi M (prdStep M v b) - potentialPhi M b =
      (bidKLDiv v (prdStep M v b) b -
        InformationTheory.discreteKLDiv (marketPrice (prdStep M v b)) (marketPrice b)) +
      bidKLDiv v b (prdStep M v b) := by
  set q := prdStep M v b
  have hq : q ∈ effectiveBidProfileSet M := prdStep_mem_effectiveBidProfileSet M hb
  have hout : ∀ i ∉ v, q i = b i := fun i hi ↦ prdStep_apply_notMem M hi
  have hp_supp : ∀ j, 0 < marketPrice q j → 0 < marketPrice b j :=
    fun j hpos ↦ (marketPrice_prdStep_pos_iff M v hb j).mp hpos
  have hphi_q := potentialPhi_eq_linearApprox_sub_priceKL M v hq hb hout hp_supp
  have hvar := linearApprox_sub_bidKLDiv_sub_prdStep M v hb hb (fun _ _ _ h ↦ h)
  rw [potentialLinearApprox_self, bidKLDiv_self, sub_zero] at hvar
  linarith

/-- Strict potential increase for non-stationary subset proportional response steps: for every
subset `v` of buyers and every `b ∈ effectiveBidProfileSet M`, if `prdStep M v b ≠ b`, then
`potentialPhi M b < potentialPhi M (prdStep M v b)`. -/
theorem potentialPhi_lt_prdStep (M : LinearFisherMarket B G) [DecidableEq B] (v : Finset B)
    {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) (hne : prdStep M v b ≠ b) :
    potentialPhi M b < potentialPhi M (prdStep M v b) := by
  set q := prdStep M v b
  have hq : q ∈ effectiveBidProfileSet M := prdStep_mem_effectiveBidProfileSet M hb
  have hb_nn : ∀ i j, 0 ≤ b i j := fun i j ↦ (mem_effectiveBidProfileSet_iff.mp hb i).1 j
  have hq_nn : ∀ i j, 0 ≤ q i j := fun i j ↦ (mem_effectiveBidProfileSet_iff.mp hq i).1 j
  have hsum_eq : ∀ i ∈ v, ∑ j, b i j = ∑ j, q i j := fun i _ ↦ by
    rw [(mem_effectiveBidProfileSet_iff.mp hb i).2.1, (mem_effectiveBidProfileSet_iff.mp hq i).2.1]
  have hgap1 :
      0 ≤ bidKLDiv v q b - InformationTheory.discreteKLDiv (marketPrice q) (marketPrice b) :=
    sub_nonneg.mpr (priceKL_le_bidKLDiv hq_nn hb_nn (fun i hi ↦ prdStep_apply_notMem M hi)
      (fun i _ j hpos ↦ (prdStep_pos_iff M v hb i j).mp hpos))
  have hgap2_nn : 0 ≤ bidKLDiv v b q :=
    bidKLDiv_nonneg (fun i _ ↦ hb_nn i) (fun i _ ↦ hq_nn i)
      (fun i _ j hpos ↦ (prdStep_pos_iff M v hb i j).mpr hpos) hsum_eq
  have hgap2_ne : bidKLDiv v b q ≠ 0 := fun h0 ↦ hne ((bidKLDiv_eq_zero_iff_eq
    (fun i _ ↦ hb_nn i) (fun i _ ↦ hq_nn i)
    (fun i _ j hpos ↦ (prdStep_pos_iff M v hb i j).mpr hpos) hsum_eq
    (fun i hi ↦ (prdStep_apply_notMem M hi).symm)).mp h0).symm
  have hgap2_pos : 0 < bidKLDiv v b q := lt_of_le_of_ne hgap2_nn hgap2_ne.symm
  linarith [potentialPhi_prdStep_sub M v hb]

/-- Any subset proportional response step weakly increases `potentialPhi` across all of
`effectiveBidProfileSet M` without extra positivity assumptions. -/
theorem potentialPhi_le_prdStep (M : LinearFisherMarket B G) [DecidableEq B] (v : Finset B)
    {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) :
    potentialPhi M b ≤ potentialPhi M (prdStep M v b) := by
  by_cases h : prdStep M v b = b
  · rw [h]
  · exact (potentialPhi_lt_prdStep M v hb h).le

/-- On `effectiveBidProfileSet M`, a subset PRD step leaves `potentialPhi` unchanged if and only if
it leaves the bid profile unchanged. -/
theorem potentialPhi_prdStep_eq_iff (M : LinearFisherMarket B G) [DecidableEq B] (v : Finset B)
    {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) :
    potentialPhi M (prdStep M v b) = potentialPhi M b ↔ prdStep M v b = b := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne
  exact (potentialPhi_lt_prdStep M v hb hne).ne' heq

/-- Under strictly positive valuations `0 < M.val i j`, strict potential increase holds on the full
bid profile set `bidProfileSet M`. -/
theorem potentialPhi_lt_prdStep_of_pos_val (M : LinearFisherMarket B G) [DecidableEq B]
    (hpos : ∀ i j, 0 < M.val i j) (v : Finset B) {b : B → G → ℝ} (hb : b ∈ bidProfileSet M)
    (hne : prdStep M v b ≠ b) :
    potentialPhi M b < potentialPhi M (prdStep M v b) := by
  have heff : b ∈ effectiveBidProfileSet M := mem_effectiveBidProfileSet_iff.mpr fun i ↦ by
    rw [effectiveBidSet_eq_bidSet_of_pos M hpos i]
    exact mem_bidProfileSet_iff.mp hb i
  exact potentialPhi_lt_prdStep M v heff hne

/-- Fixed-point decomposition of `prdStep`: a subset `v` is stationary under `prdStep M v` if and
only if every singleton `{i}` for `i ∈ v` is stationary. -/
theorem prdStep_eq_self_iff_forall_singleton (M : LinearFisherMarket B G) [DecidableEq B]
    (v : Finset B) (b : B → G → ℝ) :
    prdStep M v b = b ↔ ∀ i ∈ v, prdStep M {i} b = b := by
  refine ⟨fun hv i hi ↦ funext fun k ↦ ?_, fun hs ↦ funext fun i ↦ ?_⟩
  · by_cases hki : k = i
    · subst hki
      rw [prdStep_apply_mem M (Finset.mem_singleton_self k), ← prdStep_apply_mem M hi, hv]
    · exact prdStep_apply_notMem M (Finset.notMem_singleton.mpr hki)
  · by_cases hi : i ∈ v
    · rw [prdStep_apply_mem M hi, ← prdStep_apply_mem M (Finset.mem_singleton_self i), hs i hi]
    · exact prdStep_apply_notMem M hi

/-- A subset `v` fixes `b` under `prdStep` if and only if `v ⊆ stableSet M b`. -/
theorem prdStep_eq_self_iff_subset_stableSet (M : LinearFisherMarket B G) [DecidableEq B]
    (v : Finset B) (b : B → G → ℝ) :
    prdStep M v b = b ↔ v ⊆ stableSet M b := by
  rw [prdStep_eq_self_iff_forall_singleton, Finset.subset_iff]
  exact forall₂_congr fun i _ ↦ (mem_stableSet_iff M).symm

/-- For a single-player PRD step `v = {i}`, the change in buyer `i`'s associated utility
`associatedUtility` equals the change in `potentialPhi`. -/
theorem associatedUtility_prdStep_singleton_sub (M : LinearFisherMarket B G) [DecidableEq B]
    (i : B) (b : B → G → ℝ) :
    associatedUtility M (prdStep M {i} b) i - associatedUtility M b i =
      potentialPhi M (prdStep M {i} b) - potentialPhi M b := by
  have hdiff := sum_sub_outside_zero (v := ({i} : Finset B))
    (f := fun k ↦ ∑ j, prdStep M {i} b k j * Real.log (M.val k j))
    (g := fun k ↦ ∑ j, b k j * Real.log (M.val k j))
    fun k hk ↦ by rw [prdStep_apply_notMem M hk]
  rw [Finset.sum_singleton] at hdiff
  rw [associatedUtility_def, associatedUtility_def, potentialPhi_def, potentialPhi_def]
  linarith

/-- A non-stationary single-player PRD step strictly increases that player's associated utility
`associatedUtility`. -/
theorem associatedUtility_lt_prdStep_singleton (M : LinearFisherMarket B G) [DecidableEq B]
    {i : B} {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) (hne : prdStep M {i} b ≠ b) :
    associatedUtility M b i < associatedUtility M (prdStep M {i} b) i := by
  linarith [associatedUtility_prdStep_singleton_sub M i b, potentialPhi_lt_prdStep M {i} hb hne]

/-- Every iterate of `prdTrajectory` starting in `effectiveBidProfileSet M` stays in
`effectiveBidProfileSet M`. -/
theorem prdTrajectory_mem_effectiveBidProfileSet (M : LinearFisherMarket B G) [DecidableEq B]
    (A : ℕ → Finset B) {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M) (t : ℕ) :
    prdTrajectory M A b₀ t ∈ effectiveBidProfileSet M := by
  induction t with
  | zero => exact hb₀
  | succ t ih => exact prdStep_mem_effectiveBidProfileSet M ih

/-- Along any asynchronous PRD trajectory starting in `effectiveBidProfileSet M`, `potentialPhi`
is monotonically nondecreasing in time. -/
theorem monotone_potentialPhi_prdTrajectory (M : LinearFisherMarket B G) [DecidableEq B]
    (A : ℕ → Finset B) {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M) :
    Monotone (fun t ↦ potentialPhi M (prdTrajectory M A b₀ t)) :=
  monotone_nat_of_le_succ fun t ↦
    potentialPhi_le_prdStep M (A t) (prdTrajectory_mem_effectiveBidProfileSet M A hb₀ t)

end MarketSubsetAnalysis

end Papers.arxiv_2307_04108
