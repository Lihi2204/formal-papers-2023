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

public import Papers.arxiv_2304_08864.BalancedLikeExAnte
public import Papers.arxiv_2304_08864.Defs
import CslibFrontier.Probability.PMF
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Envy-Freeness Results and Refutation of Theorem 13

Formalization of all envy-freeness results (positive results, negative counterexamples, and the
refutation of Theorem 13) from
Sections 3.2.2 and 6 of *Online fair division with arbitrary entitlements* (`arXiv:2304.08864`,
`main.tex:470-505` and `main.tex:586-620`).

## Main results

* `Papers.arxiv_2304_08864.weightedLike_isExAnteWeightedEnvyFree` (Theorem 11, `main.tex:587`):
  Weighted LIKE is ex-ante weighted envy-free for all positive entitlements and nonnegative
  additive utilities.
* `Papers.arxiv_2304_08864.like_isExAnteEnvyFree` (Theorem 5, `main.tex:480`): LIKE is
  ex-ante envy-free.
* `Papers.arxiv_2304_08864.weightedBalancedLike_isExPostWEF1`,
  `weightedBalancedLike_exPost_weightedEnvy_le_inv`,
  `weightedBalancedLike_isExPostBoundedWeightedEnvyFree`, and
  `weightedBalancedLike_isExPostBoundedWeightedEnvyFree_one_of_one_le` (Theorem 12,
  `main.tex:604`): Weighted Balanced LIKE is ex-post `WEF1`, satisfies weighted envy bound
  `1 / w_j` (uniformly bounded independently of `m` for fixed `w`, and `≤ 1` when `w_j ≥ 1`),
  while `weightedBalancedLike_not_exPostBoundedWeightedEnvyFree_one` shows that the literal `+ 1`
  constant in the proof at `main.tex:609` fails when `w_j < 1`.
* `Papers.arxiv_2304_08864.balancedLike_isExPostEF1` &
  `balancedLike_exAnte_and_exPost_fair` (Theorem 6, `main.tex:484`): Balanced LIKE is both
  ex-ante envy-free and ex-post `EF1` (`1`-bounded envy-free).
* `Papers.arxiv_2304_08864.weightedLike_not_exPostBoundedWeightedEnvyFree` &
  `like_not_exPostBoundedEnvyFree` (Theorem 7, `main.tex:490`): LIKE and Weighted LIKE are not
  bounded envy-free ex-post even with `0/1` utilities.
* `Papers.arxiv_2304_08864.balancedLike_not_boundedEnvyFree_general` (Theorem 8,
  `main.tex:498`): Balanced LIKE is neither bounded envy-free ex-ante nor bounded envy-free
  ex-post with general nonnegative utilities.
* `Papers.arxiv_2304_08864.weightedBalancedLike_not_exAnteWeightedEnvyFree`,
  `weightedBalancedLike_not_exAnteWeightedEnvyFree_of_ne_one_item`,
  `weightedBalancedLike_not_exAnteWeightedEnvyFree_of_ne_two_items`,
  `weightedBalancedLike_two_items_arbitrary_tiebreak_not_exAnteWeightedEnvyFree`, and
  `weightedBalancedLike_not_exAnteUnweightedEnvyFree` (refutation of Theorem 13,
  `main.tex:612`): Weighted Balanced LIKE is **not** ex-ante weighted envy-free for any distinct
  positive entitlements `w_0 ≠ w_1` (on `m = 1` under uniform tie-breaking, and on `m = 2`
  deterministically under any tie-breaking rule whatsoever), nor ex-ante unweighted envy-free
  (on `m = 3`). It does satisfy ex-ante bounded weighted envy with additive bound `1 / w_j`
  (`weightedBalancedLike_exAnte_weightedEnvy_le_inv`).
-/

public section

namespace Papers.arxiv_2304_08864

open Cslib.GameTheory.FairDivision.Indivisible
open scoped BigOperators

/-! ### Part 1: Weighted LIKE and LIKE ex-ante envy-freeness (Theorems 11 and 5) -/

/-- **Theorem 11** (`main.tex:587-603`): The Weighted LIKE mechanism is ex-ante weighted
envy-free for arbitrary positive entitlements and general nonnegative additive utilities. -/
theorem weightedLike_isExAnteWeightedEnvyFree {n m : ℕ} (w : Entitlements n)
    (W : AdditiveValuation n m ℝ) :
    IsExAnteWeightedEnvyFree w (weightedLikePMF w (sincereBids W)) W := by
  rw [isExAnteWeightedEnvyFree_iff]
  intro i j
  rw [expectedUtility_weightedLike, expectedUtility_weightedLike, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hpos : 0 < W.weight i k
  · have hiB : i ∈ bidders (sincereBids W) k := (mem_bidders_sincereBids W k i).2 hpos
    have hBne : (bidders (sincereBids W) k).Nonempty := ⟨i, hiB⟩
    have htot : 0 < ∑ l ∈ bidders (sincereBids W) k, w.weight l := w.sum_weight_pos hBne
    have hwi : w.weight i ≠ 0 := w.weight_ne_zero i
    have hwj : w.weight j ≠ 0 := w.weight_ne_zero j
    have hrhs : (if i ∈ bidders (sincereBids W) k then
        w.weight i / ∑ l ∈ bidders (sincereBids W) k, w.weight l else 0) * W.weight i k /
          w.weight i = W.weight i k / ∑ l ∈ bidders (sincereBids W) k, w.weight l := by
      simp only [hiB, ↓reduceIte]
      field_simp [hwi, ne_of_gt htot]
    rw [hrhs]
    by_cases hjB : j ∈ bidders (sincereBids W) k
    · simp only [hjB, ↓reduceIte]
      have hlhs : w.weight j / (∑ l ∈ bidders (sincereBids W) k, w.weight l) * W.weight i k /
          w.weight j = W.weight i k / ∑ l ∈ bidders (sincereBids W) k, w.weight l := by
        field_simp [hwj, ne_of_gt htot]
      exact hlhs.le
    · simp only [hjB, ↓reduceIte, zero_mul, zero_div]
      exact div_nonneg (W.weight_nonneg i k) htot.le
  · have hzero : W.weight i k = 0 := IsZeroOneValuation.eq_zero_of_not_pos hpos
    simp [hzero]

/-- **Theorem 5** (`main.tex:480-482`): The equal-entitlement LIKE mechanism is ex-ante
envy-free (even with general nonnegative additive utilities). -/
theorem like_isExAnteEnvyFree {n m : ℕ} (W : AdditiveValuation n m ℝ) :
    IsExAnteEnvyFree (likePMF (sincereBids W)) W := by
  rw [likePMF_eq, ← isExAnteWeightedEnvyFree_equal_iff]
  exact weightedLike_isExAnteWeightedEnvyFree (Entitlements.equal n) W

/-! ### Part 2: Weighted Balanced LIKE ex-post WEF1 and bounded envy (Theorems 12 and 6) -/

/-- Support invariant for Weighted Balanced LIKE traces: at every round `k` where `tr k = some j`,
agent `j` belongs to `minLoadBidders` given the prefix counts before round `k`. -/
private theorem mem_minLoadBidders_of_mem_support_wbl {n : ℕ} (w : Entitlements n) :
    ∀ {m : ℕ} (bids : BidProfile n m) (tr : Trace n m),
      tr ∈ (weightedBalancedLikeTracePMF w bids).support →
      ∀ (k : Fin m) (j : Fin n), tr k = some j →
        ∃ hB : (bidders bids k).Nonempty,
          j ∈ minLoadBidders w
            (fun a ↦ (Finset.univ.filter fun r : Fin m ↦ r < k ∧ tr r = some a).card)
            (bidders bids k) hB
  | 0, _, _, _, k, _, _ => k.elim0
  | m + 1, bids, tr, hsupp, k, j, hkj => by
    rw [mem_support_weightedBalancedLikeTracePMF_succ] at hsupp
    obtain ⟨hinit_supp, hlast_supp⟩ := hsupp
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k hkj
    · intro hlast
      rw [hlast] at hlast_supp
      by_cases hB : (bidders bids (Fin.last m)).Nonempty
      · have hmin := (mem_support_weightedBalancedLikeStepPMF_some w (prefixCounts (Fin.init tr))
          (bidders bids (Fin.last m)) hB j).1 hlast_supp
        refine ⟨hB, ?_⟩
        have hcnt : prefixCounts (Fin.init tr) =
            fun a ↦
              (Finset.univ.filter fun r : Fin (m + 1) ↦ r < Fin.last m ∧ tr r = some a).card := by
          funext a
          rw [prefixCounts_eq_card_filter]
          refine Finset.card_bij (fun r _ ↦ r.castSucc)
            (fun r hr ↦ by
              have htr : Fin.init tr r = some a := (Finset.mem_filter.1 hr).2
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, r.castSucc_lt_last, htr⟩)
            (fun _ _ _ _ h ↦ Fin.castSucc_injective m h)
            (fun r hr ↦ by
              obtain ⟨_, hlt, htr⟩ := Finset.mem_filter.1 hr
              refine ⟨⟨r.val, hlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
              exact htr)
        rwa [← hcnt]
      · exfalso
        have hBe : bidders bids (Fin.last m) = ∅ := Finset.not_nonempty_iff_eq_empty.1 hB
        rw [hBe, weightedBalancedLikeStepPMF_empty, PMF.support_pure,
          Set.mem_singleton_iff] at hlast_supp
        cases hlast_supp
    · intro hk'
      obtain ⟨hB', hmin'⟩ := mem_minLoadBidders_of_mem_support_wbl w
        (fun a r ↦ bids a r.castSucc) (Fin.init tr) hinit_supp k' j hk'
      have hb_eq : bidders (fun a r ↦ bids a r.castSucc) k' = bidders bids k'.castSucc :=
        bidders_ext fun _ ↦ rfl
      have hcnt :
          (fun a ↦ (Finset.univ.filter fun r : Fin m ↦ r < k' ∧ Fin.init tr r = some a).card) =
          (fun a ↦ (Finset.univ.filter fun r : Fin (m + 1) ↦
            r < k'.castSucc ∧ tr r = some a).card) := by
        funext a
        refine Finset.card_bij (fun r _ ↦ r.castSucc)
          (fun r hr ↦ by
            obtain ⟨_, hlt, htr⟩ := Finset.mem_filter.1 hr
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.2 hlt, htr⟩)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective m h)
          (fun r hr ↦ by
            obtain ⟨_, hlt, htr⟩ := Finset.mem_filter.1 hr
            have hlt' : r.val < m := lt_trans hlt k'.isLt
            refine ⟨⟨r.val, hlt'⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, ?_⟩, Fin.ext rfl⟩
            exact htr)
      refine ⟨hb_eq ▸ hB', ?_⟩
      simpa only [hb_eq, hcnt] using hmin'

/-- Core ex-post `WEF1` proof on a single support trace of Weighted Balanced LIKE. -/
private theorem isWEF1_of_mem_support_wbl {n m : ℕ} (w : Entitlements n)
    (W : AdditiveValuation n m ℝ) (h01 : IsZeroOneValuation W)
    {tr : Trace n m} (htr : tr ∈ (weightedBalancedLikeTracePMF w (sincereBids W)).support) :
    IsWEF1 w W (traceToAllocation tr) := by
  rw [isWEF1_iff]
  intro i j
  -- First show `W.bundleVal i (A.bundle i) = (A.bundle i).card`
  have hself_val : W.bundleVal i ((traceToAllocation tr).bundle i) =
      (((traceToAllocation tr).bundle i).card : ℝ) := by
    rw [AdditiveValuation.bundleVal]
    have h1 : ∀ k ∈ (traceToAllocation tr).bundle i, W.weight i k = 1 := by
      intro k hk
      rw [mem_traceToAllocation_bundle] at hk
      obtain ⟨hB, hmin⟩ := mem_minLoadBidders_of_mem_support_wbl w (sincereBids W) tr htr k i hk
      have hiB : i ∈ bidders (sincereBids W) k := minLoadBidders_subset _ _ _ hB hmin
      exact h01.eq_one_of_pos ((mem_bidders_sincereBids W k i).1 hiB)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Let `S` be the subset of `A.bundle j` that agent `i` likes (`W.weight i k = 1`)
  let S := ((traceToAllocation tr).bundle j).filter fun k ↦ 0 < W.weight i k
  have hval_S : W.bundleVal i ((traceToAllocation tr).bundle j) = (S.card : ℝ) := by
    rw [AdditiveValuation.bundleVal, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hpos : 0 < W.weight i k
    · simp only [hpos, ↓reduceIte, Nat.cast_one]
      exact h01.eq_one_of_pos hpos
    · simp only [hpos, ↓reduceIte]
      exact IsZeroOneValuation.eq_zero_of_not_pos hpos
  by_cases hS : S.Nonempty
  · right
    let g := S.max' hS
    have hgS : g ∈ S := S.max'_mem hS
    have hgj : g ∈ (traceToAllocation tr).bundle j := (Finset.mem_filter.1 hgS).1
    have hgi_pos : 0 < W.weight i g := (Finset.mem_filter.1 hgS).2
    have hgi_one : W.weight i g = 1 := h01.eq_one_of_pos hgi_pos
    have htrg : tr g = some j := (mem_traceToAllocation_bundle tr j g).1 hgj
    obtain ⟨hB, hmin⟩ := mem_minLoadBidders_of_mem_support_wbl w (sincereBids W) tr htr g j htrg
    have hiB : i ∈ bidders (sincereBids W) g := (mem_bidders_sincereBids W g i).2 hgi_pos
    have hload := (mem_minLoadBidders_iff _ _ _ hB j).1 hmin |>.2 i hiB
    -- `S \ {g}` is contained in `{r | r < g ∧ tr r = some j}`
    have hsub_j : S \ {g} ⊆ Finset.univ.filter (fun r : Fin m ↦ r < g ∧ tr r = some j) := by
      intro r hr
      obtain ⟨hrS, hrg⟩ := Finset.mem_sdiff.1 hr
      have hr_le : r ≤ g := S.le_max' r hrS
      have hr_ne : r ≠ g := Finset.notMem_singleton.1 hrg
      have hr_lt : r < g := lt_of_le_of_ne hr_le hr_ne
      have hrj : tr r = some j :=
        (mem_traceToAllocation_bundle tr j r).1 (Finset.mem_filter.1 hrS).1
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hr_lt, hrj⟩
    have hsub_i : Finset.univ.filter (fun r : Fin m ↦ r < g ∧ tr r = some i) ⊆
        (traceToAllocation tr).bundle i := by
      intro r hr
      exact (mem_traceToAllocation_bundle tr i r).2 (Finset.mem_filter.1 hr).2.2
    have hcard_j : ((S \ {g}).card : ℝ) ≤
        ((Finset.univ.filter fun r : Fin m ↦ r < g ∧ tr r = some j).card : ℝ) :=
      Nat.cast_le.2 (Finset.card_le_card hsub_j)
    have hcard_i : ((Finset.univ.filter fun r : Fin m ↦ r < g ∧ tr r = some i).card : ℝ) ≤
        (((traceToAllocation tr).bundle i).card : ℝ) :=
      Nat.cast_le.2 (Finset.card_le_card hsub_i)
    have hval_sdiff :
        W.bundleVal i ((traceToAllocation tr).bundle j \ {g}) = ((S \ {g}).card : ℝ) := by
      have hadd := W.bundleVal_sdiff_singleton_add (i := i) hgj
      have hcard_sub : (S \ {g}).card + 1 = S.card := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hgS), Finset.card_singleton]
        have hpos : 1 ≤ S.card := Finset.card_pos.2 hS
        omega
      have hcast : ((S \ {g}).card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hcard_sub
      linarith
    refine ⟨g, hgj, ?_⟩
    rw [hval_sdiff, hself_val]
    calc
      ((S \ {g}).card : ℝ) / w.weight j
          ≤ ((Finset.univ.filter fun r : Fin m ↦ r < g ∧ tr r = some j).card : ℝ) / w.weight j :=
        div_le_div_of_nonneg_right hcard_j (w.weight_nonneg j)
      _ ≤ ((Finset.univ.filter fun r : Fin m ↦ r < g ∧ tr r = some i).card : ℝ) / w.weight i :=
        hload
      _ ≤ (((traceToAllocation tr).bundle i).card : ℝ) / w.weight i :=
        div_le_div_of_nonneg_right hcard_i (w.weight_nonneg i)
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [hval_S, hS, Finset.card_empty, Nat.cast_zero, zero_div]
    exact div_nonneg (W.bundleVal_nonneg i _) (w.weight_nonneg i)

/-- **Theorem 12 (WEF1 form)** (`main.tex:604-610`): The Weighted Balanced LIKE mechanism is
ex-post weighted envy-free up to one item (`WEF1`) for all positive entitlements and `0/1`
utilities. -/
theorem weightedBalancedLike_isExPostWEF1 {n m : ℕ} (w : Entitlements n)
    (W : AdditiveValuation n m ℝ) (h01 : IsZeroOneValuation W) :
    IsExPostWEF1 w (weightedBalancedLikePMF w (sincereBids W)) W := by
  rw [isExPostWEF1_iff]
  intro A hA
  rw [weightedBalancedLikePMF_eq_map, PMF.support_map] at hA
  obtain ⟨tr, htr, rfl⟩ := hA
  exact isWEF1_of_mem_support_wbl w W h01 htr

/-- **Theorem 12 (sharp additive bound)** (`main.tex:604-610`): For every allocation `A` in the
support of Weighted Balanced LIKE under `0/1` utilities and arbitrary positive entitlements `w`,
`u_i(A_j) / w_j ≤ u_i(A_i) / w_i + 1 / w_j`. -/
theorem weightedBalancedLike_exPost_weightedEnvy_le_inv {n m : ℕ} (w : Entitlements n)
    (W : AdditiveValuation n m ℝ) (h01 : IsZeroOneValuation W)
    {A : BundleAllocation n m} (hA : A ∈ (weightedBalancedLikePMF w (sincereBids W)).support)
    (i j : Fin n) :
    W.bundleVal i (A.bundle j) / w.weight j ≤
      W.bundleVal i (A.bundle i) / w.weight i + 1 / w.weight j := by
  have hwef1 := (isWEF1_iff _ _ _).1
    ((isExPostWEF1_iff _ _ _).1 (weightedBalancedLike_isExPostWEF1 w W h01) A hA) i j
  rcases hwef1 with hle | ⟨g, hg, hle⟩
  · have hpos : 0 ≤ 1 / w.weight j := div_nonneg zero_le_one (w.weight_nonneg j)
    linarith
  · have hadd := W.bundleVal_sdiff_singleton_add (i := i) hg
    have hg_le : W.weight i g ≤ 1 := by
      rcases (isZeroOneValuation_iff W).1 h01 i g with h0 | h1 <;> linarith
    have hstep : W.bundleVal i (A.bundle j) ≤ W.bundleVal i (A.bundle j \ {g}) + 1 := by linarith
    calc
      W.bundleVal i (A.bundle j) / w.weight j
          ≤ (W.bundleVal i (A.bundle j \ {g}) + 1) / w.weight j :=
        div_le_div_of_nonneg_right hstep (w.weight_nonneg j)
      _ = W.bundleVal i (A.bundle j \ {g}) / w.weight j + 1 / w.weight j := add_div _ _ _
      _ ≤ W.bundleVal i (A.bundle i) / w.weight i + 1 / w.weight j := by linarith

/-- **Theorem 12 (uniform `m`-independent bounded envy ex-post)** (`main.tex:604-606`): For any
fixed entitlement profile `w : Entitlements n`, there exists a constant `B : ℝ` (independent of
the number of items `m` and the `0/1` valuation profile `W`) such that Weighted Balanced LIKE
has ex-post weighted envy at most `B`. -/
theorem weightedBalancedLike_isExPostBoundedWeightedEnvyFree {n : ℕ} (w : Entitlements n) :
    ∃ B : ℝ, ∀ (m : ℕ) (W : AdditiveValuation n m ℝ), IsZeroOneValuation W →
      IsExPostBoundedWeightedEnvyFree w (weightedBalancedLikePMF w (sincereBids W)) W B := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, fun m W _ ↦ (isExPostBoundedWeightedEnvyFree_iff _ _ _ _).2 fun A _ ↦
      (isBoundedWeightedEnvyFree_iff _ _ _ _).2 fun i ↦ i.elim0⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    let B := (Finset.univ.image fun j : Fin n ↦ 1 / w.weight j).max' (hne.image _)
    refine ⟨B, fun m W h01 ↦ (isExPostBoundedWeightedEnvyFree_iff _ _ _ _).2 fun A hA ↦
      (isBoundedWeightedEnvyFree_iff _ _ _ _).2 fun i j ↦ ?_⟩
    have hle := weightedBalancedLike_exPost_weightedEnvy_le_inv w W h01 hA i j
    have hB : 1 / w.weight j ≤ B :=
      Finset.le_max' (Finset.univ.image fun j : Fin n ↦ 1 / w.weight j) (1 / w.weight j)
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    linarith

/-- **Theorem 12 (`+ 1` bound under `1 ≤ w_j`)** (`main.tex:609`): When every entitlement satisfies
`1 ≤ w_j`, Weighted Balanced LIKE satisfies the literal `+ 1` ex-post weighted envy bound
`u_i(A_j) / w_j ≤ u_i(A_i) / w_i + 1`. -/
theorem weightedBalancedLike_isExPostBoundedWeightedEnvyFree_one_of_one_le {n m : ℕ}
    (w : Entitlements n) (hw1 : ∀ j : Fin n, 1 ≤ w.weight j)
    (W : AdditiveValuation n m ℝ) (h01 : IsZeroOneValuation W) :
    IsExPostBoundedWeightedEnvyFree w (weightedBalancedLikePMF w (sincereBids W)) W 1 := by
  rw [isExPostBoundedWeightedEnvyFree_iff]
  intro A hA
  rw [isBoundedWeightedEnvyFree_iff]
  intro i j
  have hle := weightedBalancedLike_exPost_weightedEnvy_le_inv w W h01 hA i j
  have hinv : 1 / w.weight j ≤ 1 := (div_le_one (w.weight_pos j)).2 (hw1 j)
  linarith

/-- Discrepancy witness for the literal `+ 1` bound in the proof of Theorem 12 (`main.tex:609`):
when `w_j < 1` (e.g. `w_0 = w_1 = 1 / 2` with `2` agents and `1` item valued at `1` by both
agents), the positive-probability outcome assigning item `0` to agent `0` has weighted envy `2 > 1`,
refuting `u_i(A_j) / w_j ≤ u_i(A_i) / w_i + 1` without the hypothesis `1 ≤ w_j`. -/
theorem weightedBalancedLike_not_exPostBoundedWeightedEnvyFree_one :
    let w : Entitlements 2 := Entitlements.const 2 (1 / 2) (by norm_num)
    let W : AdditiveValuation 2 1 ℝ := zeroOneValuationOfBool fun _ _ ↦ true
    IsZeroOneValuation W ∧
      ¬ IsExPostBoundedWeightedEnvyFree w (weightedBalancedLikePMF w (sincereBids W)) W 1 := by
  intro w W
  refine ⟨isZeroOneValuation_zeroOneValuationOfBool _, fun hbd ↦ ?_⟩
  let tr : Trace 2 1 := fun _ ↦ some (0 : Fin 2)
  have htr_supp : tr ∈ (weightedBalancedLikeTracePMF w (sincereBids W)).support := by
    rw [mem_support_weightedBalancedLikeTracePMF_succ]
    refine ⟨by
      rw [weightedBalancedLikeTracePMF_zero, PMF.support_pure, Set.mem_singleton_iff]
      exact Subsingleton.elim _ _, ?_⟩
    have hb : bidders (sincereBids W) (Fin.last 0) = Finset.univ := by
      ext a; simp [W, sincereBids_zeroOneValuationOfBool]
    have hB : (bidders (sincereBids W) (Fin.last 0)).Nonempty := ⟨0, by rw [hb]; simp⟩
    change some (0 : Fin 2) ∈
      (weightedBalancedLikeStepPMF w (prefixCounts (Fin.init tr))
        (bidders (sincereBids W) (Fin.last 0))).support
    rw [mem_support_weightedBalancedLikeStepPMF_some w _ _ hB 0, mem_minLoadBidders_iff]
    refine ⟨by rw [hb]; simp, fun l _ ↦ ?_⟩
    simp [prefixCounts_zero]
  have hA_supp : traceToAllocation tr ∈ (weightedBalancedLikePMF w (sincereBids W)).support := by
    rw [weightedBalancedLikePMF_eq_map, PMF.support_map]
    exact ⟨tr, htr_supp, rfl⟩
  have hle := (isBoundedWeightedEnvyFree_iff _ _ _ _).1
    ((isExPostBoundedWeightedEnvyFree_iff _ _ _ _).1 hbd (traceToAllocation tr) hA_supp) 1 0
  have h10 : W.bundleVal 1 ((traceToAllocation tr).bundle 0) = 1 := by
    rw [bundleVal_traceToAllocation]
    simp [tr, W]
  have h11 : W.bundleVal 1 ((traceToAllocation tr).bundle 1) = 0 := by
    rw [bundleVal_traceToAllocation]
    simp [tr]
  rw [h10, h11] at hle
  simp only [w, Entitlements.const_weight] at hle
  norm_num at hle

/-- True ex-ante bounded weighted envy guarantee of Weighted Balanced LIKE: taking expectations of
Theorem 12 gives `E[u_i(A_j)] / w_j ≤ E[u_i(A_i)] / w_i + 1 / w_j` for all `w : Entitlements n`
and `0/1` utilities `W`. -/
theorem weightedBalancedLike_exAnte_weightedEnvy_le_inv {n m : ℕ} (w : Entitlements n)
    (W : AdditiveValuation n m ℝ) (h01 : IsZeroOneValuation W) (i j : Fin n) :
    expectedUtility (weightedBalancedLikePMF w (sincereBids W)) W i j / w.weight j ≤
      expectedUtility (weightedBalancedLikePMF w (sincereBids W)) W i i / w.weight i +
        1 / w.weight j := by
  rw [weightedBalancedLikePMF_eq_map, expectedUtility_map_traceToAllocation,
    expectedUtility_map_traceToAllocation, Finset.sum_div, Finset.sum_div]
  have htot : ∑ tr : Trace n m,
      (weightedBalancedLikeTracePMF w (sincereBids W) tr).toReal = 1 :=
    Cslib.Probability.PMF.sum_toReal _
  have hadd : (∑ tr : Trace n m,
      (weightedBalancedLikeTracePMF w (sincereBids W) tr).toReal *
        W.bundleVal i ((traceToAllocation tr).bundle i) / w.weight i) + 1 / w.weight j =
      ∑ tr : Trace n m,
        (weightedBalancedLikeTracePMF w (sincereBids W) tr).toReal *
          (W.bundleVal i ((traceToAllocation tr).bundle i) / w.weight i + 1 / w.weight j) := by
    have h1 : 1 / w.weight j =
        ∑ tr : Trace n m,
          (weightedBalancedLikeTracePMF w (sincereBids W) tr).toReal * (1 / w.weight j) := by
      rw [← Finset.sum_mul, htot, one_mul]
    conv_lhs => rw [h1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun tr _ ↦ by ring
  rw [hadd]
  refine Finset.sum_le_sum fun tr _ ↦ ?_
  by_cases hsupp : tr ∈ (weightedBalancedLikeTracePMF w (sincereBids W)).support
  · have hA : traceToAllocation tr ∈ (weightedBalancedLikePMF w (sincereBids W)).support := by
      rw [weightedBalancedLikePMF_eq_map, PMF.support_map]
      exact ⟨tr, hsupp, rfl⟩
    have hle := weightedBalancedLike_exPost_weightedEnvy_le_inv w W h01 hA i j
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
  · have hzero : weightedBalancedLikeTracePMF w (sincereBids W) tr = 0 :=
      (PMF.mem_support_iff _ _).not.1 hsupp |> not_not.1
    simp [hzero]

/-- **Theorem 6 (ex-post EF1 part)** (`main.tex:484-486`): Every allocation in the support of
equal-entitlement Balanced LIKE with `0/1` utilities satisfies `Cslib`'s `IsEF1` and has ex-post
envy at most `1`. -/
theorem balancedLike_isExPostEF1 {n m : ℕ} (W : AdditiveValuation n m ℝ)
    (h01 : IsZeroOneValuation W) :
    ∀ A ∈ (balancedLikePMF (sincereBids W)).support, W.toMonotoneValuation.IsEF1 A := by
  intro A hA
  rw [← isWEF1_equal_iff_isEF1]
  rw [balancedLikePMF_eq] at hA
  exact (isExPostWEF1_iff _ _ _).1 (weightedBalancedLike_isExPostWEF1 (Entitlements.equal n) W h01)
    A hA

/-- **Theorem 6 (combined statement)** (`main.tex:484-486`): Equal-entitlement Balanced LIKE with
`0/1` utilities is both ex-ante envy-free and ex-post `1`-bounded envy-free. -/
theorem balancedLike_exAnte_and_exPost_fair {n m : ℕ} (W : AdditiveValuation n m ℝ)
    (h01 : IsZeroOneValuation W) :
    IsExAnteEnvyFree (balancedLikePMF (sincereBids W)) W ∧
      IsExPostBoundedWeightedEnvyFree (Entitlements.equal n)
        (balancedLikePMF (sincereBids W)) W 1 := by
  refine ⟨balancedLike_isExAnteEnvyFree W h01, ?_⟩
  rw [balancedLikePMF_eq]
  exact weightedBalancedLike_isExPostBoundedWeightedEnvyFree_one_of_one_le
    (Entitlements.equal n) (fun _ ↦ by simp) W h01

/-! ### Part 3: Negative envy-freeness results (Theorems 7 and 8) -/

/-- Support lemma for Weighted LIKE: the constant trace assigning every item to agent `0` has
positive probability whenever agent `0` bids on every item. -/
private theorem const_zero_mem_support_weightedLike {n : ℕ} (w : Entitlements n) (i0 : Fin n) :
    ∀ (m : ℕ) (bids : BidProfile n m), (∀ k : Fin m, bids i0 k = true) →
      (fun _ : Fin m ↦ some i0) ∈ (weightedLikeTracePMF w bids).support
  | 0, _, _ => by
    rw [weightedLikeTracePMF_zero, PMF.support_pure, Set.mem_singleton_iff]
    exact Subsingleton.elim _ _
  | m + 1, bids, hall => by
    rw [mem_support_weightedLikeTracePMF_succ]
    refine ⟨?_, ?_⟩
    · exact const_zero_mem_support_weightedLike w i0 m (fun a r ↦ bids a r.castSucc)
        (fun r ↦ hall r.castSucc)
    · rw [PMF.mem_support_iff]
      intro hzero
      have hto : (weightedLikeStepPMF w (bidders bids (Fin.last m)) (some i0)).toReal = 0 := by
        rw [hzero, ENNReal.toReal_zero]
      rw [weightedLikeStepPMF_apply_some_toReal] at hto
      have hmem : i0 ∈ bidders bids (Fin.last m) := (mem_bidders _ _ _).2 (hall (Fin.last m))
      simp only [hmem, ↓reduceIte] at hto
      have hpos : 0 < w.weight i0 / ∑ l ∈ bidders bids (Fin.last m), w.weight l :=
        div_pos (w.weight_pos i0) (w.sum_weight_pos ⟨i0, hmem⟩)
      linarith

/-- **Theorem 7 (weighted generality)** (`main.tex:490-496`): For any positive entitlements
`w : Entitlements 2` and any constant `B : ℝ`, there exist `m` and a `0/1` valuation `W` such that
Weighted LIKE is not `B`-bounded weighted envy-free ex-post. -/
theorem weightedLike_not_exPostBoundedWeightedEnvyFree (w : Entitlements 2) (B : ℝ) :
    ∃ (m : ℕ) (W : AdditiveValuation 2 m ℝ),
      IsZeroOneValuation W ∧
        ¬ IsExPostBoundedWeightedEnvyFree w (weightedLikePMF w (sincereBids W)) W B := by
  obtain ⟨m, hm⟩ := exists_nat_gt (B * w.weight 0)
  let W : AdditiveValuation 2 m ℝ := zeroOneValuationOfBool fun _ _ ↦ true
  refine ⟨m, W, isZeroOneValuation_zeroOneValuationOfBool _, fun hbd ↦ ?_⟩
  let tr : Trace 2 m := fun _ ↦ some (0 : Fin 2)
  have htr_supp : tr ∈ (weightedLikeTracePMF w (sincereBids W)).support :=
    const_zero_mem_support_weightedLike w 0 m (sincereBids W) fun k ↦ by
      simp [W, sincereBids_zeroOneValuationOfBool]
  have hA_supp : traceToAllocation tr ∈ (weightedLikePMF w (sincereBids W)).support := by
    rw [weightedLikePMF_eq_map, PMF.support_map]
    exact ⟨tr, htr_supp, rfl⟩
  have hle := (isBoundedWeightedEnvyFree_iff _ _ _ _).1
    ((isExPostBoundedWeightedEnvyFree_iff _ _ _ _).1 hbd (traceToAllocation tr) hA_supp) 1 0
  have h10 : W.bundleVal 1 ((traceToAllocation tr).bundle 0) = (m : ℝ) := by
    rw [bundleVal_traceToAllocation]
    simp [tr, W]
  have h11 : W.bundleVal 1 ((traceToAllocation tr).bundle 1) = 0 := by
    rw [bundleVal_traceToAllocation]
    simp [tr]
  rw [h10, h11, zero_div, zero_add] at hle
  have hmul : (m : ℝ) ≤ B * w.weight 0 := (div_le_iff₀ (w.weight_pos 0)).1 hle
  linarith

/-- **Theorem 7** (`main.tex:490-496`): The LIKE mechanism is not bounded envy-free ex-post even
with `0/1` utilities. -/
theorem like_not_exPostBoundedEnvyFree (B : ℝ) :
    ∃ (m : ℕ) (W : AdditiveValuation 2 m ℝ),
      IsZeroOneValuation W ∧
        ¬ IsExPostBoundedWeightedEnvyFree (Entitlements.equal 2) (likePMF (sincereBids W)) W B := by
  simpa only [likePMF_eq] using
    weightedLike_not_exPostBoundedWeightedEnvyFree (Entitlements.equal 2) B

/-- Counterexample valuation for Theorem 8 (`main.tex:503`): `2` agents, `2` items, parameter
`p ≥ 1`, `u_0 = (0, p)` and `u_1 = (1, p - 1)`. -/
def thm8Valuation (p : ℝ) (hp : 1 ≤ p) : AdditiveValuation 2 2 ℝ where
  weight i k :=
    if i = 0 then (if k = 0 then 0 else p) else (if k = 0 then 1 else p - 1)
  weight_nonneg i k := by
    fin_cases i <;> fin_cases k <;> simp <;> linarith

/-- **Theorem 8** (`main.tex:498-504`): The Balanced LIKE mechanism is neither bounded envy-free
ex-ante nor bounded envy-free ex-post with general nonnegative utilities. -/
theorem balancedLike_not_boundedEnvyFree_general (B : ℝ) :
    ∃ W : AdditiveValuation 2 2 ℝ,
      ¬ IsExAnteBoundedWeightedEnvyFree (Entitlements.equal 2)
          (balancedLikePMF (sincereBids W)) W B ∧
      ¬ IsExPostBoundedWeightedEnvyFree (Entitlements.equal 2)
          (balancedLikePMF (sincereBids W)) W B := by
  let p : ℝ := max 3 (B + 3)
  have hp2 : 2 < p := lt_of_lt_of_le (by norm_num) (le_max_left 3 (B + 3))
  have hp1 : 1 ≤ p := by linarith
  have hpB : B + 2 < p := by linarith [le_max_right 3 (B + 3)]
  let W := thm8Valuation p hp1
  let bids := sincereBids W
  have hb0 : bidders bids 0 = {1} := by
    ext a
    rw [mem_bidders_sincereBids]
    fin_cases a
    · simp [W, thm8Valuation]
    · simp [W, thm8Valuation]
  have hb1 : bidders bids 1 = {0, 1} := by
    ext a
    rw [mem_bidders_sincereBids]
    fin_cases a
    · simp [W, thm8Valuation]; linarith
    · simp [W, thm8Valuation]; linarith
  -- Deterministically, trace is `(some 1, some 0)`!
  let tr₀ : Trace 2 2 := fun k ↦ if k = 0 then some (1 : Fin 2) else some (0 : Fin 2)
  have htr₀_prob : weightedBalancedLikeTracePMF (Entitlements.equal 2) bids tr₀ = 1 := by
    rw [weightedBalancedLikeTracePMF_succ_apply]
    have hstep0 : weightedBalancedLikeTracePMF (Entitlements.equal 2)
        (fun a (r : Fin 1) ↦ bids a r.castSucc) (Fin.init tr₀) = 1 := by
      rw [weightedBalancedLikeTracePMF_succ_apply, weightedBalancedLikeTracePMF_zero]
      have h0 : Fin.init (Fin.init tr₀) = Fin.elim0 := Subsingleton.elim _ _
      rw [h0, PMF.pure_apply_self, one_mul]
      have hbb0 : bidders (fun a (r : Fin 1) ↦ bids a r.castSucc) (Fin.last 0) = bidders bids 0 :=
        bidders_ext fun _ ↦ rfl
      have hB0 : ({1} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 1
      have hmin0 : minLoadBidders (Entitlements.equal 2) (prefixCounts (Fin.elim0 : Trace 2 0))
          {1} hB0 = {1} := by
        ext a; rw [mem_minLoadBidders_iff, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, fun l hl ↦ by
          rw [Finset.mem_singleton] at hl; rw [ha, hl]⟩⟩
      have hlast0 : Fin.init tr₀ (Fin.last 0) = some (1 : Fin 2) := rfl
      rw [hbb0, hb0, hlast0]
      have hto : (weightedBalancedLikeStepPMF (Entitlements.equal 2)
          (prefixCounts (Fin.elim0 : Trace 2 0)) {1} (some 1)).toReal = 1 := by
        rw [weightedBalancedLikeStepPMF_apply_some_toReal _ _ _ hB0 1, hmin0]
        simp
      exact (ENNReal.toReal_eq_one_iff _).1 hto
    have hstep1 : weightedBalancedLikeStepPMF (Entitlements.equal 2)
        (prefixCounts (Fin.init tr₀)) (bidders bids (Fin.last 1)) (tr₀ (Fin.last 1)) = 1 := by
      have hinit : Fin.init tr₀ = fun _ : Fin 1 ↦ some (1 : Fin 2) := by
        funext r; fin_cases r; rfl
      have hlast : tr₀ (Fin.last 1) = some (0 : Fin 2) := rfl
      have hB1 : ({0, 1} : Finset (Fin 2)).Nonempty := Finset.insert_nonempty 0 {1}
      have hmin1 : minLoadBidders (Entitlements.equal 2)
          (prefixCounts (fun _ : Fin 1 ↦ some (1 : Fin 2))) {0, 1} hB1 = {0} := by
        ext a; rw [mem_minLoadBidders_iff]
        fin_cases a
        · refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨by simp, fun l _ ↦ ?_⟩⟩
          fin_cases l <;> simp [prefixCounts_one]
        · constructor
          · rintro ⟨_, hle⟩
            have h01 := hle 0 (by simp)
            simp [prefixCounts_one] at h01
            norm_num at h01
          · intro hx; exact absurd hx (by decide)
      have hlast1 : (Fin.last 1 : Fin 2) = 1 := rfl
      rw [hinit, hlast, hlast1, hb1]
      have hto : (weightedBalancedLikeStepPMF (Entitlements.equal 2)
          (prefixCounts (fun _ : Fin 1 ↦ some (1 : Fin 2))) {0, 1} (some 0)).toReal = 1 := by
        rw [weightedBalancedLikeStepPMF_apply_some_toReal _ _ _ hB1 0, hmin1]
        simp
      exact (ENNReal.toReal_eq_one_iff _).1 hto
    rw [hstep0, hstep1, one_mul]
  have hpure : weightedBalancedLikeTracePMF (Entitlements.equal 2) bids = PMF.pure tr₀ := by
    ext tr
    by_cases h : tr = tr₀
    · subst h; simp [htr₀_prob]
    · have hsupp := (PMF.apply_eq_one_iff _ _).1 htr₀_prob
      have h0 : weightedBalancedLikeTracePMF (Entitlements.equal 2) bids tr = 0 := by
        by_contra hne
        have hmem : tr ∈ (weightedBalancedLikeTracePMF (Entitlements.equal 2) bids).support :=
          (PMF.mem_support_iff _ _).2 hne
        rw [hsupp, Set.mem_singleton_iff] at hmem
        exact h hmem
      simp [h0, PMF.pure_apply, h]
  have hu10 : W.bundleVal 1 ((traceToAllocation tr₀).bundle 0) = p - 1 := by
    rw [bundleVal_traceToAllocation, Fin.sum_univ_two]
    simp [tr₀, W, thm8Valuation]
  have hu11 : W.bundleVal 1 ((traceToAllocation tr₀).bundle 1) = 1 := by
    rw [bundleVal_traceToAllocation, Fin.sum_univ_two]
    simp [tr₀, W, thm8Valuation]
  refine ⟨W, ?_, ?_⟩
  · intro hex
    have hle := (isExAnteBoundedWeightedEnvyFree_iff _ _ _ _).1 hex 1 0
    rw [balancedLikePMF_eq, weightedBalancedLikePMF_eq_map, hpure,
      expectedUtility_map_traceToAllocation, expectedUtility_map_traceToAllocation] at hle
    have hsum : ∀ j : Fin 2, ∑ tr : Trace 2 2,
        (PMF.pure tr₀ tr).toReal * W.bundleVal 1 ((traceToAllocation tr).bundle j) =
        W.bundleVal 1 ((traceToAllocation tr₀).bundle j) := fun j ↦ by
      rw [Finset.sum_eq_single tr₀]
      · simp
      · intro tr _ hne; simp [PMF.pure_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum 0, hsum 1, hu10, hu11] at hle
    simp only [Entitlements.equal_weight, div_one] at hle
    linarith
  · intro hpost
    have hA : traceToAllocation tr₀ ∈ (balancedLikePMF bids).support := by
      rw [balancedLikePMF_eq, weightedBalancedLikePMF_eq_map, PMF.support_map]
      exact ⟨tr₀, (PMF.mem_support_iff _ _).2 (by simp [htr₀_prob]), rfl⟩
    have hle := (isBoundedWeightedEnvyFree_iff _ _ _ _).1
      ((isExPostBoundedWeightedEnvyFree_iff _ _ _ _).1 hpost (traceToAllocation tr₀) hA) 1 0
    rw [hu10, hu11] at hle
    simp only [Entitlements.equal_weight, div_one] at hle
    linarith

/-! ### Part 4: Refutation of Theorem 13 (`main.tex:612-620`) -/

/-- Entitlement profile `(60, 40)` directly from Figure 2 (`main.tex:583`). -/
def figure2Entitlements : Entitlements 2 where
  weight i := if i = 0 then 60 else 40
  weight_pos i := by fin_cases i <;> norm_num

/-- Public standing-hypothesis non-vacuity witness: there exist `n ≥ 2`, `m ≥ 1`, positive unequal
entitlements `w : Entitlements n` (with all weights `≥ 1`), and a non-zero `0/1` additive valuation
profile `W`. -/
theorem standingHypotheses_nonempty_witness :
    ∃ (w : Entitlements 2) (W : AdditiveValuation 2 1 ℝ),
      w.weight 0 ≠ w.weight 1 ∧ (∀ i, 1 ≤ w.weight i) ∧
      IsZeroOneValuation W ∧ (∀ i k, W.weight i k = 1) := by
  refine ⟨figure2Entitlements, zeroOneValuationOfBool fun _ _ ↦ true, ?_, ?_,
    isZeroOneValuation_zeroOneValuationOfBool _, fun _ _ ↦ by simp⟩
  · simp [figure2Entitlements]
  · intro i; fin_cases i <;> simp [figure2Entitlements]

/-- **Refutation of Theorem 13 (`main.tex:612-620`, general 1-item characterization)**:
For EVERY unequal entitlement profile `w : Entitlements 2` (`w_0 ≠ w_1`), on `m = 1` item valued
at `1` by both agents, Weighted Balanced LIKE (which breaks the initial `0/w_0 = 0/w_1 = 0` tie
uniformly at random with probability `1/2` each) violates ex-ante weighted envy-freeness. -/
theorem weightedBalancedLike_not_exAnteWeightedEnvyFree_of_ne_one_item
    (w : Entitlements 2) (hne : w.weight 0 ≠ w.weight 1) :
    let W : AdditiveValuation 2 1 ℝ := zeroOneValuationOfBool fun _ _ ↦ true
    IsZeroOneValuation W ∧
      ¬ IsExAnteWeightedEnvyFree w (weightedBalancedLikePMF w (sincereBids W)) W := by
  intro W
  refine ⟨isZeroOneValuation_zeroOneValuationOfBool _, fun hef ↦ ?_⟩
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hb0 : bidders (sincereBids W) 0 = {0, 1} := by
    ext a; fin_cases a <;> simp [W, sincereBids_zeroOneValuationOfBool]
  have hB0 : ({0, 1} : Finset (Fin 2)).Nonempty := Finset.insert_nonempty 0 {1}
  have hmin0 : minLoadBidders w (fun _ ↦ 0) {0, 1} hB0 = {0, 1} := by
    ext a; rw [mem_minLoadBidders_iff]; fin_cases a <;> simp
  have hexp : ∀ i j : Fin 2,
      expectedUtility (weightedBalancedLikePMF w (sincereBids W)) W i j = 1 / 2 := by
    intro i j
    rw [weightedBalancedLikePMF_eq_map, ← wblFromCountsPMF_zero_eq_tracePMF,
      expectedUtility_wblFromCounts_succ, hb0, Fintype.sum_option,
      weightedBalancedLikeStepPMF_apply_none w _ hB0]
    simp only [ENNReal.toReal_zero, zero_mul, zero_add, expectedUtility_wblFromCounts_zero,
      add_zero]
    rw [Fin.sum_univ_two,
      weightedBalancedLikeStepPMF_apply_some_toReal w _ _ hB0 0,
      weightedBalancedLikeStepPMF_apply_some_toReal w _ _ hB0 1, hmin0,
      Finset.card_pair h01]
    fin_cases j <;> simp [W]
  have h0_le := (isExAnteWeightedEnvyFree_iff _ _ _).1 hef 0 1
  have h1_le := (isExAnteWeightedEnvyFree_iff _ _ _).1 hef 1 0
  rw [hexp 0 1, hexp 0 0] at h0_le
  rw [hexp 1 0, hexp 1 1] at h1_le
  have hw0 := w.weight_pos 0
  have hw1 := w.weight_pos 1
  have hle1 : w.weight 0 ≤ w.weight 1 := by
    have hmul : (1 / 2 : ℝ) * w.weight 0 ≤ (1 / 2 : ℝ) * w.weight 1 := by
      have := (div_le_div_iff₀ hw1 hw0).1 h0_le
      linarith
    linarith
  have hle2 : w.weight 1 ≤ w.weight 0 := by
    have hmul : (1 / 2 : ℝ) * w.weight 1 ≤ (1 / 2 : ℝ) * w.weight 0 := by
      have := (div_le_div_iff₀ hw0 hw1).1 h1_le
      linarith
    linarith
  exact hne (le_antisymm hle1 hle2)

/-- **Refutation of Theorem 13 (`main.tex:612-620`, concrete Figure 2 instance)**:
Under all standing and local hypotheses (`n = 2`, `m = 1`, `0/1` utilities, strictly positive
entitlements `w = (60, 40)` from Figure 2, `main.tex:583`), Weighted Balanced LIKE is not ex-ante
weighted envy-free (`(1/2) / 40 = 1/80 > 1/120 = (1/2) / 60`). -/
theorem weightedBalancedLike_not_exAnteWeightedEnvyFree :
    ∃ (w : Entitlements 2) (W : AdditiveValuation 2 1 ℝ),
      IsZeroOneValuation W ∧
        ¬ IsExAnteWeightedEnvyFree w (weightedBalancedLikePMF w (sincereBids W)) W :=
  ⟨figure2Entitlements, zeroOneValuationOfBool fun _ _ ↦ true,
    weightedBalancedLike_not_exAnteWeightedEnvyFree_of_ne_one_item figure2Entitlements
      (by simp [figure2Entitlements])⟩

/-- **Refutation of Theorem 13 (`main.tex:612-620`, 2-item deterministic characterization)**:
On `m = 2` items both valued at `1` by both agents, regardless of who wins item `0`, the losing
agent has strictly lower normalized load `0 < 1 / w_winner` at round `1` and deterministically wins
item `1`. Hence both agents receive expected utility `1`, violating ex-ante weighted envy-freeness
for every `w_0 ≠ w_1`. -/
theorem weightedBalancedLike_not_exAnteWeightedEnvyFree_of_ne_two_items
    (w : Entitlements 2) (hne : w.weight 0 ≠ w.weight 1) :
    let W : AdditiveValuation 2 2 ℝ := zeroOneValuationOfBool fun _ _ ↦ true
    IsZeroOneValuation W ∧
      ¬ IsExAnteWeightedEnvyFree w (weightedBalancedLikePMF w (sincereBids W)) W := by
  intro W
  refine ⟨isZeroOneValuation_zeroOneValuationOfBool _, fun hef ↦ ?_⟩
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hb0 : bidders (sincereBids W) 0 = {0, 1} := by
    ext a; fin_cases a <;> simp [W, sincereBids_zeroOneValuationOfBool]
  have hb1 : bidders (sincereBids W) 1 = {0, 1} := by
    ext a; fin_cases a <;> simp [W, sincereBids_zeroOneValuationOfBool]
  have hB : ({0, 1} : Finset (Fin 2)).Nonempty := Finset.insert_nonempty 0 {1}
  have hmin0 : minLoadBidders w (fun _ ↦ 0) {0, 1} hB = {0, 1} := by
    ext a; rw [mem_minLoadBidders_iff]; fin_cases a <;> simp
  have hmin_after0 : minLoadBidders w
      (fun a ↦ if some (0 : Fin 2) = some a then 1 else 0) {0, 1} hB = {1} := by
    ext a; rw [mem_minLoadBidders_iff]
    by_cases ha : a = 0
    · subst ha
      constructor
      · rintro ⟨_, hle⟩
        have h := hle 1 (by simp)
        simp only [Option.some.injEq, ↓reduceIte, Nat.cast_one, Fin.reduceEq,
          Nat.cast_zero, zero_div] at h
        linarith [div_pos one_pos (w.weight_pos 0)]
      · intro hx; exact absurd hx (by decide)
    · have ha1 : a = 1 := by omega
      subst ha1
      refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨by simp, fun l _ ↦ ?_⟩⟩
      by_cases hl : l = 0
      · subst hl
        simp only [Option.some.injEq, Fin.reduceEq, ↓reduceIte, Nat.cast_zero, zero_div,
          Nat.cast_one]
        exact div_nonneg zero_le_one (w.weight_nonneg 0)
      · have hl1 : l = 1 := by omega
        subst hl1; exact le_rfl
  have hmin_after1 : minLoadBidders w
      (fun a ↦ if some (1 : Fin 2) = some a then 1 else 0) {0, 1} hB = {0} := by
    ext a; rw [mem_minLoadBidders_iff]
    by_cases ha : a = 0
    · subst ha
      refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨by simp, fun l _ ↦ ?_⟩⟩
      by_cases hl : l = 0
      · subst hl; exact le_rfl
      · have hl1 : l = 1 := by omega
        subst hl1
        simp only [Option.some.injEq, Fin.reduceEq, ↓reduceIte, Nat.cast_zero, zero_div,
          Nat.cast_one]
        exact div_nonneg zero_le_one (w.weight_nonneg 1)
    · have ha1 : a = 1 := by omega
      subst ha1
      constructor
      · rintro ⟨_, hle⟩
        have h := hle 0 (by simp)
        simp only [Option.some.injEq, ↓reduceIte, Nat.cast_one, Fin.reduceEq,
          Nat.cast_zero, zero_div] at h
        linarith [div_pos one_pos (w.weight_pos 1)]
      · intro hx; exact absurd hx (by decide)
  have hexp : ∀ i j : Fin 2,
      expectedUtility (weightedBalancedLikePMF w (sincereBids W)) W i j = 1 := by
    intro i j
    rw [weightedBalancedLikePMF_eq_map, ← wblFromCountsPMF_zero_eq_tracePMF,
      expectedUtility_wblFromCounts_succ, hb0, Fintype.sum_option,
      weightedBalancedLikeStepPMF_apply_none w _ hB]
    simp only [ENNReal.toReal_zero, zero_mul, zero_add]
    rw [Fin.sum_univ_two,
      weightedBalancedLikeStepPMF_apply_some_toReal w _ _ hB 0,
      weightedBalancedLikeStepPMF_apply_some_toReal w _ _ hB 1, hmin0, Finset.card_pair h01]
    have hsub0 : expectedUtility
        ((wblFromCountsPMF w (fun a ↦ if some (0 : Fin 2) = some a then 1 else 0)
          (fun a r ↦ sincereBids W a r.succ)).map traceToAllocation)
        ⟨fun a r ↦ W.weight a r.succ, fun a r ↦ W.weight_nonneg a r.succ⟩ i j =
        if j = 1 then 1 else 0 := by
      rw [expectedUtility_wblFromCounts_succ]
      have hbb : bidders (fun a (r : Fin 1) ↦ sincereBids W a r.succ) 0 =
          bidders (sincereBids W) 1 := bidders_ext fun _ ↦ rfl
      rw [hbb, hb1, Fintype.sum_option, weightedBalancedLikeStepPMF_apply_none w _ hB]
      simp only [ENNReal.toReal_zero, zero_mul, zero_add, expectedUtility_wblFromCounts_zero,
        add_zero]
      rw [Fin.sum_univ_two,
        weightedBalancedLikeStepPMF_apply_some_toReal w _ _ hB 0,
        weightedBalancedLikeStepPMF_apply_some_toReal w _ _ hB 1, hmin_after0]
      fin_cases j <;> simp [W]
    have hsub1 : expectedUtility
        ((wblFromCountsPMF w (fun a ↦ if some (1 : Fin 2) = some a then 1 else 0)
          (fun a r ↦ sincereBids W a r.succ)).map traceToAllocation)
        ⟨fun a r ↦ W.weight a r.succ, fun a r ↦ W.weight_nonneg a r.succ⟩ i j =
        if j = 0 then 1 else 0 := by
      rw [expectedUtility_wblFromCounts_succ]
      have hbb : bidders (fun a (r : Fin 1) ↦ sincereBids W a r.succ) 0 =
          bidders (sincereBids W) 1 := bidders_ext fun _ ↦ rfl
      rw [hbb, hb1, Fintype.sum_option, weightedBalancedLikeStepPMF_apply_none w _ hB]
      simp only [ENNReal.toReal_zero, zero_mul, zero_add, expectedUtility_wblFromCounts_zero,
        add_zero]
      rw [Fin.sum_univ_two,
        weightedBalancedLikeStepPMF_apply_some_toReal w _ _ hB 0,
        weightedBalancedLikeStepPMF_apply_some_toReal w _ _ hB 1, hmin_after1]
      fin_cases j <;> simp [W]
    rw [hsub0, hsub1]
    fin_cases j <;> simp [W] <;> norm_num
  have h0_le := (isExAnteWeightedEnvyFree_iff _ _ _).1 hef 0 1
  have h1_le := (isExAnteWeightedEnvyFree_iff _ _ _).1 hef 1 0
  rw [hexp 0 1, hexp 0 0] at h0_le
  rw [hexp 1 0, hexp 1 1] at h1_le
  have hle1 : w.weight 0 ≤ w.weight 1 := by
    have := (div_le_div_iff₀ (w.weight_pos 1) (w.weight_pos 0)).1 h0_le
    linarith
  have hle2 : w.weight 1 ≤ w.weight 0 := by
    have := (div_le_div_iff₀ (w.weight_pos 0) (w.weight_pos 1)).1 h1_le
    linarith
  exact hne (le_antisymm hle1 hle2)

/-- Round-0 tie-breaking step giving item `0` to agent `0` with probability `p ∈ [0, 1]` and to
agent `1` with probability `1 - p`. -/
private noncomputable def tiebreakStep0 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Option (Fin 2)) :=
  PMF.ofFintype (fun o ↦ match o with
    | some 0 => ENNReal.ofReal p
    | some 1 => ENNReal.ofReal (1 - p)
    | none => 0) (by
    rw [Fintype.sum_option, Fin.sum_univ_two]
    simp [← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1)])

/-- Two-item randomized mechanism in which round `0` breaks the initial tie with arbitrary
probability `p ∈ [0, 1]` for agent `0` (and `1 - p` for agent `1`), while round `1` follows the
exact Weighted Balanced LIKE step `weightedBalancedLikeStepPMF w`. -/
noncomputable def wblTwoItemArbitraryTiebreakPMF (w : Entitlements 2) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (bids : BidProfile 2 2) : PMF (BundleAllocation 2 2) :=
  ((tiebreakStep0 p hp0 hp1).bind fun o0 ↦
    let c1 : Fin 2 → ℕ := fun a ↦ if o0 = some a then 1 else 0
    (weightedBalancedLikeStepPMF w c1 (bidders bids 1)).map fun o1 ↦
      (fun k : Fin 2 ↦ if k = 0 then o0 else o1)).map traceToAllocation

/-- **Tie-breaking independence of the Theorem 13 refutation**: on `m = 2` items both valued at `1`
by both agents, even if the round-0 tie is broken with ANY probability `p ∈ [0, 1]` (including
entitlement-proportional tie-breaking `p = w_0 / (w_0 + w_1)`), round 1 of Weighted Balanced LIKE
deterministically gives the second item to the round-0 loser, so both agents receive expected
utility `p + (1 - p) = 1` for both bundles, violating ex-ante weighted envy-freeness for every
`w_0 ≠ w_1`. -/
theorem weightedBalancedLike_two_items_arbitrary_tiebreak_not_exAnteWeightedEnvyFree
    (w : Entitlements 2) (hne : w.weight 0 ≠ w.weight 1) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let W : AdditiveValuation 2 2 ℝ := zeroOneValuationOfBool fun _ _ ↦ true
    IsZeroOneValuation W ∧
      ¬ IsExAnteWeightedEnvyFree w
          (wblTwoItemArbitraryTiebreakPMF w p hp0 hp1 (sincereBids W)) W := by
  intro W
  refine ⟨isZeroOneValuation_zeroOneValuationOfBool _, fun hef ↦ ?_⟩
  have hb1 : bidders (sincereBids W) 1 = {0, 1} := by
    ext a; fin_cases a <;> simp [W, sincereBids_zeroOneValuationOfBool]
  have hB : ({0, 1} : Finset (Fin 2)).Nonempty := Finset.insert_nonempty 0 {1}
  have hmin0 : minLoadBidders w (fun a ↦ if some (0 : Fin 2) = some a then 1 else 0)
      {0, 1} hB = {1} := by
    ext a; rw [mem_minLoadBidders_iff]
    by_cases ha : a = 0
    · subst ha
      constructor
      · rintro ⟨_, hle⟩
        have h := hle 1 (by simp)
        simp only [Option.some.injEq, ↓reduceIte, Nat.cast_one, Fin.reduceEq,
          Nat.cast_zero, zero_div] at h
        linarith [div_pos one_pos (w.weight_pos 0)]
      · intro hx; exact absurd hx (by decide)
    · have ha1 : a = 1 := by omega
      subst ha1
      refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨by simp, fun l _ ↦ ?_⟩⟩
      by_cases hl : l = 0
      · subst hl
        simp only [Option.some.injEq, Fin.reduceEq, ↓reduceIte, Nat.cast_zero, zero_div,
          Nat.cast_one]
        exact div_nonneg zero_le_one (w.weight_nonneg 0)
      · have hl1 : l = 1 := by omega
        subst hl1; exact le_rfl
  have hmin1 : minLoadBidders w (fun a ↦ if some (1 : Fin 2) = some a then 1 else 0)
      {0, 1} hB = {0} := by
    ext a; rw [mem_minLoadBidders_iff]
    by_cases ha : a = 0
    · subst ha
      refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨by simp, fun l _ ↦ ?_⟩⟩
      by_cases hl : l = 0
      · subst hl; exact le_rfl
      · have hl1 : l = 1 := by omega
        subst hl1
        simp only [Option.some.injEq, Fin.reduceEq, ↓reduceIte, Nat.cast_zero, zero_div,
          Nat.cast_one]
        exact div_nonneg zero_le_one (w.weight_nonneg 1)
    · have ha1 : a = 1 := by omega
      subst ha1
      constructor
      · rintro ⟨_, hle⟩
        have h := hle 0 (by simp)
        simp only [Option.some.injEq, ↓reduceIte, Nat.cast_one, Fin.reduceEq,
          Nat.cast_zero, zero_div] at h
        linarith [div_pos one_pos (w.weight_pos 1)]
      · intro hx; exact absurd hx (by decide)
  have hexp : ∀ i j : Fin 2,
      expectedUtility (wblTwoItemArbitraryTiebreakPMF w p hp0 hp1 (sincereBids W)) W i j = 1 := by
    intro i j
    rw [wblTwoItemArbitraryTiebreakPMF, expectedUtility_map_traceToAllocation]
    let e : Trace 2 2 ≃ Option (Fin 2) × Option (Fin 2) :=
      { toFun := fun tr ↦ (tr 0, tr 1)
        invFun := fun q k ↦ if k = 0 then q.1 else q.2
        left_inv := fun tr ↦ by
          funext k
          by_cases hk : k = 0
          · subst hk; rfl
          · have hk1 : k = 1 := by omega
            subst hk1; rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.sum_equiv e _
      (fun q ↦
        (((tiebreakStep0 p hp0 hp1).bind fun o0 ↦
          (weightedBalancedLikeStepPMF w (fun a ↦ if o0 = some a then 1 else 0)
            (bidders (sincereBids W) 1)).map fun o1 ↦
            (fun k : Fin 2 ↦ if k = 0 then o0 else o1))
          (fun k : Fin 2 ↦ if k = 0 then q.1 else q.2)).toReal *
        W.bundleVal i ((traceToAllocation (fun k : Fin 2 ↦ if k = 0 then q.1 else q.2)).bundle j))
      (fun tr ↦ by
        have htr : (fun k : Fin 2 ↦ if k = 0 then tr 0 else tr 1) = tr := e.left_inv tr
        simp only [e, Equiv.coe_fn_mk, htr]), Fintype.sum_prod_type]
    have hbind : ∀ o0 o1 : Option (Fin 2),
        (((tiebreakStep0 p hp0 hp1).bind fun x0 ↦
            (weightedBalancedLikeStepPMF w (fun a ↦ if x0 = some a then 1 else 0)
              (bidders (sincereBids W) 1)).map fun x1 ↦
              (fun k : Fin 2 ↦ if k = 0 then x0 else x1))
          (fun k : Fin 2 ↦ if k = 0 then o0 else o1)) =
        tiebreakStep0 p hp0 hp1 o0 *
        weightedBalancedLikeStepPMF w (fun a ↦ if o0 = some a then 1 else 0)
          (bidders (sincereBids W) 1) o1 := by
      intro o0 o1
      rw [PMF.bind_apply, tsum_eq_single o0]
      · congr 1
        rw [PMF.map_apply, tsum_eq_single o1]
        · simp
        · intro x1 hx1
          have hne' : (fun k : Fin 2 ↦ if k = 0 then o0 else o1) ≠
              (fun k : Fin 2 ↦ if k = 0 then o0 else x1) := fun h ↦
            hx1 (by simpa using congrFun h 1 |>.symm)
          simp [hne']
      · intro x0 hx0
        have hmap : ((weightedBalancedLikeStepPMF w (fun a ↦ if x0 = some a then 1 else 0)
            (bidders (sincereBids W) 1)).map fun x1 ↦
              (fun k : Fin 2 ↦ if k = 0 then x0 else x1))
            (fun k : Fin 2 ↦ if k = 0 then o0 else o1) = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun x1 _ ↦ ?_
          have hne' : (fun k : Fin 2 ↦ if k = 0 then o0 else o1) ≠
              (fun k : Fin 2 ↦ if k = 0 then x0 else x1) := fun h ↦
            hx0 (by simpa using congrFun h 0 |>.symm)
          simp [hne']
        simp [hmap]
    simp_rw [hbind, ENNReal.toReal_mul, hb1]
    rw [Fintype.sum_option]
    simp only [tiebreakStep0, PMF.ofFintype_apply, ENNReal.toReal_zero, zero_mul,
      Finset.sum_const_zero, zero_add, Fin.sum_univ_two]
    rw [Fintype.sum_option, Fintype.sum_option,
      weightedBalancedLikeStepPMF_apply_none w _ hB,
      weightedBalancedLikeStepPMF_apply_none w _ hB]
    simp only [ENNReal.toReal_zero, mul_zero, zero_mul, zero_add, Fin.sum_univ_two,
      weightedBalancedLikeStepPMF_apply_some_toReal w _ _ hB 0,
      weightedBalancedLikeStepPMF_apply_some_toReal w _ _ hB 1, hmin0, hmin1,
      Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, Finset.card_singleton, Nat.cast_one, inv_one,
      mul_one, mul_zero, zero_mul, zero_add, add_zero, ENNReal.toReal_ofReal hp0,
      ENNReal.toReal_ofReal (sub_nonneg.2 hp1)]
    have hv01 : W.bundleVal i
        ((traceToAllocation (fun k : Fin 2 ↦ if k = 0 then some 0 else some 1)).bundle j) = 1 := by
      rw [bundleVal_traceToAllocation, Fin.sum_univ_two]
      fin_cases j <;> simp [W]
    have hv10 : W.bundleVal i
        ((traceToAllocation (fun k : Fin 2 ↦ if k = 0 then some 1 else some 0)).bundle j) = 1 := by
      rw [bundleVal_traceToAllocation, Fin.sum_univ_two]
      fin_cases j <;> simp [W]
    rw [hv01, hv10]
    ring
  have h0_le := (isExAnteWeightedEnvyFree_iff _ _ _).1 hef 0 1
  have h1_le := (isExAnteWeightedEnvyFree_iff _ _ _).1 hef 1 0
  rw [hexp 0 1, hexp 0 0] at h0_le
  rw [hexp 1 0, hexp 1 1] at h1_le
  have hle1 : w.weight 0 ≤ w.weight 1 := by
    have := (div_le_div_iff₀ (w.weight_pos 1) (w.weight_pos 0)).1 h0_le
    linarith
  have hle2 : w.weight 1 ≤ w.weight 0 := by
    have := (div_le_div_iff₀ (w.weight_pos 0) (w.weight_pos 1)).1 h1_le
    linarith
  exact hne (le_antisymm hle1 hle2)

/-- **Unweighted ex-ante EF also fails for Weighted Balanced LIKE**: for `w = (1, 2)` and `m = 3`
items valued at `1` by both agents, the first two rounds always reach counts `(1, 1)` (loads
`1/1 > 1/2`), so agent `1` deterministically receives item `2`, yielding `E[u_0(A_0)] = 1 < 2 =
E[u_0(A_1)]`. -/
theorem weightedBalancedLike_not_exAnteUnweightedEnvyFree :
    let w : Entitlements 2 := ⟨fun i ↦ if i = 0 then 1 else 2, fun i ↦ by fin_cases i <;> norm_num⟩
    let W : AdditiveValuation 2 3 ℝ := zeroOneValuationOfBool fun _ _ ↦ true
    IsZeroOneValuation W ∧
      ¬ IsExAnteEnvyFree (weightedBalancedLikePMF w (sincereBids W)) W := by
  intro w W
  refine ⟨isZeroOneValuation_zeroOneValuationOfBool _, fun hef ↦ ?_⟩
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hb : ∀ k : Fin 3, bidders (sincereBids W) k = {0, 1} := fun k ↦ by
    ext a; fin_cases a <;> simp [W, sincereBids_zeroOneValuationOfBool]
  have hB : ({0, 1} : Finset (Fin 2)).Nonempty := Finset.insert_nonempty 0 {1}
  have hmin0 : minLoadBidders w (fun _ ↦ 0) {0, 1} hB = {0, 1} := by
    ext a; rw [mem_minLoadBidders_iff]; fin_cases a <;> simp
  have hmin_10 : minLoadBidders w
      (fun a ↦ if some (0 : Fin 2) = some a then 1 else 0) {0, 1} hB = {1} := by
    ext a; rw [mem_minLoadBidders_iff]
    by_cases ha : a = 0
    · subst ha
      constructor
      · rintro ⟨_, hle⟩; have h := hle 1 (by simp); simp [w] at h; norm_num at h
      · intro hx; exact absurd hx (by decide)
    · have ha1 : a = 1 := by omega
      subst ha1
      refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨by simp, fun l _ ↦ ?_⟩⟩
      by_cases hl : l = 0
      · subst hl; simp [w]
      · have hl1 : l = 1 := by omega
        subst hl1; exact le_rfl
  have hmin_01 : minLoadBidders w
      (fun a ↦ if some (1 : Fin 2) = some a then 1 else 0) {0, 1} hB = {0} := by
    ext a; rw [mem_minLoadBidders_iff]
    by_cases ha : a = 0
    · subst ha
      refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨by simp, fun l _ ↦ ?_⟩⟩
      by_cases hl : l = 0
      · subst hl; exact le_rfl
      · have hl1 : l = 1 := by omega
        subst hl1; simp [w]
    · have ha1 : a = 1 := by omega
      subst ha1
      constructor
      · rintro ⟨_, hle⟩; have h := hle 0 (by simp); simp [w] at h; norm_num at h
      · intro hx; exact absurd hx (by decide)
  have hmin_11 : ∀ c : Fin 2 → ℕ, c 0 = 1 → c 1 = 1 →
      minLoadBidders w c {0, 1} hB = {1} := by
    intro c hc0 hc1
    ext a; rw [mem_minLoadBidders_iff]
    by_cases ha : a = 0
    · subst ha
      constructor
      · rintro ⟨_, hle⟩
        have h := hle 1 (by simp)
        simp only [w, hc0, hc1, ↓reduceIte, Fin.reduceEq, Nat.cast_one, div_one] at h
        norm_num at h
      · intro hx; exact absurd hx (by decide)
    · have ha1 : a = 1 := by omega
      subst ha1
      refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨by simp, fun l _ ↦ ?_⟩⟩
      by_cases hl : l = 0
      · subst hl
        simp only [w, hc0, hc1, ↓reduceIte, Fin.reduceEq, Nat.cast_one, div_one]
        norm_num
      · have hl1 : l = 1 := by omega
        subst hl1; exact le_rfl
  have hr2 : ∀ (c : Fin 2 → ℕ), c 0 = 1 → c 1 = 1 → ∀ j : Fin 2,
      expectedUtility
        ((wblFromCountsPMF w c (fun a (r : Fin 1) ↦ sincereBids W a r.succ.succ)).map
          traceToAllocation)
        ⟨fun a r ↦ W.weight a r.succ.succ, fun a r ↦ W.weight_nonneg a r.succ.succ⟩ 0 j =
        if j = 1 then 1 else 0 := by
    intro c hc0 hc1 j
    rw [expectedUtility_wblFromCounts_succ]
    have hbb : bidders (fun a (r : Fin 1) ↦ sincereBids W a r.succ.succ) 0 =
        bidders (sincereBids W) 2 := bidders_ext fun _ ↦ rfl
    rw [hbb, hb 2, Fintype.sum_option, weightedBalancedLikeStepPMF_apply_none w _ hB]
    simp only [ENNReal.toReal_zero, zero_mul, zero_add, expectedUtility_wblFromCounts_zero,
      add_zero]
    rw [Fin.sum_univ_two,
      weightedBalancedLikeStepPMF_apply_some_toReal w _ _ hB 0,
      weightedBalancedLikeStepPMF_apply_some_toReal w _ _ hB 1, hmin_11 c hc0 hc1]
    fin_cases j <;> simp [W]
  have hexp : ∀ j : Fin 2,
      expectedUtility (weightedBalancedLikePMF w (sincereBids W)) W 0 j =
        if j = 0 then 1 else 2 := by
    intro j
    rw [weightedBalancedLikePMF_eq_map, ← wblFromCountsPMF_zero_eq_tracePMF,
      expectedUtility_wblFromCounts_succ, hb 0, Fintype.sum_option,
      weightedBalancedLikeStepPMF_apply_none w _ hB]
    simp only [ENNReal.toReal_zero, zero_mul, zero_add]
    rw [Fin.sum_univ_two,
      weightedBalancedLikeStepPMF_apply_some_toReal w _ _ hB 0,
      weightedBalancedLikeStepPMF_apply_some_toReal w _ _ hB 1, hmin0, Finset.card_pair h01]
    have hsub0 : expectedUtility
        ((wblFromCountsPMF w (fun a ↦ if some (0 : Fin 2) = some a then 1 else 0)
          (fun a r ↦ sincereBids W a r.succ)).map traceToAllocation)
        ⟨fun a r ↦ W.weight a r.succ, fun a r ↦ W.weight_nonneg a r.succ⟩ 0 j =
        if j = 1 then 2 else 0 := by
      rw [expectedUtility_wblFromCounts_succ]
      have hbb : bidders (fun a (r : Fin 2) ↦ sincereBids W a r.succ) 0 =
          bidders (sincereBids W) 1 := bidders_ext fun _ ↦ rfl
      rw [hbb, hb 1, Fintype.sum_option, weightedBalancedLikeStepPMF_apply_none w _ hB]
      simp only [ENNReal.toReal_zero, zero_mul, zero_add]
      rw [Fin.sum_univ_two,
        weightedBalancedLikeStepPMF_apply_some_toReal w _ _ hB 0,
        weightedBalancedLikeStepPMF_apply_some_toReal w _ _ hB 1, hmin_10]
      simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, zero_mul, zero_add,
        Finset.card_singleton, Nat.cast_one, inv_one, one_mul]
      rw [hr2 _ (by simp) (by simp) j]
      fin_cases j <;> simp [W]; norm_num
    have hsub1 : expectedUtility
        ((wblFromCountsPMF w (fun a ↦ if some (1 : Fin 2) = some a then 1 else 0)
          (fun a r ↦ sincereBids W a r.succ)).map traceToAllocation)
        ⟨fun a r ↦ W.weight a r.succ, fun a r ↦ W.weight_nonneg a r.succ⟩ 0 j =
        1 := by
      rw [expectedUtility_wblFromCounts_succ]
      have hbb : bidders (fun a (r : Fin 2) ↦ sincereBids W a r.succ) 0 =
          bidders (sincereBids W) 1 := bidders_ext fun _ ↦ rfl
      rw [hbb, hb 1, Fintype.sum_option, weightedBalancedLikeStepPMF_apply_none w _ hB]
      simp only [ENNReal.toReal_zero, zero_mul, zero_add]
      rw [Fin.sum_univ_two,
        weightedBalancedLikeStepPMF_apply_some_toReal w _ _ hB 0,
        weightedBalancedLikeStepPMF_apply_some_toReal w _ _ hB 1, hmin_01]
      simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero,
        Finset.card_singleton, Nat.cast_one, inv_one, one_mul]
      rw [hr2 _ (by simp) (by simp) j]
      fin_cases j <;> simp [W]
    rw [hsub0, hsub1]
    fin_cases j <;> simp [W] <;> norm_num
  have hle := (isExAnteEnvyFree_iff _ _).1 hef 0 1
  rw [hexp 1, hexp 0] at hle
  norm_num at hle

end Papers.arxiv_2304_08864
