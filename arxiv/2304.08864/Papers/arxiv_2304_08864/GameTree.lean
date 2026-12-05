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

public import Papers.arxiv_2304_08864.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Game Tree Construction for Weighted Balanced LIKE

Formalization of Section 4 (*Game Tree Construction*, `main.tex:534-547`) of
*Online fair division with arbitrary entitlements* (`arXiv:2304.08864`).

## Main definitions

* `Papers.arxiv_2304_08864.nodeLabel`: game-tree state label
  `(k, |A_{1,k}| / w_1, ..., |A_{n,k}| / w_n)` for a node at height `k`.
* `Papers.arxiv_2304_08864.edgeWeight`: transition probability weight from a parent node to
  each of its `n + 1` children (`Option (Fin n)`).
* `Papers.arxiv_2304_08864.pathProb`: product of edge weights along the path from the root
  to a game-tree node at height `k`.
* `Papers.arxiv_2304_08864.receivedStates`: the set `received-states(j, h)` of height-`h`
  nodes where agent `j` received item `F_h`.

## Main results

* `Papers.arxiv_2304_08864.card_nodes_at_height`: there are `(n + 1) ^ k` nodes at height `k`.
* `Papers.arxiv_2304_08864.card_receivedStates`: there are `(n + 1) ^ k` states in
  `received-states(j, k + 1)` (`main.tex:540`).
* `Papers.arxiv_2304_08864.itemWinProb_weightedBalancedLike_eq_sum_pathProb`: for every item
  `k` and agent `j`, the probability `P(F_k, j)` equals the sum of path-weight products over
  `receivedStates n k j`.
* `Papers.arxiv_2304_08864.expectedUtility_weightedBalancedLike_eq_sum_pathProb`: expresses
  expected utility in Weighted Balanced LIKE via the game tree (`main.tex:540`).
* `Papers.arxiv_2304_08864.figure1_item2_expectedUtility`: verifies the Figure 1 worked
  example (`main.tex:545`) for `2` agents and `2` items where agent `0` has expected utility
  `1 / 2` for item `1`.
-/

public section

namespace Papers.arxiv_2304_08864

open Cslib.GameTheory.FairDivision.Indivisible
open scoped BigOperators

/-- State label `(k, |A_{1,k}| / w_1, ..., |A_{n,k}| / w_n)` attached to a height-`k` node of the
game tree (`main.tex:538`). -/
noncomputable def nodeLabel {n k : ℕ} (w : Entitlements n) (hist : Trace n k) :
    ℕ × (Fin n → ℝ) :=
  (k, fun j ↦ (prefixCounts hist j : ℝ) / w.weight j)

/-- Edge probability weight from parent node `hist` (at height `k`) to its child `Fin.snoc hist o`
under the Weighted Balanced LIKE mechanism (`main.tex:538`). -/
noncomputable def edgeWeight {n m : ℕ} (w : Entitlements n) (bids : BidProfile n m)
    (k : Fin m) (hist : Trace n k.val) (o : Option (Fin n)) : ℝ :=
  (weightedBalancedLikeStepPMF w (prefixCounts hist) (bidders bids k) o).toReal

/-- Product of edge weights along the unique path from the root to node `hist` at height `k` in
the game tree (`main.tex:540`). -/
noncomputable def pathProb {n m : ℕ} (w : Entitlements n) (bids : BidProfile n m) :
    ∀ {k : ℕ}, k ≤ m → Trace n k → ℝ
  | 0, _, _ => 1
  | k + 1, hk, hist =>
    pathProb w bids (Nat.le_of_succ_le hk) (Fin.init hist) *
      edgeWeight w bids ⟨k, hk⟩ (Fin.init hist) (hist (Fin.last k))

/-- The set `received-states(j, k + 1)` of nodes at height `k + 1` in which agent `j` received
item `F_{k+1}` (`main.tex:540`). -/
def receivedStates {m : ℕ} (n : ℕ) (k : Fin m) (j : Fin n) : Finset (Trace n (k.val + 1)) :=
  Finset.univ.filter fun hist ↦ hist (Fin.last k.val) = some j

/-- There are `(n + 1) ^ k` nodes at height `k` of the game tree (`main.tex:540`). -/
theorem card_nodes_at_height (n k : ℕ) : Fintype.card (Trace n k) = (n + 1) ^ k := by
  simp [Fintype.card_pi, Fintype.card_option, Fintype.card_fin]

/-- There are `(n + 1) ^ k.val` states in `received-states(j, k + 1)` (`main.tex:540`). -/
theorem card_receivedStates {m : ℕ} (n : ℕ) (k : Fin m) (j : Fin n) :
    (receivedStates n k j).card = (n + 1) ^ k.val := by
  have hbij : (receivedStates n k j).card = (Finset.univ : Finset (Trace n k.val)).card := by
    refine Finset.card_bij (fun hist _ ↦ Fin.init hist)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun h₁ mh₁ h₂ mh₂ heq ↦ by
        have hl₁ : h₁ (Fin.last k.val) = some j := (Finset.mem_filter.1 mh₁).2
        have hl₂ : h₂ (Fin.last k.val) = some j := (Finset.mem_filter.1 mh₂).2
        rw [← Fin.snoc_init_self h₁, ← Fin.snoc_init_self h₂, heq, hl₁, hl₂])
      (fun hist _ ↦ ⟨Fin.snoc hist (some j),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.snoc_last _ _⟩,
        Fin.init_snoc _ _⟩)
  rw [hbij, Finset.card_univ, card_nodes_at_height]

/-- Prefix restriction of a bid profile to the first `k` items. -/
def restrictBids {n m k : ℕ} (bids : BidProfile n m) (hk : k ≤ m) : BidProfile n k :=
  fun i r ↦ bids i (r.castLE hk)

/-- The product of edge weights along the root-to-`hist` path equals the probability mass of
`hist` under the `k`-round prefix Weighted Balanced LIKE trace distribution. -/
theorem pathProb_eq_tracePMF_toReal {n m : ℕ} (w : Entitlements n) (bids : BidProfile n m) :
    ∀ {k : ℕ} (hk : k ≤ m) (hist : Trace n k),
      pathProb w bids hk hist =
        (weightedBalancedLikeTracePMF w (restrictBids bids hk) hist).toReal
  | 0, _, hist => by
    have hEq : hist = Fin.elim0 := Subsingleton.elim _ _
    subst hEq
    rw [pathProb, weightedBalancedLikeTracePMF_zero]
    simp
  | k + 1, hk, hist => by
    rw [pathProb, pathProb_eq_tracePMF_toReal w bids (Nat.le_of_succ_le hk) (Fin.init hist),
      weightedBalancedLikeTracePMF_succ_apply_toReal]
    have hb_eq : bidders (restrictBids bids hk) (Fin.last k) = bidders bids ⟨k, hk⟩ :=
      bidders_ext fun _ ↦ rfl
    have hrest : (fun i (r : Fin k) ↦ restrictBids bids hk i r.castSucc) =
        restrictBids bids (Nat.le_of_succ_le hk) := rfl
    rw [hrest, hb_eq, edgeWeight]

private theorem itemWinProb_weightedBalancedLike_prefix {n : ℕ} (w : Entitlements n) :
    ∀ {m : ℕ} (bids : BidProfile n m) (k : Fin m) (j : Fin n),
      itemWinProb (weightedBalancedLikeTracePMF w bids) k j =
        itemWinProb (weightedBalancedLikeTracePMF w (restrictBids bids k.isLt))
          (Fin.last k.val) j
  | 0, _, k, _ => k.elim0
  | m + 1, bids, k, j => by
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · rfl
    · rw [itemWinProb_weightedBalancedLikeTracePMF_castSucc]
      exact itemWinProb_weightedBalancedLike_prefix w (fun i r ↦ bids i r.castSucc) k' j

/-- The probability `P(F_k, j)` that agent `j` receives item `k` under Weighted Balanced LIKE
equals the sum of `pathProb` over all `receivedStates n k j` (`main.tex:540`). -/
theorem itemWinProb_weightedBalancedLike_eq_sum_pathProb {n m : ℕ}
    (w : Entitlements n) (bids : BidProfile n m) (k : Fin m) (j : Fin n) :
    itemWinProb (weightedBalancedLikeTracePMF w bids) k j =
      ∑ hist ∈ receivedStates n k j, pathProb w bids k.isLt hist := by
  rw [itemWinProb_weightedBalancedLike_prefix w bids k j, itemWinProb_eq_sum, receivedStates,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun hist _ ↦ ?_
  split_ifs
  · exact (pathProb_eq_tracePMF_toReal w bids k.isLt hist).symm
  · rfl

/-- Expected utility in Weighted Balanced LIKE expressed via game-tree path weight sums
(`main.tex:540`). -/
theorem expectedUtility_weightedBalancedLike_eq_sum_pathProb {n m : ℕ}
    (w : Entitlements n) (bids : BidProfile n m) (W : AdditiveValuation n m ℝ) (i j : Fin n) :
    expectedUtility (weightedBalancedLikePMF w bids) W i j =
      ∑ k : Fin m, (∑ hist ∈ receivedStates n k j, pathProb w bids k.isLt hist) * W.weight i k := by
  rw [weightedBalancedLikePMF_eq_map, expectedUtility_eq_sum_itemWinProb]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [itemWinProb_weightedBalancedLike_eq_sum_pathProb]

/-- Worked Figure 1 calculation (`main.tex:545`): for `2` equal-entitlement agents who both bid
for both items, the game-tree path sum for agent `0` receiving item `1` equals `1 / 2`. -/
theorem figure1_item2_expectedUtility :
    let bids : BidProfile 2 2 := fun _ _ ↦ true
    ∑ hist ∈ receivedStates 2 (1 : Fin 2) (0 : Fin 2),
      pathProb (Entitlements.equal 2) bids (1 : Fin 2).isLt hist = 1 / 2 := by
  intro bids
  have h1 : ∀ (o : Option (Fin 2)),
      edgeWeight (Entitlements.equal 2) bids (0 : Fin 2) Fin.elim0 o =
        match o with | none => 0 | some _ => 1 / 2 := by
    intro o
    have hB : (bidders bids 0).Nonempty := ⟨0, by simp [bids]⟩
    have hmin : minLoadBidders (Entitlements.equal 2) (prefixCounts (Fin.elim0 : Trace 2 0))
        (bidders bids 0) hB = Finset.univ := by
      ext a
      rw [mem_minLoadBidders_iff]
      simp [bids]
    cases o with
    | none =>
      simp [edgeWeight, weightedBalancedLikeStepPMF_apply_none _ _ hB]
    | some a =>
      rw [edgeWeight, weightedBalancedLikeStepPMF_apply_some_toReal _ _ _ hB, hmin]
      simp
  have h2 : ∀ (o : Option (Fin 2)),
      edgeWeight (Entitlements.equal 2) bids (1 : Fin 2) (fun _ ↦ o) (some 0) =
        match o with | none => 1 / 2 | some 0 => 0 | some 1 => 1 := by
    intro o
    have hB : (bidders bids 1).Nonempty := ⟨0, by simp [bids]⟩
    rw [edgeWeight, weightedBalancedLikeStepPMF_apply_some_toReal _ _ _ hB]
    cases o with
    | none =>
      have hmin : minLoadBidders (Entitlements.equal 2)
          (prefixCounts (fun _ : Fin 1 ↦ (none : Option (Fin 2))))
          (bidders bids 1) hB = Finset.univ := by
        ext a
        rw [mem_minLoadBidders_iff]
        simp [bids, prefixCounts_one]
      simp [hmin]
    | some a =>
      fin_cases a
      · have hnot : (0 : Fin 2) ∉ minLoadBidders (Entitlements.equal 2)
            (prefixCounts (fun _ : Fin 1 ↦ some (0 : Fin 2))) (bidders bids 1) hB := by
          rw [mem_minLoadBidders_iff]
          rintro ⟨_, hle⟩
          have h10 := hle 1 (by simp [bids])
          simp [prefixCounts_one] at h10
          norm_num at h10
        change (if 0 ∈ minLoadBidders (Entitlements.equal 2)
          (prefixCounts (fun _ : Fin 1 ↦ some (0 : Fin 2))) (bidders bids 1) hB then _ else 0) = 0
        simp [hnot]
      · have hmin : minLoadBidders (Entitlements.equal 2)
            (prefixCounts (fun _ : Fin 1 ↦ some (1 : Fin 2))) (bidders bids 1) hB = {0} := by
          ext x
          rw [mem_minLoadBidders_iff]
          fin_cases x
          · refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨by simp [bids], fun l _ ↦ ?_⟩⟩
            fin_cases l <;> simp [prefixCounts_one]
          · constructor
            · rintro ⟨_, hle⟩
              have h01 := hle 0 (by simp [bids])
              simp [prefixCounts_one] at h01
              norm_num at h01
            · intro hx; exact absurd hx (by decide)
        change (if 0 ∈ minLoadBidders (Entitlements.equal 2)
          (prefixCounts (fun _ : Fin 1 ↦ some (1 : Fin 2))) (bidders bids 1) hB then _ else 0) = 1
        simp [hmin]
  have hbij : ∑ hist ∈ receivedStates 2 (1 : Fin 2) (0 : Fin 2),
      pathProb (Entitlements.equal 2) bids (1 : Fin 2).isLt hist =
      ∑ o : Option (Fin 2),
        edgeWeight (Entitlements.equal 2) bids 0 Fin.elim0 o *
          edgeWeight (Entitlements.equal 2) bids 1 (fun _ ↦ o) (some 0) := by
    refine Finset.sum_bij (fun hist _ ↦ hist 0)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun h₁ mh₁ h₂ mh₂ heq ↦ by
        have hl₁ : h₁ 1 = some 0 := (Finset.mem_filter.1 mh₁).2
        have hl₂ : h₂ 1 = some 0 := (Finset.mem_filter.1 mh₂).2
        funext r
        fin_cases r
        · exact heq
        · exact hl₁.trans hl₂.symm)
      (fun o _ ↦ ⟨Fin.snoc (fun _ : Fin 1 ↦ o) (some 0),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.snoc_last _ _⟩,
        by simp [Fin.snoc]⟩)
      (fun hist mh ↦ by
        have hl : hist (Fin.last 1) = some 0 := (Finset.mem_filter.1 mh).2
        have hinit : Fin.init hist = fun _ : Fin 1 ↦ hist 0 := by
          funext r; fin_cases r; rfl
        have hinit0 : Fin.init (fun _ : Fin 1 ↦ hist 0) = Fin.elim0 := Subsingleton.elim _ _
        simp only [pathProb, one_mul, hinit, hinit0, hl]
        rfl)
  rw [hbij, Fintype.sum_option, Fin.sum_univ_two]
  simp only [h1, h2]
  norm_num

end Papers.arxiv_2304_08864
