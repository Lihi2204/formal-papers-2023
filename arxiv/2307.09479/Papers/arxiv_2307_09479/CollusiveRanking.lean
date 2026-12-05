module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipankar Das, "A Model of Competitive
   Assortment Planning Algorithm", arXiv:2307.09479 (v1), https://arxiv.org/abs/2307.09479.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09479.Defs
public import Papers.arxiv_2307_09479.Shortlisting
public import Papers.arxiv_2307_09479.CascadeRevenue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collusive vs. Competitive Assortment Ranking (Propositions 1, 2, 3 and Lemma 1)

This module unifies the two-stage review-threshold shortlisting from `Shortlisting` with the
sequential cascade choice and global Lemma 1 revenue model from `CascadeRevenue`, and formalizes
Propositions 1, 2, and 3 on equal market access, viewing invariance, middle-slot collusive
replacement, and own-brand self-preferencing incentives from Dipankar Das, *A Model of Competitive
Assortment Planning Algorithm* (`arXiv:2307.09479v1`), under standard Lean axioms.

## Main declarations

* `proposition1_equal_access_and_customer_exposure`,
  `proposition1_isStageTwoRanked_equal_access`,
  `proposition1_iterativeStageTwoSelect_exposure`,
  `proposition1_viewingProb_swapSlots_invariance`: Equal market access across qualified vendors,
  strictly positive customer viewing/purchase exposure, and viewing-probability swap invariance for
  **Proposition 1**.
* `lemma1_proposition1_twoStage_optimal_assortment`,
  `lemma1_isStageTwoRanked_maximizes_revenue`,
  `lemma1_proposition1_global_twoStage_equivalence`: Combined two-stage optimality connecting
  `IsStageTwoRanked` with global permutation optimality from **Lemma 1**.
* `proposition2_thirdSlotPurchaseProb_lt`, `proposition2_thirdSlotPurchaseProb_lt_iff`,
  `proposition2_purchaseProb_increase`, `viewingProb_lt_of_replace_earlier`,
  `slotPurchaseProb_lt_of_replace_earlier`, `ProductCatalog.proposition2_slotPurchaseProb_lt`,
  `ProductCatalog.proposition2_threeSlot_lt`: **Proposition 2** and its $m$-slot and catalog
  generalizations showing that replacing an earlier slot with a lower-demand product strictly boosts
  subsequent purchase probability.
* `threeSlotRevenue_replace_middle_sub`, `threeSlotRevenue_lt_replace_middle_iff`,
  `threeSlotRevenue_lt_of_slot2_revenue_lt`, `proposition3_collusive_revenue_lt`,
  `proposition3_collusive_revenue_lt_of_equal_commission`,
  `ProductCatalog.proposition3_collusive_revenue_lt`,
  `ProductCatalog.proposition3_collusive_revenue_lt_of_equal_commission`,
  `proposition3_proof_step_counterexample`, `proposition3_ownBrand_collusive_incentive`:
  **Proposition 3** proving expected revenue loss from non-collusive middle-slot replacement, exact
  spillover-vs-slot2 iff condition, sharpened counterexample to the Appendix necessity claim, and
  own-brand collusive self-preferencing incentive.

## Source correspondence

* Section 3.2.3 and Mathematical Appendix, Lemma 1 and Proposition 1
  (`manuscript.tex:233–274, 295–337`): `proposition1_equal_access_and_customer_exposure`,
  `proposition1_isStageTwoRanked_equal_access`, `proposition1_iterativeStageTwoSelect_exposure`,
  `proposition1_viewingProb_swapSlots_invariance`,
  `lemma1_proposition1_twoStage_optimal_assortment`, `lemma1_isStageTwoRanked_maximizes_revenue`.
* Section 3.3 and Mathematical Appendix, Proposition 2 (`manuscript.tex:277–283, 339–358`):
  `slotPurchaseProb_two_eq_thirdSlotPurchaseProb`, `thirdSlotPurchaseProb_eq_sub_mul`,
  `thirdSlotPurchaseProb_replace_middle_sub`, `proposition2_thirdSlotPurchaseProb_lt`,
  `proposition2_purchaseProb_increase`, `viewingProb_lt_of_replace_earlier`,
  `slotPurchaseProb_lt_of_replace_earlier`, `ProductCatalog.proposition2_slotPurchaseProb_lt`.
* Section 3.3 and Mathematical Appendix, Proposition 3 (`manuscript.tex:284–290, 360–376`):
  `cascadeRevenueFixed_three_eq_threeSlotRevenue`, `threeSlotRevenue_replace_middle_sub`,
  `threeSlotRevenue_lt_replace_middle_iff`, `threeSlotRevenue_lt_of_slot2_revenue_lt`,
  `proposition3_collusive_revenue_lt`, `ProductCatalog.proposition3_collusive_revenue_lt`,
  `proposition3_proof_step_counterexample`, `proposition3_ownBrand_collusive_incentive`.

## Formalization Notes

* In Section 3.3 Remarks (`manuscript.tex:290`) and the Appendix proof of Proposition 3
  (`manuscript.tex:375`), the text states that achieving
  $\mathcal{R}(\sigma^2, 3) > \mathcal{R}(\sigma^1, 3)$ when replacing product $2$ by a
  lower-demand product $4$ ($\lambda_4 < \lambda_2$) requires the slot-2 inequality
  $\lambda_4 p_4 \omega_4 > \lambda_2 p_2 \omega_2$. While $\lambda_4 p_4 \omega_4 >
  \lambda_2 p_2 \omega_2$ is sufficient (`threeSlotRevenue_lt_of_slot2_revenue_lt`), the exact iff
  condition is $\lambda_2 p_2 \omega_2 - \lambda_4 p_4 \omega_4 <
  (\lambda_2 - \lambda_4)\lambda_3 p_3 \omega_3$ (`threeSlotRevenue_lt_replace_middle_iff`).
  Theorem `proposition3_proof_step_counterexample` exhibits parameters satisfying all standing
  assumptions—including $p_4 < p_2$ and uniform commissions $\omega_k = 1$—where
  $\lambda_4 p_4 \omega_4 < \lambda_2 p_2 \omega_2$ yet
  $\mathcal{R}(\sigma^2, 3) > \mathcal{R}(\sigma^1, 3)$, while `proposition3_collusive_revenue_lt`
  proves Proposition 3 under $p_3 \omega_3 \le p_2 \omega_2$ and $p_4 \omega_4 \le p_2 \omega_2$.
-/

public section

namespace Papers.arxiv_2307_09479

variable {K : ℕ}

/-! ### Section 1: Proposition 1 (Equal Access & Exposure) and Two-Stage Lemma 1 Integration -/

/-- Equal market access and positive customer exposure under two-stage review-threshold
shortlisting (Proposition 1): when every displayed product `k < min y M` meets both review-count
thresholds and has conditional purchase probability in `(0, 1)`, every displayed product satisfies
$n_{\sigma(k)} \ge \tilde{n}(S_0)$ and $n_{\sigma(k)} \ge \breve{n}(S_1)$, is inspected with
strictly positive viewing probability $\Pr_{\sigma(k)}(\sigma) > 0$, and is purchased with strictly
positive unconditional probability $\Pr_{\sigma(k)}(\sigma)\lambda_{\sigma(k)} > 0$. -/
theorem proposition1_equal_access_and_customer_exposure
    (C : ProductCatalog K) (σ : ℕ → Fin K) (S₀ S₁ : Finset (Fin K)) {M y : ℕ}
    (hthresh : ∀ k < min y M, C.MeetsTwoStageThresholds S₀ S₁ (σ k))
    (hlam : ∀ k < min y M, 0 < C.purchaseProb (σ k) ∧ C.purchaseProb (σ k) < 1)
    {k : ℕ} (hk : k < min y M) :
    C.stageOneThreshold S₀ ≤ (C.reviewCount (σ k) : ℝ) ∧
      C.stageTwoThreshold S₁ ≤ (C.reviewCount (σ k) : ℝ) ∧
      0 < C.viewingProb σ k ∧
      0 < C.slotPurchaseProb σ k := by
  have htk := hthresh k hk
  have hprev : ∀ i < k, C.purchaseProb (σ i) < 1 :=
    fun i hi ↦ (hlam i (hi.trans hk)).2
  refine ⟨htk.stageOneThreshold_le, htk.stageTwoThreshold_le, ?_, ?_⟩
  · rw [ProductCatalog.viewingProb_def]
    exact viewingProb_pos hprev
  · rw [ProductCatalog.slotPurchaseProb_def]
    exact slotPurchaseProb_pos hprev (hlam k hk).1

/-- Every element of a Stage 2 ranked list `L` built on `C.stageOneShortlist S₀` satisfies
`C.MeetsTwoStageThresholds S₀ (C.stageOneShortlist S₀)`. -/
theorem isStageTwoRanked_meetsTwoStageThresholds
    (C : ProductCatalog K) (S₀ : Finset (Fin K)) {L : List (Fin K)}
    (hL : IsStageTwoRanked (C.stageOneShortlist S₀) C.price C.purchaseProb C.reviewCount L)
    {a : Fin K} (ha : a ∈ L) :
    C.MeetsTwoStageThresholds S₀ (C.stageOneShortlist S₀) a := by
  rw [ProductCatalog.meetsTwoStageThresholds_def, ProductCatalog.stageTwoShortlist_def]
  exact ⟨hL.mem_stageOne ha, hL.mem_shortlist ha⟩

/-- Proposition 1 for a Stage 2 ranked list `L` on `S₁ = C.stageOneShortlist S₀`: any ranking
`σ` displaying `L` on the active slots `k < min y M` (`min y M ≤ L.length`) grants equal access
above both review thresholds and strictly positive customer viewing and purchase exposure. -/
theorem proposition1_isStageTwoRanked_equal_access
    (C : ProductCatalog K) (S₀ : Finset (Fin K)) {L : List (Fin K)}
    (hL : IsStageTwoRanked (C.stageOneShortlist S₀) C.price C.purchaseProb C.reviewCount L)
    (σ : ℕ → Fin K) {M y : ℕ} (hlen : min y M ≤ L.length)
    (hσ : ∀ k, (hk : k < min y M) → σ k = L[k]'(lt_of_lt_of_le hk hlen))
    (hlam : ∀ a ∈ L, 0 < C.purchaseProb a ∧ C.purchaseProb a < 1)
    {k : ℕ} (hk : k < min y M) :
    C.stageOneThreshold S₀ ≤ (C.reviewCount (σ k) : ℝ) ∧
      C.stageTwoThreshold (C.stageOneShortlist S₀) ≤ (C.reviewCount (σ k) : ℝ) ∧
      0 < C.viewingProb σ k ∧
      0 < C.slotPurchaseProb σ k := by
  have hmem : ∀ j, (hj : j < min y M) → σ j ∈ L := fun j hj ↦ by
    rw [hσ j hj]
    exact List.getElem_mem (lt_of_lt_of_le hj hlen)
  exact proposition1_equal_access_and_customer_exposure C σ S₀ (C.stageOneShortlist S₀)
    (fun j hj ↦ isStageTwoRanked_meetsTwoStageThresholds C S₀ hL (hmem j hj))
    (fun j hj ↦ hlam (σ j) (hmem j hj)) hk

/-- Proposition 1 exposure for rankings produced by `iterativeStageTwoSelect` on
`C.stageOneShortlist S₀`: every displayed product meets the Stage 1 threshold and receives
strictly positive viewing and purchase probabilities. -/
theorem proposition1_iterativeStageTwoSelect_exposure
    (C : ProductCatalog K) (S₀ : Finset (Fin K)) (σ : ℕ → Fin K) {M y : ℕ}
    (hlen : min y M ≤
      (iterativeStageTwoSelect (C.stageOneShortlist S₀)
        C.price C.purchaseProb C.reviewCount).length)
    (hσ : ∀ k, (hk : k < min y M) →
      σ k = (iterativeStageTwoSelect (C.stageOneShortlist S₀)
        C.price C.purchaseProb C.reviewCount)[k]'(lt_of_lt_of_le hk hlen))
    (hlam : ∀ a ∈ C.stageOneShortlist S₀, 0 < C.purchaseProb a ∧ C.purchaseProb a < 1)
    {k : ℕ} (hk : k < min y M) :
    C.stageOneThreshold S₀ ≤ (C.reviewCount (σ k) : ℝ) ∧
      0 < C.viewingProb σ k ∧
      0 < C.slotPurchaseProb σ k := by
  have hmem : ∀ j, (hj : j < min y M) → σ j ∈ C.stageOneShortlist S₀ := by
    intro j hj
    have hjL : σ j ∈
        iterativeStageTwoSelect (C.stageOneShortlist S₀) C.price C.purchaseProb C.reviewCount := by
      rw [hσ j hj]
      exact List.getElem_mem (lt_of_lt_of_le hj hlen)
    exact mem_iterativeStageTwoSelect_subset (C.stageOneShortlist S₀)
      C.price C.purchaseProb C.reviewCount (σ j) hjL
  have hkS₁ := C.mem_stageOneShortlist.mp (hmem k hk)
  have hprev : ∀ i < k, C.purchaseProb (σ i) < 1 :=
    fun i hi ↦ (hlam (σ i) (hmem i (hi.trans hk))).2
  refine ⟨hkS₁.2, ?_, ?_⟩
  · rw [ProductCatalog.viewingProb_def]
    exact viewingProb_pos hprev
  · rw [ProductCatalog.slotPurchaseProb_def]
    exact slotPurchaseProb_pos hprev (hlam (σ k) (hmem k hk)).1

/-- Viewing-probability invariance under adjacent-slot transpositions for catalog rankings
(Proposition 1 Part 2): swapping slots `i` and `i + 1` leaves `C.viewingProb σ k` unchanged at
every slot $k \ne i + 1$, and (when earlier slots have conditional purchase probability strictly
below `1`) leaves `C.viewingProb σ (i + 1)` unchanged if and only if
$\lambda_{\sigma(i)} = \lambda_{\sigma(i+1)}$. -/
theorem proposition1_viewingProb_swapSlots_invariance
    (C : ProductCatalog K) (σ : ℕ → Fin K) (i : ℕ)
    (hprev : ∀ s < i, C.purchaseProb (σ s) < 1) :
    (∀ k, k ≠ i + 1 → C.viewingProb (swapSlots i σ) k = C.viewingProb σ k) ∧
      (C.viewingProb (swapSlots i σ) (i + 1) = C.viewingProb σ (i + 1) ↔
        C.purchaseProb (σ i) = C.purchaseProb (σ (i + 1))) := by
  have hcomp :
      (fun s ↦ C.purchaseProb (swapSlots i σ s)) =
        swapSlots i (fun s ↦ C.purchaseProb (σ s)) :=
    (swapSlots_comp i C.purchaseProb σ).symm
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · simp only [ProductCatalog.viewingProb_def, hcomp]
    exact viewingProb_swapSlots_eq i (fun s ↦ C.purchaseProb (σ s)) hk
  · simp only [ProductCatalog.viewingProb_def, hcomp]
    exact viewingProb_swapSlots_succ_eq_iff_of_lt_one i (fun s ↦ C.purchaseProb (σ s)) hprev

/-- Unified two-stage competitive assortment optimality theorem (Lemma 1 + Proposition 1): if a
ranking $\sigma$ of products meeting both Stage 1 and Stage 2 thresholds maximizes expected platform
revenue $\mathcal{R}(\sigma, y)$ among all active-slot permutations and $\lambda_k \in (0, 1)$,
then:
1. Every displayed product $\sigma(k)$ ($k < \min(y, M)$) meets both thresholds
   $n_{\sigma(k)} \ge \tilde{n}(S_0)$ and $n_{\sigma(k)} \ge \breve{n}(S_1)$ with strictly
   positive viewing and purchase probabilities;
2. Displayed products are ordered in descending order of per-sale platform revenue
   $p_{\sigma(i+1)}\omega_{\sigma(i+1)} \le p_{\sigma(i)}\omega_{\sigma(i)}$;
3. Under any uniform positive commission rate $\omega_0 > 0$, displayed products are ordered in
   descending order of price $p_{\sigma(i+1)} \le p_{\sigma(i)}$. -/
theorem lemma1_proposition1_twoStage_optimal_assortment
    (C : ProductCatalog K) (σ : ℕ → Fin K) (S₀ S₁ : Finset (Fin K)) {M y : ℕ}
    (hthresh : ∀ k < min y M, C.MeetsTwoStageThresholds S₀ S₁ (σ k))
    (hlam : ∀ k, 0 < C.purchaseProb k ∧ C.purchaseProb k < 1)
    (hopt : ∀ π : Equiv.Perm ℕ, (∀ k, min y M ≤ k → π k = k) →
      C.expectedRevenueFixed (σ ∘ π) M y ≤ C.expectedRevenueFixed σ M y) :
    (∀ k < min y M,
      C.stageOneThreshold S₀ ≤ (C.reviewCount (σ k) : ℝ) ∧
        C.stageTwoThreshold S₁ ≤ (C.reviewCount (σ k) : ℝ) ∧
        0 < C.viewingProb σ k ∧
        0 < C.slotPurchaseProb σ k) ∧
    (∀ i, i + 1 < min y M →
      C.unitPlatformRevenue (σ (i + 1)) ≤ C.unitPlatformRevenue (σ i)) ∧
    (∀ ω₀ : ℝ, 0 < ω₀ → (∀ k < min y M, C.commissionShare (σ k) = ω₀) →
      ∀ i, i + 1 < min y M → C.price (σ (i + 1)) ≤ C.price (σ i)) := by
  refine ⟨fun k hk ↦ ?_, fun i hi ↦ ?_, fun ω₀ hω₀ hω i hi ↦ ?_⟩
  · exact proposition1_equal_access_and_customer_exposure C σ S₀ S₁ hthresh
      (fun j _ ↦ hlam (σ j)) hk
  · exact lemma1_optimal_descending_unitPlatformRevenue C σ hopt hlam hi
  · exact lemma1_optimal_descending_price C σ hω₀ hω hopt hlam hi

/-- Any Stage 2 ranked list `L` (`IsStageTwoRanked`) globally maximizes fixed-attention platform
revenue across all permutations of its displayed slots whenever products have $\lambda_k \in (0, 1)$
and a uniform non-negative commission share $\omega_k = \omega_0 \ge 0$. -/
theorem lemma1_isStageTwoRanked_maximizes_revenue
    (C : ProductCatalog K) (S₁ : Finset (Fin K)) {L : List (Fin K)}
    (hL : IsStageTwoRanked S₁ C.price C.purchaseProb C.reviewCount L)
    (σ : ℕ → Fin K) {M y : ℕ} (hlen : min y M ≤ L.length)
    (hσ : ∀ k, (hk : k < min y M) → σ k = L[k]'(lt_of_lt_of_le hk hlen))
    {ω₀ : ℝ} (hω₀ : 0 ≤ ω₀) (hω : ∀ k, C.commissionShare k = ω₀)
    (hlam : ∀ k, 0 < C.purchaseProb k ∧ C.purchaseProb k < 1)
    (π : Equiv.Perm ℕ) (hfix : ∀ k, min y M ≤ k → π k = k) :
    C.expectedRevenueFixed (σ ∘ π) M y ≤ C.expectedRevenueFixed σ M y := by
  refine lemma1_descending_maximizes_revenue_perm C σ (fun i j hij hj ↦ ?_) hlam π hfix
  have hi : i < min y M := hij.trans hj
  have hp : C.price (L[j]'(lt_of_lt_of_le hj hlen)) ≤
      C.price (L[i]'(lt_of_lt_of_le hi hlen)) :=
    hL.price_ge_of_le hij.le (lt_of_lt_of_le hj hlen)
  rw [hσ i hi, hσ j hj, ProductCatalog.unitPlatformRevenue_def,
    ProductCatalog.unitPlatformRevenue_def, hω _, hω _]
  exact mul_le_mul_of_nonneg_right hp hω₀

/-- Full global equivalence between Stage 2 descending price order and revenue maximization across
all active-slot permutations under uniform positive commission shares $\omega_k = \omega_0 > 0$. -/
theorem lemma1_proposition1_global_twoStage_equivalence
    (C : ProductCatalog K) (σ : ℕ → Fin K) {M y : ℕ} {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (hω : ∀ k, C.commissionShare k = ω₀)
    (hlam : ∀ k, 0 < C.purchaseProb k ∧ C.purchaseProb k < 1) :
    (∀ π : Equiv.Perm ℕ, (∀ k, min y M ≤ k → π k = k) →
      C.expectedRevenueFixed (σ ∘ π) M y ≤ C.expectedRevenueFixed σ M y) ↔
    (∀ i, i + 1 < min y M → C.price (σ (i + 1)) ≤ C.price (σ i)) := by
  rw [lemma1_descending_maximizes_revenue_iff C σ hlam]
  refine forall₂_congr fun i _ ↦ ?_
  rw [ProductCatalog.unitPlatformRevenue_def, ProductCatalog.unitPlatformRevenue_def, hω _, hω _]
  exact mul_le_mul_iff_left₀ hω₀

/-! ### Section 2: Middle-Slot Replacement and Subsequent Purchase Probability (Proposition 2) -/

/-- Agreement between `slotPurchaseProb lam 2` and `thirdSlotPurchaseProb`. -/
theorem slotPurchaseProb_two_eq_thirdSlotPurchaseProb (lam : ℕ → ℝ) :
    slotPurchaseProb lam 2 = thirdSlotPurchaseProb (lam 0) (lam 1) (lam 2) := by
  rw [slotPurchaseProb_two, thirdSlotPurchaseProb_def]

/-- Algebraic expansion of `thirdSlotPurchaseProb` into the factored form
$(\lambda_3 - \lambda_1 \lambda_3)(1 - \lambda_2)$. -/
theorem thirdSlotPurchaseProb_eq_sub_mul (lam₁ lam₂ lam₃ : ℝ) :
    thirdSlotPurchaseProb lam₁ lam₂ lam₃ = (lam₃ - lam₁ * lam₃) * (1 - lam₂) := by
  rw [thirdSlotPurchaseProb_def]
  ring

/-- Exact change in the third-slot purchase probability when the middle product (with purchase
probability $\lambda_2$) is replaced by another product (with purchase probability $\lambda_4$). -/
theorem thirdSlotPurchaseProb_replace_middle_sub (lam₁ lam₂ lam₃ lam₄ : ℝ) :
    thirdSlotPurchaseProb lam₁ lam₄ lam₃ - thirdSlotPurchaseProb lam₁ lam₂ lam₃ =
      (1 - lam₁) * (lam₂ - lam₄) * lam₃ := by
  rw [thirdSlotPurchaseProb_def, thirdSlotPurchaseProb_def]
  ring

/-- When $\lambda_1 < 1$ and $\lambda_3 > 0$, replacing the middle product ($\lambda_2$) by a
lower-demand product ($\lambda_4 < \lambda_2$) strictly increases the purchase probability of the
third product. -/
theorem proposition2_thirdSlotPurchaseProb_lt {lam₁ lam₂ lam₃ lam₄ : ℝ}
    (hlam₁ : lam₁ < 1) (hlam₃ : 0 < lam₃) (hlam₄₂ : lam₄ < lam₂) :
    thirdSlotPurchaseProb lam₁ lam₂ lam₃ < thirdSlotPurchaseProb lam₁ lam₄ lam₃ := by
  rw [← sub_pos, thirdSlotPurchaseProb_replace_middle_sub]
  have h1 : 0 < 1 - lam₁ := sub_pos.mpr hlam₁
  have h2 : 0 < lam₂ - lam₄ := sub_pos.mpr hlam₄₂
  positivity

/-- Necessary and sufficient condition for middle-slot replacement to strictly increase the third
product's purchase probability when $\lambda_1 < 1$ and $\lambda_3 > 0$. -/
theorem proposition2_thirdSlotPurchaseProb_lt_iff {lam₁ lam₂ lam₃ lam₄ : ℝ}
    (hlam₁ : lam₁ < 1) (hlam₃ : 0 < lam₃) :
    thirdSlotPurchaseProb lam₁ lam₂ lam₃ < thirdSlotPurchaseProb lam₁ lam₄ lam₃ ↔
      lam₄ < lam₂ := by
  rw [← sub_pos, thirdSlotPurchaseProb_replace_middle_sub]
  have h1 : 0 < 1 - lam₁ := sub_pos.mpr hlam₁
  have hpos : 0 < (1 - lam₁) * lam₃ := mul_pos h1 hlam₃
  have hrew : (1 - lam₁) * (lam₂ - lam₄) * lam₃ = ((1 - lam₁) * lam₃) * (lam₂ - lam₄) := by ring
  rw [hrew, mul_pos_iff_of_pos_left hpos, sub_pos]

/-- **Proposition 2**: for four products ordered in descending demand
$0 \le \lambda_4 < \lambda_3 < \lambda_2 < \lambda_1 < 1$, replacing product $2$ in the middle
slot of list $(1, 2, 3)$ by the lower-ranked product $4$ to form $(1, 4, 3)$ yields a strictly
positive baseline third-slot purchase probability and strictly increases product $3$'s purchase
probability in both product and factored forms:
$(\lambda_3 - \lambda_1\lambda_3)(1 - \lambda_2) <
(\lambda_3 - \lambda_1\lambda_3)(1 - \lambda_4)$. -/
theorem proposition2_purchaseProb_increase {lam₁ lam₂ lam₃ lam₄ : ℝ}
    (hlam₄ : 0 ≤ lam₄) (h₄₃ : lam₄ < lam₃) (h₃₂ : lam₃ < lam₂)
    (h₂₁ : lam₂ < lam₁) (hlam₁ : lam₁ < 1) :
    0 < thirdSlotPurchaseProb lam₁ lam₂ lam₃ ∧
      thirdSlotPurchaseProb lam₁ lam₂ lam₃ < thirdSlotPurchaseProb lam₁ lam₄ lam₃ ∧
      (lam₃ - lam₁ * lam₃) * (1 - lam₂) < (lam₃ - lam₁ * lam₃) * (1 - lam₄) := by
  have hlam₃ : 0 < lam₃ := lt_of_le_of_lt hlam₄ h₄₃
  have hlam₄₂ : lam₄ < lam₂ := lt_trans h₄₃ h₃₂
  have hlam₂_lt_one : lam₂ < 1 := lt_trans h₂₁ hlam₁
  have hpos : 0 < thirdSlotPurchaseProb lam₁ lam₂ lam₃ := by
    rw [thirdSlotPurchaseProb_def]
    exact mul_pos (mul_pos (sub_pos.mpr hlam₁) (sub_pos.mpr hlam₂_lt_one)) hlam₃
  have hlt := proposition2_thirdSlotPurchaseProb_lt hlam₁ hlam₃ hlam₄₂
  refine ⟨hpos, hlt, ?_⟩
  rwa [← thirdSlotPurchaseProb_eq_sub_mul, ← thirdSlotPurchaseProb_eq_sub_mul]

/-- General $m$-slot cascade viewing-probability theorem: replacing the product at an earlier slot
$j < k$ by a product with strictly lower conditional purchase probability $\lambda'_j < \lambda_j$
(while keeping all other slots $i < k$ unchanged with $\lambda_i < 1$) strictly increases the
customer viewing probability $\Pr_{\sigma(k)}$ at slot $k$. -/
theorem viewingProb_lt_of_replace_earlier {lam lam' : ℕ → ℝ} {j k : ℕ}
    (hjk : j < k) (hlt : lam' j < lam j)
    (heq : ∀ i < k, i ≠ j → lam' i = lam i)
    (hprev : ∀ i < k, i ≠ j → lam i < 1) :
    viewingProb lam k < viewingProb lam' k := by
  rw [viewingProb_def, viewingProb_def]
  have hj_mem : j ∈ Finset.range k := Finset.mem_range.mpr hjk
  rw [← Finset.mul_prod_erase (Finset.range k) (fun i ↦ 1 - lam i) hj_mem,
    ← Finset.mul_prod_erase (Finset.range k) (fun i ↦ 1 - lam' i) hj_mem]
  have hrest_eq :
      ∏ i ∈ (Finset.range k).erase j, (1 - lam' i) =
        ∏ i ∈ (Finset.range k).erase j, (1 - lam i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hik : i < k := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
    rw [heq i hik hij]
  rw [hrest_eq]
  have hrest_pos : 0 < ∏ i ∈ (Finset.range k).erase j, (1 - lam i) := by
    apply Finset.prod_pos
    intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hik : i < k := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
    linarith [hprev i hik hij]
  exact mul_lt_mul_of_pos_right (by linarith) hrest_pos

/-- General $m$-slot cascade purchase-probability theorem: replacing the product at an earlier
slot $j < k$ by a product with strictly lower conditional purchase probability
$\lambda'_j < \lambda_j$ (while keeping all other slots $i < k$ unchanged with $\lambda_i < 1$ and
keeping slot $k$ unchanged with $\lambda_k > 0$) strictly increases the unconditional purchase
probability at slot $k$. -/
theorem slotPurchaseProb_lt_of_replace_earlier {lam lam' : ℕ → ℝ} {j k : ℕ}
    (hjk : j < k) (hlt : lam' j < lam j) (hk_eq : lam' k = lam k) (hk_pos : 0 < lam k)
    (heq : ∀ i < k, i ≠ j → lam' i = lam i)
    (hprev : ∀ i < k, i ≠ j → lam i < 1) :
    slotPurchaseProb lam k < slotPurchaseProb lam' k := by
  rw [slotPurchaseProb_def, slotPurchaseProb_def, hk_eq]
  exact mul_lt_mul_of_pos_right (viewingProb_lt_of_replace_earlier hjk hlt heq hprev) hk_pos

/-- Catalog specialization of the general $m$-slot purchase-probability boost under earlier-slot
replacement (`slotPurchaseProb_lt_of_replace_earlier`). -/
theorem ProductCatalog.proposition2_slotPurchaseProb_lt
    (C : ProductCatalog K) {σ₁ σ₂ : ℕ → Fin K} {j k : ℕ}
    (hjk : j < k) (hlt : C.purchaseProb (σ₂ j) < C.purchaseProb (σ₁ j))
    (hk_eq : σ₂ k = σ₁ k) (hk_pos : 0 < C.purchaseProb (σ₁ k))
    (heq : ∀ i < k, i ≠ j → σ₂ i = σ₁ i)
    (hprev : ∀ i < k, i ≠ j → C.purchaseProb (σ₁ i) < 1) :
    C.slotPurchaseProb σ₁ k < C.slotPurchaseProb σ₂ k := by
  simp only [ProductCatalog.slotPurchaseProb_def]
  exact slotPurchaseProb_lt_of_replace_earlier hjk hlt (congrArg C.purchaseProb hk_eq)
    hk_pos (fun i hi hij ↦ congrArg C.purchaseProb (heq i hi hij)) hprev

/-- Three-slot catalog formulation of Proposition 2 comparing rankings $\sigma^1 = (x_1, x_2, x_3)$
and $\sigma^2 = (x_1, x_4, x_3)$ at slot `2` (the third displayed product). -/
theorem ProductCatalog.proposition2_threeSlot_lt
    (C : ProductCatalog K) (σ₁ σ₂ : ℕ → Fin K)
    (h0 : σ₂ 0 = σ₁ 0) (h2 : σ₂ 2 = σ₁ 2)
    (hlam_neg : 0 ≤ C.purchaseProb (σ₂ 1))
    (h43 : C.purchaseProb (σ₂ 1) < C.purchaseProb (σ₁ 2))
    (h32 : C.purchaseProb (σ₁ 2) < C.purchaseProb (σ₁ 1))
    (h21 : C.purchaseProb (σ₁ 1) < C.purchaseProb (σ₁ 0))
    (h1_lt : C.purchaseProb (σ₁ 0) < 1) :
    0 < C.slotPurchaseProb σ₁ 2 ∧ C.slotPurchaseProb σ₁ 2 < C.slotPurchaseProb σ₂ 2 := by
  have h3_pos : 0 < C.purchaseProb (σ₁ 2) := lt_of_le_of_lt hlam_neg h43
  have h2_lt : C.purchaseProb (σ₁ 1) < 1 := lt_trans h21 h1_lt
  refine ⟨?_, ?_⟩
  · rw [ProductCatalog.slotPurchaseProb_def, slotPurchaseProb_two]
    exact mul_pos (mul_pos (sub_pos.mpr h1_lt) (sub_pos.mpr h2_lt)) h3_pos
  · exact C.proposition2_slotPurchaseProb_lt (by decide : 1 < 2) (lt_trans h43 h32) h2 h3_pos
      (fun i hi hij ↦ by
        obtain rfl : i = 0 := by omega
        exact h0)
      (fun i hi hij ↦ by
        obtain rfl : i = 0 := by omega
        exact h1_lt)

/-! ### Section 3: Collusive Replacement and Platform Expected Revenue (Proposition 3) -/

/-- Explicit agreement of `cascadeRevenueFixed` with `threeSlotRevenue` when $\min(y, M) = 3$. -/
theorem cascadeRevenueFixed_three_eq_threeSlotRevenue
    (lam p ω : ℕ → ℝ) {M y : ℕ} (h : min y M = 3) :
    cascadeRevenueFixed lam p ω M y =
      threeSlotRevenue (lam 0) (lam 1) (lam 2) (p 0) (p 1) (p 2) (ω 0) (ω 1) (ω 2) := by
  rw [cascadeRevenueFixed_def, h, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, viewingProb_zero, viewingProb_one, viewingProb_two,
    threeSlotRevenue_def]
  ring

/-- Catalog specialization of `cascadeRevenueFixed_three_eq_threeSlotRevenue`. -/
theorem ProductCatalog.expectedRevenueFixed_three_eq_threeSlotRevenue
    (C : ProductCatalog K) (σ : ℕ → Fin K) {M y : ℕ} (h : min y M = 3) :
    C.expectedRevenueFixed σ M y =
      threeSlotRevenue
        (C.purchaseProb (σ 0)) (C.purchaseProb (σ 1)) (C.purchaseProb (σ 2))
        (C.price (σ 0)) (C.price (σ 1)) (C.price (σ 2))
        (C.commissionShare (σ 0)) (C.commissionShare (σ 1)) (C.commissionShare (σ 2)) := by
  rw [ProductCatalog.expectedRevenueFixed_def]
  exact cascadeRevenueFixed_three_eq_threeSlotRevenue _ _ _ h

/-- Exact difference in three-slot expected revenue between the middle-replaced ranking
$\sigma^2 = (1, 4, 3)$ and the baseline ranking $\sigma^1 = (1, 2, 3)$:
$$\mathcal{R}(\sigma^2, 3) - \mathcal{R}(\sigma^1, 3)
  = (1 - \lambda_1)\bigl((\lambda_2 - \lambda_4)\lambda_3 p_3 \omega_3
    - (\lambda_2 p_2 \omega_2 - \lambda_4 p_4 \omega_4)\bigr).$$ -/
theorem threeSlotRevenue_replace_middle_sub
    (lam₁ lam₂ lam₃ lam₄ p₁ p₂ p₃ p₄ ω₁ ω₂ ω₃ ω₄ : ℝ) :
    threeSlotRevenue lam₁ lam₄ lam₃ p₁ p₄ p₃ ω₁ ω₄ ω₃ -
        threeSlotRevenue lam₁ lam₂ lam₃ p₁ p₂ p₃ ω₁ ω₂ ω₃ =
      (1 - lam₁) *
        ((lam₂ - lam₄) * lam₃ * p₃ * ω₃ - (lam₂ * p₂ * ω₂ - lam₄ * p₄ * ω₄)) := by
  rw [threeSlotRevenue_def, threeSlotRevenue_def]
  ring

/-- Exact necessary and sufficient condition for replacing product $2$ by product $4$ in the middle
slot to strictly increase three-slot expected revenue when $\lambda_1 < 1$: the slot-3 spillover
revenue gain $(\lambda_2 - \lambda_4)\lambda_3 p_3 \omega_3$ must strictly exceed the slot-2
direct expected revenue loss $\lambda_2 p_2 \omega_2 - \lambda_4 p_4 \omega_4$. -/
theorem threeSlotRevenue_lt_replace_middle_iff
    {lam₁ lam₂ lam₃ lam₄ p₁ p₂ p₃ p₄ ω₁ ω₂ ω₃ ω₄ : ℝ} (hlam₁ : lam₁ < 1) :
    threeSlotRevenue lam₁ lam₂ lam₃ p₁ p₂ p₃ ω₁ ω₂ ω₃ <
        threeSlotRevenue lam₁ lam₄ lam₃ p₁ p₄ p₃ ω₁ ω₄ ω₃ ↔
      lam₂ * p₂ * ω₂ - lam₄ * p₄ * ω₄ < (lam₂ - lam₄) * lam₃ * p₃ * ω₃ := by
  rw [← sub_pos, threeSlotRevenue_replace_middle_sub,
    mul_pos_iff_of_pos_left (sub_pos.mpr hlam₁), sub_pos]

/-- Sufficiency of the slot-2 expected revenue condition: when $\lambda_1 < 1$,
$\lambda_4 < \lambda_2$, $\lambda_3 p_3 \omega_3 \ge 0$, and the replacement product $4$ earns
strictly larger single-slot expected platform revenue than product $2$
($\lambda_2 p_2 \omega_2 < \lambda_4 p_4 \omega_4$), the distorted ranking $\sigma^2 = (1, 4, 3)$
achieves strictly larger three-slot expected revenue than $\sigma^1 = (1, 2, 3)$. -/
theorem threeSlotRevenue_lt_of_slot2_revenue_lt
    {lam₁ lam₂ lam₃ lam₄ p₁ p₂ p₃ p₄ ω₁ ω₂ ω₃ ω₄ : ℝ}
    (hlam₁ : lam₁ < 1) (hlam₄₂ : lam₄ < lam₂) (h3 : 0 ≤ lam₃ * p₃ * ω₃)
    (hslot2 : lam₂ * p₂ * ω₂ < lam₄ * p₄ * ω₄) :
    threeSlotRevenue lam₁ lam₂ lam₃ p₁ p₂ p₃ ω₁ ω₂ ω₃ <
      threeSlotRevenue lam₁ lam₄ lam₃ p₁ p₄ p₃ ω₁ ω₄ ω₃ := by
  rw [threeSlotRevenue_lt_replace_middle_iff hlam₁]
  have hdiff : 0 < lam₂ - lam₄ := sub_pos.mpr hlam₄₂
  have hspill : 0 ≤ (lam₂ - lam₄) * lam₃ * p₃ * ω₃ := by
    have : (lam₂ - lam₄) * lam₃ * p₃ * ω₃ = (lam₂ - lam₄) * (lam₃ * p₃ * ω₃) := by ring
    rw [this]
    exact mul_nonneg hdiff.le h3
  linarith

/-- **Proposition 3**: under $0 \le \lambda_4 < \lambda_3 < \lambda_2 < \lambda_1 < 1$ and
per-sale revenue dominance $0 < p_2 \omega_2$, $0 \le p_3 \omega_3 \le p_2 \omega_2$, and
$p_4 \omega_4 \le p_2 \omega_2$, replacing product $2$ in the middle slot by the lower-ranked
product $4$:
1. Strictly increases the purchase probability of product $3$ in the third slot;
2. Weakly increases the third-slot expected revenue contribution; and
3. Strictly decreases total three-slot expected platform revenue
   $\mathcal{R}(\sigma^2, 3) < \mathcal{R}(\sigma^1, 3)$. -/
theorem proposition3_collusive_revenue_lt
    {lam₁ lam₂ lam₃ lam₄ p₁ p₂ p₃ p₄ ω₁ ω₂ ω₃ ω₄ : ℝ}
    (hlam₄ : 0 ≤ lam₄) (h₄₃ : lam₄ < lam₃) (h₃₂ : lam₃ < lam₂)
    (h₂₁ : lam₂ < lam₁) (hlam₁ : lam₁ < 1)
    (hrev2_pos : 0 < p₂ * ω₂)
    (hrev3_nonneg : 0 ≤ p₃ * ω₃) (hrev3_le : p₃ * ω₃ ≤ p₂ * ω₂)
    (hrev4_le : p₄ * ω₄ ≤ p₂ * ω₂) :
    thirdSlotPurchaseProb lam₁ lam₂ lam₃ < thirdSlotPurchaseProb lam₁ lam₄ lam₃ ∧
      (1 - lam₁) * (1 - lam₂) * lam₃ * p₃ * ω₃ ≤
        (1 - lam₁) * (1 - lam₄) * lam₃ * p₃ * ω₃ ∧
      threeSlotRevenue lam₁ lam₄ lam₃ p₁ p₄ p₃ ω₁ ω₄ ω₃ <
        threeSlotRevenue lam₁ lam₂ lam₃ p₁ p₂ p₃ ω₁ ω₂ ω₃ := by
  have hlam₃ : 0 < lam₃ := lt_of_le_of_lt hlam₄ h₄₃
  have hlam₄₂ : lam₄ < lam₂ := lt_trans h₄₃ h₃₂
  have hlam₃_lt_one : lam₃ < 1 := lt_trans (lt_trans h₃₂ h₂₁) hlam₁
  have hlt_prob := proposition2_thirdSlotPurchaseProb_lt hlam₁ hlam₃ hlam₄₂
  have hslot3_le :
      (1 - lam₁) * (1 - lam₂) * lam₃ * p₃ * ω₃ ≤
        (1 - lam₁) * (1 - lam₄) * lam₃ * p₃ * ω₃ := by
    have hmul := mul_le_mul_of_nonneg_right hlt_prob.le hrev3_nonneg
    simpa only [thirdSlotPurchaseProb_def, mul_assoc] using hmul
  refine ⟨hlt_prob, hslot3_le, ?_⟩
  have hsub := threeSlotRevenue_replace_middle_sub lam₁ lam₂ lam₃ lam₄ p₁ p₂ p₃ p₄ ω₁ ω₂ ω₃ ω₄
  have h1 : 0 < 1 - lam₁ := sub_pos.mpr hlam₁
  have hdiff : 0 < lam₂ - lam₄ := sub_pos.mpr hlam₄₂
  have hspill_le : (lam₂ - lam₄) * lam₃ * (p₃ * ω₃) ≤ (lam₂ - lam₄) * lam₃ * (p₂ * ω₂) :=
    mul_le_mul_of_nonneg_left hrev3_le (mul_nonneg hdiff.le hlam₃.le)
  have hspill_lt : (lam₂ - lam₄) * lam₃ * (p₂ * ω₂) < (lam₂ - lam₄) * (p₂ * ω₂) := by
    have hpos : 0 < (lam₂ - lam₄) * (p₂ * ω₂) := mul_pos hdiff hrev2_pos
    calc
      (lam₂ - lam₄) * lam₃ * (p₂ * ω₂) = ((lam₂ - lam₄) * (p₂ * ω₂)) * lam₃ := by ring
      _ < ((lam₂ - lam₄) * (p₂ * ω₂)) * 1 := mul_lt_mul_of_pos_left hlam₃_lt_one hpos
      _ = (lam₂ - lam₄) * (p₂ * ω₂) := mul_one _
  have hslot4_le : lam₄ * (p₄ * ω₄) ≤ lam₄ * (p₂ * ω₂) :=
    mul_le_mul_of_nonneg_left hrev4_le hlam₄
  have hslot2_ge : (lam₂ - lam₄) * (p₂ * ω₂) ≤ lam₂ * (p₂ * ω₂) - lam₄ * (p₄ * ω₄) := by
    linarith
  have hinner_neg :
      (lam₂ - lam₄) * lam₃ * p₃ * ω₃ - (lam₂ * p₂ * ω₂ - lam₄ * p₄ * ω₄) < 0 := by
    have hrew1 : (lam₂ - lam₄) * lam₃ * p₃ * ω₃ = (lam₂ - lam₄) * lam₃ * (p₃ * ω₃) := by ring
    have hrew2 : lam₂ * p₂ * ω₂ - lam₄ * p₄ * ω₄ = lam₂ * (p₂ * ω₂) - lam₄ * (p₄ * ω₄) := by ring
    linarith
  have hprod_neg :
      (1 - lam₁) * ((lam₂ - lam₄) * lam₃ * p₃ * ω₃ - (lam₂ * p₂ * ω₂ - lam₄ * p₄ * ω₄)) < 0 :=
    mul_neg_of_pos_of_neg h1 hinner_neg
  linarith

/-- Specialization of `proposition3_collusive_revenue_lt` to uniform positive commission share
$\omega_2 = \omega_3 = \omega_4 = \omega > 0$ and Stage 2 price ordering $p_2 > 0$,
$0 \le p_3 \le p_2$, and $p_4 \le p_2$. -/
theorem proposition3_collusive_revenue_lt_of_equal_commission
    {lam₁ lam₂ lam₃ lam₄ p₁ p₂ p₃ p₄ ω₁ ω : ℝ}
    (hlam₄ : 0 ≤ lam₄) (h₄₃ : lam₄ < lam₃) (h₃₂ : lam₃ < lam₂)
    (h₂₁ : lam₂ < lam₁) (hlam₁ : lam₁ < 1)
    (hω : 0 < ω) (hp₂ : 0 < p₂) (hp₃ : 0 ≤ p₃) (hp₃₂ : p₃ ≤ p₂) (hp₄₂ : p₄ ≤ p₂) :
    thirdSlotPurchaseProb lam₁ lam₂ lam₃ < thirdSlotPurchaseProb lam₁ lam₄ lam₃ ∧
      (1 - lam₁) * (1 - lam₂) * lam₃ * p₃ * ω ≤
        (1 - lam₁) * (1 - lam₄) * lam₃ * p₃ * ω ∧
      threeSlotRevenue lam₁ lam₄ lam₃ p₁ p₄ p₃ ω₁ ω ω <
        threeSlotRevenue lam₁ lam₂ lam₃ p₁ p₂ p₃ ω₁ ω ω :=
  proposition3_collusive_revenue_lt hlam₄ h₄₃ h₃₂ h₂₁ hlam₁
    (mul_pos hp₂ hω) (mul_nonneg hp₃ hω.le)
    (mul_le_mul_of_nonneg_right hp₃₂ hω.le)
    (mul_le_mul_of_nonneg_right hp₄₂ hω.le)

/-- Catalog-level formulation of Proposition 3 comparing rankings $\sigma_1 = (x_1, x_2, x_3)$ and
$\sigma_2 = (x_1, x_4, x_3)$ under $\min(y, M) = 3$. -/
theorem ProductCatalog.proposition3_collusive_revenue_lt
    (C : ProductCatalog K) (σ₁ σ₂ : ℕ → Fin K) {M y : ℕ} (h3 : min y M = 3)
    (h0 : σ₂ 0 = σ₁ 0) (h2 : σ₂ 2 = σ₁ 2)
    (hlam₄ : 0 ≤ C.purchaseProb (σ₂ 1))
    (h₄₃ : C.purchaseProb (σ₂ 1) < C.purchaseProb (σ₁ 2))
    (h₃₂ : C.purchaseProb (σ₁ 2) < C.purchaseProb (σ₁ 1))
    (h₂₁ : C.purchaseProb (σ₁ 1) < C.purchaseProb (σ₁ 0))
    (hlam₁ : C.purchaseProb (σ₁ 0) < 1)
    (hrev2_pos : 0 < C.unitPlatformRevenue (σ₁ 1))
    (hrev3_nonneg : 0 ≤ C.unitPlatformRevenue (σ₁ 2))
    (hrev3_le : C.unitPlatformRevenue (σ₁ 2) ≤ C.unitPlatformRevenue (σ₁ 1))
    (hrev4_le : C.unitPlatformRevenue (σ₂ 1) ≤ C.unitPlatformRevenue (σ₁ 1)) :
    C.slotPurchaseProb σ₁ 2 < C.slotPurchaseProb σ₂ 2 ∧
      C.expectedRevenueFixed σ₂ M y < C.expectedRevenueFixed σ₁ M y := by
  rw [ProductCatalog.unitPlatformRevenue_def] at hrev2_pos
  rw [ProductCatalog.unitPlatformRevenue_def] at hrev3_nonneg
  rw [ProductCatalog.unitPlatformRevenue_def, ProductCatalog.unitPlatformRevenue_def] at hrev3_le
  rw [ProductCatalog.unitPlatformRevenue_def, ProductCatalog.unitPlatformRevenue_def] at hrev4_le
  have hmain := Papers.arxiv_2307_09479.proposition3_collusive_revenue_lt
    (p₁ := C.price (σ₁ 0)) (ω₁ := C.commissionShare (σ₁ 0))
    hlam₄ h₄₃ h₃₂ h₂₁ hlam₁ hrev2_pos hrev3_nonneg hrev3_le hrev4_le
  refine ⟨?_, ?_⟩
  · rw [ProductCatalog.slotPurchaseProb_def, ProductCatalog.slotPurchaseProb_def,
      slotPurchaseProb_two, slotPurchaseProb_two, h0, h2]
    simpa only [thirdSlotPurchaseProb_def] using hmain.1
  · rw [C.expectedRevenueFixed_three_eq_threeSlotRevenue σ₂ h3,
      C.expectedRevenueFixed_three_eq_threeSlotRevenue σ₁ h3, h0, h2]
    exact hmain.2.2

/-- Catalog-level Proposition 3 under uniform positive commission shares $\omega_k = \omega > 0$ and
Stage 2 price ordering $0 < p_2$, $0 \le p_3 \le p_2$, $p_4 \le p_2$. -/
theorem ProductCatalog.proposition3_collusive_revenue_lt_of_equal_commission
    (C : ProductCatalog K) (σ₁ σ₂ : ℕ → Fin K) {M y : ℕ} (h3 : min y M = 3)
    (h0 : σ₂ 0 = σ₁ 0) (h2 : σ₂ 2 = σ₁ 2)
    {ω : ℝ} (hω : 0 < ω) (hω_eq : ∀ k, C.commissionShare k = ω)
    (hlam₄ : 0 ≤ C.purchaseProb (σ₂ 1))
    (h₄₃ : C.purchaseProb (σ₂ 1) < C.purchaseProb (σ₁ 2))
    (h₃₂ : C.purchaseProb (σ₁ 2) < C.purchaseProb (σ₁ 1))
    (h₂₁ : C.purchaseProb (σ₁ 1) < C.purchaseProb (σ₁ 0))
    (hlam₁ : C.purchaseProb (σ₁ 0) < 1)
    (hp₂ : 0 < C.price (σ₁ 1)) (hp₃ : 0 ≤ C.price (σ₁ 2))
    (hp₃₂ : C.price (σ₁ 2) ≤ C.price (σ₁ 1)) (hp₄₂ : C.price (σ₂ 1) ≤ C.price (σ₁ 1)) :
    C.slotPurchaseProb σ₁ 2 < C.slotPurchaseProb σ₂ 2 ∧
      C.expectedRevenueFixed σ₂ M y < C.expectedRevenueFixed σ₁ M y := by
  refine C.proposition3_collusive_revenue_lt σ₁ σ₂ h3 h0 h2 hlam₄ h₄₃ h₃₂ h₂₁ hlam₁ ?_ ?_ ?_ ?_
  · rw [ProductCatalog.unitPlatformRevenue_def, hω_eq]
    exact mul_pos hp₂ hω
  · rw [ProductCatalog.unitPlatformRevenue_def, hω_eq]
    exact mul_nonneg hp₃ hω.le
  · rw [ProductCatalog.unitPlatformRevenue_def, ProductCatalog.unitPlatformRevenue_def,
      hω_eq, hω_eq]
    exact mul_le_mul_of_nonneg_right hp₃₂ hω.le
  · rw [ProductCatalog.unitPlatformRevenue_def, ProductCatalog.unitPlatformRevenue_def,
      hω_eq, hω_eq]
    exact mul_le_mul_of_nonneg_right hp₄₂ hω.le

/-- Concrete counterexample to the converse necessity claim in the proof of Proposition 3
(`manuscript.tex:290, 375`): with $\lambda_1 = 1/2$, $\lambda_2 = 2/5$, $\lambda_3 = 3/10$,
$\lambda_4 = 1/10$, $\omega_k = 1$, and $p_1 = 100$, $p_2 = 10$, $p_3 = 100$, $p_4 = 5$, all
standing assumptions hold—including $0 < p_4 < p_2$ and uniform commissions $\omega_k = 1$—and
$\lambda_4 p_4 \omega_4 = 0.5 < 4 = \lambda_2 p_2 \omega_2$, yet the middle-replaced ranking
$\sigma^2 = (1, 4, 3)$ achieves strictly greater three-slot expected revenue ($63.75$) than
$\sigma^1 = (1, 2, 3)$ ($61$) because the slot-3 spillover revenue gain ($4.5$) exceeds the slot-2
expected revenue loss ($1.75$, or unscaled $(\lambda_2 - \lambda_4)\lambda_3 p_3 \omega_3 = 9 >
3.5 = \lambda_2 p_2 \omega_2 - \lambda_4 p_4 \omega_4$). -/
theorem proposition3_proof_step_counterexample :
    ∃ (lam₁ lam₂ lam₃ lam₄ p₁ p₂ p₃ p₄ ω₁ ω₂ ω₃ ω₄ : ℝ),
      0 < lam₄ ∧ lam₄ < lam₃ ∧ lam₃ < lam₂ ∧ lam₂ < lam₁ ∧ lam₁ < 1 ∧
      0 < p₄ ∧ p₄ < p₂ ∧ 0 < p₃ ∧ 0 < p₁ ∧
      ω₁ = 1 ∧ ω₂ = 1 ∧ ω₃ = 1 ∧ ω₄ = 1 ∧
      lam₄ * p₄ * ω₄ < lam₂ * p₂ * ω₂ ∧
      threeSlotRevenue lam₁ lam₂ lam₃ p₁ p₂ p₃ ω₁ ω₂ ω₃ <
        threeSlotRevenue lam₁ lam₄ lam₃ p₁ p₄ p₃ ω₁ ω₄ ω₃ := by
  refine ⟨1 / 2, 2 / 5, 3 / 10, 1 / 10, 100, 10, 100, 5, 1, 1, 1, 1, ?_⟩
  norm_num [threeSlotRevenue_def]

/-- Own-brand collusive self-preferencing incentive (`manuscript.tex:284–290, 375`): even when
both conditional demands $0 < \lambda_4 < \lambda_3 < \lambda_2 < \lambda_1 < 1$ AND prices
$0 < p_4 < p_3 < p_2 < p_1$ are strictly decreasing, if product `4` is owned by the platform
($\omega_4 = 1$) while products `1, 2, 3` are third-party listings
($0 < \omega_1, \omega_2, \omega_3 < 1$), replacing product `2` in slot 2 by own brand `4` can
strictly increase three-slot expected platform revenue
$\mathcal{R}(\sigma^2, 3) > \mathcal{R}(\sigma^1, 3)$. -/
theorem proposition3_ownBrand_collusive_incentive :
    ∃ (lam₁ lam₂ lam₃ lam₄ p₁ p₂ p₃ p₄ ω₁ ω₂ ω₃ ω₄ : ℝ),
      0 < lam₄ ∧ lam₄ < lam₃ ∧ lam₃ < lam₂ ∧ lam₂ < lam₁ ∧ lam₁ < 1 ∧
      0 < p₄ ∧ p₄ < p₃ ∧ p₃ < p₂ ∧ p₂ < p₁ ∧
      0 < ω₁ ∧ ω₁ < 1 ∧ 0 < ω₂ ∧ ω₂ < 1 ∧ 0 < ω₃ ∧ ω₃ < 1 ∧ ω₄ = 1 ∧
      threeSlotRevenue lam₁ lam₂ lam₃ p₁ p₂ p₃ ω₁ ω₂ ω₃ <
        threeSlotRevenue lam₁ lam₄ lam₃ p₁ p₄ p₃ ω₁ ω₄ ω₃ := by
  refine ⟨1 / 2, 2 / 5, 3 / 10, 1 / 5, 100, 80, 60, 50, 1 / 10, 1 / 10, 1 / 10, 1, ?_⟩
  norm_num [threeSlotRevenue_def]

end Papers.arxiv_2307_09479
