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

public import Mathlib.GroupTheory.Perm.Support
public import Papers.arxiv_2307_09479.BayesianChoice
public import Papers.arxiv_2307_09479.Defs
public import Papers.arxiv_2307_09479.Shortlisting
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Cascade Choice, Expected Platform Revenue, and Global Lemma 1 Optimality

This module formalizes the sequential cascade viewing and purchase probability identities,
fixed- and random-attention expected platform revenue (`cascadeRevenueFixed`,
`cascadeRevenueExpected`, `cascadeRevenueTailSum`), adjacent-slot transposition formulas for both
fixed and random attention spans, global optimality across all active-slot permutations for
**Lemma 1** via inversion-count induction, own-brand promotion incentives, and Proposition 1
viewing-probability invariance from Dipankar Das, *A Model of Competitive Assortment Planning
Algorithm* (`arXiv:2307.09479v1`), under standard Lean axioms.

## Main declarations

* `ProductCatalog.unitPlatformRevenue_of_commissionShare_eq_one`,
  `ProductCatalog.expectedSlotRevenue_eq_purchaseProb_mul_unitPlatformRevenue`: per-sale and
  single-slot expected revenue properties.
* `viewingProb_succ`, `sum_slotPurchaseProb_add_viewingProb`: cascade recurrences and
  telescoping conservation law.
* `cascadeRevenueFixed_mono_attention`, `cascadeRevenueFixed_mono_slots`,
  `cascadeRevenueFixed_strictMono_slots`, `cascadeRevenueExpected_eq_cascadeRevenueTailSum`,
  `cascadeRevenueExpected_mono_slots_fixedHorizon`: non-cannibalization, slot monotonicity, and
  summation-by-parts identity Eq. (5).
* `viewingProb_swapSlots_eq`, `viewingProb_swapSlots_succ_eq_iff`: adjacent-slot viewing
  probability invariance (Proposition 1 Part 2).
* `cascadeRevenueFixed_sub_swapSlots`, `cascadeRevenueExpected_sub_swapSlots`,
  `ownBrand_swap_strictly_increases_revenue`: fixed- and random-attention adjacent-swap revenue
  identities and own-brand promotion incentive.
* `lemma1_descending_maximizes_revenue_perm`, `lemma1_descending_maximizes_revenue_fin`,
  `lemma1_descending_maximizes_revenue_finset`, `lemma1_descending_maximizes_revenue_iff`,
  `lemma1_optimal_descending_unitPlatformRevenue`, `lemma1_optimal_descending_price`: global
  permutation optimality characterization for **Lemma 1**.
* `lemma1_ascending_price_counterexample`, `lemma1_ascending_price_logit_counterexample`,
  `lemma1_ownBrand_ascending_price_counterexample`: concrete counterexamples (including joint
  two-stage threshold compliance, logit demand realization, and own-brand asymmetry).

## Source correspondence

* Section 3.2.1 (`manuscript.tex:160–161, 192–196`): `viewingProb`, `slotPurchaseProb`,
  `sum_slotPurchaseProb_add_viewingProb`.
* Section 3.2.2, Eq. (4) (`\label{8}`, `manuscript.tex:199–201`) and Eq. (5) (`\label{9}`,
  `manuscript.tex:215–218`): `cascadeRevenueExpected_eq_cascadeRevenueTailSum`,
  `ProductCatalog.expectedRevenueRandom_eq_tailSum`.
* Section 3.2.3 (`manuscript.tex:257`): `cascadeRevenueFixed_mono_slots`,
  `cascadeRevenueFixed_strictMono_slots`, `cascadeRevenueExpected_mono_slots_fixedHorizon`.
* Section 3.2.3 and Mathematical Appendix, Lemma 1 (`manuscript.tex:260–265, 295–323`):
  `cascadeRevenueFixed_sub_swapSlots`, `lemma1_descending_maximizes_revenue_iff`,
  `lemma1_descending_maximizes_revenue_perm`, `lemma1_descending_maximizes_revenue_finset`,
  `lemma1_ascending_price_counterexample`.
* Section 3.2.3 and Mathematical Appendix, Proposition 1 Part 2 (`manuscript.tex:266–271,
  324–337`): `viewingProb_swapSlots_eq`, `viewingProb_swapSlots_succ_eq_iff`.

## Formalization Notes

* In Lemma 1 (`manuscript.tex:261, 296`), the prose writes "ascending order"
  ($\sigma^y(i) \le \sigma^y(i+1)$), and the appendix swap inequalities (`manuscript.tex:311,
  317–318`) print `>` before concluding the reverse inequality (`manuscript.tex:322`). The exact
  adjacent-swap identity `cascadeRevenueFixed_sub_swapSlots` proves that revenue maximization
  corresponds to **descending** per-sale platform revenue $p_{\sigma(i)}\omega_{\sigma(i)}$
  (matching Stage 2 `\label{7}` under uniform commissions). Theorem
  `lemma1_ascending_price_counterexample` refutes ascending order on a two-product catalog
  satisfying all standing hypotheses and both review-count thresholds.
-/

public section

namespace Papers.arxiv_2307_09479

variable {K : ℕ}

/-! ### Catalog Revenue Properties -/

theorem ProductCatalog.unitPlatformRevenue_of_commissionShare_eq_one
    (C : ProductCatalog K) {j : Fin K} (h : C.commissionShare j = 1) :
    C.unitPlatformRevenue j = C.price j := by
  simp [ProductCatalog.unitPlatformRevenue_def, h]

theorem ProductCatalog.unitPlatformRevenue_nonneg
    (C : ProductCatalog K) {k : Fin K} (hp : 0 ≤ C.price k) (hω : 0 ≤ C.commissionShare k) :
    0 ≤ C.unitPlatformRevenue k := by
  rw [ProductCatalog.unitPlatformRevenue_def]
  exact mul_nonneg hp hω

theorem ProductCatalog.unitPlatformRevenue_pos
    (C : ProductCatalog K) {k : Fin K} (hp : 0 < C.price k) (hω : 0 < C.commissionShare k) :
    0 < C.unitPlatformRevenue k := by
  rw [ProductCatalog.unitPlatformRevenue_def]
  exact mul_pos hp hω

theorem ProductCatalog.unitPlatformRevenue_le_price
    (C : ProductCatalog K) {k : Fin K} (hp : 0 ≤ C.price k) (hω : C.commissionShare k ≤ 1) :
    C.unitPlatformRevenue k ≤ C.price k := by
  simpa [ProductCatalog.unitPlatformRevenue_def] using mul_le_of_le_one_right hp hω

theorem ProductCatalog.expectedSlotRevenue_eq_purchaseProb_mul_unitPlatformRevenue
    (C : ProductCatalog K) (k : Fin K) :
    C.expectedSlotRevenue k = C.purchaseProb k * C.unitPlatformRevenue k := by
  simp [ProductCatalog.expectedSlotRevenue_def, ProductCatalog.unitPlatformRevenue_def, mul_assoc]

theorem ProductCatalog.expectedSlotRevenue_of_commissionShare_eq_one
    (C : ProductCatalog K) {j : Fin K} (h : C.commissionShare j = 1) :
    C.expectedSlotRevenue j = C.purchaseProb j * C.price j := by
  simp [ProductCatalog.expectedSlotRevenue_def, h]

/-! ### Cascade Viewing and Slot Purchase Probabilities -/

theorem viewingProb_succ (lam : ℕ → ℝ) (k : ℕ) :
    viewingProb lam (k + 1) = viewingProb lam k * (1 - lam k) := by
  rw [viewingProb_def, viewingProb_def, Finset.prod_range_succ]

@[simp]
theorem viewingProb_one (lam : ℕ → ℝ) : viewingProb lam 1 = 1 - lam 0 := by
  rw [viewingProb_succ, viewingProb_zero, one_mul]

theorem viewingProb_two (lam : ℕ → ℝ) : viewingProb lam 2 = (1 - lam 0) * (1 - lam 1) := by
  rw [viewingProb_succ, viewingProb_one]

theorem viewingProb_congr {lam₁ lam₂ : ℕ → ℝ} {k : ℕ} (h : ∀ i < k, lam₁ i = lam₂ i) :
    viewingProb lam₁ k = viewingProb lam₂ k := by
  rw [viewingProb_def, viewingProb_def]
  exact Finset.prod_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)]

theorem viewingProb_nonneg {lam : ℕ → ℝ} {k : ℕ} (h : ∀ i < k, lam i ≤ 1) :
    0 ≤ viewingProb lam k := by
  rw [viewingProb_def]
  exact Finset.prod_nonneg fun i hi ↦ by linarith [h i (Finset.mem_range.mp hi)]

theorem viewingProb_pos {lam : ℕ → ℝ} {k : ℕ} (h : ∀ i < k, lam i < 1) :
    0 < viewingProb lam k := by
  rw [viewingProb_def]
  exact Finset.prod_pos fun i hi ↦ by linarith [h i (Finset.mem_range.mp hi)]

theorem viewingProb_ne_zero {lam : ℕ → ℝ} {k : ℕ} (h : ∀ i < k, lam i ≠ 1) :
    viewingProb lam k ≠ 0 := by
  rw [viewingProb_def, Finset.prod_ne_zero_iff]
  intro i hi
  exact sub_ne_zero.mpr (Ne.symm (h i (Finset.mem_range.mp hi)))

theorem viewingProb_succ_le {lam : ℕ → ℝ} {k : ℕ}
    (hprev : ∀ i < k, lam i ≤ 1) (hk : 0 ≤ lam k) :
    viewingProb lam (k + 1) ≤ viewingProb lam k := by
  rw [viewingProb_succ]
  exact mul_le_of_le_one_right (viewingProb_nonneg hprev) (by linarith)

theorem viewingProb_anti {lam : ℕ → ℝ} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : ∀ i < k₂, 0 ≤ lam i ∧ lam i ≤ 1) :
    viewingProb lam k₂ ≤ viewingProb lam k₁ := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.le_zero.mp hle
    exact le_rfl
  | succ m ih =>
    rcases Nat.of_le_succ hle with hlt | rfl
    · have hm := viewingProb_succ_le (fun i hi ↦ (h i (Nat.lt_succ_of_lt hi)).2)
        (h m (Nat.lt_succ_self m)).1
      exact hm.trans (ih hlt (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)))
    · exact le_rfl

theorem viewingProb_le_one {lam : ℕ → ℝ} {k : ℕ} (h : ∀ i < k, 0 ≤ lam i ∧ lam i ≤ 1) :
    viewingProb lam k ≤ 1 := by
  simpa using viewingProb_anti (Nat.zero_le k) h

theorem slotPurchaseProb_one (lam : ℕ → ℝ) : slotPurchaseProb lam 1 = (1 - lam 0) * lam 1 := by
  simp [slotPurchaseProb_def]

theorem slotPurchaseProb_two (lam : ℕ → ℝ) :
    slotPurchaseProb lam 2 = (1 - lam 0) * (1 - lam 1) * lam 2 := by
  rw [slotPurchaseProb_def, viewingProb_two]

theorem slotPurchaseProb_eq_viewingProb_sub_succ (lam : ℕ → ℝ) (k : ℕ) :
    slotPurchaseProb lam k = viewingProb lam k - viewingProb lam (k + 1) := by
  rw [slotPurchaseProb_def, viewingProb_succ]
  ring

/-- Conservation of probability across the first `m` slots in the sequential cascade model. -/
theorem sum_slotPurchaseProb_add_viewingProb (lam : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range m, slotPurchaseProb lam k) + viewingProb lam m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, slotPurchaseProb_eq_viewingProb_sub_succ]
    linarith

theorem sum_slotPurchaseProb_eq_one_sub_viewingProb (lam : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, slotPurchaseProb lam k = 1 - viewingProb lam m := by
  linarith [sum_slotPurchaseProb_add_viewingProb lam m]

theorem slotPurchaseProb_nonneg {lam : ℕ → ℝ} {k : ℕ}
    (hprev : ∀ i < k, lam i ≤ 1) (hk : 0 ≤ lam k) :
    0 ≤ slotPurchaseProb lam k := by
  rw [slotPurchaseProb_def]
  exact mul_nonneg (viewingProb_nonneg hprev) hk

theorem slotPurchaseProb_pos {lam : ℕ → ℝ} {k : ℕ}
    (hprev : ∀ i < k, lam i < 1) (hk : 0 < lam k) :
    0 < slotPurchaseProb lam k := by
  rw [slotPurchaseProb_def]
  exact mul_pos (viewingProb_pos hprev) hk

theorem sum_slotPurchaseProb_le_one {lam : ℕ → ℝ} {m : ℕ} (h : ∀ i < m, lam i ≤ 1) :
    ∑ k ∈ Finset.range m, slotPurchaseProb lam k ≤ 1 := by
  rw [sum_slotPurchaseProb_eq_one_sub_viewingProb]
  linarith [viewingProb_nonneg h]

theorem ProductCatalog.sum_slotPurchaseProb_add_viewingProb
    (C : ProductCatalog K) (σ : ℕ → Fin K) (m : ℕ) :
    (∑ k ∈ Finset.range m, C.slotPurchaseProb σ k) + C.viewingProb σ m = 1 := by
  simp only [ProductCatalog.slotPurchaseProb_def, ProductCatalog.viewingProb_def]
  exact Papers.arxiv_2307_09479.sum_slotPurchaseProb_add_viewingProb
    (fun i ↦ C.purchaseProb (σ i)) m

/-! ### Fixed and Random Attention Expected Revenue (Equations 4 and 5) -/

theorem cascadeRevenueFixed_congr {lam₁ lam₂ p₁ p₂ ω₁ ω₂ : ℕ → ℝ} {M y : ℕ}
    (hlam : ∀ k < min y M, lam₁ k = lam₂ k)
    (hp : ∀ k < min y M, p₁ k = p₂ k)
    (hω : ∀ k < min y M, ω₁ k = ω₂ k) :
    cascadeRevenueFixed lam₁ p₁ ω₁ M y = cascadeRevenueFixed lam₂ p₂ ω₂ M y := by
  rw [cascadeRevenueFixed_def, cascadeRevenueFixed_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < min y M := Finset.mem_range.mp hk
  have hv : viewingProb lam₁ k = viewingProb lam₂ k :=
    viewingProb_congr fun i hi ↦ hlam i (hi.trans hk')
  rw [hv, hlam k hk', hp k hk', hω k hk']

theorem cascadeRevenueFixed_eq_sum_slotPurchaseProb (lam p ω : ℕ → ℝ) (M y : ℕ) :
    cascadeRevenueFixed lam p ω M y =
      ∑ k ∈ Finset.range (min y M), slotPurchaseProb lam k * (p k * ω k) := by
  rw [cascadeRevenueFixed_def]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [slotPurchaseProb_def, mul_assoc]

theorem cascadeRevenueFixed_of_le (lam p ω : ℕ → ℝ) {M y : ℕ} (hy : y ≤ M) :
    cascadeRevenueFixed lam p ω M y =
      ∑ k ∈ Finset.range y, viewingProb lam k * lam k * p k * ω k := by
  rw [cascadeRevenueFixed_def, Nat.min_eq_left hy]

theorem cascadeRevenueFixed_of_ge (lam p ω : ℕ → ℝ) {M y : ℕ} (hy : M ≤ y) :
    cascadeRevenueFixed lam p ω M y =
      ∑ k ∈ Finset.range M, viewingProb lam k * lam k * p k * ω k := by
  rw [cascadeRevenueFixed_def, Nat.min_eq_right hy]

theorem cascadeRevenueFixed_two (lam p ω : ℕ → ℝ) {M y : ℕ} (h : min y M = 2) :
    cascadeRevenueFixed lam p ω M y =
      lam 0 * p 0 * ω 0 + (1 - lam 0) * lam 1 * p 1 * ω 1 := by
  rw [cascadeRevenueFixed_def, h, Finset.sum_range_succ, Finset.sum_range_one]
  simp [viewingProb_zero, viewingProb_one, mul_assoc]

private theorem slotRevenueTerm_nonneg {lam p ω : ℕ → ℝ} {k : ℕ}
    (hprev : ∀ i < k, lam i ≤ 1) (hlam : 0 ≤ lam k) (hp : 0 ≤ p k) (hω : 0 ≤ ω k) :
    0 ≤ viewingProb lam k * lam k * p k * ω k :=
  mul_nonneg (mul_nonneg (mul_nonneg (viewingProb_nonneg hprev) hlam) hp) hω

theorem cascadeRevenueFixed_nonneg {lam p ω : ℕ → ℝ} {M y : ℕ}
    (hlam : ∀ k < min y M, 0 ≤ lam k ∧ lam k ≤ 1)
    (hp : ∀ k < min y M, 0 ≤ p k) (hω : ∀ k < min y M, 0 ≤ ω k) :
    0 ≤ cascadeRevenueFixed lam p ω M y := by
  rw [cascadeRevenueFixed_def]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  have hk' : k < min y M := Finset.mem_range.mp hk
  exact slotRevenueTerm_nonneg
    (fun i hi ↦ (hlam i (hi.trans hk')).2) (hlam k hk').1 (hp k hk') (hω k hk')

theorem cascadeRevenueFixed_mono_attention {lam p ω : ℕ → ℝ} {M y₁ y₂ : ℕ} (hy : y₁ ≤ y₂)
    (hlam : ∀ k < min y₂ M, 0 ≤ lam k ∧ lam k ≤ 1)
    (hp : ∀ k < min y₂ M, 0 ≤ p k) (hω : ∀ k < min y₂ M, 0 ≤ ω k) :
    cascadeRevenueFixed lam p ω M y₁ ≤ cascadeRevenueFixed lam p ω M y₂ := by
  rw [cascadeRevenueFixed_def, cascadeRevenueFixed_def]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono (by omega)
  · intro k hk _
    have hk' : k < min y₂ M := Finset.mem_range.mp hk
    exact slotRevenueTerm_nonneg
      (fun i hi ↦ (hlam i (hi.trans hk')).2) (hlam k hk').1 (hp k hk') (hω k hk')

theorem cascadeRevenueFixed_mono_slots {lam p ω : ℕ → ℝ} {M₁ M₂ y : ℕ} (hM : M₁ ≤ M₂)
    (hlam : ∀ k < min y M₂, 0 ≤ lam k ∧ lam k ≤ 1)
    (hp : ∀ k < min y M₂, 0 ≤ p k) (hω : ∀ k < min y M₂, 0 ≤ ω k) :
    cascadeRevenueFixed lam p ω M₁ y ≤ cascadeRevenueFixed lam p ω M₂ y := by
  rw [cascadeRevenueFixed_def, cascadeRevenueFixed_def]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono (by omega)
  · intro k hk _
    have hk' : k < min y M₂ := Finset.mem_range.mp hk
    exact slotRevenueTerm_nonneg
      (fun i hi ↦ (hlam i (hi.trans hk')).2) (hlam k hk').1 (hp k hk') (hω k hk')

theorem cascadeRevenueFixed_strictMono_slots {lam p ω : ℕ → ℝ} {M y : ℕ} (hMy : M < y)
    (hprev : ∀ i < M, lam i < 1) (hlamM : 0 < lam M) (hpM : 0 < p M) (hωM : 0 < ω M) :
    cascadeRevenueFixed lam p ω M y < cascadeRevenueFixed lam p ω (M + 1) y := by
  rw [cascadeRevenueFixed_of_ge lam p ω (Nat.le_of_lt hMy),
    cascadeRevenueFixed_of_ge lam p ω (Nat.succ_le_of_lt hMy), Finset.sum_range_succ]
  have hterm : 0 < viewingProb lam M * lam M * p M * ω M :=
    mul_pos (mul_pos (mul_pos (viewingProb_pos hprev) hlamM) hpM) hωM
  linarith

@[simp]
theorem attentionTailProb_self_succ (h : ℕ → ℝ) (M : ℕ) :
    attentionTailProb h (M + 1) M = h (M + 1) := by
  simp [attentionTailProb_def]

theorem attentionTailProb_succ_right (h : ℕ → ℝ) {M k : ℕ} (hk : k ≤ M) :
    attentionTailProb h (M + 1) k = attentionTailProb h M k + h (M + 1) := by
  rw [attentionTailProb_def, attentionTailProb_def,
    Finset.sum_Ico_succ_top (Nat.succ_le_succ hk)]

/-- Exact identity decomposing `attentionTailProb h M k` across the next slot. -/
theorem attentionTailProb_eq_add_succ (h : ℕ → ℝ) {M k : ℕ} (hk : k + 1 ≤ M) :
    attentionTailProb h M k = h (k + 1) + attentionTailProb h M (k + 1) := by
  rw [attentionTailProb_def, attentionTailProb_def,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_le_succ hk)]

/-- Equivalence Eq. (5): random-attention expected revenue equals the tail-weighted
sum of single-slot expected revenues. -/
theorem cascadeRevenueExpected_eq_cascadeRevenueTailSum (lam p ω h : ℕ → ℝ) (M : ℕ) :
    cascadeRevenueExpected lam p ω h M = cascadeRevenueTailSum lam p ω h M := by
  induction M with
  | zero =>
    simp [cascadeRevenueExpected_def, cascadeRevenueTailSum_def]
  | succ M ih =>
    have hIco :
        cascadeRevenueExpected lam p ω h (M + 1) =
          cascadeRevenueExpected lam p ω h M +
            h (M + 1) * cascadeRevenueFixed lam p ω (M + 1) (M + 1) := by
      rw [cascadeRevenueExpected_def, cascadeRevenueExpected_def,
        Finset.sum_Ico_succ_top (Nat.le_add_left 1 M)]
      congr 1
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyM : y ≤ M := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hy).2
      rw [cascadeRevenueFixed_of_le lam p ω (hyM.trans (Nat.le_succ M)),
        cascadeRevenueFixed_of_le lam p ω hyM]
    rw [hIco, ih, cascadeRevenueTailSum_def lam p ω h (M + 1), Finset.sum_range_succ,
      attentionTailProb_self_succ]
    have hsplit :
        ∑ k ∈ Finset.range M,
            viewingProb lam k * lam k * p k * ω k * attentionTailProb h (M + 1) k =
          cascadeRevenueTailSum lam p ω h M +
            ∑ k ∈ Finset.range M, viewingProb lam k * lam k * p k * ω k * h (M + 1) := by
      rw [cascadeRevenueTailSum_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [attentionTailProb_succ_right h (Nat.le_of_lt (Finset.mem_range.mp hk))]
      ring
    rw [hsplit, cascadeRevenueFixed_of_le lam p ω (le_rfl : M + 1 ≤ M + 1),
      Finset.mul_sum, Finset.sum_range_succ]
    have hmul :
        ∑ x ∈ Finset.range M, h (M + 1) * (viewingProb lam x * lam x * p x * ω x) =
          ∑ k ∈ Finset.range M, viewingProb lam k * lam k * p k * ω k * h (M + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul]
    ring

theorem ProductCatalog.expectedRevenueRandom_eq_tailSum
    (C : ProductCatalog K) (σ : ℕ → Fin K) (h : ℕ → ℝ) (M : ℕ) :
    C.expectedRevenueRandom σ h M = C.expectedRevenueTailSum σ h M := by
  rw [ProductCatalog.expectedRevenueRandom_def, ProductCatalog.expectedRevenueTailSum_def]
  exact cascadeRevenueExpected_eq_cascadeRevenueTailSum _ _ _ h M

/-- Non-cannibalization under random attention span $Y \in \{1, \dots, Y_{\max}\}$: increasing
displayed slot capacity from $M_1$ to $M_2 \ge M_1$ never decreases expected platform revenue. -/
theorem cascadeRevenueExpected_mono_slots_fixedHorizon
    {lam p ω h : ℕ → ℝ} {M₁ M₂ Ymax : ℕ} (hM : M₁ ≤ M₂)
    (hh : ∀ y ∈ Finset.Ico 1 (Ymax + 1), 0 ≤ h y)
    (hlam : ∀ k < min Ymax M₂, 0 ≤ lam k ∧ lam k ≤ 1)
    (hp : ∀ k < min Ymax M₂, 0 ≤ p k) (hω : ∀ k < min Ymax M₂, 0 ≤ ω k) :
    ∑ y ∈ Finset.Ico 1 (Ymax + 1), h y * cascadeRevenueFixed lam p ω M₁ y ≤
      ∑ y ∈ Finset.Ico 1 (Ymax + 1), h y * cascadeRevenueFixed lam p ω M₂ y := by
  refine Finset.sum_le_sum fun y hy ↦ ?_
  have hy_lt : y ≤ Ymax := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hy).2
  refine mul_le_mul_of_nonneg_left ?_ (hh y hy)
  exact cascadeRevenueFixed_mono_slots hM
    (fun k hk ↦ hlam k (lt_of_lt_of_le hk
      (Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hy_lt, Nat.min_le_right _ _⟩)))
    (fun k hk ↦ hp k (lt_of_lt_of_le hk
      (Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hy_lt, Nat.min_le_right _ _⟩)))
    (fun k hk ↦ hω k (lt_of_lt_of_le hk
      (Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hy_lt, Nat.min_le_right _ _⟩)))

/-- Extending both display capacity and attention horizon from $M_1$ to $M_2 \ge M_1$ never
decreases `cascadeRevenueExpected` under non-negative probabilities and prices. -/
theorem cascadeRevenueExpected_mono_slots
    {lam p ω h : ℕ → ℝ} {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (hh : ∀ y ∈ Finset.Ico 1 (M₂ + 1), 0 ≤ h y)
    (hlam : ∀ k < M₂, 0 ≤ lam k ∧ lam k ≤ 1)
    (hp : ∀ k < M₂, 0 ≤ p k) (hω : ∀ k < M₂, 0 ≤ ω k) :
    cascadeRevenueExpected lam p ω h M₁ ≤ cascadeRevenueExpected lam p ω h M₂ := by
  rw [cascadeRevenueExpected_def, cascadeRevenueExpected_def]
  have hsub : Finset.Ico 1 (M₁ + 1) ⊆ Finset.Ico 1 (M₂ + 1) :=
    Finset.Ico_subset_Ico_right (Nat.succ_le_succ hM)
  calc
    ∑ y ∈ Finset.Ico 1 (M₁ + 1), h y * cascadeRevenueFixed lam p ω M₁ y
      ≤ ∑ y ∈ Finset.Ico 1 (M₁ + 1), h y * cascadeRevenueFixed lam p ω M₂ y := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        have hyM₁ : y ≤ M₁ := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hy).2
        refine mul_le_mul_of_nonneg_left ?_ (hh y (hsub hy))
        exact cascadeRevenueFixed_mono_slots hM
          (fun k hk ↦ hlam k (lt_of_lt_of_le hk (min_le_right y M₂)))
          (fun k hk ↦ hp k (lt_of_lt_of_le hk (min_le_right y M₂)))
          (fun k hk ↦ hω k (lt_of_lt_of_le hk (min_le_right y M₂)))
    _ ≤ ∑ y ∈ Finset.Ico 1 (M₂ + 1), h y * cascadeRevenueFixed lam p ω M₂ y := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun y hy _ ↦ ?_
        refine mul_nonneg (hh y hy) ?_
        exact cascadeRevenueFixed_nonneg
          (fun k hk ↦ hlam k (lt_of_lt_of_le hk (min_le_right y M₂)))
          (fun k hk ↦ hp k (lt_of_lt_of_le hk (min_le_right y M₂)))
          (fun k hk ↦ hω k (lt_of_lt_of_le hk (min_le_right y M₂)))

/-! ### Adjacent Slot Transpositions and Viewing Probability Invariance -/

theorem swapSlots_of_ne {α : Type*} (i : ℕ) (f : ℕ → α) {k : ℕ}
    (hki : k ≠ i) (hk1 : k ≠ i + 1) :
    swapSlots i f k = f k := by
  rw [swapSlots_def, Equiv.swap_apply_of_ne_of_ne hki hk1]

theorem swapSlots_eq_comp {α : Type*} (i : ℕ) (f : ℕ → α) :
    swapSlots i f = f ∘ Equiv.swap i (i + 1) := by
  ext k
  exact swapSlots_def i f k

theorem swapSlots_comp {α β : Type*} (i : ℕ) (g : α → β) (f : ℕ → α) :
    swapSlots i (g ∘ f) = g ∘ swapSlots i f := by
  ext k
  simp [swapSlots_def]

theorem viewingProb_swapSlots_of_le (i : ℕ) (lam : ℕ → ℝ) {k : ℕ} (hk : k ≤ i) :
    viewingProb (swapSlots i lam) k = viewingProb lam k := by
  refine viewingProb_congr fun s hs ↦ ?_
  have hsi : s < i := Nat.lt_of_lt_of_le hs hk
  exact swapSlots_of_ne i lam (Nat.ne_of_lt hsi) (by omega)

@[simp]
theorem viewingProb_swapSlots_self (i : ℕ) (lam : ℕ → ℝ) :
    viewingProb (swapSlots i lam) i = viewingProb lam i :=
  viewingProb_swapSlots_of_le i lam le_rfl

theorem viewingProb_swapSlots_succ (i : ℕ) (lam : ℕ → ℝ) :
    viewingProb (swapSlots i lam) (i + 1) = viewingProb lam i * (1 - lam (i + 1)) := by
  rw [viewingProb_succ, viewingProb_swapSlots_self, swapSlots_self]

theorem viewingProb_swapSlots_add_two (i : ℕ) (lam : ℕ → ℝ) :
    viewingProb (swapSlots i lam) (i + 2) = viewingProb lam (i + 2) := by
  rw [viewingProb_succ (swapSlots i lam) (i + 1), viewingProb_swapSlots_succ, swapSlots_succ,
    viewingProb_succ lam (i + 1), viewingProb_succ lam i]
  ring

private theorem viewingProb_swapSlots_add_two_add (i : ℕ) (lam : ℕ → ℝ) (d : ℕ) :
    viewingProb (swapSlots i lam) (i + 2 + d) = viewingProb lam (i + 2 + d) := by
  induction d with
  | zero => exact viewingProb_swapSlots_add_two i lam
  | succ d ih =>
    rw [← Nat.add_assoc (i + 2) d 1, viewingProb_succ, ih, viewingProb_succ,
      swapSlots_of_ne i lam (by omega) (by omega)]

theorem viewingProb_swapSlots_of_add_two_le (i : ℕ) (lam : ℕ → ℝ) {k : ℕ} (hk : i + 2 ≤ k) :
    viewingProb (swapSlots i lam) k = viewingProb lam k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact viewingProb_swapSlots_add_two_add i lam d

/-- Swapping adjacent slots `i` and `i + 1` leaves `viewingProb` unchanged at every slot
$k \ne i + 1$. -/
theorem viewingProb_swapSlots_eq (i : ℕ) (lam : ℕ → ℝ) {k : ℕ} (hk : k ≠ i + 1) :
    viewingProb (swapSlots i lam) k = viewingProb lam k := by
  rcases (by omega : k ≤ i ∨ i + 2 ≤ k) with hle | hge
  · exact viewingProb_swapSlots_of_le i lam hle
  · exact viewingProb_swapSlots_of_add_two_le i lam hge

theorem viewingProb_swapSlots_succ_sub (i : ℕ) (lam : ℕ → ℝ) :
    viewingProb (swapSlots i lam) (i + 1) - viewingProb lam (i + 1) =
      viewingProb lam i * (lam i - lam (i + 1)) := by
  rw [viewingProb_swapSlots_succ, viewingProb_succ]
  ring

theorem viewingProb_swapSlots_succ_eq_iff (i : ℕ) (lam : ℕ → ℝ) (hvi : viewingProb lam i ≠ 0) :
    viewingProb (swapSlots i lam) (i + 1) = viewingProb lam (i + 1) ↔ lam i = lam (i + 1) := by
  rw [← sub_eq_zero, viewingProb_swapSlots_succ_sub, mul_eq_zero, or_iff_right hvi, sub_eq_zero]

theorem viewingProb_swapSlots_succ_eq_iff_of_lt_one
    (i : ℕ) (lam : ℕ → ℝ) (hlam : ∀ s < i, lam s < 1) :
    viewingProb (swapSlots i lam) (i + 1) = viewingProb lam (i + 1) ↔ lam i = lam (i + 1) :=
  viewingProb_swapSlots_succ_eq_iff i lam (ne_of_gt (viewingProb_pos hlam))

/-! ### Adjacent-Swap Revenue Identities (Fixed & Random Attention) and Own-Brand Incentive -/

private theorem sum_range_sub_swapSlots_add_two_add (lam p ω : ℕ → ℝ) (i d : ℕ) :
    (∑ k ∈ Finset.range (i + 2 + d), viewingProb lam k * lam k * p k * ω k) -
      (∑ k ∈ Finset.range (i + 2 + d),
        viewingProb (swapSlots i lam) k * swapSlots i lam k * swapSlots i p k * swapSlots i ω k) =
      viewingProb lam i * (p i * ω i - p (i + 1) * ω (i + 1)) * lam i * lam (i + 1) := by
  induction d with
  | zero =>
    have hprefix :
        ∑ k ∈ Finset.range i, viewingProb lam k * lam k * p k * ω k =
          ∑ k ∈ Finset.range i,
            viewingProb (swapSlots i lam) k * swapSlots i lam k *
              swapSlots i p k * swapSlots i ω k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k < i := Finset.mem_range.mp hk
      rw [viewingProb_swapSlots_of_le i lam (Nat.le_of_lt hki),
        swapSlots_of_ne i lam (Nat.ne_of_lt hki) (by omega),
        swapSlots_of_ne i p (Nat.ne_of_lt hki) (by omega),
        swapSlots_of_ne i ω (Nat.ne_of_lt hki) (by omega)]
    simp only [Nat.add_zero]
    rw [Finset.sum_range_succ _ (i + 1), Finset.sum_range_succ _ i,
      Finset.sum_range_succ _ (i + 1), Finset.sum_range_succ _ i, ← hprefix]
    rw [viewingProb_swapSlots_self, viewingProb_swapSlots_succ, viewingProb_succ lam i,
      swapSlots_self, swapSlots_self, swapSlots_self,
      swapSlots_succ, swapSlots_succ, swapSlots_succ]
    ring
  | succ d ih =>
    rw [← Nat.add_assoc (i + 2) d 1, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlast :
        viewingProb (swapSlots i lam) (i + 2 + d) * swapSlots i lam (i + 2 + d) *
            swapSlots i p (i + 2 + d) * swapSlots i ω (i + 2 + d) =
          viewingProb lam (i + 2 + d) * lam (i + 2 + d) * p (i + 2 + d) * ω (i + 2 + d) := by
      rw [viewingProb_swapSlots_of_add_two_le i lam (Nat.le_add_right (i + 2) d),
        swapSlots_of_ne i lam (by omega) (by omega),
        swapSlots_of_ne i p (by omega) (by omega),
        swapSlots_of_ne i ω (by omega) (by omega)]
    rw [hlast]
    linarith

/-- Exact fixed-attention adjacent-swap revenue difference identity: for $i + 1 < \min(y, M)$,
$$\mathcal{R}(\sigma, y) - \mathcal{R}(\acute{\sigma}, y)
  = \Pr_{\sigma(i)}(\sigma)
    (p_{\sigma(i)}\omega_{\sigma(i)} - p_{\sigma(i+1)}\omega_{\sigma(i+1)})
    \lambda_{\sigma(i)}\lambda_{\sigma(i+1)}.$$ -/
theorem cascadeRevenueFixed_sub_swapSlots (lam p ω : ℕ → ℝ) {M y i : ℕ} (hi : i + 1 < min y M) :
    cascadeRevenueFixed lam p ω M y -
        cascadeRevenueFixed (swapSlots i lam) (swapSlots i p) (swapSlots i ω) M y =
      viewingProb lam i * (p i * ω i - p (i + 1) * ω (i + 1)) * lam i * lam (i + 1) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
  rw [cascadeRevenueFixed_def, cascadeRevenueFixed_def, hd]
  exact sum_range_sub_swapSlots_add_two_add lam p ω i d

/-- Rewriting `C.expectedRevenueFixed (swapSlots i σ) M y` in terms of swapped parameter streams. -/
theorem ProductCatalog.expectedRevenueFixed_swapSlots
    (C : ProductCatalog K) (σ : ℕ → Fin K) (i M y : ℕ) :
    C.expectedRevenueFixed (swapSlots i σ) M y =
      cascadeRevenueFixed
        (swapSlots i (fun k ↦ C.purchaseProb (σ k)))
        (swapSlots i (fun k ↦ C.price (σ k)))
        (swapSlots i (fun k ↦ C.commissionShare (σ k))) M y := by
  have h1 : (fun k ↦ C.purchaseProb (swapSlots i σ k)) =
      swapSlots i (fun k ↦ C.purchaseProb (σ k)) := (swapSlots_comp i C.purchaseProb σ).symm
  have h2 : (fun k ↦ C.price (swapSlots i σ k)) =
      swapSlots i (fun k ↦ C.price (σ k)) := (swapSlots_comp i C.price σ).symm
  have h3 : (fun k ↦ C.commissionShare (swapSlots i σ k)) =
      swapSlots i (fun k ↦ C.commissionShare (σ k)) := (swapSlots_comp i C.commissionShare σ).symm
  simp only [ProductCatalog.expectedRevenueFixed_def, h1, h2, h3]

theorem ProductCatalog.expectedRevenueFixed_sub_swapSlots
    (C : ProductCatalog K) (σ : ℕ → Fin K) {M y i : ℕ} (hi : i + 1 < min y M) :
    C.expectedRevenueFixed σ M y - C.expectedRevenueFixed (swapSlots i σ) M y =
      C.viewingProb σ i *
        (C.unitPlatformRevenue (σ i) - C.unitPlatformRevenue (σ (i + 1))) *
        C.purchaseProb (σ i) * C.purchaseProb (σ (i + 1)) := by
  rw [ProductCatalog.expectedRevenueFixed_def, C.expectedRevenueFixed_swapSlots,
    ProductCatalog.viewingProb_def,
    ProductCatalog.unitPlatformRevenue_def, ProductCatalog.unitPlatformRevenue_def]
  exact cascadeRevenueFixed_sub_swapSlots
    (fun k ↦ C.purchaseProb (σ k)) (fun k ↦ C.price (σ k)) (fun k ↦ C.commissionShare (σ k)) hi

/-- Exact random-attention adjacent-swap revenue difference identity: for $i + 1 < M$,
$$\mathbb{E}[\mathcal{R}(\sigma, Y)] - \mathbb{E}[\mathcal{R}(\acute{\sigma}, Y)]
  = H_{i+2} \Pr_{\sigma(i)}(\sigma)(p_i \omega_i - p_{i+1}\omega_{i+1})\lambda_i\lambda_{i+1}
    + h_{i+1} \Pr_{\sigma(i)}(\sigma)
      (\lambda_i p_i \omega_i - \lambda_{i+1} p_{i+1}\omega_{i+1}).$$ -/
theorem cascadeRevenueExpected_sub_swapSlots (lam p ω h : ℕ → ℝ) {M i : ℕ} (hi : i + 1 < M) :
    cascadeRevenueExpected lam p ω h M -
        cascadeRevenueExpected (swapSlots i lam) (swapSlots i p) (swapSlots i ω) h M =
      attentionTailProb h M (i + 1) *
          (viewingProb lam i * (p i * ω i - p (i + 1) * ω (i + 1)) * lam i * lam (i + 1)) +
        h (i + 1) *
          (viewingProb lam i * (lam i * p i * ω i - lam (i + 1) * p (i + 1) * ω (i + 1))) := by
  rw [cascadeRevenueExpected_def, cascadeRevenueExpected_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ y ∈ Finset.Ico 1 (M + 1),
      h y * cascadeRevenueFixed lam p ω M y -
        h y * cascadeRevenueFixed (swapSlots i lam) (swapSlots i p) (swapSlots i ω) M y =
      (if i + 2 ≤ y then
        h y * (viewingProb lam i * (p i * ω i - p (i + 1) * ω (i + 1)) * lam i * lam (i + 1))
      else 0) +
      (if y = i + 1 then
        h y * (viewingProb lam i * (lam i * p i * ω i - lam (i + 1) * p (i + 1) * ω (i + 1)))
      else 0) := by
    intro y hy
    have hyM : y ≤ M := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hy).2
    rcases Nat.lt_trichotomy y (i + 1) with hlt | rfl | hgt
    · have hle : min y M ≤ i := by omega
      have hcongr := cascadeRevenueFixed_congr (M := M) (y := y)
        (lam₁ := swapSlots i lam) (lam₂ := lam)
        (p₁ := swapSlots i p) (p₂ := p)
        (ω₁ := swapSlots i ω) (ω₂ := ω)
        (fun k hk ↦ swapSlots_of_ne i lam (by omega) (by omega))
        (fun k hk ↦ swapSlots_of_ne i p (by omega) (by omega))
        (fun k hk ↦ swapSlots_of_ne i ω (by omega) (by omega))
      rw [hcongr, sub_self]
      have hf1 : ¬ i + 2 ≤ y := by omega
      have hf2 : y ≠ i + 1 := by omega
      simp [hf1, hf2]
    · have hf1 : ¬ i + 2 ≤ i + 1 := by omega
      simp only [hf1, ↓reduceIte, zero_add]
      rw [cascadeRevenueFixed_of_le _ _ _ (Nat.le_of_lt hi),
        cascadeRevenueFixed_of_le _ _ _ (Nat.le_of_lt hi),
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hpref :
          ∑ k ∈ Finset.range i,
              viewingProb (swapSlots i lam) k * swapSlots i lam k *
                swapSlots i p k * swapSlots i ω k =
            ∑ k ∈ Finset.range i, viewingProb lam k * lam k * p k * ω k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k < i := Finset.mem_range.mp hk
        rw [viewingProb_swapSlots_of_le i lam (Nat.le_of_lt hki),
          swapSlots_of_ne i lam (Nat.ne_of_lt hki) (by omega),
          swapSlots_of_ne i p (Nat.ne_of_lt hki) (by omega),
          swapSlots_of_ne i ω (Nat.ne_of_lt hki) (by omega)]
      rw [hpref, viewingProb_swapSlots_self, swapSlots_self, swapSlots_self, swapSlots_self]
      ring
    · have hf2 : y ≠ i + 1 := by omega
      have hge2 : i + 2 ≤ y := by omega
      have hi' : i + 1 < min y M := by omega
      simp only [hge2, hf2, ↓reduceIte, add_zero]
      rw [← mul_sub, cascadeRevenueFixed_sub_swapSlots lam p ω hi']
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have h1 :
      (∑ y ∈ Finset.Ico 1 (M + 1),
        if i + 2 ≤ y then
          h y * (viewingProb lam i * (p i * ω i - p (i + 1) * ω (i + 1)) * lam i * lam (i + 1))
        else 0) =
      attentionTailProb h M (i + 1) *
        (viewingProb lam i * (p i * ω i - p (i + 1) * ω (i + 1)) * lam i * lam (i + 1)) := by
    rw [← Finset.sum_filter, attentionTailProb_def, Finset.sum_mul]
    have hfilt :
        (Finset.Ico 1 (M + 1)).filter (fun y ↦ i + 2 ≤ y) = Finset.Ico (i + 2) (M + 1) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    rw [hfilt]
  have h2 :
      (∑ y ∈ Finset.Ico 1 (M + 1),
        if y = i + 1 then
          h y * (viewingProb lam i * (lam i * p i * ω i - lam (i + 1) * p (i + 1) * ω (i + 1)))
        else 0) =
      h (i + 1) *
        (viewingProb lam i * (lam i * p i * ω i - lam (i + 1) * p (i + 1) * ω (i + 1))) := by
    rw [Finset.sum_ite_eq']
    have hmem : i + 1 ∈ Finset.Ico 1 (M + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    simp [hmem]
  rw [h1, h2]

theorem cascadeRevenueFixed_lt_swapSlots_iff {lam p ω : ℕ → ℝ} {M y i : ℕ}
    (hi : i + 1 < min y M) (hprev : ∀ s < i, lam s < 1)
    (hlami : 0 < lam i) (hlami1 : 0 < lam (i + 1)) :
    cascadeRevenueFixed lam p ω M y <
        cascadeRevenueFixed (swapSlots i lam) (swapSlots i p) (swapSlots i ω) M y ↔
      p i * ω i < p (i + 1) * ω (i + 1) := by
  have hsub := cascadeRevenueFixed_sub_swapSlots lam p ω hi
  have hv : 0 < viewingProb lam i := viewingProb_pos hprev
  have hpos : 0 < viewingProb lam i * lam i * lam (i + 1) := mul_pos (mul_pos hv hlami) hlami1
  have hrew :
      cascadeRevenueFixed (swapSlots i lam) (swapSlots i p) (swapSlots i ω) M y -
          cascadeRevenueFixed lam p ω M y =
        (viewingProb lam i * lam i * lam (i + 1)) * (p (i + 1) * ω (i + 1) - p i * ω i) := by
    linarith
  rw [← sub_pos, hrew, mul_pos_iff_of_pos_left hpos, sub_pos]

theorem cascadeRevenueFixed_le_swapSlots_iff {lam p ω : ℕ → ℝ} {M y i : ℕ}
    (hi : i + 1 < min y M) (hprev : ∀ s < i, lam s < 1)
    (hlami : 0 < lam i) (hlami1 : 0 < lam (i + 1)) :
    cascadeRevenueFixed lam p ω M y ≤
        cascadeRevenueFixed (swapSlots i lam) (swapSlots i p) (swapSlots i ω) M y ↔
      p i * ω i ≤ p (i + 1) * ω (i + 1) := by
  have hsub := cascadeRevenueFixed_sub_swapSlots lam p ω hi
  have hv : 0 < viewingProb lam i := viewingProb_pos hprev
  have hpos : 0 < viewingProb lam i * lam i * lam (i + 1) := mul_pos (mul_pos hv hlami) hlami1
  have hrew :
      cascadeRevenueFixed (swapSlots i lam) (swapSlots i p) (swapSlots i ω) M y -
          cascadeRevenueFixed lam p ω M y =
        (viewingProb lam i * lam i * lam (i + 1)) * (p (i + 1) * ω (i + 1) - p i * ω i) := by
    linarith
  rw [← sub_nonneg, hrew, mul_nonneg_iff_of_pos_left hpos, sub_nonneg]

theorem ownBrand_swap_strictly_increases_revenue {lam p ω : ℕ → ℝ} {M y i : ℕ}
    (hi : i + 1 < min y M) (hprev : ∀ s < i, lam s < 1)
    (hlami : 0 < lam i) (hlami1 : 0 < lam (i + 1))
    (hown : ω (i + 1) = 1) (hrev : p i * ω i < p (i + 1)) :
    cascadeRevenueFixed lam p ω M y <
      cascadeRevenueFixed (swapSlots i lam) (swapSlots i p) (swapSlots i ω) M y := by
  rw [cascadeRevenueFixed_lt_swapSlots_iff hi hprev hlami hlami1, hown, mul_one]
  exact hrev

theorem ProductCatalog.ownBrand_swap_strictly_increases_revenue
    (C : ProductCatalog K) (σ : ℕ → Fin K) {M y i : ℕ}
    (hi : i + 1 < min y M) (hprev : ∀ s < i, C.purchaseProb (σ s) < 1)
    (hlami : 0 < C.purchaseProb (σ i)) (hlami1 : 0 < C.purchaseProb (σ (i + 1)))
    (hown : C.commissionShare (σ (i + 1)) = 1)
    (hrev : C.unitPlatformRevenue (σ i) < C.price (σ (i + 1))) :
    C.expectedRevenueFixed σ M y < C.expectedRevenueFixed (swapSlots i σ) M y := by
  rw [ProductCatalog.unitPlatformRevenue_def] at hrev
  rw [ProductCatalog.expectedRevenueFixed_def, C.expectedRevenueFixed_swapSlots]
  exact Papers.arxiv_2307_09479.ownBrand_swap_strictly_increases_revenue
    hi hprev hlami hlami1 hown hrev

/-! ### Global Lemma 1 Optimality via Inversion-Count Induction -/

private def finPermInvSet {m : ℕ} (π : Equiv.Perm (Fin m)) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun ab ↦ ab.1 < ab.2 ∧ π ab.2 < π ab.1

private def finPermInvCount {m : ℕ} (π : Equiv.Perm (Fin m)) : ℕ :=
  (finPermInvSet π).card

private theorem finPerm_le_of_strictMono {m : ℕ} (π : Equiv.Perm (Fin m)) (hπ : StrictMono π) :
    ∀ k : Fin m, (k : ℕ) ≤ (π k : ℕ) := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : (π ⟨k, Nat.lt_of_succ_lt hk⟩ : ℕ) < (π ⟨k + 1, hk⟩ : ℕ) :=
      hπ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have ihk : k ≤ (π ⟨k, Nat.lt_of_succ_lt hk⟩ : ℕ) := ih (Nat.lt_of_succ_lt hk)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ihk hlt)

private theorem finPerm_eq_refl_of_strictMono {m : ℕ} (π : Equiv.Perm (Fin m))
    (hπ : StrictMono π) : π = Equiv.refl (Fin m) := by
  ext k
  have hinv_mono : StrictMono (π.symm : Fin m → Fin m) := by
    intro a b hab
    by_contra hle
    have hle' : π.symm b ≤ π.symm a := le_of_not_gt hle
    have hmono : b ≤ a := by simpa using hπ.monotone hle'
    exact (not_le_of_gt hab) hmono
  have h1 : (k : ℕ) ≤ (π k : ℕ) := finPerm_le_of_strictMono π hπ k
  have h2 : (π k : ℕ) ≤ (π.symm (π k) : ℕ) := finPerm_le_of_strictMono π.symm hinv_mono (π k)
  simp only [Equiv.symm_apply_apply] at h2
  simp only [Equiv.refl_apply]
  exact Nat.le_antisymm h2 h1

private theorem strictMono_finPerm_of_adj {m : ℕ} (π : Equiv.Perm (Fin m))
    (hadj : ∀ i : ℕ, ∀ hi : i + 1 < m,
      (π ⟨i, Nat.lt_of_succ_lt hi⟩ : ℕ) < (π ⟨i + 1, hi⟩ : ℕ)) :
    StrictMono π := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  rw [Fin.lt_def] at hab ⊢
  dsimp only at hab ⊢
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
    · have ihb := ih (Nat.lt_of_succ_lt hb) hlt
      exact lt_trans ihb (hadj b hb)
    · exact hadj a hb

private theorem finPermInvCount_swap_lt {m : ℕ} (π : Equiv.Perm (Fin m)) {i : ℕ}
    (hi : i + 1 < m)
    (hinv : π ⟨i + 1, hi⟩ < π ⟨i, Nat.lt_of_succ_lt hi⟩) :
    finPermInvCount (Equiv.trans (Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩) π) <
      finPermInvCount π := by
  let i₀ : Fin m := ⟨i, Nat.lt_of_succ_lt hi⟩
  let i₁ : Fin m := ⟨i + 1, hi⟩
  let s : Equiv.Perm (Fin m) := Equiv.swap i₀ i₁
  let π' : Equiv.Perm (Fin m) := Equiv.trans s π
  have hinj : Function.Injective (Prod.map s s) := s.injective.prodMap s.injective
  have hle :
      (finPermInvSet π').card ≤ ((finPermInvSet π).erase (i₀, i₁)).card := by
    refine Finset.card_le_card_of_injOn (Prod.map s s) (fun ab hab ↦ ?_)
      (fun _ _ _ _ heq ↦ hinj heq)
    rcases ab with ⟨a, b⟩
    rw [Finset.mem_coe, finPermInvSet, Finset.mem_filter] at hab
    obtain ⟨_, hab_lt, hπ_lt⟩ := hab
    have hnot : ¬ (a = i₀ ∧ b = i₁) := by
      rintro ⟨rfl, rfl⟩
      simp only [π', Equiv.trans_apply, s, Equiv.swap_apply_right,
        Equiv.swap_apply_left] at hπ_lt
      exact absurd hπ_lt (not_lt_of_gt hinv)
    have hne_pair : (s a, s b) ≠ (i₀, i₁) := by
      intro heq
      have hsa : s a = i₀ := congrArg Prod.fst heq
      have hsb : s b = i₁ := congrArg Prod.snd heq
      have ha' : a = s i₀ := by simpa [s] using congrArg s hsa
      have hb' : b = s i₁ := by simpa [s] using congrArg s hsb
      simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right] at ha' hb'
      subst ha'; subst hb'
      exact absurd hab_lt (not_lt_of_gt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))
    have hslt : s a < s b := by
      by_cases ha0 : a = i₀
      · subst ha0
        have hb1 : b ≠ i₁ := fun h ↦ hnot ⟨rfl, h⟩
        have hlt1 : i₁ < b := lt_of_le_of_ne (Nat.succ_le_of_lt hab_lt) hb1.symm
        simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab_lt.ne' hb1]
        exact hlt1
      · by_cases ha1 : a = i₁
        · subst ha1
          have hba0 : b ≠ i₀ := fun h ↦ by
            subst h
            exact absurd hab_lt (not_lt_of_gt (Nat.lt_succ_self i))
          have hba1 : b ≠ i₁ := hab_lt.ne'
          simp only [s, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hba0 hba1]
          exact lt_trans (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)) hab_lt
        · by_cases hb0 : b = i₀
          · subst hb0
            have ha_lt_i₁ : a < i₁ := lt_trans hab_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
            simp only [s, Equiv.swap_apply_of_ne_of_ne ha0 ha1, Equiv.swap_apply_left]
            exact ha_lt_i₁
          · by_cases hb1 : b = i₁
            · subst hb1
              have ha_lt_i₀ : a < i₀ := lt_of_le_of_ne (Nat.lt_succ_iff.mp hab_lt) ha0
              simp only [s, Equiv.swap_apply_of_ne_of_ne ha0 ha1, Equiv.swap_apply_right]
              exact ha_lt_i₀
            · simp only [s, Equiv.swap_apply_of_ne_of_ne ha0 ha1,
                Equiv.swap_apply_of_ne_of_ne hb0 hb1]
              exact hab_lt
    refine Finset.mem_erase.mpr ⟨hne_pair, ?_⟩
    simpa [finPermInvSet, π', Equiv.trans_apply] using ⟨hslt, hπ_lt⟩
  have hmem : (i₀, i₁) ∈ finPermInvSet π := by
    simp only [finPermInvSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Fin.mk_lt_mk.mpr (Nat.lt_succ_self i), hinv⟩
  exact lt_of_le_of_lt hle (Finset.card_erase_lt_of_mem hmem)

/-- Canonical extension of a finite permutation `π : Equiv.Perm (Fin m)` to `ℕ → ℕ` fixing all
indices `k ≥ m`. -/
def extendFinPerm {m : ℕ} (π : Equiv.Perm (Fin m)) (k : ℕ) : ℕ :=
  if hk : k < m then (π ⟨k, hk⟩ : ℕ) else k

/-- Evaluation of `extendFinPerm π` on an index `k < m`. -/
theorem extendFinPerm_of_lt {m : ℕ} (π : Equiv.Perm (Fin m)) {k : ℕ} (hk : k < m) :
    extendFinPerm π k = (π ⟨k, hk⟩ : ℕ) := by
  rw [extendFinPerm]
  split_ifs
  rfl

/-- `extendFinPerm π` preserves indices strictly below `m`. -/
theorem extendFinPerm_lt {m : ℕ} (π : Equiv.Perm (Fin m)) {k : ℕ} (hk : k < m) :
    extendFinPerm π k < m := by
  rw [extendFinPerm_of_lt π hk]
  exact (π ⟨k, hk⟩).isLt

private theorem cascadeRevenueFixed_extendFinPerm_le
    (lam p ω : ℕ → ℝ) {M y : ℕ}
    (hlam : ∀ k < min y M, 0 < lam k ∧ lam k < 1)
    (hdesc : ∀ i j, i < j → j < min y M → p j * ω j ≤ p i * ω i)
    (π : Equiv.Perm (Fin (min y M))) :
    cascadeRevenueFixed (fun k ↦ lam (extendFinPerm π k)) (fun k ↦ p (extendFinPerm π k))
        (fun k ↦ ω (extendFinPerm π k)) M y ≤
      cascadeRevenueFixed lam p ω M y := by
  induction hn : finPermInvCount π using Nat.strong_induction_on generalizing π with
  | ind n ih =>
    by_cases hadj : ∀ i : ℕ, ∀ hi : i + 1 < min y M,
        (π ⟨i, Nat.lt_of_succ_lt hi⟩ : ℕ) < (π ⟨i + 1, hi⟩ : ℕ)
    · have hrefl : π = Equiv.refl (Fin (min y M)) :=
        finPerm_eq_refl_of_strictMono π (strictMono_finPerm_of_adj π hadj)
      have hcongr :
          cascadeRevenueFixed (fun k ↦ lam (extendFinPerm π k))
              (fun k ↦ p (extendFinPerm π k)) (fun k ↦ ω (extendFinPerm π k)) M y =
            cascadeRevenueFixed lam p ω M y :=
        cascadeRevenueFixed_congr
          (fun k hk ↦ by rw [extendFinPerm_of_lt π hk, hrefl]; simp)
          (fun k hk ↦ by rw [extendFinPerm_of_lt π hk, hrefl]; simp)
          (fun k hk ↦ by rw [extendFinPerm_of_lt π hk, hrefl]; simp)
      exact le_of_eq hcongr
    · push Not at hadj
      obtain ⟨i, hi, hle_idx⟩ := hadj
      let i₀ : Fin (min y M) := ⟨i, Nat.lt_of_succ_lt hi⟩
      let i₁ : Fin (min y M) := ⟨i + 1, hi⟩
      have hne_idx : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
      have hne_val : π i₁ ≠ π i₀ := fun heq ↦ hne_idx.symm (π.injective heq)
      have hinv : π i₁ < π i₀ :=
        Fin.lt_def.mpr (lt_of_le_of_ne hle_idx (Fin.val_ne_of_ne hne_val))
      let s := Equiv.swap i₀ i₁
      let π' := Equiv.trans s π
      have hlt_count : finPermInvCount π' < n := by
        rw [← hn]
        exact finPermInvCount_swap_lt π hi hinv
      have hih : cascadeRevenueFixed (fun k ↦ lam (extendFinPerm π' k))
          (fun k ↦ p (extendFinPerm π' k)) (fun k ↦ ω (extendFinPerm π' k)) M y ≤
          cascadeRevenueFixed lam p ω M y := ih (finPermInvCount π') hlt_count π' rfl
      have hswap_congr :
          cascadeRevenueFixed (swapSlots i (fun k ↦ lam (extendFinPerm π k)))
              (swapSlots i (fun k ↦ p (extendFinPerm π k)))
              (swapSlots i (fun k ↦ ω (extendFinPerm π k))) M y =
            cascadeRevenueFixed (fun k ↦ lam (extendFinPerm π' k))
              (fun k ↦ p (extendFinPerm π' k)) (fun k ↦ ω (extendFinPerm π' k)) M y := by
        have hext : ∀ k < min y M,
            swapSlots i (extendFinPerm π) k = extendFinPerm π' k := by
          intro k hk
          rw [swapSlots_def, extendFinPerm_of_lt π' hk]
          by_cases hk0 : k = i
          · subst hk0
            have hsw : Equiv.swap k (k + 1) k = k + 1 := Equiv.swap_apply_left k (k + 1)
            rw [hsw, extendFinPerm_of_lt π hi]
            simp [π', s, i₀, i₁]
          · by_cases hk1 : k = i + 1
            · subst hk1
              have hsw : Equiv.swap i (i + 1) (i + 1) = i := Equiv.swap_apply_right i (i + 1)
              rw [hsw, extendFinPerm_of_lt π (Nat.lt_of_succ_lt hi)]
              simp [π', s, i₀, i₁]
            · have hk_sw : Equiv.swap i (i + 1) k = k := Equiv.swap_apply_of_ne_of_ne hk0 hk1
              have hk_ne0 : (⟨k, hk⟩ : Fin (min y M)) ≠ i₀ := by simp [i₀, Fin.ext_iff, hk0]
              have hk_ne1 : (⟨k, hk⟩ : Fin (min y M)) ≠ i₁ := by simp [i₁, Fin.ext_iff, hk1]
              rw [hk_sw, extendFinPerm_of_lt π hk]
              simp [π', s, Equiv.swap_apply_of_ne_of_ne hk_ne0 hk_ne1]
        refine cascadeRevenueFixed_congr (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
        · exact (congrFun (swapSlots_comp i lam (extendFinPerm π)) k).trans
            (congrArg lam (hext k hk))
        · exact (congrFun (swapSlots_comp i p (extendFinPerm π)) k).trans
            (congrArg p (hext k hk))
        · exact (congrFun (swapSlots_comp i ω (extendFinPerm π)) k).trans
            (congrArg ω (hext k hk))
      have hsub := cascadeRevenueFixed_sub_swapSlots
        (fun k ↦ lam (extendFinPerm π k)) (fun k ↦ p (extendFinPerm π k))
        (fun k ↦ ω (extendFinPerm π k)) hi
      have hv_pos : 0 < viewingProb (fun k ↦ lam (extendFinPerm π k)) i := by
        refine viewingProb_pos fun s hs ↦ ?_
        have hs_lt : s < min y M := lt_trans hs (Nat.lt_of_succ_lt hi)
        exact (hlam _ (extendFinPerm_lt π hs_lt)).2
      have hlami_pos : 0 < lam (extendFinPerm π i) :=
        (hlam _ (extendFinPerm_lt π (Nat.lt_of_succ_lt hi))).1
      have hlami1_pos : 0 < lam (extendFinPerm π (i + 1)) :=
        (hlam _ (extendFinPerm_lt π hi)).1
      have hrev_le :
          p (extendFinPerm π i) * ω (extendFinPerm π i) ≤
            p (extendFinPerm π (i + 1)) * ω (extendFinPerm π (i + 1)) := by
        rw [extendFinPerm_of_lt π (Nat.lt_of_succ_lt hi), extendFinPerm_of_lt π hi]
        exact hdesc _ _ hinv (π i₀).isLt
      have hdiff_nonpos :
          p (extendFinPerm π i) * ω (extendFinPerm π i) -
            p (extendFinPerm π (i + 1)) * ω (extendFinPerm π (i + 1)) ≤ 0 :=
        sub_nonpos.mpr hrev_le
      have hprod_nonpos :
          viewingProb (fun k ↦ lam (extendFinPerm π k)) i *
              (p (extendFinPerm π i) * ω (extendFinPerm π i) -
                p (extendFinPerm π (i + 1)) * ω (extendFinPerm π (i + 1))) *
              lam (extendFinPerm π i) * lam (extendFinPerm π (i + 1)) ≤ 0 := by
        have h1 :
            viewingProb (fun k ↦ lam (extendFinPerm π k)) i *
              (p (extendFinPerm π i) * ω (extendFinPerm π i) -
                p (extendFinPerm π (i + 1)) * ω (extendFinPerm π (i + 1))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hv_pos.le hdiff_nonpos
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg h1 hlami_pos.le) hlami1_pos.le
      linarith

/-- **Global Lemma 1 Optimality (over arbitrary `π : Equiv.Perm ℕ` fixing slots `≥ min y M`)**:
if ranking `σ` deploys products in descending order of per-sale platform revenue
$p_{\sigma(j)}\omega_{\sigma(j)} \le p_{\sigma(i)}\omega_{\sigma(i)}$ for $i < j < \min(y, M)$
and $\lambda_k \in (0, 1)$, then `σ` maximizes `C.expectedRevenueFixed (σ ∘ π) M y` globally over
every permutation `π : Equiv.Perm ℕ` of the active slots. -/
theorem lemma1_descending_maximizes_revenue_perm
    (C : ProductCatalog K) (σ : ℕ → Fin K) {M y : ℕ}
    (hdesc : ∀ i j, i < j → j < min y M →
      C.unitPlatformRevenue (σ j) ≤ C.unitPlatformRevenue (σ i))
    (hlam : ∀ k, 0 < C.purchaseProb k ∧ C.purchaseProb k < 1)
    (π : Equiv.Perm ℕ) (hfix : ∀ k, min y M ≤ k → π k = k) :
    C.expectedRevenueFixed (σ ∘ π) M y ≤ C.expectedRevenueFixed σ M y := by
  have hmem : ∀ k < min y M, π k < min y M := by
    intro k hk
    by_contra hge
    have hge' : min y M ≤ π k := Nat.le_of_not_lt hge
    have hpi : π (π k) = π k := hfix (π k) hge'
    have hkk : π k = k := π.injective hpi
    omega
  have hmem_symm : ∀ k < min y M, π.symm k < min y M := by
    intro k hk
    by_contra hge
    have hge' : min y M ≤ π.symm k := Nat.le_of_not_lt hge
    have hpi : π (π.symm k) = π.symm k := hfix (π.symm k) hge'
    rw [Equiv.apply_symm_apply] at hpi
    omega
  let πFin : Equiv.Perm (Fin (min y M)) :=
    { toFun := fun ⟨k, hk⟩ ↦ ⟨π k, hmem k hk⟩
      invFun := fun ⟨k, hk⟩ ↦ ⟨π.symm k, hmem_symm k hk⟩
      left_inv := fun ⟨k, hk⟩ ↦ Fin.ext (π.symm_apply_apply k)
      right_inv := fun ⟨k, hk⟩ ↦ Fin.ext (π.apply_symm_apply k) }
  have hcongr :
      C.expectedRevenueFixed (σ ∘ π) M y =
        cascadeRevenueFixed (fun k ↦ C.purchaseProb (σ (extendFinPerm πFin k)))
          (fun k ↦ C.price (σ (extendFinPerm πFin k)))
          (fun k ↦ C.commissionShare (σ (extendFinPerm πFin k))) M y := by
    rw [ProductCatalog.expectedRevenueFixed_def]
    refine cascadeRevenueFixed_congr (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · simp [extendFinPerm, hk, πFin]
    · simp [extendFinPerm, hk, πFin]
    · simp [extendFinPerm, hk, πFin]
  rw [hcongr, ProductCatalog.expectedRevenueFixed_def]
  simp only [ProductCatalog.unitPlatformRevenue_def] at hdesc
  exact cascadeRevenueFixed_extendFinPerm_le
    (fun k ↦ C.purchaseProb (σ k)) (fun k ↦ C.price (σ k)) (fun k ↦ C.commissionShare (σ k))
    (fun k _ ↦ hlam (σ k)) hdesc πFin

/-- **Global Lemma 1 Optimality (`Equiv.Perm (Fin (min y M))` formulation)**: any permutation
`τ : Equiv.Perm (Fin (min y M))` applied to a descending ranking `σ` achieves at most
`C.expectedRevenueFixed σ M y`. -/
theorem lemma1_descending_maximizes_revenue_fin
    (C : ProductCatalog K) (σ : ℕ → Fin K) {M y : ℕ}
    (hdesc : ∀ i j, i < j → j < min y M →
      C.unitPlatformRevenue (σ j) ≤ C.unitPlatformRevenue (σ i))
    (hlam : ∀ k, 0 < C.purchaseProb k ∧ C.purchaseProb k < 1)
    (τ : Equiv.Perm (Fin (min y M))) :
    C.expectedRevenueFixed (fun k ↦ σ (extendFinPerm τ k)) M y ≤ C.expectedRevenueFixed σ M y := by
  rw [ProductCatalog.expectedRevenueFixed_def, ProductCatalog.expectedRevenueFixed_def]
  simp only [ProductCatalog.unitPlatformRevenue_def] at hdesc
  exact cascadeRevenueFixed_extendFinPerm_le
    (fun k ↦ C.purchaseProb (σ k)) (fun k ↦ C.price (σ k)) (fun k ↦ C.commissionShare (σ k))
    (fun k _ ↦ hlam (σ k)) hdesc τ

/-- **Global Lemma 1 Optimality ($\sigma \in \pi(S)$ formulation)**: given a shortlisted assortment
`S : Finset (Fin K)` with `S.card = min y M`, if `σ₀ : ℕ → Fin K` bijectively displays `S` in
descending per-sale revenue order across `0, ..., min y M - 1`, then for ANY competing ranking
`σ₁ : ℕ → Fin K` that also bijectively displays `S` on `0, ..., min y M - 1`,
`C.expectedRevenueFixed σ₁ M y ≤ C.expectedRevenueFixed σ₀ M y`. -/
theorem lemma1_descending_maximizes_revenue_finset
    (C : ProductCatalog K) (S : Finset (Fin K)) {M y : ℕ} (hcard : S.card = min y M)
    (σ₀ σ₁ : ℕ → Fin K)
    (hσ₀_mem : ∀ k < min y M, σ₀ k ∈ S)
    (hσ₀_inj : ∀ i j, i < min y M → j < min y M → σ₀ i = σ₀ j → i = j)
    (hσ₁_mem : ∀ k < min y M, σ₁ k ∈ S)
    (hσ₁_inj : ∀ i j, i < min y M → j < min y M → σ₁ i = σ₁ j → i = j)
    (hdesc : ∀ i j, i < j → j < min y M →
      C.unitPlatformRevenue (σ₀ j) ≤ C.unitPlatformRevenue (σ₀ i))
    (hlam : ∀ k, 0 < C.purchaseProb k ∧ C.purchaseProb k < 1) :
    C.expectedRevenueFixed σ₁ M y ≤ C.expectedRevenueFixed σ₀ M y := by
  have heq_f : ∀ f : Fin (min y M) → S, Function.Injective f → Function.Bijective f := by
    intro f hf
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf, ?_⟩
    simp [Fintype.card_coe, hcard]
  let f₀ : Fin (min y M) → S := fun ⟨k, hk⟩ ↦ ⟨σ₀ k, hσ₀_mem k hk⟩
  let f₁ : Fin (min y M) → S := fun ⟨k, hk⟩ ↦ ⟨σ₁ k, hσ₁_mem k hk⟩
  have hf₀_inj : Function.Injective f₀ := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hval : σ₀ i = σ₀ j := congrArg Subtype.val hij
    exact Fin.ext (hσ₀_inj i j hi hj hval)
  have hf₁_inj : Function.Injective f₁ := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hval : σ₁ i = σ₁ j := congrArg Subtype.val hij
    exact Fin.ext (hσ₁_inj i j hi hj hval)
  let e₀ : Fin (min y M) ≃ S := Equiv.ofBijective f₀ (heq_f f₀ hf₀_inj)
  let e₁ : Fin (min y M) ≃ S := Equiv.ofBijective f₁ (heq_f f₁ hf₁_inj)
  let τ : Equiv.Perm (Fin (min y M)) := e₁.trans e₀.symm
  have hcongr :
      C.expectedRevenueFixed σ₁ M y =
        C.expectedRevenueFixed (fun k ↦ σ₀ (extendFinPerm τ k)) M y := by
    rw [ProductCatalog.expectedRevenueFixed_def, ProductCatalog.expectedRevenueFixed_def]
    refine cascadeRevenueFixed_congr (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    all_goals
      have heq_k : σ₀ (extendFinPerm τ k) = σ₁ k := by
        rw [extendFinPerm_of_lt τ hk]
        have happly : e₀ (τ ⟨k, hk⟩) = e₁ ⟨k, hk⟩ := by
          simp [τ]
        have := congrArg Subtype.val happly
        simpa [e₀, e₁, f₀, f₁] using this
      rw [heq_k]
  rw [hcongr]
  exact lemma1_descending_maximizes_revenue_fin C σ₀ hdesc hlam τ

theorem lemma1_optimal_descending_unitPlatformRevenue
    (C : ProductCatalog K) (σ : ℕ → Fin K) {M y : ℕ}
    (hopt : ∀ π : Equiv.Perm ℕ, (∀ k, min y M ≤ k → π k = k) →
      C.expectedRevenueFixed (σ ∘ π) M y ≤ C.expectedRevenueFixed σ M y)
    (hlam : ∀ k, 0 < C.purchaseProb k ∧ C.purchaseProb k < 1)
    {i : ℕ} (hi : i + 1 < min y M) :
    C.unitPlatformRevenue (σ (i + 1)) ≤ C.unitPlatformRevenue (σ i) := by
  have hsupp : ∀ k, min y M ≤ k → Equiv.swap i (i + 1) k = k := fun k hk ↦
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hle : C.expectedRevenueFixed (swapSlots i σ) M y ≤ C.expectedRevenueFixed σ M y := by
    rw [swapSlots_eq_comp i σ]
    exact hopt (Equiv.swap i (i + 1)) hsupp
  by_contra hlt
  push Not at hlt
  rw [ProductCatalog.unitPlatformRevenue_def, ProductCatalog.unitPlatformRevenue_def] at hlt
  have hstrict : C.expectedRevenueFixed σ M y < C.expectedRevenueFixed (swapSlots i σ) M y := by
    rw [ProductCatalog.expectedRevenueFixed_def, C.expectedRevenueFixed_swapSlots]
    exact (cascadeRevenueFixed_lt_swapSlots_iff hi
      (fun s _ ↦ (hlam (σ s)).2) (hlam (σ i)).1 (hlam (σ (i + 1))).1).mpr hlt
  linarith

theorem lemma1_optimal_descending_price
    (C : ProductCatalog K) (σ : ℕ → Fin K) {M y : ℕ} {ω₀ : ℝ}
    (hω₀ : 0 < ω₀) (hω : ∀ k < min y M, C.commissionShare (σ k) = ω₀)
    (hopt : ∀ π : Equiv.Perm ℕ, (∀ k, min y M ≤ k → π k = k) →
      C.expectedRevenueFixed (σ ∘ π) M y ≤ C.expectedRevenueFixed σ M y)
    (hlam : ∀ k, 0 < C.purchaseProb k ∧ C.purchaseProb k < 1)
    {i : ℕ} (hi : i + 1 < min y M) :
    C.price (σ (i + 1)) ≤ C.price (σ i) := by
  have hrev := lemma1_optimal_descending_unitPlatformRevenue C σ hopt hlam hi
  have hi0 : i < min y M := Nat.lt_of_succ_lt hi
  rw [ProductCatalog.unitPlatformRevenue_def, ProductCatalog.unitPlatformRevenue_def,
    hω (i + 1) hi, hω i hi0] at hrev
  exact le_of_mul_le_mul_right hrev hω₀

/-- **Full Lemma 1 Necessary and Sufficient Characterization**: when $\lambda_k \in (0, 1)$, a
ranking `σ` maximizes `C.expectedRevenueFixed (σ ∘ π) M y` across ALL permutations `π` of the
active slots `[0, min y M)` if and only if per-sale platform revenue
$p_{\sigma(i)}\omega_{\sigma(i)}$ is non-increasing in slot position $i$. -/
theorem lemma1_descending_maximizes_revenue_iff
    (C : ProductCatalog K) (σ : ℕ → Fin K) {M y : ℕ}
    (hlam : ∀ k, 0 < C.purchaseProb k ∧ C.purchaseProb k < 1) :
    (∀ π : Equiv.Perm ℕ, (∀ k, min y M ≤ k → π k = k) →
      C.expectedRevenueFixed (σ ∘ π) M y ≤ C.expectedRevenueFixed σ M y) ↔
    (∀ i, i + 1 < min y M →
      C.unitPlatformRevenue (σ (i + 1)) ≤ C.unitPlatformRevenue (σ i)) := by
  constructor
  · intro hopt i hi
    exact lemma1_optimal_descending_unitPlatformRevenue C σ hopt hlam hi
  · intro hadj π hfix
    have hdesc : ∀ i j, i < j → j < min y M →
        C.unitPlatformRevenue (σ j) ≤ C.unitPlatformRevenue (σ i) := by
      intro i j hij hj
      induction j with
      | zero => omega
      | succ j ih =>
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
        · exact (hadj j hj).trans (ih hlt (Nat.lt_of_succ_lt hj))
        · exact hadj i hj
    exact lemma1_descending_maximizes_revenue_perm C σ hdesc hlam π hfix

/-! ### Strengthened Counterexamples to Literal Ascending Ordering in Lemma 1 -/

/-- Two-product catalog witness satisfying both Stage 1 and Stage 2 thresholds with strictly
increasing prices ($p_0 = 100 < 200 = p_1$) and uniform commission share $\omega = 1/2$. -/
noncomputable def twoProductBenchmarkCatalog : ProductCatalog 2 where
  reviewCount := fun _ ↦ 10
  avgRating := fun k ↦ if k = 0 then 4 else 5
  price := fun k ↦ if k = 0 then 100 else 200
  purchaseProb := fun _ ↦ 1 / 2
  commissionShare := fun _ ↦ 1 / 2

/-- Ascending-price display order `(0, 1)` on `twoProductBenchmarkCatalog`. -/
def ascendingBenchmarkRanking : ℕ → Fin 2
  | 0 => 0
  | _ => 1

/-- Descending-price display order `(1, 0)` obtained by swapping slots `0` and `1`. -/
def descendingBenchmarkRanking : ℕ → Fin 2 :=
  swapSlots 0 ascendingBenchmarkRanking

theorem twoProductBenchmarkCatalog_meetsTwoStageThresholds (k : Fin 2) :
    twoProductBenchmarkCatalog.MeetsTwoStageThresholds Finset.univ Finset.univ k := by
  rw [ProductCatalog.meetsTwoStageThresholds_iff,
    ProductCatalog.stageOneThreshold_def, ProductCatalog.stageTwoThreshold_def]
  have h1 : stageOneThreshold (Finset.univ : Finset (Fin 2))
      twoProductBenchmarkCatalog.avgRating twoProductBenchmarkCatalog.reviewCount = (10 : ℕ) := by
    refine stageOneThreshold_eq_of_const (fun _ _ ↦ rfl) ?_
    norm_num [Fin.sum_univ_two, twoProductBenchmarkCatalog]
  have h2 : stageTwoThreshold (Finset.univ : Finset (Fin 2))
      twoProductBenchmarkCatalog.price twoProductBenchmarkCatalog.reviewCount = (10 : ℕ) := by
    refine stageTwoThreshold_eq_of_const (fun _ _ ↦ rfl) ?_
    norm_num [Fin.sum_univ_two, twoProductBenchmarkCatalog]
  rw [h1, h2]
  exact ⟨⟨Finset.mem_univ k, le_rfl⟩, ⟨Finset.mem_univ k, le_rfl⟩⟩

theorem lemma1_ascending_price_counterexample :
    (∀ k : Fin 2,
      twoProductBenchmarkCatalog.MeetsTwoStageThresholds Finset.univ Finset.univ k ∧
        0 < twoProductBenchmarkCatalog.purchaseProb k ∧
        twoProductBenchmarkCatalog.purchaseProb k < 1 ∧
        0 < twoProductBenchmarkCatalog.commissionShare k ∧
        twoProductBenchmarkCatalog.commissionShare k ≤ 1) ∧
    twoProductBenchmarkCatalog.avgRating (ascendingBenchmarkRanking 0) <
      twoProductBenchmarkCatalog.avgRating (ascendingBenchmarkRanking 1) ∧
    twoProductBenchmarkCatalog.price (ascendingBenchmarkRanking 0) <
      twoProductBenchmarkCatalog.price (ascendingBenchmarkRanking 1) ∧
    twoProductBenchmarkCatalog.expectedRevenueFixed ascendingBenchmarkRanking 2 2 <
      twoProductBenchmarkCatalog.expectedRevenueFixed descendingBenchmarkRanking 2 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨twoProductBenchmarkCatalog_meetsTwoStageThresholds k, ?_⟩
    norm_num [twoProductBenchmarkCatalog]
  · norm_num [twoProductBenchmarkCatalog, ascendingBenchmarkRanking]
  · norm_num [twoProductBenchmarkCatalog, ascendingBenchmarkRanking]
  · rw [ProductCatalog.expectedRevenueFixed_def, ProductCatalog.expectedRevenueFixed_def,
      cascadeRevenueFixed_two _ _ _ (rfl : min 2 2 = 2),
      cascadeRevenueFixed_two _ _ _ (rfl : min 2 2 = 2)]
    norm_num [twoProductBenchmarkCatalog, descendingBenchmarkRanking, ascendingBenchmarkRanking,
      swapSlots_def]

/-- Two-product catalog whose conditional purchase probabilities are realized explicitly by the
paper's `productLogitDemand` function $\lambda(\chi) = \exp(\chi)/(1+\exp(\chi))$, demonstrating
that descending price strictly outperforms ascending price under logit demand as well. -/
noncomputable def twoProductLogitCatalog (μPost : Fin 2 → ℝ) (cost₀ : ℝ) : ProductCatalog 2 where
  reviewCount := fun _ ↦ 10
  avgRating := fun k ↦ if k = 0 then 4 else 5
  price := fun k ↦ if k = 0 then 100 else 200
  purchaseProb := fun k ↦ productLogitDemand (μPost k) (if k = 0 then 100 else 200) cost₀
  commissionShare := fun _ ↦ 1 / 2

theorem lemma1_ascending_price_logit_counterexample (μPost : Fin 2 → ℝ) (cost₀ : ℝ) :
    let C := twoProductLogitCatalog μPost cost₀
    (∀ k : Fin 2,
      C.MeetsTwoStageThresholds Finset.univ Finset.univ k ∧
        0 < C.purchaseProb k ∧ C.purchaseProb k < 1) ∧
    C.price (ascendingBenchmarkRanking 0) < C.price (ascendingBenchmarkRanking 1) ∧
    C.expectedRevenueFixed ascendingBenchmarkRanking 2 2 <
      C.expectedRevenueFixed descendingBenchmarkRanking 2 2 := by
  intro C
  have hthresh : ∀ k : Fin 2, C.MeetsTwoStageThresholds Finset.univ Finset.univ k := by
    intro k
    rw [ProductCatalog.meetsTwoStageThresholds_iff,
      ProductCatalog.stageOneThreshold_def, ProductCatalog.stageTwoThreshold_def]
    have h1 : stageOneThreshold (Finset.univ : Finset (Fin 2)) C.avgRating C.reviewCount =
        (10 : ℕ) := by
      refine stageOneThreshold_eq_of_const (fun _ _ ↦ rfl) ?_
      norm_num [Fin.sum_univ_two, C, twoProductLogitCatalog]
    have h2 : stageTwoThreshold (Finset.univ : Finset (Fin 2)) C.price C.reviewCount =
        (10 : ℕ) := by
      refine stageTwoThreshold_eq_of_const (fun _ _ ↦ rfl) ?_
      norm_num [Fin.sum_univ_two, C, twoProductLogitCatalog]
    rw [h1, h2]
    exact ⟨⟨Finset.mem_univ k, le_rfl⟩, ⟨Finset.mem_univ k, le_rfl⟩⟩
  have hprob : ∀ k : Fin 2, 0 < C.purchaseProb k ∧ C.purchaseProb k < 1 := by
    intro k
    exact ⟨productLogitDemand_pos _ _ _, productLogitDemand_lt_one _ _ _⟩
  refine ⟨fun k ↦ ⟨hthresh k, hprob k⟩, ?_, ?_⟩
  · norm_num [C, twoProductLogitCatalog, ascendingBenchmarkRanking]
  · simp only [ProductCatalog.expectedRevenueFixed_def, descendingBenchmarkRanking]
    have hcomp :
        (fun i ↦ C.purchaseProb (swapSlots 0 ascendingBenchmarkRanking i)) =
          swapSlots 0 (fun i ↦ C.purchaseProb (ascendingBenchmarkRanking i)) ∧
        (fun i ↦ C.price (swapSlots 0 ascendingBenchmarkRanking i)) =
          swapSlots 0 (fun i ↦ C.price (ascendingBenchmarkRanking i)) ∧
        (fun i ↦ C.commissionShare (swapSlots 0 ascendingBenchmarkRanking i)) =
          swapSlots 0 (fun i ↦ C.commissionShare (ascendingBenchmarkRanking i)) :=
      ⟨(swapSlots_comp 0 C.purchaseProb ascendingBenchmarkRanking).symm,
       (swapSlots_comp 0 C.price ascendingBenchmarkRanking).symm,
       (swapSlots_comp 0 C.commissionShare ascendingBenchmarkRanking).symm⟩
    rw [hcomp.1, hcomp.2.1, hcomp.2.2,
      cascadeRevenueFixed_lt_swapSlots_iff (by decide : 0 + 1 < min 2 2)
        (fun _ hs ↦ False.elim (Nat.not_lt_zero _ hs))
        (hprob _).1 (hprob _).1]
    norm_num [C, twoProductLogitCatalog, ascendingBenchmarkRanking]

/-- Own-brand asymmetry counterexample (`manuscript.tex:160, 307`): when product `1` is owned by
the platform ($\omega_1 = 1$, $p_1 = 150$) and product `0` is third-party ($\omega_0 = 1/2$,
$p_0 = 200$), promoting the lower-priced own brand to slot `0` strictly increases platform revenue
because $p_0 \omega_0 = 100 < 150 = p_1 \omega_1$. -/
theorem lemma1_ownBrand_ascending_price_counterexample :
    let C : ProductCatalog 2 :=
      { reviewCount := fun _ ↦ 10
        avgRating := fun _ ↦ 4
        price := fun k ↦ if k = 0 then 200 else 150
        purchaseProb := fun _ ↦ 1 / 2
        commissionShare := fun k ↦ if k = 0 then 1 / 2 else 1 }
    C.price 1 < C.price 0 ∧
    C.unitPlatformRevenue 0 < C.price 1 ∧
    C.expectedRevenueFixed ascendingBenchmarkRanking 2 2 <
      C.expectedRevenueFixed (swapSlots 0 ascendingBenchmarkRanking) 2 2 := by
  intro C
  refine ⟨by norm_num [C], by norm_num [C], ?_⟩
  exact C.ownBrand_swap_strictly_increases_revenue ascendingBenchmarkRanking
    (by decide : 0 + 1 < min 2 2)
    (fun _ hs ↦ False.elim (Nat.not_lt_zero _ hs))
    (by norm_num [C, ascendingBenchmarkRanking])
    (by norm_num [C, ascendingBenchmarkRanking])
    (by norm_num [C, ascendingBenchmarkRanking])
    (by norm_num [C, ascendingBenchmarkRanking])

end Papers.arxiv_2307_09479
