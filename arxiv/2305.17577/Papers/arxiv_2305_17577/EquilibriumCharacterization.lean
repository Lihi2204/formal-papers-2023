module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Deride, A. Jofré, R. T. Rockafellar,
   "Reaching an equilibrium of prices and holdings of goods through direct buying and selling",
   arXiv:2305.17577, https://arxiv.org/abs/2305.17577v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17577.MarginalUtility

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv

/-!
# Section 3: Bilateral Trading and Equilibrium Characterization (Theorem 1)

Formalizes Section 3 (`Eqs. (3.1)–(3.12)`) and Theorem 1 of J. Deride, A. Jofré, and
R. T. Rockafellar, *"Reaching an equilibrium of prices and holdings of goods through direct buying
and selling"* (`arXiv:2305.17577v1`), together with the First Welfare Theorem used in Section 4.

## Main results

- `executeTrade_ne_agents`, `executeTrade_mem_essentialOrthant`, `executeTrade_totalSupply`,
  `executeTrade_strict_pareto_step`, `executeTrade_threshold_activated`: structural properties
  of an executed bilateral trade `(3.2)–(3.3)` and conservation of total supply `(3.12)`.
- `isUnblockedState_iff_threshold_ge`: equivalence between absence of bilateral trade
  opportunities at any positive premiums and the threshold inequality `(3.4)`.
- `equilibriumPrices`, `isUnblockedState_iff_equal_max_threshold`: construction of equilibrium
  prices `(3.5)` and equivalence with the active/inactive threshold conditions `(3.7)` and `(3.11)`.
- `budget_optimality_iff_threshold_conditions`: convex-analytic optimality equivalence between
  `(3.6)` and `(3.9)–(3.11)`.
- `theorem1_unblocked_is_equilibrium`, `theorem1_equilibrium_is_unblocked`,
  `theorem1_equilibrium_prices_eq`: **Theorem 1** (seller–buyer characterization of an equilibrium
  of prices and holdings and equilibrium price formula `(3.5)`).
- `equilibrium_is_paretoOptimal`: Pareto optimality of any price-holdings equilibrium.
-/

public section

open scoped BigOperators Topology
open Filter Set

namespace Papers.arxiv_2305_17577

/-! ### 1. Properties of Bilateral Trades and Supply Conservation (`(3.1)–(3.3)`, `(3.12)`) -/

/-- If a bilateral trade is available between seller `i₁` and buyer `i₂` under strictly positive
premiums, then `i₁ ≠ i₂`. -/
theorem executeTrade_ne_agents {m n : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    {δ : Fin m → Fin (n + 1) → ℝ}
    {i₁ i₂ : Fin m} {j : Fin (n + 1)} {π : ℝ}
    (havail : IsTradeAvailable u x δ i₁ i₂ j π)
    (hδ1 : 0 < δ i₁ j) (hδ2 : 0 < δ i₂ j) :
    i₁ ≠ i₂ := by
  intro heq
  subst heq
  rw [isTradeAvailable_iff] at havail
  obtain ⟨_, _, hspread, _⟩ := havail
  simp only [askPrice_def, bidPrice_def] at hspread
  linarith

/-- Any price `π` in an available bilateral trade `(3.2)` lies strictly between the seller's
threshold `p_{i₁ j}(x_{i₁})` and the buyer's threshold `p_{i₂ j}(x_{i₂})`, hence `0 < π`. -/
theorem trade_price_bounds {m n : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Fin m → Set (Fin (n + 1))}
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    {δ : Fin m → Fin (n + 1) → ℝ}
    {i₁ i₂ : Fin m} {j : Fin (n + 1)} {π : ℝ}
    (hu1 : IsAdmissibleUtility (u i₁) (J i₁))
    (hx1 : x i₁ ∈ essentialOrthant (J i₁))
    (havail : IsTradeAvailable u x δ i₁ i₂ j π)
    (hδ1 : 0 < δ i₁ j) (hδ2 : 0 < δ i₂ j) :
    priceThreshold (u i₁) (x i₁) j < π ∧ π < priceThreshold (u i₂) (x i₂) j ∧ 0 < π := by
  rw [isTradeAvailable_iff] at havail
  obtain ⟨_, _, _, hπ_mem⟩ := havail
  simp only [Set.mem_Icc, askPrice_def, bidPrice_def] at hπ_mem
  have hlt1 : priceThreshold (u i₁) (x i₁) j < π := by linarith [hπ_mem.1]
  have hlt2 : π < priceThreshold (u i₂) (x i₂) j := by linarith [hπ_mem.2]
  have hp1_pos : 0 < priceThreshold (u i₁) (x i₁) j := priceThreshold_pos hu1 hx1 j
  exact ⟨hlt1, hlt2, hp1_pos.trans hlt1⟩

/-- Executed trade quantity `(3.3)` is strictly positive whenever a trade is available under
strictly positive premiums. -/
theorem tradeQuantity_pos {m n : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Fin m → Set (Fin (n + 1))}
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    {δ : Fin m → Fin (n + 1) → ℝ}
    {i₁ i₂ : Fin m} {j : Fin (n + 1)} {π : ℝ}
    (hu1 : IsAdmissibleUtility (u i₁) (J i₁))
    (hu2 : IsAdmissibleUtility (u i₂) (J i₂))
    (hx1 : x i₁ ∈ essentialOrthant (J i₁))
    (hx2 : x i₂ ∈ essentialOrthant (J i₂))
    (havail : IsTradeAvailable u x δ i₁ i₂ j π)
    (hδ1 : 0 < δ i₁ j) (hδ2 : 0 < δ i₂ j) :
    0 < tradeQuantity u J x i₁ i₂ j π := by
  obtain ⟨hlt1, hlt2, hπ_pos⟩ := trade_price_bounds hu1 hx1 havail hδ1 hδ2
  rw [isTradeAvailable_iff] at havail
  obtain ⟨hj, hxj_pos, _, _⟩ := havail
  rw [tradeQuantity_def]
  exact lt_min ((seller_attractive_iff hu1 hx1 hj π).2 ⟨hxj_pos, hlt1⟩)
    ((buyer_attractive_iff hu2 hx2 hj hπ_pos).2 hlt2)

/-- Executing an available bilateral trade preserves membership in every agent's admissible
holdings set `essentialOrthant (J i)`. -/
theorem executeTrade_mem_essentialOrthant {m n : ℕ} [DecidableEq (Fin m)]
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Fin m → Set (Fin (n + 1))}
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    {δ : Fin m → Fin (n + 1) → ℝ}
    {i₁ i₂ : Fin m} {j : Fin (n + 1)} {π : ℝ}
    (hu : ∀ i, IsAdmissibleUtility (u i) (J i))
    (hx : ∀ i, x i ∈ essentialOrthant (J i))
    (havail : IsTradeAvailable u x δ i₁ i₂ j π)
    (hδ1 : 0 < δ i₁ j) (hδ2 : 0 < δ i₂ j) (i : Fin m) :
    executeTrade u J x i₁ i₂ j π i ∈ essentialOrthant (J i) := by
  obtain ⟨_, _, hπ_pos⟩ := trade_price_bounds (hu i₁) (hx i₁) havail hδ1 hδ2
  have hne : i₁ ≠ i₂ := executeTrade_ne_agents havail hδ1 hδ2
  have hξ_pos : 0 < tradeQuantity u J x i₁ i₂ j π :=
    tradeQuantity_pos (hu i₁) (hu i₂) (hx i₁) (hx i₂) havail hδ1 hδ2
  rw [isTradeAvailable_iff] at havail
  obtain ⟨hj, _, _, _⟩ := havail
  by_cases hi1 : i = i₁
  · subst hi1
    rw [executeTrade_apply_seller]
    have hs := sellerOptimalQty_spec (hu i) (hx i) hj π
    rw [isSellerOptimalQty_iff] at hs
    have hle : tradeQuantity u J x i i₂ j π ≤ sellerOptimalQty (u i) (J i) (x i) j π := by
      rw [tradeQuantity_def]
      exact min_le_left _ _
    have hξ_pos_sell : 0 < sellerOptimalQty (u i) (J i) (x i) j π := hξ_pos.trans_le hle
    let α := tradeQuantity u J x i i₂ j π / sellerOptimalQty (u i) (J i) (x i) j π
    have hα0 : 0 ≤ α := div_nonneg hξ_pos.le hξ_pos_sell.le
    have hα1 : α ≤ 1 := (div_le_one hξ_pos_sell).2 hle
    have hcomb : x i + tradeQuantity u J x i i₂ j π • tradeStep j π =
        (1 - α) • x i + α • (x i + sellerOptimalQty (u i) (J i) (x i) j π • tradeStep j π) := by
      have hα_mul : α * sellerOptimalQty (u i) (J i) (x i) j π =
          tradeQuantity u J x i i₂ j π := div_mul_cancel₀ _ hξ_pos_sell.ne'
      calc x i + tradeQuantity u J x i i₂ j π • tradeStep j π
          = x i + (α * sellerOptimalQty (u i) (J i) (x i) j π) • tradeStep j π := by rw [hα_mul]
        _ = (1 - α) • x i +
              α • (x i + sellerOptimalQty (u i) (J i) (x i) j π • tradeStep j π) := by module
    rw [hcomb]
    exact (convex_essentialOrthant (J i)) (hx i) hs.2.1 (sub_nonneg.2 hα1) hα0 (sub_add_cancel 1 α)
  · by_cases hi2 : i = i₂
    · subst hi2
      rw [executeTrade_apply_buyer _ _ _ hne]
      have hb := buyerOptimalQty_spec (hu i) (hx i) hj hπ_pos
      rw [isBuyerOptimalQty_iff] at hb
      have hle : tradeQuantity u J x i₁ i j π ≤ buyerOptimalQty (u i) (J i) (x i) j π := by
        rw [tradeQuantity_def]
        exact min_le_right _ _
      have hξ_pos_buy : 0 < buyerOptimalQty (u i) (J i) (x i) j π := hξ_pos.trans_le hle
      let α := tradeQuantity u J x i₁ i j π / buyerOptimalQty (u i) (J i) (x i) j π
      have hα0 : 0 ≤ α := div_nonneg hξ_pos.le hξ_pos_buy.le
      have hα1 : α ≤ 1 := (div_le_one hξ_pos_buy).2 hle
      have hcomb : x i - tradeQuantity u J x i₁ i j π • tradeStep j π =
          (1 - α) • x i + α • (x i - buyerOptimalQty (u i) (J i) (x i) j π • tradeStep j π) := by
        have hα_mul : α * buyerOptimalQty (u i) (J i) (x i) j π =
            tradeQuantity u J x i₁ i j π := div_mul_cancel₀ _ hξ_pos_buy.ne'
        calc x i - tradeQuantity u J x i₁ i j π • tradeStep j π
            = x i - (α * buyerOptimalQty (u i) (J i) (x i) j π) • tradeStep j π := by rw [hα_mul]
          _ = (1 - α) • x i +
                α • (x i - buyerOptimalQty (u i) (J i) (x i) j π • tradeStep j π) := by module
      rw [hcomb]
      exact (convex_essentialOrthant (J i)) (hx i) hb.2.1 (sub_nonneg.2 hα1) hα0
        (sub_add_cancel 1 α)
    · rw [executeTrade_apply_other _ _ _ hi1 hi2]
      exact hx i

/-- Conservation of total supply in Eq. `(3.12)`: executing a bilateral trade between distinct
agents `i₁ ≠ i₂` preserves `totalSupply x k` for every good `k = 0, 1, ..., n`. -/
theorem executeTrade_totalSupply {m n : ℕ} [DecidableEq (Fin m)]
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Fin m → Set (Fin (n + 1)))
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (j k : Fin (n + 1)) (π : ℝ) :
    totalSupply (executeTrade u J x i₁ i₂ j π) k = totalSupply x k := by
  simp only [totalSupply_def, executeTrade_def]
  set ξ := tradeQuantity u J x i₁ i₂ j π
  have hterm : ∀ i : Fin m,
      (if i = i₁ then x i₁ + ξ • tradeStep j π
       else if i = i₂ then x i₂ - ξ • tradeStep j π
       else x i).ofLp k =
      (x i).ofLp k +
        (if i = i₁ then ξ * (tradeStep j π).ofLp k else 0) +
        (if i = i₂ then -(ξ * (tradeStep j π).ofLp k) else 0) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1
      simp [hne]
    · by_cases hi2 : i = i₂
      · subst hi2
        simp [hi1, sub_eq_add_neg]
      · simp [hi1, hi2]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Strict Pareto improvement of an executed bilateral trade (Section 4): both trading partners
`i₁` and `i₂` achieve strictly higher utility while all other agents' holdings are unchanged. -/
theorem executeTrade_strict_pareto_step {m n : ℕ} [DecidableEq (Fin m)]
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Fin m → Set (Fin (n + 1))}
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    {δ : Fin m → Fin (n + 1) → ℝ}
    {i₁ i₂ : Fin m} {j : Fin (n + 1)} {π : ℝ}
    (hu1 : IsAdmissibleUtility (u i₁) (J i₁))
    (hu2 : IsAdmissibleUtility (u i₂) (J i₂))
    (hx1 : x i₁ ∈ essentialOrthant (J i₁))
    (hx2 : x i₂ ∈ essentialOrthant (J i₂))
    (havail : IsTradeAvailable u x δ i₁ i₂ j π)
    (hδ1 : 0 < δ i₁ j) (hδ2 : 0 < δ i₂ j) :
    let x' := executeTrade u J x i₁ i₂ j π
    u i₁ (x i₁) < u i₁ (x' i₁) ∧ u i₂ (x i₂) < u i₂ (x' i₂) ∧
      ∀ i : Fin m, i ≠ i₁ → i ≠ i₂ → x' i = x i := by
  intro x'
  obtain ⟨_, _, hπ_pos⟩ := trade_price_bounds hu1 hx1 havail hδ1 hδ2
  have hne : i₁ ≠ i₂ := executeTrade_ne_agents havail hδ1 hδ2
  have hξ_pos : 0 < tradeQuantity u J x i₁ i₂ j π :=
    tradeQuantity_pos hu1 hu2 hx1 hx2 havail hδ1 hδ2
  rw [isTradeAvailable_iff] at havail
  obtain ⟨hj, _, _, _⟩ := havail
  refine ⟨?_, ?_, fun i hi1 hi2 ↦ executeTrade_apply_other u J x hi1 hi2 j π⟩
  · simp only [x', executeTrade_apply_seller]
    have hle : tradeQuantity u J x i₁ i₂ j π ≤ sellerOptimalQty (u i₁) (J i₁) (x i₁) j π := by
      rw [tradeQuantity_def]
      exact min_le_left _ _
    have hξ_pos_sell : 0 < sellerOptimalQty (u i₁) (J i₁) (x i₁) j π := hξ_pos.trans_le hle
    have hu1' := hu1
    rw [isAdmissibleUtility_iff] at hu1'
    have hs := sellerOptimalQty_spec hu1 hx1 hj π
    rw [isSellerOptimalQty_iff] at hs
    have h0_opt_false : ¬ IsSellerOptimalQty (u i₁) (J i₁) (x i₁) j π 0 := by
      intro h0
      have := sellerOptimalQty_eq_of_spec hu1 hx1 hj h0
      linarith
    have hgt_opt : u i₁ (x i₁) <
        u i₁ (x i₁ + sellerOptimalQty (u i₁) (J i₁) (x i₁) j π • tradeStep j π) := by
      by_contra hle_u
      push Not at hle_u
      apply h0_opt_false
      rw [isSellerOptimalQty_iff]
      refine ⟨le_rfl, by simpa using hx1, fun ξ' h0 hX ↦ ?_⟩
      have h1 := hs.2.2 ξ' h0 hX
      simp only [sellUtility_apply, zero_smul, add_zero] at h1 ⊢
      exact h1.trans hle_u
    let α := tradeQuantity u J x i₁ i₂ j π / sellerOptimalQty (u i₁) (J i₁) (x i₁) j π
    have hα_pos : 0 < α := div_pos hξ_pos hξ_pos_sell
    have hα_le : α ≤ 1 := (div_le_one hξ_pos_sell).2 hle
    have hcomb : x i₁ + tradeQuantity u J x i₁ i₂ j π • tradeStep j π =
        (1 - α) • x i₁ +
          α • (x i₁ + sellerOptimalQty (u i₁) (J i₁) (x i₁) j π • tradeStep j π) := by
      have hα_mul : α * sellerOptimalQty (u i₁) (J i₁) (x i₁) j π =
          tradeQuantity u J x i₁ i₂ j π := div_mul_cancel₀ _ hξ_pos_sell.ne'
      calc x i₁ + tradeQuantity u J x i₁ i₂ j π • tradeStep j π
          = x i₁ + (α * sellerOptimalQty (u i₁) (J i₁) (x i₁) j π) • tradeStep j π := by rw [hα_mul]
        _ = (1 - α) • x i₁ +
              α • (x i₁ + sellerOptimalQty (u i₁) (J i₁) (x i₁) j π • tradeStep j π) := by module
    have hconc := hu1'.2.1.2 hx1 hs.2.1 (sub_nonneg.2 hα_le) hα_pos.le (sub_add_cancel 1 α)
    rw [hcomb]
    simp only [smul_eq_mul] at hconc
    nlinarith
  · simp only [x', executeTrade_apply_buyer _ _ _ hne]
    have hle : tradeQuantity u J x i₁ i₂ j π ≤ buyerOptimalQty (u i₂) (J i₂) (x i₂) j π := by
      rw [tradeQuantity_def]
      exact min_le_right _ _
    have hξ_pos_buy : 0 < buyerOptimalQty (u i₂) (J i₂) (x i₂) j π := hξ_pos.trans_le hle
    have hu2' := hu2
    rw [isAdmissibleUtility_iff] at hu2'
    have hb := buyerOptimalQty_spec hu2 hx2 hj hπ_pos
    rw [isBuyerOptimalQty_iff] at hb
    have h0_opt_false : ¬ IsBuyerOptimalQty (u i₂) (J i₂) (x i₂) j π 0 := by
      intro h0
      have := buyerOptimalQty_eq_of_spec hu2 hx2 hj hπ_pos h0
      linarith
    have hgt_opt : u i₂ (x i₂) <
        u i₂ (x i₂ - buyerOptimalQty (u i₂) (J i₂) (x i₂) j π • tradeStep j π) := by
      by_contra hle_u
      push Not at hle_u
      apply h0_opt_false
      rw [isBuyerOptimalQty_iff]
      refine ⟨le_rfl, by simpa using hx2, fun ξ' h0 hX ↦ ?_⟩
      have h1 := hb.2.2 ξ' h0 hX
      simp only [buyUtility_apply, zero_smul, sub_zero] at h1 ⊢
      exact h1.trans hle_u
    let α := tradeQuantity u J x i₁ i₂ j π / buyerOptimalQty (u i₂) (J i₂) (x i₂) j π
    have hα_pos : 0 < α := div_pos hξ_pos hξ_pos_buy
    have hα_le : α ≤ 1 := (div_le_one hξ_pos_buy).2 hle
    have hcomb : x i₂ - tradeQuantity u J x i₁ i₂ j π • tradeStep j π =
        (1 - α) • x i₂ +
          α • (x i₂ - buyerOptimalQty (u i₂) (J i₂) (x i₂) j π • tradeStep j π) := by
      have hα_mul : α * buyerOptimalQty (u i₂) (J i₂) (x i₂) j π =
          tradeQuantity u J x i₁ i₂ j π := div_mul_cancel₀ _ hξ_pos_buy.ne'
      calc x i₂ - tradeQuantity u J x i₁ i₂ j π • tradeStep j π
          = x i₂ - (α * buyerOptimalQty (u i₂) (J i₂) (x i₂) j π) • tradeStep j π := by rw [hα_mul]
        _ = (1 - α) • x i₂ +
              α • (x i₂ - buyerOptimalQty (u i₂) (J i₂) (x i₂) j π • tradeStep j π) := by module
    have hconc := hu2'.2.1.2 hx2 hb.2.1 (sub_nonneg.2 hα_le) hα_pos.le (sub_add_cancel 1 α)
    rw [hcomb]
    simp only [smul_eq_mul] at hconc
    nlinarith

/-- Activation of at least one first-order optimality rule `(2.14)` or `(2.20)` under the trade
quantity rule `(3.3)`: either the seller hits optimal threshold `π` (or exhausts supply of good
`j`), or the buyer hits optimal threshold `π`. -/
theorem executeTrade_threshold_activated {m n : ℕ} [DecidableEq (Fin m)]
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Fin m → Set (Fin (n + 1))}
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    {δ : Fin m → Fin (n + 1) → ℝ}
    {i₁ i₂ : Fin m} {j : Fin (n + 1)} {π : ℝ}
    (hu1 : IsAdmissibleUtility (u i₁) (J i₁))
    (hu2 : IsAdmissibleUtility (u i₂) (J i₂))
    (hx1 : x i₁ ∈ essentialOrthant (J i₁))
    (hx2 : x i₂ ∈ essentialOrthant (J i₂))
    (havail : IsTradeAvailable u x δ i₁ i₂ j π)
    (hδ1 : 0 < δ i₁ j) (hδ2 : 0 < δ i₂ j) :
    let x' := executeTrade u J x i₁ i₂ j π
    ((0 < (x' i₁).ofLp j → priceThreshold (u i₁) (x' i₁) j = π) ∧
        ((x' i₁).ofLp j = 0 → priceThreshold (u i₁) (x' i₁) j ≤ π)) ∨
      priceThreshold (u i₂) (x' i₂) j = π := by
  intro x'
  obtain ⟨hlt1, hlt2, hπ_pos⟩ := trade_price_bounds hu1 hx1 havail hδ1 hδ2
  have hne : i₁ ≠ i₂ := executeTrade_ne_agents havail hδ1 hδ2
  rw [isTradeAvailable_iff] at havail
  obtain ⟨hj, _, _, _⟩ := havail
  rcases le_total (sellerOptimalQty (u i₁) (J i₁) (x i₁) j π)
      (buyerOptimalQty (u i₂) (J i₂) (x i₂) j π) with hle | hge
  · left
    have hq : tradeQuantity u J x i₁ i₂ j π = sellerOptimalQty (u i₁) (J i₁) (x i₁) j π := by
      rw [tradeQuantity_def]
      exact min_eq_left hle
    have hx'1 : x' i₁ = x i₁ + sellerOptimalQty (u i₁) (J i₁) (x i₁) j π • tradeStep j π := by
      simp only [x', executeTrade_apply_seller, hq]
    have hthr := sellerOptimalQty_threshold_spec hu1 hx1 hj hlt1
    dsimp only at hthr
    rw [← hx'1] at hthr
    exact ⟨hthr.1, hthr.2.1⟩
  · right
    have hq : tradeQuantity u J x i₁ i₂ j π = buyerOptimalQty (u i₂) (J i₂) (x i₂) j π := by
      rw [tradeQuantity_def]
      exact min_eq_right hge
    have hx'2 : x' i₂ = x i₂ - buyerOptimalQty (u i₂) (J i₂) (x i₂) j π • tradeStep j π := by
      simp only [x', executeTrade_apply_buyer _ _ _ hne, hq]
    rw [hx'2]
    exact buyerOptimalQty_threshold_eq hu2 hx2 hj hπ_pos hlt2

/-! ### 2. Unblocked States and Max-Threshold Prices (`(3.4)`, `(3.5)`, `(3.7)`, `(3.11)`) -/

/-- Equivalence between `IsUnblockedState u x` (no bilateral trade opportunity at any strictly
positive premiums) and the pairwise threshold condition `(3.4)`. -/
theorem isUnblockedState_iff_threshold_ge {m n : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))} :
    IsUnblockedState u x ↔
      ∀ j : Fin (n + 1), j ≠ 0 → ∀ i₁ i₂ : Fin m, 0 < (x i₁).ofLp j →
        priceThreshold (u i₂) (x i₂) j ≤ priceThreshold (u i₁) (x i₁) j := by
  rw [isUnblockedState_def]
  simp_rw [isNoTradeState_def]
  refine ⟨fun hunb j hj i₁ i₂ hxj_pos ↦ ?_, fun hge δ hδ i₁ i₂ j π havail ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    set gap := priceThreshold (u i₂) (x i₂) j - priceThreshold (u i₁) (x i₁) j
    have hgap : 0 < gap := sub_pos.2 hlt
    let δ : Fin m → Fin (n + 1) → ℝ := fun _ _ ↦ gap / 3
    have hδ : ∀ i k, 0 < δ i k := fun _ _ ↦ div_pos hgap (by norm_num)
    let π := (priceThreshold (u i₁) (x i₁) j + priceThreshold (u i₂) (x i₂) j) / 2
    have hspread : askPrice (u i₁) (x i₁) j (δ i₁ j) ≤ bidPrice (u i₂) (x i₂) j (δ i₂ j) := by
      simp only [askPrice_def, bidPrice_def, δ, gap]
      linarith
    have hπ_mem : π ∈ Set.Icc (askPrice (u i₁) (x i₁) j (δ i₁ j))
        (bidPrice (u i₂) (x i₂) j (δ i₂ j)) := by
      simp only [Set.mem_Icc, askPrice_def, bidPrice_def, δ, gap, π]
      constructor <;> linarith
    exact hunb δ hδ i₁ i₂ j π (isTradeAvailable_iff.2 ⟨hj, hxj_pos, hspread, hπ_mem⟩)
  · rw [isTradeAvailable_iff] at havail
    obtain ⟨hj, hxj_pos, hspread, _⟩ := havail
    simp only [askPrice_def, bidPrice_def] at hspread
    have hlt : priceThreshold (u i₁) (x i₁) j < priceThreshold (u i₂) (x i₂) j := by
      linarith [hδ i₁ j, hδ i₂ j]
    exact not_lt_of_ge (hge j hj i₁ i₂ hxj_pos) hlt

/-- Equilibrium price vector `p̄` defined in Eq. `(3.5)`: `p̄_0 = 1` and
`p̄_j = max_{i=1,...,m} p_{ij}(x̄_i)` for `j ≠ 0`. -/
@[nolint defsWithUnderscore]
noncomputable def equilibriumPrices {m n : ℕ} [Nonempty (Fin m)]
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1))) : Fin (n + 1) → ℝ :=
  fun j ↦ if j = 0 then 1 else Finset.sup' Finset.univ Finset.univ_nonempty
    (fun i ↦ priceThreshold (u i) (x i) j)

theorem equilibriumPrices_def {m n : ℕ} [Nonempty (Fin m)]
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    equilibriumPrices u x j = if j = 0 then 1 else Finset.sup' Finset.univ Finset.univ_nonempty
      (fun i ↦ priceThreshold (u i) (x i) j) := by
  rfl

@[simp]
theorem equilibriumPrices_zero {m n : ℕ} [Nonempty (Fin m)]
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1))) :
    equilibriumPrices u x 0 = 1 := by
  simp [equilibriumPrices_def]

theorem equilibriumPrices_pos {m n : ℕ} [Nonempty (Fin m)]
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Fin m → Set (Fin (n + 1))}
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    (hu : ∀ i, IsAdmissibleUtility (u i) (J i))
    (hx : ∀ i, x i ∈ essentialOrthant (J i))
    {j : Fin (n + 1)} (hj : j ≠ 0) :
    0 < equilibriumPrices u x j := by
  obtain ⟨i₀⟩ := ‹Nonempty (Fin m)›
  rw [equilibriumPrices_def, ite_eq_right_iff.2 fun h ↦ absurd h hj]
  exact (priceThreshold_pos (hu i₀) (hx i₀) j).trans_le
    (Finset.le_sup' (fun i ↦ priceThreshold (u i) (x i) j) (Finset.mem_univ i₀))

/-- Equivalence between `IsUnblockedState u x` and the active/inactive threshold conditions
`(3.7)` and `(3.11)` relative to `equilibriumPrices u x`. -/
theorem isUnblockedState_iff_equal_max_threshold {m n : ℕ} [Nonempty (Fin m)]
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))} :
    IsUnblockedState u x ↔
      ∀ i : Fin m, ∀ j : Fin (n + 1), j ≠ 0 →
        ((0 < (x i).ofLp j → priceThreshold (u i) (x i) j = equilibriumPrices u x j) ∧
          ((x i).ofLp j = 0 → priceThreshold (u i) (x i) j ≤ equilibriumPrices u x j)) := by
  rw [isUnblockedState_iff_threshold_ge]
  refine ⟨fun hge i j hj ↦ ?_, fun hcond j hj i₁ i₂ hxj_pos ↦ ?_⟩
  · have hle_sup : priceThreshold (u i) (x i) j ≤ equilibriumPrices u x j := by
      rw [equilibriumPrices_def, ite_eq_right_iff.2 fun h ↦ absurd h hj]
      exact Finset.le_sup' (fun k ↦ priceThreshold (u k) (x k) j) (Finset.mem_univ i)
    refine ⟨fun hxj_pos ↦ le_antisymm hle_sup ?_, fun _ ↦ hle_sup⟩
    rw [equilibriumPrices_def, ite_eq_right_iff.2 fun h ↦ absurd h hj]
    exact Finset.sup'_le Finset.univ_nonempty _ (fun i₂ _ ↦ hge j hj i i₂ hxj_pos)
  · have h1 := (hcond i₁ j hj).1 hxj_pos
    have h2 : priceThreshold (u i₂) (x i₂) j ≤ equilibriumPrices u x j := by
      rw [equilibriumPrices_def, ite_eq_right_iff.2 fun h ↦ absurd h hj]
      exact Finset.le_sup' (fun k ↦ priceThreshold (u k) (x k) j) (Finset.mem_univ i₂)
    linarith

/-! ### 3. Convex-Analytic Budget Optimality Equivalence (`(3.6)` ↔ `(3.9)–(3.11)`) -/

/-- Budget invariance along bilateral trade directions `[p_j, -1]` when `p 0 = 1` and `j ≠ 0`. -/
theorem budgetValue_add_tradeStep {n : ℕ} {p : Fin (n + 1) → ℝ} (hp0 : p 0 = 1)
    (x : EuclideanSpace ℝ (Fin (n + 1))) {j : Fin (n + 1)} (hj : j ≠ 0) (t : ℝ) :
    budgetValue p (x + t • tradeStep j (p j)) = budgetValue p x := by
  simp only [budgetValue_def]
  have hterm : ∀ k : Fin (n + 1),
      p k * (x + t • tradeStep j (p j)).ofLp k =
        p k * x.ofLp k +
          (if k = 0 then t * p j else 0) +
          (if k = j then -(t * p j) else 0) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      have h0j : (0 : Fin (n + 1)) ≠ j := hj.symm
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp0, one_mul,
        tradeStep_apply_zero hj, ↓reduceIte, ite_eq_right_iff.2 fun h ↦ absurd h h0j]
      ring
    · by_cases hkj : k = j
      · subst hkj
        simp [hk0]
        ring
      · simp [hk0, hkj]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Equivalence between budget-constrained utility maximization `(3.6)` and the marginal
threshold conditions `(3.11)` (equivalently `(3.9)–(3.10)`) for an admissible utility `u`. -/
theorem budget_optimality_iff_threshold_conditions {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} (hu : IsAdmissibleUtility u J)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ essentialOrthant J)
    {p : Fin (n + 1) → ℝ} (hp0 : p 0 = 1) (hp_pos : ∀ j : Fin (n + 1), j ≠ 0 → 0 < p j) :
    (∀ y ∈ essentialOrthant J, budgetValue p y = budgetValue p x → u y ≤ u x) ↔
      ∀ j : Fin (n + 1), j ≠ 0 →
        ((0 < x.ofLp j → priceThreshold u x j = p j) ∧
          (x.ofLp j = 0 → priceThreshold u x j ≤ p j)) := by
  have hu' := hu
  rw [isAdmissibleUtility_iff] at hu'
  obtain ⟨h0J, hconc, ⟨U, hU, hJU, hC2⟩, hpos, _, _⟩ := hu'
  have hx' := hx
  rw [mem_essentialOrthant_iff] at hx'
  refine ⟨fun hmax j hj ↦ ?_, fun hcond y hy hbud ↦ ?_⟩
  · have hpj_pos : 0 < p j := hp_pos j hj
    have hx0_pos : 0 < x.ofLp 0 := hx'.2 0 h0J
    refine ⟨fun hxj_pos ↦ ?_, fun hxj_zero ↦ ?_⟩
    · let r := min (x.ofLp 0 / (2 * p j)) (x.ofLp j / 2)
      have hr_pos : 0 < r := lt_min (div_pos hx0_pos (by linarith)) (half_pos hxj_pos)
      have hloc : IsLocalMax (sellUtility u x j (p j)) 0 := by
        rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff]
        refine ⟨r, hr_pos, fun t ht ↦ ?_⟩
        rw [Real.dist_eq, sub_zero] at ht
        have ht_mem : x + t • tradeStep j (p j) ∈ essentialOrthant J := by
          rw [mem_essentialOrthant_iff]
          refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
          · by_cases hk0 : k = 0
            · subst hk0
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_zero hj]
              have h1 : |t| < x.ofLp 0 / (2 * p j) := ht.trans_le (min_le_left _ _)
              have h2 : -(x.ofLp 0 / (2 * p j)) * p j < t * p j :=
                mul_lt_mul_of_pos_right (abs_lt.1 h1).1 hpj_pos
              have h3 : (x.ofLp 0 / (2 * p j)) * p j = x.ofLp 0 / 2 := by field_simp [hpj_pos.ne']
              linarith
            · by_cases hkj : k = j
              · subst hkj
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_self hj]
                have h1 : |t| < x.ofLp k / 2 := ht.trans_le (min_le_right _ _)
                linarith [(abs_lt.1 h1).2]
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                  tradeStep_apply_of_ne hk0 hkj, mul_zero, add_zero]
                exact hx'.1 k
          · by_cases hk0 : k = 0
            · subst hk0
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_zero hj]
              have h1 : |t| < x.ofLp 0 / (2 * p j) := ht.trans_le (min_le_left _ _)
              have h2 : -(x.ofLp 0 / (2 * p j)) * p j < t * p j :=
                mul_lt_mul_of_pos_right (abs_lt.1 h1).1 hpj_pos
              have h3 : (x.ofLp 0 / (2 * p j)) * p j = x.ofLp 0 / 2 := by field_simp [hpj_pos.ne']
              linarith
            · by_cases hkj : k = j
              · subst hkj
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_self hj]
                have h1 : |t| < x.ofLp k / 2 := ht.trans_le (min_le_right _ _)
                linarith [(abs_lt.1 h1).2]
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                  tradeStep_apply_of_ne hk0 hkj, mul_zero, add_zero]
                exact hx'.2 k hk
        simpa [sellUtility_apply] using
          hmax (x + t • tradeStep j (p j)) ht_mem (budgetValue_add_tradeStep hp0 x hj t)
      have hd := sellUtility_hasDerivAt_zero hU hC2 (hJU hx) hj (hpos x hx 0).ne' (p j)
      have hd0 : partialDeriv u x 0 * (p j - priceThreshold u x j) = 0 :=
        hd.deriv ▸ hloc.deriv_eq_zero
      have hsub0 : p j - priceThreshold u x j = 0 :=
        (mul_eq_zero.1 hd0).resolve_left (hpos x hx 0).ne'
      linarith
    · by_contra hgt
      push Not at hgt
      have hbuy_pos : 0 < buyerOptimalQty u J x j (p j) :=
        (buyer_attractive_iff hu hx hj hpj_pos).2 hgt
      have hb := buyerOptimalQty_spec hu hx hj hpj_pos
      rw [isBuyerOptimalQty_iff] at hb
      have h0_opt_false : ¬ IsBuyerOptimalQty u J x j (p j) 0 := by
        intro h0
        have := buyerOptimalQty_eq_of_spec hu hx hj hpj_pos h0
        linarith
      have hgt_u : u x < buyUtility u x j (p j) (buyerOptimalQty u J x j (p j)) := by
        by_contra hle_u
        push Not at hle_u
        apply h0_opt_false
        rw [isBuyerOptimalQty_iff]
        refine ⟨le_rfl, by simpa using hx, fun ξ' h0 hX ↦ ?_⟩
        simpa using (hb.2.2 ξ' h0 hX).trans hle_u
      have hbud_neg : budgetValue p (x - buyerOptimalQty u J x j (p j) • tradeStep j (p j)) =
          budgetValue p x := by
        have hstep : x - buyerOptimalQty u J x j (p j) • tradeStep j (p j) =
            x + (-buyerOptimalQty u J x j (p j)) • tradeStep j (p j) := by module
        rw [hstep]
        exact budgetValue_add_tradeStep hp0 x hj (-buyerOptimalQty u J x j (p j))
      have hle_max := hmax _ hb.2.1 hbud_neg
      simp only [buyUtility_apply] at hgt_u
      linarith
  · have hy' := hy
    rw [mem_essentialOrthant_iff] at hy'
    have hdir_deriv : HasDerivAt (fun t : ℝ ↦ u (x + t • (y - x))) (fderiv ℝ u x (y - x)) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).const_add x
      have hf : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • (y - x)) := by
        simpa only [zero_smul, add_zero] using
          ((hC2.contDiffAt (hU.mem_nhds (hJU hx))).differentiableAt (by norm_num)).hasFDerivAt
      exact hf.comp_hasDerivAt (0 : ℝ) hline
    have hslope_lim : Tendsto (fun t : ℝ ↦ (u (x + t • (y - x)) - u x) / t)
        (𝓝[≠] 0) (𝓝 (fderiv ℝ u x (y - x))) :=
      hdir_deriv.tendsto_slope.congr fun t ↦ by
        simp only [slope_def_field, zero_smul, add_zero, sub_zero]
    have hsecant : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        u y - u x ≤ (u (x + t • (y - x)) - u x) / t := by
      intro t ht
      have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
      have hc := hconc.2 hx hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      rw [← hcomb] at hc
      simp only [smul_eq_mul] at hc
      rw [le_div_iff₀ ht.1]
      nlinarith
    have h_uy_le : u y - u x ≤ fderiv ℝ u x (y - x) := by
      refine ge_of_tendsto (hslope_lim.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))) ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact hsecant t ht
    have hgrad_le : fderiv ℝ u x (y - x) ≤ 0 := by
      rw [fderiv_eq_sum_partialDeriv]
      set lam := partialDeriv u x 0
      have hlam_pos : 0 < lam := hpos x hx 0
      have hterm_le : ∀ k : Fin (n + 1),
          (y - x).ofLp k * partialDeriv u x k ≤ lam * p k * (y.ofLp k - x.ofLp k) := by
        intro k
        simp only [PiLp.sub_apply]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [lam, hp0, mul_one]
          ring_nf
          exact le_rfl
        · rcases eq_or_lt_of_le (hx'.1 k) with hxk0 | hxk_pos
          · have hthr_le : priceThreshold u x k ≤ p k := (hcond k hk0).2 hxk0.symm
            rw [priceThreshold_def, div_le_iff₀ hlam_pos] at hthr_le
            have hdiff_nn : 0 ≤ y.ofLp k - x.ofLp k := by linarith [hy'.1 k]
            have hmul := mul_le_mul_of_nonneg_right hthr_le hdiff_nn
            linarith
          · have hthr_eq : priceThreshold u x k = p k := (hcond k hk0).1 hxk_pos
            rw [priceThreshold_def, div_eq_iff hlam_pos.ne'] at hthr_eq
            rw [hthr_eq]
            ring_nf
            exact le_rfl
      have hsum_le : ∑ k : Fin (n + 1), (y - x).ofLp k * partialDeriv u x k ≤
          ∑ k : Fin (n + 1), lam * p k * (y.ofLp k - x.ofLp k) :=
        Finset.sum_le_sum fun k _ ↦ hterm_le k
      have hbud_zero : ∑ k : Fin (n + 1), lam * p k * (y.ofLp k - x.ofLp k) = 0 := by
        have hfac : ∑ k : Fin (n + 1), lam * p k * (y.ofLp k - x.ofLp k) =
            lam * (budgetValue p y - budgetValue p x) := by
          simp only [budgetValue_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [hfac, hbud, sub_self, mul_zero]
      linarith
    linarith

/-! ### 4. Theorem 1 and the First Welfare Theorem -/

/-- **Theorem 1 (forward direction)**: if holdings `x̄` admit no bilateral trade opportunity in
any good at any positive premiums (`IsUnblockedState u x̄`), then `(x̄, equilibriumPrices u x̄)`
is an equilibrium of prices and holdings `(3.6)`. -/
theorem theorem1_unblocked_is_equilibrium {m n : ℕ} [Nonempty (Fin m)]
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Fin m → Set (Fin (n + 1))}
    (hu : ∀ i, IsAdmissibleUtility (u i) (J i))
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ essentialOrthant (J i))
    (hunb : IsUnblockedState u x) :
    IsPriceHoldingsEquilibrium u J x (equilibriumPrices u x) := by
  have hcond := isUnblockedState_iff_equal_max_threshold.1 hunb
  rw [isPriceHoldingsEquilibrium_def]
  refine ⟨equilibriumPrices_zero u x, fun j hj ↦ equilibriumPrices_pos hu hx hj, hx, fun i ↦ ?_⟩
  exact (budget_optimality_iff_threshold_conditions (hu i) (hx i)
    (equilibriumPrices_zero u x) (fun j hj ↦ equilibriumPrices_pos hu hx hj)).2 (hcond i)

/-- **Theorem 1 (converse direction)**: every equilibrium of prices and holdings `(x̄, p̄)`
satisfies `IsUnblockedState u x̄` (no bilateral trade is available at any positive premiums). -/
theorem theorem1_equilibrium_is_unblocked {m n : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Fin m → Set (Fin (n + 1))}
    (hu : ∀ i, IsAdmissibleUtility (u i) (J i))
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    {p : Fin (n + 1) → ℝ}
    (heq : IsPriceHoldingsEquilibrium u J x p) :
    IsUnblockedState u x := by
  rw [isPriceHoldingsEquilibrium_def] at heq
  obtain ⟨hp0, hp_pos, hx, hmax⟩ := heq
  rw [isUnblockedState_iff_threshold_ge]
  intro j hj i₁ i₂ hxj_pos
  have hc1 := ((budget_optimality_iff_threshold_conditions (hu i₁) (hx i₁) hp0 hp_pos).1
    (hmax i₁) j hj).1 hxj_pos
  have hx2' := hx i₂
  rw [mem_essentialOrthant_iff] at hx2'
  have hc2 : priceThreshold (u i₂) (x i₂) j ≤ p j := by
    rcases eq_or_lt_of_le (hx2'.1 j) with h0 | hpos2
    · exact ((budget_optimality_iff_threshold_conditions (hu i₂) (hx i₂) hp0 hp_pos).1
        (hmax i₂) j hj).2 h0.symm
    · exact (((budget_optimality_iff_threshold_conditions (hu i₂) (hx i₂) hp0 hp_pos).1
        (hmax i₂) j hj).1 hpos2).le
  linarith

/-- **First Welfare Theorem** (used in Theorem 3): every price-holdings equilibrium `(x̄, p̄)`
is Pareto optimal over all admissible reallocations with the same total supply. -/
theorem equilibrium_is_paretoOptimal {m n : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Fin m → Set (Fin (n + 1))}
    (hu : ∀ i, IsAdmissibleUtility (u i) (J i))
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    {p : Fin (n + 1) → ℝ}
    (heq : IsPriceHoldingsEquilibrium u J x p) :
    IsParetoOptimal u J x := by
  rw [isPriceHoldingsEquilibrium_def] at heq
  rw [isParetoOptimal_def]
  obtain ⟨hp0, hp_pos, hx, hmax⟩ := heq
  refine ⟨hx, ?_⟩
  rintro ⟨y, hy, hsup, hweak, ⟨i₀, hstrict⟩⟩
  have hbud_ge : ∀ i : Fin m, budgetValue p (x i) ≤ budgetValue p (y i) := by
    intro i
    by_contra hlt
    push Not at hlt
    let Δ := budgetValue p (x i) - budgetValue p (y i)
    have hΔ_pos : 0 < Δ := sub_pos.2 hlt
    let y' := y i + Δ • EuclideanSpace.single (0 : Fin (n + 1)) 1
    have hy' : y' ∈ essentialOrthant (J i) := by
      have hyi := hy i
      rw [mem_essentialOrthant_iff] at hyi ⊢
      refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
      · by_cases hk0 : k = 0
        · subst hk0
          have hy'0 : y'.ofLp 0 = (y i).ofLp 0 + Δ := by
            simp [y']
          linarith [hyi.1 0]
        · have hy'k : y'.ofLp k = (y i).ofLp k := by
            simp [y', hk0]
          linarith [hyi.1 k]
      · by_cases hk0 : k = 0
        · subst hk0
          have hy'0 : y'.ofLp 0 = (y i).ofLp 0 + Δ := by
            simp [y']
          linarith [hyi.2 0 hk]
        · have hy'k : y'.ofLp k = (y i).ofLp k := by
            simp [y', hk0]
          linarith [hyi.2 k hk]
    have hbud_y' : budgetValue p y' = budgetValue p (x i) := by
      simp only [budgetValue_def]
      have hterm : ∀ k : Fin (n + 1),
          p k * y'.ofLp k = p k * (y i).ofLp k + (if k = 0 then Δ else 0) := by
        intro k
        by_cases hk0 : k = 0
        · subst hk0
          have hy'0 : y'.ofLp 0 = (y i).ofLp 0 + Δ := by
            simp [y']
          rw [hy'0, hp0]
          simp [mul_add]
        · have hy'k : y'.ofLp k = (y i).ofLp k := by
            simp [y', hk0]
          rw [hy'k]
          simp [hk0]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp [Δ, budgetValue_def]
    have hy'_ne : y' ≠ y i := by
      intro heq_y
      have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z.ofLp 0) heq_y
      have hy'0 : y'.ofLp 0 = (y i).ofLp 0 + Δ := by
        simp [y']
      linarith
    have hu_lt : u i (y i) < u i y' :=
      strictMono_of_isAdmissibleUtility (hu i) (hy i) hy'
        (fun k ↦ by
          by_cases hk0 : k = 0
          · subst hk0
            have hy'0 : y'.ofLp 0 = (y i).ofLp 0 + Δ := by
              simp [y']
            linarith
          · have hy'k : y'.ofLp k = (y i).ofLp k := by
              simp [y', hk0]
            linarith)
        hy'_ne
    have := hmax i y' hy' hbud_y'
    linarith [hweak i]
  have hbud_gt : budgetValue p (x i₀) < budgetValue p (y i₀) := by
    refine lt_of_le_of_ne (hbud_ge i₀) fun heq_b ↦ ?_
    have := hmax i₀ (y i₀) (hy i₀) heq_b.symm
    linarith
  have hsum_lt : ∑ i : Fin m, budgetValue p (x i) < ∑ i : Fin m, budgetValue p (y i) :=
    Finset.sum_lt_sum (fun i _ ↦ hbud_ge i) ⟨i₀, Finset.mem_univ i₀, hbud_gt⟩
  have hsum_eq : ∑ i : Fin m, budgetValue p (y i) = ∑ i : Fin m, budgetValue p (x i) := by
    simp only [budgetValue_def]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    have := hsup j
    simp only [totalSupply_def] at this
    rw [this]
  linarith

/-- **Theorem 1 (equilibrium price formula `(3.5)` / `(3.11)`)**: in any price-holdings
equilibrium `(x̄, p̄)`, every agent's price threshold for good `j ≠ 0` is bounded above by `p̄_j`,
and whenever good `j` has positive total supply (`0 < totalSupply x̄ j`), `p̄_j` equals
`equilibriumPrices u x̄ j`. -/
theorem theorem1_equilibrium_prices_eq {m n : ℕ} [Nonempty (Fin m)]
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Fin m → Set (Fin (n + 1))}
    (hu : ∀ i, IsAdmissibleUtility (u i) (J i))
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    {p : Fin (n + 1) → ℝ}
    (heq : IsPriceHoldingsEquilibrium u J x p) :
    (∀ j : Fin (n + 1), j ≠ 0 → equilibriumPrices u x j ≤ p j) ∧
      ∀ j : Fin (n + 1), j ≠ 0 → 0 < totalSupply x j → p j = equilibriumPrices u x j := by
  rw [isPriceHoldingsEquilibrium_def] at heq
  obtain ⟨hp0, hp_pos, hx, hmax⟩ := heq
  have hle_p : ∀ i : Fin m, ∀ j : Fin (n + 1), j ≠ 0 → priceThreshold (u i) (x i) j ≤ p j := by
    intro i j hj
    have hc := (budget_optimality_iff_threshold_conditions (hu i) (hx i) hp0 hp_pos).1
      (hmax i) j hj
    rcases eq_or_lt_of_le ((mem_essentialOrthant_iff.1 (hx i)).1 j) with h0 | hpos
    · exact hc.2 h0.symm
    · exact (hc.1 hpos).le
  have hle_sup : ∀ j : Fin (n + 1), j ≠ 0 → equilibriumPrices u x j ≤ p j := by
    intro j hj
    rw [equilibriumPrices_def, ite_eq_right_iff.2 fun h ↦ absurd h hj]
    exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hle_p i j hj
  refine ⟨hle_sup, fun j hj hsup_pos ↦ ?_⟩
  have hex : ∃ i₀ : Fin m, 0 < (x i₀).ofLp j := by
    by_contra hno
    push Not at hno
    have hle0 : totalSupply x j ≤ 0 := by
      rw [totalSupply_def]
      exact Finset.sum_nonpos fun i _ ↦ hno i
    linarith
  obtain ⟨i₀, hi₀_pos⟩ := hex
  have hp_eq := ((budget_optimality_iff_threshold_conditions (hu i₀) (hx i₀) hp0 hp_pos).1
    (hmax i₀) j hj).1 hi₀_pos
  have hle_eq : priceThreshold (u i₀) (x i₀) j ≤ equilibriumPrices u x j := by
    rw [equilibriumPrices_def, ite_eq_right_iff.2 fun h ↦ absurd h hj]
    exact Finset.le_sup' (fun k ↦ priceThreshold (u k) (x k) j) (Finset.mem_univ i₀)
  exact le_antisymm (by linarith) (hle_sup j hj)

end Papers.arxiv_2305_17577
