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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for Bilateral Buying and Selling Equilibrium

Formalizes the mathematical objects of Sections 2–4 of J. Deride, A. Jofré, and R. T. Rockafellar,
*"Reaching an equilibrium of prices and holdings of goods through direct buying and selling"*
(`arXiv:2305.17577v1`), on `EuclideanSpace ℝ (Fin (n + 1))` with good `0` as numéraire money.

## Main definitions

- `essentialOrthant`, `positiveOrthant`, `restrictedEssentialOrthant`: admissible holdings sets
  `(2.3)`, `(4.1)`, and `(4.13)`.
- `partialDeriv`, `IsAdmissibleUtility`: partial marginal utilities and the Section 2 utility
  assumptions `(2.4)–(2.6)`.
- `priceThreshold`, `tradeStep`, `sellUtility`, `buyUtility`, `IsSellerOptimalQty`,
  `sellerOptimalQty`, `IsBuyerOptimalQty`, `buyerOptimalQty`: price thresholds `(2.8)`, bilateral
  adjustment vector `(2.9)`, and seller/buyer optimal quantities `(2.10)–(2.21)`.
- `askPrice`, `bidPrice`, `IsTradeAvailable`, `tradeQuantity`, `executeTrade`, `IsNoTradeState`,
  `IsUnblockedState`: bid-ask spreads `(3.1)`, trade availability `(3.2)`, executed trade `(3.3)`,
  and absence of trade opportunities `(3.4)`.
- `budgetValue`, `IsPriceHoldingsEquilibrium`, `IsParetoOptimal`, `totalSupply`,
  `holdingInvariantSet`, `IsTradingTrajectory`: equilibrium `(3.6)`, supply conservation `(3.12)`,
  invariant compact set `(4.3)`, and iterative bilateral trading trajectories.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_17577

/-! ### 1. Admissible Holdings and Utility Assumptions (Section 2) -/

/-- Admissible holdings set `X_i` in Eq. `(2.3)` for a set `J` of essential goods: nonnegative
holdings with strictly positive coordinates on `J`. -/
@[nolint defsWithUnderscore]
def essentialOrthant {n : ℕ} (J : Set (Fin (n + 1))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | (∀ j, 0 ≤ x.ofLp j) ∧ ∀ j ∈ J, 0 < x.ofLp j}

theorem essentialOrthant_def {n : ℕ} (J : Set (Fin (n + 1))) :
    essentialOrthant J = {x | (∀ j, 0 ≤ x.ofLp j) ∧ ∀ j ∈ J, 0 < x.ofLp j} := by rfl

@[simp]
theorem mem_essentialOrthant_iff {n : ℕ} {J : Set (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ essentialOrthant J ↔ (∀ j, 0 ≤ x.ofLp j) ∧ ∀ j ∈ J, 0 < x.ofLp j := by exact Iff.rfl

/-- Strictly positive goods orthant `ℝ^{n+1}_{++}` in Eq. `(4.1)` when all goods are essential. -/
@[nolint defsWithUnderscore]
def positiveOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | ∀ j, 0 < x.ofLp j}

theorem positiveOrthant_def (n : ℕ) :
    positiveOrthant n = {x | ∀ j, 0 < x.ofLp j} := by rfl

@[simp]
theorem mem_positiveOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ positiveOrthant n ↔ ∀ j, 0 < x.ofLp j := by exact Iff.rfl

/-- Extended admissible holdings set `X_i` in Eq. `(4.13)` with essential goods `J` and zero-held
inessential goods `J₀`. -/
@[nolint defsWithUnderscore]
def restrictedEssentialOrthant {n : ℕ} (J J₀ : Set (Fin (n + 1))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | (∀ j, 0 ≤ x.ofLp j) ∧ (∀ j ∈ J, 0 < x.ofLp j) ∧ (∀ j ∈ J₀, x.ofLp j = 0)}

theorem restrictedEssentialOrthant_def {n : ℕ} (J J₀ : Set (Fin (n + 1))) :
    restrictedEssentialOrthant J J₀ =
      {x | (∀ j, 0 ≤ x.ofLp j) ∧ (∀ j ∈ J, 0 < x.ofLp j) ∧ (∀ j ∈ J₀, x.ofLp j = 0)} := by rfl

@[simp]
theorem mem_restrictedEssentialOrthant_iff {n : ℕ} {J J₀ : Set (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ restrictedEssentialOrthant J J₀ ↔
      (∀ j, 0 ≤ x.ofLp j) ∧ (∀ j ∈ J, 0 < x.ofLp j) ∧ (∀ j ∈ J₀, x.ofLp j = 0) := by exact Iff.rfl

/-- Coordinate partial derivative `∂u/∂x_j(x)` along the `j`-th standard basis vector. -/
@[nolint defsWithUnderscore]
noncomputable def partialDeriv {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))

theorem partialDeriv_def {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    partialDeriv u x j = fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ)) := by rfl

/-- Section 2 utility assumptions `(2.4)–(2.6)` on `X_i = essentialOrthant J`: money `0` is
essential, `u` is concave on `X_i`, `C^2` on an open neighborhood of `X_i` (capturing boundary
limits in Footnote 1), has strictly positive partial derivatives on `X_i`, has negative-definite
second derivative on `(∇u(x))^⊥`, and has ambient-closed upper level sets `(2.5)`. -/
@[nolint defsWithUnderscore]
def IsAdmissibleUtility {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Set (Fin (n + 1))) : Prop :=
  (0 : Fin (n + 1)) ∈ J ∧
    ConcaveOn ℝ (essentialOrthant J) u ∧
    (∃ U : Set (EuclideanSpace ℝ (Fin (n + 1))),
      IsOpen U ∧ essentialOrthant J ⊆ U ∧ ContDiffOn ℝ 2 u U) ∧
    (∀ x ∈ essentialOrthant J, ∀ j : Fin (n + 1), 0 < partialDeriv u x j) ∧
    (∀ x ∈ essentialOrthant J, ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
      v ≠ 0 → fderiv ℝ u x v = 0 → fderiv ℝ (fderiv ℝ u) x v v < 0) ∧
    (∀ x ∈ essentialOrthant J, IsClosed {x' ∈ essentialOrthant J | u x ≤ u x'})

theorem isAdmissibleUtility_def {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Set (Fin (n + 1))) :
    IsAdmissibleUtility u J =
      ((0 : Fin (n + 1)) ∈ J ∧
        ConcaveOn ℝ (essentialOrthant J) u ∧
        (∃ U : Set (EuclideanSpace ℝ (Fin (n + 1))),
          IsOpen U ∧ essentialOrthant J ⊆ U ∧ ContDiffOn ℝ 2 u U) ∧
        (∀ x ∈ essentialOrthant J, ∀ j : Fin (n + 1), 0 < partialDeriv u x j) ∧
        (∀ x ∈ essentialOrthant J, ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
          v ≠ 0 → fderiv ℝ u x v = 0 → fderiv ℝ (fderiv ℝ u) x v v < 0) ∧
        (∀ x ∈ essentialOrthant J, IsClosed {x' ∈ essentialOrthant J | u x ≤ u x'})) := by rfl

theorem isAdmissibleUtility_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} :
    IsAdmissibleUtility u J ↔
      (0 : Fin (n + 1)) ∈ J ∧
        ConcaveOn ℝ (essentialOrthant J) u ∧
        (∃ U : Set (EuclideanSpace ℝ (Fin (n + 1))),
          IsOpen U ∧ essentialOrthant J ⊆ U ∧ ContDiffOn ℝ 2 u U) ∧
        (∀ x ∈ essentialOrthant J, ∀ j : Fin (n + 1), 0 < partialDeriv u x j) ∧
        (∀ x ∈ essentialOrthant J, ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
          v ≠ 0 → fderiv ℝ u x v = 0 → fderiv ℝ (fderiv ℝ u) x v v < 0) ∧
        (∀ x ∈ essentialOrthant J, IsClosed {x' ∈ essentialOrthant J | u x ≤ u x'}) := by
  exact Iff.rfl

/-! ### 2. Price Thresholds and Seller/Buyer Optimization (Section 2) -/

/-- Money price threshold `p_{ij}(x_i) = (∂u_i/∂x_{ij})(x_i) / (∂u_i/∂x_{i0})(x_i)` in `(2.8)`. -/
@[nolint defsWithUnderscore]
noncomputable def priceThreshold {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) : ℝ :=
  partialDeriv u x j / partialDeriv u x 0

theorem priceThreshold_def {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    priceThreshold u x j = partialDeriv u x j / partialDeriv u x 0 := by rfl

/-- Bilateral trade direction `[π_j, -1]` in Eq. `(2.9)`: `+π_j` in money (`0`) and `-1` in good
`j` (for `j ≠ 0`). -/
@[nolint defsWithUnderscore]
noncomputable def tradeStep {n : ℕ} (j : Fin (n + 1)) (π : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single 0 π - EuclideanSpace.single j (1 : ℝ)

theorem tradeStep_def {n : ℕ} (j : Fin (n + 1)) (π : ℝ) :
    tradeStep j π = EuclideanSpace.single 0 π - EuclideanSpace.single j (1 : ℝ) := by rfl

@[simp]
theorem tradeStep_apply_zero {n : ℕ} {j : Fin (n + 1)} (hj : j ≠ 0) (π : ℝ) :
    (tradeStep j π).ofLp 0 = π := by
  simp [tradeStep_def, hj.symm]

@[simp]
theorem tradeStep_apply_self {n : ℕ} {j : Fin (n + 1)} (hj : j ≠ 0) (π : ℝ) :
    (tradeStep j π).ofLp j = -1 := by
  simp [tradeStep_def, hj]

@[simp]
theorem tradeStep_apply_of_ne {n : ℕ} {j k : Fin (n + 1)} (hk0 : k ≠ 0) (hkj : k ≠ j) (π : ℝ) :
    (tradeStep j π).ofLp k = 0 := by
  simp [tradeStep_def, hk0, hkj]

/-- Seller utility `θ_+(ξ_j) = u_i(x_i + ξ_j [π_j, -1])` in Eq. `(2.10)`. -/
@[nolint defsWithUnderscore]
noncomputable def sellUtility {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) (π ξ : ℝ) : ℝ :=
  u (x + ξ • tradeStep j π)

theorem sellUtility_def {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) (π ξ : ℝ) :
    sellUtility u x j π ξ = u (x + ξ • tradeStep j π) := by rfl

@[simp]
theorem sellUtility_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) (π ξ : ℝ) :
    sellUtility u x j π ξ = u (x + ξ • tradeStep j π) := by rfl

/-- Buyer utility `θ_-(ξ_j) = u_i(x_i - ξ_j [π_j, -1])` in Eq. `(2.16)`. -/
@[nolint defsWithUnderscore]
noncomputable def buyUtility {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) (π ξ : ℝ) : ℝ :=
  u (x - ξ • tradeStep j π)

theorem buyUtility_def {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) (π ξ : ℝ) :
    buyUtility u x j π ξ = u (x - ξ • tradeStep j π) := by rfl

@[simp]
theorem buyUtility_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) (π ξ : ℝ) :
    buyUtility u x j π ξ = u (x - ξ • tradeStep j π) := by rfl

/-- Optimality predicate for the seller's problem `(2.14)` over `ξ ≥ 0` with
`x + ξ [π, -1] ∈ essentialOrthant J`. -/
@[nolint defsWithUnderscore]
def IsSellerOptimalQty {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Set (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) (π ξ : ℝ) : Prop :=
  0 ≤ ξ ∧ x + ξ • tradeStep j π ∈ essentialOrthant J ∧
    ∀ ξ' : ℝ, 0 ≤ ξ' → x + ξ' • tradeStep j π ∈ essentialOrthant J →
      sellUtility u x j π ξ' ≤ sellUtility u x j π ξ

theorem isSellerOptimalQty_def {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Set (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) (π ξ : ℝ) :
    IsSellerOptimalQty u J x j π ξ =
      (0 ≤ ξ ∧ x + ξ • tradeStep j π ∈ essentialOrthant J ∧
        ∀ ξ' : ℝ, 0 ≤ ξ' → x + ξ' • tradeStep j π ∈ essentialOrthant J →
          sellUtility u x j π ξ' ≤ sellUtility u x j π ξ) := by rfl

theorem isSellerOptimalQty_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} {x : EuclideanSpace ℝ (Fin (n + 1))}
    {j : Fin (n + 1)} {π ξ : ℝ} :
    IsSellerOptimalQty u J x j π ξ ↔
      0 ≤ ξ ∧ x + ξ • tradeStep j π ∈ essentialOrthant J ∧
        ∀ ξ' : ℝ, 0 ≤ ξ' → x + ξ' • tradeStep j π ∈ essentialOrthant J →
          sellUtility u x j π ξ' ≤ sellUtility u x j π ξ := by exact Iff.rfl

/-- Seller optimal sale quantity `ξ_j^+(x_i, π_j)` in Eq. `(2.14)`. -/
@[nolint defsWithUnderscore]
noncomputable def sellerOptimalQty {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Set (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) (π : ℝ) : ℝ := by
  classical
  exact if h : ∃ ξ, IsSellerOptimalQty u J x j π ξ then Classical.choose h else 0

theorem sellerOptimalQty_def {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Set (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) (π : ℝ) :
    sellerOptimalQty u J x j π =
      (by
        classical
        exact if h : ∃ ξ, IsSellerOptimalQty u J x j π ξ then Classical.choose h else 0) := by
  rfl

/-- Optimality predicate for the buyer's problem `(2.20)` over `ξ ≥ 0` with
`x - ξ [π, -1] ∈ essentialOrthant J`. -/
@[nolint defsWithUnderscore]
def IsBuyerOptimalQty {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Set (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) (π ξ : ℝ) : Prop :=
  0 ≤ ξ ∧ x - ξ • tradeStep j π ∈ essentialOrthant J ∧
    ∀ ξ' : ℝ, 0 ≤ ξ' → x - ξ' • tradeStep j π ∈ essentialOrthant J →
      buyUtility u x j π ξ' ≤ buyUtility u x j π ξ

theorem isBuyerOptimalQty_def {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Set (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) (π ξ : ℝ) :
    IsBuyerOptimalQty u J x j π ξ =
      (0 ≤ ξ ∧ x - ξ • tradeStep j π ∈ essentialOrthant J ∧
        ∀ ξ' : ℝ, 0 ≤ ξ' → x - ξ' • tradeStep j π ∈ essentialOrthant J →
          buyUtility u x j π ξ' ≤ buyUtility u x j π ξ) := by rfl

theorem isBuyerOptimalQty_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} {x : EuclideanSpace ℝ (Fin (n + 1))}
    {j : Fin (n + 1)} {π ξ : ℝ} :
    IsBuyerOptimalQty u J x j π ξ ↔
      0 ≤ ξ ∧ x - ξ • tradeStep j π ∈ essentialOrthant J ∧
        ∀ ξ' : ℝ, 0 ≤ ξ' → x - ξ' • tradeStep j π ∈ essentialOrthant J →
          buyUtility u x j π ξ' ≤ buyUtility u x j π ξ := by exact Iff.rfl

/-- Buyer optimal purchase quantity `ξ_j^-(x_i, π_j)` in Eq. `(2.20)`. -/
@[nolint defsWithUnderscore]
noncomputable def buyerOptimalQty {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Set (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) (π : ℝ) : ℝ := by
  classical
  exact if h : ∃ ξ, IsBuyerOptimalQty u J x j π ξ then Classical.choose h else 0

theorem buyerOptimalQty_def {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Set (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) (π : ℝ) :
    buyerOptimalQty u J x j π =
      (by
        classical
        exact if h : ∃ ξ, IsBuyerOptimalQty u J x j π ξ then Classical.choose h else 0) := by
  rfl

/-! ### 3. Bid-Ask Spreads, Bilateral Trades, and Equilibrium (Section 3) -/

/-- Seller ask price `p_{ij}^+(x_i) = p_{ij}(x_i) + δ_{ij}` in Eq. `(3.1)`. -/
@[nolint defsWithUnderscore]
noncomputable def askPrice {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) (δ : ℝ) : ℝ :=
  priceThreshold u x j + δ

theorem askPrice_def {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) (δ : ℝ) :
    askPrice u x j δ = priceThreshold u x j + δ := by rfl

/-- Buyer bid price `p_{ij}^-(x_i) = p_{ij}(x_i) - δ_{ij}` in Eq. `(3.1)`. -/
@[nolint defsWithUnderscore]
noncomputable def bidPrice {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) (δ : ℝ) : ℝ :=
  priceThreshold u x j - δ

theorem bidPrice_def {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) (δ : ℝ) :
    bidPrice u x j δ = priceThreshold u x j - δ := by rfl

/-- Availability of a bilateral trade in good `j ≠ 0` between seller `i₁` and buyer `i₂` at
price `π` under premiums `δ` in Eq. `(3.2)`. -/
@[nolint defsWithUnderscore]
def IsTradeAvailable {m n : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (δ : Fin m → Fin (n + 1) → ℝ)
    (i₁ i₂ : Fin m) (j : Fin (n + 1)) (π : ℝ) : Prop :=
  j ≠ 0 ∧ 0 < (x i₁).ofLp j ∧
    askPrice (u i₁) (x i₁) j (δ i₁ j) ≤ bidPrice (u i₂) (x i₂) j (δ i₂ j) ∧
    π ∈ Set.Icc (askPrice (u i₁) (x i₁) j (δ i₁ j)) (bidPrice (u i₂) (x i₂) j (δ i₂ j))

theorem isTradeAvailable_def {m n : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (δ : Fin m → Fin (n + 1) → ℝ)
    (i₁ i₂ : Fin m) (j : Fin (n + 1)) (π : ℝ) :
    IsTradeAvailable u x δ i₁ i₂ j π =
      (j ≠ 0 ∧ 0 < (x i₁).ofLp j ∧
        askPrice (u i₁) (x i₁) j (δ i₁ j) ≤ bidPrice (u i₂) (x i₂) j (δ i₂ j) ∧
        π ∈ Set.Icc (askPrice (u i₁) (x i₁) j (δ i₁ j)) (bidPrice (u i₂) (x i₂) j (δ i₂ j))) := by
  rfl

@[simp]
theorem isTradeAvailable_iff {m n : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    {δ : Fin m → Fin (n + 1) → ℝ}
    {i₁ i₂ : Fin m} {j : Fin (n + 1)} {π : ℝ} :
    IsTradeAvailable u x δ i₁ i₂ j π ↔
      j ≠ 0 ∧ 0 < (x i₁).ofLp j ∧
        askPrice (u i₁) (x i₁) j (δ i₁ j) ≤ bidPrice (u i₂) (x i₂) j (δ i₂ j) ∧
        π ∈ Set.Icc (askPrice (u i₁) (x i₁) j (δ i₁ j)) (bidPrice (u i₂) (x i₂) j (δ i₂ j)) := by
  exact Iff.rfl

/-- Executed bilateral trade quantity `ξ_j = min {ξ_j^+(x_{i₁}, π_j), ξ_j^-(x_{i₂}, π_j)}` in
Eq. `(3.3)`. -/
@[nolint defsWithUnderscore]
noncomputable def tradeQuantity {m n : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Fin m → Set (Fin (n + 1)))
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (i₁ i₂ : Fin m) (j : Fin (n + 1)) (π : ℝ) : ℝ :=
  min (sellerOptimalQty (u i₁) (J i₁) (x i₁) j π)
    (buyerOptimalQty (u i₂) (J i₂) (x i₂) j π)

theorem tradeQuantity_def {m n : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Fin m → Set (Fin (n + 1)))
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (i₁ i₂ : Fin m) (j : Fin (n + 1)) (π : ℝ) :
    tradeQuantity u J x i₁ i₂ j π =
      min (sellerOptimalQty (u i₁) (J i₁) (x i₁) j π)
        (buyerOptimalQty (u i₂) (J i₂) (x i₂) j π) := by rfl

/-- Post-trade holdings profile `x'` after executing a bilateral trade of quantity
`tradeQuantity u J x i₁ i₂ j π` of good `j` at price `π` from seller `i₁` to buyer `i₂`. -/
@[nolint defsWithUnderscore]
noncomputable def executeTrade {m n : ℕ} [DecidableEq (Fin m)]
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Fin m → Set (Fin (n + 1)))
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (i₁ i₂ : Fin m) (j : Fin (n + 1)) (π : ℝ) :
    Fin m → EuclideanSpace ℝ (Fin (n + 1)) :=
  let ξ := tradeQuantity u J x i₁ i₂ j π
  fun i ↦
    if i = i₁ then x i₁ + ξ • tradeStep j π
    else if i = i₂ then x i₂ - ξ • tradeStep j π
    else x i

theorem executeTrade_def {m n : ℕ} [DecidableEq (Fin m)]
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Fin m → Set (Fin (n + 1)))
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (i₁ i₂ : Fin m) (j : Fin (n + 1)) (π : ℝ) :
    executeTrade u J x i₁ i₂ j π =
      let ξ := tradeQuantity u J x i₁ i₂ j π
      fun i ↦
        if i = i₁ then x i₁ + ξ • tradeStep j π
        else if i = i₂ then x i₂ - ξ • tradeStep j π
        else x i := by rfl

@[simp]
theorem executeTrade_apply_seller {m n : ℕ} [DecidableEq (Fin m)]
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Fin m → Set (Fin (n + 1)))
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (i₁ i₂ : Fin m) (j : Fin (n + 1)) (π : ℝ) :
    executeTrade u J x i₁ i₂ j π i₁ =
      x i₁ + tradeQuantity u J x i₁ i₂ j π • tradeStep j π := by
  simp [executeTrade_def]

@[simp]
theorem executeTrade_apply_buyer {m n : ℕ} [DecidableEq (Fin m)]
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Fin m → Set (Fin (n + 1)))
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    {i₁ i₂ : Fin m} (hi : i₁ ≠ i₂) (j : Fin (n + 1)) (π : ℝ) :
    executeTrade u J x i₁ i₂ j π i₂ =
      x i₂ - tradeQuantity u J x i₁ i₂ j π • tradeStep j π := by
  simp [executeTrade_def, hi.symm]

@[simp]
theorem executeTrade_apply_other {m n : ℕ} [DecidableEq (Fin m)]
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Fin m → Set (Fin (n + 1)))
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    {i₁ i₂ i : Fin m} (h₁ : i ≠ i₁) (h₂ : i ≠ i₂) (j : Fin (n + 1)) (π : ℝ) :
    executeTrade u J x i₁ i₂ j π i = x i := by
  simp [executeTrade_def, h₁, h₂]

/-- Absence of any available bilateral trade at fixed premium levels `δ`. -/
@[nolint defsWithUnderscore]
def IsNoTradeState {m n : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (δ : Fin m → Fin (n + 1) → ℝ) : Prop :=
  ∀ i₁ i₂ : Fin m, ∀ j : Fin (n + 1), ∀ π : ℝ, ¬ IsTradeAvailable u x δ i₁ i₂ j π

theorem isNoTradeState_def {m n : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (δ : Fin m → Fin (n + 1) → ℝ) :
    IsNoTradeState u x δ =
      (∀ i₁ i₂ : Fin m, ∀ j : Fin (n + 1), ∀ π : ℝ, ¬ IsTradeAvailable u x δ i₁ i₂ j π) := by
  rfl

/-- Absence of any bilateral trade opportunity in any good `j ≠ 0` at any positive premiums
`δ_{ij} > 0`, as stated in Theorem 1. -/
@[nolint defsWithUnderscore]
def IsUnblockedState {m n : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ∀ δ : Fin m → Fin (n + 1) → ℝ, (∀ i j, 0 < δ i j) → IsNoTradeState u x δ

theorem isUnblockedState_def {m n : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1))) :
    IsUnblockedState u x =
      (∀ δ : Fin m → Fin (n + 1) → ℝ, (∀ i j, 0 < δ i j) → IsNoTradeState u x δ) := by rfl

/-- Budget functional `l(x) = ∑_{j=0}^n p_j x_j` in Eq. `(3.8)` (with `p 0 = 1`). -/
@[nolint defsWithUnderscore]
def budgetValue {n : ℕ} (p : Fin (n + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ j : Fin (n + 1), p j * x.ofLp j

theorem budgetValue_def {n : ℕ} (p : Fin (n + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    budgetValue p x = ∑ j : Fin (n + 1), p j * x.ofLp j := by rfl

/-- Equilibrium of prices and holdings `(x̄, p̄)` in Eq. `(3.6)`: `p̄_0 = 1`, `p̄_j > 0` for
`j ≠ 0`, `x̄_i ∈ X_i`, and `x̄_i` maximizes `u_i(x_i)` over `x_i ∈ X_i` on its budget hyperplane. -/
@[nolint defsWithUnderscore]
def IsPriceHoldingsEquilibrium {m n : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Fin m → Set (Fin (n + 1)))
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (p : Fin (n + 1) → ℝ) : Prop :=
  p 0 = 1 ∧ (∀ j : Fin (n + 1), j ≠ 0 → 0 < p j) ∧
    (∀ i : Fin m, x i ∈ essentialOrthant (J i)) ∧
    (∀ i : Fin m, ∀ y ∈ essentialOrthant (J i),
      budgetValue p y = budgetValue p (x i) → u i y ≤ u i (x i))

theorem isPriceHoldingsEquilibrium_def {m n : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Fin m → Set (Fin (n + 1)))
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (p : Fin (n + 1) → ℝ) :
    IsPriceHoldingsEquilibrium u J x p =
      (p 0 = 1 ∧ (∀ j : Fin (n + 1), j ≠ 0 → 0 < p j) ∧
        (∀ i : Fin m, x i ∈ essentialOrthant (J i)) ∧
        (∀ i : Fin m, ∀ y ∈ essentialOrthant (J i),
          budgetValue p y = budgetValue p (x i) → u i y ≤ u i (x i))) := by
  rfl

/-- Total aggregate holdings `∑_{i=1}^m x_{ij}` of good `j` across all agents in Eq. `(3.12)`. -/
@[nolint defsWithUnderscore]
def totalSupply {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) : ℝ :=
  ∑ i : Fin m, (x i).ofLp j

theorem totalSupply_def {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) :
    totalSupply x j = ∑ i : Fin m, (x i).ofLp j := by rfl

/-- Pareto optimality of an admissible allocation `x`: no feasible reallocation `y` with the same
total supply weakly improves all agents while strictly improving at least one agent. -/
@[nolint defsWithUnderscore]
def IsParetoOptimal {m n : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Fin m → Set (Fin (n + 1)))
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  (∀ i : Fin m, x i ∈ essentialOrthant (J i)) ∧
    ¬ ∃ y : Fin m → EuclideanSpace ℝ (Fin (n + 1)),
      (∀ i : Fin m, y i ∈ essentialOrthant (J i)) ∧
      (∀ j : Fin (n + 1), totalSupply y j = totalSupply x j) ∧
      (∀ i : Fin m, u i (x i) ≤ u i (y i)) ∧
      (∃ i : Fin m, u i (x i) < u i (y i))

theorem isParetoOptimal_def {m n : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Fin m → Set (Fin (n + 1)))
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1))) :
    IsParetoOptimal u J x =
      ((∀ i : Fin m, x i ∈ essentialOrthant (J i)) ∧
        ¬ ∃ y : Fin m → EuclideanSpace ℝ (Fin (n + 1)),
          (∀ i : Fin m, y i ∈ essentialOrthant (J i)) ∧
          (∀ j : Fin (n + 1), totalSupply y j = totalSupply x j) ∧
          (∀ i : Fin m, u i (x i) ≤ u i (y i)) ∧
          (∃ i : Fin m, u i (x i) < u i (y i))) := by rfl

/-! ### 4. Invariant Compact Set and Trading Trajectories (Section 4) -/

/-- Agent `i`'s invariant holding set `C_i = {x_i ∈ X_i | u_i(x_i) ≥ u_i(x_i^0), x_i ≤ s}` in
Eq. `(4.3)`. -/
@[nolint defsWithUnderscore]
def holdingInvariantSet {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Set (Fin (n + 1))) (x₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (s : Fin (n + 1) → ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x ∈ essentialOrthant J | u x₀ ≤ u x ∧ ∀ j : Fin (n + 1), x.ofLp j ≤ s j}

theorem holdingInvariantSet_def {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Set (Fin (n + 1))) (x₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (s : Fin (n + 1) → ℝ) :
    holdingInvariantSet u J x₀ s =
      {x ∈ essentialOrthant J | u x₀ ≤ u x ∧ ∀ j : Fin (n + 1), x.ofLp j ≤ s j} := by rfl

@[simp]
theorem mem_holdingInvariantSet_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} {x₀ x : EuclideanSpace ℝ (Fin (n + 1))}
    {s : Fin (n + 1) → ℝ} :
    x ∈ holdingInvariantSet u J x₀ s ↔
      x ∈ essentialOrthant J ∧ u x₀ ≤ u x ∧ ∀ j : Fin (n + 1), x.ofLp j ≤ s j := by
  exact Iff.rfl

/-- Bilateral trading trajectory `(x_k, δ_k)_{k ∈ ℕ}` in Section 4: at each step `k`, premiums are
strictly positive, and either an available bilateral trade is executed while keeping premiums fixed,
or no trade is available at `δ_k` (`IsNoTradeState u (x k) (δ k)`) and premiums are lowered
(`δ_{k+1} ≤ δ_k`) while holding `x_{k+1} = x_k`. -/
@[nolint defsWithUnderscore]
def IsTradingTrajectory {m n : ℕ} [DecidableEq (Fin m)]
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Fin m → Set (Fin (n + 1)))
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (δ : ℕ → Fin m → Fin (n + 1) → ℝ) : Prop :=
  (∀ k i j, 0 < δ k i j) ∧
    ∀ k : ℕ,
      (∃ i₁ i₂ j π, IsTradeAvailable u (x k) (δ k) i₁ i₂ j π ∧
        x (k + 1) = executeTrade u J (x k) i₁ i₂ j π ∧ δ (k + 1) = δ k) ∨
      (IsNoTradeState u (x k) (δ k) ∧ x (k + 1) = x k ∧
        ∀ i j, δ (k + 1) i j ≤ δ k i j)

theorem isTradingTrajectory_def {m n : ℕ} [DecidableEq (Fin m)]
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J : Fin m → Set (Fin (n + 1)))
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (δ : ℕ → Fin m → Fin (n + 1) → ℝ) :
    IsTradingTrajectory u J x δ =
      ((∀ k i j, 0 < δ k i j) ∧
        ∀ k : ℕ,
          (∃ i₁ i₂ j π, IsTradeAvailable u (x k) (δ k) i₁ i₂ j π ∧
            x (k + 1) = executeTrade u J (x k) i₁ i₂ j π ∧ δ (k + 1) = δ k) ∨
          (IsNoTradeState u (x k) (δ k) ∧ x (k + 1) = x k ∧
            ∀ i j, δ (k + 1) i j ≤ δ k i j)) := by rfl

end Papers.arxiv_2305_17577
