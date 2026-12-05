module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chung-Han Hsieh, "On Data-Driven Drawdown Control with Restart Mechanism in Trading",
arXiv:2303.02613 (v1, submitted 2023-03-05; DOI: 10.1016/j.ifacol.2023.10.219),
https://arxiv.org/abs/2303.02613. Original paper copyright (c) 2023 Chung-Han Hsieh, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2303_02613/README.md. -/

public import TauCeti.Probability.Finance.SimpleStrategy.Basic

/-!
# Discrete-Time Account Value, Drawdown, and Modulator Definitions

Core definitions and foundational pathwise API for discrete-time two-asset trading with drawdown
control, formalizing the preliminary framework and drawdown modulator from Chung-Han Hsieh,
*On Data-Driven Drawdown Control with Restart Mechanism in Trading* (`arXiv:2303.02613v1`).

## Main declarations

- **Per-period returns and price reconstruction**:
  - `Papers.arxiv_2303_02613.periodReturn`,
    `Papers.arxiv_2303_02613.one_add_periodReturn_mul`,
    `Papers.arxiv_2303_02613.neg_one_lt_periodReturn`,
    `Papers.arxiv_2303_02613.price_eq_mul_prod_one_add_periodReturn`.
  - `Papers.arxiv_2303_02613.priceOfReturns`,
    `Papers.arxiv_2303_02613.priceOfReturns_eq_mul_prod`,
    `Papers.arxiv_2303_02613.priceOfReturns_pos`,
    `Papers.arxiv_2303_02613.periodReturn_priceOfReturns`.
- **Money-market bond, account value dynamics, and self-financing bridge**:
  - `Papers.arxiv_2303_02613.bondPrice`, `Papers.arxiv_2303_02613.bondPrice_pos`.
  - `Papers.arxiv_2303_02613.accountValue`,
    `Papers.arxiv_2303_02613.accountValue_succ_eq_add_mul`,
    `Papers.arxiv_2303_02613.accountValue_congr`,
    `Papers.arxiv_2303_02613.accountValue_const_mul`,
    `Papers.arxiv_2303_02613.accountValue_pos_of_mem_Icc`.
  - `Papers.arxiv_2303_02613.accountValue_cost_eq`,
    `Papers.arxiv_2303_02613.accountValue_payoff_eq`,
    `Papers.arxiv_2303_02613.isSelfFinancing_accountValue`
    (bridge to `TauCeti.Finance.IsSelfFinancing`).
- **Running maximum, percentage drawdown, and maximum percentage drawdown**:
  - `Papers.arxiv_2303_02613.runningMax`, `Papers.arxiv_2303_02613.le_runningMax`,
    `Papers.arxiv_2303_02613.runningMax_le_iff`, `Papers.arxiv_2303_02613.runningMax_mono`,
    `Papers.arxiv_2303_02613.runningMax_pos`, `Papers.arxiv_2303_02613.runningMax_congr`,
    `Papers.arxiv_2303_02613.runningMax_const_mul`.
  - `Papers.arxiv_2303_02613.percentageDrawdown`,
    `Papers.arxiv_2303_02613.percentageDrawdown_zero`,
    `Papers.arxiv_2303_02613.percentageDrawdown_eq_one_sub`,
    `Papers.arxiv_2303_02613.one_sub_percentageDrawdown`,
    `Papers.arxiv_2303_02613.runningMax_eq_div_one_sub_percentageDrawdown`,
    `Papers.arxiv_2303_02613.percentageDrawdown_nonneg`,
    `Papers.arxiv_2303_02613.percentageDrawdown_le_one`,
    `Papers.arxiv_2303_02613.percentageDrawdown_mem_Icc`,
    `Papers.arxiv_2303_02613.pos_of_percentageDrawdown_lt_one`,
    `Papers.arxiv_2303_02613.percentageDrawdown_mem_Icc_of_le`,
    `Papers.arxiv_2303_02613.percentageDrawdown_mem_Icc_of_mem_Icc`,
    `Papers.arxiv_2303_02613.exists_leveraged_accountValue_drawdown_gt_one`,
    `Papers.arxiv_2303_02613.percentageDrawdown_le_iff`,
    `Papers.arxiv_2303_02613.percentageDrawdown_succ_le_iff`,
    `Papers.arxiv_2303_02613.percentageDrawdown_congr`,
    `Papers.arxiv_2303_02613.percentageDrawdown_const_mul`.
  - `Papers.arxiv_2303_02613.maxPercentageDrawdown`,
    `Papers.arxiv_2303_02613.percentageDrawdown_le_maxPercentageDrawdown`,
    `Papers.arxiv_2303_02613.maxPercentageDrawdown_le_iff`,
    `Papers.arxiv_2303_02613.maxPercentageDrawdown_nonneg`,
    `Papers.arxiv_2303_02613.maxPercentageDrawdown_const_mul`.
- **Drawdown modulator function**:
  - `Papers.arxiv_2303_02613.drawdownModulator`,
    `Papers.arxiv_2303_02613.drawdownModulator_zero`,
    `Papers.arxiv_2303_02613.drawdownModulator_self`,
    `Papers.arxiv_2303_02613.drawdownModulator_nonneg`,
    `Papers.arxiv_2303_02613.drawdownModulator_le_self`,
    `Papers.arxiv_2303_02613.drawdownModulator_lt_one`,
    `Papers.arxiv_2303_02613.one_sub_drawdownModulator`,
    `Papers.arxiv_2303_02613.one_sub_drawdownModulator_mul_eq`.
- **Causal (non-anticipative) policies**:
  - `Papers.arxiv_2303_02613.IsCausalPolicy`,
    `Papers.arxiv_2303_02613.isCausalPolicy_const_path`,
    `Papers.arxiv_2303_02613.accountValue_causal_congr`,
    `Papers.arxiv_2303_02613.runningMax_accountValue_causal_congr`,
    `Papers.arxiv_2303_02613.percentageDrawdown_accountValue_causal_congr`.

## Source correspondence

- Section 2.1: `periodReturn`, `priceOfReturns`,
  `one_add_periodReturn_mul`, `price_eq_mul_prod_one_add_periodReturn`.
- Section 2.2: `bondPrice`, `accountValue`,
  `isSelfFinancing_accountValue`, `accountValue_pos_of_mem_Icc`.
- Section 2.2 (Definition 2.1 and Remark 2.2): `runningMax`,
  `percentageDrawdown`, `maxPercentageDrawdown`, `percentageDrawdown_mem_Icc`,
  `percentageDrawdown_mem_Icc_of_le`, `percentageDrawdown_mem_Icc_of_mem_Icc`,
  `exists_leveraged_accountValue_drawdown_gt_one`.
- Section 3 (Lemma 3.1): `drawdownModulator` and its algebraic properties.
-/

public section

namespace Papers.arxiv_2303_02613

/-! ### Per-period returns and price reconstruction -/

/-- The per-period return `(S (k + 1) - S k) / S k` of a discrete-time asset price sequence `S`
over stage `k`. -/
noncomputable def periodReturn (S : ℕ → ℝ) (k : ℕ) : ℝ :=
  (S (k + 1) - S k) / S k

/-- Unfolding lemma for `periodReturn`. -/
theorem periodReturn_def (S : ℕ → ℝ) (k : ℕ) :
    periodReturn S k = (S (k + 1) - S k) / S k :=
  (rfl)

@[simp, grind =]
theorem periodReturn_apply (S : ℕ → ℝ) (k : ℕ) :
    periodReturn S k = (S (k + 1) - S k) / S k :=
  (rfl)

/-- Multiplying the stage-`k` price by `1 + periodReturn S k` recovers `S (k + 1)` whenever
`S k ≠ 0`. -/
theorem one_add_periodReturn_mul {S : ℕ → ℝ} {k : ℕ} (hS : S k ≠ 0) :
    (1 + periodReturn S k) * S k = S (k + 1) := by
  rw [periodReturn_def]
  field_simp [hS]
  ring

/-- The per-period return of strictly positive prices is strictly greater than `-1`. -/
theorem neg_one_lt_periodReturn {S : ℕ → ℝ} {k : ℕ} (hSk : 0 < S k) (hSk1 : 0 < S (k + 1)) :
    -1 < periodReturn S k := by
  rw [periodReturn_def, lt_div_iff₀ hSk]
  linarith

/-- Any nonvanishing price sequence equals its initial price multiplied by the cumulative gross
per-period returns `∏ j ∈ Finset.range k, (1 + periodReturn S j)`. -/
theorem price_eq_mul_prod_one_add_periodReturn {S : ℕ → ℝ} {k : ℕ} (hS : ∀ j < k, S j ≠ 0) :
    S k = S 0 * ∏ j ∈ Finset.range k, (1 + periodReturn S j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hSk : S k ≠ 0 := hS k (Nat.lt_succ_self k)
    have hprev : ∀ j < k, S j ≠ 0 := fun j hj ↦ hS j (Nat.lt_succ_of_lt hj)
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih hprev, mul_comm (S k),
      one_add_periodReturn_mul hSk]

/-- The asset price sequence reconstructed recursively from an initial price `s₀` and a sequence of
per-period returns `X` via `S(0) = s₀` and `S(k + 1) = (1 + X(k)) S(k)`. -/
def priceOfReturns (s₀ : ℝ) (X : ℕ → ℝ) : ℕ → ℝ
  | 0 => s₀
  | k + 1 => (1 + X k) * priceOfReturns s₀ X k

@[simp, grind =]
theorem priceOfReturns_zero (s₀ : ℝ) (X : ℕ → ℝ) :
    priceOfReturns s₀ X 0 = s₀ :=
  (rfl)

@[simp, grind =]
theorem priceOfReturns_succ (s₀ : ℝ) (X : ℕ → ℝ) (k : ℕ) :
    priceOfReturns s₀ X (k + 1) = (1 + X k) * priceOfReturns s₀ X k :=
  (rfl)

/-- Closed-form product expression for `priceOfReturns`. -/
theorem priceOfReturns_eq_mul_prod (s₀ : ℝ) (X : ℕ → ℝ) (k : ℕ) :
    priceOfReturns s₀ X k = s₀ * ∏ j ∈ Finset.range k, (1 + X j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [priceOfReturns_succ, ih, Finset.prod_range_succ]
    ring

/-- The reconstructed price `priceOfReturns s₀ X k` is strictly positive whenever `0 < s₀` and
every return prior to stage `k` satisfies `-1 < X j`. -/
theorem priceOfReturns_pos {s₀ : ℝ} {X : ℕ → ℝ} {k : ℕ} (hs₀ : 0 < s₀)
    (hX : ∀ j < k, -1 < X j) : 0 < priceOfReturns s₀ X k := by
  induction k with
  | zero => simpa using hs₀
  | succ k ih =>
    rw [priceOfReturns_succ]
    have h1 : 0 < 1 + X k := by linarith [hX k (Nat.lt_succ_self k)]
    exact mul_pos h1 (ih fun j hj ↦ hX j (Nat.lt_succ_of_lt hj))

/-- The per-period return of `priceOfReturns s₀ X` at stage `k` equals `X k` whenever `0 < s₀`
and all prior returns satisfy `-1 < X j`. -/
theorem periodReturn_priceOfReturns {s₀ : ℝ} {X : ℕ → ℝ} {k : ℕ} (hs₀ : 0 < s₀)
    (hX : ∀ j < k, -1 < X j) : periodReturn (priceOfReturns s₀ X) k = X k := by
  have hpos : priceOfReturns s₀ X k ≠ 0 := (priceOfReturns_pos hs₀ hX).ne'
  rw [periodReturn_def, priceOfReturns_succ]
  field_simp [hpos]
  ring

/-! ### Money-market bond and account value dynamics -/

/-- The unit money-market bond price sequence with stage-`k` interest rate `rf k`, defined by
`β(0) = 1` and `β(k + 1) = (1 + rf(k)) β(k)`. -/
def bondPrice (rf : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 + rf k) * bondPrice rf k

@[simp, grind =]
theorem bondPrice_zero (rf : ℕ → ℝ) :
    bondPrice rf 0 = 1 :=
  (rfl)

@[simp, grind =]
theorem bondPrice_succ (rf : ℕ → ℝ) (k : ℕ) :
    bondPrice rf (k + 1) = (1 + rf k) * bondPrice rf k :=
  (rfl)

/-- The money-market bond price is strictly positive whenever `-1 < rf j` for all `j < k`. -/
theorem bondPrice_pos {rf : ℕ → ℝ} {k : ℕ} (hrf : ∀ j < k, -1 < rf j) :
    0 < bondPrice rf k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bondPrice_succ]
    have h1 : 0 < 1 + rf k := by linarith [hrf k (Nat.lt_succ_self k)]
    exact mul_pos h1 (ih fun j hj ↦ hrf j (Nat.lt_succ_of_lt hj))

/-- The discrete-time two-asset account value recursion starting from `v₀` with risky returns `X`,
riskless interest rates `rf`, and risky dollar allocation `u`:
`V(k + 1) = V(k) + u(k) X(k) + (V(k) - u(k)) rf(k)`. -/
def accountValue (v₀ : ℝ) (X rf u : ℕ → ℝ) : ℕ → ℝ
  | 0 => v₀
  | k + 1 =>
    accountValue v₀ X rf u k + u k * X k + (accountValue v₀ X rf u k - u k) * rf k

@[simp, grind =]
theorem accountValue_zero (v₀ : ℝ) (X rf u : ℕ → ℝ) :
    accountValue v₀ X rf u 0 = v₀ :=
  (rfl)

@[simp, grind =]
theorem accountValue_succ (v₀ : ℝ) (X rf u : ℕ → ℝ) (k : ℕ) :
    accountValue v₀ X rf u (k + 1) =
      accountValue v₀ X rf u k + u k * X k + (accountValue v₀ X rf u k - u k) * rf k :=
  (rfl)

/-- Excess-return form of the one-step account value recursion:
`V(k + 1) = V(k) (1 + rf(k)) + u(k) (X(k) - rf(k))`. -/
theorem accountValue_succ_eq_add_mul (v₀ : ℝ) (X rf u : ℕ → ℝ) (k : ℕ) :
    accountValue v₀ X rf u (k + 1) =
      accountValue v₀ X rf u k * (1 + rf k) + u k * (X k - rf k) := by
  rw [accountValue_succ]
  ring

/-- The account value at stage `k` depends only on the returns, interest rates, and allocations
at stages strictly preceding `k`. -/
theorem accountValue_congr {v₀ : ℝ} {X X' rf rf' u u' : ℕ → ℝ} {k : ℕ}
    (hX : ∀ j < k, X j = X' j) (hrf : ∀ j < k, rf j = rf' j) (hu : ∀ j < k, u j = u' j) :
    accountValue v₀ X rf u k = accountValue v₀ X' rf' u' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : ∀ {j}, j < k → j < k + 1 := Nat.lt_succ_of_lt
    rw [accountValue_succ, accountValue_succ,
      ih (fun j hj ↦ hX j (hlt hj)) (fun j hj ↦ hrf j (hlt hj)) (fun j hj ↦ hu j (hlt hj)),
      hX k (Nat.lt_succ_self k), hrf k (Nat.lt_succ_self k), hu k (Nat.lt_succ_self k)]

/-- Positive-homogeneity / scaling invariance of the account value recursion under simultaneous
scaling of initial wealth and dollar allocations by a constant `c`. -/
theorem accountValue_const_mul (c v₀ : ℝ) (X rf u : ℕ → ℝ) (k : ℕ) :
    accountValue (c * v₀) X rf (fun j ↦ c * u j) k = c * accountValue v₀ X rf u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [accountValue_succ, accountValue_succ, ih]
    ring

/-! ### Self-financing bridge to `TauCeti.Finance.IsSelfFinancing` -/

section SelfFinancing

variable {Ω : Type*}

/-- At stage `k`, the share holdings `a k ω = u k ω / S k ω` and
`b k ω = (V k ω - u k ω) / β k ω` cost exactly `V k ω`. -/
theorem accountValue_cost_eq {S rf u : ℕ → Ω → ℝ} {v₀ : Ω → ℝ}
    (hS : ∀ k ω, 0 < S k ω) (hrf : ∀ k ω, -1 < rf k ω) (k : ℕ) (ω : Ω) :
    let V : ℕ → Ω → ℝ := fun j ω' ↦
      accountValue (v₀ ω') (periodReturn (S · ω')) (rf · ω') (u · ω') j
    let β : ℕ → Ω → ℝ := fun j ω' ↦ bondPrice (rf · ω') j
    let a : ℕ → Ω → ℝ := fun j ω' ↦ u j ω' / S j ω'
    let b : ℕ → Ω → ℝ := fun j ω' ↦ (V j ω' - u j ω') / β j ω'
    a k ω * S k ω + b k ω * β k ω = V k ω := by
  intro V β a b
  have hSk : S k ω ≠ 0 := (hS k ω).ne'
  have hβk : β k ω ≠ 0 := (bondPrice_pos fun j _ ↦ hrf j ω).ne'
  dsimp only [a, b]
  rw [div_mul_cancel₀ _ hSk, div_mul_cancel₀ _ hβk]
  ring

/-- One step after stage `k`, the share holdings `a k ω = u k ω / S k ω` and
`b k ω = (V k ω - u k ω) / β k ω` pay off exactly `V (k + 1) ω`. -/
theorem accountValue_payoff_eq {S rf u : ℕ → Ω → ℝ} {v₀ : Ω → ℝ}
    (hS : ∀ k ω, 0 < S k ω) (hrf : ∀ k ω, -1 < rf k ω) (k : ℕ) (ω : Ω) :
    let V : ℕ → Ω → ℝ := fun j ω' ↦
      accountValue (v₀ ω') (periodReturn (S · ω')) (rf · ω') (u · ω') j
    let β : ℕ → Ω → ℝ := fun j ω' ↦ bondPrice (rf · ω') j
    let a : ℕ → Ω → ℝ := fun j ω' ↦ u j ω' / S j ω'
    let b : ℕ → Ω → ℝ := fun j ω' ↦ (V j ω' - u j ω') / β j ω'
    a k ω * S (k + 1) ω + b k ω * β (k + 1) ω = V (k + 1) ω := by
  intro V β a b
  have hSk : S k ω ≠ 0 := (hS k ω).ne'
  have hβk : β k ω ≠ 0 := (bondPrice_pos fun j _ ↦ hrf j ω).ne'
  have hSsucc : S (k + 1) ω = (1 + periodReturn (S · ω) k) * S k ω :=
    (one_add_periodReturn_mul (S := fun j ↦ S j ω) hSk).symm
  have hβsucc : β (k + 1) ω = (1 + rf k ω) * β k ω := bondPrice_succ (rf · ω) k
  dsimp only [a, b]
  rw [hSsucc, hβsucc]
  have h1 : u k ω / S k ω * ((1 + periodReturn (S · ω) k) * S k ω) =
      u k ω * (1 + periodReturn (S · ω) k) := by
    field_simp [hSk]
  have h2 : (V k ω - u k ω) / β k ω * ((1 + rf k ω) * β k ω) =
      (V k ω - u k ω) * (1 + rf k ω) := by
    field_simp [hβk]
  rw [h1, h2]
  dsimp only [V]
  rw [accountValue_succ]
  ring

/-- The discrete-time two-asset portfolio represented by share holdings `a k ω = u k ω / S k ω`
and `b k ω = (V k ω - u k ω) / β k ω` is self-financing in the sense of
`TauCeti.Finance.IsSelfFinancing` over any horizon `N`. -/
theorem isSelfFinancing_accountValue {S rf u : ℕ → Ω → ℝ} {v₀ : Ω → ℝ}
    (hS : ∀ k ω, 0 < S k ω) (hrf : ∀ k ω, -1 < rf k ω) (N : ℕ) :
    let V : ℕ → Ω → ℝ := fun j ω' ↦
      accountValue (v₀ ω') (periodReturn (S · ω')) (rf · ω') (u · ω') j
    let β : ℕ → Ω → ℝ := fun j ω' ↦ bondPrice (rf · ω') j
    let a : ℕ → Ω → ℝ := fun j ω' ↦ u j ω' / S j ω'
    let b : ℕ → Ω → ℝ := fun j ω' ↦ (V j ω' - u j ω') / β j ω'
    TauCeti.Finance.IsSelfFinancing id N a b S β := by
  intro V β a b
  rw [TauCeti.Finance.isSelfFinancing_iff]
  intro k _ ω
  simp only [id_eq]
  rw [accountValue_cost_eq hS hrf (k + 1) ω, accountValue_payoff_eq hS hrf k ω]

end SelfFinancing

/-! ### Running maximum, percentage drawdown, and maximum percentage drawdown -/

/-- The running maximum `V_max(k) = max_{0 ≤ i ≤ k} V(i)` of a sequence `V : ℕ → ℝ` up to stage
`k`. -/
noncomputable def runningMax (V : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one V

/-- Unfolding lemma for `runningMax`. -/
theorem runningMax_def (V : ℕ → ℝ) (k : ℕ) :
    runningMax V k = (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one V :=
  (rfl)

/-- Every value `V i` with `i ≤ k` is bounded above by `runningMax V k`. -/
theorem le_runningMax {V : ℕ → ℝ} {i k : ℕ} (h : i ≤ k) :
    V i ≤ runningMax V k := by
  rw [runningMax_def]
  exact Finset.le_sup' V (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

/-- `runningMax V k ≤ c` if and only if every `V i` with `i ≤ k` satisfies `V i ≤ c`. -/
theorem runningMax_le_iff {V : ℕ → ℝ} {k : ℕ} {c : ℝ} :
    runningMax V k ≤ c ↔ ∀ i ≤ k, V i ≤ c := by
  rw [runningMax_def, Finset.sup'_le_iff]
  constructor
  · intro h i hi
    exact h i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · intro h i hi
    exact h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- The running maximum `runningMax V` is monotonically nondecreasing in the stage index. -/
theorem runningMax_mono (V : ℕ → ℝ) : Monotone (runningMax V) := by
  intro j k hjk
  exact runningMax_le_iff.mpr fun i hi ↦ le_runningMax (hi.trans hjk)

@[simp, grind =]
theorem runningMax_zero (V : ℕ → ℝ) :
    runningMax V 0 = V 0 := by
  simp [runningMax_def]

@[simp, grind =]
theorem runningMax_succ (V : ℕ → ℝ) (k : ℕ) :
    runningMax V (k + 1) = max (runningMax V k) (V (k + 1)) := by
  apply le_antisymm
  · rw [runningMax_le_iff]
    intro i hi
    rcases Nat.le_succ_iff.mp hi with hik | rfl
    · exact (le_runningMax hik).trans (le_max_left _ _)
    · exact le_max_right _ _
  · exact max_le (runningMax_mono V (Nat.le_succ k)) (le_runningMax le_rfl)

/-- If the initial value `V 0` is strictly positive, then `runningMax V k` is strictly positive for
every stage `k`. -/
theorem runningMax_pos {V : ℕ → ℝ} (hV0 : 0 < V 0) (k : ℕ) :
    0 < runningMax V k :=
  hV0.trans_le (le_runningMax (Nat.zero_le k))

/-- `runningMax V k` depends only on the values of `V` on stages `0, …, k`. -/
theorem runningMax_congr {V W : ℕ → ℝ} {k : ℕ} (h : ∀ i ≤ k, V i = W i) :
    runningMax V k = runningMax W k := by
  rw [runningMax_def, runningMax_def]
  refine Finset.sup'_congr _ rfl fun i hi ↦ ?_
  exact h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- Scaling a sequence by a nonnegative constant `c ≥ 0` scales its running maximum by `c`. -/
theorem runningMax_const_mul {V : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    runningMax (fun i ↦ c * V i) k = c * runningMax V k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [runningMax_succ, runningMax_succ, ih, mul_max_of_nonneg _ _ hc]

/-- The percentage drawdown `d(k) = (V_max(k) - V(k)) / V_max(k)` up to stage `k`. -/
noncomputable def percentageDrawdown (V : ℕ → ℝ) (k : ℕ) : ℝ :=
  (runningMax V k - V k) / runningMax V k

/-- Unfolding lemma for `percentageDrawdown`. -/
theorem percentageDrawdown_def (V : ℕ → ℝ) (k : ℕ) :
    percentageDrawdown V k = (runningMax V k - V k) / runningMax V k :=
  (rfl)

/-- At stage `0`, the percentage drawdown vanishes whenever `V 0 ≠ 0`. -/
theorem percentageDrawdown_zero {V : ℕ → ℝ} (hV0 : V 0 ≠ 0) :
    percentageDrawdown V 0 = 0 := by
  rw [percentageDrawdown_def, runningMax_zero, div_eq_iff hV0]
  ring

/-- Expresses `percentageDrawdown V k` as `1 - V k / runningMax V k` whenever `runningMax V k ≠ 0`.
-/
theorem percentageDrawdown_eq_one_sub {V : ℕ → ℝ} {k : ℕ} (hM : runningMax V k ≠ 0) :
    percentageDrawdown V k = 1 - V k / runningMax V k := by
  rw [percentageDrawdown_def, sub_div, div_self hM]

/-- Complement identity `1 - percentageDrawdown V k = V k / runningMax V k` whenever
`runningMax V k ≠ 0`. -/
theorem one_sub_percentageDrawdown {V : ℕ → ℝ} {k : ℕ} (hM : runningMax V k ≠ 0) :
    1 - percentageDrawdown V k = V k / runningMax V k := by
  rw [percentageDrawdown_eq_one_sub hM]
  ring

/-- Recovers the running maximum as `V k / (1 - percentageDrawdown V k)` when both `runningMax V k`
and `V k` are nonzero. -/
theorem runningMax_eq_div_one_sub_percentageDrawdown {V : ℕ → ℝ} {k : ℕ}
    (hM : runningMax V k ≠ 0) (hV : V k ≠ 0) :
    runningMax V k = V k / (1 - percentageDrawdown V k) := by
  rw [one_sub_percentageDrawdown hM, div_div_eq_mul_div, mul_div_cancel_left₀ _ hV]

/-- Whenever `0 < V 0`, the percentage drawdown at every stage is nonnegative. -/
theorem percentageDrawdown_nonneg {V : ℕ → ℝ} (hV0 : 0 < V 0) (k : ℕ) :
    0 ≤ percentageDrawdown V k := by
  rw [percentageDrawdown_def]
  exact div_nonneg (sub_nonneg.mpr (le_runningMax le_rfl)) (runningMax_pos hV0 k).le

/-- Whenever `0 < V 0` and `0 ≤ V k`, the percentage drawdown at stage `k` is at most `1`. -/
theorem percentageDrawdown_le_one {V : ℕ → ℝ} {k : ℕ} (hV0 : 0 < V 0) (hVk : 0 ≤ V k) :
    percentageDrawdown V k ≤ 1 := by
  have hM : 0 < runningMax V k := runningMax_pos hV0 k
  rw [percentageDrawdown_eq_one_sub hM.ne']
  have hdiv : 0 ≤ V k / runningMax V k := div_nonneg hVk hM.le
  linarith

/-- Whenever `0 < V 0` and `0 ≤ V k`, the percentage drawdown lies in `[0, 1]`. -/
theorem percentageDrawdown_mem_Icc {V : ℕ → ℝ} {k : ℕ} (hV0 : 0 < V 0) (hVk : 0 ≤ V k) :
    percentageDrawdown V k ∈ Set.Icc 0 1 :=
  ⟨percentageDrawdown_nonneg hV0 k, percentageDrawdown_le_one hV0 hVk⟩

/-- A strict drawdown bound `percentageDrawdown V k < 1` with `0 < V 0` implies strict positivity
`0 < V k`. -/
theorem pos_of_percentageDrawdown_lt_one {V : ℕ → ℝ} {k : ℕ} (hV0 : 0 < V 0)
    (hd : percentageDrawdown V k < 1) : 0 < V k := by
  have hM : 0 < runningMax V k := runningMax_pos hV0 k
  rw [percentageDrawdown_eq_one_sub hM.ne'] at hd
  have hdiv : 0 < V k / runningMax V k := by linarith
  exact (div_pos_iff_of_pos_right hM).mp hdiv

/-- Any drawdown bound `percentageDrawdown V k ≤ dmax` with `dmax < 1` and `0 < V 0` ensures
`percentageDrawdown V k ∈ [0, 1]`. -/
theorem percentageDrawdown_mem_Icc_of_le {V : ℕ → ℝ} {k : ℕ} {dmax : ℝ} (hV0 : 0 < V 0)
    (hdmax : dmax < 1) (hd : percentageDrawdown V k ≤ dmax) :
    percentageDrawdown V k ∈ Set.Icc 0 1 :=
  ⟨percentageDrawdown_nonneg hV0 k, hd.trans hdmax.le⟩

/-- Equivalence between `percentageDrawdown V k ≤ dmax` and the wealth floor
`(1 - dmax) * runningMax V k ≤ V k` whenever `0 < runningMax V k`. -/
theorem percentageDrawdown_le_iff {V : ℕ → ℝ} {k : ℕ} {dmax : ℝ} (hM : 0 < runningMax V k) :
    percentageDrawdown V k ≤ dmax ↔ (1 - dmax) * runningMax V k ≤ V k := by
  rw [percentageDrawdown_def, div_le_iff₀ hM]
  constructor <;> intro h <;> linarith

/-- One-step drawdown criterion: when `0 < runningMax V k` and `0 ≤ dmax`, the next-stage
drawdown satisfies `percentageDrawdown V (k + 1) ≤ dmax` if and only if
`(1 - dmax) * runningMax V k ≤ V (k + 1)`. -/
theorem percentageDrawdown_succ_le_iff {V : ℕ → ℝ} {k : ℕ} {dmax : ℝ} (hM : 0 < runningMax V k)
    (hdmax : 0 ≤ dmax) :
    percentageDrawdown V (k + 1) ≤ dmax ↔ (1 - dmax) * runningMax V k ≤ V (k + 1) := by
  have hMsucc : 0 < runningMax V (k + 1) := hM.trans_le (runningMax_mono V (Nat.le_succ k))
  rw [percentageDrawdown_le_iff hMsucc, runningMax_succ]
  constructor
  · intro h
    by_cases hle : V (k + 1) ≤ runningMax V k
    · rwa [max_eq_left hle] at h
    · push Not at hle
      have h1 : (1 - dmax) * runningMax V k ≤ runningMax V k := by nlinarith
      exact h1.trans hle.le
  · intro h
    by_cases hle : V (k + 1) ≤ runningMax V k
    · rwa [max_eq_left hle]
    · push Not at hle
      rw [max_eq_right hle.le]
      have hVpos : 0 < V (k + 1) := hM.trans hle
      nlinarith

/-- `percentageDrawdown V k` depends only on the values of `V` on stages `0, …, k`. -/
theorem percentageDrawdown_congr {V W : ℕ → ℝ} {k : ℕ} (h : ∀ i ≤ k, V i = W i) :
    percentageDrawdown V k = percentageDrawdown W k := by
  rw [percentageDrawdown_def, percentageDrawdown_def, runningMax_congr h, h k le_rfl]

/-- Positive scaling of the wealth trajectory leaves `percentageDrawdown` invariant. -/
theorem percentageDrawdown_const_mul {V : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (k : ℕ) :
    percentageDrawdown (fun i ↦ c * V i) k = percentageDrawdown V k := by
  rw [percentageDrawdown_def, percentageDrawdown_def, runningMax_const_mul hc.le, ← mul_sub,
    mul_div_mul_left _ _ hc.ne']

/-- The maximum percentage drawdown `d* = max_{0 ≤ k ≤ N} d(k)` over stages `0, …, N`. -/
noncomputable def maxPercentageDrawdown (V : ℕ → ℝ) (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (percentageDrawdown V)

/-- Unfolding lemma for `maxPercentageDrawdown`. -/
theorem maxPercentageDrawdown_def (V : ℕ → ℝ) (N : ℕ) :
    maxPercentageDrawdown V N =
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (percentageDrawdown V) :=
  (rfl)

/-- Every stage-`k` percentage drawdown with `k ≤ N` is bounded above by
`maxPercentageDrawdown V N`. -/
theorem percentageDrawdown_le_maxPercentageDrawdown {V : ℕ → ℝ} {k N : ℕ} (h : k ≤ N) :
    percentageDrawdown V k ≤ maxPercentageDrawdown V N := by
  rw [maxPercentageDrawdown_def]
  exact Finset.le_sup' (percentageDrawdown V) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

/-- `maxPercentageDrawdown V N ≤ c` if and only if every `k ≤ N` satisfies
`percentageDrawdown V k ≤ c`. -/
theorem maxPercentageDrawdown_le_iff {V : ℕ → ℝ} {N : ℕ} {c : ℝ} :
    maxPercentageDrawdown V N ≤ c ↔ ∀ k ≤ N, percentageDrawdown V k ≤ c := by
  rw [maxPercentageDrawdown_def, Finset.sup'_le_iff]
  constructor
  · intro h k hk
    exact h k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · intro h k hk
    exact h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

@[simp, grind =]
theorem maxPercentageDrawdown_zero (V : ℕ → ℝ) :
    maxPercentageDrawdown V 0 = percentageDrawdown V 0 := by
  simp [maxPercentageDrawdown_def]

@[simp, grind =]
theorem maxPercentageDrawdown_succ (V : ℕ → ℝ) (N : ℕ) :
    maxPercentageDrawdown V (N + 1) =
      max (maxPercentageDrawdown V N) (percentageDrawdown V (N + 1)) := by
  apply le_antisymm
  · rw [maxPercentageDrawdown_le_iff]
    intro k hk
    rcases Nat.le_succ_iff.mp hk with hkN | rfl
    · exact (percentageDrawdown_le_maxPercentageDrawdown hkN).trans (le_max_left _ _)
    · exact le_max_right _ _
  · exact max_le
      (maxPercentageDrawdown_le_iff.mpr fun k hk ↦
        percentageDrawdown_le_maxPercentageDrawdown (hk.trans (Nat.le_succ N)))
      (percentageDrawdown_le_maxPercentageDrawdown le_rfl)

/-- Whenever `0 < V 0`, the maximum percentage drawdown over any horizon `N` is nonnegative. -/
theorem maxPercentageDrawdown_nonneg {V : ℕ → ℝ} (hV0 : 0 < V 0) (N : ℕ) :
    0 ≤ maxPercentageDrawdown V N :=
  (percentageDrawdown_nonneg hV0 0).trans
    (percentageDrawdown_le_maxPercentageDrawdown (Nat.zero_le N))

/-- Positive scaling of the wealth trajectory leaves `maxPercentageDrawdown` invariant. -/
theorem maxPercentageDrawdown_const_mul {V : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (N : ℕ) :
    maxPercentageDrawdown (fun i ↦ c * V i) N = maxPercentageDrawdown V N := by
  rw [maxPercentageDrawdown_def, maxPercentageDrawdown_def]
  refine Finset.sup'_congr _ rfl fun k _ ↦ ?_
  exact percentageDrawdown_const_mul hc k

/-! ### Drawdown modulator function -/

/-- The drawdown modulator `(dmax - d) / (1 - d)` measuring remaining drawdown headroom relative
to `1 - d`. -/
noncomputable def drawdownModulator (dmax d : ℝ) : ℝ :=
  (dmax - d) / (1 - d)

/-- Unfolding lemma for `drawdownModulator`. -/
theorem drawdownModulator_def (dmax d : ℝ) :
    drawdownModulator dmax d = (dmax - d) / (1 - d) :=
  (rfl)

@[simp, grind =]
theorem drawdownModulator_zero (dmax : ℝ) :
    drawdownModulator dmax 0 = dmax := by
  simp [drawdownModulator_def]

/-- When the current drawdown reaches `dmax ≠ 1`, the modulator vanishes. -/
theorem drawdownModulator_self {dmax : ℝ} (h : dmax ≠ 1) :
    drawdownModulator dmax dmax = 0 := by
  have h1 : 1 - dmax ≠ 0 := sub_ne_zero.mpr h.symm
  rw [drawdownModulator_def, div_eq_iff h1]
  ring

/-- The drawdown modulator is nonnegative whenever `d ≤ dmax` and `d < 1`. -/
theorem drawdownModulator_nonneg {dmax d : ℝ} (hd : d ≤ dmax) (hd1 : d < 1) :
    0 ≤ drawdownModulator dmax d := by
  rw [drawdownModulator_def]
  exact div_nonneg (sub_nonneg.mpr hd) (sub_pos.mpr hd1).le

/-- The drawdown modulator is bounded above by `dmax` whenever `0 ≤ d < 1` and `dmax ≤ 1`. -/
theorem drawdownModulator_le_self {dmax d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hdmax : dmax ≤ 1) :
    drawdownModulator dmax d ≤ dmax := by
  rw [drawdownModulator_def, div_le_iff₀ (sub_pos.mpr hd1)]
  nlinarith

/-- The drawdown modulator is strictly less than `1` whenever `dmax < 1` and `d < 1`. -/
theorem drawdownModulator_lt_one {dmax d : ℝ} (hdmax : dmax < 1) (hd1 : d < 1) :
    drawdownModulator dmax d < 1 := by
  rw [drawdownModulator_def, div_lt_one (sub_pos.mpr hd1)]
  linarith

/-- Complement identity `1 - drawdownModulator dmax d = (1 - dmax) / (1 - d)` for `d ≠ 1`. -/
theorem one_sub_drawdownModulator {dmax d : ℝ} (hd1 : d ≠ 1) :
    1 - drawdownModulator dmax d = (1 - dmax) / (1 - d) := by
  have h1d : 1 - d ≠ 0 := sub_ne_zero.mpr hd1.symm
  rw [drawdownModulator_def]
  field_simp [h1d]
  ring

/-- Key wealth-floor identity linking `drawdownModulator` and `percentageDrawdown`:
`(1 - M(k)) V(k) = (1 - dmax) V_max(k)` whenever `0 < runningMax V k` and
`percentageDrawdown V k < 1`. -/
theorem one_sub_drawdownModulator_mul_eq {V : ℕ → ℝ} {k : ℕ} {dmax : ℝ}
    (hM : 0 < runningMax V k) (hd1 : percentageDrawdown V k < 1) :
    (1 - drawdownModulator dmax (percentageDrawdown V k)) * V k =
      (1 - dmax) * runningMax V k := by
  have h1d : 1 - percentageDrawdown V k ≠ 0 := sub_ne_zero.mpr hd1.ne'
  rw [one_sub_drawdownModulator hd1.ne, one_sub_percentageDrawdown hM.ne']
  have hV : V k ≠ 0 := by
    intro hVk
    have hdiv : 1 - percentageDrawdown V k = 0 := by
      rw [one_sub_percentageDrawdown hM.ne', hVk, zero_div]
    exact h1d hdiv
  field_simp [hM.ne', hV]

/-! ### Causal (non-anticipative) policies -/

/-- A path-dependent policy `u : ℕ → (ℕ → ℝ) → ℝ` is **causal** (non-anticipative) if its action
at stage `k` depends only on the realized returns at stages strictly preceding `k`. -/
def IsCausalPolicy (u : ℕ → (ℕ → ℝ) → ℝ) : Prop :=
  ∀ (k : ℕ) (X Y : ℕ → ℝ), (∀ j < k, X j = Y j) → u k X = u k Y

@[simp, grind =]
theorem isCausalPolicy_iff (u : ℕ → (ℕ → ℝ) → ℝ) :
    IsCausalPolicy u ↔ ∀ (k : ℕ) (X Y : ℕ → ℝ), (∀ j < k, X j = Y j) → u k X = u k Y :=
  Iff.rfl

/-- Any deterministic path-independent schedule `f : ℕ → ℝ` defines a causal policy. -/
theorem isCausalPolicy_const_path (f : ℕ → ℝ) :
    IsCausalPolicy (fun k _ ↦ f k) :=
  fun _ _ _ _ ↦ rfl

/-- Under causal interest-rate and allocation policies, the stage-`k` account value depends only
on the return path at stages strictly preceding `k`. -/
theorem accountValue_causal_congr {v₀ : ℝ} {rf u : ℕ → (ℕ → ℝ) → ℝ} {X Y : ℕ → ℝ} {k : ℕ}
    (hu : IsCausalPolicy u) (hrf : IsCausalPolicy rf) (hXY : ∀ j < k, X j = Y j) :
    accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X) k =
      accountValue v₀ Y (fun j ↦ rf j Y) (fun j ↦ u j Y) k := by
  refine accountValue_congr hXY ?_ ?_
  · intro j hj
    exact hrf j X Y fun i hi ↦ hXY i (hi.trans hj)
  · intro j hj
    exact hu j X Y fun i hi ↦ hXY i (hi.trans hj)

/-- Under causal interest-rate and allocation policies, the running maximum up to stage `k`
depends only on the return path at stages strictly preceding `k`. -/
theorem runningMax_accountValue_causal_congr {v₀ : ℝ} {rf u : ℕ → (ℕ → ℝ) → ℝ} {X Y : ℕ → ℝ}
    {k : ℕ} (hu : IsCausalPolicy u) (hrf : IsCausalPolicy rf) (hXY : ∀ j < k, X j = Y j) :
    runningMax (accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X)) k =
      runningMax (accountValue v₀ Y (fun j ↦ rf j Y) (fun j ↦ u j Y)) k := by
  refine runningMax_congr fun i hi ↦ ?_
  exact accountValue_causal_congr hu hrf fun j hj ↦ hXY j (lt_of_lt_of_le hj hi)

/-- Under causal interest-rate and allocation policies, the percentage drawdown at stage `k`
depends only on the return path at stages strictly preceding `k`. -/
theorem percentageDrawdown_accountValue_causal_congr {v₀ : ℝ} {rf u : ℕ → (ℕ → ℝ) → ℝ}
    {X Y : ℕ → ℝ} {k : ℕ} (hu : IsCausalPolicy u) (hrf : IsCausalPolicy rf)
    (hXY : ∀ j < k, X j = Y j) :
    percentageDrawdown (accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X)) k =
      percentageDrawdown (accountValue v₀ Y (fun j ↦ rf j Y) (fun j ↦ u j Y)) k := by
  refine percentageDrawdown_congr fun i hi ↦ ?_
  exact accountValue_causal_congr hu hrf fun j hj ↦ hXY j (lt_of_lt_of_le hj hi)

/-! ### Unleveraged positivity and leveraged drawdown counterexample -/

/-- Under strictly positive initial wealth `0 < v₀`, gross returns exceeding `-1` (`-1 < X j` and
`-1 < rf j`), and unleveraged long-only allocations `u j ∈ [0, V(j)]` for all `j < k`, the account
value `accountValue v₀ X rf u k` remains strictly positive. -/
theorem accountValue_pos_of_mem_Icc {v₀ : ℝ} {X rf u : ℕ → ℝ} {k : ℕ}
    (hv₀ : 0 < v₀) (hX : ∀ j < k, -1 < X j) (hrf : ∀ j < k, -1 < rf j)
    (hu : ∀ j < k, u j ∈ Set.Icc 0 (accountValue v₀ X rf u j)) :
    0 < accountValue v₀ X rf u k := by
  induction k with
  | zero => simpa using hv₀
  | succ k ih =>
    have hlt : ∀ {j}, j < k → j < k + 1 := Nat.lt_succ_of_lt
    have hVk : 0 < accountValue v₀ X rf u k :=
      ih (fun j hj ↦ hX j (hlt hj)) (fun j hj ↦ hrf j (hlt hj)) (fun j hj ↦ hu j (hlt hj))
    have hk : k < k + 1 := Nat.lt_succ_self k
    have h1X : 0 < 1 + X k := by linarith [hX k hk]
    have h1rf : 0 < 1 + rf k := by linarith [hrf k hk]
    have huk : u k ∈ Set.Icc 0 (accountValue v₀ X rf u k) := hu k hk
    have hid : accountValue v₀ X rf u (k + 1) =
        u k * (1 + X k) + (accountValue v₀ X rf u k - u k) * (1 + rf k) := by
      rw [accountValue_succ]
      ring
    rw [hid]
    rcases eq_or_lt_of_le huk.1 with hu0 | hupos
    · rw [← hu0, zero_mul, zero_add, sub_zero]
      exact mul_pos hVk h1rf
    · exact add_pos_of_pos_of_nonneg (mul_pos hupos h1X)
        (mul_nonneg (sub_nonneg.mpr huk.2) h1rf.le)

/-- Under strictly positive initial wealth `0 < v₀`, gross returns exceeding `-1` (`-1 < X j` and
`-1 < rf j`), and unleveraged long-only allocations `u j ∈ [0, V(j)]` for all `j < k`, the
percentage drawdown `percentageDrawdown (accountValue v₀ X rf u) k` lies in `[0, 1]`. -/
theorem percentageDrawdown_mem_Icc_of_mem_Icc {v₀ : ℝ} {X rf u : ℕ → ℝ} {k : ℕ}
    (hv₀ : 0 < v₀) (hX : ∀ j < k, -1 < X j) (hrf : ∀ j < k, -1 < rf j)
    (hu : ∀ j < k, u j ∈ Set.Icc 0 (accountValue v₀ X rf u j)) :
    percentageDrawdown (accountValue v₀ X rf u) k ∈ Set.Icc 0 1 :=
  percentageDrawdown_mem_Icc (by simpa using hv₀)
    (accountValue_pos_of_mem_Icc hv₀ hX hrf hu).le

/-- Under unconstrained leveraged allocations, a causal policy on bounded returns
`-1 < Xmin < 0 < Xmax` and risk-free rates `rf k ∈ [0, Xmax]` starting from `0 < v₀` can drive
`accountValue v₀ X rf u 1 < 0`, yielding `1 < percentageDrawdown (accountValue v₀ X rf u) 1` and
showing the necessity of the nonnegativity hypothesis `0 ≤ V k` in
`percentageDrawdown_mem_Icc`. -/
theorem exists_leveraged_accountValue_drawdown_gt_one :
    ∃ (v₀ Xmin Xmax : ℝ) (X rf u : ℕ → ℝ),
      0 < v₀ ∧ -1 < Xmin ∧ Xmin < 0 ∧ 0 < Xmax ∧
      (∀ k, X k ∈ Set.Icc Xmin Xmax) ∧
      (∀ k, rf k ∈ Set.Icc 0 Xmax) ∧
      IsCausalPolicy (fun k _ ↦ u k) ∧
      accountValue v₀ X rf u 1 < 0 ∧
      1 < percentageDrawdown (accountValue v₀ X rf u) 1 := by
  let X : ℕ → ℝ := fun _ ↦ -1 / 2
  let rf : ℕ → ℝ := fun _ ↦ 1 / 10
  let u : ℕ → ℝ := fun _ ↦ 4
  refine ⟨1, -1 / 2, 1 / 2, X, rf, u,
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ ⟨by norm_num [X], by norm_num [X]⟩,
    fun _ ↦ ⟨by norm_num [rf], by norm_num [rf]⟩,
    isCausalPolicy_const_path u, ?_, ?_⟩
  · rw [accountValue_succ, accountValue_zero]
    norm_num [X, rf, u]
  · have hV0 : accountValue 1 X rf u 0 = 1 := accountValue_zero 1 X rf u
    have hV1 : accountValue 1 X rf u 1 = -13 / 10 := by
      rw [accountValue_succ, accountValue_zero]
      norm_num [X, rf, u]
    have hrm1 : runningMax (accountValue 1 X rf u) 1 = 1 := by
      rw [runningMax_succ, runningMax_zero, hV0, hV1]
      norm_num
    rw [percentageDrawdown_def, hrm1, hV1]
    norm_num

end Papers.arxiv_2303_02613
