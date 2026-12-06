module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chung-Han Hsieh, "On Data-Driven Drawdown Control with Restart Mechanism in Trading",
arXiv:2303.02613 (v1, submitted 2023-03-05; DOI: 10.1016/j.ifacol.2023.10.219),
https://arxiv.org/abs/2303.02613. Original paper copyright (c) 2023 Chung-Han Hsieh, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2303_02613.DrawdownModulation

/-!
# Drawdown Modulation Feedback Policy and Maximum Drawdown Protection

Formalization of the drawdown modulation linear time-varying feedback controller, stage-wise and
uniform feasible gain sets, maximum percentage drawdown protection, buy-and-hold specialization,
and endpoint/non-degenerate witnesses from Section 3.1 of Chung-Han Hsieh,
*On Data-Driven Drawdown Control with Restart Mechanism in Trading* (`arXiv:2303.02613v1`).

## Main declarations

- **Drawdown modulation feedback policy and feasible gain sets**:
  - `Papers.arxiv_2303_02613.modulationState`,
    `Papers.arxiv_2303_02613.modulationValue`,
    `Papers.arxiv_2303_02613.modulationPolicy`,
    `Papers.arxiv_2303_02613.modulationState_snd_eq_runningMax`,
    `Papers.arxiv_2303_02613.modulationValue_eq_accountValue`,
    `Papers.arxiv_2303_02613.modulationValue_succ_eq_mul`,
    `Papers.arxiv_2303_02613.modulationValue_eq_mul_prod`,
    `Papers.arxiv_2303_02613.isCausalPolicy_modulationPolicy`,
    `Papers.arxiv_2303_02613.modulationValue_const_mul`,
    `Papers.arxiv_2303_02613.modulationValue_eq_mul_one`,
    `Papers.arxiv_2303_02613.percentageDrawdown_modulationValue_eq_one`.
  - `Papers.arxiv_2303_02613.feasibleGainSetAt`,
    `Papers.arxiv_2303_02613.feasibleGainSet`,
    `Papers.arxiv_2303_02613.feasibleGainSet_subset_feasibleGainSetAt`.
- **Maximum drawdown protection, buy-and-hold case, counterexample, and witness**:
  - `Papers.arxiv_2303_02613.modulationPolicy_satisfies_bounds_of_timeVarying`,
    `Papers.arxiv_2303_02613.modulationPolicy_satisfies_bounds_of_mem_feasibleGainSetAt`,
    `Papers.arxiv_2303_02613.maxPercentageDrawdown_modulationValue_le_of_timeVarying_bounds`,
    `Papers.arxiv_2303_02613.maxPercentageDrawdown_modulationValue_le_of_timeVarying`,
    `Papers.arxiv_2303_02613.maxPercentageDrawdown_modulationValue_le`,
    `Papers.arxiv_2303_02613.maxPercentageDrawdown_modulationValue_le_const_rf`,
    `Papers.arxiv_2303_02613.ae_maxPercentageDrawdown_modulationValue_le`.
  - `Papers.arxiv_2303_02613.accountValue_buyAndHold`,
    `Papers.arxiv_2303_02613.accountValue_buyAndHold_eq_priceOfReturns`,
    `Papers.arxiv_2303_02613.accountValue_buyAndHold_price_ratio`.
  - `Papers.arxiv_2303_02613.exists_counterexample_paper_gamma_lower_endpoint`,
    `Papers.arxiv_2303_02613.exists_nontrivial_drawdown_modulation_witness`.

## Source correspondence

- Section 3.1, Eq. (1) (`IFAC_drawdown_restart_submitted_ver.tex:318-325`): `modulationState`,
  `modulationValue`, `modulationPolicy`, `modulationValue_eq_accountValue`,
  `modulationValue_succ_eq_mul`, `feasibleGainSetAt`, `feasibleGainSet`,
  `exists_counterexample_paper_gamma_lower_endpoint`.
- Section 3.1, Remark 3.1 and Corollary 3.1 (`IFAC_drawdown_restart_submitted_ver.tex:328-344`):
  `modulationPolicy_satisfies_bounds_of_timeVarying`,
  `modulationPolicy_satisfies_bounds_of_mem_feasibleGainSetAt`,
  `maxPercentageDrawdown_modulationValue_le_of_timeVarying_bounds`,
  `maxPercentageDrawdown_modulationValue_le_of_timeVarying`,
  `maxPercentageDrawdown_modulationValue_le`,
  `maxPercentageDrawdown_modulationValue_le_const_rf`,
  `ae_maxPercentageDrawdown_modulationValue_le`, `accountValue_buyAndHold`.

## Formalization Notes

- **Lower endpoint of the feasible gain set $\Gamma$ for time-varying $r_f(k)$
  (`arXiv:2303.02613v1`, Section 3.1)**: Section 3.1 defines
  $\Gamma := [-1 / (X_{\max} - \max_k r_f(k)),\, 1 / (|X_{\min}| + \max_k r_f(k))]$. Because
  $r \mapsto -1 / (X_{\max} - r)$ is decreasing on $[0, X_{\max})$, a time-varying interest rate
  requires $\min_k r_f(k)$ rather than $\max_k r_f(k)$ in the lower endpoint so that
  $-1 / (X_{\max} - r_f(k)) \le \gamma$ holds at every stage $k$. Here `feasibleGainSet` uses
  $[-1 / (X_{\max} - r_f^{\min}),\, 1 / (|X_{\min}| + r_f^{\max})]$ (which coincides with the
  paper's formula when $r_f$ is constant, as in Section 4),
  `maxPercentageDrawdown_modulationValue_le` and
  `maxPercentageDrawdown_modulationValue_le_const_rf` prove drawdown protection, and
  `exists_counterexample_paper_gamma_lower_endpoint` records a strictly positive time-varying
  interest-rate schedule where the literal $\max_k r_f(k)$ lower endpoint violates both the
  drawdown modulation bound and $d^* \le d_{\max}$.
-/

public section

namespace Papers.arxiv_2303_02613

/-! ### Drawdown modulation feedback policy and feasible gain sets -/

/-- Coupled state `(V(k), V_max(k))` for the drawdown modulation feedback policy starting from
initial wealth `v₀`, drawdown limit `dmax`, return path `X`, interest rate schedule `rf`, and
stage-dependent gain sequence `γ`. -/
noncomputable def modulationState (v₀ dmax : ℝ) (X rf γ : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (v₀, v₀)
  | k + 1 =>
    let (v, m) := modulationState v₀ dmax X rf γ k
    let d := (m - v) / m
    let u := γ k * drawdownModulator dmax d * v
    let v' := v + u * X k + (v - u) * rf k
    (v', max m v')

@[simp, grind =]
theorem modulationState_zero (v₀ dmax : ℝ) (X rf γ : ℕ → ℝ) :
    modulationState v₀ dmax X rf γ 0 = (v₀, v₀) :=
  (rfl)

/-- Recursive unfolding of `modulationState` at stage `k + 1`. -/
theorem modulationState_succ (v₀ dmax : ℝ) (X rf γ : ℕ → ℝ) (k : ℕ) :
    modulationState v₀ dmax X rf γ (k + 1) =
      let (v, m) := modulationState v₀ dmax X rf γ k
      let d := (m - v) / m
      let u := γ k * drawdownModulator dmax d * v
      let v' := v + u * X k + (v - u) * rf k
      (v', max m v') :=
  (rfl)

/-- Account value sequence `V(k)` generated by the drawdown modulation feedback policy. -/
noncomputable def modulationValue (v₀ dmax : ℝ) (X rf γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (modulationState v₀ dmax X rf γ k).1

/-- Unfolding lemma for `modulationValue`. -/
theorem modulationValue_def (v₀ dmax : ℝ) (X rf γ : ℕ → ℝ) (k : ℕ) :
    modulationValue v₀ dmax X rf γ k = (modulationState v₀ dmax X rf γ k).1 :=
  (rfl)

@[simp, grind =]
theorem modulationValue_zero (v₀ dmax : ℝ) (X rf γ : ℕ → ℝ) :
    modulationValue v₀ dmax X rf γ 0 = v₀ :=
  (rfl)

/-- Risky dollar allocation `u(k) = γ(k) M(k) V(k)` of the drawdown modulation feedback policy at
stage `k`. -/
noncomputable def modulationPolicy (v₀ dmax : ℝ) (X rf γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  γ k * drawdownModulator dmax (percentageDrawdown (modulationValue v₀ dmax X rf γ) k) *
    modulationValue v₀ dmax X rf γ k

/-- Unfolding lemma for `modulationPolicy`. -/
theorem modulationPolicy_def (v₀ dmax : ℝ) (X rf γ : ℕ → ℝ) (k : ℕ) :
    modulationPolicy v₀ dmax X rf γ k =
      γ k * drawdownModulator dmax (percentageDrawdown (modulationValue v₀ dmax X rf γ) k) *
        modulationValue v₀ dmax X rf γ k :=
  (rfl)

/-- The second coordinate of `modulationState` tracks the running maximum of `modulationValue`. -/
theorem modulationState_snd_eq_runningMax (v₀ dmax : ℝ) (X rf γ : ℕ → ℝ) (k : ℕ) :
    (modulationState v₀ dmax X rf γ k).2 = runningMax (modulationValue v₀ dmax X rf γ) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [runningMax_succ, ← ih, modulationValue_def, modulationState_succ]

/-- One-step account value recursion for `modulationValue` in terms of `modulationPolicy`. -/
theorem modulationValue_succ (v₀ dmax : ℝ) (X rf γ : ℕ → ℝ) (k : ℕ) :
    modulationValue v₀ dmax X rf γ (k + 1) =
      modulationValue v₀ dmax X rf γ k + modulationPolicy v₀ dmax X rf γ k * X k +
        (modulationValue v₀ dmax X rf γ k - modulationPolicy v₀ dmax X rf γ k) * rf k := by
  rw [modulationValue_def, modulationState_succ]
  dsimp only
  rw [modulationState_snd_eq_runningMax, ← modulationValue_def, ← percentageDrawdown_def,
    ← modulationPolicy_def]

/-- `modulationValue` agrees at every stage with `accountValue` driven by `modulationPolicy`. -/
theorem modulationValue_eq_accountValue (v₀ dmax : ℝ) (X rf γ : ℕ → ℝ) (k : ℕ) :
    modulationValue v₀ dmax X rf γ k =
      accountValue v₀ X rf (modulationPolicy v₀ dmax X rf γ) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [modulationValue_succ, accountValue_succ, ih]

/-- Multiplicative one-step evolution of the drawdown modulation account value:
`V(k + 1) = (1 + rf(k) + γ(k) M(k) (X(k) - rf(k))) V(k)`. -/
theorem modulationValue_succ_eq_mul (v₀ dmax : ℝ) (X rf γ : ℕ → ℝ) (k : ℕ) :
    modulationValue v₀ dmax X rf γ (k + 1) =
      (1 + rf k +
        γ k * drawdownModulator dmax (percentageDrawdown (modulationValue v₀ dmax X rf γ) k) *
          (X k - rf k)) *
        modulationValue v₀ dmax X rf γ k := by
  rw [modulationValue_succ, modulationPolicy_def]
  ring

/-- Closed-form product representation of `modulationValue` over stages `0, …, k - 1`. -/
theorem modulationValue_eq_mul_prod (v₀ dmax : ℝ) (X rf γ : ℕ → ℝ) (k : ℕ) :
    modulationValue v₀ dmax X rf γ k =
      v₀ * ∏ j ∈ Finset.range k,
        (1 + rf j +
          γ j * drawdownModulator dmax (percentageDrawdown (modulationValue v₀ dmax X rf γ) j) *
            (X j - rf j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [modulationValue_succ_eq_mul, ih, Finset.prod_range_succ]
    ring

/-- The coupled state `modulationState` at stage `k` depends only on `X`, `rf`, and `γ` at stages
strictly preceding `k`. -/
theorem modulationState_congr {v₀ dmax : ℝ} {X Y rf rf' γ γ' : ℕ → ℝ} {k : ℕ}
    (hX : ∀ j < k, X j = Y j) (hrf : ∀ j < k, rf j = rf' j) (hγ : ∀ j < k, γ j = γ' j) :
    modulationState v₀ dmax X rf γ k = modulationState v₀ dmax Y rf' γ' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : ∀ {j}, j < k → j < k + 1 := Nat.lt_succ_of_lt
    rw [modulationState_succ, modulationState_succ,
      ih (fun j hj ↦ hX j (hlt hj)) (fun j hj ↦ hrf j (hlt hj)) (fun j hj ↦ hγ j (hlt hj)),
      hX k (Nat.lt_succ_self k), hrf k (Nat.lt_succ_self k), hγ k (Nat.lt_succ_self k)]

/-- `modulationValue` at stage `k` depends only on `X`, `rf`, and `γ` at stages strictly preceding
`k`. -/
theorem modulationValue_congr {v₀ dmax : ℝ} {X Y rf rf' γ γ' : ℕ → ℝ} {k : ℕ}
    (hX : ∀ j < k, X j = Y j) (hrf : ∀ j < k, rf j = rf' j) (hγ : ∀ j < k, γ j = γ' j) :
    modulationValue v₀ dmax X rf γ k = modulationValue v₀ dmax Y rf' γ' k := by
  rw [modulationValue_def, modulationValue_def, modulationState_congr hX hrf hγ]

/-- For fixed interest-rate and gain schedules `rf` and `γ`, the drawdown modulation feedback
policy is causal (non-anticipative). -/
theorem isCausalPolicy_modulationPolicy (v₀ dmax : ℝ) (rf γ : ℕ → ℝ) :
    IsCausalPolicy (fun k X ↦ modulationPolicy v₀ dmax X rf γ k) := by
  rw [isCausalPolicy_iff]
  intro k X Y hXY
  have hV : modulationValue v₀ dmax X rf γ k = modulationValue v₀ dmax Y rf γ k :=
    modulationValue_congr hXY (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hd : percentageDrawdown (modulationValue v₀ dmax X rf γ) k =
      percentageDrawdown (modulationValue v₀ dmax Y rf γ) k := by
    refine percentageDrawdown_congr fun i hi ↦ ?_
    exact modulationValue_congr (fun j hj ↦ hXY j (lt_of_lt_of_le hj hi))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [modulationPolicy_def, modulationPolicy_def, hV, hd]

private lemma modulationState_const_mul {c : ℝ} (hc : 0 < c) (v₀ dmax : ℝ) (X rf γ : ℕ → ℝ)
    (k : ℕ) :
    modulationState (c * v₀) dmax X rf γ k =
      (c * (modulationState v₀ dmax X rf γ k).1, c * (modulationState v₀ dmax X rf γ k).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [modulationState_succ, ih, modulationState_succ]
    dsimp only
    set v : ℝ := (modulationState v₀ dmax X rf γ k).1
    set m : ℝ := (modulationState v₀ dmax X rf γ k).2
    have hd : (c * m - c * v) / (c * m) = (m - v) / m := by
      rw [← mul_sub, mul_div_mul_left _ _ hc.ne']
    rw [hd]
    have hv : c * v + γ k * drawdownModulator dmax ((m - v) / m) * (c * v) * X k +
        (c * v - γ k * drawdownModulator dmax ((m - v) / m) * (c * v)) * rf k =
        c * (v + γ k * drawdownModulator dmax ((m - v) / m) * v * X k +
          (v - γ k * drawdownModulator dmax ((m - v) / m) * v) * rf k) := by
      ring
    rw [hv, mul_max_of_nonneg _ _ hc.le]

/-- Positive homogeneity of `modulationValue` under positive scaling of the initial account
value. -/
theorem modulationValue_const_mul {c : ℝ} (hc : 0 < c) (v₀ dmax : ℝ) (X rf γ : ℕ → ℝ) (k : ℕ) :
    modulationValue (c * v₀) dmax X rf γ k = c * modulationValue v₀ dmax X rf γ k := by
  rw [modulationValue_def, modulationValue_def, modulationState_const_mul hc]

/-- For strictly positive initial wealth `v₀`, the drawdown modulation account value equals `v₀`
times the unit-wealth trajectory `modulationValue 1 dmax X rf γ`. -/
theorem modulationValue_eq_mul_one {v₀ : ℝ} (hv₀ : 0 < v₀) (dmax : ℝ) (X rf γ : ℕ → ℝ) (k : ℕ) :
    modulationValue v₀ dmax X rf γ k = v₀ * modulationValue 1 dmax X rf γ k := by
  simpa using modulationValue_const_mul hv₀ 1 dmax X rf γ k

/-- For strictly positive initial wealth `v₀`, the percentage drawdown of the drawdown modulation
trajectory is independent of `v₀`. -/
theorem percentageDrawdown_modulationValue_eq_one {v₀ : ℝ} (hv₀ : 0 < v₀) (dmax : ℝ)
    (X rf γ : ℕ → ℝ) (k : ℕ) :
    percentageDrawdown (modulationValue v₀ dmax X rf γ) k =
      percentageDrawdown (modulationValue 1 dmax X rf γ) k := by
  have hfun : modulationValue v₀ dmax X rf γ = fun j ↦ v₀ * modulationValue 1 dmax X rf γ j :=
    funext fun j ↦ modulationValue_eq_mul_one hv₀ dmax X rf γ j
  rw [hfun, percentageDrawdown_const_mul hv₀]

/-- Stage-wise feasible gain interval `Γ_k = [-1 / (Xmax - r), 1 / (|Xmin| + r)]` for return
bounds `[Xmin, Xmax]` and stage interest rate `r`. -/
noncomputable def feasibleGainSetAt (Xmin Xmax r : ℝ) : Set ℝ :=
  Set.Icc (-1 / (Xmax - r)) (1 / (|Xmin| + r))

/-- Unfolding lemma for `feasibleGainSetAt`. -/
theorem feasibleGainSetAt_def (Xmin Xmax r : ℝ) :
    feasibleGainSetAt Xmin Xmax r = Set.Icc (-1 / (Xmax - r)) (1 / (|Xmin| + r)) :=
  (rfl)

@[simp, grind =]
theorem mem_feasibleGainSetAt_iff {Xmin Xmax r γ : ℝ} :
    γ ∈ feasibleGainSetAt Xmin Xmax r ↔ -1 / (Xmax - r) ≤ γ ∧ γ ≤ 1 / (|Xmin| + r) :=
  Iff.rfl

/-- Uniform feasible gain interval `[-1 / (Xmax - rfMin), 1 / (|Xmin| + rfMax)]` for return bounds
`[Xmin, Xmax]` and interest rates bounded in `[rfMin, rfMax]`. -/
noncomputable def feasibleGainSet (Xmin Xmax rfMin rfMax : ℝ) : Set ℝ :=
  Set.Icc (-1 / (Xmax - rfMin)) (1 / (|Xmin| + rfMax))

/-- Unfolding lemma for `feasibleGainSet`. -/
theorem feasibleGainSet_def (Xmin Xmax rfMin rfMax : ℝ) :
    feasibleGainSet Xmin Xmax rfMin rfMax = Set.Icc (-1 / (Xmax - rfMin)) (1 / (|Xmin| + rfMax)) :=
  (rfl)

@[simp, grind =]
theorem mem_feasibleGainSet_iff {Xmin Xmax rfMin rfMax γ : ℝ} :
    γ ∈ feasibleGainSet Xmin Xmax rfMin rfMax ↔
      -1 / (Xmax - rfMin) ≤ γ ∧ γ ≤ 1 / (|Xmin| + rfMax) :=
  Iff.rfl

@[simp, grind =]
theorem feasibleGainSet_self (Xmin Xmax r : ℝ) :
    feasibleGainSet Xmin Xmax r r = feasibleGainSetAt Xmin Xmax r :=
  (rfl)

/-- Whenever `Xmin < 0` and `0 ≤ rfMin ≤ r ≤ rfMax < Xmax`, the uniform feasible gain set
`feasibleGainSet Xmin Xmax rfMin rfMax` is contained in the stage-wise feasible gain set
`feasibleGainSetAt Xmin Xmax r`. -/
theorem feasibleGainSet_subset_feasibleGainSetAt {Xmin Xmax rfMin r rfMax : ℝ}
    (hXmin_lt : Xmin < 0) (hrfMin : 0 ≤ rfMin) (hlo : rfMin ≤ r) (hhi : r ≤ rfMax)
    (hrfMax : rfMax < Xmax) :
    feasibleGainSet Xmin Xmax rfMin rfMax ⊆ feasibleGainSetAt Xmin Xmax r := by
  intro γ hγ
  rw [mem_feasibleGainSet_iff] at hγ
  rw [mem_feasibleGainSetAt_iff]
  have hpos1 : 0 < Xmax - r := by linarith
  have hpos2 : 0 < |Xmin| + r := by
    rw [abs_of_neg hXmin_lt]
    linarith
  refine ⟨?_, ?_⟩
  · have hdiv : 1 / (Xmax - rfMin) ≤ 1 / (Xmax - r) :=
      one_div_le_one_div_of_le hpos1 (by linarith)
    have hneg : -1 / (Xmax - r) ≤ -1 / (Xmax - rfMin) := by
      rw [neg_div, neg_div]
      exact neg_le_neg hdiv
    exact hneg.trans hγ.1
  · have hdiv : 1 / (|Xmin| + rfMax) ≤ 1 / (|Xmin| + r) :=
      one_div_le_one_div_of_le hpos2 (by linarith)
    exact hγ.2.trans hdiv

/-! ### Maximum drawdown protection and buy-and-hold case -/

private lemma modulation_bounds_of_mem_feasibleGainSetAt
    {Xmin Xmax r dmax d V γ : ℝ}
    (hXmin_lt : Xmin < 0) (hr_nonneg : 0 ≤ r) (hr_lt : r < Xmax)
    (hM : 0 ≤ drawdownModulator dmax d) (hV : 0 ≤ V)
    (hγ : γ ∈ feasibleGainSetAt Xmin Xmax r) :
    drawdownControlLowerBound Xmax r dmax d V ≤ γ * drawdownModulator dmax d * V ∧
    γ * drawdownModulator dmax d * V ≤ drawdownControlUpperBound Xmin r dmax d V := by
  rw [mem_feasibleGainSetAt_iff] at hγ
  have hpos1 : 0 < Xmax - r := sub_pos.mpr hr_lt
  have hpos2 : 0 < |Xmin| + r := by
    rw [abs_of_neg hXmin_lt]
    linarith
  set M : ℝ := drawdownModulator dmax d
  refine ⟨?_, ?_⟩
  · rw [drawdownControlLowerBound_def]
    have h1 : -1 / (Xmax - r) * M ≤ γ * M := mul_le_mul_of_nonneg_right hγ.1 hM
    have h2 : -((M + r) / (Xmax - r)) ≤ -1 / (Xmax - r) * M := by
      have hdiff : -1 / (Xmax - r) * M - -((M + r) / (Xmax - r)) = r / (Xmax - r) := by
        ring
      have hnonneg : 0 ≤ r / (Xmax - r) := div_nonneg hr_nonneg hpos1.le
      linarith
    exact mul_le_mul_of_nonneg_right (h2.trans h1) hV
  · rw [drawdownControlUpperBound_def]
    have h1 : γ * M ≤ 1 / (|Xmin| + r) * M := mul_le_mul_of_nonneg_right hγ.2 hM
    have h2 : 1 / (|Xmin| + r) * M ≤ (M + r) / (|Xmin| + r) := by
      have hdiff : (M + r) / (|Xmin| + r) - 1 / (|Xmin| + r) * M = r / (|Xmin| + r) := by
        ring
      have hnonneg : 0 ≤ r / (|Xmin| + r) := div_nonneg hr_nonneg hpos2.le
      linarith
    exact mul_le_mul_of_nonneg_right (h1.trans h2) hV

private lemma percentageDrawdown_modulationValue_step
    {v₀ Xmin Xmax dmax : ℝ} {X rf γ : ℕ → ℝ} {k : ℕ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hdk : percentageDrawdown (modulationValue v₀ dmax X rf γ) k ≤ dmax)
    (hXk : X k ∈ Set.Icc Xmin Xmax) (hrfk : rf k ∈ Set.Ico 0 Xmax)
    (hγk : γ k ∈ feasibleGainSetAt Xmin Xmax (rf k)) :
    percentageDrawdown (modulationValue v₀ dmax X rf γ) (k + 1) ≤ dmax := by
  have hd1 : percentageDrawdown (modulationValue v₀ dmax X rf γ) k < 1 :=
    lt_of_le_of_lt hdk hdmax.2
  have hM : 0 ≤ drawdownModulator dmax (percentageDrawdown (modulationValue v₀ dmax X rf γ) k) :=
    drawdownModulator_nonneg hdk hd1
  have hVk : 0 < modulationValue v₀ dmax X rf γ k :=
    pos_of_percentageDrawdown_lt_one (by simpa using hv₀) hd1
  have hdiv := modulation_bounds_of_mem_feasibleGainSetAt hXmin_lt hrfk.1 hrfk.2 hM hVk.le hγk
  have hfun : modulationValue v₀ dmax X rf γ =
      accountValue v₀ X rf (modulationPolicy v₀ dmax X rf γ) :=
    funext fun j ↦ modulationValue_eq_accountValue v₀ dmax X rf γ j
  have hmul := (drawdownControl_mul_iff_div hXmin_lt hrfk.1 hrfk.2).mpr hdiv
  rw [← modulationPolicy_def, hfun] at hmul
  rw [hfun] at hdk ⊢
  exact percentageDrawdown_succ_le_of_bounds_mul hv₀ hXmin_lt.le hdmax.1.le hdmax.2
    hdk hXk hmul.1 hmul.2

/-- Drawdown modulation with time-varying return bounds `Xmin k < 0`, `rf k ∈ [0, Xmax k)`, and
stage-feasible gains `γ k ∈ feasibleGainSetAt (Xmin k) (Xmax k) (rf k)`: at every stage `k`, the
percentage drawdown stays within `dmax`, the account value remains strictly positive, and the
feedback allocation `modulationPolicy` satisfies both division-form drawdown modulation bounds. -/
theorem modulationPolicy_satisfies_bounds_of_timeVarying
    {v₀ dmax : ℝ} {Xmin Xmax X rf γ : ℕ → ℝ}
    (hv₀ : 0 < v₀) (hXmin_lt : ∀ k, Xmin k < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hX : ∀ k, X k ∈ Set.Icc (Xmin k) (Xmax k)) (hrf : ∀ k, rf k ∈ Set.Ico 0 (Xmax k))
    (hγ : ∀ k, γ k ∈ feasibleGainSetAt (Xmin k) (Xmax k) (rf k)) (k : ℕ) :
    let V := modulationValue v₀ dmax X rf γ
    let d := percentageDrawdown V k
    d ≤ dmax ∧
    0 < V k ∧
    drawdownControlLowerBound (Xmax k) (rf k) dmax d (V k) ≤ modulationPolicy v₀ dmax X rf γ k ∧
    modulationPolicy v₀ dmax X rf γ k ≤
      drawdownControlUpperBound (Xmin k) (rf k) dmax d (V k) := by
  have hdk : percentageDrawdown (modulationValue v₀ dmax X rf γ) k ≤ dmax := by
    induction k with
    | zero =>
      rw [percentageDrawdown_zero (by simpa using hv₀.ne')]
      exact hdmax.1.le
    | succ k ih =>
      exact percentageDrawdown_modulationValue_step hv₀ (hXmin_lt k) hdmax ih (hX k) (hrf k)
        (hγ k)
  have hd1 : percentageDrawdown (modulationValue v₀ dmax X rf γ) k < 1 :=
    lt_of_le_of_lt hdk hdmax.2
  have hVk : 0 < modulationValue v₀ dmax X rf γ k :=
    pos_of_percentageDrawdown_lt_one (by simpa using hv₀) hd1
  have hM : 0 ≤ drawdownModulator dmax (percentageDrawdown (modulationValue v₀ dmax X rf γ) k) :=
    drawdownModulator_nonneg hdk hd1
  have hdiv := modulation_bounds_of_mem_feasibleGainSetAt
    (hXmin_lt k) (hrf k).1 (hrf k).2 hM hVk.le (hγ k)
  rw [← modulationPolicy_def] at hdiv
  exact ⟨hdk, hVk, hdiv.1, hdiv.2⟩

/-- Drawdown modulation with constant return bounds and time-varying stage-feasible gains
`γ k ∈ feasibleGainSetAt Xmin Xmax (rf k)`: at every stage `k`, the percentage drawdown stays
within `dmax`, the account value remains strictly positive, and the feedback allocation
`modulationPolicy` satisfies both division-form drawdown modulation bounds. -/
theorem modulationPolicy_satisfies_bounds_of_mem_feasibleGainSetAt
    {v₀ Xmin Xmax dmax : ℝ} {X rf γ : ℕ → ℝ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hX : ∀ k, X k ∈ Set.Icc Xmin Xmax) (hrf : ∀ k, rf k ∈ Set.Ico 0 Xmax)
    (hγ : ∀ k, γ k ∈ feasibleGainSetAt Xmin Xmax (rf k)) (k : ℕ) :
    let V := modulationValue v₀ dmax X rf γ
    let d := percentageDrawdown V k
    d ≤ dmax ∧
    0 < V k ∧
    drawdownControlLowerBound Xmax (rf k) dmax d (V k) ≤ modulationPolicy v₀ dmax X rf γ k ∧
    modulationPolicy v₀ dmax X rf γ k ≤ drawdownControlUpperBound Xmin (rf k) dmax d (V k) :=
  modulationPolicy_satisfies_bounds_of_timeVarying hv₀ (fun _ ↦ hXmin_lt) hdmax hX hrf hγ k

/-- Maximum percentage drawdown protection over horizon `N` for the drawdown modulation policy with
time-varying return bounds `[Xmin k, Xmax k]` and stage-feasible gains
`γ k ∈ feasibleGainSetAt (Xmin k) (Xmax k) (rf k)`. -/
theorem maxPercentageDrawdown_modulationValue_le_of_timeVarying_bounds
    {v₀ dmax : ℝ} {Xmin Xmax X rf γ : ℕ → ℝ} {N : ℕ}
    (hv₀ : 0 < v₀) (hXmin_lt : ∀ k < N, Xmin k < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hX : ∀ k < N, X k ∈ Set.Icc (Xmin k) (Xmax k)) (hrf : ∀ k < N, rf k ∈ Set.Ico 0 (Xmax k))
    (hγ : ∀ k < N, γ k ∈ feasibleGainSetAt (Xmin k) (Xmax k) (rf k)) :
    maxPercentageDrawdown (modulationValue v₀ dmax X rf γ) N ≤ dmax := by
  rw [maxPercentageDrawdown_le_iff]
  intro k hkN
  induction k with
  | zero =>
    rw [percentageDrawdown_zero (by simpa using hv₀.ne')]
    exact hdmax.1.le
  | succ k ih =>
    have hklt : k < N := hkN
    exact percentageDrawdown_modulationValue_step hv₀ (hXmin_lt k hklt) hdmax
      (ih (Nat.le_of_lt hklt)) (hX k hklt) (hrf k hklt) (hγ k hklt)

/-- Maximum percentage drawdown protection over horizon `N` for the drawdown modulation policy with
time-varying stage-feasible gains `γ k ∈ feasibleGainSetAt Xmin Xmax (rf k)`. -/
theorem maxPercentageDrawdown_modulationValue_le_of_timeVarying
    {v₀ Xmin Xmax dmax : ℝ} {X rf γ : ℕ → ℝ} {N : ℕ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hX : ∀ k < N, X k ∈ Set.Icc Xmin Xmax) (hrf : ∀ k < N, rf k ∈ Set.Ico 0 Xmax)
    (hγ : ∀ k < N, γ k ∈ feasibleGainSetAt Xmin Xmax (rf k)) :
    maxPercentageDrawdown (modulationValue v₀ dmax X rf γ) N ≤ dmax :=
  maxPercentageDrawdown_modulationValue_le_of_timeVarying_bounds hv₀ (fun _ _ ↦ hXmin_lt) hdmax
    hX hrf hγ

/-- Maximum percentage drawdown protection over horizon `N` for a constant gain
`γ ∈ feasibleGainSet Xmin Xmax rfMin rfMax` under interest rates bounded in `[rfMin, rfMax]` with
`0 ≤ rfMin` and `rfMax < Xmax`. -/
theorem maxPercentageDrawdown_modulationValue_le
    {v₀ Xmin Xmax dmax rfMin rfMax γ : ℝ} {X rf : ℕ → ℝ} {N : ℕ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrfMin : 0 ≤ rfMin) (hrfMax : rfMax < Xmax)
    (hγ : γ ∈ feasibleGainSet Xmin Xmax rfMin rfMax)
    (hX : ∀ k < N, X k ∈ Set.Icc Xmin Xmax)
    (hrf : ∀ k < N, rf k ∈ Set.Icc rfMin rfMax) :
    maxPercentageDrawdown (modulationValue v₀ dmax X rf (fun _ ↦ γ)) N ≤ dmax := by
  refine maxPercentageDrawdown_modulationValue_le_of_timeVarying hv₀ hXmin_lt hdmax hX ?_ ?_
  · intro k hk
    exact ⟨hrfMin.trans (hrf k hk).1, lt_of_le_of_lt (hrf k hk).2 hrfMax⟩
  · intro k hk
    exact feasibleGainSet_subset_feasibleGainSetAt
      hXmin_lt hrfMin (hrf k hk).1 (hrf k hk).2 hrfMax hγ

/-- Maximum percentage drawdown protection over horizon `N` for a constant risk-free rate
`r ∈ [0, Xmax)` and constant gain `γ ∈ [-1 / (Xmax - r), 1 / (|Xmin| + r)]`. -/
theorem maxPercentageDrawdown_modulationValue_le_const_rf
    {v₀ Xmin Xmax dmax r γ : ℝ} {X : ℕ → ℝ} {N : ℕ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hr : r ∈ Set.Ico 0 Xmax)
    (hγ : γ ∈ Set.Icc (-1 / (Xmax - r)) (1 / (|Xmin| + r)))
    (hX : ∀ k < N, X k ∈ Set.Icc Xmin Xmax) :
    maxPercentageDrawdown (modulationValue v₀ dmax X (fun _ ↦ r) (fun _ ↦ γ)) N ≤ dmax :=
  maxPercentageDrawdown_modulationValue_le hv₀ hXmin_lt hdmax hr.1 hr.2 hγ hX
    fun _ _ ↦ ⟨le_rfl, le_rfl⟩

section AlmostSureModulation

open MeasureTheory

/-- Almost-sure maximum percentage drawdown protection over horizon `N` for the drawdown modulation
policy with constant gain `γ ∈ feasibleGainSet Xmin Xmax rfMin rfMax`. -/
theorem ae_maxPercentageDrawdown_modulationValue_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {v₀ Xmin Xmax dmax rfMin rfMax γ : ℝ} {X rf : ℕ → Ω → ℝ} {N : ℕ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrfMin : 0 ≤ rfMin) (hrfMax : rfMax < Xmax)
    (hγ : γ ∈ feasibleGainSet Xmin Xmax rfMin rfMax)
    (hXrf : ∀ᵐ ω ∂μ, ∀ k < N, X k ω ∈ Set.Icc Xmin Xmax ∧ rf k ω ∈ Set.Icc rfMin rfMax) :
    ∀ᵐ ω ∂μ,
      maxPercentageDrawdown
        (modulationValue v₀ dmax (X · ω) (rf · ω) (fun _ ↦ γ)) N ≤ dmax := by
  filter_upwards [hXrf] with ω hω
  exact maxPercentageDrawdown_modulationValue_le hv₀ hXmin_lt hdmax hrfMin hrfMax hγ
    (fun k hk ↦ (hω k hk).1) (fun k hk ↦ (hω k hk).2)

end AlmostSureModulation

/-- Buy-and-hold specialization (`K(k) ≡ 1`, i.e., `u(k) = V(k)` for every stage `j < k`):
the riskless allocation vanishes and the account value compounds purely with the risky returns,
`V(k) = v₀ * ∏ j ∈ Finset.range k, (1 + X j)`. -/
theorem accountValue_buyAndHold {v₀ : ℝ} {X rf u : ℕ → ℝ} {k : ℕ}
    (hu : ∀ j < k, u j = accountValue v₀ X rf u j) :
    accountValue v₀ X rf u k = v₀ * ∏ j ∈ Finset.range k, (1 + X j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [accountValue_succ, hu k (Nat.lt_succ_self k), Finset.prod_range_succ,
      ih (fun j hj ↦ hu j (Nat.lt_succ_of_lt hj))]
    ring

/-- The reconstructed price sequence `priceOfReturns v₀ X` realizes the buy-and-hold feedback
policy `u(k) = V(k)` identically for any interest rate schedule `rf`. -/
theorem accountValue_buyAndHold_eq_priceOfReturns (v₀ : ℝ) (X rf : ℕ → ℝ) (k : ℕ) :
    accountValue v₀ X rf (priceOfReturns v₀ X) k = priceOfReturns v₀ X k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [accountValue_succ, ih, priceOfReturns_succ]
    ring

/-- Under a buy-and-hold policy (`u(j) = V(j)` for all `j < k`), the account value tracks the
underlying asset price `priceOfReturns s₀ X` proportionally: `V(k) = (v₀ / s₀) * S(k)`. -/
theorem accountValue_buyAndHold_price_ratio {v₀ s₀ : ℝ} {X rf u : ℕ → ℝ} {k : ℕ}
    (hs₀ : s₀ ≠ 0) (hu : ∀ j < k, u j = accountValue v₀ X rf u j) :
    accountValue v₀ X rf u k = (v₀ / s₀) * priceOfReturns s₀ X k := by
  rw [accountValue_buyAndHold hu, priceOfReturns_eq_mul_prod]
  field_simp [hs₀]

/-! ### Endpoint counterexample and non-degenerate witness -/

/-- Counterexample to using `max_k rf(k)` in the lower endpoint of the feasible gain set `Γ` when
the interest rate `rf(k)` varies with stage `k`: there exist strictly positive initial wealth `v₀`,
return bounds `-1 < Xmin < 0 < Xmax`, drawdown limit `dmax ∈ (0, 1)`, strictly positive bounded
interest rates `rf` achieving `rfMax < Xmax` at stage `1`, a constant gain
`γ = -1 / (Xmax - rfMax) ∈ [-1 / (Xmax - rfMax), 1 / (|Xmin| + rfMax)]`, and a valid bounded
return path `X` such that the resulting drawdown modulation policy violates the stage-`0` lower
drawdown modulation bound and exceeds `dmax` at stage `1` while keeping `V(1) > 0`. -/
theorem exists_counterexample_paper_gamma_lower_endpoint :
    ∃ (v₀ Xmin Xmax dmax rfMax γ : ℝ) (X rf : ℕ → ℝ),
      0 < v₀ ∧ -1 < Xmin ∧ Xmin < 0 ∧ 0 < Xmax ∧ dmax ∈ Set.Ioo 0 1 ∧
      rfMax < Xmax ∧ (∀ k, 0 < rf k ∧ rf k ≤ rfMax) ∧ rf 1 = rfMax ∧
      (∀ k, X k ∈ Set.Icc Xmin Xmax) ∧
      γ ∈ Set.Icc (-1 / (Xmax - rfMax)) (1 / (|Xmin| + rfMax)) ∧
      let V := modulationValue v₀ dmax X rf (fun _ ↦ γ)
      modulationPolicy v₀ dmax X rf (fun _ ↦ γ) 0 <
        drawdownControlLowerBound Xmax (rf 0) dmax (percentageDrawdown V 0) (V 0) ∧
      0 < V 1 ∧
      dmax < percentageDrawdown V 1 ∧
      dmax < maxPercentageDrawdown V 1 := by
  let rf : ℕ → ℝ := fun k ↦ if k = 1 then 1 / 2 else 1 / 10
  let X : ℕ → ℝ := fun _ ↦ 1
  refine ⟨1, -1 / 2, 1, 1 / 4, 1 / 2, -2, X, rf,
    by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num, ?_, ?_, fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro k
    by_cases hk : k = 1
    · simp [rf, hk]
    · simp only [rf, hk, ↓reduceIte]
      norm_num
  · simp [rf]
  · refine ⟨by norm_num, ?_⟩
    have habs : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [habs]
    norm_num
  · set V : ℕ → ℝ := modulationValue 1 (1 / 4) X rf (fun _ ↦ -2)
    have hV0 : V 0 = 1 := modulationValue_zero 1 (1 / 4) X rf (fun _ ↦ -2)
    have hd0 : percentageDrawdown V 0 = 0 := percentageDrawdown_zero (by rw [hV0]; norm_num)
    have hu0 : modulationPolicy 1 (1 / 4) X rf (fun _ ↦ -2) 0 = -1 / 2 := by
      rw [modulationPolicy_def, hd0, drawdownModulator_zero, modulationValue_zero]
      norm_num
    have hrf0 : rf 0 = 1 / 10 := by simp [rf]
    have hX0 : X 0 = 1 := rfl
    have hV1 : V 1 = 13 / 20 := by
      change modulationValue 1 (1 / 4) X rf (fun _ ↦ -2) 1 = 13 / 20
      rw [modulationValue_succ, modulationValue_zero, hu0, hX0, hrf0]
      norm_num
    have hrm1 : runningMax V 1 = 1 := by
      rw [runningMax_succ, runningMax_zero, hV0, hV1]
      norm_num
    have hd1 : percentageDrawdown V 1 = 7 / 20 := by
      rw [percentageDrawdown_def, hrm1, hV1]
      norm_num
    have hlb : drawdownControlLowerBound 1 (rf 0) (1 / 4) (percentageDrawdown V 0) (V 0) =
        -7 / 18 := by
      rw [drawdownControlLowerBound_def, hd0, drawdownModulator_zero, hrf0, hV0]
      norm_num
    refine ⟨by rw [hu0, hlb]; norm_num, by rw [hV1]; norm_num, by rw [hd1]; norm_num, ?_⟩
    exact lt_of_lt_of_le (by rw [hd1]; norm_num)
      (percentageDrawdown_le_maxPercentageDrawdown (V := V) (k := 1) (N := 1) le_rfl)

/-- Non-degenerate intended-domain witness verifying joint satisfiability of the Drawdown
Modulation Lemma and maximum percentage drawdown protection on a multi-period portfolio with
initial wealth `v₀ = 100`, non-constant interest rates, non-zero feedback gain, a return trajectory
with both losses and gains, strictly positive drawdown `0 < d(1) ≤ dmax`, and all-path satisfaction
of the division-form modulation bounds. -/
theorem exists_nontrivial_drawdown_modulation_witness :
    ∃ (v₀ Xmin Xmax dmax rfMin rfMax γ : ℝ) (X rf : ℕ → ℝ),
      0 < v₀ ∧ -1 < Xmin ∧ Xmin < 0 ∧ 0 < Xmax ∧ dmax ∈ Set.Ioo 0 1 ∧
      0 < rfMin ∧ rfMin < rfMax ∧ rfMax < Xmax ∧
      γ ≠ 0 ∧ γ ∈ feasibleGainSet Xmin Xmax rfMin rfMax ∧
      (∀ k, X k ∈ Set.Icc Xmin Xmax) ∧ X 0 < 0 ∧ 0 < X 1 ∧
      (∀ k, rf k ∈ Set.Icc rfMin rfMax) ∧ rf 0 ≠ rf 1 ∧
      let V := modulationValue v₀ dmax X rf (fun _ ↦ γ)
      0 < percentageDrawdown V 1 ∧
      (∀ N, maxPercentageDrawdown V N ≤ dmax) ∧
      let u : ℕ → (ℕ → ℝ) → ℝ := fun k Y ↦ modulationPolicy v₀ dmax Y rf (fun _ ↦ γ) k
      IsCausalPolicy u ∧
      (∀ Y, (∀ j, Y j ∈ Set.Icc Xmin Xmax) → ∀ k,
        let VY := accountValue v₀ Y rf (fun j ↦ u j Y)
        let dY := percentageDrawdown VY k
        drawdownControlLowerBound Xmax (rf k) dmax dY (VY k) ≤ u k Y ∧
        u k Y ≤ drawdownControlUpperBound Xmin (rf k) dmax dY (VY k)) := by
  let rf : ℕ → ℝ := fun k ↦ if k % 2 = 0 then 1 / 100 else 1 / 50
  let X : ℕ → ℝ := fun k ↦ if k % 2 = 0 then -1 / 5 else 1 / 4
  have hrf_mem : ∀ k, rf k ∈ Set.Icc (1 / 100 : ℝ) (1 / 50) := fun k ↦ by
    by_cases h : k % 2 = 0 <;> simp only [rf, h, ↓reduceIte]
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨by norm_num, le_rfl⟩
  have hX_mem : ∀ k, X k ∈ Set.Icc (-1 / 5 : ℝ) (1 / 4) := fun k ↦ by
    by_cases h : k % 2 = 0 <;> simp only [X, h, ↓reduceIte]
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨by norm_num, le_rfl⟩
  have hγ_mem : (2 : ℝ) ∈ feasibleGainSet (-1 / 5) (1 / 4) (1 / 100) (1 / 50) := by
    rw [mem_feasibleGainSet_iff]
    have habs : |(-1 / 5 : ℝ)| = 1 / 5 := by norm_num
    rw [habs]
    constructor <;> norm_num
  have hdmax : (1 / 10 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨100, -1 / 5, 1 / 4, 1 / 10, 1 / 100, 1 / 50, 2, X, rf,
    by norm_num, by norm_num, by norm_num, by norm_num, hdmax,
    by norm_num, by norm_num, by norm_num, by norm_num, hγ_mem,
    hX_mem, by simp [X]; norm_num, by simp [X], hrf_mem, by simp [rf], ?_⟩
  set V : ℕ → ℝ := modulationValue 100 (1 / 10) X rf (fun _ ↦ 2)
  have hV0 : V 0 = 100 := modulationValue_zero 100 (1 / 10) X rf (fun _ ↦ 2)
  have hd0 : percentageDrawdown V 0 = 0 := percentageDrawdown_zero (by rw [hV0]; norm_num)
  have hu0 : modulationPolicy 100 (1 / 10) X rf (fun _ ↦ 2) 0 = 20 := by
    rw [modulationPolicy_def, hd0, drawdownModulator_zero, modulationValue_zero]
    norm_num
  have hX0 : X 0 = -1 / 5 := by simp [X]
  have hrf0 : rf 0 = 1 / 100 := by simp [rf]
  have hV1 : V 1 = 484 / 5 := by
    change modulationValue 100 (1 / 10) X rf (fun _ ↦ 2) 1 = 484 / 5
    rw [modulationValue_succ, modulationValue_zero, hu0, hX0, hrf0]
    norm_num
  have hrm1 : runningMax V 1 = 100 := by
    rw [runningMax_succ, runningMax_zero, hV0, hV1]
    norm_num
  have hd1_pos : 0 < percentageDrawdown V 1 := by
    rw [percentageDrawdown_def, hrm1, hV1]
    norm_num
  have hmax : ∀ N, maxPercentageDrawdown V N ≤ 1 / 10 := fun N ↦
    maxPercentageDrawdown_modulationValue_le (by norm_num) (by norm_num) hdmax
      (by norm_num) (by norm_num) hγ_mem (fun k _ ↦ hX_mem k) (fun k _ ↦ hrf_mem k)
  have hrf_ico : ∀ k, rf k ∈ Set.Ico (0 : ℝ) (1 / 4) := fun k ↦
    ⟨le_trans (by norm_num) (hrf_mem k).1, lt_of_le_of_lt (hrf_mem k).2 (by norm_num)⟩
  have hγ_at : ∀ k, (2 : ℝ) ∈ feasibleGainSetAt (-1 / 5) (1 / 4) (rf k) := fun k ↦
    feasibleGainSet_subset_feasibleGainSetAt (by norm_num) (by norm_num)
      (hrf_mem k).1 (hrf_mem k).2 (by norm_num) hγ_mem
  refine ⟨hd1_pos, hmax, isCausalPolicy_modulationPolicy 100 (1 / 10) rf (fun _ ↦ 2), ?_⟩
  intro Y hY k
  have hfun : accountValue 100 Y rf (modulationPolicy 100 (1 / 10) Y rf (fun _ ↦ 2)) =
      modulationValue 100 (1 / 10) Y rf (fun _ ↦ 2) :=
    (funext fun j ↦ modulationValue_eq_accountValue 100 (1 / 10) Y rf (fun _ ↦ 2) j).symm
  have hsat := modulationPolicy_satisfies_bounds_of_mem_feasibleGainSetAt
    (v₀ := 100) (by norm_num) (by norm_num) hdmax hY hrf_ico hγ_at k
  simpa only [hfun] using And.intro hsat.2.2.1 hsat.2.2.2

end Papers.arxiv_2303_02613
