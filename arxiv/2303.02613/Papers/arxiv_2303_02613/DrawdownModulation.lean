module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chung-Han Hsieh, "On Data-Driven Drawdown Control with Restart Mechanism in Trading",
arXiv:2303.02613 (v1, submitted 2023-03-05; DOI: 10.1016/j.ifacol.2023.10.219),
https://arxiv.org/abs/2303.02613. Original paper copyright (c) 2023 Chung-Han Hsieh, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2303_02613.Defs

/-!
# Drawdown Modulation Lemma

Formalization of the necessary and sufficient drawdown modulation characterization (in
multiplication, division, finite-horizon, almost-sure, and boundary forms) from Section 3 of
Chung-Han Hsieh, *On Data-Driven Drawdown Control with Restart Mechanism in Trading*
(`arXiv:2303.02613v1`).

While the preliminary model permits riskless rates $r_f(k) \in [0, X_{\max}]$, the division-form
lower allocation bound $-(M(k) + r_f(k)) / (X_{\max} - r_f(k)) \cdot V(k)$ divides by
$X_{\max} - r_f(k)$ and therefore has natural domain $r_f(k) \in [0, X_{\max})$
(`drawdown_modulation_lemma`). Clearing denominators yields an equivalent multiplication-form
characterization valid for all interest rates (`drawdown_modulation_lemma_mul`), which at the
boundary $r_f(k) = X_{\max}$ simplifies to the upper allocation bound alone
(`drawdown_modulation_lemma_of_rf_eq_Xmax`) because $X(k) \le X_{\max} = r_f(k)$ makes short
positions non-losing.

## Main declarations

- **Drawdown modulation bounds**:
  - `Papers.arxiv_2303_02613.drawdownControlLowerBound`,
    `Papers.arxiv_2303_02613.drawdownControlUpperBound`,
    `Papers.arxiv_2303_02613.drawdownControl_mul_iff_div`.
- **One-step characterization and Drawdown Modulation Lemma**:
  - `Papers.arxiv_2303_02613.percentageDrawdown_succ_le_iff_mul`,
    `Papers.arxiv_2303_02613.percentageDrawdown_succ_le_of_bounds_mul`,
    `Papers.arxiv_2303_02613.bounds_mul_of_percentageDrawdown_succ_le`.
  - `Papers.arxiv_2303_02613.drawdown_modulation_lemma_mul` (multiplication-form equivalence
    valid for all interest rates, including `rf = Xmax`),
    `Papers.arxiv_2303_02613.drawdown_modulation_lemma` (division-form equivalence for
    `rf ∈ [0, Xmax)`),
    `Papers.arxiv_2303_02613.drawdown_modulation_lemma_of_rf_eq_Xmax` (boundary equivalence at
    `rf = Xmax`),
    `Papers.arxiv_2303_02613.drawdown_modulation_lemma_fin_mul`,
    `Papers.arxiv_2303_02613.drawdown_modulation_lemma_fin` (finite-horizon `0 ≤ k ≤ N` versions),
    `Papers.arxiv_2303_02613.ae_percentageDrawdown_le_of_ae_bounds`,
    `Papers.arxiv_2303_02613.ae_maxPercentageDrawdown_le_of_ae_bounds`.

## Source correspondence

- Section 3, Lemma 3.1 (`IFAC_drawdown_restart_submitted_ver.tex:224-235`):
  `drawdownControlLowerBound`, `drawdownControlUpperBound`,
  `drawdown_modulation_lemma_mul`, `drawdown_modulation_lemma`,
  `drawdown_modulation_lemma_of_rf_eq_Xmax`, `drawdown_modulation_lemma_fin`,
  `ae_percentageDrawdown_le_of_ae_bounds`, `ae_maxPercentageDrawdown_le_of_ae_bounds`.

## Formalization Notes

- **Boundary $r_f(k) = X_{\max}$ in Lemma 3.1 (`arXiv:2303.02613v1`, Section 3)**:
  Section 2.2 specifies $r_f(k) \in [0, X_{\max}]$ almost surely, whereas Lemma 3.1 writes
  $-(M(k) + r_f(k)) / (X_{\max} - r_f(k)) \cdot V(k) \le u(k)$, which divides by zero at the
  boundary $r_f(k) = X_{\max}$. Here `drawdown_modulation_lemma_mul` states the equivalent
  multiplication-form characterization valid for all real $r_f(k)$, `drawdown_modulation_lemma`
  formalizes the division-form equivalence for $r_f(k) \in [0, X_{\max})$, and
  `drawdown_modulation_lemma_of_rf_eq_Xmax` formalizes the boundary equivalence at
  $r_f(k) = X_{\max}$.
-/

public section

namespace Papers.arxiv_2303_02613

/-! ### Drawdown modulation control bounds -/

/-- The lower drawdown-modulation allocation bound
`-(drawdownModulator dmax d + r) / (Xmax - r) * V` for return ceiling `Xmax`, risk-free rate `r`,
drawdown limit `dmax`, current percentage drawdown `d`, and account value `V`. -/
noncomputable def drawdownControlLowerBound (Xmax r dmax d V : ℝ) : ℝ :=
  -((drawdownModulator dmax d + r) / (Xmax - r)) * V

/-- Unfolding lemma for `drawdownControlLowerBound`. -/
theorem drawdownControlLowerBound_def (Xmax r dmax d V : ℝ) :
    drawdownControlLowerBound Xmax r dmax d V =
      -((drawdownModulator dmax d + r) / (Xmax - r)) * V :=
  (rfl)

@[simp, grind =]
theorem drawdownControlLowerBound_apply (Xmax r dmax d V : ℝ) :
    drawdownControlLowerBound Xmax r dmax d V =
      -((drawdownModulator dmax d + r) / (Xmax - r) * V) := by
  rw [drawdownControlLowerBound_def, neg_mul]

/-- The upper drawdown-modulation allocation bound
`((drawdownModulator dmax d + r) / (|Xmin| + r)) * V` for return floor `Xmin`, risk-free rate `r`,
drawdown limit `dmax`, current percentage drawdown `d`, and account value `V`. -/
noncomputable def drawdownControlUpperBound (Xmin r dmax d V : ℝ) : ℝ :=
  ((drawdownModulator dmax d + r) / (|Xmin| + r)) * V

/-- Unfolding lemma for `drawdownControlUpperBound`. -/
theorem drawdownControlUpperBound_def (Xmin r dmax d V : ℝ) :
    drawdownControlUpperBound Xmin r dmax d V =
      ((drawdownModulator dmax d + r) / (|Xmin| + r)) * V :=
  (rfl)

@[simp, grind =]
theorem drawdownControlUpperBound_apply (Xmin r dmax d V : ℝ) :
    drawdownControlUpperBound Xmin r dmax d V =
      (drawdownModulator dmax d + r) / (|Xmin| + r) * V :=
  (rfl)

/-- Equivalence between the multiplication-form and division-form drawdown modulation bounds
whenever `Xmin < 0`, `0 ≤ r`, and `r < Xmax`. -/
theorem drawdownControl_mul_iff_div {Xmin Xmax r dmax d V u : ℝ}
    (hXmin_lt : Xmin < 0) (hr_nonneg : 0 ≤ r) (hr_lt : r < Xmax) :
    (-(drawdownModulator dmax d + r) * V ≤ (Xmax - r) * u ∧
      (|Xmin| + r) * u ≤ (drawdownModulator dmax d + r) * V) ↔
    (drawdownControlLowerBound Xmax r dmax d V ≤ u ∧
      u ≤ drawdownControlUpperBound Xmin r dmax d V) := by
  have hden1 : 0 < Xmax - r := sub_pos.mpr hr_lt
  have hden2 : 0 < |Xmin| + r := by
    rw [abs_of_neg hXmin_lt]
    linarith
  have hlo : -((drawdownModulator dmax d + r) / (Xmax - r)) * V =
      (-(drawdownModulator dmax d + r) * V) / (Xmax - r) := by
    ring
  have hhi : ((drawdownModulator dmax d + r) / (|Xmin| + r)) * V =
      ((drawdownModulator dmax d + r) * V) / (|Xmin| + r) := by
    ring
  rw [drawdownControlLowerBound_def, drawdownControlUpperBound_def, hlo, hhi,
    div_le_iff₀ hden1, le_div_iff₀ hden2, mul_comm u (Xmax - r), mul_comm u (|Xmin| + r)]

/-! ### One-step characterization and Drawdown Modulation Lemma -/

/-- Exact one-step algebraic characterization of `percentageDrawdown V (k + 1) ≤ dmax`:
assuming `0 < v₀`, `0 ≤ dmax < 1`, and `percentageDrawdown V k ≤ dmax`, the next-stage drawdown
remains within `dmax` if and only if
`-(drawdownModulator dmax (percentageDrawdown V k) + rf k) * V k ≤ (X k - rf k) * u k`. -/
theorem percentageDrawdown_succ_le_iff_mul {v₀ dmax : ℝ} {X rf u : ℕ → ℝ} {k : ℕ}
    (hv₀ : 0 < v₀) (hdmax0 : 0 ≤ dmax) (hdmax1 : dmax < 1)
    (hd : percentageDrawdown (accountValue v₀ X rf u) k ≤ dmax) :
    percentageDrawdown (accountValue v₀ X rf u) (k + 1) ≤ dmax ↔
      -(drawdownModulator dmax (percentageDrawdown (accountValue v₀ X rf u) k) + rf k) *
          accountValue v₀ X rf u k ≤
        (X k - rf k) * u k := by
  have hM : 0 < runningMax (accountValue v₀ X rf u) k :=
    runningMax_pos (by simpa using hv₀) k
  have hd1 : percentageDrawdown (accountValue v₀ X rf u) k < 1 := lt_of_le_of_lt hd hdmax1
  rw [percentageDrawdown_succ_le_iff hM hdmax0, ← one_sub_drawdownModulator_mul_eq hM hd1,
    accountValue_succ_eq_add_mul]
  set M := drawdownModulator dmax (percentageDrawdown (accountValue v₀ X rf u) k)
  set V := accountValue v₀ X rf u k
  have hid : (1 - M) * V - (V * (1 + rf k) + u k * (X k - rf k)) =
      -(M + rf k) * V - (X k - rf k) * u k := by
    ring
  constructor <;> intro h <;> linarith

/-- One-step sufficiency in multiplication form: if `percentageDrawdown V k ≤ dmax`,
`X k ∈ [Xmin, Xmax]` with `Xmin ≤ 0`, and the stage-`k` multiplication bounds hold, then
`percentageDrawdown V (k + 1) ≤ dmax` (for arbitrary `rf k ∈ ℝ`, including `rf k = Xmax`). -/
theorem percentageDrawdown_succ_le_of_bounds_mul
    {v₀ Xmin Xmax dmax : ℝ} {X rf u : ℕ → ℝ} {k : ℕ}
    (hv₀ : 0 < v₀) (hXmin_le : Xmin ≤ 0) (hdmax0 : 0 ≤ dmax) (hdmax1 : dmax < 1)
    (hd : percentageDrawdown (accountValue v₀ X rf u) k ≤ dmax)
    (hX : X k ∈ Set.Icc Xmin Xmax)
    (hlower : -(drawdownModulator dmax (percentageDrawdown (accountValue v₀ X rf u) k) + rf k) *
        accountValue v₀ X rf u k ≤ (Xmax - rf k) * u k)
    (hupper : (|Xmin| + rf k) * u k ≤
        (drawdownModulator dmax (percentageDrawdown (accountValue v₀ X rf u) k) + rf k) *
          accountValue v₀ X rf u k) :
    percentageDrawdown (accountValue v₀ X rf u) (k + 1) ≤ dmax := by
  rw [percentageDrawdown_succ_le_iff_mul hv₀ hdmax0 hdmax1 hd]
  rw [abs_of_nonpos hXmin_le] at hupper
  by_cases hu : 0 ≤ u k
  · have hstep : (Xmin - rf k) * u k ≤ (X k - rf k) * u k :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right hX.1 (rf k)) hu
    have hneg1 : (-Xmin + rf k) * u k = -((Xmin - rf k) * u k) := by ring
    rw [neg_mul]
    linarith
  · push Not at hu
    have hstep : (Xmax - rf k) * u k ≤ (X k - rf k) * u k :=
      mul_le_mul_of_nonpos_right (sub_le_sub_right hX.2 (rf k)) hu.le
    exact hlower.trans hstep

private lemma mul_bound_of_update_drawdown_le
    {v₀ dmax c : ℝ} {rf u : ℕ → (ℕ → ℝ) → ℝ} {X : ℕ → ℝ} {k : ℕ}
    (hv₀ : 0 < v₀) (hdmax0 : 0 ≤ dmax) (hdmax1 : dmax < 1)
    (hrf_causal : IsCausalPolicy rf) (hu_causal : IsCausalPolicy u)
    (hdk : percentageDrawdown (accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X)) k ≤ dmax)
    (hc : percentageDrawdown
      (accountValue v₀ (Function.update X k c)
        (fun j ↦ rf j (Function.update X k c))
        (fun j ↦ u j (Function.update X k c))) (k + 1) ≤ dmax) :
    -(drawdownModulator dmax
        (percentageDrawdown (accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X)) k) +
        rf k X) *
      accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X) k ≤
    (c - rf k X) * u k X := by
  set X' : ℕ → ℝ := Function.update X k c
  have hagree : ∀ j < k, X' j = X j := fun j hj ↦ Function.update_of_ne (ne_of_lt hj) c X
  have hV : accountValue v₀ X' (fun j ↦ rf j X') (fun j ↦ u j X') k =
      accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X) k :=
    accountValue_causal_congr hu_causal hrf_causal hagree
  have hd_eq : percentageDrawdown (accountValue v₀ X' (fun j ↦ rf j X') (fun j ↦ u j X')) k =
      percentageDrawdown (accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X)) k :=
    percentageDrawdown_accountValue_causal_congr hu_causal hrf_causal hagree
  have hrf_eq : rf k X' = rf k X := (isCausalPolicy_iff rf).mp hrf_causal k X' X hagree
  have hu_eq : u k X' = u k X := (isCausalPolicy_iff u).mp hu_causal k X' X hagree
  have hX'_k : X' k = c := Function.update_self k c X
  have hdk' : percentageDrawdown
      (accountValue v₀ X' (fun j ↦ rf j X') (fun j ↦ u j X')) k ≤ dmax :=
    hd_eq.trans_le hdk
  have hmul := (percentageDrawdown_succ_le_iff_mul hv₀ hdmax0 hdmax1 hdk').mp hc
  rwa [hV, hd_eq, hrf_eq, hu_eq, hX'_k] at hmul

/-- One-step necessity for the multiplication-form drawdown bounds: if causal interest-rate and
allocation policies keep `percentageDrawdown` within `dmax` at stage `k` along `X` and at stage
`k + 1` along the worst-case single-step updates `Function.update X k Xmin` and
`Function.update X k Xmax`, then both stage-`k` multiplication bounds hold along `X`. -/
theorem bounds_mul_of_percentageDrawdown_succ_le
    {v₀ Xmin Xmax dmax : ℝ} {rf u : ℕ → (ℕ → ℝ) → ℝ} {X : ℕ → ℝ} {k : ℕ}
    (hv₀ : 0 < v₀) (hXmin_le : Xmin ≤ 0) (hdmax0 : 0 ≤ dmax) (hdmax1 : dmax < 1)
    (hrf_causal : IsCausalPolicy rf) (hu_causal : IsCausalPolicy u)
    (hdk : percentageDrawdown (accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X)) k ≤ dmax)
    (hmin : percentageDrawdown
      (accountValue v₀ (Function.update X k Xmin)
        (fun j ↦ rf j (Function.update X k Xmin))
        (fun j ↦ u j (Function.update X k Xmin))) (k + 1) ≤ dmax)
    (hmax : percentageDrawdown
      (accountValue v₀ (Function.update X k Xmax)
        (fun j ↦ rf j (Function.update X k Xmax))
        (fun j ↦ u j (Function.update X k Xmax))) (k + 1) ≤ dmax) :
    let V := accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X)
    let d := percentageDrawdown V k;
    -(drawdownModulator dmax d + rf k X) * V k ≤ (Xmax - rf k X) * u k X ∧
    (|Xmin| + rf k X) * u k X ≤ (drawdownModulator dmax d + rf k X) * V k := by
  refine ⟨mul_bound_of_update_drawdown_le hv₀ hdmax0 hdmax1 hrf_causal hu_causal hdk hmax, ?_⟩
  have hlo := mul_bound_of_update_drawdown_le hv₀ hdmax0 hdmax1 hrf_causal hu_causal hdk hmin
  rw [abs_of_nonpos hXmin_le]
  have hneg1 : (-Xmin + rf k X) * u k X = -((Xmin - rf k X) * u k X) := by ring
  rw [neg_mul] at hlo
  linarith

private lemma update_mem_Icc_all {Xmin Xmax c : ℝ} {X : ℕ → ℝ} {k : ℕ}
    (hX : ∀ j, X j ∈ Set.Icc Xmin Xmax) (hc : c ∈ Set.Icc Xmin Xmax) :
    ∀ j, Function.update X k c j ∈ Set.Icc Xmin Xmax := by
  intro j
  by_cases hj : j = k
  · subst hj
    simpa using hc
  · simpa [Function.update_of_ne hj] using hX j

private lemma update_mem_Icc_lt {Xmin Xmax c : ℝ} {X : ℕ → ℝ} {k N : ℕ}
    (hX : ∀ j < N, X j ∈ Set.Icc Xmin Xmax) (hc : c ∈ Set.Icc Xmin Xmax) :
    ∀ j < N, Function.update X k c j ∈ Set.Icc Xmin Xmax := by
  intro j hjN
  by_cases hj : j = k
  · subst hj
    simpa using hc
  · simpa [Function.update_of_ne hj] using hX j hjN

/-- Multiplication-form Drawdown Modulation Lemma: for causal policies `rf` and `u`, `0 < v₀`,
`Xmin < 0 < Xmax`, and `dmax ∈ (0, 1)`, the percentage drawdown stays at most `dmax` at every
stage along every bounded return path in `[Xmin, Xmax]^ℕ` if and only if the multiplication-form
modulation bounds hold at every stage along every such path. This form requires no strict upper
bound `rf < Xmax` and covers the boundary `rf = Xmax`. -/
theorem drawdown_modulation_lemma_mul
    {v₀ Xmin Xmax dmax : ℝ} {rf u : ℕ → (ℕ → ℝ) → ℝ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hXmax_pos : 0 < Xmax)
    (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrf_causal : IsCausalPolicy rf) (hu_causal : IsCausalPolicy u) :
    (∀ X, (∀ j, X j ∈ Set.Icc Xmin Xmax) → ∀ k,
      percentageDrawdown (accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X)) k ≤ dmax) ↔
    (∀ X, (∀ j, X j ∈ Set.Icc Xmin Xmax) → ∀ k,
      let V := accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X)
      let d := percentageDrawdown V k;
      -(drawdownModulator dmax d + rf k X) * V k ≤ (Xmax - rf k X) * u k X ∧
      (|Xmin| + rf k X) * u k X ≤ (drawdownModulator dmax d + rf k X) * V k) := by
  have hle : Xmin ≤ Xmax := hXmin_lt.le.trans hXmax_pos.le
  constructor
  · intro h X hX k
    exact bounds_mul_of_percentageDrawdown_succ_le hv₀ hXmin_lt.le hdmax.1.le hdmax.2
      hrf_causal hu_causal (h X hX k)
      (h _ (update_mem_Icc_all hX ⟨le_rfl, hle⟩) (k + 1))
      (h _ (update_mem_Icc_all hX ⟨hle, le_rfl⟩) (k + 1))
  · intro hbounds X hX k
    induction k with
    | zero =>
      rw [percentageDrawdown_zero (by simpa using hv₀.ne')]
      exact hdmax.1.le
    | succ k ih =>
      exact percentageDrawdown_succ_le_of_bounds_mul hv₀ hXmin_lt.le hdmax.1.le hdmax.2
        ih (hX k) (hbounds X hX k).1 (hbounds X hX k).2

/-- Division-form Drawdown Modulation Lemma: for causal policies `rf` and `u` with
`rf k X ∈ [0, Xmax)`, `0 < v₀`, `Xmin < 0 < Xmax`, and `dmax ∈ (0, 1)`, the percentage drawdown
satisfies `percentageDrawdown V k ≤ dmax` for all `k` along all return paths in `[Xmin, Xmax]^ℕ`
if and only if `drawdownControlLowerBound Xmax (rf k X) dmax (d k) (V k) ≤ u k X` and
`u k X ≤ drawdownControlUpperBound Xmin (rf k X) dmax (d k) (V k)` hold for all `k` along all such
paths. -/
theorem drawdown_modulation_lemma
    {v₀ Xmin Xmax dmax : ℝ} {rf u : ℕ → (ℕ → ℝ) → ℝ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hXmax_pos : 0 < Xmax)
    (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrf_causal : IsCausalPolicy rf) (hu_causal : IsCausalPolicy u)
    (hrf_mem : ∀ k X, (∀ j, X j ∈ Set.Icc Xmin Xmax) → rf k X ∈ Set.Ico 0 Xmax) :
    (∀ X, (∀ j, X j ∈ Set.Icc Xmin Xmax) → ∀ k,
      percentageDrawdown (accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X)) k ≤ dmax) ↔
    (∀ X, (∀ j, X j ∈ Set.Icc Xmin Xmax) → ∀ k,
      let V := accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X)
      let d := percentageDrawdown V k
      drawdownControlLowerBound Xmax (rf k X) dmax d (V k) ≤ u k X ∧
      u k X ≤ drawdownControlUpperBound Xmin (rf k X) dmax d (V k)) := by
  rw [drawdown_modulation_lemma_mul hv₀ hXmin_lt hXmax_pos hdmax hrf_causal hu_causal]
  refine forall_congr' fun X ↦ imp_congr_right fun hX ↦ forall_congr' fun k ↦ ?_
  exact drawdownControl_mul_iff_div hXmin_lt (hrf_mem k X hX).1 (hrf_mem k X hX).2

/-- Finite-horizon (`0 ≤ k ≤ N`) multiplication-form Drawdown Modulation Lemma: the maximum
percentage drawdown `maxPercentageDrawdown V N` is at most `dmax` across all return paths bounded
on stages `0, …, N - 1` if and only if the multiplication-form modulation bounds hold for all
`k < N` along all such paths. -/
theorem drawdown_modulation_lemma_fin_mul
    {v₀ Xmin Xmax dmax : ℝ} {rf u : ℕ → (ℕ → ℝ) → ℝ} {N : ℕ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hXmax_pos : 0 < Xmax)
    (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrf_causal : IsCausalPolicy rf) (hu_causal : IsCausalPolicy u) :
    (∀ X, (∀ j < N, X j ∈ Set.Icc Xmin Xmax) →
      maxPercentageDrawdown (accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X)) N ≤ dmax) ↔
    (∀ X, (∀ j < N, X j ∈ Set.Icc Xmin Xmax) → ∀ k < N,
      let V := accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X)
      let d := percentageDrawdown V k;
      -(drawdownModulator dmax d + rf k X) * V k ≤ (Xmax - rf k X) * u k X ∧
      (|Xmin| + rf k X) * u k X ≤ (drawdownModulator dmax d + rf k X) * V k) := by
  have hle : Xmin ≤ Xmax := hXmin_lt.le.trans hXmax_pos.le
  constructor
  · intro h X hX k hk
    have hdk : percentageDrawdown (accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X)) k ≤ dmax :=
      maxPercentageDrawdown_le_iff.mp (h X hX) k (Nat.le_of_lt hk)
    have hmin := maxPercentageDrawdown_le_iff.mp
      (h (Function.update X k Xmin) (update_mem_Icc_lt (k := k) hX ⟨le_rfl, hle⟩)) (k + 1) hk
    have hmax := maxPercentageDrawdown_le_iff.mp
      (h (Function.update X k Xmax) (update_mem_Icc_lt (k := k) hX ⟨hle, le_rfl⟩)) (k + 1) hk
    exact bounds_mul_of_percentageDrawdown_succ_le hv₀ hXmin_lt.le hdmax.1.le hdmax.2
      hrf_causal hu_causal hdk hmin hmax
  · intro hbounds X hX
    rw [maxPercentageDrawdown_le_iff]
    intro k hkN
    induction k with
    | zero =>
      rw [percentageDrawdown_zero (by simpa using hv₀.ne')]
      exact hdmax.1.le
    | succ k ih =>
      have hklt : k < N := hkN
      exact percentageDrawdown_succ_le_of_bounds_mul hv₀ hXmin_lt.le hdmax.1.le hdmax.2
        (ih (Nat.le_of_lt hklt)) (hX k hklt) (hbounds X hX k hklt).1 (hbounds X hX k hklt).2

/-- Finite-horizon (`0 ≤ k ≤ N`) division-form Drawdown Modulation Lemma: for causal policies `rf`
and `u` with `rf k X ∈ [0, Xmax)` on stages `k < N`, the maximum percentage drawdown up to stage
`N` is at most `dmax` along all bounded paths if and only if the division-form modulation bounds
hold for every `k < N` along all bounded paths. -/
theorem drawdown_modulation_lemma_fin
    {v₀ Xmin Xmax dmax : ℝ} {rf u : ℕ → (ℕ → ℝ) → ℝ} {N : ℕ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hXmax_pos : 0 < Xmax)
    (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrf_causal : IsCausalPolicy rf) (hu_causal : IsCausalPolicy u)
    (hrf_mem : ∀ k < N, ∀ X, (∀ j < N, X j ∈ Set.Icc Xmin Xmax) → rf k X ∈ Set.Ico 0 Xmax) :
    (∀ X, (∀ j < N, X j ∈ Set.Icc Xmin Xmax) →
      maxPercentageDrawdown (accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X)) N ≤ dmax) ↔
    (∀ X, (∀ j < N, X j ∈ Set.Icc Xmin Xmax) → ∀ k < N,
      let V := accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X)
      let d := percentageDrawdown V k
      drawdownControlLowerBound Xmax (rf k X) dmax d (V k) ≤ u k X ∧
      u k X ≤ drawdownControlUpperBound Xmin (rf k X) dmax d (V k)) := by
  rw [drawdown_modulation_lemma_fin_mul hv₀ hXmin_lt hXmax_pos hdmax hrf_causal hu_causal]
  refine forall_congr' fun X ↦ imp_congr_right fun hX ↦
    forall_congr' fun k ↦ imp_congr_right fun hk ↦ ?_
  exact drawdownControl_mul_iff_div hXmin_lt (hrf_mem k hk X hX).1 (hrf_mem k hk X hX).2

section AlmostSure

open MeasureTheory

/-- Almost-sure sufficiency of the division-form drawdown modulation bounds: on any measure space
`(Ω, μ)`, if `X k ω ∈ [Xmin, Xmax]`, `rf k ω ∈ [0, Xmax)`, and the division-form drawdown
modulation bounds hold for all `k` almost everywhere, then `percentageDrawdown V k ≤ dmax` holds
for all `k` almost everywhere. -/
theorem ae_percentageDrawdown_le_of_ae_bounds
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {v₀ Xmin Xmax dmax : ℝ} {X rf u : ℕ → Ω → ℝ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hXrf : ∀ᵐ ω ∂μ, ∀ k, X k ω ∈ Set.Icc Xmin Xmax ∧ rf k ω ∈ Set.Ico 0 Xmax)
    (hbounds : ∀ᵐ ω ∂μ, ∀ k,
      let V := accountValue v₀ (X · ω) (rf · ω) (u · ω)
      let d := percentageDrawdown V k
      drawdownControlLowerBound Xmax (rf k ω) dmax d (V k) ≤ u k ω ∧
      u k ω ≤ drawdownControlUpperBound Xmin (rf k ω) dmax d (V k)) :
    ∀ᵐ ω ∂μ, ∀ k, percentageDrawdown (accountValue v₀ (X · ω) (rf · ω) (u · ω)) k ≤ dmax := by
  filter_upwards [hXrf, hbounds] with ω hω hωb k
  induction k with
  | zero =>
    rw [percentageDrawdown_zero (by simpa using hv₀.ne')]
    exact hdmax.1.le
  | succ k ih =>
    have hmul := (drawdownControl_mul_iff_div hXmin_lt (hω k).2.1 (hω k).2.2).mpr (hωb k)
    exact percentageDrawdown_succ_le_of_bounds_mul hv₀ hXmin_lt.le hdmax.1.le hdmax.2
      ih (hω k).1 hmul.1 hmul.2

/-- Almost-sure maximum percentage drawdown protection over horizon `N` from almost-everywhere
satisfaction of the division-form drawdown modulation bounds. -/
theorem ae_maxPercentageDrawdown_le_of_ae_bounds
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {v₀ Xmin Xmax dmax : ℝ} {X rf u : ℕ → Ω → ℝ} {N : ℕ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hdmax : dmax ∈ Set.Ioo 0 1)
    (hXrf : ∀ᵐ ω ∂μ, ∀ k, X k ω ∈ Set.Icc Xmin Xmax ∧ rf k ω ∈ Set.Ico 0 Xmax)
    (hbounds : ∀ᵐ ω ∂μ, ∀ k,
      let V := accountValue v₀ (X · ω) (rf · ω) (u · ω)
      let d := percentageDrawdown V k
      drawdownControlLowerBound Xmax (rf k ω) dmax d (V k) ≤ u k ω ∧
      u k ω ≤ drawdownControlUpperBound Xmin (rf k ω) dmax d (V k)) :
    ∀ᵐ ω ∂μ,
      maxPercentageDrawdown (accountValue v₀ (X · ω) (rf · ω) (u · ω)) N ≤ dmax := by
  filter_upwards [ae_percentageDrawdown_le_of_ae_bounds hv₀ hXmin_lt hdmax hXrf hbounds] with ω hω
  exact maxPercentageDrawdown_le_iff.mpr fun k _ ↦ hω k

end AlmostSure

/-- Boundary Drawdown Modulation Lemma at `rf k X = Xmax`: for causal policies `rf` and `u`
satisfying `rf k X = Xmax` along bounded return paths, `0 < v₀`, `Xmin < 0 < Xmax`, and
`dmax ∈ (0, 1)`, the percentage drawdown satisfies `percentageDrawdown V k ≤ dmax` for all `k`
along all return paths in `[Xmin, Xmax]^ℕ` if and only if
`u k X ≤ drawdownControlUpperBound Xmin Xmax dmax (d k) (V k)` holds for all `k` along all such
paths (short positions incur no drawdown risk at `rf k X = Xmax` since `X k ≤ Xmax = rf k X`). -/
theorem drawdown_modulation_lemma_of_rf_eq_Xmax
    {v₀ Xmin Xmax dmax : ℝ} {rf u : ℕ → (ℕ → ℝ) → ℝ}
    (hv₀ : 0 < v₀) (hXmin_lt : Xmin < 0) (hXmax_pos : 0 < Xmax)
    (hdmax : dmax ∈ Set.Ioo 0 1)
    (hrf_causal : IsCausalPolicy rf) (hu_causal : IsCausalPolicy u)
    (hrf_eq : ∀ k X, (∀ j, X j ∈ Set.Icc Xmin Xmax) → rf k X = Xmax) :
    (∀ X, (∀ j, X j ∈ Set.Icc Xmin Xmax) → ∀ k,
      percentageDrawdown (accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X)) k ≤ dmax) ↔
    (∀ X, (∀ j, X j ∈ Set.Icc Xmin Xmax) → ∀ k,
      let V := accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X)
      let d := percentageDrawdown V k
      u k X ≤ drawdownControlUpperBound Xmin Xmax dmax d (V k)) := by
  have hden : 0 < |Xmin| + Xmax := by
    rw [abs_of_neg hXmin_lt]
    linarith
  constructor
  · intro h X hX k V d
    have hmul := ((drawdown_modulation_lemma_mul hv₀ hXmin_lt hXmax_pos hdmax
      hrf_causal hu_causal).mp h X hX k).2
    rw [hrf_eq k X hX] at hmul
    rw [drawdownControlUpperBound_def, div_mul_eq_mul_div, le_div_iff₀ hden,
      mul_comm (u k X) (|Xmin| + Xmax)]
    exact hmul
  · intro hupper X hX k
    induction k with
    | zero =>
      have hv0_ne : accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X) 0 ≠ 0 := by
        rw [accountValue_zero]
        exact hv₀.ne'
      rw [percentageDrawdown_zero hv0_ne]
      exact hdmax.1.le
    | succ k ih =>
      set V := accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X)
      set d := percentageDrawdown V k
      have hrfk : rf k X = Xmax := hrf_eq k X hX
      have hd1 : d < 1 := lt_of_le_of_lt ih hdmax.2
      have hV0 : 0 < V 0 := by
        change 0 < accountValue v₀ X (fun j ↦ rf j X) (fun j ↦ u j X) 0
        rw [accountValue_zero]
        exact hv₀
      have hVk : 0 < V k := pos_of_percentageDrawdown_lt_one hV0 hd1
      have hMk : 0 ≤ drawdownModulator dmax d := drawdownModulator_nonneg ih hd1
      have hlo : -(drawdownModulator dmax d + rf k X) * V k ≤ (Xmax - rf k X) * u k X := by
        rw [hrfk, sub_self, zero_mul]
        have hnonneg : 0 ≤ (drawdownModulator dmax d + Xmax) * V k :=
          mul_nonneg (by linarith) hVk.le
        linarith
      have hhi : (|Xmin| + rf k X) * u k X ≤ (drawdownModulator dmax d + rf k X) * V k := by
        have hu_le : u k X ≤ drawdownControlUpperBound Xmin Xmax dmax d (V k) := hupper X hX k
        rw [drawdownControlUpperBound_def, div_mul_eq_mul_div, le_div_iff₀ hden,
          mul_comm (u k X) (|Xmin| + Xmax)] at hu_le
        rwa [hrfk]
      exact percentageDrawdown_succ_le_of_bounds_mul hv₀ hXmin_lt.le hdmax.1.le hdmax.2
        ih (hX k) hlo hhi

end Papers.arxiv_2303_02613
