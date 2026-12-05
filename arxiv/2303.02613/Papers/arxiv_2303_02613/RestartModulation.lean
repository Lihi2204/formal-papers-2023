module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chung-Han Hsieh, "On Data-Driven Drawdown Control with Restart Mechanism in Trading",
arXiv:2303.02613 (v1, submitted 2023-03-05; DOI: 10.1016/j.ifacol.2023.10.219),
https://arxiv.org/abs/2303.02613. Original paper copyright (c) 2023 Chung-Han Hsieh, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2303_02613/README.md. -/

public import Papers.arxiv_2303_02613.ModulationPolicy

/-!
# Drawdown Modulation with Restart State Machine

Formalization of the exponential forgetting factor, threshold-triggered restart state machine,
epoch-local drawdown, reset gain formulas, pre-restart equivalence to standard modulation, and
causality / scaling invariance from Section 3.3 of Chung-Han Hsieh,
*On Data-Driven Drawdown Control with Restart Mechanism in Trading* (`arXiv:2303.02613v1`).

## Main declarations

- **Forgetting factor and shrunk gains**:
  - `Papers.arxiv_2303_02613.forgettingFactor`,
    `Papers.arxiv_2303_02613.forgettingFactor_zero_stage`,
    `Papers.arxiv_2303_02613.forgettingFactor_pos`,
    `Papers.arxiv_2303_02613.forgettingFactor_le_self`,
    `Papers.arxiv_2303_02613.forgettingFactor_mem_Ioc`,
    `Papers.arxiv_2303_02613.strictAnti_forgettingFactor`,
    `Papers.arxiv_2303_02613.restartGain_mem_feasibleGainSet`,
    `Papers.arxiv_2303_02613.restartGain_mem_feasibleGainSetAt`.
- **Modulation-with-restart state machine and feedback policy**:
  - `Papers.arxiv_2303_02613.restartState`,
    `Papers.arxiv_2303_02613.restartValue`,
    `Papers.arxiv_2303_02613.restartLocalMax`,
    `Papers.arxiv_2303_02613.restartActiveGain`,
    `Papers.arxiv_2303_02613.restartLocalDrawdown`,
    `Papers.arxiv_2303_02613.restartGainCoeff`,
    `Papers.arxiv_2303_02613.restartPolicy`,
    `Papers.arxiv_2303_02613.restartRawMax`,
    `Papers.arxiv_2303_02613.restartRawDrawdown`,
    `Papers.arxiv_2303_02613.IsRestartStage`,
    `Papers.arxiv_2303_02613.not_isRestartStage_zero`,
    `Papers.arxiv_2303_02613.restartValue_succ`,
    `Papers.arxiv_2303_02613.restartValue_eq_accountValue`,
    `Papers.arxiv_2303_02613.restartState_of_isRestartStage_succ`,
    `Papers.arxiv_2303_02613.restartState_of_not_isRestartStage_succ`,
    `Papers.arxiv_2303_02613.restartLocalMax_of_isRestartStage_succ`,
    `Papers.arxiv_2303_02613.restartValue_le_restartLocalMax`,
    `Papers.arxiv_2303_02613.restartLocalDrawdown_nonneg`,
    `Papers.arxiv_2303_02613.restartLocalDrawdown_of_isRestartStage`,
    `Papers.arxiv_2303_02613.restartGainCoeff_of_isRestartStage`,
    `Papers.arxiv_2303_02613.restartGainCoeff_eq_mul_dmax_of_isRestartStage`,
    `Papers.arxiv_2303_02613.restartState_congr`,
    `Papers.arxiv_2303_02613.restartValue_congr`,
    `Papers.arxiv_2303_02613.isCausalPolicy_restartPolicy`,
    `Papers.arxiv_2303_02613.restartValue_const_mul`,
    `Papers.arxiv_2303_02613.restartState_eq_modulationState_of_no_restart`,
    `Papers.arxiv_2303_02613.restartValue_eq_modulationValue_of_no_restart`,
    `Papers.arxiv_2303_02613.restartPolicy_eq_modulationPolicy_of_no_restart`.

## Source correspondence

- `\label{ineq: restart threshold}` and `\label{eq: time-varying restart gain}` (Section 3.3 and
  Remark 3.3(i)): `forgettingFactor`, `strictAnti_forgettingFactor`,
  `restartGain_mem_feasibleGainSet`, `restartState`, `restartValue`, `restartPolicy`,
  `IsRestartStage`, `restartLocalDrawdown_of_isRestartStage`,
  `restartGainCoeff_of_isRestartStage`, `restartGainCoeff_eq_mul_dmax_of_isRestartStage`,
  `restartValue_eq_modulationValue_of_no_restart`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_02613

/-! ### Exponential forgetting factor and shrunk restart gains -/

/-- Exponential forgetting factor `α * exp (-k₀ / N)` at restart stage `k₀` over horizon `N`. -/
noncomputable def forgettingFactor (α : ℝ) (N k₀ : ℕ) : ℝ := α * Real.exp (-(k₀ : ℝ) / (N : ℝ))

/-- Unfolding lemma for `forgettingFactor`. -/
theorem forgettingFactor_def (α : ℝ) (N k₀ : ℕ) :
    forgettingFactor α N k₀ = α * Real.exp (-(k₀ : ℝ) / (N : ℝ)) := (rfl)

@[simp, grind =] theorem forgettingFactor_zero_stage (α : ℝ) (N : ℕ) :
    forgettingFactor α N 0 = α := by simp [forgettingFactor_def]

/-- Whenever `0 < α`, the forgetting factor `forgettingFactor α N k₀` is strictly positive. -/
theorem forgettingFactor_pos {α : ℝ} (hα : 0 < α) (N k₀ : ℕ) : 0 < forgettingFactor α N k₀ := by
  rw [forgettingFactor_def]; exact mul_pos hα (Real.exp_pos _)

/-- Whenever `0 ≤ α`, the forgetting factor at any stage `k₀` is at most `α`. -/
theorem forgettingFactor_le_self {α : ℝ} (hα : 0 ≤ α) (N k₀ : ℕ) :
    forgettingFactor α N k₀ ≤ α := by
  rw [forgettingFactor_def]
  have hexp : -(k₀ : ℝ) / (N : ℝ) ≤ 0 := by
    rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg k₀) (Nat.cast_nonneg N))
  exact mul_le_of_le_one_right hα (Real.exp_le_one_iff.mpr hexp)

/-- Whenever `α ∈ (0, 1]`, the forgetting factor `forgettingFactor α N k₀` also lies in `(0, 1]`. -/
theorem forgettingFactor_mem_Ioc {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (N k₀ : ℕ) :
    forgettingFactor α N k₀ ∈ Set.Ioc 0 1 :=
  ⟨forgettingFactor_pos hα.1 N k₀, (forgettingFactor_le_self hα.1.le N k₀).trans hα.2⟩

/-- For `0 < α` and `0 < N`, `forgettingFactor α N` is strictly decreasing in the stage index. -/
theorem strictAnti_forgettingFactor {α : ℝ} {N : ℕ} (hα : 0 < α) (hN : 0 < N) :
    StrictAnti (forgettingFactor α N) := fun _ _ hij ↦ by
  rw [forgettingFactor_def, forgettingFactor_def]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
    (div_lt_div_of_pos_right (neg_lt_neg (Nat.cast_lt.mpr hij)) (Nat.cast_pos.mpr hN))) hα

/-- Shrinking `γ_star ∈ feasibleGainSet Xmin Xmax rfMin rfMax` by `forgettingFactor α N k₀` with
`α ∈ (0, 1]` preserves membership in `feasibleGainSet` when `Xmin < 0` and
`0 ≤ rfMin ≤ rfMax < Xmax`. -/
theorem restartGain_mem_feasibleGainSet {Xmin Xmax rfMin rfMax γ_star α : ℝ}
    (hXmin_lt : Xmin < 0) (hrfMin : 0 ≤ rfMin) (hrf_le : rfMin ≤ rfMax) (hrfMax : rfMax < Xmax)
    (hγ : γ_star ∈ feasibleGainSet Xmin Xmax rfMin rfMax) (hα : α ∈ Set.Ioc 0 1) (N k₀ : ℕ) :
    γ_star * forgettingFactor α N k₀ ∈ feasibleGainSet Xmin Xmax rfMin rfMax := by
  have hf := forgettingFactor_mem_Ioc hα N k₀
  rw [mem_feasibleGainSet_iff] at hγ ⊢
  have hlo : -1 / (Xmax - rfMin) ≤ 0 := by
    rw [neg_div]; exact neg_nonpos.mpr (div_nonneg zero_le_one (by linarith))
  have hhi : 0 ≤ 1 / (|Xmin| + rfMax) :=
    div_nonneg zero_le_one (by rw [abs_of_neg hXmin_lt]; linarith)
  by_cases hγ0 : 0 ≤ γ_star
  · exact ⟨hlo.trans (mul_nonneg hγ0 hf.1.le), (mul_le_of_le_one_right hγ0 hf.2).trans hγ.2⟩
  · push Not at hγ0
    exact ⟨hγ.1.trans (by simpa using mul_le_mul_of_nonpos_left hf.2 hγ0.le),
      (mul_nonpos_of_nonpos_of_nonneg hγ0.le hf.1.le).trans hhi⟩

/-- Stage-wise specialization of `restartGain_mem_feasibleGainSet` for `r ∈ [0, Xmax)`. -/
theorem restartGain_mem_feasibleGainSetAt {Xmin Xmax r γ_star α : ℝ}
    (hXmin_lt : Xmin < 0) (hr : r ∈ Set.Ico 0 Xmax)
    (hγ : γ_star ∈ feasibleGainSetAt Xmin Xmax r) (hα : α ∈ Set.Ioc 0 1) (N k₀ : ℕ) :
    γ_star * forgettingFactor α N k₀ ∈ feasibleGainSetAt Xmin Xmax r := by
  rw [← feasibleGainSet_self] at hγ ⊢
  exact restartGain_mem_feasibleGainSet hXmin_lt hr.1 le_rfl hr.2 hγ hα N k₀

/-! ### Modulation-with-restart state machine and feedback policy -/

section StateDefs

variable (v₀ dmax ε γ_star α : ℝ) (N : ℕ) (X rf : ℕ → ℝ)

/-- Coupled state `(V(k), m(k), g(k))` of the drawdown modulation feedback policy with restart,
tracking account value `V(k)`, post-reset epoch peak `m(k)`, and active gain scalar `g(k)`. -/
noncomputable def restartState : ℕ → ℝ × ℝ × ℝ
  | 0 => (v₀, v₀, γ_star)
  | k + 1 =>
    let (v, m, g) := restartState k
    let u := g * drawdownModulator dmax ((m - v) / m) * v
    let v' := v + u * X k + (v - u) * rf k
    let m_raw := max m v'
    @ite _ (dmax < (m_raw - v') / m_raw + ε) (Classical.propDecidable _)
      (v', v', γ_star * forgettingFactor α N (k + 1)) (v', m_raw, g)

@[simp, grind =] theorem restartState_zero :
    restartState v₀ dmax ε γ_star α N X rf 0 = (v₀, v₀, γ_star) := (rfl)

/-- Recursive unfolding of `restartState` at stage `k + 1`. -/
theorem restartState_succ (k : ℕ) :
    restartState v₀ dmax ε γ_star α N X rf (k + 1) =
      let (v, m, g) := restartState v₀ dmax ε γ_star α N X rf k
      let u := g * drawdownModulator dmax ((m - v) / m) * v
      let v' := v + u * X k + (v - u) * rf k
      let m_raw := max m v'
      @ite _ (dmax < (m_raw - v') / m_raw + ε) (Classical.propDecidable _)
        (v', v', γ_star * forgettingFactor α N (k + 1)) (v', m_raw, g) := (rfl)

/-- Account value sequence `V(k)` generated by the drawdown modulation policy with restart. -/
noncomputable def restartValue (k : ℕ) : ℝ := (restartState v₀ dmax ε γ_star α N X rf k).1

/-- Unfolding lemma for `restartValue`. -/
theorem restartValue_def (k : ℕ) :
    restartValue v₀ dmax ε γ_star α N X rf k = (restartState v₀ dmax ε γ_star α N X rf k).1 := (rfl)

@[simp, grind =] theorem restartValue_zero : restartValue v₀ dmax ε γ_star α N X rf 0 = v₀ := (rfl)

/-- Current post-reset epoch reference maximum `m(k)` tracked by `restartState` at stage `k`. -/
noncomputable def restartLocalMax (k : ℕ) : ℝ := (restartState v₀ dmax ε γ_star α N X rf k).2.1

/-- Unfolding lemma for `restartLocalMax`. -/
theorem restartLocalMax_def (k : ℕ) :
    restartLocalMax v₀ dmax ε γ_star α N X rf k =
      (restartState v₀ dmax ε γ_star α N X rf k).2.1 := (rfl)

@[simp, grind =] theorem restartLocalMax_zero :
    restartLocalMax v₀ dmax ε γ_star α N X rf 0 = v₀ := (rfl)

/-- Active gain scalar `g(k)` tracked by `restartState` at stage `k`. -/
noncomputable def restartActiveGain (k : ℕ) : ℝ := (restartState v₀ dmax ε γ_star α N X rf k).2.2

/-- Unfolding lemma for `restartActiveGain`. -/
theorem restartActiveGain_def (k : ℕ) :
    restartActiveGain v₀ dmax ε γ_star α N X rf k =
      (restartState v₀ dmax ε γ_star α N X rf k).2.2 := (rfl)

@[simp, grind =] theorem restartActiveGain_zero :
    restartActiveGain v₀ dmax ε γ_star α N X rf 0 = γ_star := (rfl)

/-- Post-reset epoch percentage drawdown `(m(k) - V(k)) / m(k)` at stage `k`. -/
noncomputable def restartLocalDrawdown (k : ℕ) : ℝ :=
  (restartLocalMax v₀ dmax ε γ_star α N X rf k - restartValue v₀ dmax ε γ_star α N X rf k) /
    restartLocalMax v₀ dmax ε γ_star α N X rf k

/-- Unfolding lemma for `restartLocalDrawdown`. -/
theorem restartLocalDrawdown_def (k : ℕ) :
    restartLocalDrawdown v₀ dmax ε γ_star α N X rf k =
      (restartLocalMax v₀ dmax ε γ_star α N X rf k - restartValue v₀ dmax ε γ_star α N X rf k) /
        restartLocalMax v₀ dmax ε γ_star α N X rf k := (rfl)

/-- Time-varying feedback gain coefficient `K(k) = g(k) * M(k)` of `u(k) = K(k) V(k)`. -/
noncomputable def restartGainCoeff (k : ℕ) : ℝ :=
  restartActiveGain v₀ dmax ε γ_star α N X rf k *
    drawdownModulator dmax (restartLocalDrawdown v₀ dmax ε γ_star α N X rf k)

/-- Unfolding lemma for `restartGainCoeff`. -/
theorem restartGainCoeff_def (k : ℕ) :
    restartGainCoeff v₀ dmax ε γ_star α N X rf k =
      restartActiveGain v₀ dmax ε γ_star α N X rf k *
        drawdownModulator dmax (restartLocalDrawdown v₀ dmax ε γ_star α N X rf k) := (rfl)

/-- Risky dollar allocation `u(k) = K(k) V(k)` of the drawdown modulation policy with restart. -/
noncomputable def restartPolicy (k : ℕ) : ℝ :=
  restartGainCoeff v₀ dmax ε γ_star α N X rf k * restartValue v₀ dmax ε γ_star α N X rf k

/-- Unfolding lemma for `restartPolicy`. -/
theorem restartPolicy_def (k : ℕ) :
    restartPolicy v₀ dmax ε γ_star α N X rf k =
      restartGainCoeff v₀ dmax ε γ_star α N X rf k * restartValue v₀ dmax ε γ_star α N X rf k :=
  (rfl)

/-- Pre-reset epoch running maximum at stage `k` prior to checking the restart threshold. -/
noncomputable def restartRawMax : ℕ → ℝ
  | 0 => v₀
  | k + 1 => max (restartLocalMax v₀ dmax ε γ_star α N X rf k)
      (restartValue v₀ dmax ε γ_star α N X rf (k + 1))

@[simp, grind =] theorem restartRawMax_zero :
    restartRawMax v₀ dmax ε γ_star α N X rf 0 = v₀ := (rfl)

@[simp, grind =] theorem restartRawMax_succ (k : ℕ) :
    restartRawMax v₀ dmax ε γ_star α N X rf (k + 1) =
      max (restartLocalMax v₀ dmax ε γ_star α N X rf k)
        (restartValue v₀ dmax ε γ_star α N X rf (k + 1)) := (rfl)

/-- Pre-reset epoch percentage drawdown tested against the restart threshold at stage `k`. -/
noncomputable def restartRawDrawdown (k : ℕ) : ℝ :=
  (restartRawMax v₀ dmax ε γ_star α N X rf k - restartValue v₀ dmax ε γ_star α N X rf k) /
    restartRawMax v₀ dmax ε γ_star α N X rf k

/-- Unfolding lemma for `restartRawDrawdown`. -/
theorem restartRawDrawdown_def (k : ℕ) :
    restartRawDrawdown v₀ dmax ε γ_star α N X rf k =
      (restartRawMax v₀ dmax ε γ_star α N X rf k - restartValue v₀ dmax ε γ_star α N X rf k) /
        restartRawMax v₀ dmax ε γ_star α N X rf k := (rfl)

/-- Predicate indicating that stage `k` triggers a restart (`dmax < d_raw(k) + ε`). -/
def IsRestartStage (k : ℕ) : Prop := dmax < restartRawDrawdown v₀ dmax ε γ_star α N X rf k + ε

@[simp, grind =] theorem isRestartStage_iff (k : ℕ) :
    IsRestartStage v₀ dmax ε γ_star α N X rf k ↔
      dmax < restartRawDrawdown v₀ dmax ε γ_star α N X rf k + ε := Iff.rfl

/-- One-step account value recursion for `restartValue` in terms of `restartPolicy`. -/
theorem restartValue_succ (k : ℕ) :
    restartValue v₀ dmax ε γ_star α N X rf (k + 1) =
      restartValue v₀ dmax ε γ_star α N X rf k +
        restartPolicy v₀ dmax ε γ_star α N X rf k * X k +
        (restartValue v₀ dmax ε γ_star α N X rf k -
          restartPolicy v₀ dmax ε γ_star α N X rf k) * rf k := by
  rw [restartValue_def, restartState_succ]; dsimp only; split_ifs <;> rfl

/-- `restartValue` agrees at every stage with `accountValue` driven by `restartPolicy`. -/
theorem restartValue_eq_accountValue (k : ℕ) :
    restartValue v₀ dmax ε γ_star α N X rf k =
      accountValue v₀ X rf (restartPolicy v₀ dmax ε γ_star α N X rf) k := by
  induction k with | zero => simp | succ k ih => rw [restartValue_succ, accountValue_succ, ih]

end StateDefs

@[simp, grind =] theorem restartLocalDrawdown_zero {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (dmax ε γ_star α : ℝ)
    (N : ℕ) (X rf : ℕ → ℝ) : restartLocalDrawdown v₀ dmax ε γ_star α N X rf 0 = 0 := by
  rw [restartLocalDrawdown_def, restartLocalMax_zero, restartValue_zero, div_eq_iff hv₀]; ring

@[simp, grind =] theorem restartGainCoeff_zero {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (dmax ε γ_star α : ℝ)
    (N : ℕ) (X rf : ℕ → ℝ) : restartGainCoeff v₀ dmax ε γ_star α N X rf 0 = γ_star * dmax := by
  rw [restartGainCoeff_def, restartActiveGain_zero, restartLocalDrawdown_zero hv₀,
    drawdownModulator_zero]

@[simp, grind =] theorem restartPolicy_zero {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (dmax ε γ_star α : ℝ)
    (N : ℕ) (X rf : ℕ → ℝ) : restartPolicy v₀ dmax ε γ_star α N X rf 0 = γ_star * dmax * v₀ := by
  rw [restartPolicy_def, restartGainCoeff_zero hv₀, restartValue_zero]

@[simp, grind =] theorem restartRawDrawdown_zero {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (dmax ε γ_star α : ℝ)
    (N : ℕ) (X rf : ℕ → ℝ) : restartRawDrawdown v₀ dmax ε γ_star α N X rf 0 = 0 := by
  rw [restartRawDrawdown_def, restartRawMax_zero, restartValue_zero, div_eq_iff hv₀]; ring

/-- Stage `0` never triggers a restart when `v₀ ≠ 0` and `ε ≤ dmax`. -/
theorem not_isRestartStage_zero {v₀ dmax ε : ℝ} (hv₀ : v₀ ≠ 0) (hε : ε ≤ dmax)
    (γ_star α : ℝ) (N : ℕ) (X rf : ℕ → ℝ) : ¬ IsRestartStage v₀ dmax ε γ_star α N X rf 0 := by
  rw [isRestartStage_iff, restartRawDrawdown_zero hv₀, zero_add]; exact not_lt.mpr hε

section StateResetAPI
variable {v₀ dmax ε γ_star α : ℝ} {N : ℕ} {X rf : ℕ → ℝ}

/-- When stage `k + 1` satisfies `IsRestartStage`, `restartState` resets the epoch peak to
`restartValue ... (k + 1)` and updates the active gain to `γ_star * forgettingFactor α N (k + 1)`.
-/
theorem restartState_of_isRestartStage_succ {k : ℕ}
    (h : IsRestartStage v₀ dmax ε γ_star α N X rf (k + 1)) :
    restartState v₀ dmax ε γ_star α N X rf (k + 1) =
      (restartValue v₀ dmax ε γ_star α N X rf (k + 1),
       restartValue v₀ dmax ε γ_star α N X rf (k + 1),
       γ_star * forgettingFactor α N (k + 1)) := by
  have hcond : dmax < restartRawDrawdown v₀ dmax ε γ_star α N X rf (k + 1) + ε := h
  rw [restartRawDrawdown_def, restartRawMax_succ, restartValue_succ] at hcond
  rw [restartState_succ, restartValue_succ]; dsimp only
  split_ifs with h'; · rfl
  exact absurd hcond h'

/-- When stage `k + 1` does not trigger a restart, `restartState` updates the epoch peak to
`restartRawMax ... (k + 1)` and preserves `restartActiveGain ... k`. -/
theorem restartState_of_not_isRestartStage_succ {k : ℕ}
    (h : ¬ IsRestartStage v₀ dmax ε γ_star α N X rf (k + 1)) :
    restartState v₀ dmax ε γ_star α N X rf (k + 1) =
      (restartValue v₀ dmax ε γ_star α N X rf (k + 1),
       restartRawMax v₀ dmax ε γ_star α N X rf (k + 1),
       restartActiveGain v₀ dmax ε γ_star α N X rf k) := by
  have hcond : ¬ dmax < restartRawDrawdown v₀ dmax ε γ_star α N X rf (k + 1) + ε := h
  rw [restartRawDrawdown_def, restartRawMax_succ, restartValue_succ] at hcond
  rw [restartState_succ, restartRawMax_succ, restartValue_succ]; dsimp only
  split_ifs with h'; · exact absurd h' hcond
  rfl

/-- At a restart stage `k + 1`, the epoch reference peak resets to the current account value. -/
theorem restartLocalMax_of_isRestartStage_succ {k : ℕ}
    (h : IsRestartStage v₀ dmax ε γ_star α N X rf (k + 1)) :
    restartLocalMax v₀ dmax ε γ_star α N X rf (k + 1) =
      restartValue v₀ dmax ε γ_star α N X rf (k + 1) := by
  rw [restartLocalMax_def, restartState_of_isRestartStage_succ h]

/-- The account value `restartValue` never exceeds the current epoch reference peak
`restartLocalMax`. -/
theorem restartValue_le_restartLocalMax (k : ℕ) :
    restartValue v₀ dmax ε γ_star α N X rf k ≤ restartLocalMax v₀ dmax ε γ_star α N X rf k := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    by_cases h : IsRestartStage v₀ dmax ε γ_star α N X rf (k + 1)
    · rw [restartLocalMax_of_isRestartStage_succ h]
    · rw [restartLocalMax_def, restartState_of_not_isRestartStage_succ h, restartRawMax_succ]
      exact le_max_right _ _

/-- Whenever `0 ≤ restartLocalMax ... k`, the epoch percentage drawdown `restartLocalDrawdown` is
nonnegative. -/
theorem restartLocalDrawdown_nonneg {k : ℕ}
    (hm : 0 ≤ restartLocalMax v₀ dmax ε γ_star α N X rf k) :
    0 ≤ restartLocalDrawdown v₀ dmax ε γ_star α N X rf k := by
  rw [restartLocalDrawdown_def]
  exact div_nonneg (sub_nonneg.mpr (restartValue_le_restartLocalMax k)) hm

/-- At any restart stage `k₀` with nonvanishing account value, `restartLocalDrawdown ... k₀ = 0`. -/
theorem restartLocalDrawdown_of_isRestartStage {k₀ : ℕ}
    (hV : restartValue v₀ dmax ε γ_star α N X rf k₀ ≠ 0)
    (h : IsRestartStage v₀ dmax ε γ_star α N X rf k₀) :
    restartLocalDrawdown v₀ dmax ε γ_star α N X rf k₀ = 0 := by
  have hm : restartLocalMax v₀ dmax ε γ_star α N X rf k₀ =
      restartValue v₀ dmax ε γ_star α N X rf k₀ := by
    cases k₀ with | zero => rfl | succ k => exact restartLocalMax_of_isRestartStage_succ h
  rw [restartLocalDrawdown_def, hm, div_eq_iff hV]; ring

/-- Reset formula for `K(k₀)` at any restart stage `k₀` (when `v₀ ≠ 0` and `ε ≤ dmax`). -/
theorem restartGainCoeff_of_isRestartStage {k₀ : ℕ} (hv₀ : v₀ ≠ 0) (hε : ε ≤ dmax)
    (h : IsRestartStage v₀ dmax ε γ_star α N X rf k₀) :
    restartGainCoeff v₀ dmax ε γ_star α N X rf k₀ =
      γ_star * forgettingFactor α N k₀ *
        drawdownModulator dmax (restartLocalDrawdown v₀ dmax ε γ_star α N X rf k₀) := by
  cases k₀ with
  | zero => exact absurd h (not_isRestartStage_zero hv₀ hε γ_star α N X rf)
  | succ k =>
    rw [restartGainCoeff_def, restartActiveGain_def, restartState_of_isRestartStage_succ h]

/-- Evaluated form of `K(k₀)` at any restart stage `k₀` with nonvanishing account value (when
`v₀ ≠ 0` and `ε ≤ dmax`): `K(k₀) = γ_star * α * exp (-k₀ / N) * dmax`. -/
theorem restartGainCoeff_eq_mul_dmax_of_isRestartStage {k₀ : ℕ} (hv₀ : v₀ ≠ 0) (hε : ε ≤ dmax)
    (hV : restartValue v₀ dmax ε γ_star α N X rf k₀ ≠ 0)
    (h : IsRestartStage v₀ dmax ε γ_star α N X rf k₀) :
    restartGainCoeff v₀ dmax ε γ_star α N X rf k₀ =
      γ_star * α * Real.exp (-(k₀ : ℝ) / (N : ℝ)) * dmax := by
  rw [restartGainCoeff_of_isRestartStage hv₀ hε h, restartLocalDrawdown_of_isRestartStage hV h,
    drawdownModulator_zero, forgettingFactor_def]; ring

/-- Prior to the first restart (`∀ j ≤ k, ¬ IsRestartStage ... j`), `restartState` coincides with
`modulationState` under constant gain `γ_star`. -/
theorem restartState_eq_modulationState_of_no_restart {k : ℕ}
    (hno : ∀ j ≤ k, ¬ IsRestartStage v₀ dmax ε γ_star α N X rf j) :
    restartState v₀ dmax ε γ_star α N X rf k =
      ((modulationState v₀ dmax X rf (fun _ ↦ γ_star) k).1,
       (modulationState v₀ dmax X rf (fun _ ↦ γ_star) k).2, γ_star) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [restartState_of_not_isRestartStage_succ (hno (k + 1) le_rfl), restartRawMax_succ,
      restartValue_succ, restartPolicy_def, restartGainCoeff_def, restartLocalDrawdown_def,
      restartValue_def, restartLocalMax_def, restartActiveGain_def,
      ih (fun j hj ↦ hno j (Nat.le_succ_of_le hj)), modulationState_succ]

/-- Prior to the first restart (`∀ j ≤ k, ¬ IsRestartStage ... j`), `restartValue` coincides with
`modulationValue` under constant gain `γ_star`. -/
theorem restartValue_eq_modulationValue_of_no_restart {k : ℕ}
    (hno : ∀ j ≤ k, ¬ IsRestartStage v₀ dmax ε γ_star α N X rf j) :
    restartValue v₀ dmax ε γ_star α N X rf k =
      modulationValue v₀ dmax X rf (fun _ ↦ γ_star) k := by
  rw [restartValue_def, modulationValue_def, restartState_eq_modulationState_of_no_restart hno]

/-- Prior to the first restart (`∀ j ≤ k, ¬ IsRestartStage ... j`), `restartPolicy` coincides with
`modulationPolicy` under constant gain `γ_star`. -/
theorem restartPolicy_eq_modulationPolicy_of_no_restart {k : ℕ}
    (hno : ∀ j ≤ k, ¬ IsRestartStage v₀ dmax ε γ_star α N X rf j) :
    restartPolicy v₀ dmax ε γ_star α N X rf k =
      modulationPolicy v₀ dmax X rf (fun _ ↦ γ_star) k := by
  rw [restartPolicy_def, restartGainCoeff_def, restartLocalDrawdown_def,
    restartValue_def, restartLocalMax_def, restartActiveGain_def,
    restartState_eq_modulationState_of_no_restart hno]; dsimp only
  rw [modulationState_snd_eq_runningMax, ← modulationValue_def, ← percentageDrawdown_def,
    modulationPolicy_def]

end StateResetAPI

/-- `restartState` at stage `k` depends only on `X` and `rf` at stages strictly preceding `k`. -/
theorem restartState_congr {v₀ dmax ε γ_star α : ℝ} {N : ℕ} {X Y rf rf' : ℕ → ℝ} {k : ℕ}
    (hX : ∀ j < k, X j = Y j) (hrf : ∀ j < k, rf j = rf' j) :
    restartState v₀ dmax ε γ_star α N X rf k = restartState v₀ dmax ε γ_star α N Y rf' k := by
  induction k with | zero => rfl | succ k ih =>
    rw [restartState_succ, restartState_succ,
      ih (fun j hj ↦ hX j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hrf j (Nat.lt_succ_of_lt hj)),
      hX k (Nat.lt_succ_self k), hrf k (Nat.lt_succ_self k)]

/-- `restartValue` at stage `k` depends only on `X` and `rf` at stages strictly preceding `k`. -/
theorem restartValue_congr {v₀ dmax ε γ_star α : ℝ} {N : ℕ} {X Y rf rf' : ℕ → ℝ} {k : ℕ}
    (hX : ∀ j < k, X j = Y j) (hrf : ∀ j < k, rf j = rf' j) :
    restartValue v₀ dmax ε γ_star α N X rf k = restartValue v₀ dmax ε γ_star α N Y rf' k := by
  rw [restartValue_def, restartValue_def, restartState_congr hX hrf]

/-- For any fixed interest-rate schedule `rf`, `restartPolicy` is causal (non-anticipative). -/
theorem isCausalPolicy_restartPolicy (v₀ dmax ε γ_star α : ℝ) (N : ℕ) (rf : ℕ → ℝ) :
    IsCausalPolicy (fun k X ↦ restartPolicy v₀ dmax ε γ_star α N X rf k) := by
  rw [isCausalPolicy_iff]; intro k X Y hXY
  have hst := restartState_congr (v₀ := v₀) (dmax := dmax) (ε := ε) (γ_star := γ_star)
    (α := α) (N := N) (rf := rf) (rf' := rf) hXY (fun _ _ ↦ rfl)
  simp only [restartPolicy_def, restartGainCoeff_def, restartLocalDrawdown_def,
    restartValue_def, restartLocalMax_def, restartActiveGain_def, hst]

private lemma restartState_const_mul {c : ℝ} (hc : 0 < c)
    (v₀ dmax ε γ_star α : ℝ) (N : ℕ) (X rf : ℕ → ℝ) (k : ℕ) :
    restartState (c * v₀) dmax ε γ_star α N X rf k =
      (c * (restartState v₀ dmax ε γ_star α N X rf k).1,
       c * (restartState v₀ dmax ε γ_star α N X rf k).2.1,
       (restartState v₀ dmax ε γ_star α N X rf k).2.2) := by
  induction k with | zero => rfl | succ k ih =>
    rw [restartState_succ, ih, restartState_succ]; dsimp only
    set s := restartState v₀ dmax ε γ_star α N X rf k
    rw [← mul_sub, mul_div_mul_left _ _ hc.ne']
    set v' : ℝ := s.1 + s.2.2 * drawdownModulator dmax ((s.2.1 - s.1) / s.2.1) * s.1 * X k +
      (s.1 - s.2.2 * drawdownModulator dmax ((s.2.1 - s.1) / s.2.1) * s.1) * rf k
    have hv' : c * s.1 + s.2.2 * drawdownModulator dmax ((s.2.1 - s.1) / s.2.1) * (c * s.1) * X k +
        (c * s.1 - s.2.2 * drawdownModulator dmax ((s.2.1 - s.1) / s.2.1) * (c * s.1)) * rf k =
        c * v' := by dsimp only [v']; ring
    rw [hv', ← mul_max_of_nonneg s.2.1 v' hc.le, ← mul_sub, mul_div_mul_left _ _ hc.ne']
    split_ifs <;> rfl

/-- Positive homogeneity of `restartValue` under strictly positive scaling of initial wealth. -/
theorem restartValue_const_mul {c : ℝ} (hc : 0 < c)
    (v₀ dmax ε γ_star α : ℝ) (N : ℕ) (X rf : ℕ → ℝ) (k : ℕ) :
    restartValue (c * v₀) dmax ε γ_star α N X rf k =
      c * restartValue v₀ dmax ε γ_star α N X rf k := by
  rw [restartValue_def, restartValue_def, restartState_const_mul hc]

end Papers.arxiv_2303_02613
