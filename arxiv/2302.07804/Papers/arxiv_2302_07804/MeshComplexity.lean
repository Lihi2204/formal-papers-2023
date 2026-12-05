module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Litvinenko, Dmitry Logashenko,
   Raul Tempone, Ekaterina Vasilyeva, Gabriel Wittum, "Uncertainty quantification in coastal
   aquifers using the multilevel Monte Carlo method", arXiv:2302.07804 (v1),
   https://arxiv.org/abs/2302.07804v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Spatio-Temporal Mesh Hierarchy and Deterministic Solver Complexity

Formalization of the multilevel spatial and temporal discretization hierarchy, exact adaptive
time-stepping benchmark table counts, two-sided growth bounds, and asymptotic work scaling
for the two-dimensional Henry saltwater intrusion problem from Litvinenko, Logashenko, Tempone,
Vasilyeva, and Wittum (`arXiv:2302.07804v1`).

## Main declarations

- `Papers.arxiv_2302_07804.henryGridDofs`: spatial degree-of-freedom count `n_ℓ` on level `ℓ`
  for a `32 * 2^ℓ` by `16 * 2^ℓ` quadrilateral mesh with two degrees of freedom per vertex.
- `Papers.arxiv_2302_07804.henryTimeSteps`: temporal step count `r_ℓ = r₀ * 2^ℓ` on level `ℓ`.
- `Papers.arxiv_2302_07804.henryTimeStepSize`: temporal step size `τ_ℓ = T / r_ℓ` on level `ℓ`.
- `Papers.arxiv_2302_07804.henryLevelWork`: per-realization deterministic solver work
  `s_ℓ = c_work * n_ℓ * r_ℓ` on level `ℓ`.
- `Papers.arxiv_2302_07804.henryGridDofs_table2`,
  `Papers.arxiv_2302_07804.henryTimeSteps_table2`,
  `Papers.arxiv_2302_07804.henryTimeStepSize_table2`: exact verification of all mesh and
  time-step entries across levels `ℓ = 0, …, 5` in the adaptive time-stepping benchmark table.
- `Papers.arxiv_2302_07804.henryGridDofs_eq_expanded`,
  `Papers.arxiv_2302_07804.lower_bound_henryGridDofs`,
  `Papers.arxiv_2302_07804.upper_bound_henryGridDofs`,
  `Papers.arxiv_2302_07804.henryGridDofs_succ_lt_four_mul`,
  `Papers.arxiv_2302_07804.tendsto_henryGridDofs_ratio`: closed-form expansion, sharp two-sided
  bounds, sub-quadrupling between consecutive levels, and asymptotic ratio `4` for `n_ℓ`.
- `Papers.arxiv_2302_07804.henryTimeStepSize_succ`,
  `Papers.arxiv_2302_07804.henryLevelWork_nonneg_and_le`,
  `Papers.arxiv_2302_07804.tendsto_henryLevelWork_ratio`: time-step halving, `O(2^{(d+1)γℓ})`
  work upper bound with `d = 2, γ = 1`, and asymptotic work ratio `8` across consecutive levels.

## Source correspondence

- `Henry_problem_under_uncertainty.tex` (`arXiv:2302.07804v1`):
  - Section 2.3 (, Eq. `\ref{eq:CompComplexity}`): spatial mesh hierarchy
    starting from `512 = 32 × 16` quadrilaterals and `n₀ = 1122` degrees of freedom, temporal
    refinement `r_ℓ = r₀ 2^ℓ` and `τ_{ℓ+1} = τ_ℓ / 2`, and complexity `s_ℓ = O(n_ℓ r_ℓ)`.
  - Section 3 (Eq. `\ref{eq:workpl}`): level work scaling `O((h₀ τ₀)⁻¹ 2^{(d+1)ℓγ})` for
    `d = 2` and `γ = 1`.
  - Section 4 (, Table 2): adaptive time-stepping hierarchy on
    `[0, 6016]` with `r₀ = 188` across levels `ℓ = 0, …, 5`.

## Formalization Notes

None (in Section 4 prose of `arXiv:2302.07804v1`, `\frac{6016}{128}=32` appears once in passing
for the coarse mesh time step, whereas the preceding paragraph and Table 2
 state the exact coarse step count `r₀ = 188` satisfying
`6016 / 188 = 32`).
-/

@[expose] public section

namespace Papers.arxiv_2302_07804

/-- Number of spatial degrees of freedom `n_ℓ` on mesh level `ℓ`, with two degrees of freedom
per vertex on a `32 * 2^ℓ` by `16 * 2^ℓ` quadrilateral mesh. -/
def henryGridDofs (ℓ : ℕ) : ℕ :=
  2 * (32 * 2 ^ ℓ + 1) * (16 * 2 ^ ℓ + 1)

/-- Definitional unfolding of `henryGridDofs`. -/
theorem henryGridDofs_def (ℓ : ℕ) :
    henryGridDofs ℓ = 2 * (32 * 2 ^ ℓ + 1) * (16 * 2 ^ ℓ + 1) :=
  rfl

/-- Evaluation of `henryGridDofs` at mesh level `ℓ`. -/
@[simp, grind =]
theorem henryGridDofs_apply (ℓ : ℕ) :
    henryGridDofs ℓ = 2 * (32 * 2 ^ ℓ + 1) * (16 * 2 ^ ℓ + 1) :=
  rfl

/-- Number of time steps `r_ℓ = r₀ * 2^ℓ` on temporal mesh level `ℓ` starting from `r₀` coarse
time steps. -/
def henryTimeSteps (r₀ ℓ : ℕ) : ℕ :=
  r₀ * 2 ^ ℓ

/-- Definitional unfolding of `henryTimeSteps`. -/
theorem henryTimeSteps_def (r₀ ℓ : ℕ) :
    henryTimeSteps r₀ ℓ = r₀ * 2 ^ ℓ :=
  rfl

/-- Evaluation of `henryTimeSteps` at coarse step count `r₀` and mesh level `ℓ`. -/
@[simp, grind =]
theorem henryTimeSteps_apply (r₀ ℓ : ℕ) :
    henryTimeSteps r₀ ℓ = r₀ * 2 ^ ℓ :=
  rfl

/-- Time step size `τ_ℓ = T / r_ℓ` on temporal mesh level `ℓ` over time horizon `T` with `r₀`
coarse time steps. -/
noncomputable def henryTimeStepSize (T : ℝ) (r₀ ℓ : ℕ) : ℝ :=
  T / (henryTimeSteps r₀ ℓ : ℝ)

/-- Definitional unfolding of `henryTimeStepSize`. -/
theorem henryTimeStepSize_def (T : ℝ) (r₀ ℓ : ℕ) :
    henryTimeStepSize T r₀ ℓ = T / (henryTimeSteps r₀ ℓ : ℝ) :=
  rfl

/-- Evaluation of `henryTimeStepSize` in terms of `T`, `r₀`, and `ℓ`. -/
@[simp, grind =]
theorem henryTimeStepSize_apply (T : ℝ) (r₀ ℓ : ℕ) :
    henryTimeStepSize T r₀ ℓ = T / ((r₀ : ℝ) * (2 : ℝ) ^ ℓ) := by
  rw [henryTimeStepSize_def, henryTimeSteps_def]
  push_cast
  rfl

/-- Deterministic solver computational work `s_ℓ = c_work * n_ℓ * r_ℓ` per realization on level
`ℓ` with linear work constant `c_work` and `r₀` coarse time steps. -/
noncomputable def henryLevelWork (c_work : ℝ) (r₀ ℓ : ℕ) : ℝ :=
  c_work * (henryGridDofs ℓ : ℝ) * (henryTimeSteps r₀ ℓ : ℝ)

/-- Definitional unfolding of `henryLevelWork`. -/
theorem henryLevelWork_def (c_work : ℝ) (r₀ ℓ : ℕ) :
    henryLevelWork c_work r₀ ℓ = c_work * (henryGridDofs ℓ : ℝ) * (henryTimeSteps r₀ ℓ : ℝ) :=
  rfl

/-- Evaluation of `henryLevelWork` in terms of `c_work`, `r₀`, and `ℓ`. -/
@[simp, grind =]
theorem henryLevelWork_apply (c_work : ℝ) (r₀ ℓ : ℕ) :
    henryLevelWork c_work r₀ ℓ =
      c_work * (2 * (32 * (2 : ℝ) ^ ℓ + 1) * (16 * (2 : ℝ) ^ ℓ + 1)) *
        ((r₀ : ℝ) * (2 : ℝ) ^ ℓ) := by
  rw [henryLevelWork_def, henryGridDofs_def, henryTimeSteps_def]
  push_cast
  rfl

/-- Exact spatial degree-of-freedom counts `n_ℓ` for mesh levels `ℓ = 0, …, 5` in the adaptive
time-stepping benchmark table. -/
theorem henryGridDofs_table2 :
    henryGridDofs 0 = 1122 ∧ henryGridDofs 1 = 4290 ∧ henryGridDofs 2 = 16770 ∧
      henryGridDofs 3 = 66306 ∧ henryGridDofs 4 = 263682 ∧ henryGridDofs 5 = 1051650 := by
  norm_num [henryGridDofs_def]

/-- Exact time-step counts `r_ℓ` for mesh levels `ℓ = 0, …, 5` starting from `r₀ = 188` in the
adaptive time-stepping benchmark table. -/
theorem henryTimeSteps_table2 :
    henryTimeSteps 188 0 = 188 ∧ henryTimeSteps 188 1 = 376 ∧ henryTimeSteps 188 2 = 752 ∧
      henryTimeSteps 188 3 = 1504 ∧ henryTimeSteps 188 4 = 3008 ∧
      henryTimeSteps 188 5 = 6016 := by
  norm_num [henryTimeSteps_def]

/-- Exact time-step sizes `τ_ℓ = 6016 / r_ℓ` for mesh levels `ℓ = 0, …, 5` with `r₀ = 188` in the
adaptive time-stepping benchmark table. -/
theorem henryTimeStepSize_table2 :
    henryTimeStepSize 6016 188 0 = 32 ∧ henryTimeStepSize 6016 188 1 = 16 ∧
      henryTimeStepSize 6016 188 2 = 8 ∧ henryTimeStepSize 6016 188 3 = 4 ∧
      henryTimeStepSize 6016 188 4 = 2 ∧ henryTimeStepSize 6016 188 5 = 1 := by
  norm_num [henryTimeStepSize_def, henryTimeSteps_def]

/-- Closed-form polynomial expansion `n_ℓ = 1024 * 4^ℓ + 96 * 2^ℓ + 2` for the number of spatial
degrees of freedom on mesh level `ℓ`. -/
theorem henryGridDofs_eq_expanded (ℓ : ℕ) :
    henryGridDofs ℓ = 1024 * 4 ^ ℓ + 96 * 2 ^ ℓ + 2 := by
  have h4 : (4 : ℕ) ^ ℓ = (2 ^ ℓ) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [henryGridDofs_def, h4]
  ring

/-- Strict lower bound `1024 * 4^ℓ < n_ℓ` on the number of spatial degrees of freedom at level
`ℓ`. -/
theorem lower_bound_henryGridDofs (ℓ : ℕ) : 1024 * 4 ^ ℓ < henryGridDofs ℓ := by
  rw [henryGridDofs_eq_expanded]
  omega

/-- Upper bound `n_ℓ ≤ 1122 * 4^ℓ = n₀ * 4^ℓ` on the number of spatial degrees of freedom at
level `ℓ`. -/
theorem upper_bound_henryGridDofs (ℓ : ℕ) : henryGridDofs ℓ ≤ 1122 * 4 ^ ℓ := by
  have h24 : 2 ^ ℓ ≤ 4 ^ ℓ := Nat.pow_le_pow_left (by norm_num) ℓ
  have h14 : 1 ≤ 4 ^ ℓ := Nat.one_le_pow ℓ 4 (by norm_num)
  rw [henryGridDofs_eq_expanded]
  omega

/-- Sub-quadrupling bound `n_{ℓ + 1} < 4 * n_ℓ` between consecutive spatial refinement levels. -/
theorem henryGridDofs_succ_lt_four_mul (ℓ : ℕ) :
    henryGridDofs (ℓ + 1) < 4 * henryGridDofs ℓ := by
  rw [henryGridDofs_eq_expanded, henryGridDofs_eq_expanded, pow_succ, pow_succ]
  omega

/-- Asymptotic spatial refinement factor: `n_{ℓ + 1} / n_ℓ → 4` as `ℓ → ∞`. -/
theorem tendsto_henryGridDofs_ratio :
    Filter.Tendsto (fun ℓ ↦ (henryGridDofs (ℓ + 1) : ℝ) / (henryGridDofs ℓ : ℝ))
      Filter.atTop (nhds 4) := by
  have h_eq : (fun ℓ ↦ (henryGridDofs (ℓ + 1) : ℝ) / (henryGridDofs ℓ : ℝ)) =
      fun ℓ ↦ (4096 + 192 * (1 / 2 : ℝ) ^ ℓ + 2 * (1 / 4 : ℝ) ^ ℓ) /
        (1024 + 96 * (1 / 2 : ℝ) ^ ℓ + 2 * (1 / 4 : ℝ) ^ ℓ) := by
    ext ℓ
    have h4ne : (4 : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (by norm_num)
    have h24 : (2 : ℝ) ^ ℓ / (4 : ℝ) ^ ℓ = (1 / 2 : ℝ) ^ ℓ := by
      rw [← div_pow]
      norm_num
    have h14 : (1 : ℝ) / (4 : ℝ) ^ ℓ = (1 / 4 : ℝ) ^ ℓ := by
      rw [one_div_pow]
    rw [henryGridDofs_eq_expanded, henryGridDofs_eq_expanded]
    push_cast
    rw [pow_succ, pow_succ]
    have hden1 : (1024 * (4 : ℝ) ^ ℓ + 96 * (2 : ℝ) ^ ℓ + 2 : ℝ) ≠ 0 := by positivity
    have hden2 :
        (1024 + 96 * ((2 : ℝ) ^ ℓ / (4 : ℝ) ^ ℓ) + 2 * (1 / (4 : ℝ) ^ ℓ) : ℝ) ≠ 0 := by
      positivity
    calc
      (1024 * ((4 : ℝ) ^ ℓ * 4) + 96 * ((2 : ℝ) ^ ℓ * 2) + 2) /
          (1024 * (4 : ℝ) ^ ℓ + 96 * (2 : ℝ) ^ ℓ + 2)
        = (4096 + 192 * ((2 : ℝ) ^ ℓ / (4 : ℝ) ^ ℓ) + 2 * (1 / (4 : ℝ) ^ ℓ)) /
            (1024 + 96 * ((2 : ℝ) ^ ℓ / (4 : ℝ) ^ ℓ) + 2 * (1 / (4 : ℝ) ^ ℓ)) := by
          field_simp
          ring
      _ = (4096 + 192 * (1 / 2 : ℝ) ^ ℓ + 2 * (1 / 4 : ℝ) ^ ℓ) /
            (1024 + 96 * (1 / 2 : ℝ) ^ ℓ + 2 * (1 / 4 : ℝ) ^ ℓ) := by
          rw [h24, h14]
  rw [h_eq]
  have h12 : Filter.Tendsto (fun ℓ : ℕ ↦ (1 / 2 : ℝ) ^ ℓ) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h14 : Filter.Tendsto (fun ℓ : ℕ ↦ (1 / 4 : ℝ) ^ ℓ) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hnum : Filter.Tendsto
      (fun ℓ ↦ 4096 + 192 * (1 / 2 : ℝ) ^ ℓ + 2 * (1 / 4 : ℝ) ^ ℓ)
      Filter.atTop (nhds (4096 + 192 * 0 + 2 * 0)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul h12)).add (tendsto_const_nhds.mul h14)
  have hden : Filter.Tendsto
      (fun ℓ ↦ 1024 + 96 * (1 / 2 : ℝ) ^ ℓ + 2 * (1 / 4 : ℝ) ^ ℓ)
      Filter.atTop (nhds (1024 + 96 * 0 + 2 * 0)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul h12)).add (tendsto_const_nhds.mul h14)
  have hdiv : Filter.Tendsto
      (fun ℓ ↦ (4096 + 192 * (1 / 2 : ℝ) ^ ℓ + 2 * (1 / 4 : ℝ) ^ ℓ) /
        (1024 + 96 * (1 / 2 : ℝ) ^ ℓ + 2 * (1 / 4 : ℝ) ^ ℓ))
      Filter.atTop (nhds ((4096 + 192 * 0 + 2 * 0) / (1024 + 96 * 0 + 2 * 0))) :=
    hnum.div hden (by norm_num)
  have h4 : ((4096 + 192 * 0 + 2 * 0) / (1024 + 96 * 0 + 2 * 0) : ℝ) = 4 := by norm_num
  rwa [h4] at hdiv

/-- Halving of the temporal step size under level refinement: `τ_{ℓ + 1} = τ_ℓ / 2`. -/
theorem henryTimeStepSize_succ (T : ℝ) (r₀ ℓ : ℕ) :
    henryTimeStepSize T r₀ (ℓ + 1) = henryTimeStepSize T r₀ ℓ / 2 := by
  rw [henryTimeStepSize_def, henryTimeStepSize_def, henryTimeSteps_def, henryTimeSteps_def]
  push_cast
  rw [pow_succ, ← mul_assoc, div_div]

/-- Nonnegativity and `O(2^{(d + 1) γ ℓ})` upper bound for deterministic per-sample solver work
with `d = 2` and `γ = 1`. -/
theorem henryLevelWork_nonneg_and_le {c_work : ℝ} (hc : 0 ≤ c_work) (r₀ ℓ : ℕ) :
    0 ≤ henryLevelWork c_work r₀ ℓ ∧
      henryLevelWork c_work r₀ ℓ ≤
        (c_work * 1122 * (r₀ : ℝ)) * (2 : ℝ) ^ (((2 : ℝ) + 1) * (1 : ℝ) * (ℓ : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rw [henryLevelWork_def]
    positivity
  · have h_upper : (henryGridDofs ℓ : ℝ) ≤ 1122 * (4 : ℝ) ^ ℓ := by
      exact_mod_cast upper_bound_henryGridDofs ℓ
    have h_rpow : (2 : ℝ) ^ (((2 : ℝ) + 1) * (1 : ℝ) * (ℓ : ℝ)) = (4 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ := by
      have h_exp : ((2 : ℝ) + 1) * (1 : ℝ) * (ℓ : ℝ) = (3 : ℝ) * (ℓ : ℝ) := by ring
      rw [h_exp, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      have h_base : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
      rw [h_base]
      have h_pow : (8 : ℝ) ^ ℓ = (4 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ := by
        rw [← mul_pow]
        norm_num
      exact h_pow
    rw [henryLevelWork_def, henryTimeSteps_def, h_rpow]
    push_cast
    have h_prod : c_work * (henryGridDofs ℓ : ℝ) * ((r₀ : ℝ) * (2 : ℝ) ^ ℓ) ≤
        c_work * (1122 * (4 : ℝ) ^ ℓ) * ((r₀ : ℝ) * (2 : ℝ) ^ ℓ) := by
      gcongr
    calc
      c_work * (henryGridDofs ℓ : ℝ) * ((r₀ : ℝ) * (2 : ℝ) ^ ℓ)
        ≤ c_work * (1122 * (4 : ℝ) ^ ℓ) * ((r₀ : ℝ) * (2 : ℝ) ^ ℓ) := h_prod
      _ = (c_work * 1122 * (r₀ : ℝ)) * ((4 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ) := by ring

/-- Asymptotic per-sample work growth factor: `s_{ℓ + 1} / s_ℓ → 8` as `ℓ → ∞` for `0 < c_work`
and `0 < r₀`. -/
theorem tendsto_henryLevelWork_ratio {c_work : ℝ} (hc : 0 < c_work) {r₀ : ℕ} (hr₀ : 0 < r₀) :
    Filter.Tendsto (fun ℓ ↦ henryLevelWork c_work r₀ (ℓ + 1) / henryLevelWork c_work r₀ ℓ)
      Filter.atTop (nhds 8) := by
  have h_eq : (fun ℓ ↦ henryLevelWork c_work r₀ (ℓ + 1) / henryLevelWork c_work r₀ ℓ) =
      fun ℓ ↦ 2 * ((henryGridDofs (ℓ + 1) : ℝ) / (henryGridDofs ℓ : ℝ)) := by
    ext ℓ
    have hc_ne : c_work ≠ 0 := hc.ne'
    have hr₀_ne : (r₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr₀.ne'
    have h2_ne : (2 : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (by norm_num)
    rw [henryLevelWork_def, henryLevelWork_def, henryTimeSteps_def, henryTimeSteps_def]
    push_cast
    rw [pow_succ]
    field_simp [hc_ne, hr₀_ne, h2_ne]
  rw [h_eq]
  have h_lim : Filter.Tendsto
      (fun ℓ ↦ 2 * ((henryGridDofs (ℓ + 1) : ℝ) / (henryGridDofs ℓ : ℝ)))
      Filter.atTop (nhds (2 * 4)) :=
    tendsto_const_nhds.mul tendsto_henryGridDofs_ratio
  have h8 : (2 * 4 : ℝ) = 8 := by norm_num
  rwa [h8] at h_lim

end Papers.arxiv_2302_07804

end
