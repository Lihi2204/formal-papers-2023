module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somya Singh, Fady Alajaji, and Bahman
   Gharesifard, "Generating Preferential Attachment Graphs via a Pólya Urn with Expanding Colors",
   arXiv:2308.10197v2, https://arxiv.org/abs/2308.10197, DOI: https://doi.org/10.1017/nws.2024.3.
   Original paper copyright (c) 2023 Somya Singh, Fady Alajaji, and Bahman Gharesifard, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10197.DegreeDistribution
public import Papers.arxiv_2308_10197.GrowingGraph

/-!
# Vertex-Degree Laws, Birth-Time Distributions, and Joint Witnesses (`arxiv-2308.10197`)

Formalizes standard-unit-vector draw laws, degree-form marginal probability mass functions for
$d_{j,t} = 1 + N_{j,t}$, closed-form analytical identities and summation formulas for expected and
empirical birth times $\overline{b}_t(k)$ and $b_t(k)$, piecewise branch evaluations of the
simulation schedules $f(t)$ and $g(t)$, and joint intended-domain non-vacuity witnesses for Somya
Singh, Fady Alajaji, and Bahman Gharesifard, *Generating Preferential Attachment Graphs via a Pólya
Urn with Expanding Colors* (`main.tex`, Sections 2–4).

## Main declarations

- **Standard-unit-vector draw & conditional laws**:
  `Papers.arxiv_2308_10197.existsUnique_drawVec_eq_single`,
  `Papers.arxiv_2308_10197.setOf_drawVec_eq_single`,
  `Papers.arxiv_2308_10197.condExp_drawVec_eq_single_urnRatio`,
  `Papers.arxiv_2308_10197.condExp_drawVec_eq_single`,
  `Papers.arxiv_2308_10197.cond_drawVec_eq_single_urnRatio`,
  `Papers.arxiv_2308_10197.cond_drawVec_eq_single`.
- **Degree-form marginal PMFs**:
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_zero`,
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_eq_zero_of_gt`,
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_eq_pmfFormula`,
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_eq_of_pos`,
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_eq_one_case`,
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_const_eq`,
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_const_eq_of_pos`,
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_const_eq_one_case`,
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_one_eq`,
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_one_eq_of_pos`,
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_one_eq_one_case`.
- **Birth-time identities & schedule branch evaluations**:
  `Papers.arxiv_2308_10197.expectedBirthTime_zero`,
  `Papers.arxiv_2308_10197.expectedBirthTime_eq_zero_of_gt`,
  `Papers.arxiv_2308_10197.expectedBirthTime_eq_sum_pmfFormula`,
  `Papers.arxiv_2308_10197.expectedBirthTime_const_eq_sum_pmfFormulaConst`,
  `Papers.arxiv_2308_10197.expectedBirthTime_one_eq_sum_pmfFormulaOne`,
  `Papers.arxiv_2308_10197.sum_expectedBirthTime_eq_sum_birth_times`,
  `Papers.arxiv_2308_10197.sum_expectedBirthTime_eq`,
  `Papers.arxiv_2308_10197.avgBirthTime_eq_sum_indicator_div`,
  `Papers.arxiv_2308_10197.avgBirthTime_denom_pos_of_exists_vertexDegree`,
  `Papers.arxiv_2308_10197.stepSchedule_eq_of_lt_1000`,
  `Papers.arxiv_2308_10197.stepSchedule_eq_of_ge_1000_lt_2500`,
  `Papers.arxiv_2308_10197.stepSchedule_eq_of_ge_2500`,
  `Papers.arxiv_2308_10197.contSchedule_eq_of_le_1000`,
  `Papers.arxiv_2308_10197.contSchedule_eq_of_ge_1000_le_2000`,
  `Papers.arxiv_2308_10197.contSchedule_eq_of_ge_2000_le_3000`,
  `Papers.arxiv_2308_10197.contSchedule_eq_of_ge_3000_le_4000`,
  `Papers.arxiv_2308_10197.contSchedule_eq_of_ge_4000`,
  `Papers.arxiv_2308_10197.antitone_contSchedule`.
- **Joint intended-domain non-vacuity witnesses**:
  `Papers.arxiv_2308_10197.simulationSchedules_threeThousand_joint_witness`,
  `Papers.arxiv_2308_10197.polyaGraph_three_varying_and_one_witness`.

## Source correspondence

- Standard unit draw vector & vector-form conditional probabilities (Eq. (1), line 152; Eq. (6),
  lines 197–201): `Papers.arxiv_2308_10197.existsUnique_drawVec_eq_single`,
  `Papers.arxiv_2308_10197.setOf_drawVec_eq_single`,
  `Papers.arxiv_2308_10197.condExp_drawVec_eq_single_urnRatio`,
  `Papers.arxiv_2308_10197.condExp_drawVec_eq_single`,
  `Papers.arxiv_2308_10197.cond_drawVec_eq_single_urnRatio`,
  `Papers.arxiv_2308_10197.cond_drawVec_eq_single`.
- Degree-form marginal laws for $d_{j,t} = 1 + N_{j,t}$ (Section 3, lines 257–369):
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_zero`,
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_eq_zero_of_gt`,
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_eq_pmfFormula`,
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_eq_of_pos`,
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_eq_one_case`,
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_const_eq`,
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_one_eq`,
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_one_eq_of_pos`,
  `Papers.arxiv_2308_10197.measureReal_vertexDegree_one_eq_one_case`.
- Expected birth time $\overline{b}_t(k)$, empirical average birth time $b_t(k)$, and simulation
  schedules $f(t), g(t)$ (Section 4, Definition 1, Eqs. (24)–(26), lines 455–469, 626–640):
  `Papers.arxiv_2308_10197.expectedBirthTime_zero`,
  `Papers.arxiv_2308_10197.expectedBirthTime_eq_zero_of_gt`,
  `Papers.arxiv_2308_10197.expectedBirthTime_eq_sum_pmfFormula`,
  `Papers.arxiv_2308_10197.expectedBirthTime_const_eq_sum_pmfFormulaConst`,
  `Papers.arxiv_2308_10197.expectedBirthTime_one_eq_sum_pmfFormulaOne`,
  `Papers.arxiv_2308_10197.sum_expectedBirthTime_eq_sum_birth_times`,
  `Papers.arxiv_2308_10197.sum_expectedBirthTime_eq`,
  `Papers.arxiv_2308_10197.avgBirthTime_eq_sum_indicator_div`,
  `Papers.arxiv_2308_10197.avgBirthTime_denom_pos_of_exists_vertexDegree`,
  `Papers.arxiv_2308_10197.stepSchedule_eq_of_lt_1000`,
  `Papers.arxiv_2308_10197.stepSchedule_eq_of_ge_1000_lt_2500`,
  `Papers.arxiv_2308_10197.stepSchedule_eq_of_ge_2500`,
  `Papers.arxiv_2308_10197.contSchedule_eq_of_le_1000`,
  `Papers.arxiv_2308_10197.contSchedule_eq_of_ge_1000_le_2000`,
  `Papers.arxiv_2308_10197.contSchedule_eq_of_ge_2000_le_3000`,
  `Papers.arxiv_2308_10197.contSchedule_eq_of_ge_3000_le_4000`,
  `Papers.arxiv_2308_10197.contSchedule_eq_of_ge_4000`,
  `Papers.arxiv_2308_10197.antitone_contSchedule`.

## Implementation notes

For the unit-reinforcement specialization $\Delta_n = 1$ (Corollary 2, Eq. (17)), the degree-form
theorems `Papers.arxiv_2308_10197.measureReal_vertexDegree_one_eq`,
`Papers.arxiv_2308_10197.measureReal_vertexDegree_one_eq_of_pos`, and
`Papers.arxiv_2308_10197.measureReal_vertexDegree_one_eq_one_case` use the repaired Gamma-function
formula `Papers.arxiv_2308_10197.pmfFormulaOne` (restoring $p \notin \{i_1, \dots, i_k\}$ for
$k \ge 1$ and the exact factorization $2^{t-j+1}\Gamma(t) / \Gamma(j-1)$ for $k = 0, j \ge 2$ with
$0$ at $j = 1$; see `README.md#formalization-notes` and
`Papers/arxiv_2308_10197/DegreeDistribution.lean`).
-/

public section
noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory
open scoped Graph

namespace Papers.arxiv_2308_10197

/-! ### Standard Unit Draw Vector and Vector-Form Conditional Laws -/

private lemma drawVec_eq_single_iff_drawnColor {t : ℕ} (ht : 1 ≤ t) (idx₀ : Fin t) (ω : UrnTraj) :
    drawVec t ω = Pi.single idx₀ 1 ↔ drawnColor t ω = idx₀.val + 1 := by
  constructor
  · intro hvec
    have h1 : drawVec t ω idx₀ = 1 := by rw [hvec, Pi.single_eq_same]
    rw [drawVec_apply, drawIndicator_def] at h1
    simp only [ht, true_and] at h1
    split_ifs at h1 with hcol
    · exact hcol
    · norm_num at h1
  · intro hcol
    ext idx
    rw [drawVec_apply, drawIndicator_def]
    simp only [ht, true_and, hcol]
    by_cases h : idx = idx₀
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, ite_eq_right_iff]
      intro heq
      exact (h (Fin.ext (Nat.succ.inj heq.symm))).elim

/-- For every step `t ≥ 1` and trajectory `ω`, the draw vector `drawVec t ω` is a standard unit
vector `Pi.single idx 1` in `Fin t → ℝ` for a unique coordinate `idx : Fin t`. -/
theorem existsUnique_drawVec_eq_single {t : ℕ} (ht : 1 ≤ t) (ω : UrnTraj) :
    ∃! idx : Fin t, drawVec t ω = Pi.single idx 1 := by
  have hlo : 1 ≤ drawnColor t ω := one_le_drawnColor ht ω
  have hhi : drawnColor t ω ≤ t := drawnColor_le ht ω
  let idx₀ : Fin t := ⟨drawnColor t ω - 1, by omega⟩
  have hidx₀ : idx₀.val + 1 = drawnColor t ω := by dsimp [idx₀]; omega
  refine ⟨idx₀, (drawVec_eq_single_iff_drawnColor ht idx₀ ω).mpr hidx₀.symm, fun idx hvec ↦ ?_⟩
  have hcol : drawnColor t ω = idx.val + 1 := (drawVec_eq_single_iff_drawnColor ht idx ω).mp hvec
  exact Fin.ext (by dsimp [idx₀]; omega)

/-- For `1 ≤ j ≤ t`, the vector event `{ω | drawVec t ω = Pi.single ⟨j - 1, _⟩ 1}` coincides with
the scalar draw-indicator event `{ω | drawIndicator t j ω = 1}`. -/
theorem setOf_drawVec_eq_single {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) :
    {ω : UrnTraj | drawVec t ω = Pi.single ⟨j - 1, by omega⟩ 1} =
      {ω | drawIndicator t j ω = 1} := by
  have ht : 1 ≤ t := hj.trans hjt
  have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel hj
  ext ω
  simp only [Set.mem_ofPred_eq, drawVec_eq_single_iff_drawnColor ht, drawIndicator_def, ht,
    true_and, hj_eq]
  split_ifs with hcol <;> [simp [hcol]; norm_num [hcol]]

private lemma indicator_drawVec_eq_single_eq_drawIndicator {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) :
    {ω : UrnTraj | drawVec t ω = Pi.single ⟨j - 1, by omega⟩ 1}.indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ drawIndicator t j ω := by
  rw [setOf_drawVec_eq_single hj hjt]
  ext ω
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases h : drawIndicator t j ω = 1
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim, h]
  · rcases drawIndicator_eq_zero_or_one t j ω with h0 | h1
    · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, h0]
    · exact absurd h1 h

/-- Under positive reinforcements `Δ k > 0` (`k ≥ 1`), the conditional expectation of the indicator
of `{drawVec t ω = Pi.single ⟨j - 1, _⟩ 1}` given `historyMeasurableSpace (t - 1)` equals
`urnRatio Δ j (t - 1)` almost surely for `1 ≤ j ≤ t`. -/
theorem condExp_drawVec_eq_single_urnRatio {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) :
    condExp (historyMeasurableSpace (t - 1)) (polyaUrnMeasure Δ)
        ({ω : UrnTraj | drawVec t ω = Pi.single ⟨j - 1, by omega⟩ 1}.indicator (fun _ ↦ (1 : ℝ)))
      =ᵐ[polyaUrnMeasure Δ] fun ω ↦ urnRatio Δ j (t - 1) ω := by
  rw [indicator_drawVec_eq_single_eq_drawIndicator hj hjt]
  exact condExp_drawIndicator_eq_urnRatio hΔ hj hjt

/-- Under positive reinforcements `Δ k > 0` (`k ≥ 1`), the conditional expectation of the indicator
of `{drawVec t ω = Pi.single ⟨j - 1, _⟩ 1}` given past draw vectors `historyMeasurableSpace (t - 1)`
equals `(1 + ∑ n ∈ Icc j (t - 1), Δ n * drawIndicator n j) / (t + ∑ k ∈ Icc 1 (t - 1), Δ k)` almost
surely for `1 ≤ j ≤ t`. -/
theorem condExp_drawVec_eq_single {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) :
    condExp (historyMeasurableSpace (t - 1)) (polyaUrnMeasure Δ)
        ({ω : UrnTraj | drawVec t ω = Pi.single ⟨j - 1, by omega⟩ 1}.indicator (fun _ ↦ (1 : ℝ)))
      =ᵐ[polyaUrnMeasure Δ]
      fun ω ↦ (1 + ∑ n ∈ Finset.Icc j (t - 1), Δ n * drawIndicator n j ω) /
        ((t : ℝ) + ∑ k ∈ Finset.Icc 1 (t - 1), Δ k) := by
  rw [indicator_drawVec_eq_single_eq_drawIndicator hj hjt]
  exact condExp_drawIndicator hΔ hj hjt

/-- Under positive reinforcements `Δ k > 0` (`k ≥ 1`) and any valid draw history
`drawHistoryEvent c`, the conditional probability that `drawVec t` equals the `j`-th standard unit
vector (`1 ≤ j ≤ t`) equals `urnRatio Δ j (t - 1) ω₀` for any `ω₀ ∈ drawHistoryEvent c`. -/
theorem cond_drawVec_eq_single_urnRatio {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t)
    {c : Fin (t - 1) → ℕ} (hc : ∀ r : Fin (t - 1), c r ∈ Finset.Icc 1 (r.val + 1))
    {ω₀ : UrnTraj} (hω₀ : ω₀ ∈ drawHistoryEvent c) :
    (ProbabilityTheory.cond (polyaUrnMeasure Δ) (drawHistoryEvent c)).real
        {ω | drawVec t ω = Pi.single ⟨j - 1, by omega⟩ 1} = urnRatio Δ j (t - 1) ω₀ := by
  rw [setOf_drawVec_eq_single hj hjt]
  exact cond_drawIndicator_eq_urnRatio hΔ hj hjt hc hω₀

/-- Under positive reinforcements `Δ k > 0` (`k ≥ 1`) and any valid draw history
`drawHistoryEvent c`, the conditional probability that `drawVec t` equals the `j`-th standard unit
vector (`1 ≤ j ≤ t`) is given in closed form by the past reinforcement count of color `j` divided by
`t + ∑ k ∈ Icc 1 (t - 1), Δ k`. -/
theorem cond_drawVec_eq_single {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t)
    {c : Fin (t - 1) → ℕ} (hc : ∀ r : Fin (t - 1), c r ∈ Finset.Icc 1 (r.val + 1)) :
    (ProbabilityTheory.cond (polyaUrnMeasure Δ) (drawHistoryEvent c)).real
        {ω | drawVec t ω = Pi.single ⟨j - 1, by omega⟩ 1} =
      (1 + ∑ r : Fin (t - 1), if j ≤ r.val + 1 ∧ c r = j then Δ (r.val + 1) else 0) /
        ((t : ℝ) + ∑ k ∈ Finset.Icc 1 (t - 1), Δ k) := by
  rw [setOf_drawVec_eq_single hj hjt]
  exact cond_drawIndicator_eq hΔ hj hjt hc

/-! ### Degree-Form Marginal Probability Mass Functions for `vertexDegree` -/

/-- Every active vertex `1 ≤ j ≤ t + 1` in `polyaGraph t` has degree at least `1`, so the event
`{ω | vertexDegree j t ω = 0}` has probability `0`. -/
theorem measureReal_vertexDegree_zero (Δ : ℕ → ℝ) {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t + 1) :
    (polyaUrnMeasure Δ).real {ω | vertexDegree j t ω = 0} = 0 := by
  have hemp : {ω : UrnTraj | vertexDegree j t ω = 0} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [vertexDegree_eq_one_add_drawCount hj hjt ω]
    omega
  rw [hemp, measureReal_empty]

/-- For `1 ≤ j ≤ t` and `k > t - j + 2`, the event `{ω | vertexDegree j t ω = k}` has probability
`0` because vertex `j` can be drawn at most `t - j + 1` times up to time `t`. -/
theorem measureReal_vertexDegree_eq_zero_of_gt (Δ : ℕ → ℝ) {t j k : ℕ}
    (hj : 1 ≤ j) (hjt : j ≤ t) (hkt : t - j + 2 < k) :
    (polyaUrnMeasure Δ).real {ω | vertexDegree j t ω = k} = 0 := by
  have hemp : {ω : UrnTraj | vertexDegree j t ω = k} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [vertexDegree_eq_one_add_drawCount hj (hjt.trans (Nat.le_succ t)) ω]
    have hle := drawCount_le hj hjt ω
    omega
  rw [hemp, measureReal_empty]

/-- Closed-form marginal probability mass function for `vertexDegree j t` at `k + 1` under positive
time-varying reinforcements `Δ n > 0` (`n ≥ 1`), valid for `1 ≤ t`, `1 ≤ j ≤ t`, and all `k : ℕ`. -/
theorem measureReal_vertexDegree_eq_pmfFormula {Δ : ℕ → ℝ} (hΔ : ∀ n ≥ 1, 0 < Δ n)
    {t j : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) (k : ℕ) :
    (polyaUrnMeasure Δ).real {ω | vertexDegree j t ω = k + 1} = pmfFormula Δ j t k := by
  rw [vertexDegree_eq_iff_drawCount_eq hj (hjt.trans (Nat.le_succ t)),
    measureReal_drawCount_eq_pmfFormula hΔ ht hj hjt k]

/-- Explicit closed-form probability of `{ω | vertexDegree j t ω = k + 1}` for `1 ≤ k` (vanishing
for `k > t - j + 1`) under positive time-varying reinforcements `Δ n > 0` (`n ≥ 1`). -/
theorem measureReal_vertexDegree_eq_of_pos {Δ : ℕ → ℝ} (hΔ : ∀ n ≥ 1, 0 < Δ n)
    {t j k : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) (hk : 1 ≤ k) :
    (polyaUrnMeasure Δ).real {ω | vertexDegree j t ω = k + 1} =
      ∑ i ∈ drawTimeTuples j k t,
        ((∏ a : Fin k, (1 + ∑ b ∈ Finset.univ.filter (· < a), Δ (i b))) *
          (∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
            ((p - 1 : ℝ) + ∑ l ∈ (Finset.Icc 1 (p - 1)).filter (· ∉ tupleRange i), Δ l))) /
          (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((n + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 n, Δ m)) := by
  rw [vertexDegree_eq_iff_drawCount_eq hj (hjt.trans (Nat.le_succ t)),
    measureReal_drawCount_eq_of_pos hΔ ht hj hjt hk]

/-- Explicit closed-form probability of `{ω | vertexDegree j t ω = 1}` (`k = 0` draws) under
positive time-varying reinforcements `Δ n > 0` (`n ≥ 1`). -/
theorem measureReal_vertexDegree_eq_one_case {Δ : ℕ → ℝ} (hΔ : ∀ n ≥ 1, 0 < Δ n)
    {t j : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) :
    (polyaUrnMeasure Δ).real {ω | vertexDegree j t ω = 1} =
      (∏ p ∈ Finset.Icc j t, ((p - 1 : ℝ) + ∑ l ∈ Finset.Icc 1 (p - 1), Δ l)) /
        (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((n + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 n, Δ m)) := by
  have hev := vertexDegree_eq_iff_drawCount_eq (k := 0) hj (hjt.trans (Nat.le_succ t))
  rw [zero_add] at hev
  rw [hev, measureReal_drawCount_eq_zero_case hΔ ht hj hjt]

/-- Closed-form marginal probability mass function for `vertexDegree j t` at `k + 1` under constant
positive reinforcement `Δ n = δ > 0` (`n ≥ 1`). -/
theorem measureReal_vertexDegree_const_eq {Δ : ℕ → ℝ} {δ : ℝ} (hΔ : ∀ n ≥ 1, Δ n = δ)
    (hδ : 0 < δ) {t j : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) (k : ℕ) :
    (polyaUrnMeasure Δ).real {ω | vertexDegree j t ω = k + 1} = pmfFormulaConst δ j t k := by
  rw [vertexDegree_eq_iff_drawCount_eq hj (hjt.trans (Nat.le_succ t)),
    measureReal_drawCount_const_eq hΔ hδ ht hj hjt k]

/-- Explicit closed-form probability of `{ω | vertexDegree j t ω = k + 1}` for `1 ≤ k` under
constant positive reinforcement `Δ n = δ > 0` (`n ≥ 1`). -/
theorem measureReal_vertexDegree_const_eq_of_pos {Δ : ℕ → ℝ} {δ : ℝ} (hΔ : ∀ n ≥ 1, Δ n = δ)
    (hδ : 0 < δ) {t j k : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) (hk : 1 ≤ k) :
    (polyaUrnMeasure Δ).real {ω | vertexDegree j t ω = k + 1} =
      ∑ i ∈ drawTimeTuples j k t,
        ((∏ a : Fin k, (1 + (a.val : ℝ) * δ)) *
          (∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
            ((p - 1 : ℝ) * (δ + 1) - δ * ∑ l : Fin k, if i l ≤ p - 1 then (1 : ℝ) else 0))) /
          (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((δ + 1) * (n : ℝ) + 1)) := by
  rw [vertexDegree_eq_iff_drawCount_eq hj (hjt.trans (Nat.le_succ t)),
    measureReal_drawCount_const_eq_of_pos hΔ hδ ht hj hjt hk]

/-- Explicit closed-form probability of `{ω | vertexDegree j t ω = 1}` (`k = 0` draws) under
constant positive reinforcement `Δ n = δ > 0` (`n ≥ 1`). -/
theorem measureReal_vertexDegree_const_eq_one_case {Δ : ℕ → ℝ} {δ : ℝ} (hΔ : ∀ n ≥ 1, Δ n = δ)
    (hδ : 0 < δ) {t j : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) :
    (polyaUrnMeasure Δ).real {ω | vertexDegree j t ω = 1} =
      (∏ p ∈ Finset.Icc j t, (p - 1 : ℝ) * (δ + 1)) /
        (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((δ + 1) * (n : ℝ) + 1)) := by
  have hev := vertexDegree_eq_iff_drawCount_eq (k := 0) hj (hjt.trans (Nat.le_succ t))
  rw [zero_add] at hev
  rw [hev, measureReal_drawCount_const_eq_zero_case hΔ hδ ht hj hjt]

/-- Repaired Gamma-function marginal probability mass function for `vertexDegree j t` at `k + 1`
when `Δ n = 1` for all `n ≥ 1`. -/
theorem measureReal_vertexDegree_one_eq {Δ : ℕ → ℝ} (hΔ : ∀ n ≥ 1, Δ n = 1) {t j : ℕ}
    (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) (k : ℕ) :
    (polyaUrnMeasure Δ).real {ω | vertexDegree j t ω = k + 1} = pmfFormulaOne j t k := by
  rw [vertexDegree_eq_iff_drawCount_eq hj (hjt.trans (Nat.le_succ t)),
    measureReal_drawCount_one_eq hΔ ht hj hjt k]

/-- Repaired explicit Gamma-function formula for `{ω | vertexDegree j t ω = k + 1}` with `1 ≤ k`
when `Δ n = 1` for all `n ≥ 1`. -/
theorem measureReal_vertexDegree_one_eq_of_pos {Δ : ℕ → ℝ} (hΔ : ∀ n ≥ 1, Δ n = 1)
    {t j k : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) (hk : 1 ≤ k) :
    (polyaUrnMeasure Δ).real {ω | vertexDegree j t ω = k + 1} =
      ∑ i ∈ drawTimeTuples j k t,
        (Real.Gamma ((k : ℝ) + 1) * ∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
          (2 * (p - 1 : ℝ) - ∑ l : Fin k, if i l ≤ p - 1 then (1 : ℝ) else 0)) /
          (∏ n ∈ Finset.Icc (j - 1) (t - 1), (2 * (n : ℝ) + 1)) := by
  rw [vertexDegree_eq_iff_drawCount_eq hj (hjt.trans (Nat.le_succ t)),
    measureReal_drawCount_one_eq_of_pos hΔ ht hj hjt hk]

/-- Repaired explicit Gamma-function formula for `{ω | vertexDegree j t ω = 1}` (`k = 0` draws)
when `Δ n = 1` for all `n ≥ 1`, vanishing at `j = 1` and equal to
`2 ^ (t - j + 1) * Γ(t) / (Γ(j - 1) * ∏ n ∈ Icc (j - 1) (t - 1), (2n + 1))` for `2 ≤ j ≤ t`. -/
theorem measureReal_vertexDegree_one_eq_one_case {Δ : ℕ → ℝ} (hΔ : ∀ n ≥ 1, Δ n = 1)
    {t j : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) :
    (polyaUrnMeasure Δ).real {ω | vertexDegree j t ω = 1} =
      if j = 1 then 0 else (2 ^ (t - j + 1) * Real.Gamma (t : ℝ)) /
        (Real.Gamma ((j - 1 : ℕ) : ℝ) * ∏ n ∈ Finset.Icc (j - 1) (t - 1), (2 * (n : ℝ) + 1)) := by
  have hev := vertexDegree_eq_iff_drawCount_eq (k := 0) hj (hjt.trans (Nat.le_succ t))
  rw [zero_add] at hev
  rw [hev, measureReal_drawCount_one_eq_zero_case hΔ ht hj hjt]

/-! ### Closed-Form Birth-Time Identities and Simulation Schedules -/

/-- At degree `k = 0`, `expectedBirthTime Δ t 0 = 0` because every vertex `1 ≤ j ≤ t` has positive
degree at time `t`. -/
@[simp] theorem expectedBirthTime_zero (Δ : ℕ → ℝ) (t : ℕ) : expectedBirthTime Δ t 0 = 0 := by
  rw [expectedBirthTime_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjt⟩
  rw [measureReal_vertexDegree_zero Δ hj1 (hjt.trans (Nat.le_succ t)), mul_zero]

/-- For `k > t`, `expectedBirthTime Δ t k = 0`: vertex `j = 1` has birth time `j - 1 = 0`, while
every vertex `2 ≤ j ≤ t` satisfies `vertexDegree j t ω ≤ t - j + 2 ≤ t < k`. -/
theorem expectedBirthTime_eq_zero_of_gt (Δ : ℕ → ℝ) {t k : ℕ} (htk : t < k) :
    expectedBirthTime Δ t k = 0 := by
  rw [expectedBirthTime_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjt⟩
  rcases eq_or_ne j 1 with rfl | hj_ne
  · simp
  · rw [measureReal_vertexDegree_eq_zero_of_gt Δ hj1 hjt (by omega), mul_zero]

/-- Closed-form analytical expression for `expectedBirthTime Δ t k` (`1 ≤ t`, `1 ≤ k`) in terms of
`pmfFormula Δ j t (k - 1)` under positive reinforcements `Δ n > 0` (`n ≥ 1`). -/
theorem expectedBirthTime_eq_sum_pmfFormula {Δ : ℕ → ℝ} (hΔ : ∀ n ≥ 1, 0 < Δ n)
    {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    expectedBirthTime Δ t k =
      ∑ j ∈ Finset.Icc 1 t, ((j - 1 : ℕ) : ℝ) * pmfFormula Δ j t (k - 1) := by
  rw [expectedBirthTime_eq_sum_drawCount Δ t hk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjt⟩
  rw [measureReal_drawCount_eq_pmfFormula hΔ ht hj1 hjt (k - 1)]

/-- Closed-form analytical expression for `expectedBirthTime Δ t k` (`1 ≤ t`, `1 ≤ k`) under
constant positive reinforcement `Δ n = δ > 0` (`n ≥ 1`). -/
theorem expectedBirthTime_const_eq_sum_pmfFormulaConst {Δ : ℕ → ℝ} {δ : ℝ}
    (hΔ : ∀ n ≥ 1, Δ n = δ) (hδ : 0 < δ) {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    expectedBirthTime Δ t k =
      ∑ j ∈ Finset.Icc 1 t, ((j - 1 : ℕ) : ℝ) * pmfFormulaConst δ j t (k - 1) := by
  rw [expectedBirthTime_eq_sum_drawCount Δ t hk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjt⟩
  rw [measureReal_drawCount_const_eq hΔ hδ ht hj1 hjt (k - 1)]

/-- Closed-form analytical expression for `expectedBirthTime Δ t k` (`1 ≤ t`, `1 ≤ k`) under unit
reinforcement `Δ n = 1` (`n ≥ 1`) in terms of the repaired formula `pmfFormulaOne`. -/
theorem expectedBirthTime_one_eq_sum_pmfFormulaOne {Δ : ℕ → ℝ}
    (hΔ : ∀ n ≥ 1, Δ n = 1) {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    expectedBirthTime Δ t k =
      ∑ j ∈ Finset.Icc 1 t, ((j - 1 : ℕ) : ℝ) * pmfFormulaOne j t (k - 1) := by
  rw [expectedBirthTime_eq_sum_drawCount Δ t hk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjt⟩
  rw [measureReal_drawCount_one_eq hΔ ht hj1 hjt (k - 1)]

private lemma sum_measureReal_vertexDegree_Icc_eq_one_of_two_le (Δ : ℕ → ℝ) {j t : ℕ}
    (hj2 : 2 ≤ j) (hjt : j ≤ t) :
    ∑ k ∈ Finset.Icc 1 t, (polyaUrnMeasure Δ).real {ω | vertexDegree j t ω = k} = 1 := by
  have hj1 : 1 ≤ j := by omega
  have ht1 : 1 ≤ t := hj1.trans hjt
  have hsub : Finset.Icc 1 (t - j + 2) ⊆ Finset.Icc 1 t := fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkt⟩
    exact Finset.mem_Icc.mpr ⟨hk1, by omega⟩
  rw [← Finset.sum_subset hsub (fun k hk hnot ↦ by
    have hk_hi : t - j + 2 < k := by
      rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨hk1, Nat.le_of_not_lt hle⟩)
    exact measureReal_vertexDegree_eq_zero_of_gt Δ hj1 hjt hk_hi)]
  have hbij : ∑ k ∈ Finset.Icc 1 (t - j + 2),
        (polyaUrnMeasure Δ).real {ω | vertexDegree j t ω = k} =
      ∑ m ∈ Finset.Icc 0 (t - j + 1),
        (polyaUrnMeasure Δ).real {ω | vertexDegree j t ω = m + 1} := by
    refine (Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨_, hmt⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ hab; omega
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkt⟩
      exact ⟨k - 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
  rw [hbij, sum_measureReal_vertexDegree_eq_one Δ ht1 hj1 hjt]

/-- Summing `expectedBirthTime Δ t k` over `1 ≤ k ≤ t` recovers the deterministic sum of vertex
birth times `∑ j ∈ Icc 1 t, (j - 1)` for every reinforcement schedule `Δ` and time `t`. -/
theorem sum_expectedBirthTime_eq_sum_birth_times (Δ : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, expectedBirthTime Δ t k =
      ∑ j ∈ Finset.Icc 1 t, ((j - 1 : ℕ) : ℝ) := by
  simp_rw [expectedBirthTime_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← Finset.mul_sum]
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjt⟩
  rcases eq_or_ne j 1 with rfl | hj_ne
  · simp
  · rw [sum_measureReal_vertexDegree_Icc_eq_one_of_two_le Δ (by omega) hjt, mul_one]

/-- Total expected birth time across degrees `1 ≤ k ≤ t` equals `t * (t - 1) / 2` independently of
the reinforcement schedule `Δ`. -/
theorem sum_expectedBirthTime_eq (Δ : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, expectedBirthTime Δ t k = (t : ℝ) * ((t - 1 : ℕ) : ℝ) / 2 := by
  rw [sum_expectedBirthTime_eq_sum_birth_times]
  induction t with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos s), ih]
    cases s with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

/-- For `1 ≤ k`, the empirical average birth time `avgBirthTime t k ω` equals the weighted indicator
ratio `∑ j ∈ Icc 1 t, (j - 1) * (𝟙(∑ n ∈ Icc j t, Z_{j,n} = k - 1) / ∑ j' ∈ Icc 1 t, 𝟙(...))`
written directly in terms of the draw indicators `drawIndicator`. -/
theorem avgBirthTime_eq_sum_indicator_div {t k : ℕ} (hk : 1 ≤ k) (ω : UrnTraj) :
    avgBirthTime t k ω =
      ∑ j ∈ Finset.Icc 1 t, ((j - 1 : ℕ) : ℝ) *
        ((if ∑ n ∈ Finset.Icc j t, drawIndicator n j ω = ((k - 1 : ℕ) : ℝ) then (1 : ℝ) else 0) /
          ∑ j' ∈ Finset.Icc 1 t,
            if ∑ n ∈ Finset.Icc j' t, drawIndicator n j' ω = ((k - 1 : ℕ) : ℝ)
            then (1 : ℝ) else 0) := by
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  have heq_cond : ∀ m : ℕ,
      (drawCount m t ω = k - 1) ↔
        (∑ n ∈ Finset.Icc m t, drawIndicator n m ω = ((k - 1 : ℕ) : ℝ)) := by
    intro m
    rw [← cast_drawCount m t ω]
    exact Nat.cast_inj.symm
  rw [avgBirthTime_def, ite_eq_right_iff.mpr fun h0 ↦ (hk0 h0).elim]
  have hden : (∑ j' ∈ Finset.Icc 1 t, if drawCount j' t ω = k - 1 then (1 : ℝ) else 0) =
      ∑ j' ∈ Finset.Icc 1 t,
        if ∑ n ∈ Finset.Icc j' t, drawIndicator n j' ω = ((k - 1 : ℕ) : ℝ)
        then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun j' _ ↦ if_congr (heq_cond j') rfl rfl
  rw [hden, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [if_congr (heq_cond j) rfl rfl]
  split_ifs <;> ring

/-- Whenever at least one vertex `j ∈ {1, …, t}` has degree `k` (`1 ≤ k`) at time `t`, the count
denominator in `avgBirthTime t k ω` is strictly positive. -/
theorem avgBirthTime_denom_pos_of_exists_vertexDegree {t k : ℕ} (hk : 1 ≤ k) {ω : UrnTraj}
    (hne : ∃ j ∈ Finset.Icc 1 t, vertexDegree j t ω = k) :
    0 < ∑ j' ∈ Finset.Icc 1 t, if drawCount j' t ω = k - 1 then (1 : ℝ) else 0 := by
  rcases hne with ⟨j, hj, hdeg⟩
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjt⟩
  have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  have hmem : ω ∈ {ω' | vertexDegree j t ω' = (k - 1) + 1} := by
    simp only [Set.mem_ofPred_eq, hk_eq, hdeg]
  rw [vertexDegree_eq_iff_drawCount_eq hj1 (hjt.trans (Nat.le_succ t))] at hmem
  have hdc : drawCount j t ω = k - 1 := hmem
  have hle : (1 : ℝ) ≤ ∑ j' ∈ Finset.Icc 1 t, if drawCount j' t ω = k - 1 then (1 : ℝ) else 0 := by
    calc (1 : ℝ) = if drawCount j t ω = k - 1 then (1 : ℝ) else 0 := by
          rw [ite_eq_left_iff.mpr fun hn ↦ (hn hdc).elim]
      _ ≤ ∑ j' ∈ Finset.Icc 1 t, if drawCount j' t ω = k - 1 then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun j' ↦ if drawCount j' t ω = k - 1 then (1 : ℝ) else 0)
            (fun _ _ ↦ by split_ifs <;> norm_num) hj
  linarith

/-- On `0 ≤ t < 1000`, the piecewise-constant simulation schedule `stepSchedule` equals `1`. -/
theorem stepSchedule_eq_of_lt_1000 {t : ℕ} (ht : t < 1000) : stepSchedule t = 1 := by
  rw [stepSchedule_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot ht).elim]

/-- On `1000 ≤ t < 2500`, the piecewise-constant simulation schedule `stepSchedule` equals `10`. -/
theorem stepSchedule_eq_of_ge_1000_lt_2500 {t : ℕ} (h1 : 1000 ≤ t) (h2 : t < 2500) :
    stepSchedule t = 10 := by
  rw [stepSchedule_def, ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr fun hnot ↦ (hnot h2).elim]

/-- For `2500 ≤ t` (in particular `2500 ≤ t ≤ 5000`), `stepSchedule t` equals `100`. -/
theorem stepSchedule_eq_of_ge_2500 {t : ℕ} (ht : 2500 ≤ t) : stepSchedule t = 100 := by
  rw [stepSchedule_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

/-- On `0 ≤ t ≤ 1000`, the continuous piecewise-hyperbolic schedule `contSchedule` equals `10`. -/
theorem contSchedule_eq_of_le_1000 {t : ℕ} (ht : t ≤ 1000) : contSchedule t = 10 := by
  have ht' : (t : ℝ) ≤ 1000 := by exact_mod_cast ht
  rw [contSchedule_def, contScheduleReal_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot ht').elim]

/-- On `1000 ≤ t ≤ 2000`, `contSchedule t` equals `10000 / t` (agreeing with `10` at `t = 1000`). -/
theorem contSchedule_eq_of_ge_1000_le_2000 {t : ℕ} (h1 : 1000 ≤ t) (h2 : t ≤ 2000) :
    contSchedule t = 10000 / (t : ℝ) := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · rw [contSchedule_eq_of_le_1000 le_rfl]; norm_num
  · have hlt' : ¬ ((t : ℝ) ≤ 1000) := not_le.mpr (by exact_mod_cast hlt)
    have h2' : (t : ℝ) ≤ 2000 := by exact_mod_cast h2
    rw [contSchedule_def, contScheduleReal_def, ite_eq_right_iff.mpr fun hle ↦ (hlt' hle).elim,
      ite_eq_left_iff.mpr fun hnot ↦ (hnot h2').elim]

/-- On `2000 ≤ t ≤ 3000`, `contSchedule t` equals `5` (agreeing with `10000 / t` at `t = 2000`). -/
theorem contSchedule_eq_of_ge_2000_le_3000 {t : ℕ} (h1 : 2000 ≤ t) (h2 : t ≤ 3000) :
    contSchedule t = 5 := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · rw [contSchedule_eq_of_ge_1000_le_2000 (by omega) le_rfl]; norm_num
  · have hnot1 : ¬ ((t : ℝ) ≤ 1000) := not_le.mpr (by exact_mod_cast (by omega : 1000 < t))
    have hnot2 : ¬ ((t : ℝ) ≤ 2000) := not_le.mpr (by exact_mod_cast hlt)
    have h2' : (t : ℝ) ≤ 3000 := by exact_mod_cast h2
    rw [contSchedule_def, contScheduleReal_def, ite_eq_right_iff.mpr fun hle ↦ (hnot1 hle).elim,
      ite_eq_right_iff.mpr fun hle ↦ (hnot2 hle).elim,
      ite_eq_left_iff.mpr fun hnot ↦ (hnot h2').elim]

/-- On `3000 ≤ t ≤ 4000`, `contSchedule t` equals `15000 / t` (agreeing with `5` at `t = 3000`). -/
theorem contSchedule_eq_of_ge_3000_le_4000 {t : ℕ} (h1 : 3000 ≤ t) (h2 : t ≤ 4000) :
    contSchedule t = 15000 / (t : ℝ) := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · rw [contSchedule_eq_of_ge_2000_le_3000 (by omega) le_rfl]; norm_num
  · have hnot1 : ¬ ((t : ℝ) ≤ 1000) := not_le.mpr (by exact_mod_cast (by omega : 1000 < t))
    have hnot2 : ¬ ((t : ℝ) ≤ 2000) := not_le.mpr (by exact_mod_cast (by omega : 2000 < t))
    have hnot3 : ¬ ((t : ℝ) ≤ 3000) := not_le.mpr (by exact_mod_cast hlt)
    have h2' : (t : ℝ) ≤ 4000 := by exact_mod_cast h2
    rw [contSchedule_def, contScheduleReal_def, ite_eq_right_iff.mpr fun hle ↦ (hnot1 hle).elim,
      ite_eq_right_iff.mpr fun hle ↦ (hnot2 hle).elim,
      ite_eq_right_iff.mpr fun hle ↦ (hnot3 hle).elim,
      ite_eq_left_iff.mpr fun hnot ↦ (hnot h2').elim]

/-- For `4000 ≤ t` (in particular `4000 ≤ t ≤ 5000`), `contSchedule t` equals `3.75` (agreeing with
`15000 / t` at `t = 4000`). -/
theorem contSchedule_eq_of_ge_4000 {t : ℕ} (ht : 4000 ≤ t) : contSchedule t = 3.75 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [contSchedule_eq_of_ge_3000_le_4000 (by omega) le_rfl]; norm_num
  · have hnot1 : ¬ ((t : ℝ) ≤ 1000) := not_le.mpr (by exact_mod_cast (by omega : 1000 < t))
    have hnot2 : ¬ ((t : ℝ) ≤ 2000) := not_le.mpr (by exact_mod_cast (by omega : 2000 < t))
    have hnot3 : ¬ ((t : ℝ) ≤ 3000) := not_le.mpr (by exact_mod_cast (by omega : 3000 < t))
    have hnot4 : ¬ ((t : ℝ) ≤ 4000) := not_le.mpr (by exact_mod_cast hlt)
    rw [contSchedule_def, contScheduleReal_def, ite_eq_right_iff.mpr fun hle ↦ (hnot1 hle).elim,
      ite_eq_right_iff.mpr fun hle ↦ (hnot2 hle).elim,
      ite_eq_right_iff.mpr fun hle ↦ (hnot3 hle).elim,
      ite_eq_right_iff.mpr fun hle ↦ (hnot4 hle).elim]

/-- The discrete simulation schedule `contSchedule` is antitone (non-increasing) on `ℕ`. -/
theorem antitone_contSchedule : Antitone contSchedule := by
  intro a b hab
  rw [contSchedule_def, contSchedule_def]
  exact antitoneOn_contScheduleReal (Set.mem_Ici.mpr (Nat.cast_nonneg a))
    (Set.mem_Ici.mpr (Nat.cast_nonneg b)) (Nat.cast_le.mpr hab)

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Joint multi-regime witness at `t = 3000` simultaneously verifying that both simulation schedules
`stepSchedule` and `contSchedule` are strictly positive across `n ≥ 1`, attain distinct values on
each of their piecewise branches, and jointly instantiate the growing multigraph `polyaGraph`,
simplex normalization `sum_urnRatio`, step-`t` independence `indepFun_drawIndicator_self_drawVec`,
exact degree PMF `measureReal_vertexDegree_eq_pmfFormula`, degree normalization
`sum_measureReal_vertexDegree_eq_one`, and total expected birth time `sum_expectedBirthTime_eq`. -/
theorem simulationSchedules_threeThousand_joint_witness :
    (∀ n ≥ 1, 0 < stepSchedule n) ∧
      (∀ n ≥ 1, 0 < contSchedule n) ∧
      (stepSchedule 500 = 1 ∧ stepSchedule 1500 = 10 ∧ stepSchedule 3000 = 100) ∧
      (contSchedule 500 = 10 ∧ contSchedule 1600 = 25 / 4 ∧ contSchedule 2500 = 5 ∧
        contSchedule 3200 = 75 / 16 ∧ contSchedule 4500 = 15 / 4) ∧
      (∀ ω : UrnTraj, V(polyaGraph 3000 ω) = ↑(Finset.Icc 1 3001) ∧
        ∑ m ∈ Finset.Icc 1 3001, vertexDegree m 3000 ω = 6001) ∧
      (∀ ω : UrnTraj, ∑ j ∈ Finset.Icc 1 3001, urnRatio stepSchedule j 3000 ω = 1 ∧
        ∑ j ∈ Finset.Icc 1 3001, urnRatio contSchedule j 3000 ω = 1) ∧
      (IndepFun (fun ω ↦ drawIndicator 3000 3000 ω)
          (fun ω (r : Fin 2999) ↦ drawVec (r.val + 1) ω) (polyaUrnMeasure stepSchedule) ∧
        IndepFun (fun ω ↦ drawIndicator 3000 3000 ω)
          (fun ω (r : Fin 2999) ↦ drawVec (r.val + 1) ω) (polyaUrnMeasure contSchedule)) ∧
      (∀ j ∈ Finset.Icc 1 3000, ∀ k : ℕ,
        (polyaUrnMeasure stepSchedule).real {ω | vertexDegree j 3000 ω = k + 1} =
            pmfFormula stepSchedule j 3000 k ∧
          (polyaUrnMeasure contSchedule).real {ω | vertexDegree j 3000 ω = k + 1} =
            pmfFormula contSchedule j 3000 k) ∧
      (∀ j ∈ Finset.Icc 1 3000,
        ∑ k ∈ Finset.Icc 0 (3000 - j + 1),
            (polyaUrnMeasure stepSchedule).real {ω | vertexDegree j 3000 ω = k + 1} = 1 ∧
          ∑ k ∈ Finset.Icc 0 (3000 - j + 1),
            (polyaUrnMeasure contSchedule).real {ω | vertexDegree j 3000 ω = k + 1} = 1) ∧
      (∑ k ∈ Finset.Icc 1 3000, expectedBirthTime stepSchedule 3000 k = 4498500 ∧
        ∑ k ∈ Finset.Icc 1 3000, expectedBirthTime contSchedule 3000 k = 4498500) := by
  have hstep_pos : ∀ n ≥ 1, 0 < stepSchedule n := fun n _ ↦ stepSchedule_pos n
  have hcont_pos : ∀ n ≥ 1, 0 < contSchedule n := fun n _ ↦ contSchedule_pos n
  have ht3000 : 1 ≤ (3000 : ℕ) := by omega
  refine ⟨hstep_pos, hcont_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨stepSchedule_eq_of_lt_1000 (by omega),
      stepSchedule_eq_of_ge_1000_lt_2500 (by omega) (by omega),
      stepSchedule_eq_of_ge_2500 (by omega)⟩
  · refine ⟨contSchedule_eq_of_le_1000 (by omega), ?_,
      contSchedule_eq_of_ge_2000_le_3000 (by omega) (by omega), ?_, ?_⟩
    · rw [contSchedule_eq_of_ge_1000_le_2000 (by omega) (by omega)]; norm_num
    · rw [contSchedule_eq_of_ge_3000_le_4000 (by omega) (by omega)]; norm_num
    · rw [contSchedule_eq_of_ge_4000 (by omega)]; norm_num
  · exact fun ω ↦ ⟨polyaGraph_vertexSet 3000 ω, sum_vertexDegree 3000 ω⟩
  · exact fun ω ↦ ⟨sum_urnRatio hstep_pos ω, sum_urnRatio hcont_pos ω⟩
  · exact ⟨indepFun_drawIndicator_self_drawVec hstep_pos ht3000,
      indepFun_drawIndicator_self_drawVec hcont_pos ht3000⟩
  · intro j hj k
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjt⟩
    exact ⟨measureReal_vertexDegree_eq_pmfFormula hstep_pos ht3000 hj1 hjt k,
      measureReal_vertexDegree_eq_pmfFormula hcont_pos ht3000 hj1 hjt k⟩
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjt⟩
    exact ⟨sum_measureReal_vertexDegree_eq_one stepSchedule ht3000 hj1 hjt,
      sum_measureReal_vertexDegree_eq_one contSchedule ht3000 hj1 hjt⟩
  · refine ⟨?_, ?_⟩ <;> (rw [sum_expectedBirthTime_eq]; norm_num)

private lemma pmfFormula_three_eval (Δ : ℕ → ℝ) :
    pmfFormula Δ 2 3 0 = (1 + Δ 1) * (2 + (Δ 1 + Δ 2)) / ((2 + Δ 1) * (3 + (Δ 1 + Δ 2))) ∧
      pmfFormula Δ 2 3 1 = ((2 + Δ 1) + (1 + Δ 1)) / ((2 + Δ 1) * (3 + (Δ 1 + Δ 2))) ∧
      pmfFormula Δ 2 3 2 = (1 + Δ 2) / ((2 + Δ 1) * (3 + (Δ 1 + Δ 2))) ∧
      pmfFormula Δ 3 3 0 = (2 + (Δ 1 + Δ 2)) / (3 + (Δ 1 + Δ 2)) ∧
      pmfFormula Δ 3 3 1 = 1 / (3 + (Δ 1 + Δ 2)) := by
  have hp21 : (Finset.Icc 2 3).powersetCard 1 = {{2}, {3}} := by decide
  have hp22 : (Finset.Icc 2 3).powersetCard 2 = {{2, 3}} := by decide
  have hp31 : (Finset.Icc 3 3).powersetCard 1 = {{3}} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pmfFormula_zero, show Finset.Icc 2 3 = {2, 3} by decide,
      show Finset.Icc (2 - 1) (3 - 1) = {1, 2} by decide,
      Finset.prod_pair (by decide), Finset.prod_pair (by decide),
      show Finset.Icc 1 1 = {1} by decide, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_singleton, Finset.sum_pair (by decide)]
    ring
  · rw [← sum_subsetWeight_eq_pmfFormula, hp21, Finset.sum_pair (by decide),
      subsetWeight_def, subsetWeight_def]
    have hf2 : ({2} : Finset ℕ).filter (· < 2) = ∅ := by decide
    have hf3 : ({3} : Finset ℕ).filter (· < 3) = ∅ := by decide
    have hs2 : Finset.Icc 2 3 \ {2} = {3} := by decide
    have hs3 : Finset.Icc 2 3 \ {3} = {2} := by decide
    have hl2 : Finset.Icc 1 (3 - 1) \ {2} = {1} := by decide
    have hl3 : Finset.Icc 1 (2 - 1) \ {3} = {1} := by decide
    have hd : Finset.Icc (2 - 1) (3 - 1) = {1, 2} := by decide
    rw [Finset.prod_singleton, Finset.prod_singleton, hf2, hf3, Finset.sum_empty,
      hs2, hs3, Finset.prod_singleton, Finset.prod_singleton, hl2, hl3, hd,
      Finset.prod_pair (by decide), show Finset.Icc 1 1 = {1} by decide,
      show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_singleton, Finset.sum_pair (by decide), add_div]
    norm_num
  · rw [← sum_subsetWeight_eq_pmfFormula, hp22, Finset.sum_singleton, subsetWeight_def]
    have hf2 : ({2, 3} : Finset ℕ).filter (· < 2) = ∅ := by decide
    have hf3 : ({2, 3} : Finset ℕ).filter (· < 3) = {2} := by decide
    have hs : Finset.Icc 2 3 \ {2, 3} = ∅ := by decide
    have hd : Finset.Icc (2 - 1) (3 - 1) = {1, 2} := by decide
    rw [Finset.prod_pair (by decide), hf2, hf3, Finset.sum_empty, hs, Finset.prod_empty,
      mul_one, hd, Finset.prod_pair (by decide), show Finset.Icc 1 1 = {1} by decide,
      show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_singleton, Finset.sum_singleton, Finset.sum_pair (by decide)]
    norm_num
  · rw [pmfFormula_zero, Finset.Icc_self, Finset.Icc_self,
      Finset.prod_singleton, Finset.prod_singleton,
      show Finset.Icc 1 (3 - 1) = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num
  · rw [← sum_subsetWeight_eq_pmfFormula, hp31, Finset.sum_singleton, subsetWeight_def]
    have hf : ({3} : Finset ℕ).filter (· < 3) = ∅ := by decide
    have hs : Finset.Icc 3 3 \ {3} = ∅ := by decide
    have hd : Finset.Icc (3 - 1) (3 - 1) = {2} := by decide
    rw [Finset.prod_singleton, hf, Finset.sum_empty, hs, Finset.prod_empty, mul_one, hd,
      Finset.prod_singleton, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    norm_num

/-- Concrete multi-step rational witness on the 4-vertex growing multigraph `polyaGraph 3` (`t = 3`)
comparing strictly time-varying reinforcement `Δ n = n` against unit reinforcement `Δ n = 1`:
computes the exact strictly positive marginal probabilities of `vertexDegree 2 3 ω ∈ {1, 2, 3}` and
the exact expected birth times `expectedBirthTime Δ 3 k` for `k = 1, 2, 3` (each summing to `3`,
with `expectedBirthTime (fun _ ↦ 1) 3 3 < expectedBirthTime (fun n ↦ (n : ℝ)) 3 3`). -/
theorem polyaGraph_three_varying_and_one_witness :
    let Δvar : ℕ → ℝ := fun n ↦ (n : ℝ)
    let Δone : ℕ → ℝ := fun _ ↦ 1
    (∀ n ≥ 1, 0 < Δvar n) ∧
      (∀ ω : UrnTraj, V(polyaGraph 3 ω) = ({1, 2, 3, 4} : Set ℕ)) ∧
      ((polyaUrnMeasure Δvar).real {ω | vertexDegree 2 3 ω = 1} = 5 / 9 ∧
        (polyaUrnMeasure Δvar).real {ω | vertexDegree 2 3 ω = 2} = 5 / 18 ∧
        (polyaUrnMeasure Δvar).real {ω | vertexDegree 2 3 ω = 3} = 1 / 6) ∧
      ((polyaUrnMeasure Δone).real {ω | vertexDegree 2 3 ω = 1} = 8 / 15 ∧
        (polyaUrnMeasure Δone).real {ω | vertexDegree 2 3 ω = 2} = 1 / 3 ∧
        (polyaUrnMeasure Δone).real {ω | vertexDegree 2 3 ω = 3} = 2 / 15) ∧
      (expectedBirthTime Δvar 3 1 = 20 / 9 ∧
        expectedBirthTime Δvar 3 2 = 11 / 18 ∧
        expectedBirthTime Δvar 3 3 = 1 / 6 ∧
        ∑ k ∈ Finset.Icc 1 3, expectedBirthTime Δvar 3 k = 3) ∧
      (expectedBirthTime Δone 3 1 = 32 / 15 ∧
        expectedBirthTime Δone 3 2 = 11 / 15 ∧
        expectedBirthTime Δone 3 3 = 2 / 15 ∧
        ∑ k ∈ Finset.Icc 1 3, expectedBirthTime Δone 3 k = 3) ∧
      expectedBirthTime Δone 3 3 < expectedBirthTime Δvar 3 3 := by
  intro Δvar Δone
  have hvar : ∀ n ≥ 1, 0 < Δvar n := fun n hn ↦ by dsimp [Δvar]; exact_mod_cast hn
  have hone : ∀ n ≥ 1, 0 < Δone n := fun _ _ ↦ zero_lt_one
  rcases pmfFormula_three_eval Δvar with ⟨hv20', hv21', hv22', hv30', hv31'⟩
  rcases pmfFormula_three_eval Δone with ⟨hu20', hu21', hu22', hu30', hu31'⟩
  have hv20 : pmfFormula Δvar 2 3 0 = 5 / 9 := by rw [hv20']; dsimp [Δvar]; norm_num
  have hv21 : pmfFormula Δvar 2 3 1 = 5 / 18 := by rw [hv21']; dsimp [Δvar]; norm_num
  have hv22 : pmfFormula Δvar 2 3 2 = 1 / 6 := by rw [hv22']; dsimp [Δvar]; norm_num
  have hv30 : pmfFormula Δvar 3 3 0 = 5 / 6 := by rw [hv30']; dsimp [Δvar]; norm_num
  have hv31 : pmfFormula Δvar 3 3 1 = 1 / 6 := by rw [hv31']; dsimp [Δvar]; norm_num
  have hu20 : pmfFormula Δone 2 3 0 = 8 / 15 := by rw [hu20']; dsimp [Δone]; norm_num
  have hu21 : pmfFormula Δone 2 3 1 = 1 / 3 := by rw [hu21']; dsimp [Δone]; norm_num
  have hu22 : pmfFormula Δone 2 3 2 = 2 / 15 := by rw [hu22']; dsimp [Δone]; norm_num
  have hu30 : pmfFormula Δone 3 3 0 = 4 / 5 := by rw [hu30']; dsimp [Δone]; norm_num
  have hu31 : pmfFormula Δone 3 3 1 = 1 / 5 := by rw [hu31']; dsimp [Δone]; norm_num
  have hv32 : pmfFormula Δvar 3 3 2 = 0 := by
    rw [← measureReal_vertexDegree_eq_pmfFormula hvar (by omega) (by omega) le_rfl 2]
    exact measureReal_vertexDegree_eq_zero_of_gt Δvar (by omega) le_rfl (by omega)
  have hu32 : pmfFormula Δone 3 3 2 = 0 := by
    rw [← measureReal_vertexDegree_eq_pmfFormula hone (by omega) (by omega) le_rfl 2]
    exact measureReal_vertexDegree_eq_zero_of_gt Δone (by omega) le_rfl (by omega)
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hdeg_var : (polyaUrnMeasure Δvar).real {ω | vertexDegree 2 3 ω = 1} = 5 / 9 ∧
      (polyaUrnMeasure Δvar).real {ω | vertexDegree 2 3 ω = 2} = 5 / 18 ∧
      (polyaUrnMeasure Δvar).real {ω | vertexDegree 2 3 ω = 3} = 1 / 6 :=
    ⟨(measureReal_vertexDegree_eq_pmfFormula hvar (by omega) (by omega) (by omega) 0).trans hv20,
      (measureReal_vertexDegree_eq_pmfFormula hvar (by omega) (by omega) (by omega) 1).trans hv21,
      (measureReal_vertexDegree_eq_pmfFormula hvar (by omega) (by omega) (by omega) 2).trans hv22⟩
  have hdeg_one : (polyaUrnMeasure Δone).real {ω | vertexDegree 2 3 ω = 1} = 8 / 15 ∧
      (polyaUrnMeasure Δone).real {ω | vertexDegree 2 3 ω = 2} = 1 / 3 ∧
      (polyaUrnMeasure Δone).real {ω | vertexDegree 2 3 ω = 3} = 2 / 15 :=
    ⟨(measureReal_vertexDegree_eq_pmfFormula hone (by omega) (by omega) (by omega) 0).trans hu20,
      (measureReal_vertexDegree_eq_pmfFormula hone (by omega) (by omega) (by omega) 1).trans hu21,
      (measureReal_vertexDegree_eq_pmfFormula hone (by omega) (by omega) (by omega) 2).trans hu22⟩
  have heb_var : expectedBirthTime Δvar 3 1 = 20 / 9 ∧
      expectedBirthTime Δvar 3 2 = 11 / 18 ∧
      expectedBirthTime Δvar 3 3 = 1 / 6 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [expectedBirthTime_eq_sum_pmfFormula hvar (by omega) le_rfl, hIcc3,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide), Nat.sub_self, hv20, hv30]
      norm_num
    · rw [expectedBirthTime_eq_sum_pmfFormula hvar (by omega) (by omega), hIcc3,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        show 2 - 1 = 1 from rfl, hv21, hv31]
      norm_num
    · rw [expectedBirthTime_eq_sum_pmfFormula hvar (by omega) (by omega), hIcc3,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        show 3 - 1 = 2 from rfl, hv22, hv32]
      norm_num
  have heb_one : expectedBirthTime Δone 3 1 = 32 / 15 ∧
      expectedBirthTime Δone 3 2 = 11 / 15 ∧
      expectedBirthTime Δone 3 3 = 2 / 15 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [expectedBirthTime_eq_sum_pmfFormula hone (by omega) le_rfl, hIcc3,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide), Nat.sub_self, hu20, hu30]
      norm_num
    · rw [expectedBirthTime_eq_sum_pmfFormula hone (by omega) (by omega), hIcc3,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        show 2 - 1 = 1 from rfl, hu21, hu31]
      norm_num
    · rw [expectedBirthTime_eq_sum_pmfFormula hone (by omega) (by omega), hIcc3,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        show 3 - 1 = 2 from rfl, hu22, hu32]
      norm_num
  refine ⟨hvar, fun ω ↦ ?_, hdeg_var, hdeg_one,
    ⟨heb_var.1, heb_var.2.1, heb_var.2.2, by rw [sum_expectedBirthTime_eq]; norm_num⟩,
    ⟨heb_one.1, heb_one.2.1, heb_one.2.2, by rw [sum_expectedBirthTime_eq]; norm_num⟩,
    by rw [heb_one.2.2, heb_var.2.2]; norm_num⟩
  rw [polyaGraph_vertexSet]
  ext x
  simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

end Papers.arxiv_2308_10197
