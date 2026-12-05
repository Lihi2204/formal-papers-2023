module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad S. Ramadan, Robert R. Bitmead, Ke
   Huang, "State estimation for control: an approach for output-feedback stochastic MPC",
   arXiv:2303.00873 (v1), https://arxiv.org/abs/2303.00873. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00873.CovarianceRecursions
public import PaperLib.Probability.Concentration.Cantelli
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Chance-Constraint Tightening via Cantelli's Inequality and Polyhedral QP Reduction

This module formalizes Cantelli's one-sided concentration inequality, row-wise and multi-row
polyhedral chance-constraint tightening, end-to-end multi-step chance-constraint satisfaction
under both exact and one-step-ahead covariances, and the polyhedral quadratic program feasible set
from Section 5.2 of Ramadan, Bitmead, and Huang (`arXiv:2303.00873v1`).

## Main declarations

- `Papers.«arxiv-2303.00873».cantelli_upperTail_le`: Cantelli's one-sided concentration bound
  $\mathbb{P}(\gamma - \hat{\gamma} \ge \eta) \le \frac{\Gamma}{\Gamma + \eta^2}$.
- `Papers.«arxiv-2303.00873».cantelli_row_upperBound`,
  `Papers.«arxiv-2303.00873».prob_row_mulVec_le_of_tightened`: single-row Cantelli
  chance-constraint tightening $\mathbb{P}(T(j) x \le \bar{x}(j)) \ge 1 - \epsilon / t$.
- `Papers.«arxiv-2303.00873».prob_iInter_ge_of_ge_one_sub_div`: finite intersection union bound
  $\mathbb{P}(\bigcap_{i=1}^n E_i) \ge 1 - \epsilon$.
- `Papers.«arxiv-2303.00873».polyhedralStateTightened`,
  `Papers.«arxiv-2303.00873».prob_mulVec_le_of_polyhedralStateTightened`,
  `Papers.«arxiv-2303.00873».polyhedralInputTightened`,
  `Papers.«arxiv-2303.00873».prob_input_mulVec_le_of_polyhedralInputTightened`,
  `Papers.«arxiv-2303.00873».prob_input_mulVec_le_zero`: deterministic polyhedral sufficient
  conditions for multi-row state and input chance constraints.
- `Papers.«arxiv-2303.00873».prob_openLoopState_mulVec_le_of_tightenedExact`,
  `Papers.«arxiv-2303.00873».prob_closedLoopInput_mulVec_le_of_tightened`: unconditional
  multi-step chance-constraint satisfaction using exact covariances $\Sigma''^{\mathrm{exact}}_k$
  and $\Sigma'_k$.
- `Papers.«arxiv-2303.00873».qpPolyhedralFeasible`,
  `Papers.«arxiv-2303.00873».qpPolyhedralFeasible_iff_tightened_means`,
  `Papers.«arxiv-2303.00873».prob_state_one_mulVec_le_of_qpPolyhedralFeasible`,
  `Papers.«arxiv-2303.00873».prob_state_mulVec_le_of_qpPolyhedralFeasible`,
  `Papers.«arxiv-2303.00873».prob_input_mulVec_le_of_qpPolyhedralFeasible`: polyhedral QP
  constraint set in terms of $x'_0$ and chance-constraint satisfaction.

## Source correspondence

- `SE4MPC.tex`, `\label{Section:LinearPolyhedron}`:
  - Lemma 2 (`\label{Cantelli'sLemma}`, `\label{Cantelli's}`, lines 487–493):
    `cantelli_upperTail_le`.
  - Lemma 3 (`\label{lemmaSets}`, `\label{Cantelli'sExt}`, lines 495–525, corrected
    inequality direction for `\eqref{lemma2Ineq}`; see `README.md#formalization-notes`):
    `cantelli_row_upperBound`, `prob_row_mulVec_le_of_tightened`.
  - Lemma 4 (`\label{intersectionsLemma}`, lines 527–529):
    `prob_iInter_ge_of_ge_one_sub_div`.
  - Proposition 4 (`\label{Prop:probtolin}`, `\label{constraintsProp}`, lines 479–485,
    530–537): `polyhedralStateTightened`, `prob_mulVec_le_of_polyhedralStateTightened`.
  - `\label{allConstraints}` (lines 539–547): `polyhedralInputTightened`,
    `prob_input_mulVec_le_of_polyhedralInputTightened`, `prob_input_mulVec_le_zero`,
    `prob_openLoopState_mulVec_le_of_tightenedExact`,
    `prob_closedLoopInput_mulVec_le_of_tightened`.
  - `\label{LinearCaseOpt}` (lines 559–569): `qpPolyhedralFeasible`,
    `qpPolyhedralFeasible_iff_tightened_means`,
    `prob_state_one_mulVec_le_of_qpPolyhedralFeasible`,
    `prob_state_mulVec_le_of_qpPolyhedralFeasible`,
    `prob_input_mulVec_le_of_qpPolyhedralFeasible`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2303_00873

section CantelliTightening

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Cantelli's inequality**: for a scalar random variable $\gamma \in L^2(\mu)$ with mean
$\hat{\gamma} = \mu[\gamma]$ and variance $\Gamma = \mathrm{Var}(\gamma)$, for every $\eta > 0$,
$\mathbb{P}(\gamma - \hat{\gamma} \ge \eta) \le \frac{\Gamma}{\Gamma + \eta^2}$. -/
theorem cantelli_upperTail_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : Ω → ℝ} (hγ : MemLp γ 2 μ) {η : ℝ} (hη : 0 < η) :
    μ.real {ω | η ≤ γ ω - μ[γ]} ≤ variance γ μ / (variance γ μ + η ^ 2) :=
  measureReal_sub_integral_ge_le_variance_div hγ hη

/-- **Row-wise Cantelli chance-constraint bound**: for a scalar random variable
$\gamma \in L^2(\mu)$ with $\mathrm{Var}(\gamma) \le \sigma^2$ and $0 < \epsilon < t$, if
$\mu[\gamma] \le b - \sqrt{\frac{t - \epsilon}{\epsilon}} \sqrt{\sigma^2}$, then
$\mathbb{P}(\gamma \le b) \ge 1 - \frac{\epsilon}{t}$. -/
theorem cantelli_row_upperBound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : Ω → ℝ} (hγ : MemLp γ 2 μ) {t ε σSq b : ℝ}
    (hε0 : 0 < ε) (hεt : ε < t) (hσ0 : 0 ≤ σSq) (hvar : variance γ μ ≤ σSq)
    (hlin : μ[γ] ≤ b - Real.sqrt ((t - ε) / ε) * Real.sqrt σSq) :
    1 - ε / t ≤ μ.real {ω | γ ω ≤ b} := by
  have ht0 : 0 < t := lt_trans hε0 hεt
  have hte0 : 0 < t - ε := sub_pos.mpr hεt
  set ρ : ℝ := Real.sqrt ((t - ε) / ε) * Real.sqrt σSq
  have hρ_nn : 0 ≤ ρ := by positivity
  let Y : Ω → ℝ := hγ.aemeasurable.mk γ
  have hYm : Measurable Y := hγ.aemeasurable.measurable_mk
  have hγY : γ =ᵐ[μ] Y := hγ.aemeasurable.ae_eq_mk
  have hmY : μ[γ] = μ[Y] := integral_congr_ae hγY
  have hvarY : variance γ μ = variance Y μ := variance_congr hγY
  set E : Set Ω := {ω | Y ω ≤ b}
  have hEm : MeasurableSet E := measurableSet_le hYm measurable_const
  have hset : ({ω | γ ω ≤ b} : Set Ω) =ᵐ[μ] E := by
    filter_upwards [hγY] with ω hω
    change γ ω ≤ b ↔ Y ω ≤ b
    rw [hω]
  have hmeas_E : μ.real {ω | γ ω ≤ b} = μ.real E := by
    rw [measureReal_def, measure_congr hset, ← measureReal_def]
  have hcompl : μ.real E = 1 - μ.real Eᶜ := by
    linarith [probReal_compl_eq_one_sub (μ := μ) hEm]
  rcases hρ_nn.eq_or_lt with hρ0 | hρ_pos
  · have hsqrt_c_pos : 0 < Real.sqrt ((t - ε) / ε) := Real.sqrt_pos.mpr (div_pos hte0 hε0)
    have hsqrt_σ0 : Real.sqrt σSq = 0 := by
      have hmul : Real.sqrt ((t - ε) / ε) * Real.sqrt σSq = 0 := hρ0.symm
      exact (mul_eq_zero.mp hmul).resolve_left hsqrt_c_pos.ne'
    have hσ_eq0 : σSq = 0 := by
      have hsq : Real.sqrt σSq ^ 2 = 0 ^ 2 := by rw [hsqrt_σ0]
      rwa [Real.sq_sqrt hσ0, sq, mul_zero] at hsq
    have hvar_eq0 : variance Y μ = 0 :=
      le_antisymm (hvarY ▸ hσ_eq0 ▸ hvar) (variance_nonneg Y μ)
    have hY_mem : MemLp Y 2 μ := hγ.ae_eq hγY
    have hae_const : Y =ᵐ[μ] Function.const Ω μ[Y] :=
      ae_eq_integral_of_variance_eq_zero hY_mem hvar_eq0
    have hEc_null : μ Eᶜ = 0 := by
      refine measure_mono_null (fun ω (hω : ¬ Y ω ≤ b) ↦ ?_) hae_const
      intro hEq
      have hle_b : μ[Y] ≤ b := by
        have hρ0' : Real.sqrt ((t - ε) / ε) * Real.sqrt σSq = 0 := hρ0.symm
        linarith [hmY]
      exact hω (hEq ▸ hle_b)
    have hEc0 : μ.real Eᶜ = 0 := by simp [Measure.real, hEc_null]
    rw [hmeas_E, hcompl, hEc0, sub_zero]
    have hdiv_nn : 0 ≤ ε / t := div_nonneg hε0.le ht0.le
    linarith
  · have hσ_pos : 0 < σSq := by
      by_contra hle
      have hσ0' : σSq = 0 := le_antisymm (not_lt.mp hle) hσ0
      simp [ρ, hσ0'] at hρ_pos
    have hsub : Eᶜ ⊆ {ω | ρ ≤ γ ω - μ[γ]} ∪ {ω | γ ω ≠ Y ω} := by
      intro ω hω
      by_cases hEq : γ ω = Y ω
      · left
        have hgt : b < Y ω := not_le.mp hω
        simp only [Set.mem_ofPred_eq, ρ] at hgt ⊢
        linarith
      · right
        exact hEq
    have hnull : μ {ω | γ ω ≠ Y ω} = 0 := hγY
    have hnull_real : μ.real {ω | γ ω ≠ Y ω} = 0 := by simp [Measure.real, hnull]
    have hEc_le : μ.real Eᶜ ≤ μ.real {ω | ρ ≤ γ ω - μ[γ]} := by
      calc
        μ.real Eᶜ ≤ μ.real ({ω | ρ ≤ γ ω - μ[γ]} ∪ {ω | γ ω ≠ Y ω}) :=
          measureReal_mono hsub (measure_ne_top μ _)
        _ ≤ μ.real {ω | ρ ≤ γ ω - μ[γ]} + μ.real {ω | γ ω ≠ Y ω} :=
          measureReal_union_le _ _
        _ = μ.real {ω | ρ ≤ γ ω - μ[γ]} := by rw [hnull_real, add_zero]
    have hcant := cantelli_upperTail_le hγ hρ_pos
    have hρ_sq : ρ ^ 2 = (t - ε) / ε * σSq := by
      dsimp only [ρ]
      rw [mul_pow, Real.sq_sqrt (div_nonneg hte0.le hε0.le), Real.sq_sqrt hσ0]
    have hvar_nn : 0 ≤ variance γ μ := variance_nonneg γ μ
    have hden_pos : 0 < variance γ μ + ρ ^ 2 :=
      add_pos_of_nonneg_of_pos hvar_nn (sq_pos_of_pos hρ_pos)
    have hσ_den_pos : 0 < σSq + ρ ^ 2 := add_pos_of_nonneg_of_pos hσ0 (sq_pos_of_pos hρ_pos)
    have hfrac_le : variance γ μ / (variance γ μ + ρ ^ 2) ≤ σSq / (σSq + ρ ^ 2) := by
      rw [div_le_div_iff₀ hden_pos hσ_den_pos]
      nlinarith [sq_nonneg ρ]
    have hfrac_eq : σSq / (σSq + ρ ^ 2) = ε / t := by
      rw [hρ_sq]
      field_simp [hε0.ne', ht0.ne', hσ_pos.ne']
      ring
    rw [hmeas_E, hcompl]
    linarith

/-- **Finite intersection union bound**: if
$\mathbb{P}(E_i) \ge 1 - \epsilon / n$ for every $i \in \{1, \dots, n\}$, then
$\mathbb{P}(\bigcap_{i=1}^n E_i) \ge 1 - \epsilon$. -/
theorem prob_iInter_ge_of_ge_one_sub_div {ι : Type*} [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (E : ι → Set Ω) (hE : ∀ i : ι, MeasurableSet (E i)) {ε : ℝ} (hε : 0 ≤ ε)
    (hprob : ∀ i : ι, 1 - ε / (Fintype.card ι : ℝ) ≤ μ.real (E i)) :
    1 - ε ≤ μ.real (⋂ i : ι, E i) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard0 | hcard_pos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
    rw [Set.iInter_of_empty, probReal_univ]
    linarith
  · have hmeas_inter : MeasurableSet (⋂ i : ι, E i) := MeasurableSet.iInter hE
    have hcompl_eq : (⋂ i : ι, E i)ᶜ = ⋃ i : ι, (E i)ᶜ := Set.compl_iInter E
    have hcompl_i : ∀ i : ι, μ.real (E i)ᶜ ≤ ε / (Fintype.card ι : ℝ) := by
      intro i
      rw [probReal_compl_eq_one_sub (hE i)]
      linarith [hprob i]
    have hunion : μ.real (⋃ i : ι, (E i)ᶜ) ≤ ε := by
      calc
        μ.real (⋃ i : ι, (E i)ᶜ) ≤ ∑ i : ι, μ.real (E i)ᶜ :=
          measureReal_iUnion_fintype_le _
        _ ≤ ∑ _ : ι, ε / (Fintype.card ι : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hcompl_i i
        _ = (Fintype.card ι : ℝ) * (ε / (Fintype.card ι : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = ε := mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hcard_pos.ne')
    rw [← hcompl_eq, probReal_compl_eq_one_sub hmeas_inter] at hunion
    linarith

end CantelliTightening

section PolyhedralChanceConstraints

variable {nx nu : Type*} [Fintype nx] [Fintype nu]

private lemma matrix_quad_diag_eq {t : ℕ} (T : Matrix (Fin t) nx ℝ) (M : Matrix nx nx ℝ)
    (j : Fin t) :
    (T * M * Tᵀ) j j = T j ⬝ᵥ (M *ᵥ T j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma row_memLp_of_coord_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {t : ℕ} (T : Matrix (Fin t) nx ℝ) {x : Ω → nx → ℝ}
    (hx_mem : ∀ i : nx, MemLp (fun ω ↦ x ω i) 2 μ) (j : Fin t) :
    MemLp (fun ω ↦ (T *ᵥ x ω) j) 2 μ := by
  have hsum : ∀ s : Finset nx, MemLp (fun ω ↦ ∑ i ∈ s, T j i * x ω i) 2 μ := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hrew : (fun ω ↦ ∑ i ∈ insert a s, T j i * x ω i) =
          fun ω ↦ T j a * x ω a + ∑ i ∈ s, T j i * x ω i := by
        funext ω; exact Finset.sum_insert ha
      rw [hrew]
      exact ((hx_mem a).const_mul (T j a)).add ih
  have hrew : (fun ω ↦ (T *ᵥ x ω) j) = fun ω ↦ ∑ i : nx, T j i * x ω i := by
    funext ω; simp [Matrix.mulVec, dotProduct]
  rw [hrew]
  exact hsum Finset.univ

private lemma row_integral_of_coord_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {t : ℕ} (T : Matrix (Fin t) nx ℝ)
    {xHat : nx → ℝ} {x : Ω → nx → ℝ}
    (hx_mem : ∀ i : nx, MemLp (fun ω ↦ x ω i) 2 μ)
    (hx_mean : ∀ i : nx, μ[fun ω ↦ x ω i] = xHat i) (j : Fin t) :
    μ[fun ω ↦ (T *ᵥ x ω) j] = (T *ᵥ xHat) j := by
  have hrew : (fun ω ↦ (T *ᵥ x ω) j) = fun ω ↦ ∑ i : nx, T j i * x ω i := by
    funext ω; simp [Matrix.mulVec, dotProduct]
  rw [hrew, integral_finsetSum Finset.univ fun i _ ↦
    ((hx_mem i).integrable one_le_two).const_mul (T j i)]
  simp only [integral_const_mul, hx_mean, Matrix.mulVec, dotProduct]

/-- **Row-wise Cantelli chance-constraint bound for linear matrices**: for row $j$ of
$T \in \mathbb{R}^{t \times n_x}$ and $0 < \epsilon < t$, if
$\mathrm{Var}(T(j) x) \le (T \Sigma T^T)_{j,j}$ and
$T(j) \hat{x} \le \bar{x}(j) - \sqrt{\frac{t - \epsilon}{\epsilon}}\sqrt{(T \Sigma T^T)_{j,j}}$,
then $\mathbb{P}(T(j) x \le \bar{x}(j)) \ge 1 - \frac{\epsilon}{t}$. -/
theorem prob_row_mulVec_le_of_tightened {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {t : ℕ} (T : Matrix (Fin t) nx ℝ) (xBar : Fin t → ℝ) (ε : ℝ)
    (xHat : nx → ℝ) (covX : Matrix nx nx ℝ) (x : Ω → nx → ℝ)
    (hε0 : 0 < ε) (hεt : ε < (t : ℝ))
    (hx_mem : ∀ i : nx, MemLp (fun ω ↦ x ω i) 2 μ)
    (hx_mean : ∀ i : nx, μ[fun ω ↦ x ω i] = xHat i)
    (j : Fin t)
    (hvar : variance (fun ω ↦ (T *ᵥ x ω) j) μ ≤ (T * covX * Tᵀ) j j)
    (hcov_nn : 0 ≤ (T * covX * Tᵀ) j j)
    (hrow : (T *ᵥ xHat) j ≤
      xBar j - Real.sqrt (((t : ℝ) - ε) / ε) * Real.sqrt ((T * covX * Tᵀ) j j)) :
    1 - ε / (t : ℝ) ≤ μ.real {ω | (T *ᵥ x ω) j ≤ xBar j} := by
  refine cantelli_row_upperBound (row_memLp_of_coord_memLp T hx_mem j)
    hε0 hεt hcov_nn hvar ?_
  rw [row_integral_of_coord_integral T hx_mem hx_mean j]
  exact hrow

/-- Deterministic tightened polyhedral state constraints:
$T \hat{x}''_k \le \bar{x} - \sqrt{\frac{t - \epsilon}{\epsilon}}
\sqrt{\mathrm{diag}(T \Sigma''_k T^T)}$. -/
def polyhedralStateTightened {t : ℕ} (T : Matrix (Fin t) nx ℝ) (xBar : Fin t → ℝ)
    (ε : ℝ) (xHat : nx → ℝ) (covX : Matrix nx nx ℝ) : Prop :=
  ∀ j : Fin t,
    (T *ᵥ xHat) j ≤
      xBar j - Real.sqrt (((t : ℝ) - ε) / ε) * Real.sqrt ((T * covX * Tᵀ) j j)

/-- Definitional formula for `polyhedralStateTightened`. -/
theorem polyhedralStateTightened_def {t : ℕ} (T : Matrix (Fin t) nx ℝ) (xBar : Fin t → ℝ)
    (ε : ℝ) (xHat : nx → ℝ) (covX : Matrix nx nx ℝ) :
    polyhedralStateTightened T xBar ε xHat covX =
      (∀ j : Fin t,
        (T *ᵥ xHat) j ≤
          xBar j - Real.sqrt (((t : ℝ) - ε) / ε) * Real.sqrt ((T * covX * Tᵀ) j j)) := by
  unfold polyhedralStateTightened
  rfl

/-- **Polyhedral state chance-constraint satisfaction**: if $0 < \epsilon < t$ and the
deterministic tightened polyhedral constraints `polyhedralStateTightened T xBar ε xHat covX` hold,
then $\mathbb{P}(T x \le \bar{x}) \ge 1 - \epsilon$. -/
theorem prob_mulVec_le_of_polyhedralStateTightened {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {t : ℕ} (T : Matrix (Fin t) nx ℝ) (xBar : Fin t → ℝ) (ε : ℝ)
    (xHat : nx → ℝ) (covX : Matrix nx nx ℝ) (x : Ω → nx → ℝ)
    (hε0 : 0 < ε) (hεt : ε < (t : ℝ))
    (hx_mem : ∀ i : nx, MemLp (fun ω ↦ x ω i) 2 μ)
    (hx_mean : ∀ i : nx, μ[fun ω ↦ x ω i] = xHat i)
    (hvar : ∀ j : Fin t, variance (fun ω ↦ (T *ᵥ x ω) j) μ ≤ (T * covX * Tᵀ) j j)
    (hcov_nn : ∀ j : Fin t, 0 ≤ (T * covX * Tᵀ) j j)
    (htight : polyhedralStateTightened T xBar ε xHat covX) :
    1 - ε ≤ μ.real {ω | ∀ j : Fin t, (T *ᵥ x ω) j ≤ xBar j} := by
  let Y : Fin t → Ω → ℝ := fun j ↦
    (row_memLp_of_coord_memLp T hx_mem j).aemeasurable.mk (fun ω ↦ (T *ᵥ x ω) j)
  let E : Fin t → Set Ω := fun j ↦ {ω | Y j ω ≤ xBar j}
  have hE_meas : ∀ j : Fin t, MeasurableSet (E j) := fun j ↦
    measurableSet_le
      (row_memLp_of_coord_memLp T hx_mem j).aemeasurable.measurable_mk measurable_const
  have hae : ∀ j : Fin t, (fun ω ↦ (T *ᵥ x ω) j) =ᵐ[μ] Y j := fun j ↦
    (row_memLp_of_coord_memLp T hx_mem j).aemeasurable.ae_eq_mk
  have hE_prob : ∀ j : Fin t, 1 - ε / (Fintype.card (Fin t) : ℝ) ≤ μ.real (E j) := by
    intro j
    have hset_ae : ({ω | (T *ᵥ x ω) j ≤ xBar j} : Set Ω) =ᵐ[μ] E j := by
      filter_upwards [hae j] with ω hω
      change (T *ᵥ x ω) j ≤ xBar j ↔ Y j ω ≤ xBar j
      rw [hω]
    have hreal_eq : μ.real {ω | (T *ᵥ x ω) j ≤ xBar j} = μ.real (E j) := by
      rw [measureReal_def, measure_congr hset_ae, ← measureReal_def]
    simp only [Fintype.card_fin]
    rw [← hreal_eq]
    exact prob_row_mulVec_le_of_tightened T xBar ε xHat covX x hε0 hεt hx_mem hx_mean j
      (hvar j) (hcov_nn j) (htight j)
  have hinter_ae :
      (⋂ j : Fin t, E j) =ᵐ[μ] {ω | ∀ j : Fin t, (T *ᵥ x ω) j ≤ xBar j} := by
    have hae_all : ∀ᵐ ω ∂μ, ∀ j : Fin t, (T *ᵥ x ω) j = Y j ω := ae_all_iff.mpr hae
    filter_upwards [hae_all] with ω hω
    refine Set.mem_iInter.trans (forall_congr' fun j ↦ ?_)
    change Y j ω ≤ xBar j ↔ (T *ᵥ x ω) j ≤ xBar j
    rw [hω j]
  have hinter_real : μ.real (⋂ j : Fin t, E j) =
      μ.real {ω | ∀ j : Fin t, (T *ᵥ x ω) j ≤ xBar j} := by
    rw [measureReal_def, measure_congr hinter_ae, ← measureReal_def]
  rw [← hinter_real]
  exact prob_iInter_ge_of_ge_one_sub_div E hE_meas hε0.le hE_prob

/-- Deterministic tightened polyhedral input constraints:
$S K \hat{x}'_k \le \bar{u} - \sqrt{\frac{m - \epsilon}{\epsilon}}
\sqrt{\mathrm{diag}(S K \Sigma'_k K^T S^T)}$. -/
def polyhedralInputTightened {m : ℕ} (S : Matrix (Fin m) nu ℝ) (uBar : Fin m → ℝ)
    (ε : ℝ) (K : Matrix nu nx ℝ) (xHat' : nx → ℝ) (covX' : Matrix nx nx ℝ) : Prop :=
  ∀ j : Fin m,
    ((S * K) *ᵥ xHat') j ≤
      uBar j - Real.sqrt (((m : ℝ) - ε) / ε) * Real.sqrt ((S * K * covX' * Kᵀ * Sᵀ) j j)

/-- Definitional formula for `polyhedralInputTightened`. -/
theorem polyhedralInputTightened_def {m : ℕ} (S : Matrix (Fin m) nu ℝ) (uBar : Fin m → ℝ)
    (ε : ℝ) (K : Matrix nu nx ℝ) (xHat' : nx → ℝ) (covX' : Matrix nx nx ℝ) :
    polyhedralInputTightened S uBar ε K xHat' covX' =
      (∀ j : Fin m,
        ((S * K) *ᵥ xHat') j ≤
          uBar j -
            Real.sqrt (((m : ℝ) - ε) / ε) * Real.sqrt ((S * K * covX' * Kᵀ * Sᵀ) j j)) := by
  unfold polyhedralInputTightened
  rfl

/-- Input chance-constraint satisfaction $\mathbb{P}(S K x'_k \le \bar{u}) \ge 1 - \epsilon$
for $k \ge 1$ under `polyhedralInputTightened`. -/
theorem prob_input_mulVec_le_of_polyhedralInputTightened {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (S : Matrix (Fin m) nu ℝ) (uBar : Fin m → ℝ) (ε : ℝ)
    (K : Matrix nu nx ℝ) (xHat' : nx → ℝ) (covX' : Matrix nx nx ℝ) (x' : Ω → nx → ℝ)
    (hε0 : 0 < ε) (hεm : ε < (m : ℝ))
    (hx'_mem : ∀ i : nx, MemLp (fun ω ↦ x' ω i) 2 μ)
    (hx'_mean : ∀ i : nx, μ[fun ω ↦ x' ω i] = xHat' i)
    (hvar : ∀ j : Fin m,
      variance (fun ω ↦ ((S * K) *ᵥ x' ω) j) μ ≤ ((S * K) * covX' * (S * K)ᵀ) j j)
    (hcov_nn : ∀ j : Fin m, 0 ≤ ((S * K) * covX' * (S * K)ᵀ) j j)
    (htight : polyhedralInputTightened S uBar ε K xHat' covX') :
    1 - ε ≤ μ.real {ω | ∀ j : Fin m, (S *ᵥ (K *ᵥ x' ω)) j ≤ uBar j} := by
  have hmat : S * K * covX' * Kᵀ * Sᵀ = (S * K) * covX' * (S * K)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  have htight' : polyhedralStateTightened (S * K) uBar ε xHat' covX' := by
    intro j
    simpa only [polyhedralStateTightened, hmat] using htight j
  have hres := prob_mulVec_le_of_polyhedralStateTightened (S * K) uBar ε xHat' covX' x'
    hε0 hεm hx'_mem hx'_mean hvar hcov_nn htight'
  have hset :
      {ω | ∀ j : Fin m, ((S * K) *ᵥ x' ω) j ≤ uBar j} =
        {ω | ∀ j : Fin m, (S *ᵥ (K *ᵥ x' ω)) j ≤ uBar j} := by
    ext ω; simp [Matrix.mulVec_mulVec]
  rwa [← hset]

/-- Deterministic $k = 0$ input constraint satisfaction:
since $x'_0$ is deterministic ($\Sigma'_0 = 0$), $S K x'_0 \le \bar{u}$ implies
$\mathbb{P}(S K x'_0 \le \bar{u}) = 1 \ge 1 - \epsilon$ for $\epsilon \ge 0$. -/
theorem prob_input_mulVec_le_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (S : Matrix (Fin m) nu ℝ) (uBar : Fin m → ℝ) (ε : ℝ)
    (K : Matrix nu nx ℝ) (x₀' : nx → ℝ)
    (hε : 0 ≤ ε) (h0 : ∀ j : Fin m, (S *ᵥ (K *ᵥ x₀')) j ≤ uBar j) :
    1 - ε ≤ μ.real {_ω : Ω | ∀ j : Fin m, (S *ᵥ (K *ᵥ x₀')) j ≤ uBar j} := by
  have huniv :
      ({_ω : Ω | ∀ j : Fin m, (S *ᵥ (K *ᵥ x₀')) j ≤ uBar j} : Set Ω) = Set.univ := by
    ext _
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact h0
  rw [huniv, probReal_univ]
  linarith

/-- **Multi-step exact state chance-constraint satisfaction**:
for every horizon step $k \ge 0$, if the tightened constraints hold with the exact covariance
$\Sigma''^{\mathrm{exact}}_k$, then $\mathbb{P}(T x''_k \le \bar{x}) \ge 1 - \epsilon$ holds
without any external variance assumption. -/
theorem prob_openLoopState_mulVec_le_of_tightenedExact {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {t : ℕ} [DecidableEq nx] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (T : Matrix (Fin t) nx ℝ) (xBar : Fin t → ℝ) (ε : ℝ)
    (cov0 : Matrix nx nx ℝ) {covW : Matrix nx nx ℝ} (hcovW_symm : covW.IsSymm)
    (hcov0 : ∀ v : nx → ℝ, 0 ≤ v ⬝ᵥ (cov0 *ᵥ v))
    (hcovW : ∀ v : nx → ℝ, 0 ≤ v ⬝ᵥ (covW *ᵥ v))
    (xHat₀ x₀' : nx → ℝ) (x₀'' : Ω → nx → ℝ) (w' w'' : Ω → ℕ → nx → ℝ)
    (hε0 : 0 < ε) (hεt : ε < (t : ℝ))
    (hx₀''_int : Integrable x₀'' μ)
    (hw'_int : ∀ s, Integrable (fun ω ↦ w' ω s) μ)
    (hw''_int : ∀ s, Integrable (fun ω ↦ w'' ω s) μ)
    (hx₀''_mean : ∫ ω, x₀'' ω ∂μ = xHat₀)
    (hw'_mean : ∀ s, ∫ ω, w' ω s ∂μ = 0)
    (hw''_mean : ∀ s, ∫ ω, w'' ω s ∂μ = 0)
    (hx₀''_mem : ∀ c : nx → ℝ, MemLp (fun ω ↦ c ⬝ᵥ (x₀'' ω - xHat₀)) 2 μ)
    (hx₀''_cov : ∀ c : nx → ℝ, ∫ ω, (c ⬝ᵥ (x₀'' ω - xHat₀)) ^ 2 ∂μ = c ⬝ᵥ (cov0 *ᵥ c))
    (hw'_mem : ∀ (s : ℕ) (c : nx → ℝ), MemLp (fun ω ↦ c ⬝ᵥ w' ω s) 2 μ)
    (hw'_cov : ∀ (s : ℕ) (c : nx → ℝ), ∫ ω, (c ⬝ᵥ w' ω s) ^ 2 ∂μ = c ⬝ᵥ (covW *ᵥ c))
    (hw''_mem : ∀ (s : ℕ) (c : nx → ℝ), MemLp (fun ω ↦ c ⬝ᵥ w'' ω s) 2 μ)
    (hw''_cov : ∀ (s : ℕ) (c : nx → ℝ), ∫ ω, (c ⬝ᵥ w'' ω s) ^ 2 ∂μ = c ⬝ᵥ (covW *ᵥ c))
    (huncorr_Cw' : ∀ (s : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) s) * (b ⬝ᵥ w' ω s) ∂μ = 0)
    (huncorr_Xw' : ∀ (s : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) s) *
        (b ⬝ᵥ w' ω s) ∂μ = 0)
    (huncorr_Xw'' : ∀ (s : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) s) *
        (b ⬝ᵥ w'' ω s) ∂μ = 0)
    (huncorr_Cw'' : ∀ (s : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) s) * (b ⬝ᵥ w'' ω s) ∂μ = 0)
    (huncorr_w'w'' : ∀ (s : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ w' ω s) * (b ⬝ᵥ w'' ω s) ∂μ = 0)
    (k : ℕ)
    (htight : polyhedralStateTightened T xBar ε (meanOpenLoopState F G K xHat₀ x₀' k)
      (covOpenLoopStateExact F G K cov0 covW k)) :
    1 - ε ≤ μ.real {ω | ∀ j : Fin t,
      (T *ᵥ openLoopState (linearDynamics F G)
        (fun s ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) s)
        (x₀'' ω) (w'' ω) k) j ≤ xBar j} := by
  have hx_mem : ∀ i : nx,
      MemLp (fun ω ↦ openLoopState (linearDynamics F G)
        (fun s ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) s)
        (x₀'' ω) (w'' ω) k i) 2 μ := by
    intro i
    obtain ⟨hjoint_lp, _⟩ :=
      integral_joint_errOpenClosed_sq μ F G K cov0 hcovW_symm xHat₀ x₀' x₀'' w' w''
        hx₀''_mem hx₀''_cov hw'_mem hw'_cov hw''_mem hw''_cov
        huncorr_Cw' huncorr_Xw' huncorr_Xw'' huncorr_Cw'' huncorr_w'w'' k (Pi.single i 1) 0
    have herr_lp :
        MemLp (fun ω ↦ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k i) 2 μ := by
      simpa using hjoint_lp
    have hrew :
        (fun ω ↦ openLoopState (linearDynamics F G)
          (fun s ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) s)
          (x₀'' ω) (w'' ω) k i) =
        fun ω ↦ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k i +
          meanOpenLoopState F G K xHat₀ x₀' k i := by
      funext ω
      rw [openLoopState_eq_mean_add_err F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k,
        Pi.add_apply, add_comm]
    rw [hrew]
    exact herr_lp.add (memLp_const _)
  have hx_mean : ∀ i : nx,
      μ[fun ω ↦ openLoopState (linearDynamics F G)
        (fun s ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) s)
        (x₀'' ω) (w'' ω) k i] = meanOpenLoopState F G K xHat₀ x₀' k i := by
    intro i
    have hproj := congr_fun
      (integral_openLoopState_eq_mean μ F G K xHat₀ x₀' x₀'' w' w''
        hx₀''_int hw'_int hw''_int hx₀''_mean hw'_mean hw''_mean k) i
    have heval := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : nx ↦ ℝ) i).integral_comp_comm
      (integrable_openLoopState μ F G K x₀' hx₀''_int hw'_int hw''_int k)
    exact heval.trans hproj
  have hvar : ∀ j : Fin t,
      variance (fun ω ↦ (T *ᵥ openLoopState (linearDynamics F G)
        (fun s ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) s)
        (x₀'' ω) (w'' ω) k) j) μ ≤
        (T * covOpenLoopStateExact F G K cov0 covW k * Tᵀ) j j := by
    intro j
    have hrow_var := variance_dotProduct_openLoopState_eq_exact μ F G K cov0 hcovW_symm
      xHat₀ x₀' x₀'' w' w'' hx₀''_int hw'_int hw''_int hx₀''_mean hw'_mean hw''_mean
      hx₀''_mem hx₀''_cov hw'_mem hw'_cov hw''_mem hw''_cov
      huncorr_Cw' huncorr_Xw' huncorr_Xw'' huncorr_Cw'' huncorr_w'w'' k (T j)
    rw [matrix_quad_diag_eq]
    exact hrow_var.le
  have hcov_nn : ∀ j : Fin t, 0 ≤ (T * covOpenLoopStateExact F G K cov0 covW k * Tᵀ) j j := by
    intro j
    rw [matrix_quad_diag_eq]
    exact quad_covOpenLoopStateExact_nonneg F G K hcov0 hcovW_symm hcovW k (T j)
  exact prob_mulVec_le_of_polyhedralStateTightened T xBar ε
    (meanOpenLoopState F G K xHat₀ x₀' k) (covOpenLoopStateExact F G K cov0 covW k) _
    hε0 hεt hx_mem hx_mean hvar hcov_nn htight

/-- **Multi-step exact input chance-constraint satisfaction**:
for every horizon step $k \ge 0$, if the tightened input constraints hold with covariance
$\Sigma'_k$, then $\mathbb{P}(S K x'_k \le \bar{u}) \ge 1 - \epsilon$ holds without any
external variance assumption. -/
theorem prob_closedLoopInput_mulVec_le_of_tightened {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} [DecidableEq nx] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (S : Matrix (Fin m) nu ℝ) (uBar : Fin m → ℝ) (ε : ℝ)
    {covW : Matrix nx nx ℝ} (hcovW : ∀ v : nx → ℝ, 0 ≤ v ⬝ᵥ (covW *ᵥ v))
    (x₀' : nx → ℝ) (w' : Ω → ℕ → nx → ℝ)
    (hε0 : 0 < ε) (hεm : ε < (m : ℝ))
    (hw'_int : ∀ s, Integrable (fun ω ↦ w' ω s) μ)
    (hw'_mean : ∀ s, ∫ ω, w' ω s ∂μ = 0)
    (hw'_mem : ∀ (s : ℕ) (c : nx → ℝ), MemLp (fun ω ↦ c ⬝ᵥ w' ω s) 2 μ)
    (hw'_cov : ∀ (s : ℕ) (c : nx → ℝ), ∫ ω, (c ⬝ᵥ w' ω s) ^ 2 ∂μ = c ⬝ᵥ (covW *ᵥ c))
    (huncorr : ∀ (s : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) s) * (b ⬝ᵥ w' ω s) ∂μ = 0)
    (k : ℕ)
    (htight : polyhedralInputTightened S uBar ε K (meanClosedLoopState F G K x₀' k)
      (covClosedLoopState F G K covW k)) :
    1 - ε ≤ μ.real {ω | ∀ j : Fin m,
      (S *ᵥ (K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) k)) j ≤
        uBar j} := by
  have hx'_mem : ∀ i : nx,
      MemLp (fun ω ↦ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) k i) 2 μ := by
    intro i
    obtain ⟨herr_lp, _⟩ := integral_dotProduct_errClosedLoopState_sq μ F G K covW x₀' w'
      hw'_mem hw'_cov huncorr k (Pi.single i 1)
    have herr_i : MemLp (fun ω ↦ errClosedLoopState F G K x₀' (w' ω) k i) 2 μ := by
      simpa using herr_lp
    have hrew :
        (fun ω ↦ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) k i) =
        fun ω ↦ errClosedLoopState F G K x₀' (w' ω) k i + meanClosedLoopState F G K x₀' k i := by
      funext ω
      rw [closedLoopState_eq_mean_add_err F G K x₀' (w' ω) k, Pi.add_apply, add_comm]
    rw [hrew]
    exact herr_i.add (memLp_const _)
  have hx'_mean : ∀ i : nx,
      μ[fun ω ↦ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) k i] =
        meanClosedLoopState F G K x₀' k i := by
    intro i
    have hproj := congr_fun
      (integral_closedLoopState_eq_mean μ F G K x₀' w' hw'_int hw'_mean k) i
    have heval := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : nx ↦ ℝ) i).integral_comp_comm
      (integrable_closedLoopState μ F G K x₀' hw'_int k)
    exact heval.trans hproj
  have hvar : ∀ j : Fin m,
      variance (fun ω ↦ ((S * K) *ᵥ
        closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) k) j) μ ≤
        ((S * K) * covClosedLoopState F G K covW k * (S * K)ᵀ) j j := by
    intro j
    have hrow_var := variance_dotProduct_closedLoopState_eq μ F G K covW x₀' w'
      hw'_int hw'_mean hw'_mem hw'_cov huncorr k ((S * K) j)
    rw [matrix_quad_diag_eq]
    exact hrow_var.le
  have hcov_nn : ∀ j : Fin m,
      0 ≤ ((S * K) * covClosedLoopState F G K covW k * (S * K)ᵀ) j j := by
    intro j
    rw [matrix_quad_diag_eq]
    exact quad_covClosedLoopState_nonneg F G K hcovW k ((S * K) j)
  exact prob_input_mulVec_le_of_polyhedralInputTightened S uBar ε K
    (meanClosedLoopState F G K x₀' k) (covClosedLoopState F G K covW k) _
    hε0 hεm hx'_mem hx'_mean hvar hcov_nn htight

/-- **Polyhedral QP feasible set**:
the deterministic polyhedral constraint set on candidate state $x'_0 \in \mathbb{R}^{n_x}$ using
the impulse-response matrices $\Psi_{k-1}$ and one-step-ahead covariances $\Sigma''_1, \Sigma_w$:
1. $T \Psi_{k-1} x'_0 \le \bar{x} - \sqrt{\frac{t - \epsilon}{\epsilon}}
   \sqrt{\mathrm{diag}(T \Sigma''_1 T^T)} - T F^k \hat{x}''_0$ for $k = 1, \dots, N$,
2. $S K F_K^k x'_0 \le \bar{u} - \sqrt{\frac{m - \epsilon}{\epsilon}}
   \sqrt{\mathrm{diag}(S K \Sigma_w K^T S^T)}$ for $k = 1, \dots, N - 1$,
3. $S K x'_0 \le \bar{u}$. -/
def qpPolyhedralFeasible {t m : ℕ} [DecidableEq nx] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (T : Matrix (Fin t) nx ℝ) (xBar : Fin t → ℝ)
    (S : Matrix (Fin m) nu ℝ) (uBar : Fin m → ℝ) (ε : ℝ)
    (xHat₀ : nx → ℝ) (cov₁'' covW : Matrix nx nx ℝ) (N : ℕ) (x₀' : nx → ℝ) : Prop :=
  (∀ k ∈ Finset.Icc 1 N, ∀ j : Fin t,
    (T *ᵥ (psiMatrix F G K k *ᵥ x₀')) j ≤
      xBar j - Real.sqrt (((t : ℝ) - ε) / ε) * Real.sqrt ((T * cov₁'' * Tᵀ) j j) -
        (T *ᵥ (F ^ k *ᵥ xHat₀)) j) ∧
  (∀ k ∈ Finset.Icc 1 (N - 1), ∀ j : Fin m,
    (S *ᵥ (K *ᵥ ((closedLoopMatrix F G K) ^ k *ᵥ x₀'))) j ≤
      uBar j - Real.sqrt (((m : ℝ) - ε) / ε) * Real.sqrt ((S * K * covW * Kᵀ * Sᵀ) j j)) ∧
  (∀ j : Fin m, (S *ᵥ (K *ᵥ x₀')) j ≤ uBar j)

/-- Definitional formula for `qpPolyhedralFeasible`. -/
theorem qpPolyhedralFeasible_def {t m : ℕ} [DecidableEq nx] (F : Matrix nx nx ℝ)
    (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ) (T : Matrix (Fin t) nx ℝ) (xBar : Fin t → ℝ)
    (S : Matrix (Fin m) nu ℝ) (uBar : Fin m → ℝ) (ε : ℝ)
    (xHat₀ : nx → ℝ) (cov₁'' covW : Matrix nx nx ℝ) (N : ℕ) (x₀' : nx → ℝ) :
    qpPolyhedralFeasible F G K T xBar S uBar ε xHat₀ cov₁'' covW N x₀' =
      ((∀ k ∈ Finset.Icc 1 N, ∀ j : Fin t,
        (T *ᵥ (psiMatrix F G K k *ᵥ x₀')) j ≤
          xBar j - Real.sqrt (((t : ℝ) - ε) / ε) * Real.sqrt ((T * cov₁'' * Tᵀ) j j) -
            (T *ᵥ (F ^ k *ᵥ xHat₀)) j) ∧
      (∀ k ∈ Finset.Icc 1 (N - 1), ∀ j : Fin m,
        (S *ᵥ (K *ᵥ ((closedLoopMatrix F G K) ^ k *ᵥ x₀'))) j ≤
          uBar j -
            Real.sqrt (((m : ℝ) - ε) / ε) * Real.sqrt ((S * K * covW * Kᵀ * Sᵀ) j j)) ∧
      (∀ j : Fin m, (S *ᵥ (K *ᵥ x₀')) j ≤ uBar j)) := by
  unfold qpPolyhedralFeasible
  rfl

/-- Equivalence between `qpPolyhedralFeasible` and the tightened mean
trajectory inequalities evaluated with one-step-ahead covariances
$\Sigma''_1$ and $\Sigma'_1 = \Sigma_w$. -/
theorem qpPolyhedralFeasible_iff_tightened_means {t m : ℕ} [DecidableEq nx] (F : Matrix nx nx ℝ)
    (G : Matrix nx nu ℝ) (K : Matrix nu nx ℝ)
    (T : Matrix (Fin t) nx ℝ) (xBar : Fin t → ℝ)
    (S : Matrix (Fin m) nu ℝ) (uBar : Fin m → ℝ) (ε : ℝ)
    (xHat₀ : nx → ℝ) (cov0 covW : Matrix nx nx ℝ) (N : ℕ) (x₀' : nx → ℝ) :
    qpPolyhedralFeasible F G K T xBar S uBar ε xHat₀
        (covOpenLoopState F G K cov0 covW 1) covW N x₀' ↔
      (∀ k ∈ Finset.Icc 1 N,
        polyhedralStateTightened T xBar ε (meanOpenLoopState F G K xHat₀ x₀' k)
          (covOpenLoopState F G K cov0 covW 1)) ∧
      (∀ k ∈ Finset.Icc 1 (N - 1),
        polyhedralInputTightened S uBar ε K (meanClosedLoopState F G K x₀' k)
          (covClosedLoopState F G K covW 1)) ∧
      (∀ j : Fin m, (S *ᵥ (K *ᵥ meanClosedLoopState F G K x₀' 0)) j ≤ uBar j) := by
  simp only [qpPolyhedralFeasible, polyhedralStateTightened, polyhedralInputTightened,
    meanOpenLoopState_def, meanClosedLoopState_def, covClosedLoopState_one,
    pow_zero, Matrix.mul_one, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  refine and_congr ?_ (and_congr Iff.rfl Iff.rfl)
  refine forall₂_congr fun k _ ↦ forall_congr' fun j ↦ ?_
  simp only [Pi.add_apply]
  constructor <;> intro h <;> linarith

/-- **Unconditional one-step state chance-constraint satisfaction for `qpPolyhedralFeasible`**:
at $k = 1$ (when $1 \le N$), $\Sigma''_1 = \Sigma''^{\mathrm{exact}}_1$, so
`qpPolyhedralFeasible` guarantees $\mathbb{P}(T x''_1 \le \bar{x}) \ge 1 - \epsilon$ directly
without any external variance hypothesis. -/
theorem prob_state_one_mulVec_le_of_qpPolyhedralFeasible {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {t m : ℕ} [DecidableEq nx] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (T : Matrix (Fin t) nx ℝ) (xBar : Fin t → ℝ)
    (S : Matrix (Fin m) nu ℝ) (uBar : Fin m → ℝ) (ε : ℝ)
    (cov0 : Matrix nx nx ℝ) {covW : Matrix nx nx ℝ} (hcovW_symm : covW.IsSymm)
    (hcov0 : ∀ v : nx → ℝ, 0 ≤ v ⬝ᵥ (cov0 *ᵥ v))
    (hcovW : ∀ v : nx → ℝ, 0 ≤ v ⬝ᵥ (covW *ᵥ v))
    (N : ℕ) (hN : 1 ≤ N) (xHat₀ x₀' : nx → ℝ)
    (x₀'' : Ω → nx → ℝ) (w' w'' : Ω → ℕ → nx → ℝ)
    (hε0 : 0 < ε) (hεt : ε < (t : ℝ))
    (hx₀''_int : Integrable x₀'' μ)
    (hw'_int : ∀ s, Integrable (fun ω ↦ w' ω s) μ)
    (hw''_int : ∀ s, Integrable (fun ω ↦ w'' ω s) μ)
    (hx₀''_mean : ∫ ω, x₀'' ω ∂μ = xHat₀)
    (hw'_mean : ∀ s, ∫ ω, w' ω s ∂μ = 0)
    (hw''_mean : ∀ s, ∫ ω, w'' ω s ∂μ = 0)
    (hx₀''_mem : ∀ c : nx → ℝ, MemLp (fun ω ↦ c ⬝ᵥ (x₀'' ω - xHat₀)) 2 μ)
    (hx₀''_cov : ∀ c : nx → ℝ, ∫ ω, (c ⬝ᵥ (x₀'' ω - xHat₀)) ^ 2 ∂μ = c ⬝ᵥ (cov0 *ᵥ c))
    (hw'_mem : ∀ (s : ℕ) (c : nx → ℝ), MemLp (fun ω ↦ c ⬝ᵥ w' ω s) 2 μ)
    (hw'_cov : ∀ (s : ℕ) (c : nx → ℝ), ∫ ω, (c ⬝ᵥ w' ω s) ^ 2 ∂μ = c ⬝ᵥ (covW *ᵥ c))
    (hw''_mem : ∀ (s : ℕ) (c : nx → ℝ), MemLp (fun ω ↦ c ⬝ᵥ w'' ω s) 2 μ)
    (hw''_cov : ∀ (s : ℕ) (c : nx → ℝ), ∫ ω, (c ⬝ᵥ w'' ω s) ^ 2 ∂μ = c ⬝ᵥ (covW *ᵥ c))
    (huncorr_Cw' : ∀ (s : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) s) * (b ⬝ᵥ w' ω s) ∂μ = 0)
    (huncorr_Xw' : ∀ (s : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) s) *
        (b ⬝ᵥ w' ω s) ∂μ = 0)
    (huncorr_Xw'' : ∀ (s : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) s) *
        (b ⬝ᵥ w'' ω s) ∂μ = 0)
    (huncorr_Cw'' : ∀ (s : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ errClosedLoopState F G K x₀' (w' ω) s) * (b ⬝ᵥ w'' ω s) ∂μ = 0)
    (huncorr_w'w'' : ∀ (s : ℕ) (a b : nx → ℝ),
      ∫ ω, (a ⬝ᵥ w' ω s) * (b ⬝ᵥ w'' ω s) ∂μ = 0)
    (hqp : qpPolyhedralFeasible F G K T xBar S uBar ε xHat₀
      (covOpenLoopState F G K cov0 covW 1) covW N x₀') :
    1 - ε ≤ μ.real {ω | ∀ j : Fin t,
      (T *ᵥ openLoopState (linearDynamics F G)
        (fun s ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) s)
        (x₀'' ω) (w'' ω) 1) j ≤ xBar j} := by
  obtain ⟨htight_state, _, _⟩ :=
    (qpPolyhedralFeasible_iff_tightened_means F G K T xBar S uBar ε xHat₀ cov0 covW N x₀').mp hqp
  have htight1 : polyhedralStateTightened T xBar ε (meanOpenLoopState F G K xHat₀ x₀' 1)
      (covOpenLoopStateExact F G K cov0 covW 1) := by
    rw [covOpenLoopStateExact_eq_of_le_two F G K cov0 covW (by omega)]
    exact htight_state 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
  exact prob_openLoopState_mulVec_le_of_tightenedExact F G K T xBar ε cov0 hcovW_symm
    hcov0 hcovW xHat₀ x₀' x₀'' w' w'' hε0 hεt hx₀''_int hw'_int hw''_int hx₀''_mean hw'_mean
    hw''_mean hx₀''_mem hx₀''_cov hw'_mem hw'_cov hw''_mem hw''_cov huncorr_Cw' huncorr_Xw'
    huncorr_Xw'' huncorr_Cw'' huncorr_w'w'' 1 htight1

/-- **End-to-end state chance-constraint satisfaction for `qpPolyhedralFeasible`**: whenever
$x'_0$ satisfies `qpPolyhedralFeasible` and the one-step-ahead
covariance $\Sigma''_1 = F \Sigma_0 F^T + \Sigma_w$ upper-bounds the row variances
$\mathrm{Var}(T(j) x''_k) \le (T \Sigma''_1 T^T)_{j,j}$ for $k = 1, \dots, N$ (per the closed-loop
one-step-ahead covariance approximation), we have
$\mathbb{P}(T x''_k \le \bar{x}) \ge 1 - \epsilon$. -/
theorem prob_state_mulVec_le_of_qpPolyhedralFeasible {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {t m : ℕ} [DecidableEq nx] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (T : Matrix (Fin t) nx ℝ) (xBar : Fin t → ℝ)
    (S : Matrix (Fin m) nu ℝ) (uBar : Fin m → ℝ) (ε : ℝ)
    (xHat₀ : nx → ℝ) (cov0 covW : Matrix nx nx ℝ) (N : ℕ) (x₀' : nx → ℝ)
    (x₀'' : Ω → nx → ℝ) (w' w'' : Ω → ℕ → nx → ℝ)
    (hε0 : 0 < ε) (hεt : ε < (t : ℝ))
    (hx₀''_int : Integrable x₀'' μ)
    (hw'_int : ∀ s, Integrable (fun ω ↦ w' ω s) μ)
    (hw''_int : ∀ s, Integrable (fun ω ↦ w'' ω s) μ)
    (hx₀''_mean : ∫ ω, x₀'' ω ∂μ = xHat₀)
    (hw'_mean : ∀ s, ∫ ω, w' ω s ∂μ = 0)
    (hw''_mean : ∀ s, ∫ ω, w'' ω s ∂μ = 0)
    (hx_mem : ∀ k ∈ Finset.Icc 1 N, ∀ i : nx,
      MemLp (fun ω ↦ openLoopState (linearDynamics F G)
        (fun s ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) s)
        (x₀'' ω) (w'' ω) k i) 2 μ)
    (hvar : ∀ k ∈ Finset.Icc 1 N, ∀ j : Fin t,
      variance (fun ω ↦ (T *ᵥ openLoopState (linearDynamics F G)
        (fun s ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) s)
        (x₀'' ω) (w'' ω) k) j) μ ≤
        (T * covOpenLoopState F G K cov0 covW 1 * Tᵀ) j j)
    (hcov_nn : ∀ j : Fin t, 0 ≤ (T * covOpenLoopState F G K cov0 covW 1 * Tᵀ) j j)
    (hqp : qpPolyhedralFeasible F G K T xBar S uBar ε xHat₀
      (covOpenLoopState F G K cov0 covW 1) covW N x₀') :
    ∀ k ∈ Finset.Icc 1 N,
      1 - ε ≤ μ.real {ω | ∀ j : Fin t,
        (T *ᵥ openLoopState (linearDynamics F G)
          (fun s ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) s)
          (x₀'' ω) (w'' ω) k) j ≤ xBar j} := by
  obtain ⟨htight_state, _, _⟩ :=
    (qpPolyhedralFeasible_iff_tightened_means F G K T xBar S uBar ε xHat₀ cov0 covW N x₀').mp hqp
  intro k hk
  refine prob_mulVec_le_of_polyhedralStateTightened T xBar ε
    (meanOpenLoopState F G K xHat₀ x₀' k) (covOpenLoopState F G K cov0 covW 1) _
    hε0 hεt (hx_mem k hk) (fun i ↦ ?_) (hvar k hk) hcov_nn (htight_state k hk)
  have hproj := congr_fun
    (integral_openLoopState_eq_mean μ F G K xHat₀ x₀' x₀'' w' w''
      hx₀''_int hw'_int hw''_int hx₀''_mean hw'_mean hw''_mean k) i
  have heval := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : nx ↦ ℝ) i).integral_comp_comm
    (integrable_openLoopState μ F G K x₀' hx₀''_int hw'_int hw''_int k)
  exact heval.trans hproj

/-- **End-to-end input chance-constraint satisfaction for `qpPolyhedralFeasible`**: whenever
$x'_0$ satisfies `qpPolyhedralFeasible` and the one-step-ahead
covariance $\Sigma'_1 = \Sigma_w$ upper-bounds the row input variances for $k = 1, \dots, N - 1$,
$\mathbb{P}(S K x'_k \le \bar{u}) \ge 1 - \epsilon$ holds for all $k \in \{0, \dots, N - 1\}$. -/
theorem prob_input_mulVec_le_of_qpPolyhedralFeasible {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {t m : ℕ} [DecidableEq nx] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : Matrix nu nx ℝ) (T : Matrix (Fin t) nx ℝ) (xBar : Fin t → ℝ)
    (S : Matrix (Fin m) nu ℝ) (uBar : Fin m → ℝ) (ε : ℝ)
    (xHat₀ : nx → ℝ) (cov0 covW : Matrix nx nx ℝ) (N : ℕ) (x₀' : nx → ℝ)
    (w' : Ω → ℕ → nx → ℝ)
    (hε0 : 0 < ε) (hεm : ε < (m : ℝ))
    (hw'_int : ∀ s, Integrable (fun ω ↦ w' ω s) μ)
    (hw'_mean : ∀ s, ∫ ω, w' ω s ∂μ = 0)
    (hx'_mem : ∀ k ∈ Finset.Icc 1 (N - 1), ∀ i : nx,
      MemLp (fun ω ↦ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) k i) 2 μ)
    (hvar : ∀ k ∈ Finset.Icc 1 (N - 1), ∀ j : Fin m,
      variance (fun ω ↦ ((S * K) *ᵥ
        closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) k) j) μ ≤
        ((S * K) * covClosedLoopState F G K covW 1 * (S * K)ᵀ) j j)
    (hcov_nn : ∀ j : Fin m, 0 ≤ ((S * K) * covClosedLoopState F G K covW 1 * (S * K)ᵀ) j j)
    (hqp : qpPolyhedralFeasible F G K T xBar S uBar ε xHat₀
      (covOpenLoopState F G K cov0 covW 1) covW N x₀') :
    (∀ k ∈ Finset.Icc 1 (N - 1),
      1 - ε ≤ μ.real {ω | ∀ j : Fin m,
        (S *ᵥ (K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) k)) j ≤
          uBar j}) ∧
    (1 - ε ≤ μ.real {ω : Ω | ∀ j : Fin m,
      (S *ᵥ (K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) 0)) j ≤
        uBar j}) := by
  obtain ⟨_, htight_in, htight_0⟩ :=
    (qpPolyhedralFeasible_iff_tightened_means F G K T xBar S uBar ε xHat₀ cov0 covW N x₀').mp hqp
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · refine prob_input_mulVec_le_of_polyhedralInputTightened S uBar ε K
      (meanClosedLoopState F G K x₀' k) (covClosedLoopState F G K covW 1) _
      hε0 hεm (hx'_mem k hk) (fun i ↦ ?_) (hvar k hk) hcov_nn (htight_in k hk)
    have hproj := congr_fun
      (integral_closedLoopState_eq_mean μ F G K x₀' w' hw'_int hw'_mean k) i
    have heval := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : nx ↦ ℝ) i).integral_comp_comm
      (integrable_closedLoopState μ F G K x₀' hw'_int k)
    exact heval.trans hproj
  · have htight_0' : ∀ j : Fin m, (S *ᵥ (K *ᵥ x₀')) j ≤ uBar j := by
      simpa [meanClosedLoopState_zero] using htight_0
    simpa [closedLoopState_zero] using
      prob_input_mulVec_le_zero (μ := μ) S uBar ε K x₀' hε0.le htight_0'

end PolyhedralChanceConstraints

end Papers.arxiv_2303_00873
