module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashlyn Maria Mathai, Mahesh Kumar, "Optimal
   variable acceptance sampling plan for exponential distribution using Bayesian estimate under
   Type I hybrid censoring", arXiv:2311.16693, https://arxiv.org/abs/2311.16693v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Type-I Hybrid Censoring and Conditional Exponential MLE

Formalization of the exponential lifetime model, Type-I hybrid censoring scheme, likelihood,
log-likelihood, and conditional maximum likelihood estimator from Sections 1 and 2 of
`main.tex` (`arXiv:2311.16693v1`).

## Main declarations

* **Exponential lifetime density (mean parameterization)**:
  * `Papers.arxiv_2311_16693.exponentialPDFReal_inv_eq` — closed form `θ⁻¹ * Real.exp (-x / θ)` on
    `0 ≤ x` for Mathlib's `exponentialPDFReal θ⁻¹ x`.
  * `Papers.arxiv_2311_16693.integral_exponentialPDFReal_inv_eq_one` — unit normalization on `ℝ`
    for
    `0 < θ`.
  * `Papers.arxiv_2311_16693.integral_id_expMeasure_inv` — mean `θ` under `expMeasure θ⁻¹` for `0
    < θ`.
  * `Papers.arxiv_2311_16693.literalExpPDF`, `Papers.arxiv_2311_16693.measurable_literalExpPDF`,
    and
    `Papers.arxiv_2311_16693.not_integrableOn_literalExpPDF_Ioi` — the literal signed density
    expression, its measurability, and proof that it fails to be integrable on `(0, ∞)`.
* **Type-I hybrid censoring scheme**:
  * `Papers.arxiv_2311_16693.hybridTerminationTime`,
    `Papers.arxiv_2311_16693.hybridFailureCount`,
    `Papers.arxiv_2311_16693.hybridTotalTimeOnTest` — termination time `min T X_{(γ-1)}`, observed
    failure count `min γ #{i | x i ≤ T}`, and total time on test `∑ i, min (x i) T*`, with
    `_def`, sign bounds, permutation invariance (`@[simp, grind =]`), and measurability
    (`@[fun_prop]`) APIs.
  * `Papers.arxiv_2311_16693.hybridFailureCount_eq_gamma_iff`,
    `Papers.arxiv_2311_16693.hybridTerminationTime_eq_orderStatistic_of_le`,
    `Papers.arxiv_2311_16693.hybridTerminationTime_eq_of_lt` — Data type I (`D = γ`) versus Data
    type II
    (`D < γ`) characterizations.
  * `Papers.arxiv_2311_16693.hybridTotalTimeOnTest_eq_sum_orderStatistic`,
    `Papers.arxiv_2311_16693.hybridTotalTimeOnTest_nonneg`,
    `Papers.arxiv_2311_16693.hybridTotalTimeOnTest_pos`,
    `Papers.arxiv_2311_16693.hybridTotalTimeOnTest_le_mul` — exact order-statistic decomposition
    and
    bounds for total time on test.
* **Repaired Type-I hybrid censoring likelihood and conditional MLE**:
  * `Papers.arxiv_2311_16693.hybridExpLikelihood`,
    `Papers.arxiv_2311_16693.hybridExpLogLikelihood`,
    `Papers.arxiv_2311_16693.hybridExpCondMLE` — repaired likelihood, log-likelihood, and
    conditional
    MLE with positivity/nonnegativity, measurability, bounds, and log-exponential identity.
  * `Papers.arxiv_2311_16693.hybridExpCondMLE_eq_cases` — three-branch formula matching `1 ≤ D ≤ γ
    - 1`,
    `D = γ`, and `D = 0`.
  * `Papers.arxiv_2311_16693.hybridExpLikelihood_le_at_condMLE`,
    `Papers.arxiv_2311_16693.hybridExpLikelihood_lt_at_condMLE`,
    `Papers.arxiv_2311_16693.hybridExpLikelihood_strictMono_of_count_zero` — unique strict
    maximization
    when `1 ≤ D` and `0 < W`, and strict monotonicity on `(0, ∞)` when `D = 0`.
  * `Papers.arxiv_2311_16693.literalEq3Likelihood` and
    `Papers.arxiv_2311_16693.exists_literalEq3_maximizer_ne_condMLE` — witness in Data type II
    where the
    unrepaired likelihood expression has a strict maximizer different from the conditional MLE.

## Source correspondence

Formalizes `main.tex` (Sections 1 and 2, Equations (1)--(4)):
* Section 1 & Section 2:
  * `\label{eq1}`: `Papers.arxiv_2311_16693.exponentialPDFReal_inv_eq`,
    `Papers.arxiv_2311_16693.integral_exponentialPDFReal_inv_eq_one`,
    `Papers.arxiv_2311_16693.integral_id_expMeasure_inv`,
    `Papers.arxiv_2311_16693.literalExpPDF`,
    `Papers.arxiv_2311_16693.not_integrableOn_literalExpPDF_Ioi`.
  * `\label{eq2}`: `Papers.arxiv_2311_16693.hybridTerminationTime`,
    `Papers.arxiv_2311_16693.hybridFailureCount`,
    `Papers.arxiv_2311_16693.hybridTotalTimeOnTest`,
    `Papers.arxiv_2311_16693.hybridFailureCount_eq_gamma_iff`,
    `Papers.arxiv_2311_16693.hybridTerminationTime_eq_orderStatistic_of_le`,
    `Papers.arxiv_2311_16693.hybridTerminationTime_eq_of_lt`,
    `Papers.arxiv_2311_16693.hybridTotalTimeOnTest_eq_sum_orderStatistic`.
  * `\label{eq3}`: `Papers.arxiv_2311_16693.hybridExpLikelihood`,
    `Papers.arxiv_2311_16693.hybridExpLogLikelihood`,
    `Papers.arxiv_2311_16693.hybridExpLikelihood_eq_exp_logLikelihood`,
    `Papers.arxiv_2311_16693.literalEq3Likelihood`,
    `Papers.arxiv_2311_16693.exists_literalEq3_maximizer_ne_condMLE`.
  * `\label{eq4}`: `Papers.arxiv_2311_16693.hybridExpCondMLE`,
    `Papers.arxiv_2311_16693.hybridExpCondMLE_eq_cases`,
    `Papers.arxiv_2311_16693.hybridExpLikelihood_le_at_condMLE`,
    `Papers.arxiv_2311_16693.hybridExpLikelihood_lt_at_condMLE`,
    `Papers.arxiv_2311_16693.hybridExpLikelihood_strictMono_of_count_zero`.

## Formalization Notes

Two statement discrepancies in Section 2 of `main.tex`:
1. Equation writes `exp(-(-x) / ϑ)` with a doubled minus sign; `literalExpPDF`
   formalizes that literal expression and `not_integrableOn_literalExpPDF_Ioi` shows it is not
   integrable on `(0, ∞)` for `θ > 0`, whereas `exponentialPDFReal θ⁻¹` has integral `1` and mean
   `θ`.
2. Equation and the following log-likelihood display write `γ` and `n - γ` in place
   of `D` and `n - D`, which yields an incorrect MLE whenever `D < γ` (`literalEq3Likelihood` and
   `exists_literalEq3_maximizer_ne_condMLE`). Using `D` and `n - D` in `hybridExpLikelihood` and
   `hybridExpLogLikelihood` matches the conditional MLE.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_16693

open MeasureTheory ProbabilityTheory Real Set Finset

/-! ### Exponential lifetime density in mean parameterization -/

section ExponentialLifetime

/-- On `[0, ∞)`, Mathlib's exponential density with rate `θ⁻¹` equals `θ⁻¹ * Real.exp (-x / θ)`.
-/
theorem exponentialPDFReal_inv_eq {θ x : ℝ} (hx : 0 ≤ x) :
    exponentialPDFReal θ⁻¹ x = θ⁻¹ * Real.exp (-x / θ) := by
  rw [exponentialPDFReal, gammaPDFReal, ite_eq_left hx]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
  congr 2
  ring

/-- The exponential probability density with mean `θ > 0` integrates to `1` over `ℝ`. -/
theorem integral_exponentialPDFReal_inv_eq_one {θ : ℝ} (hθ : 0 < θ) :
    ∫ x, exponentialPDFReal θ⁻¹ x = 1 := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have h_one : (∫ x, (1 : ℝ) ∂expMeasure θ⁻¹) = 1 := by
    have _ : IsProbabilityMeasure (expMeasure θ⁻¹) := isProbabilityMeasure_expMeasure hr
    simp
  rw [TauCeti.Probability.integral_expMeasure_eq hr (fun _ ↦ (1 : ℝ))] at h_one
  simpa only [smul_eq_mul, mul_one] using h_one

/-- The mean of the exponential measure `expMeasure θ⁻¹` is `θ` whenever `0 < θ`. -/
theorem integral_id_expMeasure_inv {θ : ℝ} (hθ : 0 < θ) :
    ∫ x, x ∂expMeasure θ⁻¹ = θ := by
  rw [TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr hθ), inv_inv]

/-- Literal signed expression `θ⁻¹ * Real.exp (-(-x) / θ)` on `[0, ∞)` and `0` elsewhere. -/
def literalExpPDF (θ x : ℝ) : ℝ :=
  if 0 ≤ x then θ⁻¹ * Real.exp (-(-x) / θ) else 0

/-- Definitional expansion of `literalExpPDF`. -/
theorem literalExpPDF_def (θ x : ℝ) :
    literalExpPDF θ x = if 0 ≤ x then θ⁻¹ * Real.exp (-(-x) / θ) else 0 := by rfl

/-- On `[0, ∞)`, `literalExpPDF θ x` simplifies to `θ⁻¹ * Real.exp (x / θ)`. -/
@[simp, grind =]
theorem literalExpPDF_of_nonneg {θ x : ℝ} (hx : 0 ≤ x) :
    literalExpPDF θ x = θ⁻¹ * Real.exp (x / θ) := by
  rw [literalExpPDF_def, ite_eq_left hx, neg_neg]

/-- On `(-∞, 0)`, `literalExpPDF θ x` vanishes. -/
@[simp, grind =]
theorem literalExpPDF_of_neg {θ x : ℝ} (hx : x < 0) :
    literalExpPDF θ x = 0 := by
  rw [literalExpPDF_def, ite_eq_right (not_le.mpr hx)]

/-- `literalExpPDF θ` is measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_literalExpPDF (θ : ℝ) : Measurable (literalExpPDF θ) := by
  rw [show literalExpPDF θ = fun x ↦ if 0 ≤ x then θ⁻¹ * Real.exp (-(-x) / θ) else 0 by rfl]
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  fun_prop

/-- For any `θ > 0`, `literalExpPDF θ` is not Lebesgue integrable on `(0, ∞)`. -/
theorem not_integrableOn_literalExpPDF_Ioi {θ : ℝ} (hθ : 0 < θ) :
    ¬ IntegrableOn (literalExpPDF θ) (Set.Ioi 0) := by
  intro hint
  have hconst : IntegrableOn (fun _ : ℝ ↦ θ⁻¹) (Set.Ioi 0) := by
    refine hint.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := hx
    have hexp : 1 ≤ Real.exp (x / θ) := Real.one_le_exp (div_nonneg hx0.le hθ.le)
    rw [literalExpPDF_of_nonneg hx0.le, Real.norm_of_nonneg (inv_nonneg.mpr hθ.le)]
    exact le_mul_of_one_le_right (inv_nonneg.mpr hθ.le) hexp
  rw [integrableOn_const_iff] at hconst
  rcases hconst with h0 | hlt
  · exact inv_ne_zero hθ.ne' (eNorm_eq_zero.mp h0)
  · rw [Real.volume_Ioi] at hlt
    exact lt_irrefl _ hlt

end ExponentialLifetime

/-! ### Type-I hybrid censoring scheme -/

section HybridCensoringScheme

/-- Stopping time `T* = min T X_{(γ-1)}` of a Type-I hybrid censoring scheme with failure quota
`γ` and time limit `T`, defaulting to `T` when `γ = 0` or `γ > n`. -/
def hybridTerminationTime {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) : ℝ :=
  if h : 1 ≤ γ ∧ γ ≤ n then min T (TauCeti.orderStatistic ⟨γ - 1, by omega⟩ x) else T

/-- Definitional expansion of `hybridTerminationTime`. -/
theorem hybridTerminationTime_def {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) :
    hybridTerminationTime γ T x =
      if h : 1 ≤ γ ∧ γ ≤ n then min T (TauCeti.orderStatistic ⟨γ - 1, by omega⟩ x) else T := by
  rfl

/-- When `γ = 0`, `hybridTerminationTime` evaluates to the time limit `T`. -/
@[simp, grind =]
theorem hybridTerminationTime_zero {n : ℕ} (T : ℝ) (x : Fin n → ℝ) :
    hybridTerminationTime 0 T x = T := by
  simp [hybridTerminationTime_def]

/-- When `1 ≤ γ` and `γ ≤ n`, `hybridTerminationTime` is `min T X_{(γ-1)}`. -/
theorem hybridTerminationTime_eq_min {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n) (T : ℝ)
    (x : Fin n → ℝ) :
    hybridTerminationTime γ T x = min T (TauCeti.orderStatistic ⟨γ - 1, by omega⟩ x) := by
  rw [hybridTerminationTime_def, dite_eq_left ⟨hγ₁, hγn⟩]

/-- `hybridTerminationTime` never exceeds the preset time limit `T`. -/
theorem hybridTerminationTime_le {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) :
    hybridTerminationTime γ T x ≤ T := by
  rw [hybridTerminationTime_def]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- `hybridTerminationTime` is nonnegative whenever `0 ≤ T` and all entries of `x` are
nonnegative. -/
theorem hybridTerminationTime_nonneg {n γ : ℕ} {T : ℝ} {x : Fin n → ℝ}
    (hT : 0 ≤ T) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ hybridTerminationTime γ T x := by
  rw [hybridTerminationTime_def]
  split_ifs
  · rw [TauCeti.orderStatistic_def]
    exact le_min hT (hx _)
  · exact hT

/-- `hybridTerminationTime` is strictly positive whenever `0 < T` and all entries of `x` are
strictly positive. -/
theorem hybridTerminationTime_pos {n γ : ℕ} {T : ℝ} {x : Fin n → ℝ}
    (hT : 0 < T) (hx : ∀ i, 0 < x i) :
    0 < hybridTerminationTime γ T x := by
  rw [hybridTerminationTime_def]
  split_ifs
  · rw [TauCeti.orderStatistic_def]
    exact lt_min hT (hx _)
  · exact hT

/-- Permuting the sample entries preserves `hybridTerminationTime`. -/
@[simp, grind =]
theorem hybridTerminationTime_comp_perm {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    hybridTerminationTime γ T (x ∘ σ) = hybridTerminationTime γ T x := by
  rw [hybridTerminationTime_def, hybridTerminationTime_def]
  split_ifs
  · simp [TauCeti.orderStatistic_comp_perm]
  · rfl

/-- `hybridTerminationTime` is measurable in the sample vector. -/
@[fun_prop]
theorem measurable_hybridTerminationTime {n : ℕ} (γ : ℕ) (T : ℝ) :
    Measurable (hybridTerminationTime (n := n) γ T) := by
  rw [show hybridTerminationTime (n := n) γ T =
      if h : 1 ≤ γ ∧ γ ≤ n then
        fun x ↦ min T (TauCeti.orderStatistic ⟨γ - 1, by omega⟩ x)
      else fun _ ↦ T by
    funext x
    rw [hybridTerminationTime_def]
    split_ifs <;> rfl]
  split_ifs
  · exact measurable_const.min (TauCeti.measurable_orderStatistic _)
  · exact measurable_const

/-- Observed failure count `D = min γ #{i | x i ≤ T}` under Type-I hybrid censoring. -/
def hybridFailureCount {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) : ℕ :=
  min γ #{i : Fin n | x i ≤ T}

/-- Definitional expansion of `hybridFailureCount`. -/
theorem hybridFailureCount_def {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) :
    hybridFailureCount γ T x = min γ #{i : Fin n | x i ≤ T} := by rfl

/-- When `γ = 0`, `hybridFailureCount` is `0`. -/
@[simp, grind =]
theorem hybridFailureCount_zero {n : ℕ} (T : ℝ) (x : Fin n → ℝ) :
    hybridFailureCount 0 T x = 0 := by
  simp [hybridFailureCount_def]

/-- `hybridFailureCount` is bounded above by `γ`. -/
theorem hybridFailureCount_le_gamma {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) :
    hybridFailureCount γ T x ≤ γ :=
  min_le_left _ _

/-- `hybridFailureCount` is bounded above by the sample size `n`. -/
theorem hybridFailureCount_le_sampleSize {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) :
    hybridFailureCount γ T x ≤ n := by
  calc
    hybridFailureCount γ T x ≤ #{i : Fin n | x i ≤ T} := min_le_right _ _
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Finset.card_fin n

/-- Permuting the sample entries preserves `hybridFailureCount`. -/
@[simp, grind =]
theorem hybridFailureCount_comp_perm {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    hybridFailureCount γ T (x ∘ σ) = hybridFailureCount γ T x := by
  rw [hybridFailureCount_def, hybridFailureCount_def]
  congr 1
  exact Finset.card_equiv σ (by simp)

/-- `hybridFailureCount` is measurable in the sample vector. -/
@[fun_prop]
theorem measurable_hybridFailureCount {n : ℕ} (γ : ℕ) (T : ℝ) :
    Measurable (hybridFailureCount (n := n) γ T) := by
  have hcard : Measurable (fun x : Fin n → ℝ ↦ #{i : Fin n | x i ≤ T}) := by
    have hsum : (fun x : Fin n → ℝ ↦ #{i : Fin n | x i ≤ T}) =
        fun x ↦ ∑ i : Fin n, if x i ≤ T then (1 : ℕ) else 0 := by
      funext x
      rw [Finset.card_filter]
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const
  exact measurable_from_top.comp hcard

/-- Data type I characterization: when `1 ≤ γ ≤ n`, `hybridFailureCount γ T x = γ` if and only
if the `γ`-th order statistic satisfies `X_{(γ-1)} ≤ T`. -/
theorem hybridFailureCount_eq_gamma_iff {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n) (T : ℝ)
    (x : Fin n → ℝ) :
    hybridFailureCount γ T x = γ ↔ TauCeti.orderStatistic ⟨γ - 1, by omega⟩ x ≤ T := by
  rw [hybridFailureCount_def, min_eq_left_iff, TauCeti.orderStatistic_le_iff]
  change γ ≤ #{i : Fin n | x i ≤ T} ↔ γ - 1 < #{i : Fin n | x i ≤ T}
  omega

/-- In Data type I (`D = γ`), the termination time equals the `γ`-th order statistic. -/
theorem hybridTerminationTime_eq_orderStatistic_of_le {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    {T : ℝ} {x : Fin n → ℝ} (hD : hybridFailureCount γ T x = γ) :
    hybridTerminationTime γ T x = TauCeti.orderStatistic ⟨γ - 1, by omega⟩ x := by
  rw [hybridTerminationTime_eq_min hγ₁ hγn]
  exact min_eq_right ((hybridFailureCount_eq_gamma_iff hγ₁ hγn T x).mp hD)

/-- In Data type II (`D < γ`), the termination time equals the preset time limit `T`. -/
theorem hybridTerminationTime_eq_of_lt {n γ : ℕ} {T : ℝ} {x : Fin n → ℝ}
    (hD : hybridFailureCount γ T x < γ) :
    hybridTerminationTime γ T x = T := by
  rw [hybridTerminationTime_def]
  split_ifs with h
  · have hnot : ¬ (TauCeti.orderStatistic ⟨γ - 1, by omega⟩ x ≤ T) := by
      rw [← hybridFailureCount_eq_gamma_iff h.1 h.2 T x]
      exact hD.ne
    exact min_eq_left (not_le.mp hnot).le
  · rfl

/-- Total time on test `∑ i, min (x i) (hybridTerminationTime γ T x)` under Type-I hybrid
censoring. -/
def hybridTotalTimeOnTest {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, min (x i) (hybridTerminationTime γ T x)

/-- Definitional expansion of `hybridTotalTimeOnTest`. -/
theorem hybridTotalTimeOnTest_def {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) :
    hybridTotalTimeOnTest γ T x = ∑ i : Fin n, min (x i) (hybridTerminationTime γ T x) := by
  rfl

/-- Permuting the sample entries preserves `hybridTotalTimeOnTest`. -/
@[simp, grind =]
theorem hybridTotalTimeOnTest_comp_perm {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    hybridTotalTimeOnTest γ T (x ∘ σ) = hybridTotalTimeOnTest γ T x := by
  rw [hybridTotalTimeOnTest_def, hybridTotalTimeOnTest_def]
  simp only [hybridTerminationTime_comp_perm, Function.comp_apply]
  exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

/-- `hybridTotalTimeOnTest` is measurable in the sample vector. -/
@[fun_prop]
theorem measurable_hybridTotalTimeOnTest {n : ℕ} (γ : ℕ) (T : ℝ) :
    Measurable (hybridTotalTimeOnTest (n := n) γ T) := by
  rw [show hybridTotalTimeOnTest (n := n) γ T =
      fun x ↦ ∑ i : Fin n, min (x i) (hybridTerminationTime γ T x) by rfl]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_pi_apply i).min (measurable_hybridTerminationTime γ T)

private lemma orderStatistic_le_terminationTime_of_lt {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    (T : ℝ) (x : Fin n → ℝ) {j : Fin n} (hj : (j : ℕ) < hybridFailureCount γ T x) :
    TauCeti.orderStatistic j x ≤ hybridTerminationTime γ T x := by
  rcases lt_or_eq_of_le (hybridFailureCount_le_gamma γ T x) with hDlt | hDeq
  · rw [hybridTerminationTime_eq_of_lt hDlt]
    rw [TauCeti.orderStatistic_le_iff]
    have hcount : hybridFailureCount γ T x ≤ #{i : Fin n | x i ≤ T} := min_le_right _ _
    exact lt_of_lt_of_le hj hcount
  · rw [hybridTerminationTime_eq_orderStatistic_of_le hγ₁ hγn hDeq]
    have hjk : j ≤ ⟨γ - 1, by omega⟩ := by
      rw [Fin.le_def]
      dsimp only
      omega
    rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort x hjk

private lemma terminationTime_le_orderStatistic_of_le {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    (T : ℝ) (x : Fin n → ℝ) {j : Fin n} (hj : hybridFailureCount γ T x ≤ (j : ℕ)) :
    hybridTerminationTime γ T x ≤ TauCeti.orderStatistic j x := by
  rcases lt_or_eq_of_le (hybridFailureCount_le_gamma γ T x) with hDlt | hDeq
  · rw [hybridTerminationTime_eq_of_lt hDlt]
    have hD_eq : hybridFailureCount γ T x = #{i : Fin n | x i ≤ T} := by
      rw [hybridFailureCount_def] at hDlt ⊢
      exact min_eq_right (lt_of_lt_of_le (by omega) le_rfl).le
    have hnot : ¬ ((j : ℕ) < #{i : Fin n | x i ≤ T}) := by omega
    rw [← TauCeti.orderStatistic_le_iff] at hnot
    exact (not_le.mp hnot).le
  · rw [hybridTerminationTime_eq_orderStatistic_of_le hγ₁ hγn hDeq]
    have hkj : ⟨γ - 1, by omega⟩ ≤ j := by
      rw [Fin.le_def]
      dsimp only
      omega
    rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort x hkj

/-- Exact order-statistic decomposition of `hybridTotalTimeOnTest`: the sum of the first `D`
order statistics plus `(n - D) * T*`. -/
theorem hybridTotalTimeOnTest_eq_sum_orderStatistic {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    (T : ℝ) (x : Fin n → ℝ) :
    hybridTotalTimeOnTest γ T x =
      (∑ i ∈ Finset.range (hybridFailureCount γ T x),
        if hi : i < n then TauCeti.orderStatistic ⟨i, hi⟩ x else 0) +
      ((n - hybridFailureCount γ T x : ℕ) : ℝ) * hybridTerminationTime γ T x := by
  let D := hybridFailureCount γ T x
  let Tstar := hybridTerminationTime γ T x
  have hDn : D ≤ n := hybridFailureCount_le_sampleSize γ T x
  have hperm : hybridTotalTimeOnTest γ T x =
      ∑ j : Fin n, min (TauCeti.orderStatistic j x) Tstar := by
    rw [hybridTotalTimeOnTest_def]
    refine (Fintype.sum_equiv (Tuple.sort x) _ _ fun j ↦ ?_).symm
    rw [TauCeti.orderStatistic_def]
  rw [hperm]
  let sLt : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < D
  let sGe : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ ¬ ((j : ℕ) < D)
  have hsplit : (∑ j : Fin n, min (TauCeti.orderStatistic j x) Tstar) =
      (∑ j ∈ sLt, min (TauCeti.orderStatistic j x) Tstar) +
      (∑ j ∈ sGe, min (TauCeti.orderStatistic j x) Tstar) := by
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin n ↦ (j : ℕ) < D) _).symm
  have hsumLt : ∑ j ∈ sLt, min (TauCeti.orderStatistic j x) Tstar =
      ∑ i ∈ Finset.range D, if hi : i < n then TauCeti.orderStatistic ⟨i, hi⟩ x else 0 := by
    have hcongr : ∑ j ∈ sLt, min (TauCeti.orderStatistic j x) Tstar =
        ∑ j ∈ sLt, TauCeti.orderStatistic j x := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjLt : (j : ℕ) < D := (Finset.mem_filter.mp hj).2
      exact min_eq_left (orderStatistic_le_terminationTime_of_lt hγ₁ hγn T x hjLt)
    rw [hcongr]
    refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro i hi
      have hiD : i < D := Finset.mem_range.mp hi
      have hin : i < n := lt_of_lt_of_le hiD hDn
      exact ⟨⟨i, hin⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiD⟩, rfl⟩
    · intro j _
      rw [dite_eq_left j.isLt]
  have hcardLt : sLt.card = D := by
    rw [← Finset.card_range D]
    refine Finset.card_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro i hi
      have hiD : i < D := Finset.mem_range.mp hi
      exact ⟨⟨i, lt_of_lt_of_le hiD hDn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiD⟩, rfl⟩
  have hcardGe : sGe.card = n - D := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun j : Fin n ↦ (j : ℕ) < D)
    rw [Finset.card_fin] at htot
    change sLt.card + sGe.card = n at htot
    omega
  have hsumGe : ∑ j ∈ sGe, min (TauCeti.orderStatistic j x) Tstar =
      ((n - D : ℕ) : ℝ) * Tstar := by
    have hcongr : ∑ j ∈ sGe, min (TauCeti.orderStatistic j x) Tstar = ∑ _j ∈ sGe, Tstar := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjGe : D ≤ (j : ℕ) := not_lt.mp (Finset.mem_filter.mp hj).2
      exact min_eq_right (terminationTime_le_orderStatistic_of_le hγ₁ hγn T x hjGe)
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcardGe]
  rw [hsplit, hsumLt, hsumGe]

/-- `hybridTotalTimeOnTest` is nonnegative whenever `0 ≤ T` and all sample entries are
nonnegative. -/
theorem hybridTotalTimeOnTest_nonneg {n γ : ℕ} {T : ℝ} {x : Fin n → ℝ}
    (hT : 0 ≤ T) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ hybridTotalTimeOnTest γ T x := by
  rw [hybridTotalTimeOnTest_def]
  exact Finset.sum_nonneg fun i _ ↦ le_min (hx i) (hybridTerminationTime_nonneg hT hx)

/-- `hybridTotalTimeOnTest` is strictly positive whenever `1 ≤ γ ≤ n`, `0 < T`, and all sample
entries are strictly positive. -/
theorem hybridTotalTimeOnTest_pos {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n) {T : ℝ}
    {x : Fin n → ℝ} (hT : 0 < T) (hx : ∀ i, 0 < x i) :
    0 < hybridTotalTimeOnTest γ T x := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (hγ₁.trans hγn)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [hybridTotalTimeOnTest_def]
  refine Finset.sum_pos (fun i _ ↦ lt_min (hx i) ?_) hne
  rw [hybridTerminationTime_eq_min hγ₁ hγn, TauCeti.orderStatistic_def]
  exact lt_min hT (hx _)

/-- `hybridTotalTimeOnTest` never exceeds `n * T`. -/
theorem hybridTotalTimeOnTest_le_mul {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) :
    hybridTotalTimeOnTest γ T x ≤ (n : ℝ) * T := by
  rw [hybridTotalTimeOnTest_def]
  calc
    ∑ i : Fin n, min (x i) (hybridTerminationTime γ T x)
      ≤ ∑ _i : Fin n, T :=
        Finset.sum_le_sum fun i _ ↦ (min_le_right _ _).trans (hybridTerminationTime_le γ T x)
    _ = (n : ℝ) * T := by simp

end HybridCensoringScheme

/-! ### Repaired Type-I hybrid censoring likelihood and conditional MLE -/

section LikelihoodAndMLE

/-- Repaired Type-I hybrid censoring likelihood for the exponential distribution with mean `θ`:
`(θ ^ D)⁻¹ * Real.exp (-(W / θ))`, where `D` is `hybridFailureCount γ T x` and `W` is
`hybridTotalTimeOnTest γ T x`. -/
def hybridExpLikelihood {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) (θ : ℝ) : ℝ :=
  (θ ^ hybridFailureCount γ T x)⁻¹ * Real.exp (-(hybridTotalTimeOnTest γ T x / θ))

/-- Definitional expansion of `hybridExpLikelihood`. -/
theorem hybridExpLikelihood_def {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) (θ : ℝ) :
    hybridExpLikelihood γ T x θ =
      (θ ^ hybridFailureCount γ T x)⁻¹ * Real.exp (-(hybridTotalTimeOnTest γ T x / θ)) := by
  rfl

/-- Permuting the sample entries preserves `hybridExpLikelihood`. -/
@[simp, grind =]
theorem hybridExpLikelihood_comp_perm {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (θ : ℝ) :
    hybridExpLikelihood γ T (x ∘ σ) θ = hybridExpLikelihood γ T x θ := by
  simp [hybridExpLikelihood_def]

/-- `hybridExpLikelihood` is nonnegative for all `θ ≥ 0`. -/
theorem hybridExpLikelihood_nonneg {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ hybridExpLikelihood γ T x θ := by
  rw [hybridExpLikelihood_def]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hθ _)) (Real.exp_nonneg _)

/-- `hybridExpLikelihood` is strictly positive for all `θ > 0`. -/
theorem hybridExpLikelihood_pos {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    0 < hybridExpLikelihood γ T x θ := by
  rw [hybridExpLikelihood_def]
  exact mul_pos (inv_pos.mpr (pow_pos hθ _)) (Real.exp_pos _)

/-- `hybridExpLikelihood` is measurable in the sample vector. -/
@[fun_prop]
theorem measurable_hybridExpLikelihood {n : ℕ} (γ : ℕ) (T θ : ℝ) :
    Measurable (fun x : Fin n → ℝ ↦ hybridExpLikelihood γ T x θ) := by
  rw [show (fun x : Fin n → ℝ ↦ hybridExpLikelihood γ T x θ) =
      fun x ↦ (θ ^ hybridFailureCount γ T x)⁻¹ *
        Real.exp (-(hybridTotalTimeOnTest γ T x / θ)) by rfl]
  refine Measurable.mul ?_ ?_
  · exact (measurable_from_top (f := fun d : ℕ ↦ (θ ^ d)⁻¹)).comp
      (measurable_hybridFailureCount γ T)
  · exact ((measurable_hybridTotalTimeOnTest γ T).div_const θ).neg.exp

/-- Repaired Type-I hybrid censoring log-likelihood for the exponential distribution with mean `θ`:
`-(D : ℝ) * Real.log θ - W / θ`. -/
def hybridExpLogLikelihood {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) (θ : ℝ) : ℝ :=
  -(hybridFailureCount γ T x : ℝ) * Real.log θ - hybridTotalTimeOnTest γ T x / θ

/-- Definitional expansion of `hybridExpLogLikelihood`. -/
theorem hybridExpLogLikelihood_def {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) (θ : ℝ) :
    hybridExpLogLikelihood γ T x θ =
      -(hybridFailureCount γ T x : ℝ) * Real.log θ - hybridTotalTimeOnTest γ T x / θ := by
  rfl

/-- Permuting the sample entries preserves `hybridExpLogLikelihood`. -/
@[simp, grind =]
theorem hybridExpLogLikelihood_comp_perm {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (θ : ℝ) :
    hybridExpLogLikelihood γ T (x ∘ σ) θ = hybridExpLogLikelihood γ T x θ := by
  simp [hybridExpLogLikelihood_def]

/-- `hybridExpLogLikelihood` is measurable in the sample vector. -/
@[fun_prop]
theorem measurable_hybridExpLogLikelihood {n : ℕ} (γ : ℕ) (T θ : ℝ) :
    Measurable (fun x : Fin n → ℝ ↦ hybridExpLogLikelihood γ T x θ) := by
  rw [show (fun x : Fin n → ℝ ↦ hybridExpLogLikelihood γ T x θ) =
      fun x ↦ -(hybridFailureCount γ T x : ℝ) * Real.log θ -
        hybridTotalTimeOnTest γ T x / θ by rfl]
  refine Measurable.sub ?_ ((measurable_hybridTotalTimeOnTest γ T).div_const θ)
  exact ((measurable_from_top.comp (measurable_hybridFailureCount γ T)).neg).mul_const
    (Real.log θ)

/-- Conditional maximum likelihood estimator of the exponential mean under Type-I hybrid
censoring: `W / D` when `D ≠ 0`, and `n * T` when `D = 0`. -/
def hybridExpCondMLE {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) : ℝ :=
  if hybridFailureCount γ T x = 0 then (n : ℝ) * T
  else hybridTotalTimeOnTest γ T x / (hybridFailureCount γ T x : ℝ)

/-- Definitional expansion of `hybridExpCondMLE`. -/
theorem hybridExpCondMLE_def {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) :
    hybridExpCondMLE γ T x =
      if hybridFailureCount γ T x = 0 then (n : ℝ) * T
      else hybridTotalTimeOnTest γ T x / (hybridFailureCount γ T x : ℝ) := by
  rfl

/-- When no failures are observed (`D = 0`), `hybridExpCondMLE` equals `n * T`. -/
@[simp, grind =]
theorem hybridExpCondMLE_of_count_eq_zero {n : ℕ} {γ : ℕ} {T : ℝ} {x : Fin n → ℝ}
    (hD : hybridFailureCount γ T x = 0) :
    hybridExpCondMLE γ T x = (n : ℝ) * T := by
  rw [hybridExpCondMLE_def, ite_eq_left hD]

/-- When at least one failure is observed (`D ≠ 0`), `hybridExpCondMLE` equals `W / D`. -/
@[simp, grind =]
theorem hybridExpCondMLE_of_count_ne_zero {n : ℕ} {γ : ℕ} {T : ℝ} {x : Fin n → ℝ}
    (hD : hybridFailureCount γ T x ≠ 0) :
    hybridExpCondMLE γ T x = hybridTotalTimeOnTest γ T x / (hybridFailureCount γ T x : ℝ) := by
  rw [hybridExpCondMLE_def, ite_eq_right hD]

/-- Permuting the sample entries preserves `hybridExpCondMLE`. -/
@[simp, grind =]
theorem hybridExpCondMLE_comp_perm {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    hybridExpCondMLE γ T (x ∘ σ) = hybridExpCondMLE γ T x := by
  simp [hybridExpCondMLE_def]

/-- `hybridExpCondMLE` is measurable in the sample vector. -/
@[fun_prop]
theorem measurable_hybridExpCondMLE {n : ℕ} (γ : ℕ) (T : ℝ) :
    Measurable (hybridExpCondMLE (n := n) γ T) := by
  rw [show hybridExpCondMLE (n := n) γ T =
      fun x ↦ if hybridFailureCount γ T x = 0 then (n : ℝ) * T
        else hybridTotalTimeOnTest γ T x / (hybridFailureCount γ T x : ℝ) by rfl]
  refine Measurable.ite ?_ measurable_const ?_
  · exact (measurable_hybridFailureCount γ T) (measurableSet_singleton 0)
  · exact (measurable_hybridTotalTimeOnTest γ T).div
      (measurable_from_top.comp (measurable_hybridFailureCount γ T))

/-- Three-branch characterization of `hybridExpCondMLE` corresponding to `1 ≤ D ≤ γ - 1`,
`D = γ`, and `D = 0`. -/
theorem hybridExpCondMLE_eq_cases {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n) (T : ℝ)
    (x : Fin n → ℝ) :
    hybridExpCondMLE γ T x =
      if 1 ≤ hybridFailureCount γ T x ∧ hybridFailureCount γ T x ≤ γ - 1 then
        ((∑ i ∈ Finset.range (hybridFailureCount γ T x),
            if hi : i < n then TauCeti.orderStatistic ⟨i, hi⟩ x else 0) +
          ((n - hybridFailureCount γ T x : ℕ) : ℝ) * T) /
          (hybridFailureCount γ T x : ℝ)
      else if hybridFailureCount γ T x = γ then
        ((∑ i ∈ Finset.range γ,
            if hi : i < n then TauCeti.orderStatistic ⟨i, hi⟩ x else 0) +
          ((n - γ : ℕ) : ℝ) * TauCeti.orderStatistic ⟨γ - 1, by omega⟩ x) / (γ : ℝ)
      else
        (n : ℝ) * T := by
  have hle : hybridFailureCount γ T x ≤ γ := hybridFailureCount_le_gamma γ T x
  by_cases h1 : 1 ≤ hybridFailureCount γ T x ∧ hybridFailureCount γ T x ≤ γ - 1
  · rw [ite_eq_left h1, hybridExpCondMLE_of_count_ne_zero (by omega),
      hybridTotalTimeOnTest_eq_sum_orderStatistic hγ₁ hγn,
      hybridTerminationTime_eq_of_lt (by omega)]
  · rw [ite_eq_right h1]
    by_cases h2 : hybridFailureCount γ T x = γ
    · rw [ite_eq_left h2, hybridExpCondMLE_of_count_ne_zero (by omega),
        hybridTotalTimeOnTest_eq_sum_orderStatistic hγ₁ hγn, h2,
        hybridTerminationTime_eq_orderStatistic_of_le hγ₁ hγn h2]
    · rw [ite_eq_right h2, hybridExpCondMLE_of_count_eq_zero (by omega)]

/-- `hybridExpCondMLE` is nonnegative whenever `0 ≤ T` and all sample entries are nonnegative. -/
theorem hybridExpCondMLE_nonneg {n γ : ℕ} {T : ℝ} {x : Fin n → ℝ}
    (hT : 0 ≤ T) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ hybridExpCondMLE γ T x := by
  by_cases hD : hybridFailureCount γ T x = 0
  · rw [hybridExpCondMLE_of_count_eq_zero hD]
    exact mul_nonneg (Nat.cast_nonneg n) hT
  · rw [hybridExpCondMLE_of_count_ne_zero hD]
    exact div_nonneg (hybridTotalTimeOnTest_nonneg hT hx) (Nat.cast_nonneg _)

/-- `hybridExpCondMLE` is bounded above by `n * T` whenever `0 ≤ T`. -/
theorem hybridExpCondMLE_le_mul {n γ : ℕ} {T : ℝ} {x : Fin n → ℝ} (hT : 0 ≤ T) :
    hybridExpCondMLE γ T x ≤ (n : ℝ) * T := by
  by_cases hD : hybridFailureCount γ T x = 0
  · rw [hybridExpCondMLE_of_count_eq_zero hD]
  · rw [hybridExpCondMLE_of_count_ne_zero hD]
    have hD1 : (1 : ℝ) ≤ (hybridFailureCount γ T x : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hD)
    calc
      hybridTotalTimeOnTest γ T x / (hybridFailureCount γ T x : ℝ)
        ≤ ((n : ℝ) * T) / (hybridFailureCount γ T x : ℝ) := by
          gcongr
          exact hybridTotalTimeOnTest_le_mul γ T x
      _ ≤ (n : ℝ) * T :=
          div_le_self (mul_nonneg (Nat.cast_nonneg n) hT) hD1

/-- For `θ > 0`, `hybridExpLikelihood` equals `Real.exp` of `hybridExpLogLikelihood`. -/
theorem hybridExpLikelihood_eq_exp_logLikelihood {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    hybridExpLikelihood γ T x θ = Real.exp (hybridExpLogLikelihood γ T x θ) := by
  rw [hybridExpLikelihood_def, hybridExpLogLikelihood_def, sub_eq_add_neg, Real.exp_add]
  congr 1
  rw [neg_mul, Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hθ _)]

private lemma inv_pow_mul_exp_neg_div_lt {k : ℕ} (hk : 1 ≤ k) {S θ : ℝ}
    (hS : 0 < S) (hθ : 0 < θ) (hne : θ ≠ S / k) :
    (θ ^ k)⁻¹ * Real.exp (-(S / θ)) < ((S / k) ^ k)⁻¹ * Real.exp (-(S / (S / k))) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hhat_pos : 0 < S / k := div_pos hS hk_pos
  set θ_hat := S / k
  set u := θ_hat / θ
  have hu_pos : 0 < u := div_pos hhat_pos hθ
  have hu_ne : u ≠ 1 := by
    intro h
    apply hne
    have h1 : θ_hat = θ := (div_eq_one_iff_eq hθ.ne').mp h
    exact h1.symm
  have hu_sub_ne : u - 1 ≠ 0 := sub_ne_zero.mpr hu_ne
  have hexp_lt : u < Real.exp (u - 1) := by
    linarith [Real.add_one_lt_exp hu_sub_ne]
  have hprod_lt : u * Real.exp (1 - u) < 1 := by
    calc
      u * Real.exp (1 - u) < Real.exp (u - 1) * Real.exp (1 - u) :=
        mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos _)
      _ = Real.exp ((u - 1) + (1 - u)) := (Real.exp_add _ _).symm
      _ = 1 := by simp
  have hpow_lt : (u * Real.exp (1 - u)) ^ k < 1 :=
    pow_lt_one₀ (mul_nonneg hu_pos.le (Real.exp_nonneg _)) hprod_lt (by omega)
  have hratio : ((θ ^ k)⁻¹ * Real.exp (-(S / θ))) /
      ((θ_hat ^ k)⁻¹ * Real.exp (-(S / θ_hat))) = (u * Real.exp (1 - u)) ^ k := by
    have hSk : S / θ_hat = k := by
      dsimp [θ_hat]
      field_simp
    have hSu : S / θ = k * u := by
      dsimp [u, θ_hat]
      field_simp
    rw [hSk, hSu, mul_pow, ← Real.exp_nat_mul]
    rw [div_eq_mul_inv, mul_inv, inv_inv]
    have hexp_eq : Real.exp (-(↑k * u)) * (Real.exp (-↑k))⁻¹ = Real.exp (↑k * (1 - u)) := by
      rw [← Real.exp_neg, neg_neg, ← Real.exp_add]
      congr 1
      ring
    calc
      (θ ^ k)⁻¹ * Real.exp (-(↑k * u)) * (θ_hat ^ k * (Real.exp (-↑k))⁻¹)
        = (θ_hat / θ) ^ k * (Real.exp (-(↑k * u)) * (Real.exp (-↑k))⁻¹) := by
            rw [div_pow]
            ring
      _ = u ^ k * Real.exp (↑k * (1 - u)) := by rw [hexp_eq]
  have hmax_pos : 0 < (θ_hat ^ k)⁻¹ * Real.exp (-(S / θ_hat)) := by positivity
  exact (div_lt_one hmax_pos).mp (hratio.symm ▸ hpow_lt)

/-- When at least one failure is observed (`1 ≤ D`) and `0 < W`, `hybridExpCondMLE` strictly
maximizes `hybridExpLikelihood` over `(0, ∞)` at any `θ ≠ hybridExpCondMLE γ T x`. -/
theorem hybridExpLikelihood_lt_at_condMLE {n γ : ℕ} {T : ℝ} {x : Fin n → ℝ}
    (hD : 1 ≤ hybridFailureCount γ T x) (hW : 0 < hybridTotalTimeOnTest γ T x)
    {θ : ℝ} (hθ : 0 < θ) (hne : θ ≠ hybridExpCondMLE γ T x) :
    hybridExpLikelihood γ T x θ < hybridExpLikelihood γ T x (hybridExpCondMLE γ T x) := by
  have hDne : hybridFailureCount γ T x ≠ 0 := by omega
  rw [hybridExpLikelihood_def, hybridExpLikelihood_def,
    hybridExpCondMLE_of_count_ne_zero hDne]
  exact inv_pow_mul_exp_neg_div_lt hD hW hθ (by
    rwa [hybridExpCondMLE_of_count_ne_zero hDne] at hne)

/-- When at least one failure is observed (`1 ≤ D`) and `0 < W`, `hybridExpCondMLE` maximizes
`hybridExpLikelihood` over all `θ > 0`. -/
theorem hybridExpLikelihood_le_at_condMLE {n γ : ℕ} {T : ℝ} {x : Fin n → ℝ}
    (hD : 1 ≤ hybridFailureCount γ T x) (hW : 0 < hybridTotalTimeOnTest γ T x)
    {θ : ℝ} (hθ : 0 < θ) :
    hybridExpLikelihood γ T x θ ≤ hybridExpLikelihood γ T x (hybridExpCondMLE γ T x) := by
  rcases eq_or_ne θ (hybridExpCondMLE γ T x) with rfl | hne
  · exact le_rfl
  · exact (hybridExpLikelihood_lt_at_condMLE hD hW hθ hne).le

/-- When `1 ≤ γ`, `1 ≤ n`, `0 < T`, and `D = 0`, `hybridExpLikelihood` is strictly increasing on
`(0, ∞)` (so no finite MLE exists). -/
theorem hybridExpLikelihood_strictMono_of_count_zero {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hn : 1 ≤ n)
    {T : ℝ} {x : Fin n → ℝ} (hT : 0 < T) (hD : hybridFailureCount γ T x = 0) :
    StrictMonoOn (hybridExpLikelihood γ T x) (Set.Ioi 0) := by
  have hcard0 : #{i : Fin n | x i ≤ T} = 0 := by
    rw [hybridFailureCount_def] at hD
    omega
  have hall : ∀ i : Fin n, T < x i := by
    intro i
    by_contra! hle
    have hmem : i ∈ Finset.univ.filter fun i : Fin n ↦ x i ≤ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩
    have hpos : 0 < #{i : Fin n | x i ≤ T} := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  have hTstar : hybridTerminationTime γ T x = T := by
    exact hybridTerminationTime_eq_of_lt (by omega)
  have hW : hybridTotalTimeOnTest γ T x = (n : ℝ) * T := by
    rw [hybridTotalTimeOnTest_def, hTstar]
    have hcongr : (∑ i : Fin n, min (x i) T) = ∑ _i : Fin n, T :=
      Finset.sum_congr rfl fun i _ ↦ min_eq_right (hall i).le
    rw [hcongr]
    simp
  have hW_pos : 0 < hybridTotalTimeOnTest γ T x := by
    rw [hW]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    exact mul_pos hn_pos hT
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hθ₁_pos : 0 < θ₁ := hθ₁
  rw [hybridExpLikelihood_def, hybridExpLikelihood_def, hD]
  simp only [pow_zero, inv_one, one_mul, Real.exp_lt_exp, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left hW_pos hθ₁_pos hlt

/-- Literal (unrepaired) likelihood expression from the source paper, which uses `γ` in place of
`D` in both the power prefactor `θ⁻^γ` and the censored-unit count `(n - γ)`. -/
def literalEq3Likelihood {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) (θ : ℝ) : ℝ :=
  (θ ^ γ)⁻¹ * Real.exp (-(((∑ i ∈ Finset.range (hybridFailureCount γ T x),
    if hi : i < n then TauCeti.orderStatistic ⟨i, hi⟩ x else 0) +
    ((n - γ : ℕ) : ℝ) * hybridTerminationTime γ T x) / θ))

/-- Definitional expansion of `literalEq3Likelihood`. -/
theorem literalEq3Likelihood_def {n : ℕ} (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) (θ : ℝ) :
    literalEq3Likelihood γ T x θ =
      (θ ^ γ)⁻¹ * Real.exp (-(((∑ i ∈ Finset.range (hybridFailureCount γ T x),
        if hi : i < n then TauCeti.orderStatistic ⟨i, hi⟩ x else 0) +
        ((n - γ : ℕ) : ℝ) * hybridTerminationTime γ T x) / θ)) := by
  rfl

/-- Counterexample in Data type II (`1 ≤ D < γ`, with `1 ≤ γ < n`, `T > 0`, and positive sample
lifetimes): `literalEq3Likelihood` attains its strict global maximum on `(0, ∞)` at a value
distinct from `hybridExpCondMLE`. -/
theorem exists_literalEq3_maximizer_ne_condMLE :
    ∃ (n γ : ℕ) (T : ℝ) (x : Fin n → ℝ) (θ₀ : ℝ),
      1 ≤ γ ∧ γ < n ∧ 0 < T ∧ (∀ i, 0 < x i) ∧
      1 ≤ hybridFailureCount γ T x ∧ hybridFailureCount γ T x < γ ∧
      0 < θ₀ ∧
      (∀ θ > 0, θ ≠ θ₀ →
        literalEq3Likelihood γ T x θ < literalEq3Likelihood γ T x θ₀) ∧
      θ₀ ≠ hybridExpCondMLE γ T x := by
  let x : Fin 3 → ℝ := ![1, 3, 4]
  have hmono : Monotone x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x]
    norm_num
  have hsort : Tuple.sort x = Equiv.refl _ := Tuple.sort_eq_refl_iff_monotone.mpr hmono
  have hos : ∀ k : Fin 3, TauCeti.orderStatistic k x = x k := by
    intro k
    rw [TauCeti.orderStatistic_def, hsort]
    rfl
  have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ x i ≤ 2) = {0} := by
    ext i
    fin_cases i <;> simp [x] <;> norm_num
  have hD : hybridFailureCount 2 2 x = 1 := by
    rw [hybridFailureCount_def, hfilt]
    simp
  have hTstar : hybridTerminationTime 2 2 x = 2 := by
    rw [hybridTerminationTime_eq_of_lt (by omega)]
  have hW : hybridTotalTimeOnTest 2 2 x = 5 := by
    rw [hybridTotalTimeOnTest_def, hTstar, Fin.sum_univ_three]
    norm_num [x]
  refine ⟨3, 2, 2, x, 3 / 2, by omega, by omega, by norm_num, ?_, by omega, by omega,
    by norm_num, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [x]
  · intro θ hθ hne
    have hlit : ∀ t : ℝ, literalEq3Likelihood 2 2 x t = (t ^ 2)⁻¹ * Real.exp (-(3 / t)) := by
      intro t
      rw [literalEq3Likelihood_def, hD, hTstar, Finset.sum_range_one, dite_eq_left (by omega),
        hos ⟨0, by omega⟩]
      norm_num [x]
    rw [hlit θ, hlit (3 / 2)]
    have hmax := inv_pow_mul_exp_neg_div_lt (k := 2) (S := 3) (θ := θ)
      (by omega) (by norm_num) hθ (by simpa using hne)
    simpa [show (3 : ℝ) / ((2 : ℕ) : ℝ) = 3 / 2 by norm_num] using hmax
  · rw [hybridExpCondMLE_of_count_ne_zero (by omega), hD, hW]
    norm_num

end LikelihoodAndMLE

end Papers.arxiv_2311_16693
