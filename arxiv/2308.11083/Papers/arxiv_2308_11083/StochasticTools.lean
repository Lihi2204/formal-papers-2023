module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Los, Thomas Sauerwald, "An
   Improved Drift Theorem for Balanced Allocations", arXiv:2308.11083,
   https://arxiv.org/abs/2308.11083, DOI: https://doi.org/10.1145/3673900. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Adapted

import PaperLib.Probability.Kernel.LawSlice
import Mathlib.Probability.Independence.Integration

/-!
# Drift Recurrences, Concentration Bounds, and Countable i.i.d. Trajectories

This module formalizes the probabilistic drift recurrences, binomial Chernoff and bounded
differences concentration inequalities, and canonical countable i.i.d. trajectory spaces for
`arXiv:2308.11083`:
1. Geometric-arithmetic conditional expectation recurrences along filtrations and generated
   $\sigma$-algebras (`integral_le_div_one_sub_of_condExp_le_of_integral_le`,
   `integral_le_div_one_sub_of_condExp_le`, `integral_le_div_one_sub_of_condExp_comap_le`) and
   unconditional expectation bounds at arbitrary positive drift rate
   (`integral_le_two_mul_of_nonneg_drift`).
2. Multiplicative lower-tail Chernoff bounds for sums of independent binary random variables
   (`measureReal_sum_le_div_exp_le_of_le`, `measureReal_sum_le_div_exp_le`) and one-sided
   concentration via bounded independent differences (`measureReal_lt_integral_sub_le_exp`).
3. Canonical countable i.i.d. sample spaces (`iidMeasure`), finite-prefix projections and
   filtrations (`iidPrefixProj`, `iidFiltration`), recursive state trajectories (`iidTraj`), and
   one-step and two-step conditional expectation disintegration
   (`condExp_iidFiltration_eval_ae_eq`, `condExp_iidFiltration_pair_ae_eq`).

## Main declarations

* `Papers.arxiv_2308_11083.integral_le_div_one_sub_of_condExp_le_of_integral_le`,
  `Papers.arxiv_2308_11083.integral_le_div_one_sub_of_condExp_le`,
  `Papers.arxiv_2308_11083.integral_le_div_one_sub_of_condExp_comap_le`,
  `Papers.arxiv_2308_11083.integral_le_two_mul_of_nonneg_drift`
* `Papers.arxiv_2308_11083.measureReal_sum_le_div_exp_le_of_le`,
  `Papers.arxiv_2308_11083.measureReal_sum_le_div_exp_le`,
  `Papers.arxiv_2308_11083.measureReal_lt_integral_sub_le_exp`
* `Papers.arxiv_2308_11083.iidMeasure`,
  `Papers.arxiv_2308_11083.iidPrefixProj`,
  `Papers.arxiv_2308_11083.iidFiltration`,
  `Papers.arxiv_2308_11083.indep_iidFiltration_eval`,
  `Papers.arxiv_2308_11083.hasLaw_iidMeasure_eval`,
  `Papers.arxiv_2308_11083.indep_iidFiltration_pair`,
  `Papers.arxiv_2308_11083.hasLaw_iidMeasure_pair`,
  `Papers.arxiv_2308_11083.iidTraj`,
  `Papers.arxiv_2308_11083.measurable_iidTraj_prefix`,
  `Papers.arxiv_2308_11083.adapted_iidTraj`,
  `Papers.arxiv_2308_11083.condExp_iidFiltration_eval_ae_eq`,
  `Papers.arxiv_2308_11083.condExp_iidFiltration_pair_ae_eq`

## Source correspondence

* `arXiv:2308.11083`, `\label{lem:geometric_arithmetic}`:
  `Papers.arxiv_2308_11083.integral_le_div_one_sub_of_condExp_le_of_integral_le`,
  `Papers.arxiv_2308_11083.integral_le_div_one_sub_of_condExp_le`,
  `Papers.arxiv_2308_11083.integral_le_div_one_sub_of_condExp_comap_le`,
  `Papers.arxiv_2308_11083.integral_le_two_mul_of_nonneg_drift`.
* `arXiv:2308.11083`, `\label{lem:multiplicative_factor_chernoff_for_binomial}`:
  `Papers.arxiv_2308_11083.measureReal_sum_le_div_exp_le_of_le`,
  `Papers.arxiv_2308_11083.measureReal_sum_le_div_exp_le`.
* `arXiv:2308.11083`, `\label{lem:mobd}`:
  `Papers.arxiv_2308_11083.measureReal_lt_integral_sub_le_exp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_11083

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

/-! ### 1. Geometric-Arithmetic Conditional Recurrences and Nonnegative Drift Bounds -/

section DriftRecurrence

private lemma integral_le_div_one_sub_of_condExp_seq_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Integrable (X i) P)
    {m : ℕ → MeasurableSpace Ω} (hm : ∀ i, m i ≤ mΩ)
    {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : 0 < b)
    (hstep : ∀ i, P[X (i + 1) | m i] ≤ᵐ[P] fun ω ↦ X i ω * a + b)
    (h0 : ∫ ω, X 0 ω ∂P ≤ b / (1 - a)) (i : ℕ) :
    ∫ ω, X i ω ∂P ≤ b / (1 - a) := by
  have h1ma : 0 < 1 - a := sub_pos.mpr ha.2
  suffices hnorm : (∫ ω, X i ω ∂P) / b ≤ 1 / (1 - a) by
    have hmul := mul_le_mul_of_nonneg_right hnorm hb.le
    rwa [div_mul_cancel₀ _ hb.ne', one_div_mul_eq_div] at hmul
  induction i with
  | zero =>
    calc
      (∫ ω, X 0 ω ∂P) / b ≤ (b / (1 - a)) / b := div_le_div_of_nonneg_right h0 hb.le
      _ = 1 / (1 - a) := by field_simp [hb.ne', h1ma.ne']
  | succ i ih =>
    have hrhs_int : Integrable (fun ω ↦ X i ω * a + b) P :=
      ((hX i).mul_const a).add (integrable_const b)
    have hexp_step : ∫ ω, X (i + 1) ω ∂P ≤ (∫ ω, X i ω ∂P) * a + b := by
      calc
        ∫ ω, X (i + 1) ω ∂P = ∫ ω, (P[X (i + 1) | m i]) ω ∂P :=
          (integral_condExp (hm i)).symm
        _ ≤ ∫ ω, (X i ω * a + b) ∂P :=
          integral_mono_ae integrable_condExp hrhs_int (hstep i)
        _ = (∫ ω, X i ω ∂P) * a + b := by
          rw [integral_add ((hX i).mul_const a) (integrable_const b), integral_mul_const,
            integral_const, probReal_univ, smul_eq_mul, one_mul]
    calc
      (∫ ω, X (i + 1) ω ∂P) / b ≤ ((∫ ω, X i ω ∂P) * a + b) / b :=
        div_le_div_of_nonneg_right hexp_step hb.le
      _ = ((∫ ω, X i ω ∂P) / b) * a + 1 := by field_simp [hb.ne']
      _ ≤ (1 / (1 - a)) * a + 1 := by nlinarith [ha.1, ih]
      _ = 1 / (1 - a) := by
        field_simp [h1ma.ne']
        ring

/-- Filtration geometric-arithmetic expectation bound under an initial expectation bound:
if $\mathbb{E}[X_{i+1} \mid \mathcal{F}_i] \le a X_i + b$ almost surely for $a \in (0, 1)$ and
$b > 0$, and $\mathbb{E}[X_0] \le b / (1 - a)$, then $\mathbb{E}[X_i] \le b / (1 - a)$ for every
$i \in \mathbb{N}$. -/
theorem integral_le_div_one_sub_of_condExp_le_of_integral_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Integrable (X i) P) (ℱ : Filtration ℕ mΩ)
    {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : 0 < b)
    (hstep : ∀ i, P[X (i + 1) | ℱ i] ≤ᵐ[P] fun ω ↦ X i ω * a + b)
    (h0 : ∫ ω, X 0 ω ∂P ≤ b / (1 - a)) (i : ℕ) :
    ∫ ω, X i ω ∂P ≤ b / (1 - a) :=
  integral_le_div_one_sub_of_condExp_seq_le hX ℱ.le ha hb hstep h0 i

/-- Filtration geometric-arithmetic expectation bound under an almost-sure initial bound
$X_0 \le b / (1 - a)$. -/
theorem integral_le_div_one_sub_of_condExp_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Integrable (X i) P) (ℱ : Filtration ℕ mΩ)
    {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : 0 < b)
    (hstep : ∀ i, P[X (i + 1) | ℱ i] ≤ᵐ[P] fun ω ↦ X i ω * a + b)
    (h0 : X 0 ≤ᵐ[P] fun _ ↦ b / (1 - a)) (i : ℕ) :
    ∫ ω, X i ω ∂P ≤ b / (1 - a) := by
  refine integral_le_div_one_sub_of_condExp_le_of_integral_le hX ℱ ha hb hstep ?_ i
  calc
    ∫ ω, X 0 ω ∂P ≤ ∫ _, (b / (1 - a)) ∂P :=
      integral_mono_ae (hX 0) (integrable_const _) h0
    _ = b / (1 - a) := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Single-variable conditional expectation recurrence: if each $X_i$ is measurable and integrable,
$\mathbb{E}[X_{i+1} \mid X_i] \le a X_i + b$ almost surely for $a \in (0, 1)$ and $b > 0$, and
$X_0 \le b / (1 - a)$ almost surely, then $\mathbb{E}[X_i] \le b / (1 - a)$ for all
$i \in \mathbb{N}$. -/
theorem integral_le_div_one_sub_of_condExp_comap_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_int : ∀ i, Integrable (X i) P)
    {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : 0 < b)
    (hstep : ∀ i, P[X (i + 1) | MeasurableSpace.comap (X i) inferInstance] ≤ᵐ[P]
      fun ω ↦ X i ω * a + b)
    (h0 : X 0 ≤ᵐ[P] fun _ ↦ b / (1 - a)) (i : ℕ) :
    ∫ ω, X i ω ∂P ≤ b / (1 - a) := by
  refine integral_le_div_one_sub_of_condExp_seq_le hX_int (fun k ↦ (hX_meas k).comap_le)
    ha hb hstep ?_ i
  calc
    ∫ ω, X 0 ω ∂P ≤ ∫ _, (b / (1 - a)) ∂P :=
      integral_mono_ae (hX_int 0) (integrable_const _) h0
    _ = b / (1 - a) := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Unconditional expectation bound for a sequence of a.e.-nonnegative integrable random variables
satisfying $\mathbb{E}[X_{i+1} - X_i] \le -\alpha \mathbb{E}[X_i] + \alpha M_0$ for any arbitrary
positive drift rate $\alpha > 0$ (including $\alpha \ge 1$) and $M_0 \ge 0$ with
$\mathbb{E}[X_0] \le 2 M_0$. -/
theorem integral_le_two_mul_of_nonneg_drift {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX_int : ∀ i, Integrable (X i) P) (hX_nn : ∀ i, 0 ≤ᵐ[P] X i)
    {α M₀ : ℝ} (hα : 0 < α) (hM₀ : 0 ≤ M₀) (h0 : ∫ ω, X 0 ω ∂P ≤ 2 * M₀)
    (hdrift : ∀ i, ∫ ω, (X (i + 1) ω - X i ω) ∂P ≤ -α * (∫ ω, X i ω ∂P) + α * M₀)
    (i : ℕ) :
    ∫ ω, X i ω ∂P ≤ 2 * M₀ := by
  have hint_nn : ∀ k, 0 ≤ ∫ ω, X k ω ∂P := fun k ↦ integral_nonneg_of_ae (hX_nn k)
  have hrec : ∀ k, ∫ ω, X (k + 1) ω ∂P ≤ (1 - α) * (∫ ω, X k ω ∂P) + α * M₀ := fun k ↦ by
    have hd := hdrift k
    rw [integral_sub (hX_int (k + 1)) (hX_int k)] at hd
    linarith
  by_cases hα1 : α ≤ 1
  · induction i with
    | zero => exact h0
    | succ k ih =>
      have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hα1
      calc
        ∫ ω, X (k + 1) ω ∂P ≤ (1 - α) * (∫ ω, X k ω ∂P) + α * M₀ := hrec k
        _ ≤ (1 - α) * (2 * M₀) + α * M₀ := by nlinarith
        _ = (2 - α) * M₀ := by ring
        _ ≤ 2 * M₀ := by nlinarith
  · push Not at hα1
    by_cases hα2 : α ≤ 2
    · cases i with
      | zero => exact h0
      | succ k =>
        have hneg : (1 - α) * (∫ ω, X k ω ∂P) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (hint_nn k)
        linarith [hrec k, mul_le_mul_of_nonneg_right hα2 hM₀]
    · push Not at hα2
      have hnext_nn : 0 ≤ ∫ ω, X (i + 1) ω ∂P := hint_nn (i + 1)
      have hstep := hrec i
      have hmul_le : (α - 1) * (∫ ω, X i ω ∂P) ≤ (α - 1) * (2 * M₀) := by
        nlinarith
      exact le_of_mul_le_mul_left hmul_le (by linarith)

end DriftRecurrence

/-! ### 2. Multiplicative Binomial Chernoff Bound and Bounded Independent Differences -/

section Concentration

/-- Multiplicative lower-tail Chernoff bound for independent binary random variables with
marginal success probabilities at least $p \in [0, 1]$:
$\mathbb{P}(\sum_{i=1}^n X_i \le n p / e) \le \exp((2 / e - 1) n p)$. -/
theorem measureReal_sum_le_div_exp_le_of_le {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hbin : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1)
    (hprob : ∀ i, p ≤ P.real {ω | X i ω = 1}) :
    P.real {ω | ∑ i, X i ω ≤ (n : ℝ) * p / Real.exp 1} ≤
      Real.exp ((2 / Real.exp 1 - 1) * (n : ℝ) * p) := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · simp only [mul_zero, zero_div, Real.exp_zero]
    exact measureReal_le_one
  · have he_gt_one : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have he_inv_lt_one : (Real.exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ he_gt_one
    have h1me_pos : 0 < 1 - (Real.exp 1)⁻¹ := sub_pos.mpr he_inv_lt_one
    have hfactor_nn : 0 ≤ 1 - (1 - (Real.exp 1)⁻¹) * p := by
      have hp1 : (1 - (Real.exp 1)⁻¹) * p ≤ 1 - (Real.exp 1)⁻¹ :=
        mul_le_of_le_one_right h1me_pos.le hp.2
      linarith [inv_pos.mpr (Real.exp_pos 1)]
    have hcoord_mgf : ∀ i : Fin n,
        ∫ ω, Real.exp (-X i ω) ∂P ≤ Real.exp (-(1 - (Real.exp 1)⁻¹) * p) := fun i ↦ by
      let A : Set Ω := {ω | X i ω = 1}
      have hA_meas : MeasurableSet A := hmeas i (measurableSet_singleton 1)
      have hae_eq : (fun ω ↦ Real.exp (-X i ω)) =ᵐ[P]
          fun ω ↦ 1 - (1 - (Real.exp 1)⁻¹) * A.indicator (1 : Ω → ℝ) ω := by
        filter_upwards [hbin i] with ω hω
        rcases hω with h0 | h1
        · have hnotA : ω ∉ A := by simp [A, h0]
          simp [h0, hnotA]
        · have hmemA : ω ∈ A := by simp [A, h1]
          simp [h1, hmemA, Real.exp_neg]
      have hind_int : Integrable (A.indicator (1 : Ω → ℝ)) P :=
        (integrable_const (1 : ℝ)).indicator hA_meas
      have heval : ∫ ω, Real.exp (-X i ω) ∂P = 1 - (1 - (Real.exp 1)⁻¹) * P.real A := by
        rw [integral_congr_ae hae_eq,
          integral_sub (integrable_const 1) (hind_int.const_mul _),
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
          integral_indicator_one hA_meas]
      calc
        ∫ ω, Real.exp (-X i ω) ∂P = 1 - (1 - (Real.exp 1)⁻¹) * P.real A := heval
        _ ≤ 1 - (1 - (Real.exp 1)⁻¹) * p := by
          nlinarith [hprob i, h1me_pos]
        _ ≤ Real.exp (-(1 - (Real.exp 1)⁻¹) * p) := by
          have h1 := Real.add_one_le_exp (-(1 - (Real.exp 1)⁻¹) * p)
          linarith
    have hprod_eq : ∀ ω : Ω, Real.exp (-∑ i, X i ω) = ∏ i, Real.exp (-X i ω) := fun ω ↦ by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
    have hexp_sum_int : Integrable (fun ω ↦ Real.exp (-∑ i, X i ω)) P := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
      filter_upwards [eventually_all.mpr hbin] with ω hω
      have hsum_nn : 0 ≤ ∑ i, X i ω := by
        refine Finset.sum_nonneg fun i _ ↦ ?_
        rcases hω i with h0 | h1 <;> linarith
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hmgf_prod :
        ∫ ω, Real.exp (-∑ i, X i ω) ∂P ≤
          Real.exp (-(1 - (Real.exp 1)⁻¹) * (n : ℝ) * p) := by
      simp_rw [hprod_eq]
      rw [hindep.integral_fun_prod_comp (fun i ↦ (hmeas i).aemeasurable)
        (fun _ ↦ (by fun_prop : Measurable (fun x : ℝ ↦ Real.exp (-x))).aestronglyMeasurable)]
      calc
        ∏ i : Fin n, ∫ ω, Real.exp (-X i ω) ∂P
          ≤ ∏ _i : Fin n, Real.exp (-(1 - (Real.exp 1)⁻¹) * p) := by
            refine Finset.prod_le_prod₀
              (fun i _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)
              (fun i _ ↦ hcoord_mgf i)
        _ = (Real.exp (-(1 - (Real.exp 1)⁻¹) * p)) ^ n := by
            simp
        _ = Real.exp (-(1 - (Real.exp 1)⁻¹) * (n : ℝ) * p) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
    let c : ℝ := (n : ℝ) * p / Real.exp 1
    have hsub : {ω : Ω | ∑ i, X i ω ≤ c} ⊆
        {ω : Ω | Real.exp (-c) ≤ Real.exp (-∑ i, X i ω)} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      exact Real.exp_le_exp.mpr (neg_le_neg hω)
    have hmarkov : Real.exp (-c) * P.real {ω | ∑ i, X i ω ≤ c} ≤
        Real.exp (-(1 - (Real.exp 1)⁻¹) * (n : ℝ) * p) := by
      calc
        Real.exp (-c) * P.real {ω | ∑ i, X i ω ≤ c}
          ≤ Real.exp (-c) * P.real {ω | Real.exp (-c) ≤ Real.exp (-∑ i, X i ω)} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)
        _ ≤ ∫ ω, Real.exp (-∑ i, X i ω) ∂P :=
            mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
              hexp_sum_int (Real.exp (-c))
        _ ≤ Real.exp (-(1 - (Real.exp 1)⁻¹) * (n : ℝ) * p) := hmgf_prod
    have hmul := mul_le_mul_of_nonneg_left hmarkov (Real.exp_nonneg c)
    have hleft : Real.exp c * (Real.exp (-c) * P.real {ω | ∑ i, X i ω ≤ c}) =
        P.real {ω | ∑ i, X i ω ≤ c} := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hright : Real.exp c * Real.exp (-(1 - (Real.exp 1)⁻¹) * (n : ℝ) * p) =
        Real.exp ((2 / Real.exp 1 - 1) * (n : ℝ) * p) := by
      rw [← Real.exp_add]
      congr 1
      simp only [c, div_eq_mul_inv]
      ring
    linarith [hmul, hleft, hright, hfactor_nn, hp_pos]

/-- Multiplicative lower-tail Chernoff bound for independent binary random variables with common
marginal success probability $p \in [0, 1]$:
$\mathbb{P}(\sum_{i=1}^n X_i \le n p / e) \le \exp((2 / e - 1) n p)$. -/
theorem measureReal_sum_le_div_exp_le {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hbin : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1)
    (hprob : ∀ i, P.real {ω | X i ω = 1} = p) :
    P.real {ω | ∑ i, X i ω ≤ (n : ℝ) * p / Real.exp 1} ≤
      Real.exp ((2 / Real.exp 1 - 1) * (n : ℝ) * p) :=
  measureReal_sum_le_div_exp_le_of_le hindep hmeas hp hbin fun i ↦ (hprob i).ge

/-- **Method of bounded independent differences**: if $X_1, \dots, X_N$ are independent random
variables taking values in measurable spaces $\alpha_i$, and $f : (\prod_i \alpha_i) \to \mathbb{R}$
is measurable and satisfies `ProbabilityTheory.HasBoundedDifferences` with nonnegative coordinate
constants $c_i \ge 0$, then $\omega \mapsto f(X(\omega))$ is integrable and for every $\lambda > 0$,
$\mathbb{P}(f(X) < \mathbb{E}[f(X)] - \lambda) \le \exp(-\lambda^2 / (2 \sum_i c_i^2))$. -/
theorem measureReal_lt_integral_sub_le_exp {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {α : Fin N → Type*} [∀ i, MeasurableSpace (α i)]
    {X : (i : Fin N) → Ω → α i} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    {f : ((i : Fin N) → α i) → ℝ} (hf : Measurable f) {c : Fin N → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hbd : HasBoundedDifferences f c) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun ω ↦ f (fun i ↦ X i ω)) P ∧
      P.real {ω | f (fun i ↦ X i ω) < (∫ ω', f (fun i ↦ X i ω') ∂P) - lam} ≤
        Real.exp (-lam ^ 2 / (2 * ∑ i, c i ^ 2)) := by
  let Φ : Ω → ∀ i : Fin N, α i := fun ω i ↦ X i ω
  have hΦ : Measurable Φ := measurable_pi_iff.mpr hX
  let μ : ∀ i : Fin N, Measure (α i) := fun i ↦ P.map (X i)
  have hμ_prob : ∀ i, IsProbabilityMeasure (μ i) := fun _ ↦ inferInstance
  have hmap_eq : P.map Φ = Measure.pi μ :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX i).aemeasurable)).mp hindep
  have hf_pi_int : Integrable f (Measure.pi μ) := hbd.integrable μ hf
  have hf_comp_int : Integrable (fun ω ↦ f (Φ ω)) P := by
    refine (integrable_map_measure hf.aestronglyMeasurable hΦ.aemeasurable).mp ?_
    rwa [hmap_eq]
  refine ⟨hf_comp_int, ?_⟩
  by_cases hzero : ∀ i, c i = 0
  · have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    let ω₀ : Ω := Classical.choice hne
    have hconst : ∀ ω, f (Φ ω) = f (Φ ω₀) := fun ω ↦ by
      have hosc := hbd.abs_sub_le_sum (Φ ω) (Φ ω₀)
      simp only [hzero, Finset.sum_const_zero, abs_nonpos_iff, sub_eq_zero] at hosc
      exact hosc
    have hint_const : ∫ ω', f (Φ ω') ∂P = f (Φ ω₀) := by
      have hfun : (fun ω' ↦ f (Φ ω')) = fun _ ↦ f (Φ ω₀) := funext hconst
      rw [hfun, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hempty : {ω : Ω | f (Φ ω) < (∫ ω', f (Φ ω') ∂P) - lam} = ∅ := by
      ext ω
      rw [Set.mem_ofPred_eq, hconst ω, hint_const]
      simp only [Set.mem_empty_iff_false, iff_false, not_lt]
      linarith
    rw [hempty, measureReal_empty]
    exact Real.exp_nonneg _
  · push Not at hzero
    obtain ⟨i₀, hi₀⟩ := hzero
    have hci₀_pos : 0 < c i₀ := lt_of_le_of_ne (hc i₀) (Ne.symm hi₀)
    have hsum_pos : 0 < ∑ i, c i ^ 2 := by
      calc
        0 < c i₀ ^ 2 := sq_pos_of_pos hci₀_pos
        _ ≤ ∑ i, c i ^ 2 :=
          Finset.single_le_sum (fun i _ ↦ sq_nonneg (c i)) (Finset.mem_univ i₀)
    have hint_eq : ∫ ω', f (Φ ω') ∂P = ∫ x, f x ∂Measure.pi μ := by
      rw [← hmap_eq, integral_map hΦ.aemeasurable hf.aestronglyMeasurable]
    let S_pi : Set (∀ i : Fin N, α i) := {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -lam}
    have hS_pi_meas : MeasurableSet S_pi :=
      (hf.sub measurable_const) measurableSet_Iic
    have hsub : {ω : Ω | f (Φ ω) < (∫ ω', f (Φ ω') ∂P) - lam} ⊆ Φ ⁻¹' S_pi := by
      intro ω hω
      rw [Set.mem_ofPred_eq, hint_eq] at hω
      simp only [Set.mem_preimage, S_pi, Set.mem_ofPred_eq]
      linarith
    have hmap_real : P.real (Φ ⁻¹' S_pi) = (Measure.pi μ).real S_pi := by
      rw [← hmap_eq, map_measureReal_apply hΦ hS_pi_meas]
    have hmcd := hbd.measureReal_sub_integral_le_neg_le μ hf hlam.le
    have hexp_mono :
        Real.exp (-2 * lam ^ 2 / ∑ i, c i ^ 2) ≤
          Real.exp (-lam ^ 2 / (2 * ∑ i, c i ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [div_le_div_iff₀ hsum_pos (by positivity)]
      nlinarith [sq_nonneg lam, hsum_pos]
    calc
      P.real {ω | f (Φ ω) < (∫ ω', f (Φ ω') ∂P) - lam}
        ≤ P.real (Φ ⁻¹' S_pi) := measureReal_mono hsub
      _ = (Measure.pi μ).real S_pi := hmap_real
      _ ≤ Real.exp (-2 * lam ^ 2 / ∑ i, c i ^ 2) := hmcd
      _ ≤ Real.exp (-lam ^ 2 / (2 * ∑ i, c i ^ 2)) := hexp_mono

end Concentration

/-! ### 3. Countable i.i.d. Sample Spaces, Prefix Filtrations, and Recursive Trajectories -/

section IidToolkit

/-- Canonical countable product measure $\nu^{\otimes \mathbb{N}}$ on $\mathbb{N} \to E$
making the coordinate evaluations independent with marginal law $\nu$ when $\nu$ is a probability
measure. -/
noncomputable def iidMeasure {E : Type*} [MeasurableSpace E] (ν : Measure E) :
    Measure (ℕ → E) :=
  Measure.infinitePi (fun _ : ℕ ↦ ν)

lemma iidMeasure_def {E : Type*} [MeasurableSpace E] (ν : Measure E) :
    iidMeasure ν = Measure.infinitePi (fun _ : ℕ ↦ ν) := by
  rfl

/-- `iidMeasure ν` is a probability measure whenever $\nu$ is a probability measure. -/
instance instIsProbabilityMeasureIidMeasure {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (iidMeasure ν) := by
  rw [iidMeasure_def]
  infer_instance

/-- Under `iidMeasure ν`, the coordinate projections $\omega \mapsto \omega(t)$ form an independent
family of random variables. -/
theorem iIndepFun_iidMeasure_eval {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] :
    iIndepFun (fun (t : ℕ) (ω : ℕ → E) ↦ ω t) (iidMeasure ν) := by
  rw [iidMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ (e : E) ↦ e) fun _ ↦ measurable_id

/-- Finite-prefix projection restricting an infinite sample path $\omega : \mathbb{N} \to E$ to its
first $t$ coordinates $(\omega(0), \dots, \omega(t - 1)) : \mathrm{Fin}\, t \to E$. -/
def iidPrefixProj (E : Type*) (t : ℕ) (ω : ℕ → E) : Fin t → E :=
  fun s ↦ ω s.1

lemma iidPrefixProj_def (E : Type*) (t : ℕ) :
    iidPrefixProj E t = fun (ω : ℕ → E) (s : Fin t) ↦ ω s.1 := by
  rfl

@[simp, grind =]
lemma iidPrefixProj_apply (E : Type*) (t : ℕ) (ω : ℕ → E) (s : Fin t) :
    iidPrefixProj E t ω s = ω s.1 := by
  rfl

/-- The finite-prefix projection `iidPrefixProj` is measurable. -/
@[fun_prop]
theorem measurable_iidPrefixProj (E : Type*) [MeasurableSpace E] (t : ℕ) :
    Measurable (iidPrefixProj E t) :=
  Measurable.of_eval fun s ↦ measurable_pi_apply s.1

/-- Canonical natural filtration on $\mathbb{N} \to E$ generated at time $t$ by the first $t$
coordinates `iidPrefixProj E t`. -/
def iidFiltration (E : Type*) [MeasurableSpace E] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → E)) where
  seq t := MeasurableSpace.comap (iidPrefixProj E t) inferInstance
  mono' := by
    intro s t hst
    dsimp only
    let res : (Fin t → E) → (Fin s → E) := fun p i ↦ p (Fin.castLE hst i)
    have hres : Measurable res := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hcomp : iidPrefixProj E s = res ∘ iidPrefixProj E t := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hres.comap_le
  le' t := (measurable_iidPrefixProj E t).comap_le

@[simp, grind =]
lemma iidFiltration_apply (E : Type*) [MeasurableSpace E] (t : ℕ) :
    iidFiltration E t = MeasurableSpace.comap (iidPrefixProj E t) inferInstance := by
  rfl

/-- For every $s < t$, the coordinate evaluation $\omega \mapsto \omega(s)$ is measurable with
respect to `iidFiltration E t`. -/
theorem measurable_iidFiltration_eval_of_lt {E : Type*} [MeasurableSpace E] {s t : ℕ}
    (hst : s < t) :
    Measurable[iidFiltration E t] (fun ω : ℕ → E ↦ ω s) := by
  change Measurable[MeasurableSpace.comap (iidPrefixProj E t) inferInstance]
    ((fun p : Fin t → E ↦ p ⟨s, hst⟩) ∘ iidPrefixProj E t)
  exact (measurable_pi_apply (⟨s, hst⟩ : Fin t)).comp (Measurable.of_comap_le le_rfl)

/-- Under `iidMeasure ν`, the $t$-th coordinate $\omega \mapsto \omega(t)$ has marginal law
$\nu$. -/
theorem hasLaw_iidMeasure_eval {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (t : ℕ) :
    HasLaw (fun ω : ℕ → E ↦ ω t) ν (iidMeasure ν) where
  aemeasurable := (measurable_pi_apply t).aemeasurable
  map_eq := by
    rw [iidMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) t

/-- Under `iidMeasure ν`, the prefix $\sigma$-algebra `iidFiltration E t` is independent of
$\sigma(\omega \mapsto \omega(t))$. -/
theorem indep_iidFiltration_eval {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (t : ℕ) :
    Indep (iidFiltration E t)
      (MeasurableSpace.comap (fun ω : ℕ → E ↦ ω t) inferInstance) (iidMeasure ν) := by
  change IndepFun (iidPrefixProj E t) (fun ω : ℕ → E ↦ ω t) (iidMeasure ν)
  have hdisj : Disjoint (Finset.range t) ({t} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_range]
    exact lt_irrefl t
  have hind := (iIndepFun_iidMeasure_eval ν).indepFun_finset (Finset.range t) {t} hdisj
    (fun k ↦ measurable_pi_apply k)
  let φ : (∀ k : Finset.range t, E) → (Fin t → E) :=
    fun p s ↦ p ⟨s.1, Finset.mem_range.mpr s.2⟩
  let ψ : (∀ k : ({t} : Finset ℕ), E) → E :=
    fun p ↦ p ⟨t, Finset.mem_singleton_self t⟩
  have hφ : Measurable φ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hψ : Measurable ψ := measurable_pi_apply _
  exact hind.comp hφ hψ

/-- Under `iidMeasure ν`, the consecutive pair $\omega \mapsto (\omega(t), \omega(t + 1))$ has
joint law $\nu \otimes \nu$. -/
theorem hasLaw_iidMeasure_pair {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (t : ℕ) :
    HasLaw (fun ω : ℕ → E ↦ (ω t, ω (t + 1))) (ν.prod ν) (iidMeasure ν) where
  aemeasurable := ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))).aemeasurable
  map_eq := by
    rw [iidMeasure_def]
    exact Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ ν) (Nat.ne_of_lt (Nat.lt_succ_self t))

/-- Under `iidMeasure ν`, the prefix $\sigma$-algebra `iidFiltration E t` is independent of
$\sigma(\omega \mapsto (\omega(t), \omega(t + 1)))$. -/
theorem indep_iidFiltration_pair {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (t : ℕ) :
    Indep (iidFiltration E t)
      (MeasurableSpace.comap (fun ω : ℕ → E ↦ (ω t, ω (t + 1))) inferInstance)
      (iidMeasure ν) := by
  change IndepFun (iidPrefixProj E t) (fun ω : ℕ → E ↦ (ω t, ω (t + 1))) (iidMeasure ν)
  have hdisj : Disjoint (Finset.range t) ({t, t + 1} : Finset ℕ) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    rw [Finset.mem_range] at ha
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact ne_of_lt ha
    · rw [Finset.mem_singleton.mp hb']
      omega
  have hind := (iIndepFun_iidMeasure_eval ν).indepFun_finset (Finset.range t) {t, t + 1} hdisj
    (fun k ↦ measurable_pi_apply k)
  let φ : (∀ k : Finset.range t, E) → (Fin t → E) :=
    fun p s ↦ p ⟨s.1, Finset.mem_range.mpr s.2⟩
  let ψ : (∀ k : ({t, t + 1} : Finset ℕ), E) → E × E :=
    fun p ↦ (p ⟨t, Finset.mem_insert_self t _⟩,
      p ⟨t + 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self (t + 1))⟩)
  have hφ : Measurable φ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hψ : Measurable ψ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  exact hind.comp hφ hψ

/-- Recursive discrete-time trajectory driven by a sample path $\omega : \mathbb{N} \to E$,
starting at deterministic state $s_0$ and advancing via
$s_{t+1}(\omega) = \mathrm{step}_t(s_t(\omega), \omega(t))$. -/
def iidTraj {S E : Type*} (s₀ : S) (step : ℕ → S → E → S) : ℕ → (ℕ → E) → S
  | 0 => fun _ ↦ s₀
  | t + 1 => fun ω ↦ step t (iidTraj s₀ step t ω) (ω t)

lemma iidTraj_zero_def {S E : Type*} (s₀ : S) (step : ℕ → S → E → S) :
    iidTraj s₀ step 0 = fun _ ↦ s₀ := by
  rfl

lemma iidTraj_succ_def {S E : Type*} (s₀ : S) (step : ℕ → S → E → S) (t : ℕ) :
    iidTraj s₀ step (t + 1) = fun ω ↦ step t (iidTraj s₀ step t ω) (ω t) := by
  rfl

@[simp, grind =]
lemma iidTraj_zero {S E : Type*} (s₀ : S) (step : ℕ → S → E → S) (ω : ℕ → E) :
    iidTraj s₀ step 0 ω = s₀ := by
  rfl

@[simp, grind =]
lemma iidTraj_succ {S E : Type*} (s₀ : S) (step : ℕ → S → E → S) (t : ℕ) (ω : ℕ → E) :
    iidTraj s₀ step (t + 1) ω = step t (iidTraj s₀ step t ω) (ω t) := by
  rfl

/-- If every transition map $\mathrm{uncurry}(\mathrm{step}_k) : S \times E \to S$ is jointly
measurable, then `iidTraj s₀ step t` is measurable with respect to `iidFiltration E t`. -/
theorem measurable_iidTraj_prefix {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    (s₀ : S) {step : ℕ → S → E → S}
    (hstep : ∀ k, Measurable (Function.uncurry (step k))) (t : ℕ) :
    Measurable[iidFiltration E t] (iidTraj s₀ step t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have ih' : Measurable[iidFiltration E (t + 1)] (iidTraj s₀ step t) :=
      ih.mono ((iidFiltration E).mono (Nat.le_succ t)) le_rfl
    have heval : Measurable[iidFiltration E (t + 1)] (fun ω : ℕ → E ↦ ω t) :=
      measurable_iidFiltration_eval_of_lt (Nat.lt_succ_self t)
    change Measurable[iidFiltration E (t + 1)]
      (fun ω ↦ Function.uncurry (step t) (iidTraj s₀ step t ω, ω t))
    exact (hstep t).comp (ih'.prodMk heval)

/-- Any trajectory `iidTraj` with jointly measurable transition kernels is adapted to
`iidFiltration`. -/
theorem adapted_iidTraj {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    (s₀ : S) {step : ℕ → S → E → S}
    (hstep : ∀ k, Measurable (Function.uncurry (step k))) :
    Adapted (iidFiltration E) (iidTraj s₀ step) :=
  fun t ↦ measurable_iidTraj_prefix s₀ hstep t

/-- Every state variable `iidTraj s₀ step t` with jointly measurable transition kernels is
measurable on $\mathbb{N} \to E$. -/
@[fun_prop]
theorem measurable_iidTraj {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    (s₀ : S) {step : ℕ → S → E → S}
    (hstep : ∀ k, Measurable (Function.uncurry (step k))) (t : ℕ) :
    Measurable (iidTraj s₀ step t) :=
  (adapted_iidTraj s₀ hstep).measurable

/-- **One-step conditional expectation disintegration along `iidFiltration`**: if
$X : (\mathbb{N} \to E) \to S$ is measurable with respect to `iidFiltration E t`,
$\varphi : S \times E \to \mathbb{R}$ is strongly measurable, and
$\omega \mapsto \varphi(X(\omega), \omega(t))$ is integrable under `iidMeasure ν`, then
$\mathbb{E}[\varphi(X, \omega_t) \mid \mathcal{F}_t](\omega) =^{\text{a.e.}}
  \int_E \varphi(X(\omega), e)\,\mathrm{d}\nu(e)$. -/
theorem condExp_iidFiltration_eval_ae_eq {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {t : ℕ} {X : (ℕ → E) → S}
    (hX : Measurable[iidFiltration E t] X) {φ : S × E → ℝ} (hφ : StronglyMeasurable φ)
    (hφ_int : Integrable (fun ω ↦ φ (X ω, ω t)) (iidMeasure ν)) :
    (iidMeasure ν)[fun ω ↦ φ (X ω, ω t) | iidFiltration E t] =ᵐ[iidMeasure ν]
      fun ω ↦ ∫ e, φ (X ω, e) ∂ν := by
  have hY : Measurable (fun ω : ℕ → E ↦ ω t) := measurable_pi_apply t
  have hlaw := hasLaw_iidMeasure_eval ν t
  filter_upwards [condExp_comp_prod_ae_eq_lawSliceExpectation ((iidFiltration E).le t) hX hY
    (indep_iidFiltration_eval ν t) hφ hφ_int] with ω hω
  rw [hω, lawSliceExpectation_eq_integral_map hY.aemeasurable
    (hφ.comp_measurable measurable_prodMk_left).aestronglyMeasurable, hlaw.map_eq]

/-- **Two-step conditional expectation disintegration along `iidFiltration`**: if
$X : (\mathbb{N} \to E) \to S$ is measurable with respect to `iidFiltration E t`,
$\varphi : S \times (E \times E) \to \mathbb{R}$ is strongly measurable, and
$\omega \mapsto \varphi(X(\omega), (\omega(t), \omega(t + 1)))$ is integrable under `iidMeasure ν`,
then
$\mathbb{E}[\varphi(X, (\omega_t, \omega_{t+1})) \mid \mathcal{F}_t](\omega) =^{\text{a.e.}}
  \int_{E \times E} \varphi(X(\omega), p)\,\mathrm{d}(\nu \otimes \nu)(p)$. -/
theorem condExp_iidFiltration_pair_ae_eq {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {t : ℕ} {X : (ℕ → E) → S}
    (hX : Measurable[iidFiltration E t] X) {φ : S × (E × E) → ℝ} (hφ : StronglyMeasurable φ)
    (hφ_int : Integrable (fun ω ↦ φ (X ω, (ω t, ω (t + 1)))) (iidMeasure ν)) :
    (iidMeasure ν)[fun ω ↦ φ (X ω, (ω t, ω (t + 1))) | iidFiltration E t] =ᵐ[iidMeasure ν]
      fun ω ↦ ∫ p, φ (X ω, p) ∂(ν.prod ν) := by
  have hY : Measurable (fun ω : ℕ → E ↦ (ω t, ω (t + 1))) :=
    (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
  have hlaw := hasLaw_iidMeasure_pair ν t
  filter_upwards [condExp_comp_prod_ae_eq_lawSliceExpectation ((iidFiltration E).le t) hX hY
    (indep_iidFiltration_pair ν t) hφ hφ_int] with ω hω
  rw [hω, lawSliceExpectation_eq_integral_map hY.aemeasurable
    (hφ.comp_measurable measurable_prodMk_left).aestronglyMeasurable, hlaw.map_eq]

end IidToolkit

end Papers.arxiv_2308_11083
