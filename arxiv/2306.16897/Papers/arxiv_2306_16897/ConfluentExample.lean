module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "On the exact survival
   probability by setting discrete random variables in E. Sparre Andersen's model",
   arXiv:2306.16897, https://arxiv.org/abs/2306.16897, DOI:
   https://doi.org/10.3934/puqr.2023020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2306_16897.ExactSurvival
public import Papers.arxiv_2306_16897.PoissonTruncation

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Probability.Independence.InfinitePi

/-!
# Double-Root Confluent Example and End-to-End Poisson Truncation Survival Wiring

Formalization of Example 3 (`0 < p < 1` and boundary `p = 1`) and end-to-end root extraction and
survival wiring for Example 4 (`m ≥ 10`, `m = 10`, `m = 15`), proved under standard Lean axioms
(`sn-article.tex`, lines 789–832, 876).

## Formalization Notes

In `sn-article.tex` (`arXiv:2306.16897v1`, line 801), the `s` coefficient in the claim PGF is
printed as `\frac{1 + p - \sqrt{1 + p}}{2p}` instead of
`1 - \mathbb{P}(X = 0) = \frac{1 + p - \sqrt{1 - p}}{2p}` (`ex3_line801_typo_neq`), and line 792
writes `0 < p ≤ 1` whereas strict net profit requires `0 < p < 1` (`ex3Boundary_props`).
-/

public section
noncomputable section
namespace Papers.arxiv_2306_16897

open Filter MeasureTheory Metric ProbabilityTheory Topology
open scoped BigOperators ENNReal Matrix MeasureTheory

/-! ### 1. Example 3: Parametric Double-Root Confluent System (`0 < p < 1`, `m = 3`) -/

/-- Claim-zero probability `P(X = 0) = (-1 + p + √(1 - p)) / (2p)` in Example 3. -/
@[nolint defsWithUnderscore]
def ex3ProbX0 (p : ℝ) : ℝ := (-1 + p + Real.sqrt (1 - p)) / (2 * p)
/-- Definitional expansion of `ex3ProbX0`. -/
theorem ex3ProbX0_def (p : ℝ) : ex3ProbX0 p = (-1 + p + Real.sqrt (1 - p)) / (2 * p) := by rfl
/-- Double root `α = -(1 - p) / (1 - p + √(1 - p))` of the Example 3 step equation. -/
@[nolint defsWithUnderscore]
def ex3Root (p : ℝ) : ℂ := ((-(1 - p) / (1 - p + Real.sqrt (1 - p)) : ℝ) : ℂ)
/-- Definitional expansion of `ex3Root`. -/
theorem ex3Root_def (p : ℝ) :
    ex3Root p = ((-(1 - p) / (1 - p + Real.sqrt (1 - p)) : ℝ) : ℂ) := by rfl
/-- Rationalization `ex3ProbX0 p = √(1 - p) / (2 * (1 + √(1 - p)))` for `0 < p ≤ 1`. -/
theorem ex3ProbX0_eq_sqrt_div {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ex3ProbX0 p = Real.sqrt (1 - p) / (2 * (1 + Real.sqrt (1 - p))) := by
  have := Real.sqrt_nonneg (1 - p)
  rw [ex3ProbX0_def, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination 2 * Real.sq_sqrt (sub_nonneg.2 hp1)
/-- Rationalization `1 - ex3ProbX0 p = (2 + √(1 - p)) / (2 * (1 + √(1 - p)))`. -/
theorem one_sub_ex3ProbX0_eq_sqrt_div {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    1 - ex3ProbX0 p = (2 + Real.sqrt (1 - p)) / (2 * (1 + Real.sqrt (1 - p))) := by
  have := Real.sqrt_nonneg (1 - p); rw [ex3ProbX0_eq_sqrt_div hp0 hp1]; field_simp; ring
/-- Probability bounds `0 ≤ ex3ProbX0 p ≤ 1` for `0 < p ≤ 1`. -/
theorem ex3ProbX0_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 ≤ ex3ProbX0 p ∧ ex3ProbX0 p ≤ 1 := by
  have := Real.sqrt_nonneg (1 - p); rw [ex3ProbX0_eq_sqrt_div hp0 hp1]
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
/-- Strict bounds `0 < ex3ProbX0 p < 1` for `0 < p < 1`. -/
theorem ex3ProbX0_strict_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < ex3ProbX0 p ∧ ex3ProbX0 p < 1 := by
  have := Real.sqrt_pos.2 (sub_pos.2 hp1); rw [ex3ProbX0_eq_sqrt_div hp0 hp1.le]
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
/-- Refutation of the `\sqrt{1 + p}` typo in line 801 of `sn-article.tex`. -/
theorem ex3_line801_typo_neq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 - ex3ProbX0 p ≠ (1 + p - Real.sqrt (1 + p)) / (2 * p) := by
  rw [show 1 - ex3ProbX0 p = (1 + p - Real.sqrt (1 - p)) / (2 * p) by
    rw [ex3ProbX0_def]; field_simp [hp0.ne']; ring]
  intro heq; have := (div_left_inj₀ (by positivity : (2 * p : ℝ) ≠ 0)).1 heq
  linarith [Real.sqrt_lt_sqrt (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p < 1 + p)]
/-- Simplified form `ex3Root p = -√(1 - p) / (1 + √(1 - p))` for `p < 1`. -/
theorem ex3Root_eq_neg_sqrt_div {p : ℝ} (hp1 : p < 1) :
    ex3Root p = ((-Real.sqrt (1 - p) / (1 + Real.sqrt (1 - p)) : ℝ) : ℂ) := by
  have := Real.sqrt_pos.2 (sub_pos.2 hp1); rw [ex3Root_def]; congr 1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination Real.sq_sqrt (sub_pos.2 hp1).le
/-- `ex3Root p` lies in `Metric.ball 0 1 \ {0}` (in particular `≠ 0`, `≠ 1`) for `p < 1`. -/
theorem ex3Root_props {p : ℝ} (hp1 : p < 1) :
    ‖ex3Root p‖ < 1 ∧ ex3Root p ≠ 0 ∧ ex3Root p ≠ 1 := by
  rw [ex3Root_eq_neg_sqrt_div hp1]; set r := Real.sqrt (1 - p)
  have hr : 0 < r := Real.sqrt_pos.2 (sub_pos.2 hp1)
  have hneg : -r / (1 + r) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.2 hr) (by linarith)
  have hgt : -1 < -r / (1 + r) := (lt_div_iff₀ (by linarith)).2 (by linarith)
  refine ⟨by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨hgt, by linarith⟩,
    Complex.ofReal_ne_zero.2 hneg.ne, ?_⟩
  rw [← Complex.ofReal_one, ne_eq, Complex.ofReal_inj]; linarith
/-- Weight sum `ENNReal.ofReal (ex3ProbX0 p) + ENNReal.ofReal (1 - ex3ProbX0 p) = 1`. -/
theorem ex3_x0_add_x1 {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ENNReal.ofReal (ex3ProbX0 p) + ENNReal.ofReal (1 - ex3ProbX0 p) = 1 := by
  obtain ⟨h0, h1⟩ := ex3ProbX0_bounds hp0 hp1
  rw [← ENNReal.ofReal_add h0 (sub_nonneg.2 h1), add_sub_cancel, ENNReal.ofReal_one]
private lemma ex3_y1_add_y3 {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
  rw [← ENNReal.ofReal_add hp0.le (sub_nonneg.2 hp1), add_sub_cancel, ENNReal.ofReal_one]

/-- Two-point claim PMF on `{0, 1}` for Example 3. -/
@[nolint defsWithUnderscore]
def ex3ClaimPmf (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) : PMF ℕ :=
  twoPointNatPmf 0 1 (by decide) (ENNReal.ofReal (ex3ProbX0 p))
    (ENNReal.ofReal (1 - ex3ProbX0 p)) (ex3_x0_add_x1 hp0 hp1)
/-- Definitional expansion of `ex3ClaimPmf`. -/
theorem ex3ClaimPmf_def (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ex3ClaimPmf p hp0 hp1 = twoPointNatPmf 0 1 (by decide) (ENNReal.ofReal (ex3ProbX0 p))
      (ENNReal.ofReal (1 - ex3ProbX0 p)) (ex3_x0_add_x1 hp0 hp1) := by rfl
/-- Evaluation formula for `ex3ClaimPmf`. -/
@[simp] theorem ex3ClaimPmf_apply (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    ex3ClaimPmf p hp0 hp1 k = if k = 0 then ENNReal.ofReal (ex3ProbX0 p)
      else if k = 1 then ENNReal.ofReal (1 - ex3ProbX0 p) else 0 := by rfl
/-- Two-point premium PMF on `{1, 3}` for Example 3. -/
@[nolint defsWithUnderscore]
def ex3PremPmf (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) : PMF ℕ :=
  twoPointNatPmf 1 3 (by decide) (ENNReal.ofReal p) (ENNReal.ofReal (1 - p))
    (ex3_y1_add_y3 hp0 hp1)
/-- Definitional expansion of `ex3PremPmf`. -/
theorem ex3PremPmf_def (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ex3PremPmf p hp0 hp1 = twoPointNatPmf 1 3 (by decide) (ENNReal.ofReal p)
      (ENNReal.ofReal (1 - p)) (by rw [← ENNReal.ofReal_add hp0.le (sub_nonneg.2 hp1),
        add_sub_cancel, ENNReal.ofReal_one]) := by rfl
/-- Evaluation formula for `ex3PremPmf`. -/
@[simp] theorem ex3PremPmf_apply (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    ex3PremPmf p hp0 hp1 k =
      if k = 1 then ENNReal.ofReal p else if k = 3 then ENNReal.ofReal (1 - p) else 0 := by rfl
/-- Canonical `Measure.infinitePi` product probability space for Example 3 (`0 < p < 1`). -/
@[nolint defsWithUnderscore]
def ex3Measure (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : Measure ((ℕ → ℕ) × (ℕ → ℕ)) :=
  (Measure.infinitePi fun _ : ℕ ↦ (ex3ClaimPmf p hp0 hp1.le).toMeasure).prod
    (Measure.infinitePi fun _ : ℕ ↦ (ex3PremPmf p hp0 hp1.le).toMeasure)
/-- Definitional expansion of `ex3Measure`. -/
theorem ex3Measure_def (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : ex3Measure p hp0 hp1 =
    (Measure.infinitePi fun _ : ℕ ↦ (ex3ClaimPmf p hp0 hp1.le).toMeasure).prod
      (Measure.infinitePi fun _ : ℕ ↦ (ex3PremPmf p hp0 hp1.le).toMeasure) := by rfl
/-- `ex3Measure p hp0 hp1` is a probability measure. -/
instance instIsProbabilityMeasureEx3Measure (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    IsProbabilityMeasure (ex3Measure p hp0 hp1) := by rw [ex3Measure_def]; infer_instance
/-- Boundary product probability space at `p = 1` for Example 3 (`X ≡ 1, Y ≡ 1`). -/
@[nolint defsWithUnderscore]
def ex3BoundaryMeasure : Measure ((ℕ → ℕ) × (ℕ → ℕ)) :=
  (Measure.infinitePi fun _ : ℕ ↦ (ex3ClaimPmf 1 zero_lt_one le_rfl).toMeasure).prod
    (Measure.infinitePi fun _ : ℕ ↦ (ex3PremPmf 1 zero_lt_one le_rfl).toMeasure)
/-- Definitional expansion of `ex3BoundaryMeasure`. -/
theorem ex3BoundaryMeasure_def : ex3BoundaryMeasure =
    (Measure.infinitePi fun _ : ℕ ↦ (ex3ClaimPmf 1 zero_lt_one le_rfl).toMeasure).prod
      (Measure.infinitePi fun _ : ℕ ↦ (ex3PremPmf 1 zero_lt_one le_rfl).toMeasure) := by rfl
/-- `ex3BoundaryMeasure` is a probability measure. -/
instance instIsProbabilityMeasureEx3BoundaryMeasure :
    IsProbabilityMeasure ex3BoundaryMeasure := by rw [ex3BoundaryMeasure_def]; infer_instance
/-- Canonical claim coordinate sequence `X_n(ω) = ω.1 n` in Example 3. -/
@[nolint defsWithUnderscore]
def ex3ClaimSeq (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) : ℕ := ω.1 n
/-- Definitional expansion of `ex3ClaimSeq`. -/
theorem ex3ClaimSeq_def : ex3ClaimSeq = fun (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) ↦ ω.1 n := by rfl
/-- Pointwise evaluation of `ex3ClaimSeq`. -/
@[simp, grind =] theorem ex3ClaimSeq_apply (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) :
    ex3ClaimSeq n ω = ω.1 n := by rfl
/-- Canonical premium coordinate sequence `Y_n(ω) = ω.2 n` in Example 3. -/
@[nolint defsWithUnderscore]
def ex3PremSeq (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) : ℕ := ω.2 n
/-- Definitional expansion of `ex3PremSeq`. -/
theorem ex3PremSeq_def : ex3PremSeq = fun (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) ↦ ω.2 n := by rfl
/-- Pointwise evaluation of `ex3PremSeq`. -/
@[simp, grind =] theorem ex3PremSeq_apply (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) :
    ex3PremSeq n ω = ω.2 n := by rfl

private abbrev ex3Prod (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) : Measure ((ℕ → ℕ) × (ℕ → ℕ)) :=
  (Measure.infinitePi fun _ : ℕ ↦ (ex3ClaimPmf p hp0 hp1).toMeasure).prod
    (Measure.infinitePi fun _ : ℕ ↦ (ex3PremPmf p hp0 hp1).toMeasure)
private lemma measurable_ex3Claim (n : ℕ) : Measurable (ex3ClaimSeq n) :=
  (measurable_pi_apply n).comp measurable_fst
private lemma measurable_ex3Prem (n : ℕ) : Measurable (ex3PremSeq n) :=
  (measurable_pi_apply n).comp measurable_snd
private lemma ex3Prod_map_coord {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {μ : PMF ℕ}
    {proj : (ℕ → ℕ) × (ℕ → ℕ) → ℕ → ℕ} (hmp : MeasurePreserving proj (ex3Prod p hp0 hp1)
      (Measure.infinitePi fun _ : ℕ ↦ μ.toMeasure)) (n : ℕ) :
    (ex3Prod p hp0 hp1).map (fun ω ↦ proj ω n) = μ.toMeasure := by
  change (ex3Prod p hp0 hp1).map ((fun x : ℕ → ℕ ↦ x n) ∘ proj) = _
  rw [← Measure.map_map (measurable_pi_apply n) hmp.measurable, hmp.map_eq,
    Measure.infinitePi_map_eval]
private lemma ex3Prod_prob {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {μ : PMF ℕ}
    {proj : (ℕ → ℕ) × (ℕ → ℕ) → ℕ → ℕ} (hmp : MeasurePreserving proj (ex3Prod p hp0 hp1)
      (Measure.infinitePi fun _ : ℕ ↦ μ.toMeasure)) (k : ℕ) :
    (ex3Prod p hp0 hp1).real {ω | proj ω 0 = k} = (μ k).toReal := by
  have hm : Measurable (fun ω ↦ proj ω 0) := (measurable_pi_apply 0).comp hmp.measurable
  rw [measureReal_def, show {ω | proj ω 0 = k} = (fun ω ↦ proj ω 0) ⁻¹' {k} from rfl,
    ← Measure.map_apply hm (measurableSet_singleton k), ex3Prod_map_coord hp0 hp1 hmp 0,
    PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k)]
private lemma ex3Prod_coord_props {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {a b : ℕ} (hab : a ≠ b)
    {q r : ℝ≥0∞} (hqr : q + r = 1) {proj : (ℕ → ℕ) × (ℕ → ℕ) → ℕ → ℕ}
    (hmp : MeasurePreserving proj (ex3Prod p hp0 hp1)
      (Measure.infinitePi fun _ : ℕ ↦ (twoPointNatPmf a b hab q r hqr).toMeasure)) :
    (∀ᵐ ω ∂(ex3Prod p hp0 hp1), proj ω 0 = a ∨ proj ω 0 = b) ∧
      Integrable (fun ω ↦ (proj ω 0 : ℝ)) (ex3Prod p hp0 hp1) ∧
      ∫ ω, (proj ω 0 : ℝ) ∂(ex3Prod p hp0 hp1) = q.toReal * a + r.toReal * b := by
  have hm0 : Measurable (fun x : ℕ → ℕ ↦ (x 0 : ℝ)) :=
    (measurable_of_countable _).comp (measurable_pi_apply 0)
  obtain ⟨hI, hE⟩ := twoPointNatPmf_integral_cast hab hqr
  exact ⟨hmp.quasiMeasurePreserving.ae (ae_mem_twoPoint_infinitePi hab hqr 0),
    (integrable_map_measure hm0.aestronglyMeasurable hmp.measurable.aemeasurable).1
      (hmp.map_eq ▸ hI),
    by rw [← integral_map hmp.measurable.aemeasurable hm0.aestronglyMeasurable, hmp.map_eq, hE]⟩

/-- Independence, identical distribution, `Y_0 ≤ 3`, and integrability in Example 3. -/
theorem ex3_model_props {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let P := ex3Measure p hp0 hp1
    iIndepFun ex3ClaimSeq P ∧ iIndepFun ex3PremSeq P ∧
    IndepFun (fun ω n ↦ ex3ClaimSeq n ω) (fun ω n ↦ ex3PremSeq n ω) P ∧
    (∀ n, IdentDistrib (ex3ClaimSeq n) (ex3ClaimSeq 0) P P) ∧
    (∀ n, IdentDistrib (ex3PremSeq n) (ex3PremSeq 0) P P) ∧
    (∀ᵐ ω ∂P, ex3PremSeq 0 ω ≤ 3) ∧ Integrable (fun ω ↦ (ex3ClaimSeq 0 ω : ℝ)) P := by
  let mc := ex3Prod_map_coord hp0 hp1.le measurePreserving_fst
  let mp := ex3Prod_map_coord hp0 hp1.le measurePreserving_snd
  exact ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun n ↦
      (measurable_ex3Claim n).aemeasurable).2
      (measurePreserving_fst.map_eq.trans (congrArg _ (funext fun n ↦ (mc n).symm))),
    (iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun n ↦ (measurable_ex3Prem n).aemeasurable).2
      (measurePreserving_snd.map_eq.trans (congrArg _ (funext fun n ↦ (mp n).symm))),
    indepFun_prod measurable_id measurable_id,
    fun n ↦ ⟨(measurable_ex3Claim n).aemeasurable, (measurable_ex3Claim 0).aemeasurable,
      (mc n).trans (mc 0).symm⟩,
    fun n ↦ ⟨(measurable_ex3Prem n).aemeasurable, (measurable_ex3Prem 0).aemeasurable,
      (mp n).trans (mp 0).symm⟩,
    (ex3Prod_coord_props hp0 hp1.le (by decide) (ex3_y1_add_y3 hp0 hp1.le)
      measurePreserving_snd).1.mono fun _ h ↦ by rw [ex3PremSeq_apply]; omega,
    (ex3Prod_coord_props hp0 hp1.le (by decide) (ex3_x0_add_x1 hp0 hp1.le)
      measurePreserving_fst).2.1⟩

/-- Exact net-profit expectation and strict positivity for all `0 < p < 1` in Example 3. -/
theorem ex3_net_profit_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ ω, ((ex3PremSeq 0 ω : ℝ) - (ex3ClaimSeq 0 ω : ℝ)) ∂(ex3Measure p hp0 hp1) =
      Real.sqrt (1 - p) * (1 + 2 * Real.sqrt (1 - p)) ^ 2 / (2 * (1 + Real.sqrt (1 - p))) ∧
      0 < ∫ ω, ((ex3PremSeq 0 ω : ℝ) - (ex3ClaimSeq 0 ω : ℝ)) ∂(ex3Measure p hp0 hp1) := by
  obtain ⟨_, hX, hEX⟩ := ex3Prod_coord_props hp0 hp1.le (by decide) (ex3_x0_add_x1 hp0 hp1.le)
    measurePreserving_fst
  obtain ⟨_, hY, hEY⟩ := ex3Prod_coord_props hp0 hp1.le (by decide) (ex3_y1_add_y3 hp0 hp1.le)
    measurePreserving_snd
  have heq : ∫ ω, ((ex3PremSeq 0 ω : ℝ) - (ex3ClaimSeq 0 ω : ℝ)) ∂(ex3Measure p hp0 hp1) =
      Real.sqrt (1 - p) * (1 + 2 * Real.sqrt (1 - p)) ^ 2 /
        (2 * (1 + Real.sqrt (1 - p))) := by
    simp only [ex3Measure_def, ex3ClaimSeq_apply, ex3PremSeq_apply] at hX hY ⊢
    rw [integral_sub hY hX, hEY, hEX, ENNReal.toReal_ofReal hp0.le,
      ENNReal.toReal_ofReal (sub_nonneg.2 hp1.le),
      ENNReal.toReal_ofReal (sub_nonneg.2 (ex3ProbX0_bounds hp0 hp1.le).2),
      one_sub_ex3ProbX0_eq_sqrt_div hp0 hp1.le]
    have := Real.sqrt_nonneg (1 - p); have := Real.sq_sqrt (sub_nonneg.2 hp1.le)
    generalize Real.sqrt (1 - p) = r at *; rw [show p = 1 - r ^ 2 by linarith]
    simp; field_simp; ring
  have := Real.sqrt_pos.2 (sub_pos.2 hp1); exact ⟨heq, by rw [heq]; positivity⟩

/-- Explicit step masses `stepPmf` at `-3, -2, -1` and `0 < stepPmf ... (-3)` in Example 3. -/
theorem ex3_stepPmf_props {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let P := ex3Measure p hp0 hp1
    stepPmf P (ex3ClaimSeq 0) (ex3PremSeq 0) (-3) = ex3ProbX0 p * (1 - p) ∧
    stepPmf P (ex3ClaimSeq 0) (ex3PremSeq 0) (-2) = (1 - ex3ProbX0 p) * (1 - p) ∧
    stepPmf P (ex3ClaimSeq 0) (ex3PremSeq 0) (-1) = ex3ProbX0 p * p ∧
    0 < stepPmf P (ex3ClaimSeq 0) (ex3PremSeq 0) (-3) := by
  have hXY0 : IndepFun (ex3ClaimSeq 0) (ex3PremSeq 0) (ex3Measure p hp0 hp1) :=
    (ex3_model_props hp0 hp1).2.2.1.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
  have hc_ae := (ex3Prod_coord_props hp0 hp1.le (by decide) (ex3_x0_add_x1 hp0 hp1.le)
    measurePreserving_fst).1
  have hp_ae := (ex3Prod_coord_props hp0 hp1.le (by decide) (ex3_y1_add_y3 hp0 hp1.le)
    measurePreserving_snd).1
  have hf_pair (a b : ℕ) {j : ℤ} (h : ∀ x : ℕ, x = 0 ∨ x = 1 → ∀ y : ℕ, y = 1 ∨ y = 3 →
      ((x : ℤ) - (y : ℤ) = j ↔ x = a ∧ y = b)) :
      stepPmf (ex3Measure p hp0 hp1) (ex3ClaimSeq 0) (ex3PremSeq 0) j =
        (ex3ClaimPmf p hp0 hp1.le a).toReal * (ex3PremPmf p hp0 hp1.le b).toReal := by
    have hset : ({ω | (ex3ClaimSeq 0 ω : ℤ) - (ex3PremSeq 0 ω : ℤ) = j} :
        Set ((ℕ → ℕ) × (ℕ → ℕ))) =ᵐ[ex3Measure p hp0 hp1]
        {ω | ex3ClaimSeq 0 ω = a ∧ ex3PremSeq 0 ω = b} :=
      eventuallyEqSet_iff.2 ((hc_ae.and hp_ae).mono fun _ ⟨hx, hy⟩ ↦ h _ hx _ hy)
    rw [stepPmf_def, measureReal_congr hset, measureReal_def,
      show {ω | ex3ClaimSeq 0 ω = a ∧ ex3PremSeq 0 ω = b} =
        ex3ClaimSeq 0 ⁻¹' {a} ∩ ex3PremSeq 0 ⁻¹' {b} from rfl,
      hXY0.measure_inter_preimage_eq_mul {a} {b} (measurableSet_singleton a)
        (measurableSet_singleton b), ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    exact congrArg₂ (· * ·) (ex3Prod_prob hp0 hp1.le measurePreserving_fst a)
      (ex3Prod_prob hp0 hp1.le measurePreserving_snd b)
  obtain ⟨h0, h1⟩ := ex3ProbX0_bounds hp0 hp1.le
  have hf3 := hf_pair 0 3 (j := -3) (by rintro _ (rfl | rfl) _ (rfl | rfl) <;> decide)
  have hf2 := hf_pair 1 3 (j := -2) (by rintro _ (rfl | rfl) _ (rfl | rfl) <;> decide)
  have hf1 := hf_pair 0 1 (j := -1) (by rintro _ (rfl | rfl) _ (rfl | rfl) <;> decide)
  norm_num [ex3ClaimPmf_apply, ex3PremPmf_apply, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (sub_nonneg.2 h1), ENNReal.toReal_ofReal hp0.le,
    ENNReal.toReal_ofReal (sub_nonneg.2 hp1.le)] at hf3 hf2 hf1
  exact ⟨hf3, hf2, hf1, hf3 ▸ mul_pos (ex3ProbX0_strict_bounds hp0 hp1).1 (sub_pos.2 hp1)⟩

private lemma ex3_stepCdf_props {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let P := ex3Measure p hp0 hp1; let r := Real.sqrt (1 - p)
    stepCdf P (ex3ClaimSeq 0) (ex3PremSeq 0) (-3) = r ^ 3 / (2 * (1 + r)) ∧
    stepCdf P (ex3ClaimSeq 0) (ex3PremSeq 0) (-2) = r ^ 2 ∧
    stepCdf P (ex3ClaimSeq 0) (ex3PremSeq 0) (-1) = r * (1 + r) / 2 := by
  obtain ⟨hf3, hf2, hf1, _⟩ := ex3_stepPmf_props hp0 hp1
  have := Real.sqrt_nonneg (1 - p); have := Real.sq_sqrt (sub_nonneg.2 hp1.le)
  have hc := stepCdf_eq_sum_stepPmf (measurable_ex3Claim 0).aemeasurable
    (measurable_ex3Prem 0).aemeasurable (ex3_model_props hp0 hp1).2.2.2.2.2.1
  have hx0 := ex3ProbX0_eq_sqrt_div hp0 hp1.le
  have hx1 := one_sub_ex3ProbX0_eq_sqrt_div hp0 hp1.le
  refine ⟨?_, ?_, ?_⟩ <;> [
    rw [hc (-3), show Finset.Icc (-((3 : ℕ) : ℤ)) (-3) = {-3} by decide, Finset.sum_singleton,
      hf3, hx0];
    rw [hc (-2), show Finset.Icc (-((3 : ℕ) : ℤ)) (-2) = {-3, -2} by decide,
      Finset.sum_pair (by decide), hf3, hf2, hx1, hx0];
    rw [hc (-1), show Finset.Icc (-((3 : ℕ) : ℤ)) (-1) = {-3, -2, -1} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), hf3, hf2, hf1, hx1, hx0]] <;>
    (generalize Real.sqrt (1 - p) = r at *; rw [show p = 1 - r ^ 2 by linarith]; field_simp
     ring)

/-- Cubic factorization of the cleared Example 3 step equation at `z = 1` and `z = ex3Root p`. -/
theorem ex3_clearedStepGenFun_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (z : ℂ) :
    clearedStepGenFun (ex3Measure p hp0 hp1) (ex3ClaimSeq 0) (ex3PremSeq 0) 3 z - z ^ 3 =
      -((Real.sqrt (1 - p) * (1 + Real.sqrt (1 - p)) / 2 : ℝ) : ℂ) *
        (z - 1) * (z - ex3Root p) ^ 2 := by
  obtain ⟨h0, h1⟩ := ex3ProbX0_bounds hp0 hp1.le
  have := Real.sqrt_nonneg (1 - p); have := Real.sq_sqrt (sub_nonneg.2 hp1.le)
  have hXle1 : ∀ᵐ ω ∂(ex3Measure p hp0 hp1), ex3ClaimSeq 0 ω ≤ 1 :=
    (ex3Prod_coord_props hp0 hp1.le (by decide) (ex3_x0_add_x1 hp0 hp1.le)
      measurePreserving_fst).1.mono fun _ h ↦ by rw [ex3ClaimSeq_apply]; omega
  rw [clearedStepGenFun_def, natPgf_eq_sum_of_ae_le hXle1 z]
  simp only [ex3Measure_def, ex3ClaimSeq_apply, ex3PremSeq_apply, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, ex3Prod_prob hp0 hp1.le measurePreserving_fst,
    ex3Prod_prob hp0 hp1.le measurePreserving_snd, ex3ClaimPmf_apply, ex3PremPmf_apply]; norm_num
  rw [ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (sub_nonneg.2 h1),
    ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (sub_nonneg.2 hp1.le),
    one_sub_ex3ProbX0_eq_sqrt_div hp0 hp1.le, ex3ProbX0_eq_sqrt_div hp0 hp1.le,
    ex3Root_eq_neg_sqrt_div hp1]
  generalize Real.sqrt (1 - p) = r at *; rw [show p = 1 - r ^ 2 by linarith]
  push_cast; field_simp [show (1 : ℂ) + (r : ℂ) ≠ 0 from by
    exact_mod_cast (by linarith : (1 : ℝ) + r ≠ 0)]; ring

/-- `ex3Root p` solves `natPgf P (X 0) α * natPgf P (Y 0) α⁻¹ = 1`. -/
theorem ex3_natPgf_root {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    natPgf (ex3Measure p hp0 hp1) (ex3ClaimSeq 0) (ex3Root p) *
      natPgf (ex3Measure p hp0 hp1) (ex3PremSeq 0) (ex3Root p)⁻¹ = 1 :=
  (mul_natPgf_inv_eq_one_iff (ex3_model_props hp0 hp1).2.2.2.2.2.1
    (ex3Root_props hp1).2.1).2 <| sub_eq_zero.1 <| by rw [ex3_clearedStepGenFun_eq hp0 hp1]; ring

/-- `ex3Root p` is a root of exact multiplicity `2` of the cleared Example 3 step equation. -/
theorem ex3_analyticOrderNatAt_root {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    analyticOrderNatAt (fun z ↦ clearedStepGenFun (ex3Measure p hp0 hp1)
      (ex3ClaimSeq 0) (ex3PremSeq 0) 3 z - z ^ 3) (ex3Root p) = 2 := by
  obtain ⟨hnorm, _, hne1⟩ := ex3Root_props hp1; have := Real.sqrt_pos.2 (sub_pos.2 hp1)
  have hA : AnalyticAt ℂ (fun z ↦ clearedStepGenFun (ex3Measure p hp0 hp1)
      (ex3ClaimSeq 0) (ex3PremSeq 0) 3 z - z ^ 3) (ex3Root p) :=
    (analyticOnNhd_clearedStepGenFun_ball (ex3Measure p hp0 hp1) (ex3ClaimSeq 0) (ex3PremSeq 0)
      3 (ex3Root p) (mem_ball_zero_iff.2 hnorm)).sub (analyticAt_id.pow 3)
  simp [analyticOrderNatAt, (hA.analyticOrderAt_eq_natCast (n := 2)).2
    ⟨fun z ↦ -((Real.sqrt (1 - p) * (1 + Real.sqrt (1 - p)) / 2 : ℝ) : ℂ) * (z - 1),
      by fun_prop, mul_ne_zero (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (by positivity)))
        (sub_ne_zero.2 hne1), Filter.Eventually.of_forall fun z ↦
        by rw [ex3_clearedStepGenFun_eq hp0 hp1 z, smul_eq_mul]; ring⟩]

private lemma ex3_confluent_mulVec_single {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let P := ex3Measure p hp0 hp1
    confluentSystemMatrix (n := 2) (fun k ↦ (stepPmf P (ex3ClaimSeq 0) (ex3PremSeq 0) k : ℂ))
        (fun k ↦ (stepCdf P (ex3ClaimSeq 0) (ex3PremSeq 0) k : ℂ))
        (fun _ : Fin 1 ↦ ex3Root p) (fun _ : Fin 1 ↦ 2) *ᵥ ![(1 : ℂ), 0, 0] =
      Pi.single (Sum.inr ())
        ((∫ ω, ((ex3PremSeq 0 ω : ℝ) - (ex3ClaimSeq 0 ω : ℝ)) ∂P : ℝ) : ℂ) := by
  obtain ⟨hf3, hf2, hf1, _⟩ := ex3_stepPmf_props hp0 hp1
  obtain ⟨hF3, hF2, hF1⟩ := ex3_stepCdf_props hp0 hp1; obtain ⟨hd, _⟩ := ex3_net_profit_eq hp0 hp1
  have := Real.sqrt_nonneg (1 - p); have := Real.sq_sqrt (sub_nonneg.2 hp1.le)
  ext row; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero,
    mul_one]
  (rcases row with ⟨i, d⟩ | ⟨⟩ <;> [
    (rw [Pi.single_eq_of_ne (by simp), confluentSystemMatrix_inl]; fin_cases i; fin_cases d <;>
       simp only [Fin.val_zero, Nat.sub_zero, Finset.sum_range_succ, Finset.range_zero,
         Finset.sum_empty, zero_add, Nat.descFactorial_zero, Nat.descFactorial_succ, Nat.cast_one,
         Nat.cast_zero, one_mul, zero_mul, pow_zero, Nat.cast_ofNat] <;> norm_num <;>
       [rw [hF3, hF2, hF1, ex3Root_eq_neg_sqrt_div hp1];
         rw [hF2, hF1, ex3Root_eq_neg_sqrt_div hp1]]);
    (rw [Pi.single_eq_same, confluentSystemMatrix_inr]; simp only [Fin.val_zero, zero_add,
       Nat.sub_zero]
     rw [show Finset.Icc 1 (2 + 1) = {1, 2, 3} by decide, Finset.sum_insert (by decide),
       Finset.sum_pair (by decide)]
     simp only [Nat.cast_one, Nat.cast_ofNat]
     rw [hf1, hf2, hf3, hd, one_sub_ex3ProbX0_eq_sqrt_div hp0 hp1.le,
       ex3ProbX0_eq_sqrt_div hp0 hp1.le])]) <;>
    (generalize Real.sqrt (1 - p) = r at *; try rw [show p = 1 - r ^ 2 by linarith]
     push_cast; field_simp [show (1 : ℂ) + (r : ℂ) ≠ 0 from by
       exact_mod_cast (by linarith : (1 : ℝ) + r ≠ 0)]; ring)

/-- Unique solution `![(1 : ℂ), 0, 0]` of the Example 3 confluent linear system. -/
theorem ex3_confluentSystemMatrix_mulVec_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x : Fin 3 → ℂ) :
    let P := ex3Measure p hp0 hp1
    let fC : ℤ → ℂ := fun k ↦ (stepPmf P (ex3ClaimSeq 0) (ex3PremSeq 0) k : ℂ)
    let FC : ℤ → ℂ := fun k ↦ (stepCdf P (ex3ClaimSeq 0) (ex3PremSeq 0) k : ℂ)
    let dC : ℂ := ((∫ ω, ((ex3PremSeq 0 ω : ℝ) - (ex3ClaimSeq 0 ω : ℝ)) ∂P : ℝ) : ℂ)
    confluentSystemMatrix (n := 2) fC FC (fun _ : Fin 1 ↦ ex3Root p) (fun _ : Fin 1 ↦ 2) *ᵥ x =
        Pi.single (Sum.inr ()) dC ↔ x = ![(1 : ℂ), 0, 0] := by
  intro P fC FC dC
  have hiff := confluentSystemMatrix_mulVec_eq_single_iff (n := 2) (f := fC) (F := FC)
    (fun _ : Fin 1 ↦ ex3Root p) (fun _ : Fin 1 ↦ 2) (by simp) (fun _ ↦ by decide)
    (fun _ _ h ↦ absurd (Subsingleton.elim _ _) h) (fun _ ↦ (ex3Root_props hp1).2.2)
    (stepCdf_complex_rel (measurable_ex3Claim 0).aemeasurable (measurable_ex3Prem 0).aemeasurable
      (ex3_model_props hp0 hp1).2.2.2.2.2.1)
    (by dsimp only [fC]; norm_num; exact (ex3_stepPmf_props hp0 hp1).2.2.2.ne')
  rw [hiff x dC, ← (hiff ![(1 : ℂ), 0, 0] dC).1 (ex3_confluent_mulVec_single hp0 hp1)]

private lemma ex3_confluent_core {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let P := ex3Measure p hp0 hp1
    (∀ c : Fin 3, (walkMaxPmf P ex3ClaimSeq ex3PremSeq c : ℂ) = ![(1 : ℂ), 0, 0] c) ∧
      (intSurvProb P ex3ClaimSeq ex3PremSeq 0 : ℂ) = ∑ c : Fin 3, ![(1 : ℂ), 0, 0] c *
        (stepCdf P (ex3ClaimSeq 0) (ex3PremSeq 0) (-1 - (c : ℤ)) : ℂ) := by
  obtain ⟨hnorm, h0, h1⟩ := ex3Root_props hp1
  obtain ⟨hX, hY, hXY, hidX, hidY, hm3, hintX⟩ := ex3_model_props hp0 hp1
  let hana : ∀ _ : Fin 1, _ := fun _ ↦ (analyticOnNhd_clearedStepGenFun_ball
    (ex3Measure p hp0 hp1) (ex3ClaimSeq 0) (ex3PremSeq 0) 3 (ex3Root p)
    (mem_ball_zero_iff.2 hnorm)).sub (analyticAt_id.pow 3)
  let hβ := fun _ : Fin 1 ↦ And.intro hnorm.le (And.intro h0 h1)
  let hpw : Pairwise fun i j : Fin 1 ↦ (fun _ : Fin 1 ↦ ex3Root p) i ≠ ex3Root p :=
    fun _ _ h ↦ absurd (Subsingleton.elim _ _) h
  let hnet := (ex3_net_profit_eq hp0 hp1).2; let hf := (ex3_stepPmf_props hp0 hp1).2.2.2.ne'
  let hrt : ∀ _ : Fin 1, _ := fun _ ↦ ex3_natPgf_root hp0 hp1
  let hml : ∀ _ : Fin 1, _ := fun _ ↦ (ex3_analyticOrderNatAt_root hp0 hp1).ge
  have hwalk := thm_confluent_walkMaxPmf (n := 2) (g := 1) hX hY hXY hidX hidY hm3 hintX
    hnet (by simp) (fun _ ↦ by decide) hpw hβ hrt hana hml hf
  have hsurv := (thm_confluent_intSurvProb (n := 2) (g := 1) hX hY hXY hidX hidY hm3 hintX
    hnet (by simp) (fun _ ↦ by decide) hpw hβ hrt hana hml hf).1
  have hpi := (ex3_confluentSystemMatrix_mulVec_iff hp0 hp1 _).1
    (confluentSystemMatrix_mulVec_walkMaxPmf (n := 2) hX hY hXY hidX hidY hm3 hintX hnet hβ hrt
      hana hml)
  refine ⟨congrFun hpi, ?_⟩
  rw [hsurv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [← mul_assoc, ← hwalk c, congrFun hpi c]

/-- Exact initial walk-maximum mass `π₀ = 1` in Example 3. -/
theorem ex3_walkMaxPmf_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    walkMaxPmf (ex3Measure p hp0 hp1) ex3ClaimSeq ex3PremSeq 0 = 1 :=
  Complex.ofReal_inj.1 (by simpa using (ex3_confluent_core hp0 hp1).1 0)
/-- Exact initial walk-maximum mass `π₁ = 0` in Example 3. -/
theorem ex3_walkMaxPmf_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    walkMaxPmf (ex3Measure p hp0 hp1) ex3ClaimSeq ex3PremSeq 1 = 0 :=
  Complex.ofReal_inj.1 (by simpa using (ex3_confluent_core hp0 hp1).1 1)
/-- Exact initial walk-maximum mass `π₂ = 0` in Example 3. -/
theorem ex3_walkMaxPmf_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    walkMaxPmf (ex3Measure p hp0 hp1) ex3ClaimSeq ex3PremSeq 2 = 0 :=
  Complex.ofReal_inj.1 (by simpa using (ex3_confluent_core hp0 hp1).1 2)
/-- Exact ultimate survival probability `φ(u) = 1` for all `1 ≤ u` in Example 3. -/
theorem ex3_intSurvProb_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {u : ℕ} (hu : 1 ≤ u) :
    intSurvProb (ex3Measure p hp0 hp1) ex3ClaimSeq ex3PremSeq u = 1 :=
  le_antisymm (intSurvProb_le_one _ _ _ u)
    (((walkMaxPmf_zero_eq _ _ _).symm.trans (ex3_walkMaxPmf_zero hp0 hp1)) ▸
      intSurvProb_mono (ex3Measure p hp0 hp1) ex3ClaimSeq ex3PremSeq hu)
/-- Survival probability generating function `Ξ(s) = 1 / (1 - s)` on `‖s‖ < 1` in Example 3. -/
theorem ex3_survGenFun {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {s : ℂ} (hs : ‖s‖ < 1) :
    survGenFun (ex3Measure p hp0 hp1) ex3ClaimSeq ex3PremSeq s = 1 / (1 - s) := by
  rw [survGenFun_def]
  simp_rw [ex3_intSurvProb_pos hp0 hp1 (Nat.succ_pos _), Complex.ofReal_one, one_mul,
    tsum_geometric_of_norm_lt_one hs, one_div]
/-- Exact zero-reserve survival probability `φ(0) = (1 - p + √(1 - p)) / 2` in Example 3. -/
theorem ex3_intSurvProb_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    intSurvProb (ex3Measure p hp0 hp1) ex3ClaimSeq ex3PremSeq 0 =
      (1 - p + Real.sqrt (1 - p)) / 2 := by
  have hsurv := (ex3_confluent_core hp0 hp1).2; obtain ⟨_, _, hF1⟩ := ex3_stepCdf_props hp0 hp1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    one_mul, zero_mul, add_zero, Fin.val_zero, CharP.cast_eq_zero, sub_zero] at hsurv
  have := Real.sq_sqrt (sub_nonneg.2 hp1.le)
  rw [Complex.ofReal_inj.1 (hsurv.trans (congrArg ((↑) : ℝ → ℂ) hF1))]; linarith

/-- Boundary behavior at `p = 1`: `ex3ProbX0 1 = 0`, `X_n = Y_n = 1` a.s., `E[Y_0 - X_0] = 0`,
and `φ(u) = if u = 0 then 0 else 1`. -/
theorem ex3Boundary_props :
    ex3ProbX0 1 = 0 ∧
      (∀ n : ℕ, ∀ᵐ ω ∂ex3BoundaryMeasure, ex3ClaimSeq n ω = 1 ∧ ex3PremSeq n ω = 1) ∧
      ∫ ω, ((ex3PremSeq 0 ω : ℝ) - (ex3ClaimSeq 0 ω : ℝ)) ∂ex3BoundaryMeasure = 0 ∧
      (∀ u : ℕ, intSurvProb ex3BoundaryMeasure ex3ClaimSeq ex3PremSeq u =
        if u = 0 then 0 else 1) := by
  have hx0 : ex3ProbX0 1 = 0 := by simp [ex3ProbX0_def]
  have hae_one {proj : (ℕ → ℕ) × (ℕ → ℕ) → ℕ → ℕ} {μ : PMF ℕ} (hmp : MeasurePreserving proj
      ex3BoundaryMeasure (Measure.infinitePi fun _ : ℕ ↦ μ.toMeasure)) (h1 : μ 1 = 1) (n : ℕ) :
      ∀ᵐ ω ∂ex3BoundaryMeasure, proj ω n = 1 := by
    have hm : Measurable (fun ω ↦ proj ω n) := (measurable_pi_apply n).comp hmp.measurable
    rw [ae_iff, show {ω | ¬ proj ω n = 1} = ((fun ω ↦ proj ω n) ⁻¹' {1})ᶜ from rfl,
      measure_compl ((measurableSet_singleton 1).preimage hm) (measure_ne_top _ _),
      ← Measure.map_apply hm (measurableSet_singleton 1),
      show (fun ω ↦ proj ω n) = (fun x : ℕ → ℕ ↦ x n) ∘ proj from rfl,
      ← Measure.map_map (measurable_pi_apply n) hmp.measurable, hmp.map_eq,
      Measure.infinitePi_map_eval, PMF.toMeasure_apply_singleton _ 1 (measurableSet_singleton 1),
      h1, measure_univ, tsub_self]
  have hae_xy (n : ℕ) : ∀ᵐ ω ∂ex3BoundaryMeasure, ex3ClaimSeq n ω = 1 ∧ ex3PremSeq n ω = 1 :=
    (hae_one measurePreserving_fst (by simp [hx0]) n).and
      (hae_one measurePreserving_snd (by simp) n)
  have hae0 : ∀ᵐ ω ∂ex3BoundaryMeasure, (ex3PremSeq 0 ω : ℝ) - (ex3ClaimSeq 0 ω : ℝ) = 0 :=
    (hae_xy 0).mono fun _ ⟨hx, hy⟩ ↦ by rw [hx, hy, sub_self]
  refine ⟨hx0, hae_xy, by rw [integral_congr_ae hae0, integral_zero], fun u ↦ ?_⟩
  cases u with
  | zero =>
    rw [intSurvProb_def, measureReal_def, measure_mono_null
      (t := {ω | ¬ (ex3ClaimSeq 0 ω = 1 ∧ ex3PremSeq 0 ω = 1)}) (fun _ hω h0' ↦ by
        have h := hω 0; simp only [zero_add, Finset.range_one, Finset.sum_singleton] at h
        rw [h0'.1, h0'.2, sub_self] at h; exact lt_irrefl 0 h) (ae_iff.1 (hae_xy 0)),
      ENNReal.toReal_zero]; simp
  | succ k =>
    rw [intSurvProb_def, ← probReal_univ (μ := ex3BoundaryMeasure),
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
    refine measureReal_congr (eventuallyEqSet_iff.2 ((ae_all_iff.2 hae_xy).mono fun _ hω ↦ ?_))
    simp only [Set.mem_univ, iff_true, Set.mem_ofPred_eq]
    exact fun n ↦ by
      rw [Finset.sum_eq_zero fun i _ ↦ by rw [(hω i).1, (hω i).2, sub_self]]
      exact Nat.cast_pos.2 (Nat.succ_pos k)

/-! ### 2. End-to-End Wiring of Example 4 Truncations (`m = 10, 15` and `m ≥ 10`) -/

/-- Nonvanishing `stepPmf ... (-m) ≠ 0` for every Poisson truncation threshold `m : ℕ`. -/
theorem poissonTrunc_f_neg_m_pos (m : ℕ) :
    stepPmf poissonModelMeasure (poissonClaimSeq 0) (poissonPremTruncSeq m 0) (-(m : ℤ)) ≠ 0 := by
  have hXY0 : IndepFun (poissonClaimSeq 0) (poissonPremTruncSeq m 0) poissonModelMeasure :=
    (indepFun_poissonClaimSeq_poissonPremTruncSeq m).comp
      (measurable_pi_apply 0) (measurable_pi_apply 0)
  have hset : {ω : (ℕ → ℕ) × (ℕ → ℕ) | (poissonClaimSeq 0 ω : ℤ) -
      (poissonPremTruncSeq m 0 ω : ℤ) = -(m : ℤ)} =
      poissonClaimSeq 0 ⁻¹' {0} ∩ poissonPremTruncSeq m 0 ⁻¹' {m} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, poissonClaimSeq_apply, poissonPremTruncSeq_apply]; omega
  rw [stepPmf_def, hset, measureReal_def, hXY0.measure_inter_preimage_eq_mul {0} {m}
      (measurableSet_singleton 0) (measurableSet_singleton m),
    ENNReal.toReal_mul, ← measureReal_def]
  exact (mul_pos (by rw [show poissonClaimSeq 0 ⁻¹' {0} = {ω | poissonClaimSeq 0 ω = 0} from rfl,
    poissonClaimSeq_prob_eq]; positivity) (poissonPremTruncSeq_prob_pos m 0)).ne'

/-- Extraction of distinct roots `β : Fin g → ℂ` in `Metric.ball 0 1 \ {0}` with total
multiplicity `m - 1` for every `m ≥ 10`. -/
theorem poissonTrunc_exists_roots_of_ge_ten {m : ℕ} (hm : 10 ≤ m) :
    let P := poissonModelMeasure; let X := poissonClaimSeq; let Y := poissonPremTruncSeq m
    let F : ℂ → ℂ := fun z ↦ clearedStepGenFun P (X 0) (Y 0) m z - z ^ m
    ∃ (g : ℕ) (β : Fin g → ℂ) (mult : Fin g → ℕ), (∑ r : Fin g, mult r) = m - 1 ∧
      (∀ r : Fin g, 1 ≤ mult r) ∧ (Pairwise fun i j ↦ β i ≠ β j) ∧
      (∀ r : Fin g, ‖β r‖ < 1 ∧ β r ≠ 0 ∧ β r ≠ 1) ∧
      (∀ r : Fin g, natPgf P (X 0) (β r) * natPgf P (Y 0) (β r)⁻¹ = 1) ∧
      (∀ r : Fin g, stepGenFun P (X 0) (Y 0) (β r) = 1) ∧
      (∀ r : Fin g, mult r = analyticOrderNatAt F (β r)) ∧
      (∀ s : ℂ, ‖s‖ ≤ 1 → s ≠ 0 → s ≠ 1 → F s = 0 → ∃ r : Fin g, β r = s) := by
  intro P X Y F
  obtain ⟨_, hana_cb, _, hbdy, hcnt_punc, _, hiff⟩ := poissonTrunc_roots_of_ge_ten hm
  change (∑ᶠ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, analyticOrderNatAt F s) = m - 1 at hcnt_punc
  have hF0_ne : F 0 ≠ 0 := by
    simp only [F, clearedStepGenFun_zero, zero_pow (by omega : m ≠ 0), sub_zero,
      ← Complex.ofReal_mul]
    exact Complex.ofReal_ne_zero.2 (mul_pos (by rw [poissonClaimSeq_prob_eq]; positivity)
      (poissonPremTruncSeq_prob_pos m 0)).ne'
  obtain ⟨S, hS_mem, hS_sum⟩ := hana_cb.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
    (mem_closedBall_self zero_le_one) hF0_ne
  change (∑ᶠ s ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt F s) =
    ∑ s ∈ S, analyticOrderNatAt F s at hS_sum
  have hord0 : analyticOrderNatAt F 0 = 0 :=
    by_contra fun hne ↦ hF0_ne (apply_eq_zero_of_analyticOrderNatAt_ne_zero hne)
  let e := S.equivFin; let β : Fin S.card → ℂ := fun r ↦ (e.symm r : ℂ)
  let mult : Fin S.card → ℕ := fun r ↦ analyticOrderNatAt F (β r)
  have hmem (r : Fin S.card) : β r ∈ Metric.ball (0 : ℂ) 1 ∧ F (β r) = 0 :=
    (hS_mem (β r)).1 (e.symm r).2
  have hpos : ∀ r : Fin S.card, 1 ≤ mult r := fun r ↦ Nat.pos_of_ne_zero <| by
    have htop : analyticOrderAt F (β r) ≠ ⊤ := hana_cb.analyticOrderAt_ne_top_of_isPreconnected
      (convex_closedBall (0 : ℂ) 1).isPreconnected (mem_closedBall_self zero_le_one)
      (ball_subset_closedBall (hmem r).1) (by simp
        [(hana_cb 0 (mem_closedBall_self zero_le_one)).analyticOrderAt_eq_zero.2 hF0_ne])
    have hnz : analyticOrderAt F (β r) ≠ 0 := fun h0 ↦
      (hana_cb (β r) (ball_subset_closedBall (hmem r).1)).analyticOrderAt_eq_zero.1 h0 (hmem r).2
    simp [mult, analyticOrderNatAt, ENat.toNat_eq_zero, htop, hnz]
  have hβ : ∀ r : Fin S.card, ‖β r‖ < 1 ∧ β r ≠ 0 ∧ β r ≠ 1 := fun r ↦
    have hlt := mem_ball_zero_iff.1 (hmem r).1
    ⟨hlt, fun h0 ↦ hF0_ne (h0 ▸ (hmem r).2), fun h1 ↦ hlt.ne (by simp [h1])⟩
  refine ⟨S.card, β, mult, ?_, hpos, (Subtype.val_injective.comp e.symm.injective).pairwise_ne,
    hβ, fun r ↦ (mul_natPgf_inv_eq_one_iff (ae_poissonPremTruncSeq_le m 0) (hβ r).2.1).2
      (sub_eq_zero.1 (hmem r).2), fun r ↦ (hiff (β r) (hβ r).2.1).2 (hmem r).2, fun _ ↦ rfl,
    fun s hs _ hs1 hFs ↦ hs.lt_or_eq.elim
      (fun hlt ↦ ⟨e ⟨s, (hS_mem s).2 ⟨mem_ball_zero_iff.2 hlt, hFs⟩⟩, by simp [β]⟩)
      (fun heq ↦ absurd hFs (hbdy s (mem_sphere_zero_iff_norm.2 heq) hs1))⟩
  rw [Fintype.sum_equiv e.symm _ (fun s : S ↦ analyticOrderNatAt F (s : ℂ)) (fun _ ↦ rfl),
    Finset.sum_coe_sort S (analyticOrderNatAt F), ← hS_sum, ← hcnt_punc]
  exact finsum_congr fun s ↦ by by_cases hs : s = 0 <;> simp [hs, hord0]

/-- Unconditional end-to-end exact survival wiring for truncated Poisson premiums at `m ≥ 10`. -/
theorem poissonTrunc_exact_survival {m : ℕ} (hm : 10 ≤ m) :
    let P := poissonModelMeasure; let X := poissonClaimSeq; let Y := poissonPremTruncSeq m
    let fC : ℤ → ℂ := fun k ↦ (stepPmf P (X 0) (Y 0) k : ℂ)
    let FC : ℤ → ℂ := fun k ↦ (stepCdf P (X 0) (Y 0) k : ℂ)
    let dC : ℂ := ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ)
    let F : ℂ → ℂ := fun z ↦ clearedStepGenFun P (X 0) (Y 0) m z - z ^ m
    ∃ (g : ℕ) (β : Fin g → ℂ) (mult : Fin g → ℕ), (∑ r : Fin g, mult r) = m - 1 ∧
      (∀ r : Fin g, 1 ≤ mult r) ∧ (Pairwise fun i j ↦ β i ≠ β j) ∧
      (∀ r : Fin g, ‖β r‖ < 1 ∧ β r ≠ 0 ∧ β r ≠ 1) ∧
      (∀ r : Fin g, natPgf P (X 0) (β r) * natPgf P (Y 0) (β r)⁻¹ = 1) ∧
      (∀ r : Fin g, stepGenFun P (X 0) (Y 0) (β r) = 1) ∧
      (∀ r : Fin g, mult r = analyticOrderNatAt F (β r)) ∧
      (∀ c : Fin ((m - 1) + 1), (walkMaxPmf P X Y c : ℂ) = dC * confluentPiRec fC FC β mult c) ∧
      (intSurvProb P X Y 0 : ℂ) =
        dC * ∑ c : Fin ((m - 1) + 1), confluentPiRec fC FC β mult c * FC (-1 - (c : ℤ)) ∧
      (∀ k ≤ m - 1, (intSurvProb P X Y (k + 1) : ℂ) = dC * ∑ c ∈ Finset.univ.filter
        (fun c : Fin ((m - 1) + 1) ↦ (c : ℕ) ≤ k), confluentPiRec fC FC β mult c) ∧
      (∀ u : ℕ, m ≤ u → intSurvProb P X Y u = (1 / stepPmf P (X 0) (Y 0) (-(m : ℤ))) *
        (intSurvProb P X Y (u - m) - ∑ i ∈ Finset.Icc 1 (u - 1),
          intSurvProb P X Y i * stepPmf P (X 0) (Y 0) ((u : ℤ) - (m : ℤ) - (i : ℤ)))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  intro P X Y fC FC dC F
  obtain ⟨g, β, mult, hsum, hpos, hpair, hβ, hnat, hstep, hmult, _⟩ :=
    poissonTrunc_exists_roots_of_ge_ten hm
  have hana : ∀ r : Fin g, AnalyticAt ℂ F (β r) := fun r ↦
    (analyticOnNhd_clearedStepGenFun_ball P (X 0) (Y 0) (n + 1) (β r)
      (mem_ball_zero_iff.2 (hβ r).1)).sub (analyticAt_id.pow (n + 1))
  let hX := iIndepFun_poissonClaimSeq; let hY := iIndepFun_poissonPremTruncSeq (n + 1)
  let hXY := indepFun_poissonClaimSeq_poissonPremTruncSeq (n + 1)
  let hidX := identDistrib_poissonClaimSeq; let hidY := identDistrib_poissonPremTruncSeq (n + 1)
  let hae := ae_poissonPremTruncSeq_le (n + 1) 0; let hf := poissonTrunc_f_neg_m_pos (n + 1)
  let hintX := integrable_natCast_of_hasLaw_poissonMeasure (hasLaw_poissonClaimSeq 0)
  let hnet := (poissonTrunc_net_profit_of_ge_ten hm).2
  have hβ' : ∀ r, ‖β r‖ ≤ 1 ∧ β r ≠ 0 ∧ β r ≠ 1 := fun r ↦ ⟨(hβ r).1.le, (hβ r).2.1, (hβ r).2.2⟩
  obtain ⟨hsurv0, hsurv_succ⟩ := thm_confluent_intSurvProb (n := n) hX hY hXY hidX hidY hae
    hintX hnet hsum hpos hpair hβ' hnat hana (fun r ↦ (hmult r).le) hf
  exact ⟨g, β, mult, hsum, hpos, hpair, hβ, hnat, hstep, hmult, thm_confluent_walkMaxPmf
    (n := n) hX hY hXY hidX hidY hae hintX hnet hsum hpos hpair hβ' hnat hana
    (fun r ↦ (hmult r).le) hf, hsurv0, hsurv_succ, fun _ hu ↦ by
      simpa using intSurvProb_recurrence_eq P hX hY hXY hidX hidY hae hu (by omega) hf⟩

/-- End-to-end exact survival wiring for `m = 10` (`9` roots counted with multiplicity). -/
theorem poissonTrunc10_exact_survival :
    let P := poissonModelMeasure; let X := poissonClaimSeq; let Y := poissonPremTruncSeq 10
    let fC : ℤ → ℂ := fun k ↦ (stepPmf P (X 0) (Y 0) k : ℂ)
    let FC : ℤ → ℂ := fun k ↦ (stepCdf P (X 0) (Y 0) k : ℂ)
    let dC : ℂ := ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ)
    let F : ℂ → ℂ := fun z ↦ clearedStepGenFun P (X 0) (Y 0) 10 z - z ^ 10
    ∃ (g : ℕ) (β : Fin g → ℂ) (mult : Fin g → ℕ), (∑ r : Fin g, mult r) = 9 ∧
      (∀ r : Fin g, 1 ≤ mult r) ∧ (Pairwise fun i j ↦ β i ≠ β j) ∧
      (∀ r : Fin g, ‖β r‖ < 1 ∧ β r ≠ 0 ∧ β r ≠ 1) ∧ (∀ r : Fin g, Complex.exp (β r - 1) *
        ((∑ k ∈ Finset.range 10, (P.real {ω | poissonPremSeq 0 ω = k} : ℂ) / (β r) ^ k) +
        (P.real {ω | 10 ≤ poissonPremSeq 0 ω} : ℂ) / (β r) ^ 10) = 1) ∧
      (∀ r : Fin g, mult r = analyticOrderNatAt F (β r)) ∧ (∀ c : Fin 10,
        (walkMaxPmf P X Y c : ℂ) = dC * confluentPiRec fC FC β mult c) ∧
      (intSurvProb P X Y 0 : ℂ) = dC * ∑ c : Fin 10, confluentPiRec fC FC β mult c *
        FC (-1 - (c : ℤ)) ∧ (∀ k ≤ 9, (intSurvProb P X Y (k + 1) : ℂ) = dC * ∑ c ∈
        Finset.univ.filter (fun c : Fin 10 ↦ (c : ℕ) ≤ k), confluentPiRec fC FC β mult c) ∧
      (∀ u : ℕ, 10 ≤ u → intSurvProb P X Y u = (1 / stepPmf P (X 0) (Y 0) (-10)) *
        (intSurvProb P X Y (u - 10) - ∑ i ∈ Finset.Icc 1 (u - 1), intSurvProb P X Y i *
          stepPmf P (X 0) (Y 0) ((u : ℤ) - 10 - (i : ℤ)))) := by
  obtain ⟨g, β, mult, hsum, hpos, hpair, hβ, _, hstep, hmult, hwalk, hsurv0, hsurv_succ, hrec⟩ :=
    poissonTrunc_exact_survival (m := 10) le_rfl
  exact ⟨g, β, mult, hsum, hpos, hpair, hβ, fun r ↦ (stepGenFun_poissonTrunc_eq 10
    (hβ r).2.1).symm ▸ hstep r, hmult, hwalk, hsurv0, hsurv_succ, by simpa using hrec⟩

/-- End-to-end exact survival wiring for `m = 15` (`14` roots counted with multiplicity). -/
theorem poissonTrunc15_exact_survival :
    let P := poissonModelMeasure; let X := poissonClaimSeq; let Y := poissonPremTruncSeq 15
    let fC : ℤ → ℂ := fun k ↦ (stepPmf P (X 0) (Y 0) k : ℂ)
    let FC : ℤ → ℂ := fun k ↦ (stepCdf P (X 0) (Y 0) k : ℂ)
    let dC : ℂ := ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ)
    let F : ℂ → ℂ := fun z ↦ clearedStepGenFun P (X 0) (Y 0) 15 z - z ^ 15
    ∃ (g : ℕ) (β : Fin g → ℂ) (mult : Fin g → ℕ), (∑ r : Fin g, mult r) = 14 ∧
      (∀ r : Fin g, 1 ≤ mult r) ∧ (Pairwise fun i j ↦ β i ≠ β j) ∧
      (∀ r : Fin g, ‖β r‖ < 1 ∧ β r ≠ 0 ∧ β r ≠ 1) ∧ (∀ r : Fin g, Complex.exp (β r - 1) *
        ((∑ k ∈ Finset.range 15, (P.real {ω | poissonPremSeq 0 ω = k} : ℂ) / (β r) ^ k) +
        (P.real {ω | 15 ≤ poissonPremSeq 0 ω} : ℂ) / (β r) ^ 15) = 1) ∧
      (∀ r : Fin g, mult r = analyticOrderNatAt F (β r)) ∧ (∀ c : Fin 15,
        (walkMaxPmf P X Y c : ℂ) = dC * confluentPiRec fC FC β mult c) ∧
      (intSurvProb P X Y 0 : ℂ) = dC * ∑ c : Fin 15, confluentPiRec fC FC β mult c *
        FC (-1 - (c : ℤ)) ∧ (∀ k ≤ 14, (intSurvProb P X Y (k + 1) : ℂ) = dC * ∑ c ∈
        Finset.univ.filter (fun c : Fin 15 ↦ (c : ℕ) ≤ k), confluentPiRec fC FC β mult c) ∧
      (∀ u : ℕ, 15 ≤ u → intSurvProb P X Y u = (1 / stepPmf P (X 0) (Y 0) (-15)) *
        (intSurvProb P X Y (u - 15) - ∑ i ∈ Finset.Icc 1 (u - 1), intSurvProb P X Y i *
          stepPmf P (X 0) (Y 0) ((u : ℤ) - 15 - (i : ℤ)))) := by
  obtain ⟨g, β, mult, hsum, hpos, hpair, hβ, _, hstep, hmult, hwalk, hsurv0, hsurv_succ, hrec⟩ :=
    poissonTrunc_exact_survival (m := 15) (by omega)
  exact ⟨g, β, mult, hsum, hpos, hpair, hβ, fun r ↦ (stepGenFun_poissonTrunc_eq 15
    (hβ r).2.1).symm ▸ hstep r, hmult, hwalk, hsurv0, hsurv_succ, by simpa using hrec⟩

end Papers.arxiv_2306_16897
