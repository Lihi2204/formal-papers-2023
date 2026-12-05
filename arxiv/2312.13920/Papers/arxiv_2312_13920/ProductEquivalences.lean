module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sophie Grivaux, Étienne Matheron, Quentin Menet,
"Orthogonality of invariant measures for weighted shifts", arXiv:2312.13920 (v1),
https://arxiv.org/abs/2312.13920. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_13920.AbsContProduct
public import Papers.arxiv_2312_13920.DiscreteAndShepp
public import Papers.arxiv_2312_13920.GaussianProduct

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Papers.arxiv_2312_13920.Existence

/-!
# Product-Measure Orthogonality Equivalences and Section 7 Deduction (`Shepp`, `bien`, `bien2`)

Formalizes the $\ell_p(\mathbb{N}, \mathbb{K})$ formulation of Theorem `Shepp` (parts (1) and
(2)), square-integrability of $t \mapsto \log \|t\|$ with respect to centered isotropic Gaussian
measures, Section 5.4 Corollary `bien`, Section 6.4 Corollary `bien2` (together with unconditional
measure equivalences, genuine $\ell_p$ unweighted-shift counterexamples without
$\ell_p$-summability, and sharp `List.TFAE` equivalences), and the Section 7 deduction from
Question `q2` to Question `q3` in Grivaux, Matheron, and Menet (*arXiv:2312.13920v1*) under
standard Lean axioms.

## Main declarations

- `summable_log_norm_mul_weightProd_div_sq_of_map_lp`,
  `summable_one_sub_norm_mul_weightProd_div_sq_of_map_lp`,
  `exists_summable_one_sub_norm_mul_weightProd_div_sq_of_log_sq_integrable_lp`: Theorem `Shepp`
  (1) and (2) restricted to invariant product measures on $\ell_p(\mathbb{N}, \mathbb{K})$.
- `IsACProductMeasureOnLp`, `isACProductMeasureOnLp_iff_zero`,
  `IsLogSqProductMeasureOnLp`, `isLogSqProductMeasureOnLp_iff_zero`,
  `integrable_log_norm_sq_centeredIsoGaussian`,
  `IsGaussianProductMeasureOnLp.isACProductMeasureOnLp`,
  `IsGaussianProductMeasureOnLp.isLogSqProductMeasureOnLp`,
  `summable_inv_norm_weightProd_rpow_iff_of_summable_sq`: measure-class predicates on $\ell_p$,
  Gaussian logarithmic second moments, and $\ell_p$-summability transfer.
- `not_areOrthogonalWRT_ac_iff_exists_equiv_gaussian_real`,
  `exists_pos_summable_of_not_areOrthogonalWRT_ac_real`,
  `exists_counterexample_bien_without_summable`,
  `corollary_bien_tfae`, `corollary_bien_tfae_of_or_summable`,
  `corollary_bien_tfae_of_exists_nonTrivialInvariantProbMeasure`: Section 5.4 Corollary `bien`.
- `not_areOrthogonalWRT_ac_iff_exists_equiv_gaussian`,
  `not_areOrthogonalWRT_logSq_iff_exists_equiv_gaussian`,
  `not_areOrthogonalWRT_ac_iff_not_areOrthogonalWRT_logSq`,
  `exists_pos_summable_of_not_areOrthogonalWRT_ac`,
  `exists_pos_summable_of_not_areOrthogonalWRT_logSq`,
  `exists_counterexample_bien2_without_summable`,
  `corollary_bien2_tfae`, `corollary_bien2_tfae_of_or_summable`,
  `corollary_bien2_tfae_of_exists_nonTrivialInvariantProbMeasure`: Section 6.4 Corollary `bien2`.
- `not_liminf_iSup_eq_zero_or_limsup_iInf_eq_top_of_areSimilarCLM`,
  `question_q2_imp_question_q3`: Section 7 deduction from Question `q2` to Question `q3`.

## Source correspondence

Corresponds to `Orthogonal-Shifts-Grivaux-Matheron-Menet.tex`
(`arXiv:2312.13920v1`): Section 5.4 Corollary `bien` (lines 897–907), Section 6.4 Theorem `Shepp`
and Corollary `bien2` (lines 1424–1472), and Section 7 (lines 1551–1565).

## Formalization notes

In `arXiv:2312.13920v1`, Corollaries `bien` (lines 899–905) and `bien2` (lines 1464–1470) state
the equivalence of non-orthogonality with respect to absolutely continuous (and $\log|\cdot| \in
L_2$) product measures, existence of equivalent invariant Gaussian product measures, and existence
of $\kappa > 0$ with $\sum_{n=1}^\infty (1 - \kappa \|u_1 \cdots u_n / (v_1 \cdots v_n)\|)^2 <
\infty$ without repeating the $\ell_p$-summability condition
$\sum_{n=0}^\infty \|u_1 \cdots u_n\|^{-p} < \infty$ and
$\sum_{n=0}^\infty \|v_1 \cdots v_n\|^{-p} < \infty$ of Corollary `gauss'` (equivalently,
existence of non-trivial invariant probability measures on $\ell_p$ by Proposition `existe`).
Without $\ell_p$-summability, the implication from the weight-ratio series to the measure
statements fails for the unweighted shift $u_n = v_n = 1$
(`exists_counterexample_bien_without_summable`, `exists_counterexample_bien2_without_summable`),
whereas all measure-to-measure equivalences and measure-to-series implications hold
unconditionally and the full `List.TFAE` equivalences hold under $\ell_p$-summability
(`corollary_bien_tfae`, `corollary_bien2_tfae`).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Pointwise

namespace Papers.arxiv_2312_13920

/-! ### 1. `lp` Bridges for Theorem `Shepp` (Section 6.4) -/

section SheppLp

private lemma measurable_eval_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) :
    Measurable (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ x n) :=
  (lp.lipschitzWith_one_eval (E := fun _ : ℕ ↦ 𝕜) p n).continuous.measurable

private lemma isProbabilityMeasure_map_eval_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)) [IsProbabilityMeasure m] (n : ℕ) :
    IsProbabilityMeasure (m.map (fun x ↦ x n)) :=
  ⟨(Measure.map_apply (measurable_eval_lp n) .univ).trans (by simp)⟩

private lemma not_mutuallySingular_infinitePi_shiftInvariantFactor_of_lp {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    (hns : ¬ (m_u ⟂ₘ m_v)) :
    IsProbabilityMeasure (m_u.map (fun x ↦ x 0)) ∧
      IsProbabilityMeasure (m_v.map (fun x ↦ x 0)) ∧
      MeasurePreserving (weightedShiftSeq u)
        (Measure.infinitePi (shiftInvariantFactor u (m_u.map (fun x ↦ x 0))))
        (Measure.infinitePi (shiftInvariantFactor u (m_u.map (fun x ↦ x 0)))) ∧
      MeasurePreserving (weightedShiftSeq v)
        (Measure.infinitePi (shiftInvariantFactor v (m_v.map (fun x ↦ x 0))))
        (Measure.infinitePi (shiftInvariantFactor v (m_v.map (fun x ↦ x 0)))) ∧
      ¬ (Measure.infinitePi (shiftInvariantFactor u (m_u.map (fun x ↦ x 0))) ⟂ₘ
          Measure.infinitePi (shiftInvariantFactor v (m_v.map (fun x ↦ x 0)))) := by
  have := hmu_inv.isProbabilityMeasure; have := hmv_inv.isProbabilityMeasure
  have hpu : IsProbabilityMeasure (m_u.map (fun x ↦ x 0)) :=
    isProbabilityMeasure_map_eval_lp m_u 0
  have hpv : IsProbabilityMeasure (m_v.map (fun x ↦ x 0)) :=
    isProbabilityMeasure_map_eval_lp m_v 0
  refine ⟨hpu, hpv, measurePreserving_weightedShiftSeq_shiftInvariantProduct hu.ne_zero _,
    measurePreserving_weightedShiftSeq_shiftInvariantProduct hv.ne_zero _, ?_⟩
  rw [← shiftInvariantProduct_def, ← shiftInvariantProduct_def]
  exact mt (mutuallySingular_lp_iff_shiftInvariantProduct hp_top hu hv hmu_prod hmu_inv
    hmv_prod hmv_inv rfl rfl).mpr hns

/-- Logarithmic series form of **Theorem `Shepp` (1)** for shift-invariant product measures on
$\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$). -/
theorem summable_log_norm_mul_weightProd_div_sq_of_map_lp {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    (hz_u : m_u.map (fun x ↦ x 0) {0} = 0) (hz_v : m_v.map (fun x ↦ x 0) {0} = 0)
    (hns : ¬ (m_u ⟂ₘ m_v)) {a : 𝕜} (ha : a ≠ 0)
    (hscale : ∀ A : Set 𝕜, MeasurableSet A →
      m_v.map (fun x ↦ x 0) A = m_u.map (fun x ↦ x 0) ((fun t ↦ a * t) '' A)) :
    Summable (fun n : ℕ ↦
      (Real.log ‖a⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))‖) ^ 2) := by
  obtain ⟨_, _, hmp_u, hmp_v, hns_pi⟩ :=
    not_mutuallySingular_infinitePi_shiftInvariantFactor_of_lp hp_top hu hv hmu_prod hmu_inv
      hmv_prod hmv_inv hns
  exact summable_log_norm_mul_weightProd_div_sq_of_map hu.ne_zero hv.ne_zero hmp_u hmp_v
    (by simpa using hz_u) (by simpa using hz_v) hns_pi ha (fun A hA ↦ by simpa using hscale A hA)

/-- **Theorem `Shepp` (1)** (`arXiv:2312.13920v1`, line 1428) for shift-invariant product measures
on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$). -/
theorem summable_one_sub_norm_mul_weightProd_div_sq_of_map_lp {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    (hz_u : m_u.map (fun x ↦ x 0) {0} = 0) (hz_v : m_v.map (fun x ↦ x 0) {0} = 0)
    (hns : ¬ (m_u ⟂ₘ m_v)) {a : 𝕜} (ha : a ≠ 0)
    (hscale : ∀ A : Set 𝕜, MeasurableSet A →
      m_v.map (fun x ↦ x 0) A = m_u.map (fun x ↦ x 0) ((fun t ↦ a * t) '' A)) :
    Summable (fun n : ℕ ↦
      (1 - ‖a⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))‖) ^ 2) := by
  obtain ⟨_, _, hmp_u, hmp_v, hns_pi⟩ :=
    not_mutuallySingular_infinitePi_shiftInvariantFactor_of_lp hp_top hu hv hmu_prod hmu_inv
      hmv_prod hmv_inv hns
  exact summable_one_sub_norm_mul_weightProd_div_sq_of_map hu.ne_zero hv.ne_zero hmp_u hmp_v
    (by simpa using hz_u) (by simpa using hz_v) hns_pi ha (fun A hA ↦ by simpa using hscale A hA)

/-- **Theorem `Shepp` (2)** (`arXiv:2312.13920v1`, line 1429) for shift-invariant product measures
on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$). -/
theorem exists_summable_one_sub_norm_mul_weightProd_div_sq_of_log_sq_integrable_lp
    {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    (hz_u : m_u.map (fun x ↦ x 0) {0} = 0) (hz_v : m_v.map (fun x ↦ x 0) {0} = 0)
    (hns : ¬ (m_u ⟂ₘ m_v))
    (hint_u : Integrable (fun t : 𝕜 ↦ (Real.log ‖t‖) ^ 2)
      ((m_u.map (fun x ↦ x 0)).restrict ({0} : Set 𝕜)ᶜ))
    (hint_v : Integrable (fun t : 𝕜 ↦ (Real.log ‖t‖) ^ 2)
      ((m_v.map (fun x ↦ x 0)).restrict ({0} : Set 𝕜)ᶜ)) :
    ∃ a : 𝕜, a ≠ 0 ∧ Summable (fun n : ℕ ↦
      (1 - ‖a⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))‖) ^ 2) := by
  obtain ⟨_, _, hmp_u, hmp_v, hns_pi⟩ :=
    not_mutuallySingular_infinitePi_shiftInvariantFactor_of_lp hp_top hu hv hmu_prod hmu_inv
      hmv_prod hmv_inv hns
  exact exists_summable_one_sub_norm_mul_weightProd_div_sq_of_log_sq_integrable
    hu.ne_zero hv.ne_zero hmp_u hmp_v (by simpa using hz_u) (by simpa using hz_v) hns_pi
    (by simpa using hint_u) (by simpa using hint_v)

end SheppLp

/-! ### 2. Measure-Class Predicates and Gaussian Logarithmic Second Moments -/

section MeasureClasses

/-- A Borel measure $m$ on $\ell_p(\mathbb{N}, \mathbb{K})$ is an absolutely continuous product
measure if it is a product measure on $\ell_p$ whose coordinate marginals are absolutely
continuous with respect to Lebesgue measure on $\mathbb{K}$. -/
@[expose] def IsACProductMeasureOnLp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)) : Prop :=
  IsProductMeasureOnLp m ∧ ∀ n : ℕ, m.map (fun x ↦ x n) ≪ (volume : Measure 𝕜)

lemma isACProductMeasureOnLp_def {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)) :
    IsACProductMeasureOnLp m =
      (IsProductMeasureOnLp m ∧ ∀ n : ℕ, m.map (fun x ↦ x n) ≪ (volume : Measure 𝕜)) := rfl

@[simp, grind =] lemma isACProductMeasureOnLp_iff {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)} :
    IsACProductMeasureOnLp m ↔
      IsProductMeasureOnLp m ∧ ∀ n : ℕ, m.map (fun x ↦ x n) ≪ (volume : Measure 𝕜) := Iff.rfl

/-- For a `weightedShiftCLM w hw`-invariant measure $m$ on $\ell_p(\mathbb{N}, \mathbb{K})$
($1 \le p < \infty$), `IsACProductMeasureOnLp m` holds iff $m$ is a product measure whose zeroth
coordinate marginal is absolutely continuous with respect to Lebesgue measure. -/
theorem isACProductMeasureOnLp_iff_zero {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {w : ℕ → 𝕜} (hw : IsWeightSeq w)
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hm_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) w hw)) m) :
    IsACProductMeasureOnLp m ↔
      IsProductMeasureOnLp m ∧ m.map (fun x ↦ x 0) ≪ (volume : Measure 𝕜) :=
  ⟨fun ⟨hp, hall⟩ ↦ ⟨hp, hall 0⟩,
    fun ⟨hp, h0⟩ ↦ ⟨hp, (forall_map_apply_absolutelyContinuous_volume_iff hp_top hw hp hm_inv).mpr
      h0⟩⟩

/-- A Borel measure $m$ on $\ell_p(\mathbb{N}, \mathbb{K})$ is a log-square-integrable product
measure if it is a product measure on $\ell_p$ whose coordinate marginals do not charge $\{0\}$
and have $t \mapsto \log \|t\|$ square-integrable on $\mathbb{K} \setminus \{0\}$. -/
@[expose] def IsLogSqProductMeasureOnLp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)) : Prop :=
  IsProductMeasureOnLp m ∧ ∀ n : ℕ, m.map (fun x ↦ x n) {0} = 0 ∧
    Integrable (fun t : 𝕜 ↦ (Real.log ‖t‖) ^ 2) ((m.map (fun x ↦ x n)).restrict ({0} : Set 𝕜)ᶜ)

lemma isLogSqProductMeasureOnLp_def {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)) :
    IsLogSqProductMeasureOnLp m =
      (IsProductMeasureOnLp m ∧ ∀ n : ℕ, m.map (fun x ↦ x n) {0} = 0 ∧
        Integrable (fun t : 𝕜 ↦ (Real.log ‖t‖) ^ 2)
          ((m.map (fun x ↦ x n)).restrict ({0} : Set 𝕜)ᶜ)) := rfl

@[simp, grind =] lemma isLogSqProductMeasureOnLp_iff {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)} :
    IsLogSqProductMeasureOnLp m ↔
      IsProductMeasureOnLp m ∧ ∀ n : ℕ, m.map (fun x ↦ x n) {0} = 0 ∧
        Integrable (fun t : 𝕜 ↦ (Real.log ‖t‖) ^ 2)
          ((m.map (fun x ↦ x n)).restrict ({0} : Set 𝕜)ᶜ) := Iff.rfl

/-- For a `weightedShiftCLM w hw`-invariant measure $m$ on $\ell_p(\mathbb{N}, \mathbb{K})$
($1 \le p < \infty$), `IsLogSqProductMeasureOnLp m` holds iff $m$ is a product measure whose
zeroth coordinate marginal does not charge $\{0\}$ and has $\log \|t\| \in L^2$. -/
theorem isLogSqProductMeasureOnLp_iff_zero {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {w : ℕ → 𝕜} (hw : IsWeightSeq w)
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hm_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) w hw)) m) :
    IsLogSqProductMeasureOnLp m ↔
      IsProductMeasureOnLp m ∧ m.map (fun x ↦ x 0) {0} = 0 ∧
        Integrable (fun t : 𝕜 ↦ (Real.log ‖t‖) ^ 2)
          ((m.map (fun x ↦ x 0)).restrict ({0} : Set 𝕜)ᶜ) := by
  refine ⟨fun ⟨hp, hall⟩ ↦ ⟨hp, (hall 0).1, (hall 0).2⟩, fun ⟨hp, hz0, hint0⟩ ↦ ⟨hp, fun n ↦ ?_⟩⟩
  have := hm_inv.isProbabilityMeasure
  let μ₀ := m.map (fun x ↦ x 0)
  have _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map_eval_lp m 0
  have hc : weightProd w n ≠ 0 := hw.weightProd_ne_zero n
  have hmul_meas : Measurable (fun t : 𝕜 ↦ (weightProd w n)⁻¹ * t) := by fun_prop
  rw [map_apply_eq_shiftInvariantFactor hp_top hw hp hm_inv n, shiftInvariantFactor_def]
  refine ⟨?_, ?_⟩
  · rw [Measure.map_apply hmul_meas (measurableSet_singleton (0 : 𝕜))]
    have hpre : (fun t : 𝕜 ↦ (weightProd w n)⁻¹ * t) ⁻¹' {(0 : 𝕜)} = {0} := by
      ext t; simp [inv_ne_zero hc]
    rw [hpre]; exact hz0
  · rw [integrable_log_norm_sq_restrict_compl_zero_iff] at hint0 ⊢
    have hlog_meas : Measurable (fun t : 𝕜 ↦ (Real.log ‖t‖) ^ 2) :=
      ((continuous_pow 2).measurable).comp (Real.measurable_log.comp continuous_norm.measurable)
    rw [integrable_map_measure hlog_meas.aestronglyMeasurable hmul_meas.aemeasurable]
    have hae : ∀ᵐ t ∂μ₀, t ≠ 0 := by rw [ae_iff]; simpa [μ₀] using hz0
    let C : ℝ := 2 * (Real.log ‖weightProd w n‖) ^ 2
    refine ((integrable_const C).add (hint0.const_mul 2)).mono'
      (hlog_meas.comp hmul_meas).aestronglyMeasurable (hae.mono fun t ht ↦ ?_)
    dsimp only [Function.comp_apply, Pi.add_apply, C]
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_inv,
      Real.log_mul (inv_ne_zero (norm_ne_zero_iff.mpr hc)) (norm_ne_zero_iff.mpr ht),
      Real.log_inv]
    nlinarith [sq_nonneg (Real.log ‖weightProd w n‖ + Real.log ‖t‖)]

private lemma volume_closedBall_le_mul {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) :
    (volume : Measure 𝕜) (Metric.closedBall 0 r) ≤
      ENNReal.ofReal r * (volume : Measure 𝕜) (Metric.closedBall 0 1) := by
  let c : 𝕜 := (r : 𝕜)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (RCLike.ofReal_ne_zero.mpr hr0.ne')
  have hc_norm : ‖c‖ = r⁻¹ := by
    dsimp only [c]; rw [norm_inv, RCLike.norm_ofReal, abs_of_pos hr0]
  have hpre : (c • ·) ⁻¹' Metric.closedBall (0 : 𝕜) 1 = Metric.closedBall (0 : 𝕜) r := by
    ext t
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, smul_eq_mul, norm_mul,
      hc_norm]
    exact ⟨fun h ↦ by simpa [mul_inv_cancel_left₀ hr0.ne'] using
      mul_le_mul_of_nonneg_left h hr0.le,
      fun h ↦ (mul_le_mul_of_nonneg_left h (inv_pos.mpr hr0).le).trans_eq
        (inv_mul_cancel₀ hr0.ne')⟩
  have hmap : ((volume : Measure 𝕜).map (c • ·)) (Metric.closedBall 0 1) =
      (volume : Measure 𝕜) (Metric.closedBall 0 r) := by
    rw [Measure.map_apply (by fun_prop) Metric.isClosed_closedBall.measurableSet, hpre]
  rw [← hmap, map_smul_volume_rclike hc, smul_apply, smul_eq_mul, hc_norm, inv_pow, inv_inv]
  gcongr
  simpa only [pow_one] using
    pow_le_pow_of_le_one hr0.le hr1 (Module.finrank_pos (R := ℝ) (M := 𝕜))

/-- For every $\sigma > 0$, $t \mapsto (\log \|t\|)^2$ is integrable with respect to
`centeredIsoGaussian 𝕜 σ` on any `RCLike` scalar field $\mathbb{K}$. -/
theorem integrable_log_norm_sq_centeredIsoGaussian {𝕜 : Type*} [RCLike 𝕜] {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t : 𝕜 ↦ (Real.log ‖t‖) ^ 2) (centeredIsoGaussian 𝕜 σ) := by
  let f : 𝕜 → ℝ := fun t ↦ (Real.log ‖t‖) ^ 2
  have hf_meas : Measurable f :=
    ((continuous_pow 2).measurable).comp (Real.measurable_log.comp continuous_norm.measurable)
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : 𝕜) 1)]
  refine IntegrableOn.union ?_ ?_
  · refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    have hpdf_meas : Measurable (centeredIsoGaussianPDF 𝕜 σ) :=
      Measurable.ennreal_ofReal (f := fun t : 𝕜 ↦
        (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ 𝕜 : ℝ) / 2) *
          Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2))) (by fun_prop)
    rw [HasFiniteIntegral, ← lintegral_indicator Metric.isOpen_ball.measurableSet,
      centeredIsoGaussian_of_pos hσ,
      lintegral_withDensity_eq_lintegral_mul _ hpdf_meas
        (hf_meas.eNorm.indicator Metric.isOpen_ball.measurableSet)]
    let M : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ 𝕜 : ℝ) / 2)
    have hM_pos : 0 < M := by positivity
    have hpdf_le : ∀ t : 𝕜, centeredIsoGaussianPDF 𝕜 σ t ≤ ENNReal.ofReal M := fun t ↦
      ENNReal.ofReal_le_ofReal <| mul_le_of_le_one_right hM_pos.le
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity)))
    have hstep1 : (∫⁻ t : 𝕜, centeredIsoGaussianPDF 𝕜 σ t *
          (Metric.ball (0 : 𝕜) 1).indicator (fun t ↦ ‖f t‖ₑ) t ∂volume) ≤
        ENNReal.ofReal M * ∫⁻ t in Metric.ball (0 : 𝕜) 1, ‖f t‖ₑ ∂volume := by
      rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
        ← lintegral_const_mul _ (hf_meas.eNorm.indicator Metric.isOpen_ball.measurableSet)]
      exact lintegral_mono fun t ↦ mul_le_mul_of_nonneg_right (hpdf_le t) zero_le
    let c : ℕ → ℝ := fun k ↦ ((k + 1 : ℝ) * Real.log 2) ^ 2
    let g : ℕ → 𝕜 → ℝ≥0∞ := fun k ↦
      (Metric.closedBall (0 : 𝕜) ((2⁻¹ : ℝ) ^ k)).indicator (fun _ ↦ ENNReal.ofReal (c k))
    have hg_meas : ∀ k, Measurable (g k) := fun k ↦
      measurable_const.indicator Metric.isClosed_closedBall.measurableSet
    have hpw : ∀ t ∈ Metric.ball (0 : 𝕜) 1, ‖f t‖ₑ ≤ ∑' k : ℕ, g k t := fun t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right] at ht
      have hfnorm : ‖f t‖ₑ = ENNReal.ofReal ((Real.log ‖t‖) ^ 2) := by
        rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
      rw [hfnorm]
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have hnorm_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
        have hlog_neg : Real.log ‖t‖ < 0 := Real.log_neg hnorm_pos ht
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        let u : ℝ := -Real.log ‖t‖ / Real.log 2
        have hu_pos : 0 < u := div_pos (neg_pos.mpr hlog_neg) hlog2_pos
        let k : ℕ := ⌊u⌋₊
        have hk_le : (k : ℝ) ≤ u := Nat.floor_le hu_pos.le
        have hu_lt : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
        have hlog_ub : -Real.log ‖t‖ ≤ (k + 1 : ℝ) * Real.log 2 :=
          (div_le_iff₀ hlog2_pos).mp hu_lt.le
        have hsq_le : (Real.log ‖t‖) ^ 2 ≤ c k := by
          dsimp only [c]
          calc (Real.log ‖t‖) ^ 2 = (-Real.log ‖t‖) ^ 2 := by ring
            _ ≤ ((k + 1 : ℝ) * Real.log 2) ^ 2 :=
                pow_le_pow_left₀ (neg_nonneg.mpr hlog_neg.le) hlog_ub 2
        have hmem_ball : t ∈ Metric.closedBall (0 : 𝕜) ((2⁻¹ : ℝ) ^ k) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hlog_le : Real.log ‖t‖ ≤ Real.log ((2⁻¹ : ℝ) ^ k) := by
            rw [Real.log_pow, Real.log_inv]
            have := (le_div_iff₀ hlog2_pos).mp hk_le
            linarith
          exact (Real.log_le_log_iff hnorm_pos (by positivity)).mp hlog_le
        refine (ENNReal.ofReal_le_ofReal hsq_le).trans ?_
        have hg_eq : g k t = ENNReal.ofReal (c k) := Set.indicator_of_mem hmem_ball _
        rw [← hg_eq]
        exact le_tsum (fun m ↦ g m t) k
    have hstep2 : (∫⁻ t in Metric.ball (0 : 𝕜) 1, ‖f t‖ₑ ∂volume) ≤
        ∑' k : ℕ, ENNReal.ofReal (c k) *
          (volume : Measure 𝕜) (Metric.closedBall 0 ((2⁻¹ : ℝ) ^ k)) := by
      calc (∫⁻ t in Metric.ball (0 : 𝕜) 1, ‖f t‖ₑ ∂volume)
          ≤ ∫⁻ t in Metric.ball (0 : 𝕜) 1, ∑' k : ℕ, g k t ∂volume :=
            setLIntegral_mono' Metric.isOpen_ball.measurableSet hpw
        _ ≤ ∫⁻ t : 𝕜, ∑' k : ℕ, g k t ∂volume := setLIntegral_le_lintegral _ _
        _ = ∑' k : ℕ, ∫⁻ t : 𝕜, g k t ∂volume :=
            lintegral_tsum fun k ↦ (hg_meas k).aemeasurable
        _ = ∑' k : ℕ, ENNReal.ofReal (c k) *
              (volume : Measure 𝕜) (Metric.closedBall 0 ((2⁻¹ : ℝ) ^ k)) := by
            refine tsum_congr fun k ↦ ?_
            dsimp only [g]
            rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, lintegral_const,
              Measure.restrict_apply_univ]
    have hstep3 : (∑' k : ℕ, ENNReal.ofReal (c k) *
          (volume : Measure 𝕜) (Metric.closedBall 0 ((2⁻¹ : ℝ) ^ k))) ≤
        (∑' k : ℕ, ENNReal.ofReal (c k * (2⁻¹ : ℝ) ^ k)) *
          (volume : Measure 𝕜) (Metric.closedBall 0 1) := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun k ↦ ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (volume_closedBall_le_mul (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num))) zero_le
    have hsum_real : Summable (fun k : ℕ ↦ c k * (2⁻¹ : ℝ) ^ k) := by
      have hg0 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 0 * (2⁻¹ : ℝ) ^ k) :=
        summable_pow_mul_geometric_of_norm_lt_one 0 (by norm_num)
      have hg1 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 1 * (2⁻¹ : ℝ) ^ k) :=
        summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num)
      have hg2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * (2⁻¹ : ℝ) ^ k) :=
        summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num)
      refine (((hg2.add (hg1.mul_left 2)).add hg0).mul_left ((Real.log 2) ^ 2)).congr fun k ↦ ?_
      dsimp only [c]; ring
    have htsum_lt : (∑' k : ℕ, ENNReal.ofReal (c k * (2⁻¹ : ℝ) ^ k)) < ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (sq_nonneg _) (by positivity))
        hsum_real]
      exact ENNReal.ofReal_lt_top
    have hball_lt : (volume : Measure 𝕜) (Metric.closedBall 0 1) < ∞ :=
      (isCompact_closedBall (0 : 𝕜) 1).measure_lt_top
    exact (hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans hstep3) zero_le)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top htsum_lt hball_lt))
  · refine (integrable_norm_rpow_centeredIsoGaussian (𝕜 := 𝕜) hσ zero_le_two).integrableOn.mono'
      hf_meas.aestronglyMeasurable
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet.compl).mono fun t ht ↦ ?_)
    have ht1 : 1 ≤ ‖t‖ := by simpa [Metric.mem_ball, dist_zero_right] using ht
    have hlog_nn : 0 ≤ Real.log ‖t‖ := Real.log_nonneg ht1
    have hlog_le : Real.log ‖t‖ ≤ ‖t‖ := by
      have h := Real.add_one_le_exp (Real.log ‖t‖)
      rw [Real.exp_log (zero_lt_one.trans_le ht1)] at h
      linarith
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two]
    exact pow_le_pow_left₀ hlog_nn hlog_le 2

private lemma gaussianProductLp_map_eval_eq {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)} (hm : IsGaussianProductMeasureOnLp m) :
    ∃ σ : ℕ → ℝ, (∀ n, 0 < σ n) ∧ ∀ n : ℕ, m.map (fun x ↦ x n) = centeredIsoGaussian 𝕜 (σ n) := by
  obtain ⟨σ, hσ, hmap⟩ := (isGaussianProductMeasureOnLp_iff_map hp_top).mp hm
  refine ⟨σ, hσ, fun n ↦ ?_⟩
  let coeLp := fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)
  have hemb := measurableEmbedding_lpCoe (𝕜 := 𝕜) (p := p) hp_top
  have hcomp : (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ x n) = (fun y : ℕ → 𝕜 ↦ y n) ∘ coeLp := rfl
  exact (congrArg (Measure.map · m) hcomp).trans <|
    (Measure.map_map (measurable_pi_apply n) hemb.measurable).symm.trans <|
      (congrArg (Measure.map (fun y : ℕ → 𝕜 ↦ y n)) hmap).trans (Measure.infinitePi_map_eval _ n)

/-- Every Gaussian product measure on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$) is an
absolutely continuous product measure (`IsACProductMeasureOnLp`). -/
theorem IsGaussianProductMeasureOnLp.isACProductMeasureOnLp {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hm : IsGaussianProductMeasureOnLp m) : IsACProductMeasureOnLp m := by
  obtain ⟨σ, hσ, hmarg⟩ := gaussianProductLp_map_eval_eq hp_top hm
  refine ⟨hm.isProductMeasureOnLp, fun n ↦ ?_⟩
  rw [hmarg n, centeredIsoGaussian_of_pos (hσ n)]
  exact withDensity_absolutelyContinuous _ _

/-- Every Gaussian product measure on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$) is a
log-square-integrable product measure (`IsLogSqProductMeasureOnLp`). -/
theorem IsGaussianProductMeasureOnLp.isLogSqProductMeasureOnLp {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hm : IsGaussianProductMeasureOnLp m) : IsLogSqProductMeasureOnLp m := by
  obtain ⟨σ, hσ, hmarg⟩ := gaussianProductLp_map_eval_eq hp_top hm
  refine ⟨hm.isProductMeasureOnLp, fun n ↦ ?_⟩
  rw [hmarg n]
  exact ⟨centeredIsoGaussian_singleton (hσ n) 0,
    (integrable_log_norm_sq_restrict_compl_zero_iff _).mpr
      (integrable_log_norm_sq_centeredIsoGaussian (hσ n))⟩

private lemma summable_inv_norm_weightProd_rpow_of_le {𝕜 : Type*} [NormedField 𝕜] {p : ℝ≥0∞}
    {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v) {κ : ℝ} (hκ : 0 < κ)
    (hsum_sq : Summable (fun n : ℕ ↦
      (1 - κ * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)) ^ 2))
    (hsum_u : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal)) :
    Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal) := by
  have hlim_abs : Tendsto
      (fun n : ℕ ↦ |1 - κ * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)|)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsum_sq.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    hlim_abs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rw [← summable_nat_add_iff (N + 1)]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    (((summable_nat_add_iff (N + 1)).mpr hsum_u).mul_left ((2 / κ) ^ p.toReal))
  have hm := abs_lt.mp (hN (m + N) (Nat.le_add_left N m))
  have hlt2 : κ * (‖weightProd u (m + (N + 1))‖ / ‖weightProd v (m + (N + 1))‖) < 2 := by
    rw [show m + (N + 1) = (m + N) + 1 by omega]; linarith [hm.1]
  have hu_pos : 0 < ‖weightProd u (m + (N + 1))‖ := norm_pos_iff.mpr (hu.weightProd_ne_zero _)
  have hv_pos : 0 < ‖weightProd v (m + (N + 1))‖ := norm_pos_iff.mpr (hv.weightProd_ne_zero _)
  have hinv_le : ‖weightProd v (m + (N + 1))‖⁻¹ ≤ (2 / κ) * ‖weightProd u (m + (N + 1))‖⁻¹ := by
    rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hv_pos hu_pos, one_mul]
    exact ((div_lt_iff₀ hv_pos).mp ((lt_div_iff₀' hκ).mpr hlt2)).le
  have hrpow := Real.rpow_le_rpow (by positivity) hinv_le (ENNReal.toReal_nonneg : 0 ≤ p.toReal)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hu_pos.le,
    Real.inv_rpow hv_pos.le] at hrpow
  change 1 / ‖weightProd v (m + (N + 1))‖ ^ p.toReal ≤
    (2 / κ) ^ p.toReal * (1 / ‖weightProd u (m + (N + 1))‖ ^ p.toReal)
  simpa only [one_div] using hrpow

/-- Whenever $\sum_{n=0}^\infty (1 - \kappa (\|u_1 \cdots u_{n+1}\| / \|v_1 \cdots v_{n+1}\|))^2 <
\infty$ for some $\kappa > 0$, the $\ell_p$-summability conditions for $u$ and $v$ are equivalent.
-/
theorem summable_inv_norm_weightProd_rpow_iff_of_summable_sq {𝕜 : Type*} [NormedField 𝕜]
    {p : ℝ≥0∞} {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v) {κ : ℝ} (hκ : 0 < κ)
    (hsum_sq : Summable (fun n : ℕ ↦
      (1 - κ * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)) ^ 2)) :
    Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) ↔
      Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal) := by
  refine ⟨summable_inv_norm_weightProd_rpow_of_le hu hv hκ hsum_sq, fun hsum_v ↦ ?_⟩
  have hlim_abs : Tendsto
      (fun n : ℕ ↦ |1 - κ * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)|)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsum_sq.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    hlim_abs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hsum_swap : Summable (fun n : ℕ ↦
      (1 - κ⁻¹ * (‖weightProd v (n + 1)‖ / ‖weightProd u (n + 1)‖)) ^ 2) := by
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
      (((summable_nat_add_iff N).mpr hsum_sq).mul_left 4)
    let r := κ * (‖weightProd u (m + N + 1)‖ / ‖weightProd v (m + N + 1)‖)
    have hr_gt : 1 / 2 < r := by linarith [(abs_lt.mp (hN (m + N) (Nat.le_add_left N m))).2]
    have hr_pos : 0 < r := by linarith
    have hinv : κ⁻¹ * (‖weightProd v (m + N + 1)‖ / ‖weightProd u (m + N + 1)‖) = r⁻¹ := by
      dsimp only [r]
      have hu_ne : ‖weightProd u (m + N + 1)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (hu.weightProd_ne_zero _)
      have hv_ne : ‖weightProd v (m + N + 1)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (hv.weightProd_ne_zero _)
      field_simp [hκ.ne']
    rw [show m + N + 1 = (m + N) + 1 by omega] at hinv ⊢
    change (1 - κ⁻¹ * (‖weightProd v ((m + N) + 1)‖ / ‖weightProd u ((m + N) + 1)‖)) ^ 2 ≤
      4 * (1 - r) ^ 2
    rw [hinv]
    have hid : (1 - r⁻¹) ^ 2 = (1 - r) ^ 2 / r ^ 2 := by field_simp [hr_pos.ne']; ring
    rw [hid, div_le_iff₀ (sq_pos_of_pos hr_pos)]
    have hr2 : (1 / 4 : ℝ) ≤ r ^ 2 := by nlinarith
    nlinarith [sq_nonneg (1 - r)]
  exact summable_inv_norm_weightProd_rpow_of_le hv hu (inv_pos.mpr hκ) hsum_swap hsum_v

end MeasureClasses

/-! ### 3. Section 5.4 Corollary `bien` (Real Shifts with Positive Weights) -/

section CorollaryBien

private lemma measure_zero_eq_zero_of_map_zero_zero {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)} (hz : m.map (fun x ↦ x 0) {0} = 0) :
    m {0} = 0 := by
  have hmap : m.map (fun x ↦ x 0) {(0 : 𝕜)} = m (coordZeroKer 𝕜 p) :=
    Measure.map_apply (measurable_eval_lp 0) (measurableSet_singleton 0)
  exact measure_mono_null (singleton_subset_iff.mpr (by simp)) (hmap.symm.trans hz)

/-- **Corollary `bien` (unconditional `(a) → (b)`)** (`arXiv:2312.13920v1`, lines 897–905): for
shifts with positive weights on real $\ell_p$ ($1 \le p < \infty$), non-orthogonality with respect
to `IsACProductMeasureOnLp` implies existence of $\kappa > 0$ with
$\sum_{n=1}^\infty (1 - \kappa (u_1 \cdots u_n / (v_1 \cdots v_n)))^2 < \infty$, together with
$\ell_p$-summability for both shifts. -/
theorem exists_pos_summable_of_not_areOrthogonalWRT_ac_real {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {u v : ℕ → ℝ} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    (hnot : ¬ AreOrthogonalWRT IsACProductMeasureOnLp
      (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv))) :
    Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) ∧
      Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal) ∧
      ∃ κ : ℝ, 0 < κ ∧
        Summable (fun n : ℕ ↦ (1 - κ * (weightProd u (n + 1) / weightProd v (n + 1))) ^ 2) := by
  rw [areOrthogonalWRT_iff] at hnot; push Not at hnot
  obtain ⟨m_u, m_v, hmu_inv, hmv_inv, ⟨hmu_prod, hmu_ac⟩, ⟨hmv_prod, hmv_ac⟩, hns⟩ := hnot
  have hsum_u : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) :=
    (exists_invariantProbMeasure_zero_eq_zero_weightedShiftCLM_iff hu hp_top).mp
      ⟨m_u, hmu_inv, measure_zero_eq_zero_of_map_zero_zero (hmu_ac 0 (measure_singleton 0))⟩
  have hsum_v : Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal) :=
    (exists_invariantProbMeasure_zero_eq_zero_weightedShiftCLM_iff hv hp_top).mp
      ⟨m_v, hmv_inv, measure_zero_eq_zero_of_map_zero_zero (hmv_ac 0 (measure_singleton 0))⟩
  obtain ⟨a, ha_pos, _, _, hsum_sq⟩ := not_mutuallySingular_imp_tendsto_and_summable_sq_of_ac
    hp_top hu hv hu_pos hv_pos hmu_prod hmu_inv hmv_prod hmv_inv (hmu_ac 0) (hmv_ac 0) hns
  exact ⟨hsum_u, hsum_v, a⁻¹, inv_pos.mpr ha_pos, hsum_sq⟩

private lemma norm_weightProd_of_pos {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (n : ℕ) :
    ‖weightProd w n‖ = weightProd w n :=
  Real.norm_of_nonneg (weightProd_def w n ▸ Finset.prod_pos fun k _ ↦ hw k).le

/-- **Corollary `bien` (unconditional `(a) ↔ (c)`)** (`arXiv:2312.13920v1`, lines 899–905): for
any two shifts with positive weights on $\ell_p(\mathbb{N}, \mathbb{R})$ ($1 \le p < \infty$),
non-orthogonality with respect to `IsACProductMeasureOnLp` is unconditionally equivalent to
existence of equivalent invariant Gaussian product measures. -/
theorem not_areOrthogonalWRT_ac_iff_exists_equiv_gaussian_real {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {u v : ℕ → ℝ} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n) :
    ¬ AreOrthogonalWRT IsACProductMeasureOnLp
        (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)) ↔
      ∃ m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p),
        IsGaussianProductMeasureOnLp m_u ∧ IsGaussianProductMeasureOnLp m_v ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v ∧
        m_u ≪ m_v ∧ m_v ≪ m_u := by
  constructor
  · intro hnot
    obtain ⟨hsum_u, hsum_v, κ, hκ_pos, hsum_sq⟩ :=
      exists_pos_summable_of_not_areOrthogonalWRT_ac_real hp_top hu hv hu_pos hv_pos hnot
    refine (exists_equiv_invariant_gaussianProductLp_iff hp_top hu hv hsum_u hsum_v).mpr
      ⟨κ, hκ_pos, hsum_sq.congr fun n ↦ ?_⟩
    rw [norm_weightProd_of_pos hu_pos (n + 1), norm_weightProd_of_pos hv_pos (n + 1)]
  · rintro ⟨m_u, m_v, hgu, hgv, hiu, hiv, hac, _⟩ horth
    have _ : IsProbabilityMeasure m_u := hiu.isProbabilityMeasure
    exact NeZero.ne m_u (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac
      (horth m_u m_v hiu hiv (hgu.isACProductMeasureOnLp hp_top)
        (hgv.isACProductMeasureOnLp hp_top)))

/-- Counterexample on $\ell_p(\mathbb{N}, \mathbb{R})$ ($1 \le p < \infty$) showing that in
Corollary `bien`, condition `(b)` holds for $u_n = v_n = 1$ ($\kappa = 1$) while `(a)` and `(c)`
fail when $\ell_p$-summability is omitted. -/
theorem exists_counterexample_bien_without_summable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ∃ (u v : ℕ → ℝ) (hu : IsWeightSeq u) (hv : IsWeightSeq v),
      (∀ n, 0 < u n) ∧ (∀ n, 0 < v n) ∧
      (∃ κ : ℝ, 0 < κ ∧
        Summable (fun n : ℕ ↦ (1 - κ * (weightProd u (n + 1) / weightProd v (n + 1))) ^ 2)) ∧
      AreOrthogonalWRT IsACProductMeasureOnLp
        (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)) ∧
      ¬ ∃ m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p),
        IsGaussianProductMeasureOnLp m_u ∧ IsGaussianProductMeasureOnLp m_v ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v ∧
        m_u ≪ m_v ∧ m_v ≪ m_u := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, isWeightSeq_one, isWeightSeq_one,
    fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, ?_, ?_, ?_⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    simp [weightProd_def]
  · intro m₁ m₂ hm₁ _ ⟨_, hac₁⟩ _
    have hm₁_eq := eq_dirac_zero_of_isInvariantProbMeasure_unweightedShift isWeightSeq_one hp_top
      hm₁
    have h0 : m₁ {0} = 0 :=
      measure_zero_eq_zero_of_map_zero_zero (hac₁ 0 (measure_singleton (0 : ℝ)))
    rw [hm₁_eq, Measure.dirac_apply_of_mem (Set.mem_singleton _)] at h0
    exact absurd h0.symm zero_ne_one
  · rintro ⟨m_u, _, hgu, _, hiu, _, _, _⟩
    have hm_eq := eq_dirac_zero_of_isInvariantProbMeasure_unweightedShift isWeightSeq_one hp_top
      hiu
    have h0 := hgu.measure_zero_eq_zero hp_top
    rw [hm_eq, Measure.dirac_apply_of_mem (Set.mem_singleton _)] at h0
    exact zero_ne_one h0.symm

/-- **Corollary `bien` (sharp repaired `List.TFAE` assuming one $\ell_p$-summable shift)**
(`arXiv:2312.13920v1`, lines 899–905). -/
theorem corollary_bien_tfae_of_or_summable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {u v : ℕ → ℝ} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) ∨
      Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal)) :
    [ ¬ AreOrthogonalWRT IsACProductMeasureOnLp
        (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)),
      ∃ κ : ℝ, 0 < κ ∧
        Summable (fun n : ℕ ↦ (1 - κ * (weightProd u (n + 1) / weightProd v (n + 1))) ^ 2),
      ∃ m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p),
        IsGaussianProductMeasureOnLp m_u ∧ IsGaussianProductMeasureOnLp m_v ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v ∧
        m_u ≪ m_v ∧ m_v ≪ m_u ].TFAE := by
  tfae_have 1 → 2
  | hnot => (exists_pos_summable_of_not_areOrthogonalWRT_ac_real hp_top hu hv hu_pos hv_pos
      hnot).2.2
  tfae_have 2 → 3
  | ⟨κ, hκ_pos, hsum_sq⟩ => by
    have hsum_norm : Summable (fun n : ℕ ↦
        (1 - κ * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)) ^ 2) :=
      hsum_sq.congr fun n ↦ by
        rw [norm_weightProd_of_pos hu_pos (n + 1), norm_weightProd_of_pos hv_pos (n + 1)]
    have hiff := summable_inv_norm_weightProd_rpow_iff_of_summable_sq (p := p) hu hv hκ_pos
      hsum_norm
    have hsum_u : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) :=
      hsum.elim id hiff.mpr
    have hsum_v : Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal) := hiff.mp hsum_u
    exact (exists_equiv_invariant_gaussianProductLp_iff hp_top hu hv hsum_u hsum_v).mpr
      ⟨κ, hκ_pos, hsum_norm⟩
  tfae_have 3 → 1
  | hgauss => (not_areOrthogonalWRT_ac_iff_exists_equiv_gaussian_real hp_top hu hv hu_pos
      hv_pos).mpr hgauss
  tfae_finish

/-- **Corollary `bien` (`List.TFAE`)** (`arXiv:2312.13920v1`, lines 899–905) under
$\ell_p$-summability of $u$ and $v$. -/
theorem corollary_bien_tfae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {u v : ℕ → ℝ} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    (hsum_u : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal))
    (hsum_v : Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal)) :
    [ ¬ AreOrthogonalWRT IsACProductMeasureOnLp
        (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)),
      ∃ κ : ℝ, 0 < κ ∧
        Summable (fun n : ℕ ↦ (1 - κ * (weightProd u (n + 1) / weightProd v (n + 1))) ^ 2),
      ∃ m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p),
        IsGaussianProductMeasureOnLp m_u ∧ IsGaussianProductMeasureOnLp m_v ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v ∧
        m_u ≪ m_v ∧ m_v ≪ m_u ].TFAE := by
  tfae_have 1 → 2
  | hnot => (exists_pos_summable_of_not_areOrthogonalWRT_ac_real hp_top hu hv hu_pos hv_pos
      hnot).2.2
  tfae_have 2 → 3
  | ⟨κ, hκ_pos, hsum_sq⟩ =>
    (exists_equiv_invariant_gaussianProductLp_iff hp_top hu hv hsum_u hsum_v).mpr
      ⟨κ, hκ_pos, hsum_sq.congr fun n ↦ by
        rw [norm_weightProd_of_pos hu_pos (n + 1), norm_weightProd_of_pos hv_pos (n + 1)]⟩
  tfae_have 3 → 1
  | hgauss => (not_areOrthogonalWRT_ac_iff_exists_equiv_gaussian_real hp_top hu hv hu_pos
      hv_pos).mpr hgauss
  tfae_finish

/-- **Corollary `bien` (`List.TFAE`)** assuming $B_{\pmb u}$ and $B_{\pmb v}$ admit non-trivial
invariant probability measures on $\ell_p(\mathbb{N}, \mathbb{R})$ ($1 \le p < \infty$). -/
theorem corollary_bien_tfae_of_exists_nonTrivialInvariantProbMeasure {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {u v : ℕ → ℝ} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    (hex_u : ∃ m_u : Measure (lp (fun _ : ℕ ↦ ℝ) p),
      IsNonTrivialInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hex_v : ∃ m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p),
      IsNonTrivialInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v) :
    [ ¬ AreOrthogonalWRT IsACProductMeasureOnLp
        (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)),
      ∃ κ : ℝ, 0 < κ ∧
        Summable (fun n : ℕ ↦ (1 - κ * (weightProd u (n + 1) / weightProd v (n + 1))) ^ 2),
      ∃ m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p),
        IsGaussianProductMeasureOnLp m_u ∧ IsGaussianProductMeasureOnLp m_v ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v ∧
        m_u ≪ m_v ∧ m_v ≪ m_u ].TFAE := by
  obtain ⟨_, hm_u⟩ := hex_u; obtain ⟨_, hm_v⟩ := hex_v
  exact corollary_bien_tfae hp_top hu hv hu_pos hv_pos
    (summable_inv_norm_weightProd_rpow_of_isNonTrivialInvariantProbMeasure hu hp_top hm_u)
    (summable_inv_norm_weightProd_rpow_of_isNonTrivialInvariantProbMeasure hv hp_top hm_v)

end CorollaryBien

/-! ### 4. Section 6.4 Corollary `bien2` (`RCLike` Shifts with Arbitrary Weights) -/

section CorollaryBien2

/-- **Corollary `bien2` (unconditional `(a) → (c)` + $\ell_p$-summability)**
(`arXiv:2312.13920v1`, lines 1464–1472). -/
theorem exists_pos_summable_of_not_areOrthogonalWRT_ac {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hnot : ¬ AreOrthogonalWRT IsACProductMeasureOnLp
      (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv))) :
    Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) ∧
      Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal) ∧
      ∃ κ : ℝ, 0 < κ ∧
        Summable (fun n : ℕ ↦
          (1 - κ * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)) ^ 2) := by
  rw [areOrthogonalWRT_iff] at hnot; push Not at hnot
  obtain ⟨m_u, m_v, hmu_inv, hmv_inv, ⟨hmu_prod, hmu_ac⟩, ⟨hmv_prod, hmv_ac⟩, hns⟩ := hnot
  have hz_u : m_u.map (fun x ↦ x 0) {0} = 0 := hmu_ac 0 (measure_singleton (0 : 𝕜))
  have hz_v : m_v.map (fun x ↦ x 0) {0} = 0 := hmv_ac 0 (measure_singleton (0 : 𝕜))
  have hsum_u : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) :=
    (exists_invariantProbMeasure_zero_eq_zero_weightedShiftCLM_iff hu hp_top).mp
      ⟨m_u, hmu_inv, measure_zero_eq_zero_of_map_zero_zero hz_u⟩
  have hsum_v : Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal) :=
    (exists_invariantProbMeasure_zero_eq_zero_weightedShiftCLM_iff hv hp_top).mp
      ⟨m_v, hmv_inv, measure_zero_eq_zero_of_map_zero_zero hz_v⟩
  obtain ⟨_, a, ha_ne, _, hscale⟩ := exists_ne_zero_scaling_of_not_mutuallySingular_lp_ac
    hp_top hu hv hmu_prod hmu_inv hmv_prod hmv_inv (hmu_ac 0) (hmv_ac 0) hns
  have hsum_shepp := summable_one_sub_norm_mul_weightProd_div_sq_of_map_lp
    hp_top hu hv hmu_prod hmu_inv hmv_prod hmv_inv hz_u hz_v hns ha_ne hscale
  refine ⟨hsum_u, hsum_v, ‖a‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr ha_ne),
    hsum_shepp.congr fun n ↦ ?_⟩
  rw [norm_mul, norm_inv, norm_div]

/-- **Corollary `bien2` (unconditional `(b) → (c)` + $\ell_p$-summability)**
(`arXiv:2312.13920v1`, lines 1464–1472). -/
theorem exists_pos_summable_of_not_areOrthogonalWRT_logSq {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hnot : ¬ AreOrthogonalWRT IsLogSqProductMeasureOnLp
      (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv))) :
    Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) ∧
      Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal) ∧
      ∃ κ : ℝ, 0 < κ ∧
        Summable (fun n : ℕ ↦
          (1 - κ * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)) ^ 2) := by
  rw [areOrthogonalWRT_iff] at hnot; push Not at hnot
  obtain ⟨m_u, m_v, hmu_inv, hmv_inv, ⟨hmu_prod, hmu_log⟩, ⟨hmv_prod, hmv_log⟩, hns⟩ := hnot
  have hsum_u : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) :=
    (exists_invariantProbMeasure_zero_eq_zero_weightedShiftCLM_iff hu hp_top).mp
      ⟨m_u, hmu_inv, measure_zero_eq_zero_of_map_zero_zero (hmu_log 0).1⟩
  have hsum_v : Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal) :=
    (exists_invariantProbMeasure_zero_eq_zero_weightedShiftCLM_iff hv hp_top).mp
      ⟨m_v, hmv_inv, measure_zero_eq_zero_of_map_zero_zero (hmv_log 0).1⟩
  obtain ⟨a, ha_ne, hsum_shepp⟩ :=
    exists_summable_one_sub_norm_mul_weightProd_div_sq_of_log_sq_integrable_lp
      hp_top hu hv hmu_prod hmu_inv hmv_prod hmv_inv (hmu_log 0).1 (hmv_log 0).1 hns
      (hmu_log 0).2 (hmv_log 0).2
  refine ⟨hsum_u, hsum_v, ‖a‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr ha_ne),
    hsum_shepp.congr fun n ↦ ?_⟩
  rw [norm_mul, norm_inv, norm_div]

/-- **Corollary `bien2` (unconditional `(a) ↔ (d)`)** (`arXiv:2312.13920v1`, lines 1464–1472):
for any two weighted shifts on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$),
non-orthogonality with respect to `IsACProductMeasureOnLp` is unconditionally equivalent to
existence of equivalent invariant Gaussian product measures. -/
theorem not_areOrthogonalWRT_ac_iff_exists_equiv_gaussian {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) :
    ¬ AreOrthogonalWRT IsACProductMeasureOnLp
        (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)) ↔
      ∃ m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
        IsGaussianProductMeasureOnLp m_u ∧ IsGaussianProductMeasureOnLp m_v ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v ∧
        m_u ≪ m_v ∧ m_v ≪ m_u := by
  constructor
  · intro hnot
    obtain ⟨hsum_u, hsum_v, hκ⟩ :=
      exists_pos_summable_of_not_areOrthogonalWRT_ac hp_top hu hv hnot
    exact (exists_equiv_invariant_gaussianProductLp_iff hp_top hu hv hsum_u hsum_v).mpr hκ
  · rintro ⟨m_u, m_v, hgu, hgv, hiu, hiv, hac, _⟩ horth
    have _ : IsProbabilityMeasure m_u := hiu.isProbabilityMeasure
    exact NeZero.ne m_u (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac
      (horth m_u m_v hiu hiv (hgu.isACProductMeasureOnLp hp_top)
        (hgv.isACProductMeasureOnLp hp_top)))

/-- **Corollary `bien2` (unconditional `(b) ↔ (d)`)** (`arXiv:2312.13920v1`, lines 1464–1472):
for any two weighted shifts on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$),
non-orthogonality with respect to `IsLogSqProductMeasureOnLp` is unconditionally equivalent to
existence of equivalent invariant Gaussian product measures. -/
theorem not_areOrthogonalWRT_logSq_iff_exists_equiv_gaussian {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) :
    ¬ AreOrthogonalWRT IsLogSqProductMeasureOnLp
        (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)) ↔
      ∃ m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
        IsGaussianProductMeasureOnLp m_u ∧ IsGaussianProductMeasureOnLp m_v ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v ∧
        m_u ≪ m_v ∧ m_v ≪ m_u := by
  constructor
  · intro hnot
    obtain ⟨hsum_u, hsum_v, hκ⟩ :=
      exists_pos_summable_of_not_areOrthogonalWRT_logSq hp_top hu hv hnot
    exact (exists_equiv_invariant_gaussianProductLp_iff hp_top hu hv hsum_u hsum_v).mpr hκ
  · rintro ⟨m_u, m_v, hgu, hgv, hiu, hiv, hac, _⟩ horth
    have _ : IsProbabilityMeasure m_u := hiu.isProbabilityMeasure
    exact NeZero.ne m_u (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac
      (horth m_u m_v hiu hiv (hgu.isLogSqProductMeasureOnLp hp_top)
        (hgv.isLogSqProductMeasureOnLp hp_top)))

/-- **Corollary `bien2` (unconditional `(a) ↔ (b)`)** (`arXiv:2312.13920v1`, lines 1464–1472). -/
theorem not_areOrthogonalWRT_ac_iff_not_areOrthogonalWRT_logSq {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) :
    ¬ AreOrthogonalWRT IsACProductMeasureOnLp
        (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)) ↔
      ¬ AreOrthogonalWRT IsLogSqProductMeasureOnLp
        (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)) :=
  (not_areOrthogonalWRT_ac_iff_exists_equiv_gaussian hp_top hu hv).trans
    (not_areOrthogonalWRT_logSq_iff_exists_equiv_gaussian hp_top hu hv).symm

/-- Counterexample on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$) showing that in
Corollary `bien2`, condition `(c)` holds for $u_n = v_n = 1$ ($\kappa = 1$) while `(a)`, `(b)`,
and `(d)` all fail when $\ell_p$-summability is omitted. -/
theorem exists_counterexample_bien2_without_summable {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ∃ (u v : ℕ → 𝕜) (hu : IsWeightSeq u) (hv : IsWeightSeq v),
      (∃ κ : ℝ, 0 < κ ∧
        Summable (fun n : ℕ ↦
          (1 - κ * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)) ^ 2)) ∧
      AreOrthogonalWRT IsACProductMeasureOnLp
        (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)) ∧
      AreOrthogonalWRT IsLogSqProductMeasureOnLp
        (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)) ∧
      ¬ ∃ m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
        IsGaussianProductMeasureOnLp m_u ∧ IsGaussianProductMeasureOnLp m_v ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v ∧
        m_u ≪ m_v ∧ m_v ≪ m_u := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, isWeightSeq_one, isWeightSeq_one, ?_, ?_, ?_, ?_⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    simp [weightProd_def]
  · intro m₁ m₂ hm₁ _ ⟨_, hac₁⟩ _
    have hm₁_eq := eq_dirac_zero_of_isInvariantProbMeasure_unweightedShift isWeightSeq_one hp_top
      hm₁
    have h0 : m₁ {0} = 0 :=
      measure_zero_eq_zero_of_map_zero_zero (hac₁ 0 (measure_singleton (0 : 𝕜)))
    rw [hm₁_eq, Measure.dirac_apply_of_mem (Set.mem_singleton _)] at h0
    exact absurd h0.symm zero_ne_one
  · intro m₁ m₂ hm₁ _ ⟨_, hlog₁⟩ _
    have hm₁_eq := eq_dirac_zero_of_isInvariantProbMeasure_unweightedShift isWeightSeq_one hp_top
      hm₁
    have h0 : m₁ {0} = 0 := measure_zero_eq_zero_of_map_zero_zero (hlog₁ 0).1
    rw [hm₁_eq, Measure.dirac_apply_of_mem (Set.mem_singleton _)] at h0
    exact absurd h0.symm zero_ne_one
  · rintro ⟨m_u, _, hgu, _, hiu, _, _, _⟩
    have hm_eq := eq_dirac_zero_of_isInvariantProbMeasure_unweightedShift isWeightSeq_one hp_top
      hiu
    have h0 := hgu.measure_zero_eq_zero hp_top
    rw [hm_eq, Measure.dirac_apply_of_mem (Set.mem_singleton _)] at h0
    exact zero_ne_one h0.symm

/-- **Corollary `bien2` (sharp repaired `List.TFAE` assuming one $\ell_p$-summable shift)**
(`arXiv:2312.13920v1`, lines 1464–1472). -/
theorem corollary_bien2_tfae_of_or_summable {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) ∨
      Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal)) :
    [ ¬ AreOrthogonalWRT IsACProductMeasureOnLp
        (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)),
      ¬ AreOrthogonalWRT IsLogSqProductMeasureOnLp
        (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)),
      ∃ κ : ℝ, 0 < κ ∧
        Summable (fun n : ℕ ↦
          (1 - κ * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)) ^ 2),
      ∃ m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
        IsGaussianProductMeasureOnLp m_u ∧ IsGaussianProductMeasureOnLp m_v ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v ∧
        m_u ≪ m_v ∧ m_v ≪ m_u ].TFAE := by
  tfae_have 1 → 2
  | hac => (not_areOrthogonalWRT_ac_iff_not_areOrthogonalWRT_logSq hp_top hu hv).mp hac
  tfae_have 2 → 3
  | hlog => (exists_pos_summable_of_not_areOrthogonalWRT_logSq hp_top hu hv hlog).2.2
  tfae_have 3 → 4
  | ⟨κ, hκ_pos, hsum_sq⟩ => by
    have hiff := summable_inv_norm_weightProd_rpow_iff_of_summable_sq (p := p) hu hv hκ_pos
      hsum_sq
    have hsum_u : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) :=
      hsum.elim id hiff.mpr
    have hsum_v : Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal) := hiff.mp hsum_u
    exact (exists_equiv_invariant_gaussianProductLp_iff hp_top hu hv hsum_u hsum_v).mpr
      ⟨κ, hκ_pos, hsum_sq⟩
  tfae_have 4 → 1
  | hgauss => (not_areOrthogonalWRT_ac_iff_exists_equiv_gaussian hp_top hu hv).mpr hgauss
  tfae_finish

/-- **Corollary `bien2` (`List.TFAE`)** (`arXiv:2312.13920v1`, lines 1464–1472) under
$\ell_p$-summability of $u$ and $v$. -/
theorem corollary_bien2_tfae {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hsum_u : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal))
    (hsum_v : Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal)) :
    [ ¬ AreOrthogonalWRT IsACProductMeasureOnLp
        (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)),
      ¬ AreOrthogonalWRT IsLogSqProductMeasureOnLp
        (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)),
      ∃ κ : ℝ, 0 < κ ∧
        Summable (fun n : ℕ ↦
          (1 - κ * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)) ^ 2),
      ∃ m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
        IsGaussianProductMeasureOnLp m_u ∧ IsGaussianProductMeasureOnLp m_v ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v ∧
        m_u ≪ m_v ∧ m_v ≪ m_u ].TFAE := by
  tfae_have 1 → 2
  | hac => (not_areOrthogonalWRT_ac_iff_not_areOrthogonalWRT_logSq hp_top hu hv).mp hac
  tfae_have 2 → 3
  | hlog => (exists_pos_summable_of_not_areOrthogonalWRT_logSq hp_top hu hv hlog).2.2
  tfae_have 3 → 4
  | hκ => (exists_equiv_invariant_gaussianProductLp_iff hp_top hu hv hsum_u hsum_v).mpr hκ
  tfae_have 4 → 1
  | hgauss => (not_areOrthogonalWRT_ac_iff_exists_equiv_gaussian hp_top hu hv).mpr hgauss
  tfae_finish

/-- **Corollary `bien2` (`List.TFAE`)** assuming $B_{\pmb u}$ and $B_{\pmb v}$ admit non-trivial
invariant probability measures on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$). -/
theorem corollary_bien2_tfae_of_exists_nonTrivialInvariantProbMeasure {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hex_u : ∃ m_u : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
      IsNonTrivialInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hex_v : ∃ m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
      IsNonTrivialInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v) :
    [ ¬ AreOrthogonalWRT IsACProductMeasureOnLp
        (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)),
      ¬ AreOrthogonalWRT IsLogSqProductMeasureOnLp
        (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)),
      ∃ κ : ℝ, 0 < κ ∧
        Summable (fun n : ℕ ↦
          (1 - κ * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)) ^ 2),
      ∃ m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
        IsGaussianProductMeasureOnLp m_u ∧ IsGaussianProductMeasureOnLp m_v ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v ∧
        m_u ≪ m_v ∧ m_v ≪ m_u ].TFAE := by
  obtain ⟨_, hm_u⟩ := hex_u; obtain ⟨_, hm_v⟩ := hex_v
  exact corollary_bien2_tfae hp_top hu hv
    (summable_inv_norm_weightProd_rpow_of_isNonTrivialInvariantProbMeasure hu hp_top hm_u)
    (summable_inv_norm_weightProd_rpow_of_isNonTrivialInvariantProbMeasure hv hp_top hm_v)

end CorollaryBien2

/-! ### 5. Section 7 Open-Question Deduction (`q2` implies `q3`) -/

section QuestionDeduction

/-- Pointwise contrapositive of the Question `q2` $\implies$ Question `q3` deduction: if
`weightedShiftCLM u hu` and `weightedShiftCLM v hv` are similar on $\ell_p(\mathbb{N},
\mathbb{K})$, then neither of the blockwise `liminf = 0` or `limsup = ∞` conditions of Question
`q2` holds. -/
theorem not_liminf_iSup_eq_zero_or_limsup_iInf_eq_top_of_areSimilarCLM {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hsim : AreSimilarCLM (weightedShiftCLM (p := p) u hu) (weightedShiftCLM (p := p) v hv)) :
    ¬ ((∀ N : ℕ, Filter.liminf
          (fun n : ℕ ↦ ⨆ d ∈ Finset.range (N + 1),
            ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ) Filter.atTop = 0) ∨
        (∀ N : ℕ, Filter.limsup
          (fun n : ℕ ↦ ⨅ d ∈ Finset.range (N + 1),
            ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ) Filter.atTop = ∞)) := by
  intro hdisj
  refine (not_areSimilarCLM_weightedShift_iff_enorm (p := p) hu hv).mpr ?_ hsim
  rcases hdisj with hliminf | hlimsup
  · left; simpa using hliminf 0
  · right; simpa using hlimsup 0

/-- **Section 7 Deduction** (`arXiv:2312.13920v1`, line 1565): a positive answer to Question `q2`
implies a positive answer to Question `q3`. -/
theorem question_q2_imp_question_q3 {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hq2 : ∀ (u v : ℕ → 𝕜) (hu : IsWeightSeq u) (hv : IsWeightSeq v),
      (∃ m_u : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
        IsNonTrivialInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u) →
      (∃ m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
        IsNonTrivialInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v) →
      AreOrthogonalOps (⇑(weightedShiftCLM (p := p) u hu))
        (⇑(weightedShiftCLM (p := p) v hv)) →
      (∀ N : ℕ, Filter.liminf
          (fun n : ℕ ↦ ⨆ d ∈ Finset.range (N + 1),
            ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ) Filter.atTop = 0) ∨
        (∀ N : ℕ, Filter.limsup
          (fun n : ℕ ↦ ⨅ d ∈ Finset.range (N + 1),
            ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ) Filter.atTop = ∞)) :
    ∀ (u v : ℕ → 𝕜) (hu : IsWeightSeq u) (hv : IsWeightSeq v),
      (∃ m_u : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
        IsNonTrivialInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u) →
      (∃ m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
        IsNonTrivialInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v) →
      AreSimilarCLM (weightedShiftCLM (p := p) u hu) (weightedShiftCLM (p := p) v hv) →
      ¬ AreOrthogonalOps (⇑(weightedShiftCLM (p := p) u hu))
        (⇑(weightedShiftCLM (p := p) v hv)) :=
  fun u v hu hv hex_u hex_v hsim horth ↦
    not_liminf_iSup_eq_zero_or_limsup_iInf_eq_top_of_areSimilarCLM hu hv hsim
      (hq2 u v hu hv hex_u hex_v horth)

end QuestionDeduction

end Papers.arxiv_2312_13920
