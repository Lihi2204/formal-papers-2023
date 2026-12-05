module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangfeng Wang, Hongteng Xu, Moyi Yang,
   "Decentralized Entropic Optimal Transport for Distributed Distribution Comparison",
   arXiv:2301.12065, https://arxiv.org/abs/2301.12065. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12065.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1 (`thm:approx_error`): Storage Duality, Counterexamples, and Range Repair

Analysis of Section 3.1 (`main.tex:702-774`) and Theorem 1 (`thm:approx_error`,
`main.tex:760-768`, proof `main.tex:1188-1212`) of Wang, Xu, and Yang,
*"Decentralized Entropic Optimal Transport for Distributed Distribution Comparison"*
(`arXiv:2301.12065`).

The literal inequality `|W̃_ε(μ, γ) - W_ε(μ, γ)| ≤ τ σ` in Theorem 1 (`main.tex:766`) fails in
general because step `main.tex:1201` replaces `(e_{ij} - p_i q_j) · g_{ij}(u*, v*)` by
`|e_{ij} - p_i q_j| · max g_{ij}`, which is invalid when `e_{ij} < p_i q_j` and
`g_{ij}(u*, v*) < 0`.

## Main results

* `commDualObj_storage_eq_entropicDualValue` and `surrogateEOT_storage_eq_entropicTransportCost`:
  exact equivalence between the storage-protocol dual objective and `TauCeti.entropicTransportCost`.
* `thm_approx_error_counterexample_normalized` and `thm_approx_error_counterexample_literal`:
  explicit, strictly positive 2-agent counterexamples on `Fin 2` (with Euclidean cost
  `c(i, j) = |6 i - 6 j|`, `ε = 1`) refuting the literal `τ σ` bound of Theorem 1 under both the
  `TauCeti`-normalized and literal (`eq:dual-eot`) conventions.
* `approx_error_of_range_bound` and `approx_error_of_nonneg_local`: sharp general potential-range
  repair `|W̃_ε - W_ε| ≤ ((τ - m) / 2) σ` when local dual values at optimal potentials lie in
  `[m, τ]`, recovering `≤ τ σ` when `m ≥ 0`.
-/

public section

noncomputable section

open MeasureTheory InformationTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2301_12065

/-! ### Mixture measures, product measures, and storage-protocol duality -/

private theorem measure_finset_sum_apply' {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) (ν : ι → Measure X) (A : Set X) :
    (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Integrating an integrable function against `mixtureMeasure p μ` yields the
`p`-weighted sum of integrals. -/
theorem integral_mixtureMeasure {I X : Type*} [Fintype I] [MeasurableSpace X]
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (μ : I → Measure X)
    {f : X → ℝ} (hf : ∀ i, Integrable f (μ i)) :
    ∫ x, f x ∂(mixtureMeasure p μ) = ∑ i, p i * ∫ x, f x ∂(μ i) := by
  rw [mixtureMeasure_eq, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hp i), smul_eq_mul]
  · intro i _
    exact (hf i).smul_measure ENNReal.ofReal_ne_top

/-- A finite sum of finite measures is finite. -/
theorem isFiniteMeasure_finset_sum {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) (ν : ι → Measure X) (hν : ∀ i ∈ s, IsFiniteMeasure (ν i)) :
    IsFiniteMeasure (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    infer_instance
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha' : IsFiniteMeasure (ν a) := hν a (Finset.mem_insert_self a s)
    have hs' : IsFiniteMeasure (∑ i ∈ s, ν i) :=
      ih fun i hi ↦ hν i (Finset.mem_insert_of_mem hi)
    infer_instance

/-- Scaling a finite measure by `ENNReal.ofReal r` produces a finite measure. -/
theorem isFiniteMeasure_smul_ofReal {X : Type*} [MeasurableSpace X]
    (r : ℝ) (μ : Measure X) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal r • μ) :=
  ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)⟩

/-- The product of two finite mixtures is the double mixture of product measures. -/
theorem mixtureMeasure_prod_mixtureMeasure {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    {p : I → ℝ} {q : J → ℝ} (hp : ∀ i, 0 ≤ p i)
    (μ : I → Measure X) (γ : J → Measure Y)
    [∀ i, IsFiniteMeasure (μ i)] [∀ j, IsFiniteMeasure (γ j)] :
    (mixtureMeasure p μ).prod (mixtureMeasure q γ) =
      ∑ i, ∑ j, ENNReal.ofReal (p i * q j) • ((μ i).prod (γ j)) := by
  have : ∀ i, IsFiniteMeasure (ENNReal.ofReal (p i) • μ i) := fun _ ↦
    isFiniteMeasure_smul_ofReal _ _
  have : ∀ j, IsFiniteMeasure (ENNReal.ofReal (q j) • γ j) := fun _ ↦
    isFiniteMeasure_smul_ofReal _ _
  have : IsFiniteMeasure (mixtureMeasure p μ) := by
    rw [mixtureMeasure_eq]
    exact isFiniteMeasure_finset_sum Finset.univ _ fun i _ ↦ inferInstance
  have : IsFiniteMeasure (mixtureMeasure q γ) := by
    rw [mixtureMeasure_eq]
    exact isFiniteMeasure_finset_sum Finset.univ _ fun j _ ↦ inferInstance
  have : IsFiniteMeasure (∑ i, ∑ j, ENNReal.ofReal (p i * q j) • ((μ i).prod (γ j))) :=
    isFiniteMeasure_finset_sum Finset.univ _ fun i _ ↦
      isFiniteMeasure_finset_sum Finset.univ _ fun j _ ↦
        isFiniteMeasure_smul_ofReal _ _
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [measure_finset_sum_apply']
  simp only [measure_finset_sum_apply', smul_apply, smul_eq_mul, Measure.prod_prod]
  rw [mixtureMeasure_eq, mixtureMeasure_eq, measure_finset_sum_apply', measure_finset_sum_apply']
  simp only [smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.ofReal_mul (hp i)]
  ring

/-- The storage-protocol dual objective agrees identically with `TauCeti.entropicDualValue` on
the mixture measures `μ = ∑ p_i μ_i` and `γ = ∑ q_j γ_j` (`eq:dual-eot`, `main.tex:730`). -/
theorem commDualObj_storage_eq_entropicDualValue {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {ε : ℝ≥0} {p : I → ℝ} {q : J → ℝ}
    (hp : IsSimplex p) (hq : IsSimplex q)
    (μ : I → Measure X) (γ : J → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ j, IsProbabilityMeasure (γ j)]
    {u : X → ℝ} {v : Y → ℝ} (hu : ∀ i, Integrable u (μ i)) (hv : ∀ j, Integrable v (γ j))
    (hexp : ∀ i j, Integrable (TauCeti.entropicGibbsFactor c ε u v) ((μ i).prod (γ j))) :
    commDualObj c ε (storageProtocol p q) μ γ u v =
      TauCeti.entropicDualValue c ε (mixtureMeasure p μ) (mixtureMeasure q γ) u v := by
  rw [commDualObj_eq_sum, TauCeti.entropicDualValue_def, TauCeti.kantorovichDualValue_def]
  simp only [storageProtocol_apply, TauCeti.entropicDualValue_def, TauCeti.kantorovichDualValue_def]
  rw [integral_mixtureMeasure hp.nonneg μ hu, integral_mixtureMeasure hq.nonneg γ hv,
    mixtureMeasure_prod_mixtureMeasure hp.nonneg μ γ]
  have hInt : ∀ i j, Integrable (fun z ↦ TauCeti.entropicGibbsFactor c ε u v z - 1)
      (ENNReal.ofReal (p i * q j) • ((μ i).prod (γ j))) := fun i j ↦
    ((hexp i j).sub (integrable_const 1)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure (fun i _ ↦
    integrable_finsetSum_measure.mpr fun j _ ↦ hInt i j)]
  have hinner : ∀ i, ∫ z, (TauCeti.entropicGibbsFactor c ε u v z - 1)
      ∂(∑ j, ENNReal.ofReal (p i * q j) • ((μ i).prod (γ j))) =
      ∑ j, (p i * q j) * ∫ z, (TauCeti.entropicGibbsFactor c ε u v z - 1) ∂((μ i).prod (γ j)) := by
    intro i
    rw [integral_finsetSum_measure (fun j _ ↦ hInt i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg (hp.nonneg i) (hq.nonneg j)),
      smul_eq_mul]
  simp_rw [hinner]
  have h1 : ∑ i, ∑ j, p i * q j * ∫ x, u x ∂(μ i) = ∑ i, p i * ∫ x, u x ∂(μ i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ j, p i * q j * ∫ x, u x ∂(μ i)
        = (∑ j, q j) * (p i * ∫ x, u x ∂(μ i)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = p i * ∫ x, u x ∂(μ i) := by rw [hq.sum_eq_one, one_mul]
  have h2 : ∑ i, ∑ j, p i * q j * ∫ y, v y ∂(γ j) = ∑ j, q j * ∫ y, v y ∂(γ j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc ∑ i, p i * q j * ∫ y, v y ∂(γ j)
        = (∑ i, p i) * (q j * ∫ y, v y ∂(γ j)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = q j * ∫ y, v y ∂(γ j) := by rw [hp.sum_eq_one, one_mul]
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Upper bound of `commDualObj` by the protocol-weighted sum of pairwise EOT costs. -/
theorem commDualObj_le_sum_entropicTransportCost {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {B : ℝ≥0} (hc : Measurable c) (hcB : ∀ z, c z ≤ B)
    {ε : ℝ≥0} (hε : ε ≠ 0) {E : I → J → ℝ} (hE : IsCommProtocol E)
    (μ : I → Measure X) (γ : J → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ j, IsProbabilityMeasure (γ j)]
    {u : X → ℝ} {v : Y → ℝ} (hu : IsBoundedMeasurable u) (hv : IsBoundedMeasurable v) :
    commDualObj c ε E μ γ u v ≤
      ∑ i, ∑ j, E i j * (TauCeti.entropicTransportCost c ε (μ i) (γ j)).toReal := by
  rw [commDualObj_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hE.nonneg i j)
  rcases hu.exists_bound with ⟨Cu, hCu⟩
  rcases hv.exists_bound with ⟨Cv, hCv⟩
  exact TauCeti.entropicDualValue_le_toReal_entropicTransportCost
    (TauCeti.entropicTransportCost_ne_top_of_ae_le (ae_of_all _ hcB) ε)
    hc.aemeasurable hε hu.integrable hv.integrable
    (TauCeti.integrable_entropicGibbsFactor_of_le hc hu.measurable hv.measurable
      (fun x ↦ le_of_abs_le (hCu x)) (fun y ↦ le_of_abs_le (hCv y)))

/-- Every pairwise EOT cost is bounded above by the cost ceiling `B`. -/
theorem toReal_entropicTransportCost_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {B : ℝ≥0} (hcB : ∀ z, c z ≤ B) (ε : ℝ≥0)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (TauCeti.entropicTransportCost c ε μ ν).toReal ≤ (B : ℝ) := by
  have hle : TauCeti.entropicTransportCost c ε μ ν ≤ B := by
    calc TauCeti.entropicTransportCost c ε μ ν
        ≤ ∫⁻ z, c z ∂μ.prod ν := TauCeti.entropicTransportCost_le_lintegral_prod c ε
      _ ≤ ∫⁻ _, (B : ℝ≥0∞) ∂μ.prod ν := lintegral_mono hcB
      _ = (B : ℝ≥0∞) := by simp
  have h := ENNReal.toReal_mono ENNReal.coe_ne_top hle
  simpa using h

/-- The set of `commDualObj` values over bounded measurable potentials is bounded above by `B`. -/
theorem bddAbove_commDualObj {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {B : ℝ≥0} (hc : Measurable c) (hcB : ∀ z, c z ≤ B)
    {ε : ℝ≥0} (hε : ε ≠ 0) {E : I → J → ℝ} (hE : IsCommProtocol E)
    (μ : I → Measure X) (γ : J → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ j, IsProbabilityMeasure (γ j)] :
    BddAbove {r : ℝ | ∃ (u : X → ℝ) (v : Y → ℝ),
      IsBoundedMeasurable u ∧ IsBoundedMeasurable v ∧ commDualObj c ε E μ γ u v = r} := by
  refine ⟨(B : ℝ), ?_⟩
  rintro _ ⟨u, v, hu, hv, rfl⟩
  calc commDualObj c ε E μ γ u v
      ≤ ∑ i, ∑ j, E i j * (TauCeti.entropicTransportCost c ε (μ i) (γ j)).toReal :=
        commDualObj_le_sum_entropicTransportCost hc hcB hε hE μ γ hu hv
    _ ≤ ∑ i, ∑ j, E i j * (B : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (toReal_entropicTransportCost_le hcB ε (μ i) (γ j)) (hE.nonneg i j)
    _ = (B : ℝ) := by
        simp only [← Finset.sum_mul, hE.sum_eq_one, one_mul]

/-- The surrogate EOT objective is nonnegative for bounded cost `0 ≤ c ≤ B`. -/
theorem surrogateEOT_nonneg {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {B : ℝ≥0} (hc : Measurable c) (hcB : ∀ z, c z ≤ B)
    {ε : ℝ≥0} (hε : ε ≠ 0) {E : I → J → ℝ} (hE : IsCommProtocol E)
    (μ : I → Measure X) (γ : J → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ j, IsProbabilityMeasure (γ j)] :
    0 ≤ surrogateEOT c ε E μ γ := by
  rw [surrogateEOT_eq_sSup]
  have h0 : 0 ≤ commDualObj c ε E μ γ 0 0 := by
    rw [commDualObj_eq_sum]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hE.nonneg i j) ?_
    rw [TauCeti.entropicDualValue_def, TauCeti.kantorovichDualValue_def]
    simp only [Pi.zero_apply, integral_zero, add_zero, zero_sub, neg_nonneg]
    refine mul_nonpos_of_nonneg_of_nonpos ε.coe_nonneg ?_
    refine integral_nonpos fun z ↦ ?_
    have hz : c z ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hcB z)
    rw [TauCeti.entropicGibbsFactor_of_ne_top hz]
    simp only [Pi.zero_apply, zero_add, zero_sub, sub_nonpos, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ENNReal.toReal_nonneg) ε.coe_nonneg
  exact h0.trans (le_csSup (bddAbove_commDualObj hc hcB hε hE μ γ)
    ⟨0, 0, isBoundedMeasurable_const 0, isBoundedMeasurable_const 0, rfl⟩)

/-- The surrogate EOT objective is bounded above by the cost ceiling `B`. -/
theorem surrogateEOT_le_bound {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {B : ℝ≥0} (hc : Measurable c) (hcB : ∀ z, c z ≤ B)
    {ε : ℝ≥0} (hε : ε ≠ 0) {E : I → J → ℝ} (hE : IsCommProtocol E)
    (μ : I → Measure X) (γ : J → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ j, IsProbabilityMeasure (γ j)] :
    surrogateEOT c ε E μ γ ≤ (B : ℝ) := by
  rw [surrogateEOT_eq_sSup]
  refine csSup_le ⟨commDualObj c ε E μ γ 0 0, 0, 0,
    isBoundedMeasurable_const 0, isBoundedMeasurable_const 0, rfl⟩ ?_
  rintro _ ⟨u, v, hu, hv, rfl⟩
  calc commDualObj c ε E μ γ u v
      ≤ ∑ i, ∑ j, E i j * (TauCeti.entropicTransportCost c ε (μ i) (γ j)).toReal :=
        commDualObj_le_sum_entropicTransportCost hc hcB hε hE μ γ hu hv
    _ ≤ ∑ i, ∑ j, E i j * (B : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (toReal_entropicTransportCost_le hcB ε (μ i) (γ j)) (hE.nonneg i j)
    _ = (B : ℝ) := by simp only [← Finset.sum_mul, hE.sum_eq_one, one_mul]

/-- For the storage protocol `E = p ⊗ q`, `surrogateEOT` equals `TauCeti.entropicTransportCost`
of the mixture distributions (`eq:dual-eot`, `main.tex:730`, `main.tex:770`). -/
theorem surrogateEOT_storage_eq_entropicTransportCost {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {B : ℝ≥0} (hc : Measurable c) (hcB : ∀ z, c z ≤ B)
    {ε : ℝ≥0} (hε : ε ≠ 0) {p : I → ℝ} {q : J → ℝ} (hp : IsSimplex p) (hq : IsSimplex q)
    (μ : I → Measure X) (γ : J → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ j, IsProbabilityMeasure (γ j)] :
    surrogateEOT c ε (storageProtocol p q) μ γ =
      (TauCeti.entropicTransportCost c ε (mixtureMeasure p μ) (mixtureMeasure q γ)).toReal := by
  have : IsProbabilityMeasure (mixtureMeasure p μ) := isProbabilityMeasure_mixtureMeasure hp μ
  have : IsProbabilityMeasure (mixtureMeasure q γ) := isProbabilityMeasure_mixtureMeasure hq γ
  have hE : IsCommProtocol (storageProtocol p q) := hp.isCommProtocol_storage hq
  rw [surrogateEOT_eq_sSup]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨commDualObj c ε (storageProtocol p q) μ γ 0 0, 0, 0,
      isBoundedMeasurable_const 0, isBoundedMeasurable_const 0, rfl⟩ ?_
    rintro _ ⟨u, v, hu, hv, rfl⟩
    rcases hu.exists_bound with ⟨Cu, hCu⟩
    rcases hv.exists_bound with ⟨Cv, hCv⟩
    rw [commDualObj_storage_eq_entropicDualValue hp hq μ γ
      (fun _ ↦ hu.integrable) (fun _ ↦ hv.integrable)
      (fun _ _ ↦ TauCeti.integrable_entropicGibbsFactor_of_le hc hu.measurable hv.measurable
        (fun x ↦ le_of_abs_le (hCu x)) (fun y ↦ le_of_abs_le (hCv y)))]
    exact TauCeti.entropicDualValue_le_toReal_entropicTransportCost
      (TauCeti.entropicTransportCost_ne_top_of_ae_le (ae_of_all _ hcB) ε)
      hc.aemeasurable hε hu.integrable hv.integrable
      (TauCeti.integrable_entropicGibbsFactor_of_le hc hu.measurable hv.measurable
        (fun x ↦ le_of_abs_le (hCu x)) (fun y ↦ le_of_abs_le (hCv y)))
  · obtain ⟨u, v, C, hu, hv, huC, hvC, heq⟩ :=
      TauCeti.exists_entropicDualValue_eq_toReal_entropicTransportCost
        (μ := mixtureMeasure p μ) (ν := mixtureMeasure q γ) hc hcB hε
    have huBM : IsBoundedMeasurable u := ⟨hu, C, huC⟩
    have hvBM : IsBoundedMeasurable v := ⟨hv, C, hvC⟩
    rw [← heq, ← commDualObj_storage_eq_entropicDualValue hp hq μ γ
      (fun _ ↦ huBM.integrable) (fun _ ↦ hvBM.integrable)
      (fun _ _ ↦ TauCeti.integrable_entropicGibbsFactor_of_le hc hu hv
        (fun x ↦ le_of_abs_le (huC x)) (fun y ↦ le_of_abs_le (hvC y)))]
    exact le_csSup (bddAbove_commDualObj hc hcB hε hE μ γ) ⟨u, v, huBM, hvBM, rfl⟩

/-- On finite discrete Borel spaces, continuous potentials coincide with bounded measurable
potentials, so `surrogateEOTCont = surrogateEOT`. -/
theorem surrogateEOTCont_eq_surrogateEOT_of_discrete {I J X Y : Type*}
    [Fintype I] [Fintype J] [Finite X] [Finite Y]
    [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology X] [DiscreteTopology Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (E : I → J → ℝ)
    (μ : I → Measure X) (γ : J → Measure Y) :
    surrogateEOTCont c ε E μ γ = surrogateEOT c ε E μ γ := by
  rw [surrogateEOTCont_eq_sSup, surrogateEOT_eq_sSup]
  congr 1
  ext r
  constructor
  · rintro ⟨u, v, rfl⟩
    exact ⟨u, v, IsBoundedMeasurable.of_continuousMap u,
      IsBoundedMeasurable.of_continuousMap v, rfl⟩
  · rintro ⟨u, v, -, -, rfl⟩
    exact ⟨⟨u, continuous_of_discreteTopology⟩, ⟨v, continuous_of_discreteTopology⟩, rfl⟩

/-- On finite discrete Borel spaces, `surrogateLiteralEOTCont = surrogateLiteralEOT`. -/
theorem surrogateLiteralEOTCont_eq_surrogateLiteralEOT_of_discrete {I J X Y : Type*}
    [Fintype I] [Fintype J] [Finite X] [Finite Y]
    [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology X] [DiscreteTopology Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (E : I → J → ℝ)
    (μ : I → Measure X) (γ : J → Measure Y) :
    surrogateLiteralEOTCont c ε E μ γ = surrogateLiteralEOT c ε E μ γ := by
  rw [surrogateLiteralEOTCont_eq_sSup, surrogateLiteralEOT_eq_sSup]
  congr 1
  ext r
  constructor
  · rintro ⟨u, v, rfl⟩
    exact ⟨u, v, IsBoundedMeasurable.of_continuousMap u,
      IsBoundedMeasurable.of_continuousMap v, rfl⟩
  · rintro ⟨u, v, -, -, rfl⟩
    exact ⟨⟨u, continuous_of_discreteTopology⟩, ⟨v, continuous_of_discreteTopology⟩, rfl⟩

/-! ### Counterexamples to literal Theorem 1 (`thm:approx_error`, `main.tex:760-768`) -/

/-- Auxiliary: `entropicTransportCost` between two Dirac measures equals the pointwise cost. -/
private theorem entropicTransportCost_dirac_dirac {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (x : X) (y : Y) :
    TauCeti.entropicTransportCost c ε (Measure.dirac x) (Measure.dirac y) = c (x, y) := by
  have hprod : (Measure.dirac x).prod (Measure.dirac y) = Measure.dirac (x, y) :=
    Measure.dirac_prod_dirac
  refine le_antisymm ?_ ?_
  · calc TauCeti.entropicTransportCost c ε (Measure.dirac x) (Measure.dirac y)
        ≤ ∫⁻ z, c z ∂(Measure.dirac x).prod (Measure.dirac y) :=
          TauCeti.entropicTransportCost_le_lintegral_prod c ε
      _ = c (x, y) := by rw [hprod, lintegral_dirac]
  · refine TauCeti.le_entropicTransportCost fun π hπ ↦ ?_
    have hpi : π = Measure.dirac (x, y) := by
      have h1 : π (({x} : Set X)ᶜ ×ˢ Set.univ) = 0 := by
        have hpre : (({x} : Set X)ᶜ ×ˢ (Set.univ : Set Y)) = Prod.fst ⁻¹' ({x} : Set X)ᶜ := by
          ext ⟨a, b⟩; simp
        rw [hpre, ← Measure.map_apply measurable_fst (measurableSet_singleton x).compl]
        change π.fst ({x} : Set X)ᶜ = 0
        rw [hπ.fst_eq, Measure.dirac_apply' _ (measurableSet_singleton x).compl]
        simp
      have h2 : π (Set.univ ×ˢ ({y} : Set Y)ᶜ) = 0 := by
        have hpre : ((Set.univ : Set X) ×ˢ ({y} : Set Y)ᶜ) = Prod.snd ⁻¹' ({y} : Set Y)ᶜ := by
          ext ⟨a, b⟩; simp
        rw [hpre, ← Measure.map_apply measurable_snd (measurableSet_singleton y).compl]
        change π.snd ({y} : Set Y)ᶜ = 0
        rw [hπ.snd_eq, Measure.dirac_apply' _ (measurableSet_singleton y).compl]
        simp
      have hcompl : π ({(x, y)} : Set (X × Y))ᶜ = 0 := by
        have hsub : ({(x, y)} : Set (X × Y))ᶜ ⊆
            (({x} : Set X)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({y} : Set Y)ᶜ) := by
          intro ⟨a, b⟩ hab
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_and_or] at hab
          rcases hab with ha | hb
          · exact Or.inl ⟨ha, trivial⟩
          · exact Or.inr ⟨trivial, hb⟩
        exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ((measure_union_le _ _).trans
          (by rw [h1, h2, add_zero])))
      have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.dirac_apply' _ hs]
      by_cases hmem : (x, y) ∈ s
      · rw [Set.indicator_of_mem hmem]
        have hs1 : π s + π sᶜ = 1 := by
          rw [measure_add_measure_compl hs, measure_univ]
        have hsc : π sᶜ = 0 := nonpos_iff_eq_zero.mp
          ((measure_mono (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hmem))).trans
            hcompl.le)
        rw [hsc, add_zero] at hs1
        exact hs1
      · rw [Set.indicator_of_notMem hmem]
        have hsub : s ⊆ ({(x, y)} : Set (X × Y))ᶜ :=
          Set.subset_compl_singleton_iff.mpr hmem
        exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans hcompl.le)
    rw [hpi, lintegral_dirac]
    exact le_self_add

/-- Concrete two-point cost `c(i, j) = if i = j then 0 else 6` on `Fin 2`. -/
def ceCost (z : Fin 2 × Fin 2) : ℝ≥0∞ :=
  if z.1 = z.2 then 0 else 6

/-- Strictly positive simplex weights `(49/50, 1/50)`. -/
def ceWeights : Fin 2 → ℝ := ![49 / 50, 1 / 50]

/-- Strictly positive communication protocol perturbing `ceWeights ⊗ ceWeights` by `σ = 1/2500`. -/
def ceComm : Fin 2 → Fin 2 → ℝ
  | 0, 0 => (49 / 50 : ℝ) ^ 2 + (1 / 2 : ℝ) * (1 / 50 : ℝ) ^ 2
  | 0, 1 => (49 / 50 : ℝ) * (1 / 50 : ℝ)
  | 1, 0 => (49 / 50 : ℝ) * (1 / 50 : ℝ)
  | 1, 1 => (1 / 2 : ℝ) * (1 / 50 : ℝ) ^ 2

/-- `ceWeights` is an open simplex vector. -/
theorem ceWeights_isPosSimplex : IsPosSimplex ceWeights := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · simp only [ceWeights, Fin.zero_eta, Matrix.cons_val_zero]; norm_num
    · simp only [ceWeights, Fin.mk_one, Matrix.cons_val_one]; norm_num
  · simp only [Fin.sum_univ_two, ceWeights, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- `ceComm` is a valid communication protocol. -/
theorem ceComm_isCommProtocol : IsCommProtocol ceComm := by
  refine ⟨fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [ceComm] <;> norm_num
  · simp only [Fin.sum_univ_two, ceComm]; norm_num

/-- Every entry of `ceComm` is strictly positive. -/
theorem ceComm_pos (i j : Fin 2) : 0 < ceComm i j := by
  fin_cases i <;> fin_cases j <;> simp only [ceComm] <;> norm_num

/-- The protocol mismatch of `ceComm` against `ceWeights ⊗ ceWeights` equals `1 / 2500`. -/
theorem ce_protocolMismatch :
    protocolMismatch ceComm ceWeights ceWeights = 1 / 2500 := by
  rw [protocolMismatch_eq]
  simp only [Fin.sum_univ_two, ceComm, ceWeights, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Pointwise ceiling bound `ceCost z ≤ 6`. -/
theorem ceCost_le_six (z : Fin 2 × Fin 2) : ceCost z ≤ (6 : ℝ≥0) := by
  simp only [ceCost]; split_ifs <;> simp

/-- Lower bound `1 / 2500 ≤ ceWeights i * ceWeights j` on the counterexample storage weights. -/
theorem ceWeights_mul_ge (i j : Fin 2) : (1 / 2500 : ℝ) ≤ ceWeights i * ceWeights j := by
  fin_cases i <;> fin_cases j <;> simp [ceWeights] <;> norm_num

/-- Upper bound on the mixture EOT cost in the counterexample via the diagonal coupling
`π = (49/50) δ_{(0,0)} + (1/50) δ_{(1,1)}`. -/
private theorem ce_entropicTransportCost_le :
    (TauCeti.entropicTransportCost ceCost 1
      (mixtureMeasure ceWeights (fun i : Fin 2 ↦ Measure.dirac i))
      (mixtureMeasure ceWeights (fun j : Fin 2 ↦ Measure.dirac j))).toReal ≤
      1 / 50 + (1 / 50 : ℝ) * Real.log 50 := by
  let μ : Measure (Fin 2) := mixtureMeasure ceWeights (fun i : Fin 2 ↦ Measure.dirac i)
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_mixtureMeasure ceWeights_isPosSimplex.isSimplex _
  let f : Fin 2 × Fin 2 → ℝ≥0∞
    | (0, 0) => ENNReal.ofReal (50 / 49)
    | (0, 1) => 0
    | (1, 0) => 0
    | (1, 1) => ENNReal.ofReal 50
  let π : Measure (Fin 2 × Fin 2) := (μ.prod μ).withDensity f
  have hμ0 : μ {0} = ENNReal.ofReal (49 / 50) := by
    change (mixtureMeasure ceWeights (fun i : Fin 2 ↦ Measure.dirac i)) {0} = _
    rw [mixtureMeasure_eq, measure_finset_sum_apply', Fin.sum_univ_two]
    simp [ceWeights, Measure.dirac_apply']
  have hμ1 : μ {1} = ENNReal.ofReal (1 / 50) := by
    change (mixtureMeasure ceWeights (fun i : Fin 2 ↦ Measure.dirac i)) {1} = _
    rw [mixtureMeasure_eq, measure_finset_sum_apply', Fin.sum_univ_two]
    simp [ceWeights, Measure.dirac_apply']
  have hprod_pt : ∀ a b : Fin 2, (μ.prod μ) {(a, b)} = μ {a} * μ {b} := fun a b ↦ by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  have hπ_pt : ∀ z : Fin 2 × Fin 2, π {z} = f z * (μ.prod μ) {z} := fun z ↦ by
    rw [withDensity_apply _ (measurableSet_singleton z), lintegral_singleton]
  have hπ00 : π {(0, 0)} = ENNReal.ofReal (49 / 50) := by
    rw [hπ_pt, hprod_pt, hμ0]
    simp only [f]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hπ01 : π {(0, 1)} = 0 := by rw [hπ_pt]; simp [f]
  have hπ10 : π {(1, 0)} = 0 := by rw [hπ_pt]; simp [f]
  have hπ11 : π {(1, 1)} = ENNReal.ofReal (1 / 50) := by
    rw [hπ_pt, hprod_pt, hμ1]
    simp only [f]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hπ_sum : ∀ s : Set (Fin 2 × Fin 2),
      π s = ∑ z ∈ Finset.univ, s.indicator (fun z ↦ π {z}) z := by
    classical
    intro s
    have hdisj : s = ⋃ z ∈ (Finset.univ.filter fun z ↦ z ∈ s), ({z} : Set (Fin 2 × Fin 2)) := by
      ext z; simp
    conv_lhs => rw [hdisj]
    rw [measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : z ∈ s <;> simp [hz]
  have hπ_coup : TauCeti.IsCoupling π μ μ := by
    constructor
    · refine Measure.ext_of_singleton fun a ↦ ?_
      change (Measure.map Prod.fst π) {a} = μ {a}
      rw [Measure.map_apply measurable_fst (measurableSet_singleton a), hπ_sum]
      rw [Fintype.sum_prod_type]
      fin_cases a
      · simp [Fin.sum_univ_two, hπ00, hπ01, hμ0]
      · simp [Fin.sum_univ_two, hπ10, hπ11, hμ1]
    · refine Measure.ext_of_singleton fun b ↦ ?_
      change (Measure.map Prod.snd π) {b} = μ {b}
      rw [Measure.map_apply measurable_snd (measurableSet_singleton b), hπ_sum]
      rw [Fintype.sum_prod_type]
      fin_cases b
      · simp [Fin.sum_univ_two, hπ00, hπ10, hμ0]
      · simp [Fin.sum_univ_two, hπ01, hπ11, hμ1]
  have : IsProbabilityMeasure π := hπ_coup.isProbabilityMeasure
  have hcost : ∫⁻ z, ceCost z ∂π = 0 := by
    rw [lintegral_fintype, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, ceCost, hπ01, hπ10]
  have hkl : klDiv π (μ.prod μ) =
      ENNReal.ofReal ((49 / 50 : ℝ) * Real.log (50 / 49) + (1 / 50 : ℝ) * Real.log 50) := by
    have hac : π ≪ μ.prod μ := withDensity_absolutelyContinuous (μ.prod μ) f
    have hrn : π.rnDeriv (μ.prod μ) =ᵐ[μ.prod μ] f :=
      Measure.rnDeriv_withDensity (μ.prod μ) (measurable_of_finite f)
    have hrnπ : π.rnDeriv (μ.prod μ) =ᵐ[π] f := hac.ae_eq hrn
    have hint : Integrable (llr π (μ.prod μ)) π := Integrable.of_finite
    rw [klDiv_of_ac_of_integrable hac hint]
    have hmass : (μ.prod μ).real Set.univ - π.real Set.univ = 0 := by
      simp [Measure.real]
    rw [add_sub_assoc, hmass, add_zero]
    congr 1
    have hllreq : ∀ᵐ z ∂π, llr π (μ.prod μ) z = Real.log (f z).toReal :=
      hrnπ.mono fun z hz ↦ by simp only [llr, hz]
    rw [integral_congr_ae hllreq, integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Measure.real, hπ00, hπ01, hπ10, hπ11,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 49 / 50),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 50),
      ENNReal.toReal_zero, smul_eq_mul]
    simp only [f, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 50 / 49),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 50)]
    ring
  have hle : TauCeti.entropicTransportCost ceCost 1 μ μ ≤
      ENNReal.ofReal ((49 / 50 : ℝ) * Real.log (50 / 49) + (1 / 50 : ℝ) * Real.log 50) := by
    calc TauCeti.entropicTransportCost ceCost 1 μ μ
        ≤ ∫⁻ z, ceCost z ∂π + (1 : ℝ≥0) * klDiv π (μ.prod μ) :=
          TauCeti.entropicTransportCost_le hπ_coup ceCost 1
      _ = ENNReal.ofReal ((49 / 50 : ℝ) * Real.log (50 / 49) + (1 / 50 : ℝ) * Real.log 50) := by
          rw [hcost, zero_add, ENNReal.coe_one, one_mul, hkl]
  have hnonneg : 0 ≤ (49 / 50 : ℝ) * Real.log (50 / 49) + (1 / 50 : ℝ) * Real.log 50 := by
    have h1 : 0 ≤ Real.log (50 / 49) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log 50 := Real.log_nonneg (by norm_num)
    positivity
  have htoReal : (TauCeti.entropicTransportCost ceCost 1 μ μ).toReal ≤
      (49 / 50 : ℝ) * Real.log (50 / 49) + (1 / 50 : ℝ) * Real.log 50 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hnonneg] at h
  have hlog : Real.log (50 / 49) ≤ 1 / 49 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 50 / 49)
    linarith
  linarith

/-- Lower bound on `surrogateEOTCont` in the counterexample via the explicit potential
`u = v = (0, log 10)`. -/
private theorem ce_surrogateEOTCont_gt :
    1 / 50 + (1 / 50 : ℝ) * Real.log 50 + 6 * (1 / 2500 : ℝ) <
      surrogateEOTCont ceCost 1 ceComm
        (fun i : Fin 2 ↦ Measure.dirac i) (fun j : Fin 2 ↦ Measure.dirac j) := by
  let μ : Fin 2 → Measure (Fin 2) := fun i ↦ Measure.dirac i
  let u : C(Fin 2, ℝ) := ⟨![0, Real.log 10], continuous_of_discreteTopology⟩
  have hbdd : BddAbove {r : ℝ | ∃ (u : C(Fin 2, ℝ)) (v : C(Fin 2, ℝ)),
      commDualObj ceCost 1 ceComm μ μ u v = r} := by
    have hB : ∀ z, ceCost z ≤ (6 : ℝ≥0) := fun z ↦ by
      simp only [ceCost]; split_ifs <;> simp
    rcases bddAbove_commDualObj (c := ceCost) (B := 6) (measurable_of_finite ceCost) hB
      one_ne_zero ceComm_isCommProtocol μ μ with ⟨M, hM⟩
    exact ⟨M, by rintro _ ⟨u', v', rfl⟩; exact hM ⟨u', v',
      IsBoundedMeasurable.of_continuousMap u', IsBoundedMeasurable.of_continuousMap v', rfl⟩⟩
  have hge : commDualObj ceCost 1 ceComm μ μ u u ≤ surrogateEOTCont ceCost 1 ceComm μ μ := by
    rw [surrogateEOTCont_eq_sSup]
    exact le_csSup hbdd ⟨u, u, rfl⟩
  have hdv : ∀ i j : Fin 2, TauCeti.entropicDualValue ceCost 1 (μ i) (μ j) u u =
      u i + u j - (Real.exp (u i + u j - (ceCost (i, j)).toReal) - 1) := by
    intro i j
    rw [TauCeti.entropicDualValue_def, TauCeti.kantorovichDualValue_def]
    have hprod : (μ i).prod (μ j) = Measure.dirac (i, j) := Measure.dirac_prod_dirac
    rw [hprod, integral_dirac, integral_dirac, integral_dirac]
    have hfin : ceCost (i, j) ≠ ∞ := by simp only [ceCost]; split_ifs <;> simp
    rw [TauCeti.entropicGibbsFactor_of_ne_top hfin]
    simp
  have hval : commDualObj ceCost 1 ceComm μ μ u u =
      2 * ((49 / 50 : ℝ) * (1 / 50)) * (Real.log 10 + 1 - 10 * Real.exp (-6)) +
      (1 / 2 : ℝ) * (1 / 50) ^ 2 * (2 * Real.log 10 + 1 - 100) := by
    rw [commDualObj_eq_sum]
    simp_rw [hdv]
    simp only [Fin.sum_univ_two, ceComm, ceCost, u, ContinuousMap.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      zero_ne_one, one_ne_zero, ENNReal.toReal_zero,
      show ((6 : ℝ≥0∞)).toReal = 6 from by norm_num]
    have hexp10 : Real.exp (Real.log 10) = 10 := Real.exp_log (by norm_num)
    have hsub : Real.exp (0 + Real.log 10 - 6) = 10 * Real.exp (-6) := by
      rw [zero_add, sub_eq_add_neg, Real.exp_add, hexp10]
    have hsub' : Real.exp (Real.log 10 + 0 - 6) = 10 * Real.exp (-6) := by
      rw [add_zero, sub_eq_add_neg, Real.exp_add, hexp10]
    have h2 : Real.exp (Real.log 10 + Real.log 10 - 0) = 100 := by
      rw [sub_zero, Real.exp_add, hexp10]; norm_num
    rw [hsub, hsub', h2]
    norm_num
    ring
  have hlog50 : 2 * Real.log 10 = Real.log 2 + Real.log 50 := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
      show (2 : ℝ) * 50 = 10 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog10 : Real.log 10 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (5 / 2 : ℝ) ^ 3 < Real.exp 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    linarith [show (10 : ℝ) < (5 / 2 : ℝ) ^ 3 by norm_num]
  have hexp6 : Real.exp (-6) < 1 / 200 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 6) (by norm_num)]
    have he1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h6 : (5 / 2 : ℝ) ^ 6 < Real.exp 6 := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    linarith [show (200 : ℝ) < (5 / 2 : ℝ) ^ 6 by norm_num]
  linarith [hge, hval, hlog50, hlog2, hlog10, hexp6]

/-- **Counterexample to literal Theorem 1 (`thm:approx_error`, `main.tex:760-768`) under the
`TauCeti`-normalized EOT convention**: even on the two-point compact metric space `Fin 2` with
Euclidean cost `c(i, j) = |6 i - 6 j|`, `ε = 1`, `I = J = 2`, strictly positive storage weights
`p, q > 0`, and a strictly positive communication protocol `E > 0`, the literal bound
`|W̃_ε(μ, γ) - W_ε(μ, γ)| ≤ τ σ` fails strictly. -/
theorem thm_approx_error_counterexample_normalized :
    ∃ (c : Fin 2 × Fin 2 → ℝ≥0∞) (ε : ℝ≥0) (p q : Fin 2 → ℝ) (E : Fin 2 → Fin 2 → ℝ)
      (μ γ : Fin 2 → Measure (Fin 2)) (τ σ : ℝ),
      (∀ i, IsProbabilityMeasure (μ i)) ∧ (∀ j, IsProbabilityMeasure (γ j)) ∧
      IsPosSimplex p ∧ IsPosSimplex q ∧ IsCommProtocol E ∧ (∀ i j, 0 < E i j) ∧
      0 < (ε : ℝ) ∧ 0 < τ ∧ 0 < σ ∧
      (∀ i j, (TauCeti.entropicTransportCost c ε (μ i) (γ j)).toReal ≤ τ) ∧
      protocolMismatch E p q ≤ σ ∧
      τ * σ < |surrogateEOTCont c ε E μ γ -
        (TauCeti.entropicTransportCost c ε (mixtureMeasure p μ) (mixtureMeasure q γ)).toReal| := by
  refine ⟨ceCost, 1, ceWeights, ceWeights, ceComm,
    fun i ↦ Measure.dirac i, fun j ↦ Measure.dirac j, 6, 1 / 2500,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    ceWeights_isPosSimplex, ceWeights_isPosSimplex, ceComm_isCommProtocol, ceComm_pos,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro i j
    rw [entropicTransportCost_dirac_dirac]
    fin_cases i <;> fin_cases j <;> simp [ceCost]
  · rw [ce_protocolMismatch]
  · have h1 := ce_entropicTransportCost_le
    have h2 := ce_surrogateEOTCont_gt
    have hpos : 6 * (1 / 2500 : ℝ) < surrogateEOTCont ceCost 1 ceComm
        (fun i : Fin 2 ↦ Measure.dirac i) (fun j : Fin 2 ↦ Measure.dirac j) -
        (TauCeti.entropicTransportCost ceCost 1
          (mixtureMeasure ceWeights (fun i : Fin 2 ↦ Measure.dirac i))
          (mixtureMeasure ceWeights (fun j : Fin 2 ↦ Measure.dirac j))).toReal := by
      linarith
    exact hpos.trans_le (le_abs_self _)

/-- **Counterexample to literal Theorem 1 (`thm:approx_error`, `main.tex:760-768`) under the
paper's literal eq. (`eq:dual-eot`, `main.tex:728`) dual convention**: using the exact same
strictly positive 2-agent instance, the literal inequality `|W̃_ε - W_ε| ≤ τ σ` fails strictly
(the `-ε` shift cancels in the difference while lowering the pairwise EOT maximum by `ε`). -/
theorem thm_approx_error_counterexample_literal :
    ∃ (c : Fin 2 × Fin 2 → ℝ≥0∞) (ε : ℝ≥0) (p q : Fin 2 → ℝ) (E : Fin 2 → Fin 2 → ℝ)
      (μ γ : Fin 2 → Measure (Fin 2)) (τ σ : ℝ),
      (∀ i, IsProbabilityMeasure (μ i)) ∧ (∀ j, IsProbabilityMeasure (γ j)) ∧
      IsPosSimplex p ∧ IsPosSimplex q ∧ IsCommProtocol E ∧ (∀ i j, 0 < E i j) ∧
      0 < (ε : ℝ) ∧ 0 < τ ∧ 0 < σ ∧
      (∀ i j, (TauCeti.entropicTransportCost c ε (μ i) (γ j)).toReal - (ε : ℝ) ≤ τ) ∧
      protocolMismatch E p q ≤ σ ∧
      τ * σ < |surrogateLiteralEOTCont c ε E μ γ -
        surrogateLiteralEOTCont c ε (storageProtocol p q) μ γ| := by
  let μ : Fin 2 → Measure (Fin 2) := fun i ↦ Measure.dirac i
  have hB : ∀ z, ceCost z ≤ (6 : ℝ≥0) := fun z ↦ by
    simp only [ceCost]; split_ifs <;> simp
  have hbddE : BddAbove {r : ℝ | ∃ (u : C(Fin 2, ℝ)) (v : C(Fin 2, ℝ)),
      commDualObj ceCost 1 ceComm μ μ u v = r} := by
    rcases bddAbove_commDualObj (c := ceCost) (B := 6) (measurable_of_finite ceCost) hB
      one_ne_zero ceComm_isCommProtocol μ μ with ⟨M, hM⟩
    exact ⟨M, by rintro _ ⟨u', v', rfl⟩; exact hM ⟨u', v',
      IsBoundedMeasurable.of_continuousMap u', IsBoundedMeasurable.of_continuousMap v', rfl⟩⟩
  have hP := ceWeights_isPosSimplex.isSimplex.isCommProtocol_storage
    ceWeights_isPosSimplex.isSimplex
  have hbddP : BddAbove {r : ℝ | ∃ (u : C(Fin 2, ℝ)) (v : C(Fin 2, ℝ)),
      commDualObj ceCost 1 (storageProtocol ceWeights ceWeights) μ μ u v = r} := by
    rcases bddAbove_commDualObj (c := ceCost) (B := 6) (measurable_of_finite ceCost) hB
      one_ne_zero hP μ μ with ⟨M, hM⟩
    exact ⟨M, by rintro _ ⟨u', v', rfl⟩; exact hM ⟨u', v',
      IsBoundedMeasurable.of_continuousMap u', IsBoundedMeasurable.of_continuousMap v', rfl⟩⟩
  refine ⟨ceCost, 1, ceWeights, ceWeights, ceComm, μ, μ, 5, 1 / 2500,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    ceWeights_isPosSimplex, ceWeights_isPosSimplex, ceComm_isCommProtocol, ceComm_pos,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro i j
    rw [entropicTransportCost_dirac_dirac]
    fin_cases i <;> fin_cases j <;> simp [ceCost] <;> norm_num
  · rw [ce_protocolMismatch]
  · rw [surrogateLiteralEOTCont_eq_sub ceComm_isCommProtocol μ μ hbddE,
      surrogateLiteralEOTCont_eq_sub hP μ μ hbddP, sub_sub_sub_cancel_right,
      surrogateEOTCont_eq_surrogateEOT_of_discrete (E := storageProtocol ceWeights ceWeights),
      surrogateEOT_storage_eq_entropicTransportCost (measurable_of_finite ceCost) hB one_ne_zero
        ceWeights_isPosSimplex.isSimplex ceWeights_isPosSimplex.isSimplex μ μ]
    have h1 := ce_entropicTransportCost_le
    have h2 := ce_surrogateEOTCont_gt
    have hpos : 5 * (1 / 2500 : ℝ) < surrogateEOTCont ceCost 1 ceComm μ μ -
        (TauCeti.entropicTransportCost ceCost 1
          (mixtureMeasure ceWeights μ) (mixtureMeasure ceWeights μ)).toReal := by
      linarith
    exact hpos.trans_le (le_abs_self _)

/-! ### Sharp potential-range repair of Theorem 1 (`thm:approx_error`) -/

/-- Auxiliary centered `ℓ¹` Hölder bound: when `E` and `p ⊗ q` are probability protocols and
`m ≤ g i j ≤ τ`, `∑_{i,j} (E i j - p i * q j) * g i j ≤ ((τ - m) / 2) * protocolMismatch E p q`. -/
private theorem sum_sub_mul_le_half_range {I J : Type*} [Fintype I] [Fintype J]
    {E : I → J → ℝ} {p : I → ℝ} {q : J → ℝ}
    (hE : IsCommProtocol E) (hp : IsSimplex p) (hq : IsSimplex q)
    {g : I → J → ℝ} {m τ : ℝ} (hgm : ∀ i j, m ≤ g i j) (hgτ : ∀ i j, g i j ≤ τ) :
    ∑ i, ∑ j, (E i j - p i * q j) * g i j ≤ ((τ - m) / 2) * protocolMismatch E p q := by
  have hP := hp.isCommProtocol_storage hq
  have hsum0 : ∑ i, ∑ j, (E i j - p i * q j) = 0 := by
    simp only [Finset.sum_sub_distrib, hE.sum_eq_one]
    have h2 := hP.sum_eq_one
    simp only [storageProtocol_apply] at h2
    linarith
  have hshift : ∑ i, ∑ j, (E i j - p i * q j) * g i j =
      ∑ i, ∑ j, (E i j - p i * q j) * (g i j - (τ + m) / 2) := by
    have hconst : ∑ i, ∑ j, (E i j - p i * q j) * ((τ + m) / 2) = 0 := by
      simp only [← Finset.sum_mul, hsum0, zero_mul]
    calc ∑ i, ∑ j, (E i j - p i * q j) * g i j
        = ∑ i, ∑ j, (E i j - p i * q j) * g i j -
            ∑ i, ∑ j, (E i j - p i * q j) * ((τ + m) / 2) := by rw [hconst, sub_zero]
      _ = ∑ i, ∑ j, (E i j - p i * q j) * (g i j - (τ + m) / 2) := by
            simp only [← Finset.sum_sub_distrib, ← mul_sub]
  rw [hshift, protocolMismatch_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have habs : |g i j - (τ + m) / 2| ≤ (τ - m) / 2 := abs_le.mpr ⟨by linarith [hgm i j],
    by linarith [hgτ i j]⟩
  calc (E i j - p i * q j) * (g i j - (τ + m) / 2)
      ≤ |(E i j - p i * q j) * (g i j - (τ + m) / 2)| := le_abs_self _
    _ = |E i j - p i * q j| * |g i j - (τ + m) / 2| := abs_mul _ _
    _ ≤ |E i j - p i * q j| * ((τ - m) / 2) :=
        mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ = ((τ - m) / 2) * |E i j - p i * q j| := mul_comm _ _

/-- **Sharp potential-range repair of Theorem 1 (`main.tex:760-768`, `main.tex:1188-1212`)**:
if bounded measurable optimal potentials `(u₁, v₁)` for `p ⊗ q` and `(u₂, v₂)` for `E` have local
dual values lying in `[m, τ]`, then `|W̃_ε(μ, γ) - W_ε(μ, γ)| ≤ ((τ - m) / 2) σ`. -/
theorem approx_error_of_range_bound {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {B : ℝ≥0} (hc : Measurable c) (hcB : ∀ z, c z ≤ B)
    {ε : ℝ≥0} (hε : ε ≠ 0) {p : I → ℝ} {q : J → ℝ} {E : I → J → ℝ}
    (hp : IsSimplex p) (hq : IsSimplex q) (hE : IsCommProtocol E)
    (μ : I → Measure X) (γ : J → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ j, IsProbabilityMeasure (γ j)]
    {u₁ u₂ : X → ℝ} {v₁ v₂ : Y → ℝ}
    (hu₁ : IsBoundedMeasurable u₁) (hv₁ : IsBoundedMeasurable v₁)
    (hu₂ : IsBoundedMeasurable u₂) (hv₂ : IsBoundedMeasurable v₂)
    (hopt₁ : commDualObj c ε (storageProtocol p q) μ γ u₁ v₁ =
      surrogateEOT c ε (storageProtocol p q) μ γ)
    (hopt₂ : commDualObj c ε E μ γ u₂ v₂ = surrogateEOT c ε E μ γ)
    {m τ σ : ℝ} (hσ : protocolMismatch E p q ≤ σ)
    (h1m : ∀ i j, m ≤ TauCeti.entropicDualValue c ε (μ i) (γ j) u₁ v₁)
    (h1τ : ∀ i j, TauCeti.entropicDualValue c ε (μ i) (γ j) u₁ v₁ ≤ τ)
    (h2m : ∀ i j, m ≤ TauCeti.entropicDualValue c ε (μ i) (γ j) u₂ v₂)
    (h2τ : ∀ i j, TauCeti.entropicDualValue c ε (μ i) (γ j) u₂ v₂ ≤ τ) :
    |surrogateEOT c ε E μ γ - surrogateEOT c ε (storageProtocol p q) μ γ| ≤
      ((τ - m) / 2) * σ := by
  have hP := hp.isCommProtocol_storage hq
  have hbddE := bddAbove_commDualObj hc hcB hε hE μ γ
  have hbddP := bddAbove_commDualObj hc hcB hε hP μ γ
  have h2leP : commDualObj c ε (storageProtocol p q) μ γ u₂ v₂ ≤
      surrogateEOT c ε (storageProtocol p q) μ γ := by
    rw [surrogateEOT_eq_sSup]
    exact le_csSup hbddP ⟨u₂, v₂, hu₂, hv₂, rfl⟩
  have h1leE : commDualObj c ε E μ γ u₁ v₁ ≤ surrogateEOT c ε E μ γ := by
    rw [surrogateEOT_eq_sSup]
    exact le_csSup hbddE ⟨u₁, v₁, hu₁, hv₁, rfl⟩
  have hτm : 0 ≤ (τ - m) / 2 := by
    by_cases hI : Nonempty I
    · by_cases hJ : Nonempty J
      · obtain ⟨i₀⟩ := hI; obtain ⟨j₀⟩ := hJ
        linarith [h1m i₀ j₀, h1τ i₀ j₀]
      · exfalso
        have h0 : ∑ i : I, ∑ j : J, E i j = 0 := by
          simp [Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hJ)]
        linarith [hE.sum_eq_one]
    · exfalso
      have h0 : ∑ i : I, ∑ j : J, E i j = 0 := by
        simp [Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hI)]
      linarith [hE.sum_eq_one]
  rw [abs_le]
  constructor
  · have hdiff : surrogateEOT c ε (storageProtocol p q) μ γ - surrogateEOT c ε E μ γ ≤
        ∑ i, ∑ j, (p i * q j - E i j) * TauCeti.entropicDualValue c ε (μ i) (γ j) u₁ v₁ := by
      have hsub : commDualObj c ε (storageProtocol p q) μ γ u₁ v₁ -
          commDualObj c ε E μ γ u₁ v₁ =
          ∑ i, ∑ j, (p i * q j - E i j) * TauCeti.entropicDualValue c ε (μ i) (γ j) u₁ v₁ := by
        simp only [commDualObj_eq_sum, storageProtocol_apply, ← Finset.sum_sub_distrib, ← sub_mul]
      linarith
    have hbound := sum_sub_mul_le_half_range hE hp hq (g := fun i j ↦
      -TauCeti.entropicDualValue c ε (μ i) (γ j) u₁ v₁) (m := -τ) (τ := -m)
      (fun i j ↦ neg_le_neg (h1τ i j)) (fun i j ↦ neg_le_neg (h1m i j))
    have heq : ∑ i, ∑ j, (E i j - p i * q j) *
        (-TauCeti.entropicDualValue c ε (μ i) (γ j) u₁ v₁) =
        ∑ i, ∑ j, (p i * q j - E i j) * TauCeti.entropicDualValue c ε (μ i) (γ j) u₁ v₁ := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hmul : ((τ - m) / 2) * protocolMismatch E p q ≤ ((τ - m) / 2) * σ :=
      mul_le_mul_of_nonneg_left hσ hτm
    linarith [hdiff, hbound, heq, hmul]
  · have hdiff : surrogateEOT c ε E μ γ - surrogateEOT c ε (storageProtocol p q) μ γ ≤
        ∑ i, ∑ j, (E i j - p i * q j) * TauCeti.entropicDualValue c ε (μ i) (γ j) u₂ v₂ := by
      have hsub : commDualObj c ε E μ γ u₂ v₂ -
          commDualObj c ε (storageProtocol p q) μ γ u₂ v₂ =
          ∑ i, ∑ j, (E i j - p i * q j) * TauCeti.entropicDualValue c ε (μ i) (γ j) u₂ v₂ := by
        simp only [commDualObj_eq_sum, storageProtocol_apply, ← Finset.sum_sub_distrib, ← sub_mul]
      linarith
    have hbound := sum_sub_mul_le_half_range hE hp hq h2m h2τ
    have hmul : ((τ - m) / 2) * protocolMismatch E p q ≤ ((τ - m) / 2) * σ :=
      mul_le_mul_of_nonneg_left hσ hτm
    linarith [hdiff, hbound, hmul]

/-- When all local dual values at the two optimal potential pairs are nonnegative, the paper's
bound `|W̃_ε - W_ε| ≤ τ σ` (in fact `≤ (τ / 2) σ`) holds. -/
theorem approx_error_of_nonneg_local {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {B : ℝ≥0} (hc : Measurable c) (hcB : ∀ z, c z ≤ B)
    {ε : ℝ≥0} (hε : ε ≠ 0) {p : I → ℝ} {q : J → ℝ} {E : I → J → ℝ}
    (hp : IsSimplex p) (hq : IsSimplex q) (hE : IsCommProtocol E)
    (μ : I → Measure X) (γ : J → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ j, IsProbabilityMeasure (γ j)]
    {u₁ u₂ : X → ℝ} {v₁ v₂ : Y → ℝ}
    (hu₁ : IsBoundedMeasurable u₁) (hv₁ : IsBoundedMeasurable v₁)
    (hu₂ : IsBoundedMeasurable u₂) (hv₂ : IsBoundedMeasurable v₂)
    (hopt₁ : commDualObj c ε (storageProtocol p q) μ γ u₁ v₁ =
      surrogateEOT c ε (storageProtocol p q) μ γ)
    (hopt₂ : commDualObj c ε E μ γ u₂ v₂ = surrogateEOT c ε E μ γ)
    {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : protocolMismatch E p q ≤ σ)
    (h1nn : ∀ i j, 0 ≤ TauCeti.entropicDualValue c ε (μ i) (γ j) u₁ v₁)
    (h1τ : ∀ i j, TauCeti.entropicDualValue c ε (μ i) (γ j) u₁ v₁ ≤ τ)
    (h2nn : ∀ i j, 0 ≤ TauCeti.entropicDualValue c ε (μ i) (γ j) u₂ v₂)
    (h2τ : ∀ i j, TauCeti.entropicDualValue c ε (μ i) (γ j) u₂ v₂ ≤ τ) :
    |surrogateEOT c ε E μ γ - surrogateEOT c ε (storageProtocol p q) μ γ| ≤ τ * σ := by
  have h := approx_error_of_range_bound hc hcB hε hp hq hE μ γ hu₁ hv₁ hu₂ hv₂
    hopt₁ hopt₂ hσ h1nn h1τ h2nn h2τ
  have hσ0 : 0 ≤ σ := (protocolMismatch_nonneg E p q).trans hσ
  nlinarith

end Papers.arxiv_2301_12065
