module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Botao Hao, Rahul Jain, Tor Lattimore,
   Benjamin Van Roy, Zheng Wen, "Leveraging Demonstrations to Improve Online Learning: Quality
   Matters", arXiv:2302.03319 (v1), https://arxiv.org/abs/2302.03319. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03319.RegretDecomposition
public import Papers.arxiv_2302_03319.InformedTSModel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# General Information-Theoretic Regret Bounds for Informed Thompson Sampling

Formalizes Section 4.2 (`theory.tex`, Lemmas 4.2–4.3 and Theorem 4.4) of Botao Hao, Rahul Jain,
Tor Lattimore, Benjamin Van Roy, and Zheng Wen, *"Leveraging Demonstrations to Improve Online
Learning: Quality Matters"* (`arXiv:2302.03319v1`) with explicit Case-1 regime and nonemptiness
guards documented in `Papers/arxiv-2302.03319/README.md`.

## Main declarations

- `Papers.«arxiv-2302.03319».informativeSet_in_regret_le`: Lemma 4.2 (`lemma:decomp1`).
- `Papers.«arxiv-2302.03319».informativeSet_out_regret_le_of_ae_range_le`,
  `Papers.«arxiv-2302.03319».informativeSet_out_regret_le_of_sq_range_le`, and
  `Papers.«arxiv-2302.03319».informativeSet_out_regret_le_of_gaussian`: Lemma 4.3 (`lemma:decomp2`).
- `Papers.«arxiv-2302.03319».bayesianRegret_eq_sum_in_add_out`: regret decomposition
  (`eqn:regret_decom`).
- `Papers.«arxiv-2302.03319».bayesianRegret_ts_le_of_informativeSet`,
  `Papers.«arxiv-2302.03319».bayesianRegret_ts_gaussian_le_of_informativeSet`, and
  `Papers.«arxiv-2302.03319».bayesianRegret_ts_prior_free_le`: Theorem 4.4 (`thm:main_general`)
  and the prior-free special case $\mathcal{U} = \mathcal{A}$ (`theory.tex`, lines 90–92).
-/

public section

namespace Papers.arxiv_2302_03319

open scoped BigOperators ENNReal NNReal Real
open MeasureTheory ProbabilityTheory InformationTheory

section Helpers

private abbrev JointTuple (d : ℕ) (A : Type*) := EuclideanSpace ℝ (Fin d) × A × A × ℝ
private abbrev BaseTuple (d : ℕ) (A : Type*) := EuclideanSpace ℝ (Fin d) × A × A
private abbrev HistTuple (D0 A : Type*) (k : ℕ) := D0 × (Fin k → A × ℝ)

private lemma integrable_of_nonneg_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ)
    (h0 : ∀ ω, 0 ≤ f ω) (hC : ∀ ω, f ω ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (h0 ω)]; exact hC ω)

private lemma integrable_finset_sum_b {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_b {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_b s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_kernel_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SFinite μ] {κ : Kernel α β} [IsSFiniteKernel κ]
    {f : α × β → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f (μ ⊗ₘ κ)) :
    Integrable (fun a ↦ ∫ b, f (a, b) ∂(κ a)) μ := by
  have hm : StronglyMeasurable (Function.uncurry (fun a b ↦ f (a, b))) :=
    hf_meas.stronglyMeasurable
  refine ⟨hm.integral_kernel_prod_right.aestronglyMeasurable, ?_⟩
  have hle : ∫⁻ a, ‖∫ b, f (a, b) ∂(κ a)‖ₑ ∂μ ≤ ∫⁻ a, ∫⁻ b, ‖f (a, b)‖ₑ ∂(κ a) ∂μ :=
    lintegral_mono fun a ↦ eNorm_integral_le_lintegral_eNorm _
  rw [← Measure.lintegral_compProd hf_meas.eNorm] at hle; exact lt_of_le_of_lt hle hf_int.2

private lemma integrable_abs_le_const_mul {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω}
    {g : Ω → α} (hg : Measurable g) {f : α → ℝ} (hf : Measurable f)
    {n : Ω → ℝ} (hn : Integrable n μ) (C : ℝ) (hb : ∀ ω, |f (g ω)| ≤ C * n ω) :
    Integrable (fun ω ↦ f (g ω)) μ :=
  (hn.const_mul C).mono' (hf.comp hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω)

private lemma sum_compl_indicator_eq {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (w : α → ℝ) :
    (∑ a : α, ({b : α | b ∉ U}).indicator (fun _ ↦ (1 : ℝ)) a * w a) =
      ∑ a ∈ Finset.univ \ U, w a := by
  calc (∑ a : α, ({b : α | b ∉ U}).indicator (fun _ ↦ (1 : ℝ)) a * w a)
      = ∑ a : α, if a ∈ Finset.univ \ U then w a else 0 :=
        Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ U <;> simp [ha]
    _ = ∑ a ∈ Finset.univ \ U, w a := by
        rw [← Finset.sum_filter]; congr 1; ext a; simp

private lemma measurable_arm_pair {A : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {d : ℕ} (armVec : A → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × A ↦ actionMeanReward armVec p.1 p.2) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × A ↦ actionMeanReward armVec p.1 p.2) =
      fun p ↦ ∑ a : A, if p.2 = a then actionMeanReward armVec p.1 a else 0 by ext p; simp]
  exact Finset.measurable_sum Finset.univ fun a _ ↦
    Measurable.ite (measurable_snd (measurableSet_singleton a))
      ((continuous_const.inner continuous_id).measurable.comp measurable_fst) measurable_const

private lemma abs_arm_le {A : Type*} [Fintype A] {d : ℕ}
    (armVec : A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (a : A) :
    |actionMeanReward armVec θ a| ≤ (∑ b : A, ‖armVec b‖) * ‖θ‖ := by
  rw [actionMeanReward_def]
  exact (abs_real_inner_le_norm (armVec a) θ).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun b _ ↦ norm_nonneg (armVec b)) (Finset.mem_univ a)) (norm_nonneg θ))

private lemma continuous_finset_sup'_apply {A α : Type*} [Fintype A] [Nonempty A]
    [TopologicalSpace α] (f : A → α → ℝ) (hf : ∀ a, Continuous (f a)) :
    Continuous (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun a ↦ f a x)) := by
  classical
  have h : ∀ (s : Finset A) (hs : s.Nonempty), Continuous (fun x ↦ s.sup' hs (fun a ↦ f a x)) := by
    intro s hs; induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hf a
    | @cons a s ha hs ih =>
      rw [show (fun x ↦ (s.cons a ha).sup' ⟨a, Finset.mem_cons_self a s⟩ (fun b ↦ f b x)) =
          fun x ↦ max (f a x) (s.sup' hs (fun b ↦ f b x)) by
          ext x; exact Finset.sup'_cons hs (fun b ↦ f b x)]
      exact (hf a).max ih
  exact h Finset.univ Finset.univ_nonempty

private lemma continuous_finset_inf'_apply {A α : Type*} [Fintype A] [Nonempty A]
    [TopologicalSpace α] (f : A → α → ℝ) (hf : ∀ a, Continuous (f a)) :
    Continuous (fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun a ↦ f a x)) := by
  classical
  have h : ∀ (s : Finset A) (hs : s.Nonempty), Continuous (fun x ↦ s.inf' hs (fun a ↦ f a x)) := by
    intro s hs; induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hf a
    | @cons a s ha hs ih =>
      rw [show (fun x ↦ (s.cons a ha).inf' ⟨a, Finset.mem_cons_self a s⟩ (fun b ↦ f b x)) =
          fun x ↦ min (f a x) (s.inf' hs (fun b ↦ f b x)) by
          ext x; exact Finset.inf'_cons hs (fun b ↦ f b x)]
      exact (hf a).min ih
  exact h Finset.univ Finset.univ_nonempty

private noncomputable def armMaxReward {A : Type*} [Fintype A] [Nonempty A] {d : ℕ}
    (armVec : A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun b ↦ actionMeanReward armVec θ b)

private noncomputable def armNegMinReward {A : Type*} [Fintype A] [Nonempty A] {d : ℕ}
    (armVec : A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(Finset.univ.inf' Finset.univ_nonempty (fun b ↦ actionMeanReward armVec θ b))

private lemma continuous_armMaxReward {A : Type*} [Fintype A] [Nonempty A] {d : ℕ}
    (armVec : A → EuclideanSpace ℝ (Fin d)) : Continuous (armMaxReward armVec) :=
  continuous_finset_sup'_apply _ fun _ ↦ continuous_const.inner continuous_id

private lemma continuous_armNegMinReward {A : Type*} [Fintype A] [Nonempty A] {d : ℕ}
    (armVec : A → EuclideanSpace ℝ (Fin d)) : Continuous (armNegMinReward armVec) :=
  (continuous_finset_inf'_apply _ fun _ ↦ continuous_const.inner continuous_id).neg

private lemma abs_armMaxReward_le {A : Type*} [Fintype A] [Nonempty A] {d : ℕ}
    (armVec : A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    |armMaxReward armVec θ| ≤ (∑ b : A, ‖armVec b‖) * ‖θ‖ := by
  obtain ⟨a₀, _, ha₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun b ↦ actionMeanReward armVec θ b)
  dsimp only [armMaxReward]; rw [ha₀]; exact abs_arm_le armVec θ a₀

private lemma abs_armNegMinReward_le {A : Type*} [Fintype A] [Nonempty A] {d : ℕ}
    (armVec : A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    |armNegMinReward armVec θ| ≤ (∑ b : A, ‖armVec b‖) * ‖θ‖ := by
  obtain ⟨a₀, _, ha₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun b ↦ actionMeanReward armVec θ b)
  dsimp only [armNegMinReward]; rw [ha₀, abs_neg]; exact abs_arm_le armVec θ a₀

private lemma postProb_mul_postCondMean_eq {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] {d : ℕ} (μ : Measure (JointTuple d A)) [IsFiniteMeasure μ]
    (armVec : A → EuclideanSpace ℝ (Fin d)) (a : A) :
    postProb μ a * postCondMean μ armVec a =
      ∫ p, ({q : JointTuple d A | q.2.1 = a}).indicator
        (fun q ↦ actionMeanReward armVec q.1 a) p ∂μ := by
  have hS : MeasurableSet {q : JointTuple d A | q.2.1 = a} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton a)
  rw [integral_indicator hS, postCondMean_def]
  rcases eq_or_lt_of_le (postProb_nonneg μ a) with h0 | hpos
  · rw [← h0, ite_eq_right (lt_irrefl _), zero_mul]
    have hμ0 : μ {q | q.2.1 = a} = 0 := by
      rw [postProb_def, Measure.real_def] at h0
      have h0' := h0.symm
      rw [ENNReal.toReal_eq_zero_iff] at h0'
      exact h0'.resolve_right (measure_ne_top μ _)
    rw [Measure.restrict_eq_zero.mpr hμ0, integral_zero_measure]
  · rw [ite_eq_left hpos, mul_div_cancel₀ _ hpos.ne']

private lemma postJoint_not_mem_measureReal {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {d : ℕ} (μ : Measure (JointTuple d A))
    [IsFiniteMeasure μ] (S : Finset A) :
    μ.real {q | q.2.1 ∉ S} = ∑ a ∈ Finset.univ \ S, μ.real {q | q.2.1 = a} := by
  have hdisj : ((Finset.univ : Finset A) : Set A).PairwiseDisjoint
      (fun a ↦ {q : JointTuple d A | q.2.1 = a}) := fun a _ b _ hab ↦ by
    rw [Function.onFun, Set.disjoint_left]; rintro q h1 h2; exact hab (h1.symm.trans h2)
  have hunion : {q : JointTuple d A | q.2.1 ∉ S} =
      ⋃ a ∈ Finset.univ \ S, {q : JointTuple d A | q.2.1 = a} := by ext q; simp
  rw [hunion, measureReal_biUnion_finset
    (fun a _ b _ hab ↦ hdisj (Finset.mem_univ a) (Finset.mem_univ b) hab)
    (fun a _ ↦ (measurable_fst.comp measurable_snd) (measurableSet_singleton a))]

private lemma sum_integral_mul_le_sqrt {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) (X Y : ι → Ω → ℝ)
    (hX2 : ∀ i ∈ s, Integrable (fun ω ↦ (X i ω) ^ 2) P)
    (hY2 : ∀ i ∈ s, Integrable (fun ω ↦ (Y i ω) ^ 2) P)
    (hXY : ∀ i ∈ s, Integrable (fun ω ↦ X i ω * Y i ω) P) :
    ∑ i ∈ s, ∫ ω, X i ω * Y i ω ∂P ≤
      Real.sqrt ((∑ i ∈ s, ∫ ω, (X i ω) ^ 2 ∂P) * (∑ i ∈ s, ∫ ω, (Y i ω) ^ 2 ∂P)) := by
  set A := ∑ i ∈ s, ∫ ω, (X i ω) ^ 2 ∂P; set B := ∑ i ∈ s, ∫ ω, (Y i ω) ^ 2 ∂P
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (X i ω)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (Y i ω)
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (X i ω))).mp hA_eq.symm
    have hl : ∑ i ∈ s, ∫ ω, X i ω * Y i ω ∂P = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hae := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (X i ω)) (hX2 i hi)).mp
        (h0 i hi)
      rw [integral_congr_ae (show (fun ω ↦ X i ω * Y i ω) =ᵐ[P] fun _ ↦ (0 : ℝ) from by
          filter_upwards [hae] with ω hω
          simp only [Pi.zero_apply, sq_eq_zero_iff] at hω
          simp [hω]),
        integral_zero]
    rw [hl]; exact Real.sqrt_nonneg _
  · rcases eq_or_lt_of_le hB0 with hB_eq | hB_pos
    · have h0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (Y i ω))).mp hB_eq.symm
      have hl : ∑ i ∈ s, ∫ ω, X i ω * Y i ω ∂P = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have hae := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (Y i ω)) (hY2 i hi)).mp
          (h0 i hi)
        rw [integral_congr_ae (show (fun ω ↦ X i ω * Y i ω) =ᵐ[P] fun _ ↦ (0 : ℝ) from by
            filter_upwards [hae] with ω hω
            simp only [Pi.zero_apply, sq_eq_zero_iff] at hω
            simp [hω]),
          integral_zero]
      rw [hl]; exact Real.sqrt_nonneg _
    · set α := Real.sqrt (B / A)
      have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
      have hα_sq : α ^ 2 = B / A := Real.sq_sqrt (div_nonneg hB0 hA0)
      have hpt : ∀ i ∈ s, ∀ ω,
          X i ω * Y i ω ≤ (α / 2) * (X i ω) ^ 2 + (1 / (2 * α)) * (Y i ω) ^ 2 := fun i _ ω ↦ by
        have hsq : 0 ≤ (α * X i ω - Y i ω) ^ 2 := sq_nonneg _
        have hmul : 2 * α * (X i ω * Y i ω) ≤ α ^ 2 * (X i ω) ^ 2 + (Y i ω) ^ 2 := by nlinarith
        have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * α)
        have h1 : 2 * α * (X i ω * Y i ω) / (2 * α) = X i ω * Y i ω := by field_simp [hα_pos.ne']
        have h2 : (α ^ 2 * (X i ω) ^ 2 + (Y i ω) ^ 2) / (2 * α) =
            (α / 2) * (X i ω) ^ 2 + (1 / (2 * α)) * (Y i ω) ^ 2 := by field_simp [hα_pos.ne']
        linarith
      have hsum_rhs : ∑ i ∈ s, ∫ ω, ((α / 2) * (X i ω) ^ 2 + (1 / (2 * α)) * (Y i ω) ^ 2) ∂P =
          (α / 2) * A + (1 / (2 * α)) * B := by
        calc ∑ i ∈ s, ∫ ω, ((α / 2) * (X i ω) ^ 2 + (1 / (2 * α)) * (Y i ω) ^ 2) ∂P
            = ∑ i ∈ s, ((α / 2) * ∫ ω, (X i ω) ^ 2 ∂P + (1 / (2 * α)) * ∫ ω, (Y i ω) ^ 2 ∂P) :=
              Finset.sum_congr rfl fun i hi ↦ by
                rw [integral_add ((hX2 i hi).const_mul _) ((hY2 i hi).const_mul _),
                  integral_const_mul, integral_const_mul]
          _ = (α / 2) * A + (1 / (2 * α)) * B := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hsum_le : ∑ i ∈ s, ∫ ω, X i ω * Y i ω ∂P ≤ (α / 2) * A + (1 / (2 * α)) * B :=
        (Finset.sum_le_sum fun i hi ↦ integral_mono (hXY i hi)
          (((hX2 i hi).const_mul _).add ((hY2 i hi).const_mul _)) (hpt i hi)).trans_eq hsum_rhs
      have hid : (α / 2) * A + (1 / (2 * α)) * B = Real.sqrt (A * B) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (α / 2) * A + (1 / (2 * α)) * B)]
        congr 1; calc ((α / 2) * A + (1 / (2 * α)) * B) ^ 2
            = (α ^ 2 * A ^ 2 + 2 * A * B + B ^ 2 / α ^ 2) / 4 := by field_simp [hα_pos.ne']; ring
          _ = A * B := by rw [hα_sq]; field_simp [hA_pos.ne', hB_pos.ne']; ring
      exact hsum_le.trans (le_of_eq hid)

section BanditHelpers

variable {Ω D0 A : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [MeasurableSpace D0] [StandardBorelSpace D0] [Nonempty D0]
  [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [StandardBorelSpace A] {d T : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {armVec : A → EuclideanSpace ℝ (Fin d)}

private noncomputable def ThompsonSamplingBandit.jointTuple
    (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T) (ω : Ω) : JointTuple d A :=
  (B.θ ω, B.optimalArm ω, B.act t ω, B.rew t ω)

private lemma ThompsonSamplingBandit.measurable_jointTuple
    (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T) : Measurable (B.jointTuple t) :=
  B.hθ_meas.prodMk (B.hopt_meas.prodMk ((B.hact_meas t).prodMk (B.hrew_meas t)))

private lemma postJoint_eq_condDistrib (B : ThompsonSamplingBandit Ω D0 A T P armVec)
    (t : Fin T) (h : HistTuple D0 A t.val) :
    B.postJoint t h = condDistrib (B.jointTuple t) (B.history t) P h :=
  B.postJoint_def t h

private lemma isProbabilityMeasure_postJoint (B : ThompsonSamplingBandit Ω D0 A T P armVec)
    (t : Fin T) (h : HistTuple D0 A t.val) : IsProbabilityMeasure (B.postJoint t h) := by
  rw [B.postJoint_def]; infer_instance

private lemma isProbabilityMeasure_postBase (B : ThompsonSamplingBandit Ω D0 A T P armVec)
    (t : Fin T) (h : HistTuple D0 A t.val) : IsProbabilityMeasure (B.postBase t h) := by
  rw [B.postBase_def]; infer_instance

private lemma history_fst (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T) (ω : Ω) :
    (B.history t ω).1 = B.D₀ ω := by
  rw [B.history_def, historyWithOffline_def]

private lemma compProd_history_postJoint (B : ThompsonSamplingBandit Ω D0 A T P armVec)
    (t : Fin T) :
    P.map (fun ω ↦ (B.history t ω, B.jointTuple t ω)) =
      (P.map (B.history t)) ⊗ₘ condDistrib (B.jointTuple t) (B.history t) P :=
  (compProd_map_condDistrib (B.measurable_history t).aemeasurable
    (B.measurable_jointTuple t).aemeasurable).symm

private lemma ae_postJoint_integrable_norm (B : ThompsonSamplingBandit Ω D0 A T P armVec)
    (t : Fin T) :
    ∀ᵐ h ∂(P.map (B.history t)), Integrable (fun p : JointTuple d A ↦ ‖p.1‖) (B.postJoint t h) := by
  have hf : Integrable (fun z : HistTuple D0 A t.val × JointTuple d A ↦ ‖z.2.1‖)
      (P.map fun ω ↦ (B.history t ω, B.jointTuple t ω)) :=
    (integrable_map_measure
      (continuous_norm.measurable.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable
      ((B.measurable_history t).prodMk (B.measurable_jointTuple t)).aemeasurable).mpr B.hθ_int
  filter_upwards [hf.condDistrib_ae_map (B.measurable_history t).aemeasurable
    (B.measurable_jointTuple t).aemeasurable] with h hh
  rw [B.postJoint_def]; exact hh

private lemma measurable_postProb_mul_postDelta (B : ThompsonSamplingBandit Ω D0 A T P armVec)
    (t : Fin T) (a : A) :
    Measurable (fun h ↦ postProb (B.postJoint t h) a * postDelta (B.postJoint t h) armVec a) := by
  have hS : MeasurableSet {q : JointTuple d A | q.2.1 = a} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton a)
  rw [show (fun h ↦ postProb (B.postJoint t h) a * postDelta (B.postJoint t h) armVec a) =
      fun h ↦ (∫ p, ({q : JointTuple d A | q.2.1 = a}).indicator
          (fun q ↦ actionMeanReward armVec q.1 a) p ∂(B.postJoint t h)) -
        ((B.postJoint t h).real {q | q.2.1 = a}) *
          (∫ p, actionMeanReward armVec p.1 a ∂(B.postJoint t h)) by
      ext h
      have := isProbabilityMeasure_postJoint B t h
      rw [postDelta_def, mul_sub, postProb_mul_postCondMean_eq, postProb_def, postMean_def]]
  simp_rw [B.postJoint_def]
  have hm : Measurable (fun p : JointTuple d A ↦ actionMeanReward armVec p.1 a) :=
    (continuous_const.inner continuous_id).measurable.comp measurable_fst
  have hsm1 : StronglyMeasurable
      (fun z : HistTuple D0 A t.val × JointTuple d A ↦
        ({q : JointTuple d A | q.2.1 = a}).indicator
          (fun q ↦ actionMeanReward armVec q.1 a) z.2) :=
    ((hm.indicator hS).comp measurable_snd).stronglyMeasurable
  have hsm2 : StronglyMeasurable
      (fun z : HistTuple D0 A t.val × JointTuple d A ↦ actionMeanReward armVec z.2.1 a) :=
    (hm.comp measurable_snd).stronglyMeasurable
  exact (hsm1.integral_kernel_prod_right'.measurable).sub
    (((Kernel.measurable_coe _ hS).ennreal_toReal).mul
      (hsm2.integral_kernel_prod_right'.measurable))

private lemma integrable_postProb_mul_postDelta (B : ThompsonSamplingBandit Ω D0 A T P armVec)
    (t : Fin T) (a : A) :
    Integrable (fun ω ↦ postProb (B.postJoint t (B.history t ω)) a *
      postDelta (B.postJoint t (B.history t ω)) armVec a) P := by
  let C : ℝ := 2 * (∑ b : A, ‖armVec b‖)
  let dom : HistTuple D0 A t.val × JointTuple d A → ℝ := fun z ↦ C * ‖z.2.1‖
  have hdom_meas : Measurable dom :=
    measurable_const.mul (continuous_norm.measurable.comp (measurable_fst.comp measurable_snd))
  have hdom_int :
      Integrable dom ((P.map (B.history t)) ⊗ₘ condDistrib (B.jointTuple t) (B.history t) P) := by
    rw [← compProd_history_postJoint B t]
    exact (integrable_map_measure hdom_meas.aestronglyMeasurable
      ((B.measurable_history t).prodMk (B.measurable_jointTuple t)).aemeasurable).mpr
      (B.hθ_int.const_mul C)
  refine (integrable_map_measure (measurable_postProb_mul_postDelta B t a).aestronglyMeasurable
    (B.measurable_history t).aemeasurable).mp ?_
  refine Integrable.mono' (integrable_kernel_integral hdom_meas hdom_int)
    (measurable_postProb_mul_postDelta B t a).aestronglyMeasurable ?_
  filter_upwards [ae_postJoint_integrable_norm B t] with h hnorm_h
  have := isProbabilityMeasure_postJoint B t h
  have hS : MeasurableSet {q : JointTuple d A | q.2.1 = a} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton a)
  have hm : Measurable (fun p : JointTuple d A ↦ actionMeanReward armVec p.1 a) :=
    (continuous_const.inner continuous_id).measurable.comp measurable_fst
  have h1 : ‖∫ p, ({q : JointTuple d A | q.2.1 = a}).indicator
      (fun q ↦ actionMeanReward armVec q.1 a) p ∂(B.postJoint t h)‖ ≤
      ∫ p, (∑ b : A, ‖armVec b‖) * ‖p.1‖ ∂(B.postJoint t h) :=
    (norm_integral_le_integral_norm _).trans (integral_mono
      (integrable_abs_le_const_mul measurable_id (hm.indicator hS) hnorm_h _ fun p ↦ by
        dsimp only [id_eq]
        by_cases hp : p ∈ {q : JointTuple d A | q.2.1 = a}
        · simp only [Set.indicator_of_mem hp]; exact abs_arm_le armVec p.1 a
        · simp only [Set.indicator_of_notMem hp, abs_zero]; positivity).norm
      (hnorm_h.const_mul _) fun p ↦ by
        rw [Real.norm_eq_abs]
        by_cases hp : p ∈ {q : JointTuple d A | q.2.1 = a}
        · simp only [Set.indicator_of_mem hp]; exact abs_arm_le armVec p.1 a
        · simp only [Set.indicator_of_notMem hp, abs_zero]; positivity)
  have h2 : ‖∫ p, actionMeanReward armVec p.1 a ∂(B.postJoint t h)‖ ≤
      ∫ p, (∑ b : A, ‖armVec b‖) * ‖p.1‖ ∂(B.postJoint t h) :=
    (norm_integral_le_integral_norm _).trans (integral_mono
      (integrable_abs_le_const_mul measurable_id hm hnorm_h _ fun p ↦ by
        dsimp only [id_eq]; exact abs_arm_le armVec p.1 a).norm
      (hnorm_h.const_mul _) fun p ↦ by rw [Real.norm_eq_abs]; exact abs_arm_le armVec p.1 a)
  have hp_le1 : (B.postJoint t h).real {q | q.2.1 = a} ≤ 1 := by
    have hm' := measureReal_mono (μ := B.postJoint t h)
      (Set.subset_univ ({q : JointTuple d A | q.2.1 = a}))
    rwa [probReal_univ] at hm'
  rw [postDelta_def, mul_sub, postProb_mul_postCondMean_eq, postProb_def, postMean_def]
  calc ‖(∫ p, ({q : JointTuple d A | q.2.1 = a}).indicator
          (fun q ↦ actionMeanReward armVec q.1 a) p ∂(B.postJoint t h)) -
        (B.postJoint t h).real {q | q.2.1 = a} *
          ∫ p, actionMeanReward armVec p.1 a ∂(B.postJoint t h)‖
      ≤ ‖∫ p, ({q : JointTuple d A | q.2.1 = a}).indicator
          (fun q ↦ actionMeanReward armVec q.1 a) p ∂(B.postJoint t h)‖ +
        ‖(B.postJoint t h).real {q | q.2.1 = a} *
          ∫ p, actionMeanReward armVec p.1 a ∂(B.postJoint t h)‖ := norm_sub_le _ _
    _ ≤ (∫ p, (∑ b : A, ‖armVec b‖) * ‖p.1‖ ∂(B.postJoint t h)) +
        1 * (∫ p, (∑ b : A, ‖armVec b‖) * ‖p.1‖ ∂(B.postJoint t h)) := by
      rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg]; gcongr
    _ = ∫ p, dom (h, p) ∂(B.postJoint t h) := by
      dsimp only [dom, C]
      rw [integral_const_mul, integral_const_mul]; ring
    _ = ∫ p, dom (h, p) ∂(condDistrib (B.jointTuple t) (B.history t) P h) := by
      rw [postJoint_eq_condDistrib]

private lemma integrable_subset_regret (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T)
    (Sfn : D0 → Finset A) (hS_meas : ∀ a : A, MeasurableSet {d : D0 | a ∈ Sfn d}) :
    Integrable (fun ω ↦ ∑ a ∈ Sfn (B.D₀ ω),
      postProb (B.postJoint t (B.history t ω)) a *
        postDelta (B.postJoint t (B.history t ω)) armVec a) P := by
  classical
  rw [show (fun ω ↦ ∑ a ∈ Sfn (B.D₀ ω), postProb (B.postJoint t (B.history t ω)) a *
        postDelta (B.postJoint t (B.history t ω)) armVec a) =
      fun ω ↦ ∑ a : A, ({ω' | a ∈ Sfn (B.D₀ ω')}).indicator
        (fun ω' ↦ postProb (B.postJoint t (B.history t ω')) a *
          postDelta (B.postJoint t (B.history t ω')) armVec a) ω by
      ext ω
      calc ∑ a ∈ Sfn (B.D₀ ω), postProb (B.postJoint t (B.history t ω)) a *
            postDelta (B.postJoint t (B.history t ω)) armVec a
          = ∑ a : A, if a ∈ Sfn (B.D₀ ω) then
              postProb (B.postJoint t (B.history t ω)) a *
                postDelta (B.postJoint t (B.history t ω)) armVec a
            else 0 := by
              rw [← Finset.sum_filter]; congr 1; ext a; simp
        _ = ∑ a : A, ({ω' | a ∈ Sfn (B.D₀ ω')}).indicator
              (fun ω' ↦ postProb (B.postJoint t (B.history t ω')) a *
                postDelta (B.postJoint t (B.history t ω')) armVec a) ω :=
            Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ Sfn (B.D₀ ω) <;> simp [ha]]
  exact integrable_finset_sum_b Finset.univ fun a _ ↦
    (integrable_postProb_mul_postDelta B t a).indicator (B.hD₀_meas (hS_meas a))

end BanditHelpers

end Helpers

section InSetRegretBound

/-- **Lemma 4.2** (`theory.tex`, `lemma:decomp1`, and `appendix.tex`, Section B): cumulative
Bayesian regret inside a $(1 - \varepsilon)$-informative action subset $\mathcal{U}(D_0)$ is
bounded by $\sqrt{2 (v_\theta + v_\eta) T \mathbb{E}[|\mathcal{U}|] (\log \mathbb{E}[|\mathcal{U}|]
+ \varepsilon \log(|\mathcal{A}|/\varepsilon) + \varepsilon)}$. -/
theorem informativeSet_in_regret_le {Ω D0 A : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace D0] [StandardBorelSpace D0] [Nonempty D0]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [StandardBorelSpace A] {d T : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {armVec : A → EuclideanSpace ℝ (Fin d)}
    (B : ThompsonSamplingBandit Ω D0 A T P armVec)
    (Ufn : D0 → Finset A) (hU_meas : ∀ a : A, MeasurableSet {d : D0 | a ∈ Ufn d})
    (hU_nonempty : ∀ d : D0, 1 ≤ (Ufn d).card)
    {ε : ℝ} (hinfo : IsInformativeSet (fun ω ↦ Ufn (B.D₀ ω)) B.optimalArm P ε) :
    ∑ t : Fin T, ∫ ω, (∑ a ∈ Ufn (B.D₀ ω),
      postProb (B.postJoint t (B.history t ω)) a *
        postDelta (B.postJoint t (B.history t ω)) armVec a) ∂P ≤
      Real.sqrt (2 * (B.totalVarProxy : ℝ) * (T : ℝ) *
        (∫ ω, ((Ufn (B.D₀ ω)).card : ℝ) ∂P) *
        (Real.log (∫ ω, ((Ufn (B.D₀ ω)).card : ℝ) ∂P) +
          ε * Real.log ((Fintype.card A : ℝ) / ε) + ε)) := by
  classical
  have hU_card_meas_d : Measurable (fun d : D0 ↦ ((Ufn d).card : ℝ)) := by
    rw [show (fun d : D0 ↦ ((Ufn d).card : ℝ)) =
        fun d ↦ ∑ a : A, ({d' : D0 | a ∈ Ufn d'}).indicator (fun _ ↦ (1 : ℝ)) d by
        funext d
        have hf : (Ufn d).card = (Finset.univ.filter (fun a : A ↦ a ∈ Ufn d)).card := by
          congr 1; ext a; simp
        rw [hf, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ Ufn d <;> simp [ha]]
    exact Finset.measurable_sum Finset.univ fun a _ ↦ measurable_const.indicator (hU_meas a)
  have hU_card_int : Integrable (fun ω ↦ ((Ufn (B.D₀ ω)).card : ℝ)) P :=
    integrable_of_nonneg_le (hU_card_meas_d.comp B.hD₀_meas) (Fintype.card A : ℝ)
      (fun _ ↦ Nat.cast_nonneg _) (fun ω ↦ Nat.cast_le.mpr (Finset.card_le_univ _))
  let X : Fin T → Ω → ℝ := fun _ ω ↦
    Real.sqrt (2 * (B.totalVarProxy : ℝ) * ((Ufn (B.D₀ ω)).card : ℝ))
  let Y : Fin T → Ω → ℝ := fun t ω ↦
    Real.sqrt ((sampleCondMutualInfo B.optimalArm (B.obs t) (B.history t) P (B.history t ω)).toReal)
  have hv_nn : 0 ≤ (B.totalVarProxy : ℝ) := NNReal.coe_nonneg _
  have hX2_eq : ∀ t : Fin T, (fun ω ↦ (X t ω) ^ 2) =
      fun ω ↦ 2 * (B.totalVarProxy : ℝ) * ((Ufn (B.D₀ ω)).card : ℝ) := fun _ ↦ by
    ext ω; exact Real.sq_sqrt (by positivity)
  have hX2_int : ∀ t ∈ (Finset.univ : Finset (Fin T)), Integrable (fun ω ↦ (X t ω) ^ 2) P :=
    fun t _ ↦ by rw [hX2_eq t]; exact hU_card_int.const_mul _
  have hY2_eq : ∀ t : Fin T, (fun ω ↦ (Y t ω) ^ 2) =
      fun ω ↦ (sampleCondMutualInfo B.optimalArm (B.obs t) (B.history t) P
        (B.history t ω)).toReal := fun _ ↦ by ext ω; exact Real.sq_sqrt ENNReal.toReal_nonneg
  have hY2_int : ∀ t ∈ (Finset.univ : Finset (Fin T)), Integrable (fun ω ↦ (Y t ω) ^ 2) P := by
    intro t _
    have hm_y : Measurable (fun h : HistTuple D0 A t.val ↦
        (sampleCondMutualInfo B.optimalArm (B.obs t) (B.history t) P h).toReal) :=
      measurable_sampleCondMutualInfo.ennreal_toReal
    rw [hY2_eq t]
    refine (integrable_map_measure hm_y.aestronglyMeasurable
      (B.measurable_history t).aemeasurable).mp ?_
    refine Integrable.of_bound hm_y.aestronglyMeasurable (Real.log (Fintype.card A : ℝ)) ?_
    filter_upwards [sampleCondMutualInfo_comm_ae B.hopt_meas.aemeasurable
      (B.measurable_obs t).aemeasurable (B.measurable_history t).aemeasurable] with h hh
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, hh]
    exact ENNReal.toReal_le_of_le_ofReal (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
      (sampleCondMutualInfo_le_log_card (B.obs t) B.optimalArm (B.history t) P h)
  have hXY_int : ∀ t ∈ (Finset.univ : Finset (Fin T)), Integrable (fun ω ↦ X t ω * Y t ω) P := by
    intro t _
    refine Integrable.mono' (((hX2_int t (Finset.mem_univ t)).const_mul (1 / 2 : ℝ)).add
        ((hY2_int t (Finset.mem_univ t)).const_mul (1 / 2 : ℝ)))
      (((Real.continuous_sqrt.measurable.comp
          (measurable_const.mul (hU_card_meas_d.comp B.hD₀_meas))).mul
        (Real.continuous_sqrt.measurable.comp
          ((measurable_sampleCondMutualInfo.ennreal_toReal).comp
            (B.measurable_history t)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    change X t ω * Y t ω ≤ 1 / 2 * (X t ω) ^ 2 + 1 / 2 * (Y t ω) ^ 2
    have hsq : 0 ≤ (X t ω - Y t ω) ^ 2 := sq_nonneg _; nlinarith
  have hir_all : ∀ t : Fin T, ∀ᵐ ω ∂P,
      ∑ a ∈ Ufn (B.D₀ ω), postProb (B.postJoint t (B.history t ω)) a *
        postDelta (B.postJoint t (B.history t ω)) armVec a ≤ X t ω * Y t ω := fun t ↦ by
    have hall_S := ae_all_iff.mpr fun S : Finset A ↦ subset_info_ratio_bound_of_ts B t S
    filter_upwards [ae_of_ae_map (B.measurable_history t).aemeasurable hall_S] with ω hω
    have hsqrt_le : Real.sqrt
        ((∑ a ∈ Ufn (B.D₀ ω), postProb (B.postJoint t (B.history t ω)) a *
          postDelta (B.postJoint t (B.history t ω)) armVec a) ^ 2) ≤ X t ω * Y t ω :=
      (Real.sqrt_le_sqrt (hω (Ufn (B.D₀ ω)))).trans (le_of_eq (Real.sqrt_mul (by positivity) _))
    exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le hsqrt_le)
  have hstep1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦
    integral_mono_ae (integrable_subset_regret B t Ufn hU_meas)
      (hXY_int t (Finset.mem_univ t)) (hir_all t)
  have hsum_X : ∑ t : Fin T, ∫ ω, (X t ω) ^ 2 ∂P =
      2 * (B.totalVarProxy : ℝ) * (T : ℝ) * (∫ ω, ((Ufn (B.D₀ ω)).card : ℝ) ∂P) := by
    simp_rw [hX2_eq, integral_const_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  have hsum_Y : ∑ t : Fin T, ∫ ω, (Y t ω) ^ 2 ∂P ≤
      Real.log (∫ ω, ((Ufn (B.D₀ ω)).card : ℝ) ∂P) +
        ε * Real.log ((Fintype.card A : ℝ) / ε) + ε := by
    have hterm_Y : ∀ t : Fin T, ∫ ω, (Y t ω) ^ 2 ∂P =
        (condMutualInfoRV B.optimalArm (B.obs t) (B.history t) P).toReal := fun t ↦ by
      have hm_y : Measurable (fun h : HistTuple D0 A t.val ↦
          (sampleCondMutualInfo B.optimalArm (B.obs t) (B.history t) P h).toReal) :=
        measurable_sampleCondMutualInfo.ennreal_toReal
      rw [hY2_eq t, ← integral_map (B.measurable_history t).aemeasurable hm_y.aestronglyMeasurable]
      have hae_lt_top : ∀ᵐ h ∂(P.map (B.history t)),
          sampleCondMutualInfo B.optimalArm (B.obs t) (B.history t) P h < ∞ := by
        filter_upwards [sampleCondMutualInfo_comm_ae B.hopt_meas.aemeasurable
          (B.measurable_obs t).aemeasurable (B.measurable_history t).aemeasurable] with h hh
        rw [hh, lt_top_iff_ne_top]
        exact sampleCondMutualInfo_ne_top_of_finite_right (B.obs t) B.optimalArm _ P h
      rw [integral_toReal measurable_sampleCondMutualInfo.aemeasurable hae_lt_top,
        ← condMutualInfoRV_eq_lintegral_sampleCondMutualInfo B.hopt_meas.aemeasurable
          (B.measurable_obs t).aemeasurable (B.measurable_history t).aemeasurable]
    have hhist_eq : ∀ t : Fin T,
        B.history t = historyWithOffline B.D₀ B.obs t.val (le_of_lt t.isLt) := fun t ↦ by
      rw [B.history_def]
      congr 1; funext s ω; exact (B.obs_def s ω).symm
    simp_rw [hterm_Y, hhist_eq]
    exact (sum_condMutualInfoRV_historyWithOffline_le B.optimalArm B.D₀ B.obs P
      B.hopt_meas B.hD₀_meas B.measurable_obs).trans
      (condEntropyGiven_le_log_expected_card B.optimalArm B.D₀ Ufn P
        B.hopt_meas B.hD₀_meas hU_meas hU_nonempty hinfo.2.1 hinfo.2.2)
  have hprod_le : (∑ t : Fin T, ∫ ω, (X t ω) ^ 2 ∂P) * (∑ t : Fin T, ∫ ω, (Y t ω) ^ 2 ∂P) ≤
      2 * (B.totalVarProxy : ℝ) * (T : ℝ) * (∫ ω, ((Ufn (B.D₀ ω)).card : ℝ) ∂P) *
        (Real.log (∫ ω, ((Ufn (B.D₀ ω)).card : ℝ) ∂P) +
          ε * Real.log ((Fintype.card A : ℝ) / ε) + ε) := by
    rw [← hsum_X]; exact mul_le_mul_of_nonneg_left hsum_Y
      (Finset.sum_nonneg fun t _ ↦ integral_nonneg fun ω ↦ sq_nonneg (X t ω))
  exact hstep1.trans
    ((sum_integral_mul_le_sqrt Finset.univ X Y hX2_int hY2_int hXY_int).trans
      (Real.sqrt_le_sqrt hprod_le))

end InSetRegretBound

section OutOfSetRegretBound

variable {Ω D0 A : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [MeasurableSpace D0] [StandardBorelSpace D0] [Nonempty D0]
  [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [StandardBorelSpace A] {d T : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {armVec : A → EuclideanSpace ℝ (Fin d)}

private lemma out_set_weights_properties (B : ThompsonSamplingBandit Ω D0 A T P armVec)
    (Ufn : D0 → Finset A) (hU_meas : ∀ a : A, MeasurableSet {d : D0 | a ∈ Ufn d})
    {ε : ℝ} (hinfo : IsInformativeSet (fun ω ↦ Ufn (B.D₀ ω)) B.optimalArm P ε) :
    let W₁ : Ω → ℝ := fun ω ↦
      ({ω' | B.optimalArm ω' ∉ Ufn (B.D₀ ω')}).indicator (fun _ ↦ (1 : ℝ)) ω
    let W₂ : Fin T → Ω → ℝ := fun t ω ↦
      (B.postJoint t (B.history t ω)).real {p | p.2.1 ∉ Ufn (B.D₀ ω)}
    Measurable W₁ ∧ (∀ ω, 0 ≤ W₁ ω) ∧ (∀ ω, W₁ ω ≤ 1) ∧ (∫ ω, W₁ ω ∂P ≤ ε) ∧
    (∀ t : Fin T, Measurable (W₂ t) ∧ (∀ ω, 0 ≤ W₂ t ω) ∧ (∀ ω, W₂ t ω ≤ 1) ∧
      (∫ ω, W₂ t ω ∂P ≤ ε)) := by
  classical
  intro W₁ W₂
  have hmeas_in : MeasurableSet {ω | B.optimalArm ω ∈ Ufn (B.D₀ ω)} := by
    rw [show {ω | B.optimalArm ω ∈ Ufn (B.D₀ ω)} =
        ⋃ a : A, (B.D₀ ⁻¹' {d | a ∈ Ufn d}) ∩ (B.optimalArm ⁻¹' {a}) by ext ω; simp [and_comm]]
    exact MeasurableSet.iUnion fun a ↦
      (B.hD₀_meas (hU_meas a)).inter (B.hopt_meas (measurableSet_singleton a))
  have hmeas_out : MeasurableSet {ω | B.optimalArm ω ∉ Ufn (B.D₀ ω)} := hmeas_in.compl
  have hfail_le := not_mem_informativeSet_measureReal_le hmeas_in hinfo
  have hW₁_int : ∫ ω, W₁ ω ∂P ≤ ε := by
    dsimp only [W₁]
    rw [integral_indicator hmeas_out, integral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply_univ, ← Measure.real]
    exact hfail_le
  refine ⟨measurable_const.indicator hmeas_out,
    fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω,
    fun ω ↦ Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) ω, hW₁_int, fun t ↦ ?_⟩
  let g_t : HistTuple D0 A t.val → ℝ := fun h ↦ (B.postJoint t h).real {p | p.2.1 ∉ Ufn h.1}
  have hg_t_eq : g_t = fun h ↦ ∑ a : A,
      ({d : D0 | a ∉ Ufn d}).indicator (fun _ ↦ (1 : ℝ)) h.1 *
        (B.postJoint t h).real {p | p.2.1 = a} := by
    funext h; have := isProbabilityMeasure_postJoint B t h
    dsimp only [g_t]; rw [postJoint_not_mem_measureReal, ← sum_compl_indicator_eq (Ufn h.1)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ Ufn h.1 <;> simp [ha]
  have hg_t_meas : Measurable g_t := by
    rw [hg_t_eq]; refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
    simp_rw [B.postJoint_def]
    exact ((measurable_const.indicator (hU_meas a).compl).comp measurable_fst).mul
      ((Kernel.measurable_coe _
        ((measurable_fst.comp measurable_snd) (measurableSet_singleton a))).ennreal_toReal)
  have hW₂_eq : W₂ t = g_t ∘ B.history t := by
    funext ω; dsimp only [W₂, g_t, Function.comp_apply]; rw [history_fst B t ω]
  refine ⟨hW₂_eq ▸ hg_t_meas.comp (B.measurable_history t), fun _ ↦ measureReal_nonneg, fun ω ↦ by
    dsimp only [W₂]
    have := isProbabilityMeasure_postJoint B t (B.history t ω)
    have hm := measureReal_mono (μ := B.postJoint t (B.history t ω))
      (Set.subset_univ ({p : JointTuple d A | p.2.1 ∉ Ufn (B.D₀ ω)}))
    rwa [probReal_univ] at hm, ?_⟩
  rw [hW₂_eq]
  change ∫ ω, g_t (B.history t ω) ∂P ≤ ε
  rw [← integral_map (B.measurable_history t).aemeasurable hg_t_meas.aestronglyMeasurable]
  let E_set : Set (HistTuple D0 A t.val × JointTuple d A) :=
    ⋃ a : A, (({d : D0 | a ∉ Ufn d} ×ˢ Set.univ) ×ˢ {p : JointTuple d A | p.2.1 = a})
  have hE_meas : MeasurableSet E_set := MeasurableSet.iUnion fun a ↦
    (((hU_meas a).compl.prod MeasurableSet.univ).prod
      ((measurable_fst.comp measurable_snd) (measurableSet_singleton a)))
  have hge_eval : ∫ h, g_t h ∂(P.map (B.history t)) =
      ((P.map (B.history t)) ⊗ₘ condDistrib (B.jointTuple t) (B.history t) P).real E_set := by
    rw [Measure.real_def, Measure.compProd_apply hE_meas,
      ← integral_toReal (Kernel.measurable_kernel_prodMk_left hE_meas).aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp only [g_t]; rw [← postJoint_eq_condDistrib B t h, ← Measure.real_def]; congr 1; ext p
    simp only [E_set, Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_ofPred_eq]
    exact ⟨fun hp ↦ ⟨p.2.1, hp, rfl⟩, fun ⟨a, ha, hpa⟩ ↦ hpa ▸ ha⟩
  rw [hge_eval, ← compProd_history_postJoint B t,
    map_measureReal_apply ((B.measurable_history t).prodMk (B.measurable_jointTuple t)) hE_meas]
  have hE_pre : (fun ω ↦ (B.history t ω, B.jointTuple t ω)) ⁻¹' E_set =
      {ω | B.optimalArm ω ∉ Ufn (B.D₀ ω)} := by
    ext ω; simp only [E_set, ThompsonSamplingBandit.jointTuple, Set.mem_preimage, Set.mem_iUnion,
      Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq]
    rw [history_fst B t ω]
    exact ⟨fun ⟨a, ha, hopt⟩ ↦ hopt ▸ ha, fun hopt ↦ ⟨B.optimalArm ω, hopt, rfl⟩⟩
  rw [hE_pre]; exact hfail_le

private lemma informativeSet_out_regret_le_extrema [DecidableEq A]
    (B : ThompsonSamplingBandit Ω D0 A T P armVec)
    (Ufn : D0 → Finset A) (hU_meas : ∀ a : A, MeasurableSet {d : D0 | a ∈ Ufn d})
    {ε : ℝ} (hinfo : IsInformativeSet (fun ω ↦ Ufn (B.D₀ ω)) B.optimalArm P ε) :
    ∑ t : Fin T, ∫ ω, (∑ a ∈ Finset.univ \ Ufn (B.D₀ ω),
      postProb (B.postJoint t (B.history t ω)) a *
        postDelta (B.postJoint t (B.history t ω)) armVec a) ∂P ≤
      ∑ t : Fin T,
        ((∫ ω, ({ω' | B.optimalArm ω' ∉ Ufn (B.D₀ ω')}.indicator (fun _ ↦ (1 : ℝ)) ω) *
            armMaxReward armVec (B.θ ω) ∂P) +
         (∫ ω, ((B.postJoint t (B.history t ω)).real
            {p | p.2.1 ∉ Ufn (B.D₀ ω)}) * armNegMinReward armVec (B.θ ω) ∂P)) := by
  obtain ⟨_, _, _, _, hW₂_all⟩ := out_set_weights_properties B Ufn hU_meas hinfo
  have hMp_int := integrable_abs_le_const_mul B.hθ_meas (continuous_armMaxReward armVec).measurable
    B.hθ_int _ (fun ω ↦ abs_armMaxReward_le armVec (B.θ ω))
  have hMm_int := integrable_abs_le_const_mul B.hθ_meas
    (continuous_armNegMinReward armVec).measurable B.hθ_int _
    (fun ω ↦ abs_armNegMinReward_le armVec (B.θ ω))
  refine Finset.sum_le_sum fun t _ ↦ ?_
  obtain ⟨_, hW₂_0, hW₂_1, _⟩ := hW₂_all t
  let f_out : HistTuple D0 A t.val × JointTuple d A → ℝ :=
    fun z ↦ ({q : JointTuple d A | q.2.1 ∉ Ufn z.1.1}).indicator
      (fun q ↦ armMaxReward armVec q.1) z.2
  have hf_out_meas : Measurable f_out := by
    rw [show f_out = fun z ↦ ∑ a : A,
        ({d : D0 | a ∉ Ufn d}).indicator (fun _ ↦ (1 : ℝ)) z.1.1 *
          ({q : JointTuple d A | q.2.1 = a}).indicator (fun q ↦ armMaxReward armVec q.1) z.2 by
        ext ⟨h, p⟩; dsimp only [f_out]
        by_cases hp : p.2.1 ∈ Ufn h.1
        · rw [Set.indicator_of_notMem (by simpa using hp), eq_comm]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          by_cases ha : a = p.2.1
          · subst ha; simp [hp]
          · simp [Ne.symm ha]
        · rw [Set.indicator_of_mem (by simpa using hp), eq_comm, Finset.sum_eq_single p.2.1]
          · simp [hp]
          · intro a _ ha; simp [Ne.symm ha]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      ((measurable_const.indicator (hU_meas a).compl).comp
        (measurable_fst.comp measurable_fst)).mul
        ((((continuous_armMaxReward armVec).measurable.comp measurable_fst).indicator
          ((measurable_fst.comp measurable_snd) (measurableSet_singleton a))).comp measurable_snd)
  have hf_out_int :
      Integrable f_out ((P.map (B.history t)) ⊗ₘ condDistrib (B.jointTuple t) (B.history t) P) := by
    rw [← compProd_history_postJoint B t]
    refine (integrable_map_measure hf_out_meas.aestronglyMeasurable
      ((B.measurable_history t).prodMk (B.measurable_jointTuple t)).aemeasurable).mpr ?_
    refine hMp_int.abs.mono' ((hf_out_meas.comp ((B.measurable_history t).prodMk
        (B.measurable_jointTuple t))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply, f_out, ThompsonSamplingBandit.jointTuple]
    rw [history_fst B t ω, Real.norm_eq_abs]
    by_cases h : B.optimalArm ω ∉ Ufn (B.D₀ ω) <;> simp [h]
  let g_neg : HistTuple D0 A t.val × JointTuple d A → ℝ :=
    fun z ↦ (B.postJoint t z.1).real {q | q.2.1 ∉ Ufn z.1.1} * armNegMinReward armVec z.2.1
  have hg_neg_meas : Measurable g_neg := by
    rw [show g_neg = fun z ↦
        (∑ a : A, ({d : D0 | a ∉ Ufn d}).indicator (fun _ ↦ (1 : ℝ)) z.1.1 *
          (B.postJoint t z.1).real {q | q.2.1 = a}) * armNegMinReward armVec z.2.1 by
        ext ⟨h, p⟩; have := isProbabilityMeasure_postJoint B t h
        dsimp only [g_neg]; congr 1
        rw [postJoint_not_mem_measureReal, ← sum_compl_indicator_eq (Ufn h.1)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a ∈ Ufn h.1 <;> simp [ha]]
    refine (Finset.measurable_sum Finset.univ fun a _ ↦ ?_).mul
      ((continuous_armNegMinReward armVec).measurable.comp (measurable_fst.comp measurable_snd))
    simp_rw [B.postJoint_def]
    exact ((measurable_const.indicator (hU_meas a).compl).comp
        (measurable_fst.comp measurable_fst)).mul
      ((Kernel.measurable_coe _ ((measurable_fst.comp measurable_snd)
        (measurableSet_singleton a))).ennreal_toReal.comp measurable_fst)
  have hg_neg_int :
      Integrable g_neg ((P.map (B.history t)) ⊗ₘ condDistrib (B.jointTuple t) (B.history t) P) := by
    rw [← compProd_history_postJoint B t]
    refine (integrable_map_measure hg_neg_meas.aestronglyMeasurable
      ((B.measurable_history t).prodMk (B.measurable_jointTuple t)).aemeasurable).mpr ?_
    refine hMm_int.abs.mono' ((hg_neg_meas.comp ((B.measurable_history t).prodMk
        (B.measurable_jointTuple t))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply, g_neg, ThompsonSamplingBandit.jointTuple]
    rw [history_fst B t ω, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW₂_0 ω)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hW₂_1 ω)
  have h1_eval : ∫ ω, ({ω' | B.optimalArm ω' ∉ Ufn (B.D₀ ω')}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      armMaxReward armVec (B.θ ω) ∂P =
      ∫ h, (∫ p, f_out (h, p) ∂(B.postJoint t h)) ∂(P.map (B.history t)) := by
    have hcomp_int : ∫ h, (∫ p, f_out (h, p) ∂(B.postJoint t h)) ∂(P.map (B.history t)) =
        ∫ z, f_out z ∂(P.map fun ω ↦ (B.history t ω, B.jointTuple t ω)) := by
      simp_rw [postJoint_eq_condDistrib]
      rw [← Measure.integral_compProd hf_out_int, ← compProd_history_postJoint B t]
    rw [hcomp_int, integral_map ((B.measurable_history t).prodMk
        (B.measurable_jointTuple t)).aemeasurable hf_out_meas.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [f_out, ThompsonSamplingBandit.jointTuple]
    rw [history_fst B t ω]
    by_cases h : B.optimalArm ω ∉ Ufn (B.D₀ ω) <;> simp [h]
  have h2_eval : ∫ ω, ((B.postJoint t (B.history t ω)).real
      {p | p.2.1 ∉ Ufn (B.D₀ ω)}) * armNegMinReward armVec (B.θ ω) ∂P =
      ∫ h, ((B.postJoint t h).real {q | q.2.1 ∉ Ufn h.1}) *
        (∫ p, armNegMinReward armVec p.1 ∂(B.postJoint t h)) ∂(P.map (B.history t)) := by
    have hpull : ∫ h, (∫ p, g_neg (h, p) ∂(B.postJoint t h)) ∂(P.map (B.history t)) =
        ∫ h, ((B.postJoint t h).real {q | q.2.1 ∉ Ufn h.1}) *
          (∫ p, armNegMinReward armVec p.1 ∂(B.postJoint t h)) ∂(P.map (B.history t)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun h ↦ by
        dsimp only [g_neg]; exact integral_const_mul _ _)
    have hcomp_int : ∫ h, (∫ p, g_neg (h, p) ∂(B.postJoint t h)) ∂(P.map (B.history t)) =
        ∫ z, g_neg z ∂(P.map fun ω ↦ (B.history t ω, B.jointTuple t ω)) := by
      simp_rw [postJoint_eq_condDistrib]
      rw [← Measure.integral_compProd hg_neg_int, ← compProd_history_postJoint B t]
    rw [← hpull, hcomp_int, integral_map ((B.measurable_history t).prodMk
        (B.measurable_jointTuple t)).aemeasurable hg_neg_meas.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [g_neg, ThompsonSamplingBandit.jointTuple]
    rw [history_fst B t ω]
  have hm_out_h : Measurable (fun h : HistTuple D0 A t.val ↦
      ∑ a ∈ Finset.univ \ Ufn h.1,
        postProb (B.postJoint t h) a * postDelta (B.postJoint t h) armVec a) := by
    rw [show (fun h : HistTuple D0 A t.val ↦ ∑ a ∈ Finset.univ \ Ufn h.1,
          postProb (B.postJoint t h) a * postDelta (B.postJoint t h) armVec a) =
        fun h ↦ ∑ a : A, ({d : D0 | a ∉ Ufn d}).indicator (fun _ ↦ (1 : ℝ)) h.1 *
          (postProb (B.postJoint t h) a * postDelta (B.postJoint t h) armVec a) by
        ext h; rw [← sum_compl_indicator_eq (Ufn h.1)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a ∈ Ufn h.1 <;> simp [ha]]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      ((measurable_const.indicator (hU_meas a).compl).comp measurable_fst).mul
        (measurable_postProb_mul_postDelta B t a)
  have hl_eq : ∫ ω, (∑ a ∈ Finset.univ \ Ufn (B.D₀ ω),
      postProb (B.postJoint t (B.history t ω)) a *
        postDelta (B.postJoint t (B.history t ω)) armVec a) ∂P =
      ∫ h, (∑ a ∈ Finset.univ \ Ufn h.1,
        postProb (B.postJoint t h) a * postDelta (B.postJoint t h) armVec a)
        ∂(P.map (B.history t)) := by
    rw [integral_map (B.measurable_history t).aemeasurable hm_out_h.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [history_fst B t ω]
  rw [hl_eq, h1_eval, h2_eval]
  have hint_l : Integrable (fun h : HistTuple D0 A t.val ↦
      ∑ a ∈ Finset.univ \ Ufn h.1,
        postProb (B.postJoint t h) a * postDelta (B.postJoint t h) armVec a)
      (P.map (B.history t)) := by
    refine (integrable_map_measure hm_out_h.aestronglyMeasurable
      (B.measurable_history t).aemeasurable).mpr ?_
    have h_eq : (fun ω ↦ ∑ a ∈ Finset.univ \ Ufn (B.history t ω).1,
        postProb (B.postJoint t (B.history t ω)) a *
          postDelta (B.postJoint t (B.history t ω)) armVec a) =
        fun ω ↦ ∑ a ∈ Finset.univ \ Ufn (B.D₀ ω),
          postProb (B.postJoint t (B.history t ω)) a *
            postDelta (B.postJoint t (B.history t ω)) armVec a := by
      ext ω; rw [history_fst B t ω]
    change Integrable (fun ω ↦ ∑ a ∈ Finset.univ \ Ufn (B.history t ω).1,
      postProb (B.postJoint t (B.history t ω)) a *
        postDelta (B.postJoint t (B.history t ω)) armVec a) P
    rw [h_eq]
    have hcompl_meas : ∀ a : A, MeasurableSet {d : D0 | a ∈ Finset.univ \ Ufn d} := fun a ↦ by
      convert (hU_meas a).compl using 1; ext d; simp
    exact integrable_subset_regret B t (fun d ↦ Finset.univ \ Ufn d) hcompl_meas
  have hint_r1 : Integrable (fun h ↦ ∫ p, f_out (h, p) ∂(B.postJoint t h))
      (P.map (B.history t)) := by
    simp_rw [postJoint_eq_condDistrib]; exact integrable_kernel_integral hf_out_meas hf_out_int
  have hint_r2 : Integrable (fun h ↦ ((B.postJoint t h).real {q | q.2.1 ∉ Ufn h.1}) *
      (∫ p, armNegMinReward armVec p.1 ∂(B.postJoint t h))) (P.map (B.history t)) := by
    rw [show (fun h ↦ ((B.postJoint t h).real {q | q.2.1 ∉ Ufn h.1}) *
          (∫ p, armNegMinReward armVec p.1 ∂(B.postJoint t h))) =
        fun h ↦ ∫ p, g_neg (h, p) ∂(B.postJoint t h) by ext h; exact (integral_const_mul _ _).symm]
    simp_rw [postJoint_eq_condDistrib]; exact integrable_kernel_integral hg_neg_meas hg_neg_int
  rw [← integral_add hint_r1 hint_r2]
  refine integral_mono_ae hint_l (hint_r1.add hint_r2) ?_
  filter_upwards [ae_postJoint_integrable_norm B t] with h hnorm_h
  have := isProbabilityMeasure_postJoint B t h
  have hMp_p := integrable_abs_le_const_mul measurable_fst
    (continuous_armMaxReward armVec).measurable hnorm_h _
    (fun p ↦ abs_armMaxReward_le armVec p.1)
  have hMm_p := integrable_abs_le_const_mul measurable_fst
    (continuous_armNegMinReward armVec).measurable hnorm_h _
    (fun p ↦ abs_armNegMinReward_le armVec p.1)
  have hterm_le : ∀ a ∈ Finset.univ \ Ufn h.1,
      postProb (B.postJoint t h) a * postDelta (B.postJoint t h) armVec a ≤
        (∫ p, ({q : JointTuple d A | q.2.1 = a}).indicator
          (fun q ↦ armMaxReward armVec q.1) p ∂(B.postJoint t h)) +
        ((B.postJoint t h).real {q | q.2.1 = a}) *
          (∫ p, armNegMinReward armVec p.1 ∂(B.postJoint t h)) := by
    intro a _
    have hS : MeasurableSet {q : JointTuple d A | q.2.1 = a} :=
      (measurable_fst.comp measurable_snd) (measurableSet_singleton a)
    have hm_a : Measurable (fun p : JointTuple d A ↦ actionMeanReward armVec p.1 a) :=
      (continuous_const.inner continuous_id).measurable.comp measurable_fst
    rw [postDelta_def, mul_sub, postProb_mul_postCondMean_eq, postProb_def, postMean_def]
    have hpos_part : (∫ p, ({q : JointTuple d A | q.2.1 = a}).indicator
        (fun q ↦ actionMeanReward armVec q.1 a) p ∂(B.postJoint t h)) ≤
        ∫ p, ({q : JointTuple d A | q.2.1 = a}).indicator
          (fun q ↦ armMaxReward armVec q.1) p ∂(B.postJoint t h) := by
      refine integral_mono (integrable_abs_le_const_mul measurable_id (hm_a.indicator hS)
          hnorm_h _ fun p ↦ by
            dsimp only [id_eq]
            by_cases hp : p ∈ {q : JointTuple d A | q.2.1 = a}
            · simp only [Set.indicator_of_mem hp]; exact abs_arm_le armVec p.1 a
            · simp only [Set.indicator_of_notMem hp, abs_zero]; positivity)
        (hMp_p.indicator hS) fun p ↦ ?_
      by_cases hp : p ∈ {q : JointTuple d A | q.2.1 = a}
      · simp only [Set.indicator_of_mem hp]
        exact Finset.le_sup' (fun b ↦ actionMeanReward armVec p.1 b) (Finset.mem_univ a)
      · simp [hp]
    have hneg_part : -(∫ p, actionMeanReward armVec p.1 a ∂(B.postJoint t h)) ≤
        ∫ p, armNegMinReward armVec p.1 ∂(B.postJoint t h) := by
      rw [← integral_neg]
      refine integral_mono (integrable_abs_le_const_mul measurable_id hm_a.neg hnorm_h _ fun p ↦ by
          dsimp only [Pi.neg_apply, id_eq]; rw [abs_neg]; exact abs_arm_le armVec p.1 a)
        hMm_p fun p ↦ by
          dsimp only [armNegMinReward]; rw [neg_le_neg_iff]
          exact Finset.inf'_le (fun b ↦ actionMeanReward armVec p.1 b) (Finset.mem_univ a)
    have hp_nn : 0 ≤ (B.postJoint t h).real {q | q.2.1 = a} := measureReal_nonneg; nlinarith
  have hS_arm : ∀ a : A, MeasurableSet {q : JointTuple d A | q.2.1 = a} :=
    fun a ↦ (measurable_fst.comp measurable_snd) (measurableSet_singleton a)
  calc ∑ a ∈ Finset.univ \ Ufn h.1,
        postProb (B.postJoint t h) a * postDelta (B.postJoint t h) armVec a
      ≤ ∑ a ∈ Finset.univ \ Ufn h.1,
          ((∫ p, ({q : JointTuple d A | q.2.1 = a}).indicator
            (fun q ↦ armMaxReward armVec q.1) p ∂(B.postJoint t h)) +
           ((B.postJoint t h).real {q | q.2.1 = a}) *
             (∫ p, armNegMinReward armVec p.1 ∂(B.postJoint t h))) :=
        Finset.sum_le_sum hterm_le
    _ = (∫ p, f_out (h, p) ∂(B.postJoint t h)) +
        ((B.postJoint t h).real {q | q.2.1 ∉ Ufn h.1}) *
          (∫ p, armNegMinReward armVec p.1 ∂(B.postJoint t h)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, postJoint_not_mem_measureReal]; congr 1
        rw [← integral_finset_sum_b (Finset.univ \ Ufn h.1) fun a _ ↦
          hMp_p.indicator (hS_arm a)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
        dsimp only [f_out]
        by_cases hp : p.2.1 ∈ Ufn h.1
        · rw [Set.indicator_of_notMem (by simpa using hp)]
          exact Finset.sum_eq_zero fun a ha ↦ by
            have hne : p.2.1 ≠ a := fun hpa ↦ (Finset.mem_sdiff.1 ha).2 (hpa ▸ hp)
            simp [hne]
        · rw [Set.indicator_of_mem (by simpa using hp), Finset.sum_eq_single p.2.1]
          · simp
          · intro a _ ha; simp [Ne.symm ha]
          · intro hn; exact absurd (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hp⟩) hn

omit [StandardBorelSpace Ω] in
private lemma integral_mul_le_of_ae_le {W Z : Ω → ℝ} {c ε : ℝ} (hc : 0 ≤ c)
    (hW_meas : Measurable W) (hW0 : ∀ ω, 0 ≤ W ω) (hW1 : ∀ ω, W ω ≤ 1)
    (hW_le : ∫ ω, W ω ∂P ≤ ε) (hZ_int : Integrable Z P) (hZ_ae : ∀ᵐ ω ∂P, Z ω ≤ c) :
    ∫ ω, W ω * Z ω ∂P ≤ c * ε := by
  have hW_int := integrable_of_nonneg_le (P := P) hW_meas 1 hW0 hW1
  have hWZ_int : Integrable (fun ω ↦ W ω * Z ω) P :=
    hZ_int.abs.mono' (hW_meas.aestronglyMeasurable.mul hZ_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW0 ω)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hW1 ω))
  have hae : (fun ω ↦ W ω * Z ω) ≤ᵐ[P] fun ω ↦ c * W ω := by
    filter_upwards [hZ_ae] with ω hω
    calc W ω * Z ω ≤ W ω * c := mul_le_mul_of_nonneg_left hω (hW0 ω)
      _ = c * W ω := mul_comm _ _
  calc ∫ ω, W ω * Z ω ∂P ≤ ∫ ω, c * W ω ∂P := integral_mono_ae hWZ_int (hW_int.const_mul c) hae
    _ = c * ∫ ω, W ω ∂P := integral_const_mul c W
    _ ≤ c * ε := mul_le_mul_of_nonneg_left hW_le hc

/-- **Lemma 4.3, bounded-amplitude form** (`theory.tex`, `lemma:decomp2`). -/
theorem informativeSet_out_regret_le_of_ae_range_le [DecidableEq A]
    (B : ThompsonSamplingBandit Ω D0 A T P armVec)
    (Ufn : D0 → Finset A) (hU_meas : ∀ a : A, MeasurableSet {d : D0 | a ∈ Ufn d})
    {ε C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hinfo : IsInformativeSet (fun ω ↦ Ufn (B.D₀ ω)) B.optimalArm P ε)
    (hrange : ∀ᵐ ω ∂P, ∀ a : A, |actionMeanReward armVec (B.θ ω) a| ≤ C₁ / 2) :
    ∑ t : Fin T, ∫ ω, (∑ a ∈ Finset.univ \ Ufn (B.D₀ ω),
      postProb (B.postJoint t (B.history t ω)) a *
        postDelta (B.postJoint t (B.history t ω)) armVec a) ∂P ≤ C₁ * (T : ℝ) * ε := by
  have hext := informativeSet_out_regret_le_extrema B Ufn hU_meas hinfo
  obtain ⟨hW₁_meas, hW₁_0, hW₁_1, hW₁_int, hW₂_all⟩ :=
    out_set_weights_properties B Ufn hU_meas hinfo
  have h1 := integral_mul_le_of_ae_le (by positivity : 0 ≤ C₁ / 2) hW₁_meas hW₁_0 hW₁_1 hW₁_int
    (integrable_abs_le_const_mul B.hθ_meas (continuous_armMaxReward armVec).measurable
      B.hθ_int _ (fun ω ↦ abs_armMaxReward_le armVec (B.θ ω))) (by
      filter_upwards [hrange] with ω hω
      obtain ⟨a₀, _, ha₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun b ↦ actionMeanReward armVec (B.θ ω) b)
      dsimp only [Function.comp_apply, armMaxReward]; rw [ha₀]; exact (abs_le.mp (hω a₀)).2)
  have h2 : ∀ t : Fin T,
      ∫ ω, ((B.postJoint t (B.history t ω)).real {p | p.2.1 ∉ Ufn (B.D₀ ω)}) *
        armNegMinReward armVec (B.θ ω) ∂P ≤ (C₁ / 2) * ε := fun t ↦ by
    obtain ⟨hW₂_meas, hW₂_0, hW₂_1, hW₂_int⟩ := hW₂_all t
    exact integral_mul_le_of_ae_le (by positivity : 0 ≤ C₁ / 2) hW₂_meas hW₂_0 hW₂_1 hW₂_int
      (integrable_abs_le_const_mul B.hθ_meas (continuous_armNegMinReward armVec).measurable
        B.hθ_int _ (fun ω ↦ abs_armNegMinReward_le armVec (B.θ ω))) (by
        filter_upwards [hrange] with ω hω
        obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun b ↦ actionMeanReward armVec (B.θ ω) b)
        dsimp only [Function.comp_apply, armNegMinReward]
        rw [ha₀]; linarith [(abs_le.mp (hω a₀)).1])
  calc ∑ t : Fin T, ∫ ω, (∑ a ∈ Finset.univ \ Ufn (B.D₀ ω),
        postProb (B.postJoint t (B.history t ω)) a *
          postDelta (B.postJoint t (B.history t ω)) armVec a) ∂P
      ≤ ∑ _t : Fin T, ((C₁ / 2) * ε + (C₁ / 2) * ε) :=
        hext.trans (Finset.sum_le_sum fun t _ ↦ add_le_add h1 (h2 t))
    _ = C₁ * (T : ℝ) * ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Lemma 4.3, $L^2$-amplitude form** (`theory.tex`, `lemma:decomp2`). -/
theorem informativeSet_out_regret_le_of_sq_range_le [DecidableEq A]
    (B : ThompsonSamplingBandit Ω D0 A T P armVec)
    (Ufn : D0 → Finset A) (hU_meas : ∀ a : A, MeasurableSet {d : D0 | a ∈ Ufn d})
    {ε M₂ : ℝ}
    (hinfo : IsInformativeSet (fun ω ↦ Ufn (B.D₀ ω)) B.optimalArm P ε)
    (hsq_int : Integrable (fun ω ↦
      (Finset.univ.sup' Finset.univ_nonempty (fun a ↦ |actionMeanReward armVec (B.θ ω) a|)) ^ 2) P)
    (hsq_le : ∫ ω,
      (Finset.univ.sup' Finset.univ_nonempty (fun a ↦ |actionMeanReward armVec (B.θ ω) a|)) ^ 2 ∂P ≤
      M₂) :
    ∑ t : Fin T, ∫ ω, (∑ a ∈ Finset.univ \ Ufn (B.D₀ ω),
      postProb (B.postJoint t (B.history t ω)) a *
        postDelta (B.postJoint t (B.history t ω)) armVec a) ∂P ≤
      2 * (T : ℝ) * Real.sqrt (ε * M₂) := by
  have hext := informativeSet_out_regret_le_extrema B Ufn hU_meas hinfo
  obtain ⟨hW₁_meas, hW₁_0, hW₁_1, hW₁_int, hW₂_all⟩ :=
    out_set_weights_properties B Ufn hU_meas hinfo
  let R : Ω → ℝ := fun ω ↦
    Finset.univ.sup' Finset.univ_nonempty (fun a ↦ |actionMeanReward armVec (B.θ ω) a|)
  have hR_cont : Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ |actionMeanReward armVec θ a|)) :=
    continuous_finset_sup'_apply _ fun a ↦ (continuous_const.inner continuous_id).abs
  have hR0 : ∀ ω, 0 ≤ R ω := fun ω ↦ by
    obtain ⟨a₀, _, ha₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ |actionMeanReward armVec (B.θ ω) a|)
    dsimp only [R]; rw [ha₀]; exact abs_nonneg _
  have hR_int : Integrable R P :=
    integrable_abs_le_const_mul B.hθ_meas hR_cont.measurable B.hθ_int _ fun ω ↦ by
      rw [abs_of_nonneg (hR0 ω)]
      obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun a ↦ |actionMeanReward armVec (B.θ ω) a|)
      dsimp only [Function.comp_apply, R]; rw [ha₀]; exact abs_arm_le armVec (B.θ ω) a₀
  have hW_bound : ∀ (W Z : Ω → ℝ), Measurable W → (∀ ω, 0 ≤ W ω) → (∀ ω, W ω ≤ 1) →
      (∫ ω, W ω ∂P ≤ ε) → Measurable Z → (∀ ω, Z ω ≤ R ω) → (∀ ω, |Z ω| ≤ R ω) →
      ∫ ω, W ω * Z ω ∂P ≤ Real.sqrt (ε * M₂) := fun W Z hWm hW0 hW1 hW_le hZm hZR hZabs ↦ by
    have hW2_int := integrable_of_nonneg_le (P := P) (hWm.pow_const 2) 1 (fun _ ↦ sq_nonneg _)
      (fun ω ↦ pow_le_one₀ (hW0 ω) (hW1 ω))
    have hWR_int : Integrable (fun ω ↦ W ω * R ω) P :=
      hR_int.mono' (hWm.mul (hR_cont.measurable.comp B.hθ_meas)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hW0 ω) (hR0 ω))]
          exact mul_le_of_le_one_left (hR0 ω) (hW1 ω))
    have hWZ_int : Integrable (fun ω ↦ W ω * Z ω) P :=
      hR_int.mono' (hWm.mul hZm).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW0 ω)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hW1 ω)).trans (hZabs ω))
    have hcs1 := sum_integral_mul_le_sqrt ({()} : Finset Unit) (fun _ ↦ W) (fun _ ↦ R)
      (fun _ _ ↦ hW2_int) (fun _ _ ↦ hsq_int) (fun _ _ ↦ hWR_int)
    simp only [Finset.sum_singleton] at hcs1
    have hW2_le : ∫ ω, (W ω) ^ 2 ∂P ≤ ε :=
      (integral_mono hW2_int (integrable_of_nonneg_le (P := P) hWm 1 hW0 hW1)
        (fun ω ↦ by nlinarith [hW0 ω, hW1 ω])).trans hW_le
    calc ∫ ω, W ω * Z ω ∂P ≤ ∫ ω, W ω * R ω ∂P :=
          integral_mono hWZ_int hWR_int fun ω ↦ mul_le_mul_of_nonneg_left (hZR ω) (hW0 ω)
      _ ≤ Real.sqrt ((∫ ω, (W ω) ^ 2 ∂P) * (∫ ω, (R ω) ^ 2 ∂P)) := hcs1
      _ ≤ Real.sqrt (ε * M₂) := Real.sqrt_le_sqrt
          (mul_le_mul hW2_le hsq_le (integral_nonneg fun ω ↦ sq_nonneg (R ω)) hinfo.1)
  have h1 := hW_bound _ _ hW₁_meas hW₁_0 hW₁_1 hW₁_int
    ((continuous_armMaxReward armVec).measurable.comp B.hθ_meas)
    (fun ω ↦ by
      obtain ⟨a₀, _, ha₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun b ↦ actionMeanReward armVec (B.θ ω) b)
      dsimp only [Function.comp_apply, armMaxReward]; rw [ha₀]; exact (le_abs_self _).trans
        (Finset.le_sup' (fun a ↦ |actionMeanReward armVec (B.θ ω) a|) (Finset.mem_univ a₀)))
    (fun ω ↦ by
      obtain ⟨a₀, _, ha₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun b ↦ actionMeanReward armVec (B.θ ω) b)
      dsimp only [Function.comp_apply, armMaxReward]; rw [ha₀]
      exact Finset.le_sup' (fun a ↦ |actionMeanReward armVec (B.θ ω) a|) (Finset.mem_univ a₀))
  have h2 : ∀ t : Fin T,
      ∫ ω, ((B.postJoint t (B.history t ω)).real {p | p.2.1 ∉ Ufn (B.D₀ ω)}) *
        armNegMinReward armVec (B.θ ω) ∂P ≤ Real.sqrt (ε * M₂) := fun t ↦ by
    obtain ⟨hW₂_meas, hW₂_0, hW₂_1, hW₂_int⟩ := hW₂_all t
    exact hW_bound _ _ hW₂_meas hW₂_0 hW₂_1 hW₂_int
      ((continuous_armNegMinReward armVec).measurable.comp B.hθ_meas)
      (fun ω ↦ by
        obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun b ↦ actionMeanReward armVec (B.θ ω) b)
        dsimp only [Function.comp_apply, armNegMinReward]
        rw [ha₀]; exact (neg_le_abs _).trans
          (Finset.le_sup' (fun a ↦ |actionMeanReward armVec (B.θ ω) a|) (Finset.mem_univ a₀)))
      (fun ω ↦ by
        obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun b ↦ actionMeanReward armVec (B.θ ω) b)
        dsimp only [Function.comp_apply, armNegMinReward]; rw [ha₀, abs_neg]
        exact Finset.le_sup' (fun a ↦ |actionMeanReward armVec (B.θ ω) a|) (Finset.mem_univ a₀))
  calc ∑ t : Fin T, ∫ ω, (∑ a ∈ Finset.univ \ Ufn (B.D₀ ω),
        postProb (B.postJoint t (B.history t ω)) a *
          postDelta (B.postJoint t (B.history t ω)) armVec a) ∂P
      ≤ ∑ _t : Fin T, (Real.sqrt (ε * M₂) + Real.sqrt (ε * M₂)) :=
        hext.trans (Finset.sum_le_sum fun t _ ↦ add_le_add h1 (h2 t))
    _ = 2 * (T : ℝ) * Real.sqrt (ε * M₂) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Lemma 4.3, Gaussian $K$-armed bandit form** (`theory.tex`, `lemma:decomp2` and
Section 4.3). -/
theorem informativeSet_out_regret_le_of_gaussian
    {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    (B : ThompsonSamplingBandit Ω D0 (Fin K) T P (stdBasisArm K))
    (Ufn : D0 → Finset (Fin K)) (hU_meas : ∀ a : Fin K, MeasurableSet {d : D0 | a ∈ Ufn d})
    {ε : ℝ} (hinfo : IsInformativeSet (fun ω ↦ Ufn (B.D₀ ω)) B.optimalArm P ε)
    (hθ_law : ∀ k : Fin K, HasLaw (fun ω ↦ (B.θ ω).ofLp k) (gaussianReal 0 1) P) :
    ∑ t : Fin T, ∫ ω, (∑ a ∈ Finset.univ \ Ufn (B.D₀ ω),
      postProb (B.postJoint t (B.history t ω)) a *
        postDelta (B.postJoint t (B.history t ω)) (stdBasisArm K) a) ∂P ≤
      2 * (T : ℝ) * ε * Real.sqrt (2 * Real.log ((K : ℝ) / ε)) := by
  have hext := informativeSet_out_regret_le_extrema B Ufn hU_meas hinfo
  obtain ⟨hW₁_meas, hW₁_0, hW₁_1, hW₁_int, hW₂_all⟩ :=
    out_set_weights_properties B Ufn hU_meas hinfo
  simp_rw [armMaxReward, armNegMinReward, actionMeanReward_stdBasisArm] at hext
  have h1 := weighted_gaussian_max_le hK (fun k ω ↦ (B.θ ω).ofLp k) hθ_law
    (fun ω ↦ {ω' | B.optimalArm ω' ∉ Ufn (B.D₀ ω')}.indicator (fun _ ↦ (1 : ℝ)) ω)
    hW₁_meas hW₁_0 hW₁_1 hinfo.1 hinfo.2.1 hW₁_int
  have h2 : ∀ t : Fin T,
      ∫ ω, ((B.postJoint t (B.history t ω)).real {p | p.2.1 ∉ Ufn (B.D₀ ω)}) *
        (-(Finset.univ.inf' Finset.univ_nonempty (fun b ↦ (B.θ ω).ofLp b))) ∂P ≤
      ε * Real.sqrt (2 * Real.log ((K : ℝ) / ε)) := fun t ↦ by
    obtain ⟨hW₂_meas, hW₂_0, hW₂_1, hW₂_int⟩ := hW₂_all t
    exact weighted_gaussian_min_neg_le hK (fun k ω ↦ (B.θ ω).ofLp k) hθ_law
      (fun ω ↦ (B.postJoint t (B.history t ω)).real {p | p.2.1 ∉ Ufn (B.D₀ ω)})
      hW₂_meas hW₂_0 hW₂_1 hinfo.1 hinfo.2.1 hW₂_int
  calc ∑ t : Fin T, ∫ ω, (∑ a ∈ Finset.univ \ Ufn (B.D₀ ω),
        postProb (B.postJoint t (B.history t ω)) a *
          postDelta (B.postJoint t (B.history t ω)) (stdBasisArm K) a) ∂P
      ≤ ∑ _t : Fin T, (ε * Real.sqrt (2 * Real.log ((K : ℝ) / ε)) +
          ε * Real.sqrt (2 * Real.log ((K : ℝ) / ε))) :=
        hext.trans (Finset.sum_le_sum fun t _ ↦ add_le_add h1 (h2 t))
    _ = 2 * (T : ℝ) * ε * Real.sqrt (2 * Real.log ((K : ℝ) / ε)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end OutOfSetRegretBound

section GeneralRegret

variable {Ω D0 A : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [MeasurableSpace D0] [StandardBorelSpace D0] [Nonempty D0]
  [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [StandardBorelSpace A] {d T : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {armVec : A → EuclideanSpace ℝ (Fin d)}

private lemma postJoint_regret_eq_sum_postDelta_ae
    (B : ThompsonSamplingBandit Ω D0 A T P armVec) (t : Fin T) :
    ∀ᵐ h ∂(P.map (B.history t)),
      ∫ p, (actionMeanReward armVec p.1 p.2.1 - actionMeanReward armVec p.1 p.2.2.1)
        ∂(B.postJoint t h) =
      ∑ a : A, postProb (B.postJoint t h) a * postDelta (B.postJoint t h) armVec a := by
  classical
  let κ1 := condDistrib (fun ω ↦ (B.θ ω, B.optimalArm ω)) (B.history t) P
  let κ2 := condDistrib (B.act t) (B.history t) P
  let e : (EuclideanSpace ℝ (Fin d) × A) × A ≃ᵐ BaseTuple d A := MeasurableEquiv.prodAssoc
  have hcond : P.map (fun ω ↦ (B.history t ω, (B.θ ω, B.optimalArm ω), B.act t ω)) =
      (P.map (B.history t)) ⊗ₘ (κ1 ×ₖ κ2) := by
    rw [Measure.compProd_eq_comp_prod]
    have h1 := (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib
      (B.hθ_meas.prodMk B.hopt_meas) (B.hact_meas t)
      (measurable_historyWithOffline B.hD₀_meas
        (fun s ↦ (B.hact_meas s).prodMk (B.hrew_meas s)) t.val (le_of_lt t.isLt))).1
      (B.hcond_indep t)
    simpa only [← B.history_def t] using h1
  have hcomp : P.map (fun ω ↦ (B.history t ω, (B.θ ω, B.optimalArm ω, B.act t ω))) =
      (P.map (B.history t)) ⊗ₘ ((κ1 ×ₖ κ2).map e) := by
    rw [show P.map (fun ω ↦ (B.history t ω, (B.θ ω, B.optimalArm ω, B.act t ω))) =
        (P.map (fun ω ↦ (B.history t ω, (B.θ ω, B.optimalArm ω), B.act t ω))).map
          (Prod.map id e) by
        rw [Measure.map_map (measurable_id.prodMap e.measurable)
          ((B.measurable_history t).prodMk ((B.hθ_meas.prodMk B.hopt_meas).prodMk
            (B.hact_meas t)))]; rfl,
      hcond, Measure.compProd_map e.measurable]
  have hbase_eq : B.postBase t =ᵐ[P.map (B.history t)] (κ1 ×ₖ κ2).map e := by
    rw [show B.postBase t =
        condDistrib (fun ω ↦ (B.θ ω, B.optimalArm ω, B.act t ω)) (B.history t) P from
      funext (B.postBase_def t)]
    exact condDistrib_ae_eq_of_measure_eq_compProd (B.measurable_history t).aemeasurable
      (B.hθ_meas.prodMk (B.hopt_meas.prodMk (B.hact_meas t))).aemeasurable hcomp
  have hm_act :
      (condDistrib (fun ω ↦ (B.θ ω, B.optimalArm ω, B.act t ω)) (B.history t) P).map
        (fun q ↦ q.2.2) =ᵐ[P.map (B.history t)]
      condDistrib (B.act t) (B.history t) P :=
    (condDistrib_comp (μ := P) (B.measurable_history t).aemeasurable
      (B.hθ_meas.prodMk (B.hopt_meas.prodMk (B.hact_meas t))).aemeasurable
      (measurable_snd.comp measurable_snd)).symm
  have hm_opt :
      (condDistrib (fun ω ↦ (B.θ ω, B.optimalArm ω, B.act t ω)) (B.history t) P).map
        (fun q ↦ q.2.1) =ᵐ[P.map (B.history t)]
      condDistrib B.optimalArm (B.history t) P :=
    (condDistrib_comp (μ := P) (B.measurable_history t).aemeasurable
      (B.hθ_meas.prodMk (B.hopt_meas.prodMk (B.hact_meas t))).aemeasurable
      (measurable_fst.comp measurable_snd)).symm
  have hmatch_h : condDistrib (B.act t) (B.history t) P =ᵐ[P.map (B.history t)]
      condDistrib B.optimalArm (B.history t) P := by
    rw [B.history_def]; exact B.hprob_match t
  have hnoise_meas : Measurable (B.noise t) := by
    rw [show B.noise t = fun ω ↦ B.rew t ω - actionMeanReward armVec (B.θ ω) (B.act t ω) from
      funext (B.noise_def t)]
    exact (B.hrew_meas t).sub ((measurable_arm_pair armVec).comp (B.hθ_meas.prodMk (B.hact_meas t)))
  filter_upwards [postJoint_eq_map_noise_prod B t, hbase_eq, hm_act, hm_opt, hmatch_h,
    ae_postJoint_integrable_norm B t] with h hdis hbase hact hopt hmatch hnorm_h
  have := isProbabilityMeasure_postJoint B t h
  have := isProbabilityMeasure_postBase B t h
  let μ := B.postJoint t h; let β := B.postBase t h; let ν := P.map (B.noise t)
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hnoise_meas MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let f : BaseTuple d A × ℝ → JointTuple d A :=
    fun p ↦ (p.1.1, p.1.2.1, p.1.2.2, actionMeanReward armVec p.1.1 p.1.2.2 + p.2)
  have hf_meas : Measurable f :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
          (((measurable_arm_pair armVec).comp ((measurable_fst.comp measurable_fst).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_fst)))).add measurable_snd)))
  let proj : JointTuple d A → BaseTuple d A := fun p ↦ (p.1, p.2.1, p.2.2.1)
  have hproj_meas : Measurable proj := measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hμ_base : μ.map proj = β := by
    rw [show μ = (β.prod ν).map f from hdis, Measure.map_map hproj_meas hf_meas]
    change (β.prod ν).map Prod.fst = β
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_e : β = ((κ1 h).prod (κ2 h)).map e := by
    dsimp only [β]; rw [hbase, Kernel.map_apply _ e.measurable, Kernel.prod_apply]
  have hind_θ_act : IndepFun (Prod.fst : BaseTuple d A → EuclideanSpace ℝ (Fin d))
      (fun q ↦ q.2.2) β := by
    have hprod_eq : β.map (fun q ↦ ((q.1, q.2.1), q.2.2)) =
        (β.map (fun q ↦ (q.1, q.2.1))).prod (β.map (fun q ↦ q.2.2)) := by
      have hlhs : β.map (fun q ↦ ((q.1, q.2.1), q.2.2)) = (κ1 h).prod (κ2 h) := by
        rw [hmap_e, show (fun q : BaseTuple d A ↦ ((q.1, q.2.1), q.2.2)) = e.symm from rfl,
          Measure.map_map e.symm.measurable e.measurable]
        simp
      have h1 : β.map (fun q ↦ (q.1, q.2.1)) = κ1 h := by
        have hm1 : Measurable (fun q : BaseTuple d A ↦ (q.1, q.2.1)) :=
          measurable_fst.prodMk (measurable_fst.comp measurable_snd)
        rw [hmap_e, Measure.map_map hm1 e.measurable]
        change ((κ1 h).prod (κ2 h)).map Prod.fst = κ1 h
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      have h2 : β.map (fun q ↦ q.2.2) = κ2 h := by
        have hm2 : Measurable (fun q : BaseTuple d A ↦ q.2.2) :=
          measurable_snd.comp measurable_snd
        rw [hmap_e, Measure.map_map hm2 e.measurable]
        change ((κ1 h).prod (κ2 h)).map Prod.snd = κ2 h
        rw [Measure.map_snd_prod, measure_univ, one_smul]
      rw [hlhs, h1, h2]
    exact ((indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).aemeasurable
      (measurable_snd.comp measurable_snd).aemeasurable).2 hprod_eq).comp
      measurable_fst measurable_id
  have hprob_match : ∀ a : A, μ.real {p | p.2.2.1 = a} = μ.real {p | p.2.1 = a} := fun a ↦ by
    have hm1 : Measurable (fun q : BaseTuple d A ↦ q.2.2) := measurable_snd.comp measurable_snd
    have hm2 : Measurable (fun q : BaseTuple d A ↦ q.2.1) := measurable_fst.comp measurable_snd
    have h1 : μ.real {p | p.2.2.1 = a} = (β.map (fun q ↦ q.2.2)).real {a} := by
      rw [map_measureReal_apply hm1 (measurableSet_singleton a),
        ← hμ_base, map_measureReal_apply hproj_meas (hm1 (measurableSet_singleton a))]
      rfl
    have h2 : μ.real {p | p.2.1 = a} = (β.map (fun q ↦ q.2.1)).real {a} := by
      rw [map_measureReal_apply hm2 (measurableSet_singleton a),
        ← hμ_base, map_measureReal_apply hproj_meas (hm2 (measurableSet_singleton a))]
      rfl
    have hact' : β.map (fun q ↦ q.2.2) = condDistrib (B.act t) (B.history t) P h := by
      dsimp only [β]
      rw [B.postBase_def, ← Kernel.map_apply _ hm1]
      exact hact
    have hopt' : β.map (fun q ↦ q.2.1) = condDistrib B.optimalArm (B.history t) P h := by
      dsimp only [β]
      rw [B.postBase_def, ← Kernel.map_apply _ hm2]
      exact hopt
    rw [h1, h2, hact', hopt', hmatch]
  have hint_arm :
      ∀ a : A, Integrable (fun p : JointTuple d A ↦ actionMeanReward armVec p.1 a) μ :=
    fun a ↦ integrable_abs_le_const_mul measurable_fst
      (continuous_const.inner continuous_id).measurable hnorm_h _
      (fun p ↦ abs_arm_le armVec p.1 a)
  have hint_opt : Integrable (fun p : JointTuple d A ↦ actionMeanReward armVec p.1 p.2.1) μ :=
    integrable_abs_le_const_mul (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      (measurable_arm_pair armVec) hnorm_h _ (fun p ↦ abs_arm_le armVec p.1 p.2.1)
  have hint_act : Integrable (fun p : JointTuple d A ↦ actionMeanReward armVec p.1 p.2.2.1) μ :=
    integrable_abs_le_const_mul
      (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      (measurable_arm_pair armVec) hnorm_h _ (fun p ↦ abs_arm_le armVec p.1 p.2.2.1)
  have hS_opt : ∀ a : A, MeasurableSet {q : JointTuple d A | q.2.1 = a} :=
    fun a ↦ (measurable_fst.comp measurable_snd) (measurableSet_singleton a)
  have hS_act : ∀ a : A, MeasurableSet {q : JointTuple d A | q.2.2.1 = a} :=
    fun a ↦ (measurable_fst.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton a)
  have hsplit_opt : ∫ p, actionMeanReward armVec p.1 p.2.1 ∂μ =
      ∑ a : A, postProb μ a * postCondMean μ armVec a := by
    rw [show (fun p : JointTuple d A ↦ actionMeanReward armVec p.1 p.2.1) =
        fun p ↦ ∑ a : A, ({q : JointTuple d A | q.2.1 = a}).indicator
          (fun q ↦ actionMeanReward armVec q.1 a) p by
        ext p; rw [eq_comm, Finset.sum_eq_single p.2.1]
        · simp
        · intro a _ ha; simp [Ne.symm ha]
        · intro hp; exact absurd (Finset.mem_univ _) hp,
      integral_finset_sum_b Finset.univ fun a _ ↦ (hint_arm a).indicator (hS_opt a)]
    exact Finset.sum_congr rfl fun a _ ↦ (postProb_mul_postCondMean_eq μ armVec a).symm
  have hsplit_act : ∫ p, actionMeanReward armVec p.1 p.2.2.1 ∂μ =
      ∑ a : A, postProb μ a * postMean μ armVec a := by
    rw [show (fun p : JointTuple d A ↦ actionMeanReward armVec p.1 p.2.2.1) =
        fun p ↦ ∑ a : A, ({q : JointTuple d A | q.2.2.1 = a}).indicator
          (fun q ↦ actionMeanReward armVec q.1 a) p by
        ext p; rw [eq_comm, Finset.sum_eq_single p.2.2.1]
        · simp
        · intro a _ ha; simp [Ne.symm ha]
        · intro hp; exact absurd (Finset.mem_univ _) hp,
      integral_finset_sum_b Finset.univ fun a _ ↦ (hint_arm a).indicator (hS_act a)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hS : MeasurableSet {q : JointTuple d A | q.2.2.1 = a} := hS_act a
    rw [integral_indicator hS, postMean_def]
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := {q | q.2.2.1 = a})) with h0 | hpos
    · have hμ0 : μ {q | q.2.2.1 = a} = 0 := by
        rw [Measure.real_def] at h0
        have h0' := h0.symm
        rw [ENNReal.toReal_eq_zero_iff] at h0'
        exact h0'.resolve_right (measure_ne_top μ _)
      have hp0 : postProb μ a = 0 := by rw [postProb_def, ← hprob_match a, ← h0]
      rw [Measure.restrict_eq_zero.mpr hμ0, integral_zero_measure, hp0, zero_mul]
    · have hS_β : MeasurableSet {q : BaseTuple d A | q.2.2 = a} :=
        (measurable_snd.comp measurable_snd) (measurableSet_singleton a)
      have ha_ne0 : β {q | q.2.2 = a} ≠ 0 := fun h0 ↦ by
        have h1 : μ.real {p | p.2.2.1 = a} = β.real {q | q.2.2 = a} := by
          rw [← hμ_base, map_measureReal_apply hproj_meas hS_β]; rfl
        rw [h1, Measure.real_def, h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl _ hpos
      have hm_a : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ actionMeanReward armVec x a) :=
        (continuous_const.inner continuous_id).measurable
      have hm_base : Measurable (fun q : BaseTuple d A ↦ actionMeanReward armVec q.1 a) :=
        hm_a.comp measurable_fst
      have hcond_θ : (β[| {q | q.2.2 = a}]).map Prod.fst = β.map Prod.fst := by
        ext s hs; rw [Measure.map_apply measurable_fst hs, Measure.map_apply measurable_fst hs,
          cond_apply hS_β, show β ({q | q.2.2 = a} ∩ Prod.fst ⁻¹' s) =
            β (Prod.fst ⁻¹' s) * β {q | q.2.2 = a} by
            rw [Set.inter_comm]
            exact (indepFun_iff_measure_inter_preimage_eq_mul.1 hind_θ_act) s {a} hs
              (measurableSet_singleton a),
          ← mul_assoc, mul_right_comm, ENNReal.inv_mul_cancel ha_ne0 (measure_ne_top β _),
          one_mul]
      have h1 : ∫ p in {p | p.2.2.1 = a}, actionMeanReward armVec p.1 a ∂μ =
          ∫ q in {q | q.2.2 = a}, actionMeanReward armVec q.1 a ∂β := by
        rw [← hμ_base, setIntegral_map hS_β hm_base.aestronglyMeasurable hproj_meas.aemeasurable]
        rfl
      have h2 : ∫ p, actionMeanReward armVec p.1 a ∂μ =
          ∫ q, actionMeanReward armVec q.1 a ∂β := by
        rw [← hμ_base, integral_map hproj_meas.aemeasurable hm_base.aestronglyMeasurable]
      have h3 : (∫ q in {q | q.2.2 = a}, actionMeanReward armVec q.1 a ∂β) /
          β.real {q | q.2.2 = a} = ∫ q, actionMeanReward armVec q.1 a ∂β := by
        have hl : (∫ q in {q | q.2.2 = a}, actionMeanReward armVec q.1 a ∂β) /
            β.real {q | q.2.2 = a} =
            ∫ x, actionMeanReward armVec x a ∂((β[| {q | q.2.2 = a}]).map Prod.fst) := by
          rw [integral_map measurable_fst.aemeasurable hm_a.aestronglyMeasurable,
            ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
            inv_mul_eq_div, Measure.real_def]
        rw [hl, hcond_θ, integral_map measurable_fst.aemeasurable hm_a.aestronglyMeasurable]
      have hμ_β : μ.real {p | p.2.2.1 = a} = β.real {q | q.2.2 = a} := by
        rw [← hμ_base, map_measureReal_apply hproj_meas hS_β]; rfl
      have hβ_pos : 0 < β.real {q | q.2.2 = a} := hμ_β ▸ hpos
      rw [h1, h2, ← h3, postProb_def, ← hprob_match a, hμ_β, ← mul_div_assoc,
        mul_comm (β.real {q | q.2.2 = a}), mul_div_assoc, div_self hβ_pos.ne', mul_one]
  rw [integral_sub hint_opt hint_act, hsplit_opt, hsplit_act, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [postDelta_def, mul_sub]

/-- **Bayesian regret decomposition** (`appendix.tex`, Eq. `eqn:reg_decomp1`). -/
theorem bayesianRegret_eq_sum_in_add_out [DecidableEq A]
    (B : ThompsonSamplingBandit Ω D0 A T P armVec)
    (Ufn : D0 → Finset A) (hU_meas : ∀ a : A, MeasurableSet {d : D0 | a ∈ Ufn d}) :
    bayesianRegret T armVec B.θ B.optimalArm B.rew P =
      (∑ t : Fin T, ∫ ω, (∑ a ∈ Ufn (B.D₀ ω),
        postProb (B.postJoint t (B.history t ω)) a *
          postDelta (B.postJoint t (B.history t ω)) armVec a) ∂P) +
      (∑ t : Fin T, ∫ ω, (∑ a ∈ Finset.univ \ Ufn (B.D₀ ω),
        postProb (B.postJoint t (B.history t ω)) a *
          postDelta (B.postJoint t (B.history t ω)) armVec a) ∂P) := by
  have hint_opt : Integrable (fun ω ↦ actionMeanReward armVec (B.θ ω) (B.optimalArm ω)) P :=
    integrable_abs_le_const_mul (B.hθ_meas.prodMk B.hopt_meas) (measurable_arm_pair armVec)
      B.hθ_int _ (fun ω ↦ abs_arm_le armVec (B.θ ω) (B.optimalArm ω))
  have hint_act : ∀ t : Fin T, Integrable (fun ω ↦ actionMeanReward armVec (B.θ ω) (B.act t ω)) P :=
    fun t ↦ integrable_abs_le_const_mul (B.hθ_meas.prodMk (B.hact_meas t))
      (measurable_arm_pair armVec) B.hθ_int _ (fun ω ↦ abs_arm_le armVec (B.θ ω) (B.act t ω))
  rw [bayesianRegret_eq_sum T armVec B.θ B.optimalArm B.rew P
    (fun t ↦ hint_opt.sub (B.hrew_int t)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hstep1 : ∫ ω, (actionMeanReward armVec (B.θ ω) (B.optimalArm ω) - B.rew t ω) ∂P =
      ∫ ω, (actionMeanReward armVec (B.θ ω) (B.optimalArm ω) -
        actionMeanReward armVec (B.θ ω) (B.act t ω)) ∂P := by
    have hnoise_eq : B.noise t =
        fun ω ↦ B.rew t ω - actionMeanReward armVec (B.θ ω) (B.act t ω) :=
      funext (B.noise_def t)
    have hnoise_int : Integrable (B.noise t) P := by
      rw [hnoise_eq]; exact (B.hrew_int t).sub (hint_act t)
    have hnoise_mean : ∫ ω, B.noise t ω ∂P = 0 := by
      rw [hnoise_eq]; exact B.hnoise_mean t
    have hdiff_int : Integrable (fun ω ↦ actionMeanReward armVec (B.θ ω) (B.optimalArm ω) -
        actionMeanReward armVec (B.θ ω) (B.act t ω)) P := hint_opt.sub (hint_act t)
    rw [show (fun ω ↦ actionMeanReward armVec (B.θ ω) (B.optimalArm ω) - B.rew t ω) =
        fun ω ↦ (actionMeanReward armVec (B.θ ω) (B.optimalArm ω) -
          actionMeanReward armVec (B.θ ω) (B.act t ω)) - B.noise t ω by
        ext ω; rw [B.noise_def]; ring,
      integral_sub hdiff_int hnoise_int, hnoise_mean, sub_zero]
  let g_diff : HistTuple D0 A t.val × JointTuple d A → ℝ :=
    fun z ↦ actionMeanReward armVec z.2.1 z.2.2.1 - actionMeanReward armVec z.2.1 z.2.2.2.1
  have hg_meas : Measurable g_diff :=
    ((measurable_arm_pair armVec).comp
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))).sub
      ((measurable_arm_pair armVec).comp
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have hg_int : Integrable g_diff
      ((P.map (B.history t)) ⊗ₘ condDistrib (B.jointTuple t) (B.history t) P) := by
    rw [← compProd_history_postJoint B t]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable
      ((B.measurable_history t).prodMk (B.measurable_jointTuple t)).aemeasurable).mpr
      (hint_opt.sub (hint_act t))
  have hm_all : Measurable (fun h : HistTuple D0 A t.val ↦
      ∑ a : A, postProb (B.postJoint t h) a * postDelta (B.postJoint t h) armVec a) :=
    Finset.measurable_sum Finset.univ fun a _ ↦ measurable_postProb_mul_postDelta B t a
  have hstep2 : ∫ ω, (actionMeanReward armVec (B.θ ω) (B.optimalArm ω) -
      actionMeanReward armVec (B.θ ω) (B.act t ω)) ∂P =
      ∫ ω, (∑ a : A, postProb (B.postJoint t (B.history t ω)) a *
        postDelta (B.postJoint t (B.history t ω)) armVec a) ∂P := by
    calc ∫ ω, (actionMeanReward armVec (B.θ ω) (B.optimalArm ω) -
            actionMeanReward armVec (B.θ ω) (B.act t ω)) ∂P
        = ∫ z, g_diff z ∂(P.map fun ω ↦ (B.history t ω, B.jointTuple t ω)) :=
          (integral_map ((B.measurable_history t).prodMk
            (B.measurable_jointTuple t)).aemeasurable hg_meas.aestronglyMeasurable).symm
      _ = ∫ h, (∫ p, g_diff (h, p) ∂(B.postJoint t h)) ∂(P.map (B.history t)) := by
          simp_rw [postJoint_eq_condDistrib]
          rw [compProd_history_postJoint B t, Measure.integral_compProd hg_int]
      _ = ∫ h, (∑ a : A, postProb (B.postJoint t h) a * postDelta (B.postJoint t h) armVec a)
            ∂(P.map (B.history t)) :=
          integral_congr_ae (postJoint_regret_eq_sum_postDelta_ae B t)
      _ = ∫ ω, (∑ a : A, postProb (B.postJoint t (B.history t ω)) a *
            postDelta (B.postJoint t (B.history t ω)) armVec a) ∂P :=
          integral_map (B.measurable_history t).aemeasurable hm_all.aestronglyMeasurable
  have hcompl_meas : ∀ a : A, MeasurableSet {d : D0 | a ∈ Finset.univ \ Ufn d} := fun a ↦ by
    convert (hU_meas a).compl using 1; ext d; simp
  rw [hstep1, hstep2, show (fun ω ↦ ∑ a : A, postProb (B.postJoint t (B.history t ω)) a *
        postDelta (B.postJoint t (B.history t ω)) armVec a) =
      fun ω ↦ (∑ a ∈ Ufn (B.D₀ ω), postProb (B.postJoint t (B.history t ω)) a *
        postDelta (B.postJoint t (B.history t ω)) armVec a) +
      (∑ a ∈ Finset.univ \ Ufn (B.D₀ ω), postProb (B.postJoint t (B.history t ω)) a *
        postDelta (B.postJoint t (B.history t ω)) armVec a) by
      ext ω; rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)],
    integral_add (integrable_subset_regret B t Ufn hU_meas)
      (integrable_subset_regret B t (fun d ↦ Finset.univ \ Ufn d) hcompl_meas)]

/-- **Theorem 4.4, bounded-amplitude form** (`theory.tex`, `thm:main_general`). -/
theorem bayesianRegret_ts_le_of_informativeSet (B : ThompsonSamplingBandit Ω D0 A T P armVec)
    (Ufn : D0 → Finset A) (hU_meas : ∀ a : A, MeasurableSet {d : D0 | a ∈ Ufn d})
    (hU_nonempty : ∀ d : D0, 1 ≤ (Ufn d).card)
    {ε C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hinfo : IsInformativeSet (fun ω ↦ Ufn (B.D₀ ω)) B.optimalArm P ε)
    (hrange : ∀ᵐ ω ∂P, ∀ a : A, |actionMeanReward armVec (B.θ ω) a| ≤ C₁ / 2) :
    bayesianRegret T armVec B.θ B.optimalArm B.rew P ≤
      Real.sqrt (2 * (B.totalVarProxy : ℝ) * (T : ℝ) *
        (∫ ω, ((Ufn (B.D₀ ω)).card : ℝ) ∂P) *
        (Real.log (∫ ω, ((Ufn (B.D₀ ω)).card : ℝ) ∂P) +
          ε * Real.log ((Fintype.card A : ℝ) / ε) + ε)) + C₁ * (T : ℝ) * ε := by
  classical
  rw [bayesianRegret_eq_sum_in_add_out B Ufn hU_meas]
  exact add_le_add (informativeSet_in_regret_le B Ufn hU_meas hU_nonempty hinfo)
    (informativeSet_out_regret_le_of_ae_range_le B Ufn hU_meas hC₁ hinfo hrange)

/-- **Theorem 4.4, Gaussian $K$-armed bandit form** (`theory.tex`, `thm:main_general` and §4.3). -/
theorem bayesianRegret_ts_gaussian_le_of_informativeSet
    {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    (B : ThompsonSamplingBandit Ω D0 (Fin K) T P (stdBasisArm K))
    (Ufn : D0 → Finset (Fin K)) (hU_meas : ∀ a : Fin K, MeasurableSet {d : D0 | a ∈ Ufn d})
    (hU_nonempty : ∀ d : D0, 1 ≤ (Ufn d).card)
    {ε : ℝ} (hinfo : IsInformativeSet (fun ω ↦ Ufn (B.D₀ ω)) B.optimalArm P ε)
    (hθ_law : ∀ k : Fin K, HasLaw (fun ω ↦ (B.θ ω).ofLp k) (gaussianReal 0 1) P) :
    bayesianRegret T (stdBasisArm K) B.θ B.optimalArm B.rew P ≤
      Real.sqrt (2 * (B.totalVarProxy : ℝ) * (T : ℝ) *
        (∫ ω, ((Ufn (B.D₀ ω)).card : ℝ) ∂P) *
        (Real.log (∫ ω, ((Ufn (B.D₀ ω)).card : ℝ) ∂P) +
          ε * Real.log ((K : ℝ) / ε) + ε)) +
        2 * (T : ℝ) * ε * Real.sqrt (2 * Real.log ((K : ℝ) / ε)) := by
  rw [bayesianRegret_eq_sum_in_add_out B Ufn hU_meas]
  have h1 := informativeSet_in_regret_le B Ufn hU_meas hU_nonempty hinfo
  simp only [Fintype.card_fin] at h1
  exact add_le_add h1 (informativeSet_out_regret_le_of_gaussian hK B Ufn hU_meas hinfo hθ_law)

/-- **Remark (`theory.tex`, lines 90–92)**: instantiating Theorem 4.4 with $\mathcal{U} =
\mathcal{A}$ ($\varepsilon = 0$) yields the prior-free Bayesian regret bound
$\mathfrak{BR}_T(\pi^{\mathrm{TS}}) \le \sqrt{2(v_\theta + v_\eta) T |\mathcal{A}| \log
|\mathcal{A}|}$. -/
theorem bayesianRegret_ts_prior_free_le (B : ThompsonSamplingBandit Ω D0 A T P armVec) :
    bayesianRegret T armVec B.θ B.optimalArm B.rew P ≤
      Real.sqrt (2 * (B.totalVarProxy : ℝ) * (T : ℝ) *
        (Fintype.card A : ℝ) * Real.log (Fintype.card A : ℝ)) := by
  classical
  let Ufn : D0 → Finset A := fun _ ↦ Finset.univ
  have hU_meas : ∀ a : A, MeasurableSet {d : D0 | a ∈ Ufn d} := fun _ ↦ by simp [Ufn]
  have hinfo : IsInformativeSet (fun ω ↦ Ufn (B.D₀ ω)) B.optimalArm P 0 :=
    isInformativeSet_univ B.optimalArm P le_rfl zero_le_one
  rw [bayesianRegret_eq_sum_in_add_out B Ufn hU_meas]
  have hout : ∑ t : Fin T, ∫ ω, (∑ a ∈ Finset.univ \ Ufn (B.D₀ ω),
      postProb (B.postJoint t (B.history t ω)) a *
        postDelta (B.postJoint t (B.history t ω)) armVec a) ∂P = 0 := by
    dsimp only [Ufn]; simp
  have hin := informativeSet_in_regret_le B Ufn hU_meas (fun _ ↦ Fintype.card_pos) hinfo
  have hcard : ∫ ω, ((Ufn (B.D₀ ω)).card : ℝ) ∂P = (Fintype.card A : ℝ) := by
    dsimp only [Ufn]; simp
  rw [hcard, div_zero, Real.log_zero, mul_zero, add_zero, add_zero] at hin; linarith

end GeneralRegret

end Papers.arxiv_2302_03319
