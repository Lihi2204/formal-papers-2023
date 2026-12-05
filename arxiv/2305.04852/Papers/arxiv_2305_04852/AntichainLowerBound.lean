module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Henry W. J. Reeve,
   Timothy I. Cannings, Richard J. Samworth, "Isotonic subgroup selection", arXiv:2305.04852
   (v1), https://arxiv.org/abs/2305.04852. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04852.LowerBoundBase

import PaperLib.InformationTheory.KullbackLeibler.GaussianShiftTesting
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Confidence-Dependent and Parametric Antichain Regret Lower Bounds

This module formalizes the uniform-marginal antichain minimax lower bounds from Appendix A.3 of
Müller, Reeve, Cannings, and Samworth (`arXiv:2305.04852v1`), proving Proposition 12
(`exists_prop_lowerBound_alpha_multivariate`, `prop_lowerBound_alpha_multivariate`) via Gaussian
shift testing on hypercube lattice cells and Proposition 16 (`exists_prop_lowerBoundParametric`,
`prop_lowerBoundParametric`, unconditional for all `\theta > 1`) via hypercube Assouad coupling,
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04852».emptySelectionRule`,
  `Papers.«arxiv-2305.04852».mem_typeIControlSets_emptySelectionRule`,
  `Papers.«arxiv-2305.04852».nonempty_typeIControlSets`,
  `Papers.«arxiv-2305.04852».sum_gridCell_disjoint_prob_le_expectedRegret`:
  trivial Borel selection rule, nonemptiness of Type I error control families, and cell-disjoint
  expected regret additivity on `antichainLaw`.
* `Papers.«arxiv-2305.04852».exists_prop_lowerBound_alpha_multivariate`,
  `Papers.«arxiv-2305.04852».prop_lowerBound_alpha_multivariate`:
  confidence-dependent multivariate maximin regret lower bound (Proposition 12).
* `Papers.«arxiv-2305.04852».exists_prop_lowerBoundParametric`,
  `Papers.«arxiv-2305.04852».prop_lowerBoundParametric`:
  unconditional parametric minimax regret lower bound `(c / d) n^{-1/d}` for all `\theta > 1`
  (Proposition 16).

## Source correspondence

* Appendix A.3 (`ISS.tex` lines 1445–1760):
  - Proposition 12 (`\label{prop:lowerBound_alpha_multivariate}`).
  - Proposition 16 (`\label{prop:lowerBoundParametric}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_04852

noncomputable section


/-! ### Section 1: Nonemptiness, Boundedness, and Cell-Disjoint Regret Additivity -/

private lemma measurableSet_superLevelSet_regFun_local {d : ℕ} (P : CovariateResponseLaw d)
    (τ : ℝ) : MeasurableSet (superLevelSet τ P.regFun) := by
  rw [superLevelSet_def, show P.regFun = fun x ↦ ∫ y, y ∂(P.cond x) from
    funext (CovariateResponseLaw.regFun_def P)]
  exact measurableSet_le measurable_const stronglyMeasurable_id.integral_kernel.measurable

/-- Trivial data-dependent selection rule returning the empty set on every sample. -/
def emptySelectionRule {d n : ℕ} : Sample d n → Set (Fin d → ℝ) := fun _ ↦ ∅

lemma emptySelectionRule_def {d n : ℕ} :
    emptySelectionRule (d := d) (n := n) = fun _ ↦ ∅ := by rfl

@[simp] lemma emptySelectionRule_apply {d n : ℕ} (𝒟 : Sample d n) : emptySelectionRule 𝒟 = ∅ := by
  rfl

/-- The constant empty selection rule satisfies all Borel selection measurability conditions. -/
theorem isBorelSelectionRule_emptySelectionRule {d n : ℕ} :
    IsBorelSelectionRule (emptySelectionRule (d := d) (n := n)) := by
  rw [isBorelSelectionRule_def]; refine ⟨fun _ ↦ .empty, ?_, fun _ _ ↦ ?_⟩
  · convert MeasurableSet.empty using 1; ext ⟨𝒟, x⟩; simp
  · convert MeasurableSet.empty using 1; ext 𝒟; simp

/-- `emptySelectionRule` controls Type I error at any level `\alpha \ge 0` across `Fam`. -/
theorem mem_typeIControlSets_emptySelectionRule {d n : ℕ} (τ : ℝ) {α : ℝ} (hα : 0 ≤ α)
    {Fam : Set (CovariateResponseLaw d)} (hFam : ∀ P ∈ Fam, IsJointProbLaw P) :
    emptySelectionRule ∈ typeIControlSets n τ α Fam := by
  rw [mem_typeIControlSets_iff]; refine ⟨isBorelSelectionRule_emptySelectionRule, fun P hP ↦ ?_⟩
  let _ := (hFam P hP).isProbabilityMeasure_sampleMeasure n
  rw [show {𝒟 : Sample d n | emptySelectionRule 𝒟 ⊆ superLevelSet τ P.regFun} = Set.univ by
    ext 𝒟; simp, probReal_univ]; linarith

/-- `emptySelectionRule` belongs to `upperHullControlSets n m hm τ α Fam` for `\alpha \ge 0`. -/
theorem emptySelectionRule_mem_upperHullControlSets {d n m : ℕ} (hm : m ≤ n) (τ : ℝ) {α : ℝ}
    (hα : 0 ≤ α) {Fam : Set (CovariateResponseLaw d)} (hFam : ∀ P ∈ Fam, IsJointProbLaw P) :
    emptySelectionRule ∈ upperHullControlSets n m hm τ α Fam :=
  mem_upperHullControlSets_iff.mpr ⟨mem_typeIControlSets_emptySelectionRule τ hα hFam,
    fun _ _ ↦ Eventually.of_forall fun _ ↦ ⟨∅, by simp⟩⟩

/-- `typeIControlSets n τ α Fam` is nonempty whenever `0 \le \alpha`. -/
theorem nonempty_typeIControlSets {d n : ℕ} (τ : ℝ) {α : ℝ} (hα : 0 ≤ α)
    {Fam : Set (CovariateResponseLaw d)} (hFam : ∀ P ∈ Fam, IsJointProbLaw P) :
    Nonempty ↑(typeIControlSets n τ α Fam) :=
  ⟨⟨emptySelectionRule, mem_typeIControlSets_emptySelectionRule τ hα hFam⟩⟩

/-- `classMon d σ ∩ classReg d τ γ lam θ` is nonempty for `d \ge 1`, `\gamma, \lambda > 0`,
`\theta > 1`. -/
theorem nonempty_classMon_inter_classReg {d : ℕ} (σ τ : ℝ) {γ lam θ : ℝ}
    (hd : 1 ≤ d) (hγ : 0 < γ) (hlam : 0 < lam) (hθ : 1 < θ) :
    Nonempty ↑(classMon d σ ∩ classReg d τ γ lam θ) :=
  ⟨⟨antichainLaw d 1 σ τ γ lam ∅ ∅, antichainLaw_mem_classMon_inter_classReg σ τ hd le_rfl hγ
    hlam hθ (by simp) (Finset.Subset.refl _)⟩⟩

/-- Expected false-negative regret lies in `[0, 1]` for every joint probability law `P`. -/
theorem expectedRegret_mem_Icc {d n : ℕ} {P : CovariateResponseLaw d} (hP : IsJointProbLaw P)
    (τ : ℝ) (Â : Sample d n → Set (Fin d → ℝ)) :
    (∫ 𝒟, P.marginal.real (superLevelSet τ P.regFun \ Â 𝒟) ∂(P.sampleMeasure n)) ∈
      Set.Icc (0 : ℝ) 1 := by
  let _ := ((isJointProbLaw_def P).mp hP).1; let _ := hP.isProbabilityMeasure_sampleMeasure n
  by_cases hint : Integrable (fun 𝒟 ↦ P.marginal.real (superLevelSet τ P.regFun \ Â 𝒟))
      (P.sampleMeasure n)
  · exact ⟨integral_nonneg fun _ ↦ measureReal_nonneg, (integral_mono hint (integrable_const 1)
      fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans_eq (by simp)⟩
  · rw [integral_undef hint]; exact ⟨le_rfl, zero_le_one⟩

private lemma integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hs_i, hs_e⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_i := hf a (Finset.mem_insert_self a s)
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun _ ↦ Finset.sum_insert ha]
    exact ⟨ha_i.add hs_i, by rw [integral_add ha_i hs_i, hs_e, Finset.sum_insert ha]⟩

/-- Pointwise cell-disjoint regret lower bound on `unitCubeUnif d`. -/
theorem sum_gridCell_disjoint_le_unitCubeUnif_sdiff {d q : ℕ} {τ γ lam : ℝ}
    {W S : Finset (Fin d → Fin q)} (hq : 1 ≤ q) (hlam : 0 < lam)
    (hW : IsAntichain (· ≤ ·) (W : Set (Fin d → Fin q))) (hSW : S ⊆ W) (A : Set (Fin d → ℝ)) :
    ((S.filter (fun j ↦ A ∩ gridCell d q j = ∅)).card : ℝ) * (1 / (q : ℝ) ^ d) ≤
      (unitCubeUnif d).real (superLevelSet τ (antichainRegFun τ γ lam W S) \ A) := by
  classical
  let Smiss := S.filter fun j ↦ A ∩ gridCell d q j = ∅
  rw [← show (unitCubeUnif d).real (⋃ j ∈ Smiss, gridCell d q j) =
      (Smiss.card : ℝ) * (1 / (q : ℝ) ^ d) by
    rw [measureReal_biUnion_finset (fun _ _ _ _ hne ↦ pairwiseDisjoint_gridCell d q hne)
        fun j _ ↦ measurableSet_gridCell d q j,
      Finset.sum_congr rfl fun j _ ↦ unitCubeUnif_real_gridCell hq j, Finset.sum_const,
      nsmul_eq_mul]]
  refine measureReal_mono fun x hx ↦ ?_
  obtain ⟨j, hj_m, hxj⟩ := Set.mem_iUnion₂.mp hx; obtain ⟨hjS, hdisj⟩ := Finset.mem_filter.mp hj_m
  rw [superLevelSet_antichainRegFun hq hlam hW hSW]
  exact ⟨Or.inl (Set.mem_biUnion hjS hxj),
    fun hxA ↦ Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hxA, hxj⟩⟩

private lemma measurableSet_hit_gridCell {d q n : ℕ} {Â : Sample d n → Set (Fin d → ℝ)}
    (hÂ : IsBorelSelectionRule Â) (j : Fin d → Fin q) :
    MeasurableSet {𝒟 : Sample d n | (Â 𝒟 ∩ gridCell d q j).Nonempty} := by
  rw [gridCell_def]; exact measurableSet_inter_pi_Ico_nonempty_of_isBorelSelectionRule hÂ _ _

private lemma one_div_mul_le_card_div_pow {d q : ℕ} {W : Finset (Fin d → Fin q)} {c : ℝ}
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hc : 0 < c) (hW_card : (q : ℝ) ^ (d - 1) / (d : ℝ) ≤ W.card) :
    1 / (c * (d : ℝ) * (q : ℝ)) ≤ (W.card : ℝ) / (c * (q : ℝ) ^ d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [show (q : ℝ) ^ d = (q : ℝ) ^ (d - 1) * (q : ℝ) by rw [← pow_succ, Nat.sub_add_cancel hd]]
  exact (le_of_eq (by field_simp [hd_pos.ne', hq_pos.ne', (pow_pos hq_pos (d - 1)).ne'])).trans
    (div_le_div_of_nonneg_right hW_card (by positivity))

/-- Cell-disjoint expected regret lower bound for `antichainLaw` and any Borel rule `Â`. -/
theorem sum_gridCell_disjoint_prob_le_expectedRegret {d q n : ℕ} (σ τ γ lam : ℝ)
    {W S : Finset (Fin d → Fin q)} (hq : 1 ≤ q) (hlam : 0 < lam)
    (hW : IsAntichain (· ≤ ·) (W : Set (Fin d → Fin q))) (hSW : S ⊆ W)
    {Â : Sample d n → Set (Fin d → ℝ)} (hÂ : IsBorelSelectionRule Â) :
    let P_S := antichainLaw d q σ τ γ lam W S
    (∑ j ∈ S, (1 / (q : ℝ) ^ d) * (P_S.sampleMeasure n).real {𝒟 | Â 𝒟 ∩ gridCell d q j = ∅}) ≤
      ∫ 𝒟, P_S.marginal.real (superLevelSet τ P_S.regFun \ Â 𝒟) ∂(P_S.sampleMeasure n) := by
  classical
  intro P_S; have hP := isJointProbLaw_antichainLaw d q σ τ γ lam W S
  let _ := hP.isProbabilityMeasure_sampleMeasure n
  have hmeas_miss : ∀ j, MeasurableSet {𝒟 : Sample d n | Â 𝒟 ∩ gridCell d q j = ∅} := fun j ↦ by
    rw [show {𝒟 : Sample d n | Â 𝒟 ∩ gridCell d q j = ∅} =
        ({𝒟 : Sample d n | (Â 𝒟 ∩ gridCell d q j).Nonempty})ᶜ by
      ext 𝒟; simp [Set.not_nonempty_iff_eq_empty]]
    exact (measurableSet_hit_gridCell hÂ j).compl
  let f : (Fin d → Fin q) → Sample d n → ℝ := fun j 𝒟 ↦
    (1 / (q : ℝ) ^ d) * ({𝒟' : Sample d n | Â 𝒟' ∩ gridCell d q j = ∅}.indicator 1 𝒟)
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_finset_sum (μ := P_S.sampleMeasure n)
    (f := f) S fun j _ ↦ ((integrable_const (1 : ℝ)).indicator (hmeas_miss j)).const_mul _
  simp_rw [← fun j ↦ (by dsimp [f]; rw [integral_const_mul, integral_indicator_one (hmeas_miss j)] :
    ∫ 𝒟, f j 𝒟 ∂(P_S.sampleMeasure n) =
      (1 / (q : ℝ) ^ d) * (P_S.sampleMeasure n).real {𝒟 | Â 𝒟 ∩ gridCell d q j = ∅})]
  rw [← hsum_eq]; refine integral_mono hsum_int (measurable_regret_of_isBorelSelectionRule hÂ hP
    (measurableSet_superLevelSet_regFun_local P_S τ)).2 fun 𝒟 ↦ ?_
  rw [show (∑ j ∈ S, f j 𝒟) =
      ((S.filter (fun j ↦ Â 𝒟 ∩ gridCell d q j = ∅)).card : ℝ) * (1 / (q : ℝ) ^ d) by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp [f]; by_cases h : Â 𝒟 ∩ gridCell d q j = ∅ <;> simp [h],
    antichainLaw_marginal, antichainLaw_regFun]
  exact sum_gridCell_disjoint_le_unitCubeUnif_sdiff hq hlam hW hSW (Â 𝒟)

/-! ### Section 2: Confidence-Dependent Multivariate Lower Bound -/

private lemma bddBelow_expectedRegret_typeIControlSets {d n : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) (τ α : ℝ) (Fam : Set (CovariateResponseLaw d)) :
    BddBelow (Set.range fun Â : ↑(typeIControlSets n τ α Fam) ↦
      ∫ 𝒟, P.marginal.real (superLevelSet τ P.regFun \ Â.1 𝒟) ∂(P.sampleMeasure n)) :=
  ⟨0, by rintro _ ⟨Â, rfl⟩; exact (expectedRegret_mem_Icc hP τ Â.1).1⟩

private lemma bddAbove_iInf_expectedRegret {d n : ℕ} (τ : ℝ) {α : ℝ} (hα : 0 ≤ α)
    {Fam : Set (CovariateResponseLaw d)} (hFam : ∀ P ∈ Fam, IsJointProbLaw P) :
    BddAbove (Set.range fun P : ↑Fam ↦ ⨅ Â : ↑(typeIControlSets n τ α Fam),
      ∫ 𝒟, P.1.marginal.real (superLevelSet τ P.1.regFun \ Â.1 𝒟) ∂(P.1.sampleMeasure n)) := by
  refine ⟨1, ?_⟩; rintro _ ⟨P, rfl⟩
  let Â₀ : ↑(typeIControlSets n τ α Fam) :=
    ⟨emptySelectionRule, mem_typeIControlSets_emptySelectionRule τ hα hFam⟩
  exact (ciInf_le (bddBelow_expectedRegret_typeIControlSets (hFam P.1 P.2) τ α Fam) Â₀).trans
    (expectedRegret_mem_Icc (hFam P.1 P.2) τ Â₀.1).2

/-- Expected false-negative regret across `Fam` is bounded above by `1` for any rule `Â`. -/
lemma bddAbove_expectedRegret_fam {d n : ℕ} (τ : ℝ)
    {Fam : Set (CovariateResponseLaw d)} (hFam : ∀ P ∈ Fam, IsJointProbLaw P)
    (Â : Sample d n → Set (Fin d → ℝ)) :
    BddAbove (Set.range fun P : ↑Fam ↦
      ∫ 𝒟, P.1.marginal.real (superLevelSet τ P.1.regFun \ Â 𝒟) ∂(P.1.sampleMeasure n)) :=
  ⟨1, by rintro _ ⟨P, rfl⟩; exact (expectedRegret_mem_Icc (hFam P.1 P.2) τ Â).2⟩

private lemma nat_ceil_pos_and_le_two_mul {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ ⌈x⌉₊ ∧ (⌈x⌉₊ : ℝ) ≤ 2 * x :=
  ⟨Nat.ceil_pos.mpr (zero_lt_one.trans_le hx),
    (Nat.ceil_lt_add_one (zero_lt_one.trans_le hx).le).le.trans (by linarith)⟩

private lemma sampleMeasure_hit_gridCell_le_alpha {d q n : ℕ} {σ τ γ lam α : ℝ}
    {W : Finset (Fin d → Fin q)} (j : Fin d → Fin q) (hq : 1 ≤ q) (hlam : 0 < lam)
    (hW : IsAntichain (· ≤ ·) (W : Set (Fin d → Fin q))) (hjW : j ∈ W)
    {Â : Sample d n → Set (Fin d → ℝ)} (hÂ : IsBorelSelectionRule Â)
    (hTypeI : 1 - α ≤ ((antichainLaw d q σ τ γ lam W (W.erase j)).sampleMeasure n).real
      {𝒟 | Â 𝒟 ⊆ superLevelSet τ (antichainLaw d q σ τ γ lam W (W.erase j)).regFun}) :
    ((antichainLaw d q σ τ γ lam W (W.erase j)).sampleMeasure n).real
      {𝒟 | (Â 𝒟 ∩ gridCell d q j).Nonempty} ≤ α := by
  let P₀ := antichainLaw d q σ τ γ lam W (W.erase j)
  let _ := (isJointProbLaw_antichainLaw d q σ τ γ lam W
    (W.erase j)).isProbabilityMeasure_sampleMeasure n
  let E_hit : Set (Sample d n) := {𝒟 | (Â 𝒟 ∩ gridCell d q j).Nonempty}
  have hcompl_ge : 1 - α ≤ (P₀.sampleMeasure n).real E_hitᶜ := hTypeI.trans <|
    measureReal_mono fun 𝒟 hsub ⟨x, hxA, hxj⟩ ↦ by
      have hx_sup : x ∈ superLevelSet τ (antichainRegFun τ γ lam W (W.erase j)) := by
        simpa [P₀, antichainLaw_regFun] using hsub hxA
      rw [superLevelSet_antichainRegFun hq hlam hW (Finset.erase_subset j W)] at hx_sup
      rcases hx_sup with hxS | hxU
      · obtain ⟨k, hk_er, hxk⟩ := Set.mem_iUnion₂.mp hxS
        exact Set.disjoint_left.mp
          (pairwiseDisjoint_gridCell d q (Finset.mem_erase.mp hk_er).1) hxk hxj
      · exact Set.disjoint_left.mp (disjoint_gridCell_upperGridRegion hW hjW) hxj hxU
  rw [probReal_compl_eq_one_sub (measurableSet_hit_gridCell hÂ j)] at hcompl_ge; linarith

private lemma sampleMeasure_miss_gridCell_ge_one_twentieth {d q n : ℕ} {σ τ γ lam α : ℝ}
    {W : Finset (Fin d → Fin q)} {j : Fin d → Fin q} (hq : 1 ≤ q) (hn : 1 ≤ n) (hσ : 0 < σ)
    (hlam : 0 < lam) (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hW : IsAntichain (· ≤ ·) (W : Set (Fin d → Fin q))) (hjW : j ∈ W)
    (hp_ge : 8 / (n : ℝ) ≤ 1 / (q : ℝ) ^ d)
    (hΔ_le : 2 * lam / (q : ℝ) ^ γ ≤ σ / Real.sqrt ((32 / 10 : ℝ) * (n : ℝ) * (1 / (q : ℝ) ^ d)) *
      Real.sqrt (logPlus (1 / (5 * α))))
    {Â : Sample d n → Set (Fin d → ℝ)} (hÂ : IsBorelSelectionRule Â)
    (hTypeI : 1 - α ≤ ((antichainLaw d q σ τ γ lam W (W.erase j)).sampleMeasure n).real
      {𝒟 | Â 𝒟 ⊆ superLevelSet τ (antichainLaw d q σ τ γ lam W (W.erase j)).regFun}) :
    1 / 20 ≤ ((antichainLaw d q σ τ γ lam W W).sampleMeasure n).real
      {𝒟 | Â 𝒟 ∩ gridCell d q j = ∅} := by
  classical
  let P₀ := antichainLaw d q σ τ γ lam W (W.erase j); let P₁ := antichainLaw d q σ τ γ lam W W
  have hP₀ := isJointProbLaw_antichainLaw d q σ τ γ lam W (W.erase j)
  have hP₁ := isJointProbLaw_antichainLaw d q σ τ γ lam W W
  let _ := hP₀.isProbabilityMeasure_sampleMeasure n
  let _ : IsMarkovKernel P₀.cond := ((isJointProbLaw_def P₀).mp hP₀).2
  let _ : IsMarkovKernel P₁.cond := ((isJointProbLaw_def P₁).mp hP₁).2
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let E_hit : Set (Sample d n) := {𝒟 | (Â 𝒟 ∩ gridCell d q j).Nonempty}
  have hsize : (P₀.sampleMeasure n).real {𝒟 | E_hit.indicator (1 : Sample d n → ℝ) 𝒟 = 1} ≤ α := by
    rw [show {𝒟 | E_hit.indicator (1 : Sample d n → ℝ) 𝒟 = 1} = E_hit by
      ext 𝒟; by_cases h : 𝒟 ∈ E_hit <;> simp [h]]
    exact sampleMeasure_hit_gridCell_le_alpha j hq hlam hW hjW hÂ hTypeI
  have hres := gaussian_testing_covariate_shift_zero_ge
    (α := α) (σ := σ) (t := τ - lam / (q : ℝ) ^ γ) (p := 1 / (q : ℝ) ^ d)
    (Δ := 2 * lam / (q : ℝ) ^ γ) (ψ := E_hit.indicator (1 : Sample d n → ℝ))
    ⟨hα.1, by linarith [hα.2]⟩ hσ hn
    ⟨hp_ge, div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast hq)) (by positivity)⟩
    ⟨div_pos (by positivity) (Real.rpow_pos_of_pos hq_pos γ), hΔ_le⟩
    (measurableSet_gridCell d q j) (unitCubeUnif d) (unitCubeUnif_real_gridCell hq j).symm
    P₀.cond P₁.cond
    (fun x hx ↦ by
      rw [show P₀.cond x = _ from antichainLaw_cond_apply d q σ τ γ lam W (W.erase j) x,
        show P₁.cond x = _ from antichainLaw_cond_apply d q σ τ γ lam W W x,
        antichainRegFun_def, antichainRegFun_def,
        show (x ∈ ⋃ k ∈ W.erase j, gridCell d q k) ↔ (x ∈ ⋃ k ∈ W, gridCell d q k) by
          simp only [Set.mem_iUnion, Finset.mem_erase, exists_prop]
          exact ⟨fun ⟨k, ⟨_, hkW⟩, hxk⟩ ↦ ⟨k, hkW, hxk⟩,
            fun ⟨k, hkW, hxk⟩ ↦ ⟨k, ⟨fun h ↦ hx (h ▸ hxk), hkW⟩, hxk⟩⟩])
    (fun x hx ↦ by
      rw [show P₀.cond x = _ from antichainLaw_cond_apply d q σ τ γ lam W (W.erase j) x,
        show P₁.cond x = _ from antichainLaw_cond_apply d q σ τ γ lam W W x,
        antichainRegFun_of_mem_gridCell_of_notMem hW hjW (Finset.notMem_erase j W) hx,
        antichainRegFun_of_mem_gridCell_of_mem hjW hx]
      refine ⟨rfl, ?_⟩; congr 1; field_simp [(Real.rpow_pos_of_pos hq_pos γ).ne']; linarith)
    (measurable_const.indicator (measurableSet_hit_gridCell hÂ j))
    (fun 𝒟 ↦ by by_cases h : 𝒟 ∈ E_hit <;> simp [h])
    (by simpa [CovariateResponseLaw.sampleMeasure_def, CovariateResponseLaw.jointMeasure_def, P₀]
      using hsize)
  rw [← show {𝒟 | E_hit.indicator (1 : Sample d n → ℝ) 𝒟 = 0} = {𝒟 | Â 𝒟 ∩ gridCell d q j = ∅} by
    ext 𝒟; simp only [Set.mem_ofPred_eq, Set.indicator_apply_eq_zero, Pi.one_apply, one_ne_zero,
      imp_false]; exact Set.not_nonempty_iff_eq_empty]
  simpa [CovariateResponseLaw.sampleMeasure_def, CovariateResponseLaw.jointMeasure_def, P₁]
    using hres

private lemma q_one_miss_gridCell_ge_eleven_twelfths {d q n : ℕ} {σ τ γ lam α : ℝ}
    (hq_eq : q = 1) (j0 : Fin d → Fin q) (hσ : 0 < σ) (hlam : 0 < lam)
    (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hn_small : (n : ℝ) < σ ^ 2 / (13 * lam ^ 2) * logPlus (1 / (5 * α)))
    {Â : Sample d n → Set (Fin d → ℝ)} (hÂ : IsBorelSelectionRule Â)
    {W1 : Finset (Fin d → Fin q)} (hW1_eq : W1 = {j0})
    (hTypeI : 1 - α ≤ ((antichainLaw d q σ τ γ lam W1 ∅).sampleMeasure n).real
      {𝒟 | Â 𝒟 ⊆ superLevelSet τ (antichainLaw d q σ τ γ lam W1 ∅).regFun}) :
    1 / 12 ≤ ((antichainLaw d q σ τ γ lam W1 W1).sampleMeasure n).real
      {𝒟 | Â 𝒟 ∩ gridCell d q j0 = ∅} := by
  classical
  subst hq_eq; have hj0_zero : j0 = 0 := Subsingleton.elim _ _; subst hj0_zero
  have hW1 : IsAntichain (· ≤ ·) (W1 : Set (Fin d → Fin 1)) := by subst hW1_eq; simp
  let P₀ := antichainLaw d 1 σ τ γ lam W1 ∅; let P₁ := antichainLaw d 1 σ τ γ lam W1 W1
  have hP₀ := isJointProbLaw_antichainLaw d 1 σ τ γ lam W1 ∅
  have hP₁ := isJointProbLaw_antichainLaw d 1 σ τ γ lam W1 W1
  let _ := hP₀.isProbabilityMeasure_sampleMeasure n
  let _ := hP₁.isProbabilityMeasure_sampleMeasure n
  let E_hit : Set (Sample d n) := {𝒟 | (Â 𝒟 ∩ gridCell d 1 0).Nonempty}
  have hE_hit_m : MeasurableSet E_hit := measurableSet_hit_gridCell hÂ 0
  have her : W1.erase (0 : Fin d → Fin 1) = ∅ := by subst hW1_eq; simp
  have hj0W : (0 : Fin d → Fin 1) ∈ W1 := by subst hW1_eq; simp
  have hsize_hit : (P₀.sampleMeasure n).real E_hit ≤ α := by
    simpa [P₀, E_hit, her] using sampleMeasure_hit_gridCell_le_alpha 0 le_rfl hlam hW1 hj0W hÂ
      (by simpa [her] using hTypeI)
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_ne : v ≠ 0 := fun h0 ↦ (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h0)
  let MX := Measure.pi fun _ : Fin n ↦ unitCubeUnif d
  have hae_cell : ∀ᵐ x ∂MX, ∀ i : Fin n, x i ∈ gridCell d 1 0 := eventually_all.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ unitCubeUnif d) i).quasiMeasurePreserving.ae
      (by rw [ae_iff, ← measureReal_eq_zero_iff]
          change (unitCubeUnif d).real (gridCell d 1 0)ᶜ = 0
          rw [probReal_compl_eq_one_sub (measurableSet_gridCell d 1 0),
            unitCubeUnif_real_gridCell le_rfl 0]; simp)
  let f : (Fin n → ℝ) → ℝ := fun y ↦
    ∫ x, E_hit.indicator (1 : Sample d n → ℝ) (fun i ↦ (x i, y i)) ∂MX
  have hind_meas : Measurable (fun q : (Fin n → (Fin d → ℝ)) × (Fin n → ℝ) ↦
      E_hit.indicator (1 : Sample d n → ℝ) (fun i ↦ (q.1 i, q.2 i))) :=
    (measurable_const.indicator hE_hit_m).comp (measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hfubini : ∀ (P : CovariateResponseLaw d) (hP : IsJointProbLaw P) (m : ℝ),
      P.marginal = unitCubeUnif d → (∀ z ∈ gridCell d 1 0, P.cond z = gaussianReal m v) →
      (P.sampleMeasure n).real E_hit = ∫ y, f y ∂(Measure.pi fun _ : Fin n ↦ gaussianReal m v) := by
    intro P hP m hmarg hcell; rw [hP.sampleMeasure_real_apply_eq_integral hE_hit_m, hmarg]
    have hae_eq : (fun x ↦ (P.condSampleMeasure x).real E_hit) =ᵐ[MX] fun x ↦
        ∫ y, E_hit.indicator 1 (fun i ↦ (x i, y i))
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal m v) := by
      filter_upwards [hae_cell] with x hx
      rw [P.condSampleMeasure_real_apply x hE_hit_m, show (fun i : Fin n ↦ P.cond (x i)) =
          fun _ ↦ gaussianReal m v from funext fun i ↦ hcell (x i) (hx i)]
      change (Measure.pi fun _ : Fin n ↦ gaussianReal m v).real ((fun y i ↦ (x i, y i)) ⁻¹' E_hit)
        = _
      rw [← integral_indicator_one (hE_hit_m.preimage
          (measurable_pi_iff.mpr fun i ↦ measurable_const.prodMk (measurable_pi_apply i)))]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        by_cases hy : (fun i ↦ (x i, y i)) ∈ E_hit <;> simp [hy])
    rw [integral_congr_ae hae_eq]; exact integral_integral_swap
      (Integrable.of_mem_Icc 0 1 hind_meas.aemeasurable (Eventually.of_forall fun q ↦ by
        by_cases h : (fun i ↦ (q.1 i, q.2 i)) ∈ E_hit <;> simp [Function.uncurry, h]))
  have hP₀_f := hfubini P₀ hP₀ (τ - lam) (antichainLaw_marginal d 1 σ τ γ lam W1 ∅) fun z hz ↦ by
    rw [antichainLaw_cond_apply, antichainRegFun_of_mem_gridCell_of_notMem hW1 hj0W (by simp) hz]
    simp [v, NNReal.mk]
  have hP₁_f := hfubini P₁ hP₁ (τ + lam) (antichainLaw_marginal d 1 σ τ γ lam W1 W1) fun z hz ↦ by
    rw [antichainLaw_cond_apply, antichainRegFun_of_mem_gridCell_of_mem hj0W hz]
    simp [v, NNReal.mk]
  have hpow_le := InformationTheory.integral_test_pi_gaussianReal_shift_le_eleven_twelfths
    (fun _ : Fin n ↦ τ - lam) (fun _ : Fin n ↦ 2 * lam) hv_ne hα.1 hα.2
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, max_comm,
          ← logPlus_def, show (v : ℝ) = σ ^ 2 from rfl]
        have hm := mul_lt_mul_of_pos_right hn_small (by positivity : 0 < 13 * lam ^ 2)
        have hc : σ ^ 2 / (13 * lam ^ 2) * logPlus (1 / (5 * α)) * (13 * lam ^ 2) =
            σ ^ 2 * logPlus (1 / (5 * α)) := by field_simp [hlam.ne']
        nlinarith [mul_nonneg (logPlus_pos (1 / (5 * α))).le (sq_nonneg σ)])
    hind_meas.stronglyMeasurable.integral_prod_left.measurable
    (fun y ↦ integral_nonneg fun x ↦ by by_cases h : (fun i ↦ (x i, y i)) ∈ E_hit <;> simp [h])
    (fun y ↦ (integral_mono (((integrable_const (1 : ℝ)).indicator hE_hit_m).comp_measurable
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).prodMk measurable_const))
      (integrable_const 1) fun x ↦ by
        by_cases h : (fun i ↦ (x i, y i)) ∈ E_hit <;> simp [h]).trans_eq (by simp))
    (hP₀_f ▸ hsize_hit)
  rw [show (Measure.pi fun _ : Fin n ↦ gaussianReal ((τ - lam) + 2 * lam) v) =
      Measure.pi fun _ : Fin n ↦ gaussianReal (τ + lam) v by congr 1; ext; congr 1; ring] at hpow_le
  rw [show {𝒟 : Sample d n | Â 𝒟 ∩ gridCell d 1 0 = ∅} = E_hitᶜ by
      ext 𝒟; simp [E_hit, Set.not_nonempty_iff_eq_empty], probReal_compl_eq_one_sub hE_hit_m]
  linarith [hP₁_f.trans_le hpow_le]

/-- Pointwise confidence-dependent multivariate regret lower bound (`ISS.tex` Proposition 12). -/
theorem exists_prop_lowerBound_alpha_multivariate {d n : ℕ} {α σ γ lam θ : ℝ} (τ : ℝ)
    (hd : 1 ≤ d) (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hσ : 0 < σ) (hγ : 0 < γ) (hlam : 0 < lam)
    (hθ : 1 < θ) (hn1 : 1 ≤ n)
    (hn : (8 * (2 : ℝ) ^ d) ^ ((2 * γ + (d : ℝ)) / (2 * γ)) *
      (13 * lam ^ 2 / (σ ^ 2 * logPlus (1 / (5 * α)))) ^ ((d : ℝ) / (2 * γ)) ≤ (n : ℝ)) :
    let Fam := classMon d σ ∩ classReg d τ γ lam θ
    ∃ P ∈ Fam, ∀ Â ∈ typeIControlSets n τ α Fam,
      (1 / (40 * (d : ℝ))) *
        (min (σ ^ 2 / (13 * (n : ℝ) * lam ^ 2) * logPlus (1 / (5 * α))) 1) ^
          (1 / (2 * γ + (d : ℝ))) ≤
        ∫ 𝒟, P.marginal.real (superLevelSet τ P.regFun \ Â 𝒟) ∂(P.sampleMeasure n) := by
  intro Fam; have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlp_pos : 0 < logPlus (1 / (5 * α)) := logPlus_pos _
  rcases le_or_gt (σ ^ 2 / (13 * lam ^ 2) * logPlus (1 / (5 * α))) (n : ℝ) with hn_ge | hn_lt
  · have hexp_pos : 0 < 2 * γ + (d : ℝ) := by positivity
    obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = 13 * (n : ℝ) * lam ^ 2 / (σ ^ 2 * logPlus (1 / (5 * α))) :=
      ⟨_, rfl⟩
    have hA_ge_one : 1 ≤ A := by
      rw [hA_def, one_le_div (by positivity)]
      have hm := mul_le_mul_of_nonneg_right hn_ge (by positivity : 0 ≤ 13 * lam ^ 2)
      linarith [show σ ^ 2 / (13 * lam ^ 2) * logPlus (1 / (5 * α)) * (13 * lam ^ 2) =
        σ ^ 2 * logPlus (1 / (5 * α)) by field_simp [hlam.ne']]
    have hA_nn : 0 ≤ A := zero_le_one.trans hA_ge_one
    obtain ⟨rA, hrA_def⟩ : ∃ rA : ℝ, rA = A ^ (1 / (2 * γ + (d : ℝ))) := ⟨_, rfl⟩
    have hrA_ge_one : 1 ≤ rA := hrA_def ▸ Real.one_le_rpow hA_ge_one (by positivity)
    obtain ⟨q, hq_def⟩ : ∃ q : ℕ, q = ⌈rA⌉₊ := ⟨_, rfl⟩
    obtain ⟨hq, hq_le_two⟩ := hq_def ▸ nat_ceil_pos_and_le_two_mul hrA_ge_one
    have hrA_le_q : rA ≤ (q : ℝ) := hq_def ▸ Nat.le_ceil rA
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    obtain ⟨W, hW, _, hW_card⟩ := exists_antichain_grid_card_ge (q := q) hd hq
    refine ⟨antichainLaw d q σ τ γ lam W W, antichainLaw_mem_classMon_inter_classReg σ τ hd hq hγ
      hlam hθ hW (Finset.Subset.refl W), fun Â hÂ_mem ↦ ?_⟩
    obtain ⟨hÂ_borel, hÂ_typeI⟩ := mem_typeIControlSets_iff.mp hÂ_mem
    have hp_ge : 8 / (n : ℝ) ≤ 1 / (q : ℝ) ^ d := by
      rw [div_le_div_iff₀ hn_pos (pow_pos hq_pos d), one_mul]
      have hrA_d : rA ^ (d : ℝ) = A ^ ((d : ℝ) / (2 * γ + (d : ℝ))) := by
        rw [hrA_def, ← Real.rpow_mul hA_nn, one_div_mul_eq_div]
      refine ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_pos.le hq_le_two d) (by norm_num)
        ).trans_eq (by rw [mul_pow, ← Real.rpow_natCast rA d, hrA_d, ← mul_assoc])).trans ?_
      let B : ℝ := 13 * lam ^ 2 / (σ ^ 2 * logPlus (1 / (5 * α)))
      have hB_pos : 0 < B := by dsimp [B]; positivity
      rw [show A = (n : ℝ) * B by rw [hA_def]; dsimp [B]; field_simp [hσ.ne', hlp_pos.ne'],
        Real.mul_rpow hn_pos.le hB_pos.le]
      have hn_rpow := Real.rpow_le_rpow
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hB_pos.le _)) hn
        (by positivity : 0 ≤ 2 * γ / (2 * γ + (d : ℝ)))
      rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hB_pos.le _),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hB_pos.le,
        show (2 * γ + (d : ℝ)) / (2 * γ) * (2 * γ / (2 * γ + (d : ℝ))) = 1 by
          field_simp [hγ.ne', hexp_pos.ne'],
        show (d : ℝ) / (2 * γ) * (2 * γ / (2 * γ + (d : ℝ))) = (d : ℝ) / (2 * γ + (d : ℝ)) by
          field_simp [hγ.ne', hexp_pos.ne'], Real.rpow_one] at hn_rpow
      exact ((by rw [← mul_assoc, mul_right_comm _ _ (B ^ ((d : ℝ) / (2 * γ + (d : ℝ))))] :
        8 * (2 : ℝ) ^ d * ((n : ℝ) ^ ((d : ℝ) / (2 * γ + (d : ℝ))) *
          B ^ ((d : ℝ) / (2 * γ + (d : ℝ)))) =
        (8 * (2 : ℝ) ^ d * B ^ ((d : ℝ) / (2 * γ + (d : ℝ)))) *
          (n : ℝ) ^ ((d : ℝ) / (2 * γ + (d : ℝ)))).trans_le
        (mul_le_mul_of_nonneg_right hn_rpow (Real.rpow_nonneg hn_pos.le _))).trans_eq
        (by rw [← Real.rpow_add hn_pos, show 2 * γ / (2 * γ + (d : ℝ)) +
              (d : ℝ) / (2 * γ + (d : ℝ)) = 1 by field_simp [hexp_pos.ne'], Real.rpow_one])
    have hΔ_le : 2 * lam / (q : ℝ) ^ γ ≤ σ / Real.sqrt ((32 / 10 : ℝ) * (n : ℝ) * (1 / (q : ℝ) ^ d))
        * Real.sqrt (logPlus (1 / (5 * α))) := by
      have hden_pos : 0 < (32 / 10 : ℝ) * (n : ℝ) * (1 / (q : ℝ) ^ d) := by positivity
      have hq_rpow_ge : A ≤ ((q : ℝ) ^ γ) ^ 2 * (q : ℝ) ^ d := by
        have h1 := Real.rpow_le_rpow (zero_le_one.trans hrA_ge_one) hrA_le_q hexp_pos.le
        rwa [show rA ^ (2 * γ + (d : ℝ)) = A by
            rw [hrA_def, ← Real.rpow_mul hA_nn, one_div_mul_cancel hexp_pos.ne', Real.rpow_one],
          show (q : ℝ) ^ (2 * γ + (d : ℝ)) = ((q : ℝ) ^ γ) ^ 2 * (q : ℝ) ^ d by
            rw [Real.rpow_add hq_pos, Real.rpow_natCast, mul_comm 2 γ, Real.rpow_mul hq_pos.le,
              Real.rpow_two]] at h1
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [div_pow, show (σ / Real.sqrt ((32 / 10 : ℝ) * (n : ℝ) * (1 / (q : ℝ) ^ d)) *
          Real.sqrt (logPlus (1 / (5 * α)))) ^ 2 =
          σ ^ 2 * logPlus (1 / (5 * α)) / ((32 / 10 : ℝ) * (n : ℝ) * (1 / (q : ℝ) ^ d)) by
        rw [mul_pow, div_pow, Real.sq_sqrt hden_pos.le, Real.sq_sqrt hlp_pos.le,
          div_mul_eq_mul_div],
        div_le_div_iff₀ (sq_pos_of_pos (Real.rpow_pos_of_pos hq_pos γ)) hden_pos]
      rw [hA_def, div_le_iff₀ (by positivity)] at hq_rpow_ge
      have hmul_qd := mul_le_mul_of_nonneg_left hq_rpow_ge (by positivity : 0 ≤ 1 / (q : ℝ) ^ d)
      rw [show (1 / (q : ℝ) ^ d) *
          ((((q : ℝ) ^ γ) ^ 2 * (q : ℝ) ^ d) * (σ ^ 2 * logPlus (1 / (5 * α)))) =
          σ ^ 2 * logPlus (1 / (5 * α)) * ((q : ℝ) ^ γ) ^ 2 by
        field_simp [(pow_pos hq_pos d).ne']] at hmul_qd
      have hlhs_le := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg lam] : (2 * lam) ^ 2 * ((32 / 10 : ℝ) * (n : ℝ)) ≤
          13 * (n : ℝ) * lam ^ 2) (by positivity : 0 ≤ 1 / (q : ℝ) ^ d)
      linarith [show (2 * lam) ^ 2 * ((32 / 10 : ℝ) * (n : ℝ) * (1 / (q : ℝ) ^ d)) =
        1 / (q : ℝ) ^ d * ((2 * lam) ^ 2 * ((32 / 10 : ℝ) * (n : ℝ))) by
          field_simp [(pow_pos hq_pos d).ne']]
    have hadd := sum_gridCell_disjoint_prob_le_expectedRegret σ τ γ lam hq hlam hW
      (Finset.Subset.refl W) hÂ_borel; dsimp only at hadd
    have hsum_ge : (W.card : ℝ) / (20 * (q : ℝ) ^ d) ≤ ∑ j ∈ W, (1 / (q : ℝ) ^ d) *
        ((antichainLaw d q σ τ γ lam W W).sampleMeasure n).real {𝒟 | Â 𝒟 ∩ gridCell d q j = ∅} :=
      (show (W.card : ℝ) / (20 * (q : ℝ) ^ d) = ∑ _j ∈ W, (1 / (q : ℝ) ^ d) * (1 / 20 : ℝ) by
        rw [Finset.sum_const, nsmul_eq_mul]; field_simp [(pow_pos hq_pos d).ne']).trans_le
        (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (sampleMeasure_miss_gridCell_ge_one_twentieth hq hn1 hσ hlam hα hW hj hp_ge hΔ_le hÂ_borel
            (hÂ_typeI _ (antichainLaw_mem_classMon_inter_classReg σ τ hd hq hγ hlam hθ hW
              (Finset.erase_subset j W)))) (by positivity))
    rw [show min (σ ^ 2 / (13 * (n : ℝ) * lam ^ 2) * logPlus (1 / (5 * α))) 1 = A⁻¹ by
        rw [show σ ^ 2 / (13 * (n : ℝ) * lam ^ 2) * logPlus (1 / (5 * α)) = A⁻¹ by
            rw [hA_def]; field_simp [hn_pos.ne', hlam.ne', hσ.ne', hlp_pos.ne'],
          min_eq_left (inv_le_one_of_one_le₀ hA_ge_one)], Real.inv_rpow hA_nn, ← hrA_def, ← one_div]
    have hrA_pos : 0 < rA := zero_lt_one.trans_le hrA_ge_one
    have h2 : (1 / (40 * (d : ℝ))) * (1 / rA) ≤ 1 / (20 * (d : ℝ) * (q : ℝ)) := by
      rw [one_div_mul_one_div, one_div_le_one_div (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hq_le_two (by positivity : 0 ≤ 20 * (d : ℝ))]
    exact (h2.trans (one_div_mul_le_card_div_pow hd hq (by norm_num) hW_card)).trans
      (hsum_ge.trans hadd)
  · obtain ⟨q0, hq0_eq⟩ : ∃ q0 : ℕ, q0 = 1 := ⟨1, rfl⟩; have hq0 : 1 ≤ q0 := by omega
    obtain ⟨j0⟩ : Nonempty (Fin d → Fin q0) := ⟨fun _ ↦ ⟨0, hq0⟩⟩
    obtain ⟨W1, hW1_eq⟩ : ∃ W1 : Finset (Fin d → Fin q0), W1 = {j0} := ⟨_, rfl⟩
    have hW1 : IsAntichain (· ≤ ·) (W1 : Set (Fin d → Fin q0)) := fun a _ b _ hab _ ↦
      False.elim (hab (funext fun _ ↦ Fin.ext (by omega)))
    refine ⟨antichainLaw d q0 σ τ γ lam W1 W1, antichainLaw_mem_classMon_inter_classReg σ τ hd
      hq0 hγ hlam hθ hW1 (Finset.Subset.refl W1), fun Â hÂ_mem ↦ ?_⟩
    obtain ⟨hÂ_borel, hÂ_typeI⟩ := mem_typeIControlSets_iff.mp hÂ_mem
    have h12 := q_one_miss_gridCell_ge_eleven_twelfths hq0_eq j0 hσ hlam hα hn_lt hÂ_borel
      hW1_eq (hÂ_typeI _ (antichainLaw_mem_classMon_inter_classReg σ τ hd hq0 hγ hlam hθ hW1
        (Finset.empty_subset W1)))
    have hadd := sum_gridCell_disjoint_prob_le_expectedRegret σ τ γ lam hq0 hlam hW1
      (Finset.Subset.refl W1) hÂ_borel; dsimp only at hadd
    rw [hW1_eq, Finset.sum_singleton, show 1 / (q0 : ℝ) ^ d = 1 by simp [hq0_eq],
      one_mul, ← hW1_eq] at hadd
    have hmin_le : (min (σ ^ 2 / (13 * (n : ℝ) * lam ^ 2) * logPlus (1 / (5 * α))) 1) ^
        (1 / (2 * γ + (d : ℝ))) ≤ 1 :=
      (Real.rpow_le_rpow (le_min (by positivity) zero_le_one) (min_le_right _ _)
        (by positivity)).trans_eq (Real.one_rpow _)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h40_le_12 : 1 / (40 * (d : ℝ)) ≤ (1 / 12 : ℝ) :=
      (one_div_le_one_div (by linarith) (by linarith)).mpr (by linarith)
    exact ((mul_le_of_le_one_right (by positivity) hmin_le).trans h40_le_12).trans
      (h12.trans hadd)

/-- Subtype-indexed maximin confidence-dependent regret lower bound (`ISS.tex` Proposition 12). -/
theorem prop_lowerBound_alpha_multivariate {d n : ℕ} {α σ γ lam θ : ℝ} (τ : ℝ)
    (hd : 1 ≤ d) (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hσ : 0 < σ) (hγ : 0 < γ) (hlam : 0 < lam)
    (hθ : 1 < θ) (hn1 : 1 ≤ n)
    (hn : (8 * (2 : ℝ) ^ d) ^ ((2 * γ + (d : ℝ)) / (2 * γ)) *
      (13 * lam ^ 2 / (σ ^ 2 * logPlus (1 / (5 * α)))) ^ ((d : ℝ) / (2 * γ)) ≤ (n : ℝ)) :
    let Fam := classMon d σ ∩ classReg d τ γ lam θ
    (1 / (40 * (d : ℝ))) *
      (min (σ ^ 2 / (13 * (n : ℝ) * lam ^ 2) * logPlus (1 / (5 * α))) 1) ^
        (1 / (2 * γ + (d : ℝ))) ≤
      ⨆ (P : ↑Fam), ⨅ (Â : ↑(typeIControlSets n τ α Fam)),
        ∫ 𝒟, P.1.marginal.real (superLevelSet τ P.1.regFun \ Â.1 𝒟) ∂(P.1.sampleMeasure n) := by
  intro Fam; have hFam_prob : ∀ P ∈ Fam, IsJointProbLaw P := fun P hP ↦ (mem_classMon_iff.mp hP.1).1
  let _ : Nonempty ↑(typeIControlSets n τ α Fam) := nonempty_typeIControlSets τ hα.1.le hFam_prob
  obtain ⟨P₀, hP₀_mem, hP₀_lb⟩ :=
    exists_prop_lowerBound_alpha_multivariate τ hd hα hσ hγ hlam hθ hn1 hn
  have h1 : (1 / (40 * (d : ℝ))) *
        (min (σ ^ 2 / (13 * (n : ℝ) * lam ^ 2) * logPlus (1 / (5 * α))) 1) ^
          (1 / (2 * γ + (d : ℝ))) ≤
      ⨅ (Â : ↑(typeIControlSets n τ α Fam)),
        ∫ 𝒟, P₀.marginal.real (superLevelSet τ P₀.regFun \ Â.1 𝒟) ∂(P₀.sampleMeasure n) :=
    le_ciInf fun Â ↦ hP₀_lb Â.1 Â.2
  exact h1.trans (le_ciSup (f := fun P : ↑Fam ↦ ⨅ Â : ↑(typeIControlSets n τ α Fam),
      ∫ 𝒟, P.1.marginal.real (superLevelSet τ P.1.regFun \ Â.1 𝒟) ∂(P.1.sampleMeasure n))
    (bddAbove_iInf_expectedRegret τ hα.1.le hFam_prob) ⟨P₀, hP₀_mem⟩)

/-! ### Section 3: Parametric Minimax Lower Bound via Hypercube Assouad Coupling -/

private lemma symmDiff_filter_card_eq_sum {α : Type*} [DecidableEq α] (W S : Finset α)
    (hSW : S ⊆ W) (P : α → Prop) [DecidablePred P] :
    ((symmDiff (W.filter P) S).card : ℝ) =
      ∑ j ∈ W, if j ∈ S then (if P j then (0 : ℝ) else 1) else (if P j then 1 else 0) := by
  have hsub := Finset.symmDiff_subset_union.trans
    (Finset.union_subset (Finset.filter_subset P W) hSW)
  rw [← show W.filter (· ∈ symmDiff (W.filter P) S) = symmDiff (W.filter P) S by
      ext j; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩,
    Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j hjW ↦ by
    by_cases hjS : j ∈ S <;> by_cases hP : P j <;> simp [Finset.mem_symmDiff, hjW, hjS, hP]

private lemma probTvDist_antichainLaw_sampleMeasure_insert_le {d q : ℕ} (n : ℕ) (σ τ γ lam : ℝ)
    (W S : Finset (Fin d → Fin q)) (j₀ : Fin d → Fin q) (hq : 1 ≤ q) :
    probTvDist ((antichainLaw d q σ τ γ lam W S).sampleMeasure n)
      ((antichainLaw d q σ τ γ lam W (insert j₀ S)).sampleMeasure n) ≤ (n : ℝ) / (q : ℝ) ^ d := by
  classical
  let P₀ := antichainLaw d q σ τ γ lam W S; let P₁ := antichainLaw d q σ τ γ lam W (insert j₀ S)
  have hP₀ := isJointProbLaw_antichainLaw d q σ τ γ lam W S
  have hP₁ := isJointProbLaw_antichainLaw d q σ τ γ lam W (insert j₀ S)
  let _ := hP₀.isProbabilityMeasure_jointMeasure; let _ := hP₁.isProbabilityMeasure_jointMeasure
  let _ : IsMarkovKernel P₀.cond := ((isJointProbLaw_def P₀).mp hP₀).2
  let _ : IsMarkovKernel P₁.cond := ((isJointProbLaw_def P₁).mp hP₁).2
  have htv_joint : probTvDist P₀.jointMeasure P₁.jointMeasure ≤ 1 / (q : ℝ) ^ d := by
    rw [probTvDist_eq_iSup_abs_measureReal_sub]; refine ciSup_le fun E ↦ ?_
    by_cases hE : MeasurableSet E
    · rw [ciSup_pos hE]
      have hslice : ∀ (P : CovariateResponseLaw d), P.marginal = unitCubeUnif d →
          IsMarkovKernel P.cond →
          P.jointMeasure.real E = ∫ x, (P.cond x).real (Prod.mk x ⁻¹' E) ∂(unitCubeUnif d) ∧
            Integrable (fun x ↦ (P.cond x).real (Prod.mk x ⁻¹' E)) (unitCubeUnif d) := fun P hm _ ↦
        ⟨by rw [Measure.real, CovariateResponseLaw.jointMeasure_def, hm, Measure.compProd_apply hE,
              ← integral_toReal (Kernel.measurable_kernel_prodMk_left hE).aemeasurable
                (Eventually.of_forall fun _ ↦ measure_lt_top _ _)]; rfl,
          Integrable.of_mem_Icc 0 1
            (Kernel.measurable_kernel_prodMk_left hE).ennreal_toReal.aemeasurable
            (Eventually.of_forall fun _ ↦
              ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩)⟩
      obtain ⟨heq₀, hint₀⟩ := hslice P₀ (antichainLaw_marginal _ _ _ _ _ _ _ _) inferInstance
      obtain ⟨heq₁, hint₁⟩ := hslice P₁ (antichainLaw_marginal _ _ _ _ _ _ _ _) inferInstance
      rw [heq₀, heq₁, ← integral_sub hint₀ hint₁]
      have habs_int : |∫ x, ((P₀.cond x).real (Prod.mk x ⁻¹' E) -
            (P₁.cond x).real (Prod.mk x ⁻¹' E)) ∂(unitCubeUnif d)| ≤
          ∫ x, |(P₀.cond x).real (Prod.mk x ⁻¹' E) - (P₁.cond x).real (Prod.mk x ⁻¹' E)|
            ∂(unitCubeUnif d) := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun x ↦ (P₀.cond x).real (Prod.mk x ⁻¹' E) - (P₁.cond x).real (Prod.mk x ⁻¹' E))
      refine (habs_int.trans (integral_mono (hint₀.sub hint₁).abs
        ((integrable_const (1 : ℝ)).indicator (measurableSet_gridCell d q j₀)) fun x ↦ ?_)).trans_eq
        (by change ∫ x, (gridCell d q j₀).indicator 1 x ∂(unitCubeUnif d) = _
            rw [integral_indicator_one (measurableSet_gridCell d q j₀),
              unitCubeUnif_real_gridCell hq j₀])
      by_cases hx : x ∈ gridCell d q j₀
      · rw [Set.indicator_of_mem hx]; exact abs_sub_le_iff.mpr
          ⟨by linarith [(measureReal_mono (Set.subset_univ (Prod.mk x ⁻¹' E)) :
                (P₀.cond x).real _ ≤ _).trans_eq probReal_univ,
                (measureReal_nonneg : 0 ≤ (P₁.cond x).real (Prod.mk x ⁻¹' E))],
           by linarith [(measureReal_mono (Set.subset_univ (Prod.mk x ⁻¹' E)) :
                (P₁.cond x).real _ ≤ _).trans_eq probReal_univ,
                (measureReal_nonneg : 0 ≤ (P₀.cond x).real (Prod.mk x ⁻¹' E))]⟩
      · rw [Set.indicator_of_notMem hx, show P₀.cond x = P₁.cond x by
          rw [show P₀.cond x = _ from antichainLaw_cond_apply d q σ τ γ lam W S x,
            show P₁.cond x = _ from antichainLaw_cond_apply d q σ τ γ lam W (insert j₀ S) x,
            antichainRegFun_def, antichainRegFun_def,
            show (x ∈ ⋃ k ∈ insert j₀ S, gridCell d q k) ↔ (x ∈ ⋃ k ∈ S, gridCell d q k) by
              simp [hx]]]; simp
    · rw [ciSup_neg hE, Real.sSup_empty]
      exact div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg q) d)
  exact ((by simpa [CovariateResponseLaw.sampleMeasure_def] using
    probTvDist_pi_const_le_mul P₀.jointMeasure P₁.jointMeasure n :
    probTvDist (P₀.sampleMeasure n) (P₁.sampleMeasure n) ≤ _).trans
      (mul_le_mul_of_nonneg_left htv_joint (Nat.cast_nonneg n))).trans_eq (mul_one_div _ _)

private lemma finset_sum_powerset_pair {α : Type*} [DecidableEq α] {W : Finset α} {j : α}
    (hj : j ∈ W) (g : Finset α → ℝ) :
    ∑ S ∈ W.powerset, g S = ∑ T ∈ (W.erase j).powerset, (g T + g (insert j T)) ∧
      (W.powerset.card : ℝ) = 2 * ((W.erase j).powerset.card : ℝ) := by
  have hsum : ∀ f : Finset α → ℝ,
      ∑ S ∈ W.powerset, f S = ∑ T ∈ (W.erase j).powerset, (f T + f (insert j T)) := fun f ↦ by
    (conv_lhs => rw [← Finset.insert_erase hj])
    rw [Finset.sum_powerset_insert (Finset.notMem_erase j W), ← Finset.sum_add_distrib]
  have h1 := hsum fun _ ↦ (1 : ℝ); simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  exact ⟨hsum g, by linarith⟩

private lemma exists_subset_antichain_symmDiff_ge {d q n : ℕ} (σ τ γ lam : ℝ)
    (W : Finset (Fin d → Fin q)) (hq : 1 ≤ q) {Â : Sample d n → Set (Fin d → ℝ)}
    (hÂ : IsBorelSelectionRule Â) :
    let Ŝ : Sample d n → Finset (Fin d → Fin q) := fun 𝒟 ↦
      by classical exact Finset.filter (fun j ↦ (Â 𝒟 ∩ gridCell d q j).Nonempty) W
    ∃ S_star ⊆ W, Integrable (fun 𝒟 ↦ ((symmDiff (Ŝ 𝒟) S_star).card : ℝ))
        ((antichainLaw d q σ τ γ lam W S_star).sampleMeasure n) ∧
      (W.card : ℝ) / 2 * (1 - (n : ℝ) / (q : ℝ) ^ d) ≤ ∫ 𝒟, ((symmDiff (Ŝ 𝒟) S_star).card : ℝ)
        ∂((antichainLaw d q σ τ γ lam W S_star).sampleMeasure n) := by
  classical
  intro Ŝ; let Hit : (Fin d → Fin q) → Set (Sample d n) :=
    fun j ↦ {𝒟 | (Â 𝒟 ∩ gridCell d q j).Nonempty}
  have hHit_m : ∀ j, MeasurableSet (Hit j) := fun j ↦ by
    dsimp [Hit]; rw [gridCell_def]
    exact measurableSet_inter_pi_Ico_nonempty_of_isBorelSelectionRule hÂ _ _
  let errInd : (Fin d → Fin q) → Finset (Fin d → Fin q) → Sample d n → ℝ :=
    fun j S ↦ if j ∈ S then (Hit j)ᶜ.indicator 1 else (Hit j).indicator 1
  have hint_and_val : ∀ {S}, S ⊆ W →
      let μS := (antichainLaw d q σ τ γ lam W S).sampleMeasure n
      Integrable (fun 𝒟 ↦ ((symmDiff (Ŝ 𝒟) S).card : ℝ)) μS ∧
        (∫ 𝒟, ((symmDiff (Ŝ 𝒟) S).card : ℝ) ∂μS) =
          ∑ j ∈ W, if j ∈ S then μS.real (Hit j)ᶜ else μS.real (Hit j) := by
    intro S hSW μS
    let _ := (isJointProbLaw_antichainLaw d q σ τ γ lam W S).isProbabilityMeasure_sampleMeasure n
    obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_finset_sum (μ := μS)
      (f := fun j ↦ errInd j S) W fun j _ ↦ by
      by_cases hjS : j ∈ S <;> [
        (rw [show errInd j S = (Hit j)ᶜ.indicator (1 : Sample d n → ℝ) by
          ext 𝒟; simp [errInd, hjS]]; exact (integrable_const 1).indicator (hHit_m j).compl);
        (rw [show errInd j S = (Hit j).indicator (1 : Sample d n → ℝ) by
          ext 𝒟; simp [errInd, hjS]]; exact (integrable_const 1).indicator (hHit_m j))]
    rw [show (fun 𝒟 ↦ ((symmDiff (Ŝ 𝒟) S).card : ℝ)) = fun 𝒟 ↦ ∑ j ∈ W, errInd j S 𝒟 from
      funext fun 𝒟 ↦ (symmDiff_filter_card_eq_sum W S hSW _).trans
        (Finset.sum_congr rfl fun j _ ↦ by
          by_cases hjS : j ∈ S <;> by_cases hhit : (Â 𝒟 ∩ gridCell d q j).Nonempty <;>
            simp [errInd, Hit, hjS, hhit])]
    refine ⟨hsum_int, hsum_eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_)⟩
    by_cases hjS : j ∈ S <;> simp [errInd, hjS, ite_apply, integral_indicator_one (hHit_m j),
      integral_indicator_one (hHit_m j).compl]
  let F : Finset (Fin d → Fin q) → ℝ := fun S ↦
    ∫ 𝒟, ((symmDiff (Ŝ 𝒟) S).card : ℝ) ∂((antichainLaw d q σ τ γ lam W S).sampleMeasure n)
  have hsum_ge : (W.powerset.card : ℝ) * ((W.card : ℝ) / 2 * (1 - (n : ℝ) / (q : ℝ) ^ d)) ≤
      ∑ S ∈ W.powerset, F S := by
    rw [show ∑ S ∈ W.powerset, F S = ∑ j ∈ W, ∑ S ∈ W.powerset,
        (if j ∈ S then ((antichainLaw d q σ τ γ lam W S).sampleMeasure n).real (Hit j)ᶜ
         else ((antichainLaw d q σ τ γ lam W S).sampleMeasure n).real (Hit j)) by
      rw [← Finset.sum_comm]
      exact Finset.sum_congr rfl fun S hS ↦ (hint_and_val (Finset.mem_powerset.mp hS)).2]
    refine (show (W.powerset.card : ℝ) * ((W.card : ℝ) / 2 * (1 - (n : ℝ) / (q : ℝ) ^ d)) =
      ∑ _j ∈ W, (W.powerset.card : ℝ) / 2 * (1 - (n : ℝ) / (q : ℝ) ^ d) by
        rw [Finset.sum_const, nsmul_eq_mul]; ring).trans_le (Finset.sum_le_sum fun j hjW ↦ ?_)
    obtain ⟨hpair, hcard_p⟩ := finset_sum_powerset_pair hjW fun S ↦
      if j ∈ S then ((antichainLaw d q σ τ γ lam W S).sampleMeasure n).real (Hit j)ᶜ
      else ((antichainLaw d q σ τ γ lam W S).sampleMeasure n).real (Hit j)
    rw [hpair, show (W.powerset.card : ℝ) / 2 = ((W.erase j).powerset.card : ℝ) by linarith]
    refine (show ((W.erase j).powerset.card : ℝ) * (1 - (n : ℝ) / (q : ℝ) ^ d) =
      ∑ _T ∈ (W.erase j).powerset, (1 - (n : ℝ) / (q : ℝ) ^ d) by
        rw [Finset.sum_const, nsmul_eq_mul]).trans_le (Finset.sum_le_sum fun T hT ↦ ?_)
    have hjT : j ∉ T := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
    simp only [hjT, ↓reduceIte, Finset.mem_insert_self]
    let μ0 := (antichainLaw d q σ τ γ lam W T).sampleMeasure n
    let μ1 := (antichainLaw d q σ τ γ lam W (insert j T)).sampleMeasure n
    let _ := (isJointProbLaw_antichainLaw d q σ τ γ lam W T).isProbabilityMeasure_sampleMeasure n
    let _ := (isJointProbLaw_antichainLaw d q σ τ γ lam W
      (insert j T)).isProbabilityMeasure_sampleMeasure n
    rw [probReal_compl_eq_one_sub (hHit_m j)]
    linarith [abs_le.mp (abs_measureReal_sub_le_probTvDist μ0 μ1 (hHit_m j)),
      probTvDist_antichainLaw_sampleMeasure_insert_le n σ τ γ lam W T j hq]
  obtain ⟨S_star, hS_pow, hS_ge⟩ :
      ∃ S ∈ W.powerset, (W.card : ℝ) / 2 * (1 - (n : ℝ) / (q : ℝ) ^ d) ≤ F S := by
    by_contra! hlt
    have hlt_sum := Finset.sum_lt_sum_of_nonempty ⟨∅, Finset.empty_mem_powerset W⟩ hlt
    rw [Finset.sum_const, nsmul_eq_mul] at hlt_sum; linarith
  exact ⟨S_star, Finset.mem_powerset.mp hS_pow,
    (hint_and_val (Finset.mem_powerset.mp hS_pow)).1, hS_ge⟩

/-- Unconditional parametric minimax regret lower bound in quantifier form (`ISS.tex` Prop. 16). -/
theorem exists_prop_lowerBoundParametric {d n : ℕ} {α σ γ lam θ : ℝ} (τ : ℝ)
    (hd : 1 ≤ d) (hσ : 0 < σ) (hγ : 0 < γ) (hlam : 0 < lam) (hθ : 1 < θ)
    (hn : 1 ≤ n) (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    let Fam := classMon d σ ∩ classReg d τ γ lam θ
    ∀ Â ∈ typeIControlSets n τ α Fam, ∃ P ∈ Fam,
      (1 / (352 * (d : ℝ) * (4 : ℝ) ^ (1 / (d : ℝ)))) * (1 / (n : ℝ) ^ (1 / (d : ℝ))) ≤
        ∫ 𝒟, P.marginal.real (superLevelSet τ P.regFun \ Â 𝒟) ∂(P.sampleMeasure n) := by
  classical
  intro Fam Â hÂ_mem; have _ := hσ
  obtain ⟨hÂ_borel, hÂ_typeI⟩ := mem_typeIControlSets_iff.mp hÂ_mem
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨rQ, hrQ_def⟩ : ∃ rQ : ℝ, rQ = (4 * (n : ℝ)) ^ (1 / (d : ℝ)) := ⟨_, rfl⟩
  have hrQ_ge_one : 1 ≤ rQ := hrQ_def ▸
    Real.one_le_rpow (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]) (by positivity)
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ, q = ⌈rQ⌉₊ := ⟨_, rfl⟩
  obtain ⟨hq, hq_le_two⟩ := hq_def ▸ nat_ceil_pos_and_le_two_mul hrQ_ge_one
  have hrQ_le_q : rQ ≤ (q : ℝ) := hq_def ▸ Nat.le_ceil rQ
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hn_div_qd : (n : ℝ) / (q : ℝ) ^ d ≤ 1 / 4 := by
    have h1 := Real.rpow_le_rpow (zero_le_one.trans hrQ_ge_one) hrQ_le_q hd_pos.le
    rw [show rQ ^ (d : ℝ) = 4 * (n : ℝ) by
        rw [hrQ_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne',
          Real.rpow_one], Real.rpow_natCast] at h1
    rw [div_le_iff₀ (pow_pos hq_pos d)]; linarith
  obtain ⟨W, hW, hW_pos, hW_card⟩ := exists_antichain_grid_card_ge (q := q) hd hq
  have hW_pos_r : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hW_pos
  let Ŝ : Sample d n → Finset (Fin d → Fin q) := fun 𝒟 ↦
    by classical exact Finset.filter (fun j ↦ (Â 𝒟 ∩ gridCell d q j).Nonempty) W
  obtain ⟨S_star, hSW, hint_symm, hsymm_ge⟩ :=
    exists_subset_antichain_symmDiff_ge σ τ γ lam W hq hÂ_borel
  let P_star := antichainLaw d q σ τ γ lam W S_star
  have hP_mem := antichainLaw_mem_classMon_inter_classReg σ τ hd hq hγ hlam hθ hW hSW
  refine ⟨P_star, hP_mem, ?_⟩
  have hP_prob := isJointProbLaw_antichainLaw d q σ τ γ lam W S_star
  let μ := P_star.sampleMeasure n; let _ : IsProbabilityMeasure μ :=
    hP_prob.isProbabilityMeasure_sampleMeasure n
  have hHit_m : ∀ j, MeasurableSet {𝒟 : Sample d n | (Â 𝒟 ∩ gridCell d q j).Nonempty} := fun j ↦ by
    rw [gridCell_def]
    exact measurableSet_inter_pi_Ico_nonempty_of_isBorelSelectionRule hÂ_borel _ _
  let Z : Sample d n → ℝ := fun 𝒟 ↦ ((symmDiff (Ŝ 𝒟) S_star).card : ℝ) / (W.card : ℝ)
  have hZ_meas : Measurable Z := by
    have heq : (fun 𝒟 ↦ ((symmDiff (Ŝ 𝒟) S_star).card : ℝ)) = fun 𝒟 : Sample d n ↦
        ∑ j ∈ W, if j ∈ S_star then ({𝒟' | (Â 𝒟' ∩ gridCell d q j).Nonempty}ᶜ.indicator 1 𝒟)
          else ({𝒟' | (Â 𝒟' ∩ gridCell d q j).Nonempty}.indicator 1 𝒟) :=
      funext fun 𝒟 ↦ (symmDiff_filter_card_eq_sum W S_star hSW _).trans
        (Finset.sum_congr rfl fun j _ ↦ by
          by_cases hjS : j ∈ S_star <;> by_cases hhit : (Â 𝒟 ∩ gridCell d q j).Nonempty <;>
            simp [hjS, hhit])
    refine Measurable.div_const (heq ▸ Finset.measurable_sum W fun j _ ↦ ?_) _
    by_cases hjS : j ∈ S_star <;> simp only [hjS, ↓reduceIte]
    · exact measurable_const.indicator (hHit_m j).compl
    · exact measurable_const.indicator (hHit_m j)
  let E : Set (Sample d n) := {𝒟 | (1 / 11 : ℝ) ≤ Z 𝒟}
  have hE_m : MeasurableSet E := measurableSet_le measurable_const hZ_meas
  have hZ_le_one : ∀ 𝒟, Z 𝒟 ≤ 1 := fun 𝒟 ↦ (div_le_one hW_pos_r).mpr <| by
    exact_mod_cast Finset.card_le_card (Finset.symmDiff_subset_union.trans
      (Finset.union_subset (fun j hj ↦ (Finset.mem_filter.mp hj).1) hSW))
  have hPE_ge : 5 / 16 ≤ μ.real E := by
    have hEZ_ge : 3 / 8 ≤ ∫ 𝒟, Z 𝒟 ∂μ := by
      dsimp [Z]; rw [integral_div, le_div_iff₀ hW_pos_r]
      exact (by nlinarith : (3 / 8 : ℝ) * (W.card : ℝ) ≤
        (W.card : ℝ) / 2 * (1 - (n : ℝ) / (q : ℝ) ^ d)).trans hsymm_ge
    have hint_ind : Integrable (fun 𝒟 : Sample d n ↦ (10 / 11 : ℝ) * E.indicator 1 𝒟) μ :=
      ((integrable_const 1).indicator hE_m).const_mul _
    have hle_int := integral_mono (hint_symm.div_const (W.card : ℝ))
      (hint_ind.add (integrable_const (1 / 11 : ℝ))) fun 𝒟 ↦ by
        simp only [Pi.add_apply]; by_cases h : 𝒟 ∈ E
        · rw [Set.indicator_of_mem h, Pi.one_apply]; linarith [hZ_le_one 𝒟]
        · rw [Set.indicator_of_notMem h]; linarith [not_le.mp (show ¬ (1 / 11 : ℝ) ≤ Z 𝒟 from h)]
    change ∫ x, Z x ∂μ ≤ ∫ x, ((10 / 11 : ℝ) * E.indicator 1 x + 1 / 11) ∂μ at hle_int
    rw [integral_add hint_ind (integrable_const (1 / 11 : ℝ)), integral_const_mul,
      integral_indicator_one hE_m] at hle_int
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle_int; linarith
  let F : Set (Sample d n) := {𝒟 | Ŝ 𝒟 ⊆ S_star}
  have hF_m : MeasurableSet F := by
    rw [show F = ⋂ j ∈ W \ S_star, {𝒟 : Sample d n | (Â 𝒟 ∩ gridCell d q j).Nonempty}ᶜ by
      ext 𝒟; simp only [F, Finset.subset_iff, Ŝ, Finset.mem_filter, Set.mem_iInter,
        Finset.mem_sdiff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      exact ⟨fun h j ⟨hjW, hjS⟩ hne ↦ hjS (h ⟨hjW, hne⟩),
        fun h j ⟨hjW, hne⟩ ↦ by by_contra hjS; exact h j ⟨hjW, hjS⟩ hne⟩]
    exact (W \ S_star).measurableSet_biInter fun j _ ↦ (hHit_m j).compl
  have hPF_ge : 3 / 4 ≤ μ.real F := by
    have hsub_F : {𝒟 : Sample d n | Â 𝒟 ⊆ superLevelSet τ P_star.regFun} ⊆ F :=
        fun 𝒟 hsub j hjŜ ↦ by
      obtain ⟨hjW, x, hxA, hxj⟩ := Finset.mem_filter.mp hjŜ
      have hx_sup : x ∈ superLevelSet τ (antichainRegFun τ γ lam W S_star) := by
        simpa [P_star, antichainLaw_regFun] using hsub hxA
      rw [superLevelSet_antichainRegFun hq hlam hW hSW] at hx_sup
      rcases hx_sup with hxS | hxU
      · obtain ⟨k, hkS, hxk⟩ := Set.mem_iUnion₂.mp hxS; by_contra hjk_ne
        exact Set.disjoint_left.mp
          (pairwiseDisjoint_gridCell d q (fun h : k = j ↦ hjk_ne (h ▸ hkS))) hxk hxj
      · exact False.elim (Set.disjoint_left.mp (disjoint_gridCell_upperGridRegion hW hjW) hxj hxU)
    linarith [(hÂ_typeI P_star hP_mem).trans (measureReal_mono hsub_F), hα.2]
  have hPEF_ge : 1 / 16 ≤ μ.real (E ∩ F) := by
    have hsub_u : E ⊆ E ∩ F ∪ Fᶜ := fun 𝒟 hE𝒟 ↦
      (em (𝒟 ∈ F)).elim (fun hF𝒟 ↦ Or.inl ⟨hE𝒟, hF𝒟⟩) Or.inr
    have hle := (measureReal_mono (μ := μ) hsub_u).trans (measureReal_union_le (E ∩ F) Fᶜ)
    rw [probReal_compl_eq_one_sub hF_m] at hle; linarith
  have hint_ef : Integrable (fun 𝒟 : Sample d n ↦
      ((W.card : ℝ) / (11 * (q : ℝ) ^ d)) * (E ∩ F).indicator (1 : Sample d n → ℝ) 𝒟) μ :=
    ((integrable_const 1).indicator (hE_m.inter hF_m)).const_mul _
  have hint_ineq := integral_mono hint_ef
    (measurable_regret_of_isBorelSelectionRule hÂ_borel hP_prob
      (measurableSet_superLevelSet_regFun_local P_star τ)).2 fun 𝒟 ↦ by
      by_cases hEF : 𝒟 ∈ E ∩ F
      · rw [Set.indicator_of_mem hEF, Pi.one_apply, mul_one,
          show P_star.marginal = unitCubeUnif d from antichainLaw_marginal d q σ τ γ lam W S_star,
          show P_star.regFun = antichainRegFun τ γ lam W S_star from
            antichainLaw_regFun d q σ τ γ lam W S_star]
        have hmiss_eq : S_star.filter (fun j ↦ Â 𝒟 ∩ gridCell d q j = ∅) =
            symmDiff (Ŝ 𝒟) S_star := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_symmDiff, Ŝ, ← Set.not_nonempty_iff_eq_empty]
          exact ⟨fun ⟨hjS, hne⟩ ↦ Or.inr ⟨hjS, fun h ↦ hne h.2⟩,
            fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ False.elim (h2 (hEF.2 (Finset.mem_filter.mpr h1))))
              (fun ⟨hjS, h2⟩ ↦ ⟨hjS, fun hne ↦ h2 ⟨hSW hjS, hne⟩⟩)⟩
        have hcard_ge : (W.card : ℝ) / 11 ≤
            ((S_star.filter (fun j ↦ Â 𝒟 ∩ gridCell d q j = ∅)).card : ℝ) := by
          rw [hmiss_eq, div_le_iff₀ (by norm_num : (0 : ℝ) < 11)]
          have hE𝒟 : (1 / 11 : ℝ) ≤ ((symmDiff (Ŝ 𝒟) S_star).card : ℝ) / (W.card : ℝ) := hEF.1
          rw [div_le_div_iff₀ (by norm_num) hW_pos_r] at hE𝒟; linarith
        exact ((by ring : (W.card : ℝ) / (11 * (q : ℝ) ^ d) =
            ((W.card : ℝ) / 11) * (1 / (q : ℝ) ^ d)).trans_le
          (mul_le_mul_of_nonneg_right hcard_ge (by positivity))).trans
          (sum_gridCell_disjoint_le_unitCubeUnif_sdiff hq hlam hW hSW (Â 𝒟))
      · rw [Set.indicator_of_notMem hEF, mul_zero]; exact measureReal_nonneg
  change ∫ 𝒟, ((W.card : ℝ) / (11 * (q : ℝ) ^ d)) * (E ∩ F).indicator 1 𝒟 ∂μ ≤ _ at hint_ineq
  rw [integral_const_mul, integral_indicator_one (hE_m.inter hF_m)] at hint_ineq
  have hstep1 : (W.card : ℝ) / (176 * (q : ℝ) ^ d) ≤
      ∫ 𝒟, P_star.marginal.real (superLevelSet τ P_star.regFun \ Â 𝒟) ∂μ := by
    have hm := mul_le_mul_of_nonneg_left hPEF_ge
      (by positivity : 0 ≤ (W.card : ℝ) / (11 * (q : ℝ) ^ d))
    linarith [show (W.card : ℝ) / (176 * (q : ℝ) ^ d) =
      ((W.card : ℝ) / (11 * (q : ℝ) ^ d)) * (1 / 16) by ring]
  have hstep2 : 1 / (176 * (d : ℝ) * (q : ℝ)) ≤ (W.card : ℝ) / (176 * (q : ℝ) ^ d) := by
    rw [show (q : ℝ) ^ d = (q : ℝ) ^ (d - 1) * (q : ℝ) by rw [← pow_succ, Nat.sub_add_cancel hd]]
    exact (le_of_eq (by field_simp [hd_pos.ne', hq_pos.ne', (pow_pos hq_pos (d - 1)).ne'])).trans
      (div_le_div_of_nonneg_right hW_card (by positivity))
  have hrQ_pos : 0 < rQ := zero_lt_one.trans_le hrQ_ge_one
  refine (le_trans ?_ hstep2).trans hstep1
  rw [show (1 / (352 * (d : ℝ) * (4 : ℝ) ^ (1 / (d : ℝ)))) * (1 / (n : ℝ) ^ (1 / (d : ℝ))) =
        1 / (352 * (d : ℝ) * rQ) by
      rw [hrQ_def, Real.mul_rpow (by norm_num) hn_pos.le]; field_simp [hd_pos.ne'],
    one_div_le_one_div (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hq_le_two (by positivity : 0 ≤ 176 * (d : ℝ))]

/-- Subtype-indexed unconditional parametric minimax regret lower bound (`ISS.tex` Prop. 16). -/
theorem prop_lowerBoundParametric {d n : ℕ} {α σ γ lam θ : ℝ} (τ : ℝ)
    (hd : 1 ≤ d) (hσ : 0 < σ) (hγ : 0 < γ) (hlam : 0 < lam) (hθ : 1 < θ)
    (hn : 1 ≤ n) (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    let Fam := classMon d σ ∩ classReg d τ γ lam θ
    (1 / (352 * (d : ℝ) * (4 : ℝ) ^ (1 / (d : ℝ)))) * (1 / (n : ℝ) ^ (1 / (d : ℝ))) ≤
      ⨅ (Â : ↑(typeIControlSets n τ α Fam)), ⨆ (P : ↑Fam),
        ∫ 𝒟, P.1.marginal.real (superLevelSet τ P.1.regFun \ Â.1 𝒟) ∂(P.1.sampleMeasure n) := by
  intro Fam; have hFam_prob : ∀ P ∈ Fam, IsJointProbLaw P := fun P hP ↦ (mem_classMon_iff.mp hP.1).1
  let _ : Nonempty ↑(typeIControlSets n τ α Fam) := nonempty_typeIControlSets τ hα.1.le hFam_prob
  refine le_ciInf fun Â ↦ ?_
  obtain ⟨P₀, hP₀_mem, hP₀_lb⟩ := exists_prop_lowerBoundParametric τ hd hσ hγ hlam hθ hn hα Â.1 Â.2
  exact hP₀_lb.trans (le_ciSup (bddAbove_expectedRegret_fam τ hFam_prob Â.1) ⟨P₀, hP₀_mem⟩)

end

end Papers.arxiv_2305_04852
