module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Infinite
   Horizon Average Cost Optimality Criteria for Mean-Field Control", arXiv:2309.11744,
   https://arxiv.org/abs/2309.11744, DOI: https://doi.org/10.1137/23m1603649. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11744.MDPVerification
public import PaperLib.MeasureTheory.Constructions.BergeMaximum
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Dynamic Programming, Discounted Bellman Contraction, and Vanishing-Discount ACOE

This module develops the general compact-metric continuous-correspondence Markov decision process
(MDP) results used across Bayraktar and Kara (`arXiv:2309.11744`, SICON 2024,
DOI `10.1137/23m1603649`):

1. **Finite-horizon dynamic programming**: `finiteHorizonDPValue`, continuity via Berge's maximum
   theorem (`continuous_finiteHorizonDPValue`), verification inequality
   `finiteHorizonDPValue_le_finiteHorizonCost`, existence of an optimal nonstationary
   deterministic Markov policy via Kuratowski–Ryll-Nardzewski measurable selection
   (`exists_ofNonstationaryMarkov_finiteHorizonCost_eq_dpValue`), and identification
   `optFiniteHorizonCost_eq_finiteHorizonDPValue`.
2. **Discounted Bellman contraction and stationary optimal policies**: `mdpDiscountedBellmanOp`,
   Banach contraction `contractingWith_mdpDiscountedBellmanOp`, unique fixed point
   `optDiscountedBCF`, Lipschitz preservation `lipschitzWith_optDiscountedBCF`, measurable
   selector `exists_measurable_selector_optDiscountedBCF`, and identification
   `optDiscountedCost_eq_optDiscountedBCF` and `discountedCost_ofMarkov_eq_optDiscountedCost`.
3. **Vanishing-discount Arzelà–Ascoli theorem and full limit**: `relDiscountedValue`,
   subsequence extraction `exists_vanishingDiscount_acoe_subseq`, Lipschitz vanishing-discount
   ACOE existence `exists_vanishingDiscount_acoe_of_lipschitz`, and full limit
   `tendsto_one_sub_mul_optDiscountedCost_nhdsWithin`.

## Main declarations

- `Papers.arxiv_2309_11744.finiteHorizonDPValue`,
  `Papers.arxiv_2309_11744.continuous_finiteHorizonDPValue`,
  `Papers.arxiv_2309_11744.finiteHorizonDPValue_le_finiteHorizonCost`,
  `Papers.arxiv_2309_11744.exists_ofNonstationaryMarkov_finiteHorizonCost_eq_dpValue`,
  `Papers.arxiv_2309_11744.optFiniteHorizonCost_eq_finiteHorizonDPValue`.
- `Papers.arxiv_2309_11744.mdpDiscountedBellmanOp`,
  `Papers.arxiv_2309_11744.contractingWith_mdpDiscountedBellmanOp`,
  `Papers.arxiv_2309_11744.optDiscountedBCF`,
  `Papers.arxiv_2309_11744.norm_optDiscountedBCF_le`,
  `Papers.arxiv_2309_11744.lipschitzWith_optDiscountedBCF`,
  `Papers.arxiv_2309_11744.exists_measurable_selector_optDiscountedBCF`,
  `Papers.arxiv_2309_11744.optDiscountedCost_eq_optDiscountedBCF`,
  `Papers.arxiv_2309_11744.discountedCost_ofMarkov_eq_optDiscountedCost`.
- `Papers.arxiv_2309_11744.relDiscountedValue`,
  `Papers.arxiv_2309_11744.exists_vanishingDiscount_acoe_subseq`,
  `Papers.arxiv_2309_11744.exists_vanishingDiscount_acoe_of_lipschitz`,
  `Papers.arxiv_2309_11744.tendsto_one_sub_mul_optDiscountedCost_nhdsWithin`.

## Source correspondence

- Section 2.3 and Section 3.2: `mdpDiscountedBellmanOp`, `optDiscountedBCF`,
  `relDiscountedValue`, `exists_vanishingDiscount_acoe_of_lipschitz`,
  `tendsto_one_sub_mul_optDiscountedCost_nhdsWithin`.
- Section 4.1: `finiteHorizonDPValue`,
  `optFiniteHorizonCost_eq_finiteHorizonDPValue`, `continuous_optFiniteHorizonCost`.
- Section 4.3 (Appendix A): `discountedCost_ofMarkov_eq_optDiscountedCost`.

## Formalization Notes

None for the general compact-metric continuous-correspondence MDP theory in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_11744

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction NNReal

section Helpers

private lemma bddBelow_image_of_abs_le {α : Type*} (S : Set α) {f : α → ℝ} (M : ℝ)
    (hf : ∀ a ∈ S, |f a| ≤ M) : BddBelow (f '' S) :=
  ⟨-M, by rintro _ ⟨a, ha, rfl⟩; exact (abs_le.mp (hf a ha)).1⟩

private lemma abs_sInf_image_le {α : Type*} {S : Set α} (hS : S.Nonempty) {f : α → ℝ} {M : ℝ}
    (hf : ∀ a ∈ S, |f a| ≤ M) : |sInf (f '' S)| ≤ M := by
  let ⟨a₀, ha₀⟩ := hS
  have hbdd := bddBelow_image_of_abs_le S M hf
  rw [abs_le]
  exact ⟨le_csInf (Set.Nonempty.image f hS)
      (by rintro _ ⟨a, ha, rfl⟩; exact (abs_le.mp (hf a ha)).1),
    (csInf_le hbdd ⟨a₀, ha₀, rfl⟩).trans (abs_le.mp (hf a₀ ha₀)).2⟩

private lemma bddBelow_image_of_isCompact {A : Type*} [TopologicalSpace A] {S : Set A}
    (hS : IsCompact S) {f : A → ℝ} (hf : ContinuousOn f S) : BddBelow (f '' S) :=
  (hS.image_of_continuousOn hf).bddBelow

private lemma sInf_image_eq_neg_correspondenceSup {Z A : Type*}
    (U : Z → Set A) (F : Z → A → ℝ) (z : Z) (hne : (U z).Nonempty)
    (hbdd : BddBelow (F z '' U z)) :
    sInf (F z '' U z) = - MeasureTheory.correspondenceSup U (fun x a ↦ - F x a) z := by
  rw [MeasureTheory.correspondenceSup_apply]
  have hneg_bdd : BddAbove ((fun a ↦ - F z a) '' U z) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨-m, by rintro _ ⟨a, ha, rfl⟩; exact neg_le_neg (hm ⟨a, ha, rfl⟩)⟩
  refine le_antisymm ?_ ?_
  · rw [le_neg]
    refine csSup_le (Set.Nonempty.image _ hne) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact neg_le_neg (csInf_le hbdd ⟨a, ha, rfl⟩)
  · refine le_csInf (Set.Nonempty.image _ hne) ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [neg_le]
    exact le_csSup hneg_bdd ⟨a, ha, rfl⟩

/-- Continuity of the correspondence infimum `z ↦ inf_{a ∈ U(z)} F(z, a)` via Berge's
maximum theorem. -/
theorem continuous_correspondenceInf {Z A : Type*} [TopologicalSpace Z] [TopologicalSpace A]
    {U : Z → Set A} (hU : IsContinuousCorrespondence U) {F : Z → A → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun z ↦ sInf (F z '' U z)) := by
  let Fneg : Z → A → ℝ := fun z a ↦ -F z a
  have hFneg : Continuous (Function.uncurry Fneg) := hF.neg
  have hsup := MeasureTheory.continuous_correspondenceSup hU hFneg
  refine hsup.neg.congr fun z ↦ ?_
  have hFz : ContinuousOn (F z) (U z) :=
    (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
  exact (sInf_image_eq_neg_correspondenceSup U F z (hU.nonempty z)
    (bddBelow_image_of_isCompact (hU.isCompact z) hFz)).symm

private lemma exists_abs_bound_of_continuous_compact {Z A : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace A] [CompactSpace A]
    {k : Z → A → ℝ} (hk : Continuous (Function.uncurry k)) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ z a, |k z a| ≤ Ck := by
  rcases isEmpty_or_nonempty (Z × A) with hE | _
  · exact ⟨0, le_rfl, fun z a ↦ (hE.false (z, a)).elim⟩
  · obtain ⟨⟨z₀, a₀⟩, -, hmax⟩ :=
      isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := Z × A)) hk.abs.continuousOn
    exact ⟨|k z₀ a₀|, abs_nonneg _, fun z a ↦ hmax (Set.mem_univ (z, a))⟩

private lemma abs_sInf_image_sub_le {A : Type*} {S : Set A} (hS : S.Nonempty)
    {f₁ f₂ : A → ℝ} (hb₁ : BddBelow (f₁ '' S)) (hb₂ : BddBelow (f₂ '' S)) {ε : ℝ}
    (hdiff : ∀ a ∈ S, |f₁ a - f₂ a| ≤ ε) :
    |sInf (f₁ '' S) - sInf (f₂ '' S)| ≤ ε := by
  rw [abs_le]
  constructor
  · have hle : sInf (f₂ '' S) - ε ≤ sInf (f₁ '' S) := by
      refine le_csInf (hS.image f₁) ?_
      rintro _ ⟨a, ha, rfl⟩
      linarith [(abs_le.mp (hdiff a ha)).1, csInf_le hb₂ ⟨a, ha, rfl⟩]
    linarith
  · have hle : sInf (f₁ '' S) - ε ≤ sInf (f₂ '' S) := by
      refine le_csInf (hS.image f₂) ?_
      rintro _ ⟨a, ha, rfl⟩
      linarith [(abs_le.mp (hdiff a ha)).2, csInf_le hb₁ ⟨a, ha, rfl⟩]
    linarith

private lemma measurableArgmaxSelector_inf_attained {Z A : Type*}
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    {U : Z → Set A} (hU : IsContinuousCorrespondence U) {F : Z → A → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    ∃ g : Z → A, Measurable g ∧ (∀ z, g z ∈ U z) ∧
      ∀ z, sInf (F z '' U z) = F z (g z) := by
  let Fneg : Z → A → ℝ := fun z a ↦ -F z a
  have hFneg : Continuous (Function.uncurry Fneg) := hF.neg
  refine ⟨MeasureTheory.measurableArgmaxSelector hU hFneg.continuousOn,
    MeasureTheory.measurable_measurableArgmaxSelector hU hFneg.continuousOn,
    MeasureTheory.measurableArgmaxSelector_mem hU hFneg.continuousOn, fun z ↦ ?_⟩
  have hsup := MeasureTheory.measurableArgmaxSelector_apply_eq_correspondenceSup
    hU hFneg.continuousOn z
  have hFz : ContinuousOn (F z) (U z) :=
    (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
  rw [sInf_image_eq_neg_correspondenceSup U F z (hU.nonempty z)
    (bddBelow_image_of_isCompact (hU.isCompact z) hFz)]
  change -MeasureTheory.correspondenceSup U Fneg z = F z _
  linarith

private lemma integrable_bcf {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (ν : Measure Z) [IsFiniteMeasure ν] (v : Z →ᵇ ℝ) :
    Integrable (fun z' ↦ v z') ν :=
  Integrable.of_bound v.continuous.measurable.aestronglyMeasurable ‖v‖
    (Eventually.of_forall fun z' ↦ v.norm_coe_le_norm z')

private lemma integrable_fst_policyTraj {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (μ : Measure (ℕ → Z × A)) [IsFiniteMeasure μ] {v : Z → ℝ} (hv : Measurable v)
    {C : ℝ} (hbdd : ∀ z, |v z| ≤ C) (t : ℕ) :
    Integrable (fun ω : ℕ → Z × A ↦ v (ω t).1) μ :=
  Integrable.of_bound
    (hv.comp (measurable_fst.comp (measurable_pi_apply t))).aestronglyMeasurable C
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hbdd (ω t).1)

private lemma integrable_pair_policyTraj {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (μ : Measure (ℕ → Z × A)) [IsFiniteMeasure μ] {f : Z → A → ℝ}
    (hf : Measurable (Function.uncurry f)) {C : ℝ} (hbdd : ∀ z a, |f z a| ≤ C) (t : ℕ) :
    Integrable (fun ω : ℕ → Z × A ↦ f (ω t).1 (ω t).2) μ :=
  Integrable.of_bound (hf.comp (measurable_pi_apply t)).aestronglyMeasurable C
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hbdd (ω t).1 (ω t).2)

private lemma integrable_ker_policyTraj {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    (μ : Measure (ℕ → Z × A)) [IsFiniteMeasure μ] {v : Z → ℝ} (hv : Measurable v)
    {C : ℝ} (hbdd : ∀ z, |v z| ≤ C) (t : ℕ) :
    Integrable (fun ω : ℕ → Z × A ↦ ∫ z', v z' ∂η (ω t)) μ :=
  Integrable.of_bound
    (hv.stronglyMeasurable.integral_kernel.measurable.comp
      (measurable_pi_apply t)).aestronglyMeasurable C
    (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using abs_integral_le_of_bound (η (ω t)) hbdd)

private lemma integrable_comp_policyTraj {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (μ : Measure (ℕ → Z × A)) [IsFiniteMeasure μ] {f : Z → A → ℝ}
    (hf : Measurable (Function.uncurry f)) {g : Z → A} (hg : Measurable g)
    {C : ℝ} (hbdd : ∀ z a, |f z a| ≤ C) (t : ℕ) :
    Integrable (fun ω : ℕ → Z × A ↦ f (ω t).1 (g (ω t).1)) μ :=
  Integrable.of_bound
    ((hf.comp (measurable_id.prodMk hg)).comp
      (measurable_fst.comp (measurable_pi_apply t))).aestronglyMeasurable C
    (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using hbdd (ω t).1 (g (ω t).1))

private lemma integrable_ker_comp_policyTraj {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    (μ : Measure (ℕ → Z × A)) [IsFiniteMeasure μ] {v : Z → ℝ} (hv : Measurable v)
    {g : Z → A} (hg : Measurable g) {C : ℝ} (hbdd : ∀ z, |v z| ≤ C) (t : ℕ) :
    Integrable (fun ω : ℕ → Z × A ↦ ∫ z', v z' ∂η ((ω t).1, g (ω t).1)) μ :=
  Integrable.of_bound
    ((hv.stronglyMeasurable.integral_kernel.measurable.comp (measurable_id.prodMk hg)).comp
      (measurable_fst.comp (measurable_pi_apply t))).aestronglyMeasurable C
    (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using abs_integral_le_of_bound (η ((ω t).1, g (ω t).1)) hbdd)

private lemma tendsto_one_sub_half_pow :
    Tendsto (fun n : ℕ ↦ 1 - (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  simpa only [sub_zero] using tendsto_const_nhds.sub h0

end Helpers

/-! ### 1. Finite-Horizon Dynamic Programming Recursion -/

section FiniteHorizonDP

/-- Finite-horizon dynamic programming value function `V_T(z)` defined by backward recursion
`V_0(z) = 0` and `V_{T+1}(z) = inf_{a ∈ U(z)} (k(z, a) + ∫ V_T(z') η(dz' | z, a))`. -/
def finiteHorizonDPValue {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z) (k : Z → A → ℝ) :
    ℕ → Z → ℝ
  | 0, _ => 0
  | T + 1, z => sInf ((fun a ↦ k z a + ∫ z', finiteHorizonDPValue U η k T z' ∂η (z, a)) '' U z)

/-- Base case `finiteHorizonDPValue U η k 0 z = 0`. -/
@[simp, grind =]
lemma finiteHorizonDPValue_zero {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z) (k : Z → A → ℝ) (z : Z) :
    finiteHorizonDPValue U η k 0 z = 0 := by rfl

/-- Backward dynamic programming step for `finiteHorizonDPValue`. -/
lemma finiteHorizonDPValue_succ {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z) (k : Z → A → ℝ) (T : ℕ) (z : Z) :
    finiteHorizonDPValue U η k (T + 1) z =
      sInf ((fun a ↦ k z a + ∫ z', finiteHorizonDPValue U η k T z' ∂η (z, a)) '' U z) := by
  rfl

/-- Uniform bound `|finiteHorizonDPValue U η k T z| ≤ T * Ck` when `|k| ≤ Ck`. -/
lemma abs_finiteHorizonDPValue_le {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    {U : Z → Set A} (hU_ne : ∀ z, (U z).Nonempty)
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck) (T : ℕ) (z : Z) :
    |finiteHorizonDPValue U η k T z| ≤ (T : ℝ) * Ck := by
  induction T generalizing z with
  | zero => simp
  | succ T ih =>
    rw [finiteHorizonDPValue_succ]
    refine (abs_sInf_image_le (hU_ne z) (M := Ck + (T : ℝ) * Ck) fun a _ ↦ ?_).trans_eq
      (by push_cast; ring)
    exact (abs_add_le _ _).trans
      (add_le_add (hk_bdd z a) (abs_integral_le_of_bound (η (z, a)) ih))

/-- Continuity of the finite-horizon dynamic programming value function via Berge's maximum
theorem when `U` is a continuous correspondence, `k` is jointly continuous, and `η` is weakly
Feller. -/
theorem continuous_finiteHorizonDPValue {Z A : Type*} [TopologicalSpace Z] [TopologicalSpace A]
    [MeasurableSpace Z] [MeasurableSpace A] {U : Z → Set A}
    (hU : IsContinuousCorrespondence U) (η : ProbabilityTheory.Kernel (Z × A) Z)
    {k : Z → A → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    (T : ℕ) :
    Continuous (finiteHorizonDPValue U η k T) := by
  induction T with
  | zero => exact continuous_const
  | succ T ih =>
    let F : Z → A → ℝ := fun z a ↦ k z a + ∫ z', finiteHorizonDPValue U η k T z' ∂η (z, a)
    have hF : Continuous (Function.uncurry F) := hk_cont.add (hη_cont _ ih)
    have h_eq : finiteHorizonDPValue U η k (T + 1) = fun z ↦ sInf (F z '' U z) :=
      funext fun z ↦ finiteHorizonDPValue_succ U η k T z
    rw [h_eq]
    exact continuous_correspondenceInf hU hF

section FiniteHorizonCompact

variable {Z A : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]

/-- Finite-horizon dynamic programming verification lower bound: every admissible
history-dependent policy incurs expected finite-horizon cost at least
`finiteHorizonDPValue U η k T z₀`. -/
theorem finiteHorizonDPValue_le_finiteHorizonCost
    {U : Z → Set A} (hU : IsContinuousCorrespondence U)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    {π : HistoryPolicy Z A} (hπ : IsAdmissiblePolicy U π) (T : ℕ) (z₀ : Z) :
    finiteHorizonDPValue U η k T z₀ ≤ finiteHorizonCost η k π T z₀ := by
  obtain ⟨Ck, -, hk_bdd⟩ := exists_abs_bound_of_continuous_compact hk_cont
  have hk_meas : Measurable (Function.uncurry k) := hk_cont.measurable
  have hv_meas : ∀ m, Measurable (finiteHorizonDPValue U η k m) := fun m ↦
    (continuous_finiteHorizonDPValue hU η hk_cont hη_cont m).measurable
  let μ := policyTrajMeasure η π z₀
  let H : ℕ → ℝ := fun t ↦ ∫ ω, finiteHorizonDPValue U η k (T - t) (ω t).1 ∂μ
  have hstep : ∀ t ∈ Finset.range T, H t - H (t + 1) ≤ ∫ ω, k (ω t).1 (ω t).2 ∂μ := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hsplit : T - t = (T - (t + 1)) + 1 := by omega
    have hm_bdd : ∀ z, |finiteHorizonDPValue U η k (T - (t + 1)) z| ≤
        ((T - (t + 1) : ℕ) : ℝ) * Ck :=
      abs_finiteHorizonDPValue_le hU.nonempty η hk_bdd (T - (t + 1))
    have h_ae : ∀ᵐ ω ∂μ, finiteHorizonDPValue U η k (T - t) (ω t).1 ≤
        k (ω t).1 (ω t).2 + ∫ z', finiteHorizonDPValue U η k (T - (t + 1)) z' ∂η (ω t) := by
      filter_upwards [ae_mem_graph_policyTrajMeasure hU_graph η hπ z₀ t] with ω hω
      rw [hsplit, finiteHorizonDPValue_succ]
      refine csInf_le (bddBelow_image_of_abs_le (U (ω t).1)
        (Ck + ((T - (t + 1) : ℕ) : ℝ) * Ck) fun a _ ↦ ?_) ⟨(ω t).2, hω, rfl⟩
      exact (abs_add_le _ _).trans (add_le_add (hk_bdd (ω t).1 a)
        (abs_integral_le_of_bound (η ((ω t).1, a)) hm_bdd))
    have ht_int := integrable_fst_policyTraj μ (hv_meas (T - t))
      (abs_finiteHorizonDPValue_le hU.nonempty η hk_bdd (T - t)) t
    have hk_int := integrable_pair_policyTraj μ hk_meas hk_bdd t
    have hker_int := integrable_ker_policyTraj η μ (hv_meas (T - (t + 1))) hm_bdd t
    have h_mono := integral_mono_ae ht_int (hk_int.add hker_int) h_ae
    have h_succ := integral_succ_fst_policyTrajMeasure η π z₀ t (hv_meas (T - (t + 1))) hm_bdd
    simp only [Pi.add_apply] at h_mono
    rw [integral_add hk_int hker_int, ← h_succ] at h_mono
    dsimp only [H]
    linarith
  have h_sum := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub' H T, ← finiteHorizonCost_def] at h_sum
  have hH0 : H 0 = finiteHorizonDPValue U η k T z₀ := by
    dsimp only [H]
    simpa [Nat.sub_zero] using integral_eval_zero_fst_policyTrajMeasure η π z₀ (hv_meas T)
  have hHT : H T = 0 := by
    dsimp only [H]
    simp [finiteHorizonDPValue_zero]
  linarith

/-- Existence of an optimal admissible nonstationary deterministic Markov policy attaining the
finite-horizon dynamic programming value function for all initial states `z₀`. -/
theorem exists_ofNonstationaryMarkov_finiteHorizonCost_eq_dpValue
    {U : Z → Set A} (hU : IsContinuousCorrespondence U)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    (T : ℕ) :
    ∃ (g : ℕ → Z → A) (hg : ∀ n, Measurable (g n)),
      IsAdmissiblePolicy U (HistoryPolicy.ofNonstationaryMarkov g hg) ∧
        ∀ z₀ : Z, finiteHorizonCost η k (HistoryPolicy.ofNonstationaryMarkov g hg) T z₀ =
          finiteHorizonDPValue U η k T z₀ := by
  obtain ⟨Ck, -, hk_bdd⟩ := exists_abs_bound_of_continuous_compact hk_cont
  have hk_meas : Measurable (Function.uncurry k) := hk_cont.measurable
  have hv_cont : ∀ m, Continuous (finiteHorizonDPValue U η k m) :=
    continuous_finiteHorizonDPValue hU η hk_cont hη_cont
  have hv_meas : ∀ m, Measurable (finiteHorizonDPValue U η k m) := fun m ↦ (hv_cont m).measurable
  have h_sel : ∀ m : ℕ, ∃ sel : Z → A, Measurable sel ∧ (∀ z, sel z ∈ U z) ∧
      ∀ z, finiteHorizonDPValue U η k (m + 1) z =
        k z (sel z) + ∫ z', finiteHorizonDPValue U η k m z' ∂η (z, sel z) := fun m ↦
    measurableArgmaxSelector_inf_attained hU (hk_cont.add (hη_cont _ (hv_cont m)))
  choose sel hsel_meas hsel_mem hsel_eq using h_sel
  let g : ℕ → Z → A := fun t ↦ if t < T then sel (T - 1 - t) else sel 0
  have hg : ∀ n, Measurable (g n) := fun n ↦ by by_cases hn : n < T <;> simp [g, hn, hsel_meas]
  have hg_mem : ∀ n z, g n z ∈ U z := fun n z ↦ by by_cases hn : n < T <;> simp [g, hn, hsel_mem]
  have hU_meas : ∀ z, MeasurableSet (U z) :=
    fun z ↦ (measurable_const.prodMk measurable_id) hU_graph
  refine ⟨g, hg, isAdmissiblePolicy_ofNonstationaryMarkov_of_measurableSet hU_meas hg hg_mem,
    fun z₀ ↦ ?_⟩
  let π := HistoryPolicy.ofNonstationaryMarkov g hg
  let μ := policyTrajMeasure η π z₀
  let H : ℕ → ℝ := fun t ↦ ∫ ω, finiteHorizonDPValue U η k (T - t) (ω t).1 ∂μ
  have hstep : ∀ t ∈ Finset.range T, H t - H (t + 1) = ∫ ω, k (ω t).1 (ω t).2 ∂μ := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hsplit : T - t = (T - 1 - t) + 1 := by omega
    have hnext : T - (t + 1) = T - 1 - t := by omega
    have hm_bdd : ∀ z, |finiteHorizonDPValue U η k (T - (t + 1)) z| ≤
        ((T - (t + 1) : ℕ) : ℝ) * Ck :=
      abs_finiteHorizonDPValue_le hU.nonempty η hk_bdd (T - (t + 1))
    have hgt : g t = sel (T - 1 - t) := by simp [g, ht]
    have h_pt : ∀ z, finiteHorizonDPValue U η k (T - t) z =
        k z (g t z) + ∫ z', finiteHorizonDPValue U η k (T - (t + 1)) z' ∂η (z, g t z) := by
      intro z; rw [hsplit, hgt, hnext, hsel_eq]
    have hk_eq : ∫ ω, k (ω t).1 (ω t).2 ∂μ = ∫ ω, k (ω t).1 (g t (ω t).1) ∂μ :=
      integral_eval_ofNonstationaryMarkov_of_bound η g hg z₀ t hk_meas.aestronglyMeasurable
        fun p ↦ hk_bdd p.1 p.2
    have hker_meas : Measurable (fun p : Z × A ↦
        ∫ z', finiteHorizonDPValue U η k (T - (t + 1)) z' ∂η p) :=
      (hv_meas (T - (t + 1))).stronglyMeasurable.integral_kernel.measurable
    have hker_eq : ∫ ω, ∫ z', finiteHorizonDPValue U η k (T - (t + 1)) z' ∂η (ω t) ∂μ =
        ∫ ω, ∫ z', finiteHorizonDPValue U η k (T - (t + 1)) z' ∂η ((ω t).1, g t (ω t).1) ∂μ :=
      integral_eval_ofNonstationaryMarkov_of_bound η g hg z₀ t hker_meas.aestronglyMeasurable
        fun p ↦ abs_integral_le_of_bound (η p) hm_bdd
    have hk_f_int := integrable_comp_policyTraj μ hk_meas (hg t) hk_bdd t
    have hker_f_int := integrable_ker_comp_policyTraj η μ (hv_meas (T - (t + 1))) (hg t) hm_bdd t
    have h_int_eq : ∫ ω, finiteHorizonDPValue U η k (T - t) (ω t).1 ∂μ =
        ∫ ω, k (ω t).1 (g t (ω t).1) +
          ∫ z', finiteHorizonDPValue U η k (T - (t + 1)) z' ∂η ((ω t).1, g t (ω t).1) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ h_pt (ω t).1)
    have h_succ := integral_succ_fst_policyTrajMeasure η π z₀ t (hv_meas (T - (t + 1))) hm_bdd
    dsimp only [H]
    rw [h_int_eq, integral_add hk_f_int hker_f_int, ← hk_eq, ← hker_eq, ← h_succ]
    ring
  have h_sum := Finset.sum_congr rfl hstep
  rw [Finset.sum_range_sub' H T, ← finiteHorizonCost_def] at h_sum
  have hH0 : H 0 = finiteHorizonDPValue U η k T z₀ := by
    dsimp only [H]
    simpa [Nat.sub_zero] using integral_eval_zero_fst_policyTrajMeasure η π z₀ (hv_meas T)
  have hHT : H T = 0 := by
    dsimp only [H]
    simp [finiteHorizonDPValue_zero]
  linarith

/-- Identification of `optFiniteHorizonCost U η k T z₀` with the backward dynamic programming
value `finiteHorizonDPValue U η k T z₀`. -/
theorem optFiniteHorizonCost_eq_finiteHorizonDPValue
    {U : Z → Set A} (hU : IsContinuousCorrespondence U)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    (T : ℕ) (z₀ : Z) :
    optFiniteHorizonCost U η k T z₀ = finiteHorizonDPValue U η k T z₀ := by
  obtain ⟨Ck, -, hk_bdd⟩ := exists_abs_bound_of_continuous_compact hk_cont
  obtain ⟨g, hg, hπ_adm, h_cost⟩ :=
    exists_ofNonstationaryMarkov_finiteHorizonCost_eq_dpValue hU hU_graph η hk_cont hη_cont T
  have : Nonempty {π : HistoryPolicy Z A // IsAdmissiblePolicy U π} :=
    ⟨⟨HistoryPolicy.ofNonstationaryMarkov g hg, hπ_adm⟩⟩
  refine le_antisymm ?_ ?_
  · rw [← h_cost z₀]
    exact optFiniteHorizonCost_le_of_isAdmissiblePolicy η hk_bdd hπ_adm T z₀
  · rw [optFiniteHorizonCost_def]
    exact le_ciInf fun π ↦
      finiteHorizonDPValue_le_finiteHorizonCost hU hU_graph η hk_cont hη_cont π.2 T z₀

/-- Continuity of `optFiniteHorizonCost U η k T` on compact metric Borel spaces. -/
theorem continuous_optFiniteHorizonCost
    {U : Z → Set A} (hU : IsContinuousCorrespondence U)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    (T : ℕ) :
    Continuous (optFiniteHorizonCost U η k T) := by
  have h_eq : optFiniteHorizonCost U η k T = finiteHorizonDPValue U η k T := funext fun z₀ ↦
    optFiniteHorizonCost_eq_finiteHorizonDPValue hU hU_graph η hk_cont hη_cont T z₀
  rw [h_eq]
  exact continuous_finiteHorizonDPValue hU η hk_cont hη_cont T

end FiniteHorizonCompact

end FiniteHorizonDP

/-! ### 2. Discounted Bellman Operator and Banach Fixed Point -/

section DiscountedBellman

/-- Discounted Bellman operator on `Z →ᵇ ℝ`:
`(T_β v)(z) = inf_{a ∈ U(z)} (k(z, a) + β ∫ v(z') η(dz' | z, a))`. -/
def mdpDiscountedBellmanOp {Z A : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace A] [MeasurableSpace Z] [MeasurableSpace A]
    (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z) (k : Z → A → ℝ)
    (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    (hU : IsContinuousCorrespondence U) (β : ℝ) (v : Z →ᵇ ℝ) : Z →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun z ↦ sInf ((fun a ↦ k z a + β * ∫ z', v z' ∂η (z, a)) '' U z),
      continuous_correspondenceInf hU
        (hk_cont.add (continuous_const.mul (hη_cont v v.continuous)))⟩

/-- Definitional formula for `mdpDiscountedBellmanOp`. -/
lemma mdpDiscountedBellmanOp_def {Z A : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace A] [MeasurableSpace Z] [MeasurableSpace A]
    (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z) (k : Z → A → ℝ)
    (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    (hU : IsContinuousCorrespondence U) (β : ℝ) (v : Z →ᵇ ℝ) :
    mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β v =
      BoundedContinuousFunction.mkOfCompact
        ⟨fun z ↦ sInf ((fun a ↦ k z a + β * ∫ z', v z' ∂η (z, a)) '' U z),
          continuous_correspondenceInf hU
            (hk_cont.add (continuous_const.mul (hη_cont v v.continuous)))⟩ := by rfl

/-- Pointwise evaluation formula for `mdpDiscountedBellmanOp`. -/
@[simp, grind =]
lemma mdpDiscountedBellmanOp_apply {Z A : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace A] [MeasurableSpace Z] [MeasurableSpace A]
    (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z) (k : Z → A → ℝ)
    (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    (hU : IsContinuousCorrespondence U) (β : ℝ) (v : Z →ᵇ ℝ) (z : Z) :
    mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β v z =
      sInf ((fun a ↦ k z a + β * ∫ z', v z' ∂η (z, a)) '' U z) := by rfl

section BellmanFixedPoint

variable {Z A : Type*} [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace A]
  [MeasurableSpace Z] [OpensMeasurableSpace Z] [MeasurableSpace A]
  (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z)
  [ProbabilityTheory.IsMarkovKernel η] (k : Z → A → ℝ)
  (hk_cont : Continuous (Function.uncurry k))
  (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
  (hU : IsContinuousCorrespondence U)

/-- `mdpDiscountedBellmanOp ... β` is a `β`-contraction on `Z →ᵇ ℝ` for `0 ≤ β < 1`. -/
theorem contractingWith_mdpDiscountedBellmanOp {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ContractingWith ⟨β, hβ₀⟩ (mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β) := by
  refine ⟨hβ₁, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  change dist (mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β u)
    (mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β v) ≤ β * dist u v
  rw [BoundedContinuousFunction.dist_le (mul_nonneg hβ₀ dist_nonneg)]
  intro z
  let fu : A → ℝ := fun a ↦ k z a + β * ∫ z', u z' ∂η (z, a)
  let fv : A → ℝ := fun a ↦ k z a + β * ∫ z', v z' ∂η (z, a)
  have hfu_cont : ContinuousOn fu (U z) :=
    ((hk_cont.add (continuous_const.mul (hη_cont u u.continuous))).comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hfv_cont : ContinuousOn fv (U z) :=
    ((hk_cont.add (continuous_const.mul (hη_cont v v.continuous))).comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hdiff : ∀ a ∈ U z, |fu a - fv a| ≤ β * dist u v := fun a _ ↦ by
    have hsub : |∫ z', u z' ∂η (z, a) - ∫ z', v z' ∂η (z, a)| ≤ dist u v := by
      rw [← integral_sub (integrable_bcf (η (z, a)) u) (integrable_bcf (η (z, a)) v)]
      refine abs_integral_le_of_bound (η (z, a)) fun z' ↦ ?_
      rw [← Real.dist_eq]
      exact BoundedContinuousFunction.dist_coe_le_dist z'
    have hfu_sub : fu a - fv a = β * (∫ z', u z' ∂η (z, a) - ∫ z', v z' ∂η (z, a)) := by
      dsimp only [fu, fv]; ring
    rw [hfu_sub, abs_mul, abs_of_nonneg hβ₀]
    exact mul_le_mul_of_nonneg_left hsub hβ₀
  rw [mdpDiscountedBellmanOp_apply, mdpDiscountedBellmanOp_apply, Real.dist_eq]
  exact abs_sInf_image_sub_le (hU.nonempty z)
    (bddBelow_image_of_isCompact (hU.isCompact z) hfu_cont)
    (bddBelow_image_of_isCompact (hU.isCompact z) hfv_cont) hdiff

/-- Unique Banach fixed point `V_β ∈ Z →ᵇ ℝ` of `mdpDiscountedBellmanOp` for `0 ≤ β < 1`
(and `0` otherwise). -/
def optDiscountedBCF (β : ℝ) : Z →ᵇ ℝ :=
  if hβ : 0 ≤ β ∧ β < 1 then
    (contractingWith_mdpDiscountedBellmanOp U η k hk_cont hη_cont hU hβ.1 hβ.2).fixedPoint
      (mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β)
  else 0

/-- Definitional formula for `optDiscountedBCF` when `0 ≤ β < 1`. -/
lemma optDiscountedBCF_def {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    optDiscountedBCF U η k hk_cont hη_cont hU β =
      (contractingWith_mdpDiscountedBellmanOp U η k hk_cont hη_cont hU hβ₀ hβ₁).fixedPoint
        (mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β) := by
  simp only [optDiscountedBCF, hβ₀, hβ₁, and_self, ↓reduceDIte]

/-- Fixed-point Bellman equation `mdpDiscountedBellmanOp ... β (optDiscountedBCF ... β) = ...`. -/
theorem optDiscountedBCF_bellman_eq {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β
        (optDiscountedBCF U η k hk_cont hη_cont hU β) =
      optDiscountedBCF U η k hk_cont hη_cont hU β := by
  rw [optDiscountedBCF_def U η k hk_cont hη_cont hU hβ₀ hβ₁]
  exact (contractingWith_mdpDiscountedBellmanOp U η k hk_cont hη_cont hU
    hβ₀ hβ₁).fixedPoint_isFixedPt

/-- Pointwise discounted Bellman equation for `optDiscountedBCF`. -/
theorem optDiscountedBCF_apply_eq {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (z : Z) :
    optDiscountedBCF U η k hk_cont hη_cont hU β z =
      sInf ((fun a ↦ k z a +
        β * ∫ z', optDiscountedBCF U η k hk_cont hη_cont hU β z' ∂η (z, a)) '' U z) := by
  have hfp := DFunLike.congr_fun
    (optDiscountedBCF_bellman_eq U η k hk_cont hη_cont hU hβ₀ hβ₁) z
  simpa only [mdpDiscountedBellmanOp_apply] using hfp.symm

/-- Uniqueness of the discounted Bellman fixed point in `Z →ᵇ ℝ`. -/
theorem optDiscountedBCF_eq_of_fixedPt {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {v : Z →ᵇ ℝ}
    (hv : mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β v = v) :
    v = optDiscountedBCF U η k hk_cont hη_cont hU β := by
  rw [optDiscountedBCF_def U η k hk_cont hη_cont hU hβ₀ hβ₁]
  exact (contractingWith_mdpDiscountedBellmanOp U η k hk_cont hη_cont hU
    hβ₀ hβ₁).fixedPoint_unique hv

/-- Value iteration convergence of `mdpDiscountedBellmanOp` to `optDiscountedBCF`. -/
theorem tendsto_iterate_optDiscountedBCF {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (v₀ : Z →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ (mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β)^[n] v₀)
      atTop (𝓝 (optDiscountedBCF U η k hk_cont hη_cont hU β)) := by
  rw [optDiscountedBCF_def U η k hk_cont hη_cont hU hβ₀ hβ₁]
  exact (contractingWith_mdpDiscountedBellmanOp U η k hk_cont hη_cont hU
    hβ₀ hβ₁).tendsto_iterate_fixedPoint v₀

end BellmanFixedPoint

/-- Uniform norm bound `‖optDiscountedBCF ... β‖ ≤ Ck / (1 - β)` when `|k| ≤ Ck`. -/
theorem norm_optDiscountedBCF_le {Z A : Type*} [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    [TopologicalSpace A] [MeasurableSpace Z] [OpensMeasurableSpace Z] [MeasurableSpace A]
    (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    (k : Z → A → ℝ) (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    (hU : IsContinuousCorrespondence U) {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ‖optDiscountedBCF U η k hk_cont hη_cont hU β‖ ≤ Ck / (1 - β) := by
  let T := mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β
  let V := optDiscountedBCF U η k hk_cont hη_cont hU β
  have hT0 : ‖T 0‖ ≤ Ck := by
    rw [BoundedContinuousFunction.norm_le (by
      obtain ⟨z₀⟩ := ‹Nonempty Z›
      obtain ⟨a₀, _⟩ := hU.nonempty z₀
      exact (abs_nonneg _).trans (hk_bdd z₀ a₀))]
    intro z
    rw [Real.norm_eq_abs, mdpDiscountedBellmanOp_apply]
    refine abs_sInf_image_le (hU.nonempty z) fun a _ ↦ ?_
    simpa using hk_bdd z a
  have hfp : T V = V := optDiscountedBCF_bellman_eq U η k hk_cont hη_cont hU hβ₀ hβ₁
  have h_lip := (contractingWith_mdpDiscountedBellmanOp U η k hk_cont hη_cont hU hβ₀ hβ₁).2
  have hdist : dist V (T 0) ≤ β * ‖V‖ := by
    have h0 := h_lip.dist_le_mul V 0
    change dist (T V) (T 0) ≤ β * dist V 0 at h0
    simpa only [V, hfp, dist_zero_right] using h0
  have htri : ‖V‖ ≤ dist V (T 0) + ‖T 0‖ := by
    simpa only [dist_zero_right] using dist_triangle V (T 0) 0
  rw [le_div_iff₀ (sub_pos.mpr hβ₁)]
  linarith

/-- Preservation of `LipschitzWith L` by `mdpDiscountedBellmanOp ... β` passes to the Banach
fixed point `optDiscountedBCF ... β`. -/
theorem lipschitzWith_optDiscountedBCF {Z A : Type*} [PseudoMetricSpace Z] [CompactSpace Z]
    [TopologicalSpace A] [MeasurableSpace Z] [OpensMeasurableSpace Z] [MeasurableSpace A]
    (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    (k : Z → A → ℝ) (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    (hU : IsContinuousCorrespondence U) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {L : ℝ≥0}
    (hInv : ∀ v : Z →ᵇ ℝ, LipschitzWith L v →
      LipschitzWith L (mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β v)) :
    LipschitzWith L (optDiscountedBCF U η k hk_cont hη_cont hU β) := by
  let T := mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β
  have hiter_lip : ∀ n : ℕ, LipschitzWith L (T^[n] 0) := fun n ↦ by
    induction n with
    | zero =>
      exact LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
        simp [mul_nonneg L.coe_nonneg dist_nonneg]
    | succ n ih => rw [Function.iterate_succ_apply']; exact hInv _ ih
  have hlim := tendsto_iterate_optDiscountedBCF U η k hk_cont hη_cont hU hβ₀ hβ₁ 0
  have hpt : ∀ z : Z, Tendsto (fun n : ℕ ↦ (T^[n] 0) z) atTop
      (𝓝 (optDiscountedBCF U η k hk_cont hη_cont hU β z)) := fun z ↦
    ((BoundedContinuousFunction.evalCLM ℝ z).continuous.tendsto _).comp hlim
  exact LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦
    le_of_tendsto ((hpt z₁).dist (hpt z₂))
      (Eventually.of_forall fun n ↦ (hiter_lip n).dist_le_mul z₁ z₂)

private lemma tendsto_discount_remainder_zero {Z A : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [MeasurableSpace A] (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (π : HistoryPolicy Z A) (z₀ : Z)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (V : Z →ᵇ ℝ) :
    Tendsto (fun T : ℕ ↦ β ^ T * ∫ ω, V (ω T).1 ∂(policyTrajMeasure η π z₀)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun T ↦ ?_)
    (by simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const ‖V‖)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ T)]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_le_of_bound (policyTrajMeasure η π z₀) fun ω ↦ by
      simpa [Real.norm_eq_abs] using V.norm_coe_le_norm (ω T).1)
    (pow_nonneg hβ₀ T)

section DiscountedMetric

variable {Z A : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]

/-- Existence of a Borel measurable stationary deterministic Markov policy attaining the
discounted Bellman optimality equation pointwise. -/
theorem exists_measurable_selector_optDiscountedBCF
    (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    (k : Z → A → ℝ) (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    (hU : IsContinuousCorrespondence U) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ∃ gβ : Z → A, Measurable gβ ∧ (∀ z, gβ z ∈ U z) ∧
      ∀ z, optDiscountedBCF U η k hk_cont hη_cont hU β z =
        k z (gβ z) + β * ∫ z', optDiscountedBCF U η k hk_cont hη_cont hU β z' ∂η (z, gβ z) := by
  let V := optDiscountedBCF U η k hk_cont hη_cont hU β
  let F : Z → A → ℝ := fun z a ↦ k z a + β * ∫ z', V z' ∂η (z, a)
  have hF_cont : Continuous (Function.uncurry F) :=
    hk_cont.add (continuous_const.mul (hη_cont V V.continuous))
  obtain ⟨gβ, hgβ, hgβ_mem, hgβ_min⟩ := measurableArgmaxSelector_inf_attained hU hF_cont
  refine ⟨gβ, hgβ, hgβ_mem, fun z ↦ ?_⟩
  rw [optDiscountedBCF_apply_eq U η k hk_cont hη_cont hU hβ₀ hβ₁ z]
  exact hgβ_min z

/-- Lower bound: the discounted Bellman fixed point `optDiscountedBCF` is at most the discounted
cost of every admissible history-dependent policy. -/
theorem optDiscountedBCF_le_discountedCost
    {U : Z → Set A} (hU : IsContinuousCorrespondence U)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {π : HistoryPolicy Z A} (hπ : IsAdmissiblePolicy U π)
    (z₀ : Z) :
    optDiscountedBCF U η k hk_cont hη_cont hU β z₀ ≤ discountedCost η k π β z₀ := by
  obtain ⟨Ck, -, hk_bdd⟩ := exists_abs_bound_of_continuous_compact hk_cont
  have hk_meas : Measurable (Function.uncurry k) := hk_cont.measurable
  let V := optDiscountedBCF U η k hk_cont hη_cont hU β
  have hV_meas : Measurable V := V.continuous.measurable
  have hV_bdd : ∀ z, |V z| ≤ ‖V‖ := fun z ↦ by
    simpa [Real.norm_eq_abs] using V.norm_coe_le_norm z
  let μ := policyTrajMeasure η π z₀
  let H : ℕ → ℝ := fun t ↦ β ^ t * ∫ ω, V (ω t).1 ∂μ
  have hstep : ∀ t : ℕ, H t - H (t + 1) ≤ β ^ t * ∫ ω, k (ω t).1 (ω t).2 ∂μ := fun t ↦ by
    have h_ae : ∀ᵐ ω ∂μ, V (ω t).1 ≤ k (ω t).1 (ω t).2 + β * ∫ z', V z' ∂η (ω t) := by
      filter_upwards [ae_mem_graph_policyTrajMeasure hU_graph η hπ z₀ t] with ω hω
      rw [optDiscountedBCF_apply_eq U η k hk_cont hη_cont hU hβ₀ hβ₁]
      refine csInf_le (bddBelow_image_of_abs_le (U (ω t).1) (Ck + β * ‖V‖) fun a _ ↦ ?_)
        ⟨(ω t).2, hω, rfl⟩
      refine (abs_add_le _ _).trans (add_le_add (hk_bdd (ω t).1 a) ?_)
      rw [abs_mul, abs_of_nonneg hβ₀]
      exact mul_le_mul_of_nonneg_left (abs_integral_le_of_bound (η ((ω t).1, a)) hV_bdd) hβ₀
    have hV_int := integrable_fst_policyTraj μ hV_meas hV_bdd t
    have hk_int := integrable_pair_policyTraj μ hk_meas hk_bdd t
    have hker_int := (integrable_ker_policyTraj η μ hV_meas hV_bdd t).const_mul β
    have h_mono := integral_mono_ae hV_int (hk_int.add hker_int) h_ae
    have h_succ := integral_succ_fst_policyTrajMeasure η π z₀ t hV_meas hV_bdd
    simp only [Pi.add_apply] at h_mono
    rw [integral_add hk_int hker_int, integral_const_mul, ← h_succ] at h_mono
    have hmul := mul_le_mul_of_nonneg_left h_mono (pow_nonneg hβ₀ t)
    have hdist : β ^ t * ((∫ ω, k (ω t).1 (ω t).2 ∂μ) + β * ∫ ω, V (ω (t + 1)).1 ∂μ) =
        β ^ t * (∫ ω, k (ω t).1 (ω t).2 ∂μ) + β ^ (t + 1) * ∫ ω, V (ω (t + 1)).1 ∂μ := by
      ring
    dsimp only [H]
    linarith
  have h_part : ∀ T : ℕ,
      V z₀ - H T ≤ ∑ t ∈ Finset.range T, β ^ t * ∫ ω, k (ω t).1 (ω t).2 ∂μ := fun T ↦ by
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep t
    rw [Finset.sum_range_sub' H T] at hsum
    have hH0 : H 0 = V z₀ := by
      dsimp only [H]; rw [pow_zero, one_mul]
      exact integral_eval_zero_fst_policyTrajMeasure η π z₀ hV_meas
    rwa [hH0] at hsum
  have h_lhs : Tendsto (fun T : ℕ ↦ V z₀ - H T) atTop (𝓝 (V z₀)) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_discount_remainder_zero η π z₀ hβ₀ hβ₁ V)
  have h_rhs : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.range T, β ^ t * ∫ ω, k (ω t).1 (ω t).2 ∂μ)
      atTop (𝓝 (discountedCost η k π β z₀)) := by
    rw [discountedCost_def]
    exact (summable_discountedCost η hk_bdd π hβ₀ hβ₁ z₀).tendsto_sum_tsum_nat
  exact le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall h_part)

/-- Any Borel measurable selector `gβ` attaining the discounted Bellman equation pointwise
achieves `discountedCost η k (HistoryPolicy.ofMarkov gβ hgβ) β z₀ = optDiscountedBCF ...`. -/
theorem discountedCost_ofMarkov_eq_optDiscountedBCF
    (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    (hU : IsContinuousCorrespondence U) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {gβ : Z → A} (hgβ : Measurable gβ)
    (hgβ_min : ∀ z, optDiscountedBCF U η k hk_cont hη_cont hU β z =
      k z (gβ z) + β * ∫ z', optDiscountedBCF U η k hk_cont hη_cont hU β z' ∂η (z, gβ z))
    (z₀ : Z) :
    discountedCost η k (HistoryPolicy.ofMarkov gβ hgβ) β z₀ =
      optDiscountedBCF U η k hk_cont hη_cont hU β z₀ := by
  obtain ⟨Ck, -, hk_bdd⟩ := exists_abs_bound_of_continuous_compact hk_cont
  have hk_meas : Measurable (Function.uncurry k) := hk_cont.measurable
  let V := optDiscountedBCF U η k hk_cont hη_cont hU β
  have hV_meas : Measurable V := V.continuous.measurable
  have hV_bdd : ∀ z, |V z| ≤ ‖V‖ := fun z ↦ by
    simpa [Real.norm_eq_abs] using V.norm_coe_le_norm z
  let π := HistoryPolicy.ofMarkov gβ hgβ
  let μ := policyTrajMeasure η π z₀
  let H : ℕ → ℝ := fun t ↦ β ^ t * ∫ ω, V (ω t).1 ∂μ
  have hstep : ∀ t : ℕ, H t - H (t + 1) = β ^ t * ∫ ω, k (ω t).1 (ω t).2 ∂μ := fun t ↦ by
    have hk_eq : ∫ ω, k (ω t).1 (ω t).2 ∂μ = ∫ ω, k (ω t).1 (gβ (ω t).1) ∂μ := by
      dsimp only [μ, π]
      rw [HistoryPolicy.ofMarkov_eq_ofNonstationaryMarkov]
      exact integral_eval_ofNonstationaryMarkov_of_bound η (fun _ ↦ gβ) (fun _ ↦ hgβ) z₀ t
        hk_meas.aestronglyMeasurable fun p ↦ hk_bdd p.1 p.2
    have hker_meas : Measurable (fun p : Z × A ↦ ∫ z', V z' ∂η p) :=
      hV_meas.stronglyMeasurable.integral_kernel.measurable
    have hker_eq : ∫ ω, ∫ z', V z' ∂η (ω t) ∂μ =
        ∫ ω, ∫ z', V z' ∂η ((ω t).1, gβ (ω t).1) ∂μ := by
      dsimp only [μ, π]
      rw [HistoryPolicy.ofMarkov_eq_ofNonstationaryMarkov]
      exact integral_eval_ofNonstationaryMarkov_of_bound η (fun _ ↦ gβ) (fun _ ↦ hgβ) z₀ t
        hker_meas.aestronglyMeasurable fun p ↦ abs_integral_le_of_bound (η p) hV_bdd
    have hk_g_int := integrable_comp_policyTraj μ hk_meas hgβ hk_bdd t
    have hker_g_int := (integrable_ker_comp_policyTraj η μ hV_meas hgβ hV_bdd t).const_mul β
    have h_int_eq : ∫ ω, V (ω t).1 ∂μ =
        ∫ ω, k (ω t).1 (gβ (ω t).1) + β * ∫ z', V z' ∂η ((ω t).1, gβ (ω t).1) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ hgβ_min (ω t).1)
    have h_succ := integral_succ_fst_policyTrajMeasure η π z₀ t hV_meas hV_bdd
    dsimp only [H]
    rw [h_int_eq, integral_add hk_g_int hker_g_int, integral_const_mul, ← hk_eq, ← hker_eq,
      ← h_succ]
    ring
  have h_part : ∀ T : ℕ,
      V z₀ - H T = ∑ t ∈ Finset.range T, β ^ t * ∫ ω, k (ω t).1 (ω t).2 ∂μ := fun T ↦ by
    have hsum := Finset.sum_congr rfl fun t (_ : t ∈ Finset.range T) ↦ hstep t
    rw [Finset.sum_range_sub' H T] at hsum
    have hH0 : H 0 = V z₀ := by
      dsimp only [H]; rw [pow_zero, one_mul]
      exact integral_eval_zero_fst_policyTrajMeasure η π z₀ hV_meas
    rwa [hH0] at hsum
  have h_lhs : Tendsto (fun T : ℕ ↦ V z₀ - H T) atTop (𝓝 (V z₀)) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_discount_remainder_zero η π z₀ hβ₀ hβ₁ V)
  have h_rhs : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.range T, β ^ t * ∫ ω, k (ω t).1 (ω t).2 ∂μ)
      atTop (𝓝 (discountedCost η k π β z₀)) := by
    rw [discountedCost_def]
    exact (summable_discountedCost η hk_bdd π hβ₀ hβ₁ z₀).tendsto_sum_tsum_nat
  exact tendsto_nhds_unique (h_rhs.congr fun T ↦ (h_part T).symm) h_lhs

/-- Identification of `optDiscountedCost U η k β z₀` with the Banach fixed point
`optDiscountedBCF ... β z₀` for `0 ≤ β < 1`. -/
theorem optDiscountedCost_eq_optDiscountedBCF
    {U : Z → Set A} (hU : IsContinuousCorrespondence U)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (z₀ : Z) :
    optDiscountedCost U η k β z₀ = optDiscountedBCF U η k hk_cont hη_cont hU β z₀ := by
  obtain ⟨Ck, -, hk_bdd⟩ := exists_abs_bound_of_continuous_compact hk_cont
  obtain ⟨gβ, hgβ, hgβ_mem, hgβ_min⟩ :=
    exists_measurable_selector_optDiscountedBCF U η k hk_cont hη_cont hU hβ₀ hβ₁
  have hU_meas : ∀ z, MeasurableSet (U z) :=
    fun z ↦ (measurable_const.prodMk measurable_id) hU_graph
  have h_adm := isAdmissiblePolicy_ofMarkov_of_measurableSet hU_meas hgβ hgβ_mem
  have : Nonempty {π : HistoryPolicy Z A // IsAdmissiblePolicy U π} :=
    ⟨⟨HistoryPolicy.ofMarkov gβ hgβ, h_adm⟩⟩
  refine le_antisymm ?_ ?_
  · rw [← discountedCost_ofMarkov_eq_optDiscountedBCF U η hk_cont hη_cont hU hβ₀ hβ₁ hgβ
      hgβ_min z₀]
    exact optDiscountedCost_le_of_isAdmissiblePolicy η hk_bdd h_adm hβ₀ hβ₁ z₀
  · rw [optDiscountedCost_def]
    exact le_ciInf fun π ↦
      optDiscountedBCF_le_discountedCost hU hU_graph η hk_cont hη_cont hβ₀ hβ₁ π.2 z₀

/-- Optimality of any measurable discounted Bellman selector `gβ` for `optDiscountedCost`. -/
theorem discountedCost_ofMarkov_eq_optDiscountedCost
    {U : Z → Set A} (hU : IsContinuousCorrespondence U)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {gβ : Z → A} (hgβ : Measurable gβ)
    (hgβ_min : ∀ z, optDiscountedBCF U η k hk_cont hη_cont hU β z =
      k z (gβ z) + β * ∫ z', optDiscountedBCF U η k hk_cont hη_cont hU β z' ∂η (z, gβ z))
    (z₀ : Z) :
    discountedCost η k (HistoryPolicy.ofMarkov gβ hgβ) β z₀ = optDiscountedCost U η k β z₀ :=
  (discountedCost_ofMarkov_eq_optDiscountedBCF U η hk_cont hη_cont hU hβ₀ hβ₁ hgβ
    hgβ_min z₀).trans
    (optDiscountedCost_eq_optDiscountedBCF hU hU_graph η hk_cont hη_cont hβ₀ hβ₁ z₀).symm

/-- Continuity of the optimal discounted value function `optDiscountedCost U η k β`. -/
theorem continuous_optDiscountedCost
    {U : Z → Set A} (hU : IsContinuousCorrespondence U)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Continuous (optDiscountedCost U η k β) := by
  have h_eq : optDiscountedCost U η k β = optDiscountedBCF U η k hk_cont hη_cont hU β :=
    funext fun z₀ ↦ optDiscountedCost_eq_optDiscountedBCF hU hU_graph η hk_cont hη_cont hβ₀ hβ₁ z₀
  rw [h_eq]
  exact (optDiscountedBCF U η k hk_cont hη_cont hU β).continuous

/-- Lipschitz bound on `optDiscountedCost U η k β` inherited from `mdpDiscountedBellmanOp`. -/
theorem lipschitzWith_optDiscountedCost
    {U : Z → Set A} (hU : IsContinuousCorrespondence U)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {L : ℝ≥0}
    (hInv : ∀ v : Z →ᵇ ℝ, LipschitzWith L v →
      LipschitzWith L (mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β v)) :
    LipschitzWith L (optDiscountedCost U η k β) := by
  have h_eq : optDiscountedCost U η k β = optDiscountedBCF U η k hk_cont hη_cont hU β :=
    funext fun z₀ ↦ optDiscountedCost_eq_optDiscountedBCF hU hU_graph η hk_cont hη_cont hβ₀ hβ₁ z₀
  rw [h_eq]
  exact lipschitzWith_optDiscountedBCF U η k hk_cont hη_cont hU hβ₀ hβ₁ hInv

end DiscountedMetric

end DiscountedBellman

/-! ### 3. Vanishing-Discount Arzelà–Ascoli Theorem and Full Limit -/

section VanishingDiscount

section RelValueCore

variable {Z A : Type*} [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace A]
  [MeasurableSpace Z] [OpensMeasurableSpace Z] [MeasurableSpace A]
  (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z)
  [ProbabilityTheory.IsMarkovKernel η] (k : Z → A → ℝ)
  (hk_cont : Continuous (Function.uncurry k))
  (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
  (hU : IsContinuousCorrespondence U)

/-- Relative discounted value function `h_β(z) = V_β(z) - V_β(z₀)` anchored at `z₀`. -/
def relDiscountedValue (β : ℝ) (z₀ : Z) : Z →ᵇ ℝ :=
  optDiscountedBCF U η k hk_cont hη_cont hU β -
    BoundedContinuousFunction.const Z (optDiscountedBCF U η k hk_cont hη_cont hU β z₀)

/-- Definitional formula for `relDiscountedValue`. -/
lemma relDiscountedValue_def (β : ℝ) (z₀ : Z) :
    relDiscountedValue U η k hk_cont hη_cont hU β z₀ =
      optDiscountedBCF U η k hk_cont hη_cont hU β -
        BoundedContinuousFunction.const Z (optDiscountedBCF U η k hk_cont hη_cont hU β z₀) := by
  rfl

/-- Pointwise evaluation formula for `relDiscountedValue`. -/
@[simp, grind =]
lemma relDiscountedValue_apply (β : ℝ) (z₀ z : Z) :
    relDiscountedValue U η k hk_cont hη_cont hU β z₀ z =
      optDiscountedBCF U η k hk_cont hη_cont hU β z -
        optDiscountedBCF U η k hk_cont hη_cont hU β z₀ := by rfl

/-- Normalization `relDiscountedValue ... β z₀ z₀ = 0` at the anchor state `z₀`. -/
lemma relDiscountedValue_self (β : ℝ) (z₀ : Z) :
    relDiscountedValue U η k hk_cont hη_cont hU β z₀ z₀ = 0 := by
  simp

/-- Relative Bellman identity for `relDiscountedValue`:
`(1 - β) * V_β(z₀) + h_β(z) = inf_{a ∈ U(z)} (k(z, a) + β ∫ h_β(z') η(dz' | z, a))`. -/
theorem relDiscountedValue_bellman_eq {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (z₀ z : Z) :
    (1 - β) * optDiscountedBCF U η k hk_cont hη_cont hU β z₀ +
        relDiscountedValue U η k hk_cont hη_cont hU β z₀ z =
      sInf ((fun a ↦ k z a +
        β * ∫ z', relDiscountedValue U η k hk_cont hη_cont hU β z₀ z' ∂η (z, a)) '' U z) := by
  let V := optDiscountedBCF U η k hk_cont hη_cont hU β
  let h := relDiscountedValue U η k hk_cont hη_cont hU β z₀
  let c := V z₀
  have hshift : ∀ a : A, k z a + β * ∫ z', h z' ∂η (z, a) =
      (k z a + β * ∫ z', V z' ∂η (z, a)) - β * c := fun a ↦ by
    have hh_eq : ∫ z', h z' ∂η (z, a) = (∫ z', V z' ∂η (z, a)) - c := by
      have hsub : (fun z' ↦ h z') = fun z' ↦ V z' - c := rfl
      rw [hsub, integral_sub (integrable_bcf (η (z, a)) V) (integrable_const c),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hh_eq]; ring
  have hV_cont : ContinuousOn (fun a ↦ k z a + β * ∫ z', V z' ∂η (z, a)) (U z) :=
    ((hk_cont.add (continuous_const.mul (hη_cont V V.continuous))).comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hh_cont : ContinuousOn (fun a ↦ k z a + β * ∫ z', h z' ∂η (z, a)) (U z) :=
    ((hk_cont.add (continuous_const.mul (hη_cont h h.continuous))).comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hbddV := bddBelow_image_of_isCompact (hU.isCompact z) hV_cont
  have hbddh := bddBelow_image_of_isCompact (hU.isCompact z) hh_cont
  have hV_eq := optDiscountedBCF_apply_eq U η k hk_cont hη_cont hU hβ₀ hβ₁ z
  change (1 - β) * c + h z = sInf ((fun a ↦ k z a + β * ∫ z', h z' ∂η (z, a)) '' U z)
  have hlhs : (1 - β) * c + h z = V z - β * c := by
    simp only [h, relDiscountedValue_apply, c]; ring
  rw [hlhs]
  refine le_antisymm ?_ ?_
  · refine le_csInf ((hU.nonempty z).image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    dsimp only
    rw [hshift a, hV_eq]
    exact sub_le_sub_right (csInf_le hbddV ⟨a, ha, rfl⟩) (β * c)
  · have hle : sInf ((fun a ↦ k z a + β * ∫ z', h z' ∂η (z, a)) '' U z) + β * c ≤ V z := by
      change _ ≤ optDiscountedBCF U η k hk_cont hη_cont hU β z
      rw [hV_eq]
      refine le_csInf ((hU.nonempty z).image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      dsimp only
      linarith [csInf_le hbddh ⟨a, ha, rfl⟩, hshift a]
    linarith

end RelValueCore

/-- Lipschitz modulus propagation to `relDiscountedValue ... β z₀`. -/
theorem lipschitzWith_relDiscountedValue {Z A : Type*}
    [PseudoMetricSpace Z] [CompactSpace Z] [TopologicalSpace A]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [MeasurableSpace A]
    (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    (k : Z → A → ℝ) (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    (hU : IsContinuousCorrespondence U) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {L : ℝ≥0}
    (hInv : ∀ v : Z →ᵇ ℝ, LipschitzWith L v →
      LipschitzWith L (mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β v))
    (z₀ : Z) :
    LipschitzWith L (relDiscountedValue U η k hk_cont hη_cont hU β z₀) := by
  have hV := lipschitzWith_optDiscountedBCF U η k hk_cont hη_cont hU hβ₀ hβ₁ hInv
  exact LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    simpa [relDiscountedValue_apply, Real.dist_eq] using hV.dist_le_mul z₁ z₂

/-- Diameter oscillation bound `|relDiscountedValue ... β z₀ z| ≤ L * diam(Z)` on a compact metric
space `Z`. -/
theorem abs_relDiscountedValue_le_mul_diam {Z A : Type*}
    [MetricSpace Z] [CompactSpace Z] [TopologicalSpace A]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [MeasurableSpace A]
    (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    (k : Z → A → ℝ) (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    (hU : IsContinuousCorrespondence U) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {L : ℝ≥0}
    (hInv : ∀ v : Z →ᵇ ℝ, LipschitzWith L v →
      LipschitzWith L (mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β v))
    (z₀ z : Z) :
    |relDiscountedValue U η k hk_cont hη_cont hU β z₀ z| ≤
      (L : ℝ) * Metric.diam (Set.univ : Set Z) := by
  have hLip := lipschitzWith_relDiscountedValue U η k hk_cont hη_cont hU hβ₀ hβ₁ hInv z₀
  calc |relDiscountedValue U η k hk_cont hη_cont hU β z₀ z|
      = dist (relDiscountedValue U η k hk_cont hη_cont hU β z₀ z)
          (relDiscountedValue U η k hk_cont hη_cont hU β z₀ z₀) := by
        rw [Real.dist_eq, relDiscountedValue_self, sub_zero]
    _ ≤ (L : ℝ) * dist z z₀ := hLip.dist_le_mul z z₀
    _ ≤ (L : ℝ) * Metric.diam (Set.univ : Set Z) := mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ z) (Set.mem_univ z₀))
        L.coe_nonneg

private lemma exists_subseq_arzela_ascoli {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z]
    {g : ℕ → ℝ} {h : ℕ → (Z →ᵇ ℝ)} {M B : ℝ} {L : ℝ≥0} (hg : ∀ n, g n ∈ Set.Icc (-M) M)
    (hh_bdd : ∀ n z, h n z ∈ Set.Icc (-B) B) (hh_lip : ∀ n, LipschitzWith L (h n)) :
    ∃ (gstar : ℝ) (hstar : Z →ᵇ ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 gstar) ∧ Tendsto (h ∘ φ) atTop (𝓝 hstar) ∧
        LipschitzWith L hstar ∧ ∀ z, hstar z ∈ Set.Icc (-B) B := by
  have hc : Continuous (fun t : ℝ ↦ (L : ℝ) * t) := by fun_prop
  have hcomp_h : IsCompact (closure (Set.range h)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-B) B) isCompact_Icc (Set.range h)
      ?_ ?_
    · rintro _ z ⟨n, rfl⟩; exact hh_bdd n z
    · refine Metric.equicontinuous_of_continuity_modulus (fun t : ℝ ↦ (L : ℝ) * t)
        (by simpa only [mul_zero] using hc.tendsto 0) _ ?_
      rintro x y ⟨_, ⟨n, rfl⟩⟩; exact (hh_lip n).dist_le_mul x y
  obtain ⟨⟨gstar, hstar⟩, _, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod hcomp_h).tendsto_subseq (x := fun n ↦ (g n, h n))
      fun n ↦ ⟨hg n, subset_closure ⟨n, rfl⟩⟩
  rw [Prod.tendsto_iff] at hlim
  have hpt : ∀ z, Tendsto (fun m : ℕ ↦ h (φ m) z) atTop (𝓝 (hstar z)) := fun z ↦
    ((BoundedContinuousFunction.evalCLM ℝ z).continuous.tendsto _).comp hlim.2
  refine ⟨gstar, hstar, φ, hφ, hlim.1, hlim.2,
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ le_of_tendsto ((hpt z₁).dist (hpt z₂))
      (Eventually.of_forall fun m ↦ (hh_lip (φ m)).dist_le_mul z₁ z₂),
    fun z ↦ isClosed_Icc.mem_of_tendsto (hpt z) (Eventually.of_forall fun m ↦ hh_bdd (φ m) z)⟩

private lemma acoe_of_tendsto_relDiscountedValue {Z A : Type*}
    [TopologicalSpace Z] [TopologicalSpace A]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [MeasurableSpace A]
    (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    (hU : IsContinuousCorrespondence U) {β g : ℕ → ℝ} {h : ℕ → (Z →ᵇ ℝ)}
    {jstar : ℝ} {hstar : Z →ᵇ ℝ} (hβ : Tendsto β atTop (𝓝 1))
    (hg : Tendsto g atTop (𝓝 jstar)) (hh : Tendsto h atTop (𝓝 hstar))
    (heq : ∀ (n : ℕ) (z : Z), g n + h n z =
      sInf ((fun a ↦ k z a + β n * ∫ z', h n z' ∂η (z, a)) '' U z)) (z : Z) :
    jstar + hstar z = sInf ((fun a ↦ k z a + ∫ z', hstar z' ∂η (z, a)) '' U z) := by
  have hz_lim : Tendsto (fun n : ℕ ↦ h n z) atTop (𝓝 (hstar z)) :=
    ((BoundedContinuousFunction.evalCLM ℝ z).continuous.tendsto _).comp hh
  let ε : ℕ → ℝ := fun n ↦ |β n| * ‖h n - hstar‖ + |β n - 1| * ‖hstar‖
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ |β n| * ‖h n - hstar‖) atTop (𝓝 (|1| * 0)) :=
      hβ.abs.mul (tendsto_iff_norm_sub_tendsto_zero.mp hh)
    have h2 : Tendsto (fun n ↦ |β n - 1| * ‖hstar‖) atTop (𝓝 (|1 - 1| * ‖hstar‖)) :=
      ((hβ.sub tendsto_const_nhds).abs).mul tendsto_const_nhds
    simpa only [mul_zero, sub_self, abs_zero, zero_mul, add_zero] using h1.add h2
  have hrhs_lim : Tendsto
      (fun n : ℕ ↦ sInf ((fun a ↦ k z a + β n * ∫ z', h n z' ∂η (z, a)) '' U z))
      atTop (𝓝 (sInf ((fun a ↦ k z a + ∫ z', hstar z' ∂η (z, a)) '' U z))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hε_lim)
    rw [Real.norm_eq_abs]
    let fn : A → ℝ := fun a ↦ k z a + β n * ∫ z', h n z' ∂η (z, a)
    let f : A → ℝ := fun a ↦ k z a + ∫ z', hstar z' ∂η (z, a)
    have hfn_cont : ContinuousOn fn (U z) :=
      ((hk_cont.add (continuous_const.mul (hη_cont (h n) (h n).continuous))).comp
        (continuous_const.prodMk continuous_id)).continuousOn
    have hf_cont : ContinuousOn f (U z) :=
      ((hk_cont.add (hη_cont hstar hstar.continuous)).comp
        (continuous_const.prodMk continuous_id)).continuousOn
    refine abs_sInf_image_sub_le (hU.nonempty z)
      (bddBelow_image_of_isCompact (hU.isCompact z) hfn_cont)
      (bddBelow_image_of_isCompact (hU.isCompact z) hf_cont) fun a _ ↦ ?_
    have hdiff_int : |∫ z', h n z' ∂η (z, a) - ∫ z', hstar z' ∂η (z, a)| ≤ ‖h n - hstar‖ := by
      rw [← integral_sub (integrable_bcf (η (z, a)) (h n)) (integrable_bcf (η (z, a)) hstar)]
      refine abs_integral_le_of_bound (η (z, a)) fun z' ↦ ?_
      rw [← Real.dist_eq, ← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist z'
    have hs_bdd : |∫ z', hstar z' ∂η (z, a)| ≤ ‖hstar‖ :=
      abs_integral_le_of_bound (η (z, a)) fun z' ↦ by
        simpa [Real.norm_eq_abs] using hstar.norm_coe_le_norm z'
    have h_split : fn a - f a =
        β n * (∫ z', h n z' ∂η (z, a) - ∫ z', hstar z' ∂η (z, a)) +
          (β n - 1) * ∫ z', hstar z' ∂η (z, a) := by
      dsimp only [fn, f]; ring
    rw [h_split]
    calc |β n * (∫ z', h n z' ∂η (z, a) - ∫ z', hstar z' ∂η (z, a)) +
            (β n - 1) * ∫ z', hstar z' ∂η (z, a)|
        ≤ |β n * (∫ z', h n z' ∂η (z, a) - ∫ z', hstar z' ∂η (z, a))| +
            |(β n - 1) * ∫ z', hstar z' ∂η (z, a)| := abs_add_le _ _
      _ = |β n| * |∫ z', h n z' ∂η (z, a) - ∫ z', hstar z' ∂η (z, a)| +
            |β n - 1| * |∫ z', hstar z' ∂η (z, a)| := by rw [abs_mul, abs_mul]
      _ ≤ |β n| * ‖h n - hstar‖ + |β n - 1| * ‖hstar‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hdiff_int (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hs_bdd (abs_nonneg _))
  exact tendsto_nhds_unique (hg.add hz_lim) (hrhs_lim.congr fun n ↦ (heq n z).symm)

section VanishingLimit

variable {Z A : Type*} [MetricSpace Z] [CompactSpace Z] [Nonempty Z]
  [MeasurableSpace Z] [BorelSpace Z] [MetricSpace A] [CompactSpace A] [Nonempty A]
  [MeasurableSpace A] [BorelSpace A]

/-- Vanishing-discount Arzelà–Ascoli subsequence theorem along any sequence `β n → 1` preserving
a common Lipschitz modulus `L`: extracts a subsequence `β ∘ φ`, an ACOE solution `(jstar, hstar)`
with `LipschitzWith L hstar` and `hstar z₀ = 0`, uniform convergence `(1 - β (φ m)) * K* → jstar`,
and a measurable stationary optimal policy `gstar`. -/
theorem exists_vanishingDiscount_acoe_subseq {U : Z → Set A} (hU : IsContinuousCorrespondence U)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    (z₀ : Z) {L : ℝ≥0} {β : ℕ → ℝ} (hβ₀ : ∀ n, 0 ≤ β n) (hβ₁ : ∀ n, β n < 1)
    (hβ_lim : Tendsto β atTop (𝓝 1))
    (hInv : ∀ (n : ℕ) (v : Z →ᵇ ℝ), LipschitzWith L v →
      LipschitzWith L (mdpDiscountedBellmanOp U η k hk_cont hη_cont hU (β n) v)) :
    ∃ (φ : ℕ → ℕ) (jstar : ℝ) (hstar : Z →ᵇ ℝ) (gstar : Z → A) (hgstar : Measurable gstar),
      StrictMono φ ∧
      TendstoUniformly (fun m z ↦ (1 - β (φ m)) * optDiscountedCost U η k (β (φ m)) z)
        (fun _ ↦ jstar) atTop ∧
      Tendsto (fun m ↦ relDiscountedValue U η k hk_cont hη_cont hU (β (φ m)) z₀)
        atTop (𝓝 hstar) ∧
      LipschitzWith L hstar ∧
      hstar z₀ = 0 ∧
      (∀ z, |hstar z| ≤ (L : ℝ) * Metric.diam (Set.univ : Set Z)) ∧
      (∀ z, jstar + hstar z = sInf ((fun a ↦ k z a + ∫ z', hstar z' ∂η (z, a)) '' U z)) ∧
      (∀ z, gstar z ∈ U z) ∧
      (∀ z, jstar + hstar z = k z (gstar z) + ∫ z', hstar z' ∂η (z, gstar z)) ∧
      (∀ z, optAverageCost U η k z = jstar) ∧
      (∀ z, averageCost η k (HistoryPolicy.ofMarkov gstar hgstar) z = jstar) := by
  obtain ⟨Ck, -, hk_bdd⟩ := exists_abs_bound_of_continuous_compact hk_cont
  let B := (L : ℝ) * Metric.diam (Set.univ : Set Z)
  let g : ℕ → ℝ := fun n ↦ (1 - β n) * optDiscountedBCF U η k hk_cont hη_cont hU (β n) z₀
  let h : ℕ → (Z →ᵇ ℝ) := fun n ↦ relDiscountedValue U η k hk_cont hη_cont hU (β n) z₀
  have hg_bdd : ∀ n, g n ∈ Set.Icc (-Ck) Ck := fun n ↦ by
    have hnorm := norm_optDiscountedBCF_le U η k hk_cont hη_cont hU hk_bdd (hβ₀ n) (hβ₁ n)
    have h1β : 0 < 1 - β n := sub_pos.mpr (hβ₁ n)
    refine abs_le.mp ?_
    dsimp only [g]
    rw [abs_mul, abs_of_pos h1β, ← le_div_iff₀' h1β]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ z₀).trans hnorm
  have hh_bdd : ∀ n z, h n z ∈ Set.Icc (-B) B := fun n z ↦
    abs_le.mp (abs_relDiscountedValue_le_mul_diam U η k hk_cont hη_cont hU
      (hβ₀ n) (hβ₁ n) (hInv n) z₀ z)
  have hh_lip : ∀ n, LipschitzWith L (h n) := fun n ↦
    lipschitzWith_relDiscountedValue U η k hk_cont hη_cont hU (hβ₀ n) (hβ₁ n) (hInv n) z₀
  obtain ⟨jstar, hstar, φ, hφ, hg_lim, hh_lim, hstar_lip, hstar_bdd⟩ :=
    exists_subseq_arzela_ascoli hg_bdd hh_bdd hh_lip
  have hx0 : hstar z₀ = 0 := by
    have hpt : Tendsto (fun m ↦ h (φ m) z₀) atTop (𝓝 (hstar z₀)) :=
      ((BoundedContinuousFunction.evalCLM ℝ z₀).continuous.tendsto _).comp hh_lim
    have h0 : Tendsto (fun m ↦ h (φ m) z₀) atTop (𝓝 0) := by
      simp only [h, relDiscountedValue_self]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hpt h0
  have hacoe : ∀ z, jstar + hstar z =
      sInf ((fun a ↦ k z a + ∫ z', hstar z' ∂η (z, a)) '' U z) := fun z ↦
    acoe_of_tendsto_relDiscountedValue U η hk_cont hη_cont hU (hβ_lim.comp hφ.tendsto_atTop)
      hg_lim hh_lim
      (fun m y ↦ relDiscountedValue_bellman_eq U η k hk_cont hη_cont hU
        (hβ₀ (φ m)) (hβ₁ (φ m)) z₀ y) z
  let Fstar : Z → A → ℝ := fun z a ↦ k z a + ∫ z', hstar z' ∂η (z, a)
  have hFstar_cont : Continuous (Function.uncurry Fstar) :=
    hk_cont.add (hη_cont hstar hstar.continuous)
  obtain ⟨gstar, hgstar, hgstar_mem, hgstar_sInf⟩ :=
    measurableArgmaxSelector_inf_attained hU hFstar_cont
  have hgstar_min : ∀ z, jstar + hstar z = k z (gstar z) + ∫ z', hstar z' ∂η (z, gstar z) :=
    fun z ↦ (hacoe z).trans (hgstar_sInf z)
  have hB_abs : ∀ z, |hstar z| ≤ B := fun z ↦ abs_le.mpr (hstar_bdd z)
  have h_ver : ∀ z, averageCost η k (HistoryPolicy.ofMarkov gstar hgstar) z =
      optAverageCost U η k z ∧
      averageCost η k (HistoryPolicy.ofMarkov gstar hgstar) z = jstar := fun z ↦
    averageCost_ofMarkov_eq_optAverageCost_of_acoe hU.nonempty hU_graph η hk_cont.measurable
      hk_bdd hstar.continuous.measurable hB_abs hacoe hgstar hgstar_mem hgstar_min z
  have hunif : TendstoUniformly
      (fun m z ↦ (1 - β (φ m)) * optDiscountedCost U η k (β (φ m)) z)
      (fun _ ↦ jstar) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have herr_lim : Tendsto (fun m ↦ (1 - β (φ m)) * B + |g (φ m) - jstar|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m ↦ (1 - β (φ m)) * B) atTop (𝓝 ((1 - 1) * B)) :=
        (tendsto_const_nhds.sub (hβ_lim.comp hφ.tendsto_atTop)).mul tendsto_const_nhds
      have h2 : Tendsto (fun m ↦ |g (φ m) - jstar|) atTop (𝓝 |jstar - jstar|) :=
        (hg_lim.sub tendsto_const_nhds).abs
      simpa only [sub_self, zero_mul, abs_zero, add_zero] using h1.add h2
    filter_upwards [herr_lim.eventually (gt_mem_nhds hε)] with m hm z
    rw [optDiscountedCost_eq_optDiscountedBCF hU hU_graph η hk_cont hη_cont
      (hβ₀ (φ m)) (hβ₁ (φ m)) z, Real.dist_eq, abs_sub_comm]
    have hdiff_eq :
        (1 - β (φ m)) * optDiscountedBCF U η k hk_cont hη_cont hU (β (φ m)) z - jstar =
          (1 - β (φ m)) * h (φ m) z + (g (φ m) - jstar) := by
      dsimp only [g, h]; rw [relDiscountedValue_apply]; ring
    rw [hdiff_eq]
    have h1β : 0 ≤ 1 - β (φ m) := sub_nonneg.mpr (hβ₁ (φ m)).le
    have hterm : |(1 - β (φ m)) * h (φ m) z + (g (φ m) - jstar)| ≤
        (1 - β (φ m)) * B + |g (φ m) - jstar| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, abs_of_nonneg h1β]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr (hh_bdd (φ m) z)) h1β
    exact hterm.trans_lt hm
  exact ⟨φ, jstar, hstar, gstar, hgstar, hφ, hunif, hh_lim, hstar_lip, hx0, hB_abs, hacoe,
    hgstar_mem, hgstar_min, fun z ↦ (h_ver z).1.symm.trans (h_ver z).2, fun z ↦ (h_ver z).2⟩

/-- Existence of a Lipschitz ACOE solution `(jstar, hstar)` and optimal stationary deterministic
Markov policy `gstar` under `L`-Lipschitz invariance of `mdpDiscountedBellmanOp` on `(0, 1)`. -/
theorem exists_vanishingDiscount_acoe_of_lipschitz
    {U : Z → Set A} (hU : IsContinuousCorrespondence U)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    (z₀ : Z) {L : ℝ≥0}
    (hInv : ∀ ⦃β : ℝ⦄, 0 < β → β < 1 → ∀ v : Z →ᵇ ℝ, LipschitzWith L v →
      LipschitzWith L (mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β v)) :
    ∃ (jstar : ℝ) (hstar : Z →ᵇ ℝ) (gstar : Z → A) (hgstar : Measurable gstar),
      LipschitzWith L hstar ∧
      hstar z₀ = 0 ∧
      (∀ z, |hstar z| ≤ (L : ℝ) * Metric.diam (Set.univ : Set Z)) ∧
      (∀ z, jstar + hstar z = sInf ((fun a ↦ k z a + ∫ z', hstar z' ∂η (z, a)) '' U z)) ∧
      (∀ z, gstar z ∈ U z) ∧
      (∀ z, jstar + hstar z = k z (gstar z) + ∫ z', hstar z' ∂η (z, gstar z)) ∧
      (∀ z, optAverageCost U η k z = jstar) ∧
      (∀ z, averageCost η k (HistoryPolicy.ofMarkov gstar hgstar) z = jstar) := by
  let β : ℕ → ℝ := fun n ↦ 1 - (1 / 2 : ℝ) ^ (n + 1)
  have hβ_pos : ∀ n, 0 < β n := fun n ↦ by
    have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos n)
    dsimp only [β]; linarith
  have hβ₁ : ∀ n, β n < 1 := fun n ↦ by
    have hpos : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
    dsimp only [β]; linarith
  obtain ⟨_, jstar, hstar, gstar, hgstar, -, -, -, hLip, hx0, hB, hacoe, hmem, hmin,
      hopt, havg⟩ :=
    exists_vanishingDiscount_acoe_subseq hU hU_graph η hk_cont hη_cont z₀
      (fun n ↦ (hβ_pos n).le) hβ₁ tendsto_one_sub_half_pow (fun n ↦ hInv (hβ_pos n) (hβ₁ n))
  exact ⟨jstar, hstar, gstar, hgstar, hLip, hx0, hB, hacoe, hmem, hmin, hopt, havg⟩

/-- Full vanishing-discount limit `(1 - β) * optDiscountedCost U η k β z → optAverageCost U η k z`
as `β → 1⁻` in `𝓝[<] 1`. -/
theorem tendsto_one_sub_mul_optDiscountedCost_nhdsWithin
    {U : Z → Set A} (hU : IsContinuousCorrespondence U)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    {L : ℝ≥0}
    (hInv : ∀ ⦃β : ℝ⦄, 0 < β → β < 1 → ∀ v : Z →ᵇ ℝ, LipschitzWith L v →
      LipschitzWith L (mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β v))
    (z : Z) :
    Tendsto (fun β ↦ (1 - β) * optDiscountedCost U η k β z) (𝓝[<] 1)
      (𝓝 (optAverageCost U η k z)) := by
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hmem : ∀ n : ℕ, Set.Ioo (1 - (1 / 2 : ℝ) ^ (n + 1)) 1 ∈ 𝓝[<] (1 : ℝ) := fun n ↦ by
    have hlt : 1 - (1 / 2 : ℝ) ^ (n + 1) < (1 : ℝ) := by
      have : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
      linarith
    rw [← Set.Ioi_inter_Iio, Set.inter_comm]
    exact inter_mem_nhdsWithin (Set.Iio 1) (Ioi_mem_nhds hlt)
  have hex : ∀ n : ℕ, ∃ β ∈ Set.Ioo (1 - (1 / 2 : ℝ) ^ (n + 1)) 1,
      ε ≤ dist ((1 - β) * optDiscountedCost U η k β z) (optAverageCost U η k z) := fun n ↦ by
    by_contra hall
    push Not at hall
    exact hbad (Eventually.mono (hmem n) fun x hx ↦ not_le_of_gt (hall x hx))
  choose β hβ_mem hβ_eps using hex
  have hβ_pos : ∀ n, 0 < β n := fun n ↦ by
    have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos n)
    linarith [(hβ_mem n).1]
  have hβ₁ : ∀ n, β n < 1 := fun n ↦ (hβ_mem n).2
  have hβ_lim : Tendsto β atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_one_sub_half_pow tendsto_const_nhds
      (fun n ↦ (hβ_mem n).1.le) (fun n ↦ (hβ_mem n).2.le)
  obtain ⟨φ, jstar, -, -, -, -, hunif, -, -, -, -, -, -, -, hopt, -⟩ :=
    exists_vanishingDiscount_acoe_subseq hU hU_graph η hk_cont hη_cont z
      (fun n ↦ (hβ_pos n).le) hβ₁ hβ_lim (fun n ↦ hInv (hβ_pos n) (hβ₁ n))
  have hlim : Tendsto (fun m ↦ (1 - β (φ m)) * optDiscountedCost U η k (β (φ m)) z)
      atTop (𝓝 (optAverageCost U η k z)) := by
    rw [hopt z]
    exact hunif.tendsto_at z
  obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
  exact (hβ_eps (φ m)).not_gt hm

end VanishingLimit

end VanishingDiscount

end Papers.arxiv_2309_11744
