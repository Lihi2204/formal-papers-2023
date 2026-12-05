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

public import Papers.arxiv_2305_04852.Auxiliary
public import Papers.arxiv_2305_04852.Defs
public import Papers.arxiv_2305_04852.LowerBoundBase
public import Papers.arxiv_2305_04852.Validity

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Distributional Margin Relationships, Negative Power Results, and Tube Geometry

This module formalizes the foundational distributional comparisons, impossibility results without
margin or density regularity, and diagonal tube-covering geometry from Section 3.2 and Appendix A.2
of Müller, Reeve, Cannings, and Samworth (`arXiv:2305.04852`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04852».emptySelectionRule_mem_typeIControlSets`:
  membership of the empty selection rule in `typeIControlSets` for any family of joint probability
  laws and nominal level `0 ≤ α`.
* `Papers.«arxiv-2305.04852».mem_classMar_of_unitCubeUnif_dim_one`:
  univariate uniform-marginal growth sufficient condition for membership in
  `classMon 1 σ ∩ classMar 1 τ β ν`.
* `Papers.«arxiv-2305.04852».prop_gaussianTestingMonoNotEnough`:
  max-min worst-case regret lower bound `1 - α` over `classMon d σ` without a margin condition.
* `Papers.«arxiv-2305.04852».prop_maxMinNegativeResultMultivariateNoDensityBound`:
  multivariate (`d ≥ 2`) max-min worst-case regret lower bound `1 - α` over
  `classMon d σ ∩ classMar d τ β ν` without covariate density regularity.
* `Papers.«arxiv-2305.04852».exists_finset_cover_superLevelSet_inter_support`,
  `Papers.«arxiv-2305.04852».lemma_geomLemmaForPowerBound`:
  packing/covering cardinality bound on `superLevelSet τ P.regFun ∩ P.marginal.support` and
  paired-hypercube diagonal tube decomposition with boundary measure `O(r)`.
* `Papers.«arxiv-2305.04852».prop_containment`:
  inclusion `classMon d σ ∩ classReg d τ γ lam θ ⊆ classMon d σ ∩ classMar d τ γ (lam / C ^ γ)`
  for an explicit constant `C ≥ 1` depending only on `(d, θ)`.

## Source correspondence

* Section 3.2 (`ISS.tex` lines 638–682) and Appendix A.2 (`ISS.tex` lines 1115–1262, 1365–1406):
  - Univariate uniform margin example (`ISS.tex` lines 638–640):
    `mem_classMar_of_unitCubeUnif_dim_one`.
  - Proposition (`\label{prop:GaussianTestingMonoNotEnough}`, `ISS.tex` lines 1115–1138):
    `prop_gaussianTestingMonoNotEnough`.
  - Proposition (`\label{prop:MaxMinNegativeResultMultivariateNoDensityBound}`, `ISS.tex` lines
    660–665, 1215–1249): `prop_maxMinNegativeResultMultivariateNoDensityBound`.
  - Lemma (`\label{lemma:geomLemmaForPowerBound}`, `ISS.tex` lines 1365–1406):
    `lemma_geomLemmaForPowerBound`.
  - Proposition (`\label{Prop:Containment}`, `ISS.tex` lines 676–682, 1253–1262):
    `prop_containment`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_04852

noncomputable section

/-! ### Section 1: Nonemptiness of `typeIControlSets`, Fubini Regret Helper & 1D Margin Example -/

/-- The trivial empty selection rule `𝒟 ↦ ∅` belongs to `typeIControlSets n τ α Fam` whenever
`0 ≤ α` and every law in `Fam` is a joint probability distribution. -/
lemma emptySelectionRule_mem_typeIControlSets {d n : ℕ} (τ : ℝ) {α : ℝ} (hα : 0 ≤ α)
    {Fam : Set (CovariateResponseLaw d)} (hFam : ∀ P ∈ Fam, IsJointProbLaw P) :
    (fun _ : Sample d n ↦ (∅ : Set (Fin d → ℝ))) ∈ typeIControlSets n τ α Fam := by
  refine mem_typeIControlSets_iff.mpr ⟨(isBorelSelectionRule_def _).mpr
    ⟨fun _ ↦ MeasurableSet.empty, by simp, fun _ _ ↦ by simp⟩, fun P hP ↦ ?_⟩
  let _ := (hFam P hP).isProbabilityMeasure_sampleMeasure n
  have huniv : {𝒟 : Sample d n | (∅ : Set (Fin d → ℝ)) ⊆ superLevelSet τ P.regFun} =
      Set.univ := by ext 𝒟; simp
  rw [huniv, probReal_univ]
  linarith

private lemma measurableSet_subset_empty_of_isBorelSelectionRule {d n : ℕ}
    {Â : Sample d n → Set (Fin d → ℝ)} (hÂ : IsBorelSelectionRule Â) :
    MeasurableSet {𝒟 : Sample d n | Â 𝒟 ⊆ ∅} := by
  obtain ⟨_, _, hÂ_comp⟩ := (isBorelSelectionRule_def Â).mp hÂ
  have heq : {𝒟 : Sample d n | Â 𝒟 ⊆ ∅} =
      (⋃ k : ℕ, {𝒟 : Sample d n |
        (Â 𝒟 ∩ Metric.closedBall (0 : Fin d → ℝ) (k : ℝ)).Nonempty})ᶜ := by
    ext 𝒟
    simp only [Set.subset_empty_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion,
      not_exists]
    constructor
    · intro h k ⟨x, hx, _⟩
      simp [h] at hx
    · intro h
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
      exact h k ⟨x, hx, by simpa [dist_zero_right] using hk⟩
  rw [heq]
  exact (MeasurableSet.iUnion fun k ↦ hÂ_comp _ (isCompact_closedBall _ _)).compl

private lemma measurableSet_subset_compl_pi_Iio_of_isBorelSelectionRule {d n : ℕ}
    {Â : Sample d n → Set (Fin d → ℝ)} (hÂ : IsBorelSelectionRule Â) (b : Fin d → ℝ) :
    MeasurableSet {𝒟 : Sample d n |
      Â 𝒟 ⊆ (Set.pi Set.univ fun l : Fin d ↦ Set.Iio (b l))ᶜ} := by
  obtain ⟨_, _, hÂ_comp⟩ := (isBorelSelectionRule_def Â).mp hÂ
  have hopen_eq : Set.pi Set.univ (fun l : Fin d ↦ Set.Iio (b l)) =
      ⋃ k : ℕ, Set.Icc (fun l : Fin d ↦ b l - (k : ℝ) - 1)
        (fun l : Fin d ↦ b l - 1 / ((k : ℝ) + 1)) := by
    ext x
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iio, forall_true_left, Set.mem_iUnion,
      Set.mem_Icc, Pi.le_def]
    constructor
    · intro hx
      choose k₁ hk₁ using fun l : Fin d ↦ exists_nat_gt (b l - x l)
      choose k₂ hk₂ using fun l : Fin d ↦ exists_nat_one_div_lt (sub_pos.mpr (hx l))
      let K : ℕ := Finset.univ.sup fun l : Fin d ↦ max (k₁ l) (k₂ l)
      refine ⟨K, fun l ↦ ?_, fun l ↦ ?_⟩
      · have hle_sup : max (k₁ l) (k₂ l) ≤ K :=
          Finset.le_sup (f := fun j : Fin d ↦ max (k₁ j) (k₂ j)) (Finset.mem_univ l)
        have hle1 : (k₁ l : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_max_left _ _).trans hle_sup
        linarith [hk₁ l]
      · have hle_sup : max (k₁ l) (k₂ l) ≤ K :=
          Finset.le_sup (f := fun j : Fin d ↦ max (k₁ j) (k₂ j)) (Finset.mem_univ l)
        have hle2 : (k₂ l : ℝ) + 1 ≤ (K : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right ((le_max_right _ _).trans hle_sup) 1
        have hdiv : 1 / ((K : ℝ) + 1) ≤ 1 / ((k₂ l : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hle2
        linarith [hk₂ l]
    · rintro ⟨k, _, hhi⟩ l
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith [hhi l]
  have heq : {𝒟 : Sample d n | Â 𝒟 ⊆ (Set.pi Set.univ fun l : Fin d ↦ Set.Iio (b l))ᶜ} =
      (⋃ k : ℕ, {𝒟 : Sample d n |
        (Â 𝒟 ∩ Set.Icc (fun l : Fin d ↦ b l - (k : ℝ) - 1)
          (fun l : Fin d ↦ b l - 1 / ((k : ℝ) + 1))).Nonempty})ᶜ := by
    ext 𝒟
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion,
      Set.inter_nonempty_iff_exists_left, not_exists, not_and]
    constructor
    · intro hsub k x hxA hxIcc
      exact hsub hxA (hopen_eq ▸ Set.mem_iUnion.mpr ⟨k, hxIcc⟩)
    · intro hdisj x hxA hxopen
      rw [hopen_eq, Set.mem_iUnion] at hxopen
      obtain ⟨k, hxIcc⟩ := hxopen
      exact hdisj k x hxA hxIcc
  rw [heq]
  exact (MeasurableSet.iUnion fun k ↦ hÂ_comp _ isCompact_Icc).compl

private lemma regret_ge_one_sub_of_pointwise_prob_le {d n : ℕ} {τ c : ℝ}
    {P₀ : CovariateResponseLaw d} (hP₀ : IsJointProbLaw P₀)
    (hsup : superLevelSet τ P₀.regFun = Set.univ)
    {U : Set (Fin d → ℝ)} (hUc : P₀.marginal Uᶜ = 0)
    {Â : Sample d n → Set (Fin d → ℝ)} (hÂ : IsBorelSelectionRule Â)
    (hpt : ∀ x ∈ U, (P₀.sampleMeasure n).real {𝒟 : Sample d n | x ∈ Â 𝒟} ≤ c) :
    1 - c ≤ ∫ 𝒟, P₀.marginal.real (superLevelSet τ P₀.regFun \ Â 𝒟) ∂(P₀.sampleMeasure n) := by
  obtain ⟨hÂ_meas, hÂ_prod, _⟩ := (isBorelSelectionRule_def Â).mp hÂ
  let ν := P₀.sampleMeasure n
  let μ := P₀.marginal
  let _ : IsProbabilityMeasure μ := (isJointProbLaw_def P₀).mp hP₀ |>.1
  let _ : IsProbabilityMeasure ν := hP₀.isProbabilityMeasure_sampleMeasure n
  let E : Set (Sample d n × (Fin d → ℝ)) := {q | q.2 ∈ Â q.1}
  have hE_meas : MeasurableSet E := hÂ_prod
  let f : Sample d n × (Fin d → ℝ) → ℝ := E.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator hE_meas
  have hf_int : Integrable f (ν.prod μ) :=
    Integrable.of_mem_Icc 0 1 hf_meas.aemeasurable (Eventually.of_forall fun q ↦ by
      by_cases hq : q ∈ E <;> simp [f, hq])
  have hslice_left : ∀ 𝒟 : Sample d n, ∫ x, f (𝒟, x) ∂μ = μ.real (Â 𝒟) := fun 𝒟 ↦ by
    have heq : (fun x : Fin d → ℝ ↦ f (𝒟, x)) = (Â 𝒟).indicator 1 := by
      ext x
      by_cases hx : x ∈ Â 𝒟 <;> simp [f, E, hx]
    rw [heq, integral_indicator_one (hÂ_meas 𝒟)]
  have hslice_right : ∀ x : Fin d → ℝ,
      ∫ 𝒟, f (𝒟, x) ∂ν = ν.real {𝒟 : Sample d n | x ∈ Â 𝒟} := fun x ↦ by
    have hx_meas : MeasurableSet {𝒟 : Sample d n | x ∈ Â 𝒟} :=
      hE_meas.preimage (measurable_id.prodMk measurable_const)
    have heq : (fun 𝒟 : Sample d n ↦ f (𝒟, x)) = ({𝒟 : Sample d n | x ∈ Â 𝒟}).indicator 1 := by
      ext 𝒟
      by_cases hx : x ∈ Â 𝒟 <;> simp [f, E, hx]
    rw [heq, integral_indicator_one hx_meas]
  have hfub : ∫ 𝒟, μ.real (Â 𝒟) ∂ν = ∫ x, ν.real {𝒟 : Sample d n | x ∈ Â 𝒟} ∂μ := by
    simp_rw [← hslice_left, ← hslice_right]
    rw [← integral_prod f hf_int, integral_prod_symm f hf_int]
  have hae_U : ∀ᵐ x ∂μ, x ∈ U := ae_iff.mpr hUc
  have hint_right : Integrable (fun x : Fin d → ℝ ↦ ν.real {𝒟 : Sample d n | x ∈ Â 𝒟}) μ := by
    simp_rw [← hslice_right]
    exact hf_int.integral_prod_right
  have hexp_le : ∫ 𝒟, μ.real (Â 𝒟) ∂ν ≤ c := by
    rw [hfub]
    exact (integral_mono_ae hint_right (integrable_const c)
      (hae_U.mono fun x hx ↦ hpt x hx)).trans_eq (by simp)
  have hint_left : Integrable (fun 𝒟 : Sample d n ↦ μ.real (Â 𝒟)) ν := by
    simp_rw [← hslice_left]
    exact hf_int.integral_prod_left
  have hcompl_eq : (fun 𝒟 : Sample d n ↦ μ.real (superLevelSet τ P₀.regFun \ Â 𝒟)) =
      fun 𝒟 ↦ 1 - μ.real (Â 𝒟) := by
    ext 𝒟
    have hdiff : superLevelSet τ P₀.regFun \ Â 𝒟 = (Â 𝒟)ᶜ := by
      rw [hsup, ← Set.compl_eq_univ_sdiff]
    rw [hdiff, probReal_compl_eq_one_sub (hÂ_meas 𝒟)]
  rw [hcompl_eq, integral_sub (integrable_const 1) hint_left]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  linarith

private lemma le_ciSup_ciInf_regret_of_forall_pos {d n : ℕ} {τ α c : ℝ} (hα : 0 ≤ α)
    {Fam : Set (CovariateResponseLaw d)} (hFam_prob : ∀ P ∈ Fam, IsJointProbLaw P)
    (hFam_ne : Fam.Nonempty)
    (hbound : ∀ ε > 0, ∃ P ∈ Fam, ∀ Â ∈ typeIControlSets n τ α Fam,
      c - ε ≤ ∫ 𝒟, P.marginal.real (superLevelSet τ P.regFun \ Â 𝒟) ∂(P.sampleMeasure n)) :
    c ≤ ⨆ (P : ↑Fam), ⨅ (Â : ↑(typeIControlSets n τ α Fam)),
      ∫ 𝒟, P.1.marginal.real (superLevelSet τ P.1.regFun \ Â.1 𝒟) ∂(P.1.sampleMeasure n) := by
  let _ : Nonempty ↑Fam := hFam_ne.to_subtype
  let _ : Nonempty ↑(typeIControlSets n τ α Fam) :=
    ⟨⟨fun _ ↦ ∅, emptySelectionRule_mem_typeIControlSets τ hα hFam_prob⟩⟩
  let val (P : ↑Fam) (Â : ↑(typeIControlSets n τ α Fam)) : ℝ :=
    ∫ 𝒟, P.1.marginal.real (superLevelSet τ P.1.regFun \ Â.1 𝒟) ∂(P.1.sampleMeasure n)
  have hval_Icc : ∀ (P : ↑Fam) (Â : ↑(typeIControlSets n τ α Fam)),
      val P Â ∈ Set.Icc (0 : ℝ) 1 := fun P Â ↦ by
    have hP_prob : IsJointProbLaw P.1 := hFam_prob P.1 P.2
    let _ := (isJointProbLaw_def P.1).mp hP_prob |>.1
    let _ := hP_prob.isProbabilityMeasure_sampleMeasure n
    have hÂ_bor : IsBorelSelectionRule Â.1 := (mem_typeIControlSets_iff.mp Â.2).1
    have hint := (measurable_regret_of_isBorelSelectionRule hÂ_bor hP_prob
      (measurableSet_superLevelSet_regFun P.1 τ)).2
    refine ⟨integral_nonneg fun _ ↦ measureReal_nonneg, ?_⟩
    exact (integral_mono hint (integrable_const 1) fun _ ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans_eq (by simp)
  have hbdd_below : ∀ P : ↑Fam, BddBelow (Set.range (val P)) :=
    fun P ↦ ⟨0, Set.forall_mem_range.mpr fun Â ↦ (hval_Icc P Â).1⟩
  have hbdd_above : BddAbove (Set.range fun P : ↑Fam ↦ ⨅ Â, val P Â) := by
    refine ⟨1, Set.forall_mem_range.mpr fun P ↦ ?_⟩
    obtain ⟨Â₀⟩ := ‹Nonempty ↑(typeIControlSets n τ α Fam)›
    exact (ciInf_le (hbdd_below P) Â₀).trans (hval_Icc P Â₀).2
  by_contra hlt; push Not at hlt
  set S := ⨆ (P : ↑Fam), ⨅ (Â : ↑(typeIControlSets n τ α Fam)), val P Â
  obtain ⟨P, hP_mem, hP_ge⟩ := hbound ((c - S) / 2) (by linarith)
  have hinf_ge : c - (c - S) / 2 ≤ ⨅ Â : ↑(typeIControlSets n τ α Fam), val ⟨P, hP_mem⟩ Â :=
    le_ciInf fun Â ↦ hP_ge Â.1 Â.2
  linarith [le_ciSup hbdd_above ⟨P, hP_mem⟩]

private lemma gaussianLaw_mem_classMon {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    {η : (Fin d → ℝ) → ℝ} (hη_meas : Measurable η) (hη_mono : Monotone η) (σ : ℝ) :
    let P : CovariateResponseLaw d := ⟨μ, gaussianKernel η σ⟩
    IsJointProbLaw P ∧ P.regFun = η ∧ P ∈ classMon d σ := by
  intro P
  have hprob : IsJointProbLaw P := (isJointProbLaw_def P).mpr ⟨inferInstance, inferInstance⟩
  have hreg : P.regFun = η := by
    ext x; rw [CovariateResponseLaw.regFun_def]; dsimp [P]
    rw [gaussianKernel_apply hη_meas σ x, integral_id_gaussianReal]
  refine ⟨hprob, hreg, mem_classMon_iff.mpr ⟨hprob, hreg ▸ hη_mono, fun x ↦ ?_⟩⟩
  rw [hreg]; dsimp [P]; rw [gaussianKernel_apply hη_meas σ x]
  set v : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  have hlaw : HasLaw (fun y : ℝ ↦ y - η x) (gaussianReal 0 v) (gaussianReal (η x) v) := by
    simpa [sub_self] using
      (gaussianReal_sub_const (X := id) (μ := η x) (v := v)
        ⟨measurable_id.aemeasurable, by simp⟩ (η x))
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [← mgf_pos_iff, mgf_gaussianReal hlaw t]; exact Real.exp_pos _
  · rw [mgf_gaussianReal hlaw t]
    dsimp [v]; ring_nf; exact le_rfl

/-- Univariate uniform-marginal sufficient condition for the margin class: if `P ∈ classMon 1 σ`
has uniform marginal `unitCubeUnif 1` on `[0, 1]` and satisfies
`τ + ν * ξ ^ β ≤ P.regFun (fun _ ↦ x 0 + ξ)` for all `ξ ∈ (0, 1]` and
`x ∈ superLevelSet τ P.regFun`, then `P ∈ classMon 1 σ ∩ classMar 1 τ β ν`. -/
theorem mem_classMar_of_unitCubeUnif_dim_one {σ τ β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    {P : CovariateResponseLaw 1} (hP : P ∈ classMon 1 σ) (hmarg : P.marginal = unitCubeUnif 1)
    (hstep : ∀ ξ ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ superLevelSet τ P.regFun,
      τ + ν * ξ ^ β ≤ P.regFun (fun _ ↦ x 0 + ξ)) :
    P ∈ classMon 1 σ ∩ classMar 1 τ β ν := by
  obtain ⟨hprob, hmono, _⟩ := mem_classMon_iff.mp hP
  refine ⟨hP, mem_classMar_iff.mpr ⟨hprob, fun ξ hξ ↦ ?_⟩⟩
  let E : Set (Fin 1 → ℝ) := P.regFun ⁻¹' Set.Icc τ (τ + ν * ξ ^ β)
  have hE_meas : MeasurableSet E := measurableSet_Icc.preimage (measurable_regFun P)
  rcases eq_or_lt_of_le hξ.2 with rfl | hξ_lt
  · let _ := (isJointProbLaw_def P).mp hprob |>.1
    exact (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
  · rw [hmarg, unitCubeUnif_def, Measure.real, Measure.restrict_apply hE_meas, ← Measure.real]
    by_cases hne : (E ∩ unitCube 1).Nonempty
    · let S0 : Set ℝ := (fun x : Fin 1 → ℝ ↦ x 0) '' (E ∩ unitCube 1)
      have hS0_ne : S0.Nonempty := hne.image _
      have hS0_bdd : BddBelow S0 := by
        refine ⟨0, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact (mem_unitCube_iff.mp hx.2 0).1
      let a : ℝ := sInf S0
      have hsub : E ∩ unitCube 1 ⊆ Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc a (a + ξ)) := by
        intro x hx
        simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
        intro i
        fin_cases i
        refine ⟨csInf_le hS0_bdd ⟨x, hx, rfl⟩, ?_⟩
        by_contra hgt
        push Not at hgt
        change a + ξ < x 0 at hgt
        obtain ⟨_, ⟨y, hy, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hS0_ne (by linarith : a < x 0 - ξ)
        let ξ' : ℝ := min 1 ((x 0 - y 0 + ξ) / 2)
        have hξ_lt_ξ' : ξ < ξ' := lt_min hξ_lt (by linarith)
        have hξ'_mem : ξ' ∈ Set.Ioc (0 : ℝ) 1 := ⟨hξ.1.trans hξ_lt_ξ', min_le_left _ _⟩
        have hy_sup : y ∈ superLevelSet τ P.regFun := mem_superLevelSet_iff.mpr hy.1.1
        have hshift_le : (fun _ : Fin 1 ↦ y 0 + ξ') ≤ x := fun j ↦ by
          fin_cases j
          have h1 : ξ' ≤ (x 0 - y 0 + ξ) / 2 := min_le_right _ _
          change y 0 + ξ' ≤ x 0
          linarith
        have hreg_ge : τ + ν * ξ' ^ β ≤ P.regFun x :=
          (hstep ξ' hξ'_mem y hy_sup).trans (hmono hshift_le)
        have hrpow_lt : ξ ^ β < ξ' ^ β := Real.rpow_lt_rpow hξ.1.le hξ_lt_ξ' hβ
        have hmul_lt : ν * ξ ^ β < ν * ξ' ^ β := mul_lt_mul_of_pos_left hrpow_lt hν
        linarith [hx.1.2]
      have hbox_vol : (volume : Measure (Fin 1 → ℝ))
          (Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc a (a + ξ))) = ENNReal.ofReal ξ := by
        rw [volume_pi, Measure.pi_pi]
        simp [Real.volume_Icc]
      have hbox_fin : (volume : Measure (Fin 1 → ℝ))
          (Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc a (a + ξ))) ≠ ⊤ := by
        rw [hbox_vol]; exact ENNReal.ofReal_ne_top
      calc (volume : Measure (Fin 1 → ℝ)).real (E ∩ unitCube 1)
          ≤ (volume : Measure (Fin 1 → ℝ)).real
              (Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc a (a + ξ))) :=
            measureReal_mono hsub hbox_fin
        _ = ξ := by rw [Measure.real, hbox_vol, ENNReal.toReal_ofReal hξ.1.le]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_empty]
      exact hξ.1.le

/-! ### Section 2: Impossibility of Uniform Power Over `classMon` Alone -/

/-- Without a margin condition, no Borel selection rule with uniform Type I error control at level
`α ∈ (0, 1)` over `classMon d σ` achieves worst-case expected regret strictly below `1 - α`: both
the explicit `∀ ε > 0` witness form and the subtype `⨆`–`⨅` form hold. -/
theorem prop_gaussianTestingMonoNotEnough {d n : ℕ} (τ : ℝ) {σ α : ℝ} (hσ : 0 < σ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ ε > 0, ∃ P ∈ classMon d σ, ∀ Â ∈ typeIControlSets n τ α (classMon d σ),
      1 - α - ε ≤ ∫ 𝒟, P.marginal.real (superLevelSet τ P.regFun \ Â 𝒟) ∂(P.sampleMeasure n)) ∧
    1 - α ≤ ⨆ (P : ↑(classMon d σ)), ⨅ (Â : ↑(typeIControlSets n τ α (classMon d σ))),
      ∫ 𝒟, P.1.marginal.real (superLevelSet τ P.1.regFun \ Â.1 𝒟) ∂(P.1.sampleMeasure n) := by
  let P_shift (Δ : ℝ) : CovariateResponseLaw d :=
    ⟨unitCubeUnif d, gaussianKernel (fun _ ↦ τ + Δ) σ⟩
  have hP_shift : ∀ Δ : ℝ,
      IsJointProbLaw (P_shift Δ) ∧ (P_shift Δ).regFun = (fun _ ↦ τ + Δ) ∧
        P_shift Δ ∈ classMon d σ :=
    fun Δ ↦ gaussianLaw_mem_classMon (unitCubeUnif d) measurable_const monotone_const σ
  have hmain : ∀ ε > 0, ∃ P ∈ classMon d σ, ∀ Â ∈ typeIControlSets n τ α (classMon d σ),
      1 - α - ε ≤ ∫ 𝒟, P.marginal.real (superLevelSet τ P.regFun \ Â 𝒟) ∂(P.sampleMeasure n) := by
    intro ε hε
    let m_eff : ℝ := max (n : ℝ) 1
    have hm_pos : 0 < m_eff := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let Δ : ℝ := 2 * σ * ε / Real.sqrt m_eff
    have hΔ_pos : 0 < Δ := div_pos (mul_pos (mul_pos two_pos hσ) hε) (Real.sqrt_pos.mpr hm_pos)
    let P₀ := P_shift 0
    let P_neg := P_shift (-Δ)
    obtain ⟨hP₀_prob, hP₀_reg, hP₀_mem⟩ := hP_shift 0
    obtain ⟨hPn_prob, hPn_reg, hPn_mem⟩ := hP_shift (-Δ)
    let _ := hP₀_prob.isProbabilityMeasure_jointMeasure
    let _ := hPn_prob.isProbabilityMeasure_jointMeasure
    let _ := hP₀_prob.isProbabilityMeasure_sampleMeasure n
    let _ := hPn_prob.isProbabilityMeasure_sampleMeasure n
    set v : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
    have hv_ne : v ≠ 0 := by
      intro h0
      exact (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h0)
    have hkl_single : InformationTheory.klDiv P₀.jointMeasure P_neg.jointMeasure =
        ENNReal.ofReal (Δ ^ 2 / (2 * σ ^ 2)) := by
      rw [CovariateResponseLaw.jointMeasure_def, CovariateResponseLaw.jointMeasure_def,
        TauCeti.klDiv_compProd_right]
      have hpt : ∀ x : Fin d → ℝ, InformationTheory.klDiv (P₀.cond x) (P_neg.cond x) =
          ENNReal.ofReal (Δ ^ 2 / (2 * σ ^ 2)) := fun x ↦ by
        dsimp [P₀, P_neg, P_shift]
        rw [gaussianKernel_apply measurable_const σ x, gaussianKernel_apply measurable_const σ x,
          InformationTheory.klDiv_gaussianReal_same_var (τ + 0) (τ + -Δ) hv_ne]
        congr 1
        have hv_coe : (v : ℝ) = σ ^ 2 := rfl
        rw [hv_coe]
        ring
      simp_rw [hpt]
      simp
    have hkl_pi : InformationTheory.klDiv (P₀.sampleMeasure n) (P_neg.sampleMeasure n) =
        ENNReal.ofReal ((n : ℝ) * Δ ^ 2 / (2 * σ ^ 2)) := by
      rw [CovariateResponseLaw.sampleMeasure_def, CovariateResponseLaw.sampleMeasure_def,
        InformationTheory.klDiv_pi_const, Fintype.card_fin, hkl_single,
        ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      congr 1
      ring
    have htv_le : ProbabilityTheory.probTvDist (P₀.sampleMeasure n) (P_neg.sampleMeasure n) ≤
        ε := by
      refine (InformationTheory.probTvDist_le_sqrt_half_klDiv
        (by rw [hkl_pi]; exact ENNReal.ofReal_ne_top)).trans ?_
      rw [hkl_pi, ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_sq hε.le]
      refine Real.sqrt_le_sqrt ?_
      have hn_le : (n : ℝ) ≤ m_eff := le_max_left _ _
      have hΔ_sq : Δ ^ 2 = 4 * σ ^ 2 * ε ^ 2 / m_eff := by
        dsimp [Δ]
        rw [div_pow, Real.sq_sqrt hm_pos.le]
        ring
      calc ((n : ℝ) * Δ ^ 2 / (2 * σ ^ 2)) / 2
          ≤ (m_eff * Δ ^ 2 / (2 * σ ^ 2)) / 2 := by gcongr
        _ = ε ^ 2 := by
            rw [hΔ_sq]
            field_simp [hσ.ne', hm_pos.ne']
            norm_num
    have hsup₀ : superLevelSet τ P₀.regFun = Set.univ := by
      ext x; rw [mem_superLevelSet_iff]; dsimp [P₀]; rw [hP₀_reg]; simp
    have hsup_neg : superLevelSet τ P_neg.regFun = ∅ := by
      ext x; rw [mem_superLevelSet_iff]; dsimp [P_neg]; rw [hPn_reg]
      simp [hΔ_pos]
    refine ⟨P₀, hP₀_mem, fun Â hÂ_mem ↦ ?_⟩
    obtain ⟨hÂ_bor, hÂ_ctrl⟩ := mem_typeIControlSets_iff.mp hÂ_mem
    obtain ⟨_, hÂ_prod, _⟩ := (isBorelSelectionRule_def Â).mp hÂ_bor
    have hctrl_neg : 1 - α ≤ (P_neg.sampleMeasure n).real {𝒟 | Â 𝒟 ⊆ ∅} := by
      simpa [hsup_neg] using hÂ_ctrl P_neg hPn_mem
    have hmeas_emp : MeasurableSet {𝒟 : Sample d n | Â 𝒟 ⊆ ∅} :=
      measurableSet_subset_empty_of_isBorelSelectionRule hÂ_bor
    have herr_neg : (P_neg.sampleMeasure n).real ({𝒟 : Sample d n | Â 𝒟 ⊆ ∅})ᶜ ≤ α := by
      have hc := probReal_compl_eq_one_sub (μ := P_neg.sampleMeasure n) hmeas_emp
      linarith
    refine (by ring_nf : 1 - α - ε = 1 - (α + ε)).le.trans
      (regret_ge_one_sub_of_pointwise_prob_le hP₀_prob hsup₀
        (by simp : P₀.marginal (Set.univ : Set (Fin d → ℝ))ᶜ = 0) hÂ_bor fun x _ ↦ ?_)
    have hx_meas : MeasurableSet {𝒟 : Sample d n | x ∈ Â 𝒟} :=
      hÂ_prod.preimage (measurable_id.prodMk measurable_const)
    have hdiff := ProbabilityTheory.abs_measureReal_sub_le_probTvDist
      (P₀.sampleMeasure n) (P_neg.sampleMeasure n) hx_meas
    have hsub_compl : {𝒟 : Sample d n | x ∈ Â 𝒟} ⊆ ({𝒟 : Sample d n | Â 𝒟 ⊆ ∅})ᶜ :=
      fun 𝒟 hxA hemp ↦ hemp hxA
    have hPn_x : (P_neg.sampleMeasure n).real {𝒟 : Sample d n | x ∈ Â 𝒟} ≤ α :=
      (measureReal_mono hsub_compl).trans herr_neg
    linarith [(abs_le.mp hdiff).2]
  exact ⟨hmain, le_ciSup_ciInf_regret_of_forall_pos hα.1.le
    (fun _ hP ↦ (mem_classMon_iff.mp hP).1) ⟨P_shift 0, (hP_shift 0).2.2⟩ hmain⟩

/-! ### Section 3: Multivariate Negative Result Without Density Regularity (`d ≥ 2`) -/

/-- In dimension `d ≥ 2`, without a covariate density lower bound, no Borel selection rule with
uniform Type I error control at level `α ∈ (0, 1)` over `classMon d σ ∩ classMar d τ β ν` achieves
worst-case expected regret strictly below `1 - α`. -/
theorem prop_maxMinNegativeResultMultivariateNoDensityBound {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (τ : ℝ)
    {σ β ν α : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hν : 0 < ν) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let Fam := classMon d σ ∩ classMar d τ β ν
    (∀ ε > 0, ∃ P ∈ Fam, ∀ Â ∈ typeIControlSets n τ α Fam,
      1 - α - ε ≤ ∫ 𝒟, P.marginal.real (superLevelSet τ P.regFun \ Â 𝒟) ∂(P.sampleMeasure n)) ∧
    1 - α ≤ ⨆ (P : ↑Fam), ⨅ (Â : ↑(typeIControlSets n τ α Fam)),
      ∫ 𝒟, P.1.marginal.real (superLevelSet τ P.1.regFun \ Â.1 𝒟) ∂(P.1.sampleMeasure n) := by
  classical
  dsimp only
  let Fam := classMon d σ ∩ classMar d τ β ν
  have hmain : ∀ ε > 0, ∃ P ∈ Fam, ∀ Â ∈ typeIControlSets n τ α Fam,
      1 - α - ε ≤ ∫ 𝒟, P.marginal.real (superLevelSet τ P.regFun \ Â 𝒟) ∂(P.sampleMeasure n) := by
    intro ε hε
    let q : ℕ := ⌈(n : ℝ) * ν ^ 2 * (d : ℝ) / (σ ^ 2 * ε ^ 2)⌉₊ + 1
    have hq1 : 1 ≤ q := Nat.le_add_left 1 _
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    obtain ⟨W, hW_anti, hW_pos, hW_card⟩ := exists_antichain_grid_card_ge (by omega : 1 ≤ d) hq1
    have hW_card_pos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hW_pos
    let U_W : Set (Fin d → ℝ) := ⋃ j ∈ W, gridCell d q j
    have hUW_meas : MeasurableSet U_W :=
      W.measurableSet_biUnion fun j _ ↦ measurableSet_gridCell d q j
    have hdisj_W : (W : Set (Fin d → Fin q)).PairwiseDisjoint (gridCell d q) :=
      fun _ _ _ _ hne ↦ pairwiseDisjoint_gridCell d q hne
    have hvol_UW : (volume : Measure (Fin d → ℝ)) U_W =
        (W.card : ℝ≥0∞) * ENNReal.ofReal (1 / (q : ℝ) ^ d) := by
      rw [MeasureTheory.measure_biUnion_finset hdisj_W (fun j _ ↦ measurableSet_gridCell d q j)]
      simp [volume_gridCell hq1]
    have hcell_pos : 0 < ENNReal.ofReal (1 / (q : ℝ) ^ d) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hvol_pos : 0 < (volume : Measure (Fin d → ℝ)) U_W := by
      rw [hvol_UW]
      exact ENNReal.mul_pos (by exact_mod_cast (Nat.pos_iff_ne_zero.mp hW_pos)) hcell_pos.ne'
    have hvol_ne_top : (volume : Measure (Fin d → ℝ)) U_W ≠ ⊤ := by
      rw [hvol_UW]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top W.card) ENNReal.ofReal_ne_top
    let μ_q : Measure (Fin d → ℝ) :=
      ((volume : Measure (Fin d → ℝ)) U_W)⁻¹ • (volume : Measure (Fin d → ℝ)).restrict U_W
    let _ : IsProbabilityMeasure μ_q := ⟨by
      simp only [μ_q, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hvol_pos.ne' hvol_ne_top⟩
    have hμq_compl : μ_q U_Wᶜ = 0 := by
      simp [μ_q, Measure.restrict_apply hUW_meas.compl]
    have hμq_cell : ∀ j ∈ W, μ_q (gridCell d q j) = 1 / (W.card : ℝ≥0∞) := fun j hj ↦ by
      have hsub : gridCell d q j ⊆ U_W := Set.subset_biUnion_of_mem hj
      simp only [μ_q, smul_apply,
        Measure.restrict_apply (measurableSet_gridCell d q j),
        Set.inter_eq_left.mpr hsub, smul_eq_mul, hvol_UW, volume_gridCell hq1 j]
      rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast (Nat.pos_iff_ne_zero.mp hW_pos)))
          (Or.inl (ENNReal.natCast_ne_top W.card)),
        mul_assoc, ENNReal.inv_mul_cancel hcell_pos.ne' ENNReal.ofReal_ne_top, mul_one, one_div]
    let η_star : (Fin d → ℝ) → ℝ := fun _ ↦ τ + ν
    let box_j (j : Fin d → Fin q) : Set (Fin d → ℝ) :=
      Set.pi Set.univ fun l : Fin d ↦ Set.Iio (((j l : ℝ) + 1) / (q : ℝ))
    let η_j (j : Fin d → Fin q) : (Fin d → ℝ) → ℝ :=
      fun x ↦ if x ∈ box_j j then τ - ν else τ + ν
    have hbox_meas : ∀ j, MeasurableSet (box_j j) :=
      fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio
    have hηj_meas : ∀ j, Measurable (η_j j) := fun j ↦
      Measurable.ite (hbox_meas j) measurable_const measurable_const
    have hηj_mono : ∀ j, Monotone (η_j j) := fun j x y hxy ↦ by
      dsimp [η_j]
      by_cases hy : y ∈ box_j j
      · have hx : x ∈ box_j j := fun l _ ↦ (hxy l).trans_lt (hy l (Set.mem_univ l))
        simp [hx, hy]
      · by_cases hx : x ∈ box_j j <;> simp [hx, hy]
        linarith
    let P_star : CovariateResponseLaw d := ⟨μ_q, gaussianKernel η_star σ⟩
    let P_j (j : Fin d → Fin q) : CovariateResponseLaw d := ⟨μ_q, gaussianKernel (η_j j) σ⟩
    obtain ⟨hPs_prob, hPs_reg, hPs_mon⟩ :=
      gaussianLaw_mem_classMon μ_q measurable_const monotone_const σ
    have hPj_mon : ∀ j, IsJointProbLaw (P_j j) ∧ (P_j j).regFun = η_j j ∧
        P_j j ∈ classMon d σ :=
      fun j ↦ gaussianLaw_mem_classMon μ_q (hηj_meas j) (hηj_mono j) σ
    have hPs_mar : P_star ∈ classMar d τ β ν := by
      refine mem_classMar_iff.mpr ⟨hPs_prob, fun ξ hξ ↦ ?_⟩
      rcases eq_or_lt_of_le hξ.2 with rfl | hξ_lt
      · exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      · have hrpow_lt : ξ ^ β < 1 := Real.rpow_lt_one hξ.1.le hξ_lt hβ
        have hemp : P_star.regFun ⁻¹' Set.Icc τ (τ + ν * ξ ^ β) = ∅ := by
          ext x
          rw [Set.mem_preimage, hPs_reg, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
          dsimp [η_star]
          intro h; nlinarith
        rw [hemp, measureReal_empty]
        exact hξ.1.le
    have hPj_mar : ∀ j, P_j j ∈ classMar d τ β ν := fun j ↦ by
      refine mem_classMar_iff.mpr ⟨(hPj_mon j).1, fun ξ hξ ↦ ?_⟩
      rcases eq_or_lt_of_le hξ.2 with rfl | hξ_lt
      · exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      · have hrpow_lt : ξ ^ β < 1 := Real.rpow_lt_one hξ.1.le hξ_lt hβ
        have hemp : (P_j j).regFun ⁻¹' Set.Icc τ (τ + ν * ξ ^ β) = ∅ := by
          ext x
          rw [Set.mem_preimage, (hPj_mon j).2.1, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
          dsimp [η_j]
          split_ifs <;> intro h <;> nlinarith
        rw [hemp, measureReal_empty]
        exact hξ.1.le
    let _ := hPs_prob.isProbabilityMeasure_jointMeasure
    let _ := hPs_prob.isProbabilityMeasure_sampleMeasure n
    set v : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
    have hv_ne : v ≠ 0 := by
      intro h0
      exact (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h0)
    have htv_cell : ∀ j ∈ W,
        ProbabilityTheory.probTvDist (P_star.sampleMeasure n) ((P_j j).sampleMeasure n) ≤ ε := by
      intro j hjW
      let _ := (hPj_mon j).1.isProbabilityMeasure_jointMeasure
      let _ := (hPj_mon j).1.isProbabilityMeasure_sampleMeasure n
      have hae_kl : ∀ᵐ x ∂μ_q,
          InformationTheory.klDiv (P_star.cond x) ((P_j j).cond x) =
            (gridCell d q j).indicator
              (fun _ ↦ ENNReal.ofReal (2 * ν ^ 2 / σ ^ 2)) x := by
        filter_upwards [ae_iff.mpr hμq_compl] with x hxU
        obtain ⟨j', hj'W, hxj'⟩ := Set.mem_iUnion₂.mp hxU
        dsimp [P_star, P_j]
        rw [gaussianKernel_apply measurable_const σ x, gaussianKernel_apply (hηj_meas j) σ x]
        by_cases hjj' : j' = j
        · subst hjj'
          have hbox_mem : x ∈ box_j j' := fun l _ ↦ (mem_gridCell_iff.mp hxj' l).2
          rw [Set.indicator_of_mem hxj']
          simp only [η_j, hbox_mem, ↓reduceIte]
          rw [InformationTheory.klDiv_gaussianReal_same_var (τ + ν) (τ - ν) hv_ne]
          congr 1
          have hv_coe : (v : ℝ) = σ ^ 2 := rfl
          rw [hv_coe]
          ring
        · have hnot_cell : x ∉ gridCell d q j :=
            Set.disjoint_left.mp (pairwiseDisjoint_gridCell d q hjj') hxj'
          have hnot_le : ¬(j' ≤ j) := hW_anti hj'W hjW hjj'
          rw [Pi.le_def, not_forall] at hnot_le
          obtain ⟨l₀, hl₀⟩ := hnot_le
          have hl₀_nat : (j l₀).val + 1 ≤ (j' l₀).val := Nat.succ_le_of_lt (not_le.mp hl₀)
          have hl₀_real : ((j l₀ : ℝ) + 1) / (q : ℝ) ≤ (j' l₀ : ℝ) / (q : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hl₀_nat) hq_pos.le
          have hnot_box : x ∉ box_j j := fun hb ↦
            not_lt_of_ge (hl₀_real.trans (mem_gridCell_iff.mp hxj' l₀).1) (hb l₀ (Set.mem_univ l₀))
          rw [Set.indicator_of_notMem hnot_cell]
          simp only [η_j, hnot_box, ↓reduceIte, InformationTheory.klDiv_self]
      have hkl_single : InformationTheory.klDiv P_star.jointMeasure (P_j j).jointMeasure =
          ENNReal.ofReal ((1 / (W.card : ℝ)) * (2 * ν ^ 2 / σ ^ 2)) := by
        rw [CovariateResponseLaw.jointMeasure_def, CovariateResponseLaw.jointMeasure_def,
          TauCeti.klDiv_compProd_right, lintegral_congr_ae hae_kl,
          lintegral_indicator_const (measurableSet_gridCell d q j), hμq_cell j hjW,
          ENNReal.ofReal_mul (by positivity)]
        have hinv_eq : (1 / (W.card : ℝ≥0∞)) = ENNReal.ofReal (1 / (W.card : ℝ)) := by
          rw [ENNReal.ofReal_div_of_pos hW_card_pos, ENNReal.ofReal_one,
            ENNReal.ofReal_natCast]
        rw [hinv_eq, mul_comm]
      have hkl_pi : InformationTheory.klDiv (P_star.sampleMeasure n) ((P_j j).sampleMeasure n) =
          ENNReal.ofReal ((n : ℝ) * ((1 / (W.card : ℝ)) * (2 * ν ^ 2 / σ ^ 2))) := by
        rw [CovariateResponseLaw.sampleMeasure_def, CovariateResponseLaw.sampleMeasure_def,
          InformationTheory.klDiv_pi_const, Fintype.card_fin, hkl_single,
          ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      refine (InformationTheory.probTvDist_le_sqrt_half_klDiv
        (by rw [hkl_pi]; exact ENNReal.ofReal_ne_top)).trans ?_
      rw [hkl_pi, ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_sq hε.le]
      refine Real.sqrt_le_sqrt ?_
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hq1_real : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have hq_pow_ge : (q : ℝ) ≤ (q : ℝ) ^ (d - 1) := by
        simpa using pow_le_pow_right₀ hq1_real (by omega : 1 ≤ d - 1)
      have hW_ge_q : (q : ℝ) / (d : ℝ) ≤ (W.card : ℝ) :=
        (div_le_div_of_nonneg_right hq_pow_ge hd_pos.le).trans hW_card
      have hinv_W : 1 / (W.card : ℝ) ≤ (d : ℝ) / (q : ℝ) := by
        have hqd : (q : ℝ) ≤ (W.card : ℝ) * (d : ℝ) := (div_le_iff₀ hd_pos).mp hW_ge_q
        rw [one_div, inv_eq_one_div, div_le_div_iff₀ hW_card_pos hq_pos, one_mul, mul_comm]
        exact hqd
      have hq_gt : (n : ℝ) * ν ^ 2 * (d : ℝ) / (σ ^ 2 * ε ^ 2) ≤ (q : ℝ) := by
        have hceil := Nat.le_ceil ((n : ℝ) * ν ^ 2 * (d : ℝ) / (σ ^ 2 * ε ^ 2))
        have hq_cast : (q : ℝ) = (⌈(n : ℝ) * ν ^ 2 * (d : ℝ) / (σ ^ 2 * ε ^ 2)⌉₊ : ℝ) + 1 := by
          exact_mod_cast rfl
        linarith
      calc ((n : ℝ) * ((1 / (W.card : ℝ)) * (2 * ν ^ 2 / σ ^ 2))) / 2
          ≤ ((n : ℝ) * (((d : ℝ) / (q : ℝ)) * (2 * ν ^ 2 / σ ^ 2))) / 2 := by gcongr
        _ = (n : ℝ) * ν ^ 2 * (d : ℝ) / ((q : ℝ) * σ ^ 2) := by ring
        _ ≤ ε ^ 2 := by
            rw [div_le_iff₀ (mul_pos hq_pos (sq_pos_of_pos hσ))]
            have hm := (div_le_iff₀ (mul_pos (sq_pos_of_pos hσ) (sq_pos_of_pos hε))).mp hq_gt
            linarith
    have hsup_star : superLevelSet τ P_star.regFun = Set.univ := by
      ext x; rw [mem_superLevelSet_iff]; dsimp [P_star]; rw [hPs_reg]; simp [hν.le]
    refine ⟨P_star, ⟨hPs_mon, hPs_mar⟩, fun Â hÂ_mem ↦ ?_⟩
    obtain ⟨hÂ_bor, hÂ_ctrl⟩ := mem_typeIControlSets_iff.mp hÂ_mem
    obtain ⟨_, hÂ_prod, _⟩ := (isBorelSelectionRule_def Â).mp hÂ_bor
    refine (by ring_nf : 1 - α - ε = 1 - (α + ε)).le.trans
      (regret_ge_one_sub_of_pointwise_prob_le hPs_prob hsup_star hμq_compl hÂ_bor fun x hxU ↦ ?_)
    obtain ⟨jx, hjxW, hxj⟩ := Set.mem_iUnion₂.mp hxU
    let _ := (hPj_mon jx).1.isProbabilityMeasure_sampleMeasure n
    have hsup_jx : superLevelSet τ (P_j jx).regFun = (box_j jx)ᶜ := by
      ext z
      rw [mem_superLevelSet_iff, (hPj_mon jx).2.1, Set.mem_compl_iff]
      dsimp [η_j]
      split_ifs with hz <;> simp [hz, hν, hν.le]
    have hmeas_ctrl : MeasurableSet
        {𝒟 : Sample d n | Â 𝒟 ⊆ superLevelSet τ (P_j jx).regFun} := by
      rw [hsup_jx]
      exact measurableSet_subset_compl_pi_Iio_of_isBorelSelectionRule hÂ_bor _
    have hctrl_jx := hÂ_ctrl (P_j jx) ⟨(hPj_mon jx).2.2, hPj_mar jx⟩
    have herr_jx : ((P_j jx).sampleMeasure n).real
        ({𝒟 : Sample d n | Â 𝒟 ⊆ superLevelSet τ (P_j jx).regFun})ᶜ ≤ α := by
      have hc := probReal_compl_eq_one_sub (μ := (P_j jx).sampleMeasure n) hmeas_ctrl
      linarith
    have hx_not_sup : x ∉ superLevelSet τ (P_j jx).regFun := by
      rw [hsup_jx, Set.mem_compl_iff, not_not]
      exact fun l _ ↦ (mem_gridCell_iff.mp hxj l).2
    have hsub_compl : {𝒟 : Sample d n | x ∈ Â 𝒟} ⊆
        ({𝒟 : Sample d n | Â 𝒟 ⊆ superLevelSet τ (P_j jx).regFun})ᶜ :=
      fun 𝒟 hxA hsub ↦ hx_not_sup (hsub hxA)
    have hPj_x : ((P_j jx).sampleMeasure n).real {𝒟 : Sample d n | x ∈ Â 𝒟} ≤ α :=
      (measureReal_mono hsub_compl).trans herr_jx
    have hx_meas : MeasurableSet {𝒟 : Sample d n | x ∈ Â 𝒟} :=
      hÂ_prod.preimage (measurable_id.prodMk measurable_const)
    have hdiff := ProbabilityTheory.abs_measureReal_sub_le_probTvDist
      (P_star.sampleMeasure n) ((P_j jx).sampleMeasure n) hx_meas
    linarith [(abs_le.mp hdiff).2, htv_cell jx hjxW]
  obtain ⟨P₀, hP₀_mem, _⟩ := hmain 1 one_pos
  exact ⟨hmain, le_ciSup_ciInf_regret_of_forall_pos hα.1.le
    (fun _ hP ↦ (mem_classMon_iff.mp hP.1).1) ⟨P₀, hP₀_mem⟩ hmain⟩

/-! ### Section 4: Packing/Covering Bounds and Diagonal Tube Decomposition (Lemma 17) -/

/-- For any `P ∈ classReg d τ γ lam θ` (`1 < θ`) and radius `ρ ∈ (0, 2]`, the active support
`superLevelSet τ P.regFun ∩ P.marginal.support` admits a finite cover by at most
`⌊(2 / ρ) ^ d * θ⌋₊` closed `ℓ_∞` balls of radius `ρ` centered inside
`superLevelSet τ P.regFun ∩ P.marginal.support`. -/
lemma exists_finset_cover_superLevelSet_inter_support {d : ℕ} {τ γ lam θ ρ : ℝ}
    (hθ : 1 < θ) {P : CovariateResponseLaw d} (hP : P ∈ classReg d τ γ lam θ)
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 2) :
    ∃ Z : Finset (Fin d → ℝ),
      (↑Z : Set (Fin d → ℝ)) ⊆ superLevelSet τ P.regFun ∩ P.marginal.support ∧
      Z.card ≤ ⌊(2 / ρ) ^ d * θ⌋₊ ∧
      superLevelSet τ P.regFun ∩ P.marginal.support ⊆ ⋃ z ∈ Z, Metric.closedBall z ρ := by
  classical
  obtain ⟨hprob, hreg_vol, _⟩ := mem_classReg_iff.mp hP
  let _ := (isJointProbLaw_def P).mp hprob |>.1
  let K := superLevelSet τ P.regFun ∩ P.marginal.support
  let M : ℕ := ⌊(2 / ρ) ^ d * θ⌋₊
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hρ_half : ρ / 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hcard_bound : ∀ Z : Finset (Fin d → ℝ),
      (↑Z : Set (Fin d → ℝ)) ⊆ K →
      (↑Z : Set (Fin d → ℝ)).Pairwise (fun a b ↦ ρ < dist a b) →
      Z.card ≤ M := fun Z hZK hsep ↦ by
    have hdisj : (↑Z : Set (Fin d → ℝ)).PairwiseDisjoint
        (fun z ↦ Metric.closedBall z (ρ / 2)) := by
      intro a ha b hb hab
      refine Set.disjoint_left.mpr fun w hwa hwb ↦ ?_
      have hd_le : dist a b ≤ ρ := by
        calc dist a b ≤ dist a w + dist w b := dist_triangle a w b
          _ = dist w a + dist w b := by rw [dist_comm a w]
          _ ≤ ρ / 2 + ρ / 2 := add_le_add (Metric.mem_closedBall.mp hwa)
              (Metric.mem_closedBall.mp hwb)
          _ = ρ := by ring
      exact (hsep ha hb hab).not_ge hd_le
    have hsum_le : (Z.card : ℝ) * (θ⁻¹ * (ρ / 2) ^ d) ≤ 1 := by
      calc (Z.card : ℝ) * (θ⁻¹ * (ρ / 2) ^ d)
          = ∑ _z ∈ Z, (θ⁻¹ * (ρ / 2) ^ d) := by simp
        _ ≤ ∑ z ∈ Z, P.marginal.real (Metric.closedBall z (ρ / 2)) :=
            Finset.sum_le_sum fun z hz ↦ (hreg_vol z (hZK hz) (ρ / 2) hρ_half).1
        _ = P.marginal.real (⋃ z ∈ Z, Metric.closedBall z (ρ / 2)) :=
            (measureReal_biUnion_finset hdisj
              (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet)).symm
        _ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hfac_pos : 0 < θ⁻¹ * (ρ / 2) ^ d :=
      mul_pos (inv_pos.mpr hθ_pos) (pow_pos hρ_half.1 d)
    have hreal_le : (Z.card : ℝ) ≤ (2 / ρ) ^ d * θ := by
      rw [← le_div_iff₀ hfac_pos] at hsum_le
      refine hsum_le.trans_eq ?_
      rw [one_div, mul_inv_rev, inv_inv, ← inv_pow, inv_div, mul_comm]
    exact Nat.le_floor hreal_le
  suffices ∀ (rem : ℕ) (Z : Finset (Fin d → ℝ)),
      (↑Z : Set (Fin d → ℝ)) ⊆ K →
      (↑Z : Set (Fin d → ℝ)).Pairwise (fun a b ↦ ρ < dist a b) →
      M - Z.card ≤ rem →
      ∃ Z' : Finset (Fin d → ℝ),
        (↑Z' : Set (Fin d → ℝ)) ⊆ K ∧ Z'.card ≤ M ∧
        K ⊆ ⋃ z ∈ Z', Metric.closedBall z ρ from
    this M ∅ (by simp) (by simp) le_rfl
  intro rem
  induction rem with
  | zero =>
    intro Z hZK hsep hrem
    by_cases hcov : K ⊆ ⋃ z ∈ Z, Metric.closedBall z ρ
    · exact ⟨Z, hZK, hcard_bound Z hZK hsep, hcov⟩
    · obtain ⟨w, hwK, hwnot⟩ := Set.not_subset.mp hcov
      simp only [Set.mem_iUnion, Metric.mem_closedBall, not_exists, not_le] at hwnot
      have hwZ : w ∉ Z := fun hw ↦ by linarith [hwnot w hw, dist_self w, hρ.1]
      have hZ₁_le := hcard_bound (insert w Z)
        (by rw [Finset.coe_insert]; exact Set.insert_subset hwK hZK)
        (by rw [Finset.coe_insert, Set.pairwise_insert]
            exact ⟨hsep, fun z hz _ ↦ ⟨hwnot z hz, by rw [dist_comm]; exact hwnot z hz⟩⟩)
      rw [Finset.card_insert_of_notMem hwZ] at hZ₁_le; omega
  | succ rem ih =>
    intro Z hZK hsep hrem
    by_cases hcov : K ⊆ ⋃ z ∈ Z, Metric.closedBall z ρ
    · exact ⟨Z, hZK, hcard_bound Z hZK hsep, hcov⟩
    · obtain ⟨w, hwK, hwnot⟩ := Set.not_subset.mp hcov
      simp only [Set.mem_iUnion, Metric.mem_closedBall, not_exists, not_le] at hwnot
      have hwZ : w ∉ Z := fun hw ↦ by linarith [hwnot w hw, dist_self w, hρ.1]
      have hZ₁_K : (↑(insert w Z) : Set (Fin d → ℝ)) ⊆ K := by
        rw [Finset.coe_insert]; exact Set.insert_subset hwK hZK
      have hZ₁_sep : (↑(insert w Z) : Set (Fin d → ℝ)).Pairwise (fun a b ↦ ρ < dist a b) := by
        rw [Finset.coe_insert, Set.pairwise_insert]
        exact ⟨hsep, fun z hz _ ↦ ⟨hwnot z hz, by rw [dist_comm]; exact hwnot z hz⟩⟩
      have hZ₁_le := hcard_bound (insert w Z) hZ₁_K hZ₁_sep
      rw [Finset.card_insert_of_notMem hwZ] at hZ₁_le
      refine ih (insert w Z) hZ₁_K hZ₁_sep ?_
      rw [Finset.card_insert_of_notMem hwZ]; omega

private lemma exists_tube_centers_cover {d : ℕ} (hd : 1 ≤ d) {τ γ lam θ r : ℝ}
    (hθ : 1 < θ) {P : CovariateResponseLaw d} (hP : P ∈ classReg d τ γ lam θ)
    (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (hne : (superLevelSet τ P.regFun ∩ P.marginal.support).Nonempty) :
    ∃ (q₀ : ℕ) (x_tube : Fin q₀ → (Fin d → ℝ)),
      (∀ u : Fin q₀, x_tube u ⟨0, hd⟩ = 0) ∧
      ((d = 1 ∧ q₀ = 1) ∨ (2 ≤ d ∧ (q₀ : ℝ) ≤ 4 * 8 ^ (d - 1) * θ * r ^ (-((d : ℝ) - 1)))) ∧
      (q₀ : ℝ) ≤ (9 : ℝ) ^ d * θ * r ^ (-((d : ℝ) - 1)) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ superLevelSet τ P.regFun ∩ P.marginal.support, ‖x‖ ≤ B) ∧
      ∀ x ∈ superLevelSet τ P.regFun ∩ P.marginal.support,
        ∃ (u : Fin q₀) (ℓ : ℤ),
          x ∈ Metric.closedBall
            (x_tube u + ((ℓ : ℝ) * r) • (fun _ : Fin d ↦ (1 : ℝ))) ((3 / 2) * r) := by
  classical
  have hr_pos : 0 < r := hr.1
  let K := superLevelSet τ P.regFun ∩ P.marginal.support
  obtain ⟨Z, hZK, hZ_card, hZ_cov⟩ :=
    exists_finset_cover_superLevelSet_inter_support hθ hP ⟨by norm_num, by norm_num⟩
      (ρ := 1 / 2)
  have hZ_ne : Z.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨z₀, hz₀Z, _⟩ := Set.mem_iUnion₂.mp (hZ_cov hx₀)
    exact ⟨z₀, hz₀Z⟩
  let B : ℝ := (Z.sup' hZ_ne fun z ↦ ‖z‖) + 1
  have hB_nn : 0 ≤ B := by
    obtain ⟨z₀, hz₀⟩ := id hZ_ne
    have h0 : 0 ≤ Z.sup' hZ_ne (fun z ↦ ‖z‖) := (norm_nonneg z₀).trans (Finset.le_sup' _ hz₀)
    linarith
  have hK_bdd : ∀ x ∈ K, ‖x‖ ≤ B := fun x hx ↦ by
    obtain ⟨z, hzZ, hxz⟩ := Set.mem_iUnion₂.mp (hZ_cov hx)
    have hxz' : ‖x - z‖ ≤ 1 / 2 := Metric.mem_closedBall.mp hxz
    have hzn : ‖z‖ ≤ Z.sup' hZ_ne (fun w ↦ ‖w‖) := Finset.le_sup' (fun w ↦ ‖w‖) hzZ
    calc ‖x‖ = ‖(x - z) + z‖ := by abel_nf
      _ ≤ ‖x - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 1 / 2 + Z.sup' hZ_ne (fun w ↦ ‖w‖) := add_le_add hxz' hzn
      _ ≤ B := by dsimp [B]; linarith
  let c₀ : Fin d := ⟨0, hd⟩
  have hround : ∀ t : ℝ, |t - (⌊t / r + 1 / 2⌋ : ℝ) * r| ≤ r / 2 := fun t ↦ by
    let ℓ : ℤ := ⌊t / r + 1 / 2⌋
    have hlo : (ℓ : ℝ) ≤ t / r + 1 / 2 := Int.floor_le _
    have hhi : t / r + 1 / 2 < (ℓ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]
    constructor
    · have hm := mul_le_mul_of_nonneg_right (by linarith : (ℓ : ℝ) - 1 / 2 ≤ t / r) hr_pos.le
      rw [sub_mul, div_mul_cancel₀ _ hr_pos.ne', one_div_mul_eq_div] at hm; linarith
    · have hm := mul_le_mul_of_nonneg_right (by linarith : t / r ≤ (ℓ : ℝ) + 1 / 2) hr_pos.le
      rw [add_mul, div_mul_cancel₀ _ hr_pos.ne', one_div_mul_eq_div] at hm; linarith
  rcases eq_or_lt_of_le hd with hd1 | hd2
  · subst hd1
    refine ⟨1, fun _ ↦ 0, fun _ ↦ rfl, Or.inl ⟨rfl, rfl⟩, ?_, ⟨B, hB_nn, hK_bdd⟩, ?_⟩
    · simp only [Nat.cast_one, pow_one, sub_self, neg_zero, Real.rpow_zero, mul_one]; linarith
    · intro x _
      refine ⟨0, ⌊x c₀ / r + 1 / 2⌋, ?_⟩
      rw [← supClosedBall_def, mem_supClosedBall_iff (by positivity)]
      intro i; rw [Subsingleton.elim i c₀]
      simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, mul_one, zero_add]
      exact (hround (x c₀)).trans (by linarith)
  · let m_r : ℕ := ⌈1 / r⌉₊
    have hm_pos : 1 ≤ m_r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have hm_ge : 1 / r ≤ (m_r : ℝ) := Nat.le_ceil (1 / r)
    have hm_le : (m_r : ℝ) ≤ 2 / r := by
      have hlt := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / r)).le
      have h1r : 1 ≤ 1 / r := one_le_one_div hr_pos hr.2
      rw [show (2 : ℝ) / r = 1 / r + 1 / r by ring]
      dsimp [m_r]; linarith
    let Idx := ↑Z × ({i : Fin d // i ≠ c₀} → Fin m_r)
    let eIdx : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
    let x_tube : Fin (Fintype.card Idx) → (Fin d → ℝ) := fun u i ↦
      if h : i = c₀ then 0
      else ((eIdx u).1.1 i - (eIdx u).1.1 c₀ - 1) + (2 * ((eIdx u).2 ⟨i, h⟩ : ℝ) + 1) * r
    have hcard_Idx : Fintype.card Idx = Z.card * m_r ^ (d - 1) := by
      have hcard_sub : Fintype.card {i : Fin d // i ≠ c₀} = d - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      simp [Idx, Fintype.card_prod, Fintype.card_pi, hcard_sub]
    have hZ_real : (Z.card : ℝ) ≤ 4 ^ d * θ := by
      have hfl : (⌊(2 / (1 / 2 : ℝ)) ^ d * θ⌋₊ : ℝ) ≤ (2 / (1 / 2 : ℝ)) ^ d * θ :=
        Nat.floor_le (by positivity)
      have hle : (Z.card : ℝ) ≤ (⌊(2 / (1 / 2 : ℝ)) ^ d * θ⌋₊ : ℝ) := by exact_mod_cast hZ_card
      exact hle.trans (hfl.trans_eq (by norm_num))
    have hq0_bound : (Fintype.card Idx : ℝ) ≤ 4 * 8 ^ (d - 1) * θ * r ^ (-((d : ℝ) - 1)) := by
      rw [hcard_Idx, Nat.cast_mul, Nat.cast_pow]
      have hm_pow : (m_r : ℝ) ^ (d - 1) ≤ (2 / r) ^ (d - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg m_r) hm_le (d - 1)
      have h2r_eq : (2 / r) ^ (d - 1) = (2 : ℝ) ^ (d - 1) * r ^ (-((d : ℝ) - 1)) := by
        rw [div_eq_mul_inv, mul_pow, ← Real.rpow_natCast r⁻¹, Real.inv_rpow hr_pos.le,
          ← Real.rpow_neg hr_pos.le, Nat.cast_sub hd, Nat.cast_one]
      calc (Z.card : ℝ) * (m_r : ℝ) ^ (d - 1)
          ≤ (4 ^ d * θ) * ((2 / r) ^ (d - 1)) :=
            mul_le_mul hZ_real hm_pow (by positivity) (by positivity)
        _ = (4 ^ d * θ) * ((2 : ℝ) ^ (d - 1) * r ^ (-((d : ℝ) - 1))) := by rw [h2r_eq]
        _ = 4 * 8 ^ (d - 1) * θ * r ^ (-((d : ℝ) - 1)) := by
            have h4d : (4 : ℝ) ^ d = 4 * 4 ^ (d - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ, mul_comm]
            have h42 : (4 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (d - 1) = 8 ^ (d - 1) := by
              rw [← mul_pow]; norm_num
            rw [h4d]; linear_combination θ * r ^ (-((d : ℝ) - 1)) * 4 * h42
    have hq0_9 : (Fintype.card Idx : ℝ) ≤ (9 : ℝ) ^ d * θ * r ^ (-((d : ℝ) - 1)) := by
      refine hq0_bound.trans ?_
      have hcoef : 4 * (8 : ℝ) ^ (d - 1) ≤ (9 : ℝ) ^ d := by
        calc 4 * (8 : ℝ) ^ (d - 1) ≤ 9 * (9 : ℝ) ^ (d - 1) :=
            mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) (d - 1))
              (by positivity) (by positivity)
          _ = (9 : ℝ) ^ d := by
            conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (zero_lt_one.trans hθ).le)
        (Real.rpow_nonneg hr_pos.le _)
    refine ⟨Fintype.card Idx, x_tube, fun u ↦ by simp [x_tube, c₀],
      Or.inr ⟨Nat.succ_le_of_lt hd2, hq0_bound⟩, hq0_9, ⟨B, hB_nn, hK_bdd⟩, ?_⟩
    intro x hxK
    obtain ⟨z, hzZ, hxz⟩ := Set.mem_iUnion₂.mp (hZ_cov hxK)
    have hxz_norm : ‖x - z‖ ≤ 1 / 2 := Metric.mem_closedBall.mp hxz
    have hslot : ∀ i : {i : Fin d // i ≠ c₀},
        ∃ k : Fin m_r,
          |(x i.1 - x c₀) - ((z i.1 - z c₀ - 1) + (2 * (k : ℝ) + 1) * r)| ≤ r := by
      intro i
      let δ : ℝ := (x i.1 - x c₀) - (z i.1 - z c₀ - 1)
      have hxi : |x i.1 - z i.1| ≤ 1 / 2 := (norm_le_pi_norm (x - z) i.1).trans hxz_norm
      have hxc : |x c₀ - z c₀| ≤ 1 / 2 := (norm_le_pi_norm (x - z) c₀).trans hxz_norm
      have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith [(abs_le.mp hxi).1, (abs_le.mp hxc).2]
      have hδ2 : δ ≤ 2 := by dsimp [δ]; linarith [(abs_le.mp hxi).2, (abs_le.mp hxc).1]
      have h2mr : 2 ≤ 2 * (m_r : ℝ) * r := by
        have hm := mul_le_mul_of_nonneg_right hm_ge hr_pos.le
        rw [one_div_mul_cancel hr_pos.ne'] at hm; linarith
      by_cases hlt : δ < 2 * (m_r : ℝ) * r
      · let k₀ : ℕ := ⌊δ / (2 * r)⌋₊
        have hk₀_lt : k₀ < m_r :=
          (Nat.floor_lt (by positivity)).mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith))
        refine ⟨⟨k₀, hk₀_lt⟩, ?_⟩
        have hlo : 2 * (k₀ : ℝ) * r ≤ δ := by
          have hm := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ δ / (2 * r)))
            (by positivity : 0 ≤ 2 * r)
          rw [div_mul_cancel₀ _ (by positivity)] at hm; linarith
        have hhi : δ < 2 * ((k₀ : ℝ) + 1) * r := by
          have hm := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (δ / (2 * r)))
            (by positivity : 0 < 2 * r)
          rw [div_mul_cancel₀ _ (by positivity)] at hm; linarith
        rw [abs_le]; dsimp [δ] at hlo hhi; exact ⟨by linarith, by linarith⟩
      · have hδ_eq : δ = 2 * (m_r : ℝ) * r := le_antisymm (hδ2.trans h2mr) (not_lt.mp hlt)
        refine ⟨⟨m_r - 1, Nat.sub_lt hm_pos zero_lt_one⟩, ?_⟩
        have hsub1 : ((m_r - 1 : ℕ) : ℝ) = (m_r : ℝ) - 1 := by
          rw [Nat.cast_sub hm_pos, Nat.cast_one]
        simp only [hsub1, abs_le]; dsimp [δ] at hδ_eq; exact ⟨by linarith, by linarith⟩
    choose f hf using hslot
    let u : Fin (Fintype.card Idx) := eIdx.symm (⟨z, hzZ⟩, f)
    let ℓ : ℤ := ⌊x c₀ / r + 1 / 2⌋
    refine ⟨u, ℓ, ?_⟩
    rw [← supClosedBall_def, mem_supClosedBall_iff (by positivity)]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    by_cases hi : i = c₀
    · subst hi; simp only [x_tube, ↓reduceDIte, zero_add]
      exact (hround (x c₀)).trans (by linarith)
    · have hu_eq : x_tube u i = (z i - z c₀ - 1) + (2 * (f ⟨i, hi⟩ : ℝ) + 1) * r := by
        simp [x_tube, hi, u]
      rw [hu_eq]
      calc |x i - ((z i - z c₀ - 1) + (2 * (f ⟨i, hi⟩ : ℝ) + 1) * r + (ℓ : ℝ) * r)|
          = |((x i - x c₀) - ((z i - z c₀ - 1) + (2 * (f ⟨i, hi⟩ : ℝ) + 1) * r)) +
              (x c₀ - (ℓ : ℝ) * r)| := by ring_nf
        _ ≤ |(x i - x c₀) - ((z i - z c₀ - 1) + (2 * (f ⟨i, hi⟩ : ℝ) + 1) * r)| +
              |x c₀ - (ℓ : ℝ) * r| := abs_add_le _ _
        _ ≤ r + r / 2 := add_le_add (hf ⟨i, hi⟩) (hround (x c₀))
        _ = (3 / 2) * r := by ring

private lemma measureReal_slab_inter_le {d : ℕ} {τ γ lam θ r : ℝ} (hθ : 1 < θ)
    {P : CovariateResponseLaw d} (hP : P ∈ classReg d τ γ lam θ) (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (c : Fin d → ℝ) :
    P.marginal.real
        (Metric.closedBall c ((3 / 2) * r) ∩ (superLevelSet τ P.regFun ∩ P.marginal.support)) ≤
      6 ^ d * θ * r ^ d := by
  have hr_pos : 0 < r := hr.1
  obtain ⟨hprob, hreg_vol, _⟩ := mem_classReg_iff.mp hP
  let _ := (isJointProbLaw_def P).mp hprob |>.1
  let K := superLevelSet τ P.regFun ∩ P.marginal.support
  let subcube (s : Fin d → Fin 3) : Set (Fin d → ℝ) :=
    Metric.closedBall (fun i ↦ c i + ((s i : ℝ) - 1) * r) (r / 2)
  have hcov : Metric.closedBall c ((3 / 2) * r) ∩ K ⊆
      ⋃ s : Fin d → Fin 3, (subcube s ∩ K) := by
    rintro x ⟨hxc, hxK⟩
    rw [← supClosedBall_def, mem_supClosedBall_iff (by positivity)] at hxc
    let s : Fin d → Fin 3 := fun i ↦
      if x i < c i - r / 2 then 0 else if x i ≤ c i + r / 2 then 1 else 2
    refine Set.mem_iUnion.mpr ⟨s, ?_, hxK⟩
    dsimp [subcube]
    rw [← supClosedBall_def, mem_supClosedBall_iff (by positivity)]
    intro i
    have hi := abs_le.mp (hxc i)
    dsimp [s]
    split_ifs with h1 h2
    · simp only [Fin.val_zero, Nat.cast_zero, abs_le]; exact ⟨by linarith, by linarith⟩
    · simp only [Fin.val_one, Nat.cast_one, sub_self, zero_mul, add_zero, abs_le]
      exact ⟨by linarith, by linarith⟩
    · simp only [Fin.val_two, Nat.cast_ofNat, abs_le]; exact ⟨by linarith, by linarith⟩
  have hterm : ∀ s : Fin d → Fin 3, P.marginal.real (subcube s ∩ K) ≤ θ * (2 * r) ^ d := by
    intro s
    by_cases hne : (subcube s ∩ K).Nonempty
    · obtain ⟨y, hys, hyK⟩ := hne
      have hsub_y : subcube s ∩ K ⊆ Metric.closedBall y r := fun w ⟨hws, _⟩ ↦ by
        dsimp [subcube] at hys hws
        rw [Metric.mem_closedBall] at hys hws ⊢
        calc dist w y ≤ dist w (fun i ↦ c i + ((s i : ℝ) - 1) * r) +
              dist (fun i ↦ c i + ((s i : ℝ) - 1) * r) y := dist_triangle _ _ _
          _ = dist w (fun i ↦ c i + ((s i : ℝ) - 1) * r) +
              dist y (fun i ↦ c i + ((s i : ℝ) - 1) * r) := by rw [dist_comm y]
          _ ≤ r / 2 + r / 2 := add_le_add hws hys
          _ = r := by ring
      exact (measureReal_mono hsub_y).trans (hreg_vol y hyK r hr).2
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_empty]; positivity
  calc P.marginal.real (Metric.closedBall c ((3 / 2) * r) ∩ K)
      ≤ P.marginal.real (⋃ s ∈ (Finset.univ : Finset (Fin d → Fin 3)), (subcube s ∩ K)) :=
        measureReal_mono (hcov.trans (by simp)) (measure_ne_top P.marginal _)
    _ ≤ ∑ s : Fin d → Fin 3, P.marginal.real (subcube s ∩ K) :=
        measureReal_biUnion_finset_le Finset.univ _
    _ ≤ ∑ _s : Fin d → Fin 3, (θ * (2 * r) ^ d) := Finset.sum_le_sum fun s _ ↦ hterm s
    _ = 6 ^ d * θ * r ^ d := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
          Finset.prod_const, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [mul_pow, ← mul_assoc, mul_comm ((3 : ℝ) ^ d) θ, mul_assoc, ← mul_assoc ((3 : ℝ) ^ d),
          ← mul_pow]
        norm_num; ring

/-- Diagonal tube geometric decomposition (Lemma 17): for `d ≥ 1`, `lam > 0`, `θ > 1`,
`P ∈ classMon d σ ∩ classReg d τ γ lam θ`, and `r ∈ (0, 1]`, there exist
`q ≤ ⌊9 ^ d * θ * r ^ (-(d - 1))⌋₊`, closed `ℓ_∞` hypercube pairs `(S₀ j, S₁ j)` of radius `r`
centered in `superLevelSet τ P.regFun ∩ P.marginal.support` with `z₀ + 3 r • 1 ≤ z₁`,
`S₀ j ≼ S₁ j`, `S₀ j ⊆ superLevelSet (τ + lam * r ^ γ) P.regFun`, and marginal mass at least
`θ⁻¹ * r ^ d`, together with a Borel set `T ⊆ superLevelSet (τ + lam * r ^ γ) P.regFun ∩
P.marginal.support` dominated from below by `{S₁ j}` whose complement in `superLevelSet τ P.regFun`
has marginal measure at most `3 ^ (3 * d + 1) * (1 + √d) ^ (d + 1) * θ ^ 2 * r`. -/
theorem lemma_geomLemmaForPowerBound {d : ℕ} (hd : 1 ≤ d) {σ τ γ lam θ r : ℝ}
    (hlam : 0 < lam) (hθ : 1 < θ) {P : CovariateResponseLaw d}
    (hP : P ∈ classMon d σ ∩ classReg d τ γ lam θ) (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ (q : ℕ) (S₀ S₁ : Fin q → Set (Fin d → ℝ)) (T : Set (Fin d → ℝ)),
      q ≤ ⌊(9 : ℝ) ^ d * θ * r ^ (-((d : ℝ) - 1))⌋₊ ∧
      (∀ j : Fin q, ∃ z₀ ∈ superLevelSet τ P.regFun ∩ P.marginal.support,
        ∃ z₁ ∈ superLevelSet τ P.regFun ∩ P.marginal.support,
          S₀ j = Metric.closedBall z₀ r ∧ S₁ j = Metric.closedBall z₁ r ∧
          z₀ + (3 * r) • (fun _ : Fin d ↦ (1 : ℝ)) ≤ z₁) ∧
      (∀ j : Fin q, ∀ x₀ ∈ S₀ j, ∀ x₁ ∈ S₁ j, x₀ ≤ x₁) ∧
      (∀ j : Fin q, S₀ j ⊆ superLevelSet (τ + lam * r ^ γ) P.regFun) ∧
      (∀ j : Fin q, θ⁻¹ * r ^ d ≤ min (P.marginal.real (S₀ j)) (P.marginal.real (S₁ j))) ∧
      MeasurableSet T ∧
      T ⊆ superLevelSet (τ + lam * r ^ γ) P.regFun ∩ P.marginal.support ∧
      (∀ x ∈ T, ∃ j : Fin q, ∀ y ∈ S₁ j, y ≤ x) ∧
      P.marginal.real (superLevelSet τ P.regFun \ T) ≤
        3 ^ (3 * d + 1) * (1 + Real.sqrt d) ^ (d + 1) * θ ^ 2 * r := by
  classical
  have hr_pos : 0 < r := hr.1
  obtain ⟨hP_mon, hP_reg⟩ := hP
  obtain ⟨hprob, hmono, _⟩ := mem_classMon_iff.mp hP_mon
  obtain ⟨_, hreg_vol, hreg_inc⟩ := mem_classReg_iff.mp hP_reg
  let _ := (isJointProbLaw_def P).mp hprob |>.1
  let K := superLevelSet τ P.regFun ∩ P.marginal.support
  have hlam_r_pos : 0 < lam * r ^ γ := mul_pos hlam (Real.rpow_pos_of_pos hr.1 γ)
  have hsup_sub : superLevelSet (τ + lam * r ^ γ) P.regFun ⊆ superLevelSet τ P.regFun :=
    superLevelSet_antitone (by linarith) P.regFun
  by_cases hK_ne : K.Nonempty
  · obtain ⟨q₀, x_tube, hxt0, hq₀_cases, hq₀_9, ⟨B, hB_nn, hK_bdd⟩, hK_cov⟩ :=
      exists_tube_centers_cover hd hθ hP_reg hr hK_ne
    let oneVec : Fin d → ℝ := fun _ ↦ 1
    let center (u : Fin q₀) (ℓ : ℤ) : Fin d → ℝ := x_tube u + ((ℓ : ℝ) * r) • oneVec
    let slab (u : Fin q₀) (ℓ : ℤ) : Set (Fin d → ℝ) :=
      Metric.closedBall (center u ℓ) ((3 / 2) * r)
    let c₀ : Fin d := ⟨0, hd⟩
    have hS₀_bdd : ∀ u : Fin q₀, BddBelow {ℓ : ℤ | (slab u ℓ ∩ K).Nonempty} := fun u ↦ by
      refine ⟨⌊-(B / r) - 2⌋, fun ℓ ⟨x, hxs, hxK⟩ ↦ ?_⟩
      have hxc : |x c₀ - center u ℓ c₀| ≤ (3 / 2) * r := by
        dsimp [slab] at hxs
        rw [← supClosedBall_def, mem_supClosedBall_iff (by positivity)] at hxs
        exact hxs c₀
      have hcent0 : center u ℓ c₀ = (ℓ : ℝ) * r := by
        dsimp [center, c₀, oneVec]; rw [hxt0 u]; ring
      rw [hcent0] at hxc
      have hx0 : |x c₀| ≤ B := (norm_le_pi_norm x c₀).trans (hK_bdd x hxK)
      have hℓr : -(B + (3 / 2) * r) ≤ (ℓ : ℝ) * r := by
        linarith [(abs_le.mp hxc).2, (abs_le.mp hx0).1]
      have hmul : (-(B / r) - 2) * r ≤ (ℓ : ℝ) * r := by
        calc (-(B / r) - 2) * r = -B - 2 * r := by field_simp [hr_pos.ne']
          _ ≤ -(B + (3 / 2) * r) := by linarith
          _ ≤ (ℓ : ℝ) * r := hℓr
      have hℓ_ge : -(B / r) - 2 ≤ (ℓ : ℝ) := le_of_mul_le_mul_right hmul hr_pos
      have hlt_int : ⌊-(B / r) - 2⌋ < ℓ + 1 :=
        Int.cast_lt.mp ((Int.floor_le _).trans_lt (by push_cast; linarith))
      omega
    let S₀_set (u : Fin q₀) : Set ℤ := {ℓ : ℤ | (slab u ℓ ∩ K).Nonempty}
    let ℓ₀ (u : Fin q₀) : ℤ := if (S₀_set u).Nonempty then sInf (S₀_set u) else 0
    have hℓ₀_mem : ∀ u, (S₀_set u).Nonempty → ℓ₀ u ∈ S₀_set u := fun u hne₀ ↦ by
      dsimp [ℓ₀]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hne₀))]
      exact Int.csInf_mem hne₀ (hS₀_bdd u)
    have hℓ₀_le : ∀ u ℓ, ℓ ∈ S₀_set u → ℓ₀ u ≤ ℓ := fun u ℓ hℓ ↦ by
      have hne₀ : (S₀_set u).Nonempty := ⟨ℓ, hℓ⟩
      dsimp [ℓ₀]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hne₀))]
      exact csInf_le (hS₀_bdd u) hℓ
    have hupper_from_ℓ₀ : ∀ u, (S₀_set u).Nonempty → ∀ ℓ : ℤ, ℓ₀ u + 5 ≤ ℓ →
        Metric.closedBall (center u ℓ) ((5 / 2) * r) ⊆
          superLevelSet (τ + lam * r ^ γ) P.regFun := by
      intro u hne₀ ℓ hℓ y hy
      obtain ⟨z₀, hz₀_slab, hz₀_K⟩ := hℓ₀_mem u hne₀
      obtain ⟨w, hw_ball, hw_sup⟩ := hreg_inc z₀ hz₀_K r hr
      refine isUpperSet_superLevelSet_of_monotone hmono (fun i ↦ ?_) hw_sup
      dsimp [slab] at hz₀_slab
      rw [← supClosedBall_def, mem_supClosedBall_iff (by positivity)] at hz₀_slab hw_ball hy
      have hz₀_i := (abs_le.mp (hz₀_slab i)).2
      have hw_i := (abs_le.mp (hw_ball i)).2
      have hy_i := (abs_le.mp (hy i)).1
      have hℓ_real : (ℓ₀ u : ℝ) + 5 ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      dsimp [center, oneVec] at hz₀_i hy_i
      simp only [mul_one] at hz₀_i hy_i
      nlinarith
    let S₁_set (u : Fin q₀) : Set ℤ :=
      {ℓ : ℤ | (S₀_set u).Nonempty ∧ ℓ₀ u + 5 ≤ ℓ ∧ (slab u ℓ ∩ P.marginal.support).Nonempty}
    have hS₁_bdd : ∀ u, BddBelow (S₁_set u) := fun u ↦ ⟨ℓ₀ u + 5, fun _ h ↦ h.2.1⟩
    let ℓ₁ (u : Fin q₀) : ℤ := if (S₁_set u).Nonempty then sInf (S₁_set u) else 0
    have hℓ₁_mem : ∀ u, (S₁_set u).Nonempty → ℓ₁ u ∈ S₁_set u := fun u hne₁ ↦ by
      dsimp [ℓ₁]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hne₁))]
      exact Int.csInf_mem hne₁ (hS₁_bdd u)
    have hℓ₁_le : ∀ u ℓ, ℓ ∈ S₁_set u → ℓ₁ u ≤ ℓ := fun u ℓ hℓ ↦ by
      have hne₁ : (S₁_set u).Nonempty := ⟨ℓ, hℓ⟩
      dsimp [ℓ₁]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hne₁))]
      exact csInf_le (hS₁_bdd u) hℓ
    let S₂_set (u : Fin q₀) : Set ℤ :=
      {ℓ : ℤ | (S₁_set u).Nonempty ∧ ℓ₁ u + 6 ≤ ℓ ∧ (slab u ℓ ∩ P.marginal.support).Nonempty}
    have hS₂_bdd : ∀ u, BddBelow (S₂_set u) := fun u ↦ ⟨ℓ₁ u + 6, fun _ h ↦ h.2.1⟩
    let ℓ₂ (u : Fin q₀) : ℤ := if (S₂_set u).Nonempty then sInf (S₂_set u) else 0
    have hℓ₂_mem : ∀ u, (S₂_set u).Nonempty → ℓ₂ u ∈ S₂_set u := fun u hne₂ ↦ by
      dsimp [ℓ₂]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hne₂))]
      exact Int.csInf_mem hne₂ (hS₂_bdd u)
    have hℓ₂_le : ∀ u ℓ, ℓ ∈ S₂_set u → ℓ₂ u ≤ ℓ := fun u ℓ hℓ ↦ by
      have hne₂ : (S₂_set u).Nonempty := ⟨ℓ, hℓ⟩
      dsimp [ℓ₂]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hne₂))]
      exact csInf_le (hS₂_bdd u) hℓ
    let J₂ : Finset (Fin q₀) := Finset.univ.filter fun u ↦ (S₂_set u).Nonempty
    let q : ℕ := J₂.card
    let eJ : Fin q ≃ ↑J₂ := J₂.equivFin.symm
    have hball_sub_52 : ∀ (u : Fin q₀) (ℓ : ℤ) {z : Fin d → ℝ}, z ∈ slab u ℓ →
        Metric.closedBall z r ⊆ Metric.closedBall (center u ℓ) ((5 / 2) * r) := by
      intro u ℓ z hz y hy
      rw [Metric.mem_closedBall] at hz hy ⊢
      calc dist y (center u ℓ) ≤ dist y z + dist z (center u ℓ) := dist_triangle _ _ _
        _ ≤ r + (3 / 2) * r := add_le_add hy hz
        _ = (5 / 2) * r := by ring
    let z₀_fn : Fin q → (Fin d → ℝ) := fun j ↦
      ((hℓ₁_mem (eJ j).1 (hℓ₂_mem (eJ j).1 (Finset.mem_filter.mp (eJ j).2).2).1).2.2).choose
    let z₁_fn : Fin q → (Fin d → ℝ) := fun j ↦
      ((hℓ₂_mem (eJ j).1 (Finset.mem_filter.mp (eJ j).2).2).2.2).choose
    have hz₀_spec : ∀ j : Fin q,
        z₀_fn j ∈ slab (eJ j).1 (ℓ₁ (eJ j).1) ∩ P.marginal.support := fun j ↦
      ((hℓ₁_mem (eJ j).1 (hℓ₂_mem (eJ j).1 (Finset.mem_filter.mp (eJ j).2).2).1).2.2).choose_spec
    have hz₁_spec : ∀ j : Fin q,
        z₁_fn j ∈ slab (eJ j).1 (ℓ₂ (eJ j).1) ∩ P.marginal.support := fun j ↦
      ((hℓ₂_mem (eJ j).1 (Finset.mem_filter.mp (eJ j).2).2).2.2).choose_spec
    let S₀ : Fin q → Set (Fin d → ℝ) := fun j ↦ Metric.closedBall (z₀_fn j) r
    let S₁ : Fin q → Set (Fin d → ℝ) := fun j ↦ Metric.closedBall (z₁_fn j) r
    have hS₀_sup : ∀ j : Fin q, S₀ j ⊆ superLevelSet (τ + lam * r ^ γ) P.regFun := fun j ↦ by
      have h₂ := hℓ₂_mem (eJ j).1 (Finset.mem_filter.mp (eJ j).2).2
      have h₁ := hℓ₁_mem (eJ j).1 h₂.1
      exact (hball_sub_52 _ _ (hz₀_spec j).1).trans (hupper_from_ℓ₀ _ h₁.1 _ h₁.2.1)
    have hS₁_sup : ∀ j : Fin q, S₁ j ⊆ superLevelSet (τ + lam * r ^ γ) P.regFun := fun j ↦ by
      have h₂ := hℓ₂_mem (eJ j).1 (Finset.mem_filter.mp (eJ j).2).2
      have h₁ := hℓ₁_mem (eJ j).1 h₂.1
      have h01 := h₁.2.1; have h12 := h₂.2.1
      exact (hball_sub_52 _ _ (hz₁_spec j).1).trans
        (hupper_from_ℓ₀ _ h₁.1 _ (by omega : ℓ₀ (eJ j).1 + 5 ≤ ℓ₂ (eJ j).1))
    have hz₀_K : ∀ j : Fin q, z₀_fn j ∈ K := fun j ↦
      ⟨hsup_sub (hS₀_sup j (Metric.mem_closedBall_self hr_pos.le)), (hz₀_spec j).2⟩
    have hz₁_K : ∀ j : Fin q, z₁_fn j ∈ K := fun j ↦
      ⟨hsup_sub (hS₁_sup j (Metric.mem_closedBall_self hr_pos.le)), (hz₁_spec j).2⟩
    have hz_gap : ∀ j : Fin q, z₀_fn j + (3 * r) • oneVec ≤ z₁_fn j := fun j i ↦ by
      have h₂ := hℓ₂_mem (eJ j).1 (Finset.mem_filter.mp (eJ j).2).2
      have hz0 := (hz₀_spec j).1
      have hz1 := (hz₁_spec j).1
      dsimp [slab] at hz0 hz1
      rw [← supClosedBall_def, mem_supClosedBall_iff (by positivity)] at hz0 hz1
      have h0i := (abs_le.mp (hz0 i)).2
      have h1i := (abs_le.mp (hz1 i)).1
      have hℓ_step : (ℓ₁ (eJ j).1 : ℝ) + 6 ≤ (ℓ₂ (eJ j).1 : ℝ) := by exact_mod_cast h₂.2.1
      dsimp [center, oneVec] at h0i h1i ⊢
      simp only [mul_one] at h0i h1i ⊢
      nlinarith
    have hS₀_le_S₁ : ∀ j : Fin q, ∀ x₀ ∈ S₀ j, ∀ x₁ ∈ S₁ j, x₀ ≤ x₁ := fun j x₀ hx₀ x₁ hx₁ i ↦ by
      dsimp [S₀, S₁] at hx₀ hx₁
      rw [← supClosedBall_def, mem_supClosedBall_iff hr_pos.le] at hx₀ hx₁
      have h0 := (abs_le.mp (hx₀ i)).2
      have h1 := (abs_le.mp (hx₁ i)).1
      have hg := hz_gap j i
      simp only [Pi.add_apply, Pi.smul_apply, oneVec, smul_eq_mul, mul_one] at hg
      linarith
    let T : Set (Fin d → ℝ) :=
      (⋃ j : Fin q, ⋃ ℓ : ℤ, ⋃ (_ : ℓ₂ (eJ j).1 + 5 ≤ ℓ), slab (eJ j).1 ℓ) ∩ P.marginal.support
    have hT_meas : MeasurableSet T :=
      (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iUnion fun _ ↦ Metric.isClosed_closedBall.measurableSet).inter
        Measure.isClosed_support.measurableSet
    have hT_sub : T ⊆ superLevelSet (τ + lam * r ^ γ) P.regFun ∩ P.marginal.support := by
      rintro x ⟨hxU, hxS⟩
      obtain ⟨j, ℓ, hℓ, hxslab⟩ := by simpa only [Set.mem_iUnion] using hxU
      have h₂ := hℓ₂_mem (eJ j).1 (Finset.mem_filter.mp (eJ j).2).2
      have h₁ := hℓ₁_mem (eJ j).1 h₂.1
      have h01 := h₁.2.1; have h12 := h₂.2.1
      have hsub52 : slab (eJ j).1 ℓ ⊆ Metric.closedBall (center (eJ j).1 ℓ) ((5 / 2) * r) :=
        Metric.closedBall_subset_closedBall (by linarith)
      exact ⟨hupper_from_ℓ₀ (eJ j).1 h₁.1 ℓ (by omega) (hsub52 hxslab), hxS⟩
    have hT_dom : ∀ x ∈ T, ∃ j : Fin q, ∀ y ∈ S₁ j, y ≤ x := by
      rintro x ⟨hxU, _⟩
      obtain ⟨j, ℓ, hℓ, hxslab⟩ := by simpa only [Set.mem_iUnion] using hxU
      refine ⟨j, fun y hy i ↦ ?_⟩
      have hz1 := (hz₁_spec j).1
      dsimp [S₁] at hy
      dsimp [slab] at hz1 hxslab
      rw [← supClosedBall_def, mem_supClosedBall_iff hr_pos.le] at hy
      rw [← supClosedBall_def, mem_supClosedBall_iff (by positivity)] at hz1 hxslab
      have hy_i := (abs_le.mp (hy i)).2
      have hz1_i := (abs_le.mp (hz1 i)).2
      have hx_i := (abs_le.mp (hxslab i)).1
      have hℓ_real : (ℓ₂ (eJ j).1 : ℝ) + 5 ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      dsimp [center, oneVec] at hz1_i hx_i
      simp only [mul_one] at hz1_i hx_i
      nlinarith
    have hq_le : q ≤ ⌊(9 : ℝ) ^ d * θ * r ^ (-((d : ℝ) - 1))⌋₊ := by
      have hJ_le : J₂.card ≤ q₀ := (Finset.card_le_univ J₂).trans_eq (Fintype.card_fin q₀)
      exact hJ_le.trans (Nat.le_floor hq₀_9)
    refine ⟨q, S₀, S₁, T, hq_le,
      fun j ↦ ⟨z₀_fn j, hz₀_K j, z₁_fn j, hz₁_K j, rfl, rfl, hz_gap j⟩,
      hS₀_le_S₁, hS₀_sup,
      fun j ↦ le_min (hreg_vol (z₀_fn j) (hz₀_K j) r hr).1
        (hreg_vol (z₁_fn j) (hz₁_K j) r hr).1,
      hT_meas, hT_sub, hT_dom, ?_⟩
    let badSlabs (u : Fin q₀) : Finset ℤ :=
      Finset.Ico (ℓ₀ u) (ℓ₀ u + 5) ∪ Finset.Ico (ℓ₁ u) (ℓ₁ u + 6) ∪ Finset.Ico (ℓ₂ u) (ℓ₂ u + 5)
    have hbad_card : ∀ u : Fin q₀, (badSlabs u).card ≤ 16 := fun u ↦ by
      calc (badSlabs u).card
          ≤ (Finset.Ico (ℓ₀ u) (ℓ₀ u + 5) ∪ Finset.Ico (ℓ₁ u) (ℓ₁ u + 6)).card +
              (Finset.Ico (ℓ₂ u) (ℓ₂ u + 5)).card := Finset.card_union_le _ _
        _ ≤ (Finset.Ico (ℓ₀ u) (ℓ₀ u + 5)).card + (Finset.Ico (ℓ₁ u) (ℓ₁ u + 6)).card +
              (Finset.Ico (ℓ₂ u) (ℓ₂ u + 5)).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 5 + 6 + 5 := by simp [Int.card_Ico]
        _ = 16 := by norm_num
    have hKT_cov : K \ T ⊆ ⋃ u : Fin q₀, ⋃ ℓ ∈ badSlabs u, (slab u ℓ ∩ K) := by
      rintro x ⟨hxK, hxnotT⟩
      obtain ⟨u, ℓ, hxslab⟩ := hK_cov x hxK
      have hℓ_S₀ : ℓ ∈ S₀_set u := ⟨x, hxslab, hxK⟩
      have hne₀ : (S₀_set u).Nonempty := ⟨ℓ, hℓ_S₀⟩
      have h0_le : ℓ₀ u ≤ ℓ := hℓ₀_le u ℓ hℓ_S₀
      refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion₂.mpr ⟨ℓ, ?_, hxslab, hxK⟩⟩
      by_cases hlt0 : ℓ < ℓ₀ u + 5
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨h0_le, hlt0⟩))
      · have hℓ_S₁ : ℓ ∈ S₁_set u := ⟨hne₀, not_lt.mp hlt0, ⟨x, hxslab, hxK.2⟩⟩
        have hne₁ : (S₁_set u).Nonempty := ⟨ℓ, hℓ_S₁⟩
        have h1_le : ℓ₁ u ≤ ℓ := hℓ₁_le u ℓ hℓ_S₁
        by_cases hlt1 : ℓ < ℓ₁ u + 6
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨h1_le, hlt1⟩))
        · have hℓ_S₂ : ℓ ∈ S₂_set u := ⟨hne₁, not_lt.mp hlt1, ⟨x, hxslab, hxK.2⟩⟩
          have huJ : u ∈ J₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨ℓ, hℓ_S₂⟩⟩
          have h2_le : ℓ₂ u ≤ ℓ := hℓ₂_le u ℓ hℓ_S₂
          by_cases hlt2 : ℓ < ℓ₂ u + 5
          · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨h2_le, hlt2⟩)
          · exfalso
            apply hxnotT
            refine ⟨?_, hxK.2⟩
            let j_u : Fin q := eJ.symm ⟨u, huJ⟩
            have heJ_eq : (eJ j_u).1 = u := by simp [j_u]
            refine Set.mem_iUnion.mpr ⟨j_u, Set.mem_iUnion.mpr ⟨ℓ, Set.mem_iUnion.mpr ?_⟩⟩
            rw [heJ_eq]
            exact ⟨not_lt.mp hlt2, hxslab⟩
    have hdiff_eq : P.marginal.real (superLevelSet τ P.regFun \ T) = P.marginal.real (K \ T) := by
      have hsub : (superLevelSet τ P.regFun \ T) \ (K \ T) ⊆ (P.marginal.support)ᶜ := by
        intro x ⟨⟨hx1, hx2⟩, hnot⟩ hxS
        exact hnot ⟨⟨hx1, hxS⟩, hx2⟩
      have hnull : P.marginal ((superLevelSet τ P.regFun \ T) \ (K \ T)) = 0 :=
        measure_mono_null hsub P.marginal.measure_compl_support
      have hKT_sub : K \ T ⊆ superLevelSet τ P.regFun \ T :=
        fun x ⟨hxK, hxT⟩ ↦ ⟨hxK.1, hxT⟩
      have hKT_meas : MeasurableSet (K \ T) :=
        ((measurableSet_superLevelSet_regFun P τ).inter
          Measure.isClosed_support.measurableSet).diff hT_meas
      have heq_m : P.marginal (superLevelSet τ P.regFun \ T) = P.marginal (K \ T) := by
        calc P.marginal (superLevelSet τ P.regFun \ T)
            = P.marginal ((superLevelSet τ P.regFun \ T) ∩ (K \ T)) +
                P.marginal ((superLevelSet τ P.regFun \ T) \ (K \ T)) :=
              (measure_inter_add_sdiff _ hKT_meas).symm
          _ = P.marginal (K \ T) := by
              rw [Set.inter_eq_right.mpr hKT_sub, hnull, add_zero]
      simp only [Measure.real, heq_m]
    have hKT_le : P.marginal.real (K \ T) ≤ (q₀ : ℝ) * (16 * (6 ^ d * θ * r ^ d)) := by
      calc P.marginal.real (K \ T)
          ≤ P.marginal.real
              (⋃ u ∈ (Finset.univ : Finset (Fin q₀)), ⋃ ℓ ∈ badSlabs u, (slab u ℓ ∩ K)) :=
            measureReal_mono (hKT_cov.trans (by simp)) (measure_ne_top P.marginal _)
        _ ≤ ∑ u : Fin q₀, P.marginal.real (⋃ ℓ ∈ badSlabs u, (slab u ℓ ∩ K)) :=
            measureReal_biUnion_finset_le Finset.univ _
        _ ≤ ∑ u : Fin q₀, ∑ ℓ ∈ badSlabs u, P.marginal.real (slab u ℓ ∩ K) :=
            Finset.sum_le_sum fun u _ ↦ measureReal_biUnion_finset_le (badSlabs u) _
        _ ≤ ∑ u : Fin q₀, ∑ _ℓ ∈ badSlabs u, (6 ^ d * θ * r ^ d) :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun ℓ _ ↦
              measureReal_slab_inter_le hθ hP_reg hr (center u ℓ)
        _ ≤ ∑ _u : Fin q₀, (16 * (6 ^ d * θ * r ^ d)) := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card u) (by positivity)
        _ = (q₀ : ℝ) * (16 * (6 ^ d * θ * r ^ d)) := by simp
    rw [hdiff_eq]
    refine hKT_le.trans ?_
    rcases hq₀_cases with ⟨rfl, rfl⟩ | ⟨hd2, hq₀_le⟩
    · simp only [Nat.cast_one, Real.sqrt_one, pow_one]
      norm_num
      have hθr : θ * r ≤ θ ^ 2 * r := mul_le_mul_of_nonneg_right (by nlinarith) hr_pos.le
      nlinarith
    · have hr_pow_cancel : r ^ (-((d : ℝ) - 1)) * r ^ d = r := by
        rw [← Real.rpow_natCast r d, ← Real.rpow_add hr_pos]
        ring_nf
        exact Real.rpow_one r
      have hlhs : (q₀ : ℝ) * (16 * (6 ^ d * θ * r ^ d)) ≤ 8 * 48 ^ d * θ ^ 2 * r := by
        have h86 : (8 : ℝ) ^ d * 6 ^ d = 48 ^ d := by rw [← mul_pow]; norm_num
        calc (q₀ : ℝ) * (16 * (6 ^ d * θ * r ^ d))
            ≤ (4 * 8 ^ (d - 1) * θ * r ^ (-((d : ℝ) - 1))) * (16 * (6 ^ d * θ * r ^ d)) :=
              mul_le_mul_of_nonneg_right hq₀_le (by positivity)
          _ = (8 * (8 ^ (d - 1) * 8) * 6 ^ d) * θ ^ 2 *
                (r ^ (-((d : ℝ) - 1)) * r ^ d) := by ring
          _ = 8 * 8 ^ d * 6 ^ d * θ ^ 2 * r := by
              rw [← pow_succ 8 (d - 1), Nat.sub_add_cancel hd, hr_pow_cancel]
          _ = 8 * 48 ^ d * θ ^ 2 * r := by linear_combination θ ^ 2 * r * 8 * h86
      refine hlhs.trans ?_
      have hsqrt_ge : (7 / 5 : ℝ) ≤ Real.sqrt (d : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
        refine Real.sqrt_le_sqrt ?_
        have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        linarith
      have h1sqrt : (12 / 5 : ℝ) ≤ 1 + Real.sqrt (d : ℝ) := by linarith
      have hcoef : 8 * (48 : ℝ) ^ d ≤ 3 ^ (3 * d + 1) * (1 + Real.sqrt (d : ℝ)) ^ (d + 1) := by
        have hstep : 8 * (48 : ℝ) ^ d ≤ 3 ^ (3 * d + 1) * (12 / 5 : ℝ) ^ (d + 1) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd2
          have hbase : (48 : ℝ) ≤ 27 * (12 / 5 : ℝ) := by norm_num
          have hpow_k : (48 : ℝ) ^ k ≤ (27 * (12 / 5 : ℝ)) ^ k :=
            pow_le_pow_left₀ (by norm_num) hbase k
          have h2 : 8 * (48 : ℝ) ^ 2 ≤ 3 ^ 7 * (12 / 5 : ℝ) ^ 3 := by norm_num
          calc 8 * (48 : ℝ) ^ (2 + k)
              = (8 * (48 : ℝ) ^ 2) * (48 : ℝ) ^ k := by ring
            _ ≤ (3 ^ 7 * (12 / 5 : ℝ) ^ 3) * (27 * (12 / 5 : ℝ)) ^ k :=
                mul_le_mul h2 hpow_k (by positivity) (by positivity)
            _ = 3 ^ (3 * (2 + k) + 1) * (12 / 5 : ℝ) ^ (2 + k + 1) := by
                rw [mul_pow, show (27 : ℝ) = 3 ^ 3 by norm_num, ← pow_mul]
                ring
        exact hstep.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num) h1sqrt (d + 1)) (by positivity))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (sq_nonneg θ)) hr_pos.le
  · refine ⟨0, Fin.elim0, Fin.elim0, ∅, Nat.zero_le _, fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
      MeasurableSet.empty, Set.empty_subset _, fun _ hx ↦ False.elim hx, ?_⟩
    rw [Set.sdiff_empty]
    have hsub : superLevelSet τ P.regFun ⊆ (P.marginal.support)ᶜ := fun x hx hxS ↦
      hK_ne ⟨x, hx, hxS⟩
    have hnull : P.marginal (superLevelSet τ P.regFun) = 0 :=
      measure_mono_null hsub P.marginal.measure_compl_support
    rw [Measure.real, hnull, ENNReal.toReal_zero]
    positivity

/-! ### Section 5: Containment of `classReg` Inside `classMar` (Proposition 10) -/

/-- Multivariate regularity implies the univariate margin condition up to a dimension-and-density
constant: for `d ≥ 1`, `γ > 0`, `lam > 0`, and `θ > 1`, there exists `C ≥ 1` depending only on
`(d, θ)` with `classMon d σ ∩ classReg d τ γ lam θ ⊆ classMon d σ ∩ classMar d τ γ (lam / C ^ γ)`.
-/
theorem prop_containment {d : ℕ} (hd : 1 ≤ d) (σ τ : ℝ) {γ lam θ : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hθ : 1 < θ) :
    ∃ C : ℝ, 1 ≤ C ∧
      classMon d σ ∩ classReg d τ γ lam θ ⊆
        classMon d σ ∩ classMar d τ γ (lam / C ^ γ) := by
  let C : ℝ := 2 * 3 ^ (3 * d + 1) * (1 + Real.sqrt d) ^ (d + 1) * θ ^ 2
  have hC_ge2 : 2 ≤ C := by
    dsimp [C]
    have h3 : (1 : ℝ) ≤ 3 ^ (3 * d + 1) := one_le_pow₀ (by norm_num)
    have hsq : (1 : ℝ) ≤ (1 + Real.sqrt d) ^ (d + 1) :=
      one_le_pow₀ (by linarith [Real.sqrt_nonneg (d : ℝ)])
    have hθ2 : (1 : ℝ) ≤ θ ^ 2 := one_le_pow₀ hθ.le
    nlinarith [mul_le_mul h3 hsq zero_le_one (by positivity)]
  refine ⟨C, by linarith, fun P hP ↦ ⟨hP.1, ?_⟩⟩
  obtain ⟨hprob, _, _⟩ := mem_classMon_iff.mp hP.1
  refine mem_classMar_iff.mpr ⟨hprob, fun ξ hξ ↦ ?_⟩
  have hC_pos : 0 < C := by linarith
  let r : ℝ := 2 * ξ / C
  have hr_pos : 0 < r := div_pos (by linarith [hξ.1]) hC_pos
  have hr_mem : r ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨hr_pos, (div_le_one hC_pos).mpr (by linarith [hξ.2, hC_ge2])⟩
  obtain ⟨_, _, _, T, _, _, _, _, _, _, hT_sub, _, hT_bound⟩ :=
    lemma_geomLemmaForPowerBound hd hlam hθ hP hr_mem
  have hpre_sub : P.regFun ⁻¹' Set.Icc τ (τ + (lam / C ^ γ) * ξ ^ γ) ⊆
      superLevelSet τ P.regFun \ T := by
    intro x hx
    rw [Set.mem_preimage, Set.mem_Icc] at hx
    refine ⟨mem_superLevelSet_iff.mpr hx.1, fun hxT ↦ ?_⟩
    have hx_hi : τ + lam * r ^ γ ≤ P.regFun x := mem_superLevelSet_iff.mp (hT_sub hxT).1
    have hr_half : ξ / C = r / 2 := by dsimp [r]; ring
    have hlt_rpow : (ξ / C) ^ γ < r ^ γ := by
      rw [hr_half]
      exact Real.rpow_lt_rpow (by positivity) (by linarith) hγ
    have heq_div : (lam / C ^ γ) * ξ ^ γ = lam * (ξ / C) ^ γ := by
      rw [Real.div_rpow hξ.1.le hC_pos.le]; ring
    rw [heq_div] at hx
    have hmul_lt : lam * (ξ / C) ^ γ < lam * r ^ γ := mul_lt_mul_of_pos_left hlt_rpow hlam
    linarith
  let _ := (isJointProbLaw_def P).mp hprob |>.1
  calc P.marginal.real (P.regFun ⁻¹' Set.Icc τ (τ + (lam / C ^ γ) * ξ ^ γ))
      ≤ P.marginal.real (superLevelSet τ P.regFun \ T) :=
        measureReal_mono hpre_sub (measure_ne_top P.marginal _)
    _ ≤ 3 ^ (3 * d + 1) * (1 + Real.sqrt d) ^ (d + 1) * θ ^ 2 * r := hT_bound
    _ = ξ := by dsimp [r, C]; field_simp [hC_pos.ne']

end

end Papers.arxiv_2305_04852
