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

public import Papers.arxiv_2305_04852.GaussianInference

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.MeanInequalities

/-!
# Bounded-Response and Classification Inference for Isotonic Subgroup Selection

This module formalizes Section 4.2.2 and the corresponding proofs in Appendix A.4 of Müller, Reeve,
Cannings, and Samworth (`arXiv:2305.04852v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04852».classBdd`, `Papers.«arxiv-2305.04852».classBddUpp`,
  `Papers.«arxiv-2305.04852».classBddUpp_subset_classUpp_half`,
  `Papers.«arxiv-2305.04852».classBdd_subset_classMon_half`:
  bounded-response classes on `ℝ^d × [0, 1]` and their `(1/2)`-sub-Gaussian Hoeffding inclusions.
* `Papers.«arxiv-2305.04852».incompleteBeta`, `Papers.«arxiv-2305.04852».checkSum`,
  `Papers.«arxiv-2305.04852».pCheckGen`, `Papers.«arxiv-2305.04852».pCheckGenLiteralN`,
  `Papers.«arxiv-2305.04852».pCheck`, `Papers.«arxiv-2305.04852».pCheckLiteralN`,
  `Papers.«arxiv-2305.04852».pCheckGen_unif_eq_pCheck`,
  `Papers.«arxiv-2305.04852».pCheckGen_le_pCheckGenLiteralN`,
  `Papers.«arxiv-2305.04852».pCheck_le_pCheckLiteralN`:
  generalized mixture and incomplete-beta local `p`-values in both the martingale
  (`k - \check{S}_k`) and literal display (`n - \check{S}_k`) exponent forms, uniform-mixture
  recovery, and pointwise dominance.
* `Papers.«arxiv-2305.04852».not_validLocalPValClassificationGeneralisation_unbounded_measure`:
  counterexample showing that conditional super-uniformity fails when the mixing measure `ν` on
  `[τ, 1]` is not normalized by `ν ([τ, 1]) ≤ 1`.
* `Papers.«arxiv-2305.04852».condSampleMeasure_pCheckGen_le_le`,
  `Papers.«arxiv-2305.04852».condSampleMeasure_pCheckGenLiteralN_le_le`,
  `Papers.«arxiv-2305.04852».condSampleMeasure_pCheck_le_le`,
  `Papers.«arxiv-2305.04852».condSampleMeasure_pCheckLiteralN_le_le`,
  `Papers.«arxiv-2305.04852».issCheckSelectionSet`,
  `Papers.«arxiv-2305.04852».issCheckSelectionSet_mem_typeIControlSets_classBddUpp`,
  `Papers.«arxiv-2305.04852».issCheckSelectionSet_mem_typeIControlSets_classBdd`:
  repaired conditional super-uniformity under `τ ∈ [0, 1)` and `ν ([τ, 1]) ≤ 1` and subgroup Type I
  error control over `classBddUpp` and `classBdd`.

## Source correspondence

* Section 4.2.2 & Appendix A.4 (`ISS.tex` lines 802–816, 2028–2058): `classBdd`, `classBddUpp`,
  `\label{defn:pValue_binary}` (`pCheck`, `pCheckLiteralN`),
  `\label{lemma:validLocalPValClassification}` (`condSampleMeasure_pCheck_le_le`,
  `condSampleMeasure_pCheck_le_le_of_mem_classBdd`),
  `\label{defn:pValue_binary_generalised}` (`pCheckGen`, `pCheckGenLiteralN`),
  `\label{lemma:validLocalPValClassificationGeneralisation}`
  (`condSampleMeasure_pCheckGen_le_le`), and `issCheckSelectionSet`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_04852

noncomputable section

/-! ### Section 1: Bounded-Response Classes & Hoeffding Inclusions -/

/-- Distributional class `\mathcal{P}_{\mathrm{Bdd}, d}` of `[0, 1]`-bounded responses with
monotone regression function. -/
def classBdd (d : ℕ) : Set (CovariateResponseLaw d) :=
  {P | IsJointProbLaw P ∧ Monotone P.regFun ∧
    ∀ x : Fin d → ℝ, ∀ᵐ y ∂(P.cond x), y ∈ Set.Icc (0 : ℝ) 1}

lemma classBdd_def (d : ℕ) :
    classBdd d = {P | IsJointProbLaw P ∧ Monotone P.regFun ∧
      ∀ x : Fin d → ℝ, ∀ᵐ y ∂(P.cond x), y ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp]
lemma mem_classBdd_iff {d : ℕ} {P : CovariateResponseLaw d} :
    P ∈ classBdd d ↔ IsJointProbLaw P ∧ Monotone P.regFun ∧
      ∀ x : Fin d → ℝ, ∀ᵐ y ∂(P.cond x), y ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Distributional class `\mathcal{P}_{\mathrm{BddUpp}, d}(\tau)` of `[0, 1]`-bounded responses
whose `τ`-superlevel set is an upper set. -/
def classBddUpp (d : ℕ) (τ : ℝ) : Set (CovariateResponseLaw d) :=
  {P | IsJointProbLaw P ∧ IsUpperSet (superLevelSet τ P.regFun) ∧
    ∀ x : Fin d → ℝ, ∀ᵐ y ∂(P.cond x), y ∈ Set.Icc (0 : ℝ) 1}

lemma classBddUpp_def (d : ℕ) (τ : ℝ) :
    classBddUpp d τ = {P | IsJointProbLaw P ∧ IsUpperSet (superLevelSet τ P.regFun) ∧
      ∀ x : Fin d → ℝ, ∀ᵐ y ∂(P.cond x), y ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp]
lemma mem_classBddUpp_iff {d : ℕ} {τ : ℝ} {P : CovariateResponseLaw d} :
    P ∈ classBddUpp d τ ↔ IsJointProbLaw P ∧ IsUpperSet (superLevelSet τ P.regFun) ∧
      ∀ x : Fin d → ℝ, ∀ᵐ y ∂(P.cond x), y ∈ Set.Icc (0 : ℝ) 1 := by rfl

lemma classBdd_subset_classBddUpp (d : ℕ) (τ : ℝ) :
    classBdd d ⊆ classBddUpp d τ := fun _ ⟨h1, h2, h3⟩ ↦
  ⟨h1, monotone_iff_forall_isUpperSet_superLevelSet.mp h2 τ, h3⟩

lemma hasSubgaussianMGF_half_of_ae_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) :
    HasSubgaussianMGF (fun y : ℝ ↦ y - ∫ u, u ∂μ) ⟨(1 / 2 : ℝ) ^ 2, sq_nonneg (1 / 2)⟩ μ := by
  have hhoeff := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ)
    measurable_id.aemeasurable h
  have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = ⟨(1 / 2 : ℝ) ^ 2, sq_nonneg (1 / 2)⟩ := by
    apply Subtype.ext
    change (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) ^ 2
    simp
  change HasSubgaussianMGF (fun ω : ℝ ↦ id ω - ∫ x, id x ∂μ) _ μ
  rw [← hc]
  exact hhoeff

/-- Hoeffding inclusion `\mathcal{P}_{\mathrm{BddUpp}, d}(\tau) \subseteq
\mathcal{P}_{\mathrm{Upp}, d}(\tau, 1/2)`. -/
theorem classBddUpp_subset_classUpp_half (d : ℕ) (τ : ℝ) :
    classBddUpp d τ ⊆ classUpp d τ (1 / 2) := fun P ⟨hP, hupp, hbdd⟩ ↦
  mem_classUpp_iff.mpr ⟨hP, hupp, fun x ↦ by
    let _ := hP.isProbabilityMeasure_cond x
    simp_rw [CovariateResponseLaw.regFun_def]
    exact hasSubgaussianMGF_half_of_ae_mem_Icc (hbdd x)⟩

/-- Hoeffding inclusion `\mathcal{P}_{\mathrm{Bdd}, d} \subseteq
\mathcal{P}_{\mathrm{Mon}, d}(1/2)`. -/
theorem classBdd_subset_classMon_half (d : ℕ) :
    classBdd d ⊆ classMon d (1 / 2) := fun P ⟨hP, hmon, hbdd⟩ ↦
  mem_classMon_iff.mpr ⟨hP, hmon, fun x ↦ by
    let _ := hP.isProbabilityMeasure_cond x
    simp_rw [CovariateResponseLaw.regFun_def]
    exact hasSubgaussianMGF_half_of_ae_mem_Icc (hbdd x)⟩

/-! ### Section 2: Incomplete Beta & Mixture Binomial `p`-Values -/

/-- Incomplete beta function `\mathrm{B}(z; a, b) = \int_0^z t^{a - 1} (1 - t)^{b - 1}\, dt`. -/
def incompleteBeta (z a b : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..z, t ^ (a - 1) * (1 - t) ^ (b - 1)

lemma incompleteBeta_def (z a b : ℝ) :
    incompleteBeta z a b = ∫ t in (0 : ℝ)..z, t ^ (a - 1) * (1 - t) ^ (b - 1) := by rfl

/-- Prefix concomitant response sum `\check{S}_k(x, \mathcal{D}) = \sum_{j=1}^k Y_{(j)}(x)`. -/
def checkSum {d n : ℕ} (x : Fin d → ℝ) (𝒟 : Sample d n) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, concomitantResponse x 𝒟 j

lemma checkSum_def {d n : ℕ} (x : Fin d → ℝ) (𝒟 : Sample d n) (k : ℕ) :
    checkSum x 𝒟 k = ∑ j ∈ Finset.range k, concomitantResponse x 𝒟 j := by rfl

/-- Step-`k` generalized binomial-mixture `p`-value term (`k - \check{S}_k` martingale form),
returning `1` when the mixture denominator is nonpositive. -/
def pCheckGenTerm {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (ν : Measure ℝ) (𝒟 : Sample d n)
    (k : ℕ) : ℝ :=
  let s := checkSum x 𝒟 k
  let num := τ ^ s * (1 - τ) ^ ((k : ℝ) - s)
  let den := ∫ t in Set.Icc τ 1, t ^ s * (1 - t) ^ ((k : ℝ) - s) ∂ν
  if den ≤ 0 then 1 else num / den

lemma pCheckGenTerm_def {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (ν : Measure ℝ) (𝒟 : Sample d n)
    (k : ℕ) :
    pCheckGenTerm x τ ν 𝒟 k =
      let s := checkSum x 𝒟 k
      let num := τ ^ s * (1 - τ) ^ ((k : ℝ) - s)
      let den := ∫ t in Set.Icc τ 1, t ^ s * (1 - t) ^ ((k : ℝ) - s) ∂ν
      if den ≤ 0 then 1 else num / den := by rfl

/-- Generalized mixture local `p`-value `\check{p}_{\tau, \nu}(x, \mathcal{D})` (`k - \check{S}_k`
martingale form). -/
def pCheckGen {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (ν : Measure ℝ) (𝒟 : Sample d n) : ℝ :=
  if h0 : lowerCount x (sampleCovariates 𝒟) = 0 then 1
  else ((Finset.Icc 1 (lowerCount x (sampleCovariates 𝒟))).inf'
    (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr h0))
    (fun k ↦ pCheckGenTerm x τ ν 𝒟 k)) ⊓ 1

lemma pCheckGen_def {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (ν : Measure ℝ) (𝒟 : Sample d n) :
    pCheckGen x τ ν 𝒟 =
      if h0 : lowerCount x (sampleCovariates 𝒟) = 0 then 1
      else ((Finset.Icc 1 (lowerCount x (sampleCovariates 𝒟))).inf'
        (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr h0))
        (fun k ↦ pCheckGenTerm x τ ν 𝒟 k)) ⊓ 1 := by rfl

/-- Literal-`n` exponent variant of `\check{p}_{\tau, \nu}` writing `n - \check{S}_k` in place of
`k - \check{S}_k`. -/
def pCheckGenLiteralN {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (ν : Measure ℝ) (𝒟 : Sample d n) : ℝ :=
  if h0 : lowerCount x (sampleCovariates 𝒟) = 0 then 1
  else ((Finset.Icc 1 (lowerCount x (sampleCovariates 𝒟))).inf'
    (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr h0))
    (fun k ↦
      let s := checkSum x 𝒟 k
      let num := τ ^ s * (1 - τ) ^ ((n : ℝ) - s)
      let den := ∫ t in Set.Icc τ 1, t ^ s * (1 - t) ^ ((n : ℝ) - s) ∂ν
      if den ≤ 0 then 1 else num / den)) ⊓ 1

lemma pCheckGenLiteralN_def {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (ν : Measure ℝ)
    (𝒟 : Sample d n) :
    pCheckGenLiteralN x τ ν 𝒟 =
      if h0 : lowerCount x (sampleCovariates 𝒟) = 0 then 1
      else ((Finset.Icc 1 (lowerCount x (sampleCovariates 𝒟))).inf'
        (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr h0))
        (fun k ↦
          let s := checkSum x 𝒟 k
          let num := τ ^ s * (1 - τ) ^ ((n : ℝ) - s)
          let den := ∫ t in Set.Icc τ 1, t ^ s * (1 - t) ^ ((n : ℝ) - s) ∂ν
          if den ≤ 0 then 1 else num / den)) ⊓ 1 := by rfl

/-- Incomplete-beta local `p`-value `\check{p}_\tau(x, \mathcal{D})` (`k - \check{S}_k` martingale
form). -/
def pCheck {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (𝒟 : Sample d n) : ℝ :=
  if h0 : lowerCount x (sampleCovariates 𝒟) = 0 then 1
  else ((Finset.Icc 1 (lowerCount x (sampleCovariates 𝒟))).inf'
    (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr h0))
    (fun k ↦
      let s := checkSum x 𝒟 k
      let num := τ ^ s * (1 - τ) ^ ((k : ℝ) - s + 1)
      let den := incompleteBeta (1 - τ) ((k : ℝ) - s + 1) (s + 1)
      if den ≤ 0 then 1 else num / den)) ⊓ 1

lemma pCheck_def {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (𝒟 : Sample d n) :
    pCheck x τ 𝒟 =
      if h0 : lowerCount x (sampleCovariates 𝒟) = 0 then 1
      else ((Finset.Icc 1 (lowerCount x (sampleCovariates 𝒟))).inf'
        (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr h0))
        (fun k ↦
          let s := checkSum x 𝒟 k
          let num := τ ^ s * (1 - τ) ^ ((k : ℝ) - s + 1)
          let den := incompleteBeta (1 - τ) ((k : ℝ) - s + 1) (s + 1)
          if den ≤ 0 then 1 else num / den)) ⊓ 1 := by rfl

/-- Literal-`n` exponent variant of `\check{p}_\tau` writing `n - \check{S}_k` in place of
`k - \check{S}_k`. -/
def pCheckLiteralN {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (𝒟 : Sample d n) : ℝ :=
  if h0 : lowerCount x (sampleCovariates 𝒟) = 0 then 1
  else ((Finset.Icc 1 (lowerCount x (sampleCovariates 𝒟))).inf'
    (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr h0))
    (fun k ↦
      let s := checkSum x 𝒟 k
      let num := τ ^ s * (1 - τ) ^ ((n : ℝ) - s + 1)
      let den := incompleteBeta (1 - τ) ((n : ℝ) - s + 1) (s + 1)
      if den ≤ 0 then 1 else num / den)) ⊓ 1

lemma pCheckLiteralN_def {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (𝒟 : Sample d n) :
    pCheckLiteralN x τ 𝒟 =
      if h0 : lowerCount x (sampleCovariates 𝒟) = 0 then 1
      else ((Finset.Icc 1 (lowerCount x (sampleCovariates 𝒟))).inf'
        (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr h0))
        (fun k ↦
          let s := checkSum x 𝒟 k
          let num := τ ^ s * (1 - τ) ^ ((n : ℝ) - s + 1)
          let den := incompleteBeta (1 - τ) ((n : ℝ) - s + 1) (s + 1)
          if den ≤ 0 then 1 else num / den)) ⊓ 1 := by rfl

private lemma measurable_setIntegral_beta_like (τ c : ℝ) (ν : Measure ℝ)
    [SFinite (ν.restrict (Set.Icc τ 1))] :
    Measurable fun s : ℝ ↦ ∫ t in Set.Icc τ 1, t ^ s * (1 - t) ^ (c - s) ∂ν := by
  have hjoint : Measurable fun p : ℝ × ℝ ↦ p.2 ^ p.1 * (1 - p.2) ^ (c - p.1) :=
    (measurable_snd.pow measurable_fst).mul
      ((measurable_const.sub measurable_snd).pow (measurable_const.sub measurable_fst))
  exact (StronglyMeasurable.integral_prod_right' hjoint.stronglyMeasurable).measurable

private lemma measurable_incompleteBeta_param (z c : ℝ) :
    Measurable fun s : ℝ ↦ incompleteBeta z (c - s + 1) (s + 1) := by
  have hjoint : Measurable fun p : ℝ × ℝ ↦ p.2 ^ (c - p.1) * (1 - p.2) ^ p.1 :=
    (measurable_snd.pow (measurable_const.sub measurable_fst)).mul
      ((measurable_const.sub measurable_snd).pow measurable_fst)
  by_cases hz : 0 ≤ z
  · have heq : (fun s : ℝ ↦ incompleteBeta z (c - s + 1) (s + 1)) =
        fun s ↦ ∫ t in Set.Ioc 0 z, t ^ (c - s) * (1 - t) ^ s := by
      ext s
      rw [incompleteBeta_def, intervalIntegral.integral_of_le hz]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      ring_nf
    rw [heq]
    exact (StronglyMeasurable.integral_prod_right' hjoint.stronglyMeasurable).measurable
  · have heq : (fun s : ℝ ↦ incompleteBeta z (c - s + 1) (s + 1)) =
        fun s ↦ -∫ t in Set.Ioc z 0, t ^ (c - s) * (1 - t) ^ s := by
      ext s
      rw [incompleteBeta_def, intervalIntegral.integral_of_ge (le_of_not_ge hz)]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      ring_nf
    rw [heq]
    exact (StronglyMeasurable.integral_prod_right' hjoint.stronglyMeasurable).measurable.neg

private lemma measurable_checkSum_inf_via_orderedLowerIndex {d n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {fx : Ω → Fin d → ℝ} {f𝒟 : Ω → Sample d n}
    (hfx : Measurable fx) (hf𝒟 : Measurable f𝒟)
    (F : (Fin d → ℝ) → Sample d n → ℝ)
    (termOfSum : ℕ → ℝ → ℝ)
    (hterm_meas : ∀ k : ℕ, Measurable (termOfSum k))
    (hF_eq : ∀ (x : Fin d → ℝ) (𝒟 : Sample d n),
      F x 𝒟 = if h0 : lowerCount x (sampleCovariates 𝒟) = 0 then 1
        else ((Finset.Icc 1 (lowerCount x (sampleCovariates 𝒟))).inf'
          (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr h0))
          (fun k ↦ termOfSum k (checkSum x 𝒟 k))) ⊓ 1) :
    Measurable fun ω : Ω ↦ F (fx ω) (f𝒟 ω) := by
  let yAt : List (Fin n) → Sample d n → ℕ → ℝ :=
    fun L 𝒟 j ↦ match L[j]? with | some i => (𝒟 i).2 | none => 0
  let sL : List (Fin n) → Sample d n → ℕ → ℝ :=
    fun L 𝒟 k ↦ ∑ j ∈ Finset.range k, yAt L 𝒟 j
  refine measurable_via_orderedLowerIndex_ext hfx hf𝒟 F
    (fun L 𝒟 ↦ if hL : L.length = 0 then 1
      else ((Finset.Icc 1 L.length).inf'
        (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr hL))
        (fun k ↦ termOfSum k (sL L 𝒟 k))) ⊓ 1)
    (fun L _ ↦ ?_) (fun ω ↦ ?_)
  · have hyAt : ∀ j : ℕ, Measurable fun ω : Ω ↦ yAt L (f𝒟 ω) j := fun j ↦ by
      dsimp only [yAt]
      cases L[j]? with
      | none => exact measurable_const
      | some i => exact measurable_snd.comp ((measurable_pi_apply i).comp hf𝒟)
    have hsL : ∀ k : ℕ, Measurable fun ω : Ω ↦ sL L (f𝒟 ω) k := fun k ↦
      Finset.measurable_fun_sum _ fun j _ ↦ hyAt j
    split_ifs with hL
    · exact measurable_const
    · exact (measurable_finset_inf'_ext _ _ _ fun k _ ↦ (hterm_meas k).comp (hsL k)).inf
        measurable_const
  · have hy_eq : ∀ j : ℕ, concomitantResponse (fx ω) (f𝒟 ω) j =
        yAt (orderedLowerIndex (fx ω) (sampleCovariates (f𝒟 ω))) (f𝒟 ω) j := fun j ↦ by
      rw [concomitantResponse_def]; rfl
    have hs_eq : ∀ k : ℕ, checkSum (fx ω) (f𝒟 ω) k =
        sL (orderedLowerIndex (fx ω) (sampleCovariates (f𝒟 ω))) (f𝒟 ω) k := fun k ↦ by
      simp only [checkSum_def, sL, hy_eq]
    rw [hF_eq (fx ω) (f𝒟 ω)]
    simp only [length_orderedLowerIndex, hs_eq]

lemma measurable_pCheckGen_comp {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {fx : Ω → Fin d → ℝ} {f𝒟 : Ω → Sample d n}
    (hfx : Measurable fx) (hf𝒟 : Measurable f𝒟) (τ : ℝ) (ν : Measure ℝ)
    [SFinite (ν.restrict (Set.Icc τ 1))] :
    Measurable fun ω : Ω ↦ pCheckGen (fx ω) τ ν (f𝒟 ω) := by
  refine measurable_checkSum_inf_via_orderedLowerIndex hfx hf𝒟 (fun x 𝒟 ↦ pCheckGen x τ ν 𝒟)
    (fun k s ↦
      let num := τ ^ s * (1 - τ) ^ ((k : ℝ) - s)
      let den := ∫ t in Set.Icc τ 1, t ^ s * (1 - t) ^ ((k : ℝ) - s) ∂ν
      if den ≤ 0 then 1 else num / den)
    (fun k ↦ ?_) (fun x 𝒟 ↦ ?_)
  · have hnum : Measurable fun s : ℝ ↦ τ ^ s * (1 - τ) ^ ((k : ℝ) - s) :=
      (measurable_const.pow measurable_id).mul
        (measurable_const.pow (measurable_const.sub measurable_id))
    have hden := measurable_setIntegral_beta_like τ (k : ℝ) ν
    exact Measurable.ite (measurableSet_le hden measurable_const) measurable_const (hnum.div hden)
  · simp only [pCheckGen_def, pCheckGenTerm_def]

lemma measurable_pCheckGen {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (ν : Measure ℝ)
    [SFinite (ν.restrict (Set.Icc τ 1))] :
    Measurable fun 𝒟 : Sample d n ↦ pCheckGen x τ ν 𝒟 :=
  measurable_pCheckGen_comp measurable_const measurable_id τ ν

lemma measurable_pCheckGen_samplePoint {d n : ℕ} (i : Fin n) (τ : ℝ) (ν : Measure ℝ)
    [SFinite (ν.restrict (Set.Icc τ 1))] :
    Measurable fun 𝒟 : Sample d n ↦ pCheckGen ((𝒟 i).1) τ ν 𝒟 :=
  measurable_pCheckGen_comp (measurable_fst.comp (measurable_pi_apply i)) measurable_id τ ν

lemma measurable_pCheck_comp {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {fx : Ω → Fin d → ℝ} {f𝒟 : Ω → Sample d n}
    (hfx : Measurable fx) (hf𝒟 : Measurable f𝒟) (τ : ℝ) :
    Measurable fun ω : Ω ↦ pCheck (fx ω) τ (f𝒟 ω) := by
  refine measurable_checkSum_inf_via_orderedLowerIndex hfx hf𝒟 (fun x 𝒟 ↦ pCheck x τ 𝒟)
    (fun k s ↦
      let num := τ ^ s * (1 - τ) ^ ((k : ℝ) - s + 1)
      let den := incompleteBeta (1 - τ) ((k : ℝ) - s + 1) (s + 1)
      if den ≤ 0 then 1 else num / den)
    (fun k ↦ ?_) (fun x 𝒟 ↦ pCheck_def x τ 𝒟)
  have hnum : Measurable fun s : ℝ ↦ τ ^ s * (1 - τ) ^ ((k : ℝ) - s + 1) :=
    (measurable_const.pow measurable_id).mul
      (measurable_const.pow ((measurable_const.sub measurable_id).add measurable_const))
  have hden := measurable_incompleteBeta_param (1 - τ) (k : ℝ)
  exact Measurable.ite (measurableSet_le hden measurable_const) measurable_const (hnum.div hden)

lemma measurable_pCheck {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) :
    Measurable fun 𝒟 : Sample d n ↦ pCheck x τ 𝒟 :=
  measurable_pCheck_comp measurable_const measurable_id τ

lemma measurable_pCheck_samplePoint {d n : ℕ} (i : Fin n) (τ : ℝ) :
    Measurable fun 𝒟 : Sample d n ↦ pCheck ((𝒟 i).1) τ 𝒟 :=
  measurable_pCheck_comp (measurable_fst.comp (measurable_pi_apply i)) measurable_id τ

lemma measurable_pCheckGenLiteralN {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (ν : Measure ℝ)
    [SFinite (ν.restrict (Set.Icc τ 1))] :
    Measurable fun 𝒟 : Sample d n ↦ pCheckGenLiteralN x τ ν 𝒟 := by
  refine measurable_checkSum_inf_via_orderedLowerIndex measurable_const measurable_id
    (fun x' 𝒟 ↦ pCheckGenLiteralN x' τ ν 𝒟)
    (fun _ s ↦
      let num := τ ^ s * (1 - τ) ^ ((n : ℝ) - s)
      let den := ∫ t in Set.Icc τ 1, t ^ s * (1 - t) ^ ((n : ℝ) - s) ∂ν
      if den ≤ 0 then 1 else num / den)
    (fun _ ↦ ?_) (fun x' 𝒟 ↦ pCheckGenLiteralN_def x' τ ν 𝒟)
  have hnum : Measurable fun s : ℝ ↦ τ ^ s * (1 - τ) ^ ((n : ℝ) - s) :=
    (measurable_const.pow measurable_id).mul
      (measurable_const.pow (measurable_const.sub measurable_id))
  have hden := measurable_setIntegral_beta_like τ (n : ℝ) ν
  exact Measurable.ite (measurableSet_le hden measurable_const) measurable_const (hnum.div hden)

lemma measurable_pCheckLiteralN {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) :
    Measurable fun 𝒟 : Sample d n ↦ pCheckLiteralN x τ 𝒟 := by
  refine measurable_checkSum_inf_via_orderedLowerIndex measurable_const measurable_id
    (fun x' 𝒟 ↦ pCheckLiteralN x' τ 𝒟)
    (fun _ s ↦
      let num := τ ^ s * (1 - τ) ^ ((n : ℝ) - s + 1)
      let den := incompleteBeta (1 - τ) ((n : ℝ) - s + 1) (s + 1)
      if den ≤ 0 then 1 else num / den)
    (fun _ ↦ ?_) (fun x' 𝒟 ↦ pCheckLiteralN_def x' τ 𝒟)
  have hnum : Measurable fun s : ℝ ↦ τ ^ s * (1 - τ) ^ ((n : ℝ) - s + 1) :=
    (measurable_const.pow measurable_id).mul
      (measurable_const.pow ((measurable_const.sub measurable_id).add measurable_const))
  have hden := measurable_incompleteBeta_param (1 - τ) (n : ℝ)
  exact Measurable.ite (measurableSet_le hden measurable_const) measurable_const (hnum.div hden)

private lemma unif_setIntegral_eq_incompleteBeta {τ c s : ℝ} (hτ : τ ∈ Set.Ico (0 : ℝ) 1) :
    let ν_unif := ENNReal.ofReal ((1 - τ)⁻¹) • (volume : Measure ℝ).restrict (Set.Icc τ 1)
    (∫ t in Set.Icc τ 1, t ^ s * (1 - t) ^ (c - s) ∂ν_unif) =
      (1 - τ)⁻¹ * incompleteBeta (1 - τ) (c - s + 1) (s + 1) := by
  intro ν_unif
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hres : ν_unif.restrict (Set.Icc τ 1) =
      ENNReal.ofReal ((1 - τ)⁻¹) • (volume : Measure ℝ).restrict (Set.Icc τ 1) := by
    dsimp [ν_unif]
    rw [Measure.restrict_smul, Measure.restrict_restrict measurableSet_Icc, Set.inter_self]
  change ∫ t, t ^ s * (1 - t) ^ (c - s) ∂(ν_unif.restrict (Set.Icc τ 1)) = _
  rw [hres, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr h1τ.le), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ.2.le]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left (a := τ) (b := 1)
    (fun u : ℝ ↦ (1 - u) ^ s * u ^ (c - s)) 1
  rw [sub_self] at hsub
  calc ∫ x in τ..1, x ^ s * (1 - x) ^ (c - s)
      = ∫ x in τ..1, (1 - (1 - x)) ^ s * (1 - x) ^ (c - s) := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_; ring_nf
    _ = ∫ x in 0..(1 - τ), (1 - x) ^ s * x ^ (c - s) := hsub
    _ = incompleteBeta (1 - τ) (c - s + 1) (s + 1) := by
          rw [incompleteBeta_def]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_; ring_nf

/-- Choosing `\nu = \mathrm{Unif}[\tau, 1]` in `pCheckGen` recovers `pCheck`. -/
theorem pCheckGen_unif_eq_pCheck {d n : ℕ} (x : Fin d → ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Ico (0 : ℝ) 1) (𝒟 : Sample d n) :
    let ν_unif := ENNReal.ofReal ((1 - τ)⁻¹) • (volume : Measure ℝ).restrict (Set.Icc τ 1)
    pCheckGen x τ ν_unif 𝒟 = pCheck x τ 𝒟 := by
  intro ν_unif
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  rw [pCheckGen_def, pCheck_def]
  split_ifs with h0
  · rfl
  · congr 1
    refine Finset.inf'_congr _ rfl fun k _ ↦ ?_
    dsimp only [pCheckGenTerm]
    set s := checkSum x 𝒟 k
    rw [unif_setIntegral_eq_incompleteBeta (c := (k : ℝ)) (s := s) hτ]
    by_cases hden : incompleteBeta (1 - τ) ((k : ℝ) - s + 1) (s + 1) ≤ 0
    · have hden' : (1 - τ)⁻¹ * incompleteBeta (1 - τ) ((k : ℝ) - s + 1) (s + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr h1τ.le) hden
      rw [ite_eq_left hden', ite_eq_left hden]
    · push Not at hden
      have hden' : ¬((1 - τ)⁻¹ * incompleteBeta (1 - τ) ((k : ℝ) - s + 1) (s + 1) ≤ 0) :=
        not_le.mpr (mul_pos (inv_pos.mpr h1τ) hden)
      rw [ite_eq_right hden', ite_eq_right (not_le.mpr hden)]
      have hpow_split : (1 - τ) ^ ((k : ℝ) - s + 1) = (1 - τ) ^ ((k : ℝ) - s) * (1 - τ) := by
        rw [Real.rpow_add h1τ, Real.rpow_one]
      rw [hpow_split]
      field_simp [h1τ.ne', hden.ne']

/-- Choosing `\nu = \mathrm{Unif}[\tau, 1]` in `pCheckGenLiteralN` recovers `pCheckLiteralN`. -/
theorem pCheckGenLiteralN_unif_eq_pCheckLiteralN {d n : ℕ} (x : Fin d → ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Ico (0 : ℝ) 1) (𝒟 : Sample d n) :
    let ν_unif := ENNReal.ofReal ((1 - τ)⁻¹) • (volume : Measure ℝ).restrict (Set.Icc τ 1)
    pCheckGenLiteralN x τ ν_unif 𝒟 = pCheckLiteralN x τ 𝒟 := by
  intro ν_unif
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  rw [pCheckGenLiteralN_def, pCheckLiteralN_def]
  split_ifs with h0
  · rfl
  · congr 1
    refine Finset.inf'_congr _ rfl fun k _ ↦ ?_
    dsimp only [ν_unif]
    set s := checkSum x 𝒟 k
    rw [unif_setIntegral_eq_incompleteBeta (c := (n : ℝ)) (s := s) hτ]
    by_cases hden : incompleteBeta (1 - τ) ((n : ℝ) - s + 1) (s + 1) ≤ 0
    · have hden' : (1 - τ)⁻¹ * incompleteBeta (1 - τ) ((n : ℝ) - s + 1) (s + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr h1τ.le) hden
      rw [ite_eq_left hden', ite_eq_left hden]
    · push Not at hden
      have hden' : ¬((1 - τ)⁻¹ * incompleteBeta (1 - τ) ((n : ℝ) - s + 1) (s + 1) ≤ 0) :=
        not_le.mpr (mul_pos (inv_pos.mpr h1τ) hden)
      rw [ite_eq_right hden', ite_eq_right (not_le.mpr hden)]
      have hpow_split : (1 - τ) ^ ((n : ℝ) - s + 1) = (1 - τ) ^ ((n : ℝ) - s) * (1 - τ) := by
        rw [Real.rpow_add h1τ, Real.rpow_one]
      rw [hpow_split]
      field_simp [h1τ.ne', hden.ne']

private lemma inf'_inf_one_mono {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {f g : ι → ℝ}
    (h : ∀ k ∈ s, f k ⊓ 1 ≤ g k ⊓ 1) :
    (s.inf' hs f) ⊓ 1 ≤ (s.inf' hs g) ⊓ 1 := by
  obtain ⟨k₀, hk₀, hmin⟩ := s.exists_mem_eq_inf' hs g
  rw [hmin]
  exact (inf_le_inf_right 1 (Finset.inf'_le f hk₀)).trans (h k₀ hk₀)

/-- Pointwise dominance `pCheckGen ≤ pCheckGenLiteralN` for `τ ∈ [0, 1)` and `[0, 1]`-valued
responses. -/
theorem pCheckGen_le_pCheckGenLiteralN {d n : ℕ} (x : Fin d → ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Ico (0 : ℝ) 1) (ν : Measure ℝ) [IsFiniteMeasure (ν.restrict (Set.Icc τ 1))]
    (𝒟 : Sample d n) (hbdd : ∀ i : Fin n, (𝒟 i).2 ∈ Set.Icc (0 : ℝ) 1) :
    pCheckGen x τ ν 𝒟 ≤ pCheckGenLiteralN x τ ν 𝒟 := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  rw [pCheckGen_def, pCheckGenLiteralN_def]
  split_ifs with h0
  · exact le_rfl
  · refine inf'_inf_one_mono _ _ fun k hk ↦ ?_
    dsimp only [pCheckGenTerm]
    set s := checkSum x 𝒟 k
    have hk_cnt : k ≤ lowerCount x (sampleCovariates 𝒟) := (Finset.mem_Icc.mp hk).2
    have hk_le_n : k ≤ n := by
      have hk_cnt' := hk_cnt; rw [lowerCount_def] at hk_cnt'
      exact hk_cnt'.trans ((Finset.card_le_univ _).trans_eq (Finset.card_fin n))
    have hnk_nn : 0 ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.mpr (by exact_mod_cast hk_le_n)
    have hs_bounds : 0 ≤ s ∧ s ≤ (k : ℝ) := by
      dsimp [s, checkSum]
      have hterm : ∀ j ∈ Finset.range k,
          0 ≤ concomitantResponse x 𝒟 j ∧ concomitantResponse x 𝒟 j ≤ 1 := fun j hj ↦ by
        have hjL : j < (orderedLowerIndex x (sampleCovariates 𝒟)).length := by
          rw [length_orderedLowerIndex]; exact lt_of_lt_of_le (Finset.mem_range.mp hj) hk_cnt
        rw [concomitantResponse_def, List.getElem?_eq_getElem hjL]
        exact hbdd _
      exact ⟨Finset.sum_nonneg fun j hj ↦ (hterm j hj).1,
        (Finset.sum_le_sum fun j hj ↦ (hterm j hj).2).trans_eq (by simp)⟩
    set den_k := ∫ t in Set.Icc τ 1, t ^ s * (1 - t) ^ ((k : ℝ) - s) ∂ν
    set den_n := ∫ t in Set.Icc τ 1, t ^ s * (1 - t) ^ ((n : ℝ) - s) ∂ν
    have hf_k_int : IntegrableOn (fun t : ℝ ↦ t ^ s * (1 - t) ^ ((k : ℝ) - s))
        (Set.Icc τ 1) ν := by
      refine Integrable.of_mem_Icc 0 1 ?_
        (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_)
      · exact (((measurable_id.pow_const s).mul
          ((measurable_const.sub measurable_id).pow_const _)).aemeasurable)
      · exact ⟨mul_nonneg (Real.rpow_nonneg (hτ.1.trans ht.1) _)
            (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _),
          (mul_le_mul (Real.rpow_le_one (hτ.1.trans ht.1) ht.2 hs_bounds.1)
            (Real.rpow_le_one (sub_nonneg.mpr ht.2) (by linarith [hτ.1, ht.1])
              (sub_nonneg.mpr hs_bounds.2))
            (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _) zero_le_one).trans_eq (one_mul 1)⟩
    have hf_n_int : IntegrableOn (fun t : ℝ ↦ t ^ s * (1 - t) ^ ((n : ℝ) - s))
        (Set.Icc τ 1) ν := by
      refine Integrable.of_mem_Icc 0 1 ?_
        (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_)
      · exact (((measurable_id.pow_const s).mul
          ((measurable_const.sub measurable_id).pow_const _)).aemeasurable)
      · exact ⟨mul_nonneg (Real.rpow_nonneg (hτ.1.trans ht.1) _)
            (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _),
          (mul_le_mul (Real.rpow_le_one (hτ.1.trans ht.1) ht.2 hs_bounds.1)
            (Real.rpow_le_one (sub_nonneg.mpr ht.2) (by linarith [hτ.1, ht.1])
              (by linarith [hs_bounds.2, hnk_nn]))
            (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _) zero_le_one).trans_eq (one_mul 1)⟩
    have hden_bound : den_n ≤ (1 - τ) ^ ((n : ℝ) - (k : ℝ)) * den_k := by
      dsimp [den_n, den_k]
      rw [← integral_const_mul]
      refine setIntegral_mono_on hf_n_int (hf_k_int.const_mul _) measurableSet_Icc fun t ht ↦ ?_
      have ht0 : 0 ≤ t := hτ.1.trans ht.1
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hsplit : (1 - t) ^ ((n : ℝ) - s) =
          (1 - t) ^ ((n : ℝ) - (k : ℝ)) * (1 - t) ^ ((k : ℝ) - s) := by
        rcases eq_or_lt_of_le h1t with h0t | hpt
        · rw [← h0t]
          by_cases hks0 : (k : ℝ) - s = 0
          · by_cases hnk0 : (n : ℝ) - (k : ℝ) = 0
            · have hns0 : (n : ℝ) - s = 0 := by linarith
              simp [hns0, hnk0, hks0]
            · have hns_ne : (n : ℝ) - s ≠ 0 := by linarith [lt_of_le_of_ne hnk_nn (Ne.symm hnk0)]
              rw [Real.zero_rpow hns_ne, Real.zero_rpow hnk0, zero_mul]
          · have hns_ne : (n : ℝ) - s ≠ 0 := by
              have : 0 < (k : ℝ) - s := lt_of_le_of_ne (sub_nonneg.mpr hs_bounds.2) (Ne.symm hks0)
              linarith
            rw [Real.zero_rpow hns_ne, Real.zero_rpow hks0, mul_zero]
        · rw [← Real.rpow_add hpt]; congr 1; ring
      rw [hsplit, show t ^ s * ((1 - t) ^ ((n : ℝ) - (k : ℝ)) * (1 - t) ^ ((k : ℝ) - s)) =
          (1 - t) ^ ((n : ℝ) - (k : ℝ)) * (t ^ s * (1 - t) ^ ((k : ℝ) - s)) by ring]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow h1t (by linarith [ht.1]) hnk_nn)
        (mul_nonneg (Real.rpow_nonneg ht0 _) (Real.rpow_nonneg h1t _))
    by_cases hden_n : den_n ≤ 0
    · rw [ite_eq_left hden_n, min_self]
      exact inf_le_right
    · push Not at hden_n
      have hfac_pos : 0 < (1 - τ) ^ ((n : ℝ) - (k : ℝ)) := Real.rpow_pos_of_pos h1τ _
      have hden_k_pos : 0 < den_k := by
        by_contra hle; push Not at hle
        linarith [mul_nonpos_of_nonneg_of_nonpos hfac_pos.le hle, hden_bound]
      rw [ite_eq_right (not_le.mpr hden_k_pos), ite_eq_right (not_le.mpr hden_n)]
      refine inf_le_inf_right 1 ?_
      have hnum_split : τ ^ s * (1 - τ) ^ ((n : ℝ) - s) =
          (1 - τ) ^ ((n : ℝ) - (k : ℝ)) * (τ ^ s * (1 - τ) ^ ((k : ℝ) - s)) := by
        have h1 : (1 - τ) ^ ((n : ℝ) - s) =
            (1 - τ) ^ ((n : ℝ) - (k : ℝ)) * (1 - τ) ^ ((k : ℝ) - s) := by
          rw [← Real.rpow_add h1τ]; congr 1; ring
        rw [h1]; ring
      rw [hnum_split, div_le_div_iff₀ hden_k_pos hden_n]
      have hnum_nn : 0 ≤ τ ^ s * (1 - τ) ^ ((k : ℝ) - s) :=
        mul_nonneg (Real.rpow_nonneg hτ.1 _) (Real.rpow_nonneg h1τ.le _)
      nlinarith [mul_le_mul_of_nonneg_left hden_bound hnum_nn]

/-- Pointwise dominance `pCheck ≤ pCheckLiteralN` for `τ ∈ [0, 1)` and `[0, 1]`-valued responses. -/
theorem pCheck_le_pCheckLiteralN {d n : ℕ} (x : Fin d → ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Ico (0 : ℝ) 1) (𝒟 : Sample d n)
    (hbdd : ∀ i : Fin n, (𝒟 i).2 ∈ Set.Icc (0 : ℝ) 1) :
    pCheck x τ 𝒟 ≤ pCheckLiteralN x τ 𝒟 := by
  let ν_unif := ENNReal.ofReal ((1 - τ)⁻¹) • (volume : Measure ℝ).restrict (Set.Icc τ 1)
  have hfin : IsFiniteMeasure (ν_unif.restrict (Set.Icc τ 1)) := ⟨by
    dsimp [ν_unif]
    rw [Measure.restrict_smul, Measure.restrict_restrict measurableSet_Icc, Set.inter_self,
      smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  rw [← pCheckGen_unif_eq_pCheck x hτ 𝒟, ← pCheckGenLiteralN_unif_eq_pCheckLiteralN x hτ 𝒟]
  exact pCheckGen_le_pCheckGenLiteralN x hτ ν_unif 𝒟 hbdd

/-! ### Section 3: Counterexample & Repaired Conditional Validity -/

/-- Counterexample showing that without `ν ([τ, 1]) ≤ 1`, a measure `ν` supported on `[τ, 1]` and
a `[0, 1]`-valued monotone law `P ∈ classBdd 1` satisfying `P.regFun x' ≤ τ` for all `x' ≤ x` can
violate conditional super-uniformity of both `pCheckGen` and `pCheckGenLiteralN`. -/
theorem not_validLocalPValClassificationGeneralisation_unbounded_measure :
    ∃ (τ α : ℝ) (ν : Measure ℝ) (P : CovariateResponseLaw 1)
      (x : Fin 1 → ℝ) (X : Fin 1 → (Fin 1 → ℝ)),
      τ ∈ Set.Ico (0 : ℝ) 1 ∧
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
      ν ((Set.Icc τ 1)ᶜ) = 0 ∧
      IsFiniteMeasure ν ∧
      P ∈ classBdd 1 ∧
      (∀ x' : Fin 1 → ℝ, x' ≤ x → P.regFun x' ≤ τ) ∧
      α < (P.condSampleMeasure X).real {𝒟 : Sample 1 1 | pCheckGen x τ ν 𝒟 ≤ α} ∧
      α < (P.condSampleMeasure X).real {𝒟 : Sample 1 1 | pCheckGenLiteralN x τ ν 𝒟 ≤ α} := by
  let τ : ℝ := 1 / 2
  let α : ℝ := 1 / 2
  let ν : Measure ℝ := (2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ)
  let P : CovariateResponseLaw 1 :=
    ⟨Measure.dirac (0 : Fin 1 → ℝ), Kernel.const (Fin 1 → ℝ) (Measure.dirac (0 : ℝ))⟩
  let x : Fin 1 → ℝ := 0
  let X : Fin 1 → (Fin 1 → ℝ) := fun _ ↦ 0
  have hP_prob : IsJointProbLaw P :=
    (isJointProbLaw_def P).mpr ⟨inferInstance, inferInstance⟩
  have hreg0 : ∀ z : Fin 1 → ℝ, P.regFun z = 0 := fun z ↦ by
    rw [CovariateResponseLaw.regFun_def]; simp [P]
  have hP_bdd : P ∈ classBdd 1 := by
    refine mem_classBdd_iff.mpr ⟨hP_prob, fun a b _ ↦ by simp [hreg0], fun z ↦ ?_⟩
    change ∀ᵐ y ∂(Measure.dirac (0 : ℝ)), y ∈ Set.Icc (0 : ℝ) 1
    rw [ae_iff]
    change (Measure.dirac (0 : ℝ)) ((Set.Icc (0 : ℝ) 1)ᶜ) = 0
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl,
      Set.indicator_of_notMem (by norm_num)]
  have hsupp : ν ((Set.Icc τ 1)ᶜ) = 0 := by
    dsimp [ν]
    rw [smul_apply, Measure.dirac_apply' _ measurableSet_Icc.compl,
      Set.indicator_of_notMem (by norm_num [τ]), smul_zero]
  have hfin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hfin_res : IsFiniteMeasure (ν.restrict (Set.Icc τ 1)) := inferInstance
  let 𝒟₀ : Sample 1 1 := fun _ ↦ (0, 0)
  have hord_len : (orderedLowerIndex x (sampleCovariates 𝒟₀)).length = 1 := by
    rw [length_orderedLowerIndex]
    have hl : lowerIndices x (sampleCovariates 𝒟₀) = {0} := by
      ext i; fin_cases i; simp [x, 𝒟₀]
    simp [lowerCount_def, hl]
  have hcnt1 : lowerCount x (sampleCovariates 𝒟₀) = 1 := by
    rw [← length_orderedLowerIndex, hord_len]
  have hcheck0 : checkSum x 𝒟₀ 1 = 0 := by
    rw [checkSum_def, Finset.sum_range_one, concomitantResponse_def,
      List.getElem?_eq_getElem (by omega : 0 < (orderedLowerIndex x (sampleCovariates 𝒟₀)).length)]
  have hden1 : (∫ t in Set.Icc τ 1, t ^ (0 : ℝ) * (1 - t) ^ ((1 : ℝ) - 0) ∂ν) = 1 := by
    have hres : ν.restrict (Set.Icc τ 1) = (2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ) := by
      dsimp [ν]
      rw [Measure.restrict_smul,
        Measure.restrict_eq_self_of_ae_mem (by
          rw [ae_iff]
          change (Measure.dirac (1 / 2 : ℝ)) ((Set.Icc τ 1)ᶜ) = 0
          rw [Measure.dirac_apply' _ measurableSet_Icc.compl,
            Set.indicator_of_notMem (by norm_num [τ])])]
    change ∫ t, t ^ (0 : ℝ) * (1 - t) ^ ((1 : ℝ) - 0) ∂(ν.restrict (Set.Icc τ 1)) = 1
    rw [hres, integral_smul_measure, integral_dirac]
    norm_num
  have hp_gen : pCheckGen x τ ν 𝒟₀ = 1 / 2 := by
    rw [pCheckGen_def,
      dite_eq_right_of_eq_false (eq_false (by omega : ¬lowerCount x (sampleCovariates 𝒟₀) = 0))]
    have hIcc : Finset.Icc 1 (lowerCount x (sampleCovariates 𝒟₀)) = {1} := by simp [hcnt1]
    simp only [hIcc, Finset.inf'_singleton, pCheckGenTerm_def, Nat.cast_one, hcheck0, hden1]
    norm_num [τ]
  have hp_lit : pCheckGenLiteralN x τ ν 𝒟₀ = 1 / 2 := by
    rw [pCheckGenLiteralN_def,
      dite_eq_right_of_eq_false (eq_false (by omega : ¬lowerCount x (sampleCovariates 𝒟₀) = 0))]
    have hIcc : Finset.Icc 1 (lowerCount x (sampleCovariates 𝒟₀)) = {1} := by simp [hcnt1]
    simp only [hIcc, Finset.inf'_singleton, Nat.cast_one, hcheck0, hden1]
    norm_num [τ]
  have hprob1_gen : (P.condSampleMeasure X).real {𝒟 : Sample 1 1 | pCheckGen x τ ν 𝒟 ≤ α} = 1 := by
    rw [P.condSampleMeasure_real_apply X
      (measurableSet_le (measurable_pCheckGen x τ ν) measurable_const)]
    change (Measure.pi fun i : Fin 1 ↦ P.cond (X i)).real
      {y : Fin 1 → ℝ | pCheckGen x τ ν (fun i ↦ (X i, y i)) ≤ α} = 1
    have hpi_dirac : (Measure.pi fun i : Fin 1 ↦ P.cond (X i)) = Measure.dirac (fun _ ↦ 0) := by
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Fin.prod_univ_one]
      change Set.indicator (Set.pi Set.univ s) 1 (fun _ : Fin 1 ↦ (0 : ℝ)) =
        Measure.dirac (0 : ℝ) (s 0)
      rw [Measure.dirac_apply' _ (hs 0)]
      by_cases h0s : (0 : ℝ) ∈ s 0
      · have hm : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ Set.pi Set.univ s := by
          intro i _; fin_cases i; exact h0s
        simp [h0s, hm]
      · have hm : (fun _ : Fin 1 ↦ (0 : ℝ)) ∉ Set.pi Set.univ s :=
          fun h ↦ h0s (h 0 (Set.mem_univ 0))
        simp [h0s, hm]
    have hs_m : MeasurableSet {y : Fin 1 → ℝ | pCheckGen x τ ν (fun i ↦ (X i, y i)) ≤ α} :=
      measurableSet_le ((measurable_pCheckGen x τ ν).comp
        (measurable_pi_iff.mpr fun i ↦ measurable_const.prodMk (measurable_pi_apply i)))
        measurable_const
    rw [hpi_dirac, Measure.real, Measure.dirac_apply' _ hs_m]
    have hmem : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈
        {y : Fin 1 → ℝ | pCheckGen x τ ν (fun i ↦ (X i, y i)) ≤ α} := by
      change pCheckGen x τ ν 𝒟₀ ≤ α
      rw [hp_gen]
    simp [hmem]
  have hprob1_lit :
      (P.condSampleMeasure X).real {𝒟 : Sample 1 1 | pCheckGenLiteralN x τ ν 𝒟 ≤ α} = 1 := by
    rw [P.condSampleMeasure_real_apply X
      (measurableSet_le (measurable_pCheckGenLiteralN x τ ν) measurable_const)]
    change (Measure.pi fun i : Fin 1 ↦ P.cond (X i)).real
      {y : Fin 1 → ℝ | pCheckGenLiteralN x τ ν (fun i ↦ (X i, y i)) ≤ α} = 1
    have hpi_dirac : (Measure.pi fun i : Fin 1 ↦ P.cond (X i)) = Measure.dirac (fun _ ↦ 0) := by
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Fin.prod_univ_one]
      change Set.indicator (Set.pi Set.univ s) 1 (fun _ : Fin 1 ↦ (0 : ℝ)) =
        Measure.dirac (0 : ℝ) (s 0)
      rw [Measure.dirac_apply' _ (hs 0)]
      by_cases h0s : (0 : ℝ) ∈ s 0
      · have hm : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ Set.pi Set.univ s := by
          intro i _; fin_cases i; exact h0s
        simp [h0s, hm]
      · have hm : (fun _ : Fin 1 ↦ (0 : ℝ)) ∉ Set.pi Set.univ s :=
          fun h ↦ h0s (h 0 (Set.mem_univ 0))
        simp [h0s, hm]
    have hs_m : MeasurableSet {y : Fin 1 → ℝ | pCheckGenLiteralN x τ ν (fun i ↦ (X i, y i)) ≤ α} :=
      measurableSet_le ((measurable_pCheckGenLiteralN x τ ν).comp
        (measurable_pi_iff.mpr fun i ↦ measurable_const.prodMk (measurable_pi_apply i)))
        measurable_const
    rw [hpi_dirac, Measure.real, Measure.dirac_apply' _ hs_m]
    have hmem : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈
        {y : Fin 1 → ℝ | pCheckGenLiteralN x τ ν (fun i ↦ (X i, y i)) ≤ α} := by
      change pCheckGenLiteralN x τ ν 𝒟₀ ≤ α
      rw [hp_lit]
    simp [hmem]
  refine ⟨τ, α, ν, P, x, X, ⟨by norm_num [τ], by norm_num [τ]⟩,
    ⟨by norm_num [α], by norm_num [α]⟩, hsupp, hfin, hP_bdd,
    fun x' _ ↦ by rw [hreg0]; norm_num [τ],
    by rw [hprob1_gen]; norm_num [α],
    by rw [hprob1_lit]; norm_num [α]⟩

private lemma bdd_step_lr_prod_eq {k : ℕ} {τ t : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (ht : t ∈ Set.Icc τ 1) (z : ℕ → ℝ) (hz : ∀ j < k, z j ∈ Set.Icc (0 : ℝ) 1) :
    let s := ∑ j ∈ Finset.range k, z j
    (∏ j ∈ Finset.range k,
      (ENNReal.ofReal ((1 - t) / (1 - τ)) ^ (1 - z j) * ENNReal.ofReal (t / τ) ^ (z j))) =
      ENNReal.ofReal ((t ^ s * (1 - t) ^ ((k : ℝ) - s)) / (τ ^ s * (1 - τ) ^ ((k : ℝ) - s))) := by
  intro s
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
  have ht_pos : 0 < t := hτ0.trans_le ht.1
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
  · by_cases hall1 : ∀ j < k, z j = 1
    · have hs_eq : s = (k : ℝ) := by
        dsimp [s]
        rw [Finset.sum_congr rfl fun j hj ↦ hall1 j (Finset.mem_range.mp hj)]
        simp
      have hprod_lhs : (∏ j ∈ Finset.range k,
            (ENNReal.ofReal ((1 - (1 : ℝ)) / (1 - τ)) ^ (1 - z j) *
              ENNReal.ofReal ((1 : ℝ) / τ) ^ (z j))) =
          ENNReal.ofReal ((1 / τ) ^ k) := by
        have h1 : ∀ j ∈ Finset.range k,
            ENNReal.ofReal ((1 - (1 : ℝ)) / (1 - τ)) ^ (1 - z j) *
              ENNReal.ofReal ((1 : ℝ) / τ) ^ (z j) = ENNReal.ofReal (1 / τ) := fun j hj ↦ by
          rw [hall1 j (Finset.mem_range.mp hj)]
          simp
        rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_range,
          ENNReal.ofReal_pow (by positivity)]
      rw [hprod_lhs, hs_eq]
      simp only [sub_self, Real.rpow_zero, mul_one, Real.rpow_natCast, one_pow, one_div, inv_pow]
    · push Not at hall1
      obtain ⟨j₀, hj₀_lt, hj₀_ne⟩ := hall1
      have hj₀_lt1 : z j₀ < 1 := lt_of_le_of_ne (hz j₀ hj₀_lt).2 hj₀_ne
      have hs_lt_k : s < (k : ℝ) := by
        dsimp [s]
        have hlt := Finset.sum_lt_sum (f := z) (g := fun _ ↦ (1 : ℝ))
          (fun j hj ↦ (hz j (Finset.mem_range.mp hj)).2)
          ⟨j₀, Finset.mem_range.mpr hj₀_lt, hj₀_lt1⟩
        simpa using hlt
      have hlhs0 : (∏ j ∈ Finset.range k,
            (ENNReal.ofReal ((1 - (1 : ℝ)) / (1 - τ)) ^ (1 - z j) *
              ENNReal.ofReal ((1 : ℝ) / τ) ^ (z j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hj₀_lt) (by
          rw [sub_self, zero_div, ENNReal.ofReal_zero,
            ENNReal.zero_rpow_of_pos (sub_pos.mpr hj₀_lt1), zero_mul])
      have hrhs0 : ((1 : ℝ) ^ s * (1 - (1 : ℝ)) ^ ((k : ℝ) - s)) /
          (τ ^ s * (1 - τ) ^ ((k : ℝ) - s)) = 0 := by
        rw [sub_self, Real.zero_rpow (sub_pos.mpr hs_lt_k).ne', mul_zero, zero_div]
      rw [hlhs0, hrhs0, ENNReal.ofReal_zero]
  · have h1t : 0 < 1 - t := sub_pos.mpr ht_lt1
    have ha_pos : 0 < (1 - t) / (1 - τ) := div_pos h1t h1τ
    have hb_pos : 0 < t / τ := div_pos ht_pos hτ0
    have hterm : ∀ j ∈ Finset.range k,
        ENNReal.ofReal ((1 - t) / (1 - τ)) ^ (1 - z j) * ENNReal.ofReal (t / τ) ^ (z j) =
          ENNReal.ofReal (((1 - t) / (1 - τ)) ^ (1 - z j) * (t / τ) ^ (z j)) := fun j _ ↦ by
      rw [ENNReal.ofReal_rpow_of_pos ha_pos, ENNReal.ofReal_rpow_of_pos hb_pos,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ha_pos.le _)]
    rw [Finset.prod_congr rfl hterm,
      ← ENNReal.ofReal_prod_of_nonneg fun j _ ↦
        mul_nonneg (Real.rpow_nonneg ha_pos.le _) (Real.rpow_nonneg hb_pos.le _)]
    congr 1
    have hprod_split : ∀ m : ℕ,
        (∏ j ∈ Finset.range m,
          (((1 - t) / (1 - τ)) ^ (1 - z j) * (t / τ) ^ (z j))) =
        ((1 - t) / (1 - τ)) ^ ((m : ℝ) - ∑ j ∈ Finset.range m, z j) *
          (t / τ) ^ (∑ j ∈ Finset.range m, z j) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m' ih =>
        rw [Finset.prod_range_succ, ih, Finset.sum_range_succ]
        push_cast
        have hexp1 : (m' : ℝ) + 1 - ((∑ j ∈ Finset.range m', z j) + z m') =
            ((m' : ℝ) - ∑ j ∈ Finset.range m', z j) + (1 - z m') := by ring
        rw [hexp1, Real.rpow_add ha_pos, Real.rpow_add hb_pos]
        ring
    rw [hprod_split k, Real.div_rpow h1t.le h1τ.le, Real.div_rpow ht_pos.le hτ0.le]
    dsimp only [s]
    field_simp [(Real.rpow_pos_of_pos hτ0 s).ne', (Real.rpow_pos_of_pos h1τ ((k : ℝ) - s)).ne']

private lemma measure_pi_compl_Icc_zero {K : ℕ} (μ : Fin K → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)]
    (hbdd : ∀ j : Fin K, ∀ᵐ y ∂(μ j), y ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi μ) ({z : Fin K → ℝ | ∀ j : Fin K, z j ∈ Set.Icc (0 : ℝ) 1}ᶜ) = 0 := by
  have hcov : ({z : Fin K → ℝ | ∀ j : Fin K, z j ∈ Set.Icc (0 : ℝ) 1}ᶜ) ⊆
      ⋃ j : Fin K, {z : Fin K → ℝ | z j ∉ Set.Icc (0 : ℝ) 1} := by
    intro z hz; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hz
    exact Set.mem_iUnion.mpr hz
  refine measure_mono_null hcov (measure_iUnion_null fun j ↦ ?_)
  have hmp := (measurePreserving_eval μ j).map_eq
  have hpre : {z : Fin K → ℝ | z j ∉ Set.Icc (0 : ℝ) 1} =
      Function.eval j ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply j) measurableSet_Icc.compl, hmp]
  exact ae_iff.mp (hbdd j)

/-- Repaired conditional super-uniformity of `pCheckGen` for `τ ∈ [0, 1)` and any mixing measure
`ν` satisfying `ν ([τ, 1]) ≤ 1`, under `[0, 1]`-bounded conditional responses with dominated
regression means `η(z) ≤ τ` for all `z ≤ x`. -/
theorem condSampleMeasure_pCheckGen_le_le {d n : ℕ} {x : Fin d → ℝ} {τ α : ℝ}
    (hτ : τ ∈ Set.Ico (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ν : Measure ℝ) (hν : ν (Set.Icc τ 1) ≤ 1)
    {P : CovariateResponseLaw d} (hP : IsJointProbLaw P)
    (hbdd : ∀ z : Fin d → ℝ, ∀ᵐ y ∂(P.cond z), y ∈ Set.Icc (0 : ℝ) 1)
    (hnull : ∀ z : Fin d → ℝ, z ≤ x → P.regFun z ≤ τ)
    (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).real {𝒟 : Sample d n | pCheckGen x τ ν 𝒟 ≤ α} ≤ α := by
  let _ : IsFiniteMeasure (ν.restrict (Set.Icc τ 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hν.trans_lt ENNReal.one_lt_top⟩
  let _ : ∀ i : Fin n, IsProbabilityMeasure (P.cond (X i)) :=
    fun i ↦ hP.isProbabilityMeasure_cond (X i)
  rw [P.condSampleMeasure_real_apply X
    (measurableSet_le (measurable_pCheckGen x τ ν) measurable_const)]
  change (Measure.pi fun i : Fin n ↦ P.cond (X i)).real
    {y : Fin n → ℝ | pCheckGen x τ ν (fun i ↦ (X i, y i)) ≤ α} ≤ α
  let L := orderedLowerIndex x X
  let K := L.length
  by_cases hK0 : K = 0
  · have hcnt0 : lowerCount x X = 0 := by rw [← length_orderedLowerIndex]; exact hK0
    have hemp : {y : Fin n → ℝ | pCheckGen x τ ν (fun i ↦ (X i, y i)) ≤ α} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [pCheckGen_def, sampleCovariates_mk]
      simp only [hcnt0, ↓reduceDIte]
      exact not_le.mpr hα.2
    rw [hemp, measureReal_empty]; exact hα.1.le
  · let emb : Fin K → Fin n := fun j ↦ L[j.1]
    have hemb : Function.Injective emb :=
      List.nodup_iff_injective_get.mp (nodup_orderedLowerIndex x X)
    let proj : (Fin n → ℝ) → (Fin K → ℝ) := fun y j ↦ y (emb j)
    have hproj_m : Measurable proj := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (emb j)
    let μK : Fin K → Measure ℝ := fun j ↦ P.cond (X (emb j))
    have hmap_proj : (Measure.pi fun i : Fin n ↦ P.cond (X i)).map proj = Measure.pi μK :=
      map_pi_emb_eq_pi_ext (fun i ↦ P.cond (X i)) hemb
    have hmean_le : ∀ j : Fin K, ∫ y, y ∂(μK j) ≤ τ := fun j ↦ by
      rw [← P.regFun_def (X (emb j))]
      exact hnull (X (emb j)) (mem_orderedLowerIndex.mp (List.getElem_mem j.isLt))
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · have hzero_each : ∀ j : Fin K, ∀ᵐ y ∂(μK j), y = 0 := fun j ↦ by
        have hint : Integrable (id : ℝ → ℝ) (μK j) :=
          Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable (hbdd (X (emb j)))
        have hnn : 0 ≤ᵐ[μK j] (fun y : ℝ ↦ y) := by
          filter_upwards [hbdd (X (emb j))] with y hy using hy.1
        have hint0 : ∫ y, y ∂(μK j) = 0 :=
          le_antisymm (hmean_le j) (integral_nonneg_of_ae hnn)
        exact (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hint0
      let E_nz : Set (Fin K → ℝ) := {z | ∃ j : Fin K, z j ≠ 0}
      have hE_nz_m : MeasurableSet E_nz := by
        have hun : E_nz = ⋃ j : Fin K, (fun z : Fin K → ℝ ↦ z j) ⁻¹' ({0} : Set ℝ)ᶜ := by
          ext z; simp [E_nz]
        rw [hun]
        exact MeasurableSet.iUnion fun j ↦
          (measurableSet_singleton (0 : ℝ)).compl.preimage (measurable_pi_apply j)
      have hnz_zero : (Measure.pi μK) E_nz = 0 := by
        have hun : E_nz = ⋃ j : Fin K, {z : Fin K → ℝ | z j ≠ 0} := by ext z; simp [E_nz]
        rw [hun]
        refine measure_iUnion_null fun j ↦ ?_
        have hmp := (measurePreserving_eval μK j).map_eq
        have hpre : {z : Fin K → ℝ | z j ≠ 0} = Function.eval j ⁻¹' ({0} : Set ℝ)ᶜ := rfl
        rw [hpre, ← Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton _).compl,
          hmp]
        exact ae_iff.mp (hzero_each j)
      have hsub_nz : {y : Fin n → ℝ | pCheckGen x 0 ν (fun i ↦ (X i, y i)) ≤ α} ⊆
          proj ⁻¹' E_nz := by
        intro y hy
        by_contra hnot
        have hz0 : ∀ j : Fin K, y (emb j) = 0 := by
          simp only [Set.mem_preimage, E_nz, Set.mem_ofPred_eq, not_exists, not_not] at hnot
          exact hnot
        rw [Set.mem_ofPred_eq, pCheckGen_def, sampleCovariates_mk] at hy
        have hcnt_eq : lowerCount x X = K := (length_orderedLowerIndex x X).symm
        have hcnt_ne : lowerCount x X ≠ 0 := hcnt_eq ▸ hK0
        simp only [hcnt_ne, ↓reduceDIte] at hy
        have h1_le : 1 ≤ ((Finset.Icc 1 (lowerCount x X)).inf'
            (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr hcnt_ne))
            (fun k ↦ pCheckGenTerm x 0 ν (fun i ↦ (X i, y i)) k)) ⊓ 1 := by
          refine le_inf (Finset.le_inf' _ _ fun k hk ↦ ?_) le_rfl
          have hkK : k ≤ K := hcnt_eq ▸ (Finset.mem_Icc.mp hk).2
          have hs0 : checkSum x (fun i ↦ (X i, y i)) k = 0 := by
            rw [checkSum_def]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hjK : j < K := lt_of_lt_of_le (Finset.mem_range.mp hj) hkK
            rw [concomitantResponse_def, sampleCovariates_mk, List.getElem?_eq_getElem hjK]
            exact hz0 ⟨j, hjK⟩
          rw [pCheckGenTerm_def]
          simp only [hs0, Real.rpow_zero, sub_zero, one_mul, Real.one_rpow]
          set den := ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) ^ (k : ℝ) ∂ν
          by_cases hd : den ≤ 0
          · rw [ite_eq_left hd]
          · push Not at hd
            rw [ite_eq_right (not_le.mpr hd), le_div_iff₀ hd, one_mul]
            have hf_int : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (k : ℝ)) (Set.Icc 0 1) ν :=
              Integrable.of_mem_Icc 0 1
                (((measurable_const.sub measurable_id).pow_const _).aemeasurable)
                (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
                  ⟨Real.rpow_nonneg (sub_nonneg.mpr ht.2) _,
                    Real.rpow_le_one (sub_nonneg.mpr ht.2) (by linarith [ht.1])
                      (Nat.cast_nonneg k)⟩)
            have hle1 : den ≤ ∫ _t in Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂ν :=
              setIntegral_mono_on hf_int
                (integrableOn_const (hs := (hν.trans_lt ENNReal.one_lt_top).ne))
                measurableSet_Icc fun t ht ↦
                  Real.rpow_le_one (sub_nonneg.mpr ht.2) (by linarith [ht.1]) (Nat.cast_nonneg k)
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hle1
            exact hle1.trans ((ENNReal.toReal_le_toReal (hν.trans_lt ENNReal.one_lt_top).ne
              ENNReal.one_lt_top.ne).mpr hν |>.trans_eq ENNReal.toReal_one)
        linarith [hy, h1_le, hα.2]
      have hmeas0 : (Measure.pi fun i : Fin n ↦ P.cond (X i))
          {y : Fin n → ℝ | pCheckGen x 0 ν (fun i ↦ (X i, y i)) ≤ α} = 0 :=
        le_antisymm ((measure_mono hsub_nz).trans_eq
          (by rw [← Measure.map_apply hproj_m hE_nz_m, hmap_proj, hnz_zero])) zero_le
      simp [Measure.real, hmeas0, hα.1.le]
    · have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
      let stepLR : ℝ → ℝ → ℝ≥0∞ := fun t y ↦
        if y ∈ Set.Icc (0 : ℝ) 1 then
          ENNReal.ofReal ((1 - t) / (1 - τ)) ^ (1 - y) * ENNReal.ofReal (t / τ) ^ y
        else 0
      have hstepLR_m : Measurable (Function.uncurry stepLR) := by
        have hS : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1} :=
          measurableSet_Icc.preimage measurable_snd
        have hbody : Measurable fun p : ℝ × ℝ ↦
            ENNReal.ofReal ((1 - p.1) / (1 - τ)) ^ (1 - p.2) *
              ENNReal.ofReal (p.1 / τ) ^ p.2 :=
          ((((measurable_const.sub measurable_fst).div_const _).ennreal_ofReal).pow
            (measurable_const.sub measurable_snd)).mul
            (((measurable_fst.div_const _).ennreal_ofReal).pow measurable_snd)
        exact Measurable.ite hS hbody measurable_const
      let ν₀ := ν.restrict (Set.Icc τ 1)
      let M : ∀ k : ℕ, k ≤ K → (Fin K → ℝ) → ℝ≥0∞ := fun k hk z ↦
        ∫⁻ t, (∏ j : Fin k, stepLR t (z ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) ∂ν₀
      have hM_meas : ∀ (k : ℕ) (hk : k ≤ K), Measurable (M k hk) := fun k hk ↦ by
        have hprod_m : Measurable (Function.uncurry fun (z : Fin K → ℝ) (t : ℝ) ↦
            ∏ j : Fin k, stepLR t (z ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) := by
          refine Finset.measurable_prod _ fun j _ ↦ ?_
          let idx : Fin K := ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
          have hz_m : Measurable (fun p : (Fin K → ℝ) × ℝ ↦ p.1 idx) :=
            (measurable_pi_apply idx).comp measurable_fst
          exact hstepLR_m.comp (measurable_snd.prodMk hz_m)
        exact hprod_m.lintegral_prod_right'
      have hM_dep : ∀ (k : ℕ) (hk : k ≤ K) (z₁ z₂ : Fin K → ℝ),
          (∀ j : Fin K, j.val < k → z₁ j = z₂ j) → M k hk z₁ = M k hk z₂ :=
        fun k hk z₁ z₂ h ↦ by
          dsimp only [M]
          congr 1; ext t
          exact Finset.prod_congr rfl fun j _ ↦ by rw [h ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ j.isLt]
      have hstep_single : ∀ (j : Fin K) {t : ℝ}, t ∈ Set.Icc τ 1 →
          ∫⁻ y : ℝ, stepLR t y ∂(μK j) ≤ 1 := fun j {t} ht ↦ by
        have hb_ae := hbdd (X (emb j))
        have hae_le : (fun y : ℝ ↦ stepLR t y) ≤ᵐ[μK j]
            fun y ↦ ENNReal.ofReal ((1 - y) * ((1 - t) / (1 - τ)) + y * (t / τ)) := by
          filter_upwards [hb_ae] with y hy
          dsimp only [stepLR]
          rw [ite_eq_left hy]
          have ha_nn : 0 ≤ (1 - t) / (1 - τ) := div_nonneg (sub_nonneg.mpr ht.2) h1τ.le
          have hb_nn : 0 ≤ t / τ := div_nonneg (hτ_pos.le.trans ht.1) hτ_pos.le
          rw [ENNReal.ofReal_rpow_of_nonneg ha_nn (sub_nonneg.mpr hy.2),
            ENNReal.ofReal_rpow_of_nonneg hb_nn hy.1,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg ha_nn _)]
          exact ENNReal.ofReal_le_ofReal
            (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hy.2) hy.1 ha_nn hb_nn
              (sub_add_cancel 1 y))
        refine (lintegral_mono_ae hae_le).trans ?_
        have ha_nn : 0 ≤ (1 - t) / (1 - τ) := div_nonneg (sub_nonneg.mpr ht.2) h1τ.le
        have hb_nn : 0 ≤ t / τ := div_nonneg (hτ_pos.le.trans ht.1) hτ_pos.le
        have hint_id : Integrable (fun y : ℝ ↦ y) (μK j) :=
          Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable hb_ae
        have hint_1sub : Integrable (fun y : ℝ ↦ 1 - y) (μK j) :=
          (integrable_const (1 : ℝ)).sub hint_id
        have hint_l1 : Integrable (fun y : ℝ ↦ (1 - y) * ((1 - t) / (1 - τ))) (μK j) :=
          hint_1sub.mul_const _
        have hint_l2 : Integrable (fun y : ℝ ↦ y * (t / τ)) (μK j) :=
          hint_id.mul_const _
        have hint_lin : Integrable
            (fun y : ℝ ↦ (1 - y) * ((1 - t) / (1 - τ)) + y * (t / τ)) (μK j) :=
          hint_l1.add hint_l2
        have hlin_nn : 0 ≤ᵐ[μK j]
            fun y : ℝ ↦ (1 - y) * ((1 - t) / (1 - τ)) + y * (t / τ) := by
          filter_upwards [hb_ae] with y hy using
            add_nonneg (mul_nonneg (sub_nonneg.mpr hy.2) ha_nn) (mul_nonneg hy.1 hb_nn)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_lin hlin_nn]
        have hint_eq : (∫ y : ℝ, ((1 - y) * ((1 - t) / (1 - τ)) + y * (t / τ)) ∂(μK j)) =
            (1 - ∫ y, y ∂(μK j)) * ((1 - t) / (1 - τ)) + (∫ y, y ∂(μK j)) * (t / τ) := by
          rw [integral_add hint_l1 hint_l2, integral_mul_const, integral_mul_const,
            integral_sub (integrable_const (1 : ℝ)) hint_id,
            integral_const, probReal_univ, smul_eq_mul, one_mul]
        rw [hint_eq, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        set mj := ∫ y, y ∂(μK j)
        have hmj_le : mj ≤ τ := hmean_le j
        have hdiff_nn : 0 ≤ (t - τ) * (τ - mj) / (τ * (1 - τ)) :=
          div_nonneg (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hmj_le))
            (mul_nonneg hτ_pos.le h1τ.le)
        have hid : 1 - ((1 - mj) * ((1 - t) / (1 - τ)) + mj * (t / τ)) =
            (t - τ) * (τ - mj) / (τ * (1 - τ)) := by
          field_simp [hτ_pos.ne', h1τ.ne']
          ring
        linarith
      have hM_step : ∀ (k : ℕ) (hk : k < K) (z : Fin K → ℝ),
          ∫⁻ y : ℝ, M (k + 1) hk (Function.update z ⟨k, hk⟩ y) ∂(μK ⟨k, hk⟩) ≤ M k hk.le z :=
        fun k hk z ↦ by
          dsimp only [M]
          have hf_m : Measurable (Function.uncurry fun (y : ℝ) (t : ℝ) ↦
              ∏ j : Fin (k + 1),
                stepLR t (Function.update z ⟨k, hk⟩ y ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) := by
            refine Finset.measurable_prod _ fun j _ ↦ ?_
            let idx : Fin K := ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
            have hupd_m : Measurable (fun p : ℝ × ℝ ↦ Function.update z ⟨k, hk⟩ p.1 idx) := by
              by_cases hidx : idx = ⟨k, hk⟩
              · rw [hidx]; simp only [Function.update_self]; exact measurable_fst
              · simp only [Function.update_of_ne hidx]; exact measurable_const
            exact hstepLR_m.comp (measurable_snd.prodMk hupd_m)
          rw [lintegral_lintegral_swap hf_m.aemeasurable]
          refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_)
          have hsplit : ∀ y : ℝ,
              (∏ j : Fin (k + 1),
                stepLR t (Function.update z ⟨k, hk⟩ y ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) =
              (∏ j : Fin k, stepLR t (z ⟨j.val, lt_of_lt_of_le j.isLt hk.le⟩)) * stepLR t y :=
            fun y ↦ by
              rw [Fin.prod_univ_castSucc]
              simp only [Fin.val_castSucc, Fin.val_last, Function.update_self]
              congr 1
              refine Finset.prod_congr rfl fun j _ ↦ ?_
              have hne : (⟨j.val, lt_of_lt_of_le j.isLt hk.le⟩ : Fin K) ≠ ⟨k, hk⟩ :=
                Fin.ne_of_val_ne j.isLt.ne
              rw [Function.update_of_ne hne y z]
          simp_rw [hsplit]
          have hst_m : Measurable (fun y : ℝ ↦ stepLR t y) :=
            hstepLR_m.comp (measurable_const.prodMk measurable_id)
          rw [lintegral_const_mul _ hst_m]
          exact mul_le_of_le_one_right' (hstep_single ⟨k, hk⟩ ht)
      let c_thr : ℝ≥0∞ := ENNReal.ofReal (1 / α)
      have hville := mul_measure_pi_exists_ge_le μK M hM_meas hM_dep hM_step c_thr
      have hM0_le : M 0 (Nat.zero_le K) (fun _ ↦ 0) ≤ 1 := by
        dsimp only [M, ν₀]
        simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul,
          Measure.restrict_apply_univ]
        exact hν
      have hville1 := hville.trans hM0_le
      let E_ville : Set (Fin K → ℝ) := {z | ∃ (k : ℕ) (hk : k ≤ K), c_thr ≤ M k hk z}
      have hE_ville_m : MeasurableSet E_ville := by
        have hun : E_ville = ⋃ k : Fin (K + 1),
            {z | c_thr ≤ M k.val (Nat.le_of_lt_succ k.isLt) z} := by
          ext z; simp only [E_ville, Set.mem_ofPred_eq, Set.mem_iUnion]
          exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, h⟩,
            fun ⟨k, h⟩ ↦ ⟨k.val, Nat.le_of_lt_succ k.isLt, h⟩⟩
        rw [hun]
        exact MeasurableSet.iUnion fun k ↦
          measurableSet_le measurable_const (hM_meas k.val (Nat.le_of_lt_succ k.isLt))
      let E_out : Set (Fin K → ℝ) := ({z : Fin K → ℝ | ∀ j : Fin K, z j ∈ Set.Icc (0 : ℝ) 1})ᶜ
      have hE_out_m : MeasurableSet E_out := by
        have heq : E_out =
            (⋂ j : Fin K, (fun z : Fin K → ℝ ↦ z j) ⁻¹' Set.Icc (0 : ℝ) 1)ᶜ := by
          ext z; simp [E_out]
        rw [heq]
        exact (MeasurableSet.iInter fun j ↦
          measurableSet_Icc.preimage (measurable_pi_apply j)).compl
      have hout_zero : (Measure.pi μK) E_out = 0 :=
        measure_pi_compl_Icc_zero μK fun j ↦ hbdd (X (emb j))
      have hsub_ev : {y : Fin n → ℝ | pCheckGen x τ ν (fun i ↦ (X i, y i)) ≤ α} ⊆
          proj ⁻¹' (E_ville ∪ E_out) := by
        intro y hy
        rw [Set.mem_ofPred_eq] at hy
        let z := proj y
        by_cases hout : z ∈ E_out
        · exact Or.inr hout
        · refine Or.inl ?_
          have hz_in : ∀ j : Fin K, z j ∈ Set.Icc (0 : ℝ) 1 := by
            simpa [E_out] using hout
          have hcnt_eq : lowerCount x X = K := (length_orderedLowerIndex x X).symm
          have hcnt_ne : lowerCount x X ≠ 0 := hcnt_eq ▸ hK0
          rw [pCheckGen_def, sampleCovariates_mk] at hy
          simp only [hcnt_ne, ↓reduceDIte] at hy
          have hmin_le : (Finset.Icc 1 (lowerCount x X)).inf'
              (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr hcnt_ne))
              (fun k ↦ pCheckGenTerm x τ ν (fun i ↦ (X i, y i)) k) ≤ α := by
            rcases min_cases
              ((Finset.Icc 1 (lowerCount x X)).inf'
                (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr hcnt_ne))
                (fun k ↦ pCheckGenTerm x τ ν (fun i ↦ (X i, y i)) k)) 1 with ⟨h, _⟩ | ⟨h, _⟩
            · exact h ▸ hy
            · linarith [h ▸ hy, hα.2]
          obtain ⟨k, hk_mem, hk_le⟩ := (Finset.inf'_le_iff _).mp hmin_le
          obtain ⟨_, hkK⟩ := Finset.mem_Icc.mp (hcnt_eq ▸ hk_mem)
          let 𝒟y : Sample d n := fun i ↦ (X i, y i)
          let zAt : ℕ → ℝ := fun j ↦ if hj : j < K then z ⟨j, hj⟩ else 0
          have hzAt_in : ∀ j < k, zAt j ∈ Set.Icc (0 : ℝ) 1 := fun j hj ↦ by
            have hjK : j < K := lt_of_lt_of_le hj hkK
            simp only [zAt, hjK, ↓reduceDIte]
            exact hz_in ⟨j, hjK⟩
          have hs_eq : checkSum x 𝒟y k = ∑ j ∈ Finset.range k, zAt j := by
            rw [checkSum_def]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjK : j < K := lt_of_lt_of_le (Finset.mem_range.mp hj) hkK
            rw [concomitantResponse_def, sampleCovariates_mk, List.getElem?_eq_getElem hjK]
            simp [zAt, hjK, z, proj, emb, 𝒟y]
          rw [pCheckGenTerm_def] at hk_le
          dsimp only at hk_le
          set s := checkSum x 𝒟y k
          set num := τ ^ s * (1 - τ) ^ ((k : ℝ) - s)
          set den := ∫ t in Set.Icc τ 1, t ^ s * (1 - t) ^ ((k : ℝ) - s) ∂ν
          have hden_not_le : ¬(den ≤ 0) := fun hd ↦ by rw [ite_eq_left hd] at hk_le; linarith [hα.2]
          rw [ite_eq_right hden_not_le] at hk_le
          have hden_pos : 0 < den := not_le.mp hden_not_le
          have hnum_pos : 0 < num :=
            mul_pos (Real.rpow_pos_of_pos hτ_pos _) (Real.rpow_pos_of_pos h1τ _)
          have hlr_ge : 1 / α ≤ den / num := by
            have hp_inv := inv_anti₀ (div_pos hnum_pos hden_pos) hk_le
            rw [inv_div] at hp_inv
            rwa [one_div]
          refine ⟨k, hkK, ?_⟩
          have hM_eq : M k hkK z = ENNReal.ofReal (den / num) := by
            dsimp only [M, ν₀]
            have hpt : ∀ t ∈ Set.Icc τ 1,
                (∏ j : Fin k, stepLR t (z ⟨j.val, lt_of_lt_of_le j.isLt hkK⟩)) =
                  ENNReal.ofReal ((t ^ s * (1 - t) ^ ((k : ℝ) - s)) / num) := fun t ht ↦ by
              have h1 : (∏ j : Fin k, stepLR t (z ⟨j.val, lt_of_lt_of_le j.isLt hkK⟩)) =
                  ∏ j ∈ Finset.range k,
                    (ENNReal.ofReal ((1 - t) / (1 - τ)) ^ (1 - zAt j) *
                      ENNReal.ofReal (t / τ) ^ (zAt j)) := by
                rw [← Fin.prod_univ_eq_prod_range]
                refine Finset.prod_congr rfl fun j _ ↦ ?_
                have hjK : j.val < K := lt_of_lt_of_le j.isLt hkK
                have hzj : zAt j.val = z ⟨j.val, hjK⟩ := by simp [zAt, hjK]
                rw [hzj]
                dsimp only [stepLR]
                rw [ite_eq_left (hz_in ⟨j.val, hjK⟩)]
              rw [h1, bdd_step_lr_prod_eq hτ_pos hτ.2 ht zAt hzAt_in, ← hs_eq]
            rw [setLIntegral_congr_fun measurableSet_Icc hpt]
            have hs_bounds : 0 ≤ s ∧ s ≤ (k : ℝ) := by
              rw [hs_eq]
              exact ⟨Finset.sum_nonneg fun j hj ↦ (hzAt_in j (Finset.mem_range.mp hj)).1,
                (Finset.sum_le_sum fun j hj ↦
                  (hzAt_in j (Finset.mem_range.mp hj)).2).trans_eq (by simp)⟩
            have hf_int : IntegrableOn
                (fun t : ℝ ↦ (t ^ s * (1 - t) ^ ((k : ℝ) - s)) / num) (Set.Icc τ 1) ν := by
              refine (Integrable.of_mem_Icc 0 1 ?_
                (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_)).div_const num
              · exact (((measurable_id.pow_const s).mul
                  ((measurable_const.sub measurable_id).pow_const _)).aemeasurable)
              · exact ⟨mul_nonneg (Real.rpow_nonneg (hτ_pos.le.trans ht.1) _)
                    (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _),
                  (mul_le_mul (Real.rpow_le_one (hτ_pos.le.trans ht.1) ht.2 hs_bounds.1)
                    (Real.rpow_le_one (sub_nonneg.mpr ht.2) (by linarith [hτ_pos, ht.1])
                      (sub_nonneg.mpr hs_bounds.2))
                    (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _) zero_le_one).trans_eq (one_mul 1)⟩
            have hf_nn : 0 ≤ᵐ[ν.restrict (Set.Icc τ 1)]
                fun t : ℝ ↦ (t ^ s * (1 - t) ^ ((k : ℝ) - s)) / num :=
              ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
                div_nonneg (mul_nonneg (Real.rpow_nonneg (hτ_pos.le.trans ht.1) _)
                  (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)) hnum_pos.le
            rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn, integral_div]
          rw [hM_eq]
          exact ENNReal.ofReal_le_ofReal hlr_ge
      have hpull : (Measure.pi fun i : Fin n ↦ P.cond (X i))
            {y : Fin n → ℝ | pCheckGen x τ ν (fun i ↦ (X i, y i)) ≤ α} ≤
          (Measure.pi μK) E_ville := by
        calc (Measure.pi fun i : Fin n ↦ P.cond (X i))
              {y : Fin n → ℝ | pCheckGen x τ ν (fun i ↦ (X i, y i)) ≤ α}
            ≤ (Measure.pi fun i : Fin n ↦ P.cond (X i)) (proj ⁻¹' (E_ville ∪ E_out)) :=
              measure_mono hsub_ev
          _ = (Measure.pi μK) (E_ville ∪ E_out) := by
              rw [← Measure.map_apply hproj_m (hE_ville_m.union hE_out_m), hmap_proj]
          _ ≤ (Measure.pi μK) E_ville + (Measure.pi μK) E_out := measure_union_le _ _
          _ = (Measure.pi μK) E_ville := by rw [hout_zero, add_zero]
      have h1α_pos : 0 < 1 / α := one_div_pos.mpr hα.1
      have hmul_le : ENNReal.ofReal (1 / α) *
          (Measure.pi fun i : Fin n ↦ P.cond (X i))
            {y : Fin n → ℝ | pCheckGen x τ ν (fun i ↦ (X i, y i)) ≤ α} ≤ 1 :=
        (mul_le_mul_right hpull c_thr).trans hville1
      have hfin : ENNReal.ofReal (1 / α) *
          (Measure.pi fun i : Fin n ↦ P.cond (X i))
            {y : Fin n → ℝ | pCheckGen x τ ν (fun i ↦ (X i, y i)) ≤ α} ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      have hreal := (ENNReal.toReal_le_toReal hfin ENNReal.one_lt_top.ne).mpr hmul_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1α_pos.le, ENNReal.toReal_one,
        ← Measure.real] at hreal
      nlinarith [mul_le_mul_of_nonneg_left hreal hα.1.le, one_div_mul_cancel hα.1.ne']

/-- Repaired conditional super-uniformity of the literal-`n` exponent variant
`pCheckGenLiteralN`. -/
theorem condSampleMeasure_pCheckGenLiteralN_le_le {d n : ℕ} {x : Fin d → ℝ} {τ α : ℝ}
    (hτ : τ ∈ Set.Ico (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ν : Measure ℝ) (hν : ν (Set.Icc τ 1) ≤ 1)
    {P : CovariateResponseLaw d} (hP : IsJointProbLaw P)
    (hbdd : ∀ z : Fin d → ℝ, ∀ᵐ y ∂(P.cond z), y ∈ Set.Icc (0 : ℝ) 1)
    (hnull : ∀ z : Fin d → ℝ, z ≤ x → P.regFun z ≤ τ)
    (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).real {𝒟 : Sample d n | pCheckGenLiteralN x τ ν 𝒟 ≤ α} ≤ α := by
  let _ : IsFiniteMeasure (ν.restrict (Set.Icc τ 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hν.trans_lt ENNReal.one_lt_top⟩
  let _ : ∀ i : Fin n, IsProbabilityMeasure (P.cond (X i)) :=
    fun i ↦ hP.isProbabilityMeasure_cond (X i)
  have hbdd_ae : ∀ᵐ 𝒟 ∂(P.condSampleMeasure X), ∀ i : Fin n, (𝒟 i).2 ∈ Set.Icc (0 : ℝ) 1 := by
    have hm : MeasurableSet {𝒟 : Sample d n | ∀ i : Fin n, (𝒟 i).2 ∈ Set.Icc (0 : ℝ) 1} := by
      have heq : {𝒟 : Sample d n | ∀ i : Fin n, (𝒟 i).2 ∈ Set.Icc (0 : ℝ) 1} =
          ⋂ i : Fin n, {𝒟 : Sample d n | (𝒟 i).2 ∈ Set.Icc (0 : ℝ) 1} := by ext 𝒟; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_Icc.preimage (measurable_snd.comp (measurable_pi_apply i))
    rw [ae_iff]
    change (P.condSampleMeasure X)
      ({𝒟 : Sample d n | ∀ i : Fin n, (𝒟 i).2 ∈ Set.Icc (0 : ℝ) 1}ᶜ) = 0
    rw [P.condSampleMeasure_apply X hm.compl]
    change (Measure.pi fun i : Fin n ↦ P.cond (X i))
      ({y : Fin n → ℝ | ∀ i : Fin n, y i ∈ Set.Icc (0 : ℝ) 1}ᶜ) = 0
    exact measure_pi_compl_Icc_zero (fun i ↦ P.cond (X i)) fun i ↦ hbdd (X i)
  have hsub_ae : {𝒟 : Sample d n | pCheckGenLiteralN x τ ν 𝒟 ≤ α} ≤ᵐ[P.condSampleMeasure X]
      {𝒟 : Sample d n | pCheckGen x τ ν 𝒟 ≤ α} := by
    filter_upwards [hbdd_ae] with 𝒟 h𝒟 hle
    exact (pCheckGen_le_pCheckGenLiteralN x hτ ν 𝒟 h𝒟).trans hle
  exact (ENNReal.toReal_mono (by
    let _ := hP.isProbabilityMeasure_condSampleMeasure X
    exact measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans
    (condSampleMeasure_pCheckGen_le_le hτ hα ν hν hP hbdd hnull X)

/-- Conditional super-uniformity of the incomplete-beta `p`-value `pCheck` for `τ ∈ [0, 1)` under
`[0, 1]`-bounded conditional responses and dominated regression means `η(z) ≤ τ` for `z ≤ x`. -/
theorem condSampleMeasure_pCheck_le_le {d n : ℕ} {x : Fin d → ℝ} {τ α : ℝ}
    (hτ : τ ∈ Set.Ico (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : CovariateResponseLaw d} (hP : IsJointProbLaw P)
    (hbdd : ∀ z : Fin d → ℝ, ∀ᵐ y ∂(P.cond z), y ∈ Set.Icc (0 : ℝ) 1)
    (hnull : ∀ z : Fin d → ℝ, z ≤ x → P.regFun z ≤ τ)
    (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).real {𝒟 : Sample d n | pCheck x τ 𝒟 ≤ α} ≤ α := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  let ν_unif := ENNReal.ofReal ((1 - τ)⁻¹) • (volume : Measure ℝ).restrict (Set.Icc τ 1)
  have hν_le : ν_unif (Set.Icc τ 1) ≤ 1 := by
    dsimp [ν_unif]
    rw [smul_apply, Measure.restrict_apply_self, Real.volume_Icc, smul_eq_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr h1τ.le), inv_mul_cancel₀ h1τ.ne', ENNReal.ofReal_one]
  have heq : {𝒟 : Sample d n | pCheck x τ 𝒟 ≤ α} =
      {𝒟 : Sample d n | pCheckGen x τ ν_unif 𝒟 ≤ α} := by
    ext 𝒟; dsimp only [Set.mem_ofPred_eq, ν_unif]; rw [pCheckGen_unif_eq_pCheck x hτ 𝒟]
  rw [heq]
  exact condSampleMeasure_pCheckGen_le_le hτ hα ν_unif hν_le hP hbdd hnull X

/-- Conditional super-uniformity of the literal-`n` incomplete-beta `p`-value `pCheckLiteralN`. -/
theorem condSampleMeasure_pCheckLiteralN_le_le {d n : ℕ} {x : Fin d → ℝ} {τ α : ℝ}
    (hτ : τ ∈ Set.Ico (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : CovariateResponseLaw d} (hP : IsJointProbLaw P)
    (hbdd : ∀ z : Fin d → ℝ, ∀ᵐ y ∂(P.cond z), y ∈ Set.Icc (0 : ℝ) 1)
    (hnull : ∀ z : Fin d → ℝ, z ≤ x → P.regFun z ≤ τ)
    (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).real {𝒟 : Sample d n | pCheckLiteralN x τ 𝒟 ≤ α} ≤ α := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  let ν_unif := ENNReal.ofReal ((1 - τ)⁻¹) • (volume : Measure ℝ).restrict (Set.Icc τ 1)
  have hν_le : ν_unif (Set.Icc τ 1) ≤ 1 := by
    dsimp [ν_unif]
    rw [smul_apply, Measure.restrict_apply_self, Real.volume_Icc, smul_eq_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr h1τ.le), inv_mul_cancel₀ h1τ.ne', ENNReal.ofReal_one]
  have heq : {𝒟 : Sample d n | pCheckLiteralN x τ 𝒟 ≤ α} =
      {𝒟 : Sample d n | pCheckGenLiteralN x τ ν_unif 𝒟 ≤ α} := by
    ext 𝒟
    dsimp only [Set.mem_ofPred_eq, ν_unif]
    rw [pCheckGenLiteralN_unif_eq_pCheckLiteralN x hτ 𝒟]
  rw [heq]
  exact condSampleMeasure_pCheckGenLiteralN_le_le hτ hα ν_unif hν_le hP hbdd hnull X

/-- Conditional validity of `pCheck` across `classBddUpp d τ` at any `x ∉ superLevelSet τ P.regFun`
for `τ ∈ [0, 1)`. -/
theorem condSampleMeasure_pCheck_le_le_of_mem_classBddUpp {d n : ℕ} {x : Fin d → ℝ} {τ α : ℝ}
    (hτ : τ ∈ Set.Ico (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : CovariateResponseLaw d} (hP : P ∈ classBddUpp d τ)
    (hx : x ∉ superLevelSet τ P.regFun) (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).real {𝒟 : Sample d n | pCheck x τ 𝒟 ≤ α} ≤ α := by
  obtain ⟨hP_prob, hUpp, hbdd⟩ := mem_classBddUpp_iff.mp hP
  refine condSampleMeasure_pCheck_le_le hτ hα hP_prob hbdd (fun z hzx ↦ ?_) X
  by_contra hlt; push Not at hlt
  exact hx (hUpp hzx (mem_superLevelSet_iff.mpr hlt.le))

/-- Conditional validity of `pCheck` across `classBdd d` whenever `P.regFun x < τ` and
`τ ∈ [0, 1)`. -/
theorem condSampleMeasure_pCheck_le_le_of_mem_classBdd {d n : ℕ} {x : Fin d → ℝ} {τ α : ℝ}
    (hτ : τ ∈ Set.Ico (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : CovariateResponseLaw d} (hP : P ∈ classBdd d)
    (hx : P.regFun x < τ) (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).real {𝒟 : Sample d n | pCheck x τ 𝒟 ≤ α} ≤ α :=
  condSampleMeasure_pCheck_le_le_of_mem_classBddUpp hτ hα
    (classBdd_subset_classBddUpp d τ hP) (by simp [mem_superLevelSet_iff, not_le.mpr hx]) X

/-- Bounded-response ISS selection set constructed with `pCheck`. -/
def issCheckSelectionSet {d n m : ℕ} (τ α : ℝ) (hm : m ≤ n) (𝒟 : Sample d n) :
    Set (Fin d → ℝ) :=
  pValSelectionSet (fun x 𝒟' ↦ pCheck x τ 𝒟') α hm 𝒟

lemma issCheckSelectionSet_def {d n m : ℕ} (τ α : ℝ) (hm : m ≤ n) (𝒟 : Sample d n) :
    issCheckSelectionSet τ α hm 𝒟 = pValSelectionSet (fun x 𝒟' ↦ pCheck x τ 𝒟') α hm 𝒟 := by rfl

/-- Type I error control of `issCheckSelectionSet` across `classBddUpp d τ` for `τ ∈ [0, 1)`. -/
theorem issCheckSelectionSet_mem_typeIControlSets_classBddUpp {d n m : ℕ} {τ α : ℝ}
    (hm : m ≤ n) (hτ : τ ∈ Set.Ico (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    issCheckSelectionSet (d := d) (n := n) (m := m) τ α hm ∈
      typeIControlSets n τ α (classBddUpp d τ) := by
  rw [funext (issCheckSelectionSet_def τ α hm)]
  exact pValSelectionSet_mem_typeIControlSets hm hα
    (fun x ↦ measurable_pCheck x τ)
    (fun j ↦ measurable_pCheck_samplePoint (Fin.castLE hm j) τ)
    (fun _ hP ↦ (mem_classBddUpp_iff.mp hP).1)
    (fun _ hP ↦ (mem_classBddUpp_iff.mp hP).2.1)
    (fun _ hP _ hx X _ ht ↦ condSampleMeasure_pCheck_le_le_of_mem_classBddUpp hτ ht hP hx X)

/-- Type I error control of `issCheckSelectionSet` across `classBdd d` for `τ ∈ [0, 1)`. -/
theorem issCheckSelectionSet_mem_typeIControlSets_classBdd {d n m : ℕ} {τ α : ℝ}
    (hm : m ≤ n) (hτ : τ ∈ Set.Ico (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    issCheckSelectionSet (d := d) (n := n) (m := m) τ α hm ∈
      typeIControlSets n τ α (classBdd d) :=
  typeIControlSets_antitone τ α (classBdd_subset_classBddUpp d τ)
    (issCheckSelectionSet_mem_typeIControlSets_classBddUpp hm hτ hα)

end

end Papers.arxiv_2305_04852
