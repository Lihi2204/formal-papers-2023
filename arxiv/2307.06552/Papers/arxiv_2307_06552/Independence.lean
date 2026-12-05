module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ante Bing, Donna Spiegelman, Daniel Nevo,
   Judith J. Lok, "Learn-As-you-GO (LAGO) Trials: Optimizing Treatments and Preventing Trial
   Failure Through Ongoing Learning", arXiv:2307.06552 (v1), https://arxiv.org/abs/2307.06552.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Conditional
public import TauCeti.Probability.Independence.Conditional
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Stage Error Independence and Distributional Invariance for LAGO Trials

This module formalizes the probabilistic independence and distributional invariance foundations
for multi-stage Learn-As-you-GO (LAGO) trials from Bing, Spiegelman, Nevo, and Lok
(`arXiv:2307.06552v1`).

In a $K$-stage LAGO trial, recommended interventions $\boldsymbol{X}_j^{(k, \bar{n}_{k-})}$
depend on outcomes from earlier stages $1, \dots, k-1$, inducing dependence across stages.
Under the LAGO conditional independence assumption (Assumption 2 / Assumption 7) and invariant
conditional error law assumption (Assumption 5), each stage-$k$ error vector is unconditionally
independent of all actual interventions up to and including stage $k$, stage error vectors are
mutually independent across all stages and patients, and replacing stage-$k$ errors by independent
counterfactual errors preserves the joint distribution with actual interventions.

## Main declarations

* `Papers.arxiv_2307_06552.map_eq_of_condExp_eq_const`: equality of marginal law to `ν` when
  conditional expectations of indicators given a sub-σ-algebra are constant `ν.real s`.
* `Papers.arxiv_2307_06552.indepFun_of_condIndep_of_condExp_eq_const`: one-step unconditional
  independence `IndepFun E (fun ω ↦ (H ω, X ω)) P` from conditional independence given `X`
  together with a constant conditional law for `E` given `X`.
* `Papers.arxiv_2307_06552.finCastPred`: canonical embedding `Fin k → Fin K` for `k : Fin K`.
* `Papers.arxiv_2307_06552.indepFun_stageError_prefixInterventions`: stage-$k$ error vector `E k`
  is unconditionally independent of all actual interventions `(A 0, ..., A k)` up to stage $k$.
* `Papers.arxiv_2307_06552.iIndepFun_stages_of_condIndep`: mutual independence `iIndepFun E P` of
  all $K$ stage error vectors and identification of their marginal product laws `Measure.pi (ν k)`.
* `Papers.arxiv_2307_06552.iIndepFun_all_errors`: full patient-level mutual independence across
  all stages $k$, centers $j$, and patients $i$.
* `Papers.arxiv_2307_06552.map_prefixInterventions_stageError_eq_prod`: distributional invariance
  under replacing stage-$k$ errors by independent counterfactual errors.

## Source correspondence

From `arXiv:2307.06552v1` (`main.tex`):

* Section 2, Assumption `\label{main_assum_1}` and Assumption `\label{ind_error}`, and
  Appendix D, Assumption `\label{k>3_main_assum_1_1}`:
  `map_eq_of_condExp_eq_const`, `indepFun_of_condIndep_of_condExp_eq_const`,
  `indepFun_stageError_prefixInterventions`, `iIndepFun_stages_of_condIndep`,
  `iIndepFun_all_errors`, and `map_prefixInterventions_stageError_eq_prod`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2307_06552

section StageIndependence

/-- If the conditional expectation of `1_s ∘ E` given a sub-σ-algebra `m'` is a.e. equal to the
constant `ν.real s` for every measurable set `s`, then `Measure.map E P = ν`. -/
private lemma map_eq_of_condExp_sub_eq_const {Ω γ : Type*} (m' : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm' : m' ≤ mΩ) {E : Ω → γ} {ν : Measure γ} [IsProbabilityMeasure ν] (hE : Measurable E)
    (hCondLaw : ∀ s : Set γ, MeasurableSet s →
      P[s.indicator (fun _ ↦ (1 : ℝ)) ∘ E | m'] =ᵐ[P] fun _ ↦ ν.real s) :
    Measure.map E P = ν := by
  refine Measure.ext fun s hs ↦ ?_
  have hcomp : s.indicator (fun _ ↦ (1 : ℝ)) ∘ E = (E ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : E ω ∈ s
    · have hω' : ω ∈ E ⁻¹' s := hω
      rw [Function.comp_apply, Set.indicator_of_mem hω, Set.indicator_of_mem hω']
    · have hω' : ω ∉ E ⁻¹' s := hω
      rw [Function.comp_apply, Set.indicator_of_notMem hω, Set.indicator_of_notMem hω']
  have hIntCond : ∫ ω, P[(E ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | m'] ω ∂P =
      ∫ ω, (E ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
    integral_condExp hm'
  have hConst : ∫ ω, P[(E ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | m'] ω ∂P = ν.real s := by
    rw [← hcomp, integral_congr_ae (hCondLaw s hs)]
    simp
  have hReal : (Measure.map E P).real s = ν.real s := by
    rw [Measure.real_def, Measure.map_apply hE hs, ← hConst, hIntCond,
      integral_indicator (hE hs), setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have hFinMap : Measure.map E P s ≠ ⊤ := measure_ne_top (Measure.map E P) s
  have hFinNu : ν s ≠ ⊤ := measure_ne_top ν s
  rw [← ENNReal.ofReal_toReal hFinMap, ← ENNReal.ofReal_toReal hFinNu]
  exact congrArg ENNReal.ofReal hReal

/-- **Marginal law from constant conditional expectation.** If for every measurable set `s` in
`γ`, the conditional expectation `P[1_s ∘ E | comap X]` equals `ν.real s` almost everywhere, then
the pushforward law `Measure.map E P` equals `ν`. -/
theorem map_eq_of_condExp_eq_const {Ω α γ : Type*} {mΩ : MeasurableSpace Ω}
    [mα : MeasurableSpace α] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {E : Ω → γ} {ν : Measure γ} [IsProbabilityMeasure ν]
    (hX : Measurable X) (hE : Measurable E)
    (hCondLaw : ∀ s : Set γ, MeasurableSet s →
      P[s.indicator (fun _ ↦ (1 : ℝ)) ∘ E | mα.comap X] =ᵐ[P] fun _ ↦ ν.real s) :
    Measure.map E P = ν :=
  map_eq_of_condExp_sub_eq_const (mα.comap X) hX.comap_le hE hCondLaw

/-- Two sub-σ-algebras `m₁, m₂` on a probability space are independent whenever they are
conditionally independent given the trivial σ-algebra `⊥`. -/
private lemma indep_of_condIndep_bot {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hCI : CondIndep ⊥ m₁ m₂ bot_le P) :
    Indep m₁ m₂ P := by
  rw [Indep_iff]
  intro t₁ t₂ ht₁ ht₂
  have hce := (condIndep_iff ⊥ m₁ m₂ bot_le hm₁ hm₂ P).1 hCI t₁ t₂ ht₁ ht₂
  simp only [condExp_bot] at hce
  have hconst : P.real (t₁ ∩ t₂) = P.real t₁ * P.real t₂ := by
    have hae : ∀ᵐ _ : Ω ∂P, P.real (t₁ ∩ t₂) = P.real t₁ * P.real t₂ := by
      filter_upwards [hce] with ω hω
      simpa [integral_indicator, hm₁ _ ht₁, hm₂ _ ht₂, (hm₁ _ ht₁).inter (hm₂ _ ht₂),
        Measure.real_def] using hω
    exact hae.exists.elim fun _ hω ↦ hω
  have h12 : P (t₁ ∩ t₂) ≠ ⊤ := measure_ne_top P _
  have h1 : P t₁ ≠ ⊤ := measure_ne_top P _
  have h2 : P t₂ ≠ ⊤ := measure_ne_top P _
  rw [← ENNReal.ofReal_toReal h12, ← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal h2,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact congrArg ENNReal.ofReal hconst

/-- **One-step unconditional independence from conditional independence and invariant conditional
law.** If `H` and `E` are conditionally independent given `X`, and the conditional distribution of
`E` given `X` equals a fixed probability measure `ν`, then `E` is unconditionally independent of
`(H, X)`. -/
theorem indepFun_of_condIndep_of_condExp_eq_const {Ω α β γ : Type*}
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {H : Ω → β} {E : Ω → γ} {ν : Measure γ} [IsProbabilityMeasure ν]
    (hX : Measurable X) (hH : Measurable H) (hE : Measurable E)
    (hCI : CondIndep (mα.comap X) (mβ.comap H) (mγ.comap E) hX.comap_le P)
    (hCondLaw : ∀ s : Set γ, MeasurableSet s →
      P[s.indicator (fun _ ↦ (1 : ℝ)) ∘ E | mα.comap X] =ᵐ[P] fun _ ↦ ν.real s) :
    IndepFun E (fun ω ↦ (H ω, X ω)) P := by
  have hmHX_eq : MeasurableSpace.comap (fun ω ↦ (H ω, X ω)) inferInstance =
      mβ.comap H ⊔ mα.comap X := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · exact @Measurable.comap_le Ω (β × α) (mβ.comap H ⊔ mα.comap X) (mβ.prod mα)
        (fun ω ↦ (H ω, X ω))
        ((Measurable.of_comap_le le_sup_left).prodMk (Measurable.of_comap_le le_sup_right))
    · rw [show H = Prod.fst ∘ (fun ω ↦ (H ω, X ω)) from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
    · rw [show X = Prod.snd ∘ (fun ω ↦ (H ω, X ω)) from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_snd.comap_le
  have hmHX_le : mβ.comap H ⊔ mα.comap X ≤ mΩ := sup_le hH.comap_le hX.comap_le
  have hBotCI : CondIndep ⊥ (mβ.comap H ⊔ mα.comap X) (mγ.comap E) bot_le P := by
    refine TauCeti.Probability.condIndep_of_indicator_condExp_eq hmHX_le bot_le hE.comap_le ?_
    rintro A ⟨s, hs, rfl⟩
    rw [sup_bot_eq]
    have hcomp : (E ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) = s.indicator (fun _ ↦ (1 : ℝ)) ∘ E := by
      ext ω
      simp only [Function.comp_apply]
      rfl
    have hSup : P[(E ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mβ.comap H ⊔ mα.comap X] =ᵐ[P]
        P[(E ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mα.comap X] :=
      TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
        hH.comap_le hX.comap_le hE.comap_le hCI ⟨s, hs, rfl⟩
    have hXeq : P[(E ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mα.comap X] =ᵐ[P]
        fun _ ↦ ν.real s := by
      rw [hcomp]
      exact hCondLaw s hs
    have hBoteq : (fun _ : Ω ↦ ν.real s) =
        P[(E ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | ⊥] := by
      rw [condExp_bot]
      have hMap := map_eq_of_condExp_eq_const hX hE hCondLaw
      have hInt : ∫ ω, (E ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = ν.real s := by
        rw [integral_indicator (hE hs), setIntegral_const, smul_eq_mul, mul_one,
          Measure.real_def, ← Measure.map_apply hE hs, hMap, Measure.real_def]
      simp [hInt]
    exact hSup.trans (hXeq.trans (Filter.EventuallyEq.of_eq hBoteq))
  rw [IndepFun_iff_Indep, hmHX_eq]
  exact (indep_of_condIndep_bot hmHX_le hE.comap_le hBotCI).symm

/-- Canonical embedding `Fin k → Fin K` for `k : Fin K`. -/
def finCastPred {K : ℕ} (k : Fin K) (j : Fin k) : Fin K :=
  ⟨j.1, lt_trans j.isLt k.isLt⟩

/-- A finite sequence of measurable random elements on a probability space is mutually independent
if each coordinate is independent of the prefix of preceding coordinates. -/
private lemma iIndepFun_of_indepFun_prefix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] :
    ∀ {K : ℕ} {γ : Fin K → Type*} [∀ k, MeasurableSpace (γ k)]
      (E : ∀ k : Fin K, Ω → γ k), (∀ k, Measurable (E k)) →
      (∀ k : Fin K, IndepFun (fun ω (j : Fin k) ↦ E (finCastPred k j) ω) (E k) P) →
      iIndepFun E P
  | 0, _, _, _, _, _ => iIndepFun.of_subsingleton
  | K + 1, γ, mγ, E, hE, hPref => by
    let E' : ∀ j : Fin K, Ω → γ j.castSucc := fun j ↦ E j.castSucc
    have hE' : ∀ j : Fin K, Measurable (E' j) := fun j ↦ hE j.castSucc
    have hPref' : ∀ j : Fin K,
        IndepFun (fun ω (i : Fin j) ↦ E' (finCastPred j i) ω) (E' j) P :=
      fun j ↦ hPref j.castSucc
    have hIndep' : iIndepFun E' P := iIndepFun_of_indepFun_prefix E' hE' hPref'
    have hLast : IndepFun (fun ω (j : Fin K) ↦ E' j ω) (E (Fin.last K)) P :=
      hPref (Fin.last K)
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (hE k).aemeasurable)]
    let μ : ∀ k : Fin (K + 1), Measure (γ k) := fun k ↦ P.map (E k)
    have hProb : ∀ k, IsProbabilityMeasure (μ k) := fun _ ↦ inferInstance
    have he_to : Measurable (fun (x : ∀ k : Fin (K + 1), γ k) ↦
        (fun j : Fin K ↦ x j.castSucc, x (Fin.last K))) :=
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc).prodMk
        (measurable_pi_apply (Fin.last K))
    have he_inv : Measurable (fun (p : (∀ j : Fin K, γ j.castSucc) × γ (Fin.last K))
        (k : Fin (K + 1)) ↦ Fin.lastCases (motive := fun k : Fin (K + 1) ↦ γ k) p.2 p.1 k) := by
      refine measurable_pi_iff.mpr fun k ↦ ?_
      refine Fin.lastCases ?_ (fun (j : Fin K) ↦ ?_) k
      · simpa using measurable_snd
      · simpa [Function.comp_def] using
          (@measurable_pi_apply (Fin K) (fun i : Fin K ↦ γ i.castSucc) _ j).comp measurable_fst
    let e : (∀ k : Fin (K + 1), γ k) ≃ᵐ
        (∀ j : Fin K, γ j.castSucc) × γ (Fin.last K) :=
      { toFun := fun x ↦ (fun j ↦ x j.castSucc, x (Fin.last K))
        invFun := fun p k ↦ Fin.lastCases (motive := fun k : Fin (K + 1) ↦ γ k) p.2 p.1 k
        left_inv := fun x ↦ by
          ext k
          refine Fin.lastCases ?_ (fun j ↦ ?_) k
          · simp
          · simp
        right_inv := fun p ↦ by
          ext
          · simp
          · simp
        measurable_toFun := he_to
        measurable_invFun := he_inv }
    have hMapLHS : (P.map (fun ω k ↦ E k ω)).map e =
        (Measure.pi fun j : Fin K ↦ μ j.castSucc).prod (μ (Fin.last K)) := by
      rw [Measure.map_map e.measurable (measurable_pi_iff.mpr hE)]
      have hcomp : e ∘ (fun ω k ↦ E k ω) =
          fun ω ↦ ((fun j : Fin K ↦ E' j ω), E (Fin.last K) ω) := rfl
      rw [hcomp, hLast.map_prod_eq_prod_map_map
        (measurable_pi_iff.mpr hE').aemeasurable (hE (Fin.last K)).aemeasurable]
      congr 1
      exact hIndep'.map_fun_eq_pi_map (fun j ↦ (hE' j).aemeasurable)
    have hMapRHS : (Measure.pi μ).map e =
        (Measure.pi fun j : Fin K ↦ μ j.castSucc).prod (μ (Fin.last K)) := by
      have hPiIndep : IndepFun
          (fun (x : ∀ k : Fin (K + 1), γ k) (j : Fin K) ↦ x j.castSucc)
          (fun x ↦ x (Fin.last K)) (Measure.pi μ) := by
        have hPiAll := iIndepFun_pi (μ := μ) (X := fun _ y ↦ y) (fun _ ↦ aemeasurable_id)
        have hDisj : Disjoint (Finset.image Fin.castSucc Finset.univ) {Fin.last K} := by
          simp
        have hSet := hPiAll.indepFun_finset
          (Finset.image Fin.castSucc Finset.univ) {Fin.last K} hDisj measurable_pi_apply
        refine hSet.comp
          (measurable_pi_iff.mpr fun (j : Fin K) ↦
            measurable_pi_apply (⟨j.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ :
              Finset.image Fin.castSucc Finset.univ))
          (measurable_pi_apply ⟨Fin.last K, Finset.mem_singleton_self _⟩)
      have hEvalLast : (Measure.pi μ).map (fun x : ∀ k : Fin (K + 1), γ k ↦ x (Fin.last K)) =
          μ (Fin.last K) :=
        (measurePreserving_eval μ (Fin.last K)).map_eq
      have hEvalPref : (Measure.pi μ).map
          (fun (x : ∀ k : Fin (K + 1), γ k) (j : Fin K) ↦ x j.castSucc) =
          Measure.pi fun j : Fin K ↦ μ j.castSucc := by
        have hPiAll := iIndepFun_pi (μ := μ) (X := fun _ y ↦ y) (fun _ ↦ aemeasurable_id)
        have hPre := hPiAll.precomp (Fin.castSucc_injective K)
        rw [hPre.map_fun_eq_pi_map (fun j ↦ (measurable_pi_apply j.castSucc).aemeasurable)]
        congr 1
        ext j : 1
        exact (measurePreserving_eval μ j.castSucc).map_eq
      have hProd := hPiIndep.map_prod_eq_prod_map_map
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc).aemeasurable
        (measurable_pi_apply (Fin.last K)).aemeasurable
      rw [hEvalPref, hEvalLast] at hProd
      exact hProd
    exact e.measurableEmbedding.map_injective (hMapLHS.trans hMapRHS.symm)

private lemma measurable_cast_eq {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    (δ : ι → Type*) [∀ i, MeasurableSpace (δ i)] {i j : ι} (h : i = j)
    (f : Ω → δ i) (hf : Measurable f) :
    Measurable (fun ω ↦ cast (congrArg δ h) (f ω)) := by
  subst h
  exact hf

private lemma cast_apply_eq {ι : Type*} (δ : ι → Type*) (f : ∀ i, δ i)
    {i j : ι} (h : i = j) :
    cast (congrArg δ h) (f i) = f j := by
  subst h
  rfl

/-- Helper extracting stage-wise independence of `E k` from `(H_k, X_k)` under LAGO conditional
independence and conditional error invariance. -/
private lemma indepFun_stageError_history_rec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ}
    {α δ : Fin K → Type*} [mα : ∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (δ k)]
    {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    {η : ∀ k, ι k → Type*} [∀ k p, MeasurableSpace (η k p)]
    (X : ∀ k, Ω → α k) (hX : ∀ k, Measurable (X k))
    (h_adh : ∀ k, α k → δ k) (hh_adh : ∀ k, Measurable (h_adh k))
    (E : ∀ k, Ω → ∀ p : ι k, η k p) (hE : ∀ k, Measurable (E k))
    (ν : ∀ k (p : ι k), Measure (η k p)) [∀ k p, IsProbabilityMeasure (ν k p)]
    (hCI : ∀ k : Fin K, CondIndep ((mα k).comap (X k))
      (MeasurableSpace.comap
        (fun ω (j : Fin k) ↦ (h_adh (finCastPred k j) (X (finCastPred k j) ω),
          E (finCastPred k j) ω))
        inferInstance)
      (MeasurableSpace.comap (E k) inferInstance) (hX k).comap_le P)
    (hCondLaw : ∀ (k : Fin K) (s : Set (∀ p : ι k, η k p)), MeasurableSet s →
      P[s.indicator (fun _ ↦ (1 : ℝ)) ∘ E k | (mα k).comap (X k)] =ᵐ[P]
        fun _ ↦ (Measure.pi (ν k)).real s)
    (k : Fin K) :
    IndepFun (E k) (fun ω ↦
      ((fun (j : Fin k) ↦ (h_adh (finCastPred k j) (X (finCastPred k j) ω),
        E (finCastPred k j) ω)), X k ω)) P := by
  have hH : Measurable
      (fun ω (j : Fin k) ↦ (h_adh (finCastPred k j) (X (finCastPred k j) ω),
        E (finCastPred k j) ω)) :=
    measurable_pi_iff.mpr fun j ↦ ((hh_adh (finCastPred k j)).comp
      (hX (finCastPred k j))).prodMk (hE (finCastPred k j))
  exact indepFun_of_condIndep_of_condExp_eq_const
    (hX k) hH (hE k) (hCI k) (hCondLaw k)

/-- **Stage-k errors are independent of all actual interventions up to stage k.** Under LAGO
conditional independence and conditional error law invariance, for each stage `k : Fin K`, the
stage-`k` error tuple `E k` is unconditionally independent of the tuple of all actual interventions
`(A 0, ..., A k)` up to and including stage `k`, where `A m = h_adh m ∘ X m`. -/
theorem indepFun_stageError_prefixInterventions {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ}
    {α δ : Fin K → Type*} [mα : ∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (δ k)]
    {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    {η : ∀ k, ι k → Type*} [∀ k p, MeasurableSpace (η k p)]
    (X : ∀ k, Ω → α k) (hX : ∀ k, Measurable (X k))
    (h_adh : ∀ k, α k → δ k) (hh_adh : ∀ k, Measurable (h_adh k))
    (E : ∀ k, Ω → ∀ p : ι k, η k p) (hE : ∀ k, Measurable (E k))
    (ν : ∀ k (p : ι k), Measure (η k p)) [∀ k p, IsProbabilityMeasure (ν k p)]
    (hCI : ∀ k : Fin K, CondIndep ((mα k).comap (X k))
      (MeasurableSpace.comap
        (fun ω (j : Fin k) ↦ (h_adh (finCastPred k j) (X (finCastPred k j) ω),
          E (finCastPred k j) ω))
        inferInstance)
      (MeasurableSpace.comap (E k) inferInstance) (hX k).comap_le P)
    (hCondLaw : ∀ (k : Fin K) (s : Set (∀ p : ι k, η k p)), MeasurableSet s →
      P[s.indicator (fun _ ↦ (1 : ℝ)) ∘ E k | (mα k).comap (X k)] =ᵐ[P]
        fun _ ↦ (Measure.pi (ν k)).real s)
    (k : Fin K) :
    IndepFun (E k) (fun ω (j : Fin (k + 1)) ↦
      h_adh (Fin.castLE (Nat.succ_le_of_lt k.isLt) j)
        (X (Fin.castLE (Nat.succ_le_of_lt k.isLt) j) ω)) P := by
  have hBase := indepFun_stageError_history_rec X hX h_adh hh_adh E hE ν hCI hCondLaw k
  have hCastLt : ∀ (j : Fin (k + 1)) (hj : j.1 < k.1),
      finCastPred k ⟨j.1, hj⟩ = Fin.castLE (Nat.succ_le_of_lt k.isLt) j :=
    fun _ _ ↦ Fin.ext rfl
  have hCastGe : ∀ (j : Fin (k + 1)), ¬ j.1 < k.1 →
      k = Fin.castLE (Nat.succ_le_of_lt k.isLt) j := fun j hj ↦ by
    have hjlt : j.1 < k.1 + 1 := j.isLt
    simp only [Fin.ext_iff, Fin.val_castLE]
    omega
  let φ : (∀ j : Fin k, δ (finCastPred k j) ×
      (∀ p : ι (finCastPred k j), η (finCastPred k j) p)) × α k →
      ∀ j : Fin (k + 1), δ (Fin.castLE (Nat.succ_le_of_lt k.isLt) j) :=
    fun pair j ↦
      if hj : j.1 < k.1 then
        cast (congrArg δ (hCastLt j hj)) (pair.1 ⟨j.1, hj⟩).1
      else
        cast (congrArg δ (hCastGe j hj)) (h_adh k pair.2)
  have hφ : Measurable φ := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases hj : j.1 < k.1
    · simp only [φ, hj]
      exact measurable_cast_eq δ (hCastLt j hj) _
        (measurable_fst.comp ((measurable_pi_apply _).comp measurable_fst))
    · simp only [φ, hj]
      exact measurable_cast_eq δ (hCastGe j hj) _ ((hh_adh k).comp measurable_snd)
  have hEq : (fun ω (j : Fin (k + 1)) ↦
      h_adh (Fin.castLE (Nat.succ_le_of_lt k.isLt) j)
        (X (Fin.castLE (Nat.succ_le_of_lt k.isLt) j) ω)) =
      φ ∘ (fun ω ↦
        ((fun (j : Fin k) ↦ (h_adh (finCastPred k j) (X (finCastPred k j) ω),
          E (finCastPred k j) ω)), X k ω)) := by
    ext ω j
    by_cases hj : j.1 < k.1
    · simp only [Function.comp_apply, φ, hj]
      exact (cast_apply_eq δ (fun m ↦ h_adh m (X m ω)) (hCastLt j hj)).symm
    · simp only [Function.comp_apply, φ, hj]
      exact (cast_apply_eq δ (fun m ↦ h_adh m (X m ω)) (hCastGe j hj)).symm
  rw [hEq]
  exact hBase.comp measurable_id hφ

/-- **Mutual independence of stage error vectors and their marginal product laws.** Under LAGO
conditional independence and conditional error law invariance across all stages `k : Fin K`, the
stage error tuples `(E 0, ..., E (K - 1))` are mutually independent (`iIndepFun E P`) and each
`E k` has pushforward distribution `Measure.pi (ν k)`. -/
theorem iIndepFun_stages_of_condIndep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ}
    {α δ : Fin K → Type*} [mα : ∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (δ k)]
    {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    {η : ∀ k, ι k → Type*} [∀ k p, MeasurableSpace (η k p)]
    (X : ∀ k, Ω → α k) (hX : ∀ k, Measurable (X k))
    (h_adh : ∀ k, α k → δ k) (hh_adh : ∀ k, Measurable (h_adh k))
    (E : ∀ k, Ω → ∀ p : ι k, η k p) (hE : ∀ k, Measurable (E k))
    (ν : ∀ k (p : ι k), Measure (η k p)) [∀ k p, IsProbabilityMeasure (ν k p)]
    (hCI : ∀ k : Fin K, CondIndep ((mα k).comap (X k))
      (MeasurableSpace.comap
        (fun ω (j : Fin k) ↦ (h_adh (finCastPred k j) (X (finCastPred k j) ω),
          E (finCastPred k j) ω))
        inferInstance)
      (MeasurableSpace.comap (E k) inferInstance) (hX k).comap_le P)
    (hCondLaw : ∀ (k : Fin K) (s : Set (∀ p : ι k, η k p)), MeasurableSet s →
      P[s.indicator (fun _ ↦ (1 : ℝ)) ∘ E k | (mα k).comap (X k)] =ᵐ[P]
        fun _ ↦ (Measure.pi (ν k)).real s) :
    iIndepFun E P ∧ ∀ k : Fin K, Measure.map (E k) P = Measure.pi (ν k) := by
  refine ⟨?_, fun k ↦ map_eq_of_condExp_eq_const (hX k) (hE k) (hCondLaw k)⟩
  refine iIndepFun_of_indepFun_prefix E hE fun k ↦ ?_
  have hBase := indepFun_stageError_history_rec X hX h_adh hh_adh E hE ν hCI hCondLaw k
  let ψ : (∀ j : Fin k, δ (finCastPred k j) ×
      (∀ p : ι (finCastPred k j), η (finCastPred k j) p)) × α k →
      ∀ j : Fin k, ∀ p : ι (finCastPred k j), η (finCastPred k j) p :=
    fun pair j ↦ (pair.1 j).2
  have hψ : Measurable ψ :=
    measurable_pi_iff.mpr fun j ↦ measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst)
  exact (hBase.comp measurable_id hψ).symm

/-- **Full patient-level mutual independence across stages and centers.** Specializing stage error
tuples to center-patient arrays `(j : Fin (J k), i : Fin (N k j))` with center error laws
`ν_center k j`, the flattened family of all individual error variables `ε k j i` is mutually
independent (`iIndepFun`) with marginal laws `Measure.map (ε k j i) P = ν_center k j`. -/
theorem iIndepFun_all_errors {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ}
    {α δ : Fin K → Type*} [mα : ∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (δ k)]
    (J : Fin K → ℕ) (N : ∀ k : Fin K, Fin (J k) → ℕ)
    {δ_err : ∀ k : Fin K, Fin (J k) → Type*}
    [∀ k j, MeasurableSpace (δ_err k j)]
    (X : ∀ k, Ω → α k) (hX : ∀ k, Measurable (X k))
    (h_adh : ∀ k, α k → δ k) (hh_adh : ∀ k, Measurable (h_adh k))
    (ε : ∀ (k : Fin K) (j : Fin (J k)), Fin (N k j) → Ω → δ_err k j)
    (hε : ∀ k j i, Measurable (ε k j i))
    (ν_center : ∀ (k : Fin K) (j : Fin (J k)), Measure (δ_err k j))
    [∀ k j, IsProbabilityMeasure (ν_center k j)]
    (hCI : ∀ k : Fin K, CondIndep ((mα k).comap (X k))
      (MeasurableSpace.comap
        (fun ω (m : Fin k) ↦ (h_adh (finCastPred k m) (X (finCastPred k m) ω),
          fun p : (Σ j : Fin (J (finCastPred k m)), Fin (N (finCastPred k m) j)) ↦
            ε (finCastPred k m) p.1 p.2 ω))
        inferInstance)
      (MeasurableSpace.comap
        (fun ω (p : Σ j : Fin (J k), Fin (N k j)) ↦ ε k p.1 p.2 ω)
        inferInstance)
      (hX k).comap_le P)
    (hCondLaw : ∀ (k : Fin K) (s : Set (∀ p : (Σ j : Fin (J k), Fin (N k j)), δ_err k p.1)),
      MeasurableSet s →
        P[s.indicator (fun _ ↦ (1 : ℝ)) ∘
          (fun ω (p : Σ j : Fin (J k), Fin (N k j)) ↦ ε k p.1 p.2 ω) |
          (mα k).comap (X k)] =ᵐ[P]
          fun _ ↦ (Measure.pi (fun p : (Σ j : Fin (J k), Fin (N k j)) ↦
            ν_center k p.1)).real s) :
    iIndepFun (fun idx : (Σ k : Fin K, Σ j : Fin (J k), Fin (N k j)) ↦
      ε idx.1 idx.2.1 idx.2.2) P ∧
    ∀ (k : Fin K) (j : Fin (J k)) (i : Fin (N k j)),
      Measure.map (ε k j i) P = ν_center k j := by
  let E : ∀ k : Fin K, Ω → ∀ p : (Σ j : Fin (J k), Fin (N k j)), δ_err k p.1 :=
    fun k ω p ↦ ε k p.1 p.2 ω
  have hE : ∀ k, Measurable (E k) :=
    fun k ↦ measurable_pi_iff.mpr fun p ↦ hε k p.1 p.2
  let ν : ∀ (k : Fin K) (p : Σ j : Fin (J k), Fin (N k j)), Measure (δ_err k p.1) :=
    fun k p ↦ ν_center k p.1
  obtain ⟨hStageIndep, hStageMap⟩ :=
    iIndepFun_stages_of_condIndep X hX h_adh hh_adh E hE ν hCI hCondLaw
  have hMarg : ∀ (k : Fin K) (j : Fin (J k)) (i : Fin (N k j)),
      Measure.map (ε k j i) P = ν_center k j := by
    intro k j i
    have hcomp : ε k j i = (fun x : (∀ p : Σ j' : Fin (J k), Fin (N k j'), δ_err k p.1) ↦
        x ⟨j, i⟩) ∘ E k := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply ⟨j, i⟩) (hE k), hStageMap k,
      (measurePreserving_eval (ν k) ⟨j, i⟩).map_eq]
  refine ⟨?_, hMarg⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun idx ↦ (hε idx.1 idx.2.1 idx.2.2).aemeasurable)]
  have hFlatMap :
      Measure.map (fun ω (idx : Σ k : Fin K, Σ j : Fin (J k), Fin (N k j)) ↦
        ε idx.1 idx.2.1 idx.2.2 ω) P =
      Measure.pi (fun idx : Σ k : Fin K, Σ j : Fin (J k), Fin (N k j) ↦
        ν_center idx.1 idx.2.1) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hPiStages :
        Measure.map (fun ω k ↦ E k ω) P = Measure.pi (fun k ↦ Measure.pi (ν k)) := by
      rw [hStageIndep.map_fun_eq_pi_map (fun k ↦ (hE k).aemeasurable)]
      congr 1
      ext k : 1
      exact hStageMap k
    let t : ∀ k : Fin K, Set (∀ p : Σ j : Fin (J k), Fin (N k j), δ_err k p.1) :=
      fun k ↦ Set.univ.pi fun p ↦ s ⟨k, p⟩
    have ht : ∀ k, MeasurableSet (t k) :=
      fun k ↦ MeasurableSet.univ_pi fun p ↦ hs ⟨k, p⟩
    have hPre :
        (fun ω (idx : Σ k : Fin K, Σ j : Fin (J k), Fin (N k j)) ↦
          ε idx.1 idx.2.1 idx.2.2 ω) ⁻¹' (Set.univ.pi s) =
        (fun ω k ↦ E k ω) ⁻¹' (Set.univ.pi t) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Sigma.forall, t, E]
    rw [Measure.map_apply (measurable_pi_iff.mpr fun idx ↦ hε idx.1 idx.2.1 idx.2.2)
        (MeasurableSet.univ_pi hs),
      hPre, ← Measure.map_apply (measurable_pi_iff.mpr hE) (MeasurableSet.univ_pi ht),
      hPiStages, Measure.pi_pi]
    simp_rw [t, Measure.pi_pi, ν, Fintype.prod_sigma]
  rw [hFlatMap]
  congr 1
  ext idx : 1
  exact (hMarg idx.1 idx.2.1 idx.2.2).symm

/-- **Error-replacement distributional invariance.** For each stage `k : Fin K`, the joint law of
all actual interventions up to stage `k` together with the stage-`k` error vector `E k` equals the
product measure `(Measure.map (A 0, ..., A k) P).prod (Measure.pi (ν k))`. -/
theorem map_prefixInterventions_stageError_eq_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ}
    {α δ : Fin K → Type*} [mα : ∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (δ k)]
    {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    {η : ∀ k, ι k → Type*} [∀ k p, MeasurableSpace (η k p)]
    (X : ∀ k, Ω → α k) (hX : ∀ k, Measurable (X k))
    (h_adh : ∀ k, α k → δ k) (hh_adh : ∀ k, Measurable (h_adh k))
    (E : ∀ k, Ω → ∀ p : ι k, η k p) (hE : ∀ k, Measurable (E k))
    (ν : ∀ k (p : ι k), Measure (η k p)) [∀ k p, IsProbabilityMeasure (ν k p)]
    (hCI : ∀ k : Fin K, CondIndep ((mα k).comap (X k))
      (MeasurableSpace.comap
        (fun ω (j : Fin k) ↦ (h_adh (finCastPred k j) (X (finCastPred k j) ω),
          E (finCastPred k j) ω))
        inferInstance)
      (MeasurableSpace.comap (E k) inferInstance) (hX k).comap_le P)
    (hCondLaw : ∀ (k : Fin K) (s : Set (∀ p : ι k, η k p)), MeasurableSet s →
      P[s.indicator (fun _ ↦ (1 : ℝ)) ∘ E k | (mα k).comap (X k)] =ᵐ[P]
        fun _ ↦ (Measure.pi (ν k)).real s)
    (k : Fin K) :
    Measure.map (fun ω ↦
      ((fun (j : Fin (k + 1)) ↦
        h_adh (Fin.castLE (Nat.succ_le_of_lt k.isLt) j)
          (X (Fin.castLE (Nat.succ_le_of_lt k.isLt) j) ω)), E k ω)) P =
    (Measure.map (fun ω (j : Fin (k + 1)) ↦
      h_adh (Fin.castLE (Nat.succ_le_of_lt k.isLt) j)
        (X (Fin.castLE (Nat.succ_le_of_lt k.isLt) j) ω)) P).prod (Measure.pi (ν k)) := by
  have hIndep :=
    (indepFun_stageError_prefixInterventions X hX h_adh hh_adh E hE ν hCI hCondLaw k).symm
  have hMapE : Measure.map (E k) P = Measure.pi (ν k) :=
    map_eq_of_condExp_eq_const (hX k) (hE k) (hCondLaw k)
  have hApref : Measurable (fun ω (j : Fin (k + 1)) ↦
      h_adh (Fin.castLE (Nat.succ_le_of_lt k.isLt) j)
        (X (Fin.castLE (Nat.succ_le_of_lt k.isLt) j) ω)) :=
    measurable_pi_iff.mpr fun j ↦ (hh_adh _).comp (hX _)
  rw [hIndep.map_prod_eq_prod_map_map hApref.aemeasurable (hE k).aemeasurable, hMapE]

/-- **Monotonicity of conditional independence in both conditioned σ-algebras.** If `m₁` and `m₂`
are conditionally independent given `m'`, then any sub-σ-algebras `n₁ ≤ m₁` and `n₂ ≤ m₂` are
also conditionally independent given `m'`. -/
theorem condIndep_mono_left_right {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m' m₁ m₂ n₁ n₂ : MeasurableSpace Ω}
    (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hn₁ : n₁ ≤ m₁) (hn₂ : n₂ ≤ m₂)
    (hCI : CondIndep m' m₁ m₂ hm' P) :
    CondIndep m' n₁ n₂ hm' P :=
  (condIndep_iff m' n₁ n₂ hm' (hn₁.trans hm₁) (hn₂.trans hm₂) P).mpr fun t₁ t₂ ht₁ ht₂ ↦
    (condIndep_iff m' m₁ m₂ hm' hm₁ hm₂ P).mp hCI t₁ t₂ (hn₁ t₁ ht₁) (hn₂ t₂ ht₂)

/-- **$K$-stage bridge from outcome-level conditional independence (Assumption 7) to error-level
conditional independence.** When outcomes satisfy `Y m ω r = μ m (A m ω) r + E m ω r` for
measurable stage mean maps `μ m`, conditional independence of `(A_{<k}, Y_{<k})` and `(A_k, Y_k)`
given `X k` immediately implies conditional independence of `(A_{<k}, E_{<k})` and `E_k` given
`X k`. -/
theorem condIndep_errors_of_condIndep_outcomes {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {K : ℕ}
    {α δ : Fin K → Type*} [mα : ∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (δ k)]
    {ι : Fin K → Type*}
    (X : ∀ k, Ω → α k) (hX : ∀ k, Measurable (X k))
    (h_adh : ∀ k, α k → δ k) (hh_adh : ∀ k, Measurable (h_adh k))
    (μ_mean : ∀ k, δ k → ι k → ℝ) (hμ_mean : ∀ k, Measurable (μ_mean k))
    (E Y : ∀ k, Ω → ι k → ℝ) (hE : ∀ k, Measurable (E k))
    (hY_eq : ∀ k ω r, Y k ω r = μ_mean k (h_adh k (X k ω)) r + E k ω r)
    (k : Fin K)
    (hCI_Y : CondIndep ((mα k).comap (X k))
      (MeasurableSpace.comap
        (fun ω (m : Fin k) ↦ (h_adh (finCastPred k m) (X (finCastPred k m) ω),
          Y (finCastPred k m) ω))
        inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (h_adh k (X k ω), Y k ω)) inferInstance)
      (hX k).comap_le P) :
    CondIndep ((mα k).comap (X k))
      (MeasurableSpace.comap
        (fun ω (m : Fin k) ↦ (h_adh (finCastPred k m) (X (finCastPred k m) ω),
          E (finCastPred k m) ω))
        inferInstance)
      (MeasurableSpace.comap (E k) inferInstance) (hX k).comap_le P := by
  have hY_meas : ∀ m : Fin K, Measurable (Y m) := fun m ↦ by
    have hfun : Y m = fun ω r ↦ μ_mean m (h_adh m (X m ω)) r + E m ω r := by
      ext ω r; exact hY_eq m ω r
    rw [hfun]
    exact measurable_pi_iff.mpr fun r ↦
      measurable_add.comp
        ((((measurable_pi_apply r).comp (hμ_mean m)).comp ((hh_adh m).comp (hX m))).prodMk
          ((measurable_pi_apply r).comp (hE m)))
  have hm₁ : MeasurableSpace.comap
      (fun ω (m : Fin k) ↦ (h_adh (finCastPred k m) (X (finCastPred k m) ω),
        Y (finCastPred k m) ω)) inferInstance ≤ mΩ :=
    (measurable_pi_iff.mpr fun m ↦
      ((hh_adh _).comp (hX _)).prodMk (hY_meas _)).comap_le
  have hm₂ : MeasurableSpace.comap (fun ω ↦ (h_adh k (X k ω), Y k ω)) inferInstance ≤ mΩ :=
    (((hh_adh k).comp (hX k)).prodMk (hY_meas k)).comap_le
  let φ₁ : (∀ m : Fin k, δ (finCastPred k m) × (ι (finCastPred k m) → ℝ)) →
      (∀ m : Fin k, δ (finCastPred k m) × (ι (finCastPred k m) → ℝ)) :=
    fun pair m ↦ ((pair m).1, fun r ↦ (pair m).2 r - μ_mean (finCastPred k m) (pair m).1 r)
  have hφ₁ : Measurable φ₁ :=
    measurable_pi_iff.mpr fun m ↦
      (measurable_fst.comp (measurable_pi_apply m)).prodMk
        (measurable_pi_iff.mpr fun r ↦
          measurable_sub.comp
            (((measurable_pi_apply r).comp (measurable_snd.comp (measurable_pi_apply m))).prodMk
              (((measurable_pi_apply r).comp (hμ_mean (finCastPred k m))).comp
                (measurable_fst.comp (measurable_pi_apply m)))))
  have hcomp₁ :
      (fun ω (m : Fin k) ↦ (h_adh (finCastPred k m) (X (finCastPred k m) ω),
        E (finCastPred k m) ω)) =
      φ₁ ∘ (fun ω (m : Fin k) ↦ (h_adh (finCastPred k m) (X (finCastPred k m) ω),
        Y (finCastPred k m) ω)) := by
    ext ω m r
    · rfl
    · simp only [Function.comp_apply, φ₁, hY_eq, add_sub_cancel_left]
  let φ₂ : δ k × (ι k → ℝ) → (ι k → ℝ) := fun pair r ↦ pair.2 r - μ_mean k pair.1 r
  have hφ₂ : Measurable φ₂ :=
    measurable_pi_iff.mpr fun r ↦
      measurable_sub.comp
        (((measurable_pi_apply r).comp measurable_snd).prodMk
          (((measurable_pi_apply r).comp (hμ_mean k)).comp measurable_fst))
  have hcomp₂ : E k = φ₂ ∘ (fun ω ↦ (h_adh k (X k ω), Y k ω)) := by
    ext ω r
    simp only [Function.comp_apply, φ₂, hY_eq, add_sub_cancel_left]
  refine condIndep_mono_left_right (hX k).comap_le hm₁ hm₂ ?_ ?_ hCI_Y
  · rw [hcomp₁, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hφ₁.comap_le
  · rw [hcomp₂, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hφ₂.comap_le

/-- **Two-stage bridge from outcome-level conditional independence (Assumption 2) to error-level
conditional independence.** -/
theorem condIndep_errors2_of_condIndep_outcomes2 {Ω α₂ δ₁ δ₂ ι₁ ι₂ : Type*}
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    [mα₂ : MeasurableSpace α₂] [MeasurableSpace δ₁] [MeasurableSpace δ₂]
    (X₂ : Ω → α₂) (hX₂ : Measurable X₂)
    (a₁ : δ₁) (h_adh₂ : α₂ → δ₂) (hh_adh₂ : Measurable h_adh₂)
    (μ₁ : ι₁ → ℝ) (μ₂ : δ₂ → ι₂ → ℝ) (hμ₂ : Measurable μ₂)
    (E₁ : Ω → ι₁ → ℝ) (E₂ : Ω → ι₂ → ℝ) (hE₁ : Measurable E₁) (hE₂ : Measurable E₂)
    (Y₁ : Ω → ι₁ → ℝ) (Y₂ : Ω → ι₂ → ℝ)
    (hY₁ : ∀ ω r, Y₁ ω r = μ₁ r + E₁ ω r)
    (hY₂ : ∀ ω r, Y₂ ω r = μ₂ (h_adh₂ (X₂ ω)) r + E₂ ω r)
    (hCI_Y : CondIndep (mα₂.comap X₂)
      (MeasurableSpace.comap (fun ω ↦ (a₁, Y₁ ω)) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (h_adh₂ (X₂ ω), Y₂ ω)) inferInstance)
      hX₂.comap_le P) :
    CondIndep (mα₂.comap X₂)
      (MeasurableSpace.comap (fun ω ↦ (a₁, E₁ ω)) inferInstance)
      (MeasurableSpace.comap E₂ inferInstance)
      hX₂.comap_le P := by
  have hY₁_meas : Measurable Y₁ := by
    have hfun : Y₁ = fun ω r ↦ μ₁ r + E₁ ω r := by ext ω r; exact hY₁ ω r
    rw [hfun]
    exact measurable_pi_iff.mpr fun r ↦
      measurable_add.comp (measurable_const.prodMk ((measurable_pi_apply r).comp hE₁))
  have hY₂_meas : Measurable Y₂ := by
    have hfun : Y₂ = fun ω r ↦ μ₂ (h_adh₂ (X₂ ω)) r + E₂ ω r := by ext ω r; exact hY₂ ω r
    rw [hfun]
    exact measurable_pi_iff.mpr fun r ↦
      measurable_add.comp
        ((((measurable_pi_apply r).comp hμ₂).comp (hh_adh₂.comp hX₂)).prodMk
          ((measurable_pi_apply r).comp hE₂))
  have hm₁ : MeasurableSpace.comap (fun ω ↦ (a₁, Y₁ ω)) inferInstance ≤ mΩ :=
    (measurable_const.prodMk hY₁_meas).comap_le
  have hm₂ : MeasurableSpace.comap (fun ω ↦ (h_adh₂ (X₂ ω), Y₂ ω)) inferInstance ≤ mΩ :=
    ((hh_adh₂.comp hX₂).prodMk hY₂_meas).comap_le
  let φ₁ : δ₁ × (ι₁ → ℝ) → δ₁ × (ι₁ → ℝ) := fun pair ↦ (pair.1, fun r ↦ pair.2 r - μ₁ r)
  have hφ₁ : Measurable φ₁ :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun r ↦
      measurable_sub.comp (((measurable_pi_apply r).comp measurable_snd).prodMk measurable_const))
  have hcomp₁ : (fun ω ↦ (a₁, E₁ ω)) = φ₁ ∘ (fun ω ↦ (a₁, Y₁ ω)) := by
    ext ω r
    · rfl
    · simp only [Function.comp_apply, φ₁, hY₁, add_sub_cancel_left]
  let φ₂ : δ₂ × (ι₂ → ℝ) → (ι₂ → ℝ) := fun pair r ↦ pair.2 r - μ₂ pair.1 r
  have hφ₂ : Measurable φ₂ :=
    measurable_pi_iff.mpr fun r ↦
      measurable_sub.comp
        (((measurable_pi_apply r).comp measurable_snd).prodMk
          (((measurable_pi_apply r).comp hμ₂).comp measurable_fst))
  have hcomp₂ : E₂ = φ₂ ∘ (fun ω ↦ (h_adh₂ (X₂ ω), Y₂ ω)) := by
    ext ω r
    simp only [Function.comp_apply, φ₂, hY₂, add_sub_cancel_left]
  refine condIndep_mono_left_right hX₂.comap_le hm₁ hm₂ ?_ ?_ hCI_Y
  · rw [hcomp₁, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hφ₁.comap_le
  · rw [hcomp₂, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hφ₂.comap_le

end StageIndependence

end Papers.arxiv_2307_06552
