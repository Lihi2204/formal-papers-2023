module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, Peng Guan, "Bayesian Learning for
   Dynamic Inference", arXiv:2301.00032 (v1), https://arxiv.org/abs/2301.00032. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Kernel.ProbabilityMeasure

/-!
# Markov-Chain Posterior Conditioning

This module formalizes singleton measurability on `ProbabilityMeasure` over countably generated
measurable spaces and the Markov-chain posterior conditioning identities (both almost-everywhere
conditional expectation and elementary conditional probability forms) for `arXiv:2301.00032v1`
(*Bayesian Learning for Dynamic Inference*, Aolin Xu and Peng Guan).

## Main declarations

* `Papers.«arxiv-2301.00032».measurableSet_eq_probabilityMeasure` and
  `Papers.«arxiv-2301.00032».measurableSingletonClass_probabilityMeasure`: singletons in the Giry
  space `ProbabilityMeasure VSpace` are measurable whenever `VSpace` is countably generated.
* `Papers.«arxiv-2301.00032».condExp_markovChain_kernel_ae_eq`,
  `Papers.«arxiv-2301.00032».compProd_map_markovChain_kernel`, and
  `Papers.«arxiv-2301.00032».cond_markovChain_kernel_eq`: Markov-chain conditioning identities for
  $T - U - V$ along any disintegrating Markov kernel $\kappa$.
* `Papers.«arxiv-2301.00032».condExp_markovChain_posterior_ae_eq`,
  `Papers.«arxiv-2301.00032».cond_markovChain_posterior_toReal_eq`, and
  `Papers.«arxiv-2301.00032».cond_markovChain_posterior_eq`: conditional expectation and elementary
  conditional probability identities for $P[V \in A \mid P_{V|U}(\cdot \mid U) = p, T \in B] =
  p(A)$.

## Source correspondence

* `BL_DI_v1.tex`, Section 4.1.2, Lemma 8 (`lm:cond_P`, lines 652–658) and Appendix J
  (`appd:lm:cond_P`, lines 1110–1120).

## Formalization notes

None; elementary conditional probability division by $P\{P_{V|U}(\cdot \mid U) = p \wedge T \in B\}$
includes the standard nonzero-measure guard, alongside the unguarded almost-everywhere conditional
expectation identity `condExp_markovChain_posterior_ae_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_00032

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

section ProbabilityMeasureSingletons

variable {VSpace : Type*} [mV : MeasurableSpace VSpace] [MeasurableSpace.CountablyGenerated VSpace]

/-- On any countably generated measurable space `VSpace` (in particular on any standard Borel
space), every singleton `{p}` in `ProbabilityMeasure VSpace` is measurable in the Giry
$\sigma$-algebra. -/
theorem measurableSet_eq_probabilityMeasure (p : ProbabilityMeasure VSpace) :
    MeasurableSet {q : ProbabilityMeasure VSpace | q = p} := by
  let seq : ℕ → Set VSpace := MeasurableSpace.natGeneratingSequence VSpace
  let S : Finset ℕ → Set VSpace := fun t ↦ ⋂ n ∈ t, seq n
  have hS_meas : ∀ t : Finset ℕ, MeasurableSet (S t) := fun t ↦
    MeasurableSet.biInter t.countable_toSet fun n _ ↦
      MeasurableSpace.measurableSet_natGeneratingSequence n
  have hpi : IsPiSystem (range S) := by
    rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ -
    refine ⟨t₁ ∪ t₂, ?_⟩
    ext v
    simp only [S, mem_iInter, Finset.mem_union, mem_inter_iff]
    exact ⟨fun h ↦ ⟨fun n hn ↦ h n (Or.inl hn), fun n hn ↦ h n (Or.inr hn)⟩,
      fun ⟨h₁, h₂⟩ n hn ↦ hn.elim (h₁ n) (h₂ n)⟩
  have hgen : mV = MeasurableSpace.generateFrom (range S) := by
    apply le_antisymm
    · rw [← MeasurableSpace.generateFrom_natGeneratingSequence VSpace]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨n, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨{n}, ?_⟩
      simp [S, seq]
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨t, rfl⟩
      exact hS_meas t
  have hset : {q : ProbabilityMeasure VSpace | q = p} =
      ⋂ t : Finset ℕ, {q : ProbabilityMeasure VSpace |
        (q : Measure VSpace) (S t) = (p : Measure VSpace) (S t)} := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro rfl _
      rfl
    · intro h
      apply ProbabilityMeasure.toMeasure_injective
      refine ext_of_generate_finite (range S) hgen hpi ?_ (by simp)
      rintro _ ⟨t, rfl⟩
      exact h t
  rw [hset]
  refine MeasurableSet.iInter fun t ↦ ?_
  exact (measurableSet_singleton _).preimage
    ((Measure.measurable_coe (hS_meas t)).comp measurable_subtype_coe)

/-- On any countably generated measurable space `VSpace`, `ProbabilityMeasure VSpace` has
measurable singletons. -/
theorem measurableSingletonClass_probabilityMeasure :
    MeasurableSingletonClass (ProbabilityMeasure VSpace) :=
  ⟨fun p ↦ measurableSet_eq_probabilityMeasure p⟩

end ProbabilityMeasureSingletons

section MarkovChainConditioning

variable {Ω TSpace USpace VSpace : Type*}
  [mΩ : MeasurableSpace Ω]
  [mT : MeasurableSpace TSpace] [mU : MeasurableSpace USpace] [mV : MeasurableSpace VSpace]

private lemma norm_measureReal_le_one (μ : Measure VSpace) [IsProbabilityMeasure μ]
    (A : Set VSpace) : ‖μ.real A‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private lemma condExp_indicator_eq_kernel_real {P : Measure Ω} [IsFiniteMeasure P]
    {U : Ω → USpace} {V : Ω → VSpace} (hU : Measurable U) (hV : Measurable V)
    (κ : Kernel USpace VSpace) [IsMarkovKernel κ]
    (hκ : (P.map U) ⊗ₘ κ = P.map (fun ω ↦ (U ω, V ω)))
    {A : Set VSpace} (hA : MeasurableSet A) :
    (fun ω ↦ (κ (U ω)).real A) =ᵐ[P] P⟦V ⁻¹' A | mU.comap U⟧ := by
  have hmU : mU.comap U ≤ mΩ := hU.comap_le
  have hg_meas_comap : Measurable[mU.comap U] (fun ω ↦ (κ (U ω)).real A) :=
    ((Kernel.measurable_coe κ hA).comp (Measurable.of_comap_le le_rfl)).ennreal_toReal
  have hg_int : Integrable (fun ω ↦ (κ (U ω)).real A) P :=
    Integrable.of_bound (hg_meas_comap.mono hmU le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ norm_measureReal_le_one (κ (U ω)) A)
  refine ae_eq_condExp_of_forall_setIntegral_eq hmU
    ((integrable_const (1 : ℝ)).indicator (hV hA))
    (fun _ _ _ ↦ hg_int.integrableOn) ?_
    hg_meas_comap.stronglyMeasurable.aestronglyMeasurable
  rintro s ⟨C, hC, rfl⟩ _
  have hlin : ∫⁻ ω in U ⁻¹' C, κ (U ω) A ∂P = (P.map (fun ω ↦ (U ω, V ω))) (C ×ˢ A) := by
    rw [← hκ, Measure.compProd_apply_prod hC hA, Measure.restrict_map hU hC,
      lintegral_map (Kernel.measurable_coe κ hA) hU]
  have h1 : ∫ ω in U ⁻¹' C, (κ (U ω)).real A ∂P = (P.map (fun ω ↦ (U ω, V ω))).real (C ×ˢ A) := by
    simp only [measureReal_def, ← hlin]
    exact integral_toReal (Measurable.aemeasurable ((Kernel.measurable_coe κ hA).comp hU))
      (Eventually.of_forall fun ω ↦ measure_lt_top (κ (U ω)) A)
  rw [h1, integral_indicator_const _ (hV hA), smul_eq_mul, mul_one,
    measureReal_restrict_apply (hV hA), measureReal_def,
    Measure.map_apply (hU.prodMk hV) (hC.prod hA), mk_preimage_prod, inter_comm]
  rfl

variable [StandardBorelSpace Ω]

/-- For a Markov chain $T - U - V$ on $(\Omega, P)$ and any Markov kernel
$\kappa : \mathrm{Kernel}\; U_0\; V_0$ disintegrating $(U, V)$ (`(P.map U) ⊗ₘ κ = P.map (U, V)`),
the conditional probability of $V \in A$ given $\sigma(U, T)$ agrees $P$-a.e. with
$(\kappa(U(\omega))).\mathrm{real}\; A$. -/
theorem condExp_markovChain_prod_kernel_ae_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → TSpace} {U : Ω → USpace} {V : Ω → VSpace}
    (hT : Measurable T) (hU : Measurable U) (hV : Measurable V)
    (hMC : CondIndepFun (mU.comap U) hU.comap_le T V P)
    (κ : Kernel USpace VSpace) [IsMarkovKernel κ]
    (hκ : (P.map U) ⊗ₘ κ = P.map (fun ω ↦ (U ω, V ω)))
    {A : Set VSpace} (hA : MeasurableSet A) :
    P⟦V ⁻¹' A | MeasurableSpace.comap (fun ω ↦ (U ω, T ω)) inferInstance⟧ =ᵐ[P]
      fun ω ↦ (κ (U ω)).real A := by
  let UT : Ω → USpace × TSpace := fun ω ↦ (U ω, T ω)
  have hUT : Measurable UT := hU.prodMk hT
  have hmUT : MeasurableSpace.comap UT inferInstance ≤ mΩ := hUT.comap_le
  have hmU_UT : mU.comap U ≤ MeasurableSpace.comap UT inferInstance := by
    have hfst : Measurable[MeasurableSpace.comap UT inferInstance] (Prod.fst ∘ UT) :=
      measurable_fst.comp (Measurable.of_comap_le le_rfl)
    exact hfst.comap_le
  let g : Ω → ℝ := fun ω ↦ (κ (U ω)).real A
  have hg_meas_U : StronglyMeasurable[mU.comap U] g :=
    (((Kernel.measurable_coe κ hA).comp
      (Measurable.of_comap_le le_rfl)).ennreal_toReal).stronglyMeasurable
  have hg_meas_UT : StronglyMeasurable[MeasurableSpace.comap UT inferInstance] g :=
    hg_meas_U.mono hmU_UT
  have hg_int : Integrable g P :=
    Integrable.of_bound (hg_meas_UT.mono hmUT).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ norm_measureReal_le_one (κ (U ω)) A)
  have hf_int : Integrable ((V ⁻¹' A).indicator fun _ : Ω ↦ (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator (hV hA)
  have hrect : ∀ {C : Set USpace} {B : Set TSpace}, MeasurableSet C → MeasurableSet B →
      ∫ ω in U ⁻¹' C ∩ T ⁻¹' B, g ω ∂P =
        ∫ ω in U ⁻¹' C ∩ T ⁻¹' B, (V ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    intro C B hC hB
    have hUC_mU : MeasurableSet[mU.comap U] (U ⁻¹' C) := ⟨C, hC, rfl⟩
    have hTB_int : Integrable ((T ⁻¹' B).indicator fun _ : Ω ↦ (1 : ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator (hT hB)
    have hpull : P[(g * (T ⁻¹' B).indicator fun _ ↦ (1 : ℝ)) | mU.comap U] =ᵐ[P]
        g * P⟦T ⁻¹' B | mU.comap U⟧ :=
      condExp_stronglyMeasurable_mul_of_bound hU.comap_le hg_meas_U hTB_int 1
        (Eventually.of_forall fun ω ↦ norm_measureReal_le_one (κ (U ω)) A)
    have hLHS : ∫ ω in U ⁻¹' C ∩ T ⁻¹' B, g ω ∂P =
        ∫ ω in U ⁻¹' C, g ω * (P⟦T ⁻¹' B | mU.comap U⟧) ω ∂P := by
      have hind :
          (T ⁻¹' B).indicator g = fun ω ↦ g ω * (T ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω := by
        ext ω
        by_cases h : ω ∈ T ⁻¹' B <;> simp [h]
      have hgTB_int : Integrable (fun ω ↦ g ω * (T ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω) P := by
        rw [← hind]
        exact hg_int.indicator (hT hB)
      rw [← setIntegral_indicator (hT hB), hind,
        ← setIntegral_condExp hU.comap_le hgTB_int hUC_mU]
      exact setIntegral_congr_ae (hU hC) (hpull.mono fun ω hω _ ↦ hω)
    have hci := (condIndepFun_iff_condExp_inter_preimage_eq_mul hT hV).mp hMC B A hB hA
    have hVA_eq := condExp_indicator_eq_kernel_real hU hV κ hκ hA
    have hRHS : ∫ ω in U ⁻¹' C ∩ T ⁻¹' B, (V ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω in U ⁻¹' C, g ω * (P⟦T ⁻¹' B | mU.comap U⟧) ω ∂P := by
      have hind2 : (T ⁻¹' B).indicator ((V ⁻¹' A).indicator fun _ : Ω ↦ (1 : ℝ)) =
          (T ⁻¹' B ∩ V ⁻¹' A).indicator fun _ : Ω ↦ (1 : ℝ) := by
        ext ω
        by_cases h1 : ω ∈ T ⁻¹' B <;> by_cases h2 : ω ∈ V ⁻¹' A <;> simp [h1, h2]
      rw [← setIntegral_indicator (hT hB), hind2,
        ← setIntegral_condExp hU.comap_le
          ((integrable_const (1 : ℝ)).indicator ((hT hB).inter (hV hA))) hUC_mU]
      refine setIntegral_congr_ae (hU hC) ?_
      filter_upwards [hci, hVA_eq] with ω hω1 hω2 _
      rw [hω1, ← hω2, mul_comm]
    exact hLHS.trans hRHS.symm
  have hall : ∀ E : Set (USpace × TSpace), MeasurableSet E →
      ∫ ω in UT ⁻¹' E, g ω ∂P =
        ∫ ω in UT ⁻¹' E, (V ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    have huniv : ∫ ω, g ω ∂P = ∫ ω, (V ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      simpa [UT] using hrect MeasurableSet.univ MeasurableSet.univ
    intro E hE
    induction E, hE using MeasurableSpace.induction_on_inter generateFrom_prod.symm
        isPiSystem_prod with
    | empty => simp
    | basic E hE_mem =>
      rcases hE_mem with ⟨C, hC, B, hB, rfl⟩
      simpa [UT, mk_preimage_prod] using hrect hC hB
    | compl E hEm ih =>
      have hpre : MeasurableSet (UT ⁻¹' E) := hUT hEm
      have hadd_g := integral_add_compl hpre hg_int
      have hadd_f := integral_add_compl hpre hf_int
      change ∫ ω in (UT ⁻¹' E)ᶜ, g ω ∂P =
        ∫ ω in (UT ⁻¹' E)ᶜ, (V ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂P
      linarith
    | iUnion E_seq hdisj hEm ih =>
      have hpre_meas : ∀ n, MeasurableSet (UT ⁻¹' E_seq n) := fun n ↦ hUT (hEm n)
      have hpre_disj : Pairwise (fun i j ↦ Disjoint (UT ⁻¹' E_seq i) (UT ⁻¹' E_seq j)) :=
        fun i j hij ↦ (hdisj hij).preimage UT
      rw [preimage_iUnion, integral_iUnion hpre_meas hpre_disj hg_int.integrableOn,
        integral_iUnion hpre_meas hpre_disj hf_int.integrableOn]
      simp_rw [ih]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmUT hf_int
    (fun _ _ _ ↦ hg_int.integrableOn) ?_ hg_meas_UT.aestronglyMeasurable).symm
  rintro s ⟨E, hE, rfl⟩ _
  exact hall E hE

/-- For a Markov chain $T - U - V$ and any Markov kernel $\kappa$ disintegrating $(U, V)$,
conditioning $V \in A$ on $\sigma(\kappa.\mathrm{probabilityMeasure} \circ U, T)$ yields
$(\kappa.\mathrm{probabilityMeasure}(U(\omega)) : \mathrm{Measure}\; V_0).\mathrm{real}\; A$
almost everywhere. -/
theorem condExp_markovChain_kernel_ae_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → TSpace} {U : Ω → USpace} {V : Ω → VSpace}
    (hT : Measurable T) (hU : Measurable U) (hV : Measurable V)
    (hMC : CondIndepFun (mU.comap U) hU.comap_le T V P)
    (κ : Kernel USpace VSpace) [IsMarkovKernel κ]
    (hκ : (P.map U) ⊗ₘ κ = P.map (fun ω ↦ (U ω, V ω)))
    {A : Set VSpace} (hA : MeasurableSet A) :
    P⟦V ⁻¹' A |
        MeasurableSpace.comap (fun ω ↦ (κ.probabilityMeasure (U ω), T ω)) inferInstance⟧ =ᵐ[P]
      fun ω ↦ (κ.probabilityMeasure (U ω) : Measure VSpace).real A := by
  let UT : Ω → USpace × TSpace := fun ω ↦ (U ω, T ω)
  let PT : Ω → ProbabilityMeasure VSpace × TSpace := fun ω ↦ (κ.probabilityMeasure (U ω), T ω)
  have hmUT : MeasurableSpace.comap UT inferInstance ≤ mΩ := (hU.prodMk hT).comap_le
  have hmPT_UT :
      MeasurableSpace.comap PT inferInstance ≤ MeasurableSpace.comap UT inferInstance := by
    have hmap : Measurable[MeasurableSpace.comap UT inferInstance]
        ((Prod.map κ.probabilityMeasure id) ∘ UT) :=
      (κ.measurable_probabilityMeasure.prodMap measurable_id).comp (Measurable.of_comap_le le_rfl)
    exact hmap.comap_le
  have hmPT : MeasurableSpace.comap PT inferInstance ≤ mΩ := hmPT_UT.trans hmUT
  let g : Ω → ℝ := fun ω ↦ (κ.probabilityMeasure (U ω) : Measure VSpace).real A
  have hg_meas : StronglyMeasurable[MeasurableSpace.comap PT inferInstance] g := by
    have heval : Measurable (fun pt : ProbabilityMeasure VSpace × TSpace ↦
        (pt.1 : Measure VSpace).real A) :=
      (((Measure.measurable_coe hA).comp measurable_subtype_coe).comp
        measurable_fst).ennreal_toReal
    exact (heval.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hg_int : Integrable g P :=
    Integrable.of_bound (hg_meas.mono hmPT).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦
        norm_measureReal_le_one (κ.probabilityMeasure (U ω) : Measure VSpace) A)
  have h1 :
      P[P⟦V ⁻¹' A | MeasurableSpace.comap UT inferInstance⟧ |
          MeasurableSpace.comap PT inferInstance] =ᵐ[P]
        P⟦V ⁻¹' A | MeasurableSpace.comap PT inferInstance⟧ :=
    condExp_condExp_of_le hmPT_UT hmUT
  have h2 : P⟦V ⁻¹' A | MeasurableSpace.comap UT inferInstance⟧ =ᵐ[P] g := by
    simpa [UT, g, Kernel.probabilityMeasure_toMeasure] using
      condExp_markovChain_prod_kernel_ae_eq hT hU hV hMC κ hκ hA
  calc
    P⟦V ⁻¹' A | MeasurableSpace.comap PT inferInstance⟧
      =ᵐ[P] P[P⟦V ⁻¹' A | MeasurableSpace.comap UT inferInstance⟧ |
          MeasurableSpace.comap PT inferInstance] := h1.symm
    _ =ᵐ[P] P[g | MeasurableSpace.comap PT inferInstance] := condExp_congr_ae h2
    _ =ᵐ[P] g := EventuallyEq.of_eq (condExp_of_stronglyMeasurable hmPT hg_meas hg_int)

/-- Joint-law disintegration for a Markov chain $T - U - V$: if `(P.map U) ⊗ₘ κ = P.map (U, V)`,
then the joint law of `((\kappa.\mathrm{probabilityMeasure}(U), T), V)` disintegrates via the
tautological `samplingKernel` on the first coordinate. -/
theorem compProd_map_markovChain_kernel {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → TSpace} {U : Ω → USpace} {V : Ω → VSpace}
    (hT : Measurable T) (hU : Measurable U) (hV : Measurable V)
    (hMC : CondIndepFun (mU.comap U) hU.comap_le T V P)
    (κ : Kernel USpace VSpace) [IsMarkovKernel κ]
    (hκ : (P.map U) ⊗ₘ κ = P.map (fun ω ↦ (U ω, V ω))) :
    (P.map (fun ω ↦ (κ.probabilityMeasure (U ω), T ω))) ⊗ₘ
        ((TauCeti.Probability.samplingKernel VSpace).comap Prod.fst measurable_fst) =
      P.map (fun ω ↦ ((κ.probabilityMeasure (U ω), T ω), V ω)) := by
  let PT : Ω → ProbabilityMeasure VSpace × TSpace := fun ω ↦ (κ.probabilityMeasure (U ω), T ω)
  let κS : Kernel (ProbabilityMeasure VSpace × TSpace) VSpace :=
    (TauCeti.Probability.samplingKernel VSpace).comap Prod.fst measurable_fst
  have hPT : Measurable PT := (κ.measurable_probabilityMeasure.comp hU).prodMk hT
  have _ : IsProbabilityMeasure (P.map PT) :=
    (Measure.isProbabilityMeasure_map_iff hPT.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map fun ω ↦ (PT ω, V ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hPT.prodMk hV).aemeasurable).mpr inferInstance
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ (by simp)
  rintro _ ⟨E, (hE : MeasurableSet E), A, (hA : MeasurableSet A), rfl⟩
  rw [Measure.compProd_apply_prod hE hA,
    Measure.map_apply (hPT.prodMk hV) (hE.prod hA), mk_preimage_prod]
  have hlin :
      ∫⁻ pt in E, κS pt A ∂(P.map PT) =
      ∫⁻ ω in PT ⁻¹' E, (κ.probabilityMeasure (U ω) : Measure VSpace) A ∂P := by
    rw [Measure.restrict_map hPT hE, lintegral_map (Kernel.measurable_coe κS hA) hPT]
    simp [κS, PT]
  change ∫⁻ pt in E, κS pt A ∂(P.map PT) = P (PT ⁻¹' E ∩ V ⁻¹' A)
  rw [hlin]
  have hce := condExp_markovChain_kernel_ae_eq hT hU hV hMC κ hκ hA
  have hE_mPT : MeasurableSet[MeasurableSpace.comap PT inferInstance] (PT ⁻¹' E) := ⟨E, hE, rfl⟩
  have hreal :
      ∫ ω in PT ⁻¹' E, (κ.probabilityMeasure (U ω) : Measure VSpace).real A ∂P =
        P.real (PT ⁻¹' E ∩ V ⁻¹' A) := by
    calc
      ∫ ω in PT ⁻¹' E, (κ.probabilityMeasure (U ω) : Measure VSpace).real A ∂P
        = ∫ ω in PT ⁻¹' E,
            (P⟦V ⁻¹' A | MeasurableSpace.comap PT inferInstance⟧) ω ∂P :=
          setIntegral_congr_ae (hPT hE) (hce.symm.mono fun ω hω _ ↦ hω)
      _ = ∫ ω in PT ⁻¹' E, (V ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
          setIntegral_condExp hPT.comap_le ((integrable_const (1 : ℝ)).indicator (hV hA)) hE_mPT
      _ = P.real (PT ⁻¹' E ∩ V ⁻¹' A) := by
          rw [integral_indicator_const _ (hV hA), smul_eq_mul, mul_one,
            measureReal_restrict_apply (hV hA), inter_comm]
  have hmeas_coe : Measurable (fun ω ↦ (κ.probabilityMeasure (U ω) : Measure VSpace) A) :=
    ((Measure.measurable_coe hA).comp measurable_subtype_coe).comp
      (κ.measurable_probabilityMeasure.comp hU)
  have htoReal :
      (∫⁻ ω in PT ⁻¹' E, (κ.probabilityMeasure (U ω) : Measure VSpace) A ∂P).toReal =
        (P (PT ⁻¹' E ∩ V ⁻¹' A)).toReal := by
    rw [← integral_toReal (Measurable.aemeasurable hmeas_coe)
      (Eventually.of_forall fun ω ↦ measure_lt_top _ A)]
    simpa [measureReal_def] using hreal
  have hfin1 : ∫⁻ ω in PT ⁻¹' E, (κ.probabilityMeasure (U ω) : Measure VSpace) A ∂P ≠ ∞ := by
    refine ne_of_lt ?_
    calc
      ∫⁻ ω in PT ⁻¹' E, (κ.probabilityMeasure (U ω) : Measure VSpace) A ∂P
        ≤ ∫⁻ _ in PT ⁻¹' E, (1 : ℝ≥0∞) ∂P := lintegral_mono fun _ ↦ prob_le_one
      _ = P (PT ⁻¹' E) := by simp
      _ < ∞ := measure_lt_top _ _
  exact (ENNReal.toReal_eq_toReal_iff' hfin1 (measure_ne_top P _)).mp htoReal

/-- Conditional expectation identity for a Markov chain $T - U - V$ conditioned on $\sigma(U, T)$
in terms of the canonical regular conditional distribution
`P_VU := (condDistrib V U P).probabilityMeasure`. -/
theorem condExp_markovChain_prod_ae_eq [StandardBorelSpace VSpace] [Nonempty VSpace]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → TSpace} {U : Ω → USpace} {V : Ω → VSpace}
    (hT : Measurable T) (hU : Measurable U) (hV : Measurable V)
    (hMC : CondIndepFun (mU.comap U) hU.comap_le T V P)
    {A : Set VSpace} (hA : MeasurableSet A) :
    P⟦V ⁻¹' A | MeasurableSpace.comap (fun ω ↦ (U ω, T ω)) inferInstance⟧ =ᵐ[P]
      fun ω ↦ (((condDistrib V U P).probabilityMeasure (U ω) : Measure VSpace).real A) := by
  simpa [Kernel.probabilityMeasure_toMeasure] using
    condExp_markovChain_prod_kernel_ae_eq hT hU hV hMC (condDistrib V U P)
      (compProd_map_condDistrib hU.aemeasurable hV.aemeasurable) hA

/-- **Conditional expectation form of Markov-chain posterior conditioning.**
For a Markov chain $T - U - V$ with regular conditional distribution
`P_VU := (condDistrib V U P).probabilityMeasure`, conditioning the event $V \in A$ on the
$\sigma$-algebra generated by $(P_{V|U}(\cdot \mid U), T)$ agrees $P$-almost everywhere
with $(P_{V|U}(\cdot \mid U)).\mathrm{real}\; A$. -/
theorem condExp_markovChain_posterior_ae_eq [StandardBorelSpace VSpace] [Nonempty VSpace]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → TSpace} {U : Ω → USpace} {V : Ω → VSpace}
    (hT : Measurable T) (hU : Measurable U) (hV : Measurable V)
    (hMC : CondIndepFun (mU.comap U) hU.comap_le T V P)
    {A : Set VSpace} (hA : MeasurableSet A) :
    P⟦V ⁻¹' A | MeasurableSpace.comap
        (fun ω ↦ ((condDistrib V U P).probabilityMeasure (U ω), T ω)) inferInstance⟧ =ᵐ[P]
      fun ω ↦ (((condDistrib V U P).probabilityMeasure (U ω) : Measure VSpace).real A) :=
  condExp_markovChain_kernel_ae_eq hT hU hV hMC (condDistrib V U P)
    (compProd_map_condDistrib hU.aemeasurable hV.aemeasurable) hA

/-- Elementary conditional probability identity in `ℝ` for a Markov chain $T - U - V$ and any
Markov kernel $\kappa$ disintegrating $(U, V)$, conditioned on the positive-probability event
$\{\omega \mid \kappa.\mathrm{probabilityMeasure}(U(\omega)) = p \wedge T(\omega) \in B\}$. -/
theorem cond_markovChain_kernel_toReal_eq [MeasurableSpace.CountablyGenerated VSpace]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → TSpace} {U : Ω → USpace} {V : Ω → VSpace}
    (hT : Measurable T) (hU : Measurable U) (hV : Measurable V)
    (hMC : CondIndepFun (mU.comap U) hU.comap_le T V P)
    (κ : Kernel USpace VSpace) [IsMarkovKernel κ]
    (hκ : (P.map U) ⊗ₘ κ = P.map (fun ω ↦ (U ω, V ω)))
    {A : Set VSpace} {B : Set TSpace} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (p : ProbabilityMeasure VSpace)
    (h_pos : P {ω | κ.probabilityMeasure (U ω) = p ∧ T ω ∈ B} ≠ 0) :
    (P[V ⁻¹' A | {ω | κ.probabilityMeasure (U ω) = p ∧ T ω ∈ B}]).toReal =
      (p : Measure VSpace).real A := by
  let PT : Ω → ProbabilityMeasure VSpace × TSpace := fun ω ↦ (κ.probabilityMeasure (U ω), T ω)
  have hPT : Measurable PT := (κ.measurable_probabilityMeasure.comp hU).prodMk hT
  let S : Set Ω := {ω | κ.probabilityMeasure (U ω) = p ∧ T ω ∈ B}
  have hS_pre : S = PT ⁻¹' ({q : ProbabilityMeasure VSpace | q = p} ×ˢ B) := rfl
  have hS_mPT : MeasurableSet[MeasurableSpace.comap PT inferInstance] S :=
    ⟨{q | q = p} ×ˢ B, (measurableSet_eq_probabilityMeasure p).prod hB, hS_pre.symm⟩
  have hS_meas : MeasurableSet S := hPT.comap_le S hS_mPT
  have hce := condExp_markovChain_kernel_ae_eq hT hU hV hMC κ hκ hA
  have hint_eq :
      (p : Measure VSpace).real A * P.real S = P.real (S ∩ V ⁻¹' A) := by
    calc
      (p : Measure VSpace).real A * P.real S
        = ∫ _ in S, (p : Measure VSpace).real A ∂P := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ = ∫ ω in S, (κ.probabilityMeasure (U ω) : Measure VSpace).real A ∂P := by
            refine setIntegral_congr_fun hS_meas fun ω hω ↦ ?_
            rw [hω.1]
      _ = ∫ ω in S, (P⟦V ⁻¹' A | MeasurableSpace.comap PT inferInstance⟧) ω ∂P :=
            setIntegral_congr_ae hS_meas (hce.symm.mono fun ω hω _ ↦ hω)
      _ = ∫ ω in S, (V ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
            setIntegral_condExp hPT.comap_le ((integrable_const (1 : ℝ)).indicator (hV hA)) hS_mPT
      _ = P.real (S ∩ V ⁻¹' A) := by
            rw [integral_indicator_const _ (hV hA), smul_eq_mul, mul_one,
              measureReal_restrict_apply (hV hA), inter_comm]
  have hS_real_ne : P.real S ≠ 0 := by
    rw [measureReal_def, Ne, ENNReal.toReal_eq_zero_iff, not_or]
    exact ⟨h_pos, measure_ne_top P S⟩
  rw [cond_apply hS_meas, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def, ← hint_eq, mul_comm, mul_inv_cancel_right₀ hS_real_ne]

/-- Elementary conditional probability identity in `ℝ≥0∞` for a Markov chain $T - U - V$ and any
Markov kernel $\kappa$ disintegrating $(U, V)$. -/
theorem cond_markovChain_kernel_eq [MeasurableSpace.CountablyGenerated VSpace]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → TSpace} {U : Ω → USpace} {V : Ω → VSpace}
    (hT : Measurable T) (hU : Measurable U) (hV : Measurable V)
    (hMC : CondIndepFun (mU.comap U) hU.comap_le T V P)
    (κ : Kernel USpace VSpace) [IsMarkovKernel κ]
    (hκ : (P.map U) ⊗ₘ κ = P.map (fun ω ↦ (U ω, V ω)))
    {A : Set VSpace} {B : Set TSpace} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (p : ProbabilityMeasure VSpace)
    (h_pos : P {ω | κ.probabilityMeasure (U ω) = p ∧ T ω ∈ B} ≠ 0) :
    P[V ⁻¹' A | {ω | κ.probabilityMeasure (U ω) = p ∧ T ω ∈ B}] = (p : Measure VSpace) A := by
  have _ : IsProbabilityMeasure P[|{ω | κ.probabilityMeasure (U ω) = p ∧ T ω ∈ B}] :=
    cond_isProbabilityMeasure h_pos
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  simpa [measureReal_def] using
    cond_markovChain_kernel_toReal_eq hT hU hV hMC κ hκ hA hB p h_pos

/-- **Elementary conditional probability identity (real-valued form).**
For a Markov chain $T - U - V$ into a nonempty standard Borel space $V_0$, measurable sets
$A \subseteq V_0$ and $B \subseteq T_0$, and any probability measure $p$ on $V_0$ such that
$P\{P_{V|U}(\cdot \mid U) = p \wedge T \in B\} \ne 0$, the conditional probability of
$V \in A$ given $\{P_{V|U}(\cdot \mid U) = p \wedge T \in B\}$ equals $p(A)$. -/
theorem cond_markovChain_posterior_toReal_eq [StandardBorelSpace VSpace] [Nonempty VSpace]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → TSpace} {U : Ω → USpace} {V : Ω → VSpace}
    (hT : Measurable T) (hU : Measurable U) (hV : Measurable V)
    (hMC : CondIndepFun (mU.comap U) hU.comap_le T V P)
    {A : Set VSpace} {B : Set TSpace} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (p : ProbabilityMeasure VSpace)
    (h_pos : P {ω | (condDistrib V U P).probabilityMeasure (U ω) = p ∧ T ω ∈ B} ≠ 0) :
    (P[V ⁻¹' A | {ω | (condDistrib V U P).probabilityMeasure (U ω) = p ∧ T ω ∈ B}]).toReal =
      (p : Measure VSpace).real A :=
  cond_markovChain_kernel_toReal_eq hT hU hV hMC (condDistrib V U P)
    (compProd_map_condDistrib hU.aemeasurable hV.aemeasurable) hA hB p h_pos

/-- **Elementary conditional probability identity (`ℝ≥0∞`-valued form).**
For a Markov chain $T - U - V$ into a nonempty standard Borel space $V_0$,
$P[V \in A \mid P_{V|U}(\cdot \mid U) = p, T \in B] = p(A)$ whenever the conditioning
event has nonzero probability. -/
theorem cond_markovChain_posterior_eq [StandardBorelSpace VSpace] [Nonempty VSpace]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → TSpace} {U : Ω → USpace} {V : Ω → VSpace}
    (hT : Measurable T) (hU : Measurable U) (hV : Measurable V)
    (hMC : CondIndepFun (mU.comap U) hU.comap_le T V P)
    {A : Set VSpace} {B : Set TSpace} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (p : ProbabilityMeasure VSpace)
    (h_pos : P {ω | (condDistrib V U P).probabilityMeasure (U ω) = p ∧ T ω ∈ B} ≠ 0) :
    P[V ⁻¹' A | {ω | (condDistrib V U P).probabilityMeasure (U ω) = p ∧ T ω ∈ B}] =
      (p : Measure VSpace) A :=
  cond_markovChain_kernel_eq hT hU hV hMC (condDistrib V U P)
    (compProd_map_condDistrib hU.aemeasurable hV.aemeasurable) hA hB p h_pos

end MarkovChainConditioning

end Papers.arxiv_2301_00032
