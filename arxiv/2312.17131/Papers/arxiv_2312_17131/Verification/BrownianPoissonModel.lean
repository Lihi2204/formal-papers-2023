module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kelbert, Harold A. Moreno-Franco,
   "An Optimal Periodic Dividend and Risk Control Problem for an Insurance Company",
   arXiv:2312.17131v2, https://arxiv.org/abs/2312.17131. Copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17131.ProblemSetup
public import Papers.arxiv_2312_17131.Verification.FeedbackLipschitz
public import Papers.arxiv_2312_17131.Verification.PoissonCompensator
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.MarkovProcess.PathLawFamily
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticIntegration.Elementary
import PaperLib.Probability.StochasticProcess.AccessibleStopping
import PaperLib.Probability.StochasticProcess.PredictableStopping
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.Probability.BrownianMotion.UsualFiltration
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Independence.Limit
import TauCeti.Probability.Independence.Sup
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.Process.StochasticInterval


/-!
# Filtration Enlargement and Canonical Realization for Brownian--Poisson Models

This module proves invariance of `IsBrownianPoissonSetup` and stochastic integrals under filtration
enlargement (`ambientNullAugmentation`, `rightCont`) and constructs an explicit inhabited
probability space carrying a standard Brownian motion and independent homogeneous Poisson random
measure on a complete right-continuous filtration (`exists_brownianPoissonSetup`).

## Main declarations

* `IsBrownianPoissonSetup.ambientNullAugmentation`, `IsBrownianPoissonSetup.rightCont`:
  preservation under ambient null augmentation and right-continuation of the filtration.
* `brownianIntegrable_mono_filtration`, `locallyBrownianIntegrable_mono_filtration`,
  `itoIntegral_mono_filtration_indist`, `localItoIntegral_mono_filtration_indist`.
* `exists_brownianPoissonSetup`: concrete inhabited probability space on
  `(\mathbb{N} \to C([0, 1], \mathbb{R})) \times \mathrm{Measure}\,\mathbb{R}_{\ge 0}` carrying
  an independent Brownian motion and homogeneous Poisson random measure of intensity `\gamma`.

## Source correspondence

* `Document_5.tex` (`arXiv:2312.17131v2`): Section `\ref{S2}`,
  filtered Brownian--Poisson probability setup under usual conditions.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2312_17131

section FiltrationAndModel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Adjoining all ambient `P`-null sets to `ℋ` preserves `IsBrownianPoissonSetup`. -/
theorem IsBrownianPoissonSetup.ambientNullAugmentation {ℋ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) :
    IsBrownianPoissonSetup (ℋ.ambientNullAugmentation P) W Nγ γ P where
  isFilteredBrownian := hSetup.isFilteredBrownian.ambientNullAugmentation
  ae_continuous_W := hSetup.ae_continuous_W
  isPoisson := hSetup.isPoisson
  adapted_N t := (hSetup.adapted_N t).mono (ℋ.le_ambientNullAugmentation P t) le_rfl
  indep_N_Ioc s t hst := by
    apply indep_of_indep_of_le_right (hSetup.indep_N_Ioc hst).eventuallyMeasurableSpace_right
    rw [Filtration.ambientNullAugmentation_apply, Filtration.nullAugment_apply]
    exact inf_le_right
  indep_W_sub_sup_N s t hst := by
    apply indep_of_indep_of_le_right (hSetup.indep_W_sub_sup_N hst).eventuallyMeasurableSpace_right
    refine sup_le ?_ ?_
    · rw [Filtration.ambientNullAugmentation_apply, Filtration.nullAugment_apply]
      refine inf_le_right.trans fun A hA ↦ ?_
      rcases hA with ⟨A₀, hA₀, hAA₀⟩
      exact ⟨A₀, (le_sup_left : ℋ s ≤ _) A₀ hA₀, hAA₀⟩
    · exact fun A hA ↦ ⟨A, (le_sup_right : _ ≤ ℋ s ⊔ _) A hA,
        (by rw [ae_eq_set]; simp)⟩

private structure MeasBox (α : Type*) where
  val : α

/-- Passing to the right-continuous hull `ℋ.rightCont` preserves `IsBrownianPoissonSetup`. -/
theorem IsBrownianPoissonSetup.rightCont {ℋ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) :
    IsBrownianPoissonSetup ℋ.rightCont W Nγ γ P where
  isFilteredBrownian := hSetup.isFilteredBrownian.rightCont fun _ ↦
    hSetup.ae_continuous_W.mono fun _ hc ↦ hc.continuousAt.continuousWithinAt
  ae_continuous_W := hSetup.ae_continuous_W
  isPoisson := hSetup.isPoisson
  adapted_N t := (hSetup.adapted_N t).mono (ℋ.le_rightCont t) le_rfl
  indep_N_Ioc s t hst := by
    have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
    rcases hst.eq_or_lt with rfl | hst
    · rw [show (fun ω ↦ (Nγ ω).restrict (Set.Ioc s s)) = fun _ ↦ (0 : Measure ℝ≥0) by ext; simp,
        MeasurableSpace.comap_const]
      exact indep_bot_left (ℋ.rightCont s)
    · obtain ⟨u, hu_anti, hu, hlim⟩ := exists_seq_strictAnti_tendsto' hst
      let M : Ω → Measure ℝ≥0 := fun ω ↦ (Nγ ω).restrict (Set.Ioc s t)
      let SubA := {A : Set ℝ≥0 // MeasurableSet A}
      have hmR : ℋ.rightCont s ≤ mΩ := ℋ.rightCont.le s
      let mBox : MeasurableSpace (MeasBox Ω) := MeasurableSpace.comap MeasBox.val (ℋ.rightCont s)
      let toBox : Ω → MeasBox Ω := MeasBox.mk
      have hcomap_box : MeasurableSpace.comap toBox mBox = ℋ.rightCont s := by
        ext A; simp only [toBox, mBox, MeasurableSpace.measurableSet_comap]
        exact ⟨fun ⟨_, ⟨C, hC, rfl⟩, hp⟩ ↦ hp ▸ hC, fun hA ↦ ⟨MeasBox.val ⁻¹' A, ⟨A, hA, rfl⟩, rfl⟩⟩
      have hM_meas (A : SubA) : Measurable (fun ω ↦ M ω A.val) := by
        rw [show (fun ω ↦ M ω A.val) = fun ω ↦ (Nγ ω) (A.val ∩ Set.Ioc s t) by
          ext ω; exact Measure.restrict_apply A.property]
        exact (Measure.measurable_coe (A.property.inter measurableSet_Ioc)).comp
          hSetup.isPoisson.measurable
      have hproc : IndepFun (fun ω (A : SubA) ↦ M ω A.val) toBox P := by
        refine IndepFun.process_indepFun (X := fun (A : SubA) ω ↦ M ω A.val) (Y := toBox)
          hM_meas (measurable_iff_comap_le.mpr (hcomap_box.le.trans hmR)) fun I ↦ ?_
        let Xn (n : ℕ) (ω : Ω) (A : I) : ℝ≥0∞ := (Nγ ω) (A.val.val ∩ Set.Ioc (u n) t)
        have hXn_meas (n : ℕ) : Measurable (Xn n) := Measurable.of_eval fun A ↦
          (Measure.measurable_coe (A.val.property.inter measurableSet_Ioc)).comp
            hSetup.isPoisson.measurable
        have hind_n (n : ℕ) :
            Indep (ℋ.rightCont s) (MeasurableSpace.comap (Xn n) inferInstance) P := by
          refine indep_of_indep_of_le_right (indep_of_indep_of_le_left
            (hSetup.indep_N_Ioc (hu n).2.le).symm (ℋ.rightCont_le_of_lt (hu n).1)) ?_
          rw [show Xn n = (fun (μ : Measure ℝ≥0) (A : I) ↦ μ A.val.val) ∘
              (fun ω ↦ (Nγ ω).restrict (Set.Ioc (u n) t)) by
              ext ω A; exact (Measure.restrict_apply A.val.property).symm,
            ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono
            (Measurable.of_eval fun A ↦ Measure.measurable_coe A.val.property).comap_le
        have htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Xn n ω) atTop
            (𝓝 (fun (A : I) ↦ M ω A.val.val)) := by
          refine .of_forall fun ω ↦ tendsto_pi_nhds.mpr fun A ↦ ?_
          have hmono : Monotone (fun n ↦ A.val.val ∩ Set.Ioc (u n) t) := fun i j hij ↦
            Set.inter_subset_inter_right _ (Set.Ioc_subset_Ioc_left (hu_anti.antitone hij))
          have hmeas_union := tendsto_measure_iUnion_atTop (μ := Nγ ω) hmono
          rwa [show (⋃ n, A.val.val ∩ Set.Ioc (u n) t) = A.val.val ∩ Set.Ioc s t by
            rw [← Set.inter_iUnion]; congr 1; ext r; simp only [Set.mem_iUnion, Set.mem_Ioc]
            exact ⟨fun ⟨n, hr1, hr2⟩ ↦ ⟨(hu n).1.trans hr1, hr2⟩, fun ⟨hrs, hrt⟩ ↦
              let ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds hrs)).exists; ⟨n, hn, hrt⟩⟩,
            ← Measure.restrict_apply A.val.property] at hmeas_union
        rw [IndepFun_iff_Indep, hcomap_box]
        exact (indep_comap_of_ae_tendsto hmR (fun n ↦ (hXn_meas n).aemeasurable)
          (Measurable.of_eval fun A ↦ hM_meas A.val).aemeasurable hind_n htend).symm
      rw [IndepFun_iff_Indep, hcomap_box] at hproc
      exact indep_of_indep_of_le_left hproc (Measure.measurableSpace_comap_eq_comap_eval M).le
  indep_W_sub_sup_N s t hst := by
    have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
    apply Indep.symm
    rcases hst.eq_or_lt with rfl | hst
    · rw [show W s - W s = fun _ ↦ (0 : ℝ) from funext fun _ ↦ sub_self _,
        MeasurableSpace.comap_const]
      exact indep_bot_right _
    · obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictAnti_tendsto' hst
      have hmS : ℋ.rightCont s ⊔ MeasurableSpace.comap Nγ inferInstance ≤ mΩ :=
        sup_le (ℋ.rightCont.le s) hSetup.isPoisson.measurable.comap_le
      have hW_meas (r : ℝ≥0) : Measurable (W r) :=
        (hSetup.isFilteredBrownian.adapted r).mono (ℋ.le r) le_rfl
      refine indep_comap_of_ae_tendsto hmS
        (fun n ↦ ((hW_meas t).sub (hW_meas (u n))).aemeasurable)
        ((hW_meas t).sub (hW_meas s)).aemeasurable
        (fun n ↦ indep_of_indep_of_le_left (hSetup.indep_W_sub_sup_N (hu n).2.le).symm
          (sup_le_sup_right (ℋ.rightCont_le_of_lt (hu n).1) _)) ?_
      filter_upwards [hSetup.ae_continuous_W] with ω hc
      exact tendsto_const_nhds.sub (hc.continuousAt.tendsto.comp hlim)

/-- Monotonicity of `BrownianIntegrable` under filtration enlargement `ℱ₁ ≤ ℱ₂`. -/
theorem brownianIntegrable_mono_filtration {ℱ₁ ℱ₂ : Filtration ℝ≥0 mΩ} (hle : ℱ₁ ≤ ℱ₂)
    {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ₁ P H) :
    BrownianIntegrable ℱ₂ P H :=
  brownianIntegrable_mono hle hH

/-- Monotonicity of `LocallyBrownianIntegrable` under filtration enlargement `ℱ₁ ≤ ℱ₂`. -/
theorem locallyBrownianIntegrable_mono_filtration {ℱ₁ ℱ₂ : Filtration ℝ≥0 mΩ} (hle : ℱ₁ ≤ ℱ₂)
    {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ₁ P H) :
    LocallyBrownianIntegrable ℱ₂ P H :=
  locallyBrownianIntegrable_mono hle hH

/-- Invariance of `itoIntegral` up to `P`-indistinguishability under filtration enlargement
`ℱ₁ ≤ ℱ₂`. -/
theorem itoIntegral_mono_filtration_indist {ℱ₁ ℱ₂ : Filtration ℝ≥0 mΩ} (hle : ℱ₁ ≤ ℱ₂)
    {P : Measure Ω} {W H : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsFilteredPreBrownianReal ℱ₁ W P) (hW₂ : IsFilteredPreBrownianReal ℱ₂ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ₁ P H) :
    hW₁.itoIntegral H ≡ᵐ[P] hW₂.itoIntegral H := by
  have : IsProbabilityMeasure P := (hW₁.hasLaw_eval 0).isProbabilityMeasure
  have hH₂ : BrownianIntegrable ℱ₂ P H := brownianIntegrable_mono_filtration hle hH
  rw [indist_iff_forall_ae_eq (hW₁.ae_continuous_itoIntegral hc hH)
    (hW₂.ae_continuous_itoIntegral hc hH₂)]
  intro t
  obtain ⟨n, τ, a, C, -, hτ, ha, hb, herr⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  have ha₂ (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 P :=
    MemLp.of_bound ((ha m j hj).mono (ℱ₁.le _)).aestronglyMeasurable (C m) (.of_forall (hb m j hj))
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hW₁.memLp_simpleGains (hτ m).monotoneOn (ha m) (ha₂ m) t)
    (hW₁.memLp_itoIntegral hc hH t) (hW₂.memLp_itoIntegral hc hH₂ t)
    ((hW₁.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t
      n τ a (fun m ↦ (hτ m).monotoneOn) ha ha₂ (herr t))
    ((hW₂.isBrownianItoIntegral_itoIntegral hc hH₂).tendsto_simpleGains t
      n τ a (fun m ↦ (hτ m).monotoneOn) (fun m j hj ↦ (ha m j hj).mono (hle _)) ha₂ (herr t))

/-- Invariance of `localItoIntegral` up to `P`-indistinguishability under filtration enlargement
`ℱ₁ ≤ ℱ₂`. -/
theorem localItoIntegral_mono_filtration_indist {ℱ₁ ℱ₂ : Filtration ℝ≥0 mΩ} (hle : ℱ₁ ≤ ℱ₂)
    {P : Measure Ω} {W H : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsFilteredPreBrownianReal ℱ₁ W P) (hW₂ : IsFilteredPreBrownianReal ℱ₂ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ₁ P H) :
    hW₁.localItoIntegral H ≡ᵐ[P] hW₂.localItoIntegral H := by
  classical
  have : IsProbabilityMeasure P := (hW₁.hasLaw_eval 0).isProbabilityMeasure
  have hH₂ : LocallyBrownianIntegrable ℱ₂ P H := locallyBrownianIntegrable_mono_filtration hle hH
  rw [indist_iff_forall_ae_eq (hW₁.ae_continuous_localItoIntegral hc hH)
    (hW₂.ae_continuous_localItoIntegral hc hH₂)]
  intro t
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  filter_upwards [hτ_loc.tendsto_top,
    ae_all_iff.mpr fun n ↦ (hW₁.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH
      (hτ_loc.isStoppingTime n) (hτ_bi n)).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦
      (itoIntegral_mono_filtration_indist hle hW₁ hW₂ hc (hτ_bi n)).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦ (hW₂.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH₂
      (fun s ↦ hle s _ (hτ_loc.isStoppingTime n s))
      (brownianIntegrable_mono_filtration hle (hτ_bi n))).ae_eq_eval t]
    with ω htop h1 h2 h3
  obtain ⟨n, hn⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  have hs1 := h1 n; have hs3 := h3 n
  rw [stoppedProcess_eq_of_le hn.le] at hs1 hs3
  exact hs1.trans ((h2 n).trans hs3.symm)

private lemma measurable_restrict_set {A : Set ℝ≥0} (hA : MeasurableSet A) :
    Measurable (fun μ : Measure ℝ≥0 ↦ μ.restrict A) := by
  rw [measurable_iff_comap_le, Measure.measurableSpace_comap_eq_comap_eval,
    ← measurable_iff_comap_le]
  refine Measurable.of_eval fun B ↦ ?_
  rw [show (fun μ : Measure ℝ≥0 ↦ μ.restrict A B.val) = fun μ ↦ μ (B.val ∩ A) by
    ext μ; exact Measure.restrict_apply B.property]
  exact Measure.measurable_coe (B.property.inter hA)

private structure SubMeas (Ω : Type*) [m : MeasurableSpace Ω] where
  ms : MeasurableSpace Ω
  le : ms ≤ m

private lemma indep_comap_fst_snd_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (mA : SubMeas Ω₁) (mB : SubMeas Ω₂) :
    Indep (MeasurableSpace.comap (@Prod.fst Ω₁ Ω₂) mA.ms)
      (MeasurableSpace.comap (@Prod.snd Ω₁ Ω₂) mB.ms) (P₁.prod P₂) := by
  rw [Indep_iff]; rintro s t ⟨A, _, rfl⟩ ⟨B, _, rfl⟩
  rw [show (@Prod.fst Ω₁ Ω₂ ⁻¹' A) ∩ (@Prod.snd Ω₁ Ω₂ ⁻¹' B) = A ×ˢ B from rfl,
    show (@Prod.fst Ω₁ Ω₂) ⁻¹' A = A ×ˢ Set.univ by ext ⟨_, _⟩; simp,
    show (@Prod.snd Ω₁ Ω₂) ⁻¹' B = Set.univ ×ˢ B by ext ⟨_, _⟩; simp,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
    mul_one, one_mul]

private lemma indep_comap_fst_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    (mA mB : SubMeas Ω₁) (h : Indep mA.ms mB.ms P₁) :
    Indep (MeasurableSpace.comap (@Prod.fst Ω₁ Ω₂) mA.ms)
      (MeasurableSpace.comap (@Prod.fst Ω₁ Ω₂) mB.ms) (P₁.prod P₂) := by
  rw [Indep_iff]; rintro s t ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  rw [show (@Prod.fst Ω₁ Ω₂ ⁻¹' A) ∩ (@Prod.fst Ω₁ Ω₂ ⁻¹' B) = (A ∩ B) ×ˢ Set.univ by
      ext ⟨_, _⟩; simp,
    show (@Prod.fst Ω₁ Ω₂) ⁻¹' A = A ×ˢ Set.univ by ext ⟨_, _⟩; simp,
    show (@Prod.fst Ω₁ Ω₂) ⁻¹' B = B ×ˢ Set.univ by ext ⟨_, _⟩; simp,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
    mul_one, mul_one, mul_one]
  exact (Indep_iff _ _ _).mp h A B hA hB

private lemma indep_comap_snd_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (mA mB : SubMeas Ω₂) (h : Indep mA.ms mB.ms P₂) :
    Indep (MeasurableSpace.comap (@Prod.snd Ω₁ Ω₂) mA.ms)
      (MeasurableSpace.comap (@Prod.snd Ω₁ Ω₂) mB.ms) (P₁.prod P₂) := by
  rw [Indep_iff]; rintro s t ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  rw [show (@Prod.snd Ω₁ Ω₂ ⁻¹' A) ∩ (@Prod.snd Ω₁ Ω₂ ⁻¹' B) = Set.univ ×ˢ (A ∩ B) by
      ext ⟨_, _⟩; simp,
    show (@Prod.snd Ω₁ Ω₂) ⁻¹' A = Set.univ ×ˢ A by ext ⟨_, _⟩; simp,
    show (@Prod.snd Ω₁ Ω₂) ⁻¹' B = Set.univ ×ˢ B by ext ⟨_, _⟩; simp,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
    one_mul, one_mul, one_mul]
  exact (Indep_iff _ _ _).mp h A B hA hB

private lemma comap_fst_le_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (mA : SubMeas Ω₁) :
    MeasurableSpace.comap (@Prod.fst Ω₁ Ω₂) mA.ms ≤
      (inferInstance : MeasurableSpace (Ω₁ × Ω₂)) :=
  (MeasurableSpace.comap_mono mA.le).trans measurable_fst.comap_le

private lemma comap_snd_le_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (mB : SubMeas Ω₂) :
    MeasurableSpace.comap (@Prod.snd Ω₁ Ω₂) mB.ms ≤
      (inferInstance : MeasurableSpace (Ω₁ × Ω₂)) :=
  (MeasurableSpace.comap_mono mB.le).trans measurable_snd.comap_le

private def poissonRestrictionFiltration {Ω₂ : Type*} [m₂ : MeasurableSpace Ω₂]
    (N₂ : Ω₂ → Measure ℝ≥0) (hN₂ : Measurable N₂) : Filtration ℝ≥0 m₂ where
  seq t := MeasurableSpace.comap (fun ω₂ ↦ (N₂ ω₂).restrict (Set.Ioc 0 t)) inferInstance
  mono' s t hst := by
    change MeasurableSpace.comap (fun ω₂ ↦ (N₂ ω₂).restrict (Set.Ioc 0 s)) inferInstance ≤
      MeasurableSpace.comap (fun ω₂ ↦ (N₂ ω₂).restrict (Set.Ioc 0 t)) inferInstance
    rw [show (fun ω₂ ↦ (N₂ ω₂).restrict (Set.Ioc 0 s)) =
        (fun ν : Measure ℝ≥0 ↦ ν.restrict (Set.Ioc 0 s)) ∘
          (fun ω₂ ↦ (N₂ ω₂).restrict (Set.Ioc 0 t)) by
      ext ω₂ A hA; simp only [Function.comp_apply, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hst)], ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_restrict_set measurableSet_Ioc).comap_le
  le' _ := ((measurable_restrict_set measurableSet_Ioc).comp hN₂).comap_le

private def prodFiltration {Ω₁ Ω₂ : Type*} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    (ℱ₁ : Filtration ℝ≥0 m₁) (ℱ₂ : Filtration ℝ≥0 m₂) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω₁ × Ω₂)) where
  seq t := MeasurableSpace.comap (@Prod.fst Ω₁ Ω₂) (ℱ₁ t) ⊔
    MeasurableSpace.comap (@Prod.snd Ω₁ Ω₂) (ℱ₂ t)
  mono' _ _ hst := sup_le_sup (MeasurableSpace.comap_mono (ℱ₁.mono hst))
    (MeasurableSpace.comap_mono (ℱ₂.mono hst))
  le' t := sup_le (comap_fst_le_prod ⟨ℱ₁ t, ℱ₁.le t⟩) (comap_snd_le_prod ⟨ℱ₂ t, ℱ₂.le t⟩)

private lemma isBrownianPoissonSetup_prod {Ω₁ Ω₂ : Type*} [m₁ : MeasurableSpace Ω₁]
    [m₂ : MeasurableSpace Ω₂] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {W₁ : ℝ≥0 → Ω₁ → ℝ}
    {ℱ₁ : Filtration ℝ≥0 m₁} (hW₁ : IsFilteredPreBrownianReal ℱ₁ W₁ P₁)
    (hm₁ : ∀ t : ℝ≥0, Measurable (W₁ t)) (hc₁ : ∀ ω₁ : Ω₁, Continuous (fun t ↦ W₁ t ω₁))
    (h0₁ : ∀ ω₁ : Ω₁, W₁ 0 ω₁ = 0) {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {N₂ : Ω₂ → Measure ℝ≥0} (hN₂ : Measurable N₂) {γ : ℝ≥0}
    (hPois₂ : IsPoissonRandomMeasure P₂ N₂ ((γ : ℝ≥0∞) • nnvolume))
    (hlap₂ : ∀ f : ℝ≥0 → ℝ≥0∞, Measurable f →
      P₂.laplaceFunctional N₂ f =
        ENNReal.expNeg (∫⁻ x, 1 - ENNReal.expNeg (f x) ∂((γ : ℝ≥0∞) • nnvolume))) :
    IsBrownianPoissonSetup (prodFiltration ℱ₁ (poissonRestrictionFiltration N₂ hN₂))
      (fun t (ω : Ω₁ × Ω₂) ↦ W₁ t ω.1) (fun ω : Ω₁ × Ω₂ ↦ N₂ ω.2) γ (P₁.prod P₂) := by
  let ℱ₂ : Filtration ℝ≥0 m₂ := poissonRestrictionFiltration N₂ hN₂
  have hfst_mp : MeasurePreserving (@Prod.fst Ω₁ Ω₂) (P₁.prod P₂) P₁ := measurePreserving_fst
  have hsnd_mp : MeasurePreserving (@Prod.snd Ω₁ Ω₂) (P₁.prod P₂) P₂ := measurePreserving_snd
  have hind_W_sup : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (MeasurableSpace.comap
          ((fun (u : ℝ≥0) (ω : Ω₁ × Ω₂) ↦ W₁ u ω.1) t -
            (fun (u : ℝ≥0) (ω : Ω₁ × Ω₂) ↦ W₁ u ω.1) s) inferInstance)
        (prodFiltration ℱ₁ ℱ₂ s ⊔
          MeasurableSpace.comap (fun ω : Ω₁ × Ω₂ ↦ N₂ ω.2) inferInstance) (P₁.prod P₂) := by
    intro s t hst
    let sW : SubMeas Ω₁ := ⟨MeasurableSpace.comap (W₁ t - W₁ s) inferInstance,
      ((hm₁ t).sub (hm₁ s)).comap_le⟩
    let sF₁ : SubMeas Ω₁ := ⟨ℱ₁ s, ℱ₁.le s⟩
    let sTop₁ : SubMeas Ω₁ := ⟨m₁, le_rfl⟩
    let sTop₂ : SubMeas Ω₂ := ⟨m₂, le_rfl⟩
    have h1 := indep_comap_fst_prod (P₁ := P₁) (P₂ := P₂) sF₁ sW (hW₁.indep_sub hst).symm
    have h2 : Indep (MeasurableSpace.comap (@Prod.snd Ω₁ Ω₂) m₂)
        (MeasurableSpace.comap (@Prod.fst Ω₁ Ω₂) (ℱ₁ s) ⊔
          MeasurableSpace.comap (@Prod.fst Ω₁ Ω₂) sW.ms) (P₁.prod P₂) :=
      indep_of_indep_of_le_right (indep_comap_fst_snd_prod sTop₁ sTop₂).symm
        (sup_le (MeasurableSpace.comap_mono (ℱ₁.le s)) (MeasurableSpace.comap_mono sW.le))
    have hsup := (h1.sup_left h2 (comap_fst_le_prod sF₁)
      (comap_snd_le_prod sTop₂) (comap_fst_le_prod sW)).symm
    rw [show MeasurableSpace.comap ((fun (u : ℝ≥0) (ω : Ω₁ × Ω₂) ↦ W₁ u ω.1) t -
          (fun (u : ℝ≥0) (ω : Ω₁ × Ω₂) ↦ W₁ u ω.1) s) inferInstance =
        MeasurableSpace.comap (@Prod.fst Ω₁ Ω₂) sW.ms by rw [MeasurableSpace.comap_comp]; rfl]
    refine indep_of_indep_of_le_right hsup (sup_le
      (sup_le le_sup_left ((MeasurableSpace.comap_mono (ℱ₂.le s)).trans le_sup_right)) ?_)
    rw [show (fun ω : Ω₁ × Ω₂ ↦ N₂ ω.2) = N₂ ∘ Prod.snd from rfl, ← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono hN₂.comap_le).trans le_sup_right
  refine
    { isFilteredBrownian := Adapted.isFilteredPreBrownianReal
        (fun t ↦ (hW₁.adapted t).comp (show @Measurable (Ω₁ × Ω₂) Ω₁
          (prodFiltration ℱ₁ ℱ₂ t) (ℱ₁ t) Prod.fst from measurable_iff_comap_le.mpr le_sup_left))
        (.of_forall fun ω ↦ h0₁ ω.1)
        (fun s t hst ↦ ⟨(((hm₁ t).sub (hm₁ s)).comp measurable_fst).aemeasurable, by
          rw [show ((fun (u : ℝ≥0) (ω : Ω₁ × Ω₂) ↦ W₁ u ω.1) t -
                   (fun (u : ℝ≥0) (ω : Ω₁ × Ω₂) ↦ W₁ u ω.1) s) = (W₁ t - W₁ s) ∘ Prod.fst from rfl,
            ← Measure.map_map ((hm₁ t).sub (hm₁ s)) measurable_fst,
            hfst_mp.map_eq, (hW₁.hasLaw_sub_of_le hst).map_eq]⟩)
        (fun s t hst ↦ indep_of_indep_of_le_right (hind_W_sup hst) le_sup_left)
      ae_continuous_W := .of_forall fun ω ↦ hc₁ ω.1
      isPoisson := isPoissonRandomMeasure_of_laplaceFunctional (hN₂.comp measurable_snd)
        fun f hf ↦ by
          have hmap := Measure.laplaceFunctional_map (P₁.prod P₂) measurable_snd hN₂ hf
          rw [hsnd_mp.map_eq] at hmap; exact hmap.symm.trans (hlap₂ f hf)
      adapted_N := fun t ↦ by
        have h1 : Measurable[ℱ₂ t] (fun ω₂ : Ω₂ ↦ (N₂ ω₂).real (Set.Ioc 0 t)) := by
          rw [show (fun ω₂ : Ω₂ ↦ (N₂ ω₂).real (Set.Ioc 0 t)) =
              (fun ν : Measure ℝ≥0 ↦ ν.real Set.univ) ∘
                (fun ω₂ : Ω₂ ↦ (N₂ ω₂).restrict (Set.Ioc 0 t)) by ext ω₂; simp [measureReal_def]]
          exact ((Measure.measurable_coe MeasurableSet.univ).ennreal_toReal).comp
            (measurable_iff_comap_le.mpr le_rfl)
        exact h1.comp (show @Measurable (Ω₁ × Ω₂) Ω₂ (prodFiltration ℱ₁ ℱ₂ t) (ℱ₂ t) Prod.snd from
          measurable_iff_comap_le.mpr le_sup_right)
      indep_N_Ioc := fun s t hst ↦ by
        have hind₂ : Indep
            (MeasurableSpace.comap (fun ω₂ : Ω₂ ↦ (N₂ ω₂).restrict (Set.Ioc s t)) inferInstance)
            (ℱ₂ s) P₂ := (IndepFun_iff_Indep _ _ P₂).mp <|
          hPois₂.indepFun_restrict measurableSet_Ioc measurableSet_Ioc
            (Set.Ioc_disjoint_Ioc_of_le le_rfl).symm
        let sN : SubMeas Ω₂ := ⟨MeasurableSpace.comap
          (fun ω₂ : Ω₂ ↦ (N₂ ω₂).restrict (Set.Ioc s t)) inferInstance,
          ((measurable_restrict_set measurableSet_Ioc).comp hN₂).comap_le⟩
        let sF₂ : SubMeas Ω₂ := ⟨ℱ₂ s, ℱ₂.le s⟩
        let sF₁ : SubMeas Ω₁ := ⟨ℱ₁ s, ℱ₁.le s⟩
        let sTop₂ : SubMeas Ω₂ := ⟨m₂, le_rfl⟩
        have h1 := indep_comap_snd_prod (P₁ := P₁) (P₂ := P₂) sF₂ sN hind₂.symm
        have h2 : Indep (MeasurableSpace.comap (@Prod.fst Ω₁ Ω₂) (ℱ₁ s))
            (MeasurableSpace.comap (@Prod.snd Ω₁ Ω₂) (ℱ₂ s) ⊔
              MeasurableSpace.comap (@Prod.snd Ω₁ Ω₂) sN.ms) (P₁.prod P₂) :=
          indep_of_indep_of_le_right (indep_comap_fst_snd_prod sF₁ sTop₂)
            (sup_le (MeasurableSpace.comap_mono (ℱ₂.le s)) (MeasurableSpace.comap_mono sN.le))
        rw [show MeasurableSpace.comap (fun ω : Ω₁ × Ω₂ ↦ (N₂ ω.2).restrict (Set.Ioc s t))
            inferInstance = MeasurableSpace.comap (@Prod.snd Ω₁ Ω₂) sN.ms by
          rw [MeasurableSpace.comap_comp]; rfl]
        exact indep_of_indep_of_le_right
          ((h1.sup_left h2 (comap_snd_le_prod sF₂) (comap_fst_le_prod sF₁)
            (comap_snd_le_prod sN)).symm) (sup_comm _ _).le
      indep_W_sub_sup_N := hind_W_sup }

/-- Concrete realization of a nontrivial probability space carrying an independent Brownian motion
and homogeneous Poisson random measure of intensity `\gamma` on a complete right-continuous
filtration. -/
theorem exists_brownianPoissonSetup (γ : ℝ≥0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℋ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (Nγ : Ω → Measure ℝ≥0) (P : @Measure Ω mΩ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ P ∧ ℋ.IsRightContinuous ∧
      (∀ A : Set Ω, @MeasurableSet Ω mΩ A → P A = 0 → MeasurableSet[ℋ 0] A) ∧
      IsBrownianPoissonSetup ℋ W Nγ γ P := by
  have hm₁ : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have : IsLocallyFiniteMeasure ((γ : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hSetup₀ := isBrownianPoissonSetup_prod (P₁ := stdWienerInfinitePi)
    (isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm₁)
    measurable_gluedWienerProcess continuous_gluedWienerProcess gluedWienerProcess_zero
    (P₂ := ((γ : ℝ≥0∞) • nnvolume).poissonLaw) (N₂ := id) measurable_id
    (isPoissonRandomMeasure_poissonLaw ((γ : ℝ≥0∞) • nnvolume))
    (fun _ hf ↦ Measure.laplaceFunctional_poissonLaw ((γ : ℝ≥0∞) • nnvolume) hf)
  let ℋ₀ := prodFiltration (Filtration.natural gluedWienerProcess hm₁)
    (poissonRestrictionFiltration (id : Measure ℝ≥0 → Measure ℝ≥0) measurable_id)
  let P : Measure ((ℕ → C(unitInterval, ℝ)) × Measure ℝ≥0) :=
    stdWienerInfinitePi.prod ((γ : ℝ≥0∞) • nnvolume).poissonLaw
  refine ⟨(ℕ → C(unitInterval, ℝ)) × Measure ℝ≥0, inferInstance,
    (ℋ₀.ambientNullAugmentation P).rightCont,
    fun t ω ↦ gluedWienerProcess t ω.1, Prod.snd, P,
    ⟨(0, 0), ((fun _ ↦ ContinuousMap.const unitInterval 1), 0), fun h ↦
      zero_ne_one (congrArg (fun p : (ℕ → C(unitInterval, ℝ)) × Measure ℝ≥0 ↦ p.1 0 0) h)⟩,
    inferInstance, inferInstance, fun A hA hPA ↦
      (ℋ₀.ambientNullAugmentation P).le_rightCont 0 A
        (ℋ₀.measurableSet_ambientNullAugmentation_of_null P 0 hA hPA),
    hSetup₀.ambientNullAugmentation.rightCont⟩

end FiltrationAndModel

end Papers.arxiv_2312_17131

end
