module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Botao Hao, Rahul Jain, Tor Lattimore,
   Benjamin Van Roy, Zheng Wen, "Leveraging Demonstrations to Improve Online Learning: Quality
   Matters", arXiv:2302.03319 (v4), https://arxiv.org/abs/2302.03319. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03319.Setting
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Probability.Moments.SubGaussian
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Continuous Conditional Mutual Information, Chain Rule, and TS Information Ratio

Establishes the continuous-observation information-theoretic bounds needed for Bayesian bandit
regret analysis on general `StandardBorelSpace` observation spaces (`arXiv:2302.03319v4`,
Section 4 and Appendices A--B):

1. Discrete-left mutual information is bounded by the Shannon entropy of the discrete left
   marginal (`mutualInfo_le_shannonEntropy_fst`) on any measurable target space.
2. Conditional Shannon entropy given a general measurable random variable (`condEntropyGiven`),
   the upper bound `(condMutualInfoRV X Y U P).toReal ≤ condEntropyGiven X U P`, and the
   telescoping continuous chain rule over observation histories with offline demonstrations
   (`sum_condMutualInfoRV_historyWithOffline_le`).
3. Conditional Shannon entropy bound in terms of an informative action-set map
   (`condEntropyGiven_le_log_expected_card`) via regular conditional distribution disintegration.
4. Posterior Thompson Sampling subset information-ratio inequality (`ts_subset_info_ratio_bound`)
   for sub-Gaussian reward distributions on continuous reward spaces.
-/

public section

namespace Papers.arxiv_2302_03319

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

section DiscreteLeftMutualInfo

/-- For a finite discrete-left space `A` and an arbitrary measurable space `Z`, the mutual
information of any probability measure `ρ` on `A × Z` is at most the discrete Shannon entropy of
its first marginal `ρ.fst`. -/
theorem mutualInfo_le_shannonEntropy_fst {A Z : Type*}
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace Z] (ρ : Measure (A × Z)) [IsProbabilityMeasure ρ] :
    mutualInfo ρ ≤ shannonEntropy ρ.fst := by
  let _ : Fintype A := Fintype.ofFinite A
  let ρa : A → Measure Z := fun a ↦
    if ρ.fst {a} = 0 then ρ.snd else (ρ.fst {a})⁻¹ • (ρ.restrict ({a} ×ˢ Set.univ)).map Prod.snd
  have hprob : ∀ a : A, IsProbabilityMeasure (ρa a) := fun a ↦ by
    dsimp only [ρa]
    split_ifs with ha
    · infer_instance
    · refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul,
        Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Set.prod_univ,
        ← Measure.fst_apply (measurableSet_singleton a)]
      exact ENNReal.inv_mul_cancel ha (measure_ne_top _ _)
  let κ : Kernel A Z :=
    { toFun := ρa
      measurable' := Measure.measurable_of_measurable_coe _ fun _ _ ↦
        fun _ _ ↦ (Set.toFinite _).measurableSet }
  have hκ : IsMarkovKernel κ := ⟨fun a ↦ hprob a⟩
  have hdisj : ρ = ρ.fst ⊗ₘ κ := by
    ext s hs
    rw [Measure.compProd_apply hs, lintegral_fintype]
    have hsum : ∑ a : A, κ a (Prod.mk a ⁻¹' s) * ρ.fst {a} =
        ∑ a : A, ρ (s ∩ ({a} ×ˢ Set.univ)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change ρa a (Prod.mk a ⁻¹' s) * ρ.fst {a} = _
      dsimp only [ρa]
      split_ifs with ha
      · rw [ha, mul_zero]
        exact (measure_mono_null Set.inter_subset_right (by
          rwa [Set.prod_univ, ← Measure.fst_apply (measurableSet_singleton a)])).symm
      · rw [smul_apply, smul_eq_mul,
          Measure.map_apply measurable_snd (measurable_prodMk_left hs),
          Measure.restrict_apply (measurable_snd (measurable_prodMk_left hs)),
          mul_assoc, mul_comm _ (ρ.fst {a}), ← mul_assoc,
          ENNReal.inv_mul_cancel ha (measure_ne_top _ _), one_mul]
        congr 1
        ext ⟨a', z⟩
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
          Set.mem_univ, and_true]
        exact ⟨fun ⟨hz, ha'⟩ ↦ ⟨ha'.symm ▸ hz, ha'⟩, fun ⟨hz, ha'⟩ ↦ ⟨ha' ▸ hz, ha'⟩⟩
    rw [hsum, ← measure_biUnion_finset]
    · congr 1
      ext ⟨a, z⟩
      simp
    · intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨x, z⟩ ⟨_, hxa, _⟩ ⟨_, hxb, _⟩
      exact hab (hxa.symm.trans hxb)
    · intro a _
      exact hs.inter ((measurableSet_singleton a).prod MeasurableSet.univ)
  have hprod : ρ.fst.prod ρ.snd = ρ.fst ⊗ₘ Kernel.const A ρ.snd := Measure.compProd_const.symm
  rw [mutualInfo_def]
  have hkl_eq : klDiv ρ (ρ.fst.prod ρ.snd) =
      klDiv (ρ.fst ⊗ₘ κ) (ρ.fst ⊗ₘ Kernel.const A ρ.snd) := by
    rw [hprod]
    conv_lhs => arg 1; rw [hdisj]
  rw [hkl_eq, TauCeti.klDiv_compProd_right, lintegral_fintype]
  have hterm : ∀ a : A, klDiv (κ a) (Kernel.const A ρ.snd a) * ρ.fst {a} ≤
      ENNReal.ofReal (Real.negMulLog (ρ.fst.real {a})) := fun a ↦ by
    rw [Kernel.const_apply]
    change klDiv (ρa a) ρ.snd * ρ.fst {a} ≤ _
    by_cases ha : ρ.fst {a} = 0
    · simp [ha, Measure.real]
    · have hle_snd : ∀ s, MeasurableSet s → ρ.fst {a} * ρa a s ≤ ρ.snd s := fun s hs ↦ by
        dsimp only [ρa]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha), smul_apply, smul_eq_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel ha (measure_ne_top _ _), one_mul,
          Measure.map_apply measurable_snd hs, Measure.restrict_apply (measurable_snd hs),
          Measure.snd_apply hs]
        refine measure_mono ?_
        rintro ⟨x, z⟩ ⟨hz, _⟩
        exact hz
      have hac : ρa a ≪ ρ.snd := Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ by
        have h0 := hle_snd s hs
        rw [hs0, nonpos_iff_eq_zero, mul_eq_zero] at h0
        exact h0.resolve_left ha
      have ha_pos : 0 < ρ.fst.real {a} := ENNReal.toReal_pos ha (measure_ne_top _ _)
      have ha_le_one : ρ.fst.real {a} ≤ 1 := by
        have hm := measureReal_mono (μ := ρ.fst) (Set.subset_univ ({a} : Set A))
        rwa [probReal_univ] at hm
      have hkl_le : klDiv (ρa a) ρ.snd ≤ ENNReal.ofReal (-Real.log (ρ.fst.real {a})) := by
        rw [klDiv_eq_lintegral_klFun_of_ac hac]
        have hrn_enn : ∀ᵐ z ∂ρ.snd, ρ.fst {a} * (ρa a).rnDeriv ρ.snd z ≤ 1 := by
          refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
            (measurable_const.mul (Measure.measurable_rnDeriv _ _)) fun E hE _ ↦ ?_
          rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
            Measure.setLIntegral_rnDeriv hac, setLIntegral_one]
          exact hle_snd E hE
        have hrn_snd : ∀ᵐ z ∂ρ.snd,
            ((ρa a).rnDeriv ρ.snd z).toReal ≤ (ρ.fst.real {a})⁻¹ := by
          filter_upwards [hrn_enn] with z hz
          have hz_enn : (ρa a).rnDeriv ρ.snd z ≤ (ρ.fst {a})⁻¹ := by
            simpa using (ENNReal.mul_le_iff_le_inv ha (measure_ne_top _ _)).1 hz
          have hfin : (ρ.fst {a})⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr ha
          simpa [Measure.real, ENNReal.toReal_inv] using
            (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin hz_enn) hfin).2 hz_enn
        let r : Z → ℝ := fun z ↦ ((ρa a).rnDeriv ρ.snd z).toReal
        have hr_meas : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
        have hr_int : Integrable r ρ.snd :=
          Measure.integrable_toReal_rnDeriv (μ := ρa a) (ν := ρ.snd)
        have hr_integral : ∫ z, r z ∂ρ.snd = 1 := by
          rw [Measure.integral_toReal_rnDeriv hac, probReal_univ]
        let C : ℝ := Real.exp (-1) + (ρ.fst.real {a})⁻¹ * (-Real.log (ρ.fst.real {a}))
        have hrlog_int : Integrable (fun z ↦ r z * Real.log (r z)) ρ.snd := by
          refine Integrable.of_bound
            (hr_meas.mul (Real.measurable_log.comp hr_meas)).aestronglyMeasurable C ?_
          filter_upwards [hrn_snd] with z hz
          rw [Real.norm_eq_abs, abs_le]
          have hr_nn : 0 ≤ r z := ENNReal.toReal_nonneg
          have hlow : -Real.exp (-1) ≤ r z * Real.log (r z) := by
            rcases hr_nn.eq_or_lt with hr0 | hrpos
            · rw [← hr0, zero_mul]
              exact neg_nonpos.mpr (Real.exp_pos (-1)).le
            · have h1 := Real.add_one_le_exp (-1 + -Real.log (r z))
              rw [add_right_comm (-1) (-Real.log (r z)) 1, neg_add_cancel, zero_add,
                Real.exp_add, Real.exp_neg (Real.log (r z)), Real.exp_log hrpos] at h1
              have h2 := mul_le_mul_of_nonneg_left h1 hrpos.le
              rw [mul_comm (Real.exp (-1)), ← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul] at h2
              linarith
          have hhigh :
              r z * Real.log (r z) ≤ (ρ.fst.real {a})⁻¹ * (-Real.log (ρ.fst.real {a})) := by
            rcases hr_nn.eq_or_lt with hr0 | hrpos
            · rw [← hr0, zero_mul]
              exact mul_nonneg (inv_nonneg.mpr ha_pos.le)
                (neg_nonneg.mpr (Real.log_nonpos ha_pos.le ha_le_one))
            · have hlog : Real.log (r z) ≤ -Real.log (ρ.fst.real {a}) := by
                rw [← Real.log_inv]
                exact Real.log_le_log hrpos hz
              exact (mul_le_mul_of_nonneg_left hlog hr_nn).trans
                (mul_le_mul_of_nonneg_right hz
                  (neg_nonneg.mpr (Real.log_nonpos ha_pos.le ha_le_one)))
          constructor
          · linarith [show 0 ≤ (ρ.fst.real {a})⁻¹ * (-Real.log (ρ.fst.real {a})) from
              mul_nonneg (inv_nonneg.mpr ha_pos.le)
                (neg_nonneg.mpr (Real.log_nonpos ha_pos.le ha_le_one))]
          · linarith [Real.exp_pos (-1)]
        have hklFun_int : Integrable (fun z ↦ klFun (r z)) ρ.snd := by
          have heq : (fun z ↦ klFun (r z)) = fun z ↦ r z * Real.log (r z) + 1 - r z :=
            funext fun z ↦ rfl
          rw [heq]
          exact (hrlog_int.add (integrable_const 1)).sub hr_int
        have hklFun_nn : ∀ z, 0 ≤ klFun (r z) := fun z ↦ klFun_nonneg ENNReal.toReal_nonneg
        rw [← ofReal_integral_eq_lintegral_ofReal hklFun_int (ae_of_all _ hklFun_nn)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsplit_int : ∫ z, klFun (r z) ∂ρ.snd = ∫ z, r z * Real.log (r z) ∂ρ.snd := by
          have hsub_int : ∫ z, (r z * Real.log (r z) + 1 - r z) ∂ρ.snd =
              (∫ z, (r z * Real.log (r z) + 1) ∂ρ.snd) - ∫ z, r z ∂ρ.snd :=
            integral_sub (hrlog_int.add (integrable_const 1)) hr_int
          have hadd_int : ∫ z, (r z * Real.log (r z) + 1) ∂ρ.snd =
              (∫ z, r z * Real.log (r z) ∂ρ.snd) + ∫ _, (1 : ℝ) ∂ρ.snd :=
            integral_add hrlog_int (integrable_const 1)
          change ∫ z, (r z * Real.log (r z) + 1 - r z) ∂ρ.snd = _
          rw [hsub_int, hadd_int, integral_const, probReal_univ, smul_eq_mul, one_mul, hr_integral]
          ring
        rw [hsplit_int]
        have hae_le : (fun z ↦ r z * Real.log (r z)) ≤ᵐ[ρ.snd]
            fun z ↦ r z * (-Real.log (ρ.fst.real {a})) := by
          filter_upwards [hrn_snd] with z hz
          rcases (ENNReal.toReal_nonneg (a := (ρa a).rnDeriv ρ.snd z)).eq_or_lt with
            hr0 | hrpos
          · have hr0' : r z = 0 := hr0.symm
            simp [hr0']
          · have hlog : Real.log (r z) ≤ -Real.log (ρ.fst.real {a}) := by
              rw [← Real.log_inv]
              exact Real.log_le_log hrpos hz
            exact mul_le_mul_of_nonneg_left hlog hrpos.le
        calc ∫ z, r z * Real.log (r z) ∂ρ.snd
            ≤ ∫ z, r z * (-Real.log (ρ.fst.real {a})) ∂ρ.snd :=
              integral_mono_ae hrlog_int (hr_int.mul_const _) hae_le
          _ = (∫ z, r z ∂ρ.snd) * (-Real.log (ρ.fst.real {a})) := integral_mul_const _ _
          _ = -Real.log (ρ.fst.real {a}) := by rw [hr_integral, one_mul]
      calc klDiv (ρa a) ρ.snd * ρ.fst {a}
          ≤ ENNReal.ofReal (-Real.log (ρ.fst.real {a})) * ρ.fst {a} := by gcongr
        _ = ENNReal.ofReal (-Real.log (ρ.fst.real {a})) * ENNReal.ofReal (ρ.fst.real {a}) := by
            rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ = ENNReal.ofReal (Real.negMulLog (ρ.fst.real {a})) := by
            rw [← ENNReal.ofReal_mul (neg_nonneg.mpr (Real.log_nonpos ha_pos.le ha_le_one)),
              Real.negMulLog]
            ring_nf
  calc ∑ a : A, klDiv (κ a) (Kernel.const A ρ.snd a) * ρ.fst {a}
      ≤ ∑ a : A, ENNReal.ofReal (Real.negMulLog (ρ.fst.real {a})) :=
        Finset.sum_le_sum fun a _ ↦ hterm a
    _ = shannonEntropy ρ.fst := by rw [shannonEntropy_def, tsum_fintype]

/-- Real-valued corollary of `mutualInfo_le_shannonEntropy_fst`: for finite discrete `A` and
arbitrary measurable `Z`, `(mutualInfo ρ).toReal ≤ shannonEntropyReal ρ.fst`. -/
theorem toReal_mutualInfo_le_shannonEntropyReal_fst {A Z : Type*}
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace Z] (ρ : Measure (A × Z)) [IsProbabilityMeasure ρ] :
    (mutualInfo ρ).toReal ≤ shannonEntropyReal ρ.fst := by
  have hle := mutualInfo_le_shannonEntropy_fst ρ
  rw [shannonEntropy_eq_ofReal_shannonEntropyReal ρ.fst] at hle
  exact ENNReal.toReal_le_of_le_ofReal (shannonEntropyReal_nonneg ρ.fst) hle

end DiscreteLeftMutualInfo

section CondEntropyGivenAndChainRule

/-- Conditional Shannon entropy $H(X \mid U) = \int H(P_{X \mid U = u}) \, d(U_\# P)$ of a
finite-valued random variable $X$ given an arbitrary measurable random variable $U$. -/
noncomputable def condEntropyGiven {Ω A D : Type*} [MeasurableSpace Ω]
    [Fintype A] [MeasurableSpace A] [StandardBorelSpace A]
    [Nonempty A] [MeasurableSpace D]
    (X : Ω → A) (U : Ω → D) (P : Measure Ω) [IsFiniteMeasure P] : ℝ :=
  ∫ u, shannonEntropyReal (condDistrib X U P u) ∂(P.map U)

/-- Definitional unfolding of `condEntropyGiven`. -/
theorem condEntropyGiven_def {Ω A D : Type*} [MeasurableSpace Ω]
    [Fintype A] [MeasurableSpace A] [StandardBorelSpace A]
    [Nonempty A] [MeasurableSpace D]
    (X : Ω → A) (U : Ω → D) (P : Measure Ω) [IsFiniteMeasure P] :
    condEntropyGiven X U P = ∫ u, shannonEntropyReal (condDistrib X U P u) ∂(P.map U) := (rfl)

/-- Measurability and integrability of `u ↦ shannonEntropyReal (condDistrib X U P u)` under
`P.map U`. -/
theorem integrable_shannonEntropyReal_condDistrib {Ω A D : Type*} [MeasurableSpace Ω]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [StandardBorelSpace A]
    [Nonempty A] [MeasurableSpace D]
    (X : Ω → A) (U : Ω → D) (P : Measure Ω) [IsFiniteMeasure P] :
    Integrable (fun u ↦ shannonEntropyReal (condDistrib X U P u)) (P.map U) := by
  have hmeas : Measurable (fun u ↦ shannonEntropyReal (condDistrib X U P u)) := by
    simp_rw [shannonEntropyReal_def]
    refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
    have hcoeff : Measurable (fun u ↦ (condDistrib X U P u).real {a}) :=
      (Kernel.measurable_coe _ (measurableSet_singleton a)).ennreal_toReal
    exact Real.continuous_negMulLog.measurable.comp hcoeff
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.log (Fintype.card A)) ?_
  refine Filter.Eventually.of_forall fun u ↦ ?_
  rw [Real.norm_of_nonneg (shannonEntropyReal_nonneg _)]
  exact shannonEntropyReal_le_log_card _

/-- Conditional Shannon entropy `condEntropyGiven X U P` is nonnegative. -/
theorem condEntropyGiven_nonneg {Ω A D : Type*} [MeasurableSpace Ω]
    [Fintype A] [MeasurableSpace A] [StandardBorelSpace A]
    [Nonempty A] [MeasurableSpace D]
    (X : Ω → A) (U : Ω → D) (P : Measure Ω) [IsFiniteMeasure P] :
    0 ≤ condEntropyGiven X U P := by
  rw [condEntropyGiven_def]
  exact integral_nonneg fun _ ↦ shannonEntropyReal_nonneg _

/-- Conditional Shannon entropy `condEntropyGiven X U P` is bounded above by `log |A|`. -/
theorem condEntropyGiven_le_log_card {Ω A D : Type*} [MeasurableSpace Ω]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [StandardBorelSpace A]
    [Nonempty A] [MeasurableSpace D]
    (X : Ω → A) (U : Ω → D) (P : Measure Ω) [IsProbabilityMeasure P] :
    condEntropyGiven X U P ≤ Real.log (Fintype.card A) := by
  rw [condEntropyGiven_def]
  have huniv : (P.map U) Set.univ = 1 := by
    by_cases hm : AEMeasurable U P
    · rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hm (IsProbabilityMeasure.ne_zero P),
        measure_univ]
  calc ∫ u, shannonEntropyReal (condDistrib X U P u) ∂(P.map U)
      ≤ ∫ _u : D, Real.log (Fintype.card A) ∂(P.map U) :=
        integral_mono (integrable_shannonEntropyReal_condDistrib X U P)
          (integrable_const _) fun _ ↦ shannonEntropyReal_le_log_card _
    _ = Real.log (Fintype.card A) := by
        rw [integral_const, Measure.real_def, huniv, ENNReal.toReal_one, smul_eq_mul, one_mul]

/-- Conditional mutual information of a finite-valued variable `X` and a standard Borel variable
`Y` given `U` is at most the conditional Shannon entropy `condEntropyGiven X U P`. -/
theorem condMutualInfoRV_le_condEntropyGiven {Ω A Z D : Type*} [MeasurableSpace Ω]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [StandardBorelSpace A]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    [MeasurableSpace D]
    (X : Ω → A) (Y : Ω → Z) (U : Ω → D) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    (condMutualInfoRV X Y U P).toReal ≤ condEntropyGiven X U P := by
  have h1 : condMutualInfoRV X Y U P = ∫⁻ u, sampleCondMutualInfo X Y U P u ∂(P.map U) :=
    condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hX hY hU
  have hfst : condDistrib X U P =ᵐ[P.map U]
      Kernel.fst (condDistrib (fun ω ↦ (X ω, Y ω)) U P) := by
    rw [Kernel.fst_eq]
    exact condDistrib_comp hU (hX.prodMk hY) measurable_fst
  have hae : ∀ᵐ u ∂(P.map U),
      sampleCondMutualInfo X Y U P u ≤
        ENNReal.ofReal (shannonEntropyReal (condDistrib X U P u)) := by
    filter_upwards [hfst] with u hu
    rw [sampleCondMutualInfo_def]
    have hmi := mutualInfo_le_shannonEntropy_fst (condDistrib (fun ω ↦ (X ω, Y ω)) U P u)
    rw [shannonEntropy_eq_ofReal_shannonEntropyReal] at hmi
    have hu' : (condDistrib (fun ω ↦ (X ω, Y ω)) U P u).fst = condDistrib X U P u := by
      rw [hu, Kernel.fst_apply]
      rfl
    rwa [hu'] at hmi
  have hle_enn : condMutualInfoRV X Y U P ≤ ENNReal.ofReal (condEntropyGiven X U P) := by
    rw [h1]
    calc ∫⁻ u, sampleCondMutualInfo X Y U P u ∂(P.map U)
        ≤ ∫⁻ u, ENNReal.ofReal (shannonEntropyReal (condDistrib X U P u)) ∂(P.map U) :=
          lintegral_mono_ae hae
      _ = ENNReal.ofReal (∫ u, shannonEntropyReal (condDistrib X U P u) ∂(P.map U)) :=
          (ofReal_integral_eq_lintegral_ofReal (integrable_shannonEntropyReal_condDistrib X U P)
            (ae_of_all _ fun _ ↦ shannonEntropyReal_nonneg _)).symm
      _ = ENNReal.ofReal (condEntropyGiven X U P) := by rw [condEntropyGiven_def]
  exact ENNReal.toReal_le_of_le_ofReal (condEntropyGiven_nonneg X U P) hle_enn

/-- History pairing offline data `D₀` with the first `k` online observations `obs`. -/
def historyWithOffline {Ω D0 Y : Type*} {T : ℕ}
    (D₀ : Ω → D0) (obs : Fin T → Ω → Y) (k : ℕ) (hk : k ≤ T) (ω : Ω) :
    D0 × (Fin k → Y) :=
  (D₀ ω, fun j ↦ obs ⟨j.val, j.isLt.trans_le hk⟩ ω)

/-- Definitional unfolding of `historyWithOffline`. -/
theorem historyWithOffline_def {Ω D0 Y : Type*} {T : ℕ}
    (D₀ : Ω → D0) (obs : Fin T → Ω → Y) (k : ℕ) (hk : k ≤ T) (ω : Ω) :
    historyWithOffline D₀ obs k hk ω =
      (D₀ ω, fun j ↦ obs ⟨j.val, j.isLt.trans_le hk⟩ ω) := (rfl)

/-- Measurability of `historyWithOffline`. -/
@[fun_prop]
theorem measurable_historyWithOffline {Ω D0 Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace D0] [MeasurableSpace Y] {T : ℕ}
    {D₀ : Ω → D0} {obs : Fin T → Ω → Y} (hD₀ : Measurable D₀)
    (hobs : ∀ t : Fin T, Measurable (obs t)) (k : ℕ) (hk : k ≤ T) :
    Measurable (historyWithOffline D₀ obs k hk) :=
  show Measurable (fun ω ↦ (D₀ ω, fun (j : Fin k) ↦ obs ⟨j.val, j.isLt.trans_le hk⟩ ω)) from
    hD₀.prodMk (Measurable.of_eval fun (j : Fin k) ↦ hobs ⟨j.val, j.isLt.trans_le hk⟩)

private lemma mutualInfoRV_comp_equiv_right {Ω α β β' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace β']
    (e : β ≃ᵐ β') {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X (e ∘ Y) P = mutualInfoRV X Y P := by
  refine le_antisymm ?_ ?_
  · simpa [Function.id_comp] using
      mutualInfoRV_comp_le hX hY measurable_id e.measurable
  · have hback := mutualInfoRV_comp_le hX (e.measurable.comp_aemeasurable hY)
      measurable_id e.symm.measurable
    have hYeq : e.symm ∘ (e ∘ Y) = Y := by ext ω; simp
    rwa [Function.id_comp, hYeq] at hback

private lemma mutualInfoRV_ne_top_of_finite_left {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P ≠ ∞ := by
  rw [mutualInfoRV_comm hX hY, mutualInfoRV_def]
  exact mutualInfo_ne_top_of_finite_right _

private lemma condMutualInfoRV_ne_top_of_finite_left {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] [StandardBorelSpace α]
    [Nonempty α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    condMutualInfoRV X Y U P ≠ ∞ := by
  rw [condMutualInfoRV_comm hX hY hU]
  exact condMutualInfoRV_ne_top_of_finite_right Y X U P

/-- **Continuous mutual-information chain rule with offline data**:
$$\sum_{k=0}^{T-1} I(X; Y_k \mid D_0, Y_{<k}) \le H(X \mid D_0)$$
on arbitrary standard Borel observation spaces $D_0, Y$. -/
theorem sum_condMutualInfoRV_historyWithOffline_le {Ω A D0 Y : Type*} [MeasurableSpace Ω]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [StandardBorelSpace A]
    [MeasurableSpace D0]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {T : ℕ} (X : Ω → A) (D₀ : Ω → D0) (obs : Fin T → Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P]
    (hX : Measurable X) (hD₀ : Measurable D₀) (hobs : ∀ t : Fin T, Measurable (obs t)) :
    ∑ k : Fin T,
      (condMutualInfoRV X (obs k) (historyWithOffline D₀ obs k.val (le_of_lt k.isLt)) P).toReal ≤
      condEntropyGiven X D₀ P := by
  let M : ℕ → ℝ := fun k ↦
    if hk : k ≤ T then (mutualInfoRV X (historyWithOffline D₀ obs k hk) P).toReal else 0
  have hstep : ∀ k : Fin T,
      (condMutualInfoRV X (obs k) (historyWithOffline D₀ obs k.val (le_of_lt k.isLt)) P).toReal =
        M (k.val + 1) - M k.val := fun k ↦ by
    let Hk := historyWithOffline D₀ obs k.val (le_of_lt k.isLt)
    let Hk1 := historyWithOffline D₀ obs (k.val + 1) (Nat.succ_le_of_lt k.isLt)
    have hHk_m : AEMeasurable Hk P := (measurable_historyWithOffline hD₀ hobs _ _).aemeasurable
    have hHk1_m : AEMeasurable Hk1 P := (measurable_historyWithOffline hD₀ hobs _ _).aemeasurable
    let e_step : (D0 × (Fin k.val → Y)) × Y ≃ᵐ D0 × (Fin (k.val + 1) → Y) :=
      { toEquiv :=
          { toFun := fun p ↦ (p.1.1, Fin.snoc p.1.2 p.2)
            invFun := fun q ↦ ((q.1, Fin.init q.2), q.2 (Fin.last k.val))
            left_inv := fun ⟨⟨d, f⟩, y⟩ ↦ by
              ext <;> simp [Fin.init_snoc]
            right_inv := fun ⟨d, g⟩ ↦ by
              ext <;> simp [Fin.snoc_init_self] }
        measurable_toFun := by
          refine measurable_fst.fst.prodMk (Measurable.of_eval fun j ↦ ?_)
          induction j using Fin.lastCases with
          | last => simpa using measurable_snd
          | cast i =>
              simp only [Fin.snoc_castSucc]
              exact (measurable_pi_apply i).comp measurable_fst.snd
        measurable_invFun := by
          refine (measurable_fst.prodMk (Measurable.of_eval fun i ↦ ?_)).prodMk ?_
          · change Measurable fun q : D0 × (Fin (k.val + 1) → Y) ↦ q.2 i.castSucc
            exact (measurable_pi_apply i.castSucc).comp measurable_snd
          · exact (measurable_pi_apply (Fin.last k.val)).comp measurable_snd }
    have hcomp : Hk1 = e_step ∘ (fun ω ↦ (Hk ω, obs k ω)) := by
      funext ω
      apply Prod.ext
      · simp [Hk, Hk1, e_step, historyWithOffline_def]
      · funext j
        induction j using Fin.lastCases with
        | last =>
            have hk_eq : (⟨k.val, Nat.lt_of_lt_of_le (Fin.last k.val).isLt
                (Nat.succ_le_of_lt k.isLt)⟩ : Fin T) = k := Fin.ext rfl
            simp [Hk1, e_step, historyWithOffline_def, hk_eq]
        | cast i =>
            simp [Hk, Hk1, e_step, historyWithOffline_def]
    have hchain := mutualInfoRV_prod_right_eq_add_condMutualInfoRV hX.aemeasurable
      (hobs k).aemeasurable hHk_m
    have heq_mi : mutualInfoRV X Hk1 P = mutualInfoRV X (fun ω ↦ (Hk ω, obs k ω)) P := by
      rw [hcomp]
      exact mutualInfoRV_comp_equiv_right e_step hX.aemeasurable
        (hHk_m.prodMk (hobs k).aemeasurable)
    have hmi_eq : mutualInfoRV X Hk1 P =
        mutualInfoRV X Hk P + condMutualInfoRV X (obs k) Hk P := heq_mi.trans hchain
    have hfin1 : mutualInfoRV X Hk P ≠ ∞ := mutualInfoRV_ne_top_of_finite_left hX.aemeasurable hHk_m
    have hfin2 : condMutualInfoRV X (obs k) Hk P ≠ ∞ :=
      condMutualInfoRV_ne_top_of_finite_left hX.aemeasurable (hobs k).aemeasurable hHk_m
    have hreal := congrArg ENNReal.toReal hmi_eq
    rw [ENNReal.toReal_add hfin1 hfin2] at hreal
    dsimp only [M]
    rw [dite_eq_left (Nat.succ_le_of_lt k.isLt), dite_eq_left (le_of_lt k.isLt)]
    change (condMutualInfoRV X (obs k) Hk P).toReal = _
    linarith
  have hsum : ∑ k : Fin T,
      (condMutualInfoRV X (obs k) (historyWithOffline D₀ obs k.val (le_of_lt k.isLt)) P).toReal =
      M T - M 0 := by
    simp_rw [hstep]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ M (i + 1) - M i) T, Finset.sum_range_sub M T]
  let e0 : D0 × (Fin 0 → Y) ≃ᵐ D0 :=
    { toEquiv :=
        { toFun := Prod.fst
          invFun := fun d ↦ (d, Fin.elim0)
          left_inv := fun ⟨_, f⟩ ↦ Prod.ext rfl (funext fun x ↦ Fin.elim0 x)
          right_inv := fun _ ↦ rfl }
      measurable_toFun := measurable_fst
      measurable_invFun := measurable_id.prodMk (Measurable.of_eval fun j ↦ Fin.elim0 j) }
  have hM0 : M 0 = (mutualInfoRV X D₀ P).toReal := by
    dsimp only [M]
    rw [dite_eq_left (Nat.zero_le T)]
    have hD0_eq : D₀ = e0 ∘ historyWithOffline D₀ obs 0 (Nat.zero_le T) := by
      funext ω; simp [e0, historyWithOffline_def]
    rw [← mutualInfoRV_comp_equiv_right e0 hX.aemeasurable
      (measurable_historyWithOffline hD₀ hobs 0 (Nat.zero_le T)).aemeasurable, ← hD0_eq]
  have hT_eq : historyWithOffline D₀ obs T le_rfl = fun ω ↦ (D₀ ω, fun j ↦ obs j ω) := by
    funext ω
    apply Prod.ext
    · simp [historyWithOffline_def]
    · funext j
      simp [historyWithOffline_def]
  have hobs_all : AEMeasurable (fun ω (j : Fin T) ↦ obs j ω) P :=
    AEMeasurable.of_eval fun j ↦ (hobs j).aemeasurable
  have hchainT := mutualInfoRV_prod_right_eq_add_condMutualInfoRV hX.aemeasurable
    hobs_all hD₀.aemeasurable
  have hfin_D0 : mutualInfoRV X D₀ P ≠ ∞ :=
    mutualInfoRV_ne_top_of_finite_left hX.aemeasurable hD₀.aemeasurable
  have hfin_condT : condMutualInfoRV X (fun ω j ↦ obs j ω) D₀ P ≠ ∞ :=
    condMutualInfoRV_ne_top_of_finite_left hX.aemeasurable hobs_all hD₀.aemeasurable
  have hMT : M T = (mutualInfoRV X D₀ P).toReal +
      (condMutualInfoRV X (fun ω j ↦ obs j ω) D₀ P).toReal := by
    dsimp only [M]
    rw [dite_eq_left le_rfl, hT_eq, hchainT, ENNReal.toReal_add hfin_D0 hfin_condT]
  have hle_ent := condMutualInfoRV_le_condEntropyGiven X (fun ω j ↦ obs j ω) D₀ P
    hX.aemeasurable hobs_all hD₀.aemeasurable
  linarith

end CondEntropyGivenAndChainRule

section ConditionalEntropyInformativeBound

private lemma sum_action_split {A : Type*} [Fintype A] [DecidableEq A]
    (S : Finset A) (f : A → ℝ) :
    ∑ a : A, f a = (∑ a ∈ S, f a) + ∑ a ∈ Finset.univ \ S, f a := by
  rw [← Finset.sum_union Finset.disjoint_sdiff,
    Finset.union_sdiff_of_subset (Finset.subset_univ S)]

private lemma neg_sum_mul_log_le_mul_log_card_add_negMulLog' {A : Type*}
    (S : Finset A) (q : A → ℝ) (hq : ∀ a ∈ S, 0 ≤ q a) :
    -(∑ a ∈ S, q a * Real.log (q a)) ≤
      (∑ a ∈ S, q a) * Real.log (S.card : ℝ) + Real.negMulLog (∑ a ∈ S, q a) := by
  set Q := ∑ a ∈ S, q a
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg hq
  rcases eq_or_lt_of_le hQ0 with hQ_eq | hQ_pos
  · have hq0 : ∀ a ∈ S, q a = 0 := (Finset.sum_eq_zero_iff_of_nonneg hq).mp hQ_eq.symm
    have hlhs : ∑ a ∈ S, q a * Real.log (q a) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by simp [hq0 a ha]
    simp [hlhs, ← hQ_eq]
  · have hS_pos : 0 < (S.card : ℝ) := by
      have hne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [Q, hemp] at hQ_pos
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hterm : ∀ a ∈ S,
        -(q a * Real.log (q a)) - q a * Real.log (S.card : ℝ) - (-q a * Real.log Q) ≤
          Q / (S.card : ℝ) - q a := by
      intro a ha
      rcases eq_or_lt_of_le (hq a ha) with ha0 | ha_pos
      · simp only [← ha0, zero_mul, neg_zero, sub_zero]
        exact div_nonneg hQ0 (le_of_lt hS_pos)
      · have hlog := Real.log_le_sub_one_of_pos (div_pos hQ_pos (mul_pos hS_pos ha_pos))
        rw [Real.log_div (ne_of_gt hQ_pos) (ne_of_gt (mul_pos hS_pos ha_pos)),
          Real.log_mul (ne_of_gt hS_pos) (ne_of_gt ha_pos)] at hlog
        have hmul : q a * (Real.log Q - (Real.log (S.card : ℝ) + Real.log (q a))) ≤
            Q / (S.card : ℝ) - q a := by
          calc q a * (Real.log Q - (Real.log (S.card : ℝ) + Real.log (q a)))
              ≤ q a * (Q / ((S.card : ℝ) * q a) - 1) := by gcongr
            _ = Q / (S.card : ℝ) - q a := by field_simp [ne_of_gt ha_pos]
        linarith
    have hsum := Finset.sum_le_sum hterm
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ Q (ne_of_gt hS_pos)] at hsum
    rw [Real.negMulLog]
    linarith

private lemma negMulLog_one_sub_le' {δ : ℝ} (hδ1 : δ ≤ 1) :
    Real.negMulLog (1 - δ) ≤ δ := by
  rcases eq_or_lt_of_le hδ1 with h1 | hlt1
  · simp [h1]
  · have hpos : 0 < 1 - δ := by linarith
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hinv
    have hmul : (1 - δ) * (-Real.log (1 - δ)) ≤ (1 - δ) * ((1 - δ)⁻¹ - 1) := by gcongr
    rw [mul_sub, mul_inv_cancel₀ (ne_of_gt hpos), mul_one] at hmul
    rw [Real.negMulLog]
    linarith

/-- Monotonicity of $x \mapsto x \log(K / x) + x$ on $[0, 1]$ for $K \ge 1$. -/
theorem mul_log_div_add_self_mono {K δ ε : ℝ} (hK : 1 ≤ K)
    (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε) (hε1 : ε ≤ 1) :
    δ * Real.log K + Real.negMulLog δ + δ ≤ ε * Real.log (K / ε) + ε := by
  have hε0 : 0 ≤ ε := hδ0.trans hδε
  have hK0 : 0 < K := by linarith
  rcases eq_or_lt_of_le hε0 with hε_eq | hε_pos
  · have hδ_eq : δ = 0 := le_antisymm (hε_eq ▸ hδε) hδ0
    simp [← hε_eq, hδ_eq]
  · rw [Real.log_div (ne_of_gt hK0) (ne_of_gt hε_pos), Real.negMulLog]
    rcases eq_or_lt_of_le hδ0 with hδ_eq | hδ_pos
    · have hlogε : Real.log ε ≤ 0 := Real.log_nonpos (le_of_lt hε_pos) hε1
      have h1 : 0 ≤ ε * Real.log K := mul_nonneg (le_of_lt hε_pos) (Real.log_nonneg hK)
      have h2 : 0 ≤ -ε * Real.log ε := by nlinarith
      simp [← hδ_eq]
      linarith
    · have hlog_step : δ * (Real.log ε - Real.log δ) ≤ ε - δ := by
        have h := Real.log_le_sub_one_of_pos (div_pos hε_pos hδ_pos)
        rw [Real.log_div (ne_of_gt hε_pos) (ne_of_gt hδ_pos)] at h
        calc δ * (Real.log ε - Real.log δ)
            ≤ δ * (ε / δ - 1) := by gcongr
          _ = ε - δ := by field_simp [ne_of_gt hδ_pos]
      have hdiff_step : (ε - δ) * Real.log ε ≤ (ε - δ) * Real.log K :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hε_pos (hε1.trans hK)) (by linarith)
      linarith

/-- Pointwise Shannon entropy bound relative to $S \subseteq \mathcal{A}$
(`appendix.tex`, Eqs. `eqn:entropy1`--`eqn:entropy3`). -/
theorem neg_sum_mul_log_le_pointwise {A : Type*} [Fintype A] [DecidableEq A]
    (S : Finset A) (q : A → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a : A, q a = 1) :
    -(∑ a : A, q a * Real.log (q a)) ≤
      Real.log (S.card : ℝ) +
        (∑ a ∈ Finset.univ \ S, q a) * Real.log (Fintype.card A : ℝ) +
        Real.negMulLog (∑ a ∈ Finset.univ \ S, q a) +
        ∑ a ∈ Finset.univ \ S, q a := by
  set δ := ∑ a ∈ Finset.univ \ S, q a
  have hsplit := sum_action_split S (fun a ↦ q a * Real.log (q a))
  have hmass : (∑ a ∈ S, q a) + δ = 1 :=
    (sum_action_split S q).symm.trans hq1
  have hδ0 : 0 ≤ δ := Finset.sum_nonneg fun a _ ↦ hq0 a
  have hQS0 : 0 ≤ ∑ a ∈ S, q a := Finset.sum_nonneg fun a _ ↦ hq0 a
  have hb1 := neg_sum_mul_log_le_mul_log_card_add_negMulLog' S q (fun a _ ↦ hq0 a)
  have hb2 :=
    neg_sum_mul_log_le_mul_log_card_add_negMulLog' (Finset.univ \ S) q (fun a _ ↦ hq0 a)
  have hlogS : 0 ≤ Real.log (S.card : ℝ) := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · simp [h0]
    · exact Real.log_nonneg (Nat.one_le_cast.mpr hpos)
  have hQS_logS : (∑ a ∈ S, q a) * Real.log (S.card : ℝ) ≤ Real.log (S.card : ℝ) := by nlinarith
  have hneg_QS : Real.negMulLog (∑ a ∈ S, q a) ≤ δ := by
    rw [show ∑ a ∈ S, q a = 1 - δ by linarith]
    exact negMulLog_one_sub_le' (by linarith)
  have hlog_comp : δ * Real.log ((Finset.univ \ S).card : ℝ) ≤
      δ * Real.log (Fintype.card A : ℝ) := by
    rcases eq_or_lt_of_le hδ0 with hδ_eq | hδ_pos
    · simp [← hδ_eq]
    · have hcomp_pos : 0 < ((Finset.univ \ S).card : ℝ) := by
        by_contra hle
        push Not at hle
        have hcard0 : (Finset.univ \ S).card = 0 :=
          Nat.eq_zero_of_not_pos fun hp ↦ not_lt.mpr hle (Nat.cast_pos.mpr hp)
        rw [Finset.card_eq_zero] at hcard0
        have hemp : δ = 0 := by dsimp only [δ]; rw [hcard0, Finset.sum_empty]
        linarith
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log hcomp_pos (Nat.cast_le.mpr (Finset.card_le_univ _))) hδ0
  linarith

/-- Jensen's inequality for `Real.log` on strictly positive integrable functions. -/
theorem integral_log_le_log_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_pos : ∀ ω, 0 < f ω)
    (hf_int : Integrable f P) (hlog_int : Integrable (fun ω ↦ Real.log (f ω)) P) :
    ∫ ω, Real.log (f ω) ∂P ≤ Real.log (∫ ω, f ω ∂P) := by
  set m := ∫ ω, f ω ∂P
  have hm_pos : 0 < m := by
    rw [integral_pos_iff_support_of_nonneg (fun ω ↦ le_of_lt (hf_pos ω)) hf_int]
    have hsupp : Function.support f = Set.univ := by ext ω; simp [ne_of_gt (hf_pos ω)]
    rw [hsupp]; simp
  have h1 : Integrable (fun ω ↦ f ω / m - 1) P :=
    (hf_int.div_const m).sub (integrable_const (1 : ℝ))
  calc ∫ ω, Real.log (f ω) ∂P
      ≤ ∫ ω, (Real.log m + (f ω / m - 1)) ∂P :=
        integral_mono hlog_int ((integrable_const _).add h1) fun ω ↦ by
          have h := Real.log_le_sub_one_of_pos (div_pos (hf_pos ω) hm_pos)
          rw [Real.log_div (ne_of_gt (hf_pos ω)) (ne_of_gt hm_pos)] at h
          linarith
    _ = Real.log m + (m / m - 1) := by
        rw [integral_add (integrable_const (Real.log m)) h1,
          integral_sub (hf_int.div_const m) (integrable_const (1 : ℝ)),
          integral_div, integral_const, integral_const]
        simp [m, Measure.real_def]
    _ = Real.log m := by rw [div_self (ne_of_gt hm_pos)]; ring

/-- Jensen's inequality for `Real.negMulLog` on $[0, 1]$-valued integrable functions. -/
theorem integral_negMulLog_le_negMulLog_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {δ : Ω → ℝ} (hδ0 : ∀ ω, 0 ≤ δ ω) (hδ1 : ∀ ω, δ ω ≤ 1)
    (hδ_int : Integrable δ P) :
    Integrable (fun ω ↦ Real.negMulLog (δ ω)) P ∧
      ∫ ω, Real.negMulLog (δ ω) ∂P ≤ Real.negMulLog (∫ ω, δ ω ∂P) := by
  have hneg_int : Integrable (fun ω ↦ Real.negMulLog (δ ω)) P :=
    Integrable.of_bound
      (Real.continuous_negMulLog.comp_aestronglyMeasurable hδ_int.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.negMulLog_nonneg (hδ0 ω) (hδ1 ω))]
        calc Real.negMulLog (δ ω) = Real.negMulLog (1 - (1 - δ ω)) := by ring_nf
          _ ≤ 1 - δ ω := negMulLog_one_sub_le' (by linarith [hδ0 ω])
          _ ≤ 1 := by linarith [hδ0 ω])
  refine ⟨hneg_int, ?_⟩
  set m := ∫ ω, δ ω ∂P
  have hm0 : 0 ≤ m := integral_nonneg hδ0
  have hm1 : m ≤ 1 := by
    calc m ≤ ∫ _ω : Ω, (1 : ℝ) ∂P := integral_mono hδ_int (integrable_const 1) hδ1
      _ = 1 := by simp [Measure.real_def]
  rcases eq_or_lt_of_le hm0 with hm_eq | hm_pos
  · have hδ_ae : δ =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg hδ0 hδ_int).mp hm_eq.symm
    have hneg_ae : (fun ω ↦ Real.negMulLog (δ ω)) =ᵐ[P] 0 := by
      filter_upwards [hδ_ae] with ω hω; simp [hω]
    rw [integral_congr_ae hneg_ae]; simp [← hm_eq]
  · have hlin_int : Integrable (fun ω ↦ Real.negMulLog m + (-Real.log m - 1) * (δ ω - m)) P :=
      (integrable_const _).add ((hδ_int.sub (integrable_const m)).const_mul _)
    calc ∫ ω, Real.negMulLog (δ ω) ∂P
        ≤ ∫ ω, (Real.negMulLog m + (-Real.log m - 1) * (δ ω - m)) ∂P :=
          integral_mono hneg_int hlin_int fun ω ↦ by
            rcases eq_or_lt_of_le (hδ0 ω) with hδω0 | hδω_pos
            · simp only [← hδω0, zero_sub, mul_neg, Real.negMulLog]
              linarith [Real.log_nonpos (le_of_lt hm_pos) hm1]
            · have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hδω_pos)
              rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt hδω_pos)] at hlog
              have hmul : δ ω * (Real.log m - Real.log (δ ω)) ≤ m - δ ω := by
                calc δ ω * (Real.log m - Real.log (δ ω))
                    ≤ δ ω * (m / δ ω - 1) := by gcongr
                  _ = m - δ ω := by field_simp [ne_of_gt hδω_pos]
              have hlin_id : -m * Real.log m + (-Real.log m - 1) * (δ ω - m) +
                  δ ω * Real.log (δ ω) =
                  (m - δ ω) - δ ω * (Real.log m - Real.log (δ ω)) := by ring
              rw [Real.negMulLog, Real.negMulLog]
              linarith
      _ = Real.negMulLog m + (-Real.log m - 1) * (m - m) := by
          have h1 : Integrable (fun ω ↦ (-Real.log m - 1) * (δ ω - m)) P :=
            (hδ_int.sub (integrable_const m)).const_mul (-Real.log m - 1)
          rw [integral_add (integrable_const (Real.negMulLog m)) h1,
            integral_const_mul, integral_sub hδ_int (integrable_const m),
            integral_const, integral_const]
          simp [m, Measure.real_def]
      _ = Real.negMulLog m := by ring

/-- **Conditional entropy bound via an informative set map** `Ufn : D0 → Finset A` (`appendix.tex`,
Eqs. `eqn:entropy1`--`eqn:entropy3`):
$$H(X \mid D_0) \le \log\bigl(\mathbb{E}[|\mathcal{U}(D_0)|]\bigr) +
\varepsilon \log(|A| / \varepsilon) + \varepsilon.$$ -/
theorem condEntropyGiven_le_log_expected_card {Ω A D0 : Type*} [MeasurableSpace Ω]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [StandardBorelSpace A] [MeasurableSpace D0]
    (X : Ω → A) (D₀ : Ω → D0) (Ufn : D0 → Finset A) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : Measurable X) (hD₀ : Measurable D₀)
    (hU_meas : ∀ a : A, MeasurableSet {d : D0 | a ∈ Ufn d})
    (hU_nonempty : ∀ d : D0, 1 ≤ (Ufn d).card)
    {ε : ℝ} (hε1 : ε ≤ 1)
    (hinfo : 1 - ε ≤ P.real {ω | X ω ∈ Ufn (D₀ ω)}) :
    condEntropyGiven X D₀ P ≤
      Real.log (∫ ω, ((Ufn (D₀ ω)).card : ℝ) ∂P) +
        ε * Real.log ((Fintype.card A : ℝ) / ε) + ε := by
  classical
  have hP_map : IsProbabilityMeasure (P.map D₀) :=
    ⟨by rw [Measure.map_apply hD₀ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hU_card_eq : (fun d : D0 ↦ ((Ufn d).card : ℝ)) =
      fun d ↦ ∑ a : A, ({d' : D0 | a ∈ Ufn d'}).indicator (fun _ ↦ (1 : ℝ)) d := by
    funext d
    have hfilt : (Ufn d).card = (Finset.univ.filter (fun a : A ↦ a ∈ Ufn d)).card := by
      congr 1; ext a; simp
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ Ufn d <;> simp [ha]
  have hU_card_meas : Measurable (fun d : D0 ↦ ((Ufn d).card : ℝ)) := by
    rw [hU_card_eq]
    refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
    exact measurable_const.indicator (hU_meas a)
  have hU_card_int : Integrable (fun d : D0 ↦ ((Ufn d).card : ℝ)) (P.map D₀) :=
    Integrable.of_bound hU_card_meas.aestronglyMeasurable (Fintype.card A)
      (Filter.Eventually.of_forall fun d ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (Finset.card_le_univ _))
  have hlogU_int : Integrable (fun d : D0 ↦ Real.log ((Ufn d).card : ℝ)) (P.map D₀) :=
    Integrable.of_bound (Real.measurable_log.comp hU_card_meas).aestronglyMeasurable
      (Real.log (Fintype.card A)) (Filter.Eventually.of_forall fun d ↦ by
        have h1 : (1 : ℝ) ≤ (Ufn d).card := Nat.one_le_cast.mpr (hU_nonempty d)
        have hle : ((Ufn d).card : ℝ) ≤ Fintype.card A := Nat.cast_le.mpr (Finset.card_le_univ _)
        rw [Real.norm_of_nonneg (Real.log_nonneg h1)]
        exact Real.log_le_log (by linarith) hle)
  have hcard_eq : ∫ d, ((Ufn d).card : ℝ) ∂(P.map D₀) = ∫ ω, ((Ufn (D₀ ω)).card : ℝ) ∂P :=
    integral_map hD₀.aemeasurable hU_card_meas.aestronglyMeasurable
  let δ : D0 → ℝ := fun d ↦ ∑ a ∈ Finset.univ \ Ufn d, (condDistrib X D₀ P d).real {a}
  have hδ_eq : δ = fun d ↦ ∑ a : A,
      ({d' : D0 | a ∉ Ufn d'}).indicator (fun d' ↦ (condDistrib X D₀ P d').real {a}) d := by
    funext d
    dsimp only [δ]
    rw [Finset.sdiff_eq_filter]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ Ufn d <;> simp [ha]
  have hδ_term_meas : ∀ a : A, Measurable (fun d : D0 ↦
      ({d' : D0 | a ∉ Ufn d'}).indicator (fun d' ↦ (condDistrib X D₀ P d').real {a}) d) :=
    fun a ↦ ((Kernel.measurable_coe _ (measurableSet_singleton a)).ennreal_toReal).indicator
      (hU_meas a).compl
  have hδ_term_int : ∀ a : A, Integrable (fun d : D0 ↦
      ({d' : D0 | a ∉ Ufn d'}).indicator (fun d' ↦ (condDistrib X D₀ P d').real {a}) d)
      (P.map D₀) := fun a ↦
    Integrable.of_bound (hδ_term_meas a).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun d ↦ by
      rw [Real.norm_eq_abs, abs_le]
      by_cases hd : d ∈ {d' : D0 | a ∉ Ufn d'}
      · rw [Set.indicator_of_mem hd]
        have hle1 : (condDistrib X D₀ P d).real {a} ≤ 1 := by
          have hm := measureReal_mono (μ := condDistrib X D₀ P d) (Set.subset_univ ({a} : Set A))
          rwa [probReal_univ] at hm
        exact ⟨by linarith [measureReal_nonneg (μ := condDistrib X D₀ P d) (s := {a})], hle1⟩
      · rw [Set.indicator_of_notMem hd]
        norm_num)
  have hδ_int_sub : ∀ s : Finset A, Integrable (fun d : D0 ↦ ∑ a ∈ s,
      ({d' : D0 | a ∉ Ufn d'}).indicator (fun d' ↦ (condDistrib X D₀ P d').real {a}) d)
      (P.map D₀) := fun s ↦ by
    refine Finset.induction_on s ?_ fun a t hat ih ↦ ?_
    · simp
    · have hsum_fn : (fun d ↦ ∑ b ∈ insert a t,
          ({d' : D0 | b ∉ Ufn d'}).indicator (fun d' ↦ (condDistrib X D₀ P d').real {b}) d) =
          fun d ↦ ({d' : D0 | a ∉ Ufn d'}).indicator
            (fun d' ↦ (condDistrib X D₀ P d').real {a}) d +
            ∑ b ∈ t, ({d' : D0 | b ∉ Ufn d'}).indicator
              (fun d' ↦ (condDistrib X D₀ P d').real {b}) d := by
        funext d
        exact Finset.sum_insert hat
      rw [hsum_fn]
      exact (hδ_term_int a).add ih
  have hδ_int : Integrable δ (P.map D₀) := by
    rw [hδ_eq]
    exact hδ_int_sub Finset.univ
  have hδ_term_eval : ∀ a : A,
      ∫ d, ({d' : D0 | a ∉ Ufn d'}).indicator
        (fun d' ↦ (condDistrib X D₀ P d').real {a}) d ∂(P.map D₀) =
      P.real {ω | a ∉ Ufn (D₀ ω) ∧ X ω = a} := fun a ↦ by
    let Sa : Set D0 := {d' : D0 | a ∉ Ufn d'}
    have hSa : MeasurableSet Sa := (hU_meas a).compl
    rw [integral_indicator hSa]
    simp_rw [measureReal_def]
    have hmeas_c : Measurable (fun d ↦ condDistrib X D₀ P d {a}) :=
      Kernel.measurable_coe _ (measurableSet_singleton a)
    have htoReal := integral_toReal (μ := (P.map D₀).restrict Sa) hmeas_c.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)
    rw [htoReal, ← lintegral_indicator hSa]
    have hlind : ∫⁻ d, Sa.indicator (fun d' ↦ condDistrib X D₀ P d' {a}) d ∂(P.map D₀) =
        ((P.map D₀) ⊗ₘ condDistrib X D₀ P) (Sa ×ˢ {a}) := by
      rw [Measure.compProd_apply (hSa.prod (measurableSet_singleton a))]
      refine lintegral_congr fun d ↦ ?_
      by_cases hd : d ∈ Sa
      · have hpre : Prod.mk d ⁻¹' (Sa ×ˢ ({a} : Set A)) = {a} := by
          ext x; simp [hd]
        simp [Set.indicator_of_mem hd, hpre]
      · have hpre : Prod.mk d ⁻¹' (Sa ×ˢ ({a} : Set A)) = ∅ := by
          ext x; simp [hd]
        simp [Set.indicator_of_notMem hd, hpre]
    have hmap_eval : ((P.map D₀) ⊗ₘ condDistrib X D₀ P) (Sa ×ˢ {a}) =
        P {ω | a ∉ Ufn (D₀ ω) ∧ X ω = a} := by
      rw [compProd_map_condDistrib hD₀.aemeasurable hX.aemeasurable,
        Measure.map_apply (hD₀.prodMk hX) (hSa.prod (measurableSet_singleton a))]
      rfl
    rw [hlind, hmap_eval]
  have hδ_eval : ∫ d, δ d ∂(P.map D₀) = P.real {ω | X ω ∉ Ufn (D₀ ω)} := by
    rw [hδ_eq]
    have hint_sum : ∀ s : Finset A,
        ∫ d, (∑ a ∈ s, ({d' : D0 | a ∉ Ufn d'}).indicator
          (fun d' ↦ (condDistrib X D₀ P d').real {a}) d) ∂(P.map D₀) =
        ∑ a ∈ s, ∫ d, ({d' : D0 | a ∉ Ufn d'}).indicator
          (fun d' ↦ (condDistrib X D₀ P d').real {a}) d ∂(P.map D₀) := fun s ↦ by
      refine Finset.induction_on s (by simp) fun a t hat ih ↦ ?_
      simp_rw [Finset.sum_insert hat]
      rw [integral_add (hδ_term_int a) (hδ_int_sub t), ih]
    rw [hint_sum Finset.univ]
    simp_rw [hδ_term_eval]
    have hdisj : ((Finset.univ : Finset A) : Set A).PairwiseDisjoint
        (fun a ↦ {ω : Ω | a ∉ Ufn (D₀ ω) ∧ X ω = a}) := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨_, hxa⟩ ⟨_, hxb⟩
      exact hab (hxa.symm.trans hxb)
    have hmeas_ev : ∀ a : A, MeasurableSet {ω : Ω | a ∉ Ufn (D₀ ω) ∧ X ω = a} := fun a ↦
      (hD₀ (hU_meas a).compl).inter (hX (measurableSet_singleton a))
    rw [← measureReal_biUnion_finset hdisj fun a _ ↦ hmeas_ev a]
    congr 1
    ext ω
    simp [and_comm]
  have hmeas_in : MeasurableSet {ω : Ω | X ω ∈ Ufn (D₀ ω)} := by
    have hunion : {ω : Ω | X ω ∈ Ufn (D₀ ω)} =
        ⋃ a : A, (D₀ ⁻¹' {d | a ∈ Ufn d}) ∩ (X ⁻¹' {a}) := by
      ext ω
      simp [and_comm]
    rw [hunion]
    exact MeasurableSet.iUnion fun a ↦ (hD₀ (hU_meas a)).inter (hX (measurableSet_singleton a))
  have hδ_avg_le : ∫ d, δ d ∂(P.map D₀) ≤ ε := by
    rw [hδ_eval]
    have hcompl : P.real {ω | X ω ∈ Ufn (D₀ ω)} + P.real {ω | X ω ∈ Ufn (D₀ ω)}ᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hmeas_in.compl, Set.union_compl_self,
        probReal_univ]
    change P.real {ω | X ω ∈ Ufn (D₀ ω)}ᶜ ≤ ε
    linarith
  have hδ0 : ∀ d, 0 ≤ δ d := fun d ↦ Finset.sum_nonneg fun a _ ↦ measureReal_nonneg
  have hδ1 : ∀ d, δ d ≤ 1 := fun d ↦ by
    dsimp only [δ]
    calc ∑ a ∈ Finset.univ \ Ufn d, (condDistrib X D₀ P d).real {a}
        ≤ ∑ a : A, (condDistrib X D₀ P d).real {a} :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ measureReal_nonneg
      _ = 1 := by
          have hdisj : ((Finset.univ : Finset A) : Set A).PairwiseDisjoint
              (fun a : A ↦ ({a} : Set A)) := by
            intro a _ b _ hab
            simp [Function.onFun, hab]
          rw [← measureReal_biUnion_finset hdisj fun a _ ↦ measurableSet_singleton a]
          have huniv : (⋃ a ∈ (Finset.univ : Finset A), ({a} : Set A)) = Set.univ := by
            ext a; simp
          rw [huniv, probReal_univ]
  obtain ⟨hneg_int, hjensen_neg⟩ :=
    integral_negMulLog_le_negMulLog_integral (P.map D₀) hδ0 hδ1 hδ_int
  have hpt : ∀ d : D0, shannonEntropyReal (condDistrib X D₀ P d) ≤
      (Real.log ((Ufn d).card : ℝ) + δ d * Real.log (Fintype.card A : ℝ)) +
        (Real.negMulLog (δ d) + δ d) := fun d ↦ by
    let q : A → ℝ := fun a ↦ (condDistrib X D₀ P d).real {a}
    have hq0 : ∀ a, 0 ≤ q a := fun _ ↦ measureReal_nonneg
    have hq1 : ∑ a : A, q a = 1 := by
      have hdisj : ((Finset.univ : Finset A) : Set A).PairwiseDisjoint
          (fun a : A ↦ ({a} : Set A)) := by
        intro a _ b _ hab
        simp [Function.onFun, hab]
      rw [← measureReal_biUnion_finset hdisj fun a _ ↦ measurableSet_singleton a]
      have huniv : (⋃ a ∈ (Finset.univ : Finset A), ({a} : Set A)) = Set.univ := by
        ext a; simp
      rw [huniv, probReal_univ]
    have hneg := neg_sum_mul_log_le_pointwise (Ufn d) q hq0 hq1
    have hsh : shannonEntropyReal (condDistrib X D₀ P d) = -(∑ a : A, q a * Real.log (q a)) := by
      rw [shannonEntropyReal_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Real.negMulLog]
      ring
    rw [hsh]
    dsimp only [δ, q] at hneg ⊢
    linarith
  have ha : Integrable
      (fun d ↦ Real.log ((Ufn d).card : ℝ) + δ d * Real.log (Fintype.card A : ℝ)) (P.map D₀) :=
    hlogU_int.add (hδ_int.mul_const _)
  have hb : Integrable (fun d ↦ Real.negMulLog (δ d) + δ d) (P.map D₀) := hneg_int.add hδ_int
  have hH_le : condEntropyGiven X D₀ P ≤
      ∫ d, ((Real.log ((Ufn d).card : ℝ) + δ d * Real.log (Fintype.card A : ℝ)) +
        (Real.negMulLog (δ d) + δ d)) ∂(P.map D₀) := by
    rw [condEntropyGiven_def]
    exact integral_mono (integrable_shannonEntropyReal_condDistrib X D₀ P) (ha.add hb) hpt
  rw [integral_add ha hb, integral_add hlogU_int (hδ_int.mul_const _),
    integral_add hneg_int hδ_int, integral_mul_const] at hH_le
  have hjensen_U := integral_log_le_log_integral (P.map D₀)
    (fun d ↦ Nat.cast_pos.mpr (hU_nonempty d)) hU_card_int hlogU_int
  have hA_card : (1 : ℝ) ≤ Fintype.card A := Nat.one_le_cast.mpr Fintype.card_pos
  have hmono := mul_log_div_add_self_mono hA_card (integral_nonneg hδ0) hδ_avg_le hε1
  rw [hcard_eq] at hjensen_U
  linarith

end ConditionalEntropyInformativeBound

section PosteriorThompsonSamplingInfoRatio

/-- Posterior probability $\mu(A^* = a)$ of action $a$ being optimal. -/
noncomputable def postProb {A : Type*} [MeasurableSpace A] {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × A × A × ℝ)) (a : A) : ℝ :=
  μ.real {p | p.2.1 = a}

/-- Definitional unfolding of `postProb`. -/
theorem postProb_def {A : Type*} [MeasurableSpace A] {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × A × A × ℝ)) (a : A) :
    postProb μ a = μ.real {p | p.2.1 = a} := (rfl)

/-- `postProb μ a` is always nonnegative. -/
theorem postProb_nonneg {A : Type*} [MeasurableSpace A] {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × A × A × ℝ)) (a : A) :
    0 ≤ postProb μ a :=
  measureReal_nonneg

/-- Posterior expected reward $\int \langle a, \theta \rangle \, d\mu$ of action $a$. -/
noncomputable def postMean {A : Type*} [MeasurableSpace A] {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × A × A × ℝ))
    (armVec : A → EuclideanSpace ℝ (Fin d)) (a : A) : ℝ :=
  ∫ p, actionMeanReward armVec p.1 a ∂μ

/-- Definitional unfolding of `postMean`. -/
theorem postMean_def {A : Type*} [MeasurableSpace A] {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × A × A × ℝ))
    (armVec : A → EuclideanSpace ℝ (Fin d)) (a : A) :
    postMean μ armVec a = ∫ p, actionMeanReward armVec p.1 a ∂μ := (rfl)

/-- Conditional posterior expected reward $\mathbb{E}[\langle a, \theta \rangle \mid A^* = a]$
when $\mu(A^* = a) > 0$, and $0$ otherwise. -/
noncomputable def postCondMean {A : Type*} [MeasurableSpace A] {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × A × A × ℝ))
    (armVec : A → EuclideanSpace ℝ (Fin d)) (a : A) : ℝ :=
  if 0 < postProb μ a then
    (∫ p in {p | p.2.1 = a}, actionMeanReward armVec p.1 a ∂μ) / postProb μ a
  else 0

/-- Definitional unfolding of `postCondMean`. -/
theorem postCondMean_def {A : Type*} [MeasurableSpace A] {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × A × A × ℝ))
    (armVec : A → EuclideanSpace ℝ (Fin d)) (a : A) :
    postCondMean μ armVec a =
      if 0 < postProb μ a then
        (∫ p in {p | p.2.1 = a}, actionMeanReward armVec p.1 a ∂μ) / postProb μ a
      else 0 := (rfl)

/-- Posterior mean gap $\Delta(a) = \mathbb{E}[\langle a, \theta \rangle \mid A^* = a] -
\mathbb{E}[\langle a, \theta \rangle]$. -/
noncomputable def postDelta {A : Type*} [MeasurableSpace A] {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × A × A × ℝ))
    (armVec : A → EuclideanSpace ℝ (Fin d)) (a : A) : ℝ :=
  postCondMean μ armVec a - postMean μ armVec a

/-- Definitional unfolding of `postDelta`. -/
theorem postDelta_def {A : Type*} [MeasurableSpace A] {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × A × A × ℝ))
    (armVec : A → EuclideanSpace ℝ (Fin d)) (a : A) :
    postDelta μ armVec a = postCondMean μ armVec a - postMean μ armVec a := (rfl)

private lemma klDiv_map_measurableEquiv_local {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- **Posterior Thompson Sampling subset information-ratio inequality** (`theory.tex`, Eq.
`eqn:standard_bound`, and `appendix.tex`, Section A): under probability matching, conditional
independence of the chosen action from $(\theta, A^*)$, and $v$-sub-Gaussian conditional reward
distributions, for any subset $S \subseteq \mathcal{A}$,
$$\left(\sum_{a \in S} \mu(A^* = a) \Delta(a)\right)^2 \le
2 v |S| \, I(A^*; (A_t, R_t)).$$ -/
theorem ts_subset_info_ratio_bound {A : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × A × A × ℝ)) [IsProbabilityMeasure μ]
    (armVec : A → EuclideanSpace ℝ (Fin d))
    (hprob_match : ∀ a : A, μ.real {p | p.2.2.1 = a} = μ.real {p | p.2.1 = a})
    (hindep : IndepFun (fun p ↦ (p.1, p.2.1)) (fun p ↦ p.2.2.1) μ)
    (hrew_int : Integrable (fun p ↦ p.2.2.2) μ)
    (hrew_mean : ∀ a : A, 0 < μ.real {p | p.2.2.1 = a} →
      (∫ p in {p | p.2.2.1 = a}, p.2.2.2 ∂μ) / μ.real {p | p.2.2.1 = a} =
        ∫ p, actionMeanReward armVec p.1 a ∂μ)
    (hrew_cond_mean : ∀ a : A, 0 < μ.real {p | p.2.1 = a ∧ p.2.2.1 = a} →
      (∫ p in {p | p.2.1 = a ∧ p.2.2.1 = a}, p.2.2.2 ∂μ) /
          μ.real {p | p.2.1 = a ∧ p.2.2.1 = a} =
        (∫ p in {p | p.2.1 = a}, actionMeanReward armVec p.1 a ∂μ) /
          μ.real {p | p.2.1 = a})
    (v : ℝ≥0) (hv : 0 < (v : ℝ))
    (hsubg : ∀ a : A, 0 < μ.real {p | p.2.2.1 = a} →
      let νa := (μ[| {p | p.2.2.1 = a}]).map (fun p ↦ p.2.2.2)
      HasSubgaussianMGF (fun r ↦ r - ∫ y, y ∂νa) v νa)
    (S : Finset A) :
    (∑ a ∈ S, postProb μ a * postDelta μ armVec a) ^ 2 ≤
      2 * (v : ℝ) * (S.card : ℝ) *
        (mutualInfo (μ.map fun p ↦ (p.2.1, (p.2.2.1, p.2.2.2)))).toReal := by
  let _ : Fintype A := Fintype.ofFinite A
  let π_opt : EuclideanSpace ℝ (Fin d) × A × A × ℝ → A := fun p ↦ p.2.1
  let π_act : EuclideanSpace ℝ (Fin d) × A × A × ℝ → A := fun p ↦ p.2.2.1
  let π_rew : EuclideanSpace ℝ (Fin d) × A × A × ℝ → ℝ := fun p ↦ p.2.2.2
  have hπ_opt : Measurable π_opt := measurable_fst.comp measurable_snd
  have hπ_act : Measurable π_act := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hπ_rew : Measurable π_rew := measurable_snd.comp (measurable_snd.comp measurable_snd)
  let ρ : Measure (A × A × ℝ) := μ.map fun p ↦ (p.2.1, (p.2.2.1, p.2.2.2))
  have hρ_prob : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply (hπ_opt.prodMk (hπ_act.prodMk hπ_rew)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hρ_ne_top : mutualInfo ρ ≠ ∞ := by
    rw [← mutualInfo_swap ρ]
    exact mutualInfo_ne_top_of_finite_right _
  let e : A × (A × ℝ) ≃ᵐ (A × A) × ℝ := MeasurableEquiv.prodAssoc.symm
  let ρ' : Measure ((A × A) × ℝ) := ρ.map e
  let σ' : Measure ((A × A) × ℝ) := (ρ.fst.prod ρ.snd).map e
  have hρ'_eq : ρ' = μ.map fun p ↦ ((p.2.1, p.2.2.1), p.2.2.2) := by
    dsimp only [ρ', ρ]
    rw [Measure.map_map e.measurable (hπ_opt.prodMk (hπ_act.prodMk hπ_rew))]
    rfl
  have hρ'_fst : ρ'.fst = μ.map fun p ↦ (p.2.1, p.2.2.1) := by
    rw [hρ'_eq, Measure.fst_map_prodMk₀ (hπ_opt.prodMk hπ_act).aemeasurable hπ_rew.aemeasurable]
  have hindep_opt : IndepFun π_opt π_act μ :=
    hindep.comp measurable_snd measurable_id
  have hopt_act_prod : μ.map (fun p ↦ (p.2.1, p.2.2.1)) =
      (μ.map π_opt).prod (μ.map π_act) :=
    (indepFun_iff_map_prod_eq_prod_map_map hπ_opt.aemeasurable hπ_act.aemeasurable).1 hindep_opt
  have hρ_fst_eq : ρ.fst = μ.map π_opt :=
    Measure.fst_map_prodMk₀ hπ_opt.aemeasurable (hπ_act.prodMk hπ_rew).aemeasurable
  have hρ_snd_eq : ρ.snd = μ.map (fun p ↦ (p.2.2.1, p.2.2.2)) :=
    Measure.snd_map_prodMk₀ hπ_opt.aemeasurable (hπ_act.prodMk hπ_rew).aemeasurable
  have hmatch_enn : ∀ a : A, μ {p | p.2.2.1 = a} = μ {p | p.2.1 = a} := fun a ↦ by
    have hr := hprob_match a
    rw [Measure.real_def, Measure.real_def, ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top μ _) (measure_ne_top μ _)] at hr
    exact hr
  have hE_ba_eq : ∀ b a : A, ρ'.fst {(b, a)} = μ {p | p.2.1 = b ∧ p.2.2.1 = a} := fun b a ↦ by
    rw [hρ'_fst, Measure.map_apply (hπ_opt.prodMk hπ_act) (measurableSet_singleton (b, a))]
    congr 1
    ext p
    simp [π_opt, π_act, Prod.ext_iff]
  have hE_ba_prod : ∀ b a : A,
      μ {p | p.2.1 = b ∧ p.2.2.1 = a} = μ {p | p.2.1 = b} * μ {p | p.2.1 = a} := fun b a ↦ by
    rw [← hE_ba_eq b a, hρ'_fst, hopt_act_prod, ← Set.singleton_prod_singleton,
      Measure.prod_prod, Measure.map_apply hπ_opt (measurableSet_singleton b),
      Measure.map_apply hπ_act (measurableSet_singleton a),
      show π_act ⁻¹' {a} = {p | p.2.2.1 = a} from rfl, hmatch_enn a]
    rfl
  let μba_raw : A × A → Measure ℝ := fun q ↦
    (μ[| {p | p.2.1 = q.1 ∧ p.2.2.1 = q.2}]).map π_rew
  let νa_raw : A → Measure ℝ := fun a ↦ (μ[| {p | p.2.2.1 = a}]).map π_rew
  let μba : A × A → Measure ℝ := fun q ↦
    if μ {p | p.2.1 = q.1 ∧ p.2.2.1 = q.2} = 0 then Measure.dirac 0 else μba_raw q
  let νa : A → Measure ℝ := fun a ↦
    if μ {p | p.2.2.1 = a} = 0 then Measure.dirac 0 else νa_raw a
  have hμba_prob : ∀ q : A × A, IsProbabilityMeasure (μba q) := fun q ↦ by
    dsimp only [μba]
    split_ifs with hq
    · infer_instance
    · have _ : IsProbabilityMeasure (μ[| {p | p.2.1 = q.1 ∧ p.2.2.1 = q.2}]) :=
        cond_isProbabilityMeasure hq
      exact ⟨by rw [Measure.map_apply hπ_rew MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hνa_prob : ∀ a : A, IsProbabilityMeasure (νa a) := fun a ↦ by
    dsimp only [νa]
    split_ifs with ha
    · infer_instance
    · have _ : IsProbabilityMeasure (μ[| {p | p.2.2.1 = a}]) :=
        cond_isProbabilityMeasure ha
      exact ⟨by rw [Measure.map_apply hπ_rew MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let κ : Kernel (A × A) ℝ :=
    { toFun := μba
      measurable' := Measure.measurable_of_measurable_coe _ fun _ _ ↦
        fun _ _ ↦ (Set.toFinite _).measurableSet }
  let η : Kernel (A × A) ℝ :=
    { toFun := fun q ↦ νa q.2
      measurable' := Measure.measurable_of_measurable_coe _ fun _ _ ↦
        fun _ _ ↦ (Set.toFinite _).measurableSet }
  have hκ : IsMarkovKernel κ := ⟨fun q ↦ hμba_prob q⟩
  have hη : IsMarkovKernel η := ⟨fun q ↦ hνa_prob q.2⟩
  have hdisj_ρ : ρ' = ρ'.fst ⊗ₘ κ := by
    ext T hT
    rw [Measure.compProd_apply hT, lintegral_fintype]
    have hsum : ∑ q : A × A, κ q (Prod.mk q ⁻¹' T) * ρ'.fst {q} =
        ∑ q : A × A, ρ' (T ∩ ({q} ×ˢ Set.univ)) := by
      refine Finset.sum_congr rfl fun ⟨b, a⟩ _ ↦ ?_
      change μba (b, a) (Prod.mk (b, a) ⁻¹' T) * ρ'.fst {(b, a)} = _
      have hE_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × A × A × ℝ |
          p.2.1 = b ∧ p.2.2.1 = a} :=
        (hπ_opt (measurableSet_singleton b)).inter (hπ_act (measurableSet_singleton a))
      dsimp only [μba]
      split_ifs with hq
      · have h0 : ρ'.fst {(b, a)} = 0 := by rw [hE_ba_eq b a]; exact hq
        rw [h0, mul_zero]
        exact (measure_mono_null Set.inter_subset_right (by
          rwa [Set.prod_univ, ← Measure.fst_apply (measurableSet_singleton (b, a))])).symm
      · rw [hE_ba_eq b a]
        dsimp only [μba_raw]
        rw [Measure.map_apply hπ_rew (measurable_prodMk_left hT),
          cond_mul_eq_inter hE_meas, hρ'_eq,
          Measure.map_apply ((hπ_opt.prodMk hπ_act).prodMk hπ_rew)
            (hT.inter ((measurableSet_singleton (b, a)).prod MeasurableSet.univ))]
        congr 1
        ext p
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
          Set.mem_singleton_iff, Set.mem_univ, and_true, Prod.ext_iff]
        dsimp only [π_opt, π_act]
        exact ⟨fun ⟨⟨hb, ha⟩, hp⟩ ↦ ⟨by rwa [hb, ha], hb, ha⟩,
          fun ⟨hp, hb, ha⟩ ↦ ⟨⟨hb, ha⟩, by rwa [← hb, ← ha]⟩⟩
    rw [hsum, ← measure_biUnion_finset]
    · congr 1
      ext ⟨q, r⟩
      simp
    · intro q₁ _ q₂ _ hq
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨q, r⟩ ⟨_, hq₁, _⟩ ⟨_, hq₂, _⟩
      exact hq (hq₁.symm.trans hq₂)
    · intro q _
      exact hT.inter ((measurableSet_singleton q).prod MeasurableSet.univ)
  have hdisj_σ : σ' = ρ'.fst ⊗ₘ η := by
    ext T hT
    rw [Measure.compProd_apply hT, lintegral_fintype]
    dsimp only [σ']
    rw [Measure.map_apply e.measurable hT, Measure.prod_apply (e.measurable hT), lintegral_fintype]
    have hprod_sum : ∑ b : A, ρ.snd (Prod.mk b ⁻¹' (e ⁻¹' T)) * ρ.fst {b} =
        ∑ q : A × A, η q (Prod.mk q ⁻¹' T) * ρ'.fst {q} := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hsnd_split : ρ.snd (Prod.mk b ⁻¹' (e ⁻¹' T)) =
          ∑ a : A, νa a (Prod.mk (b, a) ⁻¹' T) * μ {p | p.2.2.1 = a} := by
        have hdisj_a : ((Finset.univ : Finset A) : Set A).PairwiseDisjoint
            (fun a : A ↦ (Prod.mk b ⁻¹' (e ⁻¹' T)) ∩ ({a} ×ˢ Set.univ)) := by
          intro a₁ _ a₂ _ ha
          rw [Function.onFun, Set.disjoint_left]
          rintro ⟨x, r⟩ ⟨_, hx₁, _⟩ ⟨_, hx₂, _⟩
          exact ha (hx₁.symm.trans hx₂)
        have hmeas_a : ∀ a : A, MeasurableSet ((Prod.mk b ⁻¹' (e ⁻¹' T)) ∩ ({a} ×ˢ Set.univ)) :=
          fun a ↦ (measurable_prodMk_left (e.measurable hT)).inter
            ((measurableSet_singleton a).prod MeasurableSet.univ)
        have hunion_a : (⋃ a ∈ (Finset.univ : Finset A),
            (Prod.mk b ⁻¹' (e ⁻¹' T)) ∩ ({a} ×ˢ Set.univ)) = Prod.mk b ⁻¹' (e ⁻¹' T) := by
          ext ⟨x, r⟩; simp
        rw [← hunion_a, measure_biUnion_finset hdisj_a fun a _ ↦ hmeas_a a]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hact_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × A × A × ℝ |
            p.2.2.1 = a} := hπ_act (measurableSet_singleton a)
        dsimp only [νa]
        split_ifs with ha
        · rw [ha, mul_zero, hρ_snd_eq, Measure.map_apply (hπ_act.prodMk hπ_rew) (hmeas_a a)]
          refine measure_mono_null (fun p hp ↦ ?_) ha
          exact hp.2.1
        · dsimp only [νa_raw]
          rw [Measure.map_apply hπ_rew (measurable_prodMk_left hT),
            cond_mul_eq_inter hact_meas, hρ_snd_eq,
            Measure.map_apply (hπ_act.prodMk hπ_rew) (hmeas_a a)]
          congr 1
          ext p
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod,
            Set.mem_singleton_iff, Set.mem_univ, and_true]
          dsimp only [e, MeasurableEquiv.prodAssoc, Equiv.prodAssoc, π_act, π_rew]
          exact ⟨fun ⟨hp, hpa⟩ ↦ ⟨hpa, by rwa [← hpa]⟩,
            fun ⟨hpa, hp⟩ ↦ ⟨by rwa [hpa], hpa⟩⟩
      rw [hsnd_split, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change νa a (Prod.mk (b, a) ⁻¹' T) * μ {p | p.2.2.1 = a} * ρ.fst {b} =
        νa a (Prod.mk (b, a) ⁻¹' T) * ρ'.fst {(b, a)}
      rw [hE_ba_eq b a, hE_ba_prod b a, hmatch_enn a, hρ_fst_eq,
        Measure.map_apply hπ_opt (measurableSet_singleton b)]
      change νa a _ * μ {p | p.2.1 = a} * μ {p | p.2.1 = b} =
        νa a _ * (μ {p | p.2.1 = b} * μ {p | p.2.1 = a})
      ring
    exact hprod_sum
  have hmi_eq_kl :
      mutualInfo ρ = ∑ b : A, ∑ a : A, klDiv (μba (b, a)) (νa a) * ρ'.fst {(b, a)} := by
    rw [mutualInfo_def, ← klDiv_map_measurableEquiv_local ρ (ρ.fst.prod ρ.snd) e]
    change klDiv ρ' σ' = _
    conv_lhs => rw [hdisj_ρ, hdisj_σ]
    rw [TauCeti.klDiv_compProd_right, lintegral_fintype, Fintype.sum_prod_type]
    rfl
  let kl : A → A → ℝ := fun b a ↦
    if ρ'.fst {(b, a)} = 0 then 0 else (v : ℝ) * (klDiv (μba (b, a)) (νa a)).toReal
  have hkl_nonneg : ∀ b a, 0 ≤ kl b a := fun b a ↦ by
    dsimp only [kl]
    split_ifs <;> positivity
  have hmi_sum : ∑ b : A, ∑ a : A, postProb μ b * postProb μ a * kl b a =
      (v : ℝ) * (mutualInfo ρ).toReal := by
    have hterm_ne_top : ∀ b a : A, klDiv (μba (b, a)) (νa a) * ρ'.fst {(b, a)} ≠ ∞ := by
      intro b a
      refine ne_top_of_le_ne_top hρ_ne_top ?_
      rw [hmi_eq_kl]
      exact (Finset.single_le_sum (f := fun a' ↦ klDiv (μba (b, a')) (νa a') * ρ'.fst {(b, a')})
          (fun _ _ ↦ bot_le) (Finset.mem_univ a)).trans
        (Finset.single_le_sum
          (f := fun b' ↦ ∑ a' : A, klDiv (μba (b', a')) (νa a') * ρ'.fst {(b', a')})
          (fun _ _ ↦ bot_le) (Finset.mem_univ b))
    have hrow_ne_top : ∀ b : A, ∑ a : A, klDiv (μba (b, a)) (νa a) * ρ'.fst {(b, a)} ≠ ∞ := by
      intro b htop
      rw [ENNReal.sum_eq_top] at htop
      rcases htop with ⟨a, _, ha⟩
      exact hterm_ne_top b a ha
    rw [hmi_eq_kl, ENNReal.toReal_sum (fun b _ ↦ hrow_ne_top b), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ENNReal.toReal_sum (fun a _ ↦ hterm_ne_top b a), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [kl]
    split_ifs with h0
    · simp [h0, ENNReal.toReal_zero]
    · have hkl_ne_top : klDiv (μba (b, a)) (νa a) ≠ ∞ := fun htop ↦
        hterm_ne_top b a (ENNReal.mul_eq_top.mpr (Or.inr ⟨htop, h0⟩))
      rw [ENNReal.toReal_mul, hE_ba_eq b a, hE_ba_prod b a, ENNReal.toReal_mul,
        ← Measure.real_def, ← Measure.real_def, ← postProb_def, ← postProb_def]
      ring
  have hdiag : ∀ a ∈ S, 0 < postProb μ a → postDelta μ armVec a ^ 2 ≤ 2 * kl a a := by
    intro a _ ha_pos
    have ha_opt_ne0 : μ {p | p.2.1 = a} ≠ 0 := by
      intro h0
      rw [postProb_def, Measure.real_def, h0, ENNReal.toReal_zero] at ha_pos
      exact lt_irrefl _ ha_pos
    have ha_act_pos : 0 < μ.real {p | p.2.2.1 = a} := by
      rwa [hprob_match a, ← postProb_def]
    have ha_act_ne0 : μ {p | p.2.2.1 = a} ≠ 0 := by
      intro h0
      rw [Measure.real_def, h0, ENNReal.toReal_zero] at ha_act_pos
      exact lt_irrefl _ ha_act_pos
    have hE_aa_ne0 : μ {p | p.2.1 = a ∧ p.2.2.1 = a} ≠ 0 := by
      rw [hE_ba_prod a a]
      exact mul_ne_zero ha_opt_ne0 ha_opt_ne0
    have hE_aa_pos : 0 < μ.real {p | p.2.1 = a ∧ p.2.2.1 = a} :=
      ENNReal.toReal_pos hE_aa_ne0 (measure_ne_top μ _)
    have hρ_aa_ne0 : ρ'.fst {(a, a)} ≠ 0 := by
      rw [hE_ba_eq a a]
      exact hE_aa_ne0
    have hkl_aa_ne_top : klDiv (μba (a, a)) (νa a) ≠ ∞ := by
      have hterm_le : klDiv (μba (a, a)) (νa a) * ρ'.fst {(a, a)} ≤ mutualInfo ρ := by
        rw [hmi_eq_kl]
        exact (Finset.single_le_sum (f := fun a' ↦ klDiv (μba (a, a')) (νa a') * ρ'.fst {(a, a')})
            (fun _ _ ↦ bot_le) (Finset.mem_univ a)).trans
          (Finset.single_le_sum
            (f := fun b' ↦ ∑ a' : A, klDiv (μba (b', a')) (νa a') * ρ'.fst {(b', a')})
            (fun _ _ ↦ bot_le) (Finset.mem_univ a))
      exact fun htop ↦ (ne_top_of_le_ne_top hρ_ne_top hterm_le)
        (ENNReal.mul_eq_top.mpr (Or.inr ⟨htop, hρ_aa_ne0⟩))
    have hμba_eq : μba (a, a) = μba_raw (a, a) := by
      dsimp only [μba]
      exact ite_eq_right hE_aa_ne0
    have hνa_eq : νa a = νa_raw a := by
      dsimp only [νa]
      exact ite_eq_right ha_act_ne0
    have _ : IsProbabilityMeasure (μba (a, a)) := hμba_prob (a, a)
    have _ : IsProbabilityMeasure (νa a) := hνa_prob a
    have hrew_aa_int : Integrable (fun r : ℝ ↦ r) (μba (a, a)) := by
      rw [hμba_eq]
      dsimp only [μba_raw]
      change Integrable id (Measure.map π_rew μ[| {p | p.2.1 = a ∧ p.2.2.1 = a}])
      rw [integrable_map_measure aestronglyMeasurable_id hπ_rew.aemeasurable]
      exact hrew_int.restrict.smul_measure (ENNReal.inv_ne_top.mpr hE_aa_ne0)
    have hsubg_a := hsubg a ha_act_pos
    change HasSubgaussianMGF (fun r ↦ r - ∫ y, y ∂νa_raw a) v (νa_raw a) at hsubg_a
    rw [← hνa_eq] at hsubg_a
    have hmgf : ∀ t : ℝ,
        Integrable (fun x ↦ Real.exp (t * (x - ∫ y, y ∂νa a))) (νa a) ∧
          ∫ x, Real.exp (t * (x - ∫ y, y ∂νa a)) ∂νa a ≤ Real.exp ((v : ℝ) * t ^ 2 / 2) :=
      fun t ↦ ⟨hsubg_a.integrable_exp_mul t, by
        simpa [mgf] using hsubg_a.mgf_le t⟩
    have hmean_aa : ∫ r, r ∂μba (a, a) = postCondMean μ armVec a := by
      rw [hμba_eq]
      dsimp only [μba_raw]
      change ∫ y, id y ∂(Measure.map π_rew μ[| {p | p.2.1 = a ∧ p.2.2.1 = a}]) = _
      rw [integral_map hπ_rew.aemeasurable aestronglyMeasurable_id]
      change ∫ p, p.2.2.2 ∂((μ {p | p.2.1 = a ∧ p.2.2.1 = a})⁻¹ •
        μ.restrict {p | p.2.1 = a ∧ p.2.2.1 = a}) = _
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, inv_mul_eq_div,
        ← Measure.real_def, hrew_cond_mean a hE_aa_pos, postCondMean_def, ite_eq_left ha_pos,
        postProb_def]
    have hmean_a : ∫ r, r ∂νa a = postMean μ armVec a := by
      rw [hνa_eq]
      dsimp only [νa_raw]
      change ∫ y, id y ∂(Measure.map π_rew μ[| {p | p.2.2.1 = a}]) = _
      rw [integral_map hπ_rew.aemeasurable aestronglyMeasurable_id]
      change ∫ p, p.2.2.2 ∂((μ {p | p.2.2.1 = a})⁻¹ •
        μ.restrict {p | p.2.2.1 = a}) = _
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, inv_mul_eq_div,
        ← Measure.real_def, hrew_mean a ha_act_pos, postMean_def]
    have hdv := mean_diff_sq_div_two_mul_le_toReal_klDiv hrew_aa_int hv hmgf hkl_aa_ne_top
    rw [hmean_aa, hmean_a, ← postDelta_def] at hdv
    have hkl_eq : kl a a = (v : ℝ) * (klDiv (μba (a, a)) (νa a)).toReal := by
      dsimp only [kl]
      exact ite_eq_right hρ_aa_ne0
    rw [hkl_eq]
    rw [div_le_iff₀ (by positivity)] at hdv
    linarith
  have hbound := subset_cauchy_schwarz_info_ratio_bound S (postProb μ) (postDelta μ armVec) kl
    ((v : ℝ) * (mutualInfo ρ).toReal) (fun a ↦ postProb_nonneg μ a) hkl_nonneg hdiag hmi_sum.le
  linarith

end PosteriorThompsonSamplingInfoRatio

end Papers.arxiv_2302_03319
