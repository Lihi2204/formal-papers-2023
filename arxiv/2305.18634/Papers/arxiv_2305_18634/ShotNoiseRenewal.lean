module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingnan Zhang,
   "Representation and Simulation of Multivariate Dickman Distributions and Vervaat
   Perpetuities", arXiv:2305.18634, https://arxiv.org/abs/2305.18634. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.Renewal.ArrivalMeasure

import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime
import TauCeti.Probability.RandomMeasure.Cumulative
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Marked Exponential Renewal Poisson Measure

Self-contained realization of the marked unit-rate exponential renewal point process on
`ℝ≥0 × α` as a Poisson random measure with intensity `TauCeti.nnvolume.prod Q` directly from
`TauCeti` renewal and Poisson-process foundations.

## Main declarations

- `Papers.«arxiv-2305.18634».markedArrivalMeasure`,
  `Papers.«arxiv-2305.18634».markedArrivalMeasure_def`,
  `Papers.«arxiv-2305.18634».measurable_markedArrivalMeasure`: marked renewal arrival measure
  and measurability.
- `Papers.«arxiv-2305.18634».isPoissonRandomMeasure_markedArrival`: marked unit-rate exponential
  arrivals with independent i.i.d. marks form a Poisson random measure with intensity
  `TauCeti.nnvolume.prod Q`.
-/

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2305_18634

public section

/-- Marked renewal arrival measure placing a unit mass at `(arrival E (n + 1) ω, U n ω)`. -/
noncomputable def markedArrivalMeasure {Ω α : Type*} [MeasurableSpace α]
    (E : ℕ → Ω → ℝ≥0) (U : ℕ → Ω → α) (ω : Ω) : Measure (ℝ≥0 × α) :=
  Measure.sum fun n ↦ Measure.dirac (TauCeti.Probability.arrival E (n + 1) ω, U n ω)

/-- Definitional expansion of `markedArrivalMeasure`. -/
theorem markedArrivalMeasure_def {Ω α : Type*} [MeasurableSpace α]
    (E : ℕ → Ω → ℝ≥0) (U : ℕ → Ω → α) (ω : Ω) :
    markedArrivalMeasure E U ω =
      Measure.sum fun n ↦ Measure.dirac (TauCeti.Probability.arrival E (n + 1) ω, U n ω) := (rfl)

/-- Measurability of `markedArrivalMeasure E U` for measurable increments and marks. -/
@[fun_prop] theorem measurable_markedArrivalMeasure {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {E : ℕ → Ω → ℝ≥0} {U : ℕ → Ω → α}
    (hE : ∀ n, Measurable (E n)) (hU : ∀ n, Measurable (U n)) :
    Measurable (markedArrivalMeasure E U) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp only [markedArrivalMeasure_def, Measure.sum_apply _ hs]
    exact Measurable.tsum fun n ↦ (Measure.measurable_coe hs).comp
      (Measure.measurable_dirac.comp
        ((TauCeti.Probability.measurable_arrival hE (n + 1)).prodMk (hU n)))

private lemma isPoissonRandomMeasure_poissonLaw_local {L : Type*} [MeasurableSpace L]
    (ℓ : Measure L) [SigmaFinite ℓ] :
    TauCeti.Probability.IsPoissonRandomMeasure ℓ.poissonLaw id ℓ :=
  TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦
    Measure.laplaceFunctional_poissonLaw ℓ hf

private lemma isPoissonRandomMeasure_renewalArrival_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → ℝ≥0}
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure 1) P) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (TauCeti.Probability.renewalArrivalMeasure T) TauCeti.nnvolume := by
  have hP := hindep.isProbabilityMeasure
  let Λ : Measure ℝ≥0 := TauCeti.nnvolume
  have _ : IsLocallyFiniteMeasure Λ := inferInstance
  have hPi : TauCeti.Probability.IsPoissonRandomMeasure Λ.poissonLaw id Λ :=
    isPoissonRandomMeasure_poissonLaw_local Λ
  have _ := hPi.isProbabilityMeasure
  let X : ℝ≥0 → Ω → ℕ := TauCeti.Probability.renewalCountNat T
  have hX_meas : ∀ t : ℝ≥0, Measurable (X t) := fun t ↦
    TauCeti.Probability.measurable_renewalCountNat hT t
  have hlaw' : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure ((1 : ℝ≥0) : ℝ)) P := fun n ↦ by
    simpa only [NNReal.coe_one] using hlaw n
  have hX_indep : HasIndepIncrements X P := by
    refine (Filtration.stronglyAdapted_natural fun t ↦ (hX_meas t).stronglyMeasurable
      ).adapted.hasIndepIncrements fun s t hst ↦ ?_
    have hc := (TauCeti.Probability.indepFun_renewalCountNat_future_history_of_expMeasure
      hT hindep hlaw' s).comp (measurable_pi_apply (t - s)) measurable_id
    have heq1 : ((fun f : ℝ≥0 → ℕ ↦ f (t - s)) ∘
        fun ω s₁ ↦ TauCeti.Probability.renewalCountNat T (s + s₁) ω -
          TauCeti.Probability.renewalCountNat T s ω) = X t - X s := by
      funext ω; simp [X, add_tsub_cancel_of_le hst]
    have hinc : IndepFun (X t - X s) (fun ω (u : Iic s) ↦ X u.1 ω) P := by
      simpa only [heq1, Function.id_comp] using hc
    refine indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).mp hinc) ?_
    simp only [Filtration.natural]; refine iSup₂_le fun u hu ↦ ?_
    rw [show X u = (fun f : Iic s → ℕ ↦ f ⟨u, hu⟩) ∘ (fun ω (v : Iic s) ↦ X v.1 ω) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (⟨u, hu⟩ : Iic s)).comap_le
  let Y : ℝ≥0 → Measure ℝ≥0 → ℕ := fun t μ ↦ ⌊(μ (Ioc 0 t)).toNNReal⌋₊
  have hZ_id : IdentDistrib (fun ω t ↦ (X t ω : ℤ)) (fun μ t ↦ (Y t μ : ℤ)) P Λ.poissonLaw := by
    refine (hX_indep.natCast (Eventually.of_forall fun ω ↦
        TauCeti.Probability.monotone_renewalCountNat T ω)).identDistrib
      (hPi.hasIndepIncrements_nat_count.natCast hPi.ae_monotone_nat_count)
      (fun t ↦ (measurable_of_countable (Nat.cast : ℕ → ℤ)).comp (hX_meas t))
      (fun t ↦ (measurable_of_countable (Nat.cast : ℕ → ℤ)).comp (hPi.measurable_nat_count t))
      ?_ (Eventually.of_forall fun μ ↦ by simp [Y]) fun s t hst ↦ ?_
    · filter_upwards [TauCeti.Probability.ae_renewalArrivalMeasure_Ioc_eq_of_expMeasure
          hindep hlaw'] with ω hω
      have hrc : (TauCeti.Probability.renewalCountNat T 0 ω : ℝ≥0∞) = 0 :=
        (hω 0).symm.trans (by simp)
      simp [X, (by exact_mod_cast hrc : TauCeti.Probability.renewalCountNat T 0 ω = 0)]
    · have hl1 : HasLaw (fun ω ↦ X t ω - X s ω)
          (poissonMeasure ((1 : ℝ≥0) * (t - s))) P := by
        simpa [X, add_tsub_cancel_of_le hst] using
          TauCeti.Probability.hasLaw_renewalCountNat_sub_poissonMeasure hT hindep hlaw' s (t - s)
      have hl2 := (by simpa only [ENNReal.coe_one, one_smul] using hPi :
        TauCeti.Probability.IsPoissonRandomMeasure Λ.poissonLaw id
          (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume)).hasLaw_nat_count_sub_smul_nnvolume hst
      simp only [one_mul] at hl1 hl2
      have hid_z := (hl1.identDistrib hl2).comp
        (measurable_of_countable (Nat.cast : ℕ → ℤ))
      refine (IdentDistrib.of_ae_eq hid_z.aemeasurable_fst (Eventually.of_forall fun ω ↦
        Int.ofNat_sub (TauCeti.Probability.monotone_renewalCountNat T ω hst))).symm.trans
        (hid_z.trans (IdentDistrib.of_ae_eq hid_z.aemeasurable_snd ?_))
      filter_upwards [hPi.ae_monotone_nat_count] with μ hμ; exact Int.ofNat_sub (hμ hst)
  let toENN : (ℝ≥0 → ℤ) → (ℝ≥0 → ℝ≥0∞) := fun z t ↦ (Int.toNat (z t) : ℝ≥0∞)
  have hhid := hZ_id.comp (measurable_pi_iff.mpr fun t ↦
    (measurable_of_countable (fun k : ℤ ↦ (Int.toNat k : ℝ≥0∞))).comp (measurable_pi_apply t))
  have hc1 : (toENN ∘ fun ω t ↦ (X t ω : ℤ)) =ᵐ[P]
      fun ω t ↦ TauCeti.Probability.renewalArrivalMeasure T ω (Iic t) := by
    filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw']
      with ω hω
    funext t
    simp [toENN, X, TauCeti.Probability.renewalArrivalMeasure_Iic,
      TauCeti.Probability.natCast_renewalCountNat hω]
  have hc2 : (toENN ∘ fun μ t ↦ (Y t μ : ℤ)) =ᵐ[Λ.poissonLaw] fun μ t ↦ μ (Iic t) := by
    have hzero_Pi : ∀ᵐ μ ∂Λ.poissonLaw, μ {0} = 0 := by
      have h0 := hPi.hasLaw (measurableSet_singleton (0 : ℝ≥0)) (by simp [Λ])
      have hdir : (poissonMeasure (Λ {0}).toNNReal).map
          (Nat.cast : ℕ → ℝ≥0∞) = Measure.dirac (0 : ℝ≥0∞) := by
        rw [show Λ {0} = 0 by simp [Λ], ENNReal.toNNReal_zero,
          TauCeti.Probability.poissonMeasure_zero,
          Measure.map_dirac' (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)) 0]
        simp
      rw [hdir] at h0
      exact (h0.ae_iff (measurableSet_singleton (0 : ℝ≥0∞)).mem).mpr (by simp)
    filter_upwards [hzero_Pi, hPi.ae_isLocallyFiniteMeasure, hPi.ae_isIntegerValued]
      with μ h0 hlf hint
    have _ : IsLocallyFiniteMeasure μ := hlf
    have hint' : μ.IsIntegerValued := hint
    funext t
    obtain ⟨k, hk⟩ := hint'.exists_eq_natCast measurableSet_Ioc
      (measure_Ioc_lt_top (μ := μ) (a := 0) (b := t))
    have hdiff : Ioc (0 : ℝ≥0) t = Iic t \ {0} := by ext x; simp [pos_iff_ne_zero, and_comm]
    rw [show μ (Iic t) = μ (Ioc 0 t) by rw [hdiff, measure_sdiff_null h0]]
    simp [toENN, Y, hk]
  have hfin_T : ∀ᵐ ω ∂P, ∀ t, TauCeti.Probability.renewalArrivalMeasure T ω (Iic t) ≠ ∞ := by
    filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw']
      with ω hω t
    rw [TauCeti.Probability.renewalArrivalMeasure_Iic,
      ← TauCeti.Probability.natCast_renewalCountNat hω]
    exact ENNReal.natCast_ne_top _
  have hfin_Pi : ∀ᵐ μ ∂Λ.poissonLaw, ∀ t, μ (Iic t) ≠ ∞ := by
    filter_upwards [hPi.ae_isLocallyFiniteMeasure] with μ hlf _
    have _ : IsLocallyFiniteMeasure μ := hlf; exact measure_Iic_lt_top.ne
  exact hPi.of_identDistrib (TauCeti.Probability.measurable_renewalArrivalMeasure hT)
    ((TauCeti.Probability.identDistrib_measure_iff_Iic
        (TauCeti.Probability.measurable_renewalArrivalMeasure hT).aemeasurable
        measurable_id.aemeasurable hfin_T hfin_Pi).mpr
      ((IdentDistrib.of_ae_eq hhid.aemeasurable_fst hc1).symm.trans
        (hhid.trans (IdentDistrib.of_ae_eq hhid.aemeasurable_snd hc2)))).symm

/-- Marked unit-rate exponential arrivals paired with an independent i.i.d. sequence of marks
form a Poisson random measure on `ℝ≥0 × α` with intensity `TauCeti.nnvolume.prod Q`. -/
theorem isPoissonRandomMeasure_markedArrival {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {Q : Measure α} [IsProbabilityMeasure Q]
    {E : ℕ → Ω → ℝ≥0} {U : ℕ → Ω → α}
    (hE : ∀ n, Measurable (E n)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ n, HasLaw (fun ω ↦ (E n ω : ℝ)) (expMeasure 1) P)
    (hU : ∀ n, Measurable (U n)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ n, HasLaw (U n) Q P)
    (hEU : IndepFun (fun ω n ↦ E n ω) (fun ω n ↦ U n ω) P) :
    TauCeti.Probability.IsPoissonRandomMeasure P (markedArrivalMeasure E U)
      (TauCeti.nnvolume.prod Q) := by
  have hP := hE_indep.isProbabilityMeasure
  refine TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional
    (measurable_markedArrivalMeasure hE hU) fun f hf ↦ ?_
  let P_E := P.map fun ω n ↦ E n ω
  let P_U := Measure.infinitePi fun _ : ℕ ↦ Q
  have hE_pi : Measurable fun ω n ↦ E n ω := measurable_pi_iff.mpr hE
  have hU_pi : Measurable fun ω n ↦ U n ω := measurable_pi_iff.mpr hU
  have hpair_law : P.map (fun ω ↦ (fun n ↦ E n ω, fun n ↦ U n ω)) = P_E.prod P_U :=
    (by rw [hU_indep.map_fun_eq_infinitePi_map hU]
        exact congrArg _ (funext fun n ↦ (hU_law n).map_eq) : P.map (fun ω n ↦ U n ω) = P_U) ▸
      (indepFun_iff_map_prod_eq_prod_map_map hE_pi.aemeasurable hU_pi.aemeasurable).mp hEU
  have hE_can (k : ℕ) : Measurable (TauCeti.Probability.arrival (fun n (e : ℕ → ℝ≥0) ↦ e n) k) :=
    TauCeti.Probability.measurable_arrival (fun n ↦ measurable_pi_apply n) k
  let φ (s : ℝ≥0) : ℝ≥0∞ := ∫⁻ a, (ENNReal.expNeg (f (s, a)) : ℝ≥0∞) ∂Q
  have hφ_m : Measurable φ :=
    (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hf)).lintegral_prod_right'
  have hφ_le (s : ℝ≥0) : φ s ≤ 1 :=
    (lintegral_mono fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans_eq (by simp)
  let h (s : ℝ≥0) : ℝ≥0∞ := if φ s = 0 then ∞ else ENNReal.ofReal (-Real.log (φ s).toReal)
  have hh_m : Measurable h := Measurable.ite (measurableSet_eq_fun hφ_m measurable_const)
    measurable_const
    (ENNReal.measurable_ofReal.comp (Real.measurable_log.comp hφ_m.ennreal_toReal).neg)
  have hh_exp (s : ℝ≥0) : (ENNReal.expNeg (h s) : ℝ≥0∞) = φ s := by
    by_cases h0 : φ s = 0
    · simp [h, h0]
    · have htop : φ s ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hφ_le s)
      have hpos : 0 < (φ s).toReal := ENNReal.toReal_pos h0 htop
      simp only [h, h0, ↓reduceIte]
      rw [ENNReal.ofReal, ENNReal.expNeg_coe]
      change ENNReal.ofReal (Real.exp (-((-Real.log (φ s).toReal).toNNReal : ℝ))) = φ s
      rw [Real.coe_toNNReal _ (neg_nonneg.mpr (Real.log_nonpos hpos.le
        (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hφ_le s)))),
        neg_neg, Real.exp_log hpos, ENNReal.ofReal_toReal htop]
  have hinner (e : ℕ → ℝ≥0) :
      ∫⁻ u, (ENNReal.expNeg (∑' n, f (TauCeti.Probability.arrival
          (fun j (w : ℕ → ℝ≥0) ↦ w j) (n + 1) e, u n)) : ℝ≥0∞) ∂P_U =
        (ENNReal.expNeg (∑' n, h (TauCeti.Probability.arrival
          (fun j (w : ℕ → ℝ≥0) ↦ w j) (n + 1) e)) : ℝ≥0∞) := by
    let t (n : ℕ) := TauCeti.Probability.arrival (fun j (w : ℕ → ℝ≥0) ↦ w j) (n + 1) e
    have hgN (N : ℕ) : ∫⁻ u, (ENNReal.expNeg (∑ n ∈ Finset.range N, f (t n, u n)) : ℝ≥0∞) ∂P_U =
        (ENNReal.expNeg (∑ n ∈ Finset.range N, h (t n)) : ℝ≥0∞) := by
      simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
      have htm (n : ℕ) : Measurable fun a : α ↦ (ENNReal.expNeg (f (t n, a)) : ℝ≥0∞) :=
        measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
          (hf.comp (measurable_const.prodMk measurable_id)))
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun (μ := P_U) (Finset.range N)
        (fun n (u : ℕ → α) ↦ (ENNReal.expNeg (f (t n, u n)) : ℝ≥0∞))
        ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)).comp _ htm)
        (fun n ↦ (htm n).comp (measurable_pi_apply n))]
      exact Finset.prod_congr rfl fun n _ ↦ by
        rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) n).lintegral_comp (htm n), hh_exp]
    exact tendsto_nhds_unique ((tendsto_lintegral_of_dominated_convergence (μ := P_U) (fun _ ↦ 1)
      (fun N ↦ measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        (Finset.measurable_sum _ fun n _ ↦
          hf.comp (measurable_const.prodMk (measurable_pi_apply n)))))
      (fun _ ↦ Eventually.of_forall fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
      (by simp) (Eventually.of_forall fun u ↦
        (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
          (ENNReal.tendsto_nat_tsum fun n ↦ f (t n, u n)))).congr hgN)
      ((ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
        (ENNReal.tendsto_nat_tsum fun n ↦ h (t n)))
  have hF_m : Measurable fun p : (ℕ → ℝ≥0) × (ℕ → α) ↦
      (ENNReal.expNeg (∑' n, f (TauCeti.Probability.arrival
        (fun j (w : ℕ → ℝ≥0) ↦ w j) (n + 1) p.1, p.2 n)) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (Measurable.tsum fun n ↦ hf.comp (((hE_can (n + 1)).comp measurable_fst).prodMk
        ((measurable_pi_apply n).comp measurable_snd))))
  have hLHS : P.laplaceFunctional (markedArrivalMeasure E U) f =
      P.laplaceFunctional (TauCeti.Probability.renewalArrivalMeasure E) h := by
    rw [Measure.laplaceFunctional_def, Measure.laplaceFunctional_def]
    simp_rw [show ∀ ω, (ENNReal.expNeg (∫⁻ p, f p ∂markedArrivalMeasure E U ω) : ℝ≥0∞) =
      (ENNReal.expNeg (∑' n, f (TauCeti.Probability.arrival
        (fun j w ↦ w j) (n + 1) (fun n ↦ E n ω), U n ω)) : ℝ≥0∞)
      from fun ω ↦ by simp [markedArrivalMeasure_def, lintegral_sum_measure,
        lintegral_dirac' _ hf, TauCeti.Probability.arrival_def]]
    rw [← lintegral_map hF_m (hE_pi.prodMk hU_pi), hpair_law, lintegral_prod _ hF_m.aemeasurable]
    simp_rw [hinner]
    rw [lintegral_map (f := fun x : ℕ → ℝ≥0 ↦
        (ENNReal.expNeg (∑' n, h (TauCeti.Probability.arrival
          (fun j (w : ℕ → ℝ≥0) ↦ w j) (n + 1) x)) : ℝ≥0∞))
      (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        (Measurable.tsum fun n ↦ hh_m.comp (hE_can (n + 1))))) hE_pi]
    exact lintegral_congr fun ω ↦ by
      simp [TauCeti.Probability.renewalArrivalMeasure_def, lintegral_sum_measure,
        lintegral_dirac' _ hh_m, TauCeti.Probability.arrival_def]
  rw [hLHS,
    (isPoissonRandomMeasure_renewalArrival_one hE hE_indep hE_law).laplaceFunctional_eq_expNeg
      hh_m]
  congr 2
  rw [lintegral_prod (fun p : ℝ≥0 × α ↦ (1 : ℝ≥0∞) - (ENNReal.expNeg (f p) : ℝ≥0∞))
    (measurable_const.sub (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp hf))).aemeasurable]
  refine lintegral_congr fun s ↦ ?_
  rw [hh_exp s, lintegral_sub (f := fun _ : α ↦ (1 : ℝ≥0∞))
    (g := fun y : α ↦ (ENNReal.expNeg (f (s, y)) : ℝ≥0∞))
    (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (hf.comp (measurable_const.prodMk measurable_id))))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hφ_le s))
    (Eventually.of_forall fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))]
  simp [φ]

end

end Papers.arxiv_2305_18634
