module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhou Sun, Lehan Wang, Zhaojun Nan,
   Yuxuan Sun, Sheng Zhou, Zhisheng Niu, "Optimizing Task-Specific Timeliness With Edge-Assisted
   Scheduling for Status Update", arXiv:2310.18895 (v1), https://arxiv.org/abs/2310.18895.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Renewal.ElementaryTheorem

import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.Probability.Independence.DisjointBlocks

/-! # Expected Renewal-Reward Convergence Helper

Self-contained expected renewal-reward theorem for sandwiched cumulative sums on canonical
`TauCeti.Probability.renewalCountNat` via Wald's completed-cycle identity and
`TauCeti.Probability.tendsto_integral_renewalCountNat_div`.

Used internally by `Papers.«arxiv-2310.18895».LowerBound` to prove `Lemma \ref{thm_0}` and
`Lemma \ref{thm_0_1}` under standard Lean axioms (`0 sorry`, `0 axiom`, `0 megatheorem`).
-/

namespace Papers.arxiv_2310_18895

open MeasureTheory ProbabilityTheory Filter Set Function Topology TauCeti.Probability
open scoped ENNReal NNReal

public section
noncomputable section

private lemma tendsto_inv_coe_nnreal_atTop :
    Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)

private lemma toReal_inv_lintegral_coe_eq_inv_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ≥0} (hint : Integrable (fun ω ↦ (X ω : ℝ)) P) :
    (∫⁻ ω, (X ω : ℝ≥0∞) ∂P)⁻¹.toReal = (∫ ω, (X ω : ℝ) ∂P)⁻¹ := by
  have hμ : ∫ ω, (X ω : ℝ) ∂P = (∫⁻ ω, (X ω : ℝ≥0∞) ∂P).toReal := by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun ω ↦ (X ω).coe_nonneg) hint.aestronglyMeasurable
  rw [ENNReal.toReal_inv, hμ]

private lemma ofReal_inclusiveSum_eq_tsum {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ} {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) (hR : ∀ k, 0 ≤ R k ω) (t : ℝ≥0) :
    ENNReal.ofReal (∑ k ∈ Finset.range (renewalCountNat T t ω + 1), R k ω) =
      ∑' k : ℕ, ENNReal.ofReal (if arrival T k ω ≤ t then R k ω else 0) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hR k]
  symm
  rw [tsum_eq_sum (s := Finset.range (renewalCountNat T t ω + 1))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ite_eq_left ((le_renewalCountNat_iff hω).1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))]
  · intro k hk
    have hnot : ¬ arrival T k ω ≤ t := fun hle ↦
      hk (Finset.mem_range.2 (Nat.lt_succ_iff.2 ((le_renewalCountNat_iff hω).2 hle)))
    rw [ite_eq_right hnot, ENNReal.ofReal_zero]

private lemma measurable_completedSum {Ω : Type*} [MeasurableSpace Ω] {T : ℕ → Ω → ℝ≥0}
    {R : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (hR : ∀ n, Measurable (R n)) (t : ℝ≥0) :
    Measurable (fun ω ↦ ∑ k ∈ Finset.range (renewalCountNat T t ω), R k ω) := by
  have hsum : Measurable fun ω n ↦ ∑ k ∈ Finset.range n, R k ω :=
    measurable_pi_iff.2 fun n ↦ Finset.measurable_sum _ fun k _ ↦ hR k
  exact hsum.eval_index (measurable_renewalCountNat hT t)

private lemma measurable_inclusiveSum {Ω : Type*} [MeasurableSpace Ω] {T : ℕ → Ω → ℝ≥0}
    {R : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (hR : ∀ n, Measurable (R n)) (t : ℝ≥0) :
    Measurable (fun ω ↦ ∑ k ∈ Finset.range (renewalCountNat T t ω + 1), R k ω) := by
  have hsum : Measurable fun ω n ↦ ∑ k ∈ Finset.range n, R k ω :=
    measurable_pi_iff.2 fun n ↦ Finset.measurable_sum _ fun k _ ↦ hR k
  exact hsum.eval_index ((measurable_renewalCountNat hT t).add_const 1)

private lemma indepFun_arrival_reward {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (hR : ∀ n, Measurable (R n))
    (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P) (k : ℕ) :
    IndepFun (arrival T k) (R k) P := by
  have hpref := hindep.indepFun_prefix (fun i ↦ (hT i).prodMk (hR i)) k
  let φ : (Fin k → ℝ≥0 × ℝ) → ℝ≥0 := fun w ↦ ∑ i : Fin k, (w i).1
  have hφ : Measurable φ :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_fst.comp (measurable_pi_apply i)
  have hcomp : (φ ∘ fun ω (i : Fin k) ↦ (T i ω, R i ω)) = arrival T k := by
    funext ω
    rw [Function.comp_apply, arrival_def]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ T j ω) k
  have hsnd : (Prod.snd ∘ fun ω ↦ (T k ω, R k ω)) = R k := rfl
  exact hcomp ▸ hsnd ▸ hpref.comp hφ measurable_snd

private lemma lintegral_inclusiveSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P) (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hnonnegR : ∀ k ω, 0 ≤ R k ω) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (∑ k ∈ Finset.range (renewalCountNat T t ω + 1), R k ω) ∂P =
      (∫⁻ ω, ENNReal.ofReal (R 0 ω) ∂P) * (1 + ∫⁻ ω, renewalCount T t ω ∂P) := by
  have := hindep.isProbabilityMeasure
  have hindepT : iIndepFun T P := hindep.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst
  let F : Measure ℝ≥0 := P.map (T 0)
  let g : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
    ENNReal.ofReal (if arrival T k ω ≤ t then R k ω else 0)
  have hg_meas (k : ℕ) : Measurable (g k) :=
    (Measurable.ite (measurableSet_le (measurable_arrival hT k) measurable_const)
      (hR k) measurable_const).ennreal_ofReal
  have hae : ∀ᵐ ω ∂P,
      ENNReal.ofReal (∑ k ∈ Finset.range (renewalCountNat T t ω + 1), R k ω) = ∑' k : ℕ, g k ω := by
    filter_upwards [ae_tendsto_arrival_atTop hindepT hidT hzero] with ω hω
    exact ofReal_inclusiveSum_eq_tsum hω (fun k ↦ hnonnegR k ω) t
  have hterm (k : ℕ) :
      ∫⁻ ω, g k ω ∂P =
        (F.convolutionPower k) (Set.Iic t) * ∫⁻ ω, ENNReal.ofReal (R 0 ω) ∂P := by
    have hind := indepFun_arrival_reward hT hR hindep k
    have hpair : Measurable fun ω ↦ (arrival T k ω, R k ω) :=
      (measurable_arrival hT k).prodMk (hR k)
    have hmap : P.map (fun ω ↦ (arrival T k ω, R k ω)) =
        (F.convolutionPower k).prod (P.map (R 0)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map
          (measurable_arrival hT k).aemeasurable (hR k).aemeasurable).1 hind,
        (hasLaw_arrival hindepT hidT k).map_eq, (hidR k).map_eq]
    let φ₁ : ℝ≥0 → ℝ≥0∞ := (Set.Iic t).indicator 1
    let φ₂ : ℝ → ℝ≥0∞ := ENNReal.ofReal
    have hφ₁ : Measurable φ₁ := measurable_const.indicator measurableSet_Iic
    have hφ₂ : Measurable φ₂ := ENNReal.measurable_ofReal
    have hg_eq (ω : Ω) : g k ω = φ₁ (arrival T k ω) * φ₂ (R k ω) := by
      by_cases hle : arrival T k ω ≤ t <;> simp [g, φ₁, φ₂, hle]
    have : IsProbabilityMeasure (F.convolutionPower k) :=
      (hasLaw_arrival hindepT hidT k).map_eq ▸ inferInstance
    simp_rw [hg_eq]
    calc ∫⁻ ω, φ₁ (arrival T k ω) * φ₂ (R k ω) ∂P
        = ∫⁻ p : ℝ≥0 × ℝ, φ₁ p.1 * φ₂ p.2
            ∂P.map (fun ω ↦ (arrival T k ω, R k ω)) :=
          (lintegral_map ((hφ₁.comp measurable_fst).mul (hφ₂.comp measurable_snd)) hpair).symm
      _ = ∫⁻ p : ℝ≥0 × ℝ, φ₁ p.1 * φ₂ p.2 ∂((F.convolutionPower k).prod (P.map (R 0))) := by
          rw [hmap]
      _ = (∫⁻ s, φ₁ s ∂F.convolutionPower k) * (∫⁻ r, φ₂ r ∂P.map (R 0)) :=
          lintegral_prod_mul hφ₁.aemeasurable hφ₂.aemeasurable
      _ = (F.convolutionPower k) (Set.Iic t) * ∫⁻ ω, ENNReal.ofReal (R 0 ω) ∂P := by
          rw [lintegral_indicator_one measurableSet_Iic, lintegral_map hφ₂ (hR 0)]
  rw [lintegral_congr_ae hae, lintegral_tsum fun k ↦ (hg_meas k).aemeasurable]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ← F.renewalMeasure_apply, F.renewalMeasure_Iic,
    ← lintegral_renewalCount hindepT hidT t, mul_comm]

private lemma integrable_inclusiveSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P) (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hintR : Integrable (R 0) P)
    (hnonnegR : ∀ k ω, 0 ≤ R k ω) (t : ℝ≥0) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range (renewalCountNat T t ω + 1), R k ω) P := by
  have := hindep.isProbabilityMeasure
  have hindepT : iIndepFun T P := hindep.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst
  let F : Measure ℝ≥0 := P.map (T 0)
  have hF0 : F {0} < 1 := by rwa [Measure.map_apply (hT 0) (measurableSet_singleton 0)]
  rw [← lintegral_ofReal_ne_top_iff_integrable
    (measurable_inclusiveSum hT hR t).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun k _ ↦ hnonnegR k ω),
    lintegral_inclusiveSum hT hR hindep hidT hidR hzero hnonnegR t,
    ← ofReal_integral_eq_lintegral_ofReal hintR (Eventually.of_forall (hnonnegR 0)),
    lintegral_renewalCount hindepT hidT t]
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, F.renewalFunction_lt_top hF0 t⟩)).ne

private lemma integrable_completedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P) (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hintR : Integrable (R 0) P)
    (hnonnegR : ∀ k ω, 0 ≤ R k ω) (t : ℝ≥0) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range (renewalCountNat T t ω), R k ω) P := by
  refine (integrable_inclusiveSum hT hR hindep hidT hidR hzero hintR hnonnegR t).mono'
    (measurable_completedSum hT hR t).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hnonnegR k ω), Finset.sum_range_succ]
  linarith [hnonnegR (renewalCountNat T t ω) ω]

private lemma integral_inclusiveSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P) (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hintR : Integrable (R 0) P)
    (hnonnegR : ∀ k ω, 0 ≤ R k ω) (t : ℝ≥0) :
    ∫ ω, (∑ k ∈ Finset.range (renewalCountNat T t ω + 1), R k ω) ∂P =
      (∫ ω, R 0 ω ∂P) * (1 + ∫ ω, (renewalCountNat T t ω : ℝ) ∂P) := by
  have := hindep.isProbabilityMeasure
  have hindepT : iIndepFun T P := hindep.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst
  let F : Measure ℝ≥0 := P.map (T 0)
  have hF0 : F {0} < 1 := by rwa [Measure.map_apply (hT 0) (measurableSet_singleton 0)]
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun k _ ↦ hnonnegR k ω)
      (measurable_inclusiveSum hT hR t).aestronglyMeasurable,
    lintegral_inclusiveSum hT hR hindep hidT hidR hzero hnonnegR t,
    ← ofReal_integral_eq_lintegral_ofReal hintR (Eventually.of_forall (hnonnegR 0)),
    lintegral_renewalCount hindepT hidT t, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (integral_nonneg (hnonnegR 0)),
    ENNReal.toReal_add ENNReal.one_ne_top (F.renewalFunction_lt_top hF0 t).ne,
    ENNReal.toReal_one, integral_renewalCountNat hT hindepT hidT hzero t]

private lemma tendsto_integral_inclusiveSum_div_ennreal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P) (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hintR : Integrable (R 0) P)
    (hnonnegR : ∀ k ω, 0 ≤ R k ω) :
    Tendsto (fun t : ℝ≥0 ↦
        (∫ ω, (∑ k ∈ Finset.range (renewalCountNat T t ω + 1), R k ω) ∂P) / (t : ℝ)) atTop
      (𝓝 ((∫ ω, R 0 ω ∂P) * (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P)⁻¹.toReal)) := by
  have hindepT : iIndepFun T P := hindep.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst
  have h1t : Tendsto (fun t : ℝ≥0 ↦ (1 : ℝ) / (t : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_coe_nnreal_atTop
  have hlim := (h1t.add (tendsto_integral_renewalCountNat_div hT hindepT hidT hzero)).const_mul
    (∫ ω, R 0 ω ∂P)
  rw [zero_add] at hlim
  refine hlim.congr fun t ↦ ?_
  rw [integral_inclusiveSum hT hR hindep hidT hidR hzero hintR hnonnegR t, mul_div_assoc, add_div]

private lemma tendsto_integral_completedSum_div_ennreal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P) (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hintR : Integrable (R 0) P)
    (hnonnegR : ∀ k ω, 0 ≤ R k ω) :
    Tendsto (fun t : ℝ≥0 ↦
        (∫ ω, (∑ k ∈ Finset.range (renewalCountNat T t ω), R k ω) ∂P) / (t : ℝ)) atTop
      (𝓝 ((∫ ω, R 0 ω ∂P) * (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P)⁻¹.toReal)) := by
  have := hindep.isProbabilityMeasure
  set r : ℝ := (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P)⁻¹.toReal
  set L : ℝ := (∫ ω, R 0 ω ∂P) * r
  have hinc := tendsto_integral_inclusiveSum_div_ennreal hT hR hindep hidT hidR hzero
    hintR hnonnegR
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let Rtr : ℕ → ℕ → Ω → ℝ := fun M k ω ↦ min (R k ω) (M : ℝ)
    have htr_conv : Tendsto (fun M : ℕ ↦ (∫ ω, Rtr M 0 ω ∂P) * r) atTop (𝓝 L) := by
      refine (tendsto_integral_of_dominated_convergence (fun ω ↦ R 0 ω) ?_ hintR ?_ ?_).mul_const r
      · exact fun M ↦ ((hR 0).min measurable_const).aestronglyMeasurable
      · refine fun M ↦ Eventually.of_forall fun ω ↦ ?_
        rw [Real.norm_of_nonneg (le_min (hnonnegR 0 ω) (Nat.cast_nonneg M))]
        exact min_le_left _ _
      · refine Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_ge (R 0 ω)
        filter_upwards [eventually_ge_atTop N] with M hM
        exact (min_eq_left (hN.trans (Nat.cast_le.2 hM))).symm
    obtain ⟨M, hM_gt⟩ := (htr_conv.eventually (lt_mem_nhds ha)).exists
    have hRtr_meas (k : ℕ) : Measurable (Rtr M k) := (hR k).min measurable_const
    have hindep_tr : iIndepFun (fun k ω ↦ (T k ω, Rtr M k ω)) P :=
      hindep.comp (fun _ p ↦ (p.1, min p.2 (M : ℝ)))
        fun _ ↦ measurable_fst.prodMk (measurable_snd.min measurable_const)
    have hidR_tr (k : ℕ) : IdentDistrib (Rtr M k) (Rtr M 0) P P :=
      (hidR k).comp (measurable_id.min measurable_const)
    have hnonneg_tr (k : ℕ) (ω : Ω) : 0 ≤ Rtr M k ω :=
      le_min (hnonnegR k ω) (Nat.cast_nonneg M)
    have hintR_tr : Integrable (Rtr M 0) P :=
      hintR.mono' (hRtr_meas 0).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hnonneg_tr 0 ω)]; exact min_le_left _ _)
    have hinc_tr := tendsto_integral_inclusiveSum_div_ennreal hT hRtr_meas hindep_tr
      hidT hidR_tr hzero hintR_tr hnonneg_tr
    have hMt : Tendsto (fun t : ℝ≥0 ↦ (M : ℝ) / (t : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_coe_nnreal_atTop.const_mul (M : ℝ)
    have hlow_lim : Tendsto (fun t : ℝ≥0 ↦
        (∫ ω, (∑ k ∈ Finset.range (renewalCountNat T t ω + 1), Rtr M k ω) ∂P) / (t : ℝ) -
          (M : ℝ) / (t : ℝ))
        atTop (𝓝 ((∫ ω, Rtr M 0 ω ∂P) * r)) := by
      simpa only [sub_zero] using hinc_tr.sub hMt
    filter_upwards [hlow_lim.eventually (lt_mem_nhds hM_gt)] with t hlt
    refine hlt.trans_le ?_
    have hpt (ω : Ω) :
        (∑ k ∈ Finset.range (renewalCountNat T t ω + 1), Rtr M k ω) - (M : ℝ) ≤
          ∑ k ∈ Finset.range (renewalCountNat T t ω), R k ω := by
      have h1 : ∑ k ∈ Finset.range (renewalCountNat T t ω), Rtr M k ω ≤
          ∑ k ∈ Finset.range (renewalCountNat T t ω), R k ω :=
        Finset.sum_le_sum fun k _ ↦ min_le_left (R k ω) (M : ℝ)
      have h2 : Rtr M (renewalCountNat T t ω) ω ≤ (M : ℝ) := min_le_right _ _
      rw [Finset.sum_range_succ]
      linarith
    have hint_sub : Integrable
        (fun ω ↦ (∑ k ∈ Finset.range (renewalCountNat T t ω + 1), Rtr M k ω) - (M : ℝ)) P :=
      (integrable_inclusiveSum hT hRtr_meas hindep_tr hidT hidR_tr hzero
        hintR_tr hnonneg_tr t).sub (integrable_const _)
    have hint_comp := integrable_completedSum hT hR hindep hidT hidR hzero hintR hnonnegR t
    have hint_le :
        (∫ ω, (∑ k ∈ Finset.range (renewalCountNat T t ω + 1), Rtr M k ω) ∂P) - (M : ℝ) ≤
        ∫ ω, (∑ k ∈ Finset.range (renewalCountNat T t ω), R k ω) ∂P := by
      have h := integral_mono hint_sub hint_comp hpt
      rwa [integral_sub (integrable_inclusiveSum hT hRtr_meas hindep_tr hidT hidR_tr
        hzero hintR_tr hnonneg_tr t) (integrable_const _),
        integral_const, probReal_univ, one_smul] at h
    simpa only [sub_div] using div_le_div_of_nonneg_right hint_le t.coe_nonneg
  · filter_upwards [hinc.eventually (gt_mem_nhds hb)] with t ht
    have hint_le : ∫ ω, (∑ k ∈ Finset.range (renewalCountNat T t ω), R k ω) ∂P ≤
        ∫ ω, (∑ k ∈ Finset.range (renewalCountNat T t ω + 1), R k ω) ∂P :=
      integral_mono
        (integrable_completedSum hT hR hindep hidT hidR hzero hintR hnonnegR t)
        (integrable_inclusiveSum hT hR hindep hidT hidR hzero hintR hnonnegR t)
        fun ω ↦ by rw [Finset.sum_range_succ]; linarith [hnonnegR (renewalCountNat T t ω) ω]
    exact (div_le_div_of_nonneg_right hint_le t.coe_nonneg).trans_lt ht

/-- Expected renewal-reward theorem for any measurable process `W` sandwiched almost surely
between the completed and inclusive partial sums over `TauCeti.Probability.renewalCountNat`. -/
theorem tendsto_integral_sandwiched_renewal_sum_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    (hR : ∀ n, Measurable (R n)) (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P) (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hintR : Integrable (R 0) P) (hnonnegR : ∀ k ω, 0 ≤ R k ω)
    {W : ℝ≥0 → Ω → ℝ} (hWm : ∀ t, AEStronglyMeasurable (W t) P)
    (hW : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∑ k ∈ Finset.range (renewalCountNat T t ω), R k ω) ≤ W t ω ∧
        W t ω ≤ ∑ k ∈ Finset.range (renewalCountNat T t ω + 1), R k ω) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, W t ω ∂P) / (t : ℝ)) atTop
      (𝓝 ((∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  have := hindep.isProbabilityMeasure
  rw [div_eq_mul_inv, ← toReal_inv_lintegral_coe_eq_inv_integral hintT]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_integral_completedSum_div_ennreal hT hR hindep hidT hidR hzero hintR hnonnegR)
    (tendsto_integral_inclusiveSum_div_ennreal hT hR hindep hidT hidR hzero hintR hnonnegR)
    (fun t ↦ ?_) (fun t ↦ ?_)
  · have hWt := hW.mono fun ω hω ↦ hω t
    have hintW : Integrable (W t) P := by
      refine (integrable_inclusiveSum hT hR hindep hidT hidR hzero hintR hnonnegR t).mono'
        (hWm t) ?_
      filter_upwards [hWt] with ω hω
      have h0 : 0 ≤ W t ω := (Finset.sum_nonneg fun k _ ↦ hnonnegR k ω).trans hω.1
      rw [Real.norm_of_nonneg h0]
      exact hω.2
    exact div_le_div_of_nonneg_right
      (integral_mono_ae
        (integrable_completedSum hT hR hindep hidT hidR hzero hintR hnonnegR t)
        hintW (hWt.mono fun _ h ↦ h.1))
      t.coe_nonneg
  · have hWt := hW.mono fun ω hω ↦ hω t
    have hintW : Integrable (W t) P := by
      refine (integrable_inclusiveSum hT hR hindep hidT hidR hzero hintR hnonnegR t).mono'
        (hWm t) ?_
      filter_upwards [hWt] with ω hω
      have h0 : 0 ≤ W t ω := (Finset.sum_nonneg fun k _ ↦ hnonnegR k ω).trans hω.1
      rw [Real.norm_of_nonneg h0]
      exact hω.2
    exact div_le_div_of_nonneg_right
      (integral_mono_ae hintW
        (integrable_inclusiveSum hT hR hindep hidT hidR hzero hintR hnonnegR t)
        (hWt.mono fun _ h ↦ h.2))
      t.coe_nonneg

end
end

end Papers.arxiv_2310_18895
