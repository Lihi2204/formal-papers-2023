module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import Papers.arxiv_2302_00760.MonotoneBlockCoupling

import PaperLib.Probability.Concentration.BoundedLil
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Defs.Filter

/-!
# Quantitative Monotone Coupling of Nearest-Neighbor Random Walks on `ℤ`

Formalizes Lemma `\ref{lem:SRW-coupling}` (`permuted-RW-20.tex`, Section 5.2, lines 765–812):
any non-trivial nearest-neighbor random walk `(X_t)` on `ℤ` admits a process coupling `(X_t, X'_t)`
with a copy of itself and a constant `C > 0` such that almost surely
`X'_t - X_t ≥ √t / (log t)^C` for all sufficiently large `t`.

## Main declarations

* `Papers.arxiv_2302_00760.lem_srw_coupling`.

## Source correspondence

* `permuted-RW-20.tex` Section 5.2 (lines 765–812).

## Formalization Notes

None.
-/

public section

open scoped ENNReal BigOperators ProbabilityTheory Topology unitInterval
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2302_00760

section LazyCoupling

private lemma measurable_pi_apply_nat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → ℕ → β} {n : α → ℕ} (hf : Measurable f) (hn : Measurable n) :
    Measurable fun a ↦ f a (n a) := fun s hs ↦ by
  rw [show (fun a ↦ f a (n a)) ⁻¹' s =
      ⋃ k : ℕ, (n ⁻¹' {k}) ∩ ((fun a ↦ f a k) ⁻¹' s) from by ext a; simp]
  exact .iUnion fun k ↦ (hn (measurableSet_singleton k)).inter
    (hs.preimage ((measurable_pi_apply k).comp hf))

private def actCt (η : ℕ → Bool) (t : ℕ) : ℕ := ∑ j ∈ range t, if η j then 1 else 0

private lemma measurable_actCt (t : ℕ) : Measurable (fun η : ℕ → Bool ↦ actCt η t) :=
  measurable_sum _ fun j _ ↦ (measurable_of_countable
    (fun b : Bool ↦ if b then (1 : ℕ) else 0)).comp (measurable_pi_apply j)

private lemma actCt_le (η : ℕ → Bool) (t : ℕ) : actCt η t ≤ t := by
  simpa [actCt] using sum_le_sum (s := range t) fun j _ ↦
    show (if η j then 1 else 0) ≤ 1 by split_ifs <;> omega

private lemma actCt_lt {η : ℕ → Bool} {i j : ℕ} (hij : i < j) (hi : η i = true) :
    actCt η i < actCt η j := by
  induction j with
  | zero => omega
  | succ j ih =>
    change actCt η i < ∑ k ∈ range (j + 1), if η k then 1 else 0; rw [sum_range_succ]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · exact Nat.lt_of_lt_of_le (ih hlt) (Nat.le_add_right _ _)
    · simp [hi, actCt]

private lemma sum_ite_bStep_eq (ξ η : ℕ → Bool) (t : ℕ) :
    ∑ j ∈ range t, (if η j then bStep (ξ (actCt η j)) else 0) =
      ∑ s ∈ range (actCt η t), bStep (ξ s) := by
  induction t with
  | zero => simp [actCt]
  | succ t ih =>
    have hs : actCt η (t + 1) = actCt η t + if η t then 1 else 0 := by
      rw [actCt, actCt, sum_range_succ]
    rw [sum_range_succ, ih, hs]; cases η t <;> simp [sum_range_succ]

private lemma lazyWalk_map_eq_nnWalkMeasure (p_neg p_zero p_pos : ℝ)
    (hneg : 0 < p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 < p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) (x₀ : ℤ)
    (q_u r_act : unitInterval) (hq : (q_u : ℝ) = p_pos / (p_neg + p_pos))
    (hr : (r_act : ℝ) = p_neg + p_pos) {Ω₁ : Type*} [MeasurableSpace Ω₁] {μ₁ : Measure Ω₁}
    {b : Ω₁ → ℕ → Bool} (hb_meas : Measurable b)
    (hb_law : μ₁.map b = Measure.infinitePi fun _ : ℕ ↦ (bernBoolPMF q_u).toMeasure) :
    let μ_r : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ (bernBoolPMF r_act).toMeasure
    (μ₁.prod μ_r).map (fun p t ↦ x₀ + ∑ s ∈ range (actCt p.2 t), bStep (b p.1 s)) =
      nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀ := by
  classical
  intro μ_r
  let μ_b : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ (bernBoolPMF q_u).toMeasure
  let μ_step : Measure ℤ := (nnStepPMF p_neg p_zero p_pos hneg.le hzero hpos.le hsum).toMeasure
  let step : (ℕ → Bool) × (ℕ → Bool) → ℕ → ℤ :=
    fun p t ↦ if p.2 t then bStep (p.1 (actCt p.2 t)) else 0
  have hstep_m : Measurable step := Measurable.of_eval fun t ↦ Measurable.ite
    ((measurableSet_singleton true).preimage ((measurable_pi_apply t).comp measurable_snd))
    ((measurable_of_countable bStep).comp (measurable_pi_apply_nat measurable_fst
      ((measurable_actCt t).comp measurable_snd))) measurable_const
  have hstep_pi : (μ_b.prod μ_r).map step = Measure.infinitePi fun _ : ℕ ↦ μ_step := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    rw [Measure.map_apply hstep_m (.pi s.countable_toSet fun _ _ ↦ ht _),
      Measure.prod_apply_symm ((MeasurableSet.pi s.countable_toSet fun _ _ ↦ ht _).preimage
        hstep_m)]
    let g : ℕ → Bool → ℝ≥0∞ := fun k b ↦
      if b then (bernBoolPMF q_u).toMeasure (bStep ⁻¹' t k) else if (0 : ℤ) ∈ t k then 1 else 0
    have hη_slice : ∀ η : ℕ → Bool,
        μ_b ((fun ξ ↦ (ξ, η)) ⁻¹' (step ⁻¹' Set.pi s t)) = ∏ k ∈ s, g k (η k) := fun η ↦ by
      by_cases h0 : ∃ k ∈ s, η k = false ∧ (0 : ℤ) ∉ t k
      · obtain ⟨k₀, hk₀, hη₀, hnt₀⟩ := h0
        have hempty : (fun ξ ↦ (ξ, η)) ⁻¹' (step ⁻¹' Set.pi s t) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun ξ hξ ↦
            hnt₀ (by simpa [step, hη₀] using hξ k₀ hk₀)
        rw [hempty, measure_empty, eq_comm]
        exact prod_eq_zero hk₀ (by simp [g, hη₀, hnt₀])
      · push Not at h0; let sT := s.filter fun k ↦ η k = true
        have hinj : Set.InjOn (actCt η) (sT : Set ℕ) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact (actCt_lt hlt (mem_filter.mp hk₁).2).ne heq
          · exact (actCt_lt hlt (mem_filter.mp hk₂).2).ne heq.symm
        let box : ℕ → Set Bool := fun m ↦ {b : Bool | ∀ k ∈ sT, actCt η k = m → bStep b ∈ t k}
        have hpre_eq : (fun ξ ↦ (ξ, η)) ⁻¹' (step ⁻¹' Set.pi s t) =
            Set.pi ((sT.image (actCt η) : Finset ℕ) : Set ℕ) box := by
          ext ξ; simp only [Set.mem_preimage, Set.mem_pi, mem_coe, box, Set.mem_ofPred_eq]
          refine ⟨fun h m _ k hk hmk ↦ by
              simpa [step, (mem_filter.mp hk).2, hmk] using h k (mem_filter.mp hk).1,
            fun h k hks ↦ ?_⟩
          cases hηk : η k
          · simpa [step, hηk] using h0 k hks hηk
          · have hkT : k ∈ sT := mem_filter.mpr ⟨hks, hηk⟩
            simpa [step, hηk] using h (actCt η k) (mem_image_of_mem _ hkT) k hkT rfl
        rw [hpre_eq, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete, prod_image hinj]
        have hbox : ∀ k ∈ sT, (bernBoolPMF q_u).toMeasure (box (actCt η k)) = g k true :=
          fun k hk ↦ by
            have hset : box (actCt η k) = bStep ⁻¹' t k := by
              ext b; simp only [box, Set.mem_ofPred_eq, Set.mem_preimage]
              exact ⟨fun h ↦ h k hk rfl, fun hb k' hk' heq ↦ by rwa [hinj hk' hk heq]⟩
            simp [g, hset]
        have hnotT_eq : ∏ k ∈ s \ sT, g k (η k) = 1 := prod_eq_one fun k hk ↦ by
          have hm := mem_sdiff.mp hk
          have hηf : η k = false :=
            Bool.eq_false_iff.mpr fun ht' ↦ hm.2 (mem_filter.mpr ⟨hm.1, ht'⟩)
          simp [g, hηf, h0 k hm.1 hηf]
        have htr : ∏ k ∈ sT, g k true = ∏ k ∈ sT, g k (η k) :=
          prod_congr rfl fun k hk ↦ by rw [(mem_filter.mp hk).2]
        rw [prod_congr rfl hbox, htr, ← one_mul (∏ k ∈ sT, g k (η k)), ← hnotT_eq,
          prod_sdiff (filter_subset (fun k ↦ η k = true) s)]
    simp_rw [hη_slice]
    let F : (s → Bool) → ℝ≥0∞ := fun e ↦ ∏ k : s, g k.1 (e k)
    rw [show (fun η : ℕ → Bool ↦ ∏ k ∈ s, g k (η k)) = fun η ↦ F (s.restrict η) from
        funext fun _ ↦ by simp [F],
      ← lintegral_map (measurable_of_countable F) (measurable_restrict s),
      Measure.infinitePi_map_restrict, lintegral_fintype]
    simp_rw [F, Measure.pi_singleton, ← prod_mul_distrib]
    rw [← Fintype.prod_sum fun (k : s) (b : Bool) ↦ g k.1 b * (bernBoolPMF r_act).toMeasure {b},
      prod_coe_sort s fun k ↦ ∑ b : Bool, g k b * (bernBoolPMF r_act).toMeasure {b}]
    refine prod_congr rfl fun k _ ↦ ?_
    dsimp only [g, μ_step]
    rw [Fintype.sum_bool, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), bernBoolPMF_apply,
      bernBoolPMF_apply, bernBoolPMF_toMeasure_apply]
    have hpr_pos : (r_act : ℝ) * (q_u : ℝ) = p_pos := by
      rw [hq, hr]; field_simp [(add_pos hneg hpos).ne']
    have hpr_neg : (r_act : ℝ) * (1 - (q_u : ℝ)) = p_neg := by
      rw [hq, hr]; field_simp [(add_pos hneg hpos).ne']; ring
    have hpr_zero : 1 - (r_act : ℝ) = p_zero := by rw [hr]; linarith
    rw [nnStepPMF_toMeasure_eq, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (ht k), Measure.dirac_apply' _ (ht k), Measure.dirac_apply' _ (ht k)]
    simp only [Bool.false_eq_true, ↓reduceIte, Set.indicator_apply, Set.mem_preimage, smul_eq_mul,
      bStep_true, bStep_false]
    have hL1 : (if (1 : ℤ) ∈ t k then ENNReal.ofReal (q_u : ℝ) else 0) * ENNReal.ofReal (r_act : ℝ)
        = if (1 : ℤ) ∈ t k then ENNReal.ofReal p_pos else 0 := by
      by_cases h1 : (1 : ℤ) ∈ t k <;> simp only [h1, ↓reduceIte, zero_mul]
      rw [← ENNReal.ofReal_mul (unitInterval.nonneg q_u), mul_comm, hpr_pos]
    have hL2 : (if (-1 : ℤ) ∈ t k then ENNReal.ofReal (1 - (q_u : ℝ)) else 0) *
          ENNReal.ofReal (r_act : ℝ) = if (-1 : ℤ) ∈ t k then ENNReal.ofReal p_neg else 0 := by
      by_cases hm1 : (-1 : ℤ) ∈ t k <;> simp only [hm1, ↓reduceIte, zero_mul]
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (unitInterval.le_one q_u)), mul_comm, hpr_neg]
    have hL0 : (if (0 : ℤ) ∈ t k then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (1 - (r_act : ℝ)) =
        if (0 : ℤ) ∈ t k then ENNReal.ofReal p_zero else 0 := by
      by_cases h0 : (0 : ℤ) ∈ t k <;> simp [h0, hpr_zero]
    rw [add_mul, hL1, hL2, hL0]; simp only [Pi.one_apply, mul_ite, mul_one, mul_zero]; abel
  let Φ : (ℕ → ℤ) → (ℕ → ℤ) := fun ξ t ↦ x₀ + ∑ j ∈ range t, ξ j
  have hΦ : Measurable Φ := Measurable.of_eval fun _ ↦
    measurable_const.add (measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  rw [show (fun p : Ω₁ × (ℕ → Bool) ↦ fun t ↦ x₀ + ∑ s ∈ range (actCt p.2 t), bStep (b p.1 s)) =
        Φ ∘ step ∘ Prod.map b id from by ext p t; simp [Φ, step, sum_ite_bStep_eq],
    ← Measure.map_map hΦ (hstep_m.comp (hb_meas.prodMap measurable_id)),
    ← Measure.map_map hstep_m (hb_meas.prodMap measurable_id),
    ← Measure.map_prod_map μ₁ μ_r hb_meas measurable_id, Measure.map_id, hb_law, hstep_pi,
    infinitePi_nnStep_map_walk]

private lemma ae_notMem_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : ℕ → Set Ω}
    (K₀ : ℕ) {f : ℕ → ℝ} (hnn : ∀ k, 0 ≤ f k) (hsum : Summable f)
    (hb : ∀ k, μ (E (k + K₀)) ≤ ENNReal.ofReal (f k)) : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ E k := by
  have hne : (∑' k, μ (E (k + K₀))) ≠ ∞ := ne_top_of_le_ne_top (ENNReal.ofReal_ne_top
    (r := ∑' k, f k)) ((tsum_le_tsum hb).trans (by
      rw [tsum_eq_iSup_sum]; exact iSup_le fun s ↦ by
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hnn k]
        exact ENNReal.ofReal_le_ofReal (hsum.sum_le_tsum s fun k _ ↦ hnn k)))
  filter_upwards [ae_eventually_notMem hne] with ω hω
  obtain ⟨M, hM⟩ := eventually_atTop.mp hω
  exact eventually_atTop.mpr ⟨M + K₀, fun k hk ↦ by
    simpa [Nat.sub_add_cancel (by omega : K₀ ≤ k)] using hM (k - K₀) (by omega)⟩

private lemma ae_actCt_ge (r_act : unitInterval) (hr : 0 < (r_act : ℝ)) :
    ∀ᵐ ω₂ ∂Measure.infinitePi (fun _ : ℕ ↦ (bernBoolPMF r_act).toMeasure),
      ∀ᶠ t : ℕ in atTop, (r_act : ℝ) / 2 * (t : ℝ) ≤ (actCt ω₂ t : ℝ) := by
  let μ_r : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ (bernBoolPMF r_act).toMeasure
  let Z : ℕ → (ℕ → Bool) → ℝ := fun j ω₂ ↦ (if ω₂ j then 1 else 0) - (r_act : ℝ)
  have hZ_m : ∀ j, AEMeasurable (Z j) μ_r := fun j ↦
    (((measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (measurable_pi_apply j)).sub measurable_const).aemeasurable
  have hZ_ind : iIndepFun Z μ_r := (iIndepFun_infinitePi fun _ ↦ measurable_id).comp
    (fun _ (b : Bool) ↦ (if b = true then (1 : ℝ) else 0) - (r_act : ℝ))
    (fun _ ↦ measurable_of_countable _)
  have hZ_mean : ∀ j, ∫ ω₂, Z j ω₂ ∂μ_r = 0 := fun j ↦ by
    have him := integral_map (μ := μ_r) (φ := fun ω₂ : ℕ → Bool ↦ ω₂ j)
      (measurable_pi_apply j).aemeasurable (measurable_of_countable
        (fun b : Bool ↦ (if b = true then (1 : ℝ) else 0) - (r_act : ℝ))).aestronglyMeasurable
    change ∫ ω₂, (fun b : Bool ↦ (if b = true then (1 : ℝ) else 0) - (r_act : ℝ)) (ω₂ j) ∂μ_r = 0
    rw [← him, (measurePreserving_eval_infinitePi _ j).map_eq, integral_bernBoolPMF]; simp; ring
  have hZ_bd : ∀ j, ∀ᵐ ω₂ ∂μ_r, |Z j ω₂| ≤ 1 := fun j ↦ ae_of_all _ fun ω₂ ↦ by
    dsimp only [Z]; cases ω₂ j <;> simp only [Bool.false_eq_true, ite_true, ite_false, abs_le] <;>
      constructor <;> linarith [unitInterval.nonneg r_act, unitInterval.le_one r_act]
  filter_upwards [hZ_ind.ae_tendsto_sum_range_div_atTop_of_abs_le hZ_m hZ_mean hZ_bd] with ω₂ hω₂
  refine (((hω₂.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < (r_act : ℝ) / 2))).and
    (eventually_ge_atTop 1)).mono fun t ⟨ht_ball, ht1⟩ ↦ ?_)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have heq : (∑ j ∈ range t, Z j ω₂) / t = (actCt ω₂ t : ℝ) / t - (r_act : ℝ) := by
    dsimp only [Z, actCt]; simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      Nat.cast_sum]; push_cast; field_simp [ht_pos.ne']
  rw [heq, Real.dist_eq] at ht_ball
  exact (le_div_iff₀ ht_pos).mp (by linarith [(abs_lt.mp ht_ball).1])

private lemma srw_block_lower_bound {r_act : ℝ} (hr : 0 < r_act) (K_L k n wn t : ℕ)
    (ht2 : 2 ≤ t) (hk2 : 2 ≤ k) (hbl_k : blockLen k = 2 ^ k) (hbl_le_t : blockLen k ≤ t)
    (hn1 : 1 ≤ n) (h2n_le_t : 2 ^ n ≤ t) (h2n_ge_t : r_act / 4 * t ≤ (2 ^ n : ℝ))
    (hn_le_kwn : n ≤ k + wn) (hwn_lt : (wn : ℝ) < (K_L : ℝ) * Real.log n + 1) :
    2 * Real.sqrt (r_act / 4) * (Real.exp (1 / 2) * (Real.log 2)⁻¹ ^ ((K_L : ℝ) / 2))⁻¹ *
        (Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ ((K_L : ℝ) / 2 + 2)) ≤
      2 * Real.sqrt (blockLen k : ℝ) / (Real.log (blockLen k : ℝ)) ^ 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have hlogk_pos : 0 < Real.log (blockLen k : ℝ) := by
    have hk4 : 4 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk2
    rw [hbl_k]
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < 2 ^ k))
  have hlogk_le_t : Real.log (blockLen k : ℝ) ≤ Real.log (t : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by rw [hbl_k]; positivity)) (by exact_mod_cast hbl_le_t)
  have hn_le_logt : (n : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (t : ℝ) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hlog2_pos]
    simpa [Nat.cast_pow, Real.log_pow] using Real.log_le_log (by positivity)
      (by exact_mod_cast h2n_le_t : ((2 ^ n : ℕ) : ℝ) ≤ t)
  have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsqrt_wn : Real.sqrt ((2 : ℝ) ^ wn) ≤ Real.exp (1 / 2) *
      (Real.log 2)⁻¹ ^ ((K_L : ℝ) / 2) * (Real.log (t : ℝ)) ^ ((K_L : ℝ) / 2) := by
    have h1 : Real.sqrt ((2 : ℝ) ^ wn) ≤ Real.exp ((wn : ℝ) / 2) :=
      (Real.sqrt_le_sqrt ((pow_le_pow_left₀ (by norm_num) h2_le_exp _).trans_eq
        (by rw [← Real.exp_nat_mul, mul_one]))).trans_eq (Real.exp_half _).symm
    have h2 : Real.exp ((wn : ℝ) / 2) ≤ Real.exp (1 / 2) * (n : ℝ) ^ ((K_L : ℝ) / 2) := by
      refine (Real.exp_le_exp.mpr (by linarith : (wn : ℝ) / 2 ≤ 1 / 2 + (K_L : ℝ) / 2 *
        Real.log n)).trans_eq ?_
      rw [Real.exp_add, mul_comm ((K_L : ℝ) / 2), Real.rpow_def_of_pos (by positivity)]
    have h3 := Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_logt (by positivity : 0 ≤ (K_L : ℝ) / 2)
    rw [Real.mul_rpow (by positivity) hlogt_pos.le] at h3; rw [mul_assoc]
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le))
  have hsqrt_2n_le : Real.sqrt ((2 : ℝ) ^ n) ≤ Real.sqrt (blockLen k : ℝ) *
      Real.sqrt ((2 : ℝ) ^ wn) := by
    rw [hbl_k, ← Real.sqrt_mul (by positivity)]; push_cast; rw [← pow_add]
    exact Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) hn_le_kwn)
  have hden_pos : 0 < Real.exp (1 / 2) * (Real.log 2)⁻¹ ^ ((K_L : ℝ) / 2) *
      (Real.log (t : ℝ)) ^ ((K_L : ℝ) / 2) := by positivity
  have hsqrt_k_ge : (Real.sqrt (r_act / 4) * (Real.exp (1 / 2) *
      (Real.log 2)⁻¹ ^ ((K_L : ℝ) / 2))⁻¹) * (Real.sqrt (t : ℝ) /
      (Real.log (t : ℝ)) ^ ((K_L : ℝ) / 2)) ≤ Real.sqrt (blockLen k : ℝ) := by
    have hA : Real.sqrt (r_act / 4) * Real.sqrt (t : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ n) := by
      rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt h2n_ge_t
    have hB : Real.sqrt ((2 : ℝ) ^ n) / (Real.exp (1 / 2) * (Real.log 2)⁻¹ ^ ((K_L : ℝ) / 2) *
        (Real.log (t : ℝ)) ^ ((K_L : ℝ) / 2)) ≤ Real.sqrt (blockLen k : ℝ) :=
      (div_le_iff₀ hden_pos).mpr (hsqrt_2n_le.trans (mul_le_mul_of_nonneg_left hsqrt_wn
        (Real.sqrt_nonneg _)))
    exact (le_of_eq (by ring)).trans ((div_le_div_of_nonneg_right hA hden_pos.le).trans hB)
  calc 2 * Real.sqrt (r_act / 4) * (Real.exp (1 / 2) * (Real.log 2)⁻¹ ^ ((K_L : ℝ) / 2))⁻¹ *
        (Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ ((K_L : ℝ) / 2 + 2))
      = (2 * ((Real.sqrt (r_act / 4) * (Real.exp (1 / 2) * (Real.log 2)⁻¹ ^ ((K_L : ℝ) / 2))⁻¹)
        * (Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ ((K_L : ℝ) / 2)))) / (Real.log (t : ℝ)) ^ 2 :=
        by rw [show (K_L : ℝ) / 2 + 2 = (K_L : ℝ) / 2 + ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_add hlogt_pos, Real.rpow_natCast]; ring
    _ ≤ (2 * Real.sqrt (blockLen k : ℝ)) / (Real.log (t : ℝ)) ^ 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrt_k_ge (by norm_num)) (sq_nonneg _)
    _ ≤ 2 * Real.sqrt (blockLen k : ℝ) / (Real.log (blockLen k : ℝ)) ^ 2 := by
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
          (pow_pos hlogk_pos 2) (pow_le_pow_left₀ hlogk_pos.le hlogk_le_t 2)) (by norm_num)

private lemma lem_srw_coupling_zero (p_neg p_zero p_pos : ℝ)
    (hneg : 0 < p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 < p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) (x₀ : ℤ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X X' : Ω → ℕ → ℤ) (C : ℝ),
      0 < C ∧
      IsProcessCoupling P
        (nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀)
        (nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀) X X' ∧
      ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop,
        Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ C ≤ ((X' ω t - X ω t : ℤ) : ℝ) := by
  have hr_pos : 0 < p_neg + p_pos := add_pos hneg hpos
  let r_act : unitInterval := ⟨p_neg + p_pos, hr_pos.le, by linarith⟩
  let q_u : unitInterval :=
    ⟨p_pos / (p_neg + p_pos), by positivity, (div_lt_one hr_pos).mpr (by linarith) |>.le⟩
  have hq0 : 0 < (q_u : ℝ) := by dsimp [q_u]; positivity
  have hq1 : (q_u : ℝ) < 1 := (div_lt_one hr_pos).mpr (by linarith)
  let μ_r : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ (bernBoolPMF r_act).toMeasure
  let P : Measure (nonlazySpace × (ℕ → Bool)) := (nonlazyMeasure q_u).prod μ_r
  let X : nonlazySpace × (ℕ → Bool) → ℕ → ℤ := fun p t ↦ x₀ + nlWalk₁ p.1 (actCt p.2 t)
  let X' : nonlazySpace × (ℕ → Bool) → ℕ → ℤ := fun p t ↦ x₀ + nlWalk₂ p.1 (actCt p.2 t)
  have hcp : IsProcessCoupling P (nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀)
      (nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀) X X' :=
    (isProcessCoupling_iff P _ _ X X').mpr ⟨inferInstance,
      Measurable.of_eval fun t ↦ measurable_const.add (measurable_pi_apply_nat
        (measurable_nlWalk₁.comp measurable_fst) ((measurable_actCt t).comp measurable_snd)),
      Measurable.of_eval fun t ↦ measurable_const.add (measurable_pi_apply_nat
        (measurable_nlWalk₂.comp measurable_fst) ((measurable_actCt t).comp measurable_snd)),
      (by
        convert lazyWalk_map_eq_nnWalkMeasure p_neg p_zero p_pos hneg hzero hpos hsum x₀ q_u r_act
          rfl rfl measurable_nlBit₁ (nonlazyMeasure_map_nlBit q_u).1 using 2
        funext p t; dsimp only [X]; rw [nlWalk₁_def]),
      (by
        convert lazyWalk_map_eq_nnWalkMeasure p_neg p_zero p_pos hneg hzero hpos hsum x₀ q_u r_act
          rfl rfl measurable_nlBit₂ (nonlazyMeasure_map_nlBit q_u).2 using 2
        funext p t; dsimp only [X']; rw [nlWalk₂_def])⟩
  obtain ⟨c', C', N₀, hc', _, hN₀⟩ := binomialCouplingPMF_asymptotic q_u hq0 hq1
  let c₀ : ℝ := min c' (1 / 2)
  have h1c_pos : 0 < 1 - c₀ := by linarith [min_le_right c' (1 / 2)]
  have h1c_lt : 1 - c₀ < 1 := by linarith [lt_min hc' (by norm_num : (0 : ℝ) < 1 / 2)]
  obtain ⟨K_L', hKL'⟩ := Filter.eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one
    h1c_pos.le h1c_lt).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 17)))
  let K_L : ℕ := max K_L' 1; have hKL1 : 1 ≤ K_L := le_max_right _ _
  have hKL_pow : (1 - c₀) ^ K_L ≤ 1 / 17 := hKL' K_L (le_max_left _ _)
  let C : ℝ := (K_L : ℝ) + 4
  refine ⟨nonlazySpace × (ℕ → Bool), inferInstance, P, X, X', C, by positivity, hcp, ?_⟩
  let wtProj : ∀ k, ((Fin (blockLen k) → Bool) × (Fin (blockLen k) → Bool)) → ℕ × ℕ :=
    fun k p ↦ (boolWt (blockLen k) p.1, boolWt (blockLen k) p.2)
  have hk_pow : ∀ k : ℕ, k ≤ 2 ^ k := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih => have := Nat.one_le_two_pow (n := k); rw [pow_succ']; omega
  have hbl_eq : ∀ k : ℕ, 1 ≤ k → blockLen k = 2 ^ k := fun k hk ↦ blockLen_eq_two_pow hk
  have h_eval_law : ∀ k, (nonlazyMeasure q_u).map (fun ω₁ : nonlazySpace ↦ ω₁ k) =
      (blockCouplingPMF (blockLen k) q_u).toMeasure := fun k ↦ nonlazyMeasure_map_eval q_u k
  have h_wt_meas : ∀ k, Measurable (fun ω₁ : nonlazySpace ↦ wtProj k (ω₁ k)) := fun k ↦
    (measurable_of_countable (wtProj k)).comp (measurable_pi_apply k)
  have h_wtLaw : ∀ k, (nonlazyMeasure q_u).map (fun ω₁ ↦ wtProj k (ω₁ k)) =
      (binomialCouplingPMF (blockLen k) q_u
        (Nat.ceil (Real.sqrt (blockLen k) / (Real.log (blockLen k)) ^ 2))).toMeasure := fun k ↦ by
    change (nonlazyMeasure q_u).map (wtProj k ∘ fun ω₁ ↦ ω₁ k) = _
    rw [← Measure.map_map (measurable_of_countable (wtProj k)) (measurable_pi_apply k),
      h_eval_law k, PMF.toMeasure_map _ _ (measurable_of_countable _), blockCouplingPMF_map_boolWt]
  let K_F : ℕ := max N₀ 2
  let F : ℕ → Set nonlazySpace := fun k ↦
    {ω₁ | boolWt (blockLen k) (ω₁ k).2 < boolWt (blockLen k) (ω₁ k).1}
  have hae_F : ∀ᵐ ω₁ ∂nonlazyMeasure q_u, ∀ᶠ k in atTop, ω₁ ∉ F k := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ae_notMem_of_bound K_F
      (fun _ ↦ by dsimp only [Function.comp_apply]; positivity)
      (((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
        (add_left_injective K_F)).mul_left (C' / (Real.log 2) ^ 2)) fun k ↦ ?_
    set j := k + K_F; have hj2 : 2 ≤ j := le_trans (le_max_right _ _) (Nat.le_add_left K_F k)
    have hbl_j : blockLen j = 2 ^ j := hbl_eq j (by omega)
    have hj_N₀ : N₀ ≤ blockLen j :=
      (le_max_left N₀ 2).trans ((Nat.le_add_left K_F k).trans (hbl_j ▸ hk_pow j))
    rw [show F j = (fun ω₁ : nonlazySpace ↦ wtProj j (ω₁ j)) ⁻¹' {p : ℕ × ℕ | p.2 < p.1} from rfl,
      ← Measure.map_apply (h_wt_meas j) MeasurableSet.of_discrete, h_wtLaw j, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (((hN₀ (blockLen j) hj_N₀).2).trans_eq ?_)
    dsimp only [Function.comp_apply]
    rw [show Real.log (blockLen j : ℝ) = ((k + K_F : ℕ) : ℝ) * Real.log 2 from by
      rw [hbl_j, Nat.cast_pow, Real.log_pow]; rfl, mul_pow]
    have hkF_ne : (((k + K_F : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hlog2_pos.ne', hkF_ne]
  have hae_supp : ∀ᵐ ω₁ ∂nonlazyMeasure q_u,
      ∀ k, ω₁ k ∈ (blockCouplingPMF (blockLen k) q_u).support := by
    refine ae_all_iff.mpr fun k ↦ ae_iff.mpr ?_
    let s := {p : (Fin (blockLen k) → Bool) × (Fin (blockLen k) → Bool) |
      p ∉ (blockCouplingPMF (blockLen k) q_u).support}
    rw [show {ω₁ : nonlazySpace | ¬ ω₁ k ∈ (blockCouplingPMF (blockLen k) q_u).support} =
        (fun ω₁ : nonlazySpace ↦ ω₁ k) ⁻¹' s from rfl,
      ← Measure.map_apply (measurable_pi_apply k) MeasurableSet.of_discrete, h_eval_law k,
      PMF.toMeasure_apply_fintype]
    exact sum_eq_zero fun p _ ↦ by
      by_cases hp : p ∈ s
      · simp [Set.indicator_of_mem hp, not_not.mp (mt (PMF.mem_support_iff _ _).mpr hp)]
      · simp [Set.indicator_of_notMem hp]
  let w : ℕ → ℕ := fun n ↦ Nat.ceil ((K_L : ℝ) * Real.log (n : ℝ))
  let E' : ∀ k, Set (ℕ × ℕ) := fun k ↦
    {p : ℕ × ℕ | Real.sqrt (blockLen k) / (Real.log (blockLen k)) ^ 2 ≤ (p.2 : ℝ) - p.1}
  let E : ℕ → Set nonlazySpace := fun k ↦ (fun ω₁ ↦ wtProj k (ω₁ k)) ⁻¹' E' k
  let G : ℕ → Set nonlazySpace := fun n ↦ ⋂ k ∈ Ico (n - w n) n, (E k)ᶜ
  have hw_lim : Tendsto (fun n : ℕ ↦ (w n : ℝ) / n) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ (K_L : ℝ) * Real.log (n : ℝ) / n) atTop (𝓝 0) := by
      simpa [mul_div_assoc] using (((isLittleO_log_rpow_rpow_atTop (1 : ℝ)
        zero_lt_one).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).congr fun _ ↦ by
        simp).const_mul (K_L : ℝ)
    refine squeeze_zero' (g := fun n : ℕ ↦ (K_L : ℝ) * Real.log (n : ℝ) / n + 1 / n)
      (eventually_atTop.mpr ⟨1, fun _ _ ↦ by positivity⟩) (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        simpa [add_div] using div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (mul_nonneg
          (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn)))).le (Nat.cast_nonneg n)⟩)
      (by simpa using hlog_div.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  obtain ⟨K_G', hKG'⟩ := eventually_atTop.mp ((hw_lim.eventually (Iic_mem_nhds
    (by norm_num : (0 : ℝ) < 1 / 4))).and (eventually_ge_atTop (4 * K_F + 4)))
  let K_G : ℕ := max K_G' 2
  have hae_G : ∀ᵐ ω₁ ∂nonlazyMeasure q_u, ∀ᶠ n in atTop, ω₁ ∉ G n := by
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h := Real.add_one_le_exp (-1 / 2 : ℝ)
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, neg_div, Real.exp_neg] at h
      nlinarith [mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne']
    have hlog_inv17 : Real.log (1 / 17 : ℝ) ≤ -2 := by
      have h16 : Real.exp 2 < 17 := by
        rw [show (2 : ℝ) = ((4 : ℕ) : ℝ) * (1 / 2 : ℝ) by norm_num, Real.exp_nat_mul]
        linarith [pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 4]
      rw [one_div, Real.log_inv, neg_le_neg_iff]
      exact ((Real.lt_log_iff_exp_lt (by norm_num)).mpr h16).le
    refine ae_notMem_of_bound K_G (fun _ ↦ by dsimp only [Function.comp_apply]; positivity)
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
        (add_left_injective K_G)) fun n ↦ ?_
    set m := n + K_G
    obtain ⟨hm_w, hm_F⟩ := hKG' m ((le_max_left K_G' 2).trans (Nat.le_add_left K_G n))
    have hm2 : 2 ≤ m := (le_max_right K_G' 2).trans (Nat.le_add_left K_G n)
    have hm_pos : (0 : ℝ) < m := by positivity
    have hw_le_m : w m ≤ m :=
      Nat.cast_le (α := ℝ).mp (((div_le_iff₀ hm_pos).mp hm_w).trans (by linarith))
    have hKF_le : K_F ≤ m - w m := by
      have h1 : (w m : ℝ) ≤ m / 4 := by linarith [(div_le_iff₀ hm_pos).mp hm_w]
      have h2 : (4 * K_F : ℝ) ≤ m := by exact_mod_cast (by omega : 4 * K_F ≤ m)
      rw [← Nat.cast_le (α := ℝ), Nat.cast_sub hw_le_m]; linarith
    have hprod_G : nonlazyMeasure q_u (G m) = ∏ k ∈ Ico (m - w m) m, nonlazyMeasure q_u (E k)ᶜ := by
      have hpre : ∀ k, (E k)ᶜ =
          (fun ω₁ : nonlazySpace ↦ ω₁ k) ⁻¹' (wtProj k ⁻¹' (E' k)ᶜ) := fun _ ↦ rfl
      simp_rw [G, hpre, nonlazyMeasure_def]
      exact (iIndepFun_infinitePi (P := fun k ↦ (blockCouplingPMF (blockLen k) q_u).toMeasure)
        fun _ ↦ measurable_id).measure_inter_preimage_eq_mul (Ico (m - w m) m)
        (sets := fun k ↦ wtProj k ⁻¹' (E' k)ᶜ) (fun _ _ ↦ MeasurableSet.of_discrete)
    have hEk_le : ∀ k ∈ Ico (m - w m) m, nonlazyMeasure q_u (E k)ᶜ ≤ ENNReal.ofReal (1 - c₀) :=
      fun k hk ↦ by
        have hkF : K_F ≤ k := hKF_le.trans (mem_Ico.mp hk).1
        have hk_N₀ : N₀ ≤ blockLen k := (le_max_left N₀ 2).trans
          (hkF.trans (hbl_eq k (by have : 2 ≤ K_F := le_max_right _ _; omega) ▸ hk_pow k))
        have hc_E : c₀ ≤ (nonlazyMeasure q_u).real (E k) := by
          rw [show E k = (fun ω₁ : nonlazySpace ↦ wtProj k (ω₁ k)) ⁻¹' E' k from rfl,
            ← map_measureReal_apply (h_wt_meas k) MeasurableSet.of_discrete, h_wtLaw k]
          refine (min_le_left c' (1 / 2)).trans ((hN₀ (blockLen k) hk_N₀).1.trans (measureReal_mono
            fun ⟨a, b⟩ hab ↦ ?_))
          have hab_r : (a : ℝ) + Nat.ceil (Real.sqrt (blockLen k) / (Real.log (blockLen k)) ^ 2) ≤
              (b : ℝ) := by exact_mod_cast (hab : a + _ ≤ b)
          have hceil := Nat.le_ceil (Real.sqrt (blockLen k) / (Real.log (blockLen k)) ^ 2)
          change Real.sqrt (blockLen k) / (Real.log (blockLen k)) ^ 2 ≤ (b : ℝ) - a; linarith
        rw [← ofReal_measureReal (s := (E k)ᶜ),
          measureReal_compl (MeasurableSet.of_discrete.preimage (h_wt_meas k)), probReal_univ]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [hprod_G]; refine (prod_le_prod hEk_le).trans ?_
    rw [prod_const, Nat.card_Ico, Nat.sub_sub_self hw_le_m, ← ENNReal.ofReal_pow h1c_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    calc (1 - c₀) ^ w m = (1 - c₀) ^ ((w m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (1 - c₀) ^ ((K_L : ℝ) * Real.log (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge h1c_pos h1c_lt.le (Nat.le_ceil _)
      _ = ((1 - c₀) ^ K_L) ^ Real.log (m : ℝ) := by rw [Real.rpow_mul h1c_pos.le, Real.rpow_natCast]
      _ ≤ (1 / 17 : ℝ) ^ Real.log (m : ℝ) :=
          Real.rpow_le_rpow (pow_nonneg h1c_pos.le _) hKL_pow hlogm_pos.le
      _ = (m : ℝ) ^ Real.log (1 / 17 : ℝ) := by
          rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hm_pos, mul_comm]
      _ ≤ (m : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) hlog_inv17
      _ = 1 / (m : ℝ) ^ 2 := by rw [Real.rpow_neg hm_pos.le, Real.rpow_two, one_div]
  have hae_P : ∀ᵐ p ∂P, (∀ k, p.1 k ∈ (blockCouplingPMF (blockLen k) q_u).support) ∧
      (∀ᶠ k in atTop, p.1 ∉ F k) ∧ (∀ᶠ n in atTop, p.1 ∉ G n) ∧
      (∀ᶠ t : ℕ in atTop, (r_act : ℝ) / 2 * (t : ℝ) ≤ (actCt p.2 t : ℝ)) := by
    have h1 := (measurePreserving_fst (μ := nonlazyMeasure q_u)
      (ν := μ_r)).quasiMeasurePreserving.ae (hae_supp.and (hae_F.and hae_G))
    have h2 := (measurePreserving_snd (μ := nonlazyMeasure q_u)
      (ν := μ_r)).quasiMeasurePreserving.ae (ae_actCt_ge r_act hr_pos)
    filter_upwards [h1, h2] with p h1p h2p; exact ⟨h1p.1, h1p.2.1, h1p.2.2, h2p⟩
  filter_upwards [hae_P] with ⟨ω₁, ω₂⟩ ⟨hsupp, hF_ev, hG_ev, hact_ev⟩
  obtain ⟨N₁', hN₁'⟩ := eventually_atTop.mp hF_ev; obtain ⟨N₂', hN₂'⟩ := eventually_atTop.mp hG_ev
  let N₁ : ℕ := max N₁' K_F; let N₂ : ℕ := max N₂' (max K_G (2 * N₁ + 2))
  have hmono_blk : ∀ k, N₁ ≤ k → ∀ j : Fin (blockLen k), (ω₁ k).1 j = true → (ω₁ k).2 j = true :=
    fun k hk ↦ blockCouplingPMF_support_mono (hsupp k) (by
      rw [sum_bStep_eq, sum_bStep_eq]
      have hwt_le : boolWt (blockLen k) (ω₁ k).1 ≤ boolWt (blockLen k) (ω₁ k).2 :=
        Nat.le_of_not_lt (hN₁' k ((le_max_left N₁' K_F).trans hk))
      omega)
  let D₀ : ℝ := ((nlWalk₂ ω₁ (blockStart N₁) - nlWalk₁ ω₁ (blockStart N₁) : ℤ) : ℝ)
  let C_blk : ℝ := 2 * Real.sqrt ((r_act : ℝ) / 4) *
    (Real.exp (1 / 2) * (Real.log 2)⁻¹ ^ ((K_L : ℝ) / 2))⁻¹
  have hC_blk_pos : 0 < C_blk := by dsimp only [C_blk]; have : 0 < (r_act : ℝ) := hr_pos; positivity
  have hrate1 : ∀ᶠ t : ℕ in atTop,
      (Real.log (t : ℝ)) ^ ((K_L : ℝ) / 2 + 2) / (Real.log (t : ℝ)) ^ C ≤ C_blk / 2 :=
    (((tendsto_rpow_neg_atTop (by dsimp [C]; linarith [show (1 : ℝ) ≤ K_L by exact_mod_cast hKL1] :
        0 < C - ((K_L : ℝ) / 2 + 2))).comp (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop)).congr' ((eventually_ge_atTop 2).mono fun t ht ↦ by
        dsimp only [Function.comp_apply]; rw [neg_sub, Real.rpow_sub
          (Real.log_pos (by exact_mod_cast (by omega : 1 < t)))])).eventually (Iic_mem_nhds
        (by positivity))
  have hrate2 : ∀ᶠ t : ℕ in atTop,
      |D₀| + 1 ≤ (C_blk / 2) * (Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ ((K_L : ℝ) / 2 + 2)) := by
    have hinv : Tendsto (fun t : ℕ ↦
        (Real.log (t : ℝ)) ^ ((K_L : ℝ) / 2 + 2) / (t : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_rpow_atTop ((K_L : ℝ) / 2 + 2) (by norm_num)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
    refine ((hinv.eventually (Iic_mem_nhds (div_pos (half_pos hC_blk_pos)
      (by positivity : 0 < |D₀| + 1)))).and (eventually_ge_atTop 2)).mono fun t ⟨ht_le, ht2⟩ ↦ ?_
    have hlogt : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    have hrpow : 0 < (Real.log (t : ℝ)) ^ ((K_L : ℝ) / 2 + 2) := Real.rpow_pos_of_pos hlogt _
    have hsqt : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [← Real.sqrt_eq_rpow, div_le_div_iff₀ hsqt (by positivity : 0 < |D₀| + 1)] at ht_le
    rw [← mul_div_assoc, le_div_iff₀ hrpow]; linarith [ht_le]
  have hact_large : ∀ᶠ t : ℕ in atTop,
      max (blockStart N₂) (max (blockStart N₁) 2) ≤ actCt ω₂ t :=
    (hact_ev.and ((tendsto_natCast_atTop_atTop.const_mul_atTop
      (by positivity : 0 < (r_act : ℝ) / 2)).eventually_ge_atTop
        (max (blockStart N₂) (max (blockStart N₁) 2) : ℝ))).mono fun t ⟨ht1, ht2⟩ ↦ by
      exact_mod_cast ht2.trans ht1
  filter_upwards [hact_ev, hact_large, hrate1, hrate2, eventually_ge_atTop 2] with
      t hact_t hN_large hr1 hr2 ht2
  set N := actCt ω₂ t; set n := blockK N
  have hN_ge2 : 2 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN_large)
  have hN_geN₂ : blockStart N₂ ≤ N := (le_max_left _ _).trans hN_large
  have hN_geN₁ : blockStart N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN_large)
  have hn_geN₂ : N₂ ≤ n := by_contra fun hlt ↦ by
    have h1 : N < blockStart (n + 1) := by rw [blockStart_succ]; exact (blockK_spec N).2
    have h2 : blockStart (n + 1) ≤ blockStart N₂ := blockStart_mono (not_le.mp hlt); omega
  have hn_geKG : K_G ≤ n := (le_max_left _ _).trans ((le_max_right N₂' _).trans hn_geN₂)
  obtain ⟨hn_w, _⟩ := hKG' n (le_trans (le_max_left K_G' 2) hn_geKG)
  have hnotG : ω₁ ∉ G n := hN₂' n ((le_max_left _ _).trans hn_geN₂)
  simp only [G, Set.mem_iInter, not_forall, Set.mem_compl_iff, not_not] at hnotG
  obtain ⟨k, hk_ico, hω₁E⟩ := hnotG
  have hk_lt : k < n := (mem_Ico.mp hk_ico).2; have hk_ge_sub : n - w n ≤ k := (mem_Ico.mp hk_ico).1
  have hk_geN₁ : N₁ ≤ k := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 : (w n : ℝ) ≤ n / 4 := by linarith [(div_le_iff₀ hn_pos).mp hn_w]
    have h2N : (2 * N₁ : ℝ) ≤ n := by
      exact_mod_cast le_trans (by omega)
        ((le_max_right _ _).trans ((le_max_right N₂' _).trans hn_geN₂))
    have hw_le_n : w n ≤ n := Nat.cast_le (α := ℝ).mp (by linarith)
    have : N₁ ≤ n - w n := by rw [← Nat.cast_le (α := ℝ), Nat.cast_sub hw_le_n]; linarith
    omega
  have hk2 : 2 ≤ k := (le_max_right N₀ 2).trans ((le_max_right N₁' K_F).trans hk_geN₁)
  have hbl_k : blockLen k = 2 ^ k := hbl_eq k (by omega)
  have hbl_le_t : blockLen k ≤ t := by
    have h1 : blockStart (k + 1) ≤ blockStart n := blockStart_mono hk_lt
    have h2 : blockStart n ≤ N := (blockK_spec N).1; have h3 : N ≤ t := actCt_le ω₂ t
    have h4 : blockLen k ≤ blockStart (k + 1) := by rw [blockStart_succ]; exact Nat.le_add_left _ _
    omega
  have h2n_le_N : 2 ^ n ≤ N := by
    rw [← blockStart_eq_two_pow (by omega : 1 ≤ n)]; exact (blockK_spec N).1
  have hN_lt_2n : N < 2 ^ (n + 1) := by
    have h := (blockK_spec N).2
    rwa [← blockStart_succ, blockStart_eq_two_pow (by omega : 1 ≤ n + 1)] at h
  have h2n_ge_t : (r_act : ℝ) / 4 * (t : ℝ) ≤ (2 ^ n : ℝ) := by
    have h1 : (N : ℝ) ≤ 2 * (2 ^ n : ℝ) := by
      exact_mod_cast (hN_lt_2n.trans_eq (by rw [pow_succ'])).le
    linarith [hact_t]
  have h2k_sqrt_lb := srw_block_lower_bound hr_pos K_L k n (w n) t ht2 hk2 hbl_k hbl_le_t
    (by omega : 1 ≤ n) (h2n_le_N.trans (actCt_le ω₂ t)) h2n_ge_t (by omega)
    (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))))
  have hwalk_step1 := nlWalk_diff_mono_of_block_le hmono_blk
    ((blockStart_mono hk_geN₁).trans (blockStart_mono (Nat.le_succ k)))
    ((blockStart_mono hk_lt).trans (blockK_spec N).1)
  have hwalk_step0 := nlWalk_diff_mono_of_block_le hmono_blk le_rfl (blockStart_mono hk_geN₁)
  have hwalk_succ := nlWalk_blockStart_succ ω₁ k
  have hwt_diff : ((∑ j : Fin (blockLen k), bStep ((ω₁ k).2 j) -
        ∑ j : Fin (blockLen k), bStep ((ω₁ k).1 j) : ℤ) : ℝ) =
      2 * ((boolWt (blockLen k) (ω₁ k).2 : ℝ) - boolWt (blockLen k) (ω₁ k).1) := by
    rw [sum_bStep_eq, sum_bStep_eq]; push_cast; ring
  have hE2 : 2 * Real.sqrt (blockLen k : ℝ) / (Real.log (blockLen k : ℝ)) ^ 2 ≤
      2 * ((boolWt (blockLen k) (ω₁ k).2 : ℝ) - boolWt (blockLen k) (ω₁ k).1) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hω₁E (by norm_num)
  have hdiff_lb : D₀ + C_blk * (Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ ((K_L : ℝ) / 2 + 2)) ≤
      ((X' (ω₁, ω₂) t - X (ω₁, ω₂) t : ℤ) : ℝ) := by
    rw [show ((X' (ω₁, ω₂) t - X (ω₁, ω₂) t : ℤ) : ℝ) = ((nlWalk₂ ω₁ N - nlWalk₁ ω₁ N : ℤ) : ℝ) by
      dsimp only [X', X, N]; push_cast; ring]
    have h1r : ((nlWalk₂ ω₁ (blockStart k) - nlWalk₁ ω₁ (blockStart k) : ℤ) : ℝ) +
        ((∑ j : Fin (blockLen k), bStep ((ω₁ k).2 j) -
          ∑ j : Fin (blockLen k), bStep ((ω₁ k).1 j) : ℤ) : ℝ) ≤
        ((nlWalk₂ ω₁ N - nlWalk₁ ω₁ N : ℤ) : ℝ) := by
      exact_mod_cast (by linarith [hwalk_step1, hwalk_succ.1, hwalk_succ.2] :
        nlWalk₂ ω₁ (blockStart k) - nlWalk₁ ω₁ (blockStart k) +
          (∑ j : Fin (blockLen k), bStep ((ω₁ k).2 j) -
            ∑ j : Fin (blockLen k), bStep ((ω₁ k).1 j)) ≤ nlWalk₂ ω₁ N - nlWalk₁ ω₁ N)
    have h0r : D₀ ≤ ((nlWalk₂ ω₁ (blockStart k) - nlWalk₁ ω₁ (blockStart k) : ℤ) : ℝ) := by
      dsimp only [D₀]; exact_mod_cast hwalk_step0
    linarith [h2k_sqrt_lb, hE2, hwt_diff, h1r, h0r]
  have hhalf_lb : (C_blk / 2) * (Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ ((K_L : ℝ) / 2 + 2)) ≤
      ((X' (ω₁, ω₂) t - X (ω₁, ω₂) t : ℤ) : ℝ) :=
    (by linarith [(abs_le.mp (le_trans (by linarith : |D₀| ≤ |D₀| + 1) hr2)).1] :
      _ ≤ D₀ + C_blk * _).trans hdiff_lb
  have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have hrpow_t_pos : 0 < (Real.log (t : ℝ)) ^ ((K_L : ℝ) / 2 + 2) :=
    Real.rpow_pos_of_pos hlogt_pos _
  have hC_pos : 0 < (Real.log (t : ℝ)) ^ C := Real.rpow_pos_of_pos hlogt_pos _
  refine le_trans ?_ hhalf_lb
  calc Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ C
      = ((Real.log (t : ℝ)) ^ ((K_L : ℝ) / 2 + 2) / (Real.log (t : ℝ)) ^ C) *
          (Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ ((K_L : ℝ) / 2 + 2)) := by
        field_simp [hrpow_t_pos.ne', hC_pos.ne']
    _ ≤ (C_blk / 2) * (Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ ((K_L : ℝ) / 2 + 2)) :=
        mul_le_mul_of_nonneg_right hr1 (div_nonneg (Real.sqrt_nonneg _) hrpow_t_pos.le)

/-- Quantitative monotone coupling (`permuted-RW-20.tex`, Lemma `\ref{lem:SRW-coupling}`,
lines 765–812): any non-trivial nearest-neighbor random walk `(X_t)` on `ℤ` admits a coupling
`(X_t, X'_t)` with a copy of itself and a constant `C > 0` such that almost surely
`X'_t - X_t ≥ √t / (log t)^C` for all sufficiently large `t`. -/
theorem lem_srw_coupling.{u} (p_neg p_zero p_pos : ℝ)
    (hneg : 0 < p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 < p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) (x₀ : ℤ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X X' : Ω → ℕ → ℤ) (C : ℝ),
      0 < C ∧
      IsProcessCoupling P
        (nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀)
        (nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀) X X' ∧
      ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop,
        Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ C ≤ ((X' ω t - X ω t : ℤ) : ℝ) := by
  obtain ⟨Ω₀, _, P₀, X₀, X'₀, C, hC, hcp₀, hae₀⟩ :=
    lem_srw_coupling_zero p_neg p_zero p_pos hneg hzero hpos hsum x₀
  obtain ⟨hP₀, hX₀_m, hX'₀_m, hX₀_law, hX'₀_law⟩ := (isProcessCoupling_iff P₀ _ _ X₀ X'₀).mp hcp₀
  let ms : MeasurableSpace (ULift.{u} Ω₀) := MeasurableSpace.comap ULift.down inferInstance
  let : MeasurableSpace (ULift.{u} Ω₀) := ms
  have hup_m : Measurable (ULift.up : Ω₀ → ULift.{u} Ω₀) :=
    measurable_iff_comap_le.mpr fun _ ⟨_, ⟨s, hs, hus⟩, hut⟩ ↦ by subst hut; subst hus; exact hs
  have hdown_m : Measurable (ULift.down : ULift.{u} Ω₀ → Ω₀) := comap_measurable _
  let P : Measure (ULift.{u} Ω₀) := P₀.map ULift.up
  have hdown_mp : MeasurePreserving ULift.down P P₀ :=
    ⟨hdown_m, by
      change (P₀.map (ULift.up : Ω₀ → ULift.{u} Ω₀)).map ULift.down = P₀
      rw [Measure.map_map hdown_m hup_m]
      exact Measure.map_id⟩
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_iff.mpr (by
      rw [Measure.map_apply hup_m MeasurableSet.univ, Set.preimage_univ, measure_univ])
  let X : ULift.{u} Ω₀ → ℕ → ℤ := fun ω ↦ X₀ ω.down
  let X' : ULift.{u} Ω₀ → ℕ → ℤ := fun ω ↦ X'₀ ω.down
  have hcp : IsProcessCoupling P
      (nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀)
      (nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀) X X' :=
    (isProcessCoupling_iff P _ _ X X').mpr ⟨hP, hX₀_m.comp hdown_m, hX'₀_m.comp hdown_m,
      by
        change P.map (X₀ ∘ ULift.down) = _
        rw [← Measure.map_map hX₀_m hdown_m, hdown_mp.map_eq, hX₀_law],
      by
        change P.map (X'₀ ∘ ULift.down) = _
        rw [← Measure.map_map hX'₀_m hdown_m, hdown_mp.map_eq, hX'₀_law]⟩
  exact ⟨ULift.{u} Ω₀, ms, P, X, X', C, hC, hcp, hdown_mp.quasiMeasurePreserving.ae hae₀⟩

end LazyCoupling

end Papers.arxiv_2302_00760
