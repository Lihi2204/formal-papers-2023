module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wolfgang König and Charles Kwofie,
"The throughput in multi-channel (slotted) ALOHA: large deviations and analysis of bad events",
arXiv:2301.08180 (v1), https://arxiv.org/abs/2301.08180.
Original paper copyright (c) 2023 Wolfgang König and Charles Kwofie, licensed under Creative
Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied.
See Papers/arxiv_2301_08180/README.md. -/

public import PaperLib.Probability.LargeDeviations.Basic
public import Papers.arxiv_2301_08180.Defs
public import TauCeti.Probability.LargeDeviations.Basic

import PaperLib.Probability.LargeDeviations.InverseContraction
import Mathlib.Analysis.SpecialFunctions.Stirling
import Papers.arxiv_2301_08180.IBRateEquivalence
import Papers.arxiv_2301_08180.StirlingRates
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Multinomial.Basic
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Global-Rule Radon–Nikodym LDP Engine at `p = 1`

Local ball upper and lower bounds (`globalAloha_one_hub` and `globalAloha_one_hlow`) for the
global-rule ALOHA Radon–Nikodym LDP engine in the deterministic-attempt regime `p = 1`, together
with the shared reference-measure upper-bound helpers (`exists_ref_eps_of_neg_lt` and
`refMeasure_closedBall_ub`), for Wolfgang König and Charles Kwofie, *The throughput in
multi-channel (slotted) ALOHA: large deviations and analysis of bad events* (`arXiv:2301.08180v1`,
`main.tex`). All results are proved under standard Lean axioms.

## Main declarations

- `exists_ref_eps_of_neg_lt`: extracts a finite reference-rate cutoff and slack below a strict
  upper bound on `-(I_ref + ex)`.
- `refMeasure_closedBall_ub`: exponential upper bound on closed balls under the reference LDP.
- `globalAloha_one_hub`: local ball upper bound for the global-rule RN transform at `p = 1`.
- `globalAloha_one_hlow`: local ball lower bound for the global-rule RN transform at `p = 1`,
  proved via finite-support KL approximation and exact Poisson type-class counting.

## Source correspondence

- `main.tex`, `§2.2` (global-rule Radon–Nikodym proof at `p = 1`).
-/

public section
noncomputable section
open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory
namespace Papers.arxiv_2301_08180

/-! ### 1. Shared Reference-Measure Upper-Bound Helpers -/

/-- Given `-(I_ref + ex) < z` with `0 ≤ ex`, extracts a finite threshold `r_ref ≥ 0` and slack
`ε > 0` such that either `r_ref = 0` or `ENNReal.ofReal r_ref < I_ref`, while
`-(r_ref + ex - 2 * ε) < z`. -/
theorem exists_ref_eps_of_neg_lt {I_ref : ℝ≥0∞} {ex z : ℝ} (hex : 0 ≤ ex)
    (hz : -((I_ref + ENNReal.ofReal ex : ℝ≥0∞) : EReal) < (z : EReal)) :
    ∃ r_ref ε : ℝ, 0 ≤ r_ref ∧ 0 < ε ∧
      (r_ref = 0 ∨ ENNReal.ofReal r_ref < I_ref) ∧ -(r_ref + ex - 2 * ε) < z := by
  by_cases hI0 : I_ref = 0
  · rw [hI0, zero_add, EReal.coe_ennreal_ofReal, max_eq_left hex, ← EReal.coe_neg,
      EReal.coe_lt_coe_iff] at hz
    exact ⟨0, (z + ex) / 3, le_rfl, by linarith, Or.inl rfl, by linarith⟩
  · have hIpos : 0 < I_ref := pos_iff_ne_zero.mpr hI0
    have hneg : (-z : EReal) < ((I_ref + ENNReal.ofReal ex : ℝ≥0∞) : EReal) := by
      rw [← EReal.neg_lt_neg_iff, neg_neg]
      simpa using hz
    rcases eq_top_or_lt_top I_ref with rfl | hfin
    · exact ⟨max (|z| + 1) 1, 1 / 4, by positivity, by norm_num, Or.inr ENNReal.ofReal_lt_top,
        by linarith [le_max_left (|z| + 1) 1, neg_le_abs z]⟩
    · lift I_ref to ℝ≥0 using hfin.ne with I_nn hI_nn
      have hI_pos : 0 < (I_nn : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hIpos)
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add I_nn.coe_nonneg hex,
        EReal.coe_ennreal_ofReal, max_eq_left (add_nonneg I_nn.coe_nonneg hex),
        ← EReal.coe_neg, EReal.coe_lt_coe_iff] at hneg
      let ε : ℝ := min ((I_nn : ℝ) + ex + z) (I_nn : ℝ) / 4
      have hε : 0 < ε := div_pos (lt_min (by linarith) hI_pos) (by norm_num)
      refine ⟨(I_nn : ℝ) - ε, ε,
        by dsimp [ε]; linarith [min_le_right ((I_nn : ℝ) + ex + z) (I_nn : ℝ)],
        hε, Or.inr ?_, by dsimp [ε]; linarith [min_le_left ((I_nn : ℝ) + ex + z) (I_nn : ℝ)]⟩
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hI_pos).mpr (by linarith)

/-- Exponential upper bound on closed balls under a reference sequence of probability measures
satisfying an LDP at speed `N⁻¹`. -/
theorem refMeasure_closedBall_ub {W : Type*} [NormedAddCommGroup W]
    [MeasurableSpace W] {Q : ℕ → Measure (ℝ × W)} {I_ref : ℝ × W → ℝ≥0∞}
    (hQ_prob : ∀ N, IsProbabilityMeasure (Q N))
    (hLDP_Q : HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) Q I_ref)
    {x : ℝ × W} {δ r_ref ε : ℝ} (hr0 : 0 ≤ r_ref) (hε : 0 < ε)
    (hcase : r_ref = 0 ∨ Metric.closedBall x δ ⊆ {y | ENNReal.ofReal r_ref < I_ref y}) :
    ∀ᶠ N : ℕ in atTop,
      Q N (Metric.closedBall x δ) ≤ ENNReal.ofReal (Real.exp ((N : ℝ) * (-r_ref + ε))) := by
  rcases hcase with rfl | hsub
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N _
    have := hQ_prob N
    exact (measure_mono (Set.subset_univ _)).trans (by
      rw [measure_univ]; exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by positivity)))
  · have hinf_ge : ENNReal.ofReal r_ref ≤ ⨅ y ∈ Metric.closedBall x δ, I_ref y :=
      le_iInf₂ fun y hy ↦ (hsub hy).le
    have hup : limsup (fun N : ℕ ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) *
        ENNReal.log (Q N (Metric.closedBall x δ))) atTop < ((-r_ref + ε : ℝ) : EReal) := by
      refine (hLDP_Q.upper_bound _ Metric.isClosed_closedBall).trans_lt ?_
      have h1 : -((⨅ y ∈ Metric.closedBall x δ, I_ref y : ℝ≥0∞) : EReal) ≤ (-r_ref : EReal) := by
        simpa [EReal.coe_ennreal_ofReal, max_eq_left hr0] using
          EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_ge)
      exact h1.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_lt_of_limsup_lt hup] with N hN hlt
    have hev := (mul_ennrealLog_le_coe_iff (inv_pos.mpr (Nat.cast_pos.mpr hN))).mp hlt.le
    simpa [NNReal.coe_inv, NNReal.coe_natCast, div_eq_mul_inv, inv_inv, mul_comm (N : ℝ)] using hev

/-! ### 2. Stirling Bounds, Poisson Type-Class Probability, and Finite-Support KL Approximation -/

private lemma le_log_factorial_self_mul_log_sub' (n : ℕ) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hst := Stirling.le_log_factorial_stirling hn.ne'
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
    have hlogpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
    linarith

private lemma log_factorial_le_self_mul_log_sub_add' (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (max (n : ℝ) 1) / 2 + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hant := Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
    simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add] at hant
    rw [Stirling.log_stirlingSeq_formula (m + 1), Stirling.stirlingSeq_one] at hant
    have h1 : Real.log (Real.exp 1 / Real.sqrt 2) = 1 - Real.log 2 / 2 := by
      rw [Real.log_div (Real.exp_pos 1).ne' (Real.sqrt_ne_zero'.mpr (by positivity)),
        Real.log_exp, Real.log_sqrt (by positivity)]
    have h2 : Real.log (2 * ((m + 1 : ℕ) : ℝ)) = Real.log 2 + Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_mul (by positivity) (by positivity)
    have h3 : Real.log (((m + 1 : ℕ) : ℝ) / Real.exp 1) =
        Real.log ((m + 1 : ℕ) : ℝ) - 1 := by
      rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    rw [h1, h2, h3] at hant
    rw [max_eq_left (Nat.one_le_cast.mpr (Nat.succ_pos m))]
    nlinarith [show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by positivity]

private lemma pi_poisson_type_class_real {M K : ℕ} {r : ℝ≥0} (c : ℕ → ℕ)
    (hc : ∑ k ∈ Finset.Iic K, c k = M) :
    (Measure.pi fun _ : Fin M ↦ poissonMeasure r).real
        {z : Fin M → ℕ | (∀ j, z j ≤ K) ∧
          ∀ k ∈ Finset.Iic K, (Finset.univ.filter fun j ↦ z j = k).card = c k} =
      ((M.factorial : ℝ) / ∏ k ∈ Finset.Iic K, ((c k).factorial : ℝ)) *
        ∏ k ∈ Finset.Iic K, ((poissonMeasure r).real {k}) ^ (c k) := by
  let S_type : Set (Fin M → ℕ) :=
    {z | (∀ j, z j ≤ K) ∧ ∀ k ∈ Finset.Iic K, (Finset.univ.filter fun j ↦ z j = k).card = c k}
  let f : (Fin M → Fin (K + 1)) → (Fin M → ℕ) := fun z j ↦ (z j).1
  let c_fin : Fin (K + 1) → ℕ := fun k ↦ c k.1
  let T_fin : Set (Fin M → Fin (K + 1)) :=
    {z | (fun k ↦ (Finset.univ.filter fun j ↦ z j = k).card) = c_fin}
  have hf_inj : Function.Injective f := fun _ _ h ↦ funext fun j ↦ Fin.ext (congrFun h j)
  have hf_img : f '' T_fin = S_type := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, T_fin, S_type, f, c_fin]
    constructor
    · rintro ⟨z', hz', rfl⟩
      refine ⟨fun j ↦ Nat.lt_succ_iff.mp (z' j).2, fun k hk ↦ ?_⟩
      simpa [Fin.ext_iff] using congrFun hz' ⟨k, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp hk)⟩
    · rintro ⟨hzK, hzc⟩
      refine ⟨fun j ↦ ⟨z j, Nat.lt_succ_iff.mpr (hzK j)⟩, funext fun k ↦ ?_,
        funext fun _ ↦ rfl⟩
      simpa [Fin.ext_iff] using hzc k.1 (Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp k.2))
  let F_fin : Finset (Fin M → Fin (K + 1)) := Finset.univ.filter fun z ↦ z ∈ T_fin
  have hT_fin_coe : (F_fin : Set (Fin M → Fin (K + 1))) = T_fin := by ext z; simp [F_fin]
  let F_type : Finset (Fin M → ℕ) := F_fin.image f
  have hS_type_coe : (F_type : Set (Fin M → ℕ)) = S_type := by
    rw [Finset.coe_image, hT_fin_coe, hf_img]
  let s₀ : Convexity.StdSimplex ℝ≥0 (Fin (K + 1)) :=
    { weights := Finsupp.equivFunOnFinite.symm fun _ ↦ ((K + 1 : ℕ) : ℝ≥0)⁻¹
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp [Finset.sum_const] }
  have hc_fin_sum : ∑ k : Fin (K + 1), c_fin k = M := by
    dsimp [c_fin]; rw [Fin.sum_univ_eq_sum_range, Nat.range_succ_eq_Iic, hc]
  let u_pi : Measure (Fin M → Fin (K + 1)) := Measure.pi fun _ : Fin M ↦ categoricalMeasure s₀
  have hfin_sum : ∀ {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
      (μ : Measure α) [IsFiniteMeasure μ] (F : Finset α),
      μ.real (F : Set α) = ∑ z ∈ F, μ.real {z} := by
    intro α _ _ μ _ F
    rw [Measure.real_def, show (F : Set α) = ⋃ x ∈ F, {x} by ext x; simp,
      measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rfl
  have hu_sing : ∀ z : Fin M → Fin (K + 1),
      u_pi.real {z} = (((K + 1 : ℕ) : ℝ)⁻¹) ^ M := fun z ↦ by
    rw [Measure.real_def, Measure.pi_singleton]
    simp [categoricalMeasure_singleton, s₀, ENNReal.toReal_pow, ENNReal.toReal_add]
  have hu_T_sum : u_pi.real T_fin = (F_fin.card : ℝ) * (((K + 1 : ℕ) : ℝ)⁻¹) ^ M := by
    rw [← hT_fin_coe, hfin_sum u_pi F_fin]
    simp_rw [hu_sing, Finset.sum_const, nsmul_eq_mul]
  have hu_mult : u_pi.real T_fin =
      ((M.factorial : ℝ) / ∏ k : Fin (K + 1), ((c_fin k).factorial : ℝ)) *
        (((K + 1 : ℕ) : ℝ)⁻¹) ^ M := by
    have hmap := congrArg (fun μ : Measure (Fin (K + 1) → ℕ) ↦ μ.real {c_fin})
      (TauCeti.Probability.map_card_filter_pi_categoricalMeasure (J := Fin M) s₀)
    rw [Measure.real_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      show ((fun x i ↦ (Finset.univ.filter fun j ↦ x j = i).card) ⁻¹' {c_fin}) = T_fin from rfl,
      ← Measure.real_def, Fintype.card_fin, multinomialMeasure_real_singleton,
      ite_eq_left_iff.mpr fun h ↦ absurd hc_fin_sum h] at hmap
    simpa [u_pi, s₀, Finset.prod_pow_eq_pow_sum, hc_fin_sum] using hmap
  have hpow_pos : (0 : ℝ) < (((K + 1 : ℕ) : ℝ)⁻¹) ^ M :=
    pow_pos (inv_pos.mpr (by positivity)) M
  have hF_card : (F_type.card : ℝ) =
      (M.factorial : ℝ) / ∏ k ∈ Finset.Iic K, ((c k).factorial : ℝ) := by
    rw [Finset.card_image_of_injective F_fin hf_inj,
      mul_right_cancel₀ hpow_pos.ne' (hu_T_sum.symm.trans hu_mult)]
    dsimp [c_fin]
    rw [Fin.prod_univ_eq_prod_range (fun k ↦ ((c k).factorial : ℝ)) (K + 1),
      Nat.range_succ_eq_Iic]
  have hpi_sing : ∀ z ∈ F_type,
      (Measure.pi fun _ : Fin M ↦ poissonMeasure r).real {z} =
        ∏ k ∈ Finset.Iic K, ((poissonMeasure r).real {k}) ^ (c k) := by
    intro z hz
    have hzS : z ∈ S_type := hS_type_coe ▸ Finset.mem_coe.mpr hz
    rw [Measure.real_def, Measure.pi_singleton, ENNReal.toReal_prod]
    simp_rw [← Measure.real_def]
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Iic K) (g := z)
      (fun j _ ↦ Finset.mem_Iic.mpr (hzS.1 j))]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.prod_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]), Finset.prod_const,
      hzS.2 k hk]
  change (Measure.pi fun _ : Fin M ↦ poissonMeasure r).real S_type = _
  rw [← hS_type_coe, hfin_sum _ F_type, Finset.sum_congr rfl hpi_sing, Finset.sum_const,
    nsmul_eq_mul, hF_card]

private lemma fintype_measure_integral {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (ρ : Measure ℕ) [IsFiniteMeasure ρ] (K : ℕ)
    (hsupp : ∀ k > K, ρ {k} = 0) (g : ℕ → W) :
    Integrable g ρ ∧ ∫ k, g k ∂ρ = ∑ k ∈ Finset.Iic K, ρ.real {k} • g k := by
  have hsum : ρ = ∑ k ∈ Finset.Iic K, ρ {k} • Measure.dirac k := by
    refine Measure.ext_of_singleton fun m ↦ ?_
    have hfin_apply : ∀ (s : Finset ℕ) (f : ℕ → Measure ℕ) (A : Set ℕ),
        (∑ k ∈ s, f k) A = ∑ k ∈ s, f k A := by
      intro s f A
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hks ih => simp [Finset.sum_insert hks, add_apply, ih]
    rw [hfin_apply]
    by_cases hm : m ≤ K
    · rw [Finset.sum_eq_single m (fun k _ hkm ↦ by simp [smul_apply, hkm])
        (fun hm' ↦ absurd (Finset.mem_Iic.mpr hm) hm')]
      simp [smul_apply]
    · rw [Finset.sum_eq_zero (fun k hk ↦ by
        have : k ≠ m := fun h ↦ hm (h ▸ Finset.mem_Iic.mp hk)
        simp [smul_apply, this])]
      exact hsupp m (Nat.lt_of_not_ge hm)
  have hint_k : ∀ k ∈ Finset.Iic K, Integrable g (ρ {k} • Measure.dirac k) := fun k _ ↦
    (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _)
  refine ⟨by rw [hsum]; exact integrable_finsetSum_measure.mpr hint_k, ?_⟩
  conv_lhs => rw [hsum]
  rw [integral_finsetSum_measure hint_k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, Measure.real_def]

private lemma nat_measure_Iic_eq_univ {ρ : Measure ℕ} (K : ℕ) (hsupp : ∀ k > K, ρ {k} = 0) :
    ρ (Finset.Iic K : Set ℕ) = ρ Set.univ := by
  have hcompl : ρ (Finset.Iic K : Set ℕ)ᶜ = 0 := by
    rw [← Measure.sum_smul_dirac ρ, Measure.sum_apply _ MeasurableSet.of_discrete,
      tsum_eq_zero_iff]
    intro k
    by_cases hk : k ≤ K
    · simp [hk]
    · simp [hsupp k (Nat.lt_of_not_ge hk)]
  have hadd := measure_add_measure_compl (μ := ρ) (s := (Finset.Iic K : Set ℕ)) .of_discrete
  rwa [hcompl, add_zero] at hadd

private lemma fintype_klDiv_poisson_eq (ρ : Measure ℕ) [IsProbabilityMeasure ρ] {r : ℝ≥0}
    (hr : 0 < r) (K : ℕ) (hsupp : ∀ k > K, ρ {k} = 0) :
    klDiv ρ (poissonMeasure r) = ENNReal.ofReal (∑ k ∈ Finset.Iic K,
      ρ.real {k} * Real.log (ρ.real {k} / (poissonMeasure r).real {k})) := by
  let π := poissonMeasure r
  have hπ_pos : ∀ k : ℕ, 0 < π.real {k} := fun k ↦ poissonMeasure_real_singleton_pos k hr
  have hπ_ne : ∀ k : ℕ, π {k} ≠ 0 := fun k h0 ↦ (hπ_pos k).ne' (by simp [Measure.real, h0])
  have htsum := klDiv_nat_eq_tsum_of_support ρ π Set.univ (by simp) (by simp) (fun k _ ↦ hπ_ne k)
  let g : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (klFun (ρ.real {k} / π.real {k})) * π {k}
  have hg_eq : klDiv ρ π = ∑' k : ℕ, g k := by rw [htsum]; exact (Equiv.Set.univ ℕ).tsum_eq g
  have hsplit := CompleteLattice.summable.tsum_add_tsum_compl (f := g) (s := (Finset.Iic K : Set ℕ))
    CompleteLattice.summable
  rw [Finset.tsum_subtype' (Finset.Iic K) g] at hsplit
  have hcompl : (∑' k : ((Finset.Iic K : Set ℕ)ᶜ : Set ℕ), g k) = π (Finset.Iic K : Set ℕ)ᶜ := by
    have hsub : ∀ k : ((Finset.Iic K : Set ℕ)ᶜ : Set ℕ), g k = π {k.1} := fun k ↦ by
      have hk : K < k.1 := not_le.mp (by simpa using k.2)
      simp [g, Measure.real_def, hsupp k.1 hk, klFun_zero]
    rw [tsum_congr hsub, tsum_subtype ((Finset.Iic K : Set ℕ)ᶜ) (fun j ↦ π {j}),
      ← Measure.sum_smul_dirac π, Measure.sum_apply _ MeasurableSet.of_discrete]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k ∈ Set.Ioi K <;> simp [hk]
  have hg_fin : ∀ k ∈ Finset.Iic K,
      g k = ENNReal.ofReal (klFun (ρ.real {k} / π.real {k}) * π.real {k}) := fun k _ ↦ by
    dsimp [g]; rw [← ofReal_measureReal (measure_ne_top π {k}),
      ← ENNReal.ofReal_mul (klFun_nonneg (div_nonneg measureReal_nonneg (hπ_pos k).le))]
  have hkl_id : ∀ k ∈ Finset.Iic K, klFun (ρ.real {k} / π.real {k}) * π.real {k} =
      ρ.real {k} * Real.log (ρ.real {k} / π.real {k}) - ρ.real {k} + π.real {k} := fun k _ ↦ by
    have hp := (hπ_pos k).ne'; rw [klFun_apply]; field_simp; ring
  have hsum_ρ : (∑ k ∈ Finset.Iic K, ρ.real {k}) = 1 := by
    rw [sum_measureReal_singleton, Measure.real_def,
      nat_measure_Iic_eq_univ K hsupp, measure_univ, ENNReal.toReal_one]
  have hsum_π : (∑ k ∈ Finset.Iic K, π.real {k}) + π.real (Finset.Iic K : Set ℕ)ᶜ = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_Iic, Measure.real_def, Measure.real_def,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl MeasurableSet.of_discrete, measure_univ, ENNReal.toReal_one]
  rw [hg_eq, ← hsplit, hcompl, Finset.sum_congr rfl hg_fin,
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg
      (klFun_nonneg (div_nonneg measureReal_nonneg (hπ_pos k).le)) measureReal_nonneg),
    ← ofReal_measureReal (measure_ne_top _ _),
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (klFun_nonneg (div_nonneg measureReal_nonneg (hπ_pos k).le)) measureReal_nonneg)
      measureReal_nonneg]
  congr 1
  simp_rw [Finset.sum_congr rfl hkl_id, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_ρ]
  linarith

private lemma exists_fintype_prob_approx {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (a_target : ℝ) (ha_pos : 0 < a_target) (w : ℕ → W) {B : ℝ} (hB0 : 0 ≤ B)
    (hwB : ∀ k, ‖w k‖ ≤ B) (μ : ProbabilityMeasure ℕ)
    (hμ_int : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ))
    (hμ_mean : ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = a_target)
    {η δ_w : ℝ} (hη : 0 < η) (hδ_w : 0 < δ_w) :
    ∃ (K : ℕ) (ν : ProbabilityMeasure ℕ),
      2 ≤ K ∧ (∀ k > K, (ν : Measure ℕ) {k} = 0) ∧
      0 < (ν : Measure ℕ).real {0} ∧ 0 < (ν : Measure ℕ).real {1} ∧
      ∫ k, (k : ℝ) ∂(ν : Measure ℕ) = a_target ∧
      ‖(∫ k, w k ∂(ν : Measure ℕ)) - (∫ k, w k ∂(μ : Measure ℕ))‖ < δ_w ∧
      klDiv (ν : Measure ℕ) (poissonMeasure (Real.toNNReal a_target)) ≤
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal a_target)) + ENNReal.ofReal η := by
  let r : ℝ≥0 := Real.toNNReal a_target
  have hr : 0 < r := Real.toNNReal_pos.mpr ha_pos
  let π : Measure ℕ := poissonMeasure r
  have hπ_pos : ∀ k : ℕ, 0 < π.real {k} := fun k ↦ poissonMeasure_real_singleton_pos k hr
  have hπ_ne : ∀ k : ℕ, π {k} ≠ 0 := fun k h0 ↦ (hπ_pos k).ne' (by simp [Measure.real, h0])
  let K₁ : ℕ := max 2 (⌈2 * (a_target + 1)⌉₊ + 3)
  have hK₁_ge2 : 2 ≤ K₁ := le_max_left _ _
  have hK₁_gt : 2 * (a_target + 1) < (K₁ : ℝ) := by
    have h1 : 2 * (a_target + 1) ≤ (⌈2 * (a_target + 1)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 * (a_target + 1)⌉₊ : ℝ) + 3 ≤ (K₁ : ℝ) := by exact_mod_cast le_max_right _ _
    linarith
  let q₁ : ℝ := min (1 / 4) (a_target / 2)
  have hq₁_pos : 0 < q₁ := lt_min (by norm_num) (half_pos ha_pos)
  have hq₁_lt : q₁ < a_target := (min_le_right _ _).trans_lt (half_lt_self ha_pos)
  let C_u₀ : ℝ := -Real.log (π.real {0}) - Real.log (π.real {1}) - Real.log (π.real {K₁})
  have hlog_neg : ∀ k : ℕ, 0 ≤ -Real.log (π.real {k}) := fun k ↦
    neg_nonneg.mpr (Real.log_nonpos (hπ_pos k).le measureReal_le_one)
  have hC_nn : 0 ≤ C_u₀ := by dsimp [C_u₀]; linarith [hlog_neg 0, hlog_neg 1, hlog_neg K₁]
  let α : ℝ := min (1 / 2) (min (η / (3 * (C_u₀ + 1))) (δ_w / (6 * (B + 1))))
  have hα_pos : 0 < α := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hα_lt1 : α < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hα_kl : α * C_u₀ ≤ η / 3 := by
    calc α * C_u₀ ≤ (η / (3 * (C_u₀ + 1))) * C_u₀ :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hC_nn
      _ ≤ (η / (3 * (C_u₀ + 1))) * (C_u₀ + 1) := by gcongr; linarith
      _ = η / 3 := by field_simp
  let trunc : ℕ → ProbabilityMeasure ℕ := fun K₀ ↦
    ((μ : Measure ℕ).map fun k ↦ if k ≤ K₀ then k else 0).toProbabilityMeasure
  have hIoi_lim : ∀ ρ : Measure ℕ, [IsFiniteMeasure ρ] →
      Tendsto (fun K₀ : ℕ ↦ ρ.real (Set.Ioi K₀)) atTop (𝓝 0) := fun ρ _ ↦ by
    have h0 := tendsto_measure_iInter_atTop (μ := ρ) (s := Set.Ioi)
      (fun _ ↦ measurableSet_Ioi.nullMeasurableSet) (fun _ _ hmn _ hx ↦ lt_of_le_of_lt hmn hx)
      ⟨0, measure_ne_top _ _⟩
    have hemp : (⋂ k : ℕ, Set.Ioi k) = ∅ := by
      ext k
      simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_forall,
        not_lt]
      exact ⟨k, le_rfl⟩
    rw [hemp, measure_empty] at h0
    simpa [Measure.real_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  have hm_trunc_lim : Tendsto (fun K₀ : ℕ ↦ ∫ k, (k : ℝ) ∂(trunc K₀ : Measure ℕ)) atTop
      (𝓝 a_target) := by
    rw [← hμ_mean]
    have hfn : ∀ K₀ : ℕ, ∫ k, (k : ℝ) ∂(trunc K₀ : Measure ℕ) =
        ∫ k : ℕ, (if k ≤ K₀ then (k : ℝ) else 0) ∂(μ : Measure ℕ) := fun K₀ ↦ by
      rw [Measure.coe_toProbabilityMeasure, integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun k ↦ by by_cases hk : k ≤ K₀ <;> simp [hk])
    simp_rw [hfn]
    refine tendsto_integral_of_dominated_convergence (fun k : ℕ ↦ (k : ℝ))
      (fun _ ↦ (measurable_of_countable _).aestronglyMeasurable) hμ_int
      (fun K₀ ↦ Eventually.of_forall fun k ↦ by
        rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
        split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg k])
      (Eventually.of_forall fun k ↦ tendsto_atTop_of_eventually_const (i₀ := k) fun K₀ hK₀ ↦ by
        simp [hK₀])
  have hw_trunc_lim : Tendsto (fun K₀ : ℕ ↦ ∫ k, w k ∂(trunc K₀ : Measure ℕ)) atTop
      (𝓝 (∫ k, w k ∂(μ : Measure ℕ))) := by
    have hfn : ∀ K₀ : ℕ, ∫ k, w k ∂(trunc K₀ : Measure ℕ) =
        ∫ k : ℕ, w (if k ≤ K₀ then k else 0) ∂(μ : Measure ℕ) := fun K₀ ↦ by
      rw [Measure.coe_toProbabilityMeasure, integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
    simp_rw [hfn]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun _ ↦ (measurable_of_countable _).aestronglyMeasurable) (integrable_const B)
      (fun K₀ ↦ Eventually.of_forall fun k ↦ hwB _)
      (Eventually.of_forall fun k ↦ tendsto_atTop_of_eventually_const (i₀ := k) fun K₀ hK₀ ↦ by
        simp [hK₀])
  have hkl_trunc_ev : ∀ᶠ K₀ : ℕ in atTop,
      klDiv (trunc K₀ : Measure ℕ) π ≤ klDiv (μ : Measure ℕ) π + ENNReal.ofReal (η / 3) := by
    have h0_cont : Tendsto (fun K₀ : ℕ ↦
        klFun (((μ : Measure ℕ).real {0} + (μ : Measure ℕ).real (Set.Ioi K₀)) / π.real {0}) *
          π.real {0}) atTop
        (𝓝 (klFun ((μ : Measure ℕ).real {0} / π.real {0}) * π.real {0})) :=
      ((continuous_klFun.continuousAt.tendsto.comp (by
        simpa using (tendsto_const_nhds.add (hIoi_lim (μ : Measure ℕ))).div_const
          (π.real {0}))).mul_const _)
    filter_upwards [(tendsto_order.mp h0_cont).2 _ (lt_add_of_pos_right _ (by positivity :
        0 < η / 6)),
      (tendsto_order.mp (hIoi_lim π)).2 (η / 6) (by positivity)] with K₀ h0_lt hπ_lt
    have hμ_tsum := klDiv_nat_eq_tsum_of_support (μ : Measure ℕ) π Set.univ (by simp) (by simp)
      (fun k _ ↦ hπ_ne k)
    have hT_tsum := klDiv_nat_eq_tsum_of_support (trunc K₀ : Measure ℕ) π Set.univ (by simp)
      (by simp) (fun k _ ↦ hπ_ne k)
    let g_μ : ℕ → ℝ≥0∞ := fun k ↦
      ENNReal.ofReal (klFun ((μ : Measure ℕ).real {k} / π.real {k})) * π {k}
    let g_T : ℕ → ℝ≥0∞ := fun k ↦
      ENNReal.ofReal (klFun ((trunc K₀ : Measure ℕ).real {k} / π.real {k})) * π {k}
    have hμ_eq : klDiv (μ : Measure ℕ) π = ∑' k : ℕ, g_μ k := by
      rw [hμ_tsum]; exact (Equiv.Set.univ ℕ).tsum_eq g_μ
    have hT_eq : klDiv (trunc K₀ : Measure ℕ) π = ∑' k : ℕ, g_T k := by
      rw [hT_tsum]; exact (Equiv.Set.univ ℕ).tsum_eq g_T
    have h0_mass : (trunc K₀ : Measure ℕ).real {0} =
        (μ : Measure ℕ).real {0} + (μ : Measure ℕ).real (Set.Ioi K₀) := by
      rw [Measure.coe_toProbabilityMeasure, Measure.real_def,
        Measure.map_apply (measurable_of_countable _) (measurableSet_singleton 0),
        show (fun k : ℕ ↦ if k ≤ K₀ then k else 0) ⁻¹' {0} = {0} ∪ Set.Ioi K₀ by
          ext k; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_Ioi]
          by_cases hk : k ≤ K₀ <;> simp [hk]; omega,
        measure_union (Set.disjoint_singleton_left.mpr (by simp)) MeasurableSet.of_discrete,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← Measure.real_def, ← Measure.real_def]
    have hT_split : ∀ k : ℕ, g_T k = (if k = 0 then g_T 0 else 0) +
        (if 1 ≤ k ∧ k ≤ K₀ then g_μ k else 0) + (if K₀ < k then π {k} else 0) := fun k ↦ by
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hkK : k ≤ K₀
        · have hkm : (trunc K₀ : Measure ℕ).real {k} = (μ : Measure ℕ).real {k} := by
            rw [Measure.coe_toProbabilityMeasure, Measure.real_def,
              Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k),
              show (fun m : ℕ ↦ if m ≤ K₀ then m else 0) ⁻¹' {k} = {k} by
                ext m; by_cases hm : m ≤ K₀ <;> simp [hm, Ne.symm hk0]; omega,
              ← Measure.real_def]
          have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          dsimp [g_T, g_μ]; rw [hkm]; simp [hk0, hk1, hkK, Nat.not_lt.mpr hkK]
        · have hkm : (trunc K₀ : Measure ℕ).real {k} = 0 := by
            rw [Measure.coe_toProbabilityMeasure, Measure.real_def,
              Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k),
              show (fun m : ℕ ↦ if m ≤ K₀ then m else 0) ⁻¹' {k} = ∅ by
                ext m; by_cases hm : m ≤ K₀ <;> simp [hm] <;> omega,
              measure_empty, ENNReal.toReal_zero]
          have hlt : K₀ < k := Nat.lt_of_not_ge hkK
          dsimp [g_T]; rw [hkm, zero_div, klFun_zero]; simp [hk0, hkK, hlt]
    have hpi_tail : (∑' k : ℕ, if K₀ < k then π {k} else 0) = π (Set.Ioi K₀) := by
      rw [← Measure.sum_smul_dirac π, Measure.sum_apply _ measurableSet_Ioi]
      exact tsum_congr fun k ↦ by by_cases hk : K₀ < k <;> simp [hk]
    have h0_bound : g_T 0 ≤ g_μ 0 + ENNReal.ofReal (η / 6) := by
      dsimp [g_T, g_μ]
      rw [h0_mass, ← ofReal_measureReal (measure_ne_top π {0}),
        ← ENNReal.ofReal_mul (klFun_nonneg (div_nonneg (add_nonneg measureReal_nonneg
          measureReal_nonneg) (hπ_pos 0).le)),
        ← ENNReal.ofReal_mul (klFun_nonneg (div_nonneg measureReal_nonneg (hπ_pos 0).le)),
        ← ENNReal.ofReal_add (mul_nonneg (klFun_nonneg (div_nonneg measureReal_nonneg
          (hπ_pos 0).le)) (hπ_pos 0).le) (by positivity)]
      exact ENNReal.ofReal_le_ofReal h0_lt.le
    have hmid_bound : (∑' k : ℕ, if 1 ≤ k ∧ k ≤ K₀ then g_μ k else 0) ≤
        ∑' k : ℕ, if k = 0 then 0 else g_μ k :=
      tsum_le_tsum fun k ↦ by
        by_cases h : 1 ≤ k ∧ k ≤ K₀
        · have : k ≠ 0 := by omega
          simp [h, this]
        · simp [h]
    have hsum_split := tsum_eq_add_tsum_ite (f := g_μ) 0
    rw [hT_eq, tsum_congr hT_split, tsum_add, tsum_add, tsum_ite_eq, hpi_tail,
      hμ_eq, hsum_split]
    calc g_T 0 + (∑' k : ℕ, if 1 ≤ k ∧ k ≤ K₀ then g_μ k else 0) + π (Set.Ioi K₀)
        ≤ (g_μ 0 + ENNReal.ofReal (η / 6)) + (∑' k : ℕ, if k = 0 then 0 else g_μ k) +
            ENNReal.ofReal (η / 6) := by
          gcongr
          rw [← ofReal_measureReal (measure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal hπ_lt.le
      _ = g_μ 0 + (∑' k : ℕ, if k = 0 then 0 else g_μ k) + ENNReal.ofReal (η / 3) := by
          rw [add_assoc (g_μ 0), add_comm (ENNReal.ofReal (η / 6)), ← add_assoc (g_μ 0),
            add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
      _ ≤ _ := by convert le_rfl
  have hm_close_ev : ∀ᶠ K₀ : ℕ in atTop,
      a_target - α / (1 - α) < ∫ k, (k : ℝ) ∂(trunc K₀ : Measure ℕ) :=
    (tendsto_order.mp hm_trunc_lim).1 _ (sub_lt_self _ (div_pos hα_pos (sub_pos.mpr hα_lt1)))
  have hw_close_ev : ∀ᶠ K₀ : ℕ in atTop,
      ‖(∫ k, w k ∂(trunc K₀ : Measure ℕ)) - (∫ k, w k ∂(μ : Measure ℕ))‖ < δ_w / 3 :=
    by simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hw_trunc_lim (δ_w / 3) (by positivity)
  obtain ⟨K₀, hK₀_kl, hK₀_m, hK₀_w⟩ :=
    (hkl_trunc_ev.and (hm_close_ev.and hw_close_ev)).exists
  have hm_trunc_le : ∫ k, (k : ℝ) ∂(trunc K₀ : Measure ℕ) ≤ a_target := by
    rw [← hμ_mean, Measure.coe_toProbabilityMeasure,
      integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
    have hint_f :
        Integrable (fun k : ℕ ↦ ((if k ≤ K₀ then k else 0 : ℕ) : ℝ)) (μ : Measure ℕ) :=
      hμ_int.mono' (measurable_of_countable _).aestronglyMeasurable
        (Eventually.of_forall fun k ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          split_ifs <;> [exact le_rfl; exact Nat.cast_le.mpr (Nat.zero_le k)])
    exact integral_mono hint_f hμ_int fun k ↦ by
      split_ifs <;> [exact le_rfl; exact Nat.cast_le.mpr (Nat.zero_le k)]
  let m_u : ℝ := a_target + ((1 - α) / α) * (a_target - ∫ k, (k : ℝ) ∂(trunc K₀ : Measure ℕ))
  have hm_u_ge : a_target ≤ m_u := by
    dsimp [m_u]; have : 0 ≤ (1 - α) / α := div_nonneg (sub_nonneg.mpr hα_lt1.le) hα_pos.le
    nlinarith
  have hm_u_le : m_u ≤ a_target + 1 := by
    dsimp [m_u]
    have h1 : (1 - α) / α * (a_target - ∫ k, (k : ℝ) ∂(trunc K₀ : Measure ℕ)) ≤ 1 := by
      have : a_target - ∫ k, (k : ℝ) ∂(trunc K₀ : Measure ℕ) ≤ α / (1 - α) := by linarith
      calc (1 - α) / α * (a_target - ∫ k, (k : ℝ) ∂(trunc K₀ : Measure ℕ))
          ≤ (1 - α) / α * (α / (1 - α)) :=
            mul_le_mul_of_nonneg_left this (div_nonneg (sub_nonneg.mpr hα_lt1.le) hα_pos.le)
        _ = 1 := by field_simp [(sub_pos.mpr hα_lt1).ne', hα_pos.ne']
    linarith
  let qK : ℝ := (m_u - q₁) / (K₁ : ℝ)
  have hqK_pos : 0 < qK := div_pos (by linarith) (by positivity)
  have hqK_lt : qK < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (K₁ : ℝ))]; linarith
  let q₀ : ℝ := 1 - q₁ - qK
  have hq₀_pos : 0 < q₀ := by have : q₁ ≤ 1 / 4 := min_le_left _ _; dsimp [q₀]; linarith
  have hq_sum : Real.toNNReal q₀ + Real.toNNReal q₁ + Real.toNNReal qK = 1 := by
    ext; simp [Real.coe_toNNReal _ hq₀_pos.le, Real.coe_toNNReal _ hq₁_pos.le,
      Real.coe_toNNReal _ hqK_pos.le, q₀]; ring
  let u₀M : Measure ℕ := Real.toNNReal q₀ • Measure.dirac 0 +
    Real.toNNReal q₁ • Measure.dirac 1 + Real.toNNReal qK • Measure.dirac K₁
  have hu₀_prob : IsProbabilityMeasure u₀M := ⟨by
    simp only [u₀M, add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
    exact_mod_cast hq_sum⟩
  let u₀ : ProbabilityMeasure ℕ := u₀M.toProbabilityMeasure
  have hu₀_supp : ∀ k > K₁, (u₀ : Measure ℕ) {k} = 0 := fun k hk ↦ by
    rw [Measure.coe_toProbabilityMeasure]
    simp [u₀M, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ K₁ by omega]
  have hu₀_m := fintype_measure_integral (u₀ : Measure ℕ) K₁ hu₀_supp (fun k : ℕ ↦ (k : ℝ))
  have hu₀_mean : ∫ k, (k : ℝ) ∂(u₀ : Measure ℕ) = m_u := by
    rw [Measure.coe_toProbabilityMeasure]
    have h0 : Integrable (fun k : ℕ ↦ (k : ℝ)) (Real.toNNReal q₀ • Measure.dirac 0) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    have h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) (Real.toNNReal q₁ • Measure.dirac 1) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    have hK : Integrable (fun k : ℕ ↦ (k : ℝ)) (Real.toNNReal qK • Measure.dirac K₁) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    dsimp [u₀M]
    rw [integral_add_measure (h0.add_measure h1) hK, integral_add_measure h0 h1,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_dirac, integral_dirac, integral_dirac]
    simp [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hq₁_pos.le,
      Real.coe_toNNReal _ hqK_pos.le, qK]
    field_simp; ring
  have hu₀_kl : klDiv (u₀ : Measure ℕ) π ≤ ENNReal.ofReal C_u₀ := by
    rw [fintype_klDiv_poisson_eq (u₀ : Measure ℕ) hr K₁ hu₀_supp]
    refine ENNReal.ofReal_le_ofReal ?_
    have hterm_le : ∀ k ∈ Finset.Iic K₁, (u₀ : Measure ℕ).real {k} *
        Real.log ((u₀ : Measure ℕ).real {k} / π.real {k}) ≤
        if k = 0 ∨ k = 1 ∨ k = K₁ then -Real.log (π.real {k}) else 0 := fun k _ ↦ by
      by_cases hk : k = 0 ∨ k = 1 ∨ k = K₁
      · simp only [hk, ite_true]
        have hp_le : (u₀ : Measure ℕ).real {k} ≤ 1 := measureReal_le_one
        have hp_nn : 0 ≤ (u₀ : Measure ℕ).real {k} := measureReal_nonneg
        rcases hp_nn.eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul]; exact hlog_neg k
        · have hlog1 : Real.log ((u₀ : Measure ℕ).real {k} / π.real {k}) ≤
              -Real.log (π.real {k}) := by
            rw [Real.log_div hpos.ne' (hπ_pos k).ne']
            linarith [Real.log_nonpos hpos.le hp_le]
          by_cases hsign : Real.log ((u₀ : Measure ℕ).real {k} / π.real {k}) ≤ 0
          · exact (mul_nonpos_of_nonneg_of_nonpos hp_nn hsign).trans (hlog_neg k)
          · exact (mul_le_mul_of_nonneg_right hp_le (le_of_not_ge hsign)).trans
              (by simpa using hlog1)
      · simp only [hk, ite_false]
        push Not at hk
        have hz : (u₀ : Measure ℕ).real {k} = 0 := by
          simp [u₀, u₀M, Measure.real_def, hk.1, hk.2.1, hk.2.2]
        simp [hz]
    calc (∑ k ∈ Finset.Iic K₁, _)
        ≤ ∑ k ∈ Finset.Iic K₁, if k = 0 ∨ k = 1 ∨ k = K₁ then -Real.log (π.real {k}) else 0 :=
          Finset.sum_le_sum hterm_le
      _ ≤ (-Real.log (π.real {0})) + (-Real.log (π.real {1})) + (-Real.log (π.real {K₁})) := by
          have hsub : ∀ k ∈ Finset.Iic K₁, (if k = 0 ∨ k = 1 ∨ k = K₁ then
              -Real.log (π.real {k}) else 0) ≤
              (if k = 0 then -Real.log (π.real {0}) else 0) +
              (if k = 1 then -Real.log (π.real {1}) else 0) +
              (if k = K₁ then -Real.log (π.real {K₁}) else 0) := fun k _ ↦ by
            split_ifs with h0 h1 h2 h3 <;> simp_all
          refine (Finset.sum_le_sum hsub).trans ?_
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_Iic, Nat.zero_le,
            Nat.one_le_iff_ne_zero, ite_true, le_rfl]
          split_ifs <;> linarith [hlog_neg 1]
      _ = C_u₀ := rfl
  let K : ℕ := max K₀ K₁
  let s_nn : ℝ≥0 := Real.toNNReal (1 - α)
  let t_nn : ℝ≥0 := Real.toNNReal α
  have hst : s_nn + t_nn = 1 := by
    ext; simp [s_nn, t_nn, Real.coe_toNNReal _ (sub_nonneg.mpr hα_lt1.le),
      Real.coe_toNNReal _ hα_pos.le]
  let νM : Measure ℕ := s_nn • (trunc K₀ : Measure ℕ) + t_nn • (u₀ : Measure ℕ)
  have hνM_prob : IsProbabilityMeasure νM := ⟨by
    simp only [νM, add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
    exact_mod_cast hst⟩
  let ν : ProbabilityMeasure ℕ := νM.toProbabilityMeasure
  have htrunc_supp : ∀ k > K₀, (trunc K₀ : Measure ℕ) {k} = 0 := fun k hk ↦ by
    rw [Measure.coe_toProbabilityMeasure,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k),
      show (fun m : ℕ ↦ if m ≤ K₀ then m else 0) ⁻¹' {k} = ∅ by
        ext m; by_cases hm : m ≤ K₀ <;> simp [hm] <;> omega, measure_empty]
  have hν_supp : ∀ k > K, (ν : Measure ℕ) {k} = 0 := fun k hk ↦ by
    rw [Measure.coe_toProbabilityMeasure]
    dsimp [νM]
    rw [add_apply, smul_apply, smul_apply,
      htrunc_supp k (lt_of_le_of_lt (le_max_left _ _) hk),
      hu₀_supp k (lt_of_le_of_lt (le_max_right _ _) hk)]
    simp
  have htrunc_m := fintype_measure_integral (trunc K₀ : Measure ℕ) K₀ htrunc_supp
    (fun k : ℕ ↦ (k : ℝ))
  have hw_int : ∀ ρ : Measure ℕ, [IsFiniteMeasure ρ] → Integrable w ρ := fun ρ _ ↦
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable B
      (Eventually.of_forall hwB)
  refine ⟨K, ν, hK₁_ge2.trans (le_max_right _ _), hν_supp, ?_, ?_, ?_, ?_, ?_⟩
  · have hq0_le : α * q₀ ≤ (ν : Measure ℕ).real {0} := by
      have hu0_0 : q₀ ≤ (u₀ : Measure ℕ).real {0} := by
        rw [Measure.coe_toProbabilityMeasure]
        have hle : (Real.toNNReal q₀ • Measure.dirac 0 : Measure ℕ) {0} ≤ u₀M {0} := by
          dsimp [u₀M]; simp only [add_apply]; exact le_self_add.trans le_self_add
        have hto : q₀ ≤ ((Real.toNNReal q₀ • Measure.dirac 0) {0}).toReal := by
          rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton 0),
            Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply, ENNReal.toReal_smul,
            NNReal.smul_def, smul_eq_mul, ENNReal.toReal_one, mul_one,
            Real.coe_toNNReal _ hq₀_pos.le]
        exact hto.trans (ENNReal.toReal_mono (measure_ne_top _ _) hle)
      have hν_ge : (t_nn • (u₀ : Measure ℕ)) {0} ≤ (ν : Measure ℕ) {0} := by
        rw [Measure.coe_toProbabilityMeasure]
        dsimp [νM]
        rw [add_apply]
        exact le_add_self
      have hto : α * (u₀ : Measure ℕ).real {0} ≤ (ν : Measure ℕ).real {0} := by
        have h1 : α * (u₀ : Measure ℕ).real {0} = ((t_nn • (u₀ : Measure ℕ)) {0}).toReal := by
          rw [smul_apply, ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul, Measure.real_def]
          dsimp [t_nn]
          rw [max_eq_left hα_pos.le]
        rw [h1, Measure.real_def]
        exact ENNReal.toReal_mono (measure_ne_top _ _) hν_ge
      nlinarith only [hα_pos, hu0_0, hto]
    exact lt_of_lt_of_le (mul_pos hα_pos hq₀_pos) hq0_le
  · have hq1_le : α * q₁ ≤ (ν : Measure ℕ).real {1} := by
      have hu0_1 : q₁ ≤ (u₀ : Measure ℕ).real {1} := by
        rw [Measure.coe_toProbabilityMeasure]
        have hle : (Real.toNNReal q₁ • Measure.dirac 1 : Measure ℕ) {1} ≤ u₀M {1} := by
          dsimp [u₀M]; simp only [add_apply]; exact le_add_self.trans le_self_add
        have hto : q₁ ≤ ((Real.toNNReal q₁ • Measure.dirac 1) {1}).toReal := by
          rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton 1),
            Set.indicator_of_mem (Set.mem_singleton 1), Pi.one_apply, ENNReal.toReal_smul,
            NNReal.smul_def, smul_eq_mul, ENNReal.toReal_one, mul_one,
            Real.coe_toNNReal _ hq₁_pos.le]
        exact hto.trans (ENNReal.toReal_mono (measure_ne_top _ _) hle)
      have hν_ge : (t_nn • (u₀ : Measure ℕ)) {1} ≤ (ν : Measure ℕ) {1} := by
        rw [Measure.coe_toProbabilityMeasure]
        dsimp [νM]
        rw [add_apply]
        exact le_add_self
      have hto : α * (u₀ : Measure ℕ).real {1} ≤ (ν : Measure ℕ).real {1} := by
        have h1 : α * (u₀ : Measure ℕ).real {1} = ((t_nn • (u₀ : Measure ℕ)) {1}).toReal := by
          rw [smul_apply, ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul, Measure.real_def]
          dsimp [t_nn]
          rw [max_eq_left hα_pos.le]
        rw [h1, Measure.real_def]
        exact ENNReal.toReal_mono (measure_ne_top _ _) hν_ge
      nlinarith only [hα_pos, hu0_1, hto]
    exact lt_of_lt_of_le (mul_pos hα_pos hq₁_pos) hq1_le
  · rw [Measure.coe_toProbabilityMeasure]
    dsimp [νM]
    change ∫ k, (k : ℝ) ∂((s_nn : ℝ≥0∞) • (trunc K₀ : Measure ℕ) +
      (t_nn : ℝ≥0∞) • (u₀ : Measure ℕ)) = a_target
    rw [integral_add_measure (htrunc_m.1.smul_measure ENNReal.coe_ne_top)
        (hu₀_m.1.smul_measure ENNReal.coe_ne_top),
      integral_smul_measure, integral_smul_measure, hu₀_mean]
    simp only [ENNReal.coe_toReal, smul_eq_mul, s_nn, t_nn,
      Real.coe_toNNReal _ (sub_nonneg.mpr hα_lt1.le), Real.coe_toNNReal _ hα_pos.le, m_u]
    field_simp [hα_pos.ne']; ring
  · rw [Measure.coe_toProbabilityMeasure]
    dsimp [νM]
    change ‖∫ k, w k ∂((s_nn : ℝ≥0∞) • (trunc K₀ : Measure ℕ) +
        (t_nn : ℝ≥0∞) • (u₀ : Measure ℕ)) - ∫ k, w k ∂(μ : Measure ℕ)‖ < δ_w
    rw [integral_add_measure ((hw_int _).smul_measure ENNReal.coe_ne_top)
        ((hw_int _).smul_measure ENNReal.coe_ne_top),
      integral_smul_measure, integral_smul_measure]
    have hsub_eq : ((s_nn : ℝ≥0∞).toReal • ∫ k, w k ∂(trunc K₀ : Measure ℕ) +
        (t_nn : ℝ≥0∞).toReal • ∫ k, w k ∂(u₀ : Measure ℕ)) - ∫ k, w k ∂(μ : Measure ℕ) =
        (s_nn : ℝ) • ((∫ k, w k ∂(trunc K₀ : Measure ℕ)) - ∫ k, w k ∂(μ : Measure ℕ)) +
        (t_nn : ℝ) • ((∫ k, w k ∂(u₀ : Measure ℕ)) - ∫ k, w k ∂(μ : Measure ℕ)) := by
      have hs1 : (s_nn : ℝ) + (t_nn : ℝ) = 1 := by exact_mod_cast congrArg NNReal.toReal hst
      simp only [ENNReal.coe_toReal, smul_sub]
      calc _ = (s_nn : ℝ) • ∫ k, w k ∂(trunc K₀ : Measure ℕ) +
              (t_nn : ℝ) • ∫ k, w k ∂(u₀ : Measure ℕ) -
              ((s_nn : ℝ) + (t_nn : ℝ)) • ∫ k, w k ∂(μ : Measure ℕ) := by rw [hs1, one_smul]
        _ = _ := by rw [add_smul]; abel
    have hB_u₀ : ‖∫ k, w k ∂(u₀ : Measure ℕ)‖ ≤ B := by
      have h1 := norm_integral_le_of_norm_le_const (μ :=
        (u₀ : Measure ℕ)) (Eventually.of_forall hwB)
      simpa using h1
    have hB_μ : ‖∫ k, w k ∂(μ : Measure ℕ)‖ ≤ B := by
      have h1 := norm_integral_le_of_norm_le_const (μ := (μ : Measure ℕ)) (Eventually.of_forall hwB)
      simpa using h1
    have hs_le1 : (s_nn : ℝ) ≤ 1 := by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hα_lt1.le)]; linarith only [hα_pos]
    have ht_le : (t_nn : ℝ) ≤ δ_w / (6 * (B + 1)) := by
      rw [Real.coe_toNNReal _ hα_pos.le]; exact (min_le_right _ _).trans (min_le_right _ _)
    have h2B : ‖(∫ k, w k ∂(u₀ : Measure ℕ)) - ∫ k, w k ∂(μ : Measure ℕ)‖ ≤ 2 * B :=
      (norm_sub_le _ _).trans (by linarith only [hB_u₀, hB_μ])
    have hB1_pos : (0 : ℝ) < B + 1 := by linarith only [hB0]
    have h2_lt : (t_nn : ℝ) * ‖(∫ k, w k ∂(u₀ : Measure ℕ)) - ∫ k, w k ∂(μ : Measure ℕ)‖ <
        δ_w / 3 := by
      have ht2 := mul_le_mul ht_le h2B (norm_nonneg _) (div_nonneg hδ_w.le (by positivity))
      have hb_lt : δ_w / (6 * (B + 1)) * (2 * B) < δ_w / (6 * (B + 1)) * (2 * (B + 1)) :=
        mul_lt_mul_of_pos_left (by linarith only) (div_pos hδ_w (by positivity))
      have heq : δ_w / (6 * (B + 1)) * (2 * (B + 1)) = δ_w / 3 := by
        have hB1 : B + 1 ≠ 0 := hB1_pos.ne'
        field_simp [hB1]; ring
      exact ht2.trans_lt (hb_lt.trans_eq heq)
    have h1_le : (s_nn : ℝ) * ‖(∫ k, w k ∂(trunc K₀ : Measure ℕ)) - ∫ k, w k ∂(μ : Measure ℕ)‖ ≤
        δ_w / 3 :=
      (mul_le_mul_of_nonneg_left hK₀_w.le s_nn.coe_nonneg).trans
        ((mul_le_mul_of_nonneg_right hs_le1 (by linarith only [hδ_w])).trans_eq (one_mul _))
    have htri : ‖((s_nn : ℝ≥0∞).toReal • ∫ k, w k ∂(trunc K₀ : Measure ℕ) +
        (t_nn : ℝ≥0∞).toReal • ∫ k, w k ∂(u₀ : Measure ℕ)) - ∫ k, w k ∂(μ : Measure ℕ)‖ ≤
        (s_nn : ℝ) * ‖(∫ k, w k ∂(trunc K₀ : Measure ℕ)) - ∫ k, w k ∂(μ : Measure ℕ)‖ +
        (t_nn : ℝ) * ‖(∫ k, w k ∂(u₀ : Measure ℕ)) - ∫ k, w k ∂(μ : Measure ℕ)‖ := by
      rw [hsub_eq]
      refine (norm_add_le _ _).trans_eq ?_
      simp [norm_smul, Real.norm_of_nonneg s_nn.coe_nonneg, Real.norm_of_nonneg t_nn.coe_nonneg]
    exact htri.trans_lt (by linarith only [h1_le, h2_lt, hδ_w])
  · rw [Measure.coe_toProbabilityMeasure]
    have hconv := TauCeti.klDiv_smul_add_smul_le (μ := (trunc K₀ : Measure ℕ))
      (ν := (u₀ : Measure ℕ)) (ρ := π) hst
    have hs1 : (s_nn : ℝ≥0∞) ≤ 1 := by
      exact_mod_cast (Real.coe_toNNReal _ (sub_nonneg.mpr hα_lt1.le) ▸ sub_le_self 1 hα_pos.le)
    have ht_kl : (t_nn : ℝ≥0∞) * klDiv (u₀ : Measure ℕ) π ≤ ENNReal.ofReal (η / 3) := by
      refine (mul_le_mul_of_nonneg_left hu₀_kl bot_le).trans ?_
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul t_nn.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (by
        simpa [t_nn, Real.coe_toNNReal _ hα_pos.le] using hα_kl)
    calc klDiv νM π ≤ (s_nn : ℝ≥0∞) * klDiv (trunc K₀ : Measure ℕ) π +
            (t_nn : ℝ≥0∞) * klDiv (u₀ : Measure ℕ) π := hconv
      _ ≤ (klDiv (μ : Measure ℕ) π + ENNReal.ofReal (η / 3)) + ENNReal.ofReal (η / 3) :=
          add_le_add ((mul_le_of_le_one_left bot_le hs1).trans hK₀_kl) ht_kl
      _ = klDiv (μ : Measure ℕ) π + ENNReal.ofReal (η / 3 + η / 3) := by
          rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ klDiv (μ : Measure ℕ) π + ENNReal.ofReal η :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))

/-! ### 3. Local Ball Upper and Lower Bounds at `p = 1` -/

/-- Local ball upper bound for the global-rule Radon–Nikodym transform at `p = 1`. -/
theorem globalAloha_one_hub {W : Type*} [NormedAddCommGroup W]
    [MeasurableSpace W] [BorelSpace W] {b : ℝ} (hb : 0 < b)
    (P Q : ℕ → Measure (ℝ × W)) [∀ N, IsFiniteMeasure (P N)]
    (hQ_prob : ∀ N, IsProbabilityMeasure (Q N))
    (I_ref : ℝ × W → ℝ≥0∞) (hLDP_Q : HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) Q I_ref)
    (hP_RN1 : ∀ N, 1 ≤ N → ∀ E : Set (ℝ × W), MeasurableSet E →
      (P N).real E =
        ((poissonMeasure (Real.toNNReal (b * (N : ℝ)))).real {alohaParticipants b N})⁻¹ *
          (Q N).real ({y : ℝ × W | y.1 = (alohaParticipants b N : ℝ) / (N : ℝ)} ∩ E))
    (x : ℝ × W) :
    (⨅ (δ : ℝ) (_ : 0 < δ),
      limsup (fun N : ℕ ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (P N (Metric.ball x δ)))
        atTop) ≤ -(I_ref x + alohaGlobalExcess b 1 x.1 : EReal) := by
  by_cases hxb : x.1 = b
  · refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    rw [hxb, alohaGlobalExcess_one_self hb.le, EReal.coe_ennreal_zero, add_zero] at hz
    have hz' : -((I_ref x + ENNReal.ofReal 0 : ℝ≥0∞) : EReal) < (z : EReal) := by simpa using hz
    obtain ⟨r_ref, ε, hr0, hε, hr_case, hz_lt⟩ := exists_ref_eps_of_neg_lt le_rfl hz'
    obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0,
        r_ref = 0 ∨ Metric.closedBall x δ ⊆ {y | ENNReal.ofReal r_ref < I_ref y} := by
      rcases hr_case with rfl | hlt
      · exact ⟨1, one_pos, Or.inl rfl⟩
      · obtain ⟨δ, hδ_pos, hsub⟩ := Metric.isOpen_iff.mp
          (hLDP_Q.lowerSemicontinuous.isOpen_preimage _) x hlt
        exact ⟨δ / 2, half_pos hδ_pos,
          Or.inr (Metric.closedBall_subset_ball (by linarith) |>.trans hsub)⟩
    refine iInf₂_le_of_le δ hδ_pos ?_
    have hpoi_ev : ∀ᶠ N : ℕ in atTop,
        ((poissonMeasure (Real.toNNReal (b * (N : ℝ)))).real {alohaParticipants b N})⁻¹ ≤
          Real.exp ((N : ℝ) * ε) := by
      have hlim := (tendsto_order.mp (tendsto_one_div_mul_log_poisson_alohaParticipants hb)).1
        (-ε) (by linarith)
      filter_upwards [eventually_ge_atTop (1 : ℕ), hlim] with N hN hlt
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hpoi_pos := poissonMeasure_real_singleton_pos (alohaParticipants b N)
        (r := Real.toNNReal (b * (N : ℝ))) (Real.toNNReal_pos.mpr (by positivity))
      have hlog : -(N : ℝ) * ε ≤
          Real.log ((poissonMeasure (Real.toNNReal (b * (N : ℝ)))).real
            {alohaParticipants b N}) := by
        have := mul_le_mul_of_nonneg_left hlt.le hNpos.le
        rw [show (N : ℝ) * (1 / (N : ℝ) * _) = Real.log _ by field_simp,
          mul_comm (N : ℝ) b] at this
        linarith
      rw [inv_le_comm₀ hpoi_pos (Real.exp_pos _), ← Real.exp_neg]
      exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hpoi_pos)
    have hQ_ub := refMeasure_closedBall_ub hQ_prob hLDP_Q hr0 hε hδ
    have hmain : ∀ᶠ N : ℕ in atTop,
        P N (Metric.ball x δ) ≤ ENNReal.ofReal (Real.exp (-(N : ℝ) * (r_ref - 2 * ε))) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ), hpoi_ev, hQ_ub] with N hN hpoi hQ
      have := hQ_prob N
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hP_RN1 N hN _ Metric.isOpen_ball.measurableSet]
      calc _ ≤ Real.exp ((N : ℝ) * ε) * (Q N).real (Metric.closedBall x δ) :=
            mul_le_mul hpoi (measureReal_mono
              (Set.inter_subset_right.trans Metric.ball_subset_closedBall))
              measureReal_nonneg (Real.exp_pos _).le
        _ ≤ Real.exp ((N : ℝ) * ε) * Real.exp ((N : ℝ) * (-r_ref + ε)) :=
            mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hQ)
              (Real.exp_pos _).le
        _ = Real.exp (-(N : ℝ) * (r_ref - 2 * ε)) := by rw [← Real.exp_add]; congr 1; ring
    have hlim := limsup_mul_ennrealLog_le_of_eventually_le_exp
      (ε := fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (eventually_ge_atTop (1 : ℕ) |>.mono fun N hN ↦ inv_pos.mpr (Nat.cast_pos.mpr hN))
      (r := -(r_ref - 2 * ε))
      (hmain.mono fun N hN ↦ by
        simp only [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
        convert hN using 3
        ring)
    exact (hlim.trans_lt (EReal.coe_lt_coe_iff.mpr (by simpa using hz_lt))).le
  · rw [alohaGlobalExcess_one_of_ne hxb, EReal.coe_ennreal_top,
      EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
    let δ : ℝ := |x.1 - b| / 2
    have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hxb)) two_pos
    refine iInf₂_le_of_le δ hδ ?_
    have hm_lim := Metric.tendsto_nhds.mp (tendsto_alohaParticipants_div hb.le) δ hδ
    have hzero : ∀ᶠ N : ℕ in atTop,
        (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (P N (Metric.ball x δ)) = ⊥ := by
      filter_upwards [eventually_ge_atTop (1 : ℕ), hm_lim] with N hN hm_d
      have hemp : {y : ℝ × W | y.1 = (alohaParticipants b N : ℝ) / (N : ℝ)} ∩
          Metric.ball x δ = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hy1, hyb⟩
        rw [Metric.mem_ball, Prod.dist_eq] at hyb
        have h1 : dist y.1 x.1 < δ := (le_max_left _ _).trans_lt hyb
        rw [hy1, Real.dist_eq] at h1; rw [Real.dist_eq] at hm_d
        have h2 : |x.1 - (alohaParticipants b N : ℝ) / (N : ℝ)| < δ := by
          simpa [abs_sub_comm] using h1
        have h3 : |x.1 - b| < 2 * δ := by
          simpa [two_mul] using
            (abs_sub_le x.1 ((alohaParticipants b N : ℝ) / (N : ℝ)) b).trans_lt
              (add_lt_add h2 hm_d)
        dsimp [δ] at h3; linarith only [h3]
      have hm_real : (P N).real (Metric.ball x δ) = 0 := by
        rw [hP_RN1 N hN _ Metric.isOpen_ball.measurableSet, hemp, measureReal_empty, mul_zero]
      have hm0 : P N (Metric.ball x δ) = 0 := by
        rw [← ofReal_measureReal (measure_ne_top _ _), hm_real, ENNReal.ofReal_zero]
      have hpos_inv : (0 : ℝ) < (((N : ℝ≥0) : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr hN)
      simpa using (show (((((N : ℝ≥0) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P N (Metric.ball x δ)) =
        ⊥)
        by rw [hm0, ENNReal.log_zero, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hpos_inv)])
    rw [limsup_congr hzero, limsup_const_bot]; exact bot_le

private lemma tendsto_finset_sum' {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Local ball lower bound for the global-rule Radon–Nikodym transform at `p = 1`, proved via
finite-support KL approximation and exact Poisson type-class counting. -/
theorem globalAloha_one_hlow {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    {b : ℝ} (hb : 0 < b) {κ_mult : ℕ} (hκ : 1 ≤ κ_mult) (w : ℕ → W) {B : ℝ} (hB0 : 0 ≤ B)
    (hwB : ∀ k, ‖w k‖ ≤ B) (P : ℕ → Measure (ℝ × W)) [∀ N, IsFiniteMeasure (P N)]
    (I_ref : ℝ × W → ℝ≥0∞)
    (hI_def : ∀ x : ℝ × W, I_ref x = (κ_mult : ℝ≥0∞) *
      ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
          ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 / (κ_mult : ℝ) ∧
          ∫ k, w k ∂(μ : Measure ℕ) = ((κ_mult : ℝ))⁻¹ • x.2),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * 1 / (κ_mult : ℝ)))))
    (hP_RN1 : ∀ N, 1 ≤ N → ∀ E : Set (ℝ × W), MeasurableSet E →
      (P N).real E =
        ((poissonMeasure (Real.toNNReal (b * (N : ℝ)))).real {alohaParticipants b N})⁻¹ *
          ((Measure.pi fun _ : Fin (κ_mult * N) ↦
            poissonMeasure (Real.toNNReal (b * 1 / (κ_mult : ℝ)))).map
            (fun z : Fin (κ_mult * N) → ℕ ↦
              ((∑ j, (z j : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ j, w (z j)))).real
            ({y : ℝ × W | y.1 = (alohaParticipants b N : ℝ) / (N : ℝ)} ∩ E))
    (x : ℝ × W) {δ : ℝ} (hδ : 0 < δ) :
    -(I_ref x + alohaGlobalExcess b 1 x.1 : EReal) ≤
      liminf (fun N : ℕ ↦ (((N : ℝ≥0)⁻¹ : ℝ) : EReal) * ENNReal.log (P N (Metric.ball x δ)))
        atTop := by
  rcases eq_top_or_lt_top (I_ref x + alohaGlobalExcess b 1 x.1) with htop | hfin
  · rw [← EReal.coe_ennreal_add, htop]; simp
  have hxb : x.1 = b := by
    by_contra hne
    rw [alohaGlobalExcess_one_of_ne hne, add_top] at hfin; exact hfin.ne rfl
  have hI_fin : I_ref x ≠ ∞ := fun h ↦ by rw [h, top_add] at hfin; exact hfin.ne rfl
  rw [hxb, alohaGlobalExcess_one_self hb.le, EReal.coe_ennreal_zero, add_zero]
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
  lift I_ref x to ℝ≥0 using hI_fin with I_nn hI_nn
  rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_neg, EReal.coe_lt_coe_iff] at hz
  let ε : ℝ := (-(I_nn : ℝ) - z) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hκ0 : (κ_mult : ℝ) ≠ 0 := (Nat.cast_pos.mpr hκ).ne'
  have hκ_pos : (0 : ℝ≥0∞) < (κ_mult : ℝ≥0∞) := Nat.cast_pos.mpr hκ
  let η : ℝ := ε / (2 * (κ_mult : ℝ))
  have hI_lt : I_ref x < ENNReal.ofReal ((I_nn : ℝ) + ε / 2) := by
    rw [← hI_nn, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [I_nn.coe_nonneg])).mpr (by linarith)
  rw [hI_def, mul_comm (κ_mult : ℝ≥0∞), ← ENNReal.lt_div_iff_mul_lt (Or.inl hκ_pos.ne')
    (Or.inl (ENNReal.natCast_ne_top κ_mult))] at hI_lt
  simp only [iInf_lt_iff] at hI_lt
  obtain ⟨μ, ⟨hμ_int, hμ_m1, hμ_m2⟩, hμ_kl⟩ := hI_lt
  let r_single : ℝ≥0 := Real.toNNReal (b / (κ_mult : ℝ))
  have hr_pos : 0 < r_single := Real.toNNReal_pos.mpr (div_pos hb (by positivity))
  let π := poissonMeasure r_single
  have hπ_pos : ∀ k : ℕ, 0 < π.real {k} := fun k ↦ poissonMeasure_real_singleton_pos k hr_pos
  have hμ_kl_eq :
      klDiv (μ : Measure ℕ) π < ENNReal.ofReal ((I_nn : ℝ) + ε / 2) / (κ_mult : ℝ≥0∞) := by
    simpa [π, r_single, mul_one] using hμ_kl
  obtain ⟨K, ν, hK2, hν_supp, hν0_pos, hν1_pos, hν_m1, hν_w, hν_kl⟩ :=
    exists_fintype_prob_approx (b / (κ_mult : ℝ)) (div_pos hb (by positivity)) w hB0 hwB μ
      hμ_int (hxb ▸ hμ_m1) (by positivity : 0 < η)
      (div_pos hδ (by positivity : 0 < 2 * (κ_mult : ℝ)))
  have hν_kl_real : (κ_mult : ℝ) * (klDiv (ν : Measure ℕ) π).toReal ≤ (I_nn : ℝ) + ε := by
    have h1 : (κ_mult : ℝ≥0∞) * klDiv (ν : Measure ℕ) π ≤ ENNReal.ofReal ((I_nn : ℝ) + ε) := by
      have hdiv_le : ENNReal.ofReal ((I_nn : ℝ) + ε / 2) / (κ_mult : ℝ≥0∞) + ENNReal.ofReal η ≤
          ENNReal.ofReal ((I_nn : ℝ) + ε) / (κ_mult : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (κ_mult : ℝ)),
          ← ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (κ_mult : ℝ)),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by dsimp [η]; field_simp; linarith)
      have hle := hν_kl.trans (add_le_add hμ_kl_eq.le le_rfl |>.trans hdiv_le)
      exact (mul_le_mul_of_nonneg_left hle bot_le).trans_eq
        (ENNReal.mul_div_cancel hκ_pos.ne' (ENNReal.natCast_ne_top κ_mult))
    have hne : klDiv (ν : Measure ℕ) π ≠ ∞ := by
      have h2 := h1.trans_lt ENNReal.ofReal_lt_top
      exact fun h ↦ by simp [h, ENNReal.mul_top hκ_pos.ne'] at h2
    rw [← ENNReal.toReal_natCast κ_mult, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith [I_nn.coe_nonneg]) h1
  have hν_m1_sum :
      (∑ k ∈ Finset.Iic K, (k : ℝ) * (ν : Measure ℕ).real {k}) = b / (κ_mult : ℝ) := by
    rw [← hν_m1]
    have h := (fintype_measure_integral _ K hν_supp (fun k : ℕ ↦ (k : ℝ))).2.symm
    simpa [smul_eq_mul, mul_comm] using h
  have hν_w_sum :
      (∑ k ∈ Finset.Iic K, (ν : Measure ℕ).real {k} • w k) = ∫ k, w k ∂(ν : Measure ℕ) :=
    (fintype_measure_integral _ K hν_supp w).2.symm
  have hν_sum1 : (∑ k ∈ Finset.Iic K, (ν : Measure ℕ).real {k}) = 1 := by
    rw [sum_measureReal_singleton, Measure.real_def, nat_measure_Iic_eq_univ K hν_supp,
      measure_univ, ENNReal.toReal_one]
  let c : ℕ → ℕ → ℕ := fun N k ↦
    let M := κ_mult * N
    let m := alohaParticipants b N
    let N₂ := ∑ j ∈ Finset.Icc 2 K, ⌊(M : ℝ) * (ν : Measure ℕ).real {j}⌋₊
    let S₂ := ∑ j ∈ Finset.Icc 2 K, j * ⌊(M : ℝ) * (ν : Measure ℕ).real {j}⌋₊
    if k = 0 then M - N₂ - (m - S₂) else if k = 1 then m - S₂
    else if k ≤ K then ⌊(M : ℝ) * (ν : Measure ℕ).real {k}⌋₊ else 0
  have hc_ev : ∀ᶠ N : ℕ in atTop,
      (∑ k ∈ Finset.Iic K, c N k = κ_mult * N) ∧
      (∑ k ∈ Finset.Iic K, k * c N k = alohaParticipants b N) := by
    let C_K : ℝ := 1 + ∑ j ∈ Finset.Icc 2 K, (j : ℝ)
    have hN0_ev : ∀ᶠ N : ℕ in atTop,
        C_K < (κ_mult * N : ℕ) * (ν : Measure ℕ).real {0} ∧
        1 < (κ_mult * N : ℕ) * (ν : Measure ℕ).real {1} := by
      have h0 : Tendsto (fun N : ℕ ↦ ((κ_mult * N : ℕ) : ℝ) * (ν : Measure ℕ).real {0})
          atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun n hn ↦
          le_trans hn (Nat.le_mul_of_pos_left n hκ)⟩)).atTop_mul_const hν0_pos
      have h1 : Tendsto (fun N : ℕ ↦ ((κ_mult * N : ℕ) : ℝ) * (ν : Measure ℕ).real {1})
          atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun n hn ↦
          le_trans hn (Nat.le_mul_of_pos_left n hκ)⟩)).atTop_mul_const hν1_pos
      exact ((tendsto_atTop.mp h0 (C_K + 1)).and (tendsto_atTop.mp h1 2)).mono
        fun _ ⟨h0', h1'⟩ ↦ ⟨by linarith, by linarith⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ), hN0_ev] with N hN ⟨hbig0, hbig1⟩
    let M := κ_mult * N
    let m := alohaParticipants b N
    let N₂ := ∑ j ∈ Finset.Icc 2 K, ⌊(M : ℝ) * (ν : Measure ℕ).real {j}⌋₊
    let S₂ := ∑ j ∈ Finset.Icc 2 K, j * ⌊(M : ℝ) * (ν : Measure ℕ).real {j}⌋₊
    have hIic_split0 : Finset.Iic K = insert 0 (insert 1 (Finset.Icc 2 K)) := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
    have hsplit_sum : ∀ f : ℕ → ℕ, (∑ k ∈ Finset.Iic K, f k) =
        f 0 + f 1 + ∑ j ∈ Finset.Icc 2 K, f j := fun f ↦ by
      rw [hIic_split0, Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc]
    have hsplit_R : ∀ f : ℕ → ℝ, (∑ k ∈ Finset.Iic K, f k) =
        f 0 + f 1 + ∑ j ∈ Finset.Icc 2 K, f j := fun f ↦ by
      rw [hIic_split0, Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc]
    have hm_gt : b * (N : ℝ) - 1 < (m : ℝ) := by
      dsimp [m]; rw [alohaParticipants_def]; exact Nat.sub_one_lt_floor _
    have hm_le : (m : ℝ) ≤ b * (N : ℝ) := alohaParticipants_le_mul hb.le N
    have hS₂_le : (S₂ : ℝ) ≤ b * (N : ℝ) - (M : ℝ) * (ν : Measure ℕ).real {1} := by
      have h1 : (S₂ : ℝ) ≤
          ∑ j ∈ Finset.Icc 2 K, (j : ℝ) * ((M : ℝ) * (ν : Measure ℕ).real {j}) := by
        push_cast [S₂]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)) (Nat.cast_nonneg _)
      have h2 := hsplit_R (fun k ↦ (k : ℝ) * ((M : ℝ) * (ν : Measure ℕ).real {k}))
      have hsum_bN : (∑ k ∈ Finset.Iic K, (k : ℝ) * ((M : ℝ) * (ν : Measure ℕ).real {k})) =
          b * (N : ℝ) := by
        rw [show (∑ k ∈ Finset.Iic K, (k : ℝ) * ((M : ℝ) * (ν : Measure ℕ).real {k})) =
            (M : ℝ) * ∑ k ∈ Finset.Iic K, (k : ℝ) * (ν : Measure ℕ).real {k} from by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          hν_m1_sum]
        push_cast [M]; field_simp
      rw [hsum_bN] at h2
      simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add] at h2
      linarith
    have hS₂_le_m : S₂ ≤ m := Nat.cast_le.mp (by linarith : (S₂ : ℝ) ≤ (m : ℝ))
    have hN₂_m_le_M : N₂ + (m - S₂) ≤ M := by
      refine (Nat.cast_le (α := ℝ)).mp ?_
      have herr : ∀ j ∈ Finset.Icc 2 K,
          (M : ℝ) * (ν : Measure ℕ).real {j} - (⌊(M : ℝ) * (ν : Measure ℕ).real {j}⌋₊ : ℝ) ≤ 1 :=
        fun j _ ↦ by linarith [Nat.lt_floor_add_one ((M : ℝ) * (ν : Measure ℕ).real {j})]
      have herr_sum : ∑ j ∈ Finset.Icc 2 K, ((j : ℝ) - 1) *
          ((M : ℝ) * (ν : Measure ℕ).real {j} - (⌊(M : ℝ) * (ν : Measure ℕ).real {j}⌋₊ : ℝ)) ≤
          ∑ j ∈ Finset.Icc 2 K, (j : ℝ) :=
        Finset.sum_le_sum fun j hj ↦ by
          have hj2 : (1 : ℝ) ≤ (j : ℝ) := by
            exact_mod_cast le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hj).1
          have hnn : 0 ≤ (M : ℝ) * (ν : Measure ℕ).real {j} -
              (⌊(M : ℝ) * (ν : Measure ℕ).real {j}⌋₊ : ℝ) :=
            sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg))
          exact (mul_le_of_le_one_right (by linarith) (herr j hj)).trans (by linarith)
      have htot_R : (M : ℝ) = (M : ℝ) * (ν : Measure ℕ).real {0} +
          (M : ℝ) * (ν : Measure ℕ).real {1} +
          ∑ j ∈ Finset.Icc 2 K, (M : ℝ) * (ν : Measure ℕ).real {j} := by
        have h := hsplit_R fun k ↦ (M : ℝ) * (ν : Measure ℕ).real {k}
        rw [← Finset.mul_sum, hν_sum1, mul_one] at h
        exact h
      have hbN_R : b * (N : ℝ) = (M : ℝ) * (ν : Measure ℕ).real {1} +
          ∑ j ∈ Finset.Icc 2 K, (j : ℝ) * ((M : ℝ) * (ν : Measure ℕ).real {j}) := by
        have hsum_bN : (∑ k ∈ Finset.Iic K, (k : ℝ) * ((M : ℝ) * (ν : Measure ℕ).real {k})) =
            b * (N : ℝ) := by
          rw [show (∑ k ∈ Finset.Iic K, (k : ℝ) * ((M : ℝ) * (ν : Measure ℕ).real {k})) =
              (M : ℝ) * ∑ k ∈ Finset.Iic K, (k : ℝ) * (ν : Measure ℕ).real {k} from by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
            hν_m1_sum]
          push_cast [M]; field_simp
        have h := hsplit_R fun k ↦ (k : ℝ) * ((M : ℝ) * (ν : Measure ℕ).real {k})
        rw [hsum_bN] at h
        simpa only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add] using h
      have hcast_eq : (N₂ : ℝ) + ((m - S₂ : ℕ) : ℝ) =
          (N₂ : ℝ) + (m : ℝ) - (S₂ : ℝ) := by rw [Nat.cast_sub hS₂_le_m]; ring
      rw [Nat.cast_add, hcast_eq]
      have hdiff : (M : ℝ) - ((N₂ : ℝ) + (m : ℝ) - (S₂ : ℝ)) =
          (M : ℝ) * (ν : Measure ℕ).real {0} + (b * (N : ℝ) - (m : ℝ)) -
          ∑ j ∈ Finset.Icc 2 K, ((j : ℝ) - 1) *
            ((M : ℝ) * (ν : Measure ℕ).real {j} -
              (⌊(M : ℝ) * (ν : Measure ℕ).real {j}⌋₊ : ℝ)) := by
        have hN₂_R : (N₂ : ℝ) =
            ∑ j ∈ Finset.Icc 2 K, (⌊(M : ℝ) * (ν : Measure ℕ).real {j}⌋₊ : ℝ) := by
          push_cast [N₂]; rfl
        have hS₂_R : (S₂ : ℝ) =
            ∑ j ∈ Finset.Icc 2 K, (j : ℝ) * (⌊(M : ℝ) * (ν : Measure ℕ).real {j}⌋₊ : ℝ) := by
          push_cast [S₂]; rfl
        have hsum_split : ∑ j ∈ Finset.Icc 2 K, ((j : ℝ) - 1) *
            ((M : ℝ) * (ν : Measure ℕ).real {j} -
              (⌊(M : ℝ) * (ν : Measure ℕ).real {j}⌋₊ : ℝ)) =
            (∑ j ∈ Finset.Icc 2 K, (j : ℝ) * ((M : ℝ) * (ν : Measure ℕ).real {j})) -
            (∑ j ∈ Finset.Icc 2 K, (M : ℝ) * (ν : Measure ℕ).real {j}) -
            (S₂ : ℝ) + (N₂ : ℝ) := by
          rw [hS₂_R, hN₂_R]
          simp_rw [sub_mul, mul_sub, one_mul, Finset.sum_sub_distrib]
          ring
        linarith only [htot_R, hbN_R, hsum_split]
      linarith
    have h01 : c N 0 + c N 1 + N₂ = M := by
      change (M - N₂ - (m - S₂)) + (m - S₂) + N₂ = M; omega
    have h12 : 0 * c N 0 + 1 * c N 1 + S₂ = m := by
      change 0 * (M - N₂ - (m - S₂)) + 1 * (m - S₂) + S₂ = m; omega
    refine ⟨?_, ?_⟩
    · rw [hsplit_sum (c N)]; convert h01 using 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj2 := (Finset.mem_Icc.mp hj).1; have hjK := (Finset.mem_Icc.mp hj).2
      dsimp [c, M]; simp [show j ≠ 0 by omega, show j ≠ 1 by omega, hjK]
    · rw [hsplit_sum (fun k ↦ k * c N k)]; convert h12 using 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj2 := (Finset.mem_Icc.mp hj).1; have hjK := (Finset.mem_Icc.mp hj).2
      dsimp [c, M]; simp [show j ≠ 0 by omega, show j ≠ 1 by omega, hjK]
  have hc_lim : ∀ k ∈ Finset.Iic K,
      Tendsto (fun N : ℕ ↦ (c N k : ℝ) / ((κ_mult * N : ℕ) : ℝ)) atTop
        (𝓝 ((ν : Measure ℕ).real {k})) := by
    intro k hk
    let M : ℕ → ℕ := fun N ↦ κ_mult * N
    have hM_top : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun m hm ↦
        le_trans hm (Nat.le_mul_of_pos_left m hκ)⟩)
    have h1_div_M : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (M N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hM_top
    have hc_2 : ∀ j ∈ Finset.Icc 2 K,
        Tendsto (fun N : ℕ ↦ (⌊(M N : ℝ) * (ν : Measure ℕ).real {j}⌋₊ : ℝ) / (M N : ℝ)) atTop
          (𝓝 ((ν : Measure ℕ).real {j})) := fun j _ ↦ by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by rw [← sub_zero ((ν : Measure ℕ).real {j})]; exact tendsto_const_nhds.sub h1_div_M)
        tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
        have hMpos : (0 : ℝ) < (M N : ℝ) := by positivity
        rw [le_div_iff₀ hMpos, sub_mul, div_mul_cancel₀ _ hMpos.ne']
        linarith [Nat.lt_floor_add_one ((M N : ℝ) * (ν : Measure ℕ).real {j})]
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
        have hMpos : (0 : ℝ) < (M N : ℝ) := by positivity
        exact (div_le_iff₀ hMpos).mpr
          ((Nat.floor_le (mul_nonneg hMpos.le measureReal_nonneg)).trans_eq (mul_comm _ _))
    have hIic_split : Finset.Iic K = insert 0 (insert 1 (Finset.Icc 2 K)) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hc1_lim : Tendsto (fun N : ℕ ↦ (c N 1 : ℝ) / (M N : ℝ)) atTop
        (𝓝 ((ν : Measure ℕ).real {1})) := by
      have hm_lim : Tendsto (fun N : ℕ ↦ (alohaParticipants b N : ℝ) / (M N : ℝ)) atTop
          (𝓝 (b / (κ_mult : ℝ))) :=
        ((tendsto_alohaParticipants_div hb.le).div_const (κ_mult : ℝ)).congr'
          (Eventually.of_forall fun N ↦ by dsimp [M]; push_cast; ring)
      have h1_eq : ∀ᶠ N : ℕ in atTop,
          (c N 1 : ℝ) / (M N : ℝ) = (alohaParticipants b N : ℝ) / (M N : ℝ) -
            ∑ j ∈ Finset.Icc 2 K, (j : ℝ) *
              ((⌊(M N : ℝ) * (ν : Measure ℕ).real {j}⌋₊ : ℝ) / (M N : ℝ)) := by
        filter_upwards [eventually_ge_atTop (1 : ℕ), hc_ev] with N hN ⟨_, hsum⟩
        have hMpos : (0 : ℝ) < (M N : ℝ) := by positivity
        have hsumR : (c N 1 : ℝ) + ∑ j ∈ Finset.Icc 2 K, (j : ℝ) * (c N j : ℝ) =
            (alohaParticipants b N : ℝ) := by
          have := congrArg (Nat.cast (R := ℝ)) hsum; push_cast at this
          rw [hIic_split, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at this
          simpa using this
        have hc_eq : ∀ j ∈ Finset.Icc 2 K,
            (c N j : ℝ) = (⌊(M N : ℝ) * (ν : Measure ℕ).real {j}⌋₊ : ℝ) := fun j hj ↦ by
          have hj2 := (Finset.mem_Icc.mp hj).1; have hjK := (Finset.mem_Icc.mp hj).2
          dsimp [c, M]; simp [show j ≠ 0 by omega, show j ≠ 1 by omega, hjK]
        rw [div_eq_iff hMpos.ne', sub_mul, div_mul_cancel₀ _ hMpos.ne', Finset.sum_mul]
        have : ∑ j ∈ Finset.Icc 2 K, (j : ℝ) * ((⌊(M N : ℝ) * (ν : Measure ℕ).real {j}⌋₊ : ℝ) /
            (M N : ℝ)) * (M N : ℝ) = ∑ j ∈ Finset.Icc 2 K, (j : ℝ) * (c N j : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [mul_assoc, div_mul_cancel₀ _ hMpos.ne', hc_eq j hj]
        linarith
      have hval : b / (κ_mult : ℝ) - ∑ j ∈ Finset.Icc 2 K, (j : ℝ) * (ν : Measure ℕ).real {j} =
          (ν : Measure ℕ).real {1} := by
        have h1 := hν_m1_sum
        rw [hIic_split, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at h1
        simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add] at h1
        linarith
      rw [← hval]
      exact (hm_lim.sub (tendsto_finset_sum' _ fun j hj ↦ tendsto_const_nhds.mul
        (hc_2 j hj))).congr' (h1_eq.mono fun _ h ↦ h.symm)
    by_cases hk0 : k = 0
    · subst hk0
      have h0_eq : ∀ᶠ N : ℕ in atTop,
          (c N 0 : ℝ) / (M N : ℝ) = 1 - (c N 1 : ℝ) / (M N : ℝ) -
            ∑ j ∈ Finset.Icc 2 K, (c N j : ℝ) / (M N : ℝ) := by
        filter_upwards [eventually_ge_atTop (1 : ℕ), hc_ev] with N hN ⟨hsum, _⟩
        have hMpos : (0 : ℝ) < (M N : ℝ) := by positivity
        have hsumR : (c N 0 : ℝ) + (c N 1 : ℝ) +
            ∑ j ∈ Finset.Icc 2 K, (c N j : ℝ) = (M N : ℝ) := by
          have := congrArg (Nat.cast (R := ℝ)) hsum
          push_cast at this
          rw [hIic_split, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
            ← add_assoc] at this
          dsimp [M]; push_cast; exact this
        rw [div_eq_iff hMpos.ne', sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hMpos.ne',
          Finset.sum_mul]
        have hsd : ∑ j ∈ Finset.Icc 2 K, (c N j : ℝ) / (M N : ℝ) * (M N : ℝ) =
            ∑ j ∈ Finset.Icc 2 K, (c N j : ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ div_mul_cancel₀ _ hMpos.ne'
        linarith
      have hsum_lim : Tendsto (fun N : ℕ ↦ 1 - (c N 1 : ℝ) / (M N : ℝ) -
          ∑ j ∈ Finset.Icc 2 K, (c N j : ℝ) / (M N : ℝ)) atTop
          (𝓝 (1 - (ν : Measure ℕ).real {1} - ∑ j ∈ Finset.Icc 2 K, (ν : Measure ℕ).real {j})) :=
        (tendsto_const_nhds.sub hc1_lim).sub (tendsto_finset_sum' _ fun j hj ↦
          (hc_2 j hj).congr' (Eventually.of_forall fun N ↦ by
            have hj2 := (Finset.mem_Icc.mp hj).1; have hjK := (Finset.mem_Icc.mp hj).2
            dsimp [c, M]; simp [show j ≠ 0 by omega, show j ≠ 1 by omega, hjK]))
      have hval0 :
          1 - (ν : Measure ℕ).real {1} - ∑ j ∈ Finset.Icc 2 K, (ν : Measure ℕ).real {j} =
          (ν : Measure ℕ).real {0} := by
        have h1 := hν_sum1
        rw [hIic_split, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at h1
        linarith
      rw [← hval0]
      exact hsum_lim.congr' (h0_eq.mono fun _ h ↦ h.symm)
    · by_cases hk1 : k = 1
      · subst hk1; exact hc1_lim
      · have hk2 : 2 ≤ k := by omega
        have hkK := Finset.mem_Iic.mp hk
        exact (hc_2 k (Finset.mem_Icc.mpr ⟨hk2, hkK⟩)).congr' (Eventually.of_forall fun N ↦ by
          dsimp [c, M]; simp [hk0, hk1, hkK])
  have hw_lim : Tendsto (fun N : ℕ ↦
      (κ_mult : ℝ) • ∑ k ∈ Finset.Iic K, ((c N k : ℝ) / ((κ_mult * N : ℕ) : ℝ)) • w k) atTop
      (𝓝 ((κ_mult : ℝ) • ∫ k, w k ∂(ν : Measure ℕ))) := by
    rw [← hν_w_sum]
    exact tendsto_const_nhds.smul
      (tendsto_finset_sum' _ fun k hk ↦ (hc_lim k hk).smul tendsto_const_nhds)
  have hkl_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Iic K,
      ((c N k : ℝ) / ((κ_mult * N : ℕ) : ℝ)) *
        Real.log (((c N k : ℝ) / ((κ_mult * N : ℕ) : ℝ)) / π.real {k})) atTop
      (𝓝 ((klDiv (ν : Measure ℕ) π).toReal)) := by
    have hkl_val : (klDiv (ν : Measure ℕ) π).toReal = ∑ k ∈ Finset.Iic K,
        (ν : Measure ℕ).real {k} * Real.log ((ν : Measure ℕ).real {k} / π.real {k}) := by
      rw [fintype_klDiv_poisson_eq (ν : Measure ℕ) hr_pos K hν_supp, ENNReal.toReal_ofReal]
      have hterm : ∀ k ∈ Finset.Iic K, (ν : Measure ℕ).real {k} - π.real {k} ≤
          (ν : Measure ℕ).real {k} * Real.log ((ν : Measure ℕ).real {k} / π.real {k}) := by
        intro k _
        have hq := hπ_pos k
        rcases (measureReal_nonneg (μ := (ν : Measure ℕ)) (s := {k})).eq_or_lt with hp0 | hp
        · rw [← hp0, zero_mul]; linarith
        · have h1 := Real.log_le_sub_one_of_pos (div_pos hq hp)
          have h2 : (ν : Measure ℕ).real {k} * Real.log (π.real {k} / (ν : Measure ℕ).real {k}) ≤
              π.real {k} - (ν : Measure ℕ).real {k} := by
            have := mul_le_mul_of_nonneg_left h1 hp.le
            rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one] at this
            exact this
          have h3 : Real.log ((ν : Measure ℕ).real {k} / π.real {k}) =
              -Real.log (π.real {k} / (ν : Measure ℕ).real {k}) := by
            rw [Real.log_div hp.ne' hq.ne', Real.log_div hq.ne' hp.ne']; ring
          rw [h3, mul_neg]; linarith
      have hsum_pi : ∑ k ∈ Finset.Iic K, π.real {k} ≤ 1 := by
        rw [sum_measureReal_singleton, Finset.coe_Iic]; exact measureReal_le_one
      have hsub := Finset.sum_le_sum hterm
      rw [Finset.sum_sub_distrib, hν_sum1] at hsub
      linarith
    rw [hkl_val]
    refine tendsto_finset_sum' _ fun k hk ↦ ?_
    have hcont : Continuous (fun t : ℝ ↦ t * Real.log (t / π.real {k})) := by
      have hfun : (fun t : ℝ ↦ t * Real.log (t / π.real {k})) =
          fun t : ℝ ↦ t * Real.log t - t * Real.log (π.real {k}) := by
        ext t
        by_cases ht : t = 0
        · simp [ht]
        · rw [Real.log_div ht (hπ_pos k).ne', mul_sub]
      rw [hfun]
      exact Real.continuous_mul_log.sub (continuous_id.mul continuous_const)
    exact hcont.continuousAt.tendsto.comp (hc_lim k hk)
  let P_poi : ∀ N, Measure (Fin (κ_mult * N) → ℕ) := fun N ↦
    Measure.pi fun _ : Fin (κ_mult * N) ↦ π
  let f_ref : ∀ N, (Fin (κ_mult * N) → ℕ) → ℝ × W := fun N u ↦
    ((∑ j, (u j : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ j, w (u j))
  let S_type : ∀ N, Set (Fin (κ_mult * N) → ℕ) := fun N ↦
    {u | (∀ j, u j ≤ K) ∧
      ∀ k ∈ Finset.Iic K, (Finset.univ.filter fun j ↦ u j = k).card = c N k}
  have hx2_eq : x.2 = (κ_mult : ℝ) • ∫ k, w k ∂(μ : Measure ℕ) := by
    rw [hμ_m2, smul_inv_smul₀ hκ0]
  have hν_x2 : dist ((κ_mult : ℝ) • ∫ k, w k ∂(ν : Measure ℕ)) x.2 < δ / 2 := by
    rw [hx2_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc (κ_mult : ℝ) * ‖(∫ k, w k ∂(ν : Measure ℕ)) - ∫ k, w k ∂(μ : Measure ℕ)‖
        < (κ_mult : ℝ) * (δ / (2 * (κ_mult : ℝ))) :=
          mul_lt_mul_of_pos_left hν_w (Nat.cast_pos.mpr hκ)
      _ = δ / 2 := by field_simp [hκ0]
  have hm_ball_ev : ∀ᶠ N : ℕ in atTop, dist ((alohaParticipants b N : ℝ) / (N : ℝ)) b < δ :=
    Metric.tendsto_nhds.mp (tendsto_alohaParticipants_div hb.le) δ hδ
  have hw_ball_ev : ∀ᶠ N : ℕ in atTop,
      dist ((κ_mult : ℝ) • ∑ k ∈ Finset.Iic K, ((c N k : ℝ) / ((κ_mult * N : ℕ) : ℝ)) • w k)
        ((κ_mult : ℝ) • ∫ k, w k ∂(ν : Measure ℕ)) < δ / 2 :=
    Metric.tendsto_nhds.mp hw_lim (δ / 2) (half_pos hδ)
  have hkl_ev : ∀ᶠ N : ℕ in atTop,
      (κ_mult : ℝ) * ∑ k ∈ Finset.Iic K,
          ((c N k : ℝ) / ((κ_mult * N : ℕ) : ℝ)) *
            Real.log (((c N k : ℝ) / ((κ_mult * N : ℕ) : ℝ)) / π.real {k}) <
        (κ_mult : ℝ) * (klDiv (ν : Measure ℕ) π).toReal + ε :=
    (tendsto_order.mp (hkl_lim.const_mul (κ_mult : ℝ))).2 _ (lt_add_of_pos_right _ hε)
  have hN_err_ev : ∀ᶠ N : ℕ in atTop,
      ((K + 1 : ℕ) : ℝ) ^ 2 * (κ_mult : ℝ) / ε ^ 2 ≤ (N : ℝ) :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)
  have hmain : ∀ᶠ N : ℕ in atTop,
      ENNReal.ofReal (Real.exp ((N : ℝ) * z)) ≤ P N (Metric.ball x δ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hc_ev, hm_ball_ev, hw_ball_ev, hkl_ev, hN_err_ev]
      with N hN ⟨hsum_c, hsum_kc⟩ hm_d hw_d hkl_lt hN_err
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let M : ℕ := κ_mult * N
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hM1 : 1 ≤ M := Nat.mul_le_mul hκ hN
    have hsub : S_type N ⊆ f_ref N ⁻¹'
        ({y : ℝ × W | y.1 = (alohaParticipants b N : ℝ) / (N : ℝ)} ∩ Metric.ball x δ) := by
      intro u hu
      have hu1 : (f_ref N u).1 = (alohaParticipants b N : ℝ) / (N : ℝ) := by
        dsimp [f_ref]
        congr 1
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Iic K) (g := u)
          (fun j _ ↦ Finset.mem_Iic.mpr (hu.1 j))]
        have hfib : ∑ k ∈ Finset.Iic K, ∑ j ∈ Finset.univ.filter (fun j ↦ u j = k), (u j : ℝ) =
            ∑ k ∈ Finset.Iic K, ((k * c N k : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]),
            Finset.sum_const, nsmul_eq_mul, hu.2 k hk, Nat.cast_mul, mul_comm]
        rw [hfib, ← Nat.cast_sum, hsum_kc]
      have hu2 : (f_ref N u).2 = (κ_mult : ℝ) •
          ∑ k ∈ Finset.Iic K, ((c N k : ℝ) / ((κ_mult * N : ℕ) : ℝ)) • w k := by
        dsimp [f_ref]
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Iic K) (g := u)
          (fun j _ ↦ Finset.mem_Iic.mpr (hu.1 j))]
        have hfib : ∑ k ∈ Finset.Iic K, ∑ j ∈ Finset.univ.filter (fun j ↦ u j = k), w (u j) =
            ∑ k ∈ Finset.Iic K, (c N k : ℝ) • w k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]),
            Finset.sum_const, hu.2 k hk, Nat.cast_smul_eq_nsmul]
        rw [hfib, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul, smul_smul]; congr 1
        rw [Nat.cast_mul]; field_simp [hκ0, hNpos.ne']
      refine ⟨hu1, ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨by rwa [hu1, hxb], ?_⟩
      rw [hu2]
      exact (dist_triangle _ ((κ_mult : ℝ) • ∫ k, w k ∂(ν : Measure ℕ)) x.2).trans_lt (by linarith)
    have hP_ge : (P_poi N).real (S_type N) ≤ (P N).real (Metric.ball x δ) := by
      have hmeas_E : MeasurableSet
          ({y : ℝ × W | y.1 = (alohaParticipants b N : ℝ) / (N : ℝ)} ∩ Metric.ball x δ) :=
        (isClosed_eq continuous_fst continuous_const).measurableSet.inter
          Metric.isOpen_ball.measurableSet
      have hRN := hP_RN1 N hN (Metric.ball x δ) Metric.isOpen_ball.measurableSet
      have hpoi_pos := poissonMeasure_real_singleton_pos (alohaParticipants b N)
        (r := Real.toNNReal (b * (N : ℝ))) (Real.toNNReal_pos.mpr (by positivity))
      have hpoi_inv : 1 ≤ ((poissonMeasure (Real.toNNReal (b * (N : ℝ)))).real
          {alohaParticipants b N})⁻¹ :=
        one_le_inv₀ hpoi_pos |>.mpr measureReal_le_one
      have hmap_eq : ((Measure.pi fun _ : Fin (κ_mult * N) ↦
          poissonMeasure (Real.toNNReal (b * 1 / (κ_mult : ℝ)))).map (f_ref N)).real
          ({y : ℝ × W | y.1 = (alohaParticipants b N : ℝ) / (N : ℝ)} ∩ Metric.ball x δ) =
          (P_poi N).real (f_ref N ⁻¹'
            ({y : ℝ × W | y.1 = (alohaParticipants b N : ℝ) / (N : ℝ)} ∩ Metric.ball x δ)) := by
        simp only [Measure.real_def, P_poi, π, r_single, mul_one]
        rw [Measure.map_apply (measurable_of_countable _) hmeas_E]
      rw [hRN, hmap_eq]
      calc (P_poi N).real (S_type N)
          = 1 * (P_poi N).real (S_type N) := (one_mul _).symm
        _ ≤ ((poissonMeasure (Real.toNNReal (b * (N : ℝ)))).real {alohaParticipants b N})⁻¹ *
              (P_poi N).real (f_ref N ⁻¹'
                ({y : ℝ × W | y.1 = (alohaParticipants b N : ℝ) / (N : ℝ)} ∩ Metric.ball x δ)) :=
            mul_le_mul hpoi_inv (measureReal_mono hsub) measureReal_nonneg (by positivity)
    have htype_eq : (P_poi N).real (S_type N) =
        ((M.factorial : ℝ) / ∏ k ∈ Finset.Iic K, ((c N k).factorial : ℝ)) *
          ∏ k ∈ Finset.Iic K, (π.real {k}) ^ (c N k) :=
      pi_poisson_type_class_real (c N) hsum_c
    have hprod_fact_pos : 0 < ∏ k ∈ Finset.Iic K, ((c N k).factorial : ℝ) :=
      Finset.prod_pos fun k _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hprod_pi_pos : 0 < ∏ k ∈ Finset.Iic K, (π.real {k}) ^ (c N k) :=
      Finset.prod_pos fun k _ ↦ pow_pos (hπ_pos k) _
    have htype_pos : 0 < (P_poi N).real (S_type N) := by
      rw [htype_eq]
      exact mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) hprod_fact_pos) hprod_pi_pos
    have hlog_type : Real.log ((P_poi N).real (S_type N)) =
        Real.log (M.factorial : ℝ) -
          (∑ k ∈ Finset.Iic K, Real.log ((c N k).factorial : ℝ)) +
          ∑ k ∈ Finset.Iic K, (c N k : ℝ) * Real.log (π.real {k}) := by
      rw [htype_eq, Real.log_mul (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
          hprod_fact_pos).ne' hprod_pi_pos.ne',
        Real.log_div (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne' hprod_fact_pos.ne',
        Real.log_prod (fun k _ ↦ (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'),
        Real.log_prod (fun k _ ↦ (pow_pos (hπ_pos k) _).ne')]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ Real.log_pow _ _
    have hsum_c_R : ∑ k ∈ Finset.Iic K, (c N k : ℝ) = (M : ℝ) := by
      rw [← Nat.cast_sum, hsum_c]
    have hst_sum : ∑ k ∈ Finset.Iic K, Real.log ((c N k).factorial : ℝ) ≤
        (∑ k ∈ Finset.Iic K, ((c N k : ℝ) * Real.log (c N k : ℝ) - (c N k : ℝ))) +
          ((K + 1 : ℕ) : ℝ) * (Real.log (M : ℝ) / 2 + 1) := by
      have hterm : ∀ k ∈ Finset.Iic K, Real.log ((c N k).factorial : ℝ) ≤
          ((c N k : ℝ) * Real.log (c N k : ℝ) - (c N k : ℝ)) + (Real.log (M : ℝ) / 2 + 1) := by
        intro k hk
        have hck_le : c N k ≤ M :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk).trans_eq hsum_c
        have hmax_le : max (c N k : ℝ) 1 ≤ (M : ℝ) :=
          max_le (Nat.cast_le.mpr hck_le) (Nat.one_le_cast.mpr hM1)
        have hlog_le : Real.log (max (c N k : ℝ) 1) ≤ Real.log (M : ℝ) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_le
        linarith [log_factorial_le_self_mul_log_sub_add' (c N k)]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Iic, nsmul_eq_mul]
    have hkl_alg : ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) -
        (∑ k ∈ Finset.Iic K, ((c N k : ℝ) * Real.log (c N k : ℝ) - (c N k : ℝ))) +
        (∑ k ∈ Finset.Iic K, (c N k : ℝ) * Real.log (π.real {k})) =
        -(M : ℝ) * ∑ k ∈ Finset.Iic K,
          ((c N k : ℝ) / (M : ℝ)) * Real.log (((c N k : ℝ) / (M : ℝ)) / π.real {k}) := by
      rw [Finset.sum_sub_distrib, hsum_c_R, show (M : ℝ) * Real.log (M : ℝ) =
          ∑ k ∈ Finset.Iic K, (c N k : ℝ) * Real.log (M : ℝ) by
            rw [← Finset.sum_mul, hsum_c_R],
        Finset.mul_sum]
      have hcomb : (∑ k ∈ Finset.Iic K, (c N k : ℝ) * Real.log (M : ℝ)) - (M : ℝ) -
          ((∑ k ∈ Finset.Iic K, (c N k : ℝ) * Real.log (c N k : ℝ)) - (M : ℝ)) +
          (∑ k ∈ Finset.Iic K, (c N k : ℝ) * Real.log (π.real {k})) =
          ∑ k ∈ Finset.Iic K, ((c N k : ℝ) * Real.log (M : ℝ) -
            (c N k : ℝ) * Real.log (c N k : ℝ) + (c N k : ℝ) * Real.log (π.real {k})) := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
      rw [hcomb]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hck : (c N k : ℝ) = 0
      · simp [hck]
      · rw [Real.log_div (div_ne_zero hck hMpos.ne') (hπ_pos k).ne',
          Real.log_div hck hMpos.ne']
        field_simp [hMpos.ne']; ring
    have herr_le : ((K + 1 : ℕ) : ℝ) * (Real.log (M : ℝ) / 2 + 1) ≤ ε * (N : ℝ) := by
      have hlog_sqrt : Real.log (M : ℝ) / 2 + 1 ≤ Real.sqrt (M : ℝ) := by
        have hs_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
        have h1 := Real.log_le_sub_one_of_pos hs_pos
        rw [Real.log_sqrt hMpos.le] at h1
        linarith
      have hsq : (((K + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ)) ^ 2 ≤ (ε * (N : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hMpos.le, mul_pow]
        have h1 : ((K + 1 : ℕ) : ℝ) ^ 2 * (κ_mult : ℝ) ≤ ε ^ 2 * (N : ℝ) := by
          have := mul_le_mul_of_nonneg_left hN_err (sq_nonneg ε)
          rw [mul_div_cancel₀ _ (sq_pos_of_pos hε).ne'] at this
          exact this
        have h2 := mul_le_mul_of_nonneg_right h1 hNpos.le
        have hM_cast : (M : ℝ) = (κ_mult : ℝ) * (N : ℝ) := by dsimp [M]; push_cast; rfl
        rw [hM_cast]; linarith
      have hsqrt_le : ((K + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) ≤ ε * (N : ℝ) :=
        le_of_sq_le_sq hsq (by positivity)
      exact (mul_le_mul_of_nonneg_left hlog_sqrt (by positivity)).trans hsqrt_le
    have hlog_lb : (N : ℝ) * z ≤ Real.log ((P_poi N).real (S_type N)) := by
      have h1 : -(M : ℝ) * ∑ k ∈ Finset.Iic K,
          ((c N k : ℝ) / (M : ℝ)) * Real.log (((c N k : ℝ) / (M : ℝ)) / π.real {k}) -
          ((K + 1 : ℕ) : ℝ) * (Real.log (M : ℝ) / 2 + 1) ≤
          Real.log ((P_poi N).real (S_type N)) := by
        rw [hlog_type, ← hkl_alg]
        linarith [le_log_factorial_self_mul_log_sub' M, hst_sum]
      have hM_cast : (M : ℝ) = (N : ℝ) * (κ_mult : ℝ) := by
        dsimp [M]; push_cast; ring
      have hkl_N : (M : ℝ) * ∑ k ∈ Finset.Iic K,
          ((c N k : ℝ) / (M : ℝ)) * Real.log (((c N k : ℝ) / (M : ℝ)) / π.real {k}) ≤
          (N : ℝ) * ((I_nn : ℝ) + 2 * ε) := by
        rw [hM_cast, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hNpos.le
        rw [show ((κ_mult * N : ℕ) : ℝ) = (N : ℝ) * (κ_mult : ℝ) by push_cast; ring] at hkl_lt
        linarith [hkl_lt, hν_kl_real]
      have hz_eq : z = -(I_nn : ℝ) - 3 * ε := by dsimp [ε]; ring
      rw [hz_eq]
      nlinarith [h1, hkl_N, herr_le]
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact ((Real.exp_le_exp.mpr hlog_lb).trans_eq (Real.exp_log htype_pos)).trans hP_ge
  exact coe_le_liminf_mul_ennrealLog_of_eventually_exp_le
    (ε := fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
    (eventually_ge_atTop (1 : ℕ) |>.mono fun N hN ↦ inv_pos.mpr (Nat.cast_pos.mpr hN))
    (r := z) (hmain.mono fun N hN ↦ by
      simp only [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
      convert hN using 3
      ring)

end Papers.arxiv_2301_08180
