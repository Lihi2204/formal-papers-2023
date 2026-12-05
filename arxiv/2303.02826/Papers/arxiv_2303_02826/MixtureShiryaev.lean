module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yousef Oleyaeimotlagh, Taposh Banerjee,
   Ahmad Taha, Eugene John, "Quickest Change Detection in Statistically Periodic Processes with
   Unknown Post-Change Distribution", arXiv:2303.02826 (v1), https://arxiv.org/abs/2303.02826v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2303_02826.Multislot

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Mixture Periodic Shiryaev Optimality, Single-Threshold Shiryaev, and Sinusoidal Gaussian Witness

First-order Bayesian asymptotic optimality of the Mixture Periodic Shiryaev (MPS) stopping rule for
multislot quickest change detection, general-prior posterior recursion and asymptotic optimality of
the single-threshold periodic Shiryaev stopping rule, and a concrete `T = 25` five-block sinusoidal
Gaussian multislot model under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_02826.mps_falseAlarmProb_le`,
  `Papers.arxiv_2303_02826.mps_condDetectionDelay_upper_bound`: universal false-alarm validity
  and first-order conditional detection-delay asymptotic optimality `~ |log α| / (I_S + d)` of the
  MPS stopping rule.
* `Papers.arxiv_2303_02826.generalShiryaevBelief`,
  `Papers.arxiv_2303_02826.generalShiryaevBelief_geomPrior_succ`,
  `Papers.arxiv_2303_02826.singleThresholdShiryaevStoppingTime`,
  `Papers.arxiv_2303_02826.singleThresholdShiryaevStoppingTime_mem_falseAlarmClass`,
  `Papers.arxiv_2303_02826.singleThresholdShiryaev_asymptotic_optimality`,
  `Papers.arxiv_2303_02826.singleThresholdShiryaev_asymptotic_optimality_of_pos_rate`:
  single-threshold periodic Shiryaev stopping rule and first-order Bayesian asymptotic optimality.
* `Papers.arxiv_2303_02826.sinusoidalPreMean`, `Papers.arxiv_2303_02826.sinusoidalPreDensity`,
  `Papers.arxiv_2303_02826.sinusoidalPostDensity`,
  `Papers.arxiv_2303_02826.sinusoidalSlotBlock`,
  `Papers.arxiv_2303_02826.sinusoidalSlotFamily`,
  `Papers.arxiv_2303_02826.sinusoidalSlotMixingPMF`,
  `Papers.arxiv_2303_02826.sinusoidalGaussian_multislot_model_valid`: `T = 25` noisy positive
  half-sinusoid Gaussian multislot model jointly inhabiting all multislot hypotheses.

## Source correspondence & errata

* `arXiv:2303.02826v1`, Section 2.2.2 (`main.tex:275-315`, ), Section 4.3
  (`main.tex:1400-1528`, ), and Section 5.2 (`main.tex:1608-1669`).
* When `d = 0` in  (`main.tex:297-312`, `arXiv:2303.02826v1`), the delay upper
  bound requires `\sum_{n=1}^\infty \pi_n |\log \pi_n| < \infty` (automatic when `d > 0`). In
   (`main.tex:1400-1410`, `arXiv:2303.02826v1`), the delay upper bound for
  `S \in \mathcal{S}` requires `p_S > 0` and nonempty `S`.
-/

@[expose] public section

namespace Papers.arxiv_2303_02826

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Topology Asymptotics
open scoped ENNReal NNReal

section AuxHelpers

private lemma sInf_natCast_image_eq_coe_imp {P : ℕ → Prop} {N : ℕ}
    (heq : sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | P n}) = (N : ℕ∞)) : P N := by
  by_contra hPN
  refine absurd (Nat.cast_le.mp ((le_sInf (a := ((N + 1 : ℕ) : ℕ∞)) ?_).trans heq.le)) (by omega)
  rintro _ ⟨k, hkP, rfl⟩; have := Nat.cast_le.mp (heq ▸ sInf_le (Set.mem_image_of_mem _ hkP))
  exact Nat.cast_le.mpr (by have : k ≠ N := fun h ↦ hPN (h ▸ hkP); omega)

private lemma measurableSet_stoppingTime_eq_obsFiltration {𝒳 : Type*} [MeasurableSpace 𝒳]
    {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ) {m : ℕ} (_ : 1 ≤ m) :
    MeasurableSet[obsFiltration 𝒳 m] {ω | τ ω = (m : ℕ∞)} := by
  rw [show {ω | τ ω = (m : ℕ∞)} = {ω | τ ω ≤ (m : ℕ∞)} \ {ω | τ ω ≤ ((m - 1 : ℕ) : ℕ∞)} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; cases τ ω <;> [simp; (norm_cast; omega)]]
  let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 m
  exact (hτ.isStoppingTime m).diff (((obsFiltration 𝒳).mono (Nat.sub_le m 1)) _
    (hτ.isStoppingTime (m - 1)))

private lemma eventually_Ioo_nhdsGT {b : ℝ} (hb : 0 < b) :
    ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0), α ∈ Ioo 0 b :=
  eventually_nhdsWithin_iff.mpr (Filter.mem_of_superset (Iio_mem_nhds hb) fun _ h1 h0 ↦ ⟨h0, h1⟩)

private lemma tendsto_abs_log_nhdsGT :
    Tendsto (fun α : ℝ ↦ |Real.log α|) (nhdsWithin 0 (Ioi 0)) atTop :=
  (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr'
    ((eventually_Ioo_nhdsGT zero_lt_one).mono fun _ h ↦ (abs_of_neg (Real.log_neg h.1 h.2)).symm)

private lemma tsum_eq_sum_range_add_tsum_add (a : ℕ → ℝ≥0∞) (M : ℕ) :
    (∑' n : ℕ, a n) = (∑ n ∈ Finset.range M, a n) + ∑' n : ℕ, a (n + M) := by
  rw [← sum_add_tsum_compl (Finset.range M) a]; congr 1
  let e : ℕ ≃ ↑(Finset.range M : Set ℕ)ᶜ :=
    { toFun := fun n ↦ ⟨n + M, by simp⟩, invFun := fun x ↦ x.1 - M, left_inv := fun _ ↦ by simp,
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Nat.sub_add_cancel
        (by simpa only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt] using hx)) }
  exact (tsum_comp_eq_tsum_of_equiv e fun x ↦ a x.1).symm

private lemma tsum_finset_sum_ennreal {α ι : Type*} (s : Finset ι) (f : α → ι → ℝ≥0∞) :
    (∑' a : α, ∑ i ∈ s, f a i) = ∑ i ∈ s, ∑' a : α, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp_rw [Finset.sum_insert hi]; rw [tsum_add, ih]

private lemma sum_Ico_eq_sum_fin {M : Type*} [AddCommMonoid M] (h : ℕ → M) (k m : ℕ) :
    ∑ i ∈ Finset.Ico k (k + m), h i = ∑ j : Fin m, h (k + j.1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ h (k + j))]
  refine Finset.sum_nbij' (· - k) (k + ·)
    (fun i hi ↦ by obtain ⟨_, _⟩ := Finset.mem_Ico.mp hi; exact Finset.mem_range.mpr (by omega))
    (fun j hj ↦ by have := Finset.mem_range.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun i hi ↦ by have := (Finset.mem_Ico.mp hi).1; omega) (fun _ _ ↦ by omega)
    (fun i hi ↦ by have := (Finset.mem_Ico.mp hi).1; exact congrArg h (by omega))

end AuxHelpers

section MPSOptimality
variable {T : ℕ} [NeZero T] {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma tsum_sum_range_succ_ennreal (a : ℕ → ℕ → ℝ≥0∞) :
    (∑' n : ℕ, ∑ j ∈ Finset.range (n + 1), a j n) = ∑' j : ℕ, ∑' r : ℕ, a j (r + j) := by
  have ht (n : ℕ) : ∑ j ∈ Finset.range (n + 1), a j n = ∑' j : ℕ, if j ≤ n then a j n else 0 := by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun j hj ↦
      ite_eq_right (by have := Finset.mem_range.not.mp hj; omega)]
    exact Finset.sum_congr rfl fun j hj ↦
      (ite_eq_left (by have := Finset.mem_range.mp hj; omega)).symm
  simp_rw [ht]; rw [tsum_comm]; refine tsum_congr fun j ↦ ?_
  rw [tsum_eq_sum_range_add_tsum_add _ j, Finset.sum_eq_zero fun n hn ↦
    ite_eq_right (by have := Finset.mem_range.mp hn; omega), zero_add]
  exact tsum_congr fun r ↦ ite_eq_left (by omega)

private lemma falseAlarmProb_le_of_mpsStat_ge {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i)) {π : ℕ → ℝ}
    (hπ : IsChangePrior π) (hTail : ∀ n, 0 < priorTail π n) {𝒮 : Finset (Finset (Fin T))}
    {p : Finset (Fin T) → ℝ} (hp : IsSlotMixingPMF 𝒮 p) {α : ℝ} (hα : α ∈ Ioo 0 1)
    {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ)
    (hge : ∀ n : ℕ, 1 ≤ n → ∀ ω, τ ω = (n : ℕ∞) → (1 - α) / α ≤ mpsStat f g π 𝒮 p n ω) :
    falseAlarmProb μ f π τ ≤ ENNReal.ofReal α := by
  have hα0 : 0 < α := hα.1; have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hfd := fun i ↦ (hf i).isDensity
  let _ := isProbabilityMeasure_preChangeLaw hfd
  let gS (S : Finset (Fin T)) := multislotDensity f g S
  let lr (S : Finset (Fin T)) (i : ℕ) (ω : ℕ → 𝒳) : ℝ :=
    gS S (slotIdx T i) (ω i) / f (slotIdx T i) (ω i)
  let E (n : ℕ) : Set (ℕ → 𝒳) := {ω | τ ω = ((n + 1 : ℕ) : ℕ∞)}
  have hE_obs (n : ℕ) := measurableSet_stoppingTime_eq_obsFiltration hτ (Nat.succ_pos n)
  have hE_m (n : ℕ) : MeasurableSet (E n) := ((obsFiltration 𝒳).le (n + 1)) _ (hE_obs n)
  have hFA1 : falseAlarmProb μ f π τ ≤ 1 := by
    let _ := isProbabilityMeasure_jointChangePointLaw hπ hfd hfd
    rw [← falseAlarmProbWith_eq_falseAlarmProb hτ hfd hfd, falseAlarmProbWith_def]
    exact prob_le_one
  have hcomp_sum : (∑' j : ℕ, ENNReal.ofReal (π (j + 1)) *
      (1 - preChangeLaw μ f {ω | τ ω < ((j + 1 : ℕ) : ℕ∞)})) = 1 - falseAlarmProb μ f π τ := by
    refine ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top ?_
    rw [falseAlarmProb_def, ← tsum_add]
    simp_rw [← mul_add, tsub_add_cancel_of_le (prob_le_one (μ := preChangeLaw μ f)), mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ hπ.nonneg (by omega)) hπ.hasSum.summable,
      hπ.hasSum.tsum_eq, ENNReal.ofReal_one]
  have hFA_eq : falseAlarmProb μ f π τ =
      ∑' n : ℕ, ENNReal.ofReal (priorTail π (n + 1)) * preChangeLaw μ f (E n) := by
    rw [falseAlarmProb_def, tsum_eq_sum_range_add_tsum_add _ 1, Finset.sum_range_one,
      show {ω | τ ω < ((0 + 1 : ℕ) : ℕ∞)} = ∅ by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact hτ.one_le ω, measure_empty, mul_zero, zero_add]
    have hmeas (k : ℕ) : preChangeLaw μ f {ω | τ ω < ((k + 1 + 1 : ℕ) : ℕ∞)} =
        ∑ n ∈ Finset.range (k + 1), preChangeLaw μ f (E n) := by
      rw [show {ω | τ ω < ((k + 1 + 1 : ℕ) : ℕ∞)} = ⋃ n ∈ Finset.range (k + 1), E n by
        ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
        have h1 := hτ.one_le ω; cases h : τ ω with
        | top => exact ⟨fun hlt ↦ absurd hlt (not_lt_of_ge le_top),
            fun ⟨_, _, hnj⟩ ↦ absurd hnj.symm (ENat.natCast_ne_top _)⟩
        | coe j => rw [h] at h1; have := Nat.cast_le.mp h1; exact
            ⟨fun hlt ↦ ⟨j - 1, by have := Nat.cast_lt.mp hlt; omega, by norm_cast; omega⟩,
             fun ⟨_, _, hnj⟩ ↦ by have := Nat.cast_injective hnj; exact Nat.cast_lt.mpr (by omega)⟩]
      exact measure_biUnion_finset (fun m₁ _ m₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
        hne (Nat.succ.inj (Nat.cast_injective
          ((show τ ω = ((m₁ + 1 : ℕ) : ℕ∞) from h1).symm.trans h2)))) (fun n _ ↦ hE_m n)
    simp_rw [hmeas, Finset.mul_sum]; rw [tsum_sum_range_succ_ennreal]; refine tsum_congr fun n ↦ ?_
    rw [ENNReal.tsum_mul_right, priorTail_def, ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ hπ.nonneg (by omega)) (hπ.summable.comp_injective fun _ _ h ↦ by omega)]
    exact congrArg (· * preChangeLaw μ f (E n))
      (tsum_congr fun r ↦ by rw [show r + n + 1 + 1 = n + 1 + 1 + r by omega])
  have hstep (n : ℕ) : ENNReal.ofReal (priorTail π (n + 1)) * preChangeLaw μ f (E n) ≤
      ∑ S ∈ 𝒮, ∑ k ∈ Finset.Icc 1 (n + 1),
        ENNReal.ofReal ((α / (1 - α)) * p S * π k) * changePointLaw μ f (gS S) k (E n) := by
    have hpt (ω : ℕ → 𝒳) (hω : ω ∈ E n) : ENNReal.ofReal (priorTail π (n + 1)) ≤
        ∑ S ∈ 𝒮, ∑ k ∈ Finset.Icc 1 (n + 1), ENNReal.ofReal ((α / (1 - α)) * p S * π k) *
          ENNReal.ofReal (∏ i ∈ Finset.Icc k (n + 1), lr S i ω) := by
      have hpos := hTail (n + 1)
      have h2 : priorTail π (n + 1) ≤ ∑ S ∈ 𝒮, ∑ k ∈ Finset.Icc 1 (n + 1),
          ((α / (1 - α)) * p S * π k) * ∏ i ∈ Finset.Icc k (n + 1), lr S i ω := by
        have hm := mul_le_mul_of_nonneg_left (hge (n + 1) (by omega) ω hω)
          (mul_nonneg (div_pos hα0 h1α).le hpos.le)
        have hl : α / (1 - α) * priorTail π (n + 1) * ((1 - α) / α) = priorTail π (n + 1) := by
          field_simp [hα0.ne', h1α.ne']
        have hr : α / (1 - α) * priorTail π (n + 1) * mpsStat f g π 𝒮 p (n + 1) ω =
            ∑ S ∈ 𝒮, ∑ k ∈ Finset.Icc 1 (n + 1),
              ((α / (1 - α)) * p S * π k) * ∏ i ∈ Finset.Icc k (n + 1), lr S i ω := by
          rw [mpsStat_eq_sum_slots, Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [← mul_assoc, show α / (1 - α) * priorTail π (n + 1) * p S *
            (1 / priorTail π (n + 1) * ∑ k ∈ Finset.Icc 1 (n + 1), π k *
              ∏ i ∈ Finset.Icc k (n + 1), lr S i ω) =
            ((α / (1 - α)) * p S) * ∑ k ∈ Finset.Icc 1 (n + 1),
              π k * ∏ i ∈ Finset.Icc k (n + 1), lr S i ω by field_simp [hpos.ne'],
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
      have hpnn (S : Finset (Fin T)) (k : ℕ) : 0 ≤ ∏ i ∈ Finset.Icc k (n + 1), lr S i ω :=
        Finset.prod_nonneg fun _ _ ↦
          (div_pos ((IsPosDensity.multislotDensity hf hg S _).pos _) ((hf _).pos _)).le
      have hcnn (S : Finset (Fin T)) (hS : S ∈ 𝒮) (k : ℕ) (hk : k ∈ Finset.Icc 1 (n + 1)) :
          0 ≤ (α / (1 - α)) * p S * π k :=
        mul_nonneg (mul_nonneg (div_pos hα0 h1α).le (hp.1 S hS))
          (hπ.nonneg (Finset.mem_Icc.mp hk).1)
      refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun S hS ↦ Finset.sum_nonneg fun k hk ↦
        mul_nonneg (hcnn S hS k hk) (hpnn S k)]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun k hk ↦ mul_nonneg (hcnn S hS k hk) (hpnn S k)]
      exact Finset.sum_congr rfl fun k hk ↦ ENNReal.ofReal_mul (hcnn S hS k hk)
    have hpm (S : Finset (Fin T)) (k : ℕ) : Measurable (fun ω : ℕ → 𝒳 ↦
        ENNReal.ofReal (∏ i ∈ Finset.Icc k (n + 1), lr S i ω)) :=
      (Finset.measurable_prod _ fun i _ ↦
        ((IsPosDensity.multislotDensity hf hg S _).measurable.comp (measurable_pi_apply i)).div
          ((hf _).measurable.comp (measurable_pi_apply i))).ennreal_ofReal
    refine (setLIntegral_const (E n) _).symm.trans_le
      ((setLIntegral_mono' (hE_m n) hpt).trans_eq ?_)
    rw [lintegral_finsetSum _ fun S _ ↦ Finset.measurable_sum _ fun k _ ↦ (hpm S k).const_mul _]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [lintegral_finsetSum _ fun k _ ↦ (hpm S k).const_mul _]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [lintegral_const_mul _ (hpm S k), ← changePointLaw_apply_eq_setLIntegral_preChangeLaw hf
      (fun i ↦ IsPosDensity.multislotDensity hf hg S i) (Finset.mem_Icc.mp hk).1 (hE_obs n)]
  have hsum_ineq : falseAlarmProb μ f π τ ≤
      ENNReal.ofReal (α / (1 - α)) * (1 - falseAlarmProb μ f π τ) := by
    conv_lhs => rw [hFA_eq]
    refine ((tsum_le_tsum hstep).trans_eq (tsum_finset_sum_ennreal 𝒮 _)).trans ?_
    have hslot (S : Finset (Fin T)) (hS : S ∈ 𝒮) : (∑' n : ℕ, ∑ k ∈ Finset.Icc 1 (n + 1),
        ENNReal.ofReal ((α / (1 - α)) * p S * π k) * changePointLaw μ f (gS S) k (E n)) ≤
        ENNReal.ofReal ((α / (1 - α)) * p S) * (1 - falseAlarmProb μ f π τ) := by
      have hc0 : 0 ≤ (α / (1 - α)) * p S := mul_nonneg (div_pos hα0 h1α).le (hp.1 S hS)
      have hIcc (n : ℕ) : ∑ k ∈ Finset.Icc 1 (n + 1), ENNReal.ofReal ((α / (1 - α)) * p S * π k) *
          changePointLaw μ f (gS S) k (E n) = ENNReal.ofReal ((α / (1 - α)) * p S) *
            ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (π (j + 1)) *
              changePointLaw μ f (gS S) (j + 1) (E n) := by
        rw [show Finset.Icc 1 (n + 1) = Finset.Ico 1 (1 + (n + 1)) by
            ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega, sum_Ico_eq_sum_fin,
          Fin.sum_univ_eq_sum_range (fun j ↦ ENNReal.ofReal ((α / (1 - α)) * p S * π (1 + j)) *
            changePointLaw μ f (gS S) (1 + j) (E n)), Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [ENNReal.ofReal_mul hc0, mul_assoc, Nat.add_comm 1 j]
      simp_rw [hIcc]; rw [ENNReal.tsum_mul_left, tsum_sum_range_succ_ennreal]
      refine mul_le_mul_of_nonneg_left ((tsum_le_tsum fun j ↦ ?_).trans_eq hcomp_sum) zero_le
      rw [ENNReal.tsum_mul_left]; refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [← measure_iUnion (fun r₁ r₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (by
          have := Nat.cast_injective ((show τ ω = ((r₁ + j + 1 : ℕ) : ℕ∞) from h1).symm.trans h2)
          omega)) (fun r ↦ hE_m (r + j))]
      refine (measure_mono (t := {ω | τ ω ≤ (j : ℕ∞)}ᶜ) fun ω hω ↦ ?_).trans_eq ?_
      · intro hle; obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hω
        change τ ω = _ at hr; change τ ω ≤ (j : ℕ∞) at hle; rw [hr] at hle
        exact absurd (Nat.cast_le.mp hle) (by omega)
      · have hcj : MeasurableSet[obsFiltration 𝒳 j] {ω | τ ω ≤ (j : ℕ∞)}ᶜ := by
          let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 j; exact (hτ.isStoppingTime j).compl
        have hmj : MeasurableSet {ω | τ ω ≤ (j : ℕ∞)} :=
          ((obsFiltration 𝒳).le j) _ (hτ.isStoppingTime j)
        rw [changePointLaw_apply_of_obsFiltration hfd
          (fun i ↦ IsDensity.multislotDensity hfd (fun m ↦ (hg m).isDensity) S i)
          (by omega : j < j + 1) hcj, prob_compl_eq_one_sub hmj,
          show {ω | τ ω ≤ (j : ℕ∞)} = {ω | τ ω < ((j + 1 : ℕ) : ℕ∞)} by
            ext ω; simp only [Set.mem_ofPred_eq]; cases τ ω <;> [simp; (norm_cast; omega)]]
    refine (Finset.sum_le_sum hslot).trans_eq ?_
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
      (fun S hS ↦ mul_nonneg (div_pos hα0 h1α).le (hp.1 S hS)), ← Finset.mul_sum, hp.2, mul_one]
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (tsub_le_self.trans_lt ENNReal.one_lt_top).ne) hsum_ineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_pos hα0 h1α).le,
    ENNReal.toReal_sub_of_le hFA1 ENNReal.one_ne_top, ENNReal.toReal_one] at hreal
  have hm := mul_le_mul_of_nonneg_left hreal h1α.le
  rw [← mul_assoc, mul_div_cancel₀ _ h1α.ne'] at hm
  exact (ENNReal.ofReal_toReal (hFA1.trans_lt ENNReal.one_lt_top).ne).symm.trans_le
    (ENNReal.ofReal_le_ofReal (by linarith))

/-- For `α ∈ (0, 1)`, the MPS rule at `(1 - α) / α` lies in `falseAlarmClass μ f π α`. -/
theorem mps_falseAlarmProb_le {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i)) {π : ℕ → ℝ}
    (hπ : IsChangePrior π) (hTail : ∀ n, 0 < priorTail π n) {𝒮 : Finset (Finset (Fin T))}
    {p : Finset (Fin T) → ℝ} (hp : IsSlotMixingPMF 𝒮 p) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    mpsStoppingTime f g π 𝒮 p ((1 - α) / α) ∈ falseAlarmClass μ f π α := by
  have hτ := isObsStoppingTime_mpsStoppingTime (fun i ↦ (hf i).measurable)
    (fun i ↦ (hg i).measurable) π 𝒮 p ((1 - α) / α)
  exact ⟨hτ, falseAlarmProb_le_of_mpsStat_ge hf hg hπ hTail hp hα hτ fun n _ ω hω ↦
    (sInf_natCast_image_eq_coe_imp (P := fun m ↦ 1 ≤ m ∧ (1 - α) / α < mpsStat f g π 𝒮 p m ω)
      (by simpa only [mpsStoppingTime_def] using hω)).2.le⟩

private lemma lintegral_enat_sub_le_add_tsum_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℕ∞} (hτ_m : ∀ m : ℕ, MeasurableSet {ω | (m : ℕ∞) < τ ω})
    (k N : ℕ) : ∫⁻ ω, (τ ω - (k : ℕ∞)).toENNReal ∂P ≤
      (N : ℝ≥0∞) + ∑' n : ℕ, P {ω | ((k + N + n : ℕ) : ℕ∞) < τ ω} := by
  have hpt (ω : Ω) : (τ ω - (k : ℕ∞)).toENNReal =
      ∑' m : ℕ, {ω' : Ω | ((k + m : ℕ) : ℕ∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    cases h : τ ω with
    | top =>
      simp_rw [show ∀ m : ℕ, {ω' : Ω | ((k + m : ℕ) : ℕ∞) < τ ω'}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ω = 1 from fun _ ↦ Set.indicator_of_mem (by simp [h]) _]
      rw [ENNReal.tsum_one]; simp
    | coe j =>
      rw [show ((j : ℕ∞) - (k : ℕ∞)).toENNReal = ((j - k : ℕ) : ℝ≥0∞) by norm_cast,
        tsum_eq_sum (s := Finset.range (j - k)) fun m hm ↦ Set.indicator_of_notMem (by
          simp only [Set.mem_ofPred_eq, not_lt, h]; have := Finset.mem_range.not.mp hm
          exact Nat.cast_le.mpr (by omega)) _,
        Finset.sum_congr rfl fun m hm ↦ Set.indicator_of_mem (by
          simp only [Set.mem_ofPred_eq, h]; have := Finset.mem_range.mp hm
          exact Nat.cast_lt.mpr (by omega)) _]; simp
  simp_rw [hpt]
  rw [lintegral_tsum fun m ↦ (measurable_const.indicator (hτ_m (k + m))).aemeasurable]
  simp_rw [lintegral_indicator_const (hτ_m _), one_mul]; rw [tsum_eq_sum_range_add_tsum_add _ N]
  exact add_le_add ((Finset.sum_le_sum fun _ _ ↦ prob_le_one).trans_eq (by simp))
    (tsum_le_tsum fun n ↦ by rw [show k + (n + N) = k + N + n by omega])

private lemma priorTail_log_le_eventually {π : ℕ → ℝ} {d δ : ℝ} (hπ : IsChangePrior π)
    (hA1 : HasPriorTailRate π d) (hδ0 : 0 < δ) : ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ k ≥ 1,
      Real.log (priorTail π (k + m)) ≤ (-d + δ / 4) * ((m + 1 : ℕ) : ℝ) := by
  rcases hA1.1.eq_or_lt with hd0 | hd_pos
  · refine ⟨0, fun m _ k _ ↦ ?_⟩; rw [← hd0, neg_zero, zero_add]
    exact (Real.log_nonpos (hA1.2.1 _).le (priorTail_le_one hπ _)).trans (by positivity)
  · set η' := min (δ / 8) (d / 2)
    have hη'0 : 0 < η' := lt_min (by positivity) (half_pos hd_pos)
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp
      (hA1.2.2.eventually (Iio_mem_nhds (by linarith : -d < -d + η')))
    obtain ⟨L₁, hL₁⟩ := exists_nat_gt (d / (δ / 8))
    refine ⟨max L₀ (max L₁ 1), fun m hm k _ ↦ ?_⟩
    have hlog2 := (((div_lt_iff₀ (show (0 : ℝ) < ((k + m : ℕ) : ℝ) by positivity)).mp (hL₀ (k + m)
      ((le_max_left L₀ _).trans (hm.trans (Nat.le_add_left m k))))).le).trans
      (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (Nat.le_add_left m k))
        (by linarith [min_le_right (δ / 8) (d / 2)]))
    have hd_m1 : d ≤ (δ / 8) * ((m + 1 : ℕ) : ℝ) := by
      linarith [(div_lt_iff₀ (show 0 < δ / 8 by positivity)).mp (hL₁.trans_le (Nat.cast_le.mpr
        (((le_max_left L₁ 1).trans (le_max_right L₀ _)).trans (hm.trans (Nat.le_succ m)))))]
    have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
    have : η' ≤ δ / 8 := min_le_left _ _
    nlinarith [mul_le_mul_of_nonneg_left hm_le hη'0.le]

private lemma avgDetectionDelay_upper_of_lower_tail {μ : Measure 𝒳}
    {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i))
    {π : ℕ → ℝ} {d : ℝ} (hπ : IsChangePrior π) (hA1 : HasPriorTailRate π d)
    (hA2 : HasFinitePriorEntropy π) {𝒮 : Finset (Finset (Fin T))} {p : Finset (Fin T) → ℝ}
    (hp : IsSlotMixingPMF 𝒮 p) {S : Finset (Fin T)} (hS_mem : S ∈ 𝒮) (hpS : 0 < p S)
    (hI_pos : 0 < multislotKLDiv μ f g S) (hI_fin : multislotKLDiv μ f g S ≠ ⊤)
    (hsum_lt : ∀ δ > 0, (∑' k : ℕ, ENNReal.ofReal (π (k + 1)) * ∑' n : ℕ,
      changePointLaw μ f (multislotDensity f g S) (k + 1)
        {ω | (1 / ((n + 1 : ℕ) : ℝ)) * (∑ i ∈ Finset.Ico (k + 1) (k + 1 + (n + 1)),
          Real.log (multislotDensity f g S (slotIdx T i) (ω i) / f (slotIdx T i) (ω i))) <
          (multislotKLDiv μ f g S).toReal - δ}) < ⊤)
    {τ : ℝ → (ℕ → 𝒳) → ℕ∞} (hτ_obs : ∀ α ∈ Ioo 0 1, IsObsStoppingTime (τ α))
    (hτ_gt : ∀ α ∈ Ioo 0 1, ∀ m : ℕ, 1 ≤ m → ∀ ω, (m : ℕ∞) < τ α ω →
      mpsStat f g π 𝒮 p m ω ≤ (1 - α) / α) :
    (∀ α ∈ Ioo 0 1, avgDetectionDelay μ f (multislotDensity f g S) π (τ α) < ⊤) ∧
      ∀ ε > 0, ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0),
        avgDetectionDelay μ f (multislotDensity f g S) π (τ α) ≤
          ENNReal.ofReal ((1 + ε) * (|Real.log α| / ((multislotKLDiv μ f g S).toReal + d))) := by
  set I := (multislotKLDiv μ f g S).toReal
  have hI0 : 0 < I := ENNReal.toReal_pos hI_pos.ne' hI_fin
  have hId0 : 0 < I + d := by linarith [hA1.1]
  let gS := multislotDensity f g S
  let lr (S' : Finset (Fin T)) (i : ℕ) (ω : ℕ → 𝒳) : ℝ :=
    multislotDensity f g S' (slotIdx T i) (ω i) / f (slotIdx T i) (ω i)
  let H : ℝ := ∑' k : ℕ, π (k + 1) * |Real.log (π (k + 1))|
  have hlin {δ : ℝ} (hδ0 : 0 < δ) (hδlt : δ < I + d) : ∃ C : ℝ, ∀ α ∈ Ioo 0 1,
      avgDetectionDelay μ f gS π (τ α) ≤
        ENNReal.ofReal (max 0 (Real.log ((1 - α) / α)) / (I + d - δ) + C) := by
    have hden_pos : 0 < I + d - δ := by linarith
    obtain ⟨M₀, hM₀⟩ := priorTail_log_le_eventually hπ hA1 hδ0
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt (|Real.log (p S)| / (δ / 4)); let M := max M₀ M₁
    let b (k m : ℕ) : ℝ≥0∞ := changePointLaw μ f gS (k + 1) {ω | (1 / ((m + 1 : ℕ) : ℝ)) *
      (∑ i ∈ Finset.Ico (k + 1) (k + 1 + (m + 1)), Real.log (lr S i ω)) < I - δ / 2}
    let Γ : ℝ≥0∞ := ∑' k : ℕ, ENNReal.ofReal (π (k + 1)) * ∑' n : ℕ, b k n
    have hΓ_lt : Γ < ⊤ := hsum_lt (δ / 2) (half_pos hδ0)
    refine ⟨((M : ℝ) + 1 + H / (I + d - δ)) + Γ.toReal, fun α hα ↦ ?_⟩
    set A := (1 - α) / α
    let N (k : ℕ) : ℕ := M + 1 + ⌊(max 0 (Real.log A) + |Real.log (π (k + 1))|) / (I + d - δ)⌋₊
    have hterm_le (k : ℕ) : ENNReal.ofReal (π (k + 1)) *
        ∫⁻ ω, (τ α ω - ((k + 1 : ℕ) : ℕ∞)).toENNReal ∂changePointLaw μ f gS (k + 1) ≤
        ENNReal.ofReal (π (k + 1)) * ((N k : ℝ≥0∞) + ∑' n : ℕ, b k n) := by
      rcases (hπ.nonneg (n := k + 1) (by omega)).eq_or_lt with hπ0 | hπ_pos
      · rw [← hπ0, ENNReal.ofReal_zero, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      let _ := isProbabilityMeasure_changePointLaw (fun i ↦ (hf i).isDensity)
        (fun i ↦ IsDensity.multislotDensity (fun j ↦ (hf j).isDensity)
          (fun j ↦ (hg j).isDensity) S i) (k + 1)
      have hgt_m (m : ℕ) : MeasurableSet {ω | (m : ℕ∞) < τ α ω} := by
        rw [show {ω | (m : ℕ∞) < τ α ω} = {ω | τ α ω ≤ (m : ℕ∞)}ᶜ by ext ω; simp]
        exact (((obsFiltration 𝒳).le m) _ ((hτ_obs α hα).isStoppingTime m)).compl
      refine (lintegral_enat_sub_le_add_tsum_gt hgt_m (k + 1) (N k)).trans (add_le_add le_rfl ?_)
      have hmono (n : ℕ) :
          changePointLaw μ f gS (k + 1) {ω | ((k + 1 + N k + n : ℕ) : ℕ∞) < τ α ω} ≤
            b k (n + N k) := by
        refine measure_mono fun ω hω ↦ ?_
        set m := n + N k; have hm_ge : M ≤ m := by dsimp only [m, N]; omega
        have hstat_le : mpsStat f g π 𝒮 p (k + 1 + m) ω ≤ A := hτ_gt α hα (k + 1 + m) (by omega) ω
          (by simpa only [show k + 1 + N k + n = k + 1 + m by omega] using
            (show ((k + 1 + N k + n : ℕ) : ℕ∞) < τ α ω from hω))
        have hprod_nn (S' : Finset (Fin T)) (j : ℕ) :
            0 ≤ ∏ i ∈ Finset.Icc j (k + 1 + m), lr S' i ω :=
          Finset.prod_nonneg fun _ _ ↦
            (div_pos ((IsPosDensity.multislotDensity hf hg S' _).pos _) ((hf _).pos _)).le
        have hterm_prod : (1 / priorTail π (k + 1 + m)) * (π (k + 1) * (p S *
            ∏ i ∈ Finset.Icc (k + 1) (k + 1 + m), lr S i ω)) ≤ mpsStat f g π 𝒮 p (k + 1 + m) ω := by
          rw [mpsStat_def]; refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (hA1.2.1 _).le)
          exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum
            (fun S' hS' ↦ mul_nonneg (hp.1 S' hS') (hprod_nn S' (k + 1))) hS_mem) hπ_pos.le).trans
            (Finset.single_le_sum (fun j hj ↦ mul_nonneg (hπ.nonneg (Finset.mem_Icc.mp hj).1)
              (Finset.sum_nonneg fun S' hS' ↦ mul_nonneg (hp.1 S' hS') (hprod_nn S' j)))
              (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        have hprod_pos : 0 < ∏ i ∈ Finset.Icc (k + 1) (k + 1 + m), lr S i ω :=
          Finset.prod_pos fun _ _ ↦
            div_pos ((IsPosDensity.multislotDensity hf hg S _).pos _) ((hf _).pos _)
        have hlog_le : Real.log (π (k + 1)) + Real.log (p S) +
            (∑ i ∈ Finset.Icc (k + 1) (k + 1 + m), Real.log (lr S i ω)) -
            Real.log (priorTail π (k + 1 + m)) ≤ Real.log A := by
          have h1 := Real.log_le_log (mul_pos (one_div_pos.mpr (hA1.2.1 _))
            (mul_pos hπ_pos (mul_pos hpS hprod_pos))) (hterm_prod.trans hstat_le)
          rw [Real.log_mul (one_div_pos.mpr (hA1.2.1 _)).ne'
              (mul_pos hπ_pos (mul_pos hpS hprod_pos)).ne', one_div, Real.log_inv,
            Real.log_mul hπ_pos.ne' (mul_pos hpS hprod_pos).ne', Real.log_mul hpS.ne' hprod_pos.ne',
            Real.log_prod fun _ _ ↦ (div_pos ((IsPosDensity.multislotDensity hf hg S _).pos _)
              ((hf _).pos _)).ne'] at h1
          linarith
        have hlogA_lt : Real.log A - Real.log (π (k + 1)) < (I + d - δ) * ((m + 1 : ℕ) : ℝ) := by
          have hmgt : (max 0 (Real.log A) + |Real.log (π (k + 1))|) / (I + d - δ) <
              ((m + 1 : ℕ) : ℝ) := (Nat.lt_floor_add_one _).trans_le
            (by exact_mod_cast (show ⌊_⌋₊ + 1 ≤ m + 1 by dsimp only [m, N]; omega))
          linarith [le_max_right (0 : ℝ) (Real.log A), neg_le_abs (Real.log (π (k + 1))),
            (div_lt_iff₀ hden_pos).mp hmgt]
        have hpS_gt : -(δ / 4) * ((m + 1 : ℕ) : ℝ) < Real.log (p S) := by
          linarith [neg_le_abs (Real.log (p S)), (div_lt_iff₀ (show 0 < δ / 4 by positivity)).mp
            (hM₁.trans_le (Nat.cast_le.mpr (((le_max_right M₀ M₁).trans hm_ge).trans
              (Nat.le_succ m))))]
        have htb := hM₀ m ((le_max_left M₀ M₁).trans hm_ge) (k + 1) (by omega)
        change (1 / ((m + 1 : ℕ) : ℝ)) * _ < I - δ / 2
        rw [show Finset.Ico (k + 1) (k + 1 + (m + 1)) = Finset.Icc (k + 1) (k + 1 + m) by
          ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega, one_div_mul_eq_div,
          div_lt_iff₀ (show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) by positivity)]
        linarith
      exact (tsum_le_tsum hmono).trans
        (tsum_comp_le_tsum_of_injective (fun _ _ h ↦ Nat.add_right_cancel h) (b k))
    rw [avgDetectionDelay_eq_tsum]; refine (tsum_le_tsum hterm_le).trans ?_
    simp_rw [mul_add]; rw [tsum_add]
    have hN_sum : (∑' k : ℕ, ENNReal.ofReal (π (k + 1)) * (N k : ℝ≥0∞)) ≤
        ENNReal.ofReal (max 0 (Real.log A) / (I + d - δ) + ((M : ℝ) + 1 + H / (I + d - δ))) := by
      have hN_le (k : ℕ) : (N k : ℝ) ≤ (M : ℝ) + 1 + max 0 (Real.log A) / (I + d - δ) +
          |Real.log (π (k + 1))| / (I + d - δ) := by
        have := Nat.floor_le (div_nonneg (add_nonneg (le_max_left (0 : ℝ) (Real.log A))
          (abs_nonneg (Real.log (π (k + 1))))) hden_pos.le)
        dsimp only [N]; push_cast
        linarith [add_div (max 0 (Real.log A)) |Real.log (π (k + 1))| (I + d - δ)]
      have hsr : HasSum (fun k : ℕ ↦ π (k + 1) * ((M : ℝ) + 1 +
          max 0 (Real.log A) / (I + d - δ) + |Real.log (π (k + 1))| / (I + d - δ)))
          (max 0 (Real.log A) / (I + d - δ) + ((M : ℝ) + 1 + H / (I + d - δ))) := by
        convert (hπ.hasSum.mul_right ((M : ℝ) + 1 + max 0 (Real.log A) / (I + d - δ))).add
          (hA2.hasSum.div_const (I + d - δ)) using 1 <;> [ext k; dsimp only [H]] <;> ring
      rw [← hsr.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (hπ.nonneg (by omega))
        (by positivity)) hsr.summable]
      refine tsum_le_tsum fun k ↦ ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (hπ.nonneg (by omega))]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hN_le k) (hπ.nonneg (by omega)))
    have hH_nn : 0 ≤ H := tsum_nonneg fun k ↦ mul_nonneg (hπ.nonneg (by omega)) (abs_nonneg _)
    refine (add_le_add hN_sum le_rfl).trans_eq
      ((congrArg _ (ENNReal.ofReal_toReal hΓ_lt.ne).symm).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg, add_assoc]
  refine ⟨fun α hα ↦ let ⟨C, hC⟩ := hlin (half_pos hId0) (half_lt_self hId0)
    (hC α hα).trans_lt ENNReal.ofReal_lt_top, fun ε hε ↦ ?_⟩
  set δ := min ((I + d) / 2) ((I + d) * (ε / (2 + ε)))
  have hδ0 : 0 < δ := lt_min (half_pos hId0) (by positivity)
  have hden : 0 < I + d - δ := by linarith [min_le_left ((I + d) / 2) ((I + d) * (ε / (2 + ε)))]
  obtain ⟨C, hC⟩ := hlin hδ0 ((min_le_left _ _).trans_lt (half_lt_self hId0))
  have hc_pos : 0 < (1 + ε) / (I + d) - 1 / (I + d - δ) := by
    rw [sub_pos, div_lt_div_iff₀ hden hId0]
    have := mul_le_mul_of_nonneg_right (min_le_right ((I + d) / 2) ((I + d) * (ε / (2 + ε))))
      (show 0 ≤ 1 + ε by positivity)
    have : (ε * (1 + ε)) / (2 + ε) < ε := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    nlinarith [show (I + d) * (ε / (2 + ε)) * (1 + ε) = (I + d) * ((ε * (1 + ε)) / (2 + ε)) by ring]
  obtain ⟨B, hB⟩ := exists_nat_gt (C / ((1 + ε) / (I + d) - 1 / (I + d - δ)))
  filter_upwards [eventually_Ioo_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
    tendsto_abs_log_nhdsGT.eventually (eventually_ge_atTop (B : ℝ))] with α hα hαB
  refine (hC α ⟨hα.1, by linarith [hα.2]⟩).trans (ENNReal.ofReal_le_ofReal ?_)
  have hlogA : max 0 (Real.log ((1 - α) / α)) ≤ |Real.log α| := by
    rw [max_eq_right (Real.log_pos (by rw [one_lt_div hα.1]; linarith [hα.2])).le,
      Real.log_div (by linarith [hα.2]) hα.1.ne',
      abs_of_neg (Real.log_neg hα.1 (by linarith [hα.2]))]
    linarith [Real.log_nonpos (by linarith [hα.2] : 0 ≤ 1 - α) (by linarith [hα.1] : 1 - α ≤ 1)]
  linarith [div_le_div_of_nonneg_right hlogA hden.le,
    ((div_lt_iff₀ hc_pos).mp (hB.trans_le hαB)).le,
    show |Real.log α| * ((1 + ε) / (I + d) - 1 / (I + d - δ)) =
      (1 + ε) * (|Real.log α| / (I + d)) - |Real.log α| / (I + d - δ) by ring]

private lemma isEquivalent_of_eventually_bounds {u : ℝ → ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (hfin : ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0), u α < ⊤)
    (hlb : ∀ ε > 0, ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0),
      ENNReal.ofReal ((1 - ε) * (|Real.log α| / c)) ≤ u α)
    (hub : ∀ ε > 0, ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0),
      u α ≤ ENNReal.ofReal ((1 + ε) * (|Real.log α| / c))) :
    (fun α ↦ (u α).toReal) ~[nhdsWithin 0 (Ioi 0)] (fun α ↦ |Real.log α| / c) := by
  refine Asymptotics.isEquivalent_of_tendsto_one (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
  set δ := min (ε / 2) (1 / 2); have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  filter_upwards [eventually_Ioo_nhdsGT zero_lt_one, hfin, hlb δ hδ0, hub δ hδ0]
    with α hα hα_lt hlo hhi
  have hv : 0 < |Real.log α| / c := div_pos (abs_pos.mpr (Real.log_neg hα.1 hα.2).ne) hc
  have h1 := ENNReal.toReal_mono hα_lt.ne hlo
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
  rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith [min_le_right (ε / 2) (1 / 2)]) hv.le)] at h1
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hv.le)] at h2
  rw [Real.dist_eq, Pi.div_apply, abs_lt]
  have := (le_div_iff₀ hv).mpr h1; have := (div_le_iff₀ hv).mpr h2
  have := (min_le_left (ε / 2) (1 / 2)).trans_lt (half_lt_self hε); constructor <;> linarith

/-- First-order asymptotic optimality of the Mixture Periodic Shiryaev (MPS) stopping rule:
finiteness on `(0, 1)`, `(1 + ε)` upper bound, and `condDetectionDelay ~ |log α| / (I_S + d)`. -/
theorem mps_condDetectionDelay_upper_bound {μ : Measure 𝒳} [SigmaFinite μ] {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i))
    (hV1 : HasPosFiniteSecondMomentLLR μ f g) {π : ℕ → ℝ} {d : ℝ} (hπ : IsChangePrior π)
    (hA1 : HasPriorTailRate π d) (hA2 : HasFinitePriorEntropy π)
    {𝒮 : Finset (Finset (Fin T))} {p : Finset (Fin T) → ℝ} (hp : IsSlotMixingPMF 𝒮 p)
    {S : Finset (Fin T)} (hS_mem : S ∈ 𝒮) (hS_ne : S.Nonempty) (hpS : 0 < p S) :
    (∀ α ∈ Ioo 0 1, condDetectionDelay μ f (multislotDensity f g S) π
      (mpsStoppingTime f g π 𝒮 p ((1 - α) / α)) < ⊤) ∧
      (∀ ε > 0, ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0),
        condDetectionDelay μ f (multislotDensity f g S) π
          (mpsStoppingTime f g π 𝒮 p ((1 - α) / α)) ≤
          ENNReal.ofReal ((1 + ε) * (|Real.log α| / ((multislotKLDiv μ f g S).toReal + d)))) ∧
      (fun α : ℝ ↦ (condDetectionDelay μ f (multislotDensity f g S) π
        (mpsStoppingTime f g π 𝒮 p ((1 - α) / α))).toReal) ~[nhdsWithin 0 (Ioi 0)]
        (fun α : ℝ ↦ |Real.log α| / ((multislotKLDiv μ f g S).toReal + d)) := by
  have hM1 := hV1.hasPosFiniteFirstMomentLLR fun i ↦ (hg i).isDensity
  have hI_pos := multislotKLDiv_pos hf hg hM1 hS_ne
  have hI_fin := multislotKLDiv_ne_top hf hg hM1 S
  let gS := multislotDensity f g S
  let τm (α : ℝ) := mpsStoppingTime f g π 𝒮 p ((1 - α) / α)
  let avg (k n : ℕ) (ω : ℕ → 𝒳) : ℝ := (1 / ((n + 1 : ℕ) : ℝ)) *
    ∑ i ∈ Finset.Ico k (k + (n + 1)), Real.log (gS (slotIdx T i) (ω i) / f (slotIdx T i) (ω i))
  have havg := avgDetectionDelay_upper_of_lower_tail hf hg hπ hA1 hA2 hp hS_mem hpS hI_pos hI_fin
    (fun δ hδ ↦ lt_of_le_of_lt (tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun n ↦ measure_mono fun ω hω ↦ lt_of_lt_of_le
        (by have : avg (k + 1) n ω < (multislotKLDiv μ f g S).toReal - δ := hω; linarith)
        (neg_le_abs (avg (k + 1) n ω - (multislotKLDiv μ f g S).toReal))) zero_le)
      (summable_prior_mul_multislotCompleteConvGamma hf hg hV1 hπ S hδ).1) (τ := τm)
    (fun _ _ ↦ isObsStoppingTime_mpsStoppingTime (fun i ↦ (hf i).measurable)
      (fun i ↦ (hg i).measurable) π 𝒮 p _)
    (fun α _ m hm ω hlt ↦ by by_contra hgt; exact not_le.mpr hlt (sInf_le
      (Set.mem_image_of_mem (Nat.cast : ℕ → ℕ∞) ⟨hm, not_le.mp hgt⟩)))
  have hcond_le (α : ℝ) (hα : α ∈ Ioo 0 1) :
      condDetectionDelay μ f gS π (τm α) ≤
        avgDetectionDelay μ f gS π (τm α) / ENNReal.ofReal (1 - α) := by
    have hmem := mps_falseAlarmProb_le hf hg hπ hA1.2.1 hp hα
    rw [condDetectionDelay_def]; refine ENNReal.div_le_div_left ?_ _
    rw [jointChangePointLaw_ge_eq_one_sub_falseAlarmProb hπ hmem.1 (fun i ↦ (hf i).isDensity)
      (fun i ↦ IsDensity.multislotDensity (fun j ↦ (hf j).isDensity)
        (fun j ↦ (hg j).isDensity) S i),
      ENNReal.ofReal_sub 1 hα.1.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hmem.2 1
  have hcond_lt (α : ℝ) (hα : α ∈ Ioo 0 1) : condDetectionDelay μ f gS π (τm α) < ⊤ :=
    (hcond_le α hα).trans_lt (ENNReal.div_lt_top (havg.1 α hα).ne
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα.2)).ne')
  have hcond_ub (ε : ℝ) (hε : 0 < ε) : ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0),
      condDetectionDelay μ f gS π (τm α) ≤
        ENNReal.ofReal ((1 + ε) * (|Real.log α| / ((multislotKLDiv μ f g S).toReal + d))) := by
    filter_upwards [eventually_Ioo_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
      (show 0 < ε / (2 * (1 + ε)) by positivity)), havg.2 (ε / 2) (half_pos hε)] with α hα havg_le
    have hα1 : α < 1 := hα.2.trans_le ((min_le_left _ _).trans (by norm_num))
    refine (hcond_le α ⟨hα.1, hα1⟩).trans ((ENNReal.div_le_div_right havg_le _).trans ?_)
    rw [← ENNReal.ofReal_div_of_pos (sub_pos.mpr hα1)]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (sub_pos.mpr hα1)).mpr ?_)
    have := mul_le_mul_of_nonneg_left (hα.2.le.trans (min_le_right _ _)) (by positivity : 0 ≤ 1 + ε)
    have : (1 + ε) * (ε / (2 * (1 + ε))) = ε / 2 := by field_simp [(by positivity : 1 + ε ≠ 0)]
    have : 0 ≤ |Real.log α| / ((multislotKLDiv μ f g S).toReal + d) :=
      div_nonneg (abs_nonneg _) (add_nonneg ENNReal.toReal_nonneg hA1.1)
    nlinarith
  have hα_Ioo := eventually_Ioo_nhdsGT zero_lt_one
  refine ⟨hcond_lt, hcond_ub, isEquivalent_of_eventually_bounds
    (add_pos_of_pos_of_nonneg (ENNReal.toReal_pos hI_pos.ne' hI_fin) hA1.1)
    (hα_Ioo.mono hcond_lt) (fun ε hε ↦ ?_) hcond_ub⟩
  filter_upwards [hα_Ioo, multislot_condDetectionDelay_lower_bound hf hg hM1 hS_ne hπ hA1 hε]
    with α hα hlb
  exact hlb.trans (iInf₂_le _ (mps_falseAlarmProb_le hf hg hπ hA1.2.1 hp hα))

end MPSOptimality

section SingleThresholdShiryaev
variable {T : ℕ} [NeZero T] {𝒳 : Type*}

/-- Posterior change-point belief `p_n = R_n / (1 + R_n)` for a general prior `π`, where
`R_n = mpsStat f g π {Finset.univ} (fun _ ↦ 1) n ω`. -/
noncomputable def generalShiryaevBelief (f g : Fin T → 𝒳 → ℝ) (π : ℕ → ℝ) (n : ℕ) (ω : ℕ → 𝒳) :
    ℝ :=
  mpsStat f g π {Finset.univ} (fun _ ↦ 1) n ω / (1 + mpsStat f g π {Finset.univ} (fun _ ↦ 1) n ω)
/-- Definitional unfolding of `generalShiryaevBelief`. -/
theorem generalShiryaevBelief_def (f g : Fin T → 𝒳 → ℝ) (π : ℕ → ℝ) (n : ℕ) (ω : ℕ → 𝒳) :
    generalShiryaevBelief f g π n ω = mpsStat f g π {Finset.univ} (fun _ ↦ 1) n ω /
      (1 + mpsStat f g π {Finset.univ} (fun _ ↦ 1) n ω) := rfl

/-- For the geometric prior `geomPrior ρ` (`0 < ρ < 1`), `generalShiryaevBelief` satisfies the
exact Shiryaev posterior recursion. -/
theorem generalShiryaevBelief_geomPrior_succ {f g : Fin T → 𝒳 → ℝ} {ρ : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) (n : ℕ) (ω : ℕ → 𝒳) (hf : ∀ i, 0 < f i (ω (n + 1)))
    (hg : ∀ i, 0 < g i (ω (n + 1)))
    (hR : 0 ≤ mpsStat f g (geomPrior ρ) {Finset.univ} (fun _ ↦ 1) n ω) :
    let p := generalShiryaevBelief f g (geomPrior ρ) n ω
    let pTilde := p + (1 - p) * ρ
    generalShiryaevBelief f g (geomPrior ρ) (n + 1) ω =
      (pTilde * g (slotIdx T (n + 1)) (ω (n + 1))) /
        (pTilde * g (slotIdx T (n + 1)) (ω (n + 1)) +
          (1 - pTilde) * f (slotIdx T (n + 1)) (ω (n + 1))) := by
  dsimp only; have h1ρ : 0 < 1 - ρ := by linarith
  have hR_succ : mpsStat f g (geomPrior ρ) {Finset.univ} (fun _ ↦ 1) (n + 1) ω =
      ((mpsStat f g (geomPrior ρ) {Finset.univ} (fun _ ↦ 1) n ω + ρ) / (1 - ρ)) *
        (g (slotIdx T (n + 1)) (ω (n + 1)) / f (slotIdx T (n + 1)) (ω (n + 1))) := by
    simp only [mpsStat_def, Finset.sum_singleton, one_mul, multislotDensity_univ,
      priorTail_geomPrior hρ₀ hρ₁]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Finset.Icc_self, Finset.prod_singleton,
      geomPrior_succ, pow_succ, show ∑ k ∈ Finset.Icc 1 n, geomPrior ρ k *
        ∏ i ∈ Finset.Icc k (n + 1), (g (slotIdx T i) (ω i) / f (slotIdx T i) (ω i)) =
        (∑ k ∈ Finset.Icc 1 n, geomPrior ρ k *
          ∏ i ∈ Finset.Icc k n, (g (slotIdx T i) (ω i) / f (slotIdx T i) (ω i))) *
          (g (slotIdx T (n + 1)) (ω (n + 1)) / f (slotIdx T (n + 1)) (ω (n + 1))) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.prod_Icc_succ_top (by have := (Finset.mem_Icc.mp hk).2; omega), mul_assoc]]
    have hpow : (1 - ρ) ^ n ≠ 0 := (pow_pos h1ρ n).ne'
    field_simp [hpow, h1ρ.ne']
  rw [generalShiryaevBelief_def, generalShiryaevBelief_def, hR_succ]
  set R := mpsStat f g (geomPrior ρ) {Finset.univ} (fun _ ↦ 1) n ω
  set fv := f (slotIdx T (n + 1)) (ω (n + 1)); set gv := g (slotIdx T (n + 1)) (ω (n + 1))
  have hf_p : 0 < fv := hf _; have hg_p : 0 < gv := hg _; have h1R : (1 : ℝ) + R ≠ 0 := by linarith
  have hpT : R / (1 + R) + (1 - R / (1 + R)) * ρ = (R + ρ) / (1 + R) := by field_simp [h1R]; ring
  have h1pT : 1 - (R + ρ) / (1 + R) = (1 - ρ) / (1 + R) := by field_simp [h1R]; ring
  rw [hpT, h1pT]
  have hd1 : 1 + (R + ρ) / (1 - ρ) * (gv / fv) ≠ 0 := by positivity
  have hd2 : (R + ρ) / (1 + R) * gv + (1 - ρ) / (1 + R) * fv ≠ 0 := by positivity
  field_simp [h1R, h1ρ.ne', hf_p.ne', hd1, hd2]; ring

/-- Single-threshold periodic Shiryaev stopping time `inf {n ≥ 1 : p_n ≥ 1 - α}`. -/
noncomputable def singleThresholdShiryaevStoppingTime (f g : Fin T → 𝒳 → ℝ) (π : ℕ → ℝ) (α : ℝ)
    (ω : ℕ → 𝒳) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ 1 - α ≤ generalShiryaevBelief f g π n ω})
/-- Definitional unfolding of `singleThresholdShiryaevStoppingTime`. -/
theorem singleThresholdShiryaevStoppingTime_def (f g : Fin T → 𝒳 → ℝ) (π : ℕ → ℝ) (α : ℝ)
    (ω : ℕ → 𝒳) : singleThresholdShiryaevStoppingTime f g π α ω =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ 1 - α ≤ generalShiryaevBelief f g π n ω}) :=
  rfl

/-- `singleThresholdShiryaevStoppingTime` is an observation stopping time for measurable `f, g`. -/
theorem isObsStoppingTime_singleThresholdShiryaevStoppingTime [MeasurableSpace 𝒳]
    {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) (π : ℕ → ℝ)
    (α : ℝ) : IsObsStoppingTime (singleThresholdShiryaevStoppingTime f g π α) :=
  isObsStoppingTime_sInf_event fun k _ ↦ by
    let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 k
    have hm := measurable_mpsStat hf hg π {Finset.univ} (fun _ ↦ 1) k
    exact measurableSet_le measurable_const (hm.div (measurable_const.add hm))

private lemma mpsStat_singleton_nonneg [MeasurableSpace 𝒳] {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i)) {π : ℕ → ℝ}
    (hπ : IsChangePrior π) (hTail : ∀ n, 0 < priorTail π n) (n : ℕ) (ω : ℕ → 𝒳) :
    0 ≤ mpsStat f g π {Finset.univ} (fun _ ↦ 1) n ω :=
  mul_nonneg (one_div_nonneg.mpr (hTail n).le) (Finset.sum_nonneg fun k hk ↦
    mul_nonneg (hπ.nonneg (Finset.mem_Icc.mp hk).1) (by
      simp only [Finset.sum_singleton, one_mul, multislotDensity_univ]
      exact Finset.prod_nonneg fun _ _ ↦ (div_pos ((hg _).pos _) ((hf _).pos _)).le))

private lemma belief_ge_iff_stat_ge {R α : ℝ} (hR : 0 ≤ R) (hα : α ∈ Ioo 0 1) :
    1 - α ≤ R / (1 + R) ↔ (1 - α) / α ≤ R := by
  rw [le_div_iff₀ (by linarith : 0 < 1 + R), div_le_iff₀ hα.1]
  constructor <;> intro h <;> nlinarith

/-- For every `α ∈ (0, 1)`, `singleThresholdShiryaevStoppingTime f g π α` belongs to
`falseAlarmClass μ f π α`. -/
theorem singleThresholdShiryaevStoppingTime_mem_falseAlarmClass [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i))
    {π : ℕ → ℝ} (hπ : IsChangePrior π) (hTail : ∀ n, 0 < priorTail π n) {α : ℝ}
    (hα : α ∈ Ioo 0 1) :
    singleThresholdShiryaevStoppingTime f g π α ∈ falseAlarmClass μ f π α := by
  have hτ := isObsStoppingTime_singleThresholdShiryaevStoppingTime (fun i ↦ (hf i).measurable)
    (fun i ↦ (hg i).measurable) π α
  refine ⟨hτ, falseAlarmProb_le_of_mpsStat_ge hf hg hπ hTail (by simp) hα hτ
    fun n _ ω hω ↦ (belief_ge_iff_stat_ge (mpsStat_singleton_nonneg hf hg hπ hTail n ω) hα).mp
      (sInf_natCast_image_eq_coe_imp (P := fun m ↦ 1 ≤ m ∧ 1 - α ≤
        generalShiryaevBelief f g π m ω)
        (by simpa only [singleThresholdShiryaevStoppingTime_def] using hω)).2⟩

private lemma exists_chernoff_lt_one_llr [MeasurableSpace 𝒳] {μ : Measure 𝒳} {f g : 𝒳 → ℝ}
    (hf : IsPosDensity μ f) (hg : IsPosDensity μ g)
    (hint : Integrable (fun x ↦ Real.log (g x / f x)) (densityMeasure μ g)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Ioc (0 : ℝ) 1,
      Integrable (fun x ↦ Real.exp (-θ * Real.log (g x / f x))) (densityMeasure μ g) ∧
      Real.exp (θ * ((∫ x, Real.log (g x / f x) ∂densityMeasure μ g) - δ)) *
        ∫ x, Real.exp (-θ * Real.log (g x / f x)) ∂densityMeasure μ g < 1 := by
  let P := densityMeasure μ g; let _ := hg.isDensity.isProbabilityMeasure_densityMeasure
  let Z (x : 𝒳) : ℝ := Real.log (g x / f x); let c : ℝ := (∫ x, Z x ∂P) - δ
  let W (x : 𝒳) : ℝ := Z x - c
  have hWm : Measurable W := ((hg.measurable.div hf.measurable).log).sub_const c
  have hexpZ : Integrable (fun x ↦ Real.exp (-Z x)) P := by
    rw [integrable_densityMeasure_iff hg.isDensity]
    refine hf.isDensity.integrable.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [smul_eq_mul, Z]
    rw [Real.exp_neg, Real.exp_log (div_pos (hg.pos x) (hf.pos x)), inv_div,
      mul_div_cancel₀ _ (hg.pos x).ne']
  have hexpW : Integrable (fun x ↦ Real.exp (-W x)) P :=
    (hexpZ.const_mul (Real.exp c)).congr (Eventually.of_forall fun x ↦ by
      dsimp only [W]; rw [← Real.exp_add]; congr 1; ring)
  have hbd (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (w : ℝ) :
      |(Real.exp (-θ * w) - 1) / θ| ≤ |w| + |Real.exp (-w) - 1| := by
    have hlo : -w ≤ (Real.exp (-θ * w) - 1) / θ := by
      rw [le_div_iff₀ hθ0]; linarith [Real.add_one_le_exp (-θ * w)]
    have hhi : (Real.exp (-θ * w) - 1) / θ ≤ Real.exp (-w) - 1 := by
      have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-w))
        (show 0 ≤ 1 - θ by linarith) hθ0.le (by ring)
      rw [Real.exp_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
        mul_one, show θ * -w = -θ * w by ring] at hc
      rw [div_le_iff₀ hθ0]; linarith
    rw [abs_le]; constructor <;> linarith [neg_le_abs w, le_abs_self (Real.exp (-w) - 1),
      neg_le_abs (Real.exp (-w) - 1), le_abs_self w]
  let t (m : ℕ) : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
  have ht0 (m : ℕ) : 0 < t m := by dsimp only [t]; positivity
  have ht1 (m : ℕ) : t m ≤ 1 := by
    dsimp only [t]; rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos m
  have ht_gt : Tendsto t atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun m ↦ by dsimp only [t]; push_cast; rfl)
      (Eventually.of_forall ht0)
  have hdom : Integrable (fun x ↦ |W x| + |Real.exp (-W x) - 1|) P :=
    (hint.sub (integrable_const c)).norm.add (hexpW.sub (integrable_const 1)).norm
  have hFm (m : ℕ) : AEStronglyMeasurable (fun x ↦ (Real.exp (-t m * W x) - 1) / t m) P :=
    (((measurable_const.mul hWm).exp.sub measurable_const).div_const _).aestronglyMeasurable
  have heW (m : ℕ) : Integrable (fun x ↦ Real.exp (-t m * W x)) P := by
    have hF := hdom.mono' (hFm m) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hbd (t m) (ht0 m) (ht1 m) (W x))
    exact ((hF.const_mul (t m)).add (integrable_const 1)).congr (Eventually.of_forall fun x ↦ by
      dsimp only [Pi.add_apply, Pi.mul_apply]; field_simp [(ht0 m).ne']; ring)
  have hlim : Tendsto (fun m : ℕ ↦ (∫ x, Real.exp (-t m * W x) ∂P - 1) / t m)
      atTop (nhds (-δ)) := by
    have hrw (m : ℕ) : (∫ x, Real.exp (-t m * W x) ∂P - 1) / t m =
        ∫ x, (Real.exp (-t m * W x) - 1) / t m ∂P := by
      rw [integral_div, integral_sub (heW m) (integrable_const 1), integral_const, probReal_univ,
        one_smul]
    have hint_negW : ∫ x, -W x ∂P = -δ := by
      rw [integral_neg]; dsimp only [W, c]
      rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]; ring
    simp_rw [hrw]; rw [← hint_negW]
    refine tendsto_integral_of_dominated_convergence
      (bound := fun x ↦ |W x| + |Real.exp (-W x) - 1|) hFm hdom
      (fun m ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hbd (t m) (ht0 m) (ht1 m) (W x))
      (Eventually.of_forall fun x ↦ ?_)
    have hder : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * W x)) (-W x) 0 := by
      simpa [Real.exp_zero] using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (W x)).exp
    exact (hder.tendsto_slope_zero_right.comp ht_gt).congr fun _ ↦ by
      simp only [Function.comp_def, smul_eq_mul, zero_add, neg_zero, zero_mul, Real.exp_zero,
        div_eq_inv_mul]
  obtain ⟨m, hm⟩ := (hlim.eventually (Iio_mem_nhds (by linarith : -δ < 0))).exists
  have hexp_eq (x : 𝒳) : Real.exp (t m * c) * Real.exp (-t m * Z x) = Real.exp (-t m * W x) := by
    rw [← Real.exp_add]; dsimp only [W]; congr 1; ring
  refine ⟨t m, ⟨ht0 m, ht1 m⟩, ((heW m).const_mul (Real.exp (-t m * c))).congr
    (Eventually.of_forall fun x ↦ by
      dsimp only; rw [← Real.exp_add]; dsimp only [W, Z]; congr 1; ring), ?_⟩
  change Real.exp (t m * c) * ∫ x, Real.exp (-t m * Z x) ∂P < 1
  rw [← integral_const_mul, integral_congr_ae (Eventually.of_forall hexp_eq)]
  linarith [(div_lt_iff₀ (ht0 m)).mp hm]

private lemma periodic_lower_tail_summable_of_klDiv_ne_top [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [SigmaFinite μ] {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsPosDensity μ (f i))
    (hg : ∀ i, IsPosDensity μ (g i)) (hfin : periodicKLDiv μ g f ≠ ⊤) {k : ℕ} (hk : 1 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) :
    (∑' n : ℕ, changePointLaw μ f g k {ω | (1 / ((n + 1 : ℕ) : ℝ)) *
      (∑ i ∈ Finset.Ico k (k + (n + 1)), Real.log (g (slotIdx T i) (ω i) / f (slotIdx T i) (ω i))) <
      (periodicKLDiv μ g f).toReal - δ}) < ⊤ := by
  let P := changePointLaw μ f g k
  let _ := isProbabilityMeasure_changePointLaw (fun i ↦ (hf i).isDensity)
    (fun i ↦ (hg i).isDensity) k
  have hint_slot := (periodicKLDiv_ne_top_iff_integrable hg hf).mp hfin
  let llr (j : Fin T) (x : 𝒳) : ℝ := Real.log (g j x / f j x)
  have hm (j : Fin T) : Measurable (llr j) := ((hg j).measurable.div (hf j).measurable).log
  refine lt_of_le_of_lt (tsum_le_tsum fun n ↦ measure_mono fun ω hω ↦ ?_)
    (periodic_llr_deviation_tsum_lt_top hf hg hfin hk hδ Neg.neg
      (fun a b ↦ by linarith [neg_le_abs b]) (fun c _ a ↦ by ring)
      (fun x ↦ by simp [Finset.sum_neg_distrib]) fun r ↦ ?_)
  · change δ < _; change _ < _ at hω; linarith
  · set s := slotIdx T (k + r.1); set η := δ / (2 * (T : ℝ))
    have hη : 0 < η := div_pos hδ (mul_pos zero_lt_two (Nat.cast_pos.mpr (NeZero.pos T)))
    obtain ⟨θ, ⟨hθ0, _⟩, h_int, hrate⟩ := exists_chernoff_lt_one_llr (hf s) (hg s) (hint_slot s) hη
    set μr := ∫ x, llr s x ∂densityMeasure μ (g s)
    set ρ := Real.exp (θ * (μr - η)) * ∫ x, Real.exp (-θ * llr s x) ∂densityMeasure μ (g s)
    obtain ⟨hind, hlaw⟩ := iIndepFun_residue_eval (fun i ↦ (hf i).isDensity)
      (fun i ↦ (hg i).isDensity) hk r
    let φw (x : 𝒳) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (θ * (μr - η)) * Real.exp (-θ * llr s x))
    have hφm : Measurable φw :=
      (measurable_const.mul ((measurable_const.mul (hm s)).exp)).ennreal_ofReal
    have h_le (q : ℕ) : P {ω | η < -((∑ j ∈ Finset.range (q + 1), llr s (ω (k + r.1 + j * T))) /
        ((q + 1 : ℕ) : ℝ) - μr)} ≤ (ENNReal.ofReal ρ) ^ (q + 1) := by
      let W (j : ℕ) (ω : ℕ → 𝒳) : ℝ≥0∞ := φw (ω (k + r.1 + j * T))
      have hWm (j : ℕ) : Measurable (W j) := hφm.comp (measurable_pi_apply _)
      have hmk := mul_meas_ge_le_lintegral₀ (μ := P)
        (Finset.measurable_prod (Finset.range (q + 1)) fun j _ ↦ hWm j).aemeasurable 1
      rw [one_mul, lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range (q + 1)) W
        (Kernel.iIndepFun.comp hind (fun _ ↦ φw) (fun _ ↦ hφm)) hWm] at hmk
      have hfac (j : ℕ) : ∫⁻ ω, W j ω ∂P = ENNReal.ofReal ρ := by
        rw [(hlaw j).lintegral_comp hφm.aemeasurable]
        dsimp only [φw]; simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal
          h_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_const, Finset.card_range] at hmk
      refine (measure_mono fun ω hω ↦ ?_).trans hmk
      change 1 ≤ ∏ j ∈ Finset.range (q + 1), W j ω
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show ∏ j ∈ Finset.range (q + 1),
          (Real.exp (θ * (μr - η)) * Real.exp (-θ * llr s (ω (k + r.1 + j * T)))) =
          Real.exp (θ * (((q + 1 : ℕ) : ℝ) * (μr - η) -
            ∑ j ∈ Finset.range (q + 1), llr s (ω (k + r.1 + j * T)))) by
        simp_rw [← Real.exp_add, ← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]; congr 1; ring]
      refine Real.one_le_exp (mul_nonneg hθ0.le ?_)
      change η < -((∑ j ∈ Finset.range (q + 1), llr s (ω (k + r.1 + j * T))) /
        ((q + 1 : ℕ) : ℝ) - μr) at hω
      linarith [(div_lt_iff₀ (show (0 : ℝ) < ((q + 1 : ℕ) : ℝ) by positivity)).mp
        (show (∑ j ∈ Finset.range (q + 1), llr s (ω (k + r.1 + j * T))) / ((q + 1 : ℕ) : ℝ) <
          μr - η by linarith)]
    refine lt_of_le_of_lt (tsum_le_tsum h_le) ?_; rw [ENNReal.tsum_geometric_add_one]
    have hlt1 : ENNReal.ofReal ρ < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hrate
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt1))

/-- First-order asymptotic optimality of the single-threshold periodic Shiryaev stopping time
`singleThresholdShiryaevStoppingTime f g π α` under `0 < periodicKLDiv μ g f < ⊤`,
`HasPriorTailRate π d`, and `HasFinitePriorEntropy π` (no second-moment assumption required). -/
theorem singleThresholdShiryaev_asymptotic_optimality [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [SigmaFinite μ] {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsPosDensity μ (f i))
    (hg : ∀ i, IsPosDensity μ (g i)) (hpos : 0 < periodicKLDiv μ g f)
    (hfin : periodicKLDiv μ g f ≠ ⊤) {π : ℕ → ℝ} {d : ℝ} (hπ : IsChangePrior π)
    (hA1 : HasPriorTailRate π d) (hA2 : HasFinitePriorEntropy π) :
    (∀ α ∈ Ioo 0 1, singleThresholdShiryaevStoppingTime f g π α ∈ falseAlarmClass μ f π α) ∧
      ((fun α : ℝ ↦ (avgDetectionDelay μ f g π
        (singleThresholdShiryaevStoppingTime f g π α)).toReal) ~[nhdsWithin 0 (Ioi 0)]
        (fun α : ℝ ↦ |Real.log α| / ((periodicKLDiv μ g f).toReal + d))) ∧
      ((fun α : ℝ ↦ (⨅ τ ∈ falseAlarmClass μ f π α, avgDetectionDelay μ f g π τ).toReal)
        ~[nhdsWithin 0 (Ioi 0)]
        (fun α : ℝ ↦ |Real.log α| / ((periodicKLDiv μ g f).toReal + d))) := by
  have hp : IsSlotMixingPMF ({Finset.univ} : Finset (Finset (Fin T))) (fun _ ↦ 1) := by
    simp
  have hper (δ : ℝ) (hδ : 0 < δ) := prior_mul_periodic_lt_top (T := T) hπ
    (fun k ↦ ∑' n : ℕ, changePointLaw μ f g k {ω | (1 / ((n + 1 : ℕ) : ℝ)) *
      (∑ i ∈ Finset.Ico k (k + (n + 1)), Real.log (g (slotIdx T i) (ω i) / f (slotIdx T i) (ω i))) <
      (periodicKLDiv μ g f).toReal - δ})
    (fun _ hk ↦ periodic_tsum_event_add_period (fun i ↦ (hf i).isDensity)
      (fun i ↦ (hg i).isDensity) hk measurableSet_Iio)
    (fun r ↦ periodic_lower_tail_summable_of_klDiv_ne_top hf hg hfin (by omega) hδ)
  have havg := avgDetectionDelay_upper_of_lower_tail (𝒮 := {Finset.univ}) (p := fun _ ↦ 1)
    (S := Finset.univ) hf hg hπ hA1 hA2 hp (Finset.mem_singleton_self _) zero_lt_one
    (by simpa only [multislotKLDiv_univ] using hpos)
    (by simpa only [multislotKLDiv_univ] using hfin)
    (fun δ hδ ↦ by simpa only [multislotDensity_univ, multislotKLDiv_univ] using hper δ hδ)
    (τ := fun α ↦ singleThresholdShiryaevStoppingTime f g π α)
    (fun α _ ↦ isObsStoppingTime_singleThresholdShiryaevStoppingTime (fun i ↦ (hf i).measurable)
      (fun i ↦ (hg i).measurable) π α)
    (fun α hα m hm ω hlt ↦ by
      by_contra hgt; push Not at hgt
      have hbel := (belief_ge_iff_stat_ge (mpsStat_singleton_nonneg hf hg hπ hA1.2.1 m ω) hα).mpr
        hgt.le
      exact not_le.mpr hlt (sInf_le (Set.mem_image_of_mem (Nat.cast : ℕ → ℕ∞)
        (show m ∈ {n : ℕ | 1 ≤ n ∧ 1 - α ≤ generalShiryaevBelief f g π n ω} from ⟨hm, hbel⟩))))
  simp only [multislotDensity_univ, multislotKLDiv_univ] at havg
  have hα_Ioo := eventually_Ioo_nhdsGT zero_lt_one
  have hc_pos : 0 < (periodicKLDiv μ g f).toReal + d :=
    add_pos_of_pos_of_nonneg (ENNReal.toReal_pos hpos.ne' hfin) hA1.1
  have hmem (α : ℝ) (hα : α ∈ Ioo 0 1) :=
    singleThresholdShiryaevStoppingTime_mem_falseAlarmClass hf hg hπ hA1.2.1 hα
  refine ⟨hmem, ?_, ?_⟩
  · refine isEquivalent_of_eventually_bounds hc_pos (hα_Ioo.mono havg.1) (fun ε hε ↦ ?_) havg.2
    filter_upwards [hα_Ioo, periodic_avgDetectionDelay_lower_bound hf hg hpos hfin hπ hA1 hε]
      with α hα hlb
    exact hlb.trans (iInf₂_le _ (hmem α hα))
  · refine isEquivalent_of_eventually_bounds hc_pos
      (hα_Ioo.mono fun α hα ↦ (iInf₂_le _ (hmem α hα)).trans_lt (havg.1 α hα))
      (fun ε hε ↦ periodic_avgDetectionDelay_lower_bound hf hg hpos hfin hπ hA1 hε) fun ε hε ↦ ?_
    filter_upwards [hα_Ioo, havg.2 ε hε] with α hα hub
    exact (iInf₂_le _ (hmem α hα)).trans hub

/-- Corollary of `singleThresholdShiryaev_asymptotic_optimality` when `0 < d`, dropping the
explicit `HasFinitePriorEntropy π` hypothesis. -/
theorem singleThresholdShiryaev_asymptotic_optimality_of_pos_rate [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [SigmaFinite μ] {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsPosDensity μ (f i))
    (hg : ∀ i, IsPosDensity μ (g i)) (hpos : 0 < periodicKLDiv μ g f)
    (hfin : periodicKLDiv μ g f ≠ ⊤) {π : ℕ → ℝ} {d : ℝ} (hπ : IsChangePrior π)
    (hA1 : HasPriorTailRate π d) (hd : 0 < d) :
    (∀ α ∈ Ioo 0 1, singleThresholdShiryaevStoppingTime f g π α ∈ falseAlarmClass μ f π α) ∧
      ((fun α : ℝ ↦ (avgDetectionDelay μ f g π
        (singleThresholdShiryaevStoppingTime f g π α)).toReal) ~[nhdsWithin 0 (Ioi 0)]
        (fun α : ℝ ↦ |Real.log α| / ((periodicKLDiv μ g f).toReal + d))) ∧
      ((fun α : ℝ ↦ (⨅ τ ∈ falseAlarmClass μ f π α, avgDetectionDelay μ f g π τ).toReal)
        ~[nhdsWithin 0 (Ioi 0)]
        (fun α : ℝ ↦ |Real.log α| / ((periodicKLDiv μ g f).toReal + d))) :=
  singleThresholdShiryaev_asymptotic_optimality hf hg hpos hfin hπ hA1
    (hasFinitePriorEntropy_of_hasPriorTailRate_pos hπ hA1 hd)

end SingleThresholdShiryaev

section SinusoidalGaussianWitness

private lemma isPosDensity_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsPosDensity volume (gaussianPDFReal m v) :=
  ⟨measurable_gaussianPDFReal m v, fun x ↦ gaussianPDFReal_pos m v x hv,
    lintegral_gaussianPDFReal_eq_one m hv⟩

private lemma densityMeasure_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    densityMeasure volume (gaussianPDFReal m v) = gaussianReal m v := by
  rw [densityMeasure_def, gaussianReal_of_var_ne_zero m hv, gaussianPDF_def]

/-- Sinusoidal pre-change mean profile `μ_{0, i} = |sin(π (i + 1) / 25)|` on `Fin 25`. -/
noncomputable def sinusoidalPreMean (i : Fin 25) : ℝ :=
  |Real.sin (Real.pi * ((i.1 + 1 : ℕ) : ℝ) / 25)|
/-- Common Gaussian variance `σ² = 1 / 100 = 0.01` in `ℝ≥0`. -/
noncomputable def sinusoidalGaussianVar : ℝ≥0 := (1 : ℝ≥0) / 100
/-- Sinusoidal pre-change `25`-periodic Gaussian density family `N(μ_{0, i}, 0.01)`. -/
noncomputable def sinusoidalPreDensity (i : Fin 25) : ℝ → ℝ :=
  gaussianPDFReal (sinusoidalPreMean i) sinusoidalGaussianVar
/-- Shifted post-change `25`-periodic Gaussian density family `N(μ_{0, i} + 3 / 5, 0.01)`. -/
noncomputable def sinusoidalPostDensity (i : Fin 25) : ℝ → ℝ :=
  gaussianPDFReal (sinusoidalPreMean i + 3 / 5) sinusoidalGaussianVar
/-- The `b`-th five-slot block `{5b, 5b + 1, 5b + 2, 5b + 3, 5b + 4}` in `Fin 25` (`b : Fin 5`). -/
def sinusoidalSlotBlock (b : Fin 5) : Finset (Fin 25) :=
  Finset.univ.filter fun i : Fin 25 ↦ i.1 / 5 = b.1
/-- Five-block candidate multislot family `{[0,4], [5,9], [10,14], [15,19], [20,24]}`. -/
def sinusoidalSlotFamily : Finset (Finset (Fin 25)) := Finset.univ.image sinusoidalSlotBlock
/-- Uniform mixing weights `p_S = 1 / 5` on `sinusoidalSlotFamily`. -/
noncomputable def sinusoidalSlotMixingPMF (_ : Finset (Fin 25)) : ℝ := 1 / 5

private lemma sinusoidalSlotBlock_injective : Function.Injective sinusoidalSlotBlock := by
  intro b₁ b₂ h
  have hmem : (⟨5 * b₁.1, by omega⟩ : Fin 25) ∈ sinusoidalSlotBlock b₁ := by
    simp [sinusoidalSlotBlock]
  rw [h] at hmem; simp only [sinusoidalSlotBlock, Finset.mem_filter, Finset.mem_univ] at hmem
  exact Fin.ext (by omega)

/-- Complete verification that the `T = 25` sinusoidal Gaussian multislot model with uniform mixing
on five five-slot blocks and geometric prior `ρ = 1 / 100` satisfies every hypothesis and conclusion
of the multislot strong law, lower bound, Hsu–Robbins complete convergence, and MPS optimality
theorems simultaneously. -/
theorem sinusoidalGaussian_multislot_model_valid :
    (∀ i : Fin 25, IsPosDensity volume (sinusoidalPreDensity i)) ∧
      (∀ i : Fin 25, IsPosDensity volume (sinusoidalPostDensity i)) ∧
      HasPosFiniteFirstMomentLLR volume sinusoidalPreDensity sinusoidalPostDensity ∧
      HasPosFiniteSecondMomentLLR volume sinusoidalPreDensity sinusoidalPostDensity ∧
      IsSlotMixingPMF sinusoidalSlotFamily sinusoidalSlotMixingPMF ∧
      IsChangePrior (geomPrior (1 / 100 : ℝ)) ∧
      HasPriorTailRate (geomPrior (1 / 100 : ℝ)) |Real.log (1 - (1 / 100 : ℝ))| ∧
      HasFinitePriorEntropy (geomPrior (1 / 100 : ℝ)) ∧
      ∀ b : Fin 5, sinusoidalSlotBlock b ∈ sinusoidalSlotFamily ∧
        (sinusoidalSlotBlock b).Nonempty ∧
        0 < sinusoidalSlotMixingPMF (sinusoidalSlotBlock b) ∧
        0 < multislotKLDiv volume sinusoidalPreDensity sinusoidalPostDensity
          (sinusoidalSlotBlock b) ∧
        multislotKLDiv volume sinusoidalPreDensity sinusoidalPostDensity
          (sinusoidalSlotBlock b) ≠ ⊤ ∧
        (fun α : ℝ ↦ (condDetectionDelay volume sinusoidalPreDensity
          (multislotDensity sinusoidalPreDensity sinusoidalPostDensity (sinusoidalSlotBlock b))
          (geomPrior (1 / 100 : ℝ))
          (mpsStoppingTime sinusoidalPreDensity sinusoidalPostDensity (geomPrior (1 / 100 : ℝ))
            sinusoidalSlotFamily sinusoidalSlotMixingPMF ((1 - α) / α))).toReal)
          ~[nhdsWithin 0 (Ioi 0)]
          (fun α : ℝ ↦ |Real.log α| /
            ((multislotKLDiv volume sinusoidalPreDensity sinusoidalPostDensity
              (sinusoidalSlotBlock b)).toReal + |Real.log (1 - (1 / 100 : ℝ))|)) := by
  have hv_ne : sinusoidalGaussianVar ≠ 0 := by norm_num [sinusoidalGaussianVar]
  have hv_val : (sinusoidalGaussianVar : ℝ) = (1 : ℝ) / 100 := by norm_num [sinusoidalGaussianVar]
  have hf : ∀ i : Fin 25, IsPosDensity volume (sinusoidalPreDensity i) := fun _ ↦
    isPosDensity_gaussianPDFReal _ hv_ne
  have hg : ∀ i : Fin 25, IsPosDensity volume (sinusoidalPostDensity i) := fun _ ↦
    isPosDensity_gaussianPDFReal _ hv_ne
  have hV1 : HasPosFiniteSecondMomentLLR volume sinusoidalPreDensity sinusoidalPostDensity := by
    intro i; set m₀ := sinusoidalPreMean i
    let Q := gaussianReal (m₀ + 3 / 5) sinusoidalGaussianVar
    have hlog_eq (x : ℝ) : Real.log (sinusoidalPostDensity i x / sinusoidalPreDensity i x) =
        60 * (x - m₀) - 18 := by
      simp only [sinusoidalPostDensity, sinusoidalPreDensity, gaussianPDFReal_def]
      have hsq : 0 < √(2 * Real.pi * (sinusoidalGaussianVar : ℝ)) := by rw [hv_val]; positivity
      rw [mul_div_mul_left _ _ (inv_pos.mpr hsq).ne', ← Real.exp_sub, Real.log_exp, hv_val]
      dsimp only [m₀]; ring
    have hdm : densityMeasure volume (sinusoidalPostDensity i) = Q :=
      densityMeasure_gaussianPDFReal _ hv_ne
    rw [hdm]; simp_rw [hlog_eq]
    have hid : MemLp (fun x : ℝ ↦ x) 2 Q := memLp_id_gaussianReal' 2 (by norm_num)
    have haff : MemLp (fun x : ℝ ↦ 60 * (x - m₀) - 18) 2 Q :=
      ((hid.sub (memLp_const m₀)).const_mul 60).sub (memLp_const 18)
    refine ⟨haff, ?_⟩
    have hint_aff := memLp_one_iff_integrable.mp (haff.mono_exponent (by norm_num))
    have hint_id := memLp_one_iff_integrable.mp (hid.mono_exponent (by norm_num))
    have hint_sub : Integrable (fun x : ℝ ↦ x - m₀) Q := hint_id.sub (integrable_const m₀)
    have hmean : ∫ x, (60 * (x - m₀) - 18) ∂Q = 18 := by
      rw [integral_sub (hint_sub.const_mul 60 : Integrable (fun x : ℝ ↦ 60 * (x - m₀)) Q)
          (integrable_const 18), integral_const_mul, integral_sub hint_id (integrable_const m₀),
        integral_id_gaussianReal, integral_const, integral_const, probReal_univ, one_smul,
        one_smul]; ring
    have hint_sqsub : Integrable (fun x : ℝ ↦ (60 * (x - m₀) - 18) ^ 2 -
        36 * (60 * (x - m₀) - 18)) Q := haff.integrable_sq.sub (hint_aff.const_mul 36)
    have hsub : ∫ x, ((60 * (x - m₀) - 18) - 18) ^ 2 ∂Q =
        (∫ x, (60 * (x - m₀) - 18) ^ 2 ∂Q) - 18 ^ 2 := by
      rw [show (fun x : ℝ ↦ ((60 * (x - m₀) - 18) - 18) ^ 2) = fun x ↦
            ((60 * (x - m₀) - 18) ^ 2 - 36 * (60 * (x - m₀) - 18)) + 18 ^ 2 by ext x; ring,
        integral_add hint_sqsub (integrable_const _),
        integral_sub haff.integrable_sq (hint_aff.const_mul 36), integral_const_mul, hmean,
        integral_const, probReal_univ, one_smul]; ring
    linarith [integral_nonneg (μ := Q) fun x ↦ sq_nonneg ((60 * (x - m₀) - 18) - 18)]
  have hM1 := hV1.hasPosFiniteFirstMomentLLR fun i ↦ (hg i).isDensity
  have hp : IsSlotMixingPMF sinusoidalSlotFamily sinusoidalSlotMixingPMF := by
    refine ⟨fun _ _ ↦ by norm_num [sinusoidalSlotMixingPMF], ?_⟩
    rw [sinusoidalSlotFamily, Finset.sum_image (fun _ _ _ _ h ↦ sinusoidalSlotBlock_injective h)]
    simp [sinusoidalSlotMixingPMF]
  have hρ0 : (0 : ℝ) < 1 / 100 := by norm_num
  have hρ1 : (1 / 100 : ℝ) < 1 := by norm_num
  have hπ := isChangePrior_geomPrior hρ0 hρ1
  have hA1 := hasPriorTailRate_geomPrior hρ0 hρ1
  have hA2 := (tsum_geomPrior_abs_log hρ0 hρ1).1
  refine ⟨hf, hg, hM1, hV1, hp, hπ, hA1, hA2, fun b ↦ ?_⟩
  have hb_m : sinusoidalSlotBlock b ∈ sinusoidalSlotFamily :=
    Finset.mem_image_of_mem _ (Finset.mem_univ b)
  have hb_ne : (sinusoidalSlotBlock b).Nonempty :=
    ⟨⟨5 * b.1, by omega⟩, by simp [sinusoidalSlotBlock]⟩
  have hpb : 0 < sinusoidalSlotMixingPMF (sinusoidalSlotBlock b) := by
    norm_num [sinusoidalSlotMixingPMF]
  exact ⟨hb_m, hb_ne, hpb, multislotKLDiv_pos hf hg hM1 hb_ne, multislotKLDiv_ne_top hf hg hM1 _,
    (mps_condDetectionDelay_upper_bound hf hg hV1 hπ hA1 hA2 hp hb_m hb_ne hpb).2.2⟩

end SinusoidalGaussianWitness

end Papers.arxiv_2303_02826
