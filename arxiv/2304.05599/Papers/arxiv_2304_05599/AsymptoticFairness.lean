module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi Kara, Hakan Kaya, Halim
   Yanikomeroglu, Chan-Tong Lam, Ben K. Ng, "Bit-Interleaved Multiple Access: Improved Fairness,
   Reliability, and Latency for Massive IoT Networks", arXiv:2304.05599 (v1),
   https://arxiv.org/abs/2304.05599v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_05599/README.md.
-/

public import Papers.arxiv_2304_05599.Defs

import Papers.arxiv_2304_05599.BitErrorRate
import Papers.arxiv_2304_05599.CapacityOutage
import Papers.arxiv_2304_05599.FairnessComplexity
import Papers.arxiv_2304_05599.HighSNRAsymptotics
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# High-SNR Asymptotic Fairness Limits for BIMA and Conventional NOMA

Formalization of the high-SNR fairness asymptotics in Section V-C Remark 5 (`main.tex:1222-1224`):

- High-SNR vanishing of BIMA outage probability and average BER under both Instantaneous Channel
  Ordering (ICO) and Statistical Channel Ordering (SCO), yielding unit asymptotic proportional
  fairness ($\mathsf{PFI}_{\mathsf{OP}}^{\mathsf{BIMA}} \to 1$,
  $\mathsf{PFI}_{\mathsf{BER}}^{\mathsf{BIMA}} \to 1$) for arbitrary modulation orders and target
  rates, and unit asymptotic Jain fairness ($\mathsf{JFI}_{\mathsf{OP}}^{\mathsf{BIMA}} \to 1$,
  $\mathsf{JFI}_{\mathsf{BER}}^{\mathsf{BIMA}} \to 1$) under uniform target rates and modulation
  orders.
- High-SNR log-SNR scaling of BIMA ergodic capacity
  $C_i^{\mathrm{BIMA}}(\rho) / \log_2 \rho \to \log_2 M_i / \log_2 M_{bw}$ under ICO and SCO,
  yielding $\mathsf{JFI}_{\mathsf{EC}}^{\mathsf{BIMA}} \to 1$ and
  $\mathsf{PFI}_{\mathsf{EC}}^{\mathsf{BIMA}} \to 1$ under uniform modulation orders $M_i = M$,
  alongside exact closed-form limits $\mathsf{JFI}(\log_2 M_i)$ and $\mathsf{PFI}(\log_2 M_i)$ for
  general modulation profiles.
- Asymptotic unfairness of conventional NOMA for $L \ge 2$ devices under perfect SIC on the first
  user: $\mathsf{PFI}_{\mathsf{EC}}^{(\mathrm{conv})}(\rho) \to 0$ and
  $\mathsf{JFI}_{\mathsf{EC}}^{(\mathrm{conv})}(\rho) \to 1 / L < 1$ as $\rho \to \infty$.

## Source correspondence

- `main.tex` (`arXiv:2304.05599v1`), Section V-C Remark 5
  (`main.tex:1222-1224`) and supporting discussion (`main.tex:1226`).
-/

public section

namespace Papers.arxiv_2304_05599

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

/-! ### Private Measure, Scaling, and Continuity Helpers -/

private lemma ae_nonneg_of_Iio_zero' {μγ : Measure ℝ} (hsupp : μγ (Set.Iio 0) = 0) :
    ∀ᵐ γ ∂μγ, 0 ≤ γ := by
  rwa [ae_iff, show {γ : ℝ | ¬ 0 ≤ γ} = Set.Iio (0 : ℝ) by ext γ; simp]

private lemma expMeasure_Iio_zero' (r : ℝ) : expMeasure r (Set.Iio 0) = 0 := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl

private lemma integrable_id_expMeasure' {r : ℝ} (hr : 0 < r) : Integrable id (expMeasure r) := by
  change Integrable (fun x : ℝ ↦ x) (expMeasure r)
  simpa using TauCeti.Probability.integrable_pow_expMeasure hr 1

private lemma icoGainMeasure_isProbability' (L : ℕ) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) :
    IsProbabilityMeasure (icoGainMeasure L σSq i) := by
  have := isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ)
  exact (Measure.isProbabilityMeasure_map_iff
    (TauCeti.measurable_orderStatistic _).aemeasurable).mpr inferInstance

private lemma icoGainMeasure_nullSingleton' (L : ℕ) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) :
    NullSingletonClass (icoGainMeasure L σSq i) := by
  rw [icoGainMeasure_eq_withDensity L hσ i]; infer_instance

private lemma icoGainMeasure_zero' (L : ℕ) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) :
    icoGainMeasure L σSq i {0} = 0 :=
  have := icoGainMeasure_nullSingleton' L hσ i; measure_singleton 0

private lemma icoGainMeasure_Iio_zero' (L : ℕ) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) :
    icoGainMeasure L σSq i (Set.Iio 0) = 0 := by
  rw [icoGainMeasure_eq_withDensity L hσ i, withDensity_apply _ measurableSet_Iio]
  exact setLIntegral_eq_zero measurableSet_Iio fun γ hγ ↦ by simp [icoGainPDF_of_neg L σSq i hγ]

private lemma scoGainMeasure_isProbability' {L : ℕ} {σSq : Fin L → ℝ} (i : Fin L)
    (hσ : 0 < σSq i) : IsProbabilityMeasure (scoGainMeasure σSq i) := by
  change IsProbabilityMeasure (expMeasure (1 / σSq i))
  exact isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ)

private lemma scoGainMeasure_nullSingleton' {L : ℕ} (σSq : Fin L → ℝ) (i : Fin L) :
    NullSingletonClass (scoGainMeasure σSq i) := by
  change NullSingletonClass (expMeasure (1 / σSq i)); infer_instance

private lemma scoGainMeasure_zero' {L : ℕ} (σSq : Fin L → ℝ) (i : Fin L) :
    scoGainMeasure σSq i {0} = 0 :=
  have := scoGainMeasure_nullSingleton' σSq i; measure_singleton 0

private lemma scoGainMeasure_Iio_zero' {L : ℕ} {σSq : Fin L → ℝ} (i : Fin L) :
    scoGainMeasure σSq i (Set.Iio 0) = 0 := by
  change expMeasure (1 / σSq i) (Set.Iio 0) = 0; exact expMeasure_Iio_zero' _

private lemma measurable_icoGainPDF' (L : ℕ) (σSq : ℝ) (i : Fin L) :
    Measurable (icoGainPDF L σSq i) := by
  rw [funext (icoGainPDF_def L σSq i)]
  exact Measurable.ite (measurableSet_Ici (a := (0 : ℝ))) (by fun_prop) measurable_const

private lemma exponentialPDFReal_eq_ite' {r : ℝ} (hr : 0 < r) (γ : ℝ) :
    exponentialPDFReal r γ = if 0 ≤ γ then r * Real.exp (-(r * γ)) else 0 :=
  (ENNReal.ofReal_eq_ofReal_iff (exponentialPDFReal_nonneg hr γ)
    (by split_ifs <;> positivity)).mp (exponentialPDF_eq r γ)

private lemma integrable_id_icoGainMeasure' (L : ℕ) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) :
    Integrable id (icoGainMeasure L σSq i) := by
  have hr := one_div_pos.mpr hσ
  have hm := (measurable_icoGainPDF' L σSq i).aemeasurable (μ := volume)
  have hpow1 := (TauCeti.Probability.integrable_expMeasure_iff (g := id) hr).mp
    (integrable_id_expMeasure' hr)
  rw [icoGainMeasure_eq_withDensity L hσ i, TauCeti.Probability.integrable_withDensity_ofReal_iff
    hm (Eventually.of_forall (icoGainPDF_nonneg L hσ i))]
  refine (hpow1.const_mul ((L : ℝ) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ))).mono'
    (hm.smul aemeasurable_id).aestronglyMeasurable (Eventually.of_forall fun γ ↦ ?_)
  by_cases hγ : 0 ≤ γ
  · simp only [smul_eq_mul, id_eq]
    rw [Real.norm_of_nonneg (mul_nonneg (icoGainPDF_nonneg L hσ i γ) hγ),
      icoGainPDF_of_nonneg L σSq i hγ, exponentialPDFReal_eq_ite' hr]
    simp only [hγ, ↓reduceIte]
    have h1me_nn : 0 ≤ 1 - Real.exp (-(γ / σSq)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hγ hσ.le)))
    have hpow := pow_le_one₀ h1me_nn (by linarith [Real.exp_pos (-(γ / σSq))]) (n := L - 1 - i.1)
    have hexp : Real.exp (-(((i.1 + 1 : ℕ) : ℝ) * γ / σSq)) ≤ Real.exp (-(1 / σSq * γ)) := by
      rw [Real.exp_le_exp,
        show ((i.1 + 1 : ℕ) : ℝ) * γ / σSq = ((i.1 + 1 : ℕ) : ℝ) * (1 / σSq * γ) by ring]
      have h1 : (1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i.1 + 1)
      nlinarith [mul_nonneg hr.le hγ]
    calc _ ≤ (L : ℝ) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) * (1 / σSq) *
          Real.exp (-(1 / σSq * γ)) * 1 * γ := by gcongr
      _ = _ := by ring
  · rw [icoGainPDF_of_neg L σSq i (not_le.mp hγ), exponentialPDFReal_eq_ite' hr,
      ite_eq_right_iff.mpr fun h ↦ absurd h hγ]; simp

private lemma integrable_id_scoGainMeasure' {L : ℕ} {σSq : Fin L → ℝ} (i : Fin L)
    (hσ : 0 < σSq i) : Integrable id (scoGainMeasure σSq i) := by
  change Integrable id (expMeasure (1 / σSq i))
  exact integrable_id_expMeasure' (one_div_pos.mpr hσ)

private lemma logb_one_add_le_div' {x : ℝ} (hx : 0 ≤ x) :
    Real.logb 2 (1 + x) ≤ x / Real.log 2 := by
  have h := Real.log_le_log (by linarith) (Real.add_one_le_exp x)
  rw [Real.log_exp, add_comm] at h
  exact div_le_div_of_nonneg_right h (Real.log_pos one_lt_two).le

private lemma integrable_logb_one_add_of_integrable_id {μγ : Measure ℝ}
    (hsupp : μγ (Set.Iio 0) = 0) (hint : Integrable id μγ) :
    Integrable (fun γ : ℝ ↦ Real.logb 2 (1 + γ)) μγ := by
  have hmeas : Measurable (fun γ : ℝ ↦ Real.logb 2 (1 + γ)) := by
    change Measurable fun γ : ℝ ↦ Real.log (1 + γ) / Real.log 2; fun_prop
  refine (hint.const_mul (1 / Real.log 2)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_of_Iio_zero' hsupp] with γ hγ
  rw [Real.norm_of_nonneg (Real.logb_nonneg one_lt_two (by linarith))]
  exact (logb_one_add_le_div' hγ).trans_eq (by simp [id_eq]; ring)

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {y : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (y i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds (x := (0 : ℝ))
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma propFairness_scale {L : ℕ} [NeZero L] (x : Fin L → ℝ) {c : ℝ} (hc : 0 < c) :
    propFairness (fun i ↦ c * x i) = propFairness x := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ c * x i) =
      c * Finset.univ.sup' Finset.univ_nonempty x := by
    refine le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' x (Finset.mem_univ i)) hc.le)
      ?_
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    rw [hi]
    exact Finset.le_sup' (fun j ↦ c * x j) (Finset.mem_univ i)
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ c * x i) =
      c * Finset.univ.inf' Finset.univ_nonempty x := by
    refine le_antisymm ?_
      (Finset.le_inf' _ _ fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le x (Finset.mem_univ i)) hc.le)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    rw [hi]
    exact Finset.inf'_le (fun j ↦ c * x j) (Finset.mem_univ i)
  have hpf (z : Fin L → ℝ) : propFairness z =
      1 - (Finset.univ.sup' Finset.univ_nonempty z - Finset.univ.inf' Finset.univ_nonempty z) /
        (Finset.univ.sup' Finset.univ_nonempty z +
          Finset.univ.inf' Finset.univ_nonempty z) := rfl
  rw [hpf, hpf, hsup, hinf]
  have h1 : c * Finset.univ.sup' Finset.univ_nonempty x -
      c * Finset.univ.inf' Finset.univ_nonempty x =
      c * (Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x) := by
    ring
  have h2 : c * Finset.univ.sup' Finset.univ_nonempty x +
      c * Finset.univ.inf' Finset.univ_nonempty x =
      c * (Finset.univ.sup' Finset.univ_nonempty x + Finset.univ.inf' Finset.univ_nonempty x) := by
    ring
  rw [h1, h2, mul_div_mul_left _ _ hc.ne']

private lemma tendsto_jainFairness_of_tendsto {α : Type*} {L : ℕ} {l : Filter α}
    {x : α → Fin L → ℝ} {y : Fin L → ℝ}
    (hlim : ∀ i : Fin L, Tendsto (fun a ↦ x a i) l (𝓝 (y i)))
    (hy_ne : ∑ i : Fin L, y i ^ 2 ≠ 0) (hL : 0 < L) :
    Tendsto (fun a ↦ jainFairness (x a)) l (𝓝 (jainFairness y)) := by
  have hnum : Tendsto (fun a ↦ (∑ i : Fin L, x a i) ^ 2) l (𝓝 ((∑ i : Fin L, y i) ^ 2)) :=
    (tendsto_finset_sum_real Finset.univ fun i _ ↦ hlim i).pow 2
  have hden : Tendsto (fun a ↦ (L : ℝ) * ∑ i : Fin L, x a i ^ 2) l
      (𝓝 ((L : ℝ) * ∑ i : Fin L, y i ^ 2)) :=
    (tendsto_const_nhds (x := (L : ℝ))).mul
      (tendsto_finset_sum_real Finset.univ fun i _ ↦ (hlim i).pow 2)
  have hden_ne : (L : ℝ) * ∑ i : Fin L, y i ^ 2 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hL.ne') hy_ne
  have hjf (z : Fin L → ℝ) : jainFairness z =
      (∑ i : Fin L, z i) ^ 2 / ((L : ℝ) * ∑ i : Fin L, z i ^ 2) := rfl
  simp_rw [hjf]
  exact hnum.div hden hden_ne

private lemma tendsto_sup'_fin {α : Type*} {L : ℕ} [NeZero L] {l : Filter α}
    {x : α → Fin L → ℝ} {y : Fin L → ℝ}
    (hlim : ∀ i : Fin L, Tendsto (fun a ↦ x a i) l (𝓝 (y i))) :
    Tendsto (fun a ↦ Finset.univ.sup' Finset.univ_nonempty (x a)) l
      (𝓝 (Finset.univ.sup' Finset.univ_nonempty y)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_all.mpr fun i ↦ Metric.tendsto_nhds.mp (hlim i) ε hε] with a ha
  rw [Real.dist_eq, abs_lt]
  constructor
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty y
    rw [hi₀]
    have h1 := (abs_lt.mp (Real.dist_eq (x a i₀) (y i₀) ▸ ha i₀)).1
    linarith [Finset.le_sup' (x a) (Finset.mem_univ i₀)]
  · obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (x a)
    rw [hi₁]
    have h2 := (abs_lt.mp (Real.dist_eq (x a i₁) (y i₁) ▸ ha i₁)).2
    linarith [Finset.le_sup' y (Finset.mem_univ i₁)]

private lemma tendsto_inf'_fin {α : Type*} {L : ℕ} [NeZero L] {l : Filter α}
    {x : α → Fin L → ℝ} {y : Fin L → ℝ}
    (hlim : ∀ i : Fin L, Tendsto (fun a ↦ x a i) l (𝓝 (y i))) :
    Tendsto (fun a ↦ Finset.univ.inf' Finset.univ_nonempty (x a)) l
      (𝓝 (Finset.univ.inf' Finset.univ_nonempty y)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_all.mpr fun i ↦ Metric.tendsto_nhds.mp (hlim i) ε hε] with a ha
  rw [Real.dist_eq, abs_lt]
  constructor
  · obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (x a)
    rw [hi₁]
    have h1 := (abs_lt.mp (Real.dist_eq (x a i₁) (y i₁) ▸ ha i₁)).1
    linarith [Finset.inf'_le y (Finset.mem_univ i₁)]
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty y
    rw [hi₀]
    have h2 := (abs_lt.mp (Real.dist_eq (x a i₀) (y i₀) ▸ ha i₀)).2
    linarith [Finset.inf'_le (x a) (Finset.mem_univ i₀)]

private lemma tendsto_propFairness_of_tendsto {α : Type*} {L : ℕ} [NeZero L] {l : Filter α}
    {x : α → Fin L → ℝ} {y : Fin L → ℝ}
    (hlim : ∀ i : Fin L, Tendsto (fun a ↦ x a i) l (𝓝 (y i)))
    (hsum_ne : Finset.univ.sup' Finset.univ_nonempty y +
      Finset.univ.inf' Finset.univ_nonempty y ≠ 0) :
    Tendsto (fun a ↦ propFairness (x a)) l (𝓝 (propFairness y)) := by
  have hsup := tendsto_sup'_fin hlim
  have hinf := tendsto_inf'_fin hlim
  have hpf (z : Fin L → ℝ) : propFairness z =
      1 - (Finset.univ.sup' Finset.univ_nonempty z - Finset.univ.inf' Finset.univ_nonempty z) /
        (Finset.univ.sup' Finset.univ_nonempty z +
          Finset.univ.inf' Finset.univ_nonempty z) := rfl
  simp_rw [hpf]
  exact (tendsto_const_nhds (x := (1 : ℝ))).sub ((hsup.sub hinf).div (hsup.add hinf) hsum_ne)

/-! ### High-SNR Vanishing of BIMA Outage Probability and Average BER -/

private lemma tendsto_bimaOutageThreshold_zero {L : ℕ} (M : Fin L → ℕ) (Rtarget : Fin L → ℝ)
    (i : Fin L) :
    Tendsto (fun ρ : ℝ ↦ bimaOutageThreshold M ρ Rtarget i) atTop (𝓝 0) := by
  let c : ℝ := (2 : ℝ) ^ (Real.logb 2 (bimaModulationOrder M : ℝ) * Rtarget i /
    Real.logb 2 (M i : ℝ)) - 1
  have heq : (fun ρ : ℝ ↦ bimaOutageThreshold M ρ Rtarget i) = (fun ρ : ℝ ↦ c * ρ⁻¹) := by
    ext ρ
    change (1 / ρ) * ((2 : ℝ) ^ (Real.logb 2 (bimaModulationOrder M : ℝ) * Rtarget i /
      Real.logb 2 (M i : ℝ)) - 1) = c * ρ⁻¹
    dsimp [c]; ring
  rw [heq]
  simpa using (tendsto_const_nhds (x := c)).mul tendsto_inv_atTop_zero

/-- Under ICO with $M_j \ge 2$, $\sigma^2 > 0$, and $R_{\mathrm{target},i} \ge 0$, the BIMA outage
probability of device `i` vanishes as $\rho \to \infty$. -/
theorem tendsto_bimaOutageProb_ico_zero {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j : Fin L, 2 ≤ M j)
    {σSq : ℝ} (hσ : 0 < σSq) {Rtarget : Fin L → ℝ} (i : Fin L) (hR : 0 ≤ Rtarget i) :
    Tendsto (fun ρ : ℝ ↦ bimaOutageProb M ρ Rtarget (icoGainMeasure L σSq i) i) atTop (𝓝 0) := by
  have hev : (fun ρ : ℝ ↦ ∑ j ∈ Finset.Icc (L - i.1) L, ∑ p ∈ Finset.range (L - j + 1),
      (Nat.choose L j : ℝ) * (Nat.choose (L - j) p : ℝ) * (-1 : ℝ) ^ p *
        (1 - Real.exp (-(bimaOutageThreshold M ρ Rtarget i / σSq))) ^ (j + p)) =ᶠ[atTop]
      (fun ρ : ℝ ↦ bimaOutageProb M ρ Rtarget (icoGainMeasure L σSq i) i) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    exact (bimaOutageProb_ico_eq hM hρ hσ i hR).symm
  refine Tendsto.congr' hev ?_
  have hzero : (0 : ℝ) = ∑ j ∈ Finset.Icc (L - i.1) L, ∑ p ∈ Finset.range (L - j + 1),
      (Nat.choose L j : ℝ) * (Nat.choose (L - j) p : ℝ) * (-1 : ℝ) ^ p * (0 : ℝ) ^ (j + p) := by
    symm; refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun p _ ↦ ?_
    have hj_pos : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    simp [zero_pow (by omega : j + p ≠ 0)]
  rw [hzero]
  refine tendsto_finset_sum_real _ fun j _ ↦ tendsto_finset_sum_real _ fun p _ ↦ ?_
  refine (tendsto_const_nhds (x :=
    (Nat.choose L j : ℝ) * (Nat.choose (L - j) p : ℝ) * (-1 : ℝ) ^ p)).mul ?_
  have hexp0 : Tendsto (fun ρ : ℝ ↦ -(bimaOutageThreshold M ρ Rtarget i / σSq)) atTop (𝓝 0) := by
    simpa using ((tendsto_bimaOutageThreshold_zero M Rtarget i).div_const σSq).neg
  have hexp : Tendsto (fun ρ : ℝ ↦ 1 - Real.exp (-(bimaOutageThreshold M ρ Rtarget i / σSq)))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((Real.continuous_exp.tendsto 0).comp hexp0)
  exact hexp.pow (j + p)

/-- Under SCO with $M_j \ge 2$, $\sigma_i^2 > 0$, and $R_{\mathrm{target},i} \ge 0$, the BIMA outage
probability of device `i` vanishes as $\rho \to \infty$. -/
theorem tendsto_bimaOutageProb_sco_zero {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j : Fin L, 2 ≤ M j)
    {σSq : Fin L → ℝ} {Rtarget : Fin L → ℝ} (i : Fin L) (hσ : 0 < σSq i) (hR : 0 ≤ Rtarget i) :
    Tendsto (fun ρ : ℝ ↦ bimaOutageProb M ρ Rtarget (scoGainMeasure σSq i) i) atTop (𝓝 0) := by
  have hev : (fun ρ : ℝ ↦ 1 - Real.exp (-(bimaOutageThreshold M ρ Rtarget i / σSq i))) =ᶠ[atTop]
      (fun ρ : ℝ ↦ bimaOutageProb M ρ Rtarget (scoGainMeasure σSq i) i) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    exact (bimaOutageProb_sco_eq hM hρ i hσ hR).symm
  refine Tendsto.congr' hev ?_
  have hexp0 : Tendsto (fun ρ : ℝ ↦ -(bimaOutageThreshold M ρ Rtarget i / σSq i))
      atTop (𝓝 0) := by
    simpa using ((tendsto_bimaOutageThreshold_zero M Rtarget i).div_const (σSq i)).neg
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((Real.continuous_exp.tendsto 0).comp hexp0)

private lemma tendsto_one_sub_sqrt_div_one_add_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ρ : ℝ ↦ 1 - Real.sqrt ((c * ρ) / (1 + c * ρ))) atTop (𝓝 0) := by
  have hev : (fun ρ : ℝ ↦ 1 - Real.sqrt ((1 + (c * ρ)⁻¹)⁻¹)) =ᶠ[atTop]
      (fun ρ : ℝ ↦ 1 - Real.sqrt ((c * ρ) / (1 + c * ρ))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    have hcr : 0 < c * ρ := mul_pos hc hρ
    congr 2; field_simp [hcr.ne', (by linarith : 1 + c * ρ ≠ 0)]; ring
  refine Tendsto.congr' hev ?_
  have hinv : Tendsto (fun ρ : ℝ ↦ (c * ρ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hc)
  have h1 : Tendsto (fun ρ : ℝ ↦ (1 + (c * ρ)⁻¹)⁻¹) atTop (𝓝 ((1 + 0)⁻¹)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).inv₀ (by norm_num)
  have h1' : Tendsto (fun ρ : ℝ ↦ (1 + (c * ρ)⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero, inv_one] using h1
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub ((Real.continuous_sqrt.tendsto 1).comp h1')
  rw [Real.sqrt_one, sub_self] at hsub
  exact hsub

/-- Under ICO with $M_{bw} \ge 2$ and $\sigma^2 > 0$, the BIMA average BER of device `i` vanishes
as $\rho \to \infty$. -/
theorem tendsto_bimaAvgBER_ico_zero {L Mbw : ℕ} (hMbw : 2 ≤ Mbw) {σSq : ℝ} (hσ : 0 < σSq)
    (i : Fin L) :
    Tendsto (fun ρ : ℝ ↦ bimaAvgBER Mbw ρ (icoGainMeasure L σSq i)) atTop (𝓝 0) := by
  have hev : (fun ρ : ℝ ↦ (qamBERPrefactor Mbw * (L : ℝ) / 2) *
      (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) *
      ∑ p ∈ Finset.range (L - 1 - i.1 + 1),
        (-1 : ℝ) ^ p * (Nat.choose (L - 1 - i.1) p : ℝ) * (1 / ((i.1 + 1 + p : ℕ) : ℝ)) *
          (1 - Real.sqrt ((bimaModulationGain Mbw ρ * σSq / ((i.1 + 1 + p : ℕ) : ℝ)) /
            (1 + bimaModulationGain Mbw ρ * σSq / ((i.1 + 1 + p : ℕ) : ℝ))))) =ᶠ[atTop]
      (fun ρ : ℝ ↦ bimaAvgBER Mbw ρ (icoGainMeasure L σSq i)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
    exact (bimaAvgBER_ico_eq hMbw hρ hσ i).symm
  refine Tendsto.congr' hev ?_
  have hzero : (0 : ℝ) = (qamBERPrefactor Mbw * (L : ℝ) / 2) *
      (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) *
      ∑ p ∈ Finset.range (L - 1 - i.1 + 1),
        (-1 : ℝ) ^ p * (Nat.choose (L - 1 - i.1) p : ℝ) * (1 / ((i.1 + 1 + p : ℕ) : ℝ)) * 0 := by
    simp
  rw [hzero]
  refine (tendsto_const_nhds (x :=
    (qamBERPrefactor Mbw * (L : ℝ) / 2) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ))).mul
    (tendsto_finset_sum_real _ fun p _ ↦ (tendsto_const_nhds (x :=
      (-1 : ℝ) ^ p * (Nat.choose (L - 1 - i.1) p : ℝ) * (1 / ((i.1 + 1 + p : ℕ) : ℝ)))).mul ?_)
  have hM1 : 0 < (Mbw : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < Mbw))
  have hp : 0 < ((i.1 + 1 + p : ℕ) : ℝ) := by positivity
  let c : ℝ := 3 * σSq / (2 * ((Mbw : ℝ) - 1) * ((i.1 + 1 + p : ℕ) : ℝ))
  have hc : 0 < c := by positivity
  have heq : (fun ρ : ℝ ↦
      1 - Real.sqrt ((bimaModulationGain Mbw ρ * σSq / ((i.1 + 1 + p : ℕ) : ℝ)) /
        (1 + bimaModulationGain Mbw ρ * σSq / ((i.1 + 1 + p : ℕ) : ℝ)))) =
      (fun ρ : ℝ ↦ 1 - Real.sqrt ((c * ρ) / (1 + c * ρ))) := by
    ext ρ
    have hg : bimaModulationGain Mbw ρ = 3 * ρ / (2 * ((Mbw : ℝ) - 1)) := rfl
    rw [hg]; dsimp [c]
    have hmul : 3 * ρ / (2 * ((Mbw : ℝ) - 1)) * σSq / ((i.1 + 1 + p : ℕ) : ℝ) =
        3 * σSq / (2 * ((Mbw : ℝ) - 1) * ((i.1 + 1 + p : ℕ) : ℝ)) * ρ := by
      field_simp [hM1.ne', hp.ne']
    rw [hmul]
  rw [heq]; exact tendsto_one_sub_sqrt_div_one_add_atTop hc

/-- Under SCO with $M_{bw} \ge 2$ and $\sigma_i^2 > 0$, the BIMA average BER of device `i` vanishes
as $\rho \to \infty$. -/
theorem tendsto_bimaAvgBER_sco_zero {L Mbw : ℕ} (hMbw : 2 ≤ Mbw) {σSq : Fin L → ℝ} (i : Fin L)
    (hσ : 0 < σSq i) :
    Tendsto (fun ρ : ℝ ↦ bimaAvgBER Mbw ρ (scoGainMeasure σSq i)) atTop (𝓝 0) := by
  have hev : (fun ρ : ℝ ↦ (qamBERPrefactor Mbw / 2) *
      (1 - Real.sqrt (bimaModulationGain Mbw ρ * σSq i /
        (1 + bimaModulationGain Mbw ρ * σSq i)))) =ᶠ[atTop]
      (fun ρ : ℝ ↦ bimaAvgBER Mbw ρ (scoGainMeasure σSq i)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
    exact (bimaAvgBER_sco_eq hMbw hρ i hσ).symm
  refine Tendsto.congr' hev ?_
  have hM1 : 0 < (Mbw : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < Mbw))
  let c : ℝ := 3 * σSq i / (2 * ((Mbw : ℝ) - 1))
  have hc : 0 < c := by positivity
  have heq : (fun ρ : ℝ ↦ (qamBERPrefactor Mbw / 2) *
      (1 - Real.sqrt (bimaModulationGain Mbw ρ * σSq i /
        (1 + bimaModulationGain Mbw ρ * σSq i)))) =
      (fun ρ : ℝ ↦ (qamBERPrefactor Mbw / 2) * (1 - Real.sqrt ((c * ρ) / (1 + c * ρ)))) := by
    ext ρ
    have hg : bimaModulationGain Mbw ρ = 3 * ρ / (2 * ((Mbw : ℝ) - 1)) := rfl
    rw [hg]; dsimp [c]; congr 4 <;> ring
  rw [heq]
  simpa using (tendsto_const_nhds (x := qamBERPrefactor Mbw / 2)).mul
    (tendsto_one_sub_sqrt_div_one_add_atTop hc)

/-! ### High-SNR BIMA Fairness Limits for OP and BER (Remark 5) -/

/-- Under ICO with $L \ge 1$, $M_j \ge 2$, $\sigma^2 > 0$, and $R_{\mathrm{target},i} \ge 0$, BIMA's
outage proportional fairness index converges to $1$ as $\rho \to \infty$. -/
theorem tendsto_propFairnessOP_bima_ico_one {L : ℕ} [NeZero L] {M : Fin L → ℕ}
    (hM : ∀ j : Fin L, 2 ≤ M j) {σSq : ℝ} (hσ : 0 < σSq) {Rtarget : Fin L → ℝ}
    (hR : ∀ i : Fin L, 0 ≤ Rtarget i) :
    Tendsto (fun ρ : ℝ ↦
      propFairnessOP (fun i ↦ bimaOutageProb M ρ Rtarget (icoGainMeasure L σSq i) i))
      atTop (𝓝 1) :=
  propFairnessOP_tendsto_one_of_tendsto_zero fun i ↦
    tendsto_bimaOutageProb_ico_zero hM hσ i (hR i)

/-- Under SCO with $L \ge 1$, $M_j \ge 2$, $\sigma_i^2 > 0$, and $R_{\mathrm{target},i} \ge 0$,
BIMA's outage proportional fairness index converges to $1$ as $\rho \to \infty$. -/
theorem tendsto_propFairnessOP_bima_sco_one {L : ℕ} [NeZero L] {M : Fin L → ℕ}
    (hM : ∀ j : Fin L, 2 ≤ M j) {σSq : Fin L → ℝ} (hσ : ∀ i : Fin L, 0 < σSq i)
    {Rtarget : Fin L → ℝ} (hR : ∀ i : Fin L, 0 ≤ Rtarget i) :
    Tendsto (fun ρ : ℝ ↦
      propFairnessOP (fun i ↦ bimaOutageProb M ρ Rtarget (scoGainMeasure σSq i) i))
      atTop (𝓝 1) :=
  propFairnessOP_tendsto_one_of_tendsto_zero fun i ↦
    tendsto_bimaOutageProb_sco_zero hM i (hσ i) (hR i)

/-- General high-SNR limit of `jainFairnessOP` when all outage probabilities vanish: converges to
`jainFairness Rtarget`, and to `1` when target rates are uniform
($R_{\mathrm{target},i} = r > 0$). -/
theorem tendsto_jainFairnessOP_of_tendsto_zero {α : Type*} {L : ℕ} [NeZero L] {l : Filter α}
    {Pout : α → Fin L → ℝ} {Rtarget : Fin L → ℝ}
    (hlim : ∀ i : Fin L, Tendsto (fun a ↦ Pout a i) l (𝓝 0))
    (hR_ne : ∑ i : Fin L, Rtarget i ^ 2 ≠ 0) :
    Tendsto (fun a ↦ jainFairnessOP (Pout a) Rtarget) l (𝓝 (jainFairness Rtarget)) := by
  have hnum : Tendsto (fun a ↦ (∑ i : Fin L, (1 - Pout a i) * Rtarget i) ^ 2) l
      (𝓝 ((∑ i : Fin L, Rtarget i) ^ 2)) := by
    have hs : Tendsto (fun a ↦ ∑ i : Fin L, (1 - Pout a i) * Rtarget i) l
        (𝓝 (∑ i : Fin L, Rtarget i)) := by
      refine tendsto_finset_sum_real Finset.univ fun i _ ↦ ?_
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hlim i)).mul_const (Rtarget i)
    exact hs.pow 2
  have hden_ne : (L : ℝ) * ∑ i : Fin L, Rtarget i ^ 2 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne L)) hR_ne
  have hlim_div : Tendsto (fun a ↦ (∑ i : Fin L, (1 - Pout a i) * Rtarget i) ^ 2 /
      ((L : ℝ) * ∑ i : Fin L, Rtarget i ^ 2)) l
      (𝓝 ((∑ i : Fin L, Rtarget i) ^ 2 / ((L : ℝ) * ∑ i : Fin L, Rtarget i ^ 2))) :=
    hnum.div tendsto_const_nhds hden_ne
  exact hlim_div

/-- Under ICO with uniform positive target rates $R_{\mathrm{target},i} = r > 0$, BIMA's outage
Jain fairness index converges to $1$ as $\rho \to \infty$. -/
theorem tendsto_jainFairnessOP_bima_ico_one {L : ℕ} [NeZero L] {M : Fin L → ℕ}
    (hM : ∀ j : Fin L, 2 ≤ M j) {σSq r : ℝ} (hσ : 0 < σSq) (hr : 0 < r) :
    Tendsto (fun ρ : ℝ ↦
      jainFairnessOP (fun i ↦ bimaOutageProb M ρ (fun _ ↦ r) (icoGainMeasure L σSq i) i)
        (fun _ ↦ r)) atTop (𝓝 1) := by
  have hR_ne : ∑ i : Fin L, (fun _ : Fin L ↦ r) i ^ 2 ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun _ _ ↦ sq_pos_of_pos hr) Finset.univ_nonempty)
  simpa [jainFairness_const hr.ne'] using tendsto_jainFairnessOP_of_tendsto_zero
    (fun i ↦ tendsto_bimaOutageProb_ico_zero hM hσ i hr.le) (Rtarget := fun _ ↦ r) hR_ne

/-- Under SCO with uniform positive target rates $R_{\mathrm{target},i} = r > 0$, BIMA's outage
Jain fairness index converges to $1$ as $\rho \to \infty$. -/
theorem tendsto_jainFairnessOP_bima_sco_one {L : ℕ} [NeZero L] {M : Fin L → ℕ}
    (hM : ∀ j : Fin L, 2 ≤ M j) {σSq : Fin L → ℝ} (hσ : ∀ i : Fin L, 0 < σSq i) {r : ℝ}
    (hr : 0 < r) :
    Tendsto (fun ρ : ℝ ↦
      jainFairnessOP (fun i ↦ bimaOutageProb M ρ (fun _ ↦ r) (scoGainMeasure σSq i) i)
        (fun _ ↦ r)) atTop (𝓝 1) := by
  have hR_ne : ∑ i : Fin L, (fun _ : Fin L ↦ r) i ^ 2 ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun _ _ ↦ sq_pos_of_pos hr) Finset.univ_nonempty)
  simpa [jainFairness_const hr.ne'] using tendsto_jainFairnessOP_of_tendsto_zero
    (fun i ↦ tendsto_bimaOutageProb_sco_zero hM i (hσ i) hr.le) (Rtarget := fun _ ↦ r) hR_ne

/-- Under ICO with $L \ge 1$, $M_j \ge 2$, and $\sigma^2 > 0$, BIMA's BER proportional fairness
index converges to $1$ as $\rho \to \infty$. -/
theorem tendsto_propFairnessBER_bima_ico_one {L : ℕ} [NeZero L] {M : Fin L → ℕ}
    (hM : ∀ j : Fin L, 2 ≤ M j) {σSq : ℝ} (hσ : 0 < σSq) :
    Tendsto (fun ρ : ℝ ↦
      propFairnessBER (fun i ↦ bimaAvgBER (bimaModulationOrder M) ρ (icoGainMeasure L σSq i)))
      atTop (𝓝 1) := by
  have hMbw : 2 ≤ bimaModulationOrder M := by
    rw [bimaModulationOrder_apply, ← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ 0)]
    exact (hM 0).trans (Nat.le_mul_of_pos_right _ (Finset.prod_pos fun j _ ↦ by
      have := hM j; omega))
  exact propFairnessBER_tendsto_one_of_tendsto_zero fun i ↦
    tendsto_bimaAvgBER_ico_zero hMbw hσ i

/-- Under SCO with $L \ge 1$, $M_j \ge 2$, and $\sigma_i^2 > 0$, BIMA's BER proportional fairness
index converges to $1$ as $\rho \to \infty$. -/
theorem tendsto_propFairnessBER_bima_sco_one {L : ℕ} [NeZero L] {M : Fin L → ℕ}
    (hM : ∀ j : Fin L, 2 ≤ M j) {σSq : Fin L → ℝ} (hσ : ∀ i : Fin L, 0 < σSq i) :
    Tendsto (fun ρ : ℝ ↦
      propFairnessBER (fun i ↦ bimaAvgBER (bimaModulationOrder M) ρ (scoGainMeasure σSq i)))
      atTop (𝓝 1) := by
  have hMbw : 2 ≤ bimaModulationOrder M := by
    rw [bimaModulationOrder_apply, ← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ 0)]
    exact (hM 0).trans (Nat.le_mul_of_pos_right _ (Finset.prod_pos fun j _ ↦ by
      have := hM j; omega))
  exact propFairnessBER_tendsto_one_of_tendsto_zero fun i ↦
    tendsto_bimaAvgBER_sco_zero hMbw i (hσ i)

/-- General high-SNR limit of `jainFairnessBER` when all BERs vanish: converges to
`jainFairness (fun i ↦ Real.logb 2 (M i : ℝ))`, and to `1` when $M_i = m \ge 2$ is uniform. -/
theorem tendsto_jainFairnessBER_of_tendsto_zero {α : Type*} {L : ℕ} [NeZero L] {l : Filter α}
    {Pe : α → Fin L → ℝ} {M : Fin L → ℕ}
    (hlim : ∀ i : Fin L, Tendsto (fun a ↦ Pe a i) l (𝓝 0)) (hM : ∀ i, 2 ≤ M i) :
    Tendsto (fun a ↦ jainFairnessBER (Pe a) M) l
      (𝓝 (jainFairness (fun i : Fin L ↦ Real.logb 2 (M i : ℝ)))) := by
  have hnum : Tendsto (fun a ↦ (∑ i : Fin L, (1 - Pe a i) * Real.logb 2 (M i : ℝ)) ^ 2) l
      (𝓝 ((∑ i : Fin L, Real.logb 2 (M i : ℝ)) ^ 2)) := by
    have hs : Tendsto (fun a ↦ ∑ i : Fin L, (1 - Pe a i) * Real.logb 2 (M i : ℝ)) l
        (𝓝 (∑ i : Fin L, Real.logb 2 (M i : ℝ))) := by
      refine tendsto_finset_sum_real Finset.univ fun i _ ↦ ?_
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hlim i)).mul_const
        (Real.logb 2 (M i : ℝ))
    exact hs.pow 2
  have hsum_ne : ∑ i : Fin L, Real.logb 2 (M i : ℝ) ^ 2 ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (Real.logb_pos one_lt_two
      (by exact_mod_cast (by have := hM i; omega : 1 < M i)))) Finset.univ_nonempty)
  have hden_ne : (L : ℝ) * ∑ i : Fin L, Real.logb 2 (M i : ℝ) ^ 2 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne L)) hsum_ne
  have hlim_div : Tendsto (fun a ↦ (∑ i : Fin L, (1 - Pe a i) * Real.logb 2 (M i : ℝ)) ^ 2 /
      ((L : ℝ) * ∑ i : Fin L, Real.logb 2 (M i : ℝ) ^ 2)) l
      (𝓝 ((∑ i : Fin L, Real.logb 2 (M i : ℝ)) ^ 2 /
        ((L : ℝ) * ∑ i : Fin L, Real.logb 2 (M i : ℝ) ^ 2))) :=
    hnum.div tendsto_const_nhds hden_ne
  exact hlim_div

/-- Under ICO with uniform modulation order $M_i = m \ge 2$, BIMA's BER Jain fairness index
converges to $1$ as $\rho \to \infty$. -/
theorem tendsto_jainFairnessBER_bima_ico_one {L m : ℕ} [NeZero L] (hm : 2 ≤ m) {σSq : ℝ}
    (hσ : 0 < σSq) :
    Tendsto (fun ρ : ℝ ↦
      jainFairnessBER
        (fun i ↦ bimaAvgBER (bimaModulationOrder (fun _ : Fin L ↦ m)) ρ (icoGainMeasure L σSq i))
        (fun _ : Fin L ↦ m)) atTop (𝓝 1) := by
  have hlog : Real.logb 2 (m : ℝ) ≠ 0 :=
    (Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < m))).ne'
  have hMbw : 2 ≤ bimaModulationOrder (fun _ : Fin L ↦ m) := by
    rw [bimaModulationOrder_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact hm.trans (Nat.le_self_pow (NeZero.ne L) m)
  simpa [jainFairness_const hlog] using
    tendsto_jainFairnessBER_of_tendsto_zero (M := fun _ : Fin L ↦ m)
      (fun i ↦ tendsto_bimaAvgBER_ico_zero hMbw hσ i) (fun _ ↦ hm)

/-- Under SCO with uniform modulation order $M_i = m \ge 2$, BIMA's BER Jain fairness index
converges to $1$ as $\rho \to \infty$. -/
theorem tendsto_jainFairnessBER_bima_sco_one {L m : ℕ} [NeZero L] (hm : 2 ≤ m) {σSq : Fin L → ℝ}
    (hσ : ∀ i : Fin L, 0 < σSq i) :
    Tendsto (fun ρ : ℝ ↦
      jainFairnessBER
        (fun i ↦ bimaAvgBER (bimaModulationOrder (fun _ : Fin L ↦ m)) ρ (scoGainMeasure σSq i))
        (fun _ : Fin L ↦ m)) atTop (𝓝 1) := by
  have hlog : Real.logb 2 (m : ℝ) ≠ 0 :=
    (Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < m))).ne'
  have hMbw : 2 ≤ bimaModulationOrder (fun _ : Fin L ↦ m) := by
    rw [bimaModulationOrder_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact hm.trans (Nat.le_self_pow (NeZero.ne L) m)
  simpa [jainFairness_const hlog] using
    tendsto_jainFairnessBER_of_tendsto_zero (M := fun _ : Fin L ↦ m)
      (fun i ↦ tendsto_bimaAvgBER_sco_zero hMbw i (hσ i)) (fun _ ↦ hm)

/-! ### High-SNR BIMA Fairness Limits for Ergodic Capacity (Remark 5) -/

private lemma tendsto_integral_logb_one_add_mul_div_logb {μγ : Measure ℝ}
    [IsProbabilityMeasure μγ] (hsupp : μγ (Set.Iio 0) = 0) (hzero : μγ {0} = 0)
    (hint : Integrable id μγ) :
    Tendsto (fun ρ : ℝ ↦ (∫ γ : ℝ, Real.logb 2 (1 + ρ * γ) ∂μγ) / Real.logb 2 ρ)
      atTop (𝓝 1) := by
  have hint1 : Integrable (fun γ : ℝ ↦ Real.logb 2 (1 + γ)) μγ :=
    integrable_logb_one_add_of_integrable_id hsupp hint
  have hint_mul : ∀ ρ : ℝ, 0 ≤ ρ → Integrable (fun γ : ℝ ↦ Real.logb 2 (1 + ρ * γ)) μγ := by
    intro ρ hρ
    have hmeas : Measurable (fun γ : ℝ ↦ Real.logb 2 (1 + ρ * γ)) := by
      change Measurable fun γ : ℝ ↦ Real.log (1 + ρ * γ) / Real.log 2; fun_prop
    refine (hint.const_mul (ρ / Real.log 2)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_nonneg_of_Iio_zero' hsupp] with γ hγ
    rw [Real.norm_of_nonneg (Real.logb_nonneg one_lt_two (by linarith [mul_nonneg hρ hγ]))]
    exact (logb_one_add_le_div' (mul_nonneg hρ hγ)).trans_eq (by simp [id_eq]; ring)
  rw [Metric.tendsto_nhds]; intro ε hε
  let S : ℕ → Set ℝ := fun n ↦ Set.Ici (1 / ((n : ℝ) + 1))
  have hS_mono : Monotone S := fun m n hmn ↦ Set.Ici_subset_Ici.mpr (by
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1))
  have hS_union : (⋃ n : ℕ, S n) = Set.Ioi (0 : ℝ) := by
    ext γ; simp only [Set.mem_iUnion, S, Set.mem_Ici, Set.mem_Ioi]
    refine ⟨fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (by positivity) hn, fun hγ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / γ)
    refine ⟨n, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hγ).mp hn
    nlinarith
  have hIoi_one : μγ.real (Set.Ioi (0 : ℝ)) = 1 := by
    have hcompl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi 0 := Set.compl_Iic
    have hIic0 : μγ (Set.Iic (0 : ℝ)) = 0 := by
      rw [← Set.Iio_union_right]
      exact measure_union_null hsupp hzero
    rw [← hcompl, probReal_compl_eq_one_sub measurableSet_Iic, measureReal_def, hIic0]
    simp
  have hlim_meas : Tendsto (fun n : ℕ ↦ μγ.real (S n)) atTop (𝓝 1) := by
    rw [← hIoi_one, ← hS_union]
    simp_rw [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top μγ _)).comp
      (MeasureTheory.tendsto_measure_iUnion_atTop hS_mono)
  have hmin_pos : 0 < min (1 / 2) (ε / 2) := lt_min (by norm_num) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp hlim_meas).1 (1 - min (1 / 2) (ε / 2)) (by linarith))
  let δ : ℝ := 1 / ((N : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hmN : 1 - min (1 / 2) (ε / 2) < μγ.real (S N) := hN N le_rfl
  have hmN_pos : 0 < μγ.real (S N) := by linarith [min_le_left (1 / 2 : ℝ) (ε / 2)]
  have hmN_le1 : μγ.real (S N) ≤ 1 := by
    rw [measureReal_def, ← probReal_univ (μ := μγ), measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top μγ _) (measure_mono (Set.subset_univ _))
  let C : ℝ := ∫ γ : ℝ, Real.logb 2 (1 + γ) ∂μγ
  have hlim_ub : Tendsto (fun ρ : ℝ ↦ C / Real.logb 2 ρ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.atTop_div_const (Real.log_pos one_lt_two))
  have hlim_lb : Tendsto (fun ρ : ℝ ↦ Real.logb 2 δ / Real.logb 2 ρ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.atTop_div_const (Real.log_pos one_lt_two))
  filter_upwards [eventually_gt_atTop (max 1 (1 / δ)),
    (tendsto_order.mp hlim_ub).2 ε hε,
    (tendsto_order.mp hlim_lb).1 (-(ε / 2)) (by linarith)] with ρ hρ h_ub h_lb
  have hρ1 : 1 < ρ := lt_of_le_of_lt (le_max_left 1 (1 / δ)) hρ
  have hρδ : 1 / δ < ρ := lt_of_le_of_lt (le_max_right 1 (1 / δ)) hρ
  have hlogρ : 0 < Real.logb 2 ρ := Real.logb_pos one_lt_two hρ1
  have hub_int : ∫ γ : ℝ, Real.logb 2 (1 + ρ * γ) ∂μγ ≤ Real.logb 2 ρ + C := by
    have hconst : ∫ _ : ℝ, Real.logb 2 ρ ∂μγ = Real.logb 2 ρ := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← hconst, ← integral_add (integrable_const _) hint1]
    refine integral_mono_ae (hint_mul ρ (by linarith)) ((integrable_const _).add hint1) ?_
    filter_upwards [ae_nonneg_of_Iio_zero' hsupp] with γ hγ
    rw [← Real.logb_mul (by linarith) (by linarith)]
    exact Real.logb_le_logb_of_le one_lt_two (by nlinarith) (by nlinarith)
  have hlb_int : μγ.real (S N) * (Real.logb 2 ρ + Real.logb 2 δ) ≤
      ∫ γ : ℝ, Real.logb 2 (1 + ρ * γ) ∂μγ := by
    have hnn : 0 ≤ᵐ[μγ] fun γ : ℝ ↦ Real.logb 2 (1 + ρ * γ) :=
      (ae_nonneg_of_Iio_zero' hsupp).mono fun γ hγ ↦
        Real.logb_nonneg one_lt_two (by linarith [mul_nonneg (by linarith : 0 ≤ ρ) hγ])
    calc μγ.real (S N) * (Real.logb 2 ρ + Real.logb 2 δ)
        = ∫ _ in S N, Real.logb 2 (ρ * δ) ∂μγ := by
          rw [setIntegral_const, smul_eq_mul, Real.logb_mul (by linarith) hδ_pos.ne']
      _ ≤ ∫ γ in S N, Real.logb 2 (1 + ρ * γ) ∂μγ := setIntegral_mono_on
          (integrableOn_const (measure_lt_top _ _).ne) (hint_mul ρ (by linarith)).integrableOn
          measurableSet_Ici fun γ hγ ↦ by
            have hγδ : δ ≤ γ := hγ
            have h1 : 1 < ρ * δ := by
              have hdiv := (div_lt_iff₀ hδ_pos).mp hρδ
              linarith
            exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by nlinarith)
      _ ≤ ∫ γ : ℝ, Real.logb 2 (1 + ρ * γ) ∂μγ :=
          setIntegral_le_integral (hint_mul ρ (by linarith)) hnn
  have hub_q : (∫ γ : ℝ, Real.logb 2 (1 + ρ * γ) ∂μγ) / Real.logb 2 ρ < 1 + ε := by
    rw [div_lt_iff₀ hlogρ]
    have h1 := (div_lt_iff₀ hlogρ).mp h_ub
    linarith
  have hlb_q : 1 - ε < (∫ γ : ℝ, Real.logb 2 (1 + ρ * γ) ∂μγ) / Real.logb 2 ρ := by
    rw [lt_div_iff₀ hlogρ]
    have h1 : -(ε / 2) * Real.logb 2 ρ < Real.logb 2 δ := by
      have := (lt_div_iff₀ hlogρ).mp h_lb; linarith
    have h2 : (1 - ε / 2) * Real.logb 2 ρ < μγ.real (S N) * Real.logb 2 ρ :=
      mul_lt_mul_of_pos_right (by linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]) hlogρ
    have h3 : -(ε / 2) * Real.logb 2 ρ < μγ.real (S N) * Real.logb 2 δ := by
      by_cases hδ1 : 0 ≤ Real.logb 2 δ
      · nlinarith
      · push Not at hδ1
        have : 1 * Real.logb 2 δ ≤ μγ.real (S N) * Real.logb 2 δ :=
          mul_le_mul_of_nonpos_right hmN_le1 hδ1.le
        linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- General high-SNR limits of BIMA's ergodic-capacity Jain and proportional fairness indices:
for any gain laws $\mu_{\gamma,i}$ on $[0, \infty)$ with $\mu_{\gamma,i}(\{0\}) = 0$ and finite
first moment, $\mathsf{JFI}_{\mathsf{EC}}^{\mathsf{BIMA}}(\rho) \to \mathsf{JFI}(\log_2 M_i)$ and
$\mathsf{PFI}_{\mathsf{EC}}^{\mathsf{BIMA}}(\rho) \to \mathsf{PFI}(\log_2 M_i)$ as
$\rho \to \infty$. -/
theorem tendsto_fairnessEC_bima {L : ℕ} [NeZero L] {M : Fin L → ℕ} (hM : ∀ j : Fin L, 2 ≤ M j)
    (μγ : Fin L → Measure ℝ) (hprob : ∀ i : Fin L, IsProbabilityMeasure (μγ i))
    (hsupp : ∀ i : Fin L, μγ i (Set.Iio 0) = 0) (hzero : ∀ i : Fin L, μγ i {0} = 0)
    (hint : ∀ i : Fin L, Integrable id (μγ i)) :
    Tendsto (fun ρ : ℝ ↦ jainFairness (fun i ↦ bimaErgodicCapacity M ρ (μγ i) i))
        atTop (𝓝 (jainFairness (fun i : Fin L ↦ Real.logb 2 (M i : ℝ)))) ∧
      Tendsto (fun ρ : ℝ ↦ propFairness (fun i ↦ bimaErgodicCapacity M ρ (μγ i) i))
        atTop (𝓝 (propFairness (fun i : Fin L ↦ Real.logb 2 (M i : ℝ)))) := by
  have hL : 0 < L := NeZero.pos L
  have hMbw_pos : 0 < Real.logb 2 (bimaModulationOrder M : ℝ) := by
    have hMbw : 2 ≤ bimaModulationOrder M := by
      rw [bimaModulationOrder_apply, ← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ 0)]
      exact (hM 0).trans (Nat.le_mul_of_pos_right _ (Finset.prod_pos fun j _ ↦ by
        have := hM j; omega))
    exact Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < bimaModulationOrder M))
  let w : Fin L → ℝ := fun i ↦ Real.logb 2 (M i : ℝ) / Real.logb 2 (bimaModulationOrder M : ℝ)
  have hw_pos : ∀ i : Fin L, 0 < w i := fun i ↦ div_pos
    (Real.logb_pos one_lt_two (by exact_mod_cast (by have := hM i; omega : 1 < M i))) hMbw_pos
  have hquot : ∀ i : Fin L,
      Tendsto (fun ρ : ℝ ↦ bimaErgodicCapacity M ρ (μγ i) i / Real.logb 2 ρ) atTop (𝓝 (w i)) := by
    intro i
    have heq : (fun ρ : ℝ ↦ bimaErgodicCapacity M ρ (μγ i) i / Real.logb 2 ρ) =
        (fun ρ : ℝ ↦ w i * ((∫ γ : ℝ, Real.logb 2 (1 + ρ * γ) ∂μγ i) / Real.logb 2 ρ)) := by
      ext ρ
      change (∫ γ : ℝ, w i * Real.logb 2 (1 + ρ * γ) ∂μγ i) / Real.logb 2 ρ = _
      rw [integral_const_mul]; ring
    rw [heq]
    have _ := hprob i
    simpa using (tendsto_const_nhds (x := w i)).mul
      (tendsto_integral_logb_one_add_mul_div_logb (hsupp i) (hzero i) (hint i))
  have hw_sq_ne : ∑ i : Fin L, w i ^ 2 ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hw_pos i)) Finset.univ_nonempty)
  have hw_sum_ne : Finset.univ.sup' Finset.univ_nonempty w +
      Finset.univ.inf' Finset.univ_nonempty w ≠ 0 := by
    have h1 : 0 < Finset.univ.sup' Finset.univ_nonempty w :=
      lt_of_lt_of_le (hw_pos 0) (Finset.le_sup' w (Finset.mem_univ 0))
    have h2 : 0 ≤ Finset.univ.inf' Finset.univ_nonempty w :=
      Finset.le_inf' _ _ fun i _ ↦ (hw_pos i).le
    linarith
  have hlog_sq_ne : ∑ i : Fin L, Real.logb 2 (M i : ℝ) ^ 2 ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (Real.logb_pos one_lt_two
      (by exact_mod_cast (by have := hM i; omega : 1 < M i)))) Finset.univ_nonempty)
  have hj_eq : jainFairness w = jainFairness (fun i : Fin L ↦ Real.logb 2 (M i : ℝ)) := by
    dsimp [w]; simp_rw [div_eq_mul_inv, mul_comm _ (Real.logb 2 (bimaModulationOrder M : ℝ))⁻¹]
    exact jainFairness_scale (fun i : Fin L ↦ Real.logb 2 (M i : ℝ)) hlog_sq_ne
      (inv_ne_zero hMbw_pos.ne')
  have hp_eq : propFairness w = propFairness (fun i : Fin L ↦ Real.logb 2 (M i : ℝ)) := by
    dsimp [w]; simp_rw [div_eq_mul_inv, mul_comm _ (Real.logb 2 (bimaModulationOrder M : ℝ))⁻¹]
    exact propFairness_scale (fun i : Fin L ↦ Real.logb 2 (M i : ℝ)) (inv_pos.mpr hMbw_pos)
  refine ⟨?_, ?_⟩
  · have hev : (fun ρ : ℝ ↦
        jainFairness (fun i ↦ bimaErgodicCapacity M ρ (μγ i) i / Real.logb 2 ρ)) =ᶠ[atTop]
        (fun ρ : ℝ ↦ jainFairness (fun i ↦ bimaErgodicCapacity M ρ (μγ i) i)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ),
        (hquot 0).eventually (eventually_gt_nhds (hw_pos 0))] with ρ hρ hq0
      have hlogρ_pos : 0 < Real.logb 2 ρ := Real.logb_pos one_lt_two hρ
      have hlogρ : (Real.logb 2 ρ)⁻¹ ≠ 0 := inv_ne_zero hlogρ_pos.ne'
      have hcap0_pos : 0 < bimaErgodicCapacity M ρ (μγ 0) 0 :=
        (div_pos_iff_of_pos_right hlogρ_pos).mp hq0
      have hcap_sq_ne : ∑ i : Fin L, bimaErgodicCapacity M ρ (μγ i) i ^ 2 ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos hcap0_pos)
          (Finset.single_le_sum (f := fun i : Fin L ↦ bimaErgodicCapacity M ρ (μγ i) i ^ 2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin L))))
      simp_rw [div_eq_mul_inv, mul_comm _ (Real.logb 2 ρ)⁻¹]
      exact jainFairness_scale (fun i ↦ bimaErgodicCapacity M ρ (μγ i) i) hcap_sq_ne hlogρ
    exact Tendsto.congr' hev (hj_eq ▸ tendsto_jainFairness_of_tendsto hquot hw_sq_ne hL)
  · have hev : (fun ρ : ℝ ↦
        propFairness (fun i ↦ bimaErgodicCapacity M ρ (μγ i) i / Real.logb 2 ρ)) =ᶠ[atTop]
        (fun ρ : ℝ ↦ propFairness (fun i ↦ bimaErgodicCapacity M ρ (μγ i) i)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with ρ hρ
      have hlogρ : 0 < (Real.logb 2 ρ)⁻¹ := inv_pos.mpr (Real.logb_pos one_lt_two hρ)
      simp_rw [div_eq_mul_inv, mul_comm _ (Real.logb 2 ρ)⁻¹]
      exact propFairness_scale (fun i ↦ bimaErgodicCapacity M ρ (μγ i) i) hlogρ
    exact Tendsto.congr' hev (hp_eq ▸ tendsto_propFairness_of_tendsto hquot hw_sum_ne)

/-- Under ICO with uniform modulation order $M_i = m \ge 2$ and $\sigma^2 > 0$, both BIMA's
ergodic-capacity Jain fairness index and proportional fairness index converge to $1$ as
$\rho \to \infty$ (Remark 5). -/
theorem tendsto_fairnessEC_bima_ico_one {L m : ℕ} [NeZero L] (hm : 2 ≤ m) {σSq : ℝ}
    (hσ : 0 < σSq) :
    Tendsto (fun ρ : ℝ ↦
        jainFairness (fun i ↦ bimaErgodicCapacity (fun _ : Fin L ↦ m) ρ (icoGainMeasure L σSq i) i))
        atTop (𝓝 1) ∧
      Tendsto (fun ρ : ℝ ↦
        propFairness (fun i ↦ bimaErgodicCapacity (fun _ : Fin L ↦ m) ρ (icoGainMeasure L σSq i) i))
        atTop (𝓝 1) := by
  have hlog : Real.logb 2 (m : ℝ) ≠ 0 :=
    (Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < m))).ne'
  have h := tendsto_fairnessEC_bima (M := fun _ : Fin L ↦ m) (fun _ ↦ hm)
    (icoGainMeasure L σSq) (icoGainMeasure_isProbability' L hσ)
    (icoGainMeasure_Iio_zero' L hσ) (icoGainMeasure_zero' L hσ)
    (integrable_id_icoGainMeasure' L hσ)
  have hp_const : propFairness (fun _ : Fin L ↦ Real.logb 2 (m : ℝ)) = 1 := by
    change 1 - (Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin L ↦ Real.logb 2 (m : ℝ)) -
        Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin L ↦ Real.logb 2 (m : ℝ))) /
      (Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin L ↦ Real.logb 2 (m : ℝ)) +
        Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin L ↦ Real.logb 2 (m : ℝ))) = 1
    simp
  simpa [jainFairness_const hlog, hp_const] using h

/-- Under SCO with uniform modulation order $M_i = m \ge 2$ and $\sigma_i^2 > 0$, both BIMA's
ergodic-capacity Jain fairness index and proportional fairness index converge to $1$ as
$\rho \to \infty$ (Remark 5). -/
theorem tendsto_fairnessEC_bima_sco_one {L m : ℕ} [NeZero L] (hm : 2 ≤ m) {σSq : Fin L → ℝ}
    (hσ : ∀ i : Fin L, 0 < σSq i) :
    Tendsto (fun ρ : ℝ ↦
        jainFairness (fun i ↦ bimaErgodicCapacity (fun _ : Fin L ↦ m) ρ (scoGainMeasure σSq i) i))
        atTop (𝓝 1) ∧
      Tendsto (fun ρ : ℝ ↦
        propFairness (fun i ↦ bimaErgodicCapacity (fun _ : Fin L ↦ m) ρ (scoGainMeasure σSq i) i))
        atTop (𝓝 1) := by
  have hlog : Real.logb 2 (m : ℝ) ≠ 0 :=
    (Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < m))).ne'
  have h := tendsto_fairnessEC_bima (M := fun _ : Fin L ↦ m) (fun _ ↦ hm)
    (scoGainMeasure σSq) (fun i ↦ scoGainMeasure_isProbability' i (hσ i))
    (scoGainMeasure_Iio_zero' (σSq := σSq)) (scoGainMeasure_zero' σSq)
    (fun i ↦ integrable_id_scoGainMeasure' i (hσ i))
  have hp_const : propFairness (fun _ : Fin L ↦ Real.logb 2 (m : ℝ)) = 1 := by
    change 1 - (Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin L ↦ Real.logb 2 (m : ℝ)) -
        Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin L ↦ Real.logb 2 (m : ℝ))) /
      (Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin L ↦ Real.logb 2 (m : ℝ)) +
        Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin L ↦ Real.logb 2 (m : ℝ))) = 1
    simp
  simpa [jainFairness_const hlog, hp_const] using h

/-! ### Conventional NOMA Asymptotic Unfairness (Remark 5) -/

/-- Under conventional NOMA with $L \ge 2$ devices, $\alpha_j \ge 0$, $\alpha_0 > 0$,
$\delta_j \ge 0$, and perfect SIC on the first user ($\sum_{j > 0} \alpha_j \delta_j = 0$), the
ergodic-capacity proportional fairness index converges to $0 \ne 1$ and Jain's fairness index
converges to $1 / L < 1$ as $\rho \to \infty$. -/
theorem tendsto_fairnessEC_conv_unfair {L : ℕ} [NeZero L] (hL : 2 ≤ L) {α δ : Fin L → ℝ}
    (hα : ∀ j : Fin L, 0 ≤ α j) (hδ : ∀ j : Fin L, 0 ≤ δ j)
    (hα0 : 0 < α ⟨0, by omega⟩)
    (hδ0 : ∑ j ∈ Finset.Ioi (⟨0, by omega⟩ : Fin L), α j * δ j = 0)
    (μγ : Fin L → Measure ℝ) (hprob : ∀ i : Fin L, IsProbabilityMeasure (μγ i))
    (hsupp : ∀ i : Fin L, μγ i (Set.Iio 0) = 0) (hzero : ∀ i : Fin L, μγ i {0} = 0)
    (hIci0 : 0 < (μγ ⟨0, by omega⟩).real (Set.Ici 1))
    (hint0 : Integrable id (μγ ⟨0, by omega⟩)) :
    let C : ℝ → Fin L → ℝ := fun ρ i ↦ convErgodicCapacity ρ α δ (μγ i) i
    Tendsto (fun ρ : ℝ ↦ propFairness (C ρ)) atTop (𝓝 0) ∧
      Tendsto (fun ρ : ℝ ↦ jainFairness (C ρ)) atTop (𝓝 (1 / (L : ℝ))) ∧
      (1 / (L : ℝ) < 1) := by
  intro C
  have hL0 : 0 < L := by omega
  have _ := hprob ⟨0, hL0⟩
  have hC0_top : Tendsto (fun ρ : ℝ ↦ C ρ ⟨0, hL0⟩) atTop atTop :=
    tendsto_convErgodicCapacity_first_perfectSIC hL0 hα0 hδ0 (μγ ⟨0, hL0⟩)
      (hsupp ⟨0, hL0⟩) hIci0 hint0
  have hCi_lim : ∀ (i : Fin L), 1 ≤ i.1 →
      Tendsto (fun ρ : ℝ ↦ C ρ i) atTop (𝓝 (Real.logb 2
        (1 + α i / (∑ j ∈ Finset.Ioi i, α j * δ j + ∑ p ∈ Finset.Iio i, α p)))) :=
    fun i hi ↦ have _ := hprob i; tendsto_convErgodicCapacity_of_non_first hα hδ (μγ i)
      (hsupp i) (hzero i) hi hα0
  have hC_nn : ∀ {ρ : ℝ}, 0 ≤ ρ → ∀ i : Fin L, 0 ≤ C ρ i := fun {ρ} hρ i ↦ by
    have _ := hprob i
    change 0 ≤ ∫ γ : ℝ, convAchievableRate ρ α γ δ i ∂μγ i
    refine integral_nonneg_of_ae ((ae_nonneg_of_Iio_zero' (hsupp i)).mono fun γ hγ ↦ ?_)
    change 0 ≤ Real.logb 2 (1 + ρ * α i * γ /
      (ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j + ρ * γ * ∑ p ∈ Finset.Iio i, α p + 1))
    have h1 := Finset.sum_nonneg fun j (_ : j ∈ Finset.Ioi i) ↦ mul_nonneg (hα j) (hδ j)
    have h2 := Finset.sum_nonneg fun p (_ : p ∈ Finset.Iio i) ↦ hα p
    have hden : 0 < ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j +
        ρ * γ * ∑ p ∈ Finset.Iio i, α p + 1 := by positivity
    exact Real.logb_nonneg one_lt_two
      (by linarith [div_nonneg (mul_nonneg (mul_nonneg hρ (hα i)) hγ) hden.le])
  have hsup_top : Tendsto (fun ρ : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty (C ρ)) atTop atTop :=
    tendsto_atTop_mono (fun ρ ↦ Finset.le_sup' (C ρ) (Finset.mem_univ ⟨0, hL0⟩)) hC0_top
  let c₁ : ℝ := Real.logb 2 (1 + α ⟨1, by omega⟩ /
    (∑ j ∈ Finset.Ioi (⟨1, by omega⟩ : Fin L), α j * δ j +
      ∑ p ∈ Finset.Iio (⟨1, by omega⟩ : Fin L), α p))
  have hC1_lim : Tendsto (fun ρ : ℝ ↦ C ρ ⟨1, by omega⟩) atTop (𝓝 c₁) :=
    hCi_lim ⟨1, by omega⟩ le_rfl
  have hratio_zero : Tendsto (fun ρ : ℝ ↦
      Finset.univ.inf' Finset.univ_nonempty (C ρ) / Finset.univ.sup' Finset.univ_nonempty (C ρ))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
      (hC1_lim.div_atTop hsup_top) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ),
        hsup_top.eventually (eventually_gt_atTop (0 : ℝ))] with ρ hρ hsup_pos
      exact div_nonneg (Finset.le_inf' _ _ fun i _ ↦ hC_nn hρ i) hsup_pos.le
    · filter_upwards [hsup_top.eventually (eventually_gt_atTop (0 : ℝ))] with ρ hsup_pos
      exact div_le_div_of_nonneg_right (Finset.inf'_le (C ρ) (Finset.mem_univ ⟨1, by omega⟩))
        hsup_pos.le
  have hpfi : Tendsto (fun ρ : ℝ ↦ propFairness (C ρ)) atTop (𝓝 0) :=
    propFairness_tendsto_zero_of_ratio_tendsto_zero
      (hsup_top.eventually (eventually_ne_atTop 0)) hratio_zero
  let e₀ : Fin L → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
  have hquot_lim : ∀ i : Fin L,
      Tendsto (fun ρ : ℝ ↦ C ρ i / C ρ ⟨0, hL0⟩) atTop (𝓝 (e₀ i)) := by
    intro i
    by_cases hi0 : i.1 = 0
    · have hieq : i = ⟨0, hL0⟩ := Fin.ext hi0
      rw [hieq]; dsimp [e₀]
      refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
      filter_upwards [hC0_top.eventually (eventually_ne_atTop 0)] with ρ hne
      exact (div_self hne).symm
    · dsimp [e₀]; split_ifs
      exact (hCi_lim i (by omega)).div_atTop hC0_top
  have he₀_sq : ∑ i : Fin L, e₀ i ^ 2 = 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hL0⟩)]
    have h0 : e₀ ⟨0, hL0⟩ ^ 2 = 1 := by simp [e₀]
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, hL0⟩ : Fin L), e₀ i ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      dsimp [e₀]; split_ifs <;> simp_all
    linarith
  have he₀_sum : ∑ i : Fin L, e₀ i = 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hL0⟩)]
    have h0 : e₀ ⟨0, hL0⟩ = 1 := by simp [e₀]
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, hL0⟩ : Fin L), e₀ i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      dsimp [e₀]; split_ifs <;> simp_all
    linarith
  have hj_e₀ : jainFairness e₀ = 1 / (L : ℝ) := by
    change (∑ i : Fin L, e₀ i) ^ 2 / ((L : ℝ) * ∑ i : Fin L, e₀ i ^ 2) = 1 / (L : ℝ)
    rw [he₀_sum, he₀_sq]; ring
  have hjfi : Tendsto (fun ρ : ℝ ↦ jainFairness (C ρ)) atTop (𝓝 (1 / (L : ℝ))) := by
    have hev : (fun ρ : ℝ ↦ jainFairness (fun i ↦ C ρ i / C ρ ⟨0, by omega⟩)) =ᶠ[atTop]
        (fun ρ : ℝ ↦ jainFairness (C ρ)) := by
      filter_upwards [hC0_top.eventually (eventually_gt_atTop (0 : ℝ))] with ρ hpos
      have hC_sq_ne : ∑ i : Fin L, C ρ i ^ 2 ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos hpos)
          (Finset.single_le_sum (f := fun i : Fin L ↦ C ρ i ^ 2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, by omega⟩ : Fin L))))
      simp_rw [div_eq_mul_inv, mul_comm _ (C ρ ⟨0, by omega⟩)⁻¹]
      exact jainFairness_scale (C ρ) hC_sq_ne (inv_ne_zero hpos.ne')
    exact Tendsto.congr' hev (hj_e₀ ▸ tendsto_jainFairness_of_tendsto hquot_lim
      (by rw [he₀_sq]; exact one_ne_zero) (by omega))
  have hlt1 : 1 / (L : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < L)
  exact ⟨hpfi, hjfi, hlt1⟩

end Papers.arxiv_2304_05599
