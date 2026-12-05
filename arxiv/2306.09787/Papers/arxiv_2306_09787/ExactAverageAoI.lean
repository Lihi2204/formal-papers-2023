module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard H. Yang, Nikolaos Pappas, Tony Q. S.
   Quek, Martin Haenggi, "Analysis of the Age of Information in Age-Threshold Slotted ALOHA",
   arXiv:2306.09787 (v1), https://arxiv.org/abs/2306.09787. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09787.AverageAoI
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact Marked-PPP Network Average AoI and Discrepancy Analysis

Formalizes the exact marked homogeneous Poisson point process (PPP) Theorem 2 network average AoI
(`exactTSAAverageAoI`), its `m = -1` negative-binomial series expansion from Appendix C Eq. (45),
its strict Jensen discrepancy with the mean-field expression Eq. (20) (`tsaAverageAoI`), Special
Cases 1–5 for the exact formula (including the Special Case 2 aggressive-updating counterexample
and Special Case 4 optimal update-rate existence), and the concrete Section IV marked-PPP
non-vacuity witness for Howard H. Yang, Nikolaos Pappas, Tony Q. S. Quek, and Martin Haenggi,
*Analysis of the Age of Information in Age-Threshold Slotted ALOHA*, `arXiv:2306.09787v1`, using
only standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_09787

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Exact Marked-PPP Theorem 2 and `m = -1` Moment Series -/

/-- Exact marked-PPP network average AoI (repaired Theorem 2 without the mean-field substitution
`\mathbb{E}[a(s)^k] \approx \varphi^k` in Eq. 20). -/
def exactTSAAverageAoI (lam r α θ ρ A η : ℝ) (F : Measure ℝ) : ℝ :=
  (A + 1) / 2 * (1 - unconditionedActiveProb A η F / η) +
    Real.exp (θ * r ^ α / ρ +
      lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) *
        exactNegMomentFactor A η (pathLossRatio α) F) / η

/-- Unfolding identity for `exactTSAAverageAoI`. -/
theorem exactTSAAverageAoI_def (lam r α θ ρ A η : ℝ) (F : Measure ℝ) :
    exactTSAAverageAoI lam r α θ ρ A η F =
      (A + 1) / 2 * (1 - unconditionedActiveProb A η F / η) +
        Real.exp (θ * r ^ α / ρ +
          lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) *
            exactNegMomentFactor A η (pathLossRatio α) F) / η := by rfl

private lemma measurable_conditionalActiveProb' (A η : ℝ) :
    Measurable (conditionalActiveProb A η) := by
  rw [show conditionalActiveProb A η = fun s ↦ η / (1 + A * η * s) from
    funext (conditionalActiveProb_def A η)]
  exact measurable_const.div (measurable_const.add (measurable_const.mul measurable_id))

private lemma integrable_conditionalActiveProb_pow' {A η : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η)
    {F : Measure ℝ} [IsProbabilityMeasure F] (hF : ∀ᵐ s ∂F, 0 ≤ s) (k : ℕ) :
    Integrable (fun s ↦ (conditionalActiveProb A η s) ^ k) F := by
  refine Integrable.of_bound
    ((measurable_conditionalActiveProb' A η).pow_const k).aestronglyMeasurable (η ^ k) ?_
  filter_upwards [hF] with s hs
  have h0 := conditionalActiveProb_nonneg hA hη hs
  rw [Real.norm_of_nonneg (pow_nonneg h0 k)]
  exact pow_le_pow_left₀ h0 (conditionalActiveProb_le_eta hA hη hs) k

private lemma unconditionedActiveProb_bounds {A η c : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ c) :
    0 ≤ unconditionedActiveProb A η F ∧ unconditionedActiveProb A η F ≤ c := by
  have hF_nn : ∀ᵐ s ∂F, 0 ≤ s := hFc.mono fun _ h ↦ h.1
  have hint : Integrable (conditionalActiveProb A η) F := by
    simpa only [pow_one] using integrable_conditionalActiveProb_pow' hA hη hF_nn 1
  exact ⟨by rw [unconditionedActiveProb_def]
            exact integral_nonneg_of_ae (hF_nn.mono fun _ hs ↦
              conditionalActiveProb_nonneg hA hη hs),
    by simpa [unconditionedActiveProb_def, probReal_univ] using
         integral_mono_ae hint (integrable_const c) (hFc.mono fun _ h ↦ h.2)⟩

private lemma multichoose_pos_of_pos {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < Ring.multichoose r n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h := Ring.choose_smul_choose (r + (k : ℝ)) (k := 1) (n := k + 1) (Nat.succ_pos k)
    rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.add_sub_cancel,
      Nat.cast_one] at h
    have h1 : Ring.multichoose r (k + 1) = Ring.choose (r + (k : ℝ)) (k + 1) := by
      rw [Ring.multichoose_eq]; congr 1; push_cast; ring
    rw [← h1, ← Ring.multichoose_eq] at h
    exact (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))).mp
      (by rw [h]; positivity)

private lemma choose_neg_one_mul_choose_sub_one (δ : ℝ) (n : ℕ) :
    Ring.choose (-1 : ℝ) (n + 1) * Ring.choose (δ - 1) n = -Ring.multichoose (1 - δ) n := by
  have hneg : ∀ r : ℝ, Ring.choose (-r) n = (-1 : ℝ) ^ n * Ring.multichoose r n := fun r ↦ by
    simp [Ring.choose_neg', Units.smul_def]
  rw [ringChoose_neg_one_real (n + 1), show δ - 1 = -(1 - δ) by ring, hneg (1 - δ)]
  have hpow : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n = -1 := by
    rw [pow_succ (-1 : ℝ) n]
    have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linarith
  calc
    (-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ n * Ring.multichoose (1 - δ) n)
      = ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n) * Ring.multichoose (1 - δ) n := by ring
    _ = -Ring.multichoose (1 - δ) n := by rw [hpow]; ring

private lemma hasSum_multichoose_mul_pow_succ (δ : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ Ring.multichoose (1 - δ) n * x ^ (n + 1)) (x / (1 - x) ^ (1 - δ)) := by
  have h := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := 1 - δ) hx).mul_left x
  rw [show x * (1 / (1 - x) ^ (1 - δ)) = x / (1 - x) ^ (1 - δ) by ring] at h
  exact h.congr_fun fun n ↦ by rw [pow_succ]; ring

private lemma summable_multichoose_mul_activeProbMoment {α A η c : ℝ}
    (hα : 2 < α) (hA : 0 ≤ A) (hη : 0 ≤ η) (hc1 : c < 1)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ c) :
    Summable (fun n : ℕ ↦ Ring.multichoose (1 - pathLossRatio α) n *
      activeProbMoment A η F (n + 1)) := by
  set δ := pathLossRatio α
  have h1δ : 0 < 1 - δ := sub_pos.mpr (pathLossRatio_lt_one hα)
  have hF_nn : ∀ᵐ s ∂F, 0 ≤ s := hFc.mono fun _ h ↦ h.1
  have hc0 : 0 ≤ c := by
    obtain ⟨s, hs0, hsc⟩ := hFc.exists
    exact (conditionalActiveProb_nonneg hA hη hs0).trans hsc
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (multichoose_pos_of_pos h1δ n).le
    (activeProbMoment_nonneg hA hη hF_nn _)) (fun n ↦ ?_)
    (hasSum_multichoose_mul_pow_succ δ (by rwa [abs_of_nonneg hc0])).summable
  have hle : activeProbMoment A η F (n + 1) ≤ c ^ (n + 1) := by
    rw [activeProbMoment_def]
    simpa [probReal_univ] using integral_mono_ae
      (integrable_conditionalActiveProb_pow' hA hη hF_nn (n + 1)) (integrable_const (c ^ (n + 1)))
      (hFc.mono fun _ ⟨hs0, hsc⟩ ↦
        pow_le_pow_left₀ (conditionalActiveProb_nonneg hA hη hs0) hsc _)
  exact mul_le_mul_of_nonneg_left hle (multichoose_pos_of_pos h1δ n).le

/-- Exact `m = -1` multichoose series expansion of `exactNegMomentFactor`. -/
theorem exactNegMomentFactor_eq_tsum_multichoose {α A η c : ℝ}
    (hα : 2 < α) (hA : 0 ≤ A) (hη : 0 ≤ η) (hc1 : c < 1)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ c) :
    exactNegMomentFactor A η (pathLossRatio α) F =
      ∑' n : ℕ, Ring.multichoose (1 - pathLossRatio α) n * activeProbMoment A η F (n + 1) := by
  set δ := pathLossRatio α
  have h1δ : 0 < 1 - δ := sub_pos.mpr (pathLossRatio_lt_one hα)
  have hF_nn : ∀ᵐ s ∂F, 0 ≤ s := hFc.mono fun _ h ↦ h.1
  have hc0 : 0 ≤ c := by
    obtain ⟨s, hs0, hsc⟩ := hFc.exists
    exact (conditionalActiveProb_nonneg hA hη hs0).trans hsc
  let f : ℕ → ℝ → ℝ := fun n s ↦
    Ring.multichoose (1 - δ) n * (conditionalActiveProb A η s) ^ (n + 1)
  have hf_int : ∀ n : ℕ, Integrable (f n) F := fun n ↦
    (integrable_conditionalActiveProb_pow' hA hη hF_nn (n + 1)).const_mul _
  have hnorm_sum : Summable (fun n : ℕ ↦ ∫ s, ‖f n s‖ ∂F) := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hasSum_multichoose_mul_pow_succ δ (by rwa [abs_of_nonneg hc0])).summable
    have hle_ae : ∀ᵐ s ∂F, ‖f n s‖ ≤ Ring.multichoose (1 - δ) n * c ^ (n + 1) := by
      filter_upwards [hFc] with s ⟨hs0, hsc⟩
      have ha0 := conditionalActiveProb_nonneg hA hη hs0
      have hm0 := (multichoose_pos_of_pos h1δ n).le
      rw [Real.norm_of_nonneg (mul_nonneg hm0 (pow_nonneg ha0 _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 hsc _) hm0
    simpa [probReal_univ] using integral_mono_ae (hf_int n).norm (integrable_const _) hle_ae
  have hae_eq :
      (fun s ↦ conditionalActiveProb A η s / (1 - conditionalActiveProb A η s) ^ (1 - δ)) =ᵐ[F]
        fun s ↦ ∑' n : ℕ, f n s := by
    filter_upwards [hFc] with s ⟨hs0, hsc⟩
    have ha_abs : |conditionalActiveProb A η s| < 1 := by
      rw [abs_of_nonneg (conditionalActiveProb_nonneg hA hη hs0)]; exact hsc.trans_lt hc1
    exact (hasSum_multichoose_mul_pow_succ δ ha_abs).tsum_eq.symm
  rw [exactNegMomentFactor_def, integral_congr_ae hae_eq,
    ← integral_tsum_of_summable_integral_norm hf_int hnorm_sum]
  exact tsum_congr fun n ↦ by rw [integral_const_mul, activeProbMoment_def]

/-- Exact `m = -1` binomial moment series from Appendix C Eq. (45). -/
theorem tsum_neg_one_choose_mul_activeProbMoment_eq_neg_exactNegMomentFactor {α A η c : ℝ}
    (hα : 2 < α) (hA : 0 ≤ A) (hη : 0 ≤ η) (hc1 : c < 1)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ c) :
    (∑' n : ℕ, Ring.choose (-1 : ℝ) (n + 1) * Ring.choose (pathLossRatio α - 1) n *
        activeProbMoment A η F (n + 1)) =
      -exactNegMomentFactor A η (pathLossRatio α) F := by
  rw [exactNegMomentFactor_eq_tsum_multichoose hα hA hη hc1 F hFc, ← tsum_neg]
  exact tsum_congr fun n ↦ by rw [choose_neg_one_mul_choose_sub_one, neg_mul]

/-- Exact marked-PPP **Theorem 2** network average AoI identity (without requiring fixed-point
self-consistency `HasLaw Z F P`). -/
theorem theorem2_markedPPP_networkAverageAoI
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η c : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη0 : 0 < η) (hη1 : η ≤ 1) (hc1 : c < 1)
    (hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ c)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F)) :
    let Z : Ω → ℝ := fun ω ↦ markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)
    networkAverageAoI P (fun ω ↦ conditionalAverageAoI A η (Z ω)) =
      (A + 1) / 2 * (1 - (∫ ω, conditionalActiveProb A η (Z ω) ∂P) / η) +
        Real.exp (θ * r ^ α / ρ +
          lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) *
            exactNegMomentFactor A η (pathLossRatio α) F) / η := by
  intro Z
  let _ := hM.isProbabilityMeasure
  have hZ_pos : ∀ᵐ ω ∂P, 0 < Z ω :=
    ae_pos_markedPPPServiceRate hr hα hθ hA hη0.le hη1 (hFc.mono fun _ h ↦ h.1) hM
  have hZ_meas : Measurable Z :=
    (measurable_markedPPPServiceRate θ r α ρ (measurable_conditionalActiveProb' A η)).comp
      hM.measurable
  have hint_act : Integrable (fun ω ↦ conditionalActiveProb A η (Z ω)) P := by
    refine Integrable.of_bound
      ((measurable_conditionalActiveProb' A η).comp hZ_meas).aestronglyMeasurable η
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnn := markedPPPServiceRate_nonneg θ r α ρ (conditionalActiveProb A η) (M ω)
    rw [Real.norm_of_nonneg (conditionalActiveProb_nonneg hA hη0.le hnn)]
    exact conditionalActiveProb_le_eta hA hη0.le hnn
  have hint_inv := integrable_inv_markedPPPServiceRate (ρ := ρ) hlam hr hα hθ hA hη0.le hc1 hFc hM
  have hae : (fun ω ↦ conditionalAverageAoI A η (Z ω)) =ᵐ[P]
      fun ω ↦ (A + 1) / 2 * (1 - (1 / η) * conditionalActiveProb A η (Z ω)) +
        (1 / η) * (Z ω)⁻¹ := by
    filter_upwards [hZ_pos] with ω hω
    have hden : 1 + A * η * Z ω ≠ 0 := by positivity
    rw [conditionalAverageAoI_eq_partial_fraction hη0.ne' hω.ne' hden, conditionalActiveProb_def]
    field_simp [hη0.ne', hω.ne', hden]
  have hint1 : Integrable (fun ω ↦ 1 - (1 / η) * conditionalActiveProb A η (Z ω)) P :=
    (integrable_const 1).sub (hint_act.const_mul (1 / η))
  rw [networkAverageAoI_def, integral_congr_ae hae,
    integral_add (hint1.const_mul ((A + 1) / 2)) (hint_inv.const_mul (1 / η)),
    integral_const_mul, integral_const_mul,
    integral_sub (integrable_const 1) (hint_act.const_mul (1 / η)),
    integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
    integral_inv_markedPPPServiceRate hlam hr hα hθ hA hη0.le hc1 hFc hM]
  ring

/-- Self-consistent marked-PPP **Theorem 2**: when `HasLaw Z F P`, the network average AoI equals
`exactTSAAverageAoI lam r α θ ρ A η F`. -/
theorem theorem2_markedPPP_exactTSAAverageAoI
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η c : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη0 : 0 < η) (hη1 : η ≤ 1) (hc1 : c < 1)
    (hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ c)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F))
    (hLaw : HasLaw (fun ω ↦ markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)) F P) :
    networkAverageAoI P
        (fun ω ↦ conditionalAverageAoI A η
          (markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω))) =
      exactTSAAverageAoI lam r α θ ρ A η F := by
  rw [theorem2_markedPPP_networkAverageAoI hlam hr hα hθ hA hη0 hη1 hc1 hFc hM,
    exactTSAAverageAoI_def, unconditionedActiveProb_def, ← hLaw.map_eq,
    integral_map hLaw.aemeasurable (measurable_conditionalActiveProb' A η).aestronglyMeasurable]

/-- Specialization of `theorem2_markedPPP_exactTSAAverageAoI` to `\eta \in (0, 1)`. -/
theorem theorem2_markedPPP_exactTSAAverageAoI_of_eta_lt_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 ≤ lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη0 : 0 < η) (hη1 : η < 1)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F))
    (hLaw : HasLaw (fun ω ↦ markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)) F P) :
    networkAverageAoI P
        (fun ω ↦ conditionalAverageAoI A η
          (markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω))) =
      exactTSAAverageAoI lam r α θ ρ A η F := by
  have hF_nn : ∀ᵐ s ∂F, 0 ≤ s := by
    rw [← hLaw.map_eq]
    exact (ae_map_iff hLaw.aemeasurable measurableSet_Ici).mpr
      (Filter.Eventually.of_forall fun ω ↦ markedPPPServiceRate_nonneg _ _ _ _ _ _)
  exact theorem2_markedPPP_exactTSAAverageAoI hlam hr hα hθ hA hη0 hη1.le hη1
    (hF_nn.mono fun _ hs ↦ ⟨hs, conditionalActiveProb_le_eta hA hη0.le hs⟩) hM hLaw

/-! ### 2. Jensen Inequality and Strict Discrepancy with Mean-Field Eq. (20) -/

private lemma pow_ge_tangent_nonneg {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) :
    ∀ n : ℕ, m ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * m ^ n * (x - m) ≤ x ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep :
        x ^ (k + 2) - m ^ (k + 2) - ((k + 2 : ℕ) : ℝ) * m ^ (k + 1) * (x - m) =
          x * (x ^ (k + 1) - m ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * m ^ k * (x - m)) +
            ((k + 1 : ℕ) : ℝ) * m ^ k * (x - m) ^ 2 := by push_cast; ring
    have h1 : 0 ≤ x ^ (k + 1) - m ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * m ^ k * (x - m) := by linarith
    have h2 : 0 ≤ ((k + 1 : ℕ) : ℝ) * m ^ k * (x - m) ^ 2 := by positivity
    linarith [mul_nonneg hx h1]

/-- Moment Jensen inequality `\varphi^k \le \mathbb{E}[a(s)^k]` for all `k \ge 1`. -/
theorem activeProbMoment_pow_le {A η : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η)
    (F : Measure ℝ) [IsProbabilityMeasure F] (hF_nn : ∀ᵐ s ∂F, 0 ≤ s) {k : ℕ} (hk : 1 ≤ k) :
    (unconditionedActiveProb A η F) ^ k ≤ activeProbMoment A η F k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  set m := unconditionedActiveProb A η F
  have hm0 : 0 ≤ m := by
    simp only [m, unconditionedActiveProb_def]
    exact integral_nonneg_of_ae (hF_nn.mono fun _ hs ↦ conditionalActiveProb_nonneg hA hη hs)
  have hint1 : Integrable (conditionalActiveProb A η) F := by
    simpa only [pow_one] using integrable_conditionalActiveProb_pow' hA hη hF_nn 1
  have hint_mul : Integrable (fun s ↦ ((n + 1 : ℕ) : ℝ) * m ^ n *
      (conditionalActiveProb A η s - m)) F := (hint1.sub (integrable_const m)).const_mul _
  have hint_tan : Integrable (fun s ↦ m ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * m ^ n *
      (conditionalActiveProb A η s - m)) F := (integrable_const _).add hint_mul
  have hmono := integral_mono_ae hint_tan (integrable_conditionalActiveProb_pow' hA hη hF_nn (n +
    1))
    (hF_nn.mono fun s hs ↦ pow_ge_tangent_nonneg (conditionalActiveProb_nonneg hA hη hs) hm0 n)
  have hleft : ∫ s, (m ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * m ^ n *
      (conditionalActiveProb A η s - m)) ∂F = m ^ (n + 1) := by
    rw [integral_add (integrable_const (m ^ (n + 1))) hint_mul,
      integral_const, integral_const_mul, integral_sub hint1 (integrable_const m),
      integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul]
    simp only [m, unconditionedActiveProb_def, sub_self, mul_zero, add_zero]
  rw [hleft, ← activeProbMoment_def] at hmono
  exact hmono

/-- Variance identity `\mathbb{E}[a(s)^2] - \varphi^2 = \int (a(s) - \varphi)^2 \, dF(s)`. -/
theorem activeProbMoment_two_sub_sq {A η : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η)
    (F : Measure ℝ) [IsProbabilityMeasure F] (hF_nn : ∀ᵐ s ∂F, 0 ≤ s) :
    activeProbMoment A η F 2 - (unconditionedActiveProb A η F) ^ 2 =
      ∫ s, (conditionalActiveProb A η s - unconditionedActiveProb A η F) ^ 2 ∂F := by
  set φ := unconditionedActiveProb A η F
  have hint1 : Integrable (conditionalActiveProb A η) F := by
    simpa only [pow_one] using integrable_conditionalActiveProb_pow' hA hη hF_nn 1
  have hint2 := integrable_conditionalActiveProb_pow' hA hη hF_nn 2
  have hint_sub : Integrable
      (fun s ↦ (conditionalActiveProb A η s) ^ 2 - (2 * φ) * conditionalActiveProb A η s) F :=
    hint2.sub (hint1.const_mul (2 * φ))
  have hexp : (fun s ↦ (conditionalActiveProb A η s - φ) ^ 2) =
      fun s ↦ (conditionalActiveProb A η s) ^ 2 - (2 * φ) * conditionalActiveProb A η s + φ ^ 2 :=
    funext fun _ ↦ by ring
  rw [hexp, integral_add hint_sub (integrable_const (φ ^ 2)),
    integral_sub hint2 (hint1.const_mul (2 * φ)), integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul, ← activeProbMoment_def, ← unconditionedActiveProb_def]
  ring

/-- Jensen lower bound on `exactNegMomentFactor`. -/
theorem exactNegMomentFactor_ge_mean_field {α A η c : ℝ}
    (hα : 2 < α) (hA : 0 ≤ A) (hη : 0 ≤ η) (hc1 : c < 1)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ c) :
    unconditionedActiveProb A η F / (1 - unconditionedActiveProb A η F) ^ (1 - pathLossRatio α) ≤
      exactNegMomentFactor A η (pathLossRatio α) F := by
  set δ := pathLossRatio α
  have h1δ : 0 < 1 - δ := sub_pos.mpr (pathLossRatio_lt_one hα)
  obtain ⟨hφ0, hφc⟩ := unconditionedActiveProb_bounds hA hη F hFc
  have hsum_mf := hasSum_multichoose_mul_pow_succ δ
    (by rw [abs_of_nonneg hφ0]; exact hφc.trans_lt hc1)
  rw [exactNegMomentFactor_eq_tsum_multichoose hα hA hη hc1 F hFc, ← hsum_mf.tsum_eq]
  exact hsum_mf.summable.tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left
      (activeProbMoment_pow_le hA hη F (hFc.mono fun _ h ↦ h.1) (Nat.succ_pos n))
      (multichoose_pos_of_pos h1δ n).le)
    (summable_multichoose_mul_activeProbMoment hα hA hη hc1 F hFc)

/-- Strict Jensen inequality for `exactNegMomentFactor` whenever `conditionalActiveProb A η` is not
`F`-almost surely constant. -/
theorem exactNegMomentFactor_gt_mean_field_of_not_ae_eq_const {α A η c : ℝ}
    (hα : 2 < α) (hA : 0 ≤ A) (hη : 0 ≤ η) (hc1 : c < 1)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ c)
    (hnot_const : ¬ ∃ m : ℝ, conditionalActiveProb A η =ᵐ[F] fun _ ↦ m) :
    unconditionedActiveProb A η F / (1 - unconditionedActiveProb A η F) ^ (1 - pathLossRatio α) <
      exactNegMomentFactor A η (pathLossRatio α) F := by
  set δ := pathLossRatio α
  set φ := unconditionedActiveProb A η F
  have h1δ : 0 < 1 - δ := sub_pos.mpr (pathLossRatio_lt_one hα)
  have hF_nn : ∀ᵐ s ∂F, 0 ≤ s := hFc.mono fun _ h ↦ h.1
  obtain ⟨hφ0, hφc⟩ := unconditionedActiveProb_bounds hA hη F hFc
  have hsum_mf := hasSum_multichoose_mul_pow_succ δ
    (by rw [abs_of_nonneg hφ0]; exact hφc.trans_lt hc1)
  have hvar_pos : 0 < ∫ s, (conditionalActiveProb A η s - φ) ^ 2 ∂F := by
    have hint1 : Integrable (conditionalActiveProb A η) F := by
      simpa only [pow_one] using integrable_conditionalActiveProb_pow' hA hη hF_nn 1
    have hint_sq : Integrable (fun s ↦ (conditionalActiveProb A η s - φ) ^ 2) F := by
      rw [show (fun s ↦ (conditionalActiveProb A η s - φ) ^ 2) = fun s ↦
        (conditionalActiveProb A η s) ^ 2 - (2 * φ) * conditionalActiveProb A η s + φ ^ 2 from
        funext fun _ ↦ by ring]
      exact ((integrable_conditionalActiveProb_pow' hA hη hF_nn 2).sub
        (hint1.const_mul (2 * φ))).add (integrable_const (φ ^ 2))
    refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun hzero ↦ hnot_const ⟨φ, ?_⟩
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hzero.symm]
      with s hs
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  have hlt2 : φ ^ 2 < activeProbMoment A η F 2 := by
    linarith [activeProbMoment_two_sub_sq hA hη F hF_nn]
  rw [exactNegMomentFactor_eq_tsum_multichoose hα hA hη hc1 F hFc, ← hsum_mf.tsum_eq]
  exact (summable_multichoose_mul_activeProbMoment hα hA hη hc1 F hFc).tsum_lt_tsum_of_nonneg
    (i := 1) (fun n ↦ mul_nonneg (multichoose_pos_of_pos h1δ n).le (pow_nonneg hφ0 _))
    (fun n ↦ mul_le_mul_of_nonneg_left (activeProbMoment_pow_le hA hη F hF_nn (Nat.succ_pos n))
      (multichoose_pos_of_pos h1δ n).le)
    (mul_lt_mul_of_pos_left hlt2 (multichoose_pos_of_pos h1δ 1))

/-- Mean-field Theorem 2 (`tsaAverageAoI`) is a universal lower bound for the exact marked-PPP
network average AoI (`exactTSAAverageAoI`). -/
theorem tsaAverageAoI_le_exactTSAAverageAoI {lam r α θ ρ A η c : ℝ}
    (hlam : 0 ≤ lam) (hα : 2 < α) (hθ : 0 ≤ θ)
    (hA : 0 ≤ A) (hη0 : 0 < η) (hc1 : c < 1)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ c) :
    tsaAverageAoI lam r α θ ρ A η (unconditionedActiveProb A η F) ≤
      exactTSAAverageAoI lam r α θ ρ A η F := by
  set δ := pathLossRatio α
  have hω := omegaDelta_pos (pathLossRatio_pos (by linarith : 0 < α)) (pathLossRatio_lt_one hα)
  have hθp : 0 ≤ θ ^ δ := Real.rpow_nonneg hθ δ
  have hK : 0 ≤ lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ := by positivity
  have hfac := exactNegMomentFactor_ge_mean_field hα hA hη0.le hc1 F hFc
  rw [tsaAverageAoI_def, exactTSAAverageAoI_def]
  gcongr
  linarith [mul_le_mul_of_nonneg_left hfac hK,
    show lam * Real.pi * r ^ 2 * θ ^ δ * unconditionedActiveProb A η F * omegaDelta δ /
        (1 - unconditionedActiveProb A η F) ^ (1 - δ) =
      lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ *
        (unconditionedActiveProb A η F / (1 - unconditionedActiveProb A η F) ^ (1 - δ)) by ring]

/-- Strict discrepancy `tsaAverageAoI < exactTSAAverageAoI` whenever `conditionalActiveProb A η`
is not `F`-almost surely constant and `\lambda, r, \theta > 0`. -/
theorem tsaAverageAoI_lt_exactTSAAverageAoI_of_not_ae_eq_const {lam r α θ ρ A η c : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hη0 : 0 < η) (hc1 : c < 1)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ c)
    (hnot_const : ¬ ∃ m : ℝ, conditionalActiveProb A η =ᵐ[F] fun _ ↦ m) :
    tsaAverageAoI lam r α θ ρ A η (unconditionedActiveProb A η F) <
      exactTSAAverageAoI lam r α θ ρ A η F := by
  set δ := pathLossRatio α
  have hω := omegaDelta_pos (pathLossRatio_pos (by linarith : 0 < α)) (pathLossRatio_lt_one hα)
  have hθp : 0 < θ ^ δ := Real.rpow_pos_of_pos hθ δ
  have hK : 0 < lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ := by positivity
  have hfac :=
    exactNegMomentFactor_gt_mean_field_of_not_ae_eq_const hα hA hη0.le hc1 F hFc hnot_const
  rw [tsaAverageAoI_def, exactTSAAverageAoI_def]
  have harg : θ * r ^ α / ρ +
      lam * Real.pi * r ^ 2 * θ ^ δ * unconditionedActiveProb A η F * omegaDelta δ /
        (1 - unconditionedActiveProb A η F) ^ (1 - δ) <
      θ * r ^ α / ρ +
        lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ * exactNegMomentFactor A η δ F := by
    linarith [mul_lt_mul_of_pos_left hfac hK,
      show lam * Real.pi * r ^ 2 * θ ^ δ * unconditionedActiveProb A η F * omegaDelta δ /
          (1 - unconditionedActiveProb A η F) ^ (1 - δ) =
        lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ *
          (unconditionedActiveProb A η F / (1 - unconditionedActiveProb A η F) ^ (1 - δ)) by ring]
  linarith [div_lt_div_of_pos_right (Real.exp_lt_exp.mpr harg) hη0]

/-- Strict discrepancy for any self-consistent marked homogeneous PPP with positive threshold
`A > 0` and `\eta \in (0, 1)`. -/
theorem tsaAverageAoI_lt_exactTSAAverageAoI_of_markedPPP
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam r α θ ρ A η : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hlam : 0 < lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ) (hρ : 0 < ρ)
    (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1)
    (hM : IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F))
    (hLaw : HasLaw (fun ω ↦ markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)) F P) :
    tsaAverageAoI lam r α θ ρ A η (unconditionedActiveProb A η F) <
      exactTSAAverageAoI lam r α θ ρ A η F := by
  let Z : Ω → ℝ := fun ω ↦ markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)
  have hF_Icc : ∀ᵐ s ∂F, s ∈ Icc (0 : ℝ) 1 := by
    rw [← hLaw.map_eq]
    refine (ae_map_iff hLaw.aemeasurable measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun ω ↦ ⟨markedPPPServiceRate_nonneg _ _ _ _ _ _, ?_⟩)
    exact (markedPPPServiceRate_le_exp _ _ _ _ _ _).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ η :=
    hF_Icc.mono fun _ hs ↦ ⟨hs.1, conditionalActiveProb_le_eta hA.le hη0.le hs.1⟩
  have hnot_const : ¬ ∃ m : ℝ, conditionalActiveProb A η =ᵐ[F] fun _ ↦ m := by
    rintro ⟨m, hm⟩
    have hm_Z : ∀ᵐ ω ∂P, conditionalActiveProb A η (Z ω) = m :=
      (ae_map_iff hLaw.aemeasurable
        ((measurable_conditionalActiveProb' A η) (measurableSet_singleton m))).mp
        (hLaw.map_eq.symm ▸ hm)
    have hm_pos : 0 < m := by
      let _ := hM.isProbabilityMeasure
      obtain ⟨ω, hω⟩ := hm_Z.exists
      have hnn := markedPPPServiceRate_nonneg θ r α ρ (conditionalActiveProb A η) (M ω)
      rw [← hω, conditionalActiveProb_def]; positivity
    refine not_ae_eq_const_markedPPPServiceRate (ρ := ρ) hlam hr hα hθ hA.le hη0 hη1.le hF_Icc hM
      ⟨(η / m - 1) / (A * η), ?_⟩
    filter_upwards [hm_Z] with ω hω
    have hnn := markedPPPServiceRate_nonneg θ r α ρ (conditionalActiveProb A η) (M ω)
    have hden : 0 < 1 + A * η * Z ω := by positivity
    rw [conditionalActiveProb_def] at hω
    have hAη : A * η ≠ 0 := (mul_pos hA hη0).ne'
    have h1 : 1 + A * η * Z ω = η / m := by
      have := (div_eq_iff hden.ne').mp hω
      field_simp [hm_pos.ne']; linarith
    field_simp [hAη, hm_pos.ne']
    have h2 : A * η * Z ω = η / m - 1 := by linarith
    have h3 : (η / m - 1) * m = η - m := by field_simp [hm_pos.ne']
    nlinarith
  exact tsaAverageAoI_lt_exactTSAAverageAoI_of_not_ae_eq_const hlam hr hα hθ hA.le hη0 hη1 F hFc
    hnot_const

private lemma isProbabilityMeasure_half_dirac (a b : ℝ) :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
  constructor
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

private lemma ae_smul_dirac_iff {c : ℝ≥0∞} (hc : c ≠ 0) (a : ℝ) {p : ℝ → Prop} :
    (∀ᵐ s ∂(c • Measure.dirac a), p s) ↔ p a := by
  rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc, ← ae_iff, ae_dirac_eq,
    Filter.eventually_pure]

private lemma ae_half_dirac_iff {a b : ℝ} {p : ℝ → Prop} :
    (∀ᵐ s ∂((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b), p s) ↔
      p a ∧ p b := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
  rw [ae_add_measure_iff, ae_smul_dirac_iff hhalf, ae_smul_dirac_iff hhalf]

/-- Concrete 2-point witness establishing `tsaAverageAoI < exactTSAAverageAoI` and
`tsaAverageAoI ≠ exactTSAAverageAoI` on genuine network parameters. -/
theorem theorem2_tsaAverageAoI_ne_exactTSAAverageAoI_witness :
    let F : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 4) + (1 / 2 : ℝ≥0∞) • Measure.dirac (3 / 4)
    IsProbabilityMeasure F ∧ (∀ᵐ s ∂F, s ∈ Icc (0 : ℝ) 1) ∧
      tsaAverageAoI 1 1 4 1 1 1 (1 / 2) (unconditionedActiveProb 1 (1 / 2) F) <
        exactTSAAverageAoI 1 1 4 1 1 1 (1 / 2) F ∧
      tsaAverageAoI 1 1 4 1 1 1 (1 / 2) (unconditionedActiveProb 1 (1 / 2) F) ≠
        exactTSAAverageAoI 1 1 4 1 1 1 (1 / 2) F := by
  intro F
  have hprob : IsProbabilityMeasure F := isProbabilityMeasure_half_dirac (1 / 4) (3 / 4)
  have hIcc : ∀ᵐ s ∂F, s ∈ Icc (0 : ℝ) 1 :=
    ae_half_dirac_iff.mpr ⟨by constructor <;> norm_num, by constructor <;> norm_num⟩
  have hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb 1 (1 / 2) s ≤ 1 / 2 :=
    hIcc.mono fun _ hs ↦ ⟨hs.1, conditionalActiveProb_le_eta zero_le_one (by norm_num) hs.1⟩
  have hnot_const : ¬ ∃ m : ℝ, conditionalActiveProb 1 (1 / 2) =ᵐ[F] fun _ ↦ m := by
    rintro ⟨m, hm⟩
    obtain ⟨h1, h2⟩ := ae_half_dirac_iff.mp hm
    simp only [conditionalActiveProb_def] at h1 h2; linarith
  have hlt : tsaAverageAoI 1 1 4 1 1 1 (1 / 2) (unconditionedActiveProb 1 (1 / 2) F) <
      exactTSAAverageAoI 1 1 4 1 1 1 (1 / 2) F :=
    tsaAverageAoI_lt_exactTSAAverageAoI_of_not_ae_eq_const
      zero_lt_one zero_lt_one (by norm_num) zero_lt_one zero_le_one (by norm_num) (by norm_num)
      F hFc hnot_const
  exact ⟨hprob, hIcc, hlt, hlt.ne⟩

/-! ### 3. Special Cases 1–5 for the Exact Marked-PPP Average AoI -/

/-- **Special Case 1 (mean-field with `unconditionedActiveProb`)**: as `\eta \to 0^+`,
`tsaAverageAoI lam r α θ ρ A η (unconditionedActiveProb A η F) → +∞`. -/
theorem tendsto_tsaAverageAoI_unconditioned_nhdsGT_zero {lam r α θ ρ A : ℝ}
    (hlam : 0 ≤ lam) (hr : 0 ≤ r) (hα : 2 < α) (hθ : 0 ≤ θ) (hρ : 0 < ρ) (hA : 0 ≤ A)
    (F : Measure ℝ) [IsProbabilityMeasure F] (hF_nn : ∀ᵐ s ∂F, 0 ≤ s) :
    Tendsto (fun η : ℝ ↦ tsaAverageAoI lam r α θ ρ A η (unconditionedActiveProb A η F))
      (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' (𝓝[>] 0) (f₁ := fun η : ℝ ↦ 1 / η) ?_
    (by simpa only [one_div] using tendsto_inv_nhdsGT_zero)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η ⟨hη0, hη1⟩
  obtain ⟨hφ0, hφη⟩ := unconditionedActiveProb_bounds hA hη0.le F
    (hF_nn.mono fun _ hs ↦ ⟨hs, conditionalActiveProb_le_eta hA hη0.le hs⟩)
  have hfirst : 0 ≤ (A + 1) / 2 * (1 - unconditionedActiveProb A η F / η) :=
    mul_nonneg (by positivity) (by linarith [(div_le_one hη0).mpr hφη])
  have hexp_arg : 0 ≤ θ * r ^ α / ρ +
      lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * unconditionedActiveProb A η F *
        omegaDelta (pathLossRatio α) /
        (1 - unconditionedActiveProb A η F) ^ (1 - pathLossRatio α) := by
    have hrp : 0 ≤ r ^ α := Real.rpow_nonneg hr α
    have hθp : 0 ≤ θ ^ (pathLossRatio α) := Real.rpow_nonneg hθ _
    have hω := omegaDelta_pos (pathLossRatio_pos (by linarith : 0 < α)) (pathLossRatio_lt_one hα)
    have h1φ : 0 < (1 - unconditionedActiveProb A η F) ^ (1 - pathLossRatio α) :=
      Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hsecond := div_le_div_of_nonneg_right (Real.one_le_exp hexp_arg) hη0.le
  rw [tsaAverageAoI_def]; linarith

/-- **Special Case 1 (exact marked-PPP)**: as `\eta \to 0^+`, `exactTSAAverageAoI → +∞`. -/
theorem tendsto_exactTSAAverageAoI_nhdsGT_zero {lam r α θ ρ A : ℝ}
    (hlam : 0 ≤ lam) (hr : 0 ≤ r) (hα : 2 < α) (hθ : 0 ≤ θ) (hρ : 0 < ρ) (hA : 0 ≤ A)
    (F : Measure ℝ) [IsProbabilityMeasure F] (hF_nn : ∀ᵐ s ∂F, 0 ≤ s) :
    Tendsto (fun η : ℝ ↦ exactTSAAverageAoI lam r α θ ρ A η F) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_
    (tendsto_tsaAverageAoI_unconditioned_nhdsGT_zero hlam hr hα hθ hρ hA F hF_nn)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η ⟨hη0, hη1⟩
  exact tsaAverageAoI_le_exactTSAAverageAoI hlam hα hθ hA hη0 hη1 F
    (hF_nn.mono fun _ hs ↦ ⟨hs, conditionalActiveProb_le_eta hA hη0.le hs⟩)

/-- **Special Case 2 Counterexample for Exact Marked-PPP Average AoI**: on the concrete `[0, 1]`
probability measure `F = (1/2)\delta_1 + (1/2)\delta_{10^{-4}}` with `A = 1, lam = 1, r = 1,
α = 4, θ = 1, ρ = 1, η = 1`, the mean-field upper bound of Eq. (26) is strictly violated by
`exactTSAAverageAoI`. -/
theorem aggressive_updating_exactTSAAverageAoI_gt_bound :
    let F : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 10000)
    IsProbabilityMeasure F ∧ (∀ᵐ u ∂F, u ∈ Icc (0 : ℝ) 1) ∧ 0 < ∫ u, u ∂F ∧
      (1 : ℝ) / 2 + Real.exp (1 * (1 : ℝ) ^ (4 : ℝ) / 1 +
        1 * Real.pi * 1 ^ 2 * 1 ^ (pathLossRatio 4) * omegaDelta (pathLossRatio 4) /
          ((∫ u, u ∂F) / 2) ^ (1 - pathLossRatio 4)) <
        exactTSAAverageAoI 1 1 4 1 1 1 1 F := by
  intro F
  have hprob : IsProbabilityMeasure F := isProbabilityMeasure_half_dirac 1 (1 / 10000)
  have hIcc : ∀ᵐ u ∂F, u ∈ Icc (0 : ℝ) 1 :=
    ae_half_dirac_iff.mpr ⟨by constructor <;> norm_num, by constructor <;> norm_num⟩
  have hint_half : ∀ g : ℝ → ℝ, ∫ u, g u ∂F = (1 / 2) * g 1 + (1 / 2) * g (1 / 10000) := by
    intro g
    have hsmul : ∀ x : ℝ, Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac x) := fun x ↦
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    rw [show F = (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 10000)
      from rfl, integral_add_measure (hsmul 1) (hsmul (1 / 10000)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp
  have hPs : ∫ u, u ∂F = 10001 / 20000 := by rw [hint_half]; norm_num
  have hδ : pathLossRatio 4 = 1 / 2 := by rw [pathLossRatio_def]; norm_num
  have hω : omegaDelta (1 / 2) = Real.pi / 2 := by
    rw [omegaDelta_def, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, div_one]
  set K : ℝ := Real.pi * (Real.pi / 2)
  have hK_ge : 2 ≤ K := by have hpi := Real.two_le_pi; simp only [K]; nlinarith
  have hPs_rpow : (1 / 2 : ℝ) < ((∫ u, u ∂F) / 2) ^ (1 / 2 : ℝ) := by
    rw [hPs, ← Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdiv_lt : K / ((∫ u, u ∂F) / 2) ^ (1 / 2 : ℝ) < 2 * K := by
    have h1 : 1 / ((∫ u, u ∂F) / 2) ^ (1 / 2 : ℝ) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith [mul_lt_mul_of_pos_left h1 (by linarith : 0 < K),
      show K * (1 / ((∫ u, u ∂F) / 2) ^ (1 / 2 : ℝ)) =
        K / ((∫ u, u ∂F) / 2) ^ (1 / 2 : ℝ) by ring]
  have hfac_gt : 3 < exactNegMomentFactor 1 1 (1 / 2) F := by
    rw [exactNegMomentFactor_def, hint_half]
    have h1_nn : 0 ≤ conditionalActiveProb 1 1 1 /
        (1 - conditionalActiveProb 1 1 1) ^ (1 - (1 / 2 : ℝ)) := by
      rw [conditionalActiveProb_def]
      have : 0 < (1 - (1 : ℝ) / (1 + 1 * 1 * 1)) ^ (1 - (1 / 2 : ℝ)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      positivity
    have ha_val : conditionalActiveProb 1 1 (1 / 10000) = 10000 / 10001 := by
      rw [conditionalActiveProb_def]; norm_num
    have hsqrt_lt : ((1 : ℝ) / 10001) ^ (1 / 2 : ℝ) < 1 / 100 := by
      rw [← Real.sqrt_eq_rpow, show (1 / 100 : ℝ) = Real.sqrt (1 / 10000) by
        rw [show (1 / 10000 : ℝ) = (1 / 100) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hterm2 : 6 < conditionalActiveProb 1 1 (1 / 10000) /
        (1 - conditionalActiveProb 1 1 (1 / 10000)) ^ (1 - (1 / 2 : ℝ)) := by
      rw [ha_val, show (1 : ℝ) - 10000 / 10001 = 1 / 10001 by norm_num,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      nlinarith
    linarith
  have hφ_le1 : unconditionedActiveProb 1 1 F ≤ 1 := by
    rw [unconditionedActiveProb_def, hint_half, conditionalActiveProb_def,
      conditionalActiveProb_def]
    norm_num
  refine ⟨hprob, hIcc, by rw [hPs]; norm_num, ?_⟩
  rw [exactTSAAverageAoI_def, hδ, hω]
  simp only [Real.one_rpow, one_mul, mul_one, one_pow, div_one,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hfirst_nn : 0 ≤ (1 + 1 : ℝ) / 2 * (1 - unconditionedActiveProb 1 1 F) := by linarith
  have hexp_bound : 1 / 2 + Real.exp (1 + 2 * K) < Real.exp (1 + 3 * K) := by
    have hadd : Real.exp (1 + 3 * K) = Real.exp (1 + 2 * K) * Real.exp K := by
      rw [← Real.exp_add]; congr 1; ring
    have hexpK : 1 + K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
    have hexp12K : 1 < Real.exp (1 + 2 * K) := Real.one_lt_exp_iff.mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hexpK (Real.exp_pos (1 + 2 * K)).le]
  have hlt_left := Real.exp_lt_exp.mpr (by linarith :
    1 + K / ((∫ u, u ∂F) / 2) ^ (1 / 2 : ℝ) < 1 + 2 * K)
  have hlt_right := Real.exp_lt_exp.mpr (by nlinarith :
    1 + 3 * K < 1 + K * exactNegMomentFactor 1 1 (1 / 2) F)
  linarith [show Real.pi * (Real.pi / 2) = K from rfl]

/-- **Special Case 3 (exact sparse-deployment identity)**: at `\lambda = 0` with point-mass
service rate `F = \delta_{\exp(-\theta r^\alpha / \rho)}`, `exactTSAAverageAoI` reduces identically
to `sparseAverageAoI` (Eq. 29). -/
theorem exactTSAAverageAoI_zero_density_eq_sparseAverageAoI (r α θ ρ A : ℝ) {η : ℝ}
    (hη : η ≠ 0) (hden : 1 + A * η * Real.exp (-(θ * r ^ α / ρ)) ≠ 0) :
    exactTSAAverageAoI 0 r α θ ρ A η (Measure.dirac (Real.exp (-(θ * r ^ α / ρ)))) =
      sparseAverageAoI r α θ ρ A η := by
  have hφ : unconditionedActiveProb A η (Measure.dirac (Real.exp (-(θ * r ^ α / ρ)))) =
      conditionalActiveProb A η (Real.exp (-(θ * r ^ α / ρ))) := by
    rw [unconditionedActiveProb_def, integral_dirac]
  rw [exactTSAAverageAoI_def, hφ,
    ← tsaAverageAoI_zero_density_eq_sparseAverageAoI r α θ ρ A hη hden, tsaAverageAoI_def]
  simp

private lemma exactNegMomentFactor_le_div {α A η : ℝ} (hα : 2 < α) (hA : 0 ≤ A)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF_nn : ∀ᵐ s ∂F, 0 ≤ s) :
    0 ≤ exactNegMomentFactor A η (pathLossRatio α) F ∧
      exactNegMomentFactor A η (pathLossRatio α) F ≤
        unconditionedActiveProb A η F / (1 - η) ^ (1 - pathLossRatio α) := by
  set δ := pathLossRatio α
  have h1δ : 0 < 1 - δ := sub_pos.mpr (pathLossRatio_lt_one hα)
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hrpow_pos : 0 < (1 - η) ^ (1 - δ) := Real.rpow_pos_of_pos h1η _
  have hint_a : Integrable (conditionalActiveProb A η) F := by
    simpa only [pow_one] using integrable_conditionalActiveProb_pow' hA hη0 hF_nn 1
  have hint_fac : Integrable
      (fun s ↦ conditionalActiveProb A η s / (1 - conditionalActiveProb A η s) ^ (1 - δ)) F := by
    refine Integrable.of_bound
      ((measurable_conditionalActiveProb' A η).div
        ((measurable_const.sub (measurable_conditionalActiveProb' A η)).pow_const
          (1 - δ))).aestronglyMeasurable (η / (1 - η) ^ (1 - δ)) ?_
    filter_upwards [hF_nn] with s hs
    have ha0 := conditionalActiveProb_nonneg hA hη0 hs
    have haη := conditionalActiveProb_le_eta hA hη0 hs
    have hden_le := Real.rpow_le_rpow h1η.le (by linarith : 1 - η ≤ 1 - conditionalActiveProb A η s)
      h1δ.le
    rw [Real.norm_of_nonneg (div_nonneg ha0 (hrpow_pos.le.trans hden_le))]
    exact (div_le_div_of_nonneg_left ha0 hrpow_pos hden_le).trans
      (div_le_div_of_nonneg_right haη hrpow_pos.le)
  exact ⟨by rw [exactNegMomentFactor_def]
            exact integral_nonneg_of_ae (hF_nn.mono fun s hs ↦
              div_nonneg (conditionalActiveProb_nonneg hA hη0 hs)
                (Real.rpow_nonneg (by linarith [conditionalActiveProb_le_eta hA hη0 hs]) _)),
    by rw [exactNegMomentFactor_def, unconditionedActiveProb_def, ← integral_div]
       exact integral_mono_ae hint_fac (hint_a.div_const _) (hF_nn.mono fun s hs ↦
         div_le_div_of_nonneg_left (conditionalActiveProb_nonneg hA hη0 hs) hrpow_pos
           (Real.rpow_le_rpow h1η.le
             (by linarith [conditionalActiveProb_le_eta hA hη0 hs]) h1δ.le))⟩

/-- **Special Case 3 (exact sparse-deployment limit `\lambda \to 0`)**. -/
theorem tendsto_exactTSAAverageAoI_nhds_zero_density {r α θ ρ A η : ℝ}
    (hα : 2 < α) (hA : 0 ≤ A) (hη0 : 0 < η) (hη1 : η < 1)
    (F : ℝ → Measure ℝ) [∀ lam, IsProbabilityMeasure (F lam)]
    (hF_nn : ∀ lam, ∀ᵐ s ∂F lam, 0 ≤ s)
    (hφ : Tendsto (fun lam : ℝ ↦ unconditionedActiveProb A η (F lam)) (𝓝 0)
      (𝓝 (conditionalActiveProb A η (Real.exp (-(θ * r ^ α / ρ)))))) :
    Tendsto (fun lam : ℝ ↦ exactTSAAverageAoI lam r α θ ρ A η (F lam)) (𝓝 0)
      (𝓝 (sparseAverageAoI r α θ ρ A η)) := by
  set δ := pathLossRatio α
  set C := Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ
  set B := |C| * (η / (1 - η) ^ (1 - δ))
  have hden : 1 + A * η * Real.exp (-(θ * r ^ α / ρ)) ≠ 0 := by positivity
  have habs : ∀ lam : ℝ, |lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ *
      exactNegMomentFactor A η δ (F lam)| ≤ |lam| * B := fun lam ↦ by
    have hfac := exactNegMomentFactor_le_div hα hA hη0.le hη1 (F lam) (hF_nn lam)
    have hφ_le := (unconditionedActiveProb_bounds hA hη0.le (F lam)
      ((hF_nn lam).mono fun _ hs ↦ ⟨hs, conditionalActiveProb_le_eta hA hη0.le hs⟩)).2
    have hfac_le := hfac.2.trans
      (div_le_div_of_nonneg_right hφ_le (Real.rpow_pos_of_pos (sub_pos.mpr hη1) _).le)
    rw [show lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ * exactNegMomentFactor A η δ (F lam) =
      lam * (C * exactNegMomentFactor A η δ (F lam)) by simp only [C]; ring,
      abs_mul, abs_mul, abs_of_nonneg hfac.1]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hfac_le (abs_nonneg C)) (abs_nonneg lam)
  have hterm_zero : Tendsto (fun lam : ℝ ↦ lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ *
      exactNegMomentFactor A η δ (F lam)) (𝓝 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using ((continuous_abs.continuousAt.tendsto (x := (0 : ℝ))).mul_const B).neg)
      (by simpa using (continuous_abs.continuousAt.tendsto (x := (0 : ℝ))).mul_const B)
      (fun lam ↦ neg_le_of_abs_le (habs lam)) (fun lam ↦ le_of_abs_le (habs lam))
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hφ.div_const η)).const_mul ((A + 1) / 2)
  have h2 : Tendsto (fun lam : ℝ ↦ Real.exp (θ * r ^ α / ρ +
      lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ * exactNegMomentFactor A η δ (F lam)) / η)
      (𝓝 0) (𝓝 (Real.exp (θ * r ^ α / ρ) / η)) := by
    have hadd : Tendsto (fun lam : ℝ ↦ θ * r ^ α / ρ +
        lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ * exactNegMomentFactor A η δ (F lam))
        (𝓝 0) (𝓝 (θ * r ^ α / ρ + 0)) := tendsto_const_nhds.add hterm_zero
    simpa only [Function.comp_def, add_zero] using
      (Real.continuous_exp.continuousAt.tendsto.comp hadd).div_const η
  have hsum := h1.add h2
  have hlim : (A + 1) / 2 * (1 - conditionalActiveProb A η (Real.exp (-(θ * r ^ α / ρ))) / η) +
      Real.exp (θ * r ^ α / ρ) / η = sparseAverageAoI r α θ ρ A η := by
    rw [← tsaAverageAoI_zero_density_eq_sparseAverageAoI r α θ ρ A hη0.ne' hden, tsaAverageAoI_def]
    simp
  rw [hlim] at hsum
  exact hsum.congr fun lam ↦ (exactTSAAverageAoI_def lam r α θ ρ A η (F lam)).symm

/-- **Special Case 4 (exact no-threshold identity)**: when `A = 0`, `exactTSAAverageAoI` agrees
identically with `noThresholdAverageAoI` (Eq. 31) for every probability measure `F`. -/
theorem exactTSAAverageAoI_zero_threshold (lam r α θ ρ : ℝ) {η : ℝ} (hη : η ≠ 0)
    (F : Measure ℝ) [IsProbabilityMeasure F] :
    exactTSAAverageAoI lam r α θ ρ 0 η F = noThresholdAverageAoI lam r α θ ρ η := by
  have hfac : exactNegMomentFactor 0 η (pathLossRatio α) F =
      η / (1 - η) ^ (1 - pathLossRatio α) := by
    simp [exactNegMomentFactor_def, probReal_univ]
  rw [exactTSAAverageAoI_def, noThresholdAverageAoI_def, unconditionedActiveProb_zero_threshold,
    hfac, div_self hη, sub_self, mul_zero, zero_add]
  congr 2; ring

/-- **Special Case 4 (existence of an optimal update rate `\eta^* \in (0, 1)`)**: when
`0 < lam`, `0 < r`, `2 < α`, and `0 < θ`, there exists `\eta \in (0, 1)` solving Eq. (32). -/
theorem exists_optimal_noThreshold_eta {lam r α θ : ℝ} (ρ : ℝ)
    (hlam : 0 < lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ) :
    ∃ η ∈ Ioo (0 : ℝ) 1,
      deriv (fun η' : ℝ ↦ noThresholdAverageAoI lam r α θ ρ η') η = 0 := by
  set δ := pathLossRatio α
  have hδ0 : 0 < δ := pathLossRatio_pos (by linarith)
  have hδ1 : δ < 1 := pathLossRatio_lt_one hα
  have hω : 0 < omegaDelta δ := omegaDelta_pos hδ0 hδ1
  have hθp : 0 < θ ^ δ := Real.rpow_pos_of_pos hθ δ
  set K := lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ
  have hK : 0 < K := by positivity
  let g : ℝ → ℝ := fun η ↦ K * η * (1 - δ * η) * (1 - η) ^ (δ - 2)
  have hg_top : Tendsto g (𝓝[<] 1) atTop := by
    have hsub : Tendsto (fun η : ℝ ↦ 1 - η) (𝓝[<] 1) (𝓝[>] 0) := by
      simpa using (continuous_sub_left (1 : ℝ)).continuousWithinAt.tendsto_nhdsWithin
        (s := Iio (1 : ℝ)) (t := Ioi (0 : ℝ)) (x := (1 : ℝ)) fun η hη ↦ sub_pos.2 hη
    have hpref : Tendsto (fun η : ℝ ↦ K * η * (1 - δ * η)) (𝓝[<] 1) (𝓝 (K * 1 * (1 - δ * 1))) :=
      ((continuous_const.mul continuous_id).mul
        (continuous_const.sub (continuous_const.mul continuous_id))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    exact Tendsto.pos_mul_atTop (by nlinarith) hpref
      ((tendsto_rpow_neg_nhdsGT_zero (by linarith : δ - 2 < 0)).comp hsub)
  have hev : ∀ᶠ η in 𝓝[<] (1 : ℝ), 0 < η ∧ η < 1 ∧ 1 < g η :=
    (Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one) (hg_top.eventually_gt_atTop 1)).mono
      fun _ ⟨⟨h0, h1⟩, hg1⟩ ↦ ⟨h0, h1, hg1⟩
  obtain ⟨b, hb0, hb1, hgb⟩ := hev.exists
  have hcont : ContinuousOn g (Icc 0 b) := fun x hx ↦
    ((show ContinuousAt (fun η ↦ K * η * (1 - δ * η)) x by fun_prop).mul
      ((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl (by dsimp; linarith [hx.2])))).continuousWithinAt
  obtain ⟨η, hη_mem, hη_eq⟩ := intermediate_value_Ioo hb0.le hcont
    (show (1 : ℝ) ∈ Ioo (g 0) (g b) from ⟨by simp [g], hgb⟩)
  refine ⟨η, ⟨hη_mem.1, hη_mem.2.trans hb1⟩,
    (deriv_noThresholdAverageAoI_eq_zero_iff lam r α θ ρ hη_mem.1 (hη_mem.2.trans hb1)).mpr ?_⟩
  simpa only [g, K, δ] using hη_eq

/-- **Special Case 5 (exact large-threshold asymptotics)**:
`exactTSAAverageAoI lam r α θ ρ A η (F A) / A → 1 / 2`. -/
theorem tendsto_exactTSAAverageAoI_div_threshold_atTop (lam r α θ ρ : ℝ) {η : ℝ}
    (hα : 2 < α) (hη0 : 0 < η) (hη1 : η < 1)
    (F : ℝ → Measure ℝ) [∀ A, IsProbabilityMeasure (F A)]
    (hF_nn : ∀ A, ∀ᵐ s ∂F A, 0 ≤ s)
    (hφ : Tendsto (fun A : ℝ ↦ unconditionedActiveProb A η (F A)) atTop (𝓝 0)) :
    Tendsto (fun A : ℝ ↦ exactTSAAverageAoI lam r α θ ρ A η (F A) / A) atTop (𝓝 (1 / 2)) := by
  set δ := pathLossRatio α
  have h1 : Tendsto (fun A : ℝ ↦ (1 + 1 / A) / 2 * (1 - unconditionedActiveProb A η (F A) / η))
      atTop (𝓝 (1 / 2)) := by
    have hA : Tendsto (fun A : ℝ ↦ (1 + 1 / A) / 2) atTop (𝓝 ((1 + 0) / 2)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).div_const 2
    simpa using hA.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hφ.div_const η))
  have hfac0 : Tendsto (fun A : ℝ ↦ exactNegMomentFactor A η δ (F A)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hφ.div_const ((1 - η) ^ (1 - δ))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
      exact (exactNegMomentFactor_le_div hα hA hη0.le hη1 (F A) (hF_nn A)).1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
      exact (exactNegMomentFactor_le_div hα hA hη0.le hη1 (F A) (hF_nn A)).2
  have h2 : Tendsto (fun A : ℝ ↦ (Real.exp (θ * r ^ α / ρ +
      lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ * exactNegMomentFactor A η δ (F A)) / η) / A)
      atTop (𝓝 0) := by
    have hnum : Tendsto (fun A : ℝ ↦ Real.exp (θ * r ^ α / ρ +
        lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ * exactNegMomentFactor A η δ (F A)) / η)
        atTop (𝓝 (Real.exp (θ * r ^ α / ρ + 0) / η)) := by
      refine (Real.continuous_exp.continuousAt.tendsto.comp ?_).div_const η
      simpa using tendsto_const_nhds.add
        (hfac0.const_mul (lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ))
    exact hnum.div_atTop tendsto_id
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with A hA
  rw [exactTSAAverageAoI_def]; field_simp [hA, hη0.ne']; ring

/-- **Special Case 5 (exact convergence to the fundamental lower bound `(A + 1) / 2`)**:
`exactTSAAverageAoI lam r α θ ρ A η (F A) / ((A + 1) / 2) → 1`. -/
theorem tendsto_exactTSAAverageAoI_div_lowerBound_atTop (lam r α θ ρ : ℝ) {η : ℝ}
    (hα : 2 < α) (hη0 : 0 < η) (hη1 : η < 1)
    (F : ℝ → Measure ℝ) [∀ A, IsProbabilityMeasure (F A)]
    (hF_nn : ∀ A, ∀ᵐ s ∂F A, 0 ≤ s)
    (hφ : Tendsto (fun A : ℝ ↦ unconditionedActiveProb A η (F A)) atTop (𝓝 0)) :
    Tendsto (fun A : ℝ ↦ exactTSAAverageAoI lam r α θ ρ A η (F A) / ((A + 1) / 2))
      atTop (𝓝 1) := by
  have h2 : Tendsto (fun A : ℝ ↦ A / ((A + 1) / 2)) atTop (𝓝 2) := by
    have hinv : Tendsto (fun A : ℝ ↦ 2 / (1 + 1 / A)) atTop (𝓝 (2 / (1 + 0))) :=
      tendsto_const_nhds.div
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
    rw [add_zero, div_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
    field_simp [hA.ne', (by linarith : A + 1 ≠ 0)]
  have hmul := (tendsto_exactTSAAverageAoI_div_threshold_atTop lam r α θ ρ hα hη0 hη1 F hF_nn
    hφ).mul h2
  rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num] at hmul
  exact hmul.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
                        exact div_mul_div_cancel₀ hA.ne')

/-- **Special Case 5 (mean-field specialization to `unconditionedActiveProb`)**:
`tsaAverageAoI lam r α θ ρ A η (unconditionedActiveProb A η (F A)) / A → 1 / 2`. -/
theorem tendsto_tsaAverageAoI_unconditioned_div_threshold_atTop (lam r α θ ρ : ℝ) {η : ℝ}
    (hη : η ≠ 0) (F : ℝ → Measure ℝ)
    (hφ : Tendsto (fun A : ℝ ↦ unconditionedActiveProb A η (F A)) atTop (𝓝 0)) :
    Tendsto (fun A : ℝ ↦ tsaAverageAoI lam r α θ ρ A η (unconditionedActiveProb A η (F A)) / A)
      atTop (𝓝 (1 / 2)) :=
  tendsto_tsaAverageAoI_div_threshold_atTop lam r α θ ρ hη
    (fun A ↦ unconditionedActiveProb A η (F A)) hφ

/-! ### 4. Section IV: Concrete Marked-PPP Non-Vacuity Witness -/

/-- Concrete Section IV marked-PPP non-vacuity witness (`r = 2.5, \lambda = 0.05, \alpha = 3.8,
\theta = 1, \rho = 10, \eta = 0.3, A = 5`, `F = (1/2)\delta_{1/4} + (1/2)\delta_{3/4}`). -/
theorem section4_markedPPP_nonvacuity :
    let r : ℝ := 5 / 2
    let lam : ℝ := 5 / 100
    let α : ℝ := 19 / 5
    let θ : ℝ := 1
    let ρ : ℝ := 10
    let η : ℝ := 3 / 10
    let A : ℝ := 5
    let F : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 4) + (1 / 2 : ℝ≥0∞) • Measure.dirac (3 / 4)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)),
      IsPoissonRandomMeasure P M ((ENNReal.ofReal lam • volume).prod F) ∧
      (A + 1) / 2 ≤ tsaAverageAoI lam r α θ ρ A η (unconditionedActiveProb A η F) ∧
      tsaAverageAoI lam r α θ ρ A η (unconditionedActiveProb A η F) <
        exactTSAAverageAoI lam r α θ ρ A η F ∧
      networkAverageAoI P
          (fun ω ↦ conditionalAverageAoI A η
            (markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω))) =
        (A + 1) / 2 *
          (1 - (∫ ω, conditionalActiveProb A η
            (markedPPPServiceRate θ r α ρ (conditionalActiveProb A η) (M ω)) ∂P) / η) +
          Real.exp (θ * r ^ α / ρ +
            lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) *
              exactNegMomentFactor A η (pathLossRatio α) F) / η := by
  intro r lam α θ ρ η A F
  have _ : IsProbabilityMeasure F := isProbabilityMeasure_half_dirac (1 / 4) (3 / 4)
  have hIcc : ∀ᵐ s ∂F, s ∈ Icc (0 : ℝ) 1 :=
    ae_half_dirac_iff.mpr ⟨by constructor <;> norm_num, by constructor <;> norm_num⟩
  have hFc : ∀ᵐ s ∂F, 0 ≤ s ∧ conditionalActiveProb A η s ≤ η :=
    hIcc.mono fun _ hs ↦ ⟨hs.1, conditionalActiveProb_le_eta (by norm_num) (by norm_num) hs.1⟩
  have hnot_const : ¬ ∃ m : ℝ, conditionalActiveProb A η =ᵐ[F] fun _ ↦ m := by
    rintro ⟨m, hm⟩
    obtain ⟨h1, h2⟩ := ae_half_dirac_iff.mp hm
    simp only [conditionalActiveProb_def, A, η] at h1 h2; linarith
  obtain ⟨Ω, _, P, _, M, hM⟩ := exists_markedPPP_witness lam F
  have hlb : (A + 1) / 2 ≤ tsaAverageAoI lam r α θ ρ A η (unconditionedActiveProb A η F) := by
    obtain ⟨hφ0, hφη⟩ := unconditionedActiveProb_bounds (by norm_num) (by norm_num) F hFc
    have hfirst : 0 ≤ (A + 1) / 2 * (1 - unconditionedActiveProb A η F / η) :=
      mul_nonneg (by norm_num) (by linarith [(div_le_one (by norm_num : (0 : ℝ) < η)).mpr hφη])
    have hexp_ge : 1 ≤ Real.exp (θ * r ^ α / ρ +
        lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * unconditionedActiveProb A η F *
          omegaDelta (pathLossRatio α) /
          (1 - unconditionedActiveProb A η F) ^ (1 - pathLossRatio α)) := by
      refine Real.one_le_exp ?_
      have hrp : 0 ≤ r ^ α := Real.rpow_nonneg (by norm_num) α
      have hθp : 0 ≤ θ ^ (pathLossRatio α) := Real.rpow_nonneg (by norm_num) _
      have hω := omegaDelta_pos (pathLossRatio_pos (by norm_num : 0 < α))
        (pathLossRatio_lt_one (by norm_num : 2 < α))
      have h1φ : 0 < (1 - unconditionedActiveProb A η F) ^ (1 - pathLossRatio α) :=
        Real.rpow_pos_of_pos (by linarith [show η < 1 by norm_num]) _
      positivity
    have hsecond : (A + 1) / 2 ≤ Real.exp (θ * r ^ α / ρ +
        lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * unconditionedActiveProb A η F *
          omegaDelta (pathLossRatio α) /
          (1 - unconditionedActiveProb A η F) ^ (1 - pathLossRatio α)) / η :=
      (by simp only [A, η]; norm_num : (A + 1) / 2 ≤ 1 / η).trans
        (div_le_div_of_nonneg_right hexp_ge (by norm_num : (0 : ℝ) ≤ η))
    rw [tsaAverageAoI_def]; linarith
  have hlt : tsaAverageAoI lam r α θ ρ A η (unconditionedActiveProb A η F) <
      exactTSAAverageAoI lam r α θ ρ A η F :=
    tsaAverageAoI_lt_exactTSAAverageAoI_of_not_ae_eq_const
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) F hFc hnot_const
  exact ⟨Ω, inferInstance, P, inferInstance, M, hM, hlb, hlt,
    theorem2_markedPPP_networkAverageAoI
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hFc hM⟩

end Papers.arxiv_2306_09787
