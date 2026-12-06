module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikki Sonenberg, Victoria Volodina, Peter
   G. Challenor, Jim Q. Smith, "Using infinite server queues with partial information for
   occupancy prediction", arXiv:2302.11395 (v1), https://arxiv.org/abs/2302.11395v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2302_11395.ConditionalQueue
public import TauCeti.Probability.Distributions.Poisson.Basic

import PaperLib.Probability.PointProcess.Conditioning
import PaperLib.Probability.Distributions.ChenStein.Approximation
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.PoissonBinomial.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Point-Process Conditioning for Observed $M_t/G/\infty$ Queues

Wires Section 3.2 and the arrival-count Poisson law (Section 4.1)
of Sonenberg et al. directly to the marked Poisson random measure
$N : \Omega \to \mathrm{Measure}(\mathbb{R} \times \mathbb{R}_{\ge 0})$ with intensity
$\Lambda_{\lambda,G}(du, dv) = \lambda(u)\,du \otimes G(dv)$.

## Main declarations

- Intensity-to-parameter bridge identities
  (`Papers.arxiv_2302_11395.arrivalServiceIntensity_region3_eq_mul`,
  `arrivalServiceIntensity_region2_eq_mul`,
  `arrivalServiceIntensity_region5_eq_futureMeanOccupancy`).
- Goldberg--Whitt (2008) Theorem 2.1 (`\label{remainingtheogoldberg}`, Eqs. 5--7):
  `remainingServiceLaw`, `isProbabilityMeasure_remainingServiceLaw`,
  `remainingServiceLaw_real_Ioi`, `remainingServiceLaw_eq_equilibriumExcessLaw_of_const`,
  `remainingServiceLaw_eq_of_eqOn`, `remainingServiceLaw_eq_of_const_past`,
  `arrivalServiceIntensity_step_busyRegion_lt_top`,
  `arrivalServiceIntensity_step_busyRegion_pos`, `remainingServiceLaw_step_real_Ioi`, and
  `goldberg_whitt_remaining_service_iid`.
- Weber--Weiss (2005) Theorem 6 (`\label{rvQtaudelta}`, Eq. 9) and Proposition 3.5
  (`\label{transient_dist_thm}`, Eq. 10): `cond_queueCount_eq_cond_eval`,
  `weber_weiss_cond_hasLaw_surviving`, `weber_weiss_cond_hasLaw_future`,
  `weber_weiss_cond_indepFun`, `weber_weiss_cond_hasLaw_queueCount`,
  `observed_queue_cond_pmf`, `observed_queue_cond_mean`, and `observed_queue_cond_variance`.
- Departure superposition (`observed_departure_cond_hasLaw`,
  `futureDepartureRate_eq_integral_density`, `main.tex:264`), high-load Poisson-Binomial
  total-variation approximation (`tvDist_binomial_conv_poisson_le`,
  `abs_binomial_conv_poisson_real_sub_le`, `observed_queue_cond_highload_tvDist_le`, Eq. 11),
  arrival count
  (`arrivalCount_hasLaw_poissonMeasure`, `main.tex:354`), and non-vacuity witness
  (`queueConditioning_nonvacuity_witness`).

Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2302_11395

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal unitInterval

private theorem measurePreserving_sub_left (c : ℝ) :
    MeasurePreserving (fun u : ℝ => c - u) (volume : Measure ℝ) (volume : Measure ℝ) := by
  have : IsLocallyFiniteMeasure ((volume : Measure ℝ).map Neg.neg) :=
    ⟨fun x => ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
      rw [Measure.map_apply measurable_neg measurableSet_Ioo,
        show (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (x - 1) (x + 1) = Ioo (-(x + 1)) (-(x - 1)) by
          ext y; simp [neg_lt], Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩⟩
  have hneg : MeasurePreserving (Neg.neg : ℝ → ℝ) (volume : Measure ℝ) (volume : Measure ℝ) :=
    ⟨measurable_neg, Measure.ext_of_Ioc _ _ fun a b _ => by
      rw [Measure.map_apply measurable_neg measurableSet_Ioc,
        show (Neg.neg : ℝ → ℝ) ⁻¹' Ioc a b = Ico (-b) (-a) by ext y; simp,
        Real.volume_Ioc, Real.volume_Ico]
      ring_nf⟩
  rw [show (fun u : ℝ => c - u) = (fun u : ℝ => c + u) ∘ Neg.neg by ext u; simp [sub_eq_add_neg]]
  exact (measurePreserving_add_left (volume : Measure ℝ) c).comp hneg

private theorem measurableEmbedding_sub_left (c : ℝ) :
    MeasurableEmbedding (fun u : ℝ => c - u) := by
  rw [show (fun u : ℝ => c - u) = (fun u : ℝ => c + u) ∘ Neg.neg by ext u; simp [sub_eq_add_neg]]
  exact (measurableEmbedding_addLeft c).comp measurableEmbedding_neg

private theorem map_finset_sum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.map_add _ _ hf, ih, Finset.sum_insert ha]

private theorem region3_subset_busyRegion {τ δ : ℝ} (hδ : 0 ≤ δ) :
    region3 τ δ ⊆ busyRegion τ :=
  busyRegion_eq_union_region2_region3 hδ ▸ subset_union_right

private theorem region2_subset_busyRegion {τ δ : ℝ} (hδ : 0 ≤ δ) :
    region2 τ δ ⊆ busyRegion τ :=
  busyRegion_eq_union_region2_region3 hδ ▸ subset_union_left

private theorem disjoint_busyRegion_region5 (τ δ : ℝ) :
    Disjoint (busyRegion τ) (region5 τ δ) :=
  Set.disjoint_left.mpr fun _ hpB hp5 => not_lt.mpr hpB.1 hp5.1

private theorem disjoint_busyRegion_region4 (τ δ : ℝ) :
    Disjoint (busyRegion τ) (region4 τ δ) :=
  Set.disjoint_left.mpr fun _ hpB hp4 => not_lt.mpr hpB.1 hp4.1

private theorem futureMeanOccupancy_nonneg (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ δ : ℝ) :
    0 ≤ futureMeanOccupancy lam G τ δ :=
  futureMeanOccupancy_eq_integral_Ioc lam G τ δ ▸
    setIntegral_nonneg measurableSet_Ioc fun u _ =>
      mul_nonneg (lam _).coe_nonneg (serviceCcdf_nonneg G u)

private theorem remainingIntensity_pos_of_busyRegion {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G] {τ : ℝ}
    (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞) :
    0 < remainingIntensity lam G τ := by
  rw [remainingIntensity_eq_meanOccupancy,
    ← arrivalServiceIntensity_busyRegion_toReal lam hlam G τ hfin]
  exact ENNReal.toReal_pos hpos.ne' hfin.ne

private theorem cond_map_comp_restrict_disjoint {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ≥0)}
    {Λ : Measure (ℝ × ℝ≥0)} (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {B C : Set (ℝ × ℝ≥0)} (hB : MeasurableSet B) (hC : MeasurableSet C) (hBC : Disjoint B C)
    (hB_pos : 0 < Λ B) (hB_lt : Λ B < ∞) (n : ℕ)
    {g : Measure (ℝ × ℝ≥0) → β} (hg : Measurable g) :
    (P[|{ω | N ω B = (n : ℝ≥0∞)}]).map (fun ω => g ((N ω).restrict C)) =
      P.map (fun ω => g ((N ω).restrict C)) := by
  have hUV := hN.indepFun_restrict hB hC hBC
  have hS_E : MeasurableSet ({μ : Measure (ℝ × ℝ≥0) | μ B = (n : ℝ≥0∞)}) :=
    measurableSet_eq_fun (Measure.measurable_coe hB) measurable_const
  have hE_eq : {ω | N ω B = (n : ℝ≥0∞)} =
      (fun ω => (N ω).restrict B) ⁻¹' {μ | μ B = (n : ℝ≥0∞)} := by
    ext ω; simp [Measure.restrict_apply_self]
  have hE_meas : MeasurableSet {ω | N ω B = (n : ℝ≥0∞)} :=
    hE_eq ▸ hS_E.preimage (hN.restrict hB).measurable
  have hE_pos : P {ω | N ω B = (n : ℝ≥0∞)} ≠ 0 :=
    (hN.measure_eval_pos hB hB_lt n (Or.inl hB_pos)).ne'
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hmg : Measurable (fun ω => g ((N ω).restrict C)) := hg.comp (hN.restrict hC).measurable
  ext T hT
  have hinter : P ({ω | N ω B = (n : ℝ≥0∞)} ∩ (fun ω => g ((N ω).restrict C)) ⁻¹' T) =
      P {ω | N ω B = (n : ℝ≥0∞)} * P ((fun ω => g ((N ω).restrict C)) ⁻¹' T) := by
    rw [hE_eq]; exact hUV.measure_inter_preimage_eq_mul _ _ hS_E (hg hT)
  rw [Measure.map_apply hmg hT, Measure.map_apply hmg hT, ProbabilityTheory.cond_apply hE_meas,
    hinter, ← mul_assoc, ENNReal.inv_mul_cancel hE_pos (measure_ne_top P _), one_mul]

private theorem cond_indepFun_restrict_disjoint {Ω β₁ β₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β₁] [MeasurableSpace β₂] {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ≥0)}
    {Λ : Measure (ℝ × ℝ≥0)} (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {B C : Set (ℝ × ℝ≥0)} (hB : MeasurableSet B) (hC : MeasurableSet C) (hBC : Disjoint B C)
    (hB_pos : 0 < Λ B) (hB_lt : Λ B < ∞) (n : ℕ)
    {f₁ : Measure (ℝ × ℝ≥0) → β₁} (hf₁ : Measurable f₁)
    {f₂ : Measure (ℝ × ℝ≥0) → β₂} (hf₂ : Measurable f₂) :
    IndepFun (fun ω => f₁ ((N ω).restrict B)) (fun ω => f₂ ((N ω).restrict C))
      (P[|{ω | N ω B = (n : ℝ≥0∞)}]) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro T₁ T₂ hT₁ hT₂
  have hUV := hN.indepFun_restrict hB hC hBC
  have hS_E : MeasurableSet ({μ : Measure (ℝ × ℝ≥0) | μ B = (n : ℝ≥0∞)}) :=
    measurableSet_eq_fun (Measure.measurable_coe hB) measurable_const
  have hE_eq : {ω | N ω B = (n : ℝ≥0∞)} =
      (fun ω => (N ω).restrict B) ⁻¹' {μ | μ B = (n : ℝ≥0∞)} := by
    ext ω; simp [Measure.restrict_apply_self]
  have hE_meas : MeasurableSet {ω | N ω B = (n : ℝ≥0∞)} :=
    hE_eq ▸ hS_E.preimage (hN.restrict hB).measurable
  have hE_pos : P {ω | N ω B = (n : ℝ≥0∞)} ≠ 0 :=
    (hN.measure_eval_pos hB hB_lt n (Or.inl hB_pos)).ne'
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hEY : P ({ω | N ω B = (n : ℝ≥0∞)} ∩ (fun ω => f₂ ((N ω).restrict C)) ⁻¹' T₂) =
      P {ω | N ω B = (n : ℝ≥0∞)} * P ((fun ω => f₂ ((N ω).restrict C)) ⁻¹' T₂) := by
    rw [hE_eq]; exact hUV.measure_inter_preimage_eq_mul _ _ hS_E (hf₂ hT₂)
  have hEXY : P ({ω | N ω B = (n : ℝ≥0∞)} ∩ ((fun ω => f₁ ((N ω).restrict B)) ⁻¹' T₁ ∩
      (fun ω => f₂ ((N ω).restrict C)) ⁻¹' T₂)) =
      P ({ω | N ω B = (n : ℝ≥0∞)} ∩ (fun ω => f₁ ((N ω).restrict B)) ⁻¹' T₁) *
        P ((fun ω => f₂ ((N ω).restrict C)) ⁻¹' T₂) := by
    rw [← inter_assoc, show {ω | N ω B = (n : ℝ≥0∞)} ∩ (fun ω => f₁ ((N ω).restrict B)) ⁻¹' T₁ =
      (fun ω => (N ω).restrict B) ⁻¹' ({μ | μ B = (n : ℝ≥0∞)} ∩ f₁ ⁻¹' T₁) by
        ext ω; simp [Measure.restrict_apply_self]]
    exact hUV.measure_inter_preimage_eq_mul _ _ (hS_E.inter (hf₁ hT₁)) (hf₂ hT₂)
  rw [ProbabilityTheory.cond_apply hE_meas, ProbabilityTheory.cond_apply hE_meas,
    ProbabilityTheory.cond_apply hE_meas, hEXY, hEY]
  simp only [mul_assoc, ENNReal.inv_mul_cancel_left hE_pos (measure_ne_top P _)]

/-! ### 1. Intensity-to-Parameter Bridge Lemmas -/

/-- Intensity of `region3 τ δ` expressed as $\nu_\tau p_\tau(\delta)$ when $\delta \ge 0$ and
$\nu_\tau > 0$. -/
theorem arrivalServiceIntensity_region3_eq_mul (lam : ℝ → ℝ≥0) (hlam : Measurable lam)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (τ δ : ℝ) (hδ : 0 ≤ δ)
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞)
    (hnu : 0 < remainingIntensity lam G τ) :
    (arrivalServiceIntensity lam G (region3 τ δ)).toReal =
      remainingIntensity lam G τ * survivalProb lam G τ δ := by
  have hfin3 : arrivalServiceIntensity lam G (region3 τ δ) < ∞ :=
    (measure_mono (region3_subset_busyRegion hδ)).trans_lt hfin
  rw [arrivalServiceIntensity_region3_toReal lam hlam G τ δ hδ hfin3,
    survivalProb_def, remainingServiceCcdf_def, mul_inv_cancel_left₀ hnu.ne']

/-- Intensity of `region2 τ δ` expressed as $\nu_\tau (1 - p_\tau(\delta))$ when $\delta \ge 0$
and $\nu_\tau > 0$. -/
theorem arrivalServiceIntensity_region2_eq_mul (lam : ℝ → ℝ≥0) (hlam : Measurable lam)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (τ δ : ℝ) (hδ : 0 ≤ δ)
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞)
    (hnu : 0 < remainingIntensity lam G τ) :
    (arrivalServiceIntensity lam G (region2 τ δ)).toReal =
      remainingIntensity lam G τ * (1 - survivalProb lam G τ δ) := by
  rw [arrivalServiceIntensity_region2_toReal lam hlam G τ δ hδ hfin,
    ← remainingIntensity_eq_meanOccupancy]
  have h3 : ∫ u in Iic τ, (lam u : ℝ) * serviceCcdf G (τ + δ - u) =
      remainingIntensity lam G τ * survivalProb lam G τ δ := by
    rw [survivalProb_def, remainingServiceCcdf_def, mul_inv_cancel_left₀ hnu.ne']
  rw [h3]; ring

/-- Intensity of `region5 τ δ` equals the future-arrival expected occupancy
$\check{m}(\tau + \delta)$ (`\label{poisonweberintegral}`, Eq. 9). -/
theorem arrivalServiceIntensity_region5_eq_futureMeanOccupancy (lam : ℝ → ℝ≥0)
    (hlam : Measurable lam) (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (τ δ : ℝ) (hfin : arrivalServiceIntensity lam G (region5 τ δ) < ∞) :
    (arrivalServiceIntensity lam G (region5 τ δ)).toReal = futureMeanOccupancy lam G τ δ := by
  rw [arrivalServiceIntensity_region5_toReal lam hlam G τ δ hfin,
    futureMeanOccupancy_eq_integral_Ioc]
  have hshift := (measurePreserving_sub_left (τ + δ)).setIntegral_preimage_emb
    (measurableEmbedding_sub_left (τ + δ))
    (fun u : ℝ => (lam u : ℝ) * serviceCcdf G (τ + δ - u)) (Ioc τ (τ + δ))
  have hpre : (fun w : ℝ => τ + δ - w) ⁻¹' Ioc τ (τ + δ) = Ico 0 δ := by
    ext w; simp only [mem_preimage, mem_Ioc, mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  rw [hpre] at hshift
  rw [← hshift, integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioc fun w _ => by rw [sub_sub_cancel]

/-- Retention probability $p_\tau(\delta)$ lies in $[0, 1]$ whenever $\delta \ge 0$ and the
initial intensity on `busyRegion τ` is positive and finite. -/
theorem survivalProb_mem_unitInterval (lam : ℝ → ℝ≥0) (hlam : Measurable lam)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (τ δ : ℝ) (hδ : 0 ≤ δ)
    (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞) :
    survivalProb lam G τ δ ∈ I := by
  refine mem_Icc.mpr ⟨remainingServiceCcdf_nonneg lam G τ δ, ?_⟩
  have hnu : 0 < remainingIntensity lam G τ :=
    remainingIntensity_pos_of_busyRegion hlam hpos hfin
  have hle_meas :
      (arrivalServiceIntensity lam G (region3 τ δ)).toReal ≤
        (arrivalServiceIntensity lam G (busyRegion τ)).toReal :=
    ENNReal.toReal_mono hfin.ne (measure_mono (region3_subset_busyRegion hδ))
  rw [arrivalServiceIntensity_region3_eq_mul lam hlam G τ δ hδ hfin hnu,
    arrivalServiceIntensity_busyRegion_toReal lam hlam G τ hfin,
    ← remainingIntensity_eq_meanOccupancy] at hle_meas
  exact (mul_le_iff_le_one_right hnu).mp hle_meas

/-- Complement probability $1 - p_\tau(\delta)$ lies in $[0, 1]$ whenever $\delta \ge 0$ and the
initial intensity on `busyRegion τ` is positive and finite. -/
theorem one_sub_survivalProb_mem_unitInterval (lam : ℝ → ℝ≥0) (hlam : Measurable lam)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (τ δ : ℝ) (hδ : 0 ≤ δ)
    (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞) :
    1 - survivalProb lam G τ δ ∈ I := by
  obtain ⟨hp0, hp1⟩ := mem_Icc.mp (survivalProb_mem_unitInterval lam hlam G τ δ hδ hpos hfin)
  exact mem_Icc.mpr ⟨sub_nonneg.mpr hp1, sub_le_self 1 hp0⟩

/-! ### 2. Theorem 3.3: Goldberg--Whitt (2008) Theorem 2.1 -/

/-- Conditional remaining service-time probability distribution $G_\tau$ for individuals in
service at observation time $\tau$ (`\label{remainingtheogoldberg}`, Eq. 5). -/
@[expose] noncomputable def remainingServiceLaw (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0)
    (τ : ℝ) : Measure ℝ :=
  ((arrivalServiceIntensity lam G (busyRegion τ))⁻¹ •
    ((arrivalServiceIntensity lam G).restrict (busyRegion τ))).map
    (fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ) - τ)

/-- Definition lemma for `remainingServiceLaw`. -/
theorem remainingServiceLaw_def (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ : ℝ) :
    remainingServiceLaw lam G τ =
      ((arrivalServiceIntensity lam G (busyRegion τ))⁻¹ •
        ((arrivalServiceIntensity lam G).restrict (busyRegion τ))).map
        (fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ) - τ) := rfl

/-- `remainingServiceLaw lam G τ` is a probability measure whenever `busyRegion τ` has positive
finite intensity. -/
theorem isProbabilityMeasure_remainingServiceLaw (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ : ℝ)
    (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞) :
    IsProbabilityMeasure (remainingServiceLaw lam G τ) := by
  have : IsProbabilityMeasure ((arrivalServiceIntensity lam G)[|busyRegion τ]) :=
    cond_isProbabilityMeasure_of_finite hpos.ne' hfin.ne
  have hf : Measurable (fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ) - τ) :=
    (measurable_fst.add (measurable_coe_nnreal_real.comp measurable_snd)).sub measurable_const
  change IsProbabilityMeasure (((arrivalServiceIntensity lam G)[|busyRegion τ]).map _)
  exact ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- The complementary cumulative distribution function of `remainingServiceLaw lam G τ` on
$[0, \infty)$ equals `remainingServiceCcdf lam G τ x` (`\label{ccdfremain}`, Eq. 5). -/
theorem remainingServiceLaw_real_Ioi (lam : ℝ → ℝ≥0) (hlam : Measurable lam)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (τ : ℝ)
    (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞)
    {x : ℝ} (hx : 0 ≤ x) :
    (remainingServiceLaw lam G τ).real (Ioi x) = remainingServiceCcdf lam G τ x := by
  let f : ℝ × ℝ≥0 → ℝ := fun p => p.1 + (p.2 : ℝ) - τ
  have hf : Measurable f :=
    (measurable_fst.add (measurable_coe_nnreal_real.comp measurable_snd)).sub measurable_const
  have hinter : busyRegion τ ∩ f ⁻¹' Ioi x = region3 τ x := by
    ext p; simp only [f, mem_inter_iff, mem_busyRegion, mem_preimage, mem_Ioi, mem_region3]
    exact ⟨fun ⟨⟨hu, _⟩, hx'⟩ => ⟨hu, by linarith⟩,
      fun ⟨hu, hx'⟩ => ⟨⟨hu, by linarith⟩, by linarith⟩⟩
  rw [remainingServiceLaw_def, measureReal_def, Measure.map_apply hf measurableSet_Ioi,
    smul_apply, smul_eq_mul, Measure.restrict_apply (hf measurableSet_Ioi), inter_comm, hinter,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hnu : 0 < remainingIntensity lam G τ :=
    remainingIntensity_pos_of_busyRegion hlam hpos hfin
  rw [arrivalServiceIntensity_busyRegion_toReal lam hlam G τ hfin,
    ← remainingIntensity_eq_meanOccupancy,
    arrivalServiceIntensity_region3_eq_mul lam hlam G τ x hx hfin hnu,
    inv_mul_cancel_left₀ hnu.ne', survivalProb_def]

/-- For constant arrival rate $\lambda(t) = \lambda_0 > 0$ and finite positive mean service time
$\mathbb{E}[S] \in (0, \infty)$, the conditional remaining service-time distribution $G_\tau$
coincides with the stationary excess distribution $G_e$ (Section 3.2 & Appendix B). -/
theorem remainingServiceLaw_eq_equilibriumExcessLaw_of_const (lam0 : ℝ≥0) (hlam0 : 0 < lam0)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G) (τ : ℝ) :
    remainingServiceLaw (fun _ => lam0) G τ = G.equilibriumExcessLaw := by
  have hfin : arrivalServiceIntensity (fun _ => lam0) G (busyRegion τ) < ∞ :=
    arrivalServiceIntensity_busyRegion_lt_top_of_bounded (fun _ => lam0) measurable_const
      ⟨(lam0 : ℝ), fun _ => le_rfl⟩ G hint τ
  have htoReal :
      (arrivalServiceIntensity (fun _ => lam0) G (busyRegion τ)).toReal =
        (lam0 : ℝ) * serviceMean G := by
    rw [arrivalServiceIntensity_busyRegion_toReal (fun _ => lam0) measurable_const G τ hfin,
      meanOccupancy_const lam0 G hint hmean τ]
  have hpos_real : 0 < (arrivalServiceIntensity (fun _ => lam0) G (busyRegion τ)).toReal := by
    rw [htoReal]
    exact mul_pos (NNReal.coe_pos.mpr hlam0) hmean
  have hpos : 0 < arrivalServiceIntensity (fun _ => lam0) G (busyRegion τ) := by
    by_contra hle
    simp only [not_lt, nonpos_iff_eq_zero] at hle
    simp [hle] at hpos_real
  have hlint_eq : (∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂G).toReal = serviceMean G := by
    rw [serviceMean_def, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun u => u.coe_nonneg) measurable_coe_nnreal_real.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun u => ENNReal.ofReal_coe_nnreal.symm
  have hlint_ne_zero : (∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂G) ≠ 0 := by
    intro hz
    have h0 : serviceMean G = 0 := by
      rw [← hlint_eq, hz, ENNReal.toReal_zero]
    linarith
  have hlint_ne_top : (∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂G) ≠ ∞ := by
    have h1 := hint.2
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => u.coe_nonneg)] at h1
    have h2 : (∫⁻ u : ℝ≥0, ENNReal.ofReal (u : ℝ) ∂G) = ∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂G :=
      lintegral_congr fun u => ENNReal.ofReal_coe_nnreal
    rw [h2] at h1
    exact h1.ne
  have hprob_rem : IsProbabilityMeasure (remainingServiceLaw (fun _ => lam0) G τ) :=
    isProbabilityMeasure_remainingServiceLaw (fun _ => lam0) G τ hpos hfin
  have hprob_eq : IsProbabilityMeasure G.equilibriumExcessLaw :=
    (Measure.isProbabilityMeasure_equilibriumExcessLaw_iff G).mpr ⟨hlint_ne_zero, hlint_ne_top⟩
  refine Measure.ext_of_Iic _ _ fun x => ?_
  by_cases hx : 0 ≤ x
  · have hcompl (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
        ρ.real (Iic x) = 1 - ρ.real (Ioi x) := by
      have h : ρ.real (Ioi x) + ρ.real (Ioi x)ᶜ = 1 :=
        probReal_add_probReal_compl measurableSet_Ioi
      rw [compl_Ioi] at h
      linarith
    have hreal :
        (remainingServiceLaw (fun _ => lam0) G τ).real (Iic x) =
          G.equilibriumExcessLaw.real (Iic x) := by
      rw [hcompl, hcompl,
        remainingServiceLaw_real_Ioi (fun _ => lam0) measurable_const G τ hpos hfin hx,
        remainingServiceCcdf_const lam0 hlam0 G hint hmean τ hx, excessCcdf_def]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (remainingServiceLaw (fun _ => lam0) G τ) (Iic x)),
      ← ENNReal.ofReal_toReal (measure_ne_top G.equilibriumExcessLaw (Iic x)),
      ← measureReal_def, ← measureReal_def, hreal]
  · push Not at hx
    let f : ℝ × ℝ≥0 → ℝ := fun p => p.1 + (p.2 : ℝ) - τ
    have hf : Measurable f :=
      (measurable_fst.add (measurable_coe_nnreal_real.comp measurable_snd)).sub measurable_const
    have hinter : f ⁻¹' Iic x ∩ busyRegion τ = ∅ := by
      ext p
      simp only [f, mem_inter_iff, mem_preimage, mem_Iic, mem_busyRegion, mem_empty_iff_false,
        iff_false, not_and]
      intro hfx _ hp2
      linarith
    have hlhs : remainingServiceLaw (fun _ => lam0) G τ (Iic x) = 0 := by
      rw [remainingServiceLaw_def, Measure.map_apply hf measurableSet_Iic, smul_apply,
        smul_eq_mul, Measure.restrict_apply (hf measurableSet_Iic), hinter, measure_empty, mul_zero]
    have hrhs : G.equilibriumExcessLaw (Iic x) = 0 :=
      measure_mono_null (Iic_subset_Iic.mpr hx.le) (Measure.equilibriumExcessLaw_Iic_zero G)
    rw [hlhs, hrhs]

/-- `remainingServiceLaw lam G τ` depends only on the arrival rate $\lambda(u)$ for $u \le \tau$
(since `busyRegion τ ⊆ Iic τ ×ˢ univ`). -/
theorem remainingServiceLaw_eq_of_eqOn (lam₁ lam₂ : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ : ℝ)
    (h : ∀ u ≤ τ, lam₁ u = lam₂ u) :
    remainingServiceLaw lam₁ G τ = remainingServiceLaw lam₂ G τ := by
  have hres :
      (arrivalServiceIntensity lam₁ G).restrict (busyRegion τ) =
        (arrivalServiceIntensity lam₂ G).restrict (busyRegion τ) := by
    by_cases hG : SFinite G
    · have : SigmaFinite (arrivalIntensityMeasure lam₁) :=
        sigmaFinite_arrivalIntensityMeasure lam₁
      have : SigmaFinite (arrivalIntensityMeasure lam₂) :=
        sigmaFinite_arrivalIntensityMeasure lam₂
      have harr : (arrivalIntensityMeasure lam₁).restrict (Iic τ) =
          (arrivalIntensityMeasure lam₂).restrict (Iic τ) := by
        rw [arrivalIntensityMeasure_def, arrivalIntensityMeasure_def,
          restrict_withDensity measurableSet_Iic, restrict_withDensity measurableSet_Iic]
        refine withDensity_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
        rw [h u hu]
      have hprod :
          (arrivalServiceIntensity lam₁ G).restrict (Iic τ ×ˢ univ) =
            (arrivalServiceIntensity lam₂ G).restrict (Iic τ ×ˢ univ) := by
        rw [arrivalServiceIntensity_def, arrivalServiceIntensity_def,
          ← Measure.restrict_prod_eq_prod_univ (Iic τ),
          ← Measure.restrict_prod_eq_prod_univ (Iic τ), harr]
      have hsub : busyRegion τ ⊆ Iic τ ×ˢ univ := fun _ hp => ⟨hp.1, trivial⟩
      rw [← inter_eq_left.2 hsub, ← Measure.restrict_restrict (measurableSet_busyRegion τ),
        ← Measure.restrict_restrict (measurableSet_busyRegion τ), hprod]
    · simp [arrivalServiceIntensity_def, Measure.prod_eq_zero_of_not_sfinite hG]
  have hmass :
      arrivalServiceIntensity lam₁ G (busyRegion τ) =
        arrivalServiceIntensity lam₂ G (busyRegion τ) := by
    rw [← Measure.restrict_apply_univ, hres, Measure.restrict_apply_univ]
  rw [remainingServiceLaw_def, remainingServiceLaw_def, hres, hmass]

/-- If the arrival rate satisfies $\lambda(u) = \lambda_0 > 0$ for all $u \le \tau$ and $G$ has
finite positive mean service time, then `remainingServiceLaw lam G τ` equals the stationary
excess distribution $G_e$. -/
theorem remainingServiceLaw_eq_of_const_past (lam : ℝ → ℝ≥0) (lam0 : ℝ≥0) (hlam0 : 0 < lam0)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G) (τ : ℝ)
    (h : ∀ u ≤ τ, lam u = lam0) :
    remainingServiceLaw lam G τ = G.equilibriumExcessLaw :=
  (remainingServiceLaw_eq_of_eqOn lam (fun _ => lam0) G τ h).trans
    (remainingServiceLaw_eq_equilibriumExcessLaw_of_const lam0 hlam0 G hint hmean τ)

/-- Finiteness of the intensity of `busyRegion τ` for the step arrival rate
$\lambda(u) = \lambda_0 \mathbf{1}_{u \ge 0}$. -/
theorem arrivalServiceIntensity_step_busyRegion_lt_top (lam0 : ℝ≥0)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (τ : ℝ) :
    arrivalServiceIntensity (fun u => if 0 ≤ u then lam0 else 0) G (busyRegion τ) < ∞ :=
  arrivalServiceIntensity_busyRegion_lt_top_of_bounded
    (fun u : ℝ => if 0 ≤ u then lam0 else 0)
    (Measurable.ite measurableSet_Ici measurable_const measurable_const)
    ⟨(lam0 : ℝ), fun u => by by_cases hu : 0 ≤ u <;> simp [hu]⟩ G hint τ

/-- Strict positivity of the intensity of `busyRegion τ` for the step arrival rate
$\lambda(u) = \lambda_0 \mathbf{1}_{u \ge 0}$ with $\lambda_0 > 0$, $\mathbb{E}[S] > 0$, and
$\tau > 0$. -/
theorem arrivalServiceIntensity_step_busyRegion_pos (lam0 : ℝ≥0) (hlam0 : 0 < lam0)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G)
    {τ : ℝ} (hτ : 0 < τ) :
    0 < arrivalServiceIntensity (fun u => if 0 ≤ u then lam0 else 0) G (busyRegion τ) := by
  have hlam_step : Measurable (fun u : ℝ => if 0 ≤ u then lam0 else 0) :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hfin : arrivalServiceIntensity (fun u => if 0 ≤ u then lam0 else 0) G
      (busyRegion τ) < ∞ :=
    arrivalServiceIntensity_step_busyRegion_lt_top lam0 G hint τ
  have htoReal :
      (arrivalServiceIntensity (fun u => if 0 ≤ u then lam0 else 0) G
        (busyRegion τ)).toReal =
        (lam0 : ℝ) * excessCdf G τ * serviceMean G := by
    rw [arrivalServiceIntensity_busyRegion_toReal _ hlam_step G τ hfin,
      meanOccupancy_step lam0 G hint hmean τ]
  have hpos_real :
      0 < (arrivalServiceIntensity (fun u => if 0 ≤ u then lam0 else 0) G
        (busyRegion τ)).toReal := by
    rw [htoReal]
    exact mul_pos (mul_pos (NNReal.coe_pos.mpr hlam0) (excessCdf_pos G hmean hτ)) hmean
  by_contra hle
  simp only [not_lt, nonpos_iff_eq_zero] at hle
  simp [hle] at hpos_real

/-- Step-arrival excess ratio formula for `remainingServiceLaw` (Section 3.2, Eq. 7): for
$\lambda(u) = \lambda_0 \mathbf{1}_{u \ge 0}$ with $\lambda_0 > 0$, $\tau > 0$, and $x \ge 0$,
$G_\tau((x, \infty)) = \frac{G_e(\tau + x) - G_e(x)}{G_e(\tau)}$. -/
theorem remainingServiceLaw_step_real_Ioi (lam0 : ℝ≥0) (hlam0 : 0 < lam0)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G)
    {τ x : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) :
    (remainingServiceLaw (fun u => if 0 ≤ u then lam0 else 0) G τ).real (Ioi x) =
      (excessCdf G (τ + x) - excessCdf G x) / excessCdf G τ := by
  have hlam_step : Measurable (fun u : ℝ => if 0 ≤ u then lam0 else 0) :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hpos := arrivalServiceIntensity_step_busyRegion_pos lam0 hlam0 G hint hmean hτ
  have hfin := arrivalServiceIntensity_step_busyRegion_lt_top lam0 G hint τ
  rw [remainingServiceLaw_real_Ioi _ hlam_step G τ hpos hfin hx,
    remainingServiceCcdf_step lam0 hlam0 G hint hmean hτ hx]

/-- Conditioning equivalence between `queueCount N τ ω = n` and
`N ω (busyRegion τ) = (n : ℝ≥0∞)` when `busyRegion τ` has finite intensity. -/
theorem cond_queueCount_eq_cond_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} {G : Measure ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (τ : ℝ) (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞) (n : ℕ) :
    P[|{ω | queueCount N τ ω = n}] = P[|{ω | N ω (busyRegion τ) = (n : ℝ≥0∞)}] := by
  refine ProbabilityTheory.cond_congr_ae ?_
  filter_upwards [hN.ae_natCast_natFloor_eq (measurableSet_busyRegion τ) hfin] with ω hω
  have hq : (queueCount N τ ω : ℝ≥0∞) = N ω (busyRegion τ) := hω
  rw [← Nat.cast_inj (R := ℝ≥0∞), hq]

/-- Goldberg--Whitt (2008) Theorem 2.1: conditional on
$Q(\tau) = n$, the point measure of remaining service times of individuals present at $\tau$
is distributed as the empirical sum of $n$ i.i.d. draws from `remainingServiceLaw lam G τ`. -/
theorem goldberg_whitt_remaining_service_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} {G : Measure ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (τ : ℝ) (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞) (n : ℕ) :
    (P[|{ω | queueCount N τ ω = n}]).map
        (fun ω => ((N ω).restrict (busyRegion τ)).map
          (fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ) - τ)) =
      (Measure.pi fun _ : Fin n => remainingServiceLaw lam G τ).map
        (fun x : Fin n → ℝ => ∑ i : Fin n, Measure.dirac (x i)) := by
  let f : ℝ × ℝ≥0 → ℝ := fun p => p.1 + (p.2 : ℝ) - τ
  have hf : Measurable f :=
    (measurable_fst.add (measurable_coe_nnreal_real.comp measurable_snd)).sub measurable_const
  let Φ : Measure (ℝ × ℝ≥0) → Measure ℝ := fun μ => μ.map f
  have hΦ : Measurable Φ := Measure.measurable_map f hf
  have hsum_in : Measurable (fun x : Fin n → ℝ × ℝ≥0 => ∑ i : Fin n, Measure.dirac (x i)) :=
    Finset.measurable_sum _ fun i _ => Measure.measurable_dirac.comp (measurable_pi_apply i)
  have hsum_out : Measurable (fun y : Fin n → ℝ => ∑ i : Fin n, Measure.dirac (y i)) :=
    Finset.measurable_sum _ fun i _ => Measure.measurable_dirac.comp (measurable_pi_apply i)
  have hg : Measurable (fun (x : Fin n → ℝ × ℝ≥0) (i : Fin n) => f (x i)) :=
    measurable_pi_iff.2 fun i => hf.comp (measurable_pi_apply i)
  have : IsProbabilityMeasure ((arrivalServiceIntensity lam G)[|busyRegion τ]) :=
    cond_isProbabilityMeasure_of_finite hpos.ne' hfin.ne
  have : IsProbabilityMeasure (remainingServiceLaw lam G τ) :=
    isProbabilityMeasure_remainingServiceLaw lam G τ hpos hfin
  rw [cond_queueCount_eq_cond_eval hN τ hfin n]
  calc
    (P[|{ω | N ω (busyRegion τ) = (n : ℝ≥0∞)}]).map (fun ω => ((N ω).restrict (busyRegion τ)).map f)
      = ((P[|{ω | N ω (busyRegion τ) = (n : ℝ≥0∞)}]).map
          (fun ω => (N ω).restrict (busyRegion τ))).map Φ :=
          (Measure.map_map hΦ (hN.restrict (measurableSet_busyRegion τ)).measurable).symm
    _ = ((Measure.pi fun _ : Fin n => (arrivalServiceIntensity lam G)[|busyRegion τ]).map
          (fun x : Fin n → ℝ × ℝ≥0 => ∑ i : Fin n, Measure.dirac (x i))).map Φ :=
          congrArg (Measure.map Φ)
            (hN.cond_map_restrict_eq_map_pi_dirac (measurableSet_busyRegion τ) hpos hfin n)
    _ = (Measure.pi fun _ : Fin n => (arrivalServiceIntensity lam G)[|busyRegion τ]).map
          (fun x : Fin n → ℝ × ℝ≥0 => ∑ i : Fin n, Measure.dirac (f (x i))) := by
          rw [Measure.map_map hΦ hsum_in]; congr 1; funext x
          simp only [Function.comp_apply, Φ, map_finset_sum Finset.univ _ hf]
          refine Finset.sum_congr rfl fun i _ => ?_
          ext s hs; simp [Measure.dirac_apply' _ hs]
    _ = ((Measure.pi fun _ : Fin n => (arrivalServiceIntensity lam G)[|busyRegion τ]).map
          (fun x i => f (x i))).map (fun y : Fin n → ℝ => ∑ i : Fin n, Measure.dirac (y i)) :=
          (Measure.map_map hsum_out hg).symm
    _ = (Measure.pi fun _ : Fin n => remainingServiceLaw lam G τ).map
          (fun y : Fin n → ℝ => ∑ i : Fin n, Measure.dirac (y i)) := by
          rw [Measure.pi_map_pi (fun _ => hf.aemeasurable)]; rfl

private theorem isProbabilityMeasure_cond_queueCount {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} {G : Measure ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    {τ : ℝ} (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞) (n : ℕ) :
    IsProbabilityMeasure (P[|{ω | queueCount N τ ω = n}]) := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  rw [cond_queueCount_eq_cond_eval hN τ hfin n]
  exact cond_isProbabilityMeasure_of_finite
    (hN.measure_eval_pos (measurableSet_busyRegion τ) hfin n (Or.inl hpos)).ne' (measure_ne_top P _)

private theorem cond_hasLaw_natFloor_subset_busyRegion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} {G : Measure ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    {τ : ℝ} {A : Set (ℝ × ℝ≥0)} (hA : MeasurableSet A) (hAB : A ⊆ busyRegion τ)
    (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞)
    (p : I) (hp : (p : ℝ) = (arrivalServiceIntensity lam G).real A /
      (arrivalServiceIntensity lam G).real (busyRegion τ)) (n : ℕ) :
    HasLaw (fun ω => ⌊(N ω A).toNNReal⌋₊) (binomial n p)
      (P[|{ω | queueCount N τ ω = n}]) := by
  have hp_eq :
      (⟨(arrivalServiceIntensity lam G).real A /
          (arrivalServiceIntensity lam G).real (busyRegion τ),
        Set.mem_Icc.2 ⟨div_nonneg measureReal_nonneg measureReal_nonneg,
          div_le_one_of_le₀ (measureReal_mono hAB hfin.ne) measureReal_nonneg⟩⟩ : I) = p :=
    Subtype.ext hp.symm
  rw [cond_queueCount_eq_cond_eval hN τ hfin n, ← hp_eq]
  exact hN.cond_hasLaw_natFloor_binomial hA (measurableSet_busyRegion τ) hAB hpos hfin n

private theorem cond_hasLaw_natFloor_disjoint_busyRegion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} {G : Measure ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    {τ : ℝ} {C : Set (ℝ × ℝ≥0)} (hC : MeasurableSet C) (hBC : Disjoint (busyRegion τ) C)
    (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞)
    (hfinC : arrivalServiceIntensity lam G C < ∞) (n : ℕ) :
    HasLaw (fun ω => ⌊(N ω C).toNNReal⌋₊)
      (poissonMeasure (arrivalServiceIntensity lam G C).toNNReal)
      (P[|{ω | queueCount N τ ω = n}]) := by
  have hmap := cond_map_comp_restrict_disjoint hN (measurableSet_busyRegion τ) hC hBC hpos hfin n
    (Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp (Measure.measurable_coe hC)))
  simp only [Function.comp_apply, Measure.restrict_apply_self] at hmap
  rw [← cond_queueCount_eq_cond_eval hN τ hfin n] at hmap
  have hlaw := hN.hasLaw_natFloor hC hfinC
  exact ⟨hlaw.aemeasurable.mono_ac cond_absolutelyContinuous, hmap.trans hlaw.map_eq⟩

private theorem cond_indepFun_natFloor_subset_disjoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} {G : Measure ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    {τ : ℝ} {A C : Set (ℝ × ℝ≥0)} (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hAB : A ⊆ busyRegion τ) (hBC : Disjoint (busyRegion τ) C)
    (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞) (n : ℕ) :
    IndepFun (fun ω => ⌊(N ω A).toNNReal⌋₊) (fun ω => ⌊(N ω C).toNNReal⌋₊)
      (P[|{ω | queueCount N τ ω = n}]) := by
  have hind := cond_indepFun_restrict_disjoint hN (measurableSet_busyRegion τ) hC hBC hpos hfin n
    (Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp (Measure.measurable_coe hA)))
    (Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp (Measure.measurable_coe hC)))
  simp only [Function.comp_apply, Measure.restrict_apply hA, inter_eq_left.2 hAB,
    Measure.restrict_apply_self] at hind
  rwa [← cond_queueCount_eq_cond_eval hN τ hfin n] at hind

private theorem cond_hasLaw_add_natFloor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} {G : Measure ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    {τ : ℝ} {A C : Set (ℝ × ℝ≥0)} (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hAB : A ⊆ busyRegion τ) (hBC : Disjoint (busyRegion τ) C)
    (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞) {n : ℕ}
    {p : I} (hB : HasLaw (fun ω => ⌊(N ω A).toNNReal⌋₊) (binomial n p)
      (P[|{ω | queueCount N τ ω = n}]))
    {μ : ℝ≥0} (hY : HasLaw (fun ω => ⌊(N ω C).toNNReal⌋₊) (poissonMeasure μ)
      (P[|{ω | queueCount N τ ω = n}])) :
    HasLaw (fun ω => ⌊(N ω A).toNNReal⌋₊ + ⌊(N ω C).toNNReal⌋₊)
      (binomial n p ∗ poissonMeasure μ) (P[|{ω | queueCount N τ ω = n}]) := by
  have hprob := isProbabilityMeasure_cond_queueCount hN hpos hfin n
  have hBY := cond_indepFun_natFloor_subset_disjoint hN hA hC hAB hBC hpos hfin n
  have hA_meas : Measurable (fun ω => ⌊(N ω A).toNNReal⌋₊) := Nat.measurable_floor.comp
    (ENNReal.measurable_toNNReal.comp ((Measure.measurable_coe hA).comp hN.measurable))
  have hC_meas : Measurable (fun ω => ⌊(N ω C).toNNReal⌋₊) := Nat.measurable_floor.comp
    (ENNReal.measurable_toNNReal.comp ((Measure.measurable_coe hC).comp hN.measurable))
  refine ⟨(hA_meas.add hC_meas).aemeasurable, ?_⟩
  rw [← hB.map_eq, ← hY.map_eq]
  exact hBY.map_add_eq_map_conv_map hA_meas hC_meas

/-! ### 3. Theorem 3.4 (Weber--Weiss) & Proposition 3.5 -/

/-- Weber--Weiss (2005) Theorem 6, surviving cohort: conditional on
$Q(\tau) = n$, the surviving initial-cohort count $N_{(3)}$ has law
$\mathrm{Bi}(n, p_\tau(\delta))$. -/
theorem weber_weiss_cond_hasLaw_surviving {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (τ δ : ℝ) (hδ : 0 ≤ δ) (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞) (n : ℕ) :
    HasLaw (fun ω => ⌊(N ω (region3 τ δ)).toNNReal⌋₊)
      (binomial n ⟨survivalProb lam G τ δ,
        survivalProb_mem_unitInterval lam hlam G τ δ hδ hpos hfin⟩)
      (P[|{ω | queueCount N τ ω = n}]) := by
  have hnu : 0 < remainingIntensity lam G τ :=
    remainingIntensity_pos_of_busyRegion hlam hpos hfin
  refine cond_hasLaw_natFloor_subset_busyRegion hN (measurableSet_region3 τ δ)
    (region3_subset_busyRegion hδ) hpos hfin _ ?_ n
  simp only [measureReal_def]
  rw [arrivalServiceIntensity_region3_eq_mul lam hlam G τ δ hδ hfin hnu,
    arrivalServiceIntensity_busyRegion_toReal lam hlam G τ hfin,
    ← remainingIntensity_eq_meanOccupancy, mul_div_cancel_left₀ _ hnu.ne']

/-- Weber--Weiss (2005) Theorem 6, future arrivals: conditional on
$Q(\tau) = n$, the post-$\tau$ surviving count $N_{(5)}$ has law
$\mathrm{Po}(\check{m}(\tau + \delta))$. -/
theorem weber_weiss_cond_hasLaw_future {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (τ δ : ℝ) (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞)
    (hfin5 : arrivalServiceIntensity lam G (region5 τ δ) < ∞) (n : ℕ) :
    HasLaw (fun ω => ⌊(N ω (region5 τ δ)).toNNReal⌋₊)
      (poissonMeasure (futureMeanOccupancy lam G τ δ).toNNReal)
      (P[|{ω | queueCount N τ ω = n}]) := by
  have hlaw := cond_hasLaw_natFloor_disjoint_busyRegion hN (measurableSet_region5 τ δ)
    (disjoint_busyRegion_region5 τ δ) hpos hfin hfin5 n
  have hr_eq : (arrivalServiceIntensity lam G (region5 τ δ)).toNNReal =
      (futureMeanOccupancy lam G τ δ).toNNReal := by
    ext
    rw [Real.coe_toNNReal _ (futureMeanOccupancy_nonneg lam G τ δ),
      ← arrivalServiceIntensity_region5_eq_futureMeanOccupancy lam hlam G τ δ hfin5]
    rfl
  rwa [hr_eq] at hlaw

/-- Weber--Weiss (2005) Theorem 6, conditional independence: conditional
on $Q(\tau) = n$, the surviving initial-cohort count $N_{(3)}$ and the post-$\tau$ count
$N_{(5)}$ are independent. -/
theorem weber_weiss_cond_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} {G : Measure ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (τ δ : ℝ) (hδ : 0 ≤ δ) (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞) (n : ℕ) :
    IndepFun (fun ω => ⌊(N ω (region3 τ δ)).toNNReal⌋₊)
      (fun ω => ⌊(N ω (region5 τ δ)).toNNReal⌋₊)
      (P[|{ω | queueCount N τ ω = n}]) :=
  cond_indepFun_natFloor_subset_disjoint hN (measurableSet_region3 τ δ)
    (measurableSet_region5 τ δ) (region3_subset_busyRegion hδ)
    (disjoint_busyRegion_region5 τ δ) hpos hfin n

private theorem ae_cond_queueCount_add_decomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} {G : Measure ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    {τ δ : ℝ} (hδ : 0 ≤ δ) (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞)
    (hfin5 : arrivalServiceIntensity lam G (region5 τ δ) < ∞) (n : ℕ) :
    ∀ᵐ ω ∂(P[|{ω | queueCount N τ ω = n}]), queueCount N (τ + δ) ω =
      ⌊(N ω (region3 τ δ)).toNNReal⌋₊ + ⌊(N ω (region5 τ δ)).toNNReal⌋₊ :=
  cond_absolutelyContinuous.ae_le (weber_weiss_conditional_decomp hN hδ
    ((measure_mono (region2_subset_busyRegion hδ)).trans_lt hfin)
    ((measure_mono (region3_subset_busyRegion hδ)).trans_lt hfin) hfin5).1

/-- Weber--Weiss (2005) Theorem 6 (`\label{rvQtaudelta}`, Eq. 9): conditional on $Q(\tau) = n$,
$Q(\tau + \delta)$ has the convolution distribution
$\mathrm{Bi}(n, p_\tau(\delta)) * \mathrm{Po}(\check{m}(\tau + \delta))$. -/
theorem weber_weiss_cond_hasLaw_queueCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (τ δ : ℝ) (hδ : 0 ≤ δ) (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞)
    (hfin5 : arrivalServiceIntensity lam G (region5 τ δ) < ∞) (n : ℕ) :
    HasLaw (queueCount N (τ + δ))
      ((binomial n ⟨survivalProb lam G τ δ,
          survivalProb_mem_unitInterval lam hlam G τ δ hδ hpos hfin⟩) ∗
        (poissonMeasure (futureMeanOccupancy lam G τ δ).toNNReal))
      (P[|{ω | queueCount N τ ω = n}]) :=
  (cond_hasLaw_add_natFloor hN (measurableSet_region3 τ δ) (measurableSet_region5 τ δ)
    (region3_subset_busyRegion hδ) (disjoint_busyRegion_region5 τ δ) hpos hfin
    (weber_weiss_cond_hasLaw_surviving hlam hN τ δ hδ hpos hfin n)
    (weber_weiss_cond_hasLaw_future hlam hN τ δ hpos hfin hfin5 n)).congr
    (ae_cond_queueCount_add_decomp hN hδ hfin hfin5 n)

/-- Proposition 3.5 (`\label{transient_dist_thm}`, Eq. 10), conditional PMF:
$\mathbb{P}[Q(\tau + \delta) = y \mid Q(\tau) = n] =
\sum_{k = 0}^{\min(n, y)} \mathbb{P}[\mathrm{Bi}(n, p_\tau(\delta)) = k]\,
\mathbb{P}[\mathrm{Po}(\check{m}(\tau + \delta)) = y - k]$. -/
theorem observed_queue_cond_pmf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (τ δ : ℝ) (hδ : 0 ≤ δ) (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞)
    (hfin5 : arrivalServiceIntensity lam G (region5 τ δ) < ∞) (n y : ℕ) :
    (P[|{ω | queueCount N τ ω = n}]).real {ω | queueCount N (τ + δ) ω = y} =
      ∑ k ∈ Finset.Iic (min n y),
        (binomial n ⟨survivalProb lam G τ δ,
          survivalProb_mem_unitInterval lam hlam G τ δ hδ hpos hfin⟩).real {k} *
          (poissonMeasure (futureMeanOccupancy lam G τ δ).toNNReal).real {y - k} := by
  have h1 := (weber_weiss_cond_hasLaw_queueCount hlam hN τ δ hδ hpos hfin hfin5 n).measureReal_eq
    (measurableSet_singleton y)
  change (P[|{ω | queueCount N τ ω = n}]).real {ω | queueCount N (τ + δ) ω = y} = _ at h1
  rw [h1]
  exact binomial_add_poisson_pmf n y
    ⟨survivalProb lam G τ δ, survivalProb_mem_unitInterval lam hlam G τ δ hδ hpos hfin⟩
    (futureMeanOccupancy lam G τ δ).toNNReal

/-- Proposition 3.5, conditional mean:
$\mathbb{E}[Q(\tau + \delta) \mid Q(\tau) = n] = n p_\tau(\delta) + \check{m}(\tau + \delta)$. -/
theorem observed_queue_cond_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (τ δ : ℝ) (hδ : 0 ≤ δ) (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞)
    (hfin5 : arrivalServiceIntensity lam G (region5 τ δ) < ∞) (n : ℕ) :
    ∫ ω, (queueCount N (τ + δ) ω : ℝ) ∂(P[|{ω | queueCount N τ ω = n}]) =
      (n : ℝ) * survivalProb lam G τ δ + futureMeanOccupancy lam G τ δ := by
  have hae : (fun ω => (queueCount N (τ + δ) ω : ℝ)) =ᵐ[P[|{ω | queueCount N τ ω = n}]]
      fun ω => ((⌊(N ω (region3 τ δ)).toNNReal⌋₊ +
        ⌊(N ω (region5 τ δ)).toNNReal⌋₊ : ℕ) : ℝ) :=
    (ae_cond_queueCount_add_decomp hN hδ hfin hfin5 n).mono fun _ hω => by dsimp only; rw [hω]
  rw [integral_congr_ae hae, binomial_add_poisson_mean
      (weber_weiss_cond_hasLaw_surviving hlam hN τ δ hδ hpos hfin n)
      (weber_weiss_cond_hasLaw_future hlam hN τ δ hpos hfin hfin5 n),
    Real.coe_toNNReal _ (futureMeanOccupancy_nonneg lam G τ δ)]

/-- Proposition 3.5, conditional variance:
$\mathrm{Var}[Q(\tau + \delta) \mid Q(\tau) = n] =
n p_\tau(\delta) (1 - p_\tau(\delta)) + \check{m}(\tau + \delta)$. -/
theorem observed_queue_cond_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (τ δ : ℝ) (hδ : 0 ≤ δ) (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞)
    (hfin5 : arrivalServiceIntensity lam G (region5 τ δ) < ∞) (n : ℕ) :
    variance (fun ω => (queueCount N (τ + δ) ω : ℝ)) (P[|{ω | queueCount N τ ω = n}]) =
      (n : ℝ) * survivalProb lam G τ δ * (1 - survivalProb lam G τ δ) +
        futureMeanOccupancy lam G τ δ := by
  have hprob := isProbabilityMeasure_cond_queueCount hN hpos hfin n
  have hae : (fun ω => (queueCount N (τ + δ) ω : ℝ)) =ᵐ[P[|{ω | queueCount N τ ω = n}]]
      fun ω => ((⌊(N ω (region3 τ δ)).toNNReal⌋₊ +
        ⌊(N ω (region5 τ δ)).toNNReal⌋₊ : ℕ) : ℝ) :=
    (ae_cond_queueCount_add_decomp hN hδ hfin hfin5 n).mono fun _ hω => by dsimp only; rw [hω]
  rw [variance_congr hae, binomial_add_poisson_variance
      (weber_weiss_cond_indepFun hN τ δ hδ hpos hfin n)
      (weber_weiss_cond_hasLaw_surviving hlam hN τ δ hδ hpos hfin n)
      (weber_weiss_cond_hasLaw_future hlam hN τ δ hpos hfin hfin5 n),
    Real.coe_toNNReal _ (futureMeanOccupancy_nonneg lam G τ δ)]

/-! ### 4. Departure Superposition and Arrival Count -/

/-- Departure superposition on $(\tau, \tau + \delta]$ (`main.tex:264`): conditional on
$Q(\tau) = n$, the total departure count in $(\tau, \tau + \delta]$ is the convolution of
$\mathrm{Bi}(n, 1 - p_\tau(\delta))$ (initial-cohort departures) and
$\mathrm{Po}(\Lambda_{\lambda,G}(\mathrm{region4}\,\tau\,\delta))$ (post-$\tau$ departures). -/
theorem observed_departure_cond_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (τ δ : ℝ) (hδ : 0 ≤ δ) (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞)
    (hfin4 : arrivalServiceIntensity lam G (region4 τ δ) < ∞) (n : ℕ) :
    HasLaw (fun ω => ⌊(N ω (departureRegion (Ioc τ (τ + δ)))).toNNReal⌋₊)
      ((binomial n ⟨1 - survivalProb lam G τ δ,
          one_sub_survivalProb_mem_unitInterval lam hlam G τ δ hδ hpos hfin⟩) ∗
        (poissonMeasure (arrivalServiceIntensity lam G (region4 τ δ)).toNNReal))
      (P[|{ω | queueCount N τ ω = n}]) := by
  have hnu : 0 < remainingIntensity lam G τ :=
    remainingIntensity_pos_of_busyRegion hlam hpos hfin
  have hfin2 : arrivalServiceIntensity lam G (region2 τ δ) < ∞ :=
    (measure_mono (region2_subset_busyRegion hδ)).trans_lt hfin
  have hB2 :
      HasLaw (fun ω => ⌊(N ω (region2 τ δ)).toNNReal⌋₊)
        (binomial n ⟨1 - survivalProb lam G τ δ,
          one_sub_survivalProb_mem_unitInterval lam hlam G τ δ hδ hpos hfin⟩)
        (P[|{ω | queueCount N τ ω = n}]) := by
    refine cond_hasLaw_natFloor_subset_busyRegion hN (measurableSet_region2 τ δ)
      (region2_subset_busyRegion hδ) hpos hfin _ ?_ n
    simp only [measureReal_def]
    rw [arrivalServiceIntensity_region2_eq_mul lam hlam G τ δ hδ hfin hnu,
      arrivalServiceIntensity_busyRegion_toReal lam hlam G τ hfin,
      ← remainingIntensity_eq_meanOccupancy, mul_div_cancel_left₀ _ hnu.ne']
  have hY4 := cond_hasLaw_natFloor_disjoint_busyRegion hN (measurableSet_region4 τ δ)
    (disjoint_busyRegion_region4 τ δ) hpos hfin hfin4 n
  exact (cond_hasLaw_add_natFloor hN (measurableSet_region2 τ δ) (measurableSet_region4 τ δ)
    (region2_subset_busyRegion hδ) (disjoint_busyRegion_region4 τ δ) hpos hfin hB2 hY4).congr
    (cond_absolutelyContinuous.ae_le (observed_departure_decomp hN τ δ hfin2 hfin4).1)

/-- Post-$\tau$ departure intensity formula (`main.tex:264`): when $G$ has density $g \ge 0$ on
$(0, \infty)$,
$\check{\lambda}^-(\tau + \delta) = \int_0^\delta \lambda(\tau + \delta - u) g(u)\,du$. -/
theorem futureDepartureRate_eq_integral_density (lam : ℝ → ℝ≥0) (hlam : Measurable lam)
    (G : Measure ℝ≥0) (g : ℝ → ℝ) (hg_meas : Measurable g) (hg_nonneg : ∀ u, 0 ≤ g u)
    (hG : G.map (fun v : ℝ≥0 => (v : ℝ)) =
      (volume.restrict (Ioi 0)).withDensity (fun u => ENNReal.ofReal (g u)))
    (τ δ : ℝ) :
    departureRate (futureCut τ lam) G (τ + δ) =
      ∫ u in Ioc 0 δ, (lam (τ + δ - u) : ℝ) * g u := by
  let φ : ℝ → ℝ := fun u => (futureCut τ lam (τ + δ - u) : ℝ)
  have hφ : Measurable φ := measurable_coe_nnreal_real.comp
    ((measurable_futureCut τ hlam).comp (measurable_const.sub measurable_id))
  rw [departureRate_def]
  have hmap : ∫ u : ℝ, φ u ∂(G.map (fun v : ℝ≥0 => (v : ℝ))) = ∫ v : ℝ≥0, φ (v : ℝ) ∂G :=
    integral_map measurable_coe_nnreal_real.aemeasurable hφ.aestronglyMeasurable
  change ∫ v : ℝ≥0, φ (v : ℝ) ∂G = _
  rw [← hmap, hG]
  change ∫ u : ℝ, φ u ∂((volume.restrict (Ioi 0)).withDensity (ENNReal.ofReal ∘ g)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp hg_meas) (ae_of_all _ fun u => ENNReal.ofReal_lt_top)]
  have hind : (Ioi (0 : ℝ)).indicator (fun x : ℝ => ((ENNReal.ofReal ∘ g) x).toReal • φ x) =
      (Ioc 0 δ).indicator (fun u : ℝ => (lam (τ + δ - u) : ℝ) * g u) := by
    ext u; simp only [Function.comp_apply, smul_eq_mul]
    by_cases hu0 : 0 < u
    · by_cases hud : u ≤ δ
      · simp [φ, hu0, hud, (by linarith : τ ≤ τ + δ - u),
          ENNReal.toReal_ofReal (hg_nonneg u), mul_comm]
      · simp [φ, hu0, hud, (by linarith : τ + δ - u < τ)]
    · simp [hu0]
  rw [← integral_indicator measurableSet_Ioi, hind, integral_indicator measurableSet_Ioc]

/-- Real-valued arrival-service intensity on $[\tau, \tau + \delta) \times \mathbb{R}_{\ge 0}$
equals $\int_\tau^{\tau + \delta} \lambda(u)\,du$ when $G$ is a probability measure. -/
theorem arrivalServiceIntensity_Ico_prod_univ_toReal (lam : ℝ → ℝ≥0) (hlam : Measurable lam)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (τ δ : ℝ)
    (hfin : arrivalServiceIntensity lam G (Ico τ (τ + δ) ×ˢ univ) < ∞) :
    (arrivalServiceIntensity lam G (Ico τ (τ + δ) ×ˢ univ)).toReal =
      ∫ u in Ico τ (τ + δ), (lam u : ℝ) := by
  have : SigmaFinite (arrivalIntensityMeasure lam) := sigmaFinite_arrivalIntensityMeasure lam
  rw [arrivalServiceIntensity_def, Measure.prod_prod, measure_univ, mul_one,
    arrivalIntensityMeasure_def, withDensity_apply _ measurableSet_Ico] at hfin ⊢
  have hcongr : (∫⁻ u in Ico τ (τ + δ), ENNReal.ofReal (lam u : ℝ)) =
      ∫⁻ u in Ico τ (τ + δ), (lam u : ℝ≥0∞) :=
    setLIntegral_congr_fun measurableSet_Ico fun u _ => ENNReal.ofReal_coe_nnreal
  have hnonneg : ∀ᵐ u ∂volume.restrict (Ico τ (τ + δ)), 0 ≤ (lam u : ℝ) :=
    ae_of_all _ fun u => (lam u).coe_nonneg
  have hint : IntegrableOn (fun u : ℝ => (lam u : ℝ)) (Ico τ (τ + δ)) :=
    ⟨(measurable_coe_nnreal_real.comp hlam).aestronglyMeasurable,
      by rw [hasFiniteIntegral_iff_ofReal hnonneg, hcongr]; exact hfin⟩
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint hnonneg
  rw [hcongr] at hofReal
  rw [← hofReal, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Ico fun u _ => (lam u).coe_nonneg)]

/-- Arrival count on $[\tau, \tau + \delta)$ (`main.tex:354`): for a measurable arrival rate
$\lambda$ with finite integrated rate on $[\tau, \tau + \delta)$ and probability service
distribution $G$, the arrival count $N([\tau, \tau + \delta) \times \mathbb{R}_{\ge 0})$ has law
$\mathrm{Po}\!\left(\int_\tau^{\tau + \delta} \lambda(u)\,du\right)$. -/
theorem arrivalCount_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (τ δ : ℝ)
    (hfin : arrivalServiceIntensity lam G (Ico τ (τ + δ) ×ˢ univ) < ∞) :
    HasLaw (fun ω => ⌊(N ω (Ico τ (τ + δ) ×ˢ univ)).toNNReal⌋₊)
      (poissonMeasure (∫ u in Ico τ (τ + δ), (lam u : ℝ)).toNNReal) P := by
  have hlaw := hN.hasLaw_natFloor (measurableSet_Ico.prod MeasurableSet.univ) hfin
  have hr_eq : (arrivalServiceIntensity lam G (Ico τ (τ + δ) ×ˢ univ)).toNNReal =
      (∫ u in Ico τ (τ + δ), (lam u : ℝ)).toNNReal := by
    ext
    rw [Real.coe_toNNReal _ (setIntegral_nonneg measurableSet_Ico fun u _ => (lam u).coe_nonneg),
      ← arrivalServiceIntensity_Ico_prod_univ_toReal lam hlam G τ δ hfin]
    rfl
  rwa [hr_eq] at hlaw

/-! ### 5. High-Load Poisson-Binomial Approximation and Non-Vacuity Witness -/

private theorem isProbabilityMeasure_conv_nat (μ₁ μ₂ : Measure ℕ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsProbabilityMeasure (μ₁ ∗ μ₂) :=
  ⟨by
    rw [Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ, preimage_univ,
      ← univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ, mul_one]⟩

private theorem etvDist_conv_right_le (μ₁ μ₂ ξ : Measure ℕ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ξ] :
    etvDist (μ₁ ∗ ξ) (μ₂ ∗ ξ) ≤ etvDist μ₁ μ₂ := by
  let c : ℝ≥0∞ := etvDist μ₁ μ₂ / 2
  have hc_eq : 2 * c = etvDist μ₁ μ₂ :=
    ENNReal.mul_div_cancel' (fun h => absurd h (by simp)) (fun h => absurd h (by simp))
  have h12 : ∀ S : Set ℕ, MeasurableSet S → μ₁ S ≤ μ₂ S + c :=
    (etvDist_le_two_mul_iff (μ := μ₁) (ν := μ₂) (by simp)).mp hc_eq.ge
  have : IsProbabilityMeasure (μ₁ ∗ ξ) := isProbabilityMeasure_conv_nat μ₁ ξ
  have : IsProbabilityMeasure (μ₂ ∗ ξ) := isProbabilityMeasure_conv_nat μ₂ ξ
  refine le_trans ?_ hc_eq.le
  rw [etvDist_le_two_mul_iff (by simp)]
  intro A hA
  have hconv1 : (μ₁ ∗ ξ) A = ∫⁻ y : ℕ, μ₁ ((fun x : ℕ => x + y) ⁻¹' A) ∂ξ := by
    rw [Measure.conv, Measure.map_apply measurable_add hA,
      Measure.prod_apply_symm (hA.preimage measurable_add)]
    rfl
  have hconv2 : (μ₂ ∗ ξ) A = ∫⁻ y : ℕ, μ₂ ((fun x : ℕ => x + y) ⁻¹' A) ∂ξ := by
    rw [Measure.conv, Measure.map_apply measurable_add hA,
      Measure.prod_apply_symm (hA.preimage measurable_add)]
    rfl
  rw [hconv1, hconv2]
  calc
    ∫⁻ y : ℕ, μ₁ ((fun x : ℕ => x + y) ⁻¹' A) ∂ξ
      ≤ ∫⁻ y : ℕ, (μ₂ ((fun x : ℕ => x + y) ⁻¹' A) + c) ∂ξ :=
          lintegral_mono fun y => h12 _ MeasurableSet.of_discrete
    _ = (∫⁻ y : ℕ, μ₂ ((fun x : ℕ => x + y) ⁻¹' A) ∂ξ) + ∫⁻ _ : ℕ, c ∂ξ :=
          lintegral_add_right _ measurable_const
    _ = (∫⁻ y : ℕ, μ₂ ((fun x : ℕ => x + y) ⁻¹' A) ∂ξ) + c := by
          rw [lintegral_const, measure_univ, mul_one]

/-- High-load Poisson-Binomial total-variation approximation (Section 3.2, Eq. 11
`\label{eq:approxhighloadpo}`):
$\mathrm{d}_{\mathrm{TV}}(\mathrm{Bi}(n, p) * \mathrm{Po}(\mu), \mathrm{Po}(np +
  \mu)) \le 2 n p^2$. -/
theorem tvDist_binomial_conv_poisson_le (n : ℕ) (p : I) (μ : ℝ≥0) :
    tvDist (binomial n p ∗ poissonMeasure μ)
      (poissonMeasure ((n : ℝ≥0) * unitInterval.toNNReal p + μ)) ≤
      2 * (n : ℝ) * (p : ℝ) ^ 2 := by
  let pVec : Fin n → I := fun _ => p
  have hpb : TauCeti.Probability.poissonBinomialMeasure pVec = binomial n p := by
    simp [pVec]
  have hr : (∑ _ : Fin n, unitInterval.toNNReal p) = (n : ℝ≥0) * unitInterval.toNNReal p := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hle_tv :
      tvDist (binomial n p) (poissonMeasure ((n : ℝ≥0) * unitInterval.toNNReal p)) ≤
        2 * (n : ℝ) * (p : ℝ) ^ 2 := by
    have h := PaperLib.ProbabilityTheory.tvDist_poissonBinomialMeasure_poissonMeasure_le pVec
    dsimp only [pVec] at h
    rw [hpb, hr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc] at h
    exact h
  have hle_etv :
      etvDist (binomial n p ∗ poissonMeasure μ)
        (poissonMeasure ((n : ℝ≥0) * unitInterval.toNNReal p) ∗ poissonMeasure μ) ≤
        etvDist (binomial n p) (poissonMeasure ((n : ℝ≥0) * unitInterval.toNNReal p)) :=
    etvDist_conv_right_le (binomial n p)
      (poissonMeasure ((n : ℝ≥0) * unitInterval.toNNReal p)) (poissonMeasure μ)
  have htv_conv :
      tvDist (binomial n p ∗ poissonMeasure μ)
        (poissonMeasure ((n : ℝ≥0) * unitInterval.toNNReal p + μ)) ≤
        tvDist (binomial n p) (poissonMeasure ((n : ℝ≥0) * unitInterval.toNNReal p)) := by
    rw [← poissonMeasure_conv_poissonMeasure ((n : ℝ≥0) * unitInterval.toNNReal p) μ,
      tvDist, tvDist]
    exact ENNReal.toReal_mono (etvDist_ne_top _ _) hle_etv
  exact htv_conv.trans hle_tv

/-- High-load Poisson-Binomial pointwise PMF bound (Section 3.2, Eq. 11
`\label{eq:approxhighloadpo}`):
$|\mathbb{P}[\mathrm{Bi}(n, p) + \mathrm{Po}(\mu) = y] - \mathbb{P}[\mathrm{Po}(np + \mu) = y]|
  \le n p^2$. -/
theorem abs_binomial_conv_poisson_real_sub_le (n : ℕ) (p : I) (μ : ℝ≥0) (y : ℕ) :
    |(binomial n p ∗ poissonMeasure μ).real {y} -
      (poissonMeasure ((n : ℝ≥0) * unitInterval.toNNReal p + μ)).real {y}| ≤
      (n : ℝ) * (p : ℝ) ^ 2 := by
  let ν₁ : Measure ℕ := binomial n p ∗ poissonMeasure μ
  let ν₂ : Measure ℕ := poissonMeasure ((n : ℝ≥0) * unitInterval.toNNReal p + μ)
  have hprob1 : IsProbabilityMeasure ν₁ :=
    isProbabilityMeasure_conv_nat (binomial n p) (poissonMeasure μ)
  have htv : etvDist ν₁ ν₂ ≤ 2 * ENNReal.ofReal (tvDist ν₁ ν₂ / 2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero,
      tvDist, ENNReal.ofReal_toReal (etvDist_ne_top ν₁ ν₂)]
  have hle := (etvDist_le_two_mul_iff (μ := ν₁) (ν := ν₂) (by simp)).mp htv
  have hbound (S : Set ℕ) : ν₁.real S ≤ ν₂.real S + tvDist ν₁ ν₂ / 2 := by
    have htr := ENNReal.toReal_mono (by finiteness) (hle S MeasurableSet.of_discrete)
    rwa [ENNReal.toReal_add (measure_ne_top ν₂ S) (by finiteness),
      ENNReal.toReal_ofReal (div_nonneg tvDist_nonneg zero_le_two)] at htr
  have hu (ρ : Measure ℕ) [IsProbabilityMeasure ρ] : ρ.real {y} + ρ.real ({y} : Set ℕ)ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right MeasurableSet.of_discrete, union_compl_self,
      probReal_univ]
  have h2 : 2 * |ν₁.real {y} - ν₂.real {y}| ≤ tvDist ν₁ ν₂ := by
    linarith [abs_le.mpr (⟨by linarith [hbound ({y} : Set ℕ)ᶜ, hu ν₁, hu ν₂],
      by linarith [hbound {y}]⟩ :
      -(tvDist ν₁ ν₂ / 2) ≤ ν₁.real {y} - ν₂.real {y} ∧
        ν₁.real {y} - ν₂.real {y} ≤ tvDist ν₁ ν₂ / 2)]
  have htv_le := tvDist_binomial_conv_poisson_le n p μ
  linarith

/-- High-load total-variation approximation for the observed queue occupancy (Section 3.2,
Eq. 11 `\label{eq:approxhighloadpo}`): conditional on $Q(\tau) = n$, the law of $Q(\tau + \delta)$
is within total variation distance $2 n p_\tau(\delta)^2$ of
$\mathrm{Po}(n p_\tau(\delta) + \check{m}(\tau + \delta))$. -/
theorem observed_queue_cond_highload_tvDist_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (τ δ : ℝ) (hδ : 0 ≤ δ) (hpos : 0 < arrivalServiceIntensity lam G (busyRegion τ))
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞)
    (hfin5 : arrivalServiceIntensity lam G (region5 τ δ) < ∞) (n : ℕ) :
    let p : I := ⟨survivalProb lam G τ δ,
      survivalProb_mem_unitInterval lam hlam G τ δ hδ hpos hfin⟩
    tvDist ((P[|{ω | queueCount N τ ω = n}]).map (queueCount N (τ + δ)))
      (poissonMeasure ((n : ℝ≥0) * unitInterval.toNNReal p +
        (futureMeanOccupancy lam G τ δ).toNNReal)) ≤
      2 * (n : ℝ) * (survivalProb lam G τ δ) ^ 2 := by
  intro p
  rw [(weber_weiss_cond_hasLaw_queueCount hlam hN τ δ hδ hpos hfin hfin5 n).map_eq]
  exact tvDist_binomial_conv_poisson_le n p (futureMeanOccupancy lam G τ δ).toNNReal

/-- Non-vacuity witness for the point-process conditioning and prediction results with unit
constant arrival rate $\lambda(t) = 1$, deterministic unit service time $G = \delta_1$,
observation time $\tau = 0$, horizon $\delta = 1/2$, and observed occupancy $Q(0) = 1$. -/
theorem queueConditioning_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → Measure (ℝ × ℝ≥0)),
      TauCeti.Probability.IsPoissonRandomMeasure P N
        (arrivalServiceIntensity (fun _ => (1 : ℝ≥0)) (Measure.dirac (1 : ℝ≥0))) ∧
      0 < arrivalServiceIntensity (fun _ => (1 : ℝ≥0))
        (Measure.dirac (1 : ℝ≥0)) (busyRegion 0) ∧
      arrivalServiceIntensity (fun _ => (1 : ℝ≥0))
        (Measure.dirac (1 : ℝ≥0)) (busyRegion 0) < ∞ ∧
      arrivalServiceIntensity (fun _ => (1 : ℝ≥0))
        (Measure.dirac (1 : ℝ≥0)) (region5 0 (1 / 2)) < ∞ ∧
      arrivalServiceIntensity (fun _ => (1 : ℝ≥0))
        (Measure.dirac (1 : ℝ≥0)) (region4 0 (1 / 2)) < ∞ ∧
      arrivalServiceIntensity (fun _ => (1 : ℝ≥0))
        (Measure.dirac (1 : ℝ≥0)) (Ico 0 (1 / 2) ×ˢ univ) < ∞ ∧
      0 < P {ω | queueCount N 0 ω = 1} ∧
      survivalProb (fun _ => (1 : ℝ≥0)) (Measure.dirac (1 : ℝ≥0)) 0 (1 / 2) = 1 / 2 ∧
      futureMeanOccupancy (fun _ => (1 : ℝ≥0)) (Measure.dirac (1 : ℝ≥0)) 0 (1 / 2) = 1 / 2 ∧
      ∫ ω, (queueCount N (0 + 1 / 2) ω : ℝ) ∂(P[|{ω | queueCount N 0 ω = 1}]) = 1 := by
  let lam : ℝ → ℝ≥0 := fun _ => (1 : ℝ≥0)
  let G : Measure ℝ≥0 := Measure.dirac (1 : ℝ≥0)
  have hsigma_arr : SigmaFinite (arrivalIntensityMeasure lam) :=
    sigmaFinite_arrivalIntensityMeasure lam
  have hsigma : SigmaFinite (arrivalServiceIntensity lam G) := by
    rw [arrivalServiceIntensity_def]
    infer_instance
  let P : Measure (Measure (ℝ × ℝ≥0)) := (arrivalServiceIntensity lam G).poissonLaw
  let N : Measure (ℝ × ℝ≥0) → Measure (ℝ × ℝ≥0) := id
  have hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G) :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (arrivalServiceIntensity lam G)
  have hint_G : Integrable (fun u : ℝ≥0 => (u : ℝ)) G := integrable_dirac (by norm_num)
  have hmean_G : serviceMean G = 1 := by
    rw [serviceMean_def, integral_dirac]
    simp
  have hmean_pos : 0 < serviceMean G := by linarith
  have hfin : arrivalServiceIntensity lam G (busyRegion 0) < ∞ :=
    arrivalServiceIntensity_busyRegion_lt_top_of_bounded lam measurable_const
      ⟨1, fun _ => le_rfl⟩ G hint_G 0
  have htoReal0 : (arrivalServiceIntensity lam G (busyRegion 0)).toReal = 1 := by
    rw [arrivalServiceIntensity_busyRegion_toReal lam measurable_const G 0 hfin,
      meanOccupancy_const 1 G hint_G hmean_pos 0, hmean_G]
    norm_num
  have hpos : 0 < arrivalServiceIntensity lam G (busyRegion 0) := by
    by_contra hle
    simp only [not_lt, nonpos_iff_eq_zero] at hle
    simp [hle] at htoReal0
  have hfin5 : arrivalServiceIntensity lam G (region5 0 (1 / 2)) < ∞ :=
    arrivalServiceIntensity_region5_lt_top_of_bounded lam measurable_const G 0 (1 / 2)
      ⟨1, fun _ _ => le_rfl⟩
  have hfin4 : arrivalServiceIntensity lam G (region4 0 (1 / 2)) < ∞ :=
    arrivalServiceIntensity_region4_lt_top_of_bounded lam measurable_const G 0 (1 / 2)
      ⟨1, fun _ _ => le_rfl⟩
  have hfinIco : arrivalServiceIntensity lam G (Ico 0 (1 / 2) ×ˢ univ) < ∞ :=
    arrivalServiceIntensity_Ico_prod_univ_lt_top_of_bounded lam measurable_const
      ⟨1, fun _ _ => le_rfl⟩ G
  have hPpos : 0 < P {ω | queueCount N 0 ω = 1} := by
    have hae : ({ω | queueCount N 0 ω = 1} : Set (Measure (ℝ × ℝ≥0))) =ᵐ[P]
        {ω | N ω (busyRegion 0) = (1 : ℝ≥0∞)} := by
      filter_upwards [hN.ae_natCast_natFloor_eq (measurableSet_busyRegion 0) hfin] with ω hω
      have hq : (queueCount N 0 ω : ℝ≥0∞) = N ω (busyRegion 0) := hω
      rw [← Nat.cast_inj (R := ℝ≥0∞), hq, Nat.cast_one]
    rw [measure_congr hae]
    have hp := hN.measure_eval_pos (measurableSet_busyRegion 0) hfin 1 (Or.inl hpos)
    simp only [Nat.cast_one] at hp
    exact hp
  have hsurv : survivalProb lam G 0 (1 / 2) = 1 / 2 := by
    rw [survivalProb_def,
      remainingServiceCcdf_const 1 zero_lt_one G hint_G hmean_pos 0 (by norm_num),
      excessCcdf_def, Measure.equilibriumExcessLaw_dirac (1 : ℝ≥0)]
    simp only [ENNReal.coe_one, inv_one, one_smul, NNReal.coe_one, measureReal_def,
      Measure.restrict_apply measurableSet_Ioi]
    have hinter : Ioi (1 / 2 : ℝ) ∩ Ioo 0 1 = Ioo (1 / 2 : ℝ) 1 := by
      ext u; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, by linarith, h3⟩⟩
    rw [hinter, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hfut : futureMeanOccupancy lam G 0 (1 / 2) = 1 / 2 := by
    rw [futureMeanOccupancy_eq_integral_Ioc]
    have hcongr : EqOn (fun u : ℝ => (lam (0 + 1 / 2 - u) : ℝ) * serviceCcdf G u)
        (fun _ : ℝ => (1 : ℝ)) (Ioc 0 (1 / 2)) := by
      intro u hu
      dsimp only
      rw [serviceCcdf_of_nonneg G hu.1.le]
      have h1mem : (1 : ℝ≥0) ∈ Ioi u.toNNReal := by
        simp only [mem_Ioi, ← NNReal.coe_lt_coe, Real.coe_toNNReal u hu.1.le, NNReal.coe_one]
        linarith [hu.2]
      simp [lam, G, measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi, h1mem]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc]
    norm_num
  have hint_cond :
      ∫ ω, (queueCount N (0 + 1 / 2) ω : ℝ) ∂(P[|{ω | queueCount N 0 ω = 1}]) = 1 := by
    rw [observed_queue_cond_mean measurable_const hN 0 (1 / 2) (by norm_num) hpos hfin hfin5 1,
      hsurv, hfut]
    norm_num
  exact ⟨Measure (ℝ × ℝ≥0), inferInstance, P, N, hN, hpos, hfin, hfin5, hfin4, hfinIco, hPpos,
    hsurv, hfut, hint_cond⟩

end Papers.arxiv_2302_11395

end
