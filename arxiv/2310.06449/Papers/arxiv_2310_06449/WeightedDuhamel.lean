module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ghattassi, Nader Masmoudi, Eliot
   Pacherie, "Stability Analysis of a Non-Separable Mean-Field Games for Pedestrian Flow in
   Large Corridors", arXiv:2310.06449, https://arxiv.org/abs/2310.06449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2310_06449.WeightedConvolution

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Forward-Backward Duhamel Kernel Estimates, Weighted Banach Space, and Spatial Analyticity

Forward, backward, and viscous Duhamel kernel estimates in forward-backward weighted Fourier norms,
spatial $L^2$ and $L^\infty$ algebraic decay from `fbSplitWeight`, the complete weighted Banach
space `WeightedFourierPair`, and spatial real-analyticity from exponential Fourier decay for
Ghattassi, Masmoudi, and Pacherie (`arXiv:2310.06449v1`, Sections 3.2, 3.3.3, and 4.1).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_06449
open Complex Filter MeasureTheory Metric Real Set
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal Real Topology

private theorem pow_pos_xi (ξ : Plane) (k : ℕ) : 0 < (1 + ‖ξ‖) ^ k :=
  pow_pos (by linarith [norm_nonneg ξ]) k
private theorem pwb_nonneg {c T : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    {M : ℝ} (h : HasPointwiseWeightedBound c T k F M) : 0 ≤ M :=
  ((hasPointwiseWeightedBound_iff c T k F M).mp h).1
private theorem pwb_le {c T : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    {M : ℝ} (h : HasPointwiseWeightedBound c T k F M) {t : ℝ} (ht : t ∈ Icc 0 T) (ξ : Plane) :
    (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ M * fbDecayWeight c T ξ t :=
  ((hasPointwiseWeightedBound_iff c T k F M).mp h).2 t ht ξ
private theorem pwb_mk {c T : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t ∈ Icc 0 T, ∀ ξ : Plane, (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ M * fbDecayWeight c T ξ t) :
    HasPointwiseWeightedBound c T k F M := (hasPointwiseWeightedBound_iff c T k F M).mpr ⟨hM, h⟩

/-! ### Carathéodory joint measurability, Fubini slice swap, and Duhamel regularity -/

/-- Carathéodory joint measurability on $\mathbb{R}^2 \times [0, T]$ from time continuity. -/
theorem aestronglyMeasurable_uncurry_of_continuousOn {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Plane → ℝ → E} (hcont : ∀ ξ : Plane, ContinuousOn (F ξ) (Icc 0 T))
    (hmeas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ F ξ t) volume) :
    AEStronglyMeasurable (Function.uncurry F) (volume.prod (volume.restrict (Icc 0 T))) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Measure.restrict_eq_zero.mpr (measure_mono_null (s := Icc 0 T) (t := {0})
      (fun x hx ↦ mem_singleton_iff.mpr (le_antisymm (hx.2.trans hT) hx.1)) (by simp))]
    simp [aestronglyMeasurable_zero_measure]
  let M (n : ℕ) : ℕ := ⌊((n + 1 : ℕ) : ℝ) * T⌋₊ + 1
  let idx (n : ℕ) (t : ℝ) : ℕ := ⌊((n + 1 : ℕ) : ℝ) * t⌋₊
  have hidx (n : ℕ) : Measurable (idx n) := (measurable_const.mul measurable_id).nat_floor
  let grid (n m : ℕ) : ℝ := min T ((m : ℝ) / ((n + 1 : ℕ) : ℝ))
  have hgrid (n m : ℕ) : grid n m ∈ Icc 0 T := ⟨le_min hT.le (by positivity), min_le_left _ _⟩
  let approx (n : ℕ) : Plane × ℝ → E := ∑ m ∈ Finset.range (M n), fun z ↦
    ({t : ℝ | idx n t = m}.indicator (fun _ ↦ (1 : ℝ)) z.2) • F z.1 (grid n m)
  refine aestronglyMeasurable_of_tendsto_ae (f := approx) atTop
    (fun n ↦ Finset.aestronglyMeasurable_sum (Finset.range (M n)) fun m _ ↦
      ((((measurable_const (a := (1 : ℝ))).indicator (measurableSet_eq_fun (hidx n)
        (measurable_const (a := m)))).comp measurable_snd).aestronglyMeasurable.smul
        ((hmeas (grid n m) (hgrid n m)).comp_fst))) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) T) measurableSet_Icc)] with ⟨ξ, t⟩ ht
  change t ∈ Icc 0 T at ht
  have hval (n : ℕ) : approx n (ξ, t) = F ξ (grid n (idx n t)) := by
    have hmem : idx n t ∈ Finset.range (M n) := Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 (by positivity))))
    dsimp only [approx]; rw [Finset.sum_apply, Finset.sum_eq_single (idx n t)]
    · simp [Set.indicator_of_mem]
    · intro m _ hne; simp [Set.indicator_of_notMem (show t ∉ {s | idx n s = m} from hne.symm)]
    · intro habs; exact (habs hmem).elim
  simp_rw [hval]; refine (hcont ξ t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, Eventually.of_forall fun n ↦ hgrid n _⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε); refine ⟨N, fun n hn ↦ ?_⟩
  have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlo : (idx n t : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ t :=
    (div_le_iff₀ hNpos).mpr (by linarith [Nat.floor_le (mul_nonneg hNpos.le ht.1)])
  have hhi : t - (idx n t : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos]
    linarith [(Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * t)).le]
  have hdiff : |grid n (idx n t) - t| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
    dsimp [grid]; rw [min_eq_right (hlo.trans ht.2)]; exact abs_sub_le_iff.mpr ⟨by linarith, hhi⟩
  rw [Real.dist_eq]; refine lt_of_le_of_lt hdiff ((div_lt_iff₀ hNpos).mpr ?_)
  have hn' : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hn
  nlinarith [(div_lt_iff₀ hε).mp hN]
private theorem ae_ae_bound_of_weightedFourierENorm_lt_top {c T : ℝ} {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Plane → ℝ → E}
    (hFm : AEStronglyMeasurable (Function.uncurry F) (volume.prod (volume.restrict (Icc 0 T))))
    (hF : weightedFourierENorm c T k F < ⊤) : ∀ᵐ ξ ∂volume, ∀ᵐ s ∂volume, s ∈ Icc 0 T →
      (1 + ‖ξ‖) ^ k * ‖F ξ s‖ ≤ weightedFourierNorm c T k F * fbDecayWeight c T ξ s := by
  let ν : Measure ℝ := volume.restrict (Icc 0 T); let G := hFm.mk (Function.uncurry F)
  have hFG_sξ : ∀ᵐ s ∂ν, ∀ᵐ ξ ∂volume, F ξ s = G (ξ, s) := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := (volume : Measure Plane))
      ).quasiMeasurePreserving.ae hFm.ae_eq_mk)
  have hG_sξ : ∀ᵐ s ∂ν, ∀ᵐ ξ ∂volume,
      (1 + ‖ξ‖) ^ k * ‖G (ξ, s)‖ ≤ weightedFourierNorm c T k F * fbDecayWeight c T ξ s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hFG_sξ] with s hs hGs
    filter_upwards [ae_bound_of_weightedFourierENorm_lt_top hF hs, hGs] with ξ hξ hGξ; rwa [← hGξ]
  have hms : MeasurableSet {z : Plane × ℝ |
      (1 + ‖z.1‖) ^ k * ‖G z‖ ≤ weightedFourierNorm c T k F * fbDecayWeight c T z.1 z.2} :=
    measurableSet_le ((((continuous_const.add continuous_fst.norm).pow k).measurable).mul
      hFm.stronglyMeasurable_mk.norm.measurable) (measurable_const.mul
      (by simp_rw [fbDecayWeight_def]; fun_prop :
        Continuous fun z : Plane × ℝ ↦ fbDecayWeight c T z.1 z.2).measurable)
  filter_upwards [(Measure.ae_ae_comm (μ := (volume : Measure Plane)) (ν := ν) hms).mpr hG_sξ,
    Measure.ae_ae_of_ae_prod hFm.ae_eq_mk] with ξ hGξ hFGξ
  refine (ae_restrict_iff' measurableSet_Icc).mp ?_
  filter_upwards [hGξ, hFGξ] with s hs hFGs; change F ξ s = G (ξ, s) at hFGs; rwa [hFGs]
/-- Frequency measurability of the forward Duhamel integral on $[0, T]$. -/
theorem aestronglyMeasurable_forwardDuhamel {T : ℝ} {μ w : Plane → ℂ} {F : Plane → ℝ → ℂ}
    (hμ : AEStronglyMeasurable μ volume) (hw : AEStronglyMeasurable w volume)
    (hFm : AEStronglyMeasurable (Function.uncurry F) (volume.prod (volume.restrict (Icc 0 T))))
    {t : ℝ} (ht : t ∈ Icc 0 T) : AEStronglyMeasurable
      (fun ξ : Plane ↦ ∫ s in (0 : ℝ)..t, cexp (μ ξ * (t - s)) * w ξ * F ξ s) volume := by
  simp_rw [intervalIntegral.integral_of_le ht.1]
  exact (((Complex.continuous_exp.comp_aestronglyMeasurable (hμ.comp_fst.mul
    (aestronglyMeasurable_const.sub (Complex.continuous_ofReal.comp continuous_snd
      ).aestronglyMeasurable)))).mul hw.comp_fst |>.mul (hFm.mono_measure (Measure.prod_mono le_rfl
    (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl)))
    ).integral_prod_right'
/-- Frequency measurability of the backward Duhamel integral on $[0, T]$. -/
theorem aestronglyMeasurable_backwardDuhamel {T : ℝ} {μ w : Plane → ℂ} {F : Plane → ℝ → ℂ}
    (hμ : AEStronglyMeasurable μ volume) (hw : AEStronglyMeasurable w volume)
    (hFm : AEStronglyMeasurable (Function.uncurry F) (volume.prod (volume.restrict (Icc 0 T))))
    {t : ℝ} (ht : t ∈ Icc 0 T) : AEStronglyMeasurable
      (fun ξ : Plane ↦ ∫ s in t..T, cexp (-(μ ξ) * (s - t)) * w ξ * F ξ s) volume := by
  simp_rw [intervalIntegral.integral_of_le ht.2]
  exact (((Complex.continuous_exp.comp_aestronglyMeasurable (hμ.neg.comp_fst.mul
    ((Complex.continuous_ofReal.comp continuous_snd).aestronglyMeasurable.sub
      aestronglyMeasurable_const)))).mul hw.comp_fst |>.mul (hFm.mono_measure (Measure.prod_mono
    le_rfl (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)) le_rfl)))
    ).integral_prod_right'
/-- Time continuity on $[0, T]$ of the forward Duhamel integral for continuous forcing slices. -/
theorem continuousOn_forwardDuhamel {T : ℝ} (hT : 0 ≤ T) (μ w : Plane → ℂ) {F : Plane → ℝ → ℂ}
    {ξ : Plane} (hcont : ContinuousOn (F ξ) (Icc 0 T)) : ContinuousOn
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, cexp (μ ξ * ((t : ℂ) - s)) * w ξ * F ξ s) (Icc 0 T) := by
  refine ContinuousOn.congr (f := fun t : ℝ ↦
      (cexp (μ ξ * t) * w ξ) * ∫ s in (0 : ℝ)..t, cexp (-(μ ξ) * s) * F ξ s) ?_ fun t _ ↦ by
    dsimp only; rw [← intervalIntegral.integral_const_mul]; congr 1; ext s
    rw [show μ ξ * ((t : ℂ) - s) = μ ξ * t + -(μ ξ) * s by ring, Complex.exp_add]; ring
  have hg : ContinuousOn (fun s : ℝ ↦ cexp (-(μ ξ) * s) * F ξ s) (uIcc 0 T) := by
    rw [uIcc_of_le hT]; exact (by fun_prop : Continuous fun s : ℝ ↦ _).continuousOn.mul hcont
  refine (by fun_prop : Continuous fun t : ℝ ↦ cexp (μ ξ * t) * w ξ).continuousOn.mul ?_
  simpa [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hg.integrableOn_Icc
/-- Time continuity on $[0, T]$ of the backward Duhamel integral for continuous forcing slices. -/
theorem continuousOn_backwardDuhamel {T : ℝ} (hT : 0 ≤ T) (μ w : Plane → ℂ) {F : Plane → ℝ → ℂ}
    {ξ : Plane} (hcont : ContinuousOn (F ξ) (Icc 0 T)) : ContinuousOn
      (fun t : ℝ ↦ ∫ s in t..T, cexp (-(μ ξ) * ((s : ℂ) - t)) * w ξ * F ξ s) (Icc 0 T) := by
  refine ContinuousOn.congr (f := fun t : ℝ ↦
      (cexp (μ ξ * t) * w ξ) * ∫ s in t..T, cexp (-(μ ξ) * s) * F ξ s) ?_ fun t _ ↦ by
    dsimp only; rw [← intervalIntegral.integral_const_mul]; congr 1; ext s
    rw [show -(μ ξ) * ((s : ℂ) - t) = μ ξ * t + -(μ ξ) * s by ring, Complex.exp_add]; ring
  have hg : ContinuousOn (fun s : ℝ ↦ cexp (-(μ ξ) * s) * F ξ s) (uIcc 0 T) := by
    rw [uIcc_of_le hT]; exact (by fun_prop : Continuous fun s : ℝ ↦ _).continuousOn.mul hcont
  refine (by fun_prop : Continuous fun t : ℝ ↦ cexp (μ ξ * t) * w ξ).continuousOn.mul ?_
  simpa [uIcc_of_le hT] using
    intervalIntegral.continuousOn_primitive_interval_left hg.integrableOn_Icc

/-! ### Master Duhamel kernel bounds: forward, backward, viscous, and `fbSplitWeight` -/

private theorem forward_duhamel_1d_le {c T ε₁ ε₂ α r t : ℝ} (hc : 0 < c) (hε₁ : 0 ≤ ε₁)
    (hε₂ : 0 ≤ ε₂) (hα : 0 ≤ α) (hαr : α ≤ c * r) (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..t, rexp (-2 * c * r * (t - s)) * r *
      (ε₁ * rexp (-α * s) + ε₂ * rexp (-α * (T - s)))) ≤
      (1 / c) * (ε₁ * rexp (-α * t) + ε₂ * rexp (-α * (T - t))) := by
  rcases eq_or_lt_of_le (nonneg_of_mul_nonneg_right (hα.trans hαr) hc) with rfl | hr
  · simp only [mul_zero, zero_mul, intervalIntegral.integral_zero]; positivity
  let β : ℝ := c * r; have hβ : 0 < β := mul_pos hc hr
  let W : ℝ := ε₁ * rexp (-α * t) + ε₂ * rexp (-α * (T - t)); have hW : 0 ≤ W := by positivity
  have hpt : ∀ s ∈ Icc 0 t, rexp (-2 * c * r * (t - s)) * r *
      (ε₁ * rexp (-α * s) + ε₂ * rexp (-α * (T - s))) ≤
      W * r * rexp (-β * t) * rexp (β * s) := fun s hs ↦ by
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have he1 : rexp (-2 * c * r * (t - s)) * rexp (-α * s) ≤ rexp (-α * t) * rexp (-β * (t - s)) :=
      by rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; dsimp [β]; nlinarith
    have he2 : rexp (-2 * c * r * (t - s)) * rexp (-α * (T - s)) ≤
        rexp (-α * (T - t)) * rexp (-β * (t - s)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; dsimp [β]; nlinarith
    have hsum : rexp (-2 * c * r * (t - s)) * (ε₁ * rexp (-α * s) + ε₂ * rexp (-α * (T - s))) ≤
        W * rexp (-β * (t - s)) := by
      dsimp [W]; linarith [mul_le_mul_of_nonneg_left he1 hε₁, mul_le_mul_of_nonneg_left he2 hε₂]
    rw [mul_right_comm]; exact (mul_le_mul_of_nonneg_right hsum hr.le).trans_eq
      (by rw [show -β * (t - s) = -β * t + β * s by ring, Real.exp_add]; ring)
  refine (intervalIntegral.integral_mono_on ht.1 ((by fun_prop : Continuous _).intervalIntegrable
    0 t) ((by fun_prop : Continuous _).intervalIntegrable 0 t) hpt).trans ?_
  rw [intervalIntegral.integral_const_mul, TauCeti.integral_exp_mul hβ.ne', mul_zero, Real.exp_zero]
  have hexp : rexp (-β * t) * (rexp (β * t) - 1) = 1 - rexp (-β * t) := by
    rw [mul_sub, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  rw [show W * r * rexp (-β * t) * ((rexp (β * t) - 1) / β) = (1 - rexp (-β * t)) / c * W by
    rw [show W * r * rexp (-β * t) * ((rexp (β * t) - 1) / β) =
      W * (r / (c * r)) * (rexp (-β * t) * (rexp (β * t) - 1)) by dsimp [β]; ring, hexp]
    field_simp [hc.ne', hr.ne']]
  exact mul_le_mul_of_nonneg_right
    ((div_le_div_iff_of_pos_right hc).mpr (by linarith [Real.exp_pos (-β * t)])) hW
/-- Forward viscous/inviscid Duhamel preservation of `fbSplitWeight` with factor $1 / c$. -/
theorem forwardDuhamel_fbSplitWeight_le {c T σ ε₁ ε₂ M : ℝ} (hc : 0 < c) (hσ : 0 ≤ σ)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hM : 0 ≤ M) {k : ℕ} {μ : Plane → ℂ} {F : Plane → ℝ → ℂ}
    {ξ : Plane} (hμ : (μ ξ).re ≤ -2 * c * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hF : ∀ᵐ s ∂volume, s ∈ Icc 0 T → (1 + ‖ξ‖) ^ k * ‖F ξ s‖ ≤ M * fbSplitWeight c T ε₁ ε₂ ξ s) :
    (1 + ‖ξ‖) ^ k *
        ‖∫ s in (0 : ℝ)..t, cexp (μ ξ * (t - s)) * ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * F ξ s‖ ≤
      (M / c) * fbSplitWeight c T ε₁ ε₂ ξ t := by
  let r : ℝ := ‖ξ‖ + σ * ‖ξ‖ ^ 2; have hr : 0 ≤ r := by positivity
  have hpow := pow_pos_xi ξ k
  let g : ℝ → ℝ := fun s ↦ (M / (1 + ‖ξ‖) ^ k) * (rexp (-2 * c * r * (t - s)) * r *
    fbSplitWeight c T ε₁ ε₂ ξ s)
  have hg_int : IntervalIntegrable g volume 0 t := by
    dsimp [g]; simp_rw [fbSplitWeight_apply]
    exact (by fun_prop : Continuous _).intervalIntegrable 0 t
  have hae : ∀ᵐ s ∂volume, s ∈ Ioc 0 t →
      ‖cexp (μ ξ * (t - s)) * ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * F ξ s‖ ≤ g s := by
    filter_upwards [hF] with s hs hmem
    have hexp : ‖cexp (μ ξ * (t - s))‖ ≤ rexp (-2 * c * r * (t - s)) :=
      (Complex.norm_exp _).trans_le (Real.exp_le_exp.mpr ((by simp [Complex.mul_re] :
        (μ ξ * ((t : ℂ) - s)).re = (μ ξ).re * (t - s)).trans_le
        (mul_le_mul_of_nonneg_right hμ (sub_nonneg.mpr hmem.2))))
    have hFs : ‖F ξ s‖ ≤ (M / (1 + ‖ξ‖) ^ k) * fbSplitWeight c T ε₁ ε₂ ξ s := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hpow]; exact hs ⟨hmem.1.le, hmem.2.trans ht.2⟩
    change ‖cexp (μ ξ * (t - s)) * ((r : ℝ) : ℂ) * F ξ s‖ ≤ g s
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hexp hr) hFs (norm_nonneg _)
      (by positivity)).trans_eq (by dsimp [g]; ring)
  have h1d := mul_le_mul_of_nonneg_left (forward_duhamel_1d_le (T := T) (ε₁ := ε₁) (ε₂ := ε₂)
    (r := r) hc hε₁ hε₂ (mul_nonneg hc.le (norm_nonneg ξ))
    (by nlinarith [mul_nonneg hc.le (mul_nonneg hσ (sq_nonneg ‖ξ‖))]) ht) hM
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le ht.1 hae hg_int)
    hpow.le).trans ?_
  rw [show (1 + ‖ξ‖) ^ k * (∫ s in (0 : ℝ)..t, g s) = M * ∫ s in (0 : ℝ)..t,
      rexp (-2 * c * r * (t - s)) * r *
        (ε₁ * rexp (-(c * ‖ξ‖) * s) + ε₂ * rexp (-(c * ‖ξ‖) * (T - s))) by
    dsimp [g]; rw [intervalIntegral.integral_const_mul, ← mul_assoc, div_eq_mul_inv,
      mul_left_comm, mul_inv_cancel₀ hpow.ne', mul_one]
    exact congrArg (M * ·) (intervalIntegral.integral_congr fun s _ ↦ by
      rw [fbSplitWeight_apply]; ring_nf)]
  exact h1d.trans_eq (by rw [fbSplitWeight_apply]; ring_nf)
/-- Backward viscous/inviscid Duhamel preservation of `fbSplitWeight` with factor $1 / c$. -/
theorem backwardDuhamel_fbSplitWeight_le {c T σ ε₁ ε₂ M : ℝ} (hc : 0 < c) (hσ : 0 ≤ σ)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hM : 0 ≤ M) {k : ℕ} {μ : Plane → ℂ} {F : Plane → ℝ → ℂ}
    {ξ : Plane} (hμ : 2 * c * (‖ξ‖ + σ * ‖ξ‖ ^ 2) ≤ (μ ξ).re) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hF : ∀ᵐ s ∂volume, s ∈ Icc 0 T → (1 + ‖ξ‖) ^ k * ‖F ξ s‖ ≤ M * fbSplitWeight c T ε₁ ε₂ ξ s) :
    (1 + ‖ξ‖) ^ k *
        ‖∫ s in t..T, cexp (-(μ ξ) * (s - t)) * ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * F ξ s‖ ≤
      (M / c) * fbSplitWeight c T ε₁ ε₂ ξ t := by
  have hae_rev : ∀ᵐ u ∂volume, u ∈ Icc 0 T →
      (1 + ‖ξ‖) ^ k * ‖F ξ (T - u)‖ ≤ M * fbSplitWeight c T ε₂ ε₁ ξ u := by
    filter_upwards [(Measure.measurePreserving_sub_left volume T).quasiMeasurePreserving.ae hF]
      with u hu huT
    exact (hu ⟨sub_nonneg.mpr huT.2, by linarith [huT.1]⟩).trans_eq
      (by simp [fbSplitWeight_apply, sub_sub_cancel, add_comm])
  have h := forwardDuhamel_fbSplitWeight_le (c := c) (T := T) (σ := σ) (ε₁ := ε₂) (ε₂ := ε₁)
    (M := M) (k := k) (μ := -μ) (F := fun ν u ↦ F ν (T - u)) (ξ := ξ) hc hσ hε₂ hε₁ hM
    (by simp only [Pi.neg_apply, Complex.neg_re]; linarith)
    ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩ hae_rev
  have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦
    cexp (-(μ ξ) * (((T - t : ℝ) : ℂ) - u)) * ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * F ξ (T - u))
    T (a := t) (b := T)
  rw [sub_self] at hsub; simp only [Pi.neg_apply] at h
  rw [show (∫ s in t..T, cexp (-(μ ξ) * (s - t)) * ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * F ξ s) =
      ∫ u in (0 : ℝ)..(T - t), cexp (-(μ ξ) * (((T - t : ℝ) : ℂ) - u)) *
        ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * F ξ (T - u) by
    rw [← hsub]; exact intervalIntegral.integral_congr fun s _ ↦ by push_cast; ring_nf]
  exact h.trans_eq (by simp [fbSplitWeight_apply, sub_sub_cancel, add_comm])
/-- Pointwise weighted bound for the viscous/inviscid forward Duhamel operator ($\sigma \ge 0$). -/
theorem hasPointwiseWeightedBound_viscousForwardDuhamel {c T σ M : ℝ} (hc : 0 < c) (hσ : 0 ≤ σ)
    {k : ℕ} {μ : Plane → ℂ} {F : Plane → ℝ → ℂ}
    (hμ : ∀ ξ : Plane, (μ ξ).re ≤ -2 * c * (‖ξ‖ + σ * ‖ξ‖ ^ 2))
    (hF : HasPointwiseWeightedBound c T k F M) : HasPointwiseWeightedBound c T k
      (fun ξ t ↦ ∫ s in (0 : ℝ)..t, cexp (μ ξ * (t - s)) * ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * F ξ s)
      ((1 / c) * M) :=
  pwb_mk (mul_nonneg (by positivity) (pwb_nonneg hF)) fun t ht ξ ↦ (forwardDuhamel_fbSplitWeight_le
    (ε₁ := 1) (ε₂ := 1) hc hσ zero_le_one zero_le_one (pwb_nonneg hF) (hμ ξ) ht
    (Eventually.of_forall fun s hs ↦ by rw [fbSplitWeight_one_one]; exact pwb_le hF hs ξ)).trans_eq
    (by rw [fbSplitWeight_one_one]; ring)
/-- Pointwise weighted bound for the viscous/inviscid backward Duhamel operator ($\sigma \ge 0$). -/
theorem hasPointwiseWeightedBound_viscousBackwardDuhamel {c T σ M : ℝ} (hc : 0 < c) (hσ : 0 ≤ σ)
    {k : ℕ} {μ : Plane → ℂ} {F : Plane → ℝ → ℂ}
    (hμ : ∀ ξ : Plane, 2 * c * (‖ξ‖ + σ * ‖ξ‖ ^ 2) ≤ (μ ξ).re)
    (hF : HasPointwiseWeightedBound c T k F M) : HasPointwiseWeightedBound c T k
      (fun ξ t ↦ ∫ s in t..T, cexp (-(μ ξ) * (s - t)) * ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * F ξ s)
      ((1 / c) * M) :=
  pwb_mk (mul_nonneg (by positivity) (pwb_nonneg hF)) fun t ht ξ ↦ (backwardDuhamel_fbSplitWeight_le
    (ε₁ := 1) (ε₂ := 1) hc hσ zero_le_one zero_le_one (pwb_nonneg hF) (hμ ξ) ht
    (Eventually.of_forall fun s hs ↦ by rw [fbSplitWeight_one_one]; exact pwb_le hF hs ξ)).trans_eq
    (by rw [fbSplitWeight_one_one]; ring)
/-- Viscous forward Duhamel kernel bound in `weightedFourierNorm` with constant $1 / c$. -/
theorem weightedFourierNorm_viscousForwardDuhamel_le {c T σ : ℝ} (hc : 0 < c) (hσ : 0 ≤ σ) (k : ℕ)
    {μ : Plane → ℂ} (hμ_meas : AEStronglyMeasurable μ volume)
    (hμ : ∀ ξ : Plane, (μ ξ).re ≤ -2 * c * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) {F : Plane → ℝ → ℂ}
    (hFm : AEStronglyMeasurable (Function.uncurry F) (volume.prod (volume.restrict (Icc 0 T))))
    (hF : weightedFourierENorm c T k F < ⊤) :
    weightedFourierNorm c T k (fun ξ t ↦ ∫ s in (0 : ℝ)..t,
      cexp (μ ξ * (t - s)) * ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * F ξ s) ≤
      (1 / c) * weightedFourierNorm c T k F := by
  have hFn := weightedFourierNorm_nonneg c T k F
  refine weightedFourierNorm_le_of_ae_bound (by positivity)
    (fun t ht ↦ aestronglyMeasurable_forwardDuhamel hμ_meas (by fun_prop) hFm ht) fun t ht ↦ ?_
  filter_upwards [ae_ae_bound_of_weightedFourierENorm_lt_top hFm hF] with ξ hξ
  exact (forwardDuhamel_fbSplitWeight_le (ε₁ := 1) (ε₂ := 1) hc hσ zero_le_one zero_le_one hFn
    (hμ ξ) ht (by filter_upwards [hξ] with s hs hsT; rw [fbSplitWeight_one_one]; exact hs hsT)
    ).trans_eq (by rw [fbSplitWeight_one_one]; ring)
/-- Viscous backward Duhamel kernel bound in `weightedFourierNorm` with constant $1 / c$. -/
theorem weightedFourierNorm_viscousBackwardDuhamel_le {c T σ : ℝ} (hc : 0 < c) (hσ : 0 ≤ σ) (k : ℕ)
    {μ : Plane → ℂ} (hμ_meas : AEStronglyMeasurable μ volume)
    (hμ : ∀ ξ : Plane, 2 * c * (‖ξ‖ + σ * ‖ξ‖ ^ 2) ≤ (μ ξ).re) {F : Plane → ℝ → ℂ}
    (hFm : AEStronglyMeasurable (Function.uncurry F) (volume.prod (volume.restrict (Icc 0 T))))
    (hF : weightedFourierENorm c T k F < ⊤) :
    weightedFourierNorm c T k (fun ξ t ↦ ∫ s in t..T,
      cexp (-(μ ξ) * (s - t)) * ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * F ξ s) ≤
      (1 / c) * weightedFourierNorm c T k F := by
  have hFn := weightedFourierNorm_nonneg c T k F
  refine weightedFourierNorm_le_of_ae_bound (by positivity)
    (fun t ht ↦ aestronglyMeasurable_backwardDuhamel hμ_meas (by fun_prop) hFm ht) fun t ht ↦ ?_
  filter_upwards [ae_ae_bound_of_weightedFourierENorm_lt_top hFm hF] with ξ hξ
  exact (backwardDuhamel_fbSplitWeight_le (ε₁ := 1) (ε₂ := 1) hc hσ zero_le_one zero_le_one hFn
    (hμ ξ) ht (by filter_upwards [hξ] with s hs hsT; rw [fbSplitWeight_one_one]; exact hs hsT)
    ).trans_eq (by rw [fbSplitWeight_one_one]; ring)
/-- Forward Duhamel kernel bound for $\mathrm{Re}\,\mu(\xi) \le -2 c \|\xi\|$ with factor $1/c$. -/
theorem weightedFourierNorm_forwardDuhamel_le {c T : ℝ} (hc : 0 < c) (k : ℕ) {μ : Plane → ℂ}
    (hμ_meas : AEStronglyMeasurable μ volume) (hμ : ∀ ξ : Plane, (μ ξ).re ≤ -2 * c * ‖ξ‖)
    {F : Plane → ℝ → ℂ}
    (hFm : AEStronglyMeasurable (Function.uncurry F) (volume.prod (volume.restrict (Icc 0 T))))
    (hF : weightedFourierENorm c T k F < ⊤) : weightedFourierNorm c T k
      (fun ξ t ↦ ∫ s in (0 : ℝ)..t, cexp (μ ξ * (t - s)) * (‖ξ‖ : ℂ) * F ξ s) ≤
      (1 / c) * weightedFourierNorm c T k F := by
  simpa using weightedFourierNorm_viscousForwardDuhamel_le (σ := 0) hc le_rfl k hμ_meas
    (fun ξ ↦ by simpa using hμ ξ) hFm hF
/-- Backward Duhamel kernel bound for $\mathrm{Re}\,\mu(\xi) \ge 2 c \|\xi\|$ with factor $1/c$. -/
theorem weightedFourierNorm_backwardDuhamel_le {c T : ℝ} (hc : 0 < c) (k : ℕ) {μ : Plane → ℂ}
    (hμ_meas : AEStronglyMeasurable μ volume) (hμ : ∀ ξ : Plane, 2 * c * ‖ξ‖ ≤ (μ ξ).re)
    {F : Plane → ℝ → ℂ}
    (hFm : AEStronglyMeasurable (Function.uncurry F) (volume.prod (volume.restrict (Icc 0 T))))
    (hF : weightedFourierENorm c T k F < ⊤) : weightedFourierNorm c T k
      (fun ξ t ↦ ∫ s in t..T, cexp (-(μ ξ) * (s - t)) * (‖ξ‖ : ℂ) * F ξ s) ≤
      (1 / c) * weightedFourierNorm c T k F := by
  simpa using weightedFourierNorm_viscousBackwardDuhamel_le (σ := 0) hc le_rfl k hμ_meas
    (fun ξ ↦ by simpa using hμ ξ) hFm hF
/-- Real-exponential forward Duhamel kernel bound on $[0, T]$ with constant $1 / c$. -/
theorem weightedFourierNorm_forwardDuhamel_exp_le {c T : ℝ} (hc : 0 < c) (k : ℕ)
    {F : Plane → ℝ → ℂ}
    (hFm : AEStronglyMeasurable (Function.uncurry F) (volume.prod (volume.restrict (Icc 0 T))))
    (hF : weightedFourierENorm c T k F < ⊤) :
    weightedFourierNorm c T k (fun ξ t ↦ ∫ s in (0 : ℝ)..t,
      (Real.exp (-2 * c * ‖ξ‖ * (t - s)) * ‖ξ‖ : ℂ) * F ξ s) ≤
      (1 / c) * weightedFourierNorm c T k F := by
  refine (le_of_eq ?_).trans (weightedFourierNorm_forwardDuhamel_le (μ := fun ξ ↦
    ((-2 * c * ‖ξ‖ : ℝ) : ℂ)) hc k (by fun_prop) (fun ξ ↦ by simp) hFm hF)
  congr 1; ext ξ t; exact intervalIntegral.integral_congr fun s _ ↦ by push_cast; ring_nf
/-- Existence form of the real-exponential forward Duhamel kernel bound uniform in $T > 0$. -/
theorem exists_forwardDuhamel_exp_bound {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ K > 0, ∀ T > 0, ∀ F : Plane → ℝ → ℂ,
      AEStronglyMeasurable (Function.uncurry F) (volume.prod (volume.restrict (Icc 0 T))) →
      weightedFourierENorm c T k F < ⊤ → weightedFourierNorm c T k (fun ξ t ↦ ∫ s in (0 : ℝ)..t,
        (Real.exp (-2 * c * ‖ξ‖ * (t - s)) * ‖ξ‖ : ℂ) * F ξ s) ≤
        K * weightedFourierNorm c T k F :=
  ⟨1 / c, by positivity, fun _ _ _ hFm hF ↦ weightedFourierNorm_forwardDuhamel_exp_le hc k hFm hF⟩

/-! ### Physical-space $L^2$ and $L^\infty$ algebraic decay from `fbSplitWeight` -/

private abbrev expDivPow3 (c τ : ℝ) (ξ : Plane) : ℝ := rexp (-c * τ * ‖ξ‖) / (1 + ‖ξ‖) ^ 3
private theorem exp_neg_norm_le_div_pow_three (η : Plane) : rexp (-‖η‖) ≤ 27 / (1 + ‖η‖) ^ 3 := by
  have h1 : 1 + ‖η‖ / 3 ≤ rexp (‖η‖ / 3) := by linarith [Real.add_one_le_exp (‖η‖ / 3)]
  have h2 : (1 + ‖η‖ / 3) ^ 3 ≤ rexp ‖η‖ :=
    (pow_le_pow_left₀ (by positivity) h1 3).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
  have h3 : (1 + ‖η‖) ^ 3 ≤ 27 * rexp ‖η‖ :=
    ((pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg η] : 1 + ‖η‖ ≤
      3 * (1 + ‖η‖ / 3)) 3).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [le_div_iff₀ (pow_pos_xi η 3)]; exact (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    ).trans_eq (by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])
private theorem integrable_and_memLp_exp_neg_norm :
    Integrable (fun η : Plane ↦ rexp (-‖η‖)) volume ∧
      MemLp (fun η : Plane ↦ rexp (-‖η‖)) 2 volume := by
  have hm : AEStronglyMeasurable (fun η : Plane ↦ rexp (-‖η‖)) volume := by fun_prop
  have hbd : ∀ᵐ η ∂volume, ‖rexp (-‖η‖)‖ ≤ 27 * (1 / (1 + ‖η‖) ^ 3) := Eventually.of_forall fun η ↦
    by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_one_div]
      exact exp_neg_norm_le_div_pow_three η
  exact ⟨((integrable_inv_one_add_norm_pow (k := 3) le_rfl).const_mul 27).mono' hm hbd,
    MemLp.mono' ((memLp_two_inv_one_add_norm_pow (k := 3) (by omega)).const_mul 27) hm hbd⟩
private theorem reg_exp_div_pow_three {c τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) :
    AEStronglyMeasurable (expDivPow3 c τ) volume ∧ Integrable (expDivPow3 c τ) volume ∧
      MemLp (expDivPow3 c τ) 2 volume ∧ ∀ ξ : Plane, expDivPow3 c τ ξ ≤ 1 / (1 + ‖ξ‖) ^ 3 := by
  have hm : AEStronglyMeasurable (expDivPow3 c τ) volume :=
    (Continuous.div (by fun_prop) (by fun_prop) fun ξ ↦ (pow_pos_xi ξ 3).ne').aestronglyMeasurable
  have hle (ξ : Plane) : expDivPow3 c τ ξ ≤ 1 / (1 + ‖ξ‖) ^ 3 := div_le_div_of_nonneg_right
    (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le hτ, norm_nonneg ξ]))
    (pow_pos_xi ξ 3).le
  have hbd : ∀ᵐ ξ ∂volume, ‖expDivPow3 c τ ξ‖ ≤ 1 / (1 + ‖ξ‖) ^ 3 := Eventually.of_forall fun ξ ↦ by
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (pow_pos_xi ξ 3).le)]; exact hle ξ
  exact ⟨hm, (integrable_inv_one_add_norm_pow (k := 3) le_rfl).mono' hm hbd,
    MemLp.mono' (memLp_two_inv_one_add_norm_pow (k := 3) (by omega)) hm hbd, hle⟩
/-- Explicit positive constant governing physical-space $L^\infty$ decay from `fbSplitWeight`. -/
def splitDecayInfConst (c : ℝ) : ℝ :=
  4 * ((∫ ξ : Plane, 1 / (1 + ‖ξ‖) ^ 3) + (∫ η : Plane, Real.exp (-‖η‖)) / c ^ 2)
/-- Strict positivity of `splitDecayInfConst c` for $c > 0$. -/
theorem splitDecayInfConst_pos {c : ℝ} (hc : 0 < c) : 0 < splitDecayInfConst c := by
  have := integral_inv_one_add_norm_pow_pos (k := 3) le_rfl
  have : 0 ≤ ∫ η : Plane, rexp (-‖η‖) := integral_nonneg fun η ↦ (Real.exp_pos (-‖η‖)).le
  rw [splitDecayInfConst]; positivity
private theorem integral_exp_div_pow_three_le {c τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) :
    (∫ ξ : Plane, expDivPow3 c τ ξ) ≤ splitDecayInfConst c / (1 + τ) ^ 2 := by
  obtain ⟨_, hint_ker, _, hle_ker⟩ := reg_exp_div_pow_three hc hτ
  have hIexp_nn : 0 ≤ ∫ η : Plane, rexp (-‖η‖) := integral_nonneg fun η ↦ (Real.exp_pos (-‖η‖)).le
  have hI3_pos := integral_inv_one_add_norm_pow_pos (k := 3) le_rfl
  rcases le_or_gt τ 1 with hle | hgt
  · have hmono := integral_mono hint_ker (integrable_inv_one_add_norm_pow (k := 3) le_rfl) hle_ker
    rw [le_div_iff₀ (by positivity), splitDecayInfConst]
    nlinarith [show (1 + τ) ^ 2 ≤ 4 by nlinarith, div_nonneg hIexp_nn (sq_pos_of_pos hc).le]
  · have hR : 0 < c * τ := by positivity
    have hscale := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Plane))
      (fun η : Plane ↦ rexp (-‖η‖)) (c * τ) (hR := hR.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hscale
    have hmono : (∫ ξ : Plane, expDivPow3 c τ ξ) ≤ ∫ ξ : Plane, rexp (-‖(c * τ) • ξ‖) :=
      integral_mono hint_ker ((integrable_comp_smul_iff (volume : Measure Plane)
        (fun η : Plane ↦ rexp (-‖η‖)) hR.ne').mpr integrable_and_memLp_exp_neg_norm.1) fun ξ ↦ by
        rw [norm_smul, Real.norm_of_nonneg hR.le, show -(c * τ * ‖ξ‖) = -c * τ * ‖ξ‖ by ring]
        exact div_le_self (Real.exp_pos _).le (one_le_pow₀ (by linarith [norm_nonneg ξ]))
    rw [hscale] at hmono; rw [le_div_iff₀ (by positivity), splitDecayInfConst]
    have hstep : ((c * τ) ^ 2)⁻¹ * (∫ η : Plane, rexp (-‖η‖)) * (1 + τ) ^ 2 ≤
        4 * ((∫ η : Plane, rexp (-‖η‖)) / c ^ 2) :=
      (mul_le_mul_of_nonneg_left (by nlinarith : (1 + τ) ^ 2 ≤ 4 * τ ^ 2)
        (by positivity)).trans_eq (by field_simp [hc.ne', (zero_lt_one.trans hgt).ne'])
    linarith [mul_le_mul_of_nonneg_right hmono (sq_nonneg (1 + τ))]
private theorem integrable_of_fbSplitWeight {c T ε₁ ε₂ : ℝ} (hc : 0 < c) (hε₁ : 0 ≤ ε₁)
    (hε₂ : 0 ≤ ε₂) {F : Plane → ℝ → ℂ} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hFm : AEStronglyMeasurable (fun ξ ↦ F ξ t) volume)
    (hF : ∀ ξ : Plane, (1 + ‖ξ‖) ^ 3 * ‖F ξ t‖ ≤ fbSplitWeight c T ε₁ ε₂ ξ t) :
    Integrable (fun ξ ↦ F ξ t) volume :=
  ((integrable_inv_one_add_norm_pow (k := 3) le_rfl).const_mul (ε₁ + ε₂)).mono' hFm
    (Eventually.of_forall fun ξ ↦ by
      rw [mul_one_div, le_div_iff₀' (pow_pos_xi ξ 3)]
      have he1 := Real.exp_le_one_iff.mpr
        (by nlinarith [mul_nonneg hc.le ht.1, norm_nonneg ξ] : -c * ‖ξ‖ * t ≤ 0)
      have he2 := Real.exp_le_one_iff.mpr
        (by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr ht.2), norm_nonneg ξ] :
          -c * ‖ξ‖ * (T - t) ≤ 0)
      nlinarith [hF ξ, fbSplitWeight_apply c T ε₁ ε₂ ξ t])
/-- Pointwise spatial decay of `fourierInvHat (F · t)` from `fbSplitWeight` ($c > 0$). -/
theorem norm_fourierInvHat_le_of_fbSplitWeight {c T ε₁ ε₂ : ℝ} (hc : 0 < c) (hε₁ : 0 ≤ ε₁)
    (hε₂ : 0 ≤ ε₂) {F : Plane → ℝ → ℂ} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hFm : AEStronglyMeasurable (fun ξ ↦ F ξ t) volume)
    (hF : ∀ ξ : Plane, (1 + ‖ξ‖) ^ 3 * ‖F ξ t‖ ≤ fbSplitWeight c T ε₁ ε₂ ξ t) (x : Plane) :
    ‖fourierInvHat (fun ξ ↦ F ξ t) x‖ ≤
      splitDecayInfConst c * (ε₁ / (1 + t) ^ 2 + ε₂ / (1 + T - t) ^ 2) := by
  let g₁ : Plane → ℝ := fun ν ↦ ε₁ * expDivPow3 c t ν
  let g₂ : Plane → ℝ := fun ν ↦ ε₂ * expDivPow3 c (T - t) ν
  have hg₁ : Integrable g₁ volume := (reg_exp_div_pow_three hc ht.1).2.1.const_mul ε₁
  have hg₂ : Integrable g₂ volume :=
    (reg_exp_div_pow_three hc (sub_nonneg.mpr ht.2)).2.1.const_mul ε₂
  have hpt (ξ : Plane) : ‖F ξ t‖ ≤ g₁ ξ + g₂ ξ := by
    have h1 := (le_div_iff₀' (pow_pos_xi ξ 3)).mpr (hF ξ); rw [fbSplitWeight_apply] at h1
    exact h1.trans_eq (by dsimp [g₁, g₂, expDivPow3]; rw [show -c * ‖ξ‖ * t = -c * t * ‖ξ‖ by ring,
      show -c * ‖ξ‖ * (T - t) = -c * (T - t) * ‖ξ‖ by ring]; ring)
  have hmono := integral_mono (integrable_of_fbSplitWeight hc hε₁ hε₂ ht hFm hF).norm
    (hg₁.add hg₂) hpt
  rw [Pi.add_def, integral_add hg₁ hg₂, show ∫ ξ, g₁ ξ = ε₁ * ∫ ξ, expDivPow3 c t ξ from
    integral_const_mul _ _, show ∫ ξ, g₂ ξ = ε₂ * ∫ ξ, expDivPow3 c (T - t) ξ from
    integral_const_mul _ _] at hmono
  exact ((norm_fourierInvHat_le x).trans hmono).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (integral_exp_div_pow_three_le hc ht.1) hε₁)
    (mul_le_mul_of_nonneg_left (integral_exp_div_pow_three_le hc (sub_nonneg.mpr ht.2)) hε₂)
    ).trans_eq (by ring))
/-- Physical-space $L^\infty(\mathbb{R}^2)$ decay of `fourierInvHat` from `fbSplitWeight`. -/
theorem lpInfNorm_fourierInvHat_le_of_fbSplitWeight {c T ε₁ ε₂ : ℝ} (hc : 0 < c) (hε₁ : 0 ≤ ε₁)
    (hε₂ : 0 ≤ ε₂) {F : Plane → ℝ → ℂ} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hFm : AEStronglyMeasurable (fun ξ ↦ F ξ t) volume)
    (hF : ∀ ξ : Plane, (1 + ‖ξ‖) ^ 3 * ‖F ξ t‖ ≤ fbSplitWeight c T ε₁ ε₂ ξ t) :
    lpInfNorm (fourierInvHat (fun ξ ↦ F ξ t)) ≤
      splitDecayInfConst c * (ε₁ / (1 + t) ^ 2 + ε₂ / (1 + T - t) ^ 2) := by
  have hB : 0 ≤ splitDecayInfConst c * (ε₁ / (1 + t) ^ 2 + ε₂ / (1 + T - t) ^ 2) :=
    mul_nonneg (splitDecayInfConst_pos hc).le
      (add_nonneg (div_nonneg hε₁ (sq_nonneg _)) (div_nonneg hε₂ (sq_nonneg _)))
  rw [lpInfNorm_def, eLpNorm_exponent_top
    (continuous_fourierInvHat (integrable_of_fbSplitWeight hc hε₁ hε₂ ht hFm hF)
      ).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
    (Eventually.of_forall fun x ↦ norm_fourierInvHat_le_of_fbSplitWeight hc hε₁ hε₂ ht hFm
      hF x))).trans_eq (ENNReal.toReal_ofReal hB)
/-- Explicit positive constant governing physical-space $L^2$ decay from `fbSplitWeight`. -/
def splitDecayTwoConst (c : ℝ) : ℝ :=
  4 * Real.pi * (1 + (eLpNorm (fun ξ : Plane ↦ 1 / (1 + ‖ξ‖) ^ 3) 2 volume).toReal +
    (eLpNorm (fun η : Plane ↦ Real.exp (-‖η‖)) 2 volume).toReal / c)
/-- Strict positivity of `splitDecayTwoConst c` for $c > 0$. -/
theorem splitDecayTwoConst_pos {c : ℝ} (hc : 0 < c) : 0 < splitDecayTwoConst c := by
  have : 0 ≤ (eLpNorm (fun ξ : Plane ↦ 1 / (1 + ‖ξ‖) ^ 3) 2 volume).toReal := ENNReal.toReal_nonneg
  have : 0 ≤ (eLpNorm (fun η : Plane ↦ rexp (-‖η‖)) 2 volume).toReal := ENNReal.toReal_nonneg
  rw [splitDecayTwoConst]; positivity
private theorem toReal_eLpNorm_two_exp_div_le {c τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) :
    2 * Real.pi * (eLpNorm (expDivPow3 c τ) 2 volume).toReal ≤ splitDecayTwoConst c / (1 + τ) := by
  obtain ⟨hker_m, _, _, hle_ker⟩ := reg_exp_div_pow_three hc hτ
  let A := (eLpNorm (fun ξ : Plane ↦ 1 / (1 + ‖ξ‖) ^ 3) 2 volume).toReal
  let B := (eLpNorm (fun η : Plane ↦ rexp (-‖η‖)) 2 volume).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg; have hB : 0 ≤ B := ENNReal.toReal_nonneg
  rcases le_or_gt τ 1 with hle | hgt
  · have hmono : (eLpNorm (expDivPow3 c τ) 2 volume).toReal ≤ A := ENNReal.toReal_mono
      (memLp_two_inv_one_add_norm_pow (k := 3) (by omega)).ne (eLpNorm_mono hker_m fun ξ ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (pow_pos_xi ξ 3).le),
          Real.norm_of_nonneg (div_nonneg zero_le_one (pow_pos_xi ξ 3).le)]; exact hle_ker ξ)
    have h0 : 0 ≤ (eLpNorm (expDivPow3 c τ) 2 volume).toReal := ENNReal.toReal_nonneg
    have hquad : (eLpNorm (expDivPow3 c τ) 2 volume).toReal * (1 + τ) ≤ 2 * (1 + A + B / c) := by
      nlinarith [div_nonneg hB hc.le]
    rw [le_div_iff₀ (by linarith), splitDecayTwoConst]
    exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hquad
      (by positivity : 0 ≤ 2 * Real.pi)).trans_eq (by ring))
  · have hct : 0 < c * τ := mul_pos hc (zero_lt_one.trans hgt)
    have hscale := Measure.eLpNorm_comp_inv_smul (volume : Measure Plane)
      (fun η : Plane ↦ rexp (-‖η‖)) (inv_ne_zero hct.ne') 2
    rw [finrank_euclideanSpace_fin, show |(c * τ)⁻¹| ^ (((2 : ℕ) : ℝ) / (2 : ℝ≥0∞).toReal) =
      (c * τ)⁻¹ by rw [Nat.cast_ofNat, ENNReal.toReal_ofNat, div_self two_ne_zero, Real.rpow_one,
        abs_of_pos (inv_pos.mpr hct)], inv_inv] at hscale
    have hm_dil : eLpNorm (fun ξ : Plane ↦ rexp (-‖(c * τ) • ξ‖)) 2 volume < ⊤ := by
      rw [hscale]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top integrable_and_memLp_exp_neg_norm.2
    have hmono : (eLpNorm (expDivPow3 c τ) 2 volume).toReal ≤ (c * τ)⁻¹ * B :=
      (ENNReal.toReal_mono hm_dil.ne (eLpNorm_mono hker_m fun ξ ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (pow_pos_xi ξ 3).le),
          Real.norm_of_nonneg (Real.exp_pos _).le, norm_smul, Real.norm_of_nonneg hct.le,
          show -(c * τ * ‖ξ‖) = -c * τ * ‖ξ‖ by ring]
        exact div_le_self (Real.exp_pos _).le (one_le_pow₀ (by linarith [norm_nonneg ξ])))
        ).trans_eq (by rw [hscale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)])
    rw [le_div_iff₀ (by linarith), splitDecayTwoConst]
    have hstep : 2 * Real.pi * ((c * τ)⁻¹ * B) * (1 + τ) ≤ 4 * Real.pi * (B / c) :=
      (mul_le_mul_of_nonneg_left (by linarith : 1 + τ ≤ 2 * τ) (by positivity)).trans_eq
        (by field_simp [hc.ne', (zero_lt_one.trans hgt).ne']; ring)
    have hmono' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2 * Real.pi)) (by linarith : 0 ≤ 1 + τ)
    nlinarith [Real.pi_pos]
/-- Physical-space $L^2(\mathbb{R}^2)$ decay of `fourierInvHat` from `fbSplitWeight` ($c > 0$). -/
theorem lpTwoNorm_fourierInvHat_le_of_fbSplitWeight {c T ε₁ ε₂ : ℝ} (hc : 0 < c) (hε₁ : 0 ≤ ε₁)
    (hε₂ : 0 ≤ ε₂) {F : Plane → ℝ → ℂ} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hFm : AEStronglyMeasurable (fun ξ ↦ F ξ t) volume)
    (hF : ∀ ξ : Plane, (1 + ‖ξ‖) ^ 3 * ‖F ξ t‖ ≤ fbSplitWeight c T ε₁ ε₂ ξ t) :
    lpTwoNorm (fourierInvHat (fun ξ ↦ F ξ t)) ≤
      splitDecayTwoConst c * (ε₁ / (1 + t) + ε₂ / (1 + T - t)) := by
  let w₁ := expDivPow3 c t; let w₂ := expDivPow3 c (T - t)
  have hm₁ : MemLp w₁ 2 volume := (reg_exp_div_pow_three hc ht.1).2.2.1
  have hm₂ : MemLp w₂ 2 volume := (reg_exp_div_pow_three hc (sub_nonneg.mpr ht.2)).2.2.1
  have hpt (ξ : Plane) : ‖F ξ t‖ ≤ (ε₁ • w₁ + ε₂ • w₂) ξ := by
    have h1 := (le_div_iff₀' (pow_pos_xi ξ 3)).mpr (hF ξ)
    rw [fbSplitWeight_apply] at h1; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact h1.trans_eq (by dsimp [w₁, w₂, expDivPow3]; rw [show -c * ‖ξ‖ * t = -c * t * ‖ξ‖ by ring,
      show -c * ‖ξ‖ * (T - t) = -c * (T - t) * ‖ξ‖ by ring]; ring)
  have hmF : MemLp (fun ξ ↦ F ξ t) 2 volume :=
    MemLp.mono' ((hm₁.const_smul ε₁).add (hm₂.const_smul ε₂)) hFm (Eventually.of_forall hpt)
  rw [lpTwoNorm_def, eLpNorm_fourierInvHat_two (integrable_of_fbSplitWeight hc hε₁ hε₂ ht hFm hF)
    hmF, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hle_sum : (eLpNorm (fun ξ ↦ F ξ t) 2 volume).toReal ≤
      ε₁ * (eLpNorm w₁ 2 volume).toReal + ε₂ * (eLpNorm w₂ 2 volume).toReal := by
    refine (ENNReal.toReal_mono (ENNReal.add_lt_top.mpr
      ⟨hm₁.const_smul ε₁, hm₂.const_smul ε₂⟩).ne ((eLpNorm_mono hFm fun ξ ↦
        (hpt ξ).trans (le_abs_self _)).trans (eLpNorm_add_le (f := ε₁ • w₁) (g := ε₂ • w₂)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2)))).trans_eq ?_
    rw [ENNReal.toReal_add (hm₁.const_smul ε₁).ne (hm₂.const_smul ε₂).ne, eLpNorm_const_smul,
      eLpNorm_const_smul, ENNReal.toReal_mul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal hε₁,
      Real.eNorm_eq_ofReal hε₂, ENNReal.toReal_ofReal hε₁, ENNReal.toReal_ofReal hε₂]
  have hmul := mul_le_mul_of_nonneg_left hle_sum (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have hb₁ := mul_le_mul_of_nonneg_left (toReal_eLpNorm_two_exp_div_le hc ht.1) hε₁
  have hb₂ := mul_le_mul_of_nonneg_left (toReal_eLpNorm_two_exp_div_le hc (sub_nonneg.mpr ht.2)) hε₂
  exact hmul.trans ((by linarith : 2 * Real.pi * (ε₁ * (eLpNorm w₁ 2 volume).toReal +
    ε₂ * (eLpNorm w₂ 2 volume).toReal) ≤ ε₁ * (splitDecayTwoConst c / (1 + t)) +
    ε₂ * (splitDecayTwoConst c / (1 + (T - t)))).trans_eq (by ring))

/-! ### Complete weighted Fourier Banach space and `WeightedFourierPair` -/

/-- Closed submodule of $\ell^\infty(\mathbb{R}^2, C_b([0, T], E))$ with measurable $\xi$-slices. -/
def weightedFourierSubmodule (_c T : ℝ) (_k : ℕ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : Submodule ℝ (lp (fun _ : Plane ↦ Icc (0 : ℝ) T →ᵇ E) ∞) where
  carrier := {g | ∀ t : Icc (0 : ℝ) T, AEStronglyMeasurable (fun ξ : Plane ↦ g ξ t) volume}
  zero_mem' _ := aestronglyMeasurable_const
  add_mem' hg hh t := (hg t).add (hh t)
  smul_mem' r _ hg t := (hg t).const_smul r
private theorem isClosed_weightedFourierSubmodule (c T : ℝ) (k : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : IsClosed
      (weightedFourierSubmodule c T k E : Set (lp (fun _ : Plane ↦ Icc (0 : ℝ) T →ᵇ E) ∞)) :=
  IsSeqClosed.isClosed fun u g hu hg t ↦ aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ hu n t)
    (Eventually.of_forall fun ξ ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg ε hε
      refine ⟨N, fun n hn ↦ lt_of_le_of_lt ?_ (hN n hn)⟩
      simpa [dist_eq_norm] using (BoundedContinuousFunction.norm_coe_le_norm ((u n - g) ξ) t).trans
        (lp.norm_apply_le_norm ENNReal.top_ne_zero (u n - g) ξ))
/-- Banach space of forward-backward weighted Fourier profiles on $\mathbb{R}^2 \times [0, T]$. -/
abbrev WeightedFourierSpace (c T : ℝ) (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Type _ := ↥(weightedFourierSubmodule c T k E)

namespace WeightedFourierSpace
variable {c T : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Completeness of `WeightedFourierSpace` when the fiber `E` is complete. -/
scoped instance instCompleteSpace [CompleteSpace E] :
    CompleteSpace (WeightedFourierSpace c T k E) :=
  (isClosed_weightedFourierSubmodule c T k E).completeSpace_coe
/-- Underlying un-normalized frequency-time profile $\mathbb{R}^2 \to \mathbb{R} \to E$. -/
def toFun (p : WeightedFourierSpace c T k E) (ξ : Plane) (t : ℝ) : E :=
  if ht : t ∈ Icc 0 T then (fbDecayWeight c T ξ t / (1 + ‖ξ‖) ^ k) • (p.1 ξ ⟨t, ht⟩) else 0
theorem toFun_def (p : WeightedFourierSpace c T k E) (ξ : Plane) (t : ℝ) :
    p.toFun ξ t =
      if ht : t ∈ Icc 0 T then (fbDecayWeight c T ξ t / (1 + ‖ξ‖) ^ k) • (p.1 ξ ⟨t, ht⟩)
      else 0 := by rfl
@[simp] theorem toFun_eq_zero_of_not_mem (p : WeightedFourierSpace c T k E) (ξ : Plane) {t : ℝ}
    (ht : t ∉ Icc 0 T) : p.toFun ξ t = 0 := dite_eq_right_iff.mpr fun h ↦ absurd h ht
/-- Underlying profile of `0`. -/
@[simp] theorem zero_toFun : (0 : WeightedFourierSpace c T k E).toFun = 0 := by
  ext ξ t; by_cases ht : t ∈ Icc 0 T <;> simp [toFun, ht]
/-- Underlying profile of `p + q`. -/
@[simp] theorem add_toFun (p q : WeightedFourierSpace c T k E) :
    (p + q).toFun = p.toFun + q.toFun := by
  ext ξ t; by_cases ht : t ∈ Icc 0 T <;> simp [toFun, ht, smul_add]
/-- Underlying profile of `p - q`. -/
@[simp] theorem sub_toFun (p q : WeightedFourierSpace c T k E) :
    (p - q).toFun = p.toFun - q.toFun := by
  ext ξ t; by_cases ht : t ∈ Icc 0 T <;> simp [toFun, ht, smul_sub]
/-- Underlying profile of `r • p`. -/
@[simp] theorem smul_toFun (r : ℝ) (p : WeightedFourierSpace c T k E) :
    (r • p).toFun = r • p.toFun := by
  ext ξ t; by_cases ht : t ∈ Icc 0 T
  · simpa [toFun, ht] using smul_comm (fbDecayWeight c T ξ t / (1 + ‖ξ‖) ^ k) r (p.1 ξ ⟨t, ht⟩)
  · simp [toFun, ht]
/-- Time continuity on $[0, T]$ of `p.toFun ξ` at every frequency $\xi \in \mathbb{R}^2$. -/
theorem continuousOn_time (p : WeightedFourierSpace c T k E) (ξ : Plane) :
    ContinuousOn (p.toFun ξ) (Icc 0 T) :=
  continuousOn_iff_continuous_domRestrict.mpr <| Continuous.congr
    (Continuous.smul ((by simp_rw [fbDecayWeight_def]; fun_prop :
      Continuous fun x : Icc (0 : ℝ) T ↦ fbDecayWeight c T ξ x.1).div_const ((1 + ‖ξ‖) ^ k))
      (p.1 ξ).continuous) fun x ↦ by simp [toFun, x.2]
/-- Frequency measurability of `p.toFun · t` for every $t \in [0, T]$. -/
theorem aestronglyMeasurable_freq (p : WeightedFourierSpace c T k E) (t : ℝ) (ht : t ∈ Icc 0 T) :
    AEStronglyMeasurable (fun ξ ↦ p.toFun ξ t) volume := by
  simp only [toFun, ht, ↓reduceDIte]
  exact ((continuous_fbDecayWeight c T t).div (by fun_prop) fun ξ ↦
    (pow_pos_xi ξ k).ne').aestronglyMeasurable.smul (p.2 ⟨t, ht⟩)
/-- Exact `HasPointwiseWeightedBound` attained by `‖p‖`. -/
theorem hasPointwiseWeightedBound_norm (p : WeightedFourierSpace c T k E) :
    HasPointwiseWeightedBound c T k p.toFun ‖p‖ :=
  pwb_mk (norm_nonneg p) fun t ht ξ ↦ by
    have hp := pow_pos_xi ξ k; have hw := fbDecayWeight_pos c T ξ t
    simp only [toFun, ht, ↓reduceDIte, norm_smul, Real.norm_of_nonneg (div_nonneg hw.le hp.le)]
    rw [← mul_assoc, div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hp.ne', mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right ((BoundedContinuousFunction.norm_coe_le_norm (p.1 ξ) ⟨t, ht⟩
      ).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero p.1 ξ)) hw.le
/-- Upper bound on `‖p‖` from any `HasPointwiseWeightedBound` on `p.toFun`. -/
theorem norm_le_of_bound (p : WeightedFourierSpace c T k E) {M : ℝ}
    (h : HasPointwiseWeightedBound c T k p.toFun M) : ‖p‖ ≤ M :=
  lp.norm_le_of_forall_le (pwb_nonneg h) fun ξ ↦
    (BoundedContinuousFunction.norm_le (pwb_nonneg h)).mpr fun ⟨t, ht⟩ ↦ by
      have hb := pwb_le h ht ξ; have hp := pow_pos_xi ξ k; have hw := fbDecayWeight_pos c T ξ t
      simp only [toFun, ht, ↓reduceDIte, norm_smul,
        Real.norm_of_nonneg (div_nonneg hw.le hp.le)] at hb
      rw [← mul_assoc, div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hp.ne', mul_one] at hb
      exact le_of_mul_le_mul_right (by rwa [mul_comm] at hb) hw
/-- Smart constructor extending a profile on $[0, T]$ by zero outside $[0, T]$. -/
def ofSlice (F : Plane → ℝ → E) (hcont : ∀ ξ : Plane, ContinuousOn (F ξ) (Icc 0 T))
    (hmeas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ F ξ t) volume) {M : ℝ}
    (hbdd : HasPointwiseWeightedBound c T k F M) : WeightedFourierSpace c T k E :=
  ⟨⟨fun ξ ↦ BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : Icc 0 T ↦ ((1 + ‖ξ‖) ^ k / fbDecayWeight c T ξ t.1) • F ξ t.1)
      (Continuous.smul ((continuous_const.div (by simp_rw [fbDecayWeight_def]; fun_prop)
        fun t ↦ (fbDecayWeight_pos c T ξ t.1).ne')) (continuousOn_iff_continuous_domRestrict.mp
        (hcont ξ))) M fun ⟨t, ht⟩ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (pow_pos_xi ξ k).le
          (fbDecayWeight_pos c T ξ t).le), div_mul_eq_mul_div,
          div_le_iff₀ (fbDecayWeight_pos c T ξ t)]; exact pwb_le hbdd ht ξ, by
    refine memℓp_infty_iff.mpr ⟨M, ?_⟩; rintro _ ⟨ξ, rfl⟩
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (pwb_nonneg hbdd) _⟩,
    fun ⟨t, ht⟩ ↦ (((continuous_const.add continuous_norm).pow k).div
      (continuous_fbDecayWeight c T t) fun ξ ↦ (fbDecayWeight_pos c T ξ t).ne'
      ).aestronglyMeasurable.smul (hmeas t ht)⟩
/-- Evaluation of `ofSlice` on $[0, T]$. -/
@[simp] theorem ofSlice_apply_of_mem (F : Plane → ℝ → E)
    (hcont : ∀ ξ : Plane, ContinuousOn (F ξ) (Icc 0 T))
    (hmeas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ F ξ t) volume) {M : ℝ}
    (hbdd : HasPointwiseWeightedBound c T k F M) (ξ : Plane) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (ofSlice F hcont hmeas hbdd).toFun ξ t = F ξ t := by
  simp only [toFun, ht, ↓reduceDIte, ofSlice, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  rw [smul_smul, div_mul_div_cancel₀ (pow_pos_xi ξ k).ne',
    div_self (fbDecayWeight_pos c T ξ t).ne', one_smul]
/-- Joint measurability of `p.toFun` on $\mathbb{R}^2 \times [0, T]$. -/
theorem aestronglyMeasurable_uncurry (p : WeightedFourierSpace c T k E) :
    AEStronglyMeasurable (Function.uncurry p.toFun) (volume.prod (volume.restrict (Icc 0 T))) :=
  aestronglyMeasurable_uncurry_of_continuousOn p.continuousOn_time p.aestronglyMeasurable_freq
/-- Finiteness of `weightedFourierENorm` for elements of `WeightedFourierSpace`. -/
theorem weightedFourierENorm_lt_top (p : WeightedFourierSpace c T k E) :
    weightedFourierENorm c T k p.toFun < ⊤ :=
  weightedFourierENorm_lt_top_of_pointwise p.aestronglyMeasurable_freq
    (hasPointwiseWeightedBound_norm p)
/-- Comparison `weightedFourierNorm c T k p.toFun ≤ ‖p‖`. -/
theorem weightedFourierNorm_le (p : WeightedFourierSpace c T k E) :
    weightedFourierNorm c T k p.toFun ≤ ‖p‖ :=
  weightedFourierNorm_le_of_pointwise p.aestronglyMeasurable_freq (hasPointwiseWeightedBound_norm p)
end WeightedFourierSpace

/-- Complete weighted Fourier Banach space for coupled $(\hat{\psi}, \widehat{\nabla \varphi})$
pairs in the $k = 3$ Japanese-bracket norm with $\ell^1$ product fiber norm. -/
abbrev WeightedFourierPair (c T : ℝ) : Type :=
  WeightedFourierSpace c T 3 (WithLp 1 (ℂ × ComplexPlane))
namespace WeightedFourierPair
/-- First component $\hat{\psi}$ of a `WeightedFourierPair`. -/
def psiHat {c T : ℝ} (p : WeightedFourierPair c T) (ξ : Plane) (t : ℝ) : ℂ := (p.toFun ξ t).ofLp.1
/-- Second component $\widehat{\nabla \varphi}$ of a `WeightedFourierPair`. -/
def gradPhiHat {c T : ℝ} (p : WeightedFourierPair c T) (ξ : Plane) (t : ℝ) : ComplexPlane :=
  (p.toFun ξ t).ofLp.2
/-- Pointwise sum bound on $(\|\hat{\psi}\| + \|\widehat{\nabla \varphi}\|)$ on $[0, T]$. -/
theorem pointwise_sum_le {c T : ℝ} (p : WeightedFourierPair c T) {t : ℝ} (ht : t ∈ Icc 0 T)
    (ξ : Plane) :
    (1 + ‖ξ‖) ^ 3 * (‖p.psiHat ξ t‖ + ‖p.gradPhiHat ξ t‖) ≤ ‖p‖ * fbDecayWeight c T ξ t := by
  have h := pwb_le (WeightedFourierSpace.hasPointwiseWeightedBound_norm p) ht ξ
  rwa [WithLp.prod_norm_eq_of_L1] at h
/-- Smart constructor assembling a `WeightedFourierPair` on $[0, T]$. -/
def mkPair {c T : ℝ} (ψ : Plane → ℝ → ℂ) (gφ : Plane → ℝ → ComplexPlane)
    (hψ_cont : ∀ ξ : Plane, ContinuousOn (ψ ξ) (Icc 0 T))
    (hgφ_cont : ∀ ξ : Plane, ContinuousOn (gφ ξ) (Icc 0 T))
    (hψ_meas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ ψ ξ t) volume)
    (hgφ_meas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ gφ ξ t) volume) {M₁ M₂ : ℝ}
    (hb₁ : HasPointwiseWeightedBound c T 3 ψ M₁) (hb₂ : HasPointwiseWeightedBound c T 3 gφ M₂) :
    WeightedFourierPair c T :=
  WeightedFourierSpace.ofSlice (fun ξ t ↦ WithLp.toLp 1 (ψ ξ t, gφ ξ t))
    (fun ξ ↦ (WithLp.prod_continuous_toLp 1 ℂ ComplexPlane).comp_continuousOn
      ((hψ_cont ξ).prodMk (hgφ_cont ξ)))
    (fun t ht ↦ (WithLp.prod_continuous_toLp 1 ℂ ComplexPlane).comp_aestronglyMeasurable
      ((hψ_meas t ht).prodMk (hgφ_meas t ht)))
    (pwb_mk (add_nonneg (pwb_nonneg hb₁) (pwb_nonneg hb₂)) fun t ht ξ ↦ by
      simp [WithLp.prod_norm_eq_of_L1]; linarith [pwb_le hb₁ ht ξ, pwb_le hb₂ ht ξ])
end WeightedFourierPair
section
open scoped WeightedFourierSpace
/-- Completeness of every closed ball `{p : WeightedFourierPair c T | dist p 0 ≤ R}`. -/
theorem isComplete_closedBall_weightedFourierPair (c T R : ℝ) :
    IsComplete {p : WeightedFourierPair c T | dist p 0 ≤ R} :=
  (Metric.isClosed_closedBall (x := (0 : WeightedFourierPair c T)) (ε := R)).isComplete
end

/-! ### Spatial real-analytic smoothing from exponential Fourier decay -/

private def embedPlaneCLM : Plane →L[ℝ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun j : Fin 2 ↦ Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) j)
private theorem abs_coord_le_norm_plane (ξ : Plane) (j : Fin 2) : |ξ j| ≤ ‖ξ‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg ξ)]
  refine Real.sqrt_le_sqrt ?_; rw [plane_norm_sq]; fin_cases j <;> simp [sq_nonneg]
private theorem re_tube_phase_le {δ : ℝ} (hδ : 0 ≤ δ) {z : Fin 2 → ℂ}
    (hz : ∀ j : Fin 2, |(z j).im| ≤ δ / 4) (ξ : Plane) :
    (((z 0 * (ξ 0 : ℂ) + z 1 * (ξ 1 : ℂ)) * I)).re ≤ (δ / 2) * ‖ξ‖ := by
  rw [show (((z 0 * (ξ 0 : ℂ) + z 1 * (ξ 1 : ℂ)) * I)).re =
    -(z 0).im * ξ 0 - (z 1).im * ξ 1 by simp [Complex.add_re, Complex.mul_re]; ring]
  have h0 : -(z 0).im * ξ 0 ≤ |(z 0).im| * |ξ 0| := (le_abs_self _).trans (by rw [abs_mul, abs_neg])
  have h1 : -(z 1).im * ξ 1 ≤ |(z 1).im| * |ξ 1| := (le_abs_self _).trans (by rw [abs_mul, abs_neg])
  have hc0 := mul_le_mul (hz 0) (abs_coord_le_norm_plane ξ 0) (abs_nonneg _) (by positivity)
  have hc1 := mul_le_mul (hz 1) (abs_coord_le_norm_plane ξ 1) (abs_nonneg _) (by positivity)
  linarith
/-- Spatial real-analyticity on $\mathbb{R}^2$ of `fourierInvHat F` from an integrable exponential
Fourier moment $e^{\delta \|\xi\|} \|F(\xi)\|$ ($\delta > 0$). -/
theorem analyticOnNhd_fourierInvHat {F : Plane → ℂ} (hF : Integrable F volume)
    (hδ : ∃ δ > 0, Integrable (fun ξ : Plane ↦ Real.exp (δ * ‖ξ‖) * ‖F ξ‖) volume) :
    AnalyticOnNhd ℝ (fourierInvHat F) Set.univ := by
  rcases hδ with ⟨δ, hδ_pos, hδ_int⟩
  let U : Set (Fin 2 → ℂ) := ⋂ j : Fin 2, {z : Fin 2 → ℂ | |(z j).im| < δ / 4}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun j ↦
    isOpen_lt (Complex.continuous_im.comp (continuous_apply j)).abs continuous_const
  let ker (z : Fin 2 → ℂ) (ξ : Plane) : ℂ := cexp ((z 0 * (ξ 0 : ℂ) + z 1 * (ξ 1 : ℂ)) * I) * F ξ
  let Φ (z : Fin 2 → ℂ) : ℂ := ∫ ξ : Plane, ker z ξ
  have hker_meas (z : Fin 2 → ℂ) : AEStronglyMeasurable (ker z) volume :=
    (by fun_prop : Continuous fun ξ : Plane ↦
      cexp ((z 0 * (ξ 0 : ℂ) + z 1 * (ξ 1 : ℂ)) * I)).aestronglyMeasurable.mul
      hF.aestronglyMeasurable
  have hker_le {z : Fin 2 → ℂ} (hz : ∀ j : Fin 2, |(z j).im| ≤ δ / 4) (ξ : Plane) :
      ‖ker z ξ‖ ≤ rexp ((δ / 2) * ‖ξ‖) * ‖F ξ‖ := by
    dsimp [ker]; rw [norm_mul, Complex.norm_exp]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (re_tube_phase_le hδ_pos.le hz ξ))
      (norm_nonneg _)
  have hhalf_le (ξ : Plane) : rexp ((δ / 2) * ‖ξ‖) * ‖F ξ‖ ≤ rexp (δ * ‖ξ‖) * ‖F ξ‖ :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg ξ])) (norm_nonneg _)
  have hΦ_cont : ContinuousOn Φ U := continuousOn_of_dominated (fun z _ ↦ hker_meas z)
    (fun z hz ↦ Eventually.of_forall fun ξ ↦
      (hker_le (fun j ↦ (mem_iInter.mp hz j).le) ξ).trans (hhalf_le ξ))
    hδ_int (Eventually.of_forall fun ξ ↦ (by fun_prop : Continuous (ker · ξ)).continuousOn)
  have hΦ_diff : ∀ z ∈ U, ∀ j : Fin 2,
      DifferentiableAt ℂ (fun w : ℂ ↦ Φ (Function.update z j w)) (z j) := fun z hz j ↦ by
    let r : ℝ := δ / 4 - |(z j).im|; have hr : 0 < r := sub_pos.mpr (mem_iInter.mp hz j)
    have hball_im : ∀ w ∈ ball (z j) r, ∀ i : Fin 2, |(Function.update z j w i).im| ≤ δ / 4 := by
      intro w hw i; by_cases hij : i = j
      · subst hij; rw [Function.update_self]
        have him := (abs_sub_abs_le_abs_sub w.im (z i).im).trans (Complex.abs_im_le_norm (w - z i))
        have hlt : ‖w - z i‖ < r := by simpa [dist_eq_norm] using hw
        dsimp [r] at hlt; linarith
      · rw [Function.update_of_ne hij]; exact (mem_iInter.mp hz i).le
    let dker (w : ℂ) (ξ : Plane) : ℂ := ((ξ j : ℂ) * I) * ker (Function.update z j w) ξ
    have hdker_bound : ∀ ξ : Plane, ∀ w ∈ ball (z j) r,
        ‖dker w ξ‖ ≤ (2 / δ) * (rexp (δ * ‖ξ‖) * ‖F ξ‖) := fun ξ w hw ↦ by
      have h1 := hker_le (hball_im w hw) ξ
      have h2 : ‖((ξ j : ℂ) * I)‖ ≤ ‖ξ‖ := by
        rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact abs_coord_le_norm_plane ξ j
      have hm := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ((δ / 2) * ‖ξ‖)] :
        (δ / 2) * ‖ξ‖ ≤ rexp ((δ / 2) * ‖ξ‖)) (Real.exp_pos ((δ / 2) * ‖ξ‖)).le
      rw [← Real.exp_add, show (δ / 2) * ‖ξ‖ + (δ / 2) * ‖ξ‖ = δ * ‖ξ‖ by ring] at hm
      have hexp : ‖ξ‖ * rexp ((δ / 2) * ‖ξ‖) ≤ (2 / δ) * rexp (δ * ‖ξ‖) :=
        (le_of_eq (by field_simp [hδ_pos.ne'])).trans
          (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 / δ))
      calc ‖dker w ξ‖
          = ‖((ξ j : ℂ) * I)‖ * ‖ker (Function.update z j w) ξ‖ := norm_mul _ _
        _ ≤ ‖ξ‖ * (rexp ((δ / 2) * ‖ξ‖) * ‖F ξ‖) :=
            mul_le_mul h2 h1 (norm_nonneg _) (norm_nonneg _)
        _ = (‖ξ‖ * rexp ((δ / 2) * ‖ξ‖)) * ‖F ξ‖ := (mul_assoc _ _ _).symm
        _ ≤ ((2 / δ) * rexp (δ * ‖ξ‖)) * ‖F ξ‖ :=
            mul_le_mul_of_nonneg_right hexp (norm_nonneg (F ξ))
        _ = (2 / δ) * (rexp (δ * ‖ξ‖) * ‖F ξ‖) := mul_assoc _ _ _
    have hderiv_ker : ∀ ξ : Plane, ∀ w ∈ ball (z j) r,
        HasDerivAt (fun w' ↦ ker (Function.update z j w') ξ) (dker w ξ) w := fun ξ w _ ↦ by
      fin_cases j
      · have hlin : HasDerivAt (fun w' : ℂ ↦ (w' * (ξ 0 : ℂ) + z 1 * (ξ 1 : ℂ)) * I)
            ((ξ 0 : ℂ) * I) w := by
          simpa using (((hasDerivAt_id w).mul_const (ξ 0 : ℂ)).add_const _).mul_const I
        exact (((hlin.cexp).mul_const (F ξ)).congr_deriv
          (by dsimp [dker, ker]; simp [Function.update_self]; ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by dsimp [ker]; simp [Function.update_self])
      · have hlin : HasDerivAt (fun w' : ℂ ↦ (z 0 * (ξ 0 : ℂ) + w' * (ξ 1 : ℂ)) * I)
            ((ξ 1 : ℂ) * I) w := by
          simpa using (((hasDerivAt_id w).mul_const (ξ 1 : ℂ)).const_add _).mul_const I
        exact (((hlin.cexp).mul_const (F ξ)).congr_deriv
          (by dsimp [dker, ker]; simp [Function.update_self]; ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by dsimp [ker]; simp [Function.update_self])
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds (z j) hr)
      (Eventually.of_forall fun w ↦ hker_meas (Function.update z j w))
      (hδ_int.mono' (hker_meas (Function.update z j (z j))) (Eventually.of_forall fun ξ ↦ by
        rw [Function.update_eq_self]
        exact (hker_le (fun i ↦ (mem_iInter.mp hz i).le) ξ).trans (hhalf_le ξ)))
      ((by fun_prop : Continuous fun ξ : Plane ↦ ((ξ j : ℂ) * I)).aestronglyMeasurable.mul
        (hker_meas (Function.update z j (z j))))
      (Eventually.of_forall hdker_bound) (hδ_int.const_mul (2 / δ))
      (Eventually.of_forall hderiv_ker)).2.differentiableAt
  have hΦ_ana : AnalyticOnNhd ℝ (Φ ∘ embedPlaneCLM) (embedPlaneCLM ⁻¹' U) :=
    ((hΦ_cont.analyticOnNhd_of_differentiableAt_update hU_open hΦ_diff).restrictScalars
      (𝕜 := ℝ)).compContinuousLinearMap
  have hpre : embedPlaneCLM ⁻¹' U = Set.univ := eq_univ_iff_forall.mpr fun x ↦
    mem_iInter.mpr fun j ↦ by
      change |(Complex.ofReal (x j)).im| < δ / 4; rw [Complex.ofReal_im, abs_zero]; positivity
  have hcomp_eq : Φ ∘ embedPlaneCLM = fourierInvHat F := by
    ext x; dsimp [Φ, ker, embedPlaneCLM]; rw [fourierInvHat_eq_integral]; congr 1; ext ξ
    rw [show ⟪x, ξ⟫_ℝ = x 0 * ξ 0 + x 1 * ξ 1 by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]]
    push_cast; rfl
  rwa [hpre, hcomp_eq] at hΦ_ana
/-- Spatial real-analyticity on $\mathbb{R}^2$ of `fourierInvHatReal F`. -/
theorem analyticOnNhd_fourierInvHatReal {F : Plane → ℂ} (hF : Integrable F volume)
    (hδ : ∃ δ > 0, Integrable (fun ξ : Plane ↦ Real.exp (δ * ‖ξ‖) * ‖F ξ‖) volume) :
    AnalyticOnNhd ℝ (fourierInvHatReal F) Set.univ := by
  rw [show fourierInvHatReal F = Complex.reCLM ∘ fourierInvHat F by
    ext; simp [fourierInvHatReal_apply]]
  exact fun x hx ↦ (Complex.reCLM.analyticAt _).comp (analyticOnNhd_fourierInvHat hF hδ x hx)
/-- Interior-time spatial real-analyticity on $\mathbb{R}^2$ of `fourierInvHat (F · t)`. -/
theorem analyticOnNhd_fourierInvHat_of_weightedFourierENorm_lt_top {c T : ℝ} (hc : 0 < c)
    {k : ℕ} (hk : 3 ≤ k) {F : Plane → ℝ → ℂ} (hF : weightedFourierENorm c T k F < ⊤)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : AnalyticOnNhd ℝ (fourierInvHat (fun ξ ↦ F ξ t)) Set.univ := by
  have ht_cc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
  refine analyticOnNhd_fourierInvHat (integrable_of_weightedFourierENorm_lt_top hc.le hk hF ht_cc)
    ⟨c * min t (T - t), mul_pos hc (lt_min ht.1 (sub_pos.mpr ht.2)),
      ((integrable_inv_one_add_norm_pow hk).const_mul (2 * weightedFourierNorm c T k F)).mono'
        (((by fun_prop : Continuous fun ξ : Plane ↦ rexp (c * min t (T - t) * ‖ξ‖)
          ).aestronglyMeasurable).mul
          (aestronglyMeasurable_of_weightedFourierENorm_lt_top hF ht_cc).norm) ?_⟩
  filter_upwards [ae_bound_of_weightedFourierENorm_lt_top hF ht_cc] with ξ hξ
  rw [Real.norm_of_nonneg (by positivity), mul_one_div, le_div_iff₀' (pow_pos_xi ξ k)]
  have hm := mul_nonneg hc.le (norm_nonneg ξ)
  have he1 := Real.exp_le_one_iff.mpr (by nlinarith [min_le_left t (T - t)] :
    c * min t (T - t) * ‖ξ‖ + (-c * ‖ξ‖ * t) ≤ 0)
  have he2 := Real.exp_le_one_iff.mpr (by nlinarith [min_le_right t (T - t)] :
    c * min t (T - t) * ‖ξ‖ + (-c * ‖ξ‖ * (T - t)) ≤ 0)
  have hw : rexp (c * min t (T - t) * ‖ξ‖) * fbDecayWeight c T ξ t ≤ 2 := by
    rw [fbDecayWeight_def, mul_add, ← Real.exp_add, ← Real.exp_add]; linarith
  rw [mul_left_comm]; exact (mul_le_mul_of_nonneg_left hξ (Real.exp_pos _).le).trans
    (by nlinarith [weightedFourierNorm_nonneg c T k F])
/-- Interior-time spatial real-analyticity on $\mathbb{R}^2$ of `fourierInvHatReal (F · t)`. -/
theorem analyticOnNhd_fourierInvHatReal_of_weightedFourierENorm_lt_top {c T : ℝ} (hc : 0 < c)
    {k : ℕ} (hk : 3 ≤ k) {F : Plane → ℝ → ℂ} (hF : weightedFourierENorm c T k F < ⊤)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : AnalyticOnNhd ℝ (fourierInvHatReal (fun ξ ↦ F ξ t)) Set.univ := by
  rw [show fourierInvHatReal (fun ξ ↦ F ξ t) = Complex.reCLM ∘ fourierInvHat (fun ξ ↦ F ξ t) by
    ext; simp [fourierInvHatReal_apply]]
  exact fun x hx ↦ (Complex.reCLM.analyticAt _).comp
    (analyticOnNhd_fourierInvHat_of_weightedFourierENorm_lt_top hc hk hF ht x hx)

end Papers.arxiv_2310_06449
