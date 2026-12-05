module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, Arvydas Karbonskis, Jonas
   Šiaulys, "Ruin probability for renewal risk models with neutral net profit condition",
   arXiv:2306.01502, https://arxiv.org/abs/2306.01502, DOI:
   https://doi.org/10.15388/namc.2023.28.33507. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.01502/README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2306_01502.Defs

import PaperLib.Probability.Renewal.IntegratedTail.Basic
import PaperLib.Probability.Renewal.IntegratedTail.Laplace
import PaperLib.Probability.Renewal.PollaczekKhinchine.Ruin
import Papers.arxiv_2306_01502.Concentration

/-!
# Classical (Cramér–Lundberg) Risk Model under Neutral Net Profit Condition

This module formalizes Section 4 and Theorem 2 (`\label{thm:classical}`) of Grigutis, Karbonskis,
and Šiaulys (*arXiv:2306.01502*): in the Cramér–Lundberg classical risk model with exponential
inter-occurrence times of rate `λ > 0`, constant premium rate `c > 0`, and nonnegative i.i.d.
claims `X` satisfying the neutral net profit condition `λ * 𝔼[X] = c`, the ultimate ruin
probability satisfies `ψ(u) = 1` for all `u ≥ 0`.

## Main declarations

* `Papers.«arxiv-2306.01502».pertClaim`: truncated downward perturbation `X^* = X - ε · 1_{X > a}`.
* `Papers.«arxiv-2306.01502».thm_classical`: Theorem 2 (`\label{thm:classical}`), proving
  `ruinProb P u c θ X = 1` for all `u ≥ 0` when `lam * ∫ ω, X 0 ω ∂P = c`.

## Source correspondence

* `sample.tex` (`arXiv:2306.01502`), Section 1 (`\label{thm:classical}`) and Section 4.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2306_01502

/-! ### 1. Downward claim perturbation and uniform Pollaczek–Khinchine tail bound -/

section Perturbation

/-- Downward perturbation `pertClaim a ε x = x - ε` when `x > a` and `x` otherwise. -/
def pertClaim (a ε x : ℝ) : ℝ :=
  if a < x then x - ε else x

/-- Pointwise evaluation of `pertClaim`. -/
@[simp, grind =]
theorem pertClaim_apply (a ε x : ℝ) :
    pertClaim a ε x = if a < x then x - ε else x := (rfl)

@[fun_prop]
lemma measurable_pertClaim (a ε : ℝ) : Measurable (pertClaim a ε) := by
  rw [show pertClaim a ε = fun x ↦ if x ∈ Set.Ioi a then x - ε else x from rfl]
  exact Measurable.ite measurableSet_Ioi (measurable_id.sub_const ε) measurable_id

lemma pertClaim_le_self {a ε x : ℝ} (hε : 0 ≤ ε) : pertClaim a ε x ≤ x := by
  rw [pertClaim_apply]
  split_ifs <;> linarith

lemma pertClaim_nonneg {a ε x : ℝ} (hε : ε ≤ a) (hx : 0 ≤ x) : 0 ≤ pertClaim a ε x := by
  rw [pertClaim_apply]
  split_ifs with hlt
  · linarith
  · exact hx

lemma pertClaim_eq_sub_indicator (a ε x : ℝ) :
    pertClaim a ε x = x - ε * (Set.Ioi a).indicator (fun _ ↦ 1) x := by
  rw [pertClaim_apply]
  by_cases hlt : a < x
  · simp [hlt]
  · simp [hlt]

private lemma exists_pos_tail_pos_of_integral_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) (hpos : 0 < ∫ x, x ∂μ) :
    ∃ a : ℝ, 0 < a ∧ 0 < μ.real (Set.Ioi a) := by
  by_contra! hall
  have hzero_k : ∀ k : ℕ, μ (Set.Ioi (1 / ((k : ℝ) + 1))) = 0 := fun k ↦ by
    have hk_pos : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    have hle0 := hall (1 / ((k : ℝ) + 1)) hk_pos
    have heq0 : μ.real (Set.Ioi (1 / ((k : ℝ) + 1))) = 0 := le_antisymm hle0 measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp heq0
  have hIoi_union : Set.Ioi (0 : ℝ) = ⋃ k : ℕ, Set.Ioi (1 / ((k : ℝ) + 1)) := by
    ext y
    simp only [Set.mem_Ioi, Set.mem_iUnion]
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hy
      exact ⟨k, by simpa using hk⟩
    · rintro ⟨k, hk⟩
      exact lt_trans (by positivity) hk
  have hpos_zero : μ (Set.Ioi 0) = 0 := by
    rw [hIoi_union]
    exact measure_iUnion_null hzero_k
  have hae0 : (fun x : ℝ ↦ x) =ᵐ[μ] 0 := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x (hx : x ≠ 0) ↦ ?_) (measure_union_null hpos_zero hneg)
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact Or.inr hlt
    · exact (hx rfl).elim
    · exact Or.inl hgt
  have hint0 : ∫ x, x ∂μ = 0 := by simpa using integral_congr_ae hae0
  linarith

private lemma integral_pertClaim_eq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ x) μ) (a ε : ℝ) :
    ∫ x, pertClaim a ε x ∂μ = (∫ x, x ∂μ) - ε * μ.real (Set.Ioi a) := by
  have hfn : (fun x ↦ pertClaim a ε x) =
      fun x ↦ x - ε * (Set.Ioi a).indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x
    exact pertClaim_eq_sub_indicator a ε x
  rw [hfn, integral_sub hint (((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).const_mul _),
    integral_const_mul, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
    mul_one]

private lemma uniform_integratedTail_tail_lower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) (hint : Integrable (fun x : ℝ ↦ x) μ)
    {a ε : ℝ} (ha : 0 < a) (hp : 0 < μ.real (Set.Ioi a))
    (hε_pos : 0 < ε) (hε_le : ε ≤ a / 2) :
    let μ_ε := μ.map (pertClaim a ε)
    IsProbabilityMeasure μ_ε ∧
      μ_ε (Set.Iio 0) = 0 ∧
      Integrable (fun x : ℝ ↦ |x|) μ_ε ∧
      0 < ∫ x, x ∂μ_ε ∧
      ∫ x, x ∂μ_ε = (∫ x, x ∂μ) - ε * μ.real (Set.Ioi a) ∧
      ((a / 4) * μ.real (Set.Ioi a)) / (∫ x, x ∂μ) ≤
        (integratedTailMeasure μ_ε).real (Set.Ioi (a / 4)) := by
  intro μ_ε
  have hprob : IsProbabilityMeasure μ_ε :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pertClaim a ε).aemeasurable).mpr inferInstance
  have hε_a : ε ≤ a := hε_le.trans (by linarith)
  have hsupp : μ_ε (Set.Iio 0) = 0 := by
    rw [Measure.map_apply (measurable_pertClaim a ε) measurableSet_Iio]
    refine measure_mono_null (fun x (hx : pertClaim a ε x < 0) ↦ ?_) hneg
    by_contra hx0
    rw [Set.mem_Iio, not_lt] at hx0
    exact hx.not_ge (pertClaim_nonneg hε_a hx0)
  have hint_pert : Integrable (pertClaim a ε) μ :=
    (hint.sub (((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).const_mul ε)).congr
      (ae_of_all _ fun x ↦ (pertClaim_eq_sub_indicator a ε x).symm)
  have hint_id : Integrable (fun x : ℝ ↦ x) μ_ε := by
    have hmap := integrable_map_measure (μ := μ) (f := pertClaim a ε) (g := id)
      aestronglyMeasurable_id (measurable_pertClaim a ε).aemeasurable
    exact hmap.mpr (by simpa [Function.comp_def] using hint_pert)
  have hint_abs : Integrable (fun x : ℝ ↦ |x|) μ_ε := by
    simpa [Real.norm_eq_abs] using hint_id.norm
  have hmean_eq : ∫ x, x ∂μ_ε = (∫ x, x ∂μ) - ε * μ.real (Set.Ioi a) := by
    calc ∫ x, x ∂μ_ε
        = ∫ x, id x ∂μ_ε := rfl
      _ = ∫ x, id (pertClaim a ε x) ∂μ :=
          integral_map (measurable_pertClaim a ε).aemeasurable aestronglyMeasurable_id
      _ = ∫ x, pertClaim a ε x ∂μ := rfl
      _ = (∫ x, x ∂μ) - ε * μ.real (Set.Ioi a) := integral_pertClaim_eq hint a ε
  have hmean_pos : 0 < ∫ x, x ∂μ_ε := by
    have hae_nn : ∀ᵐ x ∂μ_ε, 0 ≤ x := by simpa [ae_iff, Set.Iio_def] using hsupp
    have hsub : Set.Ioi a ⊆ pertClaim a ε ⁻¹' Set.Ioi (a / 2) := fun x hx ↦ by
      rw [Set.mem_preimage, Set.mem_Ioi, pertClaim_apply]
      split_ifs <;> linarith [Set.mem_Ioi.mp hx]
    have htail_pos : 0 < μ_ε.real (Set.Ioi (a / 2)) := by
      refine hp.trans_le ?_
      rw [measureReal_def, measureReal_def,
        Measure.map_apply (measurable_pertClaim a ε) measurableSet_Ioi]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hind_int :
        Integrable (fun x : ℝ ↦ (a / 2) * (Set.Ioi (a / 2)).indicator (fun _ ↦ (1 : ℝ)) x) μ_ε :=
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).const_mul _
    have hle_ae : (fun x : ℝ ↦ (a / 2) * (Set.Ioi (a / 2)).indicator (fun _ ↦ (1 : ℝ)) x) ≤ᵐ[μ_ε]
        fun x ↦ x := by
      filter_upwards [hae_nn] with x hx
      by_cases hgt : a / 2 < x
      · simp [hgt, hgt.le]
      · simp [hgt, hx]
    have hint_lb := integral_mono_ae hind_int hint_id hle_ae
    rw [integral_const_mul, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
      mul_one] at hint_lb
    exact (mul_pos (by positivity) htail_pos).trans_le hint_lb
  have hm_pos : 0 < ∫ x, x ∂μ := by linarith [mul_pos hε_pos hp]
  have hm_le : ∫ x, x ∂μ_ε ≤ ∫ x, x ∂μ := by
    rw [hmean_eq]
    linarith [mul_nonneg hε_pos.le (measureReal_nonneg (μ := μ) (s := Set.Ioi a))]
  have hint_dens := integrable_integratedTailDensity hint_abs
  have hreal_tail : (integratedTailMeasure μ_ε).real (Set.Ioi (a / 4)) =
      ∫ x in Set.Ioi (a / 4), integratedTailDensity μ_ε x :=
    measureReal_integratedTailMeasure_apply measurableSet_Ioi hint_dens.integrableOn
  have hIoc_sub : Set.Ioc (a / 4) (a / 2) ⊆ Set.Ioi (a / 4) := Set.Ioc_subset_Ioi_self
  have hmono_int : (∫ x in Set.Ioc (a / 4) (a / 2), integratedTailDensity μ_ε x) ≤
      ∫ x in Set.Ioi (a / 4), integratedTailDensity μ_ε x := by
    refine setIntegral_mono_set hint_dens.integrableOn ?_ hIoc_sub.eventuallySubset
    exact ae_of_all _ fun x ↦ integratedTailDensity_nonneg μ_ε x
  have hconst_lb : ((a / 4) * μ.real (Set.Ioi a)) / (∫ x, x ∂μ) ≤
      ∫ x in Set.Ioc (a / 4) (a / 2), integratedTailDensity μ_ε x := by
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ μ.real (Set.Ioi a) / ∫ x, x ∂μ)
        (Set.Ioc (a / 4) (a / 2)) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hpt : ∀ x ∈ Set.Ioc (a / 4) (a / 2),
        μ.real (Set.Ioi a) / ∫ x, x ∂μ ≤ integratedTailDensity μ_ε x := fun x hx ↦ by
      have hx_pos : 0 < x := lt_trans (by positivity) hx.1
      rw [integratedTailDensity_of_pos hx_pos (measure_lt_top μ_ε _) hmean_pos]
      have hsub_x : Set.Ioi a ⊆ pertClaim a ε ⁻¹' Set.Ioi x := fun y hy ↦ by
        rw [Set.mem_preimage, Set.mem_Ioi, pertClaim_apply]
        split_ifs <;> linarith [Set.mem_Ioi.mp hy, hx.2]
      have htail_ge : μ.real (Set.Ioi a) ≤ μ_ε.real (Set.Ioi x) := by
        rw [measureReal_def, measureReal_def,
          Measure.map_apply (measurable_pertClaim a ε) measurableSet_Ioi]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_x)
      calc
        μ.real (Set.Ioi a) / ∫ y, y ∂μ
            ≤ μ.real (Set.Ioi a) / ∫ y, y ∂μ_ε := by
              exact div_le_div_of_nonneg_left measureReal_nonneg hmean_pos hm_le
        _ ≤ μ_ε.real (Set.Ioi x) / ∫ y, y ∂μ_ε := by
              exact div_le_div_of_nonneg_right htail_ge hmean_pos.le
    have hint_c := setIntegral_mono_on hconst_int (hint_dens.integrableOn.mono_set hIoc_sub)
      measurableSet_Ioc hpt
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)] at hint_c
    have hcalc : (a / 2 - a / 4) * (μ.real (Set.Ioi a) / ∫ x, x ∂μ) =
        (a / 4 * μ.real (Set.Ioi a)) / ∫ x, x ∂μ := by ring
    linarith [hcalc]
  exact ⟨hprob, hsupp, hint_abs, hmean_pos, hmean_eq,
    hconst_lb.trans (hmono_int.trans_eq hreal_tail.symm)⟩

end Perturbation

/-! ### 2. Theorem 2: Classical (Cramér–Lundberg) risk model -/

section ClassicalTheorem

/-- **Theorem 2** (`\label{thm:classical}`): for the Cramér–Lundberg classical risk model with
exponential inter-occurrence times `θ` of rate `λ > 0`, premium rate `c > 0`, and nonnegative i.i.d.
claims `X` independent of `θ`, the neutral net profit condition `λ * 𝔼[X] = c` implies
`ψ(u) = 1` for all `u ≥ 0`. -/
theorem thm_classical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam c u : ℝ} {θ X : ℕ → Ω → ℝ}
    (hlam : 0 < lam) (hc : 0 < c) (hu : 0 ≤ u)
    (hθIndep : iIndepFun θ P) (hθLaw : ∀ k, HasLaw (θ k) (expMeasure lam) P)
    (hX_indep : iIndepFun X P) (hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX_nn : ∀ᵐ ω ∂P, 0 ≤ X 0 ω)
    (h_indep : IndepFun (fun ω k ↦ θ k ω) (fun ω i ↦ X i ω) P)
    (h_net : lam * ∫ ω, X 0 ω ∂P = c) :
    ruinProb P u c θ X = 1 := by
  let θ' : ℕ → Ω → ℝ := fun k ↦ (hθLaw k).aemeasurable.mk (θ k)
  let X' : ℕ → Ω → ℝ := fun i ↦ (hX_ident i).aemeasurable_fst.mk (X i)
  have hθ_meas : ∀ k, Measurable (θ' k) := fun k ↦ (hθLaw k).aemeasurable.measurable_mk
  have hX_meas : ∀ i, Measurable (X' i) := fun i ↦ (hX_ident i).aemeasurable_fst.measurable_mk
  have hθ_ae : ∀ k, θ k =ᵐ[P] θ' k := fun k ↦ (hθLaw k).aemeasurable.ae_eq_mk
  have hX_ae : ∀ i, X i =ᵐ[P] X' i := fun i ↦ (hX_ident i).aemeasurable_fst.ae_eq_mk
  have hθ'_indep : iIndepFun θ' P := hθIndep.congr hθ_ae
  have hX'_indep : iIndepFun X' P := hX_indep.congr hX_ae
  have hθ'_law : ∀ k, HasLaw (θ' k) (expMeasure lam) P := fun k ↦
    (hθLaw k).congr (hθ_ae k).symm
  have hX'_ident : ∀ i, IdentDistrib (X' i) (X' 0) P P := fun i ↦
    (((hX_ident i).aemeasurable_fst.identDistrib_mk.symm.trans (hX_ident i)).trans
      (hX_ident 0).aemeasurable_fst.identDistrib_mk)
  have h_indep' : IndepFun (fun ω k ↦ θ' k ω) (fun ω i ↦ X' i ω) P := by
    have hθ_pi_ae : (fun ω k ↦ θ k ω) =ᵐ[P] (fun ω k ↦ θ' k ω) := by
      filter_upwards [ae_all_iff.mpr hθ_ae] with ω hω
      ext k
      exact hω k
    have hX_pi_ae : (fun ω i ↦ X i ω) =ᵐ[P] (fun ω i ↦ X' i ω) := by
      filter_upwards [ae_all_iff.mpr hX_ae] with ω hω
      ext i
      exact hω i
    exact h_indep.congr hθ_pi_ae hX_pi_ae
  have hruin_eq : ruinProb P u c θ X = ruinProb P u c θ' X' := by
    have hae_ev : ({ω | ruinTime u c θ X ω < ⊤} : Set Ω) =ᵐ[P]
        {ω | ruinTime u c θ' X' ω < ⊤} := by
      filter_upwards [ae_all_iff.mpr hθ_ae, ae_all_iff.mpr hX_ae] with ω hωθ hωX
      have heq_s : ∀ t, andersenSurplus u c θ X t ω = andersenSurplus u c θ' X' t ω := fun t ↦ by
        have hc_eq : andersenCounting θ t ω = andersenCounting θ' t ω := by
          simp only [andersenCounting_apply, ProbabilityTheory.arrivalEpochCount_apply,
            arrivalTime_apply]
          congr 1
          ext k
          simp only [Finset.sum_congr rfl fun i _ ↦ hωθ i]
        rw [andersenSurplus_apply, andersenSurplus_apply, hc_eq]
        congr 2
        ext i
        exact hωX i
      simp only [ruinTime_lt_top_iff]
      simp_rw [heq_s]
    rw [ruinProb_def, ruinProb_def, measureReal_congr hae_ev]
  rw [hruin_eq]
  have hint_X'0 : Integrable (X' 0) P := by
    have hmean_eq : ∫ ω, X' 0 ω ∂P = ∫ ω, X 0 ω ∂P := integral_congr_ae (hX_ae 0).symm
    have hne : ∫ ω, X' 0 ω ∂P ≠ 0 := by
      intro h0
      rw [← hmean_eq, h0, mul_zero] at h_net
      exact hc.ne' h_net.symm
    exact Integrable.of_integral_ne_zero hne
  let μ : Measure ℝ := P.map (X' 0)
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  have hμ_supp : μ (Set.Iio 0) = 0 := by
    rw [Measure.map_apply (hX_meas 0) measurableSet_Iio]
    have hae_nn' : ∀ᵐ ω ∂P, 0 ≤ X' 0 ω := by
      filter_upwards [hX_nn, hX_ae 0] with ω hnn heq
      exact heq ▸ hnn
    simpa [ae_iff, Set.preimage] using hae_nn'
  have hμ_int : Integrable (fun x : ℝ ↦ x) μ := by
    have hmap := integrable_map_measure (μ := P) (f := X' 0) (g := id)
      aestronglyMeasurable_id (hX_meas 0).aemeasurable
    exact hmap.mpr (by simpa [Function.comp_def] using hint_X'0)
  have hμ_mean_eq : ∫ x, x ∂μ = ∫ ω, X 0 ω ∂P := by
    rw [show (fun x : ℝ ↦ x) = id from rfl,
      integral_map (hX_meas 0).aemeasurable aestronglyMeasurable_id]
    exact integral_congr_ae (hX_ae 0).symm
  have hm_pos : 0 < ∫ x, x ∂μ := by
    have hm_eq : ∫ x, x ∂μ = c / lam := by
      rw [hμ_mean_eq, eq_div_iff hlam.ne']
      linarith
    rw [hm_eq]
    exact div_pos hc hlam
  obtain ⟨a, ha_pos, hp_pos⟩ := exists_pos_tail_pos_of_integral_pos hμ_supp hm_pos
  set p : ℝ := μ.real (Set.Ioi a)
  set m : ℝ := ∫ x, x ∂μ
  set q_tail : ℝ := ((a / 4) * p) / m
  have hq_tail_pos : 0 < q_tail := div_pos (mul_pos (by positivity) hp_pos) hm_pos
  set Cu : ℝ := Real.exp u * (1 - q_tail * (1 - Real.exp (-(a / 4)))) /
    (q_tail * (1 - Real.exp (-(a / 4))))
  have hsurv_le : ∀ ε ∈ Set.Ioo (0 : ℝ) (a / 2),
      1 - ruinProb P u c θ' X' ≤ ((lam * p) / c * (1 + Cu)) * ε := fun ε hε ↦ by
    obtain ⟨hμε_prob, hμε_supp, hμε_abs, hμε_pos, hμε_mean, hμε_tail⟩ :=
      uniform_integratedTail_tail_lower hμ_supp hμ_int ha_pos hp_pos hε.1 hε.2.le
    let Xstar : ℕ → Ω → ℝ := fun i ω ↦ pertClaim a ε (X' i ω)
    have hXs_meas : ∀ i, Measurable (Xstar i) := fun i ↦
      (measurable_pertClaim a ε).comp (hX_meas i)
    have hXs_indep : iIndepFun Xstar P :=
      hX'_indep.comp (fun _ ↦ pertClaim a ε) (fun _ ↦ measurable_pertClaim a ε)
    let μ_ε : Measure ℝ := μ.map (pertClaim a ε)
    have hXs_law : ∀ i, HasLaw (Xstar i) μ_ε P := fun i ↦ by
      refine ⟨(hXs_meas i).aemeasurable, ?_⟩
      change P.map (pertClaim a ε ∘ X' i) = μ_ε
      rw [← Measure.map_map (measurable_pertClaim a ε) (hX_meas i), (hX'_ident i).map_eq]
    have h_indep_star : IndepFun (fun ω k ↦ θ' k ω) (fun ω i ↦ Xstar i ω) P := by
      have hcomp_meas : Measurable (fun f : ℕ → ℝ ↦ fun i : ℕ ↦ pertClaim a ε (f i)) :=
        measurable_pi_iff.mpr fun i ↦ (measurable_pertClaim a ε).comp (measurable_pi_apply i)
      exact h_indep'.comp measurable_id hcomp_meas
    let T_arr : ℕ → Ω → ℝ := arrivalTime θ'
    have hT_meas : ∀ k, Measurable (T_arr k) := measurable_arrivalTime hθ_meas
    have h0 : ∀ ω, T_arr 0 ω = 0 := arrivalTime_zero θ'
    have hΔ_eq : (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) = θ' := by
      ext k ω
      dsimp only [T_arr]
      rw [arrivalTime_succ, add_sub_cancel_left]
    have hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P := by
      simpa [hΔ_eq] using hθ'_indep
    have hΔ_law :
        ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P := fun k ↦ by
      rw [show (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) = θ' k from congrFun hΔ_eq k]
      exact hθ'_law k
    have hΔ_eq' : (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) = fun ω k ↦ θ' k ω := by
      ext ω k
      dsimp only [T_arr]
      rw [arrivalTime_succ, add_sub_cancel_left]
    have h_indep_arr : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω)
        (fun ω i ↦ Xstar i ω) P := by
      simpa [hΔ_eq'] using h_indep_star
    have hN : ∀ t ω, andersenCounting θ' t ω = sSup {k : ℕ | T_arr k ω ≤ t} := fun t ω ↦ by
      rw [andersenCounting_apply, ProbabilityTheory.arrivalEpochCount_apply]
    have hcoupl : ruinProb P u c θ' Xstar ≤ ruinProb P u c θ' X' := by
      rw [ruinProb_eq_strictRuinProb, ruinProb_eq_strictRuinProb,
        ProbabilityTheory.strictRuinProb_apply, ProbabilityTheory.strictRuinProb_apply]
      refine measureReal_mono fun ω hω ↦ ?_
      rw [ProbabilityTheory.mem_strictRuinEvent_iff] at hω ⊢
      obtain ⟨t, ht, hlt⟩ := hω
      refine ⟨t, ht, lt_of_le_of_lt ?_ hlt⟩
      rw [ProbabilityTheory.riskReserve_apply, ProbabilityTheory.riskReserve_apply]
      have hsum_le : ∑ i ∈ Finset.range (andersenCounting θ' t ω), Xstar i ω ≤
          ∑ i ∈ Finset.range (andersenCounting θ' t ω), X' i ω :=
        Finset.sum_le_sum fun i _ ↦ pertClaim_le_self hε.1.le
      linarith
    set ρ_ε : ℝ := ProbabilityTheory.claimLoadRatio lam μ_ε c
    have hρ_eq : ρ_ε = 1 - ((lam * p) / c) * ε := by
      dsimp only [ρ_ε]
      rw [ProbabilityTheory.claimLoadRatio_apply, hμε_mean]
      have hm_c : lam * m = c := by rw [hμ_mean_eq]; exact h_net
      field_simp [hc.ne']
      linarith [hm_c]
    have hρ_nonneg : 0 ≤ ρ_ε := ProbabilityTheory.claimLoadRatio_nonneg hlam.le hc.le hμε_supp
    have hρ_lt : ρ_ε < 1 := by
      rw [hρ_eq]
      have hpos_term : 0 < ((lam * p) / c) * ε := mul_pos (div_pos (mul_pos hlam hp_pos) hc) hε.1
      linarith
    have hpk := ProbabilityTheory.one_sub_strictRuinProb_eq_tsum_iteratedVolterraCum
      (P := P) (N := andersenCounting θ') (T_arr := T_arr) (U := Xstar)
      (lam := lam) (c := c) (μU := μ_ε)
      hlam hT_meas h0 hΔ_indep hΔ_law hN hXs_meas hXs_indep hXs_law h_indep_arr
      hμε_supp hμε_abs hμε_pos hc hρ_lt hu
    rw [← ruinProb_eq_strictRuinProb] at hpk
    have hvol_eq : ∀ n : ℕ, iteratedVolterraCum μ_ε n u =
        ((integratedTailMeasure μ_ε).convolutionPower n).real (Set.Iic u) := fun n ↦
      Measure.iteratedVolterraCum_eq_convolutionPower_real_Iic hμε_supp hμε_abs hμε_pos n hu
    simp_rw [hvol_eq] at hpk
    let _ : IsProbabilityMeasure (integratedTailMeasure μ_ε) :=
      isProbabilityMeasure_integratedTailMeasure hμε_supp hμε_abs hμε_pos
    have hsumm_pk : Summable fun n : ℕ ↦
        ρ_ε ^ n * ((integratedTailMeasure μ_ε).convolutionPower n).real (Set.Iic u) :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (pow_nonneg hρ_nonneg _) measureReal_nonneg)
        (fun _ ↦ mul_le_of_le_one_right (pow_nonneg hρ_nonneg _) measureReal_le_one)
        (summable_geometric_of_lt_one hρ_nonneg hρ_lt)
    have h_it_supp : integratedTailMeasure μ_ε (Set.Iio 0) = 0 :=
      measure_mono_null Set.Iio_subset_Iic_self (integratedTailMeasure_Iic_zero μ_ε)
    obtain ⟨hsum_tail, htsum_tail_le⟩ := tsum_convolutionPower_Iic_le_of_tail_ge
      h_it_supp (by positivity : 0 < a / 4) hq_tail_pos hμε_tail u
    have hsplit : ∑' n : ℕ,
          ρ_ε ^ n * ((integratedTailMeasure μ_ε).convolutionPower n).real (Set.Iic u) =
        1 + ∑' n : ℕ, ρ_ε ^ (n + 1) *
          ((integratedTailMeasure μ_ε).convolutionPower (n + 1)).real (Set.Iic u) := by
      rw [hsumm_pk.tsum_eq_zero_add]
      simp only [pow_zero, one_mul, Measure.convolutionPower_zero, measureReal_def,
        Measure.dirac_apply' _ measurableSet_Iic, Set.mem_Iic.mpr hu, Set.indicator_of_mem,
        Pi.one_apply, ENNReal.toReal_one]
    have hsum_rho_tail : Summable fun n : ℕ ↦ ρ_ε ^ (n + 1) *
        ((integratedTailMeasure μ_ε).convolutionPower (n + 1)).real (Set.Iic u) :=
      (summable_nat_add_iff 1).mpr hsumm_pk
    have hle_tail : ∑' n : ℕ, ρ_ε ^ (n + 1) *
          ((integratedTailMeasure μ_ε).convolutionPower (n + 1)).real (Set.Iic u) ≤ Cu := by
      refine (hsum_rho_tail.tsum_le_tsum (fun n ↦ ?_) hsum_tail).trans htsum_tail_le
      exact mul_le_of_le_one_left measureReal_nonneg (pow_le_one₀ hρ_nonneg hρ_lt.le)
    have h1sub : 1 - ρ_ε = ((lam * p) / c) * ε := by linarith [hρ_eq]
    have hsurv_bound : 1 - ruinProb P u c θ' Xstar ≤ ((lam * p) / c * (1 + Cu)) * ε := by
      rw [hpk, hsplit, h1sub]
      calc
        ((lam * p) / c) * ε *
            (1 + ∑' n : ℕ, ρ_ε ^ (n + 1) *
              ((integratedTailMeasure μ_ε).convolutionPower (n + 1)).real (Set.Iic u))
            ≤ ((lam * p) / c) * ε * (1 + Cu) := by
              refine mul_le_mul_of_nonneg_left (by linarith) ?_
              exact mul_nonneg (div_nonneg (mul_nonneg hlam.le measureReal_nonneg) hc.le) hε.1.le
        _ = ((lam * p) / c * (1 + Cu)) * ε := by ring
    linarith [hcoupl, hsurv_bound]
  have hruin_le_one : ruinProb P u c θ' X' ≤ 1 := by
    rw [ruinProb_def]
    exact measureReal_le_one
  have hsurv_nonpos : 1 - ruinProb P u c θ' X' ≤ 0 := by
    by_contra! hpos
    set K : ℝ := (lam * p) / c * (1 + Cu)
    have hCu_nonneg : 0 ≤ Cu := by
      have h1exp : 0 < 1 - Real.exp (-(a / 4)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have hq_le1 : q_tail ≤ 1 := by
        have h1 : (a / 4) * p ≤ m := by
          have hind_int :
              Integrable (fun x : ℝ ↦ a * (Set.Ioi a).indicator (fun _ ↦ (1 : ℝ)) x) μ :=
            ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).const_mul a
          have hae : (fun x : ℝ ↦ a * (Set.Ioi a).indicator (fun _ ↦ (1 : ℝ)) x) ≤ᵐ[μ] id := by
            have h0 : ∀ᵐ x ∂μ, 0 ≤ x := by simpa [ae_iff, Set.Iio_def] using hμ_supp
            filter_upwards [h0] with x hx
            by_cases hgt : a < x
            · simp [hgt, hgt.le]
            · simp [hgt, hx]
          have hlb := integral_mono_ae hind_int hμ_int hae
          rw [integral_const_mul, integral_indicator measurableSet_Ioi, setIntegral_const,
            smul_eq_mul, mul_one] at hlb
          change a * p ≤ m at hlb
          nlinarith [measureReal_nonneg (μ := μ) (s := Set.Ioi a)]
        exact (div_le_one hm_pos).mpr h1
      have hq1 : 0 ≤ 1 - q_tail * (1 - Real.exp (-(a / 4))) := by
        have h1exp_le : 1 - Real.exp (-(a / 4)) ≤ 1 := by linarith [Real.exp_pos (-(a / 4))]
        nlinarith
      exact div_nonneg (mul_nonneg (Real.exp_pos u).le hq1) (mul_pos hq_tail_pos h1exp).le
    have hK_nonneg : 0 ≤ K :=
      mul_nonneg (div_nonneg (mul_nonneg hlam.le measureReal_nonneg) hc.le) (by linarith)
    set ε : ℝ := min (a / 4) ((1 - ruinProb P u c θ' X') / (2 * (K + 1)))
    have hε_pos : 0 < ε := lt_min (by positivity) (div_pos hpos (by positivity))
    have hε_lt : ε < a / 2 := (min_le_left _ _).trans_lt (by linarith)
    have hbd := hsurv_le ε ⟨hε_pos, hε_lt⟩
    have hε_le : ε ≤ (1 - ruinProb P u c θ' X') / (2 * (K + 1)) := min_le_right _ _
    have hK_bd : K * ε ≤ (1 - ruinProb P u c θ' X') / 2 := by
      calc
        K * ε ≤ K * ((1 - ruinProb P u c θ' X') / (2 * (K + 1))) :=
              mul_le_mul_of_nonneg_left hε_le hK_nonneg
        _ = (K / (K + 1)) * ((1 - ruinProb P u c θ' X') / 2) := by
              field_simp [show K + 1 ≠ 0 by linarith]
        _ ≤ 1 * ((1 - ruinProb P u c θ' X') / 2) :=
              mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith))
                (by linarith)
        _ = (1 - ruinProb P u c θ' X') / 2 := one_mul _
    linarith
  linarith

end ClassicalTheorem

end Papers.arxiv_2306_01502

end
