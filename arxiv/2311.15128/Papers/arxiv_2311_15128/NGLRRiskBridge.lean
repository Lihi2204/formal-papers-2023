module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection With Post-Change Density Estimation", arXiv:2311.15128,
   https://arxiv.org/abs/2311.15128, DOI: https://doi.org/10.1109/tit.2024.3418379. Original
   paper copyright (c) 2024 Yuchen Liang, Venugopal V. Veeravalli, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15128.Estimators
public import Papers.arxiv_2311_15128.Metrics
public import Papers.arxiv_2311_15128.SequentialHelpers
public import Papers.arxiv_2311_15128.NGLR

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Leave-One-Out Risk Bridge and Single-Block Error Bound for NGLR-CuSum

Measurability of `ω ↦ densityKLDiv μ p₁ (looEstimate T k n i ω)`, integrability and expectation
identity `E₁[log(p₁(X_i) / p̂^{n,k}_{-i}(X_i))] = (looKLLoss μ p₁ T k n i).toReal`, and the
single-block post-change deviation bound `nglr_single_block_prob_le_of_bounds`, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_15128.measurable_densityKLDiv_loo`.
* `Papers.arxiv_2311_15128.integral_log_div_looEstimate_eq_toReal_looKLLoss`.
* `Papers.arxiv_2311_15128.nglr_single_block_prob_le_of_bounds`.

## Source correspondence

From `main.tex`:

* `\label{lem:delay_loo}` (Section III-B and Appendix): LOO KL-loss expectation identity,
  second-moment concentration on `∑_{i=1}^n (Z_i - Ẑ^{n,1}_i)`, and single-block post-change
  exceedance probability bound via shift invariance.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_15128

local notation "ObsSpace " d:arg => EuclideanSpace ℝ (Fin d)
local notation "TrajSpace " d:arg => ℕ → EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {μ : Measure (ObsSpace d)}

private noncomputable abbrev llr (p₀ p₁ : ObsSpace d → ℝ) (x : ObsSpace d) : ℝ :=
  Real.log (p₁ x / p₀ x)

private lemma abs_log_div_le_klFun {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * |Real.log (a / b)| ≤ InformationTheory.klFun (a / b) * b + a + b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [InformationTheory.klFun_zero, hb.le]
  · have hkl_nn : 0 ≤ InformationTheory.klFun (a / b) * b :=
      mul_nonneg (InformationTheory.klFun_nonneg (div_pos ha_pos hb).le) hb.le
    rcases lt_or_ge (a / b) 1 with hlt | hge
    · rw [abs_of_neg (Real.log_neg (div_pos ha_pos hb) hlt), ← Real.log_inv, inv_div]
      have hmul : a * Real.log (b / a) ≤ b - a :=
        (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha_pos)) ha).trans_eq
          (by field_simp [ha_pos.ne'])
      linarith
    · rw [abs_of_nonneg (Real.log_nonneg hge), InformationTheory.klFun_apply]
      have heq : ((a / b) * Real.log (a / b) + 1 - a / b) * b =
          a * Real.log (a / b) + b - a := by field_simp [hb.ne']
      linarith

private lemma lintegral_abs_log_div_le [SigmaFinite μ] {p q : ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) (hq : IsProbDensity μ q) (hfin : densityKLDiv μ p q ≠ ⊤) :
    ∫⁻ x, ENNReal.ofReal |Real.log (p x / q x)| ∂densityMeasure μ p ≤ densityKLDiv μ p q + 2 := by
  let P := densityMeasure μ p; let Q := densityMeasure μ q
  let _ := hp.isProbabilityMeasure_densityMeasure
  let _ := hq.isProbabilityMeasure_densityMeasure
  have hac : P ≪ Q := absolutelyContinuous_of_densityKLDiv_ne_top hfin
  have hQμ : Q ≪ μ := densityMeasure_absolutelyContinuous μ q
  have hrn : ∀ᵐ x ∂Q, (P.rnDeriv Q x).toReal = p x / q x := by
    filter_upwards [hQμ.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := μ) hac),
      hQμ.ae_le (Measure.rnDeriv_withDensity μ hp.measurable.ennreal_ofReal),
      hQμ.ae_le (Measure.rnDeriv_withDensity μ hq.measurable.ennreal_ofReal),
      ae_pos_of_isProbDensity hq] with x hmul hpx hqx hpos
    change P.rnDeriv Q x * Q.rnDeriv μ x = P.rnDeriv μ x at hmul
    rw [show Q.rnDeriv μ x = ENNReal.ofReal (q x) from hqx,
      show P.rnDeriv μ x = ENNReal.ofReal (p x) from hpx] at hmul
    have hto := congrArg ENNReal.toReal hmul
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos.le,
      ENNReal.toReal_ofReal (hp.nonneg x)] at hto
    exact eq_div_of_mul_eq hpos.ne' hto
  have hkl_meas : Measurable (fun x : ObsSpace d ↦
      ENNReal.ofReal (InformationTheory.klFun (p x / q x))) :=
    (InformationTheory.measurable_klFun.comp (hp.measurable.div hq.measurable)).ennreal_ofReal
  have hkl_eq : densityKLDiv μ p q =
      ∫⁻ x, ENNReal.ofReal (q x) * ENNReal.ofReal (InformationTheory.klFun (p x / q x)) ∂μ := by
    change InformationTheory.klDiv P Q = _
    rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac,
      lintegral_congr_ae (hrn.mono fun x hx ↦ by rw [hx]),
      lintegral_densityMeasure hq.measurable hkl_meas]
  have hnull_q : ∀ᵐ x ∂μ, q x ≤ 0 → p x = 0 := by
    let E : Set (ObsSpace d) := {x | q x ≤ 0}
    have hE_meas : MeasurableSet E := measurableSet_le hq.measurable measurable_const
    have hPE : P E = 0 := hac (by
      dsimp only [Q]; rw [densityMeasure_def, withDensity_apply _ hE_meas]
      exact (setLIntegral_congr_fun hE_meas fun _ hx ↦ ENNReal.ofReal_eq_zero.mpr hx).trans
        lintegral_zero)
    dsimp only [P] at hPE
    rw [densityMeasure_def, withDensity_apply _ hE_meas,
      setLIntegral_eq_zero_iff' hE_meas hp.measurable.ennreal_ofReal.aemeasurable] at hPE
    exact hPE.mono fun x hx hqx ↦ le_antisymm (ENNReal.ofReal_eq_zero.mp (hx hqx)) (hp.nonneg x)
  have hpt_ae : (fun x ↦ ENNReal.ofReal (p x) * ENNReal.ofReal |Real.log (p x / q x)|) ≤ᵐ[μ]
      fun x ↦ ENNReal.ofReal (q x) * ENNReal.ofReal (InformationTheory.klFun (p x / q x)) +
        ENNReal.ofReal (p x) + ENNReal.ofReal (q x) := by
    filter_upwards [hnull_q] with x hnull
    rw [← ENNReal.ofReal_mul (hp.nonneg x)]
    rcases le_or_gt (q x) 0 with hq_le | hq_pos
    · rw [hnull hq_le, zero_mul, ENNReal.ofReal_zero]; exact zero_le
    · have hkl_nn : 0 ≤ InformationTheory.klFun (p x / q x) * q x :=
        mul_nonneg (InformationTheory.klFun_nonneg (div_nonneg (hp.nonneg x) hq_pos.le)) hq_pos.le
      refine (ENNReal.ofReal_le_ofReal (abs_log_div_le_klFun (hp.nonneg x) hq_pos)).trans_eq ?_
      rw [ENNReal.ofReal_add (add_nonneg hkl_nn (hp.nonneg x)) hq_pos.le,
        ENNReal.ofReal_add hkl_nn (hp.nonneg x),
        ENNReal.ofReal_mul (InformationTheory.klFun_nonneg (div_nonneg (hp.nonneg x) hq_pos.le)),
        mul_comm (ENNReal.ofReal (q x))]
  have h1_meas : Measurable (fun x : ObsSpace d ↦
      ENNReal.ofReal (q x) * ENNReal.ofReal (InformationTheory.klFun (p x / q x))) :=
    hq.measurable.ennreal_ofReal.mul hkl_meas
  have hunit (r : ObsSpace d → ℝ) (hr : IsProbDensity μ r) : ∫⁻ x, ENNReal.ofReal (r x) ∂μ = 1 :=
    (ofReal_integral_eq_lintegral_ofReal hr.integrable (Eventually.of_forall hr.nonneg)).symm.trans
      (by rw [hr.integral_eq_one, ENNReal.ofReal_one])
  calc ∫⁻ x, ENNReal.ofReal |Real.log (p x / q x)| ∂P
      = ∫⁻ x, ENNReal.ofReal (p x) * ENNReal.ofReal |Real.log (p x / q x)| ∂μ :=
        lintegral_densityMeasure hp.measurable
          (continuous_abs.measurable.comp (Real.measurable_log.comp
            (hp.measurable.div hq.measurable))).ennreal_ofReal
    _ ≤ ∫⁻ x, (ENNReal.ofReal (q x) * ENNReal.ofReal (InformationTheory.klFun (p x / q x)) +
          ENNReal.ofReal (p x) + ENNReal.ofReal (q x)) ∂μ := lintegral_mono_ae hpt_ae
    _ = (∫⁻ x, ENNReal.ofReal (q x) * ENNReal.ofReal (InformationTheory.klFun (p x / q x)) ∂μ) +
          (∫⁻ x, ENNReal.ofReal (p x) ∂μ) + ∫⁻ x, ENNReal.ofReal (q x) ∂μ := by
        rw [lintegral_add_left (f := fun x ↦ ENNReal.ofReal (q x) *
            ENNReal.ofReal (InformationTheory.klFun (p x / q x)) + ENNReal.ofReal (p x))
            (h1_meas.add hp.measurable.ennreal_ofReal),
          lintegral_add_left (f := fun x ↦ ENNReal.ofReal (q x) *
            ENNReal.ofReal (InformationTheory.klFun (p x / q x))) h1_meas]
    _ = densityKLDiv μ p q + 2 := by
        rw [← hkl_eq, hunit p hp, hunit q hq, add_assoc, one_add_one_eq_two]

/-- Measurability of `ω ↦ densityKLDiv μ p₁ (looEstimate T k n i ω)` for `1 ≤ k ≤ i ≤ n`
with `k < n`. -/
theorem measurable_densityKLDiv_loo [SigmaFinite μ] {p₁ : ObsSpace d → ℝ}
    (hp₁ : IsProbDensity μ p₁) {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {k n i : ℕ} (_hk1 : 1 ≤ k) (_hki : k ≤ i) (_hin : i ≤ n)
    (hkn : k < n) :
    Measurable (fun ω : TrajSpace d ↦ densityKLDiv μ p₁ (looEstimate T k n i ω)) := by
  let w := n - k; have hw : 1 ≤ w := Nat.sub_pos_of_lt hkn
  let _ := hp₁.isProbabilityMeasure_densityMeasure
  let ν₁ := densityMeasure μ p₁; let W : TrajSpace d → (Fin w → ObsSpace d) := looSample k n i
  have hq_meas : Measurable (fun z : TrajSpace d × ObsSpace d ↦ T w (W z.1) z.2) :=
    (hT.measurable_uncurry hw).comp (((measurable_looSample k n i).comp measurable_fst).prodMk
      measurable_snd)
  let nullInd : TrajSpace d × ObsSpace d → ℝ≥0∞ :=
    fun z ↦ if T w (W z.1) z.2 ≤ 0 then 1 else 0
  have hnull_meas : Measurable nullInd :=
    Measurable.ite (measurableSet_Iic.preimage hq_meas) measurable_const measurable_const
  let A : Set (TrajSpace d) := {ω | ∫⁻ x, nullInd (ω, x) ∂ν₁ = 0}
  have hA_meas : MeasurableSet A :=
    measurableSet_eq_fun hnull_meas.lintegral_prod_right' measurable_const
  have hA_iff (ω : TrajSpace d) : ω ∈ A ↔ ν₁ ≪ densityMeasure μ (T w (W ω)) := by
    let _ := (hT.isProbDensity hw (W ω)).isProbabilityMeasure_densityMeasure
    let S : Set (ObsSpace d) := {x | T w (W ω) x ≤ 0}
    have hS : MeasurableSet S := (hT.isProbDensity hw (W ω)).1 measurableSet_Iic
    have hsupp : (∫⁻ x, nullInd (ω, x) ∂ν₁ = 0) ↔ ν₁ S = 0 := by
      have hset : (fun x ↦ nullInd (ω, x)) = S.indicator (1 : ObsSpace d → ℝ≥0∞) := by
        ext x; dsimp only [nullInd, S]; split_ifs with h <;> simp [h]
      rw [hset, lintegral_indicator_one hS]
    rw [show ω ∈ A ↔ ∫⁻ x, nullInd (ω, x) ∂ν₁ = 0 from Iff.rfl, hsupp]
    refine ⟨fun hnull ↦ Measure.AbsolutelyContinuous.mk fun E hE hQE ↦ ?_, fun hac ↦ ?_⟩
    · rw [densityMeasure_def, withDensity_apply _ hE, setLIntegral_eq_zero_iff' hE
        (hT.isProbDensity hw (W ω)).1.ennreal_ofReal.aemeasurable] at hQE
      have hsub0 : E ∩ {x : ObsSpace d | 0 < T w (W ω) x} ⊆
          {x | ¬(x ∈ E → ENNReal.ofReal (T w (W ω) x) = 0)} :=
        fun x ⟨hxE, hpos⟩ h ↦ (ENNReal.ofReal_pos.mpr hpos).ne' (h hxE)
      have hsub : E ⊆ S ∪ (E ∩ {x : ObsSpace d | 0 < T w (W ω) x}) := fun x hxE ↦
        (le_or_gt (T w (W ω) x) 0).imp id fun hgt ↦ ⟨hxE, hgt⟩
      exact measure_mono_null hsub (measure_union_null hnull
        ((densityMeasure_absolutelyContinuous μ p₁) (measure_mono_null hsub0 (ae_iff.mp hQE))))
    · have hae : ∀ᵐ x ∂ν₁, 0 < T w (W ω) x :=
        hac.ae_le (ae_pos_of_isProbDensity (hT.isProbDensity hw (W ω)))
      simpa [S, not_lt] using ae_iff.mp hae
  let klInt : TrajSpace d → ℝ≥0∞ := fun ω ↦
    ∫⁻ x, ENNReal.ofReal (T w (W ω) x) *
      ENNReal.ofReal (InformationTheory.klFun (p₁ x / T w (W ω) x)) ∂μ
  have hklInt_meas : Measurable klInt :=
    ((hq_meas.ennreal_ofReal).mul
      ((InformationTheory.measurable_klFun.comp
        ((hp₁.measurable.comp measurable_snd).div hq_meas)).ennreal_ofReal)).lintegral_prod_right'
  have heq_ite : (fun ω ↦ densityKLDiv μ p₁ (looEstimate T k n i ω)) =
      A.piecewise klInt (fun _ ↦ ⊤) := by
    ext ω; dsimp only [Set.piecewise]; split_ifs with hω
    · have hac := (hA_iff ω).mp hω
      let Q := densityMeasure μ (T w (W ω))
      let _ := (hT.isProbDensity hw (W ω)).isProbabilityMeasure_densityMeasure
      have hQμ : Q ≪ μ := densityMeasure_absolutelyContinuous μ (T w (W ω))
      have hrn : ∀ᵐ x ∂Q, (ν₁.rnDeriv Q x).toReal = p₁ x / T w (W ω) x := by
        filter_upwards [hQμ.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := μ) hac),
          hQμ.ae_le (Measure.rnDeriv_withDensity μ hp₁.1.ennreal_ofReal),
          hQμ.ae_le (Measure.rnDeriv_withDensity μ (hT.isProbDensity hw (W ω)).1.ennreal_ofReal),
          ae_pos_of_isProbDensity (hT.isProbDensity hw (W ω))] with x hmul hpx hqx hpos
        change ν₁.rnDeriv Q x * Q.rnDeriv μ x = ν₁.rnDeriv μ x at hmul
        rw [show Q.rnDeriv μ x = ENNReal.ofReal (T w (W ω) x) from hqx,
          show ν₁.rnDeriv μ x = ENNReal.ofReal (p₁ x) from hpx] at hmul
        have hto := congrArg ENNReal.toReal hmul
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos.le,
          ENNReal.toReal_ofReal (hp₁.nonneg x)] at hto
        exact eq_div_of_mul_eq hpos.ne' hto
      have hfun_meas : Measurable (fun x : ObsSpace d ↦
          ENNReal.ofReal (InformationTheory.klFun (p₁ x / T w (W ω) x))) :=
        (InformationTheory.measurable_klFun.comp
          (hp₁.1.div (hT.isProbDensity hw (W ω)).1)).ennreal_ofReal
      change InformationTheory.klDiv ν₁ Q = klInt ω
      rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac,
        lintegral_congr_ae (hrn.mono fun x hx ↦ by rw [hx])]
      exact lintegral_densityMeasure (hT.isProbDensity hw (W ω)).1 hfun_meas
    · exact InformationTheory.klDiv_of_not_ac fun hac ↦ hω ((hA_iff ω).mpr hac)
  rw [heq_ite]; exact hklInt_meas.piecewise hA_meas measurable_const

/-- Integrability and exact expectation identity for the leave-one-out log-ratio
`log(p₁(X_i) / p̂^{n,k}_{-i}(X_i))` when `looKLLoss μ p₁ T k n i < ∞`. -/
theorem integral_log_div_looEstimate_eq_toReal_looKLLoss [SigmaFinite μ]
    {p₁ : ObsSpace d → ℝ} (hp₁ : IsProbDensity μ p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {k n i : ℕ}
    (hk1 : 1 ≤ k) (hki : k ≤ i) (hin : i ≤ n) (hkn : k < n)
    (hkl_fin : looKLLoss μ p₁ T k n i ≠ ⊤) :
    Integrable (fun ω ↦ Real.log (p₁ (seqObs d i ω) / looEstimate T k n i ω (seqObs d i ω)))
      (iidSeqMeasure μ p₁) ∧
      ∫ ω, Real.log (p₁ (seqObs d i ω) / looEstimate T k n i ω (seqObs d i ω))
        ∂iidSeqMeasure μ p₁ = (looKLLoss μ p₁ T k n i).toReal := by
  let P₁ := iidSeqMeasure μ p₁; let ν₁ := densityMeasure μ p₁
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  let _ := hp₁.isProbabilityMeasure_densityMeasure
  let w := n - k; have hw : 1 ≤ w := Nat.sub_pos_of_lt hkn
  let W : TrajSpace d → (Fin w → ObsSpace d) := looSample k n i
  have hW_meas : Measurable W := measurable_looSample k n i
  let φ : TrajSpace d → (Fin w → ObsSpace d) × ObsSpace d := fun ω ↦ (W ω, seqObs d i ω)
  have hφ_meas : Measurable φ := hW_meas.prodMk (measurable_seqObs d i)
  let F : (Fin w → ObsSpace d) × ObsSpace d → ℝ := fun z ↦ Real.log (p₁ z.2 / T w z.1 z.2)
  have hF_meas : Measurable F := Real.measurable_log.comp
    ((hp₁.measurable.comp measurable_snd).div ((hT.measurable_uncurry hw).comp measurable_id))
  have hF_abs : Measurable (fun z ↦ ENNReal.ofReal |F z|) :=
    (continuous_abs.measurable.comp hF_meas).ennreal_ofReal
  have hmap : P₁.map φ = (P₁.map W).prod ν₁ := by
    rw [map_looSample_prod_seqObs_iidSeqMeasure hp₁ hk1 hki hin,
      map_looSample_iidSeqMeasure hp₁ hk1 hki hin]
  have hkl_meas := measurable_densityKLDiv_loo hp₁ hT hk1 hki hin hkn
  have hae_lt : ∀ᵐ ω ∂P₁, densityKLDiv μ p₁ (looEstimate T k n i ω) < ⊤ :=
    ae_lt_top hkl_meas hkl_fin
  have hfin_int : HasFiniteIntegral F ((P₁.map W).prod ν₁) := by
    change ∫⁻ z, ‖F z‖ₑ ∂((P₁.map W).prod ν₁) < ⊤
    simp_rw [Real.eNorm_eq_ofReal_abs]
    rw [lintegral_prod _ hF_abs.aemeasurable, lintegral_map hF_abs.lintegral_prod_right' hW_meas]
    calc ∫⁻ ω, (∫⁻ x, ENNReal.ofReal |F (W ω, x)| ∂ν₁) ∂P₁
        ≤ ∫⁻ ω, (densityKLDiv μ p₁ (looEstimate T k n i ω) + 2) ∂P₁ :=
          lintegral_mono_ae (hae_lt.mono fun ω hω ↦
            lintegral_abs_log_div_le hp₁ (hT.isProbDensity hw (W ω)) hω.ne)
      _ = looKLLoss μ p₁ T k n i + 2 := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
            looKLLoss_def]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hkl_fin.lt_top, by simp⟩
  have hF_int : Integrable F ((P₁.map W).prod ν₁) := ⟨hF_meas.aestronglyMeasurable, hfin_int⟩
  refine ⟨(integrable_map_measure hF_meas.aestronglyMeasurable hφ_meas.aemeasurable).mp
    (hmap ▸ hF_int), ?_⟩
  calc ∫ ω, F (φ ω) ∂P₁
      = ∫ z, F z ∂((P₁.map W).prod ν₁) := by
        rw [← hmap, integral_map hφ_meas.aemeasurable hF_meas.aestronglyMeasurable]
    _ = ∫ s, (∫ x, F (s, x) ∂ν₁) ∂(P₁.map W) := MeasureTheory.integral_prod F hF_int
    _ = ∫ ω, (∫ x, F (W ω, x) ∂ν₁) ∂P₁ :=
        integral_map hW_meas.aemeasurable hF_int.integral_prod_left.aestronglyMeasurable
    _ = ∫ ω, (densityKLDiv μ p₁ (looEstimate T k n i ω)).toReal ∂P₁ :=
        integral_congr_ae (hae_lt.mono fun ω hω ↦
          (toReal_densityKLDiv_eq_integral hp₁ (hT.isProbDensity hw (W ω)) hω.ne).2.symm)
    _ = (looKLLoss μ p₁ T k n i).toReal := by
        rw [integral_toReal hkl_meas.aemeasurable hae_lt, looKLLoss_def]

private lemma nglrIncrement_shift (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    {t n i : ℕ} (ht : 1 ≤ t) (hti : t ≤ i) (ω : TrajSpace d) :
    nglrIncrement p₀ T t (t + n - 1) i ω =
      nglrIncrement p₀ T 1 n (i - t + 1) (seqShift (t - 1) ω) := by
  have hobs : seqObs d i ω = seqObs d (i - t + 1) (seqShift (t - 1) ω) := by
    change ω (i - 1) = ω (t - 1 + (i - t + 1 - 1)); congr 1; omega
  have hest : looEstimate T t (t + n - 1) i ω (seqObs d i ω) =
      looEstimate T 1 n (i - t + 1) (seqShift (t - 1) ω)
        (seqObs d (i - t + 1) (seqShift (t - 1) ω)) := by
    rw [← hobs, looEstimate_apply, looEstimate_apply]
    refine estimator_congr (fun m s ↦ T m s (seqObs d i ω)) (by omega) fun j hj1 hj2 ↦ ?_
    rw [looSample_def, looSample_def]; dsimp only
    split_ifs <;> [congr 1; omega; omega; congr 1] <;> omega
  rw [nglrIncrement_apply, nglrIncrement_apply, hest, hobs]

/-- Single-block post-change deviation bound: under LOO KL-loss and
averaged log-ratio second-moment bounds on block size `n ≥ 2` plus true log-likelihood ratio
lower-tail control, for any `1 ≤ ν ≤ t` the probability under `ℙ_ν` that the NGLR block sum over
`[t, t + n - 1]` falls below `b` is at most `2 * δ^2`. -/
theorem nglr_single_block_prob_le_of_bounds [SigmaFinite μ] {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    (_hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {n : ℕ} (hn2 : 2 ≤ n) {C₁ β₁ C₂ β₂ δ b : ℝ} (hδ₀ : 0 < δ) (_hδ₁ : δ < 1)
    (hC₁ : 0 ≤ C₁) (hβ₁ : 0 ≤ β₁) (hC₂ : 0 < C₂)
    (hb_le : b ≤ (1 - δ) * (n : ℝ) * (densityKLDiv μ p₁ p₀).toReal + (densityKLDiv μ p₁ p₀).toReal)
    (hkl_n : ∀ i ∈ Finset.Icc 1 n,
      looKLLoss μ p₁ T 1 n i ≤ ENNReal.ofReal (C₁ / ((n - 1 : ℕ) : ℝ) ^ β₁))
    (hm2_pos : ∀ i ∈ Finset.Icc 1 n,
      ∀ᵐ ω ∂iidSeqMeasure μ p₁, 0 < looEstimate T 1 n i ω (seqObs d i ω))
    (hm2_n : ∫⁻ ω, ENNReal.ofReal
      (((1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n,
        Real.log (p₁ (seqObs d i ω) / looEstimate T 1 n i ω (seqObs d i ω))) ^ 2)
      ∂iidSeqMeasure μ p₁ ≤ ENNReal.ofReal (C₂ / (n : ℝ) ^ β₂))
    (h_eps : Real.sqrt C₂ / (δ * (n : ℝ) ^ (β₂ / 2)) + 2 ^ β₁ * C₁ * (n : ℝ) ^ (-β₁) +
        (densityKLDiv μ p₁ p₀).toReal / (n : ℝ) ≤ (δ - δ ^ 2) * (densityKLDiv μ p₁ p₀).toReal)
    (h_true : (iidSeqMeasure μ p₁).real
      {ω | ∑ i ∈ Finset.Icc 1 n, Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω)) ≤
        (1 - δ ^ 2) * (n : ℝ) * (densityKLDiv μ p₁ p₀).toReal} ≤ δ ^ 2) :
    ∀ (ν t : ℕ), 1 ≤ ν → ν ≤ t →
      (changePointMeasure μ p₀ p₁ ν).real
        {ω | ∑ i ∈ Finset.Icc t (t + n - 1), nglrIncrement p₀ T t (t + n - 1) i ω < (b : EReal)} ≤
        2 * δ ^ 2 := by
  let P₁ := iidSeqMeasure μ p₁; let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  let I := (densityKLDiv μ p₁ p₀).toReal
  let L : ℕ → TrajSpace d → ℝ := fun i ω ↦
    Real.log (p₁ (seqObs d i ω) / looEstimate T 1 n i ω (seqObs d i ω))
  let Avg : TrajSpace d → ℝ := fun ω ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n, L i ω
  let m_avg : ℝ := ∫ ω, Avg ω ∂P₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_props (i : ℕ) (hi : i ∈ Finset.Icc 1 n) :
      Integrable (L i) P₁ ∧ ∫ ω, L i ω ∂P₁ = (looKLLoss μ p₁ T 1 n i).toReal :=
    have hi_m := Finset.mem_Icc.mp hi
    integral_log_div_looEstimate_eq_toReal_looKLLoss hp₁ hT le_rfl hi_m.1 hi_m.2 (by omega)
      ((hkl_n i hi).trans_lt ENNReal.ofReal_lt_top).ne
  have hAvg_int : Integrable Avg P₁ :=
    (integrable_finsetSum (Finset.Icc 1 n) fun i hi ↦ (hL_props i hi).1).const_mul _
  have hm_avg_eq :
      m_avg = (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n, (looKLLoss μ p₁ T 1 n i).toReal := by
    change ∫ ω, (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n, L i ω ∂P₁ = _
    rw [integral_const_mul, integral_finsetSum _ fun i hi ↦ (hL_props i hi).1]
    exact congrArg _ (Finset.sum_congr rfl fun i hi ↦ (hL_props i hi).2)
  have hm_avg_le : m_avg ≤ 2 ^ β₁ * C₁ * (n : ℝ) ^ (-β₁) := by
    have hdiv_nn : 0 ≤ C₁ / ((n - 1 : ℕ) : ℝ) ^ β₁ :=
      div_nonneg hC₁ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hcard : ((Finset.Icc 1 n).card : ℝ) = (n : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : n + 1 - 1 = n)
    have hsum_le : m_avg ≤ C₁ / ((n - 1 : ℕ) : ℝ) ^ β₁ :=
      (hm_avg_eq.le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ by
        simpa only [ENNReal.toReal_ofReal hdiv_nn] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl_n i hi)) (by positivity))).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp [hn_pos.ne'])
    have hn2_half : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - 1))
      linarith
    have hdiv_le := div_le_div_of_nonneg_left hC₁ (Real.rpow_pos_of_pos (by positivity) β₁)
      (Real.rpow_le_rpow (by positivity) hn2_half hβ₁)
    exact (hsum_le.trans hdiv_le).trans_eq (by
      rw [Real.div_rpow hn_pos.le zero_le_two, Real.rpow_neg hn_pos.le]
      field_simp [(Real.rpow_pos_of_pos hn_pos β₁).ne', (Real.rpow_pos_of_pos zero_lt_two β₁).ne'])
  have hAvg_meas : Measurable Avg := by
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
    exact Real.measurable_log.comp ((hp₁.measurable.comp (measurable_seqObs d i)).div
      ((hT.measurable_looEstimate (by omega : 1 < n) i).comp
        (measurable_id.prodMk (measurable_seqObs d i))))
  have hAvg_sq_int : Integrable (fun ω ↦ (Avg ω) ^ 2) P₁ :=
    ⟨(hAvg_meas.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦ sq_nonneg (Avg ω))).mpr
        (hm2_n.trans_lt ENNReal.ofReal_lt_top)⟩
  have hm2_real : ∫ ω, (Avg ω) ^ 2 ∂P₁ ≤ C₂ / (n : ℝ) ^ β₂ :=
    (ENNReal.ofReal_le_ofReal_iff (div_nonneg hC₂.le (Real.rpow_nonneg hn_pos.le _))).mp
      ((ofReal_integral_eq_lintegral_ofReal hAvg_sq_int
        (Eventually.of_forall fun ω ↦ sq_nonneg (Avg ω))).symm ▸ hm2_n)
  have hvar_eq : (fun ω ↦ (Avg ω - m_avg) ^ 2) =
      fun ω ↦ (Avg ω) ^ 2 - 2 * m_avg * Avg ω + m_avg ^ 2 := by ext ω; ring
  have hVar_int : Integrable (fun ω ↦ (Avg ω - m_avg) ^ 2) P₁ := by
    rw [hvar_eq]; exact (hAvg_sq_int.sub (hAvg_int.const_mul (2 * m_avg))).add (integrable_const _)
  have hVar_le : ∫ ω, (Avg ω - m_avg) ^ 2 ∂P₁ ≤ C₂ / (n : ℝ) ^ β₂ := by
    have hvar_id : ∫ ω, (Avg ω - m_avg) ^ 2 ∂P₁ = ∫ ω, (Avg ω) ^ 2 ∂P₁ - m_avg ^ 2 := by
      rw [hvar_eq, integral_add (f := fun ω ↦ (Avg ω) ^ 2 - 2 * m_avg * Avg ω)
          (g := fun _ ↦ m_avg ^ 2) (hAvg_sq_int.sub (hAvg_int.const_mul (2 * m_avg)))
          (integrable_const _), integral_sub (f := fun ω ↦ (Avg ω) ^ 2)
          (g := fun ω ↦ 2 * m_avg * Avg ω) hAvg_sq_int (hAvg_int.const_mul (2 * m_avg)),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      change ∫ ω, (Avg ω) ^ 2 ∂P₁ - 2 * m_avg * m_avg + m_avg ^ 2 = _; ring
    rw [hvar_id]; linarith [sq_nonneg m_avg]
  let r : ℝ := Real.sqrt C₂ / (δ * (n : ℝ) ^ (β₂ / 2))
  have hr_pos : 0 < r := by
    have : 0 < Real.sqrt C₂ := Real.sqrt_pos.mpr hC₂
    have : 0 < (n : ℝ) ^ (β₂ / 2) := Real.rpow_pos_of_pos hn_pos _; positivity
  let S₁ : Set (TrajSpace d) :=
    {ω | ∑ i ∈ Finset.Icc 1 n, Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω)) ≤
      (1 - δ ^ 2) * (n : ℝ) * I}
  let S₂ : Set (TrajSpace d) := {ω | r ≤ |Avg ω - m_avg|}
  have hS₂_prob : P₁.real S₂ ≤ δ ^ 2 := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ sq_nonneg (Avg ω - m_avg)) hVar_int (r ^ 2)
    have hsub : S₂ ⊆ {ω | r ^ 2 ≤ (Avg ω - m_avg) ^ 2} := fun ω hω ↦ by
      rw [mem_ofPred_eq, ← sq_abs (Avg ω - m_avg)]
      exact sq_le_sq' (by linarith [abs_nonneg (Avg ω - m_avg), hr_pos]) hω
    have hr2_le : r ^ 2 * P₁.real S₂ ≤ C₂ / (n : ℝ) ^ β₂ :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _))
        (sq_nonneg r)).trans (hmarkov.trans hVar_le)
    have hpow : ((n : ℝ) ^ (β₂ / 2)) ^ 2 = (n : ℝ) ^ β₂ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; norm_num
    have hr2_eq : r ^ 2 = C₂ / (δ ^ 2 * (n : ℝ) ^ β₂) := by
      dsimp only [r]; rw [div_pow, Real.sq_sqrt hC₂.le, mul_pow, hpow]
    have hnβ₂ : (n : ℝ) ^ β₂ ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    exact ((le_div_iff₀ (sq_pos_of_pos hr_pos)).mpr
      (mul_comm (P₁.real S₂) (r ^ 2) ▸ hr2_le)).trans_eq
      (by rw [hr2_eq]; field_simp [hnβ₂, hδ₀.ne', hC₂.ne'])
  have hae_pos : ∀ᵐ ω ∂P₁, ∀ i ∈ Finset.Icc 1 n,
      0 < p₁ (seqObs d i ω) ∧ 0 < p₀ (seqObs d i ω) ∧
        0 < looEstimate T 1 n i ω (seqObs d i ω) := by
    simpa only [Finset.mem_coe] using (ae_ball_iff (Finset.countable_toSet
      (Finset.Icc 1 n))).mpr fun i hi ↦
        (ae_pos_seqObs_iid hp₁ hp₁.measurable (ae_pos_of_isProbDensity hp₁) i).and
          ((ae_pos_seqObs_iid hp₁ hp₀.measurable
            (ae_pos_right_of_densityKLDiv_ne_top hp₀ hI_fin) i).and
            (hm2_pos i (Finset.mem_coe.mp hi)))
  let N₀ : Set (TrajSpace d) :=
    {ω | ¬ ∀ i ∈ Finset.Icc 1 n, 0 < p₁ (seqObs d i ω) ∧ 0 < p₀ (seqObs d i ω) ∧
      0 < looEstimate T 1 n i ω (seqObs d i ω)}
  have hN₀_zero : P₁.real N₀ = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (ae_iff.mp hae_pos)
  let E : Set (TrajSpace d) :=
    {ω | ∑ i ∈ Finset.Icc 1 n, nglrIncrement p₀ T 1 n i ω < (b : EReal)}
  have hE_sub : E ⊆ S₁ ∪ S₂ ∪ N₀ := by
    intro ω hω
    by_cases hpos : ω ∈ N₀; · exact Or.inr hpos
    by_cases hs1 : ω ∈ S₁; · exact Or.inl (Or.inl hs1)
    refine Or.inl (Or.inr ?_)
    have hpos' : ∀ i ∈ Finset.Icc 1 n, 0 < p₁ (seqObs d i ω) ∧ 0 < p₀ (seqObs d i ω) ∧
        0 < looEstimate T 1 n i ω (seqObs d i ω) := by simpa [N₀] using hpos
    let φ : ℝ →+ EReal := ⟨⟨fun x : ℝ ↦ (x : EReal), EReal.coe_zero⟩, EReal.coe_add⟩
    have hsum_eq : ∑ i ∈ Finset.Icc 1 n, nglrIncrement p₀ T 1 n i ω =
        (((∑ i ∈ Finset.Icc 1 n, llr p₀ p₁ (seqObs d i ω)) - (n : ℝ) * Avg ω : ℝ) : EReal) := by
      have hterm : ∀ i ∈ Finset.Icc 1 n,
          nglrIncrement p₀ T 1 n i ω = ((llr p₀ p₁ (seqObs d i ω) - L i ω : ℝ) : EReal) := by
        intro i hi; obtain ⟨hp1_i, hp0_i, hq_i⟩ := hpos' i hi; dsimp only [L]
        rw [nglrIncrement_apply, erealLogRatio_of_pos hq_i hp0_i, llr,
          Real.log_div hq_i.ne' hp0_i.ne', Real.log_div hp1_i.ne' hp0_i.ne',
          Real.log_div hp1_i.ne' hq_i.ne']
        congr 1; ring
      have hdiff : ((∑ i ∈ Finset.Icc 1 n, (llr p₀ p₁ (seqObs d i ω) - L i ω) : ℝ) : EReal) =
          ∑ i ∈ Finset.Icc 1 n, ((llr p₀ p₁ (seqObs d i ω) - L i ω : ℝ) : EReal) :=
        map_sum φ _ _
      rw [Finset.sum_congr rfl hterm, ← hdiff, Finset.sum_sub_distrib]
      dsimp only [Avg]; rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul]
    have hlt_b : (∑ i ∈ Finset.Icc 1 n, llr p₀ p₁ (seqObs d i ω)) - (n : ℝ) * Avg ω < b :=
      EReal.coe_lt_coe_iff.mp (hsum_eq ▸ hω)
    have hgt_true : (1 - δ ^ 2) * (n : ℝ) * I <
        ∑ i ∈ Finset.Icc 1 n, llr p₀ p₁ (seqObs d i ω) := by simpa [S₁, llr] using hs1
    have hAvg_gt : (δ - δ ^ 2) * I - I / (n : ℝ) < Avg ω := by
      have hdiv := div_lt_div_of_pos_right (by linarith :
        (δ - δ ^ 2) * I * (n : ℝ) - I < Avg ω * (n : ℝ)) hn_pos
      rwa [sub_div, mul_div_cancel_right₀ _ hn_pos.ne',
        mul_div_cancel_right₀ _ hn_pos.ne'] at hdiv
    exact (by linarith [h_eps, hm_avg_le] : r < Avg ω - m_avg).le.trans (le_abs_self _)
  have hE_prob : P₁.real E ≤ 2 * δ ^ 2 := by
    linarith [measureReal_mono hE_sub (measure_ne_top P₁ _),
      measureReal_union_le (μ := P₁) (S₁ ∪ S₂) N₀, measureReal_union_le (μ := P₁) S₁ S₂,
      h_true, hS₂_prob, hN₀_zero]
  have hE_meas : MeasurableSet E := by
    refine measurableSet_lt (α := EReal) (Finset.measurable_sum _ fun j hj ↦ ?_) measurable_const
    have hj' := Finset.mem_Icc.mp hj
    exact (measurable_nglrIncrement hT hp₀.measurable le_rfl hj'.1 hj'.2
      (by omega)).mono ((obsFiltration d).le n) le_rfl
  intro ν t hν hνt
  have ht1 : 1 ≤ t := hν.trans hνt
  have hpre : {ω | ∑ i ∈ Finset.Icc t (t + n - 1), nglrIncrement p₀ T t (t + n - 1) i ω <
        (b : EReal)} =
      seqShift (t - 1) ⁻¹' E := by
    ext ω; simp only [E, mem_preimage, mem_ofPred_eq]
    have hsum_shift : ∑ i ∈ Finset.Icc t (t + n - 1), nglrIncrement p₀ T t (t + n - 1) i ω =
        ∑ j ∈ Finset.Icc 1 n, nglrIncrement p₀ T 1 n j (seqShift (t - 1) ω) :=
      Finset.sum_bij (fun i _ ↦ i - t + 1)
        (fun i hi ↦ let ⟨_, _⟩ := Finset.mem_Icc.mp hi; Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by
          have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega)
        (fun j hj ↦ let ⟨_, _⟩ := Finset.mem_Icc.mp hj
          ⟨t + j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun i hi ↦ nglrIncrement_shift p₀ T ht1 (Finset.mem_Icc.mp hi).1 ω)
    rw [hsum_shift]
  rw [hpre, measureReal_def, ← Measure.map_apply (measurable_seqShift (t - 1)) hE_meas,
    map_seqShift_changePointMeasure hp₀ hp₁ hνt]
  exact hE_prob

end Papers.arxiv_2311_15128

end
