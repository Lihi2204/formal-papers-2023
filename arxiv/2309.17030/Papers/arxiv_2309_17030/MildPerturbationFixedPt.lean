module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Magal, "A return-to-home model with
   commuting people and workers", arXiv:2309.17030, https://arxiv.org/abs/2309.17030v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2309_17030.MildPerturbation

import PaperLib.Analysis.UnboundedOperator.Hille
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Weighted `L¹_α` Contraction `(3.22)` and Duhamel Mild Solution (Section 3.3)

Formalizes the weighted `L¹_α((0, ∞); L¹(ℝ²))` contraction fixed-point problem `(3.22)` and the
resulting Duhamel mild solution of the full diffusion–convection problem `(3.14)`
(`Magal-article.tex:896-925`), proved entirely under standard Lean axioms:

1. Weighted kernel contraction constant `convDiffContractK hε C hC α` (`K(α)`) with positivity,
   monotonicity, `K(α) → 0` as `α → +∞`, and existence of `α₀ > 0` with `K(α₀) < 1`.
2. Weighted Lebesgue space `WeightedL1 α := Lp L1R2 1 (weightedExpMeasure α)` with `L¹_α` norm
   integral representation and local `L¹(0, T; L¹(ℝ²))` integrability.
3. Weighted orbit `convCompDiffOrbitWeighted`, Volterra operator `convDiffVolterra` via Tonelli
   and Fubini, contracting affine map `convDiffFixedMap`, and unique fixed point `fullConvFixPt`
   satisfying `(3.22)` almost everywhere on `(0, ∞)`.
4. Duhamel mild solution `fullMildSol`, its continuity on `[0, ∞)`, and verification of
   `IsFullMildSol` via Fubini and Hille's closed-operator theorem for `A` and `B_y`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_17030

open Filter MeasureTheory Set TauCeti.Semigroups Topology
open scoped ENNReal NNReal

/-! ### Section 1: Weighted kernel contraction constant `K(α)` (`Magal-article.tex:896-905`) -/

/-- Weighted kernel constant `K(α) = κ (√π / (ε √α) + 1 / α)` for `(3.22)`. -/
def convDiffContractK {ε : ℝ} (_hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (α : ℝ) : ℝ :=
  convCompDiffKappa C hC * (Real.sqrt Real.pi / (ε * Real.sqrt α) + 1 / α)

theorem convDiffContractK_def {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (α : ℝ) :
    convDiffContractK hε C hC α =
      convCompDiffKappa C hC * (Real.sqrt Real.pi / (ε * Real.sqrt α) + 1 / α) :=
  (rfl)

theorem convDiffContractK_eq_integral {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {α : ℝ} (hα : 0 < α) :
    convDiffContractK hε C hC α = convCompDiffKappa C hC *
      ∫ r in Ioi (0 : ℝ), Real.exp (-(α * r)) * (1 / Real.sqrt (ε ^ 2 * r) + 1) := by
  rw [convDiffContractK_def, integral_convDiffKernel_mul_exp hε hα]

theorem convDiffContractK_pos {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {α : ℝ} (hα : 0 < α) : 0 < convDiffContractK hε C hC α := by
  rw [convDiffContractK_def]
  have hκ := convCompDiffKappa_pos C hC; have hpi := Real.pi_pos; positivity

theorem convDiffContractK_antitone {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂) :
    convDiffContractK hε C hC α₂ ≤ convDiffContractK hε C hC α₁ := by
  rw [convDiffContractK_def, convDiffContractK_def]
  have hκ := (convCompDiffKappa_pos C hC).le
  have hsq : Real.sqrt α₁ ≤ Real.sqrt α₂ := Real.sqrt_le_sqrt hle
  have hs1 : 0 < ε * Real.sqrt α₁ := mul_pos hε (Real.sqrt_pos.mpr hα₁)
  gcongr

theorem tendsto_convDiffContractK_atTop {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) :
    Tendsto (convDiffContractK hε C hC) atTop (𝓝 0) := by
  rw [show convDiffContractK hε C hC = fun α ↦
      convCompDiffKappa C hC * (Real.sqrt Real.pi / (ε * Real.sqrt α) + 1 / α) from
    funext (convDiffContractK_def hε C hC)]
  have h1 : Tendsto (fun α : ℝ ↦ Real.sqrt Real.pi / (ε * Real.sqrt α)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_const_nhds.pos_mul_atTop hε Real.tendsto_sqrt_atTop)
  have h2 : Tendsto (fun α : ℝ ↦ (1 : ℝ) / α) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa using tendsto_const_nhds.mul (h1.add h2)

theorem exists_convDiffContractK_lt_one {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) :
    ∃ α₀ > 0, convDiffContractK hε C hC α₀ < 1 :=
  (((tendsto_convDiffContractK_atTop hε C hC).eventually (Iio_mem_nhds one_pos)).and
    (eventually_gt_atTop (0 : ℝ))).exists.imp fun _ ⟨hK, hα⟩ ↦ ⟨hα, hK⟩

/-! ### Section 2: Weighted Banach space `L¹_α((0, ∞); L¹(ℝ²))` -/

private def expWeight (α t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(α * t)))

private lemma measurable_expWeight (α : ℝ) : Measurable (expWeight α) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id').neg).measurable.ennreal_ofReal

private lemma expWeight_ne_top (α t : ℝ) : expWeight α t ≠ ⊤ := ENNReal.ofReal_ne_top

private lemma expWeight_ne_zero (α t : ℝ) : expWeight α t ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

/-- Exponentially weighted Lebesgue measure `e^{-α t} dt` on `(0, ∞)`. -/
def weightedExpMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun t ↦ ENNReal.ofReal (Real.exp (-(α * t)))

theorem weightedExpMeasure_def (α : ℝ) :
    weightedExpMeasure α =
      (volume.restrict (Ioi 0)).withDensity fun t ↦ ENNReal.ofReal (Real.exp (-(α * t))) :=
  (rfl)

/-- Weighted Bochner–Lebesgue space `L¹_α((0, ∞); L¹(ℝ²))` (`Magal-article.tex:906-914`). -/
abbrev WeightedL1 (α : ℝ) : Type := Lp L1R2 1 (weightedExpMeasure α)

theorem sigmaFinite_weightedExpMeasure (α : ℝ) : SigmaFinite (weightedExpMeasure α) :=
  SigmaFinite.withDensity_of_ne_top' (expWeight_ne_top α)

theorem ae_weightedExpMeasure_iff {α : ℝ} {p : ℝ → Prop} :
    (∀ᵐ t ∂weightedExpMeasure α, p t) ↔ ∀ᵐ t ∂(volume.restrict (Ioi 0)), p t := by
  change (∀ᵐ t ∂((volume.restrict (Ioi 0)).withDensity (expWeight α)), p t) ↔ _
  rw [ae_withDensity_iff (measurable_expWeight α)]
  exact ⟨fun h ↦ h.mono fun t ht ↦ ht (expWeight_ne_zero α t), fun h ↦ h.mono fun t ht _ ↦ ht⟩

theorem integrable_weightedExpMeasure_iff {α : ℝ} {f : ℝ → L1R2} :
    Integrable f (weightedExpMeasure α) ↔
      IntegrableOn (fun t : ℝ ↦ Real.exp (-(α * t)) • f t) (Ioi 0) := by
  change Integrable f ((volume.restrict (Ioi 0)).withDensity (expWeight α)) ↔
    Integrable (fun t : ℝ ↦ Real.exp (-(α * t)) • f t) (volume.restrict (Ioi 0))
  have h := integrable_withDensity_iff_integrable_smul' (E := L1R2)
    (μ := volume.restrict (Ioi 0)) (measurable_expWeight α)
    (ae_of_all _ fun t ↦ (expWeight_ne_top α t).lt_top) (g := f)
  simpa only [expWeight, ENNReal.toReal_ofReal (Real.exp_pos _).le] using h

private lemma aestronglyMeasurable_Ioi_of_mem_weightedL1 {α : ℝ} (f : WeightedL1 α) :
    AEStronglyMeasurable (f : ℝ → L1R2) (volume.restrict (Ioi 0)) := by
  have hint := integrable_weightedExpMeasure_iff.mp (memLp_one_iff_integrable.mp (Lp.memLp f))
  have hsm : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (α * t) • (Real.exp (-(α * t)) • (f : ℝ → L1R2) t))
      (volume.restrict (Ioi 0)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id')).aestronglyMeasurable.smul
      hint.aestronglyMeasurable
  refine hsm.congr (ae_of_all _ fun t ↦ ?_)
  dsimp only; rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

theorem norm_weightedL1_eq_integral {α : ℝ} (f : WeightedL1 α) :
    ‖f‖ = ∫ t in Ioi (0 : ℝ), Real.exp (-(α * t)) * ‖(f : ℝ → L1R2) t‖ := by
  have h_int := integrable_weightedExpMeasure_iff.mp (memLp_one_iff_integrable.mp (Lp.memLp f))
  have hlhs : ‖f‖ = (∫⁻ t, ‖(f : ℝ → L1R2) t‖ₑ ∂weightedExpMeasure α).toReal := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.memLp f).aestronglyMeasurable]
  have h_wd : ∀ g : ℝ → ℝ≥0∞, AEMeasurable g (weightedExpMeasure α) →
      ∫⁻ t, g t ∂weightedExpMeasure α = ∫⁻ t in Ioi (0 : ℝ), expWeight α t * g t := fun g hg ↦ by
    change ∫⁻ t, g t ∂((volume.restrict (Ioi 0)).withDensity (expWeight α)) = _
    have hg' : AEMeasurable g ((volume.restrict (Ioi 0)).withDensity (expWeight α)) := hg
    rw [lintegral_withDensity_eq_lintegral_mul₀' (measurable_expWeight α).aemeasurable hg']; rfl
  have hden : ∫⁻ t, ‖(f : ℝ → L1R2) t‖ₑ ∂weightedExpMeasure α =
      ∫⁻ t in Ioi (0 : ℝ), ‖Real.exp (-(α * t)) • (f : ℝ → L1R2) t‖ₑ := by
    rw [h_wd _ (Lp.memLp f).aestronglyMeasurable.eNorm]
    refine lintegral_congr fun t ↦ ?_
    dsimp only [expWeight]; rw [eNorm_smul, Real.eNorm_eq_ofReal (Real.exp_pos _).le]
  have hrhs : (∫⁻ t in Ioi (0 : ℝ), ‖Real.exp (-(α * t)) • (f : ℝ → L1R2) t‖ₑ).toReal =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(α * t)) * ‖(f : ℝ → L1R2) t‖ := by
    rw [← integral_norm_eq_lintegral_eNorm h_int.aestronglyMeasurable]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hlhs, hden, hrhs]

private lemma integrableOn_Ioc_of_exp_mul (α : ℝ) {f : ℝ → L1R2} (t : ℝ)
    (h_exp : IntegrableOn (fun r : ℝ ↦ Real.exp (-(α * r)) • f r) (Ioi 0))
    (h_meas : AEStronglyMeasurable f (volume.restrict (Ioc 0 t))) :
    IntegrableOn f (Ioc 0 t) := by
  refine ((h_exp.mono_set Ioc_subset_Ioi_self).norm.const_mul
    (Real.exp (|α| * max t 0))).mono' h_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hle : α * r ≤ |α| * max t 0 := (mul_le_mul_of_nonneg_right (le_abs_self α) hr.1.le).trans
    (mul_le_mul_of_nonneg_left (hr.2.trans (le_max_left t 0)) (abs_nonneg α))
  calc ‖f r‖ = Real.exp (α * r) * (Real.exp (-(α * r)) * ‖f r‖) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (|α| * max t 0) * ‖Real.exp (-(α * r)) • f r‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (by positivity)

theorem integrableOn_Ioc_of_mem_weightedL1 {α : ℝ} (f : WeightedL1 α) (T : ℝ) :
    IntegrableOn (f : ℝ → L1R2) (Ioc 0 T) :=
  integrableOn_Ioc_of_exp_mul α T
    (integrable_weightedExpMeasure_iff.mp (memLp_one_iff_integrable.mp (Lp.memLp f)))
    ((aestronglyMeasurable_Ioi_of_mem_weightedL1 f).mono_measure
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))

/-! ### Section 3: Fixed-point operator and unique fixed point for `(3.22)` -/

/-- Weighted orbit `t ↦ B_y T_{ε²Δ}(t) v₀` in `WeightedL1 α`. -/
def convCompDiffOrbitWeighted {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (v₀ : L1R2) : WeightedL1 α :=
  (memLp_one_iff_integrable.mpr (integrable_weightedExpMeasure_iff.mpr
    (integrableOn_exp_mul_convCompDiffOpFun hε C hC hα v₀))).toLp
    (fun t ↦ convCompDiffOpFun hε C hC t v₀)

theorem convCompDiffOrbitWeighted_def {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (v₀ : L1R2) :
    convCompDiffOrbitWeighted hε C hC hα v₀ =
      (memLp_one_iff_integrable.mpr (integrable_weightedExpMeasure_iff.mpr
        (integrableOn_exp_mul_convCompDiffOpFun hε C hC hα v₀))).toLp
        (fun t ↦ convCompDiffOpFun hε C hC t v₀) :=
  (rfl)

theorem convCompDiffOrbitWeighted_ae_eq {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (v₀ : L1R2) :
    (convCompDiffOrbitWeighted hε C hC hα v₀ : ℝ → L1R2) =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ convCompDiffOpFun hε C hC t v₀ :=
  ae_weightedExpMeasure_iff.mp (MemLp.coeFn_toLp _)

theorem norm_convCompDiffOrbitWeighted_le {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (v₀ : L1R2) :
    ‖convCompDiffOrbitWeighted hε C hC hα v₀‖ ≤ convDiffContractK hε C hC α * ‖v₀‖ := by
  let w := convCompDiffOrbitWeighted hε C hC hα v₀
  have h_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(α * t)) * ‖(w : ℝ → L1R2) t‖) (Ioi 0) :=
    IntegrableOn.congr_fun
      (integrable_weightedExpMeasure_iff.mp (memLp_one_iff_integrable.mp (Lp.memLp w))).norm
      (fun t _ ↦ by rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]) measurableSet_Ioi
  have hae := convCompDiffOrbitWeighted_ae_eq hε C hC hα v₀
  rw [norm_weightedL1_eq_integral]
  calc ∫ t in Ioi (0 : ℝ), Real.exp (-(α * t)) * ‖(w : ℝ → L1R2) t‖
      = ∫ t in Ioi (0 : ℝ), Real.exp (-(α * t)) * ‖convCompDiffOpFun hε C hC t v₀‖ :=
        integral_congr_ae (hae.mono fun t ht ↦ by dsimp only; rw [ht])
    _ ≤ ∫ t in Ioi (0 : ℝ), (convCompDiffKappa C hC * ‖v₀‖) *
          (Real.exp (-(α * t)) * (1 / Real.sqrt (ε ^ 2 * t) + 1)) := by
        refine setIntegral_mono_ae_restrict
          (Integrable.congr h_int (hae.mono fun t ht ↦ by dsimp only; rw [ht]))
          ((integrableOn_exp_mul_convDiffKernel hε hα).const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        have hle := (convCompDiffOpFun hε C hC t).le_of_opNorm_le
          (norm_convCompDiffOpFun_le hε C hC ht) v₀
        exact (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans_eq (by ring)
    _ = convDiffContractK hε C hC α * ‖v₀‖ := by
        rw [integral_const_mul, show convCompDiffKappa C hC * ‖v₀‖ *
            ∫ t in Ioi (0 : ℝ), Real.exp (-(α * t)) * (1 / Real.sqrt (ε ^ 2 * t) + 1) =
          ‖v₀‖ * (convCompDiffKappa C hC *
            ∫ t in Ioi (0 : ℝ), Real.exp (-(α * t)) * (1 / Real.sqrt (ε ^ 2 * t) + 1))
          from by ring, ← convDiffContractK_eq_integral hε C hC hα]; ring

/-- Pointwise Volterra convolution `t ↦ ∫₀^t B_y T_{ε²Δ}(t - σ) w(σ) dσ`. -/
def convDiffVolterraFun {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (w : ℝ → L1R2) (t : ℝ) : L1R2 :=
  ∫ s in Ioc 0 t, convCompDiffOpFun hε C hC (t - s) (w s)

theorem convDiffVolterraFun_def {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (w : ℝ → L1R2) :
    convDiffVolterraFun hε C hC w =
      fun t ↦ ∫ s in Ioc 0 t, convCompDiffOpFun hε C hC (t - s) (w s) :=
  (rfl)

@[simp]
theorem convDiffVolterraFun_apply {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (w : ℝ → L1R2) (t : ℝ) :
    convDiffVolterraFun hε C hC w t =
      ∫ s in Ioc 0 t, convCompDiffOpFun hε C hC (t - s) (w s) :=
  (rfl)

private def volterraIntegrand {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (α : ℝ) (w : ℝ → L1R2) (p : ℝ × ℝ) : L1R2 :=
  Real.exp (-(α * p.1)) • convCompDiffOpFun hε C hC (p.1 - p.2) (w p.2)

private lemma aestronglyMeasurable_convCompDiff_prod {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {μ : Measure (ℝ × ℝ)} {w : ℝ → L1R2}
    (hw : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ w p.2) μ) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ convCompDiffOpFun hε C hC (p.1 - p.2) (w p.2)) μ := by
  refine hw.apply_of_forall_of_continuousAt (fun u ↦ ?_)
    (ae_of_all _ fun p ↦ (convCompDiffOpFun hε C hC (p.1 - p.2)).continuous.continuousAt)
  let ν : Measure ℝ := Measure.map (fun p : ℝ × ℝ ↦ p.1 - p.2) μ
  have h_ind : AEStronglyMeasurable
      ((Ioi (0 : ℝ)).indicator (fun r : ℝ ↦ convCompDiffOpFun hε C hC r u)) ν :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
      ((continuousOn_convCompDiffOpFun_apply hε C hC u).aestronglyMeasurable measurableSet_Ioi)
  have h_eq : (Ioi (0 : ℝ)).indicator (fun r : ℝ ↦ convCompDiffOpFun hε C hC r u) =
      fun r ↦ convCompDiffOpFun hε C hC r u := by
    funext r; by_cases hr : 0 < r
    · simp [hr]
    · simp [hr, convCompDiffOpFun_of_nonpos hε C hC (le_of_not_gt hr)]
  exact (h_eq ▸ h_ind).comp_measurable (measurable_fst.sub measurable_snd)

private lemma lintegral_volterraIntegrand_le {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (w : WeightedL1 α) :
    ∫⁻ p : ℝ × ℝ, ‖volterraIntegrand hε C hC α w p‖ₑ
        ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) ≤
      ENNReal.ofReal (convDiffContractK hε C hC α * ‖w‖) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  have hmeas_w : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (w : ℝ → L1R2) p.2) (μ₀.prod μ₀) :=
    (aestronglyMeasurable_Ioi_of_mem_weightedL1 w).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  let κ := convCompDiffKappa C hC
  let k : ℝ → ℝ := fun r ↦
    if 0 < r then κ * (Real.exp (-(α * r)) * (1 / Real.sqrt (ε ^ 2 * r) + 1)) else 0
  have hk_meas : Measurable k := Measurable.ite measurableSet_Ioi (measurable_const.mul
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id').neg).measurable.mul
      ((measurable_const.div (Real.continuous_sqrt.comp
        (continuous_const.mul continuous_id')).measurable).add measurable_const))) measurable_const
  have hk_nn : ∀ r : ℝ, 0 ≤ k r := fun r ↦ by
    have := convCompDiffKappa_pos C hC; dsimp only [k]; split_ifs <;> positivity
  have hk_lint : ∫⁻ r : ℝ, ENNReal.ofReal (k r) = ENNReal.ofReal (convDiffContractK hε C hC α) := by
    have hind : (Ioi (0 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (k r)) =
        fun r ↦ ENNReal.ofReal (k r) := by funext r; by_cases hr : 0 < r <;> simp [hr, k]
    have hk_int : IntegrableOn k (Ioi 0) :=
      IntegrableOn.congr_fun ((integrableOn_exp_mul_convDiffKernel hε hα).const_mul κ)
        (fun r (hr : 0 < r) ↦ by dsimp only [k]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h])
        measurableSet_Ioi
    rw [← hind, lintegral_indicator measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal hk_int (ae_of_all _ hk_nn),
      convDiffContractK_eq_integral hε C hC hα, ← integral_const_mul]
    exact congrArg ENNReal.ofReal (setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
      dsimp only [k]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h])
  have hpt : ∀ p : ℝ × ℝ, ‖volterraIntegrand hε C hC α w p‖ₑ ≤
      ENNReal.ofReal (k (p.1 - p.2)) *
        ENNReal.ofReal (Real.exp (-(α * p.2)) * ‖(w : ℝ → L1R2) p.2‖) := fun ⟨t, s⟩ ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (hk_nn _)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [volterraIntegrand]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases hts : 0 < t - s
    · have hle := (convCompDiffOpFun hε C hC (t - s)).le_of_opNorm_le
        (norm_convCompDiffOpFun_le hε C hC hts) ((w : ℝ → L1R2) s)
      have hexp : Real.exp (-(α * t)) = Real.exp (-(α * (t - s))) * Real.exp (-(α * s)) := by
        rw [← Real.exp_add]; congr 1; ring
      refine (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans_eq ?_
      rw [hexp]; dsimp only [k]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hts h]; ring
    · rw [convCompDiffOpFun_of_nonpos hε C hC (le_of_not_gt hts), zero_apply, norm_zero, mul_zero]
      exact mul_nonneg (hk_nn _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have hae_rhs : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (k (p.1 - p.2)) *
      ENNReal.ofReal (Real.exp (-(α * p.2)) * ‖(w : ℝ → L1R2) p.2‖)) (μ₀.prod μ₀) :=
    ((hk_meas.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal).aemeasurable.mul
      (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_snd).neg).aestronglyMeasurable.mul
          hmeas_w.norm)).aemeasurable
  have hw_lint : ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-(α * s)) * ‖(w : ℝ → L1R2) s‖) ∂μ₀ =
      ENNReal.ofReal ‖w‖ := by
    have hw_int : Integrable (fun s : ℝ ↦ Real.exp (-(α * s)) * ‖(w : ℝ → L1R2) s‖) μ₀ :=
      IntegrableOn.congr_fun
        (integrable_weightedExpMeasure_iff.mp (memLp_one_iff_integrable.mp (Lp.memLp w))).norm
        (fun s _ ↦ by rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]) measurableSet_Ioi
    rw [← ofReal_integral_eq_lintegral_ofReal hw_int
      (ae_of_all _ fun s ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)),
      norm_weightedL1_eq_integral]
  calc ∫⁻ p : ℝ × ℝ, ‖volterraIntegrand hε C hC α w p‖ₑ ∂(μ₀.prod μ₀)
      ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (k (p.1 - p.2)) *
          ENNReal.ofReal (Real.exp (-(α * p.2)) * ‖(w : ℝ → L1R2) p.2‖) ∂(μ₀.prod μ₀) :=
        lintegral_mono hpt
    _ = ∫⁻ s : ℝ, (∫⁻ t : ℝ, ENNReal.ofReal (k (t - s)) ∂μ₀) *
          ENNReal.ofReal (Real.exp (-(α * s)) * ‖(w : ℝ → L1R2) s‖) ∂μ₀ := by
        rw [lintegral_prod_symm _ hae_rhs]
        exact lintegral_congr fun s ↦ by
          dsimp only; exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∫⁻ s : ℝ, ENNReal.ofReal (convDiffContractK hε C hC α) *
          ENNReal.ofReal (Real.exp (-(α * s)) * ‖(w : ℝ → L1R2) s‖) ∂μ₀ := by
        refine lintegral_mono fun s ↦ mul_le_mul' ?_ le_rfl
        calc ∫⁻ t : ℝ, ENNReal.ofReal (k (t - s)) ∂μ₀
            ≤ ∫⁻ t : ℝ, ENNReal.ofReal (k (t - s)) ∂volume := setLIntegral_le_lintegral _ _
          _ = ∫⁻ t : ℝ, ENNReal.ofReal (k t) ∂volume := by
              simp_rw [sub_eq_add_neg]
              exact lintegral_add_right_eq_self (fun t ↦ ENNReal.ofReal (k t)) (-s)
          _ = ENNReal.ofReal (convDiffContractK hε C hC α) := hk_lint
    _ = ENNReal.ofReal (convDiffContractK hε C hC α * ‖w‖) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hw_lint,
          ← ENNReal.ofReal_mul (convDiffContractK_pos hε C hC hα).le]

private lemma integrable_volterraIntegrand {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (w : WeightedL1 α) :
    Integrable (volterraIntegrand hε C hC α w)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  have hmeas_w : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (w : ℝ → L1R2) p.2) (μ₀.prod μ₀) :=
    (aestronglyMeasurable_Ioi_of_mem_weightedL1 w).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  exact ⟨(Real.continuous_exp.comp
    (continuous_const.mul continuous_fst).neg).aestronglyMeasurable.smul
    (aestronglyMeasurable_convCompDiff_prod hε C hC hmeas_w),
    (lintegral_volterraIntegrand_le hε C hC hα w).trans_lt ENNReal.ofReal_lt_top⟩

private lemma integral_volterraIntegrand_snd_eq {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (α : ℝ) (w : ℝ → L1R2) (t : ℝ) :
    ∫ s in Ioi (0 : ℝ), volterraIntegrand hε C hC α w (t, s) =
      Real.exp (-(α * t)) • convDiffVolterraFun hε C hC w t := by
  have hind : EqOn ((Ioc (0 : ℝ) t).indicator (fun s ↦ volterraIntegrand hε C hC α w (t, s)))
      (fun s ↦ volterraIntegrand hε C hC α w (t, s)) (Ioi 0) := fun s (hs : 0 < s) ↦ by
    by_cases hst : s ≤ t
    · rw [indicator_of_mem (⟨hs, hst⟩ : s ∈ Ioc 0 t)]
    · rw [indicator_of_notMem (fun h : s ∈ Ioc 0 t ↦ hst h.2)]
      dsimp only [volterraIntegrand]
      rw [convCompDiffOpFun_of_nonpos hε C hC (sub_nonpos.mpr (le_of_not_ge hst)),
        zero_apply, smul_zero]
  rw [← setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr Ioc_subset_Ioi_self]
  dsimp only [volterraIntegrand]; rw [integral_smul, convDiffVolterraFun_apply]

private lemma integrableOn_exp_mul_convDiffVolterraFun {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (w : WeightedL1 α) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(α * t)) • convDiffVolterraFun hε C hC w t) (Ioi 0) :=
  IntegrableOn.congr_fun (integrable_volterraIntegrand hε C hC hα w).integral_prod_left
    (fun t _ ↦ integral_volterraIntegrand_snd_eq hε C hC α w t) measurableSet_Ioi

private lemma ae_integrableOn_volterra {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (w : WeightedL1 α) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      IntegrableOn (fun s ↦ convCompDiffOpFun hε C hC (t - s) ((w : ℝ → L1R2) s)) (Ioc 0 t) := by
  have hprod := integrable_volterraIntegrand hε C hC hα w
  filter_upwards [(integrable_prod_iff hprod.aestronglyMeasurable).mp hprod |>.1] with t ht
  have heq : (Real.exp (α * t) • fun y ↦ volterraIntegrand hε C hC α w (t, y)) =
      fun s ↦ convCompDiffOpFun hε C hC (t - s) ((w : ℝ → L1R2) s) := by
    funext s; dsimp only [Pi.smul_apply, volterraIntegrand]
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  exact (heq ▸ ht.smul (Real.exp (α * t))).mono_measure
    (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)

private lemma norm_convDiffVolterraFun_weighted_le {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (w : WeightedL1 α) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(α * t)) * ‖convDiffVolterraFun hε C hC w t‖ ≤
      convDiffContractK hε C hC α * ‖w‖ := by
  have hprod := integrable_volterraIntegrand hε C hC hα w
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  have h_lhs : Integrable (fun t : ℝ ↦ Real.exp (-(α * t)) * ‖convDiffVolterraFun hε C hC w t‖)
      μ₀ :=
    IntegrableOn.congr_fun (integrableOn_exp_mul_convDiffVolterraFun hε C hC hα w).norm
      (fun t _ ↦ by rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]) measurableSet_Ioi
  have h_le : ∫ t : ℝ, Real.exp (-(α * t)) * ‖convDiffVolterraFun hε C hC w t‖ ∂μ₀ ≤
      ∫ t : ℝ, ∫ s : ℝ, ‖volterraIntegrand hε C hC α w (t, s)‖ ∂μ₀ ∂μ₀ := by
    refine integral_mono_ae h_lhs hprod.norm.integral_prod_left (ae_of_all _ fun t ↦ ?_)
    dsimp only; rw [← Real.norm_of_nonneg (Real.exp_pos (-(α * t))).le, ← norm_smul,
      ← integral_volterraIntegrand_snd_eq hε C hC α w t]
    exact norm_integral_le_integral_norm _
  have h_eq : ∫ t : ℝ, ∫ s : ℝ, ‖volterraIntegrand hε C hC α w (t, s)‖ ∂μ₀ ∂μ₀ =
      (∫⁻ p : ℝ × ℝ, ‖volterraIntegrand hε C hC α w p‖ₑ ∂(μ₀.prod μ₀)).toReal := by
    rw [← integral_prod (fun p ↦ ‖volterraIntegrand hε C hC α w p‖) hprod.norm,
      integral_norm_eq_lintegral_eNorm hprod.aestronglyMeasurable]
  rw [← ENNReal.toReal_ofReal (mul_nonneg (convDiffContractK_pos hε C hC hα).le (norm_nonneg w))]
  exact h_le.trans (h_eq.trans_le
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_volterraIntegrand_le hε C hC hα w)))

private def convDiffVolterraLp {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (w : WeightedL1 α) : WeightedL1 α :=
  (memLp_one_iff_integrable.mpr (integrable_weightedExpMeasure_iff.mpr
    (integrableOn_exp_mul_convDiffVolterraFun hε C hC hα w))).toLp
    (convDiffVolterraFun hε C hC w)

private lemma convDiffVolterraLp_ae_eq {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (w : WeightedL1 α) :
    (convDiffVolterraLp hε C hC hα w : ℝ → L1R2) =ᵐ[volume.restrict (Ioi 0)]
      convDiffVolterraFun hε C hC w :=
  ae_weightedExpMeasure_iff.mp (MemLp.coeFn_toLp _)

/-- Volterra integral operator `(V w)(t) = ∫₀^t B_y T_{ε²Δ}(t - σ) w(σ) dσ` on
`WeightedL1 α`. -/
def convDiffVolterra {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (hα : 0 < α) : WeightedL1 α →L[ℝ] WeightedL1 α :=
  LinearMap.mkContinuous
    { toFun := convDiffVolterraLp hε C hC hα
      map_add' := fun w₁ w₂ ↦ by
        rw [Lp.ext_iff]; refine ae_weightedExpMeasure_iff.mpr ?_
        have hw := ae_weightedExpMeasure_iff.mp (Lp.coeFn_add w₁ w₂)
        filter_upwards [convDiffVolterraLp_ae_eq hε C hC hα (w₁ + w₂),
          ae_weightedExpMeasure_iff.mp
            (Lp.coeFn_add (convDiffVolterraLp hε C hC hα w₁) (convDiffVolterraLp hε C hC hα w₂)),
          convDiffVolterraLp_ae_eq hε C hC hα w₁, convDiffVolterraLp_ae_eq hε C hC hα w₂,
          ae_integrableOn_volterra hε C hC hα w₁,
          ae_integrableOn_volterra hε C hC hα w₂] with t h1 h2 h3 h4 hi1 hi2
        rw [h1, h2, Pi.add_apply, h3, h4, convDiffVolterraFun_apply, convDiffVolterraFun_apply,
          convDiffVolterraFun_apply, ← integral_add hi1 hi2]
        exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hw).mono
          fun s hs ↦ by dsimp only; rw [hs, Pi.add_apply, map_add])
      map_smul' := fun c w ↦ by
        rw [Lp.ext_iff]; refine ae_weightedExpMeasure_iff.mpr ?_
        have hw := ae_weightedExpMeasure_iff.mp (Lp.coeFn_smul c w)
        filter_upwards [convDiffVolterraLp_ae_eq hε C hC hα (c • w),
          ae_weightedExpMeasure_iff.mp
            (Lp.coeFn_smul c (convDiffVolterraLp hε C hC hα w)),
          convDiffVolterraLp_ae_eq hε C hC hα w] with t h1 h2 h3
        dsimp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, convDiffVolterraFun_apply, convDiffVolterraFun_apply,
          ← integral_smul]
        exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hw).mono
          fun s hs ↦ by dsimp only; rw [hs, Pi.smul_apply, map_smul]) }
    (convDiffContractK hε C hC α)
    fun w ↦ by
      change ‖convDiffVolterraLp hε C hC hα w‖ ≤ convDiffContractK hε C hC α * ‖w‖
      rw [norm_weightedL1_eq_integral]
      calc ∫ t in Ioi (0 : ℝ),
            Real.exp (-(α * t)) * ‖(convDiffVolterraLp hε C hC hα w : ℝ → L1R2) t‖
          = ∫ t in Ioi (0 : ℝ), Real.exp (-(α * t)) * ‖convDiffVolterraFun hε C hC w t‖ :=
            integral_congr_ae
              ((convDiffVolterraLp_ae_eq hε C hC hα w).mono fun t ht ↦ by dsimp only; rw [ht])
        _ ≤ convDiffContractK hε C hC α * ‖w‖ :=
            norm_convDiffVolterraFun_weighted_le hε C hC hα w

theorem convDiffVolterra_ae_eq {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (w : WeightedL1 α) :
    (convDiffVolterra hε C hC hα w : ℝ → L1R2) =ᵐ[volume.restrict (Ioi 0)]
      convDiffVolterraFun hε C hC w :=
  convDiffVolterraLp_ae_eq hε C hC hα w

theorem norm_convDiffVolterra_le {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) :
    ‖convDiffVolterra hε C hC hα‖ ≤ convDiffContractK hε C hC α :=
  LinearMap.mkContinuous_norm_le _ (convDiffContractK_pos hε C hC hα).le _

theorem norm_convDiffVolterra_apply_le {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (w : WeightedL1 α) :
    ‖convDiffVolterra hε C hC hα w‖ ≤ convDiffContractK hε C hC α * ‖w‖ :=
  (convDiffVolterra hε C hC hα).le_of_opNorm_le (norm_convDiffVolterra_le hε C hC hα) w

/-- Contraction affine map `Φ(v₀)(w) = B_y T_{ε²Δ}(·) v₀ + V(w)` on `WeightedL1 α` for
`(3.22)`. -/
def convDiffFixedMap {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (hα : 0 < α) (v₀ : L1R2) (w : WeightedL1 α) : WeightedL1 α :=
  convCompDiffOrbitWeighted hε C hC hα v₀ + convDiffVolterra hε C hC hα w

theorem convDiffFixedMap_def {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (hα : 0 < α) (v₀ : L1R2) :
    convDiffFixedMap hε C hC hα v₀ =
      fun w ↦ convCompDiffOrbitWeighted hε C hC hα v₀ + convDiffVolterra hε C hC hα w :=
  (rfl)

@[simp]
theorem convDiffFixedMap_apply {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (v₀ : L1R2) (w : WeightedL1 α) :
    convDiffFixedMap hε C hC hα v₀ w =
      convCompDiffOrbitWeighted hε C hC hα v₀ + convDiffVolterra hε C hC hα w :=
  (rfl)

theorem contractingWith_convDiffFixedMap {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (hK : convDiffContractK hε C hC α < 1)
    (v₀ : L1R2) :
    ContractingWith
      ⟨convDiffContractK hε C hC α, (convDiffContractK_pos hε C hC hα).le⟩
      (convDiffFixedMap hε C hC hα v₀) := by
  refine ⟨by exact_mod_cast hK, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, convDiffFixedMap_apply, convDiffFixedMap_apply,
    add_sub_add_left_eq_sub, ← map_sub]
  exact norm_convDiffVolterra_apply_le hε C hC hα (w₁ - w₂)

/-- Unique fixed point `w ∈ WeightedL1 α` of `(3.22)`. -/
def fullConvFixPt {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (hα : 0 < α) (hK : convDiffContractK hε C hC α < 1) (v₀ : L1R2) : WeightedL1 α :=
  (contractingWith_convDiffFixedMap hε C hC hα hK v₀).efixedPoint
    (convDiffFixedMap hε C hC hα v₀) 0 (edist_ne_top 0 _)

theorem fullConvFixPt_def {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (hα : 0 < α) (hK : convDiffContractK hε C hC α < 1) (v₀ : L1R2) :
    fullConvFixPt hε C hC hα hK v₀ =
      (contractingWith_convDiffFixedMap hε C hC hα hK v₀).efixedPoint
        (convDiffFixedMap hε C hC hα v₀) 0 (edist_ne_top 0 _) :=
  (rfl)

theorem fullConvFixPt_isFixedPt {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (hK : convDiffContractK hε C hC α < 1)
    (v₀ : L1R2) :
    Function.IsFixedPt (convDiffFixedMap hε C hC hα v₀)
      (fullConvFixPt hε C hC hα hK v₀) :=
  (contractingWith_convDiffFixedMap hε C hC hα hK v₀).efixedPoint_isFixedPt (edist_ne_top 0 _)

theorem eq_fullConvFixPt_of_isFixedPt {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (hK : convDiffContractK hε C hC α < 1)
    (v₀ : L1R2) {w : WeightedL1 α}
    (hw : Function.IsFixedPt (convDiffFixedMap hε C hC hα v₀) w) :
    w = fullConvFixPt hε C hC hα hK v₀ :=
  (contractingWith_convDiffFixedMap hε C hC hα hK v₀).fixedPoint_unique' hw
    (fullConvFixPt_isFixedPt hε C hC hα hK v₀)

theorem fullConvFixPt_ae_eq {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (hK : convDiffContractK hε C hC α < 1)
    (v₀ : L1R2) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      (fullConvFixPt hε C hC hα hK v₀ : ℝ → L1R2) t =
        convCompDiffOpFun hε C hC t v₀ +
          ∫ s in Ioc 0 t, convCompDiffOpFun hε C hC (t - s)
            ((fullConvFixPt hε C hC hα hK v₀ : ℝ → L1R2) s) := by
  let w := fullConvFixPt hε C hC hα hK v₀
  have hfp : w = convCompDiffOrbitWeighted hε C hC hα v₀ + convDiffVolterra hε C hC hα w := by
    simpa [convDiffFixedMap_apply] using (fullConvFixPt_isFixedPt hε C hC hα hK v₀).eq.symm
  have hadd := ae_weightedExpMeasure_iff.mp
    (Lp.coeFn_add (convCompDiffOrbitWeighted hε C hC hα v₀) (convDiffVolterra hε C hC hα w))
  filter_upwards [hadd, convCompDiffOrbitWeighted_ae_eq hε C hC hα v₀,
    convDiffVolterra_ae_eq hε C hC hα w] with t h1 h2 h3
  have hfp_t := congrArg (fun f : WeightedL1 α ↦ (f : ℝ → L1R2) t) hfp
  rw [hfp_t, h1, Pi.add_apply, h2, h3, convDiffVolterraFun_apply]

/-! ### Section 4: Duhamel mild solution `fullMildSol` (`TH3.9` integral formula) -/

/-- Duhamel mild solution `v(t) = T_{ε²Δ}(t) v₀ + ∫₀^t T_{ε²Δ}(t - σ) w(σ) dσ` generated by
the fixed point `w` of `(3.22)`. -/
def fullMildSol {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (hα : 0 < α) (hK : convDiffContractK hε C hC α < 1) (v₀ : L1R2) (t : ℝ) : L1R2 :=
  diffOp ε t v₀ +
    ∫ s in Ioc 0 t, diffOp ε (t - s) ((fullConvFixPt hε C hC hα hK v₀ : ℝ → L1R2) s)

theorem fullMildSol_def {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (hα : 0 < α) (hK : convDiffContractK hε C hC α < 1) (v₀ : L1R2) :
    fullMildSol hε C hC hα hK v₀ =
      fun t ↦ diffOp ε t v₀ +
        ∫ s in Ioc 0 t, diffOp ε (t - s) ((fullConvFixPt hε C hC hα hK v₀ : ℝ → L1R2) s) :=
  (rfl)

@[simp]
theorem fullMildSol_apply {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (hα : 0 < α) (hK : convDiffContractK hε C hC α < 1) (v₀ : L1R2) (t : ℝ) :
    fullMildSol hε C hC hα hK v₀ t =
      diffOp ε t v₀ +
        ∫ s in Ioc 0 t, diffOp ε (t - s) ((fullConvFixPt hε C hC hα hK v₀ : ℝ → L1R2) s) :=
  (rfl)

theorem fullMildSol_zero {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (hα : 0 < α) (hK : convDiffContractK hε C hC α < 1) (v₀ : L1R2) :
    fullMildSol hε C hC hα hK v₀ 0 = v₀ := by
  simp

private lemma aestronglyMeasurable_diffOp_sub (ε t : ℝ) {w : ℝ → L1R2} {s : Set ℝ}
    (hw : AEStronglyMeasurable w (volume.restrict s)) :
    AEStronglyMeasurable (fun r : ℝ ↦ diffOp ε (t - r) (w r)) (volume.restrict s) :=
  hw.apply_of_forall_of_continuousAt
    (fun u ↦ ((continuous_diffOp_apply ε u).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun r ↦ (diffOp ε (t - r)).continuous.continuousAt)

private lemma continuousOn_duhamel_weighted {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (hK : convDiffContractK hε C hC α < 1)
    (v₀ : L1R2) :
    ContinuousOn (fun t : ℝ ↦
      ∫ s in Ioc 0 t, diffOp ε (t - s) ((fullConvFixPt hε C hC hα hK v₀ : ℝ → L1R2) s))
      (Ici 0) := by
  intro t₀ (ht₀ : 0 ≤ t₀)
  let w : ℝ → L1R2 := (fullConvFixPt hε C hC hα hK v₀ : ℝ → L1R2)
  let T : ℝ := t₀ + 1
  have hw_int : IntegrableOn w (Ioc 0 T) :=
    integrableOn_Ioc_of_mem_weightedL1 (fullConvFixPt hε C hC hα hK v₀) T
  let F : ℝ → ℝ → L1R2 := fun t s ↦ (Ioc 0 t).indicator (fun r ↦ diffOp ε (t - r) (w r)) s
  have hF_eq : ∀ t ∈ Icc (0 : ℝ) T,
      (∫ s in Ioc 0 t, diffOp ε (t - s) (w s)) = ∫ s in Ioc 0 T, F t s := fun t ht ↦ by
    dsimp only [F]
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_right ht.2)]
  have hF_meas : ∀ᶠ t in 𝓝[Icc (0 : ℝ) T] t₀,
      AEStronglyMeasurable (F t) (volume.restrict (Ioc 0 T)) :=
    Eventually.of_forall fun t ↦
      (aestronglyMeasurable_diffOp_sub ε t hw_int.aestronglyMeasurable).indicator measurableSet_Ioc
  have hF_bound : ∀ᶠ t in 𝓝[Icc (0 : ℝ) T] t₀,
      ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), ‖F t s‖ ≤ ‖w s‖ :=
    Eventually.of_forall fun t ↦ ae_of_all _ fun s ↦ by
      dsimp only [F]
      by_cases hs : s ∈ Ioc 0 t
      · rw [indicator_of_mem hs]; exact diffOp_apply_norm_le ε (t - s) (w s)
      · rw [indicator_of_notMem hs, norm_zero]; exact norm_nonneg _
  have hF_lim : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      Tendsto (fun t ↦ F t s) (𝓝[Icc (0 : ℝ) T] t₀) (𝓝 (F t₀ s)) := by
    have hne : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), s ≠ t₀ := by
      rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with s hs hst
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · have hcont : Tendsto (fun t ↦ diffOp ε (t - s) (w s))
          (𝓝[Icc (0 : ℝ) T] t₀) (𝓝 (diffOp ε (t₀ - s) (w s))) :=
        ((continuous_diffOp_apply ε (w s)).comp
          (continuous_id.sub continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : (fun t ↦ F t s) =ᶠ[𝓝[Icc (0 : ℝ) T] t₀] fun t ↦ diffOp ε (t - s) (w s) := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with t (ht : s < t)
        dsimp only [F]; rw [indicator_of_mem (⟨hs.1, ht.le⟩ : s ∈ Ioc 0 t)]
      have ht₀_eq : F t₀ s = diffOp ε (t₀ - s) (w s) := by
        dsimp only [F]; rw [indicator_of_mem (⟨hs.1, hlt.le⟩ : s ∈ Ioc 0 t₀)]
      rw [ht₀_eq]
      exact hcont.congr' hev.symm
    · have hev : (fun t ↦ F t s) =ᶠ[𝓝[Icc (0 : ℝ) T] t₀] fun _ ↦ (0 : L1R2) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with t (ht : t < s)
        dsimp only [F]; rw [indicator_of_notMem fun h : s ∈ Ioc 0 t ↦ not_lt.mpr h.2 ht]
      have ht₀_eq : F t₀ s = 0 := by
        dsimp only [F]; rw [indicator_of_notMem fun h : s ∈ Ioc 0 t₀ ↦ not_lt.mpr h.2 hgt]
      rw [ht₀_eq]
      exact tendsto_const_nhds.congr' hev.symm
  have h_tendsto : Tendsto (fun t ↦ ∫ s in Ioc 0 T, F t s)
      (𝓝[Icc (0 : ℝ) T] t₀) (𝓝 (∫ s in Ioc 0 T, F t₀ s)) :=
    tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖w s‖) hF_meas hF_bound
      hw_int.norm hF_lim
  have h_cont_icc : ContinuousWithinAt (fun t : ℝ ↦ ∫ s in Ioc 0 t, diffOp ε (t - s) (w s))
      (Icc 0 T) t₀ := by
    change Tendsto (fun t : ℝ ↦ ∫ s in Ioc 0 t, diffOp ε (t - s) (w s))
      (𝓝[Icc (0 : ℝ) T] t₀) (𝓝 (∫ s in Ioc 0 t₀, diffOp ε (t₀ - s) (w s)))
    rw [hF_eq t₀ ⟨ht₀, by linarith⟩]
    exact h_tendsto.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hF_eq t ht).symm)
  have h_nhds : Icc 0 T ∈ 𝓝[Ici 0] t₀ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio T, Iio_mem_nhds (by linarith), fun t ⟨htT, ht0⟩ ↦ ⟨ht0, le_of_lt htT⟩⟩
  exact h_cont_icc.mono_of_mem_nhdsWithin h_nhds

theorem continuousOn_fullMildSol {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (hK : convDiffContractK hε C hC α < 1)
    (v₀ : L1R2) :
    ContinuousOn (fullMildSol hε C hC hα hK v₀) (Ici 0) := by
  rw [fullMildSol_def]
  exact (continuous_diffOp_apply ε v₀).continuousOn.add
    (continuousOn_duhamel_weighted hε C hC hα hK v₀)

private lemma isClosed_convGen_local (C : R2 → R2) (hC : IsAdmissibleVelocity C) :
    (convGen C hC).IsClosed := by
  rw [convGen_def]; exact (convSemigroup C hC).toStronglyContinuousSemigroup.isClosed_generator

private lemma diffGen_integral_orbit (ε : ℝ) (u : L1R2) (t : ℝ) :
    ∃ hmem : (∫ r in Ioc 0 t, diffOp ε r u) ∈ (diffGen ε).domain,
      diffGen ε ⟨∫ r in Ioc 0 t, diffOp ε r u, hmem⟩ = diffOp ε t u - u := by
  have hmem0 := (diffSemigroup ε).toStronglyContinuousSemigroup.integral_orbit_mem_domain u t
  have hmem : (∫ r in Ioc 0 t, diffOp ε r u) ∈ (diffGen ε).domain := by
    rw [diffGen_domain_eq]; simpa only [← diffOp_def] using hmem0
  refine ⟨hmem, ?_⟩
  have hcongr : ∀ {A B : L1R2 →ₗ.[ℝ] L1R2} (_ : A = B) {x y : L1R2}
      (hx : x ∈ A.domain) (hy : y ∈ B.domain), x = y → A ⟨x, hx⟩ = B ⟨y, hy⟩ := by
    rintro A B rfl x y hx hy rfl; rfl
  have heq_int : ∫ r in Ioc 0 t, diffOp ε r u =
      ∫ r in Ioc 0 t, (diffSemigroup ε).toStronglyContinuousSemigroup.realOperator r u := by
    simp_rw [diffOp_def]
  rw [hcongr (diffGen_def ε) hmem
    (by rw [StronglyContinuousSemigroup.generator_domain]; exact hmem0) heq_int,
    (diffSemigroup ε).toStronglyContinuousSemigroup.generator_integral_orbit u t, ← diffOp_def]

private lemma convGen_integral_diffOp {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (v₀ : L1R2) (t : ℝ) :
    ∃ hmem : (∫ r in Ioc 0 t, diffOp ε r v₀) ∈ (convGen C hC).domain,
      convGen C hC ⟨∫ r in Ioc 0 t, diffOp ε r v₀, hmem⟩ =
        ∫ r in Ioc 0 t, convCompDiffOpFun hε C hC r v₀ := by
  let f₁ : ℝ → L1R2 := fun r ↦ if 0 < r then diffOp ε r v₀ else 0
  have hf₁_mem : ∀ r : ℝ, f₁ r ∈ (convGen C hC).domain := fun r ↦ by
    dsimp only [f₁]; split_ifs with hr
    · exact diffOp_mem_domain_convGen hε hC hr v₀
    · exact (convGen C hC).domain.zero_mem
  have hf₁_eq : EqOn f₁ (fun r ↦ diffOp ε r v₀) (Ioc 0 t) := fun r hr ↦ by
    dsimp only [f₁]; exact ite_eq_left_iff.mpr fun h ↦ absurd hr.1 h
  have hf₁_int : IntegrableOn f₁ (Ioc 0 t) :=
    ((continuous_diffOp_apply ε v₀).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).congr_fun (fun r hr ↦ (hf₁_eq hr).symm) measurableSet_Ioc
  have hBf₁_eq : EqOn (fun r ↦ convGen C hC ⟨f₁ r, hf₁_mem r⟩)
      (fun r ↦ convCompDiffOpFun hε C hC r v₀) (Ioc 0 t) := fun r hr ↦ by
    have h2 : (⟨f₁ r, hf₁_mem r⟩ : (convGen C hC).domain) =
        ⟨diffOp ε r v₀, diffOp_mem_domain_convGen hε hC hr.1 v₀⟩ := Subtype.ext (hf₁_eq hr)
    dsimp only
    rw [h2, ← convCompDiffOp_apply hε C hC hr.1 v₀, ← convCompDiffOpFun_of_pos hε C hC hr.1]
  have hBf₁_int : IntegrableOn (fun r ↦ convGen C hC ⟨f₁ r, hf₁_mem r⟩) (Ioc 0 t) :=
    (integrableOn_Ioc_of_exp_mul α t (integrableOn_exp_mul_convCompDiffOpFun hε C hC hα v₀)
      (((continuousOn_convCompDiffOpFun_apply hε C hC v₀).mono
        Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)).congr_fun
      (fun r hr ↦ (hBf₁_eq hr).symm) measurableSet_Ioc
  have hmem0 := PaperLib.LinearPMap.IsClosed.hille_setIntegral_mem_domain
    (isClosed_convGen_local C hC) hf₁_mem hf₁_int hBf₁_int
  have heq_I₁ : ∫ r in Ioc 0 t, f₁ r = ∫ r in Ioc 0 t, diffOp ε r v₀ :=
    setIntegral_congr_fun measurableSet_Ioc hf₁_eq
  refine ⟨heq_I₁ ▸ hmem0, ?_⟩
  have hsub : (⟨∫ r in Ioc 0 t, diffOp ε r v₀, heq_I₁ ▸ hmem0⟩ : (convGen C hC).domain) =
      ⟨∫ r in Ioc 0 t, f₁ r, hmem0⟩ := Subtype.ext heq_I₁.symm
  rw [congrArg (convGen C hC) hsub,
    PaperLib.LinearPMap.IsClosed.hille_setIntegral_eq
      (isClosed_convGen_local C hC) hf₁_mem hf₁_int hBf₁_int]
  exact setIntegral_congr_fun measurableSet_Ioc hBf₁_eq

private lemma duhamel_fubini_ops {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (hK : convDiffContractK hε C hC α < 1)
    (v₀ : L1R2) {t : ℝ} (_ht : 0 ≤ t) :
    let w := (fullConvFixPt hε C hC hα hK v₀ : ℝ → L1R2)
    let I₂ := ∫ r in Ioc 0 t, ∫ s in Ioc 0 r, diffOp ε (r - s) (w s)
    ∃ (h_diff : I₂ ∈ (diffGen ε).domain) (h_conv : I₂ ∈ (convGen C hC).domain),
      diffGen ε ⟨I₂, h_diff⟩ =
        (∫ s in Ioc 0 t, diffOp ε (t - s) (w s)) - ∫ s in Ioc 0 t, w s ∧
      convGen C hC ⟨I₂, h_conv⟩ = ∫ r in Ioc 0 t, convDiffVolterraFun hε C hC w r := by
  intro w I₂
  let μt : Measure ℝ := volume.restrict (Ioc 0 t)
  have h_fin : IsFiniteMeasure μt := ⟨by simp [μt]⟩
  have hw_ioc : Integrable w μt := integrableOn_Ioc_of_mem_weightedL1 _ t
  let G : ℝ × ℝ → L1R2 := fun p ↦ if p.2 < p.1 then diffOp ε (p.1 - p.2) (w p.2) else 0
  have hG_meas : AEStronglyMeasurable G (μt.prod μt) := by
    have h_op : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ diffOp ε (p.1 - p.2) (w p.2))
        (μt.prod μt) :=
      (hw_ioc.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).apply_of_forall_of_continuousAt
        (fun u ↦ ((continuous_diffOp_apply ε u).comp
          (continuous_fst.sub continuous_snd)).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ (diffOp ε (p.1 - p.2)).continuous.continuousAt)
    have hind : {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ diffOp ε (p.1 - p.2) (w p.2)) = G := by
      ext p; by_cases hp : p.2 < p.1 <;> simp [G, hp]
    exact hind ▸ h_op.indicator (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hG_int : Integrable G (μt.prod μt) := by
    refine (hw_ioc.norm.comp_snd μt).mono' hG_meas (ae_of_all _ fun p ↦ ?_)
    dsimp only [G]; split_ifs
    · exact diffOp_apply_norm_le ε (p.1 - p.2) (w p.2)
    · rw [norm_zero]; exact norm_nonneg _
  have h_inner_r : ∀ r ∈ Ioc 0 t,
      ∫ s in Ioc 0 r, diffOp ε (r - s) (w s) = ∫ s : ℝ, G (r, s) ∂μt := fun r hr ↦ by
    have hind : EqOn ((Ioo (0 : ℝ) r).indicator (fun s ↦ diffOp ε (r - s) (w s)))
        (fun s ↦ G (r, s)) (Ioc 0 t) := fun s hs ↦ by
      dsimp only [G]; by_cases hsr : s < r
      · rw [indicator_of_mem (⟨hs.1, hsr⟩ : s ∈ Ioo 0 r), ite_eq_left_iff.mpr fun h ↦ absurd hsr h]
      · rw [indicator_of_notMem fun h : s ∈ Ioo 0 r ↦ hsr h.2,
          ite_eq_right_iff.mpr fun h ↦ absurd h hsr]
    rw [← setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := r)),
      ← setIntegral_congr_fun measurableSet_Ioc hind, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hr.2))]
  have hI₂_eq : I₂ = ∫ p : ℝ × ℝ, G p ∂(μt.prod μt) := by
    rw [integral_prod G hG_int]; exact setIntegral_congr_fun measurableSet_Ioc h_inner_r
  have hG_conv_mem : ∀ p : ℝ × ℝ, G p ∈ (convGen C hC).domain := fun p ↦ by
    dsimp only [G]; split_ifs with hp
    · exact diffOp_mem_domain_convGen hε hC (sub_pos.mpr hp) (w p.2)
    · exact (convGen C hC).domain.zero_mem
  have hBG_eq : ∀ p : ℝ × ℝ,
      convGen C hC ⟨G p, hG_conv_mem p⟩ = convCompDiffOpFun hε C hC (p.1 - p.2) (w p.2) :=
    fun ⟨r, s⟩ ↦ by
      dsimp only [G]; split_ifs with hsr
      · rw [← convCompDiffOp_apply hε C hC (sub_pos.mpr hsr) (w s),
          ← convCompDiffOpFun_of_pos hε C hC (sub_pos.mpr hsr)]
      · rw [convCompDiffOpFun_of_nonpos hε C hC (sub_nonpos.mpr (le_of_not_gt hsr)), zero_apply]
        exact (convGen C hC).map_zero
  have hBG_int : Integrable (fun p : ℝ × ℝ ↦ convGen C hC ⟨G p, hG_conv_mem p⟩) (μt.prod μt) := by
    simp_rw [hBG_eq]
    have h_meas : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ convCompDiffOpFun hε C hC (p.1 - p.2) (w p.2)) (μt.prod μt) :=
      aestronglyMeasurable_convCompDiff_prod hε C hC
        (hw_ioc.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have h_vol : Integrable (volterraIntegrand hε C hC α w) (μt.prod μt) :=
      (integrable_volterraIntegrand hε C hC hα (fullConvFixPt hε C hC hα hK v₀)).mono_measure
        (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
          (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
    have h_ae : ∀ᵐ p : ℝ × ℝ ∂(μt.prod μt), p ∈ (Ioc 0 t) ×ˢ (Ioc 0 t) := by
      change ∀ᵐ p ∂((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))), _
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    refine (h_vol.norm.const_mul (Real.exp (α * t))).mono' h_meas (h_ae.mono fun p hp ↦ ?_)
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp.1.2 hα.le)
    calc ‖convCompDiffOpFun hε C hC (p.1 - p.2) (w p.2)‖
        = Real.exp (α * p.1) * ‖volterraIntegrand hε C hC α w p‖ := by
          dsimp only [volterraIntegrand]
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
            add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (α * t) * ‖volterraIntegrand hε C hC α w p‖ :=
          mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
  have h_conv0 := PaperLib.LinearPMap.IsClosed.hille_integral_mem_domain
    (isClosed_convGen_local C hC) hG_conv_mem hG_int hBG_int
  have h_conv_eq : convGen C hC ⟨I₂, hI₂_eq.symm ▸ h_conv0⟩ =
      ∫ r in Ioc 0 t, convDiffVolterraFun hε C hC w r := by
    have hsub : (⟨I₂, hI₂_eq.symm ▸ h_conv0⟩ : (convGen C hC).domain) =
        ⟨∫ p : ℝ × ℝ, G p ∂(μt.prod μt), h_conv0⟩ := Subtype.ext hI₂_eq
    rw [congrArg (convGen C hC) hsub,
      PaperLib.LinearPMap.IsClosed.hille_integral_eq
        (isClosed_convGen_local C hC) hG_conv_mem hG_int hBG_int]
    have hBG_int' : Integrable (fun p : ℝ × ℝ ↦ convCompDiffOpFun hε C hC (p.1 - p.2) (w p.2))
        (μt.prod μt) := by simpa only [hBG_eq] using hBG_int
    simp_rw [hBG_eq]; rw [integral_prod _ hBG_int']
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [convDiffVolterraFun_apply]
    have hind : EqOn ((Ioc (0 : ℝ) r).indicator
          (fun s ↦ convCompDiffOpFun hε C hC (r - s) (w s)))
        (fun s ↦ convCompDiffOpFun hε C hC (r - s) (w s)) (Ioc 0 t) := fun s hs ↦ by
      dsimp only; by_cases hsr : s ∈ Ioc 0 r
      · rw [indicator_of_mem hsr]
      · have hle : r - s ≤ 0 := sub_nonpos.mpr (le_of_not_ge fun h ↦ hsr ⟨hs.1, h⟩)
        rw [indicator_of_notMem hsr, convCompDiffOpFun_of_nonpos hε C hC hle, zero_apply]
    rw [← setIntegral_congr_fun measurableSet_Ioc hind, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_right hr.2)]
  let h' : ℝ → L1R2 := fun s ↦
    if s ∈ Ioc 0 t then ∫ u in Ioc 0 (t - s), diffOp ε u (w s) else 0
  have hh'_mem : ∀ s : ℝ, h' s ∈ (diffGen ε).domain := fun s ↦ by
    dsimp only [h']; split_ifs
    · exact (diffGen_integral_orbit ε (w s) (t - s)).1
    · exact (diffGen ε).domain.zero_mem
  have hh'_eq : EqOn h' (fun s ↦ ∫ r : ℝ, G (r, s) ∂μt) (Ioc 0 t) := fun s hs ↦ by
    dsimp only [h']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
    have hind : EqOn ((Ioc s t).indicator (fun r ↦ diffOp ε (r - s) (w s)))
        (fun r ↦ G (r, s)) (Ioc 0 t) := fun r hr ↦ by
      dsimp only [G]; by_cases hrs : s < r
      · rw [indicator_of_mem (⟨hrs, hr.2⟩ : r ∈ Ioc s t), ite_eq_left_iff.mpr fun h ↦ absurd hrs h]
      · rw [indicator_of_notMem fun h : r ∈ Ioc s t ↦ hrs h.1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hrs]
    rw [← setIntegral_congr_fun measurableSet_Ioc hind, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_left hs.1.le), ← intervalIntegral.integral_of_le hs.2,
      intervalIntegral.integral_comp_sub_right (fun u ↦ diffOp ε u (w s)) s, sub_self,
      intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2)]
  have hI₂_symm : I₂ = ∫ s in Ioc 0 t, h' s := by
    rw [hI₂_eq, integral_prod_symm G hG_int]
    exact setIntegral_congr_fun measurableSet_Ioc hh'_eq.symm
  have hh'_int : IntegrableOn h' (Ioc 0 t) :=
    IntegrableOn.congr_fun hG_int.integral_prod_right (fun s hs ↦ (hh'_eq hs).symm)
      measurableSet_Ioc
  have hAh'_eq : EqOn (fun s ↦ diffGen ε ⟨h' s, hh'_mem s⟩)
      (fun s ↦ diffOp ε (t - s) (w s) - w s) (Ioc 0 t) := fun s hs ↦ by
    have hs_eq : h' s = ∫ u in Ioc 0 (t - s), diffOp ε u (w s) := by
      dsimp only [h']; exact ite_eq_left_iff.mpr fun h ↦ absurd hs h
    obtain ⟨hmem_s, hgen_s⟩ := diffGen_integral_orbit ε (w s) (t - s)
    have hsub : (⟨h' s, hh'_mem s⟩ : (diffGen ε).domain) = ⟨_, hmem_s⟩ := Subtype.ext hs_eq
    dsimp only; rw [hsub, hgen_s]
  have h_semi : IntegrableOn (fun s ↦ diffOp ε (t - s) (w s)) (Ioc 0 t) :=
    hw_ioc.norm.mono' (aestronglyMeasurable_diffOp_sub ε t hw_ioc.aestronglyMeasurable)
      (ae_of_all _ fun s ↦ diffOp_apply_norm_le ε (t - s) (w s))
  have hAh'_int : IntegrableOn (fun s ↦ diffGen ε ⟨h' s, hh'_mem s⟩) (Ioc 0 t) :=
    (h_semi.sub hw_ioc).congr_fun (fun s hs ↦ (hAh'_eq hs).symm) measurableSet_Ioc
  have h_diff0 := PaperLib.LinearPMap.IsClosed.hille_setIntegral_mem_domain
    (isClosed_diffGen ε) hh'_mem hh'_int hAh'_int
  refine ⟨hI₂_symm.symm ▸ h_diff0, hI₂_eq.symm ▸ h_conv0, ?_, h_conv_eq⟩
  have hsub : (⟨I₂, hI₂_symm.symm ▸ h_diff0⟩ : (diffGen ε).domain) =
      ⟨∫ s in Ioc 0 t, h' s, h_diff0⟩ := Subtype.ext hI₂_symm
  rw [congrArg (diffGen ε) hsub,
    PaperLib.LinearPMap.IsClosed.hille_setIntegral_eq
      (isClosed_diffGen ε) hh'_mem hh'_int hAh'_int,
    setIntegral_congr_fun measurableSet_Ioc hAh'_eq]
  exact integral_sub h_semi hw_ioc

/-- Every fixed point solution `fullMildSol` of `(3.22)` is a mild solution of `diffConvGen`
(`DE3.8`). -/
theorem isFullMildSol_fullMildSol {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (hK : convDiffContractK hε C hC α < 1)
    (v₀ : L1R2) :
    IsFullMildSol hε C hC v₀ (fullMildSol hε C hC hα hK v₀) := by
  rw [isFullMildSol_iff_expanded]
  refine ⟨continuousOn_fullMildSol hε C hC hα hK v₀,
    fullMildSol_zero hε C hC hα hK v₀, fun t ht ↦ ?_⟩
  let w := (fullConvFixPt hε C hC hα hK v₀ : ℝ → L1R2)
  let v := fullMildSol hε C hC hα hK v₀
  let I₁ := ∫ r in Ioc 0 t, diffOp ε r v₀
  let I₂ := ∫ r in Ioc 0 t, ∫ s in Ioc 0 r, diffOp ε (r - s) (w s)
  have hi1 : IntegrableOn (fun r : ℝ ↦ diffOp ε r v₀) (Ioc 0 t) :=
    (continuous_diffOp_apply ε v₀).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi2 : IntegrableOn (fun r : ℝ ↦ ∫ s in Ioc 0 r, diffOp ε (r - s) (w s)) (Ioc 0 t) :=
    ((continuousOn_duhamel_weighted hε C hC hα hK v₀).mono
      Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hv_int : ∫ r in Ioc 0 t, v r = I₁ + I₂ := integral_add hi1 hi2
  obtain ⟨hI₁_diff, hI₁_diff_eq⟩ := diffGen_integral_orbit ε v₀ t
  obtain ⟨hI₁_conv, hI₁_conv_eq⟩ := convGen_integral_diffOp hε C hC hα v₀ t
  obtain ⟨hI₂_diff, hI₂_conv, hI₂_diff_eq, hI₂_conv_eq⟩ :=
    duhamel_fubini_ops hε C hC hα hK v₀ ht
  have hI_diff : (∫ r in Ioc 0 t, v r) ∈ (diffGen ε).domain :=
    hv_int ▸ (diffGen ε).domain.add_mem hI₁_diff hI₂_diff
  refine ⟨hI_diff, ?_⟩
  have h_diff_sum : diffGen ε ⟨∫ r in Ioc 0 t, v r, hI_diff⟩ =
      diffGen ε ⟨I₁, hI₁_diff⟩ + diffGen ε ⟨I₂, hI₂_diff⟩ := by
    rw [congrArg (diffGen ε) (Subtype.ext hv_int :
      (⟨∫ r in Ioc 0 t, v r, hI_diff⟩ : (diffGen ε).domain) = ⟨I₁, hI₁_diff⟩ + ⟨I₂, hI₂_diff⟩),
      (diffGen ε).map_add]
  have h_conv_sum : convGen C hC
      ⟨∫ r in Ioc 0 t, v r, domain_diffGen_le_convGen hε C hC hI_diff⟩ =
      convGen C hC ⟨I₁, hI₁_conv⟩ + convGen C hC ⟨I₂, hI₂_conv⟩ := by
    rw [congrArg (convGen C hC) (Subtype.ext hv_int :
      (⟨∫ r in Ioc 0 t, v r, domain_diffGen_le_convGen hε C hC hI_diff⟩ :
        (convGen C hC).domain) = ⟨I₁, hI₁_conv⟩ + ⟨I₂, hI₂_conv⟩),
      (convGen C hC).map_add]
  have h_ae : (convDiffVolterra hε C hC hα (fullConvFixPt hε C hC hα hK v₀) : ℝ → L1R2)
      =ᵐ[volume.restrict (Ioc 0 t)] convDiffVolterraFun hε C hC w :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
      (convDiffVolterra_ae_eq hε C hC hα (fullConvFixPt hε C hC hα hK v₀))
  have h_vol_int : IntegrableOn (convDiffVolterraFun hε C hC w) (Ioc 0 t) :=
    integrableOn_Ioc_of_exp_mul α t
      (integrableOn_exp_mul_convDiffVolterraFun hε C hC hα (fullConvFixPt hε C hC hα hK v₀))
      (((aestronglyMeasurable_Ioi_of_mem_weightedL1
        (convDiffVolterra hε C hC hα (fullConvFixPt hε C hC hα hK v₀))).mono_measure
        (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).congr h_ae)
  have h_orbit_int : IntegrableOn (fun r ↦ convCompDiffOpFun hε C hC r v₀) (Ioc 0 t) :=
    integrableOn_Ioc_of_exp_mul α t (integrableOn_exp_mul_convCompDiffOpFun hε C hC hα v₀)
      (((continuousOn_convCompDiffOpFun_apply hε C hC v₀).mono
        Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
  have h_conv_w : convGen C hC
      ⟨∫ r in Ioc 0 t, v r, domain_diffGen_le_convGen hε C hC hI_diff⟩ =
      ∫ r in Ioc 0 t, w r := by
    rw [h_conv_sum, hI₁_conv_eq, hI₂_conv_eq, ← integral_add h_orbit_int h_vol_int]
    exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
      (fullConvFixPt_ae_eq hε C hC hα hK v₀)).mono fun r hr ↦ by
        dsimp only; rw [convDiffVolterraFun_apply, ← hr])
  rw [h_diff_sum, hI₁_diff_eq, hI₂_diff_eq, h_conv_w]
  dsimp only [v, w]; rw [fullMildSol_apply]; abel

end Papers.arxiv_2309_17030

end
