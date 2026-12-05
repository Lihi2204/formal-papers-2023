module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Helffer, "Stability estimates for
   semigroups in the Banach case", arXiv:2303.09320, https://arxiv.org/abs/2303.09320, DOI:
   https://doi.org/10.1007/s00028-024-00958-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09320.BanachBound
public import Mathlib.Analysis.InnerProductSpace.Basic

import PaperLib.Analysis.Fourier.BochnerPlancherel
import PaperLib.Analysis.Semigroups.GearhartPruss
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic

/-!
# Hilbert-Space Plancherel Resolvent Bound and Theorem `\ref{int2}`

Hilbert-space Plancherel resolvent bound $K_{\omega,2} \le 1/r(\omega)$ and its specialization via
`semigroup_norm_le_of_duhamelNorm` to Theorem `\ref{int2}` (`\eqref{int.4}`) for B. Helffer,
*Stability estimates for semigroups in the Banach case* (`main.tex`).

## Main declarations

* `Papers.arxiv_2303_09320.duhamelENorm_two_le_hilbertResolventESup`: Plancherel bound
  $K_{\omega,2} \le \sup_{\mathrm{Re}\,z \ge \omega} \|(z - A)^{-1}\|$.
* `Papers.arxiv_2303_09320.hilbert_semigroup_norm_le_of_resolventRadius`: Theorem `\ref{int2}`
  (`\eqref{int.4}`) for complex-linear $C_0$-semigroups on complex Hilbert spaces.

## Source correspondence (`main.tex`)

* Theorem `\ref{int2}`, `\eqref{int.4}` (ll. 81–93, 271–275):
  `duhamelENorm_two_le_hilbertResolventESup`, `hilbert_semigroup_norm_le_of_resolventRadius`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2303_09320

section HilbertPlancherel

private lemma tendsto_one_div_nat_add_hilbert (c : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + c)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop c tendsto_natCast_atTop_atTop)

private lemma integrableOn_Ioi_exp_neg_mul {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-(α * r))) (Ioi 0) volume := by
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a := -α) (neg_lt_zero.mpr hα) 0

private lemma integral_Ioi_exp_neg_mul {α : ℝ} (hα : 0 < α) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-(α * r)) = 1 / α := by
  simpa only [neg_mul, mul_zero, Real.exp_zero, neg_div_neg_eq] using
    integral_exp_mul_Ioi (a := -α) (neg_lt_zero.mpr hα) 0

private lemma exp_neg_mul_norm_realOperator_le
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (S : StronglyContinuousSemigroup B) {ω₀ M₀ σ t s : ℝ}
    (hb : S.HasGrowthBound ω₀ M₀) (hst : s ≤ t) (x : B) :
    Real.exp (-(σ * t)) * ‖S.realOperator (t - s) x‖ ≤
      M₀ * Real.exp (-((σ - ω₀) * (t - s))) * (Real.exp (-(σ * s)) * ‖x‖) := by
  calc Real.exp (-(σ * t)) * ‖S.realOperator (t - s) x‖
      ≤ Real.exp (-(σ * t)) * ((M₀ * Real.exp (ω₀ * (t - s))) * ‖x‖) := by
        gcongr; exact ((S.realOperator (t - s)).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hb.bound (t - s) (sub_nonneg.mpr hst)) (norm_nonneg x))
    _ = M₀ * (Real.exp (-(σ * t)) * Real.exp (ω₀ * (t - s))) * ‖x‖ := by ring
    _ = M₀ * Real.exp (-((σ - ω₀) * (t - s))) * (Real.exp (-(σ * s)) * ‖x‖) := by
        rw [← Real.exp_add, show -(σ * t) + ω₀ * (t - s) = -((σ - ω₀) * (t - s)) + -(σ * s) by
          ring, Real.exp_add]; ring

private lemma expWeightedLpENorm_two_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ} {u : ℝ → E}
    (hmeas : AEStronglyMeasurable (fun s ↦ Real.exp (-(σ * s)) • u s)
      (volume.restrict (Ioi 0))) :
    expWeightedLpENorm σ 2 (Ioi 0) u =
      (∫⁻ s in Ioi (0 : ℝ), ‖Real.exp (-(σ * s)) • u s‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  rw [expWeightedLpENorm_def, ENNReal.ofReal_ofNat,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas,
    ENNReal.toReal_ofNat]

private lemma lintegral_Ioi_enorm_rpow_two_eq {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ s in Ioi (0 : ℝ), ‖f s‖ ^ 2) := by
  have h1 := ofReal_integral_eq_lintegral_ofReal
    (hf.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg (f x)) _)
  rw [ENNReal.toReal_ofNat] at h1; simp_rw [Real.rpow_two] at h1
  refine (setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_).trans h1.symm
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _) 2, ENNReal.rpow_two]

private lemma dampedOrbit_integrable_and_memLp_two
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (S : StronglyContinuousSemigroup H) {α₀ M₀ c : ℝ} (hc : 0 < c)
    (hb₀ : S.HasGrowthBound α₀ M₀) (x : H) :
    Integrable ((Ioi 0).indicator (fun s ↦ Real.exp (-((α₀ + c) * s)) • S.realOperator s x))
      volume ∧
    MemLp ((Ioi 0).indicator (fun s ↦ Real.exp (-((α₀ + c) * s)) • S.realOperator s x))
      2 volume ∧
    ∫ t : ℝ, ‖(Ioi 0).indicator (fun s ↦ Real.exp (-((α₀ + c) * s)) • S.realOperator s x) t‖ ^ 2 ≤
      (M₀ ^ 2 / (2 * c)) * ‖x‖ ^ 2 := by
  have hM₀ : 0 ≤ M₀ := zero_le_one.trans hb₀.one_le
  let f : ℝ → H := (Ioi 0).indicator (fun s ↦ Real.exp (-((α₀ + c) * s)) • S.realOperator s x)
  have hmeas : AEStronglyMeasurable f volume :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).smul
      (S.continuous_realOperator_apply x)).aestronglyMeasurable.indicator measurableSet_Ioi
  have hpt : ∀ s ∈ Ioi (0 : ℝ),
      Real.exp (-((α₀ + c) * s)) * ‖S.realOperator s x‖ ≤ M₀ * ‖x‖ * Real.exp (-(c * s)) := by
    intro s hs
    calc Real.exp (-((α₀ + c) * s)) * ‖S.realOperator s x‖
        ≤ Real.exp (-((α₀ + c) * s)) * (M₀ * Real.exp (α₀ * s) * ‖x‖) := by
          gcongr; exact ((S.realOperator s).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (hb₀.bound s hs.le) (norm_nonneg x))
      _ = M₀ * ‖x‖ * (Real.exp (-((α₀ + c) * s)) * Real.exp (α₀ * s)) := by ring
      _ = M₀ * ‖x‖ * Real.exp (-(c * s)) := by rw [← Real.exp_add]; congr 2; ring
  have hint : Integrable f volume := by
    refine ((integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_Ioi_exp_neg_mul hc).const_mul (M₀ * ‖x‖))).mono' hmeas (ae_of_all _ fun s ↦ ?_)
    by_cases hs : s ∈ Ioi (0 : ℝ)
    · simp only [f, indicator_of_mem hs, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hpt s hs
    · simp [f, hs]
  have hsq_dom : Integrable
      ((Ioi 0).indicator (fun s ↦ (M₀ * ‖x‖) ^ 2 * Real.exp (-((2 * c) * s)))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_Ioi_exp_neg_mul (by positivity : 0 < 2 * c)).const_mul ((M₀ * ‖x‖) ^ 2))
  have hsq_pt : ∀ s : ℝ,
      ‖f s‖ ^ 2 ≤ (Ioi 0).indicator (fun r ↦ (M₀ * ‖x‖) ^ 2 * Real.exp (-((2 * c) * r))) s := by
    intro s; by_cases hs : s ∈ Ioi (0 : ℝ)
    · simp only [f, indicator_of_mem hs, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc (Real.exp (-((α₀ + c) * s)) * ‖S.realOperator s x‖) ^ 2
          ≤ (M₀ * ‖x‖ * Real.exp (-(c * s))) ^ 2 := pow_le_pow_left₀ (by positivity) (hpt s hs) 2
        _ = (M₀ * ‖x‖) ^ 2 * Real.exp (-((2 * c) * s)) := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    · simp [f, hs]
  have hlp : MemLp f 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    exact hsq_dom.mono' (hmeas.norm.pow 2) (ae_of_all _ fun s ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_pt s)
  refine ⟨hint, hlp, ?_⟩
  calc ∫ t : ℝ, ‖f t‖ ^ 2
      ≤ ∫ t : ℝ, (Ioi 0).indicator (fun s ↦ (M₀ * ‖x‖) ^ 2 * Real.exp (-((2 * c) * s))) t :=
        integral_mono hlp.norm.integrable_sq hsq_dom hsq_pt
    _ = (M₀ ^ 2 / (2 * c)) * ‖x‖ ^ 2 := by
        rw [integral_indicator measurableSet_Ioi, integral_const_mul,
          integral_Ioi_exp_neg_mul (by positivity : 0 < 2 * c)]; ring

private lemma continuous_exp_neg_mul_smul_duhamelConv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : StronglyContinuousSemigroup E) (σ : ℝ) {u : ℝ → E}
    (hu : expWeightedLpENorm σ 2 (Ioi 0) u < ⊤) :
    Continuous (fun t : ℝ ↦ Real.exp (-(σ * t)) • duhamelConv S u t) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).smul
    (continuous_duhamelConv S fun T _ ↦
      integrableOn_Ioo_of_expWeightedLpENorm_lt_top (by norm_num) hu T)

private lemma expWeightedLpENorm_two_sq_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ} {u : ℝ → E}
    (hmeas : AEStronglyMeasurable (fun s ↦ Real.exp (-(σ * s)) • u s)
      (volume.restrict (Ioi 0))) :
    expWeightedLpENorm σ 2 (Ioi 0) u ^ (2 : ℝ) =
      ∫⁻ s in Ioi (0 : ℝ), ‖Real.exp (-(σ * s)) • u s‖ₑ ^ (2 : ℝ) := by
  rw [expWeightedLpENorm_two_eq hmeas, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
    ENNReal.rpow_one]

private lemma expWeightedLpENorm_indicator_Ioo_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (σ p T : ℝ) (u : ℝ → E) :
    expWeightedLpENorm σ p (Ioi 0) ((Ioo 0 T).indicator u) ≤
      expWeightedLpENorm σ p (Ioi 0) u := by
  have hind : (fun s ↦ Real.exp (-(σ * s)) • (Ioo 0 T).indicator u s) =
      (Ioo 0 T).indicator (fun s ↦ Real.exp (-(σ * s)) • u s) := by
    ext s; by_cases hs : s ∈ Ioo 0 T <;> simp [hs]
  rw [expWeightedLpENorm_def, expWeightedLpENorm_def, hind,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)

private lemma complex_exp_smul_real_exp_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (z : ℂ) (a : ℝ) (x : H) :
    Complex.exp z • (Real.exp a • x) = Complex.exp (z + (a : ℂ)) • x := by
  rw [← algebraMap_smul ℂ (Real.exp a), Complex.coe_algebraMap, smul_smul,
    Complex.ofReal_exp, ← Complex.exp_add]

private lemma integral_norm_sq_le_of_bochnerFourier_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {f g : ℝ → H} {C : ℝ} (hf_int : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg_int : Integrable g volume) (hg₂ : MemLp g 2 volume)
    (hpoint : ∀ ξ : ℝ, ‖bochnerFourier f ξ‖ ≤ C * ‖bochnerFourier g ξ‖) :
    ∫ t : ℝ, ‖f t‖ ^ 2 ≤ C ^ 2 * ∫ t : ℝ, ‖g t‖ ^ 2 := by
  rw [← hf_int.integral_norm_sq_bochnerFourier_eq hf₂]
  calc ∫ ξ : ℝ, ‖bochnerFourier f ξ‖ ^ 2
      ≤ ∫ ξ : ℝ, C ^ 2 * ‖bochnerFourier g ξ‖ ^ 2 :=
        integral_mono (hf_int.memLp_bochnerFourier_two hf₂).norm.integrable_sq
          ((hg_int.memLp_bochnerFourier_two hg₂).norm.integrable_sq.const_mul _) fun ξ ↦
          (pow_le_pow_left₀ (norm_nonneg _) (hpoint ξ) 2).trans_eq (mul_pow _ _ 2)
    _ = C ^ 2 * ∫ t : ℝ, ‖g t‖ ^ 2 := by
        rw [integral_const_mul, hg_int.integral_norm_sq_bochnerFourier_eq hg₂]

private lemma memLp_two_of_expWeightedLpENorm_two_lt_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : ℝ} {u : ℝ → E}
    (hu : expWeightedLpENorm σ 2 (Ioi 0) u < ⊤) :
    MemLp (fun s ↦ Real.exp (-(σ * s)) • u s) 2 (volume.restrict (Ioi 0)) := by
  rwa [MemLp, ← ENNReal.ofReal_ofNat, ← expWeightedLpENorm_def]

private lemma integrable_norm_sq_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {f : ℝ → E} (hf : MemLp f 2 μ) :
    Integrable (fun s : ℝ ↦ ‖f s‖ ^ 2) μ := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    hf.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

private lemma lintegral_iSup_rpow_half_le {μ : Measure ℝ} {f : ℕ → ℝ → ℝ≥0∞} {B : ℝ≥0∞}
    (hf_meas : ∀ n : ℕ, Measurable (f n)) (hf_mono : ∀ᵐ t ∂μ, Monotone (fun n ↦ f n t))
    (hbound : ∀ n : ℕ, ∫⁻ t, f n t ∂μ ≤ B ^ (2 : ℝ)) :
    (∫⁻ t, ⨆ n : ℕ, f n t ∂μ) ^ ((1 : ℝ) / 2) ≤ B := by
  rw [lintegral_iSup' (fun n ↦ (hf_meas n).aemeasurable) hf_mono]
  refine (ENNReal.rpow_le_rpow (iSup_le hbound) (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num), ENNReal.rpow_one]

private lemma expWeightedLpENorm_two_duhamelConv_trunc_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {ω₀ M₀ σ R T : ℝ}
    (hb : S.HasGrowthBound ω₀ M₀) (hσ : ω₀ < σ) (hR : 0 ≤ R)
    (hres : ∀ ξ : ℝ, ‖LinearPMap.resolvent (S.complexGenerator hS)
      ((σ : ℂ) + (ξ : ℂ) * Complex.I)‖ ≤ R)
    {u : ℝ → H} (hu : expWeightedLpENorm σ 2 (Ioi 0) u < ⊤) :
    expWeightedLpENorm σ 2 (Ioi 0) (duhamelConv S ((Ioo 0 T).indicator u)) ≤
      ENNReal.ofReal R * expWeightedLpENorm σ 2 (Ioi 0) u := by
  have hM₀ : 0 ≤ M₀ := zero_le_one.trans hb.one_le
  let uT : ℝ → H := (Ioo 0 T).indicator u
  let v : ℝ → H := fun s ↦ Real.exp (-(σ * s)) • uT s
  let w : ℝ → H := fun t ↦ Real.exp (-(σ * t)) • duhamelConv S uT t
  have hv_eq : v = (Ioo 0 T).indicator (fun s ↦ Real.exp (-(σ * s)) • u s) := by
    ext s; by_cases hs : s ∈ Ioo 0 T <;> simp [v, uT, hs]
  have hv_lp : MemLp v 2 volume := by
    refine lt_of_le_of_lt ?_ hu
    rw [hv_eq, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
      expWeightedLpENorm_def, ENNReal.ofReal_ofNat]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
  have hv_int : Integrable v volume := by
    rw [← show (Ioo 0 T).indicator v = v by ext s; by_cases hs : s ∈ Ioo 0 T <;> simp [v, uT, hs],
      integrable_indicator_iff measurableSet_Ioo]
    have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
    exact (hv_lp.restrict (Ioo 0 T)).integrable one_le_two
  have huT_lt : expWeightedLpENorm σ 2 (Ioi 0) uT < ⊤ :=
    (expWeightedLpENorm_indicator_Ioo_le σ 2 T u).trans_lt hu
  have hw_cont : Continuous w := continuous_exp_neg_mul_smul_duhamelConv S σ huT_lt
  let α : ℝ := σ - ω₀
  have hα : 0 < α := sub_pos.mpr hσ
  let g : ℝ → ℝ := (Ioi 0).indicator (fun r ↦ M₀ * Real.exp (-(α * r)))
  have hg_meas : Measurable g :=
    (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul measurable_id).neg)).indicator measurableSet_Ioi
  have hg_nn : ∀ r : ℝ, 0 ≤ g r := fun r ↦
    indicator_nonneg (fun _ _ ↦ mul_nonneg hM₀ (Real.exp_nonneg _)) r
  have hg_le : ∀ r : ℝ, g r ≤ M₀ := fun r ↦ by
    by_cases hr : r ∈ Ioi 0
    · simp only [g, indicator_of_mem hr]
      exact mul_le_of_le_one_right hM₀ (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hr]))
    · simp [g, hr, hM₀]
  have hg_int : Integrable g volume := (integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_Ioi_exp_neg_mul hα).const_mul M₀)
  let Φ_norm : ℝ × ℝ → ℝ := fun p ↦ g (p.1 - p.2) * ‖v p.2‖
  have hdom_shift : ∀ t : ℝ, Integrable (fun s : ℝ ↦ g (t - s) * ‖v s‖) volume := fun t ↦ by
    refine (hv_int.norm.const_mul M₀).mono'
      (((hg_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
        hv_int.aestronglyMeasurable.norm) (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hg_nn _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hg_le _) (norm_nonneg _)
  have hΦ_meas : AEStronglyMeasurable Φ_norm (volume.prod volume) :=
    ((hg_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul
      hv_int.aestronglyMeasurable.norm.comp_snd
  have hΦ_int : Integrable Φ_norm (volume.prod volume) := by
    rw [integrable_prod_iff' hΦ_meas]
    refine ⟨Eventually.of_forall fun s ↦ (hg_int.comp_sub_right s).mul_const ‖v s‖, ?_⟩
    rw [show (fun s : ℝ ↦ ∫ t : ℝ, ‖Φ_norm (t, s)‖) = fun s ↦ (∫ r : ℝ, g r) * ‖v s‖ from
      funext fun s ↦ by
        rw [show (fun t : ℝ ↦ ‖Φ_norm (t, s)‖) = fun t ↦ g (t - s) * ‖v s‖ from
              funext fun _ ↦ Real.norm_of_nonneg (mul_nonneg (hg_nn _) (norm_nonneg _)),
          integral_mul_const, integral_sub_right_eq_self g s]]
    exact hv_int.norm.const_mul _
  have hw_bound : ∀ t : ℝ, ‖w t‖ ≤ ∫ s : ℝ, g (t - s) * ‖v s‖ := fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · rw [show w t = 0 by dsimp only [w]; rw [duhamelConv_of_nonpos S uT ht, smul_zero], norm_zero]
      exact integral_nonneg fun s ↦ mul_nonneg (hg_nn _) (norm_nonneg _)
    · calc ‖w t‖
          = Real.exp (-(σ * t)) * ‖∫ s in Ioo 0 t, S.realOperator (t - s) (uT s)‖ := by
            simp [w, duhamelConv_apply, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        _ ≤ ∫ s in Ioo 0 t, Real.exp (-(σ * t)) * ‖S.realOperator (t - s) (uT s)‖ :=
            (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
              (Real.exp_nonneg _)).trans_eq (integral_const_mul _ _).symm
        _ ≤ ∫ s in Ioo 0 t, g (t - s) * ‖v s‖ := by
            refine setIntegral_mono_on ((integrableOn_duhamelConv_integrand S
              (integrableOn_Ioo_of_expWeightedLpENorm_lt_top (by norm_num)
                huT_lt t)).norm.const_mul _)
              (hdom_shift t).integrableOn measurableSet_Ioo fun s hs ↦ ?_
            simpa only [g, indicator_of_mem (show t - s ∈ Ioi 0 from sub_pos.mpr hs.2), v,
              norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), α] using
              exp_neg_mul_norm_realOperator_le S hb hs.2.le (uT s)
        _ ≤ ∫ s : ℝ, g (t - s) * ‖v s‖ := setIntegral_le_integral (hdom_shift t)
            (Eventually.of_forall fun s ↦ mul_nonneg (hg_nn _) (norm_nonneg _))
  have hw_int : Integrable w volume :=
    hΦ_int.integral_prod_left.mono' hw_cont.aestronglyMeasurable (Eventually.of_forall hw_bound)
  have hw_lp : MemLp w 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hw_cont.aestronglyMeasurable]
    refine (hw_int.norm.const_mul (M₀ * ∫ s : ℝ, ‖v s‖)).mono'
      (hw_cont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖w t‖ ≤ ∫ s : ℝ, g (t - s) * ‖v s‖ := hw_bound t
      _ ≤ ∫ s : ℝ, M₀ * ‖v s‖ := integral_mono (hdom_shift t) (hv_int.norm.const_mul M₀)
          fun s ↦ mul_le_mul_of_nonneg_right (hg_le _) (norm_nonneg _)
      _ = M₀ * ∫ s : ℝ, ‖v s‖ := integral_const_mul _ _
  have hfour : ∀ ξ : ℝ, bochnerFourier w ξ =
      LinearPMap.resolvent (S.complexGenerator hS) ((σ : ℂ) + (ξ : ℂ) * Complex.I)
        (bochnerFourier v ξ) := by
    intro ξ
    let z : ℂ := (σ : ℂ) + (ξ : ℂ) * Complex.I
    have hz_re : ω₀ < z.re := by simpa [z] using hσ
    let Rz : H →L[ℂ] H := LinearPMap.resolvent (S.complexGenerator hS) z
    let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
    let Ψ : ℝ × ℝ → H := fun p ↦ if p.2 < p.1 then
      Complex.exp (-(z * (p.1 : ℂ))) • S.realOperator (p.1 - p.2) (uT p.2) else 0
    have huT_meas : AEStronglyMeasurable uT μ₀ :=
      (((Real.continuous_exp.comp
        (continuous_const.mul continuous_id : Continuous fun s : ℝ ↦ σ * s)
        ).aestronglyMeasurable).smul
        (hv_lp.aestronglyMeasurable.mono_measure Measure.restrict_le_self)).congr
        (ae_of_all _ fun s ↦ by simp [v, smul_smul, ← Real.exp_add])
    have hΨ_meas : AEStronglyMeasurable Ψ (μ₀.prod μ₀) :=
      ((Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).neg)
        ).aestronglyMeasurable.smul
        (aestronglyMeasurable_uncurry_realOperator_sub S (Ioi 0) huT_meas)).indicator
        (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hΨ_int : Integrable Ψ (μ₀.prod μ₀) := by
      refine (hΦ_int.mono_measure (Measure.prod_mono Measure.restrict_le_self
        Measure.restrict_le_self)).mono' hΨ_meas ?_
      rw [Measure.prod_restrict (Ioi (0 : ℝ)) (Ioi (0 : ℝ))]
      refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun p _ ↦ ?_
      dsimp only [Ψ, Φ_norm]; split_ifs with hlt
      · have hre : (-(z * (p.1 : ℂ))).re = -(σ * p.1) := by simp [z]
        simpa only [g, indicator_of_mem (show p.1 - p.2 ∈ Ioi 0 from sub_pos.mpr hlt), v,
          norm_smul, Complex.norm_exp, Real.norm_of_nonneg (Real.exp_nonneg _), hre, α] using
          exp_neg_mul_norm_realOperator_le S hb hlt.le (uT p.2)
      · rw [norm_zero]; exact mul_nonneg (hg_nn _) (norm_nonneg _)
    have hlhs_fub : ∫ t : ℝ, ∫ s : ℝ, Ψ (t, s) ∂μ₀ ∂μ₀ =
        ∫ t : ℝ, Complex.exp (-(⟪t, ξ⟫_ℝ : ℂ) * Complex.I) • w t := by
      symm; rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      by_cases ht : 0 < t
      · simp only [indicator_of_mem (mem_Ioi.mpr ht)]
        have hind : (fun s : ℝ ↦ Ψ (t, s)) = (Ioo 0 t).indicator
            (fun s ↦ Complex.exp (-(z * (t : ℂ))) • S.realOperator (t - s) (uT s)) := by
          ext s; by_cases hs : s ∈ Ioo 0 t
          · simp [Ψ, hs.2, hs]
          · by_cases hlt : s < t
            · simp [Ψ, hlt, hs, uT, show s ∉ Ioo 0 T from fun h ↦ hs ⟨h.1, hlt⟩]
            · simp [Ψ, hlt, hs]
        rw [hind, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr Ioo_subset_Ioi_self]
        dsimp only [w]; rw [duhamelConv_apply, ← integral_smul, ← integral_smul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [complex_exp_smul_real_exp_smul]; congr 2; simp [z, RCLike.inner_apply]; ring
      · simp only [indicator_of_notMem (show t ∉ Ioi 0 from ht), w,
          duhamelConv_of_nonpos S uT (not_lt.mp ht), smul_zero]
    have hrhs_fub : ∫ s : ℝ, ∫ t : ℝ, Ψ (t, s) ∂μ₀ ∂μ₀ =
        Rz (∫ s : ℝ, Complex.exp (-(⟪s, ξ⟫_ℝ : ℂ) * Complex.I) • v s) := by
      have h_lhs_ioi : ∫ s : ℝ, Complex.exp (-(⟪s, ξ⟫_ℝ : ℂ) * Complex.I) • v s =
          ∫ s in Ioi (0 : ℝ), Complex.exp (-(⟪s, ξ⟫_ℝ : ℂ) * Complex.I) • v s := by
        rw [← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        by_cases hs : 0 < s
        · simp [indicator_of_mem (mem_Ioi.mpr hs)]
        · simp [indicator_of_notMem (show s ∉ Ioi 0 from hs), v, uT,
            show s ∉ Ioo 0 T from fun h ↦ hs h.1]
      have h_inner_s : ∀ s ∈ Ioi (0 : ℝ),
          ∫ t : ℝ, Ψ (t, s) ∂μ₀ = Rz (Complex.exp (-(⟪s, ξ⟫_ℝ : ℂ) * Complex.I) • v s) := by
        intro s hs
        have hres_s := S.resolvent_complexGenerator_apply hS hb hz_re
          (Complex.exp (-(⟪s, ξ⟫_ℝ : ℂ) * Complex.I) • v s)
        change Rz (Complex.exp (-(⟪s, ξ⟫_ℝ : ℂ) * Complex.I) • v s) = _ at hres_s
        rw [hres_s, show (fun t : ℝ ↦ Ψ (t, s)) = (Ioi s).indicator
              (fun t ↦ Complex.exp (-(z * (t : ℂ))) • S.realOperator (t - s) (uT s)) from
            funext fun t ↦ by by_cases hst : s < t <;> simp [Ψ, hst],
          integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          inter_eq_left.mpr (Ioi_subset_Ioi (mem_Ioi.mp hs).le)]
        have hshift := integral_add_right_eq_self (μ := volume)
          ((Ioi s).indicator (fun t ↦ Complex.exp (-(z * (t : ℂ))) • S.realOperator (t - s) (uT s)))
          s
        have hf₀_eq : (fun r : ℝ ↦ (Ioi s).indicator
              (fun t ↦ Complex.exp (-(z * (t : ℂ))) • S.realOperator (t - s) (uT s)) (r + s)) =
            (Ioi (0 : ℝ)).indicator
              (fun r ↦ Complex.exp (-(z * ((r + s : ℝ) : ℂ))) • S.realOperator r (uT s)) := by
          ext r; by_cases hr : 0 < r <;> simp [hr]
        rw [← integral_indicator measurableSet_Ioi, ← hshift, hf₀_eq,
          integral_indicator measurableSet_Ioi]
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        dsimp only [v]
        rw [complex_exp_smul_real_exp_smul, hS.realOperator_map_smul, smul_smul, ← Complex.exp_add]
        congr 2; simp [z, RCLike.inner_apply]; ring
      have hφ_int : Integrable (fun s : ℝ ↦ Complex.exp (-(⟪s, ξ⟫_ℝ : ℂ) * Complex.I) • v s)
          (volume.restrict (Ioi 0)) := by
        refine (hv_int.norm.integrableOn (s := Ioi 0)).mono' ?_
          (ae_of_all _ fun s ↦ by rw [norm_smul, Complex.norm_exp]; simp)
        exact ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).neg.mul
            continuous_const)).aestronglyMeasurable).smul hv_int.aestronglyMeasurable.restrict
      rw [h_lhs_ioi, setIntegral_congr_fun measurableSet_Ioi h_inner_s,
        ← Rz.integral_comp_comm hφ_int]
    rw [bochnerFourier_apply, bochnerFourier_apply, ← hlhs_fub,
      (MeasureTheory.integral_prod Ψ hΨ_int).symm.trans (MeasureTheory.integral_prod_symm Ψ hΨ_int),
      hrhs_fub]
    exact ((Rz.restrictScalars ℝ).map_smul _ _).symm
  have hsq_int : ∫ x : ℝ, ‖w x‖ ^ 2 ≤ R ^ 2 * ∫ s : ℝ, ‖v s‖ ^ 2 :=
    integral_norm_sq_le_of_bochnerFourier_le hw_int hw_lp hv_int hv_lp fun ξ ↦ by
      rw [hfour ξ]
      exact ((LinearPMap.resolvent (S.complexGenerator hS) _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hres ξ) (norm_nonneg _))
  have hw_sq_ioi : ∫ x in Ioi (0 : ℝ), ‖w x‖ ^ 2 = ∫ x : ℝ, ‖w x‖ ^ 2 := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : 0 < x
    · simp [indicator_of_mem (mem_Ioi.mpr hx)]
    · simp only [indicator_of_notMem (show x ∉ Ioi 0 from hx), w,
        duhamelConv_of_nonpos S uT (not_lt.mp hx), smul_zero, norm_zero]; norm_num
  have hu_lp_ioi : MemLp (fun s ↦ Real.exp (-(σ * s)) • u s) 2 (volume.restrict (Ioi 0)) :=
    memLp_two_of_expWeightedLpENorm_two_lt_top hu
  have hv_sq_le : ∫ s : ℝ, ‖v s‖ ^ 2 ≤ ∫ s in Ioi (0 : ℝ), ‖Real.exp (-(σ * s)) • u s‖ ^ 2 := by
    rw [show (fun s : ℝ ↦ ‖v s‖ ^ 2) = (Ioo 0 T).indicator (fun s ↦ ‖Real.exp (-(σ * s)) • u s‖ ^ 2)
          from funext fun s ↦ by by_cases hs : s ∈ Ioo 0 T <;> simp [v, uT, hs],
      integral_indicator measurableSet_Ioo]
    exact setIntegral_mono_set (integrable_norm_sq_of_memLp_two hu_lp_ioi)
      (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ hs ↦ hs.1)
  rw [expWeightedLpENorm_two_eq hw_cont.aestronglyMeasurable.restrict,
    expWeightedLpENorm_two_eq hu_lp_ioi.aestronglyMeasurable,
    lintegral_Ioi_enorm_rpow_two_eq (hw_lp.restrict (Ioi 0)),
    lintegral_Ioi_enorm_rpow_two_eq hu_lp_ioi]
  calc (ENNReal.ofReal (∫ x in Ioi (0 : ℝ), ‖w x‖ ^ 2)) ^ ((1 : ℝ) / 2)
      ≤ (ENNReal.ofReal (R ^ 2 * ∫ s in Ioi (0 : ℝ), ‖Real.exp (-(σ * s)) • u s‖ ^ 2)) ^
          ((1 : ℝ) / 2) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
          (hw_sq_ioi.trans_le (hsq_int.trans (mul_le_mul_of_nonneg_left hv_sq_le (sq_nonneg R)))))
          (by norm_num)
    _ = ENNReal.ofReal R * (ENNReal.ofReal (∫ s in Ioi (0 : ℝ),
          ‖Real.exp (-(σ * s)) • u s‖ ^ 2)) ^ ((1 : ℝ) / 2) := by
        rw [ENNReal.ofReal_mul (sq_nonneg R), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_pow hR, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
          mul_one_div_cancel (by norm_num), ENNReal.rpow_one]

private lemma expWeightedLpENorm_two_duhamelConv_le_of_resolvent_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {ω₀ M₀ σ R : ℝ}
    (hb : S.HasGrowthBound ω₀ M₀) (hσ : ω₀ < σ) (hR : 0 ≤ R)
    (hres : ∀ ξ : ℝ, ‖LinearPMap.resolvent (S.complexGenerator hS)
      ((σ : ℂ) + (ξ : ℂ) * Complex.I)‖ ≤ R)
    {u : ℝ → H} (hu : expWeightedLpENorm σ 2 (Ioi 0) u < ⊤) :
    expWeightedLpENorm σ 2 (Ioi 0) (duhamelConv S u) ≤
      ENNReal.ofReal R * expWeightedLpENorm σ 2 (Ioi 0) u := by
  let f : ℕ → ℝ → ℝ≥0∞ := fun N t ↦ (Ioo 0 ((N : ℝ) + 1)).indicator
    (fun t ↦ ‖Real.exp (-(σ * t)) • duhamelConv S u t‖ₑ ^ (2 : ℝ)) t
  have hcont_w := continuous_exp_neg_mul_smul_duhamelConv S σ hu
  have hf_meas : ∀ N : ℕ, Measurable (f N) := fun N ↦ by
    change Measurable ((Ioo 0 ((N : ℝ) + 1)).indicator
      (fun t ↦ ‖Real.exp (-(σ * t)) • duhamelConv S u t‖ₑ ^ (2 : ℝ)))
    rw [show (fun t : ℝ ↦ ‖Real.exp (-(σ * t)) • duhamelConv S u t‖ₑ ^ (2 : ℝ)) =
        (fun a : ℝ≥0∞ ↦ a ^ 2) ∘ fun t ↦ ‖Real.exp (-(σ * t)) • duhamelConv S u t‖ₑ from
      funext fun _ ↦ ENNReal.rpow_two _]
    exact ((ENNReal.continuous_pow 2).comp hcont_w.eNorm).measurable.indicator measurableSet_Ioo
  have hf_mono : Monotone f := fun N M hNM t ↦ indicator_le_indicator_of_subset
    (Ioo_subset_Ioo_right (add_le_add_left (Nat.cast_le.mpr hNM) 1)) (fun _ ↦ zero_le) t
  have hf_sup : (⨆ N : ℕ, f N) =
      (Ioi 0).indicator (fun t ↦ ‖Real.exp (-(σ * t)) • duhamelConv S u t‖ₑ ^ (2 : ℝ)) := by
    ext t; rw [iSup_apply]
    by_cases ht : 0 < t
    · obtain ⟨N, hN⟩ := exists_nat_gt t
      have hmem : t ∈ Ioo 0 ((N : ℝ) + 1) := ⟨ht, hN.trans (lt_add_one _)⟩
      refine le_antisymm (iSup_le fun k ↦ indicator_le_indicator_of_subset
        Ioo_subset_Ioi_self (fun _ ↦ zero_le) t) ?_
      rw [indicator_of_mem ht, ← show f N t = _ from indicator_of_mem hmem _]
      exact le_iSup (fun k ↦ f k t) N
    · simp [f, ht, show ∀ k : ℕ, t ∉ Ioo 0 ((k : ℝ) + 1) from fun k h ↦ ht h.1]
  rw [expWeightedLpENorm_two_eq hcont_w.aestronglyMeasurable.restrict,
    ← lintegral_indicator measurableSet_Ioi, ← hf_sup,
    show (fun a : ℝ ↦ (⨆ N : ℕ, f N) a) = fun a ↦ ⨆ N : ℕ, f N a from funext fun _ ↦ iSup_apply]
  refine lintegral_iSup_rpow_half_le hf_meas (ae_of_all _ fun t m n hmn ↦ hf_mono hmn t) fun N ↦ ?_
  let uN : ℝ → H := (Ioo 0 ((N : ℝ) + 1)).indicator u
  have htrunc := expWeightedLpENorm_two_duhamelConv_trunc_le S hS hb hσ hR (T := (N : ℝ) + 1)
    hres hu
  have huN_lt : expWeightedLpENorm σ 2 (Ioi 0) uN < ⊤ :=
    (expWeightedLpENorm_indicator_Ioo_le σ 2 ((N : ℝ) + 1) u).trans_lt hu
  calc ∫⁻ t : ℝ, f N t
      = ∫⁻ t in Ioo 0 ((N : ℝ) + 1), ‖Real.exp (-(σ * t)) • duhamelConv S u t‖ₑ ^ (2 : ℝ) :=
        lintegral_indicator measurableSet_Ioo _
    _ = ∫⁻ t in Ioo 0 ((N : ℝ) + 1), ‖Real.exp (-(σ * t)) • duhamelConv S uN t‖ₑ ^ (2 : ℝ) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        congr 2; rw [duhamelConv_apply, duhamelConv_apply]; congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        simp [uN, indicator_of_mem (show s ∈ Ioo 0 ((N : ℝ) + 1) from ⟨hs.1, hs.2.trans ht.2⟩)]
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ‖Real.exp (-(σ * t)) • duhamelConv S uN t‖ₑ ^ (2 : ℝ) :=
        lintegral_mono_set Ioo_subset_Ioi_self
    _ ≤ (ENNReal.ofReal R * expWeightedLpENorm σ 2 (Ioi 0) u) ^ (2 : ℝ) := by
        rw [← expWeightedLpENorm_two_sq_eq
          (continuous_exp_neg_mul_smul_duhamelConv S σ huN_lt).aestronglyMeasurable.restrict]
        exact ENNReal.rpow_le_rpow htrunc (by norm_num)

private lemma integrable_exp_neg_mul_norm_sq_realOperator
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (S : StronglyContinuousSemigroup H) {α₀ M₀ σ : ℝ} (hb₀ : S.HasGrowthBound α₀ M₀)
    (hασ : α₀ < σ) (x : H) :
    Integrable (fun s : ℝ ↦ Real.exp (-(2 * σ * s)) * ‖S.realOperator s x‖ ^ 2)
      (volume.restrict (Ioi 0)) := by
  refine ((integrableOn_Ioi_exp_neg_mul (by linarith : 0 < 2 * (σ - α₀))).const_mul
    ((M₀ * ‖x‖) ^ 2)).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
      ((S.continuous_realOperator_apply x).norm.pow 2)).aestronglyMeasurable.restrict)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc _ ≤ Real.exp (-(2 * σ * s)) * (M₀ * Real.exp (α₀ * s) * ‖x‖) ^ 2 := by
        gcongr; exact ((S.realOperator s).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hb₀.bound s hs.le) (norm_nonneg x))
    _ = (M₀ * ‖x‖) ^ 2 * Real.exp (-(2 * (σ - α₀) * s)) := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; push_cast
        rw [show Real.exp (-(2 * σ * s)) * (M₀ ^ 2 * Real.exp (2 * (α₀ * s)) * ‖x‖ ^ 2) =
            (M₀ * ‖x‖) ^ 2 * (Real.exp (-(2 * σ * s)) * Real.exp (2 * (α₀ * s))) by ring,
          ← Real.exp_add]
        congr 2; ring

private lemma exists_hasGrowthBound_lt_of_hilbertResolventESup_ne_top
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {ω : ℝ}
    (hr : hilbertResolventESup S hS ω ≠ ⊤) : ∃ ω₀ M₀, ω₀ < ω ∧ S.HasGrowthBound ω₀ M₀ := by
  by_cases hlt : S.growthBound < (ω : EReal)
  · rcases eq_or_ne S.growthBound ⊥ with hbot | hbot
    · obtain ⟨M₀, hb₀⟩ := S.exists_hasGrowthBound_of_growthBound_lt
        (show S.growthBound < ((ω - 1 : ℝ) : EReal) by rw [hbot]; exact EReal.bot_lt_coe _)
      exact ⟨ω - 1, M₀, by linarith, hb₀⟩
    · let γ₀ : ℝ := S.growthBound.toReal
      have hγ₀ : S.growthBound = (γ₀ : EReal) :=
        (EReal.coe_toReal S.growthBound_lt_top.ne hbot).symm
      rw [hγ₀, EReal.coe_lt_coe_iff] at hlt
      obtain ⟨M₀, hb₀⟩ := S.exists_hasGrowthBound_of_growthBound_lt
        (show S.growthBound < (((γ₀ + ω) / 2 : ℝ) : EReal) by
          rw [hγ₀, EReal.coe_lt_coe_iff]; linarith)
      exact ⟨(γ₀ + ω) / 2, M₀, by linarith, hb₀⟩
  · exfalso
    let R : ℝ := (hilbertResolventESup S hS ω).toReal
    have hR_nn : 0 ≤ R := ENNReal.toReal_nonneg
    have hres_all : ∀ z : ℂ, ω ≤ z.re → ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ R :=
      fun z hz ↦ norm_resolvent_le_of_hilbertResolventESup_ne_top hr hz
    have hbot : S.growthBound ≠ ⊥ := fun h ↦ hlt (h ▸ EReal.bot_lt_coe ω)
    let γ : ℝ := S.growthBound.toReal
    have hγ_eq : S.growthBound = (γ : EReal) :=
      (EReal.coe_toReal S.growthBound_lt_top.ne hbot).symm
    have hω_le_γ : ω ≤ γ := by rw [not_lt, hγ_eq, EReal.coe_le_coe_iff] at hlt; exact hlt
    obtain ⟨M_half, hb_half⟩ := S.exists_hasGrowthBound_of_growthBound_lt
      (show S.growthBound < ((γ + 1 / 2 : ℝ) : EReal) by rw [hγ_eq, EReal.coe_lt_coe_iff]; linarith)
    obtain ⟨M_star, hb_star⟩ := S.exists_hasGrowthBound_of_growthBound_lt
      (show S.growthBound < ((γ + 1 : ℝ) : EReal) by rw [hγ_eq, EReal.coe_lt_coe_iff]; linarith)
    have hMs_nn : 0 ≤ M_star := zero_le_one.trans hb_star.one_le
    let C₀ : ℝ := M_half * Real.exp (max (γ + 1 / 2) 0 * 1)
    have hC₀_ge : 1 ≤ C₀ := hb_half.one_le.trans
      (le_mul_of_one_le_right (zero_le_one.trans hb_half.one_le) (Real.one_le_exp (by positivity)))
    have hC₀_bound : ∀ r ∈ Icc (0 : ℝ) 1, ‖S.realOperator r‖ ≤ C₀ := fun r hr ↦
      hb_half.norm_le_mul_exp_max_zero_mul_of_le hr.1 hr.2
    let C₁ : ℝ := C₀ * Real.exp (|γ| + 1)
    have hC₁_ge : 1 ≤ C₁ := hC₀_ge.trans
      (le_mul_of_one_le_right (zero_le_one.trans hC₀_ge) (Real.one_le_exp (by positivity)))
    have hexp_unit : ∀ σ : ℝ, γ < σ → ∀ r ∈ Icc (0 : ℝ) 1,
        1 ≤ Real.exp (|γ| + 1) * Real.exp (σ * r) := fun σ hγσ r hr ↦ by
      rw [← Real.exp_add]; refine Real.one_le_exp ?_
      have hγ_le : -(|γ| + 1) ≤ σ := by linarith [neg_abs_le γ]
      rcases le_total 0 σ with hσ0 | hσ0
      · linarith [mul_nonneg hσ0 hr.1, abs_nonneg γ]
      · nlinarith [hr.2]
    have hL2_bound : ∀ σ : ℝ, γ < σ → σ < γ + 1 → ∀ x : H,
        ∫ s in Ioi (0 : ℝ), Real.exp (-(2 * σ * s)) * ‖S.realOperator s x‖ ^ 2 ≤
          ((1 + 3 / 2 * R) * M_star * ‖x‖) ^ 2 := by
      intro σ hγσ hσγ1 x
      obtain ⟨M_μ, hb_μ⟩ := S.exists_hasGrowthBound_of_growthBound_lt
        (show S.growthBound < (((γ + σ) / 2 : ℝ) : EReal) by
          rw [hγ_eq, EReal.coe_lt_coe_iff]; linarith)
      let f : ℝ → H := (Ioi 0).indicator (fun s ↦ Real.exp (-(σ * s)) • S.realOperator s x)
      let g : ℝ → H :=
        (Ioi 0).indicator (fun s ↦ Real.exp (-((γ + 3 / 2) * s)) • S.realOperator s x)
      have hf_eq : f = (Ioi 0).indicator
          (fun s ↦ Real.exp (-(((γ + σ) / 2 + (σ - γ) / 2) * s)) • S.realOperator s x) := by
        ext s; dsimp only [f]; by_cases hs : s ∈ Ioi (0 : ℝ)
        · simp only [indicator_of_mem hs]; congr 2; ring
        · simp [hs]
      have hg_eq : g = (Ioi 0).indicator
          (fun s ↦ Real.exp (-(((γ + 1) + 1 / 2) * s)) • S.realOperator s x) := by
        ext s; dsimp only [g]; by_cases hs : s ∈ Ioi (0 : ℝ)
        · simp only [indicator_of_mem hs]; congr 2; ring
        · simp [hs]
      obtain ⟨hf_int, hf₂, _⟩ := hf_eq ▸
        dampedOrbit_integrable_and_memLp_two S (by linarith : 0 < (σ - γ) / 2) hb_μ x
      obtain ⟨hg_int, hg₂, hg_sq⟩ := hg_eq ▸
        dampedOrbit_integrable_and_memLp_two S (by norm_num : (0 : ℝ) < 1 / 2) hb_star x
      have hfour_fg : ∀ ξ : ℝ,
          ‖bochnerFourier f ξ‖ ≤ (1 + 3 / 2 * R) * ‖bochnerFourier g ξ‖ := by
        intro ξ
        let lam : ℂ := (σ : ℂ) + (ξ : ℂ) * Complex.I
        let mu : ℂ := ((γ + 3 / 2 : ℝ) : ℂ) + (ξ : ℂ) * Complex.I
        have hlam_mem := S.mem_resolventSet_complexGenerator hS (lambda := lam) hb_μ
          (by simp [lam]; linarith)
        have hmu_mem := S.mem_resolventSet_complexGenerator hS (lambda := mu) hb_star
          (by simp [mu]; linarith)
        have hfour_id : ∀ {r : ℝ} (hr : (γ + σ) / 2 < r),
            bochnerFourier ((Ioi 0).indicator
              (fun s ↦ Real.exp (-(r * s)) • S.realOperator s x)) ξ =
              ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
                LinearPMap.resolvent (S.complexGenerator hS)
                  ((r : ℂ) + (ξ : ℂ) * Complex.I) x := by
          intro r hr
          rw [bochnerFourier_apply, S.resolvent_complexGenerator_apply hS hb_μ (by simp [hr]) x,
            ← integral_indicator measurableSet_Ioi]
          congr 1; refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
          by_cases hs : s ∈ Ioi (0 : ℝ)
          · simp only [indicator_of_mem hs]
            rw [complex_exp_smul_real_exp_smul]; congr 2; simp [RCLike.inner_apply]; ring
          · simp [hs]
        rw [hfour_id (by linarith), hfour_id (by linarith)]
        change ‖_ • LinearPMap.resolvent (S.complexGenerator hS) lam x‖ ≤
          (1 + 3 / 2 * R) * ‖_ • LinearPMap.resolvent (S.complexGenerator hS) mu x‖
        rw [norm_smul, norm_smul]
        have hrid := LinearPMap.resolvent_sub_resolvent_apply hlam_mem hmu_mem x
        rw [show mu - lam = ((γ + 3 / 2 - σ : ℝ) : ℂ) by apply Complex.ext <;> simp [lam, mu],
          ← Complex.coe_algebraMap, algebraMap_smul] at hrid
        have hRlam_le : ‖LinearPMap.resolvent (S.complexGenerator hS) lam x‖ ≤
            (1 + 3 / 2 * R) * ‖LinearPMap.resolvent (S.complexGenerator hS) mu x‖ := by
          calc ‖LinearPMap.resolvent (S.complexGenerator hS) lam x‖
              ≤ ‖LinearPMap.resolvent (S.complexGenerator hS) mu x‖ +
                  ‖(γ + 3 / 2 - σ) • LinearPMap.resolvent (S.complexGenerator hS) lam
                    (LinearPMap.resolvent (S.complexGenerator hS) mu x)‖ :=
                (eq_add_of_sub_eq' hrid) ▸ norm_add_le _ _
            _ ≤ ‖LinearPMap.resolvent (S.complexGenerator hS) mu x‖ +
                  (3 / 2) * (R * ‖LinearPMap.resolvent (S.complexGenerator hS) mu x‖) := by
                rw [norm_smul, Real.norm_of_nonneg (by linarith)]; gcongr; · linarith
                exact ((LinearPMap.resolvent (S.complexGenerator hS) lam).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right
                    (hres_all lam (by simp [lam]; linarith)) (norm_nonneg _))
            _ = _ := by ring
        exact (mul_le_mul_of_nonneg_left hRlam_le (norm_nonneg _)).trans_eq (by ring)
      have hf_sq_eq : ∫ t : ℝ, ‖f t‖ ^ 2 =
          ∫ s in Ioi (0 : ℝ), Real.exp (-(2 * σ * s)) * ‖S.realOperator s x‖ ^ 2 := by
        rw [← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        by_cases hs : s ∈ Ioi (0 : ℝ)
        · simp only [f, indicator_of_mem hs, norm_smul,
            Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, ← Real.exp_nat_mul]
          congr 2; push_cast; ring
        · simp [f, hs]
      rw [← hf_sq_eq]
      calc ∫ t : ℝ, ‖f t‖ ^ 2
          ≤ (1 + 3 / 2 * R) ^ 2 * ∫ t : ℝ, ‖g t‖ ^ 2 :=
            integral_norm_sq_le_of_bochnerFourier_le hf_int hf₂ hg_int hg₂ hfour_fg
        _ ≤ (1 + 3 / 2 * R) ^ 2 * ((M_star ^ 2 / (2 * (1 / 2 : ℝ))) * ‖x‖ ^ 2) := by gcongr
        _ = ((1 + 3 / 2 * R) * M_star * ‖x‖) ^ 2 := by ring
    let M_unif : ℝ := max C₁ (C₁ * (1 + 3 / 2 * R) * M_star)
    have hM_unif_ge : 1 ≤ M_unif := hC₁_ge.trans (le_max_left _ _)
    have hstep : ∀ σ : ℝ, γ < σ → σ < γ + 1 → ∀ t ≥ 0,
        ‖S.realOperator t‖ ≤ M_unif * Real.exp (σ * t) := fun σ hγσ hσγ1 t ht ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      rcases le_or_gt t 1 with ht1 | ht1
      · calc ‖S.realOperator t x‖
            ≤ C₀ * ‖x‖ := ((S.realOperator t).le_opNorm x).trans
              (mul_le_mul_of_nonneg_right (hC₀_bound t ⟨ht, ht1⟩) (norm_nonneg x))
          _ ≤ C₀ * ‖x‖ * (Real.exp (|γ| + 1) * Real.exp (σ * t)) :=
              le_mul_of_one_le_right (by positivity) (hexp_unit σ hγσ t ⟨ht, ht1⟩)
          _ = C₁ * Real.exp (σ * t) * ‖x‖ := by dsimp only [C₁]; ring
          _ ≤ M_unif * Real.exp (σ * t) * ‖x‖ := by gcongr; exact le_max_left _ _
      · have hpt_s : ∀ s ∈ Ioc (t - 1) t,
            (Real.exp (-(σ * t)) * ‖S.realOperator t x‖) ^ 2 ≤
              C₁ ^ 2 * (Real.exp (-(2 * σ * s)) * ‖S.realOperator s x‖ ^ 2) := fun s hs ↦ by
          have hts_mem : t - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
          have hlin : Real.exp (-(σ * t)) * ‖S.realOperator t x‖ ≤
              C₁ * (Real.exp (-(σ * s)) * ‖S.realOperator s x‖) := by
            calc Real.exp (-(σ * t)) * ‖S.realOperator t x‖
                ≤ (Real.exp (|γ| + 1) * Real.exp (σ * (t - s)) * Real.exp (-(σ * t))) *
                    (C₀ * ‖S.realOperator s x‖) := by
                  gcongr
                  · exact le_mul_of_one_le_left (Real.exp_nonneg _)
                      (hexp_unit σ hγσ (t - s) hts_mem)
                  · rw [show S.realOperator t x = S.realOperator (t - s) (S.realOperator s x) by
                      rw [← S.realOperator_add_apply (t - s) s hts_mem.1 (by linarith [hs.1]) x,
                        sub_add_cancel]]
                    exact ((S.realOperator (t - s)).le_opNorm _).trans
                      (mul_le_mul_of_nonneg_right (hC₀_bound (t - s) hts_mem) (norm_nonneg _))
              _ = C₁ * (Real.exp (-(σ * s)) * ‖S.realOperator s x‖) := by
                  rw [← Real.exp_add, ← Real.exp_add,
                    show |γ| + 1 + σ * (t - s) + -(σ * t) = (|γ| + 1) + -(σ * s) by ring,
                    Real.exp_add]; dsimp only [C₁]; ring
          calc _ ≤ (C₁ * (Real.exp (-(σ * s)) * ‖S.realOperator s x‖)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hlin 2
            _ = C₁ ^ 2 * (Real.exp (-(2 * σ * s)) * ‖S.realOperator s x‖ ^ 2) := by
                rw [mul_pow]; congr 1
                rw [mul_pow, show Real.exp (-(σ * s)) ^ 2 = Real.exp (-(2 * σ * s)) by
                  rw [sq, ← Real.exp_add]; congr 1; ring]
        let φ : ℝ → ℝ := fun s ↦ Real.exp (-(2 * σ * s)) * ‖S.realOperator s x‖ ^ 2
        have hint_ioc : Integrable φ (volume.restrict (Ioc (t - 1) t)) :=
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
            ((S.continuous_realOperator_apply x).norm.pow 2)).continuousOn.integrableOn_Icc
            ).mono_set Ioc_subset_Icc_self
        have hint_ioi : Integrable φ (volume.restrict (Ioi 0)) := by
          obtain ⟨M_μ, hb_μ⟩ := S.exists_hasGrowthBound_of_growthBound_lt
            (show S.growthBound < (((γ + σ) / 2 : ℝ) : EReal) by
              rw [hγ_eq, EReal.coe_lt_coe_iff]; linarith)
          exact integrable_exp_neg_mul_norm_sq_realOperator S hb_μ (by linarith) x
        have hsq_le : (Real.exp (-(σ * t)) * ‖S.realOperator t x‖) ^ 2 ≤ (M_unif * ‖x‖) ^ 2 := by
          calc (Real.exp (-(σ * t)) * ‖S.realOperator t x‖) ^ 2
              = ∫ _s in Ioc (t - 1) t, (Real.exp (-(σ * t)) * ‖S.realOperator t x‖) ^ 2 := by
                rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]; ring
            _ ≤ ∫ s in Ioc (t - 1) t, C₁ ^ 2 * φ s :=
                setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                  (hint_ioc.const_mul _) measurableSet_Ioc hpt_s
            _ ≤ C₁ ^ 2 * ∫ s in Ioi (0 : ℝ), φ s := by
                rw [integral_const_mul]
                exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_ioi
                  (ae_of_all _ fun _ ↦ by positivity)
                  (Eventually.of_forall fun s hs ↦ show 0 < s by linarith [hs.1])) (sq_nonneg C₁)
            _ ≤ C₁ ^ 2 * ((1 + 3 / 2 * R) * M_star * ‖x‖) ^ 2 := by
                gcongr; exact hL2_bound σ hγσ hσγ1 x
            _ = (C₁ * (1 + 3 / 2 * R) * M_star * ‖x‖) ^ 2 := by ring
            _ ≤ (M_unif * ‖x‖) ^ 2 := pow_le_pow_left₀ (by positivity)
                  (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)) 2
        have hlin_le := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
        calc ‖S.realOperator t x‖
            = Real.exp (σ * t) * (Real.exp (-(σ * t)) * ‖S.realOperator t x‖) := by
              rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          _ ≤ Real.exp (σ * t) * (M_unif * ‖x‖) :=
              mul_le_mul_of_nonneg_left hlin_le (Real.exp_nonneg _)
          _ = M_unif * Real.exp (σ * t) * ‖x‖ := by ring
    have hb_γ : S.HasGrowthBound γ M_unif := by
      refine StronglyContinuousSemigroup.hasGrowthBound_of_bound hM_unif_ge fun t ht ↦ ?_
      let σn : ℕ → ℝ := fun n ↦ γ + 1 / ((n : ℝ) + 2)
      have htend : Tendsto (fun n : ℕ ↦ M_unif * Real.exp (σn n * t)) atTop
          (𝓝 (M_unif * Real.exp (γ * t))) :=
        tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp
          ((by simpa [σn] using tendsto_const_nhds.add (tendsto_one_div_nat_add_hilbert 2) :
            Tendsto σn atTop (𝓝 γ)).mul_const t))
      refine ge_of_tendsto' htend fun n ↦ hstep (σn n)
        (by dsimp only [σn]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])
        (by dsimp only [σn]
            have : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
            linarith) t ht
    let S' : StronglyContinuousSemigroup H := S.expShift γ
    have hb'₀ : S'.HasGrowthBound 0 M_unif := by simpa [S'] using hb_γ.expShift (lambda := γ)
    have hS' : S'.IsComplexLinear := S'.isComplexLinear_iff.mpr fun t z x ↦ by
      dsimp only [S']; rw [StronglyContinuousSemigroup.expShift_apply, smul_apply, smul_apply,
        (S.isComplexLinear_iff.mp hS) t z x, smul_comm]
    have hres' : ∀ z : ℂ, 0 < z.re → ‖LinearPMap.resolvent (S'.complexGenerator hS') z‖ ≤ R := by
      intro z hz; refine ContinuousLinearMap.opNorm_le_bound _ hR_nn fun x ↦ ?_
      have heq_int : LinearPMap.resolvent (S'.complexGenerator hS') z x =
          LinearPMap.resolvent (S.complexGenerator hS) (z + (γ : ℂ)) x := by
        rw [S'.resolvent_complexGenerator_apply hS' hb'₀ hz x,
          S.resolvent_complexGenerator_apply hS hb_γ (show γ < (z + (γ : ℂ)).re by simp [hz]) x]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        dsimp only [S']
        rw [S.expShift_realOperator_apply_of_nonneg γ t ht.le x, complex_exp_smul_real_exp_smul]
        congr 2; push_cast; ring
      rw [heq_int]
      exact ((LinearPMap.resolvent (S.complexGenerator hS) (z + (γ : ℂ))).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hres_all (z + (γ : ℂ)) (by simp; linarith)) (norm_nonneg x))
    have hgp := S'.hasGrowthBound_of_resolvent_bounded_rightHalfPlane hS' hb'₀ hres'
    set ε : ℝ := Real.log 2 / (2 * M_unif ^ 4 * (1 + R) ^ 2 + 1)
    have hε : 0 < ε := div_pos (Real.log_pos (by norm_num)) (by positivity)
    have hb_neg : S.HasGrowthBound (γ - ε) (2 * M_unif) := by
      have h1 := hgp.expShift (lambda := -γ)
      rw [StronglyContinuousSemigroup.expShift_expShift, add_neg_cancel,
        StronglyContinuousSemigroup.expShift_zero] at h1
      simpa [sub_eq_add_neg, add_comm] using h1
    have hle_γ := S.growthBound_le_of_hasGrowthBound hb_neg
    rw [hγ_eq, EReal.coe_le_coe_iff] at hle_γ; linarith

/-- **Hilbert-space Plancherel resolvent bound** (Section 2.2): on a complex Hilbert space $H$,
for a complex-linear $C_0$-semigroup $S$,
$K_{\omega, 2} \le \sup_{\mathrm{Re}\,z \ge \omega} \|(z - A)^{-1}\|$. -/
theorem duhamelENorm_two_le_hilbertResolventESup {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) (ω : ℝ) :
    duhamelENorm S ω 2 ≤ hilbertResolventESup S hS ω := by
  by_cases hr : hilbertResolventESup S hS ω = ⊤
  · rw [hr]; exact le_top
  · let R : ℝ := (hilbertResolventESup S hS ω).toReal
    have hR_nn : 0 ≤ R := ENNReal.toReal_nonneg
    have hres_all : ∀ z : ℂ, ω ≤ z.re → ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ R :=
      fun z hz ↦ norm_resolvent_le_of_hilbertResolventESup_ne_top hr hz
    obtain ⟨ω₀, M₀, hω₀, hb₀⟩ := exists_hasGrowthBound_lt_of_hilbertResolventESup_ne_top S hS hr
    rw [duhamelENorm_def, ← ENNReal.ofReal_toReal hr]
    refine iSup_le fun u ↦ ?_
    let f : ℝ → H := (u : ℝ → H)
    have hf_ω : expWeightedLpENorm ω 2 (Ioi 0) f < ⊤ := by
      rw [← eLpNorm_weightedHalfLineMeasure_eq ω two_pos f]; exact u.2
    let σn : ℕ → ℝ := fun n ↦ ω + 1 / ((n : ℝ) + 1)
    have hω_le_σn : ∀ n : ℕ, ω ≤ σn n := fun n ↦ by
      dsimp only [σn]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hσn_anti : Antitone σn := fun m n hmn ↦ by
      dsimp only [σn]
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
        (by gcongr : (m : ℝ) + 1 ≤ (n : ℝ) + 1)]
    have h_enorm_mono : ∀ {α β : ℝ}, α ≤ β →
        expWeightedLpENorm β 2 (Ioi 0) f ≤ expWeightedLpENorm α 2 (Ioi 0) f := fun {α β} hαβ ↦ by
      have hf_ω_ne : expWeightedLpENorm ω 2 (Ioi 0) f ≠ ⊤ := hf_ω.ne
      have h1 : AEStronglyMeasurable (fun s ↦ Real.exp (-(ω * s)) • f s)
          (volume.restrict (Ioi 0)) :=
        aestronglyMeasurable_of_eLpNorm_ne_top (by rwa [← expWeightedLpENorm_def])
      have hβ_meas : AEStronglyMeasurable (fun s ↦ Real.exp (-(β * s)) • f s)
          (volume.restrict (Ioi 0)) :=
        (((Real.continuous_exp.comp
          (continuous_const.mul continuous_id : Continuous fun s : ℝ ↦ (ω - β) * s)
          ).aestronglyMeasurable).smul h1).congr
          (ae_of_all _ fun s ↦ by simp [smul_smul, ← Real.exp_add]; congr 2; ring)
      rw [expWeightedLpENorm_def, expWeightedLpENorm_def, ENNReal.ofReal_ofNat]
      refine eLpNorm_mono_ae hβ_meas (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hs])) (norm_nonneg _)
    have hf_σn : ∀ n : ℕ, expWeightedLpENorm (σn n) 2 (Ioi 0) f < ⊤ := fun n ↦
      (h_enorm_mono (hω_le_σn n)).trans_lt hf_ω
    let g : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ ‖Real.exp (-(σn n * t)) • duhamelConv S f t‖ₑ ^ (2 : ℝ)
    have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦ by
      rw [show g n = (fun a : ℝ≥0∞ ↦ a ^ 2) ∘
          fun t ↦ ‖Real.exp (-(σn n * t)) • duhamelConv S f t‖ₑ from
        funext fun _ ↦ ENNReal.rpow_two _]
      exact ((ENNReal.continuous_pow 2).comp
        (continuous_exp_neg_mul_smul_duhamelConv S (σn n) (hf_σn n)).eNorm).measurable
    have hg_mono_pt : ∀ {t : ℝ}, 0 < t → Monotone (fun n ↦ g n t) := fun {t} ht m n hmn ↦ by
      dsimp only [g]; refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [eNorm_smul, eNorm_smul, Real.eNorm_eq_ofReal (Real.exp_nonneg _),
        Real.eNorm_eq_ofReal (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (by nlinarith [hσn_anti hmn]))) zero_le
    have hg_sup : (fun t ↦ ⨆ n : ℕ, g n t) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t ↦ ‖Real.exp (-(ω * t)) • duhamelConv S f t‖ₑ ^ (2 : ℝ) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
      have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-(σn n * t))) atTop (𝓝 (Real.exp (-(ω * t)))) :=
        (Real.continuous_exp.tendsto _).comp
          ((by simpa [σn] using tendsto_const_nhds.add (tendsto_one_div_nat_add_hilbert 1) :
            Tendsto σn atTop (𝓝 ω)).mul_const t).neg
      have h2 : Tendsto (fun n : ℕ ↦ ‖Real.exp (-(σn n * t)) • duhamelConv S f t‖ₑ) atTop
          (𝓝 ‖Real.exp (-(ω * t)) • duhamelConv S f t‖ₑ) := by
        simp only [eNorm_smul, Real.eNorm_eq_ofReal (Real.exp_nonneg _)]
        exact ENNReal.Tendsto.mul_const
          ((ENNReal.continuous_ofReal.tendsto _).comp h1) (Or.inr eNorm_ne_top)
      exact iSup_eq_of_tendsto (hg_mono_pt (mem_Ioi.mp ht))
        ((ENNReal.continuous_rpow_const.tendsto _).comp h2)
    have hconv_le : expWeightedLpENorm ω 2 (Ioi 0) (duhamelConv S f) ≤
        ENNReal.ofReal R * expWeightedLpENorm ω 2 (Ioi 0) f := by
      rw [expWeightedLpENorm_two_eq
          (continuous_exp_neg_mul_smul_duhamelConv S ω hf_ω).aestronglyMeasurable.restrict,
        ← lintegral_congr_ae hg_sup]
      refine lintegral_iSup_rpow_half_le hg_meas
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht ↦ hg_mono_pt (mem_Ioi.mp ht))
        fun n ↦ ?_
      have hn := (expWeightedLpENorm_two_duhamelConv_le_of_resolvent_bound S hS hb₀
        (hω₀.trans_le (hω_le_σn n)) hR_nn
        (fun ξ ↦ hres_all _ (by simp [hω_le_σn n])) (hf_σn n)).trans
        (mul_le_mul_of_nonneg_left (h_enorm_mono (hω_le_σn n)) zero_le)
      rw [← expWeightedLpENorm_two_sq_eq (continuous_exp_neg_mul_smul_duhamelConv
        S (σn n) (hf_σn n)).aestronglyMeasurable.restrict]
      exact ENNReal.rpow_le_rpow hn (by norm_num)
    rw [ofReal_norm_weightedHalfLineLp_eq two_pos u, eLpNorm_weightedHalfLineMeasure_eq ω two_pos]
    exact ENNReal.div_le_of_le_mul hconv_le

/-- **Theorem `\ref{int2}`** (`\eqref{int.4}`): for a complex-linear $C_0$-semigroup $S$ on a
complex Hilbert space $H$, $\omega \in \mathbb{R}$ with
$\sup_{\mathrm{Re}\,z \ge \omega} \|(z - A)^{-1}\| < \infty$, continuous positive
$m : [0, \infty) \to (0, \infty)$ with $\|S(s)\| \le m(s)$, and $t, a, b > 0$ with $t \ge a + b$,
$\|S(t)\| \le \frac{e^{\omega t}}{r(\omega) \|1/m\|_{e^{-\omega \cdot} L^2(0, a)}
\|1/m\|_{e^{-\omega \cdot} L^2(0, b)}}$. -/
theorem hilbert_semigroup_norm_le_of_resolventRadius
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {ω a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : a + b ≤ t) (hr : hilbertResolventESup S hS ω ≠ ⊤)
    {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s)
    (hm_bound : ∀ s ≥ 0, ‖S.realOperator s‖ ≤ m s) :
    ‖S.realOperator t‖ ≤
      Real.exp (ω * t) /
        (hilbertResolventRadius S hS ω *
          expWeightedLpNorm (-ω) 2 (Ioo 0 a) (fun s ↦ 1 / m s) *
          expWeightedLpNorm (-ω) 2 (Ioo 0 b) (fun s ↦ 1 / m s)) := by
  have hK_le := duhamelENorm_two_le_hilbertResolventESup S hS ω
  have hK_real : duhamelNorm S ω 2 ≤ 1 / hilbertResolventRadius S hS ω := by
    rw [duhamelNorm_def, ← toReal_hilbertResolventESup_eq_one_div S hS ω]
    exact ENNReal.toReal_mono hr hK_le
  have hden_nn : 0 ≤ expWeightedLpNorm (-ω) 2 (Ioo 0 a) (fun s ↦ 1 / m s) *
      expWeightedLpNorm (-ω) 2 (Ioo 0 b) (fun s ↦ 1 / m s) :=
    mul_nonneg (expWeightedLpNorm_nonneg _ _ _ _) (expWeightedLpNorm_nonneg _ _ _ _)
  exact (semigroup_norm_le_of_duhamelNorm S (by norm_num : (1 : ℝ) < 2)
    Real.HolderConjugate.two_two ha hb ht (ne_top_of_le_ne_top hr hK_le)
    hm_cont hm_pos hm_bound).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK_real (Real.exp_nonneg _)) hden_nn).trans_eq
      (by rw [one_div_mul_eq_div, div_div, mul_assoc]))

end HilbertPlancherel

end Papers.arxiv_2303_09320

end
