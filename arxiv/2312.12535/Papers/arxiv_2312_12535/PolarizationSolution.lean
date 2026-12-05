module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Papadimitriou, "Integral means of
   solutions of the one-dimensional Poisson equation with Robin boundary conditions",
   arXiv:2312.12535v1, https://arxiv.org/abs/2312.12535, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128706. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.Polarization
public import PaperLib.MeasureTheory.Function.PolarizationInequalities
public import Papers.arxiv_2312_12535.IntegralInequalities
public import Papers.arxiv_2312_12535.RearrangementGreen
public import Papers.arxiv_2312_12535.RobinProblem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Pointwise and Reflected Comparisons of Robin Solutions under Polarization

This module formalizes the pointwise and reflected-sum comparison inequalities between the Robin
Poisson solution `u_f` and the polarized solution `u_{f_H}`, together with the four-way equality
characterization linking pointwise equality to `f = f_H` a.e. and `u_f = u_{f_H}` on `[-π, π]`,
proved from `arXiv:2312.12535v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.12535».robinPolarize_neg_symm`,
  `Papers.«arxiv-2312.12535».robinSolution_robinPolarize_neg_symm`, and
  `Papers.«arxiv-2312.12535».comp_neg_ae_eq_robinPolarize_iff`: negation symmetries relating
  `b ∈ (-π, 0)` and `-b ∈ (0, π)`.
* `Papers.«arxiv-2312.12535».robinSolution_polarize_add_reflect_le`: reflected-sum dominance
  `u_f(x) + u_f(2b - x) ≤ u_{f_H}(x) + u_{f_H}(2b - x)` on `polarInterval b`.
* `Papers.«arxiv-2312.12535».robinSolution_le_robinSolution_polarize_reflect`: reflected pointwise
  dominance `u_f(x) ≤ u_{f_H}(2b - x)` on `polarInterval b`.
* `Papers.«arxiv-2312.12535».robinSolution_le_robinSolution_polarize_of_neg` and
  `Papers.«arxiv-2312.12535».robinSolution_le_robinSolution_polarize_of_pos`: pointwise dominance
  `u_f(x) ≤ u_{f_H}(x)` on `[b, π]` (for `b < 0`) and `[-π, b]` (for `b > 0`).
* `Papers.«arxiv-2312.12535».robinSolution_polarize_eq_tfae_of_neg`,
  `Papers.«arxiv-2312.12535».robinSolution_polarize_eq_tfae_of_pos`,
  `Papers.«arxiv-2312.12535».robinSolution_polarize_exists_eq_iff_ae_of_pos`, and
  `Papers.«arxiv-2312.12535».robinSolution_polarize_exists_eq_iff_ae_of_neg`: four-way equality
  characterization between `u_f` and `u_{f_H}`.

## Source correspondence

* `arXiv:2312.12535v1`, Section 5 (Lemma `\label{karamata uf}`, equations `\label{uf syn uf}`,
  `\label{uf uf polwsh polwsh}`, and `\label{uf uf polwsh}`).
-/

public noncomputable section

namespace Papers.arxiv_2312_12535

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real

/-! ### Symmetry helpers -/

/-- Reflection symmetry `robinPolarize (-b) (fun z ↦ f (-z)) (-y) = robinPolarize b f y`. -/
theorem robinPolarize_neg_symm (b : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    robinPolarize (-b) (fun z ↦ f (-z)) (-y) = robinPolarize b f y := by
  have hind : (Icc (-π) π).indicator (fun z ↦ f (-z)) =
      fun z ↦ (Icc (-π) π).indicator f (-z) := by
    ext z
    by_cases hz : z ∈ Icc (-π) π
    · have hnz : -z ∈ Icc (-π) π := ⟨by linarith [hz.2], by linarith [hz.1]⟩
      rw [indicator_of_mem hz, indicator_of_mem hnz]
    · have hnz : -z ∉ Icc (-π) π := fun h ↦ hz ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [indicator_of_notMem hz, indicator_of_notMem hnz]
  rw [robinPolarize_apply, robinPolarize_apply, hind, polarizeZero_neg]

/-- Reflection equivariance of `robinSolution` composed with `robinPolarize`. -/
theorem robinSolution_robinPolarize_neg_symm (α b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    robinSolution α (robinPolarize (-b) (fun z ↦ f (-z))) (-x) =
      robinSolution α (robinPolarize b f) x := by
  have hfn : (fun y ↦ robinPolarize (-b) (fun z ↦ f (-z)) (-y)) = robinPolarize b f :=
    funext (robinPolarize_neg_symm b f)
  have h1 := robinSolution_neg_symm α (robinPolarize (-b) (fun z ↦ f (-z))) (-x)
  rw [hfn, neg_neg] at h1
  exact h1.symm

private lemma integrableOn_comp_neg {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-π) π) volume) :
    IntegrableOn (fun y ↦ f (-y)) (Icc (-π) π) volume := by
  have h_eq : reflectAt (0 : ℝ) = fun y : ℝ ↦ -y :=
    funext fun y ↦ by rw [reflectAt_apply]; ring
  have hmp : MeasurePreserving (fun y : ℝ ↦ -y) volume volume :=
    h_eq ▸ measurePreserving_reflectAt (0 : ℝ)
  have hemb : MeasurableEmbedding (fun y : ℝ ↦ -y) :=
    h_eq ▸ measurableEmbedding_reflectAt (0 : ℝ)
  have hint := (hmp.integrable_comp_emb hemb).2 (hf.integrable_indicator measurableSet_Icc)
  refine hint.integrableOn.congr_fun (fun y hy ↦ ?_) measurableSet_Icc
  have hny : -y ∈ Icc (-π) π := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simp [indicator_of_mem hny]

private lemma nonneg_ae_comp_neg {f : ℝ → ℝ}
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) :
    0 ≤ᵐ[volume.restrict (Icc (-π) π)] fun y ↦ f (-y) := by
  have h_eq : reflectAt (0 : ℝ) = fun y : ℝ ↦ -y :=
    funext fun y ↦ by rw [reflectAt_apply]; ring
  have hmp : MeasurePreserving (fun y : ℝ ↦ -y) volume volume :=
    h_eq ▸ measurePreserving_reflectAt (0 : ℝ)
  have h0 : ∀ᵐ y ∂volume, y ∈ Icc (-π) π → 0 ≤ f y :=
    (ae_restrict_iff' measurableSet_Icc).mp hf_nn
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hmp.quasiMeasurePreserving.ae h0] with y hy hyS
  exact hy ⟨by linarith [hyS.2], by linarith [hyS.1]⟩

/-- Almost-everywhere polarization invariance transfers across spatial reflection `y ↦ -y`. -/
theorem comp_neg_ae_eq_robinPolarize_iff {b : ℝ} {f : ℝ → ℝ} :
    ((fun y ↦ f (-y)) =ᵐ[volume.restrict (Icc (-π) π)]
        robinPolarize (-b) (fun y ↦ f (-y))) ↔
      f =ᵐ[volume.restrict (Icc (-π) π)] robinPolarize b f := by
  have h_eq : reflectAt (0 : ℝ) = fun y : ℝ ↦ -y :=
    funext fun y ↦ by rw [reflectAt_apply]; ring
  have hmp : MeasurePreserving (fun y : ℝ ↦ -y) volume volume :=
    h_eq ▸ measurePreserving_reflectAt (0 : ℝ)
  have hq := hmp.quasiMeasurePreserving
  rw [Filter.EventuallyEq, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc,
    ae_restrict_iff' measurableSet_Icc]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [hq.ae h] with y hy hyS
    have hny : -y ∈ Icc (-π) π := ⟨by linarith [hyS.2], by linarith [hyS.1]⟩
    have h1 := hy hny
    rw [neg_neg, robinPolarize_neg_symm] at h1
    exact h1
  · filter_upwards [hq.ae h] with y hy hyS
    have hny : -y ∈ Icc (-π) π := ⟨by linarith [hyS.2], by linarith [hyS.1]⟩
    have hsym := robinPolarize_neg_symm b f (-y)
    rw [neg_neg] at hsym
    exact (hy hny).trans hsym.symm

/-! ### Reflected-sum and reflected pointwise comparisons -/

private lemma mem_Icc_of_mem_polarInterval {b x : ℝ} (hb : b ∈ Ioo (-π) 0 ∪ Ioo 0 π)
    (hx : x ∈ polarInterval b) : x ∈ Icc (-π) π ∧ 2 * b - x ∈ Icc (-π) π := by
  rcases hb with hb_neg | hb_pos
  · rw [polarInterval_of_neg hb_neg.2] at hx
    exact ⟨⟨hx.1, hx.2.trans (hb_neg.2.le.trans Real.pi_pos.le)⟩,
      ⟨by linarith [hb_neg.1, hx.2], by linarith [hb_neg.2, hx.1]⟩⟩
  · rw [polarInterval_of_pos hb_pos.1] at hx
    exact ⟨⟨(by linarith [Real.pi_pos, hb_pos.1] : -π ≤ b).trans hx.1, hx.2⟩,
      ⟨by linarith [hb_pos.1, hx.2], by linarith [hb_pos.2, hx.1]⟩⟩

private lemma robinPolarize_greenRobin_add_reflect {α b x : ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0 ∪ Ioo 0 π) (hx : x ∈ polarInterval b) :
    robinPolarize b (fun y ↦ greenRobin α x y + greenRobin α (2 * b - x) y) =
      (Icc (-π) π).indicator (fun y ↦ greenRobin α x y + greenRobin α (2 * b - x) y) := by
  let S := Icc (-π) π
  let K : ℝ → ℝ := fun y ↦ greenRobin α x y + greenRobin α (2 * b - x) y
  let K₀ : ℝ → ℝ := fun y ↦ max 0 (K y)
  obtain ⟨hxS, hx'S⟩ := mem_Icc_of_mem_polarInterval hb hx
  have hK_nn : ∀ y ∈ S, 0 ≤ K y := fun y hy ↦
    add_nonneg (greenRobin_pos hα hxS hy).le (greenRobin_pos hα hx'S hy).le
  have hK₀_nn : ∀ y, 0 ≤ K₀ y := fun y ↦ le_max_left 0 (K y)
  have hK₀_eq : ∀ y ∈ S, K₀ y = K y := fun y hy ↦ max_eq_right (hK_nn y hy)
  have hind : S.indicator K = S.indicator K₀ := by
    ext y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, indicator_of_mem hy, hK₀_eq y hy]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]
  ext y
  rw [robinPolarize_apply, hind]
  rcases hb with hb_neg | hb_pos
  · have hb_Icc : b ∈ S := ⟨hb_neg.1.le, hb_neg.2.le.trans Real.pi_pos.le⟩
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      rcases le_or_gt y b with hyb | hby
      · have hyI : y ∈ Icc (-π) b := ⟨hy.1, hyb⟩
        rw [polarizeZero_indicator_Icc_of_neg_mem_Icc_left hb_neg hyI]
        have hle : K y ≤ K (2 * b - y) :=
          greenRobin_add_reflect_le hα (Or.inl hb_neg) (by rwa [polarInterval_of_neg hb_neg.2])
        rw [min_eq_left (max_le_max le_rfl hle)]
      · rcases le_or_gt y (2 * b + π) with hy2 | h2y
        · have hyI : y ∈ Icc b (2 * b + π) := ⟨hby.le, hy2⟩
          rw [polarizeZero_indicator_Icc_of_neg_mem_Icc_right hb_neg hyI]
          have hy'I : 2 * b - y ∈ polarInterval b := by
            rw [polarInterval_of_neg hb_neg.2]
            exact ⟨by linarith, by linarith⟩
          have hle := greenRobin_add_reflect_le (x := x) hα (Or.inl hb_neg) hy'I
          rw [show 2 * b - (2 * b - y) = y by ring] at hle
          rw [max_eq_left (max_le_max le_rfl hle)]
        · rw [polarizeZero_indicator_Icc_of_neg_mem_Ioc hb_neg hK₀_nn ⟨h2y, hy.2⟩,
            hK₀_eq y hy]
    · rw [polarizeZero_indicator_Icc_eq_zero_of_notMem hb_Icc hK₀_nn hy, indicator_of_notMem hy]
  · have hb_Icc : b ∈ S := ⟨(by linarith [Real.pi_pos, hb_pos.1] : -π ≤ b), hb_pos.2.le⟩
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      rcases lt_or_ge y (2 * b - π) with hy2 | h2y
      · rw [polarizeZero_indicator_Icc_of_pos_mem_Ico hb_pos hK₀_nn ⟨hy.1, hy2⟩,
          hK₀_eq y hy]
      · rcases le_or_gt y b with hyb | hby
        · have hyI : y ∈ Icc (2 * b - π) b := ⟨h2y, hyb⟩
          rw [polarizeZero_indicator_Icc_of_pos_mem_Icc_left hb_pos hyI]
          have hy'I : 2 * b - y ∈ polarInterval b := by
            rw [polarInterval_of_pos hb_pos.1]
            exact ⟨by linarith, by linarith⟩
          have hle := greenRobin_add_reflect_le (x := x) hα (Or.inr hb_pos) hy'I
          rw [show 2 * b - (2 * b - y) = y by ring] at hle
          rw [max_eq_left (max_le_max le_rfl hle)]
        · have hyI : y ∈ Icc b π := ⟨hby.le, hy.2⟩
          rw [polarizeZero_indicator_Icc_of_pos_mem_Icc_right hb_pos hyI]
          have hle : K y ≤ K (2 * b - y) :=
            greenRobin_add_reflect_le hα (Or.inr hb_pos) (by rwa [polarInterval_of_pos hb_pos.1])
          rw [min_eq_left (max_le_max le_rfl hle)]
    · rw [polarizeZero_indicator_Icc_eq_zero_of_notMem hb_Icc hK₀_nn hy, indicator_of_notMem hy]

/-- Reflected-sum dominance `u_f(x) + u_f(2b - x) ≤ u_{f_H}(x) + u_{f_H}(2b - x)` for
`x ∈ polarInterval b`. -/
theorem robinSolution_polarize_add_reflect_le {α b : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0 ∪ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) {x : ℝ} (hx : x ∈ polarInterval b) :
    robinSolution α f x + robinSolution α f (2 * b - x) ≤
      robinSolution α (robinPolarize b f) x +
        robinSolution α (robinPolarize b f) (2 * b - x) := by
  let S := Icc (-π) π
  let K : ℝ → ℝ := fun y ↦ greenRobin α x y + greenRobin α (2 * b - x) y
  obtain ⟨hxS, hx'S⟩ := mem_Icc_of_mem_polarInterval hb hx
  have hb_Icc : b ∈ S := hb.elim
    (fun h ↦ ⟨h.1.le, h.2.le.trans Real.pi_pos.le⟩)
    (fun h ↦ ⟨(by linarith [Real.pi_pos, h.1] : -π ≤ b), h.2.le⟩)
  have hK_cont : ContinuousOn K S :=
    (((continuous_greenRobin α).comp (continuous_const.prodMk continuous_id)).add
      ((continuous_greenRobin α).comp (continuous_const.prodMk continuous_id))).continuousOn
  have hK_nn : ∀ y ∈ S, 0 ≤ K y := fun y hy ↦
    add_nonneg (greenRobin_pos hα hxS hy).le (greenRobin_pos hα hx'S hy).le
  have hG1 : IntegrableOn (fun y ↦ greenRobin α x y * f y) S volume :=
    (hf.mul_continuousOn
      ((continuous_greenRobin α).comp (continuous_const.prodMk continuous_id)).continuousOn
      isCompact_Icc).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
  have hG2 : IntegrableOn (fun y ↦ greenRobin α (2 * b - x) y * f y) S volume :=
    (hf.mul_continuousOn
      ((continuous_greenRobin α).comp (continuous_const.prodMk continuous_id)).continuousOn
      isCompact_Icc).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
  have hGH1 : IntegrableOn (fun y ↦ greenRobin α x y * robinPolarize b f y) S volume :=
    ((IntegrableOn.robinPolarize hf b).mul_continuousOn
      ((continuous_greenRobin α).comp (continuous_const.prodMk continuous_id)).continuousOn
      isCompact_Icc).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
  have hGH2 : IntegrableOn (fun y ↦ greenRobin α (2 * b - x) y * robinPolarize b f y) S volume :=
    ((IntegrableOn.robinPolarize hf b).mul_continuousOn
      ((continuous_greenRobin α).comp (continuous_const.prodMk continuous_id)).continuousOn
      isCompact_Icc).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
  have hLHS : robinSolution α f x + robinSolution α f (2 * b - x) = ∫ y in S, f y * K y := by
    rw [robinSolution_apply, robinSolution_apply, ← integral_add hG1 hG2]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    dsimp only [K]; ring
  have hRHS : robinSolution α (robinPolarize b f) x +
      robinSolution α (robinPolarize b f) (2 * b - x) =
      ∫ y in S, robinPolarize b f y * robinPolarize b K y := by
    rw [robinSolution_apply, robinSolution_apply, ← integral_add hGH1 hGH2,
      robinPolarize_greenRobin_add_reflect hα hb hx]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    rw [indicator_of_mem hy]; ring
  rw [hLHS, hRHS]
  exact robinPolarize_setIntegral_mul_le_of_continuousOn hb_Icc hf hf_nn hK_cont hK_nn

private lemma greenRobin_le_reflect_right_of_neg {α b x y : ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0) (hx : x ∈ Icc (-π) b) (hy : y ∈ Icc (-π) b) :
    greenRobin α x (2 * b - y) ≤ greenRobin α (2 * b - x) (2 * b - y) := by
  have hc := robinConst_pos hα
  have hcpi := robinConst_mul_pi_lt_one hα
  let c := robinConst α
  let x' := 2 * b - x
  let y' := 2 * b - y
  have hy'_ge : b ≤ y' := by dsimp only [y']; linarith [hy.2]
  have hy'_le : y' ≤ π := by dsimp only [y']; linarith [hb.2, hy.1]
  have hxy'_abs : |x - y'| = y' - x := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hy'_ge))]
    ring
  rcases le_or_gt x' y' with hx'y' | hy'x'
  · have hdiff : greenRobin α x' y' - greenRobin α x y' = (b - x) * (1 - c * y') := by
      simp only [greenRobin_apply, x', y'] at hxy'_abs ⊢
      rw [hxy'_abs, abs_of_nonpos (sub_nonpos.mpr hx'y')]
      change (-(1 / 2) * c * (2 * b - x) * (2 * b - y) -
          (1 / 2) * -(2 * b - x - (2 * b - y)) + 1 / (2 * c)) -
        (-(1 / 2) * c * x * (2 * b - y) - (1 / 2) * (2 * b - y - x) + 1 / (2 * c)) =
        (b - x) * (1 - c * (2 * b - y))
      ring
    have h1cy' : 0 ≤ 1 - c * y' := by dsimp only [c]; nlinarith
    linarith [mul_nonneg (sub_nonneg.mpr hx.2) h1cy']
  · have hdiff : greenRobin α x' y' - greenRobin α x y' =
        (y' - b) - c * (b - x) * y' := by
      simp only [greenRobin_apply, x', y'] at hxy'_abs ⊢
      rw [hxy'_abs, abs_of_nonneg (sub_nonneg.mpr hy'x'.le)]
      change (-(1 / 2) * c * (2 * b - x) * (2 * b - y) -
          (1 / 2) * (2 * b - x - (2 * b - y)) + 1 / (2 * c)) -
        (-(1 / 2) * c * x * (2 * b - y) - (1 / 2) * (2 * b - y - x) + 1 / (2 * c)) =
        (2 * b - y - b) - c * (b - x) * (2 * b - y)
      ring
    rcases le_or_gt y' 0 with hy'0 | hy'0
    · have hprod : 0 ≤ -(c * (b - x) * y') := by
        have : c * (b - x) * y' ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc.le (sub_nonneg.mpr hx.2)) hy'0
        linarith
      linarith [sub_nonneg.mpr hy'_ge]
    · have hbx_le : b - x ≤ π := by linarith [hb.2, hx.1]
      have hcbx : c * (b - x) ≤ 1 := by dsimp only [c]; nlinarith
      have h1_nn : 0 ≤ y' * (1 - c * (b - x)) := mul_nonneg hy'0.le (sub_nonneg.mpr hcbx)
      linarith [hb.2]

private lemma greenRobin_le_reflect_both_of_neg {α b x y : ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0) (hx : x ∈ Icc (-π) b) (hy : y ∈ Icc (-π) b) :
    greenRobin α x y ≤ greenRobin α (2 * b - x) (2 * b - y) := by
  have hc := robinConst_pos hα
  have habs : |2 * b - x - (2 * b - y)| = |x - y| := by
    rw [show 2 * b - x - (2 * b - y) = -(x - y) by ring, abs_neg]
  have hdiff : greenRobin α (2 * b - x) (2 * b - y) - greenRobin α x y =
      robinConst α * (-b) * ((b - x) + (b - y)) := by
    simp only [greenRobin_apply]
    rw [habs]
    ring
  have hpos : 0 ≤ robinConst α * (-b) * ((b - x) + (b - y)) :=
    mul_nonneg (mul_nonneg hc.le (by linarith [hb.2])) (by linarith [hx.2, hy.2])
  linarith

private lemma pair_weighted_le_min_max {a b c d p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hsum : a + b ≤ c + d) (hbd : b ≤ d) (had : a ≤ d) :
    a * p + b * q ≤ c * min p q + d * max p q := by
  rcases le_total p q with hpq | hqp
  · rw [min_eq_left hpq, max_eq_right hpq]
    have hdiff : (c * p + d * q) - (a * p + b * q) =
        (c + d - a - b) * p + (d - b) * (q - p) := by ring
    nlinarith
  · rw [min_eq_right hqp, max_eq_left hqp]
    have hdiff : (c * q + d * p) - (a * p + b * q) =
        (c + d - a - b) * q + (d - a) * (p - q) := by ring
    nlinarith

private lemma robinSolution_le_robinSolution_polarize_reflect_of_neg {α b : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hb : b ∈ Ioo (-π) 0) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) {x : ℝ} (hx : x ∈ Icc (-π) b) :
    robinSolution α f x ≤ robinSolution α (robinPolarize b f) (2 * b - x) := by
  let S := Icc (-π) π
  let f₀ : ℝ → ℝ := fun y ↦ max 0 (f y)
  have hf₀_nn : ∀ y, 0 ≤ f₀ y := fun y ↦ le_max_left 0 (f y)
  have hf₀_ae : f₀ =ᵐ[volume.restrict S] f :=
    hf_nn.mono fun y hy ↦ max_eq_right hy
  have hf₀_int : IntegrableOn f₀ S volume := hf.congr_fun_ae hf₀_ae.symm
  have hf_sol : robinSolution α f x = robinSolution α f₀ x :=
    congrFun (robinSolution_congr_ae hf₀_ae.symm) x
  have hf_pol : robinSolution α (robinPolarize b f) (2 * b - x) =
      robinSolution α (robinPolarize b f₀) (2 * b - x) :=
    congrFun (robinSolution_congr_ae (ae_restrict_of_ae (robinPolarize_congr_ae b hf₀_ae.symm)))
      (2 * b - x)
  rw [hf_sol, hf_pol]
  let m : ℝ := 2 * b + π
  have hpi_le : -π ≤ π := by linarith [Real.pi_pos]
  have hpi_le_b : -π ≤ b := hb.1.le
  have hb_le_m : b ≤ m := by dsimp only [m]; linarith [hb.1]
  have hm_le_pi : m ≤ π := by dsimp only [m]; linarith [hb.2]
  have hG_int : IntervalIntegrable (fun y ↦ greenRobin α x y * f₀ y) volume (-π) π :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hpi_le).mpr <|
      (hf₀_int.mul_continuousOn
        ((continuous_greenRobin α).comp (continuous_const.prodMk continuous_id)).continuousOn
        isCompact_Icc).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
  have hGH_int : IntervalIntegrable
      (fun y ↦ greenRobin α (2 * b - x) y * robinPolarize b f₀ y) volume (-π) π :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hpi_le).mpr <|
      ((IntegrableOn.robinPolarize hf₀_int b).mul_continuousOn
        ((continuous_greenRobin α).comp (continuous_const.prodMk continuous_id)).continuousOn
        isCompact_Icc).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
  have hb_uIcc : b ∈ uIcc (-π) π := by rw [uIcc_of_le hpi_le]; exact ⟨hpi_le_b, by linarith [hb.2]⟩
  have hm_uIcc : m ∈ uIcc (-π) π := by rw [uIcc_of_le hpi_le]; exact ⟨by linarith [hb.1], hm_le_pi⟩
  have hG_pb := hG_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hb_uIcc)
  have hG_bm := hG_int.mono_set (uIcc_subset_uIcc hb_uIcc hm_uIcc)
  have hG_mp := hG_int.mono_set (uIcc_subset_uIcc hm_uIcc right_mem_uIcc)
  have hGH_pb := hGH_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hb_uIcc)
  have hGH_bm := hGH_int.mono_set (uIcc_subset_uIcc hb_uIcc hm_uIcc)
  have hGH_mp := hGH_int.mono_set (uIcc_subset_uIcc hm_uIcc right_mem_uIcc)
  have htail_le :
      (∫ y in m..π, greenRobin α x y * f₀ y) ≤
        ∫ y in m..π, greenRobin α (2 * b - x) y * robinPolarize b f₀ y := by
    refine intervalIntegral.integral_mono_on hm_le_pi hG_mp hGH_mp fun y hy ↦ ?_
    have hGl : greenRobin α x y ≤ greenRobin α (2 * b - x) y :=
      greenRobin_le_reflect_of_neg hα hb hx hy
    rcases eq_or_lt_of_le hy.1 with rfl | hmy
    · have hm_mem : m ∈ Icc b (2 * b + π) := ⟨hb_le_m, le_rfl⟩
      rw [robinPolarize_of_neg_mem_Icc_right hb hm_mem]
      exact (mul_le_mul_of_nonneg_right hGl (hf₀_nn m)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _)
          (greenRobin_pos hα ⟨by linarith [hb.1, hx.2], by linarith [hb.2, hx.1]⟩
            ⟨by linarith [hb.1], hm_le_pi⟩).le)
    · rw [robinPolarize_of_neg_mem_Ioc hb hf₀_nn ⟨hmy, hy.2⟩]
      exact mul_le_mul_of_nonneg_right hGl (hf₀_nn y)
  have hG_comp :
      (∫ y in b..m, greenRobin α x y * f₀ y) =
        ∫ y in (-π)..b, greenRobin α x (2 * b - y) * f₀ (2 * b - y) := by
    rw [intervalIntegral.integral_comp_sub_left (fun y ↦ greenRobin α x y * f₀ y) (2 * b)]
    have h1 : 2 * b - b = b := by ring
    have h2 : 2 * b - -π = m := by dsimp only [m]; ring
    rw [h1, h2]
  have hGH_comp :
      (∫ y in b..m, greenRobin α (2 * b - x) y * robinPolarize b f₀ y) =
        ∫ y in (-π)..b,
          greenRobin α (2 * b - x) (2 * b - y) * robinPolarize b f₀ (2 * b - y) := by
    rw [intervalIntegral.integral_comp_sub_left
      (fun y ↦ greenRobin α (2 * b - x) y * robinPolarize b f₀ y) (2 * b)]
    have h1 : 2 * b - b = b := by ring
    have h2 : 2 * b - -π = m := by dsimp only [m]; ring
    rw [h1, h2]
  have hG_bm_comp : IntervalIntegrable
      (fun y ↦ greenRobin α x (2 * b - y) * f₀ (2 * b - y)) volume (-π) b := by
    have hc := hG_bm.comp_sub_left (2 * b)
    have h1 : 2 * b - b = b := by ring
    have h2 : 2 * b - m = -π := by dsimp only [m]; ring
    rw [h1, h2] at hc
    exact hc.symm
  have hGH_bm_comp : IntervalIntegrable
      (fun y ↦ greenRobin α (2 * b - x) (2 * b - y) * robinPolarize b f₀ (2 * b - y))
      volume (-π) b := by
    have hc := hGH_bm.comp_sub_left (2 * b)
    have h1 : 2 * b - b = b := by ring
    have h2 : 2 * b - m = -π := by dsimp only [m]; ring
    rw [h1, h2] at hc
    exact hc.symm
  have hhead_le :
      (∫ y in (-π)..b, greenRobin α x y * f₀ y) +
          (∫ y in b..m, greenRobin α x y * f₀ y) ≤
        (∫ y in (-π)..b, greenRobin α (2 * b - x) y * robinPolarize b f₀ y) +
          (∫ y in b..m, greenRobin α (2 * b - x) y * robinPolarize b f₀ y) := by
    rw [hG_comp, hGH_comp, ← intervalIntegral.integral_add hG_pb hG_bm_comp,
      ← intervalIntegral.integral_add hGH_pb hGH_bm_comp]
    refine intervalIntegral.integral_mono_on hpi_le_b (hG_pb.add hG_bm_comp)
      (hGH_pb.add hGH_bm_comp) fun y hy ↦ ?_
    have hy' : 2 * b - y ∈ Icc b (2 * b + π) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [robinPolarize_of_neg_mem_Icc_left hb hy, robinPolarize_of_neg_mem_Icc_right hb hy',
      show 2 * b - (2 * b - y) = y by ring, max_comm]
    exact pair_weighted_le_min_max (hf₀_nn y) (hf₀_nn (2 * b - y))
      (greenRobin_reflect_left_add_le hα (Or.inl hb) (by rwa [polarInterval_of_neg hb.2]))
      (greenRobin_le_reflect_right_of_neg hα hb hx hy)
      (greenRobin_le_reflect_both_of_neg hα hb hx hy)
  have hsplit_L : robinSolution α f₀ x =
      ((∫ y in (-π)..b, greenRobin α x y * f₀ y) +
          (∫ y in b..m, greenRobin α x y * f₀ y)) +
        ∫ y in m..π, greenRobin α x y * f₀ y := by
    rw [robinSolution_apply, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le,
      ← intervalIntegral.integral_add_adjacent_intervals (hG_pb.trans hG_bm) hG_mp,
      ← intervalIntegral.integral_add_adjacent_intervals hG_pb hG_bm]
  have hsplit_R : robinSolution α (robinPolarize b f₀) (2 * b - x) =
      ((∫ y in (-π)..b, greenRobin α (2 * b - x) y * robinPolarize b f₀ y) +
          (∫ y in b..m, greenRobin α (2 * b - x) y * robinPolarize b f₀ y)) +
        ∫ y in m..π, greenRobin α (2 * b - x) y * robinPolarize b f₀ y := by
    rw [robinSolution_apply, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le,
      ← intervalIntegral.integral_add_adjacent_intervals (hGH_pb.trans hGH_bm) hGH_mp,
      ← intervalIntegral.integral_add_adjacent_intervals hGH_pb hGH_bm]
  rw [hsplit_L, hsplit_R]
  exact add_le_add hhead_le htail_le

/-- Pointwise reflected dominance `u_f(x) ≤ u_{f_H}(2b - x)` for `x ∈ polarInterval b`. -/
theorem robinSolution_le_robinSolution_polarize_reflect {α b : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0 ∪ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) {x : ℝ} (hx : x ∈ polarInterval b) :
    robinSolution α f x ≤ robinSolution α (robinPolarize b f) (2 * b - x) := by
  rcases hb with hb_neg | hb_pos
  · rw [polarInterval_of_neg hb_neg.2] at hx
    exact robinSolution_le_robinSolution_polarize_reflect_of_neg hα hb_neg hf hf_nn hx
  · rw [polarInterval_of_pos hb_pos.1] at hx
    have hb' : -b ∈ Ioo (-π) 0 := ⟨by linarith [hb_pos.2], by linarith [hb_pos.1]⟩
    have hx' : -x ∈ Icc (-π) (-b) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h := robinSolution_le_robinSolution_polarize_reflect_of_neg hα hb'
      (integrableOn_comp_neg hf) (nonneg_ae_comp_neg hf_nn) hx'
    rw [robinSolution_neg_symm,
      show 2 * (-b) - -x = -(2 * b - x) by ring,
      robinSolution_robinPolarize_neg_symm] at h
    exact h

/-! ### Pointwise dominance and four-way equality characterization -/

private lemma robinPolarize_greenRobin_eq_of_neg_mem_Icc {α b x : ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0) (hx : x ∈ Icc b π) :
    robinPolarize b (greenRobin α x) = (Icc (-π) π).indicator (greenRobin α x) := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · exact (greenRobin_polarize_eq_iff_of_neg hα ⟨hb.1.le.trans hx.1, hx_neg⟩ hb.2.ne).mpr
      (Or.inl hx.1)
  · exact robinPolarize_greenRobin_zero hα b
  · exact (greenRobin_polarize_eq_iff_of_pos hα ⟨hx_pos, hx.2⟩ hb.2.ne).mpr (Or.inl hb.2)

private lemma robinPolarize_ae_eq_of_disagreement_greenRobin_of_neg {α b x : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hb : b ∈ Ioo (-π) 0) (hx : x ∈ Icc b π)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f)
    (hvol : volume (polarizeDisagreementZero b ((Icc (-π) π).indicator f)
      ((Icc (-π) π).indicator (greenRobin α x))) = 0) :
    f =ᵐ[volume.restrict (Icc (-π) π)] robinPolarize b f := by
  let S := Icc (-π) π
  let f_ext := S.indicator f
  let g_ext := S.indicator (greenRobin α x)
  let N := polarizeDisagreementZero b f_ext g_ext
  have hN0 : ∀ᵐ y ∂volume, y ∉ N := compl_mem_ae_iff.mpr hvol
  have hNref : ∀ᵐ y ∂volume, reflectAt b y ∉ N :=
    (measurePreserving_reflectAt b).quasiMeasurePreserving.ae hN0
  have hf0 : ∀ᵐ y ∂volume, y ∈ S → 0 ≤ f y := (ae_restrict_iff' measurableSet_Icc).mp hf_nn
  have hf0_ref : ∀ᵐ y ∂volume, reflectAt b y ∈ S → 0 ≤ f (reflectAt b y) :=
    (measurePreserving_reflectAt b).quasiMeasurePreserving.ae hf0
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hN0, hNref, hf0, hf0_ref] with y hy hy_ref hy0 _ hyS
  rw [robinPolarize_apply, polarizeZero_of_neg hb.2]
  rcases lt_trichotomy y b with hyb | rfl | hby
  · have href_mem : reflectAt b y ∈ Ioc b (2 * b + π) := by
      rw [reflectAt_apply]; exact ⟨by linarith, by linarith [hyS.1]⟩
    have href_S : reflectAt b y ∈ S :=
      ⟨hb.1.le.trans href_mem.1.le, href_mem.2.trans (by linarith [hb.2])⟩
    have hG_lt : greenRobin α x y < greenRobin α x (reflectAt b y) := by
      have h := greenRobin_gt_reflect_of_neg hα hb hx href_mem
      rw [reflectAt_apply, show 2 * b - (2 * b - y) = y by ring] at h
      rwa [reflectAt_apply]
    have hnot_lt : ¬ f (reflectAt b y) < f y := by
      intro hlt
      apply hy_ref
      rw [mem_polarizeDisagreementZero_iff, polarHalfLine_of_neg hb.2, mem_Ioi]
      refine ⟨href_mem.1, Or.inl ⟨?_, ?_⟩⟩
      · dsimp only [f_ext]
        rw [reflectAt_involutive, indicator_of_mem href_S, indicator_of_mem hyS]
        exact hlt
      · dsimp only [g_ext]
        rw [reflectAt_involutive, indicator_of_mem hyS, indicator_of_mem href_S]
        exact hG_lt
    rw [polarizeRight_of_lt _ hyb, indicator_of_mem hyS, indicator_of_mem href_S,
      min_eq_left (not_lt.mp hnot_lt)]
  · rw [polarizeRight_self, indicator_of_mem hyS]
  · rw [polarizeRight_of_ge _ hby.le, indicator_of_mem hyS]
    rcases le_or_gt y (2 * b + π) with hy2 | h2y
    · have href_S : reflectAt b y ∈ S := by
        rw [reflectAt_apply]; exact ⟨by linarith, by linarith [hb.2, Real.pi_pos]⟩
      have hG_lt : greenRobin α x (reflectAt b y) < greenRobin α x y := by
        simpa only [reflectAt_apply] using greenRobin_gt_reflect_of_neg hα hb hx ⟨hby, hy2⟩
      have hnot_lt : ¬ f y < f (reflectAt b y) := by
        intro hlt
        apply hy
        rw [mem_polarizeDisagreementZero_iff, polarHalfLine_of_neg hb.2, mem_Ioi]
        refine ⟨hby, Or.inl ⟨?_, ?_⟩⟩
        · dsimp only [f_ext]
          rw [indicator_of_mem hyS, indicator_of_mem href_S]
          exact hlt
        · dsimp only [g_ext]
          rw [indicator_of_mem href_S, indicator_of_mem hyS]
          exact hG_lt
      rw [indicator_of_mem href_S, max_eq_left (not_lt.mp hnot_lt)]
    · have href_not : reflectAt b y ∉ S := fun hm ↦ by
        rw [reflectAt_apply] at hm; linarith [hm.1]
      rw [indicator_of_notMem href_not, max_eq_left (hy0 hyS)]

/-- Pointwise dominance `u_f(x) ≤ u_{f_H}(x)` for `b ∈ (-π, 0)` and `x ∈ [b, π]`. -/
theorem robinSolution_le_robinSolution_polarize_of_neg {α b : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) {x : ℝ} (hx : x ∈ Icc b π) :
    robinSolution α f x ≤ robinSolution α (robinPolarize b f) x := by
  let S := Icc (-π) π
  have hb_Icc : b ∈ S := ⟨hb.1.le, hb.2.le.trans Real.pi_pos.le⟩
  have hxS : x ∈ S := ⟨hb.1.le.trans hx.1, hx.2⟩
  have hG_cont : ContinuousOn (greenRobin α x) S :=
    ((continuous_greenRobin α).comp (continuous_const.prodMk continuous_id)).continuousOn
  have hG_nn : ∀ y ∈ S, 0 ≤ greenRobin α x y := fun y hy ↦ (greenRobin_pos hα hxS hy).le
  have hL : robinSolution α f x = ∫ y in S, f y * greenRobin α x y := by
    rw [robinSolution_apply]
    exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦ mul_comm _ _
  have hR : robinSolution α (robinPolarize b f) x =
      ∫ y in S, robinPolarize b f y * robinPolarize b (greenRobin α x) y := by
    rw [robinSolution_apply, robinPolarize_greenRobin_eq_of_neg_mem_Icc hα hb hx]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    rw [indicator_of_mem hy, mul_comm]
  rw [hL, hR]
  exact robinPolarize_setIntegral_mul_le_of_continuousOn hb_Icc hf hf_nn hG_cont hG_nn

/-- Pointwise dominance `u_f(x) ≤ u_{f_H}(x)` for `b ∈ (0, π)` and `x ∈ [-π, b]`. -/
theorem robinSolution_le_robinSolution_polarize_of_pos {α b : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) {x : ℝ} (hx : x ∈ Icc (-π) b) :
    robinSolution α f x ≤ robinSolution α (robinPolarize b f) x := by
  have hb' : -b ∈ Ioo (-π) 0 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hx' : -x ∈ Icc (-b) π := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := robinSolution_le_robinSolution_polarize_of_neg hα hb'
    (integrableOn_comp_neg hf) (nonneg_ae_comp_neg hf_nn) hx'
  rwa [robinSolution_neg_symm, robinSolution_robinPolarize_neg_symm] at h

/-- Four-way equality characterization between `u_f` and `u_{f_H}` for `b ∈ (-π, 0)`. -/
theorem robinSolution_polarize_eq_tfae_of_neg {α b : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) :
    List.TFAE [
      ∃ x ∈ Icc b π, robinSolution α f x = robinSolution α (robinPolarize b f) x,
      ∀ x ∈ Icc b π, robinSolution α f x = robinSolution α (robinPolarize b f) x,
      f =ᵐ[volume.restrict (Icc (-π) π)] robinPolarize b f,
      EqOn (robinSolution α f) (robinSolution α (robinPolarize b f)) (Icc (-π) π)
    ] := by
  let S := Icc (-π) π
  have hb_Icc : b ∈ S := ⟨hb.1.le, hb.2.le.trans Real.pi_pos.le⟩
  tfae_have 1 → 3
  | ⟨x, hx, heq⟩ => by
    have hxS : x ∈ S := ⟨hb.1.le.trans hx.1, hx.2⟩
    have hG_cont : ContinuousOn (greenRobin α x) S :=
      ((continuous_greenRobin α).comp (continuous_const.prodMk continuous_id)).continuousOn
    have hG_nn : ∀ y ∈ S, 0 ≤ greenRobin α x y := fun y hy ↦ (greenRobin_pos hα hxS hy).le
    have hL : robinSolution α f x = ∫ y in S, f y * greenRobin α x y := by
      rw [robinSolution_apply]
      exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦ mul_comm _ _
    have hR : robinSolution α (robinPolarize b f) x =
        ∫ y in S, robinPolarize b f y * robinPolarize b (greenRobin α x) y := by
      rw [robinSolution_apply, robinPolarize_greenRobin_eq_of_neg_mem_Icc hα hb hx]
      refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
      rw [indicator_of_mem hy, mul_comm]
    rw [hL, hR] at heq
    have hvol := (robinPolarize_setIntegral_mul_eq_iff_of_continuousOn
      hb_Icc hf hf_nn hG_cont hG_nn).mp heq
    exact robinPolarize_ae_eq_of_disagreement_greenRobin_of_neg hα hb hx hf_nn hvol
  tfae_have 3 → 4
  | hae, x, _ => by rw [robinSolution_congr_ae hae]
  tfae_have 4 → 2
  | heqOn, x, hx => heqOn ⟨hb.1.le.trans hx.1, hx.2⟩
  tfae_have 2 → 1
  | hall => ⟨π, ⟨hb.2.le.trans Real.pi_pos.le, le_rfl⟩,
    hall π ⟨hb.2.le.trans Real.pi_pos.le, le_rfl⟩⟩
  tfae_finish

/-- Four-way equality characterization between `u_f` and `u_{f_H}` for `b ∈ (0, π)`. -/
theorem robinSolution_polarize_eq_tfae_of_pos {α b : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) :
    List.TFAE [
      ∃ x ∈ Icc (-π) b, robinSolution α f x = robinSolution α (robinPolarize b f) x,
      ∀ x ∈ Icc (-π) b, robinSolution α f x = robinSolution α (robinPolarize b f) x,
      f =ᵐ[volume.restrict (Icc (-π) π)] robinPolarize b f,
      EqOn (robinSolution α f) (robinSolution α (robinPolarize b f)) (Icc (-π) π)
    ] := by
  have hb' : -b ∈ Ioo (-π) 0 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have ht := robinSolution_polarize_eq_tfae_of_neg hα hb'
    (integrableOn_comp_neg hf) (nonneg_ae_comp_neg hf_nn)
  have hpol_eq : robinSolution α (robinPolarize (-b) (fun y ↦ f (-y))) =
      fun x ↦ robinSolution α (robinPolarize b f) (-x) := by
    ext x
    have h := robinSolution_robinPolarize_neg_symm α b f (-x)
    rwa [neg_neg] at h
  have hsol_eq : robinSolution α (fun y ↦ f (-y)) = fun x ↦ robinSolution α f (-x) := by
    ext x
    have h := robinSolution_neg_symm α f (-x)
    rwa [neg_neg] at h
  have h1 : (∃ x ∈ Icc (-π) b, robinSolution α f x = robinSolution α (robinPolarize b f) x) ↔
      ∃ x ∈ Icc (-b) π, robinSolution α (fun y ↦ f (-y)) x =
        robinSolution α (robinPolarize (-b) (fun y ↦ f (-y))) x := by
    rw [hsol_eq, hpol_eq]
    refine ⟨fun ⟨x, hx, heq⟩ ↦ ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      by dsimp only; rw [neg_neg]; exact heq⟩,
      fun ⟨x, hx, heq⟩ ↦ ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, heq⟩⟩
  have h2 : (∀ x ∈ Icc (-π) b, robinSolution α f x = robinSolution α (robinPolarize b f) x) ↔
      ∀ x ∈ Icc (-b) π, robinSolution α (fun y ↦ f (-y)) x =
        robinSolution α (robinPolarize (-b) (fun y ↦ f (-y))) x := by
    rw [hsol_eq, hpol_eq]
    refine ⟨fun h x hx ↦ h (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      fun h x hx ↦ by
        have this := h (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        dsimp only at this
        rwa [neg_neg] at this⟩
  have h4 : EqOn (robinSolution α f) (robinSolution α (robinPolarize b f)) (Icc (-π) π) ↔
      EqOn (robinSolution α (fun y ↦ f (-y)))
        (robinSolution α (robinPolarize (-b) (fun y ↦ f (-y)))) (Icc (-π) π) := by
    rw [hsol_eq, hpol_eq]
    refine ⟨fun h x hx ↦ h ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      fun h x hx ↦ by
        have this := h (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        dsimp only at this
        rwa [neg_neg] at this⟩
  tfae_have 1 → 3 := fun hp ↦ comp_neg_ae_eq_robinPolarize_iff.mp ((ht.out 1 3).mp (h1.mp hp))
  tfae_have 3 → 4 := fun hae ↦ h4.mpr ((ht.out 3 4).mp (comp_neg_ae_eq_robinPolarize_iff.mpr hae))
  tfae_have 4 → 2 := fun heq ↦ h2.mpr ((ht.out 4 2).mp (h4.mp heq))
  tfae_have 2 → 1 := fun hall ↦ ⟨-π, ⟨le_rfl, by linarith [hb.1, Real.pi_pos]⟩,
    hall (-π) ⟨le_rfl, by linarith [hb.1, Real.pi_pos]⟩⟩
  tfae_finish

/-- Equivalence between pointwise equality at some `x ∈ [-π, b]` and `f = f_H` a.e. for
`b ∈ (0, π)`. -/
theorem robinSolution_polarize_exists_eq_iff_ae_of_pos {α b : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) :
    (∃ x ∈ Icc (-π) b, robinSolution α f x = robinSolution α (robinPolarize b f) x) ↔
      f =ᵐ[volume.restrict (Icc (-π) π)] robinPolarize b f :=
  (robinSolution_polarize_eq_tfae_of_pos hα hb hf hf_nn).out 1 3

/-- Equivalence between pointwise equality at some `x ∈ [b, π]` and `f = f_H` a.e. for
`b ∈ (-π, 0)`. -/
theorem robinSolution_polarize_exists_eq_iff_ae_of_neg {α b : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) :
    (∃ x ∈ Icc b π, robinSolution α f x = robinSolution α (robinPolarize b f) x) ↔
      f =ᵐ[volume.restrict (Icc (-π) π)] robinPolarize b f :=
  (robinSolution_polarize_eq_tfae_of_neg hα hb hf hf_nn).out 1 3

end Papers.arxiv_2312_12535

end
