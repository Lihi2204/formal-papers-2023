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
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2312_12535.IntegralInequalities
public import Papers.arxiv_2312_12535.Karamata
public import Papers.arxiv_2312_12535.PolarizationSolution
public import Papers.arxiv_2312_12535.RearrangementGreen
public import Papers.arxiv_2312_12535.RobinProblem
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Convex-Karamata, Integral-Mean, and $L^p$ Polarization Comparisons

This module formalizes the two-point convex-Karamata inequalities for `φ ∘ u_f` vs `φ ∘ u_{f_H}`,
the polarization convex integral mean comparison theorem (with strict-monotonicity equality
characterization), and the resulting $L^p$ norm inequalities (`1 ≤ p ≤ ∞`) for solutions of the
one-dimensional Robin Poisson equation, proved from `arXiv:2312.12535v1` under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2312.12535».comp_robinSolution_polarize_add_reflect_le`,
  `Papers.«arxiv-2312.12535».comp_robinSolution_polarize_add_reflect_le_Ioo`,
  `Papers.«arxiv-2312.12535».comp_robinSolution_polarize_le_of_pos`,
  `Papers.«arxiv-2312.12535».comp_robinSolution_polarize_le_of_neg`,
  `Papers.«arxiv-2312.12535».comp_robinSolution_polarize_eq_tfae_of_pos`, and
  `Papers.«arxiv-2312.12535».comp_robinSolution_polarize_eq_tfae_of_neg`: convex-Karamata
  two-point and pointwise inequalities and equality characterizations.
* `Papers.«arxiv-2312.12535».integrableOn_comp_robinSolution`,
  `Papers.«arxiv-2312.12535».integral_comp_robinSolution_le_polarize`,
  `Papers.«arxiv-2312.12535».integral_comp_robinSolution_eq_polarize_iff`,
  `Papers.«arxiv-2312.12535».isRobinSolution_integral_comp_le_polarize`, and
  `Papers.«arxiv-2312.12535».isRobinSolution_integral_comp_eq_polarize_iff`: polarization convex
  integral mean comparison and equality iff `f = f_H` a.e.
* `Papers.«arxiv-2312.12535».eLpNorm_robinSolution_eq_ofReal_integral_max_rpow`,
  `Papers.«arxiv-2312.12535».eLpNorm_robinSolution_le_polarize`, and
  `Papers.«arxiv-2312.12535».isRobinSolution_eLpNorm_le_polarize`: $L^p$ norm inequalities
  (`1 ≤ p ≤ ∞`) under polarization.

## Source correspondence

* `arXiv:2312.12535v1`, Section 1 (Theorem `\label{polarconvex}`, `\label{ineq polar}`, and
  `\label{Lp polar}`) and Section 5 (Proposition `\label{karamata phi}` and proof of Theorem
  `\label{polarconvex}`).
-/

public noncomputable section

namespace Papers.arxiv_2312_12535

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real

/-! ### Convex-Karamata inequalities for Robin solutions -/

private lemma robinSolution_max_reflect_le {α b : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0 ∪ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) {x : ℝ} (hx : x ∈ polarInterval b) :
    max (robinSolution α f x) (robinSolution α f (2 * b - x)) ≤
      max (robinSolution α (robinPolarize b f) x)
        (robinSolution α (robinPolarize b f) (2 * b - x)) := by
  have h1 : robinSolution α f x ≤ robinSolution α (robinPolarize b f) (2 * b - x) :=
    robinSolution_le_robinSolution_polarize_reflect hα hb hf hf_nn hx
  have h2 : robinSolution α f (2 * b - x) ≤ robinSolution α (robinPolarize b f) (2 * b - x) := by
    rcases hb with hb_neg | hb_pos
    · rw [polarInterval_of_neg hb_neg.2] at hx
      exact robinSolution_le_robinSolution_polarize_of_neg hα hb_neg hf hf_nn
        ⟨by linarith [hx.2], by linarith [hb_neg.2, hx.1]⟩
    · rw [polarInterval_of_pos hb_pos.1] at hx
      exact robinSolution_le_robinSolution_polarize_of_pos hα hb_pos hf hf_nn
        ⟨by linarith [hb_pos.1, hx.2], by linarith [hx.1]⟩
  exact (max_le h1 h2).trans (le_max_right _ _)

/-- Two-point Karamata inequality `φ(u_f(x)) + φ(u_f(2b - x)) ≤ φ(u_{f_H}(x)) + φ(u_{f_H}(2b - x))`
for convex monotone `φ : ℝ → ℝ` and `x ∈ polarInterval b`. -/
theorem comp_robinSolution_polarize_add_reflect_le {α b : ℝ} {f φ : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0 ∪ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_mono : Monotone φ) {x : ℝ} (hx : x ∈ polarInterval b) :
    φ (robinSolution α f x) + φ (robinSolution α f (2 * b - x)) ≤
      φ (robinSolution α (robinPolarize b f) x) +
        φ (robinSolution α (robinPolarize b f) (2 * b - x)) :=
  karamata_pair_le hφ_conv hφ_mono
    (robinSolution_max_reflect_le hα hb hf hf_nn hx)
    (robinSolution_polarize_add_reflect_le hα hb hf hf_nn hx)

/-- Local-interval variant of the two-point Karamata inequality for `φ` convex and nondecreasing on
`(a₀, M)`. -/
theorem comp_robinSolution_polarize_add_reflect_le_Ioo {α b a₀ M : ℝ} {f φ : ℝ → ℝ}
    (hα : 0 < α) (hb : b ∈ Ioo (-π) 0 ∪ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f)
    (hφ_conv : ConvexOn ℝ (Ioo a₀ M) φ) (hφ_mono : MonotoneOn φ (Ioo a₀ M))
    {x : ℝ} (hx : x ∈ polarInterval b)
    (hu₁ : robinSolution α f x ∈ Ioo a₀ M)
    (hu₂ : robinSolution α f (2 * b - x) ∈ Ioo a₀ M)
    (hv₁ : robinSolution α (robinPolarize b f) x ∈ Ioo a₀ M)
    (hv₂ : robinSolution α (robinPolarize b f) (2 * b - x) ∈ Ioo a₀ M) :
    φ (robinSolution α f x) + φ (robinSolution α f (2 * b - x)) ≤
      φ (robinSolution α (robinPolarize b f) x) +
        φ (robinSolution α (robinPolarize b f) (2 * b - x)) :=
  karamata_pair_le_Ioo hφ_conv hφ_mono hu₁ hu₂ hv₁ hv₂
    (robinSolution_max_reflect_le hα hb hf hf_nn hx)
    (robinSolution_polarize_add_reflect_le hα hb hf hf_nn hx)

/-- Pointwise monotonicity `φ(u_f(x)) ≤ φ(u_{f_H}(x))` for `b ∈ (0, π)` and `x ∈ [-π, b]`. -/
theorem comp_robinSolution_polarize_le_of_pos {α b : ℝ} {f φ : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hφ_mono : Monotone φ) {x : ℝ}
    (hx : x ∈ Icc (-π) b) :
    φ (robinSolution α f x) ≤ φ (robinSolution α (robinPolarize b f) x) :=
  hφ_mono (robinSolution_le_robinSolution_polarize_of_pos hα hb hf hf_nn hx)

/-- Pointwise monotonicity `φ(u_f(x)) ≤ φ(u_{f_H}(x))` for `b ∈ (-π, 0)` and `x ∈ [b, π]`. -/
theorem comp_robinSolution_polarize_le_of_neg {α b : ℝ} {f φ : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hφ_mono : Monotone φ) {x : ℝ}
    (hx : x ∈ Icc b π) :
    φ (robinSolution α f x) ≤ φ (robinSolution α (robinPolarize b f) x) :=
  hφ_mono (robinSolution_le_robinSolution_polarize_of_neg hα hb hf hf_nn hx)

/-- Three-way equality characterization for `φ ∘ u_f` vs `φ ∘ u_{f_H}` when `φ` is strictly
increasing and `b ∈ (0, π)`. -/
theorem comp_robinSolution_polarize_eq_tfae_of_pos {α b : ℝ} {f φ : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hφ_smono : StrictMono φ) :
    List.TFAE [
      ∃ x ∈ Icc (-π) b, φ (robinSolution α f x) = φ (robinSolution α (robinPolarize b f) x),
      ∀ x ∈ Icc (-π) b, φ (robinSolution α f x) = φ (robinSolution α (robinPolarize b f) x),
      f =ᵐ[volume.restrict (Icc (-π) π)] robinPolarize b f
    ] := by
  have ht := robinSolution_polarize_eq_tfae_of_pos hα hb hf hf_nn
  have h13 : (∃ x ∈ Icc (-π) b, robinSolution α f x = robinSolution α (robinPolarize b f) x) ↔
      f =ᵐ[volume.restrict (Icc (-π) π)] robinPolarize b f := ht.out 1 3
  have h32 : f =ᵐ[volume.restrict (Icc (-π) π)] robinPolarize b f ↔
      ∀ x ∈ Icc (-π) b, robinSolution α f x = robinSolution α (robinPolarize b f) x := ht.out 3 2
  tfae_have 1 → 3 := fun ⟨x, hx, heq⟩ ↦ h13.mp ⟨x, hx, hφ_smono.injective heq⟩
  tfae_have 3 → 2 := fun hae x hx ↦ congrArg φ (h32.mp hae x hx)
  tfae_have 2 → 1 := fun hall ↦ ⟨-π, ⟨le_rfl, by linarith [hb.1, Real.pi_pos]⟩,
    hall (-π) ⟨le_rfl, by linarith [hb.1, Real.pi_pos]⟩⟩
  tfae_finish

/-- Three-way equality characterization for `φ ∘ u_f` vs `φ ∘ u_{f_H}` when `φ` is strictly
increasing and `b ∈ (-π, 0)`. -/
theorem comp_robinSolution_polarize_eq_tfae_of_neg {α b : ℝ} {f φ : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hφ_smono : StrictMono φ) :
    List.TFAE [
      ∃ x ∈ Icc b π, φ (robinSolution α f x) = φ (robinSolution α (robinPolarize b f) x),
      ∀ x ∈ Icc b π, φ (robinSolution α f x) = φ (robinSolution α (robinPolarize b f) x),
      f =ᵐ[volume.restrict (Icc (-π) π)] robinPolarize b f
    ] := by
  have ht := robinSolution_polarize_eq_tfae_of_neg hα hb hf hf_nn
  have h13 : (∃ x ∈ Icc b π, robinSolution α f x = robinSolution α (robinPolarize b f) x) ↔
      f =ᵐ[volume.restrict (Icc (-π) π)] robinPolarize b f := ht.out 1 3
  have h32 : f =ᵐ[volume.restrict (Icc (-π) π)] robinPolarize b f ↔
      ∀ x ∈ Icc b π, robinSolution α f x = robinSolution α (robinPolarize b f) x := ht.out 3 2
  tfae_have 1 → 3 := fun ⟨x, hx, heq⟩ ↦ h13.mp ⟨x, hx, hφ_smono.injective heq⟩
  tfae_have 3 → 2 := fun hae x hx ↦ congrArg φ (h32.mp hae x hx)
  tfae_have 2 → 1 := fun hall ↦ ⟨π, ⟨hb.2.le.trans Real.pi_pos.le, le_rfl⟩,
    hall π ⟨hb.2.le.trans Real.pi_pos.le, le_rfl⟩⟩
  tfae_finish

/-! ### Polarization integral-mean comparison and $L^p$ inequalities -/

/-- Integrability of `x ↦ φ (robinSolution α f x)` on `[-π, π]` for convex `φ : ℝ → ℝ`. -/
theorem integrableOn_comp_robinSolution {α : ℝ} {f φ : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-π) π) volume) (hφ_conv : ConvexOn ℝ Set.univ φ) :
    IntegrableOn (fun x ↦ φ (robinSolution α f x)) (Icc (-π) π) volume := by
  have hφ_cont : Continuous φ :=
    continuousOn_univ.mp (hφ_conv.continuousOn isOpen_univ)
  exact (hφ_cont.comp_continuousOn (continuousOn_robinSolution hf)).integrableOn_Icc

private lemma integrableOn_comp_neg_Icc_pi {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-π) π) volume) :
    IntegrableOn (fun y ↦ f (-y)) (Icc (-π) π) volume := by
  have hrefl_eq : reflectAt (0 : ℝ) = fun y : ℝ ↦ -y := by
    ext y; simp [reflectAt_apply]
  have hmp : MeasurePreserving (fun y : ℝ ↦ -y) volume volume :=
    hrefl_eq ▸ measurePreserving_reflectAt (0 : ℝ)
  have hemb : MeasurableEmbedding (fun y : ℝ ↦ -y) :=
    hrefl_eq ▸ measurableEmbedding_reflectAt (0 : ℝ)
  have hint := (hmp.integrable_comp_emb hemb).2 (hf.integrable_indicator measurableSet_Icc)
  refine hint.integrableOn.congr_fun (fun y hy ↦ ?_) measurableSet_Icc
  have hny : -y ∈ Icc (-π) π := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simp [indicator_of_mem hny]

private lemma nonneg_ae_comp_neg_Icc_pi {f : ℝ → ℝ}
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) :
    0 ≤ᵐ[volume.restrict (Icc (-π) π)] fun y ↦ f (-y) := by
  have hrefl_eq : reflectAt (0 : ℝ) = fun y : ℝ ↦ -y := by
    ext y; simp [reflectAt_apply]
  have hmp : MeasurePreserving (fun y : ℝ ↦ -y) volume volume :=
    hrefl_eq ▸ measurePreserving_reflectAt (0 : ℝ)
  have h0 : ∀ᵐ y ∂volume, y ∈ Icc (-π) π → 0 ≤ f y :=
    (ae_restrict_iff' measurableSet_Icc).mp hf_nn
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hmp.quasiMeasurePreserving.ae h0] with y hy hyS
  exact hy ⟨by linarith [hyS.2], by linarith [hyS.1]⟩

private lemma intervalIntegrable_comp_robinSolution {α : ℝ} {f φ : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-π) π) volume) (hφ_conv : ConvexOn ℝ Set.univ φ) :
    IntervalIntegrable (fun x ↦ φ (robinSolution α f x)) volume (-π) π :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).mpr
    (integrableOn_comp_robinSolution hf hφ_conv)

private lemma integral_comp_robinSolution_tail_le_of_pos {α b : ℝ} {f φ : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_mono : Monotone φ) :
    (∫ x in (2 * b - π)..π, φ (robinSolution α f x)) ≤
      ∫ x in (2 * b - π)..π, φ (robinSolution α (robinPolarize b f) x) := by
  have hpi_le : -π ≤ π := by linarith [Real.pi_pos]
  let m : ℝ := 2 * b - π
  have hm_ge : -π ≤ m := by dsimp only [m]; linarith [hb.1]
  have hm_le_b : m ≤ b := by dsimp only [m]; linarith [hb.2]
  have hb_le_pi : b ≤ π := hb.2.le
  have hF_int := intervalIntegrable_comp_robinSolution (α := α) hf hφ_conv
  have hFH_int :=
    intervalIntegrable_comp_robinSolution (α := α) (IntegrableOn.robinPolarize hf b) hφ_conv
  have hm_uIcc : m ∈ uIcc (-π) π := by
    rw [uIcc_of_le hpi_le]; exact ⟨hm_ge, hm_le_b.trans hb_le_pi⟩
  have hb_uIcc : b ∈ uIcc (-π) π := by
    rw [uIcc_of_le hpi_le]; exact ⟨hm_ge.trans hm_le_b, hb_le_pi⟩
  have hF_mb := hF_int.mono_set (uIcc_subset_uIcc hm_uIcc hb_uIcc)
  have hF_bp := hF_int.mono_set (uIcc_subset_uIcc hb_uIcc right_mem_uIcc)
  have hFH_mb := hFH_int.mono_set (uIcc_subset_uIcc hm_uIcc hb_uIcc)
  have hFH_bp := hFH_int.mono_set (uIcc_subset_uIcc hb_uIcc right_mem_uIcc)
  have hF_comp :
      (∫ x in b..π, φ (robinSolution α f (2 * b - x))) =
        ∫ x in m..b, φ (robinSolution α f x) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x ↦ φ (robinSolution α f x)) (2 * b),
      show 2 * b - b = b by ring]
  have hFH_comp :
      (∫ x in b..π, φ (robinSolution α (robinPolarize b f) (2 * b - x))) =
        ∫ x in m..b, φ (robinSolution α (robinPolarize b f) x) := by
    rw [intervalIntegral.integral_comp_sub_left
      (fun x ↦ φ (robinSolution α (robinPolarize b f) x)) (2 * b),
      show 2 * b - b = b by ring]
  have hF_refl_int : IntervalIntegrable
      (fun x ↦ φ (robinSolution α f (2 * b - x))) volume b π := by
    have hc := hF_mb.comp_sub_left (2 * b)
    have h1 : 2 * b - b = b := by ring
    have h2 : 2 * b - m = π := by dsimp only [m]; ring
    rw [h1, h2] at hc
    exact hc.symm
  have hFH_refl_int : IntervalIntegrable
      (fun x ↦ φ (robinSolution α (robinPolarize b f) (2 * b - x))) volume b π := by
    have hc := hFH_mb.comp_sub_left (2 * b)
    have h1 : 2 * b - b = b := by ring
    have h2 : 2 * b - m = π := by dsimp only [m]; ring
    rw [h1, h2] at hc
    exact hc.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hF_mb hF_bp,
    ← intervalIntegral.integral_add_adjacent_intervals hFH_mb hFH_bp,
    ← hF_comp, ← hFH_comp,
    ← intervalIntegral.integral_add hF_refl_int hF_bp,
    ← intervalIntegral.integral_add hFH_refl_int hFH_bp]
  refine intervalIntegral.integral_mono_on hb_le_pi (hF_refl_int.add hF_bp)
    (hFH_refl_int.add hFH_bp) fun x hx ↦ ?_
  rw [add_comm (φ (robinSolution α f (2 * b - x))),
    add_comm (φ (robinSolution α (robinPolarize b f) (2 * b - x)))]
  exact comp_robinSolution_polarize_add_reflect_le hα (Or.inr hb) hf hf_nn hφ_conv hφ_mono
    (by rwa [polarInterval_of_pos hb.1])

private lemma integral_comp_robinSolution_le_polarize_of_pos {α b : ℝ} {f φ : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_mono : Monotone φ) :
    ∫ x in Icc (-π) π, φ (robinSolution α f x) ≤
      ∫ x in Icc (-π) π, φ (robinSolution α (robinPolarize b f) x) := by
  have hpi_le : -π ≤ π := by linarith [Real.pi_pos]
  let m : ℝ := 2 * b - π
  have hm_ge : -π ≤ m := by dsimp only [m]; linarith [hb.1]
  have hm_le_b : m ≤ b := by dsimp only [m]; linarith [hb.2]
  have hF_int := intervalIntegrable_comp_robinSolution (α := α) hf hφ_conv
  have hFH_int :=
    intervalIntegrable_comp_robinSolution (α := α) (IntegrableOn.robinPolarize hf b) hφ_conv
  have hm_uIcc : m ∈ uIcc (-π) π := by
    rw [uIcc_of_le hpi_le]; exact ⟨hm_ge, hm_le_b.trans hb.2.le⟩
  have hF_pm := hF_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hm_uIcc)
  have hF_mp := hF_int.mono_set (uIcc_subset_uIcc hm_uIcc right_mem_uIcc)
  have hFH_pm := hFH_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hm_uIcc)
  have hFH_mp := hFH_int.mono_set (uIcc_subset_uIcc hm_uIcc right_mem_uIcc)
  have hpart1 := integral_comp_robinSolution_tail_le_of_pos hα hb hf hf_nn hφ_conv hφ_mono
  have hpart2 :
      (∫ x in (-π)..m, φ (robinSolution α f x)) ≤
        ∫ x in (-π)..m, φ (robinSolution α (robinPolarize b f) x) :=
    intervalIntegral.integral_mono_on hm_ge hF_pm hFH_pm fun x hx ↦
      comp_robinSolution_polarize_le_of_pos hα hb hf hf_nn hφ_mono
        ⟨hx.1, hx.2.trans hm_le_b⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le,
    ← intervalIntegral.integral_add_adjacent_intervals hF_pm hF_mp,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le,
    ← intervalIntegral.integral_add_adjacent_intervals hFH_pm hFH_mp]
  exact add_le_add hpart2 hpart1

private lemma integral_comp_robinSolution_comp_neg_symm (α : ℝ) (f φ : ℝ → ℝ) :
    (∫ x in Icc (-π) π, φ (robinSolution α (fun y ↦ f (-y)) x)) =
      ∫ x in Icc (-π) π, φ (robinSolution α f x) := by
  have hpi_le : -π ≤ π := by linarith [Real.pi_pos]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le]
  have hcongr : (∫ x in (-π)..π, φ (robinSolution α (fun y ↦ f (-y)) x)) =
      ∫ x in (-π)..π, φ (robinSolution α f (-x)) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      have h := robinSolution_neg_symm α f (-x)
      rw [neg_neg] at h
      exact congrArg φ h
  have hneg := intervalIntegral.integral_comp_neg
    (fun x ↦ φ (robinSolution α f x)) (a := -π) (b := π)
  simp only [neg_neg] at hneg
  rw [hcongr, hneg, intervalIntegral.integral_of_le hpi_le, integral_Icc_eq_integral_Ioc]

private lemma integral_comp_robinSolution_polarize_comp_neg_symm (α b : ℝ) (f φ : ℝ → ℝ) :
    (∫ x in Icc (-π) π, φ (robinSolution α (robinPolarize (-b) (fun y ↦ f (-y))) x)) =
      ∫ x in Icc (-π) π, φ (robinSolution α (robinPolarize b f) x) := by
  have hpi_le : -π ≤ π := by linarith [Real.pi_pos]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le]
  have hcongr : (∫ x in (-π)..π, φ (robinSolution α (robinPolarize (-b) (fun y ↦ f (-y))) x)) =
      ∫ x in (-π)..π, φ (robinSolution α (robinPolarize b f) (-x)) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      have h := robinSolution_robinPolarize_neg_symm α b f (-x)
      rw [neg_neg] at h
      exact congrArg φ h
  have hneg := intervalIntegral.integral_comp_neg
    (fun x ↦ φ (robinSolution α (robinPolarize b f) x)) (a := -π) (b := π)
  simp only [neg_neg] at hneg
  rw [hcongr, hneg, intervalIntegral.integral_of_le hpi_le, integral_Icc_eq_integral_Ioc]

/-- **Polarization and convex integral means:** for `α > 0`, a.e.-nonnegative `f ∈ L¹[-π, π]`,
nonzero `b ∈ (-π, 0) ∪ (0, π)`, and convex increasing `φ : ℝ → ℝ`,
`∫_{[-π, π]} φ(u_f) ≤ ∫_{[-π, π]} φ(u_{f_H})`. -/
theorem integral_comp_robinSolution_le_polarize {α b : ℝ} {f φ : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0 ∪ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_mono : Monotone φ) :
    ∫ x in Icc (-π) π, φ (robinSolution α f x) ≤
      ∫ x in Icc (-π) π, φ (robinSolution α (robinPolarize b f) x) := by
  rcases hb with hb_neg | hb_pos
  · have hb' : -b ∈ Ioo 0 π := ⟨by linarith [hb_neg.2], by linarith [hb_neg.1]⟩
    have h := integral_comp_robinSolution_le_polarize_of_pos hα hb'
      (integrableOn_comp_neg_Icc_pi hf) (nonneg_ae_comp_neg_Icc_pi hf_nn) hφ_conv hφ_mono
    rwa [integral_comp_robinSolution_comp_neg_symm,
      integral_comp_robinSolution_polarize_comp_neg_symm] at h
  · exact integral_comp_robinSolution_le_polarize_of_pos hα hb_pos hf hf_nn hφ_conv hφ_mono

private lemma integral_comp_robinSolution_lt_polarize_of_pos {α b : ℝ} {f φ : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_smono : StrictMono φ)
    (hne : ¬ f =ᵐ[volume.restrict (Icc (-π) π)] robinPolarize b f) :
    ∫ x in Icc (-π) π, φ (robinSolution α f x) <
      ∫ x in Icc (-π) π, φ (robinSolution α (robinPolarize b f) x) := by
  have hpi_le : -π ≤ π := by linarith [Real.pi_pos]
  let m : ℝ := 2 * b - π
  have hm_gt : -π < m := by dsimp only [m]; linarith [hb.1]
  have hm_le_b : m ≤ b := by dsimp only [m]; linarith [hb.2]
  have hF_int := intervalIntegrable_comp_robinSolution (α := α) hf hφ_conv
  have hFH_int :=
    intervalIntegrable_comp_robinSolution (α := α) (IntegrableOn.robinPolarize hf b) hφ_conv
  have hm_uIcc : m ∈ uIcc (-π) π := by
    rw [uIcc_of_le hpi_le]; exact ⟨hm_gt.le, hm_le_b.trans hb.2.le⟩
  have hF_pm := hF_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hm_uIcc)
  have hF_mp := hF_int.mono_set (uIcc_subset_uIcc hm_uIcc right_mem_uIcc)
  have hFH_pm := hFH_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hm_uIcc)
  have hFH_mp := hFH_int.mono_set (uIcc_subset_uIcc hm_uIcc right_mem_uIcc)
  have hpart1 :=
    integral_comp_robinSolution_tail_le_of_pos hα hb hf hf_nn hφ_conv hφ_smono.monotone
  have h13 : (∃ x ∈ Icc (-π) b,
      φ (robinSolution α f x) = φ (robinSolution α (robinPolarize b f) x)) ↔
      f =ᵐ[volume.restrict (Icc (-π) π)] robinPolarize b f :=
    (comp_robinSolution_polarize_eq_tfae_of_pos hα hb hf hf_nn hφ_smono).out 1 3
  have hstrict_pt : ∀ x ∈ Icc (-π) m,
      0 < φ (robinSolution α (robinPolarize b f) x) - φ (robinSolution α f x) := fun x hx ↦ by
    have hx_b : x ∈ Icc (-π) b := ⟨hx.1, hx.2.trans hm_le_b⟩
    have hle := comp_robinSolution_polarize_le_of_pos hα hb hf hf_nn hφ_smono.monotone hx_b
    have hne_pt : φ (robinSolution α f x) ≠ φ (robinSolution α (robinPolarize b f) x) := fun heq ↦
      hne (h13.mp ⟨x, hx_b, heq⟩)
    exact sub_pos.mpr (lt_of_le_of_ne hle hne_pt)
  have hdiff_pos : 0 < ∫ x in Icc (-π) m,
      (φ (robinSolution α (robinPolarize b f) x) - φ (robinSolution α f x)) := by
    have hint_diff : IntegrableOn
        (fun x ↦ φ (robinSolution α (robinPolarize b f) x) - φ (robinSolution α f x))
        (Icc (-π) m) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hm_gt.le).mp (hFH_pm.sub hF_pm)
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ (hstrict_pt x hx).le) hint_diff]
    have hvol_eq : volume (Function.support
        (fun x ↦ φ (robinSolution α (robinPolarize b f) x) - φ (robinSolution α f x)) ∩
        Icc (-π) m) = volume (Icc (-π) m) := by
      congr 1; ext x; exact ⟨fun h ↦ h.2, fun hx ↦ ⟨(hstrict_pt x hx).ne', hx⟩⟩
    rw [hvol_eq, Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hm_gt)
  have hpart2 :
      (∫ x in (-π)..m, φ (robinSolution α f x)) <
        ∫ x in (-π)..m, φ (robinSolution α (robinPolarize b f) x) := by
    have hsub : 0 < (∫ x in Icc (-π) m, φ (robinSolution α (robinPolarize b f) x)) -
        ∫ x in Icc (-π) m, φ (robinSolution α f x) := by
      rwa [← integral_sub
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hm_gt.le).mp hFH_pm)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hm_gt.le).mp hF_pm)]
    rw [intervalIntegral.integral_of_le hm_gt.le, intervalIntegral.integral_of_le hm_gt.le,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le,
    ← intervalIntegral.integral_add_adjacent_intervals hF_pm hF_mp,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le,
    ← intervalIntegral.integral_add_adjacent_intervals hFH_pm hFH_mp]
  exact add_lt_add_of_lt_of_le hpart2 hpart1

/-- **Equality characterization for polarization convex integral means:** when `φ` is convex and
strictly increasing on `ℝ`, `∫_{[-π, π]} φ(u_f) = ∫_{[-π, π]} φ(u_{f_H})` iff `f = f_H` a.e. on
`[-π, π]`. -/
theorem integral_comp_robinSolution_eq_polarize_iff {α b : ℝ} {f φ : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0 ∪ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_smono : StrictMono φ) :
    (∫ x in Icc (-π) π, φ (robinSolution α f x) =
      ∫ x in Icc (-π) π, φ (robinSolution α (robinPolarize b f) x)) ↔
      f =ᵐ[volume.restrict (Icc (-π) π)] robinPolarize b f := by
  refine ⟨fun heq ↦ by_contra fun hne ↦ ?_, fun hae ↦ ?_⟩
  · rcases hb with hb_neg | hb_pos
    · have hb' : -b ∈ Ioo 0 π := ⟨by linarith [hb_neg.2], by linarith [hb_neg.1]⟩
      have hne' : ¬ (fun y ↦ f (-y)) =ᵐ[volume.restrict (Icc (-π) π)]
          robinPolarize (-b) (fun y ↦ f (-y)) := fun hae' ↦
        hne (comp_neg_ae_eq_robinPolarize_iff.mp hae')
      have hlt := integral_comp_robinSolution_lt_polarize_of_pos hα hb'
        (integrableOn_comp_neg_Icc_pi hf) (nonneg_ae_comp_neg_Icc_pi hf_nn) hφ_conv hφ_smono hne'
      rw [integral_comp_robinSolution_comp_neg_symm,
        integral_comp_robinSolution_polarize_comp_neg_symm] at hlt
      exact hlt.ne heq
    · exact (integral_comp_robinSolution_lt_polarize_of_pos hα hb_pos hf hf_nn hφ_conv
        hφ_smono hne).ne heq
  · refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [robinSolution_congr_ae hae]

/-- Strong-solution predicate formulation of the convex integral-mean polarization inequality
for arbitrary `u, u_H` solving the Robin problem for `f` and `f_H`. -/
theorem isRobinSolution_integral_comp_le_polarize {α b : ℝ} {f u uH φ : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0 ∪ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hu : IsRobinSolution α f u)
    (huH : IsRobinSolution α (robinPolarize b f) uH) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_mono : Monotone φ) :
    ∫ x in Icc (-π) π, φ (u x) ≤ ∫ x in Icc (-π) π, φ (uH x) := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun x hx ↦
      congrArg φ (hu.eqOn_robinSolution hα hf hx)),
    setIntegral_congr_fun measurableSet_Icc (fun x hx ↦
      congrArg φ (huH.eqOn_robinSolution hα (IntegrableOn.robinPolarize hf b) hx))]
  exact integral_comp_robinSolution_le_polarize hα hb hf hf_nn hφ_conv hφ_mono

/-- Strong-solution predicate formulation of the strict-monotonicity equality characterization
under polarization for arbitrary `u, u_H` solving the Robin problem for `f` and `f_H`. -/
theorem isRobinSolution_integral_comp_eq_polarize_iff {α b : ℝ} {f u uH φ : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0 ∪ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hu : IsRobinSolution α f u)
    (huH : IsRobinSolution α (robinPolarize b f) uH) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_smono : StrictMono φ) :
    (∫ x in Icc (-π) π, φ (u x) = ∫ x in Icc (-π) π, φ (uH x)) ↔
      f =ᵐ[volume.restrict (Icc (-π) π)] robinPolarize b f := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun x hx ↦
      congrArg φ (hu.eqOn_robinSolution hα hf hx)),
    setIntegral_congr_fun measurableSet_Icc (fun x hx ↦
      congrArg φ (huH.eqOn_robinSolution hα (IntegrableOn.robinPolarize hf b) hx))]
  exact integral_comp_robinSolution_eq_polarize_iff hα hb hf hf_nn hφ_conv hφ_smono

private lemma convexOn_max_zero_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ (max t 0) ^ p) := by
  have hcr := convexOn_rpow hp
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hmax : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 := max_le
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left x 0) ha)
      (mul_le_mul_of_nonneg_left (le_max_left y 0) hb))
    (add_nonneg (mul_nonneg ha (le_max_right x 0)) (mul_nonneg hb (le_max_right y 0)))
  have h1 : (max (a * x + b * y) 0) ^ p ≤ (a * max x 0 + b * max y 0) ^ p :=
    Real.rpow_le_rpow (le_max_right _ _) hmax hp0
  have h2 := hcr.2 (le_max_right x 0) (le_max_right y 0) ha hb hab
  simp only [smul_eq_mul] at h2
  exact h1.trans h2

/-- Express `eLpNorm (robinSolution α f) p` (`1 ≤ p < ∞`) in terms of the convex integral mean
of `t ↦ (max t 0) ^ p.toReal`. -/
theorem eLpNorm_robinSolution_eq_ofReal_integral_max_rpow {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) :
    eLpNorm (robinSolution α f) p (volume.restrict (Icc (-π) π)) =
      (ENNReal.ofReal (∫ x in Icc (-π) π, (max (robinSolution α f x) 0) ^ p.toReal)) ^
        (1 / p.toReal) := by
  let S := Icc (-π) π
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  have hu_meas : AEStronglyMeasurable (robinSolution α f) (volume.restrict S) :=
    (continuousOn_robinSolution hf).aestronglyMeasurable measurableSet_Icc
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_top hu_meas]
  have hae : (fun x ↦ ‖robinSolution α f x‖ₑ ^ p.toReal) =ᵐ[volume.restrict S]
      fun x ↦ ENNReal.ofReal ((max (robinSolution α f x) 0) ^ p.toReal) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hnn : 0 ≤ robinSolution α f x := robinSolution_nonneg hα hf_nn hx
    rw [Real.eNorm_eq_ofReal hnn, max_eq_left hnn,
      ENNReal.ofReal_rpow_of_nonneg hnn (zero_le_one.trans hp_real)]
  rw [lintegral_congr_ae hae]
  have hint : IntegrableOn (fun x ↦ (max (robinSolution α f x) 0) ^ p.toReal) S volume :=
    integrableOn_comp_robinSolution hf (convexOn_max_zero_rpow hp_real)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (le_max_right _ _) _)]

/-- **$L^p$ norm inequality under polarization (`1 ≤ p ≤ ∞`):**
`‖u_f‖_{L^p[-π, π]} ≤ ‖u_{f_H}‖_{L^p[-π, π]}`. -/
theorem eLpNorm_robinSolution_le_polarize {α b : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0 ∪ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (robinSolution α f) p (volume.restrict (Icc (-π) π)) ≤
      eLpNorm (robinSolution α (robinPolarize b f)) p (volume.restrict (Icc (-π) π)) := by
  let S := Icc (-π) π
  have h0 : (0 : ℝ) ∈ S := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have hfH := IntegrableOn.robinPolarize hf b
  have hfH_nn : 0 ≤ᵐ[volume.restrict S] robinPolarize b f :=
    ae_restrict_of_ae (robinPolarize_nonneg_ae b hf_nn)
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [eLpNorm_top_robinSolution_eq_ofReal_sSup hα hf hf_nn,
      eLpNorm_top_robinSolution_eq_ofReal_sSup hα hfH hfH_nn]
    refine ENNReal.ofReal_le_ofReal (csSup_le (Set.Nonempty.image _ ⟨0, h0⟩) ?_)
    rintro _ ⟨x, hx, rfl⟩
    have hbdd : BddAbove (robinSolution α (robinPolarize b f) '' S) :=
      isCompact_Icc.bddAbove_image (continuousOn_robinSolution hfH)
    rcases hb with hb_neg | hb_pos
    · rcases le_or_gt b x with hbx | hxb
      · exact (robinSolution_le_robinSolution_polarize_of_neg hα hb_neg hf hf_nn
          ⟨hbx, hx.2⟩).trans (le_csSup hbdd ⟨x, hx, rfl⟩)
      · have hx' : 2 * b - x ∈ S := ⟨by linarith [hb_neg.1, hxb], by linarith [hb_neg.2, hx.1]⟩
        exact (robinSolution_le_robinSolution_polarize_reflect hα (Or.inl hb_neg) hf hf_nn
          (by rw [polarInterval_of_neg hb_neg.2]; exact ⟨hx.1, hxb.le⟩)).trans
          (le_csSup hbdd ⟨2 * b - x, hx', rfl⟩)
    · rcases le_or_gt x b with hxb | hbx
      · exact (robinSolution_le_robinSolution_polarize_of_pos hα hb_pos hf hf_nn
          ⟨hx.1, hxb⟩).trans (le_csSup hbdd ⟨x, hx, rfl⟩)
      · have hx' : 2 * b - x ∈ S := ⟨by linarith [hb_pos.1, hx.2], by linarith [hb_pos.2, hbx]⟩
        exact (robinSolution_le_robinSolution_polarize_reflect hα (Or.inr hb_pos) hf hf_nn
          (by rw [polarInterval_of_pos hb_pos.1]; exact ⟨hbx.le, hx.2⟩)).trans
          (le_csSup hbdd ⟨2 * b - x, hx', rfl⟩)
  · have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
    have hmono : Monotone (fun t : ℝ ↦ (max t 0) ^ p.toReal) := fun _ _ hxy ↦
      Real.rpow_le_rpow (le_max_right _ _) (max_le_max hxy le_rfl) (zero_le_one.trans hp_real)
    rw [eLpNorm_robinSolution_eq_ofReal_integral_max_rpow hα hf hf_nn hp hp_top,
      eLpNorm_robinSolution_eq_ofReal_integral_max_rpow hα hfH hfH_nn hp hp_top]
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by positivity)
    exact integral_comp_robinSolution_le_polarize hα hb hf hf_nn
      (convexOn_max_zero_rpow hp_real) hmono

/-- Strong-solution predicate formulation of the $L^p$ polarization inequality
(`‖u‖_{L^p[-π, π]} ≤ ‖u_H‖_{L^p[-π, π]}`) for arbitrary `u, u_H` solving the Robin problem for `f`
and `f_H`. -/
theorem isRobinSolution_eLpNorm_le_polarize {α b : ℝ} {f u uH : ℝ → ℝ} (hα : 0 < α)
    (hb : b ∈ Ioo (-π) 0 ∪ Ioo 0 π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hu : IsRobinSolution α f u)
    (huH : IsRobinSolution α (robinPolarize b f) uH) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm u p (volume.restrict (Icc (-π) π)) ≤
      eLpNorm uH p (volume.restrict (Icc (-π) π)) := by
  have heq1 : eLpNorm u p (volume.restrict (Icc (-π) π)) =
      eLpNorm (robinSolution α f) p (volume.restrict (Icc (-π) π)) :=
    eLpNorm_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦
      hu.eqOn_robinSolution hα hf hx)
  have heq2 : eLpNorm uH p (volume.restrict (Icc (-π) π)) =
      eLpNorm (robinSolution α (robinPolarize b f)) p (volume.restrict (Icc (-π) π)) :=
    eLpNorm_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦
      huH.eqOn_robinSolution hα (IntegrableOn.robinPolarize hf b) hx)
  rw [heq1, heq2]
  exact eLpNorm_robinSolution_le_polarize hα hb hf hf_nn hp

end Papers.arxiv_2312_12535

end
