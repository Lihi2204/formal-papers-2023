module

/- Source paper attribution (adapted work):
   Adapted from: Lukas Schoug, "Scaling properties of a random Yule tree embedded in R^D",
   arXiv:2312.05182, https://arxiv.org/abs/2312.05182. Copyright (c) 2023 Lukas Schoug,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import PaperLib.MeasureTheory.Geometric.CurveFragment
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import TauCeti.Probability.Independence.InfinitePi

/-!
# Random Yule Tree in Euclidean Space: Probability Space and Geometric Realization

This module formalizes the canonical Ulam–Harris probability space and piecewise-linear Euclidean
realization of the continuous-time random Yule tree
$\mathcal{T}_\lambda^x(t) \subseteq \mathbb{R}^D$ (`arXiv:2312.05182`, Section 2), together with
its branching-point set $\mathcal{S}_\lambda(t)$ and Borel-measurable compact hyperspace lift
$\overline{\mathcal{T}_\lambda^x(t)}$ in
`TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin D))`.

## Main declarations

- `Papers.arxiv_2312_05182.expWaitingMeasure`, `Papers.arxiv_2312_05182.YuleSampleSpace`,
  `Papers.arxiv_2312_05182.yuleMeasure`, `Papers.arxiv_2312_05182.yuleShift`:
  waiting-time law on `ℝ≥0∞`, canonical Ulam–Harris sample space on `List Bool`, infinite product
  probability measure, subtree shifts, root-children disintegration, and prefix-free antichain
  independence.
- `Papers.arxiv_2312_05182.strictPrefixes`, `Papers.arxiv_2312_05182.yuleBirthTime`,
  `Papers.arxiv_2312_05182.yuleSplitTime`, `Papers.arxiv_2312_05182.yuleBirthPos`,
  `Papers.arxiv_2312_05182.yuleSegLen`, `Papers.arxiv_2312_05182.yuleNodeSeg`,
  `Papers.arxiv_2312_05182.yuleTreeSet`, `Papers.arxiv_2312_05182.yuleTree`,
  `Papers.arxiv_2312_05182.yuleBranchingPoints`, `Papers.arxiv_2312_05182.mapYuleIsometry`:
  piecewise-linear Euclidean Yule tree, branching points, monotonicity, translation covariance,
  closed-ball confinement, path-connectedness, orthogonal equivariance, and root-split recursion.
- `Papers.arxiv_2312_05182.yuleTreeCompact`,
`Papers.arxiv_2312_05182.measurable_yuleTreeCompact`,
  `Papers.arxiv_2312_05182.measurable_infDist_yuleTreeSet`:
  compact hyperspace lift in `TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin D))`,
  identification with `yuleTreeSet` on finite-birth realizations, and Borel measurability of
  `yuleTreeCompact` and `ω ↦ Metric.infDist y (yuleTreeSet x t ω)`.

## Source correspondence

- `random_tree_mprf_revised.tex` (`arXiv:2312.05182`):
  - Section 2 (lines 172–199): `Papers.arxiv_2312_05182.expWaitingMeasure`,
    `Papers.arxiv_2312_05182.YuleSampleSpace`, `Papers.arxiv_2312_05182.yuleMeasure`,
    `Papers.arxiv_2312_05182.yuleTreeSet`, `Papers.arxiv_2312_05182.yuleTree`,
    `Papers.arxiv_2312_05182.yuleBranchingPoints`, `Papers.arxiv_2312_05182.yuleTreeCompact`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2312_05182

/-! ### 1. Waiting-time law, canonical Ulam–Harris sample space, and subtree shifts -/

section SampleSpace

/-- Waiting-time law on `ℝ≥0∞` with rate `lam`: `(expMeasure lam).map ENNReal.ofReal` when
`0 < lam`, and `Measure.dirac ⊤` when `lam ≤ 0`. -/
@[expose] def expWaitingMeasure (lam : ℝ) : Measure ℝ≥0∞ :=
  if 0 < lam then (expMeasure lam).map ENNReal.ofReal else Measure.dirac ⊤

theorem expWaitingMeasure_def (lam : ℝ) : expWaitingMeasure lam =
    if 0 < lam then (expMeasure lam).map ENNReal.ofReal else Measure.dirac ⊤ := rfl

@[simp, grind =] theorem expWaitingMeasure_of_pos {lam : ℝ} (hlam : 0 < lam) :
    expWaitingMeasure lam = (expMeasure lam).map ENNReal.ofReal := ite_eq_left hlam

@[simp, grind =] theorem expWaitingMeasure_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) :
    expWaitingMeasure lam = Measure.dirac ⊤ := ite_eq_right (not_lt.mpr hlam)

/-- `expWaitingMeasure lam` is a probability measure for every `lam : ℝ`. -/
instance instIsProbabilityMeasureExpWaitingMeasure (lam : ℝ) :
    IsProbabilityMeasure (expWaitingMeasure lam) := by
  rw [expWaitingMeasure_def]; split_ifs with hlam
  · have := isProbabilityMeasure_expMeasure hlam; infer_instance
  · infer_instance

private lemma expMeasure_Iic_eq {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    expMeasure lam (Iic s) = ENNReal.ofReal (if 0 ≤ s then 1 - Real.exp (-(lam * s)) else 0) := by
  change volume.withDensity (exponentialPDF lam) (Iic s) = _
  rw [withDensity_apply _ measurableSet_Iic, lintegral_exponentialPDF_eq_antiDeriv hlam s]

private lemma expMeasure_Iio_zero_eq_zero {lam : ℝ} (hlam : 0 < lam) :
    expMeasure lam (Iio 0) = 0 :=
  measure_mono_null Iio_subset_Iic_self (by simpa using expMeasure_Iic_eq hlam 0)

@[simp, grind =] theorem expWaitingMeasure_singleton_zero (lam : ℝ) :
    expWaitingMeasure lam {0} = 0 := by
  by_cases hlam : 0 < lam
  · rw [expWaitingMeasure_of_pos hlam,
      Measure.map_apply ENNReal.measurable_ofReal (measurableSet_singleton 0)]
    have hpre : ENNReal.ofReal ⁻¹' {(0 : ℝ≥0∞)} = Iic (0 : ℝ) := by ext x; simp
    rw [hpre, expMeasure_Iic_eq hlam 0]; simp
  · rw [expWaitingMeasure_of_nonpos (not_lt.mp hlam)]; simp

/-- Survival probability of `expWaitingMeasure lam` past `ENNReal.ofReal s` (`0 ≤ lam`, `0 ≤ s`). -/
theorem expWaitingMeasure_Ioi_ofReal {lam s : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s) :
    expWaitingMeasure lam (Ioi (ENNReal.ofReal s)) = ENNReal.ofReal (Real.exp (-lam * s)) := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp [ENNReal.ofReal_lt_top]
  · have := isProbabilityMeasure_expMeasure hpos
    rw [expWaitingMeasure_of_pos hpos,
      Measure.map_apply ENNReal.measurable_ofReal measurableSet_Ioi]
    have hpre : ENNReal.ofReal ⁻¹' Ioi (ENNReal.ofReal s) = Ioi s := by
      ext x; simp [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs]
    rw [hpre, ← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, expMeasure_Iic_eq hpos s,
      ite_eq_left hs]
    have hexp : Real.exp (-(lam * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hpos.le hs))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hexp)]; ring_nf

/-- Cumulative probability of `expWaitingMeasure lam` on `Iic (ENNReal.ofReal s)`. -/
theorem expWaitingMeasure_Iic_ofReal {lam s : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s) :
    expWaitingMeasure lam (Iic (ENNReal.ofReal s)) = ENNReal.ofReal (1 - Real.exp (-lam * s)) := by
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, expWaitingMeasure_Ioi_ofReal hlam hs,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]

/-- For positive rate `0 < lam`, `expWaitingMeasure lam` assigns mass zero to `{⊤}`. -/
@[grind =] theorem expWaitingMeasure_singleton_top {lam : ℝ} (hlam : 0 < lam) :
    expWaitingMeasure lam {⊤} = 0 := by
  rw [expWaitingMeasure_of_pos hlam,
    Measure.map_apply ENNReal.measurable_ofReal (measurableSet_singleton ⊤)]
  have hpre : ENNReal.ofReal ⁻¹' {(⊤ : ℝ≥0∞)} = ∅ := by ext x; simp
  simp [hpre]

/-- Pushing `expWaitingMeasure lam` (`0 < lam`) forward by `ENNReal.toReal` recovers
`expMeasure lam`. -/
@[grind =] theorem expWaitingMeasure_map_toReal {lam : ℝ} (hlam : 0 < lam) :
    (expWaitingMeasure lam).map ENNReal.toReal = expMeasure lam := by
  rw [expWaitingMeasure_of_pos hlam,
    Measure.map_map ENNReal.measurable_toReal ENNReal.measurable_ofReal]
  have hae : (ENNReal.toReal ∘ ENNReal.ofReal) =ᵐ[expMeasure lam] id := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (expMeasure_Iio_zero_eq_zero hlam)
    simp only [Set.mem_ofPred_eq, Function.comp_apply, id_eq, mem_Iio] at hx ⊢
    by_contra! hx0; exact hx (ENNReal.toReal_ofReal hx0)
  rw [Measure.map_congr hae, Measure.map_id]

private lemma expMeasure_map_div {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    (expMeasure lam).map (· / s) = expMeasure (lam * s) := by
  have := isProbabilityMeasure_expMeasure hlam
  have := isProbabilityMeasure_expMeasure (mul_pos hlam hs)
  have hmeas : Measurable (· / s : ℝ → ℝ) := measurable_id.div_const s
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply hmeas measurableSet_Iic]
  have hpre : (· / s) ⁻¹' Iic x = Iic (x * s) := by ext y; simp [div_le_iff₀ hs]
  rw [hpre, expMeasure_Iic_eq hlam (x * s), expMeasure_Iic_eq (mul_pos hlam hs) x]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left ((mul_nonneg_iff_of_pos_right hs).mpr hx), ite_eq_left hx]; ring_nf
  · rw [ite_eq_right (mt (mul_nonneg_iff_of_pos_right hs).mp hx), ite_eq_right hx]

/-- Dividing an `expWaitingMeasure lam` variable by `ENNReal.ofReal s` (`0 < s`, `0 ≤ lam`)
multiplies the splitting rate by `s`. -/
theorem expWaitingMeasure_map_div_ofReal {lam s : ℝ} (hlam : 0 ≤ lam) (hs : 0 < s) :
    (expWaitingMeasure lam).map (· / ENNReal.ofReal s) = expWaitingMeasure (lam * s) := by
  have hmeas_div : Measurable (· / ENNReal.ofReal s : ℝ≥0∞ → ℝ≥0∞) := by fun_prop
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · rw [zero_mul, expWaitingMeasure_of_nonpos le_rfl, Measure.map_dirac' hmeas_div ⊤,
      ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
  · rw [expWaitingMeasure_of_pos hpos, expWaitingMeasure_of_pos (mul_pos hpos hs),
      Measure.map_map hmeas_div ENNReal.measurable_ofReal]
    have hcomp : ((· / ENNReal.ofReal s) ∘ ENNReal.ofReal) =
        (ENNReal.ofReal ∘ (fun x : ℝ ↦ x / s)) := by
      ext x; simp [Function.comp_apply, ENNReal.ofReal_div_of_pos hs]
    have hmeas_d : Measurable (fun x : ℝ ↦ x / s) := measurable_id.div_const s
    rw [hcomp, ← Measure.map_map ENNReal.measurable_ofReal hmeas_d]
    exact congrArg (Measure.map ENNReal.ofReal) (expMeasure_map_div hpos hs)

/-- Integrating over `Iic (ENNReal.ofReal t)` under `expWaitingMeasure lam` (`0 ≤ lam`, `0 ≤ t`). -/
theorem setIntegral_Iic_expWaitingMeasure {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) :
    ∫ τ in Iic (ENNReal.ofReal t), φ τ.toReal ∂(expWaitingMeasure lam) =
      ∫ s in (0 : ℝ)..t, lam * Real.exp (-lam * s) * φ s := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp only [expWaitingMeasure_of_nonpos le_rfl, zero_mul, intervalIntegral.integral_zero]
    rw [Measure.restrict_eq_zero.mpr (by simp), integral_zero_measure]
  · have hpre : ENNReal.ofReal ⁻¹' Iic (ENNReal.ofReal t) = Iic t := by
      ext s; simp only [mem_preimage, mem_Iic]
      refine ⟨fun h ↦ ?_, ENNReal.ofReal_le_ofReal⟩
      by_cases hs0 : 0 ≤ s; exacts [(ENNReal.ofReal_le_ofReal_iff ht).mp h, by linarith]
    have heq : (expWaitingMeasure lam).restrict (Iic (ENNReal.ofReal t)) =
        ((expMeasure lam).restrict (Iic t)).map ENNReal.ofReal := by
      rw [expWaitingMeasure_of_pos hpos,
        Measure.restrict_map ENNReal.measurable_ofReal measurableSet_Iic, hpre]
    rw [heq, integral_map (f := fun τ : ℝ≥0∞ ↦ φ τ.toReal) ENNReal.measurable_ofReal.aemeasurable
      (hφ_meas.comp ENNReal.measurable_toReal).aestronglyMeasurable]
    change ∫ s in Iic t, φ (ENNReal.ofReal s).toReal ∂(volume.withDensity (exponentialPDF lam)) = _
    have hpdf : Measurable (exponentialPDF lam) :=
      ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal lam)
    have htop : ∀ᵐ s ∂(volume.restrict (Iic t)), exponentialPDF lam s < ⊤ :=
      ae_of_all _ fun s ↦ by simp [exponentialPDF]
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      hpdf.aemeasurable htop _ measurableSet_Iic]
    have hdiff : ∀ᵐ s ∂volume, s ∈ Iic t →
        (exponentialPDF lam s).toReal • φ (ENNReal.ofReal s).toReal =
          (Ioc 0 t).indicator (fun r ↦ lam * Real.exp (-lam * r) * φ r) s := by
      have h0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [h0] with s hs0 (hst : s ≤ t)
      by_cases hs_pos : 0 < s
      · have hmem : s ∈ Ioc 0 t := ⟨hs_pos, hst⟩
        rw [indicator_of_mem hmem, exponentialPDF_of_nonneg hs_pos.le,
          ENNReal.toReal_ofReal (mul_nonneg hpos.le (Real.exp_nonneg _)),
          ENNReal.toReal_ofReal hs_pos.le, smul_eq_mul, neg_mul]
      · have hs_lt : s < 0 := lt_of_le_of_ne (not_lt.mp hs_pos) hs0
        have hnot : s ∉ Ioc 0 t := fun hmem ↦ not_lt.mpr hs_lt.le hmem.1
        rw [indicator_of_notMem hnot, exponentialPDF_of_neg hs_lt]; simp
    rw [setIntegral_congr_ae measurableSet_Iic hdiff, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Iic, min_eq_left le_rfl,
      intervalIntegral.integral_of_le ht]

/-- Canonical Ulam–Harris sample space for the Euclidean Yule tree in `ℝ^D`. -/
abbrev YuleSampleSpace (D : ℕ) : Type :=
  List Bool → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1

/-- Product probability law on `YuleSampleSpace D` with splitting rate `lam`. -/
@[expose] def yuleMeasure (D : ℕ) (lam : ℝ) : Measure (YuleSampleSpace D) :=
  Measure.infinitePi (fun _ : List Bool ↦ (expWaitingMeasure lam).prod
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))))

theorem yuleMeasure_def (D : ℕ) (lam : ℝ) : yuleMeasure D lam =
    Measure.infinitePi (fun _ : List Bool ↦ (expWaitingMeasure lam).prod
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))) := rfl

/-- For `[NeZero D]` and `lam : ℝ`, `yuleMeasure D lam` is a probability measure. -/
instance instIsProbabilityMeasureYuleMeasure (D : ℕ) [NeZero D] (lam : ℝ) :
    IsProbabilityMeasure (yuleMeasure D lam) := by
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp (NeZero.pos D)
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) := inferInstance
  rw [yuleMeasure_def]; infer_instance

/-- Coordinate evaluation `ω ↦ ω u` preserves `yuleMeasure D lam`. -/
theorem measurePreserving_eval_yuleMeasure (D : ℕ) [NeZero D] (lam : ℝ) (u : List Bool) :
    MeasurePreserving (fun ω : YuleSampleSpace D ↦ ω u) (yuleMeasure D lam)
      ((expWaitingMeasure lam).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))) := by
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp (NeZero.pos D)
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) := inferInstance
  exact measurePreserving_eval_infinitePi _ u

/-- Waiting-time projection `ω ↦ (ω u).1` has law `expWaitingMeasure lam`. -/
theorem measurePreserving_fst_eval_yuleMeasure (D : ℕ) [NeZero D] (lam : ℝ) (u : List Bool) :
    MeasurePreserving (fun ω : YuleSampleSpace D ↦ (ω u).1) (yuleMeasure D lam)
      (expWaitingMeasure lam) := by
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp (NeZero.pos D)
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) := inferInstance
  exact MeasureTheory.measurePreserving_fst.comp (measurePreserving_eval_yuleMeasure D lam u)

/-- Subtree shift on `YuleSampleSpace D` rooted at `u : List Bool`. -/
@[expose] def yuleShift {D : ℕ} (u : List Bool) (ω : YuleSampleSpace D) : YuleSampleSpace D :=
  fun v ↦ ω (u ++ v)

theorem yuleShift_def {D : ℕ} (u : List Bool) (ω : YuleSampleSpace D) :
    yuleShift u ω = fun v ↦ ω (u ++ v) := rfl

@[simp, grind =] theorem yuleShift_apply {D : ℕ} (u v : List Bool) (ω : YuleSampleSpace D) :
    yuleShift u ω v = ω (u ++ v) := rfl

@[simp, grind =] theorem yuleShift_nil {D : ℕ} (ω : YuleSampleSpace D) : yuleShift [] ω = ω := rfl

@[simp, grind =] theorem yuleShift_yuleShift {D : ℕ} (u v : List Bool) (ω : YuleSampleSpace D) :
    yuleShift v (yuleShift u ω) = yuleShift (u ++ v) ω :=
  funext fun w ↦ by simp [yuleShift, List.append_assoc]

@[fun_prop] theorem measurable_yuleShift {D : ℕ} (u : List Bool) :
    Measurable (yuleShift (D := D) u) :=
  measurable_pi_iff.mpr fun v ↦ measurable_pi_apply (u ++ v)

/-- Subtree shift invariance of `yuleMeasure D lam`. -/
theorem measurePreserving_yuleShift (D : ℕ) [NeZero D] (lam : ℝ) (u : List Bool) :
    MeasurePreserving (yuleShift u) (yuleMeasure D lam) (yuleMeasure D lam) where
  measurable := measurable_yuleShift u
  map_eq := by
    have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp (NeZero.pos D)
    have : Nontrivial (EuclideanSpace ℝ (Fin D)) := inferInstance
    exact Measure.map_infinitePi_infinitePi_of_inj
      (f := fun v ↦ u ++ v) (fun _ _ h ↦ List.append_cancel_left h)

@[simp, grind =] theorem yuleMeasure_map_yuleShift (D : ℕ) [NeZero D] (lam : ℝ) (u : List Bool) :
    (yuleMeasure D lam).map (yuleShift u) = yuleMeasure D lam :=
  (measurePreserving_yuleShift D lam u).map_eq

/-- Joint law of `{w | ∀ u ∈ A, ¬ u <+: w}.domRestrict` and `(yuleShift u.1)_{u : A}` for any
prefix-free set `A : Set (List Bool)`. -/
theorem yuleMeasure_map_domRestrict_prod_antichain (D : ℕ) [NeZero D] (lam : ℝ)
    {A : Set (List Bool)} (hA : ∀ u ∈ A, ∀ v ∈ A, u <+: v → u = v) :
    (yuleMeasure D lam).map (fun ω ↦ ({w : List Bool | ∀ u ∈ A, ¬ u <+: w}.domRestrict ω,
        fun u : A ↦ yuleShift u.1 ω)) =
      ((yuleMeasure D lam).map {w : List Bool | ∀ u ∈ A, ¬ u <+: w}.domRestrict).prod
        (Measure.infinitePi fun _ : A ↦ yuleMeasure D lam) := by
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp (NeZero.pos D)
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) := inferInstance
  let S := {w : List Bool | ∀ u ∈ A, ¬ u <+: w}
  let g : A × List Bool → List Bool := fun p ↦ p.1.1 ++ p.2
  have hg : Function.Injective g := by
    rintro ⟨⟨u₁, hu₁⟩, v₁⟩ ⟨⟨u₂, hu₂⟩, v₂⟩ h; dsimp [g] at h
    have heq : u₁ = u₂ := by
      rcases List.append_eq_append_iff.mp h with ⟨w, rfl, _⟩ | ⟨w, rfl, _⟩
      · exact hA u₁ hu₁ (u₁ ++ w) hu₂ ⟨w, rfl⟩
      · exact (hA u₂ hu₂ (u₂ ++ w) hu₁ ⟨w, rfl⟩).symm
    subst heq; cases List.append_cancel_left h; rfl
  have hdisj : Disjoint (range (Subtype.val : S → List Bool)) (range g) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨w, hw⟩, rfl⟩ ⟨⟨⟨u, hu⟩, v⟩, rfl⟩; exact hw u hu ⟨v, rfl⟩
  let P0 := (expWaitingMeasure lam).prod
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : List Bool ↦ P0) hg hdisj
  let cur := MeasurableEquiv.curry A (List Bool)
    (ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
  have hcur := congrArg (fun ν ↦ ν.map (Prod.map id cur)) hpair
  rw [Measure.map_map (measurable_id.prodMap cur.measurable) (by fun_prop),
    ← Measure.map_prod_map _ _ measurable_id cur.measurable, Measure.map_id,
    Measure.infinitePi_map_curry (fun _ _ ↦ P0)] at hcur
  exact hcur

/-- Product law of subtree shifts across any prefix-free set `A : Set (List Bool)`. -/
theorem yuleMeasure_map_antichain (D : ℕ) [NeZero D] (lam : ℝ)
    {A : Set (List Bool)} (hA : ∀ u ∈ A, ∀ v ∈ A, u <+: v → u = v) :
    (yuleMeasure D lam).map (fun ω (u : A) ↦ yuleShift u.1 ω) =
      Measure.infinitePi (fun _ : A ↦ yuleMeasure D lam) := by
  have hm1 : Measurable (fun ω : YuleSampleSpace D ↦
      {w : List Bool | ∀ u ∈ A, ¬ u <+: w}.domRestrict ω) :=
    measurable_pi_iff.mpr fun w ↦ measurable_pi_apply w.1
  have hm2 : Measurable (fun (ω : YuleSampleSpace D) (u : A) ↦ yuleShift u.1 ω) :=
    measurable_pi_iff.mpr fun u ↦ measurable_yuleShift u.1
  have h := congrArg Measure.snd (yuleMeasure_map_domRestrict_prod_antichain D lam hA)
  rwa [Measure.snd_map_prodMk hm1 hm2, Measure.snd_prod] at h

/-- Mutual independence of subtree shifts across any finite prefix-free antichain `A`. -/
theorem iIndepFun_yuleShift_of_antichain (D : ℕ) [NeZero D] (lam : ℝ)
    {A : Finset (List Bool)} (hA : ∀ u ∈ A, ∀ v ∈ A, u <+: v → u = v) :
    iIndepFun (fun (u : A) (ω : YuleSampleSpace D) ↦ yuleShift u.1 ω) (yuleMeasure D lam) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun (u : A) (ω : YuleSampleSpace D) ↦
    yuleShift u.1 ω) (fun u ↦ measurable_yuleShift u.1)]
  have hrhs : (fun i : A ↦ (yuleMeasure D lam).map (fun ω ↦ yuleShift i.1 ω)) =
      fun _ : A ↦ yuleMeasure D lam := funext fun i ↦ yuleMeasure_map_yuleShift D lam i.1
  rw [hrhs]; exact yuleMeasure_map_antichain D lam (A := (A : Set (List Bool))) hA

/-- Independence of antichain subtree shifts from coordinates outside their subtrees. -/
theorem indepFun_domRestrict_yuleShift_of_antichain (D : ℕ) [NeZero D] (lam : ℝ)
    {A : Finset (List Bool)} (hA : ∀ u ∈ A, ∀ v ∈ A, u <+: v → u = v) :
    IndepFun (fun ω : YuleSampleSpace D ↦ {w : List Bool | ∀ u ∈ A, ¬ u <+: w}.domRestrict ω)
      (fun ω (u : A) ↦ yuleShift u.1 ω) (yuleMeasure D lam) := by
  have hm1 : Measurable (fun ω : YuleSampleSpace D ↦
      {w : List Bool | ∀ u ∈ A, ¬ u <+: w}.domRestrict ω) :=
    measurable_pi_iff.mpr fun w ↦ measurable_pi_apply w.1
  have hm2 : Measurable (fun (ω : YuleSampleSpace D) (u : A) ↦ yuleShift u.1 ω) :=
    measurable_pi_iff.mpr fun u ↦ measurable_yuleShift u.1
  have hmap := yuleMeasure_map_domRestrict_prod_antichain D lam (A := (A : Set (List Bool))) hA
  rw [← yuleMeasure_map_antichain D lam (A := (A : Set (List Bool))) hA] at hmap
  exact (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).mpr hmap

/-- Joint law of `(ω [], (yuleShift [false] ω, yuleShift [true] ω))` under `yuleMeasure D lam`. -/
theorem yuleMeasure_map_root_children (D : ℕ) [NeZero D] (lam : ℝ) :
    (yuleMeasure D lam).map (fun ω ↦ (ω [], (yuleShift [false] ω, yuleShift [true] ω))) =
      ((expWaitingMeasure lam).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))).prod
        ((yuleMeasure D lam).prod (yuleMeasure D lam)) := by
  let A : Set (List Bool) := {[false], [true]}
  have hA : ∀ u ∈ A, ∀ v ∈ A, u <+: v → u = v := by
    rintro u (rfl | rfl) v (rfl | rfl) h <;> simp at h ⊢
  let S : Set (List Bool) := {w : List Bool | ∀ u ∈ A, ¬ u <+: w}
  have hnil : [] ∈ S := by intro u hu hpre; rcases hu with rfl | rfl <;> simp at hpre
  let f₁ : (S → ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) →
      ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 := fun z ↦ z ⟨[], hnil⟩
  let f₂ : (A → YuleSampleSpace D) → YuleSampleSpace D × YuleSampleSpace D :=
    fun z ↦ (z ⟨[false], Or.inl rfl⟩, z ⟨[true], Or.inr rfl⟩)
  have hf₁ : Measurable f₁ := measurable_pi_apply _
  have hf₂ : Measurable f₂ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hmS : Measurable (S.domRestrict : YuleSampleSpace D → _) :=
    measurable_pi_iff.mpr fun w ↦ measurable_pi_apply w.1
  have hmA : Measurable (fun (ω : YuleSampleSpace D) (u : A) ↦ yuleShift u.1 ω) :=
    measurable_pi_iff.mpr fun u ↦ measurable_yuleShift u.1
  have hpush := congrArg (fun ν ↦ ν.map (Prod.map f₁ f₂))
    (yuleMeasure_map_domRestrict_prod_antichain D lam hA)
  rw [Measure.map_map (hf₁.prodMap hf₂) (hmS.prodMk hmA),
    ← Measure.map_prod_map _ _ hf₁ hf₂, Measure.map_map hf₁ hmS] at hpush
  have hneq : (⟨[false], Or.inl rfl⟩ : A) ≠ ⟨[true], Or.inr rfl⟩ := by
    intro h; have := congrArg Subtype.val h; simp at this
  simpa [Function.comp_def, f₁, f₂, (measurePreserving_eval_yuleMeasure D lam []).map_eq,
    Measure.infinitePi_map_eval_prod hneq] using hpush

/-- Left and right child subtrees `yuleShift [false]` and `yuleShift [true]` are independent. -/
theorem indepFun_yuleShift_false_true (D : ℕ) [NeZero D] (lam : ℝ) :
    IndepFun (yuleShift (D := D) [false]) (yuleShift (D := D) [true]) (yuleMeasure D lam) := by
  have hm12 : Measurable (fun ω : YuleSampleSpace D ↦ (yuleShift [false] ω, yuleShift [true] ω)) :=
    (measurable_yuleShift [false]).prodMk (measurable_yuleShift [true])
  refine (indepFun_iff_map_prod_eq_prod_map_map (measurable_yuleShift _).aemeasurable
    (measurable_yuleShift _).aemeasurable).mpr ?_
  have h := congrArg Measure.snd (yuleMeasure_map_root_children D lam)
  rw [Measure.snd_map_prodMk (measurable_pi_apply []) hm12, Measure.snd_prod] at h
  simpa [yuleMeasure_map_yuleShift] using h

/-- The root step `ω []` is independent of `(yuleShift [false] ω, yuleShift [true] ω)`. -/
theorem indepFun_eval_nil_yuleShift_children (D : ℕ) [NeZero D] (lam : ℝ) :
    IndepFun (fun ω : YuleSampleSpace D ↦ ω [])
      (fun ω ↦ (yuleShift [false] ω, yuleShift [true] ω)) (yuleMeasure D lam) := by
  have hm0 : Measurable (fun ω : YuleSampleSpace D ↦ ω []) := measurable_pi_apply []
  have hm12 : Measurable (fun ω : YuleSampleSpace D ↦ (yuleShift [false] ω, yuleShift [true] ω)) :=
    (measurable_yuleShift [false]).prodMk (measurable_yuleShift [true])
  refine (indepFun_iff_map_prod_eq_prod_map_map hm0.aemeasurable hm12.aemeasurable).mpr ?_
  have hroot := yuleMeasure_map_root_children D lam
  have hsnd := congrArg Measure.snd hroot
  rw [Measure.snd_map_prodMk hm0 hm12, Measure.snd_prod] at hsnd
  rw [hroot, (measurePreserving_eval_yuleMeasure D lam []).map_eq, hsnd]

/-- Joint law of the root waiting time `(ω []).1` and child subtrees
`(yuleShift [false] ω, yuleShift [true] ω)` under `yuleMeasure D lam`. -/
theorem yuleMeasure_map_root_wait_children (D : ℕ) [NeZero D] (lam : ℝ) :
    (yuleMeasure D lam).map (fun ω ↦ ((ω []).1, (yuleShift [false] ω, yuleShift [true] ω))) =
      (expWaitingMeasure lam).prod ((yuleMeasure D lam).prod (yuleMeasure D lam)) := by
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp (NeZero.pos D)
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) := inferInstance
  have hm : Measurable (fun ω : YuleSampleSpace D ↦
      (ω [], (yuleShift [false] ω, yuleShift [true] ω))) :=
    (measurable_pi_apply []).prodMk
      ((measurable_yuleShift [false]).prodMk (measurable_yuleShift [true]))
  have h := congrArg (fun ν ↦ ν.map (Prod.map Prod.fst id)) (yuleMeasure_map_root_children D lam)
  rwa [Measure.map_map (measurable_fst.prodMap measurable_id) hm,
    ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id,
    MeasureTheory.measurePreserving_fst.map_eq] at h

end SampleSpace

/-! ### 2. Geometric Euclidean Yule tree $\mathcal{T}^x(t)$ and hyperspace measurability -/

section TreeGeometry

/-- Ordered list of strict prefixes of a binary Ulam–Harris word `u : List Bool`. -/
@[expose] def strictPrefixes : List Bool → List (List Bool)
  | [] => []
  | b :: u => [] :: (strictPrefixes u).map (b :: ·)

@[simp, grind =] theorem strictPrefixes_nil : strictPrefixes [] = [] := rfl
@[simp, grind =] theorem strictPrefixes_cons (b : Bool) (u : List Bool) :
    strictPrefixes (b :: u) = [] :: (strictPrefixes u).map (b :: ·) := rfl

@[simp, grind =] theorem strictPrefixes_append_singleton (u : List Bool) (b : Bool) :
    strictPrefixes (u ++ [b]) = strictPrefixes u ++ [u] := by
  induction u with | nil => rfl | cons c u ih => simp [ih]

/-- Strict prefixes of `u ++ v` split into `strictPrefixes u` and `u`-shifted `strictPrefixes v`. -/
theorem strictPrefixes_append (u v : List Bool) :
    strictPrefixes (u ++ v) = strictPrefixes u ++ (strictPrefixes v).map (u ++ ·) := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v b ih =>
    rw [← List.append_assoc, strictPrefixes_append_singleton, ih, strictPrefixes_append_singleton,
      List.map_append, List.map_singleton, List.append_assoc]

@[simp, grind =] theorem mem_strictPrefixes {w u : List Bool} :
    w ∈ strictPrefixes u ↔ w <+: u ∧ w ≠ u := by
  induction u generalizing w with
  | nil => simp only [strictPrefixes_nil, List.not_mem_nil, false_iff]; rintro ⟨h1, h2⟩
           exact h2 (List.prefix_nil.mp h1)
  | cons b u ih =>
    cases w with
    | nil => simp
    | cons c w =>
      simp only [strictPrefixes_cons, List.mem_cons, reduceCtorEq, false_or, List.mem_map,
        List.cons.injEq, ih, List.cons_prefix_cons, ne_eq]
      exact ⟨fun ⟨w', ⟨hpre, hne⟩, hcw, hwu⟩ ↦ ⟨⟨hcw ▸ rfl, hwu ▸ hpre⟩, fun h ↦ hne (hwu ▸ h.2)⟩,
        fun ⟨⟨rfl, hpre⟩, hne⟩ ↦ ⟨w, ⟨hpre, fun h ↦ hne ⟨rfl, h⟩⟩, rfl, rfl⟩⟩

/-- Birth time of node `u : List Bool` in `ℝ≥0∞`. -/
@[expose] def yuleBirthTime {D : ℕ} (u : List Bool) (ω : YuleSampleSpace D) : ℝ≥0∞ :=
  ((strictPrefixes u).map (fun w ↦ (ω w).1)).sum

theorem yuleBirthTime_def {D : ℕ} (u : List Bool) (ω : YuleSampleSpace D) :
    yuleBirthTime u ω = ((strictPrefixes u).map (fun w ↦ (ω w).1)).sum := rfl

/-- Splitting (death) time of node `u : List Bool` in `ℝ≥0∞`. -/
@[expose] def yuleSplitTime {D : ℕ} (u : List Bool) (ω : YuleSampleSpace D) : ℝ≥0∞ :=
  yuleBirthTime u ω + (ω u).1

theorem yuleSplitTime_def {D : ℕ} (u : List Bool) (ω : YuleSampleSpace D) :
    yuleSplitTime u ω = yuleBirthTime u ω + (ω u).1 := rfl

/-- Spatial birth position in `EuclideanSpace ℝ (Fin D)` of node `u` for a tree started at `x`. -/
@[expose] def yuleBirthPos {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (u : List Bool)
    (ω : YuleSampleSpace D) : EuclideanSpace ℝ (Fin D) :=
  x + ((strictPrefixes u).map
    (fun w ↦ ((ω w).1).toReal • ((ω w).2 : EuclideanSpace ℝ (Fin D)))).sum

theorem yuleBirthPos_def {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (u : List Bool)
    (ω : YuleSampleSpace D) : yuleBirthPos x u ω = x + ((strictPrefixes u).map
      (fun w ↦ ((ω w).1).toReal • ((ω w).2 : EuclideanSpace ℝ (Fin D)))).sum := rfl

/-- Length in `ℝ` grown by node `u` up to time `t`. -/
@[expose] def yuleSegLen {D : ℕ} (t : ℝ) (u : List Bool) (ω : YuleSampleSpace D) : ℝ :=
  if t ≤ 0 then 0 else (min (ENNReal.ofReal t) (yuleSplitTime u ω) - yuleBirthTime u ω).toReal

theorem yuleSegLen_def {D : ℕ} (t : ℝ) (u : List Bool) (ω : YuleSampleSpace D) : yuleSegLen t u ω =
    if t ≤ 0 then 0 else (min (ENNReal.ofReal t) (yuleSplitTime u ω) - yuleBirthTime u ω).toReal :=
  rfl

/-- Euclidean line segment grown by node `u` by time `t` for a tree started at `x`. -/
@[expose] def yuleNodeSeg {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ) (u : List Bool)
    (ω : YuleSampleSpace D) : Set (EuclideanSpace ℝ (Fin D)) :=
  if yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0) then
    (fun s : ℝ ↦ yuleBirthPos x u ω + s • ((ω u).2 : EuclideanSpace ℝ (Fin D))) ''
      Icc 0 (yuleSegLen t u ω)
  else ∅

theorem yuleNodeSeg_def {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ) (u : List Bool)
    (ω : YuleSampleSpace D) : yuleNodeSeg x t u ω =
      if yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0) then
        (fun s : ℝ ↦ yuleBirthPos x u ω + s • ((ω u).2 : EuclideanSpace ℝ (Fin D))) ''
          Icc 0 (yuleSegLen t u ω) else ∅ := rfl

/-- Geometric Yule tree $\mathcal{T}^x(t) \subseteq \mathbb{R}^D$ started at `x` at time `t`. -/
@[expose] def yuleTreeSet {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    (ω : YuleSampleSpace D) : Set (EuclideanSpace ℝ (Fin D)) :=
  {x} ∪ ⋃ u : List Bool, yuleNodeSeg x t u ω

theorem yuleTreeSet_def {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    (ω : YuleSampleSpace D) : yuleTreeSet x t ω = {x} ∪ ⋃ u : List Bool, yuleNodeSeg x t u ω := rfl

/-- Geometric Yule tree $\mathcal{T}(t) = \mathcal{T}^0(t) \subseteq \mathbb{R}^D$ at the origin. -/
abbrev yuleTree (D : ℕ) (t : ℝ) (ω : YuleSampleSpace D) : Set (EuclideanSpace ℝ (Fin D)) :=
  yuleTreeSet (0 : EuclideanSpace ℝ (Fin D)) t ω

@[simp, grind =] theorem yuleBirthTime_nil {D : ℕ} (ω : YuleSampleSpace D) :
    yuleBirthTime [] ω = 0 := rfl
@[simp, grind =] theorem yuleSplitTime_nil {D : ℕ} (ω : YuleSampleSpace D) :
    yuleSplitTime [] ω = (ω []).1 := by simp [yuleSplitTime]
@[simp, grind =] theorem yuleBirthPos_nil {D : ℕ} (x : EuclideanSpace ℝ (Fin D))
    (ω : YuleSampleSpace D) : yuleBirthPos x [] ω = x := by simp [yuleBirthPos]

@[simp, grind =] theorem yuleBirthTime_append {D : ℕ} (u v : List Bool) (ω : YuleSampleSpace D) :
    yuleBirthTime (u ++ v) ω = yuleBirthTime u ω + yuleBirthTime v (yuleShift u ω) := by
  simp [yuleBirthTime, strictPrefixes_append, List.map_map, Function.comp_def]

@[simp, grind =] theorem yuleBirthTime_cons {D : ℕ} (b : Bool) (v : List Bool)
    (ω : YuleSampleSpace D) :
    yuleBirthTime (b :: v) ω = (ω []).1 + yuleBirthTime v (yuleShift [b] ω) := by
  simpa [yuleBirthTime] using yuleBirthTime_append [b] v ω

@[simp, grind =] theorem yuleSplitTime_append {D : ℕ} (u v : List Bool) (ω : YuleSampleSpace D) :
    yuleSplitTime (u ++ v) ω = yuleBirthTime u ω + yuleSplitTime v (yuleShift u ω) := by
  simp [yuleSplitTime, add_assoc]

@[simp, grind =] theorem yuleSplitTime_cons {D : ℕ} (b : Bool) (v : List Bool)
    (ω : YuleSampleSpace D) :
    yuleSplitTime (b :: v) ω = (ω []).1 + yuleSplitTime v (yuleShift [b] ω) := by
  simpa using yuleSplitTime_append [b] v ω

theorem yuleBirthTime_append_singleton {D : ℕ} (u : List Bool) (b : Bool)
    (ω : YuleSampleSpace D) : yuleBirthTime (u ++ [b]) ω = yuleSplitTime u ω := by
  simp [yuleSplitTime, yuleBirthTime]

@[simp, grind =] theorem yuleBirthPos_append {D : ℕ} (x : EuclideanSpace ℝ (Fin D))
    (u v : List Bool) (ω : YuleSampleSpace D) :
    yuleBirthPos x (u ++ v) ω = yuleBirthPos (yuleBirthPos x u ω) v (yuleShift u ω) := by
  simp [yuleBirthPos, strictPrefixes_append, List.map_map, Function.comp_def, add_assoc]

@[simp, grind =] theorem yuleBirthPos_cons {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (b : Bool)
    (v : List Bool) (ω : YuleSampleSpace D) : yuleBirthPos x (b :: v) ω =
      yuleBirthPos (x + ((ω []).1).toReal • ((ω []).2 : EuclideanSpace ℝ (Fin D))) v
        (yuleShift [b] ω) := by
  simpa [yuleBirthPos] using yuleBirthPos_append x [b] v ω

theorem yuleBirthPos_add_left {D : ℕ} (x y : EuclideanSpace ℝ (Fin D)) (u : List Bool)
    (ω : YuleSampleSpace D) : yuleBirthPos (x + y) u ω = x + yuleBirthPos y u ω := by
  simp [yuleBirthPos, add_assoc]

theorem yuleBirthTime_le_of_isPrefix {D : ℕ} {w u : List Bool} (hwu : w <+: u)
    (ω : YuleSampleSpace D) : yuleBirthTime w ω ≤ yuleBirthTime u ω := by
  rcases hwu with ⟨v, rfl⟩; simp

theorem yuleSegLen_nonneg {D : ℕ} (t : ℝ) (u : List Bool) (ω : YuleSampleSpace D) :
    0 ≤ yuleSegLen t u ω := by rw [yuleSegLen_def]; split_ifs <;> positivity

@[simp, grind =] theorem yuleSegLen_of_nonpos {D : ℕ} {t : ℝ} (ht : t ≤ 0) (u : List Bool)
    (ω : YuleSampleSpace D) : yuleSegLen t u ω = 0 := ite_eq_left ht

theorem yuleSegLen_of_pos {D : ℕ} {t : ℝ} (ht : 0 < t) (u : List Bool) (ω : YuleSampleSpace D) :
    yuleSegLen t u ω = (min (ENNReal.ofReal t) (yuleSplitTime u ω) - yuleBirthTime u ω).toReal :=
  ite_eq_right (not_le.mpr ht)

theorem yuleSegLen_eq_zero_of_lt_birthTime {D : ℕ} {t : ℝ} {u : List Bool}
    {ω : YuleSampleSpace D} (h : ENNReal.ofReal (max t 0) ≤ yuleBirthTime u ω) :
    yuleSegLen t u ω = 0 := by
  by_cases ht : t ≤ 0; · exact yuleSegLen_of_nonpos ht u ω
  push Not at ht; rw [max_eq_left ht.le] at h
  rw [yuleSegLen_of_pos ht, tsub_eq_zero_of_le (le_trans (min_le_left _ _) h), ENNReal.toReal_zero]

theorem yuleSegLen_le {D : ℕ} {t : ℝ} (ht : 0 ≤ t) (u : List Bool) (ω : YuleSampleSpace D) :
    yuleSegLen t u ω ≤ t := by
  rcases eq_or_lt_of_le ht with rfl | hpos; · simp
  rw [yuleSegLen_of_pos hpos]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (tsub_le_self.trans (min_le_left _ _))).trans_eq (ENNReal.toReal_ofReal ht)

theorem yuleSegLen_mono {D : ℕ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (u : List Bool)
    (ω : YuleSampleSpace D) : yuleSegLen t₁ u ω ≤ yuleSegLen t₂ u ω := by
  by_cases ht₁ : t₁ ≤ 0; · rw [yuleSegLen_of_nonpos ht₁]; exact yuleSegLen_nonneg t₂ u ω
  push Not at ht₁; rw [yuleSegLen_of_pos ht₁, yuleSegLen_of_pos (lt_of_lt_of_le ht₁ ht)]
  exact ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (tsub_le_self.trans (min_le_left _ _)))
    (tsub_le_tsub_right (min_le_min_right _ (ENNReal.ofReal_le_ofReal ht)) _)

@[fun_prop] theorem measurable_yuleBirthTime {D : ℕ} (u : List Bool) :
    Measurable (yuleBirthTime (D := D) u) := by
  unfold yuleBirthTime
  induction strictPrefixes u with
  | nil => exact measurable_const
  | cons w _ ih => exact (measurable_fst.comp (measurable_pi_apply w)).add ih

@[fun_prop] theorem measurable_yuleSplitTime {D : ℕ} (u : List Bool) :
    Measurable (yuleSplitTime (D := D) u) :=
  (measurable_yuleBirthTime u).add (measurable_fst.comp (measurable_pi_apply u))

@[fun_prop] theorem measurable_yuleBirthPos {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (u : List Bool) :
    Measurable (yuleBirthPos x u) := by
  unfold yuleBirthPos; refine measurable_const.add ?_
  induction strictPrefixes u with
  | nil => exact measurable_const
  | cons w _ ih =>
    exact (((ENNReal.measurable_toReal.comp (measurable_fst.comp (measurable_pi_apply w))).smul
      (measurable_subtype_coe.comp (measurable_snd.comp (measurable_pi_apply w)))).add ih)

@[fun_prop] theorem measurable_yuleSegLen {D : ℕ} (t : ℝ) (u : List Bool) :
    Measurable (yuleSegLen (D := D) t u) := by
  unfold yuleSegLen; split_ifs
  · exact measurable_const
  · exact ENNReal.measurable_toReal.comp
      ((measurable_const.min (measurable_yuleSplitTime u)).sub (measurable_yuleBirthTime u))

@[simp] theorem mem_yuleTreeSet_self {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    (ω : YuleSampleSpace D) : x ∈ yuleTreeSet x t ω := Or.inl rfl

theorem subset_yuleTreeSet_yuleNodeSeg {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    (u : List Bool) (ω : YuleSampleSpace D) : yuleNodeSeg x t u ω ⊆ yuleTreeSet x t ω :=
  fun _ hy ↦ Or.inr (mem_iUnion.mpr ⟨u, hy⟩)

private lemma list_sum_eq_zero_iff_ennreal {l : List ℝ≥0∞} : l.sum = 0 ↔ ∀ a ∈ l, a = 0 := by
  induction l with | nil => simp | cons a as ih => simp [ih]

/-- For `t ≤ 0`, `yuleTreeSet x t ω` collapses to `{x}`. -/
@[simp, grind =] theorem yuleTreeSet_of_nonpos {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) {t : ℝ}
    (ht : t ≤ 0) (ω : YuleSampleSpace D) : yuleTreeSet x t ω = {x} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_yuleTreeSet_self x t ω))
  rintro y (hyx | hy); · exact hyx
  rcases mem_iUnion.mp hy with ⟨u, hu⟩
  rw [yuleNodeSeg_def, max_eq_right ht, ENNReal.ofReal_zero] at hu
  split_ifs at hu with hb
  · rw [nonpos_iff_eq_zero, yuleBirthTime_def, list_sum_eq_zero_iff_ennreal] at hb
    have hpos_eq : yuleBirthPos x u ω = x := by
      rw [yuleBirthPos_def]
      suffices ((strictPrefixes u).map
          (fun w ↦ ((ω w).1).toReal • ((ω w).2 : EuclideanSpace ℝ (Fin D)))).sum = 0 by simp [this]
      refine List.sum_eq_zero fun v hv ↦ ?_
      rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
      simp [hb ((ω w).1) (List.mem_map_of_mem hw)]
    rcases hu with ⟨s, hs, rfl⟩; rw [yuleSegLen_of_nonpos ht] at hs
    simp [hpos_eq, le_antisymm hs.2 hs.1]
  · exact False.elim (Set.notMem_empty y hu)

/-- Time monotonicity of `yuleTreeSet x t ω`. -/
theorem yuleTreeSet_mono {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (ω : YuleSampleSpace D) : yuleTreeSet x t₁ ω ⊆ yuleTreeSet x t₂ ω := by
  rintro y (hyx | hy); · exact hyx.symm ▸ mem_yuleTreeSet_self x t₂ ω
  rcases mem_iUnion.mp hy with ⟨u, hu⟩
  refine Or.inr (mem_iUnion.mpr ⟨u, ?_⟩); rw [yuleNodeSeg_def] at hu ⊢
  split_ifs at hu with hb₁
  · rw [ite_eq_left (hb₁.trans (ENNReal.ofReal_le_ofReal (max_le_max_right 0 ht)))]
    exact image_mono (Icc_subset_Icc_right (yuleSegLen_mono ht u ω)) hu
  · exact False.elim (Set.notMem_empty y hu)

/-- Spatial translation covariance: `yuleTreeSet x t ω` is the `x`-translate of `yuleTree D t ω`. -/
theorem yuleTreeSet_eq_translate {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    (ω : YuleSampleSpace D) : yuleTreeSet x t ω = (x + ·) '' yuleTree D t ω := by
  ext y; simp only [yuleTree, yuleTreeSet_def, image_union, image_singleton, add_zero, image_iUnion,
    mem_union, mem_singleton_iff, mem_iUnion]
  refine or_congr_right (exists_congr fun u ↦ ?_)
  rw [yuleNodeSeg_def, yuleNodeSeg_def]; split_ifs with hb
  · rw [← image_comp]
    have hcomp : ((x + ·) ∘ fun s : ℝ ↦ yuleBirthPos 0 u ω + s • ((ω u).2 : _)) =
        fun s : ℝ ↦ yuleBirthPos x u ω + s • ((ω u).2 : _) := by
      ext s; have h0 := yuleBirthPos_add_left x 0 u ω; rw [add_zero] at h0; simp [h0, add_assoc]
    rw [hcomp]
  · simp

private lemma list_sum_ennreal_toReal {l : List ℝ≥0∞} (hl : ∀ a ∈ l, a ≠ ⊤) :
    l.sum.toReal = (l.map ENNReal.toReal).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha : a ≠ ⊤ := hl a List.mem_cons_self
    have has : as.sum ≠ ⊤ := by
      clear ih ha; induction as with
      | nil => simp
      | cons b bs ihb =>
        have hbs : ∀ a₁ ∈ a :: bs, a₁ ≠ ⊤ := fun a₁ ha₁ ↦ by
          rcases List.mem_cons.mp ha₁ with rfl | hmem
          · exact hl _ List.mem_cons_self
          · exact hl _ (List.mem_cons_of_mem a (List.mem_cons_of_mem b hmem))
        exact ENNReal.add_ne_top.mpr ⟨hl b (List.mem_cons_of_mem a List.mem_cons_self), ihb hbs⟩
    simp [ENNReal.toReal_add ha has, ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb)]

private lemma norm_list_sum_le {E : Type*} [NormedAddCommGroup E] (l : List E) :
    ‖l.sum‖ ≤ (l.map (‖·‖)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => exact (norm_add_le _ _).trans (add_le_add_right ih _)

private lemma dist_yuleBirthPos_le {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (u : List Bool)
    (ω : YuleSampleSpace D) (hfin : yuleBirthTime u ω ≠ ⊤) :
    dist (yuleBirthPos x u ω) x ≤ (yuleBirthTime u ω).toReal := by
  rw [yuleBirthPos_def, dist_eq_norm, add_sub_cancel_left, yuleBirthTime_def]
  have hall : ∀ a ∈ (strictPrefixes u).map (fun w ↦ (ω w).1), a ≠ ⊤ := by
    rintro a ha htop; rcases List.mem_map.mp ha with ⟨w, hw, rfl⟩
    exact hfin (top_unique (htop ▸ List.le_sum_of_mem (List.mem_map_of_mem hw)))
  rw [list_sum_ennreal_toReal hall, List.map_map]
  refine (norm_list_sum_le _).trans_eq ?_; rw [List.map_map]; congr 1
  refine List.map_congr_left fun w _ ↦ ?_
  simp [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_eq_of_mem_sphere (ω w).2]

/-- Unit-speed confinement: `yuleTreeSet x t ω` is contained in `Metric.closedBall x (max t 0)`. -/
theorem yuleTreeSet_subset_closedBall {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    (ω : YuleSampleSpace D) : yuleTreeSet x t ω ⊆ closedBall x (max t 0) := by
  by_cases ht : t ≤ 0; · rw [yuleTreeSet_of_nonpos x ht ω, max_eq_right ht, closedBall_zero]
  push Not at ht; rw [max_eq_left ht.le]; rintro y (hyx | hy)
  · rw [mem_closedBall, hyx]; simp [ht.le]
  · rcases mem_iUnion.mp hy with ⟨u, hu⟩; rw [yuleNodeSeg_def, max_eq_left ht.le] at hu
    split_ifs at hu with hb
    · rcases hu with ⟨s, hs, rfl⟩; rw [mem_closedBall]
      have hfin : yuleBirthTime u ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
      have htri : dist (yuleBirthPos x u ω + s • ((ω u).2 : EuclideanSpace ℝ (Fin D))) x ≤
          dist (yuleBirthPos x u ω) x + ‖s • ((ω u).2 : EuclideanSpace ℝ (Fin D))‖ := by
        rw [dist_eq_norm, dist_eq_norm]
        have heq : yuleBirthPos x u ω + s • ((ω u).2 : EuclideanSpace ℝ (Fin D)) - x =
            (yuleBirthPos x u ω - x) + s • ((ω u).2 : EuclideanSpace ℝ (Fin D)) := by abel
        rw [heq]; exact norm_add_le _ _
      calc dist (yuleBirthPos x u ω + s • ((ω u).2 : EuclideanSpace ℝ (Fin D))) x
          ≤ (yuleBirthTime u ω).toReal + s := htri.trans (add_le_add
              (dist_yuleBirthPos_le x u ω hfin)
              (by rw [norm_smul, Real.norm_of_nonneg hs.1, norm_eq_of_mem_sphere (ω u).2, mul_one]))
        _ ≤ (yuleBirthTime u ω).toReal + yuleSegLen t u ω := by linarith [hs.2]
        _ ≤ t := by
            rw [yuleSegLen_of_pos ht]
            have hmin_le : yuleBirthTime u ω ≤ min (ENNReal.ofReal t) (yuleSplitTime u ω) :=
              le_min hb le_self_add
            have hmin_fin : min (ENNReal.ofReal t) (yuleSplitTime u ω) ≠ ⊤ :=
              ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
            rw [← ENNReal.toReal_add hfin (ne_top_of_le_ne_top hmin_fin tsub_le_self),
              add_tsub_cancel_of_le hmin_le]
            exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)).trans_eq
              (ENNReal.toReal_ofReal ht.le)
    · exact False.elim (Set.notMem_empty y hu)

private lemma joinedIn_yuleBirthPos_to_seg {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) {t : ℝ}
    (ht : 0 < t) {u : List Bool} {ω : YuleSampleSpace D}
    (hb : yuleBirthTime u ω ≤ ENNReal.ofReal t) {y : EuclideanSpace ℝ (Fin D)}
    (hy : y ∈ yuleNodeSeg x t u ω) : JoinedIn (yuleTreeSet x t ω) (yuleBirthPos x u ω) y := by
  rw [yuleNodeSeg_def, max_eq_left ht.le, ite_eq_left hb] at hy; rcases hy with ⟨s, hs, rfl⟩
  refine JoinedIn.ofLine
    (f := fun θ : ℝ ↦ yuleBirthPos x u ω + (θ * s) • ((ω u).2 : EuclideanSpace ℝ (Fin D)))
    (by fun_prop) (by simp) (by simp) ?_
  rintro z ⟨θ, hθ, rfl⟩; refine subset_yuleTreeSet_yuleNodeSeg x t u ω ?_
  rw [yuleNodeSeg_def, max_eq_left ht.le, ite_eq_left hb]
  exact ⟨θ * s, ⟨mul_nonneg hθ.1 hs.1, (mul_le_of_le_one_left hs.1 hθ.2).trans hs.2⟩, rfl⟩

private lemma joinedIn_root_to_yuleBirthPos {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) {t : ℝ}
    (ht : 0 < t) (u : List Bool) (ω : YuleSampleSpace D)
    (hb : yuleBirthTime u ω ≤ ENNReal.ofReal t) :
    JoinedIn (yuleTreeSet x t ω) x (yuleBirthPos x u ω) := by
  induction u using List.reverseRecOn with
  | nil => simpa using JoinedIn.refl (mem_yuleTreeSet_self x t ω)
  | append_singleton v b ih =>
    rw [yuleBirthTime_append_singleton] at hb
    have hbv : yuleBirthTime v ω ≤ ENNReal.ofReal t := le_self_add.trans hb
    have hmem : yuleBirthPos x (v ++ [b]) ω ∈ yuleNodeSeg x t v ω := by
      rw [yuleNodeSeg_def, max_eq_left ht.le, ite_eq_left hbv]
      refine ⟨((ω v).1).toReal, ⟨ENNReal.toReal_nonneg, ?_⟩, by simp [yuleBirthPos, add_assoc]⟩
      rw [yuleSegLen_of_pos ht, min_eq_right hb, yuleSplitTime_def,
        ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbv)]
    exact (ih hbv).trans (joinedIn_yuleBirthPos_to_seg x ht hbv hmem)

/-- Every realization `yuleTreeSet x t ω` is path-connected in `ℝ^D`. -/
theorem isPathConnected_yuleTreeSet {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    (ω : YuleSampleSpace D) : IsPathConnected (yuleTreeSet x t ω) := by
  refine ⟨x, mem_yuleTreeSet_self x t ω, fun {y} hy ↦ ?_⟩
  by_cases ht : t ≤ 0
  · rw [yuleTreeSet_of_nonpos x ht ω, mem_singleton_iff] at hy
    rw [hy]; exact JoinedIn.refl (mem_yuleTreeSet_self x t ω)
  · push Not at ht; rcases hy with hyx | hy
    · rw [mem_singleton_iff] at hyx; rw [hyx]; exact JoinedIn.refl (mem_yuleTreeSet_self x t ω)
    · rcases mem_iUnion.mp hy with ⟨u, hu⟩
      have hb : yuleBirthTime u ω ≤ ENNReal.ofReal t := by
        by_contra hnot; rw [yuleNodeSeg_def, max_eq_left ht.le, ite_eq_right hnot] at hu
        exact Set.notMem_empty y hu
      exact (joinedIn_root_to_yuleBirthPos x ht u ω hb).trans
        (joinedIn_yuleBirthPos_to_seg x ht hb hu)

/-- Induced action of a linear isometric equivalence on `YuleSampleSpace D`. -/
@[expose]
def mapYuleIsometry {D : ℕ} (g : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (ω : YuleSampleSpace D) : YuleSampleSpace D :=
  fun u ↦ ((ω u).1, Subtype.map g (fun y hy ↦ by simpa using hy) (ω u).2)

theorem mapYuleIsometry_def {D : ℕ} (g : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (ω : YuleSampleSpace D) : mapYuleIsometry g ω =
      fun u ↦ ((ω u).1, Subtype.map g (fun y hy ↦ by simpa using hy) (ω u).2) := rfl

@[simp, grind =] theorem mapYuleIsometry_fst {D : ℕ}
    (g : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (ω : YuleSampleSpace D) (u : List Bool) : (mapYuleIsometry g ω u).1 = (ω u).1 := rfl

@[simp, grind =] theorem mapYuleIsometry_snd_coe {D : ℕ}
    (g : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (ω : YuleSampleSpace D) (u : List Bool) :
    ((mapYuleIsometry g ω u).2 : EuclideanSpace ℝ (Fin D)) =
      g ((ω u).2 : EuclideanSpace ℝ (Fin D)) := rfl

@[fun_prop] theorem measurable_mapYuleIsometry {D : ℕ}
    (g : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) :
    Measurable (mapYuleIsometry g) :=
  measurable_pi_iff.mpr fun u ↦ (measurable_fst.comp (measurable_pi_apply u)).prodMk
    ((g.continuous.measurable.subtype_map _).comp (measurable_snd.comp (measurable_pi_apply u)))

/-- Orthogonal invariance of `yuleMeasure D lam` under any linear isometric equivalence `g`. -/
theorem measurePreserving_mapYuleIsometry (D : ℕ) [NeZero D] (lam : ℝ)
    (g : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) :
    MeasurePreserving (mapYuleIsometry g) (yuleMeasure D lam) (yuleMeasure D lam) where
  measurable := measurable_mapYuleIsometry g
  map_eq := by
    have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp (NeZero.pos D)
    have : Nontrivial (EuclideanSpace ℝ (Fin D)) := inferInstance
    let gs : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 :=
      Subtype.map g (fun y hy ↦ by simpa using hy)
    have hgs : Measurable gs := g.continuous.measurable.subtype_map _
    rw [yuleMeasure_def, show mapYuleIsometry g = fun ω u ↦ Prod.map id gs (ω u) from rfl,
      Measure.infinitePi_map_pi _ (fun _ ↦ measurable_id.prodMap hgs)]
    congr with u
    rw [← Measure.map_prod_map _ _ measurable_id hgs, Measure.map_id, g.map_uniformSphereMeasure]

@[simp, grind =] theorem yuleBirthTime_mapYuleIsometry {D : ℕ}
    (g : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (u : List Bool) (ω : YuleSampleSpace D) :
    yuleBirthTime u (mapYuleIsometry g ω) = yuleBirthTime u ω := rfl

@[simp, grind =] theorem yuleSplitTime_mapYuleIsometry {D : ℕ}
    (g : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (u : List Bool) (ω : YuleSampleSpace D) :
    yuleSplitTime u (mapYuleIsometry g ω) = yuleSplitTime u ω := rfl

@[simp, grind =] theorem yuleSegLen_mapYuleIsometry {D : ℕ}
    (g : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (t : ℝ) (u : List Bool) (ω : YuleSampleSpace D) :
    yuleSegLen t u (mapYuleIsometry g ω) = yuleSegLen t u ω := rfl

@[simp, grind =] theorem yuleBirthPos_mapYuleIsometry {D : ℕ}
    (g : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) (u : List Bool) (ω : YuleSampleSpace D) :
    yuleBirthPos (g x) u (mapYuleIsometry g ω) = g (yuleBirthPos x u ω) := by
  rw [yuleBirthPos_def, yuleBirthPos_def, map_add, map_list_sum]
  congr 2; rw [List.map_map]; refine List.map_congr_left fun w _ ↦ ?_
  simp [Function.comp_apply, map_smul]

/-- Orthogonal equivariance of `yuleTreeSet`. -/
theorem yuleTreeSet_mapYuleIsometry {D : ℕ}
    (g : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) (t : ℝ) (ω : YuleSampleSpace D) :
    yuleTreeSet (g x) t (mapYuleIsometry g ω) = g '' yuleTreeSet x t ω := by
  rw [yuleTreeSet_def, yuleTreeSet_def, image_union, image_singleton, image_iUnion]
  congr 1; refine iUnion_congr fun u ↦ ?_
  rw [yuleNodeSeg_def, yuleNodeSeg_def, yuleBirthTime_mapYuleIsometry]
  split_ifs with hb
  · rw [← image_comp, yuleSegLen_mapYuleIsometry]; congr 1; ext s
    simp [Function.comp_apply, map_add, map_smul]
  · simp

/-- Before the first root split (`ENNReal.ofReal t < (ω []).1`, `0 ≤ t`), `yuleTreeSet x t ω` is
a single line segment of length `t` from `x` in direction `(ω []).2`. -/
theorem yuleTreeSet_of_lt_root_wait {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) {t : ℝ} (ht : 0 ≤ t)
    {ω : YuleSampleSpace D} (hwait : ENNReal.ofReal t < (ω []).1) :
    yuleTreeSet x t ω =
      (fun s : ℝ ↦ x + s • ((ω []).2 : EuclideanSpace ℝ (Fin D))) '' Icc 0 t := by
  rcases eq_or_lt_of_le ht with rfl | hpos; · simp
  have h0 : yuleBirthTime [] ω ≤ ENNReal.ofReal t := by simp
  refine Subset.antisymm ?_ ?_
  · rintro y (hyx | hy)
    · rw [mem_singleton_iff] at hyx; exact ⟨0, ⟨le_rfl, ht⟩, by simp [hyx]⟩
    · rcases mem_iUnion.mp hy with ⟨u, hu⟩
      cases u with
      | nil =>
        rwa [yuleNodeSeg_def, max_eq_left ht, ite_eq_left h0, yuleSegLen_of_pos hpos,
          yuleSplitTime_nil, min_eq_left hwait.le, yuleBirthTime_nil, tsub_zero,
          ENNReal.toReal_ofReal ht, yuleBirthPos_nil] at hu
      | cons b v =>
        have hnot : ¬ yuleBirthTime (b :: v) ω ≤ ENNReal.ofReal (max t 0) := by
          rw [max_eq_left ht, yuleBirthTime_cons, not_le]; exact hwait.trans_le le_self_add
        rw [yuleNodeSeg_def, ite_eq_right hnot] at hu
        exact False.elim (Set.notMem_empty y hu)
  · rintro y ⟨s, hs, rfl⟩; refine subset_yuleTreeSet_yuleNodeSeg x t [] ω ?_
    rw [yuleNodeSeg_def, max_eq_left ht, ite_eq_left h0, yuleSegLen_of_pos hpos,
      yuleSplitTime_nil, min_eq_left hwait.le, yuleBirthTime_nil, tsub_zero,
      ENNReal.toReal_ofReal ht, yuleBirthPos_nil]
    exact ⟨s, hs, rfl⟩

/-- Root-split recursive decomposition of `yuleTreeSet x t ω` when `(ω []).1 ≤ ENNReal.ofReal t`
(`0 ≤ t`). -/
theorem yuleTreeSet_of_root_wait_le {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) {t : ℝ} (ht : 0 ≤ t)
    {ω : YuleSampleSpace D} (hwait : (ω []).1 ≤ ENNReal.ofReal t) :
    yuleTreeSet x t ω =
      ((fun r : ℝ ↦ x + r • ((ω []).2 : EuclideanSpace ℝ (Fin D))) '' Icc 0 ((ω []).1).toReal) ∪
        yuleTreeSet (x + ((ω []).1).toReal • ((ω []).2 : EuclideanSpace ℝ (Fin D)))
          (t - ((ω []).1).toReal) (yuleShift [false] ω) ∪
        yuleTreeSet (x + ((ω []).1).toReal • ((ω []).2 : EuclideanSpace ℝ (Fin D)))
          (t - ((ω []).1).toReal) (yuleShift [true] ω) := by
  let s := ((ω []).1).toReal
  let p := x + s • ((ω []).2 : EuclideanSpace ℝ (Fin D))
  have hfin : (ω []).1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwait
  have hs_nonneg : 0 ≤ s := ENNReal.toReal_nonneg
  have hs_le : s ≤ t := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hwait).trans_eq
    (ENNReal.toReal_ofReal ht)
  have hofReal_s : ENNReal.ofReal s = (ω []).1 := ENNReal.ofReal_toReal hfin
  have hts_nonneg : 0 ≤ t - s := sub_nonneg.mpr hs_le
  have hofReal_sub : ENNReal.ofReal (t - s) = ENNReal.ofReal t - (ω []).1 := by
    rw [ENNReal.ofReal_sub t hs_nonneg, hofReal_s]
  have hroot_seg : {x} ∪ yuleNodeSeg x t [] ω =
      (fun r : ℝ ↦ x + r • ((ω []).2 : EuclideanSpace ℝ (Fin D))) '' Icc 0 s := by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [le_antisymm hs_le hs_nonneg, Icc_self, image_singleton, zero_smul, add_zero]
      have h := yuleTreeSet_of_nonpos x le_rfl ω
      exact Subset.antisymm (union_subset Subset.rfl
        ((subset_yuleTreeSet_yuleNodeSeg x 0 [] ω).trans h.subset)) subset_union_left
    · have h0 : yuleBirthTime [] ω ≤ ENNReal.ofReal t := by simp
      rw [yuleNodeSeg_def, max_eq_left ht, ite_eq_left h0, yuleSegLen_of_pos hpos,
        yuleSplitTime_nil, min_eq_right hwait, yuleBirthTime_nil, tsub_zero, yuleBirthPos_nil]
      exact union_eq_right.mpr (singleton_subset_iff.mpr ⟨0, ⟨le_rfl, hs_nonneg⟩, by simp⟩)
  have hchild_seg : ∀ (b : Bool) (v : List Bool),
      yuleNodeSeg x t (b :: v) ω = yuleNodeSeg p (t - s) v (yuleShift [b] ω) := by
    intro b v
    have hb_iff : yuleBirthTime (b :: v) ω ≤ ENNReal.ofReal (max t 0) ↔
        yuleBirthTime v (yuleShift [b] ω) ≤ ENNReal.ofReal (max (t - s) 0) := by
      rw [max_eq_left ht, max_eq_left hts_nonneg, yuleBirthTime_cons, hofReal_sub]
      exact (ENNReal.le_sub_iff_add_le_left hfin hwait).symm
    have hlen_eq : yuleBirthTime v (yuleShift [b] ω) ≤ ENNReal.ofReal (t - s) →
        yuleSegLen t (b :: v) ω = yuleSegLen (t - s) v (yuleShift [b] ω) := by
      intro hbv; by_cases hts_pos : 0 < t - s
      · rw [yuleSegLen_of_pos (lt_of_lt_of_le hts_pos (sub_le_self t hs_nonneg)),
          yuleSegLen_of_pos hts_pos, yuleSplitTime_cons, yuleBirthTime_cons]
        have ht_eq : ENNReal.ofReal t = (ω []).1 + ENNReal.ofReal (t - s) := by
          rw [hofReal_sub, add_tsub_cancel_of_le hwait]
        have hmin_add : min (ENNReal.ofReal t) ((ω []).1 + yuleSplitTime v (yuleShift [b] ω)) =
            (ω []).1 + min (ENNReal.ofReal (t - s)) (yuleSplitTime v (yuleShift [b] ω)) := by
          rw [ht_eq]
          rcases le_total (ENNReal.ofReal (t - s)) (yuleSplitTime v (yuleShift [b] ω)) with h | h
          · rw [min_eq_left h, min_eq_left (add_le_add_right h _)]
          · rw [min_eq_right h, min_eq_right (add_le_add_right h _)]
        rw [hmin_add, ENNReal.add_sub_add_eq_sub_left hfin]
      · have hts_zero : t - s = 0 := le_antisymm (not_lt.mp hts_pos) hts_nonneg
        rw [hts_zero, yuleSegLen_of_nonpos le_rfl]
        have hwait_eq : (ω []).1 = ENNReal.ofReal t := by
          rw [← hofReal_s, (sub_eq_zero.mp hts_zero).symm]
        exact yuleSegLen_eq_zero_of_lt_birthTime (by
          rw [max_eq_left ht, yuleBirthTime_cons, ← hwait_eq]; exact le_self_add)
    rw [yuleNodeSeg_def, yuleNodeSeg_def]
    by_cases hbv : yuleBirthTime v (yuleShift [b] ω) ≤ ENNReal.ofReal (max (t - s) 0)
    · rw [ite_eq_left (hb_iff.mpr hbv), ite_eq_left hbv]
      rw [max_eq_left hts_nonneg] at hbv; rw [hlen_eq hbv, yuleBirthPos_cons]; rfl
    · rw [ite_eq_right (mt hb_iff.mp hbv), ite_eq_right hbv]
  have hp_mem : p ∈ (fun r : ℝ ↦ x + r • ((ω []).2 : EuclideanSpace ℝ (Fin D))) '' Icc 0 s :=
    ⟨s, ⟨hs_nonneg, le_rfl⟩, rfl⟩
  ext y
  change y ∈ {x} ∪ ⋃ u, yuleNodeSeg x t u ω ↔
    y ∈ ((fun r : ℝ ↦ x + r • ((ω []).2 : EuclideanSpace ℝ (Fin D))) '' Icc 0 s) ∪
      ({p} ∪ ⋃ v, yuleNodeSeg p (t - s) v (yuleShift [false] ω)) ∪
      ({p} ∪ ⋃ v, yuleNodeSeg p (t - s) v (yuleShift [true] ω))
  simp only [mem_union, mem_singleton_iff, mem_iUnion]; constructor
  · rintro (hy0 | ⟨u, hu⟩); · exact Or.inl (Or.inl (hroot_seg ▸ Or.inl hy0))
    cases u with
    | nil => exact Or.inl (Or.inl (hroot_seg ▸ Or.inr hu))
    | cons b v =>
      rw [hchild_seg b v] at hu
      cases b; exacts [Or.inl (Or.inr (Or.inr ⟨v, hu⟩)), Or.inr (Or.inr ⟨v, hu⟩)]
  · rintro ((hy_seg | (hy_p | ⟨v, hv⟩)) | (hy_p | ⟨v, hv⟩))
    · rcases hroot_seg.symm ▸ hy_seg with hy0 | hnil; exacts [Or.inl hy0, Or.inr ⟨[], hnil⟩]
    · rcases hroot_seg.symm ▸ (hy_p.symm ▸ hp_mem) with hy0 | hnil
      exacts [Or.inl hy0, Or.inr ⟨[], hnil⟩]
    · exact Or.inr ⟨false :: v, (hchild_seg false v).symm ▸ hv⟩
    · rcases hroot_seg.symm ▸ (hy_p.symm ▸ hp_mem) with hy0 | hnil
      exacts [Or.inl hy0, Or.inr ⟨[], hnil⟩]
    · exact Or.inr ⟨true :: v, (hchild_seg true v).symm ▸ hv⟩

/-- Compact hyperspace realization of $\overline{\mathcal{T}^x(t)}$ in
`TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin D))`. -/
@[expose]
def yuleTreeCompact {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ) (ω : YuleSampleSpace D) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin D)) where
  carrier := closure (yuleTreeSet x t ω)
  isCompact' := isCompact_of_isClosed_isBounded isClosed_closure
    (isBounded_closedBall.subset (closure_minimal (yuleTreeSet_subset_closedBall x t ω)
      isClosed_closedBall))
  nonempty' := ⟨x, subset_closure (mem_yuleTreeSet_self x t ω)⟩

theorem yuleTreeCompact_def {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    (ω : YuleSampleSpace D) :
    (yuleTreeCompact x t ω : Set (EuclideanSpace ℝ (Fin D))) = closure (yuleTreeSet x t ω) := rfl

@[simp, grind =] theorem coe_yuleTreeCompact {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    (ω : YuleSampleSpace D) :
    (yuleTreeCompact x t ω : Set (EuclideanSpace ℝ (Fin D))) = closure (yuleTreeSet x t ω) := rfl

/-- Whenever only finitely many nodes are born by time `max t 0`, `yuleTreeSet x t ω` is compact. -/
theorem isCompact_yuleTreeSet_of_finite {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    {ω : YuleSampleSpace D}
    (hfin : {u : List Bool | yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0)}.Finite) :
    IsCompact (yuleTreeSet x t ω) := by
  have heq : yuleTreeSet x t ω = {x} ∪
      ⋃ u ∈ {u : List Bool | yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0)},
        yuleNodeSeg x t u ω := by
    ext y; simp only [yuleTreeSet_def, mem_union, mem_singleton_iff, mem_iUnion]
    refine or_congr_right ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩⟩
    by_cases hb : yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0)
    · exact ⟨u, hb, hu⟩
    · rw [yuleNodeSeg_def, ite_eq_right hb] at hu; exact False.elim (Set.notMem_empty y hu)
  rw [heq]; refine isCompact_singleton.union (hfin.isCompact_biUnion fun u _ ↦ ?_)
  rw [yuleNodeSeg_def]; split_ifs; exacts [isCompact_Icc.image (by fun_prop), isCompact_empty]

/-- Whenever `{u | yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0)}` is finite,
`(yuleTreeCompact x t ω : Set _) = yuleTreeSet x t ω`. -/
theorem coe_yuleTreeCompact_of_finite {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    {ω : YuleSampleSpace D}
    (hfin : {u : List Bool | yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0)}.Finite) :
    (yuleTreeCompact x t ω : Set (EuclideanSpace ℝ (Fin D))) = yuleTreeSet x t ω :=
  (isCompact_yuleTreeSet_of_finite x t hfin).isClosed.closure_eq

private def yuleNodeCompact {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ) (u : List Bool)
    (ω : YuleSampleSpace D) : NonemptyCompacts (EuclideanSpace ℝ (Fin D)) :=
  if yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0) then
    let I01 : NonemptyCompacts ℝ := ⟨⟨Icc 0 1, isCompact_Icc⟩, nonempty_Icc.mpr zero_le_one⟩
    let L : Icc (0 : ℝ) (max t 0) :=
      ⟨min (yuleSegLen t u ω) (max t 0), le_min (yuleSegLen_nonneg t u ω) (le_max_right t 0),
        min_le_right _ _⟩
    let v : closedBall (0 : EuclideanSpace ℝ (Fin D)) 1 :=
      ⟨((ω u).2 : EuclideanSpace ℝ (Fin D)), by simp [norm_eq_of_mem_sphere (ω u).2]⟩
    let φ : (EuclideanSpace ℝ (Fin D) ×
        (Icc (0 : ℝ) (max t 0) × closedBall (0 : EuclideanSpace ℝ (Fin D)) 1)) × ℝ →
        EuclideanSpace ℝ (Fin D) := fun z ↦ z.1.1 + (max (min z.2 1) 0 * z.1.2.1.1) • z.1.2.2.1
    (({(yuleBirthPos x u ω, (L, v))} : NonemptyCompacts _) ×ˢ I01).map φ (by fun_prop)
  else {x}

private lemma coe_yuleNodeCompact_of_le {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    (u : List Bool) {ω : YuleSampleSpace D}
    (hb : yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0)) :
    (yuleNodeCompact x t u ω : Set (EuclideanSpace ℝ (Fin D))) = yuleNodeSeg x t u ω := by
  have hL_le : yuleSegLen t u ω ≤ max t 0 := by
    by_cases ht : t ≤ 0; · simp [yuleSegLen_of_nonpos ht]
    push Not at ht; rw [max_eq_left ht.le]; exact yuleSegLen_le ht.le u ω
  have hL_nn : 0 ≤ yuleSegLen t u ω := yuleSegLen_nonneg t u ω
  dsimp only [yuleNodeCompact]; rw [ite_eq_left hb, yuleNodeSeg_def, ite_eq_left hb,
    NonemptyCompacts.coe_map, NonemptyCompacts.coe_prod]
  ext y; simp only [mem_image, mem_prod, SetLike.mem_coe, NonemptyCompacts.mem_singleton,
    mem_Icc, min_eq_left hL_le]
  constructor
  · rintro ⟨⟨_, θ⟩, ⟨rfl, ⟨hθ0, hθ1⟩⟩, rfl⟩
    rw [min_eq_left hθ1, max_eq_left hθ0]
    exact ⟨θ * yuleSegLen t u ω, ⟨mul_nonneg hθ0 hL_nn, mul_le_of_le_one_left hL_nn hθ1⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    rcases eq_or_lt_of_le hL_nn with h0 | hpos
    · refine ⟨⟨_, 0⟩, ⟨rfl, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
      simp [← h0, le_antisymm (hs.2.trans_eq h0.symm) hs.1]
    · have hdiv0 : 0 ≤ s / yuleSegLen t u ω := div_nonneg hs.1 hpos.le
      have hdiv1 : s / yuleSegLen t u ω ≤ 1 := (div_le_one hpos).mpr hs.2
      refine ⟨⟨_, s / yuleSegLen t u ω⟩, ⟨rfl, ⟨hdiv0, hdiv1⟩⟩, ?_⟩
      dsimp; rw [min_eq_left hdiv1, max_eq_left hdiv0, div_mul_cancel₀ _ hpos.ne']

private lemma measurable_yuleNodeCompact {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    (u : List Bool) : Measurable (yuleNodeCompact x t u) := by
  classical
  have : CompactSpace (Icc (0 : ℝ) (max t 0)) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let clamp : ℝ → Icc (0 : ℝ) 1 := fun r ↦
    ⟨max (min r 1) 0, le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
  have hclamp_uc : UniformContinuous clamp :=
    UniformContinuous.subtype_mk (((LipschitzWith.id.min (LipschitzWith.const 1)).max
      (LipschitzWith.const 0)).uniformContinuous) _
  let ψ : (Icc (0 : ℝ) (max t 0) × closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) × Icc (0 : ℝ) 1 →
      EuclideanSpace ℝ (Fin D) := fun q ↦ (q.2.1 * q.1.1.1) • q.1.2.1
  have hψ_uc : UniformContinuous ψ := CompactSpace.uniformContinuous_of_continuous (by fun_prop)
  let φ : (EuclideanSpace ℝ (Fin D) ×
      (Icc (0 : ℝ) (max t 0) × closedBall (0 : EuclideanSpace ℝ (Fin D)) 1)) × ℝ →
      EuclideanSpace ℝ (Fin D) := fun z ↦ z.1.1 + ψ (z.1.2, clamp z.2)
  have hφ_uc : UniformContinuous φ :=
    (uniformContinuous_fst.comp uniformContinuous_fst).add
      (hψ_uc.comp ((uniformContinuous_snd.comp uniformContinuous_fst).prodMk
        (hclamp_uc.comp uniformContinuous_snd)))
  unfold yuleNodeCompact
  refine Measurable.ite (measurableSet_le (measurable_yuleBirthTime u) measurable_const) ?_
    measurable_const
  let I01 : NonemptyCompacts ℝ := ⟨⟨Icc 0 1, isCompact_Icc⟩, nonempty_Icc.mpr zero_le_one⟩
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin D) ×
      (Icc (0 : ℝ) (max t 0) × closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) ↦
      (({p} : NonemptyCompacts _) ×ˢ I01).map φ hφ_uc.continuous) :=
    hφ_uc.nonemptyCompacts_map.continuous.comp
      ((NonemptyCompacts.uniformContinuous_singleton.prod_nonemptyCompacts
        uniformContinuous_const).continuous)
  refine hcont.measurable.comp ((measurable_yuleBirthPos x u).prodMk ?_)
  refine (Measurable.subtype_mk ((measurable_yuleSegLen t u).min measurable_const)).prodMk ?_
  exact Measurable.subtype_mk (measurable_subtype_coe.comp (measurable_snd.comp
    (measurable_pi_apply u)))

private def yuleTreeCompactApprox {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    ℕ → YuleSampleSpace D → NonemptyCompacts (EuclideanSpace ℝ (Fin D))
  | 0, _ => {x}
  | n + 1, ω => yuleTreeCompactApprox x t n ω ⊔
      match Encodable.decode (α := List Bool) n with
      | some u => yuleNodeCompact x t u ω
      | none => {x}

private lemma measurable_yuleTreeCompactApprox {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    (n : ℕ) : Measurable (yuleTreeCompactApprox x t n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine NonemptyCompacts.uniformContinuous_sup.continuous.measurable.comp (ih.prodMk ?_)
    cases Encodable.decode (α := List Bool) n with
    | none => exact measurable_const
    | some u => exact measurable_yuleNodeCompact x t u

private lemma coe_yuleTreeCompactApprox_mono {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    (ω : YuleSampleSpace D) :
    Monotone (fun n ↦ (yuleTreeCompactApprox x t n ω : Set (EuclideanSpace ℝ (Fin D)))) :=
  monotone_nat_of_le_succ fun n ↦ by simp [yuleTreeCompactApprox, NonemptyCompacts.coe_sup]

private lemma iUnion_coe_yuleTreeCompactApprox {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    (ω : YuleSampleSpace D) :
    (⋃ n : ℕ, (yuleTreeCompactApprox x t n ω : Set (EuclideanSpace ℝ (Fin D)))) =
      yuleTreeSet x t ω := by
  ext y; constructor
  · rintro ⟨_, ⟨n, rfl⟩, hy⟩; induction n with
    | zero =>
      simp only [yuleTreeCompactApprox, SetLike.mem_coe, NonemptyCompacts.mem_singleton] at hy
      exact hy ▸ mem_yuleTreeSet_self x t ω
    | succ n ih =>
      simp only [yuleTreeCompactApprox, NonemptyCompacts.coe_sup, mem_union] at hy
      rcases hy with hy | hy; · exact ih hy
      cases hdec : Encodable.decode (α := List Bool) n with
      | none =>
        rw [hdec] at hy
        simp only [SetLike.mem_coe, NonemptyCompacts.mem_singleton] at hy
        exact hy ▸ mem_yuleTreeSet_self x t ω
      | some u =>
        rw [hdec] at hy
        by_cases hb : yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0)
        · rw [coe_yuleNodeCompact_of_le x t u hb] at hy
          exact subset_yuleTreeSet_yuleNodeSeg x t u ω hy
        · dsimp only [yuleNodeCompact] at hy; rw [ite_eq_right hb] at hy
          simp only [SetLike.mem_coe, NonemptyCompacts.mem_singleton] at hy
          exact hy ▸ mem_yuleTreeSet_self x t ω
  · rintro (hyx | hy); · exact mem_iUnion.mpr ⟨0, by simp [yuleTreeCompactApprox, hyx]⟩
    rcases mem_iUnion.mp hy with ⟨u, hu⟩
    have hb : yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0) := by
      by_contra hnot; rw [yuleNodeSeg_def, ite_eq_right hnot] at hu; exact Set.notMem_empty y hu
    refine mem_iUnion.mpr ⟨Encodable.encode u + 1, ?_⟩
    simp only [yuleTreeCompactApprox, NonemptyCompacts.coe_sup, Encodable.encodek, mem_union]
    exact Or.inr ((coe_yuleNodeCompact_of_le x t u hb).symm ▸ hu)

/-- `yuleTreeCompact x t` is Borel measurable into `NonemptyCompacts (EuclideanSpace ℝ (Fin D))`. -/
@[fun_prop] theorem measurable_yuleTreeCompact {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    Measurable (yuleTreeCompact x t) := by
  refine measurable_of_tendsto_metrizable (measurable_yuleTreeCompactApprox x t)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ := ε / 4; have hδ : 0 < δ := by positivity
  let K := yuleTreeCompact x t ω
  obtain ⟨F, hFK, hFfin, hFcov⟩ := K.isCompact.elim_finite_subcover_image
    (fun z _ ↦ isOpen_ball) (fun z hz ↦ mem_iUnion₂.mpr ⟨z, hz, mem_ball_self hδ⟩)
  classical
  let F' := hFfin.toFinset
  have hex : ∀ z ∈ F', ∃ n : ℕ, ∃ w ∈ (yuleTreeCompactApprox x t n ω : Set _), dist w z < δ := by
    intro z hz
    have hz_cl : z ∈ closure (⋃ n : ℕ, (yuleTreeCompactApprox x t n ω : Set _)) := by
      rw [iUnion_coe_yuleTreeCompactApprox]; exact hFK (hFfin.mem_toFinset.mp hz)
    rcases Metric.mem_closure_iff.mp hz_cl δ hδ with ⟨w, hw, hwz⟩
    rcases mem_iUnion.mp hw with ⟨n, hn⟩; exact ⟨n, w, hn, by rwa [dist_comm]⟩
  choose nOf wOf hwOf hdistOf using hex
  refine ⟨F'.attach.sup (fun z ↦ nOf z.1 z.2), fun n hn ↦ ?_⟩
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  have hsub : (yuleTreeCompactApprox x t n ω : Set (EuclideanSpace ℝ (Fin D))) ⊆ (K : Set _) :=
    subset_trans (subset_iUnion
      (fun m ↦ (yuleTreeCompactApprox x t m ω : Set (EuclideanSpace ℝ (Fin D)))) n)
      (by rw [iUnion_coe_yuleTreeCompactApprox]; exact subset_closure)
  refine (hausdorffDist_le_of_infDist (half_pos hε).le ?_ ?_).trans_lt (half_lt_self hε)
  · exact fun a ha ↦ (infDist_le_dist_of_mem (hsub ha)).trans (by simp [(half_pos hε).le])
  · intro y hy; rcases mem_iUnion₂.mp (hFcov hy) with ⟨z, hzF, hyz⟩
    have hzF' : z ∈ F' := hFfin.mem_toFinset.mpr hzF
    have hle_n : nOf z hzF' ≤ n := (Finset.le_sup (f := fun q : {q // q ∈ F'} ↦ nOf q.1 q.2)
      (Finset.mem_attach F' ⟨z, hzF'⟩)).trans hn
    calc infDist y (yuleTreeCompactApprox x t n ω : Set _)
        ≤ dist y (wOf z hzF') :=
          infDist_le_dist_of_mem (coe_yuleTreeCompactApprox_mono x t ω hle_n (hwOf z hzF'))
      _ ≤ dist y z + dist z (wOf z hzF') := dist_triangle y z _
      _ ≤ δ + δ := add_le_add (mem_ball.mp hyz).le (by rw [dist_comm]; exact (hdistOf z hzF').le)
      _ = ε / 2 := by dsimp [δ]; ring

@[fun_prop] theorem aemeasurable_yuleTreeCompact {D : ℕ} (x : EuclideanSpace ℝ (Fin D))
    (t lam : ℝ) : AEMeasurable (yuleTreeCompact x t) (yuleMeasure D lam) :=
  (measurable_yuleTreeCompact x t).aemeasurable

/-- Measurability of `ω ↦ Metric.infDist y (yuleTreeSet x t ω)`. -/
@[fun_prop] theorem measurable_infDist_yuleTreeSet {D : ℕ} (x y : EuclideanSpace ℝ (Fin D))
    (t : ℝ) : Measurable (fun ω : YuleSampleSpace D ↦ infDist y (yuleTreeSet x t ω)) := by
  have heq : (fun ω : YuleSampleSpace D ↦ infDist y (yuleTreeSet x t ω)) =
      (fun K : NonemptyCompacts (EuclideanSpace ℝ (Fin D)) ↦ infDist y (K : Set _)) ∘
        yuleTreeCompact x t := by ext ω; simp [Function.comp_apply, infDist_closure]
  rw [heq]
  exact (NonemptyCompacts.lipschitz_infDist_const (x := y)).continuous.measurable.comp
    (measurable_yuleTreeCompact x t)

/-- Set $\mathcal{S}^x(t)$ of branching points of $\mathcal{T}^x(t)$: spatial positions where a node
splits strictly before `max t 0`. -/
@[expose] def yuleBranchingPoints {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    (ω : YuleSampleSpace D) : Set (EuclideanSpace ℝ (Fin D)) :=
  {p | ∃ u : List Bool,
    yuleSplitTime u ω < ENNReal.ofReal (max t 0) ∧ p = yuleBirthPos x (u ++ [false]) ω}

theorem yuleBranchingPoints_def {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    (ω : YuleSampleSpace D) :
    yuleBranchingPoints x t ω = {p | ∃ u : List Bool,
      yuleSplitTime u ω < ENNReal.ofReal (max t 0) ∧ p = yuleBirthPos x (u ++ [false]) ω} := rfl

@[simp, grind =] theorem mem_yuleBranchingPoints_iff {D : ℕ} {x p : EuclideanSpace ℝ (Fin D)}
    {t : ℝ} {ω : YuleSampleSpace D} :
    p ∈ yuleBranchingPoints x t ω ↔
      ∃ u : List Bool, yuleSplitTime u ω < ENNReal.ofReal (max t 0) ∧
        p = yuleBirthPos x (u ++ [false]) ω := Iff.rfl

@[simp, grind =] theorem yuleBranchingPoints_of_nonpos {D : ℕ} (x : EuclideanSpace ℝ (Fin D))
    {t : ℝ} (ht : t ≤ 0) (ω : YuleSampleSpace D) : yuleBranchingPoints x t ω = ∅ := by
  ext p; simp [max_eq_right ht]

/-- Every branching point of $\mathcal{T}^x(t)$ belongs to `yuleTreeSet x t ω`. -/
theorem yuleBranchingPoints_subset_yuleTreeSet {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    (ω : YuleSampleSpace D) : yuleBranchingPoints x t ω ⊆ yuleTreeSet x t ω := by
  rintro _ ⟨u, hsplit, rfl⟩
  have ht : 0 < t := by
    by_contra hle; simp [max_eq_right (not_lt.mp hle)] at hsplit
  have hbu : yuleBirthTime u ω ≤ ENNReal.ofReal (max t 0) :=
    (le_self_add : yuleBirthTime u ω ≤ yuleSplitTime u ω).trans hsplit.le
  refine subset_yuleTreeSet_yuleNodeSeg x t u ω ?_
  rw [yuleNodeSeg_def, ite_eq_left hbu, max_eq_left ht.le] at *
  refine ⟨((ω u).1).toReal, ⟨ENNReal.toReal_nonneg, ?_⟩, by simp [yuleBirthPos, add_assoc]⟩
  rw [yuleSegLen_of_pos ht, min_eq_right hsplit.le, yuleSplitTime_def,
    ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbu)]

end TreeGeometry

end Papers.arxiv_2312_05182
