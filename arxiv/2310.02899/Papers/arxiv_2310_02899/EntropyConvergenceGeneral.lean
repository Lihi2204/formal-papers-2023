module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Koskinen, "Infinite volume Gibbs
   states of the generalized mean-field orthoplicial model", arXiv:2310.02899 (v1),
   https://arxiv.org/abs/2310.02899v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LogConcave
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Convex.FenchelMoreau

import PaperLib.Analysis.Convex.FiniteDimConvergence
import PaperLib.Analysis.Convex.LocallyUniformCompactness
import PaperLib.Optimization.VariationalAnalysis.EssentialSmoothness
import PaperLib.Probability.LargeDeviations.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import Papers.arxiv_2310_02899.MultiDimGartnerEllis
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Data.EReal.Operations

/-!
# General Finite-Dimensional Log-Concave Entropy Convergence Theorem

Formalizes Theorem `thm:entropy convergence` (`main.tex:310-331`, `978-1053`) of
`arXiv:2310.02899v1` on `EuclideanSpace ℝ (Fin d)` via exponential tilting, the finite-dimensional
Gärtner–Ellis large deviation principle (`hasLDP_gartnerEllis`), cross-polytope equicontinuity and
diagonal subsequence extraction, and Laplace asymptotics on continuity balls, proved under standard
Lean axioms.

## Main declarations

- Variational representation: `neg_fenchelConjugate_toReal_eq_sInf`,
  `neg_fenchelConjugate_toReal_eq_sInf_mem`.
- Eventually-log-concave entropy convergence (`n₀ ≤ n`):
  `tendsto_entropy_of_logConcave_eventually`,
  `tendstoUniformlyOn_entropy_of_logConcave_eventually`,
  `tendsto_sup_abs_entropy_of_logConcave_eventually`.
- Headline entropy convergence (`1 ≤ n`, `main.tex:310-331`):
  `tendstoUniformlyOn_entropy_of_logConcave`,
  `tendsto_sup_abs_entropy_of_logConcave`.

## Source correspondence

Read against `main.tex` (`arXiv:2310.02899v1`):

- `thm:entropy convergence` (`main.tex:310-331`, `978-1053`):
  `tendstoUniformlyOn_entropy_of_logConcave_eventually`,
  `tendstoUniformlyOn_entropy_of_logConcave`, `tendsto_sup_abs_entropy_of_logConcave`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2310_02899

/-! ### Measure Scaling, Positivity, and Measurability on `EuclideanSpace ℝ (Fin d)` -/

section MeasureAndMeasurability

private lemma measurePreserving_smul_euclideanSpace {d : ℕ} {c : ℝ} (hc : 0 < c) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x)
      (ENNReal.ofReal (c ^ d) • (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨(continuous_const_smul c).measurable, Measure.ext fun s hs ↦ ?_⟩
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) ⁻¹' s = c⁻¹ • s := by
    ext x
    simp only [mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc.ne'), inv_inv]
  rw [Measure.map_apply (continuous_const_smul c).measurable hs, smul_apply, smul_eq_mul,
    hpre, Measure.addHaar_smul volume c⁻¹ s, show Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d
      by simp]
  have hpos : 0 < c ^ d := pow_pos hc d
  rw [inv_pow, abs_of_pos (inv_pos.mpr hpos), ← mul_assoc, ← ENNReal.ofReal_mul hpos.le,
    mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

private lemma setLIntegral_smul_euclideanSpace {d : ℕ} {c : ℝ} (hc : 0 < c)
    (S : Set (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ X in c • S, g X ∂volume = ENNReal.ofReal (c ^ d) * ∫⁻ x in S, g (c • x) ∂volume := by
  let T : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ c • x
      invFun := fun x ↦ c⁻¹ • x
      left_inv := fun x ↦ by simp [smul_smul, hc.ne']
      right_inv := fun x ↦ by simp [smul_smul, hc.ne']
      continuous_toFun := continuous_const_smul c
      continuous_invFun := continuous_const_smul c⁻¹ }
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) ⁻¹' (c • S) = S := by
    ext x; exact Set.smul_mem_smul_set_iff₀ (A := S) (x := x) hc.ne'
  have hmp := (measurePreserving_smul_euclideanSpace hc).setLIntegral_comp_preimage_emb
    T.toMeasurableEquiv.measurableEmbedding g (c • S)
  rw [hpre, Measure.restrict_smul, lintegral_smul_measure] at hmp
  exact hmp.symm

private lemma measurable_indicator_of_isOpen_continuousOn {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {U : Set E} (hU : IsOpen U) {g : E → ℝ}
    (hg : ContinuousOn g U) : Measurable (U.indicator g) := by
  classical
  refine measurable_of_isOpen fun s hs ↦ ?_
  have hpre : U.indicator g ⁻¹' s = (U ∩ g ⁻¹' s) ∪ (if (0 : ℝ) ∈ s then Uᶜ else ∅) := by
    ext x; by_cases hx : x ∈ U <;> simp [hx]
  have hopen : IsOpen (U ∩ g ⁻¹' s) := isOpen_iff_mem_nhds.mpr fun x ⟨hxU, hxs⟩ ↦
    inter_mem (hU.mem_nhds hxU)
      ((hg.continuousAt (hU.mem_nhds hxU)).preimage_mem_nhds (hs.mem_nhds hxs))
  rw [hpre]
  exact hopen.measurableSet.union (by split_ifs; exacts [hU.isClosed_compl.measurableSet, .empty])

private lemma continuousOn_logConcave {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) {g : E → ℝ}
    (hg : Convex.LogConcaveOn U g) : ContinuousOn g U := by
  have h := hg.concaveOn_log.neg.continuousOn_interior
  rw [hU.interior_eq] at h
  exact (Real.continuous_exp.comp_continuousOn h.neg).congr fun x hx ↦ by
    simp only [Function.comp_apply, neg_neg]
    exact (Real.exp_log (hg.pos hx)).symm

private lemma setLIntegral_ofReal_pos_of_isOpen {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hU_ne : U.Nonempty) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : ContinuousOn g U) (hg_pos : ∀ x ∈ U, 0 < g x) :
    0 < ∫⁻ x in U, ENNReal.ofReal (g x) ∂volume := by
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx₀)
    ((hg_cont.continuousAt (hU.mem_nhds hx₀)).preimage_mem_nhds
      (Ioi_mem_nhds (half_lt_self (hg_pos x₀ hx₀)))))
  have hle : ENNReal.ofReal (g x₀ / 2) * volume (ball x₀ r) ≤
      ∫⁻ x in U, ENNReal.ofReal (g x) ∂volume :=
    (setLIntegral_const (ball x₀ r) _).symm.trans_le ((setLIntegral_mono' isOpen_ball.measurableSet
      fun x hx ↦ ENNReal.ofReal_le_ofReal (hball hx).2.le).trans
      (lintegral_mono_set fun x hx ↦ (hball hx).1))
  exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos (hg_pos x₀ hx₀))).ne'
    (Metric.measure_ball_pos volume x₀ hr).ne').trans_le hle

end MeasureAndMeasurability

/-! ### Tilted Functional, Variational Conjugate, and Rate Continuity -/

section TiltingAndVariational

private lemma toENNReal_eq_ofReal_toReal {x : EReal} (hx0 : 0 ≤ x) (hx_top : x ≠ ⊤) :
    x.toENNReal = ENNReal.ofReal x.toReal := by
  have hx_bot : x ≠ ⊥ := fun hb ↦ by rw [hb] at hx0; exact not_le.mpr (EReal.bot_lt_coe 0) hx0
  conv_lhs =>
    rw [← EReal.coe_toReal hx_top hx_bot, ← max_eq_left (EReal.toReal_nonneg hx0),
      ← EReal.coe_ennreal_ofReal, EReal.toENNReal_coe]

private lemma shift_inGamma0 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} (hf : VariationalAnalysis.InGamma0 f) {t₀ : E} (ht₀_top : f t₀ ≠ ⊤) :
    VariationalAnalysis.InGamma0 (fun t : E ↦ f (t₀ - t) - f t₀) := by
  set r₀ : ℝ := (f t₀).toReal
  have ht₀_eq : f t₀ = (r₀ : EReal) := (EReal.coe_toReal ht₀_top (hf.ne_bot t₀)).symm
  rw [VariationalAnalysis.inGamma0_iff, VariationalAnalysis.isProperPotential_iff]
  refine ⟨⟨fun t ↦ by
      rw [ht₀_eq]; have hfb := hf.ne_bot (t₀ - t)
      induction hfu : f (t₀ - t) <;> simp_all [← EReal.coe_sub],
    ⟨0, by rw [sub_zero, ht₀_eq, ← EReal.coe_sub, sub_self]; simp⟩⟩, ?_, ?_⟩
  · refine lowerSemicontinuous_iff_isClosed_preimage.mpr fun a ↦ ?_
    have hpre : (fun t : E ↦ f (t₀ - t) - f t₀) ⁻¹' Iic a =
        (fun t : E ↦ t₀ - t) ⁻¹' (f ⁻¹' Iic (a + (r₀ : EReal))) := by
      ext t; simp only [mem_preimage, mem_Iic, ht₀_eq]
      exact EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot r₀)) (Or.inl (EReal.coe_ne_top r₀))
    rw [hpre]
    exact (hf.lowerSemicontinuous.isClosed_preimage (a + (r₀ : EReal))).preimage
      (continuous_const.sub continuous_id)
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, ht₀_eq] at hp₁ hp₂ ⊢
    rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot r₀)) (Or.inl (EReal.coe_ne_top r₀)),
      ← EReal.coe_add] at hp₁ hp₂ ⊢
    have hp₁' : (t₀ - p₁.1, p₁.2 + r₀) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := hp₁
    have hp₂' : (t₀ - p₂.1, p₂.2 + r₀) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := hp₂
    have hle := hf.convex_epigraph hp₁' hp₂' ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hle
    have hx : a • (t₀ - p₁.1) + b • (t₀ - p₂.1) = t₀ - (a • p₁.1 + b • p₂.1) := by
      calc a • (t₀ - p₁.1) + b • (t₀ - p₂.1)
          = (a + b) • t₀ - (a • p₁.1 + b • p₂.1) := by module
        _ = t₀ - (a • p₁.1 + b • p₂.1) := by rw [hab, one_smul]
    have hy : a * (p₁.2 + r₀) + b * (p₂.2 + r₀) = a * p₁.2 + b * p₂.2 + r₀ := by
      linear_combination r₀ * hab
    rwa [hx, hy] at hle

private lemma shift_zero_mem_interior {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} (hf : VariationalAnalysis.InGamma0 f) {t₀ : E}
    (ht₀_int : t₀ ∈ interior {t : E | f t ≠ ⊤}) :
    (0 : E) ∈ interior {t : E | f (t₀ - t) - f t₀ ≠ ⊤} := by
  set r₀ : ℝ := (f t₀).toReal
  have ht₀_eq : f t₀ = (r₀ : EReal) :=
    (EReal.coe_toReal (interior_subset ht₀_int) (hf.ne_bot t₀)).symm
  have heq : {t : E | f (t₀ - t) - f t₀ ≠ ⊤} = (fun t : E ↦ t₀ - t) ⁻¹' {z : E | f z ≠ ⊤} := by
    ext t; simp only [mem_ofPred_eq, mem_preimage, ht₀_eq]
    induction f (t₀ - t) <;> simp [← EReal.coe_sub]
  rw [heq]
  exact (interior_maximal (preimage_mono interior_subset)
    (isOpen_interior.preimage (continuous_const.sub continuous_id))) (by simpa using ht₀_int)

private lemma mem_subdifferential_shift_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} {t₀ : E} (ht₀_top : f t₀ ≠ ⊤) (ht₀_bot : f t₀ ≠ ⊥)
    (t y : E) :
    y ∈ TauCeti.subdifferential (innerₗ E) (fun u : E ↦ f (t₀ - u) - f t₀) t ↔
      -y ∈ TauCeti.subdifferential (innerₗ E) f (t₀ - t) := by
  set r₀ : ℝ := (f t₀).toReal
  have ht₀_eq : f t₀ = (r₀ : EReal) := (EReal.coe_toReal ht₀_top ht₀_bot).symm
  rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
  have hne : ∀ u : EReal, u - (r₀ : EReal) ≠ ⊥ ∧ u - (r₀ : EReal) ≠ ⊤ ↔ u ≠ ⊥ ∧ u ≠ ⊤ := fun u ↦ by
    induction u <;> simp [← EReal.coe_sub]
  have hineq : ∀ a b : EReal, ∀ c : ℝ,
      a - (r₀ : EReal) + (c : EReal) ≤ b - (r₀ : EReal) ↔ a + (c : EReal) ≤ b := fun a b c ↦ by
    induction a with
    | bot => induction b <;> simp [← EReal.coe_sub]
    | top => induction b <;> simp [← EReal.coe_sub]
    | coe a =>
      induction b with
      | bot => simp [← EReal.coe_sub]
      | top => simp [← EReal.coe_sub]
      | coe b =>
        simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        constructor <;> intro h <;> linarith
  simp only [← and_assoc, ht₀_eq, hne, innerₗ_apply_apply, and_congr_right_iff]
  intro _
  refine ⟨fun h x' ↦ ?_, fun h t' ↦ ?_⟩
  · have h' := h (t₀ - x')
    rw [sub_sub_cancel, show (t₀ - x') - t = -(x' - (t₀ - t)) by abel, inner_neg_left,
      ← inner_neg_right] at h'
    exact (hineq (f (t₀ - t)) (f x') ⟪x' - (t₀ - t), -y⟫_ℝ).mp h'
  · have h' := h (t₀ - t')
    rw [show t' - t = -((t₀ - t') - (t₀ - t)) by abel, inner_neg_left, ← inner_neg_right]
    exact (hineq (f (t₀ - t)) (f (t₀ - t')) ⟪(t₀ - t') - (t₀ - t), -y⟫_ℝ).mpr h'

private lemma shift_isEssentiallySmooth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hs : VariationalAnalysis.IsEssentiallySmooth f) {t₀ : E}
    (ht₀_int : t₀ ∈ interior {t : E | f t ≠ ⊤}) :
    VariationalAnalysis.IsEssentiallySmooth (fun t : E ↦ f (t₀ - t) - f t₀) := by
  refine ⟨⟨0, shift_zero_mem_interior hf ht₀_int⟩, fun t y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  rw [mem_subdifferential_shift_iff (interior_subset ht₀_int) (hf.ne_bot t₀)] at hy₁ hy₂
  exact neg_injective (hs.isAtMostSingleValued_subdifferential (t₀ - t) hy₁ hy₂)

private lemma fenchelConjugate_shift_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} {t₀ : E} (ht₀_top : f t₀ ≠ ⊤) (ht₀_bot : f t₀ ≠ ⊥)
    (x : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun t : E ↦ f (t₀ - t) - f t₀) x =
      ((⟪t₀, x⟫_ℝ + (f t₀).toReal : ℝ) : EReal) +
        TauCeti.fenchelConjugate (innerₗ E) f (-x) := by
  set r₀ : ℝ := (f t₀).toReal
  have ht₀_eq : f t₀ = (r₀ : EReal) := (EReal.coe_toReal ht₀_top ht₀_bot).symm
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
  have hcomp :
      (⨆ t : E, ((innerₗ E t x : EReal) - (f (t₀ - t) - f t₀))) =
        ⨆ u : E, ((innerₗ E u (-x) : EReal) - f u - ((-(⟪t₀, x⟫_ℝ + r₀) : ℝ) : EReal)) := by
    rw [← (Equiv.subLeft t₀).iSup_comp
      (g := fun t : E ↦ ((innerₗ E t x : EReal) - (f (t₀ - t) - f t₀)))]
    refine iSup_congr fun u ↦ ?_
    change ((⟪t₀ - u, x⟫_ℝ : ℝ) : EReal) - (f (t₀ - (t₀ - u)) - f t₀) = _
    rw [sub_sub_cancel, ht₀_eq, inner_sub_left, innerₗ_apply_apply, inner_neg_right]
    induction f u with
    | bot => simp [-EReal.coe_sub, -EReal.coe_add, -EReal.coe_neg]
    | top => simp [-EReal.coe_sub, -EReal.coe_add, -EReal.coe_neg]
    | coe a =>
      simp only [← EReal.coe_sub]
      congr 1; ring
  rw [hcomp, EReal.iSup_sub_coe, sub_eq_add_neg, EReal.coe_neg, neg_neg, add_comm]

private lemma fenchelConjugate_ne_top_of_mem_image_neg_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hs : VariationalAnalysis.IsEssentiallySmooth f)
    {B C : Set E} (hB_sub : B ⊆ interior {t : E | f t ≠ ⊤})
    (himg : (fun z ↦ -gradient (fun w ↦ (f w).toReal) z) '' B = C) {x : E} (hx : x ∈ C) :
    TauCeti.fenchelConjugate (innerₗ E) f (-x) ≠ ⊤ := by
  rw [← himg] at hx
  obtain ⟨z, hzB, rfl⟩ := hx
  obtain ⟨w, hw_sub, hw_grad⟩ := hs.hasGradientAt_toReal_of_mem_interior hf (hB_sub hzB)
  have hmem : -(-gradient (fun u ↦ (f u).toReal) z) ∈ TauCeti.subdifferential (innerₗ E) f z := by
    rw [neg_neg, hw_grad.gradient, hw_sub]; exact mem_singleton w
  exact TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ E) hmem

private lemma continuousOn_legendreRate_shift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hs : VariationalAnalysis.IsEssentiallySmooth f)
    {B C : Set E} (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    (hB_sub : B ⊆ interior {t : E | f t ≠ ⊤})
    (himg : (fun z ↦ -gradient (fun w ↦ (f w).toReal) z) '' B = C) {t₀ : E} (ht₀B : t₀ ∈ B) :
    let Λ : E → EReal := fun t ↦ f (t₀ - t) - f t₀
    ContinuousOn (legendreRate Λ) C ∧
      ContinuousOn (fun x ↦ (TauCeti.fenchelConjugate (innerₗ E) Λ x).toReal) C := by
  intro Λ
  have ht₀_top : f t₀ ≠ ⊤ := interior_subset (hB_sub ht₀B)
  have ht₀_bot : f t₀ ≠ ⊥ := hf.ne_bot t₀
  have hΛ0 : Λ 0 = 0 := by
    dsimp [Λ]; rw [sub_zero, ← EReal.coe_toReal ht₀_top ht₀_bot, ← EReal.coe_sub, sub_self]; rfl
  have hΛ_ne_bot : ∀ x : E, TauCeti.fenchelConjugate (innerₗ E) Λ x ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E) (by rw [hΛ0]; exact EReal.zero_ne_top)
  have hΛ_ne_top : ∀ x ∈ C, TauCeti.fenchelConjugate (innerₗ E) Λ x ≠ ⊤ := fun x hx ↦ by
    dsimp [Λ]; rw [fenchelConjugate_shift_neg ht₀_top ht₀_bot x]
    exact EReal.add_ne_top (EReal.coe_ne_top _)
      (fenchelConjugate_ne_top_of_mem_image_neg_grad hf hs hB_sub himg hx)
  have hΛ_conv : ConvexOn ℝ C (fun x ↦ (TauCeti.fenchelConjugate (innerₗ E) Λ x).toReal) :=
    (TauCeti.convexOn_toReal (TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) Λ)
      hΛ_ne_bot).subset (fun x hx ↦ hΛ_ne_top x hx) hC_conv
  have hΛ_cont : ContinuousOn (fun x ↦ (TauCeti.fenchelConjugate (innerₗ E) Λ x).toReal) C := by
    have h := hΛ_conv.continuousOn_interior; rwa [hC_open.interior_eq] at h
  refine ⟨(ENNReal.continuous_ofReal.comp_continuousOn hΛ_cont).congr fun x hx ↦ ?_, hΛ_cont⟩
  rw [legendreRate_apply,
    toENNReal_eq_ofReal_toReal (nonneg_fenchelConjugate_of_zero hΛ0 x) (hΛ_ne_top x hx)]
  rfl

/-- Variational infimum representation of `-(f*(-x)).toReal` over the full space `E` for
`f ∈ Γ₀(E)` (`main.tex:328, 1004`). -/
theorem neg_fenchelConjugate_toReal_eq_sInf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} (hf : VariationalAnalysis.InGamma0 f)
    {x : E} (hx : TauCeti.fenchelConjugate (innerₗ E) f (-x) ≠ ⊤) :
    -(TauCeti.fenchelConjugate (innerₗ E) f (-x)).toReal =
      sInf {r : ℝ | ∃ t : E, f t ≠ ⊤ ∧ r = ⟪t, x⟫_ℝ + (f t).toReal} := by
  let S : Set ℝ := {r : ℝ | ∃ t : E, f t ≠ ⊤ ∧ r = ⟪t, x⟫_ℝ + (f t).toReal}
  obtain ⟨t₀, ht₀⟩ := (VariationalAnalysis.isProperPotential_iff.mp hf.isProperPotential).2
  have hf_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ E) ht₀ (-x)
  have hlb : ∀ r ∈ S, -(TauCeti.fenchelConjugate (innerₗ E) f (-x)).toReal ≤ r := by
    rintro r ⟨t, ht, rfl⟩
    have hle := TauCeti.le_toReal_add_toReal_fenchelConjugate (B := innerₗ E) ht hx
    rw [innerₗ_apply_apply, inner_neg_right] at hle; linarith
  have hub : TauCeti.fenchelConjugate (innerₗ E) f (-x) ≤ ((-(sInf S) : ℝ) : EReal) := by
    refine TauCeti.fenchelConjugate_le (innerₗ E) fun t ↦ ?_
    by_cases ht : f t = ⊤
    · rw [ht, EReal.sub_top]; exact bot_le
    · rw [innerₗ_apply_apply, inner_neg_right, ← EReal.coe_toReal ht (hf.ne_bot t),
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [csInf_le ⟨_, hlb⟩ ⟨t, ht, rfl⟩]
  rw [← EReal.coe_toReal hx hf_bot, EReal.coe_le_coe_iff] at hub
  exact le_antisymm (le_csInf ⟨⟪t₀, x⟫_ℝ + (f t₀).toReal, t₀, ht₀, rfl⟩ hlb) (by linarith)

/-- Variational infimum representation restricted to `B` when `x ∈ (-∇f) '' B`. -/
theorem neg_fenchelConjugate_toReal_eq_sInf_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hs : VariationalAnalysis.IsEssentiallySmooth f)
    {B C : Set E} (hB_sub : B ⊆ interior {t : E | f t ≠ ⊤})
    (himg : (fun z ↦ -gradient (fun w ↦ (f w).toReal) z) '' B = C)
    {x : E} (hx : x ∈ C) :
    -(TauCeti.fenchelConjugate (innerₗ E) f (-x)).toReal =
      sInf {r : ℝ | ∃ t ∈ B, r = ⟪t, x⟫_ℝ + (f t).toReal} := by
  let S : Set ℝ := {r : ℝ | ∃ t ∈ B, r = ⟪t, x⟫_ℝ + (f t).toReal}
  rw [← himg] at hx
  obtain ⟨t₀, ht₀B, hgrad_eq⟩ := hx
  obtain ⟨w, hw_sub, hw_grad⟩ := hs.hasGradientAt_toReal_of_mem_interior hf (hB_sub ht₀B)
  have hmem : -x ∈ TauCeti.subdifferential (innerₗ E) f t₀ := by
    rw [← hgrad_eq, neg_neg, hw_grad.gradient, hw_sub]; exact mem_singleton w
  have hconj_top := TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ E) hmem
  have hval : -(TauCeti.fenchelConjugate (innerₗ E) f (-x)).toReal = ⟪t₀, x⟫_ℝ + (f t₀).toReal := by
    have h1 := TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hmem
    rw [innerₗ_apply_apply, inner_neg_right,
      ← EReal.coe_toReal (interior_subset (hB_sub ht₀B)) (hf.ne_bot t₀), ← EReal.coe_sub] at h1
    rw [h1, EReal.toReal_coe]; ring
  have hlb : ∀ r ∈ S, ⟪t₀, x⟫_ℝ + (f t₀).toReal ≤ r := by
    rintro r ⟨t, htB, rfl⟩
    have hle := TauCeti.le_toReal_add_toReal_fenchelConjugate (B := innerₗ E)
      (interior_subset (hB_sub htB)) hconj_top
    rw [innerₗ_apply_apply, inner_neg_right] at hle; linarith [hval]
  rw [hval]
  exact le_antisymm (le_csInf ⟨⟪t₀, x⟫_ℝ + (f t₀).toReal, t₀, ht₀B, rfl⟩ hlb)
    (csInf_le ⟨_, hlb⟩ ⟨t₀, ht₀B, rfl⟩)

end TiltingAndVariational

/-! ### Cross-Polytope Equicontinuity and Subsequence Compactness -/

section DenseCompactness

private lemma abs_le_ball_of_crossPolytope {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC_open : IsOpen C) {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_conv : ∀ᶠ k in atTop, ConvexOn ℝ C (u k))
    (hu_bdd : ∀ x ∈ C, BddAbove (Set.range fun k : ℕ ↦ |u k x|))
    (x₀ : EuclideanSpace ℝ (Fin d)) (hx₀ : x₀ ∈ C) :
    ∃ R > 0, ∃ L : ℝ≥0, ball x₀ R ⊆ C ∧ ∀ᶠ k in atTop, LipschitzOnWith L (u k) (ball x₀ R) := by
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hC_open x₀ hx₀
  let r : ℝ := δ / 4
  have hr : 0 < r := by positivity
  let b : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have hb_norm : ∀ i : Fin d, ‖b i‖ = 1 := fun i ↦ by
    have hsq : ∑ j : Fin d, ‖b i j‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i] <;> simp [b, Pi.single_apply]
    rw [EuclideanSpace.norm_eq, hsq, Real.sqrt_one]
  let R : ℝ := r / (4 * ((d : ℝ) + 1))
  have hR : 0 < R := by positivity
  have h2R_sub : ball x₀ (2 * R) ⊆ C := (ball_subset_ball (by
    calc 2 * R = δ / (8 * ((d : ℝ) + 1)) := by dsimp [R, r]; field_simp; ring
      _ ≤ δ / 8 := div_le_div_of_nonneg_left hδ.le (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) d])
      _ ≤ δ := by linarith)).trans hδ_sub
  have hpm : ∀ (i : Fin d) (sg : Bool), x₀ + (if sg then r else -r) • b i ∈ C := fun i sg ↦
    hδ_sub <| by
      simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hb_norm i, mul_one]
      cases sg <;> simp [Real.norm_of_nonneg hr.le, r] <;> linarith
  have hbdd_pt : ∀ p : Option (Fin d × Bool), ∃ M : ℝ, 0 ≤ M ∧
      ∀ k : ℕ, |u k (p.elim x₀ fun q ↦ x₀ + (if q.2 then r else -r) • b q.1)| ≤ M := fun p ↦ by
    have hpC : p.elim x₀ (fun q ↦ x₀ + (if q.2 then r else -r) • b q.1) ∈ C := by
      cases p with | none => exact hx₀ | some q => exact hpm q.1 q.2
    obtain ⟨M, hM⟩ := hu_bdd _ hpC
    exact ⟨max M 0, le_max_right _ _, fun k ↦ (hM ⟨k, rfl⟩).trans (le_max_left _ _)⟩
  choose M hM_nn hM_le using hbdd_pt
  let C₀ : ℝ := ∑ p : Option (Fin d × Bool), M p
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun j _ ↦ hM_nn j
  have hC₀_le : ∀ (p : Option (Fin d × Bool)) (k : ℕ),
      |u k (p.elim x₀ fun q ↦ x₀ + (if q.2 then r else -r) • b q.1)| ≤ C₀ :=
    fun p k ↦ (hM_le p k).trans (Finset.single_le_sum (fun j _ ↦ hM_nn j) (Finset.mem_univ p))
  have hbound : ∀ᶠ k in atTop, ∀ z ∈ ball x₀ (2 * R), |u k z| ≤ 3 * C₀ := by
    filter_upwards [hu_conv] with k hk_conv
    have hup : ∀ z ∈ ball x₀ (2 * R), u k z ≤ C₀ := fun z hz ↦ by
      let sg : Fin d → Bool := fun i ↦ decide (0 ≤ z i - x₀ i)
      let p : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ x₀ + (if sg i then r else -r) • b i
      let w : Fin d → ℝ := fun i ↦ |z i - x₀ i| / r
      have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ div_nonneg (abs_nonneg _) hr.le
      have hsum_w : ∑ i : Fin d, w i ≤ 1 := by
        rw [mem_ball, dist_eq_norm] at hz
        calc ∑ i : Fin d, |z i - x₀ i| / r
            ≤ ∑ _i : Fin d, (2 * R) / r := Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right
              ((PiLp.norm_apply_le (z - x₀) i).trans hz.le) hr.le
          _ = r * (2 * (d : ℝ) / (4 * ((d : ℝ) + 1))) / r := by dsimp [R]; simp; ring
          _ ≤ 1 := by
              rw [mul_div_cancel_left₀ _ hr.ne', div_le_one (by positivity)]
              linarith
      let v : ℝ := 1 - ∑ i, w i
      have hv_nn : 0 ≤ v := sub_nonneg.mpr hsum_w
      have hv_sum : v + ∑ i, w i = 1 := sub_add_cancel 1 _
      have hpt : v • x₀ + ∑ i : Fin d, w i • p i = z := by
        have hsum_i : ∑ i : Fin d, (z i - x₀ i) • b i = z - x₀ := by
          ext j; simp [b, Pi.single_apply]
        have hterm : ∑ i : Fin d, w i • p i = (∑ i, w i) • x₀ + (z - x₀) := by
          simp only [p, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
          congr 1; rw [← hsum_i]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul]; congr 1; dsimp [w, sg]
          by_cases hsign : 0 ≤ z i - x₀ i
          · simp [hsign, abs_of_nonneg hsign, div_mul_cancel₀ _ hr.ne']
          · simp [hsign, abs_of_neg (not_le.mp hsign), div_mul_eq_mul_div,
              mul_div_cancel_right₀ _ hr.ne']
        calc v • x₀ + ∑ i : Fin d, w i • p i
            = (v + ∑ i, w i) • x₀ + (z - x₀) := by rw [hterm, add_smul, add_assoc]
          _ = z := by rw [hv_sum, one_smul, add_sub_cancel]
      have hconv := hk_conv.map_add_sum_le (fun i _ ↦ hw_nn i) hv_sum
        (fun i _ ↦ hpm i (sg i)) hv_nn hx₀
      rw [hpt] at hconv
      have hterm : ∑ i, w i • u k (p i) ≤ (∑ i, w i) * C₀ := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (hC₀_le (some (i, sg i)) k)) (hw_nn i)
      have hv_le : v • u k x₀ ≤ v * C₀ :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC₀_le none k)) hv_nn
      calc u k z ≤ v * C₀ + (∑ i, w i) * C₀ := hconv.trans (add_le_add hv_le hterm)
        _ = C₀ := by rw [← add_mul, hv_sum, one_mul]
    intro z hz
    have hrefl : (2 : ℝ) • x₀ - z ∈ ball x₀ (2 * R) := by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      rwa [show (2 : ℝ) • x₀ - z - x₀ = -(z - x₀) by module, norm_neg]
    have hmid := hk_conv.2 (h2R_sub hz) (h2R_sub hrefl)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • ((2 : ℝ) • x₀ - z) = x₀ by module] at hmid
    simp only [smul_eq_mul] at hmid
    have hx₀_ge : -C₀ ≤ u k x₀ := (abs_le.mp (hC₀_le none k)).1
    exact abs_le.mpr ⟨by linarith [hup z hz, hup _ hrefl], by linarith [hup z hz]⟩
  refine ⟨R, hR, Real.toNNReal (2 * (3 * C₀) / R), (ball_subset_ball (by linarith)).trans h2R_sub,
    ?_⟩
  filter_upwards [hu_conv, hbound] with k hk_conv hk_bd
  have htr_mem : ∀ w : EuclideanSpace ℝ (Fin d),
      w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (2 * R) → x₀ + w ∈ ball x₀ (2 * R) := fun w hw ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    rw [mem_ball, dist_zero_right] at hw
    exact hw
  have hconv_tr : ConvexOn ℝ (ball (0 : EuclideanSpace ℝ (Fin d)) (2 * R))
      (fun w ↦ u k (x₀ + w)) := by
    refine ⟨convex_ball 0 (2 * R), fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
    have hpt : a • (x₀ + w₁) + b • (x₀ + w₂) = x₀ + (a • w₁ + b • w₂) := by
      calc a • (x₀ + w₁) + b • (x₀ + w₂) = (a + b) • x₀ + (a • w₁ + b • w₂) := by module
        _ = x₀ + (a • w₁ + b • w₂) := by rw [hab, one_smul]
    simpa only [hpt, smul_eq_mul] using hk_conv.2
      (h2R_sub (htr_mem w₁ hw₁)) (h2R_sub (htr_mem w₂ hw₂)) ha hb hab
  have htr := hconv_tr.lipschitzOnWith_ball_of_abs_le hR fun w hw ↦ hk_bd (x₀ + w) (htr_mem w hw)
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  have hsub : ∀ z : EuclideanSpace ℝ (Fin d),
      z ∈ ball x₀ R → z - x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R := fun z hz ↦ by
    rw [mem_ball, dist_zero_right]; rwa [mem_ball, dist_eq_norm] at hz
  have hdist := htr.dist_le_mul (z₁ - x₀) (hsub z₁ hz₁) (z₂ - x₀) (hsub z₂ hz₂)
  simpa only [add_sub_cancel, dist_sub_right] using hdist

private lemma exists_subseq_tendstoUniformlyOn {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC_ne : C.Nonempty) (hC_open : IsOpen C)
    {s : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs_conv : ∀ᶠ n in atTop, ConvexOn ℝ C (fun x ↦ -s n x))
    (hs_bdd : ∀ x ∈ C, BddAbove (Set.range fun n : ℕ ↦ |s n x|))
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) :
    ∃ (ms : ℕ → ℕ) (s' : EuclideanSpace ℝ (Fin d) → ℝ),
      StrictMono ms ∧ ContinuousOn s' C ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ C →
          TendstoUniformlyOn (fun k x ↦ s (ns (ms k)) x) s' atTop K := by
  classical
  have : Nonempty C := ⟨⟨hC_ne.some, hC_ne.some_mem⟩⟩
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense (↥C)
  have hD₀_ne : D₀.Nonempty := by
    by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
    have hcl := hD₀_dense.closure_eq; rw [hem, closure_empty] at hcl
    exact Set.empty_ne_univ hcl
  obtain ⟨q₀, hq₀⟩ := hD₀_cnt.exists_surjective hD₀_ne
  let q : ℕ → EuclideanSpace ℝ (Fin d) := fun m ↦ (q₀ m).1.1
  let D : Set (EuclideanSpace ℝ (Fin d)) := Set.range q
  have hDC : D ⊆ C := by rintro _ ⟨m, rfl⟩; exact (q₀ m).1.2
  have hCD : C ⊆ closure D := by
    intro x hx
    have hsub : D₀ ⊆ Subtype.val ⁻¹' D := fun y hy ↦ by
      obtain ⟨m, hm⟩ := hq₀ ⟨y, hy⟩
      exact ⟨m, congrArg (fun z : D₀ ↦ z.1.1) hm⟩
    exact continuous_subtype_val.closure_preimage_subset D (closure_mono hsub (hD₀_dense ⟨x, hx⟩))
  obtain ⟨L, ms, hms, htend⟩ :=
    CompactSpace.tendsto_subseq (fun k m ↦ (s (ns k) (q m) : EReal))
  have hconv_neg : ∀ᶠ k in atTop, ConvexOn ℝ C (fun x ↦ -s (ns (ms k)) x) :=
    (hns.comp hms.tendsto_atTop).eventually hs_conv
  have hdense_pt : ∀ y ∈ D, ∃ l : ℝ, Tendsto (fun k ↦ -s (ns (ms k)) y) atTop (𝓝 l) := by
    rintro _ ⟨m, rfl⟩
    have hm_lim := (tendsto_pi_nhds.mp htend) m
    obtain ⟨M, hM⟩ := hs_bdd (q m) (hDC ⟨m, rfl⟩)
    have hM_le : ∀ n : ℕ, |s n (q m)| ≤ M := fun n ↦ hM ⟨n, rfl⟩
    have hL_le : L m ≤ (M : EReal) := le_of_tendsto hm_lim (Eventually.of_forall fun _ ↦
      EReal.coe_le_coe_iff.mpr (le_trans (le_abs_self _) (hM_le _)))
    have hL_ge : ((-M : ℝ) : EReal) ≤ L m := ge_of_tendsto hm_lim (Eventually.of_forall fun _ ↦
      EReal.coe_le_coe_iff.mpr (abs_le.mp (hM_le _)).1)
    have hL_top : L m ≠ ⊤ := fun ht ↦ by
      rw [ht] at hL_le; exact not_le.mpr (EReal.coe_lt_top M) hL_le
    have hL_bot : L m ≠ ⊥ := fun hb ↦ by
      rw [hb] at hL_ge; exact not_le.mpr (EReal.bot_lt_coe (-M)) hL_ge
    refine ⟨-(L m).toReal, ?_⟩
    rw [← EReal.coe_toReal hL_top hL_bot] at hm_lim
    exact (EReal.tendsto_coe.mp hm_lim).neg
  have hall_pt : ∀ x₀ ∈ C, ∃ l : ℝ, Tendsto (fun k ↦ -s (ns (ms k)) x₀) atTop (𝓝 l) := by
    intro x₀ hx₀
    have hbdd_sub : ∀ x ∈ C, BddAbove (Set.range fun k : ℕ ↦ |-s (ns (ms k)) x|) := fun x hx ↦
      let ⟨M, hM⟩ := hs_bdd x hx
      ⟨M, by rintro _ ⟨k, rfl⟩; dsimp only; rw [abs_neg]; exact hM ⟨_, rfl⟩⟩
    obtain ⟨R, hR, K, _, hLip⟩ := abs_le_ball_of_crossPolytope hC_open hconv_neg hbdd_sub x₀ hx₀
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨y, hyD, hyd⟩ := Metric.mem_closure_iff.mp (hCD hx₀)
      (min R (ε / (3 * ((K : ℝ) + 1)))) (lt_min hR (by positivity))
    obtain ⟨l, hl⟩ := hdense_pt y hyD
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε / 3) (by positivity)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hLip
    refine ⟨max N₀ N₁, fun k hk m hm ↦ ?_⟩
    have hy_ball : y ∈ ball x₀ R := by
      rw [mem_ball, dist_comm]; exact hyd.trans_le (min_le_left _ _)
    have hLk := (hN₀ k (le_trans (le_max_left _ _) hk)).dist_le_mul x₀ (mem_ball_self hR) y hy_ball
    have hLm := (hN₀ m (le_trans (le_max_left _ _) hm)).dist_le_mul y hy_ball x₀ (mem_ball_self hR)
    have hL_lt : (K : ℝ) * dist x₀ y < ε / 3 := by
      have hxy : dist x₀ y < ε / (3 * ((K : ℝ) + 1)) := hyd.trans_le (min_le_right _ _)
      calc (K : ℝ) * dist x₀ y ≤ ((K : ℝ) + 1) * dist x₀ y :=
            mul_le_mul_of_nonneg_right (lt_add_one _).le dist_nonneg
        _ < ((K : ℝ) + 1) * (ε / (3 * ((K : ℝ) + 1))) := mul_lt_mul_of_pos_left hxy (by positivity)
        _ = ε / 3 := by field_simp [(by positivity : (K : ℝ) + 1 ≠ 0)]
    have hkm := hN₁ k (le_trans (le_max_right _ _) hk) m (le_trans (le_max_right _ _) hm)
    calc dist (-s (ns (ms k)) x₀) (-s (ns (ms m)) x₀)
        ≤ dist (-s (ns (ms k)) x₀) (-s (ns (ms k)) y) +
            (dist (-s (ns (ms k)) y) (-s (ns (ms m)) y) +
              dist (-s (ns (ms m)) y) (-s (ns (ms m)) x₀)) :=
          (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      _ < ε / 3 + (ε / 3 + ε / 3) := by
          gcongr <;> [exact hLk.trans_lt hL_lt; exact hLm.trans_lt (by rwa [dist_comm])]
      _ = ε := by ring
  choose g hg using hall_pt
  let s' : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ if hx : x ∈ C then -g x hx else 0
  have hs'_lim : ∀ x ∈ C, Tendsto (fun k ↦ -s (ns (ms k)) x) atTop (𝓝 (-s' x)) := fun x hx ↦ by
    simpa [s', hx] using hg x hx
  have hg_conv : ConvexOn ℝ C (fun x ↦ -s' x) := TauCeti.convexOn_of_tendsto hconv_neg hs'_lim
  have hs'_cont : ContinuousOn s' C := by
    have h := hg_conv.continuousOn_interior; rw [hC_open.interior_eq] at h; simpa using h.neg
  refine ⟨ms, s', hms, hs'_cont, fun K hK hKC ↦ ?_⟩
  have hunif := ConvexOn.tendstoUniformlyOn_of_tendsto hC_open hK hKC hconv_neg hs'_lim
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε; filter_upwards [hunif ε hε] with k hk x hx; simpa only [dist_neg_neg] using hk x hx

end DenseCompactness

/-! ### Main General Entropy Convergence Theorem -/

section MainGeneralTheorem

private lemma hasLDP_comp {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {ε : ℕ → ℝ≥0} {P : ℕ → Measure X} {I : X → ℝ≥0∞}
    (hLDP : TauCeti.Probability.HasLDP atTop ε P I)
    {η : ℕ → ℕ} (hη : Tendsto η atTop atTop) :
    TauCeti.Probability.HasLDP atTop (ε ∘ η) (P ∘ η) I :=
  ⟨hLDP.lowerSemicontinuous,
   fun G hG ↦ (hLDP.lower_bound G hG).trans (by
     rw [Filter.liminf_eq, Filter.liminf_eq]
     exact sSup_le_sSup fun a ha ↦ hη.eventually ha),
   fun F hF ↦ (by
     rw [Filter.limsup_eq, Filter.limsup_eq]
     exact sInf_le_sInf fun a ha ↦ hη.eventually ha : _ ≤ _).trans (hLDP.upper_bound F hF)⟩

private lemma continuity_ball_ldp_limit {d : ℕ}
    {P : ℕ → Measure (EuclideanSpace ℝ (Fin d))} {ε : ℕ → ℝ≥0}
    {Λ : EuclideanSpace ℝ (Fin d) → EReal}
    (hLDP : TauCeti.Probability.HasLDP atTop ε P (legendreRate Λ))
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC_open : IsOpen C)
    (hI_cont : ContinuousOn (legendreRate Λ) C)
    {y : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ : 0 < δ) (hδ_sub : closedBall y δ ⊆ C) :
    Tendsto (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (P n (closedBall y δ))) atTop
      (𝓝 (-((sInf (legendreRate Λ '' closedBall y δ) : ℝ≥0∞) : EReal))) := by
  have hsInf_eq : sInf (legendreRate Λ '' ball y δ) = sInf (legendreRate Λ '' closedBall y δ) := by
    refine le_antisymm (le_sInf ?_) (sInf_le_sInf (image_mono ball_subset_closedBall))
    rintro _ ⟨x, hx_cb, rfl⟩
    have : (𝓝[ball y δ] x).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_ball y hδ.ne'])
    exact ge_of_tendsto ((hI_cont.continuousAt (hC_open.mem_nhds (hδ_sub hx_cb))).tendsto.mono_left
      nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun z hz ↦
        sInf_le (mem_image_of_mem (legendreRate Λ) hz))
  have hup : limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (P n (closedBall y δ))) atTop ≤
      -((sInf (legendreRate Λ '' closedBall y δ) : ℝ≥0∞) : EReal) := by
    simpa [sInf_image] using hLDP.upper_bound (closedBall y δ) isClosed_closedBall
  have hlow : -((sInf (legendreRate Λ '' closedBall y δ) : ℝ≥0∞) : EReal) ≤
      liminf (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (P n (closedBall y δ))) atTop := by
    have h1 := hLDP.lower_bound (ball y δ) isOpen_ball
    rw [← sInf_image, hsInf_eq] at h1
    exact h1.trans (liminf_le_liminf (Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono ball_subset_closedBall))
        (EReal.coe_nonneg.mpr (ε n).2)))
  exact tendsto_of_le_liminf_of_limsup_le hlow hup

private lemma exp_mul_sub_inner {m Z c : ℝ} (hm : 0 < m) (hZ : 0 < Z) :
    Real.exp (m * (m⁻¹ * Real.log Z - c)) = Real.exp (-m * c) * Z := by
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul, Real.exp_sub, Real.exp_log hZ,
    div_eq_mul_inv, ← Real.exp_neg, mul_comm Z, neg_mul]

private lemma tendsto_add_inv_log_measure {η : ℕ → ℕ} (hη : Tendsto η atTop atTop)
    {v : ℝ≥0∞} (hv_pos : 0 < v) (hv_fin : v < ⊤) (c : ℝ) :
    Tendsto (fun k ↦ (c : EReal) + ((η k : ℝ)⁻¹ : EReal) * ENNReal.log v)
      atTop (𝓝 (c : EReal)) := by
  have hr : Tendsto (fun k ↦ c + (η k : ℝ)⁻¹ * Real.log v.toReal) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hη)).mul_const _)
  refine (EReal.tendsto_coe.mpr hr).congr fun k ↦ ?_
  rw [ENNReal.log_pos_real hv_pos.ne' hv_fin.ne, EReal.coe_add, EReal.coe_mul, EReal.coe_inv]

private lemma tendsto_ereal_of_forall_eps {u : ℕ → EReal} {M : ℝ}
    (hinf : ∀ ε > 0, ((M - 2 * ε : ℝ) : EReal) ≤ liminf u atTop)
    (hsup : ∀ ε > 0, limsup u atTop ≤ ((M + ε : ℝ) : EReal)) :
    Tendsto u atTop (𝓝 (M : EReal)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · cases hli : liminf u atTop with
    | bot =>
      have h1 := hinf 1 one_pos
      rw [hli] at h1
      exact absurd h1 (not_le.mpr (EReal.bot_lt_coe _))
    | top => exact le_top
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      by_contra hlt; push Not at hlt
      have h1 := hinf ((M - r) / 3) (by linarith)
      rw [hli, EReal.coe_le_coe_iff] at h1
      linarith
  · cases hls : limsup u atTop with
    | bot => exact bot_le
    | top =>
      have h1 := hsup 1 one_pos
      rw [hls] at h1
      exact absurd h1 (not_le.mpr (EReal.coe_lt_top _))
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      by_contra hlt; push Not at hlt
      have h1 := hsup ((r - M) / 2) (by linarith)
      rw [hls, EReal.coe_le_coe_iff] at h1
      linarith

private lemma laplace_closedBall_subseq {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC_open : IsOpen C)
    {Z : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hZ_lc : ∀ n, n₀ ≤ n → Convex.LogConcaveOn ((n : ℝ) • C) (Z n))
    {t₀ : EuclideanSpace ℝ (Fin d)} {Q : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hQ_def : ∀ n, n₀ ≤ n → Q n t₀ =
      ∫⁻ X in (n : ℝ) • C, ENNReal.ofReal (Real.exp (-⟪t₀, X⟫_ℝ) * Z n X))
    (hQ_pos : ∀ n, n₀ ≤ n → 0 < Q n t₀) (hQ_fin : ∀ n, n₀ ≤ n → Q n t₀ < ⊤) {f_t₀ : ℝ}
    (hQ_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : EReal) * ENNReal.log (Q n t₀))
      atTop (𝓝 (f_t₀ : EReal)))
    {P : ℕ → Measure (EuclideanSpace ℝ (Fin d))}
    (hP_ball : ∀ n, n₀ ≤ n → ∀ y δ, closedBall y δ ⊆ C → P n (closedBall y δ) =
      (Q n t₀)⁻¹ * ENNReal.ofReal ((n : ℝ) ^ d) *
        ∫⁻ x in closedBall y δ, ENNReal.ofReal (Real.exp (-(n : ℝ) * ⟪t₀, x⟫_ℝ) *
          Z n ((n : ℝ) • x)))
    {η : ℕ → ℕ} (hη : Tendsto η atTop atTop)
    {s' : EuclideanSpace ℝ (Fin d) → ℝ} (hs'_cont : ContinuousOn s' C)
    {y : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ : 0 < δ) (hδ_sub : closedBall y δ ⊆ C)
    (hunif : TendstoUniformlyOn
      (fun k x ↦ ((η k : ℝ)⁻¹) * Real.log (Z (η k) ((η k : ℝ) • x))) s' atTop (closedBall y δ)) :
    Tendsto (fun k ↦ (((((η k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (P (η k) (closedBall y δ))))
      atTop (𝓝 ((sSup ((fun x ↦ s' x - ⟪t₀, x⟫_ℝ) '' closedBall y δ) - f_t₀ : ℝ) : EReal)) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ s' x - ⟪t₀, x⟫_ℝ
  have hg_cont : ContinuousOn g C :=
    hs'_cont.sub (continuous_const.inner continuous_id).continuousOn
  obtain ⟨x_max, hx_max_cb, hx_max⟩ :=
    (isCompact_closedBall y δ).exists_isMaxOn ⟨y, mem_closedBall_self hδ.le⟩ (hg_cont.mono hδ_sub)
  let M : ℝ := sSup (g '' closedBall y δ)
  have hM_eq : M = g x_max := le_antisymm
    (csSup_le ⟨g x_max, mem_image_of_mem g hx_max_cb⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hx_max hx))
    (le_csSup ⟨g x_max, by rintro _ ⟨x, hx, rfl⟩; exact hx_max hx⟩
      (mem_image_of_mem g hx_max_cb))
  let I_seq : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ x in closedBall y δ,
    ENNReal.ofReal (Real.exp (-(η k : ℝ) * ⟪t₀, x⟫_ℝ) * Z (η k) ((η k : ℝ) • x))
  have hI_lim : Tendsto (fun k ↦ ((η k : ℝ)⁻¹ : EReal) * ENNReal.log (I_seq k))
      atTop (𝓝 (M : EReal)) := by
    refine tendsto_ereal_of_forall_eps (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
    · have : (𝓝[ball y δ] x_max).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_ball y hδ.ne'])
      obtain ⟨x₁, hx₁_nhds, hx₁_ball⟩ := Filter.nonempty_of_mem (Filter.inter_mem
        (nhdsWithin_le_nhds (s := ball y δ) ((hg_cont.continuousAt
          (hC_open.mem_nhds (hδ_sub hx_max_cb))).preimage_mem_nhds
            (Ioi_mem_nhds (show M - ε < g x_max by rw [hM_eq]; linarith))))
        self_mem_nhdsWithin)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds hx₁_ball)
        ((hg_cont.continuousAt (hC_open.mem_nhds
          (hδ_sub (ball_subset_closedBall hx₁_ball)))).preimage_mem_nhds
          (Ioi_mem_nhds hx₁_nhds)))
      have hr_sub : ball x₁ r ⊆ closedBall y δ := fun x hx ↦ ball_subset_closedBall (hball hx).1
      have hv_pos : 0 < volume (ball x₁ r) := Metric.measure_ball_pos volume x₁ hr
      have hv_fin : volume (ball x₁ r) < ⊤ := isBounded_ball.measure_lt_top
      have hev_ge : ∀ᶠ k in atTop,
          ((M - 2 * ε : ℝ) : EReal) + ((η k : ℝ)⁻¹ : EReal) * ENNReal.log (volume (ball x₁ r)) ≤
            ((η k : ℝ)⁻¹ : EReal) * ENNReal.log (I_seq k) := by
        rw [Metric.tendstoUniformlyOn_iff] at hunif
        filter_upwards [hη.eventually_ge_atTop n₀, hunif ε hε] with k hk hdist
        have hn_pos : (0 : ℝ) < (η k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hI_ge : ENNReal.ofReal (Real.exp ((η k : ℝ) * (M - 2 * ε))) * volume (ball x₁ r) ≤
            I_seq k := by
          refine ((setLIntegral_const (ball x₁ r) _).symm.trans_le
            (setLIntegral_mono' isOpen_ball.measurableSet fun x hx ↦
              ENNReal.ofReal_le_ofReal ?_)).trans (lintegral_mono_set hr_sub)
          have hxcb : x ∈ closedBall y δ := hr_sub hx
          have hZ_pos := (hZ_lc (η k) hk).pos (Set.smul_mem_smul_set (hδ_sub hxcb))
          have h1 := (abs_le.mp (Real.dist_eq _ _ ▸ (hdist x hxcb).le)).2
          have hgx : M - ε < g x := (hball hx).2
          rw [← exp_mul_sub_inner hn_pos hZ_pos]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by dsimp [g] at hgx; linarith)
            hn_pos.le)
        have hmul := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hI_ge)
          (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le))
        rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
          ENNReal.log_pos_real hv_pos.ne' hv_fin.ne, ← EReal.coe_add, ← EReal.coe_mul] at hmul
        rw [ENNReal.log_pos_real hv_pos.ne' hv_fin.ne, ← EReal.coe_inv, ← EReal.coe_mul,
          ← EReal.coe_add]
        exact (congrArg ((↑) : ℝ → EReal) (by field_simp [hn_pos.ne'])).trans_le hmul
      exact (tendsto_add_inv_log_measure hη hv_pos hv_fin (M - 2 * ε)).liminf_eq.symm.trans_le
        (liminf_le_liminf hev_ge)
    · have hv_pos : 0 < volume (closedBall y δ) := Metric.measure_closedBall_pos volume y hδ
      have hv_fin : volume (closedBall y δ) < ⊤ := (isCompact_closedBall y δ).measure_lt_top
      have hev_le : ∀ᶠ k in atTop, ((η k : ℝ)⁻¹ : EReal) * ENNReal.log (I_seq k) ≤
          ((M + ε : ℝ) : EReal) +
            ((η k : ℝ)⁻¹ : EReal) * ENNReal.log (volume (closedBall y δ)) := by
        rw [Metric.tendstoUniformlyOn_iff] at hunif
        filter_upwards [hη.eventually_ge_atTop n₀, hunif ε hε] with k hk hdist
        have hn_pos : (0 : ℝ) < (η k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hI_le : I_seq k ≤
            ENNReal.ofReal (Real.exp ((η k : ℝ) * (M + ε))) * volume (closedBall y δ) := by
          refine (setLIntegral_mono' isClosed_closedBall.measurableSet fun x hx ↦
            ENNReal.ofReal_le_ofReal ?_).trans_eq (setLIntegral_const (closedBall y δ) _)
          have hZ_pos := (hZ_lc (η k) hk).pos (Set.smul_mem_smul_set (hδ_sub hx))
          have h1 := (abs_le.mp (Real.dist_eq _ _ ▸ (hdist x hx).le)).1
          have hgx : g x ≤ M := by rw [hM_eq]; exact hx_max hx
          rw [← exp_mul_sub_inner hn_pos hZ_pos]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by dsimp [g] at hgx; linarith)
            hn_pos.le)
        have hmul := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hI_le)
          (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le))
        rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
          ENNReal.log_pos_real hv_pos.ne' hv_fin.ne, ← EReal.coe_add, ← EReal.coe_mul] at hmul
        rw [ENNReal.log_pos_real hv_pos.ne' hv_fin.ne, ← EReal.coe_inv, ← EReal.coe_mul,
          ← EReal.coe_add]
        exact hmul.trans_eq (congrArg ((↑) : ℝ → EReal) (by field_simp [hn_pos.ne']))
      exact (limsup_le_limsup hev_le).trans_eq
        (tendsto_add_inv_log_measure hη hv_pos hv_fin (M + ε)).limsup_eq
  have hQ_sub : Tendsto (fun k ↦ -(((η k : ℝ)⁻¹ : EReal) * ENNReal.log (Q (η k) t₀)))
      atTop (𝓝 ((-f_t₀ : ℝ) : EReal)) := by simpa [EReal.coe_neg] using (hQ_lim.comp hη).neg
  have hpow_lim : Tendsto (fun k ↦ ((η k : ℝ)⁻¹ : EReal) *
      ENNReal.log (ENNReal.ofReal ((η k : ℝ) ^ d))) atTop (𝓝 (0 : EReal)) := by
    have hr : Tendsto (fun k ↦ (d : ℝ) * (Real.log (η k : ℝ) / (η k : ℝ))) atTop (𝓝 0) := by
      simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hη)).const_mul (d : ℝ)
    refine (EReal.tendsto_coe.mpr hr).congr' ?_
    filter_upwards [hη.eventually_ge_atTop n₀] with k hk
    have hn_pos : (0 : ℝ) < (η k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [ENNReal.log_ofReal_of_pos (pow_pos hn_pos d), Real.log_pow, ← EReal.coe_inv,
      ← EReal.coe_mul]
    congr 1; ring
  have hsum := ((EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _))
      (Or.inl (EReal.coe_ne_bot _))).tendsto.comp (hQ_sub.prodMk_nhds hpow_lim))
  have hlim_eq : (((-f_t₀ : ℝ) : EReal) + 0) + (M : EReal) = ((M - f_t₀ : ℝ) : EReal) := by
    rw [add_zero, ← EReal.coe_add]; congr 1; ring
  rw [← hlim_eq]
  refine ((EReal.continuousAt_add (Or.inl (by simp)) (Or.inl (by simp))).tendsto.comp
    (hsum.prodMk_nhds hI_lim)).congr' ?_
  filter_upwards [hη.eventually_ge_atTop n₀] with k hk
  have hn_pos : (0 : ℝ) < (η k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hI_pos : 0 < I_seq k := (setLIntegral_ofReal_pos_of_isOpen isOpen_ball ⟨y, mem_ball_self hδ⟩
    (((Real.continuous_exp.comp (continuous_const.mul
        ((continuous_const (y := t₀)).inner continuous_id))).continuousOn).mul
      ((continuousOn_logConcave (hC_open.smul₀ hn_pos.ne') (hZ_lc (η k) hk)).comp
        (continuous_const_smul (η k : ℝ)).continuousOn fun x hx ↦
          Set.smul_mem_smul_set (hδ_sub (ball_subset_closedBall hx))))
    fun x hx ↦ mul_pos (Real.exp_pos _) ((hZ_lc (η k) hk).pos
      (Set.smul_mem_smul_set (hδ_sub (ball_subset_closedBall hx))))).trans_le
    (lintegral_mono_set ball_subset_closedBall)
  have hI_fin : I_seq k < ⊤ := by
    have hle : ENNReal.ofReal ((η k : ℝ) ^ d) * I_seq k ≤ Q (η k) t₀ := by
      rw [hQ_def (η k) hk, setLIntegral_smul_euclideanSpace hn_pos]
      refine mul_le_mul_of_nonneg_left ((lintegral_mono_set hδ_sub).trans_eq ?_) bot_le
      exact setLIntegral_congr_fun hC_open.measurableSet fun x _ ↦ by
        rw [real_inner_smul_right, neg_mul_eq_neg_mul]
    exact lt_of_not_ge fun htop ↦ by
      rw [top_le_iff.mp htop,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos hn_pos d)).ne'] at hle
      exact not_top_lt (hle.trans_lt (hQ_fin (η k) hk))
  dsimp only [Function.comp_apply]
  rw [hP_ball (η k) hk y δ hδ_sub, ENNReal.log_mul_add, ENNReal.log_mul_add, ENNReal.log_inv,
    ENNReal.log_pos_real (hQ_pos (η k) hk).ne' (hQ_fin (η k) hk).ne,
    ENNReal.log_ofReal_of_pos (pow_pos hn_pos d), ENNReal.log_pos_real hI_pos.ne' hI_fin.ne]
  have hcast : (((((η k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) : EReal) = (((η k : ℝ)⁻¹ : ℝ) : EReal) := by
    simp
  rw [hcast]
  simp only [← EReal.coe_inv, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add]
  congr 1; ring

private lemma convexOn_neg_scaled_log {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {Z : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hZ_lc : ∀ n, n₀ ≤ n → Convex.LogConcaveOn ((n : ℝ) • C) (Z n)) :
    ∀ᶠ (n : ℕ) in atTop, ConvexOn ℝ C (fun z ↦ -((n : ℝ)⁻¹ * Real.log (Z n ((n : ℝ) • z)))) := by
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := (n : ℝ) • LinearMap.id
  have hcomp : ConcaveOn ℝ (L ⁻¹' ((n : ℝ) • C)) (fun z ↦ Real.log (Z n ((n : ℝ) • z))) :=
    (hZ_lc n hn).concaveOn_log.comp_linearMap L
  rw [show L ⁻¹' ((n : ℝ) • C) = C from by
    ext z; exact Set.smul_mem_smul_set_iff₀ (A := C) (x := z) hn_pos.ne']
    at hcomp
  exact (hcomp.neg.smul (inv_nonneg.mpr hn_pos.le)).congr fun z _ ↦ by simp

private lemma tendsto_sup_abs_of_tendstoUniformlyOn {E : Type*} {F : ℕ → E → ℝ} {G : E → ℝ}
    {K : Set E} (hunif : TendstoUniformlyOn F G atTop K) :
    Tendsto (fun n : ℕ ↦ sSup ((fun x : E ↦ |F n x - G x|) '' K)) atTop (𝓝 0) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε))
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hbd : ∀ r ∈ (fun x : E ↦ |F n x - G x|) '' K, r ≤ ε / 2 := by
      rintro _ ⟨x, hx, rfl⟩; have hdx := (hN n hn x hx).le; rwa [Real.dist_eq, abs_sub_comm] at hdx
    have hnn : 0 ≤ sSup ((fun x : E ↦ |F n x - G x|) '' K) :=
      (abs_nonneg _).trans (le_csSup ⟨ε / 2, hbd⟩ ⟨hKne.some, hKne.some_mem, rfl⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact (csSup_le (hKne.image _) hbd).trans_lt (by linarith)

/-- General `ℝ^d` entropy convergence theorem (`thm:entropy convergence`, `main.tex:310-331`,
`978-1053`), pointwise form for eventually log-concave sequences (`n₀ ≤ n`, `1 ≤ n₀`). -/
theorem tendsto_entropy_of_logConcave_eventually {d : ℕ}
    {C B : Set (EuclideanSpace ℝ (Fin d))} (hC_ne : C.Nonempty) (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) (hB_ne : B.Nonempty) (hB_open : IsOpen B)
    {Z : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hZ_lc : ∀ n, n₀ ≤ n → Convex.LogConcaveOn ((n : ℝ) • C) (Z n))
    (hZ_bdd : ∀ x ∈ C, BddAbove (Set.range fun n : ℕ ↦ |(n : ℝ)⁻¹ * Real.log (Z n ((n : ℝ) • x))|))
    {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hQ_fin : ∀ n, n₀ ≤ n → ∀ t ∈ B,
      ∫⁻ X in (n : ℝ) • C, ENNReal.ofReal (Real.exp (-⟪t, X⟫_ℝ) * Z n X) < ⊤)
    (hQ_lim : ∀ t : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : EReal) *
        ENNReal.log (∫⁻ X in (n : ℝ) • C, ENNReal.ofReal (Real.exp (-⟪t, X⟫_ℝ) * Z n X)))
        atTop (𝓝 (f t)))
    (hB_sub : B ⊆ {t : EuclideanSpace ℝ (Fin d) | f t ≠ ⊤})
    (hf_inGamma0 : VariationalAnalysis.InGamma0 f)
    (hf_smooth : VariationalAnalysis.IsEssentiallySmooth f)
    (himg : (fun z ↦ -gradient (fun w ↦ (f w).toReal) z) '' B = C)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ C) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (Z n ((n : ℝ) • x))) atTop
      (𝓝 (-(TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) f (-x)).toReal)) := by
  classical
  obtain ⟨t₀, ht₀B⟩ := hB_ne
  have hB_int : B ⊆ interior {t : EuclideanSpace ℝ (Fin d) | f t ≠ ⊤} :=
    interior_maximal hB_sub hB_open
  have ht₀_int := hB_int ht₀B
  have ht₀_top : f t₀ ≠ ⊤ := interior_subset ht₀_int
  have ht₀_bot : f t₀ ≠ ⊥ := hf_inGamma0.ne_bot t₀
  let Q : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun n t ↦
    ∫⁻ X in (n : ℝ) • C, ENNReal.ofReal (Real.exp (-⟪t, X⟫_ℝ) * Z n X)
  have hQ_pos : ∀ n, n₀ ≤ n → ∀ t, 0 < Q n t := fun n hn t ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact setLIntegral_ofReal_pos_of_isOpen (hC_open.smul₀ hn_pos.ne')
      ⟨(n : ℝ) • hC_ne.some, Set.smul_mem_smul_set hC_ne.some_mem⟩
      ((Real.continuous_exp.comp
        ((continuous_const (y := t)).inner continuous_id).neg).continuousOn.mul
        (continuousOn_logConcave (hC_open.smul₀ hn_pos.ne') (hZ_lc n hn)))
      fun X hX ↦ mul_pos (Real.exp_pos _) ((hZ_lc n hn).pos hX)
  let g_dens : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n z ↦
    (n : ℝ) ^ d * Real.exp (-(n : ℝ) * ⟪t₀, z⟫_ℝ) * Z n ((n : ℝ) • z)
  have hg_cont : ∀ n, n₀ ≤ n → ContinuousOn (g_dens n) C := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (continuousOn_const.mul (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_const (y := t₀)).inner continuous_id))).continuousOn).mul
      ((continuousOn_logConcave (hC_open.smul₀ hn_pos.ne') (hZ_lc n hn)).comp
        (continuous_const_smul (n : ℝ)).continuousOn fun z hz ↦ Set.smul_mem_smul_set hz)
  let dens : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun n x ↦
    (Q n t₀)⁻¹ * ENNReal.ofReal (C.indicator (g_dens n) x)
  have hdens_meas : ∀ n, n₀ ≤ n → Measurable (dens n) := fun n hn ↦
    (measurable_indicator_of_isOpen_continuousOn hC_open (hg_cont n hn)).ennreal_ofReal.const_mul _
  let P : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun n ↦
    if _ : n₀ ≤ n then volume.withDensity (dens n) else Measure.dirac 0
  have hP_eq : ∀ n, n₀ ≤ n → P n = volume.withDensity (dens n) := fun n hn ↦ by
    dsimp [P]; split_ifs; rfl
  have hP_prob : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ by
    dsimp [P]; split_ifs with hn
    · refine ⟨?_⟩; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hQ_eq : Q n t₀ = ∫⁻ x in C, ENNReal.ofReal (g_dens n x) ∂volume := by
        rw [show Q n t₀ = ∫⁻ X in (n : ℝ) • C, ENNReal.ofReal (Real.exp (-⟪t₀, X⟫_ℝ) * Z n X)
          from rfl, setLIntegral_smul_euclideanSpace hn_pos,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_congr_fun hC_open.measurableSet fun x _ ↦ by
          rw [← ENNReal.ofReal_mul (pow_pos hn_pos d).le, ← mul_assoc, real_inner_smul_right,
            neg_mul_eq_neg_mul]
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      have hsub : ∫⁻ x, dens n x ∂volume = (Q n t₀)⁻¹ * Q n t₀ := by
        dsimp [dens]
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (hQ_pos n hn t₀).ne'),
          hQ_eq, ← lintegral_indicator hC_open.measurableSet]
        exact congrArg _ (lintegral_congr fun z ↦ by by_cases hz : z ∈ C <;> simp [hz])
      rw [hsub]; exact ENNReal.inv_mul_cancel (hQ_pos n hn t₀).ne' (hQ_fin n hn t₀ ht₀B).ne
    · infer_instance
  have hP_ball : ∀ n, n₀ ≤ n → ∀ y δ, closedBall y δ ⊆ C → P n (closedBall y δ) =
      (Q n t₀)⁻¹ * ENNReal.ofReal ((n : ℝ) ^ d) *
        ∫⁻ x in closedBall y δ, ENNReal.ofReal (Real.exp (-(n : ℝ) * ⟪t₀, x⟫_ℝ) *
          Z n ((n : ℝ) • x)) := fun n hn y δ hcb ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hP_eq n hn, withDensity_apply _ isClosed_closedBall.measurableSet]
    have h1 : ∫⁻ x in closedBall y δ, dens n x ∂volume =
        (Q n t₀)⁻¹ * ∫⁻ x in closedBall y δ, ENNReal.ofReal (g_dens n x) ∂volume := by
      dsimp [dens]; rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (hQ_pos n hn t₀).ne')]
      exact congrArg _ (setLIntegral_congr_fun isClosed_closedBall.measurableSet fun z hz ↦ by
        simp [hcb hz])
    have h2 : ∫⁻ x in closedBall y δ, ENNReal.ofReal (g_dens n x) ∂volume =
        ENNReal.ofReal ((n : ℝ) ^ d) * ∫⁻ x in closedBall y δ,
          ENNReal.ofReal (Real.exp (-(n : ℝ) * ⟪t₀, x⟫_ℝ) * Z n ((n : ℝ) • x)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_congr_fun isClosed_closedBall.measurableSet fun z _ ↦ by
        dsimp [g_dens]; rw [← ENNReal.ofReal_mul (pow_pos hn_pos d).le, mul_assoc]
    rw [h1, h2, ← mul_assoc]
  let ε : ℕ → ℝ≥0 := fun n ↦ (n : ℝ≥0)⁻¹
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hε_pos : ∀ᶠ n in atTop, 0 < ε n :=
    eventually_atTop.mpr ⟨1, fun n hn ↦ inv_pos.mpr (Nat.cast_pos.mpr (by omega))⟩
  let Λ : EuclideanSpace ℝ (Fin d) → EReal := fun t ↦ f (t₀ - t) - f t₀
  have hΛ_lim : ∀ t : EuclideanSpace ℝ (Fin d),
      Tendsto (scaledLogMGF P ε t) atTop (𝓝 (Λ t)) := fun t ↦ by
    have hft₀_eq : -f t₀ = ((-(f t₀).toReal : ℝ) : EReal) :=
      (congrArg Neg.neg (EReal.coe_toReal ht₀_top ht₀_bot).symm).trans (EReal.coe_neg _)
    have hsum := (EReal.continuousAt_add (Or.inl (by rw [hft₀_eq]; exact EReal.coe_ne_top _))
      (Or.inl (by rw [hft₀_eq]; exact EReal.coe_ne_bot _))).tendsto.comp
        ((hQ_lim t₀).neg.prodMk_nhds (hQ_lim (t₀ - t)))
    rw [add_comm (-f t₀) (f (t₀ - t)), ← sub_eq_add_neg] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hint_mgf : ∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫_ℝ / (ε n : ℝ))) ∂(P n) =
        (Q n t₀)⁻¹ * Q n (t₀ - t) := by
      have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (Real.exp (⟪t, x⟫_ℝ / (ε n : ℝ)))) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
          (((continuous_const (y := t)).inner continuous_id).div_const _)).measurable
      rw [hP_eq n hn, lintegral_withDensity_eq_lintegral_mul _ (hdens_meas n hn) hmeas]
      have h_id : ∀ z, dens n z * ENNReal.ofReal (Real.exp (⟪t, z⟫_ℝ / (ε n : ℝ))) =
          (Q n t₀)⁻¹ * C.indicator (fun w ↦ ENNReal.ofReal ((n : ℝ) ^ d *
            (Real.exp (-⟪t₀ - t, (n : ℝ) • w⟫_ℝ) * Z n ((n : ℝ) • w)))) z := fun z ↦ by
        dsimp [dens]; rw [mul_assoc]; congr 1
        by_cases hz : z ∈ C
        · simp only [hz, indicator_of_mem]
          rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (pow_pos hn_pos d).le
            (Real.exp_pos _).le) ((hZ_lc n hn).pos (Set.smul_mem_smul_set hz)).le)]
          congr 1; rw [show (ε n : ℝ) = (n : ℝ)⁻¹ from rfl, div_inv_eq_mul,
            real_inner_smul_right, inner_sub_left]
          have hexp : Real.exp (-(n : ℝ) * ⟪t₀, z⟫_ℝ) * Real.exp (⟪t, z⟫_ℝ * (n : ℝ)) =
              Real.exp (-((n : ℝ) * (⟪t₀, z⟫_ℝ - ⟪t, z⟫_ℝ))) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [← hexp]; ring
        · simp [hz]
      rw [lintegral_congr fun z ↦ (Pi.mul_apply _ _ z).trans (h_id z)]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (hQ_pos n hn t₀).ne'),
        lintegral_indicator hC_open.measurableSet]
      congr 1
      rw [show Q n (t₀ - t) = ∫⁻ X in (n : ℝ) • C,
        ENNReal.ofReal (Real.exp (-⟪t₀ - t, X⟫_ℝ) * Z n X) from rfl,
        setLIntegral_smul_euclideanSpace hn_pos, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_congr_fun hC_open.measurableSet fun z _ ↦
        ENNReal.ofReal_mul (pow_pos hn_pos d).le
    change -(((n : ℝ)⁻¹ : EReal) * ENNReal.log (Q n t₀)) +
        ((n : ℝ)⁻¹ : EReal) * ENNReal.log (Q n (t₀ - t)) = scaledLogMGF P ε t n
    rw [scaledLogMGF_apply, show ((ε n : ℝ) : EReal) = ((n : ℝ)⁻¹ : EReal) from by
      change (((n : ℝ)⁻¹ : ℝ) : EReal) = _; exact EReal.coe_inv (n : ℝ),
      hint_mgf, ENNReal.log_mul_add, ENNReal.log_inv,
      ENNReal.log_pos_real (hQ_pos n hn t₀).ne' (hQ_fin n hn t₀ ht₀B).ne, ← EReal.coe_neg]
    have hQdiff_ne_bot : ENNReal.log (Q n (t₀ - t)) ≠ ⊥ := by
      rw [ne_eq, ENNReal.log_eq_bot_iff]; exact (hQ_pos n hn (t₀ - t)).ne'
    induction hlu : ENNReal.log (Q n (t₀ - t)) with
    | bot => exact absurd hlu hQdiff_ne_bot
    | top =>
      rw [EReal.coe_add_top, ← EReal.coe_inv, EReal.coe_mul_top_of_pos (inv_pos.mpr hn_pos),
        ← EReal.coe_mul, ← EReal.coe_neg, EReal.coe_add_top]
    | coe s =>
      rw [← EReal.coe_inv, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_neg, ← EReal.coe_add]; congr 1; ring
  have hLDP : TauCeti.Probability.HasLDP atTop ε P (legendreRate Λ) :=
    hasLDP_gartnerEllis hε_lim hε_pos hΛ_lim (shift_zero_mem_interior hf_inGamma0 ht₀_int)
      (shift_inGamma0 hf_inGamma0 ht₀_top) (shift_isEssentiallySmooth hf_inGamma0 hf_smooth ht₀_int)
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, s', hms, hs'_cont, hunif⟩ := exists_subseq_tendstoUniformlyOn hC_ne hC_open
    (convexOn_neg_scaled_log hn₀ hZ_lc) hZ_bdd hns
  let η : ℕ → ℕ := ns ∘ ms
  have hη : Tendsto η atTop atTop := hns.comp hms.tendsto_atTop
  refine ⟨ms, ?_⟩
  have hs'_eq : ∀ y ∈ C,
      s' y = -(TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) f (-y)).toReal := by
    intro y hy
    obtain ⟨hrate_cont, hΛ_cont⟩ := continuousOn_legendreRate_shift hf_inGamma0 hf_smooth
      hC_open hC_conv hB_int himg ht₀B
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ s' z - ⟪t₀, z⟫_ℝ
    let k : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) Λ z).toReal
    have hg_cont : ContinuousAt g y :=
      (hs'_cont.sub (continuous_const.inner continuous_id).continuousOn).continuousAt
        (hC_open.mem_nhds hy)
    have hk_cont : ContinuousAt k y := hΛ_cont.continuousAt (hC_open.mem_nhds hy)
    have hdiff_le : ∀ ε_tol : ℝ, 0 < ε_tol →
        |s' y + (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) f (-y)).toReal| ≤
          ε_tol := fun ε_tol hε_tol ↦ by
      obtain ⟨δ₀, hδ₀, hball_C⟩ := Metric.isOpen_iff.mp hC_open y hy
      obtain ⟨δ₁, hδ₁, hg_ball⟩ := Metric.continuousAt_iff.mp hg_cont (ε_tol / 2) (by positivity)
      obtain ⟨δ₂, hδ₂, hk_ball⟩ := Metric.continuousAt_iff.mp hk_cont (ε_tol / 2) (by positivity)
      let δ : ℝ := min (δ₀ / 2) (min (δ₁ / 2) (δ₂ / 2))
      have hδ : 0 < δ := lt_min (half_pos hδ₀) (lt_min (half_pos hδ₁) (half_pos hδ₂))
      have hδ_C : closedBall y δ ⊆ C := (closedBall_subset_ball
        (by linarith [min_le_left (δ₀ / 2) (min (δ₁ / 2) (δ₂ / 2))])).trans hball_C
      have hQ_lim_real : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : EReal) * ENNReal.log (Q n t₀))
          atTop (𝓝 ((f t₀).toReal : EReal)) := by
        have h := hQ_lim t₀
        rwa [EReal.coe_toReal ht₀_top ht₀_bot]
      have heq_lim := tendsto_nhds_unique
        (laplace_closedBall_subseq hC_open hn₀ hZ_lc (fun _ _ ↦ rfl) (fun n hn ↦ hQ_pos n hn t₀)
          (fun n hn ↦ hQ_fin n hn t₀ ht₀B) hQ_lim_real hP_ball hη hs'_cont hδ hδ_C
          (hunif (closedBall y δ) (isCompact_closedBall y δ) hδ_C))
        (continuity_ball_ldp_limit (hasLDP_comp hLDP hη) hC_open hrate_cont hδ hδ_C)
      let I_inf : ℝ≥0∞ := sInf (legendreRate Λ '' closedBall y δ)
      have hΛ0 : Λ 0 = 0 := by
        dsimp [Λ]; rw [sub_zero, ← EReal.coe_toReal ht₀_top ht₀_bot, ← EReal.coe_sub, sub_self]; rfl
      have hk_fin : ∀ z ∈ C, TauCeti.fenchelConjugate (innerₗ _) Λ z ≠ ⊤ ∧
          TauCeti.fenchelConjugate (innerₗ _) Λ z ≠ ⊥ := fun z hz ↦
        ⟨by dsimp [Λ]; rw [fenchelConjugate_shift_neg ht₀_top ht₀_bot z]
            exact EReal.add_ne_top (EReal.coe_ne_top _)
              (fenchelConjugate_ne_top_of_mem_image_neg_grad hf_inGamma0 hf_smooth hB_int himg hz),
         TauCeti.fenchelConjugate_ne_bot (innerₗ _) (by rw [hΛ0]; exact EReal.zero_ne_top) z⟩
      have hIy_lt_top : legendreRate Λ y < ⊤ := by
        rw [legendreRate_apply,
          toENNReal_eq_ofReal_toReal (nonneg_fenchelConjugate_of_zero hΛ0 y) (hk_fin y hy).1]
        exact ENNReal.ofReal_lt_top
      have hI_le_y : I_inf ≤ legendreRate Λ y :=
        sInf_le (mem_image_of_mem _ (mem_closedBall_self hδ.le))
      have hI_fin : I_inf ≠ ⊤ := (hI_le_y.trans_lt hIy_lt_top).ne
      rw [← EReal.coe_ennreal_toReal hI_fin, ← EReal.coe_neg, EReal.coe_eq_coe_iff] at heq_lim
      have hI_toReal_le : I_inf.toReal ≤ k y := by
        have h1 := ENNReal.toReal_mono hIy_lt_top.ne hI_le_y
        rwa [legendreRate_apply,
          toENNReal_eq_ofReal_toReal (nonneg_fenchelConjugate_of_zero hΛ0 y) (hk_fin y hy).1,
          ENNReal.toReal_ofReal (EReal.toReal_nonneg (nonneg_fenchelConjugate_of_zero hΛ0 y))]
          at h1
      have hI_toReal_ge : k y - ε_tol / 2 ≤ I_inf.toReal := by
        by_cases hneg : k y - ε_tol / 2 ≤ 0
        · exact hneg.trans ENNReal.toReal_nonneg
        · refine (ENNReal.ofReal_le_iff_le_toReal hI_fin).mp (le_sInf ?_)
          rintro _ ⟨z, hz, rfl⟩
          rw [legendreRate_apply, toENNReal_eq_ofReal_toReal
            (nonneg_fenchelConjugate_of_zero hΛ0 z) (hk_fin z (hδ_C hz)).1]
          refine ENNReal.ofReal_le_ofReal ?_
          have hdist_z : dist z y < δ₂ := (mem_closedBall.mp hz).trans_lt (by
            have h1 := min_le_right (δ₀ / 2) (min (δ₁ / 2) (δ₂ / 2))
            have h2 := min_le_right (δ₁ / 2) (δ₂ / 2); dsimp [δ]; linarith)
          have hk_lt := hk_ball hdist_z; rw [Real.dist_eq] at hk_lt
          linarith [(abs_lt.mp hk_lt).1]
      have hsup_ge : g y ≤ sSup (g '' closedBall y δ) := le_csSup
        (((isCompact_closedBall y δ).image_of_continuousOn
          ((hs'_cont.sub (continuous_const.inner continuous_id).continuousOn).mono hδ_C)).bddAbove)
        (mem_image_of_mem g (mem_closedBall_self hδ.le))
      have hsup_le : sSup (g '' closedBall y δ) ≤ g y + ε_tol / 2 := by
        refine csSup_le ⟨g y, mem_image_of_mem g (mem_closedBall_self hδ.le)⟩ ?_
        rintro _ ⟨z, hz, rfl⟩
        have hdist_z : dist z y < δ₁ := (mem_closedBall.mp hz).trans_lt (by
          have h1 := min_le_right (δ₀ / 2) (min (δ₁ / 2) (δ₂ / 2))
          have h2 := min_le_left (δ₁ / 2) (δ₂ / 2); dsimp [δ]; linarith)
        have hg_lt := hg_ball hdist_z; rw [Real.dist_eq] at hg_lt
        linarith [(abs_lt.mp hg_lt).2]
      have hshift_y : k y = ⟪t₀, y⟫_ℝ + (f t₀).toReal +
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) f (-y)).toReal := by
        have hsh := fenchelConjugate_shift_neg ht₀_top ht₀_bot y
        have hf_top := fenchelConjugate_ne_top_of_mem_image_neg_grad hf_inGamma0 hf_smooth hB_int
          himg hy
        have hf_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ _) ht₀_top (-y)
        dsimp [k, Λ]
        conv_lhs => rw [hsh, ← EReal.coe_toReal hf_top hf_bot, ← EReal.coe_add, EReal.toReal_coe]
      dsimp [g] at hsup_ge hsup_le; rw [abs_le]; constructor <;> linarith
    have hzero : |s' y +
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) f (-y)).toReal| = 0 :=
      le_antisymm (by by_contra hpos; push Not at hpos; linarith [hdiff_le _ (half_pos hpos)])
        (abs_nonneg _)
    linarith [abs_eq_zero.mp hzero]
  rw [← hs'_eq x hx]
  have hu := Metric.tendstoUniformlyOn_iff.mp (hunif {x} isCompact_singleton
    (singleton_subset_iff.mpr hx))
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hu ε hε] with k hk; simpa [dist_comm] using hk x rfl

/-- General `ℝ^d` entropy convergence theorem (`thm:entropy convergence`, `main.tex:310-331`,
`978-1053`), compact-uniform form for eventually log-concave sequences (`n₀ ≤ n`, `1 ≤ n₀`). -/
theorem tendstoUniformlyOn_entropy_of_logConcave_eventually {d : ℕ}
    {C B : Set (EuclideanSpace ℝ (Fin d))} (hC_ne : C.Nonempty) (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) (hB_ne : B.Nonempty) (hB_open : IsOpen B)
    {Z : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hZ_lc : ∀ n, n₀ ≤ n → Convex.LogConcaveOn ((n : ℝ) • C) (Z n))
    (hZ_bdd : ∀ x ∈ C, BddAbove (Set.range fun n : ℕ ↦ |(n : ℝ)⁻¹ * Real.log (Z n ((n : ℝ) • x))|))
    {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hQ_fin : ∀ n, n₀ ≤ n → ∀ t ∈ B,
      ∫⁻ X in (n : ℝ) • C, ENNReal.ofReal (Real.exp (-⟪t, X⟫_ℝ) * Z n X) < ⊤)
    (hQ_lim : ∀ t : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : EReal) *
        ENNReal.log (∫⁻ X in (n : ℝ) • C, ENNReal.ofReal (Real.exp (-⟪t, X⟫_ℝ) * Z n X)))
        atTop (𝓝 (f t)))
    (hB_sub : B ⊆ {t : EuclideanSpace ℝ (Fin d) | f t ≠ ⊤})
    (hf_inGamma0 : VariationalAnalysis.InGamma0 f)
    (hf_smooth : VariationalAnalysis.IsEssentiallySmooth f)
    (himg : (fun z ↦ -gradient (fun w ↦ (f w).toReal) z) '' B = C)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKC : K ⊆ C) :
    TendstoUniformlyOn
      (fun (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) ↦ (n : ℝ)⁻¹ * Real.log (Z n ((n : ℝ) • x)))
      (fun x ↦ -(TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) f (-x)).toReal)
      atTop K := by
  have hpt : ∀ x ∈ C,
      Tendsto (fun n : ℕ ↦ -((n : ℝ)⁻¹ * Real.log (Z n ((n : ℝ) • x)))) atTop
        (𝓝 (-(-(TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) f (-x)).toReal))) :=
    fun x hx ↦ (tendsto_entropy_of_logConcave_eventually hC_ne hC_open hC_conv hB_ne hB_open hn₀
      hZ_lc hZ_bdd hQ_fin hQ_lim hB_sub hf_inGamma0 hf_smooth himg hx).neg
  have hunif := ConvexOn.tendstoUniformlyOn_of_tendsto hC_open hK hKC
    (convexOn_neg_scaled_log hn₀ hZ_lc) hpt
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε; filter_upwards [hunif ε hε] with n hn x hx; simpa only [dist_neg_neg] using hn x hx

/-- Supremum-norm form of `tendstoUniformlyOn_entropy_of_logConcave_eventually`. -/
theorem tendsto_sup_abs_entropy_of_logConcave_eventually {d : ℕ}
    {C B : Set (EuclideanSpace ℝ (Fin d))} (hC_ne : C.Nonempty) (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) (hB_ne : B.Nonempty) (hB_open : IsOpen B)
    {Z : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hZ_lc : ∀ n : ℕ, n₀ ≤ n → Convex.LogConcaveOn ((n : ℝ) • C) (Z n))
    (hZ_bdd : ∀ x ∈ C, BddAbove (Set.range fun n : ℕ ↦ |(n : ℝ)⁻¹ * Real.log (Z n ((n : ℝ) • x))|))
    {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hQ_fin : ∀ n : ℕ, n₀ ≤ n → ∀ t ∈ B,
      ∫⁻ X in (n : ℝ) • C, ENNReal.ofReal (Real.exp (-⟪t, X⟫_ℝ) * Z n X) < ⊤)
    (hQ_lim : ∀ t : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : EReal) *
        ENNReal.log (∫⁻ X in (n : ℝ) • C, ENNReal.ofReal (Real.exp (-⟪t, X⟫_ℝ) * Z n X)))
        atTop (𝓝 (f t)))
    (hB_sub : B ⊆ {t : EuclideanSpace ℝ (Fin d) | f t ≠ ⊤})
    (hf_inGamma0 : VariationalAnalysis.InGamma0 f)
    (hf_smooth : VariationalAnalysis.IsEssentiallySmooth f)
    (himg : (fun z ↦ -gradient (fun w ↦ (f w).toReal) z) '' B = C)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKC : K ⊆ C) :
    Tendsto (fun n : ℕ ↦
      sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦
        |(n : ℝ)⁻¹ * Real.log (Z n ((n : ℝ) • x)) -
          -(TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) f (-x)).toReal|) '' K))
      atTop (𝓝 0) :=
  tendsto_sup_abs_of_tendstoUniformlyOn (tendstoUniformlyOn_entropy_of_logConcave_eventually hC_ne
    hC_open hC_conv hB_ne hB_open hn₀ hZ_lc hZ_bdd hQ_fin hQ_lim hB_sub hf_inGamma0 hf_smooth
    himg hK hKC)

/-- General `ℝ^d` entropy convergence theorem (`thm:entropy convergence`, `main.tex:310-331`,
`978-1053`) for log-concave sequences defined for all `1 ≤ n`. -/
theorem tendstoUniformlyOn_entropy_of_logConcave {d : ℕ}
    {C B : Set (EuclideanSpace ℝ (Fin d))} (hC_ne : C.Nonempty) (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) (hB_ne : B.Nonempty) (hB_open : IsOpen B)
    {Z : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hZ_lc : ∀ n : ℕ, 1 ≤ n → Convex.LogConcaveOn ((n : ℝ) • C) (Z n))
    (hZ_bdd : ∀ x ∈ C, BddAbove (Set.range fun n : ℕ ↦ |(n : ℝ)⁻¹ * Real.log (Z n ((n : ℝ) • x))|))
    {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hQ_fin : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ B,
      ∫⁻ X in (n : ℝ) • C, ENNReal.ofReal (Real.exp (-⟪t, X⟫_ℝ) * Z n X) < ⊤)
    (hQ_lim : ∀ t : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : EReal) *
        ENNReal.log (∫⁻ X in (n : ℝ) • C, ENNReal.ofReal (Real.exp (-⟪t, X⟫_ℝ) * Z n X)))
        atTop (𝓝 (f t)))
    (hB_sub : B ⊆ {t : EuclideanSpace ℝ (Fin d) | f t ≠ ⊤})
    (hf_inGamma0 : VariationalAnalysis.InGamma0 f)
    (hf_leg : VariationalAnalysis.IsLegendre f)
    (himg : (fun z ↦ -gradient (fun w ↦ (f w).toReal) z) '' B = C)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKC : K ⊆ C) :
    TendstoUniformlyOn
      (fun (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) ↦ (n : ℝ)⁻¹ * Real.log (Z n ((n : ℝ) • x)))
      (fun x ↦ sInf {r : ℝ | ∃ t : EuclideanSpace ℝ (Fin d),
        f t ≠ ⊤ ∧ r = ⟪t, x⟫_ℝ + (f t).toReal})
      atTop K := by
  refine (tendstoUniformlyOn_entropy_of_logConcave_eventually hC_ne hC_open hC_conv hB_ne hB_open
    (le_refl 1) hZ_lc hZ_bdd hQ_fin hQ_lim hB_sub hf_inGamma0 hf_leg.isEssentiallySmooth himg
    hK hKC).congr_right fun x hx ↦ ?_
  exact neg_fenchelConjugate_toReal_eq_sInf hf_inGamma0
    (fenchelConjugate_ne_top_of_mem_image_neg_grad hf_inGamma0 hf_leg.isEssentiallySmooth
      (interior_maximal hB_sub hB_open) himg (hKC hx))

/-- Supremum-norm headline form of `thm:entropy convergence` (`main.tex:328`). -/
theorem tendsto_sup_abs_entropy_of_logConcave {d : ℕ}
    {C B : Set (EuclideanSpace ℝ (Fin d))} (hC_ne : C.Nonempty) (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) (hB_ne : B.Nonempty) (hB_open : IsOpen B)
    {Z : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hZ_lc : ∀ n : ℕ, 1 ≤ n → Convex.LogConcaveOn ((n : ℝ) • C) (Z n))
    (hZ_bdd : ∀ x ∈ C, BddAbove (Set.range fun n : ℕ ↦ |(n : ℝ)⁻¹ * Real.log (Z n ((n : ℝ) • x))|))
    {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hQ_fin : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ B,
      ∫⁻ X in (n : ℝ) • C, ENNReal.ofReal (Real.exp (-⟪t, X⟫_ℝ) * Z n X) < ⊤)
    (hQ_lim : ∀ t : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : EReal) *
        ENNReal.log (∫⁻ X in (n : ℝ) • C, ENNReal.ofReal (Real.exp (-⟪t, X⟫_ℝ) * Z n X)))
        atTop (𝓝 (f t)))
    (hB_sub : B ⊆ {t : EuclideanSpace ℝ (Fin d) | f t ≠ ⊤})
    (hf_inGamma0 : VariationalAnalysis.InGamma0 f)
    (hf_leg : VariationalAnalysis.IsLegendre f)
    (himg : (fun z ↦ -gradient (fun w ↦ (f w).toReal) z) '' B = C)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKC : K ⊆ C) :
    Tendsto (fun n : ℕ ↦
      sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦
        |(n : ℝ)⁻¹ * Real.log (Z n ((n : ℝ) • x)) -
          sInf {r : ℝ | ∃ t : EuclideanSpace ℝ (Fin d),
            f t ≠ ⊤ ∧ r = ⟪t, x⟫_ℝ + (f t).toReal}|) '' K))
      atTop (𝓝 0) :=
  tendsto_sup_abs_of_tendstoUniformlyOn (tendstoUniformlyOn_entropy_of_logConcave hC_ne hC_open
    hC_conv hB_ne hB_open hZ_lc hZ_bdd hQ_fin hQ_lim hB_sub hf_inGamma0 hf_leg himg
    hK hKC)

end MainGeneralTheorem

end Papers.arxiv_2310_02899
