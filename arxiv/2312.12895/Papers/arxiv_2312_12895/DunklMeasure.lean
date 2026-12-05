module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Junker, "On the Path Integral
   Formulation of Wigner-Dunkl Quantum Mechanics", arXiv:2312.12895,
   https://arxiv.org/abs/2312.12895, DOI: https://doi.org/10.1088/1751-8121/ad213d. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BesselHankel.Measure

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Reflection, Parity Projectors, and Weighted Dunkl Measure

Formalization of the reflection operator, parity projectors, and weighted Dunkl measure on `ℝ`
from Sections 1 and 5 of Georg Junker, *"On the Path Integral Formulation of Wigner-Dunkl Quantum
Mechanics"* (`arXiv:2312.12895v1`), built on canonical `Mathlib` and `PaperLib` carriers under
standard Lean axioms.

## Main declarations

* Reflection and parity projectors (`\eqref{Rdef}`, `\eqref{Projectors}`, `\eqref{Pprop}`):
  `reflectionOp`, `IsEvenFun`, `IsOddFun`, `evenProj`, `oddProj`.
* Weighted Dunkl measure (`\eqref{prod}`): `dunklMeasure`,
  `dunklMeasure_restrict_Ioi_eq_besselMeasure1D`, `measurePreserving_neg_dunklMeasure`,
  `isLocallyFiniteMeasure_dunklMeasure`, `sigmaFinite_dunklMeasure`,
  `integral_dunklMeasure_eq_integral`, `integral_dunklMeasure_of_isOddFun`,
  `integral_dunklMeasure_of_isEvenFun`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2312_12895

/-! ### 1. Reflection Operator and Parity Projectors -/

section Parity

variable {E : Type*}

/-- Reflection operator `(R f)(x) = f(-x)` on functions on `ℝ` (`\eqref{Rdef}`). -/
def reflectionOp (f : ℝ → E) (x : ℝ) : E := f (-x)

/-- Definitional unfolding of `reflectionOp`. -/
theorem reflectionOp_def (f : ℝ → E) : reflectionOp f = fun x ↦ f (-x) := by rfl

/-- Pointwise evaluation of `reflectionOp`. -/
@[simp] theorem reflectionOp_apply (f : ℝ → E) (x : ℝ) : reflectionOp f x = f (-x) := by rfl

/-- `reflectionOp` is an involution: `R(R f) = f`. -/
@[simp] theorem reflectionOp_involutive (f : ℝ → E) : reflectionOp (reflectionOp f) = f := by
  ext x; simp

/-- `reflectionOp` commutes with pointwise addition. -/
theorem reflectionOp_add [Add E] (f g : ℝ → E) :
    reflectionOp (f + g) = reflectionOp f + reflectionOp g := by rfl

/-- `reflectionOp` commutes with pointwise negation. -/
theorem reflectionOp_neg [Neg E] (f : ℝ → E) :
    reflectionOp (-f) = -reflectionOp f := by rfl

/-- `reflectionOp` commutes with scalar multiplication. -/
theorem reflectionOp_smul {R : Type*} [SMul R E] (c : R) (f : ℝ → E) :
    reflectionOp (c • f) = c • reflectionOp f := by rfl

/-- `reflectionOp` commutes with pointwise multiplication. -/
theorem reflectionOp_mul [Mul E] (f g : ℝ → E) :
    reflectionOp (f * g) = reflectionOp f * reflectionOp g := by rfl

/-- Predicate asserting that `f : ℝ → E` is an even function (`f(-x) = f(x)`). -/
def IsEvenFun (f : ℝ → E) : Prop := ∀ x, f (-x) = f x

/-- Definitional unfolding of `IsEvenFun`. -/
theorem isEvenFun_def (f : ℝ → E) : IsEvenFun f ↔ ∀ x, f (-x) = f x := Iff.rfl

/-- Characterization of `IsEvenFun` in terms of `reflectionOp`. -/
@[simp] theorem isEvenFun_iff_reflectionOp (f : ℝ → E) :
    IsEvenFun f ↔ reflectionOp f = f := ⟨fun h ↦ funext h, fun h x ↦ congrFun h x⟩

/-- Predicate asserting that `f : ℝ → E` is an odd function (`f(-x) = -f(x)`). -/
def IsOddFun [Neg E] (f : ℝ → E) : Prop := ∀ x, f (-x) = -f x

/-- Definitional unfolding of `IsOddFun`. -/
theorem isOddFun_def [Neg E] (f : ℝ → E) : IsOddFun f ↔ ∀ x, f (-x) = -f x := Iff.rfl

/-- Characterization of `IsOddFun` in terms of `reflectionOp`. -/
@[simp] theorem isOddFun_iff_reflectionOp [Neg E] (f : ℝ → E) :
    IsOddFun f ↔ reflectionOp f = -f := ⟨fun h ↦ funext h, fun h x ↦ congrFun h x⟩

/-- Any odd function into a real vector space vanishes at the origin. -/
theorem IsOddFun.apply_zero [AddCommGroup E] [Module ℝ E] {f : ℝ → E} (hf : IsOddFun f) :
    f 0 = 0 := by
  have h : f 0 = -f 0 := by simpa using hf 0
  exact (smul_eq_zero_iff_right (two_ne_zero (α := ℝ))).mp
    (by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h)

variable [AddCommGroup E] [Module ℝ E]

/-- Even parity projector `P_+ f = (1/2) • (f + R f)` (`\eqref{Projectors}`). -/
def evenProj (f : ℝ → E) (x : ℝ) : E := (1 / 2 : ℝ) • (f x + reflectionOp f x)

/-- Definitional unfolding of `evenProj`. -/
theorem evenProj_def (f : ℝ → E) :
    evenProj f = fun x ↦ (1 / 2 : ℝ) • (f x + reflectionOp f x) := by rfl

/-- Pointwise evaluation of `evenProj`. -/
@[simp] theorem evenProj_apply (f : ℝ → E) (x : ℝ) :
    evenProj f x = (1 / 2 : ℝ) • (f x + f (-x)) := by rfl

/-- Odd parity projector `P_- f = (1/2) • (f - R f)` (`\eqref{Projectors}`). -/
def oddProj (f : ℝ → E) (x : ℝ) : E := (1 / 2 : ℝ) • (f x - reflectionOp f x)

/-- Definitional unfolding of `oddProj`. -/
theorem oddProj_def (f : ℝ → E) :
    oddProj f = fun x ↦ (1 / 2 : ℝ) • (f x - reflectionOp f x) := by rfl

/-- Pointwise evaluation of `oddProj`. -/
@[simp] theorem oddProj_apply (f : ℝ → E) (x : ℝ) :
    oddProj f x = (1 / 2 : ℝ) • (f x - f (-x)) := by rfl

/-- Completeness `P_+ f + P_- f = f` (`\eqref{Pprop}`). -/
@[simp] theorem evenProj_add_oddProj (f : ℝ → E) : evenProj f + oddProj f = f := by
  ext x; simp only [Pi.add_apply, evenProj_apply, oddProj_apply, ← smul_add]
  rw [show f x + f (-x) + (f x - f (-x)) = (2 : ℝ) • f x by rw [two_smul]; abel, smul_smul]
  norm_num

/-- Difference relation `P_+ f - P_- f = R f`. -/
@[simp] theorem evenProj_sub_oddProj (f : ℝ → E) :
    evenProj f - oddProj f = reflectionOp f := by
  ext x; simp only [Pi.sub_apply, evenProj_apply, oddProj_apply, reflectionOp_apply, ← smul_sub]
  rw [show f x + f (-x) - (f x - f (-x)) = (2 : ℝ) • f (-x) by rw [two_smul]; abel, smul_smul]
  norm_num

/-- `evenProj f` is always even. -/
theorem isEvenFun_evenProj (f : ℝ → E) : IsEvenFun (evenProj f) := fun x ↦ by simp [add_comm]

/-- `oddProj f` is always odd. -/
theorem isOddFun_oddProj (f : ℝ → E) : IsOddFun (oddProj f) := fun x ↦ by simp [← smul_neg]

/-- `R (P_+ f) = P_+ f`. -/
@[simp] theorem reflectionOp_evenProj (f : ℝ → E) : reflectionOp (evenProj f) = evenProj f :=
  (isEvenFun_iff_reflectionOp _).mp (isEvenFun_evenProj f)

/-- `R (P_- f) = - P_- f`. -/
@[simp] theorem reflectionOp_oddProj (f : ℝ → E) : reflectionOp (oddProj f) = -oddProj f :=
  (isOddFun_iff_reflectionOp _).mp (isOddFun_oddProj f)

/-- Idempotence `P_+^2 = P_+` (`\eqref{Pprop}`). -/
@[simp] theorem evenProj_evenProj (f : ℝ → E) : evenProj (evenProj f) = evenProj f := by
  ext x; simp only [evenProj_apply, neg_neg]
  rw [add_comm (f (-x)) (f x), ← two_smul ℝ, smul_smul, smul_smul]; norm_num

/-- Idempotence `P_-^2 = P_-` (`\eqref{Pprop}`). -/
@[simp] theorem oddProj_oddProj (f : ℝ → E) : oddProj (oddProj f) = oddProj f := by
  ext x; simp only [oddProj_apply, neg_neg, ← smul_sub]
  rw [show (f x - f (-x)) - (f (-x) - f x) = (2 : ℝ) • (f x - f (-x)) by
    rw [two_smul]; abel, smul_smul, smul_smul]; norm_num

/-- Orthogonality `P_+ P_- = 0` (`\eqref{Pprop}`). -/
@[simp] theorem evenProj_oddProj (f : ℝ → E) : evenProj (oddProj f) = 0 := by
  ext x; simp only [evenProj_apply, oddProj_apply, neg_neg, Pi.zero_apply, ← smul_add]
  rw [show (f x - f (-x)) + (f (-x) - f x) = 0 by abel, smul_zero, smul_zero]

/-- Orthogonality `P_- P_+ = 0` (`\eqref{Pprop}`). -/
@[simp] theorem oddProj_evenProj (f : ℝ → E) : oddProj (evenProj f) = 0 := by
  ext x; simp only [oddProj_apply, evenProj_apply, neg_neg, Pi.zero_apply, ← smul_sub]
  rw [show (f x + f (-x)) - (f (-x) + f x) = 0 by abel, smul_zero, smul_zero]

/-- `P_+ f = f` if and only if `f` is even. -/
theorem evenProj_eq_self_iff (f : ℝ → E) : evenProj f = f ↔ IsEvenFun f :=
  ⟨fun h ↦ h ▸ isEvenFun_evenProj f, fun h ↦ by ext x; simp [h x, ← two_smul ℝ, smul_smul]⟩

/-- `P_- f = f` if and only if `f` is odd. -/
theorem oddProj_eq_self_iff (f : ℝ → E) : oddProj f = f ↔ IsOddFun f :=
  ⟨fun h ↦ h ▸ isOddFun_oddProj f,
    fun h ↦ by ext x; simp [h x, sub_neg_eq_add, ← two_smul ℝ, smul_smul]⟩

end Parity

/-! ### 2. Weighted Dunkl Measure on `ℝ` -/

section DunklMeasure

private theorem measurable_dunklDensity (ν : ℝ) :
    Measurable fun x : ℝ ↦ ENNReal.ofReal (|x| ^ (2 * ν)) :=
  ENNReal.measurable_ofReal.comp (continuous_abs.measurable.pow_const (2 * ν))

/-- Weighted Dunkl measure `|x|^(2ν) dx` on `ℝ` (`\eqref{prod}`). -/
def dunklMeasure (ν : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (|x| ^ (2 * ν))

/-- Definitional unfolding of `dunklMeasure`. -/
theorem dunklMeasure_def (ν : ℝ) :
    dunklMeasure ν = volume.withDensity fun x ↦ ENNReal.ofReal (|x| ^ (2 * ν)) := by rfl

/-- `dunklMeasure ν` assigns zero measure to `{0}`. -/
@[simp] theorem dunklMeasure_singleton_zero (ν : ℝ) : dunklMeasure ν ({0} : Set ℝ) = 0 := by
  rw [dunklMeasure_def]; exact withDensity_absolutelyContinuous volume _ (by simp)

/-- `dunklMeasure ν` is absolutely continuous with respect to Lebesgue measure. -/
theorem dunklMeasure_absolutelyContinuous (ν : ℝ) : dunklMeasure ν ≪ volume := by
  rw [dunklMeasure_def]; exact withDensity_absolutelyContinuous volume _

/-- Lebesgue measure is absolutely continuous with respect to `dunklMeasure ν`. -/
theorem volume_absolutelyContinuous_dunklMeasure (ν : ℝ) : volume ≪ dunklMeasure ν := by
  rw [dunklMeasure_def]
  refine withDensity_absolutelyContinuous' (measurable_dunklDensity ν).aemeasurable ?_
  filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 0} = 0)] with x hx
  exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hx) _)).ne'

/-- `dunklMeasure ν` and Lebesgue measure have the same null sets. -/
theorem dunklMeasure_ae_iff_volume_ae (ν : ℝ) {E : Type*} {f g : ℝ → E} :
    f =ᵐ[dunklMeasure ν] g ↔ f =ᵐ[volume] g :=
  ⟨fun h ↦ h.filter_mono (volume_absolutelyContinuous_dunklMeasure ν).ae_le,
    fun h ↦ h.filter_mono (dunklMeasure_absolutelyContinuous ν).ae_le⟩

/-- Restricting `dunklMeasure ν` to `(0, ∞)` yields `besselMeasure1D (2 * ν)`. -/
theorem dunklMeasure_restrict_Ioi_eq_besselMeasure1D (ν : ℝ) :
    (dunklMeasure ν).restrict (Set.Ioi 0) = besselMeasure1D (2 * ν) := by
  rw [dunklMeasure_def, restrict_withDensity measurableSet_Ioi, ← besselMeasure1D_restrict_Ioi,
    besselMeasure1D_def, restrict_withDensity measurableSet_Ioi]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := mem_Ioi.mp hx
  simp [hx0, abs_of_pos hx0]

/-- Negation `x ↦ -x` preserves `dunklMeasure ν`. -/
theorem measurePreserving_neg_dunklMeasure (ν : ℝ) :
    MeasurePreserving Neg.neg (dunklMeasure ν) (dunklMeasure ν) := by
  refine ⟨measurable_neg, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs, dunklMeasure_def,
    withDensity_apply _ (hs.preimage measurable_neg), withDensity_apply _ hs,
    ← lintegral_indicator (hs.preimage measurable_neg), ← lintegral_indicator hs]
  have h_ind : (Neg.neg ⁻¹' s).indicator (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ (2 * ν))) =
      fun x ↦ s.indicator (fun y : ℝ ↦ ENNReal.ofReal (|y| ^ (2 * ν))) (-x) := by
    ext x; by_cases hx : -x ∈ s <;> simp [hx, abs_neg]
  rw [h_ind]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb
    (Homeomorph.neg ℝ).measurableEmbedding _

/-- `dunklMeasure ν` is locally finite for `ν > -1/2` (`\eqref{prod}`). -/
theorem isLocallyFiniteMeasure_dunklMeasure {ν : ℝ} (hν : -1 / 2 < ν) :
    IsLocallyFiniteMeasure (dunklMeasure ν) := by
  have h2ν : -1 < 2 * ν := by linarith
  have hbound (a b : ℝ) : dunklMeasure ν (Set.Ioi 0 ∩ Set.Ioo a b) < ⊤ := by
    rw [inter_comm, ← Measure.restrict_apply measurableSet_Ioo,
      dunklMeasure_restrict_Ioi_eq_besselMeasure1D, ← besselMeasure1D_restrict_Ioi,
      Measure.restrict_apply measurableSet_Ioo]
    calc besselMeasure1D (2 * ν) (Set.Ioo a b ∩ Set.Ioi 0)
        ≤ besselMeasure1D (2 * ν) (Set.Ioo 0 (max 0 b)) :=
          measure_mono fun _ hy ↦ ⟨hy.2, hy.1.2.trans_le (le_max_right _ _)⟩
      _ < ⊤ := by rw [besselMeasure1D_Ioo h2ν le_rfl (le_max_left _ _)]; exact ENNReal.ofReal_lt_top
  refine ⟨fun x ↦ ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  have hsplit : Set.Ioo (x - 1) (x + 1) ⊆
      (Set.Iio 0 ∩ Set.Ioo (x - 1) (x + 1)) ∪
        ({0} ∪ (Set.Ioi 0 ∩ Set.Ioo (x - 1) (x + 1))) := fun y hy ↦ by
    rcases lt_trichotomy y 0 with hlt | rfl | hgt
    · exact Or.inl ⟨hlt, hy⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hgt, hy⟩)
  have hIio : dunklMeasure ν (Set.Iio 0 ∩ Set.Ioo (x - 1) (x + 1)) < ⊤ := by
    have him : Set.Iio (0 : ℝ) ∩ Set.Ioo (x - 1) (x + 1) =
        Neg.neg ⁻¹' (Set.Ioi 0 ∩ Set.Ioo (-(x + 1)) (-(x - 1))) := by
      ext y; simp only [mem_inter_iff, mem_Iio, mem_Ioo, mem_preimage, mem_Ioi]
      exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨neg_pos.mpr h0, by linarith, by linarith⟩,
        fun ⟨h0, h1, h2⟩ ↦ ⟨neg_pos.mp h0, by linarith, by linarith⟩⟩
    rw [him, ← Measure.map_apply measurable_neg (measurableSet_Ioi.inter measurableSet_Ioo),
      (measurePreserving_neg_dunklMeasure ν).map_eq]
    exact hbound _ _
  exact (measure_mono hsplit).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
    ⟨hIio, (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨by simp, hbound _ _⟩)⟩))

/-- `dunklMeasure ν` is `σ`-finite for `ν > -1/2`. -/
theorem sigmaFinite_dunklMeasure {ν : ℝ} (hν : -1 / 2 < ν) : SigmaFinite (dunklMeasure ν) :=
  have := isLocallyFiniteMeasure_dunklMeasure hν; inferInstance

/-- Bochner integral against `dunklMeasure ν` as a weighted Lebesgue integral (`\eqref{prod}`). -/
theorem integral_dunklMeasure_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : ℝ) (f : ℝ → E) :
    ∫ x, f x ∂(dunklMeasure ν) = ∫ x, (|x| ^ (2 * ν)) • f x := by
  rw [dunklMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_dunklDensity ν) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg x) _)]

/-- Integrability criterion with respect to `dunklMeasure ν`. -/
theorem integrable_dunklMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : ℝ) (f : ℝ → E) :
    Integrable f (dunklMeasure ν) ↔ Integrable (fun x ↦ (|x| ^ (2 * ν)) • f x) := by
  rw [dunklMeasure_def, integrable_withDensity_iff_integrable_smul'
    (measurable_dunklDensity ν) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg x) _)]

/-- Reflection invariance of the integral against `dunklMeasure ν`. -/
theorem integral_dunklMeasure_comp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : ℝ) (f : ℝ → E) :
    ∫ x, f (-x) ∂(dunklMeasure ν) = ∫ x, f x ∂(dunklMeasure ν) := by
  have hme : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
  have h := (hme.integral_map (μ := dunklMeasure ν) f).symm
  rwa [(measurePreserving_neg_dunklMeasure ν).map_eq] at h

/-- The integral of an odd function against `dunklMeasure ν` vanishes. -/
theorem integral_dunklMeasure_of_isOddFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : ℝ) {f : ℝ → E} (hf : IsOddFun f) : ∫ x, f x ∂(dunklMeasure ν) = 0 := by
  have hneg : ∫ x, f (-x) ∂(dunklMeasure ν) = ∫ x, -f x ∂(dunklMeasure ν) :=
    integral_congr_ae (ae_of_all _ hf)
  rw [integral_dunklMeasure_comp_neg, integral_neg] at hneg
  exact (smul_eq_zero_iff_right (two_ne_zero (α := ℝ))).mp
    (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg)

/-- Splitting the integral of an even function against `dunklMeasure ν` onto `(0, ∞)` and
`besselMeasure1D (2 * ν)`. -/
theorem integral_dunklMeasure_of_isEvenFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : ℝ) {f : ℝ → E} (hf : IsEvenFun f) :
    ∫ x, f x ∂(dunklMeasure ν) = (2 : ℝ) • ∫ x, f x ∂(besselMeasure1D (2 * ν)) := by
  rw [integral_dunklMeasure_eq_integral, integral_besselMeasure1D_eq_setIntegral]
  by_cases hI : IntegrableOn (fun x ↦ (x ^ (2 * ν)) • f x) (Set.Ioi 0)
  · have hIoi : IntegrableOn (fun x ↦ (|x| ^ (2 * ν)) • f x) (Set.Ioi 0) :=
      hI.congr_fun (fun x hx ↦ by simp [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
    have hIic : IntegrableOn (fun x ↦ (|x| ^ (2 * ν)) • f x) (Set.Iic 0) := by
      have hmp : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
      rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hmp.integrableOn_map_iff]
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic 0 = Set.Ici 0 := by ext x; simp
      rw [hpre]
      have hIci : IntegrableOn (fun x ↦ (|x| ^ (2 * ν)) • f x) (Set.Ici 0) := by
        rwa [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
      exact hIci.congr_fun
        (fun x _ ↦ by simp [Function.comp_apply, abs_neg, hf x]) measurableSet_Ici
    have hadd := setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic hIoi
    rw [Iic_union_Ioi, Measure.restrict_univ] at hadd
    rw [hadd, two_smul]; congr 1
    · rw [← neg_zero, ← integral_comp_neg_Iic, neg_zero]
      refine setIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
      rw [abs_of_nonpos (mem_Iic.mp hx), hf x]
    · refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [abs_of_pos (mem_Ioi.mp hx)]
  · have hnot : ¬Integrable (fun x ↦ (|x| ^ (2 * ν)) • f x) := fun hi ↦
      hI (hi.integrableOn.congr_fun
        (fun x hx ↦ by simp [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi)
    rw [integral_undef hnot, integral_undef hI, smul_zero]

end DunklMeasure

end Papers.arxiv_2312_12895

end
