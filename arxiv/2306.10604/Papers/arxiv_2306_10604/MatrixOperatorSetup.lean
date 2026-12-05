module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivana Pultarova, "Generalized spectrum of
   second order differential operators: 3D problems", arXiv:2306.10604,
   https://arxiv.org/abs/2306.10604. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10604.OperatorSetup

import PaperLib.Analysis.InnerProductSpace.HilbertComplexification
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

/-!
# General Symmetric Matrix Coefficients and Orthogonal Spectral Invariance

This module extends the weak operator framework of `Papers.«arxiv-2306.10604».OperatorSetup`
(Section 2.1 of Ivana Pultarova, *Generalized spectrum of second order differential operators:
3D problems*, `arXiv:2306.10604`) from diagonal conductivities to general essentially bounded
`3 × 3` real matrix coefficients `K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ`.

## Main declarations

* `Papers.«arxiv-2306.10604».IsEssBoundedMatrixCoeff`: essential boundedness of all nine entries
  `K · i j` on `Ω`.
* `Papers.«arxiv-2306.10604».weightedMatrixOp`, `Papers.«arxiv-2306.10604».preconditionedMatrixOp`,
  `Papers.«arxiv-2306.10604».preconditionedMatrixOpC`: weak matrix-weighted operator `𝒜`,
  preconditioned operator `ℒ⁻¹ 𝒜`, and its Hilbert-space complexification.
* `Papers.«arxiv-2306.10604».mem_spectrum_preconditionedMatrixOpC_of_approx_eigenseq`: approximate
  eigenvalue criterion for `spectrum ℂ (preconditionedMatrixOpC Ω hΩ hK)`.
* `Papers.«arxiv-2306.10604».orthEquiv`, `Papers.«arxiv-2306.10604».orthPreimageOpens`,
  `Papers.«arxiv-2306.10604».orthConjMatrix`,
  `Papers.«arxiv-2306.10604».spectrum_preconditionedMatrixOpC_orthConj`: orthogonal coordinate
  change `x = U y` (`Uᵀ U = I`) and unitary invariance of `spectrum ℂ`.

## Source correspondence

* `main.tex` lines 149–193 (`\subsection{Notation}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_10604

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Matrix NNReal

/-- A `3 × 3` matrix conductivity `K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ` is essentially bounded
on `Ω` when each entry `K · i j` belongs to `L^∞(Ω)`. -/
def IsEssBoundedMatrixCoeff (Ω : Opens Euclid3)
    (K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ i j : Fin 3, MemLp (fun x ↦ K x i j) ∞ (volume.restrict (Ω : Set Euclid3))

@[simp]
theorem isEssBoundedMatrixCoeff_iff (Ω : Opens Euclid3)
    (K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) :
    IsEssBoundedMatrixCoeff Ω K ↔
      ∀ i j : Fin 3, MemLp (fun x ↦ K x i j) ∞ (volume.restrict (Ω : Set Euclid3)) :=
  Iff.rfl

/-- Every essentially bounded diagonal conductivity defines an essentially bounded matrix
conductivity via `diagMatrix`. -/
theorem isEssBoundedMatrixCoeff_diagMatrix {Ω : Opens Euclid3} {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) :
    IsEssBoundedMatrixCoeff Ω (diagMatrix κ) := by
  rw [isEssBoundedDiagCoeff_iff] at hκ
  intro i j
  by_cases hij : i = j
  · subst hij
    have heq : (fun x ↦ diagMatrix κ x i i) = κ i := funext fun x ↦ by simp
    rw [heq]
    exact hκ i
  · have heq : (fun x ↦ diagMatrix κ x i j) = 0 := funext fun x ↦ by simp [hij]
    rw [heq]
    exact MemLp.zero

/-- Every constant `3 × 3` matrix conductivity is essentially bounded on `Ω`. -/
theorem isEssBoundedMatrixCoeff_const (Ω : Opens Euclid3)
    (K₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    IsEssBoundedMatrixCoeff Ω (fun _ ↦ K₀) :=
  fun i j ↦ memLp_top_const (K₀ i j)

/-- A matrix conductivity `K` continuous on `closure Ω` for bounded `Ω` is essentially bounded
on `Ω`. -/
theorem isEssBoundedMatrixCoeff_of_continuousOn {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hcont : ContinuousOn K (closure (Ω : Set Euclid3))) :
    IsEssBoundedMatrixCoeff Ω K := by
  intro i j
  have hcomp : IsCompact (closure (Ω : Set Euclid3)) := hΩ.isCompact_closure
  have hentry : Continuous (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A i j) :=
    continuous_apply_apply i j
  have hcont_ij : ContinuousOn (fun x ↦ K x i j) (closure (Ω : Set Euclid3)) :=
    hentry.comp_continuousOn hcont
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont_ij
  have hmeas : AEStronglyMeasurable (fun x ↦ K x i j)
      (volume.restrict (Ω : Set Euclid3)) :=
    (hcont_ij.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet
  have hfin : Fact (volume (Ω : Set Euclid3) < ⊤) :=
    ⟨lt_of_le_of_lt (measure_mono subset_closure) hcomp.measure_lt_top⟩
  refine MemLp.of_bound hmeas C ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact hC x (subset_closure hx)

private theorem memLp_fin3_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {f : Fin 3 → α → ℝ} (hf : ∀ i : Fin 3, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i : Fin 3, f i x) p μ := by
  have heq : (fun x ↦ ∑ i : Fin 3, f i x) = fun x ↦ (f 0 x + f 1 x) + f 2 x := by
    ext x
    simp [Fin.sum_univ_three]
  rw [heq]
  exact ((hf 0).add (hf 1)).add (hf 2)

private theorem integrable_fin3_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Fin 3 → α → ℝ} (hf : ∀ i : Fin 3, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i : Fin 3, f i x) μ := by
  have heq : (fun x ↦ ∑ i : Fin 3, f i x) = fun x ↦ (f 0 x + f 1 x) + f 2 x := by
    ext x
    simp [Fin.sum_univ_three]
  rw [heq]
  exact ((hf 0).add (hf 1)).add (hf 2)

private theorem memLp_matrix_gradient_coord {Ω : Opens Euclid3} (u : H01 Ω) (i : Fin 3) :
    MemLp (fun x ↦ TauCeti.W1p.gradient u.toW1p x i) 2 (volume.restrict (Ω : Set Euclid3)) := by
  have hgu := Lp.memLp (TauCeti.W1p.gradient u.toW1p)
  have hmeas : AEStronglyMeasurable (fun x ↦ TauCeti.W1p.gradient u.toW1p x i)
      (volume.restrict (Ω : Set Euclid3)) :=
    (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hgu.aestronglyMeasurable
  exact hgu.norm.mono' hmeas (Filter.Eventually.of_forall fun x ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (TauCeti.W1p.gradient u.toW1p x) i)

private theorem integrable_weightedMatrix_term {Ω : Opens Euclid3}
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    (u v : H01 Ω) (i j : Fin 3) :
    Integrable
      (fun x ↦ K x i j *
        (TauCeti.W1p.gradient u.toW1p x j * TauCeti.W1p.gradient v.toW1p x i))
      (volume.restrict (Ω : Set Euclid3)) := by
  have huv_int : Integrable
      (fun x ↦ TauCeti.W1p.gradient u.toW1p x j * TauCeti.W1p.gradient v.toW1p x i)
      (volume.restrict (Ω : Set Euclid3)) :=
    (memLp_matrix_gradient_coord u j).integrable_mul (memLp_matrix_gradient_coord v i)
  exact (hK i j).integrable_mul (memLp_one_iff_integrable.mpr huv_int)

private theorem integrable_weightedMatrix_sum {Ω : Opens Euclid3}
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    (u v : H01 Ω) :
    Integrable
      (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        K x i j * (TauCeti.W1p.gradient u.toW1p x j * TauCeti.W1p.gradient v.toW1p x i))
      (volume.restrict (Ω : Set Euclid3)) :=
  integrable_fin3_sum fun i ↦
    integrable_fin3_sum fun j ↦ integrable_weightedMatrix_term hK u v i j

private def weightedMatrixRawForm (Ω : Opens Euclid3)
    (K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) (u v : H01 Ω) : ℝ :=
  ∫ x in (Ω : Set Euclid3), ∑ i : Fin 3, ∑ j : Fin 3,
    K x i j * (TauCeti.W1p.gradient u.toW1p x j * TauCeti.W1p.gradient v.toW1p x i)

private theorem abs_weightedMatrixRawForm_le {Ω : Opens Euclid3}
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    (u v : H01 Ω) :
    |weightedMatrixRawForm Ω K u v| ≤
      (∑ i : Fin 3, ∑ j : Fin 3,
        (eLpNorm (fun x ↦ K x i j) ∞ (volume.restrict (Ω : Set Euclid3))).toReal) *
        ‖u‖ * ‖v‖ := by
  let B : Fin 3 → Fin 3 → ℝ := fun i j ↦
    (eLpNorm (fun x ↦ K x i j) ∞ (volume.restrict (Ω : Set Euclid3))).toReal
  have hae : ∀ᵐ x ∂volume.restrict (Ω : Set Euclid3), ∀ i j : Fin 3, |K x i j| ≤ B i j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    filter_upwards [ae_le_eLpNormEssSup (f := fun x ↦ K x i j)
      (μ := volume.restrict (Ω : Set Euclid3))] with x hx
    have hx' : ENNReal.ofReal |K x i j| ≤
        eLpNorm (fun x ↦ K x i j) ∞ (volume.restrict (Ω : Set Euclid3)) := by
      rw [eLpNorm_exponent_top (hK i j).aestronglyMeasurable, ← Real.eNorm_eq_ofReal_abs]
      exact hx
    exact (ENNReal.ofReal_le_iff_le_toReal (hK i j).eLpNorm_ne_top).mp hx'
  have hpoint : ∀ᵐ x ∂volume.restrict (Ω : Set Euclid3),
      ‖∑ i : Fin 3, ∑ j : Fin 3,
        K x i j * (TauCeti.W1p.gradient u.toW1p x j * TauCeti.W1p.gradient v.toW1p x i)‖ ≤
      (∑ i : Fin 3, ∑ j : Fin 3, B i j) *
        (‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖) := by
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs]
    calc
      |∑ i : Fin 3, ∑ j : Fin 3,
          K x i j * (TauCeti.W1p.gradient u.toW1p x j * TauCeti.W1p.gradient v.toW1p x i)|
        ≤ ∑ i : Fin 3, |∑ j : Fin 3,
            K x i j * (TauCeti.W1p.gradient u.toW1p x j * TauCeti.W1p.gradient v.toW1p x i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
            |K x i j * (TauCeti.W1p.gradient u.toW1p x j * TauCeti.W1p.gradient v.toW1p x i)| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin 3, ∑ j : Fin 3,
            |K x i j| *
              (|TauCeti.W1p.gradient u.toW1p x j| * |TauCeti.W1p.gradient v.toW1p x i|) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
            B i j * (‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have huj : |TauCeti.W1p.gradient u.toW1p x j| ≤ ‖TauCeti.W1p.gradient u.toW1p x‖ := by
            simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le (TauCeti.W1p.gradient u.toW1p x) j
          have hvi : |TauCeti.W1p.gradient v.toW1p x i| ≤ ‖TauCeti.W1p.gradient v.toW1p x‖ := by
            simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le (TauCeti.W1p.gradient v.toW1p x) i
          exact mul_le_mul (hx i j) (mul_le_mul huj hvi (abs_nonneg _) (norm_nonneg _))
            (by positivity) ENNReal.toReal_nonneg
      _ = (∑ i : Fin 3, ∑ j : Fin 3, B i j) *
            (‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖) := by
          simp_rw [← Finset.sum_mul]
  have hgu_lp := Lp.memLp (TauCeti.W1p.gradient u.toW1p)
  have hgv_lp := Lp.memLp (TauCeti.W1p.gradient v.toW1p)
  have hprod_int : Integrable
      (fun x ↦ ‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖)
      (volume.restrict (Ω : Set Euclid3)) :=
    hgu_lp.norm.integrable_mul hgv_lp.norm
  have hB_nonneg : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, B i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ENNReal.toReal_nonneg
  have hcs : ∫ x in (Ω : Set Euclid3),
      ‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖ ≤
      ‖TauCeti.W1p.gradient u.toW1p‖ * ‖TauCeti.W1p.gradient v.toW1p‖ := by
    have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
    have hgu2 : MemLp (TauCeti.W1p.gradient u.toW1p) (ENNReal.ofReal 2)
        (volume.restrict (Ω : Set Euclid3)) := by
      convert hgu_lp
      norm_num
    have hgv2 : MemLp (TauCeti.W1p.gradient v.toW1p) (ENNReal.ofReal 2)
        (volume.restrict (Ω : Set Euclid3)) := by
      convert hgv_lp
      norm_num
    have hmul := integral_mul_norm_le_Lp_mul_Lq hconj hgu2 hgv2
    have hnu : (∫ a in (Ω : Set Euclid3), ‖TauCeti.W1p.gradient u.toW1p a‖ ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) = ‖TauCeti.W1p.gradient u.toW1p‖ := by
      simp_rw [Real.rpow_two]
      rw [TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    have hnv : (∫ a in (Ω : Set Euclid3), ‖TauCeti.W1p.gradient v.toW1p a‖ ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) = ‖TauCeti.W1p.gradient v.toW1p‖ := by
      simp_rw [Real.rpow_two]
      rw [TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    rwa [hnu, hnv] at hmul
  calc
    |weightedMatrixRawForm Ω K u v|
      = ‖weightedMatrixRawForm Ω K u v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in (Ω : Set Euclid3),
          ‖∑ i : Fin 3, ∑ j : Fin 3,
            K x i j * (TauCeti.W1p.gradient u.toW1p x j * TauCeti.W1p.gradient v.toW1p x i)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x in (Ω : Set Euclid3), (∑ i : Fin 3, ∑ j : Fin 3, B i j) *
          (‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖) :=
      integral_mono_ae (integrable_weightedMatrix_sum hK u v).norm (hprod_int.const_mul _) hpoint
    _ = (∑ i : Fin 3, ∑ j : Fin 3, B i j) * ∫ x in (Ω : Set Euclid3),
          ‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖ :=
      integral_const_mul _ _
    _ ≤ (∑ i : Fin 3, ∑ j : Fin 3, B i j) *
          (‖TauCeti.W1p.gradient u.toW1p‖ * ‖TauCeti.W1p.gradient v.toW1p‖) :=
      mul_le_mul_of_nonneg_left hcs hB_nonneg
    _ ≤ (∑ i : Fin 3, ∑ j : Fin 3, B i j) * (‖u‖ * ‖v‖) := by
      refine mul_le_mul_of_nonneg_left ?_ hB_nonneg
      rw [H01.norm_eq u, H01.norm_eq v]
      exact mul_le_mul
        (TauCeti.W1p.norm_gradient_le u.toW1p) (TauCeti.W1p.norm_gradient_le v.toW1p)
        (norm_nonneg _) (norm_nonneg _)
    _ = (∑ i : Fin 3, ∑ j : Fin 3, B i j) * ‖u‖ * ‖v‖ := by ring

private theorem weightedMatrixRawForm_add_right {Ω : Opens Euclid3}
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    (u v₁ v₂ : H01 Ω) :
    weightedMatrixRawForm Ω K u (v₁ + v₂) =
      weightedMatrixRawForm Ω K u v₁ + weightedMatrixRawForm Ω K u v₂ := by
  simp only [weightedMatrixRawForm]
  have hv12 := TauCeti.W1p.gradient_add v₁.toW1p v₂.toW1p
  have hcongr : (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      K x i j * (TauCeti.W1p.gradient u.toW1p x j *
        TauCeti.W1p.gradient (v₁ + v₂).toW1p x i))
    =ᵐ[volume.restrict (Ω : Set Euclid3)]
    (fun x ↦ (∑ i : Fin 3, ∑ j : Fin 3,
        K x i j * (TauCeti.W1p.gradient u.toW1p x j * TauCeti.W1p.gradient v₁.toW1p x i)) +
      (∑ i : Fin 3, ∑ j : Fin 3,
        K x i j * (TauCeti.W1p.gradient u.toW1p x j * TauCeti.W1p.gradient v₂.toW1p x i))) := by
    filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient v₁.toW1p)
      (TauCeti.W1p.gradient v₂.toW1p)] with x hx
    rw [H01.toW1p_add, hv12, hx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change K x i j * (TauCeti.W1p.gradient u.toW1p x j *
      (TauCeti.W1p.gradient v₁.toW1p x i + TauCeti.W1p.gradient v₂.toW1p x i)) = _
    ring
  rw [integral_congr_ae hcongr,
    integral_add (integrable_weightedMatrix_sum hK u v₁)
      (integrable_weightedMatrix_sum hK u v₂)]

private theorem weightedMatrixRawForm_smul_right {Ω : Opens Euclid3}
    (K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) (u : H01 Ω) (c : ℝ) (v : H01 Ω) :
    weightedMatrixRawForm Ω K u (c • v) = c * weightedMatrixRawForm Ω K u v := by
  simp only [weightedMatrixRawForm]
  have hsmul : TauCeti.W1p.gradient (c • v).toW1p = c • TauCeti.W1p.gradient v.toW1p := by
    rw [H01.toW1p_smul, ← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  have hcongr : (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      K x i j * (TauCeti.W1p.gradient u.toW1p x j *
        TauCeti.W1p.gradient (c • v).toW1p x i))
    =ᵐ[volume.restrict (Ω : Set Euclid3)]
    (fun x ↦ c * ∑ i : Fin 3, ∑ j : Fin 3,
      K x i j * (TauCeti.W1p.gradient u.toW1p x j * TauCeti.W1p.gradient v.toW1p x i)) := by
    filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.gradient v.toW1p)] with x hx
    rw [hsmul, hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change K x i j *
      (TauCeti.W1p.gradient u.toW1p x j * (c * TauCeti.W1p.gradient v.toW1p x i)) = _
    ring
  rw [integral_congr_ae hcongr, integral_const_mul]

private theorem weightedMatrixRawForm_add_left {Ω : Opens Euclid3}
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    (u₁ u₂ v : H01 Ω) :
    weightedMatrixRawForm Ω K (u₁ + u₂) v =
      weightedMatrixRawForm Ω K u₁ v + weightedMatrixRawForm Ω K u₂ v := by
  simp only [weightedMatrixRawForm]
  have hu12 := TauCeti.W1p.gradient_add u₁.toW1p u₂.toW1p
  have hcongr : (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      K x i j * (TauCeti.W1p.gradient (u₁ + u₂).toW1p x j *
        TauCeti.W1p.gradient v.toW1p x i))
    =ᵐ[volume.restrict (Ω : Set Euclid3)]
    (fun x ↦ (∑ i : Fin 3, ∑ j : Fin 3,
        K x i j * (TauCeti.W1p.gradient u₁.toW1p x j * TauCeti.W1p.gradient v.toW1p x i)) +
      (∑ i : Fin 3, ∑ j : Fin 3,
        K x i j * (TauCeti.W1p.gradient u₂.toW1p x j * TauCeti.W1p.gradient v.toW1p x i))) := by
    filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u₁.toW1p)
      (TauCeti.W1p.gradient u₂.toW1p)] with x hx
    rw [H01.toW1p_add, hu12, hx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change K x i j * ((TauCeti.W1p.gradient u₁.toW1p x j + TauCeti.W1p.gradient u₂.toW1p x j) *
      TauCeti.W1p.gradient v.toW1p x i) = _
    ring
  rw [integral_congr_ae hcongr,
    integral_add (integrable_weightedMatrix_sum hK u₁ v)
      (integrable_weightedMatrix_sum hK u₂ v)]

private theorem weightedMatrixRawForm_smul_left {Ω : Opens Euclid3}
    (K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (u v : H01 Ω) :
    weightedMatrixRawForm Ω K (c • u) v = c * weightedMatrixRawForm Ω K u v := by
  simp only [weightedMatrixRawForm]
  have hsmul : TauCeti.W1p.gradient (c • u).toW1p = c • TauCeti.W1p.gradient u.toW1p := by
    rw [H01.toW1p_smul, ← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  have hcongr : (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      K x i j * (TauCeti.W1p.gradient (c • u).toW1p x j *
        TauCeti.W1p.gradient v.toW1p x i))
    =ᵐ[volume.restrict (Ω : Set Euclid3)]
    (fun x ↦ c * ∑ i : Fin 3, ∑ j : Fin 3,
      K x i j * (TauCeti.W1p.gradient u.toW1p x j * TauCeti.W1p.gradient v.toW1p x i)) := by
    filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.gradient u.toW1p)] with x hx
    rw [hsmul, hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change K x i j *
      ((c * TauCeti.W1p.gradient u.toW1p x j) * TauCeti.W1p.gradient v.toW1p x i) = _
    ring
  rw [integral_congr_ae hcongr, integral_const_mul]

private def weightedMatrixBilinMap (Ω : Opens Euclid3)
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K) :
    H01 Ω →ₗ[ℝ] H01 Ω →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := weightedMatrixRawForm Ω K u
      map_add' := fun v₁ v₂ ↦ weightedMatrixRawForm_add_right hK u v₁ v₂
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact weightedMatrixRawForm_smul_right K u c v }
  map_add' u₁ u₂ := by
    ext v
    exact weightedMatrixRawForm_add_left hK u₁ u₂ v
  map_smul' c u := by
    ext v
    simp only [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.coe_mk,
      AddHom.coe_mk]
    exact weightedMatrixRawForm_smul_left K c u v

/-- The matrix-weighted weak operator `𝒜 : H₀¹(Ω) → H⁻¹(Ω)`, defined by
`⟨𝒜 u, v⟩ = ∫_Ω ∇v · K ∇u`. -/
def weightedMatrixOp (Ω : Opens Euclid3) {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hK : IsEssBoundedMatrixCoeff Ω K) : H01 Ω →L[ℝ] H01 Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (weightedMatrixBilinMap Ω hK)
    (∑ i : Fin 3, ∑ j : Fin 3,
      (eLpNorm (fun x ↦ K x i j) ∞ (volume.restrict (Ω : Set Euclid3))).toReal)
    (fun u v ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      exact abs_weightedMatrixRawForm_le hK u v)

theorem weightedMatrixOp_apply {Ω : Opens Euclid3} {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hK : IsEssBoundedMatrixCoeff Ω K) (u v : H01 Ω) :
    weightedMatrixOp Ω hK u v =
      ∫ x in (Ω : Set Euclid3), ∑ i : Fin 3, ∑ j : Fin 3,
        K x i j * (TauCeti.W1p.gradient u.toW1p x j * TauCeti.W1p.gradient v.toW1p x i) := by
  unfold weightedMatrixOp
  rw [LinearMap.mkContinuous₂_apply]
  rfl

/-- Symmetry of `⟨𝒜 u, v⟩` when `K(x)` is symmetric on `Ω`. -/
theorem weightedMatrixOp_comm {Ω : Opens Euclid3} {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hK : IsEssBoundedMatrixCoeff Ω K) (hK_symm : ∀ x ∈ (Ω : Set Euclid3), (K x).IsSymm)
    (u v : H01 Ω) :
    weightedMatrixOp Ω hK u v = weightedMatrixOp Ω hK v u := by
  rw [weightedMatrixOp_apply, weightedMatrixOp_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : K x i j = K x j i := (hK_symm x hx).apply j i
  rw [hij, mul_comm (TauCeti.W1p.gradient u.toW1p x j)]

/-- On diagonal conductivities `diagMatrix κ`, `weightedMatrixOp` agrees with `weightedOp`. -/
theorem weightedMatrixOp_diagMatrix {Ω : Opens Euclid3} {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) :
    weightedMatrixOp Ω (isEssBoundedMatrixCoeff_diagMatrix hκ) = weightedOp Ω hκ := by
  ext u v
  rw [weightedMatrixOp_apply, weightedOp_apply]
  refine integral_congr_ae ?_
  filter_upwards with x
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [diagMatrix_apply, Ne.symm hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The preconditioned operator `ℒ⁻¹ 𝒜 : H₀¹(Ω) → H₀¹(Ω)` for a matrix conductivity `K`. -/
def preconditionedMatrixOp (Ω : Opens Euclid3) (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K) :
    H01 Ω →L[ℝ] H01 Ω :=
  (invLaplacianOp Ω hΩ).comp (weightedMatrixOp Ω hK)

/-- The complexification of `ℒ⁻¹ 𝒜` on `WithLp 2 (Complexification (H01 Ω))` for a matrix
conductivity `K`. -/
abbrev preconditionedMatrixOpC (Ω : Opens Euclid3) (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K) :
    WithLp 2 (TauCeti.Complexification (H01 Ω)) →L[ℂ]
      WithLp 2 (TauCeti.Complexification (H01 Ω)) :=
  (preconditionedMatrixOp Ω hΩ hK).complexifyL2

theorem dirichletInner_preconditionedMatrixOp_eq {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hK : IsEssBoundedMatrixCoeff Ω K) (u v : H01 Ω) :
    dirichletInner Ω (preconditionedMatrixOp Ω hΩ hK u) v = weightedMatrixOp Ω hK u v := by
  rw [dirichletInner_def]
  exact laplacianOp_invLaplacianOp_apply hΩ (weightedMatrixOp Ω hK u) v

theorem preconditionedMatrixOp_diagMatrix {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) :
    preconditionedMatrixOp Ω hΩ (isEssBoundedMatrixCoeff_diagMatrix hκ) =
      preconditionedOp Ω hΩ hκ :=
  ContinuousLinearMap.ext fun u ↦ by
    set d := preconditionedMatrixOp Ω hΩ (isEssBoundedMatrixCoeff_diagMatrix hκ) u -
      preconditionedOp Ω hΩ hκ u
    have hinner : dirichletInner Ω d d = 0 := by
      rw [dirichletInner_sub_left, dirichletInner_preconditionedMatrixOp_eq,
        dirichletInner_preconditionedOp_eq hΩ hκ u d, weightedMatrixOp_diagMatrix, sub_self]
      exact hκ
    have hnorm0 : dirichletNorm Ω d = 0 :=
      sq_eq_zero_iff.mp ((dirichletNorm_sq Ω d).trans hinner)
    obtain ⟨C, _, hpoinc⟩ := norm_le_mul_dirichletNorm_of_isBounded hΩ
    have hd0 : ‖d‖ ≤ 0 := by
      calc
        ‖d‖ ≤ C * dirichletNorm Ω d := hpoinc d
        _ = 0 := by rw [hnorm0, mul_zero]
    have hdn : ‖d‖ = 0 := le_antisymm hd0 (norm_nonneg d)
    have hzero : preconditionedMatrixOp Ω hΩ (isEssBoundedMatrixCoeff_diagMatrix hκ) u -
        preconditionedOp Ω hΩ hκ u = 0 :=
      (norm_eq_zero (a := d)).mp hdn
    exact (sub_eq_zero (G := H01 Ω)).mp hzero

theorem preconditionedMatrixOpC_diagMatrix {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) :
    preconditionedMatrixOpC Ω hΩ (isEssBoundedMatrixCoeff_diagMatrix hκ) =
      preconditionedOpC Ω hΩ hκ := by
  rw [preconditionedMatrixOpC, preconditionedMatrixOp_diagMatrix]

theorem dirichletInner_preconditionedMatrixOp_symm {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hK : IsEssBoundedMatrixCoeff Ω K) (hK_symm : ∀ x ∈ (Ω : Set Euclid3), (K x).IsSymm)
    (u v : H01 Ω) :
    dirichletInner Ω (preconditionedMatrixOp Ω hΩ hK u) v =
      dirichletInner Ω u (preconditionedMatrixOp Ω hΩ hK v) := by
  rw [dirichletInner_preconditionedMatrixOp_eq, weightedMatrixOp_comm hK hK_symm,
    dirichletInner_comm, dirichletInner_preconditionedMatrixOp_eq]

/-- Dual-pairing bound for the residual `(r • 1 - ℒ⁻¹ 𝒜) u` in the `ℒ`-energy norm. -/
theorem dirichletNorm_sub_smul_preconditionedMatrixOp_le {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hK : IsEssBoundedMatrixCoeff Ω K) (r : ℝ) (u : H01 Ω) {M : ℝ} (hM : 0 ≤ M)
    (hpair : ∀ v : H01 Ω,
      |r * dirichletInner Ω u v - weightedMatrixOp Ω hK u v| ≤ M * dirichletNorm Ω v) :
    dirichletNorm Ω ((r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedMatrixOp Ω hΩ hK) u) ≤ M := by
  set w := (r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedMatrixOp Ω hΩ hK) u
  have hsq : dirichletNorm Ω w ^ 2 ≤ M * dirichletNorm Ω w := by
    rw [dirichletNorm_sq]
    have hid : dirichletInner Ω w w =
        r * dirichletInner Ω u w - weightedMatrixOp Ω hK u w := by
      have hw : w = r • u - preconditionedMatrixOp Ω hΩ hK u := rfl
      rw [hw, dirichletInner_sub_left, dirichletInner_smul_left,
        dirichletInner_preconditionedMatrixOp_eq]
    rw [hid]
    exact le_trans (le_abs_self _) (hpair w)
  by_cases hw : dirichletNorm Ω w = 0
  · rw [hw]; exact hM
  · have hw_pos : 0 < dirichletNorm Ω w := lt_of_le_of_ne (dirichletNorm_nonneg Ω w) (Ne.symm hw)
    nlinarith

/-- Approximate eigenvalue criterion: if a sequence `u_n ∈ H₀¹(Ω)` has uniformly positive
`ℒ`-norm while `‖(r • 1 - ℒ⁻¹ 𝒜) u_n‖_ℒ → 0`, then `r ∈ sp(ℒ⁻¹ 𝒜)`. -/
theorem mem_spectrum_preconditionedMatrixOpC_of_approx_eigenseq {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hK : IsEssBoundedMatrixCoeff Ω K) (r : ℝ) (u : ℕ → H01 Ω)
    {c : ℝ} (hc : 0 < c) (hnorm : ∀ n : ℕ, c ≤ dirichletNorm Ω (u n))
    (hlim : Filter.Tendsto
      (fun n ↦
        dirichletNorm Ω ((r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedMatrixOp Ω hΩ hK) (u n)))
      Filter.atTop (nhds 0)) :
    algebraMap ℝ ℂ r ∈ spectrum ℂ (preconditionedMatrixOpC Ω hΩ hK) := by
  intro hunit
  rw [resolventSet, Set.mem_ofPred_eq, isUnit_iff_exists] at hunit
  obtain ⟨S, _, hS_left⟩ := hunit
  obtain ⟨C, hC, hpoinc⟩ := norm_le_mul_dirichletNorm_of_isBounded hΩ
  let Iℂ : WithLp 2 (TauCeti.Complexification (H01 Ω)) →L[ℂ]
      WithLp 2 (TauCeti.Complexification (H01 Ω)) := 1
  have hbound : ∀ n : ℕ,
      c ≤ C * ‖S‖ *
        dirichletNorm Ω ((r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedMatrixOp Ω hΩ hK) (u n)) := by
    intro n
    set w := (r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedMatrixOp Ω hΩ hK) (u n)
    have h1 : dirichletNorm Ω (u n) ≤ ‖u n‖ := by
      rw [dirichletNorm_eq_norm_gradient, H01.norm_eq]
      exact TauCeti.W1p.norm_gradient_le (u n).toW1p
    have hreal : WithLp.toLp 2 (TauCeti.Complexification.ofReal (u n)) =
        S ((algebraMap ℝ ℂ r • Iℂ - preconditionedMatrixOpC Ω hΩ hK)
          (WithLp.toLp 2 (TauCeti.Complexification.ofReal (u n)))) := by
      have hmul := congrArg (fun A ↦ A (WithLp.toLp 2 (TauCeti.Complexification.ofReal (u n))))
        hS_left
      simpa [Iℂ] using hmul.symm
    have harg : (algebraMap ℝ ℂ r • Iℂ - preconditionedMatrixOpC Ω hΩ hK)
        (WithLp.toLp 2 (TauCeti.Complexification.ofReal (u n))) =
        WithLp.toLp 2 (TauCeti.Complexification.ofReal w) := by
      refine congrArg (WithLp.toLp 2) (TauCeti.Complexification.ext ?_ ?_)
      · simp [Iℂ, w, preconditionedMatrixOpC, TauCeti.Complexification.ofReal_re]
      · simp [Iℂ, w, preconditionedMatrixOpC, TauCeti.Complexification.ofReal_im]
    have hnorm_u : ‖u n‖ ≤ ‖S‖ * ‖w‖ := by
      rw [← WithLp.complexification_norm_toLp_ofReal (u n), hreal, harg]
      calc
        ‖S (WithLp.toLp 2 (TauCeti.Complexification.ofReal w))‖ ≤
            ‖S‖ * ‖WithLp.toLp 2 (TauCeti.Complexification.ofReal w)‖ := S.le_opNorm _
        _ = ‖S‖ * ‖w‖ := by rw [WithLp.complexification_norm_toLp_ofReal]
    have hw_poinc : ‖w‖ ≤ C * dirichletNorm Ω w := hpoinc w
    calc
      c ≤ dirichletNorm Ω (u n) := hnorm n
      _ ≤ ‖u n‖ := h1
      _ ≤ ‖S‖ * ‖w‖ := hnorm_u
      _ ≤ ‖S‖ * (C * dirichletNorm Ω w) := mul_le_mul_of_nonneg_left hw_poinc (norm_nonneg S)
      _ = C * ‖S‖ * dirichletNorm Ω w := by ring
  have hlim_rhs : Filter.Tendsto
      (fun n ↦ C * ‖S‖ *
        dirichletNorm Ω ((r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedMatrixOp Ω hΩ hK) (u n)))
      Filter.atTop (nhds 0) := by
    simpa using hlim.const_mul (C * ‖S‖)
  have hle0 : c ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs
    (Filter.Eventually.of_forall hbound)
  linarith

/-! ### Orthogonal Change of Coordinates and Unitary Spectral Invariance -/

/-- Action of a `3 × 3` matrix `U` on `ℝ³`. -/
@[expose]
def orthMap (U : Matrix (Fin 3) (Fin 3) ℝ) (y : Euclid3) : Euclid3 :=
  WithLp.toLp 2 (U *ᵥ y.ofLp)

/-- Linear isometric equivalence on `ℝ³` induced by an orthogonal matrix `U` (`Uᵀ U = 1`). -/
@[expose]
def orthEquiv (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : Uᵀ * U = 1) : Euclid3 ≃ₗᵢ[ℝ] Euclid3 where
  toFun := orthMap U
  invFun := orthMap Uᵀ
  left_inv y := by
    ext i
    simp [orthMap, Matrix.mulVec_mulVec, hU]
  right_inv x := by
    ext i
    have hU' : U * Uᵀ = 1 := _root_.mul_eq_one_comm.mp hU
    simp [orthMap, Matrix.mulVec_mulVec, hU']
  map_add' y₁ y₂ := by
    ext i
    simp [orthMap, Matrix.mulVec_add]
  map_smul' c y := by
    ext i
    simp [orthMap, Matrix.mulVec_smul]
  norm_map' y := by
    change ‖orthMap U y‖ = ‖y‖
    have hsq : ‖orthMap U y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, orthMap, WithLp.ofLp_toLp]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU,
        Matrix.one_mulVec]
    nlinarith [norm_nonneg (orthMap U y), norm_nonneg y]

theorem orthEquiv_apply (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : Uᵀ * U = 1) (y : Euclid3) :
    orthEquiv U hU y = orthMap U y :=
  rfl

theorem orthEquiv_symm_apply (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : Uᵀ * U = 1) (x : Euclid3) :
    (orthEquiv U hU).symm x = orthMap Uᵀ x :=
  rfl

/-- Preimage of an open set `Ω ⊆ ℝ³` under the orthogonal map `y ↦ U y`. -/
@[expose]
def orthPreimageOpens (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : Uᵀ * U = 1)
    (Ω : Opens Euclid3) : Opens Euclid3 :=
  ⟨(orthEquiv U hU) ⁻¹' (Ω : Set Euclid3), Ω.isOpen.preimage (orthEquiv U hU).continuous⟩

/-- Preimages of bounded domains under orthogonal maps remain bounded. -/
theorem orthPreimageOpens_isBounded {Ω : Opens Euclid3} {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : Uᵀ * U = 1) (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) :
    Bornology.IsBounded (orthPreimageOpens U hU Ω : Set Euclid3) := by
  obtain ⟨R, -, hball⟩ := hΩ.subset_ball_lt 0 0
  refine Metric.isBounded_ball (x := (0 : Euclid3)) (r := R).subset fun y hy ↦ ?_
  have hy' : orthEquiv U hU y ∈ Metric.ball (0 : Euclid3) R := hball hy
  simpa [Metric.mem_ball, dist_zero_right, (orthEquiv U hU).norm_map y] using hy'

/-- Conjugated matrix conductivity `K'(y) = Uᵀ K(U y) U`. -/
@[expose]
def orthConjMatrix (U : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) (y : Euclid3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Uᵀ * K (orthMap U y) * U

private theorem orthEquiv_measurePreserving_restrict {Ω : Opens Euclid3}
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : Uᵀ * U = 1) :
    MeasurePreserving (orthEquiv U hU)
      (volume.restrict (orthPreimageOpens U hU Ω : Set Euclid3))
      (volume.restrict (Ω : Set Euclid3)) :=
  (orthEquiv U hU).measurePreserving.restrict_preimage Ω.isOpen.measurableSet

/-- Orthogonal conjugation preserves essential boundedness of matrix coefficients. -/
theorem isEssBoundedMatrixCoeff_orthConjMatrix {Ω : Opens Euclid3}
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : Uᵀ * U = 1)
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K) :
    IsEssBoundedMatrixCoeff (orthPreimageOpens U hU Ω) (orthConjMatrix U K) := by
  intro i j
  have hmp := orthEquiv_measurePreserving_restrict (Ω := Ω) hU
  have hcomp : ∀ p q : Fin 3,
      MemLp (fun y ↦ K (orthMap U y) p q) ∞
        (volume.restrict (orthPreimageOpens U hU Ω : Set Euclid3)) := fun p q ↦
    (hK p q).comp_measurePreserving hmp
  have hexpr : (fun y ↦ orthConjMatrix U K y i j) =
      fun y ↦ ∑ p : Fin 3, ∑ q : Fin 3, U p i * (K (orthMap U y) p q * U q j) := by
    ext y
    simp only [orthConjMatrix, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hexpr]
  refine memLp_fin3_sum fun p ↦ memLp_fin3_sum fun q ↦ ?_
  exact ((hcomp p q).mul_const (U q j)).const_mul (U p i)

private theorem dotProduct_orthConjMatrix_mulVec (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : Uᵀ * U = 1)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (ξ η : Euclid3) :
    ∑ i : Fin 3, ∑ j : Fin 3,
      (Uᵀ * A * U) i j * ((orthMap Uᵀ ξ) j * (orthMap Uᵀ η) i) =
    ∑ p : Fin 3, ∑ q : Fin 3, A p q * (ξ q * η p) := by
  have hU' : U * Uᵀ = 1 := _root_.mul_eq_one_comm.mp hU
  have hleft :
      ∑ i : Fin 3, ∑ j : Fin 3,
        (Uᵀ * A * U) i j * ((orthMap Uᵀ ξ) j * (orthMap Uᵀ η) i) =
      (Uᵀ *ᵥ η.ofLp) ⬝ᵥ ((Uᵀ * A * U) *ᵥ (Uᵀ *ᵥ ξ.ofLp)) := by
    simp only [dotProduct, Matrix.mulVec, orthMap, WithLp.ofLp_toLp, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  have hright :
      ∑ p : Fin 3, ∑ q : Fin 3, A p q * (ξ q * η p) =
      η.ofLp ⬝ᵥ (A *ᵥ ξ.ofLp) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hleft, hright]
  have h1 : (Uᵀ * A * U) *ᵥ (Uᵀ *ᵥ ξ.ofLp) = Uᵀ *ᵥ (A *ᵥ ξ.ofLp) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hU', Matrix.mul_one, Matrix.mulVec_mulVec]
  rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]

private def toW1p0LI (Ω : Opens Euclid3) : H01 Ω →ₗᵢ[ℝ] TauCeti.W1p0 volume Ω 2 where
  toFun u := ⟨u.toW1p, u.toW1p_mem⟩
  map_add' u v := Subtype.ext (H01.toW1p_add u v)
  map_smul' c u := Subtype.ext (H01.toW1p_smul c u)
  norm_map' u := (H01.norm_eq u).symm

private theorem toW1p0LI_surjective (Ω : Opens Euclid3) : Function.Surjective (toW1p0LI Ω) := by
  let emb : H01 Ω →ₗᵢ[ℝ] TauCeti.W1p volume Ω 2 :=
    (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtypeₗᵢ.comp (toW1p0LI Ω)
  have hclosed : IsClosed (Set.range emb) :=
    emb.isometry.isUniformInducing.isComplete_range.isClosed
  have htest : ∀ φ : 𝓓(Ω, ℝ), TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ ∈ Set.range emb := by
    intro φ
    let K := tsupport (φ : Euclid3 → ℝ)
    have hK : IsCompact K := φ.hasCompactSupport.isCompact
    have hKΩ : K ⊆ (Ω : Set Euclid3) := φ.tsupport_subset
    have hsupp : ∀ x ∉ K, (φ : Euclid3 → ℝ) x = 0 :=
      fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    have hdiff : Differentiable ℝ (φ : Euclid3 → ℝ) :=
      φ.contDiff.differentiable (by decide)
    have hfderiv_cont : Continuous (fderiv ℝ (φ : Euclid3 → ℝ)) :=
      φ.contDiff.continuous_fderiv (by decide)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hfderiv_cont.continuousOn
    let Lip : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
    have hLip : LipschitzWith Lip (φ : Euclid3 → ℝ) := by
      refine lipschitzWith_of_nnNorm_fderiv_le hdiff fun x ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      by_cases hx : x ∈ K
      · exact (hC x hx).trans (le_max_left _ _)
      · have hev : (φ : Euclid3 → ℝ) =ᶠ[nhds x] 0 := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
          exact hsupp y hy
        rw [Filter.EventuallyEq.fderiv_eq hev]
        simp only [fderiv_zero, Pi.zero_apply, norm_zero]
        exact Lip.coe_nonneg
    refine ⟨ofLipschitzCompactSupport Ω (φ : Euclid3 → ℝ) hLip hK hKΩ hsupp, ?_⟩
    change (ofLipschitzCompactSupport Ω (φ : Euclid3 → ℝ) hLip hK hKΩ hsupp).toW1p =
      TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ
    refine TauCeti.W1p.ext_value (Lp.ext ?_)
    exact (value_ofLipschitzCompactSupport_ae Ω _ hLip hK hKΩ hsupp).trans
      (TauCeti.W1p.value_ofTestFunctionₗ_ae φ).symm
  have hsub := TauCeti.w1p0Submodule_subset_of_isClosed hclosed htest
  intro w
  obtain ⟨u, hu⟩ := hsub w.2
  exact ⟨u, Subtype.ext hu⟩

private def toW1p0Equiv (Ω : Opens Euclid3) : H01 Ω ≃ₗᵢ[ℝ] TauCeti.W1p0 volume Ω 2 :=
  LinearIsometryEquiv.ofSurjective (toW1p0LI Ω) (toW1p0LI_surjective Ω)

private def orthCompW1p {Ω : Opens Euclid3} {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : Uᵀ * U = 1) :
    TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume (orthPreimageOpens U hU Ω) 2 :=
  TauCeti.W1p.compAffineIsometryEquivL (p := 2) (orthEquiv U hU).toAffineIsometryEquiv rfl

private theorem orthPreimage_symm_eq {Ω : Opens Euclid3} {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : Uᵀ * U = 1) :
    (Ω : Set Euclid3) =
      (orthEquiv U hU).toAffineIsometryEquiv.symm ⁻¹' (orthPreimageOpens U hU Ω : Set Euclid3) := by
  ext x
  change x ∈ Ω ↔ orthEquiv U hU ((orthEquiv U hU).symm x) ∈ Ω
  simp

private def orthCompW1pInv {Ω : Opens Euclid3} {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : Uᵀ * U = 1) :
    TauCeti.W1p volume (orthPreimageOpens U hU Ω) 2 →L[ℝ] TauCeti.W1p volume Ω 2 :=
  TauCeti.W1p.compAffineIsometryEquivL (p := 2)
    (orthEquiv U hU).toAffineIsometryEquiv.symm (orthPreimage_symm_eq hU)

private theorem orthCompW1pInv_comp_orthCompW1p {Ω : Opens Euclid3}
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : Uᵀ * U = 1) (w : TauCeti.W1p volume Ω 2) :
    orthCompW1pInv hU (orthCompW1p hU w) = w :=
  TauCeti.W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
    (orthEquiv U hU).toAffineIsometryEquiv rfl (orthPreimage_symm_eq hU) w

private def orthPullbackW1p0 {Ω : Opens Euclid3} {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : Uᵀ * U = 1) :
    TauCeti.W1p0 volume Ω 2 ≃ₗᵢ[ℝ] TauCeti.W1p0 volume (orthPreimageOpens U hU Ω) 2 where
  toFun w := ⟨orthCompW1p hU w.1,
    TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule _ rfl w.2⟩
  invFun w' := ⟨orthCompW1pInv hU w'.1,
    TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule _ (orthPreimage_symm_eq hU) w'.2⟩
  left_inv w := Subtype.ext (orthCompW1pInv_comp_orthCompW1p hU w.1)
  right_inv w' := Subtype.ext
    (TauCeti.W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
      (orthEquiv U hU).toAffineIsometryEquiv.symm (orthPreimage_symm_eq hU) rfl w'.1)
  map_add' w₁ w₂ := Subtype.ext (map_add (orthCompW1p hU) w₁.1 w₂.1)
  map_smul' c w := Subtype.ext (map_smul (orthCompW1p hU) c w.1)
  norm_map' w := by
    change ‖orthCompW1p hU w.1‖ = ‖w.1‖
    refine le_antisymm (TauCeti.W1p.norm_compAffineIsometryEquivL_le _ rfl w.1) ?_
    have hback := TauCeti.W1p.norm_compAffineIsometryEquivL_le
      (orthEquiv U hU).toAffineIsometryEquiv.symm (orthPreimage_symm_eq hU) (orthCompW1p hU w.1)
    change ‖orthCompW1pInv hU (orthCompW1p hU w.1)‖ ≤ ‖orthCompW1p hU w.1‖ at hback
    rwa [orthCompW1pInv_comp_orthCompW1p] at hback

private def orthPullbackH01 {Ω : Opens Euclid3} {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : Uᵀ * U = 1) :
    H01 Ω ≃ₗᵢ[ℝ] H01 (orthPreimageOpens U hU Ω) :=
  ((toW1p0Equiv Ω).trans (orthPullbackW1p0 hU)).trans
    (toW1p0Equiv (orthPreimageOpens U hU Ω)).symm

private theorem orthPullbackH01_toW1p {Ω : Opens Euclid3} {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : Uᵀ * U = 1) (u : H01 Ω) :
    (orthPullbackH01 hU u).toW1p = orthCompW1p hU u.toW1p := by
  have h1 : (toW1p0Equiv (orthPreimageOpens U hU Ω)) (orthPullbackH01 hU u) =
      orthPullbackW1p0 hU (toW1p0Equiv Ω u) :=
    (toW1p0Equiv (orthPreimageOpens U hU Ω)).apply_symm_apply _
  exact congrArg Subtype.val h1

private theorem gradient_orthPullbackH01_ae {Ω : Opens Euclid3}
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : Uᵀ * U = 1) (u : H01 Ω) :
    TauCeti.W1p.gradient (orthPullbackH01 hU u).toW1p
      =ᵐ[volume.restrict (orthPreimageOpens U hU Ω : Set Euclid3)]
    fun y ↦ orthMap Uᵀ (TauCeti.W1p.gradient u.toW1p (orthMap U y)) := by
  rw [orthPullbackH01_toW1p]
  exact TauCeti.W1p.gradient_compAffineIsometryEquivL_ae
    (orthEquiv U hU).toAffineIsometryEquiv rfl u.toW1p

private theorem dirichletInner_orthPullbackH01 {Ω : Opens Euclid3}
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : Uᵀ * U = 1) (u v : H01 Ω) :
    dirichletInner (orthPreimageOpens U hU Ω)
      (orthPullbackH01 hU u) (orthPullbackH01 hU v) =
    dirichletInner Ω u v := by
  rw [dirichletInner_def, laplacianOp_apply, dirichletInner_def, laplacianOp_apply]
  have hcongr :
      (fun y ↦ ⟪TauCeti.W1p.gradient (orthPullbackH01 hU u).toW1p y,
        TauCeti.W1p.gradient (orthPullbackH01 hU v).toW1p y⟫_ℝ)
      =ᵐ[volume.restrict (orthPreimageOpens U hU Ω : Set Euclid3)]
      (fun y ↦ ⟪TauCeti.W1p.gradient u.toW1p (orthEquiv U hU y),
        TauCeti.W1p.gradient v.toW1p (orthEquiv U hU y)⟫_ℝ) := by
    filter_upwards [gradient_orthPullbackH01_ae hU u, gradient_orthPullbackH01_ae hU v]
      with y hgu hgv
    rw [hgu, hgv]
    exact (orthEquiv U hU).symm.inner_map_map _ _
  rw [integral_congr_ae hcongr]
  exact (orthEquiv_measurePreserving_restrict (Ω := Ω) hU).integral_comp'
    (f := (orthEquiv U hU).toHomeomorph.toMeasurableEquiv)
    (fun x ↦ ⟪TauCeti.W1p.gradient u.toW1p x, TauCeti.W1p.gradient v.toW1p x⟫_ℝ)

private theorem weightedMatrixOp_orthPullbackH01 {Ω : Opens Euclid3}
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : Uᵀ * U = 1)
    {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hK : IsEssBoundedMatrixCoeff Ω K)
    (u v : H01 Ω) :
    weightedMatrixOp (orthPreimageOpens U hU Ω) (isEssBoundedMatrixCoeff_orthConjMatrix hU hK)
      (orthPullbackH01 hU u) (orthPullbackH01 hU v) =
    weightedMatrixOp Ω hK u v := by
  rw [weightedMatrixOp_apply, weightedMatrixOp_apply]
  have hcongr :
      (fun y ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        orthConjMatrix U K y i j *
          (TauCeti.W1p.gradient (orthPullbackH01 hU u).toW1p y j *
            TauCeti.W1p.gradient (orthPullbackH01 hU v).toW1p y i))
      =ᵐ[volume.restrict (orthPreimageOpens U hU Ω : Set Euclid3)]
      (fun y ↦ ∑ p : Fin 3, ∑ q : Fin 3,
        K (orthEquiv U hU y) p q *
          (TauCeti.W1p.gradient u.toW1p (orthEquiv U hU y) q *
            TauCeti.W1p.gradient v.toW1p (orthEquiv U hU y) p)) := by
    filter_upwards [gradient_orthPullbackH01_ae hU u, gradient_orthPullbackH01_ae hU v]
      with y hgu hgv
    rw [hgu, hgv]
    exact dotProduct_orthConjMatrix_mulVec U hU (K (orthMap U y)) _ _
  rw [integral_congr_ae hcongr]
  exact (orthEquiv_measurePreserving_restrict (Ω := Ω) hU).integral_comp'
    (f := (orthEquiv U hU).toHomeomorph.toMeasurableEquiv)
    (fun x ↦ ∑ p : Fin 3, ∑ q : Fin 3,
      K x p q * (TauCeti.W1p.gradient u.toW1p x q * TauCeti.W1p.gradient v.toW1p x p))

private theorem preconditionedMatrixOp_orthPullbackH01 {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : Uᵀ * U = 1) {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hK : IsEssBoundedMatrixCoeff Ω K) (u : H01 Ω) :
    preconditionedMatrixOp (orthPreimageOpens U hU Ω) (orthPreimageOpens_isBounded hU hΩ)
      (isEssBoundedMatrixCoeff_orthConjMatrix hU hK) (orthPullbackH01 hU u) =
    orthPullbackH01 hU (preconditionedMatrixOp Ω hΩ hK u) := by
  let Ω' := orthPreimageOpens U hU Ω
  let hΩ' := orthPreimageOpens_isBounded hU hΩ
  let hK' := isEssBoundedMatrixCoeff_orthConjMatrix hU hK
  let Φ := orthPullbackH01 hU (Ω := Ω)
  set d := preconditionedMatrixOp Ω' hΩ' hK' (Φ u) - Φ (preconditionedMatrixOp Ω hΩ hK u)
  have hinner : dirichletInner Ω' d d = 0 := by
    have hd_symm : d = Φ (Φ.symm d) := (Φ.apply_symm_apply d).symm
    rw [dirichletInner_sub_left, dirichletInner_preconditionedMatrixOp_eq]
    rw [hd_symm, weightedMatrixOp_orthPullbackH01 hU hK,
      dirichletInner_orthPullbackH01, dirichletInner_preconditionedMatrixOp_eq, sub_self]
  have hnorm0 : dirichletNorm Ω' d = 0 :=
    sq_eq_zero_iff.mp ((dirichletNorm_sq Ω' d).trans hinner)
  obtain ⟨C, _, hpoinc⟩ := norm_le_mul_dirichletNorm_of_isBounded hΩ'
  have hd0 : ‖d‖ ≤ 0 := by
    calc
      ‖d‖ ≤ C * dirichletNorm Ω' d := hpoinc d
      _ = 0 := by rw [hnorm0, mul_zero]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hd0)

private theorem spectrum_eq_of_conj_linearIsometryEquiv
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    (Ψ : E ≃ₗᵢ[ℂ] E') (A : E →L[ℂ] E) (A' : E' →L[ℂ] E')
    (hconj : ∀ z, A' (Ψ z) = Ψ (A z)) :
    spectrum ℂ A' = spectrum ℂ A := by
  let ΨL : E →L[ℂ] E' := Ψ.toContinuousLinearEquiv.toContinuousLinearMap
  let ΨinvL : E' →L[ℂ] E := Ψ.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hres : resolventSet ℂ A' = resolventSet ℂ A := by
    ext μ
    simp only [resolventSet, Set.mem_ofPred_eq, isUnit_iff_exists, Algebra.algebraMap_eq_smul_one]
    constructor
    · rintro ⟨S', hS'_r, hS'_l⟩
      refine ⟨ΨinvL.comp (S'.comp ΨL), ?_, ?_⟩
      · ext z
        have h1 := congrArg (fun T ↦ T (Ψ z)) hS'_r
        have h2 := congrArg Ψ.symm h1
        have h3 : Ψ.symm ((μ • (1 : E' →L[ℂ] E') - A') (S' (Ψ z))) =
            (μ • (1 : E →L[ℂ] E) - A) (Ψ.symm (S' (Ψ z))) := by
          have hz := hconj (Ψ.symm (S' (Ψ z)))
          rw [Ψ.apply_symm_apply] at hz
          simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, hz,
            Ψ.symm_apply_apply]
        rw [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, one_apply_eq_self]
        rw [mul_apply_eq_comp, one_apply_eq_self, Ψ.symm_apply_apply] at h2
        exact h3.symm.trans h2
      · ext z
        have h1 := congrArg (fun T ↦ T (Ψ z)) hS'_l
        have h2 := congrArg Ψ.symm h1
        have h3 : (μ • (1 : E' →L[ℂ] E') - A') (Ψ z) = Ψ ((μ • (1 : E →L[ℂ] E) - A) z) := by
          simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, hconj z]
        rw [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, one_apply_eq_self]
        rw [mul_apply_eq_comp, one_apply_eq_self, Ψ.symm_apply_apply, h3] at h2
        exact h2
    · rintro ⟨S, hS_r, hS_l⟩
      refine ⟨ΨL.comp (S.comp ΨinvL), ?_, ?_⟩
      · ext z'
        have h1 := congrArg (fun T ↦ T (Ψ.symm z')) hS_r
        have h2 := congrArg Ψ h1
        have h3 : Ψ ((μ • (1 : E →L[ℂ] E) - A) (S (Ψ.symm z'))) =
            (μ • (1 : E' →L[ℂ] E') - A') (Ψ (S (Ψ.symm z'))) := by
          simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, hconj]
        rw [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, one_apply_eq_self]
        rw [mul_apply_eq_comp, one_apply_eq_self, Ψ.apply_symm_apply] at h2
        exact h3.symm.trans h2
      · ext z'
        have h1 := congrArg (fun T ↦ T (Ψ.symm z')) hS_l
        have h2 := congrArg Ψ h1
        have h3 : Ψ ((μ • (1 : E →L[ℂ] E) - A) (Ψ.symm z')) =
            (μ • (1 : E' →L[ℂ] E') - A') z' := by
          have hz := hconj (Ψ.symm z')
          rw [Ψ.apply_symm_apply] at hz
          simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, hz,
            Ψ.apply_symm_apply]
        rw [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, one_apply_eq_self]
        rw [mul_apply_eq_comp, one_apply_eq_self, Ψ.apply_symm_apply] at h2
        simp only [ΨL, ΨinvL, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          ContinuousLinearEquiv.coe_coe]
        rw [← h3, Ψ.symm_apply_apply]
        exact h2
  ext μ
  simp [spectrum, hres]

/-- **Orthogonal spectral invariance.** Under an orthogonal change of coordinates `x = U y`
(`Uᵀ U = I`) mapping `Ω'` onto `Ω`, the preconditioned operator with conjugated coefficient
`K'(y) = Uᵀ K(U y) U` has the exact same complex spectrum as `ℒ⁻¹ 𝒜` on `Ω`. -/
theorem spectrum_preconditionedMatrixOpC_orthConj {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : Uᵀ * U = 1) {K : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hK : IsEssBoundedMatrixCoeff Ω K) :
    spectrum ℂ (preconditionedMatrixOpC (orthPreimageOpens U hU Ω)
      (orthPreimageOpens_isBounded hU hΩ) (isEssBoundedMatrixCoeff_orthConjMatrix hU hK)) =
    spectrum ℂ (preconditionedMatrixOpC Ω hΩ hK) := by
  refine spectrum_eq_of_conj_linearIsometryEquiv
    (orthPullbackH01 hU (Ω := Ω)).complexifyL2 _ _ fun z ↦ ?_
  rw [WithLp.complexification_eq_ofReal_add_I_smul z]
  simp only [map_add, map_smul]
  congr 1
  · rw [LinearIsometryEquiv.complexifyL2_ofRealLI, WithLp.complexificationOfRealLI_apply,
      ContinuousLinearMap.complexifyL2_toLp_ofReal,
      preconditionedMatrixOp_orthPullbackH01 hΩ hU hK,
      ← WithLp.complexificationOfRealLI_apply, ← LinearIsometryEquiv.complexifyL2_ofRealLI,
      WithLp.complexificationOfRealLI_apply, ← ContinuousLinearMap.complexifyL2_toLp_ofReal,
      ← WithLp.complexificationOfRealLI_apply]
  · congr 1
    rw [LinearIsometryEquiv.complexifyL2_ofRealLI, WithLp.complexificationOfRealLI_apply,
      ContinuousLinearMap.complexifyL2_toLp_ofReal,
      preconditionedMatrixOp_orthPullbackH01 hΩ hU hK,
      ← WithLp.complexificationOfRealLI_apply, ← LinearIsometryEquiv.complexifyL2_ofRealLI,
      WithLp.complexificationOfRealLI_apply, ← ContinuousLinearMap.complexifyL2_toLp_ofReal,
      ← WithLp.complexificationOfRealLI_apply]

end Papers.arxiv_2306_10604

end
