module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Reichle, Jeremias Arf, Bernd
   Simeon, Sven Klinkel, "Smooth multi-patch scaled boundary isogeometric analysis for
   Kirchhoff-Love shells", arXiv:2304.05857 (v1), https://arxiv.org/abs/2304.05857. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
public import PaperLib.NumericalAnalysis.Approximation.BSplineInsertion
public import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# B-Splines, Scaled Boundary Parametrization, and Multi-Patch SB-IGA

Formalization of Section 3 and the radial B-spline vanishing bounds (used in Section 4.1) of
Reichle, Arf, Simeon, and Klinkel, *Smooth multi-patch scaled boundary isogeometric analysis for
Kirchhoff-Love shells* (`arXiv:2304.05857v1`), built on
`PaperLib.NumericalAnalysis.Approximation.{BSpline, BSplineCalculus, BSplineInsertion}` under
standard Lean axioms.

## Main declarations

* `clampedIdx`, `printedBSplineDeriv`, `erratum_eq_soline_der_counterexample`,
  `sbTensorBasis`, `sum_sbTensorBasis_eq_one`, `clampedNurbsCurve`
* `grevilleAbscissa`, `grevilleAbscissa_first_eq_zero`, `sum_grevilleAbscissa_mul_zBasis`,
  `sum_grevilleAbscissa_mul_zBasis_clamped`
* `sbParam`, `sbParamAffine`, `sbControlPoint`, `sbControlPointAffine`,
  `sbControlPoint_inner_eq`, `sbParam_eq_sum_controlPoints`,
  `sbParamAffine_eq_sum_controlPoints`
* `zBasis_le_const_mul_pow_on_first_span`, `zBasis_O_sq_of_ge_three`,
  `zBasisDeriv_O_linear_of_ge_three`
* `IsMultiPatchPartition`, `sbRefSpace`, `sbPatchSpace`, `multiPatchIGASpace`,
  `multiPatchC1IGASpace`, `IsRegularPatchCoupling`, `shellMidSurfacePatch`,
  `exists_two_patch_regular_coupling_witness`

## Source correspondence

`Manuscript.tex` (`arXiv:2304.05857v1`):
* Section 3 (`\label{subsection:B-splines_and_SB-IGA}`, L214–374): `clampedIdx`,
  `printedBSplineDeriv`, `erratum_eq_soline_der_counterexample`, `sbTensorBasis`,
  `grevilleAbscissa`, `sum_grevilleAbscissa_mul_zBasis_clamped`, `sbParam`, `sbParamAffine`,
  `sbControlPoint`, `sbParam_eq_sum_controlPoints`, `sbControlPoint_inner_eq`,
  `IsMultiPatchPartition`, `sbPatchSpace`, `multiPatchIGASpace`, `multiPatchC1IGASpace`,
  `IsRegularPatchCoupling` (`\label{Assumption:coupling}`).
* Section 4 (`\label{eq:Shell_param_form}`, L518–527): `shellMidSurfacePatch`,
  `shellMidSurfacePatch_coord_mem_sbPatchSpace`.
* Section 4.1 (L625–626): `zBasis_le_const_mul_pow_on_first_span`, `zBasis_O_sq_of_ge_three`,
  `zBasisDeriv_O_linear_of_ge_three`.
-/

@[expose] public section

namespace Papers.arxiv_2304_05857

/-! ### 1. Clamped Indexing, `eq:soline_der` Erratum, and Tensor NURBS × B-Spline Basis -/

/-- Active `ℤ`-index set `[1 - p, N - p]` for a clamped degree-`p` knot vector with `N` basis
functions, matching 1-based indices `j ∈ {1, ..., N}` via `i = j - p`. -/
def clampedIdx (p N : ℕ) : Finset ℤ := Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ))

theorem clampedIdx_def (p N : ℕ) :
    clampedIdx p N = Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) := rfl

@[simp, grind =] theorem mem_clampedIdx {p N : ℕ} {i : ℤ} :
    i ∈ clampedIdx p N ↔ 1 - (p : ℤ) ≤ i ∧ i ≤ (N : ℤ) - (p : ℤ) := by
  simp [clampedIdx_def]

/-- Alternative univariate B-spline derivative expression with `+` and denominator
`t (i + p + 1) - t (i - 1)` in the second term, indexed for degree `p + 1`. -/
noncomputable def printedBSplineDeriv (t : ℤ → ℝ) (p : ℕ) (i : ℤ) (x : ℝ) : ℝ :=
  ((p + 1 : ℝ) / (t (i + (p : ℤ)) - t (i - 1))) * BSpline.zBasis t p i x +
    ((p + 1 : ℝ) / (t (i + (p : ℤ) + 1) - t (i - 1))) * BSpline.zBasis t p (i + 1) x

theorem printedBSplineDeriv_def (t : ℤ → ℝ) (p : ℕ) (i : ℤ) :
    printedBSplineDeriv t p i = fun x ↦
      ((p + 1 : ℝ) / (t (i + (p : ℤ)) - t (i - 1))) * BSpline.zBasis t p i x +
        ((p + 1 : ℝ) / (t (i + (p : ℤ) + 1) - t (i - 1))) * BSpline.zBasis t p (i + 1) x := rfl

@[simp, grind =] theorem printedBSplineDeriv_apply (t : ℤ → ℝ) (p : ℕ) (i : ℤ) (x : ℝ) :
    printedBSplineDeriv t p i x =
      ((p + 1 : ℝ) / (t (i + (p : ℤ)) - t (i - 1))) * BSpline.zBasis t p i x +
        ((p + 1 : ℝ) / (t (i + (p : ℤ) + 1) - t (i - 1))) * BSpline.zBasis t p (i + 1) x := rfl

/-- Counterexample showing `printedBSplineDeriv` disagrees with the true B-spline derivative on
the 1-open clamped knot vector `(0, 0, 1/2, 1, 1)` for `p = 1`, `N = 3`, `i = 1` at
`x = 3/4 ∈ (1/2, 1)`: the true derivative equals `-2` (matching `BSpline.zBasisDeriv`), whereas
`printedBSplineDeriv` evaluates to `1`. -/
theorem erratum_eq_soline_der_counterexample :
    ∃ t : ℤ → ℝ,
      BSpline.IsClampedKnotVector t 1 3 0 1 ∧ (1 : ℤ) ∈ clampedIdx 1 3 ∧
      (3 / 4 : ℝ) ∈ Set.Ioo (t 1) (t 2) ∧
      deriv (BSpline.zBasis t 1 1) (3 / 4) = -2 ∧
      BSpline.zBasisDeriv t 0 1 (3 / 4) = -2 ∧
      printedBSplineDeriv t 0 1 (3 / 4) = 1 ∧
      printedBSplineDeriv t 0 1 (3 / 4) ≠ deriv (BSpline.zBasis t 1 1) (3 / 4) := by
  let t : ℤ → ℝ := fun k ↦ if k ≤ 0 then 0 else if k = 1 then (1 / 2 : ℝ) else 1
  have hmono : Monotone t := fun a b hab ↦ by
    dsimp only [t]; split_ifs <;> first | linarith | omega
  have hclamped : BSpline.IsClampedKnotVector t 1 3 0 1 := by
    rw [BSpline.isClampedKnotVector_iff]
    refine ⟨by omega, by norm_num, hmono, ?_, by norm_num [t], by norm_num [t], ?_⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; simp [t, hk.2]
    · intro k hk; rw [Finset.mem_Icc] at hk
      have h1 : ¬ k ≤ 0 := by omega
      have h2 : k ≠ 1 := by omega
      simp [t, h1, h2]
  have hx : (3 / 4 : ℝ) ∈ Set.Ioo (t 1) (t 2) := by norm_num [t]
  have hderiv : deriv (BSpline.zBasis t 1 1) (3 / 4) = BSpline.zBasisDeriv t 0 1 (3 / 4) := by
    simpa using BSpline.deriv_zBasis_succ hmono 0 1 (m := 2) hx
  have hz1 : BSpline.zBasis t 0 1 (3 / 4) = 0 :=
    BSpline.zBasis_zero_of_not_mem_Ico (by norm_num [t])
  have hz2 : BSpline.zBasis t 0 (1 + 1) (3 / 4) = 1 :=
    BSpline.zBasis_zero_of_mem_Ico (by norm_num [t])
  have htrue : BSpline.zBasisDeriv t 0 1 (3 / 4) = -2 := by
    rw [BSpline.zBasisDeriv_apply, hz1, hz2]; norm_num [t]
  have hprinted : printedBSplineDeriv t 0 1 (3 / 4) = 1 := by
    rw [printedBSplineDeriv_apply, hz1, hz2]; norm_num [t]
  exact ⟨t, hclamped, by simp, hx, hderiv.trans htrue, htrue, hprinted, by
    rw [hprinted, hderiv, htrue]; norm_num⟩

section TensorBasis

variable (tζ wζ tξ : ℤ → ℝ) (p Nζ : ℕ)

/-- Tensor-product NURBS × B-spline basis `(ζ, ξ) ↦ N_{i,p}(ζ) * B_{j,p}(ξ)` for SB patches. -/
noncomputable def sbTensorBasis (i j : ℤ) (q : ℝ × ℝ) : ℝ :=
  NURBS.clampedBasis tζ wζ p Nζ i q.1 * BSpline.zBasis tξ p j q.2

theorem sbTensorBasis_def (i j : ℤ) :
    sbTensorBasis tζ wζ tξ p Nζ i j =
      fun q ↦ NURBS.clampedBasis tζ wζ p Nζ i q.1 * BSpline.zBasis tξ p j q.2 := rfl

@[simp, grind =] theorem sbTensorBasis_apply (i j : ℤ) (q : ℝ × ℝ) :
    sbTensorBasis tζ wζ tξ p Nζ i j q =
      NURBS.clampedBasis tζ wζ p Nζ i q.1 * BSpline.zBasis tξ p j q.2 := rfl

/-- Bridge expressing `sbTensorBasis` via `BSpline.tensorBasis`. -/
theorem sbTensorBasis_eq_tensorBasis (i j : ℤ) (q : ℝ × ℝ) :
    sbTensorBasis tζ wζ tξ p Nζ i j q =
      BSpline.tensorBasis (NURBS.clampedBasis tζ wζ p Nζ) (BSpline.zBasis tξ p) (i, j) q := by
  simp [sbTensorBasis_apply, BSpline.tensorBasis_apply]

/-- Nonnegativity of `sbTensorBasis` for nonnegative NURBS weights on `ζ ∈ [0, 1)`. -/
theorem sbTensorBasis_nonneg {tζ wζ tξ : ℤ → ℝ} {p Nζ : ℕ}
    (htζ : BSpline.IsClampedKnotVector tζ p Nζ 0 1)
    (hwζ : ∀ k ∈ clampedIdx p Nζ, 0 ≤ wζ k)
    (htξ : Monotone tξ) (i j : ℤ) {q : ℝ × ℝ} (hq1 : q.1 ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ sbTensorBasis tζ wζ tξ p Nζ i j q := by
  rw [sbTensorBasis_eq_tensorBasis]
  exact BSpline.tensorBasis_nonneg
    (fun k ↦ NURBS.clampedBasis_nonneg htζ (by simpa [clampedIdx_def] using hwζ) k hq1)
    (fun l ↦ BSpline.zBasis_nonneg htξ p l q.2) (i, j)

/-- Upper bound `sbTensorBasis ≤ 1` for nonnegative NURBS weights on `ζ ∈ [0, 1)`. -/
theorem sbTensorBasis_le_one {tζ wζ tξ : ℤ → ℝ} {p Nζ : ℕ}
    (htζ : BSpline.IsClampedKnotVector tζ p Nζ 0 1)
    (hwζ : ∀ k ∈ clampedIdx p Nζ, 0 ≤ wζ k)
    (htξ : Monotone tξ) (i j : ℤ) {q : ℝ × ℝ} (hq1 : q.1 ∈ Set.Ico (0 : ℝ) 1) :
    sbTensorBasis tζ wζ tξ p Nζ i j q ≤ 1 := by
  rw [sbTensorBasis_eq_tensorBasis]
  exact BSpline.tensorBasis_le_one
    (fun k ↦ NURBS.clampedBasis_le_one htζ (by simpa [clampedIdx_def] using hwζ) k hq1)
    (fun l ↦ BSpline.zBasis_nonneg htξ p l q.2)
    (fun l ↦ BSpline.zBasis_le_one htξ p l q.2) (i, j)

/-- Partition of unity for `sbTensorBasis` on `[0, 1) × [0, 1)`. -/
theorem sum_sbTensorBasis_eq_one {tζ wζ tξ : ℤ → ℝ} {p Nζ Nξ : ℕ}
    (htζ : BSpline.IsClampedKnotVector tζ p Nζ 0 1)
    (hwζ : ∀ k ∈ clampedIdx p Nζ, 0 < wζ k)
    (htξ : BSpline.IsClampedKnotVector tξ p Nξ 0 1)
    {q : ℝ × ℝ} (hq1 : q.1 ∈ Set.Ico (0 : ℝ) 1) (hq2 : q.2 ∈ Set.Ico (0 : ℝ) 1) :
    ∑ j ∈ clampedIdx p Nξ, ∑ i ∈ clampedIdx p Nζ,
      sbTensorBasis tζ wζ tξ p Nζ i j q = 1 := by
  have hζ : ∑ i ∈ clampedIdx p Nζ, NURBS.clampedBasis tζ wζ p Nζ i q.1 = 1 :=
    clampedIdx_def p Nζ ▸
      NURBS.sum_clampedBasis_eq_one htζ (by simpa [clampedIdx_def] using hwζ) hq1
  have hξ : ∑ j ∈ clampedIdx p Nξ, BSpline.zBasis tξ p j q.2 = 1 :=
    clampedIdx_def p Nξ ▸ BSpline.sum_zBasis_clamped_eq_one htξ hq2
  calc
    ∑ j ∈ clampedIdx p Nξ, ∑ i ∈ clampedIdx p Nζ, sbTensorBasis tζ wζ tξ p Nζ i j q
        = ∑ j ∈ clampedIdx p Nξ,
            (∑ i ∈ clampedIdx p Nζ, NURBS.clampedBasis tζ wζ p Nζ i q.1) *
              BSpline.zBasis tξ p j q.2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]; rfl
    _ = ∑ j ∈ clampedIdx p Nξ, BSpline.zBasis tξ p j q.2 := by simp only [hζ, one_mul]
    _ = 1 := hξ

/-- Planar boundary NURBS curve defined by clamped basis functions and control points `C`. -/
noncomputable def clampedNurbsCurve (C : ℤ → EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ∑ i ∈ clampedIdx p Nζ, NURBS.clampedBasis tζ wζ p Nζ i ζ • C i

theorem clampedNurbsCurve_def (C : ℤ → EuclideanSpace ℝ (Fin 2)) :
    clampedNurbsCurve tζ wζ p Nζ C =
      fun ζ ↦ ∑ i ∈ clampedIdx p Nζ, NURBS.clampedBasis tζ wζ p Nζ i ζ • C i := rfl

@[simp, grind =] theorem clampedNurbsCurve_apply (C : ℤ → EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    clampedNurbsCurve tζ wζ p Nζ C ζ =
      ∑ i ∈ clampedIdx p Nζ, NURBS.clampedBasis tζ wζ p Nζ i ζ • C i := rfl

/-- Bridge identifying `clampedNurbsCurve` with `NURBS.point` on the clamped active index type. -/
theorem clampedNurbsCurve_eq_nurbsPoint (C : ℤ → EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    clampedNurbsCurve tζ wζ p Nζ C ζ =
      NURBS.point (fun i : clampedIdx p Nζ ↦ wζ i.1)
        (fun i : clampedIdx p Nζ ↦ BSpline.zBasis tζ p i.1 ζ)
        (fun i : clampedIdx p Nζ ↦ C i.1) := by
  rw [clampedNurbsCurve_apply, NURBS.point_def, ← Finset.sum_attach (clampedIdx p Nζ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [NURBS.clampedBasis_apply, NURBS.basis_apply, NURBS.clampedWeightDenom_apply,
    NURBS.weightSum_def, ← clampedIdx_def, ← Finset.sum_attach (clampedIdx p Nζ),
    Finset.univ_eq_attach]

end TensorBasis

/-! ### 2. Greville Abscissae and Linear Precision -/

/-- Greville abscissa of the `i`-th degree-`p` B-spline basis function: the arithmetic mean of
its `p` interior knots `t i, ..., t (i + p - 1)`. -/
noncomputable def grevilleAbscissa (t : ℤ → ℝ) (p : ℕ) (i : ℤ) : ℝ :=
  (∑ r ∈ Finset.range p, t (i + (r : ℤ))) / (p : ℝ)

theorem grevilleAbscissa_def (t : ℤ → ℝ) (p : ℕ) :
    grevilleAbscissa t p = fun i ↦ (∑ r ∈ Finset.range p, t (i + (r : ℤ))) / (p : ℝ) := rfl

@[simp, grind =] theorem grevilleAbscissa_apply (t : ℤ → ℝ) (p : ℕ) (i : ℤ) :
    grevilleAbscissa t p i = (∑ r ∈ Finset.range p, t (i + (r : ℤ))) / (p : ℝ) := rfl

/-- On a `p`-open clamped knot vector on `[0, 1]` with `1 ≤ p`, the first Greville abscissa
vanishes (`grevilleAbscissa t p (1 - p) = 0`). -/
theorem grevilleAbscissa_first_eq_zero {t : ℤ → ℝ} {p N : ℕ}
    (ht : BSpline.IsClampedKnotVector t p N 0 1) (hp : 1 ≤ p) :
    grevilleAbscissa t p (1 - (p : ℤ)) = 0 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_left_cancel₀ hp0
  rw [grevilleAbscissa_apply, mul_div_cancel₀ _ hp0, mul_zero]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  exact ht.left_clamped (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

private lemma mul_grevilleAbscissa_succ_right (t : ℤ → ℝ) (p : ℕ) (i : ℤ) :
    ((p + 1 : ℕ) : ℝ) * grevilleAbscissa t (p + 1) i =
      (∑ r ∈ Finset.range p, t (i + (r : ℤ))) + t (i + (p : ℤ)) := by
  rw [grevilleAbscissa_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)),
    Finset.sum_range_succ]

private lemma mul_grevilleAbscissa_succ_left (t : ℤ → ℝ) (p : ℕ) (i : ℤ) :
    ((p + 1 : ℕ) : ℝ) * grevilleAbscissa t (p + 1) (i - 1) =
      t (i - 1) + ∑ r ∈ Finset.range p, t (i + (r : ℤ)) := by
  rw [grevilleAbscissa_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)),
    Finset.sum_range_succ']
  have hshift :
      ∑ r ∈ Finset.range p, t (i - 1 + ((r + 1 : ℕ) : ℤ)) =
        ∑ r ∈ Finset.range p, t (i + (r : ℤ)) :=
    Finset.sum_congr rfl fun r _ ↦ by congr 1; push_cast; ring
  rw [hshift, Nat.cast_zero, add_zero, add_comm]

private lemma greville_step_coeff {t : ℤ → ℝ} {p : ℕ} {i : ℤ} {x : ℝ}
    (hp : 1 ≤ p) (hden : t (i + (p : ℤ)) - t (i - 1) ≠ 0) :
    grevilleAbscissa t (p + 1) i * ((x - t (i - 1)) / (t (i + (p : ℤ)) - t (i - 1))) +
        grevilleAbscissa t (p + 1) (i - 1) *
          ((t (i + (p : ℤ)) - x) / (t (i + (p : ℤ)) - t (i - 1))) =
      ((p : ℝ) / ((p + 1 : ℕ) : ℝ)) * grevilleAbscissa t p i +
        (1 / ((p + 1 : ℕ) : ℝ)) * x := by
  have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr := mul_grevilleAbscissa_succ_right t p i
  have hl := mul_grevilleAbscissa_succ_left t p i
  have hgp : (p : ℝ) * grevilleAbscissa t p i = ∑ r ∈ Finset.range p, t (i + (r : ℤ)) := by
    rw [grevilleAbscissa_apply, mul_div_cancel₀ _ hp0]
  rw [← hgp] at hr hl
  field_simp [hden, hp1]
  calc
    (grevilleAbscissa t (p + 1) i * (x - t (i - 1)) +
        grevilleAbscissa t (p + 1) (i - 1) * (t (i + (p : ℤ)) - x)) * ((p + 1 : ℕ) : ℝ)
        = (((p + 1 : ℕ) : ℝ) * grevilleAbscissa t (p + 1) i) * (x - t (i - 1)) +
          (((p + 1 : ℕ) : ℝ) * grevilleAbscissa t (p + 1) (i - 1)) *
            (t (i + (p : ℤ)) - x) := by ring
    _ = ((p : ℝ) * grevilleAbscissa t p i + t (i + (p : ℤ))) * (x - t (i - 1)) +
        (t (i - 1) + (p : ℝ) * grevilleAbscissa t p i) * (t (i + (p : ℤ)) - x) := by
          rw [hr, hl]
    _ = (t (i + (p : ℤ)) - t (i - 1)) * ((p : ℝ) * grevilleAbscissa t p i + x) := by ring

/-- Greville linear precision (degree-1 Marsden identity): on any active knot span `[t (m - 1),
t m)`, the degree-`p` B-spline combination weighted by the Greville abscissae reproduces `x`. -/
theorem sum_grevilleAbscissa_mul_zBasis {t : ℤ → ℝ} (ht : Monotone t) {p : ℕ} (hp : 1 ≤ p)
    (m : ℤ) {x : ℝ} (hx : x ∈ Set.Ico (t (m - 1)) (t m)) :
    ∑ i ∈ Finset.Icc (m - (p : ℤ)) m, grevilleAbscissa t p i * BSpline.zBasis t p i x = x := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction q with
  | zero =>
    have hIcc : Finset.Icc (m - (1 : ℤ)) m = {m - 1, m} := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    have hz_m : BSpline.zBasis t 0 m x = 1 := BSpline.zBasis_zero_of_mem_Ico hx
    have hz_prev : BSpline.zBasis t 0 (m - 1) x = 0 :=
      BSpline.zBasis_zero_of_not_mem_Ico fun h ↦ lt_irrefl _ (lt_of_le_of_lt hx.1 h.2)
    have hz_next : BSpline.zBasis t 0 (m + 1) x = 0 :=
      BSpline.zBasis_zero_of_not_mem_Ico fun h ↦
        lt_irrefl _ (lt_of_lt_of_le hx.2 (by simpa [add_sub_cancel_right] using h.1))
    have hden : t m - t (m - 1) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hx.1 hx.2))
    simp only [Nat.zero_add, Nat.cast_one, hIcc, Finset.sum_pair (by omega : m - 1 ≠ m),
      grevilleAbscissa_apply, Finset.sum_range_one, Nat.cast_zero, add_zero, div_one]
    rw [BSpline.zBasis_succ t 0 (m - 1) x, BSpline.zBasis_succ t 0 m x]
    have hm1 : m - 1 + (0 : ℕ) + 1 = m := by omega
    have hm2 : m - 1 + 1 = m := by omega
    have hm3 : m + (0 : ℕ) = m := by omega
    rw [hm1, hm2, hm3, hz_prev, hz_m, hz_next]
    field_simp [hden]; ring
  | succ q ih =>
    set p' : ℕ := q + 1
    have hp' : 1 ≤ p' := Nat.succ_le_succ (Nat.zero_le q)
    let L : ℤ → ℝ := fun i ↦
      grevilleAbscissa t (p' + 1) i * ((x - t (i - 1)) / (t (i + (p' : ℤ)) - t (i - 1)))
    let R : ℤ → ℝ := fun j ↦
      grevilleAbscissa t (p' + 1) (j - 1) *
        ((t (j + (p' : ℤ)) - x) / (t (j + (p' : ℤ)) - t (j - 1)))
    have hexpand :
        ∑ i ∈ Finset.Icc (m - ((p' + 1 : ℕ) : ℤ)) m,
          grevilleAbscissa t (p' + 1) i * BSpline.zBasis t (p' + 1) i x =
        (∑ i ∈ Finset.Icc (m - ((p' + 1 : ℕ) : ℤ)) m, L i * BSpline.zBasis t p' i x) +
        (∑ j ∈ Finset.Icc (m - (p' : ℤ)) (m + 1), R j * BSpline.zBasis t p' j x) := by
      have hshift :
          ∑ i ∈ Finset.Icc (m - ((p' + 1 : ℕ) : ℤ)) m,
            R (i + 1) * BSpline.zBasis t p' (i + 1) x =
          ∑ j ∈ Finset.Icc (m - (p' : ℤ)) (m + 1), R j * BSpline.zBasis t p' j x :=
        Finset.sum_bij (fun i _ ↦ i + 1)
          (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ ⟨j - 1, by simp only [Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
          (fun _ _ ↦ rfl)
      rw [← hshift, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [BSpline.zBasis_succ]
      simp only [L, R, add_sub_cancel_right]
      have hidx : i + 1 + (p' : ℤ) = i + (p' : ℤ) + 1 := by omega
      rw [hidx]; ring
    rw [hexpand,
      BSpline.sum_mul_zBasis_Icc_eq_of_mem_Ico ht L (by omega) le_rfl hx,
      BSpline.sum_mul_zBasis_Icc_eq_of_mem_Ico ht R le_rfl (by omega) hx,
      ← Finset.sum_add_distrib]
    have hterm :
        ∀ i ∈ Finset.Icc (m - (p' : ℤ)) m,
          L i * BSpline.zBasis t p' i x + R i * BSpline.zBasis t p' i x =
          ((p' : ℝ) / ((p' + 1 : ℕ) : ℝ)) * (grevilleAbscissa t p' i * BSpline.zBasis t p' i x) +
            ((1 / ((p' + 1 : ℕ) : ℝ)) * x) * BSpline.zBasis t p' i x := by
      intro i _
      by_cases hbz : BSpline.zBasis t p' i x = 0
      · simp [hbz]
      · have hmem := BSpline.mem_Ico_of_zBasis_ne_zero ht hbz
        have hden : t (i + (p' : ℤ)) - t (i - 1) ≠ 0 :=
          sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hmem.1 hmem.2))
        rw [← add_mul, greville_step_coeff hp' hden (x := x)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ih hp', BSpline.sum_zBasis_eq_one_of_mem_Ico ht p' m hx]
    have hp1 : ((p' + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p')
    field_simp [hp1]; push_cast; ring

/-- Clamped Greville linear precision on `[0, 1)`: for any `p`-open clamped knot vector with
`1 ≤ p`, `∑ i ∈ clampedIdx p N, grevilleAbscissa t p i * BSpline.zBasis t p i x = x`. -/
theorem sum_grevilleAbscissa_mul_zBasis_clamped {t : ℤ → ℝ} {p N : ℕ}
    (ht : BSpline.IsClampedKnotVector t p N 0 1) (hp : 1 ≤ p)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∑ i ∈ clampedIdx p N, grevilleAbscissa t p i * BSpline.zBasis t p i x = x := by
  have hx' : x ∈ Set.Ico (t 0) (t ((N : ℤ) - (p : ℤ))) := by rwa [ht.eval_zero, ht.eval_N_sub_p]
  obtain ⟨m, hm, hxm⟩ := BSpline.exists_mem_Ico_knot_span ht.monotone hx'
  rw [Finset.mem_Icc] at hm
  rw [clampedIdx_def, BSpline.sum_mul_zBasis_Icc_eq_of_mem_Ico ht.monotone (grevilleAbscissa t p)
    (by omega) hm.2 hxm]
  exact sum_grevilleAbscissa_mul_zBasis ht.monotone hp m hxm

/-! ### 3. Planar Scaled Boundary Parametrization and Tensor Representation -/

section SBParam

variable (z₀ : EuclideanSpace ℝ (Fin 2)) (γ : ℝ → EuclideanSpace ℝ (Fin 2))

/-- Planar scaled boundary (SB) parametrization `F(ζ, ξ) = z₀ + ξ (γ(ζ) - z₀)`. -/
def sbParam (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := z₀ + q.2 • (γ q.1 - z₀)

theorem sbParam_def : sbParam z₀ γ = fun q ↦ z₀ + q.2 • (γ q.1 - z₀) := rfl

@[simp, grind =] theorem sbParam_apply (q : ℝ × ℝ) :
    sbParam z₀ γ q = z₀ + q.2 • (γ q.1 - z₀) := rfl

/-- At `ξ = 0`, the SB parametrization collapses to the scaling center `z₀`. -/
theorem sbParam_zero_xi (ζ : ℝ) : sbParam z₀ γ (ζ, 0) = z₀ := by simp [sbParam_apply]

/-- At `ξ = 1`, the SB parametrization reproduces the boundary curve `γ`. -/
theorem sbParam_one_xi (ζ : ℝ) : sbParam z₀ γ (ζ, 1) = γ ζ := by simp [sbParam_apply]

/-- Affine-radial SB parametrization `F(ζ, ξ) = z₀ + (c₁ ξ + c₂) (γ(ζ) - z₀)`. -/
def sbParamAffine (c₁ c₂ : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  z₀ + (c₁ * q.2 + c₂) • (γ q.1 - z₀)

theorem sbParamAffine_def (c₁ c₂ : ℝ) :
    sbParamAffine z₀ γ c₁ c₂ = fun q ↦ z₀ + (c₁ * q.2 + c₂) • (γ q.1 - z₀) := rfl

@[simp, grind =] theorem sbParamAffine_apply (c₁ c₂ : ℝ) (q : ℝ × ℝ) :
    sbParamAffine z₀ γ c₁ c₂ q = z₀ + (c₁ * q.2 + c₂) • (γ q.1 - z₀) := rfl

/-- Setting `c₁ = 1` and `c₂ = 0` recovers the standard SB parametrization `sbParam`. -/
theorem sbParamAffine_one_zero : sbParamAffine z₀ γ 1 0 = sbParam z₀ γ := by
  ext q; simp [sbParamAffine_apply, sbParam_apply]

end SBParam

section SBControlPoints

variable (z₀ : EuclideanSpace ℝ (Fin 2)) (C : ℤ → EuclideanSpace ℝ (Fin 2))
  (tξ : ℤ → ℝ) (p : ℕ)

/-- Control point net `C_{i,j} = z₀ + g_j (C_i - z₀)` of an SB patch using radial Greville
abscissae `g_j`. -/
noncomputable def sbControlPoint (i j : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  z₀ + grevilleAbscissa tξ p j • (C i - z₀)

theorem sbControlPoint_def :
    sbControlPoint z₀ C tξ p = fun i j ↦ z₀ + grevilleAbscissa tξ p j • (C i - z₀) := rfl

@[simp, grind =] theorem sbControlPoint_apply (i j : ℤ) :
    sbControlPoint z₀ C tξ p i j = z₀ + grevilleAbscissa tξ p j • (C i - z₀) := rfl

/-- Affine-radial SB control point net `z₀ + (c₁ g_j + c₂) (C_i - z₀)`. -/
noncomputable def sbControlPointAffine (c₁ c₂ : ℝ) (i j : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  z₀ + (c₁ * grevilleAbscissa tξ p j + c₂) • (C i - z₀)

theorem sbControlPointAffine_def (c₁ c₂ : ℝ) :
    sbControlPointAffine z₀ C tξ p c₁ c₂ =
      fun i j ↦ z₀ + (c₁ * grevilleAbscissa tξ p j + c₂) • (C i - z₀) := rfl

@[simp, grind =] theorem sbControlPointAffine_apply (c₁ c₂ : ℝ) (i j : ℤ) :
    sbControlPointAffine z₀ C tξ p c₁ c₂ i j =
      z₀ + (c₁ * grevilleAbscissa tξ p j + c₂) • (C i - z₀) := rfl

/-- Setting `c₁ = 1` and `c₂ = 0` recovers `sbControlPoint`. -/
theorem sbControlPointAffine_one_zero :
    sbControlPointAffine z₀ C tξ p 1 0 = sbControlPoint z₀ C tξ p := by
  ext i j; simp [sbControlPointAffine_apply, sbControlPoint_apply]

end SBControlPoints

/-- Collapsed inner control layer: for a clamped radial knot vector with `1 ≤ p`, every control
point in layer `j = 1 - p` coincides with `z₀`. -/
theorem sbControlPoint_inner_eq (z₀ : EuclideanSpace ℝ (Fin 2))
    (C : ℤ → EuclideanSpace ℝ (Fin 2)) {tξ : ℤ → ℝ} {p Nξ : ℕ}
    (htξ : BSpline.IsClampedKnotVector tξ p Nξ 0 1) (hp : 1 ≤ p) (i : ℤ) :
    sbControlPoint z₀ C tξ p i (1 - (p : ℤ)) = z₀ := by
  rw [sbControlPoint_apply, grevilleAbscissa_first_eq_zero htξ hp, zero_smul, add_zero]

/-- Inner control layer for the affine-radial SB parametrization. -/
theorem sbControlPointAffine_inner_eq (z₀ : EuclideanSpace ℝ (Fin 2))
    (C : ℤ → EuclideanSpace ℝ (Fin 2)) {tξ : ℤ → ℝ} {p Nξ : ℕ}
    (htξ : BSpline.IsClampedKnotVector tξ p Nξ 0 1) (hp : 1 ≤ p) (c₁ c₂ : ℝ) (i : ℤ) :
    sbControlPointAffine z₀ C tξ p c₁ c₂ i (1 - (p : ℤ)) = z₀ + c₂ • (C i - z₀) := by
  rw [sbControlPointAffine_apply, grevilleAbscissa_first_eq_zero htξ hp, mul_zero, zero_add]

/-- Matching boundary endpoint control points force SB control points to match on every radial
layer along the shared interface. -/
theorem sbControlPoint_interface_match (z₀ : EuclideanSpace ℝ (Fin 2))
    (C₁ C₂ : ℤ → EuclideanSpace ℝ (Fin 2)) (tξ : ℤ → ℝ) (p : ℕ) {i₁ i₂ : ℤ}
    (hmatch : C₁ i₁ = C₂ i₂) (j : ℤ) :
    sbControlPoint z₀ C₁ tξ p i₁ j = sbControlPoint z₀ C₂ tξ p i₂ j := by
  simp [sbControlPoint_apply, hmatch]

/-- Exact tensor-product NURBS × B-spline representation of the affine-radial SB parametrization
on `[0, 1) × [0, 1)`. -/
theorem sbParamAffine_eq_sum_controlPoints (z₀ : EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (C : ℤ → EuclideanSpace ℝ (Fin 2))
    {tζ wζ tξ : ℤ → ℝ} {p Nζ Nξ : ℕ} (c₁ c₂ : ℝ)
    (htζ : BSpline.IsClampedKnotVector tζ p Nζ 0 1)
    (hwζ : ∀ i ∈ clampedIdx p Nζ, 0 < wζ i)
    (htξ : BSpline.IsClampedKnotVector tξ p Nξ 0 1) (hp : 1 ≤ p)
    {ζ ξ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 1) (hξ : ξ ∈ Set.Ico (0 : ℝ) 1)
    (hγ : γ ζ = ∑ i ∈ clampedIdx p Nζ, NURBS.clampedBasis tζ wζ p Nζ i ζ • C i) :
    sbParamAffine z₀ γ c₁ c₂ (ζ, ξ) =
      ∑ j ∈ clampedIdx p Nξ, ∑ i ∈ clampedIdx p Nζ,
        sbTensorBasis tζ wζ tξ p Nζ i j (ζ, ξ) •
          sbControlPointAffine z₀ C tξ p c₁ c₂ i j := by
  have hsumζ : ∑ i ∈ clampedIdx p Nζ, NURBS.clampedBasis tζ wζ p Nζ i ζ = 1 :=
    clampedIdx_def p Nζ ▸
      NURBS.sum_clampedBasis_eq_one htζ (by simpa [clampedIdx_def] using hwζ) hζ
  have hsumξ : ∑ j ∈ clampedIdx p Nξ, BSpline.zBasis tξ p j ξ = 1 :=
    clampedIdx_def p Nξ ▸ BSpline.sum_zBasis_clamped_eq_one htξ hξ
  have hgrev := sum_grevilleAbscissa_mul_zBasis_clamped htξ hp hξ
  have hinner : ∀ j : ℤ,
      ∑ i ∈ clampedIdx p Nζ,
        sbTensorBasis tζ wζ tξ p Nζ i j (ζ, ξ) •
          sbControlPointAffine z₀ C tξ p c₁ c₂ i j =
      BSpline.zBasis tξ p j ξ • (z₀ + (c₁ * grevilleAbscissa tξ p j + c₂) • (γ ζ - z₀)) := by
    intro j
    have hfactor :
        ∑ i ∈ clampedIdx p Nζ,
            sbTensorBasis tζ wζ tξ p Nζ i j (ζ, ξ) •
              sbControlPointAffine z₀ C tξ p c₁ c₂ i j =
          BSpline.zBasis tξ p j ξ •
            ∑ i ∈ clampedIdx p Nζ,
              NURBS.clampedBasis tζ wζ p Nζ i ζ •
                (z₀ + (c₁ * grevilleAbscissa tξ p j + c₂) • (C i - z₀)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [sbTensorBasis_apply, sbControlPointAffine_apply]; rw [mul_comm, mul_smul]
    rw [hfactor]; congr 1
    simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_smul, smul_comm (NURBS.clampedBasis tζ wζ p Nζ _ ζ)
        (c₁ * grevilleAbscissa tξ p j + c₂), ← Finset.smul_sum, hsumζ, one_smul, hγ]
  rw [Finset.sum_congr rfl fun j _ ↦ hinner j]
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, smul_smul, hsumξ, one_smul]
  have hcoeff :
      ∑ j ∈ clampedIdx p Nξ,
        BSpline.zBasis tξ p j ξ * (c₁ * grevilleAbscissa tξ p j + c₂) = c₁ * ξ + c₂ := by
    calc
      _ = c₁ * (∑ j ∈ clampedIdx p Nξ, grevilleAbscissa tξ p j * BSpline.zBasis tξ p j ξ) +
          c₂ * (∑ j ∈ clampedIdx p Nξ, BSpline.zBasis tξ p j ξ) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = c₁ * ξ + c₂ := by rw [hgrev, hsumξ, mul_one]
  rw [hcoeff]; rfl

/-- Exact tensor-product NURBS × B-spline representation of the planar SB parametrization on
`[0, 1) × [0, 1)`. -/
theorem sbParam_eq_sum_controlPoints (z₀ : EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (C : ℤ → EuclideanSpace ℝ (Fin 2))
    {tζ wζ tξ : ℤ → ℝ} {p Nζ Nξ : ℕ}
    (htζ : BSpline.IsClampedKnotVector tζ p Nζ 0 1)
    (hwζ : ∀ i ∈ clampedIdx p Nζ, 0 < wζ i)
    (htξ : BSpline.IsClampedKnotVector tξ p Nξ 0 1) (hp : 1 ≤ p)
    {ζ ξ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 1) (hξ : ξ ∈ Set.Ico (0 : ℝ) 1)
    (hγ : γ ζ = ∑ i ∈ clampedIdx p Nζ, NURBS.clampedBasis tζ wζ p Nζ i ζ • C i) :
    sbParam z₀ γ (ζ, ξ) =
      ∑ j ∈ clampedIdx p Nξ, ∑ i ∈ clampedIdx p Nζ,
        sbTensorBasis tζ wζ tξ p Nζ i j (ζ, ξ) • sbControlPoint z₀ C tξ p i j := by
  simpa [sbParamAffine_one_zero, sbControlPointAffine_one_zero] using
    sbParamAffine_eq_sum_controlPoints z₀ γ C 1 0 htζ hwζ htξ hp hζ hξ hγ

/-- On the first radial span `ξ ∈ [0, tξ 1)`, only the innermost `p + 1` radial layers
`j ∈ [1 - p, 1]` contribute to the SB tensor representation. -/
theorem sbParam_eq_sum_inner_layers_on_first_span (z₀ : EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (C : ℤ → EuclideanSpace ℝ (Fin 2))
    {tζ wζ tξ : ℤ → ℝ} {p Nζ Nξ : ℕ}
    (htζ : BSpline.IsClampedKnotVector tζ p Nζ 0 1)
    (hwζ : ∀ i ∈ clampedIdx p Nζ, 0 < wζ i)
    (htξ : BSpline.IsClampedKnotVector tξ p Nξ 0 1) (hp : 1 ≤ p)
    {ζ ξ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 1) (hξ : ξ ∈ Set.Ico (0 : ℝ) (tξ 1))
    (hγ : γ ζ = ∑ i ∈ clampedIdx p Nζ, NURBS.clampedBasis tζ wζ p Nζ i ζ • C i) :
    sbParam z₀ γ (ζ, ξ) =
      ∑ j ∈ Finset.Icc (1 - (p : ℤ)) 1, ∑ i ∈ clampedIdx p Nζ,
        sbTensorBasis tζ wζ tξ p Nζ i j (ζ, ξ) • sbControlPoint z₀ C tξ p i j := by
  have ht1_le : tξ 1 ≤ 1 :=
    htξ.eval_N_sub_p ▸ htξ.monotone (by have := htξ.add_one_le; omega)
  rw [sbParam_eq_sum_controlPoints z₀ γ C htζ hwζ htξ hp hζ ⟨hξ.1, lt_of_lt_of_le hξ.2 ht1_le⟩ hγ,
    clampedIdx_def]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by have := htξ.add_one_le; omega))
    fun j hj hj_not ↦ ?_
  rw [Finset.mem_Icc] at hj hj_not
  have hj1 : 1 < j := by omega
  have hzero : BSpline.zBasis tξ p j ξ = 0 :=
    BSpline.zBasis_eq_zero_of_lt_left htξ.monotone p j
      (lt_of_lt_of_le hξ.2 (htξ.monotone (by omega)))
  simp [sbTensorBasis_apply, hzero]

/-! ### 4. Left-Endpoint Radial Vanishing Order for Clamped B-Splines -/

/-- On `[0, t 1)` of a left-clamped monotone knot vector, every degree-`q` B-spline (`q ≤ p`,
`1 - q ≤ i`) satisfies `0 ≤ zBasis t q i ξ ≤ C * ξ ^ (i + q - 1).toNat`. -/
theorem zBasis_le_const_mul_pow_on_first_span {t : ℤ → ℝ} {p : ℕ}
    (hmono : Monotone t) (hleft : ∀ k ∈ Finset.Icc (-(p : ℤ)) 0, t k = 0)
    (ht1 : 0 < t 1) {q : ℕ} (hq : q ≤ p) (i : ℤ) (hi : 1 - (q : ℤ) ≤ i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ Set.Ico (0 : ℝ) (t 1),
      0 ≤ BSpline.zBasis t q i ξ ∧
        BSpline.zBasis t q i ξ ≤ C * ξ ^ (i + (q : ℤ) - 1).toNat := by
  induction q generalizing i with
  | zero =>
    by_cases hi1 : i ≤ 1
    · refine ⟨1, zero_le_one, fun ξ _ ↦ ?_⟩
      have hexp : (i + ((0 : ℕ) : ℤ) - 1).toNat = 0 := by omega
      rw [hexp, pow_zero, mul_one]
      exact ⟨BSpline.zBasis_nonneg hmono 0 i ξ, BSpline.zBasis_le_one hmono 0 i ξ⟩
    · refine ⟨0, le_rfl, fun ξ hξ ↦ ?_⟩
      simp [BSpline.zBasis_eq_zero_of_lt_left hmono 0 i (lt_of_lt_of_le hξ.2 (hmono (by omega)))]
  | succ q ih =>
    by_cases hi1 : i ≤ 1
    · by_cases hi_eq : i = -(q : ℤ)
      · refine ⟨1, zero_le_one, fun ξ _ ↦ ?_⟩
        have hexp : (i + ((q + 1 : ℕ) : ℤ) - 1).toNat = 0 := by omega
        rw [hexp, pow_zero, mul_one]
        exact ⟨BSpline.zBasis_nonneg hmono (q + 1) i ξ, BSpline.zBasis_le_one hmono (q + 1) i ξ⟩
      · obtain ⟨C₁, hC₁, hb₁⟩ := ih (Nat.le_of_succ_le hq) i (by omega)
        have hti_prev : t (i - 1) = 0 := hleft (i - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hti_q : t 1 ≤ t (i + (q : ℤ)) := hmono (by omega)
        have hexp_succ : (i + ((q + 1 : ℕ) : ℤ) - 1).toNat = (i + (q : ℤ) - 1).toNat + 1 := by
          omega
        have hterm₁ : ∀ ξ ∈ Set.Ico (0 : ℝ) (t 1),
            ξ / t (i + (q : ℤ)) * BSpline.zBasis t q i ξ ≤
              (C₁ / t 1) * ξ ^ (i + ((q + 1 : ℕ) : ℤ) - 1).toNat := fun ξ hξ ↦
          calc
            ξ / t (i + (q : ℤ)) * BSpline.zBasis t q i ξ
                ≤ (ξ / t 1) * (C₁ * ξ ^ (i + (q : ℤ) - 1).toNat) :=
                  mul_le_mul (div_le_div_of_nonneg_left hξ.1 ht1 hti_q) (hb₁ ξ hξ).2 (hb₁ ξ hξ).1
                    (div_nonneg hξ.1 ht1.le)
            _ = (C₁ / t 1) * ξ ^ (i + ((q + 1 : ℕ) : ℤ) - 1).toNat := by
                  rw [hexp_succ, pow_succ]; ring
        by_cases hi_one : i = 1
        · refine ⟨C₁ / t 1, div_nonneg hC₁ ht1.le, fun ξ hξ ↦
            ⟨BSpline.zBasis_nonneg hmono (q + 1) i ξ, ?_⟩⟩
          rw [BSpline.zBasis_succ, hti_prev, sub_zero, sub_zero,
            BSpline.zBasis_eq_zero_of_lt_left hmono q (i + 1)
              (lt_of_lt_of_le hξ.2 (hmono (by omega))), mul_zero, add_zero]
          exact hterm₁ ξ hξ
        · obtain ⟨C₂, hC₂, hb₂⟩ := ih (Nat.le_of_succ_le hq) (i + 1) (by omega)
          have hti : t i = 0 := hleft i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hti_q1 : 0 < t (i + (q : ℤ) + 1) := lt_of_lt_of_le ht1 (hmono (by omega))
          have hexp₂ : (i + 1 + (q : ℤ) - 1).toNat = (i + ((q + 1 : ℕ) : ℤ) - 1).toNat := by omega
          refine ⟨C₁ / t 1 + C₂, add_nonneg (div_nonneg hC₁ ht1.le) hC₂, fun ξ hξ ↦
            ⟨BSpline.zBasis_nonneg hmono (q + 1) i ξ, ?_⟩⟩
          rw [BSpline.zBasis_succ, hti_prev, hti, sub_zero, sub_zero, sub_zero]
          have hratio₂ : (t (i + (q : ℤ) + 1) - ξ) / t (i + (q : ℤ) + 1) ≤ 1 :=
            (div_le_one hti_q1).mpr (by linarith [hξ.1])
          have hterm₂ :
              (t (i + (q : ℤ) + 1) - ξ) / t (i + (q : ℤ) + 1) * BSpline.zBasis t q (i + 1) ξ ≤
                C₂ * ξ ^ (i + ((q + 1 : ℕ) : ℤ) - 1).toNat :=
            (mul_le_mul_of_nonneg_right hratio₂ (hb₂ ξ hξ).1).trans
              (by rw [one_mul, ← hexp₂]; exact (hb₂ ξ hξ).2)
          linarith [hterm₁ ξ hξ, hterm₂]
    · refine ⟨0, le_rfl, fun ξ hξ ↦ ?_⟩
      simp [BSpline.zBasis_eq_zero_of_lt_left hmono (q + 1) i
        (lt_of_lt_of_le hξ.2 (hmono (by omega)))]

/-- Quadratic left-endpoint vanishing: for a clamped knot vector on `[0, 1]` and `j ≥ 3 - p`
(paper 1-based `j ≥ 3`), `zBasis t p j ξ ≤ C * ξ ^ 2` on `[0, t 1)`. -/
theorem zBasis_O_sq_of_ge_three {t : ℤ → ℝ} {p N : ℕ}
    (ht : BSpline.IsClampedKnotVector t p N 0 1) {j : ℤ} (hj : 3 - (p : ℤ) ≤ j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ Set.Ico (0 : ℝ) (t 1), BSpline.zBasis t p j ξ ≤ C * ξ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := zBasis_le_const_mul_pow_on_first_span ht.monotone
    (fun _ hk ↦ ht.left_clamped hk) ht.lt_one le_rfl j (by omega)
  have ht1_le : t 1 ≤ 1 := ht.eval_N_sub_p ▸ ht.monotone (by have := ht.add_one_le; omega)
  refine ⟨C, hC, fun ξ hξ ↦ (hbound ξ hξ).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hξ.1 (le_of_lt (lt_of_lt_of_le hξ.2 ht1_le)) (by omega)) hC)⟩

/-- Every clamped B-spline basis function with `j ≥ 3 - p` vanishes at `ξ = 0`. -/
private lemma zBasis_eval_zero_of_ge_three {t : ℤ → ℝ} {p N : ℕ}
    (ht : BSpline.IsClampedKnotVector t p N 0 1) {j : ℤ} (hj : 3 - (p : ℤ) ≤ j) :
    BSpline.zBasis t p j 0 = 0 :=
  BSpline.zBasis_clamped_left_endpoint_eq_zero_of_ne ht (by omega)

/-- Linear left-endpoint vanishing of the derivative: for a clamped degree-`(p + 1)` knot vector
on `[0, 1]` and `j ≥ 3 - (p + 1)`, `|zBasisDeriv t p j ξ| ≤ C * ξ` on `[0, t 1)`. -/
theorem zBasisDeriv_O_linear_of_ge_three {t : ℤ → ℝ} {p N : ℕ}
    (ht : BSpline.IsClampedKnotVector t (p + 1) N 0 1)
    {j : ℤ} (hj : 3 - ((p + 1 : ℕ) : ℤ) ≤ j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ Set.Ico (0 : ℝ) (t 1), |BSpline.zBasisDeriv t p j ξ| ≤ C * ξ := by
  have ht1_le : t 1 ≤ 1 := ht.eval_N_sub_p ▸ ht.monotone (by have := ht.add_one_le; omega)
  obtain ⟨C₁, hC₁, hb₁⟩ := zBasis_le_const_mul_pow_on_first_span ht.monotone
    (fun _ hk ↦ ht.left_clamped hk) ht.lt_one (Nat.le_succ p) j (by omega)
  obtain ⟨C₂, hC₂, hb₂⟩ := zBasis_le_const_mul_pow_on_first_span ht.monotone
    (fun _ hk ↦ ht.left_clamped hk) ht.lt_one (Nat.le_succ p) (j + 1) (by omega)
  let a : ℝ := (p + 1 : ℝ) / (t (j + (p : ℤ)) - t (j - 1))
  let b : ℝ := (p + 1 : ℝ) / (t (j + (p : ℤ) + 1) - t j)
  refine ⟨|a| * C₁ + |b| * C₂, add_nonneg (mul_nonneg (abs_nonneg a) hC₁)
    (mul_nonneg (abs_nonneg b) hC₂), fun ξ hξ ↦ ?_⟩
  have hξ1 : ξ ≤ 1 := le_of_lt (lt_of_lt_of_le hξ.2 ht1_le)
  have h1 : |BSpline.zBasis t p j ξ| ≤ C₁ * ξ := by
    rw [abs_of_nonneg (hb₁ ξ hξ).1]
    have hpow := pow_le_pow_of_le_one hξ.1 hξ1 (by omega : 1 ≤ (j + (p : ℤ) - 1).toNat)
    exact (hb₁ ξ hξ).2.trans (by simpa [pow_one] using mul_le_mul_of_nonneg_left hpow hC₁)
  have h2 : |BSpline.zBasis t p (j + 1) ξ| ≤ C₂ * ξ := by
    rw [abs_of_nonneg (hb₂ ξ hξ).1]
    have hpow := pow_le_pow_of_le_one hξ.1 hξ1 (by omega : 1 ≤ (j + 1 + (p : ℤ) - 1).toNat)
    exact (hb₂ ξ hξ).2.trans (by simpa [pow_one] using mul_le_mul_of_nonneg_left hpow hC₂)
  calc
    |BSpline.zBasisDeriv t p j ξ|
        = |a * BSpline.zBasis t p j ξ - b * BSpline.zBasis t p (j + 1) ξ| := by
          rw [BSpline.zBasisDeriv_apply]
    _ ≤ |a| * |BSpline.zBasis t p j ξ| + |b| * |BSpline.zBasis t p (j + 1) ξ| := by
          simpa [abs_mul] using abs_sub (a * BSpline.zBasis t p j ξ)
            (b * BSpline.zBasis t p (j + 1) ξ)
    _ ≤ (|a| * C₁ + |b| * C₂) * ξ := by
          linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg a),
            mul_le_mul_of_nonneg_left h2 (abs_nonneg b)]

/-- Every clamped degree-`(p + 1)` B-spline derivative with `j ≥ 3 - (p + 1)` vanishes at `0`. -/
theorem zBasisDeriv_eval_zero_of_ge_three {t : ℤ → ℝ} {p N : ℕ}
    (ht : BSpline.IsClampedKnotVector t (p + 1) N 0 1)
    {j : ℤ} (hj : 3 - ((p + 1 : ℕ) : ℤ) ≤ j) :
    BSpline.zBasisDeriv t p j 0 = 0 := by
  obtain ⟨C, _, hbound⟩ := zBasisDeriv_O_linear_of_ge_three ht hj
  exact abs_nonpos_iff.mp (by simpa using hbound 0 ⟨le_rfl, ht.lt_one⟩)

/-! ### 5. Multi-Patch SB-IGA Spaces, Regular Patch Coupling, and Shell Middle-Surface -/

section MultiPatch

variable {ι : Type*} (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  (Ω_patch : ι → Set (EuclideanSpace ℝ (Fin 2)))
  (V_patch : ι → Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ))

/-- Multi-patch geometric partition of a planar domain `Ω`: the patch closures cover `closure Ω`
and distinct patches are pairwise disjoint. -/
def IsMultiPatchPartition : Prop :=
  (⋃ m, closure (Ω_patch m)) = closure Ω ∧
    Pairwise (fun k l ↦ Disjoint (Ω_patch k) (Ω_patch l))

theorem isMultiPatchPartition_def :
    IsMultiPatchPartition (ι := ι) = fun Ω Ω_patch ↦
      (⋃ m, closure (Ω_patch m)) = closure Ω ∧
        Pairwise (fun k l ↦ Disjoint (Ω_patch k) (Ω_patch l)) := rfl

@[simp, grind =] theorem isMultiPatchPartition_iff :
    IsMultiPatchPartition Ω Ω_patch ↔
      (⋃ m, closure (Ω_patch m)) = closure Ω ∧
        Pairwise (fun k l ↦ Disjoint (Ω_patch k) (Ω_patch l)) := Iff.rfl

/-- Every patch in a multi-patch partition lies inside `closure Ω`. -/
theorem IsMultiPatchPartition.subset_closure {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {Ω_patch : ι → Set (EuclideanSpace ℝ (Fin 2))} (h : IsMultiPatchPartition Ω Ω_patch) (m : ι) :
    Ω_patch m ⊆ closure Ω :=
  _root_.subset_closure.trans ((Set.subset_iUnion (fun k ↦ closure (Ω_patch k)) m).trans h.1.subset)

/-- Multi-patch IGA space `V_h^M`: functions agreeing on every patch `Ω_patch m` with a member
of `V_patch m`. -/
def multiPatchIGASpace : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) where
  carrier := {φ | ∀ m, ∃ ψ ∈ V_patch m, Set.EqOn φ ψ (Ω_patch m)}
  zero_mem' m := ⟨0, (V_patch m).zero_mem, Set.eqOn_refl 0 _⟩
  add_mem' h₁ h₂ m := by
    obtain ⟨ψ₁, hψ₁, heq₁⟩ := h₁ m; obtain ⟨ψ₂, hψ₂, heq₂⟩ := h₂ m
    exact ⟨ψ₁ + ψ₂, (V_patch m).add_mem hψ₁ hψ₂, fun θ hθ ↦ by simp [heq₁ hθ, heq₂ hθ]⟩
  smul_mem' c _ h m := by
    obtain ⟨ψ, hψ, heq⟩ := h m
    exact ⟨c • ψ, (V_patch m).smul_mem c hψ, fun θ hθ ↦ by simp [heq hθ]⟩

@[simp, grind =] theorem mem_multiPatchIGASpace_iff {Ω_patch : ι → Set (EuclideanSpace ℝ (Fin 2))}
    {V_patch : ι → Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ)} {φ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    φ ∈ multiPatchIGASpace Ω_patch V_patch ↔
      ∀ m, ∃ ψ ∈ V_patch m, Set.EqOn φ ψ (Ω_patch m) := Iff.rfl

/-- Globally `C¹`-smooth multi-patch IGA space `V_h^M ∩ C¹(Ω)`. -/
def multiPatchC1IGASpace : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) where
  carrier := {φ | φ ∈ multiPatchIGASpace Ω_patch V_patch ∧ ContDiffOn ℝ 1 φ Ω}
  zero_mem' := ⟨(multiPatchIGASpace Ω_patch V_patch).zero_mem, contDiffOn_const⟩
  add_mem' h₁ h₂ := ⟨(multiPatchIGASpace Ω_patch V_patch).add_mem h₁.1 h₂.1, h₁.2.add h₂.2⟩
  smul_mem' c _ h :=
    ⟨(multiPatchIGASpace Ω_patch V_patch).smul_mem c h.1, contDiffOn_const.smul h.2⟩

@[simp, grind =] theorem mem_multiPatchC1IGASpace_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {Ω_patch : ι → Set (EuclideanSpace ℝ (Fin 2))}
    {V_patch : ι → Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ)} {φ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    φ ∈ multiPatchC1IGASpace Ω Ω_patch V_patch ↔
      φ ∈ multiPatchIGASpace Ω_patch V_patch ∧ ContDiffOn ℝ 1 φ Ω := Iff.rfl

/-- The `C¹`-coupled multi-patch space is a subspace of `multiPatchIGASpace`. -/
theorem multiPatchC1IGASpace_le :
    multiPatchC1IGASpace Ω Ω_patch V_patch ≤ multiPatchIGASpace Ω_patch V_patch :=
  fun _ h ↦ h.1

end MultiPatch

section PatchSpaces

variable (tζ wζ tξ : ℤ → ℝ) (p Nζ Nξ : ℕ)

/-- Parametric reference space `N_p^r ⊗ S_p^r` spanned by `sbTensorBasis`. -/
noncomputable def sbRefSpace : Submodule ℝ (ℝ × ℝ → ℝ) :=
  Isoparametric.refSpace fun idx : clampedIdx p Nζ × clampedIdx p Nξ ↦
    sbTensorBasis tζ wζ tξ p Nζ idx.1.1 idx.2.1

theorem sbRefSpace_def :
    sbRefSpace tζ wζ tξ p Nζ Nξ =
      Isoparametric.refSpace fun idx : clampedIdx p Nζ × clampedIdx p Nξ ↦
        sbTensorBasis tζ wζ tξ p Nζ idx.1.1 idx.2.1 := rfl

/-- Single-patch physical SB-IGA pushforward space `V_h = {φ̂ ∘ F⁻¹ | φ̂ ∈ N_p^r ⊗ S_p^r}`. -/
noncomputable def sbPatchSpace (F_inv : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  Submodule.span ℝ (Set.range fun idx : clampedIdx p Nζ × clampedIdx p Nξ ↦
    fun θ ↦ sbTensorBasis tζ wζ tξ p Nζ idx.1.1 idx.2.1 (F_inv θ))

theorem sbPatchSpace_def (F_inv : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) :
    sbPatchSpace tζ wζ tξ p Nζ Nξ F_inv =
      Submodule.span ℝ (Set.range fun idx : clampedIdx p Nζ × clampedIdx p Nξ ↦
        fun θ ↦ sbTensorBasis tζ wζ tξ p Nζ idx.1.1 idx.2.1 (F_inv θ)) := rfl

/-- When `F_inv = F.symm`, `sbPatchSpace` coincides with `Isoparametric.space`. -/
theorem sbPatchSpace_eq_isoparametricSpace (F : (ℝ × ℝ) ≃ EuclideanSpace ℝ (Fin 2)) :
    sbPatchSpace tζ wζ tξ p Nζ Nξ F.symm =
      Isoparametric.space F fun idx : clampedIdx p Nζ × clampedIdx p Nξ ↦
        sbTensorBasis tζ wζ tξ p Nζ idx.1.1 idx.2.1 := by
  rw [sbPatchSpace_def, Isoparametric.space_def]; simp [Isoparametric.pushforward_def]

/-- Shell middle-surface parametrization `R^m(θ) = ∑_{j,i} (N_{i,p} · B_{j,p})(F_m⁻¹(θ)) P_{i,j}`
on a single SB-IGA patch. -/
noncomputable def shellMidSurfacePatch (F_inv : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    (P : ℤ → ℤ → EuclideanSpace ℝ (Fin 3)) (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  ∑ j ∈ clampedIdx p Nξ, ∑ i ∈ clampedIdx p Nζ,
    sbTensorBasis tζ wζ tξ p Nζ i j (F_inv θ) • P i j

theorem shellMidSurfacePatch_def (F_inv : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    (P : ℤ → ℤ → EuclideanSpace ℝ (Fin 3)) :
    shellMidSurfacePatch tζ wζ tξ p Nζ Nξ F_inv P =
      fun θ ↦ ∑ j ∈ clampedIdx p Nξ, ∑ i ∈ clampedIdx p Nζ,
        sbTensorBasis tζ wζ tξ p Nζ i j (F_inv θ) • P i j := rfl

@[simp, grind =] theorem shellMidSurfacePatch_apply (F_inv : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    (P : ℤ → ℤ → EuclideanSpace ℝ (Fin 3)) (θ : EuclideanSpace ℝ (Fin 2)) :
    shellMidSurfacePatch tζ wζ tξ p Nζ Nξ F_inv P θ =
      ∑ j ∈ clampedIdx p Nξ, ∑ i ∈ clampedIdx p Nζ,
        sbTensorBasis tζ wζ tξ p Nζ i j (F_inv θ) • P i j := rfl

/-- Each Cartesian component of `shellMidSurfacePatch` lies in `sbPatchSpace`. -/
theorem shellMidSurfacePatch_coord_mem_sbPatchSpace (F_inv : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    (P : ℤ → ℤ → EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    (fun θ ↦ shellMidSurfacePatch tζ wζ tξ p Nζ Nξ F_inv P θ k) ∈
      sbPatchSpace tζ wζ tξ p Nζ Nξ F_inv := by
  have heq :
      (fun θ ↦ shellMidSurfacePatch tζ wζ tξ p Nζ Nξ F_inv P θ k) =
        ∑ j : clampedIdx p Nξ, ∑ i : clampedIdx p Nζ,
          (P i.1 j.1 k) • (fun θ ↦ sbTensorBasis tζ wζ tξ p Nζ i.1 j.1 (F_inv θ)) := by
    ext θ
    simp only [shellMidSurfacePatch_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_attach (clampedIdx p Nξ)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_attach (clampedIdx p Nζ)]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

end PatchSpaces

/-- Constant 3D control points reproduce the constant shell position vector on the patch. -/
theorem shellMidSurfacePatch_const {tζ wζ tξ : ℤ → ℝ} {p Nζ Nξ : ℕ}
    (htζ : BSpline.IsClampedKnotVector tζ p Nζ 0 1)
    (hwζ : ∀ i ∈ clampedIdx p Nζ, 0 < wζ i)
    (htξ : BSpline.IsClampedKnotVector tξ p Nξ 0 1)
    (F_inv : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    (P₀ : EuclideanSpace ℝ (Fin 3)) {θ : EuclideanSpace ℝ (Fin 2)}
    (hq1 : (F_inv θ).1 ∈ Set.Ico (0 : ℝ) 1) (hq2 : (F_inv θ).2 ∈ Set.Ico (0 : ℝ) 1) :
    shellMidSurfacePatch tζ wζ tξ p Nζ Nξ F_inv (fun _ _ ↦ P₀) θ = P₀ := by
  rw [shellMidSurfacePatch_apply]
  simp only [← Finset.sum_smul]
  rw [sum_sbTensorBasis_eq_one htζ hwζ htξ hq1 hq2, one_smul]

/-- Regular multi-patch SB-IGA coupling: common degree `p`, radial knot vector `tξ`, and
regularity `0 < r ≤ p` (interior knot multiplicities `≤ p - r`); each `F m` is a `C¹` bijection
`(0, 1)² ↔ Ω_patch m` with `C¹` inverse `F_inv m`; and adjacent patches (`adj k l`) have
coinciding control points along every radial layer of the interface. -/
def IsRegularPatchCoupling {ι : Type*} (p r Nξ : ℕ) (Nζ : ι → ℕ)
    (tζ : ι → ℤ → ℝ) (tξ : ℤ → ℝ) (Ω_patch : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (F : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 2))
    (F_inv : ι → EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    (C : ι → ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (adj : ι → ι → Prop) : Prop :=
  let Ω_hat : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  0 < r ∧ r ≤ p ∧ BSpline.IsClampedKnotVector tξ p Nξ 0 1 ∧
  (∀ τ ∈ Set.Ioo (0 : ℝ) 1, BSpline.knotMult tξ (-(p : ℤ)) (Nξ : ℤ) τ ≤ p - r) ∧
  (∀ m,
    BSpline.IsClampedKnotVector (tζ m) p (Nζ m) 0 1 ∧
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1, BSpline.knotMult (tζ m) (-(p : ℤ)) (Nζ m : ℤ) τ ≤ p - r) ∧
    Set.MapsTo (F m) Ω_hat (Ω_patch m) ∧ Set.MapsTo (F_inv m) (Ω_patch m) Ω_hat ∧
    Set.LeftInvOn (F_inv m) (F m) Ω_hat ∧ Set.RightInvOn (F_inv m) (F m) (Ω_patch m) ∧
    ContDiffOn ℝ 1 (F m) Ω_hat ∧ ContDiffOn ℝ 1 (F_inv m) (Ω_patch m)) ∧
  (∀ k l, adj k l → ∀ j ∈ clampedIdx p Nξ,
    C k ((Nζ k : ℤ) - (p : ℤ)) j = C l (1 - (p : ℤ)) j)

/-- Intended-domain non-vacuity witness: two adjacent open triangular SB-IGA patches meeting along
the positive vertical axis satisfy `IsMultiPatchPartition` and `IsRegularPatchCoupling`
simultaneously (`p = 1`, `r = 1`, Bézier clamped knots, `C¹` rational inverses, and matching
Greville SB control points along the interface). -/
theorem exists_two_patch_regular_coupling_witness :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (Ω_patch : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)))
      (tζ : Fin 2 → ℤ → ℝ) (tξ : ℤ → ℝ)
      (F : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 2))
      (F_inv : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
      (C : Fin 2 → ℤ → ℤ → EuclideanSpace ℝ (Fin 2)),
      IsMultiPatchPartition Ω Ω_patch ∧
      IsRegularPatchCoupling 1 1 2 (fun _ ↦ 2) tζ tξ Ω_patch F F_inv C
        (fun k l ↦ k = 0 ∧ l = 1) := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have he : ∀ (v : Fin 2 → ℝ) (i : Fin 2), (e v) i = v i := fun _ _ ↦ rfl
  let t : ℤ → ℝ := BSpline.bezierKnotVector 0 1
  let Ω_hat : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  let Ω₀ : Set (EuclideanSpace ℝ (Fin 2)) := {θ | 0 < θ 0 ∧ 0 < θ 1 ∧ θ 0 + θ 1 < 1}
  let R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun θ ↦ e ![-θ 1, θ 0]
  let R_inv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun θ ↦ e ![θ 1, -θ 0]
  have hRL : ∀ θ, R_inv (R θ) = θ := fun θ ↦ by
    ext i; fin_cases i <;> simp [R, R_inv, he]
  have hRR : ∀ θ, R (R_inv θ) = θ := fun θ ↦ by
    ext i; fin_cases i <;> simp [R, R_inv, he]
  let Ω₁ : Set (EuclideanSpace ℝ (Fin 2)) := R_inv ⁻¹' Ω₀
  let F₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ e ![q.2 * (1 - q.1), q.2 * q.1]
  let F₀_inv : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun θ ↦ (θ 1 / (θ 0 + θ 1), θ 0 + θ 1)
  let Ω_patch : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun m ↦ if m = 0 then Ω₀ else Ω₁
  let F : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun m ↦ if m = 0 then F₀ else R ∘ F₀
  let F_inv : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ × ℝ :=
    fun m ↦ if m = 0 then F₀_inv else F₀_inv ∘ R_inv
  let Cbdy : Fin 2 → ℤ → EuclideanSpace ℝ (Fin 2) := fun m i ↦
    if m = 0 then (if i = 0 then e ![1, 0] else e ![0, 1])
    else (if i = 0 then e ![0, 1] else e ![-1, 0])
  let C : Fin 2 → ℤ → ℤ → EuclideanSpace ℝ (Fin 2) :=
    fun m i j ↦ sbControlPoint 0 (Cbdy m) t 1 i j
  have ht_clamped : BSpline.IsClampedKnotVector t 1 2 0 1 :=
    BSpline.isClampedKnotVector_bezierKnotVector 1 zero_lt_one
  have ht_mult : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, BSpline.knotMult t (-(1 : ℤ)) (2 : ℤ) τ ≤ 0 := by
    intro τ hτ
    have hzero : BSpline.knotMult t (-(1 : ℤ)) (2 : ℤ) τ = 0 := by
      rw [BSpline.knotMult_eq_zero_iff]
      intro i _; simp only [t, BSpline.bezierKnotVector_apply]; split_ifs <;> linarith [hτ.1, hτ.2]
    omega
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  have hpart : IsMultiPatchPartition (Ω₀ ∪ Ω₁) Ω_patch := by
    refine ⟨by ext θ; simp [Ω_patch, Fin.exists_fin_two, closure_union], ?_⟩
    intro k l hkl
    rcases hfin2 k with rfl | rfl <;> rcases hfin2 l with rfl | rfl
    · exact (hkl rfl).elim
    · exact Set.disjoint_left.mpr fun θ h0 h1 ↦ by
        have h1' : 0 < -θ 0 := by simpa [Ω₁, Ω₀, R_inv, he] using h1.2.1
        linarith [h0.1]
    · exact Set.disjoint_left.mpr fun θ h1 h0 ↦ by
        have h1' : 0 < -θ 0 := by simpa [Ω₁, Ω₀, R_inv, he] using h1.2.1
        linarith [h0.1]
    · exact (hkl rfl).elim
  have hproj (i : Fin 2) : ContDiff ℝ 1 (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hR_sm : ContDiff ℝ 1 R := e.contDiff.comp (contDiff_pi.mpr fun i ↦ by
    fin_cases i; exacts [(hproj 1).neg, hproj 0])
  have hRi_sm : ContDiff ℝ 1 R_inv := e.contDiff.comp (contDiff_pi.mpr fun i ↦ by
    fin_cases i; exacts [hproj 1, (hproj 0).neg])
  have hF₀_sm : ContDiffOn ℝ 1 F₀ Ω_hat := e.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiffOn_snd.mul (contDiffOn_const.sub contDiffOn_fst)
    · exact contDiffOn_snd.mul contDiffOn_fst)
  have hF₀i_sm : ContDiffOn ℝ 1 F₀_inv Ω₀ :=
    ((hproj 1).contDiffOn.div ((hproj 0).contDiffOn.add (hproj 1).contDiffOn)
      fun (θ : EuclideanSpace ℝ (Fin 2)) (h : θ ∈ Ω₀) ↦ ne_of_gt (add_pos h.1 h.2.1)).prodMk
      ((hproj 0).contDiffOn.add (hproj 1).contDiffOn)
  have hM0 : Set.MapsTo F₀ Ω_hat Ω₀ := fun q hq ↦
    ⟨by simpa [F₀, he] using mul_pos hq.2.1 (sub_pos.mpr hq.1.2),
      by simpa [F₀, he] using mul_pos hq.2.1 hq.1.1,
      by simp only [F₀, he, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hq.2.2]⟩
  have hM0i : Set.MapsTo F₀_inv Ω₀ Ω_hat := fun θ hθ ↦ by
    have hp : 0 < θ 0 + θ 1 := add_pos hθ.1 hθ.2.1
    exact ⟨⟨div_pos hθ.2.1 hp, (div_lt_one hp).mpr (by linarith [hθ.1])⟩, ⟨hp, hθ.2.2⟩⟩
  have hL0 : Set.LeftInvOn F₀_inv F₀ Ω_hat := fun q hq ↦ by
    have hξ : q.2 ≠ 0 := ne_of_gt hq.2.1
    ext <;> simp only [F₀, F₀_inv, he, Matrix.cons_val_zero, Matrix.cons_val_one]
    · field_simp [hξ]; ring
    · ring
  have hR0 : Set.RightInvOn F₀_inv F₀ Ω₀ := fun θ hθ ↦ by
    have hp : θ 0 + θ 1 ≠ 0 := ne_of_gt (add_pos hθ.1 hθ.2.1)
    ext i
    rcases hfin2 i with rfl | rfl
    · simp only [F₀, F₀_inv, he, Matrix.cons_val_zero]; field_simp [hp]; ring
    · simp only [F₀, F₀_inv, he, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hp]
  refine ⟨Ω₀ ∪ Ω₁, Ω_patch, fun _ ↦ t, t, F, F_inv, C, hpart,
    by omega, by omega, ht_clamped, ht_mult, ?_, ?_⟩
  · intro m
    rcases hfin2 m with rfl | rfl
    · simp only [Ω_patch, F, F_inv, ↓reduceIte]
      exact ⟨ht_clamped, ht_mult, hM0, hM0i, hL0, hR0, hF₀_sm, hF₀i_sm⟩
    · simp only [Ω_patch, F, F_inv, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨ht_clamped, ht_mult, fun q hq ↦ by simpa [Ω₁, hRL] using hM0 hq,
        fun θ hθ ↦ hM0i hθ, fun q hq ↦ by simp [hRL, hL0 hq],
        fun θ hθ ↦ by simp [hR0 hθ, hRR],
        hR_sm.comp_contDiffOn hF₀_sm, hF₀i_sm.comp hRi_sm.contDiffOn fun _ h ↦ h⟩
  · rintro k l ⟨rfl, rfl⟩ j _
    exact sbControlPoint_interface_match 0 (Cbdy 0) (Cbdy 1) t 1 (by simp [Cbdy]) j

end Papers.arxiv_2304_05857
