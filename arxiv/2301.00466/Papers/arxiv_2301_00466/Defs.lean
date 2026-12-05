module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhiyong Sun, "A gathering of Barbalat's lemmas and their (unsung) cousins", arXiv:2301.00466
   (v1), https://arxiv.org/abs/2301.00466v1. Original paper copyright (c) 2023 Zhiyong Sun,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Half-Line Signal Definitions (`arXiv:2301.00466v1`)

This module defines the Section 1 half-line $L^p$ and $L^\infty$ signal functionals and
boundedness predicate from Zhiyong Sun, *A gathering of Barbalat's lemmas and their (unsung)
cousins* (`arXiv:2301.00466v1`), together with their basic algebraic and order API, strictly
inside `namespace Papers.arxiv_2301_00466`.

## Main declarations

* `Papers.arxiv_2301_00466.halfLineLpNorm`:
  the half-line $L^p$ functional $(\int_0^\infty \|f(s)\|^p\,ds)^{1/p}$ on $[0, \infty)$.
* `Papers.arxiv_2301_00466.IsBoundedOnHalfLine`:
  pointwise boundedness $\sup_{t \ge 0} \|f(t)\| < \infty$ on $[0, \infty)$.
* `Papers.arxiv_2301_00466.halfLineSupNorm`:
  the pointwise supremum norm $\sup_{t \ge 0} \|f(t)\|$ on $[0, \infty)$.

## Source correspondence

* `arXiv:2301.00466v1`, Section 1 ("Definitions and notations", lines 130–134):
  `halfLineLpNorm`, `IsBoundedOnHalfLine`, `halfLineSupNorm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_00466

open MeasureTheory Set

section HalfLineLp

variable {E : Type*} [NormedAddCommGroup E]

/-- The half-line $L^p$ functional $(\int_0^\infty \|f(s)\|^p\,ds)^{1/p}$ of a signal
`f : ℝ → E` on `[0, ∞)`. -/
noncomputable def halfLineLpNorm (f : ℝ → E) (p : ℝ) : ℝ :=
  (∫ s in Set.Ici (0 : ℝ), ‖f s‖ ^ p) ^ (1 / p)

/-- Definitional unfolding of `halfLineLpNorm`. -/
theorem halfLineLpNorm_def (f : ℝ → E) (p : ℝ) :
    halfLineLpNorm f p = (∫ s in Set.Ici (0 : ℝ), ‖f s‖ ^ p) ^ (1 / p) := by
  rfl

@[simp]
theorem halfLineLpNorm_zero {p : ℝ} (hp : p ≠ 0) :
    halfLineLpNorm (0 : ℝ → E) p = 0 := by
  simp [halfLineLpNorm, Real.zero_rpow hp, Real.zero_rpow (inv_ne_zero hp)]

@[simp]
theorem halfLineLpNorm_fun_zero {p : ℝ} (hp : p ≠ 0) :
    halfLineLpNorm (fun _ : ℝ ↦ (0 : E)) p = 0 :=
  halfLineLpNorm_zero hp

/-- `halfLineLpNorm f p` is nonnegative for every `f : ℝ → E` and `p : ℝ`. -/
theorem halfLineLpNorm_nonneg (f : ℝ → E) (p : ℝ) :
    0 ≤ halfLineLpNorm f p :=
  Real.rpow_nonneg (integral_nonneg fun s ↦ Real.rpow_nonneg (norm_nonneg (f s)) p) (1 / p)

end HalfLineLp

section HalfLineLinfty

variable {E : Type*} [NormedAddCommGroup E]

/-- Pointwise norm boundedness of a signal `f : ℝ → E` on `[0, ∞)`, i.e.,
`BddAbove ((fun t ↦ ‖f t‖) '' Set.Ici 0)`. -/
def IsBoundedOnHalfLine (f : ℝ → E) : Prop :=
  BddAbove ((fun t ↦ ‖f t‖) '' Set.Ici (0 : ℝ))

/-- Definitional unfolding of `IsBoundedOnHalfLine`. -/
theorem isBoundedOnHalfLine_def (f : ℝ → E) :
    IsBoundedOnHalfLine f = BddAbove ((fun t ↦ ‖f t‖) '' Set.Ici (0 : ℝ)) := by
  rfl

@[grind =]
theorem isBoundedOnHalfLine_iff {f : ℝ → E} :
    IsBoundedOnHalfLine f ↔ ∃ M : ℝ, ∀ t ≥ (0 : ℝ), ‖f t‖ ≤ M := by
  simp only [IsBoundedOnHalfLine, bddAbove_def, mem_image, mem_Ici, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- `IsBoundedOnHalfLine f` is equivalent to metric boundedness of the image `f '' [0, ∞)`. -/
theorem isBoundedOnHalfLine_iff_isBounded {f : ℝ → E} :
    IsBoundedOnHalfLine f ↔ Bornology.IsBounded (f '' Set.Ici (0 : ℝ)) := by
  rw [isBoundedOnHalfLine_iff, isBounded_iff_forall_norm_le]
  simp only [mem_image, mem_Ici, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

@[simp]
theorem isBoundedOnHalfLine_zero : IsBoundedOnHalfLine (0 : ℝ → E) :=
  isBoundedOnHalfLine_iff.mpr ⟨0, fun _ _ ↦ by simp⟩

@[simp]
theorem isBoundedOnHalfLine_fun_zero : IsBoundedOnHalfLine (fun _ : ℝ ↦ (0 : E)) :=
  isBoundedOnHalfLine_zero

/-- Pointwise supremum norm $\sup_{t \ge 0} \|f(t)\|$ of a signal `f : ℝ → E` on `[0, ∞)`. -/
noncomputable def halfLineSupNorm (f : ℝ → E) : ℝ :=
  sSup ((fun t ↦ ‖f t‖) '' Set.Ici (0 : ℝ))

/-- Definitional unfolding of `halfLineSupNorm`. -/
theorem halfLineSupNorm_def (f : ℝ → E) :
    halfLineSupNorm f = sSup ((fun t ↦ ‖f t‖) '' Set.Ici (0 : ℝ)) := by
  rfl

@[simp]
theorem halfLineSupNorm_zero : halfLineSupNorm (0 : ℝ → E) = 0 := by
  have himg : ((fun t : ℝ ↦ ‖(0 : ℝ → E) t‖) '' Set.Ici (0 : ℝ)) = {(0 : ℝ)} := by simp
  rw [halfLineSupNorm, himg, csSup_singleton]

@[simp]
theorem halfLineSupNorm_fun_zero : halfLineSupNorm (fun _ : ℝ ↦ (0 : E)) = 0 :=
  halfLineSupNorm_zero

/-- `halfLineSupNorm f` is nonnegative for every `f : ℝ → E`. -/
theorem halfLineSupNorm_nonneg (f : ℝ → E) : 0 ≤ halfLineSupNorm f := by
  apply Real.sSup_nonneg
  rintro _ ⟨t, _, rfl⟩
  exact norm_nonneg (f t)

/-- If `f` is bounded on `[0, ∞)`, then `‖f t‖ ≤ halfLineSupNorm f` for every `t ≥ 0`. -/
theorem norm_le_halfLineSupNorm {f : ℝ → E} (hf : IsBoundedOnHalfLine f) {t : ℝ} (ht : 0 ≤ t) :
    ‖f t‖ ≤ halfLineSupNorm f :=
  le_csSup hf ⟨t, ht, rfl⟩

/-- For a bounded signal `f` on `[0, ∞)`, `halfLineSupNorm f ≤ M` holds if and only if
`‖f t‖ ≤ M` for all `t ≥ 0`. -/
theorem halfLineSupNorm_le_iff {f : ℝ → E} {M : ℝ} (hf : IsBoundedOnHalfLine f) :
    halfLineSupNorm f ≤ M ↔ ∀ t ≥ (0 : ℝ), ‖f t‖ ≤ M := by
  rw [halfLineSupNorm, csSup_le_iff hf (Set.nonempty_Ici.image _)]
  simp only [mem_image, mem_Ici, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

end HalfLineLinfty

end Papers.arxiv_2301_00466
