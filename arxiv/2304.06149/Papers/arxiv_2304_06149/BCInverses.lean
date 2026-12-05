module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Mariela Morillas, "Generalized
   inverses, ideals, and projectors in rings", arXiv:2304.06149,
   https://arxiv.org/abs/2304.06149v4, DOI: https://doi.org/10.2298/FIL2419715M. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06149.BasicProjectorRelations
public import Papers.arxiv_2304_06149.OuterPrescribedIdeals
public import PaperLib.RingTheory.GeneralizedInverse.WeightedInverse
public import PaperLib.RingTheory.GeneralizedInverse.HybridInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.TFAE

/-!
# $(b, c)$-Inverses, Hybrid Variants, and Product `{1}`-Inverse Representations

Section 7.3 of Morillas (*Generalized inverses, ideals, and projectors in rings*,
`arXiv:2304.06149v4`, `main.tex:2482–2671`), formalized under standard Lean axioms:

- **Canonical bridges and Mary's inverse along an element**: equivalences and chosen-witness
  equalities connecting `IsWeightedBCInverse`, `IsRightHybridBCInverse`, `IsLeftHybridBCInverse`,
  and `IsAnnihilatorBCInverse` at $(1, 1)$ and $v a w$ with `IsOuter*Inverse`, Drazin's defining
  equations, and Mary's $(d, d)$-inverse along $d$ (`IsInverseAlong`, `HasInverseAlong`,
  `inverseAlong`, `IsWeightedBCInverse.exists_isInverseAlong`).
- **Product `{1}`-inverse characterizations**: all five `List.TFAE` equivalences for
  $x = b (c a b)^{(1)} c$ when $(c a b)^{(1)} \in (c a b)\{1\}$.
- **Invertible $c a b$ existence theorems and matrix rank remark**: direct-sum hypotheses for
  $c a b \in \mathcal{R}^{-1}$ and $b (c a b)^{-1} c$ to be the right or left hybrid $(b, c)$
  inverse, plus the Ben-Israel–Greville matrix rank equivalences.
- **Generalized $(b, c)$-inverse equivalences**: complete `List.TFAE` characterizations
  (`isWeightedBCInverse_one_one_tfae`, `bcInverse_equality_or_tfae`) covering all parenthetical
  variants and both $\forall/\exists$ $(c a b)^{(1)}$ formulas, plus
  `hasWeightedBCInverse_one_one_ke_tfae`.

## Main declarations

- `isWeightedBCInverse_one_one_iff_isOuterRprinLprinInverse`,
  `isRightHybridBCInverse_one_one_iff_isOuterRprinRannInverse`,
  `isLeftHybridBCInverse_one_one_iff_isOuterLprinLannInverse`,
  `isAnnihilatorBCInverse_one_one_iff_isOuterRannLannInverse`.
- `weightedBCInverse_one_one_eq_outerRprinLprinInverse`,
  `rightHybridBCInverse_one_one_eq_outerRprinRannInverse`,
  `leftHybridBCInverse_one_one_eq_outerLprinLannInverse`,
  `annihilatorBCInverse_one_one_eq_outerRannLannInverse`.
- `IsInverseAlong`, `HasInverseAlong`, `inverseAlong`, `inverseAlong_eq_outerRprinLprinInverse`,
  `IsWeightedBCInverse.exists_isInverseAlong`,
  `IsWeightedBCInverse.isOuterRprinLprinInverse_sandwich`.
- `isInnerInverse_mul_innerInverse_mul_tfae`,
  `isOuterInverse_and_span_right_mul_innerInverse_mul_tfae`,
  `isOuterInverse_and_rightAnnihilator_mul_innerInverse_mul_tfae`,
  `isOuterInverse_and_span_left_mul_innerInverse_mul_tfae`,
  `isOuterInverse_and_leftAnnihilator_mul_innerInverse_mul_tfae`.
- `isUnit_and_isRightHybridBCInverse_of_isCompl`, `isUnit_and_isLeftHybridBCInverse_of_isCompl`,
  `matrix_rank_eq_card_iff_range_mulVecLin_eq_top`, `matrix_mul_ker_eq_bot_tfae`,
  `isWeightedBCInverse_one_one_tfae`, `bcInverse_equality_or_tfae`,
  `hasWeightedBCInverse_one_one_ke_tfae`.

## Source correspondence

- `main.tex` (`arXiv:2304.06149v4`, Section 7.3, `2482–2671`):
  definitions & weighted variants (`2484–2509`),  (`2513–2567`),
   & rank remark (`2569–2603`),
  (`2607–2618`),  & Ke et al. Prop. 2.7 (`2621–2671`).

## Formalization Notes

- In `main.tex:2490, 2506`, the left hybrid $(b, c)$-inverse and its weighted counterpart are
  printed with subscript $\mathrm{rprin}=\mathcal{R}b,\mathrm{rann}=\mathrm{lann}(c)$ instead of
  $\mathrm{lprin}=\mathcal{R}c,\mathrm{lann}=\mathrm{lann}(b)$ (as in `2616–2617` and `2626–2627`).
  Even over $\mathbb{Z}$, swapping $b, c$ fails
  (`exists_isLeftHybridBCInverse_not_hasOuterRprinRann_swap` for $a = 1, b = 2, c = 1$).
-/

public section

namespace Papers.arxiv_2304_06149

section CanonicalBridges

variable {R : Type*} [Ring R]

/-- Equivalence between `IsWeightedBCInverse a 1 1 b c x` and `IsOuterRprinLprinInverse`. -/
theorem isWeightedBCInverse_one_one_iff_isOuterRprinLprinInverse {a b c x : R} :
    IsWeightedBCInverse a 1 1 b c x ↔ IsOuterRprinLprinInverse a
      (Submodule.span Rᵐᵒᵖ ({b} : Set R)) (Submodule.span R ({c} : Set R)) x := by
  rw [isWeightedBCInverse_iff_mul_eq_and_span_eq, isOuterRprinLprinInverse_iff]
  simp only [mul_one, one_mul]
/-- Equivalence between Drazin's defining equations and `IsOuterRprinLprinInverse`. -/
theorem drazin_bcInverse_eqs_iff_isOuterRprinLprinInverse {a b c x : R} :
    ((∃ s : R, x = b * s * x) ∧ (∃ t : R, x = x * t * c) ∧ x * a * b = b ∧ c * a * x = c) ↔
      IsOuterRprinLprinInverse a (Submodule.span Rᵐᵒᵖ ({b} : Set R))
        (Submodule.span R ({c} : Set R)) x :=
  isWeightedBCInverse_one_one_iff.symm.trans
    isWeightedBCInverse_one_one_iff_isOuterRprinLprinInverse
/-- Existence bridge between `HasWeightedBCInverse a 1 1 b c` and `HasOuterRprinLprinInverse`. -/
theorem hasWeightedBCInverse_one_one_iff_hasOuterRprinLprinInverse {a b c : R} :
    HasWeightedBCInverse a 1 1 b c ↔ HasOuterRprinLprinInverse a
      (Submodule.span Rᵐᵒᵖ ({b} : Set R)) (Submodule.span R ({c} : Set R)) := by
  simp only [hasWeightedBCInverse_iff, hasOuterRprinLprinInverse_iff,
    isWeightedBCInverse_one_one_iff_isOuterRprinLprinInverse]
/-- Unconditional equality between `weightedBCInverse a 1 1 b c` and `outerRprinLprinInverse`. -/
theorem weightedBCInverse_one_one_eq_outerRprinLprinInverse (a b c : R) :
    weightedBCInverse a 1 1 b c = outerRprinLprinInverse a
      (Submodule.span Rᵐᵒᵖ ({b} : Set R)) (Submodule.span R ({c} : Set R)) := by
  by_cases h : HasWeightedBCInverse a 1 1 b c
  · exact (isWeightedBCInverse_one_one_iff_isOuterRprinLprinInverse.mp
      h.isWeightedBCInverse_weightedBCInverse).eq_outerRprinLprinInverse
  · rw [weightedBCInverse_eq_zero_of_not_hasWeightedBCInverse h,
      outerRprinLprinInverse_eq_zero_of_not
        (mt hasWeightedBCInverse_one_one_iff_hasOuterRprinLprinInverse.mpr h)]
/-- Guarded witness characterization of `IsWeightedBCInverse`. -/
theorem isWeightedBCInverse_iff_has_and_eq {a v w b c x : R} :
    IsWeightedBCInverse a v w b c x ↔
      HasWeightedBCInverse a v w b c ∧ x = weightedBCInverse a v w b c :=
  ⟨fun h ↦ ⟨h.hasWeightedBCInverse, h.eq_weightedBCInverse⟩,
    fun ⟨h, hx⟩ ↦ hx ▸ h.isWeightedBCInverse_weightedBCInverse⟩

/-- Equivalence between `IsRightHybridBCInverse a 1 1 b c x` and `IsOuterRprinRannInverse`. -/
theorem isRightHybridBCInverse_one_one_iff_isOuterRprinRannInverse {a b c x : R} :
    IsRightHybridBCInverse a 1 1 b c x ↔ IsOuterRprinRannInverse a
      (Submodule.span Rᵐᵒᵖ ({b} : Set R)) (Ring.elemRightAnnihilator c) x := by
  rw [isRightHybridBCInverse_one_one_iff, isOuterRprinRannInverse_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.symm⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.symm⟩⟩
/-- Existence bridge between `HasRightHybridBCInverse a 1 1 b c` and `HasOuterRprinRannInverse`. -/
theorem hasRightHybridBCInverse_one_one_iff_hasOuterRprinRannInverse {a b c : R} :
    HasRightHybridBCInverse a 1 1 b c ↔ HasOuterRprinRannInverse a
      (Submodule.span Rᵐᵒᵖ ({b} : Set R)) (Ring.elemRightAnnihilator c) := by
  simp only [hasRightHybridBCInverse_iff, hasOuterRprinRannInverse_iff,
    isRightHybridBCInverse_one_one_iff_isOuterRprinRannInverse]
/-- Unconditional equality between `rightHybridBCInverse a 1 1 b c` and `outerRprinRannInverse`. -/
theorem rightHybridBCInverse_one_one_eq_outerRprinRannInverse (a b c : R) :
    rightHybridBCInverse a 1 1 b c = outerRprinRannInverse a
      (Submodule.span Rᵐᵒᵖ ({b} : Set R)) (Ring.elemRightAnnihilator c) := by
  by_cases h : HasRightHybridBCInverse a 1 1 b c
  · exact (isRightHybridBCInverse_one_one_iff_isOuterRprinRannInverse.mp
      h.isRightHybridBCInverse_rightHybridBCInverse).eq_outerRprinRannInverse
  · rw [rightHybridBCInverse_eq_zero_of_not_hasRightHybridBCInverse h,
      outerRprinRannInverse_eq_zero_of_not
        (mt hasRightHybridBCInverse_one_one_iff_hasOuterRprinRannInverse.mpr h)]
/-- Guarded witness characterization of `IsRightHybridBCInverse`. -/
theorem isRightHybridBCInverse_iff_has_and_eq {a v w b c x : R} :
    IsRightHybridBCInverse a v w b c x ↔
      HasRightHybridBCInverse a v w b c ∧ x = rightHybridBCInverse a v w b c :=
  ⟨fun h ↦ ⟨h.hasRightHybridBCInverse, h.eq_rightHybridBCInverse⟩,
    fun ⟨h, hx⟩ ↦ hx ▸ h.isRightHybridBCInverse_rightHybridBCInverse⟩

/-- Equivalence between `IsLeftHybridBCInverse a 1 1 b c x` and `IsOuterLprinLannInverse`. -/
theorem isLeftHybridBCInverse_one_one_iff_isOuterLprinLannInverse {a b c x : R} :
    IsLeftHybridBCInverse a 1 1 b c x ↔ IsOuterLprinLannInverse a
      (Submodule.span R ({c} : Set R)) (Ring.elemLeftAnnihilator b) x := by
  rw [isLeftHybridBCInverse_one_one_iff, isOuterLprinLannInverse_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2.symm⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3.symm, h2⟩⟩
/-- Existence bridge between `HasLeftHybridBCInverse a 1 1 b c` and `HasOuterLprinLannInverse`. -/
theorem hasLeftHybridBCInverse_one_one_iff_hasOuterLprinLannInverse {a b c : R} :
    HasLeftHybridBCInverse a 1 1 b c ↔ HasOuterLprinLannInverse a
      (Submodule.span R ({c} : Set R)) (Ring.elemLeftAnnihilator b) := by
  simp only [hasLeftHybridBCInverse_iff, hasOuterLprinLannInverse_iff,
    isLeftHybridBCInverse_one_one_iff_isOuterLprinLannInverse]
/-- Unconditional equality between `leftHybridBCInverse a 1 1 b c` and `outerLprinLannInverse`. -/
theorem leftHybridBCInverse_one_one_eq_outerLprinLannInverse (a b c : R) :
    leftHybridBCInverse a 1 1 b c = outerLprinLannInverse a
      (Submodule.span R ({c} : Set R)) (Ring.elemLeftAnnihilator b) := by
  by_cases h : HasLeftHybridBCInverse a 1 1 b c
  · exact (isLeftHybridBCInverse_one_one_iff_isOuterLprinLannInverse.mp
      h.isLeftHybridBCInverse_leftHybridBCInverse).eq_outerLprinLannInverse
  · rw [leftHybridBCInverse_eq_zero_of_not_hasLeftHybridBCInverse h,
      outerLprinLannInverse_eq_zero_of_not
        (mt hasLeftHybridBCInverse_one_one_iff_hasOuterLprinLannInverse.mpr h)]
/-- Guarded witness characterization of `IsLeftHybridBCInverse`. -/
theorem isLeftHybridBCInverse_iff_has_and_eq {a v w b c x : R} :
    IsLeftHybridBCInverse a v w b c x ↔
      HasLeftHybridBCInverse a v w b c ∧ x = leftHybridBCInverse a v w b c :=
  ⟨fun h ↦ ⟨h.hasLeftHybridBCInverse, h.eq_leftHybridBCInverse⟩,
    fun ⟨h, hx⟩ ↦ hx ▸ h.isLeftHybridBCInverse_leftHybridBCInverse⟩

/-- Equivalence between `IsAnnihilatorBCInverse a 1 1 b c x` and `IsOuterRannLannInverse`. -/
theorem isAnnihilatorBCInverse_one_one_iff_isOuterRannLannInverse {a b c x : R} :
    IsAnnihilatorBCInverse a 1 1 b c x ↔ IsOuterRannLannInverse a
      (Ring.elemRightAnnihilator c) (Ring.elemLeftAnnihilator b) x := by
  rw [isAnnihilatorBCInverse_one_one_iff, isOuterRannLannInverse_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3.symm, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2.symm⟩⟩
/-- Existence bridge between `HasAnnihilatorBCInverse a 1 1 b c` and `HasOuterRannLannInverse`. -/
theorem hasAnnihilatorBCInverse_one_one_iff_hasOuterRannLannInverse {a b c : R} :
    HasAnnihilatorBCInverse a 1 1 b c ↔ HasOuterRannLannInverse a
      (Ring.elemRightAnnihilator c) (Ring.elemLeftAnnihilator b) := by
  simp only [hasAnnihilatorBCInverse_iff, hasOuterRannLannInverse_iff,
    isAnnihilatorBCInverse_one_one_iff_isOuterRannLannInverse]
/-- Unconditional equality between `annihilatorBCInverse a 1 1 b c` and `outerRannLannInverse`. -/
theorem annihilatorBCInverse_one_one_eq_outerRannLannInverse (a b c : R) :
    annihilatorBCInverse a 1 1 b c = outerRannLannInverse a
      (Ring.elemRightAnnihilator c) (Ring.elemLeftAnnihilator b) := by
  by_cases h : HasAnnihilatorBCInverse a 1 1 b c
  · exact (isAnnihilatorBCInverse_one_one_iff_isOuterRannLannInverse.mp
      h.isAnnihilatorBCInverse_annihilatorBCInverse).eq_outerRannLannInverse
  · rw [annihilatorBCInverse_eq_zero_of_not_hasAnnihilatorBCInverse h,
      outerRannLannInverse_eq_zero_of_not
        (mt hasAnnihilatorBCInverse_one_one_iff_hasOuterRannLannInverse.mpr h)]
/-- Guarded witness characterization of `IsAnnihilatorBCInverse`. -/
theorem isAnnihilatorBCInverse_iff_has_and_eq {a v w b c x : R} :
    IsAnnihilatorBCInverse a v w b c x ↔
      HasAnnihilatorBCInverse a v w b c ∧ x = annihilatorBCInverse a v w b c :=
  ⟨fun h ↦ ⟨h.hasAnnihilatorBCInverse, h.eq_annihilatorBCInverse⟩,
    fun ⟨h, hx⟩ ↦ hx ▸ h.isAnnihilatorBCInverse_annihilatorBCInverse⟩

/-- Mary's inverse of `a` along `d`, defined as the $(d, d)$-inverse of `a`. -/
def IsInverseAlong (a d x : R) : Prop := IsWeightedBCInverse a 1 1 d d x
/-- Definitional unfolding of `IsInverseAlong`. -/
theorem isInverseAlong_def (a d x : R) :
    IsInverseAlong a d x = IsWeightedBCInverse a 1 1 d d x := (rfl)
/-- Unfolding equivalence for `IsInverseAlong` via principal ideals. -/
@[simp, grind =]
theorem isInverseAlong_iff {a d x : R} :
    IsInverseAlong a d x ↔ x * a * x = x ∧
      Submodule.span Rᵐᵒᵖ ({x} : Set R) = Submodule.span Rᵐᵒᵖ ({d} : Set R) ∧
      Submodule.span R ({x} : Set R) = Submodule.span R ({d} : Set R) := by
  rw [isInverseAlong_def, isWeightedBCInverse_one_one_iff_isOuterRprinLprinInverse,
    isOuterRprinLprinInverse_iff]
/-- Equivalence between `IsInverseAlong a d x` and `IsOuterRprinLprinInverse a (dR) (Rd) x`. -/
theorem isInverseAlong_iff_isOuterRprinLprinInverse {a d x : R} :
    IsInverseAlong a d x ↔ IsOuterRprinLprinInverse a
      (Submodule.span Rᵐᵒᵖ ({d} : Set R)) (Submodule.span R ({d} : Set R)) x := by
  rw [isInverseAlong_def, isWeightedBCInverse_one_one_iff_isOuterRprinLprinInverse]

/-- Existence predicate for Mary's inverse of `a` along `d`. -/
def HasInverseAlong (a d : R) : Prop := HasWeightedBCInverse a 1 1 d d
/-- Definitional unfolding of `HasInverseAlong`. -/
theorem hasInverseAlong_def (a d : R) :
    HasInverseAlong a d = HasWeightedBCInverse a 1 1 d d := (rfl)
/-- Unfolding equivalence for `HasInverseAlong`. -/
@[simp, grind =]
theorem hasInverseAlong_iff {a d : R} :
    HasInverseAlong a d ↔ ∃ x : R, IsInverseAlong a d x := by
  rw [hasInverseAlong_def, hasWeightedBCInverse_iff]
  exact exists_congr fun _ ↦ (Iff.of_eq (isInverseAlong_def ..)).symm

/-- Chosen inverse of `a` along `d`, defaulting to `0` when none exists. -/
noncomputable def inverseAlong (a d : R) : R := weightedBCInverse a 1 1 d d
/-- Definitional unfolding of `inverseAlong`. -/
theorem inverseAlong_def (a d : R) : inverseAlong a d = weightedBCInverse a 1 1 d d := (rfl)
/-- Unconditional equality between `inverseAlong a d` and `outerRprinLprinInverse a (dR) (Rd)`. -/
theorem inverseAlong_eq_outerRprinLprinInverse (a d : R) :
    inverseAlong a d = outerRprinLprinInverse a
      (Submodule.span Rᵐᵒᵖ ({d} : Set R)) (Submodule.span R ({d} : Set R)) := by
  rw [inverseAlong_def, weightedBCInverse_one_one_eq_outerRprinLprinInverse]
/-- Every outer inverse `x` of `a` is the inverse of `a` along `x` itself. -/
theorem IsOuterInverse.isInverseAlong_self {a x : R} (hx : IsOuterInverse a x) :
    IsInverseAlong a x x := isInverseAlong_iff.mpr ⟨hx.eq, rfl, rfl⟩
/-- Mary's converse: every $(b, c)$-inverse `x` of `a` is an inverse of `a` along some `d`. -/
theorem IsWeightedBCInverse.exists_isInverseAlong {a b c x : R}
    (hx : IsWeightedBCInverse a 1 1 b c x) : ∃ d : R, IsInverseAlong a d x :=
  ⟨x, (isWeightedBCInverse_one_one_iff_isOuterRprinLprinInverse.mp hx).isOuterInverse
    |>.isInverseAlong_self⟩

/-- Equivalence for $(v a w)^{(2)}_{\mathrm{rprin}=b\mathcal{R},\mathrm{lprin}=\mathcal{R}c}$. -/
theorem isOuterRprinLprinInverse_mul_weights_iff {a v w b c x : R} :
    IsOuterRprinLprinInverse (v * a * w) (Submodule.span Rᵐᵒᵖ ({b} : Set R))
      (Submodule.span R ({c} : Set R)) x ↔ IsWeightedBCInverse (v * a * w) 1 1 b c x :=
  isWeightedBCInverse_one_one_iff_isOuterRprinLprinInverse.symm
/-- Equivalence for $(v a w)^{(2)}_{\mathrm{rprin}=b\mathcal{R},\mathrm{rann}=\mathrm{rann}(c)}$. -/
theorem isOuterRprinRannInverse_mul_weights_iff {a v w b c x : R} :
    IsOuterRprinRannInverse (v * a * w) (Submodule.span Rᵐᵒᵖ ({b} : Set R))
      (Ring.elemRightAnnihilator c) x ↔ IsRightHybridBCInverse (v * a * w) 1 1 b c x :=
  isRightHybridBCInverse_one_one_iff_isOuterRprinRannInverse.symm
/-- Equivalence for $(v a w)^{(2)}_{\mathrm{lprin}=\mathcal{R}c,\mathrm{lann}=\mathrm{lann}(b)}$. -/
theorem isOuterLprinLannInverse_mul_weights_iff {a v w b c x : R} :
    IsOuterLprinLannInverse (v * a * w) (Submodule.span R ({c} : Set R))
      (Ring.elemLeftAnnihilator b) x ↔ IsLeftHybridBCInverse (v * a * w) 1 1 b c x :=
  isLeftHybridBCInverse_one_one_iff_isOuterLprinLannInverse.symm
/-- Equivalence for $(v a w)^{(2)}$ with prescribed annihilators $\mathrm{lann}(b)$,
$\mathrm{rann}(c)$. -/
theorem isOuterRannLannInverse_mul_weights_iff {a v w b c x : R} :
    IsOuterRannLannInverse (v * a * w) (Ring.elemRightAnnihilator c)
      (Ring.elemLeftAnnihilator b) x ↔ IsAnnihilatorBCInverse (v * a * w) 1 1 b c x :=
  isAnnihilatorBCInverse_one_one_iff_isOuterRannLannInverse.symm

/-- Sandwich bridge from Drazin's `IsWeightedBCInverse a v w b c y` to `w * y * v`. -/
theorem IsWeightedBCInverse.isOuterRprinLprinInverse_sandwich {a v w b c y : R}
    (h : IsWeightedBCInverse a v w b c y) :
    IsOuterRprinLprinInverse a (Submodule.span Rᵐᵒᵖ ({w * b} : Set R))
      (Submodule.span R ({c * v} : Set R)) (w * y * v) := by
  obtain ⟨hy, hr, hl⟩ := isWeightedBCInverse_iff_mul_eq_and_span_eq.mp h
  refine isOuterRprinLprinInverse_iff.mpr ⟨?_, ?_, ?_⟩
  · calc (w * y * v) * a * (w * y * v) = w * (y * v * a * w * y) * v := by simp only [mul_assoc]
      _ = w * y * v := by rw [hy]
  · rw [mul_assoc w y v, ← leftMulRightIdeal_span_singleton, hr, leftMulRightIdeal_span_singleton]
  · rw [← rightMulLeftIdeal_span_singleton, hl, rightMulLeftIdeal_span_singleton]

/-- Counterexample on $\mathbb{Z}$ for the swapped subscript notation on left hybrid inverses. -/
theorem exists_isLeftHybridBCInverse_not_hasOuterRprinRann_swap :
    ∃ a b c x : ℤ, IsLeftHybridBCInverse a 1 1 b c x ∧
      IsOuterLprinLannInverse a (Submodule.span ℤ ({c} : Set ℤ))
        (Ring.elemLeftAnnihilator b) x ∧
      ¬ HasOuterRprinRannInverse a (Submodule.span ℤᵐᵒᵖ ({b} : Set ℤ))
        (Ring.elemRightAnnihilator c) :=
  ⟨1, 2, 1, 1, isLeftHybridBCInverse_int_two_one,
    isLeftHybridBCInverse_one_one_iff_isOuterLprinLannInverse.mp isLeftHybridBCInverse_int_two_one,
    mt hasRightHybridBCInverse_one_one_iff_hasOuterRprinRannInverse.mpr
      not_hasRightHybridBCInverse_int_two_one⟩

end CanonicalBridges

/-! ### Product `{1}`-inverse characterizations (`T 12 inverse b cab1 c`) -/

section ProductInnerInverse

variable {R : Type*} [Ring R]

/-- Characterizations of $b (c a b)^{(1)} c \in a\{1\}$ for $(c a b)^{(1)} \in (c a b)\{1\}$. -/
theorem isInnerInverse_mul_innerInverse_mul_tfae {a b c cab1 : R}
    (hcab1 : IsInnerInverse (c * a * b) cab1) :
    List.TFAE
      [IsInnerInverse a (b * cab1 * c),
       Submodule.span Rᵐᵒᵖ ({a * b} : Set R) = Submodule.span Rᵐᵒᵖ ({a} : Set R) ∧
         Ring.elemRightAnnihilator (c * a * b) = Ring.elemRightAnnihilator (a * b),
       Submodule.span Rᵐᵒᵖ ({a * b} : Set R) = Submodule.span Rᵐᵒᵖ ({a} : Set R) ∧
         Submodule.span R ({c * a * b} : Set R) = Submodule.span R ({a * b} : Set R)] := by
  have hcab1' : IsInnerInverse (c * (a * b)) cab1 := by simpa only [mul_assoc] using hcab1
  have hL := mul_innerInverse_mul_eq_iff_rightAnnihilator hcab1'
  tfae_have 2 ↔ 3 := and_congr_right' (by simpa only [mul_assoc] using hL.out 2 3 rfl rfl)
  tfae_have 1 → 2 := fun hx ↦ by
    have hax : a * (b * cab1 * c) * a = a := isInnerInverse_iff.mp hx
    have hspan : Submodule.span Rᵐᵒᵖ ({a * b} : Set R) = Submodule.span Rᵐᵒᵖ ({a} : Set R) :=
      le_antisymm (span_singleton_mul_right_le a b)
        (span_singleton_right_le_iff.mpr ⟨cab1 * c * a, hax.symm.trans (by simp [mul_assoc])⟩)
    have hab_eq : (a * b) * cab1 * c * (a * b) = a * b :=
      (by simp only [mul_assoc] : (a * b) * cab1 * c * (a * b) = (a * (b * cab1 * c) * a) * b) ▸
        congrArg (· * b) hax
    exact ⟨hspan, by simpa only [mul_assoc] using (hL.out 1 2 rfl rfl).mp hab_eq⟩
  tfae_have 2 → 1 := fun ⟨hspan, hann⟩ ↦ by
    have hab_eq : (a * b) * cab1 * c * (a * b) = a * b :=
      (hL.out 2 1 rfl rfl).mp (by simpa only [mul_assoc] using hann)
    obtain ⟨r, hr⟩ := span_singleton_right_le_iff.mp hspan.ge
    refine isInnerInverse_iff.mpr ?_
    calc a * (b * cab1 * c) * a = a * (b * cab1 * c) * (a * b * r) := by conv_lhs => rhs; rw [hr]
      _ = ((a * b) * cab1 * c * (a * b)) * r := by simp only [mul_assoc]
      _ = a := by rw [hab_eq, ← hr]
  tfae_finish

/-- Characterizations of $x = b (c a b)^{(1)} c \in a\{2\}$ with $x \mathcal{R} = b \mathcal{R}$. -/
theorem isOuterInverse_and_span_right_mul_innerInverse_mul_tfae {a b c cab1 : R}
    (hcab1 : IsInnerInverse (c * a * b) cab1) :
    List.TFAE
      [IsOuterInverse a (b * cab1 * c) ∧
         Submodule.span Rᵐᵒᵖ ({b * cab1 * c} : Set R) = Submodule.span Rᵐᵒᵖ ({b} : Set R),
       Ring.elemRightAnnihilator (c * a * b) = Ring.elemRightAnnihilator b,
       Submodule.span R ({c * a * b} : Set R) = Submodule.span R ({b} : Set R)] := by
  have hL := mul_innerInverse_mul_eq_iff_rightAnnihilator (a := c * a) (b := b) hcab1
  tfae_have 2 ↔ 3 := hL.out 2 3 rfl rfl
  tfae_have 1 → 2 := fun ⟨hx, hspan⟩ ↦ by
    obtain ⟨r, hr⟩ := span_singleton_right_le_iff.mp hspan.ge
    refine (hL.out 1 2 rfl rfl).mp ?_
    calc b * cab1 * (c * a) * b = ((b * cab1 * c) * a * (b * cab1 * c)) * r := by
            conv_lhs => rhs; rw [hr]
            simp only [mul_assoc]
      _ = b := by rw [hx.eq, ← hr]
  tfae_have 2 → 1 := fun hann ↦ by
    have hbx : (b * cab1 * c) * a * b = b := by
      simpa only [mul_assoc] using (hL.out 2 1 rfl rfl).mp hann
    refine ⟨isOuterInverse_iff.mpr ?_, le_antisymm
      (span_singleton_right_le_iff.mpr ⟨cab1 * c, mul_assoc b cab1 c⟩)
      (span_singleton_right_le_iff.mpr ⟨a * b, by rw [← mul_assoc, hbx]⟩)⟩
    calc (b * cab1 * c) * a * (b * cab1 * c)
        = ((b * cab1 * c) * a * b) * cab1 * c := by simp only [mul_assoc]
      _ = b * cab1 * c := by rw [hbx]
  tfae_finish

/-- Characterizations of $x = b (c a b)^{(1)} c \in a\{2\}$ with
$\mathrm{rann}(x) = \mathrm{rann}(c)$. -/
theorem isOuterInverse_and_rightAnnihilator_mul_innerInverse_mul_tfae {a b c cab1 : R}
    (hcab1 : IsInnerInverse (c * a * b) cab1) :
    List.TFAE
      [IsOuterInverse a (b * cab1 * c) ∧
         Ring.elemRightAnnihilator (b * cab1 * c) = Ring.elemRightAnnihilator c,
       Submodule.span Rᵐᵒᵖ ({c * a * b} : Set R) = Submodule.span Rᵐᵒᵖ ({c} : Set R),
       Ring.elemLeftAnnihilator (c * a * b) = Ring.elemLeftAnnihilator c] := by
  have hcab1' : IsInnerInverse (c * (a * b)) cab1 := by simpa only [mul_assoc] using hcab1
  have hL := mul_innerInverse_mul_eq_iff_span_right hcab1'
  tfae_have 2 ↔ 3 := by simpa only [mul_assoc] using hL.out 2 3 rfl rfl
  tfae_have 1 → 2 := fun ⟨hx, hann⟩ ↦ by
    let x := b * cab1 * c
    have h1ax : 1 - a * x ∈ Ring.elemRightAnnihilator c := by
      rw [← hann, ← hx.ideal_annihilator_eqs.1, Ring.mem_rightAnnihilator_iff, mul_sub, mul_one,
        mul_assoc a x (a * x), ← mul_assoc x a x, hx.eq, sub_self]
    have h0 := Ring.mem_rightAnnihilator_iff.mp h1ax
    rw [mul_sub, mul_one, sub_eq_zero] at h0
    exact by simpa only [mul_assoc] using
      (hL.out 1 2 rfl rfl).mp (by simpa only [x, mul_assoc] using h0.symm)
  tfae_have 2 → 1 := fun hspan ↦ by
    have hc_eq : c * a * (b * cab1 * c) = c := by
      simpa only [mul_assoc] using
        (hL.out 2 1 rfl rfl).mp (by simpa only [mul_assoc] using hspan)
    refine ⟨isOuterInverse_iff.mpr ?_, le_antisymm (fun r hr ↦ ?_) (fun r hr ↦ ?_)⟩
    · calc (b * cab1 * c) * a * (b * cab1 * c)
          = b * cab1 * (c * a * (b * cab1 * c)) := by simp only [mul_assoc]
        _ = b * cab1 * c := by rw [hc_eq]
    · rw [Ring.mem_rightAnnihilator_iff] at hr ⊢
      calc c * r = c * a * ((b * cab1 * c) * r) := by
              conv_lhs => lhs; rw [← hc_eq]
              simp only [mul_assoc]
        _ = 0 := by rw [hr, mul_zero]
    · rw [Ring.mem_rightAnnihilator_iff] at hr ⊢; rw [mul_assoc (b * cab1) c r, hr, mul_zero]
  tfae_finish

/-- Characterizations of $x = b (c a b)^{(1)} c \in a\{2\}$ with $\mathcal{R} x = \mathcal{R} c$. -/
theorem isOuterInverse_and_span_left_mul_innerInverse_mul_tfae {a b c cab1 : R}
    (hcab1 : IsInnerInverse (c * a * b) cab1) :
    List.TFAE
      [IsOuterInverse a (b * cab1 * c) ∧
         Submodule.span R ({b * cab1 * c} : Set R) = Submodule.span R ({c} : Set R),
       Ring.elemLeftAnnihilator (c * a * b) = Ring.elemLeftAnnihilator c,
       Submodule.span Rᵐᵒᵖ ({c * a * b} : Set R) = Submodule.span Rᵐᵒᵖ ({c} : Set R)] := by
  have hcab1' : IsInnerInverse (c * (a * b)) cab1 := by simpa only [mul_assoc] using hcab1
  have hL := mul_innerInverse_mul_eq_iff_span_right hcab1'
  tfae_have 3 ↔ 2 := by simpa only [mul_assoc] using hL.out 2 3 rfl rfl
  tfae_have 1 → 3 := fun ⟨hx, hspan⟩ ↦ by
    obtain ⟨r, hr⟩ := span_singleton_left_le_iff.mp hspan.ge
    have hc_eq : c * (a * b) * cab1 * c = c := by
      calc c * (a * b) * cab1 * c = r * ((b * cab1 * c) * a * (b * cab1 * c)) := by
              conv_lhs => lhs; lhs; lhs; rw [hr]
              simp only [mul_assoc]
        _ = c := by rw [hx.eq, ← hr]
    exact by simpa only [mul_assoc] using (hL.out 1 2 rfl rfl).mp hc_eq
  tfae_have 3 → 1 := fun hspan ↦ by
    have hc_eq : c * a * (b * cab1 * c) = c := by
      simpa only [mul_assoc] using
        (hL.out 2 1 rfl rfl).mp (by simpa only [mul_assoc] using hspan)
    refine ⟨isOuterInverse_iff.mpr ?_, le_antisymm
      (span_singleton_left_le_iff.mpr ⟨b * cab1, rfl⟩)
      (span_singleton_left_le_iff.mpr ⟨c * a, hc_eq.symm⟩)⟩
    calc (b * cab1 * c) * a * (b * cab1 * c)
        = b * cab1 * (c * a * (b * cab1 * c)) := by simp only [mul_assoc]
      _ = b * cab1 * c := by rw [hc_eq]
  tfae_finish

/-- Characterizations of $x = b (c a b)^{(1)} c \in a\{2\}$ with
$\mathrm{lann}(x) = \mathrm{lann}(b)$. -/
theorem isOuterInverse_and_leftAnnihilator_mul_innerInverse_mul_tfae {a b c cab1 : R}
    (hcab1 : IsInnerInverse (c * a * b) cab1) :
    List.TFAE
      [IsOuterInverse a (b * cab1 * c) ∧
         Ring.elemLeftAnnihilator (b * cab1 * c) = Ring.elemLeftAnnihilator b,
       Submodule.span R ({c * a * b} : Set R) = Submodule.span R ({b} : Set R),
       Ring.elemRightAnnihilator (c * a * b) = Ring.elemRightAnnihilator b] := by
  have hL := mul_innerInverse_mul_eq_iff_rightAnnihilator (a := c * a) (b := b) hcab1
  tfae_have 3 ↔ 2 := hL.out 2 3 rfl rfl
  tfae_have 1 → 3 := fun ⟨hx, hann⟩ ↦ by
    have h1xa : 1 - (b * cab1 * c) * a ∈ Ring.elemLeftAnnihilator b := by
      rw [← hann, ← hx.ideal_annihilator_eqs.2.2.2, Ring.mem_leftAnnihilator_iff, sub_mul,
        one_mul, ← mul_assoc ((b * cab1 * c) * a), hx.eq, sub_self]
    have h0 := Ring.mem_leftAnnihilator_iff.mp h1xa
    rw [sub_mul, one_mul, sub_eq_zero] at h0
    exact (hL.out 1 2 rfl rfl).mp (by simpa only [mul_assoc] using h0.symm)
  tfae_have 3 → 1 := fun hann ↦ by
    have hbx : (b * cab1 * c) * a * b = b := by
      simpa only [mul_assoc] using (hL.out 2 1 rfl rfl).mp hann
    refine ⟨isOuterInverse_iff.mpr ?_, le_antisymm (fun r hr ↦ ?_) (fun r hr ↦ ?_)⟩
    · calc (b * cab1 * c) * a * (b * cab1 * c)
          = ((b * cab1 * c) * a * b) * cab1 * c := by simp only [mul_assoc]
        _ = b * cab1 * c := by rw [hbx]
    · rw [Ring.mem_leftAnnihilator_iff] at hr ⊢
      calc r * b = (r * (b * cab1 * c)) * (a * b) := by
              conv_lhs => rhs; rw [← hbx]
              simp only [mul_assoc]
        _ = 0 := by rw [hr, zero_mul]
    · rw [Ring.mem_leftAnnihilator_iff] at hr ⊢
      calc r * (b * cab1 * c) = (r * b) * (cab1 * c) := by simp only [mul_assoc]
        _ = 0 := by rw [hr, zero_mul]
  tfae_finish

end ProductInnerInverse

/-! ### Invertible `c * a * b` hybrid existence theorems and matrix rank remark -/

section HybridUnitExistence

variable {R : Type*} [Ring R]

private lemma span_right_mul_eq_top_and_rann_bot {x y : R}
    (hy : Ring.elemRightAnnihilator y = ⊥) (hx : Submodule.span Rᵐᵒᵖ ({x} : Set R) = ⊤)
    (hcompl : IsCompl (Submodule.span Rᵐᵒᵖ ({y} : Set R)) (Ring.elemRightAnnihilator x)) :
    Submodule.span Rᵐᵒᵖ ({x * y} : Set R) = ⊤ ∧ Ring.elemRightAnnihilator (x * y) = ⊥ := by
  refine ⟨eq_top_iff.mpr fun r _ ↦ ?_, eq_bot_iff.mpr fun r hr ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := mem_span_singleton_right_iff.mp (hx ▸ Submodule.mem_top : r ∈ _)
    obtain ⟨u, hu, t, ht, rfl⟩ := Submodule.mem_sup.mp
      (codisjoint_iff_le_sup.mp hcompl.codisjoint (Submodule.mem_top : s ∈ _))
    obtain ⟨q, rfl⟩ := mem_span_singleton_right_iff.mp hu
    exact mem_span_singleton_right_iff.mpr
      ⟨q, by rw [mul_add, Ring.mem_rightAnnihilator_iff.mp ht, add_zero, mul_assoc]⟩
  · have hyr : y * r = 0 := Submodule.disjoint_def.mp hcompl.disjoint (y * r)
      (mul_right_mem_span_singleton_right y r)
      (Ring.mem_rightAnnihilator_iff.mpr <| by
        simpa only [mul_assoc] using Ring.mem_rightAnnihilator_iff.mp hr)
    exact hy ▸ Ring.mem_rightAnnihilator_iff.mpr hyr

private lemma span_left_mul_eq_top_and_lann_bot {x y : R}
    (hx : Ring.elemLeftAnnihilator x = ⊥) (hy : Submodule.span R ({y} : Set R) = ⊤)
    (hcompl : IsCompl (Submodule.span R ({x} : Set R)) (Ring.elemLeftAnnihilator y)) :
    Submodule.span R ({x * y} : Set R) = ⊤ ∧ Ring.elemLeftAnnihilator (x * y) = ⊥ := by
  refine ⟨eq_top_iff.mpr fun r _ ↦ ?_, eq_bot_iff.mpr fun r hr ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := mem_span_singleton_left_iff.mp (hy ▸ Submodule.mem_top : r ∈ _)
    obtain ⟨u, hu, t, ht, rfl⟩ := Submodule.mem_sup.mp
      (codisjoint_iff_le_sup.mp hcompl.codisjoint (Submodule.mem_top : s ∈ _))
    obtain ⟨q, rfl⟩ := mem_span_singleton_left_iff.mp hu
    exact mem_span_singleton_left_iff.mpr
      ⟨q, by rw [add_mul, Ring.mem_leftAnnihilator_iff.mp ht, add_zero, mul_assoc]⟩
  · have hrx : r * x = 0 := Submodule.disjoint_def.mp hcompl.disjoint (r * x)
      (mul_left_mem_span_singleton_left r x)
      (Ring.mem_leftAnnihilator_iff.mpr <| by
        simpa only [mul_assoc] using Ring.mem_leftAnnihilator_iff.mp hr)
    exact hx ▸ Ring.mem_leftAnnihilator_iff.mpr hrx

/-- Direct-sum sufficient conditions ensuring $c a b \in \mathcal{R}^{-1}$ and
$b (c a b)^{-1} c = a^{(2)}_{\mathrm{rprin}=b\mathcal{R},\mathrm{rann}=\mathrm{rann}(c)}$. -/
theorem isUnit_and_isRightHybridBCInverse_of_isCompl {a b c : R}
    (h : (Ring.elemRightAnnihilator (a * b) = ⊥ ∧ Submodule.span Rᵐᵒᵖ ({c} : Set R) = ⊤ ∧
          IsCompl (Submodule.span Rᵐᵒᵖ ({a * b} : Set R)) (Ring.elemRightAnnihilator c)) ∨
        (Ring.elemRightAnnihilator b = ⊥ ∧ Submodule.span Rᵐᵒᵖ ({c * a} : Set R) = ⊤ ∧
          IsCompl (Submodule.span Rᵐᵒᵖ ({b} : Set R))
            (preimageMulLeftRightIdeal a (Ring.elemRightAnnihilator c)))) :
    ∃ hu : IsUnit (c * a * b),
      IsRightHybridBCInverse a 1 1 b c (b * ↑hu.unit⁻¹ * c) ∧
        IsOuterRprinRannInverse a (Submodule.span Rᵐᵒᵖ ({b} : Set R))
          (Ring.elemRightAnnihilator c) (b * ↑hu.unit⁻¹ * c) ∧
        b * ↑hu.unit⁻¹ * c = rightHybridBCInverse a 1 1 b c ∧
        b * ↑hu.unit⁻¹ * c = outerRprinRannInverse a
          (Submodule.span Rᵐᵒᵖ ({b} : Set R)) (Ring.elemRightAnnihilator c) := by
  have hmain : Submodule.span Rᵐᵒᵖ ({c * a * b} : Set R) = ⊤ ∧
      Ring.elemRightAnnihilator (c * a * b) = ⊥ ∧
      Submodule.span Rᵐᵒᵖ ({c} : Set R) = ⊤ ∧ Ring.elemRightAnnihilator b = ⊥ := by
    rcases h with ⟨hab, hc, hcompl⟩ | ⟨hb, hca, hcompl⟩
    · obtain ⟨ht, hb'⟩ := span_right_mul_eq_top_and_rann_bot hab hc hcompl
      exact ⟨by simpa only [mul_assoc] using ht, by simpa only [mul_assoc] using hb', hc,
        eq_bot_iff.mpr ((Ring.rightAnnihilator_le_mul_left a b).trans hab.le)⟩
    · rw [preimageMulLeftRightIdeal_elemRightAnnihilator] at hcompl
      obtain ⟨ht, hb'⟩ := span_right_mul_eq_top_and_rann_bot hb hca hcompl
      exact ⟨ht, hb', eq_top_iff.mpr (hca.symm.le.trans (span_singleton_mul_right_le c a)), hb⟩
  obtain ⟨hcab_top, hcab_bot, hc_top, hb_bot⟩ := hmain
  have hu := ((isUnit_tfae (c * a * b)).out 2 1 rfl rfl).mp ⟨hcab_top, hcab_bot⟩
  have hcab1 : IsInnerInverse (c * a * b) (↑hu.unit⁻¹ : R) := hu.isInnerInverse_unit_inv
  have h2 := ((isOuterInverse_and_span_right_mul_innerInverse_mul_tfae hcab1).out 2 1 rfl rfl).mp
    (hcab_bot.trans hb_bot.symm)
  have h3 := ((isOuterInverse_and_rightAnnihilator_mul_innerInverse_mul_tfae hcab1).out
    2 1 rfl rfl).mp (hcab_top.trans hc_top.symm)
  have hout := isOuterRprinRannInverse_iff.mpr ⟨h2.1.eq, h2.2, h3.2⟩
  have hrhyb := isRightHybridBCInverse_one_one_iff_isOuterRprinRannInverse.mpr hout
  exact ⟨hu, hrhyb, hout, hrhyb.eq_rightHybridBCInverse, hout.eq_outerRprinRannInverse⟩

/-- Direct-sum sufficient conditions ensuring $c a b \in \mathcal{R}^{-1}$ and
$b (c a b)^{-1} c = a^{(2)}_{\mathrm{lprin}=\mathcal{R}c,\mathrm{lann}=\mathrm{lann}(b)}$. -/
theorem isUnit_and_isLeftHybridBCInverse_of_isCompl {a b c : R}
    (h : (Ring.elemLeftAnnihilator (c * a) = ⊥ ∧ Submodule.span R ({b} : Set R) = ⊤ ∧
          IsCompl (Submodule.span R ({c * a} : Set R)) (Ring.elemLeftAnnihilator b)) ∨
        (Ring.elemLeftAnnihilator c = ⊥ ∧ Submodule.span R ({a * b} : Set R) = ⊤ ∧
          IsCompl (Submodule.span R ({c} : Set R))
            (preimageMulRightLeftIdeal a (Ring.elemLeftAnnihilator b)))) :
    ∃ hu : IsUnit (c * a * b),
      IsLeftHybridBCInverse a 1 1 b c (b * ↑hu.unit⁻¹ * c) ∧
        IsOuterLprinLannInverse a (Submodule.span R ({c} : Set R))
          (Ring.elemLeftAnnihilator b) (b * ↑hu.unit⁻¹ * c) ∧
        b * ↑hu.unit⁻¹ * c = leftHybridBCInverse a 1 1 b c ∧
        b * ↑hu.unit⁻¹ * c = outerLprinLannInverse a
          (Submodule.span R ({c} : Set R)) (Ring.elemLeftAnnihilator b) := by
  have hmain : Submodule.span R ({c * a * b} : Set R) = ⊤ ∧
      Ring.elemLeftAnnihilator (c * a * b) = ⊥ ∧
      Submodule.span R ({b} : Set R) = ⊤ ∧ Ring.elemLeftAnnihilator c = ⊥ := by
    rcases h with ⟨hca, hb, hcompl⟩ | ⟨hc, hab, hcompl⟩
    · obtain ⟨ht, hb'⟩ := span_left_mul_eq_top_and_lann_bot hca hb hcompl
      exact ⟨ht, hb', hb, eq_bot_iff.mpr ((Ring.leftAnnihilator_le_mul_right c a).trans hca.le)⟩
    · rw [preimageMulRightLeftIdeal_elemLeftAnnihilator] at hcompl
      obtain ⟨ht, hb'⟩ := span_left_mul_eq_top_and_lann_bot hc hab hcompl
      exact ⟨by simpa only [mul_assoc] using ht, by simpa only [mul_assoc] using hb',
        eq_top_iff.mpr (hab.symm.le.trans (span_singleton_mul_left_le a b)), hc⟩
  obtain ⟨hcab_top, hcab_bot, hb_top, hc_bot⟩ := hmain
  have hu := ((isUnit_tfae (c * a * b)).out 3 1 rfl rfl).mp ⟨hcab_top, hcab_bot⟩
  have hcab1 : IsInnerInverse (c * a * b) (↑hu.unit⁻¹ : R) := hu.isInnerInverse_unit_inv
  have h4 := ((isOuterInverse_and_span_left_mul_innerInverse_mul_tfae hcab1).out 2 1 rfl rfl).mp
    (hcab_bot.trans hc_bot.symm)
  have h5 := ((isOuterInverse_and_leftAnnihilator_mul_innerInverse_mul_tfae hcab1).out
    2 1 rfl rfl).mp (hcab_top.trans hb_top.symm)
  have hout := isOuterLprinLannInverse_iff.mpr ⟨h4.1.eq, h4.2, h5.2⟩
  have hlhyb := isLeftHybridBCInverse_one_one_iff_isOuterLprinLannInverse.mpr hout
  exact ⟨hu, hlhyb, hout, hlhyb.eq_leftHybridBCInverse, hout.eq_outerLprinLannInverse⟩

end HybridUnitExistence

section MatrixRankRemark

variable {K m n s : Type*} [Field K] [Fintype n] [Fintype s]

/-- Full row rank characterization: $\mathrm{rank}(V) = |s|$ iff $\mathrm{R}(V) = K^s$. -/
theorem matrix_rank_eq_card_iff_range_mulVecLin_eq_top (V : Matrix s n K) :
    V.rank = Fintype.card s ↔ LinearMap.range V.mulVecLin = ⊤ := by
  rw [← Matrix.mulVec_surjective_iff_rank_eq_card, ← Matrix.coe_mulVecLin, LinearMap.range_eq_top]

private lemma matrix_rank_eq_card_width_iff_ker_eq_bot (M : Matrix m s K) :
    M.rank = Fintype.card s ↔ LinearMap.ker M.mulVecLin = ⊥ := by
  have hdim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card K] at hdim
  rw [Matrix.rank_eq_finrank_span_cols, ← Matrix.range_mulVecLin]
  refine ⟨fun h ↦ Submodule.finrank_eq_zero.mp (by omega),
    fun h ↦ by rw [h, finrank_bot, add_zero] at hdim; exact hdim⟩

/-- Ben-Israel–Greville matrix rank equivalence: when $\mathrm{rank}(U) = |s|$,
$\mathrm{R}(U) \cap \mathrm{N}(A) = \{0\} \iff \mathrm{N}(A U) = \{0\} \iff
\mathrm{rank}(A U) = |s|$. -/
theorem matrix_mul_ker_eq_bot_tfae (A : Matrix m n K) (U : Matrix n s K)
    (hU : U.rank = Fintype.card s) :
    List.TFAE
      [LinearMap.range U.mulVecLin ⊓ LinearMap.ker A.mulVecLin = ⊥,
       LinearMap.ker (A * U).mulVecLin = ⊥,
       (A * U).rank = Fintype.card s] := by
  classical
  have hUker := (matrix_rank_eq_card_width_iff_ker_eq_bot U).mp hU
  tfae_have 2 ↔ 3 := (matrix_rank_eq_card_width_iff_ker_eq_bot (A * U)).symm
  tfae_have 1 → 2 := fun hdisj ↦ eq_bot_iff.mpr fun x hx ↦ by
    rw [Matrix.mulVecLin_mul, LinearMap.mem_ker, LinearMap.comp_apply] at hx
    have hmem : U.mulVecLin x ∈ LinearMap.range U.mulVecLin ⊓ LinearMap.ker A.mulVecLin :=
      ⟨LinearMap.mem_range_self U.mulVecLin x, LinearMap.mem_ker.mpr hx⟩
    rw [hdisj, Submodule.mem_bot] at hmem
    exact hUker ▸ LinearMap.mem_ker.mpr hmem
  tfae_have 2 → 1 := fun hker ↦ eq_bot_iff.mpr fun y ⟨hyr, hyk⟩ ↦ by
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hyr
    have hx : x ∈ LinearMap.ker (A * U).mulVecLin := by
      rw [Matrix.mulVecLin_mul, LinearMap.mem_ker, LinearMap.comp_apply]
      exact LinearMap.mem_ker.mp hyk
    rw [hker, Submodule.mem_bot] at hx
    simp only [hx, map_zero, Submodule.mem_bot]
  tfae_finish

end MatrixRankRemark

/-! ### Equivalence of generalized $(b, c)$-inverses (`T 2I bc igualdad`) and Ke et al. Prop 2.7 -/

section BCInverseEquality

variable {R : Type*} [Ring R]

private lemma annihilator_cab_eq_of_isAnnihilatorBCInverse {a b c x : R}
    (h : IsAnnihilatorBCInverse a 1 1 b c x) :
    Ring.elemRightAnnihilator (c * a * b) = Ring.elemRightAnnihilator b ∧
      Ring.elemLeftAnnihilator (c * a * b) = Ring.elemLeftAnnihilator c := by
  have hxab : x * a * b = b := by simpa only [mul_one, one_mul] using h.mul_right_eq
  have hcax : c * a * x = c := by simpa only [mul_one, one_mul] using h.mul_left_eq
  obtain ⟨_, hlann, hrann⟩ := isAnnihilatorBCInverse_one_one_iff.mp h
  refine ⟨le_antisymm (fun r hr ↦ ?_) (Ring.rightAnnihilator_le_mul_left (c * a) b),
    le_antisymm (fun r hr ↦ ?_)
      (by simpa only [mul_assoc] using Ring.leftAnnihilator_le_mul_right c (a * b))⟩
  · have habr : a * b * r ∈ Ring.elemRightAnnihilator x := by
      rw [← hrann, Ring.mem_rightAnnihilator_iff]
      simpa only [mul_assoc] using Ring.mem_rightAnnihilator_iff.mp hr
    rw [Ring.mem_rightAnnihilator_iff, ← hxab]
    simpa only [mul_assoc] using Ring.mem_rightAnnihilator_iff.mp habr
  · have hrca : r * c * a ∈ Ring.elemLeftAnnihilator x := by
      rw [hlann, Ring.mem_leftAnnihilator_iff]
      simpa only [mul_assoc] using Ring.mem_leftAnnihilator_iff.mp hr
    rw [Ring.mem_leftAnnihilator_iff, ← hcax]
    simpa only [mul_assoc] using Ring.mem_leftAnnihilator_iff.mp hrca

private lemma mem_span_left_iff_regular_of_ann {a b c x : R}
    (h : IsAnnihilatorBCInverse a 1 1 b c x) :
    x ∈ Submodule.span R ({c} : Set R) ↔ IsVonNeumannRegularElem c := by
  obtain ⟨hx, _, hrann⟩ := isAnnihilatorBCInverse_one_one_iff.mp h
  rw [← Submodule.span_singleton_le_iff_mem]
  exact span_left_le_iff_isVonNeumannRegularElem_of_rightAnnihilator_eq
    ⟨a, isInnerInverse_iff.mpr hx⟩ hrann

private lemma mem_span_right_iff_regular_of_ann {a b c x : R}
    (h : IsAnnihilatorBCInverse a 1 1 b c x) :
    x ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R) ↔ IsVonNeumannRegularElem b := by
  obtain ⟨hx, hlann, _⟩ := isAnnihilatorBCInverse_one_one_iff.mp h
  rw [← Submodule.span_singleton_le_iff_mem]
  exact span_right_le_iff_isVonNeumannRegularElem_of_leftAnnihilator_eq
    ⟨a, isInnerInverse_iff.mpr hx⟩ hlann.symm

private lemma isVonNeumannRegularElem_cab_of_isWeightedBCInverse {a b c x : R}
    (h : IsWeightedBCInverse a 1 1 b c x) : IsVonNeumannRegularElem (c * a * b) := by
  obtain ⟨_, hr, hl⟩ := isWeightedBCInverse_iff_mul_eq_and_span_eq.mp h
  simp only [mul_one, one_mul] at hr hl
  obtain ⟨r, hr_eq⟩ := mem_span_singleton_right_iff.mp (hr ▸ Submodule.subset_span rfl : x ∈ _)
  obtain ⟨s, hs_eq⟩ := mem_span_singleton_left_iff.mp (hl ▸ Submodule.subset_span rfl : x ∈ _)
  have hxax : x * a * x = x := by simpa only [mul_one, one_mul] using h.mul_self
  have hcax : c * a * x = c := by simpa only [mul_one, one_mul] using h.mul_left_eq
  refine ⟨r * a * s, isInnerInverse_iff.mpr ?_⟩
  calc (c * a * b) * (r * a * s) * (c * a * b)
      = c * a * (b * r * a * (s * c)) * a * b := by simp only [mul_assoc]
    _ = c * a * (x * a * x) * a * b := by rw [hr_eq, hs_eq]
    _ = c * a * b := by rw [hxax, hcax]

/-- Complete `List.TFAE` equivalence between all individual assertions and parenthetical variants
characterizing the unweighted $(b, c)$-inverse. -/
theorem isWeightedBCInverse_one_one_tfae (a b c x : R) :
    List.TFAE
      [IsRightHybridBCInverse a 1 1 b c x ∧ x ∈ Submodule.span R ({c} : Set R),
       IsRightHybridBCInverse a 1 1 b c x ∧ IsVonNeumannRegularElem c,
       IsRightHybridBCInverse a 1 1 b c x ∧ IsVonNeumannRegularElem (c * a * b),
       IsLeftHybridBCInverse a 1 1 b c x ∧ x ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R),
       IsLeftHybridBCInverse a 1 1 b c x ∧ IsVonNeumannRegularElem b,
       IsLeftHybridBCInverse a 1 1 b c x ∧ IsVonNeumannRegularElem (c * a * b),
       IsWeightedBCInverse a 1 1 b c x,
       IsOuterRprinLprinInverse a (Submodule.span Rᵐᵒᵖ ({b} : Set R))
         (Submodule.span R ({c} : Set R)) x,
       IsAnnihilatorBCInverse a 1 1 b c x ∧
         x ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R) ∧ x ∈ Submodule.span R ({c} : Set R),
       IsAnnihilatorBCInverse a 1 1 b c x ∧ IsVonNeumannRegularElem b ∧ IsVonNeumannRegularElem c,
       IsAnnihilatorBCInverse a 1 1 b c x ∧
         x ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R) ∧ IsVonNeumannRegularElem c,
       IsAnnihilatorBCInverse a 1 1 b c x ∧
         IsVonNeumannRegularElem b ∧ x ∈ Submodule.span R ({c} : Set R),
       IsAnnihilatorBCInverse a 1 1 b c x ∧ IsVonNeumannRegularElem (c * a * b),
       IsVonNeumannRegularElem (c * a * b) ∧
         Submodule.span R ({c * a * b} : Set R) = Submodule.span R ({b} : Set R) ∧
         Submodule.span Rᵐᵒᵖ ({c * a * b} : Set R) = Submodule.span Rᵐᵒᵖ ({c} : Set R) ∧
         ∀ cab1 : R, IsInnerInverse (c * a * b) cab1 → x = b * cab1 * c,
       IsVonNeumannRegularElem (c * a * b) ∧
         Ring.elemRightAnnihilator (c * a * b) = Ring.elemRightAnnihilator b ∧
         Ring.elemLeftAnnihilator (c * a * b) = Ring.elemLeftAnnihilator c ∧
         ∀ cab1 : R, IsInnerInverse (c * a * b) cab1 → x = b * cab1 * c,
       IsVonNeumannRegularElem (c * a * b) ∧
         Submodule.span R ({c * a * b} : Set R) = Submodule.span R ({b} : Set R) ∧
         Ring.elemLeftAnnihilator (c * a * b) = Ring.elemLeftAnnihilator c ∧
         ∀ cab1 : R, IsInnerInverse (c * a * b) cab1 → x = b * cab1 * c,
       IsVonNeumannRegularElem (c * a * b) ∧
         Ring.elemRightAnnihilator (c * a * b) = Ring.elemRightAnnihilator b ∧
         Submodule.span Rᵐᵒᵖ ({c * a * b} : Set R) = Submodule.span Rᵐᵒᵖ ({c} : Set R) ∧
         ∀ cab1 : R, IsInnerInverse (c * a * b) cab1 → x = b * cab1 * c,
       Submodule.span R ({c * a * b} : Set R) = Submodule.span R ({b} : Set R) ∧
         Submodule.span Rᵐᵒᵖ ({c * a * b} : Set R) = Submodule.span Rᵐᵒᵖ ({c} : Set R) ∧
         ∃ cab1 : R, IsInnerInverse (c * a * b) cab1 ∧ x = b * cab1 * c,
       Ring.elemRightAnnihilator (c * a * b) = Ring.elemRightAnnihilator b ∧
         Ring.elemLeftAnnihilator (c * a * b) = Ring.elemLeftAnnihilator c ∧
         ∃ cab1 : R, IsInnerInverse (c * a * b) cab1 ∧ x = b * cab1 * c] := by
  tfae_have 7 ↔ 8 := isWeightedBCInverse_one_one_iff_isOuterRprinLprinInverse
  tfae_have 1 ↔ 2 := and_congr_right fun h ↦ mem_span_left_iff_regular_of_ann
    h.isAnnihilatorBCInverse
  tfae_have 4 ↔ 5 := and_congr_right fun h ↦ mem_span_right_iff_regular_of_ann
    h.isAnnihilatorBCInverse
  tfae_have 9 ↔ 10 := and_congr_right fun h ↦ and_congr (mem_span_right_iff_regular_of_ann h)
    (mem_span_left_iff_regular_of_ann h)
  tfae_have 9 ↔ 11 := and_congr_right fun h ↦ and_congr_right' (mem_span_left_iff_regular_of_ann h)
  tfae_have 9 ↔ 12 := and_congr_right fun h ↦ and_congr_left' (mem_span_right_iff_regular_of_ann h)
  tfae_have 7 → 9 := fun h ↦ by
    obtain ⟨_, hr, hl⟩ := isWeightedBCInverse_iff_mul_eq_and_span_eq.mp h
    simp only [mul_one, one_mul] at hr hl
    exact ⟨h.isAnnihilatorBCInverse, hr ▸ Submodule.subset_span rfl,
      hl ▸ Submodule.subset_span rfl⟩
  tfae_have 9 → 7 := fun ⟨h, hxb, hxc⟩ ↦ by
    have hxab : x * a * b = b := by simpa only [mul_one, one_mul] using h.mul_right_eq
    have hcax : c * a * x = c := by simpa only [mul_one, one_mul] using h.mul_left_eq
    refine isWeightedBCInverse_iff_mul_eq_and_span_eq.mpr ⟨h.mul_self, ?_, ?_⟩
    · simp only [mul_one]; exact le_antisymm
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxb))
        (span_singleton_right_le_iff.mpr ⟨a * b, by rw [← mul_assoc, hxab]⟩)
    · simp only [one_mul]; exact le_antisymm
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxc))
        (span_singleton_left_le_iff.mpr ⟨c * a, hcax.symm⟩)
  tfae_have 7 → 1 := fun h ↦ by
    obtain ⟨_, _, hl⟩ := isWeightedBCInverse_iff_mul_eq_and_span_eq.mp h
    simp only [one_mul] at hl
    exact ⟨h.isRightHybridBCInverse, hl ▸ Submodule.subset_span rfl⟩
  tfae_have 1 → 9 := fun ⟨h, hxc⟩ ↦ ⟨h.isAnnihilatorBCInverse,
    (by simpa only [mul_one] using h.span_right_eq) ▸ Submodule.subset_span rfl, hxc⟩
  tfae_have 7 → 4 := fun h ↦ by
    obtain ⟨_, hr, _⟩ := isWeightedBCInverse_iff_mul_eq_and_span_eq.mp h
    simp only [mul_one] at hr
    exact ⟨h.isLeftHybridBCInverse, hr ▸ Submodule.subset_span rfl⟩
  tfae_have 4 → 9 := fun ⟨h, hxb⟩ ↦ ⟨h.isAnnihilatorBCInverse, hxb,
    (by simpa only [one_mul] using h.span_left_eq) ▸ Submodule.subset_span rfl⟩
  tfae_have 7 → 3 := fun h ↦
    ⟨h.isRightHybridBCInverse, isVonNeumannRegularElem_cab_of_isWeightedBCInverse h⟩
  tfae_have 7 → 6 := fun h ↦
    ⟨h.isLeftHybridBCInverse, isVonNeumannRegularElem_cab_of_isWeightedBCInverse h⟩
  tfae_have 3 → 13 := fun ⟨h, hreg⟩ ↦ ⟨h.isAnnihilatorBCInverse, hreg⟩
  tfae_have 6 → 13 := fun ⟨h, hreg⟩ ↦ ⟨h.isAnnihilatorBCInverse, hreg⟩
  tfae_have 13 → 15 := fun ⟨h, hreg⟩ ↦ by
    obtain ⟨hrann, hlann⟩ := annihilator_cab_eq_of_isAnnihilatorBCInverse h
    refine ⟨hreg, hrann, hlann, fun cab1 hcab1 ↦ ?_⟩
    have h3 := ((isOuterInverse_and_rightAnnihilator_mul_innerInverse_mul_tfae hcab1).out
      3 1 rfl rfl).mp hlann
    have h5 := ((isOuterInverse_and_leftAnnihilator_mul_innerInverse_mul_tfae hcab1).out
      3 1 rfl rfl).mp hrann
    exact h.unique (isAnnihilatorBCInverse_one_one_iff.mpr ⟨h3.1.eq, h5.2, h3.2.symm⟩)
  tfae_have 15 → 14 := fun ⟨⟨cab1, hcab1⟩, hrann, hlann, hforall⟩ ↦ by
    have hcab1' : IsInnerInverse (c * (a * b)) cab1 := by simpa only [mul_assoc] using hcab1
    have hb_span := ((mul_innerInverse_mul_eq_iff_rightAnnihilator
      (a := c * a) (b := b) hcab1).out 2 3 rfl rfl).mp hrann
    have hc_span : Submodule.span Rᵐᵒᵖ ({c * a * b} : Set R) =
        Submodule.span Rᵐᵒᵖ ({c} : Set R) := by
      simpa only [mul_assoc] using ((mul_innerInverse_mul_eq_iff_span_right hcab1').out
        3 2 rfl rfl).mp (by simpa only [mul_assoc] using hlann)
    exact ⟨⟨cab1, hcab1⟩, hb_span, hc_span, hforall⟩
  tfae_have 14 → 16 := fun ⟨hreg, hb_span, hc_span, hforall⟩ ↦
    ⟨hreg, hb_span, leftAnnihilator_eq_of_span_right_eq hc_span, hforall⟩
  tfae_have 14 → 17 := fun ⟨hreg, hb_span, hc_span, hforall⟩ ↦
    ⟨hreg, rightAnnihilator_eq_of_span_left_eq hb_span, hc_span, hforall⟩
  tfae_have 16 → 15 := fun ⟨hreg, hb_span, hlann, hforall⟩ ↦
    ⟨hreg, rightAnnihilator_eq_of_span_left_eq hb_span, hlann, hforall⟩
  tfae_have 17 → 15 := fun ⟨hreg, hrann, hc_span, hforall⟩ ↦
    ⟨hreg, hrann, leftAnnihilator_eq_of_span_right_eq hc_span, hforall⟩
  tfae_have 14 → 18 := fun ⟨⟨cab1, hcab1⟩, hb_span, hc_span, hforall⟩ ↦
    ⟨hb_span, hc_span, cab1, hcab1, hforall cab1 hcab1⟩
  tfae_have 18 → 19 := fun ⟨hb_span, hc_span, hex⟩ ↦
    ⟨rightAnnihilator_eq_of_span_left_eq hb_span, leftAnnihilator_eq_of_span_right_eq hc_span, hex⟩
  tfae_have 19 → 8 := fun ⟨hrann, hlann, cab1, hcab1, hxeq⟩ ↦ by
    subst hxeq
    have h2 := ((isOuterInverse_and_span_right_mul_innerInverse_mul_tfae hcab1).out
      2 1 rfl rfl).mp hrann
    have h4 := ((isOuterInverse_and_span_left_mul_innerInverse_mul_tfae hcab1).out
      2 1 rfl rfl).mp hlann
    exact isOuterRprinLprinInverse_iff.mpr ⟨h2.1.eq, h2.2, h4.2⟩
  tfae_finish

/-- Eight-assertion `List.TFAE` formulation with explicit parenthetical disjunctions `(or ...)`. -/
theorem bcInverse_equality_or_tfae (a b c x : R) :
    List.TFAE
      [IsRightHybridBCInverse a 1 1 b c x ∧
         (x ∈ Submodule.span R ({c} : Set R) ∨ IsVonNeumannRegularElem c),
       IsRightHybridBCInverse a 1 1 b c x ∧ IsVonNeumannRegularElem (c * a * b),
       IsLeftHybridBCInverse a 1 1 b c x ∧
         (x ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R) ∨ IsVonNeumannRegularElem b),
       IsLeftHybridBCInverse a 1 1 b c x ∧ IsVonNeumannRegularElem (c * a * b),
       IsWeightedBCInverse a 1 1 b c x,
       IsAnnihilatorBCInverse a 1 1 b c x ∧
         (x ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R) ∨ IsVonNeumannRegularElem b) ∧
         (x ∈ Submodule.span R ({c} : Set R) ∨ IsVonNeumannRegularElem c),
       IsAnnihilatorBCInverse a 1 1 b c x ∧ IsVonNeumannRegularElem (c * a * b),
       IsVonNeumannRegularElem (c * a * b) ∧
         (Submodule.span R ({c * a * b} : Set R) = Submodule.span R ({b} : Set R) ∨
           Ring.elemRightAnnihilator (c * a * b) = Ring.elemRightAnnihilator b) ∧
         (Submodule.span Rᵐᵒᵖ ({c * a * b} : Set R) = Submodule.span Rᵐᵒᵖ ({c} : Set R) ∨
           Ring.elemLeftAnnihilator (c * a * b) = Ring.elemLeftAnnihilator c) ∧
         ∀ cab1 : R, IsInnerInverse (c * a * b) cab1 → x = b * cab1 * c] := by
  have hT := isWeightedBCInverse_one_one_tfae a b c x
  tfae_have 1 ↔ 5 := ⟨fun ⟨h, hc⟩ ↦ hc.elim (fun hc1 ↦ (hT.out 1 7 rfl rfl).mp ⟨h, hc1⟩)
      (fun hc2 ↦ (hT.out 2 7 rfl rfl).mp ⟨h, hc2⟩),
    fun h ↦ ⟨((hT.out 7 1 rfl rfl).mp h).1, Or.inl ((hT.out 7 1 rfl rfl).mp h).2⟩⟩
  tfae_have 2 ↔ 5 := hT.out 3 7 rfl rfl
  tfae_have 3 ↔ 5 := ⟨fun ⟨h, hb⟩ ↦ hb.elim (fun hb1 ↦ (hT.out 4 7 rfl rfl).mp ⟨h, hb1⟩)
      (fun hb2 ↦ (hT.out 5 7 rfl rfl).mp ⟨h, hb2⟩),
    fun h ↦ ⟨((hT.out 7 4 rfl rfl).mp h).1, Or.inl ((hT.out 7 4 rfl rfl).mp h).2⟩⟩
  tfae_have 4 ↔ 5 := hT.out 6 7 rfl rfl
  tfae_have 6 ↔ 5 := ⟨fun ⟨h, hb, hc⟩ ↦ by
      rcases hb with hb1 | hb2 <;> rcases hc with hc1 | hc2
      · exact (hT.out 9 7 rfl rfl).mp ⟨h, hb1, hc1⟩
      · exact (hT.out 11 7 rfl rfl).mp ⟨h, hb1, hc2⟩
      · exact (hT.out 12 7 rfl rfl).mp ⟨h, hb2, hc1⟩
      · exact (hT.out 10 7 rfl rfl).mp ⟨h, hb2, hc2⟩,
    fun h ↦ let ⟨ha, hb, hc⟩ := (hT.out 7 9 rfl rfl).mp h; ⟨ha, Or.inl hb, Or.inl hc⟩⟩
  tfae_have 7 ↔ 5 := hT.out 13 7 rfl rfl
  tfae_have 8 ↔ 5 := ⟨fun ⟨hreg, hb, hc, hforall⟩ ↦ by
      rcases hb with hb1 | hb2 <;> rcases hc with hc1 | hc2
      · exact (hT.out 14 7 rfl rfl).mp ⟨hreg, hb1, hc1, hforall⟩
      · exact (hT.out 16 7 rfl rfl).mp ⟨hreg, hb1, hc2, hforall⟩
      · exact (hT.out 17 7 rfl rfl).mp ⟨hreg, hb2, hc1, hforall⟩
      · exact (hT.out 15 7 rfl rfl).mp ⟨hreg, hb2, hc2, hforall⟩,
    fun h ↦ let ⟨hreg, hb, hc, hf⟩ := (hT.out 7 14 rfl rfl).mp h; ⟨hreg, Or.inl hb, Or.inl hc, hf⟩⟩
  tfae_finish

/-- Direct-sum existence characterizations for the unweighted $(b, c)$-inverse
(Ke–Cvetković-Ilić–Chen–Višnjić Proposition 2.7). -/
theorem hasWeightedBCInverse_one_one_ke_tfae (a b c : R) :
    List.TFAE
      [HasWeightedBCInverse a 1 1 b c,
       HasOuterRprinLprinInverse a (Submodule.span Rᵐᵒᵖ ({b} : Set R))
         (Submodule.span R ({c} : Set R)),
       IsVonNeumannRegularElem c ∧
         IsCompl (Submodule.span Rᵐᵒᵖ ({a * b} : Set R)) (Ring.elemRightAnnihilator c) ∧
         Ring.elemRightAnnihilator a ⊓ Submodule.span Rᵐᵒᵖ ({b} : Set R) = ⊥,
       IsVonNeumannRegularElem b ∧
         IsCompl (Submodule.span R ({c * a} : Set R)) (Ring.elemLeftAnnihilator b) ∧
         Ring.elemLeftAnnihilator a ⊓ Submodule.span R ({c} : Set R) = ⊥,
       IsCompl (Submodule.span Rᵐᵒᵖ ({a * b} : Set R)) (Ring.elemRightAnnihilator c) ∧
         IsCompl (Submodule.span R ({c * a} : Set R)) (Ring.elemLeftAnnihilator b)] := by
  tfae_have 1 ↔ 2 := hasWeightedBCInverse_one_one_iff_hasOuterRprinLprinInverse
  tfae_have 1 ↔ 3 := by
    have hex : HasWeightedBCInverse a 1 1 b c ↔
        HasRightHybridBCInverse a 1 1 b c ∧ IsVonNeumannRegularElem c := by
      rw [hasWeightedBCInverse_iff, hasRightHybridBCInverse_iff, ← exists_and_right]
      exact exists_congr fun x ↦ (isWeightedBCInverse_one_one_tfae a b c x).out 7 2 rfl rfl
    have hR := (hasOuterRprinRannInverse_tfae a (Submodule.span Rᵐᵒᵖ ({b} : Set R))
      (Ring.elemRightAnnihilator c)).out 1 3 rfl rfl
    rw [leftMulRightIdeal_span_singleton,
      ← hasRightHybridBCInverse_one_one_iff_hasOuterRprinRannInverse] at hR
    rw [hex, hR]; tauto
  tfae_have 1 ↔ 4 := by
    have hex : HasWeightedBCInverse a 1 1 b c ↔
        HasLeftHybridBCInverse a 1 1 b c ∧ IsVonNeumannRegularElem b := by
      rw [hasWeightedBCInverse_iff, hasLeftHybridBCInverse_iff, ← exists_and_right]
      exact exists_congr fun x ↦ (isWeightedBCInverse_one_one_tfae a b c x).out 7 5 rfl rfl
    have hL := (hasOuterLprinLannInverse_tfae a (Submodule.span R ({c} : Set R))
      (Ring.elemLeftAnnihilator b)).out 1 3 rfl rfl
    rw [rightMulLeftIdeal_span_singleton,
      ← hasLeftHybridBCInverse_one_one_iff_hasOuterLprinLannInverse] at hL
    rw [hex, hL]; tauto
  tfae_have 2 ↔ 5 := by
    have hRL := (hasOuterRprinLprinInverse_tfae a (Submodule.span Rᵐᵒᵖ ({b} : Set R))
      (Submodule.span R ({c} : Set R))).out 1 2 rfl rfl
    rwa [leftMulRightIdeal_span_singleton, rightMulLeftIdeal_span_singleton,
      rightAnnihilator_span_singleton_left, leftAnnihilator_span_singleton_right] at hRL
  tfae_finish

end BCInverseEquality

end Papers.arxiv_2304_06149
