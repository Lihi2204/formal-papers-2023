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
public import Papers.arxiv_2304_06149.InnerPrescribedIdeals
public import PaperLib.Analysis.VonNeumannAlgebra.FactorType
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Orthogonal-Projector and Core-Type Generalized Inverse Classes

Section 7.1 (`main.tex:1890–2081`) and the bounded-operator Remark 3.1 witness
(`main.tex:2387–2393`) of Morillas (*Generalized inverses, ideals, and projectors in rings*,
`arXiv:2304.06149v4`) under standard Lean axioms:

- **Orthogonal-projector theorems (`1893–1996`)**: `isOneThreeInverse_projector_tfae`,
  `isOneFourInverse_projector_tfae`, `isOneThreeFourInverse_projector_tfae`,
  `isOneThreeSixInverse_of_eqProjector_*`, `isOneFourEightInverse_of_eqProjector_*`,
  `isOneThreeSevenInverse_projector_tfae`, `isOneFourNineInverse_projector_tfae`, and
  `IsRightOrthoProjector` / `IsLeftOrthoProjector` bridges.
- **Prescribed-ideal sets (`1998–2047, 2069–2080`)**: `oneFiveInverse_set_eq`,
  `oneThreeInverse_set_eq`, `oneFourInverse_set_eq`, `oneThreeFourInverse_set_eq`,
  `oneThreeSixInverse_set_superset_and_eqs`,
  `oneFourEightInverse_set_superset_and_eqs`, `oneThreeSevenInverse_set_eq`, and
  `oneFourNineInverse_set_eq`.
- **Finite complex matrices vs. $\mathcal{B}(\ell^2(\mathbb{N}))$ (`2047–2067, 2387–2393`)**:
  `oneThreeSixInverse_set_eq_matrix`, `oneFourEightInverse_set_eq_matrix`, unilateral shifts
  `rightShiftOp` and `leftShiftOp`, `oneThreeSixInverse_set_ssubset_rightShiftOp`,
  `oneFourEightInverse_set_ssubset_leftShiftOp`, `leftShiftOp_rightShiftOp_core_counterexample`,
  and `rightShiftOp_leftShiftOp_dualCore_counterexample`.

## Formalization Notes

- In `arXiv:2304.06149v4` Section 1 (`main.tex:124–131`), reformatting equations `(1)`–`(4)` into
  minipages swapped the displayed equations `(3)` and `(4)`: `(3)` prints $(xa)^* = xa$
  (`main.tex:125`) and `(4)` prints $(ax)^* = ax$ (`main.tex:130`), whereas every subsequent
  definition, theorem, and proof in `v4` (including the proof of
  at `main.tex:1911–1912`) uses the standard numbering `(3)` $(ax)^* = ax$ and `(4)`
  $(xa)^* = xa$. Reading `(3)`/`(4)` literally from `main.tex:124–131` would falsify Theorems
   and ; this is witnessed
  in $M_2(\mathbb{R})$ under standard Lean axioms by
  `exists_matrix_eqProjector_oneThree_not_star_mul_left` and
  `exists_matrix_eqProjector_oneFour_not_star_mul_right`.
-/

public section

namespace Papers.arxiv_2304_06149

open AddMonoidHom (mulLeft mulRight)
open Ring (elemLeftAnnihilator elemRightAnnihilator)
open scoped InnerProductSpace

/-! ### Section 7.1: Orthogonal-projector characterizations (`main.tex:1893–1996`) -/

section OrthogonalProjectors

variable {R : Type*} [Ring R] [StarRing R]

private lemma isInnerInverse_star_iff {a x : R} :
    IsInnerInverse (star a) (star x) ↔ IsInnerInverse a x := by
  rw [isInnerInverse_iff, isInnerInverse_iff]
  exact ⟨fun h ↦ by simpa only [star_mul, star_star, ← mul_assoc] using congrArg star h,
    fun h ↦ by simpa only [star_mul, ← mul_assoc] using congrArg star h⟩
private lemma oneThree_rightAnnihilator_eq {a x : R} (h : StarRing.IsOneThreeInverse a x) :
    elemRightAnnihilator (a * x) = elemRightAnnihilator (star a) := by
  have hmul : a * x = star x * star a := by rw [← star_mul a x, h.isSelfAdjoint_mul.star_eq]
  rw [hmul, Ring.rightAnnihilator_mul_of_isInnerInverse
    (isInnerInverse_star_iff.mpr h.isInnerInverse)]
private lemma oneThree_span_left_eq {a x : R} (h : StarRing.IsOneThreeInverse a x) :
    R ∙ (a * x) = R ∙ (star a) := by
  have hsp := h.isInnerInverse.span_right_eq_span_mul_right
  refine le_antisymm ?_ ?_ <;>
    rw [← h.isSelfAdjoint_mul.star_eq, ← span_right_le_iff_span_left_star_le]
  · exact hsp.ge
  · exact hsp.le
private lemma oneFour_span_right_eq {a x : R} (h : StarRing.IsOneFourInverse a x) :
    Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ (star a) := by
  have hsp := h.isInnerInverse.span_left_eq_span_mul_left
  refine le_antisymm ?_ ?_ <;>
    rw [← h.isSelfAdjoint_mul.star_eq, ← span_left_le_iff_span_right_star_le]
  · exact hsp.ge
  · exact hsp.le
private lemma oneFour_leftAnnihilator_eq {a x : R} (h : StarRing.IsOneFourInverse a x) :
    elemLeftAnnihilator (x * a) = elemLeftAnnihilator (star a) := by
  have hmul : x * a = star a * star x := by rw [← star_mul x a, h.isSelfAdjoint_mul.star_eq]
  rw [hmul, Ring.leftAnnihilator_mul_of_isInnerInverse
    (isInnerInverse_star_iff.mpr h.isInnerInverse)]

/-- Automatic right orthogonality $a\mathcal{R} \perp_r \mathrm{rann}(a^*)$ on projectors. -/
theorem isRightOrthoProjector_span_right_rightAnnihilator_star_iff (φ : R →+ R) (a : R) :
    IsRightOrthoProjector φ (Rᵐᵒᵖ ∙ a).toAddSubgroup
        (elemRightAnnihilator (star a)).toAddSubgroup ↔
      EqProjector φ (Rᵐᵒᵖ ∙ a).toAddSubgroup (elemRightAnnihilator (star a)).toAddSubgroup :=
  isRightOrthoProjector_iff.trans (and_iff_right (setRightOrtho_span_right_rightAnnihilator_star a))

/-- Automatic right orthogonality $a^*\mathcal{R} \perp_r \mathrm{rann}(a)$ on projectors. -/
theorem isRightOrthoProjector_span_right_star_rightAnnihilator_iff (φ : R →+ R) (a : R) :
    IsRightOrthoProjector φ (Rᵐᵒᵖ ∙ (star a)).toAddSubgroup
        (elemRightAnnihilator a).toAddSubgroup ↔
      EqProjector φ (Rᵐᵒᵖ ∙ (star a)).toAddSubgroup (elemRightAnnihilator a).toAddSubgroup :=
  isRightOrthoProjector_iff.trans (and_iff_right (by
    simpa only [Submodule.coe_toAddSubgroup, star_star] using
      setRightOrtho_span_right_rightAnnihilator_star (star a)))

/-- Automatic left orthogonality $\mathcal{R}a^* \perp_l \mathrm{lann}(a)$ on projectors. -/
theorem isLeftOrthoProjector_span_left_star_leftAnnihilator_iff (φ : R →+ R) (a : R) :
    IsLeftOrthoProjector φ (R ∙ (star a)).toAddSubgroup (elemLeftAnnihilator a).toAddSubgroup ↔
      EqProjector φ (R ∙ (star a)).toAddSubgroup (elemLeftAnnihilator a).toAddSubgroup :=
  isLeftOrthoProjector_iff.trans (and_iff_right (by
    simpa only [Submodule.coe_toAddSubgroup, star_star] using
      setLeftOrtho_span_left_leftAnnihilator_star (star a)))

/-- Automatic left orthogonality $\mathcal{R}a \perp_l \mathrm{lann}(a^*)$ on projectors. -/
theorem isLeftOrthoProjector_span_left_leftAnnihilator_star_iff (φ : R →+ R) (a : R) :
    IsLeftOrthoProjector φ (R ∙ a).toAddSubgroup (elemLeftAnnihilator (star a)).toAddSubgroup ↔
      EqProjector φ (R ∙ a).toAddSubgroup (elemLeftAnnihilator (star a)).toAddSubgroup :=
  isLeftOrthoProjector_iff.trans (and_iff_right (setLeftOrtho_span_left_leftAnnihilator_star a))

/-- Section 7.1 (`T 13 orthogonal projector`, (1) ↔ (2)): `x ∈ a{1,3}` iff
$\varphi_{ax} = \rho_{a\mathcal{R}, \mathrm{rann}(a^*)}$. -/
theorem isOneThreeInverse_iff_eqProjector_mulLeft {a x : R} :
    StarRing.IsOneThreeInverse a x ↔
      EqProjector (mulLeft (a * x)) (Rᵐᵒᵖ ∙ a).toAddSubgroup
        (elemRightAnnihilator (star a)).toAddSubgroup := by
  refine ⟨fun h ↦ oneThree_rightAnnihilator_eq h ▸
      isInnerInverse_iff_eqProjector_mulLeft_mul.mp h.isInnerInverse, fun hP ↦ ?_⟩
  rcases eqProjector_mulLeft_iff.mp hP with ⟨hidem, hspan, hann⟩
  have hx := isInnerInverse_iff_eqProjector_mulLeft_mul.mpr
    (eqProjector_mulLeft_iff.mpr ⟨hidem, hspan, rfl⟩)
  have horth := setRightOrtho_span_right_rightAnnihilator_star a
  rw [← Submodule.toAddSubgroup_injective hspan, ← Submodule.toAddSubgroup_injective hann] at horth
  exact StarRing.isOneThreeInverse_def a x ▸
    ⟨hx, IsIdempotentElem.isSelfAdjoint_of_setRightOrtho hidem horth⟩

/-- Section 7.1 (`T 13 orthogonal projector`, (1) ↔ (3)): `x ∈ a{1,3}` iff
${}_{ax}\varphi = \rho_{\mathcal{R}a^*, \mathrm{lann}(a)}$. -/
theorem isOneThreeInverse_iff_eqProjector_mulRight {a x : R} :
    StarRing.IsOneThreeInverse a x ↔
      EqProjector (mulRight (a * x)) (R ∙ (star a)).toAddSubgroup
        (elemLeftAnnihilator a).toAddSubgroup := by
  refine ⟨fun h ↦ oneThree_span_left_eq h ▸
      isInnerInverse_iff_eqProjector_mulRight_mul.mp h.isInnerInverse, fun hP ↦ ?_⟩
  rcases eqProjector_mulRight_iff.mp hP with ⟨hidem, hspan, hann⟩
  have hx := isInnerInverse_iff_eqProjector_mulRight_mul.mpr
    (eqProjector_mulRight_iff.mpr ⟨hidem, rfl, hann⟩)
  have horth : SetLeftOrtho (R ∙ (star a) : Set R) (elemLeftAnnihilator a : Set R) := by
    simpa only [star_star] using setLeftOrtho_span_left_leftAnnihilator_star (star a)
  rw [← Submodule.toAddSubgroup_injective hspan, ← Submodule.toAddSubgroup_injective hann] at horth
  exact StarRing.isOneThreeInverse_def a x ▸
    ⟨hx, IsIdempotentElem.isSelfAdjoint_of_setLeftOrtho hidem horth⟩

/-- Right-orthogonal-projector bridge for `StarRing.IsOneThreeInverse`. -/
theorem isOneThreeInverse_iff_isRightOrthoProjector_mulLeft {a x : R} :
    StarRing.IsOneThreeInverse a x ↔
      IsRightOrthoProjector (mulLeft (a * x)) (Rᵐᵒᵖ ∙ a).toAddSubgroup
        (elemRightAnnihilator (star a)).toAddSubgroup :=
  isOneThreeInverse_iff_eqProjector_mulLeft.trans
    (isRightOrthoProjector_span_right_rightAnnihilator_star_iff _ _).symm

/-- Left-orthogonal-projector bridge for `StarRing.IsOneThreeInverse`. -/
theorem isOneThreeInverse_iff_isLeftOrthoProjector_mulRight {a x : R} :
    StarRing.IsOneThreeInverse a x ↔
      IsLeftOrthoProjector (mulRight (a * x)) (R ∙ (star a)).toAddSubgroup
        (elemLeftAnnihilator a).toAddSubgroup :=
  isOneThreeInverse_iff_eqProjector_mulRight.trans
    (isLeftOrthoProjector_span_left_star_leftAnnihilator_iff _ _).symm

/-- Section 7.1 (, `main.tex:1893–1903`). -/
theorem isOneThreeInverse_projector_tfae (a x : R) :
    List.TFAE
      [StarRing.IsOneThreeInverse a x,
       EqProjector (mulLeft (a * x)) (Rᵐᵒᵖ ∙ a).toAddSubgroup
         (elemRightAnnihilator (star a)).toAddSubgroup,
       EqProjector (mulRight (a * x)) (R ∙ (star a)).toAddSubgroup
         (elemLeftAnnihilator a).toAddSubgroup] := by
  tfae_have 1 ↔ 2 := isOneThreeInverse_iff_eqProjector_mulLeft
  tfae_have 1 ↔ 3 := isOneThreeInverse_iff_eqProjector_mulRight
  tfae_finish

/-- Section 7.1 (`T 14 orthogonal projector`, (1) ↔ (2)): `x ∈ a{1,4}` iff
$\varphi_{xa} = \rho_{a^*\mathcal{R}, \mathrm{rann}(a)}$. -/
theorem isOneFourInverse_iff_eqProjector_mulLeft {a x : R} :
    StarRing.IsOneFourInverse a x ↔
      EqProjector (mulLeft (x * a)) (Rᵐᵒᵖ ∙ (star a)).toAddSubgroup
        (elemRightAnnihilator a).toAddSubgroup := by
  refine ⟨fun h ↦ oneFour_span_right_eq h ▸
      isInnerInverse_iff_eqProjector_mulLeft_swap.mp h.isInnerInverse, fun hP ↦ ?_⟩
  rcases eqProjector_mulLeft_iff.mp hP with ⟨hidem, hspan, hann⟩
  have hx := isInnerInverse_iff_eqProjector_mulLeft_swap.mpr
    (eqProjector_mulLeft_iff.mpr ⟨hidem, rfl, hann⟩)
  have horth : SetRightOrtho (Rᵐᵒᵖ ∙ (star a) : Set R) (elemRightAnnihilator a : Set R) := by
    simpa only [star_star] using setRightOrtho_span_right_rightAnnihilator_star (star a)
  rw [← Submodule.toAddSubgroup_injective hspan, ← Submodule.toAddSubgroup_injective hann] at horth
  exact StarRing.isOneFourInverse_def a x ▸
    ⟨hx, IsIdempotentElem.isSelfAdjoint_of_setRightOrtho hidem horth⟩

/-- Section 7.1 (`T 14 orthogonal projector`, (1) ↔ (3)): `x ∈ a{1,4}` iff
${}_{xa}\varphi = \rho_{\mathcal{R}a, \mathrm{lann}(a^*)}$. -/
theorem isOneFourInverse_iff_eqProjector_mulRight {a x : R} :
    StarRing.IsOneFourInverse a x ↔
      EqProjector (mulRight (x * a)) (R ∙ a).toAddSubgroup
        (elemLeftAnnihilator (star a)).toAddSubgroup := by
  refine ⟨fun h ↦ oneFour_leftAnnihilator_eq h ▸
      isInnerInverse_iff_eqProjector_mulRight_swap.mp h.isInnerInverse, fun hP ↦ ?_⟩
  rcases eqProjector_mulRight_iff.mp hP with ⟨hidem, hspan, hann⟩
  have hx := isInnerInverse_iff_eqProjector_mulRight_swap.mpr
    (eqProjector_mulRight_iff.mpr ⟨hidem, hspan, rfl⟩)
  have horth := setLeftOrtho_span_left_leftAnnihilator_star a
  rw [← Submodule.toAddSubgroup_injective hspan, ← Submodule.toAddSubgroup_injective hann] at horth
  exact StarRing.isOneFourInverse_def a x ▸
    ⟨hx, IsIdempotentElem.isSelfAdjoint_of_setLeftOrtho hidem horth⟩

/-- Right-orthogonal-projector bridge for `StarRing.IsOneFourInverse`. -/
theorem isOneFourInverse_iff_isRightOrthoProjector_mulLeft {a x : R} :
    StarRing.IsOneFourInverse a x ↔
      IsRightOrthoProjector (mulLeft (x * a)) (Rᵐᵒᵖ ∙ (star a)).toAddSubgroup
        (elemRightAnnihilator a).toAddSubgroup :=
  isOneFourInverse_iff_eqProjector_mulLeft.trans
    (isRightOrthoProjector_span_right_star_rightAnnihilator_iff _ _).symm

/-- Left-orthogonal-projector bridge for `StarRing.IsOneFourInverse`. -/
theorem isOneFourInverse_iff_isLeftOrthoProjector_mulRight {a x : R} :
    StarRing.IsOneFourInverse a x ↔
      IsLeftOrthoProjector (mulRight (x * a)) (R ∙ a).toAddSubgroup
        (elemLeftAnnihilator (star a)).toAddSubgroup :=
  isOneFourInverse_iff_eqProjector_mulRight.trans
    (isLeftOrthoProjector_span_left_leftAnnihilator_star_iff _ _).symm

/-- Section 7.1 (, `main.tex:1918–1927`). -/
theorem isOneFourInverse_projector_tfae (a x : R) :
    List.TFAE
      [StarRing.IsOneFourInverse a x,
       EqProjector (mulLeft (x * a)) (Rᵐᵒᵖ ∙ (star a)).toAddSubgroup
         (elemRightAnnihilator a).toAddSubgroup,
       EqProjector (mulRight (x * a)) (R ∙ a).toAddSubgroup
         (elemLeftAnnihilator (star a)).toAddSubgroup] := by
  tfae_have 1 ↔ 2 := isOneFourInverse_iff_eqProjector_mulLeft
  tfae_have 1 ↔ 3 := isOneFourInverse_iff_eqProjector_mulRight
  tfae_finish

/-- Section 7.1 (, `main.tex:1930–1940`). -/
theorem isOneThreeFourInverse_projector_tfae (a x : R) :
    List.TFAE
      [StarRing.IsOneThreeInverse a x ∧ StarRing.IsOneFourInverse a x,
       EqProjector (mulLeft (a * x)) (Rᵐᵒᵖ ∙ a).toAddSubgroup
         (elemRightAnnihilator (star a)).toAddSubgroup ∧
         EqProjector (mulLeft (x * a)) (Rᵐᵒᵖ ∙ (star a)).toAddSubgroup
           (elemRightAnnihilator a).toAddSubgroup,
       EqProjector (mulLeft (a * x)) (Rᵐᵒᵖ ∙ a).toAddSubgroup
         (elemRightAnnihilator (star a)).toAddSubgroup ∧
         EqProjector (mulRight (x * a)) (R ∙ a).toAddSubgroup
           (elemLeftAnnihilator (star a)).toAddSubgroup,
       EqProjector (mulRight (a * x)) (R ∙ (star a)).toAddSubgroup
         (elemLeftAnnihilator a).toAddSubgroup ∧
         EqProjector (mulLeft (x * a)) (Rᵐᵒᵖ ∙ (star a)).toAddSubgroup
           (elemRightAnnihilator a).toAddSubgroup,
       EqProjector (mulRight (a * x)) (R ∙ (star a)).toAddSubgroup
         (elemLeftAnnihilator a).toAddSubgroup ∧
         EqProjector (mulRight (x * a)) (R ∙ a).toAddSubgroup
           (elemLeftAnnihilator (star a)).toAddSubgroup] := by
  have h3L := isOneThreeInverse_iff_eqProjector_mulLeft (a := a) (x := x)
  have h3R := isOneThreeInverse_iff_eqProjector_mulRight (a := a) (x := x)
  have h4L := isOneFourInverse_iff_eqProjector_mulLeft (a := a) (x := x)
  have h4R := isOneFourInverse_iff_eqProjector_mulRight (a := a) (x := x)
  tfae_have 1 ↔ 2 := and_congr h3L h4L
  tfae_have 1 ↔ 3 := and_congr h3L h4R
  tfae_have 1 ↔ 4 := and_congr h3R h4L
  tfae_have 1 ↔ 5 := and_congr h3R h4R
  tfae_finish

omit [StarRing R] in
private lemma isEq6Inverse_of_eqProjector_mulLeft {a x : R}
    (hxa : EqProjector (mulLeft (x * a)) (Rᵐᵒᵖ ∙ a).toAddSubgroup
      (elemRightAnnihilator a).toAddSubgroup) : IsEq6Inverse a x := by
  have ha : x * a * a = a := hxa.apply_of_mem_left (Submodule.subset_span rfl)
  rwa [isEq6Inverse_iff, sq, ← mul_assoc]
omit [StarRing R] in
private lemma isEq6Inverse_of_eqProjector_mulRight {a x : R}
    (hxa : EqProjector (mulRight (x * a)) (R ∙ a).toAddSubgroup
      (elemLeftAnnihilator a).toAddSubgroup) : IsEq6Inverse a x := by
  rcases eqProjector_mulRight_iff.mp hxa with ⟨hidem, _, hann⟩
  have h1 : 1 - x * a ∈ (elemLeftAnnihilator (x * a)).toAddSubgroup := by
    rw [Submodule.mem_toAddSubgroup, hidem.leftAnnihilator_eq_span_one_sub]
    exact Submodule.subset_span rfl
  rw [hann, Submodule.mem_toAddSubgroup, Ring.mem_leftAnnihilator_iff, sub_mul, one_mul,
    sub_eq_zero, mul_assoc, ← sq] at h1
  exact isEq6Inverse_iff.mpr h1.symm

/-- Section 7.1 (, (1), `main.tex:1947`). -/
theorem isOneThreeSixInverse_of_eqProjector_mulLeft_mulLeft {a x : R}
    (hax : EqProjector (mulLeft (a * x)) (Rᵐᵒᵖ ∙ a).toAddSubgroup
      (elemRightAnnihilator (star a)).toAddSubgroup)
    (hxa : EqProjector (mulLeft (x * a)) (Rᵐᵒᵖ ∙ a).toAddSubgroup
      (elemRightAnnihilator a).toAddSubgroup) : IsOneThreeSixInverse a x :=
  isOneThreeSixInverse_def a x ▸
    ⟨isOneThreeInverse_iff_eqProjector_mulLeft.mpr hax, isEq6Inverse_of_eqProjector_mulLeft hxa⟩

/-- Section 7.1 (, (2), `main.tex:1948`). -/
theorem isOneThreeSixInverse_of_eqProjector_mulLeft_mulRight {a x : R}
    (hax : EqProjector (mulLeft (a * x)) (Rᵐᵒᵖ ∙ a).toAddSubgroup
      (elemRightAnnihilator (star a)).toAddSubgroup)
    (hxa : EqProjector (mulRight (x * a)) (R ∙ a).toAddSubgroup
      (elemLeftAnnihilator a).toAddSubgroup) : IsOneThreeSixInverse a x :=
  isOneThreeSixInverse_def a x ▸
    ⟨isOneThreeInverse_iff_eqProjector_mulLeft.mpr hax, isEq6Inverse_of_eqProjector_mulRight hxa⟩

/-- Section 7.1 (, (3), `main.tex:1949`). -/
theorem isOneThreeSixInverse_of_eqProjector_mulRight_mulLeft {a x : R}
    (hax : EqProjector (mulRight (a * x)) (R ∙ (star a)).toAddSubgroup
      (elemLeftAnnihilator a).toAddSubgroup)
    (hxa : EqProjector (mulLeft (x * a)) (Rᵐᵒᵖ ∙ a).toAddSubgroup
      (elemRightAnnihilator a).toAddSubgroup) : IsOneThreeSixInverse a x :=
  isOneThreeSixInverse_def a x ▸
    ⟨isOneThreeInverse_iff_eqProjector_mulRight.mpr hax, isEq6Inverse_of_eqProjector_mulLeft hxa⟩

/-- Section 7.1 (, (4), `main.tex:1950`). -/
theorem isOneThreeSixInverse_of_eqProjector_mulRight_mulRight {a x : R}
    (hax : EqProjector (mulRight (a * x)) (R ∙ (star a)).toAddSubgroup
      (elemLeftAnnihilator a).toAddSubgroup)
    (hxa : EqProjector (mulRight (x * a)) (R ∙ a).toAddSubgroup
      (elemLeftAnnihilator a).toAddSubgroup) : IsOneThreeSixInverse a x :=
  isOneThreeSixInverse_def a x ▸
    ⟨isOneThreeInverse_iff_eqProjector_mulRight.mpr hax, isEq6Inverse_of_eqProjector_mulRight hxa⟩

omit [StarRing R] in
private lemma isEq8Inverse_of_eqProjector_mulLeft {a x : R}
    (hax : EqProjector (mulLeft (a * x)) (Rᵐᵒᵖ ∙ a).toAddSubgroup
      (elemRightAnnihilator a).toAddSubgroup) : IsEq8Inverse a x := by
  rcases eqProjector_mulLeft_iff.mp hax with ⟨hidem, _, hann⟩
  have h1 : 1 - a * x ∈ (elemRightAnnihilator (a * x)).toAddSubgroup := by
    rw [Submodule.mem_toAddSubgroup, hidem.rightAnnihilator_eq_span_one_sub]
    exact Submodule.subset_span rfl
  rw [hann, Submodule.mem_toAddSubgroup, Ring.mem_rightAnnihilator_iff, mul_sub, mul_one,
    ← mul_assoc, ← sq, sub_eq_zero] at h1
  exact isEq8Inverse_iff.mpr h1.symm
omit [StarRing R] in
private lemma isEq8Inverse_of_eqProjector_mulRight {a x : R}
    (hax : EqProjector (mulRight (a * x)) (R ∙ a).toAddSubgroup
      (elemLeftAnnihilator a).toAddSubgroup) : IsEq8Inverse a x := by
  have ha : a * (a * x) = a := hax.apply_of_mem_left (Submodule.subset_span rfl)
  rwa [isEq8Inverse_iff, sq, mul_assoc]

/-- Section 7.1 (, (1), `main.tex:1965`). -/
theorem isOneFourEightInverse_of_eqProjector_mulLeft_mulLeft {a x : R}
    (hax : EqProjector (mulLeft (a * x)) (Rᵐᵒᵖ ∙ a).toAddSubgroup
      (elemRightAnnihilator a).toAddSubgroup)
    (hxa : EqProjector (mulLeft (x * a)) (Rᵐᵒᵖ ∙ (star a)).toAddSubgroup
      (elemRightAnnihilator a).toAddSubgroup) : IsOneFourEightInverse a x :=
  isOneFourEightInverse_def a x ▸
    ⟨isOneFourInverse_iff_eqProjector_mulLeft.mpr hxa, isEq8Inverse_of_eqProjector_mulLeft hax⟩

/-- Section 7.1 (, (2), `main.tex:1966`). -/
theorem isOneFourEightInverse_of_eqProjector_mulLeft_mulRight {a x : R}
    (hax : EqProjector (mulLeft (a * x)) (Rᵐᵒᵖ ∙ a).toAddSubgroup
      (elemRightAnnihilator a).toAddSubgroup)
    (hxa : EqProjector (mulRight (x * a)) (R ∙ a).toAddSubgroup
      (elemLeftAnnihilator (star a)).toAddSubgroup) : IsOneFourEightInverse a x :=
  isOneFourEightInverse_def a x ▸
    ⟨isOneFourInverse_iff_eqProjector_mulRight.mpr hxa, isEq8Inverse_of_eqProjector_mulLeft hax⟩

/-- Section 7.1 (, (3), `main.tex:1967`). -/
theorem isOneFourEightInverse_of_eqProjector_mulRight_mulLeft {a x : R}
    (hax : EqProjector (mulRight (a * x)) (R ∙ a).toAddSubgroup
      (elemLeftAnnihilator a).toAddSubgroup)
    (hxa : EqProjector (mulLeft (x * a)) (Rᵐᵒᵖ ∙ (star a)).toAddSubgroup
      (elemRightAnnihilator a).toAddSubgroup) : IsOneFourEightInverse a x :=
  isOneFourEightInverse_def a x ▸
    ⟨isOneFourInverse_iff_eqProjector_mulLeft.mpr hxa, isEq8Inverse_of_eqProjector_mulRight hax⟩

/-- Section 7.1 (, (4), `main.tex:1968`). -/
theorem isOneFourEightInverse_of_eqProjector_mulRight_mulRight {a x : R}
    (hax : EqProjector (mulRight (a * x)) (R ∙ a).toAddSubgroup
      (elemLeftAnnihilator a).toAddSubgroup)
    (hxa : EqProjector (mulRight (x * a)) (R ∙ a).toAddSubgroup
      (elemLeftAnnihilator (star a)).toAddSubgroup) : IsOneFourEightInverse a x :=
  isOneFourEightInverse_def a x ▸
    ⟨isOneFourInverse_iff_eqProjector_mulRight.mpr hxa, isEq8Inverse_of_eqProjector_mulRight hax⟩

/-- Section 7.1 (, `main.tex:1974–1982`). -/
theorem isOneThreeSevenInverse_projector_tfae (a x : R) :
    List.TFAE
      [IsOneThreeSevenInverse a x,
       EqProjector (mulLeft (a * x)) (Rᵐᵒᵖ ∙ a).toAddSubgroup
         (elemRightAnnihilator (star a)).toAddSubgroup ∧ x ∈ Rᵐᵒᵖ ∙ a,
       EqProjector (mulRight (a * x)) (R ∙ (star a)).toAddSubgroup
         (elemLeftAnnihilator a).toAddSubgroup ∧
         elemLeftAnnihilator a ≤ elemLeftAnnihilator x] := by
  tfae_have 1 ↔ 2 := by
    rw [isOneThreeSevenInverse_def, isOneThreeInverse_iff_eqProjector_mulLeft, isEq7Inverse_iff]
    refine ⟨fun ⟨hP, h7⟩ ↦ ⟨hP, h7 ▸ mul_right_mem_span_singleton_right a (x ^ 2)⟩,
      fun ⟨hP, hx⟩ ↦ ⟨hP, ?_⟩⟩
    have hxx : a * x * x = x := hP.apply_of_mem_left hx
    rwa [sq, ← mul_assoc]
  tfae_have 2 ↔ 3 := by
    rw [← isOneThreeInverse_iff_eqProjector_mulLeft, ← isOneThreeInverse_iff_eqProjector_mulRight]
    exact and_congr_right fun h13 ↦ (Submodule.span_singleton_le_iff_mem _ _).symm.trans
      (span_right_le_iff_leftAnnihilator_le h13.isInnerInverse.isVonNeumannRegularElem)
  tfae_finish

/-- Section 7.1 (, `main.tex:1988–1996`). -/
theorem isOneFourNineInverse_projector_tfae (a x : R) :
    List.TFAE
      [IsOneFourNineInverse a x,
       EqProjector (mulLeft (x * a)) (Rᵐᵒᵖ ∙ (star a)).toAddSubgroup
         (elemRightAnnihilator a).toAddSubgroup ∧
         elemRightAnnihilator a ≤ elemRightAnnihilator x,
       EqProjector (mulRight (x * a)) (R ∙ a).toAddSubgroup
         (elemLeftAnnihilator (star a)).toAddSubgroup ∧ x ∈ R ∙ a] := by
  tfae_have 1 ↔ 3 := by
    rw [isOneFourNineInverse_def, isOneFourInverse_iff_eqProjector_mulRight, isEq9Inverse_iff]
    refine ⟨fun ⟨hP, h9⟩ ↦ ⟨hP, h9 ▸ mul_left_mem_span_singleton_left (x ^ 2) a⟩,
      fun ⟨hP, hx⟩ ↦ ⟨hP, ?_⟩⟩
    have hxx : x * (x * a) = x := hP.apply_of_mem_left hx
    rwa [sq, mul_assoc]
  tfae_have 2 ↔ 3 := by
    rw [← isOneFourInverse_iff_eqProjector_mulLeft, ← isOneFourInverse_iff_eqProjector_mulRight]
    exact and_congr_right fun h14 ↦
      (span_left_le_iff_rightAnnihilator_le h14.isInnerInverse.isVonNeumannRegularElem).symm.trans
        (Submodule.span_singleton_le_iff_mem _ _)
  tfae_finish

end OrthogonalProjectors

/-! ### Section 7.1: Prescribed-ideal set characterizations & inclusions (`main.tex:1998–2080`) -/

section PrescribedIdealSets

/-- Section 7.1 (`main.tex:2003–2008`): prescribed-ideal set characterizations of $a\{1,5\}$. -/
theorem oneFiveInverse_set_eq {R : Type*} [Ring R] (a : R) :
    {x : R | IsOneFiveInverse a x} =
        {x : R | IsInnerInverse a x ∧ Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ a ∧
          elemRightAnnihilator (a * x) = elemRightAnnihilator a} ∧
      {x : R | IsOneFiveInverse a x} =
        {x : R | IsInnerInverse a x ∧ R ∙ (a * x) = R ∙ a ∧
          elemLeftAnnihilator (x * a) = elemLeftAnnihilator a} :=
  ⟨Set.ext fun x ↦ ((isOneFiveInverse_projector_tfae a x).out 1 2).trans
      ((isInnerInverse_rprin_rann_tfae a x (Rᵐᵒᵖ ∙ a) (elemRightAnnihilator a)).out 2 1),
    Set.ext fun x ↦ ((isOneFiveInverse_projector_tfae a x).out 1 3).trans
      ((isInnerInverse_lprin_lann_tfae a x (R ∙ a) (elemLeftAnnihilator a)).out 2 1)⟩

variable {R : Type*} [Ring R] [StarRing R]

private lemma oneThree_iff_rann {a x : R} :
    StarRing.IsOneThreeInverse a x ↔
      IsInnerInverse a x ∧ elemRightAnnihilator (a * x) = elemRightAnnihilator (star a) :=
  isOneThreeInverse_iff_eqProjector_mulLeft.trans
    ((isInnerInverse_rann_tfae a x (elemRightAnnihilator (star a))).out 2 1)
private lemma oneThree_iff_lprin {a x : R} :
    StarRing.IsOneThreeInverse a x ↔ IsInnerInverse a x ∧ R ∙ (a * x) = R ∙ (star a) :=
  isOneThreeInverse_iff_eqProjector_mulRight.trans
    ((isInnerInverse_lprin_tfae a x (R ∙ (star a))).out 2 1)
private lemma oneFour_iff_rprin {a x : R} :
    StarRing.IsOneFourInverse a x ↔ IsInnerInverse a x ∧ Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ (star a) :=
  isOneFourInverse_iff_eqProjector_mulLeft.trans
    ((isInnerInverse_rprin_tfae a x (Rᵐᵒᵖ ∙ (star a))).out 2 1)
private lemma oneFour_iff_lann {a x : R} :
    StarRing.IsOneFourInverse a x ↔
      IsInnerInverse a x ∧ elemLeftAnnihilator (x * a) = elemLeftAnnihilator (star a) :=
  isOneFourInverse_iff_eqProjector_mulRight.trans
    ((isInnerInverse_lann_tfae a x (elemLeftAnnihilator (star a))).out 2 1)
private lemma pair_iff {P₁ P₂ A B C : Prop} (h₁ : P₁ ↔ A ∧ B) (h₂ : P₂ ↔ A ∧ C) :
    P₁ ∧ P₂ ↔ A ∧ C ∧ B :=
  (and_congr h₁ h₂).trans ⟨fun ⟨⟨a, b⟩, _, c⟩ ↦ ⟨a, c, b⟩, fun ⟨a, c, b⟩ ↦ ⟨⟨a, b⟩, a, c⟩⟩

/-- Section 7.1 (`main.tex:2011`): prescribed-ideal set characterizations of $a\{1,3\}$. -/
theorem oneThreeInverse_set_eq (a : R) :
    {x : R | StarRing.IsOneThreeInverse a x} =
        {x : R | IsInnerInverse a x ∧
          elemRightAnnihilator (a * x) = elemRightAnnihilator (star a)} ∧
      {x : R | StarRing.IsOneThreeInverse a x} =
        {x : R | IsInnerInverse a x ∧ R ∙ (a * x) = R ∙ (star a)} :=
  ⟨Set.ext fun _ ↦ oneThree_iff_rann, Set.ext fun _ ↦ oneThree_iff_lprin⟩

/-- Section 7.1 (`main.tex:2012`): prescribed-ideal set characterizations of $a\{1,4\}$. -/
theorem oneFourInverse_set_eq (a : R) :
    {x : R | StarRing.IsOneFourInverse a x} =
        {x : R | IsInnerInverse a x ∧ Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ (star a)} ∧
      {x : R | StarRing.IsOneFourInverse a x} =
        {x : R | IsInnerInverse a x ∧
          elemLeftAnnihilator (x * a) = elemLeftAnnihilator (star a)} :=
  ⟨Set.ext fun _ ↦ oneFour_iff_rprin, Set.ext fun _ ↦ oneFour_iff_lann⟩

/-- Section 7.1 (`main.tex:2013–2020`): all four prescribed-ideal set characterizations of
$a\{1,3,4\}$. -/
theorem oneThreeFourInverse_set_eq (a : R) :
    {x : R | StarRing.IsOneThreeInverse a x ∧ StarRing.IsOneFourInverse a x} =
        {x : R | IsInnerInverse a x ∧ Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ (star a) ∧
          elemRightAnnihilator (a * x) = elemRightAnnihilator (star a)} ∧
      {x : R | StarRing.IsOneThreeInverse a x ∧ StarRing.IsOneFourInverse a x} =
        {x : R | IsInnerInverse a x ∧
          elemLeftAnnihilator (x * a) = elemLeftAnnihilator (star a) ∧
          elemRightAnnihilator (a * x) = elemRightAnnihilator (star a)} ∧
      {x : R | StarRing.IsOneThreeInverse a x ∧ StarRing.IsOneFourInverse a x} =
        {x : R | IsInnerInverse a x ∧ Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ (star a) ∧
          R ∙ (a * x) = R ∙ (star a)} ∧
      {x : R | StarRing.IsOneThreeInverse a x ∧ StarRing.IsOneFourInverse a x} =
        {x : R | IsInnerInverse a x ∧ R ∙ (a * x) = R ∙ (star a) ∧
          elemLeftAnnihilator (x * a) = elemLeftAnnihilator (star a)} :=
  ⟨Set.ext fun _ ↦ pair_iff oneThree_iff_rann oneFour_iff_rprin,
    Set.ext fun _ ↦ pair_iff oneThree_iff_rann oneFour_iff_lann,
    Set.ext fun _ ↦ pair_iff oneThree_iff_lprin oneFour_iff_rprin,
    Set.ext fun _ ↦ (and_congr oneThree_iff_lprin oneFour_iff_lann).trans
      ⟨fun ⟨⟨a, b⟩, _, c⟩ ↦ ⟨a, b, c⟩, fun ⟨a, b, c⟩ ↦ ⟨⟨a, b⟩, a, c⟩⟩⟩

/-- Section 7.1 (, `main.tex:2023–2031`): the four prescribed-ideal
sets for $a\{1,3,6\}$ are equal and contained in $a\{1,3,6\}$. -/
theorem oneThreeSixInverse_set_superset_and_eqs (a : R) :
    {x : R | IsInnerInverse a x ∧ Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ a ∧
        elemRightAnnihilator (a * x) = elemRightAnnihilator (star a)} ⊆
      {x : R | IsOneThreeSixInverse a x} ∧
    {x : R | IsInnerInverse a x ∧ Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ a ∧
        elemRightAnnihilator (a * x) = elemRightAnnihilator (star a)} =
      {x : R | IsInnerInverse a x ∧ elemLeftAnnihilator (x * a) = elemLeftAnnihilator a ∧
        elemRightAnnihilator (a * x) = elemRightAnnihilator (star a)} ∧
    {x : R | IsInnerInverse a x ∧ Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ a ∧
        elemRightAnnihilator (a * x) = elemRightAnnihilator (star a)} =
      {x : R | IsInnerInverse a x ∧ Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ a ∧ R ∙ (a * x) = R ∙ (star a)} ∧
    {x : R | IsInnerInverse a x ∧ Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ a ∧ R ∙ (a * x) = R ∙ (star a)} =
      {x : R | IsInnerInverse a x ∧ R ∙ (a * x) = R ∙ (star a) ∧
        elemLeftAnnihilator (x * a) = elemLeftAnnihilator a} := by
  have h13 (x : R) := (oneThree_iff_rann (a := a) (x := x)).symm.trans oneThree_iff_lprin
  have hxa (x : R) (hx : IsInnerInverse a x) :=
    hx.isIdempotentElem_mul_left.isVonNeumannRegularElem.span_right_eq_iff_leftAnnihilator_eq
      hx.isVonNeumannRegularElem
  refine ⟨fun x hx ↦ ?_, Set.ext fun x ↦ ?_, Set.ext fun x ↦ ?_, Set.ext fun x ↦ ?_⟩
  · rcases ((isInnerInverse_rprin_rann_tfae a x (Rᵐᵒᵖ ∙ a)
      (elemRightAnnihilator (star a))).out 1 2).mp hx with ⟨hax, hxa'⟩
    exact isOneThreeSixInverse_of_eqProjector_mulLeft_mulLeft hax hxa'
  · exact ⟨fun ⟨hx, s, r⟩ ↦ ⟨hx, (hxa x hx).mp s, r⟩, fun ⟨hx, l, r⟩ ↦ ⟨hx, (hxa x hx).mpr l, r⟩⟩
  · exact ⟨fun ⟨hx, s, r⟩ ↦ ⟨hx, s, ((h13 x).mp ⟨hx, r⟩).2⟩,
      fun ⟨hx, s, l⟩ ↦ ⟨hx, s, ((h13 x).mpr ⟨hx, l⟩).2⟩⟩
  · exact ⟨fun ⟨hx, s, l⟩ ↦ ⟨hx, l, (hxa x hx).mp s⟩, fun ⟨hx, l, la⟩ ↦ ⟨hx, (hxa x hx).mpr la, l⟩⟩

/-- Section 7.1 (`main.tex:2032–2039`): the four prescribed-ideal sets for $a\{1,4,8\}$ are equal
and contained in $a\{1,4,8\}$. -/
theorem oneFourEightInverse_set_superset_and_eqs (a : R) :
    {x : R | IsInnerInverse a x ∧ Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ (star a) ∧
        elemRightAnnihilator (a * x) = elemRightAnnihilator a} ⊆
      {x : R | IsOneFourEightInverse a x} ∧
    {x : R | IsInnerInverse a x ∧ Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ (star a) ∧
        elemRightAnnihilator (a * x) = elemRightAnnihilator a} =
      {x : R | IsInnerInverse a x ∧ elemLeftAnnihilator (x * a) = elemLeftAnnihilator (star a) ∧
        elemRightAnnihilator (a * x) = elemRightAnnihilator a} ∧
    {x : R | IsInnerInverse a x ∧ Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ (star a) ∧
        elemRightAnnihilator (a * x) = elemRightAnnihilator a} =
      {x : R | IsInnerInverse a x ∧ Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ (star a) ∧ R ∙ (a * x) = R ∙ a} ∧
    {x : R | IsInnerInverse a x ∧ Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ (star a) ∧ R ∙ (a * x) = R ∙ a} =
      {x : R | IsInnerInverse a x ∧ R ∙ (a * x) = R ∙ a ∧
        elemLeftAnnihilator (x * a) = elemLeftAnnihilator (star a)} := by
  have h14 (x : R) := (oneFour_iff_rprin (a := a) (x := x)).symm.trans oneFour_iff_lann
  have hax (x : R) (hx : IsInnerInverse a x) :=
    hx.isIdempotentElem_mul_right.isVonNeumannRegularElem.span_left_eq_iff_rightAnnihilator_eq
      hx.isVonNeumannRegularElem
  refine ⟨fun x hx ↦ ?_, Set.ext fun x ↦ ?_, Set.ext fun x ↦ ?_, Set.ext fun x ↦ ?_⟩
  · rcases ((isInnerInverse_rprin_rann_tfae a x (Rᵐᵒᵖ ∙ (star a))
      (elemRightAnnihilator a)).out 1 2).mp hx with ⟨hax', hxa⟩
    exact isOneFourEightInverse_of_eqProjector_mulLeft_mulLeft hax' hxa
  · exact ⟨fun ⟨hx, s, r⟩ ↦ ⟨hx, ((h14 x).mp ⟨hx, s⟩).2, r⟩,
      fun ⟨hx, l, r⟩ ↦ ⟨hx, ((h14 x).mpr ⟨hx, l⟩).2, r⟩⟩
  · exact ⟨fun ⟨hx, s, r⟩ ↦ ⟨hx, s, (hax x hx).mpr r⟩, fun ⟨hx, s, l⟩ ↦ ⟨hx, s, (hax x hx).mp l⟩⟩
  · exact ⟨fun ⟨hx, s, l⟩ ↦ ⟨hx, l, ((h14 x).mp ⟨hx, s⟩).2⟩,
      fun ⟨hx, l, la⟩ ↦ ⟨hx, ((h14 x).mpr ⟨hx, la⟩).2, l⟩⟩

/-- Section 7.1 (`main.tex:2042–2043`): for `x ∈ a{1,3,6}`, $a\mathcal{R} \subseteq xa\mathcal{R}$
and $\mathrm{rann}(ax) = \mathrm{rann}(x^* a^*) = \mathrm{rann}(a^*)$. -/
theorem IsOneThreeSixInverse.span_right_le_and_rightAnnihilator_eq {a x : R}
    (hx : IsOneThreeSixInverse a x) :
    Rᵐᵒᵖ ∙ a ≤ Rᵐᵒᵖ ∙ (x * a) ∧
      elemRightAnnihilator (a * x) = elemRightAnnihilator (star x * star a) ∧
      elemRightAnnihilator (star x * star a) = elemRightAnnihilator (star a) := by
  rcases isOneThreeSixInverse_iff.mp hx with ⟨h1, h3, h6⟩
  have h13 : StarRing.IsOneThreeInverse a x := StarRing.isOneThreeInverse_iff.mpr ⟨h1, h3⟩
  have hmul : a * x = star x * star a := by rw [← star_mul a x, h3]
  exact ⟨span_singleton_right_le_iff.mpr ⟨a, by rw [mul_assoc, ← sq, h6]⟩,
    congrArg elemRightAnnihilator hmul, hmul ▸ oneThree_rightAnnihilator_eq h13⟩

/-- Section 7.1 (`main.tex:2044–2046`): equality holds in `(7.1)` iff every `x ∈ a{1,3,6}`
satisfies $xa\mathcal{R} = a\mathcal{R}$. -/
theorem oneThreeSixInverse_set_eq_iff_forall_span_right_eq (a : R) :
    {x : R | IsOneThreeSixInverse a x} =
        {x : R | IsInnerInverse a x ∧ Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ a ∧
          elemRightAnnihilator (a * x) = elemRightAnnihilator (star a)} ↔
      ∀ x : R, IsOneThreeSixInverse a x → Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ a :=
  ⟨fun heq x hx ↦ ((Set.ext_iff.mp heq x).mp hx).2.1, fun h ↦ Set.Subset.antisymm
    (fun x hx ↦ ⟨hx.isOneThreeInverse.isInnerInverse, h x hx,
      oneThree_rightAnnihilator_eq hx.isOneThreeInverse⟩)
    (oneThreeSixInverse_set_superset_and_eqs a).1⟩

/-- Dual of `IsOneThreeSixInverse.span_right_le_and_rightAnnihilator_eq` for `x ∈ a{1,4,8}`. -/
theorem IsOneFourEightInverse.span_left_le_and_leftAnnihilator_eq {a x : R}
    (hx : IsOneFourEightInverse a x) :
    R ∙ a ≤ R ∙ (a * x) ∧
      elemLeftAnnihilator (x * a) = elemLeftAnnihilator (star a * star x) ∧
      elemLeftAnnihilator (star a * star x) = elemLeftAnnihilator (star a) := by
  rcases isOneFourEightInverse_iff.mp hx with ⟨h1, h4, h8⟩
  have h14 : StarRing.IsOneFourInverse a x := StarRing.isOneFourInverse_iff.mpr ⟨h1, h4⟩
  have hmul : x * a = star a * star x := by rw [← star_mul x a, h4]
  exact ⟨span_singleton_left_le_iff.mpr ⟨a, by rw [← mul_assoc, ← sq, h8]⟩,
    congrArg elemLeftAnnihilator hmul, hmul ▸ oneFour_leftAnnihilator_eq h14⟩

/-- Dual characterization of equality in the `a{1,4,8}` prescribed-ideal inclusion. -/
theorem oneFourEightInverse_set_eq_iff_forall_span_left_eq (a : R) :
    {x : R | IsOneFourEightInverse a x} =
        {x : R | IsInnerInverse a x ∧ Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ (star a) ∧
          elemRightAnnihilator (a * x) = elemRightAnnihilator a} ↔
      ∀ x : R, IsOneFourEightInverse a x → R ∙ (a * x) = R ∙ a := by
  have heq3 := (oneFourEightInverse_set_superset_and_eqs a).2.2.1
  rw [heq3]
  refine ⟨fun heq x hx ↦ ((Set.ext_iff.mp heq x).mp hx).2.2, fun h ↦ ?_⟩
  refine Set.Subset.antisymm (fun x hx ↦ ⟨hx.isOneFourInverse.isInnerInverse,
    oneFour_span_right_eq hx.isOneFourInverse, h x hx⟩) ?_
  rw [← heq3]; exact (oneFourEightInverse_set_superset_and_eqs a).1

/-- Section 7.1 (`main.tex:2071–2075`): prescribed-ideal set characterizations of $a\{1,3,7\}$. -/
theorem oneThreeSevenInverse_set_eq (a : R) :
    {x : R | IsOneThreeSevenInverse a x} =
        {x : R | IsInnerInverse a x ∧
          elemRightAnnihilator (a * x) = elemRightAnnihilator (star a) ∧ x ∈ Rᵐᵒᵖ ∙ a} ∧
      {x : R | IsOneThreeSevenInverse a x} =
        {x : R | IsInnerInverse a x ∧ R ∙ (a * x) = R ∙ (star a) ∧
          elemLeftAnnihilator a ≤ elemLeftAnnihilator x} :=
  ⟨Set.ext fun x ↦ ((isOneThreeSevenInverse_projector_tfae a x).out 1 2).trans
      ((and_congr_left' (isOneThreeInverse_iff_eqProjector_mulLeft.symm.trans
        oneThree_iff_rann)).trans and_assoc),
    Set.ext fun x ↦ ((isOneThreeSevenInverse_projector_tfae a x).out 1 3).trans
      ((and_congr_left' (isOneThreeInverse_iff_eqProjector_mulRight.symm.trans
        oneThree_iff_lprin)).trans and_assoc)⟩

/-- Section 7.1 (`main.tex:2076–2080`): prescribed-ideal set characterizations of $a\{1,4,9\}$. -/
theorem oneFourNineInverse_set_eq (a : R) :
    {x : R | IsOneFourNineInverse a x} =
        {x : R | IsInnerInverse a x ∧ Rᵐᵒᵖ ∙ (x * a) = Rᵐᵒᵖ ∙ (star a) ∧
          elemRightAnnihilator a ≤ elemRightAnnihilator x} ∧
      {x : R | IsOneFourNineInverse a x} =
        {x : R | IsInnerInverse a x ∧
          elemLeftAnnihilator (x * a) = elemLeftAnnihilator (star a) ∧ x ∈ R ∙ a} :=
  ⟨Set.ext fun x ↦ ((isOneFourNineInverse_projector_tfae a x).out 1 2).trans
      ((and_congr_left' (isOneFourInverse_iff_eqProjector_mulLeft.symm.trans
        oneFour_iff_rprin)).trans and_assoc),
    Set.ext fun x ↦ ((isOneFourNineInverse_projector_tfae a x).out 1 3).trans
      ((and_congr_left' (isOneFourInverse_iff_eqProjector_mulRight.symm.trans
        oneFour_iff_lann)).trans and_assoc)⟩

end PrescribedIdealSets

/-! ### Finite complex matrices: equality in `(7.1)` (`main.tex:2047–2052`) -/

section FiniteComplexMatrixEquality

private lemma range_eq_of_le_of_ker_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {f g : V →ₗ[ℂ] V} (hle : LinearMap.range f ≤ LinearMap.range g)
    (hker : LinearMap.ker g = LinearMap.ker f) : LinearMap.range g = LinearMap.range f := by
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker g
  rw [hker] at h2
  exact (Submodule.eq_of_le_of_finrank_eq hle (Nat.add_right_cancel (h1.trans h2.symm))).symm

/-- Section 7.1 (`main.tex:2047–2051`, column-space form): $\mathrm{R}(XA) = \mathrm{R}(A)$ for
$X \in A\{1,3,6\}$ in $\mathbb{C}^{n \times n}$. -/
theorem IsOneThreeSixInverse.range_toLin'_eq_matrix {n : ℕ} {A X : Matrix (Fin n) (Fin n) ℂ}
    (hX : IsOneThreeSixInverse A X) :
    LinearMap.range (Matrix.toLin' (X * A)) = LinearMap.range (Matrix.toLin' A) := by
  rcases isOneThreeSixInverse_iff.mp hX with ⟨h1, _, h6⟩
  refine range_eq_of_le_of_ker_eq (fun _ ⟨v, hv⟩ ↦ ⟨Matrix.toLin' A v, ?_⟩) ?_
  · rw [← hv, ← Matrix.toLin'_mul_apply, mul_assoc, ← sq, h6]
  · ext v; simp only [LinearMap.mem_ker]
    refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [Matrix.toLin'_mul_apply, hv, map_zero]⟩
    rw [← h1, mul_assoc, Matrix.toLin'_mul_apply, hv, map_zero]

/-- Section 7.1 (`main.tex:2047–2052`, right-ideal form): $XA \cdot \mathbb{C}^{n \times n} =
A \cdot \mathbb{C}^{n \times n}$ for $X \in A\{1,3,6\}$. -/
theorem IsOneThreeSixInverse.span_right_eq_matrix {n : ℕ} {A X : Matrix (Fin n) (Fin n) ℂ}
    (hX : IsOneThreeSixInverse A X) :
    (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ ∙ (X * A) = (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ ∙ A := by
  have hann := Ring.rightAnnihilator_mul_of_isInnerInverse hX.isOneThreeInverse.isInnerInverse
  have hker : LinearMap.ker (LinearMap.mulLeft ℂ (X * A)) = LinearMap.ker (LinearMap.mulLeft ℂ A) :=
    by ext Y; simpa only [LinearMap.mem_ker, LinearMap.mulLeft_apply,
      ← Ring.mem_rightAnnihilator_iff] using SetLike.ext_iff.mp hann Y
  have h6 := (isOneThreeSixInverse_iff.mp hX).2.2
  have heq := range_eq_of_le_of_ker_eq (fun _ ⟨Y, hY⟩ ↦ ⟨A * Y, by
    dsimp only [LinearMap.mulLeft_apply] at hY ⊢
    rw [← hY, ← mul_assoc (X * A) A Y, mul_assoc X A A, ← sq, h6]⟩) hker
  ext Y
  simpa only [mem_span_singleton_right_iff, LinearMap.mem_range, LinearMap.mulLeft_apply] using
    SetLike.ext_iff.mp heq Y

/-- Section 7.1 (`main.tex:2051–2052`): equality holds in `(7.1)` for `Matrix (Fin n) (Fin n) ℂ`. -/
theorem oneThreeSixInverse_set_eq_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    {X : Matrix (Fin n) (Fin n) ℂ | IsOneThreeSixInverse A X} =
      {X : Matrix (Fin n) (Fin n) ℂ | IsInnerInverse A X ∧
        (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ ∙ (X * A) = (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ ∙ A ∧
        elemRightAnnihilator (A * X) = elemRightAnnihilator (star A)} :=
  (oneThreeSixInverse_set_eq_iff_forall_span_right_eq A).mpr fun _ hX ↦ hX.span_right_eq_matrix

/-- Dual principal-left-ideal equality for $X \in A\{1,4,8\}$ in `Matrix (Fin n) (Fin n) ℂ`. -/
theorem IsOneFourEightInverse.span_left_eq_matrix {n : ℕ} {A X : Matrix (Fin n) (Fin n) ℂ}
    (hX : IsOneFourEightInverse A X) :
    Matrix (Fin n) (Fin n) ℂ ∙ (A * X) = Matrix (Fin n) (Fin n) ℂ ∙ A := by
  have hann := Ring.leftAnnihilator_mul_of_isInnerInverse hX.isOneFourInverse.isInnerInverse
  have hker : LinearMap.ker (LinearMap.mulRight ℂ (A * X)) =
      LinearMap.ker (LinearMap.mulRight ℂ A) := by
    ext Y; simpa only [LinearMap.mem_ker, LinearMap.mulRight_apply,
      ← Ring.mem_leftAnnihilator_iff] using SetLike.ext_iff.mp hann Y
  have h8 := (isOneFourEightInverse_iff.mp hX).2.2
  have heq := range_eq_of_le_of_ker_eq (fun _ ⟨Y, hY⟩ ↦ ⟨Y * A, by
    dsimp only [LinearMap.mulRight_apply] at hY ⊢
    rw [← hY, mul_assoc Y A (A * X), ← mul_assoc A A X, ← sq, h8]⟩) hker
  ext Y
  simpa only [mem_span_singleton_left_iff, LinearMap.mem_range, LinearMap.mulRight_apply] using
    SetLike.ext_iff.mp heq Y

/-- Dual equality for $A\{1,4,8\}$ on `Matrix (Fin n) (Fin n) ℂ` (`main.tex:2066–2067`). -/
theorem oneFourEightInverse_set_eq_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    {X : Matrix (Fin n) (Fin n) ℂ | IsOneFourEightInverse A X} =
      {X : Matrix (Fin n) (Fin n) ℂ | IsInnerInverse A X ∧
        (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ ∙ (X * A) = (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ ∙ (star A) ∧
        elemRightAnnihilator (A * X) = elemRightAnnihilator A} :=
  (oneFourEightInverse_set_eq_iff_forall_span_left_eq A).mpr fun _ hX ↦ hX.span_left_eq_matrix

end FiniteComplexMatrixEquality

/-! ### Bounded shift operators on $\ell^2(\mathbb{N})$ (`main.tex:2052–2067`, `2387–2393`) -/

section HilbertShiftExamples

/-- Unilateral right shift $A(x_0, x_1, \dots) = (0, x_0, x_1, \dots)$ on $\ell^2(\mathbb{N})$. -/
noncomputable def rightShiftOp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.rightShift.toContinuousLinearMap
/-- Definitional unfolding of `rightShiftOp`. -/
theorem rightShiftOp_def : rightShiftOp = lp.rightShift.toContinuousLinearMap := (rfl)
/-- Coordinate $0$ of `rightShiftOp x` is $0$. -/
@[simp, grind =] theorem rightShiftOp_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    rightShiftOp x 0 = 0 := lp.rightShift_apply_zero x
/-- Coordinate $n + 1$ of `rightShiftOp x` equals $x_n$. -/
@[simp, grind =] theorem rightShiftOp_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    rightShiftOp x (n + 1) = x n := lp.rightShift_apply_succ x n

/-- Unilateral left shift $X = A^*$ on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
noncomputable def leftShiftOp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  star rightShiftOp
/-- Definitional unfolding of `leftShiftOp`. -/
theorem leftShiftOp_def : leftShiftOp = star rightShiftOp := (rfl)
/-- Adjoint of `leftShiftOp` equals `rightShiftOp`. -/
@[simp, grind =] theorem star_leftShiftOp : star leftShiftOp = rightShiftOp :=
  star_star rightShiftOp

private lemma inner_single_one_left (n : ℕ) (u : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪lp.single 2 n (1 : ℂ), u⟫_ℂ = u n := by
  rw [lp.inner_eq_tsum, tsum_eq_single n]; · simp
  intro i hi; simp [lp.single_apply, hi]
private lemma rightShiftOp_single (n : ℕ) :
    rightShiftOp (lp.single 2 n (1 : ℂ)) = lp.single 2 (n + 1) (1 : ℂ) := by
  ext (_ | k); · simp [lp.single_apply]
  by_cases h : k = n <;> simp [lp.single_apply, h]

/-- Coordinate $n$ of `leftShiftOp x` equals $x_{n + 1}$ (`main.tex:2061–2062`). -/
@[simp, grind =] theorem leftShiftOp_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    leftShiftOp x n = x (n + 1) := by
  calc leftShiftOp x n = ⟪lp.single 2 n (1 : ℂ), leftShiftOp x⟫_ℂ :=
        (inner_single_one_left n _).symm
    _ = ⟪rightShiftOp (lp.single 2 n (1 : ℂ)), x⟫_ℂ := by
        rw [leftShiftOp_def, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪lp.single 2 (n + 1) (1 : ℂ), x⟫_ℂ := by rw [rightShiftOp_single]
    _ = x (n + 1) := inner_single_one_left (n + 1) x

/-- Product `leftShiftOp * rightShiftOp` is the identity operator on $\ell^2(\mathbb{N})$. -/
@[simp] theorem leftShiftOp_mul_rightShiftOp : leftShiftOp * rightShiftOp = 1 := by
  ext x n; simp [ContinuousLinearMap.mul_def]
/-- `rightShiftOp * leftShiftOp` is self-adjoint. -/
theorem isSelfAdjoint_rightShiftOp_mul_leftShiftOp :
    IsSelfAdjoint (rightShiftOp * leftShiftOp) := by
  rw [isSelfAdjoint_iff, star_mul, star_leftShiftOp, ← leftShiftOp_def]

/-- Section 7.1 (`main.tex:2063–2064`): `leftShiftOp ∈ rightShiftOp{1,3,6}`. -/
theorem isOneThreeSixInverse_rightShiftOp_leftShiftOp :
    IsOneThreeSixInverse rightShiftOp leftShiftOp := by
  rw [isOneThreeSixInverse_iff]
  exact ⟨by rw [mul_assoc, leftShiftOp_mul_rightShiftOp, mul_one],
    isSelfAdjoint_rightShiftOp_mul_leftShiftOp.star_eq,
    by rw [sq, ← mul_assoc, leftShiftOp_mul_rightShiftOp, one_mul]⟩

/-- Section 7.1 (`main.tex:2064–2065`): $\mathrm{R}(A) \varsubsetneq \mathrm{R}(XA) =
\ell^2(\mathbb{N})$ for $A = \mathrm{rightShiftOp}$ and $X = \mathrm{leftShiftOp}$. -/
theorem range_rightShiftOp_ssubset_mul :
    LinearMap.range rightShiftOp.toLinearMap <
      LinearMap.range (leftShiftOp * rightShiftOp).toLinearMap ∧
    LinearMap.range (leftShiftOp * rightShiftOp).toLinearMap = ⊤ := by
  have htop : LinearMap.range (leftShiftOp * rightShiftOp).toLinearMap = ⊤ := by
    rw [leftShiftOp_mul_rightShiftOp]; exact LinearMap.range_eq_top.mpr fun x ↦ ⟨x, rfl⟩
  refine ⟨htop.symm ▸ lt_top_iff_ne_top.mpr fun h ↦ ?_, htop⟩
  rcases LinearMap.mem_range.mp (h ▸ Submodule.mem_top : lp.single 2 0 (1 : ℂ) ∈ _) with ⟨y, hy⟩
  have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) hy; simp at h0

/-- Principal-right-ideal strict inclusion $A\mathcal{R} \varsubsetneq XA\mathcal{R}$ in
$\mathcal{B}(\ell^2(\mathbb{N}))$ (`main.tex:2064–2066`). -/
theorem span_right_rightShiftOp_lt_mul :
    (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)ᵐᵒᵖ ∙ rightShiftOp <
      (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)ᵐᵒᵖ ∙ (leftShiftOp * rightShiftOp) := by
  let B := lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2
  refine lt_of_le_of_ne
    isOneThreeSixInverse_rightShiftOp_leftShiftOp.span_right_le_and_rightAnnihilator_eq.1 fun h ↦ ?_
  have h1 : (1 : B) ∈ Bᵐᵒᵖ ∙ rightShiftOp := by
    rw [h, leftShiftOp_mul_rightShiftOp]; exact Submodule.subset_span rfl
  rcases mem_span_singleton_right_iff.mp h1 with ⟨T, hT⟩
  have h0 : rightShiftOp (T (lp.single 2 0 (1 : ℂ))) = lp.single 2 0 (1 : ℂ) := by
    simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun hT (lp.single 2 0 (1 : ℂ))
  have h0' := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) h0
  simp at h0'

/-- Section 7.1 (`main.tex:2065–2066`): strict inclusion holds in `(7.1)` for `rightShiftOp`. -/
theorem oneThreeSixInverse_set_ssubset_rightShiftOp :
    {T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 |
        IsInnerInverse rightShiftOp T ∧
        (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)ᵐᵒᵖ ∙ (T * rightShiftOp) =
          (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)ᵐᵒᵖ ∙ rightShiftOp ∧
        elemRightAnnihilator (rightShiftOp * T) = elemRightAnnihilator (star rightShiftOp)} ⊂
      {T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 |
        IsOneThreeSixInverse rightShiftOp T} :=
  Set.ssubset_iff_subset_ne.mpr ⟨(oneThreeSixInverse_set_superset_and_eqs rightShiftOp).1,
    fun heq ↦ span_right_rightShiftOp_lt_mul.ne
      (((oneThreeSixInverse_set_eq_iff_forall_span_right_eq rightShiftOp).mp heq.symm) leftShiftOp
        isOneThreeSixInverse_rightShiftOp_leftShiftOp).symm⟩

/-- Dual shift membership (`main.tex:2066–2067`): `rightShiftOp ∈ leftShiftOp{1,4,8}`. -/
theorem isOneFourEightInverse_leftShiftOp_rightShiftOp :
    IsOneFourEightInverse leftShiftOp rightShiftOp := by
  rw [isOneFourEightInverse_iff]
  exact ⟨by rw [leftShiftOp_mul_rightShiftOp, one_mul],
    isSelfAdjoint_rightShiftOp_mul_leftShiftOp.star_eq,
    by rw [sq, mul_assoc, leftShiftOp_mul_rightShiftOp, mul_one]⟩

/-- Principal-left-ideal strict inclusion $\mathcal{R}A \varsubsetneq \mathcal{R}AX$ for
$A = \mathrm{leftShiftOp}$ and $X = \mathrm{rightShiftOp}$. -/
theorem span_left_leftShiftOp_lt_mul :
    (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∙ leftShiftOp <
      (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∙ (leftShiftOp * rightShiftOp) := by
  let B := lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2
  refine lt_of_le_of_ne
    isOneFourEightInverse_leftShiftOp_rightShiftOp.span_left_le_and_leftAnnihilator_eq.1 fun h ↦ ?_
  have h1 : (1 : B) ∈ B ∙ leftShiftOp := by
    rw [h, leftShiftOp_mul_rightShiftOp]; exact Submodule.subset_span rfl
  rcases mem_span_singleton_left_iff.mp h1 with ⟨T, hT⟩
  have h0e : leftShiftOp (lp.single 2 0 (1 : ℂ)) = 0 := by ext n; simp [lp.single_apply]
  have h0 := congrArg (fun S : B ↦ S (lp.single 2 0 (1 : ℂ)) 0) hT
  simp [h0e] at h0

/-- Dual strict inclusion for `leftShiftOp{1,4,8}` (`main.tex:2066–2067`). -/
theorem oneFourEightInverse_set_ssubset_leftShiftOp :
    {T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 |
        IsInnerInverse leftShiftOp T ∧
        (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)ᵐᵒᵖ ∙ (T * leftShiftOp) =
          (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)ᵐᵒᵖ ∙ (star leftShiftOp) ∧
        elemRightAnnihilator (leftShiftOp * T) = elemRightAnnihilator leftShiftOp} ⊂
      {T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 |
        IsOneFourEightInverse leftShiftOp T} :=
  Set.ssubset_iff_subset_ne.mpr ⟨(oneFourEightInverse_set_superset_and_eqs leftShiftOp).1,
    fun heq ↦ span_left_leftShiftOp_lt_mul.ne
      (((oneFourEightInverse_set_eq_iff_forall_span_left_eq leftShiftOp).mp heq.symm) rightShiftOp
        isOneFourEightInverse_leftShiftOp_rightShiftOp).symm⟩

/-- `rightShiftOp` is a `{1,3,7}`-inverse of `leftShiftOp` in $\mathcal{B}(\ell^2(\mathbb{N}))$. -/
theorem isOneThreeSevenInverse_leftShiftOp_rightShiftOp :
    IsOneThreeSevenInverse leftShiftOp rightShiftOp := by
  rw [isOneThreeSevenInverse_iff]
  exact ⟨by rw [leftShiftOp_mul_rightShiftOp, one_mul],
    by rw [leftShiftOp_mul_rightShiftOp, star_one],
    by rw [sq, ← mul_assoc, leftShiftOp_mul_rightShiftOp, one_mul]⟩

/-- `leftShiftOp` has no core inverse in $\mathcal{B}(\ell^2(\mathbb{N}))$. -/
theorem not_isCoreInvertible_leftShiftOp : ¬ StarRing.IsCoreInvertible leftShiftOp := by
  rintro ⟨Y, hY⟩
  have hsq : (leftShiftOp ^ 2) (lp.single 2 1 (1 : ℂ)) = 0 := by
    ext n; simp [sq, ContinuousLinearMap.mul_def, lp.single_apply]
  have h0 := congrArg (fun S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
    S (lp.single 2 1 (1 : ℂ)) 0) (StarRing.isCoreInverseOf_iff.mp hY).2.2.2.1
  simp [ContinuousLinearMap.mul_def, hsq] at h0

/-- `rightShiftOp` is not a core inverse of `leftShiftOp`. -/
theorem not_isCoreInverseOf_leftShiftOp_rightShiftOp :
    ¬ StarRing.IsCoreInverseOf leftShiftOp rightShiftOp :=
  fun h ↦ not_isCoreInvertible_leftShiftOp h.isCoreInvertible

/-- Rakić–Dinčić–Djordjević Remark 3.1 witness (`main.tex:2387–2392`) on
$\mathcal{B}(\ell^2(\mathbb{N}))$: $AX = 1 = P_{\mathrm{R}(A)}$,
$\mathrm{R}(X) \subseteq \mathrm{R}(A)$, and `X ∈ A{1,3,7}`, yet $X \neq A^{\core}$. -/
theorem leftShiftOp_rightShiftOp_core_counterexample :
    leftShiftOp * rightShiftOp = 1 ∧
      LinearMap.range leftShiftOp.toLinearMap = ⊤ ∧
      LinearMap.range rightShiftOp.toLinearMap ≤ LinearMap.range leftShiftOp.toLinearMap ∧
      IsOneThreeSevenInverse leftShiftOp rightShiftOp ∧
      EqProjector (mulLeft (leftShiftOp * rightShiftOp))
        ((lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)ᵐᵒᵖ ∙ leftShiftOp).toAddSubgroup
        (elemRightAnnihilator (star leftShiftOp)).toAddSubgroup ∧
      (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)ᵐᵒᵖ ∙ rightShiftOp ≤
        (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)ᵐᵒᵖ ∙ leftShiftOp ∧
      ¬ StarRing.IsCoreInverseOf leftShiftOp rightShiftOp ∧
      ¬ StarRing.IsCoreInvertible leftShiftOp := by
  have h137 := isOneThreeSevenInverse_leftShiftOp_rightShiftOp
  have h2 := ((isOneThreeSevenInverse_projector_tfae leftShiftOp rightShiftOp).out 1 2).mp h137
  have htop : LinearMap.range leftShiftOp.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr fun x ↦ ⟨rightShiftOp x, by
      simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun leftShiftOp_mul_rightShiftOp x⟩
  exact ⟨leftShiftOp_mul_rightShiftOp, htop, htop.symm ▸ le_top, h137, h2.1,
    (Submodule.span_singleton_le_iff_mem _ _).mpr h2.2,
    not_isCoreInverseOf_leftShiftOp_rightShiftOp, not_isCoreInvertible_leftShiftOp⟩

/-- `leftShiftOp` is a `{1,4,9}`-inverse of `rightShiftOp` in $\mathcal{B}(\ell^2(\mathbb{N}))$. -/
theorem isOneFourNineInverse_rightShiftOp_leftShiftOp :
    IsOneFourNineInverse rightShiftOp leftShiftOp := by
  rw [isOneFourNineInverse_iff]
  exact ⟨by rw [mul_assoc, leftShiftOp_mul_rightShiftOp, mul_one],
    by rw [leftShiftOp_mul_rightShiftOp, star_one],
    by rw [sq, mul_assoc, leftShiftOp_mul_rightShiftOp, mul_one]⟩

/-- `rightShiftOp` has no dual core inverse in $\mathcal{B}(\ell^2(\mathbb{N}))$. -/
theorem not_isDualCoreInvertible_rightShiftOp : ¬ StarRing.IsDualCoreInvertible rightShiftOp := by
  rw [StarRing.isDualCoreInvertible_iff_isCoreInvertible_star, ← leftShiftOp_def]
  exact not_isCoreInvertible_leftShiftOp

/-- `leftShiftOp` is not a dual core inverse of `rightShiftOp`. -/
theorem not_isDualCoreInverseOf_rightShiftOp_leftShiftOp :
    ¬ StarRing.IsDualCoreInverseOf rightShiftOp leftShiftOp :=
  fun h ↦ not_isDualCoreInvertible_rightShiftOp h.isDualCoreInvertible

/-- Dual Rakić–Dinčić–Djordjević Remark 3.1 witness (`main.tex:2393`) on
$\mathcal{B}(\ell^2(\mathbb{N}))$: $XA = 1 = P_{\mathrm{R}(A^*)}$,
$\mathrm{R}(X) \subseteq \mathrm{R}(A^*)$, and `X ∈ A{1,4,9}`, yet $X \neq A_{\core}$. -/
theorem rightShiftOp_leftShiftOp_dualCore_counterexample :
    leftShiftOp * rightShiftOp = 1 ∧
      LinearMap.range (star rightShiftOp).toLinearMap = ⊤ ∧
      LinearMap.range leftShiftOp.toLinearMap ≤
        LinearMap.range (star rightShiftOp).toLinearMap ∧
      IsOneFourNineInverse rightShiftOp leftShiftOp ∧
      EqProjector (mulRight (leftShiftOp * rightShiftOp))
        ((lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∙ rightShiftOp).toAddSubgroup
        (elemLeftAnnihilator (star rightShiftOp)).toAddSubgroup ∧
      (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∙ leftShiftOp ≤
        (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∙ rightShiftOp ∧
      ¬ StarRing.IsDualCoreInverseOf rightShiftOp leftShiftOp ∧
      ¬ StarRing.IsDualCoreInvertible rightShiftOp := by
  have h149 := isOneFourNineInverse_rightShiftOp_leftShiftOp
  have h3 := ((isOneFourNineInverse_projector_tfae rightShiftOp leftShiftOp).out 1 3).mp h149
  have htop : LinearMap.range (star rightShiftOp).toLinearMap = ⊤ := by
    rw [← leftShiftOp_def]; exact leftShiftOp_rightShiftOp_core_counterexample.2.1
  exact ⟨leftShiftOp_mul_rightShiftOp, htop, htop.symm ▸ le_top, h149, h3.1,
    (Submodule.span_singleton_le_iff_mem _ _).mpr h3.2,
    not_isDualCoreInverseOf_rightShiftOp_leftShiftOp, not_isDualCoreInvertible_rightShiftOp⟩

end HilbertShiftExamples

/-! ### Counterexamples to the swapped `(3)`/`(4)` display (`main.tex:124–131`) -/

section Eq34SwapCounterexamples

/-- Counterexample refuting  (`main.tex:1893–1903`) if equation
`(3)` is read literally as $(xa)^* = xa$ from the swapped display (`main.tex:125`): in
$M_2(\mathbb{R})$, $a = E_{1,2}$ and $x = E_{1,1} + E_{2,1}$ satisfy $x \in a\{1\}$,
$(ax)^* = ax$ (so $x \in a\{1,3\}$ under the standard numbering and
$\varphi_{ax} = \rho_{a\mathcal{R}, \mathrm{rann}(a^*)}$), yet $(xa)^* \neq xa$. -/
theorem exists_matrix_eqProjector_oneThree_not_star_mul_left :
    ∃ a x : Matrix (Fin 2) (Fin 2) ℝ,
      IsInnerInverse a x ∧
        StarRing.IsOneThreeInverse a x ∧
        EqProjector (mulLeft (a * x))
          (Submodule.span (Matrix (Fin 2) (Fin 2) ℝ)ᵐᵒᵖ ({a} : Set _)).toAddSubgroup
          (elemRightAnnihilator (star a)).toAddSubgroup ∧
        star (x * a) ≠ x * a := by
  let a : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let x : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then 1 else 0
  have hinner : a * x * a = a := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, x, Matrix.mul_apply]
  have hstar : star (a * x) = a * x := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, x, Matrix.mul_apply]
  have h13 : StarRing.IsOneThreeInverse a x := StarRing.isOneThreeInverse_iff.mpr ⟨hinner, hstar⟩
  have hne : star (x * a) ≠ x * a := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [a, x, Matrix.mul_apply] at h01
  exact ⟨a, x, isInnerInverse_iff.mpr hinner, h13,
    isOneThreeInverse_iff_eqProjector_mulLeft.mp h13, hne⟩

/-- Counterexample refuting  (`main.tex:1918–1927`) if equation
`(4)` is read literally as $(ax)^* = ax$ from the swapped display (`main.tex:130`): in
$M_2(\mathbb{R})$, $a = E_{2,1}$ and $x = E_{1,1} + E_{1,2}$ satisfy $x \in a\{1\}$,
$(xa)^* = xa$ (so $x \in a\{1,4\}$ under the standard numbering and
$\varphi_{xa} = \rho_{a^*\mathcal{R}, \mathrm{rann}(a)}$), yet $(ax)^* \neq ax$. -/
theorem exists_matrix_eqProjector_oneFour_not_star_mul_right :
    ∃ a x : Matrix (Fin 2) (Fin 2) ℝ,
      IsInnerInverse a x ∧
        StarRing.IsOneFourInverse a x ∧
        EqProjector (mulLeft (x * a))
          (Submodule.span (Matrix (Fin 2) (Fin 2) ℝ)ᵐᵒᵖ ({star a} : Set _)).toAddSubgroup
          (elemRightAnnihilator a).toAddSubgroup ∧
        star (a * x) ≠ a * x := by
  let a : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let x : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 then 1 else 0
  have hinner : a * x * a = a := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, x, Matrix.mul_apply]
  have hstar : star (x * a) = x * a := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, x, Matrix.mul_apply]
  have h14 : StarRing.IsOneFourInverse a x := StarRing.isOneFourInverse_iff.mpr ⟨hinner, hstar⟩
  have hne : star (a * x) ≠ a * x := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [a, x, Matrix.mul_apply] at h01
  exact ⟨a, x, isInnerInverse_iff.mpr hinner, h14,
    isOneFourInverse_iff_eqProjector_mulLeft.mp h14, hne⟩

end Eq34SwapCounterexamples

end Papers.arxiv_2304_06149
