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

public import Papers.arxiv_2304_06149.Projectors
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.TFAE

/-!
# Basic Relations Between Generalized Inverses and Projectors

Section 3 of Morillas (*Generalized inverses, ideals, and projectors in rings*,
`arXiv:2304.06149v4`, `main.tex:716–908`): characterizing `{1}`-, `{2}`-, `{1,2}`-, `{1,5}`-,
and Drazin inverses via the left and right multiplication projectors
$\varphi_{ax}, \varphi_{xa}, \,_{ax}\varphi, \,_{xa}\varphi$.

## Main declarations

- `isInnerInverse_projector_tfae`, `isOuterInverse_projector_tfae`,
  `isSemigroupInverse_projector_tfae`, `isOneFiveInverse_projector_tfae`,
  `isDrazinInvertible_projector_tfae`, `isDrazinInvertible_projector_tfae_nat`.
- `mul_innerInverse_mul_eq_iff_{span_right,rightAnnihilator}`,
  `isSemigroupInverse_of_is{Inner,Outer}Inverse_of_span_{right,left}_eq`.
- `exampleMat{A,Drazin,MP,Core,DualCore}`, `exampleMatA_*_tfae`, `exists_eq_mul_*_ne_*`.

## Source correspondence

- `main.tex` (`arXiv:2304.06149v4`, Section 3, `main.tex:716–908`):
  -  (`724–735`),  (`739–750`):
    `isInnerInverse_*`, `isOuterInverse_*`.
  -  (`752–759`): `mul_innerInverse_mul_eq_iff_*`.
  -  (`781–793`) & Remark (`801–811`): `isSemigroupInverse_*`.
  - Example (`819–865`): `exampleMat*`, `is*InverseOf_exampleMatA`, `exampleMatA_*_tfae`.
  -  (`867–877`): `isOneFiveInverse_projector_tfae`.
  -  (`879–889`): `isDrazinInvertible_projector_tfae`
    (with positive Drazin index `posDrazinIndex a ≤ l` for `1 ≤ l`; arbitrary `ℕ`-index
    form: `isDrazinInvertible_projector_tfae_nat`).

## Formalization Notes

-  (`main.tex:886–887`, proof `899–900`) misprints
  ${}_{xa}\varphi = {}_{xa}\varphi = \rho_{\mathcal{R}a^l, \mathrm{lann}(a^l)}$ in items (4)–(5)
  instead of ${}_{xa}\varphi = {}_{ax}\varphi = \rho_{\mathcal{R}a^l, \mathrm{lann}(a^l)}$.
  Without ${}_{ax}\varphi$, item (5) fails to force $a x = x a$ (witnessed by
  `exists_matrix_mulRight_eqProjector_leftAnnihilator_le_not_isDrazinInverse` with $a = E_{11}$,
  $x = E_{11} + E_{12}$, $l = 1$ in $M_2(\mathbb{R})$). `isDrazinInvertible_projector_tfae`
  formalizes the repaired equivalences with both `mulRight (x * a)` and `mulRight (a * x)`.
-/

public section

namespace Papers.arxiv_2304_06149

section InnerOuterProjectors

variable {R : Type*} [Ring R]

/-- Section 3 (`T 1I projectors`, (1) ↔ (2)): `x ∈ a{1}` iff
$\varphi_{ax} = \rho_{a\mathcal{R}, \mathrm{rann}(ax)}$. -/
theorem isInnerInverse_iff_eqProjector_mulLeft_mul {a x : R} :
    IsInnerInverse a x ↔
      EqProjector (AddMonoidHom.mulLeft (a * x))
        (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
        (Ring.elemRightAnnihilator (a * x)).toAddSubgroup := by
  rw [eqProjector_mulLeft_iff]
  refine ⟨fun hx ↦ ⟨hx.isIdempotentElem_mul_right,
      congrArg Submodule.toAddSubgroup hx.span_right_eq_span_mul_right.symm, rfl⟩, ?_⟩
  rintro ⟨hidem, hspan, _⟩
  obtain ⟨r, hr⟩ := mem_span_singleton_right_iff.mp
    ((SetLike.ext_iff.mp hspan a).mpr (Submodule.subset_span rfl) :
      a ∈ Submodule.span Rᵐᵒᵖ ({a * x} : Set R))
  rw [isInnerInverse_iff]; nth_rw 2 [← hr]; rw [← mul_assoc, hidem.eq, hr]

/-- Section 3 (`T 1I projectors`, (1) ↔ (3)): `x ∈ a{1}` iff
$\varphi_{xa} = \rho_{xa\mathcal{R}, \mathrm{rann}(a)}$. -/
theorem isInnerInverse_iff_eqProjector_mulLeft_swap {a x : R} :
    IsInnerInverse a x ↔
      EqProjector (AddMonoidHom.mulLeft (x * a))
        (Submodule.span Rᵐᵒᵖ ({x * a} : Set R)).toAddSubgroup
        (Ring.elemRightAnnihilator a).toAddSubgroup := by
  rw [eqProjector_mulLeft_iff]
  refine ⟨fun hx ↦ ⟨hx.isIdempotentElem_mul_left, rfl,
      congrArg Submodule.toAddSubgroup (Ring.rightAnnihilator_mul_of_isInnerInverse hx)⟩, ?_⟩
  rintro ⟨hidem, _, hann⟩
  have ha : a * (1 - x * a) = 0 := Ring.mem_rightAnnihilator_iff.mp
    ((SetLike.ext_iff.mp hann _).mp (by
      rw [hidem.rightAnnihilator_eq_span_one_sub]; exact Submodule.subset_span rfl))
  rw [mul_sub, mul_one, ← mul_assoc, sub_eq_zero] at ha; exact isInnerInverse_iff.mpr ha.symm

/-- Section 3 (`T 1I projectors`, (1) ↔ (4)): `x ∈ a{1}` iff
${}_{ax}\varphi = \rho_{\mathcal{R}ax, \mathrm{lann}(a)}$. -/
theorem isInnerInverse_iff_eqProjector_mulRight_mul {a x : R} :
    IsInnerInverse a x ↔
      EqProjector (AddMonoidHom.mulRight (a * x))
        (Submodule.span R ({a * x} : Set R)).toAddSubgroup
        (Ring.elemLeftAnnihilator a).toAddSubgroup := by
  rw [eqProjector_mulRight_iff]
  refine ⟨fun hx ↦ ⟨hx.isIdempotentElem_mul_right, rfl,
      congrArg Submodule.toAddSubgroup (Ring.leftAnnihilator_mul_of_isInnerInverse hx)⟩, ?_⟩
  rintro ⟨hidem, _, hann⟩
  have ha : (1 - a * x) * a = 0 := Ring.mem_leftAnnihilator_iff.mp
    ((SetLike.ext_iff.mp hann _).mp (by
      rw [hidem.leftAnnihilator_eq_span_one_sub]; exact Submodule.subset_span rfl))
  rw [sub_mul, one_mul, sub_eq_zero] at ha; exact isInnerInverse_iff.mpr ha.symm

/-- Section 3 (`T 1I projectors`, (1) ↔ (5)): `x ∈ a{1}` iff
${}_{xa}\varphi = \rho_{\mathcal{R}a, \mathrm{lann}(xa)}$. -/
theorem isInnerInverse_iff_eqProjector_mulRight_swap {a x : R} :
    IsInnerInverse a x ↔
      EqProjector (AddMonoidHom.mulRight (x * a))
        (Submodule.span R ({a} : Set R)).toAddSubgroup
        (Ring.elemLeftAnnihilator (x * a)).toAddSubgroup := by
  rw [eqProjector_mulRight_iff]
  refine ⟨fun hx ↦ ⟨hx.isIdempotentElem_mul_left,
      congrArg Submodule.toAddSubgroup hx.span_left_eq_span_mul_left.symm, rfl⟩, ?_⟩
  rintro ⟨hidem, hspan, _⟩
  obtain ⟨r, hr⟩ := mem_span_singleton_left_iff.mp
    ((SetLike.ext_iff.mp hspan a).mpr (Submodule.subset_span rfl) :
      a ∈ Submodule.span R ({x * a} : Set R))
  rw [isInnerInverse_iff]; nth_rw 1 [← hr]
  rw [mul_assoc (r * (x * a)), mul_assoc r, hidem.eq, hr]

/-- Section 3 (`T 1I projectors`): five-way projector characterization of `{1}`-inverses. -/
theorem isInnerInverse_projector_tfae (a x : R) :
    List.TFAE
      [IsInnerInverse a x,
       EqProjector (AddMonoidHom.mulLeft (a * x))
         (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
         (Ring.elemRightAnnihilator (a * x)).toAddSubgroup,
       EqProjector (AddMonoidHom.mulLeft (x * a))
         (Submodule.span Rᵐᵒᵖ ({x * a} : Set R)).toAddSubgroup
         (Ring.elemRightAnnihilator a).toAddSubgroup,
       EqProjector (AddMonoidHom.mulRight (a * x))
         (Submodule.span R ({a * x} : Set R)).toAddSubgroup
         (Ring.elemLeftAnnihilator a).toAddSubgroup,
       EqProjector (AddMonoidHom.mulRight (x * a))
         (Submodule.span R ({a} : Set R)).toAddSubgroup
         (Ring.elemLeftAnnihilator (x * a)).toAddSubgroup] := by
  tfae_have 1 ↔ 2 := isInnerInverse_iff_eqProjector_mulLeft_mul
  tfae_have 1 ↔ 3 := isInnerInverse_iff_eqProjector_mulLeft_swap
  tfae_have 1 ↔ 4 := isInnerInverse_iff_eqProjector_mulRight_mul
  tfae_have 1 ↔ 5 := isInnerInverse_iff_eqProjector_mulRight_swap
  tfae_finish

/-- Section 3 (`T 2I projectors`, (1) ↔ (2)): `x ∈ a{2}` iff
$\varphi_{ax} = \rho_{ax\mathcal{R}, \mathrm{rann}(x)}$. -/
theorem isOuterInverse_iff_eqProjector_mulLeft_mul {a x : R} :
    IsOuterInverse a x ↔
      EqProjector (AddMonoidHom.mulLeft (a * x))
        (Submodule.span Rᵐᵒᵖ ({a * x} : Set R)).toAddSubgroup
        (Ring.elemRightAnnihilator x).toAddSubgroup := by
  rw [isOuterInverse_def]; exact isInnerInverse_iff_eqProjector_mulLeft_swap

/-- Section 3 (`T 2I projectors`, (1) ↔ (3)): `x ∈ a{2}` iff
$\varphi_{xa} = \rho_{x\mathcal{R}, \mathrm{rann}(xa)}$. -/
theorem isOuterInverse_iff_eqProjector_mulLeft_swap {a x : R} :
    IsOuterInverse a x ↔
      EqProjector (AddMonoidHom.mulLeft (x * a))
        (Submodule.span Rᵐᵒᵖ ({x} : Set R)).toAddSubgroup
        (Ring.elemRightAnnihilator (x * a)).toAddSubgroup := by
  rw [isOuterInverse_def]; exact isInnerInverse_iff_eqProjector_mulLeft_mul

/-- Section 3 (`T 2I projectors`, (1) ↔ (4)): `x ∈ a{2}` iff
${}_{ax}\varphi = \rho_{\mathcal{R}x, \mathrm{lann}(ax)}$. -/
theorem isOuterInverse_iff_eqProjector_mulRight_mul {a x : R} :
    IsOuterInverse a x ↔
      EqProjector (AddMonoidHom.mulRight (a * x))
        (Submodule.span R ({x} : Set R)).toAddSubgroup
        (Ring.elemLeftAnnihilator (a * x)).toAddSubgroup := by
  rw [isOuterInverse_def]; exact isInnerInverse_iff_eqProjector_mulRight_swap

/-- Section 3 (`T 2I projectors`, (1) ↔ (5)): `x ∈ a{2}` iff
${}_{xa}\varphi = \rho_{\mathcal{R}xa, \mathrm{lann}(x)}$. -/
theorem isOuterInverse_iff_eqProjector_mulRight_swap {a x : R} :
    IsOuterInverse a x ↔
      EqProjector (AddMonoidHom.mulRight (x * a))
        (Submodule.span R ({x * a} : Set R)).toAddSubgroup
        (Ring.elemLeftAnnihilator x).toAddSubgroup := by
  rw [isOuterInverse_def]; exact isInnerInverse_iff_eqProjector_mulRight_mul

/-- Section 3 (`T 2I projectors`): five-way projector characterization of `{2}`-inverses. -/
theorem isOuterInverse_projector_tfae (a x : R) :
    List.TFAE
      [IsOuterInverse a x,
       EqProjector (AddMonoidHom.mulLeft (a * x))
         (Submodule.span Rᵐᵒᵖ ({a * x} : Set R)).toAddSubgroup
         (Ring.elemRightAnnihilator x).toAddSubgroup,
       EqProjector (AddMonoidHom.mulLeft (x * a))
         (Submodule.span Rᵐᵒᵖ ({x} : Set R)).toAddSubgroup
         (Ring.elemRightAnnihilator (x * a)).toAddSubgroup,
       EqProjector (AddMonoidHom.mulRight (a * x))
         (Submodule.span R ({x} : Set R)).toAddSubgroup
         (Ring.elemLeftAnnihilator (a * x)).toAddSubgroup,
       EqProjector (AddMonoidHom.mulRight (x * a))
         (Submodule.span R ({x * a} : Set R)).toAddSubgroup
         (Ring.elemLeftAnnihilator x).toAddSubgroup] := by
  tfae_have 1 ↔ 2 := isOuterInverse_iff_eqProjector_mulLeft_mul
  tfae_have 1 ↔ 3 := isOuterInverse_iff_eqProjector_mulLeft_swap
  tfae_have 1 ↔ 4 := isOuterInverse_iff_eqProjector_mulRight_mul
  tfae_have 1 ↔ 5 := isOuterInverse_iff_eqProjector_mulRight_swap
  tfae_finish

end InnerOuterProjectors

section ProductAbsorptionAndReflexive

variable {R : Type*} [Ring R]

/-- Section 3 (`L ab ab1 a y b ab1 ab`(1)): for `x ∈ (a * b){1}`,
`a * b * x * a = a ↔ a * b * R = a * R ↔ lann(a * b) = lann(a)`. -/
theorem mul_innerInverse_mul_eq_iff_span_right {a b x : R} (hx : IsInnerInverse (a * b) x) :
    List.TFAE
      [a * b * x * a = a,
       Submodule.span Rᵐᵒᵖ ({a * b} : Set R) = Submodule.span Rᵐᵒᵖ ({a} : Set R),
       Ring.elemLeftAnnihilator (a * b) = Ring.elemLeftAnnihilator a] := by
  obtain ⟨hcomplL, heqL⟩ := eqProjector_iff.mp (isInnerInverse_iff_eqProjector_mulLeft_mul.mp hx)
  have h1L : projector _ _ hcomplL 1 = a * b * x := by
    simpa [AddMonoidHom.coe_mulLeft, mul_one] using DFunLike.congr_fun heqL.symm 1
  obtain ⟨hcomplR, heqR⟩ := eqProjector_iff.mp (isInnerInverse_iff_eqProjector_mulRight_mul.mp hx)
  have h1R : projector _ _ hcomplR 1 = a * b * x := by
    simpa [AddMonoidHom.mulRight_apply, one_mul] using DFunLike.congr_fun heqR.symm 1
  tfae_have 1 ↔ 2 := (h1L ▸ (rightIdeal_projector_one_mul_eq_iff hcomplL a).1).trans
    ⟨fun hle ↦ le_antisymm (span_singleton_mul_right_le a b) hle, (·.ge)⟩
  tfae_have 1 ↔ 3 := (h1R ▸ (leftIdeal_mul_projector_one_eq_iff hcomplR a).2).trans
    ⟨fun hle ↦ le_antisymm hle (Ring.leftAnnihilator_le_mul_right a b), (·.le)⟩
  tfae_finish

/-- Section 3 (`L ab ab1 a y b ab1 ab`(2)): for `x ∈ (a * b){1}`,
`b * x * a * b = b ↔ rann(a * b) = rann(b) ↔ R * a * b = R * b`. -/
theorem mul_innerInverse_mul_eq_iff_rightAnnihilator {a b x : R} (hx : IsInnerInverse (a * b) x) :
    List.TFAE
      [b * x * a * b = b,
       Ring.elemRightAnnihilator (a * b) = Ring.elemRightAnnihilator b,
       Submodule.span R ({a * b} : Set R) = Submodule.span R ({b} : Set R)] := by
  obtain ⟨hcomplL, heqL⟩ := eqProjector_iff.mp (isInnerInverse_iff_eqProjector_mulLeft_swap.mp hx)
  have h1L : projector _ _ hcomplL 1 = x * a * b := by
    simpa [AddMonoidHom.coe_mulLeft, mul_one, mul_assoc] using DFunLike.congr_fun heqL.symm 1
  obtain ⟨hcomplR, heqR⟩ := eqProjector_iff.mp
    (isInnerInverse_iff_eqProjector_mulRight_swap.mp hx)
  have h1R : projector _ _ hcomplR 1 = x * a * b := by
    simpa [AddMonoidHom.mulRight_apply, one_mul, mul_assoc] using DFunLike.congr_fun heqR.symm 1
  tfae_have 1 ↔ 2 := by
    rw [mul_assoc b, mul_assoc b]
    exact (h1L ▸ (rightIdeal_projector_one_mul_eq_iff hcomplL b).2).trans
      ⟨fun hle ↦ le_antisymm hle (Ring.rightAnnihilator_le_mul_left a b), (·.le)⟩
  tfae_have 1 ↔ 3 := by
    rw [mul_assoc b, mul_assoc b]
    exact (h1R ▸ (leftIdeal_mul_projector_one_eq_iff hcomplR b).1).trans
      ⟨fun hle ↦ le_antisymm (span_singleton_mul_left_le a b) hle, (·.ge)⟩
  tfae_finish

/-- Section 3 (`T 12I projectors`, (1) ↔ (2)): `x ∈ a{1,2}` iff
$\varphi_{ax} = \rho_{a\mathcal{R}, \mathrm{rann}(x)}$. -/
theorem isSemigroupInverse_iff_eqProjector_mulLeft_mul {a x : R} :
    IsSemigroupInverse a x ↔
      EqProjector (AddMonoidHom.mulLeft (a * x))
        (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
        (Ring.elemRightAnnihilator x).toAddSubgroup := by
  rw [isSemigroupInverse_iff_inner_outer, isInnerInverse_iff_eqProjector_mulLeft_mul,
    isOuterInverse_iff_eqProjector_mulLeft_mul, eqProjector_mulLeft_iff,
    eqProjector_mulLeft_iff, eqProjector_mulLeft_iff]
  exact ⟨fun ⟨⟨hi, hs, _⟩, ⟨_, _, ht⟩⟩ ↦ ⟨hi, hs, ht⟩,
    fun ⟨hi, hs, ht⟩ ↦ ⟨⟨hi, hs, rfl⟩, ⟨hi, rfl, ht⟩⟩⟩

/-- Section 3 (`T 12I projectors`, (1) ↔ (3)): `x ∈ a{1,2}` iff
$\varphi_{xa} = \rho_{x\mathcal{R}, \mathrm{rann}(a)}$. -/
theorem isSemigroupInverse_iff_eqProjector_mulLeft_swap {a x : R} :
    IsSemigroupInverse a x ↔
      EqProjector (AddMonoidHom.mulLeft (x * a))
        (Submodule.span Rᵐᵒᵖ ({x} : Set R)).toAddSubgroup
        (Ring.elemRightAnnihilator a).toAddSubgroup := by
  rw [isSemigroupInverse_iff_inner_outer, isInnerInverse_iff_eqProjector_mulLeft_swap,
    isOuterInverse_iff_eqProjector_mulLeft_swap, eqProjector_mulLeft_iff,
    eqProjector_mulLeft_iff, eqProjector_mulLeft_iff]
  exact ⟨fun ⟨⟨hi, _, ht⟩, ⟨_, hs, _⟩⟩ ↦ ⟨hi, hs, ht⟩,
    fun ⟨hi, hs, ht⟩ ↦ ⟨⟨hi, rfl, ht⟩, ⟨hi, hs, rfl⟩⟩⟩

/-- Section 3 (`T 12I projectors`, (1) ↔ (4)): `x ∈ a{1,2}` iff
${}_{ax}\varphi = \rho_{\mathcal{R}x, \mathrm{lann}(a)}$. -/
theorem isSemigroupInverse_iff_eqProjector_mulRight_mul {a x : R} :
    IsSemigroupInverse a x ↔
      EqProjector (AddMonoidHom.mulRight (a * x))
        (Submodule.span R ({x} : Set R)).toAddSubgroup
        (Ring.elemLeftAnnihilator a).toAddSubgroup := by
  rw [isSemigroupInverse_iff_inner_outer, isInnerInverse_iff_eqProjector_mulRight_mul,
    isOuterInverse_iff_eqProjector_mulRight_mul, eqProjector_mulRight_iff,
    eqProjector_mulRight_iff, eqProjector_mulRight_iff]
  exact ⟨fun ⟨⟨hi, _, ht⟩, ⟨_, hs, _⟩⟩ ↦ ⟨hi, hs, ht⟩,
    fun ⟨hi, hs, ht⟩ ↦ ⟨⟨hi, rfl, ht⟩, ⟨hi, hs, rfl⟩⟩⟩

/-- Section 3 (`T 12I projectors`, (1) ↔ (5)): `x ∈ a{1,2}` iff
${}_{xa}\varphi = \rho_{\mathcal{R}a, \mathrm{lann}(x)}$. -/
theorem isSemigroupInverse_iff_eqProjector_mulRight_swap {a x : R} :
    IsSemigroupInverse a x ↔
      EqProjector (AddMonoidHom.mulRight (x * a))
        (Submodule.span R ({a} : Set R)).toAddSubgroup
        (Ring.elemLeftAnnihilator x).toAddSubgroup := by
  rw [isSemigroupInverse_iff_inner_outer, isInnerInverse_iff_eqProjector_mulRight_swap,
    isOuterInverse_iff_eqProjector_mulRight_swap, eqProjector_mulRight_iff,
    eqProjector_mulRight_iff, eqProjector_mulRight_iff]
  exact ⟨fun ⟨⟨hi, hs, _⟩, ⟨_, _, ht⟩⟩ ↦ ⟨hi, hs, ht⟩,
    fun ⟨hi, hs, ht⟩ ↦ ⟨⟨hi, hs, rfl⟩, ⟨hi, rfl, ht⟩⟩⟩

/-- Section 3 (`T 12I projectors`): five-way projector characterization of `{1,2}`-inverses. -/
theorem isSemigroupInverse_projector_tfae (a x : R) :
    List.TFAE
      [IsSemigroupInverse a x,
       EqProjector (AddMonoidHom.mulLeft (a * x))
         (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
         (Ring.elemRightAnnihilator x).toAddSubgroup,
       EqProjector (AddMonoidHom.mulLeft (x * a))
         (Submodule.span Rᵐᵒᵖ ({x} : Set R)).toAddSubgroup
         (Ring.elemRightAnnihilator a).toAddSubgroup,
       EqProjector (AddMonoidHom.mulRight (a * x))
         (Submodule.span R ({x} : Set R)).toAddSubgroup
         (Ring.elemLeftAnnihilator a).toAddSubgroup,
       EqProjector (AddMonoidHom.mulRight (x * a))
         (Submodule.span R ({a} : Set R)).toAddSubgroup
         (Ring.elemLeftAnnihilator x).toAddSubgroup] := by
  tfae_have 1 ↔ 2 := isSemigroupInverse_iff_eqProjector_mulLeft_mul
  tfae_have 1 ↔ 3 := isSemigroupInverse_iff_eqProjector_mulLeft_swap
  tfae_have 1 ↔ 4 := isSemigroupInverse_iff_eqProjector_mulRight_mul
  tfae_have 1 ↔ 5 := isSemigroupInverse_iff_eqProjector_mulRight_swap
  tfae_finish

/-- Section 3 (Remark(1), right ideal): if `x ∈ a{1}` and `x * R = x * a * R`, then
`x ∈ a{1,2}`. -/
theorem isSemigroupInverse_of_isInnerInverse_of_span_right_eq {a x : R} (hx : IsInnerInverse a x)
    (hspan : Submodule.span Rᵐᵒᵖ ({x} : Set R) = Submodule.span Rᵐᵒᵖ ({x * a} : Set R)) :
    IsSemigroupInverse a x :=
  isSemigroupInverse_iff_eqProjector_mulLeft_swap.mpr
    (hspan.symm ▸ isInnerInverse_iff_eqProjector_mulLeft_swap.mp hx)

/-- Section 3 (Remark(1), left ideal): if `x ∈ a{1}` and `R * x = R * a * x`, then
`x ∈ a{1,2}`. -/
theorem isSemigroupInverse_of_isInnerInverse_of_span_left_eq {a x : R} (hx : IsInnerInverse a x)
    (hspan : Submodule.span R ({x} : Set R) = Submodule.span R ({a * x} : Set R)) :
    IsSemigroupInverse a x :=
  isSemigroupInverse_iff_eqProjector_mulRight_mul.mpr
    (hspan.symm ▸ isInnerInverse_iff_eqProjector_mulRight_mul.mp hx)

/-- Section 3 (Remark(2), right ideal): if `x ∈ a{2}` and `a * R = a * x * R`, then
`x ∈ a{1,2}`. -/
theorem isSemigroupInverse_of_isOuterInverse_of_span_right_eq {a x : R} (hx : IsOuterInverse a x)
    (hspan : Submodule.span Rᵐᵒᵖ ({a} : Set R) = Submodule.span Rᵐᵒᵖ ({a * x} : Set R)) :
    IsSemigroupInverse a x :=
  (isSemigroupInverse_of_isInnerInverse_of_span_right_eq
    (isOuterInverse_def a x ▸ hx) hspan).symm

/-- Section 3 (Remark(2), left ideal): if `x ∈ a{2}` and `R * a = R * x * a`, then
`x ∈ a{1,2}`. -/
theorem isSemigroupInverse_of_isOuterInverse_of_span_left_eq {a x : R} (hx : IsOuterInverse a x)
    (hspan : Submodule.span R ({a} : Set R) = Submodule.span R ({x * a} : Set R)) :
    IsSemigroupInverse a x :=
  (isSemigroupInverse_of_isInnerInverse_of_span_left_eq
    (isOuterInverse_def a x ▸ hx) hspan).symm

end ProductAbsorptionAndReflexive

section MatrixExample

/-- The $2 \times 2$ real matrix `[[2, -2], [0, 0]]` from the Section 3 example. -/
def exampleMatA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else -2) else 0

/-- Definitional unfolding of `exampleMatA`. -/
theorem exampleMatA_def : exampleMatA =
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (2 : ℝ) else -2) else 0 := (rfl)

/-- Group/Drazin inverse $A^{\#} = [[1/2, -1/2], [0, 0]]$ of `exampleMatA`. -/
noncomputable def exampleMatDrazin : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 / 2 else -(1 / 2)) else 0

/-- Definitional unfolding of `exampleMatDrazin`. -/
theorem exampleMatDrazin_def : exampleMatDrazin =
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (1 / 2 : ℝ) else -(1 / 2)) else 0 := (rfl)

/-- Moore–Penrose inverse $A^{\dag} = [[1/4, 0], [-1/4, 0]]$ of `exampleMatA`. -/
noncomputable def exampleMatMP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 / 4 else -(1 / 4)) else 0

/-- Definitional unfolding of `exampleMatMP`. -/
theorem exampleMatMP_def : exampleMatMP =
    Matrix.of fun i j ↦ if j = 0 then (if i = 0 then (1 / 4 : ℝ) else -(1 / 4)) else 0 := (rfl)

/-- Core inverse $A^{\core} = [[1/2, 0], [0, 0]]$ of `exampleMatA`. -/
noncomputable def exampleMatCore : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 / 2 else 0

/-- Definitional unfolding of `exampleMatCore`. -/
theorem exampleMatCore_def : exampleMatCore =
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 / 2 : ℝ) else 0 := (rfl)

/-- Dual core inverse $A_{\core} = [[1/4, -1/4], [-1/4, 1/4]]$ of `exampleMatA`. -/
noncomputable def exampleMatDualCore : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 / 4 else -(1 / 4)

/-- Definitional unfolding of `exampleMatDualCore`. -/
theorem exampleMatDualCore_def : exampleMatDualCore =
    Matrix.of fun i j ↦ if i = j then (1 / 4 : ℝ) else -(1 / 4) := (rfl)

private lemma matrix2_ext_iff {M N : Matrix (Fin 2) (Fin 2) ℝ} :
    M = N ↔ M 0 0 = N 0 0 ∧ M 0 1 = N 0 1 ∧ M 1 0 = N 1 0 ∧ M 1 1 = N 1 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl⟩,
    fun ⟨h00, h01, h10, h11⟩ ↦ by ext i j; fin_cases i <;> fin_cases j <;> assumption⟩

private lemma isSelfAdjoint_matrix2_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSelfAdjoint M ↔ M 0 1 = M 1 0 := by
  rw [isSelfAdjoint_iff, matrix2_ext_iff]
  simp only [Matrix.star_apply, star_trivial, true_and, and_true]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm, h⟩⟩

private lemma exampleMatA_mul_eq_iff (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    exampleMatA * X = exampleMatA * Y ↔
      X 0 0 - X 1 0 = Y 0 0 - Y 1 0 ∧ X 0 1 - X 1 1 = Y 0 1 - Y 1 1 := by
  rw [matrix2_ext_iff]; simp only [Matrix.mul_apply, Fin.sum_univ_two, exampleMatA_def,
    Matrix.of_apply]
  refine ⟨fun ⟨h0, h1, _, _⟩ ↦ by norm_num at h0 h1; exact ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith⟩

private lemma mul_exampleMatA_eq_iff (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    X * exampleMatA = Y * exampleMatA ↔ X 0 0 = Y 0 0 ∧ X 1 0 = Y 1 0 := by
  rw [matrix2_ext_iff]; simp only [Matrix.mul_apply, Fin.sum_univ_two, exampleMatA_def,
    Matrix.of_apply]
  refine ⟨fun ⟨h0, _, h1, _⟩ ↦ by norm_num at h0 h1; exact ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith⟩

private lemma commute_exampleMatA_iff (X : Matrix (Fin 2) (Fin 2) ℝ) :
    exampleMatA * X = X * exampleMatA ↔ X 1 0 = 0 ∧ X 1 1 - X 0 1 = X 0 0 := by
  rw [matrix2_ext_iff]; simp only [Matrix.mul_apply, Fin.sum_univ_two, exampleMatA_def,
    Matrix.of_apply]
  refine ⟨fun ⟨_, h0, h1, _⟩ ↦ by norm_num at h0 h1; exact ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith⟩

private lemma isInnerInverse_exampleMatA_iff (X : Matrix (Fin 2) (Fin 2) ℝ) :
    IsInnerInverse exampleMatA X ↔ X 0 0 - X 1 0 = 1 / 2 := by
  rw [isInnerInverse_iff, matrix2_ext_iff]; simp only [Matrix.mul_apply, Fin.sum_univ_two,
    exampleMatA_def, Matrix.of_apply]
  refine ⟨fun ⟨h0, _, _, _⟩ ↦ by norm_num at h0; linarith,
    fun h ↦ by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith⟩

private lemma isSelfAdjoint_mul_exampleMatA_iff (X : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSelfAdjoint (exampleMatA * X) ↔ X 0 1 = X 1 1 := by
  rw [isSelfAdjoint_matrix2_iff]; simp only [Matrix.mul_apply, Fin.sum_univ_two, exampleMatA_def,
    Matrix.of_apply]; norm_num; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma isSelfAdjoint_exampleMatA_mul_iff (X : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSelfAdjoint (X * exampleMatA) ↔ X 0 0 = -X 1 0 := by
  rw [isSelfAdjoint_matrix2_iff]; simp only [Matrix.mul_apply, Fin.sum_univ_two, exampleMatA_def,
    Matrix.of_apply]; norm_num; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma isEq6Inverse_exampleMatA_iff (X : Matrix (Fin 2) (Fin 2) ℝ) :
    IsEq6Inverse exampleMatA X ↔ X 0 0 = 1 / 2 ∧ X 1 0 = 0 := by
  rw [isEq6Inverse_iff, sq, matrix2_ext_iff]; simp only [Matrix.mul_apply, Fin.sum_univ_two,
    exampleMatA_def, Matrix.of_apply]
  refine ⟨fun ⟨h0, _, h1, _⟩ ↦ by norm_num at h0 h1; exact ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith⟩

private lemma isEq8Inverse_exampleMatA_iff (X : Matrix (Fin 2) (Fin 2) ℝ) :
    IsEq8Inverse exampleMatA X ↔ X 0 0 - X 1 0 = 1 / 2 ∧ X 1 1 = X 0 1 + 1 / 2 := by
  rw [isEq8Inverse_iff, sq, matrix2_ext_iff]; simp only [Matrix.mul_apply, Fin.sum_univ_two,
    exampleMatA_def, Matrix.of_apply]
  refine ⟨fun ⟨h0, h1, _, _⟩ ↦ by norm_num at h0 h1; exact ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith⟩

/-- `exampleMatDrazin` is the group (index-`1` Drazin) inverse of `exampleMatA`. -/
theorem isDrazinInverseOf_exampleMatA : IsDrazinInverseOf exampleMatA exampleMatDrazin 1 := by
  rw [isDrazinInverseOf_iff, Commute, SemiconjBy, pow_one]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [matrix2_ext_iff, Matrix.mul_apply, Fin.sum_univ_two,
    exampleMatA_def, exampleMatDrazin_def, Matrix.of_apply] <;> norm_num

/-- `exampleMatMP` is the Moore–Penrose inverse of `exampleMatA`. -/
theorem isMoorePenroseInverse_exampleMatA :
    StarRing.IsMoorePenroseInverse exampleMatA exampleMatMP := by
  rw [StarRing.isMoorePenroseInverse_iff, ← isInnerInverse_iff, isInnerInverse_exampleMatA_iff,
    ← isSelfAdjoint_iff, isSelfAdjoint_mul_exampleMatA_iff, ← isSelfAdjoint_iff,
    isSelfAdjoint_exampleMatA_mul_iff]
  refine ⟨by norm_num [exampleMatMP_def], ?_, by norm_num [exampleMatMP_def],
    by norm_num [exampleMatMP_def]⟩
  simp only [matrix2_ext_iff, Matrix.mul_apply, Fin.sum_univ_two, exampleMatA_def,
    exampleMatMP_def, Matrix.of_apply]; norm_num

/-- `exampleMatCore` is the core inverse of `exampleMatA`. -/
theorem isCoreInverseOf_exampleMatA : StarRing.IsCoreInverseOf exampleMatA exampleMatCore := by
  rw [StarRing.isCoreInverseOf_iff_three_eqs, ← isSelfAdjoint_iff,
    isSelfAdjoint_mul_exampleMatA_iff, ← isEq6Inverse_iff, isEq6Inverse_exampleMatA_iff]
  refine ⟨by norm_num [exampleMatCore_def], by norm_num [exampleMatCore_def], ?_⟩
  simp only [sq, matrix2_ext_iff, Matrix.mul_apply, Fin.sum_univ_two, exampleMatA_def,
    exampleMatCore_def, Matrix.of_apply]; norm_num

/-- `exampleMatDualCore` is the dual core inverse of `exampleMatA`. -/
theorem isDualCoreInverseOf_exampleMatA :
    StarRing.IsDualCoreInverseOf exampleMatA exampleMatDualCore := by
  rw [StarRing.isDualCoreInverseOf_iff_three_eqs, ← isSelfAdjoint_iff,
    isSelfAdjoint_exampleMatA_mul_iff, ← isEq8Inverse_iff, isEq8Inverse_exampleMatA_iff]
  refine ⟨by norm_num [exampleMatDualCore_def], by norm_num [exampleMatDualCore_def], ?_⟩
  simp only [sq, matrix2_ext_iff, Matrix.mul_apply, Fin.sum_univ_two, exampleMatA_def,
    exampleMatDualCore_def, Matrix.of_apply]; norm_num

/-- Section 3 (Example(1)): characterization of `X ∈ A{1,5}` for `exampleMatA`. -/
theorem exampleMatA_oneFive_tfae (X : Matrix (Fin 2) (Fin 2) ℝ) :
    List.TFAE
      [exampleMatA * X = X * exampleMatA ∧
          X * exampleMatA = exampleMatA * exampleMatDrazin ∧
          exampleMatA * exampleMatDrazin = exampleMatDrazin * exampleMatA,
       X 0 0 = 1 / 2 ∧ X 1 0 = 0 ∧ X 1 1 = X 0 1 + 1 / 2,
       IsOneFiveInverse exampleMatA X] := by
  have hcomm := isDrazinInverseOf_exampleMatA.commute.eq
  tfae_have 1 ↔ 2 := by
    rw [commute_exampleMatA_iff, hcomm, mul_exampleMatA_eq_iff]
    norm_num [exampleMatDrazin_def]
    exact ⟨fun ⟨⟨h10, hdiff⟩, ⟨h00, _⟩⟩ ↦ ⟨h00, h10, by linarith⟩,
      fun ⟨h00, h10, h11⟩ ↦ ⟨⟨h10, by linarith⟩, ⟨h00, h10⟩⟩⟩
  tfae_have 3 ↔ 2 := by
    rw [isOneFiveInverse_iff, ← isInnerInverse_iff, isInnerInverse_exampleMatA_iff,
      commute_exampleMatA_iff]
    exact ⟨fun ⟨hsub, h10, hdiff⟩ ↦ ⟨by linarith, h10, by linarith⟩,
      fun ⟨h00, h10, h11⟩ ↦ ⟨by linarith, h10, by linarith⟩⟩
  tfae_finish

/-- Section 3 (Example(2)): characterization of `X ∈ A{1,3,4}` for `exampleMatA`. -/
theorem exampleMatA_oneThreeFour_tfae (X : Matrix (Fin 2) (Fin 2) ℝ) :
    List.TFAE
      [exampleMatA * X = exampleMatA * exampleMatMP ∧
          X * exampleMatA = exampleMatMP * exampleMatA,
       X 0 0 = -X 1 0 ∧ -X 1 0 = 1 / 4 ∧ X 0 1 = X 1 1,
       StarRing.IsOneThreeInverse exampleMatA X ∧ StarRing.IsOneFourInverse exampleMatA X] := by
  tfae_have 1 ↔ 2 := by
    rw [exampleMatA_mul_eq_iff, mul_exampleMatA_eq_iff]
    norm_num [exampleMatMP_def]
    exact ⟨fun ⟨⟨_, hdiff⟩, ⟨h00, h10⟩⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h00, h10, h01⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  tfae_have 3 ↔ 2 := by
    rw [StarRing.isOneThreeInverse_def, StarRing.isOneFourInverse_def,
      isInnerInverse_exampleMatA_iff, isSelfAdjoint_mul_exampleMatA_iff,
      isSelfAdjoint_exampleMatA_mul_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ ↦ ⟨h3, by linarith, h2⟩,
      fun ⟨h00, h10, h01⟩ ↦ ⟨⟨by linarith, h01⟩, ⟨by linarith, h00⟩⟩⟩
  tfae_finish

/-- Section 3 (Example(3)): characterization of `X ∈ A{3,6}` for `exampleMatA`. -/
theorem exampleMatA_threeSix_tfae (X : Matrix (Fin 2) (Fin 2) ℝ) :
    List.TFAE
      [exampleMatA * X = exampleMatA * exampleMatCore ∧
          X * exampleMatA = exampleMatCore * exampleMatA,
       X 0 0 = 1 / 2 ∧ X 1 0 = 0 ∧ X 0 1 = X 1 1,
       IsThreeSixInverse exampleMatA X] := by
  tfae_have 1 ↔ 2 := by
    rw [exampleMatA_mul_eq_iff, mul_exampleMatA_eq_iff]
    norm_num [exampleMatCore_def]
    exact ⟨fun ⟨⟨_, hdiff⟩, ⟨h00, h10⟩⟩ ↦ ⟨h00, h10, by linarith⟩,
      fun ⟨h00, h10, h01⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨h00, h10⟩⟩⟩
  tfae_have 3 ↔ 2 := by
    rw [isThreeSixInverse_def, isSelfAdjoint_mul_exampleMatA_iff, isEq6Inverse_exampleMatA_iff]
    exact ⟨fun ⟨h01, h00, h10⟩ ↦ ⟨h00, h10, h01⟩, fun ⟨h00, h10, h01⟩ ↦ ⟨h01, h00, h10⟩⟩
  tfae_finish

/-- Section 3 (Example(4)): characterization of `X ∈ A{4,8}` for `exampleMatA`. -/
theorem exampleMatA_fourEight_tfae (X : Matrix (Fin 2) (Fin 2) ℝ) :
    List.TFAE
      [exampleMatA * X = exampleMatA * exampleMatDualCore ∧
          X * exampleMatA = exampleMatDualCore * exampleMatA,
       X 0 0 = -X 1 0 ∧ -X 1 0 = 1 / 4 ∧ X 1 1 = X 0 1 + 1 / 2,
       IsFourEightInverse exampleMatA X] := by
  tfae_have 1 ↔ 2 := by
    rw [exampleMatA_mul_eq_iff, mul_exampleMatA_eq_iff]
    norm_num [exampleMatDualCore_def]
    exact ⟨fun ⟨⟨_, hdiff⟩, ⟨h00, h10⟩⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h00, h10, h11⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  tfae_have 3 ↔ 2 := by
    rw [isFourEightInverse_def, isSelfAdjoint_exampleMatA_mul_iff, isEq8Inverse_exampleMatA_iff]
    exact ⟨fun ⟨h00, hsub, h11⟩ ↦ ⟨h00, by linarith, h11⟩,
      fun ⟨h00, h10, h11⟩ ↦ ⟨h00, by linarith, h11⟩⟩
  tfae_finish

/-- Non-uniqueness witness for Example(1): `A * X = X * A = A * A^# = A^# * A` does not imply
`X = A^#`. -/
theorem exists_eq_mul_drazin_ne_exampleMatDrazin :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      exampleMatA * X = X * exampleMatA ∧
        X * exampleMatA = exampleMatA * exampleMatDrazin ∧
        exampleMatA * exampleMatDrazin = exampleMatDrazin * exampleMatA ∧
        IsOneFiveInverse exampleMatA X ∧ X ≠ exampleMatDrazin := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 / 2 else 0
  have hc : X 0 0 = 1 / 2 ∧ X 1 0 = 0 ∧ X 1 1 = X 0 1 + 1 / 2 := by simp [X]
  have h1 := ((exampleMatA_oneFive_tfae X).out 2 1).mp hc
  exact ⟨X, h1.1, h1.2.1, h1.2.2, ((exampleMatA_oneFive_tfae X).out 2 3).mp hc, fun h ↦ by
    have h01 := congrArg (fun M ↦ M 0 1) h; simp [X, exampleMatDrazin_def] at h01⟩

/-- Non-uniqueness witness for Example(2): `A * X = A * A^†` and `X * A = A^† * A` do not imply
`X = A^†`. -/
theorem exists_eq_mul_mp_ne_exampleMatMP :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      exampleMatA * X = exampleMatA * exampleMatMP ∧
        X * exampleMatA = exampleMatMP * exampleMatA ∧
        StarRing.IsOneThreeInverse exampleMatA X ∧
        StarRing.IsOneFourInverse exampleMatA X ∧
        X ≠ exampleMatMP := by
  let X : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 / 4 else -(1 / 4)) else 1
  have hc : X 0 0 = -X 1 0 ∧ -X 1 0 = 1 / 4 ∧ X 0 1 = X 1 1 := by simp [X]
  have h1 := ((exampleMatA_oneThreeFour_tfae X).out 2 1).mp hc
  have h3 := ((exampleMatA_oneThreeFour_tfae X).out 2 3).mp hc
  exact ⟨X, h1.1, h1.2, h3.1, h3.2, fun h ↦ by
    have h01 := congrArg (fun M ↦ M 0 1) h; simp [X, exampleMatMP_def] at h01⟩

/-- Non-uniqueness witness for Example(3): `A * X = A * A^core` and `X * A = A^core * A` do not
imply `X = A^core`. -/
theorem exists_eq_mul_core_ne_exampleMatCore :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      exampleMatA * X = exampleMatA * exampleMatCore ∧
        X * exampleMatA = exampleMatCore * exampleMatA ∧
        IsThreeSixInverse exampleMatA X ∧ X ≠ exampleMatCore := by
  let X : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 / 2 else 0) else 1
  have hc : X 0 0 = 1 / 2 ∧ X 1 0 = 0 ∧ X 0 1 = X 1 1 := by simp [X]
  have h1 := ((exampleMatA_threeSix_tfae X).out 2 1).mp hc
  exact ⟨X, h1.1, h1.2, ((exampleMatA_threeSix_tfae X).out 2 3).mp hc, fun h ↦ by
    have h01 := congrArg (fun M ↦ M 0 1) h; simp [X, exampleMatCore_def] at h01⟩

/-- Non-uniqueness witness for Example(4): `A * X = A * A_core` and `X * A = A_core * A` do not
imply `X = A_core`. -/
theorem exists_eq_mul_dualCore_ne_exampleMatDualCore :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      exampleMatA * X = exampleMatA * exampleMatDualCore ∧
        X * exampleMatA = exampleMatDualCore * exampleMatA ∧
        IsFourEightInverse exampleMatA X ∧ X ≠ exampleMatDualCore := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 / 4 else 0) else (if j = 0 then -(1 / 4) else 1 / 2)
  have hc : X 0 0 = -X 1 0 ∧ -X 1 0 = 1 / 4 ∧ X 1 1 = X 0 1 + 1 / 2 := by simp [X]
  have h1 := ((exampleMatA_fourEight_tfae X).out 2 1).mp hc
  exact ⟨X, h1.1, h1.2, ((exampleMatA_fourEight_tfae X).out 2 3).mp hc, fun h ↦ by
    have h01 := congrArg (fun M ↦ M 0 1) h; simp [X, exampleMatDualCore_def] at h01⟩

end MatrixExample

section OneFiveAndDrazinProjectors

variable {R : Type*} [Ring R]

/-- Section 3 (`T 15 projector`): three-way projector characterization of `{1,5}`-inverses. -/
theorem isOneFiveInverse_projector_tfae (a x : R) :
    List.TFAE
      [IsOneFiveInverse a x,
       EqProjector (AddMonoidHom.mulLeft (a * x))
         (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
         (Ring.elemRightAnnihilator a).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulLeft (x * a))
           (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
           (Ring.elemRightAnnihilator a).toAddSubgroup,
       EqProjector (AddMonoidHom.mulRight (a * x))
         (Submodule.span R ({a} : Set R)).toAddSubgroup
         (Ring.elemLeftAnnihilator a).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulRight (x * a))
           (Submodule.span R ({a} : Set R)).toAddSubgroup
           (Ring.elemLeftAnnihilator a).toAddSubgroup] := by
  tfae_have 1 ↔ 2 := by
    refine ⟨fun h ↦ ?_, fun ⟨hax, hxa⟩ ↦ ?_⟩
    · rw [isOneFiveInverse_iff] at h
      have hP := isInnerInverse_iff_eqProjector_mulLeft_mul.mp (isInnerInverse_iff.mpr h.1)
      rw [h.2, Ring.rightAnnihilator_mul_of_isInnerInverse (isInnerInverse_iff.mpr h.1)] at hP
      exact ⟨h.2 ▸ hP, hP⟩
    · have hcomm : a * x = x * a := by
        simpa [AddMonoidHom.coe_mulLeft, mul_one] using DFunLike.congr_fun
          ((hax.eq hax.isCompl).trans (hxa.eq hax.isCompl).symm) 1
      have h' := eqProjector_mulLeft_iff.mp hax
      exact isOneFiveInverse_iff.mpr ⟨(isInnerInverse_iff_eqProjector_mulLeft_mul.mpr
        (eqProjector_mulLeft_iff.mpr ⟨h'.1, h'.2.1, rfl⟩)).eq, hcomm⟩
  tfae_have 1 ↔ 3 := by
    refine ⟨fun h ↦ ?_, fun ⟨hax, hxa⟩ ↦ ?_⟩
    · rw [isOneFiveInverse_iff] at h
      have hP := isInnerInverse_iff_eqProjector_mulRight_swap.mp (isInnerInverse_iff.mpr h.1)
      rw [← h.2, Ring.leftAnnihilator_mul_of_isInnerInverse (isInnerInverse_iff.mpr h.1)] at hP
      exact ⟨hP, h.2 ▸ hP⟩
    · have hcomm : a * x = x * a := by
        simpa [AddMonoidHom.mulRight_apply, one_mul] using DFunLike.congr_fun
          ((hax.eq hax.isCompl).trans (hxa.eq hax.isCompl).symm) 1
      have h' := eqProjector_mulRight_iff.mp hax
      exact isOneFiveInverse_iff.mpr ⟨(isInnerInverse_iff_eqProjector_mulRight_mul.mpr
        (eqProjector_mulRight_iff.mpr ⟨h'.1, rfl, h'.2.2⟩)).eq, hcomm⟩
  tfae_finish

private lemma isDrazinInverseOf_projector_tfae (a x : R) (l : ℕ) :
    List.TFAE
      [IsDrazinInverseOf a x l,
       EqProjector (AddMonoidHom.mulLeft (x * a))
         (Submodule.span Rᵐᵒᵖ ({a ^ l} : Set R)).toAddSubgroup
         (Ring.elemRightAnnihilator (a ^ l)).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulLeft (a * x))
           (Submodule.span Rᵐᵒᵖ ({a ^ l} : Set R)).toAddSubgroup
           (Ring.elemRightAnnihilator (a ^ l)).toAddSubgroup ∧
         Submodule.span Rᵐᵒᵖ ({x} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({a ^ l} : Set R),
       EqProjector (AddMonoidHom.mulLeft (x * a))
         (Submodule.span Rᵐᵒᵖ ({a ^ l} : Set R)).toAddSubgroup
         (Ring.elemRightAnnihilator (a ^ l)).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulLeft (a * x))
           (Submodule.span Rᵐᵒᵖ ({a ^ l} : Set R)).toAddSubgroup
           (Ring.elemRightAnnihilator (a ^ l)).toAddSubgroup ∧
         Ring.elemRightAnnihilator (a ^ l) ≤ Ring.elemRightAnnihilator x,
       EqProjector (AddMonoidHom.mulRight (x * a))
         (Submodule.span R ({a ^ l} : Set R)).toAddSubgroup
         (Ring.elemLeftAnnihilator (a ^ l)).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulRight (a * x))
           (Submodule.span R ({a ^ l} : Set R)).toAddSubgroup
           (Ring.elemLeftAnnihilator (a ^ l)).toAddSubgroup ∧
         Submodule.span R ({x} : Set R) ≤ Submodule.span R ({a ^ l} : Set R),
       EqProjector (AddMonoidHom.mulRight (x * a))
         (Submodule.span R ({a ^ l} : Set R)).toAddSubgroup
         (Ring.elemLeftAnnihilator (a ^ l)).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulRight (a * x))
           (Submodule.span R ({a ^ l} : Set R)).toAddSubgroup
           (Ring.elemLeftAnnihilator (a ^ l)).toAddSubgroup ∧
         Ring.elemLeftAnnihilator (a ^ l) ≤ Ring.elemLeftAnnihilator x] := by
  let SR := (Submodule.span Rᵐᵒᵖ ({a ^ l} : Set R)).toAddSubgroup
  let TR := (Ring.elemRightAnnihilator (a ^ l)).toAddSubgroup
  let SL := (Submodule.span R ({a ^ l} : Set R)).toAddSubgroup
  let TL := (Ring.elemLeftAnnihilator (a ^ l)).toAddSubgroup
  have hfwd (h : IsDrazinInverseOf a x l) := by
    have hcomm := h.commute.eq
    have hidem : IsIdempotentElem (x * a) := hcomm ▸ isIdempotentElem_mul_of_mul_self h.mul_self
    rcases isDrazinInverseOf_ideal_annihilator_eqs h le_rfl with
      ⟨hr1, hr2, hr3, _, ha2, ha3, _, hl2, hl3, _, hb2, hb3⟩
    have hPL : EqProjector (AddMonoidHom.mulLeft (x * a)) SR TR := eqProjector_mulLeft_iff.mpr
      ⟨hidem, congrArg Submodule.toAddSubgroup (hr1.trans (hr2.trans hr3)),
        congrArg Submodule.toAddSubgroup (ha2.trans ha3)⟩
    have hPR : EqProjector (AddMonoidHom.mulRight (x * a)) SL TL := eqProjector_mulRight_iff.mpr
      ⟨hidem, congrArg Submodule.toAddSubgroup (hl2.trans hl3),
        congrArg Submodule.toAddSubgroup (hb2.trans hb3)⟩
    exact And.intro (And.intro hPL (hcomm ▸ hPL)) (And.intro (And.intro hPR (hcomm ▸ hPR))
      (And.intro hr3.le (And.intro ha3.ge (And.intro hl3.le hb3.ge))))
  have hrevL (hxa : EqProjector (AddMonoidHom.mulLeft (x * a)) SR TR)
      (hax : EqProjector (AddMonoidHom.mulLeft (a * x)) SR TR) :
      Commute a x ∧ a ^ (l + 1) * x = a ^ l := by
    have hcomm : Commute a x := by
      simpa [Commute, SemiconjBy, AddMonoidHom.coe_mulLeft, mul_one] using DFunLike.congr_fun
        ((hax.eq hxa.isCompl).trans (hxa.eq hxa.isCompl).symm) 1
    have hap : x * a * a ^ l = a ^ l :=
      hxa.apply_of_mem_left (Submodule.subset_span rfl : a ^ l ∈ SR)
    exact ⟨hcomm, by rw [(hcomm.pow_left (l + 1)).eq, pow_succ', ← mul_assoc, hap]⟩
  have hrevR (hxa : EqProjector (AddMonoidHom.mulRight (x * a)) SL TL)
      (hax : EqProjector (AddMonoidHom.mulRight (a * x)) SL TL) :
      Commute a x ∧ a ^ (l + 1) * x = a ^ l := by
    have hcomm : Commute a x := by
      simpa [Commute, SemiconjBy, AddMonoidHom.mulRight_apply, one_mul] using DFunLike.congr_fun
        ((hax.eq hxa.isCompl).trans (hxa.eq hxa.isCompl).symm) 1
    have hap : a ^ l * (a * x) = a ^ l :=
      hax.apply_of_mem_left (Submodule.subset_span rfl : a ^ l ∈ SL)
    exact ⟨hcomm, by rw [← mul_assoc, ← pow_succ] at hap; exact hap⟩
  tfae_have 1 ↔ 2 := by
    refine ⟨fun h ↦ ⟨(hfwd h).1.1, (hfwd h).1.2, (hfwd h).2.2.1⟩, ?_⟩
    rintro ⟨hxa, hax, hs⟩; obtain ⟨hc, hp⟩ := hrevL hxa hax
    exact isDrazinInverseOf_iff_pow_succ_mul.mpr
      ⟨hc, hxa.apply_of_mem_left (hs (Submodule.subset_span rfl) : x ∈ SR), hp⟩
  tfae_have 1 ↔ 3 := by
    refine ⟨fun h ↦ ⟨(hfwd h).1.1, (hfwd h).1.2, (hfwd h).2.2.2.1⟩, ?_⟩
    rintro ⟨hxa, hax, hn⟩; obtain ⟨hc, hp⟩ := hrevL hxa hax
    have h1 := DFunLike.congr_fun (hxa.eq hxa.isCompl).symm 1
    simp only [AddMonoidHom.coe_mulLeft, mul_one] at h1
    have hxxa : x * (x * a) = x :=
      h1 ▸ (rightIdeal_projector_one_mul_eq_iff hxa.isCompl x).2.mpr hn
    exact isDrazinInverseOf_iff_pow_succ_mul.mpr ⟨hc, by rw [mul_assoc, hc.eq, hxxa], hp⟩
  tfae_have 1 ↔ 4 := by
    refine ⟨fun h ↦ ⟨(hfwd h).2.1.1, (hfwd h).2.1.2, (hfwd h).2.2.2.2.1⟩, ?_⟩
    rintro ⟨hxa, hax, hs⟩; obtain ⟨hc, hp⟩ := hrevR hxa hax
    exact isDrazinInverseOf_iff_pow_succ_mul.mpr
      ⟨hc, mul_assoc x a x ▸ hax.apply_of_mem_left (hs (Submodule.subset_span rfl) : x ∈ SL), hp⟩
  tfae_have 1 ↔ 5 := by
    refine ⟨fun h ↦ ⟨(hfwd h).2.1.1, (hfwd h).2.1.2, (hfwd h).2.2.2.2.2⟩, ?_⟩
    rintro ⟨hxa, hax, hn⟩; obtain ⟨hc, hp⟩ := hrevR hxa hax
    have h1 := DFunLike.congr_fun (hxa.eq hxa.isCompl).symm 1
    simp only [AddMonoidHom.mulRight_apply, one_mul] at h1
    have hxax : x * a * x = x := h1 ▸ (leftIdeal_mul_projector_one_eq_iff hxa.isCompl x).2.mpr hn
    exact isDrazinInverseOf_iff_pow_succ_mul.mpr ⟨hc, hxax, hp⟩
  tfae_finish

/-- Section 3 (`T DI oblique projector`, repaired items (4) and (5)): five-way projector
characterization of Drazin-invertible elements of positive index `posDrazinIndex a ≤ l`
(`1 ≤ l`) and their Drazin inverse. -/
theorem isDrazinInvertible_projector_tfae (a x : R) {l : ℕ} (hl : 1 ≤ l) :
    List.TFAE
      [IsDrazinInvertible a ∧ posDrazinIndex a ≤ l ∧ x = drazinInverse a,
       EqProjector (AddMonoidHom.mulLeft (x * a))
         (Submodule.span Rᵐᵒᵖ ({a ^ l} : Set R)).toAddSubgroup
         (Ring.elemRightAnnihilator (a ^ l)).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulLeft (a * x))
           (Submodule.span Rᵐᵒᵖ ({a ^ l} : Set R)).toAddSubgroup
           (Ring.elemRightAnnihilator (a ^ l)).toAddSubgroup ∧
         Submodule.span Rᵐᵒᵖ ({x} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({a ^ l} : Set R),
       EqProjector (AddMonoidHom.mulLeft (x * a))
         (Submodule.span Rᵐᵒᵖ ({a ^ l} : Set R)).toAddSubgroup
         (Ring.elemRightAnnihilator (a ^ l)).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulLeft (a * x))
           (Submodule.span Rᵐᵒᵖ ({a ^ l} : Set R)).toAddSubgroup
           (Ring.elemRightAnnihilator (a ^ l)).toAddSubgroup ∧
         Ring.elemRightAnnihilator (a ^ l) ≤ Ring.elemRightAnnihilator x,
       EqProjector (AddMonoidHom.mulRight (x * a))
         (Submodule.span R ({a ^ l} : Set R)).toAddSubgroup
         (Ring.elemLeftAnnihilator (a ^ l)).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulRight (a * x))
           (Submodule.span R ({a ^ l} : Set R)).toAddSubgroup
           (Ring.elemLeftAnnihilator (a ^ l)).toAddSubgroup ∧
         Submodule.span R ({x} : Set R) ≤ Submodule.span R ({a ^ l} : Set R),
       EqProjector (AddMonoidHom.mulRight (x * a))
         (Submodule.span R ({a ^ l} : Set R)).toAddSubgroup
         (Ring.elemLeftAnnihilator (a ^ l)).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulRight (a * x))
           (Submodule.span R ({a ^ l} : Set R)).toAddSubgroup
           (Ring.elemLeftAnnihilator (a ^ l)).toAddSubgroup ∧
         Ring.elemLeftAnnihilator (a ^ l) ≤ Ring.elemLeftAnnihilator x] := by
  have hD_iff : (IsDrazinInvertible a ∧ posDrazinIndex a ≤ l ∧ x = drazinInverse a) ↔
      IsDrazinInverseOf a x l :=
    ⟨fun ⟨ha, hle, hx⟩ ↦ hx ▸ ha.isDrazinInverseOf_posDrazinIndex.mono hle,
      fun h ↦ ⟨⟨x, l, h⟩, h.posDrazinIndex_le hl, h.eq_drazinInverse⟩⟩
  simpa only [hD_iff] using isDrazinInverseOf_projector_tfae a x l

/-- Arbitrary `ℕ`-index variant (`drazinIndex a ≤ l`, including `l = 0` for units) of
`isDrazinInvertible_projector_tfae`. -/
theorem isDrazinInvertible_projector_tfae_nat (a x : R) (l : ℕ) :
    List.TFAE
      [IsDrazinInvertible a ∧ drazinIndex a ≤ l ∧ x = drazinInverse a,
       EqProjector (AddMonoidHom.mulLeft (x * a))
         (Submodule.span Rᵐᵒᵖ ({a ^ l} : Set R)).toAddSubgroup
         (Ring.elemRightAnnihilator (a ^ l)).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulLeft (a * x))
           (Submodule.span Rᵐᵒᵖ ({a ^ l} : Set R)).toAddSubgroup
           (Ring.elemRightAnnihilator (a ^ l)).toAddSubgroup ∧
         Submodule.span Rᵐᵒᵖ ({x} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({a ^ l} : Set R),
       EqProjector (AddMonoidHom.mulLeft (x * a))
         (Submodule.span Rᵐᵒᵖ ({a ^ l} : Set R)).toAddSubgroup
         (Ring.elemRightAnnihilator (a ^ l)).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulLeft (a * x))
           (Submodule.span Rᵐᵒᵖ ({a ^ l} : Set R)).toAddSubgroup
           (Ring.elemRightAnnihilator (a ^ l)).toAddSubgroup ∧
         Ring.elemRightAnnihilator (a ^ l) ≤ Ring.elemRightAnnihilator x,
       EqProjector (AddMonoidHom.mulRight (x * a))
         (Submodule.span R ({a ^ l} : Set R)).toAddSubgroup
         (Ring.elemLeftAnnihilator (a ^ l)).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulRight (a * x))
           (Submodule.span R ({a ^ l} : Set R)).toAddSubgroup
           (Ring.elemLeftAnnihilator (a ^ l)).toAddSubgroup ∧
         Submodule.span R ({x} : Set R) ≤ Submodule.span R ({a ^ l} : Set R),
       EqProjector (AddMonoidHom.mulRight (x * a))
         (Submodule.span R ({a ^ l} : Set R)).toAddSubgroup
         (Ring.elemLeftAnnihilator (a ^ l)).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulRight (a * x))
           (Submodule.span R ({a ^ l} : Set R)).toAddSubgroup
           (Ring.elemLeftAnnihilator (a ^ l)).toAddSubgroup ∧
         Ring.elemLeftAnnihilator (a ^ l) ≤ Ring.elemLeftAnnihilator x] := by
  have hD_iff : (IsDrazinInvertible a ∧ drazinIndex a ≤ l ∧ x = drazinInverse a) ↔
      IsDrazinInverseOf a x l :=
    ⟨fun ⟨ha, hle, hx⟩ ↦ hx ▸ ha.isDrazinInverseOf_iff_drazinIndex_le.mpr hle,
      fun h ↦ ⟨⟨x, l, h⟩, h.drazinIndex_le, h.eq_drazinInverse⟩⟩
  simpa only [hD_iff] using isDrazinInverseOf_projector_tfae a x l

/-- Counterexample refuting item (5) of  (`main.tex:887`) as
printed with ${}_{xa}\varphi = {}_{xa}\varphi = \rho_{\mathcal{R}a^l,\mathrm{lann}(a^l)}$:
in $M_2(\mathbb{R})$ with $l = 1$, $a = E_{11}$, and $x = E_{11} + E_{12}$, both
${}_{xa}\varphi = \rho_{\mathcal{R}a^1,\mathrm{lann}(a^1)}$ and
$\mathrm{lann}(a^1) \subseteq \mathrm{lann}(x)$ hold, yet $a x \neq x a$ and $x \neq a^D$. -/
theorem exists_matrix_mulRight_eqProjector_leftAnnihilator_le_not_isDrazinInverse :
    ∃ (a x : Matrix (Fin 2) (Fin 2) ℝ),
      EqProjector (AddMonoidHom.mulRight (x * a))
        (Submodule.span (Matrix (Fin 2) (Fin 2) ℝ) ({a ^ 1} : Set _)).toAddSubgroup
        (Ring.elemLeftAnnihilator (a ^ 1)).toAddSubgroup ∧
      Ring.elemLeftAnnihilator (a ^ 1) ≤ Ring.elemLeftAnnihilator x ∧
      a * x ≠ x * a ∧ x ≠ drazinInverse a := by
  let a : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let x : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
  have hxa : x * a = a := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, x, Matrix.mul_apply, Fin.sum_univ_two]
  have ha2 : IsIdempotentElem a := by
    rw [IsIdempotentElem]; ext i j
    fin_cases i <;> fin_cases j <;> simp [a, Matrix.mul_apply, Fin.sum_univ_two]
  have hP : EqProjector (AddMonoidHom.mulRight (x * a))
      (Submodule.span (Matrix (Fin 2) (Fin 2) ℝ) ({a ^ 1} : Set _)).toAddSubgroup
      (Ring.elemLeftAnnihilator (a ^ 1)).toAddSubgroup := by
    rw [pow_one, hxa]
    exact eqProjector_mulRight_iff.mpr ⟨ha2, rfl, rfl⟩
  have hlann : Ring.elemLeftAnnihilator (a ^ 1) ≤ Ring.elemLeftAnnihilator x := by
    intro r hr
    rw [pow_one, Ring.mem_leftAnnihilator_iff] at hr
    rw [Ring.mem_leftAnnihilator_iff]
    have h00 : r 0 0 = 0 := by
      have := congrFun (congrFun hr 0) 0
      simpa [a, Matrix.mul_apply, Fin.sum_univ_two] using this
    have h10 : r 1 0 = 0 := by
      have := congrFun (congrFun hr 1) 0
      simpa [a, Matrix.mul_apply, Fin.sum_univ_two] using this
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x, Matrix.mul_apply, Fin.sum_univ_two, h00, h10]
  have hcomm : a * x ≠ x * a := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [a, x, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hd : drazinInverse a = a := by
    have hD : IsDrazinInverseOf a a 1 := isDrazinInverseOf_iff_pow_succ_mul.mpr
      ⟨Commute.refl a, by rw [ha2.eq, ha2.eq], by rw [pow_two, pow_one, ha2.eq, ha2.eq]⟩
    exact hD.eq_drazinInverse.symm
  have hne : x ≠ drazinInverse a := by
    rw [hd]; intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [a, x] at h01
  exact ⟨a, x, hP, hlann, hcomm, hne⟩

end OneFiveAndDrazinProjectors

end Papers.arxiv_2304_06149
