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

public import Papers.arxiv_2304_06149.EquationsAndAnnihilators
public import Papers.arxiv_2304_06149.Projectors
public import Papers.arxiv_2304_06149.BasicProjectorRelations
public import Papers.arxiv_2304_06149.ReflexivePrescribedExpressions
public import Papers.arxiv_2304_06149.OrthogonalAndCoreClasses
public import Papers.arxiv_2304_06149.WeightedMoorePenroseAndCore
public import PaperLib.RingTheory.CoreInverse.Basic

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.TFAE

/-!
# The $w$-Core, Dual $v$-Core, Right $w$-Core, and Left Dual $v$-Core Inverses

Sections 7.2.3–7.2.4 (`main.tex:2252–2478`) of Morillas (*Generalized inverses, ideals, and
projectors in rings*, `arXiv:2304.06149v4`) under standard Lean axioms.

## Main declarations & source correspondence (`arXiv:2304.06149v4`, `main.tex:2252–2478`)

- **Section 7.2.3 — The $w$-core and dual $v$-core inverses (`2252–2393`)**:
  - `IsWCoreInverse`, `HasWCoreInverse`, `wCoreInverse`, uniqueness (`IsWCoreInverse.eq`,
    `IsWCoreInverse.eq_wCoreInverse`, `HasWCoreInverse.existsUnique`), and $w = 1$ specialization
    (`isWCoreInverse_one_iff_isCoreInverseOf`, `hasWCoreInverse_one_iff`, `wCoreInverse_one`).
  - `IsVDualCoreInverse`, `HasVDualCoreInverse`, `vDualCoreInverse`, uniqueness, and $v = 1$
    specialization (`isVDualCoreInverse_one_iff_isDualCoreInverseOf`,
    `hasVDualCoreInverse_one_iff`, `vDualCoreInverse_one`).
  -  (`2266–2287`) &  (`2290–2298`):
    `isWCoreInverse_tfae` and `isVDualCoreInverse_tfae`.
  - Prescribed `{1,2}`-inverse characterizations (`2299–2311`, repaired for $aw$ and $va$):
    `isCoreInverseOf_iff_isReflexive*Inverse`, `isDualCoreInverseOf_iff_isReflexive*Inverse`,
    `IsWCoreInverse.isReflexive*Inverse`, `HasWCoreInverse.wCoreInverse_eq_reflexive*Inverse`,
    `IsVDualCoreInverse.isReflexive*Inverse`, and
    `HasVDualCoreInverse.vDualCoreInverse_eq_reflexive*Inverse`.
  - Projector-and-inclusion characterizations (`2313–2382`, `(E wCI 1p)–(2b)` repaired with $xb$
    and `(E vDCI 1p)–(2b)`): `isWCoreInverse_iff_projector_and_inclusion` and
    `isVDualCoreInverse_iff_projector_and_inclusion`.
  - Unweighted specializations (`2383–2393`): `isCoreInverseOf_iff_projector_and_inclusion`,
    `isDualCoreInverseOf_iff_projector_and_inclusion`, and bounded-operator shift connections
    `leftShiftOp_rightShiftOp_not_eqProjector_swap` and
    `rightShiftOp_leftShiftOp_not_eqProjector_mul`.
- **Section 7.2.4 — The right $w$-core and left dual $v$-core inverses (`2396–2478`)**:
  - `IsRightWCoreInverse`, `IsLeftVDualCoreInverse`, and $w = 1$ / $v = 1$ specializations.
  -  (`2405–2413`) &  (`2418–2426`):
    `isRightWCoreInverse_tfae` and `isLeftVDualCoreInverse_tfae`.
  - Projector characterizations (`2427–2478`, `(E rwCI 1p)–(2a)` and `(E lvDCI 1p)–(2a)` repaired):
    `isRightWCoreInverse_iff_projector` and `isLeftVDualCoreInverse_iff_projector`.

## Formalization Notes

Four typographical misprints in Sections 7.2.3–7.2.4 are refuted in `ℝ` under standard Lean
axioms and repaired in the corresponding theorems above:

1. `main.tex:2299–2311` writes $a^{\mathrm{core},w}$ and $a_{\mathrm{core},v}$ as prescribed
   `{1,2}`-inverses of $a$ rather than of $aw$ and $va$; refuted by
   `real_wCoreInverse_not_semigroupInverse_counterexample`.
2. `main.tex:2326–2330` (`(E wCI 1p)–(4p)`) prints $\varphi_{xa}$ and ${}_{xa}\varphi$ in place
   of $\varphi_{xb}$ and ${}_{xb}\varphi$ ($b = aw$); refuted by
   `real_wCoreInverse_literal_projector_xa_counterexample`.
3. `main.tex:2439–2440` (`(E rwCI 2p)`) prints
   ${}_{ax}\varphi = \rho_{\mathcal{R}a^*,\mathrm{lann}(a)}$ in place of
   ${}_{awx}\varphi = \rho_{\mathcal{R}(aw)^*,\mathrm{lann}(aw)}$; refuted by
   `real_rightWCoreInverse_literal_projector_ax_counterexample`.
4. `main.tex:2465–2466` (`(E lvDCI 2p)`) prints
   ${}_{xa}\varphi = \rho_{\mathcal{R}a,\mathrm{lann}(a^*)}$ in place of
   ${}_{xva}\varphi = \rho_{\mathcal{R}(va),\mathrm{lann}((va)^*)}$; refuted by
   `real_leftVDualCoreInverse_literal_projector_xa_counterexample`.
-/

public section

namespace Papers.arxiv_2304_06149

open AddMonoidHom (mulLeft mulRight)
open Ring (elemLeftAnnihilator elemRightAnnihilator)

/-! ### Private annihilator helpers -/

section AnnihilatorHelpers

variable {R : Type*} [Ring R]

private lemma lann_le_of_span_right_le {a b : R}
    (h : Submodule.span Rᵐᵒᵖ ({a} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({b} : Set R)) :
    elemLeftAnnihilator b ≤ elemLeftAnnihilator a := by
  obtain ⟨u, hu⟩ := mem_span_singleton_right_iff.mp (h (Submodule.subset_span rfl))
  intro r hr
  rw [Ring.mem_leftAnnihilator_iff] at hr ⊢
  rw [← hu, ← mul_assoc, hr, zero_mul]

private lemma rann_le_of_span_left_le {a b : R}
    (h : Submodule.span R ({a} : Set R) ≤ Submodule.span R ({b} : Set R)) :
    elemRightAnnihilator b ≤ elemRightAnnihilator a := by
  obtain ⟨u, hu⟩ := mem_span_singleton_left_iff.mp (h (Submodule.subset_span rfl))
  intro r hr
  rw [Ring.mem_rightAnnihilator_iff] at hr ⊢
  rw [← hu, mul_assoc, hr, mul_zero]

end AnnihilatorHelpers

/-! ### Section 7.2.3: The $w$-core and dual $v$-core inverses -/

section WCoreAndVDualCore

variable {R : Type*} [Ring R] [StarRing R]

/-! #### The $w$-core inverse -/

/-- The $w$-core inverse predicate: `(a * w * x)* = a * w * x`, `x * a * w * a = a`, and
`a * w * x ^ 2 = x`. -/
def IsWCoreInverse (a w x : R) : Prop :=
  IsSelfAdjoint (a * w * x) ∧ x * a * w * a = a ∧ a * w * x ^ 2 = x

/-- Definitional unfolding of `IsWCoreInverse`. -/
theorem isWCoreInverse_def (a w x : R) :
    IsWCoreInverse a w x =
      (IsSelfAdjoint (a * w * x) ∧ x * a * w * a = a ∧ a * w * x ^ 2 = x) := (rfl)

/-- Equational characterization of `IsWCoreInverse`. -/
@[simp, grind =]
theorem isWCoreInverse_iff {a w x : R} :
    IsWCoreInverse a w x ↔
      star (a * w * x) = a * w * x ∧ x * a * w * a = a ∧ a * w * x ^ 2 = x := by
  rw [isWCoreInverse_def, IsSelfAdjoint]

/-- Existence of the $w$-core inverse $a^{\mathrm{core},w}$. -/
def HasWCoreInverse (a w : R) : Prop :=
  ∃ x : R, IsWCoreInverse a w x

/-- Definitional unfolding of `HasWCoreInverse`. -/
theorem hasWCoreInverse_def (a w : R) :
    HasWCoreInverse a w = ∃ x : R, IsWCoreInverse a w x := (rfl)

/-- Existential characterization of `HasWCoreInverse`. -/
@[grind =]
theorem hasWCoreInverse_iff {a w : R} :
    HasWCoreInverse a w ↔ ∃ x : R, IsWCoreInverse a w x := Iff.rfl

/-- Chosen $w$-core inverse $a^{\mathrm{core},w}$, defaulting to `0` if none exists. -/
noncomputable def wCoreInverse (a w : R) : R := by
  classical exact if h : HasWCoreInverse a w then
    Classical.choose (hasWCoreInverse_iff.mp h) else 0

/-- Definitional unfolding of `wCoreInverse`. -/
theorem wCoreInverse_def (a w : R) :
    wCoreInverse a w = (by
      classical exact if h : HasWCoreInverse a w then
        Classical.choose (hasWCoreInverse_iff.mp h) else 0) := (rfl)

/-- Specification of the chosen `wCoreInverse` when `HasWCoreInverse a w` holds. -/
lemma HasWCoreInverse.wCoreInverse_spec {a w : R} (h : HasWCoreInverse a w) :
    IsWCoreInverse a w (wCoreInverse a w) := by
  rw [wCoreInverse_def]; split_ifs
  exact Classical.choose_spec (hasWCoreInverse_iff.mp h)

/-- Default value `wCoreInverse a w = 0` when no $w$-core inverse exists. -/
lemma wCoreInverse_eq_zero_of_not {a w : R} (h : ¬ HasWCoreInverse a w) :
    wCoreInverse a w = 0 := by
  rw [wCoreInverse_def]; split_ifs; rfl

/-- Any $w$-core inverse of `a` is the core inverse of `a * w`. -/
theorem IsWCoreInverse.isCoreInverseOf_mul {a w x : R} (h : IsWCoreInverse a w x) :
    StarRing.IsCoreInverseOf (a * w) x := by
  rcases isWCoreInverse_iff.mp h with ⟨h3, h6, h7⟩
  rw [StarRing.isCoreInverseOf_iff_three_eqs]
  refine ⟨h3, ?_, h7⟩
  calc x * (a * w) ^ 2 = (x * a * w * a) * w := by rw [sq]; simp only [mul_assoc]
    _ = a * w := by rw [h6]

/-- Uniqueness of the $w$-core inverse of `a`. -/
theorem IsWCoreInverse.eq {a w x₁ x₂ : R} (h₁ : IsWCoreInverse a w x₁)
    (h₂ : IsWCoreInverse a w x₂) : x₁ = x₂ :=
  h₁.isCoreInverseOf_mul.unique h₂.isCoreInverseOf_mul

/-- Any $w$-core inverse coincides with `wCoreInverse a w`. -/
lemma IsWCoreInverse.eq_wCoreInverse {a w x : R} (h : IsWCoreInverse a w x) :
    x = wCoreInverse a w :=
  h.eq (HasWCoreInverse.wCoreInverse_spec ⟨x, h⟩)

/-- Existence implies unique existence for the $w$-core inverse. -/
lemma HasWCoreInverse.existsUnique {a w : R} (h : HasWCoreInverse a w) :
    ∃! x : R, IsWCoreInverse a w x :=
  ⟨_, h.wCoreInverse_spec, fun _ hy ↦ hy.eq_wCoreInverse⟩

/-- Specialization at $w = 1$: `IsWCoreInverse a 1 x` coincides with
`StarRing.IsCoreInverseOf a x`. -/
theorem isWCoreInverse_one_iff_isCoreInverseOf {a x : R} :
    IsWCoreInverse a 1 x ↔ StarRing.IsCoreInverseOf a x := by
  rw [isWCoreInverse_iff, StarRing.isCoreInverseOf_iff_three_eqs]
  simp only [mul_one, sq, mul_assoc]

/-- Existence specialization $a^{\mathrm{core},1} = a^{\mathrm{core}}$. -/
theorem hasWCoreInverse_one_iff {a : R} :
    HasWCoreInverse a 1 ↔ StarRing.IsCoreInvertible a := by
  simp only [hasWCoreInverse_iff, StarRing.isCoreInvertible_iff,
    isWCoreInverse_one_iff_isCoreInverseOf]

/-- Witness equality $a^{\mathrm{core},1} = a^{\mathrm{core}}$. -/
theorem wCoreInverse_one (a : R) : wCoreInverse a 1 = StarRing.coreInverse a := by
  by_cases h : StarRing.IsCoreInvertible a
  · exact (isWCoreInverse_one_iff_isCoreInverseOf.mp
      ((hasWCoreInverse_one_iff.mpr h).wCoreInverse_spec)).eq_coreInverse
  · rw [wCoreInverse_eq_zero_of_not (mt hasWCoreInverse_one_iff.mp h),
      StarRing.coreInverse_eq_zero_of_not_isCoreInvertible h]

/-- Characterization of the $w$-core inverse via the core inverse of `a * w` and ideal or
left-annihilator inclusion. -/
theorem isWCoreInverse_tfae (a w x : R) :
    List.TFAE
      [IsWCoreInverse a w x,
       StarRing.IsCoreInverseOf (a * w) x ∧
         Submodule.span Rᵐᵒᵖ ({a} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({a * w} : Set R),
       StarRing.IsCoreInverseOf (a * w) x ∧
         elemLeftAnnihilator (a * w) ≤ elemLeftAnnihilator a] := by
  tfae_have 1 → 2 := fun h ↦ by
    have hc := h.isCoreInverseOf_mul
    have hs : IsSemigroupInverse (a * w) x :=
      isSemigroupInverse_iff.mpr ⟨(StarRing.isCoreInverseOf_iff.mp hc).1,
        (StarRing.isCoreInverseOf_iff.mp hc).2.1⟩
    have hproj := isSemigroupInverse_iff_eqProjector_mulLeft_swap.mp hs
    have hspan : Submodule.span Rᵐᵒᵖ ({x} : Set R) = Submodule.span Rᵐᵒᵖ ({a * w} : Set R) :=
      (StarRing.isCoreInverseOf_iff_span.mp hc).2.1
    rw [hspan] at hproj
    have ha : a ∈ Submodule.span Rᵐᵒᵖ ({a * w} : Set R) := by
      have hmem : mulLeft (x * (a * w)) a ∈
          (Submodule.span Rᵐᵒᵖ ({a * w} : Set R)).toAddSubgroup :=
        hproj.apply_mem a
      simpa only [AddMonoidHom.coe_mulLeft, ← mul_assoc, (isWCoreInverse_iff.mp h).2.1,
        Submodule.mem_toAddSubgroup] using hmem
    exact ⟨hc, (Submodule.span_singleton_le_iff_mem _ _).mpr ha⟩
  tfae_have 2 → 3 := fun ⟨hc, hle⟩ ↦ ⟨hc, lann_le_of_span_right_le hle⟩
  tfae_have 3 → 1 := fun ⟨hc, hle⟩ ↦ by
    rcases StarRing.isCoreInverseOf_iff.mp hc with ⟨_, _, h3, h6, h7⟩
    have h1sub : 1 - x * (a * w) ∈ elemLeftAnnihilator (a * w) := by
      rw [Ring.mem_leftAnnihilator_iff, sub_mul, one_mul,
        show x * (a * w) * (a * w) = x * (a * w) ^ 2 by rw [sq, mul_assoc], h6, sub_self]
    have h1a := Ring.mem_leftAnnihilator_iff.mp (hle h1sub)
    rw [sub_mul, one_mul, sub_eq_zero] at h1a
    exact isWCoreInverse_iff.mpr ⟨h3, by simpa only [← mul_assoc] using h1a.symm, h7⟩
  tfae_finish

/-! #### The dual $v$-core inverse -/

/-- The dual $v$-core inverse predicate: `(x * v * a)* = x * v * a`, `a * v * a * x = a`, and
`x ^ 2 * v * a = x`. -/
def IsVDualCoreInverse (a v x : R) : Prop :=
  IsSelfAdjoint (x * v * a) ∧ a * v * a * x = a ∧ x ^ 2 * v * a = x

/-- Definitional unfolding of `IsVDualCoreInverse`. -/
theorem isVDualCoreInverse_def (a v x : R) :
    IsVDualCoreInverse a v x =
      (IsSelfAdjoint (x * v * a) ∧ a * v * a * x = a ∧ x ^ 2 * v * a = x) := (rfl)

/-- Equational characterization of `IsVDualCoreInverse`. -/
@[simp, grind =]
theorem isVDualCoreInverse_iff {a v x : R} :
    IsVDualCoreInverse a v x ↔
      star (x * v * a) = x * v * a ∧ a * v * a * x = a ∧ x ^ 2 * v * a = x := by
  rw [isVDualCoreInverse_def, IsSelfAdjoint]

/-- Existence of the dual $v$-core inverse $a_{\mathrm{core},v}$. -/
def HasVDualCoreInverse (a v : R) : Prop :=
  ∃ x : R, IsVDualCoreInverse a v x

/-- Definitional unfolding of `HasVDualCoreInverse`. -/
theorem hasVDualCoreInverse_def (a v : R) :
    HasVDualCoreInverse a v = ∃ x : R, IsVDualCoreInverse a v x := (rfl)

/-- Existential characterization of `HasVDualCoreInverse`. -/
@[grind =]
theorem hasVDualCoreInverse_iff {a v : R} :
    HasVDualCoreInverse a v ↔ ∃ x : R, IsVDualCoreInverse a v x := Iff.rfl

/-- Chosen dual $v$-core inverse $a_{\mathrm{core},v}$, defaulting to `0` if none exists. -/
noncomputable def vDualCoreInverse (a v : R) : R := by
  classical exact if h : HasVDualCoreInverse a v then
    Classical.choose (hasVDualCoreInverse_iff.mp h) else 0

/-- Definitional unfolding of `vDualCoreInverse`. -/
theorem vDualCoreInverse_def (a v : R) :
    vDualCoreInverse a v = (by
      classical exact if h : HasVDualCoreInverse a v then
        Classical.choose (hasVDualCoreInverse_iff.mp h) else 0) := (rfl)

/-- Specification of the chosen `vDualCoreInverse` when `HasVDualCoreInverse a v` holds. -/
lemma HasVDualCoreInverse.vDualCoreInverse_spec {a v : R} (h : HasVDualCoreInverse a v) :
    IsVDualCoreInverse a v (vDualCoreInverse a v) := by
  rw [vDualCoreInverse_def]; split_ifs
  exact Classical.choose_spec (hasVDualCoreInverse_iff.mp h)

/-- Default value `vDualCoreInverse a v = 0` when no dual $v$-core inverse exists. -/
lemma vDualCoreInverse_eq_zero_of_not {a v : R} (h : ¬ HasVDualCoreInverse a v) :
    vDualCoreInverse a v = 0 := by
  rw [vDualCoreInverse_def]; split_ifs; rfl

/-- Any dual $v$-core inverse of `a` is the dual core inverse of `v * a`. -/
theorem IsVDualCoreInverse.isDualCoreInverseOf_mul {a v x : R} (h : IsVDualCoreInverse a v x) :
    StarRing.IsDualCoreInverseOf (v * a) x := by
  rcases isVDualCoreInverse_iff.mp h with ⟨h4, h8, h9⟩
  rw [StarRing.isDualCoreInverseOf_iff_three_eqs]
  refine ⟨by simpa only [mul_assoc] using h4, ?_, by simpa only [mul_assoc] using h9⟩
  calc (v * a) ^ 2 * x = v * (a * v * a * x) := by rw [sq]; simp only [mul_assoc]
    _ = v * a := by rw [h8]

/-- Uniqueness of the dual $v$-core inverse of `a`. -/
theorem IsVDualCoreInverse.eq {a v x₁ x₂ : R} (h₁ : IsVDualCoreInverse a v x₁)
    (h₂ : IsVDualCoreInverse a v x₂) : x₁ = x₂ :=
  h₁.isDualCoreInverseOf_mul.unique h₂.isDualCoreInverseOf_mul

/-- Any dual $v$-core inverse coincides with `vDualCoreInverse a v`. -/
lemma IsVDualCoreInverse.eq_vDualCoreInverse {a v x : R} (h : IsVDualCoreInverse a v x) :
    x = vDualCoreInverse a v :=
  h.eq (HasVDualCoreInverse.vDualCoreInverse_spec ⟨x, h⟩)

/-- Existence implies unique existence for the dual $v$-core inverse. -/
lemma HasVDualCoreInverse.existsUnique {a v : R} (h : HasVDualCoreInverse a v) :
    ∃! x : R, IsVDualCoreInverse a v x :=
  ⟨_, h.vDualCoreInverse_spec, fun _ hy ↦ hy.eq_vDualCoreInverse⟩

/-- Specialization at $v = 1$: `IsVDualCoreInverse a 1 x` coincides with
`StarRing.IsDualCoreInverseOf a x`. -/
theorem isVDualCoreInverse_one_iff_isDualCoreInverseOf {a x : R} :
    IsVDualCoreInverse a 1 x ↔ StarRing.IsDualCoreInverseOf a x := by
  rw [isVDualCoreInverse_iff, StarRing.isDualCoreInverseOf_iff_three_eqs]
  simp only [mul_one, sq, mul_assoc]

/-- Existence specialization $a_{\mathrm{core},1} = a_{\mathrm{core}}$. -/
theorem hasVDualCoreInverse_one_iff {a : R} :
    HasVDualCoreInverse a 1 ↔ StarRing.IsDualCoreInvertible a := by
  simp only [hasVDualCoreInverse_iff, StarRing.isDualCoreInvertible_iff,
    isVDualCoreInverse_one_iff_isDualCoreInverseOf]

/-- Witness equality $a_{\mathrm{core},1} = a_{\mathrm{core}}$. -/
theorem vDualCoreInverse_one (a : R) : vDualCoreInverse a 1 = StarRing.dualCoreInverse a := by
  by_cases h : StarRing.IsDualCoreInvertible a
  · exact (isVDualCoreInverse_one_iff_isDualCoreInverseOf.mp
      ((hasVDualCoreInverse_one_iff.mpr h).vDualCoreInverse_spec)).eq_dualCoreInverse
  · rw [vDualCoreInverse_eq_zero_of_not (mt hasVDualCoreInverse_one_iff.mp h),
      StarRing.dualCoreInverse_eq_zero_of_not_isDualCoreInvertible h]

/-- Characterization of the dual $v$-core inverse via the dual core inverse of `v * a` and ideal
or right-annihilator inclusion. -/
theorem isVDualCoreInverse_tfae (a v x : R) :
    List.TFAE
      [IsVDualCoreInverse a v x,
       StarRing.IsDualCoreInverseOf (v * a) x ∧
         Submodule.span R ({a} : Set R) ≤ Submodule.span R ({v * a} : Set R),
       StarRing.IsDualCoreInverseOf (v * a) x ∧
         elemRightAnnihilator (v * a) ≤ elemRightAnnihilator a] := by
  tfae_have 1 → 2 := fun h ↦ by
    have hc := h.isDualCoreInverseOf_mul
    have hs : IsSemigroupInverse (v * a) x :=
      isSemigroupInverse_iff.mpr ⟨(StarRing.isDualCoreInverseOf_iff.mp hc).1,
        (StarRing.isDualCoreInverseOf_iff.mp hc).2.1⟩
    have hproj := isSemigroupInverse_iff_eqProjector_mulRight_mul.mp hs
    have hspan : Submodule.span R ({x} : Set R) = Submodule.span R ({v * a} : Set R) :=
      (StarRing.isDualCoreInverseOf_iff_span.mp hc).2.2
    rw [hspan] at hproj
    have ha : a ∈ Submodule.span R ({v * a} : Set R) := by
      have hmem : mulRight (v * a * x) a ∈ (Submodule.span R ({v * a} : Set R)).toAddSubgroup :=
        hproj.apply_mem a
      simpa only [AddMonoidHom.mulRight_apply, ← mul_assoc, (isVDualCoreInverse_iff.mp h).2.1,
        Submodule.mem_toAddSubgroup] using hmem
    exact ⟨hc, (Submodule.span_singleton_le_iff_mem _ _).mpr ha⟩
  tfae_have 2 → 3 := fun ⟨hc, hle⟩ ↦ ⟨hc, rann_le_of_span_left_le hle⟩
  tfae_have 3 → 1 := fun ⟨hc, hle⟩ ↦ by
    rcases StarRing.isDualCoreInverseOf_iff.mp hc with ⟨_, _, h4, h8, h9⟩
    have h1sub : 1 - (v * a) * x ∈ elemRightAnnihilator (v * a) := by
      rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_one,
        show (v * a) * ((v * a) * x) = (v * a) ^ 2 * x by rw [sq, ← mul_assoc], h8, sub_self]
    have ha1 := Ring.mem_rightAnnihilator_iff.mp (hle h1sub)
    rw [mul_sub, mul_one, sub_eq_zero] at ha1
    exact isVDualCoreInverse_iff.mpr
      ⟨by simpa only [← mul_assoc] using h4, by simpa only [← mul_assoc] using ha1.symm,
        by simpa only [← mul_assoc] using h9⟩
  tfae_finish

/-! #### Prescribed `{1,2}`-inverse characterizations (repaired for `a * w` and `v * a`) -/

/-- Core inverse as a prescribed `{1,2}`-inverse with `xR = aR` and `rann(x) = rann(a*)`. -/
theorem isCoreInverseOf_iff_isReflexiveRprinRannInverse {a x : R} :
    StarRing.IsCoreInverseOf a x ↔
      IsReflexiveRprinRannInverse a (Submodule.span Rᵐᵒᵖ ({a} : Set R))
        (elemRightAnnihilator (star a)) x := by
  rw [← isECoreInverse_one_iff_isCoreInverseOf]
  simpa only [Units.val_one, mul_one] using
    isECoreInverse_iff_isReflexiveRprinRannInverse (a := a) (x := x) (e := (1 : Rˣ))
      (IsSelfAdjoint.one R)

/-- Core inverse as a prescribed `{1,2}`-inverse with `Rx = Ra*` and `lann(x) = lann(a)`. -/
theorem isCoreInverseOf_iff_isReflexiveLprinLannInverse {a x : R} :
    StarRing.IsCoreInverseOf a x ↔
      IsReflexiveLprinLannInverse a (Submodule.span R ({star a} : Set R))
        (elemLeftAnnihilator a) x := by
  rw [← isECoreInverse_one_iff_isCoreInverseOf]
  simpa only [Units.val_one, mul_one] using
    isECoreInverse_iff_isReflexiveLprinLannInverse (a := a) (x := x) (e := (1 : Rˣ))
      (IsSelfAdjoint.one R)

/-- Core inverse as a prescribed `{1,2}`-inverse with `xR = aR` and `Rx = Ra*`. -/
theorem isCoreInverseOf_iff_isReflexiveRprinLprinInverse {a x : R} :
    StarRing.IsCoreInverseOf a x ↔
      IsReflexiveRprinLprinInverse a (Submodule.span Rᵐᵒᵖ ({a} : Set R))
        (Submodule.span R ({star a} : Set R)) x := by
  rw [← isECoreInverse_one_iff_isCoreInverseOf]
  simpa only [Units.val_one, mul_one] using
    isECoreInverse_iff_isReflexiveRprinLprinInverse (a := a) (x := x) (e := (1 : Rˣ))
      (IsSelfAdjoint.one R)

/-- Core inverse as a prescribed `{1,2}`-inverse with `rann(x) = rann(a*)` and
`lann(x) = lann(a)`. -/
theorem isCoreInverseOf_iff_isReflexiveRannLannInverse {a x : R} :
    StarRing.IsCoreInverseOf a x ↔
      IsReflexiveRannLannInverse a (elemRightAnnihilator (star a))
        (elemLeftAnnihilator a) x := by
  rw [← isECoreInverse_one_iff_isCoreInverseOf]
  simpa only [Units.val_one, mul_one] using
    isECoreInverse_iff_isReflexiveRannLannInverse (a := a) (x := x) (e := (1 : Rˣ))
      (IsSelfAdjoint.one R)

/-- Dual core inverse as a prescribed `{1,2}`-inverse with `xR = a*R` and `rann(x) = rann(a)`. -/
theorem isDualCoreInverseOf_iff_isReflexiveRprinRannInverse {a x : R} :
    StarRing.IsDualCoreInverseOf a x ↔
      IsReflexiveRprinRannInverse a (Submodule.span Rᵐᵒᵖ ({star a} : Set R))
        (elemRightAnnihilator a) x := by
  rw [← isFDualCoreInverse_one_iff_isDualCoreInverseOf]
  simpa only [inv_one, Units.val_one, one_mul] using
    isFDualCoreInverse_iff_isReflexiveRprinRannInverse (a := a) (x := x) (f := (1 : Rˣ))
      (IsSelfAdjoint.one R)

/-- Dual core inverse as a prescribed `{1,2}`-inverse with `Rx = Ra` and `lann(x) = lann(a*)`. -/
theorem isDualCoreInverseOf_iff_isReflexiveLprinLannInverse {a x : R} :
    StarRing.IsDualCoreInverseOf a x ↔
      IsReflexiveLprinLannInverse a (Submodule.span R ({a} : Set R))
        (elemLeftAnnihilator (star a)) x := by
  rw [← isFDualCoreInverse_one_iff_isDualCoreInverseOf]
  simpa only [inv_one, Units.val_one, one_mul] using
    isFDualCoreInverse_iff_isReflexiveLprinLannInverse (a := a) (x := x) (f := (1 : Rˣ))
      (IsSelfAdjoint.one R)

/-- Dual core inverse as a prescribed `{1,2}`-inverse with `xR = a*R` and `Rx = Ra`. -/
theorem isDualCoreInverseOf_iff_isReflexiveRprinLprinInverse {a x : R} :
    StarRing.IsDualCoreInverseOf a x ↔
      IsReflexiveRprinLprinInverse a (Submodule.span Rᵐᵒᵖ ({star a} : Set R))
        (Submodule.span R ({a} : Set R)) x := by
  rw [← isFDualCoreInverse_one_iff_isDualCoreInverseOf]
  simpa only [inv_one, Units.val_one, one_mul] using
    isFDualCoreInverse_iff_isReflexiveRprinLprinInverse (a := a) (x := x) (f := (1 : Rˣ))
      (IsSelfAdjoint.one R)

/-- Dual core inverse as a prescribed `{1,2}`-inverse with `rann(x) = rann(a)` and
`lann(x) = lann(a*)`. -/
theorem isDualCoreInverseOf_iff_isReflexiveRannLannInverse {a x : R} :
    StarRing.IsDualCoreInverseOf a x ↔
      IsReflexiveRannLannInverse a (elemRightAnnihilator a)
        (elemLeftAnnihilator (star a)) x := by
  rw [← isFDualCoreInverse_one_iff_isDualCoreInverseOf]
  simpa only [inv_one, Units.val_one, one_mul] using
    isFDualCoreInverse_iff_isReflexiveRannLannInverse (a := a) (x := x) (f := (1 : Rˣ))
      (IsSelfAdjoint.one R)

/-- A $w$-core inverse of `a` is the prescribed `{1,2}`-inverse of `a * w` with
`rprin = (a * w)R` and `rann = rann((a * w)*)`. -/
theorem IsWCoreInverse.isReflexiveRprinRannInverse {a w x : R} (h : IsWCoreInverse a w x) :
    IsReflexiveRprinRannInverse (a * w) (Submodule.span Rᵐᵒᵖ ({a * w} : Set R))
      (elemRightAnnihilator (star (a * w))) x :=
  isCoreInverseOf_iff_isReflexiveRprinRannInverse.mp h.isCoreInverseOf_mul

/-- A $w$-core inverse of `a` is the prescribed `{1,2}`-inverse of `a * w` with
`lprin = R(a * w)*` and `lann = lann(a * w)`. -/
theorem IsWCoreInverse.isReflexiveLprinLannInverse {a w x : R} (h : IsWCoreInverse a w x) :
    IsReflexiveLprinLannInverse (a * w) (Submodule.span R ({star (a * w)} : Set R))
      (elemLeftAnnihilator (a * w)) x :=
  isCoreInverseOf_iff_isReflexiveLprinLannInverse.mp h.isCoreInverseOf_mul

/-- A $w$-core inverse of `a` is the prescribed `{1,2}`-inverse of `a * w` with
`rprin = (a * w)R` and `lprin = R(a * w)*`. -/
theorem IsWCoreInverse.isReflexiveRprinLprinInverse {a w x : R} (h : IsWCoreInverse a w x) :
    IsReflexiveRprinLprinInverse (a * w) (Submodule.span Rᵐᵒᵖ ({a * w} : Set R))
      (Submodule.span R ({star (a * w)} : Set R)) x :=
  isCoreInverseOf_iff_isReflexiveRprinLprinInverse.mp h.isCoreInverseOf_mul

/-- A $w$-core inverse of `a` is the prescribed `{1,2}`-inverse of `a * w` with
`rann = rann((a * w)*)` and `lann = lann(a * w)`. -/
theorem IsWCoreInverse.isReflexiveRannLannInverse {a w x : R} (h : IsWCoreInverse a w x) :
    IsReflexiveRannLannInverse (a * w) (elemRightAnnihilator (star (a * w)))
      (elemLeftAnnihilator (a * w)) x :=
  isCoreInverseOf_iff_isReflexiveRannLannInverse.mp h.isCoreInverseOf_mul

/-- Witness equality between `wCoreInverse a w` and the `(rprin, rann)` `{1,2}`-inverse of
`a * w`. -/
lemma HasWCoreInverse.wCoreInverse_eq_reflexiveRprinRannInverse {a w : R}
    (h : HasWCoreInverse a w) :
    wCoreInverse a w =
      reflexiveRprinRannInverse (a * w) (Submodule.span Rᵐᵒᵖ ({a * w} : Set R))
        (elemRightAnnihilator (star (a * w))) :=
  h.wCoreInverse_spec.isReflexiveRprinRannInverse.eq_reflexiveRprinRannInverse

/-- Witness equality between `wCoreInverse a w` and the `(lprin, lann)` `{1,2}`-inverse of
`a * w`. -/
lemma HasWCoreInverse.wCoreInverse_eq_reflexiveLprinLannInverse {a w : R}
    (h : HasWCoreInverse a w) :
    wCoreInverse a w =
      reflexiveLprinLannInverse (a * w) (Submodule.span R ({star (a * w)} : Set R))
        (elemLeftAnnihilator (a * w)) :=
  h.wCoreInverse_spec.isReflexiveLprinLannInverse.eq_reflexiveLprinLannInverse

/-- Witness equality between `wCoreInverse a w` and the `(rprin, lprin)` `{1,2}`-inverse of
`a * w`. -/
lemma HasWCoreInverse.wCoreInverse_eq_reflexiveRprinLprinInverse {a w : R}
    (h : HasWCoreInverse a w) :
    wCoreInverse a w =
      reflexiveRprinLprinInverse (a * w) (Submodule.span Rᵐᵒᵖ ({a * w} : Set R))
        (Submodule.span R ({star (a * w)} : Set R)) :=
  h.wCoreInverse_spec.isReflexiveRprinLprinInverse.eq_reflexiveRprinLprinInverse

/-- Witness equality between `wCoreInverse a w` and the `(rann, lann)` `{1,2}`-inverse of
`a * w`. -/
lemma HasWCoreInverse.wCoreInverse_eq_reflexiveRannLannInverse {a w : R}
    (h : HasWCoreInverse a w) :
    wCoreInverse a w =
      reflexiveRannLannInverse (a * w) (elemRightAnnihilator (star (a * w)))
        (elemLeftAnnihilator (a * w)) :=
  h.wCoreInverse_spec.isReflexiveRannLannInverse.eq_reflexiveRannLannInverse

/-- A dual $v$-core inverse of `a` is the prescribed `{1,2}`-inverse of `v * a` with
`rprin = (v * a)*R` and `rann = rann(v * a)`. -/
theorem IsVDualCoreInverse.isReflexiveRprinRannInverse {a v x : R} (h : IsVDualCoreInverse a v x) :
    IsReflexiveRprinRannInverse (v * a) (Submodule.span Rᵐᵒᵖ ({star (v * a)} : Set R))
      (elemRightAnnihilator (v * a)) x :=
  isDualCoreInverseOf_iff_isReflexiveRprinRannInverse.mp h.isDualCoreInverseOf_mul

/-- A dual $v$-core inverse of `a` is the prescribed `{1,2}`-inverse of `v * a` with
`lprin = R(v * a)` and `lann = lann((v * a)*)`. -/
theorem IsVDualCoreInverse.isReflexiveLprinLannInverse {a v x : R} (h : IsVDualCoreInverse a v x) :
    IsReflexiveLprinLannInverse (v * a) (Submodule.span R ({v * a} : Set R))
      (elemLeftAnnihilator (star (v * a))) x :=
  isDualCoreInverseOf_iff_isReflexiveLprinLannInverse.mp h.isDualCoreInverseOf_mul

/-- A dual $v$-core inverse of `a` is the prescribed `{1,2}`-inverse of `v * a` with
`rprin = (v * a)*R` and `lprin = R(v * a)`. -/
theorem IsVDualCoreInverse.isReflexiveRprinLprinInverse {a v x : R} (h : IsVDualCoreInverse a v x) :
    IsReflexiveRprinLprinInverse (v * a) (Submodule.span Rᵐᵒᵖ ({star (v * a)} : Set R))
      (Submodule.span R ({v * a} : Set R)) x :=
  isDualCoreInverseOf_iff_isReflexiveRprinLprinInverse.mp h.isDualCoreInverseOf_mul

/-- A dual $v$-core inverse of `a` is the prescribed `{1,2}`-inverse of `v * a` with
`rann = rann(v * a)` and `lann = lann((v * a)*)`. -/
theorem IsVDualCoreInverse.isReflexiveRannLannInverse {a v x : R} (h : IsVDualCoreInverse a v x) :
    IsReflexiveRannLannInverse (v * a) (elemRightAnnihilator (v * a))
      (elemLeftAnnihilator (star (v * a))) x :=
  isDualCoreInverseOf_iff_isReflexiveRannLannInverse.mp h.isDualCoreInverseOf_mul

/-- Witness equality between `vDualCoreInverse a v` and the `(rprin, rann)` `{1,2}`-inverse of
`v * a`. -/
lemma HasVDualCoreInverse.vDualCoreInverse_eq_reflexiveRprinRannInverse {a v : R}
    (h : HasVDualCoreInverse a v) :
    vDualCoreInverse a v =
      reflexiveRprinRannInverse (v * a) (Submodule.span Rᵐᵒᵖ ({star (v * a)} : Set R))
        (elemRightAnnihilator (v * a)) :=
  h.vDualCoreInverse_spec.isReflexiveRprinRannInverse.eq_reflexiveRprinRannInverse

/-- Witness equality between `vDualCoreInverse a v` and the `(lprin, lann)` `{1,2}`-inverse of
`v * a`. -/
lemma HasVDualCoreInverse.vDualCoreInverse_eq_reflexiveLprinLannInverse {a v : R}
    (h : HasVDualCoreInverse a v) :
    vDualCoreInverse a v =
      reflexiveLprinLannInverse (v * a) (Submodule.span R ({v * a} : Set R))
        (elemLeftAnnihilator (star (v * a))) :=
  h.vDualCoreInverse_spec.isReflexiveLprinLannInverse.eq_reflexiveLprinLannInverse

/-- Witness equality between `vDualCoreInverse a v` and the `(rprin, lprin)` `{1,2}`-inverse of
`v * a`. -/
lemma HasVDualCoreInverse.vDualCoreInverse_eq_reflexiveRprinLprinInverse {a v : R}
    (h : HasVDualCoreInverse a v) :
    vDualCoreInverse a v =
      reflexiveRprinLprinInverse (v * a) (Submodule.span Rᵐᵒᵖ ({star (v * a)} : Set R))
        (Submodule.span R ({v * a} : Set R)) :=
  h.vDualCoreInverse_spec.isReflexiveRprinLprinInverse.eq_reflexiveRprinLprinInverse

/-- Witness equality between `vDualCoreInverse a v` and the `(rann, lann)` `{1,2}`-inverse of
`v * a`. -/
lemma HasVDualCoreInverse.vDualCoreInverse_eq_reflexiveRannLannInverse {a v : R}
    (h : HasVDualCoreInverse a v) :
    vDualCoreInverse a v =
      reflexiveRannLannInverse (v * a) (elemRightAnnihilator (v * a))
        (elemLeftAnnihilator (star (v * a))) :=
  h.vDualCoreInverse_spec.isReflexiveRannLannInverse.eq_reflexiveRannLannInverse

/-! #### Projector-and-inclusion characterizations and $w = 1$ / $v = 1$ specializations -/

/-- Unweighted `4 × 4` projector-and-inclusion characterization of the core inverse
(specialization at $w = 1$). -/
theorem isCoreInverseOf_iff_projector_and_inclusion {a x : R} :
    StarRing.IsCoreInverseOf a x ↔
      ((EqProjector (mulLeft (a * x)) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
            (elemRightAnnihilator (star a)).toAddSubgroup ∧
          EqProjector (mulLeft (x * a)) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
            (elemRightAnnihilator a).toAddSubgroup) ∨
        (EqProjector (mulRight (a * x)) (Submodule.span R ({star a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator a).toAddSubgroup ∧
          EqProjector (mulRight (x * a)) (Submodule.span R ({a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator a).toAddSubgroup) ∨
        (EqProjector (mulLeft (a * x)) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
            (elemRightAnnihilator (star a)).toAddSubgroup ∧
          EqProjector (mulRight (x * a)) (Submodule.span R ({a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator a).toAddSubgroup) ∨
        (EqProjector (mulRight (a * x)) (Submodule.span R ({star a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator a).toAddSubgroup ∧
          EqProjector (mulLeft (x * a)) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
            (elemRightAnnihilator a).toAddSubgroup)) ∧
      (Submodule.span Rᵐᵒᵖ ({x} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({a} : Set R) ∨
        elemLeftAnnihilator a ≤ elemLeftAnnihilator x ∨
        Submodule.span R ({x} : Set R) ≤ Submodule.span R ({star a} : Set R) ∨
        elemRightAnnihilator (star a) ≤ elemRightAnnihilator x) := by
  rw [← isECoreInverse_one_iff_isCoreInverseOf]
  simpa only [Units.val_one, mul_one] using
    isECoreInverse_iff_projector_and_inclusion (a := a) (x := x) (e := (1 : Rˣ))
      (IsSelfAdjoint.one R)

/-- Unweighted `4 × 4` projector-and-inclusion characterization of the dual core inverse
(specialization at $v = 1$). -/
theorem isDualCoreInverseOf_iff_projector_and_inclusion {a x : R} :
    StarRing.IsDualCoreInverseOf a x ↔
      ((EqProjector (mulLeft (a * x)) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
            (elemRightAnnihilator a).toAddSubgroup ∧
          EqProjector (mulLeft (x * a)) (Submodule.span Rᵐᵒᵖ ({star a} : Set R)).toAddSubgroup
            (elemRightAnnihilator a).toAddSubgroup) ∨
        (EqProjector (mulRight (a * x)) (Submodule.span R ({a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator a).toAddSubgroup ∧
          EqProjector (mulRight (x * a)) (Submodule.span R ({a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator (star a)).toAddSubgroup) ∨
        (EqProjector (mulLeft (a * x)) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
            (elemRightAnnihilator a).toAddSubgroup ∧
          EqProjector (mulRight (x * a)) (Submodule.span R ({a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator (star a)).toAddSubgroup) ∨
        (EqProjector (mulRight (a * x)) (Submodule.span R ({a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator a).toAddSubgroup ∧
          EqProjector (mulLeft (x * a)) (Submodule.span Rᵐᵒᵖ ({star a} : Set R)).toAddSubgroup
            (elemRightAnnihilator a).toAddSubgroup)) ∧
      (Submodule.span Rᵐᵒᵖ ({x} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({star a} : Set R) ∨
        elemLeftAnnihilator (star a) ≤ elemLeftAnnihilator x ∨
        Submodule.span R ({x} : Set R) ≤ Submodule.span R ({a} : Set R) ∨
        elemRightAnnihilator a ≤ elemRightAnnihilator x) := by
  rw [← isFDualCoreInverse_one_iff_isDualCoreInverseOf]
  simpa only [inv_one, Units.val_one, one_mul] using
    isFDualCoreInverse_iff_projector_and_inclusion (a := a) (x := x) (f := (1 : Rˣ))
      (IsSelfAdjoint.one R)

/-- Projector-and-inclusion characterization of the $w$-core inverse (with `x * (a * w)` in place
of the printed `x * a`). -/
theorem isWCoreInverse_iff_projector_and_inclusion {a w x : R} :
    IsWCoreInverse a w x ↔
      ((EqProjector (mulLeft (a * w * x)) (Submodule.span Rᵐᵒᵖ ({a * w} : Set R)).toAddSubgroup
            (elemRightAnnihilator (star (a * w))).toAddSubgroup ∧
          EqProjector (mulLeft (x * (a * w))) (Submodule.span Rᵐᵒᵖ ({a * w} : Set R)).toAddSubgroup
            (elemRightAnnihilator (a * w)).toAddSubgroup) ∨
        (EqProjector (mulRight (a * w * x))
            (Submodule.span R ({star (a * w)} : Set R)).toAddSubgroup
            (elemLeftAnnihilator (a * w)).toAddSubgroup ∧
          EqProjector (mulRight (x * (a * w))) (Submodule.span R ({a * w} : Set R)).toAddSubgroup
            (elemLeftAnnihilator (a * w)).toAddSubgroup) ∨
        (EqProjector (mulLeft (a * w * x)) (Submodule.span Rᵐᵒᵖ ({a * w} : Set R)).toAddSubgroup
            (elemRightAnnihilator (star (a * w))).toAddSubgroup ∧
          EqProjector (mulRight (x * (a * w))) (Submodule.span R ({a * w} : Set R)).toAddSubgroup
            (elemLeftAnnihilator (a * w)).toAddSubgroup) ∨
        (EqProjector (mulRight (a * w * x))
            (Submodule.span R ({star (a * w)} : Set R)).toAddSubgroup
            (elemLeftAnnihilator (a * w)).toAddSubgroup ∧
          EqProjector (mulLeft (x * (a * w))) (Submodule.span Rᵐᵒᵖ ({a * w} : Set R)).toAddSubgroup
            (elemRightAnnihilator (a * w)).toAddSubgroup)) ∧
      (Submodule.span Rᵐᵒᵖ ({x} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({a * w} : Set R) ∨
        elemLeftAnnihilator (a * w) ≤ elemLeftAnnihilator x ∨
        Submodule.span R ({x} : Set R) ≤ Submodule.span R ({star (a * w)} : Set R) ∨
        elemRightAnnihilator (star (a * w)) ≤ elemRightAnnihilator x) ∧
      (Submodule.span Rᵐᵒᵖ ({a} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({a * w} : Set R) ∨
        elemLeftAnnihilator (a * w) ≤ elemLeftAnnihilator a) := by
  have h12 := (isWCoreInverse_tfae a w x).out 1 2
  have h13 := (isWCoreInverse_tfae a w x).out 1 3
  have hcomb : IsWCoreInverse a w x ↔ StarRing.IsCoreInverseOf (a * w) x ∧
      (Submodule.span Rᵐᵒᵖ ({a} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({a * w} : Set R) ∨
        elemLeftAnnihilator (a * w) ≤ elemLeftAnnihilator a) :=
    ⟨fun h ↦ ⟨(h12.mp h).1, Or.inl (h12.mp h).2⟩,
      fun ⟨hc, hle⟩ ↦ hle.elim (fun h ↦ h12.mpr ⟨hc, h⟩) (fun h ↦ h13.mpr ⟨hc, h⟩)⟩
  rw [hcomb, isCoreInverseOf_iff_projector_and_inclusion, and_assoc]

/-- Projector-and-inclusion characterization of the dual $v$-core inverse. -/
theorem isVDualCoreInverse_iff_projector_and_inclusion {a v x : R} :
    IsVDualCoreInverse a v x ↔
      ((EqProjector (mulLeft (v * a * x)) (Submodule.span Rᵐᵒᵖ ({v * a} : Set R)).toAddSubgroup
            (elemRightAnnihilator (v * a)).toAddSubgroup ∧
          EqProjector (mulLeft (x * (v * a)))
            (Submodule.span Rᵐᵒᵖ ({star (v * a)} : Set R)).toAddSubgroup
            (elemRightAnnihilator (v * a)).toAddSubgroup) ∨
        (EqProjector (mulRight (v * a * x)) (Submodule.span R ({v * a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator (v * a)).toAddSubgroup ∧
          EqProjector (mulRight (x * (v * a))) (Submodule.span R ({v * a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator (star (v * a))).toAddSubgroup) ∨
        (EqProjector (mulLeft (v * a * x)) (Submodule.span Rᵐᵒᵖ ({v * a} : Set R)).toAddSubgroup
            (elemRightAnnihilator (v * a)).toAddSubgroup ∧
          EqProjector (mulRight (x * (v * a))) (Submodule.span R ({v * a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator (star (v * a))).toAddSubgroup) ∨
        (EqProjector (mulRight (v * a * x)) (Submodule.span R ({v * a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator (v * a)).toAddSubgroup ∧
          EqProjector (mulLeft (x * (v * a)))
            (Submodule.span Rᵐᵒᵖ ({star (v * a)} : Set R)).toAddSubgroup
            (elemRightAnnihilator (v * a)).toAddSubgroup)) ∧
      (Submodule.span Rᵐᵒᵖ ({x} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({star (v * a)} : Set R) ∨
        elemLeftAnnihilator (star (v * a)) ≤ elemLeftAnnihilator x ∨
        Submodule.span R ({x} : Set R) ≤ Submodule.span R ({v * a} : Set R) ∨
        elemRightAnnihilator (v * a) ≤ elemRightAnnihilator x) ∧
      (Submodule.span R ({a} : Set R) ≤ Submodule.span R ({v * a} : Set R) ∨
        elemRightAnnihilator (v * a) ≤ elemRightAnnihilator a) := by
  have h12 := (isVDualCoreInverse_tfae a v x).out 1 2
  have h13 := (isVDualCoreInverse_tfae a v x).out 1 3
  have hcomb : IsVDualCoreInverse a v x ↔ StarRing.IsDualCoreInverseOf (v * a) x ∧
      (Submodule.span R ({a} : Set R) ≤ Submodule.span R ({v * a} : Set R) ∨
        elemRightAnnihilator (v * a) ≤ elemRightAnnihilator a) :=
    ⟨fun h ↦ ⟨(h12.mp h).1, Or.inl (h12.mp h).2⟩,
      fun ⟨hc, hle⟩ ↦ hle.elim (fun h ↦ h12.mpr ⟨hc, h⟩) (fun h ↦ h13.mpr ⟨hc, h⟩)⟩
  rw [hcomb, isDualCoreInverseOf_iff_projector_and_inclusion, and_assoc]

/-- On $\mathcal{B}(\ell^2(\mathbb{N}))$, the unilateral shifts `leftShiftOp` and `rightShiftOp`
satisfy $\varphi_{AX} = \rho_{A\mathcal{R}, \mathrm{rann}(A^*)}$ and
$X\mathcal{R} \subseteq A\mathcal{R}$, yet fail $\varphi_{XA} = \rho_{A\mathcal{R},
\mathrm{rann}(A)}$ and $X = A^{\mathrm{core}}$, showing the necessity of the second projector
condition in `isCoreInverseOf_iff_projector_and_inclusion`. -/
theorem leftShiftOp_rightShiftOp_not_eqProjector_swap :
    EqProjector (mulLeft (leftShiftOp * rightShiftOp))
        ((lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)ᵐᵒᵖ ∙ leftShiftOp).toAddSubgroup
        (elemRightAnnihilator (star leftShiftOp)).toAddSubgroup ∧
      (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)ᵐᵒᵖ ∙ rightShiftOp ≤
        (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)ᵐᵒᵖ ∙ leftShiftOp ∧
      ¬ EqProjector (mulLeft (rightShiftOp * leftShiftOp))
          ((lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)ᵐᵒᵖ ∙ leftShiftOp).toAddSubgroup
          (elemRightAnnihilator leftShiftOp).toAddSubgroup ∧
      ¬ StarRing.IsCoreInverseOf leftShiftOp rightShiftOp := by
  obtain ⟨_, _, _, _, hax, hsub, hnot, _⟩ := leftShiftOp_rightShiftOp_core_counterexample
  refine ⟨hax, hsub, fun hxa ↦ hnot ?_, hnot⟩
  exact isCoreInverseOf_iff_projector_and_inclusion.mpr ⟨Or.inl ⟨hax, hxa⟩, Or.inl hsub⟩

/-- Dual witness on $\mathcal{B}(\ell^2(\mathbb{N}))$: `rightShiftOp` and `leftShiftOp` satisfy
${}_{XA}\varphi = \rho_{\mathcal{R}A, \mathrm{lann}(A^*)}$ and $\mathcal{R}X \subseteq
\mathcal{R}A$, yet fail ${}_{AX}\varphi = \rho_{\mathcal{R}A, \mathrm{lann}(A)}$ and
$X = A_{\mathrm{core}}$. -/
theorem rightShiftOp_leftShiftOp_not_eqProjector_mul :
    EqProjector (mulRight (leftShiftOp * rightShiftOp))
        ((lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∙ rightShiftOp).toAddSubgroup
        (elemLeftAnnihilator (star rightShiftOp)).toAddSubgroup ∧
      (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∙ leftShiftOp ≤
        (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∙ rightShiftOp ∧
      ¬ EqProjector (mulRight (rightShiftOp * leftShiftOp))
          ((lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∙ rightShiftOp).toAddSubgroup
          (elemLeftAnnihilator rightShiftOp).toAddSubgroup ∧
      ¬ StarRing.IsDualCoreInverseOf rightShiftOp leftShiftOp := by
  obtain ⟨_, _, _, _, hxa, hsub, hnot, _⟩ := rightShiftOp_leftShiftOp_dualCore_counterexample
  refine ⟨hxa, hsub, fun hax ↦ hnot ?_, hnot⟩
  exact isDualCoreInverseOf_iff_projector_and_inclusion.mpr
    ⟨Or.inr (Or.inl ⟨hax, hxa⟩), Or.inr (Or.inr (Or.inl hsub))⟩

end WCoreAndVDualCore

/-! ### Section 7.2.4: The right $w$-core and left dual $v$-core inverses -/

section RightWCoreAndLeftVDualCore

variable {R : Type*} [Ring R] [StarRing R]

/-- The right $w$-core inverse predicate: `a * w * x * a = a`, `(a * w * x)* = a * w * x`, and
`a * w * x ^ 2 = x`. -/
def IsRightWCoreInverse (a w x : R) : Prop :=
  a * w * x * a = a ∧ IsSelfAdjoint (a * w * x) ∧ a * w * x ^ 2 = x

/-- Definitional unfolding of `IsRightWCoreInverse`. -/
theorem isRightWCoreInverse_def (a w x : R) :
    IsRightWCoreInverse a w x =
      (a * w * x * a = a ∧ IsSelfAdjoint (a * w * x) ∧ a * w * x ^ 2 = x) := (rfl)

/-- Equational characterization of `IsRightWCoreInverse`. -/
@[simp, grind =]
theorem isRightWCoreInverse_iff {a w x : R} :
    IsRightWCoreInverse a w x ↔
      a * w * x * a = a ∧ star (a * w * x) = a * w * x ∧ a * w * x ^ 2 = x := by
  rw [isRightWCoreInverse_def, IsSelfAdjoint]

/-- Specialization at $w = 1$: right $1$-core inverses coincide with `{1,3,7}`-inverses. -/
theorem isRightWCoreInverse_one_iff_isOneThreeSevenInverse {a x : R} :
    IsRightWCoreInverse a 1 x ↔ IsOneThreeSevenInverse a x := by
  rw [isRightWCoreInverse_iff, isOneThreeSevenInverse_iff, mul_one]

/-- The left dual $v$-core inverse predicate: `a * x * v * a = a`, `(x * v * a)* = x * v * a`, and
`x ^ 2 * v * a = x`. -/
def IsLeftVDualCoreInverse (a v x : R) : Prop :=
  a * x * v * a = a ∧ IsSelfAdjoint (x * v * a) ∧ x ^ 2 * v * a = x

/-- Definitional unfolding of `IsLeftVDualCoreInverse`. -/
theorem isLeftVDualCoreInverse_def (a v x : R) :
    IsLeftVDualCoreInverse a v x =
      (a * x * v * a = a ∧ IsSelfAdjoint (x * v * a) ∧ x ^ 2 * v * a = x) := (rfl)

/-- Equational characterization of `IsLeftVDualCoreInverse`. -/
@[simp, grind =]
theorem isLeftVDualCoreInverse_iff {a v x : R} :
    IsLeftVDualCoreInverse a v x ↔
      a * x * v * a = a ∧ star (x * v * a) = x * v * a ∧ x ^ 2 * v * a = x := by
  rw [isLeftVDualCoreInverse_def, IsSelfAdjoint]

/-- Specialization at $v = 1$: left dual $1$-core inverses coincide with `{1,4,9}`-inverses. -/
theorem isLeftVDualCoreInverse_one_iff_isOneFourNineInverse {a x : R} :
    IsLeftVDualCoreInverse a 1 x ↔ IsOneFourNineInverse a x := by
  rw [isLeftVDualCoreInverse_iff, isOneFourNineInverse_iff]
  simp only [mul_one]

/-- Characterization of right $w$-core inverses via `(a * w){1,3,7}` and right-ideal or
left-annihilator inclusion. -/
theorem isRightWCoreInverse_tfae (a w x : R) :
    List.TFAE
      [IsRightWCoreInverse a w x,
       IsOneThreeSevenInverse (a * w) x ∧
         Submodule.span Rᵐᵒᵖ ({a} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({a * w} : Set R),
       IsOneThreeSevenInverse (a * w) x ∧
         elemLeftAnnihilator (a * w) ≤ elemLeftAnnihilator a] := by
  tfae_have 1 → 2 := fun h ↦ by
    rcases isRightWCoreInverse_iff.mp h with ⟨h1, h3, h7⟩
    refine ⟨isOneThreeSevenInverse_iff.mpr ⟨?_, h3, h7⟩,
      (Submodule.span_singleton_le_iff_mem _ _).mpr ?_⟩
    · calc a * w * x * (a * w) = (a * w * x * a) * w := (mul_assoc _ _ _).symm
        _ = a * w := by rw [h1]
    · exact mem_span_singleton_right_iff.mpr ⟨x * a, by simpa only [mul_assoc] using h1⟩
  tfae_have 2 → 3 := fun ⟨h137, hle⟩ ↦ ⟨h137, lann_le_of_span_right_le hle⟩
  tfae_have 3 → 1 := fun ⟨h137, hle⟩ ↦ by
    rcases isOneThreeSevenInverse_iff.mp h137 with ⟨h1, h3, h7⟩
    have h1sub : 1 - a * w * x ∈ elemLeftAnnihilator (a * w) := by
      rw [Ring.mem_leftAnnihilator_iff, sub_mul, one_mul, h1, sub_self]
    have h1a := Ring.mem_leftAnnihilator_iff.mp (hle h1sub)
    rw [sub_mul, one_mul, sub_eq_zero] at h1a
    exact isRightWCoreInverse_iff.mpr ⟨h1a.symm, h3, h7⟩
  tfae_finish

/-- Characterization of left dual $v$-core inverses via `(v * a){1,4,9}` and left-ideal or
right-annihilator inclusion. -/
theorem isLeftVDualCoreInverse_tfae (a v x : R) :
    List.TFAE
      [IsLeftVDualCoreInverse a v x,
       IsOneFourNineInverse (v * a) x ∧
         Submodule.span R ({a} : Set R) ≤ Submodule.span R ({v * a} : Set R),
       IsOneFourNineInverse (v * a) x ∧
         elemRightAnnihilator (v * a) ≤ elemRightAnnihilator a] := by
  tfae_have 1 → 2 := fun h ↦ by
    rcases isLeftVDualCoreInverse_iff.mp h with ⟨h1, h4, h9⟩
    refine ⟨isOneFourNineInverse_iff.mpr
        ⟨?_, by simpa only [mul_assoc] using h4, by simpa only [mul_assoc] using h9⟩,
      (Submodule.span_singleton_le_iff_mem _ _).mpr ?_⟩
    · calc v * a * x * (v * a) = v * (a * x * v * a) := by simp only [mul_assoc]
        _ = v * a := by rw [h1]
    · exact mem_span_singleton_left_iff.mpr ⟨a * x, by simpa only [mul_assoc] using h1⟩
  tfae_have 2 → 3 := fun ⟨h149, hle⟩ ↦ ⟨h149, rann_le_of_span_left_le hle⟩
  tfae_have 3 → 1 := fun ⟨h149, hle⟩ ↦ by
    rcases isOneFourNineInverse_iff.mp h149 with ⟨h1, h4, h9⟩
    have h1sub : 1 - x * (v * a) ∈ elemRightAnnihilator (v * a) := by
      rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, ← mul_assoc, h1, sub_self]
    have ha1 := Ring.mem_rightAnnihilator_iff.mp (hle h1sub)
    rw [mul_sub, mul_one, sub_eq_zero] at ha1
    exact isLeftVDualCoreInverse_iff.mpr
      ⟨by simpa only [← mul_assoc] using ha1.symm, by simpa only [← mul_assoc] using h4,
        by simpa only [← mul_assoc] using h9⟩
  tfae_finish

/-- Projector characterization of right $w$-core inverses (repaired with `a * w * x` and `a * w`
in the second disjunct). -/
theorem isRightWCoreInverse_iff_projector {a w x : R} :
    IsRightWCoreInverse a w x ↔
      ((EqProjector (mulLeft (a * w * x))
            (Submodule.span Rᵐᵒᵖ ({a * w} : Set R)).toAddSubgroup
            (elemRightAnnihilator (star (a * w))).toAddSubgroup ∧
          x ∈ Submodule.span Rᵐᵒᵖ ({a * w} : Set R)) ∨
        (EqProjector (mulRight (a * w * x))
            (Submodule.span R ({star (a * w)} : Set R)).toAddSubgroup
            (elemLeftAnnihilator (a * w)).toAddSubgroup ∧
          elemLeftAnnihilator (a * w) ≤ elemLeftAnnihilator x)) ∧
      (Submodule.span Rᵐᵒᵖ ({a} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({a * w} : Set R) ∨
        elemLeftAnnihilator (a * w) ≤ elemLeftAnnihilator a) := by
  have h12 := (isRightWCoreInverse_tfae a w x).out 1 2
  have h13 := (isRightWCoreInverse_tfae a w x).out 1 3
  have hp12 := (isOneThreeSevenInverse_projector_tfae (a * w) x).out 1 2
  have hp13 := (isOneThreeSevenInverse_projector_tfae (a * w) x).out 1 3
  constructor
  · intro h
    obtain ⟨h137, hle⟩ := h12.mp h
    exact ⟨Or.inl (hp12.mp h137), Or.inl hle⟩
  · rintro ⟨hP, hA⟩
    have h137 : IsOneThreeSevenInverse (a * w) x :=
      hP.elim hp12.mpr hp13.mpr
    exact hA.elim (fun h ↦ h12.mpr ⟨h137, h⟩) (fun h ↦ h13.mpr ⟨h137, h⟩)

/-- Projector characterization of left dual $v$-core inverses (repaired with `x * v * a` and
`v * a` in the second disjunct). -/
theorem isLeftVDualCoreInverse_iff_projector {a v x : R} :
    IsLeftVDualCoreInverse a v x ↔
      ((EqProjector (mulLeft (x * v * a))
            (Submodule.span Rᵐᵒᵖ ({star (v * a)} : Set R)).toAddSubgroup
            (elemRightAnnihilator (v * a)).toAddSubgroup ∧
          x ∈ Submodule.span R ({v * a} : Set R)) ∨
        (EqProjector (mulRight (x * v * a))
            (Submodule.span R ({v * a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator (star (v * a))).toAddSubgroup ∧
          elemRightAnnihilator (v * a) ≤ elemRightAnnihilator x)) ∧
      (Submodule.span R ({a} : Set R) ≤ Submodule.span R ({v * a} : Set R) ∨
        elemRightAnnihilator (v * a) ≤ elemRightAnnihilator a) := by
  have h12 := (isLeftVDualCoreInverse_tfae a v x).out 1 2
  have h13 := (isLeftVDualCoreInverse_tfae a v x).out 1 3
  have hp12 := (isOneFourNineInverse_projector_tfae (v * a) x).out 1 2
  have hp13 := (isOneFourNineInverse_projector_tfae (v * a) x).out 1 3
  constructor
  · intro h
    obtain ⟨h149, hle⟩ := h12.mp h
    refine ⟨Or.inl ⟨?_, (hp13.mp h149).2⟩, Or.inl hle⟩
    simpa only [← mul_assoc] using (hp12.mp h149).1
  · rintro ⟨hP, hA⟩
    have h149 : IsOneFourNineInverse (v * a) x := by
      rcases hP with ⟨hPL, hx⟩ | ⟨hPR, hle⟩
      · have h14 : StarRing.IsOneFourInverse (v * a) x :=
          isOneFourInverse_iff_eqProjector_mulLeft.mpr (by simpa only [mul_assoc] using hPL)
        exact hp13.mpr ⟨isOneFourInverse_iff_eqProjector_mulRight.mp h14, hx⟩
      · have h14 : StarRing.IsOneFourInverse (v * a) x :=
          isOneFourInverse_iff_eqProjector_mulRight.mpr (by simpa only [mul_assoc] using hPR)
        exact hp12.mpr ⟨isOneFourInverse_iff_eqProjector_mulLeft.mp h14, hle⟩
    exact hA.elim (fun h ↦ h12.mpr ⟨h149, h⟩) (fun h ↦ h13.mpr ⟨h149, h⟩)

end RightWCoreAndLeftVDualCore

/-! ### Source-errata counterexamples in `ℝ` (standard Lean axioms) -/

section SourceErrataCounterexamples

private lemma not_isIdempotentElem_two_inv : ¬ IsIdempotentElem (2⁻¹ : ℝ) := by
  intro h
  have heq : (2⁻¹ : ℝ) * 2⁻¹ = 2⁻¹ := h.eq
  norm_num at heq

private lemma eqProjector_mulRight_one_real :
    EqProjector (mulRight ((1 : ℝ) * 1)) (Submodule.span ℝ ({(1 : ℝ)} : Set ℝ)).toAddSubgroup
      (elemLeftAnnihilator (1 : ℝ)).toAddSubgroup := by
  have h1 : IsInnerInverse (1 : ℝ) 1 := isInnerInverse_iff.mpr (by norm_num)
  have hP := isInnerInverse_iff_eqProjector_mulRight_mul.mp h1
  simpa only [mul_one] using hP

/-- Erratum 1 counterexample in `ℝ` ($a = 1, w = v = 2, x = 2^{-1}$): `2⁻¹` is both the
$2$-core inverse and the dual $2$-core inverse of `1`, yet is neither an inner inverse nor a
`{1,2}`-inverse of `1` (refuting the literal statement that $a^{\mathrm{core},w}$ and
$a_{\mathrm{core},v}$ are prescribed `{1,2}`-inverses of $a$ rather than of $aw$ and $va$). -/
theorem real_wCoreInverse_not_semigroupInverse_counterexample :
    IsWCoreInverse (1 : ℝ) 2 2⁻¹ ∧ IsVDualCoreInverse (1 : ℝ) 2 2⁻¹ ∧
      ¬ IsInnerInverse (1 : ℝ) 2⁻¹ ∧ ¬ IsSemigroupInverse (1 : ℝ) 2⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isWCoreInverse_iff]; norm_num
  · rw [isVDualCoreInverse_iff]; norm_num
  · rw [isInnerInverse_iff]; norm_num
  · rw [isSemigroupInverse_iff]; norm_num

/-- Erratum 2 counterexample in `ℝ` ($a = 1, w = 2, x = 2^{-1}$): `2⁻¹` is the $2$-core inverse
of `1`, yet neither $\varphi_{xa}$ nor ${}_{xa}\varphi$ is a projector (since $xa = 2^{-1}$ is
not idempotent), refuting the literal $\varphi_{xa}$ / ${}_{xa}\varphi$ projector equations in
the $w$-core characterization. -/
theorem real_wCoreInverse_literal_projector_xa_counterexample :
    IsWCoreInverse (1 : ℝ) 2 2⁻¹ ∧
      ¬ EqProjector (mulLeft ((2⁻¹ : ℝ) * 1))
          (Submodule.span ℝᵐᵒᵖ ({(1 : ℝ) * 2} : Set ℝ)).toAddSubgroup
          (elemRightAnnihilator ((1 : ℝ) * 2)).toAddSubgroup ∧
      ¬ EqProjector (mulRight ((2⁻¹ : ℝ) * 1))
          (Submodule.span ℝ ({(1 : ℝ) * 2} : Set ℝ)).toAddSubgroup
          (elemLeftAnnihilator ((1 : ℝ) * 2)).toAddSubgroup := by
  refine ⟨real_wCoreInverse_not_semigroupInverse_counterexample.1, fun hP ↦ ?_, fun hP ↦ ?_⟩
  · have hid := (eqProjector_mulLeft_iff.mp hP).1
    rw [mul_one] at hid
    exact not_isIdempotentElem_two_inv hid
  · have hid := (eqProjector_mulRight_iff.mp hP).1
    rw [mul_one] at hid
    exact not_isIdempotentElem_two_inv hid

/-- Erratum 3 counterexample in `ℝ` ($a = 1, w = 2$):
(i) at $x = 2^{-1}$, `IsRightWCoreInverse 1 2 2⁻¹` holds yet the literal
${}_{ax}\varphi = \rho_{\mathcal{R}a^*,\mathrm{lann}(a)}$ fails;
(ii) at $x = 1$, the literal second disjunct and both ideal/annihilator inclusions hold yet
`¬ IsRightWCoreInverse 1 2 1` (refuting the full literal disjunctive biconditional). -/
theorem real_rightWCoreInverse_literal_projector_ax_counterexample :
    (IsRightWCoreInverse (1 : ℝ) 2 2⁻¹ ∧
      ¬ EqProjector (mulRight ((1 : ℝ) * 2⁻¹))
          (Submodule.span ℝ ({star (1 : ℝ)} : Set ℝ)).toAddSubgroup
          (elemLeftAnnihilator (1 : ℝ)).toAddSubgroup) ∧
    (EqProjector (mulRight ((1 : ℝ) * 1))
          (Submodule.span ℝ ({star (1 : ℝ)} : Set ℝ)).toAddSubgroup
          (elemLeftAnnihilator (1 : ℝ)).toAddSubgroup ∧
      elemLeftAnnihilator ((1 : ℝ) * 2) ≤ elemLeftAnnihilator (1 : ℝ) ∧
      Submodule.span ℝᵐᵒᵖ ({(1 : ℝ)} : Set ℝ) ≤ Submodule.span ℝᵐᵒᵖ ({(1 : ℝ) * 2} : Set ℝ) ∧
      ¬ IsRightWCoreInverse (1 : ℝ) 2 1) := by
  have hspan : Submodule.span ℝᵐᵒᵖ ({(1 : ℝ)} : Set ℝ) ≤
      Submodule.span ℝᵐᵒᵖ ({(1 : ℝ) * 2} : Set ℝ) := by
    rw [Submodule.span_singleton_le_iff_mem, mem_span_singleton_right_iff]
    exact ⟨2⁻¹, by norm_num⟩
  refine ⟨⟨?_, fun hP ↦ ?_⟩, ?_, lann_le_of_span_right_le hspan, hspan, ?_⟩
  · rw [isRightWCoreInverse_iff]; norm_num
  · have hid := (eqProjector_mulRight_iff.mp hP).1
    rw [one_mul] at hid
    exact not_isIdempotentElem_two_inv hid
  · simpa only [star_one] using eqProjector_mulRight_one_real
  · rw [isRightWCoreInverse_iff]; norm_num

/-- Erratum 4 counterexample in `ℝ` ($a = 1, v = 2$):
(i) at $x = 2^{-1}$, `IsLeftVDualCoreInverse 1 2 2⁻¹` holds yet the literal
${}_{xa}\varphi = \rho_{\mathcal{R}a,\mathrm{lann}(a^*)}$ fails;
(ii) at $x = 1$, the literal second disjunct and both ideal/annihilator inclusions hold yet
`¬ IsLeftVDualCoreInverse 1 2 1` (refuting the full literal disjunctive biconditional). -/
theorem real_leftVDualCoreInverse_literal_projector_xa_counterexample :
    (IsLeftVDualCoreInverse (1 : ℝ) 2 2⁻¹ ∧
      ¬ EqProjector (mulRight ((2⁻¹ : ℝ) * 1))
          (Submodule.span ℝ ({(1 : ℝ)} : Set ℝ)).toAddSubgroup
          (elemLeftAnnihilator (star (1 : ℝ))).toAddSubgroup) ∧
    (EqProjector (mulRight ((1 : ℝ) * 1))
          (Submodule.span ℝ ({(1 : ℝ)} : Set ℝ)).toAddSubgroup
          (elemLeftAnnihilator (star (1 : ℝ))).toAddSubgroup ∧
      elemRightAnnihilator ((2 : ℝ) * 1) ≤ elemRightAnnihilator (1 : ℝ) ∧
      Submodule.span ℝ ({(1 : ℝ)} : Set ℝ) ≤ Submodule.span ℝ ({(2 : ℝ) * 1} : Set ℝ) ∧
      ¬ IsLeftVDualCoreInverse (1 : ℝ) 2 1) := by
  have hspan : Submodule.span ℝ ({(1 : ℝ)} : Set ℝ) ≤ Submodule.span ℝ ({(2 : ℝ) * 1} : Set ℝ) := by
    rw [Submodule.span_singleton_le_iff_mem, mem_span_singleton_left_iff]
    exact ⟨2⁻¹, by norm_num⟩
  refine ⟨⟨?_, fun hP ↦ ?_⟩, ?_, rann_le_of_span_left_le hspan, hspan, ?_⟩
  · rw [isLeftVDualCoreInverse_iff]; norm_num
  · have hid := (eqProjector_mulRight_iff.mp hP).1
    rw [mul_one] at hid
    exact not_isIdempotentElem_two_inv hid
  · simpa only [star_one] using eqProjector_mulRight_one_real
  · rw [isLeftVDualCoreInverse_iff]; norm_num

end SourceErrataCounterexamples

end Papers.arxiv_2304_06149
