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
public import Papers.arxiv_2304_06149.OuterPrescribedIdeals

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.TFAE

/-!
# $\{1,2\}$-Inverses with Prescribed Principal and Annihilator Ideals: Expressions

Section 6 (first part, `main.tex:1492–1680`) of Morillas (*Generalized inverses, ideals, and
projectors in rings*, `arXiv:2304.06149v4`) under standard Lean axioms.

## Main declarations & source correspondence (`arXiv:2304.06149v4`, `main.tex:1492–1680`)

- Definitions (`1494–1501`): `IsReflexive{RprinRann,LprinLann,RprinLprin,RannLann}Inverse`,
  `HasReflexive*Inverse`, `reflexive*Inverse`, uniqueness, and bridges to `outer*Inverse`.
-  (`1509–1555`): `isReflexiveRprinRannInverse_tfae`,
  `projector_rann_mul_innerInverse_projector_rprin_eq`.
-  (`1558–1575`): `isReflexiveLprinLannInverse_tfae`,
  `projector_lprin_mul_innerInverse_projector_lann_eq`.
- Remark (`1577–1582`): `hasReflexiveRprinLprinInverse_iff_projector_mem`,
  `exists_isSemigroupInverse_span_{right,left}_iff_projector_mem`.
-  (`1583–1600`): `isReflexiveRprinLprinInverse_tfae`,
  `projector_rann_mul_innerInverse_projector_lann_eq`.
-  (`1601–1615`): `isReflexiveRannLannInverse_tfae`,
  `projector_lprin_mul_innerInverse_projector_rprin_eq`.
- – (`1616–1665`):
  `isSemigroupInverse_{rprin,rann,lprin,lann}_tfae`.
- Non-uniqueness (`1666–1679`): `drazin_mp_core_dualCore_isSemigroupInverse_and_ideal_eqs`,
  `exampleMatA_semigroupInverse_prescribed_nonunique`.

## Formalization Notes

-  (`1563, 1570–1572`),
  (`1611–1612`), and  (`1662`) print $\mathrm{lann}(ax)$ instead of
  $\mathrm{lann}(xa)$ (and $\mathcal{S}', \mathcal{T}'$ for $\mathcal{S}, \mathcal{T}$ in `1563`);
  refuted as printed by `exists_ring_isReflexiveLprinLannInverse_leftAnnihilator_mul_ne`,
  `exists_ring_isReflexiveRannLannInverse_leftAnnihilator_mul_ne`, and
  `exists_ring_isSemigroupInverse_leftAnnihilator_mul_ne`.
- Remark (`1577–1582`) swaps $a\mathcal{R}$ and $\mathcal{R}a$; refuted on $\{1,2\}$-inverses by
  `exists_ring_isReflexiveRprinLprinInverse_projector_not_mem_swapped`.
-/

public section

namespace Papers.arxiv_2304_06149

/-! ### Prescribed `{1,2}`-inverses: predicates, witnesses, uniqueness, and bridges -/

section PrescribedReflexivePredicates

variable {R : Type*} [Ring R]

/-- Prescribed `{1,2}`-inverse $a^{(1,2)}_{\mathrm{rprin}=\mathcal{S},\mathrm{rann}=\mathcal{T}}$
with `x * R = S` and `rann(x) = T`. -/
def IsReflexiveRprinRannInverse (a : R) (S T : Submodule Rᵐᵒᵖ R) (x : R) : Prop :=
  IsOuterRprinRannInverse a S T x ∧ IsInnerInverse a x
theorem isReflexiveRprinRannInverse_def (a : R) (S T : Submodule Rᵐᵒᵖ R) (x : R) :
    IsReflexiveRprinRannInverse a S T x =
      (IsOuterRprinRannInverse a S T x ∧ IsInnerInverse a x) := (rfl)
@[simp, grind =]
theorem isReflexiveRprinRannInverse_iff {a : R} {S T : Submodule Rᵐᵒᵖ R} {x : R} :
    IsReflexiveRprinRannInverse a S T x ↔ IsSemigroupInverse a x ∧
      Submodule.span Rᵐᵒᵖ ({x} : Set R) = S ∧ Ring.elemRightAnnihilator x = T := by
  rw [isReflexiveRprinRannInverse_def, isOuterRprinRannInverse_def,
    isSemigroupInverse_iff_inner_outer]; tauto

/-- Existence of $a^{(1,2)}_{\mathrm{rprin}=\mathcal{S},\mathrm{rann}=\mathcal{T}}$. -/
def HasReflexiveRprinRannInverse (a : R) (S T : Submodule Rᵐᵒᵖ R) : Prop :=
  ∃ x : R, IsReflexiveRprinRannInverse a S T x
theorem hasReflexiveRprinRannInverse_def (a : R) (S T : Submodule Rᵐᵒᵖ R) :
    HasReflexiveRprinRannInverse a S T = ∃ x : R, IsReflexiveRprinRannInverse a S T x := (rfl)
@[grind =]
theorem hasReflexiveRprinRannInverse_iff {a : R} {S T : Submodule Rᵐᵒᵖ R} :
    HasReflexiveRprinRannInverse a S T ↔ ∃ x : R, IsReflexiveRprinRannInverse a S T x := Iff.rfl

/-- Chosen $a^{(1,2)}_{\mathrm{rprin}=\mathcal{S},\mathrm{rann}=\mathcal{T}}$, defaulting to `0`. -/
noncomputable def reflexiveRprinRannInverse (a : R) (S T : Submodule Rᵐᵒᵖ R) : R := by
  classical exact if h : HasReflexiveRprinRannInverse a S T then
    Classical.choose (hasReflexiveRprinRannInverse_iff.mp h) else 0
theorem reflexiveRprinRannInverse_def (a : R) (S T : Submodule Rᵐᵒᵖ R) :
    reflexiveRprinRannInverse a S T = (by
      classical
      exact if h : HasReflexiveRprinRannInverse a S T then
        Classical.choose (hasReflexiveRprinRannInverse_iff.mp h) else 0) := (rfl)
lemma HasReflexiveRprinRannInverse.reflexiveRprinRannInverse_spec {a : R}
    {S T : Submodule Rᵐᵒᵖ R} (h : HasReflexiveRprinRannInverse a S T) :
    IsReflexiveRprinRannInverse a S T (reflexiveRprinRannInverse a S T) := by
  rw [reflexiveRprinRannInverse_def]; split_ifs
  exact Classical.choose_spec (hasReflexiveRprinRannInverse_iff.mp h)
lemma reflexiveRprinRannInverse_eq_zero_of_not {a : R} {S T : Submodule Rᵐᵒᵖ R}
    (h : ¬ HasReflexiveRprinRannInverse a S T) : reflexiveRprinRannInverse a S T = 0 := by
  rw [reflexiveRprinRannInverse_def]; split_ifs; rfl

/-- Uniqueness of `IsReflexiveRprinRannInverse a S T`. -/
theorem IsReflexiveRprinRannInverse.unique {a : R} {S T : Submodule Rᵐᵒᵖ R} {x₁ x₂ : R}
    (h₁ : IsReflexiveRprinRannInverse a S T x₁) (h₂ : IsReflexiveRprinRannInverse a S T x₂) :
    x₁ = x₂ := h₁.1.unique h₂.1
lemma IsReflexiveRprinRannInverse.eq_reflexiveRprinRannInverse {a : R} {S T : Submodule Rᵐᵒᵖ R}
    {x : R} (h : IsReflexiveRprinRannInverse a S T x) : x = reflexiveRprinRannInverse a S T :=
  h.unique (HasReflexiveRprinRannInverse.reflexiveRprinRannInverse_spec ⟨x, h⟩)
lemma IsReflexiveRprinRannInverse.eq_outerRprinRannInverse {a : R} {S T : Submodule Rᵐᵒᵖ R}
    {x : R} (h : IsReflexiveRprinRannInverse a S T x) : x = outerRprinRannInverse a S T :=
  h.1.eq_outerRprinRannInverse
lemma HasReflexiveRprinRannInverse.existsUnique {a : R} {S T : Submodule Rᵐᵒᵖ R}
    (h : HasReflexiveRprinRannInverse a S T) : ∃! x : R, IsReflexiveRprinRannInverse a S T x :=
  ⟨_, h.reflexiveRprinRannInverse_spec, fun _ hy ↦ hy.eq_reflexiveRprinRannInverse⟩

/-- Prescribed `{1,2}`-inverse $a^{(1,2)}_{\mathrm{lprin}=\mathcal{S}',\mathrm{lann}=\mathcal{T}'}$
with `R * x = S'` and `lann(x) = T'`. -/
def IsReflexiveLprinLannInverse (a : R) (S' T' : Submodule R R) (x : R) : Prop :=
  IsOuterLprinLannInverse a S' T' x ∧ IsInnerInverse a x
theorem isReflexiveLprinLannInverse_def (a : R) (S' T' : Submodule R R) (x : R) :
    IsReflexiveLprinLannInverse a S' T' x =
      (IsOuterLprinLannInverse a S' T' x ∧ IsInnerInverse a x) := (rfl)
@[simp, grind =]
theorem isReflexiveLprinLannInverse_iff {a : R} {S' T' : Submodule R R} {x : R} :
    IsReflexiveLprinLannInverse a S' T' x ↔ IsSemigroupInverse a x ∧
      Submodule.span R ({x} : Set R) = S' ∧ Ring.elemLeftAnnihilator x = T' := by
  rw [isReflexiveLprinLannInverse_def, isOuterLprinLannInverse_def,
    isSemigroupInverse_iff_inner_outer]; tauto

/-- Existence of $a^{(1,2)}_{\mathrm{lprin}=\mathcal{S}',\mathrm{lann}=\mathcal{T}'}$. -/
def HasReflexiveLprinLannInverse (a : R) (S' T' : Submodule R R) : Prop :=
  ∃ x : R, IsReflexiveLprinLannInverse a S' T' x
theorem hasReflexiveLprinLannInverse_def (a : R) (S' T' : Submodule R R) :
    HasReflexiveLprinLannInverse a S' T' = ∃ x : R, IsReflexiveLprinLannInverse a S' T' x := (rfl)
@[grind =]
theorem hasReflexiveLprinLannInverse_iff {a : R} {S' T' : Submodule R R} :
    HasReflexiveLprinLannInverse a S' T' ↔ ∃ x : R, IsReflexiveLprinLannInverse a S' T' x := Iff.rfl

/-- Chosen $a^{(1,2)}_{\mathrm{lprin}=\mathcal{S}',\mathrm{lann}=\mathcal{T}'}$, defaulting
to `0`. -/
noncomputable def reflexiveLprinLannInverse (a : R) (S' T' : Submodule R R) : R := by
  classical exact if h : HasReflexiveLprinLannInverse a S' T' then
    Classical.choose (hasReflexiveLprinLannInverse_iff.mp h) else 0
theorem reflexiveLprinLannInverse_def (a : R) (S' T' : Submodule R R) :
    reflexiveLprinLannInverse a S' T' = (by
      classical
      exact if h : HasReflexiveLprinLannInverse a S' T' then
        Classical.choose (hasReflexiveLprinLannInverse_iff.mp h) else 0) := (rfl)
lemma HasReflexiveLprinLannInverse.reflexiveLprinLannInverse_spec {a : R} {S' T' : Submodule R R}
    (h : HasReflexiveLprinLannInverse a S' T') :
    IsReflexiveLprinLannInverse a S' T' (reflexiveLprinLannInverse a S' T') := by
  rw [reflexiveLprinLannInverse_def]; split_ifs
  exact Classical.choose_spec (hasReflexiveLprinLannInverse_iff.mp h)
lemma reflexiveLprinLannInverse_eq_zero_of_not {a : R} {S' T' : Submodule R R}
    (h : ¬ HasReflexiveLprinLannInverse a S' T') : reflexiveLprinLannInverse a S' T' = 0 := by
  rw [reflexiveLprinLannInverse_def]; split_ifs; rfl

/-- Uniqueness of `IsReflexiveLprinLannInverse a S' T'`. -/
theorem IsReflexiveLprinLannInverse.unique {a : R} {S' T' : Submodule R R} {x₁ x₂ : R}
    (h₁ : IsReflexiveLprinLannInverse a S' T' x₁) (h₂ : IsReflexiveLprinLannInverse a S' T' x₂) :
    x₁ = x₂ := h₁.1.unique h₂.1
lemma IsReflexiveLprinLannInverse.eq_reflexiveLprinLannInverse {a : R} {S' T' : Submodule R R}
    {x : R} (h : IsReflexiveLprinLannInverse a S' T' x) : x = reflexiveLprinLannInverse a S' T' :=
  h.unique (HasReflexiveLprinLannInverse.reflexiveLprinLannInverse_spec ⟨x, h⟩)
lemma IsReflexiveLprinLannInverse.eq_outerLprinLannInverse {a : R} {S' T' : Submodule R R}
    {x : R} (h : IsReflexiveLprinLannInverse a S' T' x) : x = outerLprinLannInverse a S' T' :=
  h.1.eq_outerLprinLannInverse
lemma HasReflexiveLprinLannInverse.existsUnique {a : R} {S' T' : Submodule R R}
    (h : HasReflexiveLprinLannInverse a S' T') : ∃! x : R, IsReflexiveLprinLannInverse a S' T' x :=
  ⟨_, h.reflexiveLprinLannInverse_spec, fun _ hy ↦ hy.eq_reflexiveLprinLannInverse⟩

/-- Prescribed `{1,2}`-inverse $a^{(1,2)}_{\mathrm{rprin}=\mathcal{S},\mathrm{lprin}=\mathcal{S}'}$
with `x * R = S` and `R * x = S'`. -/
def IsReflexiveRprinLprinInverse (a : R) (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R) (x : R) :
    Prop := IsOuterRprinLprinInverse a S S' x ∧ IsInnerInverse a x
theorem isReflexiveRprinLprinInverse_def (a : R) (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R)
    (x : R) : IsReflexiveRprinLprinInverse a S S' x =
      (IsOuterRprinLprinInverse a S S' x ∧ IsInnerInverse a x) := (rfl)
@[simp, grind =]
theorem isReflexiveRprinLprinInverse_iff {a : R} {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R}
    {x : R} : IsReflexiveRprinLprinInverse a S S' x ↔ IsSemigroupInverse a x ∧
      Submodule.span Rᵐᵒᵖ ({x} : Set R) = S ∧ Submodule.span R ({x} : Set R) = S' := by
  rw [isReflexiveRprinLprinInverse_def, isOuterRprinLprinInverse_def,
    isSemigroupInverse_iff_inner_outer]; tauto

/-- Bridge from `IsReflexiveRprinLprinInverse` to `IsReflexiveRprinRannInverse`. -/
theorem IsReflexiveRprinLprinInverse.isReflexiveRprinRannInverse {a : R} {S : Submodule Rᵐᵒᵖ R}
    {S' : Submodule R R} {x : R} (h : IsReflexiveRprinLprinInverse a S S' x) :
    IsReflexiveRprinRannInverse a S (Ring.rightAnnihilator (S' : Set R)) x :=
  ⟨h.1.isOuterRprinRannInverse, h.2⟩

/-- Bridge from `IsReflexiveRprinLprinInverse` to `IsReflexiveLprinLannInverse`. -/
theorem IsReflexiveRprinLprinInverse.isReflexiveLprinLannInverse {a : R} {S : Submodule Rᵐᵒᵖ R}
    {S' : Submodule R R} {x : R} (h : IsReflexiveRprinLprinInverse a S S' x) :
    IsReflexiveLprinLannInverse a S' (Ring.leftAnnihilator (S : Set R)) x :=
  ⟨h.1.isOuterLprinLannInverse, h.2⟩

/-- Existence of $a^{(1,2)}_{\mathrm{rprin}=\mathcal{S},\mathrm{lprin}=\mathcal{S}'}$. -/
def HasReflexiveRprinLprinInverse (a : R) (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R) : Prop :=
  ∃ x : R, IsReflexiveRprinLprinInverse a S S' x
theorem hasReflexiveRprinLprinInverse_def (a : R) (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R) :
    HasReflexiveRprinLprinInverse a S S' = ∃ x : R, IsReflexiveRprinLprinInverse a S S' x := (rfl)
@[grind =]
theorem hasReflexiveRprinLprinInverse_iff {a : R} {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R} :
    HasReflexiveRprinLprinInverse a S S' ↔ ∃ x : R, IsReflexiveRprinLprinInverse a S S' x := Iff.rfl

/-- Chosen $a^{(1,2)}_{\mathrm{rprin}=\mathcal{S},\mathrm{lprin}=\mathcal{S}'}$, defaulting
to `0`. -/
noncomputable def reflexiveRprinLprinInverse (a : R) (S : Submodule Rᵐᵒᵖ R)
    (S' : Submodule R R) : R := by
  classical exact if h : HasReflexiveRprinLprinInverse a S S' then
    Classical.choose (hasReflexiveRprinLprinInverse_iff.mp h) else 0
theorem reflexiveRprinLprinInverse_def (a : R) (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R) :
    reflexiveRprinLprinInverse a S S' = (by
      classical
      exact if h : HasReflexiveRprinLprinInverse a S S' then
        Classical.choose (hasReflexiveRprinLprinInverse_iff.mp h) else 0) := (rfl)
lemma HasReflexiveRprinLprinInverse.reflexiveRprinLprinInverse_spec {a : R}
    {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R} (h : HasReflexiveRprinLprinInverse a S S') :
    IsReflexiveRprinLprinInverse a S S' (reflexiveRprinLprinInverse a S S') := by
  rw [reflexiveRprinLprinInverse_def]; split_ifs
  exact Classical.choose_spec (hasReflexiveRprinLprinInverse_iff.mp h)
lemma reflexiveRprinLprinInverse_eq_zero_of_not {a : R} {S : Submodule Rᵐᵒᵖ R}
    {S' : Submodule R R} (h : ¬ HasReflexiveRprinLprinInverse a S S') :
    reflexiveRprinLprinInverse a S S' = 0 := by
  rw [reflexiveRprinLprinInverse_def]; split_ifs; rfl

/-- Uniqueness of `IsReflexiveRprinLprinInverse a S S'`. -/
theorem IsReflexiveRprinLprinInverse.unique {a : R} {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R}
    {x₁ x₂ : R} (h₁ : IsReflexiveRprinLprinInverse a S S' x₁)
    (h₂ : IsReflexiveRprinLprinInverse a S S' x₂) : x₁ = x₂ := h₁.1.unique h₂.1
lemma IsReflexiveRprinLprinInverse.eq_reflexiveRprinLprinInverse {a : R} {S : Submodule Rᵐᵒᵖ R}
    {S' : Submodule R R} {x : R} (h : IsReflexiveRprinLprinInverse a S S' x) :
    x = reflexiveRprinLprinInverse a S S' :=
  h.unique (HasReflexiveRprinLprinInverse.reflexiveRprinLprinInverse_spec ⟨x, h⟩)
lemma IsReflexiveRprinLprinInverse.eq_outerRprinLprinInverse {a : R} {S : Submodule Rᵐᵒᵖ R}
    {S' : Submodule R R} {x : R} (h : IsReflexiveRprinLprinInverse a S S' x) :
    x = outerRprinLprinInverse a S S' := h.1.eq_outerRprinLprinInverse
lemma HasReflexiveRprinLprinInverse.existsUnique {a : R} {S : Submodule Rᵐᵒᵖ R}
    {S' : Submodule R R} (h : HasReflexiveRprinLprinInverse a S S') :
    ∃! x : R, IsReflexiveRprinLprinInverse a S S' x :=
  ⟨_, h.reflexiveRprinLprinInverse_spec, fun _ hy ↦ hy.eq_reflexiveRprinLprinInverse⟩
lemma HasReflexiveRprinLprinInverse.reflexiveRprinLprinInverse_eq_rprinRann {a : R}
    {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R} (h : HasReflexiveRprinLprinInverse a S S') :
    reflexiveRprinLprinInverse a S S' =
      reflexiveRprinRannInverse a S (Ring.rightAnnihilator (S' : Set R)) :=
  h.reflexiveRprinLprinInverse_spec.isReflexiveRprinRannInverse.eq_reflexiveRprinRannInverse
lemma HasReflexiveRprinLprinInverse.reflexiveRprinLprinInverse_eq_lprinLann {a : R}
    {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R} (h : HasReflexiveRprinLprinInverse a S S') :
    reflexiveRprinLprinInverse a S S' =
      reflexiveLprinLannInverse a S' (Ring.leftAnnihilator (S : Set R)) :=
  h.reflexiveRprinLprinInverse_spec.isReflexiveLprinLannInverse.eq_reflexiveLprinLannInverse

/-- Prescribed `{1,2}`-inverse $a^{(1,2)}_{\mathrm{lann}=\mathcal{T}',\mathrm{rann}=\mathcal{T}}$
with `rann(x) = T` and `lann(x) = T'`. -/
def IsReflexiveRannLannInverse (a : R) (T : Submodule Rᵐᵒᵖ R) (T' : Submodule R R) (x : R) :
    Prop := IsOuterRannLannInverse a T T' x ∧ IsInnerInverse a x
theorem isReflexiveRannLannInverse_def (a : R) (T : Submodule Rᵐᵒᵖ R) (T' : Submodule R R)
    (x : R) : IsReflexiveRannLannInverse a T T' x =
      (IsOuterRannLannInverse a T T' x ∧ IsInnerInverse a x) := (rfl)
@[simp, grind =]
theorem isReflexiveRannLannInverse_iff {a : R} {T : Submodule Rᵐᵒᵖ R} {T' : Submodule R R}
    {x : R} : IsReflexiveRannLannInverse a T T' x ↔ IsSemigroupInverse a x ∧
      Ring.elemRightAnnihilator x = T ∧ Ring.elemLeftAnnihilator x = T' := by
  rw [isReflexiveRannLannInverse_def, isOuterRannLannInverse_def,
    isSemigroupInverse_iff_inner_outer]; tauto

/-- Existence of $a^{(1,2)}_{\mathrm{lann}=\mathcal{T}',\mathrm{rann}=\mathcal{T}}$. -/
def HasReflexiveRannLannInverse (a : R) (T : Submodule Rᵐᵒᵖ R) (T' : Submodule R R) : Prop :=
  ∃ x : R, IsReflexiveRannLannInverse a T T' x
theorem hasReflexiveRannLannInverse_def (a : R) (T : Submodule Rᵐᵒᵖ R) (T' : Submodule R R) :
    HasReflexiveRannLannInverse a T T' = ∃ x : R, IsReflexiveRannLannInverse a T T' x := (rfl)
@[grind =]
theorem hasReflexiveRannLannInverse_iff {a : R} {T : Submodule Rᵐᵒᵖ R} {T' : Submodule R R} :
    HasReflexiveRannLannInverse a T T' ↔ ∃ x : R, IsReflexiveRannLannInverse a T T' x := Iff.rfl

/-- Chosen $a^{(1,2)}_{\mathrm{lann}=\mathcal{T}',\mathrm{rann}=\mathcal{T}}$, defaulting to `0`. -/
noncomputable def reflexiveRannLannInverse (a : R) (T : Submodule Rᵐᵒᵖ R)
    (T' : Submodule R R) : R := by
  classical exact if h : HasReflexiveRannLannInverse a T T' then
    Classical.choose (hasReflexiveRannLannInverse_iff.mp h) else 0
theorem reflexiveRannLannInverse_def (a : R) (T : Submodule Rᵐᵒᵖ R) (T' : Submodule R R) :
    reflexiveRannLannInverse a T T' = (by
      classical
      exact if h : HasReflexiveRannLannInverse a T T' then
        Classical.choose (hasReflexiveRannLannInverse_iff.mp h) else 0) := (rfl)
lemma HasReflexiveRannLannInverse.reflexiveRannLannInverse_spec {a : R}
    {T : Submodule Rᵐᵒᵖ R} {T' : Submodule R R} (h : HasReflexiveRannLannInverse a T T') :
    IsReflexiveRannLannInverse a T T' (reflexiveRannLannInverse a T T') := by
  rw [reflexiveRannLannInverse_def]; split_ifs
  exact Classical.choose_spec (hasReflexiveRannLannInverse_iff.mp h)
lemma reflexiveRannLannInverse_eq_zero_of_not {a : R} {T : Submodule Rᵐᵒᵖ R}
    {T' : Submodule R R} (h : ¬ HasReflexiveRannLannInverse a T T') :
    reflexiveRannLannInverse a T T' = 0 := by
  rw [reflexiveRannLannInverse_def]; split_ifs; rfl

/-- Uniqueness of `IsReflexiveRannLannInverse a T T'`. -/
theorem IsReflexiveRannLannInverse.unique {a : R} {T : Submodule Rᵐᵒᵖ R} {T' : Submodule R R}
    {x₁ x₂ : R} (h₁ : IsReflexiveRannLannInverse a T T' x₁)
    (h₂ : IsReflexiveRannLannInverse a T T' x₂) : x₁ = x₂ := h₁.1.unique h₂.1
lemma IsReflexiveRannLannInverse.eq_reflexiveRannLannInverse {a : R} {T : Submodule Rᵐᵒᵖ R}
    {T' : Submodule R R} {x : R} (h : IsReflexiveRannLannInverse a T T' x) :
    x = reflexiveRannLannInverse a T T' :=
  h.unique (HasReflexiveRannLannInverse.reflexiveRannLannInverse_spec ⟨x, h⟩)
lemma IsReflexiveRannLannInverse.eq_outerRannLannInverse {a : R} {T : Submodule Rᵐᵒᵖ R}
    {T' : Submodule R R} {x : R} (h : IsReflexiveRannLannInverse a T T' x) :
    x = outerRannLannInverse a T T' := h.1.eq_outerRannLannInverse
lemma HasReflexiveRannLannInverse.existsUnique {a : R} {T : Submodule Rᵐᵒᵖ R}
    {T' : Submodule R R} (h : HasReflexiveRannLannInverse a T T') :
    ∃! x : R, IsReflexiveRannLannInverse a T T' x :=
  ⟨_, h.reflexiveRannLannInverse_spec, fun _ hy ↦ hy.eq_reflexiveRannLannInverse⟩

end PrescribedReflexivePredicates

/-! ### Eight expression theorems, `a^{(1)}`-independence, and regularity corollaries -/

section ReflexiveExpressionTheorems

variable {R : Type*} [Ring R]

private lemma rightIdeal_eq_of_add {S T : Submodule Rᵐᵒᵖ R}
    (h : S.toAddSubgroup = T.toAddSubgroup) : S = T := by ext r; exact SetLike.ext_iff.mp h r
private lemma leftIdeal_eq_of_add {S T : Submodule R R}
    (h : S.toAddSubgroup = T.toAddSubgroup) : S = T := by ext r; exact SetLike.ext_iff.mp h r
private lemma eqProj_of_mulLeft {S T : Submodule Rᵐᵒᵖ R}
    (hST : IsCompl S.toAddSubgroup T.toAddSubgroup) {e : R}
    (he : e = projector S.toAddSubgroup T.toAddSubgroup hST 1) :
    EqProjector (AddMonoidHom.mulLeft e) S.toAddSubgroup T.toAddSubgroup :=
  eqProjector_iff.mpr ⟨hST, mulLeft_eq_projector_of_rightIdeal hST he⟩
private lemma eqProj_of_mulRight {S T : Submodule R R}
    (hST : IsCompl S.toAddSubgroup T.toAddSubgroup) {e : R}
    (he : e = projector S.toAddSubgroup T.toAddSubgroup hST 1) :
    EqProjector (AddMonoidHom.mulRight e) S.toAddSubgroup T.toAddSubgroup :=
  eqProjector_iff.mpr ⟨hST, mulRight_eq_projector_of_leftIdeal hST he⟩
private lemma eqProj_mulLeft_ax_iff {a x : R} {T : Submodule Rᵐᵒᵖ R} :
    EqProjector (AddMonoidHom.mulLeft (a * x))
      (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup ↔
      IsInnerInverse a x ∧ Ring.elemRightAnnihilator (a * x) = T := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hT⟩ ↦ hT ▸ isInnerInverse_iff_eqProjector_mulLeft_mul.mp hx⟩
  have hT := rightIdeal_eq_of_add (eqProjector_mulLeft_iff.mp h).2.2
  exact ⟨isInnerInverse_iff_eqProjector_mulLeft_mul.mpr (hT.symm ▸ h), hT⟩
private lemma eqProj_mulLeft_xa_iff {a x : R} {S : Submodule Rᵐᵒᵖ R} :
    EqProjector (AddMonoidHom.mulLeft (x * a)) S.toAddSubgroup
      (Ring.elemRightAnnihilator a).toAddSubgroup ↔
      IsInnerInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hS⟩ ↦ hS ▸ isInnerInverse_iff_eqProjector_mulLeft_swap.mp hx⟩
  have hS := rightIdeal_eq_of_add (eqProjector_mulLeft_iff.mp h).2.1
  exact ⟨isInnerInverse_iff_eqProjector_mulLeft_swap.mpr (hS.symm ▸ h), hS⟩
private lemma eqProj_mulRight_ax_iff {a x : R} {S : Submodule R R} :
    EqProjector (AddMonoidHom.mulRight (a * x)) S.toAddSubgroup
      (Ring.elemLeftAnnihilator a).toAddSubgroup ↔
      IsInnerInverse a x ∧ Submodule.span R ({a * x} : Set R) = S := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hS⟩ ↦ hS ▸ isInnerInverse_iff_eqProjector_mulRight_mul.mp hx⟩
  have hS := leftIdeal_eq_of_add (eqProjector_mulRight_iff.mp h).2.1
  exact ⟨isInnerInverse_iff_eqProjector_mulRight_mul.mpr (hS.symm ▸ h), hS⟩
private lemma eqProj_mulRight_xa_iff {a x : R} {T : Submodule R R} :
    EqProjector (AddMonoidHom.mulRight (x * a))
      (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup ↔
      IsInnerInverse a x ∧ Ring.elemLeftAnnihilator (x * a) = T := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hT⟩ ↦ hT ▸ isInnerInverse_iff_eqProjector_mulRight_swap.mp hx⟩
  have hT := leftIdeal_eq_of_add (eqProjector_mulRight_iff.mp h).2.2
  exact ⟨isInnerInverse_iff_eqProjector_mulRight_swap.mpr (hT.symm ▸ h), hT⟩
private lemma mulLeft_one_eq_proj {e : R} {S T : AddSubgroup R}
    (h : EqProjector (AddMonoidHom.mulLeft e) S T) : e = projector S T h.isCompl 1 := by
  simpa only [AddMonoidHom.coe_mulLeft, mul_one] using DFunLike.congr_fun (h.eq h.isCompl) 1
private lemma mulRight_one_eq_proj {e : R} {S T : AddSubgroup R}
    (h : EqProjector (AddMonoidHom.mulRight e) S T) : e = projector S T h.isCompl 1 := by
  simpa only [AddMonoidHom.mulRight_apply, one_mul] using DFunLike.congr_fun (h.eq h.isCompl) 1
private lemma lann_le_of_mem {x : R} {S : Set R} (hx : x ∈ S) :
    Ring.leftAnnihilator S ≤ Ring.elemLeftAnnihilator x :=
  fun _ hr ↦ Ring.mem_leftAnnihilator_iff.mpr (Ring.mem_leftAnnihilator.mp hr x hx)
private lemma rann_le_of_mem {x : R} {S : Set R} (hx : x ∈ S) :
    Ring.rightAnnihilator S ≤ Ring.elemRightAnnihilator x :=
  fun _ hr ↦ Ring.mem_rightAnnihilator_iff.mpr (Ring.mem_rightAnnihilator.mp hr x hx)

private lemma isOuter_of_lann {a x : R} (hx : IsInnerInverse a x)
    (hle : Ring.elemLeftAnnihilator (x * a) ≤ Ring.elemLeftAnnihilator x) :
    IsOuterInverse a x := by
  have hm : 1 - x * a ∈ Ring.elemLeftAnnihilator (x * a) := by
    rw [Ring.mem_leftAnnihilator_iff, sub_mul, one_mul, hx.isIdempotentElem_mul_left.eq, sub_self]
  have hz := Ring.mem_leftAnnihilator_iff.mp (hle hm)
  rw [sub_mul, one_mul, sub_eq_zero] at hz; exact isOuterInverse_iff.mpr hz.symm
private lemma isOuter_of_rann {a x : R} (hx : IsInnerInverse a x)
    (hle : Ring.elemRightAnnihilator (a * x) ≤ Ring.elemRightAnnihilator x) :
    IsOuterInverse a x := by
  have hm : 1 - a * x ∈ Ring.elemRightAnnihilator (a * x) := by
    rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, hx.isIdempotentElem_mul_right.eq,
      sub_self]
  have hz := Ring.mem_rightAnnihilator_iff.mp (hle hm)
  rw [mul_sub, mul_one, ← mul_assoc, sub_eq_zero] at hz; exact isOuterInverse_iff.mpr hz.symm
private lemma isOuter_of_lann_rprin {a x : R} {S : Submodule Rᵐᵒᵖ R} (hx : IsInnerInverse a x)
    (hS : Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S)
    (hle : Ring.leftAnnihilator (S : Set R) ≤ Ring.elemLeftAnnihilator x) : IsOuterInverse a x :=
  isOuter_of_lann hx ((leftAnnihilator_span_singleton_right (x * a)).symm.trans_le (hS ▸ hle))
private lemma isOuter_of_rann_lprin {a x : R} {S' : Submodule R R} (hx : IsInnerInverse a x)
    (hS' : Submodule.span R ({a * x} : Set R) = S')
    (hle : Ring.rightAnnihilator (S' : Set R) ≤ Ring.elemRightAnnihilator x) : IsOuterInverse a x :=
  isOuter_of_rann hx ((rightAnnihilator_span_singleton_left (a * x)).symm.trans_le (hS' ▸ hle))

private lemma proj_rann_absorb {a a1 : R} {S : Submodule Rᵐᵒᵖ R}
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (ha1 : IsInnerInverse a a1) :
    projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 * a1 * a =
      projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 := by
  let p := projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1
  have hap : a * p = a := (rightIdeal_projector_one_mul_eq_iff hS a).2.mpr le_rfl
  have hmS : p - p * a1 * a ∈ S := by
    rw [show p - p * a1 * a = p * (1 - a1 * a) by rw [mul_sub, mul_one, ← mul_assoc]]
    simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using
      S.smul_mem (MulOpposite.op (1 - a1 * a)) (projector_apply_mem hS 1)
  have hmR : p - p * a1 * a ∈ Ring.elemRightAnnihilator a := by
    rw [Ring.mem_rightAnnihilator_iff, mul_sub, hap, ← mul_assoc a (p * a1) a,
      ← mul_assoc a p a1, hap, ha1.eq, sub_self]
  exact (sub_eq_zero.mp (AddSubgroup.disjoint_def.mp hS.disjoint hmS hmR)).symm
private lemma proj_rprin_absorb {a a1 : R} {T : Submodule Rᵐᵒᵖ R}
    (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup)
    (ha1 : IsInnerInverse a a1) :
    a * a1 * projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1 =
      projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1 := by
  obtain ⟨r, hr⟩ := mem_span_singleton_right_iff.mp (projector_apply_mem hT 1)
  rw [← hr, ← mul_assoc (a * a1) a r, ha1.eq]
private lemma proj_lann_absorb {a a1 : R} {S' : Submodule R R}
    (hS' : IsCompl S'.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (ha1 : IsInnerInverse a a1) :
    a * a1 * projector S'.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS' 1 =
      projector S'.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS' 1 := by
  let p' := projector S'.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS' 1
  have hp'a : p' * a = a := (leftIdeal_mul_projector_one_eq_iff hS' a).2.mpr le_rfl
  have hmS' : p' - a * a1 * p' ∈ S' := by
    rw [show p' - a * a1 * p' = (1 - a * a1) * p' by rw [sub_mul, one_mul]]
    simpa only [smul_eq_mul] using S'.smul_mem (1 - a * a1) (projector_apply_mem hS' 1)
  have hmL : p' - a * a1 * p' ∈ Ring.elemLeftAnnihilator a := by
    rw [Ring.mem_leftAnnihilator_iff, sub_mul, hp'a, mul_assoc (a * a1) p' a, hp'a, ha1.eq,
      sub_self]
  exact (sub_eq_zero.mp (AddSubgroup.disjoint_def.mp hS'.disjoint hmS' hmL)).symm
private lemma proj_lprin_absorb {a a1 : R} {T' : Submodule R R}
    (hT' : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T'.toAddSubgroup)
    (ha1 : IsInnerInverse a a1) :
    projector (Submodule.span R ({a} : Set R)).toAddSubgroup T'.toAddSubgroup hT' 1 * a1 * a =
      projector (Submodule.span R ({a} : Set R)).toAddSubgroup T'.toAddSubgroup hT' 1 := by
  obtain ⟨r, hr⟩ := mem_span_singleton_left_iff.mp (projector_apply_mem hT' 1)
  rw [← hr, mul_assoc r a a1, mul_assoc r (a * a1) a, ha1.eq]

private lemma semigroup_of_lr {a a1 L R' : R} (hLid : IsIdempotentElem L) (haL : a * L = a)
    (hR'a : R' * a = a) (hLa : L * a1 * a = L) (haR' : a * a1 * R' = R') :
    IsSemigroupInverse a (L * a1 * R') ∧ a * (L * a1 * R') = R' ∧ (L * a1 * R') * a = L := by
  have hax : a * (L * a1 * R') = R' := by
    rw [← mul_assoc a (L * a1) R', ← mul_assoc a L a1, haL, haR']
  have hxa : (L * a1 * R') * a = L := by rw [mul_assoc (L * a1) R' a, hR'a, hLa]
  exact ⟨isSemigroupInverse_iff.mpr ⟨by rw [hax, hR'a],
    by rw [hxa, ← mul_assoc L (L * a1) R', ← mul_assoc L L a1, hLid.eq]⟩, hax, hxa⟩
private lemma lr_indep {a a1 b1 L R' : R} (ha1 : IsInnerInverse a a1)
    (hLb : L * b1 * a = L) (hbR' : a * b1 * R' = R') : L * a1 * R' = L * b1 * R' := by
  calc L * a1 * R' = (L * b1 * a) * a1 * (a * b1 * R') := by rw [hLb, hbR']
    _ = L * b1 * (a * a1 * a) * b1 * R' := by simp only [mul_assoc]
    _ = L * b1 * (a * b1 * R') := by rw [ha1.eq]; simp only [mul_assoc]
    _ = L * b1 * R' := by rw [hbR']

/-- Invariance of $\rho_{\mathcal{S},\mathrm{rann}(a)}(1) a^{(1)}
\rho_{a\mathcal{R},\mathcal{T}}(1)$ across all inner inverses $a^{(1)} \in a\{1\}$. -/
theorem projector_rann_mul_innerInverse_projector_rprin_eq {a a1 b1 : R} {S T : Submodule Rᵐᵒᵖ R}
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup)
    (ha1 : IsInnerInverse a a1) (hb1 : IsInnerInverse a b1) :
    projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 * a1 *
        projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1 =
      projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 * b1 *
        projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1 :=
  lr_indep ha1 (proj_rann_absorb hS hb1) (proj_rprin_absorb hT hb1)

/-- Invariance of $\rho_{\mathcal{R}a,\mathcal{T}}(1) a^{(1)}
\rho_{\mathcal{S},\mathrm{lann}(a)}(1)$ across all inner inverses $a^{(1)} \in a\{1\}$. -/
theorem projector_lprin_mul_innerInverse_projector_lann_eq {a a1 b1 : R} {S T : Submodule R R}
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup)
    (ha1 : IsInnerInverse a a1) (hb1 : IsInnerInverse a b1) :
    projector (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1 * a1 *
        projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS 1 =
      projector (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1 * b1 *
        projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS 1 :=
  lr_indep ha1 (proj_lprin_absorb hT hb1) (proj_lann_absorb hS hb1)

/-- Invariance of $\rho_{\mathcal{S},\mathrm{rann}(a)}(1) a^{(1)}
\rho_{\mathcal{S}',\mathrm{lann}(a)}(1)$ across all inner inverses $a^{(1)} \in a\{1\}$. -/
theorem projector_rann_mul_innerInverse_projector_lann_eq {a a1 b1 : R}
    {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R}
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (hS' : IsCompl S'.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (ha1 : IsInnerInverse a a1) (hb1 : IsInnerInverse a b1) :
    projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 * a1 *
        projector S'.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS' 1 =
      projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 * b1 *
        projector S'.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS' 1 :=
  lr_indep ha1 (proj_rann_absorb hS hb1) (proj_lann_absorb hS' hb1)

/-- Invariance of $\rho_{\mathcal{R}a,\mathcal{T}'}(1) a^{(1)}
\rho_{a\mathcal{R},\mathcal{T}}(1)$ across all inner inverses $a^{(1)} \in a\{1\}$. -/
theorem projector_lprin_mul_innerInverse_projector_rprin_eq {a a1 b1 : R}
    {T : Submodule Rᵐᵒᵖ R} {T' : Submodule R R}
    (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup)
    (hT' : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T'.toAddSubgroup)
    (ha1 : IsInnerInverse a a1) (hb1 : IsInnerInverse a b1) :
    projector (Submodule.span R ({a} : Set R)).toAddSubgroup T'.toAddSubgroup hT' 1 * a1 *
        projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1 =
      projector (Submodule.span R ({a} : Set R)).toAddSubgroup T'.toAddSubgroup hT' 1 * b1 *
        projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1 :=
  lr_indep ha1 (proj_lprin_absorb hT' hb1) (proj_rprin_absorb hT hb1)

/-- Eight-way projector, `{1}`-inverse, and oblique-projector product characterization of
`IsReflexiveRprinRannInverse a S T x`. -/
theorem isReflexiveRprinRannInverse_tfae (a x : R) (S T : Submodule Rᵐᵒᵖ R) :
    List.TFAE
      [IsReflexiveRprinRannInverse a S T x,
       EqProjector (AddMonoidHom.mulLeft (a * x))
           (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulLeft (x * a)) S.toAddSubgroup
           (Ring.elemRightAnnihilator a).toAddSubgroup ∧ x ∈ S,
       EqProjector (AddMonoidHom.mulLeft (a * x))
           (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulLeft (x * a)) S.toAddSubgroup
           (Ring.elemRightAnnihilator a).toAddSubgroup ∧
         Ring.leftAnnihilator (S : Set R) ≤ Ring.elemLeftAnnihilator x,
       EqProjector (AddMonoidHom.mulLeft (a * x))
           (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulLeft (x * a)) S.toAddSubgroup
           (Ring.elemRightAnnihilator a).toAddSubgroup ∧ T ≤ Ring.elemRightAnnihilator x,
       IsInnerInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S ∧
         Ring.elemRightAnnihilator (a * x) = T ∧ x ∈ S,
       IsInnerInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S ∧
         Ring.elemRightAnnihilator (a * x) = T ∧
         Ring.leftAnnihilator (S : Set R) ≤ Ring.elemLeftAnnihilator x,
       IsInnerInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S ∧
         Ring.elemRightAnnihilator (a * x) = T ∧ T ≤ Ring.elemRightAnnihilator x,
       ∃ (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
         (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup)
         (a1 : R), IsInnerInverse a a1 ∧
         x = projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 * a1 *
           projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1] := by
  tfae_have 2 ↔ 5 := by rw [eqProj_mulLeft_ax_iff, eqProj_mulLeft_xa_iff]; tauto
  tfae_have 3 ↔ 6 := by rw [eqProj_mulLeft_ax_iff, eqProj_mulLeft_xa_iff]; tauto
  tfae_have 4 ↔ 7 := by rw [eqProj_mulLeft_ax_iff, eqProj_mulLeft_xa_iff]; tauto
  tfae_have 1 → 8 := fun h ↦ by
    obtain ⟨hs, hS, hT⟩ := isReflexiveRprinRannInverse_iff.mp h
    have hax := hT ▸ isSemigroupInverse_iff_eqProjector_mulLeft_mul.mp hs
    have hxa := hS ▸ isSemigroupInverse_iff_eqProjector_mulLeft_swap.mp hs
    refine ⟨hxa.isCompl, hax.isCompl, x, h.2, ?_⟩
    rw [← mulLeft_one_eq_proj hxa, ← mulLeft_one_eq_proj hax, h.1.mul_self, ← mul_assoc,
      h.1.mul_self]
  tfae_have 8 → 2 := by
    rintro ⟨hS, hT, a1, ha1, rfl⟩
    obtain ⟨_, hax, hxa⟩ := semigroup_of_lr (isIdempotentElem_projector_one_rightIdeal hS)
      ((rightIdeal_projector_one_mul_eq_iff hS a).2.mpr le_rfl)
      ((rightIdeal_projector_one_mul_eq_iff hT a).1.mpr le_rfl)
      (proj_rann_absorb hS ha1) (proj_rprin_absorb hT ha1)
    refine ⟨eqProj_of_mulLeft hT hax, eqProj_of_mulLeft hS hxa, ?_⟩
    rw [mul_assoc]; simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using
      S.smul_mem (MulOpposite.op _) (projector_apply_mem hS 1)
  tfae_have 5 → 6 := fun ⟨hx, hS, hT, hxS⟩ ↦ ⟨hx, hS, hT, lann_le_of_mem hxS⟩
  tfae_have 6 → 1 := fun ⟨hx, hS, hT, hle⟩ ↦
    let ho := isOuter_of_lann_rprin hx hS hle
    isReflexiveRprinRannInverse_iff.mpr ⟨isSemigroupInverse_iff_inner_outer.mpr ⟨hx, ho⟩,
      ho.ideal_annihilator_eqs.2.1.symm.trans hS, ho.ideal_annihilator_eqs.1.symm.trans hT⟩
  tfae_have 1 → 7 := fun h ↦
    ⟨h.2, h.1.isOuterInverse.ideal_annihilator_eqs.2.1.trans h.1.span_right_eq,
      h.1.isOuterInverse.ideal_annihilator_eqs.1.trans h.1.rightAnnihilator_eq,
      h.1.rightAnnihilator_eq.ge⟩
  tfae_have 7 → 1 := fun ⟨hx, hS, hT, hle⟩ ↦
    let ho := isOuter_of_rann hx (hT ▸ hle)
    isReflexiveRprinRannInverse_iff.mpr ⟨isSemigroupInverse_iff_inner_outer.mpr ⟨hx, ho⟩,
      ho.ideal_annihilator_eqs.2.1.symm.trans hS, ho.ideal_annihilator_eqs.1.symm.trans hT⟩
  tfae_finish

/-- Eight-way projector, `{1}`-inverse, and oblique-projector product characterization of
`IsReflexiveLprinLannInverse a S T x` (with repaired `elemLeftAnnihilator (x * a) = T`). -/
theorem isReflexiveLprinLannInverse_tfae (a x : R) (S T : Submodule R R) :
    List.TFAE
      [IsReflexiveLprinLannInverse a S T x,
       EqProjector (AddMonoidHom.mulRight (a * x)) S.toAddSubgroup
           (Ring.elemLeftAnnihilator a).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulRight (x * a))
           (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup ∧ x ∈ S,
       EqProjector (AddMonoidHom.mulRight (a * x)) S.toAddSubgroup
           (Ring.elemLeftAnnihilator a).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulRight (x * a))
           (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup ∧
         Ring.rightAnnihilator (S : Set R) ≤ Ring.elemRightAnnihilator x,
       EqProjector (AddMonoidHom.mulRight (a * x)) S.toAddSubgroup
           (Ring.elemLeftAnnihilator a).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulRight (x * a))
           (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup ∧
         T ≤ Ring.elemLeftAnnihilator x,
       IsInnerInverse a x ∧ Submodule.span R ({a * x} : Set R) = S ∧
         Ring.elemLeftAnnihilator (x * a) = T ∧ x ∈ S,
       IsInnerInverse a x ∧ Submodule.span R ({a * x} : Set R) = S ∧
         Ring.elemLeftAnnihilator (x * a) = T ∧
         Ring.rightAnnihilator (S : Set R) ≤ Ring.elemRightAnnihilator x,
       IsInnerInverse a x ∧ Submodule.span R ({a * x} : Set R) = S ∧
         Ring.elemLeftAnnihilator (x * a) = T ∧ T ≤ Ring.elemLeftAnnihilator x,
       ∃ (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
         (hT : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup)
         (a1 : R), IsInnerInverse a a1 ∧
         x = projector (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1 * a1 *
           projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS 1] := by
  tfae_have 2 ↔ 5 := by rw [eqProj_mulRight_ax_iff, eqProj_mulRight_xa_iff]; tauto
  tfae_have 3 ↔ 6 := by rw [eqProj_mulRight_ax_iff, eqProj_mulRight_xa_iff]; tauto
  tfae_have 4 ↔ 7 := by rw [eqProj_mulRight_ax_iff, eqProj_mulRight_xa_iff]; tauto
  tfae_have 1 → 8 := fun h ↦ by
    obtain ⟨hs, hS, hT⟩ := isReflexiveLprinLannInverse_iff.mp h
    have hax := hS ▸ isSemigroupInverse_iff_eqProjector_mulRight_mul.mp hs
    have hxa := hT ▸ isSemigroupInverse_iff_eqProjector_mulRight_swap.mp hs
    refine ⟨hax.isCompl, hxa.isCompl, x, h.2, ?_⟩
    rw [← mulRight_one_eq_proj hxa, ← mulRight_one_eq_proj hax, h.1.mul_self, ← mul_assoc,
      h.1.mul_self]
  tfae_have 8 → 2 := by
    rintro ⟨hS, hT, a1, ha1, rfl⟩
    obtain ⟨_, hax, hxa⟩ := semigroup_of_lr (isIdempotentElem_projector_one_leftIdeal hT)
      ((leftIdeal_mul_projector_one_eq_iff hT a).1.mpr le_rfl)
      ((leftIdeal_mul_projector_one_eq_iff hS a).2.mpr le_rfl)
      (proj_lprin_absorb hT ha1) (proj_lann_absorb hS ha1)
    refine ⟨eqProj_of_mulRight hS hax, eqProj_of_mulRight hT hxa, ?_⟩
    simpa only [smul_eq_mul] using S.smul_mem _ (projector_apply_mem hS 1)
  tfae_have 5 → 6 := fun ⟨hx, hS, hT, hxS⟩ ↦ ⟨hx, hS, hT, rann_le_of_mem hxS⟩
  tfae_have 6 → 1 := fun ⟨hx, hS, hT, hle⟩ ↦
    let ho := isOuter_of_rann_lprin hx hS hle
    isReflexiveLprinLannInverse_iff.mpr ⟨isSemigroupInverse_iff_inner_outer.mpr ⟨hx, ho⟩,
      ho.ideal_annihilator_eqs.2.2.1.symm.trans hS, ho.ideal_annihilator_eqs.2.2.2.symm.trans hT⟩
  tfae_have 1 → 7 := fun h ↦
    ⟨h.2, h.1.isOuterInverse.ideal_annihilator_eqs.2.2.1.trans h.1.span_left_eq,
      h.1.isOuterInverse.ideal_annihilator_eqs.2.2.2.trans h.1.leftAnnihilator_eq,
      h.1.leftAnnihilator_eq.ge⟩
  tfae_have 7 → 1 := fun ⟨hx, hS, hT, hle⟩ ↦
    let ho := isOuter_of_lann hx (hT ▸ hle)
    isReflexiveLprinLannInverse_iff.mpr ⟨isSemigroupInverse_iff_inner_outer.mpr ⟨hx, ho⟩,
      ho.ideal_annihilator_eqs.2.2.1.symm.trans hS, ho.ideal_annihilator_eqs.2.2.2.symm.trans hT⟩
  tfae_finish

/-- Eight-way projector, `{1}`-inverse, and oblique-projector product characterization of
`IsReflexiveRprinLprinInverse a S S' x`. -/
theorem isReflexiveRprinLprinInverse_tfae (a x : R) (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R) :
    List.TFAE
      [IsReflexiveRprinLprinInverse a S S' x,
       EqProjector (AddMonoidHom.mulLeft (x * a)) S.toAddSubgroup
           (Ring.elemRightAnnihilator a).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulRight (a * x)) S'.toAddSubgroup
           (Ring.elemLeftAnnihilator a).toAddSubgroup ∧ x ∈ (S : Set R) ∪ (S' : Set R),
       EqProjector (AddMonoidHom.mulLeft (x * a)) S.toAddSubgroup
           (Ring.elemRightAnnihilator a).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulRight (a * x)) S'.toAddSubgroup
           (Ring.elemLeftAnnihilator a).toAddSubgroup ∧
         Ring.leftAnnihilator (S : Set R) ≤ Ring.elemLeftAnnihilator x,
       EqProjector (AddMonoidHom.mulLeft (x * a)) S.toAddSubgroup
           (Ring.elemRightAnnihilator a).toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulRight (a * x)) S'.toAddSubgroup
           (Ring.elemLeftAnnihilator a).toAddSubgroup ∧
         Ring.rightAnnihilator (S' : Set R) ≤ Ring.elemRightAnnihilator x,
       IsInnerInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S ∧
         Submodule.span R ({a * x} : Set R) = S' ∧ x ∈ (S : Set R) ∪ (S' : Set R),
       IsInnerInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S ∧
         Submodule.span R ({a * x} : Set R) = S' ∧
         Ring.leftAnnihilator (S : Set R) ≤ Ring.elemLeftAnnihilator x,
       IsInnerInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S ∧
         Submodule.span R ({a * x} : Set R) = S' ∧
         Ring.rightAnnihilator (S' : Set R) ≤ Ring.elemRightAnnihilator x,
       IsVonNeumannRegularElem a ∧
         ∃ (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
           (hS' : IsCompl S'.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
           (a1 : R), IsInnerInverse a a1 ∧
           x = projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 * a1 *
             projector S'.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS' 1] := by
  tfae_have 2 ↔ 5 := by rw [eqProj_mulLeft_xa_iff, eqProj_mulRight_ax_iff]; tauto
  tfae_have 3 ↔ 6 := by rw [eqProj_mulLeft_xa_iff, eqProj_mulRight_ax_iff]; tauto
  tfae_have 4 ↔ 7 := by rw [eqProj_mulLeft_xa_iff, eqProj_mulRight_ax_iff]; tauto
  tfae_have 1 → 8 := fun h ↦ by
    obtain ⟨hs, hS, hS'⟩ := isReflexiveRprinLprinInverse_iff.mp h
    have hxa := hS ▸ isSemigroupInverse_iff_eqProjector_mulLeft_swap.mp hs
    have hax := hS' ▸ isSemigroupInverse_iff_eqProjector_mulRight_mul.mp hs
    refine ⟨h.2.isVonNeumannRegularElem, hxa.isCompl, hax.isCompl, x, h.2, ?_⟩
    rw [← mulLeft_one_eq_proj hxa, ← mulRight_one_eq_proj hax, h.1.mul_self, ← mul_assoc,
      h.1.mul_self]
  tfae_have 8 → 2 := by
    rintro ⟨_, hS, hS', a1, ha1, rfl⟩
    obtain ⟨_, hax, hxa⟩ := semigroup_of_lr (isIdempotentElem_projector_one_rightIdeal hS)
      ((rightIdeal_projector_one_mul_eq_iff hS a).2.mpr le_rfl)
      ((leftIdeal_mul_projector_one_eq_iff hS' a).2.mpr le_rfl)
      (proj_rann_absorb hS ha1) (proj_lann_absorb hS' ha1)
    refine ⟨eqProj_of_mulLeft hS hxa, eqProj_of_mulRight hS' hax, Or.inl (SetLike.mem_coe.mpr ?_)⟩
    rw [mul_assoc]; simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using
      S.smul_mem (MulOpposite.op _) (projector_apply_mem hS 1)
  tfae_have 5 → 1 := fun ⟨hx, hS, hS', hmem⟩ ↦
    let ho := hmem.elim (fun hxS ↦ isOuter_of_lann_rprin hx hS (lann_le_of_mem hxS))
      (fun hxS' ↦ isOuter_of_rann_lprin hx hS' (rann_le_of_mem hxS'))
    isReflexiveRprinLprinInverse_iff.mpr ⟨isSemigroupInverse_iff_inner_outer.mpr ⟨hx, ho⟩,
      ho.ideal_annihilator_eqs.2.1.symm.trans hS, ho.ideal_annihilator_eqs.2.2.1.symm.trans hS'⟩
  tfae_have 1 → 6 := fun h ↦
    ⟨h.2, h.1.isOuterInverse.ideal_annihilator_eqs.2.1.trans h.1.span_right_eq,
      h.1.isOuterInverse.ideal_annihilator_eqs.2.2.1.trans h.1.span_left_eq,
      lann_le_of_mem h.1.mem_right⟩
  tfae_have 6 → 1 := fun ⟨hx, hS, hS', hle⟩ ↦
    let ho := isOuter_of_lann_rprin hx hS hle
    isReflexiveRprinLprinInverse_iff.mpr ⟨isSemigroupInverse_iff_inner_outer.mpr ⟨hx, ho⟩,
      ho.ideal_annihilator_eqs.2.1.symm.trans hS, ho.ideal_annihilator_eqs.2.2.1.symm.trans hS'⟩
  tfae_have 1 → 7 := fun h ↦
    ⟨h.2, h.1.isOuterInverse.ideal_annihilator_eqs.2.1.trans h.1.span_right_eq,
      h.1.isOuterInverse.ideal_annihilator_eqs.2.2.1.trans h.1.span_left_eq,
      rann_le_of_mem h.1.mem_left⟩
  tfae_have 7 → 1 := fun ⟨hx, hS, hS', hle⟩ ↦
    let ho := isOuter_of_rann_lprin hx hS' hle
    isReflexiveRprinLprinInverse_iff.mpr ⟨isSemigroupInverse_iff_inner_outer.mpr ⟨hx, ho⟩,
      ho.ideal_annihilator_eqs.2.1.symm.trans hS, ho.ideal_annihilator_eqs.2.2.1.symm.trans hS'⟩
  tfae_finish

/-- Six-way projector, `{1}`-inverse, and oblique-projector product characterization of
`IsReflexiveRannLannInverse a T T' x` (with repaired `elemLeftAnnihilator (x * a) = T'`). -/
theorem isReflexiveRannLannInverse_tfae (a x : R) (T : Submodule Rᵐᵒᵖ R) (T' : Submodule R R) :
    List.TFAE
      [IsReflexiveRannLannInverse a T T' x,
       EqProjector (AddMonoidHom.mulLeft (a * x))
           (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulRight (x * a))
           (Submodule.span R ({a} : Set R)).toAddSubgroup T'.toAddSubgroup ∧
         T ≤ Ring.elemRightAnnihilator x,
       EqProjector (AddMonoidHom.mulLeft (a * x))
           (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulRight (x * a))
           (Submodule.span R ({a} : Set R)).toAddSubgroup T'.toAddSubgroup ∧
         T' ≤ Ring.elemLeftAnnihilator x,
       IsInnerInverse a x ∧ Ring.elemRightAnnihilator (a * x) = T ∧
         Ring.elemLeftAnnihilator (x * a) = T' ∧ T ≤ Ring.elemRightAnnihilator x,
       IsInnerInverse a x ∧ Ring.elemRightAnnihilator (a * x) = T ∧
         Ring.elemLeftAnnihilator (x * a) = T' ∧ T' ≤ Ring.elemLeftAnnihilator x,
       ∃ (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup)
         (hT' : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T'.toAddSubgroup)
         (a1 : R), IsInnerInverse a a1 ∧
         x = projector (Submodule.span R ({a} : Set R)).toAddSubgroup T'.toAddSubgroup hT' 1 * a1 *
           projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1] := by
  tfae_have 2 ↔ 4 := by rw [eqProj_mulLeft_ax_iff, eqProj_mulRight_xa_iff]; tauto
  tfae_have 3 ↔ 5 := by rw [eqProj_mulLeft_ax_iff, eqProj_mulRight_xa_iff]; tauto
  tfae_have 1 → 6 := fun h ↦ by
    obtain ⟨hs, hT, hT'⟩ := isReflexiveRannLannInverse_iff.mp h
    have hax := hT ▸ isSemigroupInverse_iff_eqProjector_mulLeft_mul.mp hs
    have hxa := hT' ▸ isSemigroupInverse_iff_eqProjector_mulRight_swap.mp hs
    refine ⟨hax.isCompl, hxa.isCompl, x, h.2, ?_⟩
    rw [← mulRight_one_eq_proj hxa, ← mulLeft_one_eq_proj hax, h.1.mul_self, ← mul_assoc,
      h.1.mul_self]
  tfae_have 6 → 2 := by
    rintro ⟨hT, hT', a1, ha1, rfl⟩
    obtain ⟨hs, hax, hxa⟩ := semigroup_of_lr (isIdempotentElem_projector_one_leftIdeal hT')
      ((leftIdeal_mul_projector_one_eq_iff hT' a).1.mpr le_rfl)
      ((rightIdeal_projector_one_mul_eq_iff hT a).1.mpr le_rfl)
      (proj_lprin_absorb hT' ha1) (proj_rprin_absorb hT ha1)
    have hp_ax := eqProj_of_mulLeft hT hax
    have ho : IsOuterInverse a _ := isOuterInverse_iff.mpr (isSemigroupInverse_iff.mp hs).2
    exact ⟨hp_ax, eqProj_of_mulRight hT' hxa,
      (ho.ideal_annihilator_eqs.1.symm.trans (eqProj_mulLeft_ax_iff.mp hp_ax).2).ge⟩
  tfae_have 4 → 1 := fun ⟨hx, hT, hT', hle⟩ ↦
    let ho := isOuter_of_rann hx (hT ▸ hle)
    isReflexiveRannLannInverse_iff.mpr ⟨isSemigroupInverse_iff_inner_outer.mpr ⟨hx, ho⟩,
      ho.ideal_annihilator_eqs.1.symm.trans hT, ho.ideal_annihilator_eqs.2.2.2.symm.trans hT'⟩
  tfae_have 1 → 5 := fun h ↦
    ⟨h.2, h.1.isOuterInverse.ideal_annihilator_eqs.1.trans h.1.rightAnnihilator_eq,
      h.1.isOuterInverse.ideal_annihilator_eqs.2.2.2.trans h.1.leftAnnihilator_eq,
      h.1.leftAnnihilator_eq.ge⟩
  tfae_have 5 → 1 := fun ⟨hx, hT, hT', hle⟩ ↦
    let ho := isOuter_of_lann hx (hT' ▸ hle)
    isReflexiveRannLannInverse_iff.mpr ⟨isSemigroupInverse_iff_inner_outer.mpr ⟨hx, ho⟩,
      ho.ideal_annihilator_eqs.1.symm.trans hT, ho.ideal_annihilator_eqs.2.2.2.symm.trans hT'⟩
  tfae_finish

/-- Six-way projector, `{1}`-inverse, and oblique-projector product characterization of `{1,2}`-
inverses with prescribed principal right ideal `x * R = S`. -/
theorem isSemigroupInverse_rprin_tfae (a x : R) (S : Submodule Rᵐᵒᵖ R) :
    List.TFAE
      [IsSemigroupInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x} : Set R) = S,
       EqProjector (AddMonoidHom.mulLeft (x * a)) S.toAddSubgroup
         (Ring.elemRightAnnihilator a).toAddSubgroup ∧ x ∈ S,
       EqProjector (AddMonoidHom.mulLeft (x * a)) S.toAddSubgroup
         (Ring.elemRightAnnihilator a).toAddSubgroup ∧
         Ring.leftAnnihilator (S : Set R) ≤ Ring.elemLeftAnnihilator x,
       IsInnerInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S ∧ x ∈ S,
       IsInnerInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S ∧
         Ring.leftAnnihilator (S : Set R) ≤ Ring.elemLeftAnnihilator x,
       IsVonNeumannRegularElem a ∧
         ∃ (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup) (a1 : R),
           IsInnerInverse a a1 ∧
           x = projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup
             hS 1 * a1] := by
  tfae_have 2 ↔ 4 := by rw [← and_assoc, eqProj_mulLeft_xa_iff]
  tfae_have 3 ↔ 5 := by rw [← and_assoc, eqProj_mulLeft_xa_iff]
  tfae_have 1 → 6 := fun ⟨hs, hS⟩ ↦ by
    have hxa := hS ▸ isSemigroupInverse_iff_eqProjector_mulLeft_swap.mp hs
    refine ⟨hs.isInnerInverse_left.isVonNeumannRegularElem, hxa.isCompl, x,
      hs.isInnerInverse_left, ?_⟩
    rw [← mulLeft_one_eq_proj hxa, (isSemigroupInverse_iff.mp hs).2]
  tfae_have 6 → 2 := by
    rintro ⟨_, hS, a1, ha1, rfl⟩
    refine ⟨eqProj_of_mulLeft hS (proj_rann_absorb hS ha1), ?_⟩
    simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using
      S.smul_mem (MulOpposite.op a1) (projector_apply_mem hS 1)
  tfae_have 2 → 3 := fun ⟨hxa, hxS⟩ ↦ ⟨hxa, lann_le_of_mem hxS⟩
  tfae_have 5 → 1 := fun ⟨hx, hS, hle⟩ ↦
    let ho := isOuter_of_lann_rprin hx hS hle
    ⟨isSemigroupInverse_iff_inner_outer.mpr ⟨hx, ho⟩, ho.ideal_annihilator_eqs.2.1.symm.trans hS⟩
  tfae_finish

/-- Four-way projector, `{1}`-inverse, and oblique-projector product characterization of `{1,2}`-
inverses with prescribed right annihilator `rann(x) = T`. -/
theorem isSemigroupInverse_rann_tfae (a x : R) (T : Submodule Rᵐᵒᵖ R) :
    List.TFAE
      [IsSemigroupInverse a x ∧ Ring.elemRightAnnihilator x = T,
       EqProjector (AddMonoidHom.mulLeft (a * x))
         (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup ∧
         T ≤ Ring.elemRightAnnihilator x,
       IsInnerInverse a x ∧ Ring.elemRightAnnihilator (a * x) = T ∧
         T ≤ Ring.elemRightAnnihilator x,
       ∃ (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup)
         (a1 : R), IsInnerInverse a a1 ∧
         x = a1 * projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup
           hT 1] := by
  tfae_have 2 ↔ 3 := by rw [← and_assoc, eqProj_mulLeft_ax_iff]
  tfae_have 1 → 4 := fun ⟨hs, hT⟩ ↦ by
    have hax := hT ▸ isSemigroupInverse_iff_eqProjector_mulLeft_mul.mp hs
    refine ⟨hax.isCompl, x, hs.isInnerInverse_left, ?_⟩
    rw [← mulLeft_one_eq_proj hax, ← mul_assoc, (isSemigroupInverse_iff.mp hs).2]
  tfae_have 4 → 2 := by
    rintro ⟨hT, a1, ha1, rfl⟩
    let q := projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1
    have hax : a * (a1 * q) = q := by rw [← mul_assoc]; exact proj_rprin_absorb hT ha1
    have ho : IsOuterInverse a (a1 * q) := isOuterInverse_iff.mpr
      (by rw [mul_assoc (a1 * q) a (a1 * q), hax, mul_assoc a1 q q,
        (isIdempotentElem_projector_one_rightIdeal hT).eq])
    have hp := eqProj_of_mulLeft hT hax
    exact ⟨hp, (ho.ideal_annihilator_eqs.1.symm.trans (eqProj_mulLeft_ax_iff.mp hp).2).ge⟩
  tfae_have 3 → 1 := fun ⟨hx, hT, hle⟩ ↦
    let ho := isOuter_of_rann hx (hT ▸ hle)
    ⟨isSemigroupInverse_iff_inner_outer.mpr ⟨hx, ho⟩, ho.ideal_annihilator_eqs.1.symm.trans hT⟩
  tfae_finish

/-- Six-way projector, `{1}`-inverse, and oblique-projector product characterization of `{1,2}`-
inverses with prescribed principal left ideal `R * x = S`. -/
theorem isSemigroupInverse_lprin_tfae (a x : R) (S : Submodule R R) :
    List.TFAE
      [IsSemigroupInverse a x ∧ Submodule.span R ({x} : Set R) = S,
       EqProjector (AddMonoidHom.mulRight (a * x)) S.toAddSubgroup
         (Ring.elemLeftAnnihilator a).toAddSubgroup ∧ x ∈ S,
       EqProjector (AddMonoidHom.mulRight (a * x)) S.toAddSubgroup
         (Ring.elemLeftAnnihilator a).toAddSubgroup ∧
         Ring.rightAnnihilator (S : Set R) ≤ Ring.elemRightAnnihilator x,
       IsInnerInverse a x ∧ Submodule.span R ({a * x} : Set R) = S ∧ x ∈ S,
       IsInnerInverse a x ∧ Submodule.span R ({a * x} : Set R) = S ∧
         Ring.rightAnnihilator (S : Set R) ≤ Ring.elemRightAnnihilator x,
       IsVonNeumannRegularElem a ∧
         ∃ (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup) (a1 : R),
           IsInnerInverse a a1 ∧
           x = a1 * projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup
             hS 1] := by
  tfae_have 2 ↔ 4 := by rw [← and_assoc, eqProj_mulRight_ax_iff]
  tfae_have 3 ↔ 5 := by rw [← and_assoc, eqProj_mulRight_ax_iff]
  tfae_have 1 → 6 := fun ⟨hs, hS⟩ ↦ by
    have hax := hS ▸ isSemigroupInverse_iff_eqProjector_mulRight_mul.mp hs
    refine ⟨hs.isInnerInverse_left.isVonNeumannRegularElem, hax.isCompl, x,
      hs.isInnerInverse_left, ?_⟩
    rw [← mulRight_one_eq_proj hax, ← mul_assoc, (isSemigroupInverse_iff.mp hs).2]
  tfae_have 6 → 2 := by
    rintro ⟨_, hS, a1, ha1, rfl⟩
    let p' := projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS 1
    have hax : a * (a1 * p') = p' := by rw [← mul_assoc]; exact proj_lann_absorb hS ha1
    refine ⟨eqProj_of_mulRight hS hax, ?_⟩
    simpa only [smul_eq_mul] using S.smul_mem a1 (projector_apply_mem hS 1)
  tfae_have 2 → 3 := fun ⟨hax, hxS⟩ ↦ ⟨hax, rann_le_of_mem hxS⟩
  tfae_have 5 → 1 := fun ⟨hx, hS, hle⟩ ↦
    let ho := isOuter_of_rann_lprin hx hS hle
    ⟨isSemigroupInverse_iff_inner_outer.mpr ⟨hx, ho⟩, ho.ideal_annihilator_eqs.2.2.1.symm.trans hS⟩
  tfae_finish

/-- Four-way projector, `{1}`-inverse, and oblique-projector product characterization of `{1,2}`-
inverses with prescribed left annihilator `lann(x) = T` (repaired `elemLeftAnnihilator (x * a)`). -/
theorem isSemigroupInverse_lann_tfae (a x : R) (T : Submodule R R) :
    List.TFAE
      [IsSemigroupInverse a x ∧ Ring.elemLeftAnnihilator x = T,
       EqProjector (AddMonoidHom.mulRight (x * a))
         (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup ∧
         T ≤ Ring.elemLeftAnnihilator x,
       IsInnerInverse a x ∧ Ring.elemLeftAnnihilator (x * a) = T ∧
         T ≤ Ring.elemLeftAnnihilator x,
       ∃ (hT : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup)
         (a1 : R), IsInnerInverse a a1 ∧
         x = projector (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup
           hT 1 * a1] := by
  tfae_have 2 ↔ 3 := by rw [← and_assoc, eqProj_mulRight_xa_iff]
  tfae_have 1 → 4 := fun ⟨hs, hT⟩ ↦ by
    have hxa := hT ▸ isSemigroupInverse_iff_eqProjector_mulRight_swap.mp hs
    refine ⟨hxa.isCompl, x, hs.isInnerInverse_left, ?_⟩
    rw [← mulRight_one_eq_proj hxa, (isSemigroupInverse_iff.mp hs).2]
  tfae_have 4 → 2 := by
    rintro ⟨hT, a1, ha1, rfl⟩
    let q' := projector (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1
    have hxa : q' * a1 * a = q' := proj_lprin_absorb hT ha1
    have ho : IsOuterInverse a (q' * a1) := isOuterInverse_iff.mpr
      (by rw [hxa, ← mul_assoc q' q' a1, (isIdempotentElem_projector_one_leftIdeal hT).eq])
    have hp := eqProj_of_mulRight hT hxa
    exact ⟨hp, (ho.ideal_annihilator_eqs.2.2.2.symm.trans (eqProj_mulRight_xa_iff.mp hp).2).ge⟩
  tfae_have 3 → 1 := fun ⟨hx, hT, hle⟩ ↦
    let ho := isOuter_of_lann hx (hT ▸ hle)
    ⟨isSemigroupInverse_iff_inner_outer.mpr ⟨hx, ho⟩, ho.ideal_annihilator_eqs.2.2.2.symm.trans hT⟩
  tfae_finish

private lemma hasRprinLprin_of_reg {a : R} {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R}
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (hS' : IsCompl S'.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (hreg : IsVonNeumannRegularElem a) : HasReflexiveRprinLprinInverse a S S' := by
  obtain ⟨a1, ha1⟩ := isVonNeumannRegularElem_iff.mp hreg
  obtain ⟨hs, hax, hxa⟩ := semigroup_of_lr (isIdempotentElem_projector_one_rightIdeal hS)
    ((rightIdeal_projector_one_mul_eq_iff hS a).2.mpr le_rfl)
    ((leftIdeal_mul_projector_one_eq_iff hS' a).2.mpr le_rfl)
    (proj_rann_absorb hS ha1) (proj_lann_absorb hS' ha1)
  have ho : IsOuterInverse a _ := isOuterInverse_iff.mpr (isSemigroupInverse_iff.mp hs).2
  have hpS := (eqProj_mulLeft_xa_iff.mp (eqProj_of_mulLeft hS hxa)).2
  have hpS' := (eqProj_mulRight_ax_iff.mp (eqProj_of_mulRight hS' hax)).2
  exact ⟨_, isReflexiveRprinLprinInverse_iff.mpr ⟨hs,
    ho.ideal_annihilator_eqs.2.1.symm.trans hpS, ho.ideal_annihilator_eqs.2.2.1.symm.trans hpS'⟩⟩

/-- Repaired projector-membership existence characterization for `HasReflexiveRprinLprinInverse`:
replacing $a\{1\} \neq \emptyset$ by $\rho_{\mathcal{S},\mathrm{rann}(a)}(1) \in \mathcal{R} a$
or $\rho_{\mathcal{S}',\mathrm{lann}(a)}(1) \in a \mathcal{R}$. -/
theorem hasReflexiveRprinLprinInverse_iff_projector_mem (a : R) (S : Submodule Rᵐᵒᵖ R)
    (S' : Submodule R R) :
    List.TFAE
      [HasReflexiveRprinLprinInverse a S S',
       ∃ (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
         (_ : IsCompl S'.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup),
         projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 ∈
           Submodule.span R ({a} : Set R),
       ∃ (_ : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
         (hS' : IsCompl S'.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup),
         projector S'.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS' 1 ∈
           Submodule.span Rᵐᵒᵖ ({a} : Set R)] := by
  tfae_have 1 → 2 := by
    rintro ⟨x, hx⟩; obtain ⟨hs, hS, hS'⟩ := isReflexiveRprinLprinInverse_iff.mp hx
    have hxa := hS ▸ isSemigroupInverse_iff_eqProjector_mulLeft_swap.mp hs
    have hax := hS' ▸ isSemigroupInverse_iff_eqProjector_mulRight_mul.mp hs
    exact ⟨hxa.isCompl, hax.isCompl,
      mulLeft_one_eq_proj hxa ▸ mul_left_mem_span_singleton_left x a⟩
  tfae_have 2 → 1 := fun ⟨hS, hS', hm⟩ ↦
    hasRprinLprin_of_reg hS hS' (isVonNeumannRegularElem_of_projector_one_mem_span_left hS hm)
  tfae_have 1 → 3 := by
    rintro ⟨x, hx⟩; obtain ⟨hs, hS, hS'⟩ := isReflexiveRprinLprinInverse_iff.mp hx
    have hxa := hS ▸ isSemigroupInverse_iff_eqProjector_mulLeft_swap.mp hs
    have hax := hS' ▸ isSemigroupInverse_iff_eqProjector_mulRight_mul.mp hs
    exact ⟨hxa.isCompl, hax.isCompl,
      mulRight_one_eq_proj hax ▸ mul_right_mem_span_singleton_right a x⟩
  tfae_have 3 → 1 := fun ⟨hS, hS', hm⟩ ↦
    hasRprinLprin_of_reg hS hS' (isVonNeumannRegularElem_of_projector_one_mem_span_right hS' hm)
  tfae_finish

/-- Repaired projector-membership existence characterization for `{1,2}`-inverses with prescribed
principal right ideal `x * R = S`: $\rho_{\mathcal{S},\mathrm{rann}(a)}(1) \in \mathcal{R} a$. -/
theorem exists_isSemigroupInverse_span_right_iff_projector_mem (a : R) (S : Submodule Rᵐᵒᵖ R) :
    (∃ x : R, IsSemigroupInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x} : Set R) = S) ↔
      ∃ hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup,
        projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 ∈
          Submodule.span R ({a} : Set R) := by
  refine ⟨fun ⟨x, hs, hS⟩ ↦ ?_, fun ⟨hS, hmem⟩ ↦ ?_⟩
  · have hxa := hS ▸ isSemigroupInverse_iff_eqProjector_mulLeft_swap.mp hs
    exact ⟨hxa.isCompl, mulLeft_one_eq_proj hxa ▸ mul_left_mem_span_singleton_left x a⟩
  · obtain ⟨a1, ha1⟩ := isVonNeumannRegularElem_iff.mp
      (isVonNeumannRegularElem_of_projector_one_mem_span_left hS hmem)
    let p := projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1
    have hxa : p * a1 * a = p := proj_rann_absorb hS ha1
    have ho : IsOuterInverse a (p * a1) := isOuterInverse_iff.mpr
      (by rw [hxa, ← mul_assoc p p a1, (isIdempotentElem_projector_one_rightIdeal hS).eq])
    have hp := eqProj_mulLeft_xa_iff.mp (eqProj_of_mulLeft hS hxa)
    exact ⟨p * a1, isSemigroupInverse_iff_inner_outer.mpr ⟨hp.1, ho⟩,
      ho.ideal_annihilator_eqs.2.1.symm.trans hp.2⟩

/-- Repaired projector-membership existence characterization for `{1,2}`-inverses with prescribed
principal left ideal `R * x = S`: $\rho_{\mathcal{S},\mathrm{lann}(a)}(1) \in a \mathcal{R}$. -/
theorem exists_isSemigroupInverse_span_left_iff_projector_mem (a : R) (S : Submodule R R) :
    (∃ x : R, IsSemigroupInverse a x ∧ Submodule.span R ({x} : Set R) = S) ↔
      ∃ hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup,
        projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS 1 ∈
          Submodule.span Rᵐᵒᵖ ({a} : Set R) := by
  refine ⟨fun ⟨x, hs, hS⟩ ↦ ?_, fun ⟨hS, hmem⟩ ↦ ?_⟩
  · have hax := hS ▸ isSemigroupInverse_iff_eqProjector_mulRight_mul.mp hs
    exact ⟨hax.isCompl, mulRight_one_eq_proj hax ▸ mul_right_mem_span_singleton_right a x⟩
  · obtain ⟨a1, ha1⟩ := isVonNeumannRegularElem_iff.mp
      (isVonNeumannRegularElem_of_projector_one_mem_span_right hS hmem)
    let p' := projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS 1
    have hax : a * (a1 * p') = p' := by rw [← mul_assoc]; exact proj_lann_absorb hS ha1
    have ho : IsOuterInverse a (a1 * p') := isOuterInverse_iff.mpr
      (by rw [mul_assoc (a1 * p') a (a1 * p'), hax, mul_assoc a1 p' p',
        (isIdempotentElem_projector_one_leftIdeal hS).eq])
    have hp := eqProj_mulRight_ax_iff.mp (eqProj_of_mulRight hS hax)
    exact ⟨a1 * p', isSemigroupInverse_iff_inner_outer.mpr ⟨hp.1, ho⟩,
      ho.ideal_annihilator_eqs.2.2.1.symm.trans hp.2⟩

end ReflexiveExpressionTheorems

/-! ### Source-errata counterexamples in `AddMonoid.End (ℤ × ℤ)` -/

section ErrataCounterexamples

private abbrev z2End : Type := AddMonoid.End (ℤ × ℤ)
private lemma z2End_nontrivial : Nontrivial z2End :=
  ⟨⟨1, 0, fun h ↦ (by decide : (1 : ℤ) ≠ 0) (congrArg (fun f : z2End ↦ (f (1, 0)).1) h)⟩⟩
private def z2E11 : z2End :=
  { toFun := fun p ↦ (p.1, 0), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
private def z2E12 : z2End :=
  { toFun := fun p ↦ (p.2, 0), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
private def z2E21 : z2End :=
  { toFun := fun p ↦ (0, p.1), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
private lemma z2E12_z2E21_semigroup : IsSemigroupInverse z2E12 z2E21 := by
  rw [isSemigroupInverse_iff]; constructor <;> (ext p <;> rfl)
private lemma z2E12_z2E21_lann_ne :
    Ring.elemLeftAnnihilator (z2E12 * z2E21) ≠ Ring.elemLeftAnnihilator z2E21 := fun h ↦ by
  have hm : z2E11 ∈ Ring.elemLeftAnnihilator z2E21 := by
    rw [Ring.mem_leftAnnihilator_iff]; ext p <;> rfl
  have h0 : z2E11 * (z2E12 * z2E21) = 0 := Ring.mem_leftAnnihilator_iff.mp (h.symm ▸ hm)
  have h1 : ((z2E11 * (z2E12 * z2E21)) (1, 0)).1 = 0 := congrArg (fun f : z2End ↦ (f (1, 0)).1) h0
  exact (by decide : (1 : ℤ) ≠ 0) h1

/-- Counterexample showing `IsReflexiveLprinLannInverse a S T x` can hold in a nontrivial ring
while `Ring.elemLeftAnnihilator (a * x) ≠ T`. -/
theorem exists_ring_isReflexiveLprinLannInverse_leftAnnihilator_mul_ne :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (a x : R) (S T : Submodule R R),
      IsReflexiveLprinLannInverse a S T x ∧ Ring.elemLeftAnnihilator (a * x) ≠ T :=
  ⟨z2End, inferInstance, z2End_nontrivial, z2E12, z2E21, _, _,
    isReflexiveLprinLannInverse_iff.mpr ⟨z2E12_z2E21_semigroup, rfl, rfl⟩, z2E12_z2E21_lann_ne⟩

/-- Counterexample showing `IsReflexiveRannLannInverse a T T' x` can hold in a nontrivial ring
while `Ring.elemLeftAnnihilator (a * x) ≠ T'`. -/
theorem exists_ring_isReflexiveRannLannInverse_leftAnnihilator_mul_ne :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (a x : R)
      (T : Submodule Rᵐᵒᵖ R) (T' : Submodule R R),
      IsReflexiveRannLannInverse a T T' x ∧ Ring.elemLeftAnnihilator (a * x) ≠ T' :=
  ⟨z2End, inferInstance, z2End_nontrivial, z2E12, z2E21, _, _,
    isReflexiveRannLannInverse_iff.mpr ⟨z2E12_z2E21_semigroup, rfl, rfl⟩, z2E12_z2E21_lann_ne⟩

/-- Counterexample showing `IsSemigroupInverse a x` and `Ring.elemLeftAnnihilator x = T` can hold
in a nontrivial ring while `Ring.elemLeftAnnihilator (a * x) ≠ T`. -/
theorem exists_ring_isSemigroupInverse_leftAnnihilator_mul_ne :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (a x : R) (T : Submodule R R),
      IsSemigroupInverse a x ∧ Ring.elemLeftAnnihilator x = T ∧
        Ring.elemLeftAnnihilator (a * x) ≠ T :=
  ⟨z2End, inferInstance, z2End_nontrivial, z2E12, z2E21, _, z2E12_z2E21_semigroup, rfl,
    z2E12_z2E21_lann_ne⟩

/-- Counterexample showing `IsReflexiveRprinLprinInverse a S S' x` can hold in a nontrivial ring
while $\rho_{\mathcal{S},\mathrm{rann}(a)}(1) \notin a\mathcal{R}$ and
$\rho_{\mathcal{S}',\mathrm{lann}(a)}(1) \notin \mathcal{R}a$. -/
theorem exists_ring_isReflexiveRprinLprinInverse_projector_not_mem_swapped :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (a x : R)
      (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R)
      (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
      (hS' : IsCompl S'.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup),
      IsReflexiveRprinLprinInverse a S S' x ∧
        projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 ∉
          Submodule.span Rᵐᵒᵖ ({a} : Set R) ∧
        projector S'.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS' 1 ∉
          Submodule.span R ({a} : Set R) := by
  have hxa := isSemigroupInverse_iff_eqProjector_mulLeft_swap.mp z2E12_z2E21_semigroup
  have hax := isSemigroupInverse_iff_eqProjector_mulRight_mul.mp z2E12_z2E21_semigroup
  refine ⟨z2End, inferInstance, z2End_nontrivial, z2E12, z2E21, _, _, hxa.isCompl, hax.isCompl,
    isReflexiveRprinLprinInverse_iff.mpr ⟨z2E12_z2E21_semigroup, rfl, rfl⟩, ?_, ?_⟩
  · rw [← mulLeft_one_eq_proj hxa, mem_span_singleton_right_iff]; rintro ⟨r, hr⟩
    exact (by decide : (0 : ℤ) ≠ 1) (congrArg (fun f : z2End ↦ (f (0, 1)).2) hr)
  · rw [← mulRight_one_eq_proj hax, mem_span_singleton_left_iff]; rintro ⟨r, hr⟩
    have h0 : (r * z2E12) (1, 0) = 0 := by change r (0, 0) = 0; exact map_zero r
    have h1 := congrArg (fun f : z2End ↦ (f (1, 0)).1) hr
    rw [h0] at h1; exact (by decide : (0 : ℤ) ≠ 1) h1

end ErrataCounterexamples

/-! ### Non-uniqueness of one-sided prescribed `{1,2}`-inverses -/

section NonUniqueness

variable {R : Type*} [Ring R] [StarRing R]

private lemma moorePenroseInverse_ideal_annihilator_eqs {a : R}
    (ha : StarRing.IsMoorePenroseInvertible a) :
    IsSemigroupInverse a (StarRing.moorePenroseInverse a) ∧
      Submodule.span Rᵐᵒᵖ ({StarRing.moorePenroseInverse a} : Set R) =
        Submodule.span Rᵐᵒᵖ ({star a} : Set R) ∧
      Submodule.span R ({StarRing.moorePenroseInverse a} : Set R) =
        Submodule.span R ({star a} : Set R) ∧
      Ring.elemRightAnnihilator (StarRing.moorePenroseInverse a) =
        Ring.elemRightAnnihilator (star a) ∧
      Ring.elemLeftAnnihilator (StarRing.moorePenroseInverse a) =
        Ring.elemLeftAnnihilator (star a) := by
  let y := StarRing.moorePenroseInverse a
  obtain ⟨h1, h2, h3, h4⟩ :=
    StarRing.isMoorePenroseInverse_iff.mp ha.isMoorePenroseInverse_moorePenroseInverse
  have hr : Submodule.span Rᵐᵒᵖ ({y} : Set R) = Submodule.span Rᵐᵒᵖ ({star a} : Set R) :=
    le_antisymm
      (span_singleton_right_le_iff.mpr ⟨star y * y, by rw [← mul_assoc, ← star_mul, h4, h2]⟩)
      (span_singleton_right_le_iff.mpr
        ⟨a * star a, by rw [← mul_assoc, ← h4, ← star_mul, ← mul_assoc, h1]⟩)
  have hl : Submodule.span R ({y} : Set R) = Submodule.span R ({star a} : Set R) :=
    le_antisymm
      (span_singleton_left_le_iff.mpr
        ⟨y * star y, by rw [mul_assoc, ← star_mul, h3, ← mul_assoc, h2]⟩)
      (span_singleton_left_le_iff.mpr ⟨star a * a, by rw [mul_assoc, ← h3, ← star_mul, h1]⟩)
  exact ⟨isSemigroupInverse_iff.mpr ⟨h1, h2⟩, hr, hl,
    rightAnnihilator_eq_of_span_left_eq hl, leftAnnihilator_eq_of_span_right_eq hr⟩

/-- When $a$ is group, Moore–Penrose, core, and dual-core invertible in a `StarRing`, all four
generalized inverses $a^{\#}, a^{\dag}, a^{\mathrm{core}}, a_{\mathrm{core}}$ are `{1,2}`-inverses
of $a$ sharing the pairwise right/left principal-ideal and annihilator equalities with $a$ and
$a^{\ast}$. -/
theorem drazin_mp_core_dualCore_isSemigroupInverse_and_ideal_eqs {a : R}
    (hgrp : IsGroupInvertible a) (hmp : StarRing.IsMoorePenroseInvertible a)
    (hcore : StarRing.IsCoreInvertible a) (hdcore : StarRing.IsDualCoreInvertible a) :
    IsSemigroupInverse a (drazinInverse a) ∧
      IsSemigroupInverse a (StarRing.moorePenroseInverse a) ∧
      IsSemigroupInverse a (StarRing.coreInverse a) ∧
      IsSemigroupInverse a (StarRing.dualCoreInverse a) ∧
      (Submodule.span Rᵐᵒᵖ ({drazinInverse a} : Set R) = Submodule.span Rᵐᵒᵖ ({a} : Set R) ∧
        Submodule.span Rᵐᵒᵖ ({StarRing.coreInverse a} : Set R) =
          Submodule.span Rᵐᵒᵖ ({a} : Set R)) ∧
      (Submodule.span Rᵐᵒᵖ ({StarRing.moorePenroseInverse a} : Set R) =
          Submodule.span Rᵐᵒᵖ ({star a} : Set R) ∧
        Submodule.span Rᵐᵒᵖ ({StarRing.dualCoreInverse a} : Set R) =
          Submodule.span Rᵐᵒᵖ ({star a} : Set R)) ∧
      (Ring.elemRightAnnihilator (drazinInverse a) = Ring.elemRightAnnihilator a ∧
        Ring.elemRightAnnihilator (StarRing.dualCoreInverse a) = Ring.elemRightAnnihilator a) ∧
      (Ring.elemRightAnnihilator (StarRing.moorePenroseInverse a) =
          Ring.elemRightAnnihilator (star a) ∧
        Ring.elemRightAnnihilator (StarRing.coreInverse a) =
          Ring.elemRightAnnihilator (star a)) ∧
      (Submodule.span R ({drazinInverse a} : Set R) = Submodule.span R ({a} : Set R) ∧
        Submodule.span R ({StarRing.dualCoreInverse a} : Set R) =
          Submodule.span R ({a} : Set R)) ∧
      (Submodule.span R ({StarRing.moorePenroseInverse a} : Set R) =
          Submodule.span R ({star a} : Set R) ∧
        Submodule.span R ({StarRing.coreInverse a} : Set R) =
          Submodule.span R ({star a} : Set R)) ∧
      (Ring.elemLeftAnnihilator (drazinInverse a) = Ring.elemLeftAnnihilator a ∧
        Ring.elemLeftAnnihilator (StarRing.coreInverse a) = Ring.elemLeftAnnihilator a) ∧
      (Ring.elemLeftAnnihilator (StarRing.moorePenroseInverse a) =
          Ring.elemLeftAnnihilator (star a) ∧
        Ring.elemLeftAnnihilator (StarRing.dualCoreInverse a) =
          Ring.elemLeftAnnihilator (star a)) := by
  obtain ⟨d, hd⟩ := isGroupInvertible_iff.mp hgrp
  have hd_eq : IsDrazinInverseOf a (drazinInverse a) 1 := hd.eq_drazinInverse ▸ hd
  have hd_semi : IsSemigroupInverse a (drazinInverse a) := by
    have hp := hd_eq.pow_succ_mul_eq_pow (le_rfl : 1 ≤ 1)
    rw [pow_succ, pow_one, mul_assoc, hd_eq.commute.eq, ← mul_assoc] at hp
    exact isSemigroupInverse_iff.mpr ⟨hp, hd_eq.mul_self⟩
  have hd_id := isDrazinInverseOf_ideal_annihilator_eqs hd_eq (le_rfl : 1 ≤ 1)
  rw [pow_one] at hd_id
  obtain ⟨hmp_s, hmp_r, hmp_l, hmp_rann, hmp_lann⟩ := moorePenroseInverse_ideal_annihilator_eqs hmp
  have hc := hcore.isCoreInverseOf_coreInverse
  obtain ⟨hc1, hc2, _, _, _⟩ := StarRing.isCoreInverseOf_iff.mp hc
  obtain ⟨_, hc_r, hc_l⟩ := StarRing.isCoreInverseOf_iff_span.mp hc
  have hdc := hdcore.isDualCoreInverseOf_dualCoreInverse
  obtain ⟨hdc1, hdc2, _, _, _⟩ := StarRing.isDualCoreInverseOf_iff.mp hdc
  obtain ⟨_, hdc_r, hdc_l⟩ := StarRing.isDualCoreInverseOf_iff_span.mp hdc
  exact ⟨hd_semi, hmp_s, isSemigroupInverse_iff.mpr ⟨hc1, hc2⟩,
    isSemigroupInverse_iff.mpr ⟨hdc1, hdc2⟩,
    ⟨hd_id.2.2.1, hc_r⟩, ⟨hmp_r, hdc_r⟩,
    ⟨hd_id.2.2.2.2.2.1, rightAnnihilator_eq_of_span_left_eq hdc_l⟩,
    ⟨hmp_rann, rightAnnihilator_eq_of_span_left_eq hc_l⟩,
    ⟨hd_id.2.2.2.2.2.2.2.2.1, hdc_l⟩, ⟨hmp_l, hc_l⟩,
    ⟨hd_id.2.2.2.2.2.2.2.2.2.2.2, leftAnnihilator_eq_of_span_right_eq hc_r⟩,
    ⟨hmp_lann, leftAnnihilator_eq_of_span_right_eq hdc_r⟩⟩

/-- Concrete non-uniqueness on `exampleMatA` for all four one-sided prescribed `{1,2}`-inverse
characterizations: distinct `{1,2}`-inverses of `exampleMatA` share the same right principal
ideal, right annihilator, left principal ideal, and left annihilator. -/
theorem exampleMatA_semigroupInverse_prescribed_nonunique :
    (IsSemigroupInverse exampleMatA exampleMatDrazin ∧
      IsSemigroupInverse exampleMatA exampleMatCore ∧
      Submodule.span (Matrix (Fin 2) (Fin 2) ℝ)ᵐᵒᵖ ({exampleMatDrazin} : Set _) =
        Submodule.span (Matrix (Fin 2) (Fin 2) ℝ)ᵐᵒᵖ ({exampleMatCore} : Set _) ∧
      exampleMatDrazin ≠ exampleMatCore) ∧
    (IsSemigroupInverse exampleMatA exampleMatDrazin ∧
      IsSemigroupInverse exampleMatA exampleMatDualCore ∧
      Ring.elemRightAnnihilator exampleMatDrazin =
        Ring.elemRightAnnihilator exampleMatDualCore ∧
      exampleMatDrazin ≠ exampleMatDualCore) ∧
    (IsSemigroupInverse exampleMatA exampleMatDrazin ∧
      IsSemigroupInverse exampleMatA exampleMatDualCore ∧
      Submodule.span (Matrix (Fin 2) (Fin 2) ℝ) ({exampleMatDrazin} : Set _) =
        Submodule.span (Matrix (Fin 2) (Fin 2) ℝ) ({exampleMatDualCore} : Set _) ∧
      exampleMatDrazin ≠ exampleMatDualCore) ∧
    (IsSemigroupInverse exampleMatA exampleMatMP ∧
      IsSemigroupInverse exampleMatA exampleMatDualCore ∧
      Ring.elemLeftAnnihilator exampleMatMP =
        Ring.elemLeftAnnihilator exampleMatDualCore ∧
      exampleMatMP ≠ exampleMatDualCore) := by
  have hall := drazin_mp_core_dualCore_isSemigroupInverse_and_ideal_eqs
    (isGroupInvertible_iff.mpr ⟨_, isDrazinInverseOf_exampleMatA⟩)
    isMoorePenroseInverse_exampleMatA.isMoorePenroseInvertible
    isCoreInverseOf_exampleMatA.isCoreInvertible
    isDualCoreInverseOf_exampleMatA.isDualCoreInvertible
  rw [← isDrazinInverseOf_exampleMatA.eq_drazinInverse,
    ← isMoorePenroseInverse_exampleMatA.eq_moorePenroseInverse,
    ← isCoreInverseOf_exampleMatA.eq_coreInverse,
    ← isDualCoreInverseOf_exampleMatA.eq_dualCoreInverse] at hall
  obtain ⟨hd_s, hmp_s, hc_s, hdc_s, ⟨hr1, hr2⟩, _, ⟨hra1, hra2⟩, _, ⟨hl1, hl2⟩, _, _,
    ⟨hla1, hla2⟩⟩ := hall
  have hne_dc : exampleMatDrazin ≠ exampleMatCore := fun h ↦ by
    have h01 := congrArg (fun M ↦ M 0 1) h
    norm_num [exampleMatDrazin_def, exampleMatCore_def] at h01
  have hne_ddc : exampleMatDrazin ≠ exampleMatDualCore := fun h ↦ by
    have h00 := congrArg (fun M ↦ M 0 0) h
    norm_num [exampleMatDrazin_def, exampleMatDualCore_def] at h00
  have hne_mpdc : exampleMatMP ≠ exampleMatDualCore := fun h ↦ by
    have h01 := congrArg (fun M ↦ M 0 1) h
    norm_num [exampleMatMP_def, exampleMatDualCore_def] at h01
  exact ⟨⟨hd_s, hc_s, hr1.trans hr2.symm, hne_dc⟩,
    ⟨hd_s, hdc_s, hra1.trans hra2.symm, hne_ddc⟩,
    ⟨hd_s, hdc_s, hl1.trans hl2.symm, hne_ddc⟩,
    ⟨hmp_s, hdc_s, hla1.trans hla2.symm, hne_mpdc⟩⟩

end NonUniqueness

end Papers.arxiv_2304_06149
