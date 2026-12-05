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
public import Mathlib.LinearAlgebra.Projection

import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range

/-!
# Direct Sums and Oblique / Orthogonal Projectors in Rings

This module formalizes Section 2.3 of Morillas (*Generalized inverses, ideals, and projectors in
rings*, `arXiv:2304.06149v4`):

- **Internal direct sums (`IsCompl` on `AddSubgroup R`)** and bridges with one-sided ideals
  (`isCompl_rightIdeal_toAddSubgroup_iff`, `isCompl_leftIdeal_toAddSubgroup_iff`).
- **Oblique and orthogonal projectors**: `projector S T hST : R →+ R`
  ($\rho_{\mathcal{S},\mathcal{T}}$) defined via `Submodule.projection` on
  `AddSubgroup.toIntSubmodule`, together with `EqProjector`, `IsProjector`,
  `IsRightOrthoProjector`, and `IsLeftOrthoProjector`.
- **Characterizations**: range/kernel and complementation properties (`projector_add_symm`,
  `projector_range`, `projector_ker`, `eq_projector_of_eqOn_range`,
  `isProjector_iff_comp_self`), right/left ideal invariance
  (`isCompl_rightIdeal_iff_projector_mul`, `isCompl_leftIdeal_iff_projector_mul`), ideal inclusion
  characterizations (`rightIdeal_projector_one_mul_eq_iff`,
  `leftIdeal_mul_projector_one_eq_iff`), and the link with left/right multiplication maps of
  idempotents (`mulLeft_and_mulRight_eqProjector_of_isIdempotentElem`,
  `mulLeft_eq_projector_of_rightIdeal`, `mulRight_eq_projector_of_leftIdeal`,
  `isIdempotentElem_and_mulLeft_eq_projector_of_rightIdeal`,
  `isIdempotentElem_and_mulRight_eq_projector_of_leftIdeal`).

## Main declarations

- `projector`, `EqProjector`, `IsProjector`, `IsRightOrthoProjector`, `IsLeftOrthoProjector`.
- `projector_add_symm`, `projector_range`, `projector_ker`, `projector_apply_eq_self_iff`.
- `eq_projector_of_eqOn_range`, `isProjector_iff_comp_self`, `EqProjector.of_comp_self`.
- `isCompl_rightIdeal_iff_projector_mul`, `isCompl_leftIdeal_iff_projector_mul`,
  `projector_mul_rightIdeal`, `projector_mul_leftIdeal`.
- `rightIdeal_projector_one_mul_eq_iff`, `leftIdeal_mul_projector_one_eq_iff`.
- `mulLeft_and_mulRight_eqProjector_of_isIdempotentElem`,
  `mulLeft_eq_projector_of_isIdempotentElem`, `mulRight_eq_projector_of_isIdempotentElem`,
  `mulLeft_eq_projector_of_rightIdeal`, `mulRight_eq_projector_of_leftIdeal`,
  `isIdempotentElem_of_eq_projector_one_rightIdeal`,
  `isIdempotentElem_of_eq_projector_one_leftIdeal`,
  `isIdempotentElem_and_mulLeft_eq_projector_of_rightIdeal`,
  `isIdempotentElem_and_mulRight_eq_projector_of_leftIdeal`,
  `eqProjector_iff_comp_self_range_ker`, `eqProjector_mulLeft_iff`, `eqProjector_mulRight_iff`.

## Source correspondence

- `main.tex` (`arXiv:2304.06149v4`, Section 2.3, `main.tex:533–712`):
  - Internal direct sum (`main.tex:545–555`): `isCompl_addSubgroup_iff`,
    `isCompl_rightIdeal_toAddSubgroup_iff`, `isCompl_leftIdeal_toAddSubgroup_iff`.
  -  (`558–570`): `projector`, `EqProjector`, `IsProjector`,
    `IsRightOrthoProjector`, `IsLeftOrthoProjector`.
  -  (`574–584`): `projector_add_symm`, `projector_range`, `projector_ker`,
    `projector_apply_eq_self_iff`.
  -  (`587–593`): `eq_projector_of_eqOn_range`.
  -  (`596–601`): `isProjector_iff_comp_self`,
    `EqProjector.of_comp_self`.
  -  (`633–646`): `isCompl_rightIdeal_iff_projector_mul`,
    `isCompl_leftIdeal_iff_projector_mul`.
  -  (`673–683`): `rightIdeal_projector_one_mul_eq_iff`,
    `leftIdeal_mul_projector_one_eq_iff`.
  -  (`704–712`):
    `mulLeft_and_mulRight_eqProjector_of_isIdempotentElem`,
    `mulLeft_eq_projector_of_isIdempotentElem`, `mulRight_eq_projector_of_isIdempotentElem`,
    `mulLeft_eq_projector_of_rightIdeal`, `mulRight_eq_projector_of_leftIdeal`,
    `isIdempotentElem_of_eq_projector_one_rightIdeal`,
    `isIdempotentElem_of_eq_projector_one_leftIdeal`,
    `isIdempotentElem_and_mulLeft_eq_projector_of_rightIdeal`,
    `isIdempotentElem_and_mulRight_eq_projector_of_leftIdeal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_06149

section ProjectorsSection

variable {R : Type*} [Ring R]

/-- Internal direct sum characterization of `IsCompl S T` on additive subgroups of `R`:
`R = S + T` and `S ∩ T = {0}`. -/
theorem isCompl_addSubgroup_iff {S T : AddSubgroup R} :
    IsCompl S T ↔
      (∀ r : R, ∃ s ∈ S, ∃ t ∈ T, s + t = r) ∧ ((S : Set R) ∩ T = {0}) := by
  refine ⟨fun ⟨hd, hc⟩ ↦ ⟨fun r ↦ ?_, ?_⟩, fun ⟨hsum, hinter⟩ ↦ ⟨?_, ?_⟩⟩
  · exact AddSubgroup.mem_sup.mp
      ((codisjoint_iff.mp hc).symm ▸ (AddSubgroup.mem_top r : r ∈ (⊤ : AddSubgroup R)))
  · ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    exact ⟨fun ⟨hxS, hxT⟩ ↦ AddSubgroup.disjoint_def.mp hd hxS hxT,
      fun h ↦ h ▸ ⟨S.zero_mem, T.zero_mem⟩⟩
  · rw [AddSubgroup.disjoint_def]
    intro x hxS hxT
    have hx : x ∈ (S : Set R) ∩ T := ⟨hxS, hxT⟩
    rw [hinter, Set.mem_singleton_iff] at hx
    exact hx
  · rw [codisjoint_iff_le_sup]
    intro r _
    exact AddSubgroup.mem_sup.mpr (hsum r)

/-- Right-ideal `IsCompl` agrees with `IsCompl` on underlying `AddSubgroup R`. -/
theorem isCompl_rightIdeal_toAddSubgroup_iff {S T : Submodule Rᵐᵒᵖ R} :
    IsCompl S T ↔ IsCompl S.toAddSubgroup T.toAddSubgroup := by
  refine ⟨fun ⟨hd, hc⟩ ↦ ⟨?_, ?_⟩, fun ⟨hd, hc⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [AddSubgroup.disjoint_def]
    intro x hxS hxT
    exact Submodule.disjoint_def.mp hd x hxS hxT
  · rw [codisjoint_iff_le_sup]
    intro x _
    obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp
      ((codisjoint_iff.mp hc).symm ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule Rᵐᵒᵖ R)))
    exact AddSubgroup.mem_sup.mpr ⟨s, hs, t, ht, hst⟩
  · rw [Submodule.disjoint_def]
    intro x hxS hxT
    exact AddSubgroup.disjoint_def.mp hd hxS hxT
  · rw [codisjoint_iff_le_sup]
    intro x _
    obtain ⟨s, hs, t, ht, hst⟩ := AddSubgroup.mem_sup.mp
      ((codisjoint_iff.mp hc).symm ▸ (AddSubgroup.mem_top x : x ∈ (⊤ : AddSubgroup R)))
    exact Submodule.mem_sup.mpr ⟨s, hs, t, ht, hst⟩

/-- Left-ideal `IsCompl` agrees with `IsCompl` on underlying `AddSubgroup R`. -/
theorem isCompl_leftIdeal_toAddSubgroup_iff {S T : Submodule R R} :
    IsCompl S T ↔ IsCompl S.toAddSubgroup T.toAddSubgroup := by
  refine ⟨fun ⟨hd, hc⟩ ↦ ⟨?_, ?_⟩, fun ⟨hd, hc⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [AddSubgroup.disjoint_def]
    intro x hxS hxT
    exact Submodule.disjoint_def.mp hd x hxS hxT
  · rw [codisjoint_iff_le_sup]
    intro x _
    obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp
      ((codisjoint_iff.mp hc).symm ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule R R)))
    exact AddSubgroup.mem_sup.mpr ⟨s, hs, t, ht, hst⟩
  · rw [Submodule.disjoint_def]
    intro x hxS hxT
    exact AddSubgroup.disjoint_def.mp hd hxS hxT
  · rw [codisjoint_iff_le_sup]
    intro x _
    obtain ⟨s, hs, t, ht, hst⟩ := AddSubgroup.mem_sup.mp
      ((codisjoint_iff.mp hc).symm ▸ (AddSubgroup.mem_top x : x ∈ (⊤ : AddSubgroup R)))
    exact Submodule.mem_sup.mpr ⟨s, hs, t, ht, hst⟩

/-- Section 2.3 (`D projector`): oblique projector $\rho_{\mathcal{S},\mathcal{T}} : R \to+ R$
onto `S` along `T` for complementary additive subgroups `IsCompl S T`. -/
noncomputable def projector (S T : AddSubgroup R) (hST : IsCompl S T) : R →+ R :=
  (S.toIntSubmodule.projection T.toIntSubmodule
    (AddSubgroup.toIntSubmodule.isCompl_iff.mp hST)).toAddMonoidHom

/-- Definitional unfolding of `projector`. -/
theorem projector_def (S T : AddSubgroup R) (hST : IsCompl S T) :
    projector S T hST =
      (S.toIntSubmodule.projection T.toIntSubmodule
        (AddSubgroup.toIntSubmodule.isCompl_iff.mp hST)).toAddMonoidHom := (rfl)

@[simp]
theorem projector_apply_mem {S T : AddSubgroup R} (hST : IsCompl S T) (r : R) :
    projector S T hST r ∈ S :=
  Submodule.projection_apply_mem (AddSubgroup.toIntSubmodule.isCompl_iff.mp hST) r

@[simp]
theorem projector_apply_of_mem_left {S T : AddSubgroup R} (hST : IsCompl S T) {s : R}
    (hs : s ∈ S) : projector S T hST s = s :=
  Submodule.projection_apply_of_mem_left (AddSubgroup.toIntSubmodule.isCompl_iff.mp hST) hs

@[simp]
theorem projector_apply_of_mem_right {S T : AddSubgroup R} (hST : IsCompl S T) {t : R}
    (ht : t ∈ T) : projector S T hST t = 0 :=
  Submodule.projection_apply_of_mem_right (AddSubgroup.toIntSubmodule.isCompl_iff.mp hST) ht

@[simp]
theorem projector_apply_eq_zero_iff {S T : AddSubgroup R} (hST : IsCompl S T) {r : R} :
    projector S T hST r = 0 ↔ r ∈ T :=
  Submodule.projection_apply_eq_zero_iff (AddSubgroup.toIntSubmodule.isCompl_iff.mp hST)

@[simp]
theorem projector_apply_add {S T : AddSubgroup R} (hST : IsCompl S T) {s t : R}
    (hs : s ∈ S) (ht : t ∈ T) : projector S T hST (s + t) = s := by
  rw [map_add, projector_apply_of_mem_left hST hs, projector_apply_of_mem_right hST ht, add_zero]

/-- Section 2.3 (`L proy im ker`(1)):
$\rho_{\mathcal{S},\mathcal{T}} + \rho_{\mathcal{T},\mathcal{S}} = \mathrm{id}_{\mathcal{R}}$. -/
theorem projector_add_symm {S T : AddSubgroup R} (hST : IsCompl S T) :
    projector S T hST + projector T S hST.symm = AddMonoidHom.id R := by
  ext r
  simpa only [AddMonoidHom.add_apply, AddMonoidHom.id_apply, projector_def,
    LinearMap.toAddMonoidHom_coe] using
    Submodule.projection_add_projection_eq_self (AddSubgroup.toIntSubmodule.isCompl_iff.mp hST) r

/-- Pointwise sum identity for `projector S T hST` and `projector T S hST.symm`. -/
@[simp]
theorem projector_apply_add_symm {S T : AddSubgroup R} (hST : IsCompl S T) (r : R) :
    projector S T hST r + projector T S hST.symm r = r := by
  simpa only [AddMonoidHom.add_apply, AddMonoidHom.id_apply] using
    DFunLike.congr_fun (projector_add_symm hST) r

/-- Section 2.3 (`L proy im ker`(2), range):
$\mathrm{im}(\rho_{\mathcal{S},\mathcal{T}}) = \mathcal{S}$. -/
@[simp]
theorem projector_range {S T : AddSubgroup R} (hST : IsCompl S T) :
    (projector S T hST).range = S := by
  ext r
  rw [AddMonoidHom.mem_range]
  refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ projector_apply_mem hST y,
    fun hr ↦ ⟨r, projector_apply_of_mem_left hST hr⟩⟩

/-- Section 2.3 (`L proy im ker`(2), ker):
$\ker(\rho_{\mathcal{S},\mathcal{T}}) = \mathcal{T}$. -/
@[simp]
theorem projector_ker {S T : AddSubgroup R} (hST : IsCompl S T) :
    (projector S T hST).ker = T := by
  ext r
  rw [AddMonoidHom.mem_ker, projector_apply_eq_zero_iff]

/-- Section 2.3 (`L proy im ker`(3)):
$r \in \mathrm{im}(\rho_{\mathcal{S},\mathcal{T}}) \iff \rho_{\mathcal{S},\mathcal{T}}(r) = r$. -/
@[simp]
theorem projector_apply_eq_self_iff {S T : AddSubgroup R} (hST : IsCompl S T) {r : R} :
    projector S T hST r = r ↔ r ∈ S :=
  Submodule.projection_eq_self_iff (AddSubgroup.toIntSubmodule.isCompl_iff.mp hST) r

/-- Idempotence of `projector S T hST` under `AddMonoidHom.comp`. -/
@[simp]
theorem projector_comp_self {S T : AddSubgroup R} (hST : IsCompl S T) :
    (projector S T hST).comp (projector S T hST) = projector S T hST := by
  ext r
  exact projector_apply_of_mem_left hST (projector_apply_mem hST r)

/-- Predicate asserting `R = S ⊕ T` together with `φ = projector S T hST`, matching the paper's
convention (`main.tex:699–701`) that writing $\rho_{\mathcal{S},\mathcal{T}}$ asserts
$\mathcal{R} = \mathcal{S} \oplus \mathcal{T}$. -/
def EqProjector (φ : R →+ R) (S T : AddSubgroup R) : Prop :=
  ∃ hST : IsCompl S T, φ = projector S T hST

/-- Definitional unfolding of `EqProjector`. -/
theorem eqProjector_def (φ : R →+ R) (S T : AddSubgroup R) :
    EqProjector φ S T = ∃ hST : IsCompl S T, φ = projector S T hST := (rfl)

/-- Unfolding equivalence for `EqProjector`. -/
theorem eqProjector_iff {φ : R →+ R} {S T : AddSubgroup R} :
    EqProjector φ S T ↔ ∃ hST : IsCompl S T, φ = projector S T hST := Iff.rfl

/-- Given a proof `hST : IsCompl S T`, `EqProjector φ S T ↔ φ = projector S T hST`. -/
theorem eqProjector_iff_eq {φ : R →+ R} {S T : AddSubgroup R} (hST : IsCompl S T) :
    EqProjector φ S T ↔ φ = projector S T hST :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hST, h⟩⟩

/-- When `EqProjector φ S T` holds, `IsCompl S T` holds. -/
lemma EqProjector.isCompl {φ : R →+ R} {S T : AddSubgroup R} (h : EqProjector φ S T) :
    IsCompl S T :=
  (eqProjector_iff.mp h).1

/-- Rewrite `φ = projector S T hST` from `EqProjector φ S T` and any `hST : IsCompl S T`. -/
theorem EqProjector.eq {φ : R →+ R} {S T : AddSubgroup R} (h : EqProjector φ S T)
    (hST : IsCompl S T) : φ = projector S T hST :=
  (eqProjector_iff_eq hST).mp h

/-- Range of an `EqProjector φ S T` equals `S`. -/
theorem EqProjector.range_eq {φ : R →+ R} {S T : AddSubgroup R} (h : EqProjector φ S T) :
    φ.range = S := by
  obtain ⟨hST, rfl⟩ := eqProjector_iff.mp h
  exact projector_range hST

/-- Kernel of an `EqProjector φ S T` equals `T`. -/
theorem EqProjector.ker_eq {φ : R →+ R} {S T : AddSubgroup R} (h : EqProjector φ S T) :
    φ.ker = T := by
  obtain ⟨hST, rfl⟩ := eqProjector_iff.mp h
  exact projector_ker hST

/-- Uniqueness of range and kernel for `EqProjector`. -/
theorem EqProjector.eq_range_ker {φ : R →+ R} {S₁ T₁ S₂ T₂ : AddSubgroup R}
    (h₁ : EqProjector φ S₁ T₁) (h₂ : EqProjector φ S₂ T₂) : S₁ = S₂ ∧ T₁ = T₂ :=
  ⟨h₁.range_eq.symm.trans h₂.range_eq, h₁.ker_eq.symm.trans h₂.ker_eq⟩

/-- Every `EqProjector φ S T` is idempotent (`φ.comp φ = φ`). -/
theorem EqProjector.comp_self {φ : R →+ R} {S T : AddSubgroup R} (h : EqProjector φ S T) :
    φ.comp φ = φ := by
  obtain ⟨hST, rfl⟩ := eqProjector_iff.mp h
  exact projector_comp_self hST

/-- Values of `EqProjector φ S T` belong to `S`. -/
theorem EqProjector.apply_mem {φ : R →+ R} {S T : AddSubgroup R} (h : EqProjector φ S T)
    (r : R) : φ r ∈ S := by
  obtain ⟨hST, rfl⟩ := eqProjector_iff.mp h
  exact projector_apply_mem hST r

/-- `EqProjector φ S T` fixes elements of `S`. -/
theorem EqProjector.apply_of_mem_left {φ : R →+ R} {S T : AddSubgroup R}
    (h : EqProjector φ S T) {s : R} (hs : s ∈ S) : φ s = s := by
  obtain ⟨hST, rfl⟩ := eqProjector_iff.mp h
  exact projector_apply_of_mem_left hST hs

/-- `EqProjector φ S T` annihilates elements of `T`. -/
theorem EqProjector.apply_of_mem_right {φ : R →+ R} {S T : AddSubgroup R}
    (h : EqProjector φ S T) {t : R} (ht : t ∈ T) : φ t = 0 := by
  obtain ⟨hST, rfl⟩ := eqProjector_iff.mp h
  exact projector_apply_of_mem_right hST ht

/-- Membership characterization for `EqProjector φ S T` fixing `r`. -/
theorem EqProjector.apply_eq_self_iff {φ : R →+ R} {S T : AddSubgroup R}
    (h : EqProjector φ S T) {r : R} : φ r = r ↔ r ∈ S := by
  obtain ⟨hST, rfl⟩ := eqProjector_iff.mp h
  exact projector_apply_eq_self_iff hST

/-- Membership characterization for `EqProjector φ S T` vanishing at `r`. -/
theorem EqProjector.apply_eq_zero_iff {φ : R →+ R} {S T : AddSubgroup R}
    (h : EqProjector φ S T) {r : R} : φ r = 0 ↔ r ∈ T := by
  obtain ⟨hST, rfl⟩ := eqProjector_iff.mp h
  exact projector_apply_eq_zero_iff hST

/-- An endomorphism `φ : R →+ R` is an (oblique) projector if `EqProjector φ S T` holds for some
subgroups `S, T`. -/
def IsProjector (φ : R →+ R) : Prop :=
  ∃ S T : AddSubgroup R, EqProjector φ S T

/-- Definitional unfolding of `IsProjector`. -/
theorem isProjector_def (φ : R →+ R) :
    IsProjector φ = ∃ S T : AddSubgroup R, EqProjector φ S T := (rfl)

@[simp, grind =]
theorem isProjector_iff {φ : R →+ R} :
    IsProjector φ ↔ ∃ S T : AddSubgroup R, EqProjector φ S T := Iff.rfl

/-- Right orthogonal projector predicate (`D projector`): $\rho_{\mathcal{S},\mathcal{T}}$ with
$\mathcal{S} \perp_r \mathcal{T}$. -/
def IsRightOrthoProjector [Star R] (φ : R →+ R) (S T : AddSubgroup R) : Prop :=
  SetRightOrtho (S : Set R) T ∧ EqProjector φ S T

/-- Definitional unfolding of `IsRightOrthoProjector`. -/
theorem isRightOrthoProjector_def [Star R] (φ : R →+ R) (S T : AddSubgroup R) :
    IsRightOrthoProjector φ S T = (SetRightOrtho (S : Set R) T ∧ EqProjector φ S T) := (rfl)

@[simp, grind =]
theorem isRightOrthoProjector_iff [Star R] {φ : R →+ R} {S T : AddSubgroup R} :
    IsRightOrthoProjector φ S T ↔ SetRightOrtho (S : Set R) T ∧ EqProjector φ S T := Iff.rfl

/-- Left orthogonal projector predicate (`D projector`): $\rho_{\mathcal{S},\mathcal{T}}$ with
$\mathcal{S} \perp_l \mathcal{T}$. -/
def IsLeftOrthoProjector [Star R] (φ : R →+ R) (S T : AddSubgroup R) : Prop :=
  SetLeftOrtho (S : Set R) T ∧ EqProjector φ S T

/-- Definitional unfolding of `IsLeftOrthoProjector`. -/
theorem isLeftOrthoProjector_def [Star R] (φ : R →+ R) (S T : AddSubgroup R) :
    IsLeftOrthoProjector φ S T = (SetLeftOrtho (S : Set R) T ∧ EqProjector φ S T) := (rfl)

@[simp, grind =]
theorem isLeftOrthoProjector_iff [Star R] {φ : R →+ R} {S T : AddSubgroup R} :
    IsLeftOrthoProjector φ S T ↔ SetLeftOrtho (S : Set R) T ∧ EqProjector φ S T := Iff.rfl

/-- Section 2.3 (`L oblique projector sii direct sum`): if
$\mathcal{R} = \mathrm{im}(\varphi) \oplus \ker(\varphi)$ and $\varphi$ fixes
$\mathrm{im}(\varphi)$, then $\varphi = \rho_{\mathrm{im}(\varphi),\ker(\varphi)}$. -/
theorem eq_projector_of_eqOn_range {φ : R →+ R} (hST : IsCompl φ.range φ.ker)
    (hid : ∀ x ∈ φ.range, φ x = x) :
    φ = projector φ.range φ.ker hST := by
  ext r
  have hcomp : φ r = φ (φ r) := (hid (φ r) ⟨r, rfl⟩).symm
  have hk : r - φ r ∈ φ.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, ← hcomp, sub_self]
  calc φ r = φ (φ r + (r - φ r)) := by rw [add_sub_cancel]
    _ = φ (φ r) + φ (r - φ r) := map_add φ (φ r) (r - φ r)
    _ = φ r := by rw [← hcomp, AddMonoidHom.mem_ker.mp hk, add_zero]
    _ = projector φ.range φ.ker hST (φ r + (r - φ r)) :=
      (projector_apply_add hST ⟨r, rfl⟩ hk).symm
    _ = projector φ.range φ.ker hST r := by rw [add_sub_cancel]

/-- Explicit range/kernel decomposition of an idempotent group endomorphism. -/
theorem EqProjector.of_comp_self {φ : R →+ R} (hidem : φ.comp φ = φ) :
    EqProjector φ φ.range φ.ker := by
  have hlin : IsIdempotentElem φ.toIntLinearMap := by
    ext r
    exact DFunLike.congr_fun hidem r
  have hcompl : IsCompl φ.range φ.ker := by
    rw [AddSubgroup.toIntSubmodule.isCompl_iff, ← AddMonoidHom.coe_toIntLinearMap_range,
      ← AddMonoidHom.coe_toIntLinearMap_ker]
    exact LinearMap.IsIdempotentElem.isCompl hlin
  refine ⟨hcompl, eq_projector_of_eqOn_range hcompl fun x ⟨y, hy⟩ ↦ ?_⟩
  rw [← hy]
  exact DFunLike.congr_fun hidem y

/-- Section 2.3 (`L oblique projector sii idempotent`): a group endomorphism `φ : R →+ R` is a
projector iff `φ` is idempotent (`φ.comp φ = φ`). -/
theorem isProjector_iff_comp_self {φ : R →+ R} :
    IsProjector φ ↔ φ.comp φ = φ :=
  ⟨fun ⟨_, _, h⟩ ↦ h.comp_self,
    fun hidem ↦ ⟨φ.range, φ.ker, EqProjector.of_comp_self hidem⟩⟩

/-- Section 2.3 (`L S T right left ideals sii proy`(1), general subgroups): `S` and `T` are
right ideals iff `ρ_{S,T}(r₁ * r₂) = ρ_{S,T}(r₁) * r₂` for all `r₁, r₂`. -/
theorem isCompl_rightIdeal_iff_projector_mul {S T : AddSubgroup R} (hST : IsCompl S T) :
    ((∀ s ∈ S, ∀ r : R, s * r ∈ S) ∧ (∀ t ∈ T, ∀ r : R, t * r ∈ T)) ↔
      ∀ r₁ r₂ : R, projector S T hST (r₁ * r₂) = projector S T hST r₁ * r₂ := by
  refine ⟨fun ⟨hS, hT⟩ r₁ r₂ ↦ ?_, fun hmul ↦ ⟨fun s hs r ↦ ?_, fun t ht r ↦ ?_⟩⟩
  · have hsum : projector S T hST r₁ + projector T S hST.symm r₁ = r₁ :=
      projector_apply_add_symm hST r₁
    have hdecomp : projector S T hST r₁ * r₂ + projector T S hST.symm r₁ * r₂ = r₁ * r₂ := by
      rw [← add_mul, hsum]
    rw [← hdecomp, projector_apply_add hST (hS _ (projector_apply_mem hST r₁) r₂)
      (hT _ (projector_apply_mem hST.symm r₁) r₂)]
  · have hmem : projector S T hST (s * r) = s * r := by
      rw [hmul, projector_apply_of_mem_left hST hs]
    exact (projector_apply_eq_self_iff hST).mp hmem
  · have hmem : projector S T hST (t * r) = 0 := by
      rw [hmul, projector_apply_of_mem_right hST ht, zero_mul]
    exact (projector_apply_eq_zero_iff hST).mp hmem

/-- Right-ideal specialization of `isCompl_rightIdeal_iff_projector_mul`. -/
theorem projector_mul_rightIdeal {S T : Submodule Rᵐᵒᵖ R}
    (hST : IsCompl S.toAddSubgroup T.toAddSubgroup) (r₁ r₂ : R) :
    projector S.toAddSubgroup T.toAddSubgroup hST (r₁ * r₂) =
      projector S.toAddSubgroup T.toAddSubgroup hST r₁ * r₂ := by
  refine (isCompl_rightIdeal_iff_projector_mul hST).mp ⟨fun s hs r ↦ ?_, fun t ht r ↦ ?_⟩ r₁ r₂
  · simpa [MulOpposite.smul_eq_mul_unop] using S.smul_mem (MulOpposite.op r) hs
  · simpa [MulOpposite.smul_eq_mul_unop] using T.smul_mem (MulOpposite.op r) ht

/-- Evaluation at `1` generates `projector S T hST` by right multiplication when `S, T` are right
ideals. -/
theorem projector_one_mul_eq {S T : Submodule Rᵐᵒᵖ R}
    (hST : IsCompl S.toAddSubgroup T.toAddSubgroup) (r : R) :
    projector S.toAddSubgroup T.toAddSubgroup hST 1 * r =
      projector S.toAddSubgroup T.toAddSubgroup hST r := by
  rw [← projector_mul_rightIdeal hST 1 r, one_mul]

/-- When `S, T` are complementary right ideals, `ρ_{S,T}(1)` is idempotent. -/
theorem isIdempotentElem_projector_one_rightIdeal {S T : Submodule Rᵐᵒᵖ R}
    (hST : IsCompl S.toAddSubgroup T.toAddSubgroup) :
    IsIdempotentElem (projector S.toAddSubgroup T.toAddSubgroup hST 1) := by
  rw [IsIdempotentElem, projector_one_mul_eq hST,
    projector_apply_of_mem_left hST (projector_apply_mem hST 1)]

/-- Section 2.3 (`L S T right left ideals sii proy`(2), general subgroups): `S` and `T` are
left ideals iff `ρ_{S,T}(r₁ * r₂) = r₁ * ρ_{S,T}(r₂)` for all `r₁, r₂`. -/
theorem isCompl_leftIdeal_iff_projector_mul {S T : AddSubgroup R} (hST : IsCompl S T) :
    ((∀ s ∈ S, ∀ r : R, r * s ∈ S) ∧ (∀ t ∈ T, ∀ r : R, r * t ∈ T)) ↔
      ∀ r₁ r₂ : R, projector S T hST (r₁ * r₂) = r₁ * projector S T hST r₂ := by
  refine ⟨fun ⟨hS, hT⟩ r₁ r₂ ↦ ?_, fun hmul ↦ ⟨fun s hs r ↦ ?_, fun t ht r ↦ ?_⟩⟩
  · have hsum : projector S T hST r₂ + projector T S hST.symm r₂ = r₂ :=
      projector_apply_add_symm hST r₂
    have hdecomp : r₁ * projector S T hST r₂ + r₁ * projector T S hST.symm r₂ = r₁ * r₂ := by
      rw [← mul_add, hsum]
    rw [← hdecomp, projector_apply_add hST (hS _ (projector_apply_mem hST r₂) r₁)
      (hT _ (projector_apply_mem hST.symm r₂) r₁)]
  · have hmem : projector S T hST (r * s) = r * s := by
      rw [hmul, projector_apply_of_mem_left hST hs]
    exact (projector_apply_eq_self_iff hST).mp hmem
  · have hmem : projector S T hST (r * t) = 0 := by
      rw [hmul, projector_apply_of_mem_right hST ht, mul_zero]
    exact (projector_apply_eq_zero_iff hST).mp hmem

/-- Left-ideal specialization of `isCompl_leftIdeal_iff_projector_mul`. -/
theorem projector_mul_leftIdeal {S T : Submodule R R}
    (hST : IsCompl S.toAddSubgroup T.toAddSubgroup) (r₁ r₂ : R) :
    projector S.toAddSubgroup T.toAddSubgroup hST (r₁ * r₂) =
      r₁ * projector S.toAddSubgroup T.toAddSubgroup hST r₂ := by
  refine (isCompl_leftIdeal_iff_projector_mul hST).mp ⟨fun s hs r ↦ ?_, fun t ht r ↦ ?_⟩ r₁ r₂
  · simpa [smul_eq_mul] using S.smul_mem r hs
  · simpa [smul_eq_mul] using T.smul_mem r ht

/-- Evaluation at `1` generates `projector S T hST` by left multiplication when `S, T` are left
ideals. -/
theorem mul_projector_one_eq {S T : Submodule R R}
    (hST : IsCompl S.toAddSubgroup T.toAddSubgroup) (r : R) :
    r * projector S.toAddSubgroup T.toAddSubgroup hST 1 =
      projector S.toAddSubgroup T.toAddSubgroup hST r := by
  rw [← projector_mul_leftIdeal hST r 1, mul_one]

/-- When `S, T` are complementary left ideals, `ρ_{S,T}(1)` is idempotent. -/
theorem isIdempotentElem_projector_one_leftIdeal {S T : Submodule R R}
    (hST : IsCompl S.toAddSubgroup T.toAddSubgroup) :
    IsIdempotentElem (projector S.toAddSubgroup T.toAddSubgroup hST 1) := by
  rw [IsIdempotentElem, mul_projector_one_eq hST,
    projector_apply_of_mem_left hST (projector_apply_mem hST 1)]

/-- Section 2.3 (`L ro a = a and a ro = a`(1)): for complementary right ideals `S, T`,
`ρ_{S,T}(1) * a = a ↔ a * R ≤ S` and `a * ρ_{S,T}(1) = a ↔ T ≤ rann(a)`. -/
theorem rightIdeal_projector_one_mul_eq_iff {S T : Submodule Rᵐᵒᵖ R}
    (hST : IsCompl S.toAddSubgroup T.toAddSubgroup) (a : R) :
    (projector S.toAddSubgroup T.toAddSubgroup hST 1 * a = a ↔
      Submodule.span Rᵐᵒᵖ ({a} : Set R) ≤ S) ∧
      (a * projector S.toAddSubgroup T.toAddSubgroup hST 1 = a ↔
        T ≤ Ring.elemRightAnnihilator a) := by
  refine ⟨?_, ?_⟩
  · have h1 : projector S.toAddSubgroup T.toAddSubgroup hST 1 * a =
        projector S.toAddSubgroup T.toAddSubgroup hST a :=
      projector_one_mul_eq hST a
    rw [h1, projector_apply_eq_self_iff, Submodule.mem_toAddSubgroup,
      Submodule.span_singleton_le_iff_mem]
  · have hsum : projector S.toAddSubgroup T.toAddSubgroup hST 1 +
        projector T.toAddSubgroup S.toAddSubgroup hST.symm 1 = 1 :=
      projector_apply_add_symm hST 1
    have ha : a * projector S.toAddSubgroup T.toAddSubgroup hST 1 = a ↔
        a * projector T.toAddSubgroup S.toAddSubgroup hST.symm 1 = 0 := by
      constructor <;> intro h
      · have htot := congrArg (a * ·) hsum
        rw [mul_add, mul_one, h] at htot
        exact add_eq_left.mp htot
      · have htot := congrArg (a * ·) hsum
        rw [mul_add, mul_one, h, add_zero] at htot
        exact htot
    rw [ha]
    refine ⟨fun h0 t ht ↦ ?_, fun hle ↦ ?_⟩
    · rw [Ring.mem_rightAnnihilator_iff]
      have ht1 : projector T.toAddSubgroup S.toAddSubgroup hST.symm t = t :=
        projector_apply_of_mem_left hST.symm ht
      rw [← ht1, ← projector_one_mul_eq hST.symm t, ← mul_assoc, h0, zero_mul]
    · have hmem : projector T.toAddSubgroup S.toAddSubgroup hST.symm 1 ∈ T :=
        projector_apply_mem hST.symm 1
      exact Ring.mem_rightAnnihilator_iff.mp (hle hmem)

/-- Section 2.3 (`L ro a = a and a ro = a`(2)): for complementary left ideals `S, T`,
`a * ρ_{S,T}(1) = a ↔ R * a ≤ S` and `ρ_{S,T}(1) * a = a ↔ T ≤ lann(a)`. -/
theorem leftIdeal_mul_projector_one_eq_iff {S T : Submodule R R}
    (hST : IsCompl S.toAddSubgroup T.toAddSubgroup) (a : R) :
    (a * projector S.toAddSubgroup T.toAddSubgroup hST 1 = a ↔
      Submodule.span R ({a} : Set R) ≤ S) ∧
      (projector S.toAddSubgroup T.toAddSubgroup hST 1 * a = a ↔
        T ≤ Ring.elemLeftAnnihilator a) := by
  refine ⟨?_, ?_⟩
  · have h1 : a * projector S.toAddSubgroup T.toAddSubgroup hST 1 =
        projector S.toAddSubgroup T.toAddSubgroup hST a :=
      mul_projector_one_eq hST a
    rw [h1, projector_apply_eq_self_iff, Submodule.mem_toAddSubgroup,
      Submodule.span_singleton_le_iff_mem]
  · have hsum : projector S.toAddSubgroup T.toAddSubgroup hST 1 +
        projector T.toAddSubgroup S.toAddSubgroup hST.symm 1 = 1 :=
      projector_apply_add_symm hST 1
    have ha : projector S.toAddSubgroup T.toAddSubgroup hST 1 * a = a ↔
        projector T.toAddSubgroup S.toAddSubgroup hST.symm 1 * a = 0 := by
      constructor <;> intro h
      · have htot := congrArg (· * a) hsum
        rw [add_mul, one_mul, h] at htot
        exact add_eq_left.mp htot
      · have htot := congrArg (· * a) hsum
        rw [add_mul, one_mul, h, add_zero] at htot
        exact htot
    rw [ha]
    refine ⟨fun h0 t ht ↦ ?_, fun hle ↦ ?_⟩
    · rw [Ring.mem_leftAnnihilator_iff]
      have ht1 : projector T.toAddSubgroup S.toAddSubgroup hST.symm t = t :=
        projector_apply_of_mem_left hST.symm ht
      rw [← ht1, ← mul_projector_one_eq hST.symm t, mul_assoc, h0, mul_zero]
    · have hmem : projector T.toAddSubgroup S.toAddSubgroup hST.symm 1 ∈ T :=
        projector_apply_mem hST.symm 1
      exact Ring.mem_leftAnnihilator_iff.mp (hle hmem)

/-- Section 2.3 (`C a idempotent varphia proy`(1)): if `a^2 = a`, then `φ_a = ρ_{aR, rann(a)}`
and `_a φ = ρ_{Ra, lann(a)}`. -/
theorem mulLeft_and_mulRight_eqProjector_of_isIdempotentElem {a : R} (ha : IsIdempotentElem a) :
    EqProjector (AddMonoidHom.mulLeft a) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
        (Ring.elemRightAnnihilator a).toAddSubgroup ∧
      EqProjector (AddMonoidHom.mulRight a) (Submodule.span R ({a} : Set R)).toAddSubgroup
        (Ring.elemLeftAnnihilator a).toAddSubgroup := by
  have hidL : (AddMonoidHom.mulLeft a).comp (AddMonoidHom.mulLeft a) = AddMonoidHom.mulLeft a := by
    ext r
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, ← mul_assoc, ha.eq]
  have hidR :
      (AddMonoidHom.mulRight a).comp (AddMonoidHom.mulRight a) = AddMonoidHom.mulRight a := by
    ext r
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.mulRight_apply, mul_assoc, ha.eq]
  refine ⟨?_, ?_⟩
  · simpa only [range_mulLeft_eq_span_right, ker_mulLeft_eq_rightAnnihilator] using
      EqProjector.of_comp_self hidL
  · simpa only [range_mulRight_eq_span_left, ker_mulRight_eq_leftAnnihilator] using
      EqProjector.of_comp_self hidR

/-- Explicit-`IsCompl` version of `mulLeft_eqProjector_of_isIdempotentElem`. -/
theorem mulLeft_eq_projector_of_isIdempotentElem {a : R} (ha : IsIdempotentElem a) :
    AddMonoidHom.mulLeft a =
      projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
        (Ring.elemRightAnnihilator a).toAddSubgroup
        (isCompl_rightIdeal_toAddSubgroup_iff.mp ha.isCompl_span_right_rightAnnihilator) :=
  (mulLeft_and_mulRight_eqProjector_of_isIdempotentElem ha).1.eq _

/-- Explicit-`IsCompl` version of `mulRight_eqProjector_of_isIdempotentElem`. -/
theorem mulRight_eq_projector_of_isIdempotentElem {a : R} (ha : IsIdempotentElem a) :
    AddMonoidHom.mulRight a =
      projector (Submodule.span R ({a} : Set R)).toAddSubgroup
        (Ring.elemLeftAnnihilator a).toAddSubgroup
        (isCompl_leftIdeal_toAddSubgroup_iff.mp ha.isCompl_span_left_leftAnnihilator) :=
  (mulLeft_and_mulRight_eqProjector_of_isIdempotentElem ha).2.eq _

/-- Section 2.3 (`C a idempotent varphia proy`(2), right ideals): if `S, T` are complementary
right ideals and `a = ρ_{S,T}(1)`, then `φ_a = ρ_{S,T}`. -/
theorem mulLeft_eq_projector_of_rightIdeal {S T : Submodule Rᵐᵒᵖ R}
    (hST : IsCompl S.toAddSubgroup T.toAddSubgroup) {a : R}
    (ha : a = projector S.toAddSubgroup T.toAddSubgroup hST 1) :
    AddMonoidHom.mulLeft a = projector S.toAddSubgroup T.toAddSubgroup hST := by
  ext r
  rw [AddMonoidHom.coe_mulLeft, ha, projector_one_mul_eq hST r]

/-- Section 2.3 (`C a idempotent varphia proy`(2), left ideals): if `S, T` are complementary
left ideals and `a = ρ_{S,T}(1)`, then `_a φ = ρ_{S,T}`. -/
theorem mulRight_eq_projector_of_leftIdeal {S T : Submodule R R}
    (hST : IsCompl S.toAddSubgroup T.toAddSubgroup) {a : R}
    (ha : a = projector S.toAddSubgroup T.toAddSubgroup hST 1) :
    AddMonoidHom.mulRight a = projector S.toAddSubgroup T.toAddSubgroup hST := by
  ext r
  rw [AddMonoidHom.mulRight_apply, ha, mul_projector_one_eq hST r]

/-- Section 2.3 (`C a idempotent varphia proy`(2), right ideals, `main.tex:710`): if `S, T` are
complementary right ideals and `a = ρ_{S,T}(1)`, then `a` is idempotent. -/
theorem isIdempotentElem_of_eq_projector_one_rightIdeal {S T : Submodule Rᵐᵒᵖ R}
    (hST : IsCompl S.toAddSubgroup T.toAddSubgroup) {a : R}
    (ha : a = projector S.toAddSubgroup T.toAddSubgroup hST 1) :
    IsIdempotentElem a :=
  ha ▸ isIdempotentElem_projector_one_rightIdeal hST

/-- Section 2.3 (`C a idempotent varphia proy`(2), left ideals, `main.tex:710`): if `S, T` are
complementary left ideals and `a = ρ_{S,T}(1)`, then `a` is idempotent. -/
theorem isIdempotentElem_of_eq_projector_one_leftIdeal {S T : Submodule R R}
    (hST : IsCompl S.toAddSubgroup T.toAddSubgroup) {a : R}
    (ha : a = projector S.toAddSubgroup T.toAddSubgroup hST 1) :
    IsIdempotentElem a :=
  ha ▸ isIdempotentElem_projector_one_leftIdeal hST

/-- Section 2.3 (`C a idempotent varphia proy`(2), right ideals, `main.tex:710`): if `S, T` are
complementary right ideals and `a = ρ_{S,T}(1)`, then `a ∈ R^•` and `φ_a = ρ_{S,T}`. -/
theorem isIdempotentElem_and_mulLeft_eq_projector_of_rightIdeal {S T : Submodule Rᵐᵒᵖ R}
    (hST : IsCompl S.toAddSubgroup T.toAddSubgroup) {a : R}
    (ha : a = projector S.toAddSubgroup T.toAddSubgroup hST 1) :
    IsIdempotentElem a ∧
      AddMonoidHom.mulLeft a = projector S.toAddSubgroup T.toAddSubgroup hST :=
  ⟨isIdempotentElem_of_eq_projector_one_rightIdeal hST ha,
    mulLeft_eq_projector_of_rightIdeal hST ha⟩

/-- Section 2.3 (`C a idempotent varphia proy`(2), left ideals, `main.tex:710`): if `S, T` are
complementary left ideals and `a = ρ_{S,T}(1)`, then `a ∈ R^•` and `_a φ = ρ_{S,T}`. -/
theorem isIdempotentElem_and_mulRight_eq_projector_of_leftIdeal {S T : Submodule R R}
    (hST : IsCompl S.toAddSubgroup T.toAddSubgroup) {a : R}
    (ha : a = projector S.toAddSubgroup T.toAddSubgroup hST 1) :
    IsIdempotentElem a ∧
      AddMonoidHom.mulRight a = projector S.toAddSubgroup T.toAddSubgroup hST :=
  ⟨isIdempotentElem_of_eq_projector_one_leftIdeal hST ha,
    mulRight_eq_projector_of_leftIdeal hST ha⟩

/-- `EqProjector φ S T` iff `φ` is idempotent (`φ.comp φ = φ`) with `φ.range = S` and
`φ.ker = T`. -/
theorem eqProjector_iff_comp_self_range_ker {φ : R →+ R} {S T : AddSubgroup R} :
    EqProjector φ S T ↔ φ.comp φ = φ ∧ φ.range = S ∧ φ.ker = T := by
  refine ⟨fun h ↦ ⟨h.comp_self, h.range_eq, h.ker_eq⟩, fun ⟨hid, hr, hk⟩ ↦ ?_⟩
  have h := EqProjector.of_comp_self hid
  rwa [hr, hk] at h

/-- `EqProjector (mulLeft e) S T` iff `e` is idempotent with `e * R = S` and `rann(e) = T`. -/
theorem eqProjector_mulLeft_iff {e : R} {S T : AddSubgroup R} :
    EqProjector (AddMonoidHom.mulLeft e) S T ↔
      IsIdempotentElem e ∧
        (Submodule.span Rᵐᵒᵖ ({e} : Set R)).toAddSubgroup = S ∧
        (Ring.elemRightAnnihilator e).toAddSubgroup = T := by
  rw [eqProjector_iff_comp_self_range_ker, range_mulLeft_eq_span_right,
    ker_mulLeft_eq_rightAnnihilator]
  refine and_congr_left' ⟨fun hid ↦ ?_, fun he ↦ ?_⟩
  · have h1 := DFunLike.congr_fun hid (1 : R)
    rw [IsIdempotentElem]
    simpa [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, mul_one] using h1
  · ext r
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, ← mul_assoc, he.eq]

/-- `EqProjector (mulRight e) S T` iff `e` is idempotent with `R * e = S` and `lann(e) = T`. -/
theorem eqProjector_mulRight_iff {e : R} {S T : AddSubgroup R} :
    EqProjector (AddMonoidHom.mulRight e) S T ↔
      IsIdempotentElem e ∧
        (Submodule.span R ({e} : Set R)).toAddSubgroup = S ∧
        (Ring.elemLeftAnnihilator e).toAddSubgroup = T := by
  rw [eqProjector_iff_comp_self_range_ker, range_mulRight_eq_span_left,
    ker_mulRight_eq_leftAnnihilator]
  refine and_congr_left' ⟨fun hid ↦ ?_, fun he ↦ ?_⟩
  · have h1 := DFunLike.congr_fun hid (1 : R)
    rw [IsIdempotentElem]
    simpa [AddMonoidHom.comp_apply, AddMonoidHom.mulRight_apply, one_mul] using h1
  · ext r
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.mulRight_apply, mul_assoc, he.eq]

end ProjectorsSection

end Papers.arxiv_2304_06149
