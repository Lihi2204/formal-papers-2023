module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mosarof Sarkar and Shubh N. Singh, "Semigroups of (linear) transformations whose restrictions
belong to a given semigroup", arXiv:2303.03861 (v1), https://arxiv.org/abs/2303.03861v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2303_03861.LinearDefs

import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Von Neumann Regularity of Restricted Linear Transformation Semigroups

This module formalizes the elementwise and global von Neumann regularity characterizations for
$L_{\mathbb{S}(W)}(V)$ in Section 4 of Mosarof Sarkar and Shubh N. Singh (`arXiv:2303.03861v1`),
constructing subspace direct-sum and kernel-complement equivalences over arbitrary fields without
finite-dimensionality assumptions.

## Main declarations

- `supEquivProdOfDisjoint`, `linearEquivRangeOfIsCompl`,
  `apply_coe_linearEquivRangeOfIsCompl_symm`.
- `isVonNeumannRegularElem_restrictLinearSubsemigroup_iff`.
- `isRegular_restrictLinearSubsemigroup_of_isAutSubgroup`.
- `isRegular_restrictLinearSubsemigroup_iff`.

## Source correspondence

- `main.tex` (`arXiv:2303.03861v1`), Section 4 (L641–720):
  - : `isVonNeumannRegularElem_restrictLinearSubsemigroup_iff`.
  - : `isRegular_restrictLinearSubsemigroup_of_isAutSubgroup`.
  - : `isRegular_restrictLinearSubsemigroup_iff`.

## Formalization Notes

None (in Lean, `Subsemigroup` allows the empty subsemigroup `⊥`, so the global regularity
characterization carries the standing semigroup nonemptiness hypothesis `(S : Set _).Nonempty`).
-/

public section

namespace Papers.arxiv_2303_03861

open Semigroup Monoid

section SubspaceComplementEquivs

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma isCompl_comap_of_disjoint {A B : Submodule K V} (hAB : Disjoint A B) :
    IsCompl (A.comap (A ⊔ B).subtype) (B.comap (A ⊔ B).subtype) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [Submodule.eq_bot_iff]
    rintro x ⟨hxA, hxB⟩
    have hx_mem : (x : V) ∈ A ⊓ B := ⟨hxA, hxB⟩
    rw [disjoint_iff.mp hAB, Submodule.mem_bot] at hx_mem
    exact Subtype.ext hx_mem
  · rw [Submodule.eq_top_iff']
    intro x
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp x.2
    have hsum : (⟨a, Submodule.mem_sup_left ha⟩ : ↥(A ⊔ B)) +
        ⟨b, Submodule.mem_sup_right hb⟩ = x := Subtype.ext hab
    exact hsum ▸ Submodule.add_mem_sup ha hb

/-- Direct-sum decomposition equivalence `↥(A ⊔ B) ≃ₗ[K] A × B` for disjoint subspaces
`A, B ≤ V`. -/
noncomputable def supEquivProdOfDisjoint {A B : Submodule K V} (hAB : Disjoint A B) :
    ↥(A ⊔ B) ≃ₗ[K] A × B :=
  let A' : Submodule K ↥(A ⊔ B) := A.comap (A ⊔ B).subtype
  let B' : Submodule K ↥(A ⊔ B) := B.comap (A ⊔ B).subtype
  let eA : A' ≃ₗ[K] A :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun a ↦ ⟨⟨a.1, Submodule.mem_sup_left a.2⟩, a.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eB : B' ≃ₗ[K] B :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun b ↦ ⟨⟨b.1, Submodule.mem_sup_right b.2⟩, b.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ((A'.prodEquivOfIsCompl B' (isCompl_comap_of_disjoint hAB)).symm).trans (eA.prodCongr eB)

/-- Left-summand evaluation of `supEquivProdOfDisjoint`. -/
@[simp, grind =]
theorem supEquivProdOfDisjoint_apply_left {A B : Submodule K V} (hAB : Disjoint A B)
    (a : A) : supEquivProdOfDisjoint hAB ⟨a.1, Submodule.mem_sup_left a.2⟩ = (a, 0) := by
  apply (supEquivProdOfDisjoint hAB).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact Subtype.ext (add_zero a.1).symm

/-- Right-summand evaluation of `supEquivProdOfDisjoint`. -/
@[simp, grind =]
theorem supEquivProdOfDisjoint_apply_right {A B : Submodule K V} (hAB : Disjoint A B)
    (b : B) : supEquivProdOfDisjoint hAB ⟨b.1, Submodule.mem_sup_right b.2⟩ = (0, b) := by
  apply (supEquivProdOfDisjoint hAB).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact Subtype.ext (zero_add b.1).symm

/-- Underlying vector evaluation of `(supEquivProdOfDisjoint hAB).symm`. -/
@[simp, grind =]
theorem coe_supEquivProdOfDisjoint_symm {A B : Submodule K V} (hAB : Disjoint A B)
    (p : A × B) : ((supEquivProdOfDisjoint hAB).symm p : V) = p.1.1 + p.2.1 := by rfl

/-- Linear isomorphism `T ≃ₗ[K] LinearMap.range f` induced by restricting `f` to a
complement `T` of `LinearMap.ker f`. -/
@[expose]
noncomputable def linearEquivRangeOfIsCompl {f : Module.End K V} {T : Submodule K V}
    (hT : IsCompl (LinearMap.ker f) T) : T ≃ₗ[K] LinearMap.range f :=
  let f₀ : T →ₗ[K] LinearMap.range f :=
    (f.domRestrict T).codRestrict (LinearMap.range f) (fun x ↦ ⟨x.1, rfl⟩)
  LinearEquiv.ofBijective f₀ <| by
    have htr : (Setoid.ker f).IsTransversal (T : Set V) :=
      Setoid.isTransversal_ker_coe_iff_isCompl.mpr hT
    obtain ⟨hinj, himg⟩ := (Setoid.isTransversal_ker_iff (f := f)).mp htr
    refine ⟨fun t₁ t₂ h ↦ Subtype.ext (hinj t₁.2 t₂.2 (congrArg Subtype.val h)), fun y ↦ ?_⟩
    obtain ⟨t, htT, hft⟩ := show y.1 ∈ f '' (T : Set V) from himg.symm ▸ y.2
    exact ⟨⟨t, htT⟩, Subtype.ext hft⟩

/-- Underlying vector evaluation of `linearEquivRangeOfIsCompl`. -/
@[simp, grind =]
theorem coe_linearEquivRangeOfIsCompl_apply {f : Module.End K V} {T : Submodule K V}
    (hT : IsCompl (LinearMap.ker f) T) (t : T) :
    ((linearEquivRangeOfIsCompl hT t : LinearMap.range f) : V) = f t.1 := rfl

/-- Applying `f` to `(linearEquivRangeOfIsCompl hT).symm y` recovers `y`. -/
theorem apply_coe_linearEquivRangeOfIsCompl_symm {f : Module.End K V} {T : Submodule K V}
    (hT : IsCompl (LinearMap.ker f) T) (y : LinearMap.range f) :
    f ((linearEquivRangeOfIsCompl hT).symm y).1 = y.1 :=
  congrArg Subtype.val ((linearEquivRangeOfIsCompl hT).apply_symm_apply y)

end SubspaceComplementEquivs

section RegularityCharacterization

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Characterization of von Neumann regular elements in `restrictLinearSubsemigroup`.
-/
theorem isVonNeumannRegularElem_restrictLinearSubsemigroup_iff {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} {f : restrictLinearSubsemigroup W S} :
    IsVonNeumannRegularElem f ↔
      IsVonNeumannRegularElem (restrictLinearHom f) ∧
        LinearMap.range f.1.unop ⊓ W =
          Submodule.map W.subtype (LinearMap.range (restrictLinearHom f).1.unop) := by
  rw [isVonNeumannRegularElem_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hfgf⟩
    refine ⟨⟨restrictLinearHom g, by rw [isInnerInverse_iff, ← map_mul, ← map_mul, hfgf.eq]⟩, ?_⟩
    rw [map_subtype_range_restrictLinearHom]
    refine le_antisymm ?_ (by
      rintro _ ⟨w, hw, rfl⟩; exact ⟨⟨w, rfl⟩, map_mem_of_mem_restrictLinearSubsemigroup f.2 hw⟩)
    rintro y ⟨⟨x, rfl⟩, hyW⟩
    exact ⟨g.1.unop (f.1.unop x), map_mem_of_mem_restrictLinearSubsemigroup g.2 hyW,
      congrArg (fun γ : restrictLinearSubsemigroup W S ↦ γ.1.unop x) hfgf.eq⟩
  · rintro ⟨hreg, hrange⟩
    obtain ⟨α, hα⟩ := isVonNeumannRegularElem_iff.mp hreg
    let f₀ : Module.End K V := f.1.unop
    let R : Submodule K V := LinearMap.range f₀
    let L₁ : Submodule K R := W.comap R.subtype
    obtain ⟨L₃, hL⟩ := Submodule.exists_isCompl L₁
    let M₃ : Submodule K V := L₃.map R.subtype
    have hdisj : Disjoint W M₃ := disjoint_iff.mpr <| by
      rw [Submodule.eq_bot_iff]; rintro v ⟨hvW, hvM⟩
      obtain ⟨y, hyL₃, rfl⟩ := Submodule.mem_map.mp hvM
      exact congrArg Subtype.val (show y = 0 by
        have : y ∈ L₁ ⊓ L₃ := ⟨hvW, hyL₃⟩; rwa [hL.inf_eq_bot, Submodule.mem_bot] at this)
    have hM₃_le : M₃ ≤ R := by rintro _ ⟨y, _, rfl⟩; exact y.2
    obtain ⟨T, hT⟩ := Submodule.exists_isCompl (LinearMap.ker f₀)
    let ψ₃ : M₃ →ₗ[K] V :=
      T.subtype ∘ₗ (linearEquivRangeOfIsCompl hT).symm.toLinearMap ∘ₗ Submodule.inclusion hM₃_le
    obtain ⟨M₄, hM₄⟩ := Submodule.exists_isCompl (W ⊔ M₃)
    let h_WM : ↥(W ⊔ M₃) →ₗ[K] V :=
      ((W.subtype ∘ₗ α.1.unop).coprod ψ₃) ∘ₗ (supEquivProdOfDisjoint hdisj).toLinearMap
    let h : Module.End K V := h_WM ∘ₗ (W ⊔ M₃).projectionOnto M₄ hM₄
    have h_left : ∀ w : W, h w.1 = (α.1.unop w : V) := fun w ↦ by
      simp only [h, h_WM, LinearMap.comp_apply,
        Submodule.projectionOnto_apply_of_mem_left hM₄ (Submodule.mem_sup_left w.2),
        LinearEquiv.coe_coe, supEquivProdOfDisjoint_apply_left, LinearMap.coprod_apply,
        Submodule.coe_subtype, map_zero, add_zero]
    have h_right : ∀ m : M₃, h m.1 = ψ₃ m := fun m ↦ by
      simp only [h, h_WM, LinearMap.comp_apply,
        Submodule.projectionOnto_apply_of_mem_left hM₄ (Submodule.mem_sup_right m.2),
        LinearEquiv.coe_coe, supEquivProdOfDisjoint_apply_right, LinearMap.coprod_apply,
        map_zero, zero_add]
    have hhW : ∀ w ∈ W, h w ∈ W := fun w hw ↦ by rw [h_left ⟨w, hw⟩]; exact SetLike.coe_mem _
    have hhS : restrictModuleEndOp h hhW ∈ S := by
      have heq : restrictModuleEndOp h hhW = α.1 := MulOpposite.unop_injective <|
        LinearMap.ext fun w ↦ Subtype.ext <| by simp only [unop_restrictModuleEndOp_apply, h_left w]
      exact heq ▸ α.2
    refine ⟨mkRestrictLinear h hhW hhS, Subtype.ext <| MulOpposite.unop_injective <|
      LinearMap.ext fun x ↦ ?_⟩
    change f₀ (h (f₀ x)) = f₀ x
    obtain ⟨y₁, hy₁, y₃, hy₃, hy_sum⟩ := Submodule.mem_sup.mp
      (show (⟨f₀ x, ⟨x, rfl⟩⟩ : R) ∈ L₁ ⊔ L₃ by rw [hL.sup_eq_top]; exact Submodule.mem_top)
    have hy₁_mem : y₁.1 ∈ R ⊓ W := ⟨y₁.2, hy₁⟩
    rw [hrange, map_subtype_range_restrictLinearHom] at hy₁_mem
    obtain ⟨w, hw, hw_eq⟩ := Submodule.mem_map.mp hy₁_mem
    have hfx_eq : f₀ x = y₁.1 + y₃.1 := (congrArg Subtype.val hy_sum).symm
    have h1 : f₀ (h y₁.1) = y₁.1 := by
      rw [← hw_eq, h_left ⟨f₀ w, map_mem_of_mem_restrictLinearSubsemigroup f.2 hw⟩]
      have h_sub : (restrictLinearHom f).1.unop ⟨w, hw⟩ =
          ⟨f₀ w, map_mem_of_mem_restrictLinearSubsemigroup f.2 hw⟩ := Subtype.ext rfl
      have h_eq := congrArg (fun γ : S ↦ ((γ.1.unop ⟨w, hw⟩ : W) : V)) hα.eq
      change ((restrictLinearHom f).1.unop
        (α.1.unop ((restrictLinearHom f).1.unop ⟨w, hw⟩)) : V) =
        ((restrictLinearHom f).1.unop ⟨w, hw⟩ : V) at h_eq
      simpa only [coe_unop_restrictLinearHom_apply, h_sub] using h_eq
    have h3 : f₀ (h y₃.1) = y₃.1 := by
      rw [h_right ⟨y₃.1, ⟨y₃, hy₃, rfl⟩⟩]
      exact apply_coe_linearEquivRangeOfIsCompl_symm hT ⟨y₃.1, y₃.2⟩
    rw [hfx_eq, map_add, map_add, h1, h3]

/-- If `S` is a subgroup of `Aut(W)`, then `restrictLinearSubsemigroup W S` is a regular
semigroup. -/
theorem isRegular_restrictLinearSubsemigroup_of_isAutSubgroup {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (hS : IsAutSubgroup S) :
    IsRegular (restrictLinearSubsemigroup W S) := fun f ↦ by
  rw [isVonNeumannRegularElem_restrictLinearSubsemigroup_iff]
  refine ⟨((isAutSubgroup_iff_isRegular_and_forall_surjective ⟨1, hS.1⟩).mp hS).1
    (restrictLinearHom f), ?_⟩
  rw [map_subtype_range_restrictLinearHom]
  refine le_antisymm ?_ (by
    rintro _ ⟨w, hw, rfl⟩; exact ⟨⟨w, rfl⟩, map_mem_of_mem_restrictLinearSubsemigroup f.2 hw⟩)
  rintro w ⟨_, hw⟩
  obtain ⟨u, hu⟩ := (hS.bijective (restrictLinearHom f).2).2 ⟨w, hw⟩
  exact ⟨u.1, u.2, by simpa only [coe_unop_restrictLinearHom_apply] using congrArg Subtype.val hu⟩

/-- Characterization of when `restrictLinearSubsemigroup W S` is a regular semigroup for
a nonempty subsemigroup `S ≤ (Module.End K W)ᵐᵒᵖ`. -/
theorem isRegular_restrictLinearSubsemigroup_iff {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ}
    (hS : (S : Set (Module.End K W)ᵐᵒᵖ).Nonempty) :
    IsRegular (restrictLinearSubsemigroup W S) ↔
      IsAutSubgroup S ∨ (IsRegular S ∧ W = ⊤) := by
  refine ⟨fun hreg ↦ ?_, ?_⟩
  · have hregS : IsRegular S :=
      IsRegular.of_surjective hreg restrictLinearHom restrictLinearHom_surjective
    by_cases hAut : IsAutSubgroup S
    · exact Or.inl hAut
    · refine Or.inr ⟨hregS, ?_⟩
      by_contra hW_ne
      have hnsurj : ¬ ∀ α ∈ S, Function.Surjective α.unop := fun hsurj ↦
        hAut ((isAutSubgroup_iff_isRegular_and_forall_surjective hS).mpr ⟨hregS, hsurj⟩)
      push Not at hnsurj
      obtain ⟨α, hαS, hα_nsurj⟩ := hnsurj
      obtain ⟨w₀, hw₀⟩ : ∃ w₀ : W, w₀ ∉ LinearMap.range α.unop := by
        by_contra h; push Not at h
        exact hα_nsurj (LinearMap.range_eq_top.mp (Submodule.eq_top_iff'.mpr h))
      obtain ⟨v, hv⟩ : ∃ v : V, v ∉ W := by
        by_contra h; push Not at h; exact hW_ne (Submodule.eq_top_iff'.mpr h)
      obtain ⟨f, hfW, hfv⟩ := LinearMap.exists_extend_of_notMem (W.subtype ∘ₗ α.unop) hv (w₀ : V)
      have hf_inv : ∀ w ∈ W, f w ∈ W := fun w hw ↦ by
        have h1 : f w = (α.unop ⟨w, hw⟩ : V) := DFunLike.congr_fun hfW ⟨w, hw⟩
        rw [h1]; exact SetLike.coe_mem _
      have heq : restrictModuleEndOp f hf_inv = α := MulOpposite.unop_injective <|
        LinearMap.ext fun w ↦ Subtype.ext <| by
          simpa only [unop_restrictModuleEndOp_apply, LinearMap.comp_apply,
            Submodule.coe_subtype] using DFunLike.congr_fun hfW w
      let f_op : restrictLinearSubsemigroup W S := mkRestrictLinear f hf_inv (heq ▸ hαS)
      have hreg_f := isVonNeumannRegularElem_restrictLinearSubsemigroup_iff.mp (hreg f_op)
      have hw₀_mem : (w₀ : V) ∈ LinearMap.range f_op.1.unop ⊓ W :=
        ⟨⟨v, by simpa only [f_op, coe_mkRestrictLinear, MulOpposite.unop_op] using hfv⟩, w₀.2⟩
      rw [hreg_f.2, map_subtype_range_restrictLinearHom] at hw₀_mem
      obtain ⟨w, hw, hfw⟩ := Submodule.mem_map.mp hw₀_mem
      exact hw₀ ⟨⟨w, hw⟩, Subtype.ext <| by
        have h1 : f w = (α.unop ⟨w, hw⟩ : V) := DFunLike.congr_fun hfW ⟨w, hw⟩
        exact h1.symm.trans hfw⟩
  · rintro (hAut | ⟨hregS, hW⟩)
    · exact isRegular_restrictLinearSubsemigroup_of_isAutSubgroup hAut
    · exact (restrictLinearEquivOfEqTop hW S).isRegular_iff.mpr hregS

end RegularityCharacterization

end Papers.arxiv_2303_03861
