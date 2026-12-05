module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mosarof Sarkar and Shubh N. Singh, "Semigroups of (linear) transformations whose restrictions
belong to a given semigroup", arXiv:2303.03861 (v1), https://arxiv.org/abs/2303.03861v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2303_03861.LinearRegularity

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Subspace Transversals and Unit-Regularity of $L_{\mathbb{S}(W)}(V)$

This module formalizes compatible subspace transversals and the elementwise and global
unit-regularity characterizations for $L_{\mathbb{S}(W)}(V)$ (when $I_W \in \mathbb{S}(W)$)
in Section 4 of Mosarof Sarkar and Shubh N. Singh (`arXiv:2303.03861v1`), together with concrete
non-vacuity and sharpness witnesses on `Fin 3 → ℝ` and `ℕ →₀ ℝ`.

## Main declarations

- `exists_submodule_isCompl_ker_and_comap`, `exists_submodule_isTransversal_ker_and_comap`.
- `isUnitRegularElem_restrictLinearSubmonoid_iff`.
- `isUnitRegular_restrictLinearSubmonoid_of_isAutSubgroup_of_finiteDimensional`.
- `isUnitRegular_restrictLinearSubmonoid_iff`.
- `isUnitRegular_restrictLinearSubmonoid_fin3Plane`, `finsuppLine`, `finsuppLine_properties`,
  `isRegular_and_not_isUnitRegular_finsuppLine`,
  `not_isRegular_restrictLinearSubsemigroup_fin3Plane_top`.

## Source correspondence

- `main.tex` (`arXiv:2303.03861v1`), Section 4 (L744–898):
  - : `exists_submodule_isTransversal_ker_and_comap`,
    `exists_submodule_isCompl_ker_and_comap`.
  - : `isUnitRegularElem_restrictLinearSubmonoid_iff`.
  - :
    `isUnitRegular_restrictLinearSubmonoid_of_isAutSubgroup_of_finiteDimensional`.
  - Unlabeled unit-regularity theorem (L864–871): `isUnitRegular_restrictLinearSubmonoid_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_03861

open Semigroup Monoid

section RangeTransversalHelpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma exists_linearEquiv_of_disjoint_rank_eq {W M₃ N₃ : Submodule K V}
    (hWM₃ : Disjoint W M₃) (hWN₃ : Disjoint W N₃) (g₀ : W ≃ₗ[K] W) (e₃ : M₃ ≃ₗ[K] N₃)
    (hrank : Module.rank K (V ⧸ (W ⊔ M₃)) = Module.rank K (V ⧸ (W ⊔ N₃))) :
    ∃ g : V ≃ₗ[K] V, (∀ w : W, g w.1 = (g₀ w : V)) ∧ (∀ m : M₃, g m.1 = (e₃ m : V)) := by
  obtain ⟨Q_dom, hQ_dom⟩ := Submodule.exists_isCompl (W ⊔ M₃)
  obtain ⟨Q_cod, hQ_cod⟩ := Submodule.exists_isCompl (W ⊔ N₃)
  have hrank_Q : Module.rank K Q_dom = Module.rank K Q_cod :=
    ((W ⊔ M₃).quotientEquivOfIsCompl Q_dom hQ_dom).symm.rank_eq.trans
      (hrank.trans ((W ⊔ N₃).quotientEquivOfIsCompl Q_cod hQ_cod).rank_eq)
  let eQ : Q_dom ≃ₗ[K] Q_cod := LinearEquiv.ofRankEq Q_dom Q_cod hrank_Q
  let eWN : ↥(W ⊔ M₃) ≃ₗ[K] ↥(W ⊔ N₃) :=
    (supEquivProdOfDisjoint hWM₃).trans ((g₀.prodCongr e₃).trans (supEquivProdOfDisjoint hWN₃).symm)
  let g : V ≃ₗ[K] V :=
    ((W ⊔ M₃).prodEquivOfIsCompl Q_dom hQ_dom).symm.trans
      ((eWN.prodCongr eQ).trans ((W ⊔ N₃).prodEquivOfIsCompl Q_cod hQ_cod))
  refine ⟨g, fun w ↦ ?_, fun m ↦ ?_⟩
  · have hdom : ((W ⊔ M₃).prodEquivOfIsCompl Q_dom hQ_dom).symm w.1 =
        (⟨w.1, Submodule.mem_sup_left w.2⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left (W ⊔ M₃) Q_dom hQ_dom
        ⟨w.1, Submodule.mem_sup_left w.2⟩
    change ((W ⊔ N₃).prodEquivOfIsCompl Q_cod hQ_cod)
      ((eWN.prodCongr eQ) (((W ⊔ M₃).prodEquivOfIsCompl Q_dom hQ_dom).symm w.1)) = (g₀ w : V)
    rw [hdom, LinearEquiv.prodCongr_apply, map_zero, Submodule.coe_prodEquivOfIsCompl',
      Submodule.coe_zero, add_zero]
    simp only [eWN, LinearEquiv.trans_apply, supEquivProdOfDisjoint_apply_left,
      LinearEquiv.prodCongr_apply, map_zero, coe_supEquivProdOfDisjoint_symm,
      Submodule.coe_zero, add_zero]
  · have hdom : ((W ⊔ M₃).prodEquivOfIsCompl Q_dom hQ_dom).symm m.1 =
        (⟨m.1, Submodule.mem_sup_right m.2⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left (W ⊔ M₃) Q_dom hQ_dom
        ⟨m.1, Submodule.mem_sup_right m.2⟩
    change ((W ⊔ N₃).prodEquivOfIsCompl Q_cod hQ_cod)
      ((eWN.prodCongr eQ) (((W ⊔ M₃).prodEquivOfIsCompl Q_dom hQ_dom).symm m.1)) = (e₃ m : V)
    rw [hdom, LinearEquiv.prodCongr_apply, map_zero, Submodule.coe_prodEquivOfIsCompl',
      Submodule.coe_zero, add_zero]
    simp only [eWN, LinearEquiv.trans_apply, supEquivProdOfDisjoint_apply_right,
      LinearEquiv.prodCongr_apply, map_zero, coe_supEquivProdOfDisjoint_symm,
      Submodule.coe_zero, zero_add]

private lemma exists_range_transversal_complements {W T_f : Submodule K V} {f₀ : Module.End K V}
    (hTf : IsCompl (LinearMap.ker f₀) T_f)
    (hg₁_W : ∀ y : LinearMap.range f₀,
      (((linearEquivRangeOfIsCompl hTf).symm y : T_f) : V) ∈ W ↔ y.1 ∈ W) :
    ∃ (M₃ N₃ : Submodule K V) (e₃ : M₃ ≃ₗ[K] N₃),
      Disjoint W M₃ ∧ Disjoint W N₃ ∧ W ⊔ M₃ = W ⊔ LinearMap.range f₀ ∧ W ⊔ N₃ = W ⊔ T_f ∧
        (∀ m : M₃, f₀ (e₃ m : V) = m.1) ∧
        (∀ x : V, ∃ y₁ ∈ LinearMap.range f₀ ⊓ W, ∃ y₃ ∈ M₃, f₀ x = y₁ + y₃) := by
  let R : Submodule K V := LinearMap.range f₀
  let eTR : T_f ≃ₗ[K] R := linearEquivRangeOfIsCompl hTf
  let g₁ : R ≃ₗ[K] T_f := eTR.symm
  let L₁ : Submodule K R := W.comap R.subtype
  obtain ⟨L₃, hL⟩ := Submodule.exists_isCompl L₁
  let M₃ : Submodule K V := L₃.map R.subtype
  let N₃_sub : Submodule K T_f := L₃.map g₁.toLinearMap
  let N₃ : Submodule K V := N₃_sub.map T_f.subtype
  have hdisj_WM₃ : Disjoint W M₃ := disjoint_iff.mpr <| by
    rw [Submodule.eq_bot_iff]; rintro v ⟨hvW, hvM⟩
    obtain ⟨y, hyL₃, rfl⟩ := Submodule.mem_map.mp hvM
    exact congrArg Subtype.val (show y = 0 by
      have : y ∈ L₁ ⊓ L₃ := ⟨hvW, hyL₃⟩; rwa [hL.inf_eq_bot, Submodule.mem_bot] at this)
  have hdisj_WN₃ : Disjoint W N₃ := disjoint_iff.mpr <| by
    rw [Submodule.eq_bot_iff]; rintro v ⟨hvW, hvN⟩
    obtain ⟨t, htN, rfl⟩ := Submodule.mem_map.mp hvN
    obtain ⟨y, hyL₃, hyt⟩ := Submodule.mem_map.mp htN
    have hy0 : y ∈ L₁ ⊓ L₃ := ⟨(hg₁_W y).mp (by change g₁ y = t at hyt; rw [hyt]; exact hvW), hyL₃⟩
    rw [hL.inf_eq_bot, Submodule.mem_bot] at hy0
    exact congrArg Subtype.val (show t = 0 by change g₁ y = t at hyt; rw [← hyt, hy0, map_zero])
  have hWM₃_eq : W ⊔ M₃ = W ⊔ R := le_antisymm
    (sup_le le_sup_left (by rintro _ ⟨y, _, rfl⟩; exact Submodule.mem_sup_right y.2))
    (sup_le le_sup_left fun r hr ↦ by
      obtain ⟨y₁, hy₁, y₃, hy₃, hy_sum⟩ := Submodule.mem_sup.mp
        (show (⟨r, hr⟩ : R) ∈ L₁ ⊔ L₃ by rw [hL.sup_eq_top]; exact Submodule.mem_top)
      have hr_eq : y₁.1 + y₃.1 = r := congrArg Subtype.val hy_sum
      exact hr_eq ▸ Submodule.add_mem_sup hy₁ ⟨y₃, hy₃, rfl⟩)
  have hWN₃_eq : W ⊔ N₃ = W ⊔ T_f := le_antisymm
    (sup_le le_sup_left (by rintro _ ⟨t, _, rfl⟩; exact Submodule.mem_sup_right t.2))
    (sup_le le_sup_left fun t ht ↦ by
      obtain ⟨y₁, hy₁, y₃, hy₃, hy_sum⟩ := Submodule.mem_sup.mp
        (show eTR ⟨t, ht⟩ ∈ L₁ ⊔ L₃ by rw [hL.sup_eq_top]; exact Submodule.mem_top)
      have hg_eq : g₁ y₁ + g₁ y₃ = ⟨t, ht⟩ := by
        rw [← map_add, hy_sum]; exact eTR.symm_apply_apply ⟨t, ht⟩
      have ht_eq : (g₁ y₁ : V) + (g₁ y₃ : V) = t := congrArg Subtype.val hg_eq
      exact ht_eq ▸ Submodule.add_mem_sup ((hg₁_W y₁).mpr hy₁) ⟨g₁ y₃, ⟨y₃, hy₃, rfl⟩, rfl⟩)
  let e₃ : M₃ ≃ₗ[K] N₃ :=
    (Submodule.equivMapOfInjective R.subtype Subtype.coe_injective L₃).symm.trans
      ((g₁.submoduleMap L₃).trans
        (Submodule.equivMapOfInjective T_f.subtype Subtype.coe_injective N₃_sub))
  refine ⟨M₃, N₃, e₃, hdisj_WM₃, hdisj_WN₃, hWM₃_eq, hWN₃_eq, fun m ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨y, hyL₃, hym⟩ := Submodule.mem_map.mp m.2
    have hm_eq : (Submodule.equivMapOfInjective R.subtype Subtype.coe_injective L₃).symm m =
        ⟨y, hyL₃⟩ :=
      (Submodule.equivMapOfInjective R.subtype Subtype.coe_injective L₃).symm_apply_eq.mpr
        (Subtype.ext hym.symm)
    have he₃_val : (e₃ m : V) = (g₁ y : V) := by
      change (((Submodule.equivMapOfInjective T_f.subtype Subtype.coe_injective N₃_sub)
        ((g₁.submoduleMap L₃) ((Submodule.equivMapOfInjective R.subtype Subtype.coe_injective
          L₃).symm m)) : N₃) : V) = (g₁ y : V)
      rw [hm_eq]; rfl
    rw [he₃_val, apply_coe_linearEquivRangeOfIsCompl_symm hTf y]
    exact hym
  · obtain ⟨y₁, hy₁, y₃, hy₃, hy_sum⟩ := Submodule.mem_sup.mp
      (show (⟨f₀ x, ⟨x, rfl⟩⟩ : R) ∈ L₁ ⊔ L₃ by rw [hL.sup_eq_top]; exact Submodule.mem_top)
    exact ⟨y₁.1, ⟨y₁.2, hy₁⟩, y₃.1, ⟨y₃, hy₃, rfl⟩, (congrArg Subtype.val hy_sum).symm⟩

end RangeTransversalHelpers

section UnitRegularityCharacterization

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Given `f` in `restrictLinearSubsemigroup W S`, there exists a subspace `U ≤ V` that
is a linear complement of `LinearMap.ker f.1.unop` in `V` while `U.comap W.subtype` is a linear
complement of `LinearMap.ker (restrictLinearHom f).1.unop` in `W`. -/
theorem exists_submodule_isCompl_ker_and_comap {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (f : restrictLinearSubsemigroup W S) :
    ∃ U : Submodule K V,
      IsCompl (LinearMap.ker f.1.unop) U ∧
        IsCompl (LinearMap.ker (restrictLinearHom f).1.unop) (U.comap W.subtype) := by
  let f₀ : Module.End K V := f.1.unop
  let fW : Module.End K W := (restrictLinearHom f).1.unop
  obtain ⟨U₁, hU₁⟩ := Submodule.exists_isCompl (LinearMap.ker fW)
  let U₁' : Submodule K V := U₁.map W.subtype
  have hker_inf : LinearMap.ker f₀ ⊓ U₁' = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hvker, hvU⟩
    obtain ⟨u₁, hu₁, rfl⟩ := Submodule.mem_map.mp hvU
    have hfW_u₁ : fW u₁ = 0 := Subtype.ext (LinearMap.mem_ker.mp hvker)
    have hu₁_mem : u₁ ∈ LinearMap.ker fW ⊓ U₁ := ⟨hfW_u₁, hu₁⟩
    rw [hU₁.inf_eq_bot, Submodule.mem_bot] at hu₁_mem
    exact congrArg Subtype.val hu₁_mem
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.ker f₀ ⊔ U₁')
  have hdisj : LinearMap.ker f₀ ⊓ (U₁' ⊔ Q) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hvker, hvU⟩
    obtain ⟨u₁, hu₁, q, hq, rfl⟩ := Submodule.mem_sup.mp hvU
    have hq_mem : q ∈ (LinearMap.ker f₀ ⊔ U₁') ⊓ Q := by
      refine ⟨?_, hq⟩
      rw [← add_sub_cancel_left u₁ q]
      exact Submodule.sub_mem (p := LinearMap.ker f₀ ⊔ U₁')
        (Submodule.mem_sup_left hvker) (Submodule.mem_sup_right hu₁)
    rw [hQ.inf_eq_bot, Submodule.mem_bot] at hq_mem
    subst hq_mem
    rw [add_zero] at hvker ⊢
    have hv_mem : u₁ ∈ LinearMap.ker f₀ ⊓ U₁' := ⟨hvker, hu₁⟩
    rwa [hker_inf, Submodule.mem_bot] at hv_mem
  refine ⟨U₁' ⊔ Q,
    ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr (by rw [← sup_assoc, hQ.sup_eq_top])⟩, ?_⟩
  have hcomap : (U₁' ⊔ Q).comap W.subtype = U₁ := by
    refine le_antisymm ?_
      fun u₁ hu₁ ↦ Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨u₁, hu₁, rfl⟩)
    intro w hw
    have hw_split : w ∈ LinearMap.ker fW ⊔ U₁ := by rw [hU₁.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨k, hk, u₁, hu₁, hkw⟩ := Submodule.mem_sup.mp hw_split
    have hk_U : (k : V) ∈ U₁' ⊔ Q := by
      rw [eq_sub_of_add_eq (congrArg Subtype.val hkw)]
      exact Submodule.sub_mem (p := U₁' ⊔ Q) hw
        (Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨u₁, hu₁, rfl⟩))
    have hk_ker : (k : V) ∈ LinearMap.ker f₀ := by
      rw [LinearMap.mem_ker]
      have h_fw : ((restrictLinearHom f).1.unop k : V) = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp hk)
      simpa only [coe_unop_restrictLinearHom_apply] using h_fw
    have hk0 : (k : V) ∈ LinearMap.ker f₀ ⊓ (U₁' ⊔ Q) := ⟨hk_ker, hk_U⟩
    rw [hdisj, Submodule.mem_bot] at hk0
    have hkW : k = 0 := Subtype.ext hk0
    rw [← hkw, hkW, zero_add]
    exact hu₁
  rwa [hcomap]

/-- Given `f` in `restrictLinearSubsemigroup W S`, there exists a subspace `U ≤ V` such
that `U` and `U ∩ W` are transversals of `ker(f)` and `ker(f|_W)`, respectively. -/
theorem exists_submodule_isTransversal_ker_and_comap {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (f : restrictLinearSubsemigroup W S) :
    ∃ U : Submodule K V,
      (Setoid.ker f.1.unop).IsTransversal (U : Set V) ∧
        (Setoid.ker (restrictLinearHom f).1.unop).IsTransversal
          ((U.comap W.subtype : Submodule K W) : Set W) := by
  obtain ⟨U, hU, hUW⟩ := exists_submodule_isCompl_ker_and_comap f
  exact ⟨U, Setoid.isTransversal_ker_coe_iff_isCompl.mpr hU,
    Setoid.isTransversal_ker_coe_iff_isCompl.mpr hUW⟩

private lemma isUnit_restrictLinearSubmonoid_extract {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (h1 : (1 : (Module.End K W)ᵐᵒᵖ) ∈ S)
    (u : (restrictLinearSubmonoid W S h1)ˣ) :
    ∃ e : V ≃ₗ[K] V,
      (∀ x : V, e x = (u : restrictLinearSubmonoid W S h1).1.unop x) ∧
        (∀ w ∈ W, e w ∈ W) ∧ (∀ w ∈ W, e.symm w ∈ W) := by
  let uV : (Module.End K V)ᵐᵒᵖ := (u : restrictLinearSubmonoid W S h1).1
  let vV : (Module.End K V)ᵐᵒᵖ := (↑u⁻¹ : restrictLinearSubmonoid W S h1).1
  have huv : uV * vV = 1 := congrArg Subtype.val u.mul_inv
  have hvu : vV * uV = 1 := congrArg Subtype.val u.inv_mul
  have hbij : Function.Bijective uV.unop :=
    isUnit_moduleEndOp_iff_bijective.mp ⟨⟨uV, vV, huv, hvu⟩, MulOpposite.op_unop uV⟩
  let e : V ≃ₗ[K] V := LinearEquiv.ofBijective uV.unop hbij
  have he_symm : ∀ x : V, e.symm x = vV.unop x := fun x ↦ by
    apply e.injective
    rw [e.apply_symm_apply]
    change x = uV.unop (vV.unop x)
    have h_pt := congrArg (fun γ : (Module.End K V)ᵐᵒᵖ ↦ γ.unop x) hvu
    simpa only [MulOpposite.unop_mul, mul_apply_eq_comp, LinearMap.comp_apply,
      MulOpposite.unop_one, one_apply_eq_self] using h_pt.symm
  refine ⟨e, fun _ ↦ rfl,
    fun w hw ↦ map_mem_of_mem_restrictLinearSubsemigroup (u : restrictLinearSubmonoid W S h1).2 hw,
    fun w hw ↦ ?_⟩
  rw [he_symm]
  exact map_mem_of_mem_restrictLinearSubsemigroup (↑u⁻¹ : restrictLinearSubmonoid W S h1).2 hw

private lemma isUnit_linearSubmonoidOfOneMem_extract {W : Type*} [AddCommGroup W] [Module K W]
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (h1 : (1 : (Module.End K W)ᵐᵒᵖ) ∈ S)
    (u : (linearSubmonoidOfOneMem S h1)ˣ) :
    ∃ g : W ≃ₗ[K] W,
      (∀ w : W, g w = (u : linearSubmonoidOfOneMem S h1).1.unop w) ∧
        MulOpposite.op g.symm.toLinearMap ∈ S := by
  let uW : (Module.End K W)ᵐᵒᵖ := (u : linearSubmonoidOfOneMem S h1).1
  let vW : (Module.End K W)ᵐᵒᵖ := (↑u⁻¹ : linearSubmonoidOfOneMem S h1).1
  have huv : uW * vW = 1 := congrArg Subtype.val u.mul_inv
  have hvu : vW * uW = 1 := congrArg Subtype.val u.inv_mul
  have hbij : Function.Bijective uW.unop :=
    isUnit_moduleEndOp_iff_bijective.mp ⟨⟨uW, vW, huv, hvu⟩, MulOpposite.op_unop uW⟩
  let g : W ≃ₗ[K] W := LinearEquiv.ofBijective uW.unop hbij
  have hgs_op : MulOpposite.op g.symm.toLinearMap = vW := by
    refine MulOpposite.unop_injective (LinearMap.ext fun w ↦ g.injective ?_)
    change g (g.symm w) = uW.unop (vW.unop w)
    rw [g.apply_symm_apply]
    have h_pt := congrArg (fun γ : (Module.End K W)ᵐᵒᵖ ↦ γ.unop w) hvu
    simpa only [MulOpposite.unop_mul, mul_apply_eq_comp, LinearMap.comp_apply,
      MulOpposite.unop_one, one_apply_eq_self] using h_pt.symm
  exact ⟨g, fun _ ↦ rfl, hgs_op ▸ (↑u⁻¹ : linearSubmonoidOfOneMem S h1).2⟩

private lemma isUnitRegularElem_restrictLinearSubmonoid_mp {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (h1 : (1 : (Module.End K W)ᵐᵒᵖ) ∈ S)
    {f : restrictLinearSubmonoid W S h1} (hUR : IsUnitRegularElem f) :
    IsUnitRegularElem (restrictLinearMonoidHom h1 f) ∧
      LinearMap.range f.1.unop ⊓ W =
        Submodule.map W.subtype (LinearMap.range (restrictLinearMonoidHom h1 f).1.unop) ∧
      ∃ T_f : Submodule K V,
        (Setoid.ker f.1.unop).IsTransversal (T_f : Set V) ∧
          (Setoid.ker (restrictLinearMonoidHom h1 f).1.unop).IsTransversal
            ((T_f.comap W.subtype : Submodule K W) : Set W) ∧
          Module.rank K (V ⧸ (W ⊔ T_f)) =
            Module.rank K (V ⧸ (W ⊔ LinearMap.range f.1.unop)) := by
  let f₀ : Module.End K V := f.1.unop
  let fW : Module.End K W := (restrictLinearMonoidHom h1 f).1.unop
  have hreg_f : IsVonNeumannRegularElem (⟨f.1, f.2⟩ : restrictLinearSubsemigroup W S) := by
    obtain ⟨u, hu⟩ := hUR
    exact ⟨⟨u.1.1, u.1.2⟩, Subtype.ext (congrArg Subtype.val hu)⟩
  obtain ⟨u, hu⟩ := hUR
  obtain ⟨e, he_apply, heW, he_symmW⟩ := isUnit_restrictLinearSubmonoid_extract h1 u
  have hpt : ∀ x : V, f₀ (e (f₀ x)) = f₀ x := fun x ↦ by
    have h_pt := congrArg (fun γ : restrictLinearSubmonoid W S h1 ↦ γ.1.unop x) hu
    simpa only [f₀, he_apply, Submonoid.coe_mul, MulOpposite.unop_mul, mul_apply_eq_comp,
      LinearMap.comp_apply] using h_pt
  let T_f : Submodule K V := (LinearMap.range f₀).map e.toLinearMap
  have hTf : (Setoid.ker f₀).IsTransversal (T_f : Set V) := by
    rw [Setoid.isTransversal_ker_iff (f := f₀)]
    refine ⟨?_, Set.Subset.antisymm (Set.image_subset_range f₀ (T_f : Set V)) ?_⟩
    · rintro _ ⟨_, ⟨x₁, rfl⟩, rfl⟩ _ ⟨_, ⟨x₂, rfl⟩, rfl⟩ hfeq
      change f₀ (e (f₀ x₁)) = f₀ (e (f₀ x₂)) at hfeq
      rw [hpt x₁, hpt x₂] at hfeq
      exact congrArg e hfeq
    · rintro _ ⟨x, rfl⟩
      exact ⟨e (f₀ x), ⟨f₀ x, ⟨x, rfl⟩, rfl⟩, hpt x⟩
  have hTfW : (Setoid.ker fW).IsTransversal ((T_f.comap W.subtype : Submodule K W) : Set W) := by
    rw [Setoid.isTransversal_ker_iff (f := fW)]
    refine ⟨?_, Set.Subset.antisymm (Set.image_subset_range fW _) ?_⟩
    · intro w₁ hw₁ w₂ hw₂ hfeq
      exact Subtype.ext (((Setoid.isTransversal_ker_iff (f := f₀)).mp hTf).1
        hw₁ hw₂ (congrArg Subtype.val hfeq))
    · rintro _ ⟨w, rfl⟩
      have hef_mem : e (f₀ w.1) ∈ W :=
        heW (f₀ w.1) (map_mem_of_mem_restrictLinearSubsemigroup f.2 w.2)
      refine ⟨⟨e (f₀ w.1), hef_mem⟩, ⟨f₀ w.1, ⟨w.1, rfl⟩, rfl⟩, Subtype.ext (hpt w.1)⟩
  have hW_map : W.map e.toLinearMap = W := le_antisymm
    (by rintro _ ⟨w, hw, rfl⟩; exact heW w hw)
    (fun w hw ↦ ⟨e.symm w, he_symmW w hw, e.apply_symm_apply w⟩)
  have hsup_map : (W ⊔ LinearMap.range f₀).map e.toLinearMap = W ⊔ T_f := by
    rw [Submodule.map_sup, hW_map]
  have hquot : (V ⧸ (W ⊔ LinearMap.range f₀)) ≃ₗ[K] (V ⧸ (W ⊔ T_f)) :=
    Submodule.Quotient.equiv (W ⊔ LinearMap.range f₀) (W ⊔ T_f) e hsup_map
  exact ⟨IsUnitRegularElem.map (restrictLinearMonoidHom h1) ⟨u, hu⟩,
    (isVonNeumannRegularElem_restrictLinearSubsemigroup_iff.mp hreg_f).2,
    T_f, hTf, hTfW, hquot.rank_eq.symm⟩

private lemma isUnitRegularElem_restrictLinearSubmonoid_mpr {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (h1 : (1 : (Module.End K W)ᵐᵒᵖ) ∈ S)
    {f : restrictLinearSubmonoid W S h1}
    (hUR_W : IsUnitRegularElem (restrictLinearMonoidHom h1 f))
    (hrange : LinearMap.range f.1.unop ⊓ W =
      Submodule.map W.subtype (LinearMap.range (restrictLinearMonoidHom h1 f).1.unop))
    {T_f : Submodule K V} (hTf : (Setoid.ker f.1.unop).IsTransversal (T_f : Set V))
    (hTfW : (Setoid.ker (restrictLinearMonoidHom h1 f).1.unop).IsTransversal
      ((T_f.comap W.subtype : Submodule K W) : Set W))
    (hrank : Module.rank K (V ⧸ (W ⊔ T_f)) =
      Module.rank K (V ⧸ (W ⊔ LinearMap.range f.1.unop))) :
    IsUnitRegularElem f := by
  let f₀ : Module.End K V := f.1.unop
  let fW : Module.End K W := (restrictLinearMonoidHom h1 f).1.unop
  obtain ⟨u₀, hu₀⟩ := hUR_W
  obtain ⟨g₀, hg₀_apply, hg₀s_mem⟩ := isUnit_linearSubmonoidOfOneMem_extract h1 u₀
  have hg₀_pt : ∀ w : W, fW (g₀ (fW w)) = fW w := fun w ↦ by
    have h_pt := congrArg (fun γ : linearSubmonoidOfOneMem S h1 ↦ γ.1.unop w) hu₀
    simpa only [fW, hg₀_apply, Submonoid.coe_mul, MulOpposite.unop_mul, mul_apply_eq_comp,
      LinearMap.comp_apply] using h_pt
  have hTf_compl : IsCompl (LinearMap.ker f₀) T_f :=
    Setoid.isTransversal_ker_coe_iff_isCompl.mp hTf
  have hTfW_compl : IsCompl (LinearMap.ker fW) (T_f.comap W.subtype) :=
    Setoid.isTransversal_ker_coe_iff_isCompl.mp hTfW
  let R : Submodule K V := LinearMap.range f₀
  let eTR : T_f ≃ₗ[K] R := linearEquivRangeOfIsCompl hTf_compl
  let g₁ : R ≃ₗ[K] T_f := eTR.symm
  have hg₁_f : ∀ y : R, f₀ (g₁ y).1 = y.1 := fun y ↦
    apply_coe_linearEquivRangeOfIsCompl_symm hTf_compl y
  have hg₁_W : ∀ y : R, (g₁ y : V) ∈ W ↔ y.1 ∈ W := fun y ↦ by
    refine ⟨fun hyW ↦ ?_, fun hyW ↦ ?_⟩
    · rw [← hg₁_f y]; exact map_mem_of_mem_restrictLinearSubsemigroup f.2 hyW
    · have hy_mem : y.1 ∈ R ⊓ W := ⟨y.2, hyW⟩
      rw [hrange] at hy_mem
      obtain ⟨_, ⟨w, rfl⟩, hw_eq⟩ := Submodule.mem_map.mp hy_mem
      have hw_split : w ∈ LinearMap.ker fW ⊔ T_f.comap W.subtype := by
        rw [hTfW_compl.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨k, hk, t, ht, hkt⟩ := Submodule.mem_sup.mp hw_split
      have hft : f₀ t.1 = y.1 := by
        have hk0 : f₀ k.1 = 0 := by
          simpa only [f₀, fW, coe_unop_restrictLinearMonoidHom_apply, Submodule.coe_zero] using
            congrArg Subtype.val (LinearMap.mem_ker.mp hk)
        have hsum : f₀ k.1 + f₀ t.1 = f₀ w.1 := by
          rw [← map_add, show k.1 + t.1 = w.1 from congrArg Subtype.val hkt]
        rw [hk0, zero_add] at hsum
        exact hsum.trans (by
          simpa only [f₀, fW, Submodule.coe_subtype, coe_unop_restrictLinearMonoidHom_apply] using
            hw_eq)
      have hg₁_y : g₁ y = ⟨t.1, ht⟩ := eTR.symm_apply_eq.mpr (Subtype.ext hft).symm
      rw [hg₁_y]; exact t.2
  obtain ⟨M₃, N₃, e₃, hdisj_WM₃, hdisj_WN₃, hWM₃_eq, hWN₃_eq, he₃_f, hsplit⟩ :=
    exists_range_transversal_complements hTf_compl hg₁_W
  have hrank_MN : Module.rank K (V ⧸ (W ⊔ M₃)) = Module.rank K (V ⧸ (W ⊔ N₃)) :=
    (Submodule.quotEquivOfEq (W ⊔ M₃) (W ⊔ R) hWM₃_eq).rank_eq.trans
      (hrank.symm.trans (Submodule.quotEquivOfEq (W ⊔ T_f) (W ⊔ N₃) hWN₃_eq.symm).rank_eq)
  obtain ⟨g, hg_left, hg_right⟩ :=
    exists_linearEquiv_of_disjoint_rank_eq hdisj_WM₃ hdisj_WN₃ g₀ e₃ hrank_MN
  have hgW : ∀ w ∈ W, g w ∈ W := fun w hw ↦ by rw [hg_left ⟨w, hw⟩]; exact SetLike.coe_mem _
  have hg_symm_left : ∀ w : W, g.symm w.1 = (g₀.symm w : V) := fun w ↦
    g.injective (by rw [g.apply_symm_apply, hg_left (g₀.symm w), g₀.apply_symm_apply])
  have hg_symmW : ∀ w ∈ W, g.symm w ∈ W := fun w hw ↦ by
    rw [hg_symm_left ⟨w, hw⟩]; exact SetLike.coe_mem _
  have hgS : restrictModuleEndOp g.toLinearMap hgW ∈ S := by
    have heq : restrictModuleEndOp g.toLinearMap hgW = MulOpposite.op g₀.toLinearMap :=
      MulOpposite.unop_injective <| LinearMap.ext fun w ↦ Subtype.ext <| by
        simp only [unop_restrictModuleEndOp_apply, LinearEquiv.coe_coe, hg_left w]; rfl
    have hg₀_in : MulOpposite.op g₀.toLinearMap ∈ S := by
      have : MulOpposite.op g₀.toLinearMap = (u₀ : linearSubmonoidOfOneMem S h1).1 :=
        MulOpposite.unop_injective (LinearMap.ext fun w ↦ hg₀_apply w)
      exact this ▸ u₀.1.2
    exact heq ▸ hg₀_in
  have hg_symmS : restrictModuleEndOp g.symm.toLinearMap hg_symmW ∈ S := by
    have heq : restrictModuleEndOp g.symm.toLinearMap hg_symmW =
        MulOpposite.op g₀.symm.toLinearMap :=
      MulOpposite.unop_injective <| LinearMap.ext fun w ↦ Subtype.ext <| by
        simp only [unop_restrictModuleEndOp_apply, LinearEquiv.coe_coe, hg_symm_left w]; rfl
    exact heq ▸ hg₀s_mem
  let u : (restrictLinearSubmonoid W S h1)ˣ :=
    ⟨⟨MulOpposite.op g.toLinearMap, hgW, hgS⟩,
      ⟨MulOpposite.op g.symm.toLinearMap, hg_symmW, hg_symmS⟩,
      Subtype.ext (MulOpposite.unop_injective (LinearMap.ext fun x ↦ g.symm_apply_apply x)),
      Subtype.ext (MulOpposite.unop_injective (LinearMap.ext fun x ↦ g.apply_symm_apply x))⟩
  refine ⟨u, Subtype.ext <| MulOpposite.unop_injective <| LinearMap.ext fun x ↦ ?_⟩
  change f₀ (g (f₀ x)) = f₀ x
  obtain ⟨y₁, hy₁_mem, y₃, hy₃, hfx⟩ := hsplit x
  rw [hrange] at hy₁_mem
  obtain ⟨_, ⟨w, rfl⟩, hw_eq⟩ := Submodule.mem_map.mp hy₁_mem
  have h1_part : f₀ (g y₁) = y₁ := by
    have hw_eq' : f₀ w.1 = y₁ := by
      simpa only [f₀, fW, Submodule.coe_subtype, coe_unop_restrictLinearMonoidHom_apply] using hw_eq
    have hfw_val : (fW w : V) = f₀ w.1 := rfl
    rw [← hw_eq', ← hfw_val, hg_left (fW w)]
    exact congrArg Subtype.val (hg₀_pt w)
  have h3_part : f₀ (g y₃) = y₃ := by
    rw [hg_right ⟨y₃, hy₃⟩, he₃_f ⟨y₃, hy₃⟩]
  rw [hfx, map_add, map_add, h1_part, h3_part]

/-- Characterization of unit-regular elements in `restrictLinearSubmonoid W S h1`. -/
theorem isUnitRegularElem_restrictLinearSubmonoid_iff {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (h1 : (1 : (Module.End K W)ᵐᵒᵖ) ∈ S)
    {f : restrictLinearSubmonoid W S h1} :
    IsUnitRegularElem f ↔
      IsUnitRegularElem (restrictLinearMonoidHom h1 f) ∧
        LinearMap.range f.1.unop ⊓ W =
          Submodule.map W.subtype (LinearMap.range (restrictLinearMonoidHom h1 f).1.unop) ∧
        ∃ T_f : Submodule K V,
          (Setoid.ker f.1.unop).IsTransversal (T_f : Set V) ∧
            (Setoid.ker (restrictLinearMonoidHom h1 f).1.unop).IsTransversal
              ((T_f.comap W.subtype : Submodule K W) : Set W) ∧
            Module.rank K (V ⧸ (W ⊔ T_f)) =
              Module.rank K (V ⧸ (W ⊔ LinearMap.range f.1.unop)) :=
  ⟨isUnitRegularElem_restrictLinearSubmonoid_mp h1,
    fun ⟨hUR_W, hrange, _, hTf, hTfW, hrank⟩ ↦
      isUnitRegularElem_restrictLinearSubmonoid_mpr h1 hUR_W hrange hTf hTfW hrank⟩

/-- If `S` is a subgroup of `Aut(W)` and `V ⧸ W` is finite-dimensional over `K`, then
`restrictLinearSubmonoid W S h1` is a unit-regular monoid. -/
theorem isUnitRegular_restrictLinearSubmonoid_of_isAutSubgroup_of_finiteDimensional
    {W : Submodule K V} {S : Subsemigroup (Module.End K W)ᵐᵒᵖ}
    (h1 : (1 : (Module.End K W)ᵐᵒᵖ) ∈ S) (hS : IsAutSubgroup S)
    (hfin : FiniteDimensional K (V ⧸ W)) :
    IsUnitRegular (restrictLinearSubmonoid W S h1) := fun f ↦ by
  rw [isUnitRegularElem_restrictLinearSubmonoid_iff]
  have hUR_W : IsUnitRegularElem (restrictLinearMonoidHom h1 f) := hS.isUnitRegular _
  have hbij : Function.Bijective (restrictLinearMonoidHom h1 f).1.unop :=
    hS.bijective (restrictLinearMonoidHom h1 f).2
  have hW_le_range : W ≤ LinearMap.range f.1.unop := fun w hw ↦ by
    obtain ⟨u, hu⟩ := hbij.2 ⟨w, hw⟩
    exact ⟨u.1,
      by simpa only [coe_unop_restrictLinearMonoidHom_apply] using congrArg Subtype.val hu⟩
  have hrange : LinearMap.range f.1.unop ⊓ W =
      Submodule.map W.subtype (LinearMap.range (restrictLinearMonoidHom h1 f).1.unop) := by
    rw [inf_eq_right.mpr hW_le_range, LinearMap.range_eq_top.mpr hbij.2,
      Submodule.map_top, Submodule.range_subtype]
  obtain ⟨T_f, hTf_compl, hTfW_compl⟩ := exists_submodule_isCompl_ker_and_comap ⟨f.1, f.2⟩
  have hW_le_Tf : W ≤ T_f := fun w hw ↦ by
    have hkerW : LinearMap.ker (restrictLinearHom ⟨f.1, f.2⟩).1.unop = ⊥ :=
      LinearMap.ker_eq_bot.mpr hbij.1
    have htop : T_f.comap W.subtype = ⊤ := by
      simpa only [hkerW, bot_sup_eq] using hTfW_compl.sup_eq_top
    exact show (⟨w, hw⟩ : W) ∈ T_f.comap W.subtype by rw [htop]; exact Submodule.mem_top
  let f₀ : Module.End K V := f.1.unop
  let fbar : Module.End K (V ⧸ W) :=
    W.mapQ W f₀ (fun w hw ↦ map_mem_of_mem_restrictLinearSubsemigroup f.2 hw)
  let Tbar : Submodule K (V ⧸ W) := T_f.map W.mkQ
  let Rbar : Submodule K (V ⧸ W) := (LinearMap.range f₀).map W.mkQ
  have hmap_Tbar : Tbar.map fbar = Rbar := by
    ext z; simp only [Tbar, Rbar, Submodule.mem_map, Submodule.mkQ_apply, LinearMap.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨f₀ t, ⟨t, rfl⟩, by simp only [fbar, Submodule.mapQ_apply]⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨k, hk, t, ht, hkt⟩ := Submodule.mem_sup.mp
        (show x ∈ LinearMap.ker f₀ ⊔ T_f by rw [hTf_compl.sup_eq_top]; exact Submodule.mem_top)
      have hft : f₀ t = f₀ x := by rw [← hkt, map_add, LinearMap.mem_ker.mp hk, zero_add]
      exact ⟨W.mkQ t, ⟨t, ht, rfl⟩,
        by simp only [fbar, Submodule.mkQ_apply, Submodule.mapQ_apply, hft]⟩
  have hinj_Tbar : Set.InjOn fbar (Tbar : Set (V ⧸ W)) := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hfeq
    have hdiff : f₀ (t₁ - t₂) ∈ W := (Submodule.Quotient.mk_eq_zero W).mp <| by
      simpa only [fbar, Submodule.mkQ_apply, Submodule.mapQ_apply, map_sub,
        Submodule.Quotient.mk_sub] using sub_eq_zero.mpr hfeq
    obtain ⟨w, hw⟩ := hbij.2 ⟨f₀ (t₁ - t₂), hdiff⟩
    have hw_eq : f₀ w.1 = f₀ (t₁ - t₂) := by
      simpa only [coe_unop_restrictLinearMonoidHom_apply] using congrArg Subtype.val hw
    have hker : (t₁ - t₂) - w.1 ∈ LinearMap.ker f₀ := by
      rw [LinearMap.mem_ker, map_sub, hw_eq, sub_self]
    have hbot : (t₁ - t₂) - w.1 ∈ LinearMap.ker f₀ ⊓ T_f :=
      ⟨hker, T_f.sub_mem (T_f.sub_mem ht₁ ht₂) (hW_le_Tf w.2)⟩
    rw [hTf_compl.inf_eq_bot, Submodule.mem_bot] at hbot
    exact (Submodule.Quotient.eq W).mpr (by rw [sub_eq_zero.mp hbot]; exact w.2)
  let e_TRbar : Tbar ≃ₗ[K] Rbar :=
    LinearEquiv.ofBijective ((fbar.domRestrict Tbar).codRestrict Rbar fun x ↦ by
      rw [← hmap_Tbar]; exact ⟨x.1, x.2, rfl⟩)
      ⟨fun x y h ↦ Subtype.ext (hinj_Tbar x.2 y.2 (congrArg Subtype.val h)), fun y ↦ by
        have hy_mem : y.1 ∈ Tbar.map fbar := by rw [hmap_Tbar]; exact y.2
        obtain ⟨x, hx, hfx⟩ := Submodule.mem_map.mp hy_mem
        exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩
  have hsum1 : Module.rank K Tbar + Module.rank K ((V ⧸ W) ⧸ Tbar) = Module.rank K (V ⧸ W) := by
    rw [add_comm]; exact Submodule.rank_quotient_add_rank Tbar
  have hsum2 : Module.rank K Rbar + Module.rank K ((V ⧸ W) ⧸ Rbar) = Module.rank K (V ⧸ W) := by
    rw [add_comm]; exact Submodule.rank_quotient_add_rank Rbar
  have hlt : Module.rank K Tbar < Cardinal.aleph0 :=
    lt_of_le_of_lt (Submodule.rank_le Tbar) (Module.rank_lt_aleph0 K (V ⧸ W))
  have hrank_quot_bar : Module.rank K ((V ⧸ W) ⧸ Tbar) = Module.rank K ((V ⧸ W) ⧸ Rbar) :=
    Cardinal.eq_of_add_eq_add_left (hsum1.trans (e_TRbar.rank_eq ▸ hsum2).symm) hlt
  refine ⟨hUR_W, hrange, T_f,
    Setoid.isTransversal_ker_coe_iff_isCompl.mpr hTf_compl,
    Setoid.isTransversal_ker_coe_iff_isCompl.mpr hTfW_compl, ?_⟩
  exact (Submodule.quotientQuotientEquivQuotientSup W T_f).symm.rank_eq.trans
    (hrank_quot_bar.trans
      (Submodule.quotientQuotientEquivQuotientSup W (LinearMap.range f₀)).rank_eq)

/-- Characterization of when `restrictLinearSubmonoid W S h1` is a unit-regular monoid.
-/
theorem isUnitRegular_restrictLinearSubmonoid_iff {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (h1 : (1 : (Module.End K W)ᵐᵒᵖ) ∈ S) :
    IsUnitRegular (restrictLinearSubmonoid W S h1) ↔
      (IsAutSubgroup S ∧ FiniteDimensional K (V ⧸ W)) ∨
        (IsUnitRegular (linearSubmonoidOfOneMem S h1) ∧ W = ⊤) := by
  refine ⟨fun hUR ↦ ?_, ?_⟩
  · have hUR_S : IsUnitRegular (linearSubmonoidOfOneMem S h1) :=
      IsUnitRegular.of_surjective hUR (restrictLinearMonoidHom h1)
        (restrictLinearMonoidHom_surjective h1)
    by_cases hW : W = ⊤
    · exact Or.inr ⟨hUR_S, hW⟩
    · have hreg : IsRegular (restrictLinearSubsemigroup W S) := fun f ↦ by
        obtain ⟨g, hg⟩ := hUR.isRegular ⟨f.1, f.2⟩
        exact ⟨⟨g.1, g.2⟩, Subtype.ext (congrArg Subtype.val hg)⟩
      have hAut : IsAutSubgroup S :=
        ((isRegular_restrictLinearSubsemigroup_iff ⟨1, h1⟩).mp hreg).resolve_right fun h ↦ hW h.2
      refine Or.inl ⟨hAut, ?_⟩
      by_contra hinf
      obtain ⟨ψ, hψ_inj, hψ_nsurj⟩ :=
        exists_injective_not_surjective_moduleEnd (K := K) (V := V ⧸ W) hinf
      obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl W
      let eQ : (V ⧸ W) ≃ₗ[K] Q := W.quotientEquivOfIsCompl Q hQ
      let ψQ : Module.End K Q := eQ.toLinearMap ∘ₗ ψ ∘ₗ eQ.symm.toLinearMap
      have hψQ_inj : Function.Injective ψQ := eQ.injective.comp (hψ_inj.comp eQ.symm.injective)
      have hψQ_nsurj : ¬ Function.Surjective ψQ := fun hsurj ↦ hψ_nsurj fun y ↦ by
        obtain ⟨q, hq⟩ := hsurj (eQ y)
        exact ⟨eQ.symm q, eQ.injective (by
          simpa only [ψQ, LinearMap.comp_apply, LinearEquiv.coe_coe,
            LinearEquiv.apply_symm_apply] using hq)⟩
      let f : Module.End K V :=
        (W.subtype.coprod (Q.subtype ∘ₗ ψQ)) ∘ₗ (W.prodEquivOfIsCompl Q hQ).symm.toLinearMap
      have hf_left : ∀ w : W, f w.1 = w.1 := fun w ↦ by
        simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe,
          Submodule.prodEquivOfIsCompl_symm_apply_left W Q hQ w, LinearMap.coprod_apply,
          Submodule.coe_subtype, map_zero, add_zero]
      have hf_right : ∀ q : Q, f q.1 = (ψQ q : V) := fun q ↦ by
        simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe,
          Submodule.prodEquivOfIsCompl_symm_apply_right W Q hQ q, LinearMap.coprod_apply,
          Submodule.coe_subtype, map_zero, zero_add]
      have hfW : ∀ w ∈ W, f w ∈ W := fun w hw ↦ by rw [hf_left ⟨w, hw⟩]; exact hw
      have heq : restrictModuleEndOp f hfW = 1 := MulOpposite.unop_injective <|
        LinearMap.ext fun w ↦ Subtype.ext <| by
          simp only [unop_restrictModuleEndOp_apply, hf_left w, MulOpposite.unop_one]; rfl
      have hUR_f : IsUnitRegularElem (MulOpposite.op f) :=
        (hUR ⟨MulOpposite.op f, hfW, heq ▸ h1⟩).map (restrictLinearSubmonoid W S h1).subtype
      have hrank := isUnitRegularElem_moduleEndOp_iff_rank_ker_eq_rank_quot.mp hUR_f
      have hf_inj : Function.Injective f := (LinearMap.ker_eq_bot).mp <| by
        rw [Submodule.eq_bot_iff]; intro v hv
        obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.mp
          (show v ∈ W ⊔ Q by rw [hQ.sup_eq_top]; exact Submodule.mem_top)
        have hf_sum : w + (ψQ ⟨q, hq⟩ : V) = 0 := by
          have hv' : f (w + q) = 0 := LinearMap.mem_ker.mp hv
          rwa [map_add, hf_left ⟨w, hw⟩, hf_right ⟨q, hq⟩] at hv'
        have hmem : w ∈ W ⊓ Q :=
          ⟨hw, by rw [eq_neg_of_add_eq_zero_left hf_sum]; exact Q.neg_mem (SetLike.coe_mem _)⟩
        rw [hQ.inf_eq_bot, Submodule.mem_bot] at hmem; subst hmem; rw [zero_add] at hf_sum ⊢
        exact congrArg Subtype.val (hψQ_inj ((Subtype.ext hf_sum).trans (map_zero ψQ).symm))
      have hzero : Module.rank K (V ⧸ LinearMap.range f) = 0 := by
        rw [← hrank, LinearMap.ker_eq_bot.mpr hf_inj]; exact rank_bot K V
      have htop : LinearMap.range f = ⊤ :=
        Submodule.Quotient.subsingleton_iff.mp (rank_zero_iff.mp hzero)
      apply hψQ_nsurj; intro q₀
      obtain ⟨v, hv⟩ := show (q₀ : V) ∈ LinearMap.range f from htop ▸ Submodule.mem_top
      obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.mp
        (show v ∈ W ⊔ Q by rw [hQ.sup_eq_top]; exact Submodule.mem_top)
      have hdiff : (q₀ : V) - (ψQ ⟨q, hq⟩ : V) ∈ W ⊓ Q := by
        refine ⟨?_, Q.sub_mem q₀.2 (SetLike.coe_mem _)⟩
        have hf_val : w + (ψQ ⟨q, hq⟩ : V) = q₀.1 := by
          rwa [map_add, hf_left ⟨w, hw⟩, hf_right ⟨q, hq⟩] at hv
        rw [sub_eq_of_eq_add hf_val.symm]; exact hw
      rw [hQ.inf_eq_bot, Submodule.mem_bot] at hdiff
      exact ⟨⟨q, hq⟩, Subtype.ext (sub_eq_zero.mp hdiff).symm⟩
  · rintro (⟨hAut, hfin⟩ | ⟨hUR_S, hW⟩)
    · exact isUnitRegular_restrictLinearSubmonoid_of_isAutSubgroup_of_finiteDimensional h1 hAut hfin
    · exact (restrictLinearSubmonoidEquivOfEqTop hW S h1).isUnitRegular_iff.mpr hUR_S

end UnitRegularityCharacterization

section LinearRegularityWitnesses

/-- On `Fin 3 → ℝ` with proper subspace `fin3Plane` and `S = autSubsemigroup ℝ fin3Plane`,
`restrictLinearSubsemigroup` is regular and `restrictLinearSubmonoid` is unit-regular. -/
theorem isUnitRegular_restrictLinearSubmonoid_fin3Plane :
    IsRegular (restrictLinearSubsemigroup fin3Plane (autSubsemigroup ℝ fin3Plane)) ∧
      IsUnitRegular (restrictLinearSubmonoid fin3Plane (autSubsemigroup ℝ fin3Plane)
        one_mem_autSubsemigroup) :=
  ⟨isRegular_restrictLinearSubsemigroup_of_isAutSubgroup isAutSubgroup_autSubsemigroup,
    isUnitRegular_restrictLinearSubmonoid_of_isAutSubgroup_of_finiteDimensional
      one_mem_autSubsemigroup isAutSubgroup_autSubsemigroup inferInstance⟩

/-- 1-dimensional line spanned by `Finsupp.single 0 1` in `ℕ →₀ ℝ`. -/
noncomputable def finsuppLine : Submodule ℝ (ℕ →₀ ℝ) :=
  Submodule.span ℝ {Finsupp.single 0 (1 : ℝ)}

lemma finsuppLine_def : finsuppLine = Submodule.span ℝ {Finsupp.single 0 (1 : ℝ)} := rfl

/-- `finsuppLine` is a nontrivial proper subspace of `ℕ →₀ ℝ` with infinite-dimensional
quotient. -/
theorem finsuppLine_properties :
    finsuppLine ≠ ⊥ ∧ finsuppLine ≠ ⊤ ∧ ¬ FiniteDimensional ℝ ((ℕ →₀ ℝ) ⧸ finsuppLine) := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_, fun hfin_quot ↦ ?_⟩
  · have hmem : Finsupp.single 0 (1 : ℝ) ∈ (⊥ : Submodule ℝ (ℕ →₀ ℝ)) :=
      hbot ▸ Submodule.subset_span (Set.mem_singleton _)
    rw [Submodule.mem_bot] at hmem
    have h0 := congrArg (fun f : ℕ →₀ ℝ ↦ f 0) hmem
    simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply, one_ne_zero] at h0
  · have hmem : Finsupp.single 1 (1 : ℝ) ∈ finsuppLine := htop ▸ Submodule.mem_top
    rw [finsuppLine_def, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h1 := congrArg (fun f : ℕ →₀ ℝ ↦ f 1) hc
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
      show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, mul_zero, zero_ne_one] at h1
  · have hfin_line : FiniteDimensional ℝ finsuppLine :=
      FiniteDimensional.span_singleton ℝ (Finsupp.single 0 (1 : ℝ))
    have hlt : Module.rank ℝ (ℕ →₀ ℝ) < Cardinal.aleph0 := by
      rw [← Submodule.rank_quotient_add_rank finsuppLine]
      exact Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 ℝ ((ℕ →₀ ℝ) ⧸ finsuppLine))
        (Module.rank_lt_aleph0 ℝ finsuppLine)
    exact not_isUnitRegular_moduleEndOp_finsupp
      (isUnitRegular_moduleEndOp_iff_finiteDimensional.mpr (Module.rank_lt_aleph0_iff.mp hlt))

/-- On `ℕ →₀ ℝ` with `finsuppLine` and `S = autSubsemigroup ℝ finsuppLine`,
`restrictLinearSubsemigroup` is regular while `restrictLinearSubmonoid` is not unit-regular. -/
theorem isRegular_and_not_isUnitRegular_finsuppLine :
    IsRegular (restrictLinearSubsemigroup finsuppLine (autSubsemigroup ℝ finsuppLine)) ∧
      ¬ IsUnitRegular (restrictLinearSubmonoid finsuppLine (autSubsemigroup ℝ finsuppLine)
        one_mem_autSubsemigroup) := by
  refine ⟨isRegular_restrictLinearSubsemigroup_of_isAutSubgroup isAutSubgroup_autSubsemigroup,
    fun hUR ↦ ?_⟩
  rw [isUnitRegular_restrictLinearSubmonoid_iff] at hUR
  rcases hUR with ⟨_, hfin_quot⟩ | ⟨_, htop⟩
  · exact finsuppLine_properties.2.2 hfin_quot
  · exact finsuppLine_properties.2.1 htop

/-- On `fin3Plane` with `S = ⊤` (all endomorphisms of `fin3Plane`), `S` is not a subgroup of
`Aut(fin3Plane)`, so `restrictLinearSubsemigroup fin3Plane ⊤` is not regular. -/
theorem not_isRegular_restrictLinearSubsemigroup_fin3Plane_top :
    ¬ IsAutSubgroup (⊤ : Subsemigroup (Module.End ℝ fin3Plane)ᵐᵒᵖ) ∧
      ¬ IsRegular (restrictLinearSubsemigroup fin3Plane
        (⊤ : Subsemigroup (Module.End ℝ fin3Plane)ᵐᵒᵖ)) := by
  have hnot_aut : ¬ IsAutSubgroup (⊤ : Subsemigroup (Module.End ℝ fin3Plane)ᵐᵒᵖ) := fun hAut ↦ by
    have h0_unit : IsUnit (0 : (Module.End ℝ fin3Plane)ᵐᵒᵖ) := hAut.isUnit (Subsemigroup.mem_top _)
    have hbij : Function.Bijective (0 : Module.End ℝ fin3Plane) :=
      isUnit_moduleEndOp_iff_bijective.mp
        (by simpa only [MulOpposite.op_zero] using h0_unit)
    let e₀ : fin3Plane := ⟨fun i : Fin 3 ↦ if i = 0 then 1 else 0, by
      simp only [mem_fin3Plane_iff, Fin.reduceEq, ↓reduceIte]⟩
    have he0 : e₀ = 0 := hbij.1 (by simp only [LinearMap.zero_apply])
    have h0 := congrFun (congrArg Subtype.val he0) 0
    simp only [e₀, ZeroMemClass.coe_zero, Pi.zero_apply, ↓reduceIte, one_ne_zero] at h0
  refine ⟨hnot_aut, fun hreg ↦ ?_⟩
  rw [isRegular_restrictLinearSubsemigroup_iff ⟨1, Subsemigroup.mem_top _⟩] at hreg
  rcases hreg with hAut | ⟨_, htop⟩
  · exact hnot_aut hAut
  · exact fin3Plane_ne_bot_and_ne_top.2 htop

end LinearRegularityWitnesses

end Papers.arxiv_2303_03861
