module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahem Yakzan Hasan, Rudra Narayan Padhan,
   "Finite-dimensional nilpotent Lie superalgebras of class two and skew-supersymmetric bilinear
   maps", arXiv:2303.15088, https://arxiv.org/abs/2303.15088. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.15088/README.md.
-/

public import Papers.arxiv_2303_15088.CentralSumRankTwoSSKE

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Central Sums of Rank-Two Generalized Heisenberg Lie Superalgebras: Final Theorem

Formalization of the Final Theorem (`main.tex:1170–1187`) of Ibrahem Yakzan Hasan and Rudra
Narayan Padhan, "Finite-dimensional nilpotent Lie superalgebras of class two and
skew-supersymmetric bilinear maps" (`arXiv:2303.15088`), together with unconditional non-vacuity
witnesses, building on `\label{lem3.15}` and `\label{the3.20}` in
`Papers.«arxiv-2303.15088».CentralSumRankTwoSSKE`:

- `final_theorem_centralSum_rank_two_part1`, `final_theorem_centralSum_rank_two_part2`,
  `final_theorem_centralSum_rank_two_part3`, and `final_theorem_centralSum_rank_two`: the three
  rank combinations `(2, 2)`, `(1, 1)`, and `(2, 1)` for central sums of rank-`2` generalized
  Heisenberg Lie superalgebras (`main.tex:1170–1187`).
- `nonvacuity_centralSum_rank_two` and `nonvacuity_centralSum_rank_two_concrete`: unconditional
  non-vacuity witnesses inhabiting all hypotheses of `the3_20` and
  `final_theorem_centralSum_rank_two`.
-/

public section

namespace Papers.arxiv_2303_15088

open Superalgebra
open LieSuperalgebra hiding Module Subalgebra Equiv

universe u

/-! ### Private Helpers -/

private lemma map_units_smul {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (f : M →ₗ[F] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma bracket_eq_zero_of_mem_center_left {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {x : L} (hx : x ∈ centerSubmodule ℒ) (y : L) : bracket ℒ x y = 0 :=
  (mem_centerSubmodule_iff ℒ).mp hx y

private lemma bracket_eq_zero_of_mem_center_right {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (x : L) {y : L} (hy : y ∈ centerSubmodule ℒ) : bracket ℒ x y = 0 := by
  have hhom : ∀ {i j : ZMod 2} {a b : L},
      a ∈ ℒ i → b ∈ ℒ j → b ∈ centerSubmodule ℒ → bracket ℒ a b = 0 :=
    fun {i j a b} ha hb hbZ ↦ by
      rw [bracket_skew ha hb, (mem_centerSubmodule_iff ℒ).mp hbZ a, smul_zero, neg_zero]
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem ℒ 0 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 0 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy)]
  simp

private lemma isGradedSubmodule_map_subtype {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    {S : Submodule R L} (hS : IsGradedSubmodule ℒ S) {T : Submodule R ↥S}
    (hT : let _ := decompositionSubGrading ℒ hS; IsGradedSubmodule (subGrading ℒ S) T) :
    IsGradedSubmodule ℒ (T.map S.subtype) := by
  let _ := decompositionSubGrading ℒ hS
  rintro i _ ⟨x, hx, rfl⟩
  rw [Submodule.coe_subtype, ← coe_proj_subGrading ℒ i x]
  exact ⟨proj (subGrading ℒ S) i x, hT i x hx, rfl⟩

private lemma isHomogeneous_symm_of_isHomogeneous {F M N : Type*} [Field F]
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    {ℳ : ZMod 2 → Submodule F M} {𝒩 : ZMod 2 → Submodule F N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    (e : M ≃ₗ[F] N) (he : ∀ (i : ZMod 2) (x : M), x ∈ ℳ i → e x ∈ 𝒩 i) :
    ∀ (i : ZMod 2) (y : N), y ∈ 𝒩 i → e.symm y ∈ ℳ i := by
  intro i y hy
  have hsum : proj ℳ i (e.symm y) + proj ℳ (i + 1) (e.symm y) = e.symm y := by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [zero_add]; exact proj_zero_add_proj_one ℳ (e.symm y)
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, add_comm]
      exact proj_zero_add_proj_one ℳ (e.symm y)
  have hproj : proj ℳ (i + 1) (e.symm y) = 0 := by
    apply e.injective
    have hmem1 : e (proj ℳ (i + 1) (e.symm y)) ∈ 𝒩 (i + 1) :=
      he (i + 1) _ (proj_mem ℳ (i + 1) (e.symm y))
    have hmem2 : e (proj ℳ (i + 1) (e.symm y)) ∈ 𝒩 i := by
      have heq : e (proj ℳ (i + 1) (e.symm y)) = y - e (proj ℳ i (e.symm y)) := by
        rw [eq_sub_of_add_eq' hsum, map_sub, e.apply_symm_apply]
      rw [heq]
      exact Submodule.sub_mem _ hy (he i _ (proj_mem ℳ i (e.symm y)))
    rw [map_zero]
    exact eq_zero_of_mem_of_mem_add_one 𝒩 hmem2 hmem1
  rw [← hsum, hproj, add_zero]
  exact proj_mem ℳ i (e.symm y)

private lemma map_sskeEpicenter_le_of_maps {F : Type u} [Field F] {A B : SSKEObj.{u} F}
    (eV : A.V →ₗ[F] B.V) (eW : A.W →ₗ[F] B.W)
    (hgr : ∀ {i : ZMod 2} {a : A.V}, a ∈ A.𝒱 i → eV a ∈ B.𝒱 i)
    (hsurj : ∀ (k : ZMod 2) (u : B.V), u ∈ B.𝒱 k → ∃ a ∈ A.𝒱 k, eV a = u)
    (hf : ∀ a b : A.V, eW (A.f a b) = B.f (eV a) (eV b)) :
    (sskeEpicenter A).map eW ≤ sskeEpicenter B := by
  have hη : jacobiatorSubmodule A ≤ (jacobiatorSubmodule B).comap (TensorProduct.map eV eW) :=
    (jacobiatorSubmodule_le_iff A).mpr fun i j k a b c ha hb hc ↦ by
      change TensorProduct.map eV eW _ ∈ jacobiatorSubmodule B
      simp only [map_add, map_units_smul, TensorProduct.map_tmul, hf]
      exact jacobiatorGen_mem_jacobiatorSubmodule B (hgr ha) (hgr hb) (hgr hc)
  rintro _ ⟨w, hw, rfl⟩
  refine (mem_sskeEpicenter_iff B).mpr fun k u hu ↦ ?_
  rcases hsurj k u hu with ⟨a, ha, rfl⟩
  exact hη ((mem_sskeEpicenter_iff A).mp hw k a ha)

private lemma map_sskeEpicenter_eq_of_equivs {F : Type u} [Field F] {A B : SSKEObj.{u} F}
    (eV : A.V ≃ₗ[F] B.V) (eW : A.W ≃ₗ[F] B.W)
    (hgr : ∀ (i : ZMod 2) (a : A.V), a ∈ A.𝒱 i → eV a ∈ B.𝒱 i)
    (hf : ∀ a b : A.V, eW (A.f a b) = B.f (eV a) (eV b)) :
    (sskeEpicenter A).map eW.toLinearMap = sskeEpicenter B := by
  have hfwd : (sskeEpicenter A).map eW.toLinearMap ≤ sskeEpicenter B :=
    map_sskeEpicenter_le_of_maps eV.toLinearMap eW.toLinearMap (fun ha ↦ hgr _ _ ha)
      (fun k u hu ↦ ⟨eV.symm u, isHomogeneous_symm_of_isHomogeneous eV hgr k u hu,
        eV.apply_symm_apply u⟩) hf
  have hbwd : (sskeEpicenter B).map eW.symm.toLinearMap ≤ sskeEpicenter A :=
    map_sskeEpicenter_le_of_maps eV.symm.toLinearMap eW.symm.toLinearMap
      (fun hu ↦ isHomogeneous_symm_of_isHomogeneous eV hgr _ _ hu)
      (fun k a ha ↦ ⟨eV a, hgr k a ha, eV.symm_apply_apply a⟩)
      (fun u v ↦ eW.injective <| by
        change eW (eW.symm (B.f u v)) = eW (A.f (eV.symm u) (eV.symm v))
        rw [eW.apply_symm_apply, hf, eV.apply_symm_apply, eV.apply_symm_apply])
  refine le_antisymm hfwd fun w hw ↦ ?_
  exact ⟨eW.symm w, hbwd ⟨w, hw, rfl⟩, eW.apply_symm_apply w⟩

/-! ### Final Theorem (`main.tex:1170–1187`) and Non-Vacuity Witnesses -/

section FinalTheorem

private def sn2ObjOfGeneralizedHeisenberg {F : Type u} [Field F]
    {L : Type u} [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hGH : IsGeneralizedHeisenberg ℒ) (hdim : Module.finrank F (derivedSubmodule ℒ) = 2) :
    SN2Obj.{u} F where
  carrier := L
  addCommGroup := inferInstance
  module := inferInstance
  finiteDimensional := inferInstance
  grading := ℒ
  decomposition := inferInstance
  lieSuperalgebra := inferInstance
  isNilpotentOfClassTwo := (isNilpotentOfClassTwo_iff ℒ).mpr ⟨fun hbot ↦ by
    have h0 : Module.finrank F (derivedSubmodule ℒ) = 0 := by rw [hbot, finrank_bot]
    omega, le_of_eq ((isGeneralizedHeisenberg_iff ℒ).mp hGH).2.symm⟩

private lemma not_le_center_of_finrank_derived_pos {F : Type u} [Field F]
    {L : Type u} [AddCommGroup L] [Module F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    {S : Submodule F L} (hS : IsGradedSubmodule ℒ S)
    (hbr : ∀ x ∈ S, ∀ y ∈ S, bracket ℒ x y ∈ S)
    (hpos :
      let _ := decompositionSubGrading ℒ hS
      let _ := LieSuperalgebra.subalgebra ℒ hS hbr
      0 < Module.finrank F (derivedSubmodule (subGrading ℒ S))) :
    ¬ S ≤ centerSubmodule ℒ := by
  let _ := decompositionSubGrading ℒ hS
  let _ := LieSuperalgebra.subalgebra ℒ hS hbr
  intro hle
  have hbot : derivedSubmodule (subGrading ℒ S) = ⊥ :=
    eq_bot_iff.mpr ((derivedSubmodule_le_iff _).mpr fun x y ↦
      (Submodule.mem_bot F).mpr (Subtype.ext ((mem_centerSubmodule_iff ℒ).mp (hle x.2) y.1)))
  have h0 : Module.finrank F (derivedSubmodule (subGrading ℒ S)) = 0 := by rw [hbot, finrank_bot]
  omega

private lemma not_le_center_pair_of_finrank_derived_pos {F : Type u} [Field F]
    {L : Type u} [AddCommGroup L] [Module F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    {H K : Submodule F L} (hHK : IsCentralSum ℒ H K)
    (hH_pos :
      let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_left
      let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_left hHK.bracket_mem_left
      0 < Module.finrank F (derivedSubmodule (subGrading ℒ H)))
    (hK_pos :
      let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_right
      let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_right hHK.bracket_mem_right
      0 < Module.finrank F (derivedSubmodule (subGrading ℒ K))) :
    ¬ H ≤ centerSubmodule ℒ ∧ ¬ K ≤ centerSubmodule ℒ :=
  ⟨not_le_center_of_finrank_derived_pos hHK.isGradedSubmodule_left hHK.bracket_mem_left hH_pos,
   not_le_center_of_finrank_derived_pos hHK.isGradedSubmodule_right hHK.bracket_mem_right hK_pos⟩

private lemma finrank_map_comap_subtype_derived {F : Type u} [Field F]
    {L : Type u} [AddCommGroup L] [Module F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    {S : Submodule F L} (hS : IsGradedSubmodule ℒ S)
    (hbr : ∀ x ∈ S, ∀ y ∈ S, bracket ℒ x y ∈ S) :
    let _ := decompositionSubGrading ℒ hS
    let _ := LieSuperalgebra.subalgebra ℒ hS hbr
    Module.finrank F
      (((derivedSubmodule (subGrading ℒ S)).map S.subtype).comap
        (derivedSubmodule ℒ).subtype) =
      Module.finrank F (derivedSubmodule (subGrading ℒ S)) := by
  let _ := decompositionSubGrading ℒ hS
  let _ := LieSuperalgebra.subalgebra ℒ hS hbr
  let W_S := ((derivedSubmodule (subGrading ℒ S)).map S.subtype).comap
    (derivedSubmodule ℒ).subtype
  have hle : (derivedSubmodule (subGrading ℒ S)).map S.subtype ≤ derivedSubmodule ℒ :=
    map_subtype_derivedSubmodule_le ℒ hS hbr
  have hmap : W_S.map (derivedSubmodule ℒ).subtype =
      (derivedSubmodule (subGrading ℒ S)).map S.subtype := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hle]
  have h1 := (Submodule.equivMapOfInjective (derivedSubmodule ℒ).subtype
    (Submodule.subtype_injective _) W_S).finrank_eq
  have h2 := (Submodule.equivMapOfInjective S.subtype
    (Submodule.subtype_injective _) (derivedSubmodule (subGrading ℒ S))).finrank_eq
  rw [hmap] at h1
  exact h1.trans h2.symm

private lemma finrank_subGrading_derived_eq_finrank_W_inf {F : Type u} [Field F]
    {L : Type u} [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hGH : IsGeneralizedHeisenberg ℒ) (hdim : Module.finrank F (derivedSubmodule ℒ) = 2)
    {S : Submodule F L} (hS : IsGradedSubmodule ℒ S)
    (hbr : ∀ x ∈ S, ∀ y ∈ S, bracket ℒ x y ∈ S)
    (W_S : Submodule F ↥(derivedSubmodule ℒ))
    (hW_S :
      let _ := decompositionSubGrading ℒ hS
      let _ := LieSuperalgebra.subalgebra ℒ hS hbr
      W_S = ((derivedSubmodule (subGrading ℒ S)).map S.subtype).comap
        (derivedSubmodule ℒ).subtype)
    (i : ZMod 2) :
    let _ := decompositionSubGrading ℒ hS
    let _ := LieSuperalgebra.subalgebra ℒ hS hbr
    let L_obj := sn2ObjOfGeneralizedHeisenberg hGH hdim
    Module.finrank F (subGrading (subGrading ℒ S) (derivedSubmodule (subGrading ℒ S)) i) =
      Module.finrank F ↥((toSSKEObj L_obj).𝒲 i ⊓ W_S) := by
  let _ := decompositionSubGrading ℒ hS
  let _ := LieSuperalgebra.subalgebra ℒ hS hbr
  let L_obj := sn2ObjOfGeneralizedHeisenberg hGH hdim
  have hle : (derivedSubmodule (subGrading ℒ S)).map S.subtype ≤ derivedSubmodule ℒ :=
    map_subtype_derivedSubmodule_le ℒ hS hbr
  let T : Submodule F ↥(derivedSubmodule ℒ) := subGrading ℒ (derivedSubmodule ℒ) i ⊓ W_S
  let f : ↥(subGrading (subGrading ℒ S) (derivedSubmodule (subGrading ℒ S)) i) →ₗ[F] ↥T :=
    { toFun := fun d ↦
        ⟨⟨(d : L), hle ⟨d.1, d.1.2, rfl⟩⟩, d.2,
          (SetLike.ext_iff.mp hW_S ⟨(d : L), hle ⟨d.1, d.1.2, rfl⟩⟩).mpr
            (Submodule.mem_comap.mpr ⟨d.1, d.1.2, rfl⟩)⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
  have hbij : Function.Bijective f := by
    refine ⟨fun d₁ d₂ h ↦ Subtype.ext (Subtype.ext (Subtype.ext
      (congrArg (fun z : ↥T ↦ (z.1 : L)) h))), fun w ↦ ?_⟩
    have hw : (w.1 : L) ∈ (derivedSubmodule (subGrading ℒ S)).map S.subtype :=
      Submodule.mem_comap.mp ((SetLike.ext_iff.mp hW_S w.1).mp w.2.2)
    rcases hw with ⟨d, hd, hdw⟩
    refine ⟨⟨⟨d, hd⟩, by change (S.subtype d : L) ∈ ℒ i; rw [hdw]; exact w.2.1⟩,
      Subtype.ext (Subtype.ext hdw)⟩
  exact (LinearEquiv.ofBijective f hbij).finrank_eq

private lemma epicenter_summand_eq_map_sskeEpicenter
    {F : Type u} [Field F] [NeZero (2 : F)]
    {L : Type u} [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hGH : IsGeneralizedHeisenberg ℒ) (hdim : Module.finrank F (derivedSubmodule ℒ) = 2)
    {H K : Submodule F L} (hHK : IsCentralSum ℒ H K)
    (hH_dim :
      let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_left
      let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_left hHK.bracket_mem_left
      Module.finrank F (derivedSubmodule (subGrading ℒ H)) = 1)
    (hK_dim :
      let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_right
      let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_right hHK.bracket_mem_right
      Module.finrank F (derivedSubmodule (subGrading ℒ K)) = 1)
    (A_S : SSKEObj.{u} F)
    (V_S : Submodule F (toSSKEObj (sn2ObjOfGeneralizedHeisenberg hGH hdim)).V)
    (W_S : Submodule F (toSSKEObj (sn2ObjOfGeneralizedHeisenberg hGH hdim)).W)
    (hV_S : V_S = H.map (derivedSubmodule ℒ).mkQ)
    (hW_S :
      let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_left
      let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_left hHK.bracket_mem_left
      W_S = ((derivedSubmodule (subGrading ℒ H)).map H.subtype).comap
        (derivedSubmodule ℒ).subtype)
    (eAV : A_S.V ≃ₗ[F] ↥V_S) (eAW : A_S.W ≃ₗ[F] ↥W_S)
    (heAV_hom : ∀ (i : ZMod 2) (x : A_S.V),
      x ∈ A_S.𝒱 i → (eAV x : ↥V_S) ∈
        subGrading (toSSKEObj (sn2ObjOfGeneralizedHeisenberg hGH hdim)).𝒱 V_S i)
    (hf_eq : ∀ u v : A_S.V,
      ((eAW (A_S.f u v) : ↥W_S) : (toSSKEObj (sn2ObjOfGeneralizedHeisenberg hGH hdim)).W) =
        (toSSKEObj (sn2ObjOfGeneralizedHeisenberg hGH hdim)).f (eAV u).1 (eAV v).1) :
    let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_left
    let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_left hHK.bracket_mem_left
    (epicenter.{u} (subGrading ℒ H)).map H.subtype =
      ((sskeEpicenter A_S).map (W_S.subtype.comp eAW.toLinearMap)).map
        (derivedSubmodule ℒ).subtype := by
  let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_left
  let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_left hHK.bracket_mem_left
  let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_right
  let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_right hHK.bracket_mem_right
  let L_obj := sn2ObjOfGeneralizedHeisenberg hGH hdim
  let D := derivedSubmodule ℒ
  let ℋ := subGrading ℒ H
  let 𝒦 := subGrading ℒ K
  let D_H := derivedSubmodule ℋ
  let W₁_L : Submodule F L := D_H.map H.subtype
  let W₂_L : Submodule F L := (derivedSubmodule 𝒦).map K.subtype
  have hW₁_le : W₁_L ≤ D :=
    map_subtype_derivedSubmodule_le ℒ hHK.isGradedSubmodule_left hHK.bracket_mem_left
  have hW₂_le : W₂_L ≤ D :=
    map_subtype_derivedSubmodule_le ℒ hHK.isGradedSubmodule_right hHK.bracket_mem_right
  have hW_sup : W₁_L ⊔ W₂_L = D := (derivedSubmodule_eq_sup_of_isCentralSum ℒ hHK).symm
  have hW₁_dim : Module.finrank F W₁_L = 1 :=
    (Submodule.equivMapOfInjective H.subtype
      (Submodule.subtype_injective H) D_H).finrank_eq.symm.trans hH_dim
  have hW₂_dim : Module.finrank F W₂_L = 1 :=
    (Submodule.equivMapOfInjective K.subtype
      (Submodule.subtype_injective K) (derivedSubmodule 𝒦)).finrank_eq.symm.trans hK_dim
  have hW_disj : Disjoint W₁_L W₂_L := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W₁_L W₂_L
    rw [hW_sup, hdim, hW₁_dim, hW₂_dim] at hsum
    have h0 : Module.finrank F ↥(W₁_L ⊓ W₂_L) = 0 := by omega
    exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp h0)
  let A_H : Submodule F ↥H := (H ⊓ W₂_L).comap H.subtype
  have hW₂_gr : IsGradedSubmodule ℒ W₂_L :=
    isGradedSubmodule_map_subtype ℒ hHK.isGradedSubmodule_right
      (isGradedSubmodule_derivedSubmodule 𝒦)
  have hA_H_gr : IsGradedSubmodule ℋ A_H := by
    intro i x hx
    change (proj ℋ i x : L) ∈ H ∧ (proj ℋ i x : L) ∈ W₂_L
    rw [coe_proj_subGrading ℒ i x]
    exact ⟨hHK.isGradedSubmodule_left i x.1 x.2, hW₂_gr i x.1 hx.2⟩
  have hA_H_Z : A_H ≤ centerSubmodule ℋ := by
    intro a ha
    rw [mem_centerSubmodule_iff]
    intro y
    exact Subtype.ext ((mem_centerSubmodule_iff ℒ).mp
      (((isGeneralizedHeisenberg_iff ℒ).mp hGH).2 ▸ hW₂_le ha.2) y.1)
  have hA_D_disj : Disjoint A_H D_H := by
    rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hxA, hxD⟩
    have hx_bot : (x : L) ∈ (⊥ : Submodule F L) := by
      rw [← hW_disj.eq_bot]
      exact ⟨⟨x, hxD, rfl⟩, hxA.2⟩
    exact Subtype.ext ((Submodule.mem_bot F).mp hx_bot)
  let A_i (i : ZMod 2) : Submodule F ↥(ℋ i) := A_H.comap (ℋ i).subtype
  let D_i (i : ZMod 2) : Submodule F ↥(ℋ i) := D_H.comap (ℋ i).subtype
  have hAD_i : ∀ i, Disjoint (A_i i) (D_i i) := fun i ↦ by
    rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hxA, hxD⟩
    have hx0 : (x : ↥H) ∈ (⊥ : Submodule F ↥H) := by
      rw [← hA_D_disj.eq_bot]; exact ⟨hxA, hxD⟩
    exact Subtype.ext ((Submodule.mem_bot F).mp hx0)
  choose U_i hU_i using fun i : ZMod 2 ↦ Submodule.exists_isCompl (A_i i ⊔ D_i i)
  let H₀_i (i : ZMod 2) : Submodule F ↥(ℋ i) := D_i i ⊔ U_i i
  have hcompl_i : ∀ i, IsCompl (A_i i) (H₀_i i) := fun i ↦ by
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxA, hxDU⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    · rcases Submodule.mem_sup.mp hxDU with ⟨d, hd, u, hu, hdu⟩
      have hu_mem : u ∈ A_i i ⊔ D_i i := by
        rw [eq_sub_of_add_eq' hdu]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hxA) (Submodule.mem_sup_right hd)
      have hu0 : u = 0 := (Submodule.mem_bot F).mp ((hU_i i).disjoint.le_bot ⟨hu_mem, hu⟩)
      rw [hu0, add_zero] at hdu
      exact (hAD_i i).le_bot ⟨hxA, hdu ▸ hd⟩
    · have htop : x ∈ (A_i i ⊔ D_i i) ⊔ U_i i := by rw [(hU_i i).sup_eq_top]; trivial
      have hassoc : (A_i i ⊔ D_i i) ⊔ U_i i = A_i i ⊔ (D_i i ⊔ U_i i) := by ac_rfl
      rwa [hassoc] at htop
  let H₀ : Submodule F ↥H := (H₀_i 0).map (ℋ 0).subtype ⊔ (H₀_i 1).map (ℋ 1).subtype
  have hH₀_gr : IsGradedSubmodule ℋ H₀ := by
    intro i x hx
    rcases Submodule.mem_sup.mp hx with ⟨_, ⟨u₀, hu₀, rfl⟩, _, ⟨u₁, hu₁, rfl⟩, rfl⟩
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simp only [map_add, Submodule.coe_subtype, proj_of_mem_same ℋ u₀.2,
        proj_of_mem_ne ℋ u₁.2 (by decide : (1 : ZMod 2) ≠ 0), add_zero]
      exact Submodule.mem_sup_left ⟨u₀, hu₀, rfl⟩
    · simp only [map_add, Submodule.coe_subtype,
        proj_of_mem_ne ℋ u₀.2 (by decide : (0 : ZMod 2) ≠ 1),
        proj_of_mem_same ℋ u₁.2, zero_add]
      exact Submodule.mem_sup_right ⟨u₁, hu₁, rfl⟩
  have hD_H_le : D_H ≤ H₀ := fun d hd ↦ by
    rw [← proj_zero_add_proj_one ℋ d]
    exact Submodule.add_mem_sup
      ⟨⟨proj ℋ 0 d, proj_mem ℋ 0 d⟩,
        Submodule.mem_sup_left (isGradedSubmodule_derivedSubmodule ℋ 0 d hd), rfl⟩
      ⟨⟨proj ℋ 1 d, proj_mem ℋ 1 d⟩,
        Submodule.mem_sup_left (isGradedSubmodule_derivedSubmodule ℋ 1 d hd), rfl⟩
  have hHA_compl : IsCompl A_H H₀ := by
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxA, hxH⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    · rcases Submodule.mem_sup.mp hxH with ⟨_, ⟨u₀, hu₀, rfl⟩, _, ⟨u₁, hu₁, rfl⟩, hux⟩
      have hu₀_A : u₀ ∈ A_i 0 := by
        change (u₀ : ↥H) ∈ A_H
        have hp := congrArg (proj ℋ 0) hux
        rw [map_add, Submodule.coe_subtype, Submodule.coe_subtype, proj_of_mem_same ℋ u₀.2,
          proj_of_mem_ne ℋ u₁.2 (by decide : (1 : ZMod 2) ≠ 0), add_zero] at hp
        exact hp ▸ hA_H_gr 0 x hxA
      have hu₁_A : u₁ ∈ A_i 1 := by
        change (u₁ : ↥H) ∈ A_H
        have hp := congrArg (proj ℋ 1) hux
        rw [map_add, Submodule.coe_subtype, Submodule.coe_subtype,
          proj_of_mem_ne ℋ u₀.2 (by decide : (0 : ZMod 2) ≠ 1),
          proj_of_mem_same ℋ u₁.2, zero_add] at hp
        exact hp ▸ hA_H_gr 1 x hxA
      have hu₀0 : u₀ = 0 := (Submodule.mem_bot F).mp ((hcompl_i 0).disjoint.le_bot ⟨hu₀_A, hu₀⟩)
      have hu₁0 : u₁ = 0 := (Submodule.mem_bot F).mp ((hcompl_i 1).disjoint.le_bot ⟨hu₁_A, hu₁⟩)
      rw [← hux, hu₀0, hu₁0]; simp
    · have h0 : (⟨proj ℋ 0 x, proj_mem ℋ 0 x⟩ : ↥(ℋ 0)) ∈ A_i 0 ⊔ H₀_i 0 := by
        rw [(hcompl_i 0).sup_eq_top]; trivial
      have h1 : (⟨proj ℋ 1 x, proj_mem ℋ 1 x⟩ : ↥(ℋ 1)) ∈ A_i 1 ⊔ H₀_i 1 := by
        rw [(hcompl_i 1).sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp h0 with ⟨a₀, ha₀, b₀, hb₀, hab₀⟩
      rcases Submodule.mem_sup.mp h1 with ⟨a₁, ha₁, b₁, hb₁, hab₁⟩
      have hx0 : proj ℋ 0 x = a₀.1 + b₀.1 := (congrArg Subtype.val hab₀).symm
      have hx1 : proj ℋ 1 x = a₁.1 + b₁.1 := (congrArg Subtype.val hab₁).symm
      rw [← proj_zero_add_proj_one ℋ x, hx0, hx1, add_add_add_comm]
      have hb0_mem : (b₀ : ↥H) ∈ H₀ :=
        Submodule.mem_sup_left ⟨b₀, hb₀, rfl⟩
      have hb1_mem : (b₁ : ↥H) ∈ H₀ :=
        Submodule.mem_sup_right ⟨b₁, hb₁, rfl⟩
      exact Submodule.add_mem_sup (add_mem ha₀ ha₁) (add_mem hb0_mem hb1_mem)
  have hH₀_br : ∀ x ∈ H₀, ∀ y ∈ H₀, bracket ℋ x y ∈ H₀ := fun x _ y _ ↦
    hD_H_le (bracket_mem_derivedSubmodule ℋ x y)
  have hA_H_br : ∀ x ∈ A_H, ∀ y ∈ A_H, bracket ℋ x y ∈ A_H := fun x hx y _ ↦ by
    rw [(mem_centerSubmodule_iff ℋ).mp (hA_H_Z hx) y]; exact zero_mem A_H
  let ℋ₀ := subGrading ℋ H₀
  let 𝒜_H := subGrading ℋ A_H
  let _ : DirectSum.Decomposition ℋ₀ := decompositionSubGrading ℋ hH₀_gr
  let _ : DirectSum.Decomposition 𝒜_H := decompositionSubGrading ℋ hA_H_gr
  let _ : LieSuperalgebra F ℋ₀ := subalgebra ℋ hH₀_gr hH₀_br
  let _ : LieSuperalgebra F 𝒜_H := subalgebra ℋ hA_H_gr hA_H_br
  have hab_A : IsAbelian 𝒜_H := (isAbelian_iff 𝒜_H).mpr fun a₁ a₂ ↦ Subtype.ext <|
    (mem_centerSubmodule_iff ℋ).mp (hA_H_Z a₁.2) a₂.1
  have hD_H₀_map : (derivedSubmodule ℋ₀).map H₀.subtype = D_H := by
    refine le_antisymm (map_subtype_derivedSubmodule_le ℋ hH₀_gr hH₀_br) ?_
    rw [derivedSubmodule_le_iff]
    intro x y
    have hx : x ∈ H₀ ⊔ A_H := by rw [hHA_compl.symm.sup_eq_top]; trivial
    have hy : y ∈ H₀ ⊔ A_H := by rw [hHA_compl.symm.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨x₀, hx₀, ax, hax, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨y₀, hy₀, ay, hay, rfl⟩
    have hbr : bracket ℋ (x₀ + ax) (y₀ + ay) = bracket ℋ x₀ y₀ := by
      simp only [map_add, LinearMap.add_apply,
        (mem_centerSubmodule_iff ℋ).mp (hA_H_Z hax) y₀,
        (mem_centerSubmodule_iff ℋ).mp (hA_H_Z hax) ay,
        bracket_eq_zero_of_mem_center_right ℋ x₀ (hA_H_Z hay), add_zero]
    rw [hbr]
    exact ⟨bracket ℋ₀ ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩, bracket_mem_derivedSubmodule ℋ₀ _ _, rfl⟩
  have hcl2_H₀ : IsNilpotentOfClassTwo ℋ₀ := by
    rw [isNilpotentOfClassTwo_iff]
    refine ⟨fun hbot ↦ ?_, (derivedSubmodule_le_iff ℋ₀).mpr fun x y ↦
      (mem_centerSubmodule_iff ℋ₀).mpr fun z ↦ Subtype.ext <| Subtype.ext <|
        (mem_centerSubmodule_iff ℒ).mp
          (((isGeneralizedHeisenberg_iff ℒ).mp hGH).2 ▸
            bracket_mem_derivedSubmodule ℒ x.1.1 y.1.1) z.1.1⟩
    have hDbot : D_H = ⊥ := by rw [← hD_H₀_map, hbot, Submodule.map_bot]
    have h0 : Module.finrank F (derivedSubmodule (subGrading ℒ H)) = 0 := by
      change Module.finrank F D_H = 0; rw [hDbot, finrank_bot]
    omega
  let _ := decompositionDirectProdGrading ℋ₀ 𝒜_H
  let _ := prod ℋ₀ 𝒜_H
  let linEq := (Submodule.prodEquivOfIsCompl H₀ A_H hHA_compl.symm).symm
  let eHA : LieSuperalgebra.Equiv.{_, u, u} F ℋ (directProdGrading ℋ₀ 𝒜_H) :=
    LieSuperalgebra.Equiv.ofHom
      { toLinearMap := linEq.toLinearMap
        map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i x hx ↦ by
          rw [add_zero]
          have hsum : (linEq x).1.1 + (linEq x).2.1 = x :=
            (Submodule.prodEquivOfIsCompl H₀ A_H hHA_compl.symm).apply_symm_apply x
          have hne : i ≠ i + 1 := by rcases eq_zero_or_eq_one i with rfl | rfl <;> decide
          have hp_eq : proj ℋ (i + 1) (linEq x).1.1 + proj ℋ (i + 1) (linEq x).2.1 = 0 := by
            rw [← map_add, hsum]; exact proj_of_mem_ne ℋ hx hne
          have h0 : proj ℋ (i + 1) (linEq x).1.1 = 0 := by
            have hmem : proj ℋ (i + 1) (linEq x).1.1 ∈ H₀ ⊓ A_H :=
              ⟨hH₀_gr _ _ (linEq x).1.2,
                eq_neg_of_add_eq_zero_left hp_eq ▸ neg_mem (hA_H_gr _ _ (linEq x).2.2)⟩
            rwa [hHA_compl.symm.inf_eq_bot, Submodule.mem_bot] at hmem
          have h1 : proj ℋ (i + 1) (linEq x).2.1 = 0 := by
            rw [h0, zero_add] at hp_eq; exact hp_eq
          have hbi : ∀ (u : ↥H), proj ℋ (i + 1) u = 0 → u ∈ ℋ i := fun u hu ↦ by
            have hs := proj_zero_add_proj_one ℋ u
            rcases eq_zero_or_eq_one i with rfl | rfl
            · rw [zero_add] at hu; rw [hu, add_zero] at hs; rw [← hs]; exact proj_mem ℋ 0 u
            · rw [show (1 : ZMod 2) + 1 = 0 from by decide] at hu
              rw [hu, zero_add] at hs; rw [← hs]; exact proj_mem ℋ 1 u
          exact mem_directProdGrading_iff.mpr ⟨hbi _ h0, hbi _ h1⟩
        map_bracket' := fun x y ↦ by
          apply linEq.symm.injective
          change linEq.symm (linEq (bracket ℋ x y)) =
            linEq.symm (bracket (directProdGrading ℋ₀ 𝒜_H) (linEq x) (linEq y))
          rw [linEq.symm_apply_apply]
          have hx : (linEq x).1.1 + (linEq x).2.1 = x :=
            (Submodule.coe_prodEquivOfIsCompl' H₀ A_H hHA_compl.symm (linEq x)).symm.trans
              ((Submodule.prodEquivOfIsCompl H₀ A_H hHA_compl.symm).apply_symm_apply x)
          have hy : (linEq y).1.1 + (linEq y).2.1 = y :=
            (Submodule.coe_prodEquivOfIsCompl' H₀ A_H hHA_compl.symm (linEq y)).symm.trans
              ((Submodule.prodEquivOfIsCompl H₀ A_H hHA_compl.symm).apply_symm_apply y)
          have hsymm : ∀ p : ↥H₀ × ↥A_H, linEq.symm p = p.1.1 + p.2.1 :=
            fun p ↦ Submodule.coe_prodEquivOfIsCompl' H₀ A_H hHA_compl.symm p
          rw [hsymm]
          change bracket ℋ x y = ((prod ℋ₀ 𝒜_H).bracket (linEq x) (linEq y)).1.1 +
            ((prod ℋ₀ 𝒜_H).bracket (linEq x) (linEq y)).2.1
          rw [prod_bracket_apply,
            show (bracket ℋ₀ (linEq x).1 (linEq y).1 : ↥H) =
              bracket ℋ (linEq x).1.1 (linEq y).1.1 from rfl,
            show (bracket 𝒜_H (linEq x).2 (linEq y).2 : ↥H) =
              bracket ℋ (linEq x).2.1 (linEq y).2.1 from rfl,
            bracket_eq_zero_of_mem_center_right ℋ (linEq x).2.1 (hA_H_Z (linEq y).2.2),
            add_zero]
          nth_rw 1 [← hx, ← hy]
          simp only [map_add, LinearMap.add_apply,
            bracket_eq_zero_of_mem_center_left ℋ (hA_H_Z (linEq x).2.2),
            bracket_eq_zero_of_mem_center_right ℋ _ (hA_H_Z (linEq y).2.2), add_zero] }
      { toLinearMap := linEq.symm.toLinearMap
        map_mem' := LieSuperalgebra.map_mem_of_add_zero fun _ _ hp ↦ by
          rw [add_zero]
          have hp' := mem_directProdGrading_iff.mp hp
          exact add_mem hp'.1 hp'.2
        map_bracket' := fun p₁ p₂ ↦ by
          have hsymm : ∀ p : ↥H₀ × ↥A_H, linEq.symm.toLinearMap p = p.1.1 + p.2.1 :=
            fun p ↦ Submodule.coe_prodEquivOfIsCompl' H₀ A_H hHA_compl.symm p
          change linEq.symm.toLinearMap (bracket (directProdGrading ℋ₀ 𝒜_H) p₁ p₂) =
            bracket ℋ (linEq.symm.toLinearMap p₁) (linEq.symm.toLinearMap p₂)
          rw [hsymm, hsymm, hsymm]
          change ((prod ℋ₀ 𝒜_H).bracket p₁ p₂).1.1 + ((prod ℋ₀ 𝒜_H).bracket p₁ p₂).2.1 =
            bracket ℋ (p₁.1.1 + p₁.2.1) (p₂.1.1 + p₂.2.1)
          rw [prod_bracket_apply,
            show (bracket ℋ₀ p₁.1 p₂.1 : ↥H) = bracket ℋ p₁.1.1 p₂.1.1 from rfl,
            show (bracket 𝒜_H p₁.2 p₂.2 : ↥H) = bracket ℋ p₁.2.1 p₂.2.1 from rfl,
            bracket_eq_zero_of_mem_center_right ℋ p₁.2.1 (hA_H_Z p₂.2.2), add_zero]
          simp only [map_add, LinearMap.add_apply,
            bracket_eq_zero_of_mem_center_left ℋ (hA_H_Z p₁.2.2),
            bracket_eq_zero_of_mem_center_right ℋ _ (hA_H_Z p₂.2.2), add_zero] }
      linEq.left_inv
      linEq.right_inv
  have hepi_HA : epicenter.{u} ℋ = (epicenter.{u} ℋ₀).map H₀.subtype := by
    have h1 := Iso.map_epicenter eHA
    rw [epicenter_directProdGrading_abelian hcl2_H₀ hab_A] at h1
    have h2 := congrArg (Submodule.map eHA.symm.toHom.toLinearMap) h1
    rw [← Submodule.map_comp, ← Submodule.map_comp] at h2
    have hcomp_id : eHA.symm.toHom.toLinearMap.comp eHA.toHom.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x ↦ eHA.symm_apply_apply x
    have hcomp_inl : eHA.symm.toHom.toLinearMap.comp (LinearMap.inl F ↥H₀ ↥A_H) = H₀.subtype :=
      LinearMap.ext fun x ↦ by
        rw [LinearMap.comp_apply, Hom.toLinearMap_apply, LieSuperalgebra.Equiv.coe_toHom,
          LinearMap.inl_apply, LieSuperalgebra.Equiv.ofHom_symm_apply]
        change (Submodule.prodEquivOfIsCompl H₀ A_H hHA_compl.symm) (x, (0 : ↥A_H)) = x.1
        rw [Submodule.coe_prodEquivOfIsCompl']
        exact add_zero x.1
    rw [hcomp_id, Submodule.map_id, hcomp_inl] at h2
    exact h2
  let H₀_obj : SN2Obj.{u} F := ⟨↥H₀, inferInstance, inferInstance, inferInstance, ℋ₀,
    inferInstance, inferInstance, hcl2_H₀⟩
  have hW₁_eq_H₀ : W₁_L = (derivedSubmodule ℋ₀).map (H.subtype.comp H₀.subtype) := by
    rw [Submodule.map_comp, hD_H₀_map]
  let mapV : ↥H₀ →ₗ[F] ↥V_S :=
    { toFun := fun x ↦ ⟨D.mkQ x.1.1, (SetLike.ext_iff.mp hV_S (D.mkQ x.1.1)).mpr
        (Submodule.mem_map_of_mem (f := D.mkQ) x.1.2)⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add D.mkQ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul D.mkQ _ _) }
  have hker_V : derivedSubmodule ℋ₀ ≤ LinearMap.ker mapV := by
    rw [derivedSubmodule_le_iff]
    intro x y
    rw [LinearMap.mem_ker]
    refine Subtype.ext ?_
    change D.mkQ (bracket ℒ x.1.1 y.1.1) = 0
    exact (Submodule.Quotient.mk_eq_zero D).mpr (bracket_mem_derivedSubmodule ℒ x.1.1 y.1.1)
  let fwdV : (↥H₀ ⧸ derivedSubmodule ℋ₀) →ₗ[F] ↥V_S :=
    (derivedSubmodule ℋ₀).liftQ mapV hker_V
  have hfwdV_bij : Function.Bijective fwdV := by
    refine ⟨(injective_iff_map_eq_zero fwdV).mpr fun q hq ↦ ?_, fun v ↦ ?_⟩
    · rcases Submodule.Quotient.mk_surjective (derivedSubmodule ℋ₀) q with ⟨x, rfl⟩
      rw [Submodule.Quotient.mk_eq_zero]
      have hxD : x.1.1 ∈ D :=
        (Submodule.Quotient.mk_eq_zero D).mp (congrArg Subtype.val hq)
      rw [← hW_sup] at hxD
      rcases Submodule.mem_sup.mp hxD with ⟨w₁, hw₁, w₂, hw₂, hwx⟩
      rw [hW₁_eq_H₀] at hw₁
      rcases hw₁ with ⟨d, hd, rfl⟩
      have hw₂_eq : w₂ = ((x.1 - d.1 : ↥H) : L) := by
        rw [eq_sub_of_add_eq' hwx]; rfl
      have hxd_A : x.1 - d.1 ∈ A_H := by
        change H.subtype (x.1 - d.1) ∈ H ∧ H.subtype (x.1 - d.1) ∈ W₂_L
        exact ⟨Submodule.sub_mem H x.1.2 d.1.2, by rw [Submodule.coe_subtype, ← hw₂_eq]; exact hw₂⟩
      have hxd_H₀ : x.1 - d.1 ∈ H₀ := Submodule.sub_mem H₀ x.2 (hD_H_le (hD_H₀_map ▸ ⟨d, hd, rfl⟩))
      have hxd0 : x.1 - d.1 = 0 :=
        (Submodule.mem_bot F).mp (hHA_compl.symm.inf_eq_bot ▸ ⟨hxd_H₀, hxd_A⟩)
      have hxd : x = d := Subtype.ext (sub_eq_zero.mp hxd0)
      exact hxd ▸ hd
    · have hv : v.1 ∈ H.map D.mkQ := (SetLike.ext_iff.mp hV_S v.1).mp v.2
      rcases hv with ⟨y, hy, hyD⟩
      have hy_sup : (⟨y, hy⟩ : ↥H) ∈ H₀ ⊔ A_H := by rw [hHA_compl.symm.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hy_sup with ⟨x₀, hx₀, a, ha, hya⟩
      refine ⟨Submodule.Quotient.mk ⟨x₀, hx₀⟩, Subtype.ext ?_⟩
      have haD : D.mkQ a.1 = 0 := (Submodule.Quotient.mk_eq_zero D).mpr (hW₂_le ha.2)
      have hy_eq : y = x₀.1 + a.1 := (congrArg Subtype.val hya).symm
      change D.mkQ x₀.1 = v.1
      rw [← hyD, hy_eq, map_add, haD, add_zero]
  let eV0 : (toSSKEObj H₀_obj).V ≃ₗ[F] ↥V_S := LinearEquiv.ofBijective fwdV hfwdV_bij
  let fwdW : ↥(derivedSubmodule ℋ₀) →ₗ[F] ↥W_S :=
    { toFun := fun w ↦
        ⟨⟨w.1.1.1, hW₁_le (hW₁_eq_H₀ ▸ ⟨w.1, w.2, rfl⟩)⟩,
          (SetLike.ext_iff.mp hW_S ⟨w.1.1.1, hW₁_le (hW₁_eq_H₀ ▸ ⟨w.1, w.2, rfl⟩)⟩).mpr
            (Submodule.mem_comap.mpr ⟨w.1.1, by
              change w.1.1 ∈ D_H; rw [← hD_H₀_map]; exact ⟨w.1, w.2, rfl⟩, rfl⟩)⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
  have hfwdW_bij : Function.Bijective fwdW := by
    refine ⟨fun w₁ w₂ h ↦ Subtype.ext (Subtype.ext (Subtype.ext
      (congrArg (fun z : ↥W_S ↦ (toSSKEWEquiv L_obj z.1).1) h))), fun z ↦ ?_⟩
    have hz : (toSSKEWEquiv L_obj z.1).1 ∈ W₁_L := by
      have hz' : (toSSKEWEquiv L_obj z.1) ∈
          Submodule.comap (derivedSubmodule ℒ).subtype W₁_L :=
        hW_S ▸ z.2
      exact hz'
    rw [hW₁_eq_H₀] at hz
    rcases hz with ⟨w, hw, hwl⟩
    exact ⟨⟨w, hw⟩, Subtype.ext (Subtype.ext hwl)⟩
  let eW0 : (toSSKEObj H₀_obj).W ≃ₗ[F] ↥W_S := LinearEquiv.ofBijective fwdW hfwdW_bij
  let eV := eV0.trans eAV.symm
  let eW := eW0.trans eAW.symm
  have hV_S_gr : IsGradedSubmodule (toSSKEObj L_obj).𝒱 V_S := by
    rintro i u hu
    let _ := decompositionQuotientGrading ℒ (isGradedIdeal_derivedSubmodule ℒ).isGradedSubmodule
    rcases (SetLike.ext_iff.mp hV_S u).mp hu with ⟨y, hy, rfl⟩
    refine (SetLike.ext_iff.mp hV_S _).mpr ?_
    change proj (quotientGrading ℒ D) i (D.mkQ y) ∈ H.map D.mkQ
    rw [Submodule.mkQ_apply, proj_quotientGrading_mkQ]
    exact ⟨proj ℒ i y, hHK.isGradedSubmodule_left i y hy, rfl⟩
  let _ := decompositionSubGrading (toSSKEObj L_obj).𝒱 hV_S_gr
  have heV_hom : ∀ (i : ZMod 2) (q : (toSSKEObj H₀_obj).V),
      q ∈ (toSSKEObj H₀_obj).𝒱 i → eV q ∈ A_S.𝒱 i := by
    intro i q hq
    rcases mem_quotientGrading_iff.mp hq with ⟨x, hx, rfl⟩
    have hV_hom : (eV0 (Submodule.Quotient.mk x) : ↥V_S) ∈
        subGrading (toSSKEObj L_obj).𝒱 V_S i :=
      mkQ_mem_quotientGrading ℒ D (show x.1.1 ∈ ℒ i from hx)
    exact isHomogeneous_symm_of_isHomogeneous eAV heAV_hom i _ hV_hom
  have hf_h0 : ∀ u v : (toSSKEObj H₀_obj).V,
      eW ((toSSKEObj H₀_obj).f u v) = A_S.f (eV u) (eV v) := by
    intro u v
    rcases Submodule.Quotient.mk_surjective (derivedSubmodule ℋ₀) u with ⟨x, rfl⟩
    rcases Submodule.Quotient.mk_surjective (derivedSubmodule ℋ₀) v with ⟨y, rfl⟩
    apply eAW.injective
    simp only [eW, eV, LinearEquiv.trans_apply, eAW.apply_symm_apply]
    apply Subtype.ext
    change ((eW0 ((toSSKEObj H₀_obj).f (Submodule.Quotient.mk x)
        (Submodule.Quotient.mk y)) : ↥W_S) : (toSSKEObj L_obj).W) =
      ((eAW (A_S.f (eAV.symm (eV0 (Submodule.Quotient.mk x)))
        (eAV.symm (eV0 (Submodule.Quotient.mk y)))) : ↥W_S) : (toSSKEObj L_obj).W)
    rw [hf_eq, eAV.apply_symm_apply, eAV.apply_symm_apply]
    refine Subtype.ext ?_
    have hL : toSSKEBilinearMap L_obj (Submodule.Quotient.mk (x.1.1 : L_obj.carrier))
        (Submodule.Quotient.mk (y.1.1 : L_obj.carrier)) =
        ⟨bracket L_obj.grading (x.1.1 : L_obj.carrier) (y.1.1 : L_obj.carrier),
          bracket_mem_derivedSubmodule L_obj.grading _ _⟩ :=
      toSSKEBilinearMap_mkQ L_obj x.1.1 y.1.1
    change (((toSSKEBilinearMap H₀_obj) (Submodule.Quotient.mk x)
      (Submodule.Quotient.mk y)).1.1 : L) =
      ((toSSKEBilinearMap L_obj) (Submodule.Quotient.mk (x.1.1 : L_obj.carrier))
        (Submodule.Quotient.mk (y.1.1 : L_obj.carrier))).1
    rw [toSSKEBilinearMap_mkQ H₀_obj]
    exact (congrArg Subtype.val hL).symm
  have hepi_sske := map_sskeEpicenter_eq_of_equivs eV eW heV_hom hf_h0
  have hepi_H0 : epicenter.{u} ℋ₀ =
      (sskeEpicenter (toSSKEObj H₀_obj)).map (derivedSubmodule ℋ₀).subtype :=
    epicenter_eq_map_sskeEpicenter H₀_obj
  change (epicenter.{u} ℋ).map H.subtype = _
  rw [hepi_HA, hepi_H0, ← hepi_sske]
  ext z
  simp only [Submodule.mem_map, Submodule.coe_subtype]
  constructor
  · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨eW w, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
    have hew : eAW (eW w) = eW0 w := by
      change eAW (eAW.symm (eW0 w)) = eW0 w
      exact eAW.apply_symm_apply _
    change ((toSSKEWEquiv L_obj (eAW (eW w) : ↥W_S).1).1 : L) = (w.1.1 : L)
    rw [hew]
    rfl
  · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
    have hew : eAW (eW w) = eW0 w := by
      change eAW (eAW.symm (eW0 w)) = eW0 w
      exact eAW.apply_symm_apply _
    change (w.1.1 : L) = ((toSSKEWEquiv L_obj (eAW (eW w) : ↥W_S).1).1 : L)
    rw [hew]
    rfl

/-- **Final Theorem, Part (1)** (`main.tex:1174`): if `L = H ⋄ K` is a central sum of a
rank-`2` generalized Heisenberg Lie superalgebra with `dim [H, H] = dim [K, K] = 2`, then
`Z^*(L) = Z(L)`. -/
theorem final_theorem_centralSum_rank_two_part1
    {F : Type u} [Field F] [NeZero (2 : F)]
    {L : Type u} [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hGH : IsGeneralizedHeisenberg ℒ)
    (hdim : Module.finrank F (derivedSubmodule ℒ) = 2)
    {H K : Submodule F L} (hHK : IsCentralSum ℒ H K)
    (hH_dim :
      let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_left
      let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_left hHK.bracket_mem_left
      Module.finrank F (derivedSubmodule (subGrading ℒ H)) = 2)
    (hK_dim :
      let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_right
      let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_right hHK.bracket_mem_right
      Module.finrank F (derivedSubmodule (subGrading ℒ K)) = 2) :
    epicenter.{u} ℒ = centerSubmodule ℒ := by
  let L_obj := sn2ObjOfGeneralizedHeisenberg hGH hdim
  obtain ⟨hH, hK⟩ := not_le_center_pair_of_finrank_derived_pos hHK (by omega) (by omega)
  let h := centralSum_toSSKEObj_decomposable L_obj hGH hHK hH hK
  have hW₁ : h.W₁ = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    change Module.finrank F ↥h.W₁ = Module.finrank F (derivedSubmodule ℒ)
    rw [centralSum_toSSKEObj_decomposable_W₁ L_obj hGH hHK hH hK]
    exact (finrank_map_comap_subtype_derived hHK.isGradedSubmodule_left
      hHK.bracket_mem_left).trans (hH_dim.trans hdim.symm)
  have hW₂ : h.W₂ = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    change Module.finrank F ↥h.W₂ = Module.finrank F (derivedSubmodule ℒ)
    rw [centralSum_toSSKEObj_decomposable_W₂ L_obj hGH hHK hH hK]
    exact (finrank_map_comap_subtype_derived hHK.isGradedSubmodule_right
      hHK.bracket_mem_right).trans (hK_dim.trans hdim.symm)
  have hepi := lem3_16 h hW₁ hW₂
  have hmap := congrArg (Submodule.map (derivedSubmodule L_obj.grading).subtype) hepi
  rw [← epicenter_eq_map_sskeEpicenter L_obj] at hmap
  change epicenter.{u} L_obj.grading =
    (⊤ : Submodule F ↥(derivedSubmodule L_obj.grading)).map
      (derivedSubmodule L_obj.grading).subtype at hmap
  rw [Submodule.map_top, Submodule.range_subtype] at hmap
  exact hmap.trans ((isGeneralizedHeisenberg_iff ℒ).mp hGH).2.symm

/-- **Final Theorem, Part (2)** (`main.tex:1175–1184`): if `L = H ⋄ K` is a central sum of a
rank-`2` generalized Heisenberg Lie superalgebra with `dim [H, H] = dim [K, K] = 1`, then
`Z^*(L) = Z^*(H) ⊕ Z^*(K)` and `L` is isomorphic to `H(m|n) ⊕ H(m'|n')`, `H(l) ⊕ H(l')`, or
`H(m|n) ⊕ H(l)` according to the center parities of `[H, H]` and `[K, K]`. -/
theorem final_theorem_centralSum_rank_two_part2
    {F : Type u} [Field F] [NeZero (2 : F)]
    (hsq : ∀ a : F, ∃ b : F, b * b = a)
    {L : Type u} [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hGH : IsGeneralizedHeisenberg ℒ)
    (hdim : Module.finrank F (derivedSubmodule ℒ) = 2)
    {H K : Submodule F L} (hHK : IsCentralSum ℒ H K)
    (hH_dim :
      let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_left
      let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_left hHK.bracket_mem_left
      Module.finrank F (derivedSubmodule (subGrading ℒ H)) = 1)
    (hK_dim :
      let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_right
      let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_right hHK.bracket_mem_right
      Module.finrank F (derivedSubmodule (subGrading ℒ K)) = 1) :
    let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_left
    let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_left hHK.bracket_mem_left
    let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_right
    let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_right hHK.bracket_mem_right
    epicenter.{u} ℒ =
      (epicenter.{u} (subGrading ℒ H)).map H.subtype ⊔
        (epicenter.{u} (subGrading ℒ K)).map K.subtype ∧
    Disjoint
      ((epicenter.{u} (subGrading ℒ H)).map H.subtype)
      ((epicenter.{u} (subGrading ℒ K)).map K.subtype) ∧
    ((Module.finrank F
        (subGrading (subGrading ℒ H) (derivedSubmodule (subGrading ℒ H)) 0) = 1 ∧
      Module.finrank F
        (subGrading (subGrading ℒ K) (derivedSubmodule (subGrading ℒ K)) 0) = 1) →
      ∃ m n m' n' : ℕ, 1 ≤ m + n ∧ 1 ≤ m' + n' ∧
        Nonempty (
          let _ := evenHeisenbergModel F m n
          let _ := evenHeisenbergModel F m' n'
          let _ := decompositionDirectProdGrading
            (evenHeisenbergGrading F m n) (evenHeisenbergGrading F m' n')
          let _ := prod (evenHeisenbergGrading F m n) (evenHeisenbergGrading F m' n')
          LieSuperalgebra.Equiv F ℒ (directProdGrading
            (evenHeisenbergGrading F m n) (evenHeisenbergGrading F m' n')))) ∧
    ((Module.finrank F
        (subGrading (subGrading ℒ H) (derivedSubmodule (subGrading ℒ H)) 1) = 1 ∧
      Module.finrank F
        (subGrading (subGrading ℒ K) (derivedSubmodule (subGrading ℒ K)) 1) = 1) →
      ∃ l l' : ℕ, 1 ≤ l ∧ 1 ≤ l' ∧
        Nonempty (
          let _ := oddHeisenbergModel F l
          let _ := oddHeisenbergModel F l'
          let _ := decompositionDirectProdGrading
            (oddHeisenbergGrading F l) (oddHeisenbergGrading F l')
          let _ := prod (oddHeisenbergGrading F l) (oddHeisenbergGrading F l')
          LieSuperalgebra.Equiv F ℒ (directProdGrading
            (oddHeisenbergGrading F l) (oddHeisenbergGrading F l')))) ∧
    ((Module.finrank F
        (subGrading (subGrading ℒ H) (derivedSubmodule (subGrading ℒ H)) 0) = 1 ∧
      Module.finrank F
        (subGrading (subGrading ℒ K) (derivedSubmodule (subGrading ℒ K)) 1) = 1) →
      ∃ m n l : ℕ, 1 ≤ m + n ∧ 1 ≤ l ∧
        Nonempty (
          let _ := evenHeisenbergModel F m n
          let _ := oddHeisenbergModel F l
          let _ := decompositionDirectProdGrading
            (evenHeisenbergGrading F m n) (oddHeisenbergGrading F l)
          let _ := prod (evenHeisenbergGrading F m n) (oddHeisenbergGrading F l)
          LieSuperalgebra.Equiv F ℒ (directProdGrading
            (evenHeisenbergGrading F m n) (oddHeisenbergGrading F l)))) := by
  let L_obj := sn2ObjOfGeneralizedHeisenberg hGH hdim
  obtain ⟨hH, hK⟩ := not_le_center_pair_of_finrank_derived_pos hHK (by omega) (by omega)
  let A := toSSKEObj L_obj
  let h := centralSum_toSSKEObj_decomposable L_obj hGH hHK hH hK
  have hnd := isNonDegenerateBilinear_toSSKEObj_of_isGeneralizedHeisenberg L_obj hGH
  have hV₁_eq := centralSum_toSSKEObj_decomposable_V₁ L_obj hGH hHK hH hK
  have hV₂_eq := centralSum_toSSKEObj_decomposable_V₂ L_obj hGH hHK hH hK
  have hW₁_eq := centralSum_toSSKEObj_decomposable_W₁ L_obj hGH hHK hH hK
  have hW₂_eq := centralSum_toSSKEObj_decomposable_W₂ L_obj hGH hHK hH hK
  have hW₁ : Module.finrank F h.W₁ = 1 := by
    rw [hW₁_eq]
    exact (finrank_map_comap_subtype_derived hHK.isGradedSubmodule_left
      hHK.bracket_mem_left).trans hH_dim
  have hW₂ : Module.finrank F h.W₂ = 1 := by
    rw [hW₂_eq]
    exact (finrank_map_comap_subtype_derived hHK.isGradedSubmodule_right
      hHK.bracket_mem_right).trans hK_dim
  obtain ⟨_, hepi_sske, hepi_disj, hcase_ee, hcase_oo, hcase_eo⟩ :=
    the3_20 hsq A hnd h hdim hW₁ hW₂
  have hw₁ := h.nontrivial_W₁_of_nonDegenerate hnd
  have hw₂ := h.nontrivial_W₂_of_nonDegenerate hnd
  have hEpiH :
      (let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_left
       let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_left hHK.bracket_mem_left
       (epicenter.{u} (subGrading ℒ H)).map H.subtype) =
      ((sskeEpicenter (h.restrictedSSKEObj₁ hw₁)).map h.W₁.subtype).map
        (derivedSubmodule ℒ).subtype := by
    simpa only [LinearEquiv.refl_toLinearMap, LinearMap.comp_id] using
      epicenter_summand_eq_map_sskeEpicenter hGH hdim hHK hH_dim hK_dim
        (h.restrictedSSKEObj₁ hw₁) h.V₁ h.W₁ hV₁_eq hW₁_eq
        (LinearEquiv.refl F _) (LinearEquiv.refl F _)
        (fun _ _ hx ↦ hx) (fun _ _ ↦ rfl)
  have hEpiK :
      (let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_right
       let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_right hHK.bracket_mem_right
       (epicenter.{u} (subGrading ℒ K)).map K.subtype) =
      ((sskeEpicenter (h.restrictedSSKEObj₂ hw₂)).map h.W₂.subtype).map
        (derivedSubmodule ℒ).subtype := by
    simpa only [LinearEquiv.refl_toLinearMap, LinearMap.comp_id] using
      epicenter_summand_eq_map_sskeEpicenter hGH hdim hHK.symm hK_dim hH_dim
        (h.restrictedSSKEObj₂ hw₂) h.V₂ h.W₂ hV₂_eq hW₂_eq
        (LinearEquiv.refl F _) (LinearEquiv.refl F _)
        (fun _ _ hx ↦ hx) (fun _ _ ↦ rfl)
  obtain ⟨eL⟩ := obj_iso_functorL_functorB L_obj
  let eIso : LieSuperalgebra.Equiv.{_, u, u} F ℒ (ofSSKEObj A).grading :=
    LieSuperalgebra.Equiv.ofHom eL.hom eL.inv
      (fun x ↦
        (SN2Obj.comp_apply eL.hom eL.inv x).symm.trans
          ((congrArg (fun f ↦ SN2Obj.homVal f x) eL.hom_inv_id).trans (SN2Obj.id_apply L_obj x)))
      (fun y ↦
        (SN2Obj.comp_apply eL.inv eL.hom y).symm.trans
          ((congrArg (fun f ↦ SN2Obj.homVal f y) eL.inv_hom_id).trans
            (SN2Obj.id_apply (ofSSKEObj A) y)))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hmap := congrArg (Submodule.map (derivedSubmodule L_obj.grading).subtype) hepi_sske
    rw [← epicenter_eq_map_sskeEpicenter L_obj] at hmap
    let S₁ : Submodule F ↥(derivedSubmodule ℒ) :=
      (sskeEpicenter (h.restrictedSSKEObj₁ hw₁)).map h.W₁.subtype
    let S₂ : Submodule F ↥(derivedSubmodule ℒ) :=
      (sskeEpicenter (h.restrictedSSKEObj₂ hw₂)).map h.W₂.subtype
    change epicenter.{u} L_obj.grading = (S₁ ⊔ S₂).map (derivedSubmodule ℒ).subtype at hmap
    rw [Submodule.map_sup] at hmap
    exact hmap.trans (by rw [hEpiH, hEpiK]; rfl)
  · rw [hEpiH, hEpiK]
    rw [disjoint_iff, eq_bot_iff]
    rintro z ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
    have hab : a = b := Submodule.subtype_injective (derivedSubmodule ℒ) hba.symm
    have ha0 : a = 0 := (Submodule.mem_bot F).mp (hepi_disj.le_bot ⟨ha, hab ▸ hb⟩)
    rw [ha0, map_zero]
    exact zero_mem _
  · rintro ⟨hH0, hK0⟩
    rw [finrank_subGrading_derived_eq_finrank_W_inf hGH hdim hHK.isGradedSubmodule_left
      hHK.bracket_mem_left h.W₁ hW₁_eq 0] at hH0
    rw [finrank_subGrading_derived_eq_finrank_W_inf hGH hdim hHK.isGradedSubmodule_right
      hHK.bracket_mem_right h.W₂ hW₂_eq 0] at hK0
    obtain ⟨m, n, m', n', hmn, hm'n', ⟨eP⟩⟩ := hcase_ee ⟨hH0, hK0⟩
    refine ⟨m, n, m', n', hmn, hm'n', ?_⟩
    let _ := evenHeisenbergModel F m n
    let _ := evenHeisenbergModel F m' n'
    let _ := decompositionDirectProdGrading
      (evenHeisenbergGrading F m n) (evenHeisenbergGrading F m' n')
    let _ := prod (evenHeisenbergGrading F m n) (evenHeisenbergGrading F m' n')
    exact ⟨eIso.trans eP⟩
  · rintro ⟨hH1, hK1⟩
    rw [finrank_subGrading_derived_eq_finrank_W_inf hGH hdim hHK.isGradedSubmodule_left
      hHK.bracket_mem_left h.W₁ hW₁_eq 1] at hH1
    rw [finrank_subGrading_derived_eq_finrank_W_inf hGH hdim hHK.isGradedSubmodule_right
      hHK.bracket_mem_right h.W₂ hW₂_eq 1] at hK1
    obtain ⟨l, l', hl, hl', ⟨eP⟩⟩ := hcase_oo ⟨hH1, hK1⟩
    refine ⟨l, l', hl, hl', ?_⟩
    let _ := oddHeisenbergModel F l
    let _ := oddHeisenbergModel F l'
    let _ := decompositionDirectProdGrading
      (oddHeisenbergGrading F l) (oddHeisenbergGrading F l')
    let _ := prod (oddHeisenbergGrading F l) (oddHeisenbergGrading F l')
    exact ⟨eIso.trans eP⟩
  · rintro ⟨hH0, hK1⟩
    rw [finrank_subGrading_derived_eq_finrank_W_inf hGH hdim hHK.isGradedSubmodule_left
      hHK.bracket_mem_left h.W₁ hW₁_eq 0] at hH0
    rw [finrank_subGrading_derived_eq_finrank_W_inf hGH hdim hHK.isGradedSubmodule_right
      hHK.bracket_mem_right h.W₂ hW₂_eq 1] at hK1
    obtain ⟨m, n, l, hmn, hl, ⟨eP⟩⟩ := hcase_eo ⟨hH0, hK1⟩
    refine ⟨m, n, l, hmn, hl, ?_⟩
    let _ := evenHeisenbergModel F m n
    let _ := oddHeisenbergModel F l
    let _ := decompositionDirectProdGrading
      (evenHeisenbergGrading F m n) (oddHeisenbergGrading F l)
    let _ := prod (evenHeisenbergGrading F m n) (oddHeisenbergGrading F l)
    exact ⟨eIso.trans eP⟩

/-- **Final Theorem, Part (3)** (`main.tex:1185`): if `L = H ⋄ K` is a central sum of a
rank-`2` generalized Heisenberg Lie superalgebra with `dim [H, H] = 2` and `dim [K, K] = 1`, then
`Z^*(L) = Z(L)` or `Z^*(L) = [K, K]`. -/
theorem final_theorem_centralSum_rank_two_part3
    {F : Type u} [Field F] [NeZero (2 : F)]
    {L : Type u} [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hGH : IsGeneralizedHeisenberg ℒ)
    (hdim : Module.finrank F (derivedSubmodule ℒ) = 2)
    {H K : Submodule F L} (hHK : IsCentralSum ℒ H K)
    (hH_dim :
      let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_left
      let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_left hHK.bracket_mem_left
      Module.finrank F (derivedSubmodule (subGrading ℒ H)) = 2)
    (hK_dim :
      let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_right
      let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_right hHK.bracket_mem_right
      Module.finrank F (derivedSubmodule (subGrading ℒ K)) = 1) :
    let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_right
    let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_right hHK.bracket_mem_right
    epicenter.{u} ℒ = centerSubmodule ℒ ∨
      epicenter.{u} ℒ = (derivedSubmodule (subGrading ℒ K)).map K.subtype := by
  let L_obj := sn2ObjOfGeneralizedHeisenberg hGH hdim
  obtain ⟨hH, hK⟩ := not_le_center_pair_of_finrank_derived_pos hHK (by omega) (by omega)
  let h := centralSum_toSSKEObj_decomposable L_obj hGH hHK hH hK
  have hW₁ : h.W₁ = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    change Module.finrank F ↥h.W₁ = Module.finrank F (derivedSubmodule ℒ)
    rw [centralSum_toSSKEObj_decomposable_W₁ L_obj hGH hHK hH hK]
    exact (finrank_map_comap_subtype_derived hHK.isGradedSubmodule_left
      hHK.bracket_mem_left).trans (hH_dim.trans hdim.symm)
  have hW₂_eq := centralSum_toSSKEObj_decomposable_W₂ L_obj hGH hHK hH hK
  have hW₂ : Module.finrank F h.W₂ = 1 := by
    rw [hW₂_eq]
    exact (finrank_map_comap_subtype_derived hHK.isGradedSubmodule_right
      hHK.bracket_mem_right).trans hK_dim
  rcases lem3_17 h hdim hW₁ hW₂ with htop | hw2
  · refine Or.inl ?_
    have hmap := congrArg (Submodule.map (derivedSubmodule L_obj.grading).subtype) htop
    rw [← epicenter_eq_map_sskeEpicenter L_obj] at hmap
    change epicenter.{u} L_obj.grading =
      (⊤ : Submodule F ↥(derivedSubmodule L_obj.grading)).map
        (derivedSubmodule L_obj.grading).subtype at hmap
    rw [Submodule.map_top, Submodule.range_subtype] at hmap
    exact hmap.trans ((isGeneralizedHeisenberg_iff ℒ).mp hGH).2.symm
  · refine Or.inr ?_
    have hmap := congrArg (Submodule.map (derivedSubmodule L_obj.grading).subtype)
      (hw2.trans hW₂_eq)
    rw [← epicenter_eq_map_sskeEpicenter L_obj, Submodule.map_comap_subtype] at hmap
    let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_right
    let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_right hHK.bracket_mem_right
    change epicenter.{u} ℒ =
      derivedSubmodule ℒ ⊓ (derivedSubmodule (subGrading ℒ K)).map K.subtype at hmap
    rw [inf_eq_right.mpr
        (map_subtype_derivedSubmodule_le ℒ hHK.isGradedSubmodule_right hHK.bracket_mem_right)]
      at hmap
    exact hmap

/-- **Final Theorem** (`main.tex:1170–1187`): complete classification of the epicenter `Z^*(L)` and
direct-product structure of a rank-`2` generalized Heisenberg central sum `L = H ⋄ K`. -/
theorem final_theorem_centralSum_rank_two
    {F : Type u} [Field F] [NeZero (2 : F)]
    (hsq : ∀ a : F, ∃ b : F, b * b = a)
    {L : Type u} [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hGH : IsGeneralizedHeisenberg ℒ)
    (hdim : Module.finrank F (derivedSubmodule ℒ) = 2)
    {H K : Submodule F L} (hHK : IsCentralSum ℒ H K) :
    let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_left
    let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_left hHK.bracket_mem_left
    let _ := decompositionSubGrading ℒ hHK.isGradedSubmodule_right
    let _ := LieSuperalgebra.subalgebra ℒ hHK.isGradedSubmodule_right hHK.bracket_mem_right
    ((Module.finrank F (derivedSubmodule (subGrading ℒ H)) = 2 →
      Module.finrank F (derivedSubmodule (subGrading ℒ K)) = 2 →
      epicenter.{u} ℒ = centerSubmodule ℒ) ∧
    (Module.finrank F (derivedSubmodule (subGrading ℒ H)) = 1 →
      Module.finrank F (derivedSubmodule (subGrading ℒ K)) = 1 →
      epicenter.{u} ℒ =
        (epicenter.{u} (subGrading ℒ H)).map H.subtype ⊔
          (epicenter.{u} (subGrading ℒ K)).map K.subtype ∧
      Disjoint
        ((epicenter.{u} (subGrading ℒ H)).map H.subtype)
        ((epicenter.{u} (subGrading ℒ K)).map K.subtype) ∧
      ((Module.finrank F
          (subGrading (subGrading ℒ H) (derivedSubmodule (subGrading ℒ H)) 0) = 1 ∧
        Module.finrank F
          (subGrading (subGrading ℒ K) (derivedSubmodule (subGrading ℒ K)) 0) = 1) →
        ∃ m n m' n' : ℕ, 1 ≤ m + n ∧ 1 ≤ m' + n' ∧
          Nonempty (
            let _ := evenHeisenbergModel F m n
            let _ := evenHeisenbergModel F m' n'
            let _ := decompositionDirectProdGrading
              (evenHeisenbergGrading F m n) (evenHeisenbergGrading F m' n')
            let _ := prod (evenHeisenbergGrading F m n) (evenHeisenbergGrading F m' n')
            LieSuperalgebra.Equiv F ℒ (directProdGrading
              (evenHeisenbergGrading F m n) (evenHeisenbergGrading F m' n')))) ∧
      ((Module.finrank F
          (subGrading (subGrading ℒ H) (derivedSubmodule (subGrading ℒ H)) 1) = 1 ∧
        Module.finrank F
          (subGrading (subGrading ℒ K) (derivedSubmodule (subGrading ℒ K)) 1) = 1) →
        ∃ l l' : ℕ, 1 ≤ l ∧ 1 ≤ l' ∧
          Nonempty (
            let _ := oddHeisenbergModel F l
            let _ := oddHeisenbergModel F l'
            let _ := decompositionDirectProdGrading
              (oddHeisenbergGrading F l) (oddHeisenbergGrading F l')
            let _ := prod (oddHeisenbergGrading F l) (oddHeisenbergGrading F l')
            LieSuperalgebra.Equiv F ℒ (directProdGrading
              (oddHeisenbergGrading F l) (oddHeisenbergGrading F l')))) ∧
      ((Module.finrank F
          (subGrading (subGrading ℒ H) (derivedSubmodule (subGrading ℒ H)) 0) = 1 ∧
        Module.finrank F
          (subGrading (subGrading ℒ K) (derivedSubmodule (subGrading ℒ K)) 1) = 1) →
        ∃ m n l : ℕ, 1 ≤ m + n ∧ 1 ≤ l ∧
          Nonempty (
            let _ := evenHeisenbergModel F m n
            let _ := oddHeisenbergModel F l
            let _ := decompositionDirectProdGrading
              (evenHeisenbergGrading F m n) (oddHeisenbergGrading F l)
            let _ := prod (evenHeisenbergGrading F m n) (oddHeisenbergGrading F l)
            LieSuperalgebra.Equiv F ℒ (directProdGrading
              (evenHeisenbergGrading F m n) (oddHeisenbergGrading F l))))) ∧
    (Module.finrank F (derivedSubmodule (subGrading ℒ H)) = 2 →
      Module.finrank F (derivedSubmodule (subGrading ℒ K)) = 1 →
      epicenter.{u} ℒ = centerSubmodule ℒ ∨
        epicenter.{u} ℒ = (derivedSubmodule (subGrading ℒ K)).map K.subtype)) :=
  ⟨fun hH hK ↦ final_theorem_centralSum_rank_two_part1 hGH hdim hHK hH hK,
   fun hH hK ↦ final_theorem_centralSum_rank_two_part2 hsq hGH hdim hHK hH hK,
   fun hH hK ↦ final_theorem_centralSum_rank_two_part3 hGH hdim hHK hH hK⟩

/-- Universe-polymorphic non-vacuity witness for `the3_20` and `final_theorem_centralSum_rank_two`
using `H(1, 0) × H(1, 0)` over any field `F`. -/
theorem nonvacuity_centralSum_rank_two
    (F : Type u) [Field F] :
    ∃ (L : SN2Obj.{u} F) (H K : Submodule F L.carrier),
      IsGeneralizedHeisenberg L.grading ∧
      Module.finrank F (derivedSubmodule L.grading) = 2 ∧
      ∃ hHK : IsCentralSum L.grading H K,
        ¬ H ≤ centerSubmodule L.grading ∧
        ¬ K ≤ centerSubmodule L.grading ∧
        (let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_left
         let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_left
           hHK.bracket_mem_left
         let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_right
         let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_right
           hHK.bracket_mem_right
         Module.finrank F (derivedSubmodule (subGrading L.grading H)) = 1 ∧
         Module.finrank F (derivedSubmodule (subGrading L.grading K)) = 1) := by
  let E := ((Fin 1 → F) × (Fin 1 → F) × F) × (Fin 0 → F)
  let ℒ₁ := evenHeisenbergGrading F 1 0
  let _ := evenHeisenbergModel F 1 0
  have hH1 : IsHeisenberg ℒ₁ :=
    ((isEvenCenterHeisenberg_iff ℒ₁).mp
      (isEvenCenterHeisenberg_evenHeisenbergModel F (by decide : 1 ≤ 1 + 0))).1
  let ℒ := directProdGrading ℒ₁ ℒ₁
  let _ := decompositionDirectProdGrading ℒ₁ ℒ₁
  let _ := prod ℒ₁ ℒ₁
  have hD_prod : derivedSubmodule ℒ = (derivedSubmodule ℒ₁).prod (derivedSubmodule ℒ₁) :=
    derivedSubmodule_directProdGrading ℒ₁ ℒ₁
  have hZ_prod : centerSubmodule ℒ = (centerSubmodule ℒ₁).prod (centerSubmodule ℒ₁) :=
    centerSubmodule_directProdGrading ℒ₁ ℒ₁
  have hZD_prod : centerSubmodule ℒ = derivedSubmodule ℒ :=
    hZ_prod.trans (by rw [hH1.centerSubmodule_eq_derivedSubmodule, hD_prod])
  have hdim_D : Module.finrank F (derivedSubmodule ℒ) = 2 := by
    rw [hD_prod, (Submodule.prodEquiv (derivedSubmodule ℒ₁) (derivedSubmodule ℒ₁)).finrank_eq,
      Module.finrank_prod, hH1.finrank_derivedSubmodule]
  have hcl2 : IsNilpotentOfClassTwo ℒ := by
    rw [isNilpotentOfClassTwo_iff]
    refine ⟨fun hbot ↦ by
      have h0 : Module.finrank F (derivedSubmodule ℒ) = 0 := by rw [hbot, finrank_bot]
      omega, le_of_eq hZD_prod.symm⟩
  let L : SN2Obj.{u} F := ⟨E × E, inferInstance, inferInstance, inferInstance, ℒ, inferInstance,
    inferInstance, hcl2⟩
  let H : Submodule F (E × E) := (⊤ : Submodule F E).prod ⊥
  let K : Submodule F (E × E) := (⊥ : Submodule F E).prod ⊤
  have hproj_fst : ∀ (i : ZMod 2) (x : E × E),
      (proj ℒ i x).1 = proj ℒ₁ i x.1 := fun i x ↦ by
    simpa only [fst_apply] using ((LieSuperalgebra.fst ℒ₁ ℒ₁).proj_map i x).symm
  have hproj_snd : ∀ (i : ZMod 2) (x : E × E),
      (proj ℒ i x).2 = proj ℒ₁ i x.2 := fun i x ↦ by
    simpa only [snd_apply] using ((LieSuperalgebra.snd ℒ₁ ℒ₁).proj_map i x).symm
  have hHK : IsCentralSum L.grading H K := by
    rw [isCentralSum_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x hx
      refine ⟨trivial, ?_⟩
      change (proj ℒ i x).2 = 0
      rw [hproj_snd, show x.2 = 0 from hx.2, map_zero]
    · intro i x hx
      refine ⟨?_, trivial⟩
      change (proj ℒ i x).1 = 0
      rw [hproj_fst, show x.1 = 0 from hx.1, map_zero]
    · rintro x hx y _
      change (LieSuperalgebra.prod ℒ₁ ℒ₁).bracket x y ∈ H
      rw [prod_bracket_apply]
      refine ⟨trivial, ?_⟩
      change bracket ℒ₁ x.2 y.2 = 0
      rw [show x.2 = 0 from hx.2, map_zero, LinearMap.zero_apply]
    · rintro x hx y _
      change (LieSuperalgebra.prod ℒ₁ ℒ₁).bracket x y ∈ K
      rw [prod_bracket_apply]
      refine ⟨?_, trivial⟩
      change bracket ℒ₁ x.1 y.1 = 0
      rw [show x.1 = 0 from hx.1, map_zero, LinearMap.zero_apply]
    · refine eq_top_iff.mpr fun p _ ↦ ?_
      have hxy : p = (p.1, (0 : E)) + ((0 : E), p.2) :=
        Prod.ext (add_zero p.1).symm (zero_add p.2).symm
      rw [hxy]
      exact Submodule.add_mem_sup ⟨trivial, rfl⟩ ⟨rfl, trivial⟩
    · rintro x hx y hy
      change (LieSuperalgebra.prod ℒ₁ ℒ₁).bracket x y = 0
      rw [prod_bracket_apply]
      exact Prod.ext
        (by change bracket ℒ₁ x.1 y.1 = 0; rw [show y.1 = 0 from hy.1, map_zero])
        (by
          change bracket ℒ₁ x.2 y.2 = 0
          rw [show x.2 = 0 from hx.2, map_zero, LinearMap.zero_apply])
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hx0 : x = 0 := hy.1
      have hy0 : y = 0 := hx.2
      rw [hx0, hy0]
      exact zero_mem _
  let x₀ : E := (((fun _ ↦ 1, 0, 0)), 0)
  let y₀ : E := (((0, fun _ ↦ 1, 0)), 0)
  have hbr_xy : bracket ℒ₁ x₀ y₀ = (((0, 0, 1)), 0) := by
    change (evenHeisenbergModel F 1 0).bracket x₀ y₀ = _
    rw [evenHeisenbergModel_bracket_apply]
    refine Prod.ext (Prod.ext (by simp) (Prod.ext (by simp) (by simp [x₀, y₀]))) (by simp)
  have hbr_ne : bracket ℒ₁ x₀ y₀ ≠ 0 := fun h ↦
    one_ne_zero (congrArg (fun p : E ↦ p.1.2.2) (hbr_xy ▸ h))
  have hH : ¬ H ≤ centerSubmodule L.grading := fun hle ↦ by
    have hz := (mem_centerSubmodule_iff L.grading).mp
      (hle (⟨trivial, rfl⟩ : (x₀, (0 : E)) ∈ H)) (y₀, 0)
    change (LieSuperalgebra.prod ℒ₁ ℒ₁).bracket (x₀, 0) (y₀, 0) = 0 at hz
    rw [prod_bracket_apply] at hz
    exact hbr_ne (congrArg Prod.fst hz)
  have hK : ¬ K ≤ centerSubmodule L.grading := fun hle ↦ by
    have hz := (mem_centerSubmodule_iff L.grading).mp
      (hle (⟨rfl, trivial⟩ : ((0 : E), x₀) ∈ K)) (0, y₀)
    change (LieSuperalgebra.prod ℒ₁ ℒ₁).bracket (0, x₀) (0, y₀) = 0 at hz
    rw [prod_bracket_apply] at hz
    exact hbr_ne (congrArg Prod.snd hz)
  refine ⟨L, H, K, (isGeneralizedHeisenberg_iff L.grading).mpr ⟨inferInstance, hZD_prod⟩, hdim_D,
    hHK, hH, hK, ?_⟩
  let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_left
  let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_left hHK.bracket_mem_left
  let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_right
  let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_right hHK.bracket_mem_right
  let eH : ↥H ≃ₗ[F] E :=
    { toFun := fun x ↦ x.1.1
      invFun := fun e ↦ ⟨(e, 0), ⟨trivial, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext rfl x.2.2.symm)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eK : ↥K ≃ₗ[F] E :=
    { toFun := fun x ↦ x.1.2
      invFun := fun e ↦ ⟨(0, e), ⟨rfl, trivial⟩⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext x.2.1.symm rfl)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hDH : (derivedSubmodule (subGrading L.grading H)).map eH.toLinearMap =
      derivedSubmodule ℒ₁ := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.map_le_iff_le_comap, derivedSubmodule_le_iff]
      intro x y
      rw [Submodule.mem_comap]
      change ((bracket (subGrading L.grading H) x y : ↥H) : E × E).1 ∈ derivedSubmodule ℒ₁
      rw [show ((bracket (subGrading L.grading H) x y : ↥H) : E × E) =
        (LieSuperalgebra.prod ℒ₁ ℒ₁).bracket x.1 y.1 from
        coe_subalgebra_bracket L.grading hHK.isGradedSubmodule_left hHK.bracket_mem_left x y,
        prod_bracket_apply]
      exact bracket_mem_derivedSubmodule ℒ₁ x.1.1 y.1.1
    · rw [derivedSubmodule_le_iff]
      intro a b
      refine ⟨bracket (subGrading L.grading H) (eH.symm a) (eH.symm b),
        bracket_mem_derivedSubmodule _ _ _, ?_⟩
      change ((bracket (subGrading L.grading H) (eH.symm a) (eH.symm b) : ↥H) : E × E).1 =
        bracket ℒ₁ a b
      rw [show ((bracket (subGrading L.grading H) (eH.symm a) (eH.symm b) : ↥H) : E × E) =
        (LieSuperalgebra.prod ℒ₁ ℒ₁).bracket (a, 0) (b, 0) from
        coe_subalgebra_bracket L.grading hHK.isGradedSubmodule_left hHK.bracket_mem_left _ _,
        prod_bracket_apply]
  have hDK : (derivedSubmodule (subGrading L.grading K)).map eK.toLinearMap =
      derivedSubmodule ℒ₁ := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.map_le_iff_le_comap, derivedSubmodule_le_iff]
      intro x y
      rw [Submodule.mem_comap]
      change ((bracket (subGrading L.grading K) x y : ↥K) : E × E).2 ∈ derivedSubmodule ℒ₁
      rw [show ((bracket (subGrading L.grading K) x y : ↥K) : E × E) =
        (LieSuperalgebra.prod ℒ₁ ℒ₁).bracket x.1 y.1 from
        coe_subalgebra_bracket L.grading hHK.isGradedSubmodule_right hHK.bracket_mem_right x y,
        prod_bracket_apply]
      exact bracket_mem_derivedSubmodule ℒ₁ x.1.2 y.1.2
    · rw [derivedSubmodule_le_iff]
      intro a b
      refine ⟨bracket (subGrading L.grading K) (eK.symm a) (eK.symm b),
        bracket_mem_derivedSubmodule _ _ _, ?_⟩
      change ((bracket (subGrading L.grading K) (eK.symm a) (eK.symm b) : ↥K) : E × E).2 =
        bracket ℒ₁ a b
      rw [show ((bracket (subGrading L.grading K) (eK.symm a) (eK.symm b) : ↥K) : E × E) =
        (LieSuperalgebra.prod ℒ₁ ℒ₁).bracket (0, a) (0, b) from
        coe_subalgebra_bracket L.grading hHK.isGradedSubmodule_right hHK.bracket_mem_right _ _,
        prod_bracket_apply]
  refine ⟨?_, ?_⟩
  · have h1 := (Submodule.equivMapOfInjective eH.toLinearMap eH.injective
      (derivedSubmodule (subGrading L.grading H))).finrank_eq
    rw [hDH] at h1
    exact h1.trans hH1.finrank_derivedSubmodule
  · have h1 := (Submodule.equivMapOfInjective eK.toLinearMap eK.injective
      (derivedSubmodule (subGrading L.grading K))).finrank_eq
    rw [hDK] at h1
    exact h1.trans hH1.finrank_derivedSubmodule

/-- Concrete parameterless non-vacuity witness inhabiting all hypotheses of `the3_20` and
`final_theorem_centralSum_rank_two` over `AlgebraicClosure ℚ`. -/
theorem nonvacuity_centralSum_rank_two_concrete :
    ∃ (F : Type) (_ : Field F) (_ : NeZero (2 : F)) (_ : NeZero (3 : F)),
      (∀ a : F, ∃ b : F, b * b = a) ∧
      ∃ (L : SN2Obj F) (H K : Submodule F L.carrier),
        IsGeneralizedHeisenberg L.grading ∧
        Module.finrank F (derivedSubmodule L.grading) = 2 ∧
        ∃ hHK : IsCentralSum L.grading H K,
          ¬ H ≤ centerSubmodule L.grading ∧
          ¬ K ≤ centerSubmodule L.grading ∧
          (let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_left
           let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_left
             hHK.bracket_mem_left
           let _ := decompositionSubGrading L.grading hHK.isGradedSubmodule_right
           let _ := LieSuperalgebra.subalgebra L.grading hHK.isGradedSubmodule_right
             hHK.bracket_mem_right
           Module.finrank F (derivedSubmodule (subGrading L.grading H)) = 1 ∧
           Module.finrank F (derivedSubmodule (subGrading L.grading K)) = 1) := by
  let F := AlgebraicClosure ℚ
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have : NeZero (2 : F) := ⟨by norm_cast⟩
  have : NeZero (3 : F) := ⟨by norm_cast⟩
  have hsq : ∀ a : F, ∃ b : F, b * b = a := fun a ↦ by
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
    exact ⟨b, by simpa only [sq] using hb⟩
  exact ⟨F, inferInstance, inferInstance, inferInstance, hsq,
    nonvacuity_centralSum_rank_two F⟩

end FinalTheorem

end Papers.arxiv_2303_15088
