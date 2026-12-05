module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mosarof Sarkar and Shubh N. Singh, "Semigroups of (linear) transformations whose restrictions
belong to a given semigroup", arXiv:2303.03861 (v1), https://arxiv.org/abs/2303.03861v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2303_03861.LinearInverse

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.NormNum

/-!
# Completely Regular Characterizations of $L_{\mathbb{S}(W)}(V)$ and $L(V)$

This module formalizes the completely regular (`Semigroup.IsUnionOfGroups`) characterizations for
$L_{\mathbb{S}(W)}(V)$ and $L(V) = (\mathrm{End}_K(V))^{\mathrm{op}}$ in Section 4 of
Mosarof Sarkar and Shubh N. Singh (`arXiv:2303.03861v1`), together with concrete non-degenerate
witnesses separating completely regular, inverse, and general linear transformation semigroups.

## Main declarations

- `isUnionOfGroups_restrictLinearSubsemigroup_iff`.
- `isUnionOfGroups_moduleEndOp_iff`.
- `isUnionOfGroups_and_not_hasUniqueInverses_fin3Plane`,
  `hasUniqueInverses_and_isUnionOfGroups_moduleEndOp_fin1`,
  `not_hasUniqueInverses_and_not_isUnionOfGroups_moduleEndOp_fin2`,
  `exists_empty_subsemigroup_hasUniqueInverses_and_isUnionOfGroups`.

## Source correspondence

- `main.tex` (`arXiv:2303.03861v1`), Section 4 (L1096–1180):
  -  (L1098–1104):
    `isUnionOfGroups_restrictLinearSubsemigroup_iff`.
  - Unlabeled completely-regular proposition for $L(V)$ (L1170–1172):
    `isUnionOfGroups_moduleEndOp_iff`.

## Formalization Notes

None (in Lean, `Subsemigroup` allows the empty subsemigroup `⊥`, so the characterization for
`restrictLinearSubsemigroup W S` carries the standing semigroup nonemptiness hypothesis
`(S : Set _).Nonempty`).
-/

@[expose] public section

namespace Papers.arxiv_2303_03861

open Semigroup Monoid

section CompletelyRegularCharacterization

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma memSubgroup_map {S T : Type*} [Semigroup S] [Semigroup T] (φ : S →ₙ* T) {x : S}
    (hx : MemSubgroup x) : MemSubgroup (φ x) := by
  obtain ⟨G, hG, hxG⟩ := hx
  exact ⟨φ '' G, hG.image φ, ⟨x, hxG, rfl⟩⟩

private lemma isRegular_of_isUnionOfGroups {S : Type*} [Semigroup S] (hS : IsUnionOfGroups S) :
    IsRegular S := fun x ↦ by
  obtain ⟨G, ⟨e, _, _, hid, _, hinv⟩, hxG⟩ := hS x
  obtain ⟨y, _, hxy, _⟩ := hinv x hxG
  refine ⟨y, ?_⟩
  change x * y * x = x
  rw [hxy, (hid x hxG).1]

private def forgetSubsemigroupModuleEndOpHom {M : Type*} [AddCommGroup M] [Module K M]
    (S : Subsemigroup (Module.End K M)ᵐᵒᵖ) : S →ₙ* (Function.End M)ᵐᵒᵖ where
  toFun f := MulOpposite.op (⇑f.1.unop : Function.End M)
  map_mul' _ _ := rfl

private lemma bijOn_range_of_memSubgroup_subsemigroup {M : Type*} [AddCommGroup M] [Module K M]
    {S : Subsemigroup (Module.End K M)ᵐᵒᵖ} {f : S} (hf : MemSubgroup f) :
    Set.BijOn f.1.unop (Set.range f.1.unop) (Set.range f.1.unop) :=
  memSubgroup_endOp_iff_bijOn_range.mp
    (memSubgroup_map (forgetSubsemigroupModuleEndOpHom (K := K) S) hf)

private lemma isTransversal_range_of_memSubgroup_subsemigroup {M : Type*} [AddCommGroup M]
    [Module K M] {S : Subsemigroup (Module.End K M)ᵐᵒᵖ} {f : S} (hf : MemSubgroup f) :
    (Setoid.ker f.1.unop).IsTransversal (Set.range f.1.unop) :=
  memSubgroup_endOp_iff_isTransversal_range.mp
    (memSubgroup_map (forgetSubsemigroupModuleEndOpHom (K := K) S) hf)

private lemma memSubgroup_of_idempotent_inverse {T : Type*} [Semigroup T] {f g e : T}
    (he : IsIdempotentElem e) (hfe : f * e = f) (hef : e * f = f)
    (hfg : f * g = e) (hgf : g * f = e) : MemSubgroup f := by
  refine memSubgroup_iff_exists_idempotent_greenH.mpr ⟨e, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, he⟩
  · exact ⟨f, by rw [← WithOne.coe_mul, hfe]⟩
  · exact ⟨g, by rw [← WithOne.coe_mul, hgf]⟩
  · exact ⟨f, by rw [← WithOne.coe_mul, hef]⟩
  · exact ⟨g, by rw [← WithOne.coe_mul, hfg]⟩

private lemma mkExtend_mul_on_W {W Q : Submodule K V} (hWQ : IsCompl W Q)
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} {δ₁ δ₂ : (Module.End K W)ᵐᵒᵖ}
    (hδ₁ : δ₁ ∈ S) (hδ₂ : δ₂ ∈ S) (coordQ : Q →ₗ[K] K) (yW : W) (z : V) :
    mkExtend hWQ hδ₁ (coordQ.smulRight yW.1) * mkExtend hWQ hδ₂ (coordQ.smulRight z) =
      mkExtend hWQ (S.mul_mem hδ₁ hδ₂) (coordQ.smulRight (δ₂.unop yW).1) :=
  Subtype.ext <| MulOpposite.unop_injective <| LinearMap.ext fun v ↦ by
    obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.mp
      (show v ∈ W ⊔ Q by rw [hWQ.sup_eq_top]; exact Submodule.mem_top)
    let a := mkExtend hWQ hδ₁ (coordQ.smulRight yW.1)
    let b := mkExtend hWQ hδ₂ (coordQ.smulRight z)
    let c := mkExtend hWQ (S.mul_mem hδ₁ hδ₂) (coordQ.smulRight (δ₂.unop yW).1)
    change b.1.unop (a.1.unop (w + q)) = c.1.unop (w + q)
    simp only [a, b, c, map_add, mkExtend_apply_left hWQ _ _ ⟨w, hw⟩,
      mkExtend_apply_right hWQ _ _ ⟨q, hq⟩, LinearMap.smulRight_apply]
    rw [mkExtend_apply_left hWQ hδ₂ _ (δ₁.unop ⟨w, hw⟩), map_smul,
      mkExtend_apply_left hWQ hδ₂ _ yW]
    rfl

private lemma memSubgroup_restrictLinear_of_mem {W Q : Submodule K V} (hWQ : IsCompl W Q)
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (hAut : IsAutSubgroup S)
    (coordQ : Q →ₗ[K] K) {f : restrictLinearSubsemigroup W S} {y : V} (hyW : y ∈ W)
    (hf_eq : f = mkExtend hWQ (restrictLinearHom f).2 (coordQ.smulRight y)) :
    MemSubgroup f := by
  let lam : S := restrictLinearHom f
  obtain ⟨lam_inv, hlam_inv_S, hlam_mul, hinv_mul⟩ := hAut.2 lam.1 lam.2
  let yW : W := ⟨y, hyW⟩
  let y1 : W := lam_inv.unop yW
  let y2 : W := lam_inv.unop y1
  let eps := mkExtend hWQ hAut.1 (coordQ.smulRight y1.1)
  let g := mkExtend hWQ hlam_inv_S (coordQ.smulRight y2.1)
  have hlam_y1 : lam.1.unop y1 = yW :=
    congrArg (fun γ : (Module.End K W)ᵐᵒᵖ ↦ γ.unop yW) hinv_mul
  have hlam_y2 : lam.1.unop y2 = y1 :=
    congrArg (fun γ : (Module.End K W)ᵐᵒᵖ ↦ γ.unop y1) hinv_mul
  have hf_eq' : f = mkExtend hWQ lam.2 (coordQ.smulRight yW.1) := hf_eq
  have heps_idem : IsIdempotentElem eps := by
    change eps * eps = eps
    rw [mkExtend_mul_on_W hWQ hAut.1 hAut.1 coordQ y1 y1.1]
    exact Subtype.ext (MulOpposite.unop_injective rfl)
  have hfe : f * eps = f := by
    rw [hf_eq', mkExtend_mul_on_W hWQ lam.2 hAut.1 coordQ yW y1.1]
    exact Subtype.ext (MulOpposite.unop_injective rfl)
  have hef : eps * f = f := by
    rw [hf_eq', mkExtend_mul_on_W hWQ hAut.1 lam.2 coordQ y1 yW.1]
    exact Subtype.ext <| MulOpposite.unop_injective <| LinearMap.ext fun v ↦ by
      simp only [coe_mkExtend, MulOpposite.unop_op, one_mul, hlam_y1]
  have hfg : f * g = eps := by
    rw [hf_eq', mkExtend_mul_on_W hWQ lam.2 hlam_inv_S coordQ yW y2.1]
    exact Subtype.ext <| MulOpposite.unop_injective <| LinearMap.ext fun v ↦ by
      simp only [eps, coe_mkExtend, MulOpposite.unop_op, hlam_mul]; rfl
  have hgf : g * f = eps := by
    rw [hf_eq', mkExtend_mul_on_W hWQ hlam_inv_S lam.2 coordQ y2 yW.1]
    exact Subtype.ext <| MulOpposite.unop_injective <| LinearMap.ext fun v ↦ by
      simp only [eps, coe_mkExtend, MulOpposite.unop_op, hinv_mul, hlam_y2]
  exact memSubgroup_of_idempotent_inverse heps_idem hfe hef hfg hgf

private lemma memSubgroup_restrictLinear_of_notMem {W Q : Submodule K V} (hWQ : IsCompl W Q)
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (hAut : IsAutSubgroup S)
    {x₀ : Q} {coordQ : Q →ₗ[K] K} (hcoord_x₀ : coordQ x₀ = 1)
    (hcoord_span : ∀ q : Q, coordQ q • x₀ = q) {f : restrictLinearSubsemigroup W S}
    (hyW : f.1.unop x₀.1 ∉ W)
    (hf_eq : f = mkExtend hWQ (restrictLinearHom f).2 (coordQ.smulRight (f.1.unop x₀.1))) :
    MemSubgroup f := by
  let y : V := f.1.unop x₀.1
  have hyW' : y ∉ W := hyW
  let lam : S := restrictLinearHom f
  obtain ⟨lam_inv, hlam_inv_S, hlam_mul, hinv_mul⟩ := hAut.2 lam.1 lam.2
  obtain ⟨y_W, hy_W, y_Q, hy_Q, hy_sum⟩ := Submodule.mem_sup.mp
    (show y ∈ W ⊔ Q by rw [hWQ.sup_eq_top]; exact Submodule.mem_top)
  let c : K := coordQ ⟨y_Q, hy_Q⟩
  have hc_eq : y_Q = c • x₀.1 := congrArg Subtype.val (hcoord_span ⟨y_Q, hy_Q⟩).symm
  have hc_ne : c ≠ 0 := fun h0 ↦
    hyW' (by rw [← hy_sum, hc_eq, h0, zero_smul, add_zero]; exact hy_W)
  let z_inv : V := c⁻¹ • (x₀.1 - (lam_inv.unop ⟨y_W, hy_W⟩ : V))
  let g := mkExtend hWQ hlam_inv_S (coordQ.smulRight z_inv)
  let one_S := mkExtend hWQ hAut.1 (coordQ.smulRight x₀.1)
  have hone_eq : (one_S : restrictLinearSubsemigroup W S).1 = 1 :=
    MulOpposite.unop_injective <| LinearMap.ext fun v ↦ by
      obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.mp
        (show v ∈ W ⊔ Q by rw [hWQ.sup_eq_top]; exact Submodule.mem_top)
      simp only [one_S, map_add, mkExtend_apply_left hWQ hAut.1 _ ⟨w, hw⟩,
        mkExtend_apply_right hWQ hAut.1 _ ⟨q, hq⟩, MulOpposite.unop_one, LinearMap.smulRight_apply]
      have hq' : coordQ ⟨q, hq⟩ • x₀.1 = q := congrArg Subtype.val (hcoord_span ⟨q, hq⟩)
      rw [hq']; rfl
  have hone_idem : IsIdempotentElem one_S :=
    Subtype.ext (by change one_S.1 * one_S.1 = one_S.1; rw [hone_eq, mul_one])
  have hfe : f * one_S = f := Subtype.ext (by change f.1 * one_S.1 = f.1; rw [hone_eq, mul_one])
  have hef : one_S * f = f := Subtype.ext (by change one_S.1 * f.1 = f.1; rw [hone_eq, one_mul])
  have hy_decomp : y = y_W + c • x₀.1 := by rw [← hy_sum, hc_eq]
  have hfg : f * g = one_S := Subtype.ext <| MulOpposite.unop_injective <|
    LinearMap.ext fun v ↦ by
      obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.mp
        (show v ∈ W ⊔ Q by rw [hWQ.sup_eq_top]; exact Submodule.mem_top)
      change g.1.unop (f.1.unop (w + q)) = one_S.1.unop (w + q)
      have hone_app : one_S.1.unop (w + q) = w + q := by rw [hone_eq]; rfl
      rw [hone_app]
      have hf_app : f.1.unop (w + q) = (lam.1.unop ⟨w, hw⟩ : V) + coordQ ⟨q, hq⟩ • y := by
        conv_lhs => rw [hf_eq]
        simp only [map_add, mkExtend_apply_left hWQ lam.2 _ ⟨w, hw⟩,
          mkExtend_apply_right hWQ lam.2 _ ⟨q, hq⟩, LinearMap.smulRight_apply]
        rfl
      rw [hf_app, map_add, mkExtend_apply_left hWQ hlam_inv_S _ (lam.1.unop ⟨w, hw⟩)]
      have h1w : (lam_inv.unop (lam.1.unop ⟨w, hw⟩) : V) = w :=
        congrArg (fun γ : (Module.End K W)ᵐᵒᵖ ↦ (γ.unop ⟨w, hw⟩ : V)) hlam_mul
      have hgy : g.1.unop y = x₀.1 := by
        rw [hy_decomp, map_add, mkExtend_apply_left hWQ hlam_inv_S _ ⟨y_W, hy_W⟩,
          map_smul, mkExtend_apply_right hWQ hlam_inv_S _ x₀]
        simp only [LinearMap.smulRight_apply, hcoord_x₀, one_smul, z_inv]
        rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul, add_sub_cancel]
      have hq' : coordQ ⟨q, hq⟩ • x₀.1 = q := congrArg Subtype.val (hcoord_span ⟨q, hq⟩)
      rw [h1w, map_smul, hgy, hq']
  have hgf : g * f = one_S := Subtype.ext <| MulOpposite.unop_injective <|
    LinearMap.ext fun v ↦ by
      obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.mp
        (show v ∈ W ⊔ Q by rw [hWQ.sup_eq_top]; exact Submodule.mem_top)
      change f.1.unop (g.1.unop (w + q)) = one_S.1.unop (w + q)
      have hone_app : one_S.1.unop (w + q) = w + q := by rw [hone_eq]; rfl
      rw [hone_app]
      simp only [g, map_add, mkExtend_apply_left hWQ hlam_inv_S _ ⟨w, hw⟩,
        mkExtend_apply_right hWQ hlam_inv_S _ ⟨q, hq⟩, LinearMap.smulRight_apply]
      have h1w : f.1.unop (lam_inv.unop ⟨w, hw⟩ : V) = w := by
        conv_lhs => rw [hf_eq]
        rw [mkExtend_apply_left hWQ lam.2 _ (lam_inv.unop ⟨w, hw⟩)]
        exact congrArg (fun γ : (Module.End K W)ᵐᵒᵖ ↦ (γ.unop ⟨w, hw⟩ : V)) hinv_mul
      have hfz : f.1.unop z_inv = x₀.1 := by
        simp only [z_inv, map_smul, map_sub]
        have hfx₀ : f.1.unop x₀.1 = y := rfl
        have hf_ly : f.1.unop (lam_inv.unop ⟨y_W, hy_W⟩ : V) = y_W := by
          conv_lhs => rw [hf_eq]
          rw [mkExtend_apply_left hWQ lam.2 _ (lam_inv.unop ⟨y_W, hy_W⟩)]
          exact congrArg (fun γ : (Module.End K W)ᵐᵒᵖ ↦ (γ.unop ⟨y_W, hy_W⟩ : V)) hinv_mul
        rw [hfx₀, hf_ly, hy_decomp, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      have hq' : coordQ ⟨q, hq⟩ • x₀.1 = q := congrArg Subtype.val (hcoord_span ⟨q, hq⟩)
      rw [h1w, map_smul, hfz, hq']
  exact memSubgroup_of_idempotent_inverse hone_idem hfe hef hfg hgf

/-- Characterization of when `restrictLinearSubsemigroup W S` is a union of groups
(completely regular semigroup) for a nonempty subsemigroup `S ≤ (Module.End K W)ᵐᵒᵖ`: this holds
iff `S` is a union of groups and either `W = ⊤` or `Module.rank K (V ⧸ W) = 1 ∧ IsAutSubgroup S`.
-/
theorem isUnionOfGroups_restrictLinearSubsemigroup_iff {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ}
    (hS : (S : Set (Module.End K W)ᵐᵒᵖ).Nonempty) :
    IsUnionOfGroups (restrictLinearSubsemigroup W S) ↔
      IsUnionOfGroups S ∧ (W = ⊤ ∨ (Module.rank K (V ⧸ W) = 1 ∧ IsAutSubgroup S)) := by
  refine ⟨fun hcr ↦ ?_, fun ⟨hScr, hcase⟩ ↦ ?_⟩
  · have hScr : IsUnionOfGroups S :=
      hcr.of_surjective restrictLinearHom restrictLinearHom_surjective
    refine ⟨hScr, ?_⟩
    by_cases hW : W = ⊤
    · exact Or.inl hW
    · refine Or.inr ?_
      obtain ⟨Q, hWQ⟩ := Submodule.exists_isCompl W
      have hQ_ne_bot : Q ≠ ⊥ := fun hbot ↦ hW (by
        have hsup := hWQ.sup_eq_top; rwa [hbot, sup_bot_eq] at hsup)
      have hrankQ : Module.rank K Q = 1 := by
        by_contra hne1
        obtain ⟨v₁, v₂, _, φ₂, hv₁, _, _, _, _, h21, h22⟩ :=
          exists_two_linearForms_of_ne_bot_of_rank_ne_one hQ_ne_bot hne1
        obtain ⟨α, hαS⟩ := hS
        let f := mkExtend hWQ hαS (Q.subtype ∘ₗ φ₂.smulRight v₁)
        have hbij := bijOn_range_of_memSubgroup_subsemigroup (hcr f)
        have h0_mem : (0 : V) ∈ Set.range f.1.unop := ⟨0, map_zero _⟩
        have hv₁_mem : v₁.1 ∈ Set.range f.1.unop := by
          refine ⟨v₂.1, ?_⟩
          simp only [f, mkExtend_apply_right hWQ hαS _ v₂, LinearMap.comp_apply,
            LinearMap.smulRight_apply, h22, one_smul, Submodule.coe_subtype]
        have hfv₁ : f.1.unop v₁.1 = 0 := by
          simp only [f, mkExtend_apply_right hWQ hαS _ v₁, LinearMap.comp_apply,
            LinearMap.smulRight_apply, h21, zero_smul, map_zero]
        have hv₁_eq_0 : v₁.1 = 0 := hbij.injOn hv₁_mem h0_mem (hfv₁.trans (map_zero _).symm)
        exact hv₁ (Subtype.ext hv₁_eq_0)
      have hcodim : Module.rank K (V ⧸ W) = 1 :=
        (W.quotientEquivOfIsCompl Q hWQ).rank_eq.trans hrankQ
      refine ⟨hcodim, ?_⟩
      obtain ⟨u, coordQ, _, hcoord_u, _⟩ := exists_coord_of_rank_eq_one hrankQ
      rw [isAutSubgroup_iff_isRegular_and_forall_surjective hS]
      refine ⟨isRegular_of_isUnionOfGroups hScr, fun β hβS ↦ ?_⟩
      have hβ_tr : (Setoid.ker β.unop).IsTransversal (Set.range β.unop) :=
        isTransversal_range_of_memSubgroup_subsemigroup (hScr ⟨β, hβS⟩)
      have hβ_inj : Function.Injective β.unop := (LinearMap.ker_eq_bot).mp <| by
        rw [Submodule.eq_bot_iff]; intro w₁ hw₁
        by_contra hw₁_ne
        let g := mkExtend hWQ hβS (coordQ.smulRight w₁.1)
        have hbij := bijOn_range_of_memSubgroup_subsemigroup (hcr g)
        have h0_mem : (0 : V) ∈ Set.range g.1.unop := ⟨0, map_zero _⟩
        have hw₁_mem : w₁.1 ∈ Set.range g.1.unop := by
          refine ⟨u.1, ?_⟩
          simp only [g, mkExtend_apply_right hWQ hβS _ u, LinearMap.smulRight_apply, hcoord_u,
            one_smul]
        have hgw₁ : g.1.unop w₁.1 = 0 := by
          simp only [g, mkExtend_apply_left hWQ hβS _ w₁, LinearMap.mem_ker.mp hw₁,
            Submodule.coe_zero]
        have hw₁_eq_0 : w₁.1 = 0 := hbij.injOn hw₁_mem h0_mem (hgw₁.trans (map_zero _).symm)
        exact hw₁_ne (Subtype.ext hw₁_eq_0)
      have huniv : Set.range β.unop = Set.univ :=
        Setoid.isTransversal_ker_eq_univ_of_injective hβ_inj hβ_tr
      exact Set.range_eq_univ.mp huniv
  · rcases hcase with hW | ⟨hcodim, hAut⟩
    · exact hScr.of_surjective (restrictLinearEquivOfEqTop hW S).symm
        (restrictLinearEquivOfEqTop hW S).symm.surjective
    · intro f
      obtain ⟨Q, hWQ⟩ := Submodule.exists_isCompl W
      have hrankQ : Module.rank K Q = 1 :=
        (W.quotientEquivOfIsCompl Q hWQ).symm.rank_eq.trans hcodim
      obtain ⟨x₀, coordQ, _, hcoord_x₀, hcoord_span⟩ := exists_coord_of_rank_eq_one hrankQ
      have hf_eq : f = mkExtend hWQ (restrictLinearHom f).2 (coordQ.smulRight (f.1.unop x₀.1)) :=
        Subtype.ext <| MulOpposite.unop_injective <| LinearMap.ext fun v ↦ by
          obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.mp
            (show v ∈ W ⊔ Q by rw [hWQ.sup_eq_top]; exact Submodule.mem_top)
          have hq_eq : q = coordQ ⟨q, hq⟩ • x₀.1 :=
            congrArg Subtype.val (hcoord_span ⟨q, hq⟩).symm
          rw [map_add, map_add, mkExtend_apply_left hWQ (restrictLinearHom f).2 _ ⟨w, hw⟩,
            mkExtend_apply_right hWQ (restrictLinearHom f).2 _ ⟨q, hq⟩]
          change f.1.unop w + f.1.unop q = ((restrictLinearHom f).1.unop ⟨w, hw⟩ : V) +
            coordQ ⟨q, hq⟩ • f.1.unop x₀.1
          rw [coe_unop_restrictLinearHom_apply]
          conv_lhs => rw [hq_eq]
          rw [map_smul]
      by_cases hyW : f.1.unop x₀.1 ∈ W
      · exact memSubgroup_restrictLinear_of_mem hWQ hAut coordQ hyW hf_eq
      · exact memSubgroup_restrictLinear_of_notMem hWQ hAut hcoord_x₀ hcoord_span hyW hf_eq

/-- Characterization of when the full linear endomorphism monoid `(Module.End K V)ᵐᵒᵖ` is a union
of groups (completely regular semigroup): this holds iff `Module.rank K V ≤ 1`. -/
theorem isUnionOfGroups_moduleEndOp_iff :
    IsUnionOfGroups (Module.End K V)ᵐᵒᵖ ↔ Module.rank K V ≤ 1 := by
  by_cases hsub : Subsingleton V
  · refine ⟨fun _ ↦ ?_, fun _ f ↦ ?_⟩
    · rw [rank_subsingleton' K V]; exact zero_le_one
    · have hf_idem : IsIdempotentElem f :=
        MulOpposite.unop_injective (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
      exact IsIdempotentElem.memSubgroup hf_idem
  · have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    have hbot_ne_top : (⊥ : Submodule K V) ≠ ⊤ := bot_ne_top
    have hS_ne : ((⊤ : Subsemigroup (Module.End K (⊥ : Submodule K V))ᵐᵒᵖ) :
        Set (Module.End K (⊥ : Submodule K V))ᵐᵒᵖ).Nonempty := ⟨1, Subsemigroup.mem_top _⟩
    have hS_cr : IsUnionOfGroups (⊤ : Subsemigroup (Module.End K (⊥ : Submodule K V))ᵐᵒᵖ) :=
      fun x ↦ IsIdempotentElem.memSubgroup
        (Subtype.ext (MulOpposite.unop_injective
          (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)))
    have hS_aut : IsAutSubgroup (⊤ : Subsemigroup (Module.End K (⊥ : Submodule K V))ᵐᵒᵖ) :=
      isAutSubgroup_of_subsingleton hS_ne
    have htop_eq : restrictLinearSubsemigroup (⊥ : Submodule K V) ⊤ = ⊤ :=
      restrictLinearSubsemigroup_bot hS_ne
    let e : restrictLinearSubsemigroup (⊥ : Submodule K V) ⊤ ≃* (Module.End K V)ᵐᵒᵖ :=
      (MulEquiv.subsemigroupCongr htop_eq).trans Subsemigroup.topEquiv
    have hiff_res : IsUnionOfGroups (restrictLinearSubsemigroup (⊥ : Submodule K V) ⊤) ↔
        IsUnionOfGroups (Module.End K V)ᵐᵒᵖ :=
      ⟨fun h ↦ h.of_surjective e e.surjective, fun h ↦ h.of_surjective e.symm e.symm.surjective⟩
    rw [← hiff_res, isUnionOfGroups_restrictLinearSubsemigroup_iff hS_ne]
    refine ⟨fun ⟨_, hcase⟩ ↦ ?_, fun hle ↦ ⟨hS_cr, Or.inr ⟨?_, hS_aut⟩⟩⟩
    · have hcodim := (hcase.resolve_left hbot_ne_top).1
      rw [(Submodule.quotEquivOfEqBot ⊥ rfl).rank_eq] at hcodim
      exact hcodim.le
    · rw [(Submodule.quotEquivOfEqBot ⊥ rfl).rank_eq]
      exact le_antisymm hle (Cardinal.one_le_iff_pos.mpr (rank_pos_iff_nontrivial.mpr hnt))

end CompletelyRegularCharacterization

section LinearInverseCompletelyRegularWitnesses

private lemma rank_quotient_fin3Plane :
    Module.rank ℝ ((Fin 3 → ℝ) ⧸ fin3Plane) = 1 := by
  let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 2
  have hker : LinearMap.ker φ = fin3Plane := by
    ext v; simp only [LinearMap.mem_ker, φ, LinearMap.proj_apply, mem_fin3Plane_iff]
  have hsurj : Function.Surjective φ := fun c ↦
    ⟨fun i ↦ if i = 2 then c else 0, by simp only [φ, LinearMap.proj_apply, ↓reduceIte]⟩
  let e : ((Fin 3 → ℝ) ⧸ fin3Plane) ≃ₗ[ℝ] ℝ :=
    (Submodule.quotEquivOfEq fin3Plane (LinearMap.ker φ) hker.symm).trans
      (φ.quotKerEquivOfSurjective hsurj)
  exact e.rank_eq.trans (CommSemiring.rank_self ℝ)

private lemma isUnionOfGroups_of_isAutSubgroup {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (hS : IsAutSubgroup S) :
    IsUnionOfGroups S := fun f ↦ by
  obtain ⟨g, hgS, hfg, hgf⟩ := hS.2 f.1 f.2
  have hone_idem : IsIdempotentElem (⟨1, hS.1⟩ : S) := Subtype.ext (mul_one 1)
  exact memSubgroup_of_idempotent_inverse (g := ⟨g, hgS⟩) hone_idem (Subtype.ext (mul_one f.1))
    (Subtype.ext (one_mul f.1)) (Subtype.ext hfg) (Subtype.ext hgf)

/-- On `Fin 3 → ℝ` with the proper 2-dimensional plane `fin3Plane` of codimension `1` and
`S = autSubsemigroup ℝ fin3Plane`, `restrictLinearSubsemigroup fin3Plane S` is nontrivial and a
union of groups (completely regular), whereas it is not an inverse semigroup (`HasUniqueInverses`
fails). -/
theorem isUnionOfGroups_and_not_hasUniqueInverses_fin3Plane :
    Nontrivial (restrictLinearSubsemigroup fin3Plane (autSubsemigroup ℝ fin3Plane)) ∧
      IsUnionOfGroups (restrictLinearSubsemigroup fin3Plane (autSubsemigroup ℝ fin3Plane)) ∧
      ¬ HasUniqueInverses (restrictLinearSubsemigroup fin3Plane (autSubsemigroup ℝ fin3Plane)) := by
  have hne : ((autSubsemigroup ℝ fin3Plane : Set (Module.End ℝ fin3Plane)ᵐᵒᵖ)).Nonempty :=
    ⟨1, one_mem_autSubsemigroup⟩
  refine ⟨?_, ?_, ?_⟩
  · have hnt : Nontrivial (autSubsemigroup ℝ fin3Plane) := nontrivial_autSubsemigroup_fin3Plane
    obtain ⟨a, b, hab⟩ := exists_pair_ne (autSubsemigroup ℝ fin3Plane)
    obtain ⟨fa, hfa⟩ := restrictLinearHom_surjective (W := fin3Plane) a
    obtain ⟨fb, hfb⟩ := restrictLinearHom_surjective (W := fin3Plane) b
    exact ⟨⟨fa, fb, fun h ↦ hab (hfa.symm.trans ((congrArg restrictLinearHom h).trans hfb))⟩⟩
  · exact (isUnionOfGroups_restrictLinearSubsemigroup_iff hne).mpr
      ⟨isUnionOfGroups_of_isAutSubgroup isAutSubgroup_autSubsemigroup,
        Or.inr ⟨rank_quotient_fin3Plane, isAutSubgroup_autSubsemigroup⟩⟩
  · rw [hasUniqueInverses_restrictLinearSubsemigroup_iff hne]
    rintro ⟨_, htop | hrank⟩
    · exact fin3Plane_ne_bot_and_ne_top.2 htop
    · rw [rank_fin_fun] at hrank
      norm_num at hrank

/-- On the 1-dimensional space `Fin 1 → ℝ`, the full linear endomorphism monoid
`(Module.End ℝ (Fin 1 → ℝ))ᵐᵒᵖ` has unique inverses and is a union of groups, and for any proper
subspace `W = ⊥` with `S = ⊤`, `restrictLinearSubsemigroup` has unique inverses. -/
theorem hasUniqueInverses_and_isUnionOfGroups_moduleEndOp_fin1 :
    HasUniqueInverses (Module.End ℝ (Fin 1 → ℝ))ᵐᵒᵖ ∧
      IsUnionOfGroups (Module.End ℝ (Fin 1 → ℝ))ᵐᵒᵖ ∧
      HasUniqueInverses (restrictLinearSubsemigroup (⊥ : Submodule ℝ (Fin 1 → ℝ))
        (⊤ : Subsemigroup (Module.End ℝ (⊥ : Submodule ℝ (Fin 1 → ℝ)))ᵐᵒᵖ)) := by
  have hrank1 : Module.rank ℝ (Fin 1 → ℝ) = 1 := by
    rw [rank_fin_fun]; norm_num
  have hinv_end : HasUniqueInverses (Module.End ℝ (Fin 1 → ℝ))ᵐᵒᵖ :=
    hasUniqueInverses_moduleEndOp_iff.mpr hrank1.le
  have hcr_end : IsUnionOfGroups (Module.End ℝ (Fin 1 → ℝ))ᵐᵒᵖ :=
    isUnionOfGroups_moduleEndOp_iff.mpr hrank1.le
  have hS_ne : ((⊤ : Subsemigroup (Module.End ℝ (⊥ : Submodule ℝ (Fin 1 → ℝ)))ᵐᵒᵖ) :
      Set (Module.End ℝ (⊥ : Submodule ℝ (Fin 1 → ℝ)))ᵐᵒᵖ).Nonempty := ⟨1, Subsemigroup.mem_top _⟩
  have hS_inv :
      HasUniqueInverses (⊤ : Subsemigroup (Module.End ℝ (⊥ : Submodule ℝ (Fin 1 → ℝ)))ᵐᵒᵖ) := by
    rw [hasUniqueInverses_iff_isRegular_and_comm]
    exact ⟨fun _ ↦ ⟨⟨1, Subsemigroup.mem_top _⟩,
        Subtype.ext (MulOpposite.unop_injective (LinearMap.ext fun _ ↦ Subsingleton.elim _ _))⟩,
      fun _ _ _ _ ↦
        Subtype.ext (MulOpposite.unop_injective (LinearMap.ext fun _ ↦ Subsingleton.elim _ _))⟩
  exact ⟨hinv_end, hcr_end,
    (hasUniqueInverses_restrictLinearSubsemigroup_iff hS_ne).mpr ⟨hS_inv, Or.inr hrank1⟩⟩

/-- On the 2-dimensional space `Fin 2 → ℝ`, the full linear endomorphism monoid
`(Module.End ℝ (Fin 2 → ℝ))ᵐᵒᵖ` is neither an inverse semigroup nor a union of groups. -/
theorem not_hasUniqueInverses_and_not_isUnionOfGroups_moduleEndOp_fin2 :
    ¬ HasUniqueInverses (Module.End ℝ (Fin 2 → ℝ))ᵐᵒᵖ ∧
      ¬ IsUnionOfGroups (Module.End ℝ (Fin 2 → ℝ))ᵐᵒᵖ := by
  have hnot_le : ¬ Module.rank ℝ (Fin 2 → ℝ) ≤ 1 := by
    rw [rank_fin_fun]; norm_num
  exact ⟨fun h ↦ hnot_le (hasUniqueInverses_moduleEndOp_iff.mp h),
    fun h ↦ hnot_le (isUnionOfGroups_moduleEndOp_iff.mp h)⟩

/-- Sharpness of the nonemptiness assumption `(S : Set _).Nonempty` in
`hasUniqueInverses_restrictLinearSubsemigroup_iff` and
`isUnionOfGroups_restrictLinearSubsemigroup_iff`: on `Fin 3 → ℝ` with `W = ⊥` and `S = ⊥`,
`restrictLinearSubsemigroup ⊥ ⊥` vacuously satisfies both `HasUniqueInverses` and
`IsUnionOfGroups`, whereas `⊥ ≠ ⊤`, `Module.rank ℝ (Fin 3 → ℝ) ≠ 1`, and
`Module.rank ℝ ((Fin 3 → ℝ) ⧸ ⊥) ≠ 1`. -/
theorem exists_empty_subsemigroup_hasUniqueInverses_and_isUnionOfGroups :
    HasUniqueInverses (restrictLinearSubsemigroup (⊥ : Submodule ℝ (Fin 3 → ℝ))
        (⊥ : Subsemigroup (Module.End ℝ (⊥ : Submodule ℝ (Fin 3 → ℝ)))ᵐᵒᵖ)) ∧
      IsUnionOfGroups (restrictLinearSubsemigroup (⊥ : Submodule ℝ (Fin 3 → ℝ))
        (⊥ : Subsemigroup (Module.End ℝ (⊥ : Submodule ℝ (Fin 3 → ℝ)))ᵐᵒᵖ)) ∧
      (⊥ : Submodule ℝ (Fin 3 → ℝ)) ≠ ⊤ ∧
      Module.rank ℝ (Fin 3 → ℝ) ≠ 1 ∧
      Module.rank ℝ ((Fin 3 → ℝ) ⧸ (⊥ : Submodule ℝ (Fin 3 → ℝ))) ≠ 1 := by
  have hempty : ∀ x : restrictLinearSubsemigroup (⊥ : Submodule ℝ (Fin 3 → ℝ)) ⊥, False :=
    fun x ↦ Subsemigroup.notMem_bot (restrictLinearHom x).2
  have hrank_ne : Module.rank ℝ (Fin 3 → ℝ) ≠ 1 := by rw [rank_fin_fun]; norm_num
  refine ⟨fun x ↦ (hempty x).elim, fun x ↦ (hempty x).elim, bot_ne_top, hrank_ne, ?_⟩
  rwa [(Submodule.quotEquivOfEqBot (⊥ : Submodule ℝ (Fin 3 → ℝ)) rfl).rank_eq]

end LinearInverseCompletelyRegularWitnesses

end Papers.arxiv_2303_03861
