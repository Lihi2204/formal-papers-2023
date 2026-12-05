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
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Inverse Semigroup Characterizations of $L_{\mathbb{S}(W)}(V)$ and $L(V)$

This module formalizes the inverse-semigroup characterizations (`Semigroup.HasUniqueInverses`) for
the restricted linear transformation semigroup $L_{\mathbb{S}(W)}(V)$ and the full linear
endomorphism monoid $L(V) = (\mathrm{End}_K(V))^{\mathrm{op}}$ in Section 4 of Mosarof
Sarkar and Shubh N. Singh (`arXiv:2303.03861v1`), along with reusable complement-extension helpers.

## Main declarations

- `exists_two_linearForms_of_ne_bot_of_rank_ne_one`, `exists_coord_of_rank_eq_one`,
  `extendFromCompl`, `mkExtend`.
- `hasUniqueInverses_restrictLinearSubsemigroup_iff`.
- `hasUniqueInverses_moduleEndOp_iff`.

## Source correspondence

- `main.tex` (`arXiv:2303.03861v1`), Section 4 (L925–1089):
  -  (L927–933): `hasUniqueInverses_restrictLinearSubsemigroup_iff`.
  - Unlabeled inverse-semigroup proposition for $L(V)$ (L1078–1080):
    `hasUniqueInverses_moduleEndOp_iff`.

## Formalization Notes

None (in Lean, `Subsemigroup` allows the empty subsemigroup `⊥`, so the characterization for
`restrictLinearSubsemigroup W S` carries the standing semigroup nonemptiness hypothesis
`(S : Set _).Nonempty`).
-/

@[expose] public section

namespace Papers.arxiv_2303_03861

open Semigroup Monoid

section LinearDecompositionHelpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma exists_idempotent_in_subsemigroup {W : Type*} [AddCommGroup W] [Module K W]
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (hreg : IsRegular S)
    (hS : (S : Set (Module.End K W)ᵐᵒᵖ).Nonempty) :
    ∃ α ∈ S, IsIdempotentElem α := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hreg ⟨a, ha⟩
  have h1 : a * b.1 * a = a := congrArg Subtype.val hb.eq
  refine ⟨a * b.1, S.mul_mem ha b.2, ?_⟩
  change (a * b.1) * (a * b.1) = a * b.1
  calc (a * b.1) * (a * b.1) = (a * b.1 * a) * b.1 := by simp only [mul_assoc]
    _ = a * b.1 := by rw [h1]

private noncomputable def spanCoordEquiv {M : Type*} [AddCommGroup M] [Module K M]
    {u : M} (hu : u ≠ 0) : K ≃ₗ[K] Submodule.span K {u} :=
  LinearEquiv.ofBijective
    (((LinearMap.id : K →ₗ[K] K).smulRight u).codRestrict (Submodule.span K {u})
      (fun c ↦ Submodule.mem_span_singleton.mpr ⟨c, rfl⟩))
    ⟨fun c₁ c₂ h ↦ by
      have hsub : (c₁ - c₂) • u = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact congrArg Subtype.val h
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu),
     fun ⟨x, hx⟩ ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      exact ⟨c, rfl⟩⟩

private lemma spanCoordEquiv_symm_self {M : Type*} [AddCommGroup M] [Module K M]
    {u : M} (hu : u ≠ 0) :
    (spanCoordEquiv (K := K) hu).symm ⟨u, Submodule.mem_span_singleton_self u⟩ = 1 :=
  (spanCoordEquiv (K := K) hu).symm_apply_eq.mpr (Subtype.ext (one_smul K u).symm)

/-- Every nonzero subspace `Q ≤ V` of rank `≠ 1` contains two nonzero distinct vectors
separated by dual linear forms `φ₁, φ₂ : Q →ₗ[K] K`. -/
theorem exists_two_linearForms_of_ne_bot_of_rank_ne_one {Q : Submodule K V}
    (hQ_ne_bot : Q ≠ ⊥) (hrank : Module.rank K Q ≠ 1) :
    ∃ (v₁ v₂ : Q) (φ₁ φ₂ : Q →ₗ[K] K),
      v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ v₁ ≠ v₂ ∧
      φ₁ v₁ = 1 ∧ φ₁ v₂ = 0 ∧ φ₂ v₁ = 0 ∧ φ₂ v₂ = 1 := by
  have hnt : Nontrivial Q := (Submodule.nontrivial_iff_ne_bot).mpr hQ_ne_bot
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : Q)
  obtain ⟨Q₂, hQ₂⟩ := Submodule.exists_isCompl (Submodule.span K {v₁})
  have hQ₂_ne_bot : Q₂ ≠ ⊥ := fun hbot ↦ hrank <| by
    have htop : Submodule.span K {v₁} = ⊤ := by
      have hsup := hQ₂.sup_eq_top
      rwa [hbot, sup_bot_eq] at hsup
    rw [rank_eq_one_iff]
    exact ⟨v₁, hv₁, fun x ↦ Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top)⟩
  have hnt₂ : Nontrivial Q₂ := (Submodule.nontrivial_iff_ne_bot).mpr hQ₂_ne_bot
  obtain ⟨v₂', hv₂'⟩ := exists_ne (0 : Q₂)
  obtain ⟨Q₃, hQ₃⟩ := Submodule.exists_isCompl (Submodule.span K {v₂'})
  have hv₂ : v₂'.1 ≠ 0 := fun h0 ↦ hv₂' (Subtype.ext h0)
  have hv12_ne : v₁ ≠ v₂'.1 := fun heq ↦ by
    have hmem : v₁ ∈ Submodule.span K {v₁} ⊓ Q₂ :=
      ⟨Submodule.mem_span_singleton_self v₁, heq ▸ v₂'.2⟩
    rw [hQ₂.inf_eq_bot, Submodule.mem_bot] at hmem
    exact hv₁ hmem
  let c₁ : Submodule.span K {v₁} →ₗ[K] K := (spanCoordEquiv (K := K) hv₁).symm.toLinearMap
  let c₂ : Submodule.span K {v₂'} →ₗ[K] K := (spanCoordEquiv (K := K) hv₂').symm.toLinearMap
  let p₂ : Q₂ →ₗ[K] K := c₂ ∘ₗ (Submodule.span K {v₂'}).projectionOnto Q₃ hQ₃
  let φ₁ : Q →ₗ[K] K := c₁ ∘ₗ (Submodule.span K {v₁}).projectionOnto Q₂ hQ₂
  let φ₂ : Q →ₗ[K] K := p₂ ∘ₗ Q₂.projectionOnto (Submodule.span K {v₁}) hQ₂.symm
  have hv₁_mem : v₁ ∈ Submodule.span K {v₁} := Submodule.mem_span_singleton_self v₁
  have hv₂_mem : v₂' ∈ Submodule.span K {v₂'} := Submodule.mem_span_singleton_self v₂'
  refine ⟨v₁, v₂'.1, φ₁, φ₂, hv₁, hv₂, hv12_ne, ?_, ?_, ?_, ?_⟩
  · simp only [φ₁, LinearMap.comp_apply,
      Submodule.projectionOnto_apply_of_mem_left hQ₂ hv₁_mem, c₁, LinearEquiv.coe_coe,
      spanCoordEquiv_symm_self]
  · simp only [φ₁, LinearMap.comp_apply,
      Submodule.projectionOnto_apply_of_mem_right hQ₂ v₂'.2, map_zero]
  · simp only [φ₂, LinearMap.comp_apply,
      Submodule.projectionOnto_apply_of_mem_right hQ₂.symm hv₁_mem, map_zero]
  · have hproj : Q₂.projectionOnto (Submodule.span K {v₁}) hQ₂.symm v₂'.1 = v₂' :=
      Submodule.projectionOnto_apply_of_mem_left hQ₂.symm v₂'.2
    simp only [φ₂, LinearMap.comp_apply, hproj, p₂,
      Submodule.projectionOnto_apply_of_mem_left hQ₃ hv₂_mem, c₂, LinearEquiv.coe_coe,
      spanCoordEquiv_symm_self]

/-- Every 1-dimensional subspace `Q ≤ V` admits a nonzero generator `u : Q` and coordinate
functional `coordQ : Q →ₗ[K] K` with `coordQ u = 1` and `coordQ q • u = q`. -/
theorem exists_coord_of_rank_eq_one {Q : Submodule K V} (hrank : Module.rank K Q = 1) :
    ∃ (u : Q) (coordQ : Q →ₗ[K] K),
      u ≠ 0 ∧ coordQ u = 1 ∧ ∀ q : Q, coordQ q • u = q := by
  obtain ⟨u, hu_ne, hu_span⟩ := rank_eq_one_iff.mp hrank
  have hspan_top : Submodule.span K {u} = ⊤ := by
    rw [Submodule.eq_top_iff']; intro q
    exact Submodule.mem_span_singleton.mpr (hu_span q)
  let e : Q ≃ₗ[K] K :=
    (LinearEquiv.ofTop (Submodule.span K {u}) hspan_top).symm.trans
      (spanCoordEquiv (K := K) hu_ne).symm
  have he_u : e u = 1 := spanCoordEquiv_symm_self (K := K) hu_ne
  refine ⟨u, e.toLinearMap, hu_ne, he_u, fun q ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hu_span q
  change e (c • u) • u = c • u
  rw [map_smul, he_u, smul_eq_mul, mul_one]

/-- Extends `α : Module.End K W` and `ψ : Q →ₗ[K] V` across a subspace complement
`IsCompl W Q` to an endomorphism of `V`. -/
noncomputable def extendFromCompl {W Q : Submodule K V} (hWQ : IsCompl W Q)
    (α : Module.End K W) (ψ : Q →ₗ[K] V) : Module.End K V :=
  ((W.subtype ∘ₗ α).coprod ψ) ∘ₗ (W.prodEquivOfIsCompl Q hWQ).symm.toLinearMap

/-- Evaluation of `extendFromCompl` on `W`. -/
@[simp, grind =] theorem extendFromCompl_apply_left {W Q : Submodule K V} (hWQ : IsCompl W Q)
    (α : Module.End K W) (ψ : Q →ₗ[K] V) (w : W) :
    extendFromCompl hWQ α ψ w.1 = (α w : V) := by
  simp only [extendFromCompl, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Submodule.prodEquivOfIsCompl_symm_apply_left W Q hWQ w, LinearMap.coprod_apply,
    Submodule.coe_subtype, map_zero, add_zero]

/-- Evaluation of `extendFromCompl` on the complement `Q`. -/
@[simp, grind =] theorem extendFromCompl_apply_right {W Q : Submodule K V} (hWQ : IsCompl W Q)
    (α : Module.End K W) (ψ : Q →ₗ[K] V) (q : Q) :
    extendFromCompl hWQ α ψ q.1 = ψ q := by
  simp only [extendFromCompl, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Submodule.prodEquivOfIsCompl_symm_apply_right W Q hWQ q, LinearMap.coprod_apply,
    map_zero, zero_add]

/-- `extendFromCompl` leaves `W` invariant. -/
theorem extendFromCompl_mapsTo {W Q : Submodule K V} (hWQ : IsCompl W Q)
    (α : Module.End K W) (ψ : Q →ₗ[K] V) :
    ∀ w ∈ W, extendFromCompl hWQ α ψ w ∈ W := fun w hw ↦ by
  rw [extendFromCompl_apply_left hWQ α ψ ⟨w, hw⟩]; exact SetLike.coe_mem _

/-- Restricting `extendFromCompl hWQ α ψ` to `W` recovers `MulOpposite.op α`. -/
@[simp, grind =]
theorem restrictModuleEndOp_extendFromCompl {W Q : Submodule K V} (hWQ : IsCompl W Q)
    (α : Module.End K W) (ψ : Q →ₗ[K] V) :
    restrictModuleEndOp (extendFromCompl hWQ α ψ) (extendFromCompl_mapsTo hWQ α ψ) =
      MulOpposite.op α :=
  MulOpposite.unop_injective <| LinearMap.ext fun w ↦ Subtype.ext <| by
    simp only [unop_restrictModuleEndOp_apply, extendFromCompl_apply_left, MulOpposite.unop_op]

/-- Packages `extendFromCompl` as an element of `restrictLinearSubsemigroup W S`. -/
noncomputable def mkExtend {W Q : Submodule K V} (hWQ : IsCompl W Q)
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} {α : (Module.End K W)ᵐᵒᵖ} (hαS : α ∈ S)
    (ψ : Q →ₗ[K] V) : restrictLinearSubsemigroup W S :=
  mkRestrictLinear (extendFromCompl hWQ α.unop ψ) (extendFromCompl_mapsTo hWQ α.unop ψ)
    (by rw [restrictModuleEndOp_extendFromCompl]; exact MulOpposite.op_unop α ▸ hαS)

/-- Underlying `(Module.End K V)ᵐᵒᵖ` element of `mkExtend`. -/
@[simp, grind =] theorem coe_mkExtend {W Q : Submodule K V} (hWQ : IsCompl W Q)
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} {α : (Module.End K W)ᵐᵒᵖ} (hαS : α ∈ S)
    (ψ : Q →ₗ[K] V) :
    ((mkExtend hWQ hαS ψ : restrictLinearSubsemigroup W S) : (Module.End K V)ᵐᵒᵖ) =
      MulOpposite.op (extendFromCompl hWQ α.unop ψ) :=
  coe_mkRestrictLinear _ _ _

/-- Evaluation of `mkExtend` on `W`. -/
@[grind =] theorem mkExtend_apply_left {W Q : Submodule K V} (hWQ : IsCompl W Q)
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} {α : (Module.End K W)ᵐᵒᵖ} (hαS : α ∈ S)
    (ψ : Q →ₗ[K] V) (w : W) :
    (mkExtend hWQ hαS ψ).1.unop w.1 = (α.unop w : V) := by
  rw [coe_mkExtend]; exact extendFromCompl_apply_left hWQ α.unop ψ w

/-- Evaluation of `mkExtend` on the complement `Q`. -/
@[grind =] theorem mkExtend_apply_right {W Q : Submodule K V} (hWQ : IsCompl W Q)
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} {α : (Module.End K W)ᵐᵒᵖ} (hαS : α ∈ S)
    (ψ : Q →ₗ[K] V) (q : Q) :
    (mkExtend hWQ hαS ψ).1.unop q.1 = ψ q := by
  rw [coe_mkExtend]; exact extendFromCompl_apply_right hWQ α.unop ψ q

end LinearDecompositionHelpers

section InverseSemigroupCharacterization

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma rank_quotient_eq_one_of_hasUniqueInverses {W : Submodule K V} (hW : W ≠ ⊤)
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ} (hS : (S : Set (Module.End K W)ᵐᵒᵖ).Nonempty)
    (hinv : HasUniqueInverses (restrictLinearSubsemigroup W S)) :
    Module.rank K (V ⧸ W) = 1 := by
  obtain ⟨hreg, hcomm⟩ := hasUniqueInverses_iff_isRegular_and_comm.mp hinv
  have hSreg : IsRegular S := hreg.of_surjective restrictLinearHom restrictLinearHom_surjective
  obtain ⟨α, hαS, hα_idem⟩ := exists_idempotent_in_subsemigroup hSreg hS
  have hα_pt : ∀ w : W, α.unop (α.unop w) = α.unop w := fun w ↦
    congrArg (fun γ : (Module.End K W)ᵐᵒᵖ ↦ γ.unop w) hα_idem.eq
  obtain ⟨Q, hWQ⟩ := Submodule.exists_isCompl W
  have hQ_ne_bot : Q ≠ ⊥ := fun hbot ↦ hW (by
    have hsup := hWQ.sup_eq_top; rwa [hbot, sup_bot_eq] at hsup)
  have hrankQ : Module.rank K Q = 1 := by
    by_contra hne1
    obtain ⟨v₁, v₂, φ₁, φ₂, _, _, hv12_ne, h11, h12, h21, h22⟩ :=
      exists_two_linearForms_of_ne_bot_of_rank_ne_one hQ_ne_bot hne1
    let φ : Q →ₗ[K] K := φ₁ + φ₂
    have hφ_v₁ : φ v₁ = 1 := by simp only [φ, LinearMap.add_apply, h11, h21, add_zero]
    have hφ_v₂ : φ v₂ = 1 := by simp only [φ, LinearMap.add_apply, h12, h22, zero_add]
    let f := mkExtend hWQ hαS (Q.subtype ∘ₗ φ.smulRight v₁)
    let g := mkExtend hWQ hαS (Q.subtype ∘ₗ φ.smulRight v₂)
    have hidem : ∀ (u : Q) (hu : φ u = 1),
        IsIdempotentElem (mkExtend hWQ hαS (Q.subtype ∘ₗ φ.smulRight u)) := fun u hu ↦
      Subtype.ext <| MulOpposite.unop_injective <| LinearMap.ext fun x ↦ by
        obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.mp
          (show x ∈ W ⊔ Q by rw [hWQ.sup_eq_top]; exact Submodule.mem_top)
        let h := mkExtend hWQ hαS (Q.subtype ∘ₗ φ.smulRight u)
        change h.1.unop (h.1.unop (w + q)) = h.1.unop (w + q)
        simp only [h, map_add, mkExtend_apply_left hWQ hαS _ ⟨w, hw⟩,
          mkExtend_apply_right hWQ hαS _ ⟨q, hq⟩, LinearMap.comp_apply, LinearMap.smulRight_apply]
        rw [mkExtend_apply_left hWQ hαS _ (α.unop ⟨w, hw⟩), hα_pt ⟨w, hw⟩,
          Submodule.coe_subtype]
        change ↑(α.unop ⟨w, hw⟩) + h.1.unop (φ ⟨q, hq⟩ • u).1 =
          ↑(α.unop ⟨w, hw⟩) + (φ ⟨q, hq⟩ • u).1
        rw [mkExtend_apply_right hWQ hαS _ (φ ⟨q, hq⟩ • u)]
        simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, map_smul, hu, one_smul,
          Submodule.coe_subtype, Submodule.coe_smul]
    have hmul_eq : g.1.unop (f.1.unop v₁.1) = f.1.unop (g.1.unop v₁.1) :=
      congrArg (fun γ : restrictLinearSubsemigroup W S ↦ γ.1.unop v₁.1)
        (hcomm (hidem v₁ hφ_v₁) (hidem v₂ hφ_v₂))
    simp only [f, g, mkExtend_apply_right hWQ hαS _ v₁, LinearMap.comp_apply,
      LinearMap.smulRight_apply, hφ_v₁, one_smul, Submodule.coe_subtype,
      mkExtend_apply_right hWQ hαS _ v₂, hφ_v₂] at hmul_eq
    exact hv12_ne (Subtype.ext hmul_eq.symm)
  exact (W.quotientEquivOfIsCompl Q hWQ).rank_eq.trans hrankQ

/-- Characterization of when `restrictLinearSubsemigroup W S` has unique inverses (is an
inverse semigroup) for a nonempty subsemigroup `S ≤ (Module.End K W)ᵐᵒᵖ`: this holds iff `S` has
unique inverses and either `W = ⊤` or `Module.rank K V = 1`. -/
theorem hasUniqueInverses_restrictLinearSubsemigroup_iff {W : Submodule K V}
    {S : Subsemigroup (Module.End K W)ᵐᵒᵖ}
    (hS : (S : Set (Module.End K W)ᵐᵒᵖ).Nonempty) :
    HasUniqueInverses (restrictLinearSubsemigroup W S) ↔
      HasUniqueInverses S ∧ (W = ⊤ ∨ Module.rank K V = 1) := by
  refine ⟨fun hinv ↦ ?_, fun ⟨hSinv, hcase⟩ ↦ ?_⟩
  · refine ⟨hinv.of_surjective restrictLinearHom restrictLinearHom_surjective, ?_⟩
    by_cases hW : W = ⊤
    · exact Or.inl hW
    · refine Or.inr ?_
      have hcodim : Module.rank K (V ⧸ W) = 1 :=
        rank_quotient_eq_one_of_hasUniqueInverses hW hS hinv
      obtain ⟨hreg, hcomm⟩ := hasUniqueInverses_iff_isRegular_and_comm.mp hinv
      have hSreg : IsRegular S := hreg.of_surjective restrictLinearHom restrictLinearHom_surjective
      obtain ⟨α, hαS, hα_idem⟩ := exists_idempotent_in_subsemigroup hSreg hS
      have hα_pt : ∀ w : W, α.unop (α.unop w) = α.unop w := fun w ↦
        congrArg (fun γ : (Module.End K W)ᵐᵒᵖ ↦ γ.unop w) hα_idem.eq
      obtain ⟨Q, hWQ⟩ := Submodule.exists_isCompl W
      have hrankQ : Module.rank K Q = 1 :=
        (W.quotientEquivOfIsCompl Q hWQ).symm.rank_eq.trans hcodim
      obtain ⟨u, coordQ, _, hcoord_u, _⟩ := exists_coord_of_rank_eq_one hrankQ
      have hW_bot : W = ⊥ := by
        by_contra hW_ne_bot
        by_cases hα_id : α.unop = LinearMap.id
        · have hntW : Nontrivial W := (Submodule.nontrivial_iff_ne_bot).mpr hW_ne_bot
          obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
          let f := mkExtend hWQ hαS 0
          let g := mkExtend hWQ hαS (coordQ.smulRight w₀.1)
          have hf_idem : IsIdempotentElem f := Subtype.ext <| MulOpposite.unop_injective <|
            LinearMap.ext fun x ↦ by
              obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.mp
                (show x ∈ W ⊔ Q by rw [hWQ.sup_eq_top]; exact Submodule.mem_top)
              change f.1.unop (f.1.unop (w + q)) = f.1.unop (w + q)
              simp only [f, map_add, mkExtend_apply_left hWQ hαS _ ⟨w, hw⟩,
                mkExtend_apply_right hWQ hαS _ ⟨q, hq⟩, LinearMap.zero_apply, add_zero,
                mkExtend_apply_left hWQ hαS _ (α.unop ⟨w, hw⟩), hα_pt ⟨w, hw⟩]
          have hg_idem : IsIdempotentElem g := Subtype.ext <| MulOpposite.unop_injective <|
            LinearMap.ext fun x ↦ by
              obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.mp
                (show x ∈ W ⊔ Q by rw [hWQ.sup_eq_top]; exact Submodule.mem_top)
              change g.1.unop (g.1.unop (w + q)) = g.1.unop (w + q)
              simp only [g, map_add, mkExtend_apply_left hWQ hαS _ ⟨w, hw⟩,
                mkExtend_apply_right hWQ hαS _ ⟨q, hq⟩, LinearMap.smulRight_apply]
              rw [mkExtend_apply_left hWQ hαS _ (α.unop ⟨w, hw⟩), hα_pt ⟨w, hw⟩, map_smul,
                mkExtend_apply_left hWQ hαS _ w₀, hα_id]
              rfl
          have hmul_eq : g.1.unop (f.1.unop u.1) = f.1.unop (g.1.unop u.1) :=
            congrArg (fun γ : restrictLinearSubsemigroup W S ↦ γ.1.unop u.1)
              (hcomm hf_idem hg_idem)
          simp only [f, g, mkExtend_apply_right hWQ hαS _ u, LinearMap.zero_apply, map_zero,
            LinearMap.smulRight_apply, hcoord_u, one_smul, mkExtend_apply_left hWQ hαS _ w₀,
            hα_id] at hmul_eq
          exact hw₀ (Subtype.ext hmul_eq.symm)
        · have hex : ∃ w₁ : W, α.unop w₁ ≠ w₁ := by
            by_contra hall; push Not at hall; exact hα_id (LinearMap.ext hall)
          obtain ⟨w₁, hw₁⟩ := hex
          let w' : W := w₁ - α.unop w₁
          have hw'_ne : w' ≠ 0 := sub_ne_zero.mpr hw₁.symm
          have hαw' : α.unop w' = 0 := by simp only [w', map_sub, hα_pt w₁, sub_self]
          let f := mkExtend hWQ hαS (coordQ.smulRight u.1)
          let g := mkExtend hWQ hαS (coordQ.smulRight (w'.1 + u.1))
          have hf_idem : IsIdempotentElem f := Subtype.ext <| MulOpposite.unop_injective <|
            LinearMap.ext fun x ↦ by
              obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.mp
                (show x ∈ W ⊔ Q by rw [hWQ.sup_eq_top]; exact Submodule.mem_top)
              change f.1.unop (f.1.unop (w + q)) = f.1.unop (w + q)
              simp only [f, map_add, mkExtend_apply_left hWQ hαS _ ⟨w, hw⟩,
                mkExtend_apply_right hWQ hαS _ ⟨q, hq⟩, LinearMap.smulRight_apply]
              rw [mkExtend_apply_left hWQ hαS _ (α.unop ⟨w, hw⟩), hα_pt ⟨w, hw⟩, map_smul,
                mkExtend_apply_right hWQ hαS _ u, LinearMap.smulRight_apply, hcoord_u, one_smul]
          have hg_idem : IsIdempotentElem g := Subtype.ext <| MulOpposite.unop_injective <|
            LinearMap.ext fun x ↦ by
              obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.mp
                (show x ∈ W ⊔ Q by rw [hWQ.sup_eq_top]; exact Submodule.mem_top)
              change g.1.unop (g.1.unop (w + q)) = g.1.unop (w + q)
              simp only [g, map_add, mkExtend_apply_left hWQ hαS _ ⟨w, hw⟩,
                mkExtend_apply_right hWQ hαS _ ⟨q, hq⟩, LinearMap.smulRight_apply]
              rw [mkExtend_apply_left hWQ hαS _ (α.unop ⟨w, hw⟩), hα_pt ⟨w, hw⟩, map_smul,
                map_add, mkExtend_apply_left hWQ hαS _ w', hαw', Submodule.coe_zero, zero_add,
                mkExtend_apply_right hWQ hαS _ u, LinearMap.smulRight_apply, hcoord_u, one_smul]
          have hmul_eq : g.1.unop (f.1.unop u.1) = f.1.unop (g.1.unop u.1) :=
            congrArg (fun γ : restrictLinearSubsemigroup W S ↦ γ.1.unop u.1)
              (hcomm hf_idem hg_idem)
          simp only [f, g, mkExtend_apply_right hWQ hαS _ u, LinearMap.smulRight_apply, hcoord_u,
            one_smul, map_add, mkExtend_apply_left hWQ hαS _ w', hαw', Submodule.coe_zero,
            zero_add] at hmul_eq
          have hw'0 : w'.1 = 0 := by
            have := congrArg (· - u.1) hmul_eq
            simpa only [add_sub_cancel_right, sub_self] using this
          exact hw'_ne (Subtype.ext hw'0)
      rw [hW_bot, (Submodule.quotEquivOfEqBot ⊥ rfl).rank_eq] at hcodim
      exact hcodim
  · rcases hcase with hW | hrank1
    · exact hSinv.of_surjective (restrictLinearEquivOfEqTop hW S).symm
        (restrictLinearEquivOfEqTop hW S).symm.surjective
    · by_cases hW_top : W = ⊤
      · exact hSinv.of_surjective (restrictLinearEquivOfEqTop hW_top S).symm
          (restrictLinearEquivOfEqTop hW_top S).symm.surjective
      · obtain ⟨v₀, _, hv₀_span⟩ := rank_eq_one_iff.mp hrank1
        have hW_bot : W = ⊥ := by
          rw [Submodule.eq_bot_iff]; intro w hw
          by_contra hw_ne
          obtain ⟨c, hc⟩ := hv₀_span w
          have hc_ne : c ≠ 0 := fun h0 ↦ hw_ne (by rw [← hc, h0, zero_smul])
          have hv₀_mem : v₀ ∈ W := by
            have : c⁻¹ • (c • v₀) ∈ W := W.smul_mem c⁻¹ (hc ▸ hw)
            rwa [inv_smul_smul₀ hc_ne] at this
          apply hW_top; rw [Submodule.eq_top_iff']; intro x
          obtain ⟨d, rfl⟩ := hv₀_span x
          exact W.smul_mem d hv₀_mem
        subst hW_bot
        have htop_sub : restrictLinearSubsemigroup (⊥ : Submodule K V) S = ⊤ :=
          restrictLinearSubsemigroup_bot hS
        have hEnd_inv : HasUniqueInverses (Module.End K V)ᵐᵒᵖ := by
          rw [hasUniqueInverses_iff_isRegular_and_comm]
          refine ⟨isRegular_moduleEndOp, fun e₁ e₂ _ _ ↦ ?_⟩
          have hscalar : ∀ f : Module.End K V, ∃ c : K, ∀ x : V, f x = c • x := fun f ↦ by
            obtain ⟨c, hc⟩ := hv₀_span (f v₀)
            refine ⟨c, fun x ↦ ?_⟩
            obtain ⟨d, rfl⟩ := hv₀_span x
            rw [map_smul, ← hc, smul_comm]
          obtain ⟨c₁, hc₁⟩ := hscalar e₁.unop
          obtain ⟨c₂, hc₂⟩ := hscalar e₂.unop
          exact MulOpposite.unop_injective <| LinearMap.ext fun x ↦ by
            change e₂.unop (e₁.unop x) = e₁.unop (e₂.unop x)
            rw [hc₁ x, hc₂ (c₁ • x), hc₂ x, hc₁ (c₂ • x), smul_smul, smul_smul, mul_comm]
        exact hEnd_inv.of_surjective
          ((Subsemigroup.topEquiv.symm).trans (MulEquiv.subsemigroupCongr htop_sub.symm))
          ((Subsemigroup.topEquiv.symm).trans (MulEquiv.subsemigroupCongr htop_sub.symm)).surjective

/-- Characterization of when the full linear endomorphism monoid `(Module.End K V)ᵐᵒᵖ` has unique
inverses (is an inverse semigroup): this holds iff `Module.rank K V ≤ 1`. -/
theorem hasUniqueInverses_moduleEndOp_iff :
    HasUniqueInverses (Module.End K V)ᵐᵒᵖ ↔ Module.rank K V ≤ 1 := by
  by_cases hsub : Subsingleton V
  · refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [rank_subsingleton' K V]; exact zero_le_one
    · rw [hasUniqueInverses_iff_isRegular_and_comm]
      exact ⟨isRegular_moduleEndOp, fun _ _ _ _ ↦
        MulOpposite.unop_injective (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩
  · have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    have hbot_ne_top : (⊥ : Submodule K V) ≠ ⊤ := bot_ne_top
    have hS_ne : ((⊤ : Subsemigroup (Module.End K (⊥ : Submodule K V))ᵐᵒᵖ) :
        Set (Module.End K (⊥ : Submodule K V))ᵐᵒᵖ).Nonempty := ⟨1, Subsemigroup.mem_top _⟩
    have hS_inv : HasUniqueInverses (⊤ : Subsemigroup (Module.End K (⊥ : Submodule K V))ᵐᵒᵖ) := by
      rw [hasUniqueInverses_iff_isRegular_and_comm]
      exact ⟨fun _ ↦ ⟨⟨1, Subsemigroup.mem_top _⟩,
          Subtype.ext (MulOpposite.unop_injective (LinearMap.ext fun _ ↦ Subsingleton.elim _ _))⟩,
        fun _ _ _ _ ↦
          Subtype.ext (MulOpposite.unop_injective (LinearMap.ext fun _ ↦ Subsingleton.elim _ _))⟩
    have htop_eq : restrictLinearSubsemigroup (⊥ : Submodule K V) ⊤ = ⊤ :=
      restrictLinearSubsemigroup_bot hS_ne
    let e : restrictLinearSubsemigroup (⊥ : Submodule K V) ⊤ ≃* (Module.End K V)ᵐᵒᵖ :=
      (MulEquiv.subsemigroupCongr htop_eq).trans Subsemigroup.topEquiv
    have hiff_res : HasUniqueInverses (restrictLinearSubsemigroup (⊥ : Submodule K V) ⊤) ↔
        HasUniqueInverses (Module.End K V)ᵐᵒᵖ :=
      ⟨fun h ↦ h.of_surjective e e.surjective, fun h ↦ h.of_surjective e.symm e.symm.surjective⟩
    rw [← hiff_res, hasUniqueInverses_restrictLinearSubsemigroup_iff hS_ne]
    refine ⟨fun ⟨_, hcase⟩ ↦ ?_, fun hle ↦ ⟨hS_inv, Or.inr ?_⟩⟩
    · exact (hcase.resolve_left hbot_ne_top).le
    · have hpos : 0 < Module.rank K V := rank_pos_iff_nontrivial.mpr hnt
      exact le_antisymm hle (Cardinal.one_le_iff_pos.mpr hpos)

end InverseSemigroupCharacterization

end Papers.arxiv_2303_03861
