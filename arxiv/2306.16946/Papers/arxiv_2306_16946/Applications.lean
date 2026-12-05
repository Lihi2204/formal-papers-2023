module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongsheng Hu, "On exterior powers of
   reflection representations", arXiv:2306.16946, https://arxiv.org/abs/2306.16946, DOI:
   https://doi.org/10.1017/S0004972723000965. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Character.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Papers.arxiv_2306_16946.ExteriorEigen
public import Papers.arxiv_2306_16946.Reflection
public import TauCeti.RepresentationTheory.ExteriorPower

import PaperLib.LinearAlgebra.Basis.SubspaceComplement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Subspace Intersections, Reflection Fixed Subspaces, and Poincaré-Like Duality

This module formalizes Section 6 of Hongsheng Hu,
*On exterior powers of reflection representations* (`arXiv:2306.16946`), under standard Lean
axioms:

1. `exteriorPowerSubspace`: the natural image of $\bigwedge^d H$ inside $\bigwedge^d V$ for a
   subspace $H \le V$.
2. `exteriorPowerSubspace_inf`, `lem_cap_wedge`: commutation of
   exterior powers with finite intersections of subspaces,
   $\bigcap_{1 \le i \le k} \bigwedge^d H_i = \bigwedge^d \bigl(\bigcap_{1 \le i \le k} H_i\bigr)$.
3. `fixedSubspace_exteriorPower_eq` (Proposition 6.2): for reflections $s_1, \dots, s_k$ with
   reflection hyperplanes $H_1, \dots, H_k$, the common fixed subspace in $\bigwedge^d V$ equals
   $\bigcap_{1 \le i \le k} V_{d, s_i}^+ = \bigwedge^d \bigl(\bigcap_{1 \le i \le k} H_i\bigr)$.
4. `exteriorPowerPoincareDualEquiv` (Proposition 6.3): Poincaré-like duality
   $\bigwedge^{n-d} V \simeq (\bigwedge^d V)^* \otimes (\det \circ \rho)$ as $W$-representations
   for every $0 \le d \le n = \dim V$.

## Main declarations

- `Papers.arxiv_2306_16946.exteriorPowerSubspace`
- `Papers.arxiv_2306_16946.exteriorPowerSubspace_def`
- `Papers.arxiv_2306_16946.exteriorPowerSubspace_top`
- `Papers.arxiv_2306_16946.exteriorPowerSubspace_inf`
- `Papers.arxiv_2306_16946.lem_cap_wedge`
- `Papers.arxiv_2306_16946.fixedSubspace_exteriorPower_eq`
- `Papers.arxiv_2306_16946.exteriorPowerPoincareDualEquiv`

## Source correspondence

- `exterior-powers.tex`:
  - `\label{lem-cap-wedge}`: `exteriorPowerSubspace`, `exteriorPowerSubspace_def`,
    `exteriorPowerSubspace_top`, `exteriorPowerSubspace_inf`, `lem_cap_wedge`
  - Proposition 6.2 (unlabeled, after `\label{lem-cap-wedge}`): `fixedSubspace_exteriorPower_eq`
  - Proposition 6.3 (unlabeled, Poincaré-like duality): `exteriorPowerPoincareDualEquiv`

## Formalization Notes

None.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2306_16946

section SubspaceIntersection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The natural image of `⋀[F]^d H` inside `⋀[F]^d V` induced by the inclusion `H.subtype`. -/
noncomputable def exteriorPowerSubspace (H : Submodule F V) (d : ℕ) : Submodule F (⋀[F]^d V) :=
  LinearMap.range (_root_.exteriorPower.map d H.subtype)

/-- Unfolding equation for `exteriorPowerSubspace`. -/
theorem exteriorPowerSubspace_def (H : Submodule F V) (d : ℕ) :
    exteriorPowerSubspace H d = LinearMap.range (_root_.exteriorPower.map d H.subtype) := by
  rfl

/-- The `d`-th exterior power subspace of the full space `⊤` is all of `⋀[F]^d V`. -/
@[simp]
theorem exteriorPowerSubspace_top (d : ℕ) :
    exteriorPowerSubspace (⊤ : Submodule F V) d = ⊤ := by
  rw [exteriorPowerSubspace_def, eq_top_iff]
  intro x _
  refine ⟨_root_.exteriorPower.map d Submodule.topEquiv.symm.toLinearMap x, ?_⟩
  have hcomp :
      (⊤ : Submodule F V).subtype.comp Submodule.topEquiv.symm.toLinearMap = LinearMap.id := by
    ext v
    rfl
  have hmap :
      _root_.exteriorPower.map d (⊤ : Submodule F V).subtype ∘ₗ
          _root_.exteriorPower.map d Submodule.topEquiv.symm.toLinearMap =
        LinearMap.id := by
    rw [← _root_.exteriorPower.map_comp, hcomp, _root_.exteriorPower.map_id]
  exact LinearMap.congr_fun hmap x

/-- If a basis `b : Module.Basis ι F V` (`[LinearOrder ι]`) satisfies
`H = Submodule.span F (b '' A)`, then `exteriorPowerSubspace H d` is spanned by the exterior-power
basis vectors `b.exteriorPower d S` whose index set `S` is contained in `A`. -/
private theorem exteriorPowerSubspace_span_image {ι : Type*} [LinearOrder ι]
    (b : Module.Basis ι F V) (A : Set ι) (d : ℕ) :
    exteriorPowerSubspace (Submodule.span F (b '' A)) d =
      Submodule.span F
        ((b.exteriorPower d) '' {S : Set.powersetCard ι d | (S.val : Set ι) ⊆ A}) := by
  classical
  have hrange : Set.range (fun a : A ↦ b a.1) = b '' A := Set.image_eq_range b A |>.symm
  rw [← hrange]
  let H := Submodule.span F (Set.range (fun a : A ↦ b a.1))
  have hliA : LinearIndependent F (fun a : A ↦ b a.1) :=
    b.linearIndependent.comp Subtype.val Subtype.val_injective
  let bA : Module.Basis A F H := Module.Basis.span hliA
  have hbA_apply (a : A) : (bA a : V) = b a.1 := by
    rw [Module.Basis.span_apply]
  let ebA := bA.exteriorPower d
  rw [exteriorPowerSubspace_def, ← Submodule.map_top, ← ebA.span_eq, Submodule.map_span]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_ofPred_eq]
  let valEmb : A ↪o ι := OrderEmbedding.subtype (· ∈ A)
  constructor
  · rintro ⟨T, rfl⟩
    let S : Set.powersetCard ι d :=
      ⟨T.val.map ⟨Subtype.val, Subtype.val_injective⟩, by simp⟩
    have hSA : (S.val : Set ι) ⊆ A := by
      intro x hx
      simp only [S, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
        Finset.mem_coe] at hx
      obtain ⟨a, -, rfl⟩ := hx
      exact a.2
    refine ⟨S, hSA, ?_⟩
    rw [_root_.exteriorPower.basis_apply, _root_.exteriorPower.basis_apply,
      _root_.exteriorPower.ιMulti_family, _root_.exteriorPower.ιMulti_family,
      _root_.exteriorPower.map_apply_ιMulti]
    have hemb :
        (Set.powersetCard.ofFinEmbEquiv.symm T).comp valEmb =
          Set.powersetCard.ofFinEmbEquiv.symm S := by
      refine OrderEmbedding.eq_of_range_eq ?_
      ext x
      rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
      simp only [valEmb, OrderEmbedding.coe_comp, OrderEmbedding.subtype_apply, Set.mem_range,
        Function.comp_apply]
      change (∃ j, ((Set.powersetCard.ofFinEmbEquiv.symm T) j : ι) = x) ↔
        x ∈ T.val.map ⟨Subtype.val, Subtype.val_injective⟩
      rw [Finset.mem_map]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨Set.powersetCard.ofFinEmbEquiv.symm T j,
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).mp (Set.mem_range_self j),
          rfl⟩
      · rintro ⟨a, haT, rfl⟩
        obtain ⟨j, hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T a).mpr haT
        exact ⟨j, congrArg Subtype.val hj⟩
    congr 1
    ext j
    change b (Set.powersetCard.ofFinEmbEquiv.symm S j) =
      (bA (Set.powersetCard.ofFinEmbEquiv.symm T j) : V)
    rw [hbA_apply, ← hemb]
    rfl
  · rintro ⟨S, hSA, rfl⟩
    let Tfin : Finset A := S.val.subtype (fun x ↦ x ∈ A)
    have hTcard : Tfin.card = d := by
      rw [Finset.card_subtype]
      have hfilt : S.val.filter (fun x ↦ x ∈ A) = S.val :=
        Finset.filter_true_of_mem fun x hx ↦ hSA hx
      rw [hfilt, S.property]
    let T : Set.powersetCard A d := ⟨Tfin, hTcard⟩
    refine ⟨T, ?_⟩
    rw [_root_.exteriorPower.basis_apply, _root_.exteriorPower.basis_apply,
      _root_.exteriorPower.ιMulti_family, _root_.exteriorPower.ιMulti_family,
      _root_.exteriorPower.map_apply_ιMulti]
    have hemb :
        (Set.powersetCard.ofFinEmbEquiv.symm T).comp valEmb =
          Set.powersetCard.ofFinEmbEquiv.symm S := by
      refine OrderEmbedding.eq_of_range_eq ?_
      ext x
      rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
      simp only [T, Tfin, valEmb, OrderEmbedding.coe_comp, OrderEmbedding.subtype_apply,
        Set.mem_range, Function.comp_apply]
      constructor
      · rintro ⟨j, rfl⟩
        have hmem := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).mp
          (Set.mem_range_self j)
        exact Finset.mem_subtype.mp hmem
      · intro hxS
        have hmemT : (⟨x, hSA hxS⟩ : A) ∈ Tfin := Finset.mem_subtype.mpr hxS
        obtain ⟨j, hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T
          ⟨x, hSA hxS⟩).mpr hmemT
        exact ⟨j, congrArg Subtype.val hj⟩
    congr 1
    ext j
    change (bA (Set.powersetCard.ofFinEmbEquiv.symm T j) : V) =
      b (Set.powersetCard.ofFinEmbEquiv.symm S j)
    rw [hbA_apply, ← hemb]
    rfl

/-- For two subspaces `H₁, H₂ ≤ V`, the intersection of their `d`-th exterior powers inside
`⋀[F]^d V` equals the `d`-th exterior power of `H₁ ⊓ H₂`. -/
theorem exteriorPowerSubspace_inf (H₁ H₂ : Submodule F V) (d : ℕ) :
    exteriorPowerSubspace H₁ d ⊓ exteriorPowerSubspace H₂ d =
      exteriorPowerSubspace (H₁ ⊓ H₂) d := by
  classical
  let U₀ : Submodule F V := H₁ ⊓ H₂
  let U₀_in_H₁ : Submodule F H₁ :=
    LinearMap.range (Submodule.inclusion (inf_le_left : U₀ ≤ H₁))
  let U₀_in_H₂ : Submodule F H₂ :=
    LinearMap.range (Submodule.inclusion (inf_le_right : U₀ ≤ H₂))
  obtain ⟨C₁, hC₁⟩ := U₀_in_H₁.exists_isCompl
  obtain ⟨C₂, hC₂⟩ := U₀_in_H₂.exists_isCompl
  let W₂ : Submodule F V := C₂.map H₂.subtype
  have hW₂_le : W₂ ≤ H₂ := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hU₀_W₂_disj : Disjoint U₀ W₂ := by
    rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hv0, hvW₂⟩ ↦ ?_, fun h ↦ by simp [h]⟩
    obtain ⟨x, hxC₂, rfl⟩ := Submodule.mem_map.mp hvW₂
    have hxU₀ : x ∈ U₀_in_H₂ := ⟨⟨x.1, hv0⟩, rfl⟩
    have hxbot : x ∈ U₀_in_H₂ ⊓ C₂ := ⟨hxU₀, hxC₂⟩
    rw [hC₂.inf_eq_bot, Submodule.mem_bot] at hxbot
    simp [hxbot]
  have hU₀_sup_W₂ : U₀ ⊔ W₂ = H₂ := by
    refine le_antisymm (sup_le inf_le_right hW₂_le) fun v hvH₂ ↦ ?_
    have hv_mem : (⟨v, hvH₂⟩ : H₂) ∈ U₀_in_H₂ ⊔ C₂ := hC₂.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp hv_mem
    obtain ⟨u, rfl⟩ := ha
    have hv_eq : (u : V) + (c : V) = v := congrArg Subtype.val hac
    rw [← hv_eq]
    exact Submodule.add_mem_sup u.2 (Submodule.mem_map_of_mem hc)
  have hH₁_W₂_disj : Disjoint H₁ W₂ := by
    rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hvH₁, hvW₂⟩ ↦ ?_, fun h ↦ by simp [h]⟩
    have hvU₀ : v ∈ U₀ := ⟨hvH₁, hW₂_le hvW₂⟩
    have hbot : v ∈ U₀ ⊓ W₂ := ⟨hvU₀, hvW₂⟩
    rw [hU₀_W₂_disj.eq_bot, Submodule.mem_bot] at hbot
    exact hbot
  obtain ⟨W₃, hW₃⟩ := (H₁ ⊔ W₂).exists_isCompl
  -- Build a basis `b` of `V` adapted to `(U₀ ⊕ C₁) ⊕ W₂ ⊕ W₃`.
  let b₀ := Module.Basis.ofVectorSpace F U₀_in_H₁
  let b₁ := Module.Basis.ofVectorSpace F C₁
  let b₂ := Module.Basis.ofVectorSpace F W₂
  let b₃ := Module.Basis.ofVectorSpace F W₃
  let bH₁ := Module.Basis.extendBasis hC₁ b₀ b₁
  let H₁_in_sum : Submodule F ↥(H₁ ⊔ W₂) :=
    LinearMap.range (Submodule.inclusion (le_sup_left : H₁ ≤ H₁ ⊔ W₂))
  let W₂_in_sum : Submodule F ↥(H₁ ⊔ W₂) :=
    LinearMap.range (Submodule.inclusion (le_sup_right : W₂ ≤ H₁ ⊔ W₂))
  have hcompl_sum : IsCompl H₁_in_sum W₂_in_sum := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]
      ext ⟨v, hv⟩
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      refine ⟨fun ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ ↦ ?_, fun h ↦ by simp [h]⟩
      have hav : (a : V) = v := congrArg Subtype.val ha
      have hcv : (c : V) = v := congrArg Subtype.val hc
      have hv_in : v ∈ H₁ ⊓ W₂ := ⟨hav ▸ a.2, hcv ▸ c.2⟩
      rw [hH₁_W₂_disj.eq_bot, Submodule.mem_bot] at hv_in
      exact Subtype.ext hv_in
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨v, hv⟩ _
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hv
      have h1 : (⟨a, Submodule.mem_sup_left ha⟩ : ↥(H₁ ⊔ W₂)) ∈ H₁_in_sum :=
        ⟨⟨a, ha⟩, rfl⟩
      have h2 : (⟨c, Submodule.mem_sup_right hc⟩ : ↥(H₁ ⊔ W₂)) ∈ W₂_in_sum :=
        ⟨⟨c, hc⟩, rfl⟩
      exact Submodule.add_mem_sup h1 h2
  let eH₁ : H₁ ≃ₗ[F] H₁_in_sum :=
    LinearEquiv.ofInjective (Submodule.inclusion (le_sup_left : H₁ ≤ H₁ ⊔ W₂))
      (Submodule.inclusion_injective _)
  let eW₂ : W₂ ≃ₗ[F] W₂_in_sum :=
    LinearEquiv.ofInjective (Submodule.inclusion (le_sup_right : W₂ ≤ H₁ ⊔ W₂))
      (Submodule.inclusion_injective _)
  let bSum := Module.Basis.extendBasis hcompl_sum (bH₁.map eH₁) (b₂.map eW₂)
  let b := Module.Basis.extendBasis hW₃ bSum b₃
  -- Index sets corresponding to `U₀`, `H₁`, `W₂`, and `H₂ = U₀ ⊔ W₂`.
  let ι := ((Module.Basis.ofVectorSpaceIndex F U₀_in_H₁ ⊕
      Module.Basis.ofVectorSpaceIndex F C₁) ⊕
    Module.Basis.ofVectorSpaceIndex F W₂) ⊕ Module.Basis.ofVectorSpaceIndex F W₃
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let A₀ : Set ι := {x | ∃ i, x = Sum.inl (Sum.inl (Sum.inl i))}
  let A₁ : Set ι := {x | ∃ y, x = Sum.inl (Sum.inl y)}
  let A₂' : Set ι := {x | ∃ j, x = Sum.inl (Sum.inr j)}
  let A₂ : Set ι := A₀ ∪ A₂'
  have hA_inter : A₁ ∩ A₂ = A₀ := by
    ext x
    constructor
    · rintro ⟨⟨y, rfl⟩, ⟨i, hi⟩ | ⟨j, hj⟩⟩
      · exact ⟨i, hi⟩
      · exact (Sum.inl_ne_inr (Sum.inl.inj hj)).elim
    · rintro ⟨i, rfl⟩
      exact ⟨⟨Sum.inl i, rfl⟩, Or.inl ⟨i, rfl⟩⟩
  have hb_inl_inl : ∀ y, b (Sum.inl (Sum.inl y)) = (bH₁ y : V) := by
    intro y
    rw [show b (Sum.inl (Sum.inl y)) = (bSum (Sum.inl y) : V) from
      Module.Basis.extendBasis_apply_inl hW₃ bSum b₃ (Sum.inl y)]
    rw [show bSum (Sum.inl y) = ((bH₁.map eH₁) y : ↥(H₁ ⊔ W₂)) from
      Module.Basis.extendBasis_apply_inl hcompl_sum (bH₁.map eH₁) (b₂.map eW₂) y]
    rfl
  have hb_inl_inl_inl : ∀ i, b (Sum.inl (Sum.inl (Sum.inl i))) = ((b₀ i : H₁) : V) := by
    intro i
    rw [hb_inl_inl, Module.Basis.extendBasis_apply_inl]
  have hb_inl_inr : ∀ j, b (Sum.inl (Sum.inr j)) = (b₂ j : V) := by
    intro j
    rw [show b (Sum.inl (Sum.inr j)) = (bSum (Sum.inr j) : V) from
      Module.Basis.extendBasis_apply_inl hW₃ bSum b₃ (Sum.inr j)]
    rw [show bSum (Sum.inr j) = ((b₂.map eW₂) j : ↥(H₁ ⊔ W₂)) from
      Module.Basis.extendBasis_apply_inr hcompl_sum (bH₁.map eH₁) (b₂.map eW₂) j]
    rfl
  have hspan₀ : Submodule.span F (b '' A₀) = U₀ := by
    let f₀ : U₀_in_H₁ →ₗ[F] V := H₁.subtype.comp U₀_in_H₁.subtype
    have himg : b '' A₀ = f₀ '' Set.range b₀ := by
      ext v
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨b₀ i, ⟨i, rfl⟩, (hb_inl_inl_inl i).symm⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨_, ⟨i, rfl⟩, hb_inl_inl_inl i⟩
    rw [himg, ← Submodule.map_span, b₀.span_eq, Submodule.map_top]
    ext v
    simp only [LinearMap.mem_range, f₀, LinearMap.comp_apply, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨x, ⟨u, hu⟩⟩, rfl⟩
      have hx : (x : V) = u := congrArg Subtype.val hu.symm
      rw [hx]
      exact u.2
    · intro hv
      exact ⟨⟨⟨v, hv.1⟩, ⟨⟨v, hv⟩, rfl⟩⟩, rfl⟩
  have hspan₁ : Submodule.span F (b '' A₁) = H₁ := by
    have himg : b '' A₁ = H₁.subtype '' Set.range bH₁ := by
      ext v
      constructor
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
        exact ⟨bH₁ y, ⟨y, rfl⟩, (hb_inl_inl y).symm⟩
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
        exact ⟨_, ⟨y, rfl⟩, hb_inl_inl y⟩
    rw [himg, ← Submodule.map_span, bH₁.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hspanW₂ : Submodule.span F (b '' A₂') = W₂ := by
    have himg : b '' A₂' = W₂.subtype '' Set.range b₂ := by
      ext v
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨b₂ j, ⟨j, rfl⟩, (hb_inl_inr j).symm⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨_, ⟨j, rfl⟩, hb_inl_inr j⟩
    rw [himg, ← Submodule.map_span, b₂.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hspan₂ : Submodule.span F (b '' A₂) = H₂ := by
    calc
      Submodule.span F (b '' A₂) = Submodule.span F (b '' A₀ ∪ b '' A₂') := by
        rw [Set.image_union]
      _ = Submodule.span F (b '' A₀) ⊔ Submodule.span F (b '' A₂') := Submodule.span_union _ _
      _ = U₀ ⊔ W₂ := by rw [hspan₀, hspanW₂]
      _ = H₂ := hU₀_sup_W₂
  let S₁ : Set (Set.powersetCard ι d) := {S | (S.val : Set ι) ⊆ A₁}
  let S₂ : Set (Set.powersetCard ι d) := {S | (S.val : Set ι) ⊆ A₂}
  let S₀ : Set (Set.powersetCard ι d) := {S | (S.val : Set ι) ⊆ A₀}
  have hinf2 :
      Submodule.span F ((b.exteriorPower d) '' S₁) ⊓
        Submodule.span F ((b.exteriorPower d) '' S₂) =
      ⨅ i : Bool, Submodule.span F ((b.exteriorPower d) '' (cond i S₁ S₂)) := by
    rw [iInf_bool_eq]
    rfl
  have hinter_sets : (⋂ i : Bool, cond i S₁ S₂) = S₀ := by
    ext S
    rw [Set.mem_iInter, Bool.forall_bool]
    change ((S.val : Set ι) ⊆ A₂ ∧ (S.val : Set ι) ⊆ A₁) ↔ (S.val : Set ι) ⊆ A₀
    rw [← hA_inter, Set.subset_inter_iff, and_comm]
  calc
    exteriorPowerSubspace H₁ d ⊓ exteriorPowerSubspace H₂ d
      = exteriorPowerSubspace (Submodule.span F (b '' A₁)) d ⊓
          exteriorPowerSubspace (Submodule.span F (b '' A₂)) d := by
            rw [hspan₁, hspan₂]
    _ = Submodule.span F ((b.exteriorPower d) '' S₁) ⊓
          Submodule.span F ((b.exteriorPower d) '' S₂) := by
            rw [exteriorPowerSubspace_span_image b A₁ d, exteriorPowerSubspace_span_image b A₂ d]
    _ = ⨅ i : Bool, Submodule.span F ((b.exteriorPower d) '' (cond i S₁ S₂)) := hinf2
    _ = Submodule.span F ((b.exteriorPower d) '' (⋂ i : Bool, cond i S₁ S₂)) :=
          iInf_span_image_basis_eq (b.exteriorPower d) _
    _ = Submodule.span F ((b.exteriorPower d) '' S₀) := by rw [hinter_sets]
    _ = exteriorPowerSubspace (Submodule.span F (b '' A₀)) d :=
          (exteriorPowerSubspace_span_image b A₀ d).symm
    _ = exteriorPowerSubspace (H₁ ⊓ H₂) d := by rw [hspan₀]

/-- Splitting an infimum over `Fin (m + 1)` into the initial `Fin m` and `Fin.last m`. -/
private theorem iInf_fin_succ_last {α : Type*} [CompleteLattice α] {m : ℕ}
    (f : Fin (m + 1) → α) :
    (⨅ i : Fin (m + 1), f i) = (⨅ i : Fin m, f i.castSucc) ⊓ f (Fin.last m) := by
  refine le_antisymm ?_ ?_
  · exact le_inf (le_iInf fun i ↦ iInf_le f i.castSucc) (iInf_le f (Fin.last m))
  · refine le_iInf fun i ↦ ?_
    cases i using Fin.lastCases with
    | last => exact inf_le_right
    | cast j => exact inf_le_of_left_le (iInf_le (fun l : Fin m ↦ f l.castSucc) j)

/-- For any finite family of subspaces `H : Fin k → Submodule F V`, the `d`-th exterior power
commutes with the intersection of the family inside `⋀[F]^d V`. -/
theorem lem_cap_wedge {k : ℕ} (H : Fin k → Submodule F V) (d : ℕ) :
    (⨅ i : Fin k, exteriorPowerSubspace (H i) d) =
      exteriorPowerSubspace (⨅ i : Fin k, H i) d := by
  induction k with
  | zero =>
    simp
  | succ m ih =>
    rw [iInf_fin_succ_last (fun i ↦ exteriorPowerSubspace (H i) d), iInf_fin_succ_last H,
      ih (fun i ↦ H i.castSucc), exteriorPowerSubspace_inf]

end SubspaceIntersection

section ReflectionFixedSubspaceAndPoincare

variable {F W V : Type*} [Field F] [Group W] [AddCommGroup V] [Module F V]

/-- If `s_0, ..., s_{k-1} ∈ W` act on `V` by generalized reflections with reflection hyperplanes
`H_i = reflectionHyperplane (ρ (s i))`, then the common fixed subspace in `⋀[F]^d V` equals both
`⋂ i, V_{d, s_i}^+` and `⋀[F]^d (⋂ i, H_i)`. -/
theorem fixedSubspace_exteriorPower_eq [FiniteDimensional F V]
    (ρ : Representation F W V) {k : ℕ} {s : Fin k → W}
    (hs : ∀ i, IsGeneralizedReflection (ρ (s i))) (d : ℕ) :
    (⨅ i : Fin k, ((ρ.exteriorPower d) (s i)).fixedSubmodule) =
      (⨅ i : Fin k, posEigenspace (ρ (s i)) d) ∧
    (⨅ i : Fin k, posEigenspace (ρ (s i)) d) =
      exteriorPowerSubspace (⨅ i : Fin k, reflectionHyperplane (ρ (s i))) d := by
  have h1 : ∀ i : Fin k,
      ((ρ.exteriorPower d) (s i)).fixedSubmodule = posEigenspace (ρ (s i)) d := by
    intro i
    ext v
    simp [Representation.exteriorPower_apply]
  refine ⟨by simp_rw [h1], ?_⟩
  have h2 : ∀ i : Fin k,
      posEigenspace (ρ (s i)) d = exteriorPowerSubspace (reflectionHyperplane (ρ (s i))) d := by
    intro i
    rw [exteriorPowerSubspace_def]
    exact posEigenspace_eq_range_exteriorPower_subtype (hs i) d
  simp_rw [h2]
  exact lem_cap_wedge (fun i ↦ reflectionHyperplane (ρ (s i))) d

/-- Poincaré-like duality on exterior powers of a finite-dimensional representation
`ρ : W → GL(V)`: for every `0 ≤ d ≤ dim V`, there is a `W`-equivariant linear isomorphism
`⋀[F]^(dim V - d) V ≃ (⋀[F]^d V)* ⊗ (det ∘ ρ)`. -/
noncomputable def exteriorPowerPoincareDualEquiv [FiniteDimensional F V]
    (ρ : Representation F W V) {d : ℕ} (hd : d ≤ Module.finrank F V) :
    (ρ.exteriorPower (Module.finrank F V - d)).Equiv ((ρ.exteriorPower d).dual.tprod ρ.detRep) := by
  let b := Module.finBasis F V
  let vol : ⋀[F]^(Module.finrank F V) V ≃ₗ[F] F := b.exteriorPowerTopEquiv
  have hnd : (Module.finrank F V - d) + d = Module.finrank F V := Nat.sub_add_cancel hd
  let φ : ⋀[F]^(Module.finrank F V - d) V ≃ₗ[F] Module.Dual F (⋀[F]^d V) :=
    (_root_.exteriorPower.wedgePairing vol hnd).toPerfPair
  let eLin : ⋀[F]^(Module.finrank F V - d) V ≃ₗ[F] Module.Dual F (⋀[F]^d V) ⊗[F] F :=
    φ.trans (TensorProduct.rid F (Module.Dual F (⋀[F]^d V))).symm
  refine .mk eLin fun w ↦ ?_
  apply LinearMap.ext
  intro u
  have hdet_mul : LinearMap.det (ρ w) * (1 : F) = LinearMap.det (ρ w) := mul_one _
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eLin, LinearEquiv.trans_apply,
    TensorProduct.rid_symm_apply, Representation.tprod_apply, TensorProduct.map_tmul,
    Representation.detRep_apply, hdet_mul]
  have hsmul :
      ((ρ.exteriorPower d).dual w) (φ u) ⊗ₜ[F] LinearMap.det (ρ w) =
        (LinearMap.det (ρ w) • ((ρ.exteriorPower d).dual w) (φ u)) ⊗ₜ[F] (1 : F) := by
    rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  rw [hsmul]
  congr 1
  apply LinearMap.ext
  intro v
  simp only [φ, LinearMap.toPerfPair_apply, Representation.dual_apply,
    Module.Dual.transpose_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
  have hdet := _root_.exteriorPower.wedge_compr₂_compl₁₂_exteriorPower_map_eq_det_smul
    (rfl : Module.finrank F V = Module.finrank F V) hnd vol.toLinearMap (ρ w)
  have hdet_eval := LinearMap.congr_fun₂ hdet u ((ρ.exteriorPower d) w⁻¹ v)
  simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.smul_apply,
    smul_eq_mul] at hdet_eval
  have hcancel :
      _root_.exteriorPower.map d (ρ w) (_root_.exteriorPower.map d (ρ w⁻¹) v) = v := by
    have h1 : (ρ.exteriorPower d) w ((ρ.exteriorPower d) w⁻¹ v) = v := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    simpa [Representation.exteriorPower_apply] using h1
  rw [Representation.exteriorPower_apply] at hdet_eval
  rw [hcancel] at hdet_eval
  simpa [_root_.exteriorPower.wedgePairing, Representation.exteriorPower_apply] using hdet_eval

end ReflectionFixedSubspaceAndPoincare

end Papers.arxiv_2306_16946
