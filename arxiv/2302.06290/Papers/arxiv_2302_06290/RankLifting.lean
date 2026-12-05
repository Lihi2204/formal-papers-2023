module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salma Kuhlmann, Michele Serra,
   "Automorphisms of valued Hahn groups", arXiv:2302.06290 (v4),
   https://arxiv.org/abs/2302.06290v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.OrderedGroup
public import PaperLib.GroupTheory.Automorphism.HahnGroup.LexOrder
public import Papers.arxiv_2302_06290.Skeleton

import Mathlib.Data.DFinsupp.Encodable
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Denumerable

/-!
# Lifting from the Rank to Order-Preserving Automorphisms

Formalization of Section 3.1 (`sec:lifting-property-with-respect-to-the-rank`) of Kuhlmann and
Serra, *Automorphisms of valued Hahn groups* (`arXiv:2302.06290`): `phiRank`, `intOAut`,
`IsRankSection`, `HasRankLiftingProperty`, `rankExtOAut`, `canonicalRankLiftFun`,
`CanonicalRankLifts`, `canonicalRankLifts_iff_image_eq`, `HasCanonicalRankLiftingProperty`,
`canonicalRankLift`, `canonicalRankSection`, `canonicalRankLiftProduct`, `valGeSubgroup`,
`principalConvexSubgroup`, `h_commutes_C`, `lifting_principal_convex_sbgps`, `lexSplitQSubgroup`,
`not_exists_lift_shiftTwoOrderIso`, `hasRankLiftingProperty_top_qNeg`,
`hasRankLiftingProperty_hahnSum_qNonneg`, `not_hasRankLiftingProperty_lexSplitQSubgroup`,
`qNegLexSumQNonnegOrderIso`, `not_hasRankLiftingProperty_lexSum_qNeg_qNonneg`,
`lexSumHahnSubgroup`, `lexSumHahnOrderAddEquiv`, `restrictOrderIsoOfRange`,
`prop_condition_lifting_preserved_lex`, `prop_condition_lifting_preserved_lex_of_subset`,
`intended_domain_lifting_principal_convex_witness`, and `intended_domain_lexSum_lifting_witness`.
-/

public section

namespace Papers.arxiv_2302_06290

open PaperLib HahnProduct
open scoped PaperLib.OrderAddMonoidIso

private def orderAddIsoOfAddEquiv {G H : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    (e : G ≃+ H) (hpos : ∀ x : G, 0 < x → 0 < e x) : G ≃+o H where
  toAddEquiv := e
  map_le_map_iff' {x y} := by
    let hlt : ∀ u v : G, u < v → e u < e v := fun u v huv ↦ by
      simpa [sub_pos] using hpos (v - u) (sub_pos.mpr huv)
    exact ⟨fun h ↦ not_lt.mp fun hyx ↦ h.not_gt (hlt y x hyx),
      fun h ↦ h.eq_or_lt.elim (fun he ↦ (congrArg e he).le) fun h' ↦ (hlt x y h').le⟩

@[simp] private lemma orderAddIsoOfAddEquiv_apply {G H : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    (e : G ≃+ H) (hpos : ∀ x : G, 0 < x → 0 < e x) (x : G) :
    orderAddIsoOfAddEquiv e hpos x = e x := rfl

private lemma isPWO_preimage_orderEmbedding {α β : Type*} [Preorder α] [Preorder β]
    (e : α ↪o β) {s : Set β} (hs : s.IsPWO) : (e ⁻¹' s).IsPWO :=
  Set.partiallyWellOrderedOn_iff_exists_lt.mpr fun _ hg ↦
    let ⟨i, j, hij, hle⟩ := hs.exists_lt hg; ⟨i, j, hij, e.map_rel_iff.mp hle⟩

section RankHomAndLifting
variable {Γ : Type*} [LinearOrder Γ] {A : Γ → Type*} [∀ γ, AddCommGroup (A γ)]
  [∀ γ, LinearOrder (A γ)] [∀ γ, IsOrderedAddMonoid (A γ)] {G : AddSubgroup (HahnProduct Γ A)}

/-- Subgroup `ΨΓ-Ext o-Aut G` of external automorphisms attached to `ΨΓ` (`def:rank-ext`). -/
@[expose] def rankExtOAut (_ : IsHahnGroup G) (ΨΓ : (Γ ≃o Γ) →* oAutSubgroup G) :
    Subgroup (oAutSubgroup G) := ΨΓ.range
theorem rankExtOAut_def (hG : IsHahnGroup G) (ΨΓ : (Γ ≃o Γ) →* oAutSubgroup G) :
    rankExtOAut hG ΨΓ = ΨΓ.range := by rfl
@[simp, grind =] theorem mem_rankExtOAut_iff (hG : IsHahnGroup G)
    (ΨΓ : (Γ ≃o Γ) →* oAutSubgroup G) {σ : oAutSubgroup G} :
    σ ∈ rankExtOAut hG ΨΓ ↔ ∃ τ : Γ ≃o Γ, ΨΓ τ = σ := MonoidHom.mem_range

variable [∀ γ, Archimedean (A γ)] [∀ γ, Nontrivial (A γ)]
/-- Canonical rank projection homomorphism `Φ_Γ : oAutSubgroup G →* (Γ ≃o Γ)` (`eq:phi-rank`). -/
@[expose] noncomputable def phiRank (hG : IsHahnGroup G) : oAutSubgroup G →* (Γ ≃o Γ) :=
  OrderSkeletonAut.rankHom.comp (oAutOrderSkeletonAutHom hG)
theorem phiRank_def (hG : IsHahnGroup G) :
    phiRank hG = OrderSkeletonAut.rankHom.comp (oAutOrderSkeletonAutHom hG) := by rfl
@[simp] theorem phiRank_apply (hG : IsHahnGroup G) (σ : oAutSubgroup G) :
    phiRank hG σ = valAutRankHom hG ⟨σ.1, oAutSubgroup_le_valAutSubgroup hG σ.2⟩ := by rfl
/-- Valuation intertwining specification of `phiRank`. -/
theorem phiRank_spec (hG : IsHahnGroup G) (σ : oAutSubgroup G) (g : G) :
    WithTop.map (phiRank hG σ) (g : HahnProduct Γ A).val = ((σ.1 g : G) : HahnProduct Γ A).val :=
  valAutRankHom_spec hG ⟨σ.1, oAutSubgroup_le_valAutSubgroup hG σ.2⟩ g
theorem phiRank_single (hG : IsHahnGroup G) (σ : oAutSubgroup G) {γ : Γ} {a : A γ} (ha : a ≠ 0) :
    (phiRank hG σ γ : WithTop Γ) =
      ((σ.1 ⟨single γ a, hG.single_mem γ a⟩ : G) : HahnProduct Γ A).val :=
  valAutRankHom_single hG ⟨σ.1, oAutSubgroup_le_valAutSubgroup hG σ.2⟩ ha
/-- Subgroup `Int o-Aut G` of internal order-preserving automorphisms (`def:rank-int`). -/
@[expose] noncomputable def intOAut (hG : IsHahnGroup G) : Subgroup (oAutSubgroup G) :=
  (phiRank hG).ker
theorem intOAut_def (hG : IsHahnGroup G) : intOAut hG = (phiRank hG).ker := by rfl
@[simp, grind =] theorem mem_intOAut_iff (hG : IsHahnGroup G) {σ : oAutSubgroup G} :
    σ ∈ intOAut hG ↔ phiRank hG σ = 1 := MonoidHom.mem_ker
/-- `intOAut hG` is a normal subgroup of `oAutSubgroup G` (`def:rank-int`). -/
instance intOAut_normal (hG : IsHahnGroup G) : (intOAut hG).Normal := (phiRank hG).normal_ker
/-- A homomorphism `ΨΓ : (Γ ≃o Γ) →* oAutSubgroup G` is a rank section if `Φ_Γ ∘ ΨΓ = id`. -/
def IsRankSection (hG : IsHahnGroup G) (ΨΓ : (Γ ≃o Γ) →* oAutSubgroup G) : Prop :=
  (phiRank hG).comp ΨΓ = MonoidHom.id (Γ ≃o Γ)
theorem isRankSection_iff (hG : IsHahnGroup G) (ΨΓ : (Γ ≃o Γ) →* oAutSubgroup G) :
    IsRankSection hG ΨΓ ↔ (phiRank hG).comp ΨΓ = MonoidHom.id (Γ ≃o Γ) := by rfl
theorem isRankSection_apply {hG : IsHahnGroup G} {ΨΓ : (Γ ≃o Γ) →* oAutSubgroup G}
    (hΨ : IsRankSection hG ΨΓ) (τ : Γ ≃o Γ) : phiRank hG (ΨΓ τ) = τ := DFunLike.congr_fun hΨ τ
/-- Every rank section is injective (`def:lifting-property-rank`). -/
theorem isRankSection_injective {hG : IsHahnGroup G} {ΨΓ : (Γ ≃o Γ) →* oAutSubgroup G}
    (hΨ : IsRankSection hG ΨΓ) : Function.Injective ΨΓ :=
  Function.LeftInverse.injective (g := phiRank hG) (isRankSection_apply hΨ)
/-- `G` has the rank lifting property if `Φ_Γ` admits a group homomorphism section. -/
def HasRankLiftingProperty (hG : IsHahnGroup G) : Prop :=
  ∃ ΨΓ : (Γ ≃o Γ) →* oAutSubgroup G, IsRankSection hG ΨΓ
theorem hasRankLiftingProperty_iff (hG : IsHahnGroup G) :
    HasRankLiftingProperty hG ↔ ∃ ΨΓ : (Γ ≃o Γ) →* oAutSubgroup G, IsRankSection hG ΨΓ := by rfl
end RankHomAndLifting

section CanonicalRankLifting
section CanonicalFun
variable {Γ B : Type*} [PartialOrder Γ] [Zero B]
/-- Canonical rank-lifting permutation `τ̃` sending `g` to `δ ↦ g (τ⁻¹ δ)`. -/
@[expose] def canonicalRankLiftFun (τ : Γ ≃o Γ) (g : HahnProduct Γ (fun _ ↦ B)) :
    HahnProduct Γ (fun _ ↦ B) :=
  mk (fun δ ↦ g (τ.symm δ)) ((g.isPWO_support.image_of_monotone τ.monotone).mono fun δ hδ ↦
    ⟨τ.symm δ, hδ, τ.apply_symm_apply δ⟩)
@[simp] theorem canonicalRankLiftFun_apply (τ : Γ ≃o Γ) (g : HahnProduct Γ (fun _ ↦ B)) (δ : Γ) :
    canonicalRankLiftFun τ g δ = g (τ.symm δ) := by rfl
/-- Evaluation of `canonicalRankLiftFun τ g` at `τ γ`. -/
theorem canonicalRankLiftFun_apply_symm (τ : Γ ≃o Γ) (g : HahnProduct Γ (fun _ ↦ B))
    (γ : Γ) : canonicalRankLiftFun τ g (τ γ) = g γ := by simp [τ.symm_apply_apply]
@[simp] theorem canonicalRankLiftFun_single (τ : Γ ≃o Γ) (γ : Γ) (b : B) :
    canonicalRankLiftFun τ (single (A := fun _ ↦ B) γ b) = single (τ γ) b := by
  ext δ; rcases eq_or_ne δ (τ γ) with rfl | hne <;> [simp;
    rw [canonicalRankLiftFun_apply, single_apply_of_ne hne,
      single_apply_of_ne fun h ↦ hne (by rw [← h, τ.apply_symm_apply])]]
theorem canonicalRankLiftFun_support (τ : Γ ≃o Γ) (g : HahnProduct Γ (fun _ ↦ B)) :
    (canonicalRankLiftFun τ g).support = τ '' g.support := by
  ext δ; exact ⟨fun h ↦ ⟨τ.symm δ, h, τ.apply_symm_apply δ⟩,
    fun ⟨_, hγ, h⟩ ↦ h ▸ by simpa using hγ⟩
@[simp] theorem canonicalRankLiftFun_one (g : HahnProduct Γ (fun _ ↦ B)) :
    canonicalRankLiftFun (1 : Γ ≃o Γ) g = g := by ext δ; rfl
@[simp] theorem canonicalRankLiftFun_mul (τ₁ τ₂ : Γ ≃o Γ) (g : HahnProduct Γ (fun _ ↦ B)) :
    canonicalRankLiftFun (τ₁ * τ₂) g =
      canonicalRankLiftFun τ₁ (canonicalRankLiftFun τ₂ g) := by ext δ; rfl
end CanonicalFun
section CanonicalFunOrder
variable {Γ B : Type*}
/-- Canonical rank lifting intertwines the canonical valuation with `τ`. -/
theorem canonicalRankLiftFun_val [LinearOrder Γ] [Zero B]
    (τ : Γ ≃o Γ) (g : HahnProduct Γ (fun _ ↦ B)) :
    (canonicalRankLiftFun τ g).val = WithTop.map τ g.val := by
  rcases eq_or_ne g 0 with rfl | hg
  · rw [show canonicalRankLiftFun τ (0 : _) = 0 by ext; simp, val_zero, WithTop.map_top]
  · refine (val_eq_of_le (by rw [mem_support, canonicalRankLiftFun_apply_symm]; exact
        apply_valUntop_ne_zero hg) fun δ hδ ↦ ?_).trans
      (by rw [← coe_valUntop hg, WithTop.map_coe])
    rw [canonicalRankLiftFun_support] at hδ; rcases hδ with ⟨_, hε, rfl⟩
    exact τ.monotone (valUntop_le_of_apply_ne_zero hg hε)
theorem canonicalRankLiftFun_lex_pos [LinearOrder Γ] [Zero B] [PartialOrder B] (τ : Γ ≃o Γ)
    {g : HahnProduct Γ (fun _ ↦ B)} (hg : (0 : Lex (HahnProduct Γ (fun _ ↦ B))) < toLex g) :
    (0 : Lex (HahnProduct Γ (fun _ ↦ B))) < toLex (canonicalRankLiftFun τ g) := by
  rw [lex_lt_iff] at hg ⊢; obtain ⟨γ, hlt, hγ⟩ := hg
  exact ⟨τ γ, fun δ hδ ↦ by simpa [ofLex_zero] using hlt (τ.symm δ) (τ.symm_apply_lt.mpr hδ),
    by simpa [ofLex_zero] using hγ⟩
@[simp] theorem canonicalRankLiftFun_add [PartialOrder Γ] [AddZeroClass B]
    (τ : Γ ≃o Γ) (g₁ g₂ : HahnProduct Γ (fun _ ↦ B)) : canonicalRankLiftFun τ (g₁ + g₂) =
      canonicalRankLiftFun τ g₁ + canonicalRankLiftFun τ g₂ := by ext δ; rfl
end CanonicalFunOrder
section CanonicalProps
variable {Γ B : Type*} [PartialOrder Γ] [AddCommGroup B]
/-- A constant-fiber subgroup `G` *lifts canonically* with respect to `τ` if `τ̃(G) = G`. -/
def CanonicalRankLifts (G : AddSubgroup (HahnProduct Γ (fun _ ↦ B))) (τ : Γ ≃o Γ) : Prop :=
  ∀ g : HahnProduct Γ (fun _ ↦ B), g ∈ G ↔ canonicalRankLiftFun τ g ∈ G
theorem canonicalRankLifts_iff (G : AddSubgroup (HahnProduct Γ (fun _ ↦ B))) (τ : Γ ≃o Γ) :
    CanonicalRankLifts G τ ↔ ∀ g, g ∈ G ↔ canonicalRankLiftFun τ g ∈ G := by rfl
theorem canonicalRankLifts_symm {G : AddSubgroup (HahnProduct Γ (fun _ ↦ B))} {τ : Γ ≃o Γ}
    (h : CanonicalRankLifts G τ) : CanonicalRankLifts G τ.symm := fun g ↦ by
  have h1 : canonicalRankLiftFun τ (canonicalRankLiftFun τ.symm g) = g := by ext δ; simp
  simpa only [h1] using (h (canonicalRankLiftFun τ.symm g)).symm
/-- Characterization of `CanonicalRankLifts` as setwise invariance
`canonicalRankLiftFun τ '' G = G`. -/
theorem canonicalRankLifts_iff_image_eq (G : AddSubgroup (HahnProduct Γ (fun _ ↦ B)))
    (τ : Γ ≃o Γ) :
    CanonicalRankLifts G τ ↔
      canonicalRankLiftFun τ '' (G : Set (HahnProduct Γ (fun _ ↦ B))) = G := by
  constructor
  · intro h; ext x; constructor
    · rintro ⟨g, hg, rfl⟩; exact (h g).mp hg
    · intro hx; refine ⟨canonicalRankLiftFun τ.symm x, (canonicalRankLifts_symm h x).mp hx, ?_⟩
      ext δ; simp
  · intro h g; constructor
    · intro hg
      have himg : canonicalRankLiftFun τ g ∈
          canonicalRankLiftFun τ '' (G : Set (HahnProduct Γ (fun _ ↦ B))) := ⟨g, hg, rfl⟩
      rwa [h] at himg
    · intro hlift
      have hmem : canonicalRankLiftFun τ g ∈ (G : Set (HahnProduct Γ (fun _ ↦ B))) := hlift
      rw [← h] at hmem
      obtain ⟨g', hg', heq⟩ := hmem
      have hinj : g' = g := ext fun δ ↦ by
        simpa using congrArg (fun f : HahnProduct Γ (fun _ ↦ B) ↦ f (τ δ)) heq
      rwa [← hinj]
/-- `G` has the *canonical lifting property with respect to `Γ`* (`def:can-lift-prop-rank`). -/
def HasCanonicalRankLiftingProperty (G : AddSubgroup (HahnProduct Γ (fun _ ↦ B))) : Prop :=
  ∀ τ : Γ ≃o Γ, CanonicalRankLifts G τ
theorem hasCanonicalRankLiftingProperty_iff (G : AddSubgroup (HahnProduct Γ (fun _ ↦ B))) :
    HasCanonicalRankLiftingProperty G ↔ ∀ τ : Γ ≃o Γ, CanonicalRankLifts G τ := by rfl
theorem hasCanonicalRankLiftingProperty_top :
    HasCanonicalRankLiftingProperty (⊤ : AddSubgroup (HahnProduct Γ (fun _ ↦ B))) :=
  fun _ _ ↦ Iff.rfl
theorem hasCanonicalRankLiftingProperty_hahnSumSubgroup :
    HasCanonicalRankLiftingProperty (hahnSumSubgroup Γ (fun _ ↦ B)) := fun τ g ↦ by
  simp only [mem_hahnSumSubgroup_iff, canonicalRankLiftFun_support]
  exact (Set.finite_image_iff τ.injective.injOn).symm
end CanonicalProps
section CanonicalSection
variable {Γ B : Type*} [LinearOrder Γ] [AddCommGroup B] [LinearOrder B] [IsOrderedAddMonoid B]
/-- Restriction of `canonicalRankLiftFun τ` to `G` when `τ` lifts canonically to `G`
(`def:can-lift-prop-rank`). -/
def canonicalRankLift {G : AddSubgroup (HahnProduct Γ (fun _ ↦ B))}
    {τ : Γ ≃o Γ} (hτ : CanonicalRankLifts G τ) : oAutSubgroup G :=
  ⟨Multiplicative.ofAdd
    { toFun := fun g ↦ ⟨canonicalRankLiftFun τ g.1, (hτ g.1).mp g.2⟩
      invFun := fun g ↦
        ⟨canonicalRankLiftFun τ.symm g.1, (canonicalRankLifts_symm hτ g.1).mp g.2⟩
      left_inv := fun _ ↦ Subtype.ext (by ext δ; simp)
      right_inv := fun _ ↦ Subtype.ext (by ext δ; simp)
      map_add' := fun g₁ g₂ ↦ Subtype.ext (canonicalRankLiftFun_add τ g₁.1 g₂.1) },
    mem_oAutSubgroup_iff_pos.mpr fun g hg ↦ canonicalRankLiftFun_lex_pos τ (g := g.1) hg⟩
@[simp] theorem canonicalRankLift_apply {G : AddSubgroup (HahnProduct Γ (fun _ ↦ B))}
    {τ : Γ ≃o Γ} (hτ : CanonicalRankLifts G τ) (g : G) :
    ((canonicalRankLift hτ).1 g : HahnProduct Γ (fun _ ↦ B)) =
      canonicalRankLiftFun τ g.1 := by rfl
theorem phiRank_canonicalRankLift [Archimedean B] [Nontrivial B]
    {G : AddSubgroup (HahnProduct Γ (fun _ ↦ B))} (hG : IsHahnGroup G)
    {τ : Γ ≃o Γ} (hτ : CanonicalRankLifts G τ) :
    phiRank hG (canonicalRankLift hτ) = τ := by
  rw [phiRank_apply]
  exact valAutRankHom_eq hG _ fun g ↦ (canonicalRankLiftFun_val τ g.1).symm
/-- Restriction of canonical rank lifts to `G` having the canonical lifting property. -/
def canonicalRankSection {G : AddSubgroup (HahnProduct Γ (fun _ ↦ B))}
    (_ : IsHahnGroup G) (hc : HasCanonicalRankLiftingProperty G) :
    (Γ ≃o Γ) →* oAutSubgroup G where
  toFun τ := ⟨Multiplicative.ofAdd
    { toFun := fun g ↦ ⟨canonicalRankLiftFun τ g.1, (hc τ g.1).mp g.2⟩
      invFun := fun g ↦
        ⟨canonicalRankLiftFun τ.symm g.1, (canonicalRankLifts_symm (hc τ) g.1).mp g.2⟩
      left_inv := fun _ ↦ Subtype.ext (by ext δ; simp)
      right_inv := fun _ ↦ Subtype.ext (by ext δ; simp)
      map_add' := fun g₁ g₂ ↦ Subtype.ext (canonicalRankLiftFun_add τ g₁.1 g₂.1) },
    mem_oAutSubgroup_iff_pos.mpr fun g hg ↦ canonicalRankLiftFun_lex_pos τ (g := g.1) hg⟩
  map_one' := by ext g δ; rfl
  map_mul' _ _ := by ext g δ; rfl
@[simp] theorem canonicalRankSection_apply {G : AddSubgroup (HahnProduct Γ (fun _ ↦ B))}
    (hG : IsHahnGroup G) (hc : HasCanonicalRankLiftingProperty G) (τ : Γ ≃o Γ) (g : G) :
    ((canonicalRankSection hG hc τ).1 g : HahnProduct Γ (fun _ ↦ B)) =
      canonicalRankLiftFun τ g.1 := by rfl
theorem isRankSection_canonicalRankSection [Archimedean B] [Nontrivial B]
    {G : AddSubgroup (HahnProduct Γ (fun _ ↦ B))} (hG : IsHahnGroup G)
    (hc : HasCanonicalRankLiftingProperty G) : IsRankSection hG (canonicalRankSection hG hc) := by
  ext τ : 1; rw [MonoidHom.comp_apply, MonoidHom.id_apply, phiRank_apply]
  exact valAutRankHom_eq hG _ fun g ↦ (canonicalRankLiftFun_val τ g.1).symm
theorem hasRankLiftingProperty_of_hasCanonicalRankLiftingProperty [Archimedean B] [Nontrivial B]
    {G : AddSubgroup (HahnProduct Γ (fun _ ↦ B))} (hG : IsHahnGroup G)
    (hc : HasCanonicalRankLiftingProperty G) : HasRankLiftingProperty hG :=
  ⟨canonicalRankSection hG hc, isRankSection_canonicalRankSection hG hc⟩
end CanonicalSection
/-- Canonical section `Ψ^c_Γ : (Γ ≃o Γ) →* oAutSubgroup ⊤` (`def:can-lift-prop-rank`). -/
def canonicalRankLiftProduct (Γ B : Type*) [LinearOrder Γ] [AddCommGroup B] [LinearOrder B]
    [IsOrderedAddMonoid B] :
    (Γ ≃o Γ) →* oAutSubgroup (⊤ : AddSubgroup (HahnProduct Γ (fun _ ↦ B))) :=
  canonicalRankSection isHahnGroup_top hasCanonicalRankLiftingProperty_top
@[simp] theorem canonicalRankLiftProduct_apply {Γ B : Type*} [LinearOrder Γ] [AddCommGroup B]
    [LinearOrder B] [IsOrderedAddMonoid B] (τ : Γ ≃o Γ)
    (g : (⊤ : AddSubgroup (HahnProduct Γ (fun _ ↦ B)))) : ((canonicalRankLiftProduct Γ B τ).1 g :
      HahnProduct Γ (fun _ ↦ B)) = canonicalRankLiftFun τ g.1 := by rfl
theorem isRankSection_canonicalRankLiftProduct {Γ B : Type*} [LinearOrder Γ] [AddCommGroup B]
    [LinearOrder B] [IsOrderedAddMonoid B] [Archimedean B] [Nontrivial B] :
    IsRankSection (isHahnGroup_top (Γ := Γ) (A := fun _ ↦ B)) (canonicalRankLiftProduct Γ B) :=
  isRankSection_canonicalRankSection isHahnGroup_top hasCanonicalRankLiftingProperty_top
end CanonicalRankLifting

section PrincipalConvexSubgroups
section ValGeAndPrincipal
variable {Γ : Type*} [LinearOrder Γ] {A : Γ → Type*} [∀ γ, AddCommGroup (A γ)]
/-- Subgroup `{ x ∈ G | α ≤ x.val }` used for `C_g` in `lemma:h-commutes-C`. -/
@[expose] def valGeSubgroup (G : AddSubgroup (HahnProduct Γ A)) (α : WithTop Γ) :
    AddSubgroup G where
  carrier := { g : G | α ≤ (g : HahnProduct Γ A).val }; zero_mem' := by simp
  add_mem' {x y} hx hy := (le_min hx hy).trans (min_val_le_val_add x.1 y.1)
  neg_mem' {x} hx := by simpa using hx
@[simp, grind =] theorem mem_valGeSubgroup_iff {G : AddSubgroup (HahnProduct Γ A)}
    {α : WithTop Γ} {g : G} : g ∈ valGeSubgroup G α ↔ α ≤ (g : HahnProduct Γ A).val := by rfl
theorem valGeSubgroup_mono (G : AddSubgroup (HahnProduct Γ A)) {α β : WithTop Γ} (h : α ≤ β) :
    valGeSubgroup G β ≤ valGeSubgroup G α := fun _ hg ↦ h.trans hg
/-- The principal convex subgroup `C_γ = { x ∈ G | γ ≤ v(x) }` (`def:princ-convex-sbg`). -/
@[expose] def principalConvexSubgroup (G : AddSubgroup (HahnProduct Γ A)) (γ : Γ) :
    AddSubgroup (lexSubgroup G) where
  carrier := { x : lexSubgroup G | (γ : WithTop Γ) ≤ (ofLex (x : Lex (HahnProduct Γ A))).val }
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (γ : WithTop Γ) ≤ (ofLex ((x + y : lexSubgroup G) : Lex (HahnProduct Γ A))).val
    rw [AddSubgroup.coe_add, ofLex_add]; exact (le_min hx hy).trans (min_val_le_val_add _ _)
  neg_mem' {x} hx := by simpa [AddSubgroup.coe_neg, ofLex_neg, val_neg] using hx
@[simp, grind =] theorem mem_principalConvexSubgroup_iff {G : AddSubgroup (HahnProduct Γ A)}
    {γ : Γ} {x : lexSubgroup G} : x ∈ principalConvexSubgroup G γ ↔
      (γ : WithTop Γ) ≤ (ofLex (x : Lex (HahnProduct Γ A))).val := by rfl
theorem principalConvexSubgroup_mono {G : AddSubgroup (HahnProduct Γ A)} {γ₁ γ₂ : Γ}
    (h : γ₁ ≤ γ₂) : principalConvexSubgroup G γ₂ ≤ principalConvexSubgroup G γ₁ := fun _ hx ↦
  (WithTop.coe_le_coe.mpr h).trans (mem_principalConvexSubgroup_iff.mp hx)
/-- Every principal convex subgroup is order-connected (convex) in `lexSubgroup G`. -/
theorem principalConvexSubgroup_convex [∀ γ, LinearOrder (A γ)]
    [∀ γ, IsOrderedAddMonoid (A γ)] (G : AddSubgroup (HahnProduct Γ A)) (γ : Γ) :
    (principalConvexSubgroup G γ : Set (lexSubgroup G)).OrdConnected :=
  ⟨fun a ha b hb x ⟨hax, hxb⟩ ↦ by
    let c : lexSubgroup G := x - a; let d : lexSubgroup G := b - a
    have hc0 : (0 : lexSubgroup G) ≤ c := sub_nonneg.mpr hax
    have hcd : c ≤ d := sub_le_sub_right hxb a
    have hdmem := mem_principalConvexSubgroup_iff.mp ((principalConvexSubgroup G γ).sub_mem hb ha)
    have hcval : (γ : WithTop Γ) ≤ (ofLex (c : Lex (HahnProduct Γ A))).val := by
      by_contra! hlt; have habs := abs_lex_lt_of_val_lt (hlt.trans_le hdmem)
      have hc1 : (0 : Lex _) ≤ c.1 := hc0; have hd1 : (0 : Lex _) ≤ d.1 := hc0.trans hcd
      rw [abs_of_nonneg hc1, abs_of_nonneg hd1] at habs; exact habs.not_ge hcd
    simpa [c, sub_add_cancel] using
      (principalConvexSubgroup G γ).add_mem (mem_principalConvexSubgroup_iff.mpr hcval) ha⟩
/-- `principalConvexSubgroup G γ` packaged as a `TauCeti.ConvexSubgroup`. -/
@[expose] def principalConvexTauSubgroup [∀ γ, LinearOrder (A γ)] [∀ γ, IsOrderedAddMonoid (A γ)]
    (G : AddSubgroup (HahnProduct Γ A)) (γ : Γ) :
    TauCeti.ConvexSubgroup (Multiplicative (lexSubgroup G)) :=
  ⟨(principalConvexSubgroup G γ).toSubgroup, principalConvexSubgroup_convex G γ⟩
end ValGeAndPrincipal
section CommutesAndCharacterization
variable {Γ : Type*} [LinearOrder Γ] {A : Γ → Type*} [∀ γ, AddCommGroup (A γ)]
/-- Any `σ ∈ valAutSubgroup G` satisfies `σ(C_g) = C_{σ(g)}` (`lemma:h-commutes-C`). -/
theorem h_commutes_C {G : AddSubgroup (HahnProduct Γ A)} {σ : Multiplicative (AddAut G)}
    (hσ : σ ∈ valAutSubgroup G) (g : G) :
    σ.toAdd '' (valGeSubgroup G (g : HahnProduct Γ A).val : Set G) =
      (valGeSubgroup G ((σ.toAdd g : G) : HahnProduct Γ A).val : Set G) := by
  obtain ⟨ρΓ, hρ⟩ := hσ; ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    change ((σ.toAdd g : G) : HahnProduct Γ A).val ≤ ((σ.toAdd x : G) : HahnProduct Γ A).val
    rw [← hρ g, ← hρ x]; exact (WithTop.map_le_iff ρΓ fun {_ _} ↦ ρΓ.map_rel_iff).mpr hx
  · intro hy; refine ⟨σ.toAdd.symm y, ?_, σ.toAdd.apply_symm_apply y⟩
    change (g : HahnProduct Γ A).val ≤ ((σ.toAdd.symm y : G) : HahnProduct Γ A).val
    exact (WithTop.map_le_iff ρΓ fun {_ _} ↦ ρΓ.map_rel_iff).mp (by
      rw [hρ g, hρ (σ.toAdd.symm y), σ.toAdd.apply_symm_apply]; exact hy)
variable [∀ γ, LinearOrder (A γ)]
section LiftingThmHelpers
variable {G : AddSubgroup (HahnProduct Γ A)} {τ : Γ ≃o Γ}
omit [∀ γ, LinearOrder (A γ)] in
private lemma ofLex_coe_ne_zero {x : lexSubgroup G} (hx : x ≠ 0) :
    ofLex (x : Lex (HahnProduct Γ A)) ≠ 0 := fun h ↦ hx (Subtype.ext (ofLex.injective h))
private noncomputable def sigmaLiftFun
    (σc : ∀ γ : Γ, principalConvexSubgroup G γ ≃+o principalConvexSubgroup G (τ γ))
    (x : lexSubgroup G) : lexSubgroup G := by
  classical
  exact if hx : x = 0 then 0 else
    (σc ((ofLex (x : Lex (HahnProduct Γ A))).valUntop (ofLex_coe_ne_zero hx))
      ⟨x, mem_principalConvexSubgroup_iff.mpr
        (coe_valUntop (ofLex_coe_ne_zero hx)).le⟩ : lexSubgroup G)
private lemma sigmaLiftFun_zero
    (σc : ∀ γ : Γ, principalConvexSubgroup G γ ≃+o principalConvexSubgroup G (τ γ)) :
    sigmaLiftFun σc 0 = 0 := by classical exact dite_eq_left rfl
private lemma sigmaLiftFun_eq_of_mem
    (σc : ∀ γ : Γ, principalConvexSubgroup G γ ≃+o principalConvexSubgroup G (τ γ))
    (hcompat : ∀ {δ γ : Γ} (h : δ < γ) (x : principalConvexSubgroup G γ),
      (σc δ ⟨x.1, principalConvexSubgroup_mono h.le x.2⟩ : lexSubgroup G) = (σc γ x : _))
    {x : lexSubgroup G} {δ : Γ} (hxδ : x ∈ principalConvexSubgroup G δ) :
    sigmaLiftFun σc x = (σc δ ⟨x, hxδ⟩ : lexSubgroup G) := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · rw [sigmaLiftFun_zero]; exact (congrArg Subtype.val (map_zero (σc δ))).symm
  · have hne := ofLex_coe_ne_zero hx
    have hle : δ ≤ (ofLex (x : Lex (HahnProduct Γ A))).valUntop hne :=
      WithTop.coe_le_coe.mp ((coe_valUntop hne).symm ▸ mem_principalConvexSubgroup_iff.mp hxδ)
    dsimp only [sigmaLiftFun]; rw [dite_eq_right hx]
    exact hle.eq_or_lt.elim (fun h ↦ by cases h; rfl) fun hlt ↦ (hcompat hlt
      ⟨x, mem_principalConvexSubgroup_iff.mpr (coe_valUntop hne).le⟩).symm
omit [∀ γ, LinearOrder (A γ)] in
private lemma exists_mem_principalConvexSubgroup_pair {x y : lexSubgroup G} (hx : x ≠ 0) :
    ∃ δ : Γ, x ∈ principalConvexSubgroup G δ ∧ y ∈ principalConvexSubgroup G δ := by
  have hx' := ofLex_coe_ne_zero hx; rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨_, mem_principalConvexSubgroup_iff.mpr (coe_valUntop hx').le, zero_mem _⟩
  · have hy' := ofLex_coe_ne_zero hy
    exact ⟨min ((ofLex x.1).valUntop hx') ((ofLex y.1).valUntop hy'),
      mem_principalConvexSubgroup_iff.mpr
        ((WithTop.coe_le_coe.mpr (min_le_left _ _)).trans (coe_valUntop hx').le),
      mem_principalConvexSubgroup_iff.mpr
        ((WithTop.coe_le_coe.mpr (min_le_right _ _)).trans (coe_valUntop hy').le)⟩
end LiftingThmHelpers
variable [∀ γ, IsOrderedAddMonoid (A γ)] [∀ γ, Archimedean (A γ)] [∀ γ, Nontrivial (A γ)]
/-- Every `σ ∈ oAutSubgroup G` maps `C_γ` onto `C_{phiRank hG σ γ}`. -/
theorem oAut_image_principalConvexSubgroup {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) (σ : oAutSubgroup G) (γ : Γ) :
    (oAutSubgroupMulEquivOrderAddMonoidIso G σ) ''
        (principalConvexSubgroup G γ : Set (lexSubgroup G)) =
      (principalConvexSubgroup G (phiRank hG σ γ) : Set (lexSubgroup G)) := by
  obtain ⟨g, hg⟩ := hG.exists_val_eq γ
  have hσg : ((σ.1 g : G) : HahnProduct Γ A).val = (phiRank hG σ γ : WithTop Γ) := by
    rw [← phiRank_spec hG σ g, hg, WithTop.map_coe]
  have hcomm := h_commutes_C (oAutSubgroup_le_valAutSubgroup hG σ.2) g
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; have himg : σ.1.toAdd ((lexSubgroupEquiv G).symm x) ∈
        (valGeSubgroup G ((σ.1.toAdd g : G) : HahnProduct Γ A).val : Set G) :=
      hcomm ▸ ⟨_, by simpa [mem_valGeSubgroup_iff, hg] using hx, rfl⟩
    rw [SetLike.mem_coe, mem_valGeSubgroup_iff, hσg] at himg
    simpa [mem_principalConvexSubgroup_iff] using himg
  · intro hy; have hy' : (lexSubgroupEquiv G).symm y ∈
        σ.1.toAdd '' (valGeSubgroup G (g : HahnProduct Γ A).val : Set G) := by
      rw [hcomm, SetLike.mem_coe, mem_valGeSubgroup_iff, lexSubgroupEquiv_symm_apply, hσg]
      exact mem_principalConvexSubgroup_iff.mp hy
    rcases hy' with ⟨x, hx, hxy⟩
    refine ⟨lexSubgroupEquiv G x, by simpa [mem_principalConvexSubgroup_iff, hg] using hx, ?_⟩
    rw [oAutSubgroupMulEquivOrderAddMonoidIso_apply, AddEquiv.symm_apply_apply]
    exact (lexSubgroupEquiv G).apply_symm_apply y ▸ congrArg (lexSubgroupEquiv G) hxy
/-- Ordered isomorphism `C_γ ≃+o C_{Φ_Γ(σ)(γ)}` induced by `σ : oAutSubgroup G`. -/
noncomputable def principalConvexOrderIso {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) (σ : oAutSubgroup G) (γ : Γ) :
    principalConvexSubgroup G γ ≃+o principalConvexSubgroup G (phiRank hG σ γ) :=
  let e := oAutSubgroupMulEquivOrderAddMonoidIso G σ
  have himg := oAut_image_principalConvexSubgroup hG σ γ
  { toFun := fun x ↦ ⟨e x.1, by rw [← SetLike.mem_coe, ← himg]; exact ⟨x.1, x.2, rfl⟩⟩
    invFun := fun y ↦ ⟨e.symm y.1, by
      have hy : y.1 ∈ (principalConvexSubgroup G (phiRank hG σ γ) : Set (lexSubgroup G)) := y.2
      rw [← himg] at hy; rcases hy with ⟨x, hx, hxy⟩
      rwa [← e.symm_apply_eq.mpr hxy.symm] at hx⟩
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
    map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
    map_le_map_iff' := fun {_ _} ↦ map_le_map_iff e }
@[simp] theorem principalConvexOrderIso_apply {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) (σ : oAutSubgroup G) (γ : Γ) (x : principalConvexSubgroup G γ) :
    ((principalConvexOrderIso hG σ γ x : principalConvexSubgroup G (phiRank hG σ γ)) :
      lexSubgroup G) = oAutSubgroupMulEquivOrderAddMonoidIso G σ x.1 := by rfl
/-- Lifting via principal convex subgroups. -/
theorem lifting_principal_convex_sbgps {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) (τ : Γ ≃o Γ) :
    (∃ σ : oAutSubgroup G, phiRank hG σ = τ) ↔
      ∃ σc : ∀ γ : Γ, principalConvexSubgroup G γ ≃+o principalConvexSubgroup G (τ γ),
        ∀ {δ γ : Γ} (h : δ < γ) (x : principalConvexSubgroup G γ),
          (σc δ ⟨x.1, principalConvexSubgroup_mono h.le x.2⟩ : lexSubgroup G) =
            (σc γ x : lexSubgroup G) := by
  constructor
  · rintro ⟨σ, rfl⟩; exact ⟨fun γ ↦ principalConvexOrderIso hG σ γ, fun _ _ ↦ rfl⟩
  · rintro ⟨σc, hcompat⟩
    have hadd : ∀ x y, sigmaLiftFun σc (x + y) = sigmaLiftFun σc x + sigmaLiftFun σc y := by
      intro x y; rcases eq_or_ne x 0 with rfl | hx
      · simp [sigmaLiftFun_zero]
      · obtain ⟨δ, hxδ, hyδ⟩ := exists_mem_principalConvexSubgroup_pair (y := y) hx
        rw [sigmaLiftFun_eq_of_mem σc hcompat ((principalConvexSubgroup G δ).add_mem hxδ hyδ),
          sigmaLiftFun_eq_of_mem σc hcompat hxδ, sigmaLiftFun_eq_of_mem σc hcompat hyδ]
        exact congrArg Subtype.val (map_add (σc δ) ⟨x, hxδ⟩ ⟨y, hyδ⟩)
    have hpos : ∀ {x : lexSubgroup G}, 0 < x → 0 < sigmaLiftFun σc x := fun {x} hx ↦ by
      have hxne := ofLex_coe_ne_zero hx.ne'
      have hxγ : x ∈ principalConvexSubgroup G ((ofLex x.1).valUntop hxne) :=
        mem_principalConvexSubgroup_iff.mpr (coe_valUntop hxne).le
      change (0 : lexSubgroup G) < sigmaLiftFun σc x; rw [sigmaLiftFun_eq_of_mem σc hcompat hxγ]
      change (0 : principalConvexSubgroup G (τ _)) < σc _ ⟨x, hxγ⟩
      rwa [← map_zero (σc _), map_lt_map_iff]
    let fAdd : lexSubgroup G →+ lexSubgroup G :=
      { toFun := sigmaLiftFun σc, map_zero' := sigmaLiftFun_zero σc, map_add' := hadd }
    have hstrict : StrictMono fAdd := fun x y hlt ↦
      sub_pos.mp (by rw [← fAdd.map_sub]; exact hpos (sub_pos.mpr hlt))
    let f : lexSubgroup G →+o lexSubgroup G := ⟨fAdd, hstrict.monotone⟩
    have hfv : ∀ {x : lexSubgroup G} {δ : Γ} (hx : x ∈ principalConvexSubgroup G δ),
        f x = (σc δ ⟨x, hx⟩ : lexSubgroup G) := fun hx ↦ sigmaLiftFun_eq_of_mem σc hcompat hx
    have hf_surj : Function.Surjective f := fun y ↦ by
      rcases eq_or_ne y 0 with rfl | hy
      · exact ⟨0, map_zero f⟩
      · have hyne := ofLex_coe_ne_zero hy; let γ := τ.symm ((ofLex y.1).valUntop hyne)
        have hyγ : y ∈ principalConvexSubgroup G (τ γ) := by
          rw [mem_principalConvexSubgroup_iff, τ.apply_symm_apply]; exact (coe_valUntop hyne).le
        exact ⟨((σc γ).symm ⟨y, hyγ⟩ : principalConvexSubgroup G γ).1,
          (hfv _).trans (congrArg Subtype.val ((σc γ).apply_symm_apply ⟨y, hyγ⟩))⟩
    let σ : oAutSubgroup G := (oAutSubgroupMulEquivOrderAddMonoidIso G).symm
      (OrderAddMonoidIso.ofBijective f ⟨hstrict.injective, hf_surj⟩)
    refine ⟨σ, ?_⟩; rw [phiRank_apply]; refine valAutRankHom_eq hG _ fun g ↦ ?_
    have hσg : ((σ.1 g : G) : HahnProduct Γ A) = ofLex (f (lexSubgroupEquiv G g)).1 := by
      change (((oAutSubgroupMulEquivOrderAddMonoidIso G).symm _ :
        Multiplicative (AddAut G)).toAdd g : HahnProduct Γ A) = _
      rw [oAutSubgroupMulEquivOrderAddMonoidIso_symm_apply, lexSubgroupEquiv_symm_apply]; rfl
    rw [hσg]; rcases eq_or_ne g 0 with rfl | hg
    · simp
    · let gx := lexSubgroupEquiv G g
      have hg' : (g : HahnProduct Γ A) ≠ 0 := mt ZeroMemClass.coe_eq_zero.mp hg
      let γ := (g : HahnProduct Γ A).valUntop hg'
      have hvg : (g : HahnProduct Γ A).val = γ := (coe_valUntop hg').symm
      have hg_mem : gx ∈ principalConvexSubgroup G γ := by
        rw [mem_principalConvexSubgroup_iff, lexSubgroupEquiv_apply, ofLex_toLex, hvg]
      have hge : (τ γ : WithTop Γ) ≤ (ofLex (f gx).1).val :=
        (hfv hg_mem).symm ▸ mem_principalConvexSubgroup_iff.mp (σc γ ⟨_, hg_mem⟩).2
      rw [hvg, WithTop.map_coe]; refine le_antisymm hge ?_; by_contra! hlt
      have hne' := ofLex_coe_ne_zero fun h0 ↦ hg ((lexSubgroupEquiv G).injective
        ((hstrict.injective (h0.trans (map_zero f).symm)).trans (map_zero _).symm))
      let γ' := (ofLex (f gx).1).valUntop hne'
      have hδ_gt : γ < τ.symm γ' :=
        τ.lt_symm_apply.mpr (WithTop.coe_lt_coe.mp ((coe_valUntop hne').symm ▸ hlt))
      have hmem_δ : f gx ∈ principalConvexSubgroup G (τ (τ.symm γ')) := by
        rw [mem_principalConvexSubgroup_iff, τ.apply_symm_apply]; exact (coe_valUntop hne').le
      let z := (σc (τ.symm γ')).symm ⟨f gx, hmem_δ⟩
      have hg_mem' := (hstrict.injective ((hfv z.2).trans
        (congrArg Subtype.val ((σc (τ.symm γ')).apply_symm_apply ⟨_, hmem_δ⟩)))) ▸ z.2
      rw [mem_principalConvexSubgroup_iff, lexSubgroupEquiv_apply, ofLex_toLex, hvg,
        WithTop.coe_le_coe] at hg_mem'; exact hδ_gt.not_ge hg_mem'
end CommutesAndCharacterization
end PrincipalConvexSubgroups

section LexSumInstances
universe u
/-- Pointwise `AddCommGroup` fiber on `Γ₁ ⊕ₗ Γ₂`. -/
scoped instance instAddCommGroupLexSumElim {Γ₁ Γ₂ : Type*} {A₁ : Γ₁ → Type u} {A₂ : Γ₂ → Type u}
    [∀ γ₁, AddCommGroup (A₁ γ₁)] [∀ γ₂, AddCommGroup (A₂ γ₂)] (x : Γ₁ ⊕ₗ Γ₂) :
    AddCommGroup (Sum.elim A₁ A₂ (ofLex x)) :=
  match ofLex x with
  | Sum.inl γ₁ => (inferInstance : AddCommGroup (A₁ γ₁))
  | Sum.inr γ₂ => (inferInstance : AddCommGroup (A₂ γ₂))
/-- Pointwise `LinearOrder` fiber on `Γ₁ ⊕ₗ Γ₂`. -/
scoped instance instLinearOrderLexSumElim {Γ₁ Γ₂ : Type*} {A₁ : Γ₁ → Type u} {A₂ : Γ₂ → Type u}
    [∀ γ₁, LinearOrder (A₁ γ₁)] [∀ γ₂, LinearOrder (A₂ γ₂)] (x : Γ₁ ⊕ₗ Γ₂) :
    LinearOrder (Sum.elim A₁ A₂ (ofLex x)) :=
  match ofLex x with
  | Sum.inl γ₁ => (inferInstance : LinearOrder (A₁ γ₁))
  | Sum.inr γ₂ => (inferInstance : LinearOrder (A₂ γ₂))
private theorem sumElimIsOrderedAddMonoid {Γ₁ Γ₂ : Type*} {A₁ : Γ₁ → Type u} {A₂ : Γ₂ → Type u}
    [∀ γ₁, AddCommGroup (A₁ γ₁)] [∀ γ₂, AddCommGroup (A₂ γ₂)] [∀ γ₁, LinearOrder (A₁ γ₁)]
    [∀ γ₂, LinearOrder (A₂ γ₂)] [∀ γ₁, IsOrderedAddMonoid (A₁ γ₁)]
    [∀ γ₂, IsOrderedAddMonoid (A₂ γ₂)] :
    ∀ s : Γ₁ ⊕ Γ₂, @IsOrderedAddMonoid (Sum.elim A₁ A₂ (ofLex (toLex s)))
      (instAddCommGroupLexSumElim (toLex s)).toAddCommMonoid
      (instLinearOrderLexSumElim (toLex s)).toPreorder
  | Sum.inl γ₁ => (inferInstance : IsOrderedAddMonoid (A₁ γ₁))
  | Sum.inr γ₂ => (inferInstance : IsOrderedAddMonoid (A₂ γ₂))
/-- Pointwise `IsOrderedAddMonoid` fiber on `Γ₁ ⊕ₗ Γ₂`. -/
scoped instance instIsOrderedAddMonoidLexSumElim {Γ₁ Γ₂ : Type*} {A₁ : Γ₁ → Type u}
    {A₂ : Γ₂ → Type u} [∀ γ₁, AddCommGroup (A₁ γ₁)] [∀ γ₂, AddCommGroup (A₂ γ₂)]
    [∀ γ₁, LinearOrder (A₁ γ₁)] [∀ γ₂, LinearOrder (A₂ γ₂)]
    [∀ γ₁, IsOrderedAddMonoid (A₁ γ₁)] [∀ γ₂, IsOrderedAddMonoid (A₂ γ₂)] (x : Γ₁ ⊕ₗ Γ₂) :
    IsOrderedAddMonoid (Sum.elim A₁ A₂ (ofLex x)) := sumElimIsOrderedAddMonoid (ofLex x)
private theorem sumElimArchimedean {Γ₁ Γ₂ : Type*} {A₁ : Γ₁ → Type u} {A₂ : Γ₂ → Type u}
    [∀ γ₁, AddCommGroup (A₁ γ₁)] [∀ γ₂, AddCommGroup (A₂ γ₂)] [∀ γ₁, LinearOrder (A₁ γ₁)]
    [∀ γ₂, LinearOrder (A₂ γ₂)] [∀ γ₁, Archimedean (A₁ γ₁)] [∀ γ₂, Archimedean (A₂ γ₂)] :
    ∀ s : Γ₁ ⊕ Γ₂, @Archimedean (Sum.elim A₁ A₂ (ofLex (toLex s)))
      (instAddCommGroupLexSumElim (toLex s)).toAddCommMonoid
      (instLinearOrderLexSumElim (toLex s)).toPartialOrder
  | Sum.inl γ₁ => (inferInstance : Archimedean (A₁ γ₁))
  | Sum.inr γ₂ => (inferInstance : Archimedean (A₂ γ₂))
/-- Pointwise `Archimedean` fiber on `Γ₁ ⊕ₗ Γ₂`. -/
scoped instance instArchimedeanLexSumElim {Γ₁ Γ₂ : Type*} {A₁ : Γ₁ → Type u} {A₂ : Γ₂ → Type u}
    [∀ γ₁, AddCommGroup (A₁ γ₁)] [∀ γ₂, AddCommGroup (A₂ γ₂)]
    [∀ γ₁, LinearOrder (A₁ γ₁)] [∀ γ₂, LinearOrder (A₂ γ₂)]
    [∀ γ₁, Archimedean (A₁ γ₁)] [∀ γ₂, Archimedean (A₂ γ₂)] (x : Γ₁ ⊕ₗ Γ₂) :
    Archimedean (Sum.elim A₁ A₂ (ofLex x)) := sumElimArchimedean (ofLex x)
/-- Pointwise `Nontrivial` fiber on `Γ₁ ⊕ₗ Γ₂`. -/
scoped instance instNontrivialLexSumElim {Γ₁ Γ₂ : Type*} {A₁ : Γ₁ → Type u} {A₂ : Γ₂ → Type u}
    [∀ γ₁, Nontrivial (A₁ γ₁)] [∀ γ₂, Nontrivial (A₂ γ₂)] (x : Γ₁ ⊕ₗ Γ₂) :
    Nontrivial (Sum.elim A₁ A₂ (ofLex x)) :=
  match ofLex x with
  | Sum.inl γ₁ => (inferInstance : Nontrivial (A₁ γ₁))
  | Sum.inr γ₂ => (inferInstance : Nontrivial (A₂ γ₂))
end LexSumInstances

section LexSumDefAndOrder
universe u
variable {Γ₁ Γ₂ : Type*} [LinearOrder Γ₁] [LinearOrder Γ₂] {A₁ : Γ₁ → Type u} {A₂ : Γ₂ → Type u}
  [∀ γ₁, AddCommGroup (A₁ γ₁)] [∀ γ₂, AddCommGroup (A₂ γ₂)]
/-- Left summand restriction of a Hahn product over `Γ₁ ⊕ₗ Γ₂`. -/
@[expose] def lexSumFst (g : HahnProduct (Γ₁ ⊕ₗ Γ₂) (fun x ↦ Sum.elim A₁ A₂ (ofLex x))) :
    HahnProduct Γ₁ A₁ :=
  mk (fun γ₁ ↦ g (toLex (Sum.inl γ₁))) (Set.partiallyWellOrderedOn_iff_exists_lt.mpr fun _ h ↦
    let ⟨i, j, hij, hle⟩ := g.isPWO_support.exists_lt fun n ↦ h n
    ⟨i, j, hij, Sum.Lex.inl_le_inl_iff.mp hle⟩)
/-- Right summand restriction of a Hahn product over `Γ₁ ⊕ₗ Γ₂`. -/
@[expose] def lexSumSnd (g : HahnProduct (Γ₁ ⊕ₗ Γ₂) (fun x ↦ Sum.elim A₁ A₂ (ofLex x))) :
    HahnProduct Γ₂ A₂ :=
  mk (fun γ₂ ↦ g (toLex (Sum.inr γ₂))) (Set.partiallyWellOrderedOn_iff_exists_lt.mpr fun _ h ↦
    let ⟨i, j, hij, hle⟩ := g.isPWO_support.exists_lt fun n ↦ h n
    ⟨i, j, hij, Sum.Lex.inr_le_inr_iff.mp hle⟩)
private def sumElimDep (f₁ : ∀ γ₁, A₁ γ₁) (f₂ : ∀ γ₂, A₂ γ₂) : ∀ s : Γ₁ ⊕ Γ₂, Sum.elim A₁ A₂ s
  | Sum.inl γ₁ => f₁ γ₁ | Sum.inr γ₂ => f₂ γ₂
private def lexSumMk (x₁ : HahnProduct Γ₁ A₁) (x₂ : HahnProduct Γ₂ A₂) :
    HahnProduct (Γ₁ ⊕ₗ Γ₂) (fun x ↦ Sum.elim A₁ A₂ (ofLex x)) :=
  mk (fun x ↦ sumElimDep x₁ x₂ (ofLex x))
    (((x₁.isPWO_support.image_of_monotone Sum.Lex.inlOrderEmbedding.monotone).union
      (x₂.isPWO_support.image_of_monotone Sum.Lex.inrOrderEmbedding.monotone)).mono fun x hx ↦ by
      rcases hx' : ofLex x with γ₁ | γ₂
      · obtain rfl : x = toLex (Sum.inl γ₁) := toLex.injective hx'
        exact Or.inl ⟨γ₁, hx, rfl⟩
      · obtain rfl : x = toLex (Sum.inr γ₂) := toLex.injective hx'
        exact Or.inr ⟨γ₂, hx, rfl⟩)
@[simp] private lemma lexSumFst_lexSumMk (x₁ : HahnProduct Γ₁ A₁) (x₂ : HahnProduct Γ₂ A₂) :
    lexSumFst (lexSumMk x₁ x₂) = x₁ := by ext γ₁; rfl
@[simp] private lemma lexSumSnd_lexSumMk (x₁ : HahnProduct Γ₁ A₁) (x₂ : HahnProduct Γ₂ A₂) :
    lexSumSnd (lexSumMk x₁ x₂) = x₂ := by ext γ₂; rfl
/-- Lexicographic sum `G₁ ⨿ G₂` realized inside `HahnProduct (Γ₁ ⊕ₗ Γ₂)`
(`prop:condition-lifting-preserved-lex`). -/
@[expose] def lexSumHahnSubgroup (G₁ : AddSubgroup (HahnProduct Γ₁ A₁))
    (G₂ : AddSubgroup (HahnProduct Γ₂ A₂)) :
    AddSubgroup (HahnProduct (Γ₁ ⊕ₗ Γ₂) (fun x ↦ Sum.elim A₁ A₂ (ofLex x))) where
  carrier := { g | lexSumFst g ∈ G₁ ∧ lexSumSnd g ∈ G₂ }; zero_mem' := ⟨G₁.zero_mem, G₂.zero_mem⟩
  add_mem' hx hy := ⟨G₁.add_mem hx.1 hy.1, G₂.add_mem hx.2 hy.2⟩
  neg_mem' hx := ⟨G₁.neg_mem hx.1, G₂.neg_mem hx.2⟩
@[simp, grind =] theorem mem_lexSumHahnSubgroup_iff {G₁ : AddSubgroup (HahnProduct Γ₁ A₁)}
    {G₂ : AddSubgroup (HahnProduct Γ₂ A₂)} {g} :
    g ∈ lexSumHahnSubgroup G₁ G₂ ↔ lexSumFst g ∈ G₁ ∧ lexSumSnd g ∈ G₂ := by rfl
theorem isHahnGroup_lexSumHahnSubgroup {G₁ : AddSubgroup (HahnProduct Γ₁ A₁)}
    {G₂ : AddSubgroup (HahnProduct Γ₂ A₂)} (hG₁ : IsHahnGroup G₁) (hG₂ : IsHahnGroup G₂) :
    IsHahnGroup (lexSumHahnSubgroup G₁ G₂) := by
  intro g hg; rw [mem_hahnSumSubgroup_iff] at hg
  refine mem_lexSumHahnSubgroup_iff.mpr ⟨hG₁ ?_, hG₂ ?_⟩ <;> rw [mem_hahnSumSubgroup_iff]
  · exact (hg.preimage Sum.Lex.inlOrderEmbedding.injective.injOn).subset fun γ₁ hγ₁ ↦ by
      change Sum.Lex.inlOrderEmbedding γ₁ ∈ g.support
      rw [Sum.Lex.inlOrderEmbedding_apply]; exact hγ₁
  · exact (hg.preimage Sum.Lex.inrOrderEmbedding.injective.injOn).subset fun γ₂ hγ₂ ↦ by
      change Sum.Lex.inrOrderEmbedding γ₂ ∈ g.support
      rw [Sum.Lex.inrOrderEmbedding_apply]; exact hγ₂
private lemma val_lexSum_of_fst_ne_zero
    {g : HahnProduct (Γ₁ ⊕ₗ Γ₂) (fun x ↦ Sum.elim A₁ A₂ (ofLex x))} (h1 : lexSumFst g ≠ 0) :
    g.val = WithTop.map Sum.Lex.inlOrderEmbedding (lexSumFst g).val := by
  let γ₁ := (lexSumFst g).valUntop h1
  have hmem : Sum.Lex.inlOrderEmbedding γ₁ ∈ g.support := by
    rw [Sum.Lex.inlOrderEmbedding_apply]; exact apply_valUntop_ne_zero h1
  have hle : ∀ w ∈ g.support, Sum.Lex.inlOrderEmbedding γ₁ ≤ w := fun w hw ↦ by
    rcases hw' : ofLex w with δ₁ | δ₂
    · obtain rfl : w = toLex (Sum.inl δ₁) := toLex.injective hw'
      simpa [Sum.Lex.inlOrderEmbedding_apply, Sum.Lex.inl_le_inl_iff] using
        valUntop_le_of_apply_ne_zero h1 hw
    · obtain rfl : w = toLex (Sum.inr δ₂) := toLex.injective hw'
      rw [Sum.Lex.inlOrderEmbedding_apply]; exact (Sum.Lex.inl_lt_inr γ₁ δ₂).le
  rw [val_eq_of_le hmem hle, ← coe_valUntop h1, WithTop.map_coe]
private lemma val_lexSum_of_fst_eq_zero
    {g : HahnProduct (Γ₁ ⊕ₗ Γ₂) (fun x ↦ Sum.elim A₁ A₂ (ofLex x))}
    (h1 : lexSumFst g = 0) (h2 : lexSumSnd g ≠ 0) :
    g.val = WithTop.map Sum.Lex.inrOrderEmbedding (lexSumSnd g).val := by
  let γ₂ := (lexSumSnd g).valUntop h2
  have hmem : Sum.Lex.inrOrderEmbedding γ₂ ∈ g.support := by
    rw [Sum.Lex.inrOrderEmbedding_apply]; exact apply_valUntop_ne_zero h2
  have hle : ∀ w ∈ g.support, Sum.Lex.inrOrderEmbedding γ₂ ≤ w := fun w hw ↦ by
    rcases hw' : ofLex w with δ₁ | δ₂
    · obtain rfl : w = toLex (Sum.inl δ₁) := toLex.injective hw'
      exact absurd (DFunLike.congr_fun h1 δ₁) hw
    · obtain rfl : w = toLex (Sum.inr δ₂) := toLex.injective hw'
      simpa [Sum.Lex.inrOrderEmbedding_apply, Sum.Lex.inr_le_inr_iff] using
        valUntop_le_of_apply_ne_zero h2 hw
  rw [val_eq_of_le hmem hle, ← coe_valUntop h2, WithTop.map_coe]
variable [∀ γ₁, LinearOrder (A₁ γ₁)] [∀ γ₂, LinearOrder (A₂ γ₂)]
  [∀ γ₁, IsOrderedAddMonoid (A₁ γ₁)] [∀ γ₂, IsOrderedAddMonoid (A₂ γ₂)]
/-- `lexSubgroup (lexSumHahnSubgroup G₁ G₂) ≃+o Lex (lexSubgroup G₁ × lexSubgroup G₂)`. -/
noncomputable def lexSumHahnOrderAddEquiv (G₁ : AddSubgroup (HahnProduct Γ₁ A₁))
    (G₂ : AddSubgroup (HahnProduct Γ₂ A₂)) :
    lexSubgroup (lexSumHahnSubgroup G₁ G₂) ≃+o Lex (lexSubgroup G₁ × lexSubgroup G₂) :=
  let eAdd : lexSubgroup (lexSumHahnSubgroup G₁ G₂) ≃+ Lex (lexSubgroup G₁ × lexSubgroup G₂) :=
    { toFun := fun g ↦ toLex (⟨toLex (lexSumFst (ofLex g.1)),
          mem_lexSubgroup_iff.mpr (mem_lexSubgroup_iff.mp g.2).1⟩,
        ⟨toLex (lexSumSnd (ofLex g.1)), mem_lexSubgroup_iff.mpr (mem_lexSubgroup_iff.mp g.2).2⟩)
      invFun := fun p ↦
        let x₁ : G₁ := ⟨ofLex (ofLex p).1.1, mem_lexSubgroup_iff.mp (ofLex p).1.2⟩
        let x₂ : G₂ := ⟨ofLex (ofLex p).2.1, mem_lexSubgroup_iff.mp (ofLex p).2.2⟩
        ⟨toLex (lexSumMk x₁.1 x₂.1), mem_lexSubgroup_iff.mpr
          (mem_lexSumHahnSubgroup_iff.mpr ⟨by simp [x₁.2], by simp [x₂.2]⟩)⟩
      left_inv := fun g ↦ Subtype.ext (ofLex.injective (ext fun x ↦ by
        have hpt : ∀ s : Γ₁ ⊕ Γ₂, lexSumMk (lexSumFst (ofLex g.1)) (lexSumSnd (ofLex g.1))
            (toLex s) = (ofLex g.1) (toLex s) := by rintro (_ | _) <;> rfl
        exact hpt (ofLex x)))
      right_inv := fun p ↦ ofLex.injective (Prod.ext
        (Subtype.ext (ofLex.injective (lexSumFst_lexSumMk _ _)))
        (Subtype.ext (ofLex.injective (lexSumSnd_lexSumMk _ _))))
      map_add' := fun _ _ ↦ ofLex.injective (Prod.ext (by ext; rfl) (by ext; rfl)) }
  orderAddIsoOfAddEquiv eAdd fun g hg ↦ by
    change (0 : Lex (HahnProduct (Γ₁ ⊕ₗ Γ₂) _)) < g.1 at hg
    rw [lex_lt_iff] at hg; obtain ⟨w, hlt, hposw⟩ := hg; rw [Prod.Lex.lt_iff]
    rcases hw : ofLex w with γ₁ | γ₂
    · obtain rfl : w = toLex (Sum.inl γ₁) := toLex.injective hw; left
      change (0 : Lex (HahnProduct Γ₁ A₁)) < toLex (lexSumFst (ofLex g.1)); rw [lex_lt_iff]
      exact ⟨γ₁, fun δ₁ hδ₁ ↦ hlt (toLex (Sum.inl δ₁)) (Sum.Lex.inl_lt_inl_iff.mpr hδ₁), hposw⟩
    · obtain rfl : w = toLex (Sum.inr γ₂) := toLex.injective hw; right
      refine ⟨Subtype.ext (ofLex.injective (ext fun δ₁ ↦ by
        have h0 := hlt (toLex (Sum.inl δ₁)) (Sum.Lex.inl_lt_inr δ₁ γ₂)
        rw [ofLex_zero, HahnProduct.zero_apply] at h0; exact h0.trans rfl)), ?_⟩
      change (0 : Lex (HahnProduct Γ₂ A₂)) < toLex (lexSumSnd (ofLex g.1)); rw [lex_lt_iff]
      exact ⟨γ₂, fun δ₂ hδ₂ ↦ hlt (toLex (Sum.inr δ₂)) (Sum.Lex.inr_lt_inr_iff.mpr hδ₂), hposw⟩
private lemma lexSumHahnOrderAddEquiv_apply {G₁ : AddSubgroup (HahnProduct Γ₁ A₁)}
    {G₂ : AddSubgroup (HahnProduct Γ₂ A₂)} (g : lexSubgroup (lexSumHahnSubgroup G₁ G₂)) :
    lexSumHahnOrderAddEquiv G₁ G₂ g = toLex
      (⟨toLex (lexSumFst (ofLex g.1)), mem_lexSubgroup_iff.mpr (mem_lexSubgroup_iff.mp g.2).1⟩,
       ⟨toLex (lexSumSnd (ofLex g.1)),
        mem_lexSubgroup_iff.mpr (mem_lexSubgroup_iff.mp g.2).2⟩) := by rfl
private lemma lexSumHahnOrderAddEquiv_symm_apply {G₁ : AddSubgroup (HahnProduct Γ₁ A₁)}
    {G₂ : AddSubgroup (HahnProduct Γ₂ A₂)} (x₁ : G₁) (x₂ : G₂) :
    ofLex ((lexSumHahnOrderAddEquiv G₁ G₂).symm
      (toLex (lexSubgroupEquiv G₁ x₁, lexSubgroupEquiv G₂ x₂))).1 = lexSumMk x₁.1 x₂.1 := by
  change lexSumMk (ofLex (lexSubgroupEquiv G₁ x₁).1) (ofLex (lexSubgroupEquiv G₂ x₂).1) = _
  simp [lexSubgroupEquiv_apply]
end LexSumDefAndOrder

section LexSumCounterexample
/-- Negative rational numbers `{ q : ℚ // q < 0 }`. -/
abbrev qNeg : Type := { q : ℚ // q < 0 }
/-- Nonnegative rational numbers `{ q : ℚ // 0 ≤ q }`. -/
abbrev qNonneg : Type := { q : ℚ // 0 ≤ q }
/-- Hahn group `(ℍ_{q < 0} ℚ) ⨿ (∐_{q ≥ 0} ℚ)` realized inside `HahnProduct ℚ (fun _ ↦ ℚ)`
(`es:lifting-not-preserved-lex-sums`). -/
@[expose] def lexSplitQSubgroup : AddSubgroup (HahnProduct ℚ (fun _ ↦ ℚ)) where
  carrier := { g | { q : ℚ | 0 ≤ q ∧ g q ≠ 0 }.Finite }; zero_mem' := by simp
  add_mem' {x y} hx hy := (hx.union hy).subset fun q hq ↦ by
    by_contra h; rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_or] at h
    exact hq.2 (by rw [HahnProduct.add_apply, by_contra fun h1 ↦ h.1 ⟨hq.1, h1⟩,
      by_contra fun h2 ↦ h.2 ⟨hq.1, h2⟩, add_zero])
  neg_mem' hx := by simpa only [Set.mem_ofPred_eq, HahnProduct.neg_apply, neg_ne_zero] using hx
@[simp, grind =] theorem mem_lexSplitQSubgroup_iff {g : HahnProduct ℚ (fun _ ↦ ℚ)} :
    g ∈ lexSplitQSubgroup ↔ { q : ℚ | 0 ≤ q ∧ g q ≠ 0 }.Finite := by rfl
theorem isHahnGroup_lexSplitQSubgroup : IsHahnGroup lexSplitQSubgroup := fun _ hx ↦
  (mem_hahnSumSubgroup_iff.mp hx).subset fun _ hq ↦ hq.2
theorem hasCanonicalRankLiftingProperty_top_qNeg :
    HasCanonicalRankLiftingProperty (⊤ : AddSubgroup (HahnProduct qNeg (fun _ ↦ ℚ))) :=
  hasCanonicalRankLiftingProperty_top
theorem hasCanonicalRankLiftingProperty_hahnSum_qNonneg :
    HasCanonicalRankLiftingProperty (hahnSumSubgroup qNonneg (fun _ ↦ ℚ)) :=
  hasCanonicalRankLiftingProperty_hahnSumSubgroup
private def splitQNeg (g : HahnProduct ℚ (fun _ ↦ ℚ)) : HahnProduct qNeg (fun _ ↦ ℚ) :=
  mk (fun q ↦ g q.1) (by simpa [HahnProduct.support_def] using
    isPWO_preimage_orderEmbedding (OrderEmbedding.subtype (· < (0 : ℚ))) g.isPWO_support)
private def splitQNonneg (g : lexSplitQSubgroup) : hahnSumSubgroup qNonneg (fun _ ↦ ℚ) :=
  ⟨mk (fun q ↦ g.1 q.1) (by simpa [HahnProduct.support_def] using
      isPWO_preimage_orderEmbedding (OrderEmbedding.subtype (0 ≤ ·)) g.1.isPWO_support),
    (g.2.preimage Subtype.val_injective.injOn).subset fun q hq ↦ ⟨q.2, hq⟩⟩
private def glueQ (x : HahnProduct qNeg (fun _ ↦ ℚ))
    (y : hahnSumSubgroup qNonneg (fun _ ↦ ℚ)) : lexSplitQSubgroup :=
  ⟨mk (fun q ↦ if h : q < 0 then x ⟨q, h⟩ else y.1 ⟨q, not_lt.mp h⟩)
    (((x.isPWO_support.image_of_monotone (f := Subtype.val) fun _ _ h ↦ h).union
      (y.1.isPWO_support.image_of_monotone (f := Subtype.val) fun _ _ h ↦ h)).mono fun q hq ↦
      if h : q < 0 then Or.inl ⟨⟨q, h⟩, by simpa [h] using hq, rfl⟩
      else Or.inr ⟨⟨q, not_lt.mp h⟩, by simpa [h] using hq, rfl⟩),
    (y.2.image Subtype.val).subset fun q h ↦ ⟨⟨q, h.1⟩, by simpa [not_lt.mpr h.1] using h.2, rfl⟩⟩
/-- Ordered isomorphism `lexSubgroup lexSplitQSubgroup ≃+o (ℍ_{q < 0} ℚ) ×ₗ (∐_{q ≥ 0} ℚ)`. -/
noncomputable def lexSplitQOrderAddEquiv :
    lexSubgroup lexSplitQSubgroup ≃+o
      Lex (lexSubgroup (⊤ : AddSubgroup (HahnProduct qNeg (fun _ ↦ ℚ))) ×
        lexSubgroup (hahnSumSubgroup qNonneg (fun _ ↦ ℚ))) :=
  orderAddIsoOfAddEquiv
    { toFun := fun g ↦ toLex (⟨toLex (splitQNeg (ofLex g.1)), mem_lexSubgroup_iff.mpr trivial⟩,
        ⟨toLex (splitQNonneg ⟨ofLex g.1, mem_lexSubgroup_iff.mp g.2⟩).1,
          mem_lexSubgroup_iff.mpr (splitQNonneg ⟨ofLex g.1, mem_lexSubgroup_iff.mp g.2⟩).2⟩)
      invFun := fun p ↦ let y := ⟨ofLex (ofLex p).2.1, mem_lexSubgroup_iff.mp (ofLex p).2.2⟩
        ⟨toLex (glueQ (ofLex (ofLex p).1.1) y).1,
          mem_lexSubgroup_iff.mpr (glueQ (ofLex (ofLex p).1.1) y).2⟩
      left_inv := fun _ ↦ Subtype.ext (ofLex.injective (ext fun q ↦ by
        change (if h : q < 0 then _ else _) = _; split_ifs <;> rfl))
      right_inv := fun _ ↦ ofLex.injective (Prod.ext
        (Subtype.ext (ofLex.injective (ext fun ⟨_, h⟩ ↦ dite_eq_left h)))
        (Subtype.ext (ofLex.injective (ext fun ⟨_, h⟩ ↦ dite_eq_right (not_lt.mpr h)))))
      map_add' := fun _ _ ↦ ofLex.injective (Prod.ext (by ext; rfl) (by ext; rfl)) }
    fun g hg ↦ by
      change (0 : Lex (HahnProduct ℚ (fun _ ↦ ℚ))) < g.1 at hg
      rw [lex_lt_iff] at hg; obtain ⟨γ, hlt, hpos⟩ := hg; rw [Prod.Lex.lt_iff]
      by_cases hγ : γ < 0
      · left; change (0 : Lex (HahnProduct qNeg (fun _ ↦ ℚ))) < toLex (splitQNeg (ofLex g.1))
        rw [lex_lt_iff]; exact ⟨⟨γ, hγ⟩, fun ⟨δ, _⟩ hδ ↦ hlt δ hδ, hpos⟩
      · right; refine ⟨Subtype.ext (ofLex.injective (ext fun ⟨δ, hδ⟩ ↦
          (by simpa [ofLex_zero] using hlt δ (hδ.trans_le (not_lt.mp hγ)) :
            (0 : ℚ) = (ofLex g.1) δ))), ?_⟩
        change (0 : Lex (HahnProduct qNonneg (fun _ ↦ ℚ))) <
          toLex (splitQNonneg ⟨ofLex g.1, mem_lexSubgroup_iff.mp g.2⟩).1
        rw [lex_lt_iff]; exact ⟨⟨γ, not_lt.mp hγ⟩, fun ⟨δ, _⟩ hδ ↦ hlt δ hδ, hpos⟩
/-- The `+2` shift order automorphism `q ↦ q + 2` on `ℚ` (`es:lifting-not-preserved-lex-sums`). -/
def shiftTwoOrderIso : ℚ ≃o ℚ where
  toFun q := q + 2; invFun q := q - 2; left_inv q := add_sub_cancel_right q 2
  right_inv q := sub_add_cancel q 2; map_rel_iff' := fun {_ _} ↦ add_le_add_iff_right 2
@[simp] theorem shiftTwoOrderIso_apply (q : ℚ) : shiftTwoOrderIso q = q + 2 := by rfl
/-- In `lexSplitQSubgroup`, `C_{3/2}` consists of finitely supported series and is countable. -/
theorem countable_principalConvex_three_halves :
    Countable (principalConvexSubgroup lexSplitQSubgroup (3/2 : ℚ)) :=
  Function.Injective.countable (f := fun x ↦ hahnSumEquivDFinsupp ⟨_,
    mem_hahnSumSubgroup_iff.mpr ((mem_lexSplitQSubgroup_iff.mp
      (mem_lexSubgroup_iff.mp x.1.2)).subset fun q hq ↦ ⟨by
      have := WithTop.coe_le_coe.mp ((mem_principalConvexSubgroup_iff.mp x.2).trans
        (val_le_of_apply_ne_zero hq)); linarith, hq⟩)⟩)
    fun _ _ hxy ↦ Subtype.ext (Subtype.ext (ofLex.injective
      (congrArg (Subtype.val : hahnSumSubgroup ℚ (fun _ ↦ ℚ) → _)
        (hahnSumEquivDFinsupp.injective hxy))))
private def negRecip (n : ℕ) : ℚ := (-1 : ℚ) / ((n : ℚ) + 2)
private lemma strictMono_negRecip : StrictMono negRecip := fun m n hmn ↦ by
  dsimp only [negRecip]; rw [neg_div, neg_div]
  exact neg_lt_neg (one_div_lt_one_div_of_lt (by positivity) (by gcongr))
private noncomputable def seqBoolToHahn (b : ℕ → Bool) : HahnProduct ℚ (fun _ ↦ ℚ) := by
  classical
  exact mk (fun q ↦ if h : ∃ n : ℕ, negRecip n = q then if b h.choose then 1 else 0 else 0)
    (((Set.IsPWO.of_linearOrder (Set.univ : Set ℕ)).image_of_monotone
      strictMono_negRecip.monotone).mono fun q hq ↦ by
      by_contra hmem; exact hq (dite_eq_right fun ⟨n, hn⟩ ↦ hmem ⟨n, Set.mem_univ n, hn⟩))
/-- In `lexSplitQSubgroup`, `C_{-1/2}` embeds `(ℕ → Bool)` and is uncountable. -/
theorem not_countable_principalConvex_neg_half :
    ¬ Countable (principalConvexSubgroup lexSplitQSubgroup (-1/2 : ℚ)) := by
  classical
  let emb : (ℕ → Bool) → principalConvexSubgroup lexSplitQSubgroup (-1/2 : ℚ) := fun b ↦
    ⟨⟨toLex (seqBoolToHahn b), by
      rw [mem_lexSubgroup_iff, ofLex_toLex, mem_lexSplitQSubgroup_iff]
      have h0 : { q : ℚ | 0 ≤ q ∧ seqBoolToHahn b q ≠ 0 } = ∅ := by
        ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
        intro hq; dsimp only [seqBoolToHahn]; rw [mk_apply, dite_eq_right]; rintro ⟨n, rfl⟩
        exact hq.not_gt (div_neg_of_neg_of_pos (by norm_num) (by positivity))
      exact h0 ▸ Set.finite_empty⟩,
      (by rw [mem_principalConvexSubgroup_iff, ofLex_toLex, le_val_iff_forall]; intro q hq
          rw [WithTop.coe_lt_coe] at hq; dsimp only [seqBoolToHahn]; rw [mk_apply, dite_eq_right]
          rintro ⟨n, rfl⟩
          have hle : (-1/2 : ℚ) ≤ negRecip n := by
            dsimp only [negRecip]; rw [show (-1/2 : ℚ) = -(1/2) by norm_num, neg_div]
            exact neg_le_neg (one_div_le_one_div_of_le (by norm_num)
              (by linarith [Nat.cast_nonneg (α := ℚ) n]))
          exact hq.not_ge hle)⟩
  have hinj : Function.Injective emb := fun b₁ b₂ hb ↦ funext fun n ↦ by
    have h1 := congrArg (fun x : principalConvexSubgroup lexSplitQSubgroup (-1/2 : ℚ) ↦
      ofLex (x.1 : Lex (HahnProduct ℚ (fun _ ↦ ℚ))) (negRecip n)) hb
    have hval (c : ℕ → Bool) : seqBoolToHahn c (negRecip n) = if c n then 1 else 0 := by
      dsimp only [seqBoolToHahn]; rw [mk_apply, dite_eq_left ⟨n, rfl⟩,
        strictMono_negRecip.injective (⟨n, rfl⟩ : ∃ m : ℕ, negRecip m = negRecip n).choose_spec]
    dsimp only [emb] at h1; simp only [ofLex_toLex, hval] at h1
    cases h1b : b₁ n <;> cases h2b : b₂ n <;> simp_all
  intro _; have := Function.Injective.countable hinj
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool); obtain ⟨k, hk⟩ := hf fun n ↦ !(f n n)
  have hkk := congrFun hk k; cases h : f k k <;> simp [h] at hkk
/-- `q ↦ q + 2` on `ℚ` does not lift to any `σ ∈ oAutSubgroup` of `lexSplitQSubgroup`. -/
theorem not_exists_lift_shiftTwoOrderIso :
    ¬ ∃ σ : oAutSubgroup lexSplitQSubgroup,
      phiRank isHahnGroup_lexSplitQSubgroup σ = shiftTwoOrderIso := by
  rintro ⟨σ, hσ⟩; have e := principalConvexOrderIso isHahnGroup_lexSplitQSubgroup σ (-1/2 : ℚ)
  have hr : phiRank isHahnGroup_lexSplitQSubgroup σ (-1/2 : ℚ) = (3/2 : ℚ) := by
    rw [hσ, shiftTwoOrderIso_apply]; norm_num
  let f : principalConvexSubgroup lexSplitQSubgroup (-1/2 : ℚ) →
      principalConvexSubgroup lexSplitQSubgroup (3/2 : ℚ) := fun x ↦
    ⟨e x, mem_principalConvexSubgroup_iff.mpr (hr ▸ mem_principalConvexSubgroup_iff.mp (e x).2)⟩
  have hinj : Function.Injective f := fun _ _ hxy ↦ e.injective (Subtype.ext (congrArg
    (fun z : principalConvexSubgroup lexSplitQSubgroup (3/2 : ℚ) ↦
      (z : lexSubgroup lexSplitQSubgroup)) hxy))
  let _ := countable_principalConvex_three_halves
  exact not_countable_principalConvex_neg_half (Function.Injective.countable hinj)
/-- The negative summand `ℍ_{q < 0} ℚ` has the rank lifting property. -/
theorem hasRankLiftingProperty_top_qNeg :
    HasRankLiftingProperty (isHahnGroup_top (Γ := qNeg) (A := fun _ ↦ ℚ)) :=
  hasRankLiftingProperty_of_hasCanonicalRankLiftingProperty isHahnGroup_top
    hasCanonicalRankLiftingProperty_top_qNeg
/-- The nonnegative summand `∐_{q ≥ 0} ℚ` has the rank lifting property. -/
theorem hasRankLiftingProperty_hahnSum_qNonneg :
    HasRankLiftingProperty (isHahnGroup_hahnSumSubgroup (Γ := qNonneg) (A := fun _ ↦ ℚ)) :=
  hasRankLiftingProperty_of_hasCanonicalRankLiftingProperty isHahnGroup_hahnSumSubgroup
    hasCanonicalRankLiftingProperty_hahnSum_qNonneg
/-- `lexSplitQSubgroup` fails the rank lifting property (`es:lifting-not-preserved-lex-sums`). -/
theorem not_hasRankLiftingProperty_lexSplitQSubgroup :
    ¬ HasRankLiftingProperty isHahnGroup_lexSplitQSubgroup := by
  rintro ⟨Ψ, hΨ⟩
  exact not_exists_lift_shiftTwoOrderIso
    ⟨Ψ shiftTwoOrderIso, isRankSection_apply hΨ shiftTwoOrderIso⟩
/-- Order isomorphism `(qNeg ⊕ₗ qNonneg) ≃o ℚ` identifying the lexicographic sum of negative and
nonnegative rationals with `ℚ` (`es:lifting-not-preserved-lex-sums`). -/
def qNegLexSumQNonnegOrderIso : (qNeg ⊕ₗ qNonneg) ≃o ℚ where
  toFun x := match ofLex x with
    | Sum.inl q => q.1
    | Sum.inr q => q.1
  invFun q := if h : q < 0 then toLex (Sum.inl ⟨q, h⟩) else toLex (Sum.inr ⟨q, not_lt.mp h⟩)
  left_inv x := by
    rcases hx : ofLex x with q | q
    · obtain rfl : x = toLex (Sum.inl q) := toLex.injective hx
      simp [q.2]
    · obtain rfl : x = toLex (Sum.inr q) := toLex.injective hx
      simp [not_lt.mpr q.2]
  right_inv q := by
    by_cases h : q < 0
    · simp [h]
    · simp [h]
  map_rel_iff' {x y} := by
    rcases hx : ofLex x with a | a <;> rcases hy : ofLex y with b | b
    · obtain rfl : x = toLex (Sum.inl a) := toLex.injective hx
      obtain rfl : y = toLex (Sum.inl b) := toLex.injective hy
      exact (Subtype.coe_le_coe (x := a) (y := b)).trans
        (Sum.Lex.inl_le_inl_iff (a := a) (b := b)).symm
    · obtain rfl : x = toLex (Sum.inl a) := toLex.injective hx
      obtain rfl : y = toLex (Sum.inr b) := toLex.injective hy
      exact iff_of_true (a.2.trans_le b.2).le (Sum.Lex.inl_lt_inr a b).le
    · obtain rfl : x = toLex (Sum.inr a) := toLex.injective hx
      obtain rfl : y = toLex (Sum.inl b) := toLex.injective hy
      exact iff_of_false (not_le_of_gt (b.2.trans_le a.2)) Sum.Lex.not_inr_le_inl
    · obtain rfl : x = toLex (Sum.inr a) := toLex.injective hx
      obtain rfl : y = toLex (Sum.inr b) := toLex.injective hy
      exact (Subtype.coe_le_coe (x := a) (y := b)).trans
        (Sum.Lex.inr_le_inr_iff (a := a) (b := b)).symm
@[simp] theorem qNegLexSumQNonnegOrderIso_inl (q : qNeg) :
    qNegLexSumQNonnegOrderIso (toLex (Sum.inl q)) = q.1 := by rfl
@[simp] theorem qNegLexSumQNonnegOrderIso_inr (q : qNonneg) :
    qNegLexSumQNonnegOrderIso (toLex (Sum.inr q)) = q.1 := by rfl
@[simp] theorem qNegLexSumQNonnegOrderIso_symm_inl (q : qNeg) :
    qNegLexSumQNonnegOrderIso.symm q.1 = toLex (Sum.inl q) :=
  qNegLexSumQNonnegOrderIso.symm_apply_eq.mpr rfl
@[simp] theorem qNegLexSumQNonnegOrderIso_symm_inr (q : qNonneg) :
    qNegLexSumQNonnegOrderIso.symm q.1 = toLex (Sum.inr q) :=
  qNegLexSumQNonnegOrderIso.symm_apply_eq.mpr rfl
private def sumElimQ (x : qNeg ⊕ₗ qNonneg) :
    Sum.elim (fun _ : qNeg ↦ ℚ) (fun _ : qNonneg ↦ ℚ) (ofLex x) → ℚ :=
  match ofLex x with
  | Sum.inl _ => id
  | Sum.inr _ => id
private lemma sumElimQ_eq_zero_iff (x : qNeg ⊕ₗ qNonneg)
    (v : Sum.elim (fun _ : qNeg ↦ ℚ) (fun _ : qNonneg ↦ ℚ) (ofLex x)) :
    sumElimQ x v = 0 ↔ v = 0 := by
  obtain ⟨s, rfl⟩ := toLex.surjective x
  cases s <;> rfl
private noncomputable def lexSumQOrderIsoSplitQ :
    lexSubgroup (lexSumHahnSubgroup (⊤ : AddSubgroup (HahnProduct qNeg (fun _ ↦ ℚ)))
      (hahnSumSubgroup qNonneg (fun _ ↦ ℚ))) ≃+o
      lexSubgroup lexSplitQSubgroup :=
  (lexSumHahnOrderAddEquiv (⊤ : AddSubgroup (HahnProduct qNeg (fun _ ↦ ℚ)))
    (hahnSumSubgroup qNonneg (fun _ ↦ ℚ))).trans lexSplitQOrderAddEquiv.symm
private lemma lexSumQOrderIsoSplitQ_apply_val
    (g : lexSumHahnSubgroup (⊤ : AddSubgroup (HahnProduct qNeg (fun _ ↦ ℚ)))
      (hahnSumSubgroup qNonneg (fun _ ↦ ℚ))) :
    (((lexSubgroupEquiv lexSplitQSubgroup).symm
      (lexSumQOrderIsoSplitQ (lexSubgroupEquiv _ g)) : lexSplitQSubgroup) :
        HahnProduct ℚ (fun _ ↦ ℚ)).val =
      WithTop.map qNegLexSumQNonnegOrderIso
        (g : HahnProduct (qNeg ⊕ₗ qNonneg)
          (fun x ↦ Sum.elim (fun _ : qNeg ↦ ℚ) (fun _ : qNonneg ↦ ℚ) (ofLex x))).val := by
  let y : lexSplitQSubgroup :=
    (lexSubgroupEquiv lexSplitQSubgroup).symm (lexSumQOrderIsoSplitQ (lexSubgroupEquiv _ g))
  have hy_raw : ∀ q : ℚ, (y : HahnProduct ℚ (fun _ ↦ ℚ)) q =
      if h : q < 0 then lexSumFst g.1 ⟨q, h⟩
      else lexSumSnd g.1 ⟨q, not_lt.mp h⟩ := by
    intro q
    dsimp only [y, lexSumQOrderIsoSplitQ]
    rw [lexSubgroupEquiv_symm_apply, OrderAddMonoidIso.trans_apply, lexSumHahnOrderAddEquiv_apply]
    simp only [lexSubgroupEquiv_apply, ofLex_toLex]
    rfl
  have hy_iso : ∀ x : qNeg ⊕ₗ qNonneg,
      (y : HahnProduct ℚ (fun _ ↦ ℚ)) (qNegLexSumQNonnegOrderIso x) = sumElimQ x (g.1 x) := by
    intro x
    rcases hx : ofLex x with a | a
    · obtain rfl : x = toLex (Sum.inl a) := toLex.injective hx
      rw [qNegLexSumQNonnegOrderIso_inl, hy_raw, dite_eq_left a.2]; rfl
    · obtain rfl : x = toLex (Sum.inr a) := toLex.injective hx
      rw [qNegLexSumQNonnegOrderIso_inr, hy_raw, dite_eq_right (not_lt.mpr a.2)]; rfl
  have hy_symm : ∀ q : ℚ, (y : HahnProduct ℚ (fun _ ↦ ℚ)) q =
      sumElimQ (qNegLexSumQNonnegOrderIso.symm q) (g.1 (qNegLexSumQNonnegOrderIso.symm q)) := by
    intro q
    simpa using hy_iso (qNegLexSumQNonnegOrderIso.symm q)
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  · have hg : (g : HahnProduct (qNeg ⊕ₗ qNonneg)
        (fun x ↦ Sum.elim (fun _ : qNeg ↦ ℚ) (fun _ : qNonneg ↦ ℚ) (ofLex x))) ≠ 0 :=
      mt ZeroMemClass.coe_eq_zero.mp hg0
    let γ := (g : HahnProduct (qNeg ⊕ₗ qNonneg)
      (fun x ↦ Sum.elim (fun _ : qNeg ↦ ℚ) (fun _ : qNonneg ↦ ℚ) (ofLex x))).valUntop hg
    have hvg : (g : HahnProduct (qNeg ⊕ₗ qNonneg)
        (fun x ↦ Sum.elim (fun _ : qNeg ↦ ℚ) (fun _ : qNonneg ↦ ℚ) (ofLex x))).val = γ :=
      (coe_valUntop hg).symm
    rw [hvg, WithTop.map_coe]
    refine val_eq_of_le ?_ fun q hq ↦ ?_
    · rw [mem_support, hy_iso, ne_eq, sumElimQ_eq_zero_iff]
      exact apply_valUntop_ne_zero hg
    · rw [mem_support, hy_symm, ne_eq, sumElimQ_eq_zero_iff] at hq
      exact qNegLexSumQNonnegOrderIso.le_symm_apply.mp (valUntop_le_of_apply_ne_zero hg hq)
/-- The lexicographic sum `(ℍ_{q < 0} ℚ) ⨿ (∐_{q ≥ 0} ℚ)` fails the rank lifting property,
completing Example . -/
theorem not_hasRankLiftingProperty_lexSum_qNeg_qNonneg :
    ¬ HasRankLiftingProperty (isHahnGroup_lexSumHahnSubgroup
      (isHahnGroup_top (Γ := qNeg) (A := fun _ ↦ ℚ))
      (isHahnGroup_hahnSumSubgroup (Γ := qNonneg) (A := fun _ ↦ ℚ))) := by
  rintro ⟨Ψ, hΨ⟩
  let Gsum := lexSumHahnSubgroup (⊤ : AddSubgroup (HahnProduct qNeg (fun _ ↦ ℚ)))
    (hahnSumSubgroup qNonneg (fun _ ↦ ℚ))
  let hGsum := isHahnGroup_lexSumHahnSubgroup
    (isHahnGroup_top (Γ := qNeg) (A := fun _ ↦ ℚ))
    (isHahnGroup_hahnSumSubgroup (Γ := qNonneg) (A := fun _ ↦ ℚ))
  let iso := qNegLexSumQNonnegOrderIso
  let τ : (qNeg ⊕ₗ qNonneg) ≃o (qNeg ⊕ₗ qNonneg) :=
    iso.trans (shiftTwoOrderIso.trans iso.symm)
  let σ : oAutSubgroup Gsum := Ψ τ
  have hσ : phiRank hGsum σ = τ := isRankSection_apply hΨ τ
  let σ' : oAutSubgroup lexSplitQSubgroup :=
    (oAutSubgroupMulEquivOrderAddMonoidIso lexSplitQSubgroup).symm
      (lexSumQOrderIsoSplitQ.symm.trans
        ((oAutSubgroupMulEquivOrderAddMonoidIso Gsum σ).trans lexSumQOrderIsoSplitQ))
  refine not_exists_lift_shiftTwoOrderIso ⟨σ', ?_⟩
  rw [phiRank_apply]
  refine valAutRankHom_eq isHahnGroup_lexSplitQSubgroup _ fun y ↦ ?_
  let g : Gsum := (lexSubgroupEquiv Gsum).symm
    (lexSumQOrderIsoSplitQ.symm (lexSubgroupEquiv lexSplitQSubgroup y))
  have hy : y = (lexSubgroupEquiv lexSplitQSubgroup).symm
      (lexSumQOrderIsoSplitQ (lexSubgroupEquiv Gsum g)) := by simp [g]
  have hσy : σ'.1 y = (lexSubgroupEquiv lexSplitQSubgroup).symm
      (lexSumQOrderIsoSplitQ (lexSubgroupEquiv Gsum (σ.1 g))) := by
    change ((oAutSubgroupMulEquivOrderAddMonoidIso lexSplitQSubgroup).symm _ :
      Multiplicative (AddAut lexSplitQSubgroup)).toAdd y = _
    rw [oAutSubgroupMulEquivOrderAddMonoidIso_symm_apply]
    simp [g, oAutSubgroupMulEquivOrderAddMonoidIso_apply]
  have hval1 : ((y : lexSplitQSubgroup) : HahnProduct ℚ (fun _ ↦ ℚ)).val =
      WithTop.map iso (g : HahnProduct (qNeg ⊕ₗ qNonneg)
        (fun x ↦ Sum.elim (fun _ : qNeg ↦ ℚ) (fun _ : qNonneg ↦ ℚ) (ofLex x))).val := by
    conv_lhs => rw [hy]
    exact lexSumQOrderIsoSplitQ_apply_val g
  have hval2 : ((σ'.1 y : lexSplitQSubgroup) : HahnProduct ℚ (fun _ ↦ ℚ)).val =
      WithTop.map iso ((σ.1 g : Gsum) : HahnProduct (qNeg ⊕ₗ qNonneg)
        (fun x ↦ Sum.elim (fun _ : qNeg ↦ ℚ) (fun _ : qNonneg ↦ ℚ) (ofLex x))).val := by
    conv_lhs => rw [hσy]
    exact lexSumQOrderIsoSplitQ_apply_val (σ.1 g)
  have hspec : ((σ.1 g : Gsum) : HahnProduct (qNeg ⊕ₗ qNonneg)
        (fun x ↦ Sum.elim (fun _ : qNeg ↦ ℚ) (fun _ : qNonneg ↦ ℚ) (ofLex x))).val =
      WithTop.map τ (g : HahnProduct (qNeg ⊕ₗ qNonneg)
        (fun x ↦ Sum.elim (fun _ : qNeg ↦ ℚ) (fun _ : qNonneg ↦ ℚ) (ofLex x))).val := by
    rw [← hσ, phiRank_spec hGsum σ g]
  rw [hval1, hval2, hspec, WithTop.map_map, WithTop.map_map]
  congr 1; ext x; simp [τ, iso]
end LexSumCounterexample

section LexSumSufficient
section LexSumLifting
universe u
variable {Γ₁ Γ₂ : Type*} [LinearOrder Γ₁] [LinearOrder Γ₂] {A₁ : Γ₁ → Type u} {A₂ : Γ₂ → Type u}
  [∀ γ₁, AddCommGroup (A₁ γ₁)] [∀ γ₂, AddCommGroup (A₂ γ₂)] [∀ γ₁, LinearOrder (A₁ γ₁)]
  [∀ γ₂, LinearOrder (A₂ γ₂)] [∀ γ₁, IsOrderedAddMonoid (A₁ γ₁)]
  [∀ γ₂, IsOrderedAddMonoid (A₂ γ₂)] [∀ γ₁, Archimedean (A₁ γ₁)] [∀ γ₂, Archimedean (A₂ γ₂)]
  [∀ γ₁, Nontrivial (A₁ γ₁)] [∀ γ₂, Nontrivial (A₂ γ₂)]
/-- Lifting theorem on `lexSumHahnSubgroup G₁ G₂` when summand rank restrictions lift. -/
theorem exists_lift_lexSum_of_lifts {G₁ : AddSubgroup (HahnProduct Γ₁ A₁)}
    {G₂ : AddSubgroup (HahnProduct Γ₂ A₂)} (hG₁ : IsHahnGroup G₁) (hG₂ : IsHahnGroup G₂)
    (σ₁ : oAutSubgroup G₁) (σ₂ : oAutSubgroup G₂) (τ : (Γ₁ ⊕ₗ Γ₂) ≃o (Γ₁ ⊕ₗ Γ₂))
    (hτ₁ : ∀ γ₁, τ (Sum.Lex.inlOrderEmbedding γ₁) =
      Sum.Lex.inlOrderEmbedding (phiRank hG₁ σ₁ γ₁))
    (hτ₂ : ∀ γ₂, τ (Sum.Lex.inrOrderEmbedding γ₂) =
      Sum.Lex.inrOrderEmbedding (phiRank hG₂ σ₂ γ₂)) :
    ∃ σ : oAutSubgroup (lexSumHahnSubgroup G₁ G₂),
      phiRank (isHahnGroup_lexSumHahnSubgroup hG₁ hG₂) σ = τ := by
  let e₁ := oAutSubgroupMulEquivOrderAddMonoidIso G₁ σ₁
  let e₂ := oAutSubgroupMulEquivOrderAddMonoidIso G₂ σ₂
  let eProd : Lex (lexSubgroup G₁ × lexSubgroup G₂) ≃+o Lex (lexSubgroup G₁ × lexSubgroup G₂) :=
    orderAddIsoOfAddEquiv
      { toFun := fun p ↦ toLex (e₁ (ofLex p).1, e₂ (ofLex p).2)
        invFun := fun p ↦ toLex (e₁.symm (ofLex p).1, e₂.symm (ofLex p).2)
        left_inv := fun _ ↦
          ofLex.injective (Prod.ext (e₁.symm_apply_apply _) (e₂.symm_apply_apply _))
        right_inv := fun _ ↦
          ofLex.injective (Prod.ext (e₁.apply_symm_apply _) (e₂.apply_symm_apply _))
        map_add' := fun _ _ ↦ ofLex.injective (Prod.ext (map_add e₁ _ _) (map_add e₂ _ _)) }
      fun p hp ↦ by
        rw [Prod.Lex.lt_iff] at hp ⊢; rcases hp with h1 | ⟨h1, h2⟩
        · exact Or.inl (by simpa using (map_lt_map_iff e₁).mpr h1)
        · refine Or.inr ⟨?_, by simpa using (map_lt_map_iff e₂).mpr h2⟩
          have hz : (ofLex p).1 = 0 := h1.symm
          change (0 : lexSubgroup G₁) = e₁ (ofLex p).1; rw [hz, map_zero]
  let G := lexSumHahnSubgroup G₁ G₂; let eqv := lexSumHahnOrderAddEquiv G₁ G₂
  let σ : oAutSubgroup G :=
    (oAutSubgroupMulEquivOrderAddMonoidIso G).symm (eqv.trans (eProd.trans eqv.symm))
  refine ⟨σ, ?_⟩; rw [phiRank_apply]
  refine valAutRankHom_eq (isHahnGroup_lexSumHahnSubgroup hG₁ hG₂) _ fun g ↦ ?_
  let g₁ : G₁ := ⟨lexSumFst g.1, (mem_lexSumHahnSubgroup_iff.mp g.2).1⟩
  let g₂ : G₂ := ⟨lexSumSnd g.1, (mem_lexSumHahnSubgroup_iff.mp g.2).2⟩
  have hσ_eq : (σ.1 g : G).1 = lexSumMk (σ₁.1 g₁ : G₁).1 (σ₂.1 g₂ : G₂).1 := by
    change (((oAutSubgroupMulEquivOrderAddMonoidIso G).symm _ :
      Multiplicative (AddAut G)).toAdd g : G).1 = _
    rw [oAutSubgroupMulEquivOrderAddMonoidIso_symm_apply, lexSubgroupEquiv_symm_apply]
    have h1 : eqv (lexSubgroupEquiv G g) =
        toLex (lexSubgroupEquiv G₁ g₁, lexSubgroupEquiv G₂ g₂) := by
      change lexSumHahnOrderAddEquiv G₁ G₂ (lexSubgroupEquiv G g) = _
      rw [lexSumHahnOrderAddEquiv_apply]; apply ofLex.injective
      ext1 <;> exact Subtype.ext (ofLex.injective (by simp [lexSubgroupEquiv_apply]; rfl))
    have h2 : eProd (toLex (lexSubgroupEquiv G₁ g₁, lexSubgroupEquiv G₂ g₂)) =
        toLex (lexSubgroupEquiv G₁ (σ₁.1.toAdd g₁), lexSubgroupEquiv G₂ (σ₂.1.toAdd g₂)) := by
      apply ofLex.injective
      ext1 <;> simp [eProd, e₁, e₂, oAutSubgroupMulEquivOrderAddMonoidIso_apply]
    change ofLex (eqv.symm (eProd (eqv (lexSubgroupEquiv G g)))).1 = _
    rw [h1, h2]; exact lexSumHahnOrderAddEquiv_symm_apply (σ₁.1.toAdd g₁) (σ₂.1.toAdd g₂)
  have hσ_fst : lexSumFst (σ.1 g : G).1 = (σ₁.1 g₁ : G₁).1 := by rw [hσ_eq, lexSumFst_lexSumMk]
  have hσ_snd : lexSumSnd (σ.1 g : G).1 = (σ₂.1 g₂ : G₂).1 := by rw [hσ_eq, lexSumSnd_lexSumMk]
  by_cases h1 : lexSumFst g.1 = 0
  · have hσ_fst0 : lexSumFst (σ.1 g : G).1 = 0 := by
      rw [hσ_fst, show g₁ = 0 from Subtype.ext h1, map_zero, ZeroMemClass.coe_zero]
    by_cases h2 : lexSumSnd g.1 = 0
    · have hg0 : g = 0 := Subtype.ext (ext fun x ↦ by
        have hpt : ∀ s : Γ₁ ⊕ Γ₂, g.1 (toLex s) =
            (0 : HahnProduct (Γ₁ ⊕ₗ Γ₂) (fun y ↦ Sum.elim A₁ A₂ (ofLex y))) (toLex s) :=
          Sum.rec (DFunLike.congr_fun h1) (DFunLike.congr_fun h2)
        exact hpt (ofLex x))
      subst hg0; simp
    · have hσ2ne : lexSumSnd (σ.1 g : G).1 ≠ 0 := fun h0 ↦ h2 (congrArg Subtype.val
        ((map_eq_zero_iff σ₂.1.toAdd σ₂.1.toAdd.injective).mp (Subtype.ext (hσ_snd ▸ h0))))
      rw [val_lexSum_of_fst_eq_zero h1 h2, val_lexSum_of_fst_eq_zero hσ_fst0 hσ2ne, hσ_snd,
        ← phiRank_spec hG₂ σ₂ g₂, WithTop.map_map, WithTop.map_map]
      congr 1; ext γ₂; exact hτ₂ γ₂
  · have hσ1ne : lexSumFst (σ.1 g : G).1 ≠ 0 := fun h0 ↦ h1 (congrArg Subtype.val
      ((map_eq_zero_iff σ₁.1.toAdd σ₁.1.toAdd.injective).mp (Subtype.ext (hσ_fst ▸ h0))))
    rw [val_lexSum_of_fst_ne_zero h1, val_lexSum_of_fst_ne_zero hσ1ne, hσ_fst,
      ← phiRank_spec hG₁ σ₁ g₁, WithTop.map_map, WithTop.map_map]
    congr 1; ext γ₁; exact hτ₁ γ₁
/-- Restrict an order automorphism `τ : β ≃o β` to `α ≃o α` along an order embedding `e : α ↪o β`
whose range is setwise preserved by `τ`. -/
noncomputable def restrictOrderIsoOfRange {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ↪o β) (τ : β ≃o β) (he : τ '' Set.range e = Set.range e) :
    { f : α ≃o α // ∀ a, τ (e a) = e (f a) } := by
  classical
  have hfwd : ∀ a : α, ∃ b : α, e b = τ (e a) := fun a ↦ by
    change τ (e a) ∈ Set.range e; rw [← he]; exact ⟨e a, ⟨a, rfl⟩, rfl⟩
  have hbwd : ∀ a : α, ∃ c : α, τ (e c) = e a := fun a ↦
    let ⟨_, ⟨c, rfl⟩, hc⟩ := (he.symm ▸ ⟨a, rfl⟩ : e a ∈ τ '' Set.range e); ⟨c, hc⟩
  refine ⟨{
    toFun := fun a ↦ (hfwd a).choose, invFun := fun a ↦ (hbwd a).choose
    left_inv := fun a ↦ e.injective (τ.injective
      (by rw [(hbwd _).choose_spec, (hfwd a).choose_spec]))
    right_inv := fun a ↦ e.injective (by rw [(hfwd _).choose_spec, (hbwd a).choose_spec])
    map_rel_iff' := fun {a b} ↦ by
      change (hfwd a).choose ≤ (hfwd b).choose ↔ a ≤ b
      rw [← e.le_iff_le, (hfwd a).choose_spec, (hfwd b).choose_spec, τ.le_iff_le, e.le_iff_le] },
    fun a ↦ (hfwd a).choose_spec.symm⟩
/-- Preservation of rank lifting under `⊕ₗ` (`prop:condition-lifting-preserved-lex`). -/
theorem prop_condition_lifting_preserved_lex {G₁ : AddSubgroup (HahnProduct Γ₁ A₁)}
    {G₂ : AddSubgroup (HahnProduct Γ₂ A₂)} {hG₁ : IsHahnGroup G₁} {hG₂ : IsHahnGroup G₂}
    (hL₁ : HasRankLiftingProperty hG₁) (hL₂ : HasRankLiftingProperty hG₂)
    (τ : (Γ₁ ⊕ₗ Γ₂) ≃o (Γ₁ ⊕ₗ Γ₂))
    (hτ₁ : τ '' Set.range Sum.Lex.inlOrderEmbedding = Set.range Sum.Lex.inlOrderEmbedding)
    (hτ₂ : τ '' Set.range Sum.Lex.inrOrderEmbedding = Set.range Sum.Lex.inrOrderEmbedding) :
    ∃ σ : oAutSubgroup (lexSumHahnSubgroup G₁ G₂),
      phiRank (isHahnGroup_lexSumHahnSubgroup hG₁ hG₂) σ = τ := by
  obtain ⟨τ₁, h1⟩ := restrictOrderIsoOfRange Sum.Lex.inlOrderEmbedding τ hτ₁
  obtain ⟨τ₂, h2⟩ := restrictOrderIsoOfRange Sum.Lex.inrOrderEmbedding τ hτ₂
  obtain ⟨Ψ₁, hΨ₁⟩ := hL₁; obtain ⟨Ψ₂, hΨ₂⟩ := hL₂
  exact exists_lift_lexSum_of_lifts hG₁ hG₂ (Ψ₁ τ₁) (Ψ₂ τ₂) τ
    (fun γ₁ ↦ by rw [isRankSection_apply hΨ₁ τ₁]; exact h1 γ₁)
    (fun γ₂ ↦ by rw [isRankSection_apply hΨ₂ τ₂]; exact h2 γ₂)
/-- Preservation of rank lifting under `⊕ₗ` from forward subset invariance of each summand
(`prop:condition-lifting-preserved-lex`). -/
theorem prop_condition_lifting_preserved_lex_of_subset {G₁ : AddSubgroup (HahnProduct Γ₁ A₁)}
    {G₂ : AddSubgroup (HahnProduct Γ₂ A₂)} {hG₁ : IsHahnGroup G₁} {hG₂ : IsHahnGroup G₂}
    (hL₁ : HasRankLiftingProperty hG₁) (hL₂ : HasRankLiftingProperty hG₂)
    (τ : (Γ₁ ⊕ₗ Γ₂) ≃o (Γ₁ ⊕ₗ Γ₂))
    (hτ₁ : τ '' Set.range Sum.Lex.inlOrderEmbedding ⊆ Set.range Sum.Lex.inlOrderEmbedding)
    (hτ₂ : τ '' Set.range Sum.Lex.inrOrderEmbedding ⊆ Set.range Sum.Lex.inrOrderEmbedding) :
    ∃ σ : oAutSubgroup (lexSumHahnSubgroup G₁ G₂),
      phiRank (isHahnGroup_lexSumHahnSubgroup hG₁ hG₂) σ = τ := by
  have hdisj : Disjoint (Set.range (Sum.Lex.inlOrderEmbedding : Γ₁ ↪o Γ₁ ⊕ₗ Γ₂))
      (Set.range (Sum.Lex.inrOrderEmbedding : Γ₂ ↪o Γ₁ ⊕ₗ Γ₂)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨γ₁, rfl⟩ ⟨γ₂, h⟩
    have h' := toLex.injective h
    cases h'
  have hτ₁_eq : τ '' Set.range Sum.Lex.inlOrderEmbedding = Set.range Sum.Lex.inlOrderEmbedding := by
    refine Set.Subset.antisymm hτ₁ ?_
    rintro y ⟨γ₁, rfl⟩
    obtain ⟨x, hx⟩ := τ.surjective (Sum.Lex.inlOrderEmbedding γ₁)
    rcases hx' : ofLex x with δ₁ | δ₂
    · obtain rfl : x = toLex (Sum.inl δ₁) := toLex.injective hx'
      exact ⟨Sum.Lex.inlOrderEmbedding δ₁, ⟨δ₁, rfl⟩, hx⟩
    · obtain rfl : x = toLex (Sum.inr δ₂) := toLex.injective hx'
      exfalso
      refine Set.disjoint_left.mp hdisj ⟨γ₁, rfl⟩
        (hτ₂ ⟨Sum.Lex.inrOrderEmbedding δ₂, ⟨δ₂, rfl⟩, hx⟩)
  have hτ₂_eq : τ '' Set.range Sum.Lex.inrOrderEmbedding = Set.range Sum.Lex.inrOrderEmbedding := by
    refine Set.Subset.antisymm hτ₂ ?_
    rintro y ⟨γ₂, rfl⟩
    obtain ⟨x, hx⟩ := τ.surjective (Sum.Lex.inrOrderEmbedding γ₂)
    rcases hx' : ofLex x with δ₁ | δ₂
    · obtain rfl : x = toLex (Sum.inl δ₁) := toLex.injective hx'
      exfalso
      refine Set.disjoint_left.mp hdisj
        (hτ₁ ⟨Sum.Lex.inlOrderEmbedding δ₁, ⟨δ₁, rfl⟩, hx⟩) ⟨γ₂, rfl⟩
    · obtain rfl : x = toLex (Sum.inr δ₂) := toLex.injective hx'
      exact ⟨Sum.Lex.inrOrderEmbedding δ₂, ⟨δ₂, rfl⟩, hx⟩
  exact prop_condition_lifting_preserved_lex hL₁ hL₂ τ hτ₁_eq hτ₂_eq

/-- Joint intended-domain non-vacuity witness for `lifting_principal_convex_sbgps` on the
Hahn sum `∐_{n ∈ ℤ} ℚ` with the nontrivial rank automorphism `shiftOneOrderIso`. -/
theorem intended_domain_lifting_principal_convex_witness :
    let G := hahnSumSubgroup ℤ (fun _ : ℤ ↦ ℚ)
    IsHahnGroup G ∧ shiftOneOrderIso ≠ 1 ∧
      (∃ σ : oAutSubgroup G, phiRank isHahnGroup_hahnSumSubgroup σ = shiftOneOrderIso) ∧
      (∃ σc : ∀ γ : ℤ,
          principalConvexSubgroup G γ ≃+o principalConvexSubgroup G (shiftOneOrderIso γ),
        ∀ {δ γ : ℤ} (h : δ < γ) (x : principalConvexSubgroup G γ),
          (σc δ ⟨x.1, principalConvexSubgroup_mono h.le x.2⟩ : lexSubgroup G) =
            (σc γ x : lexSubgroup G)) := by
  intro G
  have hshift : shiftOneOrderIso ≠ 1 := fun h ↦ by
    have h0 := DFunLike.congr_fun h 0
    simp at h0
  have hlift : ∃ σ : oAutSubgroup G, phiRank isHahnGroup_hahnSumSubgroup σ = shiftOneOrderIso :=
    ⟨canonicalRankSection isHahnGroup_hahnSumSubgroup
        hasCanonicalRankLiftingProperty_hahnSumSubgroup shiftOneOrderIso,
      isRankSection_apply
        (isRankSection_canonicalRankSection isHahnGroup_hahnSumSubgroup
          hasCanonicalRankLiftingProperty_hahnSumSubgroup)
        shiftOneOrderIso⟩
  exact ⟨isHahnGroup_hahnSumSubgroup, hshift, hlift,
    (lifting_principal_convex_sbgps isHahnGroup_hahnSumSubgroup shiftOneOrderIso).mp hlift⟩

/-- Joint intended-domain non-vacuity witness for `prop_condition_lifting_preserved_lex` on
the lexicographic sum `(∐_{n ∈ ℤ} ℚ) ⨿ (∐_{n ∈ ℤ} ℚ)` with the summand-preserving
automorphism sending `inl n ↦ inl (n + 1)` and `inr n ↦ inr (n + 1)`. -/
theorem intended_domain_lexSum_lifting_witness :
    let G₁ := hahnSumSubgroup ℤ (fun _ : ℤ ↦ ℚ)
    let τ : (ℤ ⊕ₗ ℤ) ≃o (ℤ ⊕ₗ ℤ) :=
      { toFun := fun x ↦ match ofLex x with
          | Sum.inl n => toLex (Sum.inl (n + 1))
          | Sum.inr n => toLex (Sum.inr (n + 1))
        invFun := fun x ↦ match ofLex x with
          | Sum.inl n => toLex (Sum.inl (n - 1))
          | Sum.inr n => toLex (Sum.inr (n - 1))
        left_inv := fun x ↦ by
          rcases hx : ofLex x with n | n
          · obtain rfl : x = toLex (Sum.inl n) := toLex.injective hx
            simp
          · obtain rfl : x = toLex (Sum.inr n) := toLex.injective hx
            simp
        right_inv := fun x ↦ by
          rcases hx : ofLex x with n | n
          · obtain rfl : x = toLex (Sum.inl n) := toLex.injective hx
            simp
          · obtain rfl : x = toLex (Sum.inr n) := toLex.injective hx
            simp
        map_rel_iff' := fun {x y} ↦ by
          rcases hx : ofLex x with a | a <;> rcases hy : ofLex y with b | b
          · obtain rfl : x = toLex (Sum.inl a) := toLex.injective hx
            obtain rfl : y = toLex (Sum.inl b) := toLex.injective hy
            exact (Sum.Lex.inl_le_inl_iff (a := a + 1) (b := b + 1)).trans
              ((add_le_add_iff_right 1).trans (Sum.Lex.inl_le_inl_iff (a := a) (b := b)).symm)
          · obtain rfl : x = toLex (Sum.inl a) := toLex.injective hx
            obtain rfl : y = toLex (Sum.inr b) := toLex.injective hy
            exact iff_of_true (Sum.Lex.inl_lt_inr _ _).le (Sum.Lex.inl_lt_inr _ _).le
          · obtain rfl : x = toLex (Sum.inr a) := toLex.injective hx
            obtain rfl : y = toLex (Sum.inl b) := toLex.injective hy
            exact iff_of_false Sum.Lex.not_inr_le_inl Sum.Lex.not_inr_le_inl
          · obtain rfl : x = toLex (Sum.inr a) := toLex.injective hx
            obtain rfl : y = toLex (Sum.inr b) := toLex.injective hy
            exact (Sum.Lex.inr_le_inr_iff (a := a + 1) (b := b + 1)).trans
              ((add_le_add_iff_right 1).trans (Sum.Lex.inr_le_inr_iff (a := a) (b := b)).symm) }
    HasRankLiftingProperty (isHahnGroup_hahnSumSubgroup (Γ := ℤ) (A := fun _ ↦ ℚ)) ∧ τ ≠ 1 ∧
      τ '' Set.range Sum.Lex.inlOrderEmbedding = Set.range Sum.Lex.inlOrderEmbedding ∧
      τ '' Set.range Sum.Lex.inrOrderEmbedding = Set.range Sum.Lex.inrOrderEmbedding ∧
      (∃ σ : oAutSubgroup (lexSumHahnSubgroup G₁ G₁),
        phiRank
          (isHahnGroup_lexSumHahnSubgroup isHahnGroup_hahnSumSubgroup isHahnGroup_hahnSumSubgroup)
          σ = τ) := by
  intro G₁ τ
  have hL₁ : HasRankLiftingProperty (isHahnGroup_hahnSumSubgroup (Γ := ℤ) (A := fun _ ↦ ℚ)) :=
    hasRankLiftingProperty_of_hasCanonicalRankLiftingProperty isHahnGroup_hahnSumSubgroup
      hasCanonicalRankLiftingProperty_hahnSumSubgroup
  have hτ_ne : τ ≠ 1 := fun h ↦ by
    have h0 := congrArg (fun z : ℤ ⊕ₗ ℤ ↦ ofLex z) (DFunLike.congr_fun h (toLex (Sum.inl 0)))
    simp [τ] at h0
  have hτ₁ : τ '' Set.range Sum.Lex.inlOrderEmbedding = Set.range Sum.Lex.inlOrderEmbedding := by
    ext x; constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n + 1, rfl⟩
    · rintro ⟨n, rfl⟩
      refine ⟨Sum.Lex.inlOrderEmbedding (n - 1), ⟨n - 1, rfl⟩, ?_⟩
      change toLex (Sum.inl (n - 1 + 1)) = toLex (Sum.inl n)
      rw [sub_add_cancel]
  have hτ₂ : τ '' Set.range Sum.Lex.inrOrderEmbedding = Set.range Sum.Lex.inrOrderEmbedding := by
    ext x; constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n + 1, rfl⟩
    · rintro ⟨n, rfl⟩
      refine ⟨Sum.Lex.inrOrderEmbedding (n - 1), ⟨n - 1, rfl⟩, ?_⟩
      change toLex (Sum.inr (n - 1 + 1)) = toLex (Sum.inr n)
      rw [sub_add_cancel]
  exact ⟨hL₁, hτ_ne, hτ₁, hτ₂, prop_condition_lifting_preserved_lex hL₁ hL₁ τ hτ₁ hτ₂⟩
end LexSumLifting
end LexSumSufficient
end Papers.arxiv_2302_06290
