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

public import PaperLib.GroupTheory.Automorphism.HahnGroup.LexOrder
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2302_06290.Skeleton

import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Lifting from the Skeleton to `v-Aut G`

This module formalizes Section 3.2 (`section-lifting-skeleton`) of Kuhlmann and Serra,
*Automorphisms of valued Hahn groups* (`arXiv:2302.06290`):

1. `phiSkeleton : valAutSubgroup G →* SkeletonAut Γ A` (`Φ_S`, Eq. `eq:phi-skeleton`), the normal
   subgroup `intValAut` (`def:internal`), and its valuation/leading-coefficient characterizations
   (`rmk:internal-by-valuation`, Eq. `eq:internal-by-valuation`).
2. Sections `IsSkeletonSection` (`def:lifting-property-skeleton`), `HasSkeletonLiftingProperty`,
   external automorphisms `skeletonExtValAut` (`def:skeleton-ext`), quotient isomorphism
   `valAutQuotIntMulEquivSkeletonAut`, complement `intValAut_isComplement'_skeletonExtValAut`,
   semidirect decompositions `hofberger_groups` / `hofberger_groups_skeletonAut`
   (`thm:hofberger-groups`), and joint intended-domain non-vacuity witness
   `intended_domain_hofberger_groups_witness`.
3. Canonical skeleton lifting (`def:can-lift-prop-skeleton`): `canonicalSkeletonLiftFun`,
   `canonicalSkeletonLiftProduct`, `CanonicalSkeletonLifts`,
   `HasCanonicalSkeletonLiftingProperty`, `canonicalSkeletonSection`, and ordered companions
   (`canonicalSkeletonLiftFun_lex_pos`, `canonicalOrderSkeletonLiftProduct`,
   `CanonicalOrderSkeletonLifts`, `canonicalOrderSkeletonSection`).

## Source correspondence

- `paper_grp_2026-02-26.tex`:
  - Eq. : `phiSkeleton`, `phiSkeleton_rank`, `phiSkeleton_comp`.
  - : `intValAut`, `mem_intValAut_iff`, `intValAut_normal`.
  - , Eq. :
    `mem_intValAut_iff_val_and_leading`, `mem_intValAut_iff_val_eq_apply`,
    `mem_intValAut_iff_forall_val_eq_apply`.
  - : `IsSkeletonSection`, `isSkeletonSection_injective`,
    `phiSkeleton_surjective_of_section`, `HasSkeletonLiftingProperty`.
  - : `skeletonExtValAut`, `mem_skeletonExtValAut_iff`.
  - Quotient remark (L715–721): `valAutQuotIntMulEquivSkeletonAut`.
  - : `intValAut_isComplement'_skeletonExtValAut`, `hofberger_groups`,
    `hofberger_groups_skeletonAut`, `intended_domain_hofberger_groups_witness`.
  - : `canonicalSkeletonLiftFun`,
    `canonicalSkeletonLiftProduct`, `isSkeletonSection_canonicalSkeletonLiftProduct`,
    `CanonicalSkeletonLifts`, `HasCanonicalSkeletonLiftingProperty`, `canonicalSkeletonSection`,
    `isSkeletonSection_canonicalSkeletonSection`, `canonicalSkeletonLiftFun_lex_pos`,
    `canonicalOrderSkeletonLiftProduct`, `CanonicalOrderSkeletonLifts`,
    `canonicalOrderSkeletonSection`, `oAutOrderSkeletonAutHom_comp_canonicalOrderSkeletonSection`.

## Formalization Notes

None (the general `SkeletonAut` vs. ordered `OrderSkeletonAut` distinction is inherited from
`Papers.arxiv_2302_06290.Skeleton`; see `Papers/arxiv_2302_06290/README.md`,
`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2302_06290

open PaperLib HahnProduct
open scoped PaperLib.OrderAddMonoidIso

section PhiAndInternal

variable {Γ : Type*} [LinearOrder Γ] {A : Γ → Type*} [∀ γ, AddCommGroup (A γ)]

/-- The canonical homomorphism `Φ_S : valAutSubgroup G →* SkeletonAut Γ A` sending a
valuation-preserving automorphism to its induced skeleton automorphism (`eq:phi-skeleton`). -/
@[expose]
noncomputable def phiSkeleton [∀ γ, Nontrivial (A γ)] {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) : valAutSubgroup G →* SkeletonAut Γ A :=
  inducedSkeletonAutHom hG

/-- Definitional characterization of `phiSkeleton`. -/
theorem phiSkeleton_def [∀ γ, Nontrivial (A γ)] {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) : phiSkeleton hG = inducedSkeletonAutHom hG := by rfl

/-- Evaluation of `phiSkeleton hG` on `σ : valAutSubgroup G`. -/
theorem phiSkeleton_apply [∀ γ, Nontrivial (A γ)] {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) (σ : valAutSubgroup G) :
    phiSkeleton hG σ = inducedSkeletonAutHom hG σ := by rfl

@[simp]
theorem phiSkeleton_rank [∀ γ, Nontrivial (A γ)] {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) (σ : valAutSubgroup G) :
    (phiSkeleton hG σ).rank = valAutRankHom hG σ := by rfl

@[simp]
theorem phiSkeleton_comp [∀ γ, Nontrivial (A γ)] {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) (σ : valAutSubgroup G) (γ : Γ) (a : A γ) :
    (phiSkeleton hG σ).comp γ a =
      ((σ.1.toAdd ⟨single γ a, hG.single_mem γ a⟩ : G) : HahnProduct Γ A)
        (valAutRankHom hG σ γ) := by rfl

/-- The normal subgroup `Int vAut G` of internal valuation-preserving automorphisms, defined as
`ker Φ_S` (`def:internal`). -/
noncomputable def intValAut [∀ γ, Nontrivial (A γ)] {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) : Subgroup (valAutSubgroup G) :=
  (phiSkeleton hG).ker

/-- Definitional characterization of `intValAut`. -/
theorem intValAut_def [∀ γ, Nontrivial (A γ)] {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) : intValAut hG = (phiSkeleton hG).ker := by rfl

@[simp, grind =]
theorem mem_intValAut_iff [∀ γ, Nontrivial (A γ)] {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) {σ : valAutSubgroup G} :
    σ ∈ intValAut hG ↔ phiSkeleton hG σ = 1 :=
  Iff.rfl

/-- The subgroup `intValAut hG` is normal in `valAutSubgroup G` (`def:internal`). -/
instance intValAut_normal [∀ γ, Nontrivial (A γ)] {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) : (intValAut hG).Normal :=
  (phiSkeleton hG).normal_ker

private theorem sub_single_val_gt {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    {g : G} {γ : Γ} (hg : (g : HahnProduct Γ A).val = γ) :
    (γ : WithTop Γ) < ((g - ⟨single γ ((g : HahnProduct Γ A) γ),
      hG.single_mem γ ((g : HahnProduct Γ A) γ)⟩ : G) : HahnProduct Γ A).val := by
  rw [AddSubgroup.coe_sub]
  have hle : (γ : WithTop Γ) ≤
      ((g : HahnProduct Γ A) - single γ ((g : HahnProduct Γ A) γ)).val :=
    le_min hg.symm.le (val_single_le γ _) |>.trans (min_val_le_val_sub _ _)
  refine hle.lt_of_ne ?_
  intro heq
  have hne : ((g : HahnProduct Γ A) - single γ ((g : HahnProduct Γ A) γ)) ≠ 0 := by
    intro h0; rw [h0, val_zero] at heq; exact WithTop.top_ne_coe heq.symm
  have hval := apply_valUntop_ne_zero hne
  have huntop : ((g : HahnProduct Γ A) - single γ ((g : HahnProduct Γ A) γ)).valUntop hne = γ :=
    WithTop.coe_inj.mp ((coe_valUntop hne).trans heq.symm)
  rw [huntop, HahnProduct.sub_apply, single_apply_same, sub_self] at hval
  exact hval rfl

/-- Characterization of internal `v`-automorphisms (`rmk:internal-by-valuation`,
Eq. `eq:internal-by-valuation`): `σ ∈ intValAut hG` iff `σ` fixes all valuations and all
leading coefficients. -/
theorem mem_intValAut_iff_val_and_leading [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G) (σ : valAutSubgroup G) :
    σ ∈ intValAut hG ↔
      (∀ g : G, ((σ.1 g : G) : HahnProduct Γ A).val = (g : HahnProduct Γ A).val) ∧
      (∀ (g : G) (hg : (g : HahnProduct Γ A) ≠ 0),
        ((σ.1 g : G) : HahnProduct Γ A) ((g : HahnProduct Γ A).valUntop hg) =
          (g : HahnProduct Γ A) ((g : HahnProduct Γ A).valUntop hg)) := by
  constructor
  · intro hσ
    rw [mem_intValAut_iff] at hσ
    have hrank : valAutRankHom hG σ = OrderIso.refl Γ := by
      calc valAutRankHom hG σ = (phiSkeleton hG σ).rank := (phiSkeleton_rank hG σ).symm
        _ = (1 : SkeletonAut Γ A).rank := congrArg SkeletonIso.rank hσ
        _ = OrderIso.refl Γ := SkeletonAut.one_rank
    have hval : ∀ g : G, ((σ.1 g : G) : HahnProduct Γ A).val = (g : HahnProduct Γ A).val := by
      intro g; have hs := valAutRankHom_spec hG σ g; rw [hrank] at hs; simpa using hs.symm
    refine ⟨hval, fun g hg ↦ ?_⟩
    set γ := (g : HahnProduct Γ A).valUntop hg
    set a := (g : HahnProduct Γ A) γ
    set r : G := g - ⟨single γ a, hG.single_mem γ a⟩
    have hrgt : (γ : WithTop Γ) < (r : HahnProduct Γ A).val :=
      sub_single_val_gt hG (coe_valUntop hg).symm
    have hσrgt : (γ : WithTop Γ) < ((σ.1 r : G) : HahnProduct Γ A).val := by
      rw [hval r]; exact hrgt
    have hr0 : ((σ.1 r : G) : HahnProduct Γ A) γ = 0 := apply_eq_zero_of_lt_val hσrgt
    have hsub : σ.1.toAdd r = σ.1.toAdd g - σ.1.toAdd ⟨single γ a, hG.single_mem γ a⟩ :=
      map_sub σ.1.toAdd g _
    change ((σ.1.toAdd r : G) : HahnProduct Γ A) γ = 0 at hr0
    rw [hsub, AddSubgroup.coe_sub, HahnProduct.sub_apply, sub_eq_zero] at hr0
    have hcomp_eq :
        ((σ.1.toAdd ⟨single γ a, hG.single_mem γ a⟩ : G) : HahnProduct Γ A) γ = a := by
      have h1 : ∀ (τ : SkeletonAut Γ A) (hτ : τ = 1),
          τ.comp γ a =
            fiberCast A (DFunLike.congr_fun (congrArg SkeletonIso.rank hτ) γ).symm a := by
        rintro _ rfl; rfl
      have h2 := h1 (phiSkeleton hG σ) hσ
      rw [phiSkeleton_comp] at h2
      have h3 : ∀ (δ : Γ) (hδ : δ = γ),
          ((σ.1.toAdd ⟨single γ a, hG.single_mem γ a⟩ : G) : HahnProduct Γ A) δ =
            fiberCast A hδ.symm a →
          ((σ.1.toAdd ⟨single γ a, hG.single_mem γ a⟩ : G) : HahnProduct Γ A) γ = a := by
        rintro _ rfl h; simpa using h
      exact h3 (valAutRankHom hG σ γ) (DFunLike.congr_fun hrank γ) h2
    exact hr0.trans hcomp_eq
  · rintro ⟨hval, hlead⟩
    rw [mem_intValAut_iff]
    have hrank : (phiSkeleton hG σ).rank = (1 : SkeletonAut Γ A).rank := by
      rw [phiSkeleton_rank, SkeletonAut.one_rank]
      refine valAutRankHom_eq hG σ fun g ↦ ?_
      simpa using (hval g).symm
    refine SkeletonIso.ext hrank fun γ a ↦ ?_
    rw [phiSkeleton_comp, SkeletonAut.one_comp]
    rcases eq_or_ne a 0 with rfl | ha0
    · have hz : (⟨single γ (0 : A γ), hG.single_mem γ 0⟩ : G) = 0 := by ext δ; simp
      rw [hz, map_zero, ZeroMemClass.coe_zero, HahnProduct.zero_apply]
      exact (map_zero (fiberCast A _)).symm
    · have hlead_sg := hlead ⟨single γ a, hG.single_mem γ a⟩ (single_ne_zero ha0)
      rw [valUntop_single ha0, single_apply_same] at hlead_sg
      have h3 : ∀ (δ : Γ) (hδ : δ = γ),
          ((σ.1.toAdd ⟨single γ a, hG.single_mem γ a⟩ : G) : HahnProduct Γ A) γ = a →
          ((σ.1.toAdd ⟨single γ a, hG.single_mem γ a⟩ : G) : HahnProduct Γ A) δ =
            fiberCast A hδ.symm a := by
        rintro _ rfl h; simpa using h
      have hrank_γ : valAutRankHom hG σ γ = γ :=
        DFunLike.congr_fun
          ((phiSkeleton_rank hG σ).symm.trans (hrank.trans SkeletonAut.one_rank)) γ
      exact h3 (valAutRankHom hG σ γ) hrank_γ hlead_sg

/-- Characterization of `σ ∈ intValAut hG` via preservation of valuations and leading coefficients
at finite valuations `g.val = γ` (`rmk:internal-by-valuation`, Eq. `eq:internal-by-valuation`). -/
theorem mem_intValAut_iff_val_eq_apply [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G) (σ : valAutSubgroup G) :
    σ ∈ intValAut hG ↔
      (∀ g : G, ((σ.1 g : G) : HahnProduct Γ A).val = (g : HahnProduct Γ A).val) ∧
      (∀ (g : G) (γ : Γ), (g : HahnProduct Γ A).val = γ →
        ((σ.1 g : G) : HahnProduct Γ A) γ = (g : HahnProduct Γ A) γ) := by
  rw [mem_intValAut_iff_val_and_leading]
  refine and_congr_right fun _ ↦ ⟨fun h g γ hg ↦ ?_, fun h g hg ↦ ?_⟩
  · have hg0 : (g : HahnProduct Γ A) ≠ 0 := by
      intro h0; rw [h0, val_zero] at hg; exact WithTop.top_ne_coe hg
    have huntop : (g : HahnProduct Γ A).valUntop hg0 = γ :=
      WithTop.coe_inj.mp ((coe_valUntop hg0).trans hg)
    rw [← huntop]
    exact h g hg0
  · exact h g ((g : HahnProduct Γ A).valUntop hg) (coe_valUntop hg).symm

/-- Leading-coefficient equality on elements of finite valuation already characterizes
`intValAut hG`. -/
theorem mem_intValAut_iff_forall_val_eq_apply [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G) (σ : valAutSubgroup G) :
    σ ∈ intValAut hG ↔
      ∀ (g : G) (γ : Γ), (g : HahnProduct Γ A).val = γ →
        ((σ.1 g : G) : HahnProduct Γ A) γ = (g : HahnProduct Γ A) γ := by
  constructor
  · exact fun h ↦ ((mem_intValAut_iff_val_eq_apply hG σ).mp h).2
  · intro hlead
    have hrank_eq : ∀ γ : Γ, valAutRankHom hG σ γ = γ := by
      intro γ
      obtain ⟨a, ha⟩ := exists_ne (0 : A γ)
      let gγ : G := ⟨single γ a, hG.single_mem γ a⟩
      have hgγ_val : (gγ : HahnProduct Γ A).val = γ := val_single ha
      have ha_eq : ((σ.1 gγ : G) : HahnProduct Γ A) γ = a := by
        simpa [gγ] using hlead gγ γ hgγ_val
      have hle : valAutRankHom hG σ γ ≤ γ := by
        rw [← WithTop.coe_le_coe, valAutRankHom_single hG σ ha]
        exact val_le_of_apply_ne_zero (ha_eq.symm ▸ ha)
      refine le_antisymm hle (le_of_not_gt fun hlt ↦ ?_)
      set δ := valAutRankHom hG σ γ
      obtain ⟨b, hb⟩ := exists_ne (0 : A δ)
      let gδ : G := ⟨single δ b, hG.single_mem δ b⟩
      have hval_δ : (gδ : HahnProduct Γ A).val = δ := val_single hb
      have hval_sum : ((gδ + gγ : G) : HahnProduct Γ A).val = δ := by
        rw [AddSubgroup.coe_add, val_add_eq_left, hval_δ]
        rw [hval_δ, hgγ_val, WithTop.coe_lt_coe]; exact hlt
      have h1 : ((σ.1 gδ : G) : HahnProduct Γ A) δ = b := by
        simpa [gδ] using hlead gδ δ hval_δ
      have h2 : ((σ.1 (gδ + gγ) : G) : HahnProduct Γ A) δ = b := by
        simpa [gδ, gγ, single_apply_of_ne hlt.ne] using hlead (gδ + gγ) δ hval_sum
      have hadd : σ.1.toAdd (gδ + gγ) = σ.1.toAdd gδ + σ.1.toAdd gγ := map_add σ.1.toAdd gδ gγ
      change ((σ.1.toAdd (gδ + gγ) : G) : HahnProduct Γ A) δ = b at h2
      rw [hadd, AddSubgroup.coe_add, HahnProduct.add_apply] at h2
      have h0 : ((σ.1 gγ : G) : HahnProduct Γ A) δ = 0 := by
        change ((σ.1.toAdd gδ : G) : HahnProduct Γ A) δ +
          ((σ.1.toAdd gγ : G) : HahnProduct Γ A) δ = b at h2
        change ((σ.1.toAdd gδ : G) : HahnProduct Γ A) δ = b at h1
        rw [h1, add_eq_left] at h2; exact h2
      have hσ_val : ((σ.1 gγ : G) : HahnProduct Γ A).val = (δ : WithTop Γ) :=
        (valAutRankHom_single hG σ ha).symm
      have hσ_ne : ((σ.1 gγ : G) : HahnProduct Γ A) ≠ 0 := by
        intro hz; rw [hz, val_zero] at hσ_val; exact WithTop.top_ne_coe hσ_val
      have hσ_untop : ((σ.1 gγ : G) : HahnProduct Γ A).valUntop hσ_ne = δ :=
        WithTop.coe_inj.mp ((coe_valUntop hσ_ne).trans hσ_val)
      have hne := apply_valUntop_ne_zero hσ_ne
      rw [hσ_untop] at hne; exact hne h0
    have hrank : valAutRankHom hG σ = OrderIso.refl Γ := by ext γ; exact hrank_eq γ
    have hval : ∀ g : G, ((σ.1 g : G) : HahnProduct Γ A).val = (g : HahnProduct Γ A).val := by
      intro g; have hs := valAutRankHom_spec hG σ g; rw [hrank] at hs; simpa using hs.symm
    exact (mem_intValAut_iff_val_eq_apply hG σ).mpr ⟨hval, hlead⟩

/-- A group-homomorphism section `Ψ_S : SkeletonAut Γ A →* valAutSubgroup G` of `Φ_S`
(`def:lifting-property-skeleton`). -/
def IsSkeletonSection [∀ γ, Nontrivial (A γ)] {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) (ΨS : SkeletonAut Γ A →* valAutSubgroup G) : Prop :=
  (phiSkeleton hG).comp ΨS = MonoidHom.id (SkeletonAut Γ A)

/-- Unfolding characterization of `IsSkeletonSection`. -/
theorem isSkeletonSection_iff [∀ γ, Nontrivial (A γ)] {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) (ΨS : SkeletonAut Γ A →* valAutSubgroup G) :
    IsSkeletonSection hG ΨS ↔ (phiSkeleton hG).comp ΨS = MonoidHom.id (SkeletonAut Γ A) :=
  Iff.rfl

@[simp]
theorem isSkeletonSection_apply [∀ γ, Nontrivial (A γ)] {G : AddSubgroup (HahnProduct Γ A)}
    {hG : IsHahnGroup G} {ΨS : SkeletonAut Γ A →* valAutSubgroup G}
    (hΨ : IsSkeletonSection hG ΨS) (τ : SkeletonAut Γ A) :
    phiSkeleton hG (ΨS τ) = τ :=
  DFunLike.congr_fun hΨ τ

/-- Any section of `phiSkeleton hG` is injective (`def:lifting-property-skeleton`). -/
theorem isSkeletonSection_injective [∀ γ, Nontrivial (A γ)] {G : AddSubgroup (HahnProduct Γ A)}
    {hG : IsHahnGroup G} {ΨS : SkeletonAut Γ A →* valAutSubgroup G}
    (hΨ : IsSkeletonSection hG ΨS) : Function.Injective ΨS :=
  Function.LeftInverse.injective (isSkeletonSection_apply hΨ)

/-- When `phiSkeleton hG` admits a section, it is surjective (`rmk` L715–721). -/
theorem phiSkeleton_surjective_of_section [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} {hG : IsHahnGroup G}
    {ΨS : SkeletonAut Γ A →* valAutSubgroup G} (hΨ : IsSkeletonSection hG ΨS) :
    Function.Surjective (phiSkeleton hG) :=
  Function.RightInverse.surjective (isSkeletonSection_apply hΨ)

/-- A Hahn group `G` has the *lifting property with respect to the skeleton* if `phiSkeleton hG`
admits a group-homomorphism section (`def:lifting-property-skeleton`). -/
def HasSkeletonLiftingProperty [∀ γ, Nontrivial (A γ)] {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) : Prop :=
  ∃ ΨS : SkeletonAut Γ A →* valAutSubgroup G, IsSkeletonSection hG ΨS

/-- Unfolding characterization of `HasSkeletonLiftingProperty`. -/
theorem hasSkeletonLiftingProperty_iff [∀ γ, Nontrivial (A γ)] {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) :
    HasSkeletonLiftingProperty hG ↔
      ∃ ΨS : SkeletonAut Γ A →* valAutSubgroup G, IsSkeletonSection hG ΨS :=
  Iff.rfl

/-- The subgroup of `Ψ_S`-external automorphisms `Ψ_S(Aut S(G)) ≤ valAutSubgroup G`
(`def:skeleton-ext`). -/
def skeletonExtValAut {G : AddSubgroup (HahnProduct Γ A)} (_ : IsHahnGroup G)
    (ΨS : SkeletonAut Γ A →* valAutSubgroup G) : Subgroup (valAutSubgroup G) :=
  ΨS.range

/-- Definitional characterization of `skeletonExtValAut`. -/
theorem skeletonExtValAut_def {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    (ΨS : SkeletonAut Γ A →* valAutSubgroup G) : skeletonExtValAut hG ΨS = ΨS.range := by rfl

@[simp, grind =]
theorem mem_skeletonExtValAut_iff {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    (ΨS : SkeletonAut Γ A →* valAutSubgroup G) {σ : valAutSubgroup G} :
    σ ∈ skeletonExtValAut hG ΨS ↔ ∃ τ : SkeletonAut Γ A, ΨS τ = σ :=
  Iff.rfl

end PhiAndInternal

section CanonicalSkeletonLifting

variable {Γ : Type*} [LinearOrder Γ] {A : Γ → Type*} [∀ γ, AddCommGroup (A γ)]

private lemma canonicalSkeletonLiftFun_support_eq (τ : SkeletonAut Γ A) (g : HahnProduct Γ A) :
    { δ : Γ | fiberCast A (τ.rank.apply_symm_apply δ)
      (τ.comp (τ.rank.symm δ) (g (τ.rank.symm δ))) ≠ 0 } = τ.rank '' g.support := by
  ext δ
  simp only [Set.mem_ofPred_eq, ne_eq, AddEquiv.map_eq_zero_iff, Set.mem_image, mem_support]
  constructor
  · intro hne; exact ⟨τ.rank.symm δ, hne, τ.rank.apply_symm_apply δ⟩
  · rintro ⟨γ, hγ, rfl⟩; rwa [τ.rank.symm_apply_apply γ]

/-- Canonical lift of a skeleton automorphism `τ : SkeletonAut Γ A` acting on `HahnProduct Γ A`,
sending `∑ g_γ 1_γ` to `∑ τ_γ(g_γ) 1_{τ_Γ(γ)}` (`def:can-lift-prop-skeleton`). -/
def canonicalSkeletonLiftFun (τ : SkeletonAut Γ A) (g : HahnProduct Γ A) :
    HahnProduct Γ A :=
  mk (fun δ ↦ fiberCast A (τ.rank.apply_symm_apply δ)
      (τ.comp (τ.rank.symm δ) (g (τ.rank.symm δ))))
    (by
      rw [canonicalSkeletonLiftFun_support_eq]
      exact g.isPWO_support.image_of_monotone τ.rank.monotone)

/-- Pointwise evaluation of `canonicalSkeletonLiftFun`. -/
theorem canonicalSkeletonLiftFun_apply (τ : SkeletonAut Γ A) (g : HahnProduct Γ A) (δ : Γ) :
    canonicalSkeletonLiftFun τ g δ =
      fiberCast A (τ.rank.apply_symm_apply δ)
        (τ.comp (τ.rank.symm δ) (g (τ.rank.symm δ))) := by rfl

@[simp]
theorem canonicalSkeletonLiftFun_apply_rank (τ : SkeletonAut Γ A) (g : HahnProduct Γ A)
    (γ : Γ) :
    canonicalSkeletonLiftFun τ g (τ.rank γ) = τ.comp γ (g γ) := by
  rw [canonicalSkeletonLiftFun_apply]
  have helper : ∀ (ε : Γ) (hε : ε = γ) (h2 : τ.rank ε = τ.rank γ),
      fiberCast A h2 (τ.comp ε (g ε)) = τ.comp γ (g γ) := by
    intro ε hε h2; subst hε; rfl
  exact helper (τ.rank.symm (τ.rank γ)) (τ.rank.symm_apply_apply γ)
    (τ.rank.apply_symm_apply (τ.rank γ))

@[simp]
theorem canonicalSkeletonLiftFun_support (τ : SkeletonAut Γ A) (g : HahnProduct Γ A) :
    (canonicalSkeletonLiftFun τ g).support = τ.rank '' g.support := by
  ext δ; rw [mem_support]
  exact Set.ext_iff.mp (canonicalSkeletonLiftFun_support_eq τ g) δ

@[simp]
theorem canonicalSkeletonLiftFun_zero (τ : SkeletonAut Γ A) :
    canonicalSkeletonLiftFun τ (0 : HahnProduct Γ A) = 0 := by
  ext δ; simp [canonicalSkeletonLiftFun_apply]

@[simp]
theorem canonicalSkeletonLiftFun_single (τ : SkeletonAut Γ A) (γ : Γ) (a : A γ) :
    canonicalSkeletonLiftFun τ (single γ a) = single (τ.rank γ) (τ.comp γ a) := by
  ext δ
  rcases eq_or_ne δ (τ.rank γ) with rfl | hne
  · rw [canonicalSkeletonLiftFun_apply_rank, single_apply_same, single_apply_same]
  · rw [canonicalSkeletonLiftFun_apply, single_apply_of_ne hne]
    have hne' : τ.rank.symm δ ≠ γ := fun h ↦ hne (by rw [← h, τ.rank.apply_symm_apply])
    rw [single_apply_of_ne hne', map_zero, map_zero]

@[simp]
theorem canonicalSkeletonLiftFun_add (τ : SkeletonAut Γ A) (g h : HahnProduct Γ A) :
    canonicalSkeletonLiftFun τ (g + h) =
      canonicalSkeletonLiftFun τ g + canonicalSkeletonLiftFun τ h := by
  ext δ; simp [canonicalSkeletonLiftFun_apply]

@[simp]
theorem canonicalSkeletonLiftFun_neg (τ : SkeletonAut Γ A) (g : HahnProduct Γ A) :
    canonicalSkeletonLiftFun τ (-g) = -canonicalSkeletonLiftFun τ g := by
  ext δ; simp [canonicalSkeletonLiftFun_apply]

@[simp]
theorem canonicalSkeletonLiftFun_sub (τ : SkeletonAut Γ A) (g h : HahnProduct Γ A) :
    canonicalSkeletonLiftFun τ (g - h) =
      canonicalSkeletonLiftFun τ g - canonicalSkeletonLiftFun τ h := by
  ext δ; simp [canonicalSkeletonLiftFun_apply]

@[simp]
theorem canonicalSkeletonLiftFun_one (g : HahnProduct Γ A) :
    canonicalSkeletonLiftFun (1 : SkeletonAut Γ A) g = g := by
  ext δ; rw [canonicalSkeletonLiftFun_apply]; rfl

@[simp]
theorem canonicalSkeletonLiftFun_mul (τ₁ τ₂ : SkeletonAut Γ A) (g : HahnProduct Γ A) :
    canonicalSkeletonLiftFun (τ₁ * τ₂) g =
      canonicalSkeletonLiftFun τ₁ (canonicalSkeletonLiftFun τ₂ g) := by
  ext δ
  obtain ⟨γ, rfl⟩ := (τ₁ * τ₂).rank.surjective δ
  rw [canonicalSkeletonLiftFun_apply_rank, SkeletonAut.mul_comp]
  change _ = canonicalSkeletonLiftFun τ₁ (canonicalSkeletonLiftFun τ₂ g) (τ₁.rank (τ₂.rank γ))
  rw [canonicalSkeletonLiftFun_apply_rank, canonicalSkeletonLiftFun_apply_rank]

@[simp]
theorem canonicalSkeletonLiftFun_val (τ : SkeletonAut Γ A) (g : HahnProduct Γ A) :
    (canonicalSkeletonLiftFun τ g).val = WithTop.map τ.rank g.val := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · set γ := g.valUntop hg
    have hγ_mem : γ ∈ g.support := (mem_support g γ).mpr (apply_valUntop_ne_zero hg)
    have hγ_le : ∀ γ' ∈ g.support, γ ≤ γ' :=
      fun γ' hγ' ↦ valUntop_le_of_apply_ne_zero hg ((mem_support g γ').mp hγ')
    have hmem : τ.rank γ ∈ (canonicalSkeletonLiftFun τ g).support := by
      rw [canonicalSkeletonLiftFun_support]; exact ⟨γ, hγ_mem, rfl⟩
    have hle : ∀ δ ∈ (canonicalSkeletonLiftFun τ g).support, τ.rank γ ≤ δ := by
      intro δ hδ
      rw [canonicalSkeletonLiftFun_support] at hδ
      obtain ⟨γ', hγ', rfl⟩ := hδ
      exact τ.rank.monotone (hγ_le γ' hγ')
    rw [val_eq_of_le hmem hle, ← coe_valUntop hg, WithTop.map_coe]

end CanonicalSkeletonLifting

/-- The canonical section `Ψ^c_S : SkeletonAut Γ A →* valAutSubgroup ⊤` for the full Hahn
product (`def:can-lift-prop-skeleton`). -/
def canonicalSkeletonLiftProduct (Γ : Type*) (A : Γ → Type*)
    [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)] :
    SkeletonAut Γ A →* valAutSubgroup (⊤ : AddSubgroup (HahnProduct Γ A)) where
  toFun τ :=
    ⟨Multiplicative.ofAdd
      { toFun := fun g ↦ ⟨canonicalSkeletonLiftFun τ g.1, trivial⟩
        invFun := fun g ↦ ⟨canonicalSkeletonLiftFun τ⁻¹ g.1, trivial⟩
        left_inv := fun g ↦ Subtype.ext <| by
          dsimp only; rw [← canonicalSkeletonLiftFun_mul, inv_mul_cancel]
          exact canonicalSkeletonLiftFun_one g.1
        right_inv := fun g ↦ Subtype.ext <| by
          dsimp only; rw [← canonicalSkeletonLiftFun_mul, mul_inv_cancel]
          exact canonicalSkeletonLiftFun_one g.1
        map_add' := fun g h ↦ Subtype.ext (canonicalSkeletonLiftFun_add τ g.1 h.1) },
     ⟨τ.rank, fun g ↦ (canonicalSkeletonLiftFun_val τ g.1).symm⟩⟩
  map_one' := Subtype.ext <| Multiplicative.toAdd.injective <| AddEquiv.ext fun g ↦
    Subtype.ext (canonicalSkeletonLiftFun_one g.1)
  map_mul' τ₁ τ₂ := Subtype.ext <| Multiplicative.toAdd.injective <| AddEquiv.ext fun g ↦
    Subtype.ext (canonicalSkeletonLiftFun_mul τ₁ τ₂ g.1)

section CanonicalSkeletonSections

variable {Γ : Type*} [LinearOrder Γ] {A : Γ → Type*} [∀ γ, AddCommGroup (A γ)]

@[simp]
theorem canonicalSkeletonLiftProduct_apply_coe (τ : SkeletonAut Γ A)
    (g : (⊤ : AddSubgroup (HahnProduct Γ A))) :
    (((canonicalSkeletonLiftProduct Γ A τ).1 g : (⊤ : AddSubgroup (HahnProduct Γ A))) :
      HahnProduct Γ A) = canonicalSkeletonLiftFun τ g := by rfl

private theorem phiSkeleton_eq_of_coe_eq [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    (σ : valAutSubgroup G) (τ : SkeletonAut Γ A)
    (hσ : ∀ g : G, ((σ.1 g : G) : HahnProduct Γ A) = canonicalSkeletonLiftFun τ g) :
    phiSkeleton hG σ = τ := by
  have hrank : (phiSkeleton hG σ).rank = τ.rank := by
    rw [phiSkeleton_rank]
    refine valAutRankHom_eq hG σ fun g ↦ ?_
    rw [hσ g, canonicalSkeletonLiftFun_val]
  refine SkeletonIso.ext hrank fun γ a ↦ ?_
  rw [phiSkeleton_comp]
  have hrank_γ : valAutRankHom hG σ γ = τ.rank γ :=
    DFunLike.congr_fun ((phiSkeleton_rank hG σ).symm.trans hrank) γ
  have helper : ∀ (δ : Γ) (hδ : δ = τ.rank γ),
      ((σ.1.toAdd ⟨single γ a, hG.single_mem γ a⟩ : G) : HahnProduct Γ A) δ =
        fiberCast A hδ.symm (τ.comp γ a) := by
    intro δ hδ; subst hδ
    have hg := congrArg (fun x : HahnProduct Γ A ↦ x (τ.rank γ))
      (hσ ⟨single γ a, hG.single_mem γ a⟩)
    simpa [canonicalSkeletonLiftFun_apply_rank] using hg
  exact helper (valAutRankHom hG σ γ) hrank_γ

/-- The canonical lift `canonicalSkeletonLiftProduct` is a section of `phiSkeleton` on the full
Hahn product (`def:can-lift-prop-skeleton`). -/
theorem isSkeletonSection_canonicalSkeletonLiftProduct [∀ γ, Nontrivial (A γ)] :
    IsSkeletonSection (isHahnGroup_top (Γ := Γ) (A := A)) (canonicalSkeletonLiftProduct Γ A) :=
  MonoidHom.ext fun τ ↦
    phiSkeleton_eq_of_coe_eq isHahnGroup_top (canonicalSkeletonLiftProduct Γ A τ) τ fun _ ↦ rfl

/-- A skeleton automorphism `τ` *lifts canonically* to `G` if `canonicalSkeletonLiftFun τ` maps
`G` onto itself (`def:can-lift-prop-skeleton`). -/
def CanonicalSkeletonLifts (G : AddSubgroup (HahnProduct Γ A)) (τ : SkeletonAut Γ A) : Prop :=
  ∀ g : HahnProduct Γ A, g ∈ G ↔ canonicalSkeletonLiftFun τ g ∈ G

@[simp, grind =]
theorem canonicalSkeletonLifts_iff (G : AddSubgroup (HahnProduct Γ A))
    (τ : SkeletonAut Γ A) :
    CanonicalSkeletonLifts G τ ↔
      ∀ g : HahnProduct Γ A, g ∈ G ↔ canonicalSkeletonLiftFun τ g ∈ G :=
  Iff.rfl

/-- Characterization of `CanonicalSkeletonLifts` as setwise invariance
`canonicalSkeletonLiftFun τ '' G = G`. -/
theorem canonicalSkeletonLifts_iff_image_eq (G : AddSubgroup (HahnProduct Γ A))
    (τ : SkeletonAut Γ A) :
    CanonicalSkeletonLifts G τ ↔
      canonicalSkeletonLiftFun τ '' (G : Set (HahnProduct Γ A)) = G := by
  constructor
  · intro h; ext x; constructor
    · rintro ⟨g, hg, rfl⟩; exact (h g).mp hg
    · intro hx; refine ⟨canonicalSkeletonLiftFun τ⁻¹ x, ?_, ?_⟩
      · have h' := h (canonicalSkeletonLiftFun τ⁻¹ x)
        rw [← canonicalSkeletonLiftFun_mul, mul_inv_cancel, canonicalSkeletonLiftFun_one] at h'
        exact h'.mpr hx
      · rw [← canonicalSkeletonLiftFun_mul, mul_inv_cancel, canonicalSkeletonLiftFun_one]
  · intro h g; constructor
    · intro hg
      have himg : canonicalSkeletonLiftFun τ g ∈
          canonicalSkeletonLiftFun τ '' (G : Set (HahnProduct Γ A)) := ⟨g, hg, rfl⟩
      rwa [h] at himg
    · intro hlift
      have hmem : canonicalSkeletonLiftFun τ g ∈ (G : Set (HahnProduct Γ A)) := hlift
      rw [← h] at hmem
      obtain ⟨g', hg', heq⟩ := hmem
      have hinj : g' = g := by
        simpa [← canonicalSkeletonLiftFun_mul] using congrArg (canonicalSkeletonLiftFun τ⁻¹) heq
      rwa [← hinj]

/-- If `τ` lifts canonically to `G`, then so does `τ⁻¹`. -/
theorem canonicalSkeletonLifts_inv {G : AddSubgroup (HahnProduct Γ A)} {τ : SkeletonAut Γ A}
    (hτ : CanonicalSkeletonLifts G τ) :
    CanonicalSkeletonLifts G τ⁻¹ := by
  intro g; have h := hτ (canonicalSkeletonLiftFun τ⁻¹ g)
  rw [← canonicalSkeletonLiftFun_mul, mul_inv_cancel, canonicalSkeletonLiftFun_one] at h
  exact h.symm

/-- A subgroup `G ≤ HahnProduct Γ A` has the *canonical lifting property with respect to the
skeleton* if every `τ : SkeletonAut Γ A` lifts canonically to `G`
(`def:can-lift-prop-skeleton`). -/
def HasCanonicalSkeletonLiftingProperty (G : AddSubgroup (HahnProduct Γ A)) : Prop :=
  ∀ τ : SkeletonAut Γ A, CanonicalSkeletonLifts G τ

@[simp, grind =]
theorem hasCanonicalSkeletonLiftingProperty_iff (G : AddSubgroup (HahnProduct Γ A)) :
    HasCanonicalSkeletonLiftingProperty G ↔ ∀ τ : SkeletonAut Γ A, CanonicalSkeletonLifts G τ :=
  Iff.rfl

/-- The full Hahn product `⊤` has the canonical lifting property with respect to the skeleton. -/
theorem hasCanonicalSkeletonLiftingProperty_top :
    HasCanonicalSkeletonLiftingProperty (⊤ : AddSubgroup (HahnProduct Γ A)) :=
  fun _ _ ↦ by simp

/-- Restriction of `canonicalSkeletonLiftFun τ` to `G` when `τ` lifts canonically to `G`
(`def:can-lift-prop-skeleton`). -/
def canonicalSkeletonLift {G : AddSubgroup (HahnProduct Γ A)}
    {τ : SkeletonAut Γ A} (hτ : CanonicalSkeletonLifts G τ) : valAutSubgroup G :=
  ⟨Multiplicative.ofAdd
    { toFun := fun g ↦ ⟨canonicalSkeletonLiftFun τ g.1, (hτ g.1).mp g.2⟩
      invFun := fun g ↦
        ⟨canonicalSkeletonLiftFun τ⁻¹ g.1, (canonicalSkeletonLifts_inv hτ g.1).mp g.2⟩
      left_inv := fun g ↦ Subtype.ext <| by
        dsimp only
        rw [← canonicalSkeletonLiftFun_mul, inv_mul_cancel, canonicalSkeletonLiftFun_one]
      right_inv := fun g ↦ Subtype.ext <| by
        dsimp only
        rw [← canonicalSkeletonLiftFun_mul, mul_inv_cancel, canonicalSkeletonLiftFun_one]
      map_add' := fun g h ↦ Subtype.ext (canonicalSkeletonLiftFun_add τ g.1 h.1) },
   ⟨τ.rank, fun g ↦ (canonicalSkeletonLiftFun_val τ g.1).symm⟩⟩

@[simp]
theorem canonicalSkeletonLift_apply_coe {G : AddSubgroup (HahnProduct Γ A)}
    {τ : SkeletonAut Γ A} (hτ : CanonicalSkeletonLifts G τ) (g : G) :
    (((canonicalSkeletonLift hτ).1 g : G) : HahnProduct Γ A) =
      canonicalSkeletonLiftFun τ g := by rfl

/-- The induced skeleton automorphism of `canonicalSkeletonLift hτ` is `τ`. -/
theorem phiSkeleton_canonicalSkeletonLift [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    {τ : SkeletonAut Γ A} (hτ : CanonicalSkeletonLifts G τ) :
    phiSkeleton hG (canonicalSkeletonLift hτ) = τ :=
  phiSkeleton_eq_of_coe_eq hG (canonicalSkeletonLift hτ) τ fun _ ↦ rfl

/-- The canonical section `SkeletonAut Γ A →* valAutSubgroup G` when `G` has the canonical
lifting property with respect to the skeleton (`def:can-lift-prop-skeleton`). -/
def canonicalSkeletonSection {G : AddSubgroup (HahnProduct Γ A)} (_ : IsHahnGroup G)
    (hc : HasCanonicalSkeletonLiftingProperty G) :
    SkeletonAut Γ A →* valAutSubgroup G where
  toFun τ :=
    ⟨Multiplicative.ofAdd
      { toFun := fun g ↦ ⟨canonicalSkeletonLiftFun τ g.1, (hc τ g.1).mp g.2⟩
        invFun := fun g ↦
          ⟨canonicalSkeletonLiftFun τ⁻¹ g.1, (canonicalSkeletonLifts_inv (hc τ) g.1).mp g.2⟩
        left_inv := fun g ↦ Subtype.ext <| by
          dsimp only
          rw [← canonicalSkeletonLiftFun_mul, inv_mul_cancel, canonicalSkeletonLiftFun_one]
        right_inv := fun g ↦ Subtype.ext <| by
          dsimp only
          rw [← canonicalSkeletonLiftFun_mul, mul_inv_cancel, canonicalSkeletonLiftFun_one]
        map_add' := fun g h ↦ Subtype.ext (canonicalSkeletonLiftFun_add τ g.1 h.1) },
     ⟨τ.rank, fun g ↦ (canonicalSkeletonLiftFun_val τ g.1).symm⟩⟩
  map_one' := Subtype.ext <| Multiplicative.toAdd.injective <| AddEquiv.ext fun g ↦
    Subtype.ext (canonicalSkeletonLiftFun_one g.1)
  map_mul' τ₁ τ₂ := Subtype.ext <| Multiplicative.toAdd.injective <| AddEquiv.ext fun g ↦
    Subtype.ext (canonicalSkeletonLiftFun_mul τ₁ τ₂ g.1)

@[simp]
theorem canonicalSkeletonSection_apply_coe {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) (hc : HasCanonicalSkeletonLiftingProperty G)
    (τ : SkeletonAut Γ A) (g : G) :
    (((canonicalSkeletonSection hG hc τ).1 g : G) : HahnProduct Γ A) =
      canonicalSkeletonLiftFun τ g := by rfl

/-- When `G` has the canonical lifting property with respect to the skeleton,
`canonicalSkeletonSection hG hc` is a section of `phiSkeleton hG`. -/
theorem isSkeletonSection_canonicalSkeletonSection [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    (hc : HasCanonicalSkeletonLiftingProperty G) :
    IsSkeletonSection hG (canonicalSkeletonSection hG hc) :=
  MonoidHom.ext fun τ ↦
    phiSkeleton_eq_of_coe_eq hG (canonicalSkeletonSection hG hc τ) τ fun _ ↦ rfl

/-- Any Hahn group with the canonical skeleton lifting property has the skeleton lifting
property (`def:can-lift-prop-skeleton`). -/
theorem hasSkeletonLiftingProperty_of_hasCanonicalSkeletonLiftingProperty
    [∀ γ, Nontrivial (A γ)] {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    (hc : HasCanonicalSkeletonLiftingProperty G) :
    HasSkeletonLiftingProperty hG :=
  ⟨canonicalSkeletonSection hG hc, isSkeletonSection_canonicalSkeletonSection hG hc⟩

section OrderedCompanion

variable [∀ γ, LinearOrder (A γ)]

/-- An ordered skeleton automorphism `τ` *lifts canonically* to `G` if
`canonicalSkeletonLiftFun τ.toSkeletonIso` maps `G` onto itself. -/
def CanonicalOrderSkeletonLifts (G : AddSubgroup (HahnProduct Γ A))
    (τ : OrderSkeletonAut Γ A) : Prop :=
  ∀ g : HahnProduct Γ A, g ∈ G ↔ canonicalSkeletonLiftFun τ.toSkeletonIso g ∈ G

@[simp, grind =]
theorem canonicalOrderSkeletonLifts_iff (G : AddSubgroup (HahnProduct Γ A))
    (τ : OrderSkeletonAut Γ A) :
    CanonicalOrderSkeletonLifts G τ ↔
      ∀ g : HahnProduct Γ A, g ∈ G ↔ canonicalSkeletonLiftFun τ.toSkeletonIso g ∈ G :=
  Iff.rfl

/-- If `τ : OrderSkeletonAut Γ A` lifts canonically to `G`, then so does `τ⁻¹`. -/
theorem canonicalOrderSkeletonLifts_inv {G : AddSubgroup (HahnProduct Γ A)}
    {τ : OrderSkeletonAut Γ A} (hτ : CanonicalOrderSkeletonLifts G τ) :
    CanonicalOrderSkeletonLifts G τ⁻¹ := by
  intro g
  have hinv : τ.toSkeletonIso * τ⁻¹.toSkeletonIso = 1 := by
    simp only [← OrderSkeletonAut.toSkeletonAutHom_apply, ← map_mul, mul_inv_cancel, map_one]
  have h := hτ (canonicalSkeletonLiftFun τ⁻¹.toSkeletonIso g)
  rw [← canonicalSkeletonLiftFun_mul, hinv, canonicalSkeletonLiftFun_one] at h
  exact h.symm

/-- Canonical lifts of ordered skeleton automorphisms preserve lexicographic positivity. -/
theorem canonicalSkeletonLiftFun_lex_pos (τ : OrderSkeletonAut Γ A)
    {g : HahnProduct Γ A} (hg : (0 : Lex (HahnProduct Γ A)) < toLex g) :
    (0 : Lex (HahnProduct Γ A)) < toLex (canonicalSkeletonLiftFun τ.toSkeletonIso g) := by
  obtain ⟨hg0, hpos⟩ := (pos_iff_exists_valUntop_pos (toLex g)).mp hg
  rw [ofLex_toLex] at hg0
  change 0 < g (g.valUntop hg0) at hpos
  let γ := g.valUntop hg0
  let g' := canonicalSkeletonLiftFun τ.toSkeletonIso g
  have hval : g'.val = (τ.rank γ : WithTop Γ) := by
    change (canonicalSkeletonLiftFun τ.toSkeletonIso g).val = _
    rw [canonicalSkeletonLiftFun_val, ← coe_valUntop hg0, WithTop.map_coe]
    rfl
  have hg'0 : g' ≠ 0 := by
    intro h0; rw [h0, val_zero] at hval; exact WithTop.top_ne_coe hval
  have huntop : g'.valUntop hg'0 = τ.rank γ :=
    WithTop.coe_inj.mp ((coe_valUntop hg'0).trans hval)
  refine (pos_iff_apply_valUntop_pos (x := toLex g') hg'0).mpr ?_
  change 0 < g' (g'.valUntop hg'0)
  rw [huntop]
  change 0 < canonicalSkeletonLiftFun τ.toSkeletonIso g (τ.toSkeletonIso.rank γ)
  rw [canonicalSkeletonLiftFun_apply_rank, OrderSkeletonIso.toSkeletonIso_comp]
  change 0 < τ.comp γ (g γ)
  rw [← map_zero (τ.comp γ)]
  exact (map_lt_map_iff (τ.comp γ)).mpr hpos

end OrderedCompanion
end CanonicalSkeletonSections

section QuotientAndSemidirectProduct

variable {Γ : Type*} [LinearOrder Γ] {A : Γ → Type*} [∀ γ, AddCommGroup (A γ)]
variable [∀ γ, Nontrivial (A γ)]

/-- Quotient isomorphism `valAutSubgroup G ⧸ intValAut hG ≃* SkeletonAut Γ A` when `G` admits a
skeleton section (`rmk` L715–721). -/
noncomputable def valAutQuotIntMulEquivSkeletonAut {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) {ΨS : SkeletonAut Γ A →* valAutSubgroup G}
    (hΨ : IsSkeletonSection hG ΨS) : (valAutSubgroup G ⧸ intValAut hG) ≃* SkeletonAut Γ A :=
  QuotientGroup.quotientKerEquivOfSurjective (phiSkeleton hG)
    (phiSkeleton_surjective_of_section hΨ)

@[simp]
theorem valAutQuotIntMulEquivSkeletonAut_mk {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) {ΨS : SkeletonAut Γ A →* valAutSubgroup G}
    (hΨ : IsSkeletonSection hG ΨS) (σ : valAutSubgroup G) :
    valAutQuotIntMulEquivSkeletonAut hG hΨ (QuotientGroup.mk σ) = phiSkeleton hG σ := by rfl

@[simp]
theorem valAutQuotIntMulEquivSkeletonAut_symm_apply {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) {ΨS : SkeletonAut Γ A →* valAutSubgroup G}
    (hΨ : IsSkeletonSection hG ΨS) (τ : SkeletonAut Γ A) :
    (valAutQuotIntMulEquivSkeletonAut hG hΨ).symm τ = QuotientGroup.mk (ΨS τ) := by
  rw [MulEquiv.symm_apply_eq, valAutQuotIntMulEquivSkeletonAut_mk, isSkeletonSection_apply hΨ]

/-- `intValAut hG` and `skeletonExtValAut hG ΨS` are complementary subgroups of
`valAutSubgroup G`. -/
theorem intValAut_isComplement'_skeletonExtValAut {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) {ΨS : SkeletonAut Γ A →* valAutSubgroup G}
    (hΨ : IsSkeletonSection hG ΨS) :
    (intValAut hG).IsComplement' (skeletonExtValAut hG ΨS) := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_existsUnique]
  intro σ
  refine ⟨(⟨σ * (ΨS (phiSkeleton hG σ))⁻¹, ?_⟩, ⟨ΨS (phiSkeleton hG σ), ?_⟩), ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_intValAut_iff, map_mul, map_inv,
      isSkeletonSection_apply hΨ, mul_inv_cancel]
  · exact ⟨phiSkeleton hG σ, rfl⟩
  · simp
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hxy
    obtain ⟨τ, rfl⟩ := (mem_skeletonExtValAut_iff hG ΨS).mp hy
    have hτ : τ = phiSkeleton hG σ := by
      have h := congrArg (phiSkeleton hG) hxy
      rw [map_mul, (mem_intValAut_iff hG).mp hx, one_mul, isSkeletonSection_apply hΨ] at h
      exact h
    subst hτ
    have hx' : x = σ * (ΨS (phiSkeleton hG σ))⁻¹ := eq_mul_inv_of_mul_eq hxy
    ext <;> simp [hx']

/-- Semidirect product decomposition `vAut G ≃ Int vAut G ⋊ Ext Aut G` (`thm:hofberger-groups`).
-/
noncomputable def hofberger_groups {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    {ΨS : SkeletonAut Γ A →* valAutSubgroup G} (hΨ : IsSkeletonSection hG ΨS) :
    ((intValAut hG) ⋊[(intValAut hG).normalizerMonoidHom.comp
      (Subgroup.inclusion ((intValAut hG).normalizer_eq_top ▸ le_top))]
      (skeletonExtValAut hG ΨS)) ≃* valAutSubgroup G :=
  SemidirectProduct.mulEquivSubgroup (intValAut_isComplement'_skeletonExtValAut hG hΨ)

@[simp]
theorem hofberger_groups_apply {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    {ΨS : SkeletonAut Γ A →* valAutSubgroup G} (hΨ : IsSkeletonSection hG ΨS)
    (x : (intValAut hG) ⋊[(intValAut hG).normalizerMonoidHom.comp
      (Subgroup.inclusion ((intValAut hG).normalizer_eq_top ▸ le_top))]
      (skeletonExtValAut hG ΨS)) :
    hofberger_groups hG hΨ x = x.left.1 * x.right.1 := by rfl

/-- Evaluation of `hofberger_groups hG hΨ` on an ordered pair `⟨σ, κ⟩`. -/
theorem hofberger_groups_mk {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    {ΨS : SkeletonAut Γ A →* valAutSubgroup G} (hΨ : IsSkeletonSection hG ΨS)
    (σ : intValAut hG) (κ : skeletonExtValAut hG ΨS) :
    hofberger_groups hG hΨ ⟨σ, κ⟩ = σ.1 * κ.1 := by rfl

/-- Conjugation action of `SkeletonAut Γ A` on `intValAut hG` induced by a homomorphism
`ΨS : SkeletonAut Γ A →* valAutSubgroup G`. -/
noncomputable def skeletonConjAction {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    (ΨS : SkeletonAut Γ A →* valAutSubgroup G) : SkeletonAut Γ A →* MulAut (intValAut hG) :=
  ((intValAut hG).normalizerMonoidHom.comp
    (Subgroup.inclusion ((intValAut hG).normalizer_eq_top ▸ le_top))).comp
    ΨS.rangeRestrict

@[simp]
theorem skeletonConjAction_apply_coe {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    (ΨS : SkeletonAut Γ A →* valAutSubgroup G) (τ : SkeletonAut Γ A) (σ : intValAut hG) :
    ((skeletonConjAction hG ΨS τ σ : intValAut hG) : valAutSubgroup G) =
      ΨS τ * σ.1 * (ΨS τ)⁻¹ := by rfl

/-- Semidirect product decomposition `vAut G ≃ Int vAut G ⋊ Aut S(G)` via a skeleton section
`ΨS` (`thm:hofberger-groups`). -/
noncomputable def hofberger_groups_skeletonAut {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) {ΨS : SkeletonAut Γ A →* valAutSubgroup G}
    (hΨ : IsSkeletonSection hG ΨS) :
    ((intValAut hG) ⋊[skeletonConjAction hG ΨS] SkeletonAut Γ A) ≃* valAutSubgroup G :=
  (SemidirectProduct.congr (MulEquiv.refl (intValAut hG))
    (MonoidHom.ofInjective (isSkeletonSection_injective hΨ)) (fun _ ↦ rfl)).trans
    (hofberger_groups hG hΨ)

@[simp]
theorem hofberger_groups_skeletonAut_apply {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) {ΨS : SkeletonAut Γ A →* valAutSubgroup G}
    (hΨ : IsSkeletonSection hG ΨS)
    (x : (intValAut hG) ⋊[skeletonConjAction hG ΨS] SkeletonAut Γ A) :
    hofberger_groups_skeletonAut hG hΨ x = x.left.1 * ΨS x.right := by rfl

/-- Evaluation of `hofberger_groups_skeletonAut hG hΨ` on an ordered pair `⟨σ, τ⟩`. -/
theorem hofberger_groups_skeletonAut_mk {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    {ΨS : SkeletonAut Γ A →* valAutSubgroup G} (hΨ : IsSkeletonSection hG ΨS)
    (σ : intValAut hG) (τ : SkeletonAut Γ A) :
    hofberger_groups_skeletonAut hG hΨ ⟨σ, τ⟩ = σ.1 * ΨS τ := by rfl

/-- Joint intended-domain non-vacuity witness for `hofberger_groups` and
`hofberger_groups_skeletonAut` on `∐ ℤ, ℚ` with the canonical skeleton section. -/
theorem intended_domain_hofberger_groups_witness :
    let G := hahnSumSubgroup ℤ (fun _ : ℤ ↦ ℚ)
    let ΨS := canonicalSkeletonSection isHahnGroup_hahnSumSubgroup
      ((hasCanonicalSkeletonLiftingProperty_iff G).mpr fun τ ↦
        (canonicalSkeletonLifts_iff G τ).mpr fun g ↦
          (mem_hahnSumSubgroup_iff.trans
            ((congrArg Set.Finite (canonicalSkeletonLiftFun_support τ g)).to_iff.trans
              (Set.finite_image_iff τ.rank.injective.injOn))).symm)
    IsHahnGroup G ∧
      IsSkeletonSection isHahnGroup_hahnSumSubgroup ΨS ∧
      Nontrivial (intValAut (isHahnGroup_hahnSumSubgroup (Γ := ℤ) (A := fun _ ↦ ℚ))) ∧
      Nontrivial (SkeletonAut ℤ (fun _ : ℤ ↦ ℚ)) ∧
      Nonempty (((intValAut (isHahnGroup_hahnSumSubgroup (Γ := ℤ) (A := fun _ ↦ ℚ))) ⋊[
        skeletonConjAction isHahnGroup_hahnSumSubgroup ΨS] SkeletonAut ℤ (fun _ ↦ ℚ)) ≃*
        valAutSubgroup G) := by
  intro G ΨS
  have hΨ : IsSkeletonSection isHahnGroup_hahnSumSubgroup ΨS :=
    isSkeletonSection_canonicalSkeletonSection isHahnGroup_hahnSumSubgroup _
  have h01 : (0 : ℤ) ≠ 1 := by decide
  let φ : G ≃+ G :=
    { toFun := fun g ↦
        g + ⟨single 1 ((g : HahnProduct ℤ (fun _ ↦ ℚ)) 0), single_mem_hahnSumSubgroup 1 _⟩
      invFun := fun g ↦
        g - ⟨single 1 ((g : HahnProduct ℤ (fun _ ↦ ℚ)) 0), single_mem_hahnSumSubgroup 1 _⟩
      left_inv := fun g ↦ Subtype.ext <| ext fun n ↦ by
        simp [single_apply_of_ne h01]
      right_inv := fun g ↦ Subtype.ext <| ext fun n ↦ by
        simp [single_apply_of_ne h01]
      map_add' := fun g h ↦ Subtype.ext <| ext fun n ↦ by
        simp only [AddSubgroup.coe_add, HahnProduct.add_apply, single_add]
        ring }
  let σ0 : Multiplicative (AddAut G) := Multiplicative.ofAdd φ
  have hσ0 : σ0 ∈ valAutSubgroup G := by
    refine ⟨OrderIso.refl ℤ, fun g ↦ ?_⟩
    simp only [OrderIso.coe_refl, WithTop.map_id, id_eq]
    change (g : HahnProduct ℤ (fun _ ↦ ℚ)).val =
      ((g : HahnProduct ℤ (fun _ ↦ ℚ)) +
        single (Γ := ℤ) (A := fun _ ↦ ℚ) 1 ((g : HahnProduct ℤ (fun _ ↦ ℚ)) 0)).val
    rcases eq_or_ne ((g : HahnProduct ℤ (fun _ ↦ ℚ)) 0) 0 with h0 | h0
    · simp [h0]
    · have hlt : (g : HahnProduct ℤ (fun _ ↦ ℚ)).val <
          (single (Γ := ℤ) (A := fun _ ↦ ℚ) 1
            ((g : HahnProduct ℤ (fun _ ↦ ℚ)) 0)).val := by
        calc (g : HahnProduct ℤ (fun _ ↦ ℚ)).val
            ≤ (0 : WithTop ℤ) := val_le_of_apply_ne_zero h0
          _ < (1 : WithTop ℤ) := WithTop.coe_lt_coe.mpr (by omega)
          _ ≤ (single (Γ := ℤ) (A := fun _ ↦ ℚ) 1
                ((g : HahnProduct ℤ (fun _ ↦ ℚ)) 0)).val :=
            val_single_le 1 _
      exact (val_add_eq_left hlt).symm
  let σ : valAutSubgroup G := ⟨σ0, hσ0⟩
  have hσ_int : σ ∈ intValAut (isHahnGroup_hahnSumSubgroup (Γ := ℤ) (A := fun _ ↦ ℚ)) := by
    rw [mem_intValAut_iff_forall_val_eq_apply]
    intro g γ hg
    change (g : HahnProduct ℤ (fun _ ↦ ℚ)) γ +
      single (Γ := ℤ) (A := fun _ ↦ ℚ) 1 ((g : HahnProduct ℤ (fun _ ↦ ℚ)) 0) γ =
      (g : HahnProduct ℤ (fun _ ↦ ℚ)) γ
    rcases eq_or_ne γ 1 with rfl | hγ
    · have hlt : ((0 : ℤ) : WithTop ℤ) < (g : HahnProduct ℤ (fun _ ↦ ℚ)).val := by
        rw [hg, WithTop.coe_lt_coe]; omega
      simp [apply_eq_zero_of_lt_val hlt]
    · rw [single_apply_of_ne hγ, add_zero]
  have hσ_ne :
      (⟨σ, hσ_int⟩ : intValAut (isHahnGroup_hahnSumSubgroup (Γ := ℤ) (A := fun _ ↦ ℚ))) ≠ 1 := by
    intro h
    let g0 : G := ⟨single 0 (1 : ℚ), single_mem_hahnSumSubgroup 0 1⟩
    have hval := congrArg (fun x : intValAut
        (isHahnGroup_hahnSumSubgroup (Γ := ℤ) (A := fun _ ↦ ℚ)) ↦
      ((x.1.1 g0 : G) : HahnProduct ℤ (fun _ ↦ ℚ)) 1) h
    have h10 : (1 : ℤ) ≠ 0 := by decide
    simp [σ, σ0, φ, g0, single_apply_of_ne h10] at hval
  let τ : SkeletonAut ℤ (fun _ : ℤ ↦ ℚ) :=
    { rank := shiftOneOrderIso, comp := fun _ ↦ AddEquiv.refl ℚ }
  have hτ_ne : τ ≠ 1 := by
    intro h
    have hr := congrArg (fun x : SkeletonAut ℤ (fun _ : ℤ ↦ ℚ) ↦ x.rank 0) h
    simp [τ] at hr
  exact ⟨isHahnGroup_hahnSumSubgroup, hΨ, ⟨⟨⟨σ, hσ_int⟩, 1, hσ_ne⟩⟩, ⟨⟨τ, 1, hτ_ne⟩⟩,
    ⟨hofberger_groups_skeletonAut isHahnGroup_hahnSumSubgroup hΨ⟩⟩

end QuotientAndSemidirectProduct

/-- Canonical section `OrderSkeletonAut Γ A →* oAutSubgroup ⊤` on the full ordered Hahn product.
-/
def canonicalOrderSkeletonLiftProduct (Γ : Type*) (A : Γ → Type*)
    [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)]
    [∀ γ, LinearOrder (A γ)] [∀ γ, IsOrderedAddMonoid (A γ)] :
    OrderSkeletonAut Γ A →* oAutSubgroup (⊤ : AddSubgroup (HahnProduct Γ A)) where
  toFun τ :=
    ⟨(canonicalSkeletonLiftProduct Γ A τ.toSkeletonIso).1,
      mem_oAutSubgroup_iff_pos.mpr fun g hg ↦ canonicalSkeletonLiftFun_lex_pos τ hg⟩
  map_one' := Subtype.ext <| by
    dsimp only; simp only [← OrderSkeletonAut.toSkeletonAutHom_apply, map_one]; rfl
  map_mul' τ₁ τ₂ := Subtype.ext <| by
    dsimp only; rw [Subgroup.coe_mul]; dsimp only
    simp only [← OrderSkeletonAut.toSkeletonAutHom_apply, map_mul]; rfl

section OrderedCanonicalSections

variable {Γ : Type*} [LinearOrder Γ] {A : Γ → Type*} [∀ γ, AddCommGroup (A γ)]
variable [∀ γ, LinearOrder (A γ)] [∀ γ, IsOrderedAddMonoid (A γ)]

@[simp]
theorem canonicalOrderSkeletonLiftProduct_apply_coe (τ : OrderSkeletonAut Γ A)
    (g : (⊤ : AddSubgroup (HahnProduct Γ A))) :
    (((canonicalOrderSkeletonLiftProduct Γ A τ).1 g :
        (⊤ : AddSubgroup (HahnProduct Γ A))) : HahnProduct Γ A) =
      canonicalSkeletonLiftFun τ.toSkeletonIso g := by rfl

/-- Restriction of `canonicalSkeletonLiftFun τ.toSkeletonIso` to `G` when an ordered skeleton
automorphism `τ` lifts canonically to `G`. -/
def canonicalOrderSkeletonLift {G : AddSubgroup (HahnProduct Γ A)}
    {τ : OrderSkeletonAut Γ A} (hτ : CanonicalOrderSkeletonLifts G τ) : oAutSubgroup G :=
  ⟨Multiplicative.ofAdd
    { toFun := fun g ↦ ⟨canonicalSkeletonLiftFun τ.toSkeletonIso g.1, (hτ g.1).mp g.2⟩
      invFun := fun g ↦
        ⟨canonicalSkeletonLiftFun τ⁻¹.toSkeletonIso g.1,
          (canonicalOrderSkeletonLifts_inv hτ g.1).mp g.2⟩
      left_inv := fun g ↦ Subtype.ext <| by
        dsimp only
        have hinv : τ⁻¹.toSkeletonIso = τ.toSkeletonIso⁻¹ := by
          simp only [← OrderSkeletonAut.toSkeletonAutHom_apply, map_inv]
        rw [hinv, ← canonicalSkeletonLiftFun_mul, inv_mul_cancel, canonicalSkeletonLiftFun_one]
      right_inv := fun g ↦ Subtype.ext <| by
        dsimp only
        have hinv : τ⁻¹.toSkeletonIso = τ.toSkeletonIso⁻¹ := by
          simp only [← OrderSkeletonAut.toSkeletonAutHom_apply, map_inv]
        rw [hinv, ← canonicalSkeletonLiftFun_mul, mul_inv_cancel, canonicalSkeletonLiftFun_one]
      map_add' := fun g h ↦
        Subtype.ext (canonicalSkeletonLiftFun_add τ.toSkeletonIso g.1 h.1) },
   mem_oAutSubgroup_iff_pos.mpr fun g hg ↦ canonicalSkeletonLiftFun_lex_pos τ hg⟩

@[simp]
theorem canonicalOrderSkeletonLift_apply_coe {G : AddSubgroup (HahnProduct Γ A)}
    {τ : OrderSkeletonAut Γ A} (hτ : CanonicalOrderSkeletonLifts G τ) (g : G) :
    (((canonicalOrderSkeletonLift hτ).1 g : G) : HahnProduct Γ A) =
      canonicalSkeletonLiftFun τ.toSkeletonIso g := by rfl

/-- Under Archimedean nontrivial components, `oAutOrderSkeletonAutHom hG` maps
`canonicalOrderSkeletonLift hτ` back to `τ`. -/
theorem oAutOrderSkeletonAutHom_canonicalOrderSkeletonLift
    [∀ γ, Archimedean (A γ)] [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    {τ : OrderSkeletonAut Γ A} (hτ : CanonicalOrderSkeletonLifts G τ) :
    oAutOrderSkeletonAutHom hG (canonicalOrderSkeletonLift hτ) = τ := by
  refine OrderSkeletonAut.toSkeletonAutHom_injective ?_
  let σ : valAutSubgroup G :=
    ⟨(canonicalOrderSkeletonLift hτ).1,
      oAutSubgroup_le_valAutSubgroup hG (canonicalOrderSkeletonLift hτ).2⟩
  exact phiSkeleton_eq_of_coe_eq hG σ τ.toSkeletonIso fun _ ↦ rfl

/-- Canonical section `OrderSkeletonAut Γ A →* oAutSubgroup G` when every ordered skeleton
automorphism lifts canonically to `G`. -/
def canonicalOrderSkeletonSection {G : AddSubgroup (HahnProduct Γ A)}
    (hc : ∀ τ : OrderSkeletonAut Γ A, CanonicalOrderSkeletonLifts G τ) :
    OrderSkeletonAut Γ A →* oAutSubgroup G where
  toFun τ :=
    ⟨Multiplicative.ofAdd
      { toFun := fun g ↦ ⟨canonicalSkeletonLiftFun τ.toSkeletonIso g.1, (hc τ g.1).mp g.2⟩
        invFun := fun g ↦
          ⟨canonicalSkeletonLiftFun τ⁻¹.toSkeletonIso g.1,
            (canonicalOrderSkeletonLifts_inv (hc τ) g.1).mp g.2⟩
        left_inv := fun g ↦ Subtype.ext <| by
          dsimp only
          have hinv : τ⁻¹.toSkeletonIso = τ.toSkeletonIso⁻¹ := by
            simp only [← OrderSkeletonAut.toSkeletonAutHom_apply, map_inv]
          rw [hinv, ← canonicalSkeletonLiftFun_mul, inv_mul_cancel, canonicalSkeletonLiftFun_one]
        right_inv := fun g ↦ Subtype.ext <| by
          dsimp only
          have hinv : τ⁻¹.toSkeletonIso = τ.toSkeletonIso⁻¹ := by
            simp only [← OrderSkeletonAut.toSkeletonAutHom_apply, map_inv]
          rw [hinv, ← canonicalSkeletonLiftFun_mul, mul_inv_cancel, canonicalSkeletonLiftFun_one]
        map_add' := fun g h ↦
          Subtype.ext (canonicalSkeletonLiftFun_add τ.toSkeletonIso g.1 h.1) },
     mem_oAutSubgroup_iff_pos.mpr fun g hg ↦ canonicalSkeletonLiftFun_lex_pos τ hg⟩
  map_one' := Subtype.ext <| Multiplicative.toAdd.injective <| AddEquiv.ext fun g ↦
    Subtype.ext <| by
      change canonicalSkeletonLiftFun (1 : OrderSkeletonAut Γ A).toSkeletonIso g.1 = g.1
      simp only [← OrderSkeletonAut.toSkeletonAutHom_apply, map_one, canonicalSkeletonLiftFun_one]
  map_mul' τ₁ τ₂ := Subtype.ext <| Multiplicative.toAdd.injective <| AddEquiv.ext fun g ↦
    Subtype.ext <| by
      change canonicalSkeletonLiftFun (τ₁ * τ₂).toSkeletonIso g.1 =
        canonicalSkeletonLiftFun τ₁.toSkeletonIso (canonicalSkeletonLiftFun τ₂.toSkeletonIso g.1)
      simp only [← OrderSkeletonAut.toSkeletonAutHom_apply, map_mul, canonicalSkeletonLiftFun_mul]

@[simp]
theorem canonicalOrderSkeletonSection_apply_coe {G : AddSubgroup (HahnProduct Γ A)}
    (hc : ∀ τ : OrderSkeletonAut Γ A, CanonicalOrderSkeletonLifts G τ)
    (τ : OrderSkeletonAut Γ A) (g : G) :
    (((canonicalOrderSkeletonSection hc τ).1 g : G) : HahnProduct Γ A) =
      canonicalSkeletonLiftFun τ.toSkeletonIso g := by rfl

/-- Under Archimedean nontrivial components, `canonicalOrderSkeletonSection hc` is a right
inverse to `oAutOrderSkeletonAutHom hG`. -/
theorem oAutOrderSkeletonAutHom_comp_canonicalOrderSkeletonSection
    [∀ γ, Archimedean (A γ)] [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    (hc : ∀ τ : OrderSkeletonAut Γ A, CanonicalOrderSkeletonLifts G τ) :
    (oAutOrderSkeletonAutHom hG).comp (canonicalOrderSkeletonSection hc) =
      MonoidHom.id (OrderSkeletonAut Γ A) := by
  refine MonoidHom.ext fun τ ↦ OrderSkeletonAut.toSkeletonAutHom_injective ?_
  let σ : valAutSubgroup G :=
    ⟨(canonicalOrderSkeletonSection hc τ).1,
      oAutSubgroup_le_valAutSubgroup hG (canonicalOrderSkeletonSection hc τ).2⟩
  exact phiSkeleton_eq_of_coe_eq hG σ τ.toSkeletonIso fun _ ↦ rfl

/-- Under Archimedean nontrivial components, `canonicalOrderSkeletonLiftProduct` is a right
inverse to `oAutOrderSkeletonAutHom isHahnGroup_top`. -/
theorem oAutOrderSkeletonAutHom_comp_canonicalOrderSkeletonLiftProduct
    [∀ γ, Archimedean (A γ)] [∀ γ, Nontrivial (A γ)] :
    (oAutOrderSkeletonAutHom (isHahnGroup_top (Γ := Γ) (A := A))).comp
        (canonicalOrderSkeletonLiftProduct Γ A) =
      MonoidHom.id (OrderSkeletonAut Γ A) := by
  refine MonoidHom.ext fun τ ↦ OrderSkeletonAut.toSkeletonAutHom_injective ?_
  let σ : valAutSubgroup (⊤ : AddSubgroup (HahnProduct Γ A)) :=
    ⟨(canonicalOrderSkeletonLiftProduct Γ A τ).1,
      oAutSubgroup_le_valAutSubgroup isHahnGroup_top (canonicalOrderSkeletonLiftProduct Γ A τ).2⟩
  exact phiSkeleton_eq_of_coe_eq isHahnGroup_top σ τ.toSkeletonIso fun _ ↦ rfl

end OrderedCanonicalSections
end Papers.arxiv_2302_06290
