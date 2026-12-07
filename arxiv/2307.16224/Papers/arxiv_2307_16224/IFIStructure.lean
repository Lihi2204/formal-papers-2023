module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey R. Chekhlov, Peter V. Danchev, "On
   Abelian Groups Having Isomorphic Proper Strongly Invariant Subgroups", arXiv:2307.16224v1,
   https://arxiv.org/abs/2307.16224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Papers.arxiv_2307_16224.SplittingISI

/-!
# IFI-Groups, IC-Groups, Full Transitivity, and Bounded-Exponent Structure

This module formalizes the foundational IFI/IC/strongly-IFI definitions, heredity lemmas, and
$p^2$-bounded classification machinery from Sections 1 and 2 of Chekhlov and Danchev
(`arXiv:2307.16224v1`):

- Section 1 counterexample (`exists_isIC_and_not_isStronglyIC`) and strongly-ISI dichotomy
  (`IsStronglyISI.isAddPGroup_or_isHomogeneous`).
- Rank over $\mathbb{F}_p$ (`pGroupRank`, `pGroupRank_directSum`) and full transitivity
  (`IsFullyTransitive`).
- Torsion-free IFI = strongly IFI (`isIFI_iff_isStronglyIFI_of_isAddTorsionFree`), heredity to
  fully invariant subgroups (`IsIFI.of_isFullyInvariant`, `IsStronglyIFI.of_isFullyInvariant`),
  divisible-or-reduced dichotomy (`isDivisible_or_isReduced_of_isIFI`), and idempotent type
  (`isIdempotentType_of_isIFI_of_isAddTorsionFree`).
- Bounded-exponent $p$-group IC/IFI criteria (`isIC_of_prime_nsmul_eq_zero`,
  `isIC_of_prime_sq_nsmul_eq_zero_of_rank_eq`, `isIFI_of_prime_sq_nsmul_eq_zero_of_rank_eq`).

## Source correspondence

- `main.tex` (`arXiv:2307.16224v1`):
  - Section 1 (`main.tex:237, 253`): `exists_isIC_and_not_isStronglyIC`,
    `IsStronglyISI.isAddPGroup_or_isHomogeneous`
  - Section 2, Proposition 2.2 (`main.tex:285-286`): `isIFI_iff_isStronglyIFI_of_isAddTorsionFree`
  - Section 2, Lemma 2.3 (`main.tex:288-292`): `IsIFI.of_isFullyInvariant`,
    `IsStronglyIFI.of_isFullyInvariant`
  - Section 2, Proposition 2.4 (`main.tex:294-295`): `isDivisible_or_isReduced_of_isIFI`
  - Section 2, Theorem 2.5 (`main.tex:297-313`, bounded-$p^2$ IC/IFI sufficiency and idempotent
    type): `isIdempotentType_of_isIFI_of_isAddTorsionFree`,
    `isIC_of_prime_sq_nsmul_eq_zero_of_rank_eq`, `isIFI_of_prime_sq_nsmul_eq_zero_of_rank_eq`

## Formalization Notes

None.
-/

open scoped DirectSum Cardinal

public section

namespace Papers.arxiv_2307_16224

open PaperLib

section IntroductoryAndDefinitions

private lemma exists_mem_ne_zero_of_ne_bot {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    (h : H ≠ ⊥) : ∃ x ∈ H, x ≠ 0 := by
  by_contra hno; push Not at hno; exact h (eq_bot_iff.mpr fun x hx ↦ hno x hx)

private lemma nontrivial_of_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (hG : Nontrivial G) : Nontrivial H :=
  let ⟨x, y, hxy⟩ := hG; ⟨⟨e x, e y, e.injective.ne hxy⟩⟩

/-- Section 1 (after Definition 4): There exists an IC-group (in fact a $2$-group, witnessed by
$\mathbb{Z}/4\mathbb{Z}$) which is not a strongly IC-group. -/
theorem exists_isIC_and_not_isStronglyIC :
    ∃ (G : Type) (_ : AddCommGroup G), IsAddPGroup 2 G ∧ IsIC G ∧ ¬ IsStronglyIC G := by
  refine ⟨ZMod 4, inferInstance, fun x ↦ ⟨2, by decide +revert⟩, ?_, ?_⟩
  · refine ⟨⟨0, 1, by decide⟩, fun F₁ F₂ _ h1b h1t _ h2b h2t ↦ ?_⟩
    have huniq : ∀ F : AddSubgroup (ZMod 4),
        F ≠ ⊥ → F ≠ ⊤ → F = AddCommGroup.pSocle (ZMod 4) 2 := by
      intro F hFb hFt
      have h1 : (1 : ZMod 4) ∉ F :=
        fun hmem ↦ hFt <| eq_top_iff.mpr fun x _ ↦ by simpa using F.nsmul_mem hmem x.val
      have h3 : (3 : ZMod 4) ∉ F := fun hmem ↦
        h1 <| by simpa [show -(3 : ZMod 4) = 1 by decide] using F.neg_mem hmem
      have h2 : (2 : ZMod 4) ∈ F := by
        obtain ⟨x, hxF, hx0⟩ := exists_mem_ne_zero_of_ne_bot hFb
        fin_cases x
        · exact absurd rfl hx0
        · exact absurd hxF h1
        · exact hxF
        · exact absurd hxF h3
      ext y; rw [AddCommGroup.mem_pSocle_iff]; fin_cases y
      · exact ⟨fun _ ↦ by decide, fun _ ↦ F.zero_mem⟩
      · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ h2⟩
      · exact ⟨fun h ↦ absurd h h3, fun h ↦ absurd h (by decide)⟩
    rw [huniq F₁ h1b h1t, huniq F₂ h2b h2t]; exact ⟨AddEquiv.refl _⟩
  · intro hSIC
    have h1b : AddCommGroup.pSocle (ZMod 4) 2 ≠ ⊥ := fun hbot ↦ by
      have hm : (2 : ZMod 4) ∈ AddCommGroup.pSocle (ZMod 4) 2 := by
        rw [AddCommGroup.mem_pSocle_iff]; decide
      rw [hbot, AddSubgroup.mem_bot] at hm; exact (by decide : (2 : ZMod 4) ≠ 0) hm
    have htb : (⊤ : AddSubgroup (ZMod 4)) ≠ ⊥ := fun hbot ↦
      (by decide : (1 : ZMod 4) ≠ 0) (AddSubgroup.mem_bot.mp (hbot ▸ trivial))
    obtain ⟨e⟩ := hSIC.2 _ ⊤ (isFullyInvariant_pSocle (ZMod 4) 2).characteristic h1b
      isFullyInvariant_top.characteristic htb
    have hcases : ∀ z : AddCommGroup.pSocle (ZMod 4) 2, z.1 = 0 ∨ z.1 = 2 := by
      rintro ⟨z, hz⟩; rw [AddCommGroup.mem_pSocle_iff] at hz; fin_cases z
      · exact Or.inl rfl
      · exact absurd hz (by decide)
      · exact Or.inr rfl
      · exact absurd hz (by decide)
    let f : ZMod 4 → Fin 2 := fun x ↦ if (e.symm ⟨x, trivial⟩).1 = 0 then 0 else 1
    have hfinj : Function.Injective f := fun x y hxy ↦ by
      rcases hcases (e.symm ⟨x, trivial⟩) with hx | hx <;>
        rcases hcases (e.symm ⟨y, trivial⟩) with hy | hy
      · exact congrArg Subtype.val (e.symm.injective (Subtype.ext (hx.trans hy.symm)))
      · exfalso; dsimp [f] at hxy; rw [hx, hy] at hxy; exact absurd hxy (by decide)
      · exfalso; dsimp [f] at hxy; rw [hx, hy] at hxy; exact absurd hxy (by decide)
      · exact congrArg Subtype.val (e.symm.injective (Subtype.ext (hx.trans hy.symm)))
    exact absurd (Fintype.card_le_of_injective f hfinj) (by decide)

/-- Section 1 (after Definition 6): Every strongly ISI-group is either a $p$-group for some prime
$p$ or a homogeneous torsion-free group. -/
theorem IsStronglyISI.isAddPGroup_or_isHomogeneous {G : Type*} [AddCommGroup G]
    (h : IsStronglyISI G) :
    (∃ p : ℕ, p.Prime ∧ IsAddPGroup p G) ∨ IsHomogeneous G := by
  have hsis : IsSISimple G := isStronglyISI_iff_isSISimple.mp h
  by_cases htor : IsAddTorsion G
  · obtain ⟨p, hp, _, hpG⟩ := (isStronglyISI_iff_of_isAddTorsion htor).mp h
    exact Or.inl ⟨p, hp, fun x ↦ ⟨1, by simpa using hpG x⟩⟩
  · right
    have htor_si : IsStronglyInvariant (AddCommGroup.torsion G) := by
      rw [isStronglyInvariant_iff]; intro ψ ⟨x, hx⟩
      obtain ⟨n, hn, hnx⟩ := hx.exists_nsmul_eq_zero
      exact ψ.isOfFinAddOrder (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext hnx⟩)
    have htor_ne_top : AddCommGroup.torsion G ≠ ⊤ := fun htop ↦ htor fun x ↦ by
      rw [← AddCommGroup.mem_torsion, htop]; trivial
    have htor_bot : AddCommGroup.torsion G = ⊥ :=
      (hsis.2 (AddCommGroup.torsion G) htor_si).resolve_right htor_ne_top
    have : IsAddTorsionFree G := ⟨fun {n} hn a b _ hab ↦ by
      have hmem : a - b ∈ AddCommGroup.torsion G := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨n, Nat.pos_of_ne_zero hn, by rw [nsmul_sub, hab, sub_self]⟩
      rw [htor_bot, AddSubgroup.mem_bot] at hmem; exact sub_eq_zero.mp hmem⟩
    exact hsis.isHomogeneous

/-- The $p$-rank $\mathrm{rank}(G) = \dim_{\mathbb{F}_p} G[p]$ of an additive commutative group
$G$ at $p$. -/
@[expose]
noncomputable def pGroupRank (p : ℕ) (G : Type*) [AddCommGroup G] : Cardinal :=
  let _ : Module (ZMod p) (AddCommGroup.pSocle G p) := AddCommGroup.instModuleZModPSocle G p
  Module.rank (ZMod p) (AddCommGroup.pSocle G p)

/-- Definitional formula for `pGroupRank`. -/
lemma pGroupRank_def (p : ℕ) (G : Type*) [AddCommGroup G] :
    pGroupRank p G =
      @Module.rank (ZMod p) (AddCommGroup.pSocle G p) _ _
        (AddCommGroup.instModuleZModPSocle G p) :=
  rfl

private def addEquivToZModLinearEquiv {p : ℕ} (hp : p.Prime) {E₁ E₂ : Type*}
    [AddCommGroup E₁] [AddCommGroup E₂] [Module (ZMod p) E₁] [Module (ZMod p) E₂]
    (e : E₁ ≃+ E₂) : E₁ ≃ₗ[ZMod p] E₂ :=
  let _ : Fact p.Prime := ⟨hp⟩
  LinearEquiv.ofLinearMap (e.toAddMonoidHom.toZModLinearMap p)
    (e.symm.toAddMonoidHom.toZModLinearMap p)
    (LinearMap.ext fun x ↦ e.apply_symm_apply x) (LinearMap.ext fun x ↦ e.symm_apply_apply x)

/-- Two $(\mathbb{Z}/p\mathbb{Z})$-modules ($p$ prime) are additively isomorphic if and only if
their $(\mathbb{Z}/p\mathbb{Z})$-ranks agree up to universe lifting. -/
theorem nonempty_addEquiv_iff_rank_eq.{u, v} {p : ℕ} (hp : p.Prime) {E₁ : Type u} {E₂ : Type v}
    [AddCommGroup E₁] [AddCommGroup E₂] [Module (ZMod p) E₁] [Module (ZMod p) E₂] :
    Nonempty (E₁ ≃+ E₂) ↔
      Cardinal.lift.{v} (Module.rank (ZMod p) E₁) =
        Cardinal.lift.{u} (Module.rank (ZMod p) E₂) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let b₁ := Module.Basis.ofVectorSpace (ZMod p) E₁
  let b₂ := Module.Basis.ofVectorSpace (ZMod p) E₂
  constructor
  · rintro ⟨e⟩
    have h₁ := (b₁.map (addEquivToZModLinearEquiv hp e)).mk_eq_rank
    rwa [b₁.mk_eq_rank''] at h₁
  · intro hr
    rw [← b₁.mk_eq_rank'', ← b₂.mk_eq_rank''] at hr
    obtain ⟨eι⟩ := Cardinal.lift_mk_eq'.mp hr
    exact ⟨(b₁.equiv b₂ eι).toAddEquiv⟩

/-- When $p \cdot G = 0$ ($p$ prime), `pGroupRank p G` equals `Module.rank (ZMod p) G`. -/
theorem pGroupRank_eq_rank_of_prime_nsmul_eq_zero {p : ℕ} (hp : p.Prime) (G : Type*)
    [AddCommGroup G] [Module (ZMod p) G] (hpG : ∀ x : G, p • x = 0) :
    pGroupRank p G = Module.rank (ZMod p) G := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) (AddCommGroup.pSocle G p) := AddCommGroup.instModuleZModPSocle G p
  have htop : AddCommGroup.pSocle G p = ⊤ := eq_top_iff.mpr fun x _ ↦ hpG x
  exact (addEquivToZModLinearEquiv hp
    ((AddEquiv.addSubgroupCongr htop).trans AddSubgroup.topEquiv)).rank_eq

/-- Additive equivalences preserve `pGroupRank` up to universe lifting. -/
theorem pGroupRank_congr.{u, v} {p : ℕ} (hp : p.Prime) {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    Cardinal.lift.{v} (pGroupRank p G) = Cardinal.lift.{u} (pGroupRank p H) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) (AddCommGroup.pSocle G p) := AddCommGroup.instModuleZModPSocle G p
  let _ : Module (ZMod p) (AddCommGroup.pSocle H p) := AddCommGroup.instModuleZModPSocle H p
  have hmap : (AddCommGroup.pSocle G p).map e.toAddMonoidHom = AddCommGroup.pSocle H p := by
    ext y
    simp only [AddSubgroup.mem_map, AddCommGroup.mem_pSocle_iff, AddEquiv.coe_toAddMonoidHom]
    refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ by rw [← map_nsmul, hx, map_zero],
      fun hy ↦ ⟨e.symm y, by rw [← map_nsmul, hy, map_zero], e.apply_symm_apply y⟩⟩
  rw [pGroupRank_def, pGroupRank_def]
  exact (nonempty_addEquiv_iff_rank_eq hp).mp
    ⟨(e.addSubgroupMap (AddCommGroup.pSocle G p)).trans (AddEquiv.addSubgroupCongr hmap)⟩

/-- Additive equivalences between groups in the same universe preserve `pGroupRank`. -/
theorem pGroupRank_congr_same.{u} {p : ℕ} (hp : p.Prime) {G H : Type u}
    [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    pGroupRank p G = pGroupRank p H := by
  simpa using pGroupRank_congr hp e

/-- Characterization of `Nonempty (pSocle G p ≃+ pSocle H p)` via `pGroupRank`. -/
theorem nonempty_pSocle_addEquiv_iff_pGroupRank_eq.{u, v} {p : ℕ} (hp : p.Prime)
    {G : Type u} {H : Type v} [AddCommGroup G] [AddCommGroup H] :
    Nonempty (AddCommGroup.pSocle G p ≃+ AddCommGroup.pSocle H p) ↔
      Cardinal.lift.{v} (pGroupRank p G) = Cardinal.lift.{u} (pGroupRank p H) := by
  let _ : Module (ZMod p) (AddCommGroup.pSocle G p) := AddCommGroup.instModuleZModPSocle G p
  let _ : Module (ZMod p) (AddCommGroup.pSocle H p) := AddCommGroup.instModuleZModPSocle H p
  exact nonempty_addEquiv_iff_rank_eq hp

private noncomputable def directSumPSocleAddEquiv (ι G : Type*) [AddCommGroup G] (p : ℕ) :
    (⨁ _ : ι, AddCommGroup.pSocle G p) ≃+ AddCommGroup.pSocle (⨁ _ : ι, G) p := by
  classical
  let sumHom : (⨁ _ : ι, AddCommGroup.pSocle G p) →+ (⨁ _ : ι, G) :=
    DirectSum.map fun _ ↦ (AddCommGroup.pSocle G p).subtype
  refine AddEquiv.ofBijective (sumHom.codRestrict _ fun x ↦ ?_) ⟨?_, ?_⟩
  · rw [AddCommGroup.mem_pSocle_iff, ← map_nsmul]
    have hpx : p • x = 0 :=
      DFinsupp.ext fun i ↦ Subtype.ext ((AddCommGroup.mem_pSocle_iff (A := G)).mp (x i).2)
    rw [hpx, map_zero]
  · intro x y hxy
    exact (DirectSum.map_injective _).mpr (fun _ ↦ Subtype.val_injective)
      (congrArg Subtype.val hxy)
  · rintro ⟨y, hy⟩; rw [AddCommGroup.mem_pSocle_iff] at hy
    have hyi : ∀ i : ι, y i ∈ AddCommGroup.pSocle G p := fun i ↦ by
      rw [AddCommGroup.mem_pSocle_iff, ← DFinsupp.nsmul_apply, hy, DFinsupp.zero_apply]
    refine ⟨∑ i ∈ y.support, DirectSum.of (fun _ ↦ AddCommGroup.pSocle G p) i ⟨y i, hyi i⟩,
      Subtype.ext ?_⟩
    change sumHom _ = y; rw [map_sum]; conv_rhs => rw [← DFinsupp.sum_single (f := y)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change DirectSum.map (fun _ ↦ (AddCommGroup.pSocle G p).subtype)
      (DirectSum.of (fun _ : ι ↦ AddCommGroup.pSocle G p) i ⟨y i, hyi i⟩) =
      DirectSum.of (fun _ : ι ↦ G) i (y i)
    rw [DirectSum.map_of]; rfl

/-- Equivalence `(⨁ _ : ι, nsmulSubgroup G p) ≃+ nsmulSubgroup (⨁ _ : ι, G) p`. -/
noncomputable def directSumNsmulSubgroupAddEquiv (ι G : Type*) [AddCommGroup G] (p : ℕ) :
    (⨁ _ : ι, nsmulSubgroup G p) ≃+ nsmulSubgroup (⨁ _ : ι, G) p := by
  classical
  let sumHom : (⨁ _ : ι, nsmulSubgroup G p) →+ (⨁ _ : ι, G) :=
    DirectSum.map fun _ ↦ (nsmulSubgroup G p).subtype
  refine AddEquiv.ofBijective (sumHom.codRestrict _ fun x ↦ ?_) ⟨?_, ?_⟩
  · conv in sumHom x => rw [← DFinsupp.sum_single (f := x), DFinsupp.sum]
    rw [map_sum]; refine AddSubgroup.sum_mem _ fun i _ ↦ ?_
    rcases (x i).2 with ⟨g, hg⟩
    change DirectSum.map (fun _ ↦ (nsmulSubgroup G p).subtype)
      (DirectSum.of (fun _ : ι ↦ nsmulSubgroup G p) i (x i)) ∈ nsmulSubgroup (⨁ _ : ι, G) p
    rw [DirectSum.map_of]; refine ⟨DirectSum.of (fun _ : ι ↦ G) i g, ?_⟩
    change p • DirectSum.of (fun _ : ι ↦ G) i g = DirectSum.of (fun _ : ι ↦ G) i (x i).1
    rw [← map_nsmul]; exact congrArg (DirectSum.of (fun _ : ι ↦ G) i) hg
  · intro x y hxy
    exact (DirectSum.map_injective _).mpr (fun _ ↦ Subtype.val_injective)
      (congrArg Subtype.val hxy)
  · rintro ⟨y, g, hg⟩
    have hyi : ∀ i : ι, y i ∈ nsmulSubgroup G p := fun i ↦
      ⟨g i, (DFinsupp.nsmul_apply p g i).symm.trans (congrArg (fun z : ⨁ _ : ι, G ↦ z i) hg)⟩
    refine ⟨∑ i ∈ y.support, DirectSum.of (fun _ ↦ nsmulSubgroup G p) i ⟨y i, hyi i⟩,
      Subtype.ext ?_⟩
    change sumHom _ = y; rw [map_sum]; conv_rhs => rw [← DFinsupp.sum_single (f := y)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change DirectSum.map (fun _ ↦ (nsmulSubgroup G p).subtype)
      (DirectSum.of (fun _ : ι ↦ nsmulSubgroup G p) i ⟨y i, hyi i⟩) =
      DirectSum.of (fun _ : ι ↦ G) i (y i)
    rw [DirectSum.map_of]; rfl

private noncomputable def directSumProdIndexAddEquiv (ι κ M : Type*) [AddCommGroup M] :
    (⨁ _ : ι, ⨁ _ : κ, M) ≃+ (⨁ _ : ι × κ, M) := by
  classical
  let toF : (⨁ _ : ι, ⨁ _ : κ, M) →+ (⨁ _ : ι × κ, M) :=
    DirectSum.toAddMonoid fun i ↦ DirectSum.toAddMonoid fun j ↦ DirectSum.of (fun _ ↦ M) (i, j)
  let invF : (⨁ _ : ι × κ, M) →+ (⨁ _ : ι, ⨁ _ : κ, M) :=
    DirectSum.toAddMonoid fun q ↦
      (DirectSum.of (fun _ ↦ ⨁ _ : κ, M) q.1).comp (DirectSum.of (fun _ ↦ M) q.2)
  refine ⟨⟨toF, invF, fun x ↦ ?_, fun y ↦ ?_⟩, toF.map_add⟩
  · change (invF.comp toF) x = AddMonoidHom.id _ x
    congr 1; refine DirectSum.addHom_ext fun i y ↦ ?_
    change invF (toF (DirectSum.of (fun _ ↦ ⨁ _ : κ, M) i y)) =
      DirectSum.of (fun _ ↦ ⨁ _ : κ, M) i y
    rw [show toF (DirectSum.of (fun _ ↦ ⨁ _ : κ, M) i y) =
      (DirectSum.toAddMonoid fun j ↦ DirectSum.of (fun _ : ι × κ ↦ M) (i, j)) y from
        DirectSum.toAddMonoid_of _ _ _]
    have hcomp : invF.comp (DirectSum.toAddMonoid fun j ↦
        DirectSum.of (fun _ : ι × κ ↦ M) (i, j)) =
        DirectSum.of (fun _ : ι ↦ ⨁ _ : κ, M) i :=
      DirectSum.addHom_ext fun j m ↦ by simp [invF]
    exact DFunLike.congr_fun hcomp y
  · change (toF.comp invF) y = AddMonoidHom.id _ y
    congr 1; refine DirectSum.addHom_ext fun ⟨i, j⟩ m ↦ by simp [toF, invF]

/-- Rank of a direct sum `⨁ _ : ι, G` over `ZMod p` ($p$ prime):
`pGroupRank p (⨁ _ : ι, G) = Cardinal.lift #ι * Cardinal.lift (pGroupRank p G)`. -/
theorem pGroupRank_directSum.{u, v} {ι : Type u} {G : Type v} [AddCommGroup G] {p : ℕ}
    (hp : p.Prime) :
    pGroupRank p (⨁ _ : ι, G) =
      Cardinal.lift.{v} #ι * Cardinal.lift.{u} (pGroupRank p G) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) (AddCommGroup.pSocle G p) := AddCommGroup.instModuleZModPSocle G p
  let _ : Module (ZMod p) (AddCommGroup.pSocle (⨁ _ : ι, G) p) :=
    AddCommGroup.instModuleZModPSocle (⨁ _ : ι, G) p
  let b := Module.Basis.ofVectorSpace (ZMod p) (AddCommGroup.pSocle G p)
  let κ : Type v := Module.Basis.ofVectorSpaceIndex (ZMod p) (AddCommGroup.pSocle G p)
  let eE : AddCommGroup.pSocle G p ≃+ (⨁ _ : κ, ZMod p) :=
    (b.repr.trans (finsuppLEquivDirectSum (ZMod p) (ZMod p) κ)).toAddEquiv
  let eFinal : AddCommGroup.pSocle (⨁ _ : ι, G) p ≃+ ((ι × κ) →₀ ZMod p) :=
    ((directSumPSocleAddEquiv ι G p).symm.trans (DFinsupp.mapRange.addEquiv fun _ ↦ eE)).trans
      ((directSumProdIndexAddEquiv ι κ (ZMod p)).trans
        (finsuppLEquivDirectSum (ZMod p) (ZMod p) (ι × κ)).symm.toAddEquiv)
  rw [pGroupRank_def, (addEquivToZModLinearEquiv hp eFinal).rank_eq, rank_finsupp_self,
    Cardinal.mk_prod, show #κ = pGroupRank p G from b.mk_eq_rank'']
  simp

/-- A group $G$ is *fully transitive* if for all non-zero $x \in G$ and $y \in G$ satisfying
$h_p^G(x) \le h_p^G(y)$ for all primes $p$, there exists an endomorphism
$\varphi \in \mathrm{End}(G)$ with $\varphi(x) = y$. -/
@[expose]
def IsFullyTransitive (G : Type*) [AddCommGroup G] : Prop :=
  ∀ x y : G, x ≠ 0 → (∀ p : Nat.Primes, pHeight G p.1 x ≤ pHeight G p.1 y) →
    ∃ φ : G →+ G, φ x = y

/-- Definitional characterization of `IsFullyTransitive`. -/
lemma isFullyTransitive_def (G : Type*) [AddCommGroup G] :
    IsFullyTransitive G =
      (∀ x y : G, x ≠ 0 → (∀ p : Nat.Primes, pHeight G p.1 x ≤ pHeight G p.1 y) →
        ∃ φ : G →+ G, φ x = y) :=
  rfl

/-- Characterization of `IsFullyTransitive`. -/
@[simp, grind =]
theorem isFullyTransitive_iff (G : Type*) [AddCommGroup G] :
    IsFullyTransitive G ↔
      ∀ x y : G, x ≠ 0 → (∀ p : Nat.Primes, pHeight G p.1 x ≤ pHeight G p.1 y) →
        ∃ φ : G →+ G, φ x = y :=
  Iff.rfl

/-- Non-vacuity witness: the non-reduced divisible group $\mathbb{Q}$ is fully transitive. -/
theorem isFullyTransitive_rat : IsFullyTransitive ℚ := fun x y hx _ ↦
  ⟨{ toFun := fun q ↦ (y / x) * q
     map_zero' := mul_zero _
     map_add' := fun a b ↦ mul_add _ a b }, div_mul_cancel₀ y hx⟩

end IntroductoryAndDefinitions

section TorsionFreeAndHeredity

/-- Every fi-simple group is a strongly IFI-group. -/
theorem IsFISimple.isStronglyIFI {G : Type*} [AddCommGroup G] (h : IsFISimple G) :
    IsStronglyIFI G := by
  refine ⟨h.1, fun F₁ F₂ hF₁ h1b hF₂ h2b ↦ ?_⟩
  rcases h.2 F₁ hF₁ with rfl | rfl
  · exact absurd rfl h1b
  · rcases h.2 F₂ hF₂ with rfl | rfl
    · exact absurd rfl h2b
    · exact ⟨AddEquiv.refl _⟩

private lemma isFISimple_of_field_module (K G : Type*) [Field K] [AddCommGroup G]
    [Module K G] [Nontrivial G] : IsFISimple G := by
  refine ⟨inferInstance, fun F hFfi ↦ (em (F = ⊥)).imp id fun hFb ↦ eq_top_iff.mpr fun y _ ↦ ?_⟩
  obtain ⟨x, hxF, hx0⟩ := exists_mem_ne_zero_of_ne_bot hFb
  have hli : LinearIndepOn K id ({x} : Set G) :=
    (linearIndepOn_singleton_iff (R := K) (M := G)).mpr hx0
  let b := Module.Basis.extend hli
  let φlin : G →ₗ[K] G := b.constr K (fun _ ↦ y)
  let xelt : hli.extend (Set.subset_univ ({x} : Set G)) :=
    ⟨x, hli.subset_extend (Set.subset_univ _) (Set.mem_singleton x)⟩
  have hφx : φlin.toAddMonoidHom x = y := by
    change φlin x = y
    have hx_b : x = b xelt := (Module.Basis.extend_apply_self hli xelt).symm
    rw [hx_b]; exact Module.Basis.constr_basis b K (fun _ ↦ y) xelt
  exact hφx ▸ (isFullyInvariant_iff F).mp hFfi φlin.toAddMonoidHom hxF

/-- Every non-zero elementary $p$-group is fi-simple. -/
theorem isFISimple_of_prime_nsmul_eq_zero {G : Type*} [AddCommGroup G] [Nontrivial G]
    {p : ℕ} (hp : p.Prime) (hpG : ∀ x : G, p • x = 0) :
    IsFISimple G :=
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) G := AddCommGroup.zmodModule hpG
  isFISimple_of_field_module (ZMod p) G

/-- Every non-zero torsion-free divisible group is fi-simple. -/
theorem isFISimple_of_isDivisible_of_isAddTorsionFree {D : Type*} [AddCommGroup D] [Nontrivial D]
    [AddCommGroup.IsDivisible D] [IsAddTorsionFree D] :
    IsFISimple D :=
  let _ : Module ℚ D := AddCommGroup.ratModuleOfIsDivisibleTorsionFree D
  isFISimple_of_field_module ℚ D

private lemma map_addEquiv_ne_bot {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H)
    {F : AddSubgroup G} (hF : F ≠ ⊥) : F.map e.toAddMonoidHom ≠ ⊥ := fun h ↦ hF <| by
  have := congrArg (AddSubgroup.map e.symm.toAddMonoidHom) h
  simpa [AddSubgroup.map_map] using this

private lemma map_addEquiv_ne_top {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H)
    {F : AddSubgroup G} (hF : F ≠ ⊤) : F.map e.toAddMonoidHom ≠ ⊤ := fun h ↦ hF <| by
  have := congrArg (AddSubgroup.map e.symm.toAddMonoidHom) h
  simpa [AddSubgroup.map_map,
    AddSubgroup.map_top_of_surjective e.symm.toAddMonoidHom e.symm.surjective] using this

private lemma characteristic_map_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) {C : AddSubgroup G} (hC : C.Characteristic) :
    (C.map e.toAddMonoidHom).Characteristic := by
  rw [AddSubgroup.characteristic_iff_map_le]; intro ϕ x hx
  rcases AddSubgroup.mem_map.mp hx with ⟨w, hw, rfl⟩
  rcases AddSubgroup.mem_map.mp hw with ⟨y, hy, rfl⟩
  let ψ : G ≃+ G := e.trans (ϕ.trans e.symm)
  exact ⟨ψ y, AddSubgroup.characteristic_iff_map_le.mp hC ψ ⟨y, hy, rfl⟩, by simp [ψ]⟩

/-- Transport of `IsIFI` along an additive group equivalence. -/
theorem IsIFI.congr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H)
    (hG : IsIFI G) : IsIFI H := by
  refine ⟨nontrivial_of_addEquiv e hG.1, fun F₁ F₂ hF₁ h1b h1t hF₂ h2b h2t ↦ ?_⟩
  obtain ⟨f⟩ := hG.2 _ _ (hF₁.map_addEquiv e.symm) (map_addEquiv_ne_bot e.symm h1b)
    (map_addEquiv_ne_top e.symm h1t) (hF₂.map_addEquiv e.symm) (map_addEquiv_ne_bot e.symm h2b)
    (map_addEquiv_ne_top e.symm h2t)
  exact ⟨(e.symm.addSubgroupMap F₁).trans (f.trans (e.symm.addSubgroupMap F₂).symm)⟩

/-- Transport of `IsIC` along an additive group equivalence. -/
theorem IsIC.congr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H)
    (hG : IsIC G) : IsIC H := by
  refine ⟨nontrivial_of_addEquiv e hG.1, fun F₁ F₂ hF₁ h1b h1t hF₂ h2b h2t ↦ ?_⟩
  obtain ⟨f⟩ := hG.2 _ _ (characteristic_map_addEquiv e.symm hF₁)
    (map_addEquiv_ne_bot e.symm h1b) (map_addEquiv_ne_top e.symm h1t)
    (characteristic_map_addEquiv e.symm hF₂) (map_addEquiv_ne_bot e.symm h2b)
    (map_addEquiv_ne_top e.symm h2t)
  exact ⟨(e.symm.addSubgroupMap F₁).trans (f.trans (e.symm.addSubgroupMap F₂).symm)⟩

/-- Proposition 2.2 (`main.tex:285-286`): For a torsion-free group $G$,
`IsIFI G ↔ IsStronglyIFI G`. -/
theorem isIFI_iff_isStronglyIFI_of_isAddTorsionFree {G : Type*} [AddCommGroup G]
    [hGtf : IsAddTorsionFree G] :
    IsIFI G ↔ IsStronglyIFI G := by
  refine ⟨fun hIFI ↦ ?_, IsStronglyIFI.isIFI⟩
  have : Nontrivial G := hIFI.1
  by_cases hdiv : AddCommGroup.IsDivisible G
  · exact isFISimple_of_isDivisible_of_isAddTorsionFree.isStronglyIFI
  · rw [AddCommGroup.isDivisible_iff] at hdiv; push Not at hdiv
    obtain ⟨x₀, n, hn, hx₀⟩ := hdiv
    let nG := nsmulSubgroup G n
    have hnG_fi : IsFullyInvariant nG := isFullyInvariant_nsmulSubgroup G n
    have hnG_b : nG ≠ ⊥ := fun hbot ↦ by
      obtain ⟨y, hy0⟩ := exists_ne (0 : G)
      have hm : n • y = 0 := AddSubgroup.mem_bot.mp (hbot ▸ ⟨y, rfl⟩)
      exact hy0 (hGtf.eq_of_nsmul_eq_nsmul_of_addCommute hn.ne' (AddCommute.all _ _)
        (hm.trans (smul_zero n).symm))
    have hnG_t : nG ≠ ⊤ := fun htop ↦ by
      rcases (htop ▸ trivial : x₀ ∈ nG) with ⟨y, hy⟩; exact hx₀ y hy
    have heq_nG : G ≃+ nG := AddEquiv.ofBijective
      ((nsmulAddMonoidHom n).codRestrict nG fun g ↦ ⟨g, rfl⟩)
      ⟨fun a b hab ↦ hGtf.eq_of_nsmul_eq_nsmul_of_addCommute hn.ne' (AddCommute.all _ _)
        (congrArg Subtype.val hab), fun ⟨_, g, rfl⟩ ↦ ⟨g, rfl⟩⟩
    refine ⟨‹_›, fun F₁ F₂ hF₁ h1b hF₂ h2b ↦ ?_⟩
    by_cases h1t : F₁ = ⊤ <;> by_cases h2t : F₂ = ⊤
    · subst h1t h2t; exact ⟨AddEquiv.refl _⟩
    · obtain ⟨e⟩ := hIFI.2 nG F₂ hnG_fi hnG_b hnG_t hF₂ h2b h2t
      exact ⟨((AddEquiv.addSubgroupCongr h1t).trans AddSubgroup.topEquiv).trans (heq_nG.trans e)⟩
    · obtain ⟨e⟩ := hIFI.2 F₁ nG hF₁ h1b h1t hnG_fi hnG_b hnG_t
      exact ⟨e.trans (heq_nG.symm.trans
        (AddSubgroup.topEquiv.symm.trans (AddEquiv.addSubgroupCongr h2t.symm)))⟩
    · exact hIFI.2 F₁ F₂ hF₁ h1b h1t hF₂ h2b h2t

private lemma isFullyInvariant_map_subtype_of_isFullyInvariant {G : Type*} [AddCommGroup G]
    {F : AddSubgroup G} (hF : IsFullyInvariant F) {H : AddSubgroup F} (hH : IsFullyInvariant H) :
    IsFullyInvariant (H.map F.subtype) := by
  rw [isFullyInvariant_iff]; intro φ x hx
  rcases AddSubgroup.mem_map.mp hx with ⟨y, hyH, rfl⟩
  let φF : F →+ F := (φ.comp F.subtype).codRestrict F fun z ↦
    (isFullyInvariant_iff F).mp hF φ z.2
  exact ⟨φF ⟨y.1, y.2⟩, (isFullyInvariant_iff H).mp hH φF hyH, rfl⟩

private def subgroupMapSubtypeEquiv {G : Type*} [AddCommGroup G] (F : AddSubgroup G)
    (H : AddSubgroup F) : H ≃+ H.map F.subtype where
  toFun x := ⟨(x.1 : G), x.1, x.2, rfl⟩
  invFun y :=
    have hyF : (y : G) ∈ F := by
      rcases AddSubgroup.mem_map.mp y.2 with ⟨z, _, hzy⟩; exact hzy ▸ z.2
    ⟨⟨y.1, hyF⟩, by
      rcases AddSubgroup.mem_map.mp y.2 with ⟨z, hz, hzx⟩
      exact (Subtype.ext hzx : z = ⟨y.1, hyF⟩) ▸ hz⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma map_subtype_ne_bot {G : Type*} [AddCommGroup G] {F : AddSubgroup G}
    {H : AddSubgroup F} (hH : H ≠ ⊥) : H.map F.subtype ≠ ⊥ := fun hbot ↦ hH <|
  eq_bot_iff.mpr fun x hx ↦ Subtype.ext (AddSubgroup.mem_bot.mp (hbot ▸ ⟨x, hx, rfl⟩))

private lemma map_subtype_ne_top {G : Type*} [AddCommGroup G] {F : AddSubgroup G}
    {H : AddSubgroup F} (hH : H ≠ ⊤) : H.map F.subtype ≠ ⊤ := fun htop ↦ hH <|
  eq_top_iff.mpr fun x _ ↦ by
    rcases AddSubgroup.mem_map.mp (htop ▸ trivial : (x : G) ∈ H.map F.subtype) with ⟨y, hy, hyx⟩
    exact (Subtype.ext hyx) ▸ hy

/-- Lemma 2.3(a) (`main.tex:288`): A fully invariant subgroup of an IFI-group is an IFI-group. -/
theorem IsIFI.of_isFullyInvariant {G : Type*} [AddCommGroup G] (hG : IsIFI G)
    {F : AddSubgroup G} (hF : IsFullyInvariant F) [Nontrivial F] :
    IsIFI F := by
  refine ⟨inferInstance, fun H₁ H₂ hH₁ h1b h1t hH₂ h2b h2t ↦ ?_⟩
  obtain ⟨e⟩ := hG.2 _ _ (isFullyInvariant_map_subtype_of_isFullyInvariant hF hH₁)
    (map_subtype_ne_bot h1b) (map_subtype_ne_top h1t)
    (isFullyInvariant_map_subtype_of_isFullyInvariant hF hH₂)
    (map_subtype_ne_bot h2b) (map_subtype_ne_top h2t)
  exact ⟨(subgroupMapSubtypeEquiv F H₁).trans (e.trans (subgroupMapSubtypeEquiv F H₂).symm)⟩

/-- Lemma 2.3(b) (`main.tex:290`): A fully invariant subgroup of a strongly IFI-group is a
strongly IFI-group. -/
theorem IsStronglyIFI.of_isFullyInvariant {G : Type*} [AddCommGroup G] (hG : IsStronglyIFI G)
    {F : AddSubgroup G} (hF : IsFullyInvariant F) [Nontrivial F] :
    IsStronglyIFI F := by
  refine ⟨inferInstance, fun H₁ H₂ hH₁ h1b hH₂ h2b ↦ ?_⟩
  obtain ⟨e⟩ := hG.2 _ _ (isFullyInvariant_map_subtype_of_isFullyInvariant hF hH₁)
    (map_subtype_ne_bot h1b) (isFullyInvariant_map_subtype_of_isFullyInvariant hF hH₂)
    (map_subtype_ne_bot h2b)
  exact ⟨(subgroupMapSubtypeEquiv F H₁).trans (e.trans (subgroupMapSubtypeEquiv F H₂).symm)⟩

/-- Section 2 (Proposition): A non-zero IFI-group is either divisible or reduced. -/
theorem isDivisible_or_isReduced_of_isIFI {G : Type*} [AddCommGroup G] (hG : IsIFI G) :
    AddCommGroup.IsDivisible G ∨ AddCommGroup.IsReduced G := by
  by_cases hdiv : AddCommGroup.IsDivisible G
  · exact Or.inl hdiv
  · by_cases hred : AddCommGroup.IsReduced G
    · exact Or.inr hred
    · exfalso
      obtain ⟨D', R', hDR', _, _, hD'tf, hR'tf, _⟩ :=
        (isISI_iff_of_not_isReduced hred).mp hG.isISI
      have htf : IsAddTorsionFree G := ⟨fun {n} hn a b _ hab ↦ by
        rcases AddSubgroup.mem_sup.mp (hDR'.sup_eq_top ▸ trivial : a - b ∈ D' ⊔ R') with
          ⟨d, hd, r, hr, hdr⟩
        have hnd : n • d = -(n • r) := eq_neg_of_add_eq_zero_left <| by
          rw [← nsmul_add, hdr, nsmul_sub, hab, sub_self]
        have hnd0 : n • d = 0 := AddSubgroup.mem_bot.mp
          (hDR'.disjoint.le_bot ⟨D'.nsmul_mem hd n, hnd ▸ R'.neg_mem (R'.nsmul_mem hr n)⟩)
        have hnr0 : n • r = 0 := neg_eq_zero.mp (hnd.symm.trans hnd0)
        have hd0 : d = 0 := congrArg Subtype.val (hD'tf.eq_of_nsmul_eq_nsmul_of_addCommute hn
          (AddCommute.all _ _) (Subtype.ext (hnd0.trans (smul_zero n).symm)) : (⟨d, hd⟩ : D') = 0)
        have hr0 : r = 0 := congrArg Subtype.val (hR'tf.eq_of_nsmul_eq_nsmul_of_addCommute hn
          (AddCommute.all _ _) (Subtype.ext (hnr0.trans (smul_zero n).symm)) : (⟨r, hr⟩ : R') = 0)
        exact sub_eq_zero.mp (hdr.symm.trans (by rw [hd0, hr0, add_zero]))⟩
      let D := AddCommGroup.maxDivisibleSubgroup G
      have hDb : D ≠ ⊥ := fun h ↦
        hred ((AddCommGroup.isReduced_iff_maxDivisibleSubgroup_eq_bot G).mpr h)
      have hDt : D ≠ ⊤ := fun h ↦ hdiv ((AddCommGroup.maxDivisibleSubgroup_eq_top_iff G).mp h)
      have hDdiv : AddCommGroup.IsDivisible D :=
        AddCommGroup.instIsDivisibleMaxDivisibleSubgroup G
      let R := (AddSubgroup.divisibleRetraction D).ker
      have hDR : IsCompl D R := AddSubgroup.isCompl_ker_divisibleRetraction D
      have hRb : R ≠ ⊥ := fun h ↦ hDt (by rw [← hDR.sup_eq_top, h, sup_bot_eq])
      have hR_ndiv : ¬ AddCommGroup.IsDivisible R := fun hRdiv ↦ hRb (eq_bot_iff.mpr fun x hx ↦
        hDR.disjoint.le_bot ⟨AddCommGroup.le_maxDivisibleSubgroup R hRdiv hx, hx⟩)
      rw [AddCommGroup.isDivisible_iff] at hR_ndiv; push Not at hR_ndiv
      obtain ⟨r₀, n, hn, hr₀⟩ := hR_ndiv
      let F := nsmulSubgroup G n
      have hD_le_F : D ≤ F := fun d hd ↦
        let ⟨y, hy⟩ := hDdiv.exists_nsmul_eq ⟨d, hd⟩ n hn; ⟨y.1, congrArg Subtype.val hy⟩
      have hFb : F ≠ ⊥ := fun h ↦ hDb (eq_bot_iff.mpr (h ▸ hD_le_F))
      have hFt : F ≠ ⊤ := fun htop ↦ by
        rcases (htop ▸ trivial : (r₀ : G) ∈ F) with ⟨g, hg⟩
        rcases AddSubgroup.mem_sup.mp (hDR.sup_eq_top ▸ trivial : g ∈ D ⊔ R) with
          ⟨d, hd, r, hr, hdr⟩
        have hnd : n • d = (r₀ : G) - n • r :=
          eq_sub_of_add_eq (by rw [← nsmul_add, hdr]; exact hg)
        have hnd0 : n • d = 0 := AddSubgroup.mem_bot.mp
          (hDR.disjoint.le_bot ⟨D.nsmul_mem hd n, hnd ▸ R.sub_mem r₀.2 (R.nsmul_mem hr n)⟩)
        exact hr₀ ⟨r, hr⟩ (Subtype.ext (sub_eq_zero.mp (hnd0 ▸ hnd).symm).symm)
      obtain ⟨eDF⟩ := hG.2 D F (isFullyInvariant_maxDivisibleSubgroup G) hDb hDt
        (isFullyInvariant_nsmulSubgroup G n) hFb hFt
      have hF_le_D : F ≤ D :=
        AddCommGroup.le_maxDivisibleSubgroup F ((AddCommGroup.isDivisible_congr eDF).mp hDdiv)
      obtain ⟨r₁, hr₁R, hr₁0⟩ := exists_mem_ne_zero_of_ne_bot hRb
      have hnr₁0 : n • r₁ = 0 := AddSubgroup.mem_bot.mp
        (hDR.disjoint.le_bot ⟨hF_le_D ⟨r₁, rfl⟩, R.nsmul_mem hr₁R n⟩)
      exact hr₁0 (htf.eq_of_nsmul_eq_nsmul_of_addCommute hn.ne' (AddCommute.all _ _)
        (hnr₁0.trans (smul_zero n).symm))

private lemma nsmul_iterate {G : Type*} [AddCommGroup G] (φ : G →+ G) (n k : ℕ) (x : G) :
    n • (φ^[k] x) = φ^[k] (n • x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← map_nsmul, ih, Function.iterate_succ_apply']

/-- Every non-zero element of a torsion-free IFI-group has idempotent Baer type. -/
theorem isIdempotentType_of_isIFI_of_isAddTorsionFree {G : Type*} [AddCommGroup G]
    [IsAddTorsionFree G] (hG : IsIFI G) {a : G} (ha : a ≠ 0) :
    IsIdempotentType (baerType G a) := by
  have : Nontrivial G := hG.1
  have hsifi : IsStronglyIFI G := isIFI_iff_isStronglyIFI_of_isAddTorsionFree.mp hG
  have hhom : IsHomogeneous G :=
    (isStronglyISI_iff_isSISimple.mp hsifi.isStronglyISI).isHomogeneous
  let F : AddSubgroup G :=
    { carrier := {y : G | ∃ φ : G →+ G, φ a = y}, zero_mem' := ⟨0, rfl⟩,
      add_mem' := fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ ↦ ⟨φ + ψ, by simp [hφ, hψ]⟩,
      neg_mem' := fun ⟨φ, hφ⟩ ↦ ⟨-φ, by simp [hφ]⟩ }
  have haF : a ∈ F := ⟨AddMonoidHom.id G, rfl⟩
  have hFb : F ≠ ⊥ := fun hbot ↦ ha (AddSubgroup.mem_bot.mp (hbot ▸ haF))
  have hFfi : IsFullyInvariant F :=
    (isFullyInvariant_iff F).mpr fun ψ _ ⟨φ, hφ⟩ ↦ ⟨ψ.comp φ, by simp [hφ]⟩
  obtain ⟨e⟩ := hsifi.2 ⊤ F isFullyInvariant_top (top_ne_bot : (⊤ : AddSubgroup G) ≠ ⊥) hFfi hFb
  let e' : G ≃+ F := AddSubgroup.topEquiv.symm.trans e
  let b : G := e'.symm ⟨a, haF⟩
  have hb0 : b ≠ 0 := fun hb ↦ by
    have h0 : (⟨a, haF⟩ : F) = 0 := by simpa [b] using congrArg e' hb
    exact ha (congrArg Subtype.val h0)
  have htype : baerType F ⟨a, haF⟩ = baerType G a := by
    have heq : e' b = ⟨a, haF⟩ := e'.apply_symm_apply ⟨a, haF⟩
    rw [← heq, baerType_map_addEquiv e' b, hhom.2.2 b a hb0 ha]
  have hrel : CharacteristicRel (characteristicSeq F ⟨a, haF⟩) (characteristicSeq G a) :=
    Quotient.exact htype
  let χ : CharacteristicSeq := fun p ↦ if pHeight G p.1 a = ⊤ then ⊤ else 0
  refine ⟨χ, Quotient.sound ⟨hrel.1.subset fun p hp ↦ ?_, fun p ↦ by
    dsimp [χ]; split_ifs with h <;> simp [h]⟩,
    fun p ↦ by dsimp [χ]; split_ifs <;> simp⟩
  simp only [Set.mem_ofPred_eq, χ, characteristicSeq_apply] at hp ⊢; intro hpeq
  by_cases htop : pHeight G p.1 a = ⊤
  · simp [htop] at hp
  · have hzero : pHeight G p.1 a = 0 := by
      by_contra hnz
      obtain ⟨⟨y, φ, hφ⟩, hy⟩ := (coe_le_pHeight_iff (G := F) p.1 ⟨a, haF⟩ 1).mp
        (hpeq ▸ Order.succ_le_of_lt (pos_iff_ne_zero.mpr hnz))
      have hy' : p.1 • y = a := by rw [← pow_one p.1]; exact congrArg Subtype.val hy
      have hpa : p.1 • φ a = a := hφ ▸ hy'
      refine htop ((pHeight_eq_top_iff p.1 a).mpr fun k ↦ ⟨φ^[k] a, ?_⟩)
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_nsmul', Function.iterate_succ_apply, nsmul_iterate, hpa, ih]
    simp [hzero] at hp

end TorsionFreeAndHeredity

section BoundedExponentClassification

/-- `pGroupRank` of `AddCommGroup.pSocle G p` equals `pGroupRank p G`. -/
theorem pGroupRank_pSocle {G : Type*} [AddCommGroup G] {p : ℕ} (hp : p.Prime) :
    pGroupRank p (AddCommGroup.pSocle G p) = pGroupRank p G := by
  let _ : Module (ZMod p) (AddCommGroup.pSocle G p) := AddCommGroup.instModuleZModPSocle G p
  exact pGroupRank_eq_rank_of_prime_nsmul_eq_zero hp _ fun y ↦ Subtype.ext y.2

private lemma rank_le_of_addMonoidHom_injective.{u} {p : ℕ} (hp : p.Prime) {E₁ E₂ : Type u}
    [AddCommGroup E₁] [AddCommGroup E₂] [Module (ZMod p) E₁] [Module (ZMod p) E₂]
    (f : E₁ →+ E₂) (hf : Function.Injective f) :
    Module.rank (ZMod p) E₁ ≤ Module.rank (ZMod p) E₂ :=
  let _ : Fact p.Prime := ⟨hp⟩; LinearMap.rank_le_of_injective (f.toZModLinearMap p) hf

private lemma pGroupRank_le_of_le {G : Type*} [AddCommGroup G] {p : ℕ} (hp : p.Prime)
    {H₁ H₂ : AddSubgroup G} (hle : H₁ ≤ H₂) :
    pGroupRank p H₁ ≤ pGroupRank p H₂ := by
  let _ : Module (ZMod p) (AddCommGroup.pSocle H₁ p) := AddCommGroup.instModuleZModPSocle H₁ p
  let _ : Module (ZMod p) (AddCommGroup.pSocle H₂ p) := AddCommGroup.instModuleZModPSocle H₂ p
  let f : AddCommGroup.pSocle H₁ p →+ AddCommGroup.pSocle H₂ p :=
    { toFun := fun x ↦ ⟨⟨x.1.1, hle x.1.2⟩,
        (AddCommGroup.mem_pSocle_iff (A := H₂)).mpr (Subtype.ext
          (congrArg (Subtype.val : H₁ → G) ((AddCommGroup.mem_pSocle_iff (A := H₁)).mp x.2)))⟩,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hfinj : Function.Injective f := fun a b hab ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : AddCommGroup.pSocle H₂ p ↦ (z.1 : G)) hab))
  rw [pGroupRank_def, pGroupRank_def]; exact rank_le_of_addMonoidHom_injective hp f hfinj

private lemma isIC_of_field_module (K G : Type*) [Field K] [AddCommGroup G] [Module K G]
    [Nontrivial G] : IsIC G := by
  classical
  refine ⟨inferInstance, fun C₁ _ hC₁ h1b h1t _ _ _ ↦ False.elim ?_⟩
  obtain ⟨u, huC, hu0⟩ := exists_mem_ne_zero_of_ne_bot h1b
  refine h1t (eq_top_iff.mpr fun v _ ↦ ?_)
  by_cases hv0 : v = 0
  · exact hv0 ▸ C₁.zero_mem
  · suffices ∃ α : G ≃+ G, α u = v from
      let ⟨α, hα⟩ := this; hα ▸ AddSubgroup.characteristic_iff_map_le.mp hC₁ α ⟨u, huC, rfl⟩
    by_cases hspan : v ∈ Submodule.span K ({u} : Set G)
    · rcases Submodule.mem_span_singleton.mp hspan with ⟨c, hcu⟩
      have hc0 : c ≠ 0 := fun hc ↦ hv0 (by rw [← hcu, hc, zero_smul])
      exact ⟨(LinearEquiv.smulOfNeZero K G c hc0).toAddEquiv, hcu⟩
    · have hli_u : LinearIndepOn K id ({u} : Set G) :=
        (linearIndepOn_singleton_iff (R := K) (M := G)).mpr hu0
      have hli := hli_u.insert (show v ∉ Submodule.span K ((id : G → G) '' ({u} : Set G)) by
        simpa using hspan)
      let b := Module.Basis.extend hli
      let i₁ : hli.extend (Set.subset_univ _) :=
        ⟨u, hli.subset_extend (Set.subset_univ _) (Set.mem_insert_of_mem v rfl)⟩
      let i₂ : hli.extend (Set.subset_univ _) :=
        ⟨v, hli.subset_extend (Set.subset_univ _) (Set.mem_insert v _)⟩
      refine ⟨(b.equiv b (Equiv.swap i₁ i₂)).toAddEquiv, ?_⟩
      change (b.equiv b (Equiv.swap i₁ i₂)) u = v
      have hu_eq : u = b i₁ := (Module.Basis.extend_apply_self hli i₁).symm
      have hv_eq : b i₂ = v := Module.Basis.extend_apply_self hli i₂
      calc (b.equiv b (Equiv.swap i₁ i₂)) u
          = (b.equiv b (Equiv.swap i₁ i₂)) (b i₁) := congrArg _ hu_eq
        _ = b ((Equiv.swap i₁ i₂) i₁) := Module.Basis.equiv_apply b i₁ b (Equiv.swap i₁ i₂)
        _ = b i₂ := by rw [Equiv.swap_apply_left]
        _ = v := hv_eq

/-- Every non-zero elementary $p$-group is an IC-group. -/
theorem isIC_of_prime_nsmul_eq_zero {G : Type*} [AddCommGroup G] [Nontrivial G]
    {p : ℕ} (hp : p.Prime) (hpG : ∀ x : G, p • x = 0) :
    IsIC G :=
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) G := AddCommGroup.zmodModule hpG
  isIC_of_field_module (ZMod p) G

private def zmodCastPowOne {p e : ℕ} (h : e = 1) : ZMod (p ^ e) ≃+ ZMod p := by
  subst h; rw [pow_one]

private def zmodCastPowTwo {p e : ℕ} (h : e = 2) : ZMod (p ^ e) ≃+ ZMod (p ^ 2) := by
  subst h; exact AddEquiv.refl _

private lemma exists_addEquiv_prod_directSum_zmod_of_sq_eq_zero.{u} {A : Type u} [AddCommGroup A]
    {p : ℕ} (hp : p.Prime) (hp2 : ∀ x : A, p ^ 2 • x = 0) :
    ∃ (κ₁ κ₂ : Type u), Nonempty (A ≃+ (⨁ _ : κ₁, ZMod p) × (⨁ _ : κ₂, ZMod (p ^ 2))) := by
  classical
  obtain ⟨κ, e, he, ⟨eA⟩⟩ :=
    AddCommGroup.exists_addEquiv_directSum_zmod_prime_pow_of_pow_nsmul_eq_zero hp 2 hp2
  let κ₁ : Type u := {i : κ // e i = 1}
  let κ₂ : Type u := {i : κ // e i = 2}
  let toProd : (⨁ i : κ, ZMod (p ^ e i)) →+
      (⨁ _ : κ₁, ZMod p) × (⨁ _ : κ₂, ZMod (p ^ 2)) :=
    DirectSum.toAddMonoid fun i ↦
      if h1 : e i = 1 then (AddMonoidHom.inl _ _).comp
        ((DirectSum.of (fun _ : κ₁ ↦ ZMod p) ⟨i, h1⟩).comp (zmodCastPowOne h1).toAddMonoidHom)
      else
        have h2 : e i = 2 := by have := he i; omega
        (AddMonoidHom.inr _ _).comp ((DirectSum.of (fun _ : κ₂ ↦ ZMod (p ^ 2)) ⟨i, h2⟩).comp
          (zmodCastPowTwo h2).toAddMonoidHom)
  let fromProd : ((⨁ _ : κ₁, ZMod p) × (⨁ _ : κ₂, ZMod (p ^ 2))) →+
      (⨁ i : κ, ZMod (p ^ e i)) :=
    AddMonoidHom.coprod
      (DirectSum.toAddMonoid fun j : κ₁ ↦ (DirectSum.of (fun i : κ ↦ ZMod (p ^ e i)) j.1).comp
        (zmodCastPowOne j.2).symm.toAddMonoidHom)
      (DirectSum.toAddMonoid fun j : κ₂ ↦ (DirectSum.of (fun i : κ ↦ ZMod (p ^ e i)) j.1).comp
        (zmodCastPowTwo j.2).symm.toAddMonoidHom)
  have h1 : ∀ x, fromProd (toProd x) = x := fun x ↦ by
    change (fromProd.comp toProd) x = AddMonoidHom.id _ x
    congr 1; refine DirectSum.addHom_ext fun i c ↦ ?_
    simp only [AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of, toProd]
    split_ifs <;> simp [fromProd]
  have h2_inl : toProd.comp (fromProd.comp (AddMonoidHom.inl _ _)) = AddMonoidHom.inl _ _ :=
    DirectSum.addHom_ext fun j c ↦ by simp [fromProd, toProd, j.2]
  have h2_inr : toProd.comp (fromProd.comp (AddMonoidHom.inr _ _)) = AddMonoidHom.inr _ _ :=
    DirectSum.addHom_ext fun j c ↦ by
      have hj1 : e j.1 ≠ 1 := by rw [j.2]; decide
      simp [fromProd, toProd, hj1]
  have h2 : ∀ q, toProd (fromProd q) = q := fun ⟨a, b⟩ ↦ by
    have ha : toProd (fromProd (a, 0)) = (a, 0) := DFunLike.congr_fun h2_inl a
    have hb : toProd (fromProd (0, b)) = (0, b) := DFunLike.congr_fun h2_inr b
    rw [show (a, b) = (a, 0) + (0, b) by ext <;> simp, map_add, map_add, ha, hb]
  exact ⟨κ₁, κ₂, ⟨eA.trans ⟨⟨toProd, fromProd, h1, h2⟩, toProd.map_add⟩⟩⟩

private lemma exists_addEquiv_apply_eq_of_directSum_prod {κ₁ κ₂ : Type*} {p : ℕ} (hp : p.Prime)
    {x y : (⨁ _ : κ₁, ZMod p) × (⨁ _ : κ₂, ZMod (p ^ 2))}
    (hx : p • x ≠ 0) (hy : p • y ≠ 0) :
    ∃ α : ((⨁ _ : κ₁, ZMod p) × (⨁ _ : κ₂, ZMod (p ^ 2))) ≃+
      ((⨁ _ : κ₁, ZMod p) × (⨁ _ : κ₂, ZMod (p ^ 2))), α x = y := by
  classical
  let B₁ := ⨁ _ : κ₁, ZMod p; let B₂ := ⨁ _ : κ₂, ZMod (p ^ 2)
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Nontrivial (ZMod (p ^ 2)) := ZMod.nontrivial_iff.mpr (by have := hp.two_le; nlinarith)
  have hp2B₁ : ∀ w : B₁, p ^ 2 • w = 0 := fun w ↦ by
    rw [sq, mul_nsmul', DirectSum.nsmul_zmod_eq_zero]
  have hnorm : ∀ z : B₁ × B₂, p • z ≠ 0 → ∃ (i₀ : κ₂) (α : B₁ × B₂ ≃+ B₁ × B₂),
      α z = (0, DirectSum.of (fun _ : κ₂ ↦ ZMod (p ^ 2)) i₀ 1) := by
    rintro ⟨z₁, z₂⟩ hz
    have hz₂ : p • z₂ ≠ 0 := fun h0 ↦ hz (Prod.ext (DirectSum.nsmul_zmod_eq_zero p z₁) h0)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : κ₂, p • (z₂ i₀) ≠ 0 := by
      by_contra hno; push Not at hno; exact hz₂ (DFinsupp.ext fun i ↦ hno i)
    have hu : IsUnit (z₂ i₀) := by
      have hndvd : ¬ p ∣ (z₂ i₀).val := fun ⟨k, hk⟩ ↦ hi₀ <| by
        rw [← ZMod.natCast_zmod_val (z₂ i₀), nsmul_eq_mul, hk, ← Nat.cast_mul,
          ← mul_assoc, ← sq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime (z₂ i₀).val (p ^ 2)).mpr
        (Nat.Coprime.pow_right 2 (hp.coprime_iff_not_dvd.mpr hndvd).symm)
    rcases hu with ⟨u, hu_eq⟩
    let uinv : ZMod (p ^ 2) := ((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2))
    have huinv_mul : uinv * (u : ZMod (p ^ 2)) = 1 := by
      dsimp [uinv]; rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hmul_uinv : (u : ZMod (p ^ 2)) * uinv = 1 := by
      dsimp [uinv]; rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    let eval₀ : B₂ →+ ZMod (p ^ 2) :=
      { toFun := fun b ↦ uinv * b i₀, map_zero' := by simp,
        map_add' := fun a b ↦ by
          change uinv * (a + b) i₀ = uinv * a i₀ + uinv * b i₀; rw [DFinsupp.add_apply, mul_add] }
    let g : B₂ →+ B₁ := (AddCommGroup.zmodEvalHom hp2B₁ (-z₁)).comp eval₀
    have hgz₂ : g z₂ = -z₁ := by
      have hev : eval₀ z₂ = 1 := by change uinv * z₂ i₀ = 1; rw [← hu_eq, huinv_mul]
      simp [g, hev, AddCommGroup.zmodEvalHom_one]
    let σ₁ : B₁ × B₂ ≃+ B₁ × B₂ :=
      { toFun := fun q ↦ (q.1 + g q.2, q.2), invFun := fun q ↦ (q.1 - g q.2, q.2),
        left_inv := fun ⟨q₁, q₂⟩ ↦ Prod.ext (add_sub_cancel_right q₁ (g q₂)) rfl,
        right_inv := fun ⟨q₁, q₂⟩ ↦ Prod.ext (sub_add_cancel q₁ (g q₂)) rfl,
        map_add' := fun ⟨a₁, a₂⟩ ⟨c₁, c₂⟩ ↦ Prod.ext (by simp [map_add]; abel) rfl }
    let α₁ : B₂ ≃+ B₂ := DFinsupp.mapRange.addEquiv fun j ↦
      if j = i₀ then
        { toFun := fun c ↦ uinv * c, invFun := fun c ↦ (u : ZMod (p ^ 2)) * c,
          left_inv := fun c ↦ by dsimp; rw [← mul_assoc, hmul_uinv, one_mul],
          right_inv := fun c ↦ by dsimp; rw [← mul_assoc, huinv_mul, one_mul],
          map_add' := fun a b ↦ mul_add _ a b }
      else AddEquiv.refl _
    let y₂ : B₂ := α₁ z₂
    have hy₂_i₀ : y₂ i₀ = 1 := by
      dsimp [y₂, α₁]; rw [DFinsupp.mapRange.addEquiv_apply, DFinsupp.mapRange_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact show uinv * z₂ i₀ = 1 by rw [← hu_eq, huinv_mul]
    let φ : ZMod (p ^ 2) →+ B₂ :=
      { toFun := fun c ↦ ∑ j ∈ y₂.support.erase i₀,
          DirectSum.of (fun _ : κ₂ ↦ ZMod (p ^ 2)) j (c * y₂ j),
        map_zero' := by simp,
        map_add' := fun a b ↦ by simp [add_mul, Finset.sum_add_distrib] }
    have hφ_i₀ : ∀ c : ZMod (p ^ 2), (φ c) i₀ = 0 := fun c ↦ by
      change (∑ j ∈ y₂.support.erase i₀,
        DirectSum.of (fun _ : κ₂ ↦ ZMod (p ^ 2)) j (c * y₂ j)) i₀ = 0
      rw [DirectSum.sum_apply]
      exact Finset.sum_eq_zero fun j hj ↦
        DFinsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj).symm
    let α₂ : B₂ ≃+ B₂ :=
      { toFun := fun b ↦ b - φ (b i₀), invFun := fun b ↦ b + φ (b i₀),
        left_inv := fun b ↦ by
          change (b - φ (b i₀)) + φ ((b - φ (b i₀)) i₀) = b
          rw [DFinsupp.sub_apply, hφ_i₀, sub_zero, sub_add_cancel],
        right_inv := fun b ↦ by
          change (b + φ (b i₀)) - φ ((b + φ (b i₀)) i₀) = b
          rw [DFinsupp.add_apply, hφ_i₀, add_zero, add_sub_cancel_right],
        map_add' := fun a b ↦ by
          rw [DFinsupp.add_apply, map_add]; abel }
    have hα₂_y₂ : α₂ y₂ = DirectSum.of (fun _ : κ₂ ↦ ZMod (p ^ 2)) i₀ 1 := by
      change y₂ - φ (y₂ i₀) = DirectSum.of (fun _ : κ₂ ↦ ZMod (p ^ 2)) i₀ 1
      rw [hy₂_i₀]
      have hsum : y₂ = DirectSum.of (fun _ : κ₂ ↦ ZMod (p ^ 2)) i₀ 1 + φ 1 := by
        conv_lhs => rw [← DFinsupp.sum_single (f := y₂), DFinsupp.sum]
        rw [← Finset.add_sum_erase _ _
          (DFinsupp.mem_support_iff.mpr (by rw [hy₂_i₀]; exact one_ne_zero)), hy₂_i₀]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by simp; rfl
      rw [hsum, add_sub_cancel_right]
    refine ⟨i₀, σ₁.trans ((AddEquiv.refl B₁).prodCongr (α₁.trans α₂)), ?_⟩
    have hσ : σ₁ (z₁, z₂) = (0, z₂) := Prod.ext (by simp [σ₁, hgz₂]) rfl
    rw [AddEquiv.trans_apply, hσ]; exact Prod.ext rfl hα₂_y₂
  obtain ⟨i₀, αx, hαx⟩ := hnorm x hx; obtain ⟨j₀, αy, hαy⟩ := hnorm y hy
  let eSwap : B₂ ≃+ B₂ := (DirectSum.lequivCongrLeft ℤ (Equiv.swap i₀ j₀)).toAddEquiv
  have heSwap : eSwap (DirectSum.of (fun _ : κ₂ ↦ ZMod (p ^ 2)) i₀ 1) =
      DirectSum.of (fun _ : κ₂ ↦ ZMod (p ^ 2)) j₀ 1 := by
    ext k
    change (DirectSum.lequivCongrLeft ℤ (Equiv.swap i₀ j₀)
      (DirectSum.of (fun _ : κ₂ ↦ ZMod (p ^ 2)) i₀ 1)) k = _
    rw [DirectSum.lequivCongrLeft_apply]
    change (DirectSum.of (fun _ : κ₂ ↦ ZMod (p ^ 2)) i₀ 1) (Equiv.swap i₀ j₀ k) =
      (DirectSum.of (fun _ : κ₂ ↦ ZMod (p ^ 2)) j₀ 1) k
    by_cases hkj : k = j₀
    · subst hkj; simp [Equiv.swap_apply_right]
    · have hneq : i₀ ≠ Equiv.swap i₀ j₀ k := fun h ↦ hkj <| by
        have := congrArg (Equiv.swap i₀ j₀) h.symm
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      simp [DirectSum.of_eq_of_ne _ _ _ hneq.symm, DirectSum.of_eq_of_ne _ _ _ hkj]
  refine ⟨(αx.trans ((AddEquiv.refl B₁).prodCongr eSwap)).trans αy.symm, ?_⟩
  apply αy.injective
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.apply_symm_apply, hαx, hαy]
  exact Prod.ext rfl heSwap

/-- For a prime $p$, if a $p^2$-bounded group $G$ satisfies $pG \ne \{0\}$ and
`pGroupRank p G = pGroupRank p (nsmulSubgroup G p)`, then $G$ is an IC-group. -/
theorem isIC_of_prime_sq_nsmul_eq_zero_of_rank_eq {G : Type*} [AddCommGroup G] {p : ℕ}
    (hp : p.Prime) (hp2 : ∀ x : G, p ^ 2 • x = 0) (hpG_ne : ¬ ∀ x : G, p • x = 0)
    (hrank : pGroupRank p G = pGroupRank p (nsmulSubgroup G p)) :
    IsIC G := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have hnt : Nontrivial G := by
    push Not at hpG_ne; obtain ⟨x₀, hx₀⟩ := hpG_ne
    exact ⟨⟨x₀, 0, fun h ↦ hx₀ (by rw [h, smul_zero])⟩⟩
  obtain ⟨κ₁, κ₂, ⟨eG⟩⟩ := exists_addEquiv_prod_directSum_zmod_of_sq_eq_zero hp hp2
  let B₁ := ⨁ _ : κ₁, ZMod p; let B₂ := ⨁ _ : κ₂, ZMod (p ^ 2)
  have htrans : ∀ x y : G, p • x ≠ 0 → p • y ≠ 0 → ∃ α : G ≃+ G, α x = y := fun x y hx hy ↦ by
    have hx' : p • eG x ≠ 0 := fun h ↦ hx (eG.injective (by rw [map_nsmul, h, map_zero]))
    have hy' : p • eG y ≠ 0 := fun h ↦ hy (eG.injective (by rw [map_nsmul, h, map_zero]))
    obtain ⟨α, hα⟩ := exists_addEquiv_apply_eq_of_directSum_prod hp hx' hy'
    exact ⟨(eG.trans α).trans eG.symm, eG.injective (by simpa using hα)⟩
  have hchar_sandwich : ∀ C : AddSubgroup G, C.Characteristic → C ≠ ⊥ → C ≠ ⊤ →
      nsmulSubgroup G p ≤ C ∧ C ≤ AddCommGroup.pSocle G p := fun C hC hCb hCt ↦ by
    have hle_soc : C ≤ AddCommGroup.pSocle G p := by
      by_contra hno
      obtain ⟨u, huC, hpu⟩ : ∃ u ∈ C, p • u ≠ 0 := by
        by_contra hno2; push Not at hno2; exact hno hno2
      refine hCt (eq_top_iff.mpr fun x _ ↦ ?_)
      by_cases hpx : p • x = 0
      · obtain ⟨α, hα⟩ := htrans u (x + u) hpu (by rw [smul_add, hpx, zero_add]; exact hpu)
        have hxuC : x + u ∈ C := hα ▸ AddSubgroup.characteristic_iff_map_le.mp hC α ⟨u, huC, rfl⟩
        simpa using C.sub_mem hxuC huC
      · obtain ⟨α, hα⟩ := htrans u x hpu hpx
        exact hα ▸ AddSubgroup.characteristic_iff_map_le.mp hC α ⟨u, huC, rfl⟩
    refine ⟨?_, hle_soc⟩
    let C' : AddSubgroup (B₁ × B₂) := C.map eG.toAddMonoidHom
    have hC' : C'.Characteristic := characteristic_map_addEquiv eG hC
    have hC'soc : C' ≤ AddCommGroup.pSocle (B₁ × B₂) p := by
      rintro _ ⟨x, hx, rfl⟩; change p • eG x = 0
      rw [← map_nsmul, AddCommGroup.mem_pSocle_iff.mp (hle_soc hx), map_zero]
    have hpB_ne : ¬ ∀ z : B₁ × B₂, p • z = 0 := fun h ↦
      hpG_ne fun x ↦ eG.injective (by rw [map_nsmul, h (eG x), map_zero])
    push Not at hpB_ne; obtain ⟨⟨v₁, v₂⟩, hv⟩ := hpB_ne
    have hw0 : p • v₂ ≠ 0 := fun h0 ↦ hv (Prod.ext (DirectSum.nsmul_zmod_eq_zero p v₁) h0)
    have hpu_in : ∃ u₀ : B₁ × B₂, p • u₀ ≠ 0 ∧ p • u₀ ∈ C' := by
      obtain ⟨⟨b₁, b₂⟩, hbC', hb0⟩ := exists_mem_ne_zero_of_ne_bot (map_addEquiv_ne_bot eG hCb)
      have hb2_soc : b₂ ∈ AddCommGroup.pSocle B₂ p := congrArg Prod.snd (hC'soc hbC')
      by_cases hb10 : b₁ = 0
      · subst hb10
        obtain ⟨y₂, hy₂⟩ := (AddCommGroup.hasConstantSocleHeight_directSum_zmod_prime_pow κ₂ hp
          (by decide : 1 ≤ 2)).2 b₂ hb2_soc
        have hy₂' : p • y₂ = b₂ := by simpa using hy₂
        refine ⟨(0, y₂), ?_, (Prod.ext (smul_zero p) hy₂' : p • ((0 : B₁), y₂) = (0, b₂)) ▸ hbC'⟩
        simp only [Prod.smul_mk, smul_zero, ne_eq, Prod.mk_eq_zero, true_and]
        rw [hy₂']; exact fun h0 ↦ hb0 (Prod.ext rfl h0)
      · obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp hb10
        let ℓ : B₁ →+ ZMod p :=
          { toFun := fun z ↦ (b₁ i)⁻¹ * z i, map_zero' := by simp,
            map_add' := fun a b ↦ by
              change (b₁ i)⁻¹ * (a + b) i = (b₁ i)⁻¹ * a i + (b₁ i)⁻¹ * b i
              rw [DFinsupp.add_apply, mul_add] }
        have hw_soc : p • v₂ ∈ AddCommGroup.pSocle B₂ p := by
          change p • (p • v₂) = 0; rw [← mul_nsmul', ← sq, DirectSum.nsmul_zmod_eq_zero]
        let f : B₁ →+ B₂ := (AddCommGroup.pSocle B₂ p).subtype.comp
          ((AddCommGroup.zmodEvalHom (fun z : AddCommGroup.pSocle B₂ p ↦ Subtype.ext z.2)
            ⟨p • v₂, hw_soc⟩).comp ℓ)
        have hfb₁ : f b₁ = p • v₂ := by
          have hlb₁ : ℓ b₁ = 1 := inv_mul_cancel₀ hi
          dsimp [f]; rw [hlb₁, AddCommGroup.zmodEvalHom_one]
        let σ : B₁ × B₂ ≃+ B₁ × B₂ :=
          { toFun := fun q ↦ (q.1, q.2 + f q.1), invFun := fun q ↦ (q.1, q.2 - f q.1),
            left_inv := fun ⟨q₁, q₂⟩ ↦ Prod.ext rfl (add_sub_cancel_right q₂ (f q₁)),
            right_inv := fun ⟨q₁, q₂⟩ ↦ Prod.ext rfl (sub_add_cancel q₂ (f q₁)),
            map_add' := fun ⟨a₁, a₂⟩ ⟨c₁, c₂⟩ ↦ Prod.ext rfl (by simp [map_add]; abel) }
        have hdiff : σ.toAddMonoidHom (b₁, b₂) - (b₁, b₂) = (0, p • v₂) := by
          ext <;> simp [σ, hfb₁]
        have hsub := C'.sub_mem
          (AddSubgroup.characteristic_iff_map_le.mp hC' σ ⟨(b₁, b₂), hbC', rfl⟩) hbC'
        rw [hdiff] at hsub
        exact ⟨(0, v₂), by simp [hw0], by simpa [Prod.smul_mk] using hsub⟩
    obtain ⟨u₀, hpu₀, hpu₀C'⟩ := hpu_in
    have hns_le : nsmulSubgroup (B₁ × B₂) p ≤ C' := by
      rintro _ ⟨x, rfl⟩
      by_cases hpx : p • x = 0
      · change p • x ∈ C'; rw [hpx]; exact C'.zero_mem
      · obtain ⟨α, hα⟩ := exists_addEquiv_apply_eq_of_directSum_prod hp hpu₀ hpx
        have hmem := AddSubgroup.characteristic_iff_map_le.mp hC' α ⟨_, hpu₀C', rfl⟩
        change (nsmulAddMonoidHom p) x ∈ C'
        rw [nsmulAddMonoidHom_apply, ← hα]
        simpa [AddEquiv.coe_toAddMonoidHom, map_nsmul] using hmem
    rintro _ ⟨x, rfl⟩
    have hmem : eG (p • x) ∈ C' := by rw [map_nsmul]; exact hns_le ⟨eG x, rfl⟩
    rcases AddSubgroup.mem_map.mp hmem with ⟨y, hyC, hyx⟩
    change p • x ∈ C; rw [← eG.injective hyx]; exact hyC
  have hiso : ∀ C : AddSubgroup G, C.Characteristic → C ≠ ⊥ → C ≠ ⊤ →
      Nonempty (C ≃+ nsmulSubgroup G p) := fun C hC hCb hCt ↦ by
    obtain ⟨hle₁, hle₂⟩ := hchar_sandwich C hC hCb hCt
    have hr_eq : pGroupRank p C = pGroupRank p (nsmulSubgroup G p) :=
      le_antisymm ((pGroupRank_le_of_le hp hle₂).trans (by rw [pGroupRank_pSocle hp, hrank]))
        (pGroupRank_le_of_le hp hle₁)
    have hC_top : AddCommGroup.pSocle C p = ⊤ := eq_top_iff.mpr fun x _ ↦ Subtype.ext (hle₂ x.2)
    have hN_top : AddCommGroup.pSocle (nsmulSubgroup G p) p = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      rcases x.2 with ⟨g, hg⟩; change p • g = x.1 at hg
      apply Subtype.ext; change p • x.1 = 0; rw [← hg, ← mul_nsmul', ← sq]; exact hp2 g
    obtain ⟨eS⟩ :=
      (nonempty_pSocle_addEquiv_iff_pGroupRank_eq hp).mpr (congrArg Cardinal.lift hr_eq)
    exact ⟨(AddSubgroup.topEquiv.symm.trans (AddEquiv.addSubgroupCongr hC_top.symm)).trans
      (eS.trans ((AddEquiv.addSubgroupCongr hN_top).trans AddSubgroup.topEquiv))⟩
  refine ⟨hnt, fun C₁ C₂ hC₁ h1b h1t hC₂ h2b h2t ↦ ?_⟩
  obtain ⟨e1⟩ := hiso C₁ hC₁ h1b h1t; obtain ⟨e2⟩ := hiso C₂ hC₂ h2b h2t; exact ⟨e1.trans e2.symm⟩

/-- For a prime $p$, if a $p^2$-bounded group $G$ satisfies $pG \ne \{0\}$ and
`pGroupRank p G = pGroupRank p (nsmulSubgroup G p)`, then $G$ is an IFI-group. -/
theorem isIFI_of_prime_sq_nsmul_eq_zero_of_rank_eq {G : Type*} [AddCommGroup G] {p : ℕ}
    (hp : p.Prime) (hp2 : ∀ x : G, p ^ 2 • x = 0) (hpG_ne : ¬ ∀ x : G, p • x = 0)
    (hrank : pGroupRank p G = pGroupRank p (nsmulSubgroup G p)) :
    IsIFI G :=
  (isIC_of_prime_sq_nsmul_eq_zero_of_rank_eq hp hp2 hpG_ne hrank).isIFI

end BoundedExponentClassification


end Papers.arxiv_2307_16224
