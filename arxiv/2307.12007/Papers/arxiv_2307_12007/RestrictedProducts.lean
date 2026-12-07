module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham De, "Meromorphic Continuation Of
   Global Zeta Function For Number Fields", arXiv:2307.12007 (v3),
   https://arxiv.org/abs/2307.12007v3, DOI: https://doi.org/10.51483/IJPAMR.4.1.2024.109-125.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.Group.PontryaginDuality
public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Topology.Algebra.RestrictedProduct.Away.Decomposition
public import TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace

import Mathlib.Data.ZMod.Basic

/-!
# Restricted Direct Products and Their Character Duals

This module formalizes Sections 1.1 and 1.2 of Subham De, *Meromorphic Continuation Of Global
Zeta Function For Number Fields* (`arXiv:2307.12007v3`), in Lean with standard Lean axioms.

Given an index type `I`, a finite subset `I_inf : Finset I` of distinguished places, a family of
topological groups `G : I → Type*`, and subgroups `H : ∀ ν, Subgroup (G ν)` used at indices
`ν ∉ I_inf`, we model `RestrictedDirectProduct I_inf G H` directly on Mathlib's `RestrictedProduct`
relative to `refSubgroup I_inf H`, which equals `⊤` on `I_inf` and `H ν` outside `I_inf`.

## Main declarations

* `Papers.arxiv_2307_12007.refSubgroup`, `Papers.arxiv_2307_12007.RestrictedDirectProduct`,
  `Papers.arxiv_2307_12007.singleFactor`, `Papers.arxiv_2307_12007.stageSubgroup`,
  `Papers.arxiv_2307_12007.stageSubgroupEquiv`: restricted direct product away from `I_inf`,
  single-coordinate embeddings, and open stage subgroups
  $G_S \simeq \prod_{\nu \in S} G_\nu \times \prod_{\nu \notin S} H_\nu$.
* `Papers.arxiv_2307_12007.isTopologicalGroup_restrictedDirectProduct`,
  `Papers.arxiv_2307_12007.hasBasis_nhds_one`,
  `Papers.arxiv_2307_12007.not_isInducing_coe_restrictedDirectProduct`: topological group
  structure, neighborhood basis of `1`, and strict refinement over the product topology.
* `Papers.arxiv_2307_12007.locallyCompactSpace_restrictedDirectProduct`,
  `Papers.arxiv_2307_12007.isCompact_closure_iff_exists_compact_box`,
  `Papers.arxiv_2307_12007.isCompact_closure_subgroup_iff_exists_compact_box`: local compactness
  and compact-closure characterization via restricted compact coordinate boxes.
* `Papers.arxiv_2307_12007.GroupCharacter`,
  `Papers.arxiv_2307_12007.eventually_character_eq_one_on_subgroup`,
  `Papers.arxiv_2307_12007.eventually_character_singleFactor_eq_one`,
  `Papers.arxiv_2307_12007.character_eq_finprod_singleFactor`,
  `Papers.arxiv_2307_12007.restrictedCharacter`: continuous $\mathbb{C}^\times$-characters,
  eventual triviality on $H_\nu$, finite-product evaluation $\chi(y) = \prod_\nu \chi(y_\nu)$, and
  assembly of local characters trivial on cofinitely many $H_\nu$.
* `Papers.arxiv_2307_12007.charAnnihilator`,
  `Papers.arxiv_2307_12007.groupCharacterRestrictedMulEquiv`,
  `Papers.arxiv_2307_12007.groupCharacterRestrictedEquiv`,
  `Papers.arxiv_2307_12007.pontryaginDualRestrictedEquiv`: annihilator subgroups $K(G_\nu, H_\nu)$
  and topological group isomorphisms for both $\mathbb{C}^\times$-characters and $\widehat{G}$.
* `Papers.arxiv_2307_12007.not_mul_mem_infinite_mem_bot`,
  `Papers.arxiv_2307_12007.not_mem_nhds_one_of_infinite_eq_subgroup`,
  `Papers.arxiv_2307_12007.exists_infinite_eq_subgroup_not_isCompact_closure`,
  `Papers.arxiv_2307_12007.exists_infinite_trivial_on_subgroup_no_character_extension`:
  counterexamples witnessing why `"for infinitely many \nu"` must be read as `"for all but
  finitely many \nu"`.

## Source correspondence

* Section 1.1 (`arXiv:2307.12007v3`, lines 156–176): Definition 1.1.1 (eq. (1.1)) →
  `RestrictedDirectProduct`, `refSubgroup`, `stageSubgroup`, `stageSubgroupEquiv`; Remark 1.1.1 →
  `isTopologicalGroup_restrictedDirectProduct`, `hasBasis_nhds_one`,
  `not_isInducing_coe_restrictedDirectProduct`; Proposition 1.1.2 →
  `locallyCompactSpace_restrictedDirectProduct`, `isCompact_closure_iff_exists_compact_box`,
  `isCompact_closure_subgroup_iff_exists_compact_box`.
* Section 1.2 (`arXiv:2307.12007v3`, lines 178–205): Definition 1.2.1 → `GroupCharacter`;
  Lemma 1.2.1 → `eventually_character_eq_one_on_subgroup`,
  `eventually_character_singleFactor_eq_one`, `character_eq_finprod_singleFactor`; Lemma 1.2.2 →
  `restrictedCharacter`, `restrictedCharacter_apply`, `restrictedCharacter_singleFactor`;
  Theorem 1.2.3 (eq. (1.3), lines 195–204) → `charAnnihilator`,
  `groupCharacterRestrictedMulEquiv`, `groupCharacterRestrictedEquiv`,
  `pontryaginDualRestrictedEquiv`.

## Formalization notes

* In `arXiv:2307.12007v3`, Definition 1.1.1 (line 161), Remark 1.1.1 (line 166), Proposition 1.1.2
  (line 173), Lemma 1.2.1 (line 185), and Lemma 1.2.2 (line 192) write `"for infinitely
  many \nu"` where standard restricted-product conditions require `"for all but finitely many \nu"`
  (`Filter.cofinite`; note that Lemma 1.2.1 line 185 itself states `"all but finitely many
  H_\nu"` in the preceding sentence). Section 6 records concrete counterexamples on locally compact
  Hausdorff groups with compact open subgroups showing that literal `"infinitely many"` fails
  multiplicative closure, neighborhood-basis membership, compact closure, and character assembly;
  all main results are formalized with `∀ᶠ ν in Filter.cofinite`.
* In Lemma 1.2.2 (line 192), `$\chi \in \mathrm{Hom}_{cont.}(G_\nu, \mathbb{C}^*)$` has a stray
  subscript `$\nu$`; `restrictedCharacter` has domain $G$, the restricted direct product.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped Pointwise RestrictedProduct Topology

namespace Papers.arxiv_2307_12007

/-! ### Section 1: Reference Subgroups, Restricted Direct Products, and Stage Subgroups -/

section Basic

variable {I : Type*} (I_inf : Finset I) {G : I → Type*} [∀ ν, Group (G ν)]
  (H : ∀ ν, Subgroup (G ν))

/-- Reference subgroup family associated to a finite exceptional index set `I_inf` and local
subgroups `H`: equals `⊤` at `ν ∈ I_inf` and `H ν` at `ν ∉ I_inf`. -/
@[expose, nolint defsWithUnderscore] def refSubgroup (ν : I) : Subgroup (G ν) :=
  @ite _ (ν ∈ I_inf) (Classical.propDecidable _) ⊤ (H ν)

lemma refSubgroup_def (ν : I) :
    refSubgroup I_inf H ν = @ite _ (ν ∈ I_inf) (Classical.propDecidable _) ⊤ (H ν) := rfl

@[simp, grind =]
theorem refSubgroup_of_mem {ν : I} (hν : ν ∈ I_inf) : refSubgroup I_inf H ν = ⊤ := by
  dsimp [refSubgroup]; split_ifs; rfl

@[simp, grind =]
theorem refSubgroup_of_notMem {ν : I} (hν : ν ∉ I_inf) : refSubgroup I_inf H ν = H ν := by
  dsimp [refSubgroup]; split_ifs; rfl

@[simp, grind =]
theorem mem_refSubgroup_iff {ν : I} {g : G ν} :
    g ∈ refSubgroup I_inf H ν ↔ (ν ∉ I_inf → g ∈ H ν) := by
  by_cases hν : ν ∈ I_inf <;> simp [hν]

theorem eventually_mem_refSubgroup_iff {x : ∀ ν, G ν} :
    (∀ᶠ ν in cofinite, x ν ∈ refSubgroup I_inf H ν) ↔
      ∀ᶠ ν in cofinite, ν ∉ I_inf → x ν ∈ H ν := by simp only [mem_refSubgroup_iff]

/-- Since `I_inf` is finite, cofinite membership in `refSubgroup I_inf H` is equivalent to cofinite
membership in `H`. -/
theorem eventually_mem_refSubgroup_iff_eventually_mem {x : ∀ ν, G ν} :
    (∀ᶠ ν in cofinite, x ν ∈ refSubgroup I_inf H ν) ↔ ∀ᶠ ν in cofinite, x ν ∈ H ν := by
  rw [eventually_mem_refSubgroup_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hν _ ↦ hν⟩
  filter_upwards [h, I_inf.finite_toSet.compl_mem_cofinite] with ν h₁ h₂ using h₁ h₂

variable (G) in
/-- The **restricted direct product** $\prod'_{\nu \in I} G_\nu$ of a family of groups `G` with
respect to subgroups `H ν` away from a finite index set `I_inf`, modeled on Mathlib's
`RestrictedProduct` over `Filter.cofinite`. -/
@[nolint defsWithUnderscore]
abbrev RestrictedDirectProduct : Type _ := Πʳ ν, [G ν, (refSubgroup I_inf H ν : Set (G ν))]

/-- Coordinatewise characterization of the range of `RestrictedDirectProduct` inside `∀ ν, G ν`. -/
theorem range_coe_restrictedDirectProduct :
    Set.range ((↑) : RestrictedDirectProduct I_inf G H → ∀ ν, G ν) =
      {x | ∀ᶠ ν in cofinite, ν ∉ I_inf → x ν ∈ H ν} := by
  ext x; simp [RestrictedProduct.range_coe]

/-- Openness of all reference subgroups `refSubgroup I_inf H ν` from openness away from `I_inf`. -/
theorem isOpen_refSubgroup [∀ ν, TopologicalSpace (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν))) (ν : I) :
    IsOpen (refSubgroup I_inf H ν : Set (G ν)) := by
  by_cases hν : ν ∈ I_inf; · simp [hν]
  simpa [hν] using hOpen ν hν

/-- Cofinite compactness of `refSubgroup I_inf H ν` from compactness away from `I_inf`. -/
theorem eventually_isCompact_refSubgroup [∀ ν, TopologicalSpace (G ν)]
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν))) :
    ∀ᶠ ν in cofinite, IsCompact (refSubgroup I_inf H ν : Set (G ν)) := by
  filter_upwards [I_inf.finite_toSet.compl_mem_cofinite] with ν hν
  simpa [Set.mem_compl_iff, Finset.mem_coe, refSubgroup_of_notMem I_inf H hν] using hCompact ν hν

/-- Continuous monoid homomorphism embedding a single coordinate factor `G ν` into
`RestrictedDirectProduct I_inf G H`, without requiring a `DecidableEq I` parameter. -/
@[nolint defsWithUnderscore] def singleFactor [∀ ν, TopologicalSpace (G ν)] (ν : I) :
    G ν →ₜ* RestrictedDirectProduct I_inf G H :=
  let _ : DecidableEq I := Classical.decEq I
  { RestrictedProduct.mulSingleMonoidHom (refSubgroup I_inf H) ν with
    continuous_toFun := by
      exact TauCeti.continuous_restrictedProduct_mulSingle (refSubgroup I_inf H) ν }

lemma singleFactor_def [∀ ν, TopologicalSpace (G ν)] (ν : I) (g : G ν) :
    singleFactor I_inf H ν g =
      @RestrictedProduct.mulSingle I _ G _ (refSubgroup I_inf H) (Classical.decEq I) _ _ ν g := by
  rfl

@[simp, grind =]
theorem singleFactor_apply_same [∀ ν, TopologicalSpace (G ν)] (ν : I) (g : G ν) :
    singleFactor I_inf H ν g ν = g :=
  @RestrictedProduct.mulSingle_eq_same I _ G _ (refSubgroup I_inf H) (Classical.decEq I) _ _ ν g

theorem singleFactor_apply_of_ne [∀ ν, TopologicalSpace (G ν)] {ν μ : I} (g : G ν) (h : μ ≠ ν) :
    singleFactor I_inf H ν g μ = 1 :=
  @RestrictedProduct.mulSingle_eq_of_ne I _ G _ (refSubgroup I_inf H) (Classical.decEq I) _ _
    ν μ g h

theorem singleFactor_eq_mulSingle [DecidableEq I] [∀ ν, TopologicalSpace (G ν)] (ν : I) (g : G ν) :
    singleFactor I_inf H ν g = RestrictedProduct.mulSingle (refSubgroup I_inf H) ν g := by
  change @RestrictedProduct.mulSingle I _ G _ (refSubgroup I_inf H) (Classical.decEq I) _ _ ν g = _
  rw [Subsingleton.elim (Classical.decEq I) ‹DecidableEq I›]

/-- The finite-stage subgroup $G_S \le \prod'_\nu G_\nu$ indexed by `S : Finset I`, consisting of
elements whose coordinates outside `S` lie in `refSubgroup I_inf H ν` (and hence in `H ν` whenever
`I_inf ⊆ S`). -/
@[expose, nolint defsWithUnderscore]
def stageSubgroup (S : Finset I) : Subgroup (RestrictedDirectProduct I_inf G H) where
  carrier := {x | ∀ ν ∉ S, x ν ∈ refSubgroup I_inf H ν}
  one_mem' := by exact fun _ _ ↦ one_mem _
  mul_mem' := by exact fun hx hy ν hν ↦ mul_mem (hx ν hν) (hy ν hν)
  inv_mem' := by exact fun hx ν hν ↦ inv_mem (hx ν hν)

lemma stageSubgroup_def (S : Finset I) :
    (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H)) =
      {x | ∀ ν ∉ S, x ν ∈ refSubgroup I_inf H ν} := rfl

@[simp, grind =]
theorem mem_stageSubgroup_iff {S : Finset I} {x : RestrictedDirectProduct I_inf G H} :
    x ∈ stageSubgroup I_inf H S ↔ ∀ ν ∉ S, x ν ∈ refSubgroup I_inf H ν := Iff.rfl

/-- When `I_inf ⊆ S`, an element belongs to `stageSubgroup I_inf H S` if and only if its coordinate
at every `ν ∉ S` lies in `H ν`. -/
theorem mem_stageSubgroup_iff_of_subset {S : Finset I} (hS : I_inf ⊆ S)
    {x : RestrictedDirectProduct I_inf G H} :
    x ∈ stageSubgroup I_inf H S ↔ ∀ ν ∉ S, x ν ∈ H ν := by
  refine ⟨fun hx ν hν ↦ ?_, fun hx ν hν ↦ ?_⟩ <;>
    simpa [show ν ∉ I_inf from fun hm ↦ hν (hS hm)] using hx ν hν

/-- Inclusion of finite index sets induces inclusion of stage subgroups. -/
theorem stageSubgroup_mono {S T : Finset I} (hST : S ⊆ T) :
    stageSubgroup I_inf H S ≤ stageSubgroup I_inf H T :=
  fun _ hx ν hν ↦ hx ν (fun hS ↦ hν (hST hS))

/-- Every finite-stage subgroup `stageSubgroup I_inf H S` is open in the restricted direct product
whenever the local subgroups `H ν` (`ν ∉ I_inf`) are open. -/
theorem isOpen_stageSubgroup [∀ ν, TopologicalSpace (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν))) (S : Finset I) :
    IsOpen (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H)) := by
  let V : ∀ ν, Subgroup (G ν) := fun ν ↦
    @ite _ (ν ∈ S) (Classical.propDecidable _) ⊤ (refSubgroup I_inf H ν)
  have hV_open : ∀ ν, IsOpen (V ν : Set (G ν)) := fun ν ↦ by
    dsimp [V]; split_ifs; exacts [isOpen_univ, isOpen_refSubgroup I_inf H hOpen ν]
  have hle : ∀ᶠ ν in cofinite, refSubgroup I_inf H ν ≤ V ν :=
    .of_forall fun ν _ hg ↦ by dsimp [V]; split_ifs; exacts [trivial, hg]
  have heq : (stageSubgroup I_inf H S : Set (RestrictedDirectProduct I_inf G H)) =
      (TauCeti.integralSubgroupOf (refSubgroup I_inf H) V :
        Set (RestrictedDirectProduct I_inf G H)) := by
    ext x; simp only [SetLike.mem_coe, mem_stageSubgroup_iff, TauCeti.mem_integralSubgroupOf]
    refine ⟨fun hx ν ↦ ?_, fun hx ν hν ↦ ?_⟩
    · dsimp [V]; split_ifs with hν; exacts [trivial, hx ν hν]
    · have h := hx ν; dsimp [V] at h; split_ifs at h; exact h
  rw [heq]
  exact TauCeti.isOpen_integralSubgroupOf_of_eventually_le (refSubgroup I_inf H) V hV_open hle

/-- Auxiliary coordinate map assembling `(∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)` into `∀ ν, G ν`
without requiring `DecidableEq I`. -/
@[nolint defsWithUnderscore] def stageInvCoord {S : Finset I}
    (p : (∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)) (ν : I) : G ν :=
  @dite _ (ν ∈ S) (Classical.propDecidable _) (fun hν ↦ p.1 ⟨ν, hν⟩) (fun hν ↦ (p.2 ⟨ν, hν⟩).1)

private lemma stageInvCoord_of_mem {S : Finset I}
    (p : (∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)) {ν : I} (hν : ν ∈ S) :
    stageInvCoord H p ν = p.1 ⟨ν, hν⟩ := by
  dsimp [stageInvCoord]; split_ifs; rfl

private lemma stageInvCoord_of_notMem {S : Finset I}
    (p : (∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)) {ν : I} (hν : ν ∉ S) :
    stageInvCoord H p ν = (p.2 ⟨ν, hν⟩).1 := by
  dsimp [stageInvCoord]; split_ifs; rfl

/-- Canonical topological group isomorphism
$G_S \simeq \prod_{\nu \in S} G_\nu \times \prod_{\nu \notin S} H_\nu$ for any finite set of
indices `S` containing `I_inf`. -/
@[nolint defsWithUnderscore]
def stageSubgroupEquiv [∀ ν, TopologicalSpace (G ν)] (S : Finset I) (hS : I_inf ⊆ S) :
    stageSubgroup I_inf H S ≃ₜ* ((∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν)) where
  toFun x := (fun ν ↦ x.1 ν.1, fun ν ↦ ⟨x.1 ν.1, by
    exact (mem_stageSubgroup_iff_of_subset I_inf H hS).mp x.2 ν.1 ν.2⟩)
  invFun p := ⟨⟨stageInvCoord H p, by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with ν hν
    have hνS : ν ∉ S := by simpa using hν
    rw [stageInvCoord_of_notMem H p hνS]
    exact (mem_refSubgroup_iff I_inf H).mpr fun _ ↦ (p.2 ⟨ν, hνS⟩).2⟩, by
    intro ν hν
    change stageInvCoord H p ν ∈ refSubgroup I_inf H ν
    rw [stageInvCoord_of_notMem H p hν]
    exact (mem_refSubgroup_iff I_inf H).mpr fun _ ↦ (p.2 ⟨ν, hν⟩).2⟩
  left_inv := by
    intro x; ext ν
    by_cases hν : ν ∈ S
    · exact stageInvCoord_of_mem H _ hν
    · exact stageInvCoord_of_notMem H _ hν
  right_inv := by
    intro p
    refine Prod.ext (funext fun ν ↦ stageInvCoord_of_mem H p ν.2)
      (funext fun ν ↦ Subtype.ext (stageInvCoord_of_notMem H p ν.2))
  map_mul' := by
    exact fun _ _ ↦ Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ Subtype.ext rfl)
  continuous_toFun := by
    exact (continuous_pi fun ν ↦ (RestrictedProduct.continuous_eval ν.1).comp
      continuous_subtype_val).prodMk (continuous_pi fun ν ↦
        ((RestrictedProduct.continuous_eval ν.1).comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := by
    let T : Set I := (S : Set I)ᶜ
    have hT : (cofinite : Filter I) ≤ 𝓟 T :=
      le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite
    let B : ∀ ν, Set (G ν) := fun ν ↦ (refSubgroup I_inf H ν : Set (G ν))
    have hnotI : ∀ ν : {ν // ν ∉ S}, ν.1 ∉ I_inf := fun ν hm ↦ ν.2 (hS hm)
    let stageMap : (∀ ν : S, G ν) × (∀ ν : {ν // ν ∉ S}, H ν) → Πʳ ν, [G ν, B ν]_[𝓟 T] :=
      fun p ↦ ⟨stageInvCoord H p, eventually_principal.mpr fun ν hνT ↦ by
        have hνS : ν ∉ S := by simpa [T] using hνT
        dsimp only [B]
        rw [stageInvCoord_of_notMem H p hνS, refSubgroup_of_notMem I_inf H (hnotI ⟨ν, hνS⟩)]
        exact (p.2 ⟨ν, hνS⟩).2⟩
    have hstage_cont : Continuous stageMap := by
      rw [RestrictedProduct.continuous_rng_of_principal]
      refine continuous_pi fun ν ↦ ?_
      change Continuous (fun p ↦ stageInvCoord H p ν)
      by_cases hν : ν ∈ S
      · simp_rw [stageInvCoord_of_mem H _ hν]
        exact (continuous_apply (⟨ν, hν⟩ : S)).comp continuous_fst
      · simp_rw [stageInvCoord_of_notMem H _ hν]
        exact continuous_subtype_val.comp
          ((continuous_apply (⟨ν, hν⟩ : {μ // μ ∉ S})).comp continuous_snd)
    exact ((RestrictedProduct.continuous_inclusion hT).comp hstage_cont).subtype_mk _

@[simp, grind =]
theorem stageSubgroupEquiv_apply_fst [∀ ν, TopologicalSpace (G ν)]
    (S : Finset I) (hS : I_inf ⊆ S) (x : stageSubgroup I_inf H S) (ν : S) :
    (stageSubgroupEquiv I_inf H S hS x).1 ν = x.1 ν.1 := by
  rfl

@[simp, grind =]
theorem stageSubgroupEquiv_apply_snd_coe [∀ ν, TopologicalSpace (G ν)]
    (S : Finset I) (hS : I_inf ⊆ S) (x : stageSubgroup I_inf H S) (ν : {ν // ν ∉ S}) :
    ((stageSubgroupEquiv I_inf H S hS x).2 ν : G ν.1) = x.1 ν.1 := by
  rfl

end Basic

/-! ### Section 2: Topological Group Structure and Identity Neighborhood Basis -/

section Topology

variable {I : Type*} (I_inf : Finset I) {G : I → Type*} [∀ ν, Group (G ν)]
  [∀ ν, TopologicalSpace (G ν)] (H : ∀ ν, Subgroup (G ν))

/-- When the reference subgroups `H ν` (`ν ∉ I_inf`) are open and every `G ν` is a topological
group, `RestrictedDirectProduct I_inf G H` is a topological group. -/
theorem isTopologicalGroup_restrictedDirectProduct [∀ ν, IsTopologicalGroup (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν))) :
    IsTopologicalGroup (RestrictedDirectProduct I_inf G H) := by
  let _ : Fact (∀ ν, IsOpen (refSubgroup I_inf H ν : Set (G ν))) :=
    ⟨isOpen_refSubgroup I_inf H hOpen⟩
  infer_instance

/-- **Identity neighborhood basis of a restricted direct product**: when `H ν` is open for all
`ν ∉ I_inf`, the neighborhoods of `1` in `RestrictedDirectProduct I_inf G H` admit a basis of
restricted product boxes `{x | ∀ ν, x ν ∈ N ν}` where `N ν ∈ 𝓝 1` for every `ν` and `N ν = H ν`
for all but finitely many `ν`. -/
theorem hasBasis_nhds_one (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν))) :
    (𝓝 (1 : RestrictedDirectProduct I_inf G H)).HasBasis
      (fun N : ∀ ν, Set (G ν) ↦
        (∀ ν, N ν ∈ 𝓝 (1 : G ν)) ∧ (∀ᶠ ν in cofinite, N ν = (H ν : Set (G ν))))
      (fun N ↦ {x : RestrictedDirectProduct I_inf G H | ∀ ν, x ν ∈ N ν}) := by
  classical
  let B : ∀ ν, Set (G ν) := fun ν ↦ (refSubgroup I_inf H ν : Set (G ν))
  have hBopen : ∀ ν, IsOpen (B ν) := isOpen_refSubgroup I_inf H hOpen
  rw [Filter.hasBasis_iff]
  intro U; constructor
  · intro hU
    let x₀ : ∀ ν, B ν := fun ν ↦ ⟨1, one_mem (refSubgroup I_inf H ν)⟩
    have hx₀ : RestrictedProduct.structureMap G B cofinite x₀ = 1 := by ext ν; rfl
    rw [← hx₀, RestrictedProduct.nhds_eq_map_structureMap hBopen x₀, Filter.mem_map,
      nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨F, M, hM, hFM⟩ := hU
    let N : ∀ ν, Set (G ν) := fun ν ↦ if ν ∈ F then Subtype.val '' M ν else B ν
    refine ⟨N, ⟨fun ν ↦ ?_, ?_⟩, fun x hx ↦ ?_⟩
    · dsimp [N]; split_ifs
      · exact (hBopen ν).isOpenEmbedding_subtypeVal.image_mem_nhds.mpr (hM ν)
      · exact (hBopen ν).mem_nhds (one_mem (refSubgroup I_inf H ν))
    · filter_upwards [F.finite_toSet.compl_mem_cofinite,
        I_inf.finite_toSet.compl_mem_cofinite] with ν hνF hνI
      have hnotF : ν ∉ F := by simpa using hνF
      have hnotI : ν ∉ I_inf := by simpa using hνI
      simp [N, hnotF, B, hnotI]
    · have hxB : ∀ ν, x ν ∈ B ν := fun ν ↦ by
        have h := hx ν; dsimp [N] at h; split_ifs at h
        · rcases h with ⟨y, _, hy⟩; exact hy ▸ y.2
        · exact h
      let y : ∀ ν, B ν := fun ν ↦ ⟨x ν, hxB ν⟩
      have hyM : y ∈ Set.pi (F : Set I) M := fun ν hνF ↦ by
        have h := hx ν; dsimp [N] at h
        have hνF' : ν ∈ F := Finset.mem_coe.mp hνF
        split_ifs at h; rcases h with ⟨z, hz, hzx⟩
        have hzy : z = y ν := Subtype.ext hzx
        exact hzy ▸ hz
      have hxy : RestrictedProduct.structureMap G B cofinite y = x := by ext ν; rfl
      exact hxy ▸ hFM hyM
  · rintro ⟨N, ⟨hN1, hNcof⟩, hNU⟩
    let T : Set I := {ν | ν ∉ I_inf ∧ N ν = (H ν : Set (G ν))}
    have hT : (cofinite : Filter I) ≤ 𝓟 T := by
      rw [le_principal_iff]
      filter_upwards [I_inf.finite_toSet.compl_mem_cofinite, hNcof] with ν h₁ h₂ using ⟨h₁, h₂⟩
    have hTfin : Tᶜ.Finite := mem_cofinite.mp (le_principal_iff.mp hT)
    refine Filter.mem_of_superset ?_ hNU
    have h1 : RestrictedProduct.inclusion G B hT 1 =
        (1 : RestrictedDirectProduct I_inf G H) := by ext ν; rfl
    rw [← h1, RestrictedProduct.nhds_eq_map_inclusion hBopen hT 1, Filter.mem_map]
    have hpre : ((↑) : Πʳ ν, [G ν, B ν]_[𝓟 T] → ∀ ν, G ν) ⁻¹' Set.pi Tᶜ N ∈
        𝓝 (1 : Πʳ ν, [G ν, B ν]_[𝓟 T]) :=
      RestrictedProduct.continuous_coe.continuousAt.preimage_mem_nhds
        (set_pi_mem_nhds hTfin fun ν _ ↦ hN1 ν)
    refine Filter.mem_of_superset hpre fun y hy ν ↦ ?_
    by_cases hνT : ν ∈ T
    · have hBT : B ν = N ν := by simp only [B, refSubgroup_of_notMem I_inf H hνT.1, hνT.2]
      exact hBT ▸ y.2 hνT
    · exact hy ν hνT

/-- The restricted direct product topology does not coincide with the subspace topology induced
from the Cartesian product `∀ ν, G ν` in general: on `I = ℕ`, `I_inf = ∅`,
`G n = Multiplicative ℤ`, and `H n = ⊥`, the canonical coercion to `∀ n, Multiplicative ℤ` is not
topologically inducing. -/
theorem not_isInducing_coe_restrictedDirectProduct :
    ¬ IsInducing ((↑) : RestrictedDirectProduct (∅ : Finset ℕ)
      (fun _ : ℕ ↦ Multiplicative ℤ) (fun _ ↦ ⊥) → ∀ _ : ℕ, Multiplicative ℤ) := by
  let H₀ : ∀ _ : ℕ, Subgroup (Multiplicative ℤ) := fun _ ↦ ⊥
  have href : refSubgroup (∅ : Finset ℕ) H₀ = H₀ := by ext n x; simp [H₀]
  have hinf : {n : ℕ | Nontrivial (Multiplicative ℤ)}.Infinite :=
    (Set.infinite_univ (α := ℕ)).mono fun _ _ ↦ inferInstance
  change ¬ IsInducing ((↑) : Πʳ n, [Multiplicative ℤ,
    (refSubgroup (∅ : Finset ℕ) H₀ n : Set (Multiplicative ℤ))] →
      ∀ _ : ℕ, Multiplicative ℤ)
  rw [href]; exact TauCeti.not_isInducing_coe_bot hinf

end Topology

/-! ### Section 3: Local Compactness and Compact Closure Criterion -/

section LocallyCompact

variable {I : Type*} (I_inf : Finset I) {G : I → Type*} [∀ ν, Group (G ν)]
  [∀ ν, TopologicalSpace (G ν)] (H : ∀ ν, Subgroup (G ν))

/-- If every `G ν` is a locally compact topological group and every `H ν` (`ν ∉ I_inf`) is compact
and open, then `RestrictedDirectProduct I_inf G H` is locally compact. -/
theorem locallyCompactSpace_restrictedDirectProduct [∀ ν, IsTopologicalGroup (G ν)]
    [∀ ν, LocallyCompactSpace (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν))) :
    LocallyCompactSpace (RestrictedDirectProduct I_inf G H) := by
  let _ : Fact (∀ ν, IsOpen (refSubgroup I_inf H ν : Set (G ν))) :=
    ⟨isOpen_refSubgroup I_inf H hOpen⟩
  exact RestrictedProduct.locallyCompactSpace_of_group G
    (eventually_isCompact_refSubgroup I_inf H hCompact)

/-- Every restricted coordinate box `{x | ∀ ν, x ν ∈ K ν}` with `K ν` compact for all `ν` and
`K ν = H ν` for cofinitely many `ν` is compact in `RestrictedDirectProduct I_inf G H`. -/
theorem isCompact_restrictedBox {K : ∀ ν, Set (G ν)} (hK : ∀ ν, IsCompact (K ν))
    (hKcof : ∀ᶠ ν in cofinite, K ν = (H ν : Set (G ν))) :
    IsCompact {x : RestrictedDirectProduct I_inf G H | ∀ ν, x ν ∈ K ν} := by
  let B : ∀ ν, Set (G ν) := fun ν ↦ (refSubgroup I_inf H ν : Set (G ν))
  let S₀ : Set I := {ν | ν ∉ I_inf ∧ K ν = (H ν : Set (G ν))}
  have hS₀ : (cofinite : Filter I) ≤ 𝓟 S₀ := by
    rw [le_principal_iff]
    filter_upwards [I_inf.finite_toSet.compl_mem_cofinite, hKcof] with ν h₁ h₂ using ⟨h₁, h₂⟩
  let Q : Set (∀ ν, G ν) := Set.univ.pi K
  have hQ_sub : Q ⊆ Set.range ((↑) : Πʳ ν, [G ν, B ν]_[𝓟 S₀] → ∀ ν, G ν) := by
    rw [RestrictedProduct.range_coe_principal]; intro z hz ν hνS
    have hBK : B ν = K ν := by simp only [B, refSubgroup_of_notMem I_inf H hνS.1, hνS.2]
    exact hBK.symm ▸ hz ν trivial
  have hpre : IsCompact (((↑) : Πʳ ν, [G ν, B ν]_[𝓟 S₀] → ∀ ν, G ν) ⁻¹' Q) :=
    RestrictedProduct.isEmbedding_coe_of_principal.isCompact_preimage' (isCompact_univ_pi hK)
      hQ_sub
  convert hpre.image (RestrictedProduct.continuous_inclusion hS₀) using 1
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Q, Set.mem_univ_pi]
  refine ⟨fun hx ↦ ⟨⟨x.1, eventually_principal.mpr fun ν hνS ↦ ?_⟩, hx, rfl⟩, ?_⟩
  · simp only [B, refSubgroup_of_notMem I_inf H hνS.1, ← hνS.2]; exact hx ν
  · rintro ⟨y, hy, rfl⟩ ν; exact hy ν

/-- **Compact closure criterion for subsets of a restricted direct product**: when every `G ν` is a
topological group and `H ν` is compact and open for all `ν ∉ I_inf`, a subset
`Y ⊆ RestrictedDirectProduct I_inf G H` has compact closure if and only if `Y` is contained in a
product box `{x | ∀ ν, x ν ∈ K ν}` of compact sets `K ν ⊆ G ν` satisfying `K ν = H ν` for all but
finitely many `ν`. -/
theorem isCompact_closure_iff_exists_compact_box [∀ ν, IsTopologicalGroup (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (Y : Set (RestrictedDirectProduct I_inf G H)) :
    IsCompact (closure Y) ↔
      ∃ K : ∀ ν, Set (G ν), (∀ ν, IsCompact (K ν)) ∧
        (∀ᶠ ν in cofinite, K ν = (H ν : Set (G ν))) ∧
        Y ⊆ {x | ∀ ν, x ν ∈ K ν} := by
  classical
  let B : ∀ ν, Set (G ν) := fun ν ↦ (refSubgroup I_inf H ν : Set (G ν))
  have hBopen : ∀ ν, IsOpen (B ν) := isOpen_refSubgroup I_inf H hOpen
  have _ : IsTopologicalGroup (RestrictedDirectProduct I_inf G H) :=
    isTopologicalGroup_restrictedDirectProduct I_inf H hOpen
  constructor
  · intro hY
    let idx := {S : Set I // (cofinite : Filter I) ≤ 𝓟 S}
    let U : idx → Set (RestrictedDirectProduct I_inf G H) :=
      fun S ↦ Set.range (RestrictedProduct.inclusion G B S.2)
    have hU_open : ∀ S : idx, IsOpen (U S) :=
      fun S ↦ (RestrictedProduct.isOpenEmbedding_inclusion_principal hBopen S.2).isOpen_range
    have hcov : closure Y ⊆ ⋃ S : idx, U S := fun x _ ↦ by
      let Sx : idx := ⟨{ν | x ν ∈ B ν}, le_principal_iff.mpr x.2⟩
      refine Set.mem_iUnion.mpr ⟨Sx, ?_⟩
      dsimp only [U]
      rw [RestrictedProduct.range_inclusion]
      exact eventually_principal.mpr fun _ h ↦ h
    obtain ⟨F, hF⟩ := hY.elim_finite_subcover U hU_open hcov
    let S₀ : Set I := (⋂ S ∈ F, S.1) \ (I_inf : Set I)
    have hS₀_cof : S₀ ∈ (cofinite : Filter I) := by
      refine Filter.inter_mem ?_ I_inf.finite_toSet.compl_mem_cofinite
      rw [Filter.biInter_finset_mem]
      exact fun S _ ↦ le_principal_iff.mp S.2
    have hxS₀ : ∀ x ∈ closure Y, ∀ ν ∈ S₀, x ν ∈ H ν := fun x hx ν hν ↦ by
      rcases Set.mem_iUnion₂.mp (hF hx) with ⟨S, hSF, hxU⟩
      dsimp only [U] at hxU
      rw [RestrictedProduct.range_inclusion, Set.mem_ofPred_eq, eventually_principal] at hxU
      have hνS : ν ∈ S.1 := Set.mem_iInter₂.mp hν.1 S hSF
      have hnotI : ν ∉ I_inf := hν.2
      simpa [B, hnotI] using hxU ν hνS
    let K : ∀ ν, Set (G ν) := fun ν ↦
      if ν ∈ S₀ then (H ν : Set (G ν))
      else (fun x : RestrictedDirectProduct I_inf G H ↦ x ν) '' closure Y
    refine ⟨K, fun ν ↦ ?_, ?_, fun y hy ν ↦ ?_⟩
    · dsimp [K]; split_ifs with hν
      exacts [hCompact ν hν.2, hY.image (RestrictedProduct.continuous_eval ν)]
    · filter_upwards [hS₀_cof] with ν hν; simp [K, hν]
    · dsimp [K]; split_ifs with hν
      exacts [hxS₀ y (subset_closure hy) ν hν, ⟨y, subset_closure hy, rfl⟩]
  · rintro ⟨K, hK, hKcof, hYK⟩
    exact (isCompact_restrictedBox I_inf H hK hKcof).closure.of_isClosed_subset
      isClosed_closure (closure_mono hYK)

/-- **Compact closure criterion for subgroups of a restricted direct product**: specialization of
`isCompact_closure_iff_exists_compact_box` to subgroups `Y : Subgroup _`. -/
theorem isCompact_closure_subgroup_iff_exists_compact_box [∀ ν, IsTopologicalGroup (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (Y : Subgroup (RestrictedDirectProduct I_inf G H)) :
    IsCompact (closure (Y : Set (RestrictedDirectProduct I_inf G H))) ↔
      ∃ K : ∀ ν, Set (G ν), (∀ ν, IsCompact (K ν)) ∧
        (∀ᶠ ν in cofinite, K ν = (H ν : Set (G ν))) ∧
        (Y : Set (RestrictedDirectProduct I_inf G H)) ⊆ {x | ∀ ν, x ν ∈ K ν} :=
  isCompact_closure_iff_exists_compact_box I_inf H hOpen hCompact Y

end LocallyCompact

/-! ### Section 4: Complex Group Characters and Factorization -/

/-- A **character** of a topological monoid or group `G₀` is a continuous multiplicative
homomorphism `G₀ →ₜ* ℂˣ` into the multiplicative group of nonzero complex numbers. -/
@[nolint defsWithUnderscore]
abbrev GroupCharacter (G₀ : Type*) [Monoid G₀] [TopologicalSpace G₀] : Type _ := G₀ →ₜ* ℂˣ

section Characters

/-- **No small subgroups of $\mathbb{C}^\times$**: the open unit ball `{z : ℂˣ | ‖(z : ℂ) - 1‖ < 1}`
around `1` contains no nontrivial element whose integer powers all remain inside the ball. -/
theorem eq_one_of_forall_zpow_norm_sub_one_lt_one {z : ℂˣ}
    (hz : ∀ k : ℤ, ‖((z ^ k : ℂˣ) : ℂ) - 1‖ < 1) : z = 1 := by
  have hnorm_lt_two : ∀ k : ℤ, ‖((z ^ k : ℂˣ) : ℂ)‖ < 2 := fun k ↦ by
    calc ‖((z ^ k : ℂˣ) : ℂ)‖ = ‖(((z ^ k : ℂˣ) : ℂ) - 1) + 1‖ := by ring_nf
      _ ≤ ‖((z ^ k : ℂˣ) : ℂ) - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ < 2 := by linarith [hz k, norm_one (α := ℂ)]
  have hle_one : ∀ w : ℂˣ, (∀ n : ℕ, ‖((w ^ n : ℂˣ) : ℂ)‖ < 2) → ‖(w : ℂ)‖ ≤ 1 := fun w hw ↦ by
    by_contra hgt; push Not at hgt
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      (inv_lt_one_of_one_lt₀ hgt)
    rw [inv_pow] at hn
    have hpow : (2 : ℝ) < ‖(w : ℂ)‖ ^ n :=
      (inv_lt_inv₀ (by positivity) (by positivity)).mp (by simpa using hn)
    have hlt := hw n; rw [Units.val_pow_eq_pow_val, norm_pow] at hlt; linarith
  have hz_le : ‖(z : ℂ)‖ ≤ 1 := hle_one z fun n ↦ by simpa using hnorm_lt_two n
  have hzinv_le : ‖((z⁻¹ : ℂˣ) : ℂ)‖ ≤ 1 :=
    hle_one z⁻¹ fun n ↦ by simpa [zpow_neg, zpow_natCast] using hnorm_lt_two (-n)
  have hz_ge : 1 ≤ ‖(z : ℂ)‖ := by
    rw [Units.val_inv_eq_inv_val, norm_inv] at hzinv_le
    exact (inv_le_one₀ (norm_pos_iff.mpr z.ne_zero)).mp hzinv_le
  let u : Circle := ⟨(z : ℂ), mem_sphere_zero_iff_norm.mpr (le_antisymm hz_le hz_ge)⟩
  have hu : u = 1 := by
    refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ ?_
    rw [Circle.mem_centeredArc (by linarith [Real.pi_pos])]
    let w : ℂ := ((u ^ n : Circle) : ℂ)
    have hwc : w = ((z ^ (n : ℤ) : ℂˣ) : ℂ) := by simp [w, u]
    have hzn : ‖w - 1‖ < 1 := by rw [hwc]; exact hz n
    have hsq1 : Complex.normSq w = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe (u ^ n), one_pow]
    have hsq2 : Complex.normSq (w - 1) < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (w - 1)]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, sub_zero] at hsq1 hsq2
    exact Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl (by linarith))
  exact Units.ext (congrArg Subtype.val hu)

/-- Any subgroup of `ℂˣ` contained in `{z : ℂˣ | ‖(z : ℂ) - 1‖ < 1}` is trivial. -/
theorem subgroup_eq_bot_of_norm_sub_one_lt_one {S : Subgroup ℂˣ}
    (hS : (S : Set ℂˣ) ⊆ {z : ℂˣ | ‖(z : ℂ) - 1‖ < 1}) : S = ⊥ :=
  (Subgroup.eq_bot_iff_forall S).mpr fun _ hz ↦
    eq_one_of_forall_zpow_norm_sub_one_lt_one fun k ↦ hS (S.zpow_mem hz k)

private lemma isOpen_unitBall_complex_units : IsOpen {z : ℂˣ | ‖(z : ℂ) - 1‖ < 1} :=
  isOpen_lt ((Units.continuous_val.sub continuous_const).norm) continuous_const

private lemma continuous_finset_prod_hom {X A ι : Type*} [TopologicalSpace X] [CommMonoid A]
    [TopologicalSpace A] [ContinuousMul A] (s : Finset ι) (f : ι → X → A)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Assembly of a family of continuous homomorphisms `φ : ∀ ν, G ν →ₜ* A` into a commutative
topological group `A`, trivial on `H ν` for cofinitely many `ν`, into a continuous homomorphism on
`RestrictedDirectProduct I_inf G H`. -/
@[nolint defsWithUnderscore]
def assembleRestrictedHom {I : Type*} (I_inf : Finset I) {G : I → Type*}
    [∀ ν, Group (G ν)] [∀ ν, TopologicalSpace (G ν)] (H : ∀ ν, Subgroup (G ν))
    {A : Type*} [CommGroup A] [TopologicalSpace A] [ContinuousMul A]
    (φ : ∀ ν, G ν →ₜ* A) (hφ : ∀ᶠ ν in cofinite, ∀ h ∈ H ν, φ ν h = 1) :
    RestrictedDirectProduct I_inf G H →ₜ* A where
  toFun x := ∏ᶠ ν, φ ν (x ν)
  map_one' := by simp [_root_.map_one]
  map_mul' := by
    intro x y
    have hfin : ∀ w : RestrictedDirectProduct I_inf G H,
        (Function.mulSupport fun ν ↦ φ ν (w ν)).Finite := fun w ↦ by
      have hwH := (eventually_mem_refSubgroup_iff_eventually_mem I_inf H).mp w.2
      have hcof : ∀ᶠ ν in cofinite, φ ν (w ν) = 1 := by
        filter_upwards [hφ, hwH] with ν h₁ h₂ using h₁ (w ν) h₂
      exact (Filter.mem_cofinite.mp hcof).subset fun ν hν ↦ hν
    simp_rw [RestrictedProduct.mul_apply, _root_.map_mul]
    exact finprod_mul_distrib (hfin x) (hfin y)
  continuous_toFun := by
    classical
    rw [RestrictedProduct.continuous_dom]
    intro S hS
    let D := Πʳ ν, [G ν, (refSubgroup I_inf H ν : Set (G ν))]_[𝓟 S]
    have hcof : ∀ᶠ ν in cofinite, ν ∈ S ∧ ν ∉ I_inf ∧ ∀ h ∈ H ν, φ ν h = 1 := by
      filter_upwards [le_principal_iff.mp hS, I_inf.finite_toSet.compl_mem_cofinite, hφ]
        with ν h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩
    have hbad_fin : {ν : I | ¬ (ν ∈ S ∧ ν ∉ I_inf ∧ ∀ h ∈ H ν, φ ν h = 1)}.Finite :=
      Filter.mem_cofinite.mp hcof
    let F₀ : Finset I := hbad_fin.toFinset
    have heq : (fun z : D ↦ ∏ᶠ ν, φ ν (RestrictedProduct.inclusion G _ hS z ν)) =
        fun z : D ↦ ∏ ν ∈ F₀, φ ν (z ν) := by
      ext z
      refine finprod_eq_prod_of_mulSupport_subset _ fun ν hν ↦ ?_
      by_contra hnot
      have hgood : ν ∈ S ∧ ν ∉ I_inf ∧ ∀ h ∈ H ν, φ ν h = 1 := by
        by_contra hb; exact hnot (hbad_fin.mem_toFinset.mpr hb)
      have hzH : z ν ∈ H ν := (mem_refSubgroup_iff I_inf H).mp (z.2 hgood.1) hgood.2.1
      exact hν (hgood.2.2 (z ν) hzH)
    change Continuous (fun z : D ↦ ∏ᶠ ν, φ ν (RestrictedProduct.inclusion G _ hS z ν))
    rw [heq]
    exact continuous_finset_prod_hom F₀ (fun ν (z : D) ↦ φ ν (z ν)) fun ν _ ↦
      (φ ν).continuous.comp (RestrictedProduct.continuous_eval ν)

variable {I : Type*} (I_inf : Finset I) {G : I → Type*} [∀ ν, Group (G ν)]
  [∀ ν, TopologicalSpace (G ν)] (H : ∀ ν, Subgroup (G ν))

/-- Every continuous character `χ : GroupCharacter (RestrictedDirectProduct I_inf G H)` vanishes
on the embedded subgroup `H ν` for all but finitely many `ν`. -/
theorem eventually_character_eq_one_on_subgroup
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (χ : GroupCharacter (RestrictedDirectProduct I_inf G H)) :
    ∀ᶠ ν in cofinite, ∀ h ∈ H ν, χ (singleFactor I_inf H ν h) = 1 := by
  let W : Set ℂˣ := {z : ℂˣ | ‖(z : ℂ) - 1‖ < 1}
  have hpre : χ ⁻¹' W ∈ 𝓝 (1 : RestrictedDirectProduct I_inf G H) :=
    χ.continuous.continuousAt.preimage_mem_nhds
      (by simpa [_root_.map_one] using isOpen_unitBall_complex_units.mem_nhds (by simp))
  obtain ⟨N, ⟨hN1, hNcof⟩, hNsub⟩ := (hasBasis_nhds_one I_inf H hOpen).mem_iff.mp hpre
  filter_upwards [hNcof] with ν hNν h hh
  refine eq_one_of_forall_zpow_norm_sub_one_lt_one fun k ↦ ?_
  have hmem : (singleFactor I_inf H ν h) ^ k ∈
      {x : RestrictedDirectProduct I_inf G H | ∀ μ, x μ ∈ N μ} := fun μ ↦ by
    rw [← _root_.map_zpow]
    by_cases hμ : μ = ν
    · subst hμ; rw [singleFactor_apply_same, hNν]; exact (H μ).zpow_mem hh k
    · rw [singleFactor_apply_of_ne I_inf H _ hμ]; exact mem_of_mem_nhds (hN1 μ)
  have hχW : χ ((singleFactor I_inf H ν h) ^ k) ∈ W := hNsub hmem
  rwa [_root_.map_zpow] at hχW

/-- For any continuous character `χ` on `RestrictedDirectProduct I_inf G H` and any element `y`,
`χ (singleFactor I_inf H ν (y ν)) = 1` for all but finitely many `ν`. -/
theorem eventually_character_singleFactor_eq_one
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (χ : GroupCharacter (RestrictedDirectProduct I_inf G H))
    (y : RestrictedDirectProduct I_inf G H) :
    ∀ᶠ ν in cofinite, χ (singleFactor I_inf H ν (y ν)) = 1 := by
  have hy := (eventually_mem_refSubgroup_iff_eventually_mem I_inf H).mp y.2
  filter_upwards [eventually_character_eq_one_on_subgroup I_inf H hOpen χ, hy] with ν hχ hν
  exact hχ (y ν) hν

/-- **Character factorization on restricted direct products**: for any continuous character `χ` on
`RestrictedDirectProduct I_inf G H` and any `y`, `χ y` equals the finite product
`∏ᶠ ν, χ (singleFactor I_inf H ν (y ν))`. -/
theorem character_eq_finprod_singleFactor
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (χ : GroupCharacter (RestrictedDirectProduct I_inf G H))
    (y : RestrictedDirectProduct I_inf G H) :
    χ y = ∏ᶠ ν, χ (singleFactor I_inf H ν (y ν)) := by
  classical
  let W : Set ℂˣ := {z : ℂˣ | ‖(z : ℂ) - 1‖ < 1}
  have hpre : χ ⁻¹' W ∈ 𝓝 (1 : RestrictedDirectProduct I_inf G H) :=
    χ.continuous.continuousAt.preimage_mem_nhds
      (by simpa [_root_.map_one] using isOpen_unitBall_complex_units.mem_nhds (by simp))
  obtain ⟨N, ⟨hN1, hNcof⟩, hNsub⟩ := (hasBasis_nhds_one I_inf H hOpen).mem_iff.mp hpre
  have hyH := (eventually_mem_refSubgroup_iff_eventually_mem I_inf H).mp y.2
  have hcof : ∀ᶠ ν in cofinite, ν ∉ I_inf ∧ y ν ∈ H ν ∧ N ν = (H ν : Set (G ν)) := by
    filter_upwards [I_inf.finite_toSet.compl_mem_cofinite, hyH, hNcof] with ν h₁ h₂ h₃
      using ⟨h₁, h₂, h₃⟩
  have hbad_fin : {ν : I | ¬ (ν ∉ I_inf ∧ y ν ∈ H ν ∧ N ν = (H ν : Set (G ν)))}.Finite :=
    Filter.mem_cofinite.mp hcof
  let F : Finset I := hbad_fin.toFinset
  have hout : ∀ ν ∉ F, ν ∉ I_inf ∧ y ν ∈ H ν ∧ N ν = (H ν : Set (G ν)) := fun ν hν ↦ by
    by_contra hb; exact hν (hbad_fin.mem_toFinset.mpr hb)
  let trunc : Finset I → RestrictedDirectProduct I_inf G H := fun S ↦
    ⟨fun ν ↦ if ν ∈ S then y ν else 1, by
      filter_upwards [S.finite_toSet.compl_mem_cofinite] with ν hν
      have hnotS : ν ∉ S := by simpa using hν
      simp [hnotS, one_mem]⟩
  have htrunc_apply : ∀ (S : Finset I) (ν : I), trunc S ν = if ν ∈ S then y ν else 1 :=
    fun _ _ ↦ rfl
  have htrunc_prod : ∀ S : Finset I,
      χ (trunc S) = ∏ ν ∈ S, χ (singleFactor I_inf H ν (y ν)) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      have h1 : trunc ∅ = 1 := by ext ν; simp [htrunc_apply]
      rw [h1, _root_.map_one, Finset.prod_empty]
    | insert a s ha ih =>
      have hmul : trunc (insert a s) = singleFactor I_inf H a (y a) * trunc s := by
        ext ν; rw [RestrictedProduct.mul_apply, htrunc_apply, htrunc_apply]
        by_cases hνa : ν = a
        · subst hνa; simp [ha]
        · rw [singleFactor_apply_of_ne I_inf H (y a) hνa, one_mul]; simp [hνa]
      rw [hmul, _root_.map_mul, Finset.prod_insert ha, ih]
  let tail : RestrictedDirectProduct I_inf G H :=
    ⟨fun ν ↦ if ν ∈ F then 1 else y ν, y.2.mono fun ν hν ↦ by
      dsimp only; split_ifs; exacts [one_mem _, hν]⟩
  have htail_apply : ∀ ν : I, tail ν = if ν ∈ F then 1 else y ν := fun _ ↦ rfl
  have hy_decomp : y = trunc F * tail := by
    ext ν; rw [RestrictedProduct.mul_apply, htrunc_apply, htail_apply]
    by_cases hν : ν ∈ F <;> simp [hν]
  have htail_one : χ tail = 1 := by
    refine eq_one_of_forall_zpow_norm_sub_one_lt_one fun k ↦ ?_
    have hmem : tail ^ k ∈ {x : RestrictedDirectProduct I_inf G H | ∀ μ, x μ ∈ N μ} := fun μ ↦ by
      rw [RestrictedProduct.zpow_apply, htail_apply]
      by_cases hμ : μ ∈ F
      · simp only [ite_eq_left_iff.mpr fun h ↦ (h hμ).elim, one_zpow]
        exact mem_of_mem_nhds (hN1 μ)
      · obtain ⟨_, hyμ, hNμ⟩ := hout μ hμ
        simp only [ite_eq_right_iff.mpr fun h ↦ (hμ h).elim, hNμ]
        exact (H μ).zpow_mem hyμ k
    have hχW : χ (tail ^ k) ∈ W := hNsub hmem
    rwa [_root_.map_zpow] at hχW
  have hsupp : Function.mulSupport (fun ν ↦ χ (singleFactor I_inf H ν (y ν))) ⊆ (F : Set I) := by
    intro ν hν; by_contra hnotF
    obtain ⟨_, hyν, hNν⟩ := hout ν hnotF
    refine hν (eq_one_of_forall_zpow_norm_sub_one_lt_one fun k ↦ ?_)
    have hmem : (singleFactor I_inf H ν (y ν)) ^ k ∈
        {x : RestrictedDirectProduct I_inf G H | ∀ μ, x μ ∈ N μ} := fun μ ↦ by
      rw [← _root_.map_zpow]
      by_cases hμ : μ = ν
      · subst hμ; rw [singleFactor_apply_same, hNν]; exact (H μ).zpow_mem hyν k
      · rw [singleFactor_apply_of_ne I_inf H _ hμ]; exact mem_of_mem_nhds (hN1 μ)
    have hχW : χ ((singleFactor I_inf H ν (y ν)) ^ k) ∈ W := hNsub hmem
    rwa [_root_.map_zpow] at hχW
  calc χ y = χ (trunc F * tail) := congrArg χ hy_decomp
    _ = χ (trunc F) * χ tail := _root_.map_mul χ _ _
    _ = ∏ ν ∈ F, χ (singleFactor I_inf H ν (y ν)) := by rw [htail_one, mul_one, htrunc_prod F]
    _ = ∏ᶠ ν, χ (singleFactor I_inf H ν (y ν)) :=
        (finprod_eq_prod_of_mulSupport_subset _ hsupp).symm

/-- **Assembly of local complex characters**: a family of continuous characters
`χ : ∀ ν, GroupCharacter (G ν)` satisfying `χ ν = 1` on `H ν` for all but finitely many `ν`
defines a continuous character `y ↦ ∏ᶠ ν, χ ν (y ν)` on `RestrictedDirectProduct I_inf G H`. -/
@[nolint defsWithUnderscore] def restrictedCharacter (χ : ∀ ν, GroupCharacter (G ν))
    (hχ : ∀ᶠ ν in cofinite, ∀ h ∈ H ν, χ ν h = 1) :
    GroupCharacter (RestrictedDirectProduct I_inf G H) :=
  assembleRestrictedHom I_inf H χ hχ

lemma restrictedCharacter_def (χ : ∀ ν, GroupCharacter (G ν))
    (hχ : ∀ᶠ ν in cofinite, ∀ h ∈ H ν, χ ν h = 1)
    (y : RestrictedDirectProduct I_inf G H) :
    restrictedCharacter I_inf H χ hχ y = ∏ᶠ ν, χ ν (y ν) := by
  rfl

@[simp, grind =]
theorem restrictedCharacter_apply (χ : ∀ ν, GroupCharacter (G ν))
    (hχ : ∀ᶠ ν in cofinite, ∀ h ∈ H ν, χ ν h = 1)
    (y : RestrictedDirectProduct I_inf G H) :
    restrictedCharacter I_inf H χ hχ y = ∏ᶠ ν, χ ν (y ν) := by
  rfl

@[grind =]
theorem restrictedCharacter_singleFactor (χ : ∀ ν, GroupCharacter (G ν))
    (hχ : ∀ᶠ ν in cofinite, ∀ h ∈ H ν, χ ν h = 1) (ν : I) (g : G ν) :
    restrictedCharacter I_inf H χ hχ (singleFactor I_inf H ν g) = χ ν g := by
  rw [restrictedCharacter_apply, finprod_eq_single _ ν]
  · rw [singleFactor_apply_same]
  · intro μ hμ; rw [singleFactor_apply_of_ne I_inf H g hμ, _root_.map_one]

end Characters

/-! ### Section 5: Annihilators and Dual Restricted Product Isomorphisms -/

section DualIsomorphism

/-- The **character annihilator subgroup** $K(G_0, H_0) \le \mathrm{Hom}_{\mathrm{cont}}(G_0,
\mathbb{C}^\times)$ consisting of continuous complex characters vanishing identically on $H_0$. -/
@[nolint defsWithUnderscore]
def charAnnihilator (G₀ : Type*) [Group G₀] [TopologicalSpace G₀] (H₀ : Subgroup G₀) :
    Subgroup (GroupCharacter G₀) where
  carrier := {χ : GroupCharacter G₀ | ∀ h ∈ H₀, χ h = 1}
  one_mem' := by exact fun _ _ ↦ rfl
  mul_mem' := by intro χ₁ χ₂ h₁ h₂ s hs; change χ₁ s * χ₂ s = 1; rw [h₁ s hs, h₂ s hs, mul_one]
  inv_mem' := by intro χ h s hs; change (χ s)⁻¹ = 1; rw [h s hs, inv_one]

lemma charAnnihilator_def (G₀ : Type*) [Group G₀] [TopologicalSpace G₀] (H₀ : Subgroup G₀) :
    (charAnnihilator G₀ H₀ : Set (GroupCharacter G₀)) =
      {χ : GroupCharacter G₀ | ∀ h ∈ H₀, χ h = 1} := by
  rfl

@[simp, grind =]
theorem mem_charAnnihilator_iff {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    {H₀ : Subgroup G₀} {χ : GroupCharacter G₀} :
    χ ∈ charAnnihilator G₀ H₀ ↔ ∀ h ∈ H₀, χ h = 1 := Iff.rfl

/-- Every character annihilator `charAnnihilator G₀ H₀` is a closed subgroup of
`GroupCharacter G₀`. -/
theorem isClosed_charAnnihilator (G₀ : Type*) [Group G₀] [TopologicalSpace G₀]
    (H₀ : Subgroup G₀) : IsClosed (charAnnihilator G₀ H₀ : Set (GroupCharacter G₀)) := by
  have heq : (charAnnihilator G₀ H₀ : Set (GroupCharacter G₀)) =
      ⋂ h ∈ H₀, {χ : GroupCharacter G₀ | χ h = 1} := by ext χ; simp
  rw [heq]
  exact isClosed_biInter fun h _ ↦
    isClosed_singleton.preimage (continuous_eval_const (F := G₀ →ₜ* ℂˣ) h)

/-- If `H₀ ≤ G₀` is compact, then `charAnnihilator G₀ H₀` is an open subgroup of
`GroupCharacter G₀`. -/
theorem isOpen_charAnnihilator_of_isCompact {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    {H₀ : Subgroup G₀} (hH₀ : IsCompact (H₀ : Set G₀)) :
    IsOpen (charAnnihilator G₀ H₀ : Set (GroupCharacter G₀)) := by
  let V : Set (GroupCharacter G₀) :=
    {χ | Set.MapsTo χ (H₀ : Set G₀) {z : ℂˣ | ‖(z : ℂ) - 1‖ < 1}}
  have hV_open : IsOpen V :=
    isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hH₀ isOpen_unitBall_complex_units)
  have hV_eq : V = (charAnnihilator G₀ H₀ : Set (GroupCharacter G₀)) := by
    ext χ
    refine ⟨fun hχ h hh ↦ eq_one_of_forall_zpow_norm_sub_one_lt_one fun k ↦ ?_, fun hχ h hh ↦ ?_⟩
    · rw [← _root_.map_zpow]; exact hχ (H₀.zpow_mem hh k)
    · change ‖(χ h : ℂ) - 1‖ < 1; rw [hχ h hh]; simp
  exact hV_eq ▸ hV_open

private lemma continuous_restrictedDual_pair {I : Type*} (I_inf : Finset I)
    {G : I → Type*} [∀ ν, Group (G ν)] [∀ ν, TopologicalSpace (G ν)]
    [∀ ν, LocallyCompactSpace (G ν)] (H : ∀ ν, Subgroup (G ν))
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    {W₀ : Set A} (hW₀_open : IsOpen W₀) (hW₀_one : (1 : A) ∈ W₀)
    (hW₀_triv : ∀ z : A, (∀ k : ℤ, z ^ k ∈ W₀) → z = 1)
    (H_dual : ∀ ν, Subgroup (G ν →ₜ* A))
    (hH_dual_mem : ∀ ν (φ : G ν →ₜ* A), φ ∈ H_dual ν ↔ ∀ h ∈ H ν, φ h = 1)
    (hOpen_dual : ∀ ν ∉ I_inf, IsOpen (H_dual ν : Set (G ν →ₜ* A)))
    (e : (RestrictedDirectProduct I_inf G H →ₜ* A) ≃*
      RestrictedDirectProduct I_inf (fun ν ↦ G ν →ₜ* A) H_dual)
    (he_apply : ∀ χ ν, e χ ν = χ.comp (singleFactor I_inf H ν))
    (he_symm : ∀ ψ x, e.symm ψ x = ∏ᶠ ν, ψ ν (x ν)) :
    Continuous e ∧ Continuous e.symm := by
  classical
  have _ : IsTopologicalGroup (RestrictedDirectProduct I_inf (fun ν ↦ G ν →ₜ* A) H_dual) :=
    isTopologicalGroup_restrictedDirectProduct I_inf H_dual hOpen_dual
  refine ⟨continuous_of_continuousAt_one e ?_,
    ContinuousMonoidHom.continuous_of_continuous_uncurry e.symm ?_⟩
  · rw [ContinuousAt, _root_.map_one]
    refine (hasBasis_nhds_one I_inf H_dual hOpen_dual).tendsto_right_iff.mpr fun M ⟨hM1, hMcof⟩ ↦ ?_
    have hcof : ∀ᶠ ν in cofinite, ν ∉ I_inf ∧ M ν = (H_dual ν : Set (G ν →ₜ* A)) := by
      filter_upwards [I_inf.finite_toSet.compl_mem_cofinite, hMcof] with ν h₁ h₂ using ⟨h₁, h₂⟩
    have hbad_fin : {ν : I | ¬ (ν ∉ I_inf ∧ M ν = (H_dual ν : Set (G ν →ₜ* A)))}.Finite :=
      Filter.mem_cofinite.mp hcof
    let F : Finset I := hbad_fin.toFinset
    have hout : ∀ ν ∉ F, ν ∉ I_inf ∧ M ν = (H_dual ν : Set (G ν →ₜ* A)) := fun ν hν ↦ by
      by_contra hb; exact hν (hbad_fin.mem_toFinset.mpr hb)
    let K_box : ∀ ν, Set (G ν) := fun ν ↦ if ν ∈ F then {1} else (H ν : Set (G ν))
    have hK_comp : IsCompact {x : RestrictedDirectProduct I_inf G H | ∀ ν, x ν ∈ K_box ν} := by
      refine isCompact_restrictedBox I_inf H (fun ν ↦ ?_) ?_
      · dsimp [K_box]; split_ifs with hν; exacts [isCompact_singleton, hCompact ν (hout ν hν).1]
      · filter_upwards [F.finite_toSet.compl_mem_cofinite] with ν hν
        have hnotF : ν ∉ F := by simpa using hν
        simp [K_box, hnotF]
    have hW_tail : {χ : RestrictedDirectProduct I_inf G H →ₜ* A |
        Set.MapsTo χ {x | ∀ ν, x ν ∈ K_box ν} W₀} ∈
        𝓝 (1 : RestrictedDirectProduct I_inf G H →ₜ* A) :=
      (isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hK_comp hW₀_open)).mem_nhds
        (fun _ _ ↦ hW₀_one)
    have hW_fin : (⋂ ν ∈ F, (ContinuousMonoidHom.compLeft A (singleFactor I_inf H ν)) ⁻¹'
        M ν) ∈ 𝓝 (1 : RestrictedDirectProduct I_inf G H →ₜ* A) := by
      rw [Filter.biInter_finset_mem]; intro ν _
      exact (ContinuousMonoidHom.compLeft A (singleFactor I_inf H ν)).continuous.continuousAt
        |>.preimage_mem_nhds (by simpa using hM1 ν)
    filter_upwards [Filter.inter_mem hW_tail hW_fin] with χ ⟨hχ_tail, hχ_fin⟩ ν
    rw [he_apply]
    by_cases hν : ν ∈ F
    · exact Set.mem_iInter₂.mp hχ_fin ν hν
    · obtain ⟨_, hMν⟩ := hout ν hν
      rw [hMν, SetLike.mem_coe, hH_dual_mem]
      intro h hh
      refine hW₀_triv _ fun k ↦ ?_
      have hmem_box : (singleFactor I_inf H ν h) ^ k ∈
          {x : RestrictedDirectProduct I_inf G H | ∀ μ, x μ ∈ K_box μ} := fun μ ↦ by
        rw [← _root_.map_zpow]
        by_cases hμ : μ = ν
        · subst hμ; have hKν : K_box μ = (H μ : Set (G μ)) := by simp [K_box, hν]
          rw [singleFactor_apply_same, hKν]; exact (H μ).zpow_mem hh k
        · rw [singleFactor_apply_of_ne I_inf H _ hμ]
          dsimp [K_box]; split_ifs; exacts [rfl, one_mem _]
      have hval := hχ_tail hmem_box
      change (χ (singleFactor I_inf H ν h)) ^ k ∈ W₀
      rwa [← _root_.map_zpow]
  · rw [RestrictedProduct.continuous_dom_prod (isOpen_refSubgroup I_inf H_dual hOpen_dual)
      (isOpen_refSubgroup I_inf H hOpen)]
    intro S hS
    let P_S := (Πʳ ν, [G ν →ₜ* A, (refSubgroup I_inf H_dual ν : Set (G ν →ₜ* A))]_[𝓟 S]) ×
      (Πʳ ν, [G ν, (refSubgroup I_inf H ν : Set (G ν))]_[𝓟 S])
    have hcof : ∀ᶠ ν in cofinite, ν ∈ S ∧ ν ∉ I_inf := by
      filter_upwards [le_principal_iff.mp hS, I_inf.finite_toSet.compl_mem_cofinite] with ν h₁ h₂
        using ⟨h₁, h₂⟩
    have hbad_fin : {ν : I | ¬ (ν ∈ S ∧ ν ∉ I_inf)}.Finite := Filter.mem_cofinite.mp hcof
    let F₀ : Finset I := hbad_fin.toFinset
    have heq : ((Function.uncurry fun ψ x ↦ e.symm ψ x) ∘
        Prod.map (RestrictedProduct.inclusion _ _ hS) (RestrictedProduct.inclusion _ _ hS)) =
        fun p : P_S ↦ ∏ ν ∈ F₀, p.1 ν (p.2 ν) := by
      ext ⟨ψ, x⟩; change e.symm _ _ = ∏ ν ∈ F₀, ψ ν (x ν); rw [he_symm]
      refine finprod_eq_prod_of_mulSupport_subset _ fun ν hν ↦ ?_
      by_contra hnot
      have hgood : ν ∈ S ∧ ν ∉ I_inf := by
        by_contra hb; exact hnot (hbad_fin.mem_toFinset.mpr hb)
      have hψ := (mem_refSubgroup_iff I_inf H_dual).mp (ψ.2 hgood.1) hgood.2
      have hx := (mem_refSubgroup_iff I_inf H).mp (x.2 hgood.1) hgood.2
      exact hν ((hH_dual_mem ν (ψ ν)).mp hψ (x ν) hx)
    rw [heq]
    refine continuous_finset_prod_hom F₀ (fun ν (p : P_S) ↦ p.1 ν (p.2 ν)) fun ν _ ↦ ?_
    exact (continuous_eval (F := G ν →ₜ* A)).comp
      (Continuous.prodMk ((RestrictedProduct.continuous_eval ν).comp (continuous_fst (X := _)))
        ((RestrictedProduct.continuous_eval ν).comp (continuous_snd (Y := _))))

variable {I : Type*} (I_inf : Finset I) {G : I → Type*} [∀ ν, Group (G ν)]
  [∀ ν, TopologicalSpace (G ν)] (H : ∀ ν, Subgroup (G ν))

/-- **Algebraic group isomorphism for complex characters of a restricted direct product**: when
`H ν` is open for all `ν ∉ I_inf`, `GroupCharacter (RestrictedDirectProduct I_inf G H)` is
canonically isomorphic as a group to the restricted direct product of `GroupCharacter (G ν)` with
respect to `charAnnihilator (G ν) (H ν)`. -/
@[nolint defsWithUnderscore] def groupCharacterRestrictedMulEquiv
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν))) :
    GroupCharacter (RestrictedDirectProduct I_inf G H) ≃*
      RestrictedDirectProduct I_inf (fun ν ↦ GroupCharacter (G ν))
        (fun ν ↦ charAnnihilator (G ν) (H ν)) where
  toFun χ := ⟨fun ν ↦ χ.comp (singleFactor I_inf H ν), by
    exact (eventually_mem_refSubgroup_iff_eventually_mem I_inf
      (fun ν ↦ charAnnihilator (G ν) (H ν))).mpr
        (eventually_character_eq_one_on_subgroup I_inf H hOpen χ)⟩
  invFun ψ := restrictedCharacter I_inf H (fun ν ↦ ψ ν) (by
    exact (eventually_mem_refSubgroup_iff_eventually_mem I_inf
      (fun ν ↦ charAnnihilator (G ν) (H ν))).mp ψ.2)
  left_inv := by
    exact fun χ ↦ ContinuousMonoidHom.ext fun y ↦
      (character_eq_finprod_singleFactor I_inf H hOpen χ y).symm
  right_inv := by
    exact fun ψ ↦ RestrictedProduct.ext _ _ fun ν ↦ ContinuousMonoidHom.ext fun g ↦
      restrictedCharacter_singleFactor I_inf H (fun μ ↦ ψ μ)
        ((eventually_mem_refSubgroup_iff_eventually_mem I_inf
          (fun μ ↦ charAnnihilator (G μ) (H μ))).mp ψ.2) ν g
  map_mul' := by
    exact fun _ _ ↦ RestrictedProduct.ext _ _ fun _ ↦ ContinuousMonoidHom.ext fun _ ↦ rfl

@[simp, grind =]
theorem groupCharacterRestrictedMulEquiv_apply
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (χ : GroupCharacter (RestrictedDirectProduct I_inf G H)) (ν : I) (g : G ν) :
    groupCharacterRestrictedMulEquiv I_inf H hOpen χ ν g =
      χ (singleFactor I_inf H ν g) := by rfl

@[simp, grind =]
theorem groupCharacterRestrictedMulEquiv_symm_apply
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (ψ : RestrictedDirectProduct I_inf (fun ν ↦ GroupCharacter (G ν))
      (fun ν ↦ charAnnihilator (G ν) (H ν)))
    (y : RestrictedDirectProduct I_inf G H) :
    (groupCharacterRestrictedMulEquiv I_inf H hOpen).symm ψ y = ∏ᶠ ν, ψ ν (y ν) := by rfl

private lemma continuous_groupCharacterRestrictedMulEquiv_pair [∀ ν, LocallyCompactSpace (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν))) :
    Continuous (groupCharacterRestrictedMulEquiv I_inf H hOpen) ∧
      Continuous (groupCharacterRestrictedMulEquiv I_inf H hOpen).symm :=
  continuous_restrictedDual_pair I_inf H hOpen hCompact
    isOpen_unitBall_complex_units (by simp)
    (fun _ hz ↦ eq_one_of_forall_zpow_norm_sub_one_lt_one hz)
    (fun ν ↦ charAnnihilator (G ν) (H ν)) (fun _ _ ↦ Iff.rfl)
    (fun ν hν ↦ isOpen_charAnnihilator_of_isCompact (hCompact ν hν))
    (groupCharacterRestrictedMulEquiv I_inf H hOpen) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- **Topological group isomorphism for complex characters of a restricted direct product**: when
every `G ν` is locally compact and every `H ν` (`ν ∉ I_inf`) is compact and open,
`GroupCharacter (RestrictedDirectProduct I_inf G H)` is canonically isomorphic as a topological
group to the restricted direct product of `GroupCharacter (G ν)` relative to
`charAnnihilator (G ν) (H ν)`. -/
@[nolint defsWithUnderscore] def groupCharacterRestrictedEquiv [∀ ν, LocallyCompactSpace (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν))) :
    GroupCharacter (RestrictedDirectProduct I_inf G H) ≃ₜ*
      RestrictedDirectProduct I_inf (fun ν ↦ GroupCharacter (G ν))
        (fun ν ↦ charAnnihilator (G ν) (H ν)) :=
  { groupCharacterRestrictedMulEquiv I_inf H hOpen with
    continuous_toFun :=
      (continuous_groupCharacterRestrictedMulEquiv_pair I_inf H hOpen hCompact).1
    continuous_invFun :=
      (continuous_groupCharacterRestrictedMulEquiv_pair I_inf H hOpen hCompact).2 }

@[simp, grind =]
theorem groupCharacterRestrictedEquiv_apply [∀ ν, LocallyCompactSpace (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (χ : GroupCharacter (RestrictedDirectProduct I_inf G H)) (ν : I) (g : G ν) :
    groupCharacterRestrictedEquiv I_inf H hOpen hCompact χ ν g =
      χ (singleFactor I_inf H ν g) := by rfl

@[simp, grind =]
theorem groupCharacterRestrictedEquiv_symm_apply [∀ ν, LocallyCompactSpace (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (ψ : RestrictedDirectProduct I_inf (fun ν ↦ GroupCharacter (G ν))
      (fun ν ↦ charAnnihilator (G ν) (H ν)))
    (y : RestrictedDirectProduct I_inf G H) :
    (groupCharacterRestrictedEquiv I_inf H hOpen hCompact).symm ψ y = ∏ᶠ ν, ψ ν (y ν) := by rfl

private def circleToComplexUnits : Circle →ₜ* ℂˣ where
  toFun u := Units.mk0 (u : ℂ) u.coe_ne_zero
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  continuous_toFun := by
    exact Units.continuous_iff.mpr
      ⟨continuous_subtype_val, continuous_subtype_val.inv₀ Circle.coe_ne_zero⟩

private lemma circleToComplexUnits_injective : Injective circleToComplexUnits :=
  fun _ _ huv ↦ Subtype.ext (congrArg Units.val huv)

/-- Every unitary character `χ : PontryaginDual (RestrictedDirectProduct I_inf G H)` lies in the
Pontryagin annihilator of `H ν` along `singleFactor` for all but finitely many `ν`. -/
theorem eventually_pontryaginDual_mem_annihilator
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (χ : PontryaginDual (RestrictedDirectProduct I_inf G H)) :
    ∀ᶠ ν in cofinite, PontryaginDual.map (singleFactor I_inf H ν) χ ∈
      (H ν).pontryaginAnnihilator := by
  filter_upwards [eventually_character_eq_one_on_subgroup I_inf H hOpen
    (circleToComplexUnits.comp χ)] with ν hν g hg
  exact circleToComplexUnits_injective ((hν g hg).trans (_root_.map_one _).symm)

/-- Every unitary character `χ : PontryaginDual (RestrictedDirectProduct I_inf G H)` factors as
`χ y = ∏ᶠ ν, χ (singleFactor I_inf H ν (y ν))`. -/
theorem pontryaginDual_eq_finprod_singleFactor
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (χ : PontryaginDual (RestrictedDirectProduct I_inf G H))
    (y : RestrictedDirectProduct I_inf G H) :
    χ y = ∏ᶠ ν, χ (singleFactor I_inf H ν (y ν)) := by
  apply circleToComplexUnits_injective
  have h := character_eq_finprod_singleFactor I_inf H hOpen (circleToComplexUnits.comp χ) y
  have hfin : (Function.mulSupport fun ν ↦ χ (singleFactor I_inf H ν (y ν))).Finite := by
    have hcof : ∀ᶠ ν in cofinite, χ (singleFactor I_inf H ν (y ν)) = 1 := by
      filter_upwards [eventually_pontryaginDual_mem_annihilator I_inf H hOpen χ,
        (eventually_mem_refSubgroup_iff_eventually_mem I_inf H).mp y.2] with ν h₁ h₂
        using h₁ (y ν) h₂
    exact (Filter.mem_cofinite.mp hcof).subset fun ν hν ↦ hν
  exact h.trans (map_finprod circleToComplexUnits.toMonoidHom hfin).symm

/-- Assembly of local unitary characters `ψ : ∀ ν, PontryaginDual (G ν)` vanishing on `H ν` for
all but finitely many `ν` into a continuous unitary character on
`RestrictedDirectProduct I_inf G H`. -/
@[nolint defsWithUnderscore] def restrictedPontryaginDual (ψ : ∀ ν, PontryaginDual (G ν))
    (hψ : ∀ᶠ ν in cofinite, ∀ h ∈ H ν, ψ ν h = 1) :
    PontryaginDual (RestrictedDirectProduct I_inf G H) :=
  assembleRestrictedHom I_inf H ψ hψ

@[simp, grind =]
theorem restrictedPontryaginDual_apply (ψ : ∀ ν, PontryaginDual (G ν))
    (hψ : ∀ᶠ ν in cofinite, ∀ h ∈ H ν, ψ ν h = 1)
    (y : RestrictedDirectProduct I_inf G H) :
    restrictedPontryaginDual I_inf H ψ hψ y = ∏ᶠ ν, ψ ν (y ν) := by
  rfl

@[grind =]
theorem restrictedPontryaginDual_singleFactor (ψ : ∀ ν, PontryaginDual (G ν))
    (hψ : ∀ᶠ ν in cofinite, ∀ h ∈ H ν, ψ ν h = 1) (ν : I) (g : G ν) :
    restrictedPontryaginDual I_inf H ψ hψ (singleFactor I_inf H ν g) = ψ ν g := by
  rw [restrictedPontryaginDual_apply, finprod_eq_single _ ν]
  · rw [singleFactor_apply_same]
  · intro μ hμ; rw [singleFactor_apply_of_ne I_inf H g hμ, _root_.map_one]

/-- Algebraic group isomorphism identifying `PontryaginDual (RestrictedDirectProduct I_inf G H)`
with the restricted direct product of `PontryaginDual (G ν)` relative to
`(H ν).pontryaginAnnihilator`. -/
@[expose, nolint defsWithUnderscore] def pontryaginDualRestrictedMulEquiv
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν))) :
    PontryaginDual (RestrictedDirectProduct I_inf G H) ≃*
      RestrictedDirectProduct I_inf (fun ν ↦ PontryaginDual (G ν))
        (fun ν ↦ (H ν).pontryaginAnnihilator) where
  toFun χ := ⟨fun ν ↦ PontryaginDual.map (singleFactor I_inf H ν) χ, by
    exact (eventually_mem_refSubgroup_iff_eventually_mem I_inf
      (fun ν ↦ (H ν).pontryaginAnnihilator)).mpr
        (eventually_pontryaginDual_mem_annihilator I_inf H hOpen χ)⟩
  invFun ψ := restrictedPontryaginDual I_inf H (fun ν ↦ ψ ν) (by
    exact (eventually_mem_refSubgroup_iff_eventually_mem I_inf
      (fun ν ↦ (H ν).pontryaginAnnihilator)).mp ψ.2)
  left_inv := by
    exact fun χ ↦ PontryaginDual.ext fun y ↦
      (pontryaginDual_eq_finprod_singleFactor I_inf H hOpen χ y).symm
  right_inv := by
    exact fun ψ ↦ RestrictedProduct.ext _ _ fun ν ↦ PontryaginDual.ext fun g ↦
      restrictedPontryaginDual_singleFactor I_inf H (fun μ ↦ ψ μ)
        ((eventually_mem_refSubgroup_iff_eventually_mem I_inf
          (fun μ ↦ (H μ).pontryaginAnnihilator)).mp ψ.2) ν g
  map_mul' := by exact fun _ _ ↦ RestrictedProduct.ext _ _ fun _ ↦ PontryaginDual.ext fun _ ↦ rfl

private lemma continuous_pontryaginDualRestrictedMulEquiv_pair [∀ ν, LocallyCompactSpace (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν))) :
    Continuous (pontryaginDualRestrictedMulEquiv I_inf H hOpen) ∧
      Continuous (pontryaginDualRestrictedMulEquiv I_inf H hOpen).symm := by
  have h1_arc : (1 : Circle) ∈ Circle.centeredArc (Real.pi / 2) := by
    rw [Circle.mem_centeredArc (by linarith [Real.pi_pos])]; simp [Real.pi_pos]
  have htriv_arc : ∀ z : Circle, (∀ k : ℤ, z ^ k ∈ Circle.centeredArc (Real.pi / 2)) → z = 1 :=
    fun z hz ↦ Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ by simpa using hz n
  exact continuous_restrictedDual_pair I_inf H hOpen hCompact
    (Circle.isOpen_centeredArc (Real.pi / 2)) h1_arc htriv_arc
    (fun ν ↦ (H ν).pontryaginAnnihilator) (fun _ _ ↦ Iff.rfl)
    (fun ν hν ↦ Subgroup.isOpen_pontryaginAnnihilator_of_isCompact (hCompact ν hν))
    (pontryaginDualRestrictedMulEquiv I_inf H hOpen) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- **Pontryagin dual of a restricted direct product**: for any family of locally compact
topological groups `G ν` with compact open subgroups `H ν` (`ν ∉ I_inf`), the Pontryagin dual
`PontryaginDual (RestrictedDirectProduct I_inf G H)` is canonically isomorphic as a topological
group to the restricted direct product of `PontryaginDual (G ν)` with respect to the Pontryagin
annihilators `(H ν).pontryaginAnnihilator`. -/
@[expose, nolint defsWithUnderscore]
def pontryaginDualRestrictedEquiv [∀ ν, LocallyCompactSpace (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν))) :
    PontryaginDual (RestrictedDirectProduct I_inf G H) ≃ₜ*
      RestrictedDirectProduct I_inf (fun ν ↦ PontryaginDual (G ν))
        (fun ν ↦ (H ν).pontryaginAnnihilator) :=
  { pontryaginDualRestrictedMulEquiv I_inf H hOpen with
    continuous_toFun := by
      exact (continuous_pontryaginDualRestrictedMulEquiv_pair I_inf H hOpen hCompact).1
    continuous_invFun := by
      exact (continuous_pontryaginDualRestrictedMulEquiv_pair I_inf H hOpen hCompact).2 }

lemma pontryaginDualRestrictedEquiv_def [∀ ν, LocallyCompactSpace (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (χ : PontryaginDual (RestrictedDirectProduct I_inf G H)) (ν : I) :
    pontryaginDualRestrictedEquiv I_inf H hOpen hCompact χ ν =
      PontryaginDual.map (singleFactor I_inf H ν) χ := rfl

@[simp, grind =]
theorem pontryaginDualRestrictedEquiv_apply [∀ ν, LocallyCompactSpace (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (χ : PontryaginDual (RestrictedDirectProduct I_inf G H)) (ν : I) (g : G ν) :
    pontryaginDualRestrictedEquiv I_inf H hOpen hCompact χ ν g = χ (singleFactor I_inf H ν g) :=
  rfl

@[simp, grind =]
theorem pontryaginDualRestrictedEquiv_symm_apply [∀ ν, LocallyCompactSpace (G ν)]
    (hOpen : ∀ ν ∉ I_inf, IsOpen (H ν : Set (G ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (H ν : Set (G ν)))
    (ψ : RestrictedDirectProduct I_inf (fun ν ↦ PontryaginDual (G ν))
      (fun ν ↦ (H ν).pontryaginAnnihilator))
    (y : RestrictedDirectProduct I_inf G H) :
    (pontryaginDualRestrictedEquiv I_inf H hOpen hCompact).symm ψ y = ∏ᶠ ν, ψ ν (y ν) := by
  rfl

/-- When the local groups `A ν` are locally compact abelian topological groups and `K ν`
(`ν ∉ I_inf`) are compact open subgroups, the dual reference subgroups `(K ν).pontryaginAnnihilator`
are themselves compact and open in `PontryaginDual (A ν)`. -/
theorem isCompact_and_isOpen_pontryaginAnnihilator_of_notMem
    {A : I → Type*} [∀ ν, CommGroup (A ν)] [∀ ν, TopologicalSpace (A ν)]
    [∀ ν, IsTopologicalGroup (A ν)] [∀ ν, LocallyCompactSpace (A ν)] (K : ∀ ν, Subgroup (A ν))
    (hOpen : ∀ ν ∉ I_inf, IsOpen (K ν : Set (A ν)))
    (hCompact : ∀ ν ∉ I_inf, IsCompact (K ν : Set (A ν))) {ν : I} (hν : ν ∉ I_inf) :
    IsCompact ((K ν).pontryaginAnnihilator : Set (PontryaginDual (A ν))) ∧
      IsOpen ((K ν).pontryaginAnnihilator : Set (PontryaginDual (A ν))) := by
  have _ : CompactSpace (K ν).pontryaginAnnihilator :=
    Subgroup.compactSpace_pontryaginAnnihilator_of_openSubgroup ⟨K ν, hOpen ν hν⟩
  exact ⟨isCompact_iff_compactSpace.mpr inferInstance,
    Subgroup.isOpen_pontryaginAnnihilator_of_isCompact (hCompact ν hν)⟩

end DualIsomorphism

/-! ### Section 6: Source Discrepancy Counterexamples and Non-Degenerate Benchmark -/

section Counterexamples

private lemma mul_two_inj : Injective (fun k : ℕ ↦ 2 * k) :=
  fun k₁ k₂ (h : 2 * k₁ = 2 * k₂) ↦ by omega
private lemma mul_two_add_one_inj : Injective (fun k : ℕ ↦ 2 * k + 1) :=
  fun k₁ k₂ (h : 2 * k₁ + 1 = 2 * k₂ + 1) ↦ by omega

private lemma infinite_even_nat : {n : ℕ | n % 2 = 0}.Infinite :=
  (Set.infinite_range_of_injective mul_two_inj).mono <| by
    rintro _ ⟨k, rfl⟩; exact Nat.mul_mod_right 2 k

private lemma infinite_odd_nat : {n : ℕ | n % 2 = 1}.Infinite :=
  (Set.infinite_range_of_injective mul_two_add_one_inj).mono <| by
    rintro _ ⟨k, rfl⟩; change (2 * k + 1) % 2 = 1; omega

/-- **Counterexample to literal `"for infinitely many \nu"` in the restricted product carrier**: on
the discrete locally compact Hausdorff groups `G n = Multiplicative ℤ` with compact open subgroups
`H n = ⊥`, the subset `{x | {n | x n ∈ ⊥}.Infinite}` is not closed under multiplication. -/
theorem not_mul_mem_infinite_mem_bot :
    ∃ x y : ∀ _ : ℕ, Multiplicative ℤ,
      {n : ℕ | x n ∈ (⊥ : Subgroup (Multiplicative ℤ))}.Infinite ∧
      {n : ℕ | y n ∈ (⊥ : Subgroup (Multiplicative ℤ))}.Infinite ∧
      ¬ {n : ℕ | (x * y) n ∈ (⊥ : Subgroup (Multiplicative ℤ))}.Infinite := by
  let x : ∀ _ : ℕ, Multiplicative ℤ := fun n ↦ if n % 2 = 0 then 1 else Multiplicative.ofAdd 1
  let y : ∀ _ : ℕ, Multiplicative ℤ := fun n ↦ if n % 2 = 0 then Multiplicative.ofAdd 1 else 1
  refine ⟨x, y, infinite_even_nat.mono fun n hn ↦ by simp [x, hn],
    infinite_odd_nat.mono fun n hn ↦ by simp [y, hn], ?_⟩
  have hemp : {n : ℕ | (x * y) n ∈ (⊥ : Subgroup (Multiplicative ℤ))} = ∅ := by
    ext n; simp only [Pi.mul_apply, Subgroup.mem_bot, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false]; by_cases hn : n % 2 = 0 <;> simp [x, y, hn]
  rw [hemp]; exact Set.not_infinite.mpr Set.finite_empty

/-- **Counterexample to literal `"for infinitely many \nu"` in the identity neighborhood basis**:
on `G n = Multiplicative (ZMod 2)` with compact open subgroups `H n = ⊤`, setting `N n = ⊤` for
even `n` and `N n = {1}` for odd `n` yields open neighborhoods of `1` equal to `H n` for infinitely
many `n` whose product box is not a neighborhood of `1` in the restricted direct product. -/
theorem not_mem_nhds_one_of_infinite_eq_subgroup :
    ∃ N : ∀ _ : ℕ, Set (Multiplicative (ZMod 2)),
      (∀ n, N n ∈ 𝓝 (1 : Multiplicative (ZMod 2))) ∧
      {n : ℕ | N n = ((⊤ : Subgroup (Multiplicative (ZMod 2))) :
        Set (Multiplicative (ZMod 2)))}.Infinite ∧
      {x : RestrictedDirectProduct (∅ : Finset ℕ)
        (fun _ : ℕ ↦ Multiplicative (ZMod 2)) (fun _ ↦ ⊤) | ∀ n, x n ∈ N n} ∉
        𝓝 (1 : RestrictedDirectProduct (∅ : Finset ℕ)
          (fun _ : ℕ ↦ Multiplicative (ZMod 2)) (fun _ ↦ ⊤)) := by
  let G₂ : ℕ → Type := fun _ ↦ Multiplicative (ZMod 2)
  let H₂ : ∀ n, Subgroup (G₂ n) := fun _ ↦ ⊤
  have hOpen₂ : ∀ n ∉ (∅ : Finset ℕ), IsOpen (H₂ n : Set (G₂ n)) := fun _ _ ↦ isOpen_univ
  let N : ∀ n, Set (G₂ n) := fun n ↦ if n % 2 = 0 then Set.univ else {1}
  refine ⟨N, fun n ↦ (isOpen_discrete (N n)).mem_nhds (by dsimp [N]; split_ifs <;> simp),
    infinite_even_nat.mono fun n hn ↦ by simp [N, hn], fun hmem ↦ ?_⟩
  obtain ⟨M, ⟨hM1, hMcof⟩, hMN⟩ := (hasBasis_nhds_one (∅ : Finset ℕ) H₂ hOpen₂).mem_iff.mp hmem
  obtain ⟨m, hm_odd, hm_not_compl⟩ := (infinite_odd_nat.sdiff (mem_cofinite.mp hMcof)).nonempty
  have hmM : M m = (H₂ m : Set (G₂ m)) := not_not.mp hm_not_compl
  let x := singleFactor (∅ : Finset ℕ) H₂ m (Multiplicative.ofAdd (1 : ZMod 2))
  have hxM : x ∈ {z : RestrictedDirectProduct (∅ : Finset ℕ) G₂ H₂ | ∀ n, z n ∈ M n} := fun n ↦ by
    by_cases hnm : n = m
    · subst hnm; have hMm : M n = Set.univ := by simpa [H₂] using hmM
      simp [hMm]
    · simp only [x, singleFactor_apply_of_ne (∅ : Finset ℕ) H₂ _ hnm]
      exact mem_of_mem_nhds (hM1 n)
  have hxNm : x m ∈ N m := hMN hxM m
  have hodd_ne : m % 2 ≠ 0 := by have hmod : m % 2 = 1 := hm_odd; omega
  have hNm : N m = {1} := by simp [N, hodd_ne]
  rw [hNm, Set.mem_singleton_iff, singleFactor_apply_same] at hxNm
  exact one_ne_zero (Multiplicative.ofAdd.injective hxNm)

/-- **Counterexample to literal `"for infinitely many \nu"` in the compact-closure criterion**: on
the discrete locally compact Hausdorff groups `G n = Multiplicative (ZMod 2)` with compact open
subgroups `H n = ⊥`, there exist compact sets `K n` equal to `H n` for infinitely many `n` and a
subgroup `Y` contained in `{x | ∀ n, x n ∈ K n}` whose closure is not compact. -/
theorem exists_infinite_eq_subgroup_not_isCompact_closure :
    ∃ (K : ∀ _ : ℕ, Set (Multiplicative (ZMod 2)))
      (Y : Subgroup (RestrictedDirectProduct (∅ : Finset ℕ)
        (fun _ : ℕ ↦ Multiplicative (ZMod 2)) (fun _ ↦ ⊥))),
      (∀ n, IsCompact (K n)) ∧
      {n : ℕ | K n = ((⊥ : Subgroup (Multiplicative (ZMod 2))) :
        Set (Multiplicative (ZMod 2)))}.Infinite ∧
      (Y : Set (RestrictedDirectProduct (∅ : Finset ℕ)
        (fun _ : ℕ ↦ Multiplicative (ZMod 2)) (fun _ ↦ ⊥))) ⊆
        {x : RestrictedDirectProduct (∅ : Finset ℕ)
          (fun _ : ℕ ↦ Multiplicative (ZMod 2)) (fun _ ↦ ⊥) | ∀ n, x n ∈ K n} ∧
      ¬ IsCompact (closure (Y : Set (RestrictedDirectProduct (∅ : Finset ℕ)
        (fun _ : ℕ ↦ Multiplicative (ZMod 2)) (fun _ ↦ ⊥)))) := by
  let G₂ : ℕ → Type := fun _ ↦ Multiplicative (ZMod 2)
  let H₂ : ∀ n, Subgroup (G₂ n) := fun _ ↦ ⊥
  let K : ∀ n, Set (G₂ n) := fun n ↦ if n % 2 = 0 then {1} else Set.univ
  let Y : Subgroup (RestrictedDirectProduct (∅ : Finset ℕ) G₂ H₂) :=
    { carrier := {x | ∀ n, n % 2 = 0 → x n = 1}
      one_mem' := fun _ _ ↦ rfl
      mul_mem' := fun hx hy n hn ↦ by simp [hx n hn, hy n hn]
      inv_mem' := fun hx n hn ↦ by simp [hx n hn] }
  refine ⟨K, Y, fun n ↦ (Set.toFinite (K n)).isCompact,
    infinite_even_nat.mono fun n hn ↦ ?_,
    fun x hx n ↦ by by_cases hn : n % 2 = 0 <;> simp [K, hn, hx n], ?_⟩
  · have hmod : n % 2 = 0 := hn
    change (if n % 2 = 0 then ({1} : Set (G₂ n)) else Set.univ) = {1}
    exact ite_eq_left_iff.mpr fun h ↦ (h hmod).elim
  · have href : refSubgroup (∅ : Finset ℕ) H₂ = fun _ ↦ (⊥ : Subgroup (Multiplicative (ZMod 2))) :=
      by ext n x; simp [H₂]
    have _ : DiscreteTopology (RestrictedDirectProduct (∅ : Finset ℕ) G₂ H₂) := by
      change DiscreteTopology (Πʳ n, [Multiplicative (ZMod 2),
        (refSubgroup (∅ : Finset ℕ) H₂ n : Set (Multiplicative (ZMod 2)))])
      rw [href]; infer_instance
    intro hcomp
    have hYfin : (Y : Set _).Finite := hcomp.finite_of_discrete.subset subset_closure
    let f : ℕ → RestrictedDirectProduct (∅ : Finset ℕ) G₂ H₂ := fun k ↦
      singleFactor (∅ : Finset ℕ) H₂ (2 * k + 1) (Multiplicative.ofAdd (1 : ZMod 2))
    have hf_inj : Injective f := fun k₁ k₂ hk ↦ by
      by_contra hne
      have hne_odd : 2 * k₁ + 1 ≠ 2 * k₂ + 1 := by omega
      have hval := congrArg (fun z : RestrictedDirectProduct (∅ : Finset ℕ) G₂ H₂ ↦
        z (2 * k₁ + 1)) hk
      simp only [f, singleFactor_apply_same,
        singleFactor_apply_of_ne (∅ : Finset ℕ) H₂ _ hne_odd] at hval
      exact one_ne_zero (Multiplicative.ofAdd.injective hval)
    have hrange_sub : Set.range f ⊆ (Y : Set _) := by
      rintro _ ⟨k, rfl⟩ n hn; have hmod : n % 2 = 0 := hn
      exact singleFactor_apply_of_ne (∅ : Finset ℕ) H₂ _ (by omega)
    exact (Set.infinite_range_of_injective hf_inj) (hYfin.subset hrange_sub)

private lemma zmodTwo_sign_mul (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℂˣ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
  have h : (if a + b = 0 then (1 : ℤ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
    revert a b; decide
  apply Units.ext
  simpa only [apply_ite ((↑) : ℂˣ → ℂ), Units.val_mul, Units.val_one, Units.val_neg,
    apply_ite (Int.cast : ℤ → ℂ), Int.cast_one, Int.cast_neg, Int.cast_mul] using
    congrArg (Int.cast : ℤ → ℂ) h

private def zmodTwoSignChar : GroupCharacter (Multiplicative (ZMod 2)) where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else -1
  map_one' := by simp
  map_mul' := by
    intro x y
    simpa [toAdd_mul] using zmodTwo_sign_mul (Multiplicative.toAdd x) (Multiplicative.toAdd y)
  continuous_toFun := continuous_of_discreteTopology

private lemma zmodTwoSignChar_apply (x : Multiplicative (ZMod 2)) :
    zmodTwoSignChar x = if Multiplicative.toAdd x = 0 then 1 else -1 := rfl

/-- **Counterexample to literal `"for infinitely many \nu"` in local character assembly**: on
`G n = Multiplicative (ZMod 2)` with compact open subgroups `H n = ⊤`, choosing `χ n = 1` for even
`n` and the nontrivial sign character for odd `n` makes `χ n` trivial on `H n` for infinitely many
`n`, yet no continuous character `Ψ` on the restricted direct product restricts to `χ n` along
every coordinate, and `y ↦ ∏ᶠ n, χ n (y n)` fails to be multiplicative. -/
theorem exists_infinite_trivial_on_subgroup_no_character_extension :
    ∃ χ : ∀ _ : ℕ, GroupCharacter (Multiplicative (ZMod 2)),
      {n : ℕ | ∀ h ∈ (⊤ : Subgroup (Multiplicative (ZMod 2))), χ n h = 1}.Infinite ∧
      (¬ ∃ Ψ : GroupCharacter (RestrictedDirectProduct (∅ : Finset ℕ)
          (fun _ : ℕ ↦ Multiplicative (ZMod 2)) (fun _ ↦ ⊤)),
        ∀ n g, Ψ (singleFactor (∅ : Finset ℕ) (fun _ ↦ ⊤) n g) = χ n g) ∧
      (∃ u v : RestrictedDirectProduct (∅ : Finset ℕ)
          (fun _ : ℕ ↦ Multiplicative (ZMod 2)) (fun _ ↦ ⊤),
        (∏ᶠ n, χ n ((u * v) n)) ≠ (∏ᶠ n, χ n (u n)) * (∏ᶠ n, χ n (v n))) := by
  let G₂ : ℕ → Type := fun _ ↦ Multiplicative (ZMod 2)
  let H₂ : ∀ n, Subgroup (G₂ n) := fun _ ↦ ⊤
  have hOpen₂ : ∀ n ∉ (∅ : Finset ℕ), IsOpen (H₂ n : Set (G₂ n)) := fun _ _ ↦ isOpen_univ
  let χ : ∀ n, GroupCharacter (G₂ n) := fun n ↦ if n % 2 = 0 then 1 else zmodTwoSignChar
  have hχ_odd : ∀ n, n % 2 ≠ 0 → χ n = zmodTwoSignChar :=
    fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ (hn h).elim
  have hneg1_ne : (-1 : ℂˣ) ≠ 1 := fun h ↦ by
    have hval : (-1 : ℂ) = 1 := congrArg Units.val h; norm_num at hval
  have hsign_one : zmodTwoSignChar (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
    rw [zmodTwoSignChar_apply, toAdd_ofAdd]
    exact ite_eq_right_iff.mpr fun h ↦ (one_ne_zero h).elim
  refine ⟨χ, infinite_even_nat.mono fun n hn _ _ ↦ by have hmod : n % 2 = 0 := hn; simp [χ, hmod],
    ?_, ?_⟩
  · rintro ⟨Ψ, hΨ⟩
    have hev := eventually_character_eq_one_on_subgroup (∅ : Finset ℕ) H₂ hOpen₂ Ψ
    obtain ⟨m, hm_odd, hm_not_compl⟩ :=
      (infinite_odd_nat.sdiff (mem_cofinite.mp hev)).nonempty
    have h1 := (not_not.mp hm_not_compl) (Multiplicative.ofAdd (1 : ZMod 2)) trivial
    have hodd_if : m % 2 ≠ 0 := by have hmod : m % 2 = 1 := hm_odd; omega
    rw [hΨ, hχ_odd m hodd_if, hsign_one] at h1
    exact hneg1_ne h1
  · let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    let u : RestrictedDirectProduct (∅ : Finset ℕ) G₂ H₂ :=
      ⟨fun n ↦ if n = 1 then 1 else g₁, .of_forall fun _ ↦ by simp [H₂]⟩
    have hu_apply : ∀ n, u n = if n = 1 then 1 else g₁ := fun _ ↦ rfl
    let v : RestrictedDirectProduct (∅ : Finset ℕ) G₂ H₂ := singleFactor (∅ : Finset ℕ) H₂ 1 g₁
    refine ⟨u, v, ?_⟩
    have hsupp_uv : (Function.mulSupport fun n ↦ χ n ((u * v) n)).Infinite := by
      refine (Set.infinite_range_of_injective mul_two_add_one_inj).mono ?_
      rintro _ ⟨k, rfl⟩; rw [Function.mem_mulSupport]
      have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
      have hcoord : (u * v) (2 * k + 1) = g₁ := by
        rw [RestrictedProduct.mul_apply, hu_apply]
        by_cases hk : 2 * k + 1 = 1
        · rw [hk, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
            singleFactor_apply_same (∅ : Finset ℕ) H₂ 1 g₁, one_mul]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim,
            singleFactor_apply_of_ne (∅ : Finset ℕ) H₂ g₁ hk, mul_one]
      rw [hχ_odd _ hodd, hcoord]
      exact hsign_one.symm ▸ hneg1_ne
    have hsupp_u : (Function.mulSupport fun n ↦ χ n (u n)).Infinite := by
      have hinj2 : Injective (fun k : ℕ ↦ 2 * (k + 1) + 1) :=
        fun k₁ k₂ (h : 2 * (k₁ + 1) + 1 = 2 * (k₂ + 1) + 1) ↦ by omega
      refine (Set.infinite_range_of_injective hinj2).mono ?_
      rintro _ ⟨k, rfl⟩; rw [Function.mem_mulSupport]
      have hodd : (2 * (k + 1) + 1) % 2 ≠ 0 := by omega
      have hne1 : 2 * (k + 1) + 1 ≠ 1 := by omega
      rw [hχ_odd _ hodd, hu_apply, ite_eq_right_iff.mpr fun h ↦ (hne1 h).elim]
      exact hsign_one.symm ▸ hneg1_ne
    have hprod_v : (∏ᶠ n, χ n (v n)) = -1 := by
      rw [finprod_eq_single _ 1]
      · rw [hχ_odd 1 (by omega), singleFactor_apply_same (∅ : Finset ℕ) H₂ 1 g₁]; exact hsign_one
      · intro n hn; rw [singleFactor_apply_of_ne (∅ : Finset ℕ) H₂ g₁ hn, _root_.map_one]
    rw [finprod_of_infinite_mulSupport hsupp_uv, finprod_of_infinite_mulSupport hsupp_u, hprod_v,
      one_mul]
    exact hneg1_ne.symm

end Counterexamples

/-! ### Section 7: Non-Degenerate Adelic-Style Benchmark -/

section Benchmark

/-- Non-degenerate mixed archimedean / non-archimedean test family indexed by `Unit ⊕ ℕ`, with
`Multiplicative ℝ` at the archimedean place `Sum.inl ()` and `Circle × Multiplicative ℤ` at each
non-archimedean index `Sum.inr n`. -/
@[nolint defsWithUnderscore] abbrev AdelicBenchmarkGroup : Unit ⊕ ℕ → Type
  | Sum.inl _ => Multiplicative ℝ
  | Sum.inr _ => Circle × Multiplicative ℤ

/-- Commutative group instance on each `AdelicBenchmarkGroup` factor. -/
@[nolint defsWithUnderscore]
instance instCommGroupAdelicBenchmarkGroup : ∀ ν, CommGroup (AdelicBenchmarkGroup ν)
  | Sum.inl _ => inferInstanceAs (CommGroup (Multiplicative ℝ))
  | Sum.inr _ => inferInstanceAs (CommGroup (Circle × Multiplicative ℤ))

/-- Topological space instance on each `AdelicBenchmarkGroup` factor. -/
@[nolint defsWithUnderscore]
instance instTopologicalSpaceAdelicBenchmarkGroup : ∀ ν, TopologicalSpace (AdelicBenchmarkGroup ν)
  | Sum.inl _ => inferInstanceAs (TopologicalSpace (Multiplicative ℝ))
  | Sum.inr _ => inferInstanceAs (TopologicalSpace (Circle × Multiplicative ℤ))

/-- Topological group instance on each `AdelicBenchmarkGroup` factor. -/
instance instIsTopologicalGroupAdelicBenchmarkGroup :
    ∀ ν, IsTopologicalGroup (AdelicBenchmarkGroup ν)
  | Sum.inl _ => inferInstanceAs (IsTopologicalGroup (Multiplicative ℝ))
  | Sum.inr _ => inferInstanceAs (IsTopologicalGroup (Circle × Multiplicative ℤ))

/-- Local compactness instance on each `AdelicBenchmarkGroup` factor. -/
instance instLocallyCompactSpaceAdelicBenchmarkGroup :
    ∀ ν, LocallyCompactSpace (AdelicBenchmarkGroup ν)
  | Sum.inl _ => inferInstanceAs (LocallyCompactSpace (Multiplicative ℝ))
  | Sum.inr _ => inferInstanceAs (LocallyCompactSpace (Circle × Multiplicative ℤ))

/-- Hausdorff instance on each `AdelicBenchmarkGroup` factor. -/
instance instT2SpaceAdelicBenchmarkGroup : ∀ ν, T2Space (AdelicBenchmarkGroup ν)
  | Sum.inl _ => inferInstanceAs (T2Space (Multiplicative ℝ))
  | Sum.inr _ => inferInstanceAs (T2Space (Circle × Multiplicative ℤ))

/-- Compact open subgroups `Circle × {1}` at each non-archimedean index `Sum.inr n`. -/
@[nolint defsWithUnderscore]
def adelicBenchmarkSubgroup : ∀ ν : Unit ⊕ ℕ, Subgroup (AdelicBenchmarkGroup ν)
  | Sum.inl _ => ⊤
  | Sum.inr _ => (⊤ : Subgroup Circle).prod (⊥ : Subgroup (Multiplicative ℤ))

/-- Joint non-vacuity verification: on `AdelicBenchmarkGroup` away from `{Sum.inl ()}`, all
openness and compactness hypotheses of Sections 1.1 and 1.2 hold simultaneously, yielding a locally
compact Hausdorff restricted direct product whose Pontryagin dual is topologically isomorphic to
the restricted direct product of the local duals. -/
theorem adelicBenchmark_locallyCompact_and_selfConsistent :
    LocallyCompactSpace (RestrictedDirectProduct ({Sum.inl ()} : Finset (Unit ⊕ ℕ))
      AdelicBenchmarkGroup adelicBenchmarkSubgroup) ∧
    Nonempty (PontryaginDual (RestrictedDirectProduct ({Sum.inl ()} : Finset (Unit ⊕ ℕ))
      AdelicBenchmarkGroup adelicBenchmarkSubgroup) ≃ₜ*
      RestrictedDirectProduct ({Sum.inl ()} : Finset (Unit ⊕ ℕ))
        (fun ν ↦ PontryaginDual (AdelicBenchmarkGroup ν))
        (fun ν ↦ (adelicBenchmarkSubgroup ν).pontryaginAnnihilator)) := by
  have hOpen : ∀ ν ∉ ({Sum.inl ()} : Finset (Unit ⊕ ℕ)),
      IsOpen (adelicBenchmarkSubgroup ν : Set (AdelicBenchmarkGroup ν)) := by
    rintro (⟨⟩ | n) hν; · simp at hν
    dsimp [AdelicBenchmarkGroup, instTopologicalSpaceAdelicBenchmarkGroup, adelicBenchmarkSubgroup]
    rw [Subgroup.coe_prod, Subgroup.coe_top, Subgroup.coe_bot]
    exact isOpen_univ.prod (isOpen_discrete _)
  have hCompact : ∀ ν ∉ ({Sum.inl ()} : Finset (Unit ⊕ ℕ)),
      IsCompact (adelicBenchmarkSubgroup ν : Set (AdelicBenchmarkGroup ν)) := by
    rintro (⟨⟩ | n) hν; · simp at hν
    dsimp [AdelicBenchmarkGroup, instTopologicalSpaceAdelicBenchmarkGroup, adelicBenchmarkSubgroup]
    rw [Subgroup.coe_prod, Subgroup.coe_top, Subgroup.coe_bot]
    exact isCompact_univ.prod isCompact_singleton
  exact ⟨locallyCompactSpace_restrictedDirectProduct _ _ hOpen hCompact,
    ⟨pontryaginDualRestrictedEquiv _ _ hOpen hCompact⟩⟩
end Benchmark
end Papers.arxiv_2307_12007
