module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Mizell, James Oxley, "Matroids
   Arising From Nested Sequences of Flats In Projective And Affine Geometries",
   arXiv:2307.02423, https://arxiv.org/abs/2307.02423, DOI: https://doi.org/10.37236/12183.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Matroid.Connectivity
public import PaperLib.Combinatorics.Matroid.InducedMinor
public import Papers.arxiv_2307_02423.Defs
import PaperLib.LinearAlgebra.Projectivization.Frame
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Projection

/-!
# Preliminary Results for Projective Targets (arXiv:2307.02423)

This module formalizes Section 2 ("Preliminary Results") of Matthew Mizell and James Oxley
(`arXiv:2307.02423`) under standard Lean axioms on the canonical projective geometry matroid
`projGeom K r` (`projGeomMatroid K (Fin r → K)`).

## Main declarations

- **Isomorphism and ambient-flat transport**:
  `Papers.«arxiv-2307.02423».isFlatTarget_iso_image_iff`,
  `Papers.«arxiv-2307.02423».IsFlatTarget.of_restrict_flat`,
  `Papers.«arxiv-2307.02423».IsFlatTarget.inter_flat_self`,
  `Papers.«arxiv-2307.02423».projTarget_change_ambient_dim`.
- **Rank-sequence uniqueness of projective targets**:
  `Papers.«arxiv-2307.02423».projTarget_isIso_of_rk_eq`,
  `Papers.«arxiv-2307.02423».projTarget_of_projGeom_iso`,
  `Papers.«arxiv-2307.02423».projTarget_exists_of_isIso_rank_le`.
- **Closure under induced restrictions**:
  `Papers.«arxiv-2307.02423».IsFlatTarget.proj_inter_flat`,
  `Papers.«arxiv-2307.02423».projTarget_closed_under_inducedRestriction`,
  `Papers.«arxiv-2307.02423».projTarget_closed_under_inducedRestriction_self`.
- **Full-rank green/red flat dichotomy**:
  `Papers.«arxiv-2307.02423».projTarget_fullRank_dichotomy`,
  `Papers.«arxiv-2307.02423».TwoColoring.isGreenFlat_iff_not_isRedFlat`,
  `Papers.«arxiv-2307.02423».TwoColoring.not_isGreenFlat_and_isRedFlat`.
- **Closure under simplified contractions and induced minors**:
  `Papers.«arxiv-2307.02423».projTarget_contract_elem`,
  `Papers.«arxiv-2307.02423».projTarget_simplifyContract`,
  `Papers.«arxiv-2307.02423».projTarget_closed_under_inducedMinor`.
- **Connectedness of projective targets**:
  `Papers.«arxiv-2307.02423».projTarget_connected_or_isIso_unif_two_two`,
  `Papers.«arxiv-2307.02423».projTarget_connected`,
  `Papers.«arxiv-2307.02423».projTarget_connected_of_not_unif_two_two`.
- **Complementary rank and dimension bounds for minimal non-targets**:
  `Papers.«arxiv-2307.02423».projMinimalNonTarget_rk_eq`,
  `Papers.«arxiv-2307.02423».projMinimalNonTarget_rk_compl_eq`,
  `Papers.«arxiv-2307.02423».TwoColoring.isMinimalNonTarget_iff`,
  `Papers.«arxiv-2307.02423».projMinimalNonTarget_two_le_r`,
  `Papers.«arxiv-2307.02423».projMinimalNonTarget_three_le_r_of_card_two`,
  `Papers.«arxiv-2307.02423».projMinimalNonTarget_three_le_r_of_no_unif_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.02423`), lines 105–165:
- Lines 108–114 (Proposition `projwelldefined`): `projTarget_isIso_of_rk_eq`,
  `projTarget_of_projGeom_iso`, `projTarget_change_ambient_dim`, and
  `projTarget_exists_of_isIso_rank_le`.
- Lines 117–119 (Lemma `targetinudcedres`): `IsFlatTarget.proj_inter_flat`,
  `projTarget_closed_under_inducedRestriction`, and
  `projTarget_closed_under_inducedRestriction_self`.
- Lines 121–128 (Lemma `fullrank` and green/red flats): `projTarget_fullRank_dichotomy`,
  `TwoColoring.isGreenFlat_iff_not_isRedFlat`, and `TwoColoring.not_isGreenFlat_and_isRedFlat`.
- Lines 129–145 (Proposition `targetcontraction` and induced-minor corollary):
  `projTarget_contract_elem`, `projTarget_simplifyContract`, and
  `projTarget_closed_under_inducedMinor`.
- Lines 147–153 (Connectedness lemma): `projTarget_connected_or_isIso_unif_two_two`,
  `projTarget_connected`, and `projTarget_connected_of_not_unif_two_two`.
- Lines 155–163 (Lemma `rankcomp`): `projMinimalNonTarget_rk_eq`,
  `projMinimalNonTarget_rk_compl_eq`, `TwoColoring.isMinimalNonTarget_iff`, and sharp dimension
  lower bounds.

## Formalization notes

- In Lemma `fullrank` (`main.tex` lines 121–126), the empty flat `F = ∅` (explicitly included
  among flats at `main.tex` line 71) satisfies `r(G ∩ ∅) = r(R ∩ ∅) = 0 = r(∅)`, so both color
  intersections have rank `r(F)`. Accordingly, `projTarget_fullRank_dichotomy`,
  `TwoColoring.isGreenFlat_iff_not_isRedFlat`, and `TwoColoring.not_isGreenFlat_and_isRedFlat`
  include the explicit nonemptiness guard `F.Nonempty`.
-/

public section

namespace Papers.arxiv_2307_02423

open Set Matroid
open scoped LinearAlgebra.Projectivization

/-! ### 1. Isomorphism Transport and Ambient-Flat Lifting for Flat Targets -/

section IsoAndAmbient

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

/-- Bundled matroid isomorphisms preserve nested sequences of flats. -/
theorem isNestedFlatSeq_iso_image (e : M.Iso N) {F : ℕ → Set α} {k : ℕ}
    (hF : IsNestedFlatSeq M F k) : IsNestedFlatSeq N (fun i ↦ e.image (F i)) k :=
  isNestedFlatSeq_iff.mpr ⟨by rw [hF.zero_eq, e.image_empty], by rw [hF.last_eq, e.image_ground],
    fun _ _ hij hjk ↦ e.image_mono (hF.mono hij hjk),
    fun _ hi ↦ (e.isFlat_image_iff (hF.subset_ground hi)).mpr (hF.isFlat hi)⟩

/-- Bundled matroid isomorphisms commute with `nestedUnion`. -/
theorem iso_image_nestedUnion (e : M.Iso N) (F : ℕ → Set α) (k : ℕ) :
    e.image (nestedUnion F k) = nestedUnion (fun i ↦ e.image (F i)) k := by
  induction k with
  | zero => simp [e.image_empty]
  | succ m ih => rw [nestedUnion_succ, nestedUnion_succ]; split_ifs <;>
      simp [e.image_union, e.image_sdiff, ih]

/-- Forward transport of `IsFlatTarget` along a bundled matroid isomorphism. -/
theorem isFlatTarget_iso_image (e : M.Iso N) {G : Set α} (hG : IsFlatTarget M G) :
    IsFlatTarget N (e.image G) := by
  obtain ⟨k, F, hF, rfl⟩ := isFlatTarget_iff.mp hG
  exact isFlatTarget_iff.mpr
    ⟨k, fun i ↦ e.image (F i), isNestedFlatSeq_iso_image e hF, iso_image_nestedUnion e F k⟩

/-- Equivalence of `IsFlatTarget` across a bundled matroid isomorphism for `G ⊆ M.E`. -/
theorem isFlatTarget_iso_image_iff (e : M.Iso N) {G : Set α} (hG : G ⊆ M.E) :
    IsFlatTarget N (e.image G) ↔ IsFlatTarget M G :=
  ⟨fun h ↦ e.symm_image_image hG ▸ isFlatTarget_iso_image e.symm h, isFlatTarget_iso_image e⟩

private lemma nestedUnion_congr_lt {F₁ F₂ : ℕ → Set α} {k : ℕ} (h : ∀ i ≤ k, F₁ i = F₂ i) :
    nestedUnion F₁ k = nestedUnion F₂ k := by
  ext x; simp only [mem_nestedUnion_iff]
  exact ⟨fun ⟨i, hi, he, hx⟩ ↦ ⟨i, hi, he, by rwa [← h (i + 1) hi, ← h i hi.le]⟩,
    fun ⟨i, hi, he, hx⟩ ↦ ⟨i, hi, he, by rwa [h (i + 1) hi, h i hi.le]⟩⟩

/-- Every flat target of a flat restriction `M ↾ F` is already a flat target of `M`. -/
theorem IsFlatTarget.of_restrict_flat {F G : Set α} (hF : M.IsFlat F)
    (hG : IsFlatTarget (M ↾ F) G) : IsFlatTarget M G := by
  classical
  obtain ⟨k, E, hE, rfl⟩ := isFlatTarget_iff.mp hG
  have hEF (i : ℕ) (hi : i ≤ k) : M.IsFlat (E i) := hF.of_isFlat_restrict (hE.isFlat hi)
  have hsubF (i : ℕ) (hi : i ≤ k) : E i ⊆ F := (hE.isFlat hi).subset_ground
  have hEk : E k = F := by simpa [restrict_ground_eq] using hE.last_eq
  let E₁ : ℕ → Set α := fun i ↦ if i ≤ k then E i else F
  have hE₁_eq (i : ℕ) (hi : i ≤ k) : E₁ i = E i := ite_eq_left_iff.mpr fun h ↦ (h hi).elim
  have hU₁ : nestedUnion E₁ (k + 1) = nestedUnion E k := by
    rw [nestedUnion_succ, nestedUnion_congr_lt hE₁_eq]
    have hdiff : E₁ (k + 1) \ E₁ k = ∅ := by simp [E₁, hEk]
    split_ifs <;> simp [hdiff]
  let m : ℕ := if Even k then k + 1 else k
  have hm_odd : ¬ Even m := by
    dsimp only [m]; split_ifs with hk
    · obtain ⟨t, rfl⟩ := hk; rintro ⟨s, hs⟩; omega
    · exact hk
  let E' : ℕ → Set α := fun i ↦ if i ≤ m then E₁ i else M.E
  refine isFlatTarget_iff.mpr ⟨m + 1, E', isNestedFlatSeq_iff.mpr
    ⟨by simp [E', E₁, hE.zero_eq], by simp [E'], fun i j hij _ ↦ ?_, fun i _ ↦ ?_⟩, ?_⟩
  · dsimp only [E', E₁]; split_ifs with hi1 hi2 hj1 hj2
    · exact hE.mono hij hj2
    · exact hsubF i hi2
    · exact (hsubF i hi2).trans hF.subset_ground
    · omega
    · exact Subset.rfl
    · exact hF.subset_ground
    · omega
    · omega
    · exact Subset.rfl
  · dsimp only [E', E₁]; split_ifs <;> [exact hEF i ‹_›; exact hF; exact M.ground_isFlat]
  · rw [nestedUnion_succ, ite_eq_right_iff.mpr fun h ↦ (hm_odd h).elim,
      nestedUnion_congr_lt fun _ hi ↦ ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
    dsimp only [m]; split_ifs <;> [exact hU₁.symm; exact (nestedUnion_congr_lt hE₁_eq).symm]

/-- Intersecting a flat target `G` of `M` with any flat `F` of `M` yields a flat target of `M`. -/
theorem IsFlatTarget.inter_flat_self {F G : Set α} (hG : IsFlatTarget M G) (hF : M.IsFlat F) :
    IsFlatTarget M (G ∩ F) :=
  (hG.inter_flat hF).of_restrict_flat hF

end IsoAndAmbient

/-! ### 2. Projective Geometry Equivalences and Proposition `projwelldefined` -/

section ProjWellDefined

section MapIso

variable {K U V : Type*} [DivisionRing K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

private lemma mk_mem_setOf_rep_iff {W : Submodule K V} {v : V} (hv : v ≠ 0) :
    (Projectivization.mk K v hv).rep ∈ W ↔ v ∈ W := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  refine ⟨fun h ↦ ?_, fun h ↦ hc ▸ W.smul_mem c.1 h⟩
  rw [show v = (c⁻¹ : Kˣ) • (Projectivization.mk K v hv).rep by rw [← hc, inv_smul_smul]]
  exact W.smul_mem (c⁻¹ : Kˣ).1 h

private noncomputable def projGeomMapEquivSet (g : U →ₗ[K] V) (hg : Function.Injective g)
    {F : Set (ℙ K V)} (hrange : Set.range (Projectivization.map g hg) = F) :
    (projGeomMatroid K U).E ≃ ((projGeomMatroid K V) ↾ F).E :=
  have hι := Projectivization.map_injective g hg
  have hNE : ((projGeomMatroid K V) ↾ F).E = F := restrict_ground_eq
  { toFun := fun p ↦ ⟨Projectivization.map g hg p.1, hNE.symm.subset (hrange.subset ⟨p.1, rfl⟩)⟩
    invFun := fun q ↦ ⟨(hrange.symm.subset (hNE.subset q.2)).choose, mem_univ _⟩
    left_inv := fun p ↦ Subtype.ext (hι (hrange.symm.subset (hrange.subset ⟨p.1, rfl⟩)).choose_spec)
    right_inv := fun q ↦ Subtype.ext (hrange.symm.subset (hNE.subset q.2)).choose_spec }

private lemma projGeomMapEquivSet_coe (g : U →ₗ[K] V) (hg : Function.Injective g)
    {F : Set (ℙ K V)} (hrange : Set.range (Projectivization.map g hg) = F)
    (p : (projGeomMatroid K U).E) :
    ((projGeomMapEquivSet g hg hrange p : ((projGeomMatroid K V) ↾ F).E) : ℙ K V) =
      Projectivization.map g hg p.1 := rfl

private noncomputable def projGeomMatroidMapIso (g : U →ₗ[K] V) (hg : Function.Injective g)
    {F : Set (ℙ K V)} (hrange : Set.range (Projectivization.map g hg) = F) :
    (projGeomMatroid K U).Iso ((projGeomMatroid K V) ↾ F) :=
  Iso.ofForallIndep (projGeomMapEquivSet g hg hrange) fun I ↦ by
    classical
    let ι := Projectivization.map g hg
    have hNE : ((projGeomMatroid K V) ↾ F).E = F := restrict_ground_eq
    let f := projGeomMapEquivSet g hg hrange
    have hfI_sub : ((↑) '' (f '' I) : Set (ℙ K V)) ⊆ F := by
      rintro _ ⟨q, _, rfl⟩; exact hNE.subset q.2
    have himg_eq : ((↑) '' (f '' I) : Set (ℙ K V)) = ι '' ((↑) '' I) := by
      ext q; constructor
      · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
        exact ⟨x.1, ⟨x, hxI, rfl⟩, (projGeomMapEquivSet_coe g hg hrange x).symm⟩
      · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
        exact ⟨f x, ⟨x, hxI, rfl⟩, projGeomMapEquivSet_coe g hg hrange x⟩
    rw [restrict_indep_iff, and_iff_left hfI_sub, himg_eq, projGeomMatroid_indep_iff,
      projGeomMatroid_indep_iff]
    let e₁ : I ≃ ↥((↑) '' I : Set (ℙ K U)) := Equiv.Set.image Subtype.val I Subtype.val_injective
    let e₂ : I ≃ ↥(ι '' ((↑) '' I)) :=
      e₁.trans (Equiv.Set.image ι _ (Projectivization.map_injective g hg))
    rw [← linearIndependent_equiv e₁, ← linearIndependent_equiv e₂,
      ← LinearMap.linearIndependent_iff g (LinearMap.ker_eq_bot.mpr hg)]
    have hc_ex (x : I) : ∃ c : Kˣ, c • g x.1.1.rep = (ι x.1.1).rep := by
      have hne : g x.1.1.rep ≠ 0 := map_zero g ▸ hg.ne x.1.1.rep_ne_zero
      have hmk : Projectivization.mk K (g x.1.1.rep) hne = ι x.1.1 := by
        change Projectivization.mk K (g x.1.1.rep) hne = Projectivization.map g hg x.1.1
        conv_rhs => rw [← Projectivization.mk_rep x.1.1, Projectivization.map_mk]
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K (g x.1.1.rep) hne
      exact ⟨c, hc.trans (by rw [hmk])⟩
    choose c hc using hc_ex
    rw [show (g ∘ (fun x : ↥((↑) '' I : Set (ℙ K U)) ↦ x.1.rep) ∘ e₁) =
          fun x : I ↦ g x.1.1.rep from rfl,
        show ((fun q : ↥(ι '' ((↑) '' I)) ↦ q.1.rep) ∘ e₂) =
          fun x : I ↦ c x • g x.1.1.rep from funext fun x ↦ (hc x).symm]
    exact ⟨fun h ↦ h.units_smul c, fun h ↦ by
      convert h.units_smul c⁻¹ using 1
      ext x; simp only [Pi.smul_apply', Pi.inv_apply, inv_smul_smul]⟩

private lemma projGeomMatroidMapIso_image (g : U →ₗ[K] V) (hg : Function.Injective g)
    {F : Set (ℙ K V)} (hrange : Set.range (Projectivization.map g hg) = F) (X : Set (ℙ K U)) :
    (projGeomMatroidMapIso g hg hrange).image X = Projectivization.map g hg '' X := by
  ext y; rw [Iso.image_def, show (projGeomMatroidMapIso g hg hrange).toEquiv =
    projGeomMapEquivSet g hg hrange from Iso.ofForallIndep_toEquiv _ _]
  constructor
  · rintro ⟨_, ⟨⟨x, hx⟩, hxX, rfl⟩, rfl⟩
    exact ⟨x, hxX, projGeomMapEquivSet_coe g hg hrange ⟨x, hx⟩⟩
  · rintro ⟨x, hxX, rfl⟩
    exact ⟨projGeomMapEquivSet g hg hrange ⟨x, mem_univ x⟩, ⟨⟨x, mem_univ x⟩, hxX, rfl⟩,
      projGeomMapEquivSet_coe g hg hrange ⟨x, mem_univ x⟩⟩

private noncomputable def isoOfEq {α : Type*} {M₁ M₂ : Matroid α} (h : M₁ = M₂) : M₁.Iso M₂ :=
  h ▸ Iso.refl M₁

private lemma isoOfEq_image {α : Type*} {M₁ M₂ : Matroid α} (h : M₁ = M₂) {S : Set α}
    (hS : S ⊆ M₁.E) : (isoOfEq h).image S = S := by subst h; exact Iso.refl_image hS

private noncomputable def projGeomMatroidIsoOfLinearEquiv (φ : U ≃ₗ[K] V) :
    (projGeomMatroid K U).Iso (projGeomMatroid K V) :=
  (projGeomMatroidMapIso φ.toLinearMap φ.injective
    (show Set.range (Projectivization.map φ.toLinearMap φ.injective) = Set.univ from
      (Projectivization.mapEquiv φ).surjective.range_eq)).trans
    (isoOfEq (by rw [← projGeomMatroid_ground K V, restrict_ground_eq_self]))

private lemma projGeomMatroidIsoOfLinearEquiv_image (φ : U ≃ₗ[K] V) (X : Set (ℙ K U)) :
    (projGeomMatroidIsoOfLinearEquiv φ).image X = Projectivization.mapEquiv φ '' X := by
  change ((projGeomMatroidMapIso φ.toLinearMap φ.injective _).trans (isoOfEq _)).image X = _
  rw [Iso.trans_image, projGeomMatroidMapIso_image, isoOfEq_image _ (by simp [restrict_ground_eq])]
  rfl

private noncomputable def projGeomMatroidRestrictSubmoduleIso (W : Submodule K V)
    {F : Set (ℙ K V)} (hF : F = {x : ℙ K V | x.rep ∈ W}) :
    (projGeomMatroid K W).Iso ((projGeomMatroid K V) ↾ F) := by
  refine projGeomMatroidMapIso W.subtype W.injective_subtype ?_
  rw [hF]; ext x; refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨p, rfl⟩
    induction p using Projectivization.ind with | h u _ => exact (mk_mem_setOf_rep_iff _).mpr u.2
  · exact ⟨Projectivization.mk K ⟨x.rep, hx⟩ (fun h0 ↦ x.rep_ne_zero (congr_arg Subtype.val h0)),
      Projectivization.mk_rep x⟩

end MapIso

private noncomputable def projGeomRestrictFlatIso {K : Type*} [Field K] {r : ℕ}
    {F : Set (ℙ K (Fin r → K))} (hF : (projGeom K r).IsFlat F) :
    ((projGeom K r) ↾ F).Iso (projGeom K ((projGeom K r).rk F)) := by
  let U : Submodule K (Fin r → K) := Submodule.span K (Projectivization.rep '' F)
  have hFU : F = {x : ℙ K (Fin r → K) | x.rep ∈ U} := by
    rw [← hF.closure, projGeom_def, projGeomMatroid_closure_eq]
  have hrk : Module.finrank K U = (projGeom K r).rk F := by
    rw [projGeom_def, projGeomMatroid_rk_eq_finrank]
  exact (projGeomMatroidRestrictSubmoduleIso U hFU).symm.trans
    (projGeomMatroidIsoOfLinearEquiv (Module.finBasisOfFinrankEq K U hrk).equivFun)

private lemma projGeomEmbedLe_exists_flat {K : Type*} [Field K] {d s : ℕ} (hds : d ≤ s) :
    ∃ (F : Set (ℙ K (Fin s → K))) (_ : (projGeom K s).IsFlat F),
      Nonempty ((projGeom K d).Iso ((projGeom K s) ↾ F)) := by
  let emb : (Fin d → K) →ₗ[K] (Fin s → K) :=
    { toFun := fun v j ↦ if hj : j.1 < d then v ⟨j.1, hj⟩ else 0
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hemb : Function.Injective emb := fun _ _ h12 ↦ funext fun i ↦ by
    simpa [emb, i.2] using congrFun h12 ⟨i.1, i.2.trans_le hds⟩
  exact ⟨{x | x.rep ∈ LinearMap.range emb}, projGeomMatroid_isFlat_iff.mpr ⟨_, rfl⟩,
    ⟨(projGeomMatroidIsoOfLinearEquiv (LinearEquiv.ofInjective emb hemb)).trans
      (projGeomMatroidRestrictSubmoduleIso _ rfl)⟩⟩

private lemma exists_linearEquiv_subspace_chain {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {U : ℕ → Submodule K V} {T : ℕ → Submodule K W} {k : ℕ}
    (hU : ∀ i j, i ≤ j → j ≤ k → U i ≤ U j) (hT : ∀ i j, i ≤ j → j ≤ k → T i ≤ T j)
    (hrk : ∀ i ≤ k, Module.finrank K (U i) = Module.finrank K (T i)) :
    ∀ m ≤ k, ∃ φ : ↥(U m) ≃ₗ[K] ↥(T m),
      ∀ i ≤ m, ∀ x : ↥(U m), (x : V) ∈ U i ↔ (φ x : W) ∈ T i
  | 0, hm =>
    ⟨LinearEquiv.ofFinrankEq (U 0) (T 0) (hrk 0 hm), fun i hi x ↦ by
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
      exact ⟨fun _ ↦ (LinearEquiv.ofFinrankEq (U 0) (T 0) (hrk 0 hm) x).2, fun _ ↦ x.2⟩⟩
  | m + 1, hm1 => by
    obtain ⟨φm, hφm⟩ := exists_linearEquiv_subspace_chain hU hT hrk m (Nat.le_of_succ_le hm1)
    let U' : Submodule K ↥(U (m + 1)) := (U m).comap (U (m + 1)).subtype
    let T' : Submodule K ↥(T (m + 1)) := (T m).comap (T (m + 1)).subtype
    let eU : U' ≃ₗ[K] ↥(U m) :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun y ↦ ⟨⟨y.1, hU m (m + 1) (Nat.le_succ m) hm1 y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let eT : T' ≃ₗ[K] ↥(T m) :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun y ↦ ⟨⟨y.1, hT m (m + 1) (Nat.le_succ m) hm1 y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    obtain ⟨CU, hCU⟩ := Submodule.exists_isCompl U'
    obtain ⟨CT, hCT⟩ := Submodule.exists_isCompl T'
    have hdimC : Module.finrank K CU = Module.finrank K CT := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hCU
      have h2 := Submodule.finrank_add_eq_of_isCompl hCT
      have h3 := eU.finrank_eq; have h4 := eT.finrank_eq
      have h5 := hrk m (Nat.le_of_succ_le hm1); have h6 := hrk (m + 1) hm1; omega
    let ψC : CU ≃ₗ[K] CT := LinearEquiv.ofFinrankEq CU CT hdimC
    let ψU : U' ≃ₗ[K] T' := eU.trans (φm.trans eT.symm)
    let φ : ↥(U (m + 1)) ≃ₗ[K] ↥(T (m + 1)) :=
      (Submodule.prodEquivOfIsCompl U' CU hCU).symm.trans
        ((ψU.prodCongr ψC).trans (Submodule.prodEquivOfIsCompl T' CT hCT))
    refine ⟨φ, fun i hi x ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hi) with him | rfl
    · have him' : i ≤ m := Nat.lt_succ_iff.mp him
      set p := (Submodule.prodEquivOfIsCompl U' CU hCU).symm x with hp_def
      have hx_d : x = (p.1 : ↥(U (m + 1))) + (p.2 : ↥(U (m + 1))) := by
        simpa [hp_def] using ((Submodule.prodEquivOfIsCompl U' CU hCU).apply_symm_apply x).symm
      have hφ_d : φ x = (ψU p.1 : ↥(T (m + 1))) + (ψC p.2 : ↥(T (m + 1))) := rfl
      have hiff_of (hp2 : p.2 = 0) : (x : V) ∈ U i ↔ (φ x : W) ∈ T i := by
        have hx_eq : (x : V) = (eU p.1 : V) := by
          rw [hx_d, hp2, ZeroMemClass.coe_zero, add_zero]; rfl
        have hφ_eq : (φ x : W) = (φm (eU p.1) : W) := by
          rw [hφ_d, hp2, map_zero, ZeroMemClass.coe_zero, add_zero]; rfl
        rw [hx_eq, hφ_eq]; exact hφm i him' (eU p.1)
      refine ⟨fun hxi ↦ (hiff_of ?_).mp hxi, fun hφxi ↦ (hiff_of ?_).mpr hφxi⟩
      · rw [hp_def, Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero]
        exact hU i m him' (Nat.le_of_succ_le hm1) hxi
      · have hsymm : (Submodule.prodEquivOfIsCompl T' CT hCT).symm (φ x) = (ψU p.1, ψC p.2) :=
          (Submodule.prodEquivOfIsCompl T' CT hCT).symm_apply_apply _
        have hiff := Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero T' CT hCT (x := φ x)
        rw [hsymm] at hiff
        exact ψC.injective
          ((hiff.mpr (hT i m him' (Nat.le_of_succ_le hm1) hφxi)).trans (map_zero ψC).symm)
    · exact ⟨fun _ ↦ (φ x).2, fun _ ↦ x.2⟩

private lemma submodule_eq_top_of_univ {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {S : Set (ℙ K V)} {W : Submodule K V} (hSuniv : S = Set.univ) (hSW : S = {x | x.rep ∈ W}) :
    W = ⊤ := by
  rw [eq_top_iff]; intro v _
  by_cases hv : v = 0
  · subst hv; exact zero_mem _
  · have hm : Projectivization.mk K v hv ∈ S := hSuniv ▸ mem_univ _
    rw [hSW] at hm; exact (mk_mem_setOf_rep_iff hv).mp hm

/-- **Proposition `projwelldefined`**: Two nested sequences of projective flats in `projGeom K r`
with matching termwise ranks determine isomorphic projective target matroids. -/
theorem projTarget_isIso_of_rk_eq {K : Type*} [Field K] {r k : ℕ}
    {E F : ℕ → Set (ℙ K (Fin r → K))}
    (hE : IsNestedFlatSeq (projGeom K r) E k) (hF : IsNestedFlatSeq (projGeom K r) F k)
    (hrk : ∀ i ≤ k, (projGeom K r).rk (E i) = (projGeom K r).rk (F i)) :
    ((projGeom K r) ↾ nestedUnion E k).IsIso ((projGeom K r) ↾ nestedUnion F k) := by
  classical
  let U : ℕ → Submodule K (Fin r → K) := fun i ↦ Submodule.span K (Projectivization.rep '' E i)
  let T : ℕ → Submodule K (Fin r → K) := fun i ↦ Submodule.span K (Projectivization.rep '' F i)
  have hEU (i : ℕ) (hi : i ≤ k) : E i = {x : ℙ K (Fin r → K) | x.rep ∈ U i} := by
    rw [← (hE.isFlat hi).closure, projGeom_def, projGeomMatroid_closure_eq]
  have hFT (i : ℕ) (hi : i ≤ k) : F i = {x : ℙ K (Fin r → K) | x.rep ∈ T i} := by
    rw [← (hF.isFlat hi).closure, projGeom_def, projGeomMatroid_closure_eq]
  have hUT_rk (i : ℕ) (hi : i ≤ k) : Module.finrank K (U i) = Module.finrank K (T i) := by
    have h1 := hrk i hi
    rwa [projGeom_def, projGeomMatroid_rk_eq_finrank, projGeomMatroid_rk_eq_finrank] at h1
  obtain ⟨φk, hφk⟩ := exists_linearEquiv_subspace_chain
    (fun _ _ hij hjk ↦ Submodule.span_mono (image_mono (hE.mono hij hjk)))
    (fun _ _ hij hjk ↦ Submodule.span_mono (image_mono (hF.mono hij hjk))) hUT_rk k le_rfl
  have hUk_top : U k = ⊤ := submodule_eq_top_of_univ hE.last_eq (hEU k le_rfl)
  have hTk_top : T k = ⊤ := submodule_eq_top_of_univ hF.last_eq (hFT k le_rfl)
  let eUk : (Fin r → K) ≃ₗ[K] ↥(U k) :=
    Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ (U k) hUk_top.symm)
  let eTk : ↥(T k) ≃ₗ[K] (Fin r → K) :=
    (LinearEquiv.ofEq (T k) ⊤ hTk_top).trans Submodule.topEquiv
  let φ : (Fin r → K) ≃ₗ[K] (Fin r → K) := eUk.trans (φk.trans eTk)
  let eIso := projGeomMatroidIsoOfLinearEquiv φ
  have himg_flat (i : ℕ) (hi : i ≤ k) : eIso.image (E i) = F i := by
    rw [projGeomMatroidIsoOfLinearEquiv_image]; ext q; constructor
    · rintro ⟨p, hp, rfl⟩
      induction p using Projectivization.ind with | h v hv =>
        rw [hEU i hi] at hp; rw [hFT i hi, Projectivization.mapEquiv_mk]
        exact (mk_mem_setOf_rep_iff _).mpr ((hφk i hi (eUk v)).mp ((mk_mem_setOf_rep_iff hv).mp hp))
    · intro hq
      refine ⟨(Projectivization.mapEquiv φ).symm q, ?_,
        (Projectivization.mapEquiv φ).apply_symm_apply q⟩
      induction q using Projectivization.ind with | h w hw =>
        have hq' : (Projectivization.mk K w hw).rep ∈ T i := by rwa [hFT i hi] at hq
        have hwT : (φk (eUk (φ.symm w)) : Fin r → K) ∈ T i := by
          change φ (φ.symm w) ∈ T i; rw [φ.apply_symm_apply]
          exact (mk_mem_setOf_rep_iff hw).mp hq'
        rw [hEU i hi, Projectivization.mapEquiv_symm, Projectivization.mapEquiv_mk]
        exact (mk_mem_setOf_rep_iff _).mpr ((hφk i hi (eUk (φ.symm w))).mpr hwT)
  exact ((iso_image_nestedUnion eIso E k).trans (nestedUnion_congr_lt himg_flat)) ▸
    ⟨eIso.restrict (subset_univ _)⟩

/-- Automorphisms of `projGeom K r` preserve projective flat targets. -/
theorem projTarget_of_projGeom_iso {K : Type*} [Field K] {r : ℕ}
    (e : (projGeom K r).Iso (projGeom K r)) {G : Set (ℙ K (Fin r → K))}
    (hG : IsFlatTarget (projGeom K r) G) : IsFlatTarget (projGeom K r) (e.image G) :=
  isFlatTarget_iso_image e hG

/-- Ambient-dimension independence: any projective target `G` of `projGeom K r` with
`(projGeom K r).rk G ≤ s` can be realized up to isomorphism as a flat target of `projGeom K s`. -/
theorem projTarget_change_ambient_dim {K : Type*} [Field K] {r s : ℕ}
    {G : Set (ℙ K (Fin r → K))} (hG : IsFlatTarget (projGeom K r) G)
    (hrk : (projGeom K r).rk G ≤ s) :
    ∃ G', IsFlatTarget (projGeom K s) G' ∧ ((projGeom K s) ↾ G').IsIso ((projGeom K r) ↾ G) := by
  let F₀ := (projGeom K r).closure G
  have hF₀ : (projGeom K r).IsFlat F₀ := (projGeom K r).isFlat_closure G
  have hsub : G ⊆ F₀ := (projGeom K r).subset_closure G (subset_univ G)
  have hG₀ : IsFlatTarget ((projGeom K r) ↾ F₀) G :=
    (inter_eq_self_of_subset_left hsub) ▸ hG.inter_flat hF₀
  obtain ⟨H, hH, ⟨e₂⟩⟩ := projGeomEmbedLe_exists_flat (K := K)
    (((projGeom K r).rk_closure_eq G).symm ▸ hrk)
  let e := (projGeomRestrictFlatIso hF₀).trans e₂
  refine ⟨e.image G, (isFlatTarget_iso_image e hG₀).of_restrict_flat hH, ?_⟩
  rw [← restrict_restrict_eq (projGeom K r) hsub,
    ← restrict_restrict_eq (projGeom K s) (e.image_subset_ground G)]
  exact ⟨(e.restrict hsub).symm⟩

/-- Representation transfer across ambient rank: if `M` is isomorphic to `(projGeom K r) ↾ G` for a
flat target `G` and `M.rank ≤ s`, then `M` is isomorphic to `(projGeom K s) ↾ G'` for some flat
target `G'` of `projGeom K s`. -/
theorem projTarget_exists_of_isIso_rank_le {K : Type*} [Field K] {α : Type*} {r s : ℕ}
    {G : Set (ℙ K (Fin r → K))} {M : Matroid α} (hG : IsFlatTarget (projGeom K r) G)
    (hIso : ((projGeom K r) ↾ G).IsIso M) (hrk : M.rank ≤ s) :
    ∃ G', IsFlatTarget (projGeom K s) G' ∧ ((projGeom K s) ↾ G').IsIso M := by
  have hrkG : (projGeom K r).rk G ≤ s := by
    have h1 : ((projGeom K r) ↾ G).rank = M.rank := let ⟨e⟩ := hIso; e.rank_eq
    rw [← rk_ground, restrict_ground_eq, restrict_rk_eq (projGeom K r) Subset.rfl] at h1; omega
  obtain ⟨G', hG', hIso'⟩ := projTarget_change_ambient_dim hG hrkG
  exact ⟨G', hG', hIso'.trans hIso⟩

end ProjWellDefined

/-! ### 3. Closure Under Induced Restrictions (Lemma `targetinudcedres`) -/

section InducedRestrictions

/-- **Lemma `targetinudcedres` (flat form)**: Restricting a projective target `G` of `projGeom K r`
to a projective flat `F` yields a flat target `G ∩ F` of `(projGeom K r) ↾ F`. -/
theorem IsFlatTarget.proj_inter_flat {K : Type*} [DivisionRing K] {r : ℕ}
    {G F : Set (ℙ K (Fin r → K))} (hG : IsFlatTarget (projGeom K r) G)
    (hF : (projGeom K r).IsFlat F) : IsFlatTarget ((projGeom K r) ↾ F) (G ∩ F) :=
  hG.inter_flat hF

/-- **Lemma `targetinudcedres` (isomorphism-closed form)**: Any induced restriction `N` of a
projective target `(projGeom K r) ↾ G` with `N.rank ≤ s` is isomorphic to `(projGeom K s) ↾ G'`
for some flat target `G'` of `projGeom K s`. -/
theorem projTarget_closed_under_inducedRestriction {K : Type*} [Field K] {α : Type*} {r s : ℕ}
    {G : Set (ℙ K (Fin r → K))} {N : Matroid α} (hG : IsFlatTarget (projGeom K r) G)
    (hN : ((projGeom K r) ↾ G).HasInducedRestriction N) (hrk : N.rank ≤ s) :
    ∃ G', IsFlatTarget (projGeom K s) G' ∧ ((projGeom K s) ↾ G').IsIso N := by
  obtain ⟨F, hF, hIso⟩ := (hasInducedRestriction_restrict_iff (subset_univ G)).mp hN
  exact projTarget_exists_of_isIso_rank_le (hG.inter_flat_self hF) hIso hrk

/-- Specialization of `projTarget_closed_under_inducedRestriction` in `projGeom K r` itself. -/
theorem projTarget_closed_under_inducedRestriction_self {K : Type*} [DivisionRing K] {r : ℕ}
    {G F : Set (ℙ K (Fin r → K))} (hG : IsFlatTarget (projGeom K r) G)
    (hF : (projGeom K r).IsFlat F) :
    ∃ G', IsFlatTarget (projGeom K r) G' ∧
      ((projGeom K r) ↾ G').IsIso ((projGeom K r) ↾ (G ∩ F)) :=
  ⟨G ∩ F, hG.inter_flat_self hF, isIso_refl _⟩

end InducedRestrictions

/-! ### 4. Full-Rank Dichotomy for Projective Flats (Lemma `fullrank`) -/

section FullRankDichotomy

private lemma projGeom_closure_sdiff_eq_of_ssubset {K : Type*} [DivisionRing K] {r : ℕ}
    {H F : Set (ℙ K (Fin r → K))} (hH : (projGeom K r).IsFlat H)
    (hF : (projGeom K r).IsFlat F) (hss : H ⊂ F) : (projGeom K r).closure (F \ H) = F := by
  obtain ⟨U, rfl⟩ := projGeomMatroid_isFlat_iff.mp hF
  obtain ⟨W, rfl⟩ := projGeomMatroid_isFlat_iff.mp hH
  obtain ⟨p₀, hp₀F, hp₀H⟩ := exists_of_ssubset hss
  let S : Set (ℙ K (Fin r → K)) := {x | x.rep ∈ U} \ {x | x.rep ∈ W}
  have hspan : Submodule.span K (Projectivization.rep '' S) = U := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨_, hx, h⟩ ↦ h ▸ hx.1) fun u hu ↦ ?_
    have hmem_of (v : Fin r → K) (hvU : v ∈ U) (hvW : v ∉ W) :
        v ∈ Submodule.span K (Projectivization.rep '' S) := by
      have hv0 : v ≠ 0 := fun h0 ↦ hvW (h0 ▸ W.zero_mem)
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv0
      have hmk : Projectivization.mk K v hv0 ∈ S :=
        ⟨(mk_mem_setOf_rep_iff hv0).mpr hvU, fun hm ↦ hvW ((mk_mem_setOf_rep_iff hv0).mp hm)⟩
      rw [show v = (c⁻¹ : Kˣ) • (Projectivization.mk K v hv0).rep by rw [← hc, inv_smul_smul]]
      exact Submodule.smul_mem _ (c⁻¹ : Kˣ).1 (Submodule.subset_span ⟨_, hmk, rfl⟩)
    by_cases huW : u ∈ W
    · simpa using Submodule.sub_mem _ (hmem_of (u + p₀.rep) (U.add_mem hu hp₀F)
        fun hm ↦ hp₀H (by simpa using W.sub_mem hm huW)) (hmem_of p₀.rep hp₀F hp₀H)
    · exact hmem_of u hu huW
  change (projGeom K r).closure S = _; rw [projGeom_def, projGeomMatroid_closure_eq, hspan]

private lemma projGeom_rk_lt_of_isFlat_ssubset {K : Type*} [DivisionRing K] {r : ℕ}
    {H F : Set (ℙ K (Fin r → K))} (hH : (projGeom K r).IsFlat H) (hss : H ⊂ F) :
    (projGeom K r).rk H < (projGeom K r).rk F := by
  obtain ⟨e, heF, heH⟩ := exists_of_ssubset hss
  have hnotcl : e ∉ (projGeom K r).closure H := by rwa [hH.closure]
  have hne : (projGeom K r).rk (insert e H) ≠ (projGeom K r).rk H := fun heq ↦
    hnotcl (((projGeom K r).mem_closure_iff_rk_insert_eq
      ((projGeom K r).isRkFinite_set H) (mem_univ e)).mpr heq)
  exact lt_of_lt_of_le (lt_of_le_of_ne ((projGeom K r).rk_mono (subset_insert e H)) hne.symm)
    ((projGeom K r).rk_mono (insert_subset heF hss.subset))

/-- **Lemma `fullrank`**: For any `2`-coloring `(G, R)` of `projGeom K r` in which `G` is a flat
target, every nonempty projective flat `F` is either green or red, and not both. -/
theorem projTarget_fullRank_dichotomy {K : Type*} [DivisionRing K] {r : ℕ}
    {G R F : Set (ℙ K (Fin r → K))} (hc : TwoColoring (projGeom K r) G R)
    (hG : IsFlatTarget (projGeom K r) G) (hF : (projGeom K r).IsFlat F) (hFne : F.Nonempty) :
    (IsGreenFlat (projGeom K r) G F ∧ ¬ IsRedFlat (projGeom K r) R F) ∨
      (IsRedFlat (projGeom K r) R F ∧ ¬ IsGreenFlat (projGeom K r) G F) := by
  obtain ⟨k, E, hE, hGF⟩ := (hG.inter_flat hF).exists_canonical
  have hEnes := hE.isNestedFlatSeq
  have hFne' : ((projGeom K r) ↾ F).E.Nonempty := by rwa [restrict_ground_eq]
  have hk1 : 1 ≤ k := hEnes.pos_of_nonempty hFne'
  have hss : E (k - 1) ⊂ F := by simpa [restrict_ground_eq] using hE.pred_ssubset_ground hFne'
  have hEm_flat : (projGeom K r).IsFlat (E (k - 1)) :=
    hF.of_isFlat_restrict (hEnes.isFlat (by omega))
  have hrk_lt := projGeom_rk_lt_of_isFlat_ssubset hEm_flat hss
  have hrk_sdiff : (projGeom K r).rk (F \ E (k - 1)) = (projGeom K r).rk F := by
    rw [← (projGeom K r).rk_closure_eq (F \ E (k - 1)),
      projGeom_closure_sdiff_eq_of_ssubset hEm_flat hF hss]
  have hEk : E k = F := by simpa [restrict_ground_eq] using hEnes.last_eq
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hss hEm_flat hrk_lt hrk_sdiff
  by_cases hm : Even m
  · left
    have hsdiff_sub : F \ E m ⊆ G ∩ F := by
      rw [hGF, ← hEk]; exact sdiff_subset_nestedUnion_of_even (Nat.lt_succ_self m) hm
    have hRF_sub : R ∩ F ⊆ E m := fun _ ⟨hxR, hxF⟩ ↦
      by_contra fun hxEm ↦ disjoint_left.mp hc.disjoint (hsdiff_sub ⟨hxF, hxEm⟩).1 hxR
    exact ⟨isGreenFlat_iff.mpr ⟨hF, le_antisymm ((projGeom K r).rk_mono inter_subset_right)
      (hrk_sdiff ▸ (projGeom K r).rk_mono hsdiff_sub)⟩,
      fun hR ↦ (lt_of_le_of_lt ((projGeom K r).rk_mono hRF_sub) hrk_lt).ne hR.rk_inter_eq⟩
  · right
    have hGF_sub : G ∩ F ⊆ E m := by
      rw [hGF, nestedUnion_succ, ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
      exact nestedUnion_subset fun _ hi ↦ hEnes.mono hi (Nat.le_succ m)
    have hsdiff_sub : F \ E m ⊆ R ∩ F := fun x ⟨hxF, hxEm⟩ ↦
      (hc.mem_or_mem (mem_univ x)).elim (fun hxG ↦ (hxEm (hGF_sub ⟨hxG, hxF⟩)).elim)
        fun hxR ↦ ⟨hxR, hxF⟩
    exact ⟨isRedFlat_iff.mpr ⟨hF, le_antisymm ((projGeom K r).rk_mono inter_subset_right)
      (hrk_sdiff ▸ (projGeom K r).rk_mono hsdiff_sub)⟩,
      fun hGr ↦ (lt_of_le_of_lt ((projGeom K r).rk_mono hGF_sub) hrk_lt).ne hGr.rk_inter_eq⟩

/-- Equivalence form of `projTarget_fullRank_dichotomy` for nonempty projective flats. -/
theorem TwoColoring.isGreenFlat_iff_not_isRedFlat {K : Type*} [DivisionRing K] {r : ℕ}
    {G R F : Set (ℙ K (Fin r → K))} (hc : TwoColoring (projGeom K r) G R)
    (hG : IsFlatTarget (projGeom K r) G) (hF : (projGeom K r).IsFlat F) (hFne : F.Nonempty) :
    IsGreenFlat (projGeom K r) G F ↔ ¬ IsRedFlat (projGeom K r) R F := by
  rcases projTarget_fullRank_dichotomy hc hG hF hFne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
  · exact ⟨fun h ↦ (h2 h).elim, fun h ↦ (h h1).elim⟩

/-- No nonempty projective flat of `projGeom K r` is simultaneously green and red under a
projective target `2`-coloring. -/
theorem TwoColoring.not_isGreenFlat_and_isRedFlat {K : Type*} [DivisionRing K] {r : ℕ}
    {G R F : Set (ℙ K (Fin r → K))} (hc : TwoColoring (projGeom K r) G R)
    (hG : IsFlatTarget (projGeom K r) G) (hFne : F.Nonempty) :
    ¬ (IsGreenFlat (projGeom K r) G F ∧ IsRedFlat (projGeom K r) R F) :=
  fun ⟨hGr, hRd⟩ ↦ (hc.isGreenFlat_iff_not_isRedFlat hG hGr.isFlat hFne).mp hGr hRd

end FullRankDichotomy

/-! ### 5. Closure Under Contractions and Induced Minors (`targetcontraction`) -/

section ContractionAndInducedMinor

private lemma restrict_simple_of_simple {α : Type*} (M : Matroid α) [M.Simple]
    {X : Set α} (hX : X ⊆ M.E) : (M ↾ X).Simple :=
  ⟨fun I hIE hI ↦ by
    have hIX : I ⊆ X := by rwa [restrict_ground_eq] at hIE
    exact restrict_indep_iff.mpr ⟨M.indep_of_encard_le_two (hIX.trans hX) hI, hIX⟩⟩

private lemma rankFinite_contract {α : Type*} (M : Matroid α) [RankFinite M] (C : Set α) :
    RankFinite (M ／ C) := by
  have hRk := ((M.isRkFinite_set (M ／ C).E).contract C).rankFinite
  rwa [restrict_ground_eq_self] at hRk

private lemma indep_iff_finite_and_rk_eq_ncard {α : Type*} {M : Matroid α} [RankFinite M]
    {I : Set α} (hIE : I ⊆ M.E) : M.Indep I ↔ I.Finite ∧ M.rk I = I.ncard := by
  refine ⟨fun hI ↦ ⟨hI.finite, hI.rk_eq_ncard⟩, fun ⟨hfin, hrk⟩ ↦ ?_⟩
  rw [← nullity_eq_zero_iff_indep hIE hfin]
  have h := M.rk_add_nullity (inter_eq_self_of_subset_left hIE ▸ hfin)
  rw [inter_eq_self_of_subset_left hIE] at h; omega

private lemma exists_mem_simplifyGround_parallel {α : Type*} (N : Matroid α) {x : α}
    (hx : N.IsNonloop x) : ∃ s ∈ N.simplifyGround, N.Parallel x s := by
  classical
  have h : ∃ a, N.IsNonloop a ∧ N.closure {a} = N.closure {x} := ⟨x, hx, rfl⟩
  let s := Classical.choose h
  have hspec : N.IsNonloop s ∧ N.closure {s} = N.closure {x} := Classical.choose_spec h
  exact ⟨s, ⟨N.closure {x}, h, rfl⟩, parallel_iff_mem_closure.mpr
    ⟨hx, hspec.1, hspec.2 ▸ N.mem_closure_self s hspec.1.mem_ground⟩⟩

private lemma simplify_simplifyContract_exists_isIso {α : Type*} (N : Matroid α) [RankFinite N]
    (D : Set α) (hDE : D ⊆ N.E) :
    ∃ C' ⊆ N.simplify.E, (N.simplify.simplifyContract C').IsIso ((N ／ D).simplify) := by
  have : RankFinite (N ／ D) := rankFinite_contract N D
  let S : Set α := N.simplifyGround
  have hSE : S ⊆ N.E := N.simplifyGround_subset
  let C' : Set α := {s ∈ S | ∃ d ∈ D, N.Parallel d s}
  have hC'S : C' ⊆ S := fun _ hx ↦ hx.1
  have : RankFinite (N ／ C') := rankFinite_contract N C'
  refine ⟨C', hC'S, ?_⟩
  have hcl : N.closure C' = N.closure D := by
    refine Subset.antisymm ?_ ?_
    · refine (N.closure_subset_closure ?_).trans (N.isFlat_closure D).closure.subset
      rintro _ ⟨_, d, hdD, hpar⟩
      exact N.closure_mono (singleton_subset_iff.mpr hdD) (parallel_iff_mem_closure.mp hpar).2.2
    · refine (N.closure_subset_closure ?_).trans (N.isFlat_closure C').closure.subset
      intro d hdD
      by_cases hnl : N.IsNonloop d
      · obtain ⟨s, hsS, hpar⟩ := exists_mem_simplifyGround_parallel N hnl
        have hsC' : s ∈ C' := ⟨hsS, d, hdD, hpar⟩
        exact N.closure_mono (singleton_subset_iff.mpr hsC')
          (parallel_iff_mem_closure.mp hpar.symm).2.2
      · exact (N.isLoop_of_not_isNonloop (hDE hdD) hnl).mem_closure C'
  have hrk_eq (X : Set α) : (N ／ C').rk X = (N ／ D).rk X := by
    have h1 := N.contract_rk_add_rk_eq C' X; have h2 := N.contract_rk_add_rk_eq D X
    have h3 : N.rk C' = N.rk D := by rw [← N.rk_closure_eq C', hcl, N.rk_closure_eq D]
    have h4 : N.rk (X ∪ C') = N.rk (X ∪ D) := by
      rw [← N.rk_closure_eq (X ∪ C'), ← N.closure_union_closure_right_eq, hcl,
        N.closure_union_closure_right_eq, N.rk_closure_eq (X ∪ D)]
    omega
  let M₁ := N.simplify
  have hM₁_c : M₁ ／ C' = (N ／ C') ↾ (S \ C') := by
    rw [show M₁ = N ↾ S from N.simplify_def, N.restrict_contract_eq_contract_restrict hC'S]
  let T : Set α := (M₁ ／ C').simplifyGround
  have hT_sub_S : T ⊆ S \ C' := by
    have h : T ⊆ (M₁ ／ C').E := (M₁ ／ C').simplifyGround_subset
    rwa [hM₁_c, restrict_ground_eq] at h
  have hT_sub_ND : T ⊆ (N ／ D).E := fun t ht ↦ by
    have hnl₁ := isNonloop_of_mem_simplifyGround ht; rw [hM₁_c, restrict_isNonloop_iff] at hnl₁
    have hrk1 : (N ／ D).rk {t} = 1 := hrk_eq {t} ▸ (parallel_iff_rk.mp hnl₁.1.parallel_refl).1
    exact (parallel_self_iff.mp (parallel_iff_rk.mpr ⟨hrk1, hrk1, by simpa using hrk1⟩)).mem_ground
  have hrest_eq : M₁.simplifyContract C' = (N ／ D) ↾ T := by
    have h1 : M₁.simplifyContract C' = (N ／ C') ↾ T := by
      rw [simplifyContract_def, simplify_def, show (M₁ ／ C').simplifyGround = T from rfl, hM₁_c,
        restrict_restrict_eq _ hT_sub_S]
    rw [h1]
    have hT_sub_NC : T ⊆ (N ／ C').E := hT_sub_S.trans (sdiff_subset_sdiff_left hSE)
    refine ext_indep rfl fun I hIT ↦ ?_
    have hIT' : I ⊆ T := by simpa [restrict_ground_eq] using hIT
    rw [restrict_indep_iff, restrict_indep_iff, and_iff_left hIT', and_iff_left hIT',
      indep_iff_finite_and_rk_eq_ncard (hIT'.trans hT_sub_NC),
      indep_iff_finite_and_rk_eq_ncard (hIT'.trans hT_sub_ND), hrk_eq]
  refine hrest_eq ▸ simplify_isIso_of_simple_subset hT_sub_ND
    (hrest_eq ▸ M₁.simplifyContract_simple C') fun x hx ↦ ?_
  have hx_rk1 : (N ／ C').rk {x} = 1 := hrk_eq {x} ▸ (parallel_iff_rk.mp hx.parallel_refl).1
  have hx_nl_NC : (N ／ C').IsNonloop x :=
    parallel_self_iff.mp (parallel_iff_rk.mpr ⟨hx_rk1, hx_rk1, by simpa using hx_rk1⟩)
  obtain ⟨s, hsS, hpar_xs⟩ := exists_mem_simplifyGround_parallel N hx_nl_NC.of_contract
  have hpar_NC_xs : (N ／ C').Parallel x s := by
    have hcl_s : N.closure ({s} ∪ C') = N.closure ({x} ∪ C') := by
      rw [← N.closure_union_closure_left_eq, hpar_xs.2.2.symm, N.closure_union_closure_left_eq]
    have hx_mem : x ∈ N.closure {x} := N.mem_closure_self x hx_nl_NC.of_contract.mem_ground
    have hpair : N.closure {x, s} = N.closure {x} := Subset.antisymm
      ((N.closure_subset_closure
        (pair_subset hx_mem (parallel_iff_mem_closure.mp hpar_xs).2.2)).trans
        (N.isFlat_closure {x}).closure.subset)
      (N.closure_mono (singleton_subset_iff.mpr (mem_insert x {s})))
    have hcl_xs : N.closure ({x, s} ∪ C') = N.closure ({x} ∪ C') := by
      rw [← N.closure_union_closure_left_eq, hpair, N.closure_union_closure_left_eq]
    have h1 := N.contract_rk_add_rk_eq C' {x}; have h2 := N.contract_rk_add_rk_eq C' {s}
    have h3 := N.contract_rk_add_rk_eq C' {x, s}
    have hrks : N.rk ({s} ∪ C') = N.rk ({x} ∪ C') := by
      rw [← N.rk_closure_eq ({s} ∪ C'), hcl_s, N.rk_closure_eq]
    have hrkxs : N.rk ({x, s} ∪ C') = N.rk ({x} ∪ C') := by
      rw [← N.rk_closure_eq ({x, s} ∪ C'), hcl_xs, N.rk_closure_eq]
    exact parallel_iff_rk.mpr ⟨hx_rk1, by omega, by omega⟩
  have hs_nl_M₁ : (M₁ ／ C').IsNonloop s := by
    rw [hM₁_c, restrict_isNonloop_iff]
    exact ⟨hpar_NC_xs.isNonloop_right, hsS, hpar_NC_xs.mem_ground_right.2⟩
  obtain ⟨t, htT, hpar_st⟩ := exists_mem_simplifyGround_parallel (M₁ ／ C') hs_nl_M₁
  rw [hM₁_c, restrict_parallel_iff (sdiff_subset_sdiff_left hSE)] at hpar_st
  refine ⟨t, htT, ?_⟩
  rw [parallel_iff_rk, ← hrk_eq, ← hrk_eq, ← hrk_eq]
  exact parallel_iff_rk.mp (hpar_NC_xs.trans hpar_st.2.2)

/-- **Proposition `targetcontraction` (single-element form)**: Contracting any element `e ∈ G` of a
projective target `(projGeom K r) ↾ G` and simplifying yields a matroid isomorphic to a projective
target `(projGeom K (r - 1)) ↾ G'`. -/
theorem projTarget_contract_elem {K : Type*} [Field K] {r : ℕ}
    {G : Set (ℙ K (Fin r → K))} {e : ℙ K (Fin r → K)}
    (hG : IsFlatTarget (projGeom K r) G) (he : e ∈ G) :
    ∃ G', IsFlatTarget (projGeom K (r - 1)) G' ∧
      ((projGeom K (r - 1)) ↾ G').IsIso (((projGeom K r) ↾ G).simplifyContract {e}) := by
  classical
  have hr1 : 1 ≤ r := by
    by_contra hr0; obtain rfl : r = 0 := by omega
    exact e.rep_ne_zero (Subsingleton.elim _ _)
  let L_e : Submodule K (Fin r → K) := Submodule.span K {e.rep}
  let Q := (Fin r → K) ⧸ L_e
  let q : (Fin r → K) →ₗ[K] Q := Submodule.mkQ L_e
  have hq_surj : Function.Surjective q := Submodule.mkQ_surjective L_e
  have hrkQ : Module.finrank K Q = r - 1 := by
    have hsum := Submodule.finrank_quotient_add_finrank L_e
    change Module.finrank K Q + Module.finrank K L_e = _ at hsum
    rw [show Module.finrank K L_e = 1 from finrank_span_singleton e.rep_ne_zero,
      Module.finrank_fin_fun] at hsum; omega
  have hq_ne (x : ℙ K (Fin r → K)) (hxe : x ≠ e) : q x.rep ≠ 0 := fun hq0 ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero L_e).mp hq0)
    have hc0 : c ≠ 0 := fun h0 ↦ x.rep_ne_zero (by rw [← hc, h0, zero_smul])
    apply hxe; rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep e]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨Units.mk0 c hc0, hc⟩
  let π : ∀ x : ℙ K (Fin r → K), x ≠ e → ℙ K Q :=
    fun x hx ↦ Projectivization.mk K (q x.rep) (hq_ne x hx)
  obtain ⟨k, F, hFcan, hGF⟩ := hG.exists_canonical
  have hF := hFcan.isNestedFlatSeq
  obtain ⟨m₀, hm₀k, hm₀_even, he_shell⟩ := mem_nestedUnion_iff.mp (hGF ▸ he)
  let U : ℕ → Submodule K (Fin r → K) := fun i ↦ Submodule.span K (Projectivization.rep '' F i)
  have hFU (i : ℕ) (hi : i ≤ k) : F i = {x : ℙ K (Fin r → K) | x.rep ∈ U i} := by
    rw [← (hF.isFlat hi).closure, projGeom_def, projGeomMatroid_closure_eq]
  have he_U1 : e.rep ∈ U (m₀ + 1) := by have h := he_shell.1; rwa [hFU (m₀ + 1) hm₀k] at h
  have he_not_U0 : e.rep ∉ U m₀ := fun hm ↦ he_shell.2 ((hFU m₀ hm₀k.le).symm ▸ hm)
  have hLe_sub : L_e ≤ U (m₀ + 1) := (Submodule.span_singleton_le_iff_mem _ _).mpr he_U1
  let F' : ℕ → Set (ℙ K Q) := fun t ↦
    if t = 0 then ∅ else {p : ℙ K Q | p.rep ∈ Submodule.map q (U (m₀ + t))}
  have hF'_seq : IsNestedFlatSeq (projGeomMatroid K Q) F' (k - m₀) := by
    refine isNestedFlatSeq_iff.mpr ⟨by simp [F'], ?_, fun i j hij _ ↦ ?_, fun i _ ↦ ?_⟩
    · have hk_ne : k - m₀ ≠ 0 := by omega
      dsimp only [F']
      rw [ite_eq_right_iff.mpr fun h ↦ (hk_ne h).elim, show m₀ + (k - m₀) = k by omega]
      have hUk : U k = ⊤ := submodule_eq_top_of_univ hF.last_eq (hFU k le_rfl)
      have hmap_top : Submodule.map q (U k) = ⊤ := eq_top_iff.mpr fun y _ ↦
        let ⟨v, hv⟩ := hq_surj y; ⟨v, hUk.symm ▸ Submodule.mem_top, hv⟩
      rw [hmap_top]; ext p; simp
    · dsimp only [F']; split_ifs <;> [exact Subset.rfl; exact empty_subset _; omega;
        exact fun _ hp ↦ Submodule.map_mono
          (Submodule.span_mono (image_mono (hF.mono (by omega) (by omega)))) hp]
    · dsimp only [F']; split_ifs
      · exact (simple_iff_isFlat_empty_and_singleton.mp inferInstance).1
      · exact projGeomMatroid_isFlat_iff.mpr ⟨_, rfl⟩
  have hπ_mem {t : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k - m₀) (z : ℙ K (Fin r → K)) (hz : z ≠ e) :
      π z hz ∈ F' t ↔ z ∈ F (m₀ + t) := by
    dsimp only [F', π]
    rw [ite_eq_right_iff.mpr (by omega), hFU (m₀ + t) (by omega)]
    change (Projectivization.mk K (q z.rep) _).rep ∈ Submodule.map q (U (m₀ + t)) ↔ _
    rw [mk_mem_setOf_rep_iff (hq_ne z hz)]
    refine ⟨fun ⟨u, hu, hqu⟩ ↦ ?_, fun hzU ↦ ⟨z.rep, hzU, rfl⟩⟩
    have hdiff : z.rep - u ∈ L_e := (Submodule.Quotient.mk_eq_zero L_e).mp (by
      change q (z.rep - u) = 0; rw [map_sub, hqu, sub_self])
    have hmem := (U (m₀ + t)).add_mem
      (hLe_sub.trans (Submodule.span_mono (image_mono (hF.mono (by omega) (by omega)))) hdiff) hu
    rwa [sub_add_cancel] at hmem
  let G_Q : Set (ℙ K Q) := nestedUnion F' (k - m₀)
  have hlift (v : Fin r → K) (hqv : q v ≠ 0) :
      ∃ (z : ℙ K (Fin r → K)) (hze : z ≠ e),
        (∀ i ≤ k, z ∈ F i ↔ v ∈ U i) ∧ π z hze = Projectivization.mk K (q v) hqv := by
    have hv0 : v ≠ 0 := fun h0 ↦ hqv (by rw [h0, map_zero])
    let z := Projectivization.mk K v hv0
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv0
    have hqz : q z.rep = (c : K) • q v := by rw [← hc, Units.smul_def, map_smul]
    have hze : z ≠ e := fun h ↦ hqv <| (smul_eq_zero.mp
      (hqz ▸ (Submodule.Quotient.mk_eq_zero L_e).mpr
        (h ▸ Submodule.mem_span_singleton_self e.rep))).resolve_left c.ne_zero
    exact ⟨z, hze, fun i hi ↦ by rw [hFU i hi]; exact mk_mem_setOf_rep_iff (W := U i) hv0,
      (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨c, hqz.symm⟩⟩
  have hπ_surj_GQ (p : ℙ K Q) : p ∈ G_Q ↔ ∃ g ∈ G \ {e}, ∃ hg : g ≠ e, π g hg = p := by
    constructor
    · intro hp
      obtain ⟨t, htk, hteven, hpt⟩ := mem_nestedUnion_iff.mp hp
      obtain ⟨v, hv⟩ := hq_surj p.rep
      have hqv : q v ≠ 0 := hv ▸ p.rep_ne_zero
      obtain ⟨z, hze, hzF, hπz0⟩ := hlift v hqv
      have hπz : π z hze = p := hπz0.trans (by simp_rw [hv]; exact Projectivization.mk_rep p)
      rw [← hπz] at hpt
      rcases eq_or_ne t 0 with rfl | ht0
      · have hv1 : v ∈ U (m₀ + 1) :=
          (hzF (m₀ + 1) hm₀k).mp ((hπ_mem le_rfl (by omega) z hze).mp hpt.1)
        by_cases hv0_in : v ∈ U m₀
        · have hqe0 : q e.rep = 0 := (Submodule.Quotient.mk_eq_zero L_e).mpr
            (Submodule.mem_span_singleton_self e.rep)
          have hqw_eq : q (v + e.rep) = p.rep := by rw [map_add, hv, hqe0, add_zero]
          obtain ⟨y, hye, hyF, hπy0⟩ := hlift (v + e.rep) (hqw_eq ▸ p.rep_ne_zero)
          have hy_shell : y ∈ F (m₀ + 1) \ F m₀ :=
            ⟨(hyF (m₀ + 1) hm₀k).mpr ((U (m₀ + 1)).add_mem hv1 he_U1),
             fun hm ↦ he_not_U0 (by simpa using (U m₀).sub_mem ((hyF m₀ hm₀k.le).mp hm) hv0_in)⟩
          exact ⟨y, ⟨hGF ▸ sdiff_subset_nestedUnion_of_even hm₀k hm₀_even hy_shell, hye⟩, hye,
            hπy0.trans (by simp_rw [hqw_eq]; exact Projectivization.mk_rep p)⟩
        · have hz_shell : z ∈ F (m₀ + 1) \ F m₀ :=
            ⟨(hzF (m₀ + 1) hm₀k).mpr hv1, fun hm ↦ hv0_in ((hzF m₀ hm₀k.le).mp hm)⟩
          exact ⟨z, ⟨hGF ▸ sdiff_subset_nestedUnion_of_even hm₀k hm₀_even hz_shell, hze⟩, hze, hπz⟩
      · have hz_in : z ∈ F (m₀ + (t + 1)) \ F (m₀ + t) :=
          ⟨(hπ_mem (by omega) (by omega) z hze).mp hpt.1,
           fun hm ↦ hpt.2 ((hπ_mem (by omega) (by omega) z hze).mpr hm)⟩
        exact ⟨z, ⟨hGF ▸ sdiff_subset_nestedUnion_of_even (by omega) (hm₀_even.add hteven)
          (by simpa [Nat.add_assoc] using hz_in), hze⟩, hze, hπz⟩
    · rintro ⟨g, ⟨hgG, hge⟩, _, rfl⟩
      obtain ⟨j, hjk, hjeven, hgj⟩ := mem_nestedUnion_iff.mp (hGF ▸ hgG)
      by_cases hjm : j ≤ m₀
      · exact sdiff_subset_nestedUnion_of_even (by omega) ⟨0, rfl⟩
          ⟨(hπ_mem le_rfl (by omega) g hge).mpr (hF.mono (by omega) hm₀k hgj.1), by simp [F']⟩
      · let t := j - m₀
        have hteven : Even t := by
          obtain ⟨a, ha⟩ := hm₀_even; obtain ⟨b, hb⟩ := hjeven; exact ⟨b - a, by omega⟩
        refine sdiff_subset_nestedUnion_of_even (i := t) (by omega) hteven ⟨?_, fun hm ↦ hgj.2 ?_⟩
        · exact (hπ_mem (by omega) (by omega) g hge).mpr
            (by simpa [show m₀ + (t + 1) = j + 1 by omega] using hgj.1)
        · have hm' := (hπ_mem (by omega) (by omega) g hge).mp hm
          rwa [show m₀ + t = j by omega] at hm'
  let N₁ := ((projGeom K r) ↾ G) ／ {e}
  let N₂ := (projGeomMatroid K Q) ↾ G_Q
  have hN₁_vec : N₁ = vectorMatroid K (q ∘ Projectivization.rep) (G \ {e}) := by
    dsimp only [N₁]; rw [projGeom_def, projGeomMatroid_def,
      vectorMatroid_restrict (K := K) (fun p ↦ p.rep) (subset_univ G), vectorMatroid_contract,
      inter_eq_self_of_subset_left (singleton_subset_iff.mpr he), image_singleton]
  have hN₁_indep (J : Set (ℙ K (Fin r → K))) :
      N₁.Indep J ↔ J ⊆ G \ {e} ∧ LinearIndependent K (fun x : J ↦ q x.1.rep) := by
    rw [hN₁_vec, vectorMatroid_indep_iff]; rfl
  let sec_fn : G_Q → ↥(G \ {e}) := fun p ↦
    ⟨((hπ_surj_GQ p.1).mp p.2).choose, ((hπ_surj_GQ p.1).mp p.2).choose_spec.1⟩
  have hsec_π (p : G_Q) : π (sec_fn p).1 (sec_fn p).2.2 = p.1 :=
    ((hπ_surj_GQ p.1).mp p.2).choose_spec.2.choose_spec
  have hsec_inj : Function.Injective sec_fn := fun p₁ p₂ h12 ↦ Subtype.ext <| by
    have h : (sec_fn p₁).1 = (sec_fn p₂).1 := congr_arg Subtype.val h12
    rw [← hsec_π p₁, ← hsec_π p₂]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by simp [h]⟩
  let T : Set (ℙ K (Fin r → K)) := Set.range fun p : G_Q ↦ (sec_fn p).1
  have hT_sub : T ⊆ G \ {e} := by rintro _ ⟨p, rfl⟩; exact (sec_fn p).2
  have hN₁E : N₁.E = G \ {e} := by rw [hN₁_vec, vectorMatroid_ground]
  have hN₂E : N₂.E = G_Q := restrict_ground_eq
  have hN₁TE : (N₁ ↾ T).E = T := restrict_ground_eq
  let e_T : G_Q ≃ T := Equiv.ofInjective (fun p : G_Q ↦ (sec_fn p).1)
    (Subtype.val_injective.comp hsec_inj)
  let f_eq : N₂.E ≃ (N₁ ↾ T).E :=
    { toFun := fun p ↦ ⟨(e_T ⟨p.1, hN₂E.subset p.2⟩).1, hN₁TE.symm.subset (e_T _).2⟩
      invFun := fun y ↦ ⟨(e_T.symm ⟨y.1, hN₁TE.subset y.2⟩).1, hN₂E.symm.subset (e_T.symm _).2⟩
      left_inv := fun p ↦ Subtype.ext (congr_arg Subtype.val (e_T.left_inv ⟨p.1, _⟩))
      right_inv := fun y ↦ Subtype.ext (congr_arg Subtype.val (e_T.right_inv ⟨y.1, _⟩)) }
  have hIso_N₂_T : N₂.IsIso (N₁ ↾ T) := by
    refine ⟨Iso.ofForallIndep f_eq fun I ↦ ?_⟩
    have hIGQ : ((↑) '' I : Set (ℙ K Q)) ⊆ G_Q := by rintro _ ⟨p, _, rfl⟩; exact hN₂E.subset p.2
    have hfIT : ((↑) '' (f_eq '' I) : Set (ℙ K (Fin r → K))) ⊆ T := by
      rintro _ ⟨y, _, rfl⟩; exact hN₁TE.subset y.2
    rw [show N₂.Indep ((↑) '' I) ↔ (projGeomMatroid K Q).Indep ((↑) '' I) by
        dsimp only [N₂]; rw [restrict_indep_iff, and_iff_left hIGQ],
      restrict_indep_iff, and_iff_left hfIT, hN₁_indep, and_iff_right (hfIT.trans hT_sub),
      projGeomMatroid_indep_iff]
    let e₁ : I ≃ ↥((↑) '' I : Set (ℙ K Q)) := Equiv.Set.image Subtype.val I Subtype.val_injective
    let e₂ : I ≃ ↥((↑) '' (f_eq '' I) : Set (ℙ K (Fin r → K))) :=
      (Equiv.Set.image f_eq I f_eq.injective).trans
        (Equiv.Set.image Subtype.val _ Subtype.val_injective)
    rw [← linearIndependent_equiv e₁, ← linearIndependent_equiv e₂]
    have hc_ex (x : I) : ∃ c : Kˣ, c • x.1.1.rep = q (e₂ x).1.rep := by
      let p : G_Q := ⟨x.1.1, hN₂E.subset x.1.2⟩
      have hrep : (Projectivization.mk K (q (sec_fn p).1.rep) _).rep = x.1.1.rep :=
        congr_arg Projectivization.rep (hsec_π p)
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K
        (q (sec_fn p).1.rep) (hq_ne _ (sec_fn p).2.2)
      exact ⟨c⁻¹, by
        change c⁻¹ • x.1.1.rep = q (sec_fn p).1.rep; rw [← hrep, ← hc, inv_smul_smul]⟩
    choose c hc using hc_ex
    rw [show ((fun p : ↥((↑) '' I : Set (ℙ K Q)) ↦ p.1.rep) ∘ e₁) =
          fun x : I ↦ x.1.1.rep from rfl,
        show ((fun z : ↥((↑) '' (f_eq '' I) : Set (ℙ K (Fin r → K))) ↦ q z.1.rep) ∘ e₂) =
          fun x : I ↦ c x • x.1.1.rep from funext fun x ↦ (hc x).symm]
    exact ⟨fun h ↦ h.units_smul c, fun h ↦ by
      convert h.units_smul c⁻¹ using 1
      ext x; simp only [Pi.smul_apply', Pi.inv_apply, inv_smul_smul]⟩
  have hT_simple : (N₁ ↾ T).Simple := by
    obtain ⟨eIso⟩ := hIso_N₂_T
    have : N₂.Simple := restrict_simple_of_simple (projGeomMatroid K Q) (subset_univ G_Q)
    exact ⟨fun I hIE hI ↦ by
      rw [← eIso.image_symm_image hIE, eIso.indep_image_iff (eIso.symm.image_subset_ground I)]
      exact N₂.indep_of_encard_le_two (eIso.symm.image_subset_ground I)
        (by rwa [eIso.symm.encard_image hIE])⟩
  have hIso_T_simp : (N₁ ↾ T).IsIso N₁.simplify := by
    refine simplify_isIso_of_simple_subset (hN₁E.symm ▸ hT_sub) hT_simple fun x hx ↦ ?_
    have hxG : x ∈ G \ {e} := hN₁E ▸ hx.mem_ground
    let p : G_Q := ⟨π x hxG.2, (hπ_surj_GQ _).mpr ⟨x, hxG, hxG.2, rfl⟩⟩
    let t := (sec_fn p).1
    have htG : t ∈ G \ {e} := hT_sub ⟨p, rfl⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp (hsec_π p)
    refine ⟨t, ⟨p, rfl⟩, ?_⟩
    rw [parallel_iff_rk, hN₁_vec, vectorMatroid_rk_eq_finrank, vectorMatroid_rk_eq_finrank,
      vectorMatroid_rk_eq_finrank, inter_eq_self_of_subset_left (singleton_subset_iff.mpr hxG),
      inter_eq_self_of_subset_left (singleton_subset_iff.mpr htG),
      inter_eq_self_of_subset_left (pair_subset hxG htG), image_singleton, image_singleton]
    dsimp only [Function.comp_apply]
    rw [finrank_span_singleton (hq_ne x hxG.2), finrank_span_singleton (hq_ne t htG.2)]
    refine ⟨rfl, rfl, ?_⟩
    have hspan_eq : Submodule.span K ((q ∘ Projectivization.rep) '' {x, t}) =
        Submodule.span K {q x.rep} := le_antisymm
      (Submodule.span_le.mpr <| by
        rintro _ ⟨z, hz, rfl⟩
        exact (mem_insert_iff.mp hz).elim (fun hzx ↦ hzx ▸ Submodule.mem_span_singleton_self _)
          fun hzt ↦ (mem_singleton_iff.mp hzt) ▸ Submodule.mem_span_singleton.mpr ⟨c, hc⟩)
      (Submodule.span_mono (singleton_subset_iff.mpr ⟨x, mem_insert x {t}, rfl⟩))
    rw [hspan_eq, finrank_span_singleton (hq_ne x hxG.2)]
  let eQ := projGeomMatroidIsoOfLinearEquiv (Module.finBasisOfFinrankEq K Q hrkQ).equivFun
  refine ⟨eQ.image G_Q,
    isFlatTarget_iso_image eQ (isFlatTarget_iff.mpr ⟨k - m₀, F', hF'_seq, rfl⟩), ?_⟩
  rw [simplifyContract_def]
  have hIsoQ : ((projGeom K (r - 1)) ↾ eQ.image G_Q).IsIso N₂ :=
    ⟨(eQ.restrict (subset_univ G_Q)).symm⟩
  exact IsIso.trans hIsoQ (hIso_N₂_T.trans hIso_T_simp)

/-- **Proposition `targetcontraction` (general subset form)**: For any projective target `G` of
`projGeom K r` and any subset `C`, the simplified contraction
`((projGeom K r) ↾ G).simplifyContract C` is isomorphic to a projective target `(projGeom K s) ↾ G'`
for some ambient rank `s`. -/
theorem projTarget_simplifyContract {K : Type*} [Field K] {r : ℕ}
    {G C : Set (ℙ K (Fin r → K))} (hG : IsFlatTarget (projGeom K r) G) :
    ∃ s G', IsFlatTarget (projGeom K s) G' ∧
      ((projGeom K s) ↾ G').IsIso (((projGeom K r) ↾ G).simplifyContract C) := by
  induction r with
  | zero =>
    have hCE : C ∩ ((projGeom K 0) ↾ G).E = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x _ ↦ x.rep_ne_zero (Subsingleton.elim _ _)
    have : ((projGeom K 0) ↾ G).Simple := restrict_simple_of_simple (projGeom K 0) (subset_univ G)
    refine ⟨0, G, hG, ?_⟩
    have heq : ((projGeom K 0) ↾ G).simplifyContract C = (projGeom K 0) ↾ G := by
      rw [← simplifyContract_inter_ground, hCE, simplifyContract_empty]
    exact heq.symm ▸ isIso_refl _
  | succ m ih =>
    have : ((projGeom K (m + 1)) ↾ G).Simple :=
      restrict_simple_of_simple (projGeom K (m + 1)) (subset_univ G)
    have : RankFinite ((projGeom K (m + 1)) ↾ G) :=
      (restrict_isRestriction (projGeom K (m + 1)) G (subset_univ G)).rankFinite
    by_cases hCG : (C ∩ G).Nonempty
    · obtain ⟨e, heC, heG⟩ := hCG
      obtain ⟨G₁, hG₁, hIso₁⟩ := projTarget_contract_elem hG heG
      let M₀ := (projGeom K (m + 1)) ↾ G
      have hM₀E : M₀.E = G := restrict_ground_eq
      let D : Set (ℙ K (Fin (m + 1) → K)) := (C ∩ G) \ {e}
      have hDE : D ⊆ (M₀ ／ {e}).E := fun _ hx ↦ by
        rw [contract_ground, hM₀E]; exact ⟨hx.1.2, hx.2⟩
      have hCD_eq : M₀ ／ (C ∩ G) = (M₀ ／ {e}) ／ D := by
        rw [contract_contract, show {e} ∪ D = C ∩ G from
          union_sdiff_cancel (singleton_subset_iff.mpr ⟨heC, heG⟩)]
      have : RankFinite (M₀ ／ {e}) := rankFinite_contract M₀ {e}
      obtain ⟨C', _, hIso_step⟩ := simplify_simplifyContract_exists_isIso (M₀ ／ {e}) D hDE
      have hIso_M₀ : ((M₀.simplifyContract {e}).simplifyContract C').IsIso
          (M₀.simplifyContract C) := by
        rw [← M₀.simplifyContract_inter_ground C, hM₀E, simplifyContract_def M₀ (C ∩ G), hCD_eq,
          simplifyContract_def M₀ {e}]
        exact hIso_step
      obtain ⟨C'', _, hIso₂⟩ := hIso₁.symm.exists_simplifyContract_isIso C'
      obtain ⟨s, G', hG', hIso₃⟩ := ih (C := C'') hG₁
      exact ⟨s, G', hG', hIso₃.trans (hIso₂.symm.trans hIso_M₀)⟩
    · rw [not_nonempty_iff_eq_empty] at hCG
      have heq : ((projGeom K (m + 1)) ↾ G).simplifyContract C = (projGeom K (m + 1)) ↾ G := by
        rw [← simplifyContract_inter_ground, show C ∩ ((projGeom K (m + 1)) ↾ G).E = ∅ by
          rwa [restrict_ground_eq], simplifyContract_empty]
      exact ⟨m + 1, G, hG, heq.symm ▸ isIso_refl _⟩

/-- **Corollary `inducedminor`**: The class of projective targets over `K` is closed under induced
minors. -/
theorem projTarget_closed_under_inducedMinor {K : Type*} [Field K] {β : Type*} {r : ℕ}
    {G : Set (ℙ K (Fin r → K))} {N : Matroid β} (hG : IsFlatTarget (projGeom K r) G)
    (hN : ((projGeom K r) ↾ G).HasInducedMinor N) :
    ∃ s G', IsFlatTarget (projGeom K s) G' ∧ ((projGeom K s) ↾ G').IsIso N := by
  have : RankFinite ((projGeom K r) ↾ G) :=
    (restrict_isRestriction (projGeom K r) G (subset_univ G)).rankFinite
  obtain ⟨L, hLN, s, G', hG', hIso⟩ := hN.induction_on
    (motive := fun L ↦ ∃ s G', IsFlatTarget (projGeom K s) G' ∧ ((projGeom K s) ↾ G').IsIso L)
    ⟨r, G, hG, isIso_refl _⟩
    (fun {K₀ F} hMK hF ⟨s, G', hG', hIso⟩ ↦ by
      have : RankFinite K₀ := hMK.rankFinite
      have hIR : ((projGeom K s) ↾ G').HasInducedRestriction (K₀ ↾ F) :=
        hIso.hasInducedRestriction_iff_left.mpr
          (hasInducedRestriction_iff.mpr ⟨F, hF, isIso_refl _⟩)
      have hrk : (K₀ ↾ F).rank ≤ s := by
        have h1 : (K₀ ↾ F).rank ≤ K₀.rank :=
          (hasInducedRestriction_iff.mpr ⟨F, hF, isIso_refl _⟩).rank_le
        have h2 : ((projGeom K s) ↾ G').rank = K₀.rank := let ⟨e⟩ := hIso; e.rank_eq
        have h3 : ((projGeom K s) ↾ G').rank ≤ (projGeom K s).rank := by
          rw [← rk_ground, restrict_ground_eq, restrict_rk_eq (projGeom K s) Subset.rfl]
          exact (projGeom K s).rk_le_rank G'
        rw [projGeom_rank] at h3; omega
      exact ⟨s, projTarget_closed_under_inducedRestriction hG' hIR hrk⟩)
    (fun {K₀} C _ ⟨s, G', hG', hIso⟩ ↦ by
      obtain ⟨D, _, hIsoD⟩ := hIso.symm.exists_simplifyContract_isIso C
      obtain ⟨s', G'', hG'', hIso''⟩ := projTarget_simplifyContract (C := D) hG'
      exact ⟨s', G'', hG'', hIso''.trans hIsoD.symm⟩)
  exact ⟨s, G', hG', hIso.trans hLN⟩

end ContractionAndInducedMinor

/-! ### 6. Connectedness of Projective Targets -/

section Connectedness

private lemma projGeom_set_finite {K : Type*} [Field K] [Finite K] {r : ℕ}
    (S : Set (ℙ K (Fin r → K))) : S.Finite :=
  (projGeom K r).ground_finite.subset (subset_univ S)

private lemma connected_of_spanning_connected_restrict {α : Type*} {N : Matroid α} [RankFinite N]
    [N.Loopless] {A : Set α} (hAE : A ⊆ N.E) (hconn : (N ↾ A).Connected)
    (hrk : N.rk A = N.rank) : N.Connected := by
  refine ⟨fun X hX ↦ ?_⟩
  have hsum := (isSeparator_iff_rk_add_rk_compl_eq_rank.mp hX).2
  have heq_empty_of_rk_zero {Y : Set α} (hYE : Y ⊆ N.E) (hY0 : N.rk Y = 0) : Y = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      have h1 : N.rk {y} = 1 :=
        (parallel_iff_rk.mp (N.isNonloop_of_loopless (hYE hy)).parallel_refl).1
      have hle := N.rk_mono (singleton_subset_iff.mpr hy); omega
  rcases (hX.restrict hAE).eq_empty_or_eq_ground with hXA | hXA
  · have hle := N.rk_mono (show A ⊆ N.E \ X from fun a ha ↦
      ⟨hAE ha, fun haX ↦ notMem_empty a (hXA ▸ ⟨haX, ha⟩)⟩)
    exact Or.inl (heq_empty_of_rk_zero hX.subset_ground (by omega))
  · rw [restrict_ground_eq] at hXA
    have hle := N.rk_mono (show A ⊆ X from fun a ha ↦ (hXA ▸ ha).1)
    have h0 : N.E \ X = ∅ := heq_empty_of_rk_zero sdiff_subset (by omega)
    exact Or.inr (Subset.antisymm hX.subset_ground fun x hxE ↦
      by_contra fun hxX ↦ notMem_empty x (h0 ▸ ⟨hxE, hxX⟩))

private lemma affGeom_indep_triple {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    {x y z : U} (hxy : x ≠ y) (hcol : ∀ c : K, c • (x - y) ≠ z - x) :
    (affGeomMatroid K U).Indep {z, x, y} := by
  have hz_not : z ∉ ({x, y} : Set U) := by
    rintro (rfl | rfl) <;> [exact hcol 0 (by simp); exact hcol (-1) (by simp [neg_sub])]
  have hxy_ind : (affGeomMatroid K U).Indep {x, y} :=
    (affGeomMatroid K U).indep_of_encard_le_two (subset_univ _) (encard_pair hxy).le
  rw [hxy_ind.insert_indep_iff_of_notMem hz_not]
  refine ⟨mem_univ z, fun hcl ↦ ?_⟩
  rw [mem_affGeomMatroid_closure_iff] at hcl
  have hx_m : x ∈ affineSpan K ({x, y} : Set U) := subset_affineSpan K _ (mem_insert x {y})
  obtain ⟨c, hc⟩ := mem_vectorSpan_pair.mp
    (vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hcl hx_m)
  exact hcol c (by simpa [vsub_eq_sub] using hc)

private lemma affGeomMatroid_connected_of_two_le_finrank {K U : Type*} [Field K]
    [AddCommGroup U] [Module K U] (hdim : 2 ≤ Module.finrank K U) :
    (affGeomMatroid K U).Connected := by
  refine connected_of_forall_circuitRel fun u _ v _ ↦ ?_
  by_cases huv : u = v
  · exact huv ▸ circuitRel_refl (mem_univ u)
  · have ha0 : u - v ≠ 0 := sub_ne_zero.mpr huv
    have hne_top : Submodule.span K {u - v} ≠ ⊤ := fun htop ↦ by
      have h1 := finrank_span_singleton (K := K) ha0; rw [htop, finrank_top] at h1; omega
    obtain ⟨b, hb_not⟩ : ∃ b : U, b ∉ Submodule.span K {u - v} := by
      by_contra! h; exact hne_top (eq_top_iff.mpr fun x _ ↦ h x)
    have hb0 : b ≠ 0 := fun h0 ↦ hb_not (h0 ▸ zero_mem _)
    have hnb (c : K) : c • (u - v) ≠ b :=
      fun hc ↦ hb_not (hc ▸ Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
    let C : Set U := {v + b, u + b, u, v}
    have h1 : (affGeomMatroid K U).Indep {u + b, u, v} :=
      affGeom_indep_triple huv fun c hc ↦ hnb c (by simpa using hc)
    have h2 : (affGeomMatroid K U).Indep {v + b, u, v} :=
      affGeom_indep_triple huv fun c hc ↦ hnb (c + 1) (by rw [add_smul, one_smul, hc]; abel)
    have h34 {x y : U} (hxy : x - y = u - v ∨ x - y = -(u - v)) :
        (affGeomMatroid K U).Indep {y + b, x, x + b} :=
      affGeom_indep_triple (fun h ↦ hb0 (by simpa using h.symm)) fun c hc ↦ by
        have hrel : (c + 1) • b = x - y := by
          have hc' : c • (-b) = y + b - x := by simpa [sub_add_cancel_left] using hc
          calc (c + 1) • b = b - c • (-b) := by
                rw [add_smul, one_smul, smul_neg, sub_neg_eq_add, add_comm]
            _ = b - (y + b - x) := by rw [hc']
            _ = x - y := by abel
        rcases hxy with hpos | hneg
        · rw [hpos] at hrel
          have hc1 : c + 1 ≠ 0 := fun h0 ↦ ha0 (by rw [← hrel, h0, zero_smul])
          exact hnb (c + 1)⁻¹ (by rw [← hrel, inv_smul_smul₀ hc1])
        · have hrel' : (-(c + 1)) • b = u - v := by rw [neg_smul, hrel, hneg, neg_neg]
          have hc1 : -(c + 1) ≠ 0 := fun h0 ↦ ha0 (by rw [← hrel', h0, zero_smul])
          exact hnb (-(c + 1))⁻¹ (by rw [← hrel', inv_smul_smul₀ hc1])
    have hvb_not : v + b ∉ ({u + b, u, v} : Set U) := by
      rintro (h | h | h)
      · exact huv (add_right_cancel h).symm
      · exact hnb 1 (by rw [one_smul]; exact (eq_sub_of_add_eq' h).symm)
      · exact hb0 (add_eq_left.mp h)
    have hvb_cl : v + b ∈ (affGeomMatroid K U).closure {u + b, u, v} := by
      rw [mem_affGeomMatroid_closure_iff]
      have hu_m : u ∈ affineSpan K ({u + b, u, v} : Set U) :=
        subset_affineSpan K _ (mem_insert_of_mem _ (mem_insert u {v}))
      have hv1 : v -ᵥ u ∈ vectorSpan K ({u + b, u, v} : Set U) :=
        vsub_mem_vectorSpan K (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton v)))
          (mem_insert_of_mem _ (mem_insert u {v}))
      have hv2 : (u + b) -ᵥ u ∈ vectorSpan K ({u + b, u, v} : Set U) :=
        vsub_mem_vectorSpan K (mem_insert _ _) (mem_insert_of_mem _ (mem_insert u {v}))
      have hv_sum : (v - u) + b ∈ vectorSpan K ({u + b, u, v} : Set U) := by
        simpa [vsub_eq_sub] using Submodule.add_mem _ hv1 hv2
      have hmem := vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan hu_m hv_sum
      have heq_vb : ((v - u) + b) +ᵥ u = v + b := by simp [vadd_eq_add]; abel
      rwa [heq_vb] at hmem
    have hC_dep : (affGeomMatroid K U).Dep C := dep_iff.mpr
      ⟨fun hind ↦ ((h1.insert_indep_iff_of_notMem hvb_not).mp hind).2 hvb_cl, subset_univ C⟩
    have hC_circ : (affGeomMatroid K U).IsCircuit C := by
      refine isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr ⟨hC_dep, fun w hw ↦ ?_⟩
      rcases hw with hw | hw | hw | hw <;> rw [hw]
      · exact h1.subset fun z hz ↦ hz.1.resolve_left hz.2
      · exact h2.subset fun z hz ↦ hz.1.elim Or.inl fun h ↦
          h.elim (fun h' ↦ (hz.2 h').elim) Or.inr
      · exact (h34 (Or.inr (neg_sub u v).symm)).subset fun z hz ↦ hz.1.elim
          (fun h ↦ Or.inr (Or.inr h)) fun h ↦ h.elim Or.inl fun h' ↦
            h'.elim (fun h'' ↦ (hz.2 h'').elim) fun h'' ↦ Or.inr (Or.inl h'')
      · exact (h34 (Or.inl rfl)).subset fun z hz ↦ hz.1.elim Or.inl fun h ↦
          h.elim (fun h' ↦ Or.inr (Or.inr h')) fun h' ↦
            h'.elim (fun h'' ↦ Or.inr (Or.inl h'')) fun h'' ↦ (hz.2 h'').elim
    exact hC_circ.circuitRel (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))

private lemma exists_le_isCoatom_and_finrank {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] :
    ∀ {m : ℕ} {W : Submodule K V}, Module.finrank K V - Module.finrank K W = m → W ≠ ⊤ →
      ∃ U : Submodule K V, W ≤ U ∧ IsCoatom U ∧ Module.finrank K U + 1 = Module.finrank K V
  | 0, W, hm, hW => by
    have hlt : Module.finrank K W < Module.finrank K V := by
      simpa [finrank_top] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW)
    omega
  | 1, W, hm, hW => by
    have hlt : Module.finrank K W < Module.finrank K V := by
      simpa [finrank_top] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW)
    refine ⟨W, le_rfl, ⟨hW, fun U' hWU' ↦ Submodule.eq_top_of_finrank_eq ?_⟩, by omega⟩
    have h1 := Submodule.finrank_lt_finrank_of_lt hWU'; have h2 := Submodule.finrank_le U'; omega
  | m + 2, W, hm, hW => by
    obtain ⟨v, hvW⟩ : ∃ v : V, v ∉ W := by
      by_contra! h; exact hW (eq_top_iff.mpr fun x _ ↦ h x)
    have hv0 : v ≠ 0 := fun h0 ↦ hvW (h0 ▸ W.zero_mem)
    let W' : Submodule K V := W ⊔ Submodule.span K {v}
    have hlt' : W < W' := lt_of_le_of_ne le_sup_left fun hEq ↦
      hvW (hEq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
    have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt'
    have hfin_le : Module.finrank K W' ≤ Module.finrank K W + 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span K {v})
      change Module.finrank K W' + _ = _ at h
      rw [finrank_span_singleton (K := K) hv0] at h; omega
    have hfin_eq : Module.finrank K W' = Module.finrank K W + 1 := by omega
    have hW'_ne : W' ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hfin_eq; omega
    obtain ⟨U, hW'U, hU, hrkU⟩ := exists_le_isCoatom_and_finrank (m := m + 1) (W := W')
      (by omega) hW'_ne
    exact ⟨U, le_sup_left.trans hW'U, hU, hrkU⟩

private lemma simple_rank_two_eq_unifOn {α : Type*} (M : Matroid α) [M.Simple] [RankFinite M]
    (hrk : M.rank = 2) : M = unifOn M.E 2 :=
  ext_indep rfl fun I hIE ↦ by
    rw [unifOn_indep_iff, and_iff_right hIE]
    refine ⟨fun hI ↦ ?_, fun hle ↦ M.indep_of_encard_le_two hIE hle⟩
    rw [← hI.eRk_eq_encard]; exact (M.eRk_le_eRank I).trans (by rw [← M.cast_rank_eq, hrk])

private lemma unifOn_isIso_unif {α : Type*} {E : Set α} (hE : E.Finite) (k : ℕ) :
    (unifOn E k).IsIso (unif k E.ncard) := by
  let _ : Fintype E := hE.fintype
  have hcard : Fintype.card E = E.ncard := by rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  let f : (unifOn E k).E ≃ (unif k E.ncard).E :=
    (Fintype.equivFinOfCardEq hcard).trans (Equiv.Set.univ (Fin E.ncard)).symm
  refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
  have hIE : ((↑) '' I : Set α) ⊆ E := by rintro _ ⟨x, _, rfl⟩; exact x.2
  rw [unifOn_indep_iff, unif_indep_iff, and_iff_right hIE,
    Subtype.val_injective.encard_image I, Subtype.val_injective.encard_image (f '' I),
    f.injective.encard_image I]

private lemma projTarget_connected_of_spanning {K : Type*} [Field K] [Fintype K] {d : ℕ}
    {G₀ : Set (ℙ K (Fin d → K))} (hG₀_target : IsFlatTarget (projGeom K d) G₀)
    (hrkG₀ : ((projGeom K d) ↾ G₀).rank = d) :
    ((projGeom K d) ↾ G₀).Connected ∨
      (Fintype.card K = 2 ∧ ((projGeom K d) ↾ G₀).IsIso (unif 2 2)) := by
  have : ((projGeom K d) ↾ G₀).Simple :=
    restrict_simple_of_simple (projGeom K d) (subset_univ G₀)
  have : RankFinite ((projGeom K d) ↾ G₀) :=
    (restrict_isRestriction (projGeom K d) G₀ (subset_univ G₀)).rankFinite
  by_cases hd1 : d ≤ 1
  · refine Or.inl (connected_of_subsingleton_ground fun x hx y hy ↦ by_contra fun hxy ↦ ?_)
    have hind : ((projGeom K d) ↾ G₀).Indep {x, y} :=
      ((projGeom K d) ↾ G₀).indep_of_encard_le_two (pair_subset hx hy) (encard_pair hxy).le
    have hle := ((projGeom K d) ↾ G₀).rk_le_rank {x, y}
    rw [hind.rk_eq_ncard, ncard_pair hxy, hrkG₀] at hle; omega
  · have hd2 : 2 ≤ d := by omega
    have hrk_d : (projGeom K d).rk G₀ = d := by
      have h := hrkG₀
      rwa [← rk_ground, restrict_ground_eq, restrict_rk_eq (projGeom K d) Subset.rfl] at h
    obtain ⟨k, E, hEcan, hG₀E⟩ := hG₀_target.exists_canonical
    have hE := hEcan.isNestedFlatSeq
    have hneE : (projGeom K d).E.Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have hG₀_emp : G₀ = ∅ := eq_empty_of_subset (subset_univ G₀) hemp
      rw [hG₀_emp, rk_empty] at hrk_d; omega
    have hk1 : 1 ≤ k := hE.pos_of_nonempty hneE
    have hss : E (k - 1) ⊂ (projGeom K d).E := hEcan.pred_ssubset_ground hneE
    have hm_even : Even (k - 1) := by
      by_contra hodd
      have hsub_Em : G₀ ⊆ E (k - 1) := by
        rw [hG₀E, show k = (k - 1) + 1 by omega, nestedUnion_succ, Nat.add_sub_cancel,
          ite_eq_right_iff.mpr fun h ↦ (hodd h).elim]
        exact nestedUnion_subset fun _ hi ↦ hE.mono hi (by omega)
      have hlt := projGeom_rk_lt_of_isFlat_ssubset (hE.isFlat (by omega)) hss
      have hle := (projGeom K d).rk_mono hsub_Em
      rw [rk_ground, projGeom_rank] at hlt; omega
    have hsdiff_sub : Set.univ \ E (k - 1) ⊆ G₀ := by
      rw [hG₀E, ← projGeom_ground K d, ← hE.last_eq]
      exact (show k = (k - 1) + 1 by omega) ▸
        sdiff_subset_nestedUnion_of_even (i := k - 1) (by omega) hm_even
    obtain ⟨W, hEW⟩ := projGeomMatroid_isFlat_iff.mp (hE.isFlat (show k - 1 ≤ k by omega))
    have hW_ne : W ≠ ⊤ := fun htop ↦ hss.ne (by rw [hEW, htop]; ext x; simp)
    obtain ⟨U, hWU, hU, hrkU⟩ := exists_le_isCoatom_and_finrank rfl hW_ne
    rw [Module.finrank_fin_fun] at hrkU
    let H : Set (ℙ K (Fin d → K)) := {x | x.rep ∈ U}
    have hEH : E (k - 1) ⊆ H := fun x hx ↦ hWU (by rwa [hEW] at hx)
    have hAG_sub : Set.univ \ H ⊆ G₀ := (sdiff_subset_sdiff Subset.rfl hEH).trans hsdiff_sub
    have hIso_AG : ((projGeom K d) ↾ (Set.univ \ H)).IsIso (affGeomMatroid K U) := by
      rw [← projGeom_ground K d, ← delete_eq_restrict]
      exact projGeomMatroid_delete_isIso_affGeomMatroid_of_isCoatom hU rfl
    rcases eq_or_lt_of_le hd2 with rfl | hd3
    · have hfinG₀ := projGeom_set_finite G₀
      have hcard_AG : (Set.univ \ H).ncard = Fintype.card K := by
        obtain ⟨eAG⟩ := hIso_AG
        have h1 : ((projGeom K 2) ↾ (Set.univ \ H)).E.ncard = (affGeomMatroid K U).E.ncard := by
          rw [← eAG.image_ground]; exact (eAG.ncard_image Subset.rfl).symm
        rw [restrict_ground_eq, affGeomMatroid_ncard_ground, show Module.finrank K U = 1 by omega,
          pow_one] at h1
        exact h1
      have hcard_le : Fintype.card K ≤ G₀.ncard := hcard_AG ▸ ncard_le_ncard hAG_sub hfinG₀
      have hunif : (projGeom K 2) ↾ G₀ = unifOn G₀ 2 := by
        simpa [restrict_ground_eq] using simple_rank_two_eq_unifOn ((projGeom K 2) ↾ G₀) hrkG₀
      by_cases hG3 : 3 ≤ G₀.ncard
      · left; rw [hunif]
        exact unifOn_connected_of_pos (by omega)
          (by rw [← hfinG₀.cast_ncard_eq]; exact Nat.cast_le.mpr hG3)
      · right
        have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
        have hG2 : G₀.ncard = 2 := by omega
        have hIsoU := unifOn_isIso_unif hfinG₀ 2
        rw [hG2] at hIsoU
        exact ⟨by omega, hunif ▸ hIsoU⟩
    · left
      have hconn_AG : ((projGeom K d) ↾ (Set.univ \ H)).Connected :=
        hIso_AG.connected_iff.mpr (affGeomMatroid_connected_of_two_le_finrank (by omega))
      have hres_eq := restrict_restrict_eq (projGeom K d) hAG_sub
      have hrk_AG : ((projGeom K d) ↾ G₀).rk (Set.univ \ H) = ((projGeom K d) ↾ G₀).rank := by
        obtain ⟨eAG⟩ := hIso_AG
        have h1 : ((projGeom K d) ↾ (Set.univ \ H)).rank = d := by
          rw [eAG.rank_eq, affGeomMatroid_rank_eq_finrank_add_one, hrkU]
        have h2 : (projGeom K d).rk (Set.univ \ H) = d := by
          rwa [← rk_ground, restrict_ground_eq, restrict_rk_eq (projGeom K d) Subset.rfl] at h1
        rw [restrict_rk_eq (projGeom K d) hAG_sub, h2, hrkG₀]
      exact connected_of_spanning_connected_restrict (by rwa [restrict_ground_eq])
        (hres_eq.symm ▸ hconn_AG) hrk_AG

/-- Every projective target `(projGeom K r) ↾ G` over a finite field `K` is either connected or
satisfies `Fintype.card K = 2` and `((projGeom K r) ↾ G).IsIso (unif 2 2)`. -/
theorem projTarget_connected_or_isIso_unif_two_two {K : Type*} [Field K] [Fintype K] {r : ℕ}
    {G : Set (ℙ K (Fin r → K))} (hG : IsFlatTarget (projGeom K r) G) :
    ((projGeom K r) ↾ G).Connected ∨
      (Fintype.card K = 2 ∧ ((projGeom K r) ↾ G).IsIso (unif 2 2)) := by
  let F₀ := (projGeom K r).closure G
  have hF₀ : (projGeom K r).IsFlat F₀ := (projGeom K r).isFlat_closure G
  have hsub : G ⊆ F₀ := (projGeom K r).subset_closure G (subset_univ G)
  let e := projGeomRestrictFlatIso hF₀
  have hG₀_target : IsFlatTarget (projGeom K ((projGeom K r).rk F₀)) (e.image G) :=
    isFlatTarget_iso_image e ((inter_eq_self_of_subset_left hsub) ▸ hG.inter_flat hF₀)
  have hIso₀ : ((projGeom K r) ↾ G).IsIso ((projGeom K ((projGeom K r).rk F₀)) ↾ e.image G) := by
    rw [← restrict_restrict_eq (projGeom K r) hsub]; exact ⟨e.restrict hsub⟩
  have hrkG₀ : ((projGeom K ((projGeom K r).rk F₀)) ↾ e.image G).rank = (projGeom K r).rk F₀ := by
    obtain ⟨e'⟩ := hIso₀
    rw [← e'.rank_eq, ← rk_ground, restrict_ground_eq, restrict_rk_eq (projGeom K r) Subset.rfl,
      ← (projGeom K r).rk_closure_eq G]
  exact (projTarget_connected_of_spanning hG₀_target hrkG₀).imp
    hIso₀.symm.connected_iff.mp (fun ⟨hq, hI⟩ ↦ ⟨hq, hIso₀.trans hI⟩)

/-- **Connectedness Lemma**: For any `2`-coloring `(G, R)` of `projGeom K r` over a finite field `K`
in which `G` is a flat target, each of `(projGeom K r) ↾ G` and `(projGeom K r) ↾ R` is connected
unless `Fintype.card K = 2` and it is isomorphic to `unif 2 2`. -/
theorem projTarget_connected {K : Type*} [Field K] [Fintype K] {r : ℕ}
    {G R : Set (ℙ K (Fin r → K))} (hc : TwoColoring (projGeom K r) G R)
    (hG : IsFlatTarget (projGeom K r) G) :
    (((projGeom K r) ↾ G).Connected ∨
        (Fintype.card K = 2 ∧ ((projGeom K r) ↾ G).IsIso (unif 2 2))) ∧
      (((projGeom K r) ↾ R).Connected ∨
        (Fintype.card K = 2 ∧ ((projGeom K r) ↾ R).IsIso (unif 2 2))) :=
  ⟨projTarget_connected_or_isIso_unif_two_two hG,
    projTarget_connected_or_isIso_unif_two_two (hc.isFlatTarget_iff.mp hG)⟩

/-- Outside the exceptional binary `U_{2, 2}` case, both `(projGeom K r) ↾ G` and
`(projGeom K r) ↾ R` are connected. -/
theorem projTarget_connected_of_not_unif_two_two {K : Type*} [Field K] [Fintype K] {r : ℕ}
    {G R : Set (ℙ K (Fin r → K))} (hc : TwoColoring (projGeom K r) G R)
    (hG : IsFlatTarget (projGeom K r) G)
    (hnot : ¬ (Fintype.card K = 2 ∧
      (((projGeom K r) ↾ G).IsIso (unif 2 2) ∨ ((projGeom K r) ↾ R).IsIso (unif 2 2)))) :
    ((projGeom K r) ↾ G).Connected ∧ ((projGeom K r) ↾ R).Connected := by
  obtain ⟨hGc, hRc⟩ := projTarget_connected hc hG
  exact ⟨hGc.resolve_right fun ⟨hq, hI⟩ ↦ hnot ⟨hq, Or.inl hI⟩,
    hRc.resolve_right fun ⟨hq, hI⟩ ↦ hnot ⟨hq, Or.inr hI⟩⟩

end Connectedness

/-! ### 7. Minimal Non-Targets and Lemma `rankcomp` -/

section MinimalNonTarget

/-- Every minimal non-target `G` of `projGeom K r` has full ambient rank `r`. -/
theorem projMinimalNonTarget_rk_eq {K : Type*} [DivisionRing K] {r : ℕ}
    {G : Set (ℙ K (Fin r → K))} (hG : IsMinimalNonTarget (projGeom K r) G) :
    (projGeom K r).rk G = r := by
  have hle : (projGeom K r).rk G ≤ r := by simpa [projGeom_rank] using (projGeom K r).rk_le_rank G
  refine le_antisymm hle (by_contra fun hlt ↦ hG.not_isFlatTarget ?_)
  let F := (projGeom K r).closure G
  have hF : (projGeom K r).IsFlat F := (projGeom K r).isFlat_closure G
  have hsub : G ⊆ F := (projGeom K r).subset_closure G (subset_univ G)
  have hFne : F ≠ (projGeom K r).E := fun heq ↦ hlt <| by
    rw [← (projGeom K r).rk_closure_eq G, show (projGeom K r).closure G = F from rfl, heq,
      rk_ground, projGeom_rank]
  exact ((inter_eq_self_of_subset_left hsub) ▸
    hG.inter_flat hF (hF.subset_ground.ssubset_of_ne hFne)).of_restrict_flat hF

/-- Complement symmetry for projective minimal non-targets under a `2`-coloring. -/
theorem TwoColoring.isMinimalNonTarget_iff {K : Type*} [DivisionRing K] {r : ℕ}
    {G R : Set (ℙ K (Fin r → K))} (hc : TwoColoring (projGeom K r) G R) :
    IsMinimalNonTarget (projGeom K r) G ↔ IsMinimalNonTarget (projGeom K r) R := by
  have haux {A B : Set (ℙ K (Fin r → K))} (hAB : TwoColoring (projGeom K r) A B)
      (hA : IsMinimalNonTarget (projGeom K r) A) : IsMinimalNonTarget (projGeom K r) B :=
    Papers.arxiv_2307_02423.isMinimalNonTarget_iff.mpr ⟨hAB.subset_right,
      hAB.not_isFlatTarget_right_of_isMinimalNonTarget hA,
      fun F hF hFss ↦ (hAB.restrict_flat hF.subset_ground).isFlatTarget_iff.mp
        (hA.inter_flat hF hFss)⟩
  exact ⟨haux hc, haux hc.symm⟩

/-- **Lemma `rankcomp`**: If `(G, R)` is a `2`-coloring of `projGeom K r` and `G` is a minimal
non-target of `projGeom K r`, then `(projGeom K r).rk R = r`. -/
theorem projMinimalNonTarget_rk_compl_eq {K : Type*} [DivisionRing K] {r : ℕ}
    {G R : Set (ℙ K (Fin r → K))} (hc : TwoColoring (projGeom K r) G R)
    (hG : IsMinimalNonTarget (projGeom K r) G) : (projGeom K r).rk R = r :=
  projMinimalNonTarget_rk_eq (hc.isMinimalNonTarget_iff.mp hG)

private lemma isFlatTarget_singleton_of_simple {α : Type*} (M : Matroid α) [M.Simple]
    {x : α} (hx : x ∈ M.E) : IsFlatTarget M {x} := by
  refine isFlatTarget_iff.mpr ⟨2, fun i ↦ if i = 0 then ∅ else if i = 1 then {x} else M.E,
    isNestedFlatSeq_iff.mpr ⟨rfl, rfl, ?_, ?_⟩, ?_⟩
  · intro i j hij _
    split_ifs <;> [exact Subset.rfl; exact empty_subset _; exact empty_subset _; omega;
      exact Subset.rfl; exact singleton_subset_iff.mpr hx; omega; omega; exact Subset.rfl]
  · intro i _; split_ifs
    · exact (simple_iff_isFlat_empty_and_singleton.mp inferInstance).1
    · exact (simple_iff_isFlat_empty_and_singleton.mp inferInstance).2 x hx
    · exact M.ground_isFlat
  · ext y; simp only [mem_singleton_iff, mem_nestedUnion_iff]
    refine ⟨fun hy ↦ ⟨0, by omega, ⟨0, rfl⟩, by simp [hy]⟩, fun ⟨i, hi, ⟨t, ht⟩, hy⟩ ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simpa using hy

/-- Unconditional sharp lower bound: every minimal non-target of `projGeom K r` has `2 ≤ r`. -/
theorem projMinimalNonTarget_two_le_r {K : Type*} [DivisionRing K] {r : ℕ}
    {G : Set (ℙ K (Fin r → K))} (hG : IsMinimalNonTarget (projGeom K r) G) : 2 ≤ r := by
  by_contra hlt
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · have hG0 : G = ∅ := eq_empty_iff_forall_notMem.mpr fun x _ ↦
      x.rep_ne_zero (Subsingleton.elim _ _)
    exact hG.not_isFlatTarget (hG0 ▸ isFlatTarget_empty_of_loopless (projGeom K 0))
  · have hsub : (Set.univ : Set (ℙ K (Fin 1 → K))).Subsingleton := fun x _ y _ ↦ by
      have hx0 : x.rep 0 ≠ 0 := fun h0 ↦ x.rep_ne_zero (funext fun i ↦ Fin.fin_one_eq_zero i ▸ h0)
      have hy0 : y.rep 0 ≠ 0 := fun h0 ↦ y.rep_ne_zero (funext fun i ↦ Fin.fin_one_eq_zero i ▸ h0)
      rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep y]
      refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
        ⟨Units.mk0 (x.rep 0 * (y.rep 0)⁻¹) (mul_ne_zero hx0 (inv_ne_zero hy0)), funext fun i ↦ ?_⟩
      rw [Fin.fin_one_eq_zero i]
      change (x.rep 0 * (y.rep 0)⁻¹) * y.rep 0 = x.rep 0
      rw [mul_assoc, inv_mul_cancel₀ hy0, mul_one]
    rcases (hsub.anti (subset_univ G)).eq_empty_or_singleton with rfl | ⟨x, rfl⟩
    · exact hG.not_isFlatTarget (isFlatTarget_empty_of_loopless (projGeom K 1))
    · exact hG.not_isFlatTarget (isFlatTarget_singleton_of_simple (projGeom K 1) (mem_univ x))

private lemma projGeom_two_ncard_univ {K : Type*} [Field K] [Fintype K] :
    (Set.univ : Set (ℙ K (Fin 2 → K))).ncard = Fintype.card K + 1 := by
  let v₀ : Fin 2 → K := ![1, 0]
  let p₀ : ℙ K (Fin 2 → K) := Projectivization.mk K v₀ (fun h ↦ one_ne_zero (congrFun h 0))
  let U : Submodule K (Fin 2 → K) := Submodule.span K {p₀.rep}
  have hrkU : Module.finrank K U = 1 := finrank_span_singleton p₀.rep_ne_zero
  have hU_co : IsCoatom U := ⟨fun htop ↦ by
      rw [htop, finrank_top, Module.finrank_fin_fun] at hrkU; omega,
    fun U' hUU' ↦ Submodule.eq_top_of_finrank_eq <| by
      have h1 := Submodule.finrank_lt_finrank_of_lt hUU'
      have h2 := Submodule.finrank_le U'; rw [Module.finrank_fin_fun] at h2 ⊢; omega⟩
  have hp₀_set : ({p₀} : Set (ℙ K (Fin 2 → K))) = {x | x.rep ∈ U} := by
    ext x; simp only [mem_singleton_iff, U]
    refine ⟨fun h ↦ h ▸ Submodule.mem_span_singleton_self _, fun hxU ↦ ?_⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxU
    have hc0 : c ≠ 0 := fun h0 ↦ x.rep_ne_zero (by rw [← hc, h0, zero_smul])
    rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep p₀]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨Units.mk0 c hc0, hc⟩
  obtain ⟨eAG⟩ := projGeomMatroid_delete_isIso_affGeomMatroid_of_isCoatom hU_co hp₀_set
  have h1 : (Set.univ \ {p₀} : Set (ℙ K (Fin 2 → K))).ncard = Fintype.card K := by
    have heq : ((projGeomMatroid K (Fin 2 → K)) ＼ {p₀}).E.ncard = (affGeomMatroid K U).E.ncard := by
      rw [← eAG.image_ground]; exact (eAG.ncard_image Subset.rfl).symm
    rwa [delete_ground, projGeomMatroid_ground, affGeomMatroid_ncard_ground, hrkU, pow_one] at heq
  rw [← union_sdiff_cancel (subset_univ ({p₀} : Set (ℙ K (Fin 2 → K)))),
    ncard_union_eq disjoint_sdiff_right (finite_singleton p₀) (projGeom_set_finite _),
    ncard_singleton, h1, add_comm]

/-- If a minimal non-target `G` of `projGeom K r` has no `unif 2 m` (`2 ≤ m ≤ Fintype.card K - 1`)
as an induced restriction, then `3 ≤ r`. -/
theorem projMinimalNonTarget_three_le_r_of_no_unif_two {K : Type*} [Field K] [Fintype K] {r : ℕ}
    {G : Set (ℙ K (Fin r → K))} (hG : IsMinimalNonTarget (projGeom K r) G)
    (hno : ∀ m, 2 ≤ m → m + 1 ≤ Fintype.card K →
      ¬ ((projGeom K r) ↾ G).HasInducedRestriction (unif 2 m)) : 3 ≤ r := by
  have hr2 := projMinimalNonTarget_two_le_r hG
  by_contra hlt
  obtain rfl : r = 2 := by omega
  have htwo_le {S : Set (ℙ K (Fin 2 → K))} (hS : IsMinimalNonTarget (projGeom K 2) S) :
      2 ≤ S.ncard := by
    by_contra hc1
    rcases (show S.ncard = 0 ∨ S.ncard = 1 by omega) with h0 | h1
    · rw [ncard_eq_zero (projGeom_set_finite S)] at h0
      exact hS.not_isFlatTarget (h0 ▸ isFlatTarget_empty_of_loopless (projGeom K 2))
    · obtain ⟨x, rfl⟩ := ncard_eq_one.mp h1
      exact hS.not_isFlatTarget (isFlatTarget_singleton_of_simple (projGeom K 2) (mem_univ x))
  have hcardG := htwo_le hG
  have hcardR := htwo_le ((TwoColoring.of_compl_left (subset_univ G)).isMinimalNonTarget_iff.mp hG)
  have hsum : G.ncard + ((projGeom K 2).E \ G).ncard = Fintype.card K + 1 := by
    rw [← ncard_union_eq disjoint_sdiff_right (projGeom_set_finite G) (projGeom_set_finite _),
      projGeom_ground, union_sdiff_cancel (subset_univ G), projGeom_two_ncard_univ]
  have : ((projGeom K 2) ↾ G).Simple := restrict_simple_of_simple (projGeom K 2) (subset_univ G)
  have : RankFinite ((projGeom K 2) ↾ G) :=
    (restrict_isRestriction (projGeom K 2) G (subset_univ G)).rankFinite
  have hrkG : ((projGeom K 2) ↾ G).rank = 2 := by
    rw [← rk_ground, restrict_ground_eq, restrict_rk_eq (projGeom K 2) Subset.rfl]
    exact projMinimalNonTarget_rk_eq hG
  have hunif : (projGeom K 2) ↾ G = unifOn G 2 := by
    simpa [restrict_ground_eq] using simple_rank_two_eq_unifOn ((projGeom K 2) ↾ G) hrkG
  have hIR : ((projGeom K 2) ↾ G).HasInducedRestriction (unif 2 G.ncard) :=
    (hasInducedRestriction_restrict_iff (subset_univ G)).mpr
      ⟨(projGeom K 2).E, (projGeom K 2).ground_isFlat, by
        rw [projGeom_ground, inter_univ, hunif]
        exact unifOn_isIso_unif (projGeom_set_finite G) 2⟩
  exact hno G.ncard hcardG (by omega) hIR

/-- Over a binary field (`Fintype.card K = 2`), every minimal non-target of `projGeom K r`
satisfies `3 ≤ r`. -/
theorem projMinimalNonTarget_three_le_r_of_card_two {K : Type*} [Field K] [Fintype K] {r : ℕ}
    {G : Set (ℙ K (Fin r → K))} (hq : Fintype.card K = 2)
    (hG : IsMinimalNonTarget (projGeom K r) G) : 3 ≤ r :=
  projMinimalNonTarget_three_le_r_of_no_unif_two hG fun _ _ _ ↦ by omega

end MinimalNonTarget

end Papers.arxiv_2307_02423
