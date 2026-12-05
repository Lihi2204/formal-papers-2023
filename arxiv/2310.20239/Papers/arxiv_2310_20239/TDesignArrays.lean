module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minquan Cheng, Kai Wan, Petros Elia,
   Giuseppe Caire, "Coded Caching Schemes for Multiaccess Topologies via Combinatorial Design",
   arXiv:2310.20239, https://arxiv.org/abs/2310.20239, DOI:
   https://doi.org/10.1109/tit.2025.3567008. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_20239/README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import Papers.arxiv_2310_20239.Defs
public import Papers.arxiv_2310_20239.MultiaccessModel

/-!
# Combinatorial `t`-Design Three-Array Construction and Candidate PDA (`arXiv:2310.20239`)

Node-placement array, user-retrieve array, and user-delivery candidate placement delivery array
constructed from a combinatorial `t-(Γ, L, 1)`-design, together with the local-retrievability star
property for multicast messages and the resulting transmission-load formula under standard Lean
axioms, for Cheng--Wan--Elia--Caire, *Coded Caching Schemes for Multiaccess Topologies via
Combinatorial Design* (`GMACC-10-10.tex`).

## Main declarations

- `Papers.arxiv_2310_20239.TDesignRow`, `card_tDesignRow`, `blockSubset`, `blockSubset_subset`,
  `card_blockSubset`, `blockSubset_injective`, `exists_blockSubset_eq`.
- `Papers.arxiv_2310_20239.tDesignNodePlacement`, `tDesignNodePlacement_card_col`,
  `tDesignUserRetrieve`, `tDesignUserRetrieve_eq_inducedRetrieveArray`, `card_disjoint_rows`.
- `Papers.arxiv_2310_20239.tDesignCandidatePDA`, `tDesignCandidatePDA_c1`,
  `tDesignCandidatePDA_c3`, `not_mem_usedLabels_tDesignCandidatePDA_of_subset`,
  `TDesignValidMsg`, `card_tDesignValidMsg`, `card_usedLabels_tDesignCandidatePDA_le`,
  `tDesign_pos_Z`, `tDesign_Z_lt_F`, `tDesign_pos_S`, `tDesign_isPDA_compressPDA`.
- `Papers.arxiv_2310_20239.proposition_one`, `card_inter_range_powersetCard`,
  `not_subset_block_of_inter_bounds_general`, `not_subset_block_of_inter_bounds`, `tDesignLoad`,
  `tDesignLoad_zero_eq_zero`, `tDesignLoad_zero_of_isTDesign`.

## Source correspondence

- Section V setup and Section V.A Node-placement array, Eqs. (24)--(26)
  (`\label{sec-packing-design}`, `GMACC-10-10.tex`, lines 1445--1477): `TDesignRow`,
  `card_tDesignRow`, `blockSubset`, `tDesignNodePlacement`, `tDesignNodePlacement_card_col`.
- Section V.B User-retrieve array, Eqs. (27)--(28) (`\label{eq-retrieve-subpackets}`,
  lines 1478--1497): `tDesignUserRetrieve`, `tDesignUserRetrieve_eq_inducedRetrieveArray`,
  `card_disjoint_rows`.
- Section V.C User-delivery array and C1/C3 verification, Eqs. (29)--(31b)
  (`\label{subsection-design-delivery-array}`, lines
  1498--1566): `tDesignCandidatePDA`, `tDesignCandidatePDA_c1`, `tDesignCandidatePDA_c3`,
  `not_mem_usedLabels_tDesignCandidatePDA_of_subset`, `TDesignValidMsg`, `card_tDesignValidMsg`,
  `card_usedLabels_tDesignCandidatePDA_le`, `tDesign_isPDA_compressPDA`.
- Section V.D Proposition 1 and multicast redundancy count, Eqs. (32)--(33)
  (`\label{sub-perform}`, lines 1569--1600; `proposition_one` uses only the lower intersection
  bound `t + 1 ≤ #(S.1 ∩ B.1)`): `proposition_one`, `card_inter_range_powersetCard`,
  `not_subset_block_of_inter_bounds_general`, `not_subset_block_of_inter_bounds`, `tDesignLoad`,
  `tDesignLoad_zero_eq_zero`, `tDesignLoad_zero_of_isTDesign`.

## Formalization Notes

- In Theorem 1 (`\label{th-PDA-SS}`, Eq. (13) `\label{eq-load}`, lines 872--883), evaluating
  `tDesignLoad` at `g = 0` (`μ = 0`) when `K * L.choose t = Γ.choose t` yields
  `tDesignLoad Γ L t K 0 = 0` (`tDesignLoad_zero_eq_zero`, `tDesignLoad_zero_of_isTDesign`); the
  resulting zero-memory unachievability disproof and repaired convex-hull theorem are established in
  `TDesignScheme.lean`.
-/

public section

namespace Papers.arxiv_2310_20239

open Finset

/-! ### 1. Row indexing, block-subset parameterization, and node/user arrays -/

/-- Number of `k`-element finite subsets of a finite type `Y`, represented as a subtype. -/
theorem card_subtype_finset_card {Y : Type*} [Fintype Y] (k : ℕ) :
    Fintype.card {D : Finset Y // #D = k} = (Fintype.card Y).choose k := by
  classical
  let e : {D : Finset Y // #D = k} ≃ (Finset.univ : Finset Y).powersetCard k :=
    ⟨fun D ↦ ⟨D.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, D.2⟩⟩,
     fun D ↦ ⟨D.1, (Finset.mem_powersetCard.mp D.2).2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- Row index type `(D, T)` of the `t`-design placement, retrieval, and delivery arrays, consisting
of a `g`-element subset `D` of cache-nodes `X` and a `t`-element subset `T` of `Fin L`. -/
abbrev TDesignRow (X : Type*) (g L t : ℕ) : Type _ :=
  {D : Finset X // #D = g} × {T : Finset (Fin L) // #T = t}

/-- Cardinality of `TDesignRow X g L t` equals `(Fintype.card X).choose g * L.choose t`. -/
theorem card_tDesignRow (X : Type*) [Fintype X] (g L t : ℕ) :
    Fintype.card (TDesignRow X g L t) = (Fintype.card X).choose g * L.choose t := by
  rw [Fintype.card_prod, card_subtype_finset_card, card_subtype_finset_card, Fintype.card_fin]

/-- Canonical map sending a `t`-subset `T` of `Fin L` to a `t`-subset of a block `b : B_set` in a
`t-(Γ, L, lam)`-design without requiring a linear order on the ground set `X`. -/
noncomputable def blockSubset {X : Type*} [Fintype X] {t Γ L lam : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam) (b : B_set)
    (T : {T : Finset (Fin L) // #T = t}) : Finset X :=
  let e : b.1 ≃ Fin L :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe b.1).trans (hB.card_block b.2))
  T.1.map (e.symm.toEmbedding.trans (Function.Embedding.subtype _))

/-- Definitional unfolding of `blockSubset`. -/
theorem blockSubset_def {X : Type*} [Fintype X] {t Γ L lam : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam) (b : B_set)
    (T : {T : Finset (Fin L) // #T = t}) :
    blockSubset hB b T =
      T.1.map ((Fintype.equivFinOfCardEq
        ((Fintype.card_coe b.1).trans (hB.card_block b.2))).symm.toEmbedding.trans
        (Function.Embedding.subtype _)) := by
  rfl

/-- Every `blockSubset hB b T` is contained in the block `b.1`. -/
theorem blockSubset_subset {X : Type*} [Fintype X] {t Γ L lam : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam) (b : B_set)
    (T : {T : Finset (Fin L) // #T = t}) : blockSubset hB b T ⊆ b.1 := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
  exact ((Fintype.equivFinOfCardEq ((Fintype.card_coe b.1).trans (hB.card_block b.2))).symm i).2

/-- Every `blockSubset hB b T` has cardinality `t`. -/
@[simp]
theorem card_blockSubset {X : Type*} [Fintype X] {t Γ L lam : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam) (b : B_set)
    (T : {T : Finset (Fin L) // #T = t}) : #(blockSubset hB b T) = t := by
  rw [blockSubset_def, Finset.card_map, T.2]

/-- For a fixed block `b`, `blockSubset hB b` is injective in the index subset `T`. -/
theorem blockSubset_injective {X : Type*} [Fintype X] {t Γ L lam : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam) (b : B_set) :
    Function.Injective (blockSubset hB b) := by
  intro T₁ T₂ h
  exact Subtype.ext (Finset.map_injective _ h)

/-- Every `t`-element subset `R ⊆ b.1` arises as `blockSubset hB b T` for some `T`. -/
theorem exists_blockSubset_eq {X : Type*} [Fintype X] {t Γ L lam : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam) (b : B_set)
    {R : Finset X} (hR_sub : R ⊆ b.1) (hR_card : #R = t) :
    ∃ T : {T : Finset (Fin L) // #T = t}, blockSubset hB b T = R := by
  classical
  let e : b.1 ≃ Fin L :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe b.1).trans (hB.card_block b.2))
  let R_sub : Finset b.1 := b.1.attach.filter fun x ↦ x.1 ∈ R
  have hR_map : R_sub.map (Function.Embedding.subtype _) = R := by
    ext x
    simp only [R_sub, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨a, _, haR, hax⟩ ↦ hax ▸ haR, fun hx ↦ ⟨x, hR_sub hx, hx, rfl⟩⟩
  have hR_sub_card : #R_sub = t := by
    rw [← Finset.card_map (Function.Embedding.subtype _), hR_map, hR_card]
  refine ⟨⟨R_sub.map e.toEmbedding, by rw [Finset.card_map, hR_sub_card]⟩, ?_⟩
  rw [blockSubset_def, ← hR_map]
  ext x
  simp only [Finset.mem_map, Function.Embedding.trans_apply, Function.Embedding.coe_subtype,
    Equiv.coe_toEmbedding, Subtype.exists]
  constructor
  · rintro ⟨i, ⟨a, ha, haR, hai⟩, hix⟩
    have heq : e.symm i = ⟨a, ha⟩ := by rw [← hai, Equiv.symm_apply_apply]
    refine ⟨a, ha, haR, ?_⟩
    change ((e.symm i : b.1) : X) = x at hix
    rw [← hix, heq]
  · rintro ⟨a, ha, haR, hax⟩
    refine ⟨e ⟨a, ha⟩, ⟨a, ha, haR, rfl⟩, ?_⟩
    change ((e.symm (e ⟨a, ha⟩) : b.1) : X) = x
    rw [Equiv.symm_apply_apply]
    exact hax

/-- Node-placement array `C` for a `t`-design multiaccess system: cache-node `x` caches row `(D, T)`
if and only if `x ∈ D`. -/
def tDesignNodePlacement (X : Type*) [DecidableEq X] (g L t : ℕ) :
    NodePlacementArray (TDesignRow X g L t) X :=
  Matrix.of fun j x ↦ decide (x ∈ j.1.1)

/-- Definitional unfolding of `tDesignNodePlacement`. -/
theorem tDesignNodePlacement_def (X : Type*) [DecidableEq X] (g L t : ℕ) :
    tDesignNodePlacement X g L t = Matrix.of (fun j x ↦ decide (x ∈ j.1.1)) := by
  rfl

@[simp]
theorem tDesignNodePlacement_apply {X : Type*} [DecidableEq X] (g L t : ℕ)
    (j : TDesignRow X g L t) (x : X) :
    tDesignNodePlacement X g L t j x = true ↔ x ∈ j.1.1 := by
  simp [tDesignNodePlacement]

/-- Each column of `tDesignNodePlacement` has `(Γ - 1).choose (g - 1) * L.choose t` cached entries
when `Fintype.card X = Γ` and `1 ≤ g`. -/
theorem tDesignNodePlacement_card_col {X : Type*} [Fintype X] [DecidableEq X]
    {Γ g L t : ℕ} (hΓ : Fintype.card X = Γ) (hg : 1 ≤ g) (x : X) :
    #(Finset.univ.filter fun j : TDesignRow X g L t ↦
      tDesignNodePlacement X g L t j x = true) = (Γ - 1).choose (g - 1) * L.choose t := by
  have hD : #(Finset.univ.filter fun D : {D : Finset X // #D = g} ↦ x ∈ D.1) =
      (Γ - 1).choose (g - 1) := by
    have hbij : #(Finset.univ.filter fun D : {D : Finset X // #D = g} ↦ x ∈ D.1) =
        #((Finset.univ.erase x).powersetCard (g - 1)) := by
      refine Finset.card_bij (fun D _ ↦ D.1.erase x) (fun D hD ↦ ?_) (fun D₁ h1 D₂ h2 heq ↦ ?_)
        (fun E hE ↦ ?_)
      · have hxD := (Finset.mem_filter.mp hD).2
        exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase x (Finset.subset_univ _),
          by rw [Finset.card_erase_of_mem hxD, D.2]⟩
      · have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        apply Subtype.ext
        rw [← Finset.insert_erase h1', ← Finset.insert_erase h2', heq]
      · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hE
        have hxE : x ∉ E := fun hx ↦ (Finset.mem_erase.mp (hsub hx)).1 rfl
        refine ⟨⟨insert x E, by
            rw [Finset.card_insert_of_notMem hxE, hcard, Nat.sub_add_cancel hg]⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self x E⟩,
          Finset.erase_insert hxE⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, hΓ]
  have hprod : (Finset.univ.filter fun j : TDesignRow X g L t ↦
      tDesignNodePlacement X g L t j x = true) =
      (Finset.univ.filter fun D : {D : Finset X // #D = g} ↦ x ∈ D.1) ×ˢ
        (Finset.univ : Finset {T : Finset (Fin L) // #T = t}) := by
    ext ⟨D, T⟩
    simp [tDesignNodePlacement_apply]
  rw [hprod, Finset.card_product, hD, Finset.card_univ, card_subtype_finset_card, Fintype.card_fin]

/-- User-retrieve array `U` for a `t`-design multiaccess system: user `B` retrieves row `(D, T)` if
and only if `(B.1 ∩ D).Nonempty`. -/
def tDesignUserRetrieve {X : Type*} [DecidableEq X] (g L t : ℕ) (B_set : Finset (Finset X)) :
    UserRetrieveArray (TDesignRow X g L t) B_set :=
  Matrix.of fun j B ↦ decide ((B.1 ∩ j.1.1).Nonempty)

/-- Definitional unfolding of `tDesignUserRetrieve`. -/
theorem tDesignUserRetrieve_def {X : Type*} [DecidableEq X] (g L t : ℕ)
    (B_set : Finset (Finset X)) :
    tDesignUserRetrieve g L t B_set =
      Matrix.of (fun j B ↦ decide ((B.1 ∩ j.1.1).Nonempty)) := by
  rfl

@[simp]
theorem tDesignUserRetrieve_apply {X : Type*} [DecidableEq X] (g L t : ℕ)
    (B_set : Finset (Finset X)) (j : TDesignRow X g L t) (B : B_set) :
    tDesignUserRetrieve g L t B_set j B = true ↔ (B.1 ∩ j.1.1).Nonempty := by
  simp [tDesignUserRetrieve]

/-- `tDesignUserRetrieve` coincides with the `inducedRetrieveArray` of `tDesignNodePlacement` under
block incidence `Subtype.val`. -/
theorem tDesignUserRetrieve_eq_inducedRetrieveArray {X : Type*} [DecidableEq X] (g L t : ℕ)
    (B_set : Finset (Finset X)) :
    tDesignUserRetrieve g L t B_set =
      inducedRetrieveArray (tDesignNodePlacement X g L t) Subtype.val := by
  ext j B
  rw [Bool.eq_iff_iff, tDesignUserRetrieve_apply, inducedRetrieveArray_apply]
  simp [Finset.Nonempty]

/-- Number of rows `j : TDesignRow X g L t` whose node subset `j.1.1` intersects a block `b` of
cardinality `L` on a ground set `X` of cardinality `Γ`. -/
theorem card_disjoint_rows {X : Type*} [Fintype X] [DecidableEq X]
    {Γ L g t : ℕ} (hΓ : Fintype.card X = Γ) {b : Finset X} (hb : #b = L) :
    #(Finset.univ.filter fun j : TDesignRow X g L t ↦ ¬ Disjoint j.1.1 b) =
      (Γ.choose g - (Γ - L).choose g) * L.choose t := by
  have hb_le : L ≤ Γ := by
    rw [← hb, ← hΓ, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ b)
  have hdisj_D : #(Finset.univ.filter fun D : {D : Finset X // #D = g} ↦ Disjoint D.1 b) =
      (Γ - L).choose g := by
    have hbij : #(Finset.univ.filter fun D : {D : Finset X // #D = g} ↦ Disjoint D.1 b) =
        #((Finset.univ \ b).powersetCard g) := by
      refine Finset.card_bij (fun D _ ↦ D.1) (fun D hD ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun E hE ↦ ?_)
      · exact Finset.mem_powersetCard.mpr
          ⟨Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hD).2⟩, D.2⟩
      · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hE
        exact ⟨⟨E, hcard⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.subset_sdiff.mp hsub).2⟩, rfl⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ b),
      Finset.card_univ, hΓ, hb]
  have hnot_D : #(Finset.univ.filter fun D : {D : Finset X // #D = g} ↦ ¬ Disjoint D.1 b) =
      Γ.choose g - (Γ - L).choose g := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset {D : Finset X // #D = g})) (p := fun D ↦ Disjoint D.1 b)
    rw [hdisj_D, Finset.card_univ, card_subtype_finset_card, hΓ] at hpart
    omega
  have hprod : (Finset.univ.filter fun j : TDesignRow X g L t ↦ ¬ Disjoint j.1.1 b) =
      (Finset.univ.filter fun D : {D : Finset X // #D = g} ↦ ¬ Disjoint D.1 b) ×ˢ
        (Finset.univ : Finset {T : Finset (Fin L) // #T = t}) := by
    ext ⟨D, T⟩; simp
  rw [hprod, Finset.card_product, hnot_D, Finset.card_univ, card_subtype_finset_card,
    Fintype.card_fin]

/-! ### 2. Candidate user-delivery array and PDA verification -/

/-- Candidate user-delivery array `Q` for a `t-(Γ, L, 1)`-design: assigns `.msg (D ∪ B(T))` when
`Disjoint D B` and `.star` otherwise. -/
noncomputable def tDesignCandidatePDA {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L : ℕ} (g : ℕ) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1) :
    Matrix (TDesignRow X g L t) B_set (PDAEntry {S : Finset X // #S = t + g}) :=
  Matrix.of fun j B ↦
    if hd : Disjoint j.1.1 B.1 then
      .msg ⟨j.1.1 ∪ blockSubset hB B j.2, by
        rw [Finset.card_union_of_disjoint (hd.mono_right (blockSubset_subset hB B j.2)),
          j.1.2, card_blockSubset, Nat.add_comm]⟩
    else .star

/-- Definitional unfolding of `tDesignCandidatePDA`. -/
theorem tDesignCandidatePDA_def {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L : ℕ} (g : ℕ) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1)
    (j : TDesignRow X g L t) (B : B_set) :
    tDesignCandidatePDA g hB j B =
      if hd : Disjoint j.1.1 B.1 then
        .msg ⟨j.1.1 ∪ blockSubset hB B j.2, by
          rw [Finset.card_union_of_disjoint (hd.mono_right (blockSubset_subset hB B j.2)),
            j.1.2, card_blockSubset, Nat.add_comm]⟩
      else .star := by
  rfl

@[simp]
theorem tDesignCandidatePDA_eq_star_iff {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L : ℕ} (g : ℕ) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1)
    (j : TDesignRow X g L t) (B : B_set) :
    tDesignCandidatePDA g hB j B = .star ↔ ¬ Disjoint j.1.1 B.1 := by
  by_cases hd : Disjoint j.1.1 B.1 <;> simp [tDesignCandidatePDA_def, hd]

/-- Entry `(j, B)` of `tDesignCandidatePDA` is `.star` if and only if user `B` retrieves row `j`
from its accessible cache-nodes. -/
theorem tDesignCandidatePDA_eq_star_iff_retrieve {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L : ℕ} (g : ℕ) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1)
    (j : TDesignRow X g L t) (B : B_set) :
    tDesignCandidatePDA g hB j B = .star ↔
      inducedRetrieveArray (tDesignNodePlacement X g L t) Subtype.val j B = true := by
  rw [tDesignCandidatePDA_eq_star_iff, ← tDesignUserRetrieve_eq_inducedRetrieveArray,
    tDesignUserRetrieve_apply, Finset.not_disjoint_iff]
  exact ⟨fun ⟨x, hxD, hxB⟩ ↦ ⟨x, Finset.mem_inter.mpr ⟨hxB, hxD⟩⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩⟩

/-- Uniform per-column star count for `tDesignCandidatePDA`: each column has
`(Γ.choose g - (Γ - L).choose g) * L.choose t` star entries. -/
theorem tDesignCandidatePDA_c1 {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L : ℕ} (g : ℕ) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1) (B : B_set) :
    #(Finset.univ.filter fun j : TDesignRow X g L t ↦ tDesignCandidatePDA g hB j B = .star) =
      (Γ.choose g - (Γ - L).choose g) * L.choose t := by
  simp_rw [tDesignCandidatePDA_eq_star_iff]
  exact card_disjoint_rows hB.card_ground (hB.card_block B.2)

private lemma unique_block_of_subset_one {X : Type*} [Fintype X]
    {t Γ L : ℕ} {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1)
    {R B₁ B₂ : Finset X} (hR : #R = t) (h1 : B₁ ∈ B_set) (h2 : B₂ ∈ B_set)
    (hs1 : R ⊆ B₁) (hs2 : R ⊆ B₂) : B₁ = B₂ := by
  classical
  have hc := hB.card_filter_subset_eq hR
  exact Finset.card_le_one.mp hc.le B₁ (Finset.mem_filter.mpr ⟨h1, hs1⟩)
    B₂ (Finset.mem_filter.mpr ⟨h2, hs2⟩)

private lemma exists_sdiff_of_card_eq_ne {X : Type*} {D₁ D₂ : Finset X}
    (hcard : #D₁ = #D₂) (hne : D₁ ≠ D₂) : ∃ x ∈ D₁, x ∉ D₂ := by
  by_contra h
  push Not at h
  exact hne (Finset.eq_of_subset_of_card_le h hcard.ge)

/-- Latin-star condition for `tDesignCandidatePDA`: any two distinct entries carrying the same
message label `S` lie in distinct rows and columns and have `.star` at both off-diagonal corners. -/
theorem tDesignCandidatePDA_c3 {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L : ℕ} (g : ℕ) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1)
    (j₁ j₂ : TDesignRow X g L t) (B₁ B₂ : B_set) (S : {S : Finset X // #S = t + g})
    (hne : (j₁, B₁) ≠ (j₂, B₂))
    (h1 : tDesignCandidatePDA g hB j₁ B₁ = .msg S)
    (h2 : tDesignCandidatePDA g hB j₂ B₂ = .msg S) :
    j₁ ≠ j₂ ∧ B₁ ≠ B₂ ∧
      tDesignCandidatePDA g hB j₁ B₂ = .star ∧ tDesignCandidatePDA g hB j₂ B₁ = .star := by
  rw [tDesignCandidatePDA_def] at h1 h2
  by_cases hd1 : Disjoint j₁.1.1 B₁.1; swap; · simp [hd1] at h1
  by_cases hd2 : Disjoint j₂.1.1 B₂.1; swap; · simp [hd2] at h2
  simp only [hd1, hd2, ↓reduceDIte] at h1 h2
  have hs1 : j₁.1.1 ∪ blockSubset hB B₁ j₁.2 = S.1 :=
    congrArg Subtype.val (PDAEntry.msg.inj h1)
  have hs2 : j₂.1.1 ∪ blockSubset hB B₂ j₂.2 = S.1 :=
    congrArg Subtype.val (PDAEntry.msg.inj h2)
  have hD_ne : j₁.1.1 ≠ j₂.1.1 := by
    intro hDeq
    have hdisj1 : Disjoint j₁.1.1 (blockSubset hB B₁ j₁.2) :=
      hd1.mono_right (blockSubset_subset hB B₁ j₁.2)
    have hdisj2 : Disjoint j₂.1.1 (blockSubset hB B₂ j₂.2) :=
      hd2.mono_right (blockSubset_subset hB B₂ j₂.2)
    have hReq : blockSubset hB B₁ j₁.2 = blockSubset hB B₂ j₂.2 := by
      have hu : j₁.1.1 ∪ blockSubset hB B₁ j₁.2 = j₁.1.1 ∪ blockSubset hB B₂ j₂.2 := by
        rw [hs1, ← hs2, hDeq]
      have := congrArg (· \ j₁.1.1) hu
      rwa [Finset.union_sdiff_cancel_left hdisj1,
        Finset.union_sdiff_cancel_left (hDeq ▸ hdisj2)] at this
    have hBeq : B₁ = B₂ := Subtype.ext (unique_block_of_subset_one hB (card_blockSubset hB B₁ j₁.2)
      B₁.2 B₂.2 (blockSubset_subset hB B₁ j₁.2) (hReq ▸ blockSubset_subset hB B₂ j₂.2))
    subst hBeq
    have hTeq : j₁.2 = j₂.2 := blockSubset_injective hB B₁ hReq
    exact hne (Prod.ext (Prod.ext (Subtype.ext hDeq) hTeq) rfl)
  obtain ⟨x, hx1, hx2⟩ := exists_sdiff_of_card_eq_ne (j₁.1.2.trans j₂.1.2.symm) hD_ne
  obtain ⟨y, hy2, hy1⟩ := exists_sdiff_of_card_eq_ne (j₂.1.2.trans j₁.1.2.symm) hD_ne.symm
  have hxB2 : x ∈ B₂.1 := by
    have hxS : x ∈ j₂.1.1 ∪ blockSubset hB B₂ j₂.2 := hs2.symm ▸ hs1 ▸ Finset.mem_union_left _ hx1
    exact blockSubset_subset hB B₂ j₂.2 ((Finset.mem_union.mp hxS).resolve_left hx2)
  have hyB1 : y ∈ B₁.1 := by
    have hyS : y ∈ j₁.1.1 ∪ blockSubset hB B₁ j₁.2 := hs1.symm ▸ hs2 ▸ Finset.mem_union_left _ hy2
    exact blockSubset_subset hB B₁ j₁.2 ((Finset.mem_union.mp hyS).resolve_left hy1)
  have hnd12 : ¬ Disjoint j₁.1.1 B₂.1 := Finset.not_disjoint_iff.mpr ⟨x, hx1, hxB2⟩
  have hnd21 : ¬ Disjoint j₂.1.1 B₁.1 := Finset.not_disjoint_iff.mpr ⟨y, hy2, hyB1⟩
  exact ⟨fun hj ↦ hD_ne (congrArg (fun p ↦ p.1.1) hj),
    fun hBeq ↦ hnd12 (hBeq ▸ hd1),
    (tDesignCandidatePDA_eq_star_iff g hB j₁ B₂).mpr hnd12,
    (tDesignCandidatePDA_eq_star_iff g hB j₂ B₁).mpr hnd21⟩

/-- When `1 ≤ g`, no `(t + g)`-subset `S` contained in a block of `B_set` occurs as a message label
in `tDesignCandidatePDA`. -/
theorem not_mem_usedLabels_tDesignCandidatePDA_of_subset {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L g : ℕ} (hg : 1 ≤ g) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1)
    {S : {S : Finset X // #S = t + g}} {B₀ : Finset X} (hB₀ : B₀ ∈ B_set) (hsub : S.1 ⊆ B₀) :
    S ∉ usedLabels (tDesignCandidatePDA g hB) := by
  rw [mem_usedLabels]
  rintro ⟨j, B, hmsg⟩
  rw [tDesignCandidatePDA_def] at hmsg
  by_cases hd : Disjoint j.1.1 B.1; swap; · simp [hd] at hmsg
  simp only [hd, ↓reduceDIte] at hmsg
  have hs : j.1.1 ∪ blockSubset hB B j.2 = S.1 := congrArg Subtype.val (PDAEntry.msg.inj hmsg)
  have hR_B₀ : blockSubset hB B j.2 ⊆ B₀ :=
    (Finset.subset_union_right.trans hs.le).trans hsub
  have hBeq : B.1 = B₀ := unique_block_of_subset_one hB (card_blockSubset hB B j.2)
    B.2 hB₀ (blockSubset_subset hB B j.2) hR_B₀
  obtain ⟨x, hxD⟩ := Finset.card_pos.mp (j.1.2 ▸ hg)
  have hxB : x ∈ B.1 := hBeq.symm ▸ hsub (hs ▸ Finset.mem_union_left _ hxD)
  exact Finset.disjoint_left.mp hd hxD hxB

/-- Subtype of `(t + g)`-subsets of `X` not contained in any block of `B_set`. -/
abbrev TDesignValidMsg {X : Type*} (B_set : Finset (Finset X)) (t g : ℕ) : Type _ :=
  {S : Finset X // #S = t + g ∧ ∀ B' ∈ B_set, ¬ S ⊆ B'}

/-- In a `t-(Γ, L, 1)`-design, `(t + g)`-subsets contained in distinct blocks are pairwise disjoint,
so `TDesignValidMsg B_set t g` has cardinality `Γ.choose (t + g) - #B_set * L.choose (t + g)`. -/
theorem card_tDesignValidMsg {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L : ℕ} (g : ℕ) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1) :
    #B_set * L.choose (t + g) ≤ Γ.choose (t + g) ∧
      Fintype.card (TDesignValidMsg B_set t g) = Γ.choose (t + g) - #B_set * L.choose (t + g) := by
  let allS := (Finset.univ : Finset X).powersetCard (t + g)
  let bad := B_set.biUnion fun B' ↦ B'.powersetCard (t + g)
  have hsub : bad ⊆ allS := by
    intro S hS
    rcases Finset.mem_biUnion.mp hS with ⟨B', _, hSB'⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hSB').2⟩
  have hdisj : (B_set : Set (Finset X)).PairwiseDisjoint (fun B' ↦ B'.powersetCard (t + g)) := by
    intro B₁ hB₁ B₂ hB₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro S hS₁ hS₂
    obtain ⟨hs1, hcard⟩ := Finset.mem_powersetCard.mp hS₁
    have hs2 := (Finset.mem_powersetCard.mp hS₂).1
    obtain ⟨T₀, hT₀S, hT₀card⟩ := Finset.exists_subset_card_eq (hcard ▸ Nat.le_add_right t g)
    exact hne (unique_block_of_subset_one hB hT₀card hB₁ hB₂ (hT₀S.trans hs1) (hT₀S.trans hs2))
  have hbad_card : #bad = #B_set * L.choose (t + g) := by
    rw [Finset.card_biUnion hdisj,
      Finset.sum_congr rfl fun B' hB' ↦ by rw [Finset.card_powersetCard, hB.card_block hB'],
      Finset.sum_const, smul_eq_mul]
  have hall_card : #allS = Γ.choose (t + g) := by
    rw [Finset.card_powersetCard, Finset.card_univ, hB.card_ground]
  have hle : #B_set * L.choose (t + g) ≤ Γ.choose (t + g) :=
    hbad_card ▸ hall_card ▸ Finset.card_le_card hsub
  refine ⟨hle, ?_⟩
  let e : TDesignValidMsg B_set t g ≃ (allS \ bad : Finset (Finset X)) :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_sdiff.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2.1⟩, fun hb ↦ by
          rcases Finset.mem_biUnion.mp hb with ⟨B', hB', hSB'⟩
          exact S.2.2 B' hB' (Finset.mem_powersetCard.mp hSB').1⟩⟩
      invFun := fun S ↦ ⟨S.1, by
        rcases Finset.mem_sdiff.mp S.2 with ⟨ha, hnb⟩
        exact ⟨(Finset.mem_powersetCard.mp ha).2, fun B' hB' hsub' ↦ hnb (Finset.mem_biUnion.mpr
          ⟨B', hB', Finset.mem_powersetCard.mpr ⟨hsub', (Finset.mem_powersetCard.mp ha).2⟩⟩)⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_sdiff_of_subset hsub,
    hall_card, hbad_card]

/-- Upper bound on the number of distinct message labels appearing in `tDesignCandidatePDA`: for
`1 ≤ g`, `#(usedLabels (tDesignCandidatePDA g hB)) ≤ Γ.choose (t + g) - #B_set * L.choose (t + g)`.
-/
theorem card_usedLabels_tDesignCandidatePDA_le {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L g : ℕ} (hg : 1 ≤ g) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1) :
    #(usedLabels (tDesignCandidatePDA g hB)) ≤ Γ.choose (t + g) - #B_set * L.choose (t + g) := by
  rw [← (card_tDesignValidMsg g hB).2, ← Finset.card_univ]
  rw [← Finset.card_image_of_injective _ Subtype.val_injective,
    ← Finset.card_image_of_injective (Finset.univ : Finset (TDesignValidMsg B_set t g))
      Subtype.val_injective]
  refine Finset.card_le_card fun S₀ hS₀ ↦ ?_
  rcases Finset.mem_image.mp hS₀ with ⟨S, hS, rfl⟩
  exact Finset.mem_image.mpr ⟨⟨S.1, S.2, fun B' hB' hsub ↦
    not_mem_usedLabels_tDesignCandidatePDA_of_subset hg hB (B₀ := B') hB' hsub hS⟩,
    Finset.mem_univ _, rfl⟩

private lemma choose_sub_lt_choose {Γ L g : ℕ} (hL : 1 ≤ L) (hg : 1 ≤ g) (hgL : g ≤ Γ - L) :
    0 < (Γ - L).choose g ∧ (Γ - L).choose g < Γ.choose g := by
  have h1 : 0 < (Γ - L).choose g := Nat.choose_pos hgL
  have h2 : (Γ - L).choose g ≤ (Γ - 1).choose g := Nat.choose_le_choose g (by omega)
  have h3 : 0 < (Γ - 1).choose (g - 1) := Nat.choose_pos (by omega)
  have h4 := Nat.choose_succ_succ (Γ - 1) (g - 1)
  simp only [Nat.succ_eq_add_one] at h4
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Γ), Nat.sub_add_cancel hg] at h4
  exact ⟨h1, by omega⟩

/-- Strict positivity `0 < Z` of the per-column star count when `1 ≤ t ≤ L` and `1 ≤ g ≤ Γ - L`. -/
theorem tDesign_pos_Z {t Γ L g : ℕ} (ht : 1 ≤ t) (htL : t ≤ L) (hg : 1 ≤ g) (hgL : g ≤ Γ - L) :
    0 < (Γ.choose g - (Γ - L).choose g) * L.choose t := by
  have hlt := (choose_sub_lt_choose (ht.trans htL) hg hgL).2
  exact Nat.mul_pos (Nat.sub_pos_of_lt hlt) (Nat.choose_pos htL)

/-- Strict upper bound `Z < F` when `1 ≤ t ≤ L` and `1 ≤ g ≤ Γ - L`. -/
theorem tDesign_Z_lt_F {t Γ L g : ℕ} (ht : 1 ≤ t) (htL : t ≤ L) (hg : 1 ≤ g) (hgL : g ≤ Γ - L) :
    (Γ.choose g - (Γ - L).choose g) * L.choose t < Γ.choose g * L.choose t := by
  obtain ⟨hpos, hlt⟩ := choose_sub_lt_choose (ht.trans htL) hg hgL
  exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.lt_of_lt_of_le hpos hlt.le) hpos)
    (Nat.choose_pos htL)

/-- Strict positivity `0 < S` of the compressed message count for `tDesignCandidatePDA`. -/
theorem tDesign_pos_S {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L g : ℕ} {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1)
    (ht : 1 ≤ t) (htL : t ≤ L) (hg : 1 ≤ g) (hgL : g ≤ Γ - L) :
    0 < #(usedLabels (tDesignCandidatePDA g hB)) := by
  have htΓ : t ≤ Γ := htL.trans (by omega)
  have hK : 0 < #B_set := Finset.card_pos.mpr (hB.nonempty htΓ)
  exact card_usedLabels_pos hK (Fintype.card_coe B_set)
    (by rw [card_tDesignRow, hB.card_ground])
    (tDesignCandidatePDA_c1 g hB) (tDesign_Z_lt_F ht htL hg hgL)

/-- Compressing `tDesignCandidatePDA` yields a `(K, F, Z, S)` placement delivery array on
`TDesignRow X g L t × B_set`. -/
theorem tDesign_isPDA_compressPDA {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L g : ℕ} {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1)
    (ht : 1 ≤ t) (htL : t ≤ L) (hg : 1 ≤ g) (hgL : g ≤ Γ - L) :
    IsPDA #B_set (Γ.choose g * L.choose t)
      ((Γ.choose g - (Γ - L).choose g) * L.choose t)
      #(usedLabels (tDesignCandidatePDA g hB))
      (compressPDA (tDesignCandidatePDA g hB)) := by
  have htΓ : t ≤ Γ := htL.trans (by omega)
  have hK : 0 < #B_set := Finset.card_pos.mpr (hB.nonempty htΓ)
  have hZF := tDesign_Z_lt_F ht htL hg hgL
  have hZ := tDesign_pos_Z ht htL hg hgL
  exact isPDA_compressPDA hK (hZ.trans hZF) hZ (Fintype.card_coe B_set)
    (by rw [card_tDesignRow, hB.card_ground]) (tDesignCandidatePDA_c1 g hB) hZF
    (tDesignCandidatePDA_c3 g hB)

/-! ### 3. Local multicast message retrievability and transmission load formula -/

/-- Local multicast retrievability property: for any column `B : B_set` and any `(t + g)`-subset
`S` with `t + 1 ≤ #(S.1 ∩ B.1)`, every entry `tDesignCandidatePDA g hB j B' = .msg S` forces
`tDesignCandidatePDA g hB j B = .star`. -/
theorem proposition_one {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L g : ℕ} {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1)
    (B B' : B_set) (j : TDesignRow X g L t) (S : {S : Finset X // #S = t + g})
    (hinter : t + 1 ≤ #(S.1 ∩ B.1))
    (hmsg : tDesignCandidatePDA g hB j B' = .msg S) :
    tDesignCandidatePDA g hB j B = .star := by
  rw [tDesignCandidatePDA_def] at hmsg
  by_cases hd' : Disjoint j.1.1 B'.1; swap; · simp [hd'] at hmsg
  simp only [hd', ↓reduceDIte] at hmsg
  have hs : j.1.1 ∪ blockSubset hB B' j.2 = S.1 := congrArg Subtype.val (PDAEntry.msg.inj hmsg)
  rw [tDesignCandidatePDA_eq_star_iff]
  intro hdisj
  have hsub : S.1 ∩ B.1 ⊆ blockSubset hB B' j.2 := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxS, hxB⟩
    rcases Finset.mem_union.mp (hs ▸ hxS) with hxD | hxR
    · exact False.elim (Finset.disjoint_left.mp hdisj hxD hxB)
    · exact hxR
  have hle : #(S.1 ∩ B.1) ≤ t :=
    (Finset.card_le_card hsub).trans_eq (card_blockSubset hB B' j.2)
  omega

/-- Exact count of `(t + g)`-subsets `S ⊆ X` satisfying `t + 1 ≤ #(S ∩ b) < t + g` for a subset `b`
of cardinality `L` on a ground set `X` of cardinality `Γ`. -/
theorem card_inter_range_powersetCard {X : Type*} [Fintype X] [DecidableEq X]
    {Γ L t g : ℕ} (hΓ : Fintype.card X = Γ) {b : Finset X} (hb : #b = L) :
    #(((Finset.univ : Finset X).powersetCard (t + g)).filter
        fun S ↦ t + 1 ≤ #(S ∩ b) ∧ #(S ∩ b) < t + g) =
      ∑ i ∈ Finset.Ico 1 g, L.choose (t + i) * (Γ - L).choose (g - i) := by
  let prodSet (i : ℕ) : Finset (Finset X × Finset X) :=
    (b.powersetCard (t + i)) ×ˢ ((Finset.univ \ b).powersetCard (g - i))
  let fib (i : ℕ) : Finset (Finset X) := (prodSet i).image fun p ↦ p.1 ∪ p.2
  have hfib_mem : ∀ {i : ℕ}, i ∈ Finset.Ico 1 g → ∀ {p : Finset X × Finset X},
      p ∈ prodSet i →
      Disjoint p.1 p.2 ∧ (p.1 ∪ p.2) ∩ b = p.1 ∧ (p.1 ∪ p.2) \ b = p.2 ∧
        #(p.1 ∪ p.2) = t + g := by
    intro i hi p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    obtain ⟨hs1, hc1⟩ := Finset.mem_powersetCard.mp hp1
    obtain ⟨hs2, hc2⟩ := Finset.mem_powersetCard.mp hp2
    have hdisj_b : Disjoint p.2 b := (Finset.subset_sdiff.mp hs2).2
    have hdisj : Disjoint p.1 p.2 := (hdisj_b.mono_right hs1).symm
    have hinter : (p.1 ∪ p.2) ∩ b = p.1 := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hxb⟩ ↦ h.resolve_right fun hx2 ↦ Finset.disjoint_left.mp hdisj_b hx2 hxb,
        fun hx1 ↦ ⟨Or.inl hx1, hs1 hx1⟩⟩
    have hsdiff : (p.1 ∪ p.2) \ b = p.2 := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h, hnb⟩ ↦ h.resolve_left fun hx1 ↦ hnb (hs1 hx1),
        fun hx2 ↦ ⟨Or.inr hx2, Finset.disjoint_left.mp hdisj_b hx2⟩⟩
    have hig : i < g := (Finset.mem_Ico.mp hi).2
    have hcard : #(p.1 ∪ p.2) = t + g := by
      rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]; omega
    exact ⟨hdisj, hinter, hsdiff, hcard⟩
  have heq_set : ((Finset.univ : Finset X).powersetCard (t + g)).filter
      (fun S ↦ t + 1 ≤ #(S ∩ b) ∧ #(S ∩ b) < t + g) = (Finset.Ico 1 g).biUnion fib := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_biUnion]
    constructor
    · rintro ⟨hScard, hlo, hhi⟩
      refine ⟨#(S ∩ b) - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨(S ∩ b, S \ b), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · refine Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, ?_⟩
        dsimp only; omega
      · refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S)
          (Subset.refl b), ?_⟩
        dsimp only
        have hpart := Finset.card_inter_add_card_sdiff S b
        omega
      · ext x; by_cases hxb : x ∈ b <;> simp
    · rintro ⟨i, hi, hS⟩
      rcases Finset.mem_image.mp hS with ⟨p, hp, rfl⟩
      obtain ⟨_, hinter, _, hcard⟩ := hfib_mem hi hp
      have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
      have hi' := Finset.mem_Ico.mp hi
      rw [hinter, hc1]
      exact ⟨hcard, by omega, by omega⟩
  have hdisj_bi : ((Finset.Ico 1 g : Finset ℕ) : Set ℕ).PairwiseDisjoint fib := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro S hS₁ hS₂
    rcases Finset.mem_image.mp hS₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨p₂, hp₂, heq⟩
    have hc1 : #((p₁.1 ∪ p₁.2) ∩ b) = t + i₁ := by
      rw [(hfib_mem hi₁ hp₁).2.1, (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).1).2]
    have hc2 : #((p₂.1 ∪ p₂.2) ∩ b) = t + i₂ := by
      rw [(hfib_mem hi₂ hp₂).2.1, (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).1).2]
    rw [heq] at hc2
    omega
  rw [heq_set, Finset.card_biUnion hdisj_bi]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hinj : Set.InjOn (fun p : Finset X × Finset X ↦ p.1 ∪ p.2) (prodSet i : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp at heq
    obtain ⟨_, hi1, hs1, _⟩ := hfib_mem hi (Finset.mem_coe.mp hp₁)
    obtain ⟨_, hi2, hs2, _⟩ := hfib_mem hi (Finset.mem_coe.mp hp₂)
    exact Prod.ext (by rw [← hi1, ← hi2, heq]) (by rw [← hs1, ← hs2, heq])
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_powersetCard,
    Finset.card_powersetCard, hb, Finset.card_sdiff_of_subset (Finset.subset_univ b),
    Finset.card_univ, hΓ, hb]

/-- Every `(t + g)`-subset `S` satisfying `t + 1 ≤ #(S ∩ B) < t + g` for some `B ∈ B_set` is not
contained in any block `B' ∈ B_set` whenever either `L < t + g` or distinct blocks intersect in at
most `t` points. -/
theorem not_subset_block_of_inter_bounds_general {X : Type*} [DecidableEq X]
    {t L g : ℕ} {B_set : Finset (Finset X)} (hcard_blk : ∀ B' ∈ B_set, #B' = L)
    (hinter_le : L < t + g ∨ ∀ B₁ ∈ B_set, ∀ B₂ ∈ B_set, B₁ ≠ B₂ → #(B₁ ∩ B₂) ≤ t)
    {B S : Finset X} (hB_mem : B ∈ B_set) (hS : #S = t + g)
    (hlo : t + 1 ≤ #(S ∩ B)) (hhi : #(S ∩ B) < t + g) :
    ∀ B' ∈ B_set, ¬ S ⊆ B' := by
  intro B' hB' hsub
  rcases hinter_le with hLlt | hpair
  · have hle : t + g ≤ L := hS ▸ hcard_blk B' hB' ▸ Finset.card_le_card hsub
    omega
  · by_cases hEq : B' = B
    · subst hEq
      rw [Finset.inter_eq_left.mpr hsub, hS] at hhi
      exact Nat.lt_irrefl _ hhi
    · have hsub_inter : S ∩ B ⊆ B' ∩ B := Finset.inter_subset_inter_right hsub
      have hle : #(S ∩ B) ≤ t := (Finset.card_le_card hsub_inter).trans (hpair B' hB' B hB_mem hEq)
      omega

/-- In a `t-(Γ, L, 1)`-design, every `(t + g)`-subset `S` with `t + 1 ≤ #(S ∩ B) < t + g` for some
`B ∈ B_set` is not contained in any block `B' ∈ B_set`. -/
theorem not_subset_block_of_inter_bounds {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L g : ℕ} {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1)
    {B S : Finset X} (hB_mem : B ∈ B_set) (hS : #S = t + g)
    (hlo : t + 1 ≤ #(S ∩ B)) (hhi : #(S ∩ B) < t + g) :
    ∀ B' ∈ B_set, ¬ S ⊆ B' := by
  refine not_subset_block_of_inter_bounds_general (fun B' hB' ↦ hB.card_block hB') (Or.inr ?_)
    hB_mem hS hlo hhi
  intro B₁ hB₁ B₂ hB₂ hne
  by_contra hgt
  obtain ⟨T₀, hT₀, hT₀card⟩ := Finset.exists_subset_card_eq (s := B₁ ∩ B₂) (by omega : t ≤ _)
  exact hne (unique_block_of_subset_one hB hT₀card hB₁ hB₂
    (hT₀.trans Finset.inter_subset_left) (hT₀.trans Finset.inter_subset_right))

/-- Normalized transmission load formula for a `t-(Γ, L, 1)`-design multiaccess coded caching
scheme with `K` users and node-replication parameter `g`. -/
noncomputable def tDesignLoad (Γ L t K g : ℕ) : ℝ :=
  ((Γ.choose (t + g) : ℝ) - (K : ℝ) * (L.choose (t + g) : ℝ) -
    ∑ i ∈ Finset.Ico 1 g, (L.choose (t + i) : ℝ) * ((Γ - L).choose (g - i) : ℝ)) /
    ((Γ.choose g : ℝ) * (L.choose t : ℝ))

/-- Definitional unfolding of `tDesignLoad`. -/
theorem tDesignLoad_def (Γ L t K g : ℕ) :
    tDesignLoad Γ L t K g =
      ((Γ.choose (t + g) : ℝ) - (K : ℝ) * (L.choose (t + g) : ℝ) -
        ∑ i ∈ Finset.Ico 1 g, (L.choose (t + i) : ℝ) * ((Γ - L).choose (g - i) : ℝ)) /
        ((Γ.choose g : ℝ) * (L.choose t : ℝ)) := by
  rfl

/-- At `g = 0`, whenever `K * L.choose t = Γ.choose t`, `tDesignLoad Γ L t K 0` evaluates to `0`.
-/
theorem tDesignLoad_zero_eq_zero {Γ L t K : ℕ} (hK : K * L.choose t = Γ.choose t) :
    tDesignLoad Γ L t K 0 = 0 := by
  have hKR : (K : ℝ) * (L.choose t : ℝ) = (Γ.choose t : ℝ) := by exact_mod_cast hK
  rw [tDesignLoad_def, Nat.add_zero, Finset.Ico_eq_empty_of_le (Nat.zero_le 1),
    Finset.sum_empty, hKR, sub_self, sub_zero, zero_div]

/-- For every `t-(Γ, L, 1)`-design `B_set`, `tDesignLoad Γ L t #B_set 0 = 0`. -/
theorem tDesignLoad_zero_of_isTDesign {X : Type*} [Fintype X] {t Γ L : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1) :
    tDesignLoad Γ L t #B_set 0 = 0 :=
  tDesignLoad_zero_eq_zero (by simpa using hB.card_mul_choose_eq)

end Papers.arxiv_2310_20239
