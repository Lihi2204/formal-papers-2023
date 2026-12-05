module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamari Nakic, "The first example of a
   simple $2-(81,6,2)$ design", arXiv:2307.08784v1, https://arxiv.org/abs/2307.08784v1, DOI:
   https://doi.org/10.1016/j.exco.2021.100005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.ParallelLineDesign

/-!
# Introduction: BIBD Divisibility, Isomorphism, Affine Designs, and `q = 2` Obstructions

Formalization of Section 1 (together with the parameter specialization in Section 2) of Anamari
Nakic, *The first example of a simple $2-(81,6,2)$ design* (`arXiv:2307.08784v1`), establishing:

1. Point-degree and block-count formulas and divisibility conditions for indexed `2-(v, k, l)`
   designs, specialized to `2-(81, 6, 2)` (`r = 32`, `b = 432 = 27 * 16`).
2. Invariance of the BIBD property, simplicity, additivity, and strict additivity under incidence
   isomorphism `BlockIncidence.Iso`, and non-isomorphism between simple and non-simple designs.
3. Point-line designs of `AG(n, q)` for `q > 2` as strictly additive `(q^n, q, 1)`-BIBDs, strict
   additivity of arbitrary families of unions of pairwise disjoint lines in `AG(n, q)` for `q > 2`,
   and the `AG(2, q)` parallel line-pair union `(q^2, 2q, 2q - 1)`-BIBD with intersection sizes in
   `{0, 4, q}`.
4. Sharpness counterexamples at `q = 2` demonstrating that `q > 2` is necessary in all three
   Section 1 affine-geometry claims.

## Main declarations

- `Papers.arxiv_2307_08784.bibd_point_degree_and_block_count`,
  `Papers.arxiv_2307_08784.bibd_81_6_2_params`: BIBD replication number, total block count,
  divisibility conditions, and `(81, 6, 2)` specialization.
- `Papers.arxiv_2307_08784.iso_preserves_bibd_simplicity_additivity`,
  `Papers.arxiv_2307_08784.not_iso_of_isSimple_of_not_isSimple`: isomorphism invariance of BIBD
  parameters, simplicity, additivity, and strict additivity, and separation of simple from
  non-simple designs.
- `Papers.arxiv_2307_08784.ag_pointLine_isBIBD_and_strictlyAdditive`,
  `Papers.arxiv_2307_08784.ag_disjointLineUnions_strictlyAdditive`,
  `Papers.arxiv_2307_08784.ag_disjointLineUnions_strictlyAdditive_indexed`,
  `Papers.arxiv_2307_08784.ag2_parallelLinePairUnions_isBIBD_and_inter`: affine point-line designs,
  disjoint-line union strict additivity, and `AG(2, q)` parallel line-pair designs for `q > 2`.
- `Papers.arxiv_2307_08784.ag_two_two_pointLine_not_additive`,
  `Papers.arxiv_2307_08784.ag_three_two_disjointLineUnions_not_additive`,
  `Papers.arxiv_2307_08784.ag_two_two_parallelLinePairUnions_collapse`: `q = 2` sharpness
  counterexamples for `AG(2, 2)` point-line, `AG(3, 2)` disjoint-line unions, and `AG(2, 2)`
  parallel line-pair unions.

## Source correspondence

- `main.tex`:
  - Section 1 (lines 149–156) and Section 2 (line 200):
    `Papers.arxiv_2307_08784.bibd_point_degree_and_block_count`,
    `Papers.arxiv_2307_08784.bibd_81_6_2_params`.
  - Section 1 (lines 157–162) and Section 2 (lines 190–194):
    `Papers.arxiv_2307_08784.iso_preserves_bibd_simplicity_additivity`,
    `Papers.arxiv_2307_08784.not_iso_of_isSimple_of_not_isSimple`.
  - Section 1 (lines 171–179): `Papers.arxiv_2307_08784.ag_pointLine_isBIBD_and_strictlyAdditive`,
    `Papers.arxiv_2307_08784.ag_disjointLineUnions_strictlyAdditive`,
    `Papers.arxiv_2307_08784.ag_disjointLineUnions_strictlyAdditive_indexed`,
    `Papers.arxiv_2307_08784.ag2_parallelLinePairUnions_isBIBD_and_inter`.
  - Section 1 (lines 171–178, `q = 2` boundary behavior):
    `Papers.arxiv_2307_08784.ag_two_two_pointLine_not_additive`,
    `Papers.arxiv_2307_08784.ag_three_two_disjointLineUnions_not_additive`,
    `Papers.arxiv_2307_08784.ag_two_two_parallelLinePairUnions_collapse`.
-/

@[expose] public section

namespace Papers.arxiv_2307_08784

section IndexedDesignBasics

open BlockIncidence

section DivisibilityAndParameters

/-- In any indexed `(v, k, l)`-BIBD with `2 ≤ k` and `1 ≤ v`, every point lies in
`(v - 1) * l / (k - 1)` blocks, `(k - 1) ∣ (v - 1) * l`, the total block count is
`l * v * (v - 1) / (k * (k - 1))`, and `k * (k - 1) ∣ v * (v - 1) * l`. -/
theorem bibd_point_degree_and_block_count {P B : Type*} [Fintype P] [Fintype B]
    {blocks : B → Finset P} {v k l : ℕ} (hB : IsBIBD blocks v k l) (hk : 2 ≤ k) (hv : 1 ≤ v) :
    (∀ x : P, (pointPencil blocks x).card = (v - 1) * l / (k - 1)) ∧
      (k - 1) ∣ (v - 1) * l ∧
      Fintype.card B = l * v * (v - 1) / (k * (k - 1)) ∧
      k * (k - 1) ∣ v * (v - 1) * l :=
  ⟨hB.card_pointPencil_eq hk, hB.sub_one_dvd_mul hv,
    hB.card_blocks_eq hk, hB.mul_sub_one_dvd hk⟩

/-- Every indexed `(81, 6, 2)`-BIBD has constant point degree `32` and `432 = 27 * 16` blocks. -/
theorem bibd_81_6_2_params {P B : Type*} [Fintype P] [Fintype B] {blocks : B → Finset P}
    (hB : IsBIBD blocks 81 6 2) :
    (∀ x : P, (pointPencil blocks x).card = 32) ∧
      Fintype.card B = 432 ∧ Fintype.card B = 27 * 16 := by
  have h := bibd_point_degree_and_block_count hB (by decide) (by decide)
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · simpa using h.1 x
  · simpa using h.2.2.1
  · simpa using h.2.2.1

end DivisibilityAndParameters

section IsomorphismInvariance

/-- An incidence isomorphism `e : Iso blocks₁ blocks₂` preserves and reflects the `(v, k, l)`-BIBD
property, simplicity, additivity, and strict additivity. -/
theorem iso_preserves_bibd_simplicity_additivity {P₁ B₁ P₂ B₂ : Type*}
    [Fintype P₁] [Fintype B₁] [Fintype P₂] [Fintype B₂]
    {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂) :
    (∀ v k l : ℕ, IsBIBD blocks₁ v k l ↔ IsBIBD blocks₂ v k l) ∧
      (IsSimple blocks₁ ↔ IsSimple blocks₂) ∧
      (IsAdditiveDesign blocks₁ ↔ IsAdditiveDesign blocks₂) ∧
      (IsStrictlyAdditiveDesign blocks₁ ↔ IsStrictlyAdditiveDesign blocks₂) :=
  ⟨fun _ _ _ ↦ e.isBIBD_iff, e.isSimple_iff, e.isAdditiveDesign_iff,
    e.isStrictlyAdditiveDesign_iff⟩

/-- A simple block design and a non-simple block design cannot be isomorphic. -/
theorem not_iso_of_isSimple_of_not_isSimple {P₁ B₁ P₂ B₂ : Type*}
    {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂}
    (h₁ : IsSimple blocks₁) (h₂ : ¬ IsSimple blocks₂) :
    IsEmpty (Iso blocks₁ blocks₂) :=
  Iso.isEmpty_of_isSimple_of_not_isSimple h₁ h₂

end IsomorphismInvariance

section AffineDisjointLineUnions

/-- For any finite field `F` with `2 < Fintype.card F` and finite `F`-vector space `V`, any
indexed block family `blocks : B → Finset V` whose blocks are unions of pairwise disjoint lines in
`Finset.affineLines F V` has zero-sum blocks and is strictly additive. -/
theorem ag_disjointLineUnions_strictlyAdditive_indexed {F V B : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    (hF : 2 < Fintype.card F) {blocks : B → Finset V}
    (hB : ∀ b : B, ∃ M ⊆ Finset.affineLines F V,
      (M : Set (Finset V)).PairwiseDisjoint id ∧ M.biUnion id = blocks b) :
    IsZeroSumBlocks blocks ∧ IsStrictlyAdditiveDesign blocks :=
  ⟨isZeroSumBlocks_of_forall_eq_biUnion_affineLines hF hB,
    isStrictlyAdditiveDesign_of_forall_eq_biUnion_affineLines hF hB⟩

end AffineDisjointLineUnions

end IndexedDesignBasics

section AffineGeometry

open Finset

section AffineGeometryDesigns

/-- For any finite field `F` with `2 < Fintype.card F` and finite `F`-vector space `V` with
`1 ≤ Module.finrank F V`, the point-line family `Finset.affineLines F V` is a zero-sum, strictly
additive `(Fintype.card V, Fintype.card F, 1)`-BIBD. -/
theorem ag_pointLine_isBIBD_and_strictlyAdditive {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    (hdim : 1 ≤ Module.finrank F V) (hF : 2 < Fintype.card F) :
    (affineLines F V).IsBIBD (Fintype.card V) (Fintype.card F) 1 ∧
      (affineLines F V).IsZeroSumBlocks ∧
      (affineLines F V).IsStrictlyAdditiveDesign :=
  ⟨isBIBD_affineLines hdim, isZeroSumBlocks_affineLines hF,
    isStrictlyAdditiveDesign_affineLines hF⟩

/-- For any finite field `F` with `2 < Fintype.card F` and finite `F`-vector space `V`, any
`Finset` block family `B` whose blocks are unions of pairwise disjoint lines in
`Finset.affineLines F V` has zero-sum blocks and is strictly additive. -/
theorem ag_disjointLineUnions_strictlyAdditive {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    (hF : 2 < Fintype.card F) {B : Finset (Finset V)}
    (hB : ∀ β ∈ B, ∃ M ⊆ affineLines F V,
      (M : Set (Finset V)).PairwiseDisjoint id ∧ M.biUnion id = β) :
    B.IsZeroSumBlocks ∧ B.IsStrictlyAdditiveDesign :=
  ⟨isZeroSumBlocks_of_forall_eq_biUnion_affineLines hF hB,
    isStrictlyAdditiveDesign_of_forall_eq_biUnion_affineLines hF hB⟩

/-- When `Module.finrank F V = 2` and `2 < Fintype.card F`, `Finset.parallelLinePairUnions F V`
is a zero-sum, strictly additive `(Fintype.card V, 2 * Fintype.card F, 2 * Fintype.card F - 1)`-BIBD
whose canonical indexing (as well as `BlockIncidence.parallelLinePairs F V`) is simple, and any two
distinct blocks intersect in `0`, `4`, or `Fintype.card F` points. -/
theorem ag2_parallelLinePairUnions_isBIBD_and_inter {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    (hdim : Module.finrank F V = 2) (hF : 2 < Fintype.card F) :
    (parallelLinePairUnions F V).IsBIBD (Fintype.card V) (2 * Fintype.card F)
        (2 * Fintype.card F - 1) ∧
      (parallelLinePairUnions F V).IsZeroSumBlocks ∧
      (parallelLinePairUnions F V).IsStrictlyAdditiveDesign ∧
      BlockIncidence.IsSimple (fun b : parallelLinePairUnions F V ↦ b.1) ∧
      BlockIncidence.IsSimple (BlockIncidence.parallelLinePairs F V) ∧
      ∀ {β₁ β₂ : Finset V}, β₁ ∈ parallelLinePairUnions F V →
        β₂ ∈ parallelLinePairUnions F V → β₁ ≠ β₂ →
        #(β₁ ∩ β₂) = 0 ∨ #(β₁ ∩ β₂) = 4 ∨ #(β₁ ∩ β₂) = Fintype.card F :=
  ⟨isBIBD_parallelLinePairUnions hdim hF, isZeroSumBlocks_parallelLinePairUnions,
    isStrictlyAdditiveDesign_parallelLinePairUnions, isSimple_coeVal _,
    BlockIncidence.isSimple_parallelLinePairs hdim hF,
    fun hβ₁ hβ₂ hne ↦ card_inter_parallelLinePairUnions_eq hdim hβ₁ hβ₂ hne⟩

end AffineGeometryDesigns

section SharpnessCounterexamples

/-- In `AG(2, 2)` (`Fin 2 → ZMod 2`), `Finset.affineLines (ZMod 2) (Fin 2 → ZMod 2)` is a
`(4, 2, 1)`-BIBD that is neither additive nor strictly additive. -/
theorem ag_two_two_pointLine_not_additive :
    (affineLines (ZMod 2) (Fin 2 → ZMod 2)).IsBIBD 4 2 1 ∧
      ¬ (affineLines (ZMod 2) (Fin 2 → ZMod 2)).IsAdditiveDesign ∧
      ¬ (affineLines (ZMod 2) (Fin 2 → ZMod 2)).IsStrictlyAdditiveDesign := by
  have hdim : Module.finrank (ZMod 2) (Fin 2 → ZMod 2) = 2 := Module.finrank_fin_fun (ZMod 2)
  have hV4 : Fintype.card (Fin 2 → ZMod 2) = 4 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
  have hF2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  refine ⟨?_, not_isAdditiveDesign_affineLines_of_card_eq_two hF2 (by omega),
    not_isStrictlyAdditiveDesign_affineLines_of_card_eq_two hF2 (by omega)⟩
  simpa [hV4, hF2] using isBIBD_affineLines (F := ZMod 2) (V := Fin 2 → ZMod 2) (by omega)

private lemma affineLineFinset_zmod2_pair (a b : Fin 3 → ZMod 2) :
    affineLineFinset (ZMod 2) a (b - a) = {a, b} := by
  ext z
  rw [mem_affineLineFinset_iff, mem_insert, mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, rfl⟩
    have ht : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
    rcases ht t with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- In `AG(3, 2)` (`Fin 3 → ZMod 2`), two disjoint skew lines have nonzero sum, and every
`4`-element subset is a union of two disjoint affine lines in
`Finset.affineLines (ZMod 2) (Fin 3 → ZMod 2)`. Hence the `(8, 4, 15)`-BIBD of all `4`-subsets is
a union-of-two-disjoint-lines design that is neither additive nor strictly additive. -/
theorem ag_three_two_disjointLineUnions_not_additive :
    (∃ L₁ L₂ : Finset (Fin 3 → ZMod 2),
      L₁ ∈ affineLines (ZMod 2) (Fin 3 → ZMod 2) ∧
      L₂ ∈ affineLines (ZMod 2) (Fin 3 → ZMod 2) ∧
      Disjoint L₁ L₂ ∧ (∑ x ∈ L₁ ∪ L₂, x) ≠ 0) ∧
    (∀ β ∈ (univ : Finset (Fin 3 → ZMod 2)).powersetCard 4,
      ∃ M ⊆ affineLines (ZMod 2) (Fin 3 → ZMod 2),
        M.card = 2 ∧ (M : Set (Finset (Fin 3 → ZMod 2))).PairwiseDisjoint id ∧
          M.biUnion id = β) ∧
    ((univ : Finset (Fin 3 → ZMod 2)).powersetCard 4).IsBIBD 8 4 15 ∧
    ¬ ((univ : Finset (Fin 3 → ZMod 2)).powersetCard 4).IsAdditiveDesign ∧
    ¬ ((univ : Finset (Fin 3 → ZMod 2)).powersetCard 4).IsStrictlyAdditiveDesign := by
  have hcover :
      ∀ β ∈ (univ : Finset (Fin 3 → ZMod 2)).powersetCard 4,
        ∃ M ⊆ affineLines (ZMod 2) (Fin 3 → ZMod 2),
          M.card = 2 ∧ (M : Set (Finset (Fin 3 → ZMod 2))).PairwiseDisjoint id ∧
            M.biUnion id = β := by
    intro β hβ
    have hcard : #β = 4 := (mem_powersetCard.mp hβ).2
    obtain ⟨x₁, s₁, hx₁, rfl, hs₁⟩ := card_eq_succ.mp hcard
    obtain ⟨x₂, s₂, hx₂, rfl, hs₂⟩ := card_eq_succ.mp hs₁
    obtain ⟨x₃, x₄, h₃₄, rfl⟩ := card_eq_two.mp hs₂
    simp only [mem_insert, mem_singleton, not_or] at hx₁ hx₂
    let L₁ := affineLineFinset (ZMod 2) x₁ (x₂ - x₁)
    let L₂ := affineLineFinset (ZMod 2) x₃ (x₄ - x₃)
    have hL₁_eq : L₁ = {x₁, x₂} := affineLineFinset_zmod2_pair x₁ x₂
    have hL₂_eq : L₂ = {x₃, x₄} := affineLineFinset_zmod2_pair x₃ x₄
    have hL₁_mem : L₁ ∈ affineLines (ZMod 2) (Fin 3 → ZMod 2) :=
      mem_affineLines_iff.mpr ⟨x₁, x₂ - x₁, sub_ne_zero.mpr (Ne.symm hx₁.1), rfl⟩
    have hL₂_mem : L₂ ∈ affineLines (ZMod 2) (Fin 3 → ZMod 2) :=
      mem_affineLines_iff.mpr ⟨x₃, x₄ - x₃, sub_ne_zero.mpr h₃₄.symm, rfl⟩
    have hdisj : Disjoint L₁ L₂ := by
      rw [hL₁_eq, hL₂_eq, disjoint_left]
      intro z hz₁ hz₂
      simp only [mem_insert, mem_singleton] at hz₁ hz₂
      rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl
      · exact hx₁.2.1 rfl
      · exact hx₁.2.2 rfl
      · exact hx₂.1 rfl
      · exact hx₂.2 rfl
    have hneL : L₁ ≠ L₂ := fun heq ↦
      disjoint_left.mp hdisj (hL₁_eq ▸ mem_insert_self x₁ {x₂})
        (heq ▸ hL₁_eq ▸ mem_insert_self x₁ {x₂})
    refine ⟨{L₁, L₂}, insert_subset_iff.mpr ⟨hL₁_mem, singleton_subset_iff.mpr hL₂_mem⟩,
      card_pair hneL, ?_, ?_⟩
    · intro u hu v hv huv
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl huv
    · simp only [biUnion_insert, singleton_biUnion, id_eq, hL₁_eq, hL₂_eq, insert_union,
        singleton_union]
  have hV8 : Fintype.card (Fin 3 → ZMod 2) = 8 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  have hbibd : ((univ : Finset (Fin 3 → ZMod 2)).powersetCard 4).IsBIBD 8 4 15 := by
    have h := isBIBD_powersetCard_univ (V := Fin 3 → ZMod 2) (k := 4)
      (by decide) (by rw [hV8]; decide)
    have hcho : (8 - 2).choose (4 - 2) = 15 := by decide
    rw [hV8, hcho] at h
    exact h
  let S : Finset (Fin 3 → ZMod 2) := {![0, 0, 0], ![1, 0, 0], ![0, 1, 0]}
  let a : Fin 3 → ZMod 2 := ![0, 0, 1]
  let b : Fin 3 → ZMod 2 := ![1, 1, 0]
  let B4 := (univ : Finset (Fin 3 → ZMod 2)).powersetCard 4
  have hb₁ : insert a S ∈ B4 := mem_powersetCard.mpr ⟨subset_univ _, by decide⟩
  have hb₂ : insert b S ∈ B4 := mem_powersetCard.mpr ⟨subset_univ _, by decide⟩
  have hnotAdd : ¬ B4.IsAdditiveDesign :=
    BlockIncidence.not_isAdditiveDesign_of_insert_eq
      (blocks := fun β : B4 ↦ β.1) (S := S) (a := a) (b := b)
      (b₁ := ⟨insert a S, hb₁⟩) (b₂ := ⟨insert b S, hb₂⟩)
      (by decide) (by decide) (by decide) rfl rfl
  have hnotStrict : ¬ B4.IsStrictlyAdditiveDesign :=
    fun h ↦ hnotAdd h.isAdditiveDesign
  have hskew : ∃ L₁ L₂ : Finset (Fin 3 → ZMod 2),
      L₁ ∈ affineLines (ZMod 2) (Fin 3 → ZMod 2) ∧
      L₂ ∈ affineLines (ZMod 2) (Fin 3 → ZMod 2) ∧
      Disjoint L₁ L₂ ∧ (∑ x ∈ L₁ ∪ L₂, x) ≠ 0 := by
    let L₁ := affineLineFinset (ZMod 2) (![0, 0, 0] : Fin 3 → ZMod 2) ![1, 0, 0]
    let L₂ := affineLineFinset (ZMod 2) (![0, 1, 0] : Fin 3 → ZMod 2) ![0, 0, 1]
    exact ⟨L₁, L₂, mem_affineLines_iff.mpr ⟨_, _, by decide, rfl⟩,
      mem_affineLines_iff.mpr ⟨_, _, by decide, rfl⟩, by decide, by decide⟩
  exact ⟨hskew, hcover, hbibd, hnotAdd, hnotStrict⟩

/-- In `AG(2, 2)` (`Fin 2 → ZMod 2`), `Finset.parallelLinePairUnions (ZMod 2) (Fin 2 → ZMod 2)`
collapses to a single block of cardinality `4`, forming a `(4, 4, 1)`-BIBD rather than a
`(4, 4, 3)`-BIBD, whereas `BlockIncidence.parallelLinePairs (ZMod 2) (Fin 2 → ZMod 2)` is a
non-simple strictly additive `(4, 4, 3)`-BIBD. -/
theorem ag_two_two_parallelLinePairUnions_collapse :
    #(parallelLinePairUnions (ZMod 2) (Fin 2 → ZMod 2)) = 1 ∧
      (parallelLinePairUnions (ZMod 2) (Fin 2 → ZMod 2)).IsBIBD 4 4 1 ∧
      ¬ (parallelLinePairUnions (ZMod 2) (Fin 2 → ZMod 2)).IsBIBD 4 4 3 ∧
      BlockIncidence.IsBIBD
        (BlockIncidence.parallelLinePairs (ZMod 2) (Fin 2 → ZMod 2)) 4 4 3 ∧
      ¬ BlockIncidence.IsSimple
        (BlockIncidence.parallelLinePairs (ZMod 2) (Fin 2 → ZMod 2)) ∧
      BlockIncidence.IsStrictlyAdditiveDesign
        (BlockIncidence.parallelLinePairs (ZMod 2) (Fin 2 → ZMod 2)) := by
  have hdim : Module.finrank (ZMod 2) (Fin 2 → ZMod 2) = 2 := Module.finrank_fin_fun (ZMod 2)
  have hV4 : Fintype.card (Fin 2 → ZMod 2) = 4 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
  have hF2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hprops := parallelLinePairUnions_props_of_card_eq_two (F := ZMod 2) (V := Fin 2 → ZMod 2)
    hdim hF2
  refine ⟨hprops.1, hprops.2.1, hprops.2.2, ?_,
    BlockIncidence.not_isSimple_parallelLinePairs_of_card_eq_two hdim hF2,
    BlockIncidence.isStrictlyAdditiveDesign_parallelLinePairs⟩
  simpa [hV4, hF2] using BlockIncidence.isBIBD_parallelLinePairs (F := ZMod 2)
    (V := Fin 2 → ZMod 2) hdim

end SharpnessCounterexamples

end AffineGeometry

end Papers.arxiv_2307_08784
