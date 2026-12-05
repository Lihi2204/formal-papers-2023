module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Robin Simoens, Sjanne
   Zeijlemaker, "On the diameter and zero forcing number of some graph classes in the Johnson,
   Grassmann and Hamming association scheme", arXiv:2302.07757,
   https://arxiv.org/abs/2302.07757. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07757.Defs
public import Papers.arxiv_2302_07757.KneserWhiteSets

import Papers.arxiv_2302_07757.Preliminaries

/-!
# Coordinate Subspaces, White Sets, and Zero Forcing for Generalized Grassmann Graphs

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
coordinate-subspace infrastructure, white/black vertex partition, zero forcing proof, and
coordinate-subspace connectivity in `G[B]` for Subsection 4.2 of
`arXiv:2302.07757`, reusing `KneserWhiteSets.lean` and `Preliminaries.lean`.

## Main declarations

- `Papers.arxiv_2302_07757.coordVec`, `coordSubspace`, `coordSubspaceEmb` and their dimension,
  inclusion, intersection, and union APIs.
- `Papers.arxiv_2302_07757.whiteOneSet`, `whiteTwoSet`, `blackSet`, `blackSet_ncard`,
  `blackSet_nonempty`.
- `Papers.arxiv_2302_07757.blackSet_isZeroForcingSet`.
- `Papers.arxiv_2302_07757.reachable_induce_coordSubspace`.

## Source correspondence

- `main.tex`, Subsection 4.2 (, lines
  612–619), adapting Subsection 4.1 (, lines 542–559).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_07757

open SimpleGraph

/-! ### 1. Coordinate Subspaces -/

section CoordinateSubspaces

/-- The `i`-th standard coordinate vector `Pi.single i 1` in `Fin n → F`. -/
noncomputable def coordVec (F : Type*) [Field F] (n : ℕ) (i : Fin n) : Fin n → F :=
  Pi.single i 1

/-- Definitional unfolding of `coordVec`. -/
lemma coordVec_def (F : Type*) [Field F] (n : ℕ) (i : Fin n) :
    coordVec F n i = Pi.single i 1 := by rfl

/-- The coordinate subspace of `Fin n → F` spanned by `{coordVec F n i | i ∈ A}`. -/
noncomputable def coordSubspace (F : Type*) [Field F] {n : ℕ} (A : Finset (Fin n)) :
    Submodule F (Fin n → F) :=
  Submodule.span F ((coordVec F n) '' (A : Set (Fin n)))

/-- Definitional unfolding of `coordSubspace`. -/
lemma coordSubspace_def (F : Type*) [Field F] {n : ℕ} (A : Finset (Fin n)) :
    coordSubspace F A = Submodule.span F ((coordVec F n) '' (A : Set (Fin n))) := by rfl

/-- Membership characterization for `coordSubspace F A`. -/
lemma mem_coordSubspace_iff {F : Type*} [Field F] {n : ℕ} (A : Finset (Fin n))
    (x : Fin n → F) :
    x ∈ coordSubspace F A ↔ ∀ i : Fin n, i ∉ A → x i = 0 := by
  classical
  rw [coordSubspace_def]
  constructor
  · intro hx
    refine Submodule.span_induction ?_ (fun _ _ ↦ rfl) (fun _ _ _ _ hu hv i hi ↦ ?_)
      (fun c _ _ hu i hi ↦ ?_) hx
    · rintro _ ⟨j, hjA, rfl⟩ i hiA
      simp [coordVec_def, show i ≠ j from fun h ↦ hiA (h ▸ hjA)]
    · simp [hu i hi, hv i hi]
    · simp [hu i hi]
  · intro hx
    have hsum : x = ∑ i ∈ A, x i • coordVec F n i := by
      ext j; rw [Finset.sum_apply]
      by_cases hj : j ∈ A
      · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [coordVec_def, hij.symm])
          (fun h ↦ absurd hj h)]; simp [coordVec_def]
      · rw [hx j hj]
        exact (Finset.sum_eq_zero fun i hiA ↦ by
          simp [coordVec_def, show j ≠ i from fun h ↦ hj (h ▸ hiA)]).symm
    rw [hsum]
    exact Submodule.sum_mem _ fun i hiA ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hiA, rfl⟩)

/-- A standard coordinate vector `coordVec F n i` lies in `coordSubspace F A` iff `i ∈ A`. -/
lemma coordVec_mem_coordSubspace_iff {F : Type*} [Field F] {n : ℕ}
    (A : Finset (Fin n)) (i : Fin n) :
    coordVec F n i ∈ coordSubspace F A ↔ i ∈ A := by
  rw [mem_coordSubspace_iff]
  refine ⟨fun h ↦ by_contra fun hiA ↦ by simpa [coordVec_def] using h i hiA,
    fun hiA j hjA ↦ by simp [coordVec_def, show j ≠ i from fun h ↦ hjA (h ▸ hiA)]⟩

/-- `coordSubspace F` is injective on `Finset (Fin n)`. -/
lemma coordSubspace_inj {F : Type*} [Field F] {n : ℕ} :
    Function.Injective (coordSubspace F (n := n)) := fun A B hAB ↦ Finset.ext fun i ↦ by
  rw [← coordVec_mem_coordSubspace_iff (F := F) A i, hAB,
    coordVec_mem_coordSubspace_iff (F := F) B i]

/-- Intersection of coordinate subspaces corresponds to intersection of index sets. -/
lemma coordSubspace_inf {F : Type*} [Field F] {n : ℕ} (A B : Finset (Fin n)) :
    coordSubspace F A ⊓ coordSubspace F B = coordSubspace F (A ∩ B) := by
  ext x; simp only [Submodule.mem_inf, mem_coordSubspace_iff, Finset.mem_inter, not_and]
  exact ⟨fun ⟨hA, hB⟩ i hi ↦ by by_cases hiA : i ∈ A; exacts [hB i (hi hiA), hA i hiA],
    fun h ↦ ⟨fun i hiA ↦ h i fun hi ↦ absurd hi hiA, fun i hiB ↦ h i fun _ ↦ hiB⟩⟩

/-- Supremum of coordinate subspaces corresponds to union of index sets. -/
lemma coordSubspace_union {F : Type*} [Field F] {n : ℕ} (A B : Finset (Fin n)) :
    coordSubspace F A ⊔ coordSubspace F B = coordSubspace F (A ∪ B) := by
  rw [coordSubspace_def, coordSubspace_def, coordSubspace_def]
  refine le_antisymm (sup_le
    (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left)))
    (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_right))))
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, hi, rfl⟩
  exact (Finset.mem_union.mp hi).elim
    (fun hiA ↦ Submodule.mem_sup_left (Submodule.subset_span ⟨i, hiA, rfl⟩))
    fun hiB ↦ Submodule.mem_sup_right (Submodule.subset_span ⟨i, hiB, rfl⟩)

/-- The coordinate subspace of `{i}` is `F ∙ coordVec F n i`. -/
lemma coordSubspace_singleton {F : Type*} [Field F] {n : ℕ} (i : Fin n) :
    coordSubspace F {i} = F ∙ coordVec F n i := by
  simp [coordSubspace_def, Finset.coe_singleton, Set.image_singleton]

/-- Inclusion of coordinate subspaces corresponds to subset inclusion of index sets. -/
lemma coordSubspace_le_coordSubspace_iff {F : Type*} [Field F] {n : ℕ}
    {A B : Finset (Fin n)} : coordSubspace F A ≤ coordSubspace F B ↔ A ⊆ B :=
  ⟨fun h i hiA ↦ (coordVec_mem_coordSubspace_iff (F := F) B i).mp
    (h ((coordVec_mem_coordSubspace_iff (F := F) A i).mpr hiA)), fun h ↦ by
    rw [coordSubspace_def, coordSubspace_def]
    exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h))⟩

/-- Dimension of `coordSubspace F A` equals `A.card`. -/
lemma finrank_coordSubspace {F : Type*} [Field F] {n : ℕ} (A : Finset (Fin n)) :
    Module.finrank F (coordSubspace F A) = A.card := by
  have hli : LinearIndependent F (fun a : A ↦ coordVec F n a.1) := by
    simpa [coordVec_def, Function.comp_def] using
      (Pi.basisFun F (Fin n)).linearIndependent.comp Subtype.val Subtype.val_injective
  have hsp : coordSubspace F A = Submodule.span F (Set.range fun a : A ↦ coordVec F n a.1) := by
    rw [coordSubspace_def]; congr 1; ext x; simp
  rw [hsp, finrank_span_eq_card hli, Fintype.card_coe]

/-- Dimension of the intersection of two coordinate subspaces equals `(A ∩ B).card`. -/
lemma finrank_coordSubspace_inf {F : Type*} [Field F] {n : ℕ} (A B : Finset (Fin n)) :
    Module.finrank F ↥(coordSubspace F A ⊓ coordSubspace F B) = (A ∩ B).card := by
  rw [coordSubspace_inf, finrank_coordSubspace]

/-- Embedding of `k`-element subsets of `Fin n` as `k`-dimensional coordinate subspaces. -/
noncomputable def coordSubspaceEmb (F : Type*) [Field F] (n k : ℕ) :
    {A : Finset (Fin n) // A.card = k} ↪
      {W : Submodule F (Fin n → F) // Module.finrank F W = k} where
  toFun A := ⟨coordSubspace F A.1, (finrank_coordSubspace A.1).trans A.2⟩
  inj' _ _ h := Subtype.ext (coordSubspace_inj (congrArg Subtype.val h))

/-- Definitional unfolding of `coordSubspaceEmb`. -/
lemma coordSubspaceEmb_def (F : Type*) [Field F] (n k : ℕ)
    (A : {A : Finset (Fin n) // A.card = k}) :
    coordSubspaceEmb F n k A =
      ⟨coordSubspace F A.1, (finrank_coordSubspace A.1).trans A.2⟩ := by rfl

/-- Underlying submodule of `coordSubspaceEmb F n k A`. -/
@[simp]
lemma coe_coordSubspaceEmb {F : Type*} [Field F] {n k : ℕ}
    (A : {A : Finset (Fin n) // A.card = k}) :
    (coordSubspaceEmb F n k A).1 = coordSubspace F A.1 := by rfl

private lemma coe_coordSubspaceEmb_mk {F : Type*} [Field F] {n k : ℕ}
    (A : Finset (Fin n)) (hA : A.card = k) :
    (coordSubspaceEmb F n k ⟨A, hA⟩).1 = coordSubspace F A :=
  coe_coordSubspaceEmb ⟨A, hA⟩

end CoordinateSubspaces

/-! ### 2. White Sets and Black Leader Set -/

section WhiteAndBlackSets

/-- First batch of white vertices: coordinate subspaces indexed by `whiteOne n k t`. -/
noncomputable def whiteOneSet (F : Type*) [Field F] (n k t : ℕ) :
    Set {W : Submodule F (Fin n → F) // Module.finrank F W = k} :=
  {v | ∃ A ∈ whiteOne n k t, v.1 = coordSubspace F A}

/-- Definitional unfolding of `whiteOneSet`. -/
lemma whiteOneSet_def (F : Type*) [Field F] (n k t : ℕ) :
    whiteOneSet F n k t = {v | ∃ A ∈ whiteOne n k t, v.1 = coordSubspace F A} := by rfl

/-- Membership characterization for `whiteOneSet`. -/
@[simp]
lemma mem_whiteOneSet_iff {F : Type*} [Field F] {n k t : ℕ}
    {v : {W : Submodule F (Fin n → F) // Module.finrank F W = k}} :
    v ∈ whiteOneSet F n k t ↔ ∃ A ∈ whiteOne n k t, v.1 = coordSubspace F A := by rfl

/-- Second batch of white vertices: coordinate subspaces indexed by `whiteTwo n k t`. -/
noncomputable def whiteTwoSet (F : Type*) [Field F] (n k t : ℕ) :
    Set {W : Submodule F (Fin n → F) // Module.finrank F W = k} :=
  {v | ∃ A ∈ whiteTwo n k t, v.1 = coordSubspace F A}

/-- Definitional unfolding of `whiteTwoSet`. -/
lemma whiteTwoSet_def (F : Type*) [Field F] (n k t : ℕ) :
    whiteTwoSet F n k t = {v | ∃ A ∈ whiteTwo n k t, v.1 = coordSubspace F A} := by rfl

/-- Membership characterization for `whiteTwoSet`. -/
@[simp]
lemma mem_whiteTwoSet_iff {F : Type*} [Field F] {n k t : ℕ}
    {v : {W : Submodule F (Fin n → F) // Module.finrank F W = k}} :
    v ∈ whiteTwoSet F n k t ↔ ∃ A ∈ whiteTwo n k t, v.1 = coordSubspace F A := by rfl

/-- Black leader set `B = (whiteOneSet ∪ whiteTwoSet)ᶜ` in `genGrassmannGraph F n k S`. -/
noncomputable def blackSet (F : Type*) [Field F] (n k t : ℕ) :
    Set {W : Submodule F (Fin n → F) // Module.finrank F W = k} :=
  (whiteOneSet F n k t ∪ whiteTwoSet F n k t)ᶜ

/-- Definitional unfolding of `blackSet`. -/
lemma blackSet_def (F : Type*) [Field F] (n k t : ℕ) :
    blackSet F n k t = (whiteOneSet F n k t ∪ whiteTwoSet F n k t)ᶜ := by rfl

/-- Membership characterization for `blackSet`. -/
@[simp]
lemma mem_blackSet_iff {F : Type*} [Field F] {n k t : ℕ}
    {v : {W : Submodule F (Fin n → F) // Module.finrank F W = k}} :
    v ∈ blackSet F n k t ↔
      (∀ A ∈ whiteOne n k t, ¬ v.1 = coordSubspace F A) ∧
        (∀ A ∈ whiteTwo n k t, ¬ v.1 = coordSubspace F A) := by
  rw [blackSet_def, Set.mem_compl_iff, Set.mem_union, mem_whiteOneSet_iff, mem_whiteTwoSet_iff]
  simp only [not_or, not_exists, not_and]

private noncomputable def whiteOneFinset (F : Type*) [Field F] {n k t : ℕ}
    (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    Finset {W : Submodule F (Fin n → F) // Module.finrank F W = k} :=
  (whiteOne n k t).attach.image fun A ↦
    coordSubspaceEmb F n k ⟨A.1, ((mem_whiteOne_iff htk hn).mp A.2).1⟩

private noncomputable def whiteTwoFinset (F : Type*) [Field F] {n k t : ℕ}
    (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    Finset {W : Submodule F (Fin n → F) // Module.finrank F W = k} :=
  (whiteTwo n k t).attach.image fun A ↦
    coordSubspaceEmb F n k ⟨A.1, ((mem_whiteTwo_iff htk hn).mp A.2).1⟩

private lemma coe_whiteOneFinset {F : Type*} [Field F] {n k t : ℕ}
    (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    ((whiteOneFinset F htk hn : Finset _) :
      Set {W : Submodule F (Fin n → F) // Module.finrank F W = k}) = whiteOneSet F n k t := by
  ext v; simp only [Finset.mem_coe, whiteOneFinset, Finset.mem_image, Finset.mem_attach,
    true_and, Subtype.exists, mem_whiteOneSet_iff]
  exact ⟨fun ⟨A, hA, hv⟩ ↦ ⟨A, hA, hv ▸ coe_coordSubspaceEmb_mk A _⟩,
    fun ⟨A, hA, hv⟩ ↦ ⟨A, hA, Subtype.ext ((coe_coordSubspaceEmb_mk A _).trans hv.symm)⟩⟩

private lemma coe_whiteTwoFinset {F : Type*} [Field F] {n k t : ℕ}
    (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    ((whiteTwoFinset F htk hn : Finset _) :
      Set {W : Submodule F (Fin n → F) // Module.finrank F W = k}) = whiteTwoSet F n k t := by
  ext v; simp only [Finset.mem_coe, whiteTwoFinset, Finset.mem_image, Finset.mem_attach,
    true_and, Subtype.exists, mem_whiteTwoSet_iff]
  exact ⟨fun ⟨A, hA, hv⟩ ↦ ⟨A, hA, hv ▸ coe_coordSubspaceEmb_mk A _⟩,
    fun ⟨A, hA, hv⟩ ↦ ⟨A, hA, Subtype.ext ((coe_coordSubspaceEmb_mk A _).trans hv.symm)⟩⟩

private lemma card_image_coordSubspaceEmb {F : Type*} [Field F] {n k : ℕ}
    (S : Finset (Finset (Fin n))) (hS : ∀ A ∈ S, A.card = k) :
    (S.attach.image fun A ↦ coordSubspaceEmb F n k ⟨A.1, hS A.1 A.2⟩).card = S.card :=
  (Finset.card_image_of_injective _ fun _ _ h ↦ Subtype.ext (coordSubspace_inj
    ((coe_coordSubspaceEmb_mk _ _).symm.trans ((congrArg Subtype.val h).trans
      (coe_coordSubspaceEmb_mk _ _))))).trans Finset.card_attach

/-- Cardinality of `blackSet F n k t` over a finite field `F`. -/
lemma blackSet_ncard {F : Type*} [Field F] [Fintype F] {n k t : ℕ}
    (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (blackSet F n k t).ncard = qBinom (Fintype.card F) n k - (2 * k - 2 * t).choose (k - t) := by
  classical
  let V := {W : Submodule F (Fin n → F) // Module.finrank F W = k}
  have : Finite V := Subtype.finite
  let : Fintype V := Fintype.ofFinite V
  let s : Finset V := whiteOneFinset F htk hn ∪ whiteTwoFinset F htk hn
  have hs_coe : (s : Set V) = whiteOneSet F n k t ∪ whiteTwoSet F n k t := by
    rw [Finset.coe_union, coe_whiteOneFinset, coe_whiteTwoFinset]
  have hdisj : Disjoint (whiteOneFinset F htk hn) (whiteTwoFinset F htk hn) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      rw [← Finset.mem_coe, coe_whiteOneFinset] at hv1
      rw [← Finset.mem_coe, coe_whiteTwoFinset] at hv2
      rcases mem_whiteOneSet_iff.mp hv1 with ⟨A₁, hA₁, hv₁⟩
      rcases mem_whiteTwoSet_iff.mp hv2 with ⟨A₂, hA₂, hv₂⟩
      exact Finset.disjoint_left.mp (disjoint_whiteOne_whiteTwo htk hn) hA₁
        ((coordSubspace_inj (hv₁.symm.trans hv₂)) ▸ hA₂)
  have hs_card : s.card = (2 * k - 2 * t).choose (k - t) := by
    rw [Finset.card_union_of_disjoint hdisj, whiteOneFinset, whiteTwoFinset,
      card_image_coordSubspaceEmb (F := F) (whiteOne n k t)
        (fun _ hA ↦ ((mem_whiteOne_iff htk hn).mp hA).1),
      card_image_coordSubspaceEmb (F := F) (whiteTwo n k t)
        (fun _ hA ↦ ((mem_whiteTwo_iff htk hn).mp hA).1),
      ← Finset.card_union_of_disjoint (disjoint_whiteOne_whiteTwo htk hn),
      card_whiteOne_union_whiteTwo htk hn]
  rw [blackSet_def, ← hs_coe, ← Finset.coe_compl, Set.ncard_coe_finset, Finset.card_compl,
    card_genGrassmannGraph_vert, hs_card]

/-- `blackSet F n k t` is nonempty whenever `t + 2 ≤ k` and `2 * k + 1 ≤ n`. -/
lemma blackSet_nonempty {F : Type*} [Field F] {n k t : ℕ}
    (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (blackSet F n k t).Nonempty := by
  let f : Fin k → Fin n := fun j ↦ ⟨j.1 + 1, by omega⟩
  let A₀ : Finset (Fin n) := Finset.univ.image f
  have hA₀_card : A₀.card = k := (Finset.card_image_of_injective _ fun a b h ↦ Fin.ext
    (by have := congrArg (Fin.val (n := n)) h; dsimp [f] at this; omega)).trans (by simp)
  refine ⟨coordSubspaceEmb F n k ⟨A₀, hA₀_card⟩, mem_blackSet_iff.mpr ?_⟩
  let x0 : Fin n := ⟨0, by omega⟩; let x1 : Fin n := ⟨1, by omega⟩
  have hx0_val : x0.1 = 0 := rfl; have hx1_val : x1.1 = 1 := rfl
  have h0_not : x0 ∉ A₀ := by simp [A₀, f, x0, Fin.ext_iff]
  have h1_in : x1 ∈ A₀ := by simpa [A₀, f, x1, Fin.ext_iff] using ⟨⟨0, by omega⟩, rfl⟩
  refine ⟨fun A hA1 heq ↦ ?_, fun A hA2 heq ↦ ?_⟩
  · rw [← coordSubspace_inj ((coe_coordSubspaceEmb_mk A₀ hA₀_card).symm.trans heq)] at hA1
    have hinfo := (mem_whiteOne_iff_subset htk hn).mp hA1
    rcases Finset.mem_union.mp (hinfo.2.2 h1_in) with h1T | h1P
    · rw [mem_tailSet] at h1T; omega
    · rw [mem_finPrefix] at h1P; exact h0_not (hinfo.2.1 (mem_finPrefix.mpr (by omega)))
  · rw [← coordSubspace_inj ((coe_coordSubspaceEmb_mk A₀ hA₀_card).symm.trans heq)] at hA2
    exact h0_not (((mem_whiteTwo_iff htk hn).mp hA2).2.2 (mem_finPrefix.mpr (by omega)))

end WhiteAndBlackSets

/-! ### 3. Zero Forcing Verification for `blackSet` -/

section ZeroForcingProof

private lemma coordSubspaceEmb_mem_blackSet {F : Type*} [Field F] {n k t : ℕ}
    {A : Finset (Fin n)} (hAc : A.card = k) (hAb : A ∉ whiteOne n k t ∪ whiteTwo n k t) :
    coordSubspaceEmb F n k ⟨A, hAc⟩ ∈ blackSet F n k t := by
  simp only [mem_blackSet_iff, coe_coordSubspaceEmb_mk, coordSubspace_inj.eq_iff]
  rw [Finset.mem_union, not_or] at hAb
  exact ⟨fun C hC h ↦ hAb.1 (h ▸ hC), fun C hC h ↦ hAb.2 (h ▸ hC)⟩

private lemma adj_coordSubspaceEmb_of_inter_card {F : Type*} [Field F] {n k t : ℕ}
    {S : Finset ℕ} (htk : t < k) (htS : t ∈ S) {A B : Finset (Fin n)}
    (hA : A.card = k) (hB : B.card = k) (hAB : (A ∩ B).card = t) :
    (genGrassmannGraph F n k S).Adj
      (coordSubspaceEmb F n k ⟨A, hA⟩) (coordSubspaceEmb F n k ⟨B, hB⟩) := by
  rw [genGrassmannGraph_adj]
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hAB_eq : A = B := coordSubspace_inj ((coe_coordSubspaceEmb_mk A hA).symm.trans
      ((congrArg Subtype.val heq).trans (coe_coordSubspaceEmb_mk B hB)))
    have hc : (A ∩ B).card = k := by rw [← hAB_eq, Finset.inter_self, hA]
    omega
  · rw [coe_coordSubspaceEmb_mk, coe_coordSubspaceEmb_mk, finrank_coordSubspace_inf, hAB]
    exact htS

private lemma zeroForces_pivotOne {F : Type*} [Field F] {n k t : ℕ} {S : Finset ℕ}
    (htk : t + 2 ≤ k) (hS_ne : S.Nonempty) (ht_eq : t = S.max' hS_ne)
    (hn : max (3 * k - 2 * t + 1) (2 * k + 1) ≤ n)
    {A : Finset (Fin n)} (hA : A ∈ whiteOne n k t) :
    (genGrassmannGraph F n k S).ZeroForces (blackSet F n k t)
      (coordSubspaceEmb F n k ⟨pivotOne n k t A,
        pivotOne_card htk (le_trans (le_max_right _ _) hn) hA⟩)
      (coordSubspaceEmb F n k ⟨A,
        ((mem_whiteOne_iff htk (le_trans (le_max_right _ _) hn)).mp hA).1⟩) := by
  have hn2 : 2 * k + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hAc := ((mem_whiteOne_iff htk hn2).mp hA).1
  have hPc := pivotOne_card htk hn2 hA
  refine ⟨coordSubspaceEmb_mem_blackSet hPc (pivotOne_notMem_white htk hn hA),
    fun hv ↦ (mem_blackSet_iff.mp hv).1 A hA (coe_coordSubspaceEmb_mk A hAc),
    adj_coordSubspaceEmb_of_inter_card (by omega) (ht_eq ▸ Finset.max'_mem S hS_ne) hPc hAc
      (by rw [pivotOne_inter_self htk hn2 hA, finPrefix_card (by omega)]),
    fun u hadj_u hu_white ↦ ?_⟩
  have hu_mem : ∃ C ∈ whiteOne n k t ∪ whiteTwo n k t, u.1 = coordSubspace F C := by
    by_contra hu_n; push Not at hu_n
    exact hu_white (mem_blackSet_iff.mpr ⟨fun C hC ↦ hu_n C (Finset.mem_union_left _ hC),
      fun C hC ↦ hu_n C (Finset.mem_union_right _ hC)⟩)
  obtain ⟨C, hC, hu_eq⟩ := hu_mem; have hmem := ((genGrassmannGraph_adj _ _).mp hadj_u).2
  rw [coe_coordSubspaceEmb_mk, hu_eq, finrank_coordSubspace_inf] at hmem
  exact Subtype.ext (hu_eq.trans ((congrArg (coordSubspace F)
    (eq_of_pivotOne_inter_card_le htk hn2 hA hC (ht_eq ▸ Finset.le_max' S _ hmem))).trans
    (coe_coordSubspaceEmb_mk A hAc).symm))

private lemma zeroForces_pivotTwo {F : Type*} [Field F] {n k t : ℕ} {S : Finset ℕ}
    (htk : t + 2 ≤ k) (hS_ne : S.Nonempty) (ht_eq : t = S.max' hS_ne) (hn2 : 2 * k + 1 ≤ n)
    {A : Finset (Fin n)} (hA : A ∈ whiteTwo n k t) :
    (genGrassmannGraph F n k S).ZeroForces (whiteTwoSet F n k t)ᶜ
      (coordSubspaceEmb F n k ⟨pivotTwo n k t A, pivotTwo_card htk hn2 hA⟩)
      (coordSubspaceEmb F n k ⟨A, ((mem_whiteTwo_iff htk hn2).mp hA).1⟩) := by
  have hAc := ((mem_whiteTwo_iff htk hn2).mp hA).1
  have hPc := pivotTwo_card htk hn2 hA
  refine ⟨fun hw ↦ ?_,
    fun h ↦ h (mem_whiteTwoSet_iff.mpr ⟨A, hA, coe_coordSubspaceEmb_mk A hAc⟩),
    adj_coordSubspaceEmb_of_inter_card (by omega) (ht_eq ▸ Finset.max'_mem S hS_ne) hPc hAc
      (by rw [pivotTwo_inter_self htk hn2 hA, finPrefix_card (by omega)]),
    fun u hadj_u hu_white ↦ ?_⟩
  · obtain ⟨C, hC2, heq⟩ := mem_whiteTwoSet_iff.mp hw
    exact pivotTwo_notMem_whiteTwo htk hn2 hA
      ((coordSubspace_inj ((coe_coordSubspaceEmb_mk _ hPc).symm.trans heq)) ▸ hC2)
  · have hu_mem : u ∈ whiteTwoSet F n k t := by by_contra hu_n; exact hu_white hu_n
    obtain ⟨C, hC2, hu_eq⟩ := mem_whiteTwoSet_iff.mp hu_mem
    have hmem := ((genGrassmannGraph_adj _ _).mp hadj_u).2
    rw [coe_coordSubspaceEmb_mk, hu_eq, finrank_coordSubspace_inf] at hmem
    exact Subtype.ext (hu_eq.trans ((congrArg (coordSubspace F)
      (eq_of_pivotTwo_inter_card_le htk hn2 hA hC2 (ht_eq ▸ Finset.le_max' S _ hmem))).trans
      (coe_coordSubspaceEmb_mk A hAc).symm))

/-- `blackSet F n k t` is a zero forcing set of `genGrassmannGraph F n k S`. -/
lemma blackSet_isZeroForcingSet {F : Type*} [Field F] {n k t : ℕ} {S : Finset ℕ}
    (htk : t + 2 ≤ k) (hS_ne : S.Nonempty) (ht_eq : t = S.max' hS_ne)
    (hn : max (3 * k - 2 * t + 1) (2 * k + 1) ≤ n) :
    (genGrassmannGraph F n k S).IsZeroForcingSet (blackSet F n k t) := by
  classical
  let V := {W : Submodule F (Fin n → F) // Module.finrank F W = k}
  let G := genGrassmannGraph F n k S
  have hn2 : 2 * k + 1 ≤ n := le_trans (le_max_right _ _) hn
  let l₁ : List V := (whiteOneFinset F htk hn2).toList
  let w₁ : V → V := fun v ↦ if hv : ∃ A ∈ whiteOne n k t, v.1 = coordSubspace F A then
    coordSubspaceEmb F n k ⟨pivotOne n k t (Classical.choose hv),
      pivotOne_card htk hn2 (Classical.choose_spec hv).1⟩ else v
  have hforce₁ : ∀ v ∈ l₁, G.ZeroForces (blackSet F n k t) (w₁ v) v := fun v hv ↦ by
    have h_ex := mem_whiteOneSet_iff.mp
      (coe_whiteOneFinset (F := F) htk hn2 ▸ Finset.mem_coe.mpr (Finset.mem_toList.mp hv))
    let A := Classical.choose h_ex; have hspec := Classical.choose_spec h_ex
    have hw_eq : w₁ v = coordSubspaceEmb F n k
        ⟨pivotOne n k t A, pivotOne_card htk hn2 hspec.1⟩ := by dsimp only [w₁]; split_ifs; rfl
    have hv_eq : v = coordSubspaceEmb F n k ⟨A, ((mem_whiteOne_iff htk hn2).mp hspec.1).1⟩ :=
      Subtype.ext (hspec.2.trans (coe_coordSubspaceEmb_mk A _).symm)
    have hzf := zeroForces_pivotOne (F := F) htk hS_ne ht_eq hn hspec.1
    rwa [← hw_eq, ← hv_eq] at hzf
  let L₁ : List (V × V) := l₁.map fun v ↦ (w₁ v, v)
  have hL₁ : G.IsForcingSeq (blackSet F n k t) L₁ :=
    isForcingSeq_map_of_forall_zeroForces (Finset.nodup_toList _) w₁ hforce₁
  have hB₁_eq : blackSet F n k t ∪ {v | v ∈ L₁.map Prod.snd} = (whiteTwoSet F n k t)ᶜ := by
    have hmap : {v | v ∈ L₁.map Prod.snd} = whiteOneSet F n k t :=
      Set.ext fun v ↦ by simp [L₁, l₁, coe_whiteOneFinset htk hn2]
    rw [hmap, blackSet_def]; ext v; simp only [Set.mem_union, Set.mem_compl_iff, not_or]
    refine ⟨fun h ↦ h.elim And.right fun h1 h2 ↦ ?_,
      fun h2 ↦ if h1 : v ∈ whiteOneSet F n k t then Or.inr h1 else Or.inl ⟨h1, h2⟩⟩
    rcases mem_whiteOneSet_iff.mp h1 with ⟨A₁, hA₁, hv₁⟩
    rcases mem_whiteTwoSet_iff.mp h2 with ⟨A₂, hA₂, hv₂⟩
    exact Finset.disjoint_left.mp (disjoint_whiteOne_whiteTwo htk hn2) hA₁
      ((coordSubspace_inj (hv₁.symm.trans hv₂)) ▸ hA₂)
  let l₂ : List V := (whiteTwoFinset F htk hn2).toList
  let w₂ : V → V := fun v ↦ if hv : ∃ A ∈ whiteTwo n k t, v.1 = coordSubspace F A then
    coordSubspaceEmb F n k ⟨pivotTwo n k t (Classical.choose hv),
      pivotTwo_card htk hn2 (Classical.choose_spec hv).1⟩ else v
  have hforce₂ : ∀ v ∈ l₂, G.ZeroForces (whiteTwoSet F n k t)ᶜ (w₂ v) v := fun v hv ↦ by
    have h_ex := mem_whiteTwoSet_iff.mp
      (coe_whiteTwoFinset (F := F) htk hn2 ▸ Finset.mem_coe.mpr (Finset.mem_toList.mp hv))
    let A := Classical.choose h_ex; have hspec := Classical.choose_spec h_ex
    have hw_eq : w₂ v = coordSubspaceEmb F n k
        ⟨pivotTwo n k t A, pivotTwo_card htk hn2 hspec.1⟩ := by dsimp only [w₂]; split_ifs; rfl
    have hv_eq : v = coordSubspaceEmb F n k ⟨A, ((mem_whiteTwo_iff htk hn2).mp hspec.1).1⟩ :=
      Subtype.ext (hspec.2.trans (coe_coordSubspaceEmb_mk A _).symm)
    have hzf := zeroForces_pivotTwo (F := F) htk hS_ne ht_eq hn2 hspec.1
    rwa [← hw_eq, ← hv_eq] at hzf
  let L₂ : List (V × V) := l₂.map fun v ↦ (w₂ v, v)
  have hL₂ : G.IsForcingSeq (whiteTwoSet F n k t)ᶜ L₂ :=
    isForcingSeq_map_of_forall_zeroForces (Finset.nodup_toList _) w₂ hforce₂
  have huniv : blackSet F n k t ∪ {v | v ∈ (L₁ ++ L₂).map Prod.snd} = Set.univ := by
    have hmap₂ : {v | v ∈ L₂.map Prod.snd} = whiteTwoSet F n k t :=
      Set.ext fun v ↦ by simp [L₂, l₂, coe_whiteTwoFinset htk hn2]
    rw [show {v | v ∈ (L₁ ++ L₂).map Prod.snd} =
        {v | v ∈ L₁.map Prod.snd} ∪ {v | v ∈ L₂.map Prod.snd} by ext v; simp,
      ← Set.union_assoc, hB₁_eq, hmap₂, Set.compl_union_self]
  exact G.isZeroForcingSet_of_isForcingSeq (isForcingSeq_append hL₁ (hB₁_eq ▸ hL₂)) huniv

end ZeroForcingProof

/-! ### 4. Coordinate-Subspace Connectivity in `G[B]` -/

section CoordConnectivity

private lemma reachable_induce_of_card_sdiff_eq_one
    {F : Type*} [Field F] {n k t : ℕ} {S : Finset ℕ}
    (htk : t + 2 ≤ k) (hS_ne : S.Nonempty) (ht_eq : t = S.max' hS_ne)
    (hn : max (3 * k - 2 * t + 1) (2 * k + 1) ≤ n)
    {A A' : Finset (Fin n)} (hAc : A.card = k) (hA'c : A'.card = k)
    (hA_b : A ∉ whiteOne n k t ∪ whiteTwo n k t)
    (hA'_b : A' ∉ whiteOne n k t ∪ whiteTwo n k t)
    (hsdiff : (A \ A').card = 1) :
    ((genGrassmannGraph F n k S).induce (blackSet F n k t)).Reachable
      ⟨coordSubspaceEmb F n k ⟨A, hAc⟩, coordSubspaceEmb_mem_blackSet hAc hA_b⟩
      ⟨coordSubspaceEmb F n k ⟨A', hA'c⟩, coordSubspaceEmb_mem_blackSet hA'c hA'_b⟩ := by
  have hn2 : 2 * k + 1 ≤ n := le_trans (le_max_right _ _) hn
  have h1 : (A ∩ A').card = k - 1 := by have := Finset.card_sdiff_add_card_inter A A'; omega
  have hUA : (A ∪ A').card = k + 1 := by have := Finset.card_union_add_card_inter A A'; omega
  obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq (by omega : t ≤ (A ∩ A').card)
  let R : Finset (Fin n) := Finset.univ \ (A ∪ A')
  have hR_card : R.card = n - k - 1 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, hUA]; omega
  have hI_union : I ⊆ A ∪ A' :=
    hI_sub.trans (Finset.inter_subset_left.trans Finset.subset_union_left)
  have hI_disj_R : Disjoint I R := Finset.disjoint_sdiff.mono_left hI_union
  have hRcond : 2 * k - 2 * t < R.card ∨ (R.card = 2 * k - 2 * t ∧
      ∃ x ∉ I ∪ R, x ∈ tailSet n k t ∪ finPrefix n (2 * k - t)) := by
    by_cases hn_gt : 3 * k - 2 * t + 1 < n
    · exact Or.inl (by omega)
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset hI_union, hUA, hI_card]; omega : 0 < ((A ∪ A') \ I).card)
      rw [Finset.mem_sdiff] at hx
      exact Or.inr ⟨by omega, x, fun hIR ↦ (Finset.mem_union.mp hIR).elim hx.2
        fun hxR ↦ (Finset.mem_sdiff.mp hxR).2 hx.1,
        by rw [Finset.mem_union, mem_tailSet, mem_finPrefix]; omega⟩
  obtain ⟨J, hJ, hIJ_b⟩ := exists_avoid_white_union htk hn2 hI_card hI_disj_R hRcond
  rw [Finset.mem_powersetCard] at hJ
  let M := I ∪ J
  have hMc : M.card = k := by
    rw [Finset.card_union_of_disjoint (hI_disj_R.mono_right hJ.1), hI_card, hJ.2]; omega
  have hIA_inter : A ∩ M = I := Finset.ext fun x ↦ by
    simp only [M, Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hxA, h⟩ ↦ h.elim id fun hxJ ↦
      absurd (Finset.mem_union_left _ hxA) (Finset.mem_sdiff.mp (hJ.1 hxJ)).2,
      fun hxI ↦ ⟨(Finset.mem_inter.mp (hI_sub hxI)).1, Or.inl hxI⟩⟩
  have hIA'_inter : M ∩ A' = I := Finset.ext fun x ↦ by
    simp only [M, Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨h, hxA'⟩ ↦ h.elim id fun hxJ ↦
      absurd (Finset.mem_union_right _ hxA') (Finset.mem_sdiff.mp (hJ.1 hxJ)).2,
      fun hxI ↦ ⟨Or.inl hxI, (Finset.mem_inter.mp (hI_sub hxI)).2⟩⟩
  have htS : t ∈ S := ht_eq ▸ Finset.max'_mem S hS_ne
  let vM : blackSet F n k t :=
    ⟨coordSubspaceEmb F n k ⟨M, hMc⟩, coordSubspaceEmb_mem_blackSet hMc hIJ_b⟩
  refine (Adj.reachable (v := vM) (adj_coordSubspaceEmb_of_inter_card (F := F) (by omega)
      htS hAc hMc ((congrArg Finset.card hIA_inter).trans hI_card))).trans
    (Adj.reachable (u := vM) (adj_coordSubspaceEmb_of_inter_card (F := F) (by omega)
      htS hMc hA'c ((congrArg Finset.card hIA'_inter).trans hI_card)))

/-- Any two coordinate subspaces in `blackSet F n k t` are reachable in `G[blackSet F n k t]`. -/
lemma reachable_induce_coordSubspace
    {F : Type*} [Field F] {n k t : ℕ} {S : Finset ℕ}
    (htk : t + 2 ≤ k) (hS_ne : S.Nonempty) (ht_eq : t = S.max' hS_ne)
    (hn : max (3 * k - 2 * t + 1) (2 * k + 1) ≤ n)
    {A A' : Finset (Fin n)} (hAc : A.card = k) (hA'c : A'.card = k)
    (hA_b : A ∉ whiteOne n k t ∪ whiteTwo n k t)
    (hA'_b : A' ∉ whiteOne n k t ∪ whiteTwo n k t) :
    ((genGrassmannGraph F n k S).induce (blackSet F n k t)).Reachable
      ⟨coordSubspaceEmb F n k ⟨A, hAc⟩, by
        simp only [mem_blackSet_iff, coe_coordSubspaceEmb, coordSubspace_inj.eq_iff]
        exact ⟨fun C hC h ↦ hA_b (Finset.mem_union_left _ (h ▸ hC)),
          fun C hC h ↦ hA_b (Finset.mem_union_right _ (h ▸ hC))⟩⟩
      ⟨coordSubspaceEmb F n k ⟨A', hA'c⟩, by
        simp only [mem_blackSet_iff, coe_coordSubspaceEmb, coordSubspace_inj.eq_iff]
        exact ⟨fun C hC h ↦ hA'_b (Finset.mem_union_left _ (h ▸ hC)),
          fun C hC h ↦ hA'_b (Finset.mem_union_right _ (h ▸ hC))⟩⟩ := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (A \ A').card = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing A with
  | ind d ih =>
    rcases lt_trichotomy d 1 with hd0 | rfl | hd2
    · have hAA' : A = A' := Finset.eq_of_subset_of_card_le
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))) (by omega)
      subst hAA'; exact Reachable.refl _
    · exact reachable_induce_of_card_sdiff_eq_one htk hS_ne ht_eq hn hAc hA'c hA_b hA'_b hd
    · obtain ⟨a, ha, b, hb, hM_b⟩ :=
        exists_swap_notMem_white htk hn hAc hA'c hA_b (by omega)
      let M := insert b (A.erase a)
      have hMc : M.card = k := by
        rw [Finset.card_insert_of_notMem (fun h ↦
          (Finset.mem_sdiff.mp hb).2 (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem (Finset.mem_sdiff.mp ha).1, hAc]; omega
      have hAM_sdiff : (A \ M).card = 1 := Finset.card_eq_one.mpr ⟨a, Finset.ext fun x ↦ by
        simp only [M, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        refine ⟨fun ⟨hxA, h⟩ ↦ by_contra fun hxa ↦ h (Or.inr ⟨hxa, hxA⟩), fun hx ↦ ?_⟩
        subst hx
        exact ⟨(Finset.mem_sdiff.mp ha).1, fun h' ↦ h'.elim
          (fun h'' ↦ (Finset.mem_sdiff.mp hb).2 (h'' ▸ (Finset.mem_sdiff.mp ha).1)) (·.1 rfl)⟩⟩
      have hMA'_sdiff : (M \ A').card = d - 1 := by
        rw [show M \ A' = (A \ A').erase a from Finset.ext fun x ↦ by
          simp only [M, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          exact ⟨fun ⟨h, hxA'⟩ ↦ h.elim (fun hxb ↦ absurd (Finset.mem_sdiff.mp hb).1 (hxb ▸ hxA'))
            fun ⟨hxa, hxA⟩ ↦ ⟨hxa, hxA, hxA'⟩, fun ⟨hxa, hxA, hxA'⟩ ↦ ⟨Or.inr ⟨hxa, hxA⟩, hxA'⟩⟩,
          Finset.card_erase_of_mem ha, hd]
      exact (reachable_induce_of_card_sdiff_eq_one htk hS_ne ht_eq hn hAc hMc hA_b hM_b
        hAM_sdiff).trans (ih (d - 1) (by omega) hMc hM_b hMA'_sdiff)

end CoordConnectivity

end Papers.arxiv_2302_07757
