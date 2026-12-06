module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Bichoupan, "Minimal Posets with
   Prescribed Maximal Chain Cardinalities", arXiv:2305.17541, https://arxiv.org/abs/2305.17541.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2305_17541.AdjacencyCounting

/-!
# Binary Size Bounds, Compressed Spine, and Compressed Acyclic Digraph

This module formalizes the first half of Section 7 (Validation) of Todd Bichoupan,
*"Minimal Posets with Prescribed Maximal Chain Cardinalities"* (`arXiv:2305.17541v1`):

1. **Binary encoding size bounds**:
   the total binary digit-length `multisetBitSize S` of a multiset `S` of natural numbers via
   `Nat.digits 2`, its identification with `∑ x ∈ S, (Nat.log 2 x + 1)` on positive multisets
   (`multisetBitSize_eq_sum_log_add_one`), and its sharp sandwich bounds `multisetBitSize_bounds`
   in terms of `n = S.card` and `m = S.sup`.
2. **Unique spine coverings and compressed spine**:
   uniqueness of elements in a chain `M` covering or covered by an off-spine element `x ∉ M`
   (`eq_of_mem_chain_covBy_left`, `eq_of_mem_chain_covBy_right`), the compressed spine
   `compressedSpine M`, and the vertex bounds `#(compressedSpine M) ≤ 2 * n`
   (`card_compressedSpine_le_two_mul_card`), `#P' ≤ 3 * n - 1`
   (`card_compressedSpine_union_compl_le`), and `#P' ≤ 3 * multisetBitSize S - 1`
   (`card_compressedSpine_union_compl_le_three_mul_bitSize`) when `Fintype.card P ≤ m + n - 1`.
3. **Compressed weighted acyclic digraph**:
   the edge weights `compressedEdgeWeight M u v`, the compressed acyclic digraph
   `compressedDigraph M` on `P' = compressedSpine M ∪ (Finset.univ \ M)`, edge-weight bounds
   `1 ≤ w ≤ M.card` (`compressedEdgeWeight_bounds_of_adj`) and `w ≤ S.sup`
   (`compressedEdgeWeight_le_sup_of_adj`), and coincidence of minimal and maximal elements between
   `P'` and `P` (`minimal_compressedVertex_iff`, `maximal_compressedVertex_iff`).

All theorems in this module hold under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2305.17541».multisetBitSize`,
  `Papers.«arxiv-2305.17541».multisetBitSize_eq_sum_log_add_one`,
  `Papers.«arxiv-2305.17541».multisetBitSize_bounds`
- `Papers.«arxiv-2305.17541».eq_of_mem_chain_covBy_left`,
  `Papers.«arxiv-2305.17541».eq_of_mem_chain_covBy_right`,
  `Papers.«arxiv-2305.17541».compressedSpine`,
  `Papers.«arxiv-2305.17541».card_compressedSpine_le_two_mul_card`,
  `Papers.«arxiv-2305.17541».card_compressedSpine_union_compl_le`,
  `Papers.«arxiv-2305.17541».card_compressedSpine_union_compl_le_three_mul_bitSize`
- `Papers.«arxiv-2305.17541».compressedEdgeWeight`,
  `Papers.«arxiv-2305.17541».compressedDigraph`,
  `Papers.«arxiv-2305.17541».isAcyclic_compressedDigraph`,
  `Papers.«arxiv-2305.17541».compressedEdgeWeight_bounds_of_adj`,
  `Papers.«arxiv-2305.17541».compressedEdgeWeight_le_sup_of_adj`,
  `Papers.«arxiv-2305.17541».minimal_compressedVertex_iff`,
  `Papers.«arxiv-2305.17541».maximal_compressedVertex_iff`

## Source correspondence

- `arXiv:2305.17541v1`, Section 7 (Validation), paragraphs 1–4:
  - Binary encoding size `size(S)` and its bounds: `multisetBitSize`,
    `multisetBitSize_eq_sum_log_add_one`, `multisetBitSize_bounds`.
  - Unique coverers/covered elements in `M` and compressed spine `M'`:
    `eq_of_mem_chain_covBy_left`, `eq_of_mem_chain_covBy_right`, `compressedSpine`,
    `card_compressedSpine_le_two_mul_card`, `card_compressedSpine_union_compl_le`,
    `card_compressedSpine_union_compl_le_three_mul_bitSize`.
  - Compressed weighted acyclic digraph `G` on `P'`: `compressedEdgeWeight`, `compressedDigraph`,
    `isAcyclic_compressedDigraph`, `compressedEdgeWeight_bounds_of_adj`,
    `compressedEdgeWeight_le_sup_of_adj`, `minimal_compressedVertex_iff`,
    `maximal_compressedVertex_iff`.
-/

public section

open Finset Relation

namespace Papers.arxiv_2305_17541

/-! ### Binary Encoding Size Bounds -/

section BitSizeBounds

/-- The binary bit-length of a multiset `S` of natural numbers, summing the number of base-2
digits `(Nat.digits 2 x).length` over all entries of `S` counting multiplicities. -/
@[nolint defsWithUnderscore]
def multisetBitSize (S : Multiset ℕ) : ℕ :=
  (S.map fun x ↦ (Nat.digits 2 x).length).sum

/-- Definitional unfolding of `multisetBitSize`. -/
lemma multisetBitSize_def (S : Multiset ℕ) :
    multisetBitSize S = (S.map fun x ↦ (Nat.digits 2 x).length).sum := by
  rfl

@[simp]
theorem multisetBitSize_zero : multisetBitSize 0 = 0 := by
  rfl

@[simp]
theorem multisetBitSize_cons (x : ℕ) (S : Multiset ℕ) :
    multisetBitSize (x ::ₘ S) = (Nat.digits 2 x).length + multisetBitSize S := by
  simp [multisetBitSize_def]

/-- For a multiset `S` of positive natural numbers, `multisetBitSize S` equals the sum of
`Nat.log 2 x + 1` over `x ∈ S` counting multiplicities. -/
theorem multisetBitSize_eq_sum_log_add_one {S : Multiset ℕ} (hpos : ∀ x ∈ S, 0 < x) :
    multisetBitSize S = (S.map fun x ↦ Nat.log 2 x + 1).sum := by
  rw [multisetBitSize_def]
  congr 1
  refine Multiset.map_congr rfl fun x hx ↦ ?_
  have hxpos : 0 < x := hpos x hx
  have h1 : Nat.log 2 x + 1 ≤ (Nat.digits 2 x).length :=
    (Nat.lt_digits_length_iff one_lt_two x).mpr (Nat.pow_log_le_self 2 hxpos.ne')
  have h2 : (Nat.digits 2 x).length ≤ Nat.log 2 x + 1 :=
    (Nat.digits_length_le_iff one_lt_two x).mpr (Nat.lt_pow_succ_log_self one_lt_two x)
  exact le_antisymm h2 h1

private lemma card_le_multisetBitSize {S : Multiset ℕ} (hpos : ∀ x ∈ S, 0 < x) :
    S.card ≤ multisetBitSize S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx : 0 < x := hpos x (Multiset.mem_cons_self x s)
    have hlen : 0 < (Nat.digits 2 x).length :=
      (Nat.lt_digits_length_iff one_lt_two x).mpr (by simpa using Nat.succ_le_of_lt hx)
    have ih' := ih fun y hy ↦ hpos y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.card_cons, multisetBitSize_cons]
    omega

private lemma multisetBitSize_le_card_mul {T : Multiset ℕ} {m : ℕ} (hm : ∀ x ∈ T, x ≤ m) :
    multisetBitSize T ≤ T.card * (Nat.log 2 m + 1) := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    have hx : x ≤ m := hm x (Multiset.mem_cons_self x t)
    have hlen : (Nat.digits 2 x).length ≤ Nat.log 2 m + 1 :=
      (Nat.digits_length_le_iff one_lt_two x).mpr
        (hx.trans_lt (Nat.lt_pow_succ_log_self one_lt_two m))
    have ih' := ih fun y hy ↦ hm y (Multiset.mem_cons_of_mem hy)
    rw [multisetBitSize_cons, Multiset.card_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **Binary encoding size sandwich bounds**: for any nonempty finite multiset `S` of positive
integers with `n = S.card` and `m = S.sup`,
`n + ⌊log₂ m⌋ ≤ multisetBitSize S ≤ n * (⌊log₂ m⌋ + 1)`. -/
theorem multisetBitSize_bounds {S : Multiset ℕ} (hS : S ≠ 0) (hpos : ∀ x ∈ S, 0 < x) :
    S.card + Nat.log 2 S.sup ≤ multisetBitSize S ∧
      multisetBitSize S ≤ S.card * (Nat.log 2 S.sup + 1) := by
  refine ⟨?_, multisetBitSize_le_card_mul fun x hx ↦ Multiset.le_sup hx⟩
  have hsup_mem : S.sup ∈ S := sup_mem_of_ne_zero hS
  have hsup_pos : 0 < S.sup := hpos S.sup hsup_mem
  obtain ⟨S', hEq⟩ := Multiset.exists_cons_of_mem hsup_mem
  have hS'_pos : ∀ x ∈ S', 0 < x := fun x hx ↦ hpos x (hEq ▸ Multiset.mem_cons_of_mem hx)
  have hcard_le : S'.card ≤ multisetBitSize S' := card_le_multisetBitSize hS'_pos
  have hsup_len : Nat.log 2 S.sup + 1 ≤ (Nat.digits 2 S.sup).length :=
    (Nat.lt_digits_length_iff one_lt_two S.sup).mpr (Nat.pow_log_le_self 2 hsup_pos.ne')
  have hcardS : S.card = S'.card + 1 := by rw [hEq, Multiset.card_cons]
  have hbitS : multisetBitSize S = (Nat.digits 2 S.sup).length + multisetBitSize S' := by
    conv_lhs => rw [hEq, multisetBitSize_cons]
  omega

end BitSizeBounds

/-! ### Unique Spine Coverings and Compressed Spine -/

section CompressedSpine

/-- In a chain `M`, at most one element of `M` can be covered by a given element `x`. -/
theorem eq_of_mem_chain_covBy_left {P : Type*} [PartialOrder P] {M : Set P}
    (hM : IsChain (· ≤ ·) M) {x y₁ y₂ : P} (hy₁ : y₁ ∈ M) (hy₂ : y₂ ∈ M)
    (h₁ : y₁ ⋖ x) (h₂ : y₂ ⋖ x) : y₁ = y₂ := by
  rcases hM.total hy₁ hy₂ with hle | hle
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exact (h₁.2 hlt h₂.lt).elim
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exact (h₂.2 hlt h₁.lt).elim

/-- In a chain `M`, at most one element of `M` can cover a given element `x`. -/
theorem eq_of_mem_chain_covBy_right {P : Type*} [PartialOrder P] {M : Set P}
    (hM : IsChain (· ≤ ·) M) {x z₁ z₂ : P} (hz₁ : z₁ ∈ M) (hz₂ : z₂ ∈ M)
    (h₁ : x ⋖ z₁) (h₂ : x ⋖ z₂) : z₁ = z₂ := by
  rcases hM.total hz₁ hz₂ with hle | hle
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exact (h₂.2 h₁.lt hlt).elim
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exact (h₁.2 h₂.lt hlt).elim

/-- The compressed spine `M'` of a chain `M : Finset P`, consisting of the least element of `M`,
the greatest element of `M`, and all `y ∈ M` adjacent in the covering relation to at least one
off-spine element `x ∈ Finset.univ \ M`. -/
@[nolint defsWithUnderscore]
noncomputable def compressedSpine {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P) :
    Finset P :=
  let _ := Classical.decEq P
  @Finset.filter P
    (fun y ↦
      IsLeast (M : Set P) y ∨ IsGreatest (M : Set P) y ∨
        ∃ x ∈ Finset.univ \ M, x ⋖ y ∨ y ⋖ x)
    (Classical.decPred _) M

/-- Definitional unfolding of `compressedSpine`. -/
lemma compressedSpine_def {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P) :
    compressedSpine M =
      (let _ := Classical.decEq P
       @Finset.filter P
         (fun y ↦
           IsLeast (M : Set P) y ∨ IsGreatest (M : Set P) y ∨
             ∃ x ∈ Finset.univ \ M, x ⋖ y ∨ y ⋖ x)
         (Classical.decPred _) M) := by
  rfl

/-- Membership characterization for `compressedSpine M`. -/
@[simp, grind =]
theorem mem_compressedSpine_iff {P : Type*} [PartialOrder P] [Fintype P] {M : Finset P} {y : P} :
    y ∈ compressedSpine M ↔
      y ∈ M ∧ (IsLeast (M : Set P) y ∨ IsGreatest (M : Set P) y ∨
        ∃ x ∈ (let _ := Classical.decEq P; Finset.univ \ M), x ⋖ y ∨ y ⋖ x) := by
  classical
  simp [compressedSpine_def]

/-- `compressedSpine M` is a subset of `M`. -/
theorem compressedSpine_subset {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P) :
    compressedSpine M ⊆ M := by
  exact fun _ hy ↦ (mem_compressedSpine_iff.mp hy).1

/-- **Compressed spine cardinality bound**: when `maxChainCardMultiset P = S` with `S ≠ 0`,
`Fintype.card P ≤ S.sup + S.card - 1`, and `M ∈ maximalChains P` attains `M.card = S.sup`, the
compressed spine `compressedSpine M` has at most `2 * (maxChainCardMultiset P).card` elements. -/
theorem card_compressedSpine_le_two_mul_card {P : Type*} [PartialOrder P] [Fintype P]
    {S : Multiset ℕ} (hS : S ≠ 0) (hpos : ∀ x ∈ S, 0 < x)
    (hPS : maxChainCardMultiset P = S) (hPcard : Fintype.card P ≤ S.sup + S.card - 1)
    {M : Finset P} (hM : M ∈ maximalChains P) (hMcard : M.card = S.sup) :
    (compressedSpine M).card ≤ 2 * (maxChainCardMultiset P).card := by
  classical
  have hm_mem : S.sup ∈ S := sup_mem_of_ne_zero hS
  have hm_pos : 0 < S.sup := hpos S.sup hm_mem
  have hn_pos : 1 ≤ S.card := Multiset.card_pos.mpr hS
  have hMne : M.Nonempty := Finset.card_pos.mp (hMcard ▸ hm_pos)
  let _ : Nonempty P := ⟨hMne.choose⟩
  obtain ⟨⟨y₀, hy₀, -⟩, ⟨y₁, hy₁, -⟩⟩ := exists_isLeast_and_isGreatest_of_mem_maximalChains hM
  let X := Finset.univ \ M
  have hXcard : X.card ≤ S.card - 1 := by
    have hsub : M ⊆ Finset.univ := Finset.subset_univ M
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hMcard]
    omega
  let M_in := M.filter fun y ↦ ∃ x ∈ X, x ⋖ y
  let M_out := M.filter fun y ↦ ∃ x ∈ X, y ⋖ x
  have hMin_le : M_in.card ≤ X.card := by
    have hex : ∀ y ∈ M_in, ∃ x ∈ X, x ⋖ y := fun y hy ↦ (Finset.mem_filter.mp hy).2
    choose f hfX hfCov using hex
    refine Finset.card_le_card_of_injOn (fun y ↦ if hy : y ∈ M_in then f y hy else y₀)
      (fun y hy ↦ ?_) (fun a ha b hb hab ↦ ?_)
    · dsimp only
      have hy' : y ∈ M_in := hy
      rw [dite_eq_left hy']
      exact hfX y hy'
    · dsimp only at hab
      have ha' : a ∈ M_in := ha
      have hb' : b ∈ M_in := hb
      rw [dite_eq_left ha', dite_eq_left hb'] at hab
      have haM : a ∈ M := (Finset.mem_filter.mp ha').1
      have hbM : b ∈ M := (Finset.mem_filter.mp hb').1
      exact eq_of_mem_chain_covBy_right (isChain_of_mem_maximalChains hM) haM hbM
        (hfCov a ha') (hab ▸ hfCov b hb')
  have hMout_le : M_out.card ≤ X.card := by
    have hex : ∀ y ∈ M_out, ∃ x ∈ X, y ⋖ x := fun y hy ↦ (Finset.mem_filter.mp hy).2
    choose g hgX hgCov using hex
    refine Finset.card_le_card_of_injOn (fun y ↦ if hy : y ∈ M_out then g y hy else y₀)
      (fun y hy ↦ ?_) (fun a ha b hb hab ↦ ?_)
    · dsimp only
      have hy' : y ∈ M_out := hy
      rw [dite_eq_left hy']
      exact hgX y hy'
    · dsimp only at hab
      have ha' : a ∈ M_out := ha
      have hb' : b ∈ M_out := hb
      rw [dite_eq_left ha', dite_eq_left hb'] at hab
      have haM : a ∈ M := (Finset.mem_filter.mp ha').1
      have hbM : b ∈ M := (Finset.mem_filter.mp hb').1
      exact eq_of_mem_chain_covBy_left (isChain_of_mem_maximalChains hM) haM hbM
        (hgCov a ha') (hab ▸ hgCov b hb')
  have hsub_union : compressedSpine M ⊆ ({y₀} ∪ {y₁}) ∪ (M_in ∪ M_out) := by
    intro y hy
    obtain ⟨hyM, hdisj⟩ := mem_compressedSpine_iff.mp hy
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, M_in, M_out, X]
    rcases hdisj with hleast | hgreat | ⟨x, hxX, hxy | hyx⟩
    · exact .inl (.inl (IsLeast.unique hleast hy₀))
    · exact .inl (.inr (IsGreatest.unique hgreat hy₁))
    · exact .inr (.inl ⟨hyM, x, hxX, hxy⟩)
    · exact .inr (.inr ⟨hyM, x, hxX, hyx⟩)
  have hcard1 : ({y₀} ∪ {y₁} : Finset P).card ≤ 2 :=
    (Finset.card_union_le _ _).trans (by simp)
  have hcard2 : (M_in ∪ M_out).card ≤ M_in.card + M_out.card := Finset.card_union_le _ _
  have hcard_tot : (compressedSpine M).card ≤ 2 + (M_in.card + M_out.card) :=
    (Finset.card_le_card hsub_union).trans ((Finset.card_union_le _ _).trans (by omega))
  rw [hPS]
  omega

/-- **Compressed vertex set cardinality bound**: under the hypotheses of
`card_compressedSpine_le_two_mul_card`, the reduced vertex set
`P' = compressedSpine M ∪ (Finset.univ \ M)` satisfies
`#P' ≤ 3 * (maxChainCardMultiset P).card - 1`. -/
theorem card_compressedSpine_union_compl_le {P : Type*} [PartialOrder P] [Fintype P]
    {S : Multiset ℕ} (hS : S ≠ 0) (hpos : ∀ x ∈ S, 0 < x)
    (hPS : maxChainCardMultiset P = S) (hPcard : Fintype.card P ≤ S.sup + S.card - 1)
    {M : Finset P} (hM : M ∈ maximalChains P) (hMcard : M.card = S.sup) :
    (let _ := Classical.decEq P
     compressedSpine M ∪ (Finset.univ \ M)).card ≤ 3 * (maxChainCardMultiset P).card - 1 := by
  classical
  have hspine := card_compressedSpine_le_two_mul_card hS hpos hPS hPcard hM hMcard
  have hXcard : (Finset.univ \ M).card ≤ S.card - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ, hMcard]
    omega
  have hdisj : Disjoint (compressedSpine M) (Finset.univ \ M) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      (Finset.mem_sdiff.mp hx₂).2 (compressedSpine_subset M hx₁)
  dsimp only
  rw [Finset.card_union_of_disjoint hdisj, hPS] at *
  omega

/-- **Compressed vertex set bit-size bound**: under the hypotheses of
`card_compressedSpine_union_compl_le`, the reduced vertex set
`P' = compressedSpine M ∪ (Finset.univ \ M)` has cardinality at most
`3 * multisetBitSize S - 1`. -/
theorem card_compressedSpine_union_compl_le_three_mul_bitSize {P : Type*} [PartialOrder P]
    [Fintype P] {S : Multiset ℕ} (hS : S ≠ 0) (hpos : ∀ x ∈ S, 0 < x)
    (hPS : maxChainCardMultiset P = S) (hPcard : Fintype.card P ≤ S.sup + S.card - 1)
    {M : Finset P} (hM : M ∈ maximalChains P) (hMcard : M.card = S.sup) :
    (let _ := Classical.decEq P
     compressedSpine M ∪ (Finset.univ \ M)).card ≤ 3 * multisetBitSize S - 1 := by
  have hle := card_compressedSpine_union_compl_le hS hpos hPS hPcard hM hMcard
  have hbit := (multisetBitSize_bounds hS hpos).1
  rw [hPS] at hle
  omega

end CompressedSpine

/-! ### Compressed Weighted Acyclic Digraph -/

section CompressedDigraph

/-- Edge weight `w(u, v)` of the compressed weighted DAG associated with a spine `M : Finset P`:
`1` when `u ⋖ v`; `1 + #{z ∈ M | u < z ∧ z < v}` when `u, v ∈ compressedSpine M`, `u < v`, and
`¬ u ⋖ v`; and `0` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def compressedEdgeWeight {P : Type*} [PartialOrder P] [Fintype P]
    (M : Finset P) (u v : P) : ℕ :=
  let _ := Classical.propDecidable
  if u ⋖ v then 1
  else if u ∈ compressedSpine M ∧ v ∈ compressedSpine M ∧ u < v then
    1 + #(M.filter fun z ↦ u < z ∧ z < v)
  else 0

/-- Definitional unfolding of `compressedEdgeWeight`. -/
lemma compressedEdgeWeight_def {P : Type*} [PartialOrder P] [Fintype P]
    (M : Finset P) (u v : P) :
    compressedEdgeWeight M u v =
      (let _ := Classical.propDecidable
       if u ⋖ v then 1
       else if u ∈ compressedSpine M ∧ v ∈ compressedSpine M ∧ u < v then
         1 + #(M.filter fun z ↦ u < z ∧ z < v)
       else 0) := by
  rfl

/-- When `u ⋖ v`, `compressedEdgeWeight M u v = 1`. -/
theorem compressedEdgeWeight_of_covBy {P : Type*} [PartialOrder P] [Fintype P]
    (M : Finset P) {u v : P} (h : u ⋖ v) : compressedEdgeWeight M u v = 1 := by
  let _ := Classical.propDecidable
  rw [compressedEdgeWeight_def]
  dsimp only
  exact ite_eq_left_iff.mpr fun hncov ↦ (hncov h).elim

/-- When `u, v ∈ compressedSpine M`, `u < v`, and `¬ u ⋖ v`, `compressedEdgeWeight M u v` equals
`1 + #{z ∈ M | u < z ∧ z < v}`. -/
theorem compressedEdgeWeight_of_not_covBy {P : Type*} [PartialOrder P] [Fintype P]
    (M : Finset P) {u v : P} (hu : u ∈ compressedSpine M) (hv : v ∈ compressedSpine M)
    (hlt : u < v) (hncov : ¬ u ⋖ v) :
    compressedEdgeWeight M u v =
      1 + #(let _ := Classical.propDecidable; M.filter fun z ↦ u < z ∧ z < v) := by
  let _ := Classical.propDecidable
  rw [compressedEdgeWeight_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun hcov ↦ (hncov hcov).elim),
    ite_eq_left_iff.mpr (fun hnot ↦ (hnot ⟨hu, hv, hlt⟩).elim)]

/-- The compressed weighted digraph on `P' = compressedSpine M ∪ (Finset.univ \ M)`, having a
directed arc from `u` to `v` precisely when `0 < compressedEdgeWeight M u.1 v.1`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def compressedDigraph {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P) :
    Digraph {u : P // u ∈ (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M))}
    where
  Adj u v := 0 < compressedEdgeWeight M u.1 v.1

/-- Definitional unfolding of `compressedDigraph`. -/
lemma compressedDigraph_def {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P) :
    compressedDigraph M = ⟨fun u v ↦ 0 < compressedEdgeWeight M u.1 v.1⟩ := by
  rfl

/-- Adjacency characterization for `compressedDigraph M`. -/
@[simp, grind =]
theorem compressedDigraph_adj {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P)
    (u v : {u : P // u ∈ (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M))}) :
    (compressedDigraph M).Adj u v ↔ 0 < compressedEdgeWeight M u.1 v.1 := by
  rfl

/-- Every directed arc of `compressedDigraph M` strictly increases the underlying element in
`P`. -/
theorem lt_of_compressedDigraph_adj {P : Type*} [PartialOrder P] [Fintype P] {M : Finset P}
    {u v : {u : P // u ∈ (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M))}}
    (hadj : (compressedDigraph M).Adj u v) : u.1 < v.1 := by
  let _ := Classical.propDecidable
  rw [compressedDigraph_adj, compressedEdgeWeight_def] at hadj
  dsimp only at hadj
  split_ifs at hadj with hcov hsp
  · exact hcov.lt
  · exact hsp.2.2
  · exact (Nat.lt_irrefl 0 hadj).elim

/-- The compressed digraph `compressedDigraph M` is acyclic. -/
theorem isAcyclic_compressedDigraph {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P) :
    (compressedDigraph M).IsAcyclic := by
  have hlt : ∀ {u v :
      {u : P // u ∈ (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M))}},
      TransGen (compressedDigraph M).Adj u v → u.1 < v.1 := by
    intro u v h
    induction h with
    | single hadj => exact lt_of_compressedDigraph_adj hadj
    | tail _ hadj ih => exact ih.trans (lt_of_compressedDigraph_adj hadj)
  exact fun v hv ↦ lt_irrefl v.1 (hlt hv)

/-- For any nonempty spine `M : Finset P`, every arc `(u, v)` of `compressedDigraph M` has weight
satisfying `1 ≤ compressedEdgeWeight M u.1 v.1 ≤ M.card`. -/
theorem compressedEdgeWeight_bounds_of_adj {P : Type*} [PartialOrder P] [Fintype P]
    {M : Finset P} (hM : M.Nonempty)
    {u v : {u : P // u ∈ (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M))}}
    (hadj : (compressedDigraph M).Adj u v) :
    1 ≤ compressedEdgeWeight M u.1 v.1 ∧ compressedEdgeWeight M u.1 v.1 ≤ M.card := by
  let _ := Classical.propDecidable
  refine ⟨hadj, ?_⟩
  rw [compressedDigraph_adj] at hadj
  rw [compressedEdgeWeight_def] at hadj ⊢
  dsimp only at hadj ⊢
  split_ifs at hadj ⊢ with hcov hsp
  · exact hM.card_pos
  · have huM : u.1 ∈ M := compressedSpine_subset M hsp.1
    have hsub : M.filter (fun z ↦ u.1 < z ∧ z < v.1) ⊆ M.erase u.1 := by
      intro z hz
      obtain ⟨hzM, hlt, _⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_erase.mpr ⟨hlt.ne', hzM⟩
    have hcard : #(M.filter fun z ↦ u.1 < z ∧ z < v.1) ≤ M.card - 1 := by
      simpa only [Finset.card_erase_of_mem huM] using Finset.card_le_card hsub
    have hpos : 1 ≤ M.card := hM.card_pos
    exact (Nat.add_le_add_left hcard 1).trans_eq
      ((Nat.add_comm 1 _).trans (Nat.sub_add_cancel hpos))
  · exact (Nat.lt_irrefl 0 hadj).elim

/-- For a nonempty multiset `S` of positive integers and a spine `M : Finset P` of cardinality
`S.sup`, every arc `(u, v)` of `compressedDigraph M` has weight at most `S.sup`. -/
theorem compressedEdgeWeight_le_sup_of_adj {P : Type*} [PartialOrder P] [Fintype P]
    {S : Multiset ℕ} (hS : S ≠ 0) (hpos : ∀ x ∈ S, 0 < x)
    {M : Finset P} (hMcard : M.card = S.sup)
    {u v : {u : P // u ∈ (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M))}}
    (hadj : (compressedDigraph M).Adj u v) :
    compressedEdgeWeight M u.1 v.1 ≤ S.sup := by
  have hm_pos : 0 < S.sup := hpos S.sup (sup_mem_of_ne_zero hS)
  have hMne : M.Nonempty := Finset.card_pos.mp (hMcard ▸ hm_pos)
  exact hMcard ▸ (compressedEdgeWeight_bounds_of_adj hMne hadj).2

/-- When `M ∈ maximalChains P`, an element of `P' = compressedSpine M ∪ (Finset.univ \ M)` is
minimal in `P'` if and only if it is minimal in `P`. -/
theorem minimal_compressedVertex_iff {P : Type*} [PartialOrder P] [Fintype P]
    {M : Finset P} (hM : M ∈ maximalChains P)
    (u : {u : P // u ∈ (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M))}) :
    Minimal ⊤ u ↔ Minimal ⊤ u.1 := by
  classical
  constructor
  · intro hmin
    refine ⟨trivial, fun z _ hzu ↦ ?_⟩
    by_cases hzM : z ∈ M
    · let _ : Nonempty P := ⟨z⟩
      obtain ⟨⟨y₀, hy₀, -⟩, -⟩ := exists_isLeast_and_isGreatest_of_mem_maximalChains hM
      have hy₀P' :
          y₀ ∈ (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M)) :=
        Finset.mem_union_left _ (mem_compressedSpine_iff.mpr ⟨hy₀.1, .inl hy₀⟩)
      have hy₀_le_u :
          (⟨y₀, hy₀P'⟩ :
            {u : P // u ∈ (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M))}) ≤
            u :=
        (hy₀.2 hzM).trans hzu
      have hu_le_y₀ : u.1 ≤ y₀ := hmin.le_of_le trivial hy₀_le_u
      exact hu_le_y₀.trans (hy₀.2 hzM)
    · have hzP' :
          z ∈ (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M)) :=
        Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzM⟩)
      exact hmin.le_of_le trivial (show (⟨z, hzP'⟩ : _) ≤ u from hzu)
  · intro hmin
    exact ⟨trivial, fun w _ hwu ↦ hmin.le_of_le trivial hwu⟩

/-- When `M ∈ maximalChains P`, an element of `P' = compressedSpine M ∪ (Finset.univ \ M)` is
maximal in `P'` if and only if it is maximal in `P`. -/
theorem maximal_compressedVertex_iff {P : Type*} [PartialOrder P] [Fintype P]
    {M : Finset P} (hM : M ∈ maximalChains P)
    (u : {u : P // u ∈ (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M))}) :
    Maximal ⊤ u ↔ Maximal ⊤ u.1 := by
  classical
  constructor
  · intro hmax
    refine ⟨trivial, fun z _ huz ↦ ?_⟩
    by_cases hzM : z ∈ M
    · let _ : Nonempty P := ⟨z⟩
      obtain ⟨-, ⟨y₁, hy₁, -⟩⟩ := exists_isLeast_and_isGreatest_of_mem_maximalChains hM
      have hy₁P' :
          y₁ ∈ (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M)) :=
        Finset.mem_union_left _ (mem_compressedSpine_iff.mpr ⟨hy₁.1, .inr (.inl hy₁)⟩)
      have hu_le_y₁ :
          u ≤ (⟨y₁, hy₁P'⟩ :
            {u : P // u ∈ (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M))}) :=
        huz.trans (hy₁.2 hzM)
      have hy₁_le_u : y₁ ≤ u.1 := hmax.le_of_ge trivial hu_le_y₁
      exact (hy₁.2 hzM).trans hy₁_le_u
    · have hzP' :
          z ∈ (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M)) :=
        Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzM⟩)
      exact hmax.le_of_ge trivial (show u ≤ (⟨z, hzP'⟩ : _) from huz)
  · intro hmax
    exact ⟨trivial, fun w _ huw ↦ hmax.le_of_ge trivial huw⟩

end CompressedDigraph

end Papers.arxiv_2305_17541
