module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Emamy-K., Gustavo A. Melendez Rios,
   "ST-Distributive and ST-Modular Lattices", arXiv:2312.03098 (v1),
   https://arxiv.org/abs/2312.03098. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2312_03098.MnnClassification

/-!
# Disjointness and Exact Enumeration of Maximal $ST$-Pairs of $\mathbf{M}_{n,n}$

This module proves pairwise disjointness of the five constrained maximal $ST$-pair types of
$\mathbf{M}_{n,n}$ (`n ≥ 3`) and establishes the exact per-type and total counts matching Tables
2–4 and Corollary 1 of M. R. Emamy-K. and Gustavo A. Meléndez Ríos, *"ST-distributive and
ST-modular Lattices"* (`arXiv:2312.03098v1`), under standard Lean axioms.

## Main declarations

- `types_pairwise_disjoint_mnn`: pairwise disjointness of `IsType1TChain`, `IsType2SLink`,
  `IsType3STwoLinks`, `IsType4SLevel`, and `IsType5SLevelMinusLink` for `3 ≤ n`.
- `type1Finset`, `type2Finset`, `type3Finset`, `type4Finset`, `type5Finset`: explicit `Finset`
  enumerations of the five types.
- `card_type1Finset`, `card_type2Finset`, `card_type3Finset`, `card_type4Finset`,
  `card_type5Finset`: exact per-type counts `4 * n - 1`, `2 * n - 2`,
  `n ^ 2 - 2 * n + 1` (`= (n - 1) ^ 2`), `2 * n - 2`, and `2 * n - 2`.
- `card_stSearchAlgo_mnn`, `natCard_constrainedMaximalSTPair_mnn`, `card_stSearchAlgo_mnn3`,
  `card_stSearchAlgo_mnn4`: total count `n ^ 2 + 8 * n - 6`, yielding `27` for `Mnn 3` and `42` for
  `Mnn 4`.

## Source correspondence

In `ST-distr_and_ST-mod_paper_v3.tex` (`arXiv:2312.03098v1`):
- Subsection 2.5: Tables 2–4 and Corollary 1 (lines 1051–1095): `types_pairwise_disjoint_mnn`,
  `card_type1Finset`, `card_type2Finset`, `card_type3Finset`, `card_type4Finset`,
  `card_type5Finset`, `card_stSearchAlgo_mnn`, `natCard_constrainedMaximalSTPair_mnn`,
  `card_stSearchAlgo_mnn3`, `card_stSearchAlgo_mnn4`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_03098

private theorem a_not_mem_levelB {n : ℕ} (i : Fin n) : (.a i : Mnn n) ∉ levelB n := by
  rintro ⟨j, hj⟩; cases hj

private theorem b_not_mem_levelA {n : ℕ} (j : Fin n) : (.b j : Mnn n) ∉ levelA n := by
  rintro ⟨i, hi⟩; cases hi

private theorem card_levelA (n : ℕ) : (Finset.univ.image Mnn.a : Finset (Mnn n)).card = n := by
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Mnn.a.inj h), Finset.card_fin]

private theorem card_levelB (n : ℕ) : (Finset.univ.image Mnn.b : Finset (Mnn n)).card = n := by
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Mnn.b.inj h), Finset.card_fin]

private theorem coe_image_a (n : ℕ) :
    ((Finset.univ.image Mnn.a : Finset (Mnn n)) : Set (Mnn n)) = levelA n := by
  ext x; simp

private theorem coe_image_b (n : ℕ) :
    ((Finset.univ.image Mnn.b : Finset (Mnn n)) : Set (Mnn n)) = levelB n := by
  ext x; simp

private theorem card_nonIdentityFinset_mnn (n : ℕ) :
    (nonIdentityFinset (Mnn n)).card = 2 * n := by
  have hdisj : Disjoint (Finset.univ.image Mnn.a : Finset (Mnn n)) (Finset.univ.image Mnn.b) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, h⟩; cases h
  have heq : nonIdentityFinset (Mnn n) =
      (Finset.univ.image Mnn.a) ∪ (Finset.univ.image Mnn.b) := by
    rw [← Finset.coe_inj, Finset.coe_union, coe_nonIdentityFinset, coe_image_a, coe_image_b,
      nonIdentityElems_mnn_eq]
  rw [heq, Finset.card_union_of_disjoint hdisj, card_levelA, card_levelB]; omega

private theorem not_isChain_pair_A {n : ℕ} {i₁ i₂ : Fin n} (h : i₁ ≠ i₂) :
    ¬ IsChain (· ≤ ·) ({(.a i₁ : Mnn n), .a i₂} : Set (Mnn n)) := fun hc ↦
  (hc (Or.inl rfl) (Or.inr rfl) (fun heq ↦ h (Mnn.a.inj heq))).elim
    (fun hle ↦ h (Mnn.a_le_a.mp hle)) (fun hle ↦ h.symm (Mnn.a_le_a.mp hle))

private theorem not_isChain_pair_B {n : ℕ} {j₁ j₂ : Fin n} (h : j₁ ≠ j₂) :
    ¬ IsChain (· ≤ ·) ({(.b j₁ : Mnn n), .b j₂} : Set (Mnn n)) := fun hc ↦
  (hc (Or.inl rfl) (Or.inr rfl) (fun heq ↦ h (Mnn.b.inj heq))).elim
    (fun hle ↦ h (Mnn.b_le_b.mp hle)) (fun hle ↦ h.symm (Mnn.b_le_b.mp hle))

private theorem s_card_profile {n : ℕ} (hn : 3 ≤ n) {S T : Set (Mnn n)} :
    (IsType2SLink S T → S.ncard = 1 ∧ 2 < T.ncard) ∧
      (IsType3STwoLinks S T → S.ncard = 2 ∧ T.ncard = 2 ∧ ¬ IsChain (· ≤ ·) T) ∧
      (IsType4SLevel S T → S.ncard = n ∧ T.ncard = 2 ∧ ¬ IsChain (· ≤ ·) T) ∧
      (IsType5SLevelMinusLink S T → S.ncard = n - 1 ∧ T.ncard = 3 ∧ ¬ IsChain (· ≤ ·) T) := by
  have ncard_levelA : (levelA n).ncard = n := by
    rw [← coe_image_a, Set.ncard_coe_finset, card_levelA]
  have ncard_levelB : (levelB n).ncard = n := by
    rw [← coe_image_b, Set.ncard_coe_finset, card_levelB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (⟨i, l, _, _, rfl, rfl⟩ | ⟨j, l, _, _, rfl, rfl⟩)
    · refine ⟨Set.ncard_singleton _, ?_⟩
      rw [Set.ncard_union_eq (Set.disjoint_singleton_right.mpr (a_not_mem_levelB i)),
        ncard_levelB, Set.ncard_singleton]; omega
    · refine ⟨Set.ncard_singleton _, ?_⟩
      rw [Set.ncard_union_eq (Set.disjoint_singleton_right.mpr (b_not_mem_levelA j)),
        ncard_levelA, Set.ncard_singleton]; omega
  · rintro ⟨i, l₁, j, l₂, hil₁, hl₁, hjl₂, hl₂, rfl, rfl⟩
    refine ⟨Set.ncard_pair (Mnn.a_ne_b l₁ l₂), Set.ncard_pair (Mnn.a_ne_b i j), fun hc ↦ ?_⟩
    rcases hc (Or.inl rfl) (Or.inr rfl) (Mnn.a_ne_b i j) with hle | hle
    · rcases Mnn.a_le_b.mp hle with h | h
      · exact hil₁ (Fin.ext (by omega))
      · exact hjl₂ (Fin.ext (by omega))
    · exact Mnn.not_b_le_a j i hle
  · rintro (⟨i, l, hil, _, rfl, rfl⟩ | ⟨j, l, hjl, _, rfl, rfl⟩)
    · exact ⟨ncard_levelB, Set.ncard_pair (fun h ↦ hil (Mnn.a.inj h)), not_isChain_pair_A hil⟩
    · exact ⟨ncard_levelA, Set.ncard_pair (fun h ↦ hjl.symm (Mnn.b.inj h)),
        not_isChain_pair_B hjl.symm⟩
  · rintro (⟨i, l₁, l₂, hil₁, _, _, rfl, rfl⟩ | ⟨j, l₁, l₂, hjl₂, _, _, rfl, rfl⟩)
    · have hs : (levelB n \ {.b l₂}).ncard = n - 1 := by
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (⟨l₂, rfl⟩ : (.b l₂ : Mnn n) ∈ levelB n)),
          ncard_levelB, Set.ncard_singleton]
      have ht : ({(.a i : Mnn n), .a l₁, .b l₂} : Set (Mnn n)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hil₁, Mnn.a_ne_b]),
          Set.ncard_pair (Mnn.a_ne_b l₁ l₂)]
      exact ⟨hs, ht, fun hc ↦ not_isChain_pair_A hil₁ (hc.mono (by rintro _ (rfl | rfl) <;> simp))⟩
    · have hs : (levelA n \ {.a l₁}).ncard = n - 1 := by
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (⟨l₁, rfl⟩ : (.a l₁ : Mnn n) ∈ levelA n)),
          ncard_levelA, Set.ncard_singleton]
      have ht : ({(.a l₁ : Mnn n), .b l₂, .b j} : Set (Mnn n)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [Mnn.a_ne_b]),
          Set.ncard_pair (fun h ↦ hjl₂.symm (Mnn.b.inj h))]
      exact ⟨hs, ht,
        fun hc ↦ not_isChain_pair_B hjl₂.symm (hc.mono (by rintro _ (rfl | rfl) <;> simp))⟩

private theorem type1_ncard_S_ge {n : ℕ} (hn : 3 ≤ n) {S T : Set (Mnn n)}
    (h : IsType1TChain S T) : 2 * n - 2 ≤ S.ncard ∧ IsChain (· ≤ ·) T := by
  have hn1 : 1 ≤ n := by omega
  have hT := (isType1TChain_iff_table4 hn1).mp h
  refine ⟨?_, h.2.2.1⟩
  have hT_le2 : T.ncard ≤ 2 := by
    rcases hT.2 with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [Set.ncard_singleton]; omega
    · rw [Set.ncard_singleton]; omega
    · have hB : linkB hn1 = .b ⟨0, hn1⟩ := rfl
      rw [hB, Set.ncard_pair (Mnn.a_ne_b i _)]
    · have hA : linkA hn1 = .a ⟨n - 1, by omega⟩ := rfl
      rw [hA, Set.ncard_pair (Mnn.a_ne_b _ j)]
  have hni : (nonIdentityElems : Set (Mnn n)).ncard = 2 * n := by
    rw [← coe_nonIdentityFinset, Set.ncard_coe_finset, card_nonIdentityFinset_mnn]
  have hdiff : (nonIdentityElems : Set (Mnn n)).ncard - T.ncard ≤
      (nonIdentityElems \ T).ncard := by
    rw [Set.ncard_sdiff h.1, hni]
  rw [hT.1]; omega

/-- Pairwise disjointness of the five constrained maximal $ST$-pair types on `Mnn n` for `3 ≤ n`. -/
theorem types_pairwise_disjoint_mnn {n : ℕ} (hn : 3 ≤ n) {S T : Set (Mnn n)} :
    ¬ (IsType1TChain S T ∧ IsType2SLink S T) ∧
      ¬ (IsType1TChain S T ∧ IsType3STwoLinks S T) ∧
      ¬ (IsType1TChain S T ∧ IsType4SLevel S T) ∧
      ¬ (IsType1TChain S T ∧ IsType5SLevelMinusLink S T) ∧
      ¬ (IsType2SLink S T ∧ IsType3STwoLinks S T) ∧
      ¬ (IsType2SLink S T ∧ IsType4SLevel S T) ∧
      ¬ (IsType2SLink S T ∧ IsType5SLevelMinusLink S T) ∧
      ¬ (IsType3STwoLinks S T ∧ IsType4SLevel S T) ∧
      ¬ (IsType3STwoLinks S T ∧ IsType5SLevelMinusLink S T) ∧
      ¬ (IsType4SLevel S T ∧ IsType5SLevelMinusLink S T) := by
  have hprof := s_card_profile hn (S := S) (T := T)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩; have := (type1_ncard_S_ge hn h1).1; have := (hprof.1 h2).1; omega
  · rintro ⟨h1, h3⟩; exact (hprof.2.1 h3).2.2 (type1_ncard_S_ge hn h1).2
  · rintro ⟨h1, h4⟩; exact (hprof.2.2.1 h4).2.2 (type1_ncard_S_ge hn h1).2
  · rintro ⟨h1, h5⟩; exact (hprof.2.2.2 h5).2.2 (type1_ncard_S_ge hn h1).2
  · rintro ⟨h2, h3⟩; have := (hprof.1 h2).1; have := (hprof.2.1 h3).1; omega
  · rintro ⟨h2, h4⟩; have := (hprof.1 h2).1; have := (hprof.2.2.1 h4).1; omega
  · rintro ⟨h2, h5⟩; have := (hprof.1 h2).1; have := (hprof.2.2.2 h5).1; omega
  · rintro ⟨h3, h4⟩; have := (hprof.2.1 h3).1; have := (hprof.2.2.1 h4).1; omega
  · rintro ⟨h3, h5⟩; have := (hprof.2.1 h3).2.1; have := (hprof.2.2.2 h5).2.1; omega
  · rintro ⟨h4, h5⟩; have := (hprof.2.2.1 h4).1; have := (hprof.2.2.2 h5).1; omega

/-- Finite carrier of `levelA n` as a `Finset (Mnn n)`. -/
def finsetLevelA (n : ℕ) : Finset (Mnn n) := Finset.univ.image Mnn.a

/-- Finite carrier of `levelB n` as a `Finset (Mnn n)`. -/
def finsetLevelB (n : ℕ) : Finset (Mnn n) := Finset.univ.image Mnn.b

private theorem coe_finsetLevelA (n : ℕ) : (finsetLevelA n : Set (Mnn n)) = levelA n :=
  coe_image_a n

private theorem coe_finsetLevelB (n : ℕ) : (finsetLevelB n : Set (Mnn n)) = levelB n :=
  coe_image_b n

/-- Explicit `Finset` of all Type 1 (`T-chain`) constrained maximal $ST$-pairs of `Mnn n` for
`1 ≤ n`. -/
def type1Finset {n : ℕ} (hn : 1 ≤ n) : Finset (Finset (Mnn n) × Finset (Mnn n)) :=
  let ni := nonIdentityFinset (Mnn n)
  let mkPair := fun T : Finset (Mnn n) ↦ (ni \ T, T)
  let s1 := (Finset.univ : Finset (Fin n)).image fun i ↦ mkPair {Mnn.a i}
  let s2 := (Finset.univ : Finset (Fin n)).image fun j ↦ mkPair {Mnn.b j}
  let s3 := (Finset.univ : Finset (Fin n)).image fun i ↦ mkPair {Mnn.a i, linkB hn}
  let s4 := ((Finset.univ : Finset (Fin n)).filter fun j ↦ j.val ≠ 0).image
    fun j ↦ mkPair {linkA hn, Mnn.b j}
  s1 ∪ s2 ∪ s3 ∪ s4

/-- Explicit `Finset` of all Type 2 (`S-link`) constrained maximal $ST$-pairs of `Mnn n` for
`1 ≤ n`. -/
def type2Finset {n : ℕ} (hn : 1 ≤ n) : Finset (Finset (Mnn n) × Finset (Mnn n)) :=
  let lA : Fin n := ⟨n - 1, by omega⟩
  let lB : Fin n := ⟨0, hn⟩
  let sA := ((Finset.univ : Finset (Fin n)).filter fun i ↦ i ≠ lA).image
    fun i ↦ ({Mnn.a lA}, finsetLevelB n ∪ {Mnn.a i})
  let sB := ((Finset.univ : Finset (Fin n)).filter fun j ↦ j ≠ lB).image
    fun j ↦ ({Mnn.b lB}, finsetLevelA n ∪ {Mnn.b j})
  sA ∪ sB

/-- Explicit `Finset` of all Type 3 (`S-2-links`) constrained maximal $ST$-pairs of `Mnn n` for
`1 ≤ n`. -/
def type3Finset {n : ℕ} (hn : 1 ≤ n) : Finset (Finset (Mnn n) × Finset (Mnn n)) :=
  let lA : Fin n := ⟨n - 1, by omega⟩
  let lB : Fin n := ⟨0, hn⟩
  (((Finset.univ : Finset (Fin n)).filter fun i ↦ i ≠ lA) ×ˢ
      ((Finset.univ : Finset (Fin n)).filter fun j ↦ j ≠ lB)).image
    fun p ↦ ({Mnn.a lA, Mnn.b lB}, {Mnn.a p.1, Mnn.b p.2})

/-- Explicit `Finset` of all Type 4 (`S-level`) constrained maximal $ST$-pairs of `Mnn n` for
`1 ≤ n`. -/
def type4Finset {n : ℕ} (hn : 1 ≤ n) : Finset (Finset (Mnn n) × Finset (Mnn n)) :=
  let lA : Fin n := ⟨n - 1, by omega⟩
  let lB : Fin n := ⟨0, hn⟩
  let sA := ((Finset.univ : Finset (Fin n)).filter fun i ↦ i ≠ lA).image
    fun i ↦ (finsetLevelB n, {Mnn.a i, Mnn.a lA})
  let sB := ((Finset.univ : Finset (Fin n)).filter fun j ↦ j ≠ lB).image
    fun j ↦ (finsetLevelA n, {Mnn.b lB, Mnn.b j})
  sA ∪ sB

/-- Explicit `Finset` of all Type 5 (`S-level-minus-link`) constrained maximal $ST$-pairs of
`Mnn n` for `1 ≤ n`. -/
def type5Finset {n : ℕ} (hn : 1 ≤ n) : Finset (Finset (Mnn n) × Finset (Mnn n)) :=
  let lA : Fin n := ⟨n - 1, by omega⟩
  let lB : Fin n := ⟨0, hn⟩
  let sA := ((Finset.univ : Finset (Fin n)).filter fun i ↦ i ≠ lA).image
    fun i ↦ (finsetLevelB n \ {Mnn.b lB}, {Mnn.a i, Mnn.a lA, Mnn.b lB})
  let sB := ((Finset.univ : Finset (Fin n)).filter fun j ↦ j ≠ lB).image
    fun j ↦ (finsetLevelA n \ {Mnn.a lA}, {Mnn.a lA, Mnn.b lB, Mnn.b j})
  sA ∪ sB

private theorem mem_type1Finset_iff {n : ℕ} (hn : 1 ≤ n) (p : Finset (Mnn n) × Finset (Mnn n)) :
    p ∈ type1Finset hn ↔ IsType1TChain (p.1 : Set (Mnn n)) (p.2 : Set (Mnn n)) := by
  rw [isType1TChain_iff_table4 hn]
  simp only [type1Finset, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | ⟨j, _, rfl⟩)
    · exact ⟨by simp, Or.inl ⟨i, by simp⟩⟩
    · exact ⟨by simp, Or.inr (Or.inl ⟨j, by simp⟩)⟩
    · exact ⟨by simp, Or.inr (Or.inr (Or.inl ⟨i, by simp⟩))⟩
    · exact ⟨by simp, Or.inr (Or.inr (Or.inr ⟨j, by simp⟩))⟩
  · rintro ⟨hS, ⟨i, hT⟩ | ⟨j, hT⟩ | ⟨i, hT⟩ | ⟨j, hT⟩⟩
    · have hT' : p.2 = {Mnn.a i} := by rw [← Finset.coe_inj]; simpa using hT
      have hS' : p.1 = nonIdentityFinset (Mnn n) \ p.2 := by
        rw [← Finset.coe_inj]; simpa using hS
      exact Or.inl (Or.inl (Or.inl ⟨i, Prod.ext (by rw [hS', hT']) hT'.symm⟩))
    · have hT' : p.2 = {Mnn.b j} := by rw [← Finset.coe_inj]; simpa using hT
      have hS' : p.1 = nonIdentityFinset (Mnn n) \ p.2 := by
        rw [← Finset.coe_inj]; simpa using hS
      exact Or.inl (Or.inl (Or.inr ⟨j, Prod.ext (by rw [hS', hT']) hT'.symm⟩))
    · have hT' : p.2 = {Mnn.a i, linkB hn} := by rw [← Finset.coe_inj]; simpa using hT
      have hS' : p.1 = nonIdentityFinset (Mnn n) \ p.2 := by
        rw [← Finset.coe_inj]; simpa using hS
      exact Or.inl (Or.inr ⟨i, Prod.ext (by rw [hS', hT']) hT'.symm⟩)
    · by_cases hj0 : j.val = 0
      · have hj' : j = ⟨0, hn⟩ := Fin.ext hj0
        have hA : linkA hn = Mnn.a ⟨n - 1, by omega⟩ := rfl
        have hB : linkB hn = Mnn.b ⟨0, hn⟩ := rfl
        have hT' : p.2 = {Mnn.a ⟨n - 1, by omega⟩, linkB hn} := by
          rw [← Finset.coe_inj]; simpa [hj', hA, hB] using hT
        have hS' : p.1 = nonIdentityFinset (Mnn n) \ p.2 := by
          rw [← Finset.coe_inj]; simpa using hS
        exact Or.inl (Or.inr ⟨⟨n - 1, by omega⟩, Prod.ext (by rw [hS', hT']) hT'.symm⟩)
      · have hT' : p.2 = {linkA hn, Mnn.b j} := by rw [← Finset.coe_inj]; simpa using hT
        have hS' : p.1 = nonIdentityFinset (Mnn n) \ p.2 := by
          rw [← Finset.coe_inj]; simpa using hS
        exact Or.inr ⟨j, hj0, Prod.ext (by rw [hS', hT']) hT'.symm⟩

private theorem mem_type2Finset_iff {n : ℕ} (hn : 1 ≤ n) (p : Finset (Mnn n) × Finset (Mnn n)) :
    p ∈ type2Finset hn ↔ IsType2SLink (p.1 : Set (Mnn n)) (p.2 : Set (Mnn n)) := by
  simp only [type2Finset, isType2SLink_iff, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i, hil, rfl⟩ | ⟨j, hjl, rfl⟩)
    · exact Or.inl ⟨i, ⟨n - 1, by omega⟩, hil, by dsimp; omega, by simp,
        by simp [coe_finsetLevelB]⟩
    · exact Or.inr ⟨j, ⟨0, hn⟩, hjl, rfl, by simp, by simp [coe_finsetLevelA]⟩
  · rintro (⟨i, l, hil, hl, hS, hT⟩ | ⟨j, l, hjl, hl, hS, hT⟩)
    · have hl_eq : l = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      refine Or.inl ⟨i, by simpa [hl_eq] using hil, Prod.ext
        (by rw [← Finset.coe_inj]; simpa [hl_eq] using hS.symm)
        (by rw [← Finset.coe_inj]; simpa [coe_finsetLevelB] using hT.symm)⟩
    · have hl_eq : l = ⟨0, hn⟩ := Fin.ext hl
      refine Or.inr ⟨j, by simpa [hl_eq] using hjl, Prod.ext
        (by rw [← Finset.coe_inj]; simpa [hl_eq] using hS.symm)
        (by rw [← Finset.coe_inj]; simpa [coe_finsetLevelA] using hT.symm)⟩

private theorem mem_type3Finset_iff {n : ℕ} (hn : 1 ≤ n) (p : Finset (Mnn n) × Finset (Mnn n)) :
    p ∈ type3Finset hn ↔ IsType3STwoLinks (p.1 : Set (Mnn n)) (p.2 : Set (Mnn n)) := by
  simp only [type3Finset, isType3STwoLinks_iff, Finset.mem_image, Finset.mem_product,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨hil, hjl⟩, rfl⟩
    exact ⟨i, ⟨n - 1, by omega⟩, j, ⟨0, hn⟩, hil, by dsimp; omega, hjl, rfl,
      by simp, by simp⟩
  · rintro ⟨i, l₁, j, l₂, hil₁, hl₁, hjl₂, hl₂, hS, hT⟩
    have hl₁_eq : l₁ = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hl₂_eq : l₂ = ⟨0, hn⟩ := Fin.ext hl₂
    refine ⟨(i, j), ⟨by simpa [hl₁_eq] using hil₁, by simpa [hl₂_eq] using hjl₂⟩,
      Prod.ext (by rw [← Finset.coe_inj]; simpa [hl₁_eq, hl₂_eq] using hS.symm)
        (by rw [← Finset.coe_inj]; simpa using hT.symm)⟩

private theorem mem_type4Finset_iff {n : ℕ} (hn : 1 ≤ n) (p : Finset (Mnn n) × Finset (Mnn n)) :
    p ∈ type4Finset hn ↔ IsType4SLevel (p.1 : Set (Mnn n)) (p.2 : Set (Mnn n)) := by
  simp only [type4Finset, isType4SLevel_iff, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i, hil, rfl⟩ | ⟨j, hjl, rfl⟩)
    · exact Or.inl ⟨i, ⟨n - 1, by omega⟩, hil, by dsimp; omega, by simp [coe_finsetLevelB],
        by simp⟩
    · exact Or.inr ⟨j, ⟨0, hn⟩, hjl, rfl, by simp [coe_finsetLevelA], by simp⟩
  · rintro (⟨i, l, hil, hl, hS, hT⟩ | ⟨j, l, hjl, hl, hS, hT⟩)
    · have hl_eq : l = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      refine Or.inl ⟨i, by simpa [hl_eq] using hil, Prod.ext
        (by rw [← Finset.coe_inj, coe_finsetLevelB]; simpa using hS.symm)
        (by rw [← Finset.coe_inj]; simpa [hl_eq] using hT.symm)⟩
    · have hl_eq : l = ⟨0, hn⟩ := Fin.ext hl
      refine Or.inr ⟨j, by simpa [hl_eq] using hjl, Prod.ext
        (by rw [← Finset.coe_inj, coe_finsetLevelA]; simpa using hS.symm)
        (by rw [← Finset.coe_inj]; simpa [hl_eq] using hT.symm)⟩

private theorem mem_type5Finset_iff {n : ℕ} (hn : 1 ≤ n) (p : Finset (Mnn n) × Finset (Mnn n)) :
    p ∈ type5Finset hn ↔ IsType5SLevelMinusLink (p.1 : Set (Mnn n)) (p.2 : Set (Mnn n)) := by
  simp only [type5Finset, isType5SLevelMinusLink_iff, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i, hil, rfl⟩ | ⟨j, hjl, rfl⟩)
    · exact Or.inl ⟨i, ⟨n - 1, by omega⟩, ⟨0, hn⟩, hil, by dsimp; omega, rfl,
        by simp [coe_finsetLevelB], by simp⟩
    · exact Or.inr ⟨j, ⟨n - 1, by omega⟩, ⟨0, hn⟩, hjl, by dsimp; omega, rfl,
        by simp [coe_finsetLevelA], by simp⟩
  · rintro (⟨i, l₁, l₂, hil₁, hl₁, hl₂, hS, hT⟩ | ⟨j, l₁, l₂, hjl₂, hl₁, hl₂, hS, hT⟩)
    · have hl₁_eq : l₁ = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hl₂_eq : l₂ = ⟨0, hn⟩ := Fin.ext hl₂
      refine Or.inl ⟨i, by simpa [hl₁_eq] using hil₁, Prod.ext
        (by rw [← Finset.coe_inj]; simp [coe_finsetLevelB]; simpa [hl₂_eq] using hS.symm)
        (by rw [← Finset.coe_inj]; simpa [hl₁_eq, hl₂_eq] using hT.symm)⟩
    · have hl₁_eq : l₁ = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hl₂_eq : l₂ = ⟨0, hn⟩ := Fin.ext hl₂
      refine Or.inr ⟨j, by simpa [hl₂_eq] using hjl₂, Prod.ext
        (by rw [← Finset.coe_inj]; simp [coe_finsetLevelA]; simpa [hl₁_eq] using hS.symm)
        (by rw [← Finset.coe_inj]; simpa [hl₁_eq, hl₂_eq] using hT.symm)⟩

private theorem card_filter_ne_fin {n : ℕ} (c : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter fun x ↦ x ≠ c).card = n - 1 := by
  have heq : (Finset.univ : Finset (Fin n)).filter (fun x ↦ x ≠ c) = Finset.univ.erase c := by
    ext x; simp [Finset.mem_erase]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_fin]

/-- Exact count `4 * n - 1` of Type 1 (`T-chain`) constrained maximal $ST$-pairs of `Mnn n` for
`1 ≤ n`. -/
theorem card_type1Finset {n : ℕ} (hn : 1 ≤ n) : (type1Finset hn).card = 4 * n - 1 := by
  dsimp only [type1Finset]
  let f1 : Fin n → Finset (Mnn n) × Finset (Mnn n) :=
    fun i ↦ (nonIdentityFinset (Mnn n) \ {Mnn.a i}, {Mnn.a i})
  let f2 : Fin n → Finset (Mnn n) × Finset (Mnn n) :=
    fun j ↦ (nonIdentityFinset (Mnn n) \ {Mnn.b j}, {Mnn.b j})
  let f3 : Fin n → Finset (Mnn n) × Finset (Mnn n) :=
    fun i ↦ (nonIdentityFinset (Mnn n) \ {Mnn.a i, linkB hn}, {Mnn.a i, linkB hn})
  let f4 : Fin n → Finset (Mnn n) × Finset (Mnn n) :=
    fun j ↦ (nonIdentityFinset (Mnn n) \ {linkA hn, Mnn.b j}, {linkA hn, Mnn.b j})
  have inj1 : Function.Injective f1 := fun i₁ i₂ h ↦ by
    have hs : {Mnn.a i₁} = ({Mnn.a i₂} : Finset (Mnn n)) := congr_arg Prod.snd h
    exact Mnn.a.inj (Finset.singleton_injective hs)
  have inj2 : Function.Injective f2 := fun j₁ j₂ h ↦ by
    have hs : {Mnn.b j₁} = ({Mnn.b j₂} : Finset (Mnn n)) := congr_arg Prod.snd h
    exact Mnn.b.inj (Finset.singleton_injective hs)
  have inj3 : Function.Injective f3 := fun i₁ i₂ h ↦ by
    have hs : {Mnn.a i₁, linkB hn} = ({Mnn.a i₂, linkB hn} : Finset (Mnn n)) :=
      congr_arg Prod.snd h
    have hm : Mnn.a i₁ ∈ ({Mnn.a i₂, linkB hn} : Finset (Mnn n)) :=
      hs ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hm with ha | hb
    · exact Mnn.a.inj ha
    · rw [Finset.mem_singleton] at hb; cases hb
  have inj4 : Function.Injective f4 := fun j₁ j₂ h ↦ by
    have hs : {linkA hn, Mnn.b j₁} = ({linkA hn, Mnn.b j₂} : Finset (Mnn n)) :=
      congr_arg Prod.snd h
    have hm : Mnn.b j₁ ∈ ({linkA hn, Mnn.b j₂} : Finset (Mnn n)) :=
      hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hm with ha | hb
    · cases ha
    · exact Mnn.b.inj (Finset.mem_singleton.mp hb)
  have d12 : Disjoint (Finset.univ.image f1) (Finset.univ.image f2) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, h⟩
    have hs : {Mnn.b j} = ({Mnn.a i} : Finset (Mnn n)) := congr_arg Prod.snd h
    have hm : Mnn.a i ∈ ({Mnn.b j} : Finset (Mnn n)) := hs ▸ Finset.mem_singleton_self _
    exact Mnn.a_ne_b i j (Finset.mem_singleton.mp hm)
  have d12_3 : Disjoint (Finset.univ.image f1 ∪ Finset.univ.image f2) (Finset.univ.image f3) := by
    rw [Finset.disjoint_left]; rintro _ h12 h3
    rcases Finset.mem_image.mp h3 with ⟨i, _, rfl⟩
    rcases Finset.mem_union.mp h12 with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨k, _, h⟩
      have hcard := congr_arg Finset.card (congr_arg Prod.snd h)
      change ({Mnn.a k} : Finset (Mnn n)).card =
        ({Mnn.a i, linkB hn} : Finset (Mnn n)).card at hcard
      rw [Finset.card_singleton, Finset.card_pair (by intro ha; cases ha)] at hcard; omega
    · rcases Finset.mem_image.mp h2 with ⟨j, _, h⟩
      have hcard := congr_arg Finset.card (congr_arg Prod.snd h)
      change ({Mnn.b j} : Finset (Mnn n)).card =
        ({Mnn.a i, linkB hn} : Finset (Mnn n)).card at hcard
      rw [Finset.card_singleton, Finset.card_pair (by intro ha; cases ha)] at hcard; omega
  have d123_4 : Disjoint (Finset.univ.image f1 ∪ Finset.univ.image f2 ∪ Finset.univ.image f3)
      ((Finset.univ.filter fun j : Fin n ↦ j.val ≠ 0).image f4) := by
    rw [Finset.disjoint_left]; rintro _ h123 h4
    rcases Finset.mem_image.mp h4 with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj
    rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨k, _, h⟩
        have hcard := congr_arg Finset.card (congr_arg Prod.snd h)
        change ({Mnn.a k} : Finset (Mnn n)).card =
          ({linkA hn, Mnn.b j} : Finset (Mnn n)).card at hcard
        rw [Finset.card_singleton, Finset.card_pair (by intro ha; cases ha)] at hcard; omega
      · rcases Finset.mem_image.mp h2 with ⟨k, _, h⟩
        have hcard := congr_arg Finset.card (congr_arg Prod.snd h)
        change ({Mnn.b k} : Finset (Mnn n)).card =
          ({linkA hn, Mnn.b j} : Finset (Mnn n)).card at hcard
        rw [Finset.card_singleton, Finset.card_pair (by intro ha; cases ha)] at hcard; omega
    · rcases Finset.mem_image.mp h3 with ⟨i, _, h⟩
      have hs : {Mnn.a i, linkB hn} = ({linkA hn, Mnn.b j} : Finset (Mnn n)) :=
        congr_arg Prod.snd h
      have hm : Mnn.b j ∈ ({Mnn.a i, linkB hn} : Finset (Mnn n)) :=
        hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hm with ha | hb
      · cases ha
      · exact hj.2 (congr_arg Fin.val (Mnn.b.inj (Finset.mem_singleton.mp hb)))
  have hc4 : ((Finset.univ : Finset (Fin n)).filter fun j ↦ j.val ≠ 0).card = n - 1 := by
    have heq : ((Finset.univ : Finset (Fin n)).filter fun j ↦ j.val ≠ 0) =
        Finset.univ.filter fun j ↦ j ≠ ⟨0, hn⟩ := by ext j; simp [Fin.ext_iff]
    rw [heq]; exact card_filter_ne_fin ⟨0, hn⟩
  rw [Finset.card_union_of_disjoint d123_4, Finset.card_union_of_disjoint d12_3,
    Finset.card_union_of_disjoint d12, Finset.card_image_of_injective _ inj1,
    Finset.card_image_of_injective _ inj2, Finset.card_image_of_injective _ inj3,
    Finset.card_image_of_injective _ inj4, Finset.card_fin, hc4]
  omega

/-- Exact count `2 * n - 2` of Type 2 (`S-link`) constrained maximal $ST$-pairs of `Mnn n` for
`1 ≤ n`. -/
theorem card_type2Finset {n : ℕ} (hn : 1 ≤ n) : (type2Finset hn).card = 2 * n - 2 := by
  dsimp only [type2Finset]
  let lA : Fin n := ⟨n - 1, by omega⟩
  let lB : Fin n := ⟨0, hn⟩
  let fA : Fin n → Finset (Mnn n) × Finset (Mnn n) :=
    fun i ↦ ({Mnn.a lA}, finsetLevelB n ∪ {Mnn.a i})
  let fB : Fin n → Finset (Mnn n) × Finset (Mnn n) :=
    fun j ↦ ({Mnn.b lB}, finsetLevelA n ∪ {Mnn.b j})
  have injA : Function.Injective fA := fun i₁ i₂ h ↦ by
    have ht : finsetLevelB n ∪ {Mnn.a i₁} = finsetLevelB n ∪ {Mnn.a i₂} := congr_arg Prod.snd h
    have hm : Mnn.a i₁ ∈ finsetLevelB n ∪ ({Mnn.a i₂} : Finset (Mnn n)) :=
      ht ▸ Finset.mem_union_right _ (Finset.mem_singleton_self _)
    rcases Finset.mem_union.mp hm with hB | hA
    · exfalso; rw [← Finset.mem_coe, coe_finsetLevelB] at hB; exact a_not_mem_levelB i₁ hB
    · exact Mnn.a.inj (Finset.mem_singleton.mp hA)
  have injB : Function.Injective fB := fun j₁ j₂ h ↦ by
    have ht : finsetLevelA n ∪ {Mnn.b j₁} = finsetLevelA n ∪ {Mnn.b j₂} := congr_arg Prod.snd h
    have hm : Mnn.b j₁ ∈ finsetLevelA n ∪ ({Mnn.b j₂} : Finset (Mnn n)) :=
      ht ▸ Finset.mem_union_right _ (Finset.mem_singleton_self _)
    rcases Finset.mem_union.mp hm with hA | hB
    · exfalso; rw [← Finset.mem_coe, coe_finsetLevelA] at hA; exact b_not_mem_levelA j₁ hA
    · exact Mnn.b.inj (Finset.mem_singleton.mp hB)
  have hdisj : Disjoint ((Finset.univ.filter fun i ↦ i ≠ lA).image fA)
      ((Finset.univ.filter fun j ↦ j ≠ lB).image fB) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, h⟩
    have hf : {Mnn.b lB} = ({Mnn.a lA} : Finset (Mnn n)) := congr_arg Prod.fst h
    have hm : Mnn.a lA ∈ ({Mnn.b lB} : Finset (Mnn n)) := hf ▸ Finset.mem_singleton_self _
    exact Mnn.a_ne_b lA lB (Finset.mem_singleton.mp hm)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ injA,
    Finset.card_image_of_injective _ injB, card_filter_ne_fin lA, card_filter_ne_fin lB]
  omega

/-- Exact count `(n - 1) ^ 2` (and `n ^ 2 - 2 * n + 1` for `2 ≤ n`, or `n ^ 2 + 1 - 2 * n` for
all `1 ≤ n`) of Type 3 (`S-2-links`) constrained maximal $ST$-pairs of `Mnn n` for `1 ≤ n`. -/
theorem card_type3Finset {n : ℕ} (hn : 1 ≤ n) :
    (type3Finset hn).card = n ^ 2 + 1 - 2 * n ∧ (type3Finset hn).card = (n - 1) ^ 2 := by
  dsimp only [type3Finset]
  let lA : Fin n := ⟨n - 1, by omega⟩
  let lB : Fin n := ⟨0, hn⟩
  let f : Fin n × Fin n → Finset (Mnn n) × Finset (Mnn n) :=
    fun p ↦ ({Mnn.a lA, Mnn.b lB}, {Mnn.a p.1, Mnn.b p.2})
  have inj : Function.Injective f := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ by
    have ht : {Mnn.a i₁, Mnn.b j₁} = ({Mnn.a i₂, Mnn.b j₂} : Finset (Mnn n)) :=
      congr_arg Prod.snd h
    have hm1 : Mnn.a i₁ ∈ ({Mnn.a i₂, Mnn.b j₂} : Finset (Mnn n)) :=
      ht ▸ Finset.mem_insert_self _ _
    have hm2 : Mnn.b j₁ ∈ ({Mnn.a i₂, Mnn.b j₂} : Finset (Mnn n)) :=
      ht ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hm1 with ha | hb
    · rcases Finset.mem_insert.mp hm2 with ha' | hb'
      · cases ha'
      · exact Prod.ext (Mnn.a.inj ha) (Mnn.b.inj (Finset.mem_singleton.mp hb'))
    · rw [Finset.mem_singleton] at hb; cases hb
  have hc : (type3Finset hn).card = (n - 1) ^ 2 := by
    change ((((Finset.univ : Finset (Fin n)).filter fun i ↦ i ≠ lA) ×ˢ
        ((Finset.univ : Finset (Fin n)).filter fun j ↦ j ≠ lB)).image f).card = (n - 1) ^ 2
    rw [Finset.card_image_of_injective _ inj, Finset.card_product, card_filter_ne_fin lA,
      card_filter_ne_fin lB, sq]
  refine ⟨?_, hc⟩
  change (type3Finset hn).card = n ^ 2 + 1 - 2 * n
  rw [hc]
  rcases eq_or_lt_of_le hn with rfl | hge
  · decide
  · have hm : 2 * n ≤ n * n := Nat.mul_le_mul_right n hge
    have hsq : n ^ 2 = n * n := sq n
    have hsq2 : (n - 1) ^ 2 = (n - 1) * (n - 1) := sq (n - 1)
    have hid1 : (n - 1) * (n - 1) + (n - 1) = (n - 1) * n := by
      calc (n - 1) * (n - 1) + (n - 1)
        _ = (n - 1) * ((n - 1) + 1) := by rw [Nat.mul_add_one]
        _ = (n - 1) * n := by rw [Nat.sub_add_cancel hn]
    have hid2 : (n - 1) * n + n = n * n := by
      calc (n - 1) * n + n
        _ = ((n - 1) + 1) * n := by rw [Nat.add_one_mul]
        _ = n * n := by rw [Nat.sub_add_cancel hn]
    omega

/-- Exact count `n ^ 2 - 2 * n + 1` of Type 3 (`S-2-links`) pairs for `2 ≤ n`. -/
theorem card_type3Finset_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (type3Finset (by omega : 1 ≤ n)).card = n ^ 2 - 2 * n + 1 := by
  have h := (card_type3Finset (by omega : 1 ≤ n)).1
  have hm : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
  have hsq : n ^ 2 = n * n := sq n
  omega

/-- Exact count `2 * n - 2` of Type 4 (`S-level`) constrained maximal $ST$-pairs of `Mnn n` for
`1 ≤ n`. -/
theorem card_type4Finset {n : ℕ} (hn : 1 ≤ n) : (type4Finset hn).card = 2 * n - 2 := by
  dsimp only [type4Finset]
  let lA : Fin n := ⟨n - 1, by omega⟩
  let lB : Fin n := ⟨0, hn⟩
  let sA := (Finset.univ : Finset (Fin n)).filter fun i ↦ i ≠ lA
  let sB := (Finset.univ : Finset (Fin n)).filter fun j ↦ j ≠ lB
  let fA : Fin n → Finset (Mnn n) × Finset (Mnn n) := fun i ↦ (finsetLevelB n, {Mnn.a i, Mnn.a lA})
  let fB : Fin n → Finset (Mnn n) × Finset (Mnn n) := fun j ↦ (finsetLevelA n, {Mnn.b lB, Mnn.b j})
  have injA : Set.InjOn fA (sA : Set (Fin n)) := fun i₁ hi₁ i₂ hi₂ h ↦ by
    have h₁ : i₁ ≠ lA := (Finset.mem_filter.mp hi₁).2
    have ht : {Mnn.a i₁, Mnn.a lA} = ({Mnn.a i₂, Mnn.a lA} : Finset (Mnn n)) :=
      congr_arg Prod.snd h
    have hm : Mnn.a i₁ ∈ ({Mnn.a i₂, Mnn.a lA} : Finset (Mnn n)) :=
      ht ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hm with h12 | h1l
    · exact Mnn.a.inj h12
    · exact absurd (Mnn.a.inj (Finset.mem_singleton.mp h1l)) h₁
  have injB : Set.InjOn fB (sB : Set (Fin n)) := fun j₁ hj₁ j₂ hj₂ h ↦ by
    have h₁ : j₁ ≠ lB := (Finset.mem_filter.mp hj₁).2
    have ht : {Mnn.b lB, Mnn.b j₁} = ({Mnn.b lB, Mnn.b j₂} : Finset (Mnn n)) :=
      congr_arg Prod.snd h
    have hm : Mnn.b j₁ ∈ ({Mnn.b lB, Mnn.b j₂} : Finset (Mnn n)) :=
      ht ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hm with h1l | h12
    · exact absurd (Mnn.b.inj h1l) h₁
    · exact Mnn.b.inj (Finset.mem_singleton.mp h12)
  have hdisj : Disjoint (sA.image fA) (sB.image fB) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, h⟩
    have hf : finsetLevelA n = finsetLevelB n := congr_arg Prod.fst h
    have hm : Mnn.a lA ∈ finsetLevelB n := by
      rw [← hf, ← Finset.mem_coe, coe_finsetLevelA]; exact ⟨lA, rfl⟩
    rw [← Finset.mem_coe, coe_finsetLevelB] at hm
    exact a_not_mem_levelB lA hm
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn injA,
    Finset.card_image_of_injOn injB, card_filter_ne_fin lA, card_filter_ne_fin lB]
  omega

/-- Exact count `2 * n - 2` of Type 5 (`S-level-minus-link`) constrained maximal $ST$-pairs of
`Mnn n` for `1 ≤ n`. -/
theorem card_type5Finset {n : ℕ} (hn : 1 ≤ n) : (type5Finset hn).card = 2 * n - 2 := by
  dsimp only [type5Finset]
  let lA : Fin n := ⟨n - 1, by omega⟩
  let lB : Fin n := ⟨0, hn⟩
  let sA := (Finset.univ : Finset (Fin n)).filter fun i ↦ i ≠ lA
  let sB := (Finset.univ : Finset (Fin n)).filter fun j ↦ j ≠ lB
  let fA : Fin n → Finset (Mnn n) × Finset (Mnn n) :=
    fun i ↦ (finsetLevelB n \ {Mnn.b lB}, {Mnn.a i, Mnn.a lA, Mnn.b lB})
  let fB : Fin n → Finset (Mnn n) × Finset (Mnn n) :=
    fun j ↦ (finsetLevelA n \ {Mnn.a lA}, {Mnn.a lA, Mnn.b lB, Mnn.b j})
  have injA : Set.InjOn fA (sA : Set (Fin n)) := fun i₁ hi₁ i₂ hi₂ h ↦ by
    have h₁ : i₁ ≠ lA := (Finset.mem_filter.mp hi₁).2
    have ht : {Mnn.a i₁, Mnn.a lA, Mnn.b lB} = ({Mnn.a i₂, Mnn.a lA, Mnn.b lB} : Finset (Mnn n)) :=
      congr_arg Prod.snd h
    have hm : Mnn.a i₁ ∈ ({Mnn.a i₂, Mnn.a lA, Mnn.b lB} : Finset (Mnn n)) :=
      ht ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hm with h12 | hrest
    · exact Mnn.a.inj h12
    · rcases Finset.mem_insert.mp hrest with h1l | h1b
      · exact absurd (Mnn.a.inj h1l) h₁
      · cases Finset.mem_singleton.mp h1b
  have injB : Set.InjOn fB (sB : Set (Fin n)) := fun j₁ hj₁ j₂ hj₂ h ↦ by
    have h₁ : j₁ ≠ lB := (Finset.mem_filter.mp hj₁).2
    have ht : {Mnn.a lA, Mnn.b lB, Mnn.b j₁} = ({Mnn.a lA, Mnn.b lB, Mnn.b j₂} : Finset (Mnn n)) :=
      congr_arg Prod.snd h
    have hm : Mnn.b j₁ ∈ ({Mnn.a lA, Mnn.b lB, Mnn.b j₂} : Finset (Mnn n)) :=
      ht ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases Finset.mem_insert.mp hm with h1a | hrest
    · cases h1a
    · rcases Finset.mem_insert.mp hrest with h1l | h12
      · exact absurd (Mnn.b.inj h1l) h₁
      · exact Mnn.b.inj (Finset.mem_singleton.mp h12)
  have hdisj : Disjoint (sA.image fA) (sB.image fB) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, h⟩
    have hi_ne : i ≠ lA := (Finset.mem_filter.mp hi).2
    have ht : {Mnn.a lA, Mnn.b lB, Mnn.b j} = ({Mnn.a i, Mnn.a lA, Mnn.b lB} : Finset (Mnn n)) :=
      congr_arg Prod.snd h
    have hm : Mnn.a i ∈ ({Mnn.a lA, Mnn.b lB, Mnn.b j} : Finset (Mnn n)) :=
      ht ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hm with h1a | hrest
    · exact hi_ne (Mnn.a.inj h1a)
    · rcases Finset.mem_insert.mp hrest with h1b | h1c
      · cases h1b
      · cases Finset.mem_singleton.mp h1c
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn injA,
    Finset.card_image_of_injOn injB, card_filter_ne_fin lA, card_filter_ne_fin lB]
  omega

/-- Exact count of constrained maximal $ST$-pairs returned by `stSearchAlgo (Mnn n)` for
`3 ≤ n`: `(stSearchAlgo (Mnn n)).card = n ^ 2 + 8 * n - 6`. -/
theorem card_stSearchAlgo_mnn {n : ℕ} (hn : 3 ≤ n) :
    (stSearchAlgo (Mnn n)).card = n ^ 2 + 8 * n - 6 := by
  have hn1 : 1 ≤ n := by omega
  let t1 := type1Finset hn1
  let t2 := type2Finset hn1
  let t3 := type3Finset hn1
  let t4 := type4Finset hn1
  let t5 := type5Finset hn1
  have hunion : stSearchAlgo (Mnn n) = t1 ∪ t2 ∪ t3 ∪ t4 ∪ t5 := by
    ext ⟨S, T⟩
    rw [mem_stSearchAlgo_iff, isConstrainedMaximalSTPair_mnn_iff hn]
    simp only [Finset.mem_union, t1, t2, t3, t4, t5, mem_type1Finset_iff hn1,
      mem_type2Finset_iff hn1, mem_type3Finset_iff hn1, mem_type4Finset_iff hn1,
      mem_type5Finset_iff hn1, or_assoc]
  have hp := fun {S T : Set (Mnn n)} ↦ types_pairwise_disjoint_mnn hn (S := S) (T := T)
  have d12 : Disjoint t1 t2 := Finset.disjoint_left.mpr fun p h1 h2 ↦
    hp.1 ⟨(mem_type1Finset_iff hn1 p).mp h1, (mem_type2Finset_iff hn1 p).mp h2⟩
  have d12_3 : Disjoint (t1 ∪ t2) t3 := Finset.disjoint_left.mpr fun p h12 h3 ↦ by
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact hp.2.1 ⟨(mem_type1Finset_iff hn1 p).mp h1, (mem_type3Finset_iff hn1 p).mp h3⟩
    · exact hp.2.2.2.2.1 ⟨(mem_type2Finset_iff hn1 p).mp h2, (mem_type3Finset_iff hn1 p).mp h3⟩
  have d123_4 : Disjoint (t1 ∪ t2 ∪ t3) t4 := Finset.disjoint_left.mpr fun p h123 h4 ↦ by
    rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hp.2.2.1 ⟨(mem_type1Finset_iff hn1 p).mp h1, (mem_type4Finset_iff hn1 p).mp h4⟩
      · exact hp.2.2.2.2.2.1 ⟨(mem_type2Finset_iff hn1 p).mp h2,
          (mem_type4Finset_iff hn1 p).mp h4⟩
    · exact hp.2.2.2.2.2.2.2.1 ⟨(mem_type3Finset_iff hn1 p).mp h3,
        (mem_type4Finset_iff hn1 p).mp h4⟩
  have d1234_5 : Disjoint (t1 ∪ t2 ∪ t3 ∪ t4) t5 := Finset.disjoint_left.mpr fun p h1234 h5 ↦ by
    rcases Finset.mem_union.mp h1234 with h123 | h4
    · rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact hp.2.2.2.1 ⟨(mem_type1Finset_iff hn1 p).mp h1,
            (mem_type5Finset_iff hn1 p).mp h5⟩
        · exact hp.2.2.2.2.2.2.1 ⟨(mem_type2Finset_iff hn1 p).mp h2,
            (mem_type5Finset_iff hn1 p).mp h5⟩
      · exact hp.2.2.2.2.2.2.2.2.1 ⟨(mem_type3Finset_iff hn1 p).mp h3,
          (mem_type5Finset_iff hn1 p).mp h5⟩
    · exact hp.2.2.2.2.2.2.2.2.2 ⟨(mem_type4Finset_iff hn1 p).mp h4,
        (mem_type5Finset_iff hn1 p).mp h5⟩
  rw [hunion, Finset.card_union_of_disjoint d1234_5, Finset.card_union_of_disjoint d123_4,
    Finset.card_union_of_disjoint d12_3, Finset.card_union_of_disjoint d12,
    card_type1Finset hn1, card_type2Finset hn1, card_type3Finset_of_two_le (by omega),
    card_type4Finset hn1, card_type5Finset hn1]
  have hsq : 2 * n ≤ n ^ 2 := by
    have : 2 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    simpa [sq] using this
  have h6 : 6 ≤ n ^ 2 + 8 * n := by omega
  omega

/-- Set-level cardinality of `{p : Set (Mnn n) × Set (Mnn n) | IsConstrainedMaximalSTPair p.1 p.2}`
equals `n ^ 2 + 8 * n - 6` for `3 ≤ n`. -/
theorem natCard_constrainedMaximalSTPair_mnn {n : ℕ} (hn : 3 ≤ n) :
    Nat.card {p : Set (Mnn n) × Set (Mnn n) // IsConstrainedMaximalSTPair p.1 p.2} =
      n ^ 2 + 8 * n - 6 := by
  let e : {p : Finset (Mnn n) × Finset (Mnn n) // p ∈ stSearchAlgo (Mnn n)} ≃
      {p : Set (Mnn n) × Set (Mnn n) // IsConstrainedMaximalSTPair p.1 p.2} :=
    { toFun := fun ⟨⟨S, T⟩, hp⟩ ↦ ⟨((S : Set (Mnn n)), (T : Set (Mnn n))),
        (mem_stSearchAlgo_iff (L := Mnn n)).mp hp⟩
      invFun := fun ⟨⟨S, T⟩, hp⟩ ↦ ⟨(S.toFinite.toFinset, T.toFinite.toFinset),
        (mem_stSearchAlgo_iff (L := Mnn n)).mpr (by simpa using hp)⟩
      left_inv := fun ⟨⟨S, T⟩, _⟩ ↦ by
        apply Subtype.ext; ext x <;> simp
      right_inv := fun ⟨⟨S, T⟩, _⟩ ↦ by
        apply Subtype.ext; apply Prod.ext <;> ext x <;> simp }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_stSearchAlgo_mnn hn]

/-- Exact count of constrained maximal $ST$-pairs of $\mathbf{M}_{3,3}$ (`Mnn 3`): `27`. -/
theorem card_stSearchAlgo_mnn3 : (stSearchAlgo (Mnn 3)).card = 27 := by
  rw [card_stSearchAlgo_mnn (by decide)]; decide

/-- Exact count of constrained maximal $ST$-pairs of $\mathbf{M}_{4,4}$ (`Mnn 4`): `42`. -/
theorem card_stSearchAlgo_mnn4 : (stSearchAlgo (Mnn 4)).card = 42 := by
  rw [card_stSearchAlgo_mnn (by decide)]; decide

end Papers.arxiv_2312_03098
