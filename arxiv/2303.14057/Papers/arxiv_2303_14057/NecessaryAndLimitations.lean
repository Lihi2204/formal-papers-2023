module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Engbers, David Galvin, and Cliff Smyth (Clifford Smyth),
"Reciprocals of thinned exponential series", arXiv:2303.14057v1 (4-arxiv-submission-2.tex,
2023-03-24), https://arxiv.org/abs/2303.14057v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_14057.InvolutionR2

/-!
# Necessary Condition and Combinatorial Algorithm Limitations

Combinatorial proof of Theorem 1.6 and Section 5.2 limitation analysis
for permutation-preserving sign-reversing involutions, following Engbers, Galvin, and Smyth,
*"Reciprocals of thinned exponential series"*
([arXiv:2303.14057v1](https://arxiv.org/abs/2303.14057v1), `4-arxiv-submission-2.tex`), proved
under standard Lean axioms.

## Main declarations
- **Decreasing all-singleton partitions**: `decreasingSingletons`, `blocks_decreasingSingletons`,
  `blocks_decreasingSingletons_Icc`, `involutionR2_decreasingSingletons`.
- **Section 5.1 fixed-point families on `[1, 2m + 2]`**: `r2FixedFamily1`, `r2FixedFamily2`,
  `involutionR2_eq_self_of_card_le_two_mul`, `involutionR2_fixed_iff_on_Icc_two_mul_add_two`,
  `card_posPartitions_sub_card_negPartitions_truncated`.
- **Theorem 1.6**:
  `coeff_two_mul_add_two_invOfUnit_thinnedExp_eq_algebra`,
  `coeff_two_mul_add_two_invOfUnit_thinnedExp_eq`, `thm_necessary`, `thm_necessary_real`,
  `not_hasNonnegCoeffs_invOfUnit_thinnedExp_of_smallest_missing_odd`.
- **Section 5.2 limitation**: `limitationOddSet`, `limitationEvenSet`,
  `limitationSets_satisfy_conj_hypotheses`, `limitation_identity_fiber_signed_count`,
  `exists_negFixed_of_permPreserving_involution`,
  `not_exists_permPreserving_posFixed_involution`.

## Source correspondence (`4-arxiv-submission-2.tex`)
- Sec. 1 (, ll. 196–205) & Sec. 5.1 (ll. 823–854): fixed-point
  classification for `A ∪ B = [2m]` into sizes `[1, 2m, 1]`, `[2m, 1, 1]`, and `[1, ..., 1]`,
  extension to general `(A, B)`, exact coefficient formula for `c_{2m+2}`, and negativity.
- Sec. 5.2 (ll. 856–867): `A ∪ B = {1, 4, 6, 8, ...}` on `[5]` at the identity permutation
  `12345`, net fiber count `1 - 2 = -1`, and impossibility of a permutation-preserving
  sign-reversing involution with only positive fixed points.
-/

public section

namespace Papers.arxiv_2303_14057

open Combinatorics

/-! ### Decreasing All-Singleton Partitions -/

section DecreasingSingletons

private lemma foldr_union_map_singleton :
    ∀ l : List ℕ, (l.map fun x ↦ ({x} : Finset ℕ)).foldr (· ∪ ·) ∅ = l.toFinset
  | [] => by simp
  | a :: l => by rw [List.map_cons, List.foldr_cons, foldr_union_map_singleton l]; simp

private lemma pairwise_lt_sort (s : Finset ℕ) : (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := s.pairwise_sort (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Pairwise (· ≠ ·) := s.sort_nodup (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle hnd ⊢
  exact fun i j hi hj hij ↦ lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

private lemma eq_of_pairwise_lt_toFinset_eq {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) (ht : l₁.toFinset = l₂.toFinset) :
    l₁ = l₂ :=
  ((List.perm_ext_iff_of_nodup (h₁.imp ne_of_lt) (h₂.imp ne_of_lt)).mpr fun x ↦ by
    rw [← List.mem_toFinset, ← List.mem_toFinset, ht]).eq_of_pairwise' h₁ h₂

private lemma sort_eq_cons_sdiff_of_forall_lt {s : Finset ℕ} {x : ℕ} (hx : x ∈ s)
    (hlt : ∀ z ∈ s \ {x}, x < z) : s.sort (· ≤ ·) = x :: (s \ {x}).sort (· ≤ ·) := by
  refine eq_of_pairwise_lt_toFinset_eq (pairwise_lt_sort s) (List.pairwise_cons.mpr
    ⟨fun z hz ↦ hlt z ((Finset.mem_sort (· ≤ ·)).mp hz), pairwise_lt_sort (s \ {x})⟩) ?_
  ext z; simp only [List.toFinset_cons, Finset.sort_toFinset, Finset.mem_insert,
    Finset.mem_sdiff, Finset.mem_singleton]
  exact ⟨fun h ↦ by by_cases hzx : z = x <;> simp [hzx, h],
    fun h ↦ h.elim (fun hzx ↦ hzx ▸ hx) And.left⟩

private lemma getLast_of_eq_append_singleton {α : Type*} {L : List α} (l : List α) (x : α)
    (h : L = l ++ [x]) (hne : L ≠ []) : L.getLast hne = x := by subst h; simp

/-- The ordered set partition of `s` into singletons listed in strictly decreasing order. -/
def decreasingSingletons (s : Finset ℕ) : OrderedSetPartition s where
  blocks := (s.sort (· ≤ ·)).reverse.map fun x ↦ {x}
  nonempty_mem B hB := by
    rcases List.mem_map.mp hB with ⟨x, _, rfl⟩; exact Finset.singleton_nonempty x
  pairwise_disjoint := List.pairwise_map.mpr
    ((List.nodup_reverse.mpr (s.sort_nodup (· ≤ ·))).imp fun hne ↦
      Finset.disjoint_singleton.mpr hne)
  foldr_union_eq := by
    rw [foldr_union_map_singleton, List.toFinset_reverse, Finset.sort_toFinset]

/-- Block list of `decreasingSingletons s`. -/
theorem blocks_decreasingSingletons (s : Finset ℕ) :
    (decreasingSingletons s).blocks = (s.sort (· ≤ ·)).reverse.map fun x ↦ {x} := by rfl

@[simp, grind =] theorem blockSizes_decreasingSingletons (s : Finset ℕ) :
    (decreasingSingletons s).blockSizes = List.replicate s.card 1 := by
  rw [OrderedSetPartition.blockSizes_def, blocks_decreasingSingletons, List.map_map]
  have hfn : ((Finset.card : Finset ℕ → ℕ) ∘ fun x : ℕ ↦ ({x} : Finset ℕ)) = fun _ ↦ 1 := by
    funext x; simp
  rw [hfn, List.map_const', List.length_reverse, Finset.length_sort]

/-- Explicit block list of `decreasingSingletons (Finset.Icc 1 n)`: `[{n}, ..., {1}]`. -/
theorem blocks_decreasingSingletons_Icc (n : ℕ) :
    (decreasingSingletons (Finset.Icc 1 n)).blocks =
      (List.range n).reverse.map fun i ↦ {i + 1} := by
  have hsort : (Finset.Icc 1 n).sort (· ≤ ·) = (List.range n).map (· + 1) := by
    refine eq_of_pairwise_lt_toFinset_eq (pairwise_lt_sort _)
      (List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h ↦ Nat.add_lt_add_right h 1)) ?_
    ext x; simp only [Finset.sort_toFinset, Finset.mem_Icc, List.mem_toFinset, List.mem_map,
      List.mem_range]
    exact ⟨fun ⟨h1, hn⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨i, hi, hEq⟩ ↦ by omega⟩
  rw [blocks_decreasingSingletons, hsort, ← List.map_reverse, List.map_map]; rfl

/-- Whenever `1 ∈ A ∪ B`, `decreasingSingletons s` belongs to `validPartitions s A B`. -/
theorem decreasingSingletons_mem_validPartitions {A B : Set ℕ} (h1 : 1 ∈ A ∪ B) (s : Finset ℕ) :
    decreasingSingletons s ∈ validPartitions s A B := by
  rw [mem_validPartitions_iff, blocks_decreasingSingletons]
  intro C hC; rcases List.mem_map.mp hC with ⟨x, _, rfl⟩; simpa using h1

/-- Whenever `1 ∉ B`, `decreasingSingletons s` has zero negative blocks. -/
theorem negBlockCount_decreasingSingletons {B : Set ℕ} (h1 : 1 ∉ B) (s : Finset ℕ) :
    negBlockCount B (decreasingSingletons s) = 0 := by
  rw [negBlockCount_eq_zero_iff, blocks_decreasingSingletons]
  intro C hC; rcases List.mem_map.mp hC with ⟨x, _, rfl⟩; simpa using h1

private lemma dropLast_decreasingSingletons_of_min {s : Finset ℕ} (hs : s.Nonempty) :
    (decreasingSingletons s).blocks =
      (decreasingSingletons (s \ {s.min' hs})).blocks ++ [{s.min' hs}] := by
  have hlt : ∀ z ∈ s \ {s.min' hs}, s.min' hs < z := fun z hz ↦ lt_of_le_of_ne
    (Finset.min'_le s z (Finset.mem_sdiff.mp hz).1)
    (Ne.symm (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hz).2))
  rw [blocks_decreasingSingletons, blocks_decreasingSingletons,
    sort_eq_cons_sdiff_of_forall_lt (Finset.min'_mem s hs) hlt,
    List.reverse_cons, List.map_append, List.map_singleton]

/-- `decreasingSingletons s` is fixed by `involutionR2 A B` for all `A, B` and `s`. -/
@[simp, grind =] theorem involutionR2_decreasingSingletons (A B : Set ℕ) (s : Finset ℕ) :
    involutionR2 A B (decreasingSingletons s) = decreasingSingletons s := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases eq_or_ne s ∅ with rfl | hs_empty
    · exact involutionR2_of_blocks_eq_nil A B (by simp [blocks_decreasingSingletons])
    · have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs_empty
      rcases eq_or_ne n 1 with rfl | hn1
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hn
        have hbl1 : (decreasingSingletons {x}).blocks = [{x}] := by
          simp [blocks_decreasingSingletons]
        exact involutionR2_of_length_eq_one_card_eq_one A B (by simp [hbl1]) (by simp [hbl1])
          (by rw [getLast_of_eq_append_singleton [] {x} hbl1]; simp)
      · have hn2 : 2 ≤ n := by have := Finset.card_pos.mpr hs; omega
        have h₂ : 2 ≤ (decreasingSingletons s).blocks.length := by
          rw [blocks_decreasingSingletons, List.length_map, List.length_reverse,
            Finset.length_sort, hn]; exact hn2
        have hbl := dropLast_decreasingSingletons_of_min hs
        set x := s.min' hs
        have hne := (decreasingSingletons s).blocks_ne_nil_of_two_le h₂
        have hQne := (decreasingSingletons s).dropLast_blocks_ne_nil_of_two_le h₂
        have hlast := getLast_of_eq_append_singleton _ {x} hbl hne
        have hsx_card : (s \ {x}).card = n - 1 := by
          rw [Finset.card_sdiff_of_subset
            (Finset.singleton_subset_iff.mpr (Finset.min'_mem s hs)), hn, Finset.card_singleton]
        have hsx_ne : (s \ {x}).Nonempty := Finset.card_pos.mp (by omega)
        set y := (s \ {x}).min' hsx_ne
        have hlast₂ : (decreasingSingletons s).blocks.dropLast.getLast hQne = {y} :=
          getLast_of_eq_append_singleton _ {y}
            (by rw [hbl, List.dropLast_concat, dropLast_decreasingSingletons_of_min hsx_ne]) hQne
        have hy_mem := Finset.mem_sdiff.mp (Finset.min'_mem _ hsx_ne)
        have hxy : x < y := lt_of_le_of_ne (Finset.min'_le s y hy_mem.1)
          (Ne.symm (Finset.mem_singleton.not.mp hy_mem.2))
        have hnLt : ¬ BlockLt ((decreasingSingletons s).blocks.dropLast.getLast hQne)
            ((decreasingSingletons s).blocks.getLast hne) := by
          simp only [hlast₂, hlast, blockLt_singleton_left, Finset.mem_singleton, forall_eq]
          exact not_lt_of_gt hxy
        have hdl' : (decreasingSingletons s).dropLast hne =
            (decreasingSingletons (s \ {x})).cast (by rw [hlast]) := by
          ext1; rw [OrderedSetPartition.blocks_dropLast, OrderedSetPartition.blocks_cast, hbl,
            List.dropLast_concat]
        ext1; rw [blocks_involutionR2_caseB A B h₂ (by rw [hlast, Finset.card_singleton]) hnLt,
          hdl', involutionR2_cast, OrderedSetPartition.blocks_cast,
          ih (n - 1) (by omega) (s \ {x}) hsx_card, hlast, ← hbl]

end DecreasingSingletons

/-! ### Section 5.1: Combinatorial Fixed-Point Classification for `A ∪ B = [2m]` -/

section Section5_1_FixedPoints

/-- For `1 ≤ m`, deleting any element from `Finset.Icc 1 (2 * m + 2)` leaves a nonempty set. -/
theorem sdiff_Icc_singleton_nonempty {m a : ℕ} (hm : 1 ≤ m) :
    (Finset.Icc 1 (2 * m + 2) \ {a}).Nonempty := by
  have h1 := Finset.card_sdiff_add_card_inter (Finset.Icc 1 (2 * m + 2)) {a}
  have h2 : (Finset.Icc 1 (2 * m + 2) ∩ {a}).card ≤ ({a} : Finset ℕ).card :=
    Finset.card_le_card Finset.inter_subset_right
  rw [Nat.card_Icc, Finset.card_singleton] at *; exact Finset.card_pos.mp (by omega)

private def mkThreeBlocks {s : Finset ℕ} (B₁ B₂ B₃ : Finset ℕ)
    (h₁ : B₁.Nonempty) (h₂ : B₂.Nonempty) (h₃ : B₃.Nonempty)
    (hd₁₂ : Disjoint B₁ B₂) (hd₁₃ : Disjoint B₁ B₃) (hd₂₃ : Disjoint B₂ B₃)
    (hu : B₁ ∪ (B₂ ∪ B₃) = s) : OrderedSetPartition s where
  blocks := [B₁, B₂, B₃]
  nonempty_mem B hB := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> assumption
  pairwise_disjoint := by simp [hd₁₂, hd₁₃, hd₂₃]
  foldr_union_eq := by simpa using hu

private lemma eq_nil_of_sum_card_eq_zero (l : List (Finset ℕ))
    (hpos : ∀ D ∈ l, 1 ≤ D.card) (h0 : (l.map Finset.card).sum = 0) : l = [] := by
  by_contra hne; obtain ⟨D, hD⟩ := List.exists_mem_of_ne_nil _ hne
  have := hpos D hD
  have := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) D.card
    (List.mem_map_of_mem (f := Finset.card) hD)
  omega

private lemma eq_erase_max'_of_union_singleton_blockLt {L u : Finset ℕ} {w : ℕ}
    (hu : u.Nonempty) (hunion : L ∪ {w} = u) (hd : Disjoint L {w}) (hLt : BlockLt L {w}) :
    w = u.max' hu ∧ L = u.erase (u.max' hu) := by
  have hw_not : w ∉ L := Finset.disjoint_singleton_right.mp hd
  have hL : L = u.erase w := by
    ext x; rw [← hunion, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    exact ⟨fun hx ↦ ⟨fun hxw ↦ hw_not (hxw ▸ hx), Or.inl hx⟩, fun ⟨hxw, h⟩ ↦ h.resolve_right hxw⟩
  have hw_u : w ∈ u := hunion ▸ Finset.mem_union_right _ (Finset.mem_singleton_self w)
  have hw_max : w = u.max' hu := by
    refine le_antisymm (Finset.le_max' u w hw_u) ?_
    by_contra hlt_m; push Not at hlt_m
    have hm_er : u.max' hu ∈ L :=
      hL.symm ▸ Finset.mem_erase.mpr ⟨(ne_of_lt hlt_m).symm, Finset.max'_mem u hu⟩
    exact Nat.lt_asymm hlt_m (blockLt_iff.mp hLt _ hm_er w (Finset.mem_singleton_self w))
  exact ⟨hw_max, hw_max ▸ hL⟩

/-- Three-block ordered set partition of `[1, 2m + 2]` of block sizes `[1, 2m, 1]` with initial
block `{a}` and final block `{M}`, where `M = max' ([1, 2m + 2] \ {a})`. -/
def r2FixedFamily1 (m : ℕ) (hm : 1 ≤ m) {a : ℕ} (ha : a ∈ Finset.Icc 1 (2 * m + 2)) :
    OrderedSetPartition (Finset.Icc 1 (2 * m + 2)) :=
  let s' := Finset.Icc 1 (2 * m + 2) \ {a}
  let hs' := sdiff_Icc_singleton_nonempty (a := a) hm
  let M := s'.max' hs'
  have hcard_s' : s'.card = 2 * m + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha), Nat.card_Icc,
      Finset.card_singleton]; omega
  mkThreeBlocks {a} (s'.erase M) {M} (Finset.singleton_nonempty a)
    (by rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.max'_mem s' hs'), hcard_s']; omega)
    (Finset.singleton_nonempty M)
    (Finset.disjoint_singleton_left.mpr fun h ↦
      (Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).2 (Finset.mem_singleton_self a))
    (Finset.disjoint_singleton.mpr fun h ↦
      (Finset.mem_sdiff.mp (Finset.max'_mem s' hs')).2 (Finset.mem_singleton.mpr h.symm))
    (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase M s'))
    (by
      have hM : s'.erase M ∪ {M} = s' := by
        ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
        exact ⟨fun h ↦ h.elim And.right fun hEq ↦ hEq ▸ Finset.max'_mem s' hs',
          fun hx ↦ by by_cases hxM : x = M <;> simp [hxM, hx]⟩
      rw [hM, Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha)])

/-- Block list of `r2FixedFamily1`. -/
theorem blocks_r2FixedFamily1 (m : ℕ) (hm : 1 ≤ m) {a : ℕ}
    (ha : a ∈ Finset.Icc 1 (2 * m + 2)) :
    (r2FixedFamily1 m hm ha).blocks =
      [{a}, (Finset.Icc 1 (2 * m + 2) \ {a}).erase
        ((Finset.Icc 1 (2 * m + 2) \ {a}).max' (sdiff_Icc_singleton_nonempty hm)),
       {(Finset.Icc 1 (2 * m + 2) \ {a}).max' (sdiff_Icc_singleton_nonempty hm)}] := by rfl

@[simp, grind =] theorem blockSizes_r2FixedFamily1 (m : ℕ) (hm : 1 ≤ m) {a : ℕ}
    (ha : a ∈ Finset.Icc 1 (2 * m + 2)) :
    (r2FixedFamily1 m hm ha).blockSizes = [1, 2 * m, 1] := by
  have hcard : (Finset.Icc 1 (2 * m + 2) \ {a}).card = 2 * m + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha), Nat.card_Icc,
      Finset.card_singleton]; omega
  rw [OrderedSetPartition.blockSizes_def, blocks_r2FixedFamily1]
  simp [Finset.card_erase_of_mem (Finset.max'_mem _ _), hcard]

/-- Three-block ordered set partition of `[1, 2m + 2]` of block sizes `[2m, 1, 1]` with blocks
`[Finset.Icc 1 (2m + 1) \ {z}, {2m + 2}, {z}]`. -/
def r2FixedFamily2 (m : ℕ) (hm : 1 ≤ m) {z : ℕ} (hz : z ∈ Finset.Icc 1 (2 * m + 1)) :
    OrderedSetPartition (Finset.Icc 1 (2 * m + 2)) :=
  let B₁ := Finset.Icc 1 (2 * m + 1) \ {z}
  have hB₁_card : B₁.card = 2 * m := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hz), Nat.card_Icc,
      Finset.card_singleton]; omega
  mkThreeBlocks B₁ {2 * m + 2} {z} (Finset.card_pos.mp (by omega))
    (Finset.singleton_nonempty _) (Finset.singleton_nonempty z)
    (Finset.disjoint_singleton_right.mpr fun h ↦ by
      have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp h).1).2; omega)
    (Finset.disjoint_singleton_right.mpr fun h ↦
      (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self z))
    (Finset.disjoint_singleton.mpr (by have := (Finset.mem_Icc.mp hz).2; omega))
    (by
      ext x; simp only [B₁, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc,
        Finset.mem_singleton]
      have := Finset.mem_Icc.mp hz; omega)

/-- Block list of `r2FixedFamily2`. -/
theorem blocks_r2FixedFamily2 (m : ℕ) (hm : 1 ≤ m) {z : ℕ}
    (hz : z ∈ Finset.Icc 1 (2 * m + 1)) :
    (r2FixedFamily2 m hm hz).blocks =
      [Finset.Icc 1 (2 * m + 1) \ {z}, {2 * m + 2}, {z}] := by rfl

@[simp, grind =] theorem blockSizes_r2FixedFamily2 (m : ℕ) (hm : 1 ≤ m) {z : ℕ}
    (hz : z ∈ Finset.Icc 1 (2 * m + 1)) :
    (r2FixedFamily2 m hm hz).blockSizes = [2 * m, 1, 1] := by
  have hcard : (Finset.Icc 1 (2 * m + 1) \ {z}).card = 2 * m := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hz), Nat.card_Icc,
      Finset.card_singleton]; omega
  rw [OrderedSetPartition.blockSizes_def, blocks_r2FixedFamily2]; simp [hcard]

private lemma valid_and_neg_of_blockSizes_three {A₀ B₀ : Set ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hA₀ : A₀ ⊆ oddPosSet) (hB₀ : B₀ ⊆ evenPosSet) (hAB₀ : A₀ ∪ B₀ = Set.Icc 1 (2 * m))
    {P : OrderedSetPartition (Finset.Icc 1 (2 * m + 2))}
    (hbs : P.blockSizes = [1, 2 * m, 1] ∨ P.blockSizes = [2 * m, 1, 1]) :
    P ∈ validPartitions (Finset.Icc 1 (2 * m + 2)) A₀ B₀ ∧ negBlockCount B₀ P = 1 := by
  have h1mem : 1 ∈ A₀ ∪ B₀ := by rw [hAB₀]; exact ⟨le_rfl, by omega⟩
  have h2m_mem : 2 * m ∈ A₀ ∪ B₀ := by rw [hAB₀]; exact ⟨by omega, le_rfl⟩
  have h1notB : 1 ∉ B₀ := fun h ↦ Nat.not_even_one (mem_evenPosSet_iff.mp (hB₀ h)).1
  have h2mB : 2 * m ∈ B₀ := h2m_mem.resolve_left fun h ↦
    Nat.not_even_iff_odd.mpr (hA₀ h) (even_two_mul m)
  refine ⟨mem_validPartitions_iff.mpr fun C hC ↦ ?_, by
    classical
    rcases hbs with h | h <;> rw [negBlockCount_eq_length_filter_blockSizes, h] <;>
      simp [h1notB, h2mB]⟩
  have hmem : C.card ∈ P.blockSizes := P.blockSizes_def ▸ List.mem_map_of_mem hC
  rcases hbs with h | h <;> rw [h] at hmem <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem <;>
    (rcases hmem with hc | hc | hc <;> rw [hc] <;> assumption)

private lemma r2FixedFamily1_props {A₀ B₀ : Set ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hA₀ : A₀ ⊆ oddPosSet) (hB₀ : B₀ ⊆ evenPosSet) (hAB₀ : A₀ ∪ B₀ = Set.Icc 1 (2 * m))
    {a : ℕ} (ha : a ∈ Finset.Icc 1 (2 * m + 2)) :
    r2FixedFamily1 m hm ha ∈ validPartitions (Finset.Icc 1 (2 * m + 2)) A₀ B₀ ∧
      involutionR2 A₀ B₀ (r2FixedFamily1 m hm ha) = r2FixedFamily1 m hm ha ∧
      negBlockCount B₀ (r2FixedFamily1 m hm ha) = 1 := by
  set P := r2FixedFamily1 m hm ha
  obtain ⟨hval, hneg⟩ := valid_and_neg_of_blockSizes_three hm hA₀ hB₀ hAB₀
    (Or.inl (blockSizes_r2FixedFamily1 m hm ha))
  have hbl := blocks_r2FixedFamily1 m hm ha
  have h₂ : 2 ≤ P.blocks.length := by simp [P, hbl]
  have hlast₁ := getLast_of_eq_append_singleton [{a}, _] _ hbl (P.blocks_ne_nil_of_two_le h₂)
  have hlast₂ := getLast_of_eq_append_singleton [{a}] _
    (by rw [hbl]; rfl) (P.dropLast_blocks_ne_nil_of_two_le h₂)
  have hLt : BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)) := by
    rw [hlast₂, hlast₁]; exact blockLt_erase_max'_singleton (sdiff_Icc_singleton_nonempty hm)
  have hnmem : (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card + 1 ∉
      A₀ ∪ B₀ := by
    rw [hlast₂, Finset.card_erase_of_mem (Finset.max'_mem _ _),
      Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha), Nat.card_Icc,
      Finset.card_singleton, hAB₀, Set.mem_Icc]; omega
  refine ⟨hval, ?_, hneg⟩
  ext1; rw [blocks_involutionR2_caseC A₀ B₀ h₂ (by rw [hlast₁, Finset.card_singleton]) hLt hnmem]
  set R := (P.dropLast (P.blocks_ne_nil_of_two_le h₂)).dropLast (blocks_dropLast_ne_nil h₂)
  have hR_bl : R.blocks = [{a}] := by simp [R, P, OrderedSetPartition.blocks_dropLast, hbl]
  rw [involutionR2_of_length_eq_one_card_eq_one A₀ B₀ (by simp [hR_bl]) (by simp [hR_bl])
    (by rw [getLast_of_eq_append_singleton [] {a} hR_bl]; simp), hR_bl, hlast₂, hlast₁]
  exact hbl.symm

private lemma r2FixedFamily2_props {A₀ B₀ : Set ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hA₀ : A₀ ⊆ oddPosSet) (hB₀ : B₀ ⊆ evenPosSet) (hAB₀ : A₀ ∪ B₀ = Set.Icc 1 (2 * m))
    {z : ℕ} (hz : z ∈ Finset.Icc 1 (2 * m + 1)) :
    r2FixedFamily2 m hm hz ∈ validPartitions (Finset.Icc 1 (2 * m + 2)) A₀ B₀ ∧
      involutionR2 A₀ B₀ (r2FixedFamily2 m hm hz) = r2FixedFamily2 m hm hz ∧
      negBlockCount B₀ (r2FixedFamily2 m hm hz) = 1 := by
  set P := r2FixedFamily2 m hm hz
  obtain ⟨hval, hneg⟩ := valid_and_neg_of_blockSizes_three hm hA₀ hB₀ hAB₀
    (Or.inr (blockSizes_r2FixedFamily2 m hm hz))
  have hbl := blocks_r2FixedFamily2 m hm hz
  have h₂ : 2 ≤ P.blocks.length := by simp [P, hbl]
  have hlast₁ := getLast_of_eq_append_singleton [_, {2 * m + 2}] {z} hbl
    (P.blocks_ne_nil_of_two_le h₂)
  have hlast₂ := getLast_of_eq_append_singleton [_] {2 * m + 2}
    (by rw [hbl]; rfl) (P.dropLast_blocks_ne_nil_of_two_le h₂)
  have hnLt : ¬ BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)) := by
    have := (Finset.mem_Icc.mp hz).2
    simp only [hlast₂, hlast₁, blockLt_singleton_left, Finset.mem_singleton, forall_eq]; omega
  refine ⟨hval, ?_, hneg⟩
  ext1; rw [blocks_involutionR2_caseB A₀ B₀ h₂ (by rw [hlast₁, Finset.card_singleton]) hnLt]
  set Q := P.dropLast (P.blocks_ne_nil_of_two_le h₂)
  have hQ_bl : Q.blocks = [Finset.Icc 1 (2 * m + 1) \ {z}, {2 * m + 2}] := by
    simp [Q, P, OrderedSetPartition.blocks_dropLast, hbl]
  have h₂Q : 2 ≤ Q.blocks.length := by simp [hQ_bl]
  have hQ₁ := getLast_of_eq_append_singleton [_] {2 * m + 2} hQ_bl (Q.blocks_ne_nil_of_two_le h₂Q)
  have hQ₂ := getLast_of_eq_append_singleton [] (Finset.Icc 1 (2 * m + 1) \ {z})
    (by rw [hQ_bl]; rfl) (Q.dropLast_blocks_ne_nil_of_two_le h₂Q)
  have hLtQ : BlockLt (Q.blocks.dropLast.getLast (Q.dropLast_blocks_ne_nil_of_two_le h₂Q))
      (Q.blocks.getLast (Q.blocks_ne_nil_of_two_le h₂Q)) := by
    rw [hQ₂, hQ₁, blockLt_singleton_right]
    intro x hx; have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2; omega
  have hnmemQ : (Q.blocks.dropLast.getLast (Q.dropLast_blocks_ne_nil_of_two_le h₂Q)).card + 1 ∉
      A₀ ∪ B₀ := by
    rw [hQ₂, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hz), Nat.card_Icc,
      Finset.card_singleton, hAB₀, Set.mem_Icc]; omega
  rw [blocks_involutionR2_caseC A₀ B₀ h₂Q (by rw [hQ₁, Finset.card_singleton]) hLtQ hnmemQ]
  set R := (Q.dropLast (Q.blocks_ne_nil_of_two_le h₂Q)).dropLast (blocks_dropLast_ne_nil h₂Q)
  have hR_nil : R.blocks = [] := by simp [R, OrderedSetPartition.blocks_dropLast, hQ_bl]
  rw [involutionR2_of_blocks_eq_nil A₀ B₀ hR_nil, hR_nil, hQ₂, hQ₁, hlast₁]; exact hbl.symm

private lemma fixed_last_singleton_of_two_le {A₀ B₀ : Set ℕ} {m : ℕ}
    (hAB₀ : A₀ ∪ B₀ = Set.Icc 1 (2 * m)) {t : Finset ℕ} (ht : 2 ≤ t.card)
    {P : OrderedSetPartition t} (hval : P ∈ validPartitions t A₀ B₀)
    (hfix : involutionR2 A₀ B₀ P = P) :
    ∃ h₂ : 2 ≤ P.blocks.length,
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = 1 ∧
      (BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
          (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)) →
        (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card = 2 * m) ∧
      (¬ BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
          (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)) →
        involutionR2 A₀ B₀ (P.dropLast (P.blocks_ne_nil_of_two_le h₂)) =
          P.dropLast (P.blocks_ne_nil_of_two_le h₂)) := by
  have hne : P.blocks ≠ [] := fun hnil ↦ by
    rw [P.blocks_eq_nil_iff.mp hnil, Finset.card_empty] at ht; omega
  have hL₁_Icc : (P.blocks.getLast hne).card ∈ Set.Icc 1 (2 * m) := by
    rw [← hAB₀]; exact mem_validPartitions_iff.mp hval _ (List.getLast_mem hne)
  have hL₁_card : (P.blocks.getLast hne).card = 1 := by
    by_contra hncard
    have hcard₂ : 2 ≤ (P.blocks.getLast hne).card := by have := hL₁_Icc.1; omega
    have hmem_pred : (P.blocks.getLast hne).card - 1 ∈ A₀ ∪ B₀ := by
      rw [hAB₀]; exact ⟨by omega, by have := hL₁_Icc.2; omega⟩
    have hEq := hfix; rw [involutionR2_caseD A₀ B₀ hne hcard₂ hmem_pred] at hEq
    have hlen := congrArg (fun Q ↦ Q.blocks.length) hEq
    rw [P.length_blocks_splitLast hne hcard₂] at hlen; omega
  have h₂ : 2 ≤ P.blocks.length := by
    by_contra hlt2
    have hpos : 0 < P.blocks.length := List.length_pos_iff.mpr hne
    obtain ⟨B, hB⟩ := List.length_eq_one_iff.mp (by omega : P.blocks.length = 1)
    have hsum := P.sum_blockSizes
    rw [OrderedSetPartition.blockSizes_def, hB, List.map_singleton, List.sum_singleton,
      ← getLast_of_eq_append_singleton [] B hB hne, hL₁_card] at hsum; omega
  refine ⟨h₂, hL₁_card, fun hLt ↦ ?_, fun hnLt ↦ ?_⟩
  · have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    have hL₂_Icc : (P.blocks.dropLast.getLast hQne).card ∈ Set.Icc 1 (2 * m) := by
      rw [← hAB₀]; exact mem_validPartitions_iff.mp hval _
        (List.dropLast_subset _ (List.getLast_mem hQne))
    by_contra hne_2m
    have hmem_succ : (P.blocks.dropLast.getLast hQne).card + 1 ∈ A₀ ∪ B₀ := by
      rw [hAB₀]; exact ⟨by omega, by have := hL₂_Icc.2; omega⟩
    have hEq := hfix; rw [involutionR2_caseA A₀ B₀ h₂ hL₁_card hLt hmem_succ] at hEq
    have hlen := congrArg (fun Q ↦ Q.blocks.length) hEq
    rw [P.length_blocks_mergeLast h₂] at hlen; omega
  · ext1; have hbl := congrArg OrderedSetPartition.blocks hfix
    rw [blocks_involutionR2_caseB A₀ B₀ h₂ hL₁_card hnLt] at hbl
    conv_rhs at hbl => rw [← List.dropLast_append_getLast (P.blocks_ne_nil_of_two_le h₂)]
    exact List.append_cancel_right hbl

private lemma eq_decreasingSingletons_of_dropLast_caseB {t : Finset ℕ}
    {P : OrderedSetPartition t} (h₂ : 2 ≤ P.blocks.length)
    (hcard : (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = 1)
    (hnLt : ¬ BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)))
    (hdl : P.dropLast (P.blocks_ne_nil_of_two_le h₂) =
      decreasingSingletons (t \ P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂))) :
    P = decreasingSingletons t := by
  have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard
  have hxt : x ∈ t := P.blocks_subset (List.getLast_mem hne) (hx_eq ▸ Finset.mem_singleton_self x)
  have htx_ne : (t \ {x}).Nonempty := by
    rw [← hx_eq]; exact (P.nonempty_mem _ (List.dropLast_subset _ (List.getLast_mem hQne))).mono
      ((P.dropLast hne).blocks_subset (by simp))
  set y := (t \ {x}).min' htx_ne
  have hdl_blocks : P.blocks.dropLast = (decreasingSingletons (t \ {x})).blocks := by
    have h := congrArg OrderedSetPartition.blocks hdl
    rwa [OrderedSetPartition.blocks_dropLast, hx_eq] at h
  have hL₂_eq : P.blocks.dropLast.getLast hQne = {y} :=
    getLast_of_eq_append_singleton _ {y}
      (hdl_blocks.trans (dropLast_decreasingSingletons_of_min htx_ne)) hQne
  have hy_mem : y ∈ t \ {x} := Finset.min'_mem (t \ {x}) htx_ne
  have hxy : x < y := by
    have hn : ¬ y < x := by simpa [hL₂_eq, hx_eq, blockLt_singleton_left] using hnLt
    have hne_xy : x ≠ y := fun h ↦
      (Finset.mem_sdiff.mp hy_mem).2 (Finset.mem_singleton.mpr h.symm)
    omega
  ext1; rw [← List.dropLast_append_getLast hne, hdl_blocks, hx_eq, blocks_decreasingSingletons,
    blocks_decreasingSingletons, sort_eq_cons_sdiff_of_forall_lt hxt
      (fun z hz ↦ lt_of_lt_of_le hxy (Finset.min'_le (t \ {x}) z hz)),
    List.reverse_cons, List.map_append, List.map_singleton]

private lemma card_sum_ge_last_two {t : Finset ℕ} (P : OrderedSetPartition t)
    (h₂ : 2 ≤ P.blocks.length) :
    (P.blocks.dropLast.dropLast.map Finset.card).sum +
      (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card +
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = t.card := by
  have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
  have hsum := P.sum_blockSizes
  rw [OrderedSetPartition.blockSizes_def, (List.dropLast_append_getLast hne).symm,
    (List.dropLast_append_getLast hQne).symm] at hsum
  simpa [List.map_append, List.sum_append, add_assoc] using hsum

/-- When `A₀ ∪ B₀ = [1, 2m]` and `t.card ≤ 2m`, the unique valid fixed point of `involutionR2 A₀ B₀`
on `t` is `decreasingSingletons t`. -/
theorem involutionR2_eq_self_of_card_le_two_mul {A₀ B₀ : Set ℕ} {m : ℕ}
    (hAB₀ : A₀ ∪ B₀ = Set.Icc 1 (2 * m)) {t : Finset ℕ} (ht : t.card ≤ 2 * m)
    {Q : OrderedSetPartition t} (hQ : Q ∈ validPartitions t A₀ B₀) :
    involutionR2 A₀ B₀ Q = Q ↔ Q = decreasingSingletons t := by
  refine ⟨fun hfix ↦ ?_, fun hEq ↦ hEq ▸ involutionR2_decreasingSingletons A₀ B₀ t⟩
  induction hn : t.card using Nat.strong_induction_on generalizing t with
  | _ k ih =>
    rcases le_or_gt k 1 with hk1 | hk2
    · rcases eq_or_ne k 0 with rfl | hk0
      · obtain rfl := Finset.card_eq_zero.mp hn; exact Subsingleton.elim Q _
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
        exact Subsingleton.elim Q _
    · obtain ⟨h₂, hcard1, hcaseC, hcaseB⟩ :=
        fixed_last_singleton_of_two_le hAB₀ (hn ▸ hk2) hQ hfix
      by_cases hLt : BlockLt (Q.blocks.dropLast.getLast (Q.dropLast_blocks_ne_nil_of_two_le h₂))
          (Q.blocks.getLast (Q.blocks_ne_nil_of_two_le h₂))
      · have hsum := card_sum_ge_last_two Q h₂; rw [hcaseC hLt, hcard1, hn] at hsum; omega
      · have hne := Q.blocks_ne_nil_of_two_le h₂
        have hQdl_val : Q.dropLast hne ∈ validPartitions (t \ Q.blocks.getLast hne) A₀ B₀ := by
          rw [mem_validPartitions_iff] at hQ ⊢
          exact fun C hC ↦ hQ C (List.dropLast_subset _ hC)
        have hcard_dl : (t \ Q.blocks.getLast hne).card = k - 1 := by
          rw [Finset.card_sdiff_of_subset (Q.blocks_subset (List.getLast_mem hne)), hn, hcard1]
        exact eq_decreasingSingletons_of_dropLast_caseB h₂ hcard1 hLt
          (ih (k - 1) (by omega) (by omega) hQdl_val (hcaseB hLt) hcard_dl)

private lemma fixed_on_card_two_mul_add_one {A₀ B₀ : Set ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hAB₀ : A₀ ∪ B₀ = Set.Icc 1 (2 * m)) {t : Finset ℕ} (ht : t.card = 2 * m + 1)
    {Q : OrderedSetPartition t} (hQ : Q ∈ validPartitions t A₀ B₀)
    (hfix : involutionR2 A₀ B₀ Q = Q) :
    let ht_ne : t.Nonempty := Finset.card_pos.mp (by rw [ht]; omega)
    Q = decreasingSingletons t ∨ Q.blocks = [t.erase (t.max' ht_ne), {t.max' ht_ne}] := by
  intro ht_ne
  obtain ⟨h₂, hcard1, hcaseC, hcaseB⟩ :=
    fixed_last_singleton_of_two_le hAB₀ (by rw [ht]; omega) hQ hfix
  have hne := Q.blocks_ne_nil_of_two_le h₂; have hQne := Q.dropLast_blocks_ne_nil_of_two_le h₂
  by_cases hLt : BlockLt (Q.blocks.dropLast.getLast hQne) (Q.blocks.getLast hne)
  · right
    have hsum := card_sum_ge_last_two Q h₂; rw [hcaseC hLt, hcard1, ht] at hsum
    have hdldl_nil := eq_nil_of_sum_card_eq_zero Q.blocks.dropLast.dropLast
      (fun C hC ↦ Q.card_pos_of_mem_blocks (List.dropLast_subset _ (List.dropLast_subset _ hC)))
      (by omega)
    have hbl_two : Q.blocks = [Q.blocks.dropLast.getLast hQne, Q.blocks.getLast hne] := by
      conv_lhs => rw [← List.dropLast_append_getLast hne, ← List.dropLast_append_getLast hQne]
      rw [hdldl_nil]; rfl
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard1
    have hunion : Q.blocks.dropLast.getLast hQne ∪ {w} = t := by
      have hf := Q.foldr_union_eq; rw [hbl_two] at hf; simpa [hw_eq] using hf
    have hpw := Q.pairwise_disjoint; rw [hbl_two, List.pairwise_cons] at hpw
    obtain ⟨hw_max, hL₂_eq⟩ := eq_erase_max'_of_union_singleton_blockLt ht_ne hunion
      (hw_eq ▸ hpw.1 _ (List.mem_singleton_self _)) (hw_eq ▸ hLt)
    rw [hbl_two, hL₂_eq, hw_eq, hw_max]
  · left
    have hQdl_val : Q.dropLast hne ∈ validPartitions (t \ Q.blocks.getLast hne) A₀ B₀ := by
      rw [mem_validPartitions_iff] at hQ ⊢; exact fun C hC ↦ hQ C (List.dropLast_subset _ hC)
    have hcard_dl : (t \ Q.blocks.getLast hne).card ≤ 2 * m := by
      rw [Finset.card_sdiff_of_subset (Q.blocks_subset (List.getLast_mem hne)), ht, hcard1]; omega
    exact eq_decreasingSingletons_of_dropLast_caseB h₂ hcard1 hLt
      ((involutionR2_eq_self_of_card_le_two_mul hAB₀ hcard_dl hQdl_val).mp (hcaseB hLt))

/-- Classification of valid fixed points of `involutionR2 A₀ B₀` on `Finset.Icc 1 (2 * m + 2)` when
`A₀ ∪ B₀ = Set.Icc 1 (2 * m)` (`1 ≤ m`): `decreasingSingletons`, `r2FixedFamily1`, or
`r2FixedFamily2`. -/
theorem involutionR2_fixed_iff_on_Icc_two_mul_add_two {A₀ B₀ : Set ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hA₀ : A₀ ⊆ oddPosSet) (hB₀ : B₀ ⊆ evenPosSet) (hAB₀ : A₀ ∪ B₀ = Set.Icc 1 (2 * m))
    (P : OrderedSetPartition (Finset.Icc 1 (2 * m + 2))) :
    (P ∈ validPartitions (Finset.Icc 1 (2 * m + 2)) A₀ B₀ ∧ involutionR2 A₀ B₀ P = P) ↔
      P = decreasingSingletons (Finset.Icc 1 (2 * m + 2)) ∨
        (∃ (a : ℕ) (ha : a ∈ Finset.Icc 1 (2 * m + 2)), P = r2FixedFamily1 m hm ha) ∨
        (∃ (z : ℕ) (hz : z ∈ Finset.Icc 1 (2 * m + 1)), P = r2FixedFamily2 m hm hz) := by
  have hs_card : (Finset.Icc 1 (2 * m + 2)).card = 2 * m + 2 := by simp
  refine ⟨fun ⟨hval, hfix⟩ ↦ ?_, ?_⟩
  · obtain ⟨h₂, hcard1, hcaseC, hcaseB⟩ :=
      fixed_last_singleton_of_two_le hAB₀ (by omega) hval hfix
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    by_cases hLt : BlockLt (P.blocks.dropLast.getLast hQne) (P.blocks.getLast hne)
    · right; left
      have hsum := card_sum_ge_last_two P h₂; rw [hcaseC hLt, hcard1, hs_card] at hsum
      have hdldl_sum : (P.blocks.dropLast.dropLast.map Finset.card).sum = 1 := by omega
      have hdldl_len : P.blocks.dropLast.dropLast.length = 1 := by
        rcases hdl_l : P.blocks.dropLast.dropLast with _ | ⟨B₀_b, _ | ⟨B₁_b, _⟩⟩
        · simp [hdl_l] at hdldl_sum
        · rfl
        · have := P.card_pos_of_mem_blocks (List.dropLast_subset _ (List.dropLast_subset _
            (by rw [hdl_l]; exact List.mem_cons_self ..)))
          have := P.card_pos_of_mem_blocks (List.dropLast_subset _ (List.dropLast_subset _
            (by rw [hdl_l]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))))
          simp [hdl_l] at hdldl_sum; omega
      obtain ⟨B_first, hB_first⟩ := List.length_eq_one_iff.mp hdldl_len
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp
        (show B_first.card = 1 by simpa [hB_first] using hdldl_sum)
      have hbl_three :
          P.blocks = [B_first, P.blocks.dropLast.getLast hQne, P.blocks.getLast hne] := by
        conv_lhs => rw [← List.dropLast_append_getLast hne, ← List.dropLast_append_getLast hQne]
        rw [hB_first]; rfl
      have ha_mem : a ∈ Finset.Icc 1 (2 * m + 2) := P.blocks_subset
        (by rw [hbl_three]; exact List.mem_cons_self ..) (ha_eq ▸ Finset.mem_singleton_self a)
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard1
      have hpw := P.pairwise_disjoint; rw [hbl_three] at hpw
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hpw
      have hunion_all :
          {a} ∪ (P.blocks.dropLast.getLast hQne ∪ {w}) = Finset.Icc 1 (2 * m + 2) := by
        have hf := P.foldr_union_eq; rw [hbl_three] at hf; simpa [ha_eq, hw_eq] using hf
      have hd_a : Disjoint {a} (P.blocks.dropLast.getLast hQne ∪ {w}) :=
        Finset.disjoint_union_right.mpr ⟨ha_eq ▸ hpw.1.1, ha_eq ▸ hw_eq ▸ hpw.1.2⟩
      have hs_sub : P.blocks.dropLast.getLast hQne ∪ {w} = Finset.Icc 1 (2 * m + 2) \ {a} :=
        (Finset.union_sdiff_cancel_left hd_a).symm.trans (congrArg (· \ {a}) hunion_all)
      obtain ⟨hw_max, hL₂_er⟩ := eq_erase_max'_of_union_singleton_blockLt
        (sdiff_Icc_singleton_nonempty (a := a) hm) hs_sub (hw_eq ▸ hpw.2.1) (hw_eq ▸ hLt)
      exact ⟨a, ha_mem, OrderedSetPartition.ext
        (by rw [hbl_three, ha_eq, hL₂_er, hw_eq, hw_max, blocks_r2FixedFamily1])⟩
    · have hQdl_val : P.dropLast hne ∈ validPartitions
          (Finset.Icc 1 (2 * m + 2) \ P.blocks.getLast hne) A₀ B₀ := by
        rw [mem_validPartitions_iff] at hval ⊢; exact fun C hC ↦ hval C (List.dropLast_subset _ hC)
      have hcard_dl : (Finset.Icc 1 (2 * m + 2) \ P.blocks.getLast hne).card = 2 * m + 1 := by
        rw [Finset.card_sdiff_of_subset (P.blocks_subset (List.getLast_mem hne)), hs_card, hcard1]
        omega
      rcases fixed_on_card_two_mul_add_one hm hAB₀ hcard_dl hQdl_val (hcaseB hLt) with
          hdl_dec | hdl_two
      · exact Or.inl (eq_decreasingSingletons_of_dropLast_caseB h₂ hcard1 hLt hdl_dec)
      · right; right
        obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcard1
        have hz_s : z ∈ Finset.Icc 1 (2 * m + 2) :=
          P.blocks_subset (List.getLast_mem hne) (hz_eq ▸ Finset.mem_singleton_self z)
        have ht_ne : (Finset.Icc 1 (2 * m + 2) \ P.blocks.getLast hne).Nonempty :=
          Finset.card_pos.mp (by rw [hcard_dl]; omega)
        set M := (Finset.Icc 1 (2 * m + 2) \ P.blocks.getLast hne).max' ht_ne
        have hL₂_single : P.blocks.dropLast.getLast hQne = {M} :=
          getLast_of_eq_append_singleton [(Finset.Icc 1 (2 * m + 2) \ P.blocks.getLast hne).erase M]
            {M} ((OrderedSetPartition.blocks_dropLast P hne).symm.trans hdl_two) hQne
        have hn_lt : ¬ M < z := by simpa [hL₂_single, hz_eq, blockLt_singleton_left] using hLt
        have hm_mem := Finset.max'_mem (Finset.Icc 1 (2 * m + 2) \ P.blocks.getLast hne) ht_ne
        have hm_not : M ∉ P.blocks.getLast hne := (Finset.mem_sdiff.mp hm_mem).2
        have hne_tz : M ≠ z := fun hMz ↦
          hm_not (by rw [hMz, hz_eq]; exact Finset.mem_singleton_self z)
        have hmax_le : M ≤ 2 * m + 2 := (Finset.mem_Icc.mp (Finset.sdiff_subset hm_mem)).2
        have hz_Icc : z ∈ Finset.Icc 1 (2 * m + 1) :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hz_s).1, by omega⟩
        have h2m2_t : 2 * m + 2 ∈ Finset.Icc 1 (2 * m + 2) \ P.blocks.getLast hne := by
          rw [Finset.mem_sdiff, hz_eq, Finset.mem_singleton]
          have := (Finset.mem_Icc.mp hz_Icc).2
          exact ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by omega⟩
        have hmax_eq : M = 2 * m + 2 := le_antisymm hmax_le (Finset.le_max' _ _ h2m2_t)
        have herase_eq : (Finset.Icc 1 (2 * m + 2) \ P.blocks.getLast hne).erase (2 * m + 2) =
            Finset.Icc 1 (2 * m + 1) \ {z} := by
          ext x; rw [hz_eq]; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_Icc,
            Finset.mem_singleton]; omega
        refine ⟨z, hz_Icc, OrderedSetPartition.ext ?_⟩
        rw [← List.dropLast_append_getLast hne, ← OrderedSetPartition.blocks_dropLast P hne,
          hdl_two, hmax_eq, herase_eq, hz_eq, blocks_r2FixedFamily2]; rfl
  · rintro (rfl | ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨decreasingSingletons_mem_validPartitions (by rw [hAB₀]; exact ⟨le_rfl, by omega⟩) _,
        involutionR2_decreasingSingletons A₀ B₀ _⟩
    · exact ⟨(r2FixedFamily1_props hm hA₀ hB₀ hAB₀ ha).1,
        (r2FixedFamily1_props hm hA₀ hB₀ hAB₀ ha).2.1⟩
    · exact ⟨(r2FixedFamily2_props hm hA₀ hB₀ hAB₀ hz).1,
        (r2FixedFamily2_props hm hA₀ hB₀ hAB₀ hz).2.1⟩

/-- Signed partition count difference on `Finset.Icc 1 (2 * m + 2)` when
`A₀ ∪ B₀ = Set.Icc 1 (2 * m)` (`1 ≤ m`): `1 - (2m + 2) - (2m + 1) = -2(2m + 1)`. -/
theorem card_posPartitions_sub_card_negPartitions_truncated {A₀ B₀ : Set ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hA₀ : A₀ ⊆ oddPosSet) (hB₀ : B₀ ⊆ evenPosSet) (hAB₀ : A₀ ∪ B₀ = Set.Icc 1 (2 * m)) :
    ((posPartitions (Finset.Icc 1 (2 * m + 2)) A₀ B₀).card : ℤ) -
        ((negPartitions (Finset.Icc 1 (2 * m + 2)) A₀ B₀).card : ℤ) =
      -2 * (2 * m + 1 : ℤ) := by
  have h1 : 1 ∈ A₀ ∪ B₀ := by rw [hAB₀]; exact ⟨le_rfl, by omega⟩
  have h1notB : 1 ∉ B₀ := fun h ↦ Nat.not_even_one (mem_evenPosSet_iff.mp (hB₀ h)).1
  rw [card_posPartitions_sub_card_negPartitions_eq_sub_fixed (involutionR2 A₀ B₀)
    (fun _ hP ↦ involutionR2_mem_validPartitions h1 hP) (fun _ hP ↦ involutionR2_involutive hP)
    (fun _ hP hne ↦ even_negBlockCount_involutionR2_iff hA₀ hB₀ hP hne)]
  have hpos_eq : ((posPartitions (Finset.Icc 1 (2 * m + 2)) A₀ B₀).filter
      fun P ↦ involutionR2 A₀ B₀ P = P) = {decreasingSingletons (Finset.Icc 1 (2 * m + 2))} := by
    ext P; simp only [Finset.mem_filter, mem_posPartitions_iff, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hPval, hev⟩, hfix⟩ ↦ ?_, fun hEq ↦ ?_⟩
    · rcases (involutionR2_fixed_iff_on_Icc_two_mul_add_two hm hA₀ hB₀ hAB₀ P).mp
          ⟨mem_validPartitions_iff.mpr hPval, hfix⟩ with rfl | ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
      · rfl
      · rw [(r2FixedFamily1_props hm hA₀ hB₀ hAB₀ ha).2.2] at hev; exact (Nat.not_even_one hev).elim
      · rw [(r2FixedFamily2_props hm hA₀ hB₀ hAB₀ hz).2.2] at hev; exact (Nat.not_even_one hev).elim
    · subst hEq
      exact ⟨⟨mem_validPartitions_iff.mp (decreasingSingletons_mem_validPartitions h1 _),
        by rw [negBlockCount_decreasingSingletons h1notB]; exact Even.zero⟩,
        involutionR2_decreasingSingletons A₀ B₀ _⟩
  let F₁ := (Finset.Icc 1 (2 * m + 2)).attach.image fun a ↦ r2FixedFamily1 m hm a.2
  let F₂ := (Finset.Icc 1 (2 * m + 1)).attach.image fun z ↦ r2FixedFamily2 m hm z.2
  have hneg_eq : ((negPartitions (Finset.Icc 1 (2 * m + 2)) A₀ B₀).filter
      fun P ↦ involutionR2 A₀ B₀ P = P) = F₁ ∪ F₂ := by
    ext P; simp only [F₁, F₂, Finset.mem_filter, mem_negPartitions_iff, Finset.mem_union,
      Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨fun ⟨⟨hPval, hodd⟩, hfix⟩ ↦ ?_, ?_⟩
    · rcases (involutionR2_fixed_iff_on_Icc_two_mul_add_two hm hA₀ hB₀ hAB₀ P).mp
          ⟨mem_validPartitions_iff.mpr hPval, hfix⟩ with rfl | ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
      · rw [negBlockCount_decreasingSingletons h1notB] at hodd; exact (Nat.not_odd_zero hodd).elim
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr ⟨z, hz, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩)
      · obtain ⟨hv, hf, hn⟩ := r2FixedFamily1_props hm hA₀ hB₀ hAB₀ ha
        exact ⟨⟨mem_validPartitions_iff.mp hv, by rw [hn]; exact odd_one⟩, hf⟩
      · obtain ⟨hv, hf, hn⟩ := r2FixedFamily2_props hm hA₀ hB₀ hAB₀ hz
        exact ⟨⟨mem_validPartitions_iff.mp hv, by rw [hn]; exact odd_one⟩, hf⟩
  have hdisj_F : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]; rintro P hP₁ hP₂
    rcases Finset.mem_image.mp hP₁ with ⟨⟨a, ha⟩, _, rfl⟩
    rcases Finset.mem_image.mp hP₂ with ⟨⟨z, hz⟩, _, hEq⟩
    have hbs := congrArg OrderedSetPartition.blockSizes hEq
    rw [blockSizes_r2FixedFamily2, blockSizes_r2FixedFamily1] at hbs
    have := (List.cons.inj hbs).1; omega
  have hF₁_card : F₁.card = 2 * m + 2 := by
    rw [Finset.card_image_of_injective]; · simp
    · rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ hEq; ext
      have hbl := congrArg OrderedSetPartition.blocks hEq
      rw [blocks_r2FixedFamily1, blocks_r2FixedFamily1] at hbl
      exact Finset.singleton_injective (List.cons.inj hbl).1
  have hF₂_card : F₂.card = 2 * m + 1 := by
    rw [Finset.card_image_of_injective]; · simp
    · rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hEq; ext
      have hbl := congrArg OrderedSetPartition.blocks hEq
      rw [blocks_r2FixedFamily2, blocks_r2FixedFamily2] at hbl
      exact Finset.singleton_injective
        (List.cons.inj (List.cons.inj (List.cons.inj hbl).2).2).1
  rw [hpos_eq, hneg_eq, Finset.card_singleton, Finset.card_union_of_disjoint hdisj_F,
    hF₁_card, hF₂_card]; push_cast; ring

end Section5_1_FixedPoints

/-! ### Section 5.1: General `A, B` Extension and Theorem 1.6 -/

section Section5_1_Necessary

private def singleBlockIcc (n : ℕ) (hn : 1 ≤ n) : OrderedSetPartition (Finset.Icc 1 n) where
  blocks := [Finset.Icc 1 n]
  nonempty_mem B hB := List.mem_singleton.mp hB ▸ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  pairwise_disjoint := List.pairwise_singleton Disjoint _
  foldr_union_eq := by simp

private lemma negBlockCount_singleBlockIcc (B : Set ℕ) (n : ℕ) (hn : 1 ≤ n) (hB : n ∈ B) :
    negBlockCount B (singleBlockIcc n hn) = 1 := by
  classical
  rw [negBlockCount_def, show (singleBlockIcc n hn).blocks = [Finset.Icc 1 n] from rfl]; simp [hB]

private lemma partition_on_Icc_two_mul_add_two_cases {A B : Set ℕ} {m : ℕ}
    (hmiss : 2 * m + 1 ∉ A ∪ B) {P : OrderedSetPartition (Finset.Icc 1 (2 * m + 2))}
    (hP : P ∈ validPartitions (Finset.Icc 1 (2 * m + 2)) A B) :
    (∀ C ∈ P.blocks, C.card ≤ 2 * m) ∨
      (P = singleBlockIcc (2 * m + 2) (by omega) ∧ 2 * m + 2 ∈ A ∪ B) := by
  by_cases hall : ∀ C ∈ P.blocks, C.card ≤ 2 * m
  · exact Or.inl hall
  · right; push Not at hall; rcases hall with ⟨C, hC, hCgt⟩
    have hC_ab : C.card ∈ A ∪ B := mem_validPartitions_iff.mp hP C hC
    have hC_ne : C.card ≠ 2 * m + 1 := fun h ↦ hmiss (h ▸ hC_ab)
    have hC_le : C.card ≤ 2 * m + 2 := by simpa using Finset.card_le_card (P.blocks_subset hC)
    have hC_card : C.card = 2 * m + 2 := by omega
    have hC_eq : C = Finset.Icc 1 (2 * m + 2) :=
      Finset.eq_of_subset_of_card_le (P.blocks_subset hC) (by simp [hC_card])
    rcases List.append_of_mem hC with ⟨l₁, l₂, hbl⟩
    have hsum := P.sum_blockSizes; rw [OrderedSetPartition.blockSizes_def, hbl] at hsum
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, hC_card,
      Nat.card_Icc] at hsum
    have hl₁ := eq_nil_of_sum_card_eq_zero l₁
      (fun D hD ↦ P.card_pos_of_mem_blocks (by rw [hbl]; exact List.mem_append_left _ hD))
      (by omega)
    have hl₂ := eq_nil_of_sum_card_eq_zero l₂
      (fun D hD ↦ P.card_pos_of_mem_blocks
        (by rw [hbl]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hD)))
      (by omega)
    exact ⟨OrderedSetPartition.ext (by rw [hbl, hl₁, hl₂, hC_eq]; rfl), hC_card ▸ hC_ab⟩

/-- Closed-form `(2m + 2)`-nd exponential coefficient of `(thinnedExp F A B)⁻¹` over any `ℚ`-algebra
`F` when `[1, 2m] ⊆ A ∪ B` and `2m + 1 ∉ A ∪ B`: `c_{2m+2} = -2(2m + 1) - [2m + 2 ∈ B]`. -/
theorem coeff_two_mul_add_two_invOfUnit_thinnedExp_eq_algebra
    {F : Type*} [CommRing F] [Algebra ℚ F] {A B : Set ℕ} {m : ℕ}
    (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet) (h1A : 1 ∈ A)
    (hinit : ∀ k, 1 ≤ k → k < 2 * m + 1 → k ∈ A ∪ B) (hmiss : 2 * m + 1 ∉ A ∪ B) :
    ((2 * m + 2).factorial : F) *
        PowerSeries.coeff (2 * m + 2) (PowerSeries.invOfUnit (PowerSeries.thinnedExp F A B) 1) =
      by classical exact -2 * (2 * m + 1 : F) - (if 2 * m + 2 ∈ B then 1 else 0) := by
  classical
  have hm : 1 ≤ m := by
    by_contra h; have hm0 : m = 0 := by omega
    exact hmiss (hm0 ▸ Or.inl h1A)
  let A₀ := A ∩ Set.Icc 1 (2 * m); let B₀ := B ∩ Set.Icc 1 (2 * m)
  have hA₀ : A₀ ⊆ oddPosSet := Set.inter_subset_left.trans hA
  have hB₀ : B₀ ⊆ evenPosSet := Set.inter_subset_left.trans hB
  have hAB₀ : A₀ ∪ B₀ = Set.Icc 1 (2 * m) := by
    ext k; simp only [A₀, B₀, Set.mem_union, Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun h ↦ h.elim And.right And.right, fun ⟨h1, h2m⟩ ↦
      (hinit k h1 (by omega)).imp (fun hkA ↦ ⟨hkA, h1, h2m⟩) (fun hkB ↦ ⟨hkB, h1, h2m⟩)⟩
  have hval_iff (P : OrderedSetPartition (Finset.Icc 1 (2 * m + 2))) :
      (∀ C ∈ P.blocks, C.card ∈ A₀ ∨ C.card ∈ B₀) ↔
        (∀ C ∈ P.blocks, C.card ∈ A ∨ C.card ∈ B) ∧ ∀ C ∈ P.blocks, C.card ≤ 2 * m := by
    refine ⟨fun h ↦ ⟨fun C hC ↦ (h C hC).imp And.left And.left,
      fun C hC ↦ (h C hC).elim (fun hc ↦ hc.2.2) (fun hc ↦ hc.2.2)⟩, fun ⟨hv, hle⟩ C hC ↦ ?_⟩
    have hIcc : C.card ∈ Set.Icc 1 (2 * m) := ⟨P.card_pos_of_mem_blocks hC, hle C hC⟩
    exact (hv C hC).imp (fun hc ↦ ⟨hc, hIcc⟩) (fun hc ↦ ⟨hc, hIcc⟩)
  have hneg_eq_of_le {P : OrderedSetPartition (Finset.Icc 1 (2 * m + 2))}
      (hle : ∀ C ∈ P.blocks, C.card ≤ 2 * m) : negBlockCount B P = negBlockCount B₀ P := by
    rw [negBlockCount_def, negBlockCount_def]; congr 1; refine List.filter_congr fun C hC ↦ ?_
    simp only [decide_eq_decide, B₀, Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun hCB ↦ ⟨hCB, P.card_pos_of_mem_blocks hC, hle C hC⟩, And.left⟩
  have h2m2_notA : 2 * m + 2 ∉ A := fun h ↦ Nat.not_even_iff_odd.mpr (hA h) ⟨m + 1, by ring⟩
  have hpos_eq : posPartitions (Finset.Icc 1 (2 * m + 2)) A B =
      posPartitions (Finset.Icc 1 (2 * m + 2)) A₀ B₀ := by
    ext P; simp only [mem_posPartitions_iff, hval_iff]
    refine ⟨fun ⟨hPval, hev⟩ ↦ ?_, fun ⟨⟨hPval, hle⟩, hev⟩ ↦ ⟨hPval, by rwa [hneg_eq_of_le hle]⟩⟩
    rcases partition_on_Icc_two_mul_add_two_cases hmiss (mem_validPartitions_iff.mpr hPval) with
        hle | ⟨rfl, h2m2⟩
    · exact ⟨⟨hPval, hle⟩, by rwa [← hneg_eq_of_le hle]⟩
    · rw [negBlockCount_singleBlockIcc B (2 * m + 2) (by omega) (h2m2.resolve_left h2m2_notA)]
        at hev
      exact (Nat.not_even_one hev).elim
  have hneg_iff (P : OrderedSetPartition (Finset.Icc 1 (2 * m + 2))) :
      P ∈ negPartitions (Finset.Icc 1 (2 * m + 2)) A B ↔
        P ∈ negPartitions (Finset.Icc 1 (2 * m + 2)) A₀ B₀ ∨
          (2 * m + 2 ∈ B ∧ P = singleBlockIcc (2 * m + 2) (by omega)) := by
    simp only [mem_negPartitions_iff, hval_iff]
    refine ⟨fun ⟨hPval, hodd⟩ ↦ ?_, ?_⟩
    · rcases partition_on_Icc_two_mul_add_two_cases hmiss (mem_validPartitions_iff.mpr hPval) with
          hle | ⟨rfl, h2m2⟩
      · exact Or.inl ⟨⟨hPval, hle⟩, by rwa [← hneg_eq_of_le hle]⟩
      · exact Or.inr ⟨h2m2.resolve_left h2m2_notA, rfl⟩
    · rintro (⟨⟨hPval, hle⟩, hodd⟩ | ⟨h2m2B, rfl⟩)
      · exact ⟨hPval, by rwa [hneg_eq_of_le hle]⟩
      · exact ⟨fun C hC ↦ by rw [List.mem_singleton.mp hC]; simpa using Or.inr h2m2B,
          by rw [negBlockCount_singleBlockIcc B (2 * m + 2) (by omega) h2m2B]; exact odd_one⟩
  have hneg_card : (negPartitions (Finset.Icc 1 (2 * m + 2)) A B).card =
      (negPartitions (Finset.Icc 1 (2 * m + 2)) A₀ B₀).card +
        (if 2 * m + 2 ∈ B then 1 else 0) := by
    have hS_not : singleBlockIcc (2 * m + 2) (by omega) ∉
        negPartitions (Finset.Icc 1 (2 * m + 2)) A₀ B₀ := by
      rw [mem_negPartitions_iff, hval_iff, not_and]; intro ⟨_, hle⟩ _
      have := hle (Finset.Icc 1 (2 * m + 2)) (by simp [singleBlockIcc])
      rw [Nat.card_Icc] at this; omega
    by_cases h2m2B : 2 * m + 2 ∈ B
    · have hins : negPartitions (Finset.Icc 1 (2 * m + 2)) A B =
          insert (singleBlockIcc (2 * m + 2) (by omega))
            (negPartitions (Finset.Icc 1 (2 * m + 2)) A₀ B₀) := by
        ext P; simp [Finset.mem_insert, hneg_iff P, h2m2B, or_comm]
      rw [hins, Finset.card_insert_of_notMem hS_not]; simp [h2m2B]
    · have hsame : negPartitions (Finset.Icc 1 (2 * m + 2)) A B =
          negPartitions (Finset.Icc 1 (2 * m + 2)) A₀ B₀ := by
        ext P; simp [hneg_iff P, h2m2B]
      rw [hsame]; simp [h2m2B]
  rw [factorial_mul_coeff_invOfUnit_thinnedExp_eq_sub (disjoint_oddPosSet_evenPosSet.mono hA hB)
      (Finset.Icc 1 (2 * m + 2)) (by simp), hpos_eq, hneg_card]
  have htrunc := congrArg (Int.cast : ℤ → F)
    (card_posPartitions_sub_card_negPartitions_truncated hm hA₀ hB₀ hAB₀)
  push_cast at htrunc ⊢
  by_cases h2m2B : 2 * m + 2 ∈ B <;> simp only [h2m2B, ↓reduceIte] <;> linear_combination htrunc

/-- Closed-form `(2m + 2)`-nd exponential coefficient of `(thinnedExp ℚ A B)⁻¹` when
`[1, 2m] ⊆ A ∪ B` and `2m + 1 ∉ A ∪ B`. -/
theorem coeff_two_mul_add_two_invOfUnit_thinnedExp_eq {A B : Set ℕ} {m : ℕ}
    (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet) (h1A : 1 ∈ A)
    (hinit : ∀ k, 1 ≤ k → k < 2 * m + 1 → k ∈ A ∪ B) (hmiss : 2 * m + 1 ∉ A ∪ B) :
    ((2 * m + 2).factorial : ℚ) *
        PowerSeries.coeff (2 * m + 2) (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1) =
      by classical exact -2 * (2 * m + 1 : ℚ) - (if 2 * m + 2 ∈ B then 1 else 0) :=
  coeff_two_mul_add_two_invOfUnit_thinnedExp_eq_algebra hA hB h1A hinit hmiss

/-- Necessary condition for nonnegativity (over `ℚ`): if `A ⊆ oddPosSet`, `B ⊆ evenPosSet`,
`1 ∈ A`, and the smallest positive integer absent from `A ∪ B` is `2m + 1`, then the `(2m + 2)`-nd
coefficient of `(thinnedExp ℚ A B)⁻¹` is strictly negative. -/
theorem thm_necessary {A B : Set ℕ} {m : ℕ}
    (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet) (h1A : 1 ∈ A)
    (hinit : ∀ k, 1 ≤ k → k < 2 * m + 1 → k ∈ A ∪ B) (hmiss : 2 * m + 1 ∉ A ∪ B) :
    PowerSeries.coeff (2 * m + 2) (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1) < 0 := by
  classical
  have hEq := coeff_two_mul_add_two_invOfUnit_thinnedExp_eq hA hB h1A hinit hmiss
  have hfac_pos : (0 : ℚ) < ((2 * m + 2).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hrhs_neg : (-2 * (2 * m + 1 : ℚ) - (if 2 * m + 2 ∈ B then 1 else 0)) < 0 := by
    by_cases h : 2 * m + 2 ∈ B <;> simp [h] <;> linarith
  exact neg_of_mul_neg_right (by rwa [hEq]) hfac_pos.le

/-- Necessary condition for nonnegativity (over `ℝ`): if `A ⊆ oddPosSet`, `B ⊆ evenPosSet`,
`1 ∈ A`, and the smallest positive integer absent from `A ∪ B` is `2m + 1`, then the scaled
`(2m + 2)`-nd coefficient of `(thinnedExp ℝ A B)⁻¹` is strictly negative. -/
theorem thm_necessary_real {A B : Set ℕ} {m : ℕ}
    (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet) (h1A : 1 ∈ A)
    (hinit : ∀ k, 1 ≤ k → k < 2 * m + 1 → k ∈ A ∪ B) (hmiss : 2 * m + 1 ∉ A ∪ B) :
    ((2 * m + 2).factorial : ℝ) *
      PowerSeries.coeff (2 * m + 2)
        (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℝ A B) 1) < 0 := by
  classical
  rw [coeff_two_mul_add_two_invOfUnit_thinnedExp_eq_algebra hA hB h1A hinit hmiss]
  by_cases h : 2 * m + 2 ∈ B <;> simp [h] <;> linarith

/-- If `A ⊆ oddPosSet`, `B ⊆ evenPosSet`, `1 ∈ A`, and the smallest positive integer absent from
`A ∪ B` is `2m + 1`, then `(thinnedExp ℚ A B)⁻¹` does not have nonnegative coefficients. -/
theorem not_hasNonnegCoeffs_invOfUnit_thinnedExp_of_smallest_missing_odd {A B : Set ℕ} {m : ℕ}
    (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet) (h1A : 1 ∈ A)
    (hinit : ∀ k, 1 ≤ k → k < 2 * m + 1 → k ∈ A ∪ B) (hmiss : 2 * m + 1 ∉ A ∪ B) :
    ¬ PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1) := by
  rw [PowerSeries.hasNonnegCoeffs_iff]; intro hnonneg
  exact (not_lt_of_ge (hnonneg (2 * m + 2))) (thm_necessary hA hB h1A hinit hmiss)

end Section5_1_Necessary

/-! ### Section 5.2: Sufficient Condition Limitations via Combinatorial Algorithm -/

section Section5_2_Limitations

/-- Singleton odd index set `{1}` used in the permutation-preserving involution counterexample on
`Finset.Icc 1 5`. -/
def limitationOddSet : Set ℕ := {1}

/-- Definitional unfolding of `limitationOddSet`. -/
theorem limitationOddSet_def : limitationOddSet = {1} := by rfl

@[simp, grind =] theorem mem_limitationOddSet_iff {a : ℕ} : a ∈ limitationOddSet ↔ a = 1 := by rfl

/-- `limitationOddSet` is contained in `oddPosSet`. -/
theorem limitationOddSet_subset_oddPosSet : limitationOddSet ⊆ oddPosSet := by
  rintro a rfl; exact odd_one

/-- `1 ∈ limitationOddSet`. -/
theorem one_mem_limitationOddSet : 1 ∈ limitationOddSet := by rfl

/-- Even index set `{b : ℕ | Even b ∧ 4 ≤ b}` (`{4, 6, 8, ...}`) used in the
permutation-preserving involution counterexample on `Finset.Icc 1 5`. -/
def limitationEvenSet : Set ℕ := {b : ℕ | Even b ∧ 4 ≤ b}

/-- Definitional unfolding of `limitationEvenSet`. -/
theorem limitationEvenSet_def : limitationEvenSet = {b : ℕ | Even b ∧ 4 ≤ b} := by rfl

@[simp, grind =] theorem mem_limitationEvenSet_iff {b : ℕ} :
    b ∈ limitationEvenSet ↔ Even b ∧ 4 ≤ b := by rfl

/-- `limitationEvenSet` is contained in `evenPosSet`. -/
theorem limitationEvenSet_subset_evenPosSet : limitationEvenSet ⊆ evenPosSet :=
  fun _ ⟨hev, h4⟩ ↦ ⟨hev, by omega⟩

/-- `(limitationOddSet, limitationEvenSet)` has `1 ∈ limitationOddSet` and smallest missing
positive integer `2 = 2 * 1` (odd-ended initial interval `[1, 1]`). -/
theorem limitationSets_satisfy_conj_hypotheses :
    limitationOddSet ⊆ oddPosSet ∧ limitationEvenSet ⊆ evenPosSet ∧ 1 ∈ limitationOddSet ∧
      (∀ k, 1 ≤ k → k < 2 * 1 → k ∈ limitationOddSet ∪ limitationEvenSet) ∧
      2 * 1 ∉ limitationOddSet ∪ limitationEvenSet := by
  refine ⟨limitationOddSet_subset_oddPosSet, limitationEvenSet_subset_evenPosSet,
    one_mem_limitationOddSet, fun k h1 hlt ↦ Or.inl (mem_limitationOddSet_iff.mpr (by omega)), ?_⟩
  simp only [Set.mem_union, mem_limitationOddSet_iff, mem_limitationEvenSet_iff]; omega

private def limitationIdSingleton : OrderedSetPartition (Finset.Icc 1 5) :=
  ⟨[{1}, {2}, {3}, {4}, {5}], by decide, by decide, by decide⟩
private def limitationIdOneFour : OrderedSetPartition (Finset.Icc 1 5) :=
  ⟨[{1}, {2, 3, 4, 5}], by decide, by decide, by decide⟩
private def limitationIdFourOne : OrderedSetPartition (Finset.Icc 1 5) :=
  ⟨[{1, 2, 3, 4}, {5}], by decide, by decide, by decide⟩

private lemma blocks_limitationIdSingleton :
    limitationIdSingleton.blocks = [{1}, {2}, {3}, {4}, {5}] := rfl
private lemma blocks_limitationIdOneFour :
    limitationIdOneFour.blocks = [{1}, {2, 3, 4, 5}] := rfl
private lemma blocks_limitationIdFourOne :
    limitationIdFourOne.blocks = [{1, 2, 3, 4}, {5}] := rfl

private def reconstructBlocks : List ℕ → List ℕ → List (Finset ℕ)
  | [], _ => []
  | k :: ks, w => (w.take k).toFinset :: reconstructBlocks ks (w.drop k)

private lemma reconstructBlocks_blockSizes :
    ∀ L : List (Finset ℕ),
      reconstructBlocks (L.map Finset.card) (L.flatMap fun C ↦ C.sort (· ≤ ·)) = L
  | [] => rfl
  | C :: rest => by
    have hlen : (C.sort (· ≤ ·)).length = C.card := Finset.length_sort _
    simp only [List.map_cons, List.flatMap_cons, reconstructBlocks]
    rw [← hlen, List.take_left, List.drop_left, Finset.sort_toFinset,
      reconstructBlocks_blockSizes rest]

private lemma underlyingPerm_eq_one_iff {n : ℕ} (P : OrderedSetPartition (Finset.Icc 1 n)) :
    orderedSetPartitionUnderlyingPerm P = 1 ↔
      P.sortedUnderlying = (List.range n).map (· + 1) := by
  have hlen : P.sortedUnderlying.length = n := by
    rw [OrderedSetPartition.length_sortedUnderlying, Nat.card_Icc]; omega
  refine ⟨fun h1 ↦ List.ext_getElem (by simp [hlen]) fun i hi₁ _ ↦ ?_, fun hEq ↦ ?_⟩
  · have hi : i < n := by simpa [hlen] using hi₁
    have happ := orderedSetPartitionUnderlyingPerm_apply P ⟨i, hi⟩
    rw [h1] at happ; simpa using happ.symm
  · ext ⟨i, hi⟩
    have happ : (orderedSetPartitionUnderlyingPerm P ⟨i, hi⟩).val + 1 =
        P.sortedUnderlying[i]'(by rw [hlen]; exact hi) :=
      orderedSetPartitionUnderlyingPerm_apply P ⟨i, hi⟩
    have hget : P.sortedUnderlying[i]'(by rw [hlen]; exact hi) = i + 1 := by simp [hEq]
    simp only [Equiv.Perm.coe_one, id_eq]; omega

private lemma valid_identity_fiber_iff (P : OrderedSetPartition (Finset.Icc 1 5)) :
    ((∀ C ∈ P.blocks, C.card ∈ limitationOddSet ∨ C.card ∈ limitationEvenSet) ∧
        orderedSetPartitionUnderlyingPerm P = 1) ↔
      P = limitationIdSingleton ∨ P = limitationIdOneFour ∨ P = limitationIdFourOne := by
  rw [underlyingPerm_eq_one_iff, show (List.range 5).map (· + 1) = [1, 2, 3, 4, 5] by decide]
  refine ⟨fun ⟨hval, hsort⟩ ↦ ?_, ?_⟩
  · have hcards : ∀ k ∈ P.blockSizes, k = 1 ∨ k = 4 := by
      intro k hk; rw [OrderedSetPartition.blockSizes_def] at hk
      rcases List.mem_map.mp hk with ⟨C, hC, rfl⟩
      have hle : C.card ≤ 5 := by simpa using Finset.card_le_card (P.blocks_subset hC)
      exact (hval C hC).imp id fun ⟨⟨j, hj⟩, h4⟩ ↦ by omega
    have hsum : P.blockSizes.sum = 5 := by simp [P.sum_blockSizes]
    have hnil_of_zero (r : List ℕ) (hr : ∀ k ∈ r, k = 1 ∨ k = 4) (h0 : r.sum = 0) : r = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun k hk ↦ by
        have hkpos : 1 ≤ k := by rcases hr k hk with rfl | rfl <;> omega
        have := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) k hk; omega
    have hbs_cases : P.blockSizes = [1, 1, 1, 1, 1] ∨ P.blockSizes = [1, 4] ∨
        P.blockSizes = [4, 1] := by
      rcases hbs : P.blockSizes with _ | ⟨k₁, r₁⟩; · simp [hbs] at hsum
      rcases hcards k₁ (by simp [hbs]) with rfl | rfl
      · rcases r₁ with _ | ⟨k₂, r₂⟩; · simp [hbs] at hsum
        rcases hcards k₂ (by simp [hbs]) with rfl | rfl
        · left
          have hall1 : ∀ k ∈ r₂, k = 1 := fun k hk ↦
            (hcards k (by simp [hbs, hk])).resolve_right fun h4 ↦ by
              have := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) k hk
              rw [h4] at this; simp [hbs] at hsum; omega
          have hrep : r₂ = List.replicate r₂.length 1 := List.eq_replicate_iff.mpr ⟨rfl, hall1⟩
          rw [hrep] at hbs ⊢; simp [hbs] at hsum; rw [show r₂.length = 3 by omega]; rfl
        · right; left; rw [hnil_of_zero r₂ (fun k hk ↦ hcards k (by simp [hbs, hk]))
            (by simp [hbs] at hsum; omega)]
      · right; right
        rcases r₁ with _ | ⟨k₂, r₂⟩; · simp [hbs] at hsum
        rcases hcards k₂ (by simp [hbs]) with rfl | rfl
        · rw [hnil_of_zero r₂ (fun k hk ↦ hcards k (by simp [hbs, hk]))
            (by simp [hbs] at hsum; omega)]
        · simp [hbs] at hsum; omega
    have hrec := reconstructBlocks_blockSizes P.blocks
    rw [← OrderedSetPartition.blockSizes_def, ← OrderedSetPartition.sortedUnderlying_def,
      hsort] at hrec
    rcases hbs_cases with hbs | hbs | hbs
    · left; ext1; rw [← hrec, hbs, blocks_limitationIdSingleton]; decide
    · right; left; ext1; rw [← hrec, hbs, blocks_limitationIdOneFour]; decide
    · right; right; ext1; rw [← hrec, hbs, blocks_limitationIdFourOne]; decide
  · have h1mem : 1 ∈ limitationOddSet ∨ 1 ∈ limitationEvenSet := Or.inl rfl
    have h4mem : 4 ∈ limitationOddSet ∨ 4 ∈ limitationEvenSet := Or.inr ⟨⟨2, rfl⟩, le_rfl⟩
    have hs2345 : ({2, 3, 4, 5} : Finset ℕ).sort (· ≤ ·) = [2, 3, 4, 5] :=
      eq_of_pairwise_lt_toFinset_eq (pairwise_lt_sort _) (by decide)
        (by rw [Finset.sort_toFinset]; decide)
    have hs1234 : ({1, 2, 3, 4} : Finset ℕ).sort (· ≤ ·) = [1, 2, 3, 4] :=
      eq_of_pairwise_lt_toFinset_eq (pairwise_lt_sort _) (by decide)
        (by rw [Finset.sort_toFinset]; decide)
    rintro (rfl | rfl | rfl)
    · refine ⟨fun C hC ↦ ?_, by rw [OrderedSetPartition.sortedUnderlying_def,
          blocks_limitationIdSingleton]; simp [Finset.sort_singleton]⟩
      rw [blocks_limitationIdSingleton] at hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl | rfl | rfl <;> exact h1mem
    · refine ⟨fun C hC ↦ ?_, by rw [OrderedSetPartition.sortedUnderlying_def,
          blocks_limitationIdOneFour]; simp [Finset.sort_singleton, hs2345]⟩
      rw [blocks_limitationIdOneFour] at hC
      rcases List.mem_cons.mp hC with rfl | hC
      · exact h1mem
      · rw [List.mem_singleton.mp hC, show ({2, 3, 4, 5} : Finset ℕ).card = 4 by decide]
        exact h4mem
    · refine ⟨fun C hC ↦ ?_, by rw [OrderedSetPartition.sortedUnderlying_def,
          blocks_limitationIdFourOne]; simp [Finset.sort_singleton, hs1234]⟩
      rw [blocks_limitationIdFourOne] at hC
      rcases List.mem_cons.mp hC with rfl | hC
      · rw [show ({1, 2, 3, 4} : Finset ℕ).card = 4 by decide]; exact h4mem
      · rw [List.mem_singleton.mp hC]; exact h1mem

private lemma negBlockCount_limitation_witnesses :
    negBlockCount limitationEvenSet limitationIdSingleton = 0 ∧
      negBlockCount limitationEvenSet limitationIdOneFour = 1 ∧
      negBlockCount limitationEvenSet limitationIdFourOne = 1 := by
  classical
  have hfilt (l : List ℕ) : (l.filter fun k ↦ k ∈ limitationEvenSet) =
      l.filter fun k ↦ decide (k % 2 = 0 ∧ 4 ≤ k) :=
    List.filter_congr fun k _ ↦ by simp [mem_limitationEvenSet_iff, Nat.even_iff]
  have hbs₀ : limitationIdSingleton.blockSizes = [1, 1, 1, 1, 1] := by
    rw [OrderedSetPartition.blockSizes_def, blocks_limitationIdSingleton]; decide
  have hbs₁ : limitationIdOneFour.blockSizes = [1, 4] := by
    rw [OrderedSetPartition.blockSizes_def, blocks_limitationIdOneFour]; decide
  have hbs₂ : limitationIdFourOne.blockSizes = [4, 1] := by
    rw [OrderedSetPartition.blockSizes_def, blocks_limitationIdFourOne]; decide
  exact ⟨by rw [negBlockCount_eq_length_filter_blockSizes, hbs₀, hfilt]; decide,
    by rw [negBlockCount_eq_length_filter_blockSizes, hbs₁, hfilt]; decide,
    by rw [negBlockCount_eq_length_filter_blockSizes, hbs₂, hfilt]; decide⟩

/-- On `Finset.Icc 1 5` with `(limitationOddSet, limitationEvenSet)` and underlying permutation
`σ = 1`, there is `1` positive partition (`[{1}, {2}, {3}, {4}, {5}]`) and `2` negative partitions
(`[{1}, {2, 3, 4, 5}]`, `[{1, 2, 3, 4}, {5}]`), giving net signed fiber count `1 - 2 = -1`. -/
theorem limitation_identity_fiber_signed_count :
    ((posPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet).filter
        fun P ↦ orderedSetPartitionUnderlyingPerm P = 1).card = 1 ∧
      ((negPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet).filter
        fun P ↦ orderedSetPartitionUnderlyingPerm P = 1).card = 2 ∧
      ((((posPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet).filter
          fun P ↦ orderedSetPartitionUnderlyingPerm P = 1).card : ℤ) -
        (((negPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet).filter
          fun P ↦ orderedSetPartitionUnderlyingPerm P = 1).card : ℤ)) = -1 := by
  obtain ⟨hn0, hn1, hn2⟩ := negBlockCount_limitation_witnesses
  have hpos_set : ((posPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet).filter
      fun P ↦ orderedSetPartitionUnderlyingPerm P = 1) = {limitationIdSingleton} := by
    ext P; simp only [Finset.mem_filter, mem_posPartitions_iff, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hPval, hev⟩, hperm⟩ ↦ ?_, fun hEq ↦ ?_⟩
    · rcases (valid_identity_fiber_iff P).mp ⟨hPval, hperm⟩ with rfl | rfl | rfl
      · rfl
      · rw [hn1] at hev; exact (Nat.not_even_one hev).elim
      · rw [hn2] at hev; exact (Nat.not_even_one hev).elim
    · subst hEq; have hv := (valid_identity_fiber_iff limitationIdSingleton).mpr (Or.inl rfl)
      exact ⟨⟨hv.1, by rw [hn0]; exact Even.zero⟩, hv.2⟩
  have hneg_set : ((negPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet).filter
      fun P ↦ orderedSetPartitionUnderlyingPerm P = 1) =
      {limitationIdOneFour, limitationIdFourOne} := by
    ext P; simp only [Finset.mem_filter, mem_negPartitions_iff, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨⟨hPval, hodd⟩, hperm⟩ ↦ ?_, fun hEq ↦ ?_⟩
    · rcases (valid_identity_fiber_iff P).mp ⟨hPval, hperm⟩ with rfl | rfl | rfl
      · rw [hn0] at hodd; exact (Nat.not_odd_zero hodd).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases hEq with rfl | rfl
      · have hv := (valid_identity_fiber_iff limitationIdOneFour).mpr (Or.inr (Or.inl rfl))
        exact ⟨⟨hv.1, by rw [hn1]; exact odd_one⟩, hv.2⟩
      · have hv := (valid_identity_fiber_iff limitationIdFourOne).mpr (Or.inr (Or.inr rfl))
        exact ⟨⟨hv.1, by rw [hn2]; exact odd_one⟩, hv.2⟩
  have hne_14_41 : limitationIdOneFour ≠ limitationIdFourOne := fun h ↦ by
    have hbs := congrArg OrderedSetPartition.blockSizes h
    rw [OrderedSetPartition.blockSizes_def, OrderedSetPartition.blockSizes_def,
      blocks_limitationIdOneFour, blocks_limitationIdFourOne] at hbs
    have h14 : (1 : ℕ) = 4 := by simpa using (List.cons.inj hbs).1
    omega
  have hc_pos : ((posPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet).filter
      fun P ↦ orderedSetPartitionUnderlyingPerm P = 1).card = 1 := by
    rw [hpos_set, Finset.card_singleton]
  have hc_neg : ((negPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet).filter
      fun P ↦ orderedSetPartitionUnderlyingPerm P = 1).card = 2 := by
    rw [hneg_set, Finset.card_pair hne_14_41]
  exact ⟨hc_pos, hc_neg, by rw [hc_pos, hc_neg]; norm_num⟩

private lemma card_fiber_pos_add_neg_fixed_eq {n : ℕ} {A B : Set ℕ} (σ : Equiv.Perm (Fin n))
    (τ : OrderedSetPartition (Finset.Icc 1 n) → OrderedSetPartition (Finset.Icc 1 n))
    (hmem : ∀ P ∈ validPartitions (Finset.Icc 1 n) A B, τ P ∈ validPartitions (Finset.Icc 1 n) A B)
    (hinv : ∀ P ∈ validPartitions (Finset.Icc 1 n) A B, τ (τ P) = P)
    (hperm : ∀ P ∈ validPartitions (Finset.Icc 1 n) A B,
      orderedSetPartitionUnderlyingPerm (τ P) = orderedSetPartitionUnderlyingPerm P)
    (hsign : ∀ P ∈ validPartitions (Finset.Icc 1 n) A B, τ P ≠ P →
      (Even (negBlockCount B P) ↔ Odd (negBlockCount B (τ P)))) :
    ((posPartitions (Finset.Icc 1 n) A B).filter
        fun P ↦ orderedSetPartitionUnderlyingPerm P = σ).card +
      (((negPartitions (Finset.Icc 1 n) A B).filter
        fun P ↦ orderedSetPartitionUnderlyingPerm P = σ).filter fun P ↦ τ P = P).card =
    ((negPartitions (Finset.Icc 1 n) A B).filter
        fun P ↦ orderedSetPartitionUnderlyingPerm P = σ).card +
      (((posPartitions (Finset.Icc 1 n) A B).filter
        fun P ↦ orderedSetPartitionUnderlyingPerm P = σ).filter fun P ↦ τ P = P).card := by
  let Fpos := (posPartitions (Finset.Icc 1 n) A B).filter
    fun P ↦ orderedSetPartitionUnderlyingPerm P = σ
  let Fneg := (negPartitions (Finset.Icc 1 n) A B).filter
    fun P ↦ orderedSetPartitionUnderlyingPerm P = σ
  have hbij : (Fpos.filter fun P ↦ ¬ (τ P = P)).card = (Fneg.filter fun P ↦ ¬ (τ P = P)).card := by
    refine Finset.card_bij (fun P _ ↦ τ P) ?_ ?_ ?_
    · intro P hP; rcases Finset.mem_filter.mp hP with ⟨hPf, hPne⟩
      rcases Finset.mem_filter.mp hPf with ⟨hPpos, hPp⟩
      have hPv := mem_validPartitions_iff.mpr (mem_posPartitions_iff.mp hPpos).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_negPartitions_iff.mpr ⟨mem_validPartitions_iff.mp (hmem P hPv),
          (hsign P hPv hPne).mp (mem_posPartitions_iff.mp hPpos).2⟩, (hperm P hPv).trans hPp⟩,
        by rw [hinv P hPv]; exact Ne.symm hPne⟩
    · intro P₁ hP₁ P₂ hP₂ hEq
      have h1 := mem_validPartitions_iff.mpr (mem_posPartitions_iff.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hP₁).1).1).1
      have h2 := mem_validPartitions_iff.mpr (mem_posPartitions_iff.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hP₂).1).1).1
      rw [← hinv P₁ h1, ← hinv P₂ h2, hEq]
    · intro Q hQ; rcases Finset.mem_filter.mp hQ with ⟨hQf, hQne⟩
      rcases Finset.mem_filter.mp hQf with ⟨hQneg, hQp⟩
      have hQv := mem_validPartitions_iff.mpr (mem_negPartitions_iff.mp hQneg).1
      have hτev : Even (negBlockCount B (τ Q)) := by
        by_contra hnot
        exact Nat.not_odd_iff_even.mpr ((hsign Q hQv hQne).mpr (Nat.not_even_iff_odd.mp hnot))
          (mem_negPartitions_iff.mp hQneg).2
      exact ⟨τ Q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_posPartitions_iff.mpr ⟨mem_validPartitions_iff.mp (hmem Q hQv), hτev⟩,
          (hperm Q hQv).trans hQp⟩, by rw [hinv Q hQv]; exact Ne.symm hQne⟩, hinv Q hQv⟩
  have h1 := Finset.card_filter_add_card_filter_not (s := Fpos) (fun P ↦ τ P = P)
  have h2 := Finset.card_filter_add_card_filter_not (s := Fneg) (fun P ↦ τ P = P)
  dsimp only [Fpos, Fneg] at hbij h1 h2; omega

/-- Any permutation-preserving sign-reversing involution on
`validPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet` has at least one negative
fixed point on the identity-permutation fiber. -/
theorem exists_negFixed_of_permPreserving_involution
    (τ : OrderedSetPartition (Finset.Icc 1 5) → OrderedSetPartition (Finset.Icc 1 5))
    (hmem : ∀ P ∈ validPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet,
      τ P ∈ validPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet)
    (hinv : ∀ P ∈ validPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet,
      τ (τ P) = P)
    (hperm : ∀ P ∈ validPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet,
      orderedSetPartitionUnderlyingPerm (τ P) = orderedSetPartitionUnderlyingPerm P)
    (hsign : ∀ P ∈ validPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet,
      τ P ≠ P → (Even (negBlockCount limitationEvenSet P) ↔
        Odd (negBlockCount limitationEvenSet (τ P)))) :
    ∃ P ∈ negPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet,
      orderedSetPartitionUnderlyingPerm P = 1 ∧ τ P = P := by
  have hbal := card_fiber_pos_add_neg_fixed_eq (1 : Equiv.Perm (Fin 5)) τ hmem hinv hperm hsign
  obtain ⟨hc_pos, hc_neg, _⟩ := limitation_identity_fiber_signed_count
  rw [hc_pos, hc_neg] at hbal
  have hpos_card : 0 < (((negPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet).filter
      fun P ↦ orderedSetPartitionUnderlyingPerm P = 1).filter fun P ↦ τ P = P).card := by omega
  obtain ⟨P, hP⟩ := Finset.card_pos.mp hpos_card
  rcases Finset.mem_filter.mp hP with ⟨hPf, hfix⟩
  rcases Finset.mem_filter.mp hPf with ⟨hPneg, hPp⟩
  exact ⟨P, hPneg, hPp, hfix⟩

/-- No sign-reversing involution on
`validPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet` preserving
`orderedSetPartitionUnderlyingPerm` can have all of its fixed points in `posPartitions`. -/
theorem not_exists_permPreserving_posFixed_involution :
    ¬ ∃ τ : OrderedSetPartition (Finset.Icc 1 5) → OrderedSetPartition (Finset.Icc 1 5),
      (∀ P ∈ validPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet,
        τ P ∈ validPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet) ∧
      (∀ P ∈ validPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet,
        τ (τ P) = P) ∧
      (∀ P ∈ validPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet,
        orderedSetPartitionUnderlyingPerm (τ P) = orderedSetPartitionUnderlyingPerm P) ∧
      (∀ P ∈ validPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet,
        τ P ≠ P → (Even (negBlockCount limitationEvenSet P) ↔
          Odd (negBlockCount limitationEvenSet (τ P)))) ∧
      (∀ P ∈ validPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet,
        τ P = P → P ∈ posPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet) := by
  rintro ⟨τ, hmem, hinv, hperm, hsign, hfix_pos⟩
  obtain ⟨P, hPneg, _, hfix⟩ :=
    exists_negFixed_of_permPreserving_involution τ hmem hinv hperm hsign
  have hPval := mem_validPartitions_iff.mpr (mem_negPartitions_iff.mp hPneg).1
  exact Finset.disjoint_left.mp
    (disjoint_posPartitions_negPartitions (Finset.Icc 1 5) limitationOddSet limitationEvenSet)
    (hfix_pos P hPval hfix) hPneg

end Section5_2_Limitations

end Papers.arxiv_2303_14057
