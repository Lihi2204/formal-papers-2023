module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Engbers, David Galvin, and Cliff Smyth (Clifford Smyth),
"Reciprocals of thinned exponential series", arXiv:2303.14057v2 (4-arxiv-submission-2.tex,
2023-03-24), https://arxiv.org/abs/2303.14057v2. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_14057.CombinatorialR2

/-!
# Run-Weight Permutation Interpretation and Section 3.3 Specializations (`r = 2`)

Formalization of run weights `w_ℓ` and permutation weights `w_σ` (Definitions 3.8–3.9,
Lemma 3.10 , Corollary 3.12 ), Gessel `[2m - 1]`
truncation recovery, unthinned recovery, and the `{1} ∪ [5, ∞)` run-weight discrepancy and repair
(Example 3.14) from Engbers, Galvin, and Smyth, *"Reciprocals of thinned exponential series"*
([arXiv:2303.14057v2](https://arxiv.org/abs/2303.14057v2), `4-arxiv-submission-2.tex`), proved
under standard Lean axioms.

## Main declarations & source correspondence (`4-arxiv-submission-2.tex`)
- **Sec. 3.2, Defs. 3.8–3.9,  (Lem. 3.10) &
  (Cor. 3.12, ll. 444–483)**: `weightR2`, `weightR2_eq_card_singleRunPartitions`,
  `permWeightR2`, `lem_w_sigma`, `cor_perminterp`.
- **Sec. 3.3, Gessel `[2m - 1]` (ll. 488–499)**: `gessel_truncation_weightR2`,
  `gessel_truncation_recovery`.
- **Sec. 3.3, unthinned recovery (ll. 526–527)**: `unthinned_weightR2`, `unthinned_perm_interp`.
- **Sec. 3.3, Example 3.14 (ll. 531–534)**: `example_3_14_weightR2_repaired`,
  `errata_example_3_14_weight_seven`, `errata_example_3_14_third_fixed_partition`.

## Formalization notes
In Section 3.3 (`4-arxiv-submission-2.tex`, Example 3.14, ll. 531–534, `arXiv:2303.14057v2`), for
`A ∪ B = {1} ∪ [5, ∞)`, the formula `w_ℓ = ⌊ℓ / 5⌋ + 1` overlooks that `1` is a top endpoint
(`2 ∉ A ∪ B`) so adjacent singletons form freeze-skip pairs: at `ℓ = 7`, `12345/6/7` (`[5, 1, 1]`)
is a third good single-run partition alongside `1/2/3/4/5/6/7` and `1/2/34567`, giving
`w_7 = 3 ≠ ⌊7 / 5⌋ + 1 = 2` (`errata_example_3_14_weight_seven`,
`errata_example_3_14_third_fixed_partition`); repaired for all `ℓ` in
`example_3_14_weightR2_repaired`.
-/

public section
namespace Papers.arxiv_2303_14057
open Combinatorics

/-! ### Run Weights, Permutation Weights, Lemma 3.10, and Corollary 3.12 -/
section RunAndPermutationWeights

private noncomputable def goodRunCompositions (A B : Set ℕ) (ℓ : ℕ) : Finset (List ℕ) :=
  @Finset.filter _ (IsGoodRunSizes A B) (fun K ↦ Classical.propDecidable (IsGoodRunSizes A B K))
    (posCompositions ℓ)
private lemma mem_goodRunCompositions_iff {A B : Set ℕ} {ℓ : ℕ} {K : List ℕ} :
    K ∈ goodRunCompositions A B ℓ ↔ K ∈ posCompositions ℓ ∧ IsGoodRunSizes A B K :=
  @Finset.mem_filter _ _ (fun L ↦ Classical.propDecidable (IsGoodRunSizes A B L)) _ _
/-- Weight `w_ℓ` of an increasing run of length `ℓ`, counting positive compositions of `ℓ`
satisfying `IsGoodRunSizes A B`. -/
noncomputable def weightR2 (A B : Set ℕ) (ℓ : ℕ) : ℕ := (goodRunCompositions A B ℓ).card
theorem weightR2_def (A B : Set ℕ) (ℓ : ℕ) :
    weightR2 A B ℓ =
      (@Finset.filter _ (IsGoodRunSizes A B)
        (fun K ↦ Classical.propDecidable (IsGoodRunSizes A B K))
        (posCompositions ℓ)).card := by rfl
@[simp, grind =] theorem weightR2_zero (A B : Set ℕ) : weightR2 A B 0 = 1 := by
  change (goodRunCompositions A B 0).card = 1
  rw [show goodRunCompositions A B 0 = {[]} from by
    ext K; rw [mem_goodRunCompositions_iff, posCompositions_zero, Finset.mem_singleton]
    exact ⟨And.left, fun h ↦ ⟨h, h ▸ isGoodRunSizes_nil A B⟩⟩, Finset.card_singleton]
/-- Weight `w_σ` of a permutation `σ`, defined as the product of `weightR2 A B` across
`maxIncreasingRunLengths σ`. -/
noncomputable def permWeightR2 (A B : Set ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((maxIncreasingRunLengths σ).map (weightR2 A B)).prod
theorem permWeightR2_def (A B : Set ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permWeightR2 A B σ = ((maxIncreasingRunLengths σ).map (weightR2 A B)).prod := by rfl
private def sliceWord : List ℕ → List ℕ → List (Finset ℕ)
  | [], _ => []
  | k :: ks, w => (w.take k).toFinset :: sliceWord ks (w.drop k)
private lemma sliceWord_card_flatMap_sort (seg : List (Finset ℕ)) :
    sliceWord (seg.map Finset.card) (seg.flatMap fun C ↦ C.sort (· ≤ ·)) = seg := by
  induction seg with
  | nil => rfl
  | cons C rest ih =>
    simp only [List.map_cons, List.flatMap_cons, sliceWord]
    rw [(Finset.length_sort (· ≤ ·) (s := C)).symm, List.take_left, List.drop_left, ih]
    congr 1; ext x; simp
private lemma sliceWord_spec_of_pairwise_lt {K r : List ℕ} (hr : r.Pairwise (· < ·))
    (hpos : ∀ k ∈ K, 1 ≤ k) (hsum : K.sum = r.length) :
    (∀ C ∈ sliceWord K r, C.Nonempty) ∧ (sliceWord K r).map Finset.card = K ∧
      (sliceWord K r).flatMap (fun C ↦ C.sort (· ≤ ·)) = r ∧ (sliceWord K r).IsChain BlockLt := by
  induction K generalizing r with
  | nil => obtain rfl := List.eq_nil_of_length_eq_zero hsum.symm; simp [sliceWord]
  | cons k ks ih =>
    simp only [List.sum_cons] at hsum; have hk1 := hpos k List.mem_cons_self
    have hsplit := List.take_append_drop k r
    rw [← hsplit, List.pairwise_append] at hr; rcases hr with ⟨hr₁, hr₂, hcross⟩
    have hr₁_nd : (r.take k).Nodup := hr₁.imp ne_of_lt
    have hcard₁ : (r.take k).toFinset.card = k :=
      (List.toFinset_card_of_nodup hr₁_nd).trans (List.length_take_of_le (by omega))
    have hsort₁ : (r.take k).toFinset.sort (· ≤ ·) = r.take k :=
      (List.toFinset_sort (· ≤ ·) hr₁_nd).mpr (hr₁.imp le_of_lt)
    obtain ⟨hne₂, hcard₂, hflat₂, hch₂⟩ := ih hr₂
      (fun j hj ↦ hpos j (List.mem_cons_of_mem k hj)) (by rw [List.length_drop]; omega)
    refine ⟨fun C hC ↦ (List.mem_cons.mp hC).elim
        (fun h ↦ h ▸ Finset.card_pos.mp (by omega)) (hne₂ C),
      by simp [sliceWord, hcard₁, hcard₂], by simp [sliceWord, hsort₁, hflat₂, hsplit], ?_⟩
    dsimp only [sliceWord]
    rcases hsw : sliceWord ks (r.drop k) with _ | ⟨D, _⟩; · exact List.IsChain.singleton _
    rw [hsw] at hflat₂ hch₂; rw [List.isChain_cons_cons]
    refine ⟨blockLt_iff.mpr fun x hx y hy ↦ hcross x (List.mem_toFinset.mp hx) y ?_, hch₂⟩
    rw [← hflat₂, List.flatMap_cons]
    exact List.mem_append_left _ ((Finset.mem_sort (· ≤ ·)).mpr hy)
private lemma partition_of_flatMap_sort {s : Finset ℕ} {w : List ℕ} (hw_nodup : w.Nodup)
    (hw_set : w.toFinset = s) {blocks : List (Finset ℕ)} (hne : ∀ C ∈ blocks, C.Nonempty)
    (hflat : (blocks.flatMap fun C ↦ C.sort (· ≤ ·)) = w) :
    BooleanChain.IsOrderedPartition s blocks := by
  rw [BooleanChain.isOrderedPartition_iff]; refine ⟨hne, ?_, ?_⟩
  · exact (List.nodup_flatMap.mp (hflat ▸ hw_nodup)).2.imp fun hd ↦ Finset.disjoint_left.mpr
      fun x hx₁ hx₂ ↦ hd ((Finset.mem_sort (· ≤ ·)).mpr hx₁) ((Finset.mem_sort (· ≤ ·)).mpr hx₂)
  · ext x
    have hmem : x ∈ blocks.foldr (· ∪ ·) ∅ ↔ ∃ C ∈ blocks, x ∈ C := by
      clear hne hflat; induction blocks <;> simp [*]
    rw [hmem, ← hw_set, ← hflat, List.mem_toFinset, List.mem_flatMap]; simp only [Finset.mem_sort]
private lemma card_abGoodPartitions_filter_sortedUnderlying (A B : Set ℕ) {s : Finset ℕ}
    {w : List ℕ} (hw_nodup : w.Nodup) (hw_set : w.toFinset = s) :
    ((abGoodPartitions s A B).filter fun P ↦ P.sortedUnderlying = w).card =
      (((w.splitBy fun a b ↦ decide (a < b)).map List.length).map (weightR2 A B)).prod := by
  set runs := w.splitBy fun a b ↦ decide (a < b) with hruns_eq
  have hruns := List.splitBy_eq_iff.mp hruns_eq.symm
  let T := Fintype.piFinset fun i : Fin runs.length ↦ goodRunCompositions A B runs[i.val].length
  rw [show ((runs.map List.length).map (weightR2 A B)).prod = T.card from by
    rw [Fintype.card_piFinset, show ((runs.map List.length).map (weightR2 A B)) =
      List.ofFn (fun i : Fin runs.length ↦ weightR2 A B runs[i.val].length) from
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.prod_ofFn]; rfl]
  have hsp_of : ∀ {P : OrderedSetPartition s}, P.sortedUnderlying = w →
      runs = (partitionRunBlocks P).map fun seg ↦ seg.flatMap fun C ↦ C.sort (· ≤ ·) :=
    fun hPw ↦ by rw [hruns_eq, ← hPw]; exact sortedUnderlying_splitBy_lt_eq_map_partitionRunBlocks _
  refine Finset.card_bij (fun P hP i ↦
      have hlen : i.val < (partitionRunBlocks P).length := by
        have hl := congrArg List.length (hsp_of (Finset.mem_filter.mp hP).2)
        rw [List.length_map] at hl; omega
      ((partitionRunBlocks P)[i.val]'hlen).map Finset.card) ?_ ?_ ?_
  · intro P hP; rcases Finset.mem_filter.mp hP with ⟨hPgood, hPw⟩
    have hsp := hsp_of hPw; rw [Fintype.mem_piFinset]; intro i
    have hlen : i.val < (partitionRunBlocks P).length := by
      have hl := congrArg List.length hsp; rw [List.length_map] at hl; omega
    rw [mem_goodRunCompositions_iff, mem_posCompositions_iff]
    refine ⟨⟨fun k hk ↦ ?_, ?_⟩,
      (isABGood_iff.mp (mem_abGoodPartitions_iff.mp hPgood)) _ (List.getElem_mem hlen)⟩
    · rcases List.mem_map.mp hk with ⟨C, hC, rfl⟩
      exact P.card_pos_of_mem_blocks
        (flatten_partitionRunBlocks P ▸ List.mem_flatten.mpr ⟨_, List.getElem_mem hlen, hC⟩)
    · have hri := congrArg (·[i.val]?) hsp
      rw [List.getElem?_eq_getElem i.isLt, List.getElem?_map, List.getElem?_eq_getElem hlen,
        Option.map_some, Option.some.injEq] at hri; dsimp only; rw [hri, length_flatMap_sort]
  · intro P₁ hP₁ P₂ hP₂ hEq
    have hsp₁ := hsp_of (Finset.mem_filter.mp hP₁).2
    have hsp₂ := hsp_of (Finset.mem_filter.mp hP₂).2
    have hl₁ : runs.length = (partitionRunBlocks P₁).length := by rw [hsp₁, List.length_map]
    have hl₂ : runs.length = (partitionRunBlocks P₂).length := by rw [hsp₂, List.length_map]
    ext1; rw [← flatten_partitionRunBlocks P₁, ← flatten_partitionRunBlocks P₂]
    refine congrArg List.flatten (List.ext_getElem (by omega) fun i hi₁ hi₂ ↦ ?_)
    have hi : i < runs.length := by omega
    have hr₁ := congrArg (·[i]?) hsp₁; have hr₂ := congrArg (·[i]?) hsp₂
    rw [List.getElem?_eq_getElem hi, List.getElem?_map, List.getElem?_eq_getElem hi₁,
      Option.map_some, Option.some.injEq] at hr₁
    rw [List.getElem?_eq_getElem hi, List.getElem?_map, List.getElem?_eq_getElem hi₂,
      Option.map_some, Option.some.injEq] at hr₂
    rw [← sliceWord_card_flatMap_sort (partitionRunBlocks P₁)[i],
      ← sliceWord_card_flatMap_sort (partitionRunBlocks P₂)[i], congrFun hEq ⟨i, hi⟩, ← hr₁, ← hr₂]
  · intro f hf; rw [Fintype.mem_piFinset] at hf
    let segs : List (List (Finset ℕ)) :=
      List.ofFn fun i : Fin runs.length ↦ sliceWord (f i) runs[i.val]
    have hseg_spec : ∀ i : Fin runs.length,
        (∀ C ∈ sliceWord (f i) runs[i.val], C.Nonempty) ∧
          (sliceWord (f i) runs[i.val]).map Finset.card = f i ∧
          (sliceWord (f i) runs[i.val]).flatMap (fun C ↦ C.sort (· ≤ ·)) = runs[i.val] ∧
          (sliceWord (f i) runs[i.val]).IsChain BlockLt := fun i ↦ by
      rcases mem_posCompositions_iff.mp (mem_goodRunCompositions_iff.mp (hf i)).1 with ⟨hpos, hsum⟩
      exact sliceWord_spec_of_pairwise_lt
        (((List.IsChain.iff fun _ _ ↦ decide_eq_true_iff).mp
          (hruns.2.2.1 _ (List.getElem_mem i.isLt))).pairwise) hpos hsum
    have hne : ∀ C ∈ segs.flatten, C.Nonempty := fun C hC ↦ by
      rcases List.mem_flatten.mp hC with ⟨seg, hseg, hCseg⟩
      rcases List.mem_ofFn.mp hseg with ⟨i, rfl⟩; exact (hseg_spec i).1 C hCseg
    have hmap_flat : (segs.map fun seg ↦ seg.flatMap fun C ↦ C.sort (· ≤ ·)) = runs :=
      List.ext_getElem (by simp [segs]) fun i _ hi₂ ↦ by simp [segs, (hseg_spec ⟨i, hi₂⟩).2.2.1]
    have hflat : (segs.flatten.flatMap fun C ↦ C.sort (· ≤ ·)) = w := by
      have hf' : (segs.flatten.flatMap fun C ↦ C.sort (· ≤ ·)) =
          (segs.map fun seg ↦ seg.flatMap fun C ↦ C.sort (· ≤ ·)).flatten := by
        clear * -; induction segs <;> simp [List.flatMap_append, *]
      rw [hf', hmap_flat, hruns.1]
    let P : OrderedSetPartition s := (orderedSetPartitionEquivSubtype s).symm
      ⟨segs.flatten, partition_of_flatMap_sort hw_nodup hw_set hne hflat⟩
    have hPblocks : P.blocks = segs.flatten := rfl
    have hprb : partitionRunBlocks P = segs := by
      rw [partitionRunBlocks_def, hPblocks, List.splitBy_eq_iff]; refine ⟨rfl, ?_, ?_, ?_⟩
      · intro hnil; rcases List.mem_ofFn.mp hnil with ⟨i, hiEq⟩
        exact hruns.2.1 ((by rw [← (hseg_spec i).2.2.1, hiEq]; rfl : runs[i.val] = []) ▸
          List.getElem_mem i.isLt)
      · intro seg hseg; rcases List.mem_ofFn.mp hseg with ⟨i, rfl⟩
        exact (List.IsChain.iff fun _ _ ↦ decide_eq_true_iff).mpr (hseg_spec i).2.2.2
      · rw [List.isChain_iff_getElem]; intro j hj; simp only [segs, List.length_ofFn] at hj
        have hj1 : j < runs.length := by omega
        obtain ⟨hr₁, hr₂, hbf⟩ := List.isChain_iff_getElem.mp hruns.2.2.2 j hj
        have hs₁ : sliceWord (f ⟨j, hj1⟩) runs[j] ≠ [] :=
          fun h0 ↦ hr₁ (by rw [← (hseg_spec ⟨j, hj1⟩).2.2.1, h0]; rfl)
        have hs₂ : sliceWord (f ⟨j + 1, hj⟩) runs[j + 1] ≠ [] :=
          fun h0 ↦ hr₂ (by rw [← (hseg_spec ⟨j + 1, hj⟩).2.2.1, h0]; rfl)
        simp only [segs, List.getElem_ofFn]; refine ⟨hs₁, hs₂, ?_⟩
        rw [decide_eq_false_iff_not, blockLt_iff_max'_lt_min'
          ((hseg_spec ⟨j, hj1⟩).1 _ (List.getLast_mem hs₁))
          ((hseg_spec ⟨j + 1, hj⟩).1 _ (List.head_mem hs₂))]
        have hg₁ := getLast_flatMap_sort hs₁ (hseg_spec ⟨j, hj1⟩).1
          (by rw [(hseg_spec ⟨j, hj1⟩).2.2.1]; exact hr₁)
        have hh₂ := head_flatMap_sort hs₂ (hseg_spec ⟨j + 1, hj⟩).1
          (by rw [(hseg_spec ⟨j + 1, hj⟩).2.2.1]; exact hr₂)
        simp only [(hseg_spec ⟨j, hj1⟩).2.2.1, (hseg_spec ⟨j + 1, hj⟩).2.2.1] at hg₁ hh₂
        rw [← hg₁, ← hh₂]; exact decide_eq_false_iff_not.mp hbf
    refine ⟨P, Finset.mem_filter.mpr ⟨mem_abGoodPartitions_iff.mpr ?_,
      by rw [OrderedSetPartition.sortedUnderlying_def, hPblocks, hflat]⟩, funext fun i ↦ ?_⟩
    · rw [isABGood_iff, hprb]; intro seg hseg; rcases List.mem_ofFn.mp hseg with ⟨i, rfl⟩
      rw [(hseg_spec i).2.1]; exact (mem_goodRunCompositions_iff.mp (hf i)).2
    · dsimp only
      rw [show (partitionRunBlocks P)[i.val]'(by rw [hprb, List.length_ofFn]; exact i.isLt) =
        sliceWord (f i) runs[i.val] by simp [hprb, segs], (hseg_spec i).2.1]
private lemma pairwise_lt_range' (a n : ℕ) : (List.range' a n).Pairwise (· < ·) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.pairwise_cons]
    exact ⟨fun x hx ↦ by simp only [List.mem_range'_1] at hx; omega, ih (a + 1)⟩
/-- Combinatorial characterization of `weightR2 A B ℓ` as the number of `(A, B)`-good ordered set
partitions of `Finset.Icc 1 ℓ` forming the single increasing run `1, 2, ..., ℓ`. -/
theorem weightR2_eq_card_singleRunPartitions (A B : Set ℕ) (ℓ : ℕ) :
    weightR2 A B ℓ =
      ((abGoodPartitions (Finset.Icc 1 ℓ) A B).filter
        fun P ↦ P.sortedUnderlying = List.range' 1 ℓ).card := by
  have hw_set : (List.range' 1 ℓ).toFinset = Finset.Icc 1 ℓ := by
    ext x; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]; omega
  rw [card_abGoodPartitions_filter_sortedUnderlying A B List.nodup_range' hw_set]
  rcases eq_or_ne ℓ 0 with rfl | hℓ; · simp
  rw [show (List.range' 1 ℓ).splitBy (fun a b ↦ decide (a < b)) = [List.range' 1 ℓ] from
    List.splitBy_eq_iff.mpr ⟨by simp, by simp [hℓ], fun g hg ↦ List.mem_singleton.mp hg ▸
      (List.IsChain.iff fun _ _ ↦ decide_eq_true_iff).mpr (pairwise_lt_range' 1 ℓ).isChain,
      List.IsChain.singleton _⟩]; simp
private lemma getElem_map_val_permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ)
    (hi : i < ((NSym.permWord σ).map PNat.val).length) :
    ((NSym.permWord σ).map PNat.val)[i] =
      (σ ⟨i, by simpa [NSym.length_permWord] using hi⟩).val + 1 := by
  rw [List.getElem_map, NSym.getElem_permWord]; rfl
private lemma map_val_permWord_nodup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((NSym.permWord σ).map PNat.val).Nodup := by
  rw [NSym.permWord_def, List.map_ofFn, List.nodup_ofFn]; intro i j hEq
  change (σ i).val + 1 = (σ j).val + 1 at hEq; exact σ.injective (Fin.ext (by omega))
private lemma toFinset_map_val_permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((NSym.permWord σ).map PNat.val).toFinset = Finset.Icc 1 n := by
  ext x; simp only [List.mem_toFinset, List.mem_iff_getElem, Finset.mem_Icc]; constructor
  · rintro ⟨i, hi, rfl⟩; rw [getElem_map_val_permWord]
    have hlt := (σ ⟨i, by simpa [NSym.length_permWord] using hi⟩).isLt; omega
  · rintro ⟨hx1, hxn⟩; obtain ⟨i, hi⟩ := σ.surjective ⟨x - 1, by omega⟩
    exact ⟨i.val, by simp [NSym.length_permWord, i.isLt],
      by rw [getElem_map_val_permWord, hi]; dsimp; omega⟩
private lemma orderedSetPartitionUnderlyingPerm_eq_perm_iff {n : ℕ}
    (P : OrderedSetPartition (Finset.Icc 1 n)) (σ : Equiv.Perm (Fin n)) :
    orderedSetPartitionUnderlyingPerm P = σ ↔
      P.sortedUnderlying = (NSym.permWord σ).map PNat.val := by
  refine ⟨fun h ↦ h ▸ sortedUnderlying_eq_map_permWord P, fun h ↦ ?_⟩; ext i
  have h1 := orderedSetPartitionUnderlyingPerm_apply P i
  have hiP : i.val < P.sortedUnderlying.length := by
    rw [P.length_sortedUnderlying, Nat.card_Icc]; omega
  have hiW : i.val < ((NSym.permWord σ).map PNat.val).length := by
    rw [List.length_map, NSym.length_permWord]; exact i.isLt
  have hopt := congrArg (·[i.val]?) h
  rw [List.getElem?_eq_getElem hiP, List.getElem?_eq_getElem hiW, Option.some.injEq,
    getElem_map_val_permWord] at hopt; dsimp only [Fin.eta] at hopt; omega
/-- For every permutation `σ` of `[n]`, the number of `(A, B)`-good ordered set partitions of
`Finset.Icc 1 n` with underlying permutation `σ` equals `permWeightR2 A B σ`. -/
theorem lem_w_sigma (A B : Set ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((abGoodPartitions (Finset.Icc 1 n) A B).filter
      fun P ↦ orderedSetPartitionUnderlyingPerm P = σ).card = permWeightR2 A B σ := by
  rw [show ((abGoodPartitions (Finset.Icc 1 n) A B).filter
      fun P ↦ orderedSetPartitionUnderlyingPerm P = σ) =
    (abGoodPartitions (Finset.Icc 1 n) A B).filter
      (fun P ↦ P.sortedUnderlying = (NSym.permWord σ).map PNat.val) from by
      ext P; simp [orderedSetPartitionUnderlyingPerm_eq_perm_iff],
    card_abGoodPartitions_filter_sortedUnderlying A B (map_val_permWord_nodup σ)
      (toFinset_map_val_permWord σ), splitBy_lt_map_pnat_val]
  rw [show (((NSym.permWord σ).splitBy fun a b ↦ decide (a < b)).map (List.map PNat.val)).map
      List.length = maxIncreasingRunLengths σ from by
    rw [maxIncreasingRunLengths_eq_splitBy_lt, List.map_map]; congr 1; funext l; simp,
    permWeightR2_def]
/-- Permutation-weight reciprocal formula: for `(A, B)` odd-ended with `A ⊆ oddPosSet`,
`B ⊆ evenPosSet`, and `1 ∈ A`, `n! * [x^n] (F_{A,B}(x))⁻¹ = ∑ σ, permWeightR2 A B σ`. -/
theorem cor_perminterp {F : Type*} [CommRing F] [Algebra ℚ F] {A B : Set ℕ}
    (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet) (hOE : IsOddEnded A B) (h1 : 1 ∈ A) (n : ℕ) :
    (n.factorial : F) *
        PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.thinnedExp F A B) 1) =
      ∑ σ : Equiv.Perm (Fin n), (permWeightR2 A B σ : F) := by
  rw [cor_partitioninterp hA hB hOE h1 n]
  have hdisj :
      ((Finset.univ : Finset (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n))).PairwiseDisjoint
        fun σ ↦ (abGoodPartitions (Finset.Icc 1 n) A B).filter
          fun P ↦ orderedSetPartitionUnderlyingPerm P = σ :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [show abGoodPartitions (Finset.Icc 1 n) A B =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).biUnion fun σ ↦
        (abGoodPartitions (Finset.Icc 1 n) A B).filter
          fun P ↦ orderedSetPartitionUnderlyingPerm P = σ from by ext P; simp,
    Finset.card_biUnion hdisj, Nat.cast_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [lem_w_sigma A B σ]
end RunAndPermutationWeights

/-! ### Section 3.3 Specializations and Example 3.14 Discrepancy & Repair -/
section SpecializationsAndErrata

private lemma goodRunCompositions_cases {A B : Set ℕ} (h1 : 1 ∈ A) {ℓ : ℕ} {K : List ℕ}
    (hK : K ∈ goodRunCompositions A B ℓ) :
    (K = [] ∧ ℓ = 0) ∨ (K = [1] ∧ ℓ = 1) ∨
      (∃ K₀ a, K = K₀ ++ [a, 1] ∧ 1 ≤ a ∧ a ∈ A ∪ B ∧ a + 1 ∉ A ∪ B ∧ a + 1 ≤ ℓ ∧
        K₀ ∈ goodRunCompositions A B (ℓ - (a + 1))) ∨
      (∃ K₀ b, K = K₀ ++ [b] ∧ 2 ≤ b ∧ b ∈ A ∪ B ∧ b - 1 ∉ A ∪ B ∧ b ≤ ℓ ∧
        K₀ ∈ goodRunCompositions A B (ℓ - b)) := by
  rcases mem_goodRunCompositions_iff.mp hK with ⟨hKp, hgood⟩
  rcases mem_posCompositions_iff.mp hKp with ⟨hpos, hsum⟩
  rcases eq_or_ne K.length 0 with h0 | hne0
  · obtain rfl := List.eq_nil_of_length_eq_zero h0
    exact Or.inl ⟨rfl, by simpa using hsum.symm⟩
  · have hne : K ≠ [] := List.ne_nil_of_length_pos (by omega)
    let b := K.getLast hne
    rcases eq_or_lt_of_le (hpos b (List.getLast_mem hne)) with hbEq | hb2
    · rcases eq_or_ne K.length 1 with h1len | hne1
      · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp h1len
        dsimp [b] at hbEq; subst hbEq; exact Or.inr (Or.inl ⟨rfl, by simpa using hsum.symm⟩)
      · have hdl : K.dropLast ≠ [] := by rw [← List.length_pos_iff, List.length_dropLast]; omega
        let a := K.dropLast.getLast hdl; let K₀ := K.dropLast.dropLast
        have hKeq : K = K₀ ++ [a, 1] := by
          dsimp [b] at hbEq
          rw [(List.dropLast_append_getLast hne).symm, (List.dropLast_append_getLast hdl).symm,
            ← hbEq, List.append_assoc]; rfl
        rw [hKeq] at hgood hsum
        have hnmem : a + 1 ∉ A ∪ B := fun hm ↦ not_isGoodRunSizes_append_merge h1 K₀ hm hgood
        obtain ⟨hg₀, haAB⟩ := (isGoodRunSizes_append_freeze_iff h1 K₀ hnmem).mp hgood
        simp only [List.sum_append, List.sum_cons, List.sum_nil] at hsum
        exact Or.inr (Or.inr (Or.inl ⟨K₀, a, hKeq, hpos a (by rw [hKeq]; simp), haAB, hnmem,
          by omega, mem_goodRunCompositions_iff.mpr ⟨mem_posCompositions_iff.mpr
            ⟨fun k hk ↦ hpos k (by rw [hKeq]; simp [hk]), by omega⟩, hg₀⟩⟩))
    · let K₀ := K.dropLast
      have hKeq : K = K₀ ++ [b] := (List.dropLast_append_getLast hne).symm
      rw [hKeq] at hgood hsum
      have hnmem : b - 1 ∉ A ∪ B := fun hm ↦ not_isGoodRunSizes_append_split A B K₀ hb2 hm hgood
      obtain ⟨hg₀, hbAB⟩ := (isGoodRunSizes_append_large_iff A B K₀ hb2 hnmem).mp hgood
      simp only [List.sum_append, List.sum_cons, List.sum_nil] at hsum
      exact Or.inr (Or.inr (Or.inr ⟨K₀, b, hKeq, hb2, hbAB, hnmem, by omega,
        mem_goodRunCompositions_iff.mpr ⟨mem_posCompositions_iff.mpr
          ⟨fun k hk ↦ hpos k (List.dropLast_subset _ hk), by omega⟩, hg₀⟩⟩))
private def gesselPairs (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | q + 1 => gesselPairs m q ++ [2 * m - 1, 1]
private lemma gesselPairs_sum (m q : ℕ) (hm : 1 ≤ m) : (gesselPairs m q).sum = q * (2 * m) := by
  induction q with
  | zero => simp [gesselPairs]
  | succ q ih =>
    simp only [gesselPairs, List.sum_append, List.sum_cons, List.sum_nil, ih, Nat.add_mul,
      one_mul]; omega
private lemma gesselPairs_pos {m q : ℕ} (hm : 1 ≤ m) : ∀ k ∈ gesselPairs m q, 1 ≤ k := by
  induction q with
  | zero => simp [gesselPairs]
  | succ q ih =>
    intro k hk; simp only [gesselPairs, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hk; rcases hk with hk | rfl | rfl <;> [exact ih k hk; omega; omega]
private lemma mem_gessel_union_iff {m x : ℕ} :
    x ∈ {a ∈ oddPosSet | a ≤ 2 * m - 1} ∪ {b ∈ evenPosSet | b ≤ 2 * m - 1} ↔
      1 ≤ x ∧ x ≤ 2 * m - 1 := by
  simp only [Set.mem_union, Set.mem_ofPred_eq, mem_oddPosSet_iff, mem_evenPosSet_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨ho, hle⟩ ↦ ⟨ho.pos, hle⟩) (fun ⟨⟨_, hp⟩, hle⟩ ↦ ⟨hp, hle⟩),
    fun ⟨hx1, hle⟩ ↦ (Nat.even_or_odd x).elim (fun he ↦ Or.inr ⟨⟨he, hx1⟩, hle⟩)
      fun ho ↦ Or.inl ⟨ho, hle⟩⟩
private def gesselCanonical (m ℓ : ℕ) : List ℕ :=
  (if ℓ % (2 * m) = 1 then [1] else []) ++ gesselPairs m (ℓ / (2 * m))
private lemma gesselCanonical_mem_and_good {m ℓ : ℕ} (hm : 1 ≤ m)
    (hmod : ℓ % (2 * m) = 0 ∨ ℓ % (2 * m) = 1) :
    gesselCanonical m ℓ ∈
      goodRunCompositions {a ∈ oddPosSet | a ≤ 2 * m - 1} {b ∈ evenPosSet | b ≤ 2 * m - 1} ℓ := by
  let A := {a ∈ oddPosSet | a ≤ 2 * m - 1}; let B := {b ∈ evenPosSet | b ≤ 2 * m - 1}
  have h1 : 1 ∈ A := ⟨odd_one, by omega⟩
  rw [mem_goodRunCompositions_iff, mem_posCompositions_iff]; refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k hk; rcases List.mem_append.mp hk with hk | hk
    · split_ifs at hk <;> simp_all
    · exact gesselPairs_pos hm k hk
  · dsimp [gesselCanonical]; rw [List.sum_append, gesselPairs_sum m _ hm]
    have hdiv := Nat.mod_add_div ℓ (2 * m); rw [mul_comm (2 * m)] at hdiv
    rcases hmod with h0 | h1m <;> [simp [h0]; simp [h1m]] <;> omega
  · suffices ∀ q, IsGoodRunSizes A B ((if ℓ % (2 * m) = 1 then [1] else []) ++ gesselPairs m q) from
      this (ℓ / (2 * m))
    intro q; induction q with
    | zero =>
      simp only [gesselPairs, List.append_nil]
      split_ifs; exacts [isGoodRunSizes_singleton_one h1, isGoodRunSizes_nil A B]
    | succ q ih =>
      rw [gesselPairs, ← List.append_assoc]
      exact (isGoodRunSizes_append_freeze_iff h1 _
        (by rw [mem_gessel_union_iff]; omega)).mpr ⟨ih, by rw [mem_gessel_union_iff]; omega⟩
private lemma eq_gesselCanonical_of_good {m : ℕ} (hm : 1 ≤ m) {ℓ : ℕ} {K : List ℕ}
    (hK : K ∈ goodRunCompositions {a ∈ oddPosSet | a ≤ 2 * m - 1}
      {b ∈ evenPosSet | b ≤ 2 * m - 1} ℓ) :
    (ℓ % (2 * m) = 0 ∨ ℓ % (2 * m) = 1) ∧ K = gesselCanonical m ℓ := by
  let A := {a ∈ oddPosSet | a ≤ 2 * m - 1}
  induction hlen : K.length using Nat.strong_induction_on generalizing K ℓ with
  | _ len ih =>
    rcases goodRunCompositions_cases (⟨odd_one, by omega⟩ : 1 ∈ A) hK with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨K₀, a, rfl, _, ha, hna, hle, hK₀⟩ | ⟨_, b, _, hb2, hb, hnb, _⟩
    · exact ⟨Or.inl (Nat.zero_mod _), by simp [gesselCanonical, Nat.zero_div, gesselPairs]⟩
    · have hmod1 : 1 % (2 * m) = 1 := Nat.mod_eq_of_lt (by omega)
      exact ⟨Or.inr hmod1, by
        simp [gesselCanonical, hmod1, Nat.div_eq_of_lt (by omega : 1 < 2 * m), gesselPairs]⟩
    · rw [mem_gessel_union_iff] at ha hna; have ha_eq : a = 2 * m - 1 := by omega
      have hℓ_eq : ℓ = (ℓ - (a + 1)) + 2 * m := by omega
      obtain ⟨hmod₀, hK₀eq⟩ := ih K₀.length (by simp [← hlen]) hK₀ rfl
      have hmod : ℓ % (2 * m) = (ℓ - (a + 1)) % (2 * m) := by
        conv_lhs => rw [hℓ_eq, Nat.add_mod_right]
      have hdiv : ℓ / (2 * m) = (ℓ - (a + 1)) / (2 * m) + 1 := by
        conv_lhs => rw [hℓ_eq, Nat.add_div_right _ (by omega)]
      exact ⟨hmod ▸ hmod₀, by rw [ha_eq, hK₀eq, gesselCanonical, gesselCanonical, hmod, hdiv,
        gesselPairs, List.append_assoc]⟩
    · rw [mem_gessel_union_iff] at hb hnb; omega
/-- Gessel `[2m - 1]` truncation run weight: for `1 ≤ m` and `A ∪ B = [2m - 1]`,
`weightR2 A B ℓ` equals `1` if `ℓ ≡ 0` or `1 (mod 2m)` and `0` otherwise. -/
theorem gessel_truncation_weightR2 {m : ℕ} (hm : 1 ≤ m) (ℓ : ℕ) :
    weightR2 {a ∈ oddPosSet | a ≤ 2 * m - 1} {b ∈ evenPosSet | b ≤ 2 * m - 1} ℓ =
      if ℓ % (2 * m) = 0 ∨ ℓ % (2 * m) = 1 then 1 else 0 := by
  change (goodRunCompositions _ _ ℓ).card = _; split_ifs with hmod
  · rw [show goodRunCompositions {a ∈ oddPosSet | a ≤ 2 * m - 1}
        {b ∈ evenPosSet | b ≤ 2 * m - 1} ℓ = {gesselCanonical m ℓ} from by
      ext K; simp only [Finset.mem_singleton]
      exact ⟨fun hK ↦ (eq_gesselCanonical_of_good hm hK).2,
        fun hEq ↦ hEq ▸ gesselCanonical_mem_and_good hm hmod⟩, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun K hK ↦ hmod (eq_gesselCanonical_of_good hm hK).1
private lemma prod_map_ite_one_zero {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] :
    (l.map fun x ↦ if p x then (1 : ℕ) else 0).prod = if ∀ x ∈ l, p x then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.mem_cons, forall_eq_or_imp]
    by_cases ha : p a <;> by_cases hr : ∀ x ∈ rest, p x <;> simp [ha, hr]
/-- Gessel `[2m - 1]` reciprocal recovery: for `1 ≤ m`, `n! * [x^n] (F_{A,B}(x))⁻¹` counts
permutations of `[n]` whose maximal increasing runs all have length congruent to `0` or `1`
modulo `2m`. -/
theorem gessel_truncation_recovery {F : Type*} [CommRing F] [Algebra ℚ F] {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) :
    (n.factorial : F) *
        PowerSeries.coeff n (PowerSeries.invOfUnit
          (PowerSeries.thinnedExp F {a ∈ oddPosSet | a ≤ 2 * m - 1}
            {b ∈ evenPosSet | b ≤ 2 * m - 1}) 1) =
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        fun σ ↦ ∀ ℓ ∈ maxIncreasingRunLengths σ, ℓ % (2 * m) = 0 ∨ ℓ % (2 * m) = 1).card : F) := by
  have hOE : IsOddEnded {a ∈ oddPosSet | a ≤ 2 * m - 1} {b ∈ evenPosSet | b ≤ 2 * m - 1} := by
    rw [isOddEnded_iff]; intro k hk hev; rcases hev with ⟨j, rfl⟩
    rw [mem_gessel_union_iff] at hk; rw [mem_gessel_union_iff, mem_gessel_union_iff]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  rw [cor_perminterp (fun _ ↦ And.left) (fun _ ↦ And.left) hOE ⟨odd_one, by omega⟩ n]
  have hw : ∀ σ : Equiv.Perm (Fin n),
      permWeightR2 {a ∈ oddPosSet | a ≤ 2 * m - 1} {b ∈ evenPosSet | b ≤ 2 * m - 1} σ =
        if ∀ ℓ ∈ maxIncreasingRunLengths σ, ℓ % (2 * m) = 0 ∨ ℓ % (2 * m) = 1 then 1 else 0 :=
    fun σ ↦ by
      rw [permWeightR2_def, List.map_congr_left fun ℓ _ ↦ gessel_truncation_weightR2 hm ℓ,
        prod_map_ite_one_zero]
  simp_rw [hw, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_boole]
/-- Unthinned run weight: for `A = oddPosSet` and `B = evenPosSet`,
`weightR2 oddPosSet evenPosSet ℓ = if ℓ ≤ 1 then 1 else 0`. -/
theorem unthinned_weightR2 (ℓ : ℕ) :
    weightR2 oddPosSet evenPosSet ℓ = if ℓ ≤ 1 then 1 else 0 := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0; · simp
  rcases eq_or_ne ℓ 1 with rfl | hℓ1
  · change (goodRunCompositions oddPosSet evenPosSet 1).card = 1
    rw [show goodRunCompositions oddPosSet evenPosSet 1 = {[1]} from by
      ext K; rw [mem_goodRunCompositions_iff, posCompositions_one, Finset.mem_singleton]
      exact ⟨And.left, fun h ↦ ⟨h, h ▸ isGoodRunSizes_singleton_one odd_one⟩⟩,
      Finset.card_singleton]
  · rw [ite_eq_right (by omega : ¬ ℓ ≤ 1)]
    change (goodRunCompositions oddPosSet evenPosSet ℓ).card = 0
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro K hK
    rcases goodRunCompositions_cases odd_one hK with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, a, _, _, _, hna, _⟩ | ⟨_, b, _, hb2, _, hnb, _⟩
    · exact hℓ0 rfl
    · exact hℓ1 rfl
    · exact hna (by rw [oddPosSet_union_evenPosSet]; exact Nat.succ_pos a)
    · exact hnb (by rw [oddPosSet_union_evenPosSet]; change 0 < b - 1; omega)
private def decreasingPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨n - 1 - i.val, by omega⟩
  invFun i := ⟨n - 1 - i.val, by omega⟩
  left_inv i := by ext; dsimp; omega
  right_inv i := by ext; dsimp; omega
private lemma eq_map_singleton_of_flatten {α : Type*} {ms : List (List α)} {l : List α}
    (hflat : ms.flatten = l) (hlen : ∀ g ∈ ms, g.length = 1) : ms = l.map (fun x ↦ [x]) := by
  subst hflat; induction ms with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (hlen g List.mem_cons_self)
    rw [List.flatten_cons, List.cons_append, List.nil_append, List.map_cons,
      ← ih (fun h hh ↦ hlen h (List.mem_cons_of_mem _ hh))]
private lemma unthinned_good_perm_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∀ ℓ ∈ maxIncreasingRunLengths σ, ℓ ≤ 1) ↔ σ = decreasingPerm n := by
  have hmap_runs : ∀ τ : Equiv.Perm (Fin n), maxIncreasingRunLengths τ =
      (((NSym.permWord τ).map PNat.val).splitBy fun a b ↦ decide (a < b)).map List.length :=
    fun τ ↦ by
      rw [splitBy_lt_map_pnat_val, maxIncreasingRunLengths_eq_splitBy_lt, List.map_map]
      congr 1; funext l; simp
  refine ⟨fun hσ ↦ ?_, fun hEq ↦ ?_⟩
  · let u := (NSym.permWord σ).map PNat.val
    set ms := u.splitBy (fun a b ↦ decide (a < b)) with hms_eq
    have hspec := List.splitBy_eq_iff.mp hms_eq.symm
    have hms_map : ms = u.map (fun x ↦ [x]) :=
      eq_map_singleton_of_flatten hspec.1.symm fun g hg ↦ by
      have hpos : 1 ≤ g.length := List.length_pos_iff.mpr fun h0 ↦ hspec.2.1 (h0 ▸ hg)
      have hle := hσ g.length (by rw [hmap_runs σ, ← hms_eq]; exact List.mem_map_of_mem hg)
      omega
    have hanti : ∀ j (hj : j + 1 < n), (σ ⟨j + 1, hj⟩).val < (σ ⟨j, by omega⟩).val := by
      intro j hj
      have hch := hspec.2.2.2; rw [hms_map, List.isChain_iff_getElem] at hch
      have hlen_u : u.length = n := by simp [u, NSym.length_permWord]
      obtain ⟨_, _, hbf⟩ := hch j (by simp [hlen_u, hj])
      simp only [List.getElem_map, List.getLast_singleton, List.head_cons,
        decide_eq_false_iff_not, not_lt] at hbf; dsimp [u] at hbf
      rw [getElem_map_val_permWord σ j (by simp [NSym.length_permWord]; omega),
        getElem_map_val_permWord σ (j + 1) (by simp [NSym.length_permWord]; omega)] at hbf
      have hne : (σ ⟨j + 1, hj⟩).val ≠ (σ ⟨j, by omega⟩).val := fun hEq ↦ by
        have := Fin.mk.inj (σ.injective (Fin.ext hEq)); omega
      omega
    have hup : ∀ k (hk : k < n), (σ ⟨k, hk⟩).val ≤ n - 1 - k := by
      intro k; induction k with
      | zero => intro hk; have := (σ ⟨0, hk⟩).isLt; omega
      | succ k ih => intro hk; have := hanti k hk; have := ih (by omega); omega
    have hdn : ∀ d k (hk : k + d < n), d ≤ (σ ⟨k, by omega⟩).val := by
      intro d; induction d with
      | zero => intros; omega
      | succ d ih => intro k hk; have := ih (k + 1) (by omega); have := hanti k (by omega); omega
    ext i; dsimp [decreasingPerm]
    have h1 := hup i.val i.isLt; have h2 := hdn (n - 1 - i.val) i.val (by omega)
    dsimp only [Fin.eta] at h1 h2; omega
  · subst hEq; let u := (NSym.permWord (decreasingPerm n)).map PNat.val
    have hfl : (u.map fun x ↦ [x]).flatten = u := by induction u <;> simp [*]
    have hsp : u.splitBy (fun a b ↦ decide (a < b)) = u.map (fun x ↦ [x]) := by
      rw [List.splitBy_eq_iff]; refine ⟨hfl.symm, by simp,
        fun g hg ↦ by rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; simp, ?_⟩
      rw [List.isChain_iff_getElem]; intro j hj; simp only [List.length_map] at hj
      simp only [List.getElem_map, List.getLast_singleton, List.head_cons]
      refine ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, decide_eq_false (not_lt.mpr ?_)⟩
      dsimp only [u] at hj ⊢
      rw [getElem_map_val_permWord _ j (by omega), getElem_map_val_permWord _ (j + 1) hj]
      dsimp [decreasingPerm]; omega
    intro ℓ hℓ; rw [hmap_runs, hsp, List.map_map] at hℓ
    rcases List.mem_map.mp hℓ with ⟨_, _, rfl⟩; simp
/-- Unthinned permutation interpretation: for `A = oddPosSet` and `B = evenPosSet`, the unique
permutation with all maximal increasing runs of length `≤ 1` is the strictly decreasing
permutation, and `n! * [x^n] (F_{odd,even}(x))⁻¹ = 1`. -/
theorem unthinned_perm_interp {F : Type*} [CommRing F] [Algebra ℚ F] (n : ℕ) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        fun σ ↦ ∀ ℓ ∈ maxIncreasingRunLengths σ, ℓ ≤ 1).card = 1 ∧
      (n.factorial : F) *
          PowerSeries.coeff n
            (PowerSeries.invOfUnit (PowerSeries.thinnedExp F oddPosSet evenPosSet) 1) = 1 := by
  have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      fun σ ↦ ∀ ℓ ∈ maxIncreasingRunLengths σ, ℓ ≤ 1).card = 1 := by
    rw [show ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        fun σ ↦ ∀ ℓ ∈ maxIncreasingRunLengths σ, ℓ ≤ 1) = {decreasingPerm n} from by
      ext σ; simp [unthinned_good_perm_iff], Finset.card_singleton]
  refine ⟨hcard, ?_⟩
  have hOE : IsOddEnded oddPosSet evenPosSet := by
    rw [isOddEnded_iff]; intro k hk hev; rcases hev with ⟨j, rfl⟩
    rw [oddPosSet_union_evenPosSet, Set.mem_ofPred_eq] at hk
    rw [oddPosSet_union_evenPosSet, Set.mem_ofPred_eq, Set.mem_ofPred_eq]; omega
  rw [cor_perminterp subset_rfl subset_rfl hOE odd_one n]
  have hw : ∀ σ : Equiv.Perm (Fin n), permWeightR2 oddPosSet evenPosSet σ =
      if ∀ ℓ ∈ maxIncreasingRunLengths σ, ℓ ≤ 1 then 1 else 0 := fun σ ↦ by
    rw [permWeightR2_def, List.map_congr_left fun ℓ _ ↦ unthinned_weightR2 ℓ,
      prod_map_ite_one_zero]
  simp_rw [hw, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_boole, hcard, Nat.cast_one]
private lemma mem_ex312_union_iff {x : ℕ} :
    x ∈ ({1} ∪ {a ∈ oddPosSet | 5 ≤ a}) ∪ {b ∈ evenPosSet | 6 ≤ b} ↔ x = 1 ∨ 5 ≤ x := by
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, mem_oddPosSet_iff,
    mem_evenPosSet_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with (rfl | ⟨_, h5⟩) | ⟨_, h6⟩; exacts [Or.inl rfl, Or.inr h5, Or.inr (by omega)]
  · rcases h with rfl | h5; · exact Or.inl (Or.inl rfl)
    rcases Nat.even_or_odd x with hev | hodd
    · have hne5 : x ≠ 5 := fun hEq ↦ by subst hEq; revert hev; decide
      exact Or.inr ⟨⟨hev, by omega⟩, by omega⟩
    · exact Or.inl (Or.inr ⟨hodd, h5⟩)
private def expandTwos (M : List ℕ) : List ℕ := M.flatMap fun m ↦ if m = 2 then [1, 1] else [m]
@[simp] private lemma expandTwos_nil : expandTwos [] = [] := rfl
@[simp] private lemma expandTwos_singleton_one : expandTwos [1] = [1] := rfl
@[simp] private lemma expandTwos_append_two (M₀ : List ℕ) :
    expandTwos (M₀ ++ [2]) = expandTwos M₀ ++ [1, 1] := by simp [expandTwos]
@[simp] private lemma expandTwos_append_five (M₀ : List ℕ) :
    expandTwos (M₀ ++ [5]) = expandTwos M₀ ++ [5] := by simp [expandTwos]
private abbrev ValidEx312Comp (M : List ℕ) : Prop :=
  ∀ i : Fin M.length, M[i] = 2 ∨ M[i] = 5 ∨ (i.val = 0 ∧ M[i] = 1)
private lemma expandTwos_sum (M : List ℕ) : (expandTwos M).sum = M.sum := by
  induction M with
  | nil => rfl
  | cons m rest ih =>
    change ((if m = 2 then [1, 1] else [m]) ++ expandTwos rest).sum = (m :: rest).sum
    rw [List.sum_append, ih, List.sum_cons]; split_ifs with hm <;> simp [hm]
private lemma validEx312Comp_append_two_or_five {M₀ : List ℕ} {m : ℕ} (hm : m = 2 ∨ m = 5)
    (hM₀ : ValidEx312Comp M₀) : ValidEx312Comp (M₀ ++ [m]) := fun ⟨i, hi⟩ ↦ by
  by_cases hlt : i < M₀.length
  · simpa [List.getElem_append_left hlt] using hM₀ ⟨i, hlt⟩
  · have hEq : i = M₀.length := by simp at hi; omega
    subst hEq; change (M₀ ++ [m])[M₀.length] = 2 ∨ (M₀ ++ [m])[M₀.length] = 5 ∨ _
    rw [show (M₀ ++ [m])[M₀.length]'(by simp) = m by simp]; exact hm.elim Or.inl (Or.inr ∘ Or.inl)
private lemma validEx312Comp_decomp {M : List ℕ} (hM : ValidEx312Comp M) :
    M = [] ∨ M = [1] ∨ ∃ M₀, ValidEx312Comp M₀ ∧ (M = M₀ ++ [2] ∨ M = M₀ ++ [5]) := by
  rcases eq_or_ne M [] with rfl | hne; · exact Or.inl rfl
  obtain ⟨M₀, m, rfl⟩ : ∃ M₀ m, M = M₀ ++ [m] :=
    ⟨M.dropLast, M.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hi : M₀.length < (M₀ ++ [m]).length := by simp
  have hlast := hM ⟨M₀.length, hi⟩
  change (M₀ ++ [m])[M₀.length]'hi = 2 ∨ (M₀ ++ [m])[M₀.length]'hi = 5 ∨
    (M₀.length = 0 ∧ (M₀ ++ [m])[M₀.length]'hi = 1) at hlast
  simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at hlast
  have hM₀ : ValidEx312Comp M₀ := fun ⟨j, hj⟩ ↦ by
    simpa [List.getElem_append_left hj] using hM ⟨j, by simp; omega⟩
  rcases hlast with rfl | rfl | ⟨hlen0, rfl⟩
  · exact Or.inr (Or.inr ⟨M₀, hM₀, Or.inl rfl⟩)
  · exact Or.inr (Or.inr ⟨M₀, hM₀, Or.inr rfl⟩)
  · rw [List.eq_nil_of_length_eq_zero hlen0, List.nil_append]; exact Or.inr (Or.inl rfl)
private lemma expandTwos_mem_good {ℓ : ℕ} {M : List ℕ} (hMp : M ∈ posCompositions ℓ)
    (hMv : ValidEx312Comp M) :
    expandTwos M ∈
      goodRunCompositions ({1} ∪ {a ∈ oddPosSet | 5 ≤ a}) {b ∈ evenPosSet | 6 ≤ b} ℓ := by
  let A := ({1} : Set ℕ) ∪ {a ∈ oddPosSet | 5 ≤ a}; let B := {b ∈ evenPosSet | 6 ≤ b}
  have h1 : 1 ∈ A := Or.inl rfl
  have hgen : ∀ N : List ℕ, ValidEx312Comp N →
      (∀ k ∈ expandTwos N, 1 ≤ k) ∧ IsGoodRunSizes A B (expandTwos N) := by
    intro N hNv; induction hlen : N.length using Nat.strong_induction_on generalizing N with
    | _ len ih =>
      rcases validEx312Comp_decomp hNv with rfl | rfl | ⟨M₀, hM₀, rfl | rfl⟩
      · simp
      · exact ⟨by simp, isGoodRunSizes_singleton_one h1⟩
      · obtain ⟨hp₀, hg₀⟩ := ih M₀.length (by simp [← hlen]) M₀ hM₀ rfl
        rw [expandTwos_append_two]; refine ⟨fun k hk ↦ (List.mem_append.mp hk).elim (hp₀ k)
          (fun h ↦ by simp at h; omega), (isGoodRunSizes_append_freeze_iff h1 _
          (by rw [mem_ex312_union_iff]; omega)).mpr ⟨hg₀, by rw [mem_ex312_union_iff]; omega⟩⟩
      · obtain ⟨hp₀, hg₀⟩ := ih M₀.length (by simp [← hlen]) M₀ hM₀ rfl
        rw [expandTwos_append_five]; refine ⟨fun k hk ↦ (List.mem_append.mp hk).elim (hp₀ k)
          (fun h ↦ by simp at h; omega), (isGoodRunSizes_append_large_iff A B _ (by omega)
          (by rw [mem_ex312_union_iff]; omega)).mpr ⟨hg₀, by rw [mem_ex312_union_iff]; omega⟩⟩
  obtain ⟨hp, hg⟩ := hgen M hMv
  exact mem_goodRunCompositions_iff.mpr ⟨mem_posCompositions_iff.mpr
    ⟨hp, (expandTwos_sum M).trans (mem_posCompositions_iff.mp hMp).2⟩, hg⟩
private lemma expandTwos_inj_on_valid {M₁ M₂ : List ℕ} (h₁ : ValidEx312Comp M₁)
    (h₂ : ValidEx312Comp M₂) (hEq : expandTwos M₁ = expandTwos M₂) : M₁ = M₂ := by
  induction hlen : M₁.length using Nat.strong_induction_on generalizing M₁ M₂ with
  | _ len ih =>
    rcases validEx312Comp_decomp h₁ with rfl | rfl | ⟨M₀, hM₀, rfl | rfl⟩ <;>
      rcases validEx312Comp_decomp h₂ with rfl | rfl | ⟨N₀, hN₀, rfl | rfl⟩ <;>
      simp only [expandTwos_nil, expandTwos_singleton_one, expandTwos_append_two,
        expandTwos_append_five] at hEq
    · rfl
    · simp at hEq
    · simp at hEq
    · simp at hEq
    · simp at hEq
    · rfl
    · have hl := congrArg List.length hEq; simp at hl
    · have gl := congrArg List.getLast? hEq; simp at gl
    · simp at hEq
    · have hl := congrArg List.length hEq; simp at hl
    · rw [ih M₀.length (by simp [← hlen]) hM₀ hN₀ (List.append_inj_left' hEq rfl) rfl]
    · have gl := congrArg List.getLast? hEq; simp at gl
    · simp at hEq
    · have gl := congrArg List.getLast? hEq; simp at gl
    · have gl := congrArg List.getLast? hEq; simp at gl
    · rw [ih M₀.length (by simp [← hlen]) hM₀ hN₀ (List.append_inj_left' hEq rfl) rfl]
private lemma exists_validEx312Comp_of_good {ℓ : ℕ} {K : List ℕ}
    (hK : K ∈ goodRunCompositions ({1} ∪ {a ∈ oddPosSet | 5 ≤ a}) {b ∈ evenPosSet | 6 ≤ b} ℓ) :
    ∃ M ∈ posCompositions ℓ, ValidEx312Comp M ∧ expandTwos M = K := by
  let A := ({1} : Set ℕ) ∪ {a ∈ oddPosSet | 5 ≤ a}
  induction hlen : K.length using Nat.strong_induction_on generalizing K ℓ with
  | _ len ih =>
    rcases goodRunCompositions_cases (Or.inl rfl : 1 ∈ A) hK with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨K₀, a, rfl, _, ha, hna, hle, hK₀⟩ |
        ⟨K₀, b, rfl, hb2, hb, hnb, hle, hK₀⟩
    · exact ⟨[], by simp [posCompositions_zero], fun i ↦ Fin.elim0 i, rfl⟩
    · exact ⟨[1], by simp [posCompositions_one],
        fun ⟨i, hi⟩ ↦ by simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi; simp,
        rfl⟩
    · rw [mem_ex312_union_iff] at ha hna; have ha1 : a = 1 := by omega
      subst ha1; obtain ⟨M₀, hM₀p, hM₀v, hM₀eq⟩ := ih K₀.length (by simp [← hlen]) hK₀ rfl
      rcases mem_posCompositions_iff.mp hM₀p with ⟨hpos₀, hsum₀⟩
      exact ⟨M₀ ++ [2], mem_posCompositions_iff.mpr
        ⟨fun k hk ↦ (List.mem_append.mp hk).elim (hpos₀ k) (fun h ↦ by simp at h; omega),
          by simp [hsum₀]; omega⟩,
        validEx312Comp_append_two_or_five (Or.inl rfl) hM₀v, by simp [hM₀eq]⟩
    · rw [mem_ex312_union_iff] at hb hnb; have hb5 : b = 5 := by omega
      subst hb5; obtain ⟨M₀, hM₀p, hM₀v, hM₀eq⟩ := ih K₀.length (by simp [← hlen]) hK₀ rfl
      rcases mem_posCompositions_iff.mp hM₀p with ⟨hpos₀, hsum₀⟩
      exact ⟨M₀ ++ [5], mem_posCompositions_iff.mpr
        ⟨fun k hk ↦ (List.mem_append.mp hk).elim (hpos₀ k) (fun h ↦ by simp at h; omega),
          by simp [hsum₀]; omega⟩,
        validEx312Comp_append_two_or_five (Or.inr rfl) hM₀v, by simp [hM₀eq]⟩
/-- Repaired run-weight formula for `A ∪ B = {1} ∪ [5, ∞)`: for every `ℓ : ℕ`,
`weightR2 ({1} ∪ {a ∈ oddPosSet | 5 ≤ a}) {b ∈ evenPosSet | 6 ≤ b} ℓ` counts positive compositions
of `ℓ` into parts in `{2, 5}` with an optional leading `1`. -/
theorem example_3_14_weightR2_repaired (ℓ : ℕ) :
    weightR2 ({1} ∪ {a ∈ oddPosSet | 5 ≤ a}) {b ∈ evenPosSet | 6 ≤ b} ℓ =
      ((posCompositions ℓ).filter fun K ↦
        ∀ i : Fin K.length, K[i] = 2 ∨ K[i] = 5 ∨ (i.val = 0 ∧ K[i] = 1)).card := by
  symm
  change ((posCompositions ℓ).filter ValidEx312Comp).card =
    (goodRunCompositions ({1} ∪ {a ∈ oddPosSet | 5 ≤ a}) {b ∈ evenPosSet | 6 ≤ b} ℓ).card
  exact Finset.card_bij (fun M _ ↦ expandTwos M)
    (fun _ hM ↦ expandTwos_mem_good (Finset.mem_filter.mp hM).1 (Finset.mem_filter.mp hM).2)
    (fun _ h₁ _ h₂ hEq ↦
      expandTwos_inj_on_valid (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 hEq)
    fun _ hK ↦ let ⟨M, hp, hv, hEq⟩ := exists_validEx312Comp_of_good hK
      ⟨M, Finset.mem_filter.mpr ⟨hp, hv⟩, hEq⟩
/-- Run-weight witness at `ℓ = 7` for `A = {1} ∪ {a ∈ oddPosSet | 5 ≤ a}` and
`B = {b ∈ evenPosSet | 6 ≤ b}`: the true single-run weight at `ℓ = 7` is `3` (`1/2/3/4/5/6/7`,
`1/2/34567`, and `12345/6/7`), whereas `⌊7 / 5⌋ + 1 = 2`. -/
theorem errata_example_3_14_weight_seven :
    weightR2 ({1} ∪ {a ∈ oddPosSet | 5 ≤ a}) {b ∈ evenPosSet | 6 ≤ b} 7 = 3 ∧
      7 / 5 + 1 = 2 := by
  refine ⟨?_, by decide⟩; rw [example_3_14_weightR2_repaired 7]
  have hEq : ((posCompositions 7).filter fun K ↦
      ∀ i : Fin K.length, K[i] = 2 ∨ K[i] = 5 ∨ (i.val = 0 ∧ K[i] = 1)) =
      {[1, 2, 2, 2], [2, 5], [5, 2]} := by
    ext M; simp only [Finset.mem_filter, mem_posCompositions_iff, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨⟨_, hsum⟩, hMv⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> decide⟩
    rcases M with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
    · simp at hsum
    · have h0 := hMv ⟨0, by simp⟩; simp at h0 hsum; omega
    · have h0 := hMv ⟨0, by simp⟩; have h1 := hMv ⟨1, by simp⟩; simp at h0 h1 hsum ⊢; omega
    · have h0 := hMv ⟨0, by simp⟩; have h1 := hMv ⟨1, by simp⟩; have h2 := hMv ⟨2, by simp⟩
      simp at h0 h1 h2 hsum; omega
    · have h0 := hMv ⟨0, by simp⟩; have h1 := hMv ⟨1, by simp⟩
      have h2 := hMv ⟨2, by simp⟩; have h3 := hMv ⟨3, by simp⟩; simp at h0 h1 h2 h3 hsum ⊢; omega
    · have h1 := hMv ⟨1, by simp⟩; have h2 := hMv ⟨2, by simp⟩
      have h3 := hMv ⟨3, by simp⟩; have h4 := hMv ⟨4, by simp⟩; simp at h1 h2 h3 h4 hsum; omega
  rw [hEq]; decide
/-- Under all odd-endedness assumptions (`A ⊆ oddPosSet`, `B ⊆ evenPosSet`, `1 ∈ A`,
`IsOddEnded A B`) for `A = {1} ∪ {a ∈ oddPosSet | 5 ≤ a}` and `B = {b ∈ evenPosSet | 6 ≤ b}`,
the partition `12345/6/7` on `OrderedSetPartition (Finset.Icc 1 7)` is a valid fixed point of
`involutionR2` forming a single increasing run (`{6}` and `{7}` form a freeze-skip pair since
`2 ∉ A ∪ B`). -/
theorem errata_example_3_14_third_fixed_partition :
    let A : Set ℕ := {1} ∪ {a ∈ oddPosSet | 5 ≤ a}
    let B : Set ℕ := {b ∈ evenPosSet | 6 ≤ b}
    let P : OrderedSetPartition (Finset.Icc 1 7) :=
      ⟨[Finset.Icc 1 5, {6}, {7}], by decide, by decide, by decide⟩
    A ⊆ oddPosSet ∧ B ⊆ evenPosSet ∧ 1 ∈ A ∧ IsOddEnded A B ∧
      P.sortedUnderlying = List.range' 1 7 ∧
      P ∈ validPartitions (Finset.Icc 1 7) A B ∧
      IsABGood A B P ∧ involutionR2 A B P = P := by
  intro A B P
  have h1 : 1 ∈ A := Or.inl rfl
  have h5 : 5 ∈ A := Or.inr ⟨⟨2, by omega⟩, le_rfl⟩
  have hnmem2 : ∀ {n : ℕ}, n = 2 → n ∉ A ∪ B := by rintro _ rfl; rw [mem_ex312_union_iff]; omega
  have hnmem4 : ∀ {n : ℕ}, n = 4 → n ∉ A ∪ B := by rintro _ rfl; rw [mem_ex312_union_iff]; omega
  have hgood : IsABGood A B P := by
    rw [isABGood_iff, show partitionRunBlocks P = [[Finset.Icc 1 5, {6}, {7}]] by
      rw [partitionRunBlocks_def]; decide]
    intro seg hseg; rw [List.mem_singleton.mp hseg,
      show ([Finset.Icc 1 5, {6}, {7}] : List (Finset ℕ)).map Finset.card = [5, 1, 1] by decide]
    exact (isGoodRunSizes_append_freeze_iff h1 [5] (hnmem2 rfl)).mpr
      ⟨(isGoodRunSizes_append_large_iff A B [] (by omega) (hnmem4 rfl)).mpr
        ⟨isGoodRunSizes_nil A B, Or.inl h5⟩, Or.inl h1⟩
  refine ⟨fun _ h ↦ h.elim (· ▸ odd_one) And.left, fun _ hx ↦ hx.1, h1, ?_, ?_, ?_, hgood, ?_⟩
  · rw [isOddEnded_iff]; intro n hn hev; rcases hev with ⟨k, rfl⟩
    rw [mem_ex312_union_iff] at hn; rw [mem_ex312_union_iff, mem_ex312_union_iff]
    exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  · rw [OrderedSetPartition.sortedUnderlying_def]
    have hsort5 : (Finset.Icc 1 5).sort (· ≤ ·) = [1, 2, 3, 4, 5] := by
      rw [show Finset.Icc 1 5 = ([1, 2, 3, 4, 5] : List ℕ).toFinset by decide]
      exact (List.toFinset_sort (· ≤ ·) (by decide)).mpr (by decide)
    simp [P, hsort5]; rfl
  · rw [mem_validPartitions_iff]; intro C hC
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl
    · rw [show (Finset.Icc 1 5).card = 5 by decide]; exact Or.inl h5
    · exact Or.inl h1
    · exact Or.inl h1
  · ext1
    refine (blocks_involutionR2_caseC A B (by decide) (by decide) (by decide)
      (hnmem2 (by decide))).trans ?_
    let Q := (P.dropLast (by decide)).dropLast (by decide)
    rw [blocks_involutionR2_caseE A B (P := Q) (by decide) (by decide) (hnmem4 (by decide)),
      involutionR2_of_blocks_eq_nil A B (P := Q.dropLast (by decide)) (by decide)]; decide
end SpecializationsAndErrata

end Papers.arxiv_2303_14057
