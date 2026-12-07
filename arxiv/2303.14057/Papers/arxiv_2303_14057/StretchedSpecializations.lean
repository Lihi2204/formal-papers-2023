module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Engbers, David Galvin, and Cliff Smyth (Clifford Smyth),
"Reciprocals of thinned exponential series", arXiv:2303.14057v2 (4-arxiv-submission-2.tex,
2023-03-24), https://arxiv.org/abs/2303.14057v2. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_14057.StretchedInterpretations
public import Papers.arxiv_2303_14057.SpecializationsR2

/-!
# Stretched Run-Weight Permutation Interpretation and Section 4.4 Specializations

Formalization of the `(b, r)`-stretched and `r`-stretched run weights `w_ℓ` and permutation
weights `w_σ` (Section 4.3, ), `(1, 2)` agreement with
`weightR2` and `permWeightR2`, and Section 4.4 recoveries of Gessel's `r`-stretched increasing-run
theorem (`\cite[Proposition 2.4]{Gessel}`) and David and Barton's bounded-run theorem
(`\cite[pp. 156--157]{DavidBarton}`) from Engbers, Galvin, and Smyth, *"Reciprocals of thinned
exponential series"* ([arXiv:2303.14057v2](https://arxiv.org/abs/2303.14057v2),
`4-arxiv-submission-2.tex`), proved under standard Lean axioms.

## Main declarations & source correspondence (`4-arxiv-submission-2.tex`)
- **Sec. 4.3, Defs. 4.6–4.7 & Cor. 4.8 (, ll. 781–808)**:
  `weightStretched`, `weightR`, `permWeightStretched`, `permWeightR`,
  `weightStretched_eq_card_singleRunPartitions`, `weightR_eq_card_singleRunPartitions`,
  `lem_w_sigma_stretched`, `lem_w_sigma_r`, `cor_perminterp_stretched`, `cor_perminterpstretched`,
  `isGoodStretchedRunSizes_one_two_iff`, `weightR_two_eq_weightR2`,
  `permWeightR_two_eq_permWeightR2`.
- **Sec. 4.4, **: Gessel `r`-stretched theorem
  (`\cite[Proposition 2.4]{Gessel}`, ll. 812–814): `gessel_r_stretched_weightR`,
  `gessel_r_stretched_recovery`; David and Barton bounded-run theorem
  (`\cite[pp. 156--157]{DavidBarton}`, ll. 815–817): `david_barton_weightR`,
  `david_barton_recovery`.
-/

public section
namespace Papers.arxiv_2303_14057
open Combinatorics

/-! ### Stretched Run Weights, Permutation Weights, and Corollary 4.8 -/

section StretchedWeights

private noncomputable def goodStretchedRunCompositions (b r : ℕ) (A B : Set ℕ) (ℓ : ℕ) :
    Finset (List ℕ) :=
  @Finset.filter _ (IsGoodStretchedRunSizes b r A B)
    (fun K ↦ Classical.propDecidable (IsGoodStretchedRunSizes b r A B K))
    (posCompositions ℓ)
private lemma mem_goodStretchedRunCompositions_iff {b r : ℕ} {A B : Set ℕ} {ℓ : ℕ} {K : List ℕ} :
    K ∈ goodStretchedRunCompositions b r A B ℓ ↔
      K ∈ posCompositions ℓ ∧ IsGoodStretchedRunSizes b r A B K :=
  @Finset.mem_filter _ _
    (fun L ↦ Classical.propDecidable (IsGoodStretchedRunSizes b r A B L)) _ _
/-- General `(b, r)`-stretched weight `w_ℓ` of an increasing run of length `ℓ`. -/
noncomputable def weightStretched (b r : ℕ) (A B : Set ℕ) (ℓ : ℕ) : ℕ :=
  (goodStretchedRunCompositions b r A B ℓ).card
theorem weightStretched_def (b r : ℕ) (A B : Set ℕ) (ℓ : ℕ) :
    weightStretched b r A B ℓ =
      (@Finset.filter _ (IsGoodStretchedRunSizes b r A B)
        (fun K ↦ Classical.propDecidable (IsGoodStretchedRunSizes b r A B K))
        (posCompositions ℓ)).card := by rfl
@[simp, grind =] theorem weightStretched_zero (b r : ℕ) (A B : Set ℕ) :
    weightStretched b r A B 0 = 1 := by
  change (goodStretchedRunCompositions b r A B 0).card = 1
  rw [show goodStretchedRunCompositions b r A B 0 = {[]} from by
    ext K; rw [mem_goodStretchedRunCompositions_iff, posCompositions_zero, Finset.mem_singleton]
    exact ⟨And.left, fun h ↦ ⟨h, h ▸ isGoodStretchedRunSizes_nil b r A B⟩⟩, Finset.card_singleton]
/-- The `r`-stretched weight `w_ℓ` (`b = 1` specialization of `weightStretched`). -/
noncomputable def weightR (A B : Set ℕ) (r ℓ : ℕ) : ℕ := weightStretched 1 r A B ℓ
theorem weightR_def (A B : Set ℕ) (r ℓ : ℕ) :
    weightR A B r ℓ = weightStretched 1 r A B ℓ := by rfl
@[simp, grind =] theorem weightR_zero (A B : Set ℕ) (r : ℕ) : weightR A B r 0 = 1 :=
  weightStretched_zero 1 r A B
/-- General `(b, r)`-stretched permutation weight `w_σ`. -/
noncomputable def permWeightStretched (b r : ℕ) (A B : Set ℕ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((maxIncreasingRunLengths σ).map (weightStretched b r A B)).prod
theorem permWeightStretched_def (b r : ℕ) (A B : Set ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permWeightStretched b r A B σ =
      ((maxIncreasingRunLengths σ).map (weightStretched b r A B)).prod := by rfl
/-- The `r`-stretched permutation weight `w_σ` (`b = 1` specialization of
`permWeightStretched`). -/
noncomputable def permWeightR (A B : Set ℕ) (r : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  permWeightStretched 1 r A B σ
theorem permWeightR_def (A B : Set ℕ) (r : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permWeightR A B r σ = ((maxIncreasingRunLengths σ).map (weightR A B r)).prod := by rfl

private def sliceWordStretched : List ℕ → List ℕ → List (Finset ℕ)
  | [], _ => []
  | k :: ks, w => (w.take k).toFinset :: sliceWordStretched ks (w.drop k)
private lemma sliceWordStretched_card_flatMap_sort (seg : List (Finset ℕ)) :
    sliceWordStretched (seg.map Finset.card) (seg.flatMap fun C ↦ C.sort (· ≤ ·)) = seg := by
  induction seg with
  | nil => rfl
  | cons C rest ih =>
    simp only [List.map_cons, List.flatMap_cons, sliceWordStretched]
    rw [(Finset.length_sort (· ≤ ·) (s := C)).symm, List.take_left, List.drop_left, ih]
    congr 1; ext x; simp
private lemma sliceWordStretched_spec_of_pairwise_lt {K r : List ℕ} (hr : r.Pairwise (· < ·))
    (hpos : ∀ k ∈ K, 1 ≤ k) (hsum : K.sum = r.length) :
    (∀ C ∈ sliceWordStretched K r, C.Nonempty) ∧
      (sliceWordStretched K r).map Finset.card = K ∧
      (sliceWordStretched K r).flatMap (fun C ↦ C.sort (· ≤ ·)) = r ∧
      (sliceWordStretched K r).IsChain BlockLt := by
  induction K generalizing r with
  | nil => obtain rfl := List.eq_nil_of_length_eq_zero hsum.symm; simp [sliceWordStretched]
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
      by simp [sliceWordStretched, hcard₁, hcard₂],
      by simp [sliceWordStretched, hsort₁, hflat₂, hsplit], ?_⟩
    dsimp only [sliceWordStretched]
    rcases hsw : sliceWordStretched ks (r.drop k) with _ | ⟨D, _⟩
    · exact List.IsChain.singleton _
    · rw [hsw] at hflat₂ hch₂; rw [List.isChain_cons_cons]
      refine ⟨blockLt_iff.mpr fun x hx y hy ↦ hcross x (List.mem_toFinset.mp hx) y ?_, hch₂⟩
      rw [← hflat₂, List.flatMap_cons]
      exact List.mem_append_left _ ((Finset.mem_sort (· ≤ ·)).mpr hy)
private lemma partition_of_flatMap_sort' {s : Finset ℕ} {w : List ℕ} (hw_nodup : w.Nodup)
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
private lemma card_stretchedGoodPartitions_filter_sortedUnderlying (b r : ℕ) (A B : Set ℕ)
    {s : Finset ℕ} {w : List ℕ} (hw_nodup : w.Nodup) (hw_set : w.toFinset = s) :
    ((stretchedGoodPartitions s b r A B).filter fun P ↦ P.sortedUnderlying = w).card =
      (((w.splitBy fun a c ↦ decide (a < c)).map List.length).map
        (weightStretched b r A B)).prod := by
  set runs := w.splitBy fun a c ↦ decide (a < c) with hruns_eq
  have hruns := List.splitBy_eq_iff.mp hruns_eq.symm
  let T := Fintype.piFinset fun i : Fin runs.length ↦
    goodStretchedRunCompositions b r A B runs[i.val].length
  rw [show ((runs.map List.length).map (weightStretched b r A B)).prod = T.card from by
    rw [Fintype.card_piFinset, show ((runs.map List.length).map (weightStretched b r A B)) =
      List.ofFn (fun i : Fin runs.length ↦ weightStretched b r A B runs[i.val].length) from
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
    rw [mem_goodStretchedRunCompositions_iff, mem_posCompositions_iff]
    refine ⟨⟨fun k hk ↦ ?_, ?_⟩,
      (isStretchedGood_iff.mp (mem_stretchedGoodPartitions_iff.mp hPgood)) _
        (List.getElem_mem hlen)⟩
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
    rw [← sliceWordStretched_card_flatMap_sort (partitionRunBlocks P₁)[i],
      ← sliceWordStretched_card_flatMap_sort (partitionRunBlocks P₂)[i],
      congrFun hEq ⟨i, hi⟩, ← hr₁, ← hr₂]
  · intro f hf; rw [Fintype.mem_piFinset] at hf
    let segs : List (List (Finset ℕ)) :=
      List.ofFn fun i : Fin runs.length ↦ sliceWordStretched (f i) runs[i.val]
    have hseg_spec : ∀ i : Fin runs.length,
        (∀ C ∈ sliceWordStretched (f i) runs[i.val], C.Nonempty) ∧
          (sliceWordStretched (f i) runs[i.val]).map Finset.card = f i ∧
          (sliceWordStretched (f i) runs[i.val]).flatMap (fun C ↦ C.sort (· ≤ ·)) = runs[i.val] ∧
          (sliceWordStretched (f i) runs[i.val]).IsChain BlockLt := fun i ↦ by
      rcases mem_posCompositions_iff.mp
        (mem_goodStretchedRunCompositions_iff.mp (hf i)).1 with ⟨hpos, hsum⟩
      exact sliceWordStretched_spec_of_pairwise_lt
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
      ⟨segs.flatten, partition_of_flatMap_sort' hw_nodup hw_set hne hflat⟩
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
        have hs₁ : sliceWordStretched (f ⟨j, hj1⟩) runs[j] ≠ [] :=
          fun h0 ↦ hr₁ (by rw [← (hseg_spec ⟨j, hj1⟩).2.2.1, h0]; rfl)
        have hs₂ : sliceWordStretched (f ⟨j + 1, hj⟩) runs[j + 1] ≠ [] :=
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
    refine ⟨P, Finset.mem_filter.mpr ⟨mem_stretchedGoodPartitions_iff.mpr ?_,
      by rw [OrderedSetPartition.sortedUnderlying_def, hPblocks, hflat]⟩, funext fun i ↦ ?_⟩
    · rw [isStretchedGood_iff, hprb]; intro seg hseg; rcases List.mem_ofFn.mp hseg with ⟨i, rfl⟩
      rw [(hseg_spec i).2.1]; exact (mem_goodStretchedRunCompositions_iff.mp (hf i)).2
    · dsimp only
      rw [show (partitionRunBlocks P)[i.val]'(by rw [hprb, List.length_ofFn]; exact i.isLt) =
        sliceWordStretched (f i) runs[i.val] by simp [hprb, segs], (hseg_spec i).2.1]

private lemma pairwise_lt_range'' (a n : ℕ) : (List.range' a n).Pairwise (· < ·) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.pairwise_cons]
    exact ⟨fun x hx ↦ by simp only [List.mem_range'_1] at hx; omega, ih (a + 1)⟩

/-- Combinatorial characterization of `weightStretched b r A B ℓ` as the number of
`(b, r)`-stretched good ordered set partitions of `[ℓ]` forming the single increasing run
`1, 2, ..., ℓ`. -/
theorem weightStretched_eq_card_singleRunPartitions (b r : ℕ) (A B : Set ℕ) (ℓ : ℕ) :
    weightStretched b r A B ℓ =
      ((stretchedGoodPartitions (Finset.Icc 1 ℓ) b r A B).filter
        fun P ↦ P.sortedUnderlying = List.range' 1 ℓ).card := by
  have hw_set : (List.range' 1 ℓ).toFinset = Finset.Icc 1 ℓ := by
    ext x; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]; omega
  rw [card_stretchedGoodPartitions_filter_sortedUnderlying b r A B List.nodup_range' hw_set]
  rcases eq_or_ne ℓ 0 with rfl | hℓ; · simp
  rw [show (List.range' 1 ℓ).splitBy (fun a c ↦ decide (a < c)) = [List.range' 1 ℓ] from
    List.splitBy_eq_iff.mpr ⟨by simp, by simp [hℓ], fun g hg ↦ List.mem_singleton.mp hg ▸
      (List.IsChain.iff fun _ _ ↦ decide_eq_true_iff).mpr (pairwise_lt_range'' 1 ℓ).isChain,
      List.IsChain.singleton _⟩]; simp

/-- Combinatorial characterization of `weightR A B r ℓ` as the number of `(A, B, r)`-good
ordered set partitions of `[ℓ]` forming the single increasing run `1, 2, ..., ℓ`. -/
theorem weightR_eq_card_singleRunPartitions (A B : Set ℕ) (r ℓ : ℕ) :
    weightR A B r ℓ =
      ((abrGoodPartitions (Finset.Icc 1 ℓ) A B r).filter
        fun P ↦ P.sortedUnderlying = List.range' 1 ℓ).card := by
  rw [abrGoodPartitions_def, weightR_def]
  exact weightStretched_eq_card_singleRunPartitions 1 r A B ℓ

private lemma getElem_map_val_permWord' {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ)
    (hi : i < ((NSym.permWord σ).map PNat.val).length) :
    ((NSym.permWord σ).map PNat.val)[i] =
      (σ ⟨i, by simpa [NSym.length_permWord] using hi⟩).val + 1 := by
  rw [List.getElem_map, NSym.getElem_permWord]; rfl
private lemma map_val_permWord_nodup' {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((NSym.permWord σ).map PNat.val).Nodup := by
  rw [NSym.permWord_def, List.map_ofFn, List.nodup_ofFn]; intro i j hEq
  change (σ i).val + 1 = (σ j).val + 1 at hEq; exact σ.injective (Fin.ext (by omega))
private lemma toFinset_map_val_permWord' {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((NSym.permWord σ).map PNat.val).toFinset = Finset.Icc 1 n := by
  ext x; simp only [List.mem_toFinset, List.mem_iff_getElem, Finset.mem_Icc]; constructor
  · rintro ⟨i, hi, rfl⟩; rw [getElem_map_val_permWord']
    have hlt := (σ ⟨i, by simpa [NSym.length_permWord] using hi⟩).isLt; omega
  · rintro ⟨hx1, hxn⟩; obtain ⟨i, hi⟩ := σ.surjective ⟨x - 1, by omega⟩
    exact ⟨i.val, by simp [NSym.length_permWord, i.isLt],
      by rw [getElem_map_val_permWord', hi]; dsimp; omega⟩
private lemma orderedSetPartitionUnderlyingPerm_eq_perm_iff' {n : ℕ}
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
    getElem_map_val_permWord'] at hopt; dsimp only [Fin.eta] at hopt; omega

/-- General `(b, r)`-stretched fiber count: the number of `(b, r)`-stretched good ordered set
partitions of `[n]` with underlying permutation `σ` equals `permWeightStretched b r A B σ`. -/
theorem lem_w_sigma_stretched (b r : ℕ) (A B : Set ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((stretchedGoodPartitions (Finset.Icc 1 n) b r A B).filter
      fun P ↦ orderedSetPartitionUnderlyingPerm P = σ).card = permWeightStretched b r A B σ := by
  rw [show ((stretchedGoodPartitions (Finset.Icc 1 n) b r A B).filter
      fun P ↦ orderedSetPartitionUnderlyingPerm P = σ) =
    (stretchedGoodPartitions (Finset.Icc 1 n) b r A B).filter
      (fun P ↦ P.sortedUnderlying = (NSym.permWord σ).map PNat.val) from by
      ext P; simp [orderedSetPartitionUnderlyingPerm_eq_perm_iff'],
    card_stretchedGoodPartitions_filter_sortedUnderlying b r A B (map_val_permWord_nodup' σ)
      (toFinset_map_val_permWord' σ), splitBy_lt_map_pnat_val]
  rw [show (((NSym.permWord σ).splitBy fun a c ↦ decide (a < c)).map (List.map PNat.val)).map
      List.length = maxIncreasingRunLengths σ from by
    rw [maxIncreasingRunLengths_eq_splitBy_lt, List.map_map]; congr 1; funext l; simp,
    permWeightStretched_def]

/-- `r`-stretched fiber count (`b = 1`): the number of `(A, B, r)`-good ordered set partitions of
`[n]` with underlying permutation `σ` equals `permWeightR A B r σ`. -/
theorem lem_w_sigma_r (A B : Set ℕ) (r : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((abrGoodPartitions (Finset.Icc 1 n) A B r).filter
      fun P ↦ orderedSetPartitionUnderlyingPerm P = σ).card = permWeightR A B r σ := by
  rw [abrGoodPartitions_def, permWeightR_def]
  exact lem_w_sigma_stretched 1 r A B σ

/-- General `(b, r)`-stretched permutation-weight interpretation of `(F_{A,B}(x))⁻¹`. -/
theorem cor_perminterp_stretched {F : Type*} [CommRing F] [Algebra ℚ F] {b r : ℕ}
    (hb : 1 ≤ b) (hr : 2 ≤ r) {A B : Set ℕ} (hA : A ⊆ stretchedOddSet b r)
    (hB : B ⊆ stretchedEvenSet b r) (hOE : IsStretchedOddEnded b r A B) (hbA : b ∈ A) (n : ℕ) :
    (n.factorial : F) *
        PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.thinnedExp F A B) 1) =
      ∑ σ : Equiv.Perm (Fin n), (permWeightStretched b r A B σ : F) := by
  rw [cor_partitioninterp_stretched hb hr hA hB hOE hbA n]
  have hdisj :
      ((Finset.univ : Finset (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n))).PairwiseDisjoint
        fun σ ↦ (stretchedGoodPartitions (Finset.Icc 1 n) b r A B).filter
          fun P ↦ orderedSetPartitionUnderlyingPerm P = σ :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [show stretchedGoodPartitions (Finset.Icc 1 n) b r A B =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).biUnion fun σ ↦
        (stretchedGoodPartitions (Finset.Icc 1 n) b r A B).filter
          fun P ↦ orderedSetPartitionUnderlyingPerm P = σ from by ext P; simp,
    Finset.card_biUnion hdisj, Nat.cast_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [lem_w_sigma_stretched b r A B σ]

/-- The `r`-stretched permutation-weight interpretation (`b = 1`): for `2 ≤ r`,
`A ⊆ {x ≥ 1 | x ≡ 1 (mod r)}`, `B ⊆ {x ≥ 1 | x ≡ 0 (mod r)}`, `IsStretchedOddEnded 1 r A B`,
and `1 ∈ A`, `n! * [x^n] (F_{A,B}(x))⁻¹ = ∑ σ, permWeightR A B r σ`. -/
theorem cor_perminterpstretched {F : Type*} [CommRing F] [Algebra ℚ F] {r : ℕ} (hr : 2 ≤ r)
    {A B : Set ℕ} (hA : A ⊆ {x : ℕ | 1 ≤ x ∧ x % r = 1})
    (hB : B ⊆ {x : ℕ | 1 ≤ x ∧ x % r = 0})
    (hOE : IsStretchedOddEnded 1 r A B) (h1 : 1 ∈ A) (n : ℕ) :
    (n.factorial : F) *
        PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.thinnedExp F A B) 1) =
      ∑ σ : Equiv.Perm (Fin n), (permWeightR A B r σ : F) := by
  have hA' : A ⊆ stretchedOddSet 1 r := fun x hx ↦
    (mem_stretchedOddSet_one_iff hr).mpr (hA hx)
  have hB' : B ⊆ stretchedEvenSet 1 r := fun x hx ↦
    (mem_stretchedEvenSet_one_iff hr).mpr (hB hx)
  exact cor_perminterp_stretched le_rfl hr hA' hB' hOE h1 n

/-- `(1, 2)` agreement of `IsGoodStretchedRunSizes` and `IsGoodRunSizes` on any list `K` under
odd-endedness. -/
theorem isGoodStretchedRunSizes_one_two_iff {A B : Set ℕ} (hA : A ⊆ oddPosSet)
    (hB : B ⊆ evenPosSet) (hOE : IsOddEnded A B) (h1 : 1 ∈ A) (K : List ℕ) :
    IsGoodStretchedRunSizes 1 2 A B K ↔ IsGoodRunSizes A B K := by
  rcases eq_or_ne K [] with rfl | hKne
  · simp
  by_cases hpos : ∀ k ∈ K, 1 ≤ k
  · have hA' : A ⊆ stretchedOddSet 1 2 := fun x hx ↦ by
      rw [stretchedOddSet_one_two]; exact hA hx
    have hB' : B ⊆ stretchedEvenSet 1 2 := fun x hx ↦ by
      rw [stretchedEvenSet_one_two]; exact hB hx
    have hOE' : IsStretchedOddEnded 1 2 A B :=
      (isStretchedOddEnded_one_two_iff_of_subset hA hB).mpr hOE
    have hw_set : (List.range' 1 K.sum).toFinset = Finset.Icc 1 K.sum := by
      ext x; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]; omega
    obtain ⟨hne, hcard, hflat, hch⟩ :=
      sliceWordStretched_spec_of_pairwise_lt (pairwise_lt_range'' 1 K.sum) hpos (by simp)
    have hne_sw : sliceWordStretched K (List.range' 1 K.sum) ≠ [] :=
      fun h0 ↦ hKne (by rw [← hcard, h0]; rfl)
    let P : OrderedSetPartition (Finset.Icc 1 K.sum) := (orderedSetPartitionEquivSubtype _).symm
      ⟨sliceWordStretched K (List.range' 1 K.sum),
        partition_of_flatMap_sort' List.nodup_range' hw_set hne hflat⟩
    have hPblocks : P.blocks = sliceWordStretched K (List.range' 1 K.sum) := rfl
    have hpart : partitionRunBlocks P = [P.blocks] := by
      rw [partitionRunBlocks_def, hPblocks]
      rcases hbl : sliceWordStretched K (List.range' 1 K.sum) with _ | ⟨C, rest⟩
      · exact False.elim (hne_sw hbl)
      · rw [List.splitBy_eq_iff]
        refine ⟨by simp, by simp, fun g hg ↦ List.mem_singleton.mp hg ▸
            ((List.IsChain.iff fun _ _ ↦ decide_eq_true_iff).mpr (hbl ▸ hch)),
          List.IsChain.singleton _⟩
    have hst : IsStretchedGood 1 2 A B P ↔ IsGoodStretchedRunSizes 1 2 A B K := by
      rw [isStretchedGood_iff, hpart]
      simp only [List.mem_singleton, forall_eq, hPblocks, hcard]
    have hab : IsABGood A B P ↔ IsGoodRunSizes A B K := by
      rw [isABGood_iff, hpart]
      simp only [List.mem_singleton, forall_eq, hPblocks, hcard]
    rw [← hst, ← hab,
      ← involutionStretched_eq_self_iff_isStretchedGood le_rfl le_rfl hA' hB' hOE' h1 P,
      ← involutionR2_eq_self_iff_isABGood h1 P]
    exact and_congr_right fun hP ↦ by
      rw [involutionStretched_one_two_eq_involutionR2 hA hB hOE hP]
  · push Not at hpos; rcases hpos with ⟨k, hk, hlt⟩
    have hk0 : k = 0 := by omega
    subst hk0
    have h0AB : (0 : ℕ) ∉ A ∪ B := by
      rintro (h | h)
      · exact Nat.ne_of_gt (hA h).pos rfl
      · exact Nat.ne_of_gt (hB h).2 rfl
    refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim ?_⟩
    · rcases (isGoodStretchedRunSizes_iff.mp h).1 0 hk with h1' | ht | hb'
      · omega
      · exact h0AB (isStretchedTop_iff_union.mp ht).1
      · exact h0AB (isStretchedBottom_iff_union.mp hb').1
    · rcases (isGoodRunSizes_iff.mp h).1 0 hk with h1' | ht | hb'
      · omega
      · exact h0AB (isTop_iff_union.mp ht).1
      · exact h0AB (isBottom_iff_union.mp hb').1

/-- `(1, 2)` agreement of `weightR A B 2 ℓ` and `weightR2 A B ℓ`. -/
theorem weightR_two_eq_weightR2 {A B : Set ℕ} (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet)
    (hOE : IsOddEnded A B) (h1 : 1 ∈ A) (ℓ : ℕ) :
    weightR A B 2 ℓ = weightR2 A B ℓ := by
  rw [weightR_def, weightStretched_def, weightR2_def]
  congr 1; ext K; simp only [Finset.mem_filter, and_congr_right_iff]
  exact fun _ ↦ isGoodStretchedRunSizes_one_two_iff hA hB hOE h1 K

/-- `(1, 2)` agreement of `permWeightR A B 2 σ` and `permWeightR2 A B σ`. -/
theorem permWeightR_two_eq_permWeightR2 {A B : Set ℕ} (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet)
    (hOE : IsOddEnded A B) (h1 : 1 ∈ A) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permWeightR A B 2 σ = permWeightR2 A B σ := by
  rw [permWeightR_def, permWeightR2_def,
    List.map_congr_left fun ℓ _ ↦ weightR_two_eq_weightR2 hA hB hOE h1 ℓ]

end StretchedWeights

/-! ### Section 4.4: Gessel's `r`-Stretched and David–Barton Recoveries -/

section Section44Specializations

private lemma goodStretchedRunCompositions_cases {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {A B : Set ℕ} (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) (hbA : b ∈ A) {ℓ : ℕ} {K : List ℕ}
    (hK : K ∈ goodStretchedRunCompositions b r A B ℓ) :
    (K = [] ∧ ℓ = 0) ∨
      (∃ K₀ d, K = K₀ ++ d :: List.replicate (r - 1) b ∧ d ∈ stretchedOddSet b r ∧
        d ∈ A ∪ B ∧ d + (r - 1) * b ∉ A ∪ B ∧ d + (r - 1) * b ≤ ℓ ∧
        K₀ ∈ goodStretchedRunCompositions b r A B (ℓ - (d + (r - 1) * b))) ∨
      (∃ K₁ x, K = K₁ ++ [x] ∧ ¬ CanRGroupTail b r (K₁ ++ [x]) ∧
        (x = b ∨ (x ≠ b ∧ x ∈ stretchedOddSet b r ∧ x - b ∉ A ∪ B)) ∧
        x ∈ A ∪ B ∧ x ≤ ℓ ∧ K₁ ∈ goodStretchedRunCompositions b r A B (ℓ - x)) := by
  rcases mem_goodStretchedRunCompositions_iff.mp hK with ⟨hKp, hgood⟩
  rcases mem_posCompositions_iff.mp hKp with ⟨hpos, hsum⟩
  rcases eq_or_ne K [] with rfl | hne
  · exact Or.inl ⟨rfl, by simpa using hsum.symm⟩
  · by_cases hG : CanRGroupTail b r K
    · rw [canRGroupTail_def] at hG; rcases hG with ⟨_, hlen, hmatch⟩
      rcases hd : K.drop (K.length - r) with _ | ⟨d, rest⟩
      · rw [hd] at hmatch; exact False.elim hmatch
      · rw [hd] at hmatch
        have hrest_eq : rest = List.replicate (r - 1) b := by
          refine List.ext_getElem (by
            have hdl : (d :: rest).length = r := by rw [← hd, List.length_drop]; omega
            simp only [List.length_cons] at hdl; simp [List.length_replicate]; omega)
            fun i hi₁ hi₂ ↦ ?_
          rw [List.getElem_replicate]; exact hmatch.1 _ (List.getElem_mem hi₁)
        let K₀ := K.take (K.length - r)
        have hKeq : K = K₀ ++ d :: List.replicate (r - 1) b := by
          rw [← hrest_eq, ← hd]; exact (List.take_append_drop _ K).symm
        rw [hKeq] at hgood hsum
        have hnmem : d + (r - 1) * b ∉ A ∪ B := fun hm ↦
          not_isGoodStretchedRunSizes_append_merge hb hr hA hB hOE hbA K₀ hmatch.2 hm hgood
        obtain ⟨hg₀, hdAB⟩ :=
          (isGoodStretchedRunSizes_append_freeze_iff hb hr hA hB hOE hbA K₀ hmatch.2 hnmem).mp
            hgood
        have hsum_tail : (d :: List.replicate (r - 1) b).sum = d + (r - 1) * b := by
          simp [List.sum_replicate]
        rw [List.sum_append, hsum_tail] at hsum
        exact Or.inr (Or.inl ⟨K₀, d, hKeq, hmatch.2, hdAB, hnmem, by omega,
          mem_goodStretchedRunCompositions_iff.mpr ⟨mem_posCompositions_iff.mpr
            ⟨fun k hk ↦ hpos k (by rw [hKeq]; exact List.mem_append_left _ hk), by omega⟩, hg₀⟩⟩)
    · let K₁ := K.dropLast; let x := K.getLast hne
      have hKeq : K = K₁ ++ [x] := (List.dropLast_append_getLast hne).symm
      rw [hKeq] at hG hgood hsum
      have hxA : x ∈ A := by
        rcases (isGoodStretchedRunSizes_iff.mp hgood).1 x (by simp) with hxb | ht | hb'
        · rwa [hxb]
        · exact isStretchedTop_mem_left hb hr hB hOE ht
        · exact isStretchedBottom_mem_left hb hr hB hOE hb'
      have hxAB : x ∈ A ∪ B := Or.inl hxA
      have hxO : x ∈ stretchedOddSet b r := hA hxA
      have hx_cases : x = b ∨ (x ≠ b ∧ x ∈ stretchedOddSet b r ∧ x - b ∉ A ∪ B) := by
        rcases eq_or_ne x b with rfl | hne_b
        · exact Or.inl rfl
        · refine Or.inr ⟨hne_b, hxO, fun hsub ↦ ?_⟩
          exact not_isGoodStretchedRunSizes_append_split hb hr hA hB hOE hbA K₁ hne_b hxO
            hsub hgood
      obtain ⟨hg₁, _⟩ :=
        (isGoodStretchedRunSizes_append_skip_iff hb hr hA hB hOE hbA K₁ hG hx_cases).mp hgood
      simp only [List.sum_append, List.sum_singleton] at hsum
      exact Or.inr (Or.inr ⟨K₁, x, hKeq, hG, hx_cases, hxAB, by omega,
        mem_goodStretchedRunCompositions_iff.mpr ⟨mem_posCompositions_iff.mpr
          ⟨fun k hk ↦ hpos k (by rw [hKeq]; exact List.mem_append_left _ hk), by omega⟩, hg₁⟩⟩)

private lemma replicate_one_good_of_lt {r : ℕ} {A B : Set ℕ} (h1 : 1 ∈ A) {ℓ : ℕ} (hℓ : ℓ < r) :
    IsGoodStretchedRunSizes 1 r A B (List.replicate ℓ 1) := by
  rw [isGoodStretchedRunSizes_iff]
  refine ⟨fun k hk ↦ Or.inl (List.eq_of_mem_replicate hk), fun i hi ht hnb ↦ ?_,
    fun i hi _ _ _ ↦ by simp [List.length_replicate] at hi; omega⟩
  simp only [List.length_replicate] at hi
  simp only [List.getElem_replicate] at hnb
  exact False.elim (hnb (isStretchedBottom_self h1))

private lemma replicate_one_append_one_eq_cons {r : ℕ} :
    List.replicate (r - 1) 1 ++ [1] = 1 :: List.replicate (r - 1) 1 :=
  (List.replicate_succ' (a := 1) (n := r - 1)).symm.trans
    (List.replicate_succ (a := 1) (n := r - 1))

private lemma mem_gesselStretched_union_iff {m r x : ℕ} (hr : 2 ≤ r) :
    x ∈ {a ∈ stretchedOddSet 1 r | a ≤ (m - 1) * r + 1} ∪
        {b ∈ stretchedEvenSet 1 r | b ≤ (m - 1) * r + 1} ↔
      1 ≤ x ∧ x ≤ (m - 1) * r + 1 ∧ (x % r = 1 ∨ x % r = 0) := by
  simp only [Set.mem_union, Set.mem_ofPred_eq, mem_stretchedOddSet_one_iff hr,
    mem_stretchedEvenSet_one_iff hr]
  refine ⟨fun h ↦ h.elim (fun ⟨⟨hx1, hmod⟩, hle⟩ ↦ ⟨hx1, hle, Or.inl hmod⟩)
      (fun ⟨⟨hx1, hmod⟩, hle⟩ ↦ ⟨hx1, hle, Or.inr hmod⟩),
    fun ⟨hx1, hle, hmod⟩ ↦ hmod.elim (fun h1 ↦ Or.inl ⟨⟨hx1, h1⟩, hle⟩)
      (fun h0 ↦ Or.inr ⟨⟨hx1, h0⟩, hle⟩)⟩

private def gesselStretchedTuples (m r : ℕ) : ℕ → List ℕ
  | 0 => []
  | q + 1 => gesselStretchedTuples m r q ++ ((m - 1) * r + 1) :: List.replicate (r - 1) 1
@[simp] private lemma gesselStretchedTuples_zero (m r : ℕ) :
    gesselStretchedTuples m r 0 = [] := rfl
private lemma gesselStretchedTuples_sum (m r q : ℕ) (hm : 1 ≤ m) (hr : 2 ≤ r) :
    (gesselStretchedTuples m r q).sum = q * (m * r) := by
  induction q with
  | zero => simp
  | succ q ih =>
    simp only [gesselStretchedTuples, List.sum_append, List.sum_cons, List.sum_replicate,
      smul_eq_mul, mul_one, ih]
    have hmr : (m - 1) * r + 1 + (r - 1) = m * r := by
      rcases m with _ | m; · omega
      simp [Nat.succ_mul]; omega
    rw [Nat.succ_mul q (m * r)]; omega
private lemma gesselStretchedTuples_pos (m r q : ℕ) :
    ∀ k ∈ gesselStretchedTuples m r q, 1 ≤ k := by
  induction q with
  | zero => simp
  | succ q ih =>
    intro k hk; simp only [gesselStretchedTuples, List.mem_append, List.mem_cons] at hk
    rcases hk with hk | rfl | hk'
    · exact ih k hk
    · omega
    · rw [List.eq_of_mem_replicate hk']

private def gesselStretchedCanonical (m r ℓ : ℕ) : List ℕ :=
  List.replicate (ℓ % (m * r)) 1 ++ gesselStretchedTuples m r (ℓ / (m * r))

private lemma gesselStretchedCanonical_one_eq_replicate (r ℓ : ℕ) (hr : 2 ≤ r) :
    gesselStretchedCanonical 1 r ℓ = List.replicate ℓ 1 := by
  have hall1 : ∀ q : ℕ, ∀ k ∈ gesselStretchedTuples 1 r q, k = 1 := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      intro k hk; simp only [gesselStretchedTuples, List.mem_append, List.mem_cons] at hk
      rcases hk with hk | rfl | hk'
      · exact ih k hk
      · simp
      · exact List.eq_of_mem_replicate hk'
  have h1 : ∀ k ∈ gesselStretchedCanonical 1 r ℓ, k = 1 := by
    intro k hk; rcases List.mem_append.mp hk with hk | hk
    · exact List.eq_of_mem_replicate hk
    · exact hall1 _ k hk
  have hsum : (gesselStretchedCanonical 1 r ℓ).sum = ℓ := by
    dsimp [gesselStretchedCanonical]
    rw [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
      gesselStretchedTuples_sum 1 r _ le_rfl hr]
    have hdiv := Nat.mod_add_div ℓ (1 * r); rw [mul_comm (1 * r)] at hdiv; omega
  have hrep : gesselStretchedCanonical 1 r ℓ =
      List.replicate (gesselStretchedCanonical 1 r ℓ).length 1 :=
    List.ext_getElem (by simp) fun i hi _ ↦ by
      rw [List.getElem_replicate]; exact h1 _ (List.getElem_mem hi)
  have hlen : (gesselStretchedCanonical 1 r ℓ).length = ℓ := by
    have hs := congrArg List.sum hrep; simp only [List.sum_replicate, smul_eq_mul, mul_one] at hs
    omega
  rw [hrep, hlen]

private lemma gesselStretched_isStretchedOddEnded {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) :
    IsStretchedOddEnded 1 r
      {a ∈ stretchedOddSet 1 r | a ≤ (m - 1) * r + 1}
      {b ∈ stretchedEvenSet 1 r | b ≤ (m - 1) * r + 1} := by
  rw [isStretchedOddEnded_iff_even_pred_succ le_rfl hr (fun _ ↦ And.left) (fun _ ↦ And.left)]
  intro x hx
  rcases mem_stretchedEvenSet_iff.mp hx.1 with ⟨j, hj, hx_eq⟩
  rw [mul_one] at hx_eq; subst hx_eq
  have hxle : j * r ≤ (m - 1) * r + 1 := hx.2
  have hmr : (m - 1) * r + r = m * r := by
    rcases m with _ | m; · omega
    simp [Nat.succ_mul]
  have hjm : j < m := by
    by_contra hge; push Not at hge
    have : m * r ≤ j * r := Nat.mul_le_mul_right r hge
    omega
  have hpred : j * r - (r - 1) * 1 = (j - 1) * r + 1 := by
    rcases j with _ | j; · omega
    simp [Nat.succ_mul]; omega
  have hsucc : j * r + 1 ≤ (m - 1) * r + 1 := by
    have : j * r ≤ (m - 1) * r := Nat.mul_le_mul_right r (by omega)
    omega
  exact ⟨⟨by rw [hpred]; exact ⟨j - 1, (mul_one _).symm⟩, by rw [hpred]; omega⟩,
    ⟨⟨j, (mul_one _).symm⟩, hsucc⟩⟩

private lemma gesselStretchedCanonical_mem_and_good {m r ℓ : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r)
    (hmod : ℓ % (m * r) < r) :
    gesselStretchedCanonical m r ℓ ∈
      goodStretchedRunCompositions 1 r
        {a ∈ stretchedOddSet 1 r | a ≤ (m - 1) * r + 1}
        {b ∈ stretchedEvenSet 1 r | b ≤ (m - 1) * r + 1} ℓ := by
  let A := {a ∈ stretchedOddSet 1 r | a ≤ (m - 1) * r + 1}
  let B := {b ∈ stretchedEvenSet 1 r | b ≤ (m - 1) * r + 1}
  have h1 : 1 ∈ A := ⟨left_mem_stretchedOddSet 1 r, by omega⟩
  have hA : A ⊆ stretchedOddSet 1 r := fun _ ↦ And.left
  have hB : B ⊆ stretchedEvenSet 1 r := fun _ ↦ And.left
  have hOE : IsStretchedOddEnded 1 r A B := gesselStretched_isStretchedOddEnded hm hr
  rw [mem_goodStretchedRunCompositions_iff, mem_posCompositions_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k hk; rcases List.mem_append.mp hk with hk | hk
    · rw [List.eq_of_mem_replicate hk]
    · exact gesselStretchedTuples_pos m r _ k hk
  · dsimp [gesselStretchedCanonical]
    rw [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
      gesselStretchedTuples_sum m r _ hm hr]
    have hdiv := Nat.mod_add_div ℓ (m * r); rw [mul_comm (m * r)] at hdiv; omega
  · suffices ∀ q, IsGoodStretchedRunSizes 1 r A B
        (List.replicate (ℓ % (m * r)) 1 ++ gesselStretchedTuples m r q) from
      this (ℓ / (m * r))
    intro q; induction q with
    | zero =>
      simp only [gesselStretchedTuples_zero, List.append_nil]
      exact replicate_one_good_of_lt h1 hmod
    | succ q ih =>
      rw [gesselStretchedTuples, ← List.append_assoc]
      have hdO : (m - 1) * r + 1 ∈ stretchedOddSet 1 r := ⟨m - 1, (mul_one _).symm⟩
      have hnmem : ((m - 1) * r + 1) + (r - 1) * 1 ∉ A ∪ B := by
        rw [mem_gesselStretched_union_iff hr]; omega
      exact (isGoodStretchedRunSizes_append_freeze_iff le_rfl hr hA hB hOE h1 _ hdO hnmem).mpr
        ⟨ih, Or.inl ⟨hdO, le_rfl⟩⟩

private lemma eq_gesselStretchedCanonical_of_good {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) {ℓ : ℕ}
    {K : List ℕ}
    (hK : K ∈ goodStretchedRunCompositions 1 r
      {a ∈ stretchedOddSet 1 r | a ≤ (m - 1) * r + 1}
      {b ∈ stretchedEvenSet 1 r | b ≤ (m - 1) * r + 1} ℓ) :
    ℓ % (m * r) < r ∧ K = gesselStretchedCanonical m r ℓ := by
  let A := {a ∈ stretchedOddSet 1 r | a ≤ (m - 1) * r + 1}
  let B := {b ∈ stretchedEvenSet 1 r | b ≤ (m - 1) * r + 1}
  have h1 : 1 ∈ A := ⟨left_mem_stretchedOddSet 1 r, by omega⟩
  have hA : A ⊆ stretchedOddSet 1 r := fun _ ↦ And.left
  have hB : B ⊆ stretchedEvenSet 1 r := fun _ ↦ And.left
  have hOE : IsStretchedOddEnded 1 r A B := gesselStretched_isStretchedOddEnded hm hr
  induction hlen : K.length using Nat.strong_induction_on generalizing K ℓ with
  | _ len ih =>
    rcases goodStretchedRunCompositions_cases le_rfl hr hA hB hOE h1 hK with
      ⟨rfl, rfl⟩ | ⟨K₀, d, rfl, hdO, hdAB, hnmem, hle, hK₀⟩ |
        ⟨K₁, x, rfl, hnG, hx_cases, hxAB, hle, hK₁⟩
    · exact ⟨by rw [Nat.zero_mod]; omega, by simp [gesselStretchedCanonical, Nat.zero_div]⟩
    · rcases mem_stretchedOddSet_iff.mp hdO with ⟨j, hd_eq⟩
      rw [mul_one] at hd_eq; subst hd_eq
      have hjle : j * r + 1 ≤ (m - 1) * r + 1 := (mem_gesselStretched_union_iff hr).mp hdAB |>.2.1
      have hmr : (m - 1) * r + r = m * r := by
        rcases m with _ | m; · omega
        simp [Nat.succ_mul]
      have hjm : j < m := by
        by_contra hge; push Not at hge
        have : m * r ≤ j * r := Nat.mul_le_mul_right r hge
        omega
      have hnot_lt : ¬ j + 1 < m := by
        intro hlt; apply hnmem; rw [mem_gesselStretched_union_iff hr]
        have hsum_eq : j * r + 1 + (r - 1) * 1 = (j + 1) * r := by
          simp [Nat.succ_mul]; omega
        have hle' : (j + 1) * r ≤ (m - 1) * r + 1 := by
          have : (j + 1) * r ≤ (m - 1) * r := Nat.mul_le_mul_right r (by omega)
          omega
        rw [hsum_eq]
        exact ⟨Nat.mul_pos (by omega) (by omega), hle', Or.inr (Nat.mul_mod_left (j + 1) r)⟩
      have hj_eq : j = m - 1 := by omega
      have hstep : (m - 1) * r + 1 + (r - 1) * 1 = m * r := by omega
      subst hj_eq
      rw [hstep] at hle hK₀
      obtain ⟨hmod₀, hK₀eq⟩ := ih K₀.length (by simp [← hlen, List.length_replicate]) hK₀ rfl
      have hℓ_eq : ℓ = (ℓ - m * r) + m * r := by omega
      have hmod : ℓ % (m * r) = (ℓ - m * r) % (m * r) := by
        conv_lhs => rw [hℓ_eq, Nat.add_mod_right]
      have hdiv : ℓ / (m * r) = (ℓ - m * r) / (m * r) + 1 := by
        conv_lhs => rw [hℓ_eq, Nat.add_div_right _ (Nat.mul_pos hm (by omega))]
      exact ⟨hmod ▸ hmod₀, by
        rw [hK₀eq, gesselStretchedCanonical, gesselStretchedCanonical, hmod, hdiv,
          gesselStretchedTuples, List.append_assoc]⟩
    · have hx1 : x = 1 := by
        rcases hx_cases with rfl | ⟨hne1, hxO, hsub⟩
        · rfl
        · exfalso; apply hsub; rw [mem_gesselStretched_union_iff hr]
          rcases mem_stretchedOddSet_iff.mp hxO with ⟨j, hx_eq⟩
          rw [mul_one] at hx_eq; subst hx_eq
          have hj1 : 1 ≤ j := by
            rcases j with _ | j; · simp at hne1
            omega
          have hxle := ((mem_gesselStretched_union_iff hr).mp hxAB).2.1
          have hsub_eq : j * r + 1 - 1 = j * r := by omega
          rw [hsub_eq]
          exact ⟨Nat.mul_pos hj1 (by omega), by omega, Or.inr (Nat.mul_mod_left j r)⟩
      subst hx1
      obtain ⟨hmod₁, hK₁eq⟩ := ih K₁.length (by simp [← hlen]) hK₁ rfl
      rcases eq_or_ne m 1 with rfl | hm2
      · refine ⟨by rw [one_mul]; exact Nat.mod_lt ℓ (by omega), ?_⟩
        rw [hK₁eq, gesselStretchedCanonical_one_eq_replicate r (ℓ - 1) hr,
          gesselStretchedCanonical_one_eq_replicate r ℓ hr,
          ← List.replicate_succ', show ℓ - 1 + 1 = ℓ by omega]
      · have hq0 : (ℓ - 1) / (m * r) = 0 := by
          by_contra hq_ne
          obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hq_ne
          apply hnG
          have hK₁_suf : ∃ pref, K₁ = pref ++ List.replicate (r - 1) 1 := by
            refine ⟨List.replicate ((ℓ - 1) % (m * r)) 1 ++
              gesselStretchedTuples m r q ++ [(m - 1) * r + 1], ?_⟩
            rw [hK₁eq, gesselStretchedCanonical, hq, gesselStretchedTuples]
            simp [List.append_assoc]
          rcases hK₁_suf with ⟨pref, hpref⟩
          have hcat : K₁ ++ [1] = pref ++ (1 :: List.replicate (r - 1) 1) := by
            rw [hpref, List.append_assoc, replicate_one_append_one_eq_cons]
          have hlen_r : (1 :: List.replicate (r - 1) 1).length = r := by
            simp [List.length_replicate]; omega
          rw [canRGroupTail_def]
          refine ⟨hr, by rw [hcat, List.length_append, hlen_r]; omega, ?_⟩
          have hsub_len : (K₁ ++ [1]).length - r = pref.length := by
            rw [hcat, List.length_append, hlen_r, Nat.add_sub_cancel]
          rw [hsub_len, hcat, List.drop_left]
          exact ⟨fun u hu ↦ List.eq_of_mem_replicate hu, left_mem_stretchedOddSet 1 r⟩
        have hlt_mr : ℓ - 1 < m * r :=
          (Nat.div_eq_zero_iff_lt (Nat.mul_pos hm (by omega))).mp hq0
        have hlt_r : ℓ - 1 < r := by rwa [Nat.mod_eq_of_lt hlt_mr] at hmod₁
        have hne_r1 : ℓ - 1 ≠ r - 1 := by
          intro hEq; apply hnG
          rw [hK₁eq, gesselStretchedCanonical, hq0, gesselStretchedTuples_zero, List.append_nil,
            Nat.mod_eq_of_lt hlt_mr, hEq]
          have hcat := replicate_one_append_one_eq_cons (r := r)
          have hlen_r : (1 :: List.replicate (r - 1) 1).length = r := by
            simp [List.length_replicate]; omega
          rw [canRGroupTail_def]
          refine ⟨hr, by rw [hcat, hlen_r], ?_⟩
          rw [hcat, hlen_r, Nat.sub_self, List.drop_zero]
          exact ⟨fun u hu ↦ List.eq_of_mem_replicate hu, left_mem_stretchedOddSet 1 r⟩
        have hℓ_lt_r : ℓ < r := by omega
        have hmr_ge : r ≤ m * r := by simpa using Nat.mul_le_mul_right r hm
        have hℓ_lt_mr : ℓ < m * r := lt_of_lt_of_le hℓ_lt_r hmr_ge
        exact ⟨by rwa [Nat.mod_eq_of_lt hℓ_lt_mr], by
          rw [hK₁eq, gesselStretchedCanonical, gesselStretchedCanonical, hq0,
            Nat.div_eq_of_lt hℓ_lt_mr, gesselStretchedTuples_zero, List.append_nil,
            List.append_nil, Nat.mod_eq_of_lt hlt_mr, Nat.mod_eq_of_lt hℓ_lt_mr,
            ← List.replicate_succ', show ℓ - 1 + 1 = ℓ by omega]⟩

/-- Gessel `r`-stretched run weight: for `1 ≤ m`, `2 ≤ r`, and
`A ∪ B = {1, r, r + 1, ..., (m - 1)r, (m - 1)r + 1}`, `weightR A B r ℓ` equals `1` if
`ℓ % (m * r) < r` (i.e. `ℓ = k * m * r + j` with `0 ≤ j ≤ r - 1`) and `0` otherwise. -/
theorem gessel_r_stretched_weightR {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) (ℓ : ℕ) :
    weightR {a ∈ stretchedOddSet 1 r | a ≤ (m - 1) * r + 1}
        {b ∈ stretchedEvenSet 1 r | b ≤ (m - 1) * r + 1} r ℓ =
      if ℓ % (m * r) < r then 1 else 0 := by
  rw [weightR_def, weightStretched_def]
  change (goodStretchedRunCompositions 1 r _ _ ℓ).card = _
  split_ifs with hmod
  · rw [show goodStretchedRunCompositions 1 r
        {a ∈ stretchedOddSet 1 r | a ≤ (m - 1) * r + 1}
        {b ∈ stretchedEvenSet 1 r | b ≤ (m - 1) * r + 1} ℓ =
        {gesselStretchedCanonical m r ℓ} from by
      ext K; simp only [Finset.mem_singleton]
      exact ⟨fun hK ↦ (eq_gesselStretchedCanonical_of_good hm hr hK).2,
        fun hEq ↦ hEq ▸ gesselStretchedCanonical_mem_and_good hm hr hmod⟩, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun K hK ↦ hmod (eq_gesselStretchedCanonical_of_good hm hr hK).1

private lemma prod_map_ite_one_zero' {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] :
    (l.map fun x ↦ if p x then (1 : ℕ) else 0).prod = if ∀ x ∈ l, p x then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.mem_cons, forall_eq_or_imp]
    by_cases ha : p a <;> by_cases hr : ∀ x ∈ rest, p x <;> simp [ha, hr]

/-- Gessel `r`-stretched reciprocal recovery: for `1 ≤ m` and `2 ≤ r`,
`n! * [x^n] (F_{A,B}(x))⁻¹` counts permutations of `[n]` whose maximal increasing runs all have
length `k * m * r + j` with `0 ≤ j ≤ r - 1` (`ℓ % (m * r) < r`). -/
theorem gessel_r_stretched_recovery {F : Type*} [CommRing F] [Algebra ℚ F] {m r : ℕ}
    (hm : 1 ≤ m) (hr : 2 ≤ r) (n : ℕ) :
    (n.factorial : F) *
        PowerSeries.coeff n (PowerSeries.invOfUnit
          (PowerSeries.thinnedExp F {a ∈ stretchedOddSet 1 r | a ≤ (m - 1) * r + 1}
            {b ∈ stretchedEvenSet 1 r | b ≤ (m - 1) * r + 1}) 1) =
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        fun σ ↦ ∀ ℓ ∈ maxIncreasingRunLengths σ, ℓ % (m * r) < r).card : F) := by
  let A := {a ∈ stretchedOddSet 1 r | a ≤ (m - 1) * r + 1}
  let B := {b ∈ stretchedEvenSet 1 r | b ≤ (m - 1) * r + 1}
  have hA : A ⊆ {x : ℕ | 1 ≤ x ∧ x % r = 1} := fun x hx ↦
    (mem_stretchedOddSet_one_iff hr).mp hx.1
  have hB : B ⊆ {x : ℕ | 1 ≤ x ∧ x % r = 0} := fun x hx ↦
    (mem_stretchedEvenSet_one_iff hr).mp hx.1
  have hOE : IsStretchedOddEnded 1 r A B := gesselStretched_isStretchedOddEnded hm hr
  rw [cor_perminterpstretched hr hA hB hOE ⟨left_mem_stretchedOddSet 1 r, by omega⟩ n]
  have hw : ∀ σ : Equiv.Perm (Fin n), permWeightR A B r σ =
      if ∀ ℓ ∈ maxIncreasingRunLengths σ, ℓ % (m * r) < r then 1 else 0 := fun σ ↦ by
    rw [permWeightR_def, List.map_congr_left fun ℓ _ ↦ gessel_r_stretched_weightR hm hr ℓ,
      prod_map_ite_one_zero']
  simp_rw [hw, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_boole]

private lemma david_barton_isStretchedOddEnded {r : ℕ} (hr : 2 ≤ r) :
    IsStretchedOddEnded 1 r (stretchedOddSet 1 r) (stretchedEvenSet 1 r) := by
  rw [isStretchedOddEnded_iff_even_pred_succ le_rfl hr subset_rfl subset_rfl]
  intro x hx
  rcases mem_stretchedEvenSet_iff.mp hx with ⟨j, hj, hx_eq⟩
  rw [mul_one] at hx_eq; subst hx_eq
  have hpred : j * r - (r - 1) * 1 = (j - 1) * r + 1 := by
    rcases j with _ | j; · omega
    simp [Nat.succ_mul]; omega
  exact ⟨by rw [hpred]; exact ⟨j - 1, (mul_one _).symm⟩, ⟨j, (mul_one _).symm⟩⟩

private lemma david_barton_good_iff {r : ℕ} (hr : 2 ≤ r) (ℓ : ℕ) (K : List ℕ) :
    K ∈ goodStretchedRunCompositions 1 r (stretchedOddSet 1 r) (stretchedEvenSet 1 r) ℓ ↔
      ℓ ≤ r - 1 ∧ K = List.replicate ℓ 1 := by
  let A := stretchedOddSet 1 r; let B := stretchedEvenSet 1 r
  have h1 : 1 ∈ A := left_mem_stretchedOddSet 1 r
  have hOE : IsStretchedOddEnded 1 r A B := david_barton_isStretchedOddEnded hr
  refine ⟨fun hK ↦ ?_, ?_⟩
  · induction hlen : K.length using Nat.strong_induction_on generalizing K ℓ with
    | _ len ih =>
      rcases goodStretchedRunCompositions_cases le_rfl hr subset_rfl subset_rfl hOE h1 hK with
        ⟨rfl, rfl⟩ | ⟨_, d, _, hdO, _, hnmem, _⟩ | ⟨K₁, x, rfl, hnG, hx_cases, _, _, hK₁⟩
      · exact ⟨by omega, rfl⟩
      · exfalso; apply hnmem; rcases mem_stretchedOddSet_iff.mp hdO with ⟨j, hd_eq⟩
        rw [mul_one] at hd_eq; subst hd_eq
        exact Or.inr ⟨j + 1, by omega, by simp [Nat.succ_mul]; omega⟩
      · have hx1 : x = 1 := by
          rcases hx_cases with rfl | ⟨hne1, hxO, hsub⟩
          · rfl
          · exfalso; apply hsub; rcases mem_stretchedOddSet_iff.mp hxO with ⟨j, hx_eq⟩
            rw [mul_one] at hx_eq; subst hx_eq
            have hj1 : 1 ≤ j := by
              rcases j with _ | j; · simp at hne1
              omega
            exact Or.inr ⟨j, hj1, by omega⟩
        subst hx1
        obtain ⟨hlt₁, hK₁eq⟩ := ih K₁.length (by simp [← hlen]) (ℓ - 1) K₁ hK₁ rfl
        have hne_r1 : ℓ - 1 ≠ r - 1 := by
          intro hEq; apply hnG
          rw [hK₁eq, hEq]
          have hcat := replicate_one_append_one_eq_cons (r := r)
          have hlen_r : (1 :: List.replicate (r - 1) 1).length = r := by
            simp [List.length_replicate]; omega
          rw [canRGroupTail_def]
          refine ⟨hr, by rw [hcat, hlen_r], ?_⟩
          rw [hcat, hlen_r, Nat.sub_self, List.drop_zero]
          exact ⟨fun u hu ↦ List.eq_of_mem_replicate hu, left_mem_stretchedOddSet 1 r⟩
        exact ⟨by omega, by rw [hK₁eq, ← List.replicate_succ', show ℓ - 1 + 1 = ℓ by omega]⟩
  · rintro ⟨hℓ, rfl⟩
    exact mem_goodStretchedRunCompositions_iff.mpr
      ⟨mem_posCompositions_iff.mpr ⟨fun k hk ↦ by rw [List.eq_of_mem_replicate hk], by simp⟩,
        replicate_one_good_of_lt h1 (by omega)⟩

/-- David–Barton run weight: for `2 ≤ r` and `A = stretchedOddSet 1 r`,
`B = stretchedEvenSet 1 r` (`A ∪ B = {1, r, r + 1, 2r, ...}`),
`weightR A B r ℓ = if ℓ ≤ r - 1 then 1 else 0`. -/
theorem david_barton_weightR {r : ℕ} (hr : 2 ≤ r) (ℓ : ℕ) :
    weightR (stretchedOddSet 1 r) (stretchedEvenSet 1 r) r ℓ =
      if ℓ ≤ r - 1 then 1 else 0 := by
  rw [weightR_def, weightStretched_def]
  change (goodStretchedRunCompositions 1 r _ _ ℓ).card = _
  split_ifs with hℓ
  · rw [show goodStretchedRunCompositions 1 r (stretchedOddSet 1 r) (stretchedEvenSet 1 r) ℓ =
        {List.replicate ℓ 1} from by
      ext K; simp only [Finset.mem_singleton, david_barton_good_iff hr ℓ K]
      exact ⟨And.right, fun h ↦ ⟨hℓ, h⟩⟩, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun K hK ↦ hℓ ((david_barton_good_iff hr ℓ K).mp hK).1

/-- David–Barton reciprocal recovery: for `2 ≤ r` and `A = stretchedOddSet 1 r`,
`B = stretchedEvenSet 1 r`, `n! * [x^n] (F_{A,B}(x))⁻¹` counts permutations of `[n]` whose
maximal increasing runs all have length at most `r - 1`. -/
theorem david_barton_recovery {F : Type*} [CommRing F] [Algebra ℚ F] {r : ℕ} (hr : 2 ≤ r)
    (n : ℕ) :
    (n.factorial : F) *
        PowerSeries.coeff n (PowerSeries.invOfUnit
          (PowerSeries.thinnedExp F (stretchedOddSet 1 r) (stretchedEvenSet 1 r)) 1) =
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        fun σ ↦ ∀ ℓ ∈ maxIncreasingRunLengths σ, ℓ ≤ r - 1).card : F) := by
  let A := stretchedOddSet 1 r; let B := stretchedEvenSet 1 r
  have hA : A ⊆ {x : ℕ | 1 ≤ x ∧ x % r = 1} := fun x hx ↦
    (mem_stretchedOddSet_one_iff hr).mp hx
  have hB : B ⊆ {x : ℕ | 1 ≤ x ∧ x % r = 0} := fun x hx ↦
    (mem_stretchedEvenSet_one_iff hr).mp hx
  have hOE : IsStretchedOddEnded 1 r A B := david_barton_isStretchedOddEnded hr
  rw [cor_perminterpstretched hr hA hB hOE (left_mem_stretchedOddSet 1 r) n]
  have hw : ∀ σ : Equiv.Perm (Fin n), permWeightR A B r σ =
      if ∀ ℓ ∈ maxIncreasingRunLengths σ, ℓ ≤ r - 1 then 1 else 0 := fun σ ↦ by
    rw [permWeightR_def, List.map_congr_left fun ℓ _ ↦ david_barton_weightR hr ℓ,
      prod_map_ite_one_zero']
  simp_rw [hw, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_boole]

end Section44Specializations

end Papers.arxiv_2303_14057
