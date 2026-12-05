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
# Fixed-Point Characterization and Partition Interpretation for `r = 2`

Formalization of the structural fixed-point characterization of `involutionR2`, the main odd-ended
theorem, Lemma 3.3, and the ordered set
partition interpretation (Definition 3.5 , Corollary 3.6
) from Engbers, Galvin, and Smyth, *"Reciprocals of thinned exponential
series"* ([arXiv:2303.14057v1](https://arxiv.org/abs/2303.14057v1), `4-arxiv-submission-2.tex`),
proved under standard Lean axioms.

## Main declarations & source correspondence (`4-arxiv-submission-2.tex`)
- **Sec. 1, Thm. 1.4 (, ll. 148–156)**: `thm_odd_ended`.
- **Sec. 3.1, Lemma 3.3 (, ll. 372–386)**:
  `involutionR2_eq_self_iff_isABGood`, `involutionR2_fixed_mem_posPartitions`, `lem_topbottomelts`.
- **Sec. 3.2, Def. 3.5 & Cor. 3.6 (,
  ll. 403–424)**: `partitionRunBlocks`, `flatten_partitionRunBlocks`,
  `sortedUnderlying_splitBy_lt_eq_map_partitionRunBlocks`,
  `map_sum_card_partitionRunBlocks_eq_maxIncreasingRunLengths`, `inFreezeSkipPair`,
  `IsGoodRunSizes`, `IsABGood`, `abGoodPartitions`, `cor_partitioninterp`.
-/

public section
namespace Papers.arxiv_2303_14057
open Combinatorics

/-! ### Run-Segment Decomposition of Ordered Set Partitions -/
section RunDecomposition

private lemma splitBy_ne_nil_of_ne_nil {α : Type*} (r : α → α → Bool) {l : List α} (hl : l ≠ []) :
    l.splitBy r ≠ [] := fun h ↦ hl (by simpa [h] using (List.flatten_splitBy r l).symm)
private lemma getLast_getLast_splitBy {α : Type*} (r : α → α → Bool) {l : List α} (hl : l ≠ []) :
    let ms := l.splitBy r; have hms : ms ≠ [] := splitBy_ne_nil_of_ne_nil r hl
    have hg : ms.getLast hms ≠ [] :=
      fun h0 ↦ List.nil_notMem_splitBy r l (h0 ▸ List.getLast_mem hms)
    (ms.getLast hms).getLast hg = l.getLast hl := by
  intro ms hms hg
  have hf : ms.dropLast.flatten ++ ms.getLast hms = l := by
    simpa [List.flatten_append] using
      (congrArg List.flatten (List.dropLast_append_getLast hms)).trans (List.flatten_splitBy r l)
  have hlast := congrArg List.getLast? hf
  rwa [List.getLast?_eq_some_getLast hl, List.getLast?_append_of_ne_nil _ hg,
    List.getLast?_eq_some_getLast hg, Option.some.injEq] at hlast
private lemma isChain_append_singleton_of_head {α : Type*} (R : α → α → Prop)
    {init : List (List α)} {g : List α} (hg : g ≠ []) {x : α}
    (hc : (init ++ [g]).IsChain fun g₁ g₂ ↦ ∃ h₁ h₂, R (g₁.getLast h₁) (g₂.head h₂)) :
    (init ++ [g ++ [x]]).IsChain fun g₁ g₂ ↦ ∃ h₁ h₂, R (g₁.getLast h₁) (g₂.head h₂) := by
  induction init with
  | nil => simp
  | cons a rest ih =>
    rcases rest with _ | ⟨b, rest'⟩
    · simp only [List.nil_append, List.cons_append, List.isChain_cons_cons, List.IsChain.singleton,
        and_true] at hc ⊢
      obtain ⟨h₁, _, hr⟩ := hc
      exact ⟨h₁, List.append_ne_nil_of_left_ne_nil hg _, by rwa [List.head_append_of_ne_nil hg]⟩
    · simp only [List.cons_append, List.isChain_cons_cons] at hc ⊢; exact ⟨hc.1, ih hc.2⟩
private lemma splitBy_append_singleton_of_false {α : Type*} (r : α → α → Bool) {l : List α}
    (hl : l ≠ []) {x : α} (hf : r (l.getLast hl) x = false) :
    (l ++ [x]).splitBy r = l.splitBy r ++ [[x]] := by
  have hms := splitBy_ne_nil_of_ne_nil r hl
  have hspec := List.splitBy_eq_iff.mp (rfl : l.splitBy r = l.splitBy r)
  rw [List.splitBy_eq_iff, List.isChain_append]
  refine ⟨by rw [List.flatten_append, ← hspec.1, List.flatten_singleton], by simp [hspec.2.1],
    fun g hg ↦ (List.mem_append.mp hg).elim (hspec.2.2.1 g)
      (fun h ↦ List.mem_singleton.mp h ▸ List.IsChain.singleton x),
    hspec.2.2.2, List.IsChain.singleton [x], fun g hg y hy ↦ ?_⟩
  rw [Option.mem_def, List.getLast?_eq_some_getLast hms, Option.some.injEq] at hg
  rw [Option.mem_def, List.head?_cons, Option.some.injEq] at hy; subst hg hy
  exact ⟨fun h0 ↦ hspec.2.1 (h0 ▸ List.getLast_mem hms), List.cons_ne_nil x [],
    by rw [getLast_getLast_splitBy r hl, List.head_cons]; exact hf⟩
private lemma splitBy_append_singleton_of_true {α : Type*} (r : α → α → Bool) {l : List α}
    (hl : l ≠ []) {x : α} (ht : r (l.getLast hl) x = true) :
    (l ++ [x]).splitBy r =
      (l.splitBy r).dropLast ++ [(l.splitBy r).getLast (splitBy_ne_nil_of_ne_nil r hl) ++ [x]] := by
  have hms := splitBy_ne_nil_of_ne_nil r hl
  have hspec := List.splitBy_eq_iff.mp (rfl : l.splitBy r = l.splitBy r)
  have hgne : (l.splitBy r).getLast hms ≠ [] := fun h0 ↦ hspec.2.1 (h0 ▸ List.getLast_mem hms)
  have hf : ((l.splitBy r).dropLast ++ [(l.splitBy r).getLast hms]).flatten = l := by
    rw [List.dropLast_append_getLast hms]; exact hspec.1.symm
  have hch := hspec.2.2.2; rw [← List.dropLast_append_getLast hms] at hch
  rw [List.splitBy_eq_iff]; refine ⟨?_, ?_, ?_,
    isChain_append_singleton_of_head (fun u v ↦ r u v = false) hgne hch⟩
  · rw [List.flatten_append, List.flatten_singleton, ← List.append_assoc]
    simpa [List.flatten_append] using congrArg (· ++ [x]) hf.symm
  · intro hg; exact (List.mem_append.mp hg).elim (fun h ↦ hspec.2.1 (List.dropLast_subset _ h))
      fun h ↦ List.append_ne_nil_of_left_ne_nil hgne [x] (List.mem_singleton.mp h).symm
  · intro g hg; rcases List.mem_append.mp hg with hg | hg
    · exact hspec.2.2.1 g (List.dropLast_subset _ hg)
    · rw [List.mem_singleton.mp hg, List.isChain_append]
      refine ⟨hspec.2.2.1 _ (List.getLast_mem hms), List.IsChain.singleton x, fun a ha b hb ↦ ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast hgne, Option.some.injEq] at ha
      rw [Option.mem_def, List.head?_cons, Option.some.injEq] at hb
      subst ha hb; rwa [getLast_getLast_splitBy r hl]
/-- Decomposition of `P.blocks` into maximal segments of consecutive blocks satisfying `BlockLt`. -/
def partitionRunBlocks {s : Finset ℕ} (P : OrderedSetPartition s) : List (List (Finset ℕ)) :=
  P.blocks.splitBy fun C D ↦ decide (BlockLt C D)
theorem partitionRunBlocks_def {s : Finset ℕ} (P : OrderedSetPartition s) :
    partitionRunBlocks P = P.blocks.splitBy fun C D ↦ decide (BlockLt C D) := by rfl
@[simp, grind =] theorem partitionRunBlocks_of_blocks_eq_nil {s : Finset ℕ}
    {P : OrderedSetPartition s} (h : P.blocks = []) : partitionRunBlocks P = [] := by
  simp [partitionRunBlocks_def, h]
@[simp, grind =] theorem flatten_partitionRunBlocks {s : Finset ℕ} (P : OrderedSetPartition s) :
    (partitionRunBlocks P).flatten = P.blocks := List.flatten_splitBy _ P.blocks
/-- No segment of `partitionRunBlocks P` is the empty list. -/
theorem nil_notMem_partitionRunBlocks {s : Finset ℕ} (P : OrderedSetPartition s) :
    [] ∉ partitionRunBlocks P := List.nil_notMem_splitBy _ P.blocks
/-- Every segment of `partitionRunBlocks P` is strictly increasing under `BlockLt`. -/
theorem isChain_blockLt_of_mem_partitionRunBlocks {s : Finset ℕ} {P : OrderedSetPartition s}
    {seg : List (Finset ℕ)} (hseg : seg ∈ partitionRunBlocks P) : seg.IsChain BlockLt :=
  (List.IsChain.iff fun _ _ ↦ decide_eq_true_iff).mp
    ((List.splitBy_eq_iff.mp (partitionRunBlocks_def P).symm).2.2.1 seg hseg)
private lemma sort_ne_nil {L : Finset ℕ} (hL : L.Nonempty) : L.sort (· ≤ ·) ≠ [] := by
  rw [← List.length_pos_iff, Finset.length_sort]; exact Finset.card_pos.mpr hL
private lemma head_sort_eq_min' {L : Finset ℕ} (hL : L.Nonempty)
    (hne : L.sort (· ≤ ·) ≠ [] := sort_ne_nil hL) : (L.sort (· ≤ ·)).head hne = L.min' hL := by
  refine le_antisymm ?_ (Finset.min'_le L _ ((Finset.mem_sort (· ≤ ·)).mp (List.head_mem hne)))
  have hmem : L.min' hL ∈ L.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr (Finset.min'_mem L hL)
  have hpw := Finset.pairwise_sort L (· ≤ ·)
  revert hne; generalize L.sort (· ≤ ·) = ls at hmem hpw; intro hne
  rcases ls with _ | ⟨a, rest⟩; · exact absurd rfl hne
  rw [List.pairwise_cons] at hpw; exact (List.mem_cons.mp hmem).elim Eq.ge (hpw.1 _)
private lemma getLast_sort_eq_max'_local {L : Finset ℕ} (hL : L.Nonempty)
    (hne : L.sort (· ≤ ·) ≠ [] := sort_ne_nil hL) : (L.sort (· ≤ ·)).getLast hne = L.max' hL := by
  refine le_antisymm (Finset.le_max' L _ ((Finset.mem_sort (· ≤ ·)).mp (List.getLast_mem hne))) ?_
  have hmem : L.max' hL ∈ L.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr (Finset.max'_mem L hL)
  have hsplit := List.dropLast_append_getLast hne; have hpw := Finset.pairwise_sort L (· ≤ ·)
  rw [← hsplit, List.pairwise_append] at hpw
  rw [← hsplit, List.mem_append, List.mem_singleton] at hmem
  exact hmem.elim (fun hdl ↦ hpw.2.2 _ hdl _ (List.mem_singleton_self _)) Eq.le
private lemma sort_pairwise_lt (C : Finset ℕ) : (C.sort (· ≤ ·)).Pairwise (· < ·) :=
  (List.pairwise_and_iff.mpr ⟨C.pairwise_sort (· ≤ ·), C.sort_nodup (· ≤ ·)⟩).imp
    fun h ↦ lt_of_le_of_ne h.1 h.2
private lemma flatMap_sort_ne_nil_of_nonempty {seg : List (Finset ℕ)} (hseg : seg ≠ [])
    (hne : ∀ C ∈ seg, C.Nonempty) : (seg.flatMap fun C ↦ C.sort (· ≤ ·)) ≠ [] := by
  rcases seg with _ | ⟨C, _⟩; · exact absurd rfl hseg
  exact List.append_ne_nil_of_left_ne_nil (sort_ne_nil (hne C List.mem_cons_self)) _
/-- The head of the flattened sorted blocks of a nonempty segment is the minimum of its first
block. -/
theorem head_flatMap_sort {seg : List (Finset ℕ)} (hseg : seg ≠ [])
    (hne : ∀ C ∈ seg, C.Nonempty) (hf : (seg.flatMap fun C ↦ C.sort (· ≤ ·)) ≠ []) :
    (seg.flatMap fun C ↦ C.sort (· ≤ ·)).head hf =
      (seg.head hseg).min' (hne _ (List.head_mem hseg)) := by
  rcases seg with _ | ⟨C, _⟩; · exact absurd rfl hseg
  have hC := sort_ne_nil (hne C List.mem_cons_self)
  simpa [List.head_append_of_ne_nil hC] using head_sort_eq_min' (hne C List.mem_cons_self) hC
/-- The last element of the flattened sorted blocks of a nonempty segment is the maximum of its
last block. -/
theorem getLast_flatMap_sort {seg : List (Finset ℕ)} (hseg : seg ≠ [])
    (hne : ∀ C ∈ seg, C.Nonempty) (hf : (seg.flatMap fun C ↦ C.sort (· ≤ ·)) ≠ []) :
    (seg.flatMap fun C ↦ C.sort (· ≤ ·)).getLast hf =
      (seg.getLast hseg).max' (hne _ (List.getLast_mem hseg)) := by
  have hL := hne _ (List.getLast_mem hseg); have hLs := sort_ne_nil hL
  have hfeq : seg.flatMap (fun C ↦ C.sort (· ≤ ·)) =
      (seg.dropLast.flatMap fun C ↦ C.sort (· ≤ ·)) ++ (seg.getLast hseg).sort (· ≤ ·) := by
    conv_lhs => rw [← List.dropLast_append_getLast hseg]; simp [List.flatMap_append]
  have hget : ((seg.dropLast.flatMap fun C ↦ C.sort (· ≤ ·)) ++
      (seg.getLast hseg).sort (· ≤ ·)).getLast (hfeq ▸ hf) =
      ((seg.getLast hseg).sort (· ≤ ·)).getLast hLs := List.getLast_append_of_ne_nil _ hLs
  simpa [hfeq, getLast_sort_eq_max'_local hL hLs] using hget
private lemma flatMap_sort_isChain_lt {seg : List (Finset ℕ)}
    (hne : ∀ C ∈ seg, C.Nonempty) (hc : seg.IsChain BlockLt) :
    (seg.flatMap fun C ↦ C.sort (· ≤ ·)).IsChain (· < ·) := by
  induction seg with
  | nil => simp
  | cons C rest ih =>
    rcases rest with _ | ⟨D, rest'⟩; · simpa using (sort_pairwise_lt C).isChain
    rw [List.isChain_cons_cons] at hc; rw [List.flatMap_cons, List.isChain_append]
    have hC := hne C List.mem_cons_self; have hCs := sort_ne_nil hC
    have hne' : ∀ E ∈ D :: rest', E.Nonempty := fun E hE ↦ hne E (List.mem_cons_of_mem C hE)
    have hfr := flatMap_sort_ne_nil_of_nonempty (List.cons_ne_nil D rest') hne'
    refine ⟨(sort_pairwise_lt C).isChain, ih hne' hc.2, fun x hx y hy ↦ ?_⟩
    rw [Option.mem_def, List.getLast?_eq_some_getLast hCs, Option.some.injEq] at hx
    rw [Option.mem_def, List.head?_eq_some_head hfr, Option.some.injEq] at hy; subst hx hy
    rw [getLast_sort_eq_max'_local hC hCs, head_flatMap_sort (List.cons_ne_nil D rest') hne' hfr]
    exact (blockLt_iff_max'_lt_min' hC (hne D (by simp))).mp hc.1
private lemma isChain_map_flatMap_sort {segs : List (List (Finset ℕ))}
    (hseg_ne : ∀ seg ∈ segs, ∀ C ∈ seg, C.Nonempty)
    (hch : segs.IsChain fun g₁ g₂ ↦
      ∃ h₁ h₂, decide (BlockLt (g₁.getLast h₁) (g₂.head h₂)) = false) :
    (segs.map fun seg ↦ seg.flatMap fun C ↦ C.sort (· ≤ ·)).IsChain fun r₁ r₂ ↦
      ∃ h₁ h₂, decide (r₁.getLast h₁ < r₂.head h₂) = false := by
  induction segs with
  | nil => simp
  | cons g₁ rest ih =>
    rcases rest with _ | ⟨g₂, rest'⟩; · simp
    rw [List.isChain_cons_cons] at hch; simp only [List.map_cons, List.isChain_cons_cons]
    obtain ⟨h₁, h₂, hbf⟩ := hch.1
    have hg₁ := hseg_ne g₁ List.mem_cons_self; have hg₂ := hseg_ne g₂ (by simp)
    have hf₁ := flatMap_sort_ne_nil_of_nonempty h₁ hg₁
    have hf₂ := flatMap_sort_ne_nil_of_nonempty h₂ hg₂
    refine ⟨⟨hf₁, hf₂, ?_⟩, ih (fun s hs ↦ hseg_ne s (List.mem_cons_of_mem g₁ hs)) hch.2⟩
    rw [getLast_flatMap_sort h₁ hg₁ hf₁, head_flatMap_sort h₂ hg₂ hf₂, decide_eq_false_iff_not]
    rwa [decide_eq_false_iff_not, blockLt_iff_max'_lt_min' (hg₁ _ (List.getLast_mem h₁))
      (hg₂ _ (List.head_mem h₂))] at hbf
/-- Splitting `P.sortedUnderlying` into maximal strictly increasing runs agrees segment-by-segment
with flattening the sorted blocks of `partitionRunBlocks P`. -/
theorem sortedUnderlying_splitBy_lt_eq_map_partitionRunBlocks {s : Finset ℕ}
    (P : OrderedSetPartition s) :
    P.sortedUnderlying.splitBy (fun a b ↦ decide (a < b)) =
      (partitionRunBlocks P).map fun seg ↦ seg.flatMap fun C ↦ C.sort (· ≤ ·) := by
  have hspec := List.splitBy_eq_iff.mp (partitionRunBlocks_def P).symm
  have hseg_ne : ∀ seg ∈ partitionRunBlocks P, ∀ C ∈ seg, C.Nonempty := fun seg hseg C hC ↦
    P.nonempty_mem C (hspec.1 ▸ List.mem_flatten.mpr ⟨seg, hseg, hC⟩)
  rw [List.splitBy_eq_iff]; refine ⟨?_, ?_, ?_, isChain_map_flatMap_sort hseg_ne hspec.2.2.2⟩
  · rw [OrderedSetPartition.sortedUnderlying_def]; conv_lhs => rw [hspec.1]
    induction partitionRunBlocks P <;> simp [List.flatMap_append, *]
  · intro hr; rcases List.mem_map.mp hr with ⟨seg, hseg, hEq⟩
    exact flatMap_sort_ne_nil_of_nonempty (fun h0 ↦ hspec.2.1 (h0 ▸ hseg)) (hseg_ne seg hseg) hEq
  · intro r hr; rcases List.mem_map.mp hr with ⟨seg, hseg, rfl⟩
    exact (List.IsChain.iff fun _ _ ↦ decide_eq_true_iff).mpr
      (flatMap_sort_isChain_lt (hseg_ne seg hseg) (isChain_blockLt_of_mem_partitionRunBlocks hseg))
/-- Splitting a `ℕ+` word mapped to `ℕ` into strictly increasing runs commutes with `List.map`. -/
theorem splitBy_lt_map_pnat_val (w : List ℕ+) :
    (w.map PNat.val).splitBy (fun a b ↦ decide (a < b)) =
      (w.splitBy fun a b ↦ decide (a < b)).map (List.map PNat.val) := by
  have hspec := List.splitBy_eq_iff.mp (rfl : w.splitBy (fun a b ↦ decide (a < b)) = _)
  generalize w.splitBy (fun a b ↦ decide (a < b)) = ms at hspec ⊢
  rw [List.splitBy_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hspec.1]; clear hspec; induction ms <;> simp [*]
  · intro hr; rcases List.mem_map.mp hr with ⟨g, hg, hEq⟩
    exact hspec.2.1 ((List.map_eq_nil_iff.mp hEq) ▸ hg)
  · intro r hr; rcases List.mem_map.mp hr with ⟨g, hg, rfl⟩
    exact List.isChain_map_of_isChain PNat.val (fun _ _ h ↦ h) (hspec.2.2.1 g hg)
  · have hch := hspec.2.2.2; clear hspec; induction ms with
    | nil => simp
    | cons g₁ rest ih =>
      rcases rest with _ | ⟨g₂, _⟩; · simp
      rw [List.isChain_cons_cons] at hch; simp only [List.map_cons, List.isChain_cons_cons]
      obtain ⟨h₁, h₂, hbf⟩ := hch.1
      exact ⟨⟨by simp [h₁], by simp [h₂],
        by rwa [List.getLast_map (by simp [h₁]), List.head_map (by simp [h₂])]⟩, ih hch.2⟩
/-- The length of the flattened sorted blocks of a segment equals the sum of its block sizes. -/
theorem length_flatMap_sort (seg : List (Finset ℕ)) :
    (seg.flatMap fun C ↦ C.sort (· ≤ ·)).length = (seg.map Finset.card).sum := by
  induction seg <;> simp [*]
/-- Summing block cardinalities within each segment of `partitionRunBlocks P` yields
`maxIncreasingRunLengths (orderedSetPartitionUnderlyingPerm P)`. -/
theorem map_sum_card_partitionRunBlocks_eq_maxIncreasingRunLengths {n : ℕ}
    (P : OrderedSetPartition (Finset.Icc 1 n)) :
    (partitionRunBlocks P).map (fun seg ↦ (seg.map Finset.card).sum) =
      maxIncreasingRunLengths (orderedSetPartitionUnderlyingPerm P) := by
  rw [maxIncreasingRunLengths_eq_splitBy_lt]
  have h1 :=
    congrArg (List.map List.length) (sortedUnderlying_splitBy_lt_eq_map_partitionRunBlocks P)
  rw [sortedUnderlying_eq_map_permWord, splitBy_lt_map_pnat_val, List.map_map, List.map_map,
    show (List.length ∘ List.map PNat.val) = (List.length : List ℕ+ → ℕ) from funext (by simp),
    show (List.length ∘ fun seg : List (Finset ℕ) ↦ seg.flatMap fun C ↦ C.sort (· ≤ ·)) =
      fun seg ↦ (seg.map Finset.card).sum from funext length_flatMap_sort] at h1
  exact h1.symm
end RunDecomposition

/-! ### Freeze-Skip Pair Indices, Good Run Sizes, and `(A, B)`-Good Partitions -/
section GoodPartitions

/-- Indices of blocks in an increasing-run size list `K` belonging to a right-to-left freeze-skip
pair `(a, 1)` with `a + 1 ∉ A ∪ B`. -/
noncomputable def inFreezeSkipPair (A B : Set ℕ) (K : List ℕ) : Finset ℕ :=
  if h₂ : K.length < 2 then ∅ else
    have hne : K ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hdl : K.dropLast ≠ [] := by rw [← List.length_pos_iff, List.length_dropLast]; omega
    @ite _ (K.getLast hne = 1 ∧ K.dropLast.getLast hdl + 1 ∉ A ∪ B) (Classical.propDecidable _)
      (inFreezeSkipPair A B K.dropLast.dropLast ∪
        {K.dropLast.dropLast.length, K.dropLast.dropLast.length + 1})
      (inFreezeSkipPair A B K.dropLast)
termination_by K.length
decreasing_by all_goals simp only [List.length_dropLast]; omega
/-- A run of length strictly less than `2` has no freeze-skip pair indices. -/
theorem inFreezeSkipPair_of_length_lt_two (A B : Set ℕ) {K : List ℕ} (h : K.length < 2) :
    inFreezeSkipPair A B K = ∅ := by rw [inFreezeSkipPair]; simp [h]
@[simp, grind =] theorem inFreezeSkipPair_nil (A B : Set ℕ) : inFreezeSkipPair A B [] = ∅ :=
  inFreezeSkipPair_of_length_lt_two A B (by simp)
@[simp, grind =] theorem inFreezeSkipPair_singleton (A B : Set ℕ) (k : ℕ) :
    inFreezeSkipPair A B [k] = ∅ := inFreezeSkipPair_of_length_lt_two A B (by simp)
/-- Every index in `inFreezeSkipPair A B K` is strictly less than `K.length`. -/
theorem lt_length_of_mem_inFreezeSkipPair {A B : Set ℕ} {K : List ℕ} {i : ℕ}
    (hi : i ∈ inFreezeSkipPair A B K) : i < K.length := by
  induction hlen : K.length using Nat.strong_induction_on generalizing K with
  | _ m ih =>
    by_cases h₂ : K.length < 2
    · exact absurd (inFreezeSkipPair_of_length_lt_two A B h₂ ▸ hi) (Finset.notMem_empty i)
    · rw [inFreezeSkipPair, dite_eq_right h₂] at hi; dsimp only at hi; split_ifs at hi
      · rcases Finset.mem_union.mp hi with hi₀ | hipair
        · have hlt := ih K.dropLast.dropLast.length
            (by rw [List.length_dropLast, List.length_dropLast]; omega) hi₀ rfl
          rw [List.length_dropLast, List.length_dropLast] at hlt; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, List.length_dropLast] at hipair; omega
      · have hlt := ih K.dropLast.length (by rw [List.length_dropLast]; omega) hi rfl
        rw [List.length_dropLast] at hlt; omega
/-- Appending `[a, 1]` with `a + 1 ∉ A ∪ B` adds its two indices to `inFreezeSkipPair`. -/
theorem inFreezeSkipPair_append_freeze (A B : Set ℕ) (K₀ : List ℕ) {a : ℕ} (hnmem : a + 1 ∉ A ∪ B) :
    inFreezeSkipPair A B (K₀ ++ [a, 1]) =
      inFreezeSkipPair A B K₀ ∪ {K₀.length, K₀.length + 1} := by
  have hdl₁ : (K₀ ++ [a, 1]).dropLast = K₀ ++ [a] := by
    rw [show K₀ ++ [a, 1] = (K₀ ++ [a]) ++ [1] by simp, List.dropLast_concat]
  rw [inFreezeSkipPair, dite_eq_right (by simp : ¬ (K₀ ++ [a, 1]).length < 2)]; dsimp only
  rw [ite_eq_left ⟨by simp, by simpa [hdl₁] using hnmem⟩, hdl₁, List.dropLast_concat]
/-- Appending a single entry `b ≠ 1` leaves `inFreezeSkipPair` unchanged. -/
theorem inFreezeSkipPair_append_of_ne_one (A B : Set ℕ) (K₁ : List ℕ) {b : ℕ} (hb : b ≠ 1) :
    inFreezeSkipPair A B (K₁ ++ [b]) = inFreezeSkipPair A B K₁ := by
  rcases K₁ with _ | ⟨x, rest⟩; · simp
  rw [inFreezeSkipPair, dite_eq_right (by simp : ¬ ((x :: rest) ++ [b]).length < 2)]; dsimp only
  rw [ite_eq_right (fun ⟨hlast, _⟩ ↦ hb (by simpa using hlast)), List.dropLast_concat]
/-- Appending `1` after `a` when `a + 1 ∈ A ∪ B` does not freeze the pair `(a, 1)`. -/
theorem inFreezeSkipPair_append_one_of_mem (A B : Set ℕ) (K₀ : List ℕ) {a : ℕ}
    (hmem : a + 1 ∈ A ∪ B) :
    inFreezeSkipPair A B (K₀ ++ [a, 1]) = inFreezeSkipPair A B (K₀ ++ [a]) := by
  have hdl₁ : (K₀ ++ [a, 1]).dropLast = K₀ ++ [a] := by
    rw [show K₀ ++ [a, 1] = (K₀ ++ [a]) ++ [1] by simp, List.dropLast_concat]
  rw [inFreezeSkipPair, dite_eq_right (by simp : ¬ (K₀ ++ [a, 1]).length < 2)]; dsimp only
  rw [ite_eq_right (fun ⟨_, hn⟩ ↦ hn (by simpa [hdl₁] using hmem)), hdl₁]
/-- Structural `(A, B)`-goodness on the block-size list `K` of a single increasing run. -/
def IsGoodRunSizes (A B : Set ℕ) (K : List ℕ) : Prop :=
  (∀ k ∈ K, k = 1 ∨ isTop A B k ∨ isBottom A B k) ∧
    (∀ (i : ℕ) (hi : i < K.length), isTop A B K[i] → ¬ isBottom A B K[i] →
      i ∈ inFreezeSkipPair A B K) ∧
    (∀ (i : ℕ) (hi : i + 1 < K.length), isBottom A B K[i] → ¬ isTop A B K[i] → K[i + 1] = 1 →
      i + 1 ∈ inFreezeSkipPair A B K)
theorem isGoodRunSizes_def (A B : Set ℕ) (K : List ℕ) :
    IsGoodRunSizes A B K =
      ((∀ k ∈ K, k = 1 ∨ isTop A B k ∨ isBottom A B k) ∧
        (∀ (i : ℕ) (hi : i < K.length), isTop A B K[i] → ¬ isBottom A B K[i] →
          i ∈ inFreezeSkipPair A B K) ∧
        (∀ (i : ℕ) (hi : i + 1 < K.length), isBottom A B K[i] → ¬ isTop A B K[i] →
          K[i + 1] = 1 → i + 1 ∈ inFreezeSkipPair A B K)) := by rfl
theorem isGoodRunSizes_iff {A B : Set ℕ} {K : List ℕ} :
    IsGoodRunSizes A B K ↔
      (∀ k ∈ K, k = 1 ∨ isTop A B k ∨ isBottom A B k) ∧
        (∀ (i : ℕ) (hi : i < K.length), isTop A B K[i] → ¬ isBottom A B K[i] →
          i ∈ inFreezeSkipPair A B K) ∧
        (∀ (i : ℕ) (hi : i + 1 < K.length), isBottom A B K[i] → ¬ isTop A B K[i] →
          K[i + 1] = 1 → i + 1 ∈ inFreezeSkipPair A B K) := by rfl
@[simp] theorem isGoodRunSizes_nil (A B : Set ℕ) : IsGoodRunSizes A B [] := by
  simp [isGoodRunSizes_iff]
/-- A singleton run `[1]` satisfies `IsGoodRunSizes A B` whenever `1 ∈ A`. -/
theorem isGoodRunSizes_singleton_one {A B : Set ℕ} (h1 : 1 ∈ A) : IsGoodRunSizes A B [1] := by
  rw [isGoodRunSizes_iff]; refine ⟨by simp, fun i hi _ hnbot ↦ ?_, fun i hi ↦ by simp at hi⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
  exact absurd (isBottom_one h1) hnbot
/-- Appending a frozen `[a, 1]` pair (`a + 1 ∉ A ∪ B`) preserves `IsGoodRunSizes A B` iff the
prefix is good and `a ∈ A ∪ B`. -/
theorem isGoodRunSizes_append_freeze_iff {A B : Set ℕ} (h1 : 1 ∈ A) (K₀ : List ℕ) {a : ℕ}
    (hnmem : a + 1 ∉ A ∪ B) :
    IsGoodRunSizes A B (K₀ ++ [a, 1]) ↔ IsGoodRunSizes A B K₀ ∧ a ∈ A ∪ B := by
  have hfr := inFreezeSkipPair_append_freeze A B K₀ hnmem
  have ha_iff : (a = 1 ∨ isTop A B a ∨ isBottom A B a) ↔ a ∈ A ∪ B :=
    ⟨fun h ↦ h.elim (· ▸ Or.inl h1) fun h' ↦ h'.elim
        (fun ht ↦ (isTop_iff_union.mp ht).1) (fun hb ↦ (isBottom_iff_union.mp hb).1),
      fun ha ↦ Or.inr (Or.inl (isTop_iff_union.mpr ⟨ha, hnmem⟩))⟩
  rw [isGoodRunSizes_iff, isGoodRunSizes_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨h1K, h2K, h3K⟩
    refine ⟨⟨fun k hk ↦ h1K k (by simp [hk]), fun i hi ht hnb ↦ ?_, fun i hi hb hnt hEq1 ↦ ?_⟩,
      ha_iff.mp (h1K a (by simp))⟩
    · have hmem := h2K i (by simp; omega) (by simpa [List.getElem_append_left hi] using ht)
        (by simpa [List.getElem_append_left hi] using hnb)
      rw [hfr, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_right (by omega)
    · have hi₀ : i < K₀.length := by omega
      have hmem := h3K i (by simp; omega) (by simpa [List.getElem_append_left hi₀] using hb)
        (by simpa [List.getElem_append_left hi₀] using hnt)
        (by simpa [List.getElem_append_left hi] using hEq1)
      rw [hfr, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_right (by omega)
  · rintro ⟨⟨h1K₀, h2K₀, h3K₀⟩, ha⟩; refine ⟨?_, ?_, ?_⟩
    · intro k hk; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with hk | rfl | rfl; exacts [h1K₀ k hk, ha_iff.mpr ha, Or.inl rfl]
    · intro i hi ht hnb; rw [hfr, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      by_cases hlt : i < K₀.length
      · exact Or.inl (h2K₀ i hlt (by simpa [List.getElem_append_left hlt] using ht)
          (by simpa [List.getElem_append_left hlt] using hnb))
      · simp only [List.length_append, List.length_cons, List.length_nil] at hi; omega
    · intro i hi hb hnt hEq1; rw [hfr, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      by_cases hlt : i + 1 < K₀.length
      · have hi₀ : i < K₀.length := by omega
        exact Or.inl (h3K₀ i hlt (by simpa [List.getElem_append_left hi₀] using hb)
          (by simpa [List.getElem_append_left hi₀] using hnt)
          (by simpa [List.getElem_append_left hlt] using hEq1))
      · simp only [List.length_append, List.length_cons, List.length_nil] at hi; omega
/-- Appending a frozen block size `c ≥ 2` (`c - 1 ∉ A ∪ B`) preserves `IsGoodRunSizes A B` iff
the prefix is good and `c ∈ A ∪ B`. -/
theorem isGoodRunSizes_append_large_iff (A B : Set ℕ) (K₀ : List ℕ) {c : ℕ}
    (hc : 2 ≤ c) (hnmem : c - 1 ∉ A ∪ B) :
    IsGoodRunSizes A B (K₀ ++ [c]) ↔ IsGoodRunSizes A B K₀ ∧ c ∈ A ∪ B := by
  have hc1 : c ≠ 1 := by omega
  have hfr := inFreezeSkipPair_append_of_ne_one A B K₀ hc1
  have hc_iff : (c = 1 ∨ isTop A B c ∨ isBottom A B c) ↔ c ∈ A ∪ B :=
    ⟨fun h ↦ h.elim (fun hEq ↦ absurd hEq hc1) fun h' ↦ h'.elim
        (fun ht ↦ (isTop_iff_union.mp ht).1) (fun hb ↦ (isBottom_iff_union.mp hb).1),
      fun hcAB ↦ Or.inr (Or.inr (isBottom_iff_union.mpr ⟨hcAB, by omega, Or.inr hnmem⟩))⟩
  rw [isGoodRunSizes_iff, isGoodRunSizes_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨h1K, h2K, h3K⟩
    refine ⟨⟨fun k hk ↦ h1K k (by simp [hk]), fun i hi ht hnb ↦ ?_, fun i hi hb hnt hEq1 ↦ ?_⟩,
      hc_iff.mp (h1K c (by simp))⟩
    · exact hfr ▸ h2K i (by simp; omega) (by simpa [List.getElem_append_left hi] using ht)
        (by simpa [List.getElem_append_left hi] using hnb)
    · have hi₀ : i < K₀.length := by omega
      exact hfr ▸ h3K i (by simp; omega) (by simpa [List.getElem_append_left hi₀] using hb)
        (by simpa [List.getElem_append_left hi₀] using hnt)
        (by simpa [List.getElem_append_left hi] using hEq1)
  · rintro ⟨⟨h1K₀, h2K₀, h3K₀⟩, hcAB⟩
    have hcbot : isBottom A B c := isBottom_iff_union.mpr ⟨hcAB, by omega, Or.inr hnmem⟩
    refine ⟨fun k hk ↦ (List.mem_append.mp hk).elim (h1K₀ k)
      (fun h ↦ List.mem_singleton.mp h ▸ Or.inr (Or.inr hcbot)), ?_, ?_⟩
    · intro i hi ht hnb; rw [hfr]
      by_cases hlt : i < K₀.length
      · exact h2K₀ i hlt (by simpa [List.getElem_append_left hlt] using ht)
          (by simpa [List.getElem_append_left hlt] using hnb)
      · have hEq : i = K₀.length := by simp at hi; omega
        subst hEq; simp only [List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_cons_zero] at hnb; exact absurd hcbot hnb
    · intro i hi hb hnt hEq1; rw [hfr]
      by_cases hlt : i + 1 < K₀.length
      · have hi₀ : i < K₀.length := by omega
        exact h3K₀ i hlt (by simpa [List.getElem_append_left hi₀] using hb)
          (by simpa [List.getElem_append_left hi₀] using hnt)
          (by simpa [List.getElem_append_left hlt] using hEq1)
      · have hEq : i + 1 = K₀.length := by simp at hi; omega
        simp only [hEq, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_cons_zero] at hEq1; exact absurd hEq1 hc1
/-- A run size list ending in a mergeable `[a, 1]` pair (`a + 1 ∈ A ∪ B`) is never good. -/
theorem not_isGoodRunSizes_append_merge {A B : Set ℕ} (h1 : 1 ∈ A) (K₀ : List ℕ) {a : ℕ}
    (hmem : a + 1 ∈ A ∪ B) : ¬ IsGoodRunSizes A B (K₀ ++ [a, 1]) := by
  rw [isGoodRunSizes_iff]; rintro ⟨h1K, _, h3K⟩
  have hntop : ¬ isTop A B a := fun ht ↦ (isTop_iff_union.mp ht).2 hmem
  have hbot : isBottom A B a := (h1K a (by simp)).elim (· ▸ isBottom_one h1)
    fun h ↦ h.elim (fun ht ↦ absurd ht hntop) id
  have hi : K₀.length + 1 < (K₀ ++ [a, 1]).length := by simp
  have hget₀ : (K₀ ++ [a, 1])[K₀.length]'(by simp) = a := by simp
  have hget₁ : (K₀ ++ [a, 1])[K₀.length + 1]'hi = 1 := by
    rw [List.getElem_append_right (by omega)]; simp
  have hfr := h3K K₀.length hi (by rw [hget₀]; exact hbot) (by rw [hget₀]; exact hntop) hget₁
  have hlt :=
    lt_length_of_mem_inFreezeSkipPair (inFreezeSkipPair_append_one_of_mem A B K₀ hmem ▸ hfr)
  simp at hlt
/-- A run size list ending in a splittable `c ≥ 2` (`c - 1 ∈ A ∪ B`) is never good. -/
theorem not_isGoodRunSizes_append_split (A B : Set ℕ) (K₀ : List ℕ) {c : ℕ}
    (hc : 2 ≤ c) (hmem : c - 1 ∈ A ∪ B) : ¬ IsGoodRunSizes A B (K₀ ++ [c]) := by
  rw [isGoodRunSizes_iff]; rintro ⟨h1K, h2K, _⟩; have hc1 : c ≠ 1 := by omega
  have hnbot : ¬ isBottom A B c := fun hb ↦ (isBottom_iff_union.mp hb).2.2.elim hc1 (· hmem)
  have htop : isTop A B c := (h1K c (by simp)).elim (fun h ↦ absurd h hc1)
    fun h ↦ h.elim id (fun hb ↦ absurd hb hnbot)
  have hi : K₀.length < (K₀ ++ [c]).length := by simp
  have hget : (K₀ ++ [c])[K₀.length]'hi = c := by simp
  have hfr := h2K K₀.length hi (by rw [hget]; exact htop) (by rw [hget]; exact hnbot)
  exact (lt_irrefl K₀.length)
    (lt_length_of_mem_inFreezeSkipPair (inFreezeSkipPair_append_of_ne_one A B K₀ hc1 ▸ hfr))
/-- An ordered set partition `P` is `(A, B)`-*good* when every maximal increasing-run segment of
`P` satisfies `IsGoodRunSizes A B`. -/
def IsABGood (A B : Set ℕ) {s : Finset ℕ} (P : OrderedSetPartition s) : Prop :=
  ∀ seg ∈ partitionRunBlocks P, IsGoodRunSizes A B (seg.map Finset.card)
theorem isABGood_def (A B : Set ℕ) {s : Finset ℕ} (P : OrderedSetPartition s) :
    IsABGood A B P =
      ∀ seg ∈ partitionRunBlocks P, IsGoodRunSizes A B (seg.map Finset.card) := by rfl
theorem isABGood_iff {A B : Set ℕ} {s : Finset ℕ} {P : OrderedSetPartition s} :
    IsABGood A B P ↔
      ∀ seg ∈ partitionRunBlocks P, IsGoodRunSizes A B (seg.map Finset.card) := by rfl
@[simp] theorem isABGood_of_blocks_eq_nil (A B : Set ℕ) {s : Finset ℕ} {P : OrderedSetPartition s}
    (h : P.blocks = []) : IsABGood A B P := by simp [isABGood_iff, h]
/-- Every block of an `(A, B)`-good partition has cardinality `1`, a top size, or a bottom
size. -/
theorem isABGood_blocks_card {A B : Set ℕ} {s : Finset ℕ} {P : OrderedSetPartition s}
    (hP : IsABGood A B P) {C : Finset ℕ} (hC : C ∈ P.blocks) :
    C.card = 1 ∨ isTop A B C.card ∨ isBottom A B C.card := by
  rw [← flatten_partitionRunBlocks P, List.mem_flatten] at hC; rcases hC with ⟨seg, hseg, hCseg⟩
  exact (isGoodRunSizes_iff.mp (hP seg hseg)).1 C.card (List.mem_map_of_mem hCseg)
/-- When `1 ∈ A`, every `(A, B)`-good partition of `s` lies in `validPartitions s A B`. -/
theorem isABGood_mem_validPartitions {A B : Set ℕ} (h1 : 1 ∈ A) {s : Finset ℕ}
    {P : OrderedSetPartition s} (hP : IsABGood A B P) : P ∈ validPartitions s A B := by
  rw [mem_validPartitions_iff]; intro C hC
  exact (isABGood_blocks_card hP hC).elim (· ▸ Or.inl h1)
    fun h ↦ h.elim (fun ht ↦ (isTop_iff_union.mp ht).1) (fun hb ↦ (isBottom_iff_union.mp hb).1)
/-- The finite set of `(A, B)`-good ordered set partitions of `s`. -/
noncomputable def abGoodPartitions (s : Finset ℕ) (A B : Set ℕ) :
    Finset (OrderedSetPartition s) := by classical exact Finset.univ.filter (IsABGood A B)
theorem abGoodPartitions_def (s : Finset ℕ) (A B : Set ℕ) : abGoodPartitions s A B =
    by classical exact Finset.univ.filter (IsABGood A B) := by rfl
@[simp, grind =] theorem mem_abGoodPartitions_iff {s : Finset ℕ} {A B : Set ℕ}
    {P : OrderedSetPartition s} : P ∈ abGoodPartitions s A B ↔ IsABGood A B P := by
  rw [abGoodPartitions_def]; classical simp
end GoodPartitions

/-! ### Fixed-Point Equivalence, Lemma 3.3, and Partition Interpretation -/
section FixedPointEquivalence

private lemma splitBy_singleton_eq {α : Type*} (r : α → α → Bool) (x : α) :
    [x].splitBy r = [[x]] := rfl
private lemma forall_mem_dropLast_append_iff {α : Type*} {ms : List α} (hms : ms ≠ [])
    {p : α → Prop} {x : α} {q : Prop} (hx : p x ↔ p (ms.getLast hms) ∧ q) :
    (∀ g ∈ ms.dropLast ++ [x], p g) ↔ (∀ g ∈ ms, p g) ∧ q := by
  conv_rhs => rw [← List.dropLast_append_getLast hms]
  simp only [List.mem_append, List.mem_singleton]
  exact ⟨fun h ↦ ⟨fun g hg ↦ hg.elim (h g ∘ Or.inl)
        (fun hEq ↦ hEq ▸ (hx.mp (h x (Or.inr rfl))).1), (hx.mp (h x (Or.inr rfl))).2⟩,
    fun ⟨hm, hq⟩ g hg ↦ hg.elim (hm g ∘ Or.inl)
      (fun hEq ↦ hEq ▸ hx.mpr ⟨hm _ (Or.inr rfl), hq⟩)⟩
private def IsGoodBlockList (A B : Set ℕ) (blocks : List (Finset ℕ)) : Prop :=
  ∀ seg ∈ blocks.splitBy (fun C D ↦ decide (BlockLt C D)), IsGoodRunSizes A B (seg.map Finset.card)
private lemma isABGood_iff_isGoodBlockList {A B : Set ℕ} {s : Finset ℕ}
    (P : OrderedSetPartition s) : IsABGood A B P ↔ IsGoodBlockList A B P.blocks := by rfl
private lemma isGoodBlockList_singleton_one {A B : Set ℕ} (h1 : 1 ∈ A) {L : Finset ℕ}
    (hcard : L.card = 1) : IsGoodBlockList A B [L] := fun seg hseg ↦ by
  rw [splitBy_singleton_eq, List.mem_singleton] at hseg
  rw [hseg, List.map_singleton, hcard]; exact isGoodRunSizes_singleton_one h1
private lemma not_isGoodBlockList_append_merge {A B : Set ℕ} (h1 : 1 ∈ A)
    (rest : List (Finset ℕ)) {L₂ L₁ : Finset ℕ} (hcard : L₁.card = 1) (hLt : BlockLt L₂ L₁)
    (hmem : L₂.card + 1 ∈ A ∪ B) : ¬ IsGoodBlockList A B (rest ++ [L₂, L₁]) := fun hgood ↦ by
  let rel : Finset ℕ → Finset ℕ → Bool := fun C D ↦ decide (BlockLt C D)
  have hq : rest ++ [L₂] ≠ [] := by simp
  have hlast : (rest ++ [L₂]).getLast hq = L₂ := by simp
  have hsp := splitBy_append_singleton_of_true rel hq (by rw [hlast]; exact decide_eq_true hLt)
  have hms := splitBy_ne_nil_of_ne_nil rel hq
  let g := ((rest ++ [L₂]).splitBy rel).getLast hms
  have hg_mem : g ∈ (rest ++ [L₂]).splitBy rel := List.getLast_mem hms
  have hg_ne : g ≠ [] := fun h0 ↦ List.nil_notMem_splitBy rel (rest ++ [L₂]) (by rwa [h0] at hg_mem)
  have hg_last : g.getLast hg_ne = L₂ := (getLast_getLast_splitBy rel hq).trans hlast
  have hmem_g : g ++ [L₁] ∈ (rest ++ [L₂, L₁]).splitBy rel := by
    rw [show rest ++ [L₂, L₁] = (rest ++ [L₂]) ++ [L₁] by simp, hsp]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hseg := hgood (g ++ [L₁]) hmem_g
  have hmap : (g ++ [L₁]).map Finset.card = g.dropLast.map Finset.card ++ [L₂.card, 1] := by
    conv_lhs => rw [← List.dropLast_append_getLast hg_ne]
    simp [hg_last, hcard]
  rw [hmap] at hseg; exact not_isGoodRunSizes_append_merge h1 _ hmem hseg
private lemma isGoodBlockList_append_blockSkip_iff {A B : Set ℕ} (h1 : 1 ∈ A)
    {q : List (Finset ℕ)} (hq : q ≠ []) {L₁ : Finset ℕ} (hcard : L₁.card = 1)
    (hnLt : ¬ BlockLt (q.getLast hq) L₁) :
    IsGoodBlockList A B (q ++ [L₁]) ↔ IsGoodBlockList A B q := by
  dsimp only [IsGoodBlockList]
  rw [splitBy_append_singleton_of_false (fun C D ↦ decide (BlockLt C D)) hq (decide_eq_false hnLt)]
  refine ⟨fun h seg hs ↦ h seg (List.mem_append_left _ hs), fun h seg hs ↦ ?_⟩
  exact (List.mem_append.mp hs).elim (h seg) fun hEq ↦ by
    rw [List.mem_singleton.mp hEq, List.map_singleton, hcard]; exact isGoodRunSizes_singleton_one h1
private lemma isGoodBlockList_append_freeze_iff {A B : Set ℕ} (h1 : 1 ∈ A)
    (r : List (Finset ℕ)) {L₂ L₁ : Finset ℕ} (hcard : L₁.card = 1) (hLt : BlockLt L₂ L₁)
    (hnmem : L₂.card + 1 ∉ A ∪ B) :
    IsGoodBlockList A B (r ++ [L₂, L₁]) ↔ IsGoodBlockList A B r ∧ L₂.card ∈ A ∪ B := by
  let rel : Finset ℕ → Finset ℕ → Bool := fun C D ↦ decide (BlockLt C D)
  have hq : r ++ [L₂] ≠ [] := by simp
  have hsp₁ := splitBy_append_singleton_of_true rel hq
    (by rw [show (r ++ [L₂]).getLast hq = L₂ by simp]; exact decide_eq_true hLt)
  have hms₁ := splitBy_ne_nil_of_ne_nil rel hq
  change (∀ seg ∈ (r ++ [L₂, L₁]).splitBy rel, IsGoodRunSizes A B (seg.map Finset.card)) ↔
    (∀ seg ∈ r.splitBy rel, IsGoodRunSizes A B (seg.map Finset.card)) ∧ L₂.card ∈ A ∪ B
  rw [show r ++ [L₂, L₁] = (r ++ [L₂]) ++ [L₁] by simp, hsp₁]
  by_cases hr : r = []
  · subst hr; simpa [splitBy_singleton_eq, hcard] using isGoodRunSizes_append_freeze_iff h1 [] hnmem
  · by_cases hLtR : BlockLt (r.getLast hr) L₂
    · have hsp₀ := splitBy_append_singleton_of_true rel hr (decide_eq_true hLtR)
      have hms₀ := splitBy_ne_nil_of_ne_nil rel hr
      rw [show ((r ++ [L₂]).splitBy rel).dropLast = (r.splitBy rel).dropLast by
            rw [hsp₀, List.dropLast_concat],
          show ((r ++ [L₂]).splitBy rel).getLast hms₁ = (r.splitBy rel).getLast hms₀ ++ [L₂] by
            simp [hsp₀]]
      exact forall_mem_dropLast_append_iff hms₀
        (by simpa [List.append_assoc, hcard] using isGoodRunSizes_append_freeze_iff h1 _ hnmem)
    · have hsp₀ := splitBy_append_singleton_of_false rel hr (decide_eq_false hLtR)
      rw [show ((r ++ [L₂]).splitBy rel).dropLast = r.splitBy rel by
            rw [hsp₀, List.dropLast_concat],
          show ((r ++ [L₂]).splitBy rel).getLast hms₁ = [L₂] by simp [hsp₀],
          List.forall_mem_append, List.forall_mem_singleton]
      simpa [hcard] using and_congr_right' (isGoodRunSizes_append_freeze_iff h1 [] hnmem)
private lemma not_isGoodBlockList_append_split {A B : Set ℕ} (q : List (Finset ℕ))
    {L₁ : Finset ℕ} (hcard₂ : 2 ≤ L₁.card) (hmem : L₁.card - 1 ∈ A ∪ B) :
    ¬ IsGoodBlockList A B (q ++ [L₁]) := fun hgood ↦ by
  let rel : Finset ℕ → Finset ℕ → Bool := fun C D ↦ decide (BlockLt C D)
  have hne : q ++ [L₁] ≠ [] := by simp
  have hms := splitBy_ne_nil_of_ne_nil rel hne
  let g := ((q ++ [L₁]).splitBy rel).getLast hms
  have hg_mem : g ∈ (q ++ [L₁]).splitBy rel := List.getLast_mem hms
  have hg_ne : g ≠ [] := fun h0 ↦ List.nil_notMem_splitBy rel (q ++ [L₁]) (by rwa [h0] at hg_mem)
  have hg_last : g.getLast hg_ne = L₁ := (getLast_getLast_splitBy rel hne).trans (by simp)
  have hseg := hgood g hg_mem
  have hmap : g.map Finset.card = g.dropLast.map Finset.card ++ [L₁.card] := by
    conv_lhs => rw [← List.dropLast_append_getLast hg_ne]
    simp [hg_last]
  rw [hmap] at hseg; exact not_isGoodRunSizes_append_split A B _ hcard₂ hmem hseg
private lemma isGoodBlockList_append_large_iff {A B : Set ℕ} (q : List (Finset ℕ))
    {L₁ : Finset ℕ} (hcard₂ : 2 ≤ L₁.card) (hnmem : L₁.card - 1 ∉ A ∪ B) :
    IsGoodBlockList A B (q ++ [L₁]) ↔ IsGoodBlockList A B q ∧ L₁.card ∈ A ∪ B := by
  let rel : Finset ℕ → Finset ℕ → Bool := fun C D ↦ decide (BlockLt C D)
  change (∀ seg ∈ (q ++ [L₁]).splitBy rel, IsGoodRunSizes A B (seg.map Finset.card)) ↔
    (∀ seg ∈ q.splitBy rel, IsGoodRunSizes A B (seg.map Finset.card)) ∧ L₁.card ∈ A ∪ B
  by_cases hq : q = []
  · subst hq; simpa [splitBy_singleton_eq] using isGoodRunSizes_append_large_iff A B [] hcard₂ hnmem
  · by_cases hLt : BlockLt (q.getLast hq) L₁
    · rw [splitBy_append_singleton_of_true rel hq (decide_eq_true hLt)]
      exact forall_mem_dropLast_append_iff (splitBy_ne_nil_of_ne_nil rel hq)
        (by simpa using isGoodRunSizes_append_large_iff A B _ hcard₂ hnmem)
    · rw [splitBy_append_singleton_of_false rel hq (decide_eq_false hLt),
        List.forall_mem_append, List.forall_mem_singleton]
      simpa using and_congr_right' (isGoodRunSizes_append_large_iff A B [] hcard₂ hnmem)
private lemma fixed_iff_of_blocks_append {A B : Set ℕ} {s s' : Finset ℕ}
    {P : OrderedSetPartition s} {R : OrderedSetPartition s'} {sfx : List (Finset ℕ)}
    (hP : P.blocks = R.blocks ++ sfx)
    (hinv : (involutionR2 A B P).blocks = (involutionR2 A B R).blocks ++ sfx) :
    involutionR2 A B P = P ↔ involutionR2 A B R = R :=
  ⟨fun hEq ↦ OrderedSetPartition.ext <| List.append_inj_left'
      (hinv.symm.trans ((congrArg OrderedSetPartition.blocks hEq).trans hP)) rfl,
    fun hEq ↦ OrderedSetPartition.ext <| hinv.trans (by rw [hEq, ← hP])⟩
/-- **Fixed-point characterization of `involutionR2`**: for `1 ∈ A`, a partition `P` belongs to
`validPartitions s A B` and is fixed by `involutionR2 A B` if and only if `IsABGood A B P`. -/
theorem involutionR2_eq_self_iff_isABGood {A B : Set ℕ} (h1 : 1 ∈ A) {s : Finset ℕ}
    (P : OrderedSetPartition s) :
    (P ∈ validPartitions s A B ∧ involutionR2 A B P = P) ↔ IsABGood A B P := by
  induction P using involutionR2_induct A B with
  | nil s P hne => simp [involutionR2_of_blocks_eq_nil A B hne, mem_validPartitions_iff, hne]
  | single s P hne hlen hcard =>
    have hdl : P.blocks.dropLast = [] := by
      rw [← List.length_eq_zero_iff, List.length_dropLast, hlen]
    have hblk : P.blocks = [P.blocks.getLast hne] := by
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      rw [hdl, List.nil_append]
    rw [involutionR2_of_length_eq_one_card_eq_one A B hne hlen hcard,
      isABGood_iff_isGoodBlockList, mem_validPartitions_iff]
    conv_lhs => rw [hblk]
    conv_rhs => rw [hblk]
    simp only [and_true, List.mem_singleton, forall_eq, hcard,
      isGoodBlockList_singleton_one h1 hcard, iff_true]; exact Or.inl h1
  | caseA s P h₂ hcard hLt hmem =>
    rw [involutionR2_caseA A B h₂ hcard hLt hmem, isABGood_iff_isGoodBlockList]
    have hmove : P.mergeLast h₂ ≠ P := fun hEq ↦ by
      have hl := congrArg (fun R ↦ R.blocks.length) hEq; rw [P.length_blocks_mergeLast h₂] at hl
      omega
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    have hblk : P.blocks = P.blocks.dropLast.dropLast ++
        [P.blocks.dropLast.getLast hQne, P.blocks.getLast hne] := by
      rw [← List.singleton_append, ← List.append_assoc, List.dropLast_append_getLast hQne,
        List.dropLast_append_getLast hne]
    simp only [hmove, and_false, false_iff]; conv_rhs => rw [hblk]
    exact not_isGoodBlockList_append_merge h1 _ hcard hLt hmem
  | caseB s P h₂ hcard hnLt ih =>
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    have hblk : P.blocks = (P.dropLast hne).blocks ++ [P.blocks.getLast hne] := by
      rw [OrderedSetPartition.blocks_dropLast, List.dropLast_append_getLast hne]
    have hval : P ∈ validPartitions s A B ↔ P.dropLast hne ∈ validPartitions _ A B := by
      simp only [mem_validPartitions_iff]; conv_lhs => rw [hblk]
      exact ⟨fun h C hC ↦ h C (List.mem_append_left _ hC), fun h C hC ↦
        (List.mem_append.mp hC).elim (h C) fun h' ↦ by
          rw [List.mem_singleton.mp h', hcard]; exact Or.inl h1⟩
    rw [hval, fixed_iff_of_blocks_append hblk (blocks_involutionR2_caseB A B h₂ hcard hnLt),
      ih, isABGood_iff_isGoodBlockList, isABGood_iff_isGoodBlockList]
    conv_rhs => rw [hblk]
    exact (isGoodBlockList_append_blockSkip_iff h1 (by simpa using hQne) hcard
      (by simpa [OrderedSetPartition.blocks_dropLast] using hnLt)).symm
  | caseC s P h₂ hcard hLt hnmem ih =>
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    have hQne₁ := blocks_dropLast_ne_nil h₂
    have hblk : P.blocks = ((P.dropLast hne).dropLast hQne₁).blocks ++
        [P.blocks.dropLast.getLast hQne, P.blocks.getLast hne] := by
      rw [OrderedSetPartition.blocks_dropLast, OrderedSetPartition.blocks_dropLast,
        ← List.singleton_append, ← List.append_assoc, List.dropLast_append_getLast hQne,
        List.dropLast_append_getLast hne]
    have hval : P ∈ validPartitions s A B ↔
        ((P.dropLast hne).dropLast hQne₁ ∈ validPartitions _ A B ∧
          (P.blocks.dropLast.getLast hQne).card ∈ A ∪ B) := by
      simp only [mem_validPartitions_iff, Set.mem_union]; conv_lhs => rw [hblk]
      refine ⟨fun h ↦ ⟨fun C hC ↦ h C (List.mem_append_left _ hC), h _ (by simp)⟩,
        fun ⟨hR, hL₂⟩ C hC ↦ ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with hC | rfl | rfl; exacts [hR C hC, hL₂, hcard ▸ Or.inl h1]
    have hg : IsABGood A B P ↔ IsABGood A B ((P.dropLast hne).dropLast hQne₁) ∧
        (P.blocks.dropLast.getLast hQne).card ∈ A ∪ B := by
      rw [isABGood_iff_isGoodBlockList, isABGood_iff_isGoodBlockList]; conv_lhs => rw [hblk]
      exact isGoodBlockList_append_freeze_iff h1 _ hcard hLt hnmem
    rw [hval, fixed_iff_of_blocks_append hblk (blocks_involutionR2_caseC A B h₂ hcard hLt hnmem),
      hg, ← ih]
    exact ⟨fun ⟨⟨hv, hc⟩, hf⟩ ↦ ⟨⟨hv, hf⟩, hc⟩, fun ⟨⟨hv, hf⟩, hc⟩ ↦ ⟨⟨hv, hc⟩, hf⟩⟩
  | caseD s P hne hcard₂ hmem =>
    rw [involutionR2_caseD A B hne hcard₂ hmem, isABGood_iff_isGoodBlockList]
    have hmove : P.splitLast hne hcard₂ ≠ P := fun hEq ↦ by
      have hl := congrArg (fun R ↦ R.blocks.length) hEq
      rw [P.length_blocks_splitLast hne hcard₂] at hl; omega
    simp only [hmove, and_false, false_iff]; conv_rhs => rw [← List.dropLast_append_getLast hne]
    exact not_isGoodBlockList_append_split _ hcard₂ hmem
  | caseE s P hne hcard₂ hnmem ih =>
    have hblk : P.blocks = (P.dropLast hne).blocks ++ [P.blocks.getLast hne] := by
      rw [OrderedSetPartition.blocks_dropLast, List.dropLast_append_getLast hne]
    have hval : P ∈ validPartitions s A B ↔
        (P.dropLast hne ∈ validPartitions _ A B ∧ (P.blocks.getLast hne).card ∈ A ∪ B) := by
      simp only [mem_validPartitions_iff, Set.mem_union]; conv_lhs => rw [hblk]
      exact ⟨fun h ↦ ⟨fun C hC ↦ h C (List.mem_append_left _ hC), h _ (by simp)⟩,
        fun ⟨hQ, hL₁⟩ C hC ↦
          (List.mem_append.mp hC).elim (hQ C) fun h ↦ List.mem_singleton.mp h ▸ hL₁⟩
    have hg : IsABGood A B P ↔
        IsABGood A B (P.dropLast hne) ∧ (P.blocks.getLast hne).card ∈ A ∪ B := by
      rw [isABGood_iff_isGoodBlockList, isABGood_iff_isGoodBlockList]; conv_lhs => rw [hblk]
      exact isGoodBlockList_append_large_iff _ hcard₂ hnmem
    rw [hval, fixed_iff_of_blocks_append hblk (blocks_involutionR2_caseE A B hne hcard₂ hnmem),
      hg, ← ih]
    exact ⟨fun ⟨⟨hv, hc⟩, hf⟩ ↦ ⟨⟨hv, hf⟩, hc⟩, fun ⟨⟨hv, hf⟩, hc⟩ ↦ ⟨⟨hv, hc⟩, hf⟩⟩
/-- Under odd-endedness (`B ⊆ evenPosSet`, `1 ∈ A`), every block of an `(A, B)`-good partition
has cardinality in `A`. -/
theorem isABGood_card_mem_left {A B : Set ℕ} (hB : B ⊆ evenPosSet) (h1 : 1 ∈ A)
    (hOE : IsOddEnded A B) {s : Finset ℕ} {P : OrderedSetPartition s}
    (hP : IsABGood A B P) {C : Finset ℕ} (hC : C ∈ P.blocks) : C.card ∈ A :=
  (isABGood_blocks_card hP hC).elim (· ▸ h1)
    fun h ↦ h.elim (isTop_mem_left hB hOE) (isBottom_mem_left hB hOE)
/-- Every valid fixed point of `involutionR2 A B` under odd-endedness has `negBlockCount B P = 0`
and lies in `posPartitions s A B`. -/
theorem involutionR2_fixed_mem_posPartitions {A B : Set ℕ} (hA : A ⊆ oddPosSet)
    (hB : B ⊆ evenPosSet) (h1 : 1 ∈ A) (hOE : IsOddEnded A B) {s : Finset ℕ}
    {P : OrderedSetPartition s} (hP : P ∈ validPartitions s A B)
    (hfix : involutionR2 A B P = P) : negBlockCount B P = 0 ∧ P ∈ posPartitions s A B := by
  have hgood := (involutionR2_eq_self_iff_isABGood h1 P).mp ⟨hP, hfix⟩
  have hzero := negBlockCount_eq_zero_of_disjoint (disjoint_oddPosSet_evenPosSet.mono hA hB)
    fun C hC ↦ isABGood_card_mem_left hB h1 hOE hgood hC
  exact ⟨hzero, mem_posPartitions_iff.mpr ⟨mem_validPartitions_iff.mp hP, hzero ▸ Even.zero⟩⟩
/-- Fixed-point structural characterization: for `1 ≤ n` and `(A, B)` odd-ended with `1 ∈ A`,
valid fixed points of `involutionR2 A B` on `Finset.Icc 1 n` coincide with `IsABGood A B`
partitions, are nonempty, lie in `posPartitions`, and have every block size in `A \ B` equal to
`1`, a top endpoint, or a bottom endpoint distinct from `1`. -/
theorem lem_topbottomelts {A B : Set ℕ} (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet)
    (h1 : 1 ∈ A) (hOE : IsOddEnded A B) {n : ℕ} (hn : 1 ≤ n)
    (P : OrderedSetPartition (Finset.Icc 1 n)) :
    ((P ∈ validPartitions (Finset.Icc 1 n) A B ∧ involutionR2 A B P = P) ↔ IsABGood A B P) ∧
      (P ∈ validPartitions (Finset.Icc 1 n) A B → involutionR2 A B P = P →
        P.blocks ≠ [] ∧
          (∀ C ∈ P.blocks,
            (C.card = 1 ∨ isTop A B C.card ∨ (isBottom A B C.card ∧ C.card ≠ 1)) ∧
              C.card ∈ A ∧ C.card ∉ B) ∧
          P ∈ posPartitions (Finset.Icc 1 n) A B) := by
  refine ⟨involutionR2_eq_self_iff_isABGood h1 P, fun hP hfix ↦ ?_⟩
  have hgood := (involutionR2_eq_self_iff_isABGood h1 P).mp ⟨hP, hfix⟩
  have hdisj := disjoint_oddPosSet_evenPosSet.mono hA hB
  have hne : P.blocks ≠ [] := by
    rw [ne_eq, OrderedSetPartition.blocks_eq_nil_iff, Finset.eq_empty_iff_forall_notMem]
    exact fun h ↦ h 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
  refine ⟨hne, fun C hC ↦ ?_, (involutionR2_fixed_mem_posPartitions hA hB h1 hOE hP hfix).2⟩
  have hcA := isABGood_card_mem_left hB h1 hOE hgood hC
  refine ⟨(eq_or_ne C.card 1).elim Or.inl fun hne1 ↦ (isABGood_blocks_card hgood hC).elim Or.inl
    (fun h ↦ h.elim (Or.inr ∘ Or.inl) fun hb ↦ Or.inr (Or.inr ⟨hb, hne1⟩)),
    hcA, Set.disjoint_left.mp hdisj hcA⟩
/-- Odd-ended `(A, B)`-good partition reciprocal formula: over any commutative `ℚ`-algebra `F`,
for `A ⊆ oddPosSet`, `B ⊆ evenPosSet`, `IsOddEnded A B`, and `1 ∈ A`, `n! * [x^n] (F_{A,B}(x))⁻¹`
counts the `(A, B)`-good ordered set partitions of `[n]`. -/
theorem cor_partitioninterp {F : Type*} [CommRing F] [Algebra ℚ F] {A B : Set ℕ}
    (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet) (hOE : IsOddEnded A B) (h1 : 1 ∈ A) (n : ℕ) :
    (n.factorial : F) *
        PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.thinnedExp F A B) 1) =
      ((abGoodPartitions (Finset.Icc 1 n) A B).card : F) := by
  rw [factorial_mul_coeff_invOfUnit_thinnedExp_eq_card_fixedPos
    (disjoint_oddPosSet_evenPosSet.mono hA hB) (Finset.Icc 1 n) (by rw [Nat.card_Icc]; omega)
    (involutionR2 A B) (fun P hP ↦ involutionR2_mem_validPartitions (Or.inl h1) hP)
    (fun P hP ↦ involutionR2_involutive hP)
    (fun P hP hmove ↦ even_negBlockCount_involutionR2_iff hA hB hP hmove)
    (fun P hP hfix ↦
      (mem_posPartitions_iff.mp (involutionR2_fixed_mem_posPartitions hA hB h1 hOE hP hfix).2).2)]
  congr 2; ext P; simp only [Finset.mem_filter, mem_abGoodPartitions_iff]
  exact involutionR2_eq_self_iff_isABGood h1 P
/-- Odd-ended reciprocal positivity and partition formula: when `A ⊆ oddPosSet`,
`B ⊆ evenPosSet`, `IsOddEnded A B`, and `1 ∈ A`, `(F_{A,B}(x))⁻¹` has nonnegative coefficients
over `ℚ` and `ℝ`, and its `n`-th exponential coefficient `c_n` equals
`#(abGoodPartitions (Finset.Icc 1 n) A B)`. -/
theorem thm_odd_ended {A B : Set ℕ} (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet)
    (hOE : IsOddEnded A B) (h1 : 1 ∈ A) :
    PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1) ∧
      PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℝ A B) 1) ∧
      ∀ n : ℕ, (n.factorial : ℚ) *
          PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1) =
        ((abGoodPartitions (Finset.Icc 1 n) A B).card : ℚ) := by
  have hQ : PowerSeries.HasNonnegCoeffs
      (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1) := by
    rw [PowerSeries.hasNonnegCoeffs_iff]; intro n
    exact (mul_nonneg_iff_of_pos_left (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp
      ((cor_partitioninterp (F := ℚ) hA hB hOE h1 n) ▸ Nat.cast_nonneg _)
  exact ⟨hQ, (PowerSeries.hasNonnegCoeffs_invOfUnit_thinnedExp_rat_iff_real A B).mp hQ,
    cor_partitioninterp hA hB hOE h1⟩
end FixedPointEquivalence

end Papers.arxiv_2303_14057
