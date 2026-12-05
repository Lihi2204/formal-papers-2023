module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Chau, Selvi Kara, Augustine O'Keefe,
   "The MorseResolutions package for Macaulay2", arXiv:2307.03633v1,
   https://arxiv.org/abs/2307.03633v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03633.Background

/-!
# `MorseResolutions` Package Functions and Equivalence Specifications

This module formalizes the Macaulay2 package functions from Sections 3 and 4.2 of Chau, Kara, and
O'Keefe ("The MorseResolutions package for Macaulay2") and proves exact equivalences with the
canonical `PaperLib` constructions (`linearOrderOfList`, Barile–Macchia functions, Lyubeznik
functions, and trimmed Lyubeznik functions). All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_03633

open MvPolynomial

/-! ### 1. List-Induced Linear Orders -/
section ListOrder
private lemma decEq_eq {α : Type*} (d₁ d₂ : DecidableEq α) : d₁ = d₂ :=
  funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
private lemma idxOf_eq_classical {α : Type*} [b : BEq α] [hb : @LawfulBEq α b] (L : List α)
    (x : α) : @List.idxOf α b x L =
      @List.idxOf α (@instBEqOfDecidableEq α (Classical.decEq α)) x L := by
  cases b with | mk f =>
  have h : f = fun a c ↦ @decide (a = c) (Classical.decEq α a c) := funext fun a ↦ funext fun c ↦
    Bool.eq_iff_iff.mpr ((@beq_iff_eq α ⟨f⟩ hb a c).trans
      (@decide_eq_true_iff _ (Classical.decEq α a c)).symm)
  subst h; rfl
private lemma toFinset_congr_dec {α : Type*} (d₁ d₂ : DecidableEq α) (L : List α) :
    @List.toFinset α d₁ L = @List.toFinset α d₂ L := by cases decEq_eq d₁ d₂; rfl
private lemma insert_congr_dec {α : Type*} (d₁ d₂ : DecidableEq α) (a : α) (s : Finset α) :
    @insert α (Finset α) (@Finset.instInsert α d₁) a s =
      @insert α (Finset α) (@Finset.instInsert α d₂) a s := by cases decEq_eq d₁ d₂; rfl
private lemma erase_congr_dec {α : Type*} (d₁ d₂ : DecidableEq α) (s : Finset α) (a : α) :
    @Finset.erase α d₁ s a = @Finset.erase α d₂ s a := by cases decEq_eq d₁ d₂; rfl
private lemma idxOf_getElem_le {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ {L : List α} {i : ℕ} (hi : i < L.length), L.idxOf (L[i]'hi) ≤ i
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => by simp [List.idxOf_cons_self]
  | _ :: _, _ + 1, hi => by
    rw [List.getElem_cons_succ, List.idxOf_cons]; split_ifs
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (idxOf_getElem_le (Nat.lt_of_succ_lt_succ hi))

/-- Total order on `α` induced by a covering list `L` (smallest-to-largest). -/
@[instance_reducible]
noncomputable def linearOrderOfList {α : Type*} (L : List α) (hmem : ∀ x : α, x ∈ L) :
    LinearOrder α :=
  let _ := Classical.decEq α
  LinearOrder.lift' (fun x ↦ L.idxOf x) (fun x _ h ↦ (List.idxOf_inj (hmem x)).mp h)
/-- Definitional unfolding of `linearOrderOfList`. -/
lemma linearOrderOfList_def {α : Type*} (L : List α) (hmem : ∀ x : α, x ∈ L) :
    linearOrderOfList L hmem = (let _ := Classical.decEq α
      LinearOrder.lift' (fun x ↦ L.idxOf x) (fun x _ h ↦ (List.idxOf_inj (hmem x)).mp h)) := by rfl
/-- `x ≤ y` under `linearOrderOfList L hmem` iff `L.idxOf x ≤ L.idxOf y`. -/
@[simp] theorem linearOrderOfList_le_iff {α : Type*} (L : List α) (hmem : ∀ x : α, x ∈ L)
    (x y : α) : @LE.le _ (linearOrderOfList L hmem).toLE x y ↔ @List.idxOf α
      (@instBEqOfDecidableEq α (Classical.decEq α)) x L ≤ @List.idxOf α
      (@instBEqOfDecidableEq α (Classical.decEq α)) y L := by rw [linearOrderOfList_def]; rfl
/-- `x < y` under `linearOrderOfList L hmem` iff `L.idxOf x < L.idxOf y`. -/
@[simp] theorem linearOrderOfList_lt_iff {α : Type*} (L : List α) (hmem : ∀ x : α, x ∈ L)
    (x y : α) : @LT.lt _ (linearOrderOfList L hmem).toLT x y ↔ @List.idxOf α
      (@instBEqOfDecidableEq α (Classical.decEq α)) x L < @List.idxOf α
      (@instBEqOfDecidableEq α (Classical.decEq α)) y L := by rw [linearOrderOfList_def]; rfl
private lemma list_find?_eq_some_iff_min {α : Type*} [BEq α] [LawfulBEq α] {P : α → Prop}
    [DecidablePred P] (L : List α) (hmem : ∀ x : α, x ∈ L) (b : α) :
    L.find? (fun m ↦ decide (P m)) = some b ↔ P b ∧ ∀ u : α, P u → L.idxOf b ≤ L.idxOf u := by
  rw [List.find?_eq_some_iff_getElem]; constructor
  · rintro ⟨hb, i, hi, rfl, hp⟩; refine ⟨decide_eq_true_eq.mp hb, fun u hu ↦
      (idxOf_getElem_le hi).trans (Nat.le_of_not_lt fun hlt ↦ ?_)⟩
    have := hp (L.idxOf u) hlt
    simp [List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem u)), hu] at this
  · rintro ⟨hbP, hmin⟩; have hlb := List.idxOf_lt_length_of_mem (hmem b)
    refine ⟨decide_eq_true hbP, L.idxOf b, hlb, List.getElem_idxOf hlb, fun j hj ↦ ?_⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hpj; have := (hmin _ hpj).trans (idxOf_getElem_le (hj.trans hlb)); omega
private lemma list_find?_eq_none_iff {α : Type*} {P : α → Prop} [DecidablePred P]
    (L : List α) (hmem : ∀ x : α, x ∈ L) :
    L.find? (fun m ↦ decide (P m)) = none ↔ ∀ x : α, ¬ P x := by
  rw [List.find?_eq_none]; simp only [decide_eq_true_eq]
  exact ⟨fun h x ↦ h x (hmem x), fun h x _ ↦ h x⟩
private lemma linearOrderOfList_finsetSort_eq {α : Type*} [Fintype α] (ord : LinearOrder α) :
    let _ := ord; let S : List α := (Finset.univ : Finset α).sort (· ≤ ·)
    linearOrderOfList S (fun x ↦ (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ x)) = ord := by
  let _ := ord; let S : List α := (Finset.univ : Finset α).sort (· ≤ ·)
  have hmem : ∀ x : α, x ∈ S := fun x ↦ (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ x)
  refine LinearOrder.ext fun x y ↦ ?_
  rw [linearOrderOfList_le_iff, ← idxOf_eq_classical S x, ← idxOf_eq_classical S y]
  have hle : S[S.idxOf x]'(List.idxOf_lt_length_of_mem (hmem x)) ≤
      S[S.idxOf y]'(List.idxOf_lt_length_of_mem (hmem y)) ↔ S.idxOf x ≤ S.idxOf y := by
    rw [← not_lt, (Finset.sortedLT_sort Finset.univ).getElem_lt_getElem_iff, not_lt]
  simpa only [List.getElem_idxOf] using hle.symm
private lemma getLast?_eq_some_iff_max_of_pairwise {l : List ℕ} (hp : l.Pairwise (· < ·))
    {i : ℕ} : l.getLast? = some i ↔ i ∈ l ∧ ∀ j ∈ l, j ≤ i := by
  rw [List.getLast?_eq_some_iff]; constructor
  · rintro ⟨ys, rfl⟩; refine ⟨by simp, fun j hj ↦ ?_⟩
    rcases List.mem_append.mp hj with h | h
    · exact Nat.le_of_lt ((List.pairwise_append.mp hp).2.2 j h i List.mem_cons_self)
    · rw [List.mem_singleton.mp h]
  · rintro ⟨hi, hmax⟩; have hne := List.ne_nil_of_mem hi
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hne)
    have hle : i ≤ l.getLast hne := by
      rcases List.mem_append.mp (hys ▸ hi) with h | h
      · exact Nat.le_of_lt ((List.pairwise_append.mp (hys ▸ hp)).2.2 i h _ List.mem_cons_self)
      · rw [List.mem_singleton.mp h]
    exact ⟨ys, le_antisymm (hmax _ (List.getLast_mem hne)) hle ▸ hys⟩
end ListOrder

section PackageScope
variable {V k : Type*} [hk : CommRing k] [hnk : Nontrivial k] [hV : Finite V]
include hnk hV

/-! ### 2. Barile–Macchia Package Functions (`possibleEdges`, `bMMatching`, `bridgeFriendlyList`) -/
section BarileMacchiaPackage
/-- Single layer step for the list-based top-down Barile–Macchia algorithm on subcomplex `C`. -/
noncomputable def bmStepLayerOn (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) (C : Finset (TaylorCell I)) (r : ℕ)
    (state : Finset (TaylorCell I) × List (ℕ × TaylorCell I × TaylorCell I)) :
    Finset (TaylorCell I) × List (ℕ × TaylorCell I × TaylorCell I) :=
  let _ := Classical.decEq (minimalMonomialGenFinset I)
  if 3 ≤ r then
    let newTriples := (state.1.filter (fun σ ↦ σ.card = r)).toList.filterMap fun σ ↦
      match S.find? (fun m ↦ decide (m ∈ cellBridges I σ)) with
      | some b => if σ.erase b ∈ C then some (S.idxOf b, σ, σ.erase b) else none | none => none
    (state.1.filter (fun ξ ↦ ξ.card ≠ r ∧ ξ ∉ (newTriples.map (fun t ↦ t.2.2)).toFinset),
      state.2 ++ newTriples)
  else state

/-- Iterated top-down list state after `k` steps downward from `#𝒢(I)`. -/
noncomputable def bmTopDownListRunOn (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) (C : Finset (TaylorCell I)) :
    ℕ → Finset (TaylorCell I) × List (ℕ × TaylorCell I × TaylorCell I)
  | 0 => (C.filter (fun σ ↦ 3 ≤ σ.card), [])
  | k + 1 => bmStepLayerOn I S C ((minimalMonomialGenFinset I).card - k)
      (bmTopDownListRunOn I S C k)
/-- Top-down Barile–Macchia possible edges with 0-based smallest-bridge indices on `C`. -/
noncomputable def possibleEdgesWithPositionsOn (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) (C : Finset (TaylorCell I)) :
    List (ℕ × TaylorCell I × TaylorCell I) :=
  (bmTopDownListRunOn I S C ((minimalMonomialGenFinset I).card + 1)).2
/-- Definitional unfolding of `possibleEdgesWithPositionsOn`. -/
lemma possibleEdgesWithPositionsOn_def (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) (C : Finset (TaylorCell I)) :
    possibleEdgesWithPositionsOn I S C =
      (bmTopDownListRunOn I S C ((minimalMonomialGenFinset I).card + 1)).2 := by rfl
/-- Package function `possibleEdgesWithPositions`: triples `(i, σ, σ \ sb(σ))` down to card `3`. -/
noncomputable def possibleEdgesWithPositions (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) : List (ℕ × TaylorCell I × TaylorCell I) :=
  possibleEdgesWithPositionsOn I S Finset.univ
/-- Definitional unfolding of `possibleEdgesWithPositions`. -/
lemma possibleEdgesWithPositions_def (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) :
    possibleEdgesWithPositions I S = possibleEdgesWithPositionsOn I S Finset.univ := by rfl
/-- Package function `possibleEdges`: strips bridge position indices. -/
noncomputable def possibleEdges (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) : List (TaylorCell I × TaylorCell I) :=
  (possibleEdgesWithPositions I S).map Prod.snd
/-- Definitional unfolding of `possibleEdges`. -/
lemma possibleEdges_def (I : Ideal (MvPolynomial V k)) (S : List (minimalMonomialGenFinset I)) :
    possibleEdges I S = (possibleEdgesWithPositions I S).map Prod.snd := by rfl
/-- Step (3) target-collision filter applied to `possibleEdgesWithPositionsOn I S C`. -/
noncomputable def bMMatchingOn (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) (C : Finset (TaylorCell I)) :
    List (TaylorCell I × TaylorCell I) :=
  let _ := Classical.decEq (minimalMonomialGenFinset I)
  let E := possibleEdgesWithPositionsOn I S C
  (E.filter fun p ↦ E.all fun q ↦ if q.2.2 = p.2.2 then decide (p.1 ≤ q.1) else true).map Prod.snd
/-- Definitional unfolding of `bMMatchingOn`. -/
lemma bMMatchingOn_def (I : Ideal (MvPolynomial V k)) (S : List (minimalMonomialGenFinset I))
    (C : Finset (TaylorCell I)) : bMMatchingOn I S C =
      (let _ := Classical.decEq (minimalMonomialGenFinset I)
       let E := possibleEdgesWithPositionsOn I S C; (E.filter fun p ↦ E.all fun q ↦
         if q.2.2 = p.2.2 then decide (p.1 ≤ q.1) else true).map Prod.snd) := by rfl
/-- Package function `bMMatching`: Barile–Macchia matching on `I` with respect to `S`. -/
noncomputable def bMMatching (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) : List (TaylorCell I × TaylorCell I) :=
  bMMatchingOn I S Finset.univ
/-- Definitional unfolding of `bMMatching`. -/
lemma bMMatching_def (I : Ideal (MvPolynomial V k)) (S : List (minimalMonomialGenFinset I)) :
    bMMatching I S = bMMatchingOn I S Finset.univ := by rfl
/-- Package function `isBridgeFriendly` (`isBridgeFriendlyOrderList`). -/
noncomputable def isBridgeFriendlyOrderList (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) : Bool :=
  let _ := Classical.decEq (minimalMonomialGenFinset I)
  (possibleEdges I S).all fun e ↦ decide (e ∈ bMMatching I S)
/-- Definitional unfolding of `isBridgeFriendlyOrderList`. -/
lemma isBridgeFriendlyOrderList_def (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) : isBridgeFriendlyOrderList I S =
      (let _ := Classical.decEq (minimalMonomialGenFinset I)
       (possibleEdges I S).all fun e ↦ decide (e ∈ bMMatching I S)) := by rfl
/-- Package function `bridgeFriendlyList`: bridge-friendly orders paired with `bMMatching`. -/
noncomputable def bridgeFriendlyList (I : Ideal (MvPolynomial V k)) :
    List (List (minimalMonomialGenFinset I) × List (TaylorCell I × TaylorCell I)) :=
  let S₀ := (Finset.univ : Finset (minimalMonomialGenFinset I)).toList
  (S₀.permutations.filter fun S ↦ isBridgeFriendlyOrderList I S).map fun S ↦ (S, bMMatching I S)
/-- Definitional unfolding of `bridgeFriendlyList`. -/
lemma bridgeFriendlyList_def (I : Ideal (MvPolynomial V k)) : bridgeFriendlyList I =
    (let S₀ := (Finset.univ : Finset (minimalMonomialGenFinset I)).toList
     (S₀.permutations.filter fun S ↦ isBridgeFriendlyOrderList I S).map
       fun S ↦ (S, bMMatching I S)) := by rfl
omit hnk in
/-- Duplicate-free list of all `M`-critical Taylor cells of cardinality `r`. -/
noncomputable def criticalCellsAtCard (I : Ideal (MvPolynomial V k))
    (M : List (TaylorCell I × TaylorCell I)) (r : ℕ) : List (TaylorCell I) :=
  let _ := Classical.decEq (minimalMonomialGenFinset I)
  ((Finset.univ : Finset (TaylorCell I)).filter
    fun σ ↦ σ.card = r ∧ M.all fun e ↦ decide (σ ≠ e.1 ∧ σ ≠ e.2)).toList
omit hnk in
/-- Definitional unfolding of `criticalCellsAtCard`. -/
lemma criticalCellsAtCard_def (I : Ideal (MvPolynomial V k))
    (M : List (TaylorCell I × TaylorCell I)) (r : ℕ) : criticalCellsAtCard I M r =
      (let _ := Classical.decEq (minimalMonomialGenFinset I)
       ((Finset.univ : Finset (TaylorCell I)).filter
         fun σ ↦ σ.card = r ∧ M.all fun e ↦ decide (σ ≠ e.1 ∧ σ ≠ e.2)).toList) := by rfl
/-- Package function `criticalBMCells`: critical Barile–Macchia cells from `#𝒢(I)` down to `1`. -/
noncomputable def criticalBMCells (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) : List (List (TaylorCell I)) :=
  let n := (minimalMonomialGenFinset I).card
  (List.range n).map fun k ↦ criticalCellsAtCard I (bMMatching I S) (n - k)
/-- Definitional unfolding of `criticalBMCells`. -/
lemma criticalBMCells_def (I : Ideal (MvPolynomial V k)) (S : List (minimalMonomialGenFinset I)) :
    criticalBMCells I S = (let n := (minimalMonomialGenFinset I).card
      (List.range n).map fun k ↦ criticalCellsAtCard I (bMMatching I S) (n - k)) := by rfl
/-- Package function `bMRanks`: free-module ranks `[morseRank 0, …, morseRank #𝒢(I)]`. -/
noncomputable def bMRanks (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) : List ℕ :=
  let n := (minimalMonomialGenFinset I).card
  (List.range (n + 1)).map fun i ↦ (criticalCellsAtCard I (bMMatching I S) i).length
/-- Definitional unfolding of `bMRanks`. -/
lemma bMRanks_def (I : Ideal (MvPolynomial V k)) (S : List (minimalMonomialGenFinset I)) :
    bMRanks I S = (let n := (minimalMonomialGenFinset I).card; (List.range (n + 1)).map
      fun i ↦ (criticalCellsAtCard I (bMMatching I S) i).length) := by rfl
end BarileMacchiaPackage

/-! ### 3. Lyubeznik Package Functions -/
section LyubeznikPackage
/-- Matched edge assigned by Batzies–Welker's Lyubeznik recipe (`def:Lyuusingmatchings`) to `σ`. -/
noncomputable def lyubeznikEdgeOfCell (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) (σ : TaylorCell I) :
    Option (TaylorCell I × TaylorCell I) :=
  let _ := Classical.decEq (minimalMonomialGenFinset I)
  let desc := S.reverse.filter fun m ↦ decide (m ∈ σ)
  let validIdx := (List.range desc.length).filter fun i ↦ match desc[i]? with
    | none => false
    | some p => S.any fun m ↦ @decide (S.idxOf m < S.idxOf p ∧ (m.1 : MvPolynomial V k) ∣
        cellLcm (desc.take (i + 1)).toFinset) (Classical.propDecidable _)
  match validIdx.getLast? with
  | none => none
  | some i => match S.find? fun m ↦ @decide ((m.1 : MvPolynomial V k) ∣
      cellLcm (desc.take (i + 1)).toFinset) (Classical.propDecidable _) with
    | none => none | some m => some (insert m σ, σ.erase m)
/-- Definitional unfolding of `lyubeznikEdgeOfCell`. -/
lemma lyubeznikEdgeOfCell_def (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) (σ : TaylorCell I) : lyubeznikEdgeOfCell I S σ =
      (let _ := Classical.decEq (minimalMonomialGenFinset I)
       let desc := S.reverse.filter fun m ↦ decide (m ∈ σ)
       let validIdx := (List.range desc.length).filter fun i ↦ match desc[i]? with
         | none => false
         | some p => S.any fun m ↦ @decide (S.idxOf m < S.idxOf p ∧ (m.1 : MvPolynomial V k) ∣
             cellLcm (desc.take (i + 1)).toFinset) (Classical.propDecidable _)
       match validIdx.getLast? with
       | none => none
       | some i => match S.find? fun m ↦ @decide ((m.1 : MvPolynomial V k) ∣
           cellLcm (desc.take (i + 1)).toFinset) (Classical.propDecidable _) with
         | none => none | some m => some (insert m σ, σ.erase m)) := by rfl
/-- Package function `lyubeznikMatching`: Lyubeznik matching of `R / I` with respect to `S`. -/
noncomputable def lyubeznikMatchingList (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) : List (TaylorCell I × TaylorCell I) :=
  let _ := Classical.decEq (minimalMonomialGenFinset I)
  ((Finset.univ : Finset (TaylorCell I)).toList.filterMap (lyubeznikEdgeOfCell I S)).dedup
/-- Definitional unfolding of `lyubeznikMatchingList`. -/
lemma lyubeznikMatchingList_def (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) : lyubeznikMatchingList I S =
      (let _ := Classical.decEq (minimalMonomialGenFinset I)
       ((Finset.univ : Finset (TaylorCell I)).toList.filterMap
         (lyubeznikEdgeOfCell I S)).dedup) := by rfl
/-- Package function `criticalLyubeznikCells`: critical Lyubeznik cells from `#𝒢(I)` down to `1`. -/
noncomputable def criticalLyubeznikCells (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) : List (List (TaylorCell I)) :=
  let n := (minimalMonomialGenFinset I).card
  (List.range n).map fun k ↦ criticalCellsAtCard I (lyubeznikMatchingList I S) (n - k)
/-- Definitional unfolding of `criticalLyubeznikCells`. -/
lemma criticalLyubeznikCells_def (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) : criticalLyubeznikCells I S =
      (let n := (minimalMonomialGenFinset I).card; (List.range n).map fun k ↦
        criticalCellsAtCard I (lyubeznikMatchingList I S) (n - k)) := by rfl
/-- Package function `lyubeznikRanks`: free-module ranks in the Lyubeznik resolution. -/
noncomputable def lyubeznikRanks (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) : List ℕ :=
  let n := (minimalMonomialGenFinset I).card
  (List.range (n + 1)).map fun i ↦ (criticalCellsAtCard I (lyubeznikMatchingList I S) i).length
/-- Definitional unfolding of `lyubeznikRanks`. -/
lemma lyubeznikRanks_def (I : Ideal (MvPolynomial V k)) (S : List (minimalMonomialGenFinset I)) :
    lyubeznikRanks I S = (let n := (minimalMonomialGenFinset I).card; (List.range (n + 1)).map
      fun i ↦ (criticalCellsAtCard I (lyubeznikMatchingList I S) i).length) := by rfl
end LyubeznikPackage

/-! ### 4. Trimmed Lyubeznik Package Functions (Section 4.2) -/
section TrimmedPackage
omit hnk in
/-- Finset of all `M`-critical Taylor cells of `I`. -/
noncomputable def criticalCellsFinset (I : Ideal (MvPolynomial V k))
    (M : List (TaylorCell I × TaylorCell I)) : Finset (TaylorCell I) :=
  let _ := Classical.decEq (minimalMonomialGenFinset I)
  Finset.univ.filter fun σ ↦ M.all fun e ↦ decide (σ ≠ e.1 ∧ σ ≠ e.2)
omit hnk in
/-- Definitional unfolding of `criticalCellsFinset`. -/
lemma criticalCellsFinset_def (I : Ideal (MvPolynomial V k))
    (M : List (TaylorCell I × TaylorCell I)) : criticalCellsFinset I M =
      (let _ := Classical.decEq (minimalMonomialGenFinset I)
       Finset.univ.filter fun σ ↦ M.all fun e ↦ decide (σ ≠ e.1 ∧ σ ≠ e.2)) := by rfl
/-- Package function `trimmedMatching`: Barile–Macchia (`S₂`) on critical Lyubeznik (`S₁`). -/
noncomputable def trimmedMatching (I : Ideal (MvPolynomial V k))
    (S₁ S₂ : List (minimalMonomialGenFinset I)) : List (TaylorCell I × TaylorCell I) :=
  bMMatchingOn I S₂ (criticalCellsFinset I (lyubeznikMatchingList I S₁))
/-- Definitional unfolding of `trimmedMatching`. -/
lemma trimmedMatching_def (I : Ideal (MvPolynomial V k))
    (S₁ S₂ : List (minimalMonomialGenFinset I)) : trimmedMatching I S₁ S₂ =
      bMMatchingOn I S₂ (criticalCellsFinset I (lyubeznikMatchingList I S₁)) := by rfl
/-- Package function `criticalTrimmedCells`: critical trimmed Lyubeznik cells (`#𝒢(I)` to `1`). -/
noncomputable def criticalTrimmedCells (I : Ideal (MvPolynomial V k))
    (S₁ S₂ : List (minimalMonomialGenFinset I)) : List (List (TaylorCell I)) :=
  let n := (minimalMonomialGenFinset I).card
  (List.range n).map fun k ↦
    criticalCellsAtCard I (lyubeznikMatchingList I S₁ ++ trimmedMatching I S₁ S₂) (n - k)
/-- Definitional unfolding of `criticalTrimmedCells`. -/
lemma criticalTrimmedCells_def (I : Ideal (MvPolynomial V k))
    (S₁ S₂ : List (minimalMonomialGenFinset I)) : criticalTrimmedCells I S₁ S₂ = (let n :=
      (minimalMonomialGenFinset I).card; (List.range n).map fun k ↦ criticalCellsAtCard I
      (lyubeznikMatchingList I S₁ ++ trimmedMatching I S₁ S₂) (n - k)) := by rfl
/-- Package function `trimmedRanks`: free-module ranks in the trimmed Lyubeznik resolution. -/
noncomputable def trimmedRanks (I : Ideal (MvPolynomial V k))
    (S₁ S₂ : List (minimalMonomialGenFinset I)) : List ℕ :=
  let n := (minimalMonomialGenFinset I).card
  (List.range (n + 1)).map fun i ↦
    (criticalCellsAtCard I (lyubeznikMatchingList I S₁ ++ trimmedMatching I S₁ S₂) i).length
/-- Definitional unfolding of `trimmedRanks`. -/
lemma trimmedRanks_def (I : Ideal (MvPolynomial V k))
    (S₁ S₂ : List (minimalMonomialGenFinset I)) : trimmedRanks I S₁ S₂ = (let n :=
      (minimalMonomialGenFinset I).card; (List.range (n + 1)).map fun i ↦ (criticalCellsAtCard I
      (lyubeznikMatchingList I S₁ ++ trimmedMatching I S₁ S₂) i).length) := by rfl
end TrimmedPackage

/-! ### 5. Exact Equivalence Theorems -/
section Equivalences

private lemma find?_bridge_eq_smallestBridge? {I : Ideal (MvPolynomial V k)}
    (S : List (minimalMonomialGenFinset I)) (hmem : ∀ x, x ∈ S) (σ : TaylorCell I) :
    (let _ := Classical.decEq (minimalMonomialGenFinset I)
     S.find? (fun m ↦ decide (m ∈ cellBridges I σ))) =
      smallestBridge? (linearOrderOfList S hmem) σ := by
  let _ := Classical.decEq (minimalMonomialGenFinset I); let ord := linearOrderOfList S hmem
  cases hfind : S.find? (fun m ↦ decide (m ∈ cellBridges I σ)) with
  | none =>
    rw [list_find?_eq_none_iff S hmem] at hfind
    exact ((smallestBridge?_eq_none_iff ord).mpr (Finset.eq_empty_iff_forall_notMem.mpr hfind)).symm
  | some b =>
    obtain ⟨hb, hmin⟩ := (list_find?_eq_some_iff_min S hmem b).mp hfind
    exact ((smallestBridge?_eq_some_iff ord).mpr ⟨hb, fun u hu ↦
      (linearOrderOfList_le_iff S hmem b u).mpr (hmin u hu)⟩).symm
private lemma bmTopDownListRunOn_invariant (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) (hmem : ∀ x, x ∈ S) (C : Finset (TaylorCell I))
    (k : ℕ) :
    let n := (minimalMonomialGenFinset I).card; let ord := linearOrderOfList S hmem
    let P := bmTopDownPossibleEdgesOn ord (↑C : Set (TaylorCell I))
    (∀ ξ : TaylorCell I, ξ ∈ (bmTopDownListRunOn I S C k).1 ↔
      ξ ∈ C ∧ 3 ≤ ξ.card ∧ ξ.card ≤ n - k ∧ ¬ ∃ σ, (σ, ξ) ∈ P ∧ n + 1 - k ≤ σ.card) ∧
    (∀ (i : ℕ) (σ τ : TaylorCell I), (i, σ, τ) ∈ (bmTopDownListRunOn I S C k).2 ↔
      n + 1 - k ≤ σ.card ∧ (σ, τ) ∈ P ∧ ∃ h : (cellBridges I σ).Nonempty,
        i = @List.idxOf _ (@instBEqOfDecidableEq _ (Classical.decEq _))
          (smallestBridge ord σ h) S) := by
  let _ := Classical.decEq (minimalMonomialGenFinset I)
  let n := (minimalMonomialGenFinset I).card; let ord := linearOrderOfList S hmem
  let P := bmTopDownPossibleEdgesOn ord (↑C : Set (TaylorCell I))
  have hle_n : ∀ σ : TaylorCell I, σ.card ≤ n :=
    fun σ ↦ (Finset.card_le_univ σ).trans_eq (Fintype.card_coe _)
  induction k with
  | zero =>
    refine ⟨fun ξ ↦ ?_, fun i σ τ ↦ ?_⟩
    · dsimp only [bmTopDownListRunOn]; rw [Finset.mem_filter]; have := hle_n ξ
      exact ⟨fun ⟨hC, h3⟩ ↦ ⟨hC, h3, by omega, fun ⟨σ, _⟩ ↦ by have := hle_n σ; omega⟩,
        fun h ↦ ⟨h.1, h.2.1⟩⟩
    · simp only [bmTopDownListRunOn, List.not_mem_nil, false_iff, not_and]
      exact fun _ ↦ by have := hle_n σ; omega
  | succ k ih =>
    obtain ⟨ihPool, ihEdges⟩ := ih; set r := n - k; dsimp only [bmTopDownListRunOn, bmStepLayerOn]
    by_cases hr : 3 ≤ r
    · rw [ite_eq_left hr]; dsimp only
      set newT := ((bmTopDownListRunOn I S C k).1.filter
        (fun σ ↦ σ.card = r)).toList.filterMap fun σ ↦
          match S.find? (fun m ↦ decide (m ∈ cellBridges I σ)) with
          | some b => if σ.erase b ∈ C then some (S.idxOf b, σ, σ.erase b) else none | none => none
      have hnew : ∀ i σ τ, (i, σ, τ) ∈ newT ↔ σ.card = r ∧ (σ, τ) ∈ P ∧
          ∃ h : (cellBridges I σ).Nonempty, i = S.idxOf (smallestBridge ord σ h) := by
        intro i σ τ; rw [List.mem_filterMap]; constructor
        · rintro ⟨σ', hσ', hm⟩
          obtain ⟨hσp, hσc⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hσ')
          rw [find?_bridge_eq_smallestBridge? S hmem σ'] at hm
          by_cases hbr : (cellBridges I σ').Nonempty
          · rw [smallestBridge?_eq_some_of_nonempty ord hbr] at hm; dsimp only at hm
            split_ifs at hm with hτC
            · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj hm
              obtain ⟨hσC, h3, -, hnot⟩ := (ihPool σ).mp hσp
              refine ⟨hσc, (mem_bmTopDownPossibleEdgesOn_iff ord _).mpr ⟨h3,
                (mem_bmCandidateEdges_pair_iff ord).mpr ⟨hσC, hτC, hbr, by
                  dsimp only; rw [erase_congr_dec ord.toDecidableEq]⟩, fun ⟨σ', hσ'⟩ ↦ ?_⟩,
                hbr, rfl⟩
              have := (bmCandidateEdges_adj ord
                ((mem_bmTopDownPossibleEdgesOn_iff ord _).mp hσ').2.1).2
              exact hnot ⟨σ', hσ', by dsimp only at *; omega⟩
          · rw [(smallestBridge?_eq_none_iff ord).mpr
              (Finset.not_nonempty_iff_eq_empty.mp hbr)] at hm; cases hm
        · rintro ⟨hσc, hP, hbr, rfl⟩
          obtain ⟨h3, hcand, hnot⟩ := (mem_bmTopDownPossibleEdgesOn_iff ord _).mp hP
          obtain ⟨hσC, hτC, _, hτeq⟩ := (mem_bmCandidateEdges_pair_iff ord).mp hcand
          have hσp := (ihPool σ).mpr ⟨Finset.mem_coe.mp hσC, h3, by omega,
            fun ⟨σ', hσ', _⟩ ↦ hnot ⟨σ', hσ'⟩⟩
          refine ⟨σ, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hσp, hσc⟩), ?_⟩
          rw [find?_bridge_eq_smallestBridge? S hmem σ, smallestBridge?_eq_some_of_nonempty ord hbr]
          dsimp only; have hτeq' : τ = σ.erase (smallestBridge ord σ hbr) := by
            rw [erase_congr_dec _ ord.toDecidableEq]; exact hτeq
          rw [ite_eq_left (hτeq' ▸ Finset.mem_coe.mp hτC), hτeq']
      refine ⟨fun ξ ↦ ?_, fun i σ τ ↦ ?_⟩
      · rw [Finset.mem_filter, List.mem_toFinset, List.mem_map, ihPool ξ]; constructor
        · rintro ⟨⟨hC, h3, _, hnot1⟩, _, hnot2⟩; refine ⟨hC, h3, by omega, fun ⟨σ, hσP, hge⟩ ↦ ?_⟩
          have hcand := ((mem_bmTopDownPossibleEdgesOn_iff ord _).mp hσP).2.1
          by_cases hσ_eq : σ.card = r
          · obtain ⟨-, -, hbr, -⟩ := (mem_bmCandidateEdges_pair_iff ord).mp hcand
            exact hnot2 ⟨(_, σ, ξ), (hnew _ _ _).mpr ⟨hσ_eq, hσP, hbr, rfl⟩, rfl⟩
          · have := (bmCandidateEdges_adj ord hcand).2; exact hnot1 ⟨σ, hσP, by omega⟩
        · rintro ⟨hC, h3, hle_r1, hnot⟩
          refine ⟨⟨hC, h3, by omega, fun ⟨σ, hσP, hge⟩ ↦ hnot ⟨σ, hσP, by omega⟩⟩, by omega, ?_⟩
          rintro ⟨⟨j, σ, τ⟩, ht, rfl⟩
          obtain ⟨_, hσP, -⟩ := (hnew j σ τ).mp ht; exact hnot ⟨σ, hσP, by omega⟩
      · rw [List.mem_append, ihEdges, hnew]; constructor
        · rintro (⟨_, hP, hbr, hi⟩ | ⟨_, hP, hbr, hi⟩) <;> exact ⟨by omega, hP, hbr, hi⟩
        · rintro ⟨hge, hP, hbr, hi⟩; by_cases hσc : σ.card = r
          · exact Or.inr ⟨hσc, hP, hbr, hi⟩
          · exact Or.inl ⟨by omega, hP, hbr, hi⟩
    · rw [ite_eq_right hr]; refine ⟨fun ξ ↦ ?_, fun i σ τ ↦ ?_⟩
      · rw [ihPool ξ]; exact ⟨fun ⟨_, h3, _⟩ ↦ by omega, fun ⟨_, h3, _⟩ ↦ by omega⟩
      · rw [ihEdges]; refine and_congr_left fun hP ↦ ?_
        have h3 : 3 ≤ σ.card := ((mem_bmTopDownPossibleEdgesOn_iff ord _).mp hP.1).1; omega

/-- Characterization of triples produced by `possibleEdgesWithPositionsOn I S C`. -/
theorem mem_possibleEdgesWithPositionsOn_iff {I : Ideal (MvPolynomial V k)}
    {S : List (minimalMonomialGenFinset I)} (hmem : ∀ x, x ∈ S) (C : Finset (TaylorCell I))
    {i : ℕ} {σ τ : TaylorCell I} :
    (i, σ, τ) ∈ possibleEdgesWithPositionsOn I S C ↔
      (σ, τ) ∈ bmTopDownPossibleEdgesOn (linearOrderOfList S hmem) (↑C : Set (TaylorCell I)) ∧
        ∃ h : (cellBridges I σ).Nonempty,
          i = @List.idxOf _ (@instBEqOfDecidableEq _ (Classical.decEq _))
            (smallestBridge (linearOrderOfList S hmem) σ h) S := by
  rw [possibleEdgesWithPositionsOn_def,
    (bmTopDownListRunOn_invariant I S hmem C ((minimalMonomialGenFinset I).card + 1)).2 i σ τ]
  simp only [Nat.sub_self, Nat.zero_le, true_and]
/-- `possibleEdges I S` matches `bmTopDownPossibleEdges I (linearOrderOfList S hmem)`. -/
theorem mem_possibleEdges_iff_mem_bmTopDownPossibleEdges {I : Ideal (MvPolynomial V k)}
    {S : List (minimalMonomialGenFinset I)} (hmem : ∀ x, x ∈ S) {e : TaylorCell I × TaylorCell I} :
    e ∈ possibleEdges I S ↔ e ∈ bmTopDownPossibleEdges I (linearOrderOfList S hmem) := by
  let _ := Classical.decEq (minimalMonomialGenFinset I)
  rw [possibleEdges_def, possibleEdgesWithPositions_def, List.mem_map, bmTopDownPossibleEdges_def]
  constructor
  · rintro ⟨⟨i, σ, τ⟩, ht, rfl⟩
    simpa only [Finset.coe_univ] using
      ((mem_possibleEdgesWithPositionsOn_iff hmem Finset.univ).mp ht).1
  · intro he
    have he' : (e.1, e.2) ∈ bmTopDownPossibleEdgesOn (linearOrderOfList S hmem)
        (↑(Finset.univ : Finset (TaylorCell I)) : Set (TaylorCell I)) := by
      simpa only [Finset.coe_univ] using he
    obtain ⟨-, -, hbr, -⟩ := (mem_bmCandidateEdges_iff (linearOrderOfList S hmem)).mp
      ((mem_bmTopDownPossibleEdgesOn_iff _ _).mp he').2.1
    exact ⟨(_, e.1, e.2),
      (mem_possibleEdgesWithPositionsOn_iff hmem Finset.univ).mpr ⟨he', hbr, rfl⟩, rfl⟩
/-- `bMMatchingOn I S C` matches `bmStep3Filter` on `bmTopDownPossibleEdgesOn`. -/
theorem mem_bMMatchingOn_iff_mem_bmStep3Filter {I : Ideal (MvPolynomial V k)}
    {S : List (minimalMonomialGenFinset I)} (hmem : ∀ x, x ∈ S) (C : Finset (TaylorCell I))
    {e : TaylorCell I × TaylorCell I} :
    e ∈ bMMatchingOn I S C ↔ e ∈ bmStep3Filter (linearOrderOfList S hmem)
      (bmTopDownPossibleEdgesOn (linearOrderOfList S hmem) (↑C : Set (TaylorCell I))) := by
  let _ := Classical.decEq (minimalMonomialGenFinset I); let ord := linearOrderOfList S hmem
  rw [bMMatchingOn_def, List.mem_map, mem_bmStep3Filter_iff]; constructor
  · rintro ⟨⟨i, σ, τ⟩, hfilt, rfl⟩
    obtain ⟨hmem_p, hall⟩ := List.mem_filter.mp hfilt; rw [List.all_eq_true] at hall
    obtain ⟨he_P, hbr, rfl⟩ := (mem_possibleEdgesWithPositionsOn_iff hmem C).mp hmem_p
    refine ⟨he_P, hbr, fun σ' hbr' hσ'_P ↦ (linearOrderOfList_le_iff S hmem _ _).mpr ?_⟩
    have hq := hall (S.idxOf (smallestBridge ord σ' hbr'), σ', τ)
      ((mem_possibleEdgesWithPositionsOn_iff hmem C).mpr ⟨hσ'_P, hbr', rfl⟩)
    dsimp only at hq; rwa [ite_eq_left rfl, decide_eq_true_eq] at hq
  · rintro ⟨he_P, hbr, hmin⟩
    refine ⟨(_, e.1, e.2), List.mem_filter.mpr ⟨(mem_possibleEdgesWithPositionsOn_iff hmem C).mpr
      ⟨he_P, hbr, rfl⟩, List.all_eq_true.mpr fun ⟨j, σ', τ'⟩ hq ↦ ?_⟩, rfl⟩
    dsimp only; split_ifs with hτ
    · subst hτ; obtain ⟨hσ'_P, hbr', rfl⟩ := (mem_possibleEdgesWithPositionsOn_iff hmem C).mp hq
      exact decide_eq_true ((linearOrderOfList_le_iff S hmem _ _).mp (hmin hbr' hσ'_P))
    · rfl
/-- For `I ≠ ⊤`, `bMMatching I S` coincides with `barileMacchiaMatching`. -/
theorem mem_bMMatching_iff_mem_barileMacchiaMatching {I : Ideal (MvPolynomial V k)} (hItop : I ≠ ⊤)
    {S : List (minimalMonomialGenFinset I)} (hmem : ∀ x, x ∈ S) {e : TaylorCell I × TaylorCell I} :
    e ∈ bMMatching I S ↔ e ∈ barileMacchiaMatching I (linearOrderOfList S hmem) := by
  rw [bMMatching_def, mem_bMMatchingOn_iff_mem_bmStep3Filter hmem Finset.univ]
  simp only [Finset.coe_univ, ← bmTopDownPossibleEdges_def,
    bmStep3Filter_bmTopDownPossibleEdges hItop]
private lemma mem_possibleEdges_of_mem_bMMatching {I : Ideal (MvPolynomial V k)}
    {S : List (minimalMonomialGenFinset I)} {e : TaylorCell I × TaylorCell I}
    (he : e ∈ bMMatching I S) : e ∈ possibleEdges I S := by
  rw [bMMatching_def, bMMatchingOn_def, List.mem_map] at he; obtain ⟨p, hp, rfl⟩ := he
  rw [possibleEdges_def, possibleEdgesWithPositions_def, List.mem_map]
  exact ⟨p, (List.mem_filter.mp hp).1, rfl⟩
/-- For `I ≠ ⊤`, `isBridgeFriendlyOrderList I S = true` iff `IsBridgeFriendlyOrder`. -/
theorem isBridgeFriendlyOrderList_eq_true_iff {I : Ideal (MvPolynomial V k)} (hItop : I ≠ ⊤)
    {S : List (minimalMonomialGenFinset I)} (hmem : ∀ x, x ∈ S) :
    isBridgeFriendlyOrderList I S = true ↔ IsBridgeFriendlyOrder I (linearOrderOfList S hmem) := by
  rw [isBridgeFriendlyOrderList_def, List.all_eq_true,
    isBridgeFriendlyOrder_iff_barileMacchiaMatching_eq_bmTopDownPossibleEdges hItop]
  simp only [decide_eq_true_eq]; constructor
  · intro h; ext e
    rw [← mem_bMMatching_iff_mem_barileMacchiaMatching hItop hmem,
      ← mem_possibleEdges_iff_mem_bmTopDownPossibleEdges hmem]
    exact ⟨mem_possibleEdges_of_mem_bMMatching, fun hp ↦ h e hp⟩
  · intro hEq e heP
    rw [mem_possibleEdges_iff_mem_bmTopDownPossibleEdges hmem, ← hEq,
      ← mem_bMMatching_iff_mem_barileMacchiaMatching hItop hmem] at heP; exact heP
/-- For `I ≠ ⊤`, `bridgeFriendlyList I ≠ []` iff `IsBridgeFriendly I`. -/
theorem bridgeFriendlyList_ne_nil_iff {I : Ideal (MvPolynomial V k)} (hItop : I ≠ ⊤) :
    bridgeFriendlyList I ≠ [] ↔ IsBridgeFriendly I := by
  let _ := Classical.decEq (minimalMonomialGenFinset I)
  let S₀ := (Finset.univ : Finset (minimalMonomialGenFinset I)).toList
  constructor
  · intro hne; obtain ⟨⟨S, M⟩, hmem_bf⟩ := List.exists_mem_of_ne_nil _ hne
    rw [bridgeFriendlyList_def, List.mem_map] at hmem_bf
    obtain ⟨S', hS'_filt, -⟩ := hmem_bf; obtain ⟨hS'_perm, hS'_bf⟩ := List.mem_filter.mp hS'_filt
    have hmemS' : ∀ x, x ∈ S' := fun x ↦
      (List.mem_permutations.mp hS'_perm).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ x))
    exact ⟨linearOrderOfList S' hmemS',
      (isBridgeFriendlyOrderList_eq_true_iff hItop hmemS').mp hS'_bf⟩
  · rintro ⟨ord, hBF⟩
    let _ := ord; let S := (Finset.univ : Finset (minimalMonomialGenFinset I)).sort (· ≤ ·)
    have hmemS : ∀ x, x ∈ S := fun x ↦ (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ x)
    have hperm : S.Perm S₀ := (List.perm_ext_iff_of_nodup (Finset.sort_nodup Finset.univ (· ≤ ·))
      (Finset.nodup_toList Finset.univ)).mpr fun a ↦
        ⟨fun _ ↦ Finset.mem_toList.mpr (Finset.mem_univ a), fun _ ↦ hmemS a⟩
    have hbf_S : isBridgeFriendlyOrderList I S = true := by
      rwa [isBridgeFriendlyOrderList_eq_true_iff hItop hmemS, linearOrderOfList_finsetSort_eq ord]
    exact List.ne_nil_of_mem (a := (S, bMMatching I S)) (by
      rw [bridgeFriendlyList_def, List.mem_map]
      exact ⟨S, List.mem_filter.mpr ⟨List.mem_permutations.mpr hperm, hbf_S⟩, rfl⟩)
omit hnk in
private lemma mem_criticalCellsAtCard_iff {I : Ideal (MvPolynomial V k)}
    {M : List (TaylorCell I × TaylorCell I)} {A : Set (TaylorCell I × TaylorCell I)}
    (hM : ∀ e, e ∈ M ↔ e ∈ A) {r : ℕ} {σ : TaylorCell I} :
    σ ∈ criticalCellsAtCard I M r ↔ σ.card = r ∧ IsCriticalCell A σ := by
  let _ := Classical.decEq (minimalMonomialGenFinset I)
  rw [criticalCellsAtCard_def, Finset.mem_toList, Finset.mem_filter, List.all_eq_true,
    isCriticalCell_iff]; simp only [Finset.mem_univ, true_and, decide_eq_true_eq]
  exact and_congr_right fun _ ↦ ⟨fun h e he ↦ h e ((hM e).mpr he), fun h e he ↦ h e ((hM e).mp he)⟩
omit hnk in
private lemma length_criticalCellsAtCard_eq_morseRank {I : Ideal (MvPolynomial V k)}
    {M : List (TaylorCell I × TaylorCell I)} {A : Set (TaylorCell I × TaylorCell I)}
    (hM : ∀ e, e ∈ M ↔ e ∈ A) (r : ℕ) : (criticalCellsAtCard I M r).length = morseRank I A r := by
  rw [criticalCellsAtCard_def, Finset.length_toList, morseRank_def]; congr 1; ext σ
  rw [← Finset.mem_toList, ← criticalCellsAtCard_def, mem_criticalCellsAtCard_iff hM,
    mem_criticalCellsOfCard_iff]

/-- Length of `criticalBMCells I S` equals `#𝒢(I)`. -/
theorem length_criticalBMCells (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) : (criticalBMCells I S).length =
      (minimalMonomialGenFinset I).card := by rw [criticalBMCells_def]; simp
/-- For `I ≠ ⊤`, `(criticalBMCells I S)[j]` lists critical cells of card `#𝒢(I) - j`. -/
theorem mem_criticalBMCells_iff {I : Ideal (MvPolynomial V k)} (hItop : I ≠ ⊤)
    {S : List (minimalMonomialGenFinset I)} (hmem : ∀ x, x ∈ S)
    {j : ℕ} (hj : j < (criticalBMCells I S).length) {σ : TaylorCell I} :
    σ ∈ (criticalBMCells I S)[j]'hj ↔ σ.card = (minimalMonomialGenFinset I).card - j ∧
      IsCriticalCell (barileMacchiaMatching I (linearOrderOfList S hmem)) σ := by
  simp only [criticalBMCells_def, List.getElem_map, List.getElem_range]
  exact mem_criticalCellsAtCard_iff
    (fun _ ↦ mem_bMMatching_iff_mem_barileMacchiaMatching hItop hmem)
/-- Length of `bMRanks I S` equals `#𝒢(I) + 1`. -/
theorem length_bMRanks (I : Ideal (MvPolynomial V k)) (S : List (minimalMonomialGenFinset I)) :
    (bMRanks I S).length = (minimalMonomialGenFinset I).card + 1 := by rw [bMRanks_def]; simp
/-- For `I ≠ ⊤`, `(bMRanks I S)[i]` equals `morseRank` of `barileMacchiaMatching`. -/
theorem bMRanks_getElem {I : Ideal (MvPolynomial V k)} (hItop : I ≠ ⊤)
    {S : List (minimalMonomialGenFinset I)} (hmem : ∀ x, x ∈ S)
    {i : ℕ} (hi : i < (bMRanks I S).length) :
    (bMRanks I S)[i]'hi = morseRank I (barileMacchiaMatching I (linearOrderOfList S hmem)) i := by
  simp only [bMRanks_def, List.getElem_map, List.getElem_range]
  exact length_criticalCellsAtCard_eq_morseRank
    (fun _ ↦ mem_bMMatching_iff_mem_barileMacchiaMatching hItop hmem) i
omit hnk in
private lemma desc_filter_eq_lyubeznikDescList {I : Ideal (MvPolynomial V k)}
    {S : List (minimalMonomialGenFinset I)} (hnd : S.Nodup) (hmem : ∀ x, x ∈ S)
    (σ : TaylorCell I) : (let _ := Classical.decEq (minimalMonomialGenFinset I)
      S.reverse.filter (fun m ↦ decide (m ∈ σ))) =
      lyubeznikDescList (linearOrderOfList S hmem) σ := by
  let _ := Classical.decEq (minimalMonomialGenFinset I); let ord := linearOrderOfList S hmem
  have hp_S : S.Pairwise (fun a b ↦ @LT.lt _ ord.toLT a b) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    rw [linearOrderOfList_lt_iff, ← idxOf_eq_classical S S[i], ← idxOf_eq_classical S S[j],
      hnd.idxOf_getElem i hi, hnd.idxOf_getElem j hj]; exact hij
  have hperm : (S.reverse.filter (fun m ↦ decide (m ∈ σ))).Perm (lyubeznikDescList ord σ) := by
    rw [List.perm_ext_iff_of_nodup (List.Nodup.filter _ (List.nodup_reverse.mpr hnd))
      (lyubeznikDescList_nodup ord σ)]
    intro a; rw [List.mem_filter, List.mem_reverse, mem_lyubeznikDescList_iff, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun ha ↦ ⟨hmem a, ha⟩⟩
  let _ := ord
  exact hperm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ False.elim (lt_asymm hab hba))
    (hp_S.reverse.filter _) (pairwise_lyubeznikDescList ord σ)
private lemma lyubeznikEdgeOfCell_eq_some_iff {I : Ideal (MvPolynomial V k)}
    {S : List (minimalMonomialGenFinset I)} (hnd : S.Nodup) (hmem : ∀ x, x ∈ S)
    (σ : TaylorCell I) (e : TaylorCell I × TaylorCell I) : lyubeznikEdgeOfCell I S σ = some e ↔
      ∃ h : lyubeznikV (linearOrderOfList S hmem) σ ≠ ⊥,
        let _ := (linearOrderOfList S hmem).toDecidableEq
        e = (insert (lyubeznikMinGen (linearOrderOfList S hmem) σ h) σ,
          σ.erase (lyubeznikMinGen (linearOrderOfList S hmem) σ h)) := by
  let _ := Classical.decEq (minimalMonomialGenFinset I); let ord := linearOrderOfList S hmem
  rw [lyubeznikEdgeOfCell_def]; dsimp only
  set desc := S.reverse.filter fun m ↦ decide (m ∈ σ)
  have hdesc : desc = lyubeznikDescList ord σ := desc_filter_eq_lyubeznikDescList hnd hmem σ
  set validIdx := (List.range desc.length).filter fun i ↦ match desc[i]? with
    | none => false
    | some p => S.any fun m ↦ @decide (S.idxOf m < S.idxOf p ∧ (m.1 : MvPolynomial V k) ∣
        cellLcm (desc.take (i + 1)).toFinset) (Classical.propDecidable _)
  have hp_valid : validIdx.Pairwise (· < ·) := (List.sortedLT_range desc.length).pairwise.filter _
  have hvalid_iff : ∀ i : ℕ, i ∈ validIdx ↔ i + 1 ∈ lyubeznikIndexSet ord σ := by
    intro i; rw [List.mem_filter, List.mem_range, mem_lyubeznikIndexSet_iff]; constructor
    · rintro ⟨hi_len, hi_m⟩; rw [List.getElem?_eq_getElem hi_len] at hi_m; dsimp only at hi_m
      rw [List.any_eq_true] at hi_m; obtain ⟨m, -, hm_dec⟩ := hi_m
      obtain ⟨hm_lt, hm_dvd⟩ := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hm_dec
      refine ⟨⟨Nat.le_add_left 1 i, by rwa [← lyubeznikDescList_length ord σ, ← hdesc]⟩,
        by simpa only [Nat.add_sub_cancel, ← hdesc] using hi_len, m, ?_, ?_⟩
      · rw [linearOrderOfList_lt_iff]; simpa only [Nat.add_sub_cancel, hdesc] using hm_lt
      · simpa only [lyubeznikPrefix_def, toFinset_congr_dec _ ord.toDecidableEq, hdesc] using hm_dvd
    · rintro ⟨⟨_, hi_le⟩, _, m, hm_lt, hm_dvd⟩
      have hi_len : i < desc.length := by rw [hdesc, lyubeznikDescList_length]; omega
      refine ⟨hi_len, ?_⟩; rw [List.getElem?_eq_getElem hi_len]; dsimp only; rw [List.any_eq_true]
      refine ⟨m, hmem m, @decide_eq_true _ (Classical.propDecidable _) ⟨?_, ?_⟩⟩
      · rw [← linearOrderOfList_lt_iff S hmem]; simpa only [Nat.add_sub_cancel, ← hdesc] using hm_lt
      · rw [lyubeznikPrefix_def, ← hdesc] at hm_dvd; rwa [toFinset_congr_dec _ ord.toDecidableEq]
  have hlast_iff : ∀ i : ℕ,
      validIdx.getLast? = some i ↔ lyubeznikV ord σ = ((i + 1 : ℕ) : WithBot ℕ) := by
    intro i; rw [getLast?_eq_some_iff_max_of_pairwise hp_valid, lyubeznikV_eq_coe_iff]
    simp only [hvalid_iff]; constructor
    · rintro ⟨hi, hmax⟩; refine ⟨hi, fun r hr ↦ ?_⟩
      obtain ⟨⟨hr1, -⟩, -⟩ := (mem_lyubeznikIndexSet_iff ord σ).mp hr
      have hle := hmax (r - 1) (by rwa [Nat.sub_add_cancel hr1]); omega
    · rintro ⟨hi, hmax⟩; exact ⟨hi, fun j hj ↦ Nat.add_le_add_iff_right.mp (hmax (j + 1) hj)⟩
  change (match validIdx.getLast? with
    | none => none
    | some i => match S.find? fun m ↦ @decide ((m.1 : MvPolynomial V k) ∣
        cellLcm (desc.take (i + 1)).toFinset) (Classical.propDecidable _) with
      | none => none | some m => some (insert m σ, σ.erase m)) = some e ↔ _
  cases hgl : validIdx.getLast? with
  | none =>
    simp only [reduceCtorEq, false_iff, not_exists]; intro hne
    have hidx : lyubeznikVNat ord σ - 1 ∈ validIdx := (hvalid_iff _).mpr (by
      rw [Nat.sub_add_cancel (one_le_lyubeznikVNat ord σ hne)]
      exact lyubeznikVNat_mem_lyubeznikIndexSet ord σ hne)
    rw [List.getLast?_eq_none_iff.mp hgl] at hidx; exact False.elim (List.not_mem_nil hidx)
  | some i =>
    dsimp only; have hv_eq : lyubeznikV ord σ = ((i + 1 : ℕ) : WithBot ℕ) := (hlast_iff i).mp hgl
    have hv_ne : lyubeznikV ord σ ≠ ⊥ := hv_eq ▸ WithBot.coe_ne_bot
    have hpref : (desc.take (i + 1)).toFinset = lyubeznikPrefix ord σ (lyubeznikVNat ord σ) := by
      rw [lyubeznikPrefix_def, toFinset_congr_dec _ ord.toDecidableEq,
        lyubeznikVNat_eq_of_lyubeznikV_eq_coe ord hv_eq, hdesc]
    rw [hpref]
    have hfind : S.find? (fun m ↦ @decide ((m.1 : MvPolynomial V k) ∣
        cellLcm (lyubeznikPrefix ord σ (lyubeznikVNat ord σ))) (Classical.propDecidable _)) =
        some (lyubeznikMinGen ord σ hv_ne) := by
      let _ := Classical.decPred fun m : minimalMonomialGenFinset I ↦
        (m.1 : MvPolynomial V k) ∣ cellLcm (lyubeznikPrefix ord σ (lyubeznikVNat ord σ))
      rw [list_find?_eq_some_iff_min S hmem]
      exact ⟨lyubeznikMinGen_dvd_prefix ord σ hv_ne, fun u hu ↦
        (linearOrderOfList_le_iff S hmem _ _).mp (lyubeznikMinGen_le_of_dvd_prefix ord σ hv_ne hu)⟩
    rw [hfind]; dsimp only; rw [Option.some.injEq, insert_congr_dec _ ord.toDecidableEq,
      erase_congr_dec _ ord.toDecidableEq]
    exact ⟨fun h ↦ ⟨hv_ne, h.symm⟩, fun ⟨_, h⟩ ↦ h.symm⟩

/-- For `S.Nodup`, `lyubeznikMatchingList I S` matches `lyubeznikMatching I`. -/
theorem mem_lyubeznikMatchingList_iff_mem_lyubeznikMatching {I : Ideal (MvPolynomial V k)}
    {S : List (minimalMonomialGenFinset I)} (hnd : S.Nodup) (hmem : ∀ x, x ∈ S)
    {e : TaylorCell I × TaylorCell I} :
    e ∈ lyubeznikMatchingList I S ↔ e ∈ lyubeznikMatching I (linearOrderOfList S hmem) := by
  let _ := Classical.decEq (minimalMonomialGenFinset I)
  rw [lyubeznikMatchingList_def, List.mem_dedup, List.mem_filterMap, mem_lyubeznikMatching_iff]
  simp only [Finset.mem_toList, Finset.mem_univ, true_and, lyubeznikEdgeOfCell_eq_some_iff hnd hmem]
/-- Length of `criticalLyubeznikCells I S` equals `#𝒢(I)`. -/
theorem length_criticalLyubeznikCells (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) : (criticalLyubeznikCells I S).length =
      (minimalMonomialGenFinset I).card := by rw [criticalLyubeznikCells_def]; simp
/-- Entry `j` of `criticalLyubeznikCells I S` lists critical cells of card `#𝒢(I) - j`. -/
theorem mem_criticalLyubeznikCells_iff {I : Ideal (MvPolynomial V k)}
    {S : List (minimalMonomialGenFinset I)} (hnd : S.Nodup) (hmem : ∀ x, x ∈ S)
    {j : ℕ} (hj : j < (criticalLyubeznikCells I S).length) {σ : TaylorCell I} :
    σ ∈ (criticalLyubeznikCells I S)[j]'hj ↔ σ.card = (minimalMonomialGenFinset I).card - j ∧
      IsCriticalCell (lyubeznikMatching I (linearOrderOfList S hmem)) σ := by
  simp only [criticalLyubeznikCells_def, List.getElem_map, List.getElem_range]
  exact mem_criticalCellsAtCard_iff
    (fun _ ↦ mem_lyubeznikMatchingList_iff_mem_lyubeznikMatching hnd hmem)
/-- Length of `lyubeznikRanks I S` equals `#𝒢(I) + 1`. -/
theorem length_lyubeznikRanks (I : Ideal (MvPolynomial V k))
    (S : List (minimalMonomialGenFinset I)) : (lyubeznikRanks I S).length =
      (minimalMonomialGenFinset I).card + 1 := by rw [lyubeznikRanks_def]; simp
/-- Entry `i` of `lyubeznikRanks I S` equals `morseRank` of `lyubeznikMatching`. -/
theorem lyubeznikRanks_getElem {I : Ideal (MvPolynomial V k)}
    {S : List (minimalMonomialGenFinset I)} (hnd : S.Nodup) (hmem : ∀ x, x ∈ S)
    {i : ℕ} (hi : i < (lyubeznikRanks I S).length) : (lyubeznikRanks I S)[i]'hi =
      morseRank I (lyubeznikMatching I (linearOrderOfList S hmem)) i := by
  simp only [lyubeznikRanks_def, List.getElem_map, List.getElem_range]
  exact length_criticalCellsAtCard_eq_morseRank
    (fun _ ↦ mem_lyubeznikMatchingList_iff_mem_lyubeznikMatching hnd hmem) i
private lemma coe_criticalCellsFinset_lyubeznik {I : Ideal (MvPolynomial V k)}
    {S : List (minimalMonomialGenFinset I)} (hnd : S.Nodup) (hmem : ∀ x, x ∈ S) :
    (↑(criticalCellsFinset I (lyubeznikMatchingList I S)) : Set (TaylorCell I)) =
      {σ : TaylorCell I | IsCriticalCell (lyubeznikMatching I (linearOrderOfList S hmem)) σ} := by
  let _ := Classical.decEq (minimalMonomialGenFinset I)
  ext σ; rw [Finset.mem_coe, criticalCellsFinset_def, Finset.mem_filter, List.all_eq_true]
  simp only [Finset.mem_univ, true_and, decide_eq_true_eq, Set.mem_ofPred_eq, isCriticalCell_iff]
  exact ⟨fun h e he ↦ h e ((mem_lyubeznikMatchingList_iff_mem_lyubeznikMatching hnd hmem).mpr he),
    fun h e he ↦ h e ((mem_lyubeznikMatchingList_iff_mem_lyubeznikMatching hnd hmem).mp he)⟩

/-- For `I ≠ ⊤`, `trimmedMatching I S₁ S₂` matches `trimmedLyubeznikSubmatching`. -/
theorem mem_trimmedMatching_iff_mem_trimmedLyubeznikSubmatching {I : Ideal (MvPolynomial V k)}
    (hItop : I ≠ ⊤) {S₁ S₂ : List (minimalMonomialGenFinset I)}
    (hnd₁ : S₁.Nodup) (hmem₁ : ∀ x, x ∈ S₁) (hmem₂ : ∀ x, x ∈ S₂)
    {e : TaylorCell I × TaylorCell I} : e ∈ trimmedMatching I S₁ S₂ ↔
      e ∈ trimmedLyubeznikSubmatching I (linearOrderOfList S₁ hmem₁)
        (linearOrderOfList S₂ hmem₂) := by
  let ord₁ := linearOrderOfList S₁ hmem₁; let ord₂ := linearOrderOfList S₂ hmem₂
  let C : Set (TaylorCell I) := {σ | IsCriticalCell (lyubeznikMatching I ord₁) σ}
  have hC : IsDownwardClosedCells C := fun _ _ hσ hτσ ↦ isCriticalCell_lyubeznikMatching_mono hσ hτσ
  rw [trimmedMatching_def, mem_bMMatchingOn_iff_mem_bmStep3Filter hmem₂,
    coe_criticalCellsFinset_lyubeznik hnd₁ hmem₁]
  change e ∈ bmStep3Filter ord₂ (bmTopDownPossibleEdgesOn ord₂ C) ↔
    e ∈ trimmedLyubeznikSubmatching I ord₁ ord₂
  rw [bmStep3Filter_bmTopDownPossibleEdgesOn ord₂ hC, trimmedLyubeznikSubmatching_def,
    barileMacchiaMatchingOn_eq_bmStep2Edges_of_isDownwardClosedCells ord₂ hC]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, three_le_card_of_cellBridges_nonempty hItop ?_⟩⟩
  exact ((mem_bmCandidateEdges_iff ord₂).mp h.1).2.2.1
private lemma mem_append_lyubeznik_trimmed_iff {I : Ideal (MvPolynomial V k)} (hItop : I ≠ ⊤)
    {S₁ S₂ : List (minimalMonomialGenFinset I)} (hnd₁ : S₁.Nodup) (hmem₁ : ∀ x, x ∈ S₁)
    (hmem₂ : ∀ x, x ∈ S₂) (e : TaylorCell I × TaylorCell I) :
    e ∈ lyubeznikMatchingList I S₁ ++ trimmedMatching I S₁ S₂ ↔ e ∈ trimmedLyubeznikMatching I
      (linearOrderOfList S₁ hmem₁) (linearOrderOfList S₂ hmem₂) := by
  rw [List.mem_append, trimmedLyubeznikMatching_def, Set.mem_union,
    mem_lyubeznikMatchingList_iff_mem_lyubeznikMatching hnd₁ hmem₁,
    mem_trimmedMatching_iff_mem_trimmedLyubeznikSubmatching hItop hnd₁ hmem₁ hmem₂]
/-- Length of `criticalTrimmedCells I S₁ S₂` equals `#𝒢(I)`. -/
theorem length_criticalTrimmedCells (I : Ideal (MvPolynomial V k))
    (S₁ S₂ : List (minimalMonomialGenFinset I)) : (criticalTrimmedCells I S₁ S₂).length =
      (minimalMonomialGenFinset I).card := by rw [criticalTrimmedCells_def]; simp
/-- For `I ≠ ⊤`, `(criticalTrimmedCells I S₁ S₂)[j]` lists critical cells of card `#𝒢(I) - j`. -/
theorem mem_criticalTrimmedCells_iff_isCriticalCell_trimmedLyubeznikMatching
    {I : Ideal (MvPolynomial V k)} (hItop : I ≠ ⊤) {S₁ S₂ : List (minimalMonomialGenFinset I)}
    (hnd₁ : S₁.Nodup) (hmem₁ : ∀ x, x ∈ S₁) (hmem₂ : ∀ x, x ∈ S₂)
    {j : ℕ} (hj : j < (criticalTrimmedCells I S₁ S₂).length) {σ : TaylorCell I} :
    σ ∈ (criticalTrimmedCells I S₁ S₂)[j]'hj ↔ σ.card = (minimalMonomialGenFinset I).card - j ∧
      IsCriticalCell (trimmedLyubeznikMatching I (linearOrderOfList S₁ hmem₁)
        (linearOrderOfList S₂ hmem₂)) σ := by
  simp only [criticalTrimmedCells_def, List.getElem_map, List.getElem_range]
  exact mem_criticalCellsAtCard_iff (mem_append_lyubeznik_trimmed_iff hItop hnd₁ hmem₁ hmem₂)
/-- Length of `trimmedRanks I S₁ S₂` equals `#𝒢(I) + 1`. -/
theorem length_trimmedRanks (I : Ideal (MvPolynomial V k))
    (S₁ S₂ : List (minimalMonomialGenFinset I)) : (trimmedRanks I S₁ S₂).length =
      (minimalMonomialGenFinset I).card + 1 := by rw [trimmedRanks_def]; simp
/-- For `I ≠ ⊤`, `(trimmedRanks I S₁ S₂)[i]` equals `morseRank` of `trimmedLyubeznikMatching`. -/
theorem trimmedRanks_getElem {I : Ideal (MvPolynomial V k)} (hItop : I ≠ ⊤)
    {S₁ S₂ : List (minimalMonomialGenFinset I)} (hnd₁ : S₁.Nodup) (hmem₁ : ∀ x, x ∈ S₁)
    (hmem₂ : ∀ x, x ∈ S₂) {i : ℕ} (hi : i < (trimmedRanks I S₁ S₂).length) :
    (trimmedRanks I S₁ S₂)[i]'hi = morseRank I (trimmedLyubeznikMatching I
      (linearOrderOfList S₁ hmem₁) (linearOrderOfList S₂ hmem₂)) i := by
  simp only [trimmedRanks_def, List.getElem_map, List.getElem_range]
  exact length_criticalCellsAtCard_eq_morseRank
    (mem_append_lyubeznik_trimmed_iff hItop hnd₁ hmem₁ hmem₂) i
end Equivalences
end PackageScope
end Papers.arxiv_2307_03633
