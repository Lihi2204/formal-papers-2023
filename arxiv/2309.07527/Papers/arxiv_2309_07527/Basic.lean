module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Bhowmick, Ben Lund, Oliver
   Roche-Newton, "Large Convex sets in Difference sets", arXiv:2309.07527,
   https://arxiv.org/abs/2309.07527. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ConvexFinset

/-!
# Basic Definitions, Extremal Quantities, Weak Convexity, and Gluing

Foundational definitions and structural lemmas for convex subsets of difference sets,
restricted matching difference and sum sets, weak additive convexity, 4-term consecutive
arithmetic progression avoidance, order-convex subsegments, and Ruzsa–Zhelezov gluing.

## Main declarations

* `Papers.arxiv_2309_07527.maxAddConvexCard`, `Papers.arxiv_2309_07527.maxAddConvexCard_def`,
  `Papers.arxiv_2309_07527.card_le_maxAddConvexCard`,
  `Papers.arxiv_2309_07527.exists_subset_isAddConvex_card_eq_maxAddConvexCard`,
  `Papers.arxiv_2309_07527.maxAddConvexCard_le_iff`,
  `Papers.arxiv_2309_07527.maxAddConvexCard_mono`, `Papers.arxiv_2309_07527.maxAddConvexCard_empty`,
  `Papers.arxiv_2309_07527.maxAddConvexCard_le_card`,
  `Papers.arxiv_2309_07527.maxAddConvexCard_eq_card_of_isAddConvex`,
  `Papers.arxiv_2309_07527.IsAddConvex.card_le_maxAddConvexCard_sub`,
  `Papers.arxiv_2309_07527.maxAddConvexCard_sq_sub_le`.
* `Papers.arxiv_2309_07527.IsPairMatching`, `Papers.arxiv_2309_07527.isPairMatching_def`,
  `Papers.arxiv_2309_07527.isPairMatching_iff`, `Papers.arxiv_2309_07527.isPairMatching_empty`,
  `Papers.arxiv_2309_07527.IsPairMatching.subset`,
  `Papers.arxiv_2309_07527.IsPairMatching.injOn_fst`,
  `Papers.arxiv_2309_07527.IsPairMatching.injOn_snd`,
  `Papers.arxiv_2309_07527.IsPairMatching.card_le_half`,
  `Papers.arxiv_2309_07527.IsPosPairMatching`,
  `Papers.arxiv_2309_07527.isPosPairMatching_def`, `Papers.arxiv_2309_07527.isPosPairMatching_iff`,
  `Papers.arxiv_2309_07527.isPosPairMatching_empty`,
  `Papers.arxiv_2309_07527.IsPosPairMatching.isPairMatching`,
  `Papers.arxiv_2309_07527.IsPosPairMatching.subset`, `Papers.arxiv_2309_07527.matchingDiff`,
  `Papers.arxiv_2309_07527.matchingDiff_def`, `Papers.arxiv_2309_07527.mem_matchingDiff_iff`,
  `Papers.arxiv_2309_07527.matchingDiff_empty`, `Papers.arxiv_2309_07527.matchingDiff_subset_sub`,
  `Papers.arxiv_2309_07527.card_matchingDiff_le`, `Papers.arxiv_2309_07527.matchingSum`,
  `Papers.arxiv_2309_07527.matchingSum_def`, `Papers.arxiv_2309_07527.mem_matchingSum_iff`,
  `Papers.arxiv_2309_07527.matchingSum_empty`, `Papers.arxiv_2309_07527.matchingSum_subset_add`,
  `Papers.arxiv_2309_07527.card_matchingSum_le`, `Papers.arxiv_2309_07527.maxMatchingConvexCard`,
  `Papers.arxiv_2309_07527.maxMatchingConvexCard_def`,
  `Papers.arxiv_2309_07527.card_le_maxMatchingConvexCard`,
  `Papers.arxiv_2309_07527.exists_isPairMatching_card_eq_maxMatchingConvexCard`,
  `Papers.arxiv_2309_07527.maxPosMatchingConvexCard`,
  `Papers.arxiv_2309_07527.maxPosMatchingConvexCard_def`,
  `Papers.arxiv_2309_07527.card_le_maxPosMatchingConvexCard`,
  `Papers.arxiv_2309_07527.exists_isPosPairMatching_card_eq_maxPosMatchingConvexCard`,
  `Papers.arxiv_2309_07527.maxPosMatchingConvexCard_le_maxMatchingConvexCard`.
* `Papers.arxiv_2309_07527.IsWeaklyAddConvex`, `Papers.arxiv_2309_07527.isWeaklyAddConvex_def`,
  `Papers.arxiv_2309_07527.isWeaklyAddConvex_iff`,
  `Papers.arxiv_2309_07527.IsAddConvex.isWeaklyAddConvex`,
  `Papers.arxiv_2309_07527.isWeaklyAddConvex_of_card_le_two`,
  `Papers.arxiv_2309_07527.isWeaklyAddConvex_empty`,
  `Papers.arxiv_2309_07527.isWeaklyAddConvex_singleton`,
  `Papers.arxiv_2309_07527.isWeaklyAddConvex_pair`,
  `Papers.arxiv_2309_07527.isWeaklyAddConvex_iff_le`, `Papers.arxiv_2309_07527.HasFourConsecAP`,
  `Papers.arxiv_2309_07527.hasFourConsecAP_def`, `Papers.arxiv_2309_07527.hasFourConsecAP_iff`,
  `Papers.arxiv_2309_07527.IsWeaklyAddConvex.card_sq_le_of_not_hasFourConsecAP`,
  `Papers.arxiv_2309_07527.IsWeaklyAddConvex.card_le_two_mul_sqrt_add_two`.
* `Papers.arxiv_2309_07527.IsAddConvex.of_subset_ordConnected`,
  `Papers.arxiv_2309_07527.IsAddConvex.filter_le`, `Papers.arxiv_2309_07527.IsAddConvex.filter_ge`,
  `Papers.arxiv_2309_07527.IsAddConvex.filter_lt`, `Papers.arxiv_2309_07527.IsAddConvex.filter_gt`,
  `Papers.arxiv_2309_07527.IsAddConvex.glue_ruzsaZhelezov`,
  `Papers.arxiv_2309_07527.IsAddConvex.glue_of_adjacent_bracket`.
* `Papers.arxiv_2309_07527.isPosPairMatching_witness_real`,
  `Papers.arxiv_2309_07527.isWeaklyAddConvex_and_not_isAddConvex_witness_int`,
  `Papers.arxiv_2309_07527.hasFourConsecAP_witness_int`,
  `Papers.arxiv_2309_07527.not_hasFourConsecAP_witness_int`.

## Source correspondence

Corresponds to the introductory definitions, Eq. (1), the squares optimality remark, Lemma 2.1,
and the weak-convexity / 4-AP-free bound in Section 3 of K. Bhowmick, B. Lund, and
O. Roche-Newton, *Large convex sets in difference sets*, `arXiv:2309.07527`:

* `\mathcal{C}(B)` (Section 1): `Papers.arxiv_2309_07527.maxAddConvexCard`
* Eq. (1): `Papers.arxiv_2309_07527.IsAddConvex.card_le_maxAddConvexCard_sub`
* Squares optimality remark (Section 1): `Papers.arxiv_2309_07527.maxAddConvexCard_sq_sub_le`
* Matchings, `A -_M A`, `A +_M A`, `\mathcal{CM}(A)` (Sections 1 & 4):
  `Papers.arxiv_2309_07527.IsPairMatching`, `Papers.arxiv_2309_07527.IsPosPairMatching`,
  `Papers.arxiv_2309_07527.matchingDiff`, `Papers.arxiv_2309_07527.matchingSum`,
  `Papers.arxiv_2309_07527.maxMatchingConvexCard`,
  `Papers.arxiv_2309_07527.maxPosMatchingConvexCard`
* Lemma 2.1: `Papers.arxiv_2309_07527.IsAddConvex.glue_ruzsaZhelezov`,
  `Papers.arxiv_2309_07527.IsAddConvex.glue_of_adjacent_bracket`
* Weak convexity and `|K| \ll \sqrt{n}` (Section 3):
  `Papers.arxiv_2309_07527.IsWeaklyAddConvex`, `Papers.arxiv_2309_07527.HasFourConsecAP`,
  `Papers.arxiv_2309_07527.IsWeaklyAddConvex.card_sq_le_of_not_hasFourConsecAP`,
  `Papers.arxiv_2309_07527.IsWeaklyAddConvex.card_le_two_mul_sqrt_add_two`
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2309_07527

open Finset

/-! ### Private Helpers -/

private lemma orderEmbOfFin_cast' {α : Type*} [LinearOrder α] {A : Finset α} {n : ℕ}
    (h : #A = n) (i : Fin n) :
    A.orderEmbOfFin rfl ⟨i.1, h.symm ▸ i.2⟩ = A.orderEmbOfFin h i := by subst h; rfl

private lemma exists_orderEmbOfFin_eq {α : Type*} [LinearOrder α] {A : Finset α} {x : α}
    (hx : x ∈ A) : ∃ r : Fin #A, A.orderEmbOfFin rfl r = x := by
  have hx' : x ∈ Finset.univ.map (A.orderEmbOfFin rfl).toEmbedding := by
    rw [map_orderEmbOfFin_univ]; exact hx
  rcases mem_map.mp hx' with ⟨r, _, hr⟩; exact ⟨r, hr⟩

private lemma monotone_of_step {α : Type*} [Preorder α] {n : ℕ} {g : Fin n → α}
    (hstep : ∀ (i : ℕ) (h : i + 1 < n), g ⟨i, by omega⟩ ≤ g ⟨i + 1, h⟩) : Monotone g := by
  intro i j hij
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j.1 = i.1 + m := ⟨j.1 - i.1, by omega⟩
  have aux : ∀ (m : ℕ) (hj : i.1 + m < n), g i ≤ g ⟨i.1 + m, hj⟩ := fun m ↦ by
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih => intro hj; exact (ih (by omega)).trans (hstep (i.1 + m) hj)
  rw [← show (⟨i.1 + m, by omega⟩ : Fin n) = j from Fin.ext hm.symm]; exact aux m (by omega)

private lemma exists_mem_card_eq_sup {β : Type*} {F : Finset (Finset β)} (hF : F.Nonempty) :
    ∃ S ∈ F, #S = F.sup Finset.card := by
  obtain ⟨S, hSF, hmax⟩ := F.exists_max_image Finset.card hF
  exact ⟨S, hSF, le_antisymm (Finset.le_sup (f := Finset.card) hSF)
    (Finset.sup_le fun T hTF ↦ hmax T hTF)⟩

private lemma isAddConvex_int_card_mul_pred_le {T : Finset ℤ} (hT : T.IsAddConvex)
    {a b : ℤ} (hab : a ≤ b) (hTb : ∀ x ∈ T, a ≤ x ∧ x ≤ b) :
    ((#T * (#T - 1) : ℕ) : ℤ) ≤ 2 * (b - a) := by
  by_cases hT2 : #T ≤ 1
  · have hzero : #T * (#T - 1) = 0 := by
      cases hc : #T with
      | zero => simp
      | succ m =>
        have hm : m = 0 := by omega
        subst hm; simp
    rw [hzero]; simp; omega
  · let e := T.orderEmbOfFin rfl
    have hgap : ∀ (r : ℕ) (hr : r + 1 < #T),
        ((r + 1 : ℕ) : ℤ) ≤ e ⟨r + 1, hr⟩ - e ⟨r, by omega⟩ := by
      intro r; induction r with
      | zero =>
        intro hr
        have hlt : e ⟨0, by omega⟩ < e ⟨1, hr⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
        change (1 : ℤ) ≤ e ⟨1, hr⟩ - e ⟨0, by omega⟩; omega
      | succ r ih =>
        intro hr; have hprev := ih (by omega)
        have hstep : e ⟨r + 1, by omega⟩ - e ⟨r, by omega⟩ <
            e ⟨r + 1 + 1, hr⟩ - e ⟨r + 1, by omega⟩ := (isAddConvex_iff.mp hT) r (by omega)
        push_cast at hprev ⊢; omega
    have hsum : ∀ (m : ℕ) (hm : m < #T),
        ((m * (m + 1) : ℕ) : ℤ) ≤ 2 * (e ⟨m, hm⟩ - e ⟨0, by omega⟩) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm; have hprev := ih (by omega); have hg := hgap m hm
        have hmul : (((m + 1) * (m + 2) : ℕ) : ℤ) =
            ((m * (m + 1) : ℕ) : ℤ) + 2 * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hmul]; linarith
    have hlast := hsum (#T - 1) (by omega)
    have hmin : a ≤ e ⟨0, by omega⟩ := (hTb _ (orderEmbOfFin_mem T rfl _)).1
    have hmax : e ⟨#T - 1, by omega⟩ ≤ b := (hTb _ (orderEmbOfFin_mem T rfl _)).2
    rw [show (#T - 1) * (#T - 1 + 1) = #T * (#T - 1) by
      rw [show #T - 1 + 1 = #T by omega, Nat.mul_comm]] at hlast
    linarith

/-! ### Largest Additively Convex Subset Cardinality -/

section MaxAddConvexCard

variable {α : Type*} [AddCommGroup α] [LinearOrder α]

/-- The largest cardinality of an additively convex subset of a finite set `B`. -/
noncomputable def maxAddConvexCard (B : Finset α) : ℕ := by
  classical exact (B.powerset.filter Finset.IsAddConvex).sup Finset.card

/-- Definitional characterization of `maxAddConvexCard`. -/
theorem maxAddConvexCard_def (B : Finset α) [DecidablePred (Finset.IsAddConvex (α := α))] :
    maxAddConvexCard B = (B.powerset.filter Finset.IsAddConvex).sup Finset.card := by
  classical
  dsimp only [maxAddConvexCard]; congr 1; ext S; simp

/-- Any additively convex subset `S ⊆ B` has cardinality at most `maxAddConvexCard B`. -/
theorem card_le_maxAddConvexCard {B S : Finset α} (hSB : S ⊆ B) (hS : S.IsAddConvex) :
    #S ≤ maxAddConvexCard B := by
  classical
  rw [maxAddConvexCard_def]
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hSB, hS⟩)

/-- Every finite set `B` contains an additively convex subset attaining
`maxAddConvexCard B`. -/
theorem exists_subset_isAddConvex_card_eq_maxAddConvexCard (B : Finset α) :
    ∃ S ⊆ B, S.IsAddConvex ∧ #S = maxAddConvexCard B := by
  classical
  have hne : (B.powerset.filter Finset.IsAddConvex).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset B), isAddConvex_empty⟩⟩
  obtain ⟨S, hSmem, hScard⟩ := exists_mem_card_eq_sup hne
  rcases mem_filter.mp hSmem with ⟨hSpow, hSconv⟩
  exact ⟨S, mem_powerset.mp hSpow, hSconv, hScard.trans (maxAddConvexCard_def B).symm⟩

/-- Upper-bound characterization of `maxAddConvexCard`. -/
@[grind =]
theorem maxAddConvexCard_le_iff {B : Finset α} {k : ℕ} :
    maxAddConvexCard B ≤ k ↔ ∀ S ⊆ B, S.IsAddConvex → #S ≤ k := by
  classical
  rw [maxAddConvexCard_def, Finset.sup_le_iff]
  simp only [mem_filter, mem_powerset, and_imp]

/-- `maxAddConvexCard` is monotone under set inclusion. -/
theorem maxAddConvexCard_mono {B₁ B₂ : Finset α} (hB : B₁ ⊆ B₂) :
    maxAddConvexCard B₁ ≤ maxAddConvexCard B₂ :=
  maxAddConvexCard_le_iff.mpr fun _ hSB hS ↦ card_le_maxAddConvexCard (hSB.trans hB) hS

/-- The largest additively convex subset of `∅` has cardinality `0`. -/
@[simp]
theorem maxAddConvexCard_empty : maxAddConvexCard (∅ : Finset α) = 0 :=
  Nat.eq_zero_of_le_zero <| maxAddConvexCard_le_iff.mpr fun S hS _ ↦ by
    rw [subset_empty.mp hS]; simp

/-- `maxAddConvexCard B` is bounded above by `#B`. -/
theorem maxAddConvexCard_le_card (B : Finset α) : maxAddConvexCard B ≤ #B :=
  maxAddConvexCard_le_iff.mpr fun _ hSB _ ↦ card_le_card hSB

/-- If `B` is already additively convex, then `maxAddConvexCard B = #B`. -/
theorem maxAddConvexCard_eq_card_of_isAddConvex {B : Finset α} (hB : B.IsAddConvex) :
    maxAddConvexCard B = #B :=
  le_antisymm (maxAddConvexCard_le_card B) (card_le_maxAddConvexCard Subset.rfl hB)

/-- Every additively convex finite set `A` satisfies `#A ≤ maxAddConvexCard (A - A)`. -/
theorem IsAddConvex.card_le_maxAddConvexCard_sub [IsOrderedAddMonoid α] [DecidableEq α]
    {A : Finset α} (hA : A.IsAddConvex) : #A ≤ maxAddConvexCard (A - A) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · have hsub : (-a) +ᵥ A ⊆ A - A := fun x hx ↦ by
      rcases mem_vadd_finset.mp hx with ⟨b, hb, rfl⟩
      rw [vadd_eq_add, add_comm, ← sub_eq_add_neg]; exact sub_mem_sub hb ha
    have hcard : #((-a) +ᵥ A) = #A := card_image_of_injective A (add_right_injective (-a))
    exact hcard ▸ card_le_maxAddConvexCard hsub ((isAddConvex_vadd_iff (-a) A).mpr hA)

end MaxAddConvexCard

/-- For the set of squares `A = {1^2, ..., n^2} ⊆ ℝ`, `A` is additively convex of cardinality `n`
and `maxAddConvexCard (A - A) ≤ 2 * n + 1`, showing that the linear lower bound
`#A ≤ maxAddConvexCard (A - A)` is sharp up to a multiplicative constant. -/
theorem maxAddConvexCard_sq_sub_le (n : ℕ) :
    let A : Finset ℝ := (Finset.Icc 1 n).image (fun i : ℕ ↦ (i : ℝ) ^ 2)
    A.IsAddConvex ∧ #A = n ∧ maxAddConvexCard (A - A) ≤ 2 * n + 1 := by
  intro A
  have hAconv : A.IsAddConvex := by
    rw [isAddConvex_image_Icc_nat_iff]
    · intro x _ _; push_cast; nlinarith
    · intro x _ y _ hxy; have hlt : (x : ℝ) < (y : ℝ) := Nat.cast_lt.mpr hxy; nlinarith
  have hAcard : #A = n := by
    rw [card_image_of_injOn]; · simp
    · intro i _ j _ hij; exact Nat.cast_injective (by nlinarith : (i : ℝ) = (j : ℝ))
  refine ⟨hAconv, hAcard, maxAddConvexCard_le_iff.mpr fun S hSA hS ↦ ?_⟩
  let N : ℤ := (n : ℤ) ^ 2
  let T : Finset ℤ := (Finset.Icc (-N) N).filter fun z ↦ (z : ℝ) ∈ S
  have hTimg : T.image (Int.cast : ℤ → ℝ) = S := by
    ext x; simp only [mem_image, mem_filter, mem_Icc, T, N]
    refine ⟨fun ⟨z, ⟨_, hzS⟩, hzx⟩ ↦ hzx ▸ hzS, fun hxS ↦ ?_⟩
    rcases mem_sub.mp (hSA hxS) with ⟨a, ha, b, hb, rfl⟩
    rcases mem_image.mp ha with ⟨i, hi, rfl⟩; rcases mem_image.mp hb with ⟨j, hj, rfl⟩
    rw [mem_Icc] at hi hj
    refine ⟨(i : ℤ) ^ 2 - (j : ℤ) ^ 2, ⟨⟨?_, ?_⟩, by push_cast; exact hxS⟩, by push_cast; rfl⟩
    · nlinarith [sq_nonneg (i : ℤ)]
    · nlinarith [sq_nonneg (j : ℤ)]
  have hcard : #T = #S := by rw [← hTimg, card_image_of_injective _ Int.cast_injective]
  have hTconv : T.IsAddConvex := by
    let e := T.orderEmbOfFin rfl; let g : Fin #T → ℝ := fun k ↦ (e k : ℝ)
    have hg : StrictMono g := fun i j hij ↦ Int.cast_lt.mpr (e.strictMono hij)
    have hSg : S = Finset.univ.image g := by
      rw [← hTimg]; ext x; simp only [mem_image, mem_univ, true_and, g]
      refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun ⟨k, hkx⟩ ↦ ⟨e k, orderEmbOfFin_mem T rfl k, hkx⟩⟩
      obtain ⟨k, rfl⟩ := exists_orderEmbOfFin_eq hz; exact ⟨k, hzx⟩
    rw [hSg, isAddConvex_image_univ_iff hg] at hS
    rw [isAddConvex_iff]; intro i hi
    have hreal := hS i hi; dsimp only [g, e] at hreal; exact_mod_cast hreal
  have hbd := isAddConvex_int_card_mul_pred_le hTconv (a := -N) (b := N)
    (by dsimp only [N]; nlinarith) fun z hz ↦ mem_Icc.mp (mem_filter.mp hz).1
  rw [hcard] at hbd
  have hnat : #S * (#S - 1) ≤ 4 * n ^ 2 := by
    have h4 : 2 * ((n : ℤ) ^ 2 - -((n : ℤ) ^ 2)) = ((4 * n ^ 2 : ℕ) : ℤ) := by push_cast; ring
    exact_mod_cast hbd.trans_eq h4
  by_contra hgt; push Not at hgt
  have h3 : (2 * n + 2) * (2 * n + 1) ≤ #S * (#S - 1) := Nat.mul_le_mul hgt (by omega)
  nlinarith

/-! ### Pair Matchings, Restricted Difference Sets, and Restricted Sumsets -/

section PairMatchings

/-- A finset `M` of ordered pairs is a *pair matching* on `A` if every pair lies in `A ×ˢ A`,
has distinct coordinates, and distinct pairs share no coordinate. -/
@[expose]
def IsPairMatching {α : Type*} (A : Finset α) (M : Finset (α × α)) : Prop :=
  M ⊆ A ×ˢ A ∧ (∀ p ∈ M, p.1 ≠ p.2) ∧
    (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)

/-- Definitional equality unfolding `IsPairMatching`. -/
theorem isPairMatching_def {α : Type*} (A : Finset α) (M : Finset (α × α)) :
    IsPairMatching A M = (M ⊆ A ×ˢ A ∧ (∀ p ∈ M, p.1 ≠ p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)) := rfl

/-- Logical characterization of `IsPairMatching`. -/
@[grind =]
theorem isPairMatching_iff {α : Type*} {A : Finset α} {M : Finset (α × α)} :
    IsPairMatching A M ↔ M ⊆ A ×ˢ A ∧ (∀ p ∈ M, p.1 ≠ p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := Iff.rfl

/-- The empty finset is a pair matching on any finset `A`. -/
@[simp]
theorem isPairMatching_empty {α : Type*} (A : Finset α) : IsPairMatching A ∅ :=
  ⟨empty_subset _, fun _ hp ↦ absurd hp (notMem_empty _), fun _ hp ↦ absurd hp (notMem_empty _)⟩

/-- Any subfinset of a pair matching on `A` is a pair matching on `A`. -/
theorem IsPairMatching.subset {α : Type*} {A : Finset α} {M N : Finset (α × α)}
    (hM : IsPairMatching A M) (hNM : N ⊆ M) : IsPairMatching A N :=
  ⟨hNM.trans hM.1, fun p hp ↦ hM.2.1 p (hNM hp),
    fun p hp q hq hpq ↦ hM.2.2 p (hNM hp) q (hNM hq) hpq⟩

/-- First projections are injective on a pair matching. -/
theorem IsPairMatching.injOn_fst {α : Type*} {A : Finset α} {M : Finset (α × α)}
    (hM : IsPairMatching A M) : Set.InjOn Prod.fst (M : Set (α × α)) := fun p hp q hq heq ↦ by
  by_contra hne; exact (hM.2.2 p hp q hq hne).1 heq

/-- Second projections are injective on a pair matching. -/
theorem IsPairMatching.injOn_snd {α : Type*} {A : Finset α} {M : Finset (α × α)}
    (hM : IsPairMatching A M) : Set.InjOn Prod.snd (M : Set (α × α)) := fun p hp q hq heq ↦ by
  by_contra hne; exact (hM.2.2 p hp q hq hne).2.2.2 heq

/-- Every pair matching `M` on `A` satisfies `2 * #M ≤ #A`. -/
theorem IsPairMatching.card_le_half {α : Type*} {A : Finset α} {M : Finset (α × α)}
    (hM : IsPairMatching A M) : 2 * #M ≤ #A := by
  classical
  have hfst : M.image Prod.fst ⊆ A := fun _ hx ↦ by
    rcases mem_image.mp hx with ⟨p, hp, rfl⟩; exact (mem_product.mp (hM.1 hp)).1
  have hsnd : M.image Prod.snd ⊆ A := fun _ hx ↦ by
    rcases mem_image.mp hx with ⟨p, hp, rfl⟩; exact (mem_product.mp (hM.1 hp)).2
  have hdisj : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    rw [disjoint_left]; intro _ hxf hxs
    rcases mem_image.mp hxf with ⟨p, hp, rfl⟩; rcases mem_image.mp hxs with ⟨q, hq, hqp⟩
    by_cases hpq : p = q
    · subst hpq; exact hM.2.1 p hp hqp.symm
    · exact (hM.2.2 p hp q hq hpq).2.1 hqp.symm
  have hunion : #(M.image Prod.fst ∪ M.image Prod.snd) ≤ #A :=
    card_le_card (union_subset hfst hsnd)
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hM.injOn_fst,
    card_image_of_injOn hM.injOn_snd] at hunion; omega

/-- A pair matching `M` on `A` is *positive* if `p.2 < p.1` for every `p ∈ M`. -/
@[expose]
def IsPosPairMatching {α : Type*} [LinearOrder α] (A : Finset α) (M : Finset (α × α)) : Prop :=
  IsPairMatching A M ∧ ∀ p ∈ M, p.2 < p.1

/-- Definitional equality unfolding `IsPosPairMatching`. -/
theorem isPosPairMatching_def {α : Type*} [LinearOrder α] (A : Finset α) (M : Finset (α × α)) :
    IsPosPairMatching A M = (IsPairMatching A M ∧ ∀ p ∈ M, p.2 < p.1) := rfl

/-- Logical characterization of `IsPosPairMatching`. -/
@[grind =]
theorem isPosPairMatching_iff {α : Type*} [LinearOrder α] {A : Finset α} {M : Finset (α × α)} :
    IsPosPairMatching A M ↔ IsPairMatching A M ∧ ∀ p ∈ M, p.2 < p.1 := Iff.rfl

/-- The empty finset is a positive pair matching on any finset `A`. -/
@[simp]
theorem isPosPairMatching_empty {α : Type*} [LinearOrder α] (A : Finset α) :
    IsPosPairMatching A ∅ := ⟨isPairMatching_empty A, fun _ hp ↦ absurd hp (notMem_empty _)⟩

/-- Every positive pair matching is a pair matching. -/
theorem IsPosPairMatching.isPairMatching {α : Type*} [LinearOrder α] {A : Finset α}
    {M : Finset (α × α)} (hM : IsPosPairMatching A M) : IsPairMatching A M := hM.1

/-- Any subfinset of a positive pair matching on `A` is a positive pair matching on `A`. -/
theorem IsPosPairMatching.subset {α : Type*} [LinearOrder α] {A : Finset α}
    {M N : Finset (α × α)} (hM : IsPosPairMatching A M) (hNM : N ⊆ M) :
    IsPosPairMatching A N := ⟨hM.1.subset hNM, fun p hp ↦ hM.2 p (hNM hp)⟩

/-- The restricted difference set `A -_M A = {p.1 - p.2 : p ∈ M}` associated with a pair set `M`. -/
@[expose]
def matchingDiff {α : Type*} [Sub α] [DecidableEq α] (M : Finset (α × α)) : Finset α :=
  M.image (fun p ↦ p.1 - p.2)

/-- Definitional equality unfolding `matchingDiff`. -/
theorem matchingDiff_def {α : Type*} [Sub α] [DecidableEq α] (M : Finset (α × α)) :
    matchingDiff M = M.image (fun p ↦ p.1 - p.2) := rfl

/-- Membership characterization for `matchingDiff`. -/
@[simp]
theorem mem_matchingDiff_iff {α : Type*} [Sub α] [DecidableEq α] {M : Finset (α × α)} {x : α} :
    x ∈ matchingDiff M ↔ ∃ p ∈ M, p.1 - p.2 = x := mem_image

/-- The restricted difference set of the empty pair set is empty. -/
@[simp]
theorem matchingDiff_empty {α : Type*} [Sub α] [DecidableEq α] :
    matchingDiff (∅ : Finset (α × α)) = ∅ := image_empty _

/-- If `M ⊆ A ×ˢ A`, then `matchingDiff M ⊆ A - A`. -/
theorem matchingDiff_subset_sub {α : Type*} [Sub α] [DecidableEq α] {A : Finset α}
    {M : Finset (α × α)} (hM : M ⊆ A ×ˢ A) : matchingDiff M ⊆ A - A := fun _ hx ↦ by
  rcases mem_matchingDiff_iff.mp hx with ⟨p, hp, rfl⟩
  rcases mem_product.mp (hM hp) with ⟨hp1, hp2⟩; exact sub_mem_sub hp1 hp2

/-- The restricted difference set has cardinality at most `#M`. -/
theorem card_matchingDiff_le {α : Type*} [Sub α] [DecidableEq α] (M : Finset (α × α)) :
    #(matchingDiff M) ≤ #M := card_image_le

/-- The restricted sumset `A +_M A = {p.1 + p.2 : p ∈ M}` associated with a pair set `M`. -/
@[expose]
def matchingSum {α : Type*} [Add α] [DecidableEq α] (M : Finset (α × α)) : Finset α :=
  M.image (fun p ↦ p.1 + p.2)

/-- Definitional equality unfolding `matchingSum`. -/
theorem matchingSum_def {α : Type*} [Add α] [DecidableEq α] (M : Finset (α × α)) :
    matchingSum M = M.image (fun p ↦ p.1 + p.2) := rfl

/-- Membership characterization for `matchingSum`. -/
@[simp]
theorem mem_matchingSum_iff {α : Type*} [Add α] [DecidableEq α] {M : Finset (α × α)} {x : α} :
    x ∈ matchingSum M ↔ ∃ p ∈ M, p.1 + p.2 = x := mem_image

/-- The restricted sumset of the empty pair set is empty. -/
@[simp]
theorem matchingSum_empty {α : Type*} [Add α] [DecidableEq α] :
    matchingSum (∅ : Finset (α × α)) = ∅ := image_empty _

/-- If `M ⊆ A ×ˢ A`, then `matchingSum M ⊆ A + A`. -/
theorem matchingSum_subset_add {α : Type*} [Add α] [DecidableEq α] {A : Finset α}
    {M : Finset (α × α)} (hM : M ⊆ A ×ˢ A) : matchingSum M ⊆ A + A := fun _ hx ↦ by
  rcases mem_matchingSum_iff.mp hx with ⟨p, hp, rfl⟩
  rcases mem_product.mp (hM hp) with ⟨hp1, hp2⟩; exact add_mem_add hp1 hp2

/-- The restricted sumset has cardinality at most `#M`. -/
theorem card_matchingSum_le {α : Type*} [Add α] [DecidableEq α] (M : Finset (α × α)) :
    #(matchingSum M) ≤ #M := card_image_le

variable {α : Type*} [AddCommGroup α] [LinearOrder α]

omit [LinearOrder α] in
private lemma matchingDiff_congr_decEq (d₁ d₂ : DecidableEq α) (M : Finset (α × α)) :
    @matchingDiff α _ d₁ M = @matchingDiff α _ d₂ M := by
  ext x; simp only [@mem_matchingDiff_iff _ _ d₁, @mem_matchingDiff_iff _ _ d₂]

/-- The maximum cardinality of a pair matching `M` on `A` whose restricted difference set
`matchingDiff M` is additively convex. -/
noncomputable def maxMatchingConvexCard (A : Finset α) : ℕ := by
  classical
  exact ((A ×ˢ A).powerset.filter
    (fun M ↦ IsPairMatching A M ∧ (matchingDiff M).IsAddConvex)).sup Finset.card

/-- Definitional characterization of `maxMatchingConvexCard`. -/
theorem maxMatchingConvexCard_def [DecidableEq α] (A : Finset α)
    [DecidablePred fun M : Finset (α × α) ↦ IsPairMatching A M ∧ (matchingDiff M).IsAddConvex] :
    maxMatchingConvexCard A = ((A ×ˢ A).powerset.filter
      (fun M ↦ IsPairMatching A M ∧ (matchingDiff M).IsAddConvex)).sup Finset.card := by
  classical
  dsimp only [maxMatchingConvexCard]; congr 1; ext M
  simp only [mem_filter, mem_powerset]; rw [matchingDiff_congr_decEq]

/-- Any pair matching `M` on `A` with additively convex `matchingDiff M` has cardinality at most
`maxMatchingConvexCard A`. -/
theorem card_le_maxMatchingConvexCard [DecidableEq α] {A : Finset α} {M : Finset (α × α)}
    (hM : IsPairMatching A M) (hconv : (matchingDiff M).IsAddConvex) :
    #M ≤ maxMatchingConvexCard A := by
  classical
  rw [maxMatchingConvexCard_def]
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hM.1, hM, hconv⟩)

/-- Every finite set `A` admits a pair matching `M` with additively convex `matchingDiff M`
attaining `maxMatchingConvexCard A`. -/
theorem exists_isPairMatching_card_eq_maxMatchingConvexCard [DecidableEq α] (A : Finset α) :
    ∃ M : Finset (α × α), IsPairMatching A M ∧ (matchingDiff M).IsAddConvex ∧
      #M = maxMatchingConvexCard A := by
  classical
  have hne : ((A ×ˢ A).powerset.filter
      (fun M ↦ IsPairMatching A M ∧ (matchingDiff M).IsAddConvex)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), isPairMatching_empty A, by simp⟩⟩
  obtain ⟨M, hMmem, hMcard⟩ := exists_mem_card_eq_sup hne
  rcases mem_filter.mp hMmem with ⟨_, hM, hconv⟩
  exact ⟨M, hM, hconv, hMcard.trans (maxMatchingConvexCard_def A).symm⟩

/-- The maximum cardinality of a positive pair matching `M` on `A` whose restricted difference
set `matchingDiff M` is additively convex. -/
noncomputable def maxPosMatchingConvexCard (A : Finset α) : ℕ := by
  classical
  exact ((A ×ˢ A).powerset.filter
    (fun M ↦ IsPosPairMatching A M ∧ (matchingDiff M).IsAddConvex)).sup Finset.card

/-- Definitional characterization of `maxPosMatchingConvexCard`. -/
theorem maxPosMatchingConvexCard_def [DecidableEq α] (A : Finset α)
    [DecidablePred fun M : Finset (α × α) ↦
      IsPosPairMatching A M ∧ (matchingDiff M).IsAddConvex] :
    maxPosMatchingConvexCard A = ((A ×ˢ A).powerset.filter
      (fun M ↦ IsPosPairMatching A M ∧ (matchingDiff M).IsAddConvex)).sup Finset.card := by
  classical
  dsimp only [maxPosMatchingConvexCard]; congr 1; ext M
  simp only [mem_filter, mem_powerset]; rw [matchingDiff_congr_decEq]

/-- Any positive pair matching `M` on `A` with additively convex `matchingDiff M` has cardinality
at most `maxPosMatchingConvexCard A`. -/
theorem card_le_maxPosMatchingConvexCard [DecidableEq α] {A : Finset α} {M : Finset (α × α)}
    (hM : IsPosPairMatching A M) (hconv : (matchingDiff M).IsAddConvex) :
    #M ≤ maxPosMatchingConvexCard A := by
  classical
  rw [maxPosMatchingConvexCard_def]
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hM.1.1, hM, hconv⟩)

/-- Every finite set `A` admits a positive pair matching `M` with additively convex
`matchingDiff M` attaining `maxPosMatchingConvexCard A`. -/
theorem exists_isPosPairMatching_card_eq_maxPosMatchingConvexCard [DecidableEq α] (A : Finset α) :
    ∃ M : Finset (α × α), IsPosPairMatching A M ∧ (matchingDiff M).IsAddConvex ∧
      #M = maxPosMatchingConvexCard A := by
  classical
  have hne : ((A ×ˢ A).powerset.filter
      (fun M ↦ IsPosPairMatching A M ∧ (matchingDiff M).IsAddConvex)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), isPosPairMatching_empty A, by simp⟩⟩
  obtain ⟨M, hMmem, hMcard⟩ := exists_mem_card_eq_sup hne
  rcases mem_filter.mp hMmem with ⟨_, hM, hconv⟩
  exact ⟨M, hM, hconv, hMcard.trans (maxPosMatchingConvexCard_def A).symm⟩

/-- Restricting to positive pair matchings cannot increase the maximum convex matching size. -/
theorem maxPosMatchingConvexCard_le_maxMatchingConvexCard (A : Finset α) :
    maxPosMatchingConvexCard A ≤ maxMatchingConvexCard A := by
  classical
  obtain ⟨M, hM, hconv, hcard⟩ := exists_isPosPairMatching_card_eq_maxPosMatchingConvexCard A
  exact hcard ▸ card_le_maxMatchingConvexCard hM.isPairMatching hconv

end PairMatchings

/-! ### Weakly Additively Convex Sets and 4-Term Consecutive AP Avoidance -/

section WeakConvexity

variable {α : Type*} [AddCommGroup α] [LinearOrder α]

/-- A finite subset `S` of a linearly ordered additive abelian group is *weakly additively convex*
if its sorted consecutive differences are non-decreasing. -/
@[expose]
def IsWeaklyAddConvex (S : Finset α) : Prop :=
  ∀ (i : ℕ) (h : i + 2 < #S),
    S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩ ≤
      S.orderEmbOfFin rfl ⟨i + 2, h⟩ - S.orderEmbOfFin rfl ⟨i + 1, by omega⟩

/-- Definitional equality unfolding `IsWeaklyAddConvex`. -/
theorem isWeaklyAddConvex_def (S : Finset α) :
    IsWeaklyAddConvex S = (∀ (i : ℕ) (h : i + 2 < #S),
      S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩ ≤
        S.orderEmbOfFin rfl ⟨i + 2, h⟩ - S.orderEmbOfFin rfl ⟨i + 1, by omega⟩) := rfl

/-- Logical characterization of `IsWeaklyAddConvex`. -/
@[grind =]
theorem isWeaklyAddConvex_iff {S : Finset α} :
    IsWeaklyAddConvex S ↔ ∀ (i : ℕ) (h : i + 2 < #S),
      S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩ ≤
        S.orderEmbOfFin rfl ⟨i + 2, h⟩ - S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ := Iff.rfl

/-- Every additively convex finite set is weakly additively convex. -/
theorem IsAddConvex.isWeaklyAddConvex {S : Finset α} (hS : S.IsAddConvex) :
    IsWeaklyAddConvex S := fun i h ↦ ((isAddConvex_iff.mp hS) i h).le

/-- Any finite set of cardinality at most `2` is vacuously weakly additively convex. -/
theorem isWeaklyAddConvex_of_card_le_two {S : Finset α} (hS : #S ≤ 2) : IsWeaklyAddConvex S :=
  fun _ h ↦ absurd h (by omega)

/-- The empty finset is weakly additively convex. -/
@[simp]
theorem isWeaklyAddConvex_empty : IsWeaklyAddConvex (∅ : Finset α) :=
  isWeaklyAddConvex_of_card_le_two (by simp)

/-- Every singleton finset is weakly additively convex. -/
@[simp]
theorem isWeaklyAddConvex_singleton (a : α) : IsWeaklyAddConvex ({a} : Finset α) :=
  isWeaklyAddConvex_of_card_le_two (by simp)

/-- Every finset of at most two elements `{a, b}` is weakly additively convex. -/
@[simp]
theorem isWeaklyAddConvex_pair [DecidableEq α] (a b : α) :
    IsWeaklyAddConvex ({a, b} : Finset α) :=
  isWeaklyAddConvex_of_card_le_two Finset.card_le_two

/-- A finite set is weakly additively convex if and only if its consecutive differences are
monotone in the index. -/
theorem isWeaklyAddConvex_iff_le {S : Finset α} :
    IsWeaklyAddConvex S ↔
      ∀ (i j : Fin #S) (hi : i.1 + 1 < #S) (hj : j.1 + 1 < #S), i ≤ j →
        S.orderEmbOfFin rfl ⟨i.1 + 1, hi⟩ - S.orderEmbOfFin rfl i ≤
          S.orderEmbOfFin rfl ⟨j.1 + 1, hj⟩ - S.orderEmbOfFin rfl j := by
  let g : Fin (#S - 1) → α := fun k ↦
    S.orderEmbOfFin rfl ⟨k.1 + 1, by omega⟩ - S.orderEmbOfFin rfl ⟨k.1, by omega⟩
  refine ⟨fun hS i j hi hj hij ↦ ?_, fun h i hi ↦
    h ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by dsimp; omega) hi (Fin.mk_le_mk.mpr (Nat.le_succ i))⟩
  exact (monotone_of_step (g := g) fun k hk ↦ hS k (by omega))
    (a := ⟨i.1, by omega⟩) (b := ⟨j.1, by omega⟩) (Fin.mk_le_mk.mpr hij)

/-- A finite set `S` satisfies `HasFourConsecAP S` if four consecutive elements in its
increasing enumeration form an arithmetic progression. -/
@[expose]
def HasFourConsecAP (S : Finset α) : Prop :=
  ∃ (i : ℕ) (h : i + 3 < #S),
    S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩ =
      S.orderEmbOfFin rfl ⟨i + 2, by omega⟩ - S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ ∧
    S.orderEmbOfFin rfl ⟨i + 2, by omega⟩ - S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ =
      S.orderEmbOfFin rfl ⟨i + 3, h⟩ - S.orderEmbOfFin rfl ⟨i + 2, by omega⟩

/-- Definitional equality unfolding `HasFourConsecAP`. -/
theorem hasFourConsecAP_def (S : Finset α) :
    HasFourConsecAP S = (∃ (i : ℕ) (h : i + 3 < #S),
      S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩ =
        S.orderEmbOfFin rfl ⟨i + 2, by omega⟩ - S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ ∧
      S.orderEmbOfFin rfl ⟨i + 2, by omega⟩ - S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ =
        S.orderEmbOfFin rfl ⟨i + 3, h⟩ - S.orderEmbOfFin rfl ⟨i + 2, by omega⟩) := rfl

/-- Logical characterization of `HasFourConsecAP`. -/
@[grind =]
theorem hasFourConsecAP_iff {S : Finset α} :
    HasFourConsecAP S ↔ ∃ (i : ℕ) (h : i + 3 < #S),
      S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩ =
        S.orderEmbOfFin rfl ⟨i + 2, by omega⟩ - S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ ∧
      S.orderEmbOfFin rfl ⟨i + 2, by omega⟩ - S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ =
        S.orderEmbOfFin rfl ⟨i + 3, h⟩ - S.orderEmbOfFin rfl ⟨i + 2, by omega⟩ := Iff.rfl

omit [AddCommGroup α] in
private lemma orderEmbOfFin_image_univ [DecidableEq α] {n : ℕ} {f : Fin n → α}
    (hf : StrictMono f) :
    #(Finset.univ.image f) = n ∧ ∀ (k : ℕ) (hk : k < #(Finset.univ.image f)) (hkn : k < n),
      (Finset.univ.image f).orderEmbOfFin rfl ⟨k, hk⟩ = f ⟨k, hkn⟩ := by
  let g : Fin n ↪o α := OrderEmbedding.ofStrictMono f hf
  have hS : Finset.univ.image f = Finset.univ.map g.toEmbedding := by ext x; simp [g]
  have hcard : #(Finset.univ.image f) = n := by rw [hS]; simp
  have heq : (Finset.univ.image f).orderEmbOfFin hcard = g :=
    (orderEmbOfFin_unique' hcard fun i ↦ by rw [hS]; simp).symm
  exact ⟨hcard, fun k hk _ ↦ by rw [orderEmbOfFin_cast' hcard ⟨k, hcard ▸ hk⟩, heq]; rfl⟩

end WeakConvexity

/-- A weakly additively convex subset `K ⊆ {1, ..., n}` without four consecutive terms in
arithmetic progression satisfies `((#K - 1) / 2) * ((#K - 1) / 2 + 1) ≤ n`. -/
theorem IsWeaklyAddConvex.card_sq_le_of_not_hasFourConsecAP {n : ℕ} {K : Finset ℤ}
    (hKn : K ⊆ Finset.Icc 1 (n : ℤ)) (hK : IsWeaklyAddConvex K) (hAP : ¬ HasFourConsecAP K) :
    ((#K - 1) / 2) * ((#K - 1) / 2 + 1) ≤ n := by
  let m := (#K - 1) / 2
  by_cases hm0 : m = 0
  · change m * (m + 1) ≤ n; rw [hm0]; simp
  · let e := K.orderEmbOfFin rfl
    have hgap : ∀ (r : ℕ) (hr : r + 1 < #K),
        ((r / 2 + 1 : ℕ) : ℤ) ≤ e ⟨r + 1, hr⟩ - e ⟨r, by omega⟩ := by
      intro r; induction r using Nat.strong_induction_on with
      | _ r ih =>
        intro hr; rcases lt_or_ge r 2 with hr2 | hr2
        · have hdiv : r / 2 = 0 := by omega
          have hlt : e ⟨r, by omega⟩ < e ⟨r + 1, hr⟩ :=
            e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
          rw [hdiv]; simp; omega
        · let s := r - 2
          have hprev := ih s (by omega) (by omega)
          have h1 : e ⟨s + 1, by omega⟩ - e ⟨s, by omega⟩ ≤
              e ⟨s + 2, by omega⟩ - e ⟨s + 1, by omega⟩ := hK s (by omega)
          have h2 : e ⟨s + 2, by omega⟩ - e ⟨s + 1, by omega⟩ ≤
              e ⟨s + 3, by omega⟩ - e ⟨s + 2, by omega⟩ := hK (s + 1) (by omega)
          have hstrict : e ⟨s + 1, by omega⟩ - e ⟨s, by omega⟩ <
              e ⟨s + 3, by omega⟩ - e ⟨s + 2, by omega⟩ := by
            by_contra hle
            have heq1 : e ⟨s + 1, by omega⟩ - e ⟨s, by omega⟩ =
                e ⟨s + 2, by omega⟩ - e ⟨s + 1, by omega⟩ := by omega
            have heq2 : e ⟨s + 2, by omega⟩ - e ⟨s + 1, by omega⟩ =
                e ⟨s + 3, by omega⟩ - e ⟨s + 2, by omega⟩ := by omega
            exact hAP ⟨s, by omega, heq1, heq2⟩
          rw [show (⟨s + 2, by omega⟩ : Fin #K) = ⟨r, by omega⟩ from Fin.ext (by dsimp; omega),
            show (⟨s + 3, by omega⟩ : Fin #K) = ⟨r + 1, hr⟩ from Fin.ext (by dsimp; omega)]
            at hstrict
          rw [show r / 2 = s / 2 + 1 by omega]; push_cast at hprev ⊢; omega
    have hsum : ∀ (j : ℕ) (hj : 2 * j < #K),
        ((j * (j + 1) : ℕ) : ℤ) ≤ e ⟨2 * j, hj⟩ - e ⟨0, by omega⟩ := by
      intro j; induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj; have hprev := ih (by omega)
        have hg1 := hgap (2 * j) (by omega); have hg2 := hgap (2 * j + 1) (by omega)
        rw [show (2 * j) / 2 = j by omega] at hg1
        rw [show (2 * j + 1) / 2 = j by omega,
          show (⟨2 * j + 1 + 1, by omega⟩ : Fin #K) = ⟨2 * (j + 1), hj⟩ from
            Fin.ext (by dsimp; omega)] at hg2
        have hmul : (((j + 1) * (j + 2) : ℕ) : ℤ) =
            ((j * (j + 1) : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hmul]; linarith
    have hm_lt : 2 * m < #K := by dsimp only [m] at hm0 ⊢; omega
    have hbound := hsum m hm_lt
    have h0mem := mem_Icc.mp (hKn (orderEmbOfFin_mem K rfl ⟨0, by omega⟩))
    have hmmem := mem_Icc.mp (hKn (orderEmbOfFin_mem K rfl ⟨2 * m, hm_lt⟩))
    exact_mod_cast (by linarith [h0mem.1, hmmem.2] : ((m * (m + 1) : ℕ) : ℤ) ≤ (n : ℤ))

/-- Real square-root bound for a weakly additively convex subset `K ⊆ {1, ..., n}` avoiding
four consecutive terms in arithmetic progression: `(#K : ℝ) ≤ 2 * Real.sqrt n + 2`. -/
theorem IsWeaklyAddConvex.card_le_two_mul_sqrt_add_two {n : ℕ} {K : Finset ℤ}
    (hKn : K ⊆ Finset.Icc 1 (n : ℤ)) (hK : IsWeaklyAddConvex K) (hAP : ¬ HasFourConsecAP K) :
    (#K : ℝ) ≤ 2 * Real.sqrt (n : ℝ) + 2 := by
  let m := (#K - 1) / 2
  have hm_sq : m ^ 2 ≤ n :=
    le_trans (show m ^ 2 ≤ m * (m + 1) by nlinarith)
      (hK.card_sq_le_of_not_hasFourConsecAP hKn hAP)
  have hm_real : (m : ℝ) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hm_sq)
  have hK_real : (#K : ℝ) ≤ 2 * (m : ℝ) + 2 := by exact_mod_cast (show #K ≤ 2 * m + 2 by omega)
  linarith

/-! ### Contiguous Subsegments and Ruzsa–Zhelezov Gluing -/

section Gluing

variable {α : Type*} [AddCommGroup α] [LinearOrder α]

/-- Any order-convex subsegment `T ⊆ S` of an additively convex finite set `S` is additively
convex. -/
theorem IsAddConvex.of_subset_ordConnected {S T : Finset α} (hS : S.IsAddConvex)
    (hTS : T ⊆ S) (hconn : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ S, x ≤ z → z ≤ y → z ∈ T) :
    T.IsAddConvex := by
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · exact isAddConvex_empty
  · let eS := S.orderEmbOfFin rfl
    obtain ⟨p, hp⟩ := exists_orderEmbOfFin_eq (hTS (min'_mem T hTne))
    obtain ⟨q, hq⟩ := exists_orderEmbOfFin_eq (hTS (max'_mem T hTne))
    have hpq : p.1 ≤ q.1 :=
      eS.le_iff_le.mp (by rw [hp, hq]; exact min'_le T _ (max'_mem T hTne))
    let f : Fin (q.1 + 1 - p.1) → α := fun k ↦ eS ⟨p.1 + k.1, by omega⟩
    have hf : StrictMono f := fun i j hij ↦ eS.strictMono (Fin.mk_lt_mk.mpr (by omega))
    let g : Fin (q.1 + 1 - p.1) ↪o α := OrderEmbedding.ofStrictMono f hf
    have hTeq : T = Finset.univ.map g.toEmbedding := by
      ext x
      simp only [mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding,
        OrderEmbedding.coe_ofStrictMono, g, f]
      refine ⟨fun hxT ↦ ?_, fun ⟨k, hkx⟩ ↦ hkx ▸ hconn (T.min' hTne) (min'_mem T hTne)
        (T.max' hTne) (max'_mem T hTne) (eS ⟨p.1 + k.1, by omega⟩) (orderEmbOfFin_mem S rfl _)
        (by rw [← hp]; exact eS.monotone (Fin.mk_le_mk.mpr (by omega)))
        (by rw [← hq]; exact eS.monotone (Fin.mk_le_mk.mpr (by omega)))⟩
      obtain ⟨r, hr⟩ := exists_orderEmbOfFin_eq (hTS hxT)
      have hpr : p.1 ≤ r.1 := eS.le_iff_le.mp (by rw [hp, hr]; exact min'_le T x hxT)
      have hrq : r.1 ≤ q.1 := eS.le_iff_le.mp (by rw [hr, hq]; exact le_max' T x hxT)
      exact ⟨⟨r.1 - p.1, by omega⟩, by
        rw [show (⟨p.1 + (r.1 - p.1), by omega⟩ : Fin #S) = r from Fin.ext (by dsimp; omega), hr]⟩
    rw [hTeq, isAddConvex_map_univ_iff g]; intro i hi
    simpa only [g, f, OrderEmbedding.coe_ofStrictMono, Nat.add_assoc] using
      (isAddConvex_iff.mp hS) (p.1 + i) (by omega)

/-- Every downward-closed segment `{x ∈ S | x ≤ c}` of an additively convex finite set `S` is
additively convex. -/
theorem IsAddConvex.filter_le {S : Finset α} (hS : S.IsAddConvex) (c : α) :
    {x ∈ S | x ≤ c}.IsAddConvex :=
  IsAddConvex.of_subset_ordConnected hS (filter_subset _ S) fun _ _ _ hy _ hz _ hzy ↦
    mem_filter.mpr ⟨hz, hzy.trans (mem_filter.mp hy).2⟩

/-- Every upward-closed segment `{x ∈ S | c ≤ x}` of an additively convex finite set `S` is
additively convex. -/
theorem IsAddConvex.filter_ge {S : Finset α} (hS : S.IsAddConvex) (c : α) :
    {x ∈ S | c ≤ x}.IsAddConvex :=
  IsAddConvex.of_subset_ordConnected hS (filter_subset _ S) fun _ hx _ _ _ hz hxz _ ↦
    mem_filter.mpr ⟨hz, (mem_filter.mp hx).2.trans hxz⟩

/-- Every strict initial segment `{x ∈ S | x < c}` of an additively convex finite set `S` is
additively convex. -/
theorem IsAddConvex.filter_lt {S : Finset α} (hS : S.IsAddConvex) (c : α) :
    {x ∈ S | x < c}.IsAddConvex :=
  IsAddConvex.of_subset_ordConnected hS (filter_subset _ S) fun _ _ _ hy _ hz _ hzy ↦
    mem_filter.mpr ⟨hz, hzy.trans_lt (mem_filter.mp hy).2⟩

/-- Every strict final segment `{x ∈ S | c < x}` of an additively convex finite set `S` is
additively convex. -/
theorem IsAddConvex.filter_gt {S : Finset α} (hS : S.IsAddConvex) (c : α) :
    {x ∈ S | c < x}.IsAddConvex :=
  IsAddConvex.of_subset_ordConnected hS (filter_subset _ S) fun _ hx _ _ _ hz hxz _ ↦
    mem_filter.mpr ⟨hz, (mem_filter.mp hx).2.trans_le hxz⟩

omit [AddCommGroup α] in
private lemma filter_le_orderEmb {A : Finset α} {j : ℕ} (hj : j < #A) :
    #{x ∈ A | x ≤ A.orderEmbOfFin rfl ⟨j, hj⟩} = j + 1 ∧
    ∀ (k : ℕ) (hk : k < #{x ∈ A | x ≤ A.orderEmbOfFin rfl ⟨j, hj⟩}) (hkA : k < #A),
      {x ∈ A | x ≤ A.orderEmbOfFin rfl ⟨j, hj⟩}.orderEmbOfFin rfl ⟨k, hk⟩ =
        A.orderEmbOfFin rfl ⟨k, hkA⟩ := by
  let A' := {x ∈ A | x ≤ A.orderEmbOfFin rfl ⟨j, hj⟩}; let eA := A.orderEmbOfFin rfl
  let fA : Fin (j + 1) → α := fun k ↦ eA ⟨k.1, by omega⟩
  have hfA : StrictMono fA := fun r s hrs ↦ eA.strictMono (Fin.mk_lt_mk.mpr hrs)
  have hA'eq : A' = Finset.univ.map (OrderEmbedding.ofStrictMono fA hfA).toEmbedding := by
    ext x; simp only [mem_filter, mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding,
      OrderEmbedding.coe_ofStrictMono, A', fA]
    refine ⟨fun ⟨hxA, hxle⟩ ↦ ?_,
      fun ⟨k, hkx⟩ ↦ hkx ▸ ⟨orderEmbOfFin_mem A rfl _, eA.monotone (Fin.mk_le_mk.mpr (by omega))⟩⟩
    obtain ⟨r, rfl⟩ := exists_orderEmbOfFin_eq hxA
    have hrj : r.1 ≤ j := eA.le_iff_le.mp hxle
    exact ⟨⟨r.1, by omega⟩, rfl⟩
  have hcard : #A' = j + 1 := by rw [hA'eq]; simp
  refine ⟨hcard, fun k hk _ ↦ ?_⟩
  have heq : A'.orderEmbOfFin hcard = OrderEmbedding.ofStrictMono fA hfA :=
    (orderEmbOfFin_unique' hcard fun r ↦ by rw [hA'eq]; exact mem_map_of_mem _ (mem_univ r)).symm
  rw [orderEmbOfFin_cast' hcard ⟨k, hcard ▸ hk⟩, heq]; rfl

omit [AddCommGroup α] in
private lemma filter_ge_orderEmb {B : Finset α} {m : ℕ} (hm : m < #B) :
    #{y ∈ B | B.orderEmbOfFin rfl ⟨m, hm⟩ ≤ y} = #B - m ∧
    ∀ (k : ℕ) (hk : k < #{y ∈ B | B.orderEmbOfFin rfl ⟨m, hm⟩ ≤ y}) (hkB : m + k < #B),
      {y ∈ B | B.orderEmbOfFin rfl ⟨m, hm⟩ ≤ y}.orderEmbOfFin rfl ⟨k, hk⟩ =
        B.orderEmbOfFin rfl ⟨m + k, hkB⟩ := by
  let B' := {y ∈ B | B.orderEmbOfFin rfl ⟨m, hm⟩ ≤ y}; let eB := B.orderEmbOfFin rfl
  let fB : Fin (#B - m) → α := fun k ↦ eB ⟨m + k.1, by omega⟩
  have hfB : StrictMono fB := fun r s hrs ↦ eB.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hB'eq : B' = Finset.univ.map (OrderEmbedding.ofStrictMono fB hfB).toEmbedding := by
    ext y; simp only [mem_filter, mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding,
      OrderEmbedding.coe_ofStrictMono, B', fB]
    refine ⟨fun ⟨hyB, hyle⟩ ↦ ?_,
      fun ⟨k, hky⟩ ↦ hky ▸ ⟨orderEmbOfFin_mem B rfl _, eB.monotone (Fin.mk_le_mk.mpr (by omega))⟩⟩
    obtain ⟨r, rfl⟩ := exists_orderEmbOfFin_eq hyB
    have hmr : m ≤ r.1 := eB.le_iff_le.mp hyle
    exact ⟨⟨r.1 - m, by omega⟩, congrArg eB (Fin.ext (by dsimp; omega))⟩
  have hcard : #B' = #B - m := by rw [hB'eq]; simp
  refine ⟨hcard, fun k hk _ ↦ ?_⟩
  have heq : B'.orderEmbOfFin hcard = OrderEmbedding.ofStrictMono fB hfB :=
    (orderEmbOfFin_unique' hcard fun r ↦ by rw [hB'eq]; exact mem_map_of_mem _ (mem_univ r)).symm
  rw [orderEmbOfFin_cast' hcard ⟨k, hcard ▸ hk⟩, heq]; rfl

private lemma glue_ruzsaZhelezov_aux [IsOrderedAddMonoid α] [DecidableEq α]
    {A B A' B' : Finset α} (hA : A.IsAddConvex) (hB : B.IsAddConvex)
    (hA'conv : A'.IsAddConvex) (hB'conv : B'.IsAddConvex)
    {i j : ℕ} (hi : i + 1 < #B) (hj : j + 1 < #A)
    (hbi : B.orderEmbOfFin rfl ⟨i, by omega⟩ ≤ A.orderEmbOfFin rfl ⟨j, by omega⟩)
    (haj : A.orderEmbOfFin rfl ⟨j + 1, hj⟩ ≤ B.orderEmbOfFin rfl ⟨i + 1, hi⟩)
    (hA'ne : A'.Nonempty) (hB'ne : B'.Nonempty)
    (hA'max : A'.max' hA'ne = A.orderEmbOfFin rfl ⟨j, by omega⟩)
    (hB'min : B'.min' hB'ne = B.orderEmbOfFin rfl ⟨i + 1, hi⟩)
    (hcardA' : #A' = j + 1) (hcardB' : #B' = #B - (i + 1))
    (hvalA' : ∀ (k : ℕ) (hk : k < #A') (hkA : k < #A),
      A'.orderEmbOfFin rfl ⟨k, hk⟩ = A.orderEmbOfFin rfl ⟨k, hkA⟩)
    (hvalB' : ∀ (k : ℕ) (hk : k < #B') (hkB : i + 1 + k < #B),
      B'.orderEmbOfFin rfl ⟨k, hk⟩ = B.orderEmbOfFin rfl ⟨i + 1 + k, hkB⟩) :
    (A' ∪ B').IsAddConvex := by
  have hsep : A'.max' hA'ne < B'.min' hB'ne := by
    rw [hA'max, hB'min]
    exact ((A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))).trans_le haj
  refine hA'conv.union_of_lt_gaps hB'conv hA'ne hB'ne hsep ?_ ?_
  · intro hA'2
    have h1 : A'.orderEmbOfFin rfl ⟨#A' - 1, by omega⟩ = A.orderEmbOfFin rfl ⟨j, by omega⟩ := by
      rw [hvalA' (#A' - 1) (by omega) (by omega)]
      exact congrArg (A.orderEmbOfFin rfl) (Fin.ext (by dsimp; omega))
    have h2 : A'.orderEmbOfFin rfl ⟨#A' - 2, by omega⟩ = A.orderEmbOfFin rfl ⟨j - 1, by omega⟩ := by
      rw [hvalA' (#A' - 2) (by omega) (by omega)]
      exact congrArg (A.orderEmbOfFin rfl) (Fin.ext (by dsimp; omega))
    rw [h1, h2, hA'max, hB'min]
    have hstep := (isAddConvex_iff.mp hA) (j - 1) (by omega)
    rw [show (⟨j - 1 + 1, by omega⟩ : Fin #A) = ⟨j, by omega⟩ from Fin.ext (by dsimp; omega),
      show (⟨j - 1 + 2, by omega⟩ : Fin #A) = ⟨j + 1, hj⟩ from Fin.ext (by dsimp; omega)] at hstep
    exact hstep.trans_le (sub_le_sub_right haj _)
  · intro hB'2
    have h0 : B'.orderEmbOfFin rfl ⟨0, by omega⟩ = B.orderEmbOfFin rfl ⟨i + 1, hi⟩ := by
      simpa using hvalB' 0 (by omega) (by omega)
    have h1 : B'.orderEmbOfFin rfl ⟨1, by omega⟩ = B.orderEmbOfFin rfl ⟨i + 2, by omega⟩ := by
      simpa using hvalB' 1 (by omega) (by omega)
    rw [h0, h1, hA'max, hB'min]
    exact (sub_le_sub_left hbi _).trans_lt ((isAddConvex_iff.mp hB) i (by omega))

/-- Ruzsa–Zhelezov gluing lemma: if `A` and `B` are additively convex finite sets whose sorted
elements satisfy `b_i ≤ a_j < a_{j+1} ≤ b_{i+1}`, then `{x ∈ A | x ≤ a_j} ∪ {y ∈ B | b_{i+1} ≤ y}`
is additively convex. -/
theorem IsAddConvex.glue_ruzsaZhelezov [IsOrderedAddMonoid α] [DecidableEq α] {A B : Finset α}
    (hA : A.IsAddConvex) (hB : B.IsAddConvex)
    {i j : ℕ} (hi : i + 1 < #B) (hj : j + 1 < #A)
    (hbi : B.orderEmbOfFin rfl ⟨i, by omega⟩ ≤ A.orderEmbOfFin rfl ⟨j, by omega⟩)
    (haj : A.orderEmbOfFin rfl ⟨j + 1, hj⟩ ≤ B.orderEmbOfFin rfl ⟨i + 1, hi⟩) :
    ({x ∈ A | x ≤ A.orderEmbOfFin rfl ⟨j, by omega⟩} ∪
      {y ∈ B | B.orderEmbOfFin rfl ⟨i + 1, hi⟩ ≤ y}).IsAddConvex := by
  let A' := {x ∈ A | x ≤ A.orderEmbOfFin rfl ⟨j, by omega⟩}
  let B' := {y ∈ B | B.orderEmbOfFin rfl ⟨i + 1, hi⟩ ≤ y}
  have hA'info := filter_le_orderEmb (A := A) (j := j) (by omega)
  have hB'info := filter_ge_orderEmb (B := B) (m := i + 1) hi
  have hA'ne : A'.Nonempty :=
    ⟨A.orderEmbOfFin rfl ⟨j, by omega⟩, mem_filter.mpr ⟨orderEmbOfFin_mem A rfl _, le_rfl⟩⟩
  have hB'ne : B'.Nonempty :=
    ⟨B.orderEmbOfFin rfl ⟨i + 1, hi⟩, mem_filter.mpr ⟨orderEmbOfFin_mem B rfl _, le_rfl⟩⟩
  have hA'max : A'.max' hA'ne = A.orderEmbOfFin rfl ⟨j, by omega⟩ :=
    le_antisymm (max'_le A' hA'ne _ fun _ hx ↦ (mem_filter.mp hx).2)
      (le_max' A' _ (mem_filter.mpr ⟨orderEmbOfFin_mem A rfl _, le_rfl⟩))
  have hB'min : B'.min' hB'ne = B.orderEmbOfFin rfl ⟨i + 1, hi⟩ :=
    le_antisymm (min'_le B' _ (mem_filter.mpr ⟨orderEmbOfFin_mem B rfl _, le_rfl⟩))
      (le_min' B' hB'ne _ fun _ hy ↦ (mem_filter.mp hy).2)
  exact glue_ruzsaZhelezov_aux hA hB
    (IsAddConvex.filter_le hA (A.orderEmbOfFin rfl ⟨j, by omega⟩))
    (IsAddConvex.filter_ge hB (B.orderEmbOfFin rfl ⟨i + 1, hi⟩))
    hi hj hbi haj hA'ne hB'ne hA'max hB'min hA'info.1 hB'info.1 hA'info.2 hB'info.2

/-- Direct-value form of the Ruzsa–Zhelezov gluing lemma: given adjacent elements `a₀ < a₁` of
`A` and adjacent elements `b₀ < b₁` of `B` satisfying `b₀ ≤ a₀` and `a₁ ≤ b₁`, the glued union
`{x ∈ A | x ≤ a₀} ∪ {y ∈ B | b₁ ≤ y}` is additively convex. -/
theorem IsAddConvex.glue_of_adjacent_bracket [IsOrderedAddMonoid α] [DecidableEq α]
    {A B : Finset α} (hA : A.IsAddConvex) (hB : B.IsAddConvex)
    {a₀ a₁ b₀ b₁ : α} (ha₀ : a₀ ∈ A) (ha₁ : a₁ ∈ A) (hb₀ : b₀ ∈ B) (hb₁ : b₁ ∈ B)
    (ha_lt : a₀ < a₁) (hb_lt : b₀ < b₁)
    (ha_adj : ∀ x ∈ A, ¬ (a₀ < x ∧ x < a₁)) (hb_adj : ∀ y ∈ B, ¬ (b₀ < y ∧ y < b₁))
    (hba : b₀ ≤ a₀) (hab : a₁ ≤ b₁) :
    ({x ∈ A | x ≤ a₀} ∪ {y ∈ B | b₁ ≤ y}).IsAddConvex := by
  let eA := A.orderEmbOfFin rfl; let eB := B.orderEmbOfFin rfl
  obtain ⟨j, hj0⟩ := exists_orderEmbOfFin_eq ha₀; obtain ⟨j', hj1⟩ := exists_orderEmbOfFin_eq ha₁
  obtain ⟨i, hi0⟩ := exists_orderEmbOfFin_eq hb₀; obtain ⟨i', hi1⟩ := exists_orderEmbOfFin_eq hb₁
  have hjj' : j.1 < j'.1 := eA.lt_iff_lt.mp (by rw [hj0, hj1]; exact ha_lt)
  have hj_succ : j'.1 = j.1 + 1 := by
    by_contra hne
    refine ha_adj (eA ⟨j.1 + 1, by omega⟩) (orderEmbOfFin_mem A rfl _)
      ⟨by rw [← hj0]; exact eA.strictMono (Fin.mk_lt_mk.mpr (by omega)),
        by rw [← hj1]; exact eA.strictMono (Fin.mk_lt_mk.mpr (by omega))⟩
  have hii' : i.1 < i'.1 := eB.lt_iff_lt.mp (by rw [hi0, hi1]; exact hb_lt)
  have hi_succ : i'.1 = i.1 + 1 := by
    by_contra hne
    refine hb_adj (eB ⟨i.1 + 1, by omega⟩) (orderEmbOfFin_mem B rfl _)
      ⟨by rw [← hi0]; exact eB.strictMono (Fin.mk_lt_mk.mpr (by omega)),
        by rw [← hi1]; exact eB.strictMono (Fin.mk_lt_mk.mpr (by omega))⟩
  have hi : i.1 + 1 < #B := hi_succ ▸ i'.2; have hj : j.1 + 1 < #A := hj_succ ▸ j'.2
  have heqA1 : A.orderEmbOfFin rfl ⟨j.1 + 1, hj⟩ = a₁ := by
    rw [show (⟨j.1 + 1, hj⟩ : Fin #A) = j' from Fin.ext hj_succ.symm]; exact hj1
  have heqB1 : B.orderEmbOfFin rfl ⟨i.1 + 1, hi⟩ = b₁ := by
    rw [show (⟨i.1 + 1, hi⟩ : Fin #B) = i' from Fin.ext hi_succ.symm]; exact hi1
  have hglue := IsAddConvex.glue_ruzsaZhelezov hA hB hi hj
    (by change eB i ≤ eA j; rw [hi0, hj0]; exact hba) (by rw [heqA1, heqB1]; exact hab)
  rwa [show A.orderEmbOfFin rfl ⟨j.1, by omega⟩ = a₀ from hj0, heqB1] at hglue

end Gluing

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Non-vacuity witness on `ℝ`: the powers-of-two convex set `{1, 2, 4, 8, 16, 32}` admits a
positive pair matching `M = {(2, 1), (8, 4), (32, 16)}` of cardinality `3` whose restricted
difference set `{1, 4, 16}` is additively convex. -/
theorem isPosPairMatching_witness_real :
    let A : Finset ℝ := geomTwoFinset 6
    let M : Finset (ℝ × ℝ) := {(2, 1), (8, 4), (32, 16)}
    A.IsAddConvex ∧ IsPosPairMatching A M ∧ (matchingDiff M).IsAddConvex ∧ #M = 3 := by
  intro A M
  have hMsub : M ⊆ A ×ˢ A := by
    intro p hp; simp only [M, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp only [mem_product, A, mem_geomTwoFinset_iff]
    · exact ⟨⟨1, by omega, by norm_num⟩, ⟨0, by omega, by norm_num⟩⟩
    · exact ⟨⟨3, by omega, by norm_num⟩, ⟨2, by omega, by norm_num⟩⟩
    · exact ⟨⟨5, by omega, by norm_num⟩, ⟨4, by omega, by norm_num⟩⟩
  have hMpos : IsPosPairMatching A M := by
    refine ⟨⟨hMsub, fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_⟩, fun p hp ↦ ?_⟩
    · simp only [M, mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num
    · simp only [M, mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        first | exact absurd rfl hpq | norm_num
    · simp only [M, mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num
  have hdiff : matchingDiff M = ({1, 4, 16} : Finset ℝ) := by
    ext x; simp only [mem_matchingDiff_iff, M, mem_insert, mem_singleton]
    refine ⟨by rintro ⟨p, rfl | rfl | rfl, rfl⟩ <;> norm_num, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨(2, 1), Or.inl rfl, by norm_num⟩
    · exact ⟨(8, 4), Or.inr (Or.inl rfl), by norm_num⟩
    · exact ⟨(32, 16), Or.inr (Or.inr rfl), by norm_num⟩
  refine ⟨isAddConvex_geomTwoFinset 6, hMpos, ?_, ?_⟩
  · rw [hdiff, isAddConvex_triple_iff (by norm_num) (by norm_num)]; norm_num
  · simp only [M]
    rw [card_insert_of_notMem (by norm_num), card_insert_of_notMem (by norm_num), card_singleton]

/-- Separation witness on `ℤ`: `{1, 2, 3}` is weakly additively convex but not additively
convex. -/
theorem isWeaklyAddConvex_and_not_isAddConvex_witness_int :
    IsWeaklyAddConvex ({1, 2, 3} : Finset ℤ) ∧ ¬ ({1, 2, 3} : Finset ℤ).IsAddConvex := by
  refine ⟨?_, not_isAddConvex_witness_int⟩
  let f : Fin 3 → ℤ := ![1, 2, 3]
  have hf : StrictMono f := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f]
  have himg : ({1, 2, 3} : Finset ℤ) = Finset.univ.image f := by decide
  obtain ⟨hcard, hval⟩ := orderEmbOfFin_image_univ hf
  rw [himg]; intro i hi
  rw [hval (i + 1) (by omega) (by omega), hval i (by omega) (by omega), hval (i + 2) hi (by omega)]
  have hi0 : i = 0 := by omega
  subst hi0; simp [f]

/-- Positive witness for `HasFourConsecAP`: `{1, 2, 3, 4} ⊆ ℤ` is weakly additively convex
and contains four consecutive terms in arithmetic progression. -/
theorem hasFourConsecAP_witness_int :
    IsWeaklyAddConvex ({1, 2, 3, 4} : Finset ℤ) ∧ HasFourConsecAP ({1, 2, 3, 4} : Finset ℤ) := by
  let f : Fin 4 → ℤ := ![1, 2, 3, 4]
  have hf : StrictMono f := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f]
  have himg : ({1, 2, 3, 4} : Finset ℤ) = Finset.univ.image f := by decide
  obtain ⟨hcard, hval⟩ := orderEmbOfFin_image_univ hf
  rw [himg]; refine ⟨fun i hi ↦ ?_, ⟨0, by omega, ?_, ?_⟩⟩
  · rw [hval (i + 1) (by omega) (by omega), hval i (by omega) (by omega),
      hval (i + 2) hi (by omega)]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [f]
  · rw [hval 1 (by omega) (by omega), hval 0 (by omega) (by omega), hval 2 (by omega) (by omega)]
    simp [f]
  · rw [hval 2 (by omega) (by omega), hval 1 (by omega) (by omega), hval 3 (by omega) (by omega)]
    simp [f]

/-- Negative witness for `HasFourConsecAP`: `{1, 2, 3, 5, 7} ⊆ ℤ` is weakly additively
convex (with repeated gaps `1, 1, 2, 2`) yet contains no four consecutive terms in arithmetic
progression. -/
theorem not_hasFourConsecAP_witness_int :
    IsWeaklyAddConvex ({1, 2, 3, 5, 7} : Finset ℤ) ∧
      ¬ HasFourConsecAP ({1, 2, 3, 5, 7} : Finset ℤ) := by
  let f : Fin 5 → ℤ := ![1, 2, 3, 5, 7]
  have hf : StrictMono f := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f]
  have himg : ({1, 2, 3, 5, 7} : Finset ℤ) = Finset.univ.image f := by decide
  obtain ⟨hcard, hval⟩ := orderEmbOfFin_image_univ hf
  rw [himg]; refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [hval (i + 1) (by omega) (by omega), hval i (by omega) (by omega),
      hval (i + 2) hi (by omega)]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [f]
  · rintro ⟨i, hi, h1, h2⟩
    rw [hval (i + 1) (by omega) (by omega), hval i (by omega) (by omega),
      hval (i + 2) (by omega) (by omega)] at h1
    rw [hval (i + 2) (by omega) (by omega), hval (i + 1) (by omega) (by omega),
      hval (i + 3) hi (by omega)] at h2
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [f] at h1 h2

end Witnesses

end Papers.arxiv_2309_07527
