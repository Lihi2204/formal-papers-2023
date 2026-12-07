module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danai Deligeorgaki, Daniel McGinnis, Andrés
   R. Vindas-Meléndez, "Ehrhart Bounds for Panhandle and Paving Matroids through Enumeration of
   Chain Forests", arXiv:2311.01640, https://arxiv.org/abs/2311.01640, DOI:
   https://doi.org/10.1137/25m1738103. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.SplitLengths

import Mathlib.RingTheory.Binomial

/-!
# Ordered Chain Forests and Block Statistics

Formalization of ordered chain forests, block leaders and trailers, natural ordering, block and
forest weights, the trailer-count statistic $\gamma(\mathcal{F}, \ell)$, and the finite families
$\mathsf{CF}(q, s, k)$ and $\mathsf{CF}(q, s, k, \ell, m)$ from Section 2 of Danai Deligeorgaki,
Daniel McGinnis, and Andrés R. Vindas-Meléndez, *"Ehrhart Bounds for Panhandle and Paving Matroids
through Enumeration of Chain Forests"* (`arXiv:2311.01640v3`), proved under standard Lean axioms.

## Main declarations

- `IsOrderedChainForest`, `leader`, `trailer`, `IsNaturallyOrdered`, `blockWeight`,
  `forestWeight`, `gamma`, `allForests`, `cfSet`, `cfRefinedSet`.
- `cfSet_eq_biUnion_cfRefinedSet`, `card_cfSet_eq_sum_cfRefinedSet`.
- `example_chainForests`, `example_gamma_values`.

## Source correspondence

Anchored to `SecondArxivSubmission.tex` (`arXiv:2311.01640v3`):

- Lines 595–622: `IsOrderedChainForest`, `leader`, `trailer`,
  `IsNaturallyOrdered`, `blockWeight`, `forestWeight`, `example_chainForests`.
- Lines 624–632 ($\gamma(\mathcal{F}, \ell)$ and example): `gamma`, `gamma_eq_countP_finRange`,
  `gamma_eq_card_filter_Icc`, `gamma_zero_eq_length`, `gamma_le_length`, `one_le_gamma_of_lt`,
  `example_gamma_values`.
- Lines 637–640 and 667–670 ($\mathsf{CF}(q, s, k)$ and $\mathsf{CF}(q, s, k, \ell, m)$):
  `allForests`, `cfSet`, `cfRefinedSet`, `cfSet_eq_biUnion_cfRefinedSet`,
  `card_cfSet_eq_sum_cfRefinedSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_01640

/-! ### Ordered chain forests of `[s]` -/

/-- An ordered chain forest of `[s] = {1, ..., s}` is a sequence of nonempty blocks whose
concatenation is a permutation of `[1, ..., s]`. -/
def IsOrderedChainForest (s : ℕ) (F : List (List ℕ)) : Prop :=
  (∀ B ∈ F, B ≠ []) ∧ F.flatten.Perm (List.range' 1 s)

/-- Definitional unfolding of `IsOrderedChainForest`. -/
theorem isOrderedChainForest_def (s : ℕ) (F : List (List ℕ)) :
    IsOrderedChainForest s F =
      ((∀ B ∈ F, B ≠ []) ∧ F.flatten.Perm (List.range' 1 s)) := by rfl

/-- Characterization of `IsOrderedChainForest s F`. -/
@[simp, grind =]
theorem isOrderedChainForest_iff (s : ℕ) (F : List (List ℕ)) :
    IsOrderedChainForest s F ↔ (∀ B ∈ F, B ≠ []) ∧ F.flatten.Perm (List.range' 1 s) := by rfl

/-- Decidability of `IsOrderedChainForest s F`. -/
instance instDecidableIsOrderedChainForest (s : ℕ) (F : List (List ℕ)) :
    Decidable (IsOrderedChainForest s F) :=
  decidable_of_iff _ (isOrderedChainForest_iff s F).symm

/-- The flattened list of an ordered chain forest has no duplicate entries. -/
theorem IsOrderedChainForest.nodup_flatten {s : ℕ} {F : List (List ℕ)}
    (hF : IsOrderedChainForest s F) : F.flatten.Nodup :=
  (hF.2.nodup_iff).mpr List.nodup_range'

/-- The flattened list of an ordered chain forest of `[s]` has length `s`. -/
theorem IsOrderedChainForest.length_flatten {s : ℕ} {F : List (List ℕ)}
    (hF : IsOrderedChainForest s F) : F.flatten.length = s := by
  simpa [List.length_range'] using hF.2.length_eq

/-- Every element of a block in an ordered chain forest of `[s]` lies in `Finset.Icc 1 s`. -/
theorem IsOrderedChainForest.mem_Icc {s : ℕ} {F : List (List ℕ)}
    (hF : IsOrderedChainForest s F) {B : List ℕ} (hB : B ∈ F) {x : ℕ} (hx : x ∈ B) :
    x ∈ Finset.Icc 1 s := by
  have hxflat : x ∈ F.flatten := List.mem_flatten.mpr ⟨B, hB, hx⟩
  have hxrange : x ∈ List.range' 1 s := hF.2.subset hxflat
  rcases List.mem_range'.mp hxrange with ⟨i, hi, rfl⟩
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- The blocks of an ordered chain forest are pairwise distinct. -/
theorem IsOrderedChainForest.nodup_blocks {s : ℕ} {F : List (List ℕ)}
    (hF : IsOrderedChainForest s F) : F.Nodup := by
  have haux : ∀ G : List (List ℕ), (∀ B ∈ G, B ≠ []) → G.flatten.Nodup → G.Nodup := by
    intro G hne hnd
    induction G with
    | nil => simp
    | cons B rest ih =>
      rw [List.flatten_cons, List.nodup_append] at hnd
      rw [List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ih (fun C hC ↦ hne C (List.mem_cons_of_mem _ hC)) hnd.2.1⟩
      cases B with
      | nil => exact hne [] List.mem_cons_self rfl
      | cons a bs =>
        exact hnd.2.2 a List.mem_cons_self a (List.mem_flatten.mpr ⟨a :: bs, hmem,
          List.mem_cons_self⟩) rfl
  exact haux F hF.1 hF.nodup_flatten

/-- The number of blocks in an ordered chain forest of `[s]` is at most `s`. -/
theorem IsOrderedChainForest.length_le {s : ℕ} {F : List (List ℕ)}
    (hF : IsOrderedChainForest s F) : F.length ≤ s := by
  have hsum : ∀ (G : List (List ℕ)), (∀ B ∈ G, B ≠ []) → G.length ≤ (G.map List.length).sum := by
    intro G hG
    induction G with
    | nil => simp
    | cons B rest ih =>
      have hB : 1 ≤ B.length := List.length_pos_of_ne_nil (hG B List.mem_cons_self)
      have hrest := ih fun C hC ↦ hG C (List.mem_cons_of_mem _ hC)
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  exact (hsum F hF.1).trans_eq (by rw [← List.length_flatten, hF.length_flatten])

/-- The leader (first element) of a block, defaulting to `0` on the empty list. -/
def leader (B : List ℕ) : ℕ := B.headD 0

/-- Definitional unfolding of `leader`. -/
theorem leader_def (B : List ℕ) : leader B = B.headD 0 := by rfl

@[simp]
theorem leader_nil : leader [] = 0 := by rfl

@[simp, grind =]
theorem leader_cons (a : ℕ) (bs : List ℕ) : leader (a :: bs) = a := by rfl

/-- For a nonempty block `B`, `leader B` equals `B.head hB`. -/
theorem leader_eq_head {B : List ℕ} (hB : B ≠ []) : leader B = B.head hB := by
  cases B with
  | nil => exact absurd rfl hB
  | cons _ _ => rfl

/-- For a nonempty block `B`, `leader B` is an element of `B`. -/
theorem leader_mem {B : List ℕ} (hB : B ≠ []) : leader B ∈ B := by
  rw [leader_eq_head hB]
  exact List.head_mem hB

/-- The trailer (last element) of a block, defaulting to `0` on the empty list. -/
def trailer (B : List ℕ) : ℕ := B.getLastD 0

/-- Definitional unfolding of `trailer`. -/
theorem trailer_def (B : List ℕ) : trailer B = B.getLastD 0 := by rfl

@[simp]
theorem trailer_nil : trailer [] = 0 := by rfl

@[simp, grind =]
theorem trailer_singleton (a : ℕ) : trailer [a] = a := by rfl

/-- For a list with at least two elements, `trailer` drops the head. -/
theorem trailer_cons_cons (a b : ℕ) (bs : List ℕ) :
    trailer (a :: b :: bs) = trailer (b :: bs) := by rfl

/-- For a nonempty block `B`, `trailer B` equals `B.getLast hB`. -/
theorem trailer_eq_getLast {B : List ℕ} (hB : B ≠ []) : trailer B = B.getLast hB := by
  cases B with
  | nil => exact absurd rfl hB
  | cons a bs =>
    induction bs generalizing a with
    | nil => rfl
    | cons b bs ih =>
      simpa [trailer_cons_cons] using ih b (List.cons_ne_nil b bs)

/-- For a nonempty block `B`, `trailer B` is an element of `B`. -/
theorem trailer_mem {B : List ℕ} (hB : B ≠ []) : trailer B ∈ B := by
  rw [trailer_eq_getLast hB]
  exact List.getLast_mem hB

/-- An ordered chain forest is naturally ordered when its block leaders are strictly increasing. -/
def IsNaturallyOrdered (F : List (List ℕ)) : Prop :=
  (F.map leader).Pairwise (· < ·)

/-- Definitional unfolding of `IsNaturallyOrdered`. -/
theorem isNaturallyOrdered_def (F : List (List ℕ)) :
    IsNaturallyOrdered F = (F.map leader).Pairwise (· < ·) := by rfl

/-- Characterization of `IsNaturallyOrdered F`. -/
@[simp, grind =]
theorem isNaturallyOrdered_iff (F : List (List ℕ)) :
    IsNaturallyOrdered F ↔ (F.map leader).Pairwise (· < ·) := by rfl

/-- Decidability of `IsNaturallyOrdered F`. -/
instance instDecidableIsNaturallyOrdered (F : List (List ℕ)) :
    Decidable (IsNaturallyOrdered F) :=
  decidable_of_iff _ (isNaturallyOrdered_iff F).symm

/-- The weight of a block `B` is the number of elements in `B` strictly less than its leader. -/
def blockWeight (B : List ℕ) : ℕ :=
  match B with
  | [] => 0
  | a :: bs => bs.countP (fun x ↦ decide (x < a))

/-- Definitional unfolding of `blockWeight`. -/
theorem blockWeight_def (B : List ℕ) :
    blockWeight B = match B with | [] => 0 | a :: bs => bs.countP (fun x ↦ decide (x < a)) := by
  rfl

@[simp]
theorem blockWeight_nil : blockWeight [] = 0 := by rfl

@[simp, grind =]
theorem blockWeight_cons (a : ℕ) (bs : List ℕ) :
    blockWeight (a :: bs) = bs.countP (fun x ↦ decide (x < a)) := by rfl

/-- The weight of a nonempty block is strictly less than its length. -/
theorem blockWeight_lt_length {B : List ℕ} (hB : B ≠ []) : blockWeight B < B.length := by
  cases B with
  | nil => exact absurd rfl hB
  | cons _ _ => exact Nat.lt_succ_of_le List.countP_le_length

/-- A nonempty block has weight `0` if and only if its leader is at most every element in it. -/
theorem blockWeight_eq_zero_iff_forall_le {B : List ℕ} (hB : B ≠ []) :
    blockWeight B = 0 ↔ ∀ x ∈ B, leader B ≤ x := by
  cases B with
  | nil => exact absurd rfl hB
  | cons a bs =>
    simp only [blockWeight_cons, leader_cons, List.countP_eq_zero,
      Bool.not_eq_true, decide_eq_false_iff_not, not_lt, List.mem_cons, forall_eq_or_imp, le_refl,
      true_and]

/-- The weight of an ordered chain forest is the sum of the weights of its blocks. -/
def forestWeight (F : List (List ℕ)) : ℕ :=
  (F.map blockWeight).sum

/-- Definitional unfolding of `forestWeight`. -/
theorem forestWeight_def (F : List (List ℕ)) :
    forestWeight F = (F.map blockWeight).sum := by rfl

@[simp]
theorem forestWeight_nil : forestWeight [] = 0 := by rfl

@[simp, grind =]
theorem forestWeight_cons (B : List ℕ) (F : List (List ℕ)) :
    forestWeight (B :: F) = blockWeight B + forestWeight F := by rfl

@[simp]
theorem forestWeight_append (F₁ F₂ : List (List ℕ)) :
    forestWeight (F₁ ++ F₂) = forestWeight F₁ + forestWeight F₂ := by
  simp [forestWeight_def]

/-- `gamma F l` counts how many trailers of `F` appear strictly after position `l`
(1-indexed cumulative block-length positions). -/
def gamma (F : List (List ℕ)) (l : ℕ) : ℕ :=
  (F.scanl (fun acc B ↦ acc + B.length) 0).tail.countP (fun p ↦ decide (l < p))

/-- Definitional unfolding of `gamma`. -/
theorem gamma_def (F : List (List ℕ)) (l : ℕ) :
    gamma F l =
      (F.scanl (fun acc B ↦ acc + B.length) 0).tail.countP (fun p ↦ decide (l < p)) := by rfl

private lemma scanl_length_tail_eq_map (F : List (List ℕ)) (a : ℕ) :
    (F.scanl (fun acc B ↦ acc + B.length) a).tail =
      (List.finRange F.length).map (fun j ↦ a + ((F.take (j.1 + 1)).map List.length).sum) := by
  induction F generalizing a with
  | nil => simp
  | cons B rest ih =>
    have hhead :
        ∀ (G : List (List ℕ)) (b : ℕ),
          G.scanl (fun acc C ↦ acc + C.length) b =
            b :: (G.scanl (fun acc C ↦ acc + C.length) b).tail := by
      intro G b
      cases G <;> simp
    rw [List.scanl_cons, List.tail_cons, hhead rest (a + B.length), ih (a + B.length)]
    rw [List.length_cons, List.finRange_succ, List.map_cons, List.map_map]
    simp only [Fin.val_zero, Nat.zero_add, List.take_succ_cons, List.take_zero, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Function.comp_def, Fin.val_succ,
      Nat.add_assoc]

/-- Prefix-sum characterization of `gamma F l` over `List.finRange F.length`. -/
theorem gamma_eq_countP_finRange (F : List (List ℕ)) (l : ℕ) :
    gamma F l =
      (List.finRange F.length).countP
        (fun j ↦ decide (l < ((F.take (j.1 + 1)).map List.length).sum)) := by
  rw [gamma_def, scanl_length_tail_eq_map, List.countP_map]
  simp [Function.comp_def]

/-- `gamma` depends only on the sequence of block lengths `F.map List.length`. -/
theorem gamma_eq_of_map_length_eq {F G : List (List ℕ)}
    (hlen : F.map List.length = G.map List.length) (l : ℕ) :
    gamma F l = gamma G l := by
  have hFlen : F.length = G.length := by
    simpa [List.length_map] using congrArg List.length hlen
  rw [gamma_eq_countP_finRange, gamma_eq_countP_finRange]
  have htake : ∀ n : ℕ, (F.take n).map List.length = (G.take n).map List.length := by
    intro n
    rw [List.map_take, List.map_take, hlen]
  rw [hFlen]
  congr 1
  ext j
  simp [htake]

/-- Set-cardinality characterization of `gamma F l` matching
`|{j ∈ [k] | ∑_{i=1}^j |B_i| > l}|`. -/
theorem gamma_eq_card_filter_Icc (F : List (List ℕ)) (l : ℕ) :
    gamma F l =
      ((Finset.Icc 1 F.length).filter
        fun j ↦ l < ((F.take j).map List.length).sum).card := by
  rw [gamma_eq_countP_finRange, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange F.length).filter _)]
  refine Finset.card_bij (fun j _ ↦ j.1 + 1) ?_ ?_ ?_
  · intro j hj
    rw [List.mem_toFinset, List.mem_filter] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.succ_pos _, j.isLt⟩, decide_eq_true_eq.mp hj.2⟩
  · intro j₁ _ j₂ _ heq
    exact Fin.ext (by omega)
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm1, hm2⟩, hpred⟩
    refine ⟨⟨m - 1, by omega⟩, ?_, Nat.sub_add_cancel hm1⟩
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨List.mem_finRange _, decide_eq_true_eq.mpr ?_⟩
    simpa [Nat.sub_add_cancel hm1] using hpred

/-- For any forest `F` and threshold `l`, `gamma F l ≤ F.length`. -/
theorem gamma_le_length (F : List (List ℕ)) (l : ℕ) : gamma F l ≤ F.length := by
  rw [gamma_eq_countP_finRange]
  exact List.countP_le_length.trans_eq List.length_finRange

/-- When all blocks of `F` are nonempty, every trailer lies past position `0`,
so `gamma F 0 = F.length`. -/
theorem gamma_zero_eq_length {F : List (List ℕ)} (hF : ∀ B ∈ F, B ≠ []) :
    gamma F 0 = F.length := by
  cases F with
  | nil => simp [gamma_def]
  | cons B rest =>
    rw [gamma_eq_countP_finRange, List.countP_eq_length_filter, List.filter_eq_self.mpr]
    · exact List.length_finRange
    · intro j _
      rw [decide_eq_true_eq]
      have hBpos : 0 < B.length := List.length_pos_of_ne_nil (hF B List.mem_cons_self)
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      omega

/-- If `l < F.flatten.length`, at least the final trailer appears after position `l`. -/
theorem one_le_gamma_of_lt {F : List (List ℕ)} {l : ℕ} (hl : l < F.flatten.length) :
    1 ≤ gamma F l := by
  rw [gamma_eq_countP_finRange, List.countP_eq_length_filter]
  have hFne : 0 < F.length := by
    by_contra h0
    have hFeq : F = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hFeq] at hl
  let lastJ : Fin F.length := ⟨F.length - 1, Nat.sub_lt hFne Nat.one_pos⟩
  have hmem : lastJ ∈ (List.finRange F.length).filter
      (fun j ↦ decide (l < ((F.take (j.1 + 1)).map List.length).sum)) := by
    rw [List.mem_filter]
    refine ⟨List.mem_finRange lastJ, ?_⟩
    rw [decide_eq_true_eq]
    have htake : F.take (lastJ.1 + 1) = F := by
      rw [List.take_of_length_le]
      dsimp only [lastJ]
      omega
    rw [htake, ← List.length_flatten]
    exact hl
  exact List.length_pos_of_mem hmem

/-- Concrete finite set of all ordered chain forests of `[s]`. -/
def allForests (s : ℕ) : Finset (List (List ℕ)) :=
  (List.range' 1 s).permutations.toFinset.biUnion fun π ↦
    (Finset.univ : Finset (Composition s)).image fun c ↦ c.blocks.splitLengths π

/-- Definitional unfolding of `allForests`. -/
theorem allForests_def (s : ℕ) :
    allForests s =
      (List.range' 1 s).permutations.toFinset.biUnion fun π ↦
        (Finset.univ : Finset (Composition s)).image fun c ↦ c.blocks.splitLengths π := by rfl

private lemma splitLengths_map_length_flatten {α : Type*} (F : List (List α)) :
    (F.map List.length).splitLengths F.flatten = F := by
  induction F with
  | nil => simp
  | cons B rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.splitLengths_cons, List.take_left,
      List.drop_left, ih]

/-- Membership in `allForests s` characterizes `IsOrderedChainForest s`. -/
@[simp, grind =]
theorem mem_allForests_iff {s : ℕ} {F : List (List ℕ)} :
    F ∈ allForests s ↔ IsOrderedChainForest s F := by
  rw [allForests_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨π, hπ, hF⟩
    rw [List.mem_toFinset, List.mem_permutations] at hπ
    rw [Finset.mem_image] at hF
    rcases hF with ⟨c, -, rfl⟩
    have hlen : π.length = s := by simpa [List.length_range'] using hπ.length_eq
    have hsum : c.blocks.sum = s := c.blocks_sum
    refine ⟨fun B hB ↦ ?_, ?_⟩
    · have hBlen : B.length ∈ (c.blocks.splitLengths π).map List.length := List.mem_map_of_mem hB
      rw [List.map_splitLengths_length π c.blocks (by omega)] at hBlen
      exact List.ne_nil_of_length_pos (c.blocks_pos hBlen)
    · rw [List.flatten_splitLengths π c.blocks (by omega)]
      exact hπ
  · intro hF
    refine ⟨F.flatten, ?_, ?_⟩
    · rw [List.mem_toFinset, List.mem_permutations]
      exact hF.2
    · rw [Finset.mem_image]
      refine ⟨⟨F.map List.length, fun hi ↦ ?_, ?_⟩, Finset.mem_univ _, ?_⟩
      · rcases List.mem_map.mp hi with ⟨B, hB, rfl⟩
        exact List.length_pos_of_ne_nil (hF.1 B hB)
      · rw [← List.length_flatten, hF.length_flatten]
      · exact splitLengths_map_length_flatten F

/-- `cfSet q s k` is the finite set of naturally ordered chain forests of `[s]` with `k` blocks
and total weight `q`. -/
def cfSet (q s k : ℕ) : Finset (List (List ℕ)) :=
  (allForests s).filter fun F ↦ F.length = k ∧ IsNaturallyOrdered F ∧ forestWeight F = q

/-- Definitional unfolding of `cfSet`. -/
theorem cfSet_def (q s k : ℕ) :
    cfSet q s k =
      (allForests s).filter fun F ↦ F.length = k ∧ IsNaturallyOrdered F ∧ forestWeight F = q := by
  rfl

/-- Membership characterization for `cfSet q s k`. -/
@[simp, grind =]
theorem mem_cfSet_iff {q s k : ℕ} {F : List (List ℕ)} :
    F ∈ cfSet q s k ↔
      IsOrderedChainForest s F ∧ F.length = k ∧ IsNaturallyOrdered F ∧ forestWeight F = q := by
  simp [cfSet_def]

/-- `cfRefinedSet q s k l m` is the subset of `cfSet q s k` consisting of forests `F` with
`gamma F l = m`. -/
def cfRefinedSet (q s k l m : ℕ) : Finset (List (List ℕ)) :=
  (cfSet q s k).filter fun F ↦ gamma F l = m

/-- Definitional unfolding of `cfRefinedSet`. -/
theorem cfRefinedSet_def (q s k l m : ℕ) :
    cfRefinedSet q s k l m = (cfSet q s k).filter fun F ↦ gamma F l = m := by rfl

/-- Membership characterization for `cfRefinedSet q s k l m`. -/
@[simp, grind =]
theorem mem_cfRefinedSet_iff {q s k l m : ℕ} {F : List (List ℕ)} :
    F ∈ cfRefinedSet q s k l m ↔
      IsOrderedChainForest s F ∧ F.length = k ∧ IsNaturallyOrdered F ∧ forestWeight F = q ∧
        gamma F l = m := by
  simp [cfRefinedSet_def, and_assoc]

/-- Refined chain forest sets for distinct values of `m` are pairwise disjoint. -/
theorem pairwise_disjoint_cfRefinedSet (q s k l : ℕ) :
    Pairwise fun m₁ m₂ ↦ Disjoint (cfRefinedSet q s k l m₁) (cfRefinedSet q s k l m₂) := by
  intro m₁ m₂ hne
  rw [Finset.disjoint_left]
  intro F h1 h2
  rw [mem_cfRefinedSet_iff] at h1 h2
  exact hne (h1.2.2.2.2.symm.trans h2.2.2.2.2)

/-- For `l < s`, `cfSet q s k` partitions as the disjoint union of `cfRefinedSet q s k l m`
over `m ∈ Finset.Icc 1 k`. -/
theorem cfSet_eq_biUnion_cfRefinedSet (q s k : ℕ) {l : ℕ} (hl : l < s) :
    cfSet q s k = (Finset.Icc 1 k).biUnion fun m ↦ cfRefinedSet q s k l m := by
  ext F
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_cfRefinedSet_iff, mem_cfSet_iff]
  constructor
  · rintro ⟨hF, hlen, hnat, hwt⟩
    refine ⟨gamma F l, ⟨?_, ?_⟩, hF, hlen, hnat, hwt, rfl⟩
    · exact one_le_gamma_of_lt (by simpa [hF.length_flatten] using hl)
    · simpa [hlen] using gamma_le_length F l
  · rintro ⟨_, _, hF, hlen, hnat, hwt, -⟩
    exact ⟨hF, hlen, hnat, hwt⟩

/-- For `l < s`, the cardinality of `cfSet q s k` is the sum of the cardinalities of
`cfRefinedSet q s k l m` over `m ∈ Finset.Icc 1 k`. -/
theorem card_cfSet_eq_sum_cfRefinedSet (q s k : ℕ) {l : ℕ} (hl : l < s) :
    (cfSet q s k).card = ∑ m ∈ Finset.Icc 1 k, (cfRefinedSet q s k l m).card := by
  conv_lhs => rw [cfSet_eq_biUnion_cfRefinedSet q s k hl]
  exact Finset.card_biUnion ((pairwise_disjoint_cfRefinedSet q s k l).set_pairwise _)

/-- Verification of the chain forest examples: `[1,3][4,2][5]`, `[4,2][1,3][5]`,
`[3,1][4,2][5]`, and `[1,3][5,2,4][7,6][8]`. -/
theorem example_chainForests :
    let F₁ : List (List ℕ) := [[1, 3], [4, 2], [5]]
    let F₂ : List (List ℕ) := [[4, 2], [1, 3], [5]]
    let F₃ : List (List ℕ) := [[3, 1], [4, 2], [5]]
    let F₄ : List (List ℕ) := [[1, 3], [5, 2, 4], [7, 6], [8]]
    IsOrderedChainForest 5 F₁ ∧ IsNaturallyOrdered F₁ ∧ F₁ ∈ cfSet 1 5 3 ∧
      IsOrderedChainForest 5 F₂ ∧ ¬ IsNaturallyOrdered F₂ ∧ F₁ ≠ F₂ ∧
      IsOrderedChainForest 5 F₃ ∧ F₃ ≠ F₁ ∧ F₃ ∈ cfSet 2 5 3 ∧
      IsOrderedChainForest 8 F₄ ∧ F₄ ∈ cfSet 3 8 4 ∧
        F₄.map blockWeight = [0, 2, 1, 0] ∧ forestWeight F₄ = 3 := by
  dsimp only
  simp only [mem_cfSet_iff]
  decide

/-- Verification of `gamma` on `[1, 3][4, 2][5]` for `l = 0, 1, 2, 3, 4`. -/
theorem example_gamma_values :
    let F₁ : List (List ℕ) := [[1, 3], [4, 2], [5]]
    gamma F₁ 0 = 3 ∧ gamma F₁ 1 = 3 ∧ gamma F₁ 2 = 2 ∧ gamma F₁ 3 = 2 ∧ gamma F₁ 4 = 1 ∧
      F₁ ∈ cfRefinedSet 1 5 3 2 2 := by
  dsimp only
  simp only [mem_cfRefinedSet_iff, gamma_eq_countP_finRange]
  decide

end Papers.arxiv_2311_01640
