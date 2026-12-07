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

public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Papers.arxiv_2311_01640.ChainForests

import Mathlib.Data.Nat.Choose.Basic

/-!
# Valued, Distinguished, and Upper-Bound Chain Forests

Formalization of valued ordered chain forests, $A$-distinguished ordered chain forests ($DCF$),
and the Section 5 upper-bound chain forest families $\mathsf{CF}^1$ and $DCF^1$ (reusing
`Combinatorics.weakCompositions` from `PaperLib.Combinatorics.Enumerative.WeakComposition`)
from Danai Deligeorgaki, Daniel McGinnis, and Andrés R. Vindas-Meléndez, *"Ehrhart Bounds for
Panhandle and Paving Matroids through Enumeration of Chain Forests"* (`arXiv:2311.01640v3`),
proved under standard Lean axioms.

## Main declarations

- **Valued and `A`-distinguished ordered chain forests**:
  `valuedForestWeight`, `card_weakCompositions`,
  `nonDistPart`, `distPart`, `distinguishedBlockCount`, `IsADistinguished`,
  `dcfSet`, `dcfRefinedSet`, `example_aDistinguished`.
- **Upper-bound chain forests (`CF^1` and `DCF^1`)**:
  `HasLeaderAtPos`, `IsCFOneForest`, `cfOneSet`, `dcfOneSet`.

## Source correspondence

Anchored to `SecondArxivSubmission.tex` (`arXiv:2311.01640v3`):

- Lines 693–751 (`\label{A-dist forests}`, $DCF(q, s)$, $DCF(q, s, k, \ell, m)$):
  `valuedForestWeight`, `card_weakCompositions`, `nonDistPart`, `distPart`,
  `distinguishedBlockCount`, `IsADistinguished`, `dcfSet`, `dcfRefinedSet`,
  `example_aDistinguished`.
- Lines 1457–1466 and 1485–1493 ($\mathsf{CF}^1$, $DCF^1$):
  `HasLeaderAtPos`, `IsCFOneForest`, `cfOneSet`, `dcfOneSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_01640

/-- Total weight of a valued ordered chain forest `(F, v)`, defined as `forestWeight F + v.sum`. -/
def valuedForestWeight (F : List (List ℕ)) (v : List ℕ) : ℕ :=
  forestWeight F + v.sum

/-- Definitional unfolding of `valuedForestWeight`. -/
theorem valuedForestWeight_def :
    valuedForestWeight = fun (F : List (List ℕ)) (v : List ℕ) ↦ forestWeight F + v.sum := by rfl

@[simp, grind =]
theorem valuedForestWeight_apply (F : List (List ℕ)) (v : List ℕ) :
    valuedForestWeight F v = forestWeight F + v.sum := by rfl

/-- Stars-and-bars cardinality of `Combinatorics.weakCompositions k r` for `1 ≤ k`:
`(Combinatorics.weakCompositions k r).card = Nat.choose (k - 1 + r) (k - 1)`. -/
theorem card_weakCompositions {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    (Combinatorics.weakCompositions k r).card = Nat.choose (k - 1 + r) (k - 1) := by
  have hmain : ∀ (m r : ℕ),
      (Combinatorics.weakCompositions (m + 1) r).card = Nat.choose (m + r) m := by
    intro m
    induction m with
    | zero =>
      intro r
      rw [Combinatorics.weakCompositions_succ_left, Finset.card_biUnion]
      · have h1 : ∀ a ∈ Finset.range (r + 1),
            ((Combinatorics.weakCompositions 0 (r - a)).image (List.cons a)).card =
              if a = r then 1 else 0 := by
          intro a ha
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2)]
          rw [Combinatorics.weakCompositions_zero_left]
          have : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          by_cases har : a = r <;> simp [har, show r - a = 0 ↔ a = r by omega]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
        have hmem : r ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), Nat.zero_add, Nat.choose_zero_right]
      · intro a₁ _ a₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro v hv₁ hv₂
        simp only [Finset.mem_image] at hv₁ hv₂
        rcases hv₁ with ⟨_, _, rfl⟩
        rcases hv₂ with ⟨_, _, heq⟩
        exact hne (List.cons.inj heq).1.symm
    | succ m ih =>
      intro r
      rw [Combinatorics.weakCompositions_succ_left, Finset.card_biUnion]
      · have hsum : ∑ a ∈ Finset.range (r + 1),
            ((Combinatorics.weakCompositions (m + 1) (r - a)).image (List.cons a)).card =
            ∑ b ∈ Finset.range (r + 1), Nat.choose (m + b) m := by
          rw [← Finset.sum_flip]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [Finset.mem_range] at ha
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
            Nat.sub_sub_self (by omega), ih a]
        rw [hsum]
        clear hsum
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [Finset.sum_range_succ, ihr,
            show m + 1 + (r + 1) = (m + r + 1) + 1 by omega,
            Nat.choose_succ_succ, Nat.succ_eq_add_one,
            show m + 1 + r = m + r + 1 by omega,
            show m + (r + 1) = m + r + 1 by omega, Nat.add_comm]
      · intro a₁ _ a₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro v hv₁ hv₂
        simp only [Finset.mem_image] at hv₁ hv₂
        rcases hv₁ with ⟨_, _, rfl⟩
        rcases hv₂ with ⟨_, _, heq⟩
        exact hne (List.cons.inj heq).1.symm
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  simpa using hmain m r

/-- Non-distinguished prefix blocks of `F` with respect to `A`: blocks disjoint from `A`. -/
def nonDistPart (F : List (List ℕ)) (A : Finset ℕ) : List (List ℕ) :=
  F.filter fun B ↦ decide (∀ x ∈ B, x ∉ A)

/-- Distinguished suffix blocks of `F` with respect to `A`: blocks contained in `A`. -/
def distPart (F : List (List ℕ)) (A : Finset ℕ) : List (List ℕ) :=
  F.filter fun B ↦ decide (∀ x ∈ B, x ∈ A)

/-- Number `|B_A(F)|` of blocks of `F` consisting solely of elements of `A`. -/
def distinguishedBlockCount (F : List (List ℕ)) (A : Finset ℕ) : ℕ :=
  (distPart F A).length

theorem nonDistPart_def (F : List (List ℕ)) (A : Finset ℕ) :
    nonDistPart F A = F.filter fun B ↦ decide (∀ x ∈ B, x ∉ A) := by rfl

theorem distPart_def (F : List (List ℕ)) (A : Finset ℕ) :
    distPart F A = F.filter fun B ↦ decide (∀ x ∈ B, x ∈ A) := by rfl

theorem distinguishedBlockCount_def (F : List (List ℕ)) (A : Finset ℕ) :
    distinguishedBlockCount F A = (distPart F A).length := by rfl

@[simp]
theorem distPart_empty (F : List (List ℕ)) (hF : ∀ B ∈ F, B ≠ []) :
    distPart F ∅ = [] := by
  rw [distPart_def, List.filter_eq_nil_iff]
  intro B hB
  simp only [Finset.notMem_empty, decide_eq_true_eq, not_forall]
  cases B with
  | nil => exact absurd rfl (hF [] hB)
  | cons a _ => exact ⟨a, List.mem_cons_self, not_false⟩

@[simp]
theorem distinguishedBlockCount_empty {F : List (List ℕ)} (hF : ∀ B ∈ F, B ≠ []) :
    distinguishedBlockCount F ∅ = 0 := by
  simp [distinguishedBlockCount_def, distPart_empty F hF]

/-- `(F, A)` is an `A`-distinguished ordered chain forest of `[s]` when `F` is an ordered chain
forest of `[s]`, `A ⊆ [s]`, `F` splits as `nonDistPart F A ++ distPart F A`, every block has
weight `0`, the blocks in `nonDistPart F A` have strictly increasing leaders, and the blocks in
`distPart F A` have strictly decreasing leaders. -/
def IsADistinguished (s : ℕ) (F : List (List ℕ)) (A : Finset ℕ) : Prop :=
  IsOrderedChainForest s F ∧
    A ⊆ Finset.Icc 1 s ∧
    F = nonDistPart F A ++ distPart F A ∧
    (∀ B ∈ F, blockWeight B = 0) ∧
    ((nonDistPart F A).map leader).Pairwise (· < ·) ∧
    ((distPart F A).map leader).Pairwise (· > ·)

/-- Definitional unfolding of `IsADistinguished`. -/
theorem isADistinguished_def (s : ℕ) (F : List (List ℕ)) (A : Finset ℕ) :
    IsADistinguished s F A =
      (IsOrderedChainForest s F ∧
        A ⊆ Finset.Icc 1 s ∧
        F = nonDistPart F A ++ distPart F A ∧
        (∀ B ∈ F, blockWeight B = 0) ∧
        ((nonDistPart F A).map leader).Pairwise (· < ·) ∧
        ((distPart F A).map leader).Pairwise (· > ·)) := by rfl

@[simp, grind =]
theorem isADistinguished_iff (s : ℕ) (F : List (List ℕ)) (A : Finset ℕ) :
    IsADistinguished s F A ↔
      IsOrderedChainForest s F ∧
        A ⊆ Finset.Icc 1 s ∧
        F = nonDistPart F A ++ distPart F A ∧
        (∀ B ∈ F, blockWeight B = 0) ∧
        ((nonDistPart F A).map leader).Pairwise (· < ·) ∧
        ((distPart F A).map leader).Pairwise (· > ·) := by rfl

instance instDecidableIsADistinguished (s : ℕ) (F : List (List ℕ)) (A : Finset ℕ) :
    Decidable (IsADistinguished s F A) :=
  decidable_of_iff _ (isADistinguished_iff s F A).symm

/-- Equivalence of `IsADistinguished` with the paper's existential decomposition
`F = F₁ ++ F₂` into `[s] \ A`-blocks and `A`-blocks. -/
theorem isADistinguished_iff_exists_split (s : ℕ) (F : List (List ℕ)) (A : Finset ℕ) :
    IsADistinguished s F A ↔
      IsOrderedChainForest s F ∧
        A ⊆ Finset.Icc 1 s ∧
        ∃ F₁ F₂ : List (List ℕ),
          F = F₁ ++ F₂ ∧
          (∀ B ∈ F₁, ∀ x ∈ B, x ∉ A) ∧
          (∀ C ∈ F₂, ∀ x ∈ C, x ∈ A) ∧
          (∀ B ∈ F, blockWeight B = 0) ∧
          (F₁.map leader).Pairwise (· < ·) ∧
          (F₂.map leader).Pairwise (· > ·) := by
  rw [isADistinguished_iff]
  constructor
  · rintro ⟨hF, hA, hsplit, hwt, hinc, hdec⟩
    refine ⟨hF, hA, nonDistPart F A, distPart F A, hsplit, ?_, ?_, hwt, hinc, hdec⟩
    · intro B hB
      simpa [nonDistPart_def] using (List.mem_filter.mp hB).2
    · intro C hC
      simpa [distPart_def] using (List.mem_filter.mp hC).2
  · rintro ⟨hF, hA, F₁, F₂, hEq, hF₁, hF₂, hwt, hinc, hdec⟩
    have hFne : ∀ B ∈ F, B ≠ [] := ((isOrderedChainForest_iff s F).mp hF).1
    have hnd : nonDistPart F A = F₁ := by
      rw [hEq, nonDistPart_def, List.filter_append,
        List.filter_eq_self.mpr (fun B hB ↦ decide_eq_true_eq.mpr (hF₁ B hB)),
        List.filter_eq_nil_iff.mpr (fun C hC ↦ ?_), List.append_nil]
      cases hCnil : C with
      | nil => exact absurd hCnil (hFne C (hEq ▸ List.mem_append_right _ hC))
      | cons c cs =>
        simp only [decide_eq_true_eq, not_forall]
        exact ⟨c, List.mem_cons_self, not_not.mpr (hF₂ (c :: cs) (hCnil ▸ hC) c List.mem_cons_self)⟩
    have hd : distPart F A = F₂ := by
      rw [hEq, distPart_def, List.filter_append,
        List.filter_eq_nil_iff.mpr (fun B hB ↦ ?_),
        List.filter_eq_self.mpr (fun C hC ↦ decide_eq_true_eq.mpr (hF₂ C hC)), List.nil_append]
      cases hBnil : B with
      | nil => exact absurd hBnil (hFne B (hEq ▸ List.mem_append_left _ hB))
      | cons b bs =>
        simp only [decide_eq_true_eq, not_forall]
        exact ⟨b, List.mem_cons_self, hF₁ (b :: bs) (hBnil ▸ hB) b List.mem_cons_self⟩
    rw [hnd, hd]
    exact ⟨hF, hA, hEq, hwt, hinc, hdec⟩

/-- `dcfSet q s` ($DCF(q, s)$) is the finite set of valued `A`-distinguished ordered chain forests
`(F, v, A)` of `[s]` such that `A.card + v.sum = q`. -/
def dcfSet (q s : ℕ) : Finset (List (List ℕ) × List ℕ × Finset ℕ) :=
  ((Finset.Icc 1 s).powerset.filter fun A ↦ A.card ≤ q).biUnion fun A ↦
    ((allForests s).filter fun F ↦ IsADistinguished s F A).biUnion fun F ↦
      (Combinatorics.weakCompositions F.length (q - A.card)).image fun v ↦ (F, v, A)

/-- Definitional unfolding of `dcfSet`. -/
theorem dcfSet_def (q s : ℕ) :
    dcfSet q s =
      ((Finset.Icc 1 s).powerset.filter fun A ↦ A.card ≤ q).biUnion fun A ↦
        ((allForests s).filter fun F ↦ IsADistinguished s F A).biUnion fun F ↦
          (Combinatorics.weakCompositions F.length (q - A.card)).image fun v ↦
            (F, v, A) := by rfl

/-- Membership characterization for `dcfSet q s`. -/
@[simp, grind =]
theorem mem_dcfSet_iff {q s : ℕ} {x : List (List ℕ) × List ℕ × Finset ℕ} :
    x ∈ dcfSet q s ↔
      IsADistinguished s x.1 x.2.2 ∧ x.2.1.length = x.1.length ∧
        x.2.2.card + x.2.1.sum = q := by
  rcases x with ⟨F, v, A⟩
  simp only [dcfSet_def, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
    mem_allForests_iff, Finset.mem_image, Combinatorics.mem_weakCompositions_iff]
  constructor
  · rintro ⟨A', ⟨_, hAq⟩, ⟨F', ⟨_, hAdist⟩, ⟨v', ⟨hlen, hsum⟩, heq⟩⟩⟩
    rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
    rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
    exact ⟨hAdist, hlen, by omega⟩
  · rintro ⟨hAdist, hlen, hq⟩
    refine ⟨A, ⟨hAdist.2.1, by omega⟩, F, ⟨hAdist.1, hAdist⟩, v, ⟨hlen, by omega⟩, rfl⟩

/-- `dcfRefinedSet q s k l m` ($DCF(q, s, k, \ell, m)$) is the subset of `dcfSet q s` consisting
of triples `(F, v, A)` where `F` has `k` blocks and `gamma F l = m`. -/
def dcfRefinedSet (q s k l m : ℕ) : Finset (List (List ℕ) × List ℕ × Finset ℕ) :=
  (dcfSet q s).filter fun x ↦ x.1.length = k ∧ gamma x.1 l = m

/-- Definitional unfolding of `dcfRefinedSet`. -/
theorem dcfRefinedSet_def (q s k l m : ℕ) :
    dcfRefinedSet q s k l m = (dcfSet q s).filter fun x ↦ x.1.length = k ∧ gamma x.1 l = m := by
  rfl

/-- Membership characterization for `dcfRefinedSet q s k l m`. -/
@[simp, grind =]
theorem mem_dcfRefinedSet_iff {q s k l m : ℕ} {x : List (List ℕ) × List ℕ × Finset ℕ} :
    x ∈ dcfRefinedSet q s k l m ↔
      IsADistinguished s x.1 x.2.2 ∧ x.2.1.length = x.1.length ∧
        x.2.2.card + x.2.1.sum = q ∧ x.1.length = k ∧ gamma x.1 l = m := by
  simp [dcfRefinedSet_def, and_assoc]

/-- Verification of `([1,4]^2[3][5,6]^1[2], {2})` and `([1,4]^2[3][5,6]^1[2], {2,5,6})` as valued
`A`-distinguished ordered chain forests of `[6]`. -/
theorem example_aDistinguished :
    let F : List (List ℕ) := [[1, 4], [3], [5, 6], [2]]
    let v : List ℕ := [2, 0, 1, 0]
    (F, v, ({2} : Finset ℕ)) ∈ dcfSet 4 6 ∧
      (F, v, ({2, 5, 6} : Finset ℕ)) ∈ dcfSet 6 6 := by
  have hperm : [1, 4, 3, 5, 6, 2].Perm (List.range' 1 6) := by decide
  have hsub : ({2, 5, 6} : Finset ℕ) ⊆ Finset.Icc 1 6 := by decide
  dsimp only
  simp [nonDistPart_def, distPart_def, hperm, hsub]

/-! ### Upper-bound chain forest families `CF^1` and `DCF^1` -/

/-- `HasLeaderAtPos F k m l` expresses that `2 ≤ m ≤ k = F.length` and the leader of the
`(k - m + 2)`-th block (1-indexed) of `F` lies at 1-indexed position `l + 2`, i.e. the sum of the
lengths of the first `k - m + 1` blocks equals `l + 1`. -/
def HasLeaderAtPos (F : List (List ℕ)) (k m l : ℕ) : Prop :=
  2 ≤ m ∧ m ≤ k ∧ ((F.take (k - m + 1)).map List.length).sum = l + 1

theorem hasLeaderAtPos_def (F : List (List ℕ)) (k m l : ℕ) :
    HasLeaderAtPos F k m l =
      (2 ≤ m ∧ m ≤ k ∧ ((F.take (k - m + 1)).map List.length).sum = l + 1) := by rfl

@[simp, grind =]
theorem hasLeaderAtPos_iff (F : List (List ℕ)) (k m l : ℕ) :
    HasLeaderAtPos F k m l ↔
      2 ≤ m ∧ m ≤ k ∧ ((F.take (k - m + 1)).map List.length).sum = l + 1 := by rfl

instance instDecidableHasLeaderAtPos (F : List (List ℕ)) (k m l : ℕ) :
    Decidable (HasLeaderAtPos F k m l) :=
  decidable_of_iff _ (hasLeaderAtPos_iff F k m l).symm

/-- Predicate characterizing elements of $\mathsf{CF}^1(q, s, k, \ell, m)$: ordered chain forests
`F = B₁ ... B_{k-1} C₁` of `[s]` with `k` blocks, `gamma F l = m ≥ 2`, `1` as the leader of the
final block `C₁`, `∑_{i=1}^{k-1} wt(B_i) + |C₁| = q`, `B₁ ... B_{k-1}` naturally ordered, and the
leader of the `(k - m + 2)`-th block at position `l + 2`. -/
def IsCFOneForest (q s k l m : ℕ) (F : List (List ℕ)) : Prop :=
  IsOrderedChainForest s F ∧
    F.length = k ∧
    gamma F l = m ∧
    HasLeaderAtPos F k m l ∧
    leader (F.getLastD []) = 1 ∧
    forestWeight F.dropLast + (F.getLastD []).length = q ∧
    IsNaturallyOrdered F.dropLast

theorem isCFOneForest_def (q s k l m : ℕ) (F : List (List ℕ)) :
    IsCFOneForest q s k l m F =
      (IsOrderedChainForest s F ∧
        F.length = k ∧
        gamma F l = m ∧
        HasLeaderAtPos F k m l ∧
        leader (F.getLastD []) = 1 ∧
        forestWeight F.dropLast + (F.getLastD []).length = q ∧
        IsNaturallyOrdered F.dropLast) := by rfl

@[simp, grind =]
theorem isCFOneForest_iff (q s k l m : ℕ) (F : List (List ℕ)) :
    IsCFOneForest q s k l m F ↔
      IsOrderedChainForest s F ∧
        F.length = k ∧
        gamma F l = m ∧
        HasLeaderAtPos F k m l ∧
        leader (F.getLastD []) = 1 ∧
        forestWeight F.dropLast + (F.getLastD []).length = q ∧
        IsNaturallyOrdered F.dropLast := by rfl

instance instDecidableIsCFOneForest (q s k l m : ℕ) (F : List (List ℕ)) :
    Decidable (IsCFOneForest q s k l m F) :=
  decidable_of_iff _ (isCFOneForest_iff q s k l m F).symm

/-- Finite set `cfOneSet q s k l m` ($\mathsf{CF}^1(q, s, k, \ell, m)$) of ordered chain forests
satisfying `IsCFOneForest q s k l m`. -/
def cfOneSet (q s k l m : ℕ) : Finset (List (List ℕ)) :=
  (allForests s).filter (IsCFOneForest q s k l m)

theorem cfOneSet_def (q s k l m : ℕ) :
    cfOneSet q s k l m = (allForests s).filter (IsCFOneForest q s k l m) := by rfl

@[simp, grind =]
theorem mem_cfOneSet_iff {q s k l m : ℕ} {F : List (List ℕ)} :
    F ∈ cfOneSet q s k l m ↔ IsCFOneForest q s k l m F := by
  simp only [cfOneSet_def, Finset.mem_filter, mem_allForests_iff, isCFOneForest_iff]
  tauto

/-- Finite set `dcfOneSet q s k l m` ($DCF^1(q, s, k, \ell, m)$): triples
`(F, v, A) ∈ dcfRefinedSet q s k l m` with `1 ∈ A`, `HasLeaderAtPos F k m l`, and value `0` on
every block containing `1`. -/
def dcfOneSet (q s k l m : ℕ) : Finset (List (List ℕ) × List ℕ × Finset ℕ) :=
  (dcfRefinedSet q s k l m).filter fun x ↦
    1 ∈ x.2.2 ∧ HasLeaderAtPos x.1 k m l ∧ ∀ p ∈ x.1.zip x.2.1, 1 ∈ p.1 → p.2 = 0

theorem dcfOneSet_def (q s k l m : ℕ) :
    dcfOneSet q s k l m =
      (dcfRefinedSet q s k l m).filter fun x ↦
        1 ∈ x.2.2 ∧ HasLeaderAtPos x.1 k m l ∧ ∀ p ∈ x.1.zip x.2.1, 1 ∈ p.1 → p.2 = 0 := by rfl

@[simp, grind =]
theorem mem_dcfOneSet_iff {q s k l m : ℕ} {x : List (List ℕ) × List ℕ × Finset ℕ} :
    x ∈ dcfOneSet q s k l m ↔
      x ∈ dcfRefinedSet q s k l m ∧
        1 ∈ x.2.2 ∧ HasLeaderAtPos x.1 k m l ∧ ∀ p ∈ x.1.zip x.2.1, 1 ∈ p.1 → p.2 = 0 := by
  simp [dcfOneSet_def]

end Papers.arxiv_2311_01640
