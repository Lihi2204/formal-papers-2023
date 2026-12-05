module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Li, Shaowei Cai, "Local Search For
   SMT On Linear and Multilinear Real Arithmetic", arXiv:2303.06676,
   https://arxiv.org/abs/2303.06676. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2303_06676.SatisfyingDomain

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equi-Make Intervals and Candidate Values (`arXiv:2303.06676`, Sections 3.2–3.3)

Formalizes equi-make intervals (Definition 5), the sorted bound separation property (Footnote 1),
the interval partition `IP(x)`, constant and maximal equi-make guarantees, and candidate-value
selection (thresholds, midpoints, integers, and Farey mediants) from Sections 3.2 and 3.3 of
Bohan Li and Shaowei Cai, *Local Search For SMT On Linear and Multilinear Real Arithmetic*
(`arXiv:2303.06676`, `main.tex`).

## Main definitions

* `Papers.arxiv_2303_06676.IsEquiMakeInterval`, `IsMaximalEquiMakeInterval`: equi-make
  intervals and maximal equi-make intervals (Definition 5, `main.tex:237-239`).
* `Papers.arxiv_2303_06676.sortedUBs`, `sortedLBs`: ascending distinct upper bounds
  `UB¹(x) < ⋯ < UBⁿ(x)` and descending distinct lower bounds `LB¹(x) > ⋯ > LBᵐ(x)`
  (`main.tex:262-265`).
* `Papers.arxiv_2303_06676.PartitionPiece`, `partitionSet`, `intervalPartition`: the
  interval partition `IP(x)` (`main.tex:266-267`).
* `Papers.arxiv_2303_06676.mediant`, `ratMediant`, `upperOpenCandidate`,
  `lowerOpenCandidate`: rational candidate-value constructors (`main.tex:323-328`).

## Main results

* `Papers.arxiv_2303_06676.maxUB_lt_minLB`: Footnote 1 (`main.tex:263`), proving
  `UBⁿ(x) < α(x) < LBᵐ(x)` in `InfBound`.
* `Papers.arxiv_2303_06676.partitionSet_nonempty`, `partitionSet_ordConnected`,
  `partitionSet_pairwiseDisjoint`, `partitionSet_covers`: `IP(x)` partitions `ℝ` into nonempty
  pairwise disjoint real intervals (`main.tex:265-267`).
* `Papers.arxiv_2303_06676.intervalPartition_equiMake`: every interval `I ∈ IP(x)` satisfies
  `∀ v₁ ∈ I, ∀ v₂ ∈ I, make(op(x, v₁)) = make(op(x, v₂))` (`main.tex:276`).
* `Papers.arxiv_2303_06676.make_middleInterval_eq_zero`, `make_upperInterval_pos`,
  `make_lowerInterval_pos`: every interval in `IP(x)` has positive make value except the middle
  interval `(UBⁿ, LBᵐ)` whose make value is `0` (`main.tex:278`).
* `Papers.arxiv_2303_06676.partitionSet_maximalEquiMake`: every interval in `IP(x)` is a
  maximal equi-make interval (Definition 5, `main.tex:237-239`).
* `Papers.arxiv_2303_06676.mediant_mem_Ioo`, `upperOpenCandidate_mem_Ioo`,
  `lowerOpenCandidate_mem_Ioo`: soundness of integer and Farey-mediant candidate selection
  (`main.tex:323-332`).
* `Papers.arxiv_2303_06676.equality_clause_breaks_ray_partition`: counterexample showing that
  including a positive equality clause `(x = 5)` breaks `IP(x)` equi-make constancy
  (`main.tex:133, 276`).
-/

public section

namespace Papers.arxiv_2303_06676

/-! ### Equi-Make Intervals (Definition 5, `main.tex:237-239`) -/

/-- A subset `I ⊆ ℝ` is an equi-make interval for `(F, α, x)` if it is a nonempty real interval
(`Set.OrdConnected`) on which `v ↦ make F α ⟨x, v⟩` is constant (`main.tex:237-239`). -/
def IsEquiMakeInterval {X P : Type*} [DecidableEq X] (F : Formula X P) (α : Assignment X P)
    (x : X) (I : Set ℝ) : Prop :=
  I.Nonempty ∧ I.OrdConnected ∧ ∀ v₁ ∈ I, ∀ v₂ ∈ I, make F α ⟨x, v₁⟩ = make F α ⟨x, v₂⟩

/-- A maximal equi-make interval is an equi-make interval that cannot be strictly enlarged while
remaining an equi-make interval (Definition 5, `main.tex:237-239`). -/
def IsMaximalEquiMakeInterval {X P : Type*} [DecidableEq X] (F : Formula X P) (α : Assignment X P)
    (x : X) (I : Set ℝ) : Prop :=
  IsEquiMakeInterval F α x I ∧ ∀ J : Set ℝ, IsEquiMakeInterval F α x J → I ⊆ J → J = I

/-! ### Sorted Upper and Lower Bounds (`main.tex:260-265`) -/

/-- Finite set of distinct upper bounds `UB(x, c)` collected over all falsified clauses `c` of
`F` under `α` (`main.tex:261`). -/
noncomputable def ubFinset {X P : Type*} [DecidableEq X] (F : Formula X P)
    (α : Assignment X P) (x : X) : Finset InfBound := by
  classical
  exact (Finset.univ.filter (fun i : Fin F.length ↦ ¬ F[i.val].Holds α)).biUnion
    (fun i ↦ (clauseUB α x F[i.val]).toFinset)

/-- Finite set of distinct lower bounds `LB(x, c)` collected over all falsified clauses `c` of
`F` under `α` (`main.tex:261`). -/
noncomputable def lbFinset {X P : Type*} [DecidableEq X] (F : Formula X P)
    (α : Assignment X P) (x : X) : Finset InfBound := by
  classical
  exact (Finset.univ.filter (fun i : Fin F.length ↦ ¬ F[i.val].Holds α)).biUnion
    (fun i ↦ (clauseLB α x F[i.val]).toFinset)

/-- Membership characterization of `ubFinset`. -/
theorem mem_ubFinset_iff {X P : Type*} [DecidableEq X] {F : Formula X P} {α : Assignment X P}
    {x : X} {u : InfBound} :
    u ∈ ubFinset F α x ↔
      ∃ i : Fin F.length, ¬ F[i.val].Holds α ∧ clauseUB α x F[i.val] = some u := by
  classical
  unfold ubFinset
  simp [Option.mem_toFinset]

/-- Membership characterization of `lbFinset`. -/
theorem mem_lbFinset_iff {X P : Type*} [DecidableEq X] {F : Formula X P} {α : Assignment X P}
    {x : X} {b : InfBound} :
    b ∈ lbFinset F α x ↔
      ∃ i : Fin F.length, ¬ F[i.val].Holds α ∧ clauseLB α x F[i.val] = some b := by
  classical
  unfold lbFinset
  simp [Option.mem_toFinset]

/-- Ascending sorted list `UB¹(x) < ⋯ < UBⁿ(x)` of distinct upper bounds (`main.tex:262-265`). -/
noncomputable def sortedUBs {X P : Type*} [DecidableEq X] (F : Formula X P)
    (α : Assignment X P) (x : X) : List InfBound :=
  (ubFinset F α x).sort (· ≤ ·)

/-- Descending sorted list `LB¹(x) > ⋯ > LBᵐ(x)` of distinct lower bounds (`main.tex:262-265`). -/
noncomputable def sortedLBs {X P : Type*} [DecidableEq X] (F : Formula X P)
    (α : Assignment X P) (x : X) : List InfBound :=
  (lbFinset F α x).sort (· ≥ ·)

/-- Membership in `sortedUBs` agrees with `ubFinset`. -/
theorem mem_sortedUBs_iff {X P : Type*} [DecidableEq X] {F : Formula X P} {α : Assignment X P}
    {x : X} {u : InfBound} :
    u ∈ sortedUBs F α x ↔ u ∈ ubFinset F α x := by
  unfold sortedUBs
  exact Finset.mem_sort (· ≤ ·)

/-- Membership in `sortedLBs` agrees with `lbFinset`. -/
theorem mem_sortedLBs_iff {X P : Type*} [DecidableEq X] {F : Formula X P} {α : Assignment X P}
    {x : X} {b : InfBound} :
    b ∈ sortedLBs F α x ↔ b ∈ lbFinset F α x := by
  unfold sortedLBs
  exact Finset.mem_sort (· ≥ ·)

/-- Every element of `sortedUBs` is a valid upper bound (`sign ≠ .pos`). -/
theorem sortedUBs_isUpperBound {X P : Type*} [DecidableEq X] {F : Formula X P}
    {α : Assignment X P} {x : X} {u : InfBound} (hu : u ∈ sortedUBs F α x) :
    u.IsUpperBound := by
  obtain ⟨i, _, hi⟩ := mem_ubFinset_iff.mp (mem_sortedUBs_iff.mp hu)
  exact clauseUB_isUpperBound α x F[i.val] u hi

/-- Every element of `sortedLBs` is a valid lower bound (`sign ≠ .neg`). -/
theorem sortedLBs_isLowerBound {X P : Type*} [DecidableEq X] {F : Formula X P}
    {α : Assignment X P} {x : X} {b : InfBound} (hb : b ∈ sortedLBs F α x) :
    b.IsLowerBound := by
  obtain ⟨i, _, hi⟩ := mem_lbFinset_iff.mp (mem_sortedLBs_iff.mp hb)
  exact clauseLB_isLowerBound α x F[i.val] b hi

/-- Every element of `sortedUBs` lies strictly below `α(x)` in `InfBound`. -/
theorem sortedUBs_lt_current {X P : Type*} [DecidableEq X] {F : Formula X P}
    (hMRA : F.IsMRA) (hRay : F.IsRayFormula) {α : Assignment X P} {x : X} {u : InfBound}
    (hu : u ∈ sortedUBs F α x) :
    u < InfBound.ofReal (α.realVal x) := by
  obtain ⟨i, hf, hi⟩ := mem_ubFinset_iff.mp (mem_sortedUBs_iff.mp hu)
  have hc_mem : F[i.val] ∈ F := List.getElem_mem i.isLt
  exact clauseUB_lt_current ((Formula.isMRA_iff.mp hMRA) _ hc_mem)
    ((Formula.isRayFormula_iff.mp hRay) _ hc_mem) hf hi

/-- Every element of `sortedLBs` lies strictly above `α(x)` in `InfBound`. -/
theorem current_lt_sortedLBs {X P : Type*} [DecidableEq X] {F : Formula X P}
    (hMRA : F.IsMRA) (hRay : F.IsRayFormula) {α : Assignment X P} {x : X} {b : InfBound}
    (hb : b ∈ sortedLBs F α x) :
    InfBound.ofReal (α.realVal x) < b := by
  obtain ⟨i, hf, hi⟩ := mem_lbFinset_iff.mp (mem_sortedLBs_iff.mp hb)
  have hc_mem : F[i.val] ∈ F := List.getElem_mem i.isLt
  exact current_lt_clauseLB ((Formula.isMRA_iff.mp hMRA) _ hc_mem)
    ((Formula.isRayFormula_iff.mp hRay) _ hc_mem) hf hi

/-- `sortedUBs` is strictly increasing: `UB¹(x) < ⋯ < UBⁿ(x)` (`main.tex:265`). -/
theorem sortedUBs_strictMono {X P : Type*} [DecidableEq X] (F : Formula X P) (α : Assignment X P)
    (x : X) {i j : Fin (sortedUBs F α x).length} (hij : i < j) :
    (sortedUBs F α x)[i.val] < (sortedUBs F α x)[j.val] := by
  have hpw := List.pairwise_iff_getElem.mp (Finset.pairwise_sort (ubFinset F α x) (· ≤ ·))
  have hle : (sortedUBs F α x)[i.val] ≤ (sortedUBs F α x)[j.val] :=
    hpw i.val j.val i.isLt j.isLt hij
  have hnodup : (sortedUBs F α x).Nodup := Finset.sort_nodup (ubFinset F α x) (· ≤ ·)
  have hne : (sortedUBs F α x)[i.val] ≠ (sortedUBs F α x)[j.val] := by
    intro heq
    have hidx : i.val = j.val := (List.Nodup.getElem_inj_iff hnodup).mp heq
    exact absurd hidx (ne_of_lt hij)
  exact lt_of_le_of_ne hle hne

/-- `sortedLBs` is strictly decreasing: `LB¹(x) > ⋯ > LBᵐ(x)` (`main.tex:265`). -/
theorem sortedLBs_strictAnti {X P : Type*} [DecidableEq X] (F : Formula X P) (α : Assignment X P)
    (x : X) {i j : Fin (sortedLBs F α x).length} (hij : i < j) :
    (sortedLBs F α x)[j.val] < (sortedLBs F α x)[i.val] := by
  have hpw := List.pairwise_iff_getElem.mp (Finset.pairwise_sort (lbFinset F α x) (· ≥ ·))
  have hge : (sortedLBs F α x)[j.val] ≤ (sortedLBs F α x)[i.val] :=
    hpw i.val j.val i.isLt j.isLt hij
  have hnodup : (sortedLBs F α x).Nodup := Finset.sort_nodup (lbFinset F α x) (· ≥ ·)
  have hne : (sortedLBs F α x)[j.val] ≠ (sortedLBs F α x)[i.val] := by
    intro heq
    have hidx : j.val = i.val := (List.Nodup.getElem_inj_iff hnodup).mp heq
    exact absurd hidx (ne_of_gt hij)
  exact lt_of_le_of_ne hge hne

/-- Monotonicity of `sortedUBs` on non-strict indices. -/
theorem sortedUBs_mono {X P : Type*} [DecidableEq X] (F : Formula X P) (α : Assignment X P)
    (x : X) {i j : Fin (sortedUBs F α x).length} (hij : i ≤ j) :
    (sortedUBs F α x)[i.val] ≤ (sortedUBs F α x)[j.val] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (sortedUBs_strictMono F α x hlt)

/-- Antitonicity of `sortedLBs` on non-strict indices. -/
theorem sortedLBs_anti {X P : Type*} [DecidableEq X] (F : Formula X P) (α : Assignment X P)
    (x : X) {i j : Fin (sortedLBs F α x).length} (hij : i ≤ j) :
    (sortedLBs F α x)[j.val] ≤ (sortedLBs F α x)[i.val] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (sortedLBs_strictAnti F α x hlt)

/-- Footnote 1 (`main.tex:263`): every upper bound lies strictly below every lower bound, and in
particular `UBⁿ(x) < α(x) < LBᵐ(x)` whenever both lists are nonempty. -/
theorem maxUB_lt_minLB {X P : Type*} [DecidableEq X] {F : Formula X P}
    (hMRA : F.IsMRA) (hRay : F.IsRayFormula) (α : Assignment X P) (x : X)
    (hU : sortedUBs F α x ≠ []) (hL : sortedLBs F α x ≠ []) :
    (sortedUBs F α x).getLast hU < InfBound.ofReal (α.realVal x) ∧
      InfBound.ofReal (α.realVal x) < (sortedLBs F α x).getLast hL ∧
      (sortedUBs F α x).getLast hU < (sortedLBs F α x).getLast hL := by
  have h1 := sortedUBs_lt_current hMRA hRay (List.getLast_mem hU)
  have h2 := current_lt_sortedLBs hMRA hRay (List.getLast_mem hL)
  exact ⟨h1, h2, lt_trans h1 h2⟩

/-! ### Interval Partition `IP(x)` (`main.tex:266-278`) -/

/-- Index type for pieces of the interval partition `IP(x)` (`main.tex:267`). -/
inductive PartitionPiece (n m : ℕ) where
  /-- Upper-bound interval `(UB^{i-1}, UB^i]` (with `0`-based index `i : Fin n`). -/
  | upper (i : Fin n)
  /-- Central zero-make interval `(UB^n, LB^m)`. -/
  | middle
  /-- Lower-bound interval `[LB^j, LB^{j-1})` (with `0`-based index `j : Fin m`). -/
  | lower (j : Fin m)
  deriving DecidableEq, Repr

/-- The `i`-th upper-bound interval `(UB^{i-1}, UB^i]` (`0`-based `i`, where `i = 0` gives
`(-∞, UB¹]`, `main.tex:267`). -/
def upperInterval {X P : Type*} [DecidableEq X] (F : Formula X P) (α : Assignment X P) (x : X)
    (i : Fin (sortedUBs F α x).length) : Set ℝ :=
  {v : ℝ | (∀ h : 0 < i.val, (sortedUBs F α x)[i.val - 1]'(by omega) < InfBound.ofReal v) ∧
    InfBound.ofReal v ≤ (sortedUBs F α x)[i.val]}

/-- The central zero-make interval `(UB^n, LB^m)` (`main.tex:267`). -/
def middleInterval {X P : Type*} [DecidableEq X] (F : Formula X P) (α : Assignment X P) (x : X) :
    Set ℝ :=
  {v : ℝ | (∀ u ∈ sortedUBs F α x, u < InfBound.ofReal v) ∧
    (∀ b ∈ sortedLBs F α x, InfBound.ofReal v < b)}

/-- The `j`-th lower-bound interval `[LB^j, LB^{j-1})` (`0`-based `j`, where `j = 0` gives
`[LB¹, ∞)`, `main.tex:267`). -/
def lowerInterval {X P : Type*} [DecidableEq X] (F : Formula X P) (α : Assignment X P) (x : X)
    (j : Fin (sortedLBs F α x).length) : Set ℝ :=
  {v : ℝ | (sortedLBs F α x)[j.val] ≤ InfBound.ofReal v ∧
    ∀ h : 0 < j.val, InfBound.ofReal v < (sortedLBs F α x)[j.val - 1]'(by omega)}

/-- Real subset associated to each piece of `IP(x)` (`main.tex:267`). -/
def partitionSet {X P : Type*} [DecidableEq X] (F : Formula X P) (α : Assignment X P) (x : X) :
    PartitionPiece (sortedUBs F α x).length (sortedLBs F α x).length → Set ℝ
  | .upper i => upperInterval F α x i
  | .middle => middleInterval F α x
  | .lower j => lowerInterval F α x j

/-- Ordered list of all intervals in `IP(x)` from left to right (`main.tex:267, 304`). -/
noncomputable def intervalPartition {X P : Type*} [DecidableEq X] (F : Formula X P)
    (α : Assignment X P) (x : X) : List (Set ℝ) :=
  (List.finRange (sortedUBs F α x).length).map (upperInterval F α x) ++
    [middleInterval F α x] ++
    (List.finRange (sortedLBs F α x).length).reverse.map (lowerInterval F α x)

/-- Membership in `intervalPartition` coincides with the range of `partitionSet`. -/
theorem mem_intervalPartition_iff {X P : Type*} [DecidableEq X] {F : Formula X P}
    {α : Assignment X P} {x : X} {I : Set ℝ} :
    I ∈ intervalPartition F α x ↔
      ∃ p : PartitionPiece (sortedUBs F α x).length (sortedLBs F α x).length,
        partitionSet F α x p = I := by
  unfold intervalPartition
  simp only [List.mem_append, List.mem_map, List.mem_finRange, List.mem_singleton,
    List.mem_reverse, true_and]
  constructor
  · rintro ((⟨i, rfl⟩ | rfl) | ⟨j, rfl⟩)
    · exact ⟨.upper i, rfl⟩
    · exact ⟨.middle, rfl⟩
    · exact ⟨.lower j, rfl⟩
  · rintro ⟨p, rfl⟩
    cases p with
    | upper i => exact Or.inl (Or.inl ⟨i, rfl⟩)
    | middle => exact Or.inl (Or.inr rfl)
    | lower j => exact Or.inr ⟨j, rfl⟩

/-- Upper-bound characterization of membership in `upperInterval F α x i`. -/
theorem mem_upperInterval_le {X P : Type*} [DecidableEq X] {F : Formula X P}
    {α : Assignment X P} {x : X} {i : Fin (sortedUBs F α x).length} {v : ℝ}
    (hv : v ∈ upperInterval F α x i) :
    InfBound.ofReal v ≤ (sortedUBs F α x)[i.val] :=
  hv.2

/-- Lower-bound characterization of membership in `upperInterval F α x i` for any `p < i`. -/
theorem mem_upperInterval_gt_of_lt {X P : Type*} [DecidableEq X] {F : Formula X P}
    {α : Assignment X P} {x : X} {i p : Fin (sortedUBs F α x).length} (hp : p < i) {v : ℝ}
    (hv : v ∈ upperInterval F α x i) :
    (sortedUBs F α x)[p.val] < InfBound.ofReal v := by
  have hpos : 0 < i.val := by omega
  have hprev := hv.1 hpos
  have hple : p ≤ ⟨i.val - 1, by omega⟩ := by
    change p.val ≤ i.val - 1
    omega
  exact lt_of_le_of_lt (sortedUBs_mono F α x hple) hprev

/-- Lower-bound characterization of membership in `lowerInterval F α x j`. -/
theorem mem_lowerInterval_ge {X P : Type*} [DecidableEq X] {F : Formula X P}
    {α : Assignment X P} {x : X} {j : Fin (sortedLBs F α x).length} {v : ℝ}
    (hv : v ∈ lowerInterval F α x j) :
    (sortedLBs F α x)[j.val] ≤ InfBound.ofReal v :=
  hv.1

/-- Upper-bound characterization of membership in `lowerInterval F α x j` for any `p < j`. -/
theorem mem_lowerInterval_lt_of_lt {X P : Type*} [DecidableEq X] {F : Formula X P}
    {α : Assignment X P} {x : X} {j p : Fin (sortedLBs F α x).length} (hp : p < j) {v : ℝ}
    (hv : v ∈ lowerInterval F α x j) :
    InfBound.ofReal v < (sortedLBs F α x)[p.val] := by
  have hpos : 0 < j.val := by omega
  have hprev := hv.2 hpos
  have hple : p ≤ ⟨j.val - 1, by omega⟩ := by
    change p.val ≤ j.val - 1
    omega
  exact lt_of_lt_of_le hprev (sortedLBs_anti F α x hple)

/-- The current value `α(x)` always belongs to `middleInterval F α x`. -/
theorem current_mem_middleInterval {X P : Type*} [DecidableEq X] {F : Formula X P}
    (hMRA : F.IsMRA) (hRay : F.IsRayFormula) (α : Assignment X P) (x : X) :
    α.realVal x ∈ middleInterval F α x :=
  ⟨fun _ hu ↦ sortedUBs_lt_current hMRA hRay hu, fun _ hb ↦ current_lt_sortedLBs hMRA hRay hb⟩

/-- Every piece of `IP(x)` is nonempty in `ℝ` (`main.tex:267`). -/
theorem partitionSet_nonempty {X P : Type*} [DecidableEq X] {F : Formula X P}
    (hMRA : F.IsMRA) (hRay : F.IsRayFormula) (α : Assignment X P) (x : X)
    (p : PartitionPiece (sortedUBs F α x).length (sortedLBs F α x).length) :
    (partitionSet F α x p).Nonempty := by
  cases p with
  | upper i =>
    by_cases h0 : i.val = 0
    · refine ⟨(sortedUBs F α x)[i.val].val - 1, ?_, ?_⟩
      · intro hpos; omega
      · rw [InfBound.le_iff]; left; simp
    · have hk_lt : i.val - 1 < (sortedUBs F α x).length := by omega
      have hlt : (sortedUBs F α x)[i.val - 1]'hk_lt < (sortedUBs F α x)[i.val] :=
        sortedUBs_strictMono F α x (i := ⟨i.val - 1, hk_lt⟩) (j := i)
          (by change i.val - 1 < i.val; omega)
      have hu1 := sortedUBs_isUpperBound (List.getElem_mem hk_lt)
      have hu2 := sortedUBs_isUpperBound (List.getElem_mem i.isLt)
      obtain ⟨v, hv1, hv2⟩ := exists_mem_upperInterval hu1 hu2 hlt
      exact ⟨v, fun _ ↦ hv1, hv2⟩
  | middle =>
    exact ⟨α.realVal x, current_mem_middleInterval hMRA hRay α x⟩
  | lower j =>
    by_cases h0 : j.val = 0
    · refine ⟨(sortedLBs F α x)[j.val].val + 1, ?_, ?_⟩
      · rw [InfBound.le_iff]; left; simp
      · intro hpos; omega
    · have hk_lt : j.val - 1 < (sortedLBs F α x).length := by omega
      have hlt : (sortedLBs F α x)[j.val] < (sortedLBs F α x)[j.val - 1]'hk_lt :=
        sortedLBs_strictAnti F α x (i := ⟨j.val - 1, hk_lt⟩) (j := j)
          (by change j.val - 1 < j.val; omega)
      have hl1 := sortedLBs_isLowerBound (List.getElem_mem j.isLt)
      have hl2 := sortedLBs_isLowerBound (List.getElem_mem hk_lt)
      obtain ⟨v, hv1, hv2⟩ := exists_mem_lowerInterval hl1 hl2 hlt
      exact ⟨v, hv1, fun _ ↦ hv2⟩

/-- Every piece of `IP(x)` is an order-connected real interval (`Set.OrdConnected`). -/
theorem partitionSet_ordConnected {X P : Type*} [DecidableEq X] (F : Formula X P)
    (α : Assignment X P) (x : X)
    (p : PartitionPiece (sortedUBs F α x).length (sortedLBs F α x).length) :
    (partitionSet F α x p).OrdConnected := by
  constructor
  intro a ha b hb w hw
  have h1 : InfBound.ofReal a ≤ InfBound.ofReal w := InfBound.ofReal_le_ofReal.mpr hw.1
  have h2 : InfBound.ofReal w ≤ InfBound.ofReal b := InfBound.ofReal_le_ofReal.mpr hw.2
  cases p with
  | upper i =>
    exact ⟨fun hpos ↦ lt_of_lt_of_le (ha.1 hpos) h1, le_trans h2 hb.2⟩
  | middle =>
    exact ⟨fun u hu ↦ lt_of_lt_of_le (ha.1 u hu) h1, fun l hl ↦ lt_of_le_of_lt h2 (hb.2 l hl)⟩
  | lower j =>
    exact ⟨le_trans ha.1 h1, fun hpos ↦ lt_of_le_of_lt h2 (hb.2 hpos)⟩

/-- Distinct pieces of `IP(x)` are pairwise disjoint (`main.tex:267`). -/
theorem partitionSet_pairwiseDisjoint {X P : Type*} [DecidableEq X] {F : Formula X P}
    (hMRA : F.IsMRA) (hRay : F.IsRayFormula) (α : Assignment X P) (x : X) :
    Pairwise (fun p q ↦ Disjoint (partitionSet F α x p) (partitionSet F α x q)) := by
  intro p q hpq
  rw [Set.disjoint_left]
  intro v hvp hvq
  cases p with
  | upper i =>
    cases q with
    | upper i' =>
      have hne : i ≠ i' := fun h ↦ hpq (congrArg PartitionPiece.upper h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact not_lt_of_ge (mem_upperInterval_le hvp) (mem_upperInterval_gt_of_lt hlt hvq)
      · exact not_lt_of_ge (mem_upperInterval_le hvq) (mem_upperInterval_gt_of_lt hgt hvp)
    | middle =>
      exact not_lt_of_ge (mem_upperInterval_le hvp) (hvq.1 _ (List.getElem_mem i.isLt))
    | lower j =>
      have hu := sortedUBs_lt_current hMRA hRay (List.getElem_mem i.isLt)
      have hl := current_lt_sortedLBs hMRA hRay (List.getElem_mem j.isLt)
      exact not_lt_of_ge (le_trans (mem_lowerInterval_ge hvq) (mem_upperInterval_le hvp))
        (lt_trans hu hl)
  | middle =>
    cases q with
    | upper i =>
      exact not_lt_of_ge (mem_upperInterval_le hvq) (hvp.1 _ (List.getElem_mem i.isLt))
    | middle => exact hpq rfl
    | lower j =>
      exact not_lt_of_ge (mem_lowerInterval_ge hvq) (hvp.2 _ (List.getElem_mem j.isLt))
  | lower j =>
    cases q with
    | upper i =>
      have hu := sortedUBs_lt_current hMRA hRay (List.getElem_mem i.isLt)
      have hl := current_lt_sortedLBs hMRA hRay (List.getElem_mem j.isLt)
      exact not_lt_of_ge (le_trans (mem_lowerInterval_ge hvp) (mem_upperInterval_le hvq))
        (lt_trans hu hl)
    | middle =>
      exact not_lt_of_ge (mem_lowerInterval_ge hvp) (hvq.2 _ (List.getElem_mem j.isLt))
    | lower j' =>
      have hne : j ≠ j' := fun h ↦ hpq (congrArg PartitionPiece.lower h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact not_lt_of_ge (mem_lowerInterval_ge hvp) (mem_lowerInterval_lt_of_lt hlt hvq)
      · exact not_lt_of_ge (mem_lowerInterval_ge hvq) (mem_lowerInterval_lt_of_lt hgt hvp)

/-- The intervals of `IP(x)` cover the entire real line `ℝ` (`main.tex:242, 267`). -/
theorem partitionSet_covers {X P : Type*} [DecidableEq X] (F : Formula X P)
    (α : Assignment X P) (x : X) (v : ℝ) :
    ∃ p : PartitionPiece (sortedUBs F α x).length (sortedLBs F α x).length,
      v ∈ partitionSet F α x p := by
  classical
  by_cases hU : ∃ k : ℕ, ∃ hk : k < (sortedUBs F α x).length,
      InfBound.ofReal v ≤ (sortedUBs F α x)[k]'hk
  · let k₀ := Nat.find hU
    have hk₀_spec : ∃ hk : k₀ < (sortedUBs F α x).length,
        InfBound.ofReal v ≤ (sortedUBs F α x)[k₀]'hk := Nat.find_spec hU
    obtain ⟨hk₀_lt, hk₀_le⟩ := hk₀_spec
    refine ⟨.upper ⟨k₀, hk₀_lt⟩, fun hpos ↦ ?_, hk₀_le⟩
    dsimp only at hpos
    have hmin := Nat.find_min hU (m := k₀ - 1) (by omega)
    push Not at hmin
    exact hmin (by omega)
  · by_cases hL : ∃ k : ℕ, ∃ hk : k < (sortedLBs F α x).length,
        (sortedLBs F α x)[k]'hk ≤ InfBound.ofReal v
    · let k₀ := Nat.find hL
      have hk₀_spec : ∃ hk : k₀ < (sortedLBs F α x).length,
          (sortedLBs F α x)[k₀]'hk ≤ InfBound.ofReal v := Nat.find_spec hL
      obtain ⟨hk₀_lt, hk₀_le⟩ := hk₀_spec
      refine ⟨.lower ⟨k₀, hk₀_lt⟩, hk₀_le, fun hpos ↦ ?_⟩
      dsimp only at hpos
      have hmin := Nat.find_min hL (m := k₀ - 1) (by omega)
      push Not at hmin
      exact hmin (by omega)
    · refine ⟨.middle, ?_⟩
      push Not at hU hL
      refine ⟨fun u hu ↦ ?_, fun b hb ↦ ?_⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
        exact hU k hk
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
        exact hL k hk

/-! ### Exact Clause Satisfaction, Equi-Make Theorem, and Maximality (`main.tex:276-278`) -/

/-- Exact characterization of when a falsified clause becomes satisfied inside `upperInterval i`:
iff its upper bound exists and is `≥ UB^i(x)` (independent of the specific point `v`). -/
theorem holds_on_upperInterval_iff {X P : Type*} [DecidableEq X] {F : Formula X P}
    (hMRA : F.IsMRA) (hRay : F.IsRayFormula) {α : Assignment X P} {x : X}
    {i : Fin (sortedUBs F α x).length} {v : ℝ} (hv : v ∈ upperInterval F α x i)
    {r : Fin F.length} (hf : ¬ F[r.val].Holds α) :
    F[r.val].Holds (α.updateReal x v) ↔
      ∃ u, clauseUB α x F[r.val] = some u ∧ (sortedUBs F α x)[i.val] ≤ u := by
  have hc_mem : F[r.val] ∈ F := List.getElem_mem r.isLt
  rw [clause_holds_updateReal_iff_bounds ((Formula.isMRA_iff.mp hMRA) _ hc_mem)
    ((Formula.isRayFormula_iff.mp hRay) _ hc_mem) hf v]
  have hv_le : InfBound.ofReal v ≤ (sortedUBs F α x)[i.val] := mem_upperInterval_le hv
  constructor
  · rintro (⟨u, hu, hvu⟩ | ⟨b, hb, hbv⟩)
    · refine ⟨u, hu, ?_⟩
      have hu_mem : u ∈ sortedUBs F α x :=
        mem_sortedUBs_iff.mpr (mem_ubFinset_iff.mpr ⟨r, hf, hu⟩)
      obtain ⟨p, hp_lt, rfl⟩ := List.mem_iff_getElem.mp hu_mem
      by_contra hnot
      have hlt : (sortedUBs F α x)[p]'hp_lt < (sortedUBs F α x)[i.val] := lt_of_not_ge hnot
      have hp_lt_i : (⟨p, hp_lt⟩ : Fin (sortedUBs F α x).length) < i := by
        by_contra hge
        have hle : i ≤ ⟨p, hp_lt⟩ := not_lt.mp hge
        exact not_lt_of_ge (sortedUBs_mono F α x hle) hlt
      exact not_lt_of_ge hvu (mem_upperInterval_gt_of_lt hp_lt_i hv)
    · exfalso
      have hb_mem : b ∈ sortedLBs F α x :=
        mem_sortedLBs_iff.mpr (mem_lbFinset_iff.mpr ⟨r, hf, hb⟩)
      have hu_lt := sortedUBs_lt_current hMRA hRay (List.getElem_mem i.isLt)
      have hl_gt := current_lt_sortedLBs hMRA hRay hb_mem
      exact not_lt_of_ge (le_trans hbv hv_le) (lt_trans hu_lt hl_gt)
  · rintro ⟨u, hu, hiu⟩
    exact Or.inl ⟨u, hu, le_trans hv_le hiu⟩

/-- Exact characterization of when a falsified clause becomes satisfied inside `lowerInterval j`:
iff its lower bound exists and is `≤ LB^j(x)` (independent of the specific point `v`). -/
theorem holds_on_lowerInterval_iff {X P : Type*} [DecidableEq X] {F : Formula X P}
    (hMRA : F.IsMRA) (hRay : F.IsRayFormula) {α : Assignment X P} {x : X}
    {j : Fin (sortedLBs F α x).length} {v : ℝ} (hv : v ∈ lowerInterval F α x j)
    {r : Fin F.length} (hf : ¬ F[r.val].Holds α) :
    F[r.val].Holds (α.updateReal x v) ↔
      ∃ b, clauseLB α x F[r.val] = some b ∧ b ≤ (sortedLBs F α x)[j.val] := by
  have hc_mem : F[r.val] ∈ F := List.getElem_mem r.isLt
  rw [clause_holds_updateReal_iff_bounds ((Formula.isMRA_iff.mp hMRA) _ hc_mem)
    ((Formula.isRayFormula_iff.mp hRay) _ hc_mem) hf v]
  have hv_ge : (sortedLBs F α x)[j.val] ≤ InfBound.ofReal v := mem_lowerInterval_ge hv
  constructor
  · rintro (⟨u, hu, hvu⟩ | ⟨b, hb, hbv⟩)
    · exfalso
      have hu_mem : u ∈ sortedUBs F α x :=
        mem_sortedUBs_iff.mpr (mem_ubFinset_iff.mpr ⟨r, hf, hu⟩)
      have hu_lt := sortedUBs_lt_current hMRA hRay hu_mem
      have hl_gt := current_lt_sortedLBs hMRA hRay (List.getElem_mem j.isLt)
      exact not_lt_of_ge (le_trans hv_ge hvu) (lt_trans hu_lt hl_gt)
    · refine ⟨b, hb, ?_⟩
      have hb_mem : b ∈ sortedLBs F α x :=
        mem_sortedLBs_iff.mpr (mem_lbFinset_iff.mpr ⟨r, hf, hb⟩)
      obtain ⟨p, hp_lt, rfl⟩ := List.mem_iff_getElem.mp hb_mem
      by_contra hnot
      have hlt : (sortedLBs F α x)[j.val] < (sortedLBs F α x)[p]'hp_lt := lt_of_not_ge hnot
      have hp_lt_j : (⟨p, hp_lt⟩ : Fin (sortedLBs F α x).length) < j := by
        by_contra hge
        have hle : j ≤ ⟨p, hp_lt⟩ := not_lt.mp hge
        exact not_lt_of_ge (sortedLBs_anti F α x hle) hlt
      exact not_lt_of_ge hbv (mem_lowerInterval_lt_of_lt hp_lt_j hv)
  · rintro ⟨b, hb, hbj⟩
    exact Or.inr ⟨b, hb, le_trans hbj hv_ge⟩

/-- No falsified clause becomes satisfied inside the central interval `middleInterval`
(`main.tex:278`). -/
theorem not_holds_on_middleInterval {X P : Type*} [DecidableEq X] {F : Formula X P}
    (hMRA : F.IsMRA) (hRay : F.IsRayFormula) {α : Assignment X P} {x : X} {v : ℝ}
    (hv : v ∈ middleInterval F α x) {r : Fin F.length} (hf : ¬ F[r.val].Holds α) :
    ¬ F[r.val].Holds (α.updateReal x v) := by
  have hc_mem : F[r.val] ∈ F := List.getElem_mem r.isLt
  rw [clause_holds_updateReal_iff_bounds ((Formula.isMRA_iff.mp hMRA) _ hc_mem)
    ((Formula.isRayFormula_iff.mp hRay) _ hc_mem) hf v]
  rintro (⟨u, hu, hvu⟩ | ⟨b, hb, hbv⟩)
  · have hu_mem := mem_sortedUBs_iff.mpr (mem_ubFinset_iff.mpr ⟨r, hf, hu⟩)
    exact not_lt_of_ge hvu (hv.1 u hu_mem)
  · have hb_mem := mem_sortedLBs_iff.mpr (mem_lbFinset_iff.mpr ⟨r, hf, hb⟩)
    exact not_lt_of_ge hbv (hv.2 b hb_mem)

/-- Every point in `middleInterval` has `make(op(x, v)) = 0` (`main.tex:278`). -/
theorem make_middleInterval_eq_zero {X P : Type*} [DecidableEq X] {F : Formula X P}
    (hMRA : F.IsMRA) (hRay : F.IsRayFormula) {α : Assignment X P} {x : X} {v : ℝ}
    (hv : v ∈ middleInterval F α x) :
    make F α ⟨x, v⟩ = 0 := by
  by_contra hne
  have hpos : 0 < make F α ⟨x, v⟩ := Nat.pos_of_ne_zero hne
  obtain ⟨r, hf, hsat⟩ := (make_pos_iff F α ⟨x, v⟩).mp hpos
  rw [applyRealOp_eq] at hsat
  exact not_holds_on_middleInterval hMRA hRay hv hf hsat

/-- Every point in an upper interval `upperInterval i` has strictly positive make value
(`main.tex:278`). -/
theorem make_upperInterval_pos {X P : Type*} [DecidableEq X] {F : Formula X P}
    (hMRA : F.IsMRA) (hRay : F.IsRayFormula) {α : Assignment X P} {x : X}
    {i : Fin (sortedUBs F α x).length} {v : ℝ} (hv : v ∈ upperInterval F α x i) :
    0 < make F α ⟨x, v⟩ := by
  obtain ⟨r, hf, hr⟩ := mem_ubFinset_iff.mp (mem_sortedUBs_iff.mp (List.getElem_mem i.isLt))
  refine (make_pos_iff F α ⟨x, v⟩).mpr ⟨r, hf, ?_⟩
  rw [applyRealOp_eq]
  exact (holds_on_upperInterval_iff hMRA hRay hv hf).mpr ⟨_, hr, le_rfl⟩

/-- Every point in a lower interval `lowerInterval j` has strictly positive make value
(`main.tex:278`). -/
theorem make_lowerInterval_pos {X P : Type*} [DecidableEq X] {F : Formula X P}
    (hMRA : F.IsMRA) (hRay : F.IsRayFormula) {α : Assignment X P} {x : X}
    {j : Fin (sortedLBs F α x).length} {v : ℝ} (hv : v ∈ lowerInterval F α x j) :
    0 < make F α ⟨x, v⟩ := by
  obtain ⟨r, hf, hr⟩ := mem_lbFinset_iff.mp (mem_sortedLBs_iff.mp (List.getElem_mem j.isLt))
  refine (make_pos_iff F α ⟨x, v⟩).mpr ⟨r, hf, ?_⟩
  rw [applyRealOp_eq]
  exact (holds_on_lowerInterval_iff hMRA hRay hv hf).mpr ⟨_, hr, le_rfl⟩

/-- Main Equi-Make Theorem (`main.tex:276`): for every interval `I` in `IP(x)` and any two values
`v₁, v₂ ∈ I`, `make(op(x, v₁)) = make(op(x, v₂))`. -/
theorem intervalPartition_equiMake {X P : Type*} [DecidableEq X] {F : Formula X P}
    (hMRA : F.IsMRA) (hRay : F.IsRayFormula) (α : Assignment X P) (x : X)
    {I : Set ℝ} (hI : I ∈ intervalPartition F α x) {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ I) (hv₂ : v₂ ∈ I) :
    make F α ⟨x, v₁⟩ = make F α ⟨x, v₂⟩ := by
  obtain ⟨p, rfl⟩ := mem_intervalPartition_iff.mp hI
  cases p with
  | upper i =>
    refine make_eq_of_iff fun r hf ↦ ?_
    rw [applyRealOp_eq, applyRealOp_eq, holds_on_upperInterval_iff hMRA hRay hv₁ hf,
      holds_on_upperInterval_iff hMRA hRay hv₂ hf]
  | middle =>
    rw [make_middleInterval_eq_zero hMRA hRay hv₁, make_middleInterval_eq_zero hMRA hRay hv₂]
  | lower j =>
    refine make_eq_of_iff fun r hf ↦ ?_
    rw [applyRealOp_eq, applyRealOp_eq, holds_on_lowerInterval_iff hMRA hRay hv₁ hf,
      holds_on_lowerInterval_iff hMRA hRay hv₂ hf]

/-- Make value strictly decreases as the upper-interval index `i` increases (moving right toward
`α(x)`). -/
theorem make_upperInterval_strictAnti {X P : Type*} [DecidableEq X] {F : Formula X P}
    (hMRA : F.IsMRA) (hRay : F.IsRayFormula) {α : Assignment X P} {x : X}
    {i₁ i₂ : Fin (sortedUBs F α x).length} (hlt : i₁ < i₂)
    {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ upperInterval F α x i₁) (hv₂ : v₂ ∈ upperInterval F α x i₂) :
    make F α ⟨x, v₂⟩ < make F α ⟨x, v₁⟩ := by
  have hub_lt : (sortedUBs F α x)[i₁.val] < (sortedUBs F α x)[i₂.val] :=
    sortedUBs_strictMono F α x hlt
  obtain ⟨r₀, hf₀, hr₀⟩ := mem_ubFinset_iff.mp (mem_sortedUBs_iff.mp (List.getElem_mem i₁.isLt))
  refine make_lt_of_imp_and_exists ?_ ⟨r₀, hf₀, ?_, ?_⟩
  · intro r hf hsat2
    rw [applyRealOp_eq] at hsat2 ⊢
    obtain ⟨u, hu, hiu⟩ := (holds_on_upperInterval_iff hMRA hRay hv₂ hf).mp hsat2
    exact (holds_on_upperInterval_iff hMRA hRay hv₁ hf).mpr ⟨u, hu, le_trans (le_of_lt hub_lt) hiu⟩
  · rw [applyRealOp_eq, holds_on_upperInterval_iff hMRA hRay hv₂ hf₀]
    rintro ⟨u, hu, hiu⟩
    rw [hr₀, Option.some.injEq] at hu
    subst hu
    exact not_lt_of_ge hiu hub_lt
  · rw [applyRealOp_eq]
    exact (holds_on_upperInterval_iff hMRA hRay hv₁ hf₀).mpr ⟨_, hr₀, le_rfl⟩

/-- Make value strictly decreases as the lower-interval index `j` increases (moving left toward
`α(x)`). -/
theorem make_lowerInterval_strictAnti {X P : Type*} [DecidableEq X] {F : Formula X P}
    (hMRA : F.IsMRA) (hRay : F.IsRayFormula) {α : Assignment X P} {x : X}
    {j₁ j₂ : Fin (sortedLBs F α x).length} (hlt : j₁ < j₂)
    {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ lowerInterval F α x j₁) (hv₂ : v₂ ∈ lowerInterval F α x j₂) :
    make F α ⟨x, v₂⟩ < make F α ⟨x, v₁⟩ := by
  have hlb_lt : (sortedLBs F α x)[j₂.val] < (sortedLBs F α x)[j₁.val] :=
    sortedLBs_strictAnti F α x hlt
  obtain ⟨r₀, hf₀, hr₀⟩ := mem_lbFinset_iff.mp (mem_sortedLBs_iff.mp (List.getElem_mem j₁.isLt))
  refine make_lt_of_imp_and_exists ?_ ⟨r₀, hf₀, ?_, ?_⟩
  · intro r hf hsat2
    rw [applyRealOp_eq] at hsat2 ⊢
    obtain ⟨b, hb, hbj⟩ := (holds_on_lowerInterval_iff hMRA hRay hv₂ hf).mp hsat2
    exact (holds_on_lowerInterval_iff hMRA hRay hv₁ hf).mpr ⟨b, hb, le_trans hbj (le_of_lt hlb_lt)⟩
  · rw [applyRealOp_eq, holds_on_lowerInterval_iff hMRA hRay hv₂ hf₀]
    rintro ⟨b, hb, hbj⟩
    rw [hr₀, Option.some.injEq] at hb
    subst hb
    exact not_lt_of_ge hbj hlb_lt
  · rw [applyRealOp_eq]
    exact (holds_on_lowerInterval_iff hMRA hRay hv₁ hf₀).mpr ⟨_, hr₀, le_rfl⟩

/-- Every piece of `IP(x)` is a maximal equi-make interval (Definition 5,
`main.tex:237-239, 267`). -/
theorem partitionSet_maximalEquiMake {X P : Type*} [DecidableEq X] {F : Formula X P}
    (hMRA : F.IsMRA) (hRay : F.IsRayFormula) (α : Assignment X P) (x : X)
    (p : PartitionPiece (sortedUBs F α x).length (sortedLBs F α x).length) :
    IsMaximalEquiMakeInterval F α x (partitionSet F α x p) := by
  have hp_mem : partitionSet F α x p ∈ intervalPartition F α x :=
    mem_intervalPartition_iff.mpr ⟨p, rfl⟩
  have hp_eq : IsEquiMakeInterval F α x (partitionSet F α x p) :=
    ⟨partitionSet_nonempty hMRA hRay α x p, partitionSet_ordConnected F α x p,
      fun _ hv₁ _ hv₂ ↦ intervalPartition_equiMake hMRA hRay α x hp_mem hv₁ hv₂⟩
  refine ⟨hp_eq, ?_⟩
  intro J hJ hsub
  refine Set.Subset.antisymm ?_ hsub
  intro w hwJ
  by_contra hw_not
  obtain ⟨v, hvI⟩ := partitionSet_nonempty hMRA hRay α x p
  have hvJ : v ∈ J := hsub hvI
  obtain ⟨q, hwq⟩ := partitionSet_covers F α x w
  have hpq : p ≠ q := fun h ↦ hw_not (h ▸ hwq)
  have hmake_eq : make F α ⟨x, v⟩ = make F α ⟨x, w⟩ := hJ.2.2 v hvJ w hwJ
  cases p with
  | upper i =>
    cases q with
    | upper i' =>
      have hne : i ≠ i' := fun h ↦ hpq (congrArg PartitionPiece.upper h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_gt (make_upperInterval_strictAnti hMRA hRay hlt hvI hwq) hmake_eq
      · exact ne_of_lt (make_upperInterval_strictAnti hMRA hRay hgt hwq hvI) hmake_eq
    | middle =>
      have hpos := make_upperInterval_pos hMRA hRay hvI
      have hzero := make_middleInterval_eq_zero hMRA hRay hwq
      omega
    | lower j =>
      have hv_lt : v < α.realVal x :=
        InfBound.ofReal_lt_ofReal.mp (lt_of_le_of_lt (mem_upperInterval_le hvI)
          (sortedUBs_lt_current hMRA hRay (List.getElem_mem i.isLt)))
      have hw_gt : α.realVal x < w :=
        InfBound.ofReal_lt_ofReal.mp (lt_of_lt_of_le
          (current_lt_sortedLBs hMRA hRay (List.getElem_mem j.isLt)) (mem_lowerInterval_ge hwq))
      have hmidJ : α.realVal x ∈ J := hJ.2.1.out hvJ hwJ ⟨le_of_lt hv_lt, le_of_lt hw_gt⟩
      have hpos := make_upperInterval_pos hMRA hRay hvI
      have hzero := make_middleInterval_eq_zero hMRA hRay (current_mem_middleInterval hMRA hRay α x)
      have heq_mid := hJ.2.2 v hvJ (α.realVal x) hmidJ
      omega
  | middle =>
    cases q with
    | upper i =>
      have hzero := make_middleInterval_eq_zero hMRA hRay hvI
      have hpos := make_upperInterval_pos hMRA hRay hwq
      omega
    | middle => exact hpq rfl
    | lower j =>
      have hzero := make_middleInterval_eq_zero hMRA hRay hvI
      have hpos := make_lowerInterval_pos hMRA hRay hwq
      omega
  | lower j =>
    cases q with
    | upper i =>
      have hw_lt : w < α.realVal x :=
        InfBound.ofReal_lt_ofReal.mp (lt_of_le_of_lt (mem_upperInterval_le hwq)
          (sortedUBs_lt_current hMRA hRay (List.getElem_mem i.isLt)))
      have hv_gt : α.realVal x < v :=
        InfBound.ofReal_lt_ofReal.mp (lt_of_lt_of_le
          (current_lt_sortedLBs hMRA hRay (List.getElem_mem j.isLt)) (mem_lowerInterval_ge hvI))
      have hmidJ : α.realVal x ∈ J := hJ.2.1.out hwJ hvJ ⟨le_of_lt hw_lt, le_of_lt hv_gt⟩
      have hpos := make_lowerInterval_pos hMRA hRay hvI
      have hzero := make_middleInterval_eq_zero hMRA hRay (current_mem_middleInterval hMRA hRay α x)
      have heq_mid := hJ.2.2 v hvJ (α.realVal x) hmidJ
      omega
    | middle =>
      have hpos := make_lowerInterval_pos hMRA hRay hvI
      have hzero := make_middleInterval_eq_zero hMRA hRay hwq
      omega
    | lower j' =>
      have hne : j ≠ j' := fun h ↦ hpq (congrArg PartitionPiece.lower h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_gt (make_lowerInterval_strictAnti hMRA hRay hlt hvI hwq) hmake_eq
      · exact ne_of_lt (make_lowerInterval_strictAnti hMRA hRay hgt hwq hvI) hmake_eq

/-- Counterexample showing that a positive equality clause `(x = 5)` breaks the equi-make
property of the ray-based partition `IP(x)` (`main.tex:133, 276`). -/
theorem equality_clause_breaks_ray_partition :
    let F : Formula Unit Empty := [[Literal.arith ⟨MvPolynomial.X (), .eq, 5⟩ true]]
    let α : Assignment Unit Empty := ⟨fun _ ↦ 0, Empty.elim⟩
    F.IsLRA ∧ sortedUBs F α () = [] ∧ sortedLBs F α () = [] ∧
      middleInterval F α () = Set.univ ∧
      make F α ⟨(), 0⟩ = 0 ∧ make F α ⟨(), 5⟩ = 1 := by
  dsimp only
  set c : Clause Unit Empty := [Literal.arith ⟨MvPolynomial.X (), .eq, 5⟩ true]
  set F : Formula Unit Empty := [c]
  set α : Assignment Unit Empty := ⟨fun _ ↦ 0, Empty.elim⟩
  have hLRA : F.IsLRA := by
    rw [Formula.isLRA_iff]
    intro c' hc'
    simp only [F, List.mem_singleton] at hc'
    subst hc'
    rw [Clause.isLinear_iff]
    intro l hl
    simp only [c, List.mem_singleton] at hl
    subst hl
    rw [Literal.isLinear_arith, Atom.isLinear_iff, isLinearPoly_iff, MvPolynomial.totalDegree_X]
  have hU : sortedUBs F α () = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro u hu
    obtain ⟨i, _, hi⟩ := mem_ubFinset_iff.mp (mem_sortedUBs_iff.mp hu)
    have hci : F[i.val] = c := by simp [F]
    rw [hci] at hi
    simp [c] at hi
  have hL : sortedLBs F α () = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro b hb
    obtain ⟨i, _, hi⟩ := mem_lbFinset_iff.mp (mem_sortedLBs_iff.mp hb)
    have hci : F[i.val] = c := by simp [F]
    rw [hci] at hi
    simp [c] at hi
  have hmid : middleInterval F α () = Set.univ := by
    ext v
    simp [middleInterval, hU, hL]
  have hf : ¬ c.Holds α := by
    simp [c, α, Clause.holds_iff, Literal.holds_arith_true, Atom.holds_iff]
  have hnsat0 : ¬ c.Holds (applyRealOp α ⟨(), 0⟩) := by
    rw [applyRealOp_eq]
    simp [c, Clause.holds_iff, Literal.holds_arith_true, Atom.holds_iff]
  have hsat5 : c.Holds (applyRealOp α ⟨(), 5⟩) := by
    rw [applyRealOp_eq]
    simp [c, Clause.holds_iff, Literal.holds_arith_true, Atom.holds_iff]
  exact ⟨hLRA, hU, hL, hmid, make_singleton_eq_zero hnsat0, make_singleton_eq_one hf hsat5⟩

/-! ### Candidate Values for Operations (`main.tex:317-333`, Section 3.3) -/

/-- Option 1 (Threshold, `main.tex:325`): when `UB^i(x)` is a closed endpoint (`sign = .zero`),
its numeric value belongs to `upperInterval F α x i`. -/
theorem threshold_mem_upperInterval {X P : Type*} [DecidableEq X] (F : Formula X P)
    (α : Assignment X P) (x : X) (i : Fin (sortedUBs F α x).length)
    (hclosed : (sortedUBs F α x)[i.val].sign = .zero) :
    (sortedUBs F α x)[i.val].val ∈ upperInterval F α x i := by
  have heq : InfBound.ofReal (sortedUBs F α x)[i.val].val = (sortedUBs F α x)[i.val] :=
    InfBound.ext (InfBound.ofReal_val _) ((InfBound.ofReal_sign _).trans hclosed.symm)
  refine ⟨fun hpos ↦ ?_, by rw [heq]⟩
  rw [heq]
  exact sortedUBs_strictMono F α x (i := ⟨i.val - 1, by omega⟩) (j := i)
    (by change i.val - 1 < i.val; omega)

/-- Option 1 (Threshold, `main.tex:325`): when `LB^j(x)` is a closed endpoint (`sign = .zero`),
its numeric value belongs to `lowerInterval F α x j`. -/
theorem threshold_mem_lowerInterval {X P : Type*} [DecidableEq X] (F : Formula X P)
    (α : Assignment X P) (x : X) (j : Fin (sortedLBs F α x).length)
    (hclosed : (sortedLBs F α x)[j.val].sign = .zero) :
    (sortedLBs F α x)[j.val].val ∈ lowerInterval F α x j := by
  have heq : InfBound.ofReal (sortedLBs F α x)[j.val].val = (sortedLBs F α x)[j.val] :=
    InfBound.ext (InfBound.ofReal_val _) ((InfBound.ofReal_sign _).trans hclosed.symm)
  refine ⟨by rw [heq], fun hpos ↦ ?_⟩
  rw [heq]
  exact sortedLBs_strictAnti F α x (i := ⟨j.val - 1, by omega⟩) (j := j)
    (by change j.val - 1 < j.val; omega)

/-- Any value strictly between `u₁.val` and `u₂.val` belongs to `upperInterval F α x (k + 1)`. -/
theorem mem_upperInterval_of_Ioo {X P : Type*} [DecidableEq X] (F : Formula X P)
    (α : Assignment X P) (x : X) {k : ℕ} (hk : k + 1 < (sortedUBs F α x).length) {v : ℝ}
    (hv1 : (sortedUBs F α x)[k].val < v) (hv2 : v < (sortedUBs F α x)[k + 1].val) :
    v ∈ upperInterval F α x ⟨k + 1, hk⟩ := by
  refine ⟨fun _ ↦ ?_, ?_⟩
  · rw [InfBound.lt_iff]; left; simpa using hv1
  · rw [InfBound.le_iff]; left; simpa using hv2

/-- Any value strictly between `l₂.val` and `l₁.val` belongs to `lowerInterval F α x (k + 1)`. -/
theorem mem_lowerInterval_of_Ioo {X P : Type*} [DecidableEq X] (F : Formula X P)
    (α : Assignment X P) (x : X) {k : ℕ} (hk : k + 1 < (sortedLBs F α x).length) {v : ℝ}
    (hv1 : (sortedLBs F α x)[k + 1].val < v) (hv2 : v < (sortedLBs F α x)[k].val) :
    v ∈ lowerInterval F α x ⟨k + 1, hk⟩ := by
  refine ⟨?_, fun _ ↦ ?_⟩
  · rw [InfBound.le_iff]; left; simpa using hv1
  · rw [InfBound.lt_iff]; left; simpa using hv2

private theorem midpoint_mem_Ioo {a b : ℝ} (hab : a < b) : a < (a + b) / 2 ∧ (a + b) / 2 < b := by
  constructor <;> linarith

/-- Option 2 on bounded upper intervals (`main.tex:326`): whenever `UB^k.val < UB^{k+1}.val`,
their midpoint lies inside `upperInterval F α x ⟨k + 1, hk⟩`. -/
theorem midpoint_mem_upperInterval {X P : Type*} [DecidableEq X] (F : Formula X P)
    (α : Assignment X P) (x : X) {k : ℕ} (hk : k + 1 < (sortedUBs F α x).length)
    (hlt : (sortedUBs F α x)[k].val < (sortedUBs F α x)[k + 1].val) :
    ((sortedUBs F α x)[k].val + (sortedUBs F α x)[k + 1].val) / 2 ∈
      upperInterval F α x ⟨k + 1, hk⟩ :=
  mem_upperInterval_of_Ioo F α x hk (midpoint_mem_Ioo hlt).1 (midpoint_mem_Ioo hlt).2

/-- Option 2 on bounded lower intervals (`main.tex:326`): whenever `LB^{k+1}.val < LB^k.val`,
their midpoint lies inside `lowerInterval F α x ⟨k + 1, hk⟩`. -/
theorem midpoint_mem_lowerInterval {X P : Type*} [DecidableEq X] (F : Formula X P)
    (α : Assignment X P) (x : X) {k : ℕ} (hk : k + 1 < (sortedLBs F α x).length)
    (hlt : (sortedLBs F α x)[k + 1].val < (sortedLBs F α x)[k].val) :
    ((sortedLBs F α x)[k + 1].val + (sortedLBs F α x)[k].val) / 2 ∈
      lowerInterval F α x ⟨k + 1, hk⟩ :=
  mem_lowerInterval_of_Ioo F α x hk (midpoint_mem_Ioo hlt).1 (midpoint_mem_Ioo hlt).2

/-- Farey mediant `(a + c) / (b + d)` of two fractions `a / b` and `c / d` (`main.tex:327`). -/
def mediant (a c : ℤ) (b d : ℕ) : ℚ :=
  ((a + c : ℤ) : ℚ) / ((b + d : ℕ) : ℚ)

/-- Farey mediant of two rational numbers using their canonical reduced numerators and
denominators (`main.tex:327`). -/
def ratMediant (q₁ q₂ : ℚ) : ℚ :=
  mediant q₁.num q₂.num q₁.den q₂.den

/-- Mediant inequality (`main.tex:327`): if `b > 0`, `d > 0`, and `a / b < c / d`, then
`a / b < (a + c) / (b + d) < c / d`. -/
theorem mediant_mem_Ioo {a c : ℤ} {b d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hlt : (a : ℚ) / (b : ℚ) < (c : ℚ) / (d : ℚ)) :
    (a : ℚ) / (b : ℚ) < mediant a c b d ∧ mediant a c b d < (c : ℚ) / (d : ℚ) := by
  have hb' : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have hd' : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hbd' : (0 : ℚ) < ((b + d : ℕ) : ℚ) := by
    push_cast
    linarith
  have hcross : (a : ℚ) * (d : ℚ) < (c : ℚ) * (b : ℚ) := by
    rwa [div_lt_div_iff₀ hb' hd'] at hlt
  unfold mediant
  constructor
  · rw [div_lt_div_iff₀ hb' hbd']
    push_cast
    linarith
  · rw [div_lt_div_iff₀ hbd' hd']
    push_cast
    linarith

/-- For any rationals `q₁ < q₂`, `ratMediant q₁ q₂` lies strictly inside `(q₁, q₂)`
(`main.tex:327`). -/
theorem ratMediant_mem_Ioo {q₁ q₂ : ℚ} (hlt : q₁ < q₂) :
    q₁ < ratMediant q₁ q₂ ∧ ratMediant q₁ q₂ < q₂ := by
  have h1 : q₁ = (q₁.num : ℚ) / (q₁.den : ℚ) := (Rat.num_div_den q₁).symm
  have h2 : q₂ = (q₂.num : ℚ) / (q₂.den : ℚ) := (Rat.num_div_den q₂).symm
  rw [h1, h2] at hlt
  have hm := mediant_mem_Ioo q₁.den_pos q₂.den_pos hlt
  simpa [ratMediant, ← h1, ← h2] using hm

/-- Reduced denominator of `ratMediant q₁ q₂` is bounded above by `q₁.den + q₂.den`
(`main.tex:327, 332`). -/
theorem ratMediant_den_le (q₁ q₂ : ℚ) : (ratMediant q₁ q₂).den ≤ q₁.den + q₂.den := by
  have hpos : 0 < q₁.den + q₂.den := Nat.add_pos_left q₁.den_pos q₂.den
  have heq : ratMediant q₁ q₂ = Rat.divInt (q₁.num + q₂.num) (q₁.den + q₂.den : ℕ) := by
    unfold ratMediant mediant
    rw [Rat.divInt_eq_div]
    norm_cast
  rw [heq]
  have hdvdℤ : ((Rat.divInt (q₁.num + q₂.num) (q₁.den + q₂.den : ℕ)).den : ℤ) ∣
      ((q₁.den + q₂.den : ℕ) : ℤ) := by
    simpa [Int.natCast_add] using Rat.den_dvd (q₁.num + q₂.num) ((q₁.den + q₂.den : ℕ) : ℤ)
  exact Nat.le_of_dvd hpos (Int.natCast_dvd_natCast.mp hdvdℤ)

/-- Whether an integer exists in the open rational interval `(q₁, q₂)` (`main.tex:327`). -/
def ExistsIntInIoo (q₁ q₂ : ℚ) : Prop :=
  ∃ z : ℤ, q₁ < (z : ℚ) ∧ (z : ℚ) < q₂

private theorem smallestInt_mem_Ioo {q₁ q₂ : ℚ} (h : ((⌊q₁⌋ + 1 : ℤ) : ℚ) < q₂) :
    q₁ < ((⌊q₁⌋ + 1 : ℤ) : ℚ) ∧ ((⌊q₁⌋ + 1 : ℤ) : ℚ) < q₂ := by
  exact ⟨by push_cast; exact Int.lt_floor_add_one q₁, h⟩

private theorem smallestInt_le_of_mem_Ioo {q₁ : ℚ} {z : ℤ} (hz : q₁ < (z : ℚ)) :
    ⌊q₁⌋ + 1 ≤ z := by
  have hlt : ⌊q₁⌋ < z := (Int.floor_lt).mpr hz
  omega

private theorem largestInt_mem_Ioo {q₁ q₂ : ℚ} (h : q₁ < ((⌈q₂⌉ - 1 : ℤ) : ℚ)) :
    q₁ < ((⌈q₂⌉ - 1 : ℤ) : ℚ) ∧ ((⌈q₂⌉ - 1 : ℤ) : ℚ) < q₂ := by
  have hceil : (⌈q₂⌉ : ℚ) < q₂ + 1 := Int.ceil_lt_add_one q₂
  exact ⟨h, by push_cast; linarith⟩

private theorem le_largestInt_of_mem_Ioo {q₂ : ℚ} {z : ℤ} (hz : (z : ℚ) < q₂) :
    z ≤ ⌈q₂⌉ - 1 := by
  have hlt : z < ⌈q₂⌉ := (Int.lt_ceil).mpr hz
  omega

/-- Existence of an integer in `(q₁, q₂)` is decidably characterized by `⌊q₁⌋ + 1 < q₂`. -/
theorem existsIntInIoo_iff_floor {q₁ q₂ : ℚ} :
    ExistsIntInIoo q₁ q₂ ↔ ((⌊q₁⌋ + 1 : ℤ) : ℚ) < q₂ := by
  constructor
  · rintro ⟨z, hz1, hz2⟩
    have hle : ((⌊q₁⌋ + 1 : ℤ) : ℚ) ≤ (z : ℚ) := by
      exact_mod_cast smallestInt_le_of_mem_Ioo hz1
    exact lt_of_le_of_lt hle hz2
  · intro h
    exact ⟨⌊q₁⌋ + 1, smallestInt_mem_Ioo h⟩

/-- Existence of an integer in `(q₁, q₂)` is also characterized by `q₁ < ⌈q₂⌉ - 1`. -/
theorem existsIntInIoo_iff_ceil {q₁ q₂ : ℚ} :
    ExistsIntInIoo q₁ q₂ ↔ q₁ < ((⌈q₂⌉ - 1 : ℤ) : ℚ) := by
  constructor
  · rintro ⟨z, hz1, hz2⟩
    have hle : (z : ℚ) ≤ ((⌈q₂⌉ - 1 : ℤ) : ℚ) := by
      exact_mod_cast le_largestInt_of_mem_Ioo hz2
    exact lt_of_lt_of_le hz1 hle
  · intro h
    exact ⟨⌈q₂⌉ - 1, largestInt_mem_Ioo h⟩

/-- Option 3 candidate for upper open interval `(q₁, q₂)`: largest integer in `(q₁, q₂)` if one
exists, otherwise the Farey mediant `ratMediant q₁ q₂` (`main.tex:327`). -/
def upperOpenCandidate (q₁ q₂ : ℚ) : ℚ :=
  if q₁ < ((⌈q₂⌉ - 1 : ℤ) : ℚ) then ((⌈q₂⌉ - 1 : ℤ) : ℚ) else ratMediant q₁ q₂

/-- Option 3 candidate for lower open interval `(q₁, q₂)`: smallest integer in `(q₁, q₂)` if one
exists, otherwise the Farey mediant `ratMediant q₁ q₂` (`main.tex:327`). -/
def lowerOpenCandidate (q₁ q₂ : ℚ) : ℚ :=
  if ((⌊q₁⌋ + 1 : ℤ) : ℚ) < q₂ then ((⌊q₁⌋ + 1 : ℤ) : ℚ) else ratMediant q₁ q₂

/-- `upperOpenCandidate q₁ q₂` always lies strictly inside `(q₁, q₂)` whenever `q₁ < q₂`
(`main.tex:327`). -/
theorem upperOpenCandidate_mem_Ioo {q₁ q₂ : ℚ} (hlt : q₁ < q₂) :
    q₁ < upperOpenCandidate q₁ q₂ ∧ upperOpenCandidate q₁ q₂ < q₂ := by
  unfold upperOpenCandidate
  split_ifs with h
  · exact largestInt_mem_Ioo h
  · exact ratMediant_mem_Ioo hlt

/-- `lowerOpenCandidate q₁ q₂` always lies strictly inside `(q₁, q₂)` whenever `q₁ < q₂`
(`main.tex:327`). -/
theorem lowerOpenCandidate_mem_Ioo {q₁ q₂ : ℚ} (hlt : q₁ < q₂) :
    q₁ < lowerOpenCandidate q₁ q₂ ∧ lowerOpenCandidate q₁ q₂ < q₂ := by
  unfold lowerOpenCandidate
  split_ifs with h
  · exact smallestInt_mem_Ioo h
  · exact ratMediant_mem_Ioo hlt

/-- For the unbounded upper interval `(-∞, UB¹]`, the integer `⌈UB¹.val⌉ - 1` always lies inside
`upperInterval F α x ⟨0, h⟩` (for both closed and strict endpoints). -/
theorem unbounded_upperInt_mem {X P : Type*} [DecidableEq X] (F : Formula X P)
    (α : Assignment X P) (x : X) (h : 0 < (sortedUBs F α x).length) :
    (((⌈(sortedUBs F α x)[0].val⌉ - 1 : ℤ) : ℚ) : ℝ) ∈ upperInterval F α x ⟨0, h⟩ := by
  refine ⟨fun hpos ↦ by dsimp only at hpos; omega, ?_⟩
  rw [InfBound.le_iff]
  left
  have hceil : (⌈(sortedUBs F α x)[0].val⌉ : ℝ) < (sortedUBs F α x)[0].val + 1 :=
    Int.ceil_lt_add_one _
  simp only [InfBound.ofReal_val]
  push_cast
  linarith

/-- For the unbounded lower interval `[LB¹, ∞)`, the integer `⌊LB¹.val⌋ + 1` always lies inside
`lowerInterval F α x ⟨0, h⟩` (for both closed and strict endpoints). -/
theorem unbounded_lowerInt_mem {X P : Type*} [DecidableEq X] (F : Formula X P)
    (α : Assignment X P) (x : X) (h : 0 < (sortedLBs F α x).length) :
    (((⌊(sortedLBs F α x)[0].val⌋ + 1 : ℤ) : ℚ) : ℝ) ∈ lowerInterval F α x ⟨0, h⟩ := by
  refine ⟨?_, fun hpos ↦ by dsimp only at hpos; omega⟩
  rw [InfBound.le_iff]
  left
  simp only [InfBound.ofReal_val]
  push_cast
  exact Int.lt_floor_add_one (sortedLBs F α x)[0].val

/-- Every candidate value lying in a positive-make interval (`upperInterval` or `lowerInterval`)
achieves strictly positive make value (`≥ 1`), and any two candidates in the same interval achieve
the exact same make value (`main.tex:321-332, 397`). -/
theorem candidate_make_pos_and_eq {X P : Type*} [DecidableEq X] {F : Formula X P}
    (hMRA : F.IsMRA) (hRay : F.IsRayFormula) (α : Assignment X P) (x : X)
    {p : PartitionPiece (sortedUBs F α x).length (sortedLBs F α x).length}
    (hp : p ≠ .middle) {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ partitionSet F α x p)
    (hv₂ : v₂ ∈ partitionSet F α x p) :
    1 ≤ make F α ⟨x, v₁⟩ ∧ make F α ⟨x, v₁⟩ = make F α ⟨x, v₂⟩ := by
  have heq := intervalPartition_equiMake hMRA hRay α x (mem_intervalPartition_iff.mpr ⟨p, rfl⟩)
    hv₁ hv₂
  cases p with
  | upper i => exact ⟨make_upperInterval_pos hMRA hRay hv₁, heq⟩
  | middle => exact absurd rfl hp
  | lower j => exact ⟨make_lowerInterval_pos hMRA hRay hv₁, heq⟩

end Papers.arxiv_2303_06676
