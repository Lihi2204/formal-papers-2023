module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Borodin, Christodoulos Karavasilis,
   "Any-Order Online Interval Selection", arXiv:2303.06127, https://arxiv.org/abs/2303.06127.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Any-Order Online Interval Selection: Core Definitions

Core interval, feasibility, optimality, and deterministic/memoryless online algorithm models for
Allan Borodin and Christodoulos Karavasilis, *Any-Order Online Interval Selection*
(`arXiv:2303.06127`, Section 2 and Section 3.1).

## Main definitions

- `HalfOpenInterval`: a real half-open interval `[start, finish)` with `start < finish`.
- `HalfOpenInterval.Conflicts`, `HalfOpenInterval.Subsumes`,
  `HalfOpenInterval.ProperSubsumes`, `HalfOpenInterval.PartialConflict`,
  `HalfOpenInterval.LeftConflict`, `HalfOpenInterval.RightConflict`: interval conflict
  relations (Section 2, Figure `fig:conflicts`).
- `IsFeasible`, `IsFeasibleFor`, `optSize`, `distinctLengths`, `numDistinctLengths`,
  `nestingDepth`, `NoProperInclusions`: offline feasibility, optimal size, distinct lengths,
  and nesting depth.
- `DetAlg`, `IrrevocableDetAlg`, `DetMemAlg`: deterministic, irrevocable, and deterministic
  memoryless online interval selection models.
-/

public section

namespace Papers.arxiv_2303_06127

/-! ### Half-open intervals and conflict relations -/

/-- A non-empty half-open real interval `[start, finish)` with `start < finish`
(Section 2, `main.tex:112`). -/
@[ext]
public structure HalfOpenInterval where
  /-- Left endpoint `s_i` of the interval. -/
  start : ℝ
  /-- Right endpoint `f_i` of the interval. -/
  finish : ℝ
  /-- Strict positivity of the interval length (`s_i < f_i`). -/
  start_lt_finish : start < finish

namespace HalfOpenInterval

/-- The subset `[I.start, I.finish) ⊆ ℝ` occupied by `I`. -/
public def toSet (I : HalfOpenInterval) : Set ℝ :=
  Set.Ico I.start I.finish

/-- The length `I.finish - I.start` of `I`. -/
public def length (I : HalfOpenInterval) : ℝ :=
  I.finish - I.start

/-- Formula for `I.length`. -/
public theorem length_eq (I : HalfOpenInterval) : I.length = I.finish - I.start := by
  unfold length
  exact Eq.refl (I.finish - I.start)

/-- Every half-open interval has strictly positive length. -/
public theorem length_pos (I : HalfOpenInterval) : 0 < I.length := by
  unfold length
  linarith [I.start_lt_finish]

/-- The set `I.toSet` is nonempty (contains `I.start`). -/
public theorem toSet_nonempty (I : HalfOpenInterval) : I.toSet.Nonempty :=
  ⟨I.start, le_rfl, I.start_lt_finish⟩

/-- Membership in `I.toSet`. -/
public theorem mem_toSet_iff (I : HalfOpenInterval) (x : ℝ) :
    x ∈ I.toSet ↔ I.start ≤ x ∧ x < I.finish := by
  unfold toSet
  exact @Set.mem_Ico ℝ _ I.start I.finish x

/-- Two intervals conflict iff their half-open sets intersect (Section 2, `main.tex:112`). -/
public def Conflicts (I J : HalfOpenInterval) : Prop :=
  (I.toSet ∩ J.toSet).Nonempty

/-- Algebraic characterization of interval conflict: `I.start < J.finish ∧ J.start < I.finish`. -/
public theorem conflicts_iff (I J : HalfOpenInterval) :
    I.Conflicts J ↔ I.start < J.finish ∧ J.start < I.finish := by
  constructor
  · rintro ⟨x, ⟨hIs, hIf⟩, ⟨hJs, hJf⟩⟩
    exact ⟨lt_of_le_of_lt hIs hJf, lt_of_le_of_lt hJs hIf⟩
  · rintro ⟨h1, h2⟩
    refine ⟨max I.start J.start, ?_, ?_⟩
    · exact ⟨le_max_left _ _, max_lt I.start_lt_finish h2⟩
    · exact ⟨le_max_right _ _, max_lt h1 J.start_lt_finish⟩

/-- Every interval conflicts with itself. -/
public theorem conflicts_self (I : HalfOpenInterval) : I.Conflicts I :=
  (conflicts_iff I I).mpr ⟨I.start_lt_finish, I.start_lt_finish⟩

/-- Conflict is symmetric. -/
public theorem Conflicts.symm {I J : HalfOpenInterval} (h : I.Conflicts J) : J.Conflicts I := by
  rw [conflicts_iff] at h ⊢
  exact ⟨h.2, h.1⟩

/-- Disjointness characterization for half-open intervals. -/
public theorem not_conflicts_iff (I J : HalfOpenInterval) :
    ¬ I.Conflicts J ↔ I.finish ≤ J.start ∨ J.finish ≤ I.start := by
  rw [conflicts_iff]
  push Not
  constructor
  · intro h
    by_cases h1 : I.start < J.finish
    · exact Or.inl (h h1)
    · exact Or.inr (le_of_not_gt h1)
  · rintro (h | h) h1
    · exact h
    · linarith [I.start_lt_finish, J.start_lt_finish]

/-- Adjacent intervals `[s₁, f)` and `[f, f₂)` do not conflict. -/
public theorem not_conflicts_of_finish_le_start {I J : HalfOpenInterval}
    (h : I.finish ≤ J.start) : ¬ I.Conflicts J :=
  (not_conflicts_iff I J).mpr (Or.inl h)

/-- `I.Subsumes J` means `J.toSet ⊆ I.toSet` (`I` contains `J`). -/
public def Subsumes (I J : HalfOpenInterval) : Prop :=
  J.toSet ⊆ I.toSet

/-- Endpoint characterization of containment. -/
public theorem subsumes_iff (I J : HalfOpenInterval) :
    I.Subsumes J ↔ I.start ≤ J.start ∧ J.finish ≤ I.finish := by
  constructor
  · intro h
    have hstart : I.start ≤ J.start := (h ⟨le_rfl, J.start_lt_finish⟩).1
    have hfinish : J.finish ≤ I.finish := by
      by_contra hlt
      push Not at hlt
      have hlt' : max J.start I.finish < J.finish := max_lt J.start_lt_finish hlt
      let m := (max J.start I.finish + J.finish) / 2
      have hmJ : m ∈ J.toSet := by
        refine ⟨?_, ?_⟩
        · have hle : J.start ≤ max J.start I.finish := le_max_left _ _
          change J.start ≤ (max J.start I.finish + J.finish) / 2
          linarith
        · change (max J.start I.finish + J.finish) / 2 < J.finish
          linarith
      have hmI : m ∈ I.toSet := h hmJ
      have hle : I.finish ≤ max J.start I.finish := le_max_right _ _
      have hm2 : (max J.start I.finish + J.finish) / 2 < I.finish := hmI.2
      linarith
    exact ⟨hstart, hfinish⟩
  · rintro ⟨hs, hf⟩ x ⟨hxs, hxf⟩
    exact ⟨le_trans hs hxs, lt_of_lt_of_le hxf hf⟩

/-- Containment is reflexive. -/
public theorem subsumes_refl (I : HalfOpenInterval) : I.Subsumes I :=
  @Set.Subset.rfl _ I.toSet

/-- Containment is transitive. -/
public theorem Subsumes.trans {I J K : HalfOpenInterval}
    (h1 : I.Subsumes J) (h2 : J.Subsumes K) : I.Subsumes K :=
  Set.Subset.trans h2 h1

/-- Containment is antisymmetric. -/
public theorem Subsumes.antisymm {I J : HalfOpenInterval}
    (h1 : I.Subsumes J) (h2 : J.Subsumes I) : I = J := by
  rw [subsumes_iff] at h1 h2
  ext <;> linarith

/-- Subsuming implies length inequality. -/
public theorem Subsumes.length_le {I J : HalfOpenInterval} (h : I.Subsumes J) :
    J.length ≤ I.length := by
  rw [subsumes_iff] at h
  unfold length
  linarith

/-- Subsuming implies conflict. -/
public theorem Subsumes.conflicts {I J : HalfOpenInterval} (h : I.Subsumes J) :
    I.Conflicts J := by
  refine ⟨J.start, h ⟨le_rfl, J.start_lt_finish⟩, ⟨le_rfl, J.start_lt_finish⟩⟩

/-- `I.ProperSubsumes J` means `J.toSet ⊂ I.toSet` (`J` is strictly contained in `I`). -/
public def ProperSubsumes (I J : HalfOpenInterval) : Prop :=
  J.toSet ⊂ I.toSet

/-- `ProperSubsumes` equals `Subsumes` with inequality. -/
public theorem properSubsumes_iff_subsumes_ne (I J : HalfOpenInterval) :
    I.ProperSubsumes J ↔ I.Subsumes J ∧ I ≠ J := by
  constructor
  · rintro ⟨hsub, hnsub⟩
    refine ⟨hsub, ?_⟩
    rintro rfl
    exact hnsub Set.Subset.rfl
  · rintro ⟨hsub, hne⟩
    refine ⟨hsub, ?_⟩
    intro hrev
    exact hne (Subsumes.antisymm hsub hrev)

/-- Endpoint and length characterization of proper containment. -/
public theorem properSubsumes_iff (I J : HalfOpenInterval) :
    I.ProperSubsumes J ↔ I.start ≤ J.start ∧ J.finish ≤ I.finish ∧ J.length < I.length := by
  rw [properSubsumes_iff_subsumes_ne, subsumes_iff]
  unfold length
  constructor
  · rintro ⟨⟨hs, hf⟩, hne⟩
    refine ⟨hs, hf, ?_⟩
    by_contra hge
    push Not at hge
    apply hne
    ext <;> linarith
  · rintro ⟨hs, hf, hlt⟩
    refine ⟨⟨hs, hf⟩, ?_⟩
    rintro rfl
    linarith

/-- Proper containment implies strictly smaller length. -/
public theorem ProperSubsumes.length_lt {I J : HalfOpenInterval} (h : I.ProperSubsumes J) :
    J.length < I.length :=
  ((properSubsumes_iff I J).mp h).2.2

/-- Proper containment implies containment. -/
public theorem ProperSubsumes.subsumes {I J : HalfOpenInterval} (h : I.ProperSubsumes J) :
    I.Subsumes J :=
  ((properSubsumes_iff_subsumes_ne I J).mp h).1

/-- Proper containment implies conflict. -/
public theorem ProperSubsumes.conflicts {I J : HalfOpenInterval} (h : I.ProperSubsumes J) :
    I.Conflicts J :=
  h.subsumes.conflicts

/-- Proper containment is transitive. -/
public theorem ProperSubsumes.trans {I J K : HalfOpenInterval}
    (h1 : I.ProperSubsumes J) (h2 : J.ProperSubsumes K) : I.ProperSubsumes K := by
  rw [properSubsumes_iff] at h1 h2 ⊢
  exact ⟨le_trans h1.1 h2.1, le_trans h2.2.1 h1.2.1, lt_trans h2.2.2 h1.2.2⟩

/-- Properly subsuming intervals are distinct. -/
public theorem ProperSubsumes.ne {I J : HalfOpenInterval} (h : I.ProperSubsumes J) : I ≠ J :=
  ((properSubsumes_iff_subsumes_ne I J).mp h).2

/-- `I.PartialConflict J` means `I` and `J` conflict with neither containing the other
(Section 2, Figure `fig:conflicts`(a)). -/
public def PartialConflict (I J : HalfOpenInterval) : Prop :=
  I.Conflicts J ∧ ¬ I.Subsumes J ∧ ¬ J.Subsumes I

/-- Partial conflict implies conflict. -/
public theorem PartialConflict.conflicts {I J : HalfOpenInterval} (h : I.PartialConflict J) :
    I.Conflicts J := h.1

/-- Partially conflicting intervals are distinct. -/
public theorem PartialConflict.ne {I J : HalfOpenInterval} (h : I.PartialConflict J) : I ≠ J := by
  rintro rfl
  exact h.2.1 (subsumes_refl I)

/-- `LeftConflict Iold Inew` means `Inew` partially conflicts with `Iold` on the left of `Iold`
(Section 5, `main.tex:628`). -/
public def LeftConflict (Iold Inew : HalfOpenInterval) : Prop :=
  Inew.start < Iold.start ∧ Iold.start < Inew.finish ∧ Inew.finish < Iold.finish

/-- Characterization of `LeftConflict`. -/
public theorem leftConflict_iff (Iold Inew : HalfOpenInterval) :
    LeftConflict Iold Inew ↔
      Inew.start < Iold.start ∧ Iold.start < Inew.finish ∧ Inew.finish < Iold.finish :=
  Iff.rfl

/-- `RightConflict Iold Inew` means `Inew` partially conflicts with `Iold` on the right of `Iold`
(Section 5, `main.tex:628`). -/
public def RightConflict (Iold Inew : HalfOpenInterval) : Prop :=
  Iold.start < Inew.start ∧ Inew.start < Iold.finish ∧ Iold.finish < Inew.finish

/-- Characterization of `RightConflict`. -/
public theorem rightConflict_iff (Iold Inew : HalfOpenInterval) :
    RightConflict Iold Inew ↔
      Iold.start < Inew.start ∧ Inew.start < Iold.finish ∧ Iold.finish < Inew.finish :=
  Iff.rfl

/-- `LeftConflict` and `RightConflict` are duals. -/
public theorem leftConflict_iff_rightConflict (I J : HalfOpenInterval) :
    LeftConflict I J ↔ RightConflict J I :=
  Iff.rfl

/-- Partial conflict decomposes into left conflict or right conflict. -/
public theorem partialConflict_iff (I J : HalfOpenInterval) :
    I.PartialConflict J ↔ LeftConflict I J ∨ RightConflict I J := by
  unfold PartialConflict LeftConflict RightConflict
  rw [conflicts_iff, subsumes_iff, subsumes_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, hn1, hn2⟩
    push Not at hn1 hn2
    by_cases hs : J.start < I.start
    · left
      exact ⟨hs, h1, hn2 (le_of_lt hs)⟩
    · push Not at hs
      have hne : I.start < J.start := by
        by_contra hle
        push Not at hle
        have heq : I.start = J.start := le_antisymm hs hle
        have hlt1 : I.finish < J.finish := hn1 hs
        have hlt2 : J.finish < I.finish := hn2 (le_of_eq heq.symm)
        linarith
      right
      exact ⟨hne, h2, hn1 (le_of_lt hne)⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨⟨h2, lt_trans h1 I.start_lt_finish⟩, ?_, ?_⟩
      · intro h; linarith
      · intro h; linarith
    · refine ⟨⟨lt_trans h1 J.start_lt_finish, h2⟩, ?_, ?_⟩
      · intro h; linarith
      · intro h; linarith

/-- Partial conflict is symmetric. -/
public theorem PartialConflict.symm {I J : HalfOpenInterval} (h : I.PartialConflict J) :
    J.PartialConflict I :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Every pair of conflicting intervals has one subsuming the other or partially conflicts. -/
public theorem conflicts_trichotomy {I J : HalfOpenInterval} (h : I.Conflicts J) :
    I.Subsumes J ∨ J.Subsumes I ∨ I.PartialConflict J := by
  by_cases h1 : I.Subsumes J
  · exact Or.inl h1
  · by_cases h2 : J.Subsumes I
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h, h1, h2⟩)

/-- Equal-length intervals conflict iff they are equal or have a left/right partial conflict. -/
public theorem same_length_conflicts_iff {I J : HalfOpenInterval}
    (hlen : I.length = J.length) :
    I.Conflicts J ↔ I = J ∨ LeftConflict I J ∨ RightConflict I J := by
  unfold length at hlen
  constructor
  · intro hc
    rcases conflicts_trichotomy hc with hsub | hsub | hpart
    · left
      rw [subsumes_iff] at hsub
      ext <;> linarith
    · left
      rw [subsumes_iff] at hsub
      ext <;> linarith
    · right
      exact (partialConflict_iff I J).mp hpart
  · rintro (rfl | h | h)
    · exact conflicts_self I
    · exact ((partialConflict_iff I J).mpr (Or.inl h)).1
    · exact ((partialConflict_iff I J).mpr (Or.inr h)).1

/-- Overlap length `min I.finish J.finish - max I.start J.start` of two intervals. -/
public def overlap (I J : HalfOpenInterval) : ℝ :=
  min I.finish J.finish - max I.start J.start

/-- Overlap formula for a left conflict. -/
public theorem overlap_of_leftConflict {Iold Inew : HalfOpenInterval}
    (h : LeftConflict Iold Inew) :
    overlap Iold Inew = Inew.finish - Iold.start := by
  unfold overlap
  rw [min_eq_right (le_of_lt h.2.2), max_eq_left (le_of_lt h.1)]

/-- Overlap formula for a right conflict. -/
public theorem overlap_of_rightConflict {Iold Inew : HalfOpenInterval}
    (h : RightConflict Iold Inew) :
    overlap Iold Inew = Iold.finish - Inew.start := by
  unfold overlap
  rw [min_eq_left (le_of_lt h.2.2), max_eq_right (le_of_lt h.1)]

/-- Overlap is symmetric. -/
public theorem overlap_comm (I J : HalfOpenInterval) : overlap I J = overlap J I := by
  unfold overlap
  rw [min_comm, max_comm]

/-- Left conflict has overlap strictly between `0` and `min Iold.length Inew.length`. -/
public theorem leftConflict_overlap_bounds {Iold Inew : HalfOpenInterval}
    (h : LeftConflict Iold Inew) :
    0 < Inew.finish - Iold.start ∧ Inew.finish - Iold.start < Iold.length ∧
      Inew.finish - Iold.start < Inew.length := by
  unfold length
  exact ⟨by linarith [h.2.1], by linarith [h.2.2], by linarith [h.1]⟩

/-- Right conflict has overlap strictly between `0` and `min Iold.length Inew.length`. -/
public theorem rightConflict_overlap_bounds {Iold Inew : HalfOpenInterval}
    (h : RightConflict Iold Inew) :
    0 < Iold.finish - Inew.start ∧ Iold.finish - Inew.start < Iold.length ∧
      Iold.finish - Inew.start < Inew.length := by
  unfold length
  exact ⟨by linarith [h.2.1], by linarith [h.1], by linarith [h.2.2]⟩

end HalfOpenInterval

/-! ### Feasibility, offline optimum, distinct lengths, and nesting depth -/

/-- A finite set of intervals is feasible iff its distinct elements are pairwise non-conflicting. -/
public def IsFeasible (S : Finset HalfOpenInterval) : Prop :=
  (S : Set HalfOpenInterval).Pairwise (fun I J ↦ ¬ I.Conflicts J)

/-- Characterization of `IsFeasible`. -/
public theorem isFeasible_iff (S : Finset HalfOpenInterval) :
    IsFeasible S ↔ ∀ I ∈ S, ∀ J ∈ S, I ≠ J → ¬ I.Conflicts J :=
  Iff.rfl

/-- Distinct elements of a feasible set do not conflict. -/
public theorem IsFeasible.not_conflicts {S : Finset HalfOpenInterval} (hS : IsFeasible S)
    {I J : HalfOpenInterval} (hI : I ∈ S) (hJ : J ∈ S) (hne : I ≠ J) : ¬ I.Conflicts J :=
  hS hI hJ hne

/-- Empty set is feasible. -/
public theorem isFeasible_empty : IsFeasible ∅ := by
  simp [IsFeasible]

/-- Singleton set is feasible. -/
public theorem isFeasible_singleton (I : HalfOpenInterval) : IsFeasible {I} := by
  rw [IsFeasible, Finset.coe_singleton I]
  exact Set.pairwise_singleton I (fun a b ↦ ¬ a.Conflicts b)

/-- Subsets of feasible sets are feasible. -/
public theorem IsFeasible.subset {S T : Finset HalfOpenInterval}
    (hT : IsFeasible T) (hST : S ⊆ T) : IsFeasible S :=
  hT.mono (Finset.coe_subset.mpr hST)

/-- Taking interval `I` into `S` discards all intervals in `S` conflicting with `I` and inserts `I`.
-/
public noncomputable def takeInterval (S : Finset HalfOpenInterval) (I : HalfOpenInterval) :
    Finset HalfOpenInterval := by
  classical
  exact insert I (S.filter (fun J ↦ ¬ J.Conflicts I))

/-- Membership characterization for `takeInterval`. -/
public theorem mem_takeInterval_iff (S : Finset HalfOpenInterval) (I J : HalfOpenInterval) :
    J ∈ takeInterval S I ↔ J = I ∨ (J ∈ S ∧ ¬ J.Conflicts I) := by
  classical
  simp [takeInterval]

/-- `takeInterval` preserves feasibility. -/
public theorem IsFeasible.takeInterval {S : Finset HalfOpenInterval} (hS : IsFeasible S)
    (I : HalfOpenInterval) : IsFeasible (takeInterval S I) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, mem_takeInterval_iff] at hx hy
  rcases hx with rfl | ⟨hxS, hxnc⟩
  · rcases hy with rfl | ⟨_, hync⟩
    · exact absurd rfl hxy
    · exact fun hc ↦ hync hc.symm
  · rcases hy with rfl | ⟨hyS, _⟩
    · exact hxnc
    · exact hS hxS hyS hxy

/-- Taking an identical copy of the sole interval in `{I}` leaves `{I}` unchanged. -/
public theorem takeInterval_singleton_self (I : HalfOpenInterval) :
    takeInterval {I} I = {I} := by
  ext J
  rw [mem_takeInterval_iff, Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨rfl, hnc⟩)
    · rfl
    · exact absurd (HalfOpenInterval.conflicts_self J) hnc
  · rintro rfl
    exact Or.inl rfl

/-- Taking an interval `I` that conflicts with every element of `S` yields `{I}`. -/
public theorem takeInterval_eq_singleton_of_all_conflict {S : Finset HalfOpenInterval}
    {I : HalfOpenInterval} (h : ∀ J ∈ S, J.Conflicts I) :
    takeInterval S I = {I} := by
  ext J
  rw [mem_takeInterval_iff, Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨hJS, hnc⟩)
    · rfl
    · exact absurd (h J hJS) hnc
  · rintro rfl
    exact Or.inl rfl

/-- Taking an interval `I` that conflicts with no element of `S` simply inserts `I`. -/
public theorem mem_takeInterval_of_no_conflict {S : Finset HalfOpenInterval}
    {I J : HalfOpenInterval} (h : ∀ K ∈ S, ¬ K.Conflicts I) :
    J ∈ takeInterval S I ↔ J = I ∨ J ∈ S := by
  rw [mem_takeInterval_iff]
  exact ⟨fun h1 ↦ h1.imp id And.left, fun h1 ↦ h1.imp id (fun hJS ↦ ⟨hJS, h J hJS⟩)⟩

/-- In a feasible set, at most one interval contains any given point `x : ℝ`. -/
public theorem IsFeasible.eq_of_mem_toSet {S : Finset HalfOpenInterval} (hS : IsFeasible S)
    {I J : HalfOpenInterval} (hI : I ∈ S) (hJ : J ∈ S) {x : ℝ}
    (hxI : x ∈ I.toSet) (hxJ : x ∈ J.toSet) : I = J := by
  by_contra hne
  exact hS hI hJ hne ⟨x, hxI, hxJ⟩

/-- In a feasible set `S`, at most two intervals partially conflict with a given interval `I`. -/
public theorem IsFeasible.card_partialConflict_le_two {S : Finset HalfOpenInterval}
    (hS : IsFeasible S) (I : HalfOpenInterval) :
    ∀ A B C : HalfOpenInterval, A ∈ S → B ∈ S → C ∈ S →
      A.PartialConflict I → B.PartialConflict I → C.PartialConflict I →
      A = B ∨ A = C ∨ B = C := by
  intro A B C hA hB hC hpA hpB hpC
  have hmem : ∀ X ∈ S, X.PartialConflict I → I.start ∈ X.toSet ∨ I.finish ∈ X.toSet := by
    intro X _ hp
    rcases (HalfOpenInterval.partialConflict_iff X I).mp hp with hL | hR
    · right
      exact ⟨le_of_lt hL.2.1, hL.2.2⟩
    · left
      exact ⟨le_of_lt hR.1, hR.2.1⟩
  rcases hmem A hA hpA with hAs | hAf <;>
    rcases hmem B hB hpB with hBs | hBf <;>
    rcases hmem C hC hpC with hCs | hCf
  · exact Or.inl (hS.eq_of_mem_toSet hA hB hAs hBs)
  · exact Or.inl (hS.eq_of_mem_toSet hA hB hAs hBs)
  · exact Or.inr (Or.inl (hS.eq_of_mem_toSet hA hC hAs hCs))
  · exact Or.inr (Or.inr (hS.eq_of_mem_toSet hB hC hBf hCf))
  · exact Or.inr (Or.inr (hS.eq_of_mem_toSet hB hC hBs hCs))
  · exact Or.inr (Or.inl (hS.eq_of_mem_toSet hA hC hAf hCf))
  · exact Or.inl (hS.eq_of_mem_toSet hA hB hAf hBf)
  · exact Or.inl (hS.eq_of_mem_toSet hA hB hAf hBf)

/-- A feasible solution for an arrival sequence `inst` is a feasible subset of `inst`. -/
public def IsFeasibleFor (inst : List HalfOpenInterval) (S : Finset HalfOpenInterval) : Prop :=
  (∀ I ∈ S, I ∈ inst) ∧ IsFeasible S

/-- Characterization of `IsFeasibleFor`. -/
public theorem isFeasibleFor_iff (inst : List HalfOpenInterval) (S : Finset HalfOpenInterval) :
    IsFeasibleFor inst S ↔ (∀ I ∈ S, I ∈ inst) ∧ IsFeasible S :=
  Iff.rfl

/-- Construct `IsFeasibleFor` from membership and feasibility. -/
public theorem IsFeasibleFor.mk {inst : List HalfOpenInterval} {S : Finset HalfOpenInterval}
    (hmem : ∀ I ∈ S, I ∈ inst) (hfe : IsFeasible S) : IsFeasibleFor inst S :=
  ⟨hmem, hfe⟩

/-- Every element of a feasible solution for `inst` belongs to `inst`. -/
public theorem IsFeasibleFor.mem {inst : List HalfOpenInterval} {S : Finset HalfOpenInterval}
    (h : IsFeasibleFor inst S) {I : HalfOpenInterval} (hI : I ∈ S) : I ∈ inst :=
  h.1 I hI

/-- Every feasible solution for `inst` is feasible. -/
public theorem IsFeasibleFor.feasible {inst : List HalfOpenInterval} {S : Finset HalfOpenInterval}
    (h : IsFeasibleFor inst S) : IsFeasible S :=
  h.2

/-- Empty set is feasible for any instance. -/
public theorem isFeasibleFor_empty (inst : List HalfOpenInterval) : IsFeasibleFor inst ∅ :=
  ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), isFeasible_empty⟩

/-- Optimal offline solution cardinality `OPT(inst)` (Section 2, `main.tex:113`). -/
public noncomputable def optSize (inst : List HalfOpenInterval) : ℕ := by
  classical
  exact (inst.toFinset.powerset.filter IsFeasible).sup Finset.card

/-- Every feasible solution for `inst` has cardinality at most `optSize inst`. -/
public theorem card_le_optSize_of_isFeasibleFor {inst : List HalfOpenInterval}
    {S : Finset HalfOpenInterval} (hS : IsFeasibleFor inst S) : S.card ≤ optSize inst := by
  classical
  unfold optSize
  apply Finset.le_sup (f := Finset.card)
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun I hI ↦ List.mem_toFinset.mpr (hS.1 I hI), hS.2⟩

/-- There exists an optimal feasible solution attaining `optSize inst`. -/
public theorem exists_opt_isFeasibleFor (inst : List HalfOpenInterval) :
    ∃ S, IsFeasibleFor inst S ∧ S.card = optSize inst := by
  classical
  set F := inst.toFinset.powerset.filter IsFeasible
  have hne : F.Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset _, isFeasible_empty⟩
  obtain ⟨S, hSF, hmax⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hSF
  refine ⟨S, ⟨fun I hI ↦ List.mem_toFinset.mp (hSF.1 hI), hSF.2⟩, ?_⟩
  unfold optSize
  exact hmax.symm

/-- Among all optimal feasible solutions for `inst`, there exists one minimizing total length. -/
public theorem exists_min_length_opt (inst : List HalfOpenInterval) :
    ∃ S, IsFeasibleFor inst S ∧ S.card = optSize inst ∧
      ∀ T, IsFeasibleFor inst T → T.card = optSize inst →
        ∑ I ∈ S, I.length ≤ ∑ I ∈ T, I.length := by
  classical
  set O := (inst.toFinset.powerset.filter IsFeasible).filter (fun S ↦ S.card = optSize inst)
  have hne : O.Nonempty := by
    obtain ⟨S, hS, hcard⟩ := exists_opt_isFeasibleFor inst
    refine ⟨S, ?_⟩
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨⟨fun I hI ↦ List.mem_toFinset.mpr (hS.1 I hI), hS.2⟩, hcard⟩
  obtain ⟨S, hSO, hmin⟩ := Finset.exists_min_image O (fun S ↦ ∑ I ∈ S, I.length) hne
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at hSO
  refine ⟨S, ⟨fun I hI ↦ List.mem_toFinset.mp (hSO.1.1 hI), hSO.1.2⟩, hSO.2, ?_⟩
  intro T hT hTcard
  apply hmin T
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨⟨fun I hI ↦ List.mem_toFinset.mpr (hT.1 I hI), hT.2⟩, hTcard⟩

/-- The optimal size of the empty instance is `0`. -/
public theorem optSize_nil : optSize [] = 0 := by
  obtain ⟨S, hS, hcard⟩ := exists_opt_isFeasibleFor []
  have hE : S = ∅ := by
    ext I
    simp only [Finset.notMem_empty, iff_false]
    intro hI
    exact absurd (hS.1 I hI) (List.not_mem_nil)
  rw [← hcard, hE, Finset.card_empty]

/-- Permuting the arrival order preserves `optSize`. -/
public theorem optSize_perm {l₁ l₂ : List HalfOpenInterval} (h : l₁.Perm l₂) :
    optSize l₁ = optSize l₂ := by
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := exists_opt_isFeasibleFor l₁
    rw [← hcard]
    exact card_le_optSize_of_isFeasibleFor ⟨fun I hI ↦ h.subset (hS.1 I hI), hS.2⟩
  · obtain ⟨S, hS, hcard⟩ := exists_opt_isFeasibleFor l₂
    rw [← hcard]
    exact card_le_optSize_of_isFeasibleFor ⟨fun I hI ↦ h.symm.subset (hS.1 I hI), hS.2⟩

/-- The finite set of distinct interval lengths appearing in `inst`. -/
public noncomputable def distinctLengths (inst : List HalfOpenInterval) : Finset ℝ := by
  classical
  exact (inst.map HalfOpenInterval.length).toFinset

/-- The number `k` of distinct interval lengths appearing in `inst`. -/
public noncomputable def numDistinctLengths (inst : List HalfOpenInterval) : ℕ :=
  (distinctLengths inst).card

/-- Formula for `numDistinctLengths`. -/
public theorem numDistinctLengths_eq (inst : List HalfOpenInterval) :
    numDistinctLengths inst = (distinctLengths inst).card := by
  rw [numDistinctLengths]

/-- Membership in `distinctLengths`. -/
public theorem mem_distinctLengths_iff (inst : List HalfOpenInterval) (L : ℝ) :
    L ∈ distinctLengths inst ↔ ∃ I ∈ inst, I.length = L := by
  classical
  simp [distinctLengths]

/-- Permuting the arrival order preserves `distinctLengths`. -/
public theorem distinctLengths_perm {l₁ l₂ : List HalfOpenInterval} (h : l₁.Perm l₂) :
    distinctLengths l₁ = distinctLengths l₂ := by
  ext L
  simp only [mem_distinctLengths_iff]
  exact ⟨fun ⟨I, hI, hL⟩ ↦ ⟨I, h.subset hI, hL⟩, fun ⟨I, hI, hL⟩ ↦ ⟨I, h.symm.subset hI, hL⟩⟩

/-- Permuting the arrival order preserves `numDistinctLengths`. -/
public theorem numDistinctLengths_perm {l₁ l₂ : List HalfOpenInterval} (h : l₁.Perm l₂) :
    numDistinctLengths l₁ = numDistinctLengths l₂ := by
  unfold numDistinctLengths
  rw [distinctLengths_perm h]

/-- A strictly nested chain of intervals in `inst`: `c[0] ⊃ c[1] ⊃ ... ⊃ c[m-1]`. -/
public def IsStrictlyNestedChain (inst : List HalfOpenInterval)
    (c : List HalfOpenInterval) : Prop :=
  (∀ I ∈ c, I ∈ inst) ∧
    ∀ (i : ℕ) (hi : i + 1 < c.length), c[i].ProperSubsumes c[i + 1]

/-- Characterization of `IsStrictlyNestedChain`. -/
public theorem isStrictlyNestedChain_iff (inst c : List HalfOpenInterval) :
    IsStrictlyNestedChain inst c ↔
      (∀ I ∈ c, I ∈ inst) ∧
        ∀ (i : ℕ) (hi : i + 1 < c.length), c[i].ProperSubsumes c[i + 1] :=
  Iff.rfl

/-- Lengths strictly decrease along a strictly nested chain. -/
public theorem IsStrictlyNestedChain.length_strictAnti {inst c : List HalfOpenInterval}
    (hc : IsStrictlyNestedChain inst c) :
    ∀ {i j : ℕ} (hij : i < j) (hj : j < c.length), c[j].length < c[i].length := by
  intro i j hij
  induction j with
  | zero => omega
  | succ m ih =>
    intro hm
    have hstep : c[m + 1].length < c[m].length := (hc.2 m hm).length_lt
    by_cases him : i = m
    · subst him
      exact hstep
    · exact lt_trans hstep (ih (by omega) (by omega))

/-- The length of any strictly nested chain in `inst` is at most `numDistinctLengths inst`. -/
public theorem IsStrictlyNestedChain.length_le_numDistinctLengths
    {inst c : List HalfOpenInterval} (hc : IsStrictlyNestedChain inst c) :
    c.length ≤ numDistinctLengths inst := by
  have hinj : Function.Injective (fun i : Fin c.length ↦ c[i.1].length) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact absurd hij (ne_of_gt (hc.length_strictAnti hlt j.2))
    · exact absurd hij (ne_of_lt (hc.length_strictAnti hgt i.2))
  have hmap : ∀ i : Fin c.length, c[i.1].length ∈ distinctLengths inst := by
    intro i
    exact (mem_distinctLengths_iff inst _).mpr ⟨c[i.1], hc.1 _ (List.getElem_mem i.2), rfl⟩
  classical
  have hcard : (Finset.univ.image (fun i : Fin c.length ↦ c[i.1].length)).card ≤
      (distinctLengths inst).card :=
    Finset.card_le_card (Finset.image_subset_iff.mpr (fun i _ ↦ hmap i))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hcard
  exact hcard

/-- The nesting depth `d` of `inst`: the maximum number of strict containment steps
`I₀ ⊃ I₁ ⊃ ... ⊃ I_d` in `inst` (Section 1, `main.tex:105`, Figure `fig:conflicts`(b)). -/
public noncomputable def nestingDepth (inst : List HalfOpenInterval) : ℕ :=
  sSup { d : ℕ | ∃ c : List HalfOpenInterval, IsStrictlyNestedChain inst c ∧ c.length = d + 1 }

/-- The set of chain depths in `inst` is bounded above by `numDistinctLengths inst`. -/
public theorem bddAbove_nestingDepth_set (inst : List HalfOpenInterval) :
    BddAbove
      { d : ℕ | ∃ c : List HalfOpenInterval, IsStrictlyNestedChain inst c ∧ c.length = d + 1 } := by
  refine ⟨numDistinctLengths inst, ?_⟩
  rintro d ⟨c, hc, hlen⟩
  have hle := hc.length_le_numDistinctLengths
  omega

/-- Every nonempty strictly nested chain in `inst` has length at most `nestingDepth inst + 1`. -/
public theorem IsStrictlyNestedChain.length_le_nestingDepth_add_one
    {inst c : List HalfOpenInterval} (hc : IsStrictlyNestedChain inst c) :
    c.length ≤ nestingDepth inst + 1 := by
  cases hlen : c.length with
  | zero => omega
  | succ d =>
    have hmem : d ∈ { d : ℕ | ∃ c : List HalfOpenInterval,
        IsStrictlyNestedChain inst c ∧ c.length = d + 1 } := ⟨c, hc, hlen⟩
    have hle : d ≤ nestingDepth inst := le_csSup (bddAbove_nestingDepth_set inst) hmem
    omega

/-- For any nonempty instance, `nestingDepth inst + 1 ≤ numDistinctLengths inst`
(i.e. `d ≤ k - 1`, Section 1, `main.tex:105`). -/
public theorem nestingDepth_add_one_le_numDistinctLengths {inst : List HalfOpenInterval}
    (hne : inst ≠ []) : nestingDepth inst + 1 ≤ numDistinctLengths inst := by
  obtain ⟨I, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h1 : 0 ∈ { d : ℕ | ∃ c : List HalfOpenInterval,
      IsStrictlyNestedChain (I :: rest) c ∧ c.length = d + 1 } := by
    refine ⟨[I], ⟨?_, ?_⟩, rfl⟩
    · intro J hJ
      rw [List.mem_singleton] at hJ
      subst hJ
      exact List.mem_cons_self
    · intro i hi
      simp at hi
  have hle : nestingDepth (I :: rest) ≤ numDistinctLengths (I :: rest) - 1 := by
    apply csSup_le ⟨0, h1⟩
    rintro d ⟨c, hc, hlen⟩
    have hbound := hc.length_le_numDistinctLengths
    omega
  have hpos : 1 ≤ numDistinctLengths (I :: rest) := by
    have hmem : I.length ∈ distinctLengths (I :: rest) :=
      (mem_distinctLengths_iff _ _).mpr ⟨I, List.mem_cons_self, rfl⟩
    exact Finset.one_le_card.mpr ⟨I.length, hmem⟩
  omega

/-- An instance has no proper inclusions iff no interval strictly contains another
(Section 3.1, `main.tex:428`). -/
public def NoProperInclusions (inst : List HalfOpenInterval) : Prop :=
  ∀ I ∈ inst, ∀ J ∈ inst, ¬ I.ProperSubsumes J

/-- Every single-length instance has no proper inclusions. -/
public theorem noProperInclusions_of_single_length {inst : List HalfOpenInterval}
    (h : numDistinctLengths inst ≤ 1) : NoProperInclusions inst := by
  intro I hI J hJ hsub
  have hImem : I.length ∈ distinctLengths inst := (mem_distinctLengths_iff _ _).mpr ⟨I, hI, rfl⟩
  have hJmem : J.length ∈ distinctLengths inst := (mem_distinctLengths_iff _ _).mpr ⟨J, hJ, rfl⟩
  have heq : I.length = J.length := Finset.card_le_one.mp h I.length hImem J.length hJmem
  linarith [hsub.length_lt]

/-! ### Online algorithm models -/

/-- A general deterministic online interval selection algorithm with revoking
(Section 2, `main.tex:88`). Given previously seen intervals `hist`, current feasible set `S`,
and newly arriving interval `I`, it produces a feasible subset of `insert I S`. -/
@[ext]
public structure DetAlg where
  /-- Transition function returning the updated feasible set after arrival of `I`. -/
  step : List HalfOpenInterval → Finset HalfOpenInterval → HalfOpenInterval →
    Finset HalfOpenInterval
  /-- Every interval kept must either be the newly arrived `I` or already in `S`. -/
  step_subset : ∀ hist S I, IsFeasible S → ∀ J ∈ step hist S I, J = I ∨ J ∈ S
  /-- Feasibility is preserved at each step. -/
  step_feasible : ∀ hist S I, IsFeasible S → IsFeasible (step hist S I)

namespace DetAlg

/-- Execute `A` starting from history `hist` and current solution `S` on remaining arrivals `rest`.
-/
public def runFrom (A : DetAlg) : List HalfOpenInterval → Finset HalfOpenInterval →
    List HalfOpenInterval → Finset HalfOpenInterval
  | _, S, [] => S
  | hist, S, I :: rest => A.runFrom (hist ++ [I]) (A.step hist S I) rest

/-- Execute `A` from the empty state on arrival sequence `inst`. -/
public def run (A : DetAlg) (inst : List HalfOpenInterval) : Finset HalfOpenInterval :=
  A.runFrom [] ∅ inst

/-- Formula for `DetAlg.run`. -/
public theorem run_eq (A : DetAlg) (inst : List HalfOpenInterval) :
    A.run inst = A.runFrom [] ∅ inst := by
  rw [show A.run inst = A.runFrom [] ∅ inst by rw [run]]

/-- Running on the empty arrival sequence returns `∅`. -/
@[simp]
public theorem run_nil (A : DetAlg) : A.run [] = ∅ := by
  rw [show A.run [] = ∅ by unfold run runFrom; rfl]

/-- `runFrom` on empty remaining arrivals returns `S`. -/
@[simp]
public theorem runFrom_nil (A : DetAlg) (hist : List HalfOpenInterval)
    (S : Finset HalfOpenInterval) : A.runFrom hist S [] = S := by
  rw [show A.runFrom hist S [] = S by unfold runFrom; rfl]

/-- `runFrom` step equation on a cons arrival. -/
@[simp]
public theorem runFrom_cons (A : DetAlg) (hist : List HalfOpenInterval)
    (S : Finset HalfOpenInterval) (I : HalfOpenInterval) (rest : List HalfOpenInterval) :
    A.runFrom hist S (I :: rest) = A.runFrom (hist ++ [I]) (A.step hist S I) rest := by
  rw [show A.runFrom hist S (I :: rest) =
    A.runFrom (hist ++ [I]) (A.step hist S I) rest by rw [runFrom]]

/-- `runFrom` distributes over list concatenation. -/
public theorem runFrom_append (A : DetAlg) (hist : List HalfOpenInterval)
    (S : Finset HalfOpenInterval) (l₁ l₂ : List HalfOpenInterval) :
    A.runFrom hist S (l₁ ++ l₂) = A.runFrom (hist ++ l₁) (A.runFrom hist S l₁) l₂ := by
  induction l₁ generalizing hist S with
  | nil => simp [A.runFrom_nil]
  | cons I rest ih =>
    simp only [List.cons_append, A.runFrom_cons, ih, List.append_assoc, List.nil_append]

/-- `run` distributes over list concatenation. -/
public theorem run_append (A : DetAlg) (l₁ l₂ : List HalfOpenInterval) :
    A.run (l₁ ++ l₂) = A.runFrom l₁ (A.run l₁) l₂ := by
  simpa [run] using A.runFrom_append [] ∅ l₁ l₂

/-- `runFrom` preserves feasibility and only retains elements from `S` or `rest`. -/
public theorem runFrom_isFeasible_and_subset (A : DetAlg) (hist : List HalfOpenInterval)
    (S : Finset HalfOpenInterval) (rest : List HalfOpenInterval) (hS : IsFeasible S) :
    IsFeasible (A.runFrom hist S rest) ∧
      ∀ J ∈ A.runFrom hist S rest, J ∈ S ∨ J ∈ rest := by
  induction rest generalizing hist S with
  | nil => exact ⟨hS, fun J hJ ↦ Or.inl hJ⟩
  | cons I tl ih =>
    have hstep := A.step_feasible hist S I hS
    obtain ⟨hf, hsub⟩ := ih (hist ++ [I]) (A.step hist S I) hstep
    refine ⟨hf, ?_⟩
    intro J hJ
    rcases hsub J hJ with hJS' | hJtl
    · rcases A.step_subset hist S I hS J hJS' with rfl | hJS
      · exact Or.inr List.mem_cons_self
      · exact Or.inl hJS
    · exact Or.inr (List.mem_cons_of_mem I hJtl)

/-- The output of `A.run inst` is always feasible for `inst`. -/
public theorem run_isFeasibleFor (A : DetAlg) (inst : List HalfOpenInterval) :
    IsFeasibleFor inst (A.run inst) := by
  obtain ⟨hf, hsub⟩ := A.runFrom_isFeasible_and_subset [] ∅ inst isFeasible_empty
  refine ⟨fun J hJ ↦ ?_, hf⟩
  rcases hsub J hJ with hE | hmem
  · exact absurd hE (Finset.notMem_empty _)
  · exact hmem

/-- `A` is `c`-competitive on instances with at most `k` distinct lengths. -/
public def IsCompetitive (A : DetAlg) (c : ℝ) (k : ℕ) : Prop :=
  ∀ inst : List HalfOpenInterval, numDistinctLengths inst ≤ k →
    (optSize inst : ℝ) ≤ c * ((A.run inst).card : ℝ)

/-- Characterization of `DetAlg.IsCompetitive`. -/
public theorem isCompetitive_iff (A : DetAlg) (c : ℝ) (k : ℕ) :
    A.IsCompetitive c k ↔
      ∀ inst : List HalfOpenInterval, numDistinctLengths inst ≤ k →
        (optSize inst : ℝ) ≤ c * ((A.run inst).card : ℝ) :=
  @Iff.rfl (A.IsCompetitive c k)

end DetAlg

/-- An irrevocable deterministic online algorithm never removes previously accepted intervals
(Section 3.1, Lemma `lem:need-rev`, `main.tex:215`). -/
@[ext]
public structure IrrevocableDetAlg extends DetAlg where
  /-- Previously accepted intervals are never revoked. -/
  irrevocable : ∀ hist S I, IsFeasible S → S ⊆ step hist S I

namespace IrrevocableDetAlg

/-- `runFrom` is monotone with respect to `⊆` for irrevocable algorithms. -/
public theorem subset_runFrom (A : IrrevocableDetAlg) (hist : List HalfOpenInterval)
    (S : Finset HalfOpenInterval) (rest : List HalfOpenInterval) (hS : IsFeasible S) :
    S ⊆ A.runFrom hist S rest := by
  induction rest generalizing hist S with
  | nil => exact Finset.Subset.rfl
  | cons I tl ih =>
    have h1 : S ⊆ A.step hist S I := A.irrevocable hist S I hS
    have h2 : A.step hist S I ⊆ A.runFrom (hist ++ [I]) (A.step hist S I) tl :=
      ih (hist ++ [I]) (A.step hist S I) (A.step_feasible hist S I hS)
    exact Finset.Subset.trans h1 h2

end IrrevocableDetAlg

/-- A deterministic memoryless online algorithm decides whether to accept a newly arrived
interval `I` solely from `I` and the current solution `S` (Section 3.1 and Section 5). -/
@[ext]
public structure DetMemAlg where
  /-- Acceptance decision `accept I S` on arrival of `I` with current solution `S`. -/
  accept : HalfOpenInterval → Finset HalfOpenInterval → Bool

namespace DetMemAlg

/-- One step of a deterministic memoryless algorithm. -/
public noncomputable def step (A : DetMemAlg) (S : Finset HalfOpenInterval)
    (I : HalfOpenInterval) : Finset HalfOpenInterval :=
  if A.accept I S then takeInterval S I else S

/-- Formula for `DetMemAlg.step` when accepted. -/
public theorem step_of_accept_true (A : DetMemAlg) {S : Finset HalfOpenInterval}
    {I : HalfOpenInterval} (h : A.accept I S = true) :
    A.step S I = takeInterval S I := by
  unfold step
  simp [h]

/-- Formula for `DetMemAlg.step` when rejected. -/
public theorem step_of_accept_false (A : DetMemAlg) {S : Finset HalfOpenInterval}
    {I : HalfOpenInterval} (h : A.accept I S = false) :
    A.step S I = S := by
  unfold step
  simp [h]

/-- `DetMemAlg.step` preserves feasibility. -/
public theorem step_feasible (A : DetMemAlg) {S : Finset HalfOpenInterval} (hS : IsFeasible S)
    (I : HalfOpenInterval) : IsFeasible (A.step S I) := by
  unfold step
  split_ifs
  · exact hS.takeInterval I
  · exact hS

/-- `DetMemAlg.step` only retains `I` or elements of `S`. -/
public theorem step_subset (A : DetMemAlg) (S : Finset HalfOpenInterval)
    (I : HalfOpenInterval) : ∀ J ∈ A.step S I, J = I ∨ J ∈ S := by
  intro J hJ
  unfold step at hJ
  split_ifs at hJ
  · exact ((mem_takeInterval_iff S I J).mp hJ).imp id And.left
  · exact Or.inr hJ

/-- Embed a deterministic memoryless algorithm into `DetAlg`. -/
public noncomputable def toDetAlg (A : DetMemAlg) : DetAlg where
  step := fun _ S I ↦ A.step S I
  step_subset := fun _ S I _ ↦ A.step_subset S I
  step_feasible := fun _ _ I hS ↦ A.step_feasible hS I

/-- Execute `A` from state `S` on arrival sequence `inst`. -/
public noncomputable def runFrom (A : DetMemAlg) :
    Finset HalfOpenInterval → List HalfOpenInterval → Finset HalfOpenInterval
  | S, [] => S
  | S, I :: rest => A.runFrom (A.step S I) rest

/-- Execute `A` from `∅` on arrival sequence `inst`. -/
public noncomputable def run (A : DetMemAlg) (inst : List HalfOpenInterval) :
    Finset HalfOpenInterval :=
  A.runFrom ∅ inst

/-- Formula for `DetMemAlg.run`. -/
public theorem run_eq (A : DetMemAlg) (inst : List HalfOpenInterval) :
    A.run inst = A.runFrom ∅ inst := by
  rw [run]

/-- `runFrom` on empty list. -/
@[simp]
public theorem runFrom_nil (A : DetMemAlg) (S : Finset HalfOpenInterval) :
    A.runFrom S [] = S := by
  rw [runFrom]

/-- `runFrom` on cons. -/
@[simp]
public theorem runFrom_cons (A : DetMemAlg) (S : Finset HalfOpenInterval)
    (I : HalfOpenInterval) (rest : List HalfOpenInterval) :
    A.runFrom S (I :: rest) = A.runFrom (A.step S I) rest := by
  rw [show A.runFrom S (I :: rest) = A.runFrom (A.step S I) rest by rw [runFrom]]

/-- `runFrom` over append. -/
public theorem runFrom_append (A : DetMemAlg) (S : Finset HalfOpenInterval)
    (l₁ l₂ : List HalfOpenInterval) :
    A.runFrom S (l₁ ++ l₂) = A.runFrom (A.runFrom S l₁) l₂ := by
  induction l₁ generalizing S with
  | nil => rfl
  | cons I tl ih => exact ih (A.step S I)

/-- `DetMemAlg.run` on empty list returns `∅`. -/
@[simp]
public theorem run_nil (A : DetMemAlg) : A.run [] = ∅ := by
  rw [run_eq, runFrom_nil]

/-- `DetMemAlg.run` over append. -/
public theorem run_append (A : DetMemAlg) (l₁ l₂ : List HalfOpenInterval) :
    A.run (l₁ ++ l₂) = A.runFrom (A.run l₁) l₂ := by
  rw [run_eq, runFrom_append, ← run_eq]

/-- `DetMemAlg.runFrom` agrees with `toDetAlg.runFrom`. -/
public theorem toDetAlg_runFrom (A : DetMemAlg) (hist : List HalfOpenInterval)
    (S : Finset HalfOpenInterval) (rest : List HalfOpenInterval) :
    A.toDetAlg.runFrom hist S rest = A.runFrom S rest := by
  induction rest generalizing hist S with
  | nil => rfl
  | cons I tl ih => exact ih (hist ++ [I]) (A.step S I)

/-- `DetMemAlg.run` agrees with `toDetAlg.run`. -/
public theorem toDetAlg_run (A : DetMemAlg) (inst : List HalfOpenInterval) :
    A.toDetAlg.run inst = A.run inst :=
  A.toDetAlg_runFrom [] ∅ inst

/-- Output of `DetMemAlg.run` is always feasible for `inst`. -/
public theorem run_isFeasibleFor (A : DetMemAlg) (inst : List HalfOpenInterval) :
    IsFeasibleFor inst (A.run inst) := by
  rw [← A.toDetAlg_run]
  exact A.toDetAlg.run_isFeasibleFor inst

/-- An identical copy of `I` arriving in state `{I}` leaves `{I}` unchanged regardless of `accept`.
-/
public theorem step_singleton_self (A : DetMemAlg) (I : HalfOpenInterval) :
    A.step {I} I = {I} := by
  unfold step
  split_ifs
  · exact takeInterval_singleton_self I
  · rfl

end DetMemAlg

end Papers.arxiv_2303_06127

end
