module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ann-Kathrin Elm, Hendrik Heine,
   "Limit-closed Profiles", arXiv:2309.06954, https://arxiv.org/abs/2309.06954. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SeparationSystem.TreeSet

/-!
# Partial Corner Maps, Profiles, Orderliness, and Distinguishing

Under standard Lean axioms, this module formalizes the corner-map and profile framework from
Section 2 and the opening definitions of Section 4 of Ann-Kathrin Elm and Hendrik Heine,
*Limit-closed Profiles*,
`arXiv:2309.06954` (`v1`).

## Main declarations

* `Papers.arxiv_2309_06954.CornerMap`, `Papers.arxiv_2309_06954.CornerMap.MeetDefined`,
  `Papers.arxiv_2309_06954.CornerMap.meet`,
  `Papers.arxiv_2309_06954.CornerMap.ofExistsIsLUB`,
  `Papers.arxiv_2309_06954.CornerMap.ofComparable`: partial corner maps `∨` on a
  `Combinatorics.SeparationOrder`, dual meets `∧`, the supremum-existence corner map, and the
  comparable-pair corner map.
* `Papers.arxiv_2309_06954.CornerMap.IsProfile`,
  `Papers.arxiv_2309_06954.CornerMap.IsRegularProfile`,
  `Papers.arxiv_2309_06954.CornerMap.IsOrderly`,
  `Papers.arxiv_2309_06954.CornerMap.IsClosed`: profiles, regular profiles, orderliness, and
  chain-closed profiles for separation orders equipped with a corner map.
* `Papers.arxiv_2309_06954.Distinguishes`,
  `Papers.arxiv_2309_06954.CornerMap.exists_distinguishes_of_ne`,
  `Papers.arxiv_2309_06954.DistinguishesAll`: separation distinguishing for profiles of a
  separation order.

## Source correspondence

Corresponds to Section 4 and Section 2 distinguishing primitives of
`limitclosedprofiles.tex` (`arXiv:2309.06954v1`):
* Definition of corner map and dual meet (`limitclosedprofiles.tex`, L221--230):
  `Papers.arxiv_2309_06954.CornerMap`, `Papers.arxiv_2309_06954.CornerMap.MeetDefined`,
  `Papers.arxiv_2309_06954.CornerMap.meet`.
* Examples of intrinsic corner maps (`limitclosedprofiles.tex`, L234--237):
  `Papers.arxiv_2309_06954.CornerMap.ofExistsIsLUB`,
  `Papers.arxiv_2309_06954.CornerMap.ofComparable`.
* Profiles, orderliness, and closedness for corner maps (`limitclosedprofiles.tex`, L242--247):
  `Papers.arxiv_2309_06954.CornerMap.IsProfile`,
  `Papers.arxiv_2309_06954.CornerMap.IsRegularProfile`,
  `Papers.arxiv_2309_06954.CornerMap.IsOrderly`,
  `Papers.arxiv_2309_06954.CornerMap.IsClosed`.
* Distinguishing (`limitclosedprofiles.tex`, L135--139):
  `Papers.arxiv_2309_06954.Distinguishes`,
  `Papers.arxiv_2309_06954.CornerMap.exists_distinguishes_of_ne`,
  `Papers.arxiv_2309_06954.DistinguishesAll`.

## Formalization Notes

* Chain closedness (`CornerMap.IsClosed`, `limitclosedprofiles.tex` L246 and L272): chains are
  taken to be nonempty (`D.Nonempty`), matching the explicit index selection in L185 and L276;
  non-empty regular separation posets cannot possess a least element `⊥`, so the empty set cannot
  have a supremum in `Regularization S` when `Regularization S` is nonempty.
-/

public section

namespace Papers.arxiv_2309_06954

open Combinatorics Combinatorics.SeparationOrder

section HelperOrder

private lemma isLUB_pair_of_le {α : Type*} [Preorder α] {a b : α} (hab : a ≤ b) :
    IsLUB ({a, b} : Set α) b := by
  refine ⟨?_, fun u hu ↦ hu (.inr rfl)⟩
  rintro x (rfl | rfl)
  · exact hab
  · exact le_rfl

private lemma isLUB_pair_of_ge {α : Type*} [Preorder α] {a b : α} (hba : b ≤ a) :
    IsLUB ({a, b} : Set α) a :=
  Set.pair_comm b a ▸ isLUB_pair_of_le hba

end HelperOrder

/-! ### Corner Maps and Intrinsic Examples -/

/-- A *corner map* on an abstract separation order `S` consists of a symmetric domain predicate
`Defined` on `S × S` containing all comparable pairs `s ≤ t`, together with a binary operation
`join` (totalized outside `Defined` and guarded everywhere by `Defined s t`) such that `join s t`
is the supremum of `{s, t}` in `S` whenever `Defined s t` holds. -/
structure CornerMap (S : Type*) [SeparationOrder S] where
  /-- Predicate recording whether the corner `s ∨ t` is defined in `S`. -/
  Defined : S → S → Prop
  /-- Value of the corner `s ∨ t` when `Defined s t` holds. -/
  join : S → S → S
  /-- Every pair `s ≤ t` has a defined corner `s ∨ t`. -/
  defined_of_le : ∀ ⦃s t : S⦄, s ≤ t → Defined s t
  /-- Definedness of corners is symmetric. -/
  defined_symm : ∀ ⦃s t : S⦄, Defined s t → Defined t s
  /-- Whenever `Defined s t` holds, `join s t` is the least upper bound of `{s, t}` in `S`. -/
  isLUB_join : ∀ ⦃s t : S⦄, Defined s t → IsLUB ({s, t} : Set S) (join s t)

namespace CornerMap

section BasicAPI

variable {S : Type*} [SeparationOrder S]

@[ext]
theorem ext {C₁ C₂ : CornerMap S} (hD : ∀ s t, C₁.Defined s t ↔ C₂.Defined s t)
    (hj : ∀ s t, C₁.join s t = C₂.join s t) : C₁ = C₂ := by
  cases C₁; cases C₂
  simp only [mk.injEq]
  exact ⟨funext₂ fun s t ↦ propext (hD s t), funext₂ hj⟩

/-- Every separation has a defined corner with itself. -/
theorem defined_refl (C : CornerMap S) (s : S) : C.Defined s s :=
  C.defined_of_le le_rfl

/-- Every pair `t ≤ s` has a defined corner `s ∨ t`. -/
theorem defined_of_ge (C : CornerMap S) {s t : S} (h : t ≤ s) : C.Defined s t :=
  C.defined_symm (C.defined_of_le h)

theorem defined_comm {C : CornerMap S} {s t : S} : C.Defined s t ↔ C.Defined t s :=
  ⟨fun h ↦ C.defined_symm h, fun h ↦ C.defined_symm h⟩

/-- Left upper-bound law `s ≤ s ∨ t` when `C.Defined s t`. -/
theorem le_join_left {C : CornerMap S} {s t : S} (h : C.Defined s t) : s ≤ C.join s t :=
  (C.isLUB_join h).1 (.inl rfl)

/-- Right upper-bound law `t ≤ s ∨ t` when `C.Defined s t`. -/
theorem le_join_right {C : CornerMap S} {s t : S} (h : C.Defined s t) : t ≤ C.join s t :=
  (C.isLUB_join h).1 (.inr rfl)

/-- Least-upper-bound universal property of `C.join s t` when `C.Defined s t`. -/
theorem join_le {C : CornerMap S} {s t u : S} (h : C.Defined s t) (hs : s ≤ u) (ht : t ≤ u) :
    C.join s t ≤ u :=
  (C.isLUB_join h).2 (by rintro _ (rfl | rfl) <;> assumption)

theorem join_le_iff {C : CornerMap S} {s t u : S} (h : C.Defined s t) :
    C.join s t ≤ u ↔ s ≤ u ∧ t ≤ u :=
  ⟨fun hu ↦ ⟨(C.le_join_left h).trans hu, (C.le_join_right h).trans hu⟩,
   fun ⟨hs, ht⟩ ↦ C.join_le h hs ht⟩

/-- Commutativity of `C.join` on defined pairs, deduced from uniqueness of suprema in `S`. -/
theorem join_comm {C : CornerMap S} {s t : S} (h : C.Defined s t) :
    C.join s t = C.join t s :=
  (C.isLUB_join h).unique (Set.pair_comm t s ▸ C.isLUB_join (C.defined_symm h))

/-- When `s ≤ t`, the corner `s ∨ t` equals `t`. -/
theorem join_eq_right_of_le (C : CornerMap S) {s t : S} (h : s ≤ t) : C.join s t = t :=
  (C.isLUB_join (C.defined_of_le h)).unique (isLUB_pair_of_le h)

/-- When `t ≤ s`, the corner `s ∨ t` equals `s`. -/
theorem join_eq_left_of_ge (C : CornerMap S) {s t : S} (h : t ≤ s) : C.join s t = s :=
  (C.isLUB_join (C.defined_of_ge h)).unique (isLUB_pair_of_ge h)

@[simp]
lemma join_self (C : CornerMap S) (s : S) : C.join s s = s :=
  C.join_eq_right_of_le le_rfl

/-- Predicate recording whether the dual meet corner `s ∧ t := (s^* ∨ t^*)^*` is defined. -/
def MeetDefined (C : CornerMap S) (s t : S) : Prop :=
  C.Defined (rev s) (rev t)

lemma meetDefined_def (C : CornerMap S) (s t : S) :
    C.MeetDefined s t ↔ C.Defined (rev s) (rev t) := by rfl

@[simp, grind =]
lemma meetDefined_iff {C : CornerMap S} {s t : S} :
    C.MeetDefined s t ↔ C.Defined (rev s) (rev t) := by rfl

theorem meetDefined_refl (C : CornerMap S) (s : S) : C.MeetDefined s s :=
  C.defined_refl (rev s)

theorem meetDefined_symm {C : CornerMap S} {s t : S} (h : C.MeetDefined s t) :
    C.MeetDefined t s :=
  C.defined_symm h

theorem meetDefined_comm {C : CornerMap S} {s t : S} :
    C.MeetDefined s t ↔ C.MeetDefined t s :=
  ⟨meetDefined_symm, meetDefined_symm⟩

/-- Every pair `s ≤ t` has a defined dual meet `s ∧ t`. -/
theorem meetDefined_of_le (C : CornerMap S) {s t : S} (h : s ≤ t) : C.MeetDefined s t :=
  C.defined_of_ge (antitone_rev h)

/-- Every pair `t ≤ s` has a defined dual meet `s ∧ t`. -/
theorem meetDefined_of_ge (C : CornerMap S) {s t : S} (h : t ≤ s) : C.MeetDefined s t :=
  C.defined_of_le (antitone_rev h)

/-- Dual meet shorthand `s ∧ t := rev (join (rev s) (rev t))` associated to a corner map `C`. -/
def meet (C : CornerMap S) (s t : S) : S :=
  rev (C.join (rev s) (rev t))

lemma meet_def (C : CornerMap S) (s t : S) :
    C.meet s t = rev (C.join (rev s) (rev t)) := by rfl

/-- Whenever `C.MeetDefined s t` holds, `C.meet s t` is the greatest lower bound of `{s, t}`. -/
theorem isGLB_meet {C : CornerMap S} {s t : S} (h : C.MeetDefined s t) :
    IsGLB ({s, t} : Set S) (C.meet s t) := by
  rw [meet_def, ← isLUB_rev_image_iff_isGLB, Set.image_pair]
  exact C.isLUB_join h

theorem meet_le_left {C : CornerMap S} {s t : S} (h : C.MeetDefined s t) :
    C.meet s t ≤ s :=
  (C.isGLB_meet h).1 (.inl rfl)

theorem meet_le_right {C : CornerMap S} {s t : S} (h : C.MeetDefined s t) :
    C.meet s t ≤ t :=
  (C.isGLB_meet h).1 (.inr rfl)

theorem le_meet {C : CornerMap S} {s t u : S} (h : C.MeetDefined s t) (hs : u ≤ s)
    (ht : u ≤ t) : u ≤ C.meet s t :=
  (C.isGLB_meet h).2 (by rintro _ (rfl | rfl) <;> assumption)

theorem le_meet_iff {C : CornerMap S} {s t u : S} (h : C.MeetDefined s t) :
    u ≤ C.meet s t ↔ u ≤ s ∧ u ≤ t :=
  ⟨fun hu ↦ ⟨hu.trans (C.meet_le_left h), hu.trans (C.meet_le_right h)⟩,
   fun ⟨hs, ht⟩ ↦ C.le_meet h hs ht⟩

/-- Commutativity of `C.meet` on defined pairs. -/
theorem meet_comm {C : CornerMap S} {s t : S} (h : C.MeetDefined s t) :
    C.meet s t = C.meet t s := by
  rw [meet_def, meet_def, C.join_comm h]

theorem meet_eq_left_of_le (C : CornerMap S) {s t : S} (h : s ≤ t) : C.meet s t = s :=
  (C.isGLB_meet (C.meetDefined_of_le h)).unique
    ⟨by rintro _ (rfl | rfl); exacts [le_rfl, h], fun _ hu ↦ hu (.inl rfl)⟩

theorem meet_eq_right_of_ge (C : CornerMap S) {s t : S} (h : t ≤ s) : C.meet s t = t :=
  (C.meet_comm (C.meetDefined_of_ge h)).trans (C.meet_eq_left_of_le h)

@[simp]
lemma meet_self (C : CornerMap S) (s : S) : C.meet s s = s :=
  C.meet_eq_left_of_le le_rfl

/-- De Morgan relation `rev (C.join s t) = C.meet (rev s) (rev t)`. -/
theorem rev_join (C : CornerMap S) (s t : S) :
    rev (C.join s t) = C.meet (rev s) (rev t) := by
  rw [meet_def, rev_rev, rev_rev]

/-- De Morgan relation `rev (C.meet s t) = C.join (rev s) (rev t)`. -/
theorem rev_meet (C : CornerMap S) (s t : S) :
    rev (C.meet s t) = C.join (rev s) (rev t) := by
  rw [meet_def, rev_rev]

end BasicAPI

section IntrinsicExamples

/-- Intrinsic corner map on `S` defined whenever `{s, t}` admits a supremum in `S`. -/
noncomputable def ofExistsIsLUB (S : Type*) [SeparationOrder S] : CornerMap S where
  Defined s t := ∃ u : S, IsLUB ({s, t} : Set S) u
  join s t := by
    classical
    exact if h : ∃ u : S, IsLUB ({s, t} : Set S) u then Classical.choose h else s
  defined_of_le _ t h := ⟨t, isLUB_pair_of_le h⟩
  defined_symm s t := fun ⟨u, hu⟩ ↦ ⟨u, Set.pair_comm s t ▸ hu⟩
  isLUB_join s t h := by
    split_ifs
    exact Classical.choose_spec h

lemma defined_ofExistsIsLUB_def (S : Type*) [SeparationOrder S] (s t : S) :
    (ofExistsIsLUB S).Defined s t ↔ ∃ u : S, IsLUB ({s, t} : Set S) u := by rfl

@[simp, grind =]
lemma defined_ofExistsIsLUB_iff {S : Type*} [SeparationOrder S] {s t : S} :
    (ofExistsIsLUB S).Defined s t ↔ ∃ u : S, IsLUB ({s, t} : Set S) u := by rfl

/-- Whenever `u` is the supremum of `{s, t}` in `S`, `(ofExistsIsLUB S).join s t = u`. -/
theorem join_ofExistsIsLUB_eq {S : Type*} [SeparationOrder S] {s t u : S}
    (hu : IsLUB ({s, t} : Set S) u) : (ofExistsIsLUB S).join s t = u :=
  ((ofExistsIsLUB S).isLUB_join ⟨u, hu⟩).unique hu

/-- Minimal corner map on `S` defined exclusively on comparable pairs (`s ≤ t ∨ t ≤ s`). -/
noncomputable def ofComparable (S : Type*) [SeparationOrder S] : CornerMap S where
  Defined s t := s ≤ t ∨ t ≤ s
  join s t := by
    classical
    exact if s ≤ t then t else s
  defined_of_le _ _ h := .inl h
  defined_symm _ _ h := h.symm
  isLUB_join s t h := by
    split_ifs with hst
    · exact isLUB_pair_of_le hst
    · exact isLUB_pair_of_ge (h.resolve_left hst)

lemma defined_ofComparable_def (S : Type*) [SeparationOrder S] (s t : S) :
    (ofComparable S).Defined s t ↔ s ≤ t ∨ t ≤ s := by rfl

@[simp, grind =]
lemma defined_ofComparable_iff {S : Type*} [SeparationOrder S] {s t : S} :
    (ofComparable S).Defined s t ↔ s ≤ t ∨ t ≤ s := by rfl

end IntrinsicExamples

/-! ### Profiles, Regular Profiles, Orderliness, and Closedness -/

section Profiles

variable {S : Type*} [SeparationOrder S]

/-- A *profile* of a separation order `S` equipped with a corner map `C` is a consistent
orientation `P` of `S` (`Set.univ`) such that whenever `s, t ∈ P` and `C.Defined s t`, the
reverse `rev (C.join s t)` does not belong to `P`. -/
def IsProfile (C : CornerMap S) (P : Set S) : Prop :=
  IsOrientation Set.univ P ∧ IsConsistentOrientation P ∧
    ∀ ⦃s t : S⦄, s ∈ P → t ∈ P → C.Defined s t → rev (C.join s t) ∉ P

lemma isProfile_def (C : CornerMap S) (P : Set S) :
    C.IsProfile P ↔
      IsOrientation Set.univ P ∧ IsConsistentOrientation P ∧
        ∀ ⦃s t : S⦄, s ∈ P → t ∈ P → C.Defined s t → rev (C.join s t) ∉ P := by rfl

@[simp, grind =]
lemma isProfile_iff {C : CornerMap S} {P : Set S} :
    C.IsProfile P ↔
      IsOrientation Set.univ P ∧ IsConsistentOrientation P ∧
        ∀ ⦃s t : S⦄, s ∈ P → t ∈ P → C.Defined s t → rev (C.join s t) ∉ P := by rfl

theorem IsProfile.isOrientation {C : CornerMap S} {P : Set S} (hP : C.IsProfile P) :
    IsOrientation Set.univ P :=
  hP.1

theorem IsProfile.isConsistentOrientation {C : CornerMap S} {P : Set S} (hP : C.IsProfile P) :
    IsConsistentOrientation P :=
  hP.2.1

theorem IsProfile.rev_join_notMem {C : CornerMap S} {P : Set S} (hP : C.IsProfile P) {s t : S}
    (hs : s ∈ P) (ht : t ∈ P) (hdef : C.Defined s t) : rev (C.join s t) ∉ P :=
  hP.2.2 hs ht hdef

theorem IsProfile.mem_or_rev_mem {C : CornerMap S} {P : Set S} (hP : C.IsProfile P) (s : S) :
    s ∈ P ∨ rev s ∈ P :=
  hP.isOrientation.mem_or_rev_mem (Set.mem_univ s)

theorem IsProfile.rev_notMem {C : CornerMap S} {P : Set S} (hP : C.IsProfile P) {s : S}
    (hs : s ∈ P) : rev s ∉ P :=
  hP.isOrientation.toIsPartialOrientation hs

theorem IsProfile.not_mem_and_rev_mem {C : CornerMap S} {P : Set S} (hP : C.IsProfile P)
    (s : S) : ¬ (s ∈ P ∧ rev s ∈ P) :=
  fun ⟨hs, his⟩ ↦ hP.rev_notMem hs his

theorem IsProfile.rev_mem_iff {C : CornerMap S} {P : Set S} (hP : C.IsProfile P) {s : S} :
    rev s ∈ P ↔ s ∉ P :=
  hP.isOrientation.rev_mem_iff (Set.mem_univ s)

/-- Any two separations belonging to the same profile satisfy `s ≠ rev t`. -/
theorem IsProfile.ne_rev_of_mem {C : CornerMap S} {P : Set S} (hP : C.IsProfile P) {s t : S}
    (hs : s ∈ P) (ht : t ∈ P) : s ≠ rev t :=
  fun heq ↦ hP.rev_notMem ht (heq ▸ hs)

/-- Consistency downward-closure rule for profiles: `t ∈ P`, `s ≤ t`, and `s ≠ rev t` imply
`s ∈ P`. -/
theorem IsProfile.mem_of_le_of_ne_rev {C : CornerMap S} {P : Set S} (hP : C.IsProfile P)
    {s t : S} (ht : t ∈ P) (hst : s ≤ t) (hne : s ≠ rev t) : s ∈ P :=
  (isConsistentOrientation_iff_mem_of_le_of_ne_rev isRevClosed_univ hP.isOrientation).mp
    hP.isConsistentOrientation (Set.mem_univ s) ht hst hne

/-- A separation order admitting a profile contains no degenerate separations. -/
theorem IsProfile.not_isDegenerate {C : CornerMap S} {P : Set S} (hP : C.IsProfile P) (s : S) :
    ¬ IsDegenerate s :=
  hP.isOrientation.not_isDegenerate (Set.mem_univ s)

/-- Every trivial separation in `S` belongs to every profile of `S`. -/
theorem IsProfile.mem_of_isTrivial {C : CornerMap S} {P : Set S} (hP : C.IsProfile P) {s : S}
    (hs : IsTrivial s) : s ∈ P := by
  obtain ⟨t, hst, hsit⟩ := isTrivial_iff.mp hs
  exact hP.isConsistentOrientation.mem_of_isTrivial isRevClosed_univ hP.isOrientation
    (Set.mem_univ s) ⟨t, Set.mem_univ t, hst, hsit⟩

/-- No co-trivial separation can belong to a profile. -/
theorem IsProfile.not_isCoTrivial {C : CornerMap S} {P : Set S} (hP : C.IsProfile P) {s : S}
    (hs : s ∈ P) : ¬ IsCoTrivial s :=
  fun hct ↦ hP.rev_notMem hs (hP.mem_of_isTrivial ((isCoTrivial_def s).mp hct))

/-- Whenever `s, t ∈ P` and `C.Defined s t`, the join `C.join s t` belongs to `P`. -/
theorem IsProfile.join_mem {C : CornerMap S} {P : Set S} (hP : C.IsProfile P) {s t : S}
    (hs : s ∈ P) (ht : t ∈ P) (hdef : C.Defined s t) : C.join s t ∈ P :=
  (hP.mem_or_rev_mem (C.join s t)).resolve_right (hP.rev_join_notMem hs ht hdef)

/-- A profile `P` of `C` is *regular* if it contains no co-small separations (`rev s ≤ s`). -/
def IsRegularProfile (C : CornerMap S) (P : Set S) : Prop :=
  C.IsProfile P ∧ ∀ ⦃s : S⦄, s ∈ P → ¬ IsCoSmall s

lemma isRegularProfile_def (C : CornerMap S) (P : Set S) :
    C.IsRegularProfile P ↔ C.IsProfile P ∧ ∀ ⦃s : S⦄, s ∈ P → ¬ IsCoSmall s := by rfl

@[simp, grind =]
lemma isRegularProfile_iff {C : CornerMap S} {P : Set S} :
    C.IsRegularProfile P ↔ C.IsProfile P ∧ ∀ ⦃s : S⦄, s ∈ P → ¬ IsCoSmall s := by rfl

theorem IsRegularProfile.isProfile {C : CornerMap S} {P : Set S} (hP : C.IsRegularProfile P) :
    C.IsProfile P :=
  hP.1

theorem IsRegularProfile.not_isCoSmall {C : CornerMap S} {P : Set S}
    (hP : C.IsRegularProfile P) {s : S} (hs : s ∈ P) : ¬ IsCoSmall s :=
  hP.2 hs

theorem IsRegularProfile.mem_of_isSmall {C : CornerMap S} {P : Set S}
    (hP : C.IsRegularProfile P) {s : S} (hs : IsSmall s) : s ∈ P :=
  (hP.isProfile.mem_or_rev_mem s).resolve_right fun his ↦
    hP.not_isCoSmall his (isCoSmall_rev_iff.mpr hs)

/-- Regular profiles are downward-closed in `S`: if `t ∈ P` and `s ≤ t`, then `s ∈ P`. -/
theorem IsRegularProfile.mem_of_le {C : CornerMap S} {P : Set S} (hP : C.IsRegularProfile P)
    {s t : S} (ht : t ∈ P) (hst : s ≤ t) : s ∈ P :=
  hP.isProfile.isConsistentOrientation.mem_of_le_of_not_isCoSmall isRevClosed_univ
    hP.isProfile.isOrientation (Set.mem_univ s) ht hst (hP.not_isCoSmall ht)

/-- For a regular profile `P`, `C.join s t ∈ P ↔ s ∈ P ∧ t ∈ P` whenever `C.Defined s t`. -/
theorem IsRegularProfile.join_mem_iff {C : CornerMap S} {P : Set S} (hP : C.IsRegularProfile P)
    {s t : S} (hdef : C.Defined s t) : C.join s t ∈ P ↔ s ∈ P ∧ t ∈ P :=
  ⟨fun hj ↦ ⟨hP.mem_of_le hj (C.le_join_left hdef), hP.mem_of_le hj (C.le_join_right hdef)⟩,
   fun ⟨hs, ht⟩ ↦ hP.isProfile.join_mem hs ht hdef⟩

/-- Every profile of a regular separation order is automatically a regular profile. -/
theorem isRegularProfile_of_isRegular {C : CornerMap S} {P : Set S}
    (hS : SeparationOrder.IsRegular S) (hP : C.IsProfile P) : C.IsRegularProfile P :=
  ⟨hP, fun s _ ↦ hS.not_isCoSmall s⟩

theorem isRegularProfile_iff_isProfile_of_isRegular {C : CornerMap S} {P : Set S}
    (hS : SeparationOrder.IsRegular S) : C.IsRegularProfile P ↔ C.IsProfile P :=
  ⟨IsRegularProfile.isProfile, isRegularProfile_of_isRegular hS⟩

/-- A corner map `C` on `S` is *orderly* with respect to a family `Ps` of profiles if whenever
some element of `Ps` contains both `s` and `t` and some element of `Ps` contains both `rev s` and
`rev t`, both corners `s ∨ t` and `rev s ∨ rev t` are defined in `C`. -/
def IsOrderly (C : CornerMap S) (Ps : Set (Set S)) : Prop :=
  ∀ ⦃s t : S⦄, (∃ P ∈ Ps, s ∈ P ∧ t ∈ P) → (∃ Q ∈ Ps, rev s ∈ Q ∧ rev t ∈ Q) →
    C.Defined s t ∧ C.Defined (rev s) (rev t)

lemma isOrderly_def (C : CornerMap S) (Ps : Set (Set S)) :
    C.IsOrderly Ps ↔
      ∀ ⦃s t : S⦄, (∃ P ∈ Ps, s ∈ P ∧ t ∈ P) → (∃ Q ∈ Ps, rev s ∈ Q ∧ rev t ∈ Q) →
        C.Defined s t ∧ C.Defined (rev s) (rev t) := by rfl

@[simp, grind =]
lemma isOrderly_iff {C : CornerMap S} {Ps : Set (Set S)} :
    C.IsOrderly Ps ↔
      ∀ ⦃s t : S⦄, (∃ P ∈ Ps, s ∈ P ∧ t ∈ P) → (∃ Q ∈ Ps, rev s ∈ Q ∧ rev t ∈ Q) →
        C.Defined s t ∧ C.Defined (rev s) (rev t) := by rfl

/-- By symmetry of `P` and `Q` under `(s, t) ↦ (rev s, rev t)`, orderliness is equivalent to
requiring `C.Defined s t` alone for all witnessing profile pairs. -/
theorem isOrderly_iff_defined {C : CornerMap S} {Ps : Set (Set S)} :
    C.IsOrderly Ps ↔
      ∀ ⦃s t : S⦄, (∃ P ∈ Ps, s ∈ P ∧ t ∈ P) → (∃ Q ∈ Ps, rev s ∈ Q ∧ rev t ∈ Q) →
        C.Defined s t := by
  refine ⟨fun h s t h₁ h₂ ↦ (h h₁ h₂).1, fun h s t h₁ h₂ ↦ ⟨h h₁ h₂, ?_⟩⟩
  refine h h₂ ?_
  simpa only [rev_rev] using h₁

theorem IsOrderly.defined {C : CornerMap S} {Ps : Set (Set S)} (h : C.IsOrderly Ps) {s t : S}
    (h₁ : ∃ P ∈ Ps, s ∈ P ∧ t ∈ P) (h₂ : ∃ Q ∈ Ps, rev s ∈ Q ∧ rev t ∈ Q) :
    C.Defined s t :=
  (h h₁ h₂).1

theorem IsOrderly.meetDefined {C : CornerMap S} {Ps : Set (Set S)} (h : C.IsOrderly Ps)
    {s t : S} (h₁ : ∃ P ∈ Ps, s ∈ P ∧ t ∈ P) (h₂ : ∃ Q ∈ Ps, rev s ∈ Q ∧ rev t ∈ Q) :
    C.MeetDefined s t :=
  (h h₁ h₂).2

theorem IsOrderly.mono {C : CornerMap S} {Ps₁ Ps₂ : Set (Set S)} (hsub : Ps₁ ⊆ Ps₂)
    (h : C.IsOrderly Ps₂) : C.IsOrderly Ps₁ :=
  fun _ _ ⟨P, hP, hsP⟩ ⟨Q, hQ, hsQ⟩ ↦ h ⟨P, hsub hP, hsP⟩ ⟨Q, hsub hQ, hsQ⟩

/-- A profile `P` of `C` is *closed* (limit-closed) in `S` if every nonempty chain `D ⊆ P` has
a supremum in `S` that belongs to `P`. Nonemptiness is required because non-empty regular
separation posets have no bottom element `⊥`. -/
def IsClosed (C : CornerMap S) (P : Set S) : Prop :=
  C.IsProfile P ∧ ∀ ⦃D : Set S⦄, D ⊆ P → D.Nonempty → IsChain (· ≤ ·) D → ∃ s ∈ P, IsLUB D s

lemma isClosed_def (C : CornerMap S) (P : Set S) :
    C.IsClosed P ↔
      C.IsProfile P ∧
        ∀ ⦃D : Set S⦄, D ⊆ P → D.Nonempty → IsChain (· ≤ ·) D → ∃ s ∈ P, IsLUB D s := by rfl

@[simp, grind =]
lemma isClosed_iff {C : CornerMap S} {P : Set S} :
    C.IsClosed P ↔
      C.IsProfile P ∧
        ∀ ⦃D : Set S⦄, D ⊆ P → D.Nonempty → IsChain (· ≤ ·) D → ∃ s ∈ P, IsLUB D s := by rfl

theorem IsClosed.isProfile {C : CornerMap S} {P : Set S} (hP : C.IsClosed P) : C.IsProfile P :=
  hP.1

theorem IsClosed.exists_isLUB {C : CornerMap S} {P : Set S} (hP : C.IsClosed P) {D : Set S}
    (hDP : D ⊆ P) (hDne : D.Nonempty) (hDchain : IsChain (· ≤ ·) D) :
    ∃ s ∈ P, IsLUB D s :=
  hP.2 hDP hDne hDchain

end Profiles

end CornerMap

/-! ### Distinguishing Separations and Distinguishing Sets -/

section Distinguishing

variable {S : Type*} [SeparationOrder S]

/-- A separation `s : S` *distinguishes* two subsets (profiles) `P` and `Q` if `s` is
non-degenerate and one of `s`, `rev s` belongs to `P` while the other belongs to `Q`. -/
def Distinguishes (s : S) (P Q : Set S) : Prop :=
  ¬ IsDegenerate s ∧ ((s ∈ P ∧ rev s ∈ Q) ∨ (rev s ∈ P ∧ s ∈ Q))

lemma distinguishes_def (s : S) (P Q : Set S) :
    Distinguishes s P Q ↔
      ¬ IsDegenerate s ∧ ((s ∈ P ∧ rev s ∈ Q) ∨ (rev s ∈ P ∧ s ∈ Q)) := by rfl

@[simp, grind =]
lemma distinguishes_iff {s : S} {P Q : Set S} :
    Distinguishes s P Q ↔
      ¬ IsDegenerate s ∧ ((s ∈ P ∧ rev s ∈ Q) ∨ (rev s ∈ P ∧ s ∈ Q)) := by rfl

theorem Distinguishes.not_isDegenerate {s : S} {P Q : Set S} (h : Distinguishes s P Q) :
    ¬ IsDegenerate s :=
  h.1

theorem Distinguishes.symm {s : S} {P Q : Set S} (h : Distinguishes s P Q) :
    Distinguishes s Q P := by
  rcases h with ⟨hnd, ⟨hsP, hisQ⟩ | ⟨hisP, hsQ⟩⟩
  · exact ⟨hnd, .inr ⟨hisQ, hsP⟩⟩
  · exact ⟨hnd, .inl ⟨hsQ, hisP⟩⟩

theorem distinguishes_comm {s : S} {P Q : Set S} :
    Distinguishes s P Q ↔ Distinguishes s Q P :=
  ⟨Distinguishes.symm, Distinguishes.symm⟩

theorem Distinguishes.rev {s : S} {P Q : Set S} (h : Distinguishes s P Q) :
    Distinguishes (SeparationOrder.rev s) P Q := by
  rcases h with ⟨hnd, ⟨hsP, hisQ⟩ | ⟨hisP, hsQ⟩⟩
  · refine ⟨isDegenerate_rev_iff.not.mpr hnd, .inr ⟨?_, hisQ⟩⟩
    rwa [rev_rev]
  · refine ⟨isDegenerate_rev_iff.not.mpr hnd, .inl ⟨hisP, ?_⟩⟩
    rwa [rev_rev]

theorem distinguishes_rev_iff {s : S} {P Q : Set S} :
    Distinguishes (rev s) P Q ↔ Distinguishes s P Q :=
  ⟨fun h ↦ rev_rev s ▸ h.rev, Distinguishes.rev⟩

/-- Any two orientations of `S` distinguished by a separation are distinct. -/
theorem Distinguishes.ne_of_isOrientation {s : S} {P Q : Set S} (h : Distinguishes s P Q)
    (hP : IsOrientation Set.univ P) : P ≠ Q := by
  rintro rfl
  rcases h.2 with ⟨hsP, hisP⟩ | ⟨hisP, hsP⟩
  · exact hP.toIsPartialOrientation hsP hisP
  · exact hP.toIsPartialOrientation hsP hisP

/-- Any two distinct profiles `P ≠ Q` of `C` are distinguished by some separation in `S`. -/
theorem CornerMap.exists_distinguishes_of_ne {C : CornerMap S} {P Q : Set S} (hP : C.IsProfile P)
    (hQ : C.IsProfile Q) (hne : P ≠ Q) : ∃ s : S, Distinguishes s P Q := by
  by_cases hsub : P ⊆ Q
  · have hnQP : ¬ Q ⊆ P := fun hQP ↦ hne (Set.Subset.antisymm hsub hQP)
    obtain ⟨s, hsQ, hsP⟩ := Set.not_subset.mp hnQP
    exact ⟨s, hP.not_isDegenerate s, .inr ⟨hP.rev_mem_iff.mpr hsP, hsQ⟩⟩
  · obtain ⟨s, hsP, hsQ⟩ := Set.not_subset.mp hsub
    exact ⟨s, hP.not_isDegenerate s, .inl ⟨hsP, hQ.rev_mem_iff.mpr hsQ⟩⟩

/-- A subset `T ⊆ S` *distinguishes* a family `Ps` of profiles of `S` if every pair of distinct
elements `P ≠ Q` in `Ps` is distinguished by at least one element of `T`. -/
def DistinguishesAll (T : Set S) (Ps : Set (Set S)) : Prop :=
  ∀ ⦃P Q : Set S⦄, P ∈ Ps → Q ∈ Ps → P ≠ Q → ∃ t ∈ T, Distinguishes t P Q

lemma distinguishesAll_def (T : Set S) (Ps : Set (Set S)) :
    DistinguishesAll T Ps ↔
      ∀ ⦃P Q : Set S⦄, P ∈ Ps → Q ∈ Ps → P ≠ Q → ∃ t ∈ T, Distinguishes t P Q := by rfl

@[simp, grind =]
lemma distinguishesAll_iff {T : Set S} {Ps : Set (Set S)} :
    DistinguishesAll T Ps ↔
      ∀ ⦃P Q : Set S⦄, P ∈ Ps → Q ∈ Ps → P ≠ Q → ∃ t ∈ T, Distinguishes t P Q := by rfl

theorem DistinguishesAll.mono_left {T₁ T₂ : Set S} {Ps : Set (Set S)} (hT : T₁ ⊆ T₂)
    (h : DistinguishesAll T₁ Ps) : DistinguishesAll T₂ Ps := by
  intro P Q hP hQ hne
  obtain ⟨t, ht, hdist⟩ := h hP hQ hne
  exact ⟨t, hT ht, hdist⟩

theorem DistinguishesAll.mono_right {T : Set S} {Ps₁ Ps₂ : Set (Set S)} (hPs : Ps₁ ⊆ Ps₂)
    (h : DistinguishesAll T Ps₂) : DistinguishesAll T Ps₁ :=
  fun _ _ hP hQ hne ↦ h (hPs hP) (hPs hQ) hne

end Distinguishing

end Papers.arxiv_2309_06954
