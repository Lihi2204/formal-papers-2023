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
public import Papers.arxiv_2309_06954.CornerMap

/-!
# Essential Core and Regularization of Non-Regular Separation Systems

Under standard Lean axioms, this module formalizes the regularization construction of Section 4
of Ann-Kathrin Elm and Hendrik Heine, *Limit-closed Profiles*,
`arXiv:2309.06954` (`v1`). To drop regularity assumptions on profiles without requiring a
surrounding universe to survive deletion of trivial elements, it constructs the essential core and
regularized partial order, proves that regularization preserves profiles, orderliness, and
chain-closedness while reflecting distinguishing tree sets and maximal elements back to the
original separation order, and provides a non-regular benchmark on `Set (Fin 3)`.

## Main declarations

* `Papers.arxiv_2309_06954.IsEssential`, `Papers.arxiv_2309_06954.essentialCore`,
  `Papers.arxiv_2309_06954.Regularization`,
  `Papers.arxiv_2309_06954.isRegular_regularization`,
  `Papers.arxiv_2309_06954.CornerMap.regularization`,
  `Papers.arxiv_2309_06954.induceRegularization`,
  `Papers.arxiv_2309_06954.induceRegularizationSet`: essential separations, the regularized
  separation order, its regularity, the regularized corner map, and induced profiles.
* `Papers.arxiv_2309_06954.lem_regularization`,
  `Papers.arxiv_2309_06954.lem_treeSet_in_regularization`,
  `Papers.arxiv_2309_06954.induceRegularizationInterOrderIso`,
  `Papers.arxiv_2309_06954.exists_le_maximal_inter_image_val`,
  `Papers.arxiv_2309_06954.lem_regularization_summary`: preservation of profiles, orderliness,
  and closedness under regularization, reflection of distinguishing tree sets and maximal
  elements, and the combined regularization summary theorem.
* `Papers.arxiv_2309_06954.finThreePrincipalClosedProfile`,
  `Papers.arxiv_2309_06954.finThreePrincipalClosedProfile_spec`: non-regular separation order
  benchmark on `Set (Fin 3)`.

## Source correspondence

Corresponds to the regularization construction and lemmas of Section 4
of `limitclosedprofiles.tex` (`arXiv:2309.06954v1`):
* Essential core and regularization (`limitclosedprofiles.tex`, L255--259):
  `Papers.arxiv_2309_06954.IsEssential`, `Papers.arxiv_2309_06954.essentialCore`,
  `Papers.arxiv_2309_06954.Regularization`,
  `Papers.arxiv_2309_06954.CornerMap.regularization`.
* `\label{regularization}` (`limitclosedprofiles.tex`, L261--305):
  `Papers.arxiv_2309_06954.isRegular_regularization`,
  `Papers.arxiv_2309_06954.CornerMap.IsProfile.isProfile_induceRegularization`,
  `Papers.arxiv_2309_06954.CornerMap.IsClosed.isClosed_induceRegularization`,
  `Papers.arxiv_2309_06954.CornerMap.IsOrderly.isOrderly_induceRegularizationSet`,
  `Papers.arxiv_2309_06954.lem_regularization`.
* `\label{TreesetinRegularization}` (`limitclosedprofiles.tex`, L310--321):
  `Papers.arxiv_2309_06954.lem_treeSet_in_regularization`,
  `Papers.arxiv_2309_06954.distinguishes_some_of_induceRegularizationSet`,
  `Papers.arxiv_2309_06954.induceRegularizationInterOrderIso`,
  `Papers.arxiv_2309_06954.exists_le_maximal_inter_image_val`.
* `\label{regularizationsum}` (`limitclosedprofiles.tex`, L325--329):
  `Papers.arxiv_2309_06954.lem_regularization_summary`.

## Formalization Notes

* Chain closedness (`CornerMap.IsClosed`, `limitclosedprofiles.tex` L246 and L272): chains are
  taken to be nonempty (`D.Nonempty`), matching the explicit index selection in L185 and L276;
  non-empty regular separation posets cannot possess a least element `⊥`, so the empty set cannot
  have a supremum in `Regularization S` when `Regularization S` is nonempty.
* Proof prose of `\label{TreesetinRegularization}` (`limitclosedprofiles.tex` L318): the remark
  that every profile contains every trivial and degenerate separation refers to the permissive
  orientation convention of Diestel (*Order* 35 (2018), 157--170), whereas Section 2 (L129)
  adopts the strict orientation convention under which no degenerate separation exists whenever a
  profile exists and distinguishing separations satisfy `s ≠ rev s` by definition (L135). Under
  either convention, every separation distinguishing two profiles lies in the essential core, so
  `\label{TreesetinRegularization}` holds verbatim.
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

private lemma ne_rev_of_lt_of_le_of_not_isTrivial {S : Type*} [SeparationOrder S] {a b c : S}
    (hab : a < b) (hbc : b ≤ c) (ha : ¬ IsTrivial a) : b ≠ rev c := by
  intro heq
  have hcrev : c = rev b := rev_eq_iff_eq_rev.mp heq.symm
  have hab_rev : a < rev b := hab.trans_le (hcrev ▸ hbc)
  exact ha (isTrivial_iff.mpr ⟨b, hab, hab_rev⟩)

private lemma isEssential_raw_of_lt {S : Type*} [SeparationOrder S] {s t : S} (hst : s < t)
    (hs : ¬ IsTrivial s) (ht : ¬ IsCoTrivial t) :
    ¬ IsDegenerate t ∧ ¬ IsTrivial t ∧ ¬ IsCoTrivial t :=
  ⟨fun hd ↦ hs (IsTrivial.of_lt_isDegenerate hst hd),
   fun htr ↦ hs (IsTrivial.of_lt hst htr), ht⟩

end HelperOrder

/-! ### Essential Core and Regularization -/

section Regularization

variable {S : Type*} [SeparationOrder S]

/-- A separation `s : S` is *essential* if it is neither degenerate, trivial, nor co-trivial. -/
def IsEssential (s : S) : Prop :=
  ¬ IsDegenerate s ∧ ¬ IsTrivial s ∧ ¬ IsCoTrivial s

lemma isEssential_def (s : S) :
    IsEssential s ↔ ¬ IsDegenerate s ∧ ¬ IsTrivial s ∧ ¬ IsCoTrivial s := by rfl

@[simp, grind =]
lemma isEssential_iff {s : S} :
    IsEssential s ↔ ¬ IsDegenerate s ∧ ¬ IsTrivial s ∧ ¬ IsCoTrivial s := by rfl

theorem IsEssential.not_isDegenerate {s : S} (hs : IsEssential s) : ¬ IsDegenerate s :=
  hs.1

theorem IsEssential.not_isTrivial {s : S} (hs : IsEssential s) : ¬ IsTrivial s :=
  hs.2.1

theorem IsEssential.not_isCoTrivial {s : S} (hs : IsEssential s) : ¬ IsCoTrivial s :=
  hs.2.2

theorem isEssential_rev_iff {s : S} : IsEssential (rev s) ↔ IsEssential s := by
  rw [isEssential_iff, isEssential_iff, isDegenerate_rev_iff, isTrivial_rev_iff,
    isCoTrivial_rev_iff]
  tauto

theorem IsEssential.rev {s : S} (hs : IsEssential s) : IsEssential (SeparationOrder.rev s) :=
  isEssential_rev_iff.mpr hs

/-- Every separation in a regular separation order is essential. -/
theorem isEssential_of_isRegular (hS : SeparationOrder.IsRegular S) (s : S) : IsEssential s :=
  ⟨hS.not_isDegenerate s, hS.not_isTrivial s, hS.not_isCoTrivial s⟩

/-- Every separation distinguishing two profiles `P` and `Q` of `C` is essential: no degenerate
separation exists, every trivial separation lies in both profiles, and no co-trivial separation
lies in either profile. -/
theorem Distinguishes.isEssential {C : CornerMap S} {s : S} {P Q : Set S}
    (h : Distinguishes s P Q) (hP : C.IsProfile P) (hQ : C.IsProfile Q) : IsEssential s := by
  refine ⟨h.not_isDegenerate, fun htr ↦ ?_, fun hct ↦ ?_⟩
  · rcases (distinguishes_iff.mp h).2 with ⟨_, hisQ⟩ | ⟨hisP, _⟩
    · exact hQ.rev_notMem (hQ.mem_of_isTrivial htr) hisQ
    · exact hP.rev_notMem (hP.mem_of_isTrivial htr) hisP
  · rcases (distinguishes_iff.mp h).2 with ⟨hsP, _⟩ | ⟨_, hsQ⟩
    · exact hP.not_isCoTrivial hsP hct
    · exact hQ.not_isCoTrivial hsQ hct

variable (S) in
/-- The *essential core* of a separation order `S` is the set of all essential separations in
`S`. -/
def essentialCore : Set S :=
  {s : S | IsEssential s}

variable (S) in
lemma essentialCore_def :
    essentialCore S = {s : S | IsEssential s} := by rfl

@[simp, grind =]
lemma mem_essentialCore_iff {s : S} : s ∈ essentialCore S ↔ IsEssential s := by rfl

variable (S) in
/-- The essential core of `S` is closed under `rev`. -/
theorem isRevClosed_essentialCore :
    IsRevClosed (essentialCore S) :=
  fun _ hs ↦ hs.rev

end Regularization

/-- The *regularization* of the essential core of a separation order `S`: its carrier consists of
the essential separations of `S`, equipped with the restricted involution `rev` and the modified
partial order `x ≤ y ↔ x.val ≤ y.val ∧ x.val ≠ rev y.val` that drops all relations of the form
`s ≤ rev s`. -/
structure Regularization (S : Type*) [SeparationOrder S] where
  /-- The underlying essential separation in `S`. -/
  val : S
  /-- Proof that `val` is neither degenerate, trivial, nor co-trivial in `S`. -/
  isEssential : IsEssential val

namespace Regularization

variable {S : Type*} [SeparationOrder S]

@[ext]
theorem ext {x y : Regularization S} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

theorem val_injective : Function.Injective (val : Regularization S → S) :=
  fun _ _ h ↦ ext h

@[simp]
lemma val_inj {x y : Regularization S} : x.val = y.val ↔ x = y :=
  val_injective.eq_iff

theorem not_isDegenerate (x : Regularization S) : ¬ IsDegenerate x.val :=
  x.isEssential.not_isDegenerate

theorem not_isTrivial (x : Regularization S) : ¬ IsTrivial x.val :=
  x.isEssential.not_isTrivial

theorem not_isCoTrivial (x : Regularization S) : ¬ IsCoTrivial x.val :=
  x.isEssential.not_isCoTrivial

theorem val_ne_rev (x : Regularization S) : x.val ≠ rev x.val :=
  fun h ↦ x.not_isDegenerate (isDegenerate_iff.mpr h.symm)

/-- Regularized partial order `x ≤ y ↔ x.val ≤ y.val ∧ x.val ≠ rev y.val` on `Regularization S`.
Transitivity uses non-triviality of `x.val` to rule out `x.val ≤ y.val ≤ rev x.val`. -/
instance instPartialOrder : PartialOrder (Regularization S) where
  le x y := x.val ≤ y.val ∧ x.val ≠ rev y.val
  le_refl x := ⟨le_rfl, x.val_ne_rev⟩
  le_antisymm _ _ hxy hyx := ext (le_antisymm hxy.1 hyx.1)
  le_trans x y z hxy hyz := by
    refine ⟨hxy.1.trans hyz.1, fun hxz ↦ ?_⟩
    have hxlt : x.val < y.val :=
      lt_of_le_of_ne hxy.1 fun h ↦ hyz.2 (h ▸ hxz)
    have hylt : y.val < z.val :=
      lt_of_le_of_ne hyz.1 fun h ↦ hxy.2 (h ▸ hxz)
    have hzx : z.val = rev x.val := rev_eq_iff_eq_rev.mp hxz.symm
    exact x.not_isTrivial
      (isTrivial_iff.mpr ⟨y.val, hxlt, lt_rev_iff_rev_lt.mp (hzx ▸ hylt)⟩)

lemma le_def (x y : Regularization S) :
    x ≤ y ↔ x.val ≤ y.val ∧ x.val ≠ rev y.val := by rfl

@[simp, grind =]
lemma le_iff {x y : Regularization S} :
    x ≤ y ↔ x.val ≤ y.val ∧ x.val ≠ rev y.val := by rfl

lemma lt_def (x y : Regularization S) :
    x < y ↔ x.val < y.val ∧ x.val ≠ rev y.val := by
  rw [lt_iff_le_not_ge, le_iff, le_iff]
  refine ⟨fun ⟨⟨hle, hne⟩, hnge⟩ ↦ ⟨lt_of_le_of_ne hle ?_, hne⟩,
    fun ⟨hlt, hne⟩ ↦ ⟨⟨hlt.le, hne⟩, fun ⟨hge, _⟩ ↦ hlt.not_ge hge⟩⟩
  intro heq
  exact hnge ⟨heq.symm.le, heq ▸ x.val_ne_rev⟩

lemma lt_iff {x y : Regularization S} :
    x < y ↔ x.val < y.val ∧ x.val ≠ rev y.val :=
  lt_def x y

/-- Separation order structure on `Regularization S` with restricted involution
`(rev x).val = rev x.val`. -/
instance instSeparationOrder : SeparationOrder (Regularization S) where
  rev x := ⟨rev x.val, x.isEssential.rev⟩
  rev_rev x := ext (rev_rev x.val)
  rev_le_rev_iff x y := by
    constructor
    · rintro ⟨hxy, hne⟩
      refine ⟨(rev_le_rev_iff x.val y.val).mp hxy, fun heq ↦ hne ?_⟩
      change rev x.val = rev (rev y.val)
      rw [heq, rev_rev]
    · intro hxy
      refine ⟨(rev_le_rev_iff x.val y.val).mpr hxy.1, fun heq ↦ hxy.2 ?_⟩
      change rev x.val = rev (rev y.val) at heq
      rw [rev_rev] at heq
      rw [← heq]

lemma rev_def (x : Regularization S) :
    rev x = ⟨rev x.val, x.isEssential.rev⟩ := by rfl

@[simp, grind =]
lemma val_rev (x : Regularization S) : (rev x).val = rev x.val := by rfl

/-- Nested pairs in `Regularization S` map to nested pairs in `S` under `val`. -/
theorem isNestedPair_val {x y : Regularization S} (h : IsNestedPair x y) :
    IsNestedPair x.val y.val := by
  rcases isNestedPair_iff.mp h with h₁ | h₂ | h₃ | h₄
  · exact isNestedPair_iff.mpr (.inl (le_iff.mp h₁).1)
  · exact isNestedPair_iff.mpr (.inr (.inl (le_iff.mp h₂).1))
  · exact isNestedPair_iff.mpr (.inr (.inr (.inl (le_iff.mp h₃).1)))
  · exact isNestedPair_iff.mpr (.inr (.inr (.inr (le_iff.mp h₄).1)))

/-- Every tree set in `Regularization S` projects via `val` to a tree set in `S`. -/
theorem isTreeSet_image_val {T' : Set (Regularization S)} (hT' : IsTreeSet T') :
    IsTreeSet (val '' T') := by
  rcases isTreeSet_iff.mp hT' with ⟨hinv, hnest, _⟩
  refine isTreeSet_iff.mpr ⟨?_, isNested_iff.mpr ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨rev x, hinv.rev_mem hx, rfl⟩
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact isNestedPair_val (isNested_iff.mp hnest hx hy)
  · rintro _ ⟨x, _, rfl⟩
    exact x.isEssential

end Regularization

/-- The regularization `Regularization S` of the essential core of any separation order `S` is a
regular separation order. -/
theorem isRegular_regularization (S : Type*) [SeparationOrder S] :
    SeparationOrder.IsRegular (Regularization S) := by
  rw [SeparationOrder.isRegular_iff]
  intro x hx
  rw [Regularization.le_iff, Regularization.val_rev, rev_rev] at hx
  exact hx.2 rfl

section RegularizationLemmas

variable {S : Type*} [SeparationOrder S]

/-- The regularized corner map `∨'` on `Regularization S` induced by `C : CornerMap S`: `∨'(s, t)`
is defined whenever `C.Defined s.val t.val` holds and `C.join s.val t.val` lies in the essential
core and is the supremum of `{s, t}` in `Regularization S`. -/
noncomputable def CornerMap.regularization (C : CornerMap S) : CornerMap (Regularization S) where
  Defined s t :=
    C.Defined s.val t.val ∧
      ∃ h : IsEssential (C.join s.val t.val),
        IsLUB ({s, t} : Set (Regularization S)) ⟨C.join s.val t.val, h⟩
  join s t := by
    classical
    exact if h : IsEssential (C.join s.val t.val) then ⟨C.join s.val t.val, h⟩ else s
  defined_of_le s t hst := by
    have hdef : C.Defined s.val t.val := C.defined_of_le hst.1
    have hj : C.join s.val t.val = t.val := C.join_eq_right_of_le hst.1
    have hess : IsEssential (C.join s.val t.val) := by
      rw [hj]
      exact t.isEssential
    refine ⟨hdef, hess, ?_⟩
    have heq : (⟨C.join s.val t.val, hess⟩ : Regularization S) = t := Regularization.ext hj
    rw [heq]
    exact isLUB_pair_of_le hst
  defined_symm s t := by
    rintro ⟨hdef, hess, hlub⟩
    have hj : C.join s.val t.val = C.join t.val s.val := C.join_comm hdef
    have hess' : IsEssential (C.join t.val s.val) := by
      rw [← hj]
      exact hess
    refine ⟨C.defined_symm hdef, hess', ?_⟩
    have heq : (⟨C.join t.val s.val, hess'⟩ : Regularization S) =
        ⟨C.join s.val t.val, hess⟩ := Regularization.ext hj.symm
    rw [heq, Set.pair_comm]
    exact hlub
  isLUB_join s t := by
    rintro ⟨_, hess, hlub⟩
    split_ifs
    exact hlub

lemma CornerMap.defined_regularization_def (C : CornerMap S) (s t : Regularization S) :
    C.regularization.Defined s t ↔
      C.Defined s.val t.val ∧
        ∃ h : IsEssential (C.join s.val t.val),
          IsLUB ({s, t} : Set (Regularization S)) ⟨C.join s.val t.val, h⟩ := by rfl

@[simp, grind =]
lemma CornerMap.defined_regularization_iff {C : CornerMap S} {s t : Regularization S} :
    C.regularization.Defined s t ↔
      C.Defined s.val t.val ∧
        ∃ h : IsEssential (C.join s.val t.val),
          IsLUB ({s, t} : Set (Regularization S)) ⟨C.join s.val t.val, h⟩ := by rfl

lemma CornerMap.val_join_regularization_of_isEssential (C : CornerMap S) {s t : Regularization S}
    (h : IsEssential (C.join s.val t.val)) :
    (C.regularization.join s t).val = C.join s.val t.val := by
  unfold CornerMap.regularization
  dsimp only
  split_ifs
  rfl

theorem CornerMap.val_join_regularization_of_defined {C : CornerMap S} {s t : Regularization S}
    (h : C.regularization.Defined s t) :
    (C.regularization.join s t).val = C.join s.val t.val := by
  obtain ⟨hdef, hess, hlub⟩ := h
  exact congrArg Regularization.val ((C.regularization.isLUB_join ⟨hdef, hess, hlub⟩).unique hlub)

/-- Subset `P ∩ S'` of `Regularization S` induced by a subset `P ⊆ S`. -/
def induceRegularization (P : Set S) : Set (Regularization S) :=
  {x : Regularization S | x.val ∈ P}

lemma induceRegularization_def (P : Set S) :
    induceRegularization P = {x : Regularization S | x.val ∈ P} := by rfl

@[simp, grind =]
lemma mem_induceRegularization_iff {P : Set S} {x : Regularization S} :
    x ∈ induceRegularization P ↔ x.val ∈ P := by rfl

/-- Family `{P ∩ S' : P ∈ Ps}` of induced subsets on `Regularization S`. -/
def induceRegularizationSet (Ps : Set (Set S)) : Set (Set (Regularization S)) :=
  induceRegularization '' Ps

lemma induceRegularizationSet_def (Ps : Set (Set S)) :
    induceRegularizationSet Ps = induceRegularization '' Ps := by rfl

@[simp, grind =]
lemma mem_induceRegularizationSet_iff {Ps : Set (Set S)} {P' : Set (Regularization S)} :
    P' ∈ induceRegularizationSet Ps ↔ ∃ P ∈ Ps, induceRegularization P = P' := by rfl

/-- An essential separation `x : Regularization S` distinguishes `induceRegularization P` and
`induceRegularization Q` if and only if `x.val` distinguishes `P` and `Q` in `S`. -/
theorem distinguishes_induceRegularization_iff (x : Regularization S) (P Q : Set S) :
    Distinguishes x (induceRegularization P) (induceRegularization Q) ↔
      Distinguishes x.val P Q := by
  rw [distinguishes_iff, distinguishes_iff]
  simp only [mem_induceRegularization_iff, Regularization.val_rev]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨x.not_isDegenerate, h⟩,
    fun ⟨_, h⟩ ↦ ⟨(isRegular_regularization S).not_isDegenerate x, h⟩⟩

/-! ### Section 4 Main Lemmas: Regularization Preserves Profiles, Closedness, and Orderliness -/

/-- If `P` is a profile of `C : CornerMap S`, then `induceRegularization P` is a profile of
`C.regularization`. -/
theorem CornerMap.IsProfile.isProfile_induceRegularization {C : CornerMap S} {P : Set S}
    (hP : C.IsProfile P) : C.regularization.IsProfile (induceRegularization P) := by
  have hO : IsOrientation Set.univ (induceRegularization P) := by
    refine ⟨Set.subset_univ _, fun x _ ↦ ?_⟩
    exact ⟨hP.mem_or_rev_mem x.val, hP.not_mem_and_rev_mem x.val⟩
  have hcon : IsConsistentOrientation (induceRegularization P) :=
    (isConsistentOrientation_iff_mem_of_le_of_ne_rev isRevClosed_univ hO).mpr
      fun _ _ _ hy hxy _ ↦ hP.mem_of_le_of_ne_rev hy hxy.1 hxy.2
  refine CornerMap.isProfile_iff.mpr ⟨hO, hcon, fun x y hx hy hdef ↦ ?_⟩
  rw [mem_induceRegularization_iff, Regularization.val_rev,
    C.val_join_regularization_of_defined hdef]
  exact hP.rev_join_notMem hx hy hdef.1

/-- Every profile `P` of `C` induces a regular profile of `C.regularization`. -/
theorem CornerMap.IsProfile.isRegularProfile_induceRegularization {C : CornerMap S} {P : Set S}
    (hP : C.IsProfile P) :
    C.regularization.IsRegularProfile (induceRegularization P) :=
  CornerMap.isRegularProfile_of_isRegular (isRegular_regularization S)
    hP.isProfile_induceRegularization

/-- Two profiles of `C` induce the same profile on `Regularization S` if and only if they are
equal. -/
theorem induceRegularization_eq_iff {C : CornerMap S} {P Q : Set S} (hP : C.IsProfile P)
    (hQ : C.IsProfile Q) :
    induceRegularization P = induceRegularization Q ↔ P = Q := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hne
  obtain ⟨s, hs⟩ := CornerMap.exists_distinguishes_of_ne hP hQ hne
  let s' : Regularization S := ⟨s, hs.isEssential hP hQ⟩
  have hs' : Distinguishes s' (induceRegularization P) (induceRegularization Q) :=
    (distinguishes_induceRegularization_iff s' P Q).mpr hs
  exact hs'.ne_of_isOrientation hP.isProfile_induceRegularization.isOrientation heq

/-- If `P` is a closed profile of `C`, then `induceRegularization P` is a closed profile of
`C.regularization`. -/
theorem CornerMap.IsClosed.isClosed_induceRegularization {C : CornerMap S} {P : Set S}
    (hP : C.IsClosed P) :
    C.regularization.IsClosed (induceRegularization P) := by
  refine CornerMap.isClosed_iff.mpr
    ⟨hP.isProfile.isProfile_induceRegularization, fun D hDP hDne hDchain ↦ ?_⟩
  let D₀ : Set S := Regularization.val '' D
  have hD₀P : D₀ ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    exact hDP hx
  have hD₀chain : IsChain (· ≤ ·) D₀ := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    rcases hDchain hx hy (fun hxy ↦ hne (congrArg Regularization.val hxy)) with hxy | hyx
    · exact .inl hxy.1
    · exact .inr hyx.1
  obtain ⟨s, hsP, hslub⟩ := hP.exists_isLUB hD₀P (hDne.image Regularization.val) hD₀chain
  by_cases hmem : ∃ x ∈ D, s = x.val
  · obtain ⟨x, hxD, rfl⟩ := hmem
    refine ⟨x, hDP hxD, ?_, fun b hb ↦ hb hxD⟩
    intro y hyD
    exact ⟨hslub.1 ⟨y, hyD, rfl⟩, hP.isProfile.ne_rev_of_mem (hDP hyD) (hDP hxD)⟩
  · push Not at hmem
    have hlt : ∀ x ∈ D, x.val < s := fun x hxD ↦
      lt_of_le_of_ne (hslub.1 ⟨x, hxD, rfl⟩) (hmem x hxD).symm
    obtain ⟨x₀, hx₀D⟩ := hDne
    have hess : IsEssential s := isEssential_iff.mpr
      (isEssential_raw_of_lt (hlt x₀ hx₀D) x₀.not_isTrivial (hP.isProfile.not_isCoTrivial hsP))
    refine ⟨⟨s, hess⟩, hsP, ?_, ?_⟩
    · intro x hxD
      exact ⟨(hlt x hxD).le, hP.isProfile.ne_rev_of_mem (hDP hxD) hsP⟩
    · intro b hb
      have hsb : s ≤ b.val := hslub.2 (by rintro _ ⟨x, hxD, rfl⟩; exact (hb hxD).1)
      exact ⟨hsb, ne_rev_of_lt_of_le_of_not_isTrivial (hlt x₀ hx₀D) hsb x₀.not_isTrivial⟩

/-- If `C` is orderly with respect to a family `Ps` of profiles of `C`, then `C.regularization`
is orderly with respect to `induceRegularizationSet Ps`. -/
theorem CornerMap.IsOrderly.isOrderly_induceRegularizationSet {C : CornerMap S}
    {Ps : Set (Set S)} (hPs : ∀ P ∈ Ps, C.IsProfile P) (hord : C.IsOrderly Ps) :
    C.regularization.IsOrderly (induceRegularizationSet Ps) := by
  refine CornerMap.isOrderly_iff_defined.mpr ?_
  rintro s t ⟨_, ⟨P, hPmem, rfl⟩, hsP, htP⟩ ⟨_, ⟨Q, hQmem, rfl⟩, hisQ, hitQ⟩
  have hP : C.IsProfile P := hPs P hPmem
  have hdef : C.Defined s.val t.val :=
    hord.defined ⟨P, hPmem, hsP, htP⟩ ⟨Q, hQmem, hisQ, hitQ⟩
  have hjP : C.join s.val t.val ∈ P := hP.join_mem hsP htP hdef
  by_cases hus : C.join s.val t.val = s.val
  · have hts : t ≤ s := ⟨hus ▸ C.le_join_right hdef, hP.ne_rev_of_mem htP hsP⟩
    exact C.regularization.defined_of_ge hts
  · by_cases hut : C.join s.val t.val = t.val
    · have hst : s ≤ t := ⟨hut ▸ C.le_join_left hdef, hP.ne_rev_of_mem hsP htP⟩
      exact C.regularization.defined_of_le hst
    · have hsu : s.val < C.join s.val t.val :=
        lt_of_le_of_ne (C.le_join_left hdef) (Ne.symm hus)
      have hess : IsEssential (C.join s.val t.val) := isEssential_iff.mpr
        (isEssential_raw_of_lt hsu s.not_isTrivial (hP.not_isCoTrivial hjP))
      refine ⟨hdef, hess, ?_, ?_⟩
      · rintro _ (rfl | rfl)
        · exact ⟨C.le_join_left hdef, hP.ne_rev_of_mem hsP hjP⟩
        · exact ⟨C.le_join_right hdef, hP.ne_rev_of_mem htP hjP⟩
      · intro p hp
        have hsp : s ≤ p := hp (.inl rfl)
        have htp : t ≤ p := hp (.inr rfl)
        have hjle : C.join s.val t.val ≤ p.val := C.join_le hdef hsp.1 htp.1
        exact ⟨hjle, ne_rev_of_lt_of_le_of_not_isTrivial hsu hjle s.not_isTrivial⟩

/-- Combined regularization theorem for separation systems with corner maps: for any family `Ps`
of profiles of `(S, C)`, `Regularization S` with `C.regularization` is a regular separation
system with corner map for which `induceRegularizationSet Ps` is a family of profiles, preserving
both orderliness and closedness. -/
theorem lem_regularization (C : CornerMap S) {Ps : Set (Set S)}
    (hPs : ∀ P ∈ Ps, C.IsProfile P) :
    SeparationOrder.IsRegular (Regularization S) ∧
      (∀ P' ∈ induceRegularizationSet Ps, C.regularization.IsProfile P') ∧
      (C.IsOrderly Ps → C.regularization.IsOrderly (induceRegularizationSet Ps)) ∧
      ((∀ P ∈ Ps, C.IsClosed P) →
        ∀ P' ∈ induceRegularizationSet Ps, C.regularization.IsClosed P') := by
  refine ⟨isRegular_regularization S, ?_,
    fun hord ↦ hord.isOrderly_induceRegularizationSet hPs, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact (hPs P hP).isProfile_induceRegularization
  · rintro hcl _ ⟨P, hP, rfl⟩
    exact (hcl P hP).isClosed_induceRegularization

/-! ### Reflection of Distinguishing Tree Sets and Maximal Separations -/

/-- Any tree set `T'` in `Regularization S` distinguishing `induceRegularizationSet Ps` projects
via `Regularization.val` to a tree set `Regularization.val '' T'` in `S` distinguishing `Ps`. -/
theorem lem_treeSet_in_regularization {C : CornerMap S} {Ps : Set (Set S)}
    (hPs : ∀ P ∈ Ps, C.IsProfile P) {T' : Set (Regularization S)} (hT' : IsTreeSet T')
    (hdist : DistinguishesAll T' (induceRegularizationSet Ps)) :
    IsTreeSet (Regularization.val '' T') ∧ DistinguishesAll (Regularization.val '' T') Ps := by
  refine ⟨Regularization.isTreeSet_image_val hT',
    distinguishesAll_iff.mpr fun P Q hP hQ hne ↦ ?_⟩
  have hne' : induceRegularization P ≠ induceRegularization Q :=
    (induceRegularization_eq_iff (hPs P hP) (hPs Q hQ)).not.mpr hne
  obtain ⟨t', ht', ht'dist⟩ :=
    (distinguishesAll_iff.mp hdist) ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩ hne'
  exact ⟨t'.val, ⟨t', ht', rfl⟩, (distinguishes_induceRegularization_iff t' P Q).mp ht'dist⟩

/-- If every element of `T' ⊆ Regularization S` distinguishes some pair of profiles in
`induceRegularizationSet Ps`, then every element of `Regularization.val '' T'` distinguishes some
pair of profiles in `Ps`. -/
theorem distinguishes_some_of_induceRegularizationSet {Ps : Set (Set S)}
    {T' : Set (Regularization S)}
    (hmin : ∀ t' ∈ T', ∃ P' ∈ induceRegularizationSet Ps,
      ∃ Q' ∈ induceRegularizationSet Ps, Distinguishes t' P' Q') :
    ∀ t ∈ Regularization.val '' T', ∃ P ∈ Ps, ∃ Q ∈ Ps, Distinguishes t P Q := by
  rintro _ ⟨t', ht', rfl⟩
  obtain ⟨_, ⟨P, hP, rfl⟩, _, ⟨Q, hQ, rfl⟩, hdist⟩ := hmin t' ht'
  exact ⟨P, hP, Q, hQ, (distinguishes_induceRegularization_iff t' P Q).mp hdist⟩

/-- For any profile `P` of `C` and subset `T' ⊆ Regularization S`, `Regularization.val` restricts
to an order isomorphism between `induceRegularization P ∩ T'` and `P ∩ Regularization.val '' T'`,
because `x.val ≠ rev y.val` holds automatically for any two elements of the profile `P`. -/
def induceRegularizationInterOrderIso {C : CornerMap S} {P : Set S} (hP : C.IsProfile P)
    (T' : Set (Regularization S)) :
    ↥(induceRegularization P ∩ T') ≃o ↥(P ∩ Regularization.val '' T') where
  toFun x := ⟨x.1.val, x.2.1, ⟨x.1, x.2.2, rfl⟩⟩
  invFun y :=
    let hy : IsEssential y.1 := by
      obtain ⟨x, _, hxy⟩ := y.2.2
      rw [← hxy]
      exact x.isEssential
    ⟨⟨y.1, hy⟩, y.2.1, by
      obtain ⟨x, hxT', hxy⟩ := y.2.2
      have hxeq : (⟨y.1, hy⟩ : Regularization S) = x := Regularization.ext hxy.symm
      rw [hxeq]
      exact hxT'⟩
  left_inv x := Subtype.ext (Regularization.ext rfl)
  right_inv y := Subtype.ext rfl
  map_rel_iff' {a b} :=
    ⟨fun hle ↦ ⟨hle, hP.ne_rev_of_mem a.2.1 b.2.1⟩, fun hle ↦ hle.1⟩

lemma induceRegularizationInterOrderIso_def {C : CornerMap S} {P : Set S} (hP : C.IsProfile P)
    (T' : Set (Regularization S)) (x : ↥(induceRegularization P ∩ T')) :
    (induceRegularizationInterOrderIso hP T' x : S) = x.1.val := by rfl

@[simp, grind =]
lemma coe_induceRegularizationInterOrderIso_apply {C : CornerMap S} {P : Set S}
    (hP : C.IsProfile P) (T' : Set (Regularization S))
    (x : ↥(induceRegularization P ∩ T')) :
    (induceRegularizationInterOrderIso hP T' x : S) = x.1.val := by rfl

@[simp, grind =]
lemma val_induceRegularizationInterOrderIso_symm_apply {C : CornerMap S} {P : Set S}
    (hP : C.IsProfile P) (T' : Set (Regularization S))
    (y : ↥(P ∩ Regularization.val '' T')) :
    ((induceRegularizationInterOrderIso hP T').symm y).1.val = y.1 := by rfl

/-- Maximality in `P ∩ Regularization.val '' T'` corresponds one-to-one with maximality in
`induceRegularization P ∩ T'` for any profile `P` of `C`. -/
theorem maximal_mem_inter_image_val_iff {C : CornerMap S} {P : Set S} (hP : C.IsProfile P)
    {T' : Set (Regularization S)} {x : Regularization S} :
    Maximal (· ∈ P ∩ Regularization.val '' T') x.val ↔
      Maximal (· ∈ induceRegularization P ∩ T') x := by
  have hmem_img : ∀ z : Regularization S, z.val ∈ Regularization.val '' T' ↔ z ∈ T' :=
    fun z ↦ Regularization.val_injective.mem_set_image
  refine ⟨fun ⟨⟨hxP, hxT⟩, hmax⟩ ↦ ⟨⟨hxP, (hmem_img x).mp hxT⟩, fun y ⟨hyP, hyT⟩ hxy ↦ ?_⟩,
    fun ⟨⟨hxP, hxT⟩, hmax⟩ ↦ ⟨⟨hxP, (hmem_img x).mpr hxT⟩, fun z ⟨hzP, hzT⟩ hxz ↦ ?_⟩⟩
  · exact ⟨hmax ⟨hyP, (hmem_img y).mpr hyT⟩ hxy.1, hP.ne_rev_of_mem hyP hxP⟩
  · obtain ⟨y, hyT, rfl⟩ := hzT
    exact (hmax ⟨hzP, hyT⟩ ⟨hxz, hP.ne_rev_of_mem hxP hzP⟩).1

/-- If every element of `induceRegularization P ∩ T'` lies below a maximal element in
`induceRegularization P ∩ T'`, then every element of `P ∩ Regularization.val '' T'` lies below a
maximal element in `P ∩ Regularization.val '' T'`. -/
theorem exists_le_maximal_inter_image_val {C : CornerMap S} {P : Set S} (hP : C.IsProfile P)
    {T' : Set (Regularization S)}
    (hmax : ∀ x ∈ induceRegularization P ∩ T',
      ∃ m, x ≤ m ∧ Maximal (· ∈ induceRegularization P ∩ T') m) :
    ∀ s ∈ P ∩ Regularization.val '' T',
      ∃ m, s ≤ m ∧ Maximal (· ∈ P ∩ Regularization.val '' T') m := by
  rintro _ ⟨hsP, x, hxT', rfl⟩
  obtain ⟨m, hxm, hm⟩ := hmax x ⟨hsP, hxT'⟩
  exact ⟨m.val, hxm.1, (maximal_mem_inter_image_val_iff hP).mpr hm⟩

/-- Summary theorem for Section 4 regularization: for any separation order `S` with corner map `C`
and family `Ps` of profiles of `C`, the regularization `(Regularization S, C.regularization)` is a
regular separation order with corner map and induced profile family `induceRegularizationSet Ps`
such that every tree set distinguishing `induceRegularizationSet Ps` projects via
`Regularization.val` to a tree set in `S` distinguishing `Ps`, while preserving both orderliness
and profile closedness. -/
theorem lem_regularization_summary (C : CornerMap S) {Ps : Set (Set S)}
    (hPs : ∀ P ∈ Ps, C.IsProfile P) :
    SeparationOrder.IsRegular (Regularization S) ∧
      (∀ P' ∈ induceRegularizationSet Ps, C.regularization.IsProfile P') ∧
      (∀ T' : Set (Regularization S),
        IsTreeSet T' → DistinguishesAll T' (induceRegularizationSet Ps) →
          IsTreeSet (Regularization.val '' T') ∧ DistinguishesAll (Regularization.val '' T') Ps) ∧
      (C.IsOrderly Ps → C.regularization.IsOrderly (induceRegularizationSet Ps)) ∧
      ((∀ P ∈ Ps, C.IsClosed P) →
        ∀ P' ∈ induceRegularizationSet Ps, C.regularization.IsClosed P') := by
  obtain ⟨hreg, hprof, hord, hcl⟩ := lem_regularization C hPs
  exact ⟨hreg, hprof, fun _ hT' hd ↦ lem_treeSet_in_regularization hPs hT' hd, hord, hcl⟩

end RegularizationLemmas

/-! ### Concrete Non-Regular Separation Order Benchmark -/

section ConcreteBenchmark

open scoped Combinatorics.SeparationOrder

/-- Principal closed profile `{A ⊆ Fin 3 | i ∉ A}` on the non-regular powerset separation order
`Set (Fin 3)`. -/
def finThreePrincipalClosedProfile (i : Fin 3) : Set (Set (Fin 3)) :=
  {A : Set (Fin 3) | i ∉ A}

lemma finThreePrincipalClosedProfile_def (i : Fin 3) :
    finThreePrincipalClosedProfile i = {A : Set (Fin 3) | i ∉ A} := by rfl

@[simp, grind =]
lemma mem_finThreePrincipalClosedProfile_iff {i : Fin 3} {A : Set (Fin 3)} :
    A ∈ finThreePrincipalClosedProfile i ↔ i ∉ A := by rfl

/-- Concrete non-vacuity verification on `Set (Fin 3)`: `Set (Fin 3)` is a non-regular separation
order (`∅` is trivial and small), yet `CornerMap.ofExistsIsLUB (Set (Fin 3))` is orderly with
respect to the distinct closed profiles `finThreePrincipalClosedProfile i`, and their
regularizations on `Regularization (Set (Fin 3))` remain distinct closed regular profiles. -/
theorem finThreePrincipalClosedProfile_spec :
    ¬ SeparationOrder.IsRegular (Set (Fin 3)) ∧
      (∀ i : Fin 3,
        (CornerMap.ofExistsIsLUB (Set (Fin 3))).IsClosed (finThreePrincipalClosedProfile i)) ∧
      (CornerMap.ofExistsIsLUB (Set (Fin 3))).IsOrderly
        (Set.range finThreePrincipalClosedProfile) ∧
      induceRegularization (finThreePrincipalClosedProfile 0) ≠
        induceRegularization (finThreePrincipalClosedProfile 1) := by
  have hcl : ∀ i : Fin 3,
      (CornerMap.ofExistsIsLUB (Set (Fin 3))).IsClosed (finThreePrincipalClosedProfile i) := by
    intro i
    have hO : IsOrientation Set.univ (finThreePrincipalClosedProfile i) := by
      refine ⟨Set.subset_univ _, fun A _ ↦ ?_⟩
      change (i ∉ A ∨ i ∉ Aᶜ) ∧ ¬ (i ∉ A ∧ i ∉ Aᶜ)
      by_cases hi : i ∈ A <;> simp [hi]
    have hcon : IsConsistentOrientation (finThreePrincipalClosedProfile i) := by
      intro A B hle _ hAi hBi
      change A ⊆ B at hle
      have hiA : i ∈ A := by
        change i ∉ Aᶜ at hAi
        exact Classical.not_not.mp hAi
      exact hBi (hle hiA)
    have hprof : (CornerMap.ofExistsIsLUB (Set (Fin 3))).IsProfile
        (finThreePrincipalClosedProfile i) := by
      refine CornerMap.isProfile_iff.mpr ⟨hO, hcon, fun A B hAi hBi _ ↦ ?_⟩
      have hj : (CornerMap.ofExistsIsLUB (Set (Fin 3))).join A B = A ∪ B :=
        CornerMap.join_ofExistsIsLUB_eq isLUB_pair
      rw [hj, mem_finThreePrincipalClosedProfile_iff]
      change ¬ i ∉ (A ∪ B)ᶜ
      intro hni
      exact hni fun hi ↦ hi.elim hAi hBi
    refine CornerMap.isClosed_iff.mpr ⟨hprof, fun D hDP _ _ ↦ ⟨⋃₀ D, ?_,
      ⟨fun _ hA ↦ Set.subset_sUnion_of_mem hA, fun _ hB ↦ Set.sUnion_subset hB⟩⟩⟩
    rw [mem_finThreePrincipalClosedProfile_iff, Set.mem_sUnion]
    rintro ⟨A, hAD, hiA⟩
    exact hDP hAD hiA
  refine ⟨fun hreg ↦ hreg.not_isSmall (∅ : Set (Fin 3)) ((isSmall_set_iff ∅).mpr rfl),
    hcl, CornerMap.isOrderly_iff.mpr ?_, ?_⟩
  · intro A B _ _
    exact ⟨CornerMap.defined_ofExistsIsLUB_iff.mpr ⟨A ∪ B, isLUB_pair⟩,
      CornerMap.defined_ofExistsIsLUB_iff.mpr ⟨rev A ∪ rev B, isLUB_pair⟩⟩
  · rw [ne_eq, induceRegularization_eq_iff (hcl 0).isProfile (hcl 1).isProfile]
    intro heq
    have hmem : ({(1 : Fin 3)} : Set (Fin 3)) ∈ finThreePrincipalClosedProfile 0 := by simp
    rw [heq] at hmem
    simp at hmem

end ConcreteBenchmark

end Papers.arxiv_2309_06954
