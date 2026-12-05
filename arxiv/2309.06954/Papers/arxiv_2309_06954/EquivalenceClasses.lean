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

public import PaperLib.Combinatorics.SeparationSystem.SubmodularUniverse
public import Papers.arxiv_2309_06954.CornerMap
import Mathlib.Order.Zorn

/-!
# Equivalence Classes of Separations and Good Separating Tree Sets

Under standard Lean axioms, this module formalizes the subsystem corner-map bridges, profile map
`f_P`, weak submodularity, and good separating tree set (`T(S, P)`) of Section 3 and Section 4
(`limitclosedprofiles.tex`, L232--233, L249--250) of Ann-Kathrin Elm and Hendrik Heine,
*Limit-closed Profiles*, `arXiv:2309.06954` (`v1`).

## Main declarations

* `Papers.arxiv_2309_06954.CornerMap.ofSubsep`, `subsepPull`, `subsepPush`,
  `IsUniverseOrderly`: induced corner map on a subsystem `S ⊆ U` and bridge lemmas
  (`limitclosedprofiles.tex`, L232--233, L249--250).
* `Papers.arxiv_2309_06954.profileMap`, `profileMapHom`, `lem_maphom`: homomorphism
  `f_P : S → Set ↥Ps` respecting defined joins and meets.
* `Papers.arxiv_2309_06954.CornerMap.IsWeaklySubmodular`, `prop_leqequiv`: weak
  submodularity and comparison of equivalence classes.
* `Papers.arxiv_2309_06954.Separates`, `goodTreeSet`, `lem_separated_by_good_seps`: good
  tree set `T(S, Ps)` separating distinct closed regular profiles.
* `Papers.arxiv_2309_06954.subsepPullEquiv`, `subsepSetIso`, `profileMapSubsep`,
  `lem_maphom_universe`, `IsUniverseWeaklySubmodular`, `prop_leqequiv_universe`,
  `goodTreeSetUniverse`, `lem_separated_by_good_seps_universe`: universe-subsystem versions of
  Section 3 equivalence-class and good-separation results.

## Source correspondence

Corresponds to the first half of Section 3 and the subsystem
corner-map material of Section 4 in `limitclosedprofiles.tex`
(`arXiv:2309.06954v1`):
* Subsystem corner maps and profile bridges (`limitclosedprofiles.tex`, L232--233, L249--250):
  `Papers.arxiv_2309_06954.CornerMap.ofSubsep`, `Papers.arxiv_2309_06954.subsepPull`,
  `Papers.arxiv_2309_06954.subsepPush`, `Papers.arxiv_2309_06954.isProfile_ofSubsep_iff`,
  `Papers.arxiv_2309_06954.isClosed_ofSubsep_of_isClosedProfile`,
  `Papers.arxiv_2309_06954.IsUniverseOrderly`,
  `Papers.arxiv_2309_06954.isOrderly_ofSubsep_iff`.
* `f_P` and Lemma `\label{maphom}` (`limitclosedprofiles.tex`, L145--153):
  `Papers.arxiv_2309_06954.profileMap`, `Papers.arxiv_2309_06954.profileMapHom`,
  `Papers.arxiv_2309_06954.lem_maphom`, `Papers.arxiv_2309_06954.profileMapSubsep`,
  `Papers.arxiv_2309_06954.lem_maphom_universe`.
* Weak submodularity and Proposition `\label{leqequiv}` (`limitclosedprofiles.tex`, L155--162):
  `Papers.arxiv_2309_06954.CornerMap.IsWeaklySubmodular`,
  `Papers.arxiv_2309_06954.prop_leqequiv`,
  `Papers.arxiv_2309_06954.IsUniverseWeaklySubmodular`,
  `Papers.arxiv_2309_06954.prop_leqequiv_universe`.
* `Separates`, `T(S, P)`, and Lemma `\label{separatedbygoodseps}` (`limitclosedprofiles.tex`,
  L166--179): `Papers.arxiv_2309_06954.Separates`,
  `Papers.arxiv_2309_06954.goodTreeSet`,
  `Papers.arxiv_2309_06954.isRegularTreeSet_goodTreeSet`,
  `Papers.arxiv_2309_06954.lem_separated_by_good_seps`,
  `Papers.arxiv_2309_06954.goodTreeSetUniverse`,
  `Papers.arxiv_2309_06954.lem_separated_by_good_seps_universe`.

## Formalization Notes

* In the proof of `\label{leqequiv}` (`limitclosedprofiles.tex`, L161), the indices for
  `f_P^{-1}(A)` and `f_P^{-1}(B)` are swapped in the text: since `A ⊆ B`, `A ∩ B = A` gives
  `a ∧ b ∈ f_P^{-1}(A)` with `a ∧ b ≤ b`, and `A ∪ B = B` gives `a ∨ b ∈ f_P^{-1}(B)` with
  `a ≤ a ∨ b`. The statement `\label{leqequiv}` holds verbatim.
-/

public section

namespace Papers.arxiv_2309_06954

open Combinatorics Combinatorics.SeparationOrder
open scoped Combinatorics.SeparationOrder

private lemma exists_notMem_of_ne_univ {α : Type*} {A : Set α} (h : A ≠ Set.univ) :
    ∃ x, x ∉ A := by
  by_contra! hall
  exact h (Set.eq_univ_iff_forall.mpr hall)

private lemma ne_univ_of_notMem {α : Type*} {A : Set α} {x : α} (hx : x ∉ A) : A ≠ Set.univ :=
  fun heq ↦ hx (heq ▸ Set.mem_univ x)

private lemma compl_ne_empty_of_ne_univ {α : Type*} {A : Set α} (h : A ≠ Set.univ) : Aᶜ ≠ ∅ :=
  fun hc ↦ h (compl_compl A ▸ hc ▸ Set.compl_empty)

private lemma compl_ne_univ_of_ne_empty {α : Type*} {A : Set α} (h : A ≠ ∅) : Aᶜ ≠ Set.univ :=
  fun hc ↦ h (compl_compl A ▸ hc ▸ Set.compl_univ)

/-! ### Part 1: Universe Subsystems, Induced Corner Maps, and Bridges -/

section SubsepCornerMap

variable {U : Type*} [SeparationLattice U]

/-- Induced corner map on an involution-closed subsystem `S : Subsep U` of a separation lattice
`U` (`limitclosedprofiles.tex`, Example 1): `s ∨ t` is defined whenever `(s : U) ⊔ (t : U)`
belongs to `S`. -/
noncomputable def CornerMap.ofSubsep (S : Subsep U) : CornerMap S where
  Defined s t := (s : U) ⊔ (t : U) ∈ S
  join s t := by
    classical exact if h : (s : U) ⊔ (t : U) ∈ S then ⟨(s : U) ⊔ (t : U), h⟩ else s
  defined_of_le s t h := by
    have hle : (s : U) ≤ (t : U) := h
    rw [sup_of_le_right hle]
    exact t.2
  defined_symm s t h := by rwa [sup_comm]
  isLUB_join s t h := by
    split_ifs
    refine ⟨?_, fun u hu ↦ sup_le (hu (.inl rfl)) (hu (.inr rfl))⟩
    rintro _ (rfl | rfl)
    · exact le_sup_left
    · exact le_sup_right

lemma CornerMap.defined_ofSubsep_def (S : Subsep U) (s t : S) :
    (CornerMap.ofSubsep S).Defined s t ↔ (s : U) ⊔ (t : U) ∈ S := by rfl

@[simp, grind =]
lemma CornerMap.defined_ofSubsep_iff {S : Subsep U} {s t : S} :
    (CornerMap.ofSubsep S).Defined s t ↔ (s : U) ⊔ (t : U) ∈ S := by rfl

/-- When `(CornerMap.ofSubsep S).Defined s t` holds, the corner join coerces to
`(s : U) ⊔ (t : U)` in `U`. -/
theorem CornerMap.coe_join_ofSubsep {S : Subsep U} {s t : S}
    (h : (CornerMap.ofSubsep S).Defined s t) :
    ((CornerMap.ofSubsep S).join s t : U) = (s : U) ⊔ (t : U) := by
  have hlub : IsLUB ({s, t} : Set S) ⟨(s : U) ⊔ (t : U), h⟩ :=
    ⟨by rintro _ (rfl | rfl); exacts [le_sup_left, le_sup_right],
      fun u hu ↦ sup_le (hu (.inl rfl)) (hu (.inr rfl))⟩
  exact congrArg Subtype.val (((CornerMap.ofSubsep S).isLUB_join h).unique hlub)

/-- Dual meets in `CornerMap.ofSubsep S` are defined precisely when `(s : U) ⊓ (t : U) ∈ S`. -/
theorem CornerMap.meetDefined_ofSubsep_iff {S : Subsep U} {s t : S} :
    (CornerMap.ofSubsep S).MeetDefined s t ↔ (s : U) ⊓ (t : U) ∈ S := by
  rw [CornerMap.meetDefined_iff, CornerMap.defined_ofSubsep_iff, Subsep.coe_rev, Subsep.coe_rev,
    ← SeparationLattice.rev_inf, S.rev_mem_iff]

/-- When `(CornerMap.ofSubsep S).MeetDefined s t` holds, the dual meet coerces to
`(s : U) ⊓ (t : U)` in `U`. -/
theorem CornerMap.coe_meet_ofSubsep {S : Subsep U} {s t : S}
    (h : (CornerMap.ofSubsep S).MeetDefined s t) :
    ((CornerMap.ofSubsep S).meet s t : U) = (s : U) ⊓ (t : U) := by
  rw [CornerMap.meet_def, Subsep.coe_rev,
    CornerMap.coe_join_ofSubsep (CornerMap.meetDefined_iff.mp h), Subsep.coe_rev, Subsep.coe_rev,
    SeparationLattice.rev_sup, rev_rev, rev_rev]

/-- Pullback of a subset `P : Set U` along the subtype inclusion `S → U`. -/
def subsepPull (S : Subsep U) (P : Set U) : Set S := Subtype.val ⁻¹' P

lemma subsepPull_def (S : Subsep U) (P : Set U) : subsepPull S P = Subtype.val ⁻¹' P := by rfl

@[simp, grind =]
lemma mem_subsepPull_iff {S : Subsep U} {P : Set U} {x : S} :
    x ∈ subsepPull S P ↔ (x : U) ∈ P := by rfl

/-- Pushforward of a subset `Q : Set S` along the subtype inclusion `S → U`. -/
def subsepPush (S : Subsep U) (Q : Set S) : Set U := Subtype.val '' Q

lemma subsepPush_def (S : Subsep U) (Q : Set S) : subsepPush S Q = Subtype.val '' Q := by rfl

@[simp, grind =]
lemma mem_subsepPush_iff {S : Subsep U} {Q : Set S} {s : U} :
    s ∈ subsepPush S Q ↔ ∃ x ∈ Q, (x : U) = s := by rfl

theorem subsepPush_subset (S : Subsep U) (Q : Set S) : subsepPush S Q ⊆ (S : Set U) := by
  rintro _ ⟨x, _, rfl⟩
  exact x.2

@[simp]
lemma subsepPull_subsepPush (S : Subsep U) (Q : Set S) :
    subsepPull S (subsepPush S Q) = Q := by
  ext x
  simp

/-- Pushing forward the pullback of `P ⊆ S` recovers `P`. -/
theorem subsepPush_subsepPull {S : Subsep U} {P : Set U} (hPS : P ⊆ S) :
    subsepPush S (subsepPull S P) = P := by
  ext s
  exact ⟨fun ⟨_, hx, hxs⟩ ↦ hxs ▸ hx, fun hs ↦ ⟨⟨s, hPS hs⟩, hs, rfl⟩⟩

theorem subsepPull_eq_iff {S : Subsep U} {P Q : Set U} (hP : P ⊆ S) (hQ : Q ⊆ S) :
    subsepPull S P = subsepPull S Q ↔ P = Q :=
  ⟨fun h ↦ by rw [← subsepPush_subsepPull hP, ← subsepPush_subsepPull hQ, h], fun h ↦ h ▸ rfl⟩

private lemma isSmall_subsep_iff (S : Subsep U) (x : S) : IsSmall x ↔ IsSmall (x : U) := by
  rw [isSmall_iff, isSmall_iff, ← Subtype.coe_le_coe, Subsep.coe_rev]

private lemma isCoSmall_subsep_iff (S : Subsep U) (x : S) : IsCoSmall x ↔ IsCoSmall (x : U) := by
  rw [isCoSmall_iff, isCoSmall_iff, ← Subtype.coe_le_coe, Subsep.coe_rev]

private lemma isNestedPair_subsep_iff (S : Subsep U) (x y : S) :
    IsNestedPair x y ↔ IsNestedPair (x : U) (y : U) := by
  rw [isNestedPair_iff, isNestedPair_iff]
  rfl

/-- Regularity of `S : Subsep U` is equivalent to having no small elements in `(S : Set U)`. -/
theorem isRegular_subsep_iff (S : Subsep U) :
    SeparationOrder.IsRegular S ↔ ∀ ⦃s : U⦄, s ∈ S → ¬ IsSmall s := by
  rw [SeparationOrder.isRegular_iff]
  exact ⟨fun h s hs hsm ↦ h ⟨s, hs⟩ (isSmall_iff.mp ((isSmall_subsep_iff S ⟨s, hs⟩).mpr hsm)),
    fun h x hle ↦ h x.2 ((isSmall_subsep_iff S x).mp (isSmall_iff.mpr hle))⟩

/-- Orientations of `(S : Set U)` correspond via `subsepPull S` to orientations of
`Set.univ : Set S`. -/
theorem isOrientation_subsepPull_iff (S : Subsep U) {P : Set U} (hPS : P ⊆ S) :
    IsOrientation Set.univ (subsepPull S P) ↔ IsOrientation (S : Set U) P := by
  rw [isOrientation_def, isOrientation_def]
  refine ⟨fun ⟨_, hor⟩ ↦ ⟨hPS, fun s hs ↦ ?_⟩, fun ⟨_, hor⟩ ↦ ⟨Set.subset_univ _, fun x _ ↦ ?_⟩⟩
  · simpa [Subsep.coe_rev] using hor (Set.mem_univ ⟨s, hs⟩)
  · simpa [Subsep.coe_rev] using hor x.2

/-- Consistent orientations of `P ⊆ S` correspond via `subsepPull S` to consistent subsets
in `S`. -/
theorem isConsistentOrientation_subsepPull_iff (S : Subsep U) {P : Set U} (hPS : P ⊆ S) :
    IsConsistentOrientation (subsepPull S P) ↔ IsConsistentOrientation P := by
  rw [isConsistentOrientation_def, isConsistentOrientation_def]
  refine ⟨fun h r s hle hne hr hs ↦ ?_, fun h x y hle hne hx hy ↦ ?_⟩
  · have hrS : r ∈ S := by
      simpa only [rev_rev] using S.rev_mem (hPS hr)
    have hsS : s ∈ S := hPS hs
    refine h (show (⟨r, hrS⟩ : S) ≤ ⟨s, hsS⟩ from hle) (fun hun ↦ hne ?_)
      (by simpa [Subsep.coe_rev] using hr) hs
    rcases unoriented_eq_iff.mp hun with heq | heq
    · exact unoriented_eq_iff.mpr (.inl (congrArg Subtype.val heq))
    · exact unoriented_eq_iff.mpr
        (.inr (by simpa [Subsep.coe_rev] using congrArg Subtype.val heq))
  · refine h hle (fun hun ↦ hne ?_) (by simpa [Subsep.coe_rev] using hx) hy
    rcases unoriented_eq_iff.mp hun with heq | heq
    · exact unoriented_eq_iff.mpr (.inl (Subtype.ext heq))
    · exact unoriented_eq_iff.mpr (.inr (Subtype.ext (by simpa [Subsep.coe_rev] using heq)))

/-- Pullback along `S → U` identifies profiles of `(S : Set U)` with profiles of
`CornerMap.ofSubsep S` (`limitclosedprofiles.tex`, L249). -/
theorem isProfile_ofSubsep_iff (S : Subsep U) {P : Set U} (hPS : P ⊆ S) :
    (CornerMap.ofSubsep S).IsProfile (subsepPull S P) ↔
      SeparationLattice.IsProfile (S : Set U) P := by
  rw [CornerMap.isProfile_iff, SeparationLattice.isProfile_iff,
    isOrientation_subsepPull_iff S hPS, isConsistentOrientation_subsepPull_iff S hPS]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h s t hs ht hrev ↦ ?_, fun h x y hx hy hdef hrev ↦ ?_⟩
  · by_cases hsup : s ⊔ t ∈ S
    · have hdef : (CornerMap.ofSubsep S).Defined ⟨s, hPS hs⟩ ⟨t, hPS ht⟩ :=
        CornerMap.defined_ofSubsep_iff.mpr hsup
      have hbad := h (by exact hs) (by exact ht) hdef
      rw [mem_subsepPull_iff, Subsep.coe_rev, CornerMap.coe_join_ofSubsep hdef] at hbad
      exact hbad hrev
    · exact hsup (S.rev_mem_iff.mp (hPS hrev))
  · rw [mem_subsepPull_iff, Subsep.coe_rev, CornerMap.coe_join_ofSubsep hdef] at hrev
    exact h hx hy hrev

/-- Pullback along `S → U` identifies regular profiles of `(S : Set U)` with regular profiles of
`CornerMap.ofSubsep S`. -/
theorem isRegularProfile_ofSubsep_iff (S : Subsep U) {P : Set U} (hPS : P ⊆ S) :
    (CornerMap.ofSubsep S).IsRegularProfile (subsepPull S P) ↔
      SeparationLattice.IsRegularProfile (S : Set U) P := by
  rw [CornerMap.isRegularProfile_iff, SeparationLattice.isRegularProfile_iff,
    isProfile_ofSubsep_iff S hPS]
  exact and_congr_right fun _ ↦
    ⟨fun h s hs hcs ↦
      h (mem_subsepPull_iff.mpr hs) ((isCoSmall_subsep_iff S ⟨s, hPS hs⟩).mpr hcs),
      fun h x hx hcx ↦ h hx ((isCoSmall_subsep_iff S x).mp hcx)⟩

/-- Every profile of `S ⊆ U` closed in `U` is also closed in `S` with `CornerMap.ofSubsep S`
(`limitclosedprofiles.tex`, L249). -/
theorem isClosed_ofSubsep_of_isClosedProfile (S : Subsep U) {P : Set U}
    (hP : SeparationLattice.IsClosedProfile (S : Set U) P) :
    (CornerMap.ofSubsep S).IsClosed (subsepPull S P) := by
  have hPS : P ⊆ S := hP.isProfile.subset
  refine CornerMap.isClosed_iff.mpr
    ⟨(isProfile_ofSubsep_iff S hPS).mpr hP.isProfile, fun D hDP hDne hDchain ↦ ?_⟩
  have hD'P : Subtype.val '' D ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    exact hDP hx
  have hD'chain : IsChain (· ≤ ·) (Subtype.val '' D) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact hDchain hx hy fun heq ↦ hne (congrArg Subtype.val heq)
  obtain ⟨s, hsP, hslub⟩ := hP.exists_isLUB hD'P (hDne.image Subtype.val) hD'chain
  exact ⟨⟨s, hPS hsP⟩, hsP, fun x hx ↦ hslub.1 ⟨x, hx, rfl⟩,
    fun b hb ↦ hslub.2 (by rintro _ ⟨x, hx, rfl⟩; exact hb hx)⟩

/-- A subsystem `S ⊆ U` of a separation lattice is *orderly* with respect to `Ps : Set (Set U)`
if whenever some `P ∈ Ps` contains `s, t ∈ S` and some `Q ∈ Ps` contains `rev s, rev t`, both
`s ⊔ t` and `s ⊓ t` belong to `S` (`limitclosedprofiles.tex`, L171). -/
def IsUniverseOrderly (S : Set U) (Ps : Set (Set U)) : Prop :=
  ∀ ⦃s t : U⦄, s ∈ S → t ∈ S →
    (∃ P ∈ Ps, s ∈ P ∧ t ∈ P) → (∃ Q ∈ Ps, rev s ∈ Q ∧ rev t ∈ Q) →
    s ⊔ t ∈ S ∧ s ⊓ t ∈ S

lemma isUniverseOrderly_def (S : Set U) (Ps : Set (Set U)) :
    IsUniverseOrderly S Ps ↔ ∀ ⦃s t : U⦄, s ∈ S → t ∈ S →
      (∃ P ∈ Ps, s ∈ P ∧ t ∈ P) → (∃ Q ∈ Ps, rev s ∈ Q ∧ rev t ∈ Q) →
      s ⊔ t ∈ S ∧ s ⊓ t ∈ S := by rfl

@[simp, grind =]
lemma isUniverseOrderly_iff {S : Set U} {Ps : Set (Set U)} :
    IsUniverseOrderly S Ps ↔ ∀ ⦃s t : U⦄, s ∈ S → t ∈ S →
      (∃ P ∈ Ps, s ∈ P ∧ t ∈ P) → (∃ Q ∈ Ps, rev s ∈ Q ∧ rev t ∈ Q) →
      s ⊔ t ∈ S ∧ s ⊓ t ∈ S := by rfl

/-- `CornerMap.ofSubsep S` is orderly with respect to `subsepPull S '' Ps` iff `(S : Set U)` is
universe-orderly with respect to `Ps` (`limitclosedprofiles.tex`, L250). -/
theorem isOrderly_ofSubsep_iff (S : Subsep U) (Ps : Set (Set U)) :
    (CornerMap.ofSubsep S).IsOrderly (subsepPull S '' Ps) ↔
      IsUniverseOrderly (S : Set U) Ps := by
  rw [CornerMap.isOrderly_iff, isUniverseOrderly_iff]
  constructor
  · intro h s t hs ht ⟨P, hP, hsP, htP⟩ ⟨Q, hQ, hisQ, hitQ⟩
    have hres := h (s := ⟨s, hs⟩) (t := ⟨t, ht⟩) ⟨subsepPull S P, ⟨P, hP, rfl⟩, hsP, htP⟩
      ⟨subsepPull S Q, ⟨Q, hQ, rfl⟩,
        by rwa [mem_subsepPull_iff, Subsep.coe_rev], by rwa [mem_subsepPull_iff, Subsep.coe_rev]⟩
    exact ⟨CornerMap.defined_ofSubsep_iff.mp hres.1,
      CornerMap.meetDefined_ofSubsep_iff.mp (CornerMap.meetDefined_iff.mpr hres.2)⟩
  · rintro h s t ⟨_, ⟨P, hP, rfl⟩, hsP, htP⟩ ⟨_, ⟨Q, hQ, rfl⟩, hisQ, hitQ⟩
    rw [mem_subsepPull_iff, Subsep.coe_rev] at hisQ hitQ
    have hres := h s.2 t.2 ⟨P, hP, hsP, htP⟩ ⟨Q, hQ, hisQ, hitQ⟩
    exact ⟨CornerMap.defined_ofSubsep_iff.mpr hres.1,
      CornerMap.meetDefined_iff.mp (CornerMap.meetDefined_ofSubsep_iff.mpr hres.2)⟩

/-- Separation `s : S` distinguishes `subsepPull S P` and `subsepPull S Q` in `S` iff
`(s : U)` distinguishes `P` and `Q` in `U`. -/
theorem distinguishes_subsepPull_iff (S : Subsep U) (P Q : Set U) (s : S) :
    Distinguishes s (subsepPull S P) (subsepPull S Q) ↔
      SeparationLattice.Distinguishes (s : U) P Q := by
  rw [distinguishes_iff, SeparationLattice.distinguishes_iff]
  simp only [mem_subsepPull_iff, Subsep.coe_rev, isDegenerate_iff, Subtype.ext_iff]

/-- A subset `T' : Set S` is a regular tree set in `S` iff `subsepPush S T'` is one in `U`. -/
theorem isRegularTreeSet_subsepPush_iff (S : Subsep U) (T' : Set S) :
    IsRegularTreeSet (subsepPush S T') ↔ IsRegularTreeSet T' := by
  rw [isRegularTreeSet_iff, isRegularTreeSet_iff]
  refine ⟨fun ⟨hinv, hnest, hreg⟩ ↦ ⟨?_, isNested_iff.mpr ?_, ?_⟩,
    fun ⟨hinv, hnest, hreg⟩ ↦ ⟨?_, isNested_iff.mpr ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := hinv.rev_mem ⟨x, hx, rfl⟩
    exact (Subtype.ext (by simpa [Subsep.coe_rev] using hyx) : y = rev x) ▸ hy
  · intro x y hx hy
    exact (isNestedPair_subsep_iff S x y).mpr (isNested_iff.mp hnest ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
  · intro x hx
    have h := hreg ⟨x, hx, rfl⟩
    rwa [← isSmall_subsep_iff S x, ← isCoSmall_subsep_iff S x] at h
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨rev x, hinv.rev_mem hx, Subsep.coe_rev S x⟩
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact (isNestedPair_subsep_iff S x y).mp (isNested_iff.mp hnest hx hy)
  · rintro _ ⟨x, hx, rfl⟩
    have h := hreg hx
    rwa [isSmall_subsep_iff S x, isCoSmall_subsep_iff S x] at h

/-- Every regular tree set in `S` pushes forward to a tree set in `U`. -/
theorem isTreeSet_subsepPush_of_isRegularTreeSet {S : Subsep U} {T' : Set S}
    (hT' : IsRegularTreeSet T') : IsTreeSet (subsepPush S T') :=
  ((isRegularTreeSet_subsepPush_iff S T').mpr hT').isTreeSet

end SubsepCornerMap

/-! ### Part 2: Equivalence Classes, Good Tree Sets, and Section 3 Bridges -/

section MapHomAndWeakSubmod

variable {S : Type*} [SeparationOrder S]

/-- The map `f_P : S → Set ↥Ps` sending `s` to `{P ∈ Ps | rev s ∈ P}`
(`limitclosedprofiles.tex`, L145). -/
def profileMap (Ps : Set (Set S)) (s : S) : Set ↥Ps := {P : ↥Ps | rev s ∈ (P : Set S)}

lemma profileMap_def (Ps : Set (Set S)) (s : S) :
    profileMap Ps s = {P : ↥Ps | rev s ∈ (P : Set S)} := by rfl

@[simp, grind =]
lemma mem_profileMap_iff {Ps : Set (Set S)} {s : S} {P : ↥Ps} :
    P ∈ profileMap Ps s ↔ rev s ∈ (P : Set S) := by rfl

/-- Whenever every `P ∈ Ps` is an orientation of `S`, `profileMap Ps` commutes with `rev`. -/
theorem profileMap_rev {Ps : Set (Set S)} (hP : ∀ P ∈ Ps, IsOrientation Set.univ P) (s : S) :
    profileMap Ps (rev s) = (profileMap Ps s)ᶜ := by
  ext P
  rw [Set.mem_compl_iff, mem_profileMap_iff, mem_profileMap_iff, rev_rev,
    (hP P.1 P.2).rev_mem_iff (Set.mem_univ s), not_not]

/-- Whenever `Ps` consists of regular profiles of `C`, `profileMap Ps` is monotone. -/
theorem profileMap_mono (C : CornerMap S) {Ps : Set (Set S)}
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) : Monotone (profileMap Ps) :=
  fun _ _ hst P hsP ↦ (hreg P.1 P.2).mem_of_le hsP (antitone_rev hst)

/-- The map `f_P : S → Set ↥Ps` bundled as a separation-order homomorphism
(`limitclosedprofiles.tex`). -/
def profileMapHom (C : CornerMap S) (Ps : Set (Set S))
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) : SeparationOrder.Hom S (Set ↥Ps) where
  toFun := profileMap Ps
  map_rev' s := by
    rw [SeparationOrder.rev_ofBooleanAlgebra]
    exact profileMap_rev (fun P hP ↦ (hreg P hP).isProfile.isOrientation) s
  monotone' := profileMap_mono C hreg

lemma profileMapHom_def (C : CornerMap S) (Ps : Set (Set S))
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) : ⇑(profileMapHom C Ps hreg) = profileMap Ps := by
  rfl

@[simp, grind =]
lemma profileMapHom_apply (C : CornerMap S) (Ps : Set (Set S))
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) (s : S) :
    profileMapHom C Ps hreg s = profileMap Ps s := by rfl

/-- `profileMap Ps` turns defined corner joins `C.join s t` into unions
`profileMap Ps s ∪ profileMap Ps t` (`limitclosedprofiles.tex`). -/
theorem profileMap_join {C : CornerMap S} {Ps : Set (Set S)}
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) {s t : S} (hdef : C.Defined s t) :
    profileMap Ps (C.join s t) = profileMap Ps s ∪ profileMap Ps t := by
  ext P
  have hP := hreg P.1 P.2
  simp only [mem_profileMap_iff, Set.mem_union]
  rw [hP.isProfile.rev_mem_iff, hP.isProfile.rev_mem_iff, hP.isProfile.rev_mem_iff,
    hP.join_mem_iff hdef]
  tauto

/-- `profileMap Ps` turns defined dual meets `C.meet s t` into intersections
`profileMap Ps s ∩ profileMap Ps t` (`limitclosedprofiles.tex`). -/
theorem profileMap_meet {C : CornerMap S} {Ps : Set (Set S)}
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) {s t : S} (hdef : C.MeetDefined s t) :
    profileMap Ps (C.meet s t) = profileMap Ps s ∩ profileMap Ps t := by
  have hO : ∀ P ∈ Ps, IsOrientation Set.univ P := fun P hP ↦ (hreg P hP).isProfile.isOrientation
  rw [CornerMap.meet_def, profileMap_rev hO,
    profileMap_join hreg (CornerMap.meetDefined_iff.mp hdef),
    profileMap_rev hO, profileMap_rev hO, Set.compl_union, compl_compl, compl_compl]

/-- Combined Lemma `\label{maphom}` (`limitclosedprofiles.tex`, L147--153): `profileMap Ps` is a
separation-order homomorphism preserving all defined corner joins `∨` and dual meets `∧`. -/
theorem lem_maphom (C : CornerMap S) (Ps : Set (Set S))
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) :
    (∀ s : S, profileMapHom C Ps hreg (rev s) = rev (profileMapHom C Ps hreg s)) ∧
      Monotone (profileMapHom C Ps hreg) ∧
      (∀ ⦃s t : S⦄, C.Defined s t →
        profileMapHom C Ps hreg (C.join s t) =
          profileMapHom C Ps hreg s ∪ profileMapHom C Ps hreg t) ∧
      (∀ ⦃s t : S⦄, C.MeetDefined s t →
        profileMapHom C Ps hreg (C.meet s t) =
          profileMapHom C Ps hreg s ∩ profileMapHom C Ps hreg t) :=
  ⟨fun s ↦ (profileMapHom C Ps hreg).map_rev s, (profileMapHom C Ps hreg).monotone,
    fun _ _ h ↦ profileMap_join hreg h, fun _ _ h ↦ profileMap_meet hreg h⟩

/-- A corner map `C` is *weakly `Ps`-submodular* if whenever `profileMap Ps s ⊆ profileMap Ps t`,
at least one of `C.Defined s t` and `C.MeetDefined s t` holds (`limitclosedprofiles.tex`,
L155). -/
def CornerMap.IsWeaklySubmodular (C : CornerMap S) (Ps : Set (Set S)) : Prop :=
  ∀ ⦃s t : S⦄, profileMap Ps s ⊆ profileMap Ps t → C.Defined s t ∨ C.MeetDefined s t

lemma CornerMap.isWeaklySubmodular_def (C : CornerMap S) (Ps : Set (Set S)) :
    C.IsWeaklySubmodular Ps ↔ ∀ ⦃s t : S⦄,
      profileMap Ps s ⊆ profileMap Ps t → C.Defined s t ∨ C.MeetDefined s t := by rfl

@[simp, grind =]
lemma CornerMap.isWeaklySubmodular_iff {C : CornerMap S} {Ps : Set (Set S)} :
    C.IsWeaklySubmodular Ps ↔ ∀ ⦃s t : S⦄,
      profileMap Ps s ⊆ profileMap Ps t → C.Defined s t ∨ C.MeetDefined s t := by rfl

/-- Every structurally submodular subsystem `S` gives a weakly submodular corner map. -/
theorem isWeaklySubmodular_of_isStructurallySubmodular {U : Type*} [SeparationLattice U]
    (S : Subsep U) (hsub : IsStructurallySubmodular (S : Set U)) (Ps : Set (Set S)) :
    (CornerMap.ofSubsep S).IsWeaklySubmodular Ps :=
  CornerMap.isWeaklySubmodular_iff.mpr fun s t _ ↦
    (isStructurallySubmodular_def _ |>.mp hsub s.2 t.2).elim
      (fun h ↦ .inr (CornerMap.meetDefined_ofSubsep_iff.mpr h))
      (fun h ↦ .inl (CornerMap.defined_ofSubsep_iff.mpr h))

/-- Proposition `\label{leqequiv}` (`limitclosedprofiles.tex`, L156--162): under weak
`Ps`-submodularity, `A ⊆ B` holds in the image of `profileMap Ps` iff there exist
representatives `a ∈ f_P⁻¹(A)` and `b ∈ f_P⁻¹(B)` with `a ≤ b`. -/
theorem prop_leqequiv (C : CornerMap S) {Ps : Set (Set S)}
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) (hw : C.IsWeaklySubmodular Ps)
    {A B : Set ↥Ps} (hA : A ∈ Set.range (profileMap Ps))
    (hB : B ∈ Set.range (profileMap Ps)) :
    A ⊆ B ↔ ∃ a ∈ profileMap Ps ⁻¹' {A}, ∃ b ∈ profileMap Ps ⁻¹' {B}, a ≤ b := by
  refine ⟨fun hAB ↦ ?_, fun ⟨a, ha, b, hb, hab⟩ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hA
    obtain ⟨b, rfl⟩ := hB
    rcases CornerMap.isWeaklySubmodular_iff.mp hw hAB with hdef | hmdef
    · refine ⟨a, rfl, C.join a b, ?_, C.le_join_left hdef⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff, profileMap_join hreg hdef]
      exact Set.union_eq_self_of_subset_left hAB
    · refine ⟨C.meet a b, ?_, b, rfl, C.meet_le_right hmdef⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff, profileMap_meet hreg hmdef]
      exact Set.inter_eq_self_of_subset_left hAB
  · rw [Set.mem_preimage, Set.mem_singleton_iff] at ha hb
    rw [← ha, ← hb]
    exact profileMap_mono C hreg hab

end MapHomAndWeakSubmod

section SeparatesDef

variable {S : Type*}

/-- A subset `A : Set ↥Ps` *separates* `P, Q : ↥Ps` if it contains exactly one of `P` and `Q`
(`limitclosedprofiles.tex`, L166). -/
def Separates {Ps : Set (Set S)} (A : Set ↥Ps) (P Q : ↥Ps) : Prop :=
  (P ∈ A ∧ Q ∉ A) ∨ (Q ∈ A ∧ P ∉ A)

lemma separates_def {Ps : Set (Set S)} (A : Set ↥Ps) (P Q : ↥Ps) :
    Separates A P Q ↔ (P ∈ A ∧ Q ∉ A) ∨ (Q ∈ A ∧ P ∉ A) := by rfl

@[simp, grind =]
lemma separates_iff {Ps : Set (Set S)} {A : Set ↥Ps} {P Q : ↥Ps} :
    Separates A P Q ↔ (P ∈ A ∧ Q ∉ A) ∨ (Q ∈ A ∧ P ∉ A) := by rfl

theorem Separates.symm {Ps : Set (Set S)} {A : Set ↥Ps} {P Q : ↥Ps}
    (h : Separates A P Q) : Separates A Q P :=
  (separates_iff.mp h).elim (fun hPQ ↦ .inr hPQ) (fun hQP ↦ .inl hQP)

theorem separates_comm {Ps : Set (Set S)} {A : Set ↥Ps} {P Q : ↥Ps} :
    Separates A P Q ↔ Separates A Q P := ⟨Separates.symm, Separates.symm⟩

end SeparatesDef

section GoodTreeSetAndSeparation

variable {S : Type*} [SeparationOrder S]

/-- Separation by `profileMap Ps s` is equivalent to `Distinguishes s P Q` whenever `P` and `Q`
are orientations of `S`. -/
theorem separates_profileMap_iff_distinguishes {Ps : Set (Set S)} {s : S} {P Q : ↥Ps}
    (hP : IsOrientation Set.univ (P : Set S)) (hQ : IsOrientation Set.univ (Q : Set S)) :
    Separates (profileMap Ps s) P Q ↔ Distinguishes s (P : Set S) (Q : Set S) := by
  have hPinv := hP.rev_mem_iff (Set.mem_univ s)
  have hQinv := hQ.rev_mem_iff (Set.mem_univ s)
  have hnd : ¬ IsDegenerate s := hP.not_isDegenerate (Set.mem_univ s)
  rw [separates_iff, distinguishes_iff, mem_profileMap_iff, mem_profileMap_iff]
  tauto

/-- The good tree set `T(S, Ps)` consisting of all proper nonempty subsets `A : Set ↥Ps` that
are good in `Set.range (profileMap Ps)` (`limitclosedprofiles.tex`, L168). -/
def goodTreeSet (Ps : Set (Set S)) : Set (Set ↥Ps) :=
  {A : Set ↥Ps | IsGood (Set.range (profileMap Ps)) A ∧ A ≠ ∅ ∧ A ≠ Set.univ}

lemma goodTreeSet_def (Ps : Set (Set S)) : goodTreeSet Ps =
    {A : Set ↥Ps | IsGood (Set.range (profileMap Ps)) A ∧ A ≠ ∅ ∧ A ≠ Set.univ} := by rfl

@[simp, grind =]
lemma mem_goodTreeSet_iff {Ps : Set (Set S)} {A : Set ↥Ps} : A ∈ goodTreeSet Ps ↔
    IsGood (Set.range (profileMap Ps)) A ∧ A ≠ ∅ ∧ A ≠ Set.univ := by rfl

/-- `Set.range (profileMap Ps)` is closed under complementation for orientations. -/
theorem isRevClosed_range_profileMap {Ps : Set (Set S)}
    (hP : ∀ P ∈ Ps, IsOrientation Set.univ P) : IsRevClosed (Set.range (profileMap Ps)) := by
  rintro _ ⟨s, rfl⟩
  exact ⟨rev s, by rw [SeparationOrder.rev_ofBooleanAlgebra]; exact profileMap_rev hP s⟩

/-- Whenever every element of `Ps` is an orientation of `S`, `goodTreeSet Ps` is a regular tree
set in `Set ↥Ps` (`limitclosedprofiles.tex`, L169). -/
theorem isRegularTreeSet_goodTreeSet {Ps : Set (Set S)}
    (hP : ∀ P ∈ Ps, IsOrientation Set.univ P) : IsRegularTreeSet (goodTreeSet Ps) := by
  refine isRegularTreeSet_iff.mpr ⟨?_, isNested_iff.mpr ?_, ?_⟩
  · intro A hA
    rcases mem_goodTreeSet_iff.mp hA with ⟨hgood, hne, huniv⟩
    refine mem_goodTreeSet_iff.mpr ⟨hgood.rev (isRevClosed_range_profileMap hP), ?_, ?_⟩ <;>
      rw [SeparationOrder.rev_ofBooleanAlgebra]
    exacts [compl_ne_empty_of_ne_univ huniv, compl_ne_univ_of_ne_empty hne]
  · intro A B hA hB
    exact (mem_goodTreeSet_iff.mp hA).1.isNestedPair (mem_goodTreeSet_iff.mp hB).1.mem
  · intro A hA
    rcases mem_goodTreeSet_iff.mp hA with ⟨_, hne, huniv⟩
    exact ⟨(isSmall_set_iff A).not.mpr hne, (isCoSmall_set_iff A).not.mpr huniv⟩

/-- Lemma `\label{separatedbygoodseps}` (`limitclosedprofiles.tex`, L174--179): if `C` is orderly
with respect to a family `Ps` of closed regular profiles, then any two distinct `P ≠ Q` in `Ps`
are separated by some element of `goodTreeSet Ps`. -/
theorem lem_separated_by_good_seps (C : CornerMap S) {Ps : Set (Set S)}
    (hreg : ∀ P ∈ Ps, C.IsRegularProfile P) (hord : C.IsOrderly Ps)
    (hcl : ∀ P ∈ Ps, C.IsClosed P) {P Q : ↥Ps} (hne : P ≠ Q) :
    ∃ t ∈ goodTreeSet Ps, Separates t P Q := by
  classical
  have hP := hreg P.1 P.2
  have hQ := hreg Q.1 Q.2
  obtain ⟨s₀, hs₀⟩ :=
    CornerMap.exists_distinguishes_of_ne hP.isProfile hQ.isProfile (Subtype.coe_ne_coe.mpr hne)
  obtain ⟨s₁, hs₁P, hs₁Q⟩ : ∃ s : S, s ∈ (P : Set S) ∧ s ∉ (Q : Set S) := by
    rcases (distinguishes_iff.mp hs₀).2 with ⟨hs₀P, his₀Q⟩ | ⟨his₀P, hs₀Q⟩
    · exact ⟨s₀, hs₀P, fun h ↦ hQ.isProfile.rev_notMem h his₀Q⟩
    · exact ⟨rev s₀, his₀P, fun h ↦ hQ.isProfile.rev_notMem hs₀Q h⟩
  let 𝒟 : Set S := {s : S | s ∈ (P : Set S) ∧ s ∉ (Q : Set S)}
  have hchain : ∀ c ⊆ 𝒟, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ 𝒟, ∀ z ∈ c, z ≤ ub := by
    intro c hc𝒟 hc y hy
    obtain ⟨ub, hubP, hlub⟩ := (hcl P.1 P.2).exists_isLUB (fun z hz ↦ (hc𝒟 hz).1) ⟨y, hy⟩ hc
    exact ⟨ub, ⟨hubP, fun hubQ ↦ (hc𝒟 hy).2 (hQ.mem_of_le hubQ (hlub.1 hy))⟩,
      fun _ hz ↦ hlub.1 hz⟩
  obtain ⟨m, _, hmmax⟩ := zorn_le_nonempty₀ 𝒟 hchain s₁ ⟨hs₁P, hs₁Q⟩
  have hmP : m ∈ (P : Set S) := hmmax.prop.1
  have hmQ : m ∉ (Q : Set S) := hmmax.prop.2
  refine ⟨profileMap Ps m, mem_goodTreeSet_iff.mpr ⟨isGood_iff.mpr ⟨⟨m, rfl⟩, ?_⟩,
    Set.Nonempty.ne_empty ⟨Q, hQ.isProfile.rev_mem_iff.mpr hmQ⟩,
    ne_univ_of_notMem (hP.isProfile.rev_notMem hmP)⟩,
    .inr ⟨hQ.isProfile.rev_mem_iff.mpr hmQ, hP.isProfile.rev_notMem hmP⟩⟩
  rintro _ ⟨x₀, rfl⟩
  by_contra hncross
  let x : S := if x₀ ∈ (P : Set S) then x₀ else rev x₀
  have hxP : x ∈ (P : Set S) := by
    dsimp [x]
    split_ifs with h
    · exact h
    · exact (hP.isProfile.mem_or_rev_mem x₀).resolve_left h
  have hcross : Crosses (profileMap Ps m) (profileMap Ps x) := by
    dsimp [x]
    split_ifs with h
    · exact crosses_iff.mpr hncross
    · rw [profileMap_rev (fun R hR ↦ (hreg R hR).isProfile.isOrientation) x₀,
        ← SeparationOrder.rev_ofBooleanAlgebra, crosses_rev_right]
      exact crosses_iff.mpr hncross
  rcases crosses_iff_not_le.mp hcross with ⟨_, hna_ic, _, hnia_ic⟩
  rw [SeparationOrder.rev_ofBooleanAlgebra] at hna_ic hnia_ic
  obtain ⟨R, hmR, hnxR⟩ := Set.not_subset.mp hna_ic
  have hxR : R ∈ profileMap Ps x := by simpa only [Set.mem_compl_iff, not_not] using hnxR
  have hdef : C.Defined m x := hord.defined ⟨P.1, P.2, hmP, hxP⟩ ⟨R.1, R.2, hmR, hxR⟩
  have hxm : x ≤ m := (C.le_join_right hdef).trans (hmmax.le_of_ge ⟨hP.isProfile.join_mem hmP
    hxP hdef, fun huQ ↦ hmQ (hQ.mem_of_le huQ (C.le_join_left hdef))⟩ (C.le_join_left hdef))
  exact hnia_ic (Set.compl_subset_compl.mpr (profileMap_mono C hreg hxm))

end GoodTreeSetAndSeparation

section UniverseEquivalenceClasses

variable {U : Type*} [SeparationLattice U]

/-- Canonical equivalence between `Ps : Set (Set U)` (subsets of `S`) and `subsepPull S '' Ps`. -/
def subsepPullEquiv (S : Subsep U) {Ps : Set (Set U)} (hPs : ∀ P ∈ Ps, P ⊆ S) :
    ↥Ps ≃ ↥(subsepPull S '' Ps) where
  toFun P := ⟨subsepPull S P.1, P.1, P.2, rfl⟩
  invFun Q := ⟨subsepPush S Q.1, by
    obtain ⟨P, hP, hPQ⟩ := Q.2
    rw [← hPQ, subsepPush_subsepPull (hPs P hP)]
    exact hP⟩
  left_inv P := Subtype.ext (subsepPush_subsepPull (hPs P.1 P.2))
  right_inv Q := Subtype.ext (subsepPull_subsepPush S Q.1)

@[simp]
lemma coe_subsepPullEquiv_apply (S : Subsep U) {Ps : Set (Set U)} (hPs : ∀ P ∈ Ps, P ⊆ S)
    (P : ↥Ps) : (subsepPullEquiv S hPs P : Set S) = subsepPull S P.1 := by rfl

@[simp]
lemma coe_subsepPullEquiv_symm_apply (S : Subsep U) {Ps : Set (Set U)} (hPs : ∀ P ∈ Ps, P ⊆ S)
    (Q : ↥(subsepPull S '' Ps)) :
    ((subsepPullEquiv S hPs).symm Q : Set U) = subsepPush S Q.1 := by rfl

/-- Canonical separation-order isomorphism `Set ↥Ps ≃ Set ↥(subsepPull S '' Ps)`. -/
def subsepSetIso (S : Subsep U) {Ps : Set (Set U)} (hPs : ∀ P ∈ Ps, P ⊆ S) :
    SeparationOrder.Iso (Set ↥Ps) (Set ↥(subsepPull S '' Ps)) where
  toFun A := (subsepPullEquiv S hPs) '' A
  invFun B := (subsepPullEquiv S hPs).symm '' B
  left_inv A := by ext P; simp
  right_inv B := by ext Q; simp
  map_rev' A := by
    rw [SeparationOrder.rev_ofBooleanAlgebra, SeparationOrder.rev_ofBooleanAlgebra]
    exact (subsepPullEquiv S hPs).image_compl A
  map_le_map_iff' := Set.image_subset_image_iff (subsepPullEquiv S hPs).injective

@[simp]
lemma subsepSetIso_apply (S : Subsep U) {Ps : Set (Set U)} (hPs : ∀ P ∈ Ps, P ⊆ S)
    (A : Set ↥Ps) : subsepSetIso S hPs A = (subsepPullEquiv S hPs) '' A := by rfl

private lemma equiv_image_eq_univ_iff {α β : Type*} (e : α ≃ β) (A : Set α) :
    e '' A = Set.univ ↔ A = Set.univ :=
  ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun a ↦ e.injective.mem_set_image.mp (h ▸ Set.mem_univ _),
    fun h ↦ by simp [h]⟩

/-- The profile map `S → Set ↥Ps` on a subsystem `S : Subsep U`
(`limitclosedprofiles.tex`, L145). -/
def profileMapSubsep (S : Subsep U) (Ps : Set (Set U)) (s : S) : Set ↥Ps :=
  profileMap Ps (s : U)

lemma profileMapSubsep_def (S : Subsep U) (Ps : Set (Set U)) (s : S) :
    profileMapSubsep S Ps s = profileMap Ps (s : U) := by rfl

@[simp, grind =]
lemma mem_profileMapSubsep_iff {S : Subsep U} {Ps : Set (Set U)} {s : S} {P : ↥Ps} :
    P ∈ profileMapSubsep S Ps s ↔ rev (s : U) ∈ (P : Set U) := by rfl

theorem isRegularProfile_image_subsepPull (S : Subsep U) {Ps : Set (Set U)}
    (hreg : ∀ P ∈ Ps, SeparationLattice.IsRegularProfile (S : Set U) P) :
    ∀ Q ∈ subsepPull S '' Ps, (CornerMap.ofSubsep S).IsRegularProfile Q := by
  rintro _ ⟨P, hP, rfl⟩
  exact (isRegularProfile_ofSubsep_iff S (hreg P hP).isProfile.subset).mpr (hreg P hP)

theorem isClosed_image_subsepPull (S : Subsep U) {Ps : Set (Set U)}
    (hcl : ∀ P ∈ Ps, SeparationLattice.IsClosedProfile (S : Set U) P) :
    ∀ Q ∈ subsepPull S '' Ps, (CornerMap.ofSubsep S).IsClosed Q := by
  rintro _ ⟨P, hP, rfl⟩
  exact isClosed_ofSubsep_of_isClosedProfile S (hcl P hP)

theorem subsepSetIso_profileMapSubsep (S : Subsep U) {Ps : Set (Set U)}
    (hPs : ∀ P ∈ Ps, P ⊆ S) (s : S) :
    subsepSetIso S hPs (profileMapSubsep S Ps s) = profileMap (subsepPull S '' Ps) s := by
  ext Q
  simp only [subsepSetIso_apply, Set.mem_image, mem_profileMapSubsep_iff, mem_profileMap_iff]
  refine ⟨fun ⟨P, hPsP, hPQ⟩ ↦ ?_, fun hsQ ↦ ?_⟩
  · rw [← hPQ, coe_subsepPullEquiv_apply, mem_subsepPull_iff, Subsep.coe_rev]
    exact hPsP
  · refine ⟨(subsepPullEquiv S hPs).symm Q, ?_, (subsepPullEquiv S hPs).apply_symm_apply Q⟩
    obtain ⟨P, hP, hPQ⟩ := Q.2
    rw [coe_subsepPullEquiv_symm_apply, ← hPQ, subsepPush_subsepPull (hPs P hP)]
    rwa [← hPQ, mem_subsepPull_iff, Subsep.coe_rev] at hsQ

/-- Universe version of `\label{maphom}` (`limitclosedprofiles.tex`, L147--153). -/
theorem lem_maphom_universe (S : Subsep U) (Ps : Set (Set U))
    (hreg : ∀ P ∈ Ps, SeparationLattice.IsRegularProfile (S : Set U) P) :
    ∃ f : SeparationOrder.Hom S (Set ↥Ps),
      (∀ s : S, f s = profileMapSubsep S Ps s) ∧
      (∀ {s t : S} (hsup : (s : U) ⊔ (t : U) ∈ S),
        f ⟨(s : U) ⊔ (t : U), hsup⟩ = f s ∪ f t) ∧
      (∀ {s t : S} (hinf : (s : U) ⊓ (t : U) ∈ S),
        f ⟨(s : U) ⊓ (t : U), hinf⟩ = f s ∩ f t) := by
  have hPs : ∀ P ∈ Ps, P ⊆ S := fun P hP ↦ (hreg P hP).isProfile.subset
  have hreg' := isRegularProfile_image_subsepPull S hreg
  let e := subsepSetIso S hPs
  let f : SeparationOrder.Hom S (Set ↥Ps) :=
    e.symm.toHom.comp (profileMapHom (CornerMap.ofSubsep S) (subsepPull S '' Ps) hreg')
  have hfs : ∀ x : S, f x = profileMapSubsep S Ps x := fun x ↦ EquivLike.injective e (by
    dsimp [f]
    rw [Hom.comp_apply, Iso.toHom_apply, e.apply_symm_apply, profileMapHom_apply,
      subsepSetIso_profileMapSubsep])
  refine ⟨f, hfs, fun {s t} hsup ↦ EquivLike.injective e ?_,
    fun {s t} hinf ↦ EquivLike.injective e ?_⟩
  · have hdef : (CornerMap.ofSubsep S).Defined s t := CornerMap.defined_ofSubsep_iff.mpr hsup
    rw [hfs, hfs, hfs, subsepSetIso_profileMapSubsep,
      ← show (CornerMap.ofSubsep S).join s t = ⟨(s : U) ⊔ (t : U), hsup⟩ from
        Subtype.ext (CornerMap.coe_join_ofSubsep hdef),
      profileMap_join hreg' hdef, ← subsepSetIso_profileMapSubsep S hPs,
      ← subsepSetIso_profileMapSubsep S hPs]
    exact (Set.image_union _ _ _).symm
  · have hmdef : (CornerMap.ofSubsep S).MeetDefined s t :=
      CornerMap.meetDefined_ofSubsep_iff.mpr hinf
    rw [hfs, hfs, hfs, subsepSetIso_profileMapSubsep,
      ← show (CornerMap.ofSubsep S).meet s t = ⟨(s : U) ⊓ (t : U), hinf⟩ from
        Subtype.ext (CornerMap.coe_meet_ofSubsep hmdef),
      profileMap_meet hreg' hmdef, ← subsepSetIso_profileMapSubsep S hPs,
      ← subsepSetIso_profileMapSubsep S hPs]
    exact (Set.image_inter (subsepPullEquiv S hPs).injective).symm

/-- A subsystem `S ⊆ U` is *weakly `Ps`-submodular* if whenever
`profileMap Ps s ⊆ profileMap Ps t` for `s, t ∈ S`, at least one of `s ⊔ t` and `s ⊓ t`
lies in `S`. -/
def IsUniverseWeaklySubmodular (S : Set U) (Ps : Set (Set U)) : Prop :=
  ∀ ⦃s t : U⦄, s ∈ S → t ∈ S → profileMap Ps s ⊆ profileMap Ps t → s ⊔ t ∈ S ∨ s ⊓ t ∈ S

lemma isUniverseWeaklySubmodular_def (S : Set U) (Ps : Set (Set U)) :
    IsUniverseWeaklySubmodular S Ps ↔ ∀ ⦃s t : U⦄, s ∈ S → t ∈ S →
      profileMap Ps s ⊆ profileMap Ps t → s ⊔ t ∈ S ∨ s ⊓ t ∈ S := by rfl

@[simp, grind =]
lemma isUniverseWeaklySubmodular_iff {S : Set U} {Ps : Set (Set U)} :
    IsUniverseWeaklySubmodular S Ps ↔ ∀ ⦃s t : U⦄, s ∈ S → t ∈ S →
      profileMap Ps s ⊆ profileMap Ps t → s ⊔ t ∈ S ∨ s ⊓ t ∈ S := by rfl

/-- Universe version of `\label{leqequiv}` (`limitclosedprofiles.tex`, L156--162). -/
theorem prop_leqequiv_universe (S : Subsep U) {Ps : Set (Set U)}
    (hreg : ∀ P ∈ Ps, SeparationLattice.IsRegularProfile (S : Set U) P)
    (hw : IsUniverseWeaklySubmodular (S : Set U) Ps)
    {A B : Set ↥Ps} (hA : A ∈ Set.range (profileMapSubsep S Ps))
    (hB : B ∈ Set.range (profileMapSubsep S Ps)) :
    A ⊆ B ↔
      ∃ a ∈ profileMapSubsep S Ps ⁻¹' {A}, ∃ b ∈ profileMapSubsep S Ps ⁻¹' {B}, a ≤ b := by
  have hPs : ∀ P ∈ Ps, P ⊆ S := fun P hP ↦ (hreg P hP).isProfile.subset
  let e := subsepSetIso S hPs
  have hw' : (CornerMap.ofSubsep S).IsWeaklySubmodular (subsepPull S '' Ps) :=
    CornerMap.isWeaklySubmodular_iff.mpr fun s t hst ↦ by
      rw [← subsepSetIso_profileMapSubsep S hPs, ← subsepSetIso_profileMapSubsep S hPs] at hst
      exact (isUniverseWeaklySubmodular_iff.mp hw s.2 t.2 (e.map_le_map_iff.mp hst)).elim
        (fun h ↦ .inl (CornerMap.defined_ofSubsep_iff.mpr h))
        (fun h ↦ .inr (CornerMap.meetDefined_ofSubsep_iff.mpr h))
  obtain ⟨a₀, rfl⟩ := hA
  obtain ⟨b₀, rfl⟩ := hB
  have hres := prop_leqequiv (CornerMap.ofSubsep S) (isRegularProfile_image_subsepPull S hreg) hw'
    ⟨a₀, (subsepSetIso_profileMapSubsep S hPs a₀).symm⟩
    ⟨b₀, (subsepSetIso_profileMapSubsep S hPs b₀).symm⟩
  rw [e.map_le_map_iff] at hres
  have hinj (x : S) (A : Set ↥Ps) : profileMap (subsepPull S '' Ps) x = subsepSetIso S hPs A ↔
      profileMapSubsep S Ps x = A := by
    rw [← subsepSetIso_profileMapSubsep S hPs, EquivLike.apply_eq_iff_eq]
  simpa only [Set.mem_preimage, Set.mem_singleton_iff, hinj] using hres

/-- The good tree set `T(S, Ps)` on a subsystem `S : Subsep U` (`limitclosedprofiles.tex`,
L168). -/
def goodTreeSetUniverse (S : Subsep U) (Ps : Set (Set U)) : Set (Set ↥Ps) :=
  {A : Set ↥Ps | IsGood (Set.range (profileMapSubsep S Ps)) A ∧ A ≠ ∅ ∧ A ≠ Set.univ}

lemma goodTreeSetUniverse_def (S : Subsep U) (Ps : Set (Set U)) : goodTreeSetUniverse S Ps =
    {A : Set ↥Ps | IsGood (Set.range (profileMapSubsep S Ps)) A ∧ A ≠ ∅ ∧ A ≠ Set.univ} := by
  rfl

@[simp, grind =]
lemma mem_goodTreeSetUniverse_iff {S : Subsep U} {Ps : Set (Set U)} {A : Set ↥Ps} :
    A ∈ goodTreeSetUniverse S Ps ↔
      IsGood (Set.range (profileMapSubsep S Ps)) A ∧ A ≠ ∅ ∧ A ≠ Set.univ := by rfl

private lemma mem_goodTreeSet_subsepSetIso_iff (S : Subsep U) {Ps : Set (Set U)}
    (hPs : ∀ P ∈ Ps, P ⊆ S) {A : Set ↥Ps} :
    subsepSetIso S hPs A ∈ goodTreeSet (subsepPull S '' Ps) ↔ A ∈ goodTreeSetUniverse S Ps := by
  let e := subsepSetIso S hPs
  rw [mem_goodTreeSet_iff, mem_goodTreeSetUniverse_iff, isGood_iff, isGood_iff]
  have hran : ∀ s : S, profileMap (subsepPull S '' Ps) s = e (profileMapSubsep S Ps s) :=
    fun s ↦ (subsepSetIso_profileMapSubsep S hPs s).symm
  have hnest : (∀ ⦃t : Set ↥(subsepPull S '' Ps)⦄,
      t ∈ Set.range (profileMap (subsepPull S '' Ps)) → IsNestedPair (e A) t) ↔
      (∀ ⦃t : Set ↥Ps⦄, t ∈ Set.range (profileMapSubsep S Ps) → IsNestedPair A t) := by
    refine ⟨fun h t ⟨s, hs⟩ ↦ ?_, fun h t ⟨s, hs⟩ ↦ ?_⟩ <;> subst hs
    · have h' := h (Set.mem_range_self s)
      rw [hran s] at h'
      simpa only [isNestedPair_iff, ← e.map_rev, e.map_le_map_iff] using h'
    · rw [hran s]
      simpa only [isNestedPair_iff, ← e.map_rev, e.map_le_map_iff] using h (Set.mem_range_self s)
  have hne' : e A ≠ ∅ ↔ A ≠ ∅ := by simp [e, subsepSetIso_apply, Set.image_eq_empty]
  have huniv' : e A ≠ Set.univ ↔ A ≠ Set.univ := by
    simp [e, subsepSetIso_apply, equiv_image_eq_univ_iff]
  refine ⟨fun ⟨⟨⟨s, hs⟩, h₁⟩, hne, huniv⟩ ↦
      ⟨⟨⟨s, EquivLike.injective e (by rw [← hran s, hs])⟩, hnest.mp h₁⟩,
        hne'.mp hne, huniv'.mp huniv⟩,
    fun ⟨⟨⟨s, hs⟩, h₁⟩, hne, huniv⟩ ↦
      ⟨⟨⟨s, by rw [hran s, hs]⟩, hnest.mpr h₁⟩, hne'.mpr hne, huniv'.mpr huniv⟩⟩

/-- Universe version of `\label{separatedbygoodseps}` (`limitclosedprofiles.tex`, L174--179). -/
theorem lem_separated_by_good_seps_universe (S : Subsep U) {Ps : Set (Set U)}
    (hreg : ∀ P ∈ Ps, SeparationLattice.IsRegularProfile (S : Set U) P)
    (hord : IsUniverseOrderly (S : Set U) Ps)
    (hcl : ∀ P ∈ Ps, SeparationLattice.IsClosedProfile (S : Set U) P)
    {P Q : ↥Ps} (hne : P ≠ Q) : ∃ t ∈ goodTreeSetUniverse S Ps, Separates t P Q := by
  have hPs : ∀ R ∈ Ps, R ⊆ S := fun R hR ↦ (hreg R hR).isProfile.subset
  obtain ⟨B, hB, hsep⟩ := lem_separated_by_good_seps (CornerMap.ofSubsep S)
    (isRegularProfile_image_subsepPull S hreg) ((isOrderly_ofSubsep_iff S Ps).mpr hord)
    (isClosed_image_subsepPull S hcl) ((subsepPullEquiv S hPs).injective.ne hne)
  refine ⟨(subsepSetIso S hPs).symm B,
    by rwa [← mem_goodTreeSet_subsepSetIso_iff S hPs, (subsepSetIso S hPs).apply_symm_apply], ?_⟩
  have hmem : ∀ R : ↥Ps, R ∈ (subsepSetIso S hPs).symm B ↔ subsepPullEquiv S hPs R ∈ B := by
    intro R
    conv_rhs => rw [← (subsepSetIso S hPs).apply_symm_apply B]
    exact (subsepPullEquiv S hPs).injective.mem_set_image.symm
  simpa only [separates_iff, hmem] using hsep

end UniverseEquivalenceClasses

end Papers.arxiv_2309_06954
