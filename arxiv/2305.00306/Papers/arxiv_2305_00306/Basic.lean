module

/- Source paper attribution (adapted work):
   Adapted from: Dmitrii A. Serkov, "On a construction of a partially
   non-anticipative multiselector and its applications to dynamic optimization
   problems", arXiv:2305.00306 (v1), https://arxiv.org/abs/2305.00306.
   Copyright (c) 2023 Dmitrii A. Serkov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Setoid.Partition

/-!
# Partially Non-Anticipative Multifunctions and Multiselectors: Foundations

Foundational set-theoretic and order-theoretic definitions and basic properties for set-valued
mappings (multifunctions) between trajectory and disturbance function spaces on a time domain,
formalizing Section 1 and the basic partial non-anticipativity theory of Section 3 (up to and
including Lemma 1) of Dmitrii A. Serkov, *On a construction of a partially non-anticipative
multiselector and its applications to dynamic optimization problems* (`arXiv:2305.00306v1`).

## Main declarations

- **Effective domain of a multifunction**:
  - `Papers.arxiv_2305_00306.effectiveDom`,
    `Papers.arxiv_2305_00306.effectiveDom_def`,
    `Papers.arxiv_2305_00306.mem_effectiveDom`,
    `Papers.arxiv_2305_00306.effectiveDom_eq_univ_iff`,
    `Papers.arxiv_2305_00306.effectiveDom_eq_empty_iff`,
    `Papers.arxiv_2305_00306.effectiveDom_nonempty_iff`,
    `Papers.arxiv_2305_00306.effectiveDom_bot`,
    `Papers.arxiv_2305_00306.effectiveDom_mono`,
    `Papers.arxiv_2305_00306.effectiveDom_sup`,
    `Papers.arxiv_2305_00306.effectiveDom_sSup`.
- **Set restriction of trajectories and compatibility helpers**:
  - `Papers.arxiv_2305_00306.restrictFunctions`,
    `Papers.arxiv_2305_00306.restrictFunctions_def`,
    `Papers.arxiv_2305_00306.mem_restrictFunctions`,
    `Papers.arxiv_2305_00306.restrict_mem_restrictFunctions`,
    `Papers.arxiv_2305_00306.restrictFunctions_empty`,
    `Papers.arxiv_2305_00306.restrictFunctions_singleton`,
    `Papers.arxiv_2305_00306.restrictFunctions_nonempty_iff`,
    `Papers.arxiv_2305_00306.restrictFunctions_eq_empty_iff`,
    `Papers.arxiv_2305_00306.restrictFunctions_mono`,
    `Papers.arxiv_2305_00306.restrictFunctions_union`,
    `Papers.arxiv_2305_00306.restrictFunctions_iUnion`,
    `Papers.arxiv_2305_00306.restrictFunctions_biUnion`.
  - `Papers.arxiv_2305_00306.restrict_eq_of_subset`,
    `Papers.arxiv_2305_00306.restrictFunctions_eq_of_subset`,
    `Papers.arxiv_2305_00306.eq_of_univ_restrict_eq`,
    `Papers.arxiv_2305_00306.restrictFunctions_univ_inj`.
- **Disturbance germs and trajectory germs**:
  - `Papers.arxiv_2305_00306.disturbanceGerm`,
    `Papers.arxiv_2305_00306.disturbanceGerm_def`,
    `Papers.arxiv_2305_00306.mem_disturbanceGerm`,
    `Papers.arxiv_2305_00306.self_mem_disturbanceGerm`,
    `Papers.arxiv_2305_00306.disturbanceGerm_nonempty`,
    `Papers.arxiv_2305_00306.disturbanceGerm_symm`,
    `Papers.arxiv_2305_00306.disturbanceGerm_eq_of_mem`,
    `Papers.arxiv_2305_00306.disturbanceGerm_eq_iff`,
    `Papers.arxiv_2305_00306.disturbanceGerm_univ`,
    `Papers.arxiv_2305_00306.disturbanceGerm_empty`,
    `Papers.arxiv_2305_00306.disturbanceGerm_anti`,
    `Papers.arxiv_2305_00306.iUnion_disturbanceGerm`,
    `Papers.arxiv_2305_00306.disjoint_or_eq_disturbanceGerm`,
    `Papers.arxiv_2305_00306.isPartition_range_disturbanceGerm`.
  - `Papers.arxiv_2305_00306.trajectoryGerm`,
    `Papers.arxiv_2305_00306.trajectoryGerm_def`,
    `Papers.arxiv_2305_00306.mem_trajectoryGerm`,
    `Papers.arxiv_2305_00306.self_mem_trajectoryGerm`,
    `Papers.arxiv_2305_00306.trajectoryGerm_nonempty`,
    `Papers.arxiv_2305_00306.trajectoryGerm_symm`,
    `Papers.arxiv_2305_00306.trajectoryGerm_eq_of_mem`,
    `Papers.arxiv_2305_00306.trajectoryGerm_eq_iff`,
    `Papers.arxiv_2305_00306.trajectoryGerm_anti`,
    `Papers.arxiv_2305_00306.trajectoryGerm_univ`,
    `Papers.arxiv_2305_00306.trajectoryGerm_empty`,
    `Papers.arxiv_2305_00306.mem_inter_trajectoryGerm_iff`,
    `Papers.arxiv_2305_00306.inter_trajectoryGerm_nonempty_iff`.
- **Pointwise lattice operations on multifunctions**:
  - `Papers.arxiv_2305_00306.multifunction_le_iff`,
    `Papers.arxiv_2305_00306.sSup_multifunction_apply`,
    `Papers.arxiv_2305_00306.sInf_multifunction_apply`.
- **Non-anticipative and partially non-anticipative multifunctions and multiselectors**:
  - `Papers.arxiv_2305_00306.IsSingleNonAnticipative`,
    `Papers.arxiv_2305_00306.isSingleNonAnticipative_def`,
    `Papers.arxiv_2305_00306.IsSingleNonAnticipative.restrictFunctions_eq`,
    `Papers.arxiv_2305_00306.isSingleNonAnticipative_iff_mem_disturbanceGerm`,
    `Papers.arxiv_2305_00306.isSingleNonAnticipative_univ`,
    `Papers.arxiv_2305_00306.isSingleNonAnticipative_bot`,
    `Papers.arxiv_2305_00306.isSingleNonAnticipative_const`.
  - `Papers.arxiv_2305_00306.IsNonAnticipativeOn`,
    `Papers.arxiv_2305_00306.isNonAnticipativeOn_def`,
    `Papers.arxiv_2305_00306.IsNonAnticipativeOn.isSingleNonAnticipative`,
    `Papers.arxiv_2305_00306.isNonAnticipativeOn_singleton`,
    `Papers.arxiv_2305_00306.isNonAnticipativeOn_empty`,
    `Papers.arxiv_2305_00306.isNonAnticipativeOn_insert`,
    `Papers.arxiv_2305_00306.isNonAnticipativeOn_union`,
    `Papers.arxiv_2305_00306.isNonAnticipativeOn_range`,
    `Papers.arxiv_2305_00306.isNonAnticipativeOn_image`,
    `Papers.arxiv_2305_00306.isNonAnticipativeOn_bot`,
    `Papers.arxiv_2305_00306.isNonAnticipativeOn_const`,
    `Papers.arxiv_2305_00306.IsNonAnticipativeOn.mono`.
  - `Papers.arxiv_2305_00306.nonAnticipativeSet`,
    `Papers.arxiv_2305_00306.nonAnticipativeSet_def`,
    `Papers.arxiv_2305_00306.mem_nonAnticipativeSet`,
    `Papers.arxiv_2305_00306.nonAnticipativeSet_empty`,
    `Papers.arxiv_2305_00306.nonAnticipativeSet_eq_biInter`,
    `Papers.arxiv_2305_00306.nonAnticipativeSet_anti`.
  - `Papers.arxiv_2305_00306.nonemptyNonAnticipativeSet`,
    `Papers.arxiv_2305_00306.nonemptyNonAnticipativeSet_def`,
    `Papers.arxiv_2305_00306.mem_nonemptyNonAnticipativeSet`,
    `Papers.arxiv_2305_00306.nonemptyNonAnticipativeSet_subset_nonAnticipativeSet`,
    `Papers.arxiv_2305_00306.nonemptyNonAnticipativeSet_eq_biInter`,
    `Papers.arxiv_2305_00306.nonemptyNonAnticipativeSet_anti`,
    `Papers.arxiv_2305_00306.singleton_mem_nonemptyNonAnticipativeSet`.
  - `Papers.arxiv_2305_00306.multiselectors`,
    `Papers.arxiv_2305_00306.multiselectors_def`,
    `Papers.arxiv_2305_00306.mem_multiselectors`,
    `Papers.arxiv_2305_00306.bot_mem_multiselectors`,
    `Papers.arxiv_2305_00306.multiselectors_nonempty`,
    `Papers.arxiv_2305_00306.multiselectors_anti_left`,
    `Papers.arxiv_2305_00306.multiselectors_mono_right`,
    `Papers.arxiv_2305_00306.multiselectors_top`,
    `Papers.arxiv_2305_00306.multiselectors_bot`.
  - `Papers.arxiv_2305_00306.nonemptyMultiselectors`,
    `Papers.arxiv_2305_00306.nonemptyMultiselectors_def`,
    `Papers.arxiv_2305_00306.mem_nonemptyMultiselectors`,
    `Papers.arxiv_2305_00306.nonemptyMultiselectors_subset_multiselectors`,
    `Papers.arxiv_2305_00306.nonemptyMultiselectors_anti_left`,
    `Papers.arxiv_2305_00306.nonemptyMultiselectors_mono_right`,
    `Papers.arxiv_2305_00306.nonemptyMultiselectors_top`.
- **Closure of multiselectors under pointwise suprema and greatest multiselector**:
  - `Papers.arxiv_2305_00306.sSup_le_of_subset_multiselectors`,
    `Papers.arxiv_2305_00306.sInf_le_of_subset_multiselectors`,
    `Papers.arxiv_2305_00306.isSingleNonAnticipative_sSup`,
    `Papers.arxiv_2305_00306.isNonAnticipativeOn_sSup`,
    `Papers.arxiv_2305_00306.sSup_mem_nonAnticipativeSet`,
    `Papers.arxiv_2305_00306.sSup_mem_multiselectors`,
    `Papers.arxiv_2305_00306.sSup_mem_nonemptyMultiselectors`,
    `Papers.arxiv_2305_00306.isGreatest_multiselectors_sSup`.
- **Compact real time interval and prefix filtration**:
  - `Papers.arxiv_2305_00306.prefixInterval`,
    `Papers.arxiv_2305_00306.prefixInterval_def`,
    `Papers.arxiv_2305_00306.mem_prefixInterval`,
    `Papers.arxiv_2305_00306.prefixInterval_mono`,
    `Papers.arxiv_2305_00306.prefixInterval_subset_iff`,
    `Papers.arxiv_2305_00306.prefixInterval_eq_iff`,
    `Papers.arxiv_2305_00306.prefixInterval_injOn`,
    `Papers.arxiv_2305_00306.prefixInterval_nonempty`,
    `Papers.arxiv_2305_00306.prefixInterval_left`,
    `Papers.arxiv_2305_00306.prefixInterval_right`.
  - `Papers.arxiv_2305_00306.intervalFiltration`,
    `Papers.arxiv_2305_00306.intervalFiltration_def`,
    `Papers.arxiv_2305_00306.mem_intervalFiltration`,
    `Papers.arxiv_2305_00306.prefixInterval_mem_intervalFiltration`,
    `Papers.arxiv_2305_00306.intervalFiltration_nonempty`,
    `Papers.arxiv_2305_00306.nonempty_of_mem_intervalFiltration`,
    `Papers.arxiv_2305_00306.univ_mem_intervalFiltration`,
    `Papers.arxiv_2305_00306.isChain_intervalFiltration`,
    `Papers.arxiv_2305_00306.isNonAnticipativeOn_intervalFiltration_iff`.

## Source correspondence

Anchored to `SerkovDA-DGA-2023.tex` (`arXiv:2305.00306v1`):

- Section 1:
  - Effective domain $\mathrm{(DOM)}[g]$: `effectiveDom`, `effectiveDom_def`, `mem_effectiveDom`,
    `effectiveDom_eq_univ_iff`, `effectiveDom_eq_empty_iff`, `effectiveDom_nonempty_iff`,
    `effectiveDom_bot`, `effectiveDom_mono`, `effectiveDom_sup`, `effectiveDom_sSup`.
  - Function-set restriction $\llparenthesis F \mid C \rrparenthesis$: `restrictFunctions`,
    `restrictFunctions_def`, `mem_restrictFunctions`, `restrict_mem_restrictFunctions`,
    `restrictFunctions_empty`, `restrictFunctions_singleton`, `restrictFunctions_nonempty_iff`,
    `restrictFunctions_eq_empty_iff`, `restrictFunctions_mono`, `restrictFunctions_union`,
    `restrictFunctions_iUnion`, `restrictFunctions_biUnion`, `restrict_eq_of_subset`,
    `restrictFunctions_eq_of_subset`, `eq_of_univ_restrict_eq`, `restrictFunctions_univ_inj`.
  - Compact time interval $[t_0, \vartheta]$ and chain filtration $\{[t_0, \tau] : \tau \in T\}$:
    `prefixInterval`, `prefixInterval_def`, `mem_prefixInterval`, `prefixInterval_mono`,
    `prefixInterval_subset_iff`, `prefixInterval_eq_iff`, `prefixInterval_injOn`,
    `prefixInterval_nonempty`, `prefixInterval_left`, `prefixInterval_right`,
    `intervalFiltration`, `intervalFiltration_def`, `mem_intervalFiltration`,
    `prefixInterval_mem_intervalFiltration`, `intervalFiltration_nonempty`,
    `nonempty_of_mem_intervalFiltration`, `univ_mem_intervalFiltration`,
    `isChain_intervalFiltration`, `isNonAnticipativeOn_intervalFiltration_iff`.
  - Eq. `\label{def-Le}`: `multifunction_le_iff`.
  - Eqs. `\label{Omo-def}`, and partition property:
    `disturbanceGerm`, `disturbanceGerm_anti`, `iUnion_disturbanceGerm`,
    `disjoint_or_eq_disturbanceGerm`, `isPartition_range_disturbanceGerm`, `trajectoryGerm`,
    `trajectoryGerm_anti`, `mem_inter_trajectoryGerm_iff`, `inter_trajectoryGerm_nonempty_iff`.
  - Eqs. `\label{nano-def}`, `\label{nanO-def}`: `nonAnticipativeSet`,
    `nonemptyNonAnticipativeSet`, `multiselectors`, `nonemptyMultiselectors`.
  - Eq. `\label{def-mfUI}`: `sSup_multifunction_apply`, `sInf_multifunction_apply`.
- Section 3 (`\label{Ana}`, lines 550–636):
  - $A$-non-anticipative and $\mathcal{H}$-non-anticipative multifunctions:
    `IsSingleNonAnticipative`, `isSingleNonAnticipative_iff_mem_disturbanceGerm`,
    `IsNonAnticipativeOn`, `nonAnticipativeSet_eq_biInter`,
    `nonemptyNonAnticipativeSet_eq_biInter`.
  - Eq. `\label{A-nan-isot-H}`: `nonemptyMultiselectors_anti_left`.
  - Lemma 1, Eqs. `\label{AnaUI-Ana}`, `\label{AnaUI-Ana2}`:
    `sSup_le_of_subset_multiselectors`, `sInf_le_of_subset_multiselectors`,
    `sSup_mem_nonAnticipativeSet`, `sSup_mem_multiselectors`,
    `sSup_mem_nonemptyMultiselectors`, `isGreatest_multiselectors_sSup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_00306

/-! ### 1. Effective domain of a multifunction -/

section EffectiveDom

variable {α β : Type*}

/-- The effective domain $\mathrm{(DOM)}[g] = \{a \mid g(a) \neq \varnothing\}$ of a set-valued
mapping $g : \alpha \to \mathcal{P}(\beta)$. -/
def effectiveDom (g : α → Set β) : Set α := {a | (g a).Nonempty}

/-- Definitional unfolding of `effectiveDom`. -/
theorem effectiveDom_def (g : α → Set β) : effectiveDom g = {a | (g a).Nonempty} := by rfl

@[simp, grind =]
theorem mem_effectiveDom {g : α → Set β} {a : α} :
    a ∈ effectiveDom g ↔ (g a).Nonempty := Iff.rfl

/-- A multifunction has full effective domain if and only if all of its values are nonempty. -/
theorem effectiveDom_eq_univ_iff {g : α → Set β} :
    effectiveDom g = Set.univ ↔ ∀ a, (g a).Nonempty :=
  Set.eq_univ_iff_forall

/-- A multifunction has empty effective domain if and only if all of its values are empty. -/
theorem effectiveDom_eq_empty_iff {g : α → Set β} :
    effectiveDom g = ∅ ↔ ∀ a, g a = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem, mem_effectiveDom, Set.not_nonempty_iff_eq_empty]

/-- The effective domain of a multifunction is nonempty if and only if at least one value is
nonempty. -/
theorem effectiveDom_nonempty_iff {g : α → Set β} :
    (effectiveDom g).Nonempty ↔ ∃ a, (g a).Nonempty := Iff.rfl

@[simp]
theorem effectiveDom_bot : effectiveDom (⊥ : α → Set β) = ∅ :=
  effectiveDom_eq_empty_iff.mpr fun _ ↦ rfl

/-- Monotonicity of `effectiveDom` with respect to the pointwise inclusion order on
multifunctions. -/
theorem effectiveDom_mono {g₁ g₂ : α → Set β} (h : g₁ ≤ g₂) :
    effectiveDom g₁ ⊆ effectiveDom g₂ :=
  fun a ha ↦ ha.mono (h a)

/-- The effective domain of a binary pointwise union is the union of the effective domains. -/
theorem effectiveDom_sup (g₁ g₂ : α → Set β) :
    effectiveDom (g₁ ⊔ g₂) = effectiveDom g₁ ∪ effectiveDom g₂ := by
  ext a
  simp only [mem_effectiveDom, Pi.sup_apply, Set.union_nonempty, Set.mem_union]

/-- The effective domain of a pointwise supremum of multifunctions is the union of their effective
domains. -/
theorem effectiveDom_sSup (M : Set (α → Set β)) :
    effectiveDom (sSup M) = ⋃ g ∈ M, effectiveDom g := by
  ext a
  simp only [mem_effectiveDom, sSup_apply, Set.iSup_eq_iUnion, Set.nonempty_iUnion,
    Subtype.exists, exists_prop, Set.mem_iUnion]

end EffectiveDom

/-! ### 2. Set restriction of trajectories -/

section RestrictFunctions

/-- If two functions agree on a set $B$, they agree on every subset $A \subseteq B$. -/
theorem restrict_eq_of_subset {T Y : Type*} {A B : Set T} (hAB : A ⊆ B) {f g : T → Y}
    (h : B.domRestrict f = B.domRestrict g) : A.domRestrict f = A.domRestrict g := by
  ext t
  exact congr_fun h ⟨t.1, hAB t.2⟩

/-- Two elements of a function subtype $Z \subseteq X^T$ are equal when their restrictions to
`Set.univ` agree. -/
theorem eq_of_univ_restrict_eq {T X : Type*} {Z : Set (T → X)} {z₁ z₂ : ↥Z}
    (h : (Set.univ : Set T).domRestrict z₁.1 = (Set.univ : Set T).domRestrict z₂.1) : z₁ = z₂ :=
  Subtype.ext <| funext fun t ↦ congr_fun h ⟨t, Set.mem_univ t⟩

variable {T X : Type*} {Z : Set (T → X)}

/-- Restriction $\llparenthesis S \mid A \rrparenthesis = \{z|_A : z \in S\}$ of a set $S$ of
trajectories in $Z \subseteq X^T$ to a subset $A \subseteq T$. -/
def restrictFunctions (A : Set T) (S : Set ↥Z) : Set (A → X) :=
  (fun z : ↥Z ↦ A.domRestrict z.1) '' S

/-- Definitional unfolding of `restrictFunctions`. -/
theorem restrictFunctions_def (A : Set T) (S : Set ↥Z) :
    restrictFunctions A S = (fun z : ↥Z ↦ A.domRestrict z.1) '' S := by rfl

@[simp, grind =]
theorem mem_restrictFunctions {A : Set T} {S : Set ↥Z} {f : A → X} :
    f ∈ restrictFunctions A S ↔ ∃ z ∈ S, A.domRestrict z.1 = f := Iff.rfl

/-- The restriction to $A$ of any member of $S$ belongs to `restrictFunctions A S`. -/
theorem restrict_mem_restrictFunctions {A : Set T} {S : Set ↥Z} {z : ↥Z} (hz : z ∈ S) :
    A.domRestrict z.1 ∈ restrictFunctions A S :=
  ⟨z, hz, rfl⟩

@[simp]
theorem restrictFunctions_empty (A : Set T) : restrictFunctions A (∅ : Set ↥Z) = ∅ :=
  Set.image_empty _

@[simp]
theorem restrictFunctions_singleton (A : Set T) (z : ↥Z) :
    restrictFunctions A ({z} : Set ↥Z) = {A.domRestrict z.1} :=
  Set.image_singleton

@[simp]
theorem restrictFunctions_nonempty_iff {A : Set T} {S : Set ↥Z} :
    (restrictFunctions A S).Nonempty ↔ S.Nonempty :=
  Set.image_nonempty

@[simp]
theorem restrictFunctions_eq_empty_iff {A : Set T} {S : Set ↥Z} :
    restrictFunctions A S = ∅ ↔ S = ∅ :=
  Set.image_eq_empty

/-- Monotonicity of `restrictFunctions` in the set of trajectories. -/
theorem restrictFunctions_mono {A : Set T} {S₁ S₂ : Set ↥Z} (h : S₁ ⊆ S₂) :
    restrictFunctions A S₁ ⊆ restrictFunctions A S₂ :=
  Set.image_mono h

/-- `restrictFunctions` commutes with binary union. -/
theorem restrictFunctions_union (A : Set T) (S₁ S₂ : Set ↥Z) :
    restrictFunctions A (S₁ ∪ S₂) = restrictFunctions A S₁ ∪ restrictFunctions A S₂ :=
  Set.image_union _ _ _

/-- `restrictFunctions` commutes with arbitrary indexed unions. -/
theorem restrictFunctions_iUnion {ι : Type*} (A : Set T) (S : ι → Set ↥Z) :
    restrictFunctions A (⋃ i, S i) = ⋃ i, restrictFunctions A (S i) :=
  Set.image_iUnion

/-- `restrictFunctions` commutes with bounded indexed unions. -/
theorem restrictFunctions_biUnion {ι : Type*} (A : Set T) (I : Set ι) (S : ι → Set ↥Z) :
    restrictFunctions A (⋃ i ∈ I, S i) = ⋃ i ∈ I, restrictFunctions A (S i) :=
  Set.image_iUnion₂ _ _

/-- If two trajectory sets have the same restrictions on $B$, they have the same restrictions on
every subset $A \subseteq B$. -/
theorem restrictFunctions_eq_of_subset {A B : Set T} (hAB : A ⊆ B) {S₁ S₂ : Set ↥Z}
    (h : restrictFunctions B S₁ = restrictFunctions B S₂) :
    restrictFunctions A S₁ = restrictFunctions A S₂ := by
  ext f
  simp only [mem_restrictFunctions]
  constructor
  · rintro ⟨z₁, hz₁, rfl⟩
    have hB : B.domRestrict z₁.1 ∈ restrictFunctions B S₂ := h ▸ ⟨z₁, hz₁, rfl⟩
    obtain ⟨z₂, hz₂, heq⟩ := hB
    exact ⟨z₂, hz₂, restrict_eq_of_subset hAB heq⟩
  · rintro ⟨z₂, hz₂, rfl⟩
    have hB : B.domRestrict z₂.1 ∈ restrictFunctions B S₁ := h.symm ▸ ⟨z₂, hz₂, rfl⟩
    obtain ⟨z₁, hz₁, heq⟩ := hB
    exact ⟨z₁, hz₁, restrict_eq_of_subset hAB heq⟩

/-- Restricting trajectory sets in $Z$ to `Set.univ` is injective. -/
theorem restrictFunctions_univ_inj {S₁ S₂ : Set ↥Z} :
    restrictFunctions (Set.univ : Set T) S₁ = restrictFunctions (Set.univ : Set T) S₂ ↔
      S₁ = S₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext z
  constructor
  · intro hz
    have hmem : (Set.univ : Set T).domRestrict z.1 ∈ restrictFunctions (Set.univ : Set T) S₂ :=
      h ▸ ⟨z, hz, rfl⟩
    obtain ⟨z', hz', heq⟩ := hmem
    exact eq_of_univ_restrict_eq heq ▸ hz'
  · intro hz
    have hmem : (Set.univ : Set T).domRestrict z.1 ∈ restrictFunctions (Set.univ : Set T) S₁ :=
      h.symm ▸ ⟨z, hz, rfl⟩
    obtain ⟨z', hz', heq⟩ := hmem
    exact eq_of_univ_restrict_eq heq ▸ hz'

end RestrictFunctions

/-! ### 3. Disturbance germs and trajectory germs -/

section Germs

variable {T X Y : Type*} {Ω : Set (T → Y)} {Z : Set (T → X)}

/-- The disturbance germ $\Omega(\omega \mid A) = \{\eta \in \Omega \mid \eta|_A = \omega|_A\}$ of
admissible disturbances agreeing with $\omega$ on $A \subseteq T$. -/
def disturbanceGerm (A : Set T) (ω : ↥Ω) : Set ↥Ω :=
  {η : ↥Ω | A.domRestrict η.1 = A.domRestrict ω.1}

/-- Definitional unfolding of `disturbanceGerm`. -/
theorem disturbanceGerm_def (A : Set T) (ω : ↥Ω) :
    disturbanceGerm A ω = {η : ↥Ω | A.domRestrict η.1 = A.domRestrict ω.1} := by rfl

@[simp, grind =]
theorem mem_disturbanceGerm {A : Set T} {ω η : ↥Ω} :
    η ∈ disturbanceGerm A ω ↔ A.domRestrict η.1 = A.domRestrict ω.1 := Iff.rfl

/-- Every disturbance belongs to its own $A$-germ. -/
theorem self_mem_disturbanceGerm (A : Set T) (ω : ↥Ω) : ω ∈ disturbanceGerm A ω := by rfl

/-- Every disturbance germ is nonempty. -/
theorem disturbanceGerm_nonempty (A : Set T) (ω : ↥Ω) : (disturbanceGerm A ω).Nonempty :=
  ⟨ω, self_mem_disturbanceGerm A ω⟩

/-- Symmetry of membership in a disturbance germ. -/
theorem disturbanceGerm_symm {A : Set T} {ω₁ ω₂ : ↥Ω} (h : ω₁ ∈ disturbanceGerm A ω₂) :
    ω₂ ∈ disturbanceGerm A ω₁ :=
  h.symm

/-- Two disturbances in the same $A$-germ generate identical $A$-germs. -/
theorem disturbanceGerm_eq_of_mem {A : Set T} {ω₁ ω₂ : ↥Ω} (h : ω₁ ∈ disturbanceGerm A ω₂) :
    disturbanceGerm A ω₁ = disturbanceGerm A ω₂ := by
  ext η
  simp only [mem_disturbanceGerm]
  exact ⟨fun hη ↦ hη.trans h, fun hη ↦ hη.trans h.symm⟩

/-- Two $A$-germs coincide if and only if their base disturbances agree on $A$. -/
theorem disturbanceGerm_eq_iff {A : Set T} {ω₁ ω₂ : ↥Ω} :
    disturbanceGerm A ω₁ = disturbanceGerm A ω₂ ↔ A.domRestrict ω₁.1 = A.domRestrict ω₂.1 :=
  ⟨fun h ↦ mem_disturbanceGerm.mp (h ▸ self_mem_disturbanceGerm A ω₁), disturbanceGerm_eq_of_mem⟩

@[simp]
theorem disturbanceGerm_univ (ω : ↥Ω) :
    disturbanceGerm (Set.univ : Set T) ω = {ω} := by
  ext η
  simp only [mem_disturbanceGerm, Set.mem_singleton_iff]
  exact ⟨eq_of_univ_restrict_eq, fun h ↦ h ▸ rfl⟩

@[simp]
theorem disturbanceGerm_empty (ω : ↥Ω) :
    disturbanceGerm (∅ : Set T) ω = Set.univ := by
  ext η
  simp only [mem_disturbanceGerm, Set.mem_univ, iff_true]
  ext ⟨t, ht⟩
  cases ht

/-- Antitonicity of disturbance germs in the observation set $A \subseteq A'$. -/
theorem disturbanceGerm_anti {A A' : Set T} (h : A ⊆ A') (ω : ↥Ω) :
    disturbanceGerm A' ω ⊆ disturbanceGerm A ω :=
  fun _ hη ↦ restrict_eq_of_subset h hη

/-- The $A$-germs of disturbances cover $\Omega$. -/
theorem iUnion_disturbanceGerm (A : Set T) :
    ⋃ ω : ↥Ω, disturbanceGerm A ω = Set.univ :=
  Set.eq_univ_of_forall fun ω ↦ Set.mem_iUnion.mpr ⟨ω, self_mem_disturbanceGerm A ω⟩

/-- Any two disturbance $A$-germs are either disjoint or equal. -/
theorem disjoint_or_eq_disturbanceGerm (A : Set T) (ω₁ ω₂ : ↥Ω) :
    Disjoint (disturbanceGerm A ω₁) (disturbanceGerm A ω₂) ∨
      disturbanceGerm A ω₁ = disturbanceGerm A ω₂ := by
  by_cases h : (disturbanceGerm A ω₁ ∩ disturbanceGerm A ω₂).Nonempty
  · obtain ⟨η, h₁, h₂⟩ := h
    exact Or.inr ((disturbanceGerm_eq_of_mem h₁).symm.trans (disturbanceGerm_eq_of_mem h₂))
  · exact Or.inl (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

/-- For every subset $A \subseteq T$, the family of disturbance germs
$\{\Omega(\omega \mid A) \mid \omega \in \Omega\}$ forms a set-theoretic partition of $\Omega$. -/
theorem isPartition_range_disturbanceGerm (A : Set T) :
    Setoid.IsPartition (Set.range (disturbanceGerm (Ω := Ω) A)) := by
  have hclasses : Set.range (disturbanceGerm (Ω := Ω) A) =
      (Setoid.ker (fun η : ↥Ω ↦ A.domRestrict η.1)).classes := by
    ext s
    simp only [Set.mem_range, Setoid.classes, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ω, hω⟩ ↦ ⟨ω, hω.symm⟩, fun ⟨ω, hω⟩ ↦ ⟨ω, hω.symm⟩⟩
  rw [hclasses]
  exact Setoid.isPartition_classes _

/-- The trajectory germ $Z(z \mid A) = \{g \in Z \mid g|_A = z|_A\}$ of trajectories agreeing with
$z$ on $A \subseteq T$. -/
def trajectoryGerm (A : Set T) (z : ↥Z) : Set ↥Z :=
  {g : ↥Z | A.domRestrict g.1 = A.domRestrict z.1}

/-- Definitional unfolding of `trajectoryGerm`. -/
theorem trajectoryGerm_def (A : Set T) (z : ↥Z) :
    trajectoryGerm A z = {g : ↥Z | A.domRestrict g.1 = A.domRestrict z.1} := by rfl

@[simp, grind =]
theorem mem_trajectoryGerm {A : Set T} {z g : ↥Z} :
    g ∈ trajectoryGerm A z ↔ A.domRestrict g.1 = A.domRestrict z.1 := Iff.rfl

/-- Every trajectory belongs to its own $A$-germ. -/
theorem self_mem_trajectoryGerm (A : Set T) (z : ↥Z) : z ∈ trajectoryGerm A z := by rfl

/-- Every trajectory germ is nonempty. -/
theorem trajectoryGerm_nonempty (A : Set T) (z : ↥Z) : (trajectoryGerm A z).Nonempty :=
  ⟨z, self_mem_trajectoryGerm A z⟩

/-- Symmetry of membership in a trajectory germ. -/
theorem trajectoryGerm_symm {A : Set T} {z₁ z₂ : ↥Z} (h : z₁ ∈ trajectoryGerm A z₂) :
    z₂ ∈ trajectoryGerm A z₁ :=
  h.symm

/-- Two trajectories in the same $A$-germ generate identical $A$-germs. -/
theorem trajectoryGerm_eq_of_mem {A : Set T} {z₁ z₂ : ↥Z} (h : z₁ ∈ trajectoryGerm A z₂) :
    trajectoryGerm A z₁ = trajectoryGerm A z₂ := by
  ext g
  simp only [mem_trajectoryGerm]
  exact ⟨fun hg ↦ hg.trans h, fun hg ↦ hg.trans h.symm⟩

/-- Two trajectory $A$-germs coincide if and only if their base trajectories agree on $A$. -/
theorem trajectoryGerm_eq_iff {A : Set T} {z₁ z₂ : ↥Z} :
    trajectoryGerm A z₁ = trajectoryGerm A z₂ ↔ A.domRestrict z₁.1 = A.domRestrict z₂.1 :=
  ⟨fun h ↦ mem_trajectoryGerm.mp (h ▸ self_mem_trajectoryGerm A z₁), trajectoryGerm_eq_of_mem⟩

/-- Antitonicity of trajectory germs in the observation set $A \subseteq A'$. -/
theorem trajectoryGerm_anti {A A' : Set T} (h : A ⊆ A') (z : ↥Z) :
    trajectoryGerm A' z ⊆ trajectoryGerm A z :=
  fun _ hg ↦ restrict_eq_of_subset h hg

@[simp]
theorem trajectoryGerm_univ (z : ↥Z) :
    trajectoryGerm (Set.univ : Set T) z = {z} := by
  ext g
  simp only [mem_trajectoryGerm, Set.mem_singleton_iff]
  exact ⟨eq_of_univ_restrict_eq, fun h ↦ h ▸ rfl⟩

@[simp]
theorem trajectoryGerm_empty (z : ↥Z) :
    trajectoryGerm (∅ : Set T) z = Set.univ := by
  ext g
  simp only [mem_trajectoryGerm, Set.mem_univ, iff_true]
  ext ⟨t, ht⟩
  cases ht

/-- Membership in $S \cap Z(z \mid A)$ means belonging to $S$ and agreeing with $z$ on $A$. -/
theorem mem_inter_trajectoryGerm_iff {S : Set ↥Z} {A : Set T} {z g : ↥Z} :
    g ∈ S ∩ trajectoryGerm A z ↔ g ∈ S ∧ A.domRestrict g.1 = A.domRestrict z.1 :=
  Iff.rfl

/-- A trajectory set $S$ meets the germ $Z(z \mid A)$ if and only if $z|_A$ belongs to the
restricted set $\llparenthesis S \mid A \rrparenthesis$. -/
theorem inter_trajectoryGerm_nonempty_iff {S : Set ↥Z} {A : Set T} {z : ↥Z} :
    (S ∩ trajectoryGerm A z).Nonempty ↔ A.domRestrict z.1 ∈ restrictFunctions A S := Iff.rfl

end Germs

/-! ### 4. Pointwise order, union, and intersection on multifunctions -/

section MultifunctionLattice

variable {T X Y : Type*} {Ω : Set (T → Y)} {Z : Set (T → X)}

/-- Pointwise inclusion partial order $\alpha \sqsubseteq \beta$ on multifunctions
$\Omega \to \mathcal{P}(Z)$. -/
theorem multifunction_le_iff {α β : ↥Ω → Set ↥Z} :
    α ≤ β ↔ ∀ ω, α ω ⊆ β ω := Iff.rfl

/-- Pointwise evaluation of the supremum $\bigvee_{z \in M} z$ of a family of multifunctions as
the union $\bigcup_{z \in M} z(\omega)$. -/
theorem sSup_multifunction_apply (M : Set (↥Ω → Set ↥Z)) (ω : ↥Ω) :
    sSup M ω = ⋃ z ∈ M, z ω := by
  ext g
  simp only [sSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion, Subtype.exists, exists_prop]

/-- Pointwise evaluation of the infimum $\bigwedge_{z \in M} z$ of a family of multifunctions as
the intersection $\bigcap_{z \in M} z(\omega)$. -/
theorem sInf_multifunction_apply (M : Set (↥Ω → Set ↥Z)) (ω : ↥Ω) :
    sInf M ω = ⋂ z ∈ M, z ω := by
  ext g
  simp only [sInf_apply, Set.iInf_eq_iInter, Set.mem_iInter, Subtype.forall]

end MultifunctionLattice

/-! ### 5. Non-anticipative and partially non-anticipative multifunctions -/

section NonAnticipative

variable {T X Y : Type*} {Ω : Set (T → Y)} {Z : Set (T → X)}

/-- A multifunction $z : \Omega \to \mathcal{P}(Z)$ is $A$-non-anticipative if agreement of two
disturbances on $A$ implies equality of the restricted trajectory sets
$\llparenthesis z(\omega_1) \mid A \rrparenthesis =
\llparenthesis z(\omega_2) \mid A \rrparenthesis$. -/
def IsSingleNonAnticipative (A : Set T) (z : ↥Ω → Set ↥Z) : Prop :=
  ∀ ω₁ ω₂ : ↥Ω, A.domRestrict ω₁.1 = A.domRestrict ω₂.1 →
    restrictFunctions A (z ω₁) = restrictFunctions A (z ω₂)

/-- Definitional characterization of `IsSingleNonAnticipative`. -/
theorem isSingleNonAnticipative_def (A : Set T) (z : ↥Ω → Set ↥Z) :
    IsSingleNonAnticipative A z ↔
      ∀ ω₁ ω₂ : ↥Ω, A.domRestrict ω₁.1 = A.domRestrict ω₂.1 →
        restrictFunctions A (z ω₁) = restrictFunctions A (z ω₂) := Iff.rfl

/-- Elimination rule for `IsSingleNonAnticipative`. -/
theorem IsSingleNonAnticipative.restrictFunctions_eq {A : Set T} {z : ↥Ω → Set ↥Z}
    (hz : IsSingleNonAnticipative A z) {ω₁ ω₂ : ↥Ω}
    (hω : A.domRestrict ω₁.1 = A.domRestrict ω₂.1) :
    restrictFunctions A (z ω₁) = restrictFunctions A (z ω₂) :=
  hz ω₁ ω₂ hω

/-- Characterization of $A$-non-anticipativity in terms of disturbance $A$-germs
$\omega' \in \Omega(\omega \mid A)$. -/
theorem isSingleNonAnticipative_iff_mem_disturbanceGerm {A : Set T} {z : ↥Ω → Set ↥Z} :
    IsSingleNonAnticipative A z ↔
      ∀ ω : ↥Ω, ∀ ω' ∈ disturbanceGerm A ω,
        restrictFunctions A (z ω) = restrictFunctions A (z ω') :=
  ⟨fun h ω ω' hω' ↦ h ω ω' hω'.symm, fun h ω₁ ω₂ h₁₂ ↦ h ω₁ ω₂ h₁₂.symm⟩

@[simp]
theorem isSingleNonAnticipative_univ (z : ↥Ω → Set ↥Z) :
    IsSingleNonAnticipative (Set.univ : Set T) z :=
  fun _ _ h ↦ by rw [eq_of_univ_restrict_eq h]

@[simp]
theorem isSingleNonAnticipative_bot (A : Set T) :
    IsSingleNonAnticipative A (⊥ : ↥Ω → Set ↥Z) :=
  fun _ _ _ ↦ rfl

/-- Every constant multifunction is $A$-non-anticipative. -/
theorem isSingleNonAnticipative_const (A : Set T) (S : Set ↥Z) :
    IsSingleNonAnticipative A (fun _ : ↥Ω ↦ S) :=
  fun _ _ _ ↦ rfl

/-- A multifunction $z : \Omega \to \mathcal{P}(Z)$ is $\mathcal{H}$-non-anticipative if it is
$A$-non-anticipative for every observation set $A \in \mathcal{H}$. -/
def IsNonAnticipativeOn (ℋ : Set (Set T)) (z : ↥Ω → Set ↥Z) : Prop :=
  ∀ A ∈ ℋ, IsSingleNonAnticipative A z

/-- Definitional characterization of `IsNonAnticipativeOn`. -/
theorem isNonAnticipativeOn_def (ℋ : Set (Set T)) (z : ↥Ω → Set ↥Z) :
    IsNonAnticipativeOn ℋ z ↔ ∀ A ∈ ℋ, IsSingleNonAnticipative A z := Iff.rfl

/-- Elimination rule extracting $A$-non-anticipativity at $A \in \mathcal{H}$. -/
theorem IsNonAnticipativeOn.isSingleNonAnticipative {ℋ : Set (Set T)} {z : ↥Ω → Set ↥Z}
    (hz : IsNonAnticipativeOn ℋ z) {A : Set T} (hA : A ∈ ℋ) :
    IsSingleNonAnticipative A z :=
  hz A hA

@[simp]
theorem isNonAnticipativeOn_singleton (A : Set T) (z : ↥Ω → Set ↥Z) :
    IsNonAnticipativeOn {A} z ↔ IsSingleNonAnticipative A z :=
  Set.forall_mem_singleton

@[simp]
theorem isNonAnticipativeOn_empty (z : ↥Ω → Set ↥Z) :
    IsNonAnticipativeOn (∅ : Set (Set T)) z :=
  fun _ hA ↦ False.elim hA

@[simp]
theorem isNonAnticipativeOn_insert (A : Set T) (ℋ : Set (Set T)) (z : ↥Ω → Set ↥Z) :
    IsNonAnticipativeOn (insert A ℋ) z ↔
      IsSingleNonAnticipative A z ∧ IsNonAnticipativeOn ℋ z :=
  Set.forall_mem_insert

@[simp]
theorem isNonAnticipativeOn_union (ℋ₁ ℋ₂ : Set (Set T)) (z : ↥Ω → Set ↥Z) :
    IsNonAnticipativeOn (ℋ₁ ∪ ℋ₂) z ↔
      IsNonAnticipativeOn ℋ₁ z ∧ IsNonAnticipativeOn ℋ₂ z :=
  Set.forall_mem_union

@[simp]
theorem isNonAnticipativeOn_range {ι : Type*} (H : ι → Set T) (z : ↥Ω → Set ↥Z) :
    IsNonAnticipativeOn (Set.range H) z ↔ ∀ i, IsSingleNonAnticipative (H i) z :=
  Set.forall_mem_range

@[simp]
theorem isNonAnticipativeOn_image {ι : Type*} (H : ι → Set T) (s : Set ι) (z : ↥Ω → Set ↥Z) :
    IsNonAnticipativeOn (H '' s) z ↔ ∀ i ∈ s, IsSingleNonAnticipative (H i) z :=
  Set.forall_mem_image

@[simp]
theorem isNonAnticipativeOn_bot (ℋ : Set (Set T)) :
    IsNonAnticipativeOn ℋ (⊥ : ↥Ω → Set ↥Z) :=
  fun A _ ↦ isSingleNonAnticipative_bot A

/-- Every constant multifunction is $\mathcal{H}$-non-anticipative. -/
theorem isNonAnticipativeOn_const (ℋ : Set (Set T)) (S : Set ↥Z) :
    IsNonAnticipativeOn ℋ (fun _ : ↥Ω ↦ S) :=
  fun A _ ↦ isSingleNonAnticipative_const A S

/-- Antitonicity of `IsNonAnticipativeOn` in the family $\mathcal{H}$ of observation sets. -/
theorem IsNonAnticipativeOn.mono {ℋ ℋ' : Set (Set T)} (h : ℋ ⊆ ℋ') {z : ↥Ω → Set ↥Z}
    (hz : IsNonAnticipativeOn ℋ' z) : IsNonAnticipativeOn ℋ z :=
  fun A hA ↦ hz A (h hA)

/-- The set $\mathbf{N}_{(\mathcal{H})}$ of all $\mathcal{H}$-non-anticipative multifunctions from
$\Omega$ to $\mathcal{P}(Z)$. -/
def nonAnticipativeSet (Ω : Set (T → Y)) (Z : Set (T → X)) (ℋ : Set (Set T)) :
    Set (↥Ω → Set ↥Z) :=
  {z | IsNonAnticipativeOn ℋ z}

/-- Definitional unfolding of `nonAnticipativeSet`. -/
theorem nonAnticipativeSet_def (Ω : Set (T → Y)) (Z : Set (T → X)) (ℋ : Set (Set T)) :
    nonAnticipativeSet Ω Z ℋ = {z | IsNonAnticipativeOn ℋ z} := by rfl

@[simp, grind =]
theorem mem_nonAnticipativeSet {ℋ : Set (Set T)} {z : ↥Ω → Set ↥Z} :
    z ∈ nonAnticipativeSet Ω Z ℋ ↔ IsNonAnticipativeOn ℋ z := Iff.rfl

@[simp]
theorem nonAnticipativeSet_empty (Ω : Set (T → Y)) (Z : Set (T → X)) :
    nonAnticipativeSet Ω Z ∅ = Set.univ :=
  Set.eq_univ_of_forall isNonAnticipativeOn_empty

/-- Decomposition
$\mathbf{N}_{(\mathcal{H})} = \bigcap_{A \in \mathcal{H}} \mathbf{N}_{(\{A\})}$. -/
theorem nonAnticipativeSet_eq_biInter (Ω : Set (T → Y)) (Z : Set (T → X)) (ℋ : Set (Set T)) :
    nonAnticipativeSet Ω Z ℋ = ⋂ A ∈ ℋ, nonAnticipativeSet Ω Z {A} := by
  ext z
  simp only [mem_nonAnticipativeSet, Set.mem_iInter, isNonAnticipativeOn_singleton]
  rfl

/-- Antitonicity of `nonAnticipativeSet` in the family $\mathcal{H}$. -/
theorem nonAnticipativeSet_anti {ℋ ℋ' : Set (Set T)} (h : ℋ ⊆ ℋ') :
    nonAnticipativeSet Ω Z ℋ' ⊆ nonAnticipativeSet Ω Z ℋ :=
  fun _ hz ↦ hz.mono h

/-- The set $\mathbf{N}^0_{(\mathcal{H})}$ of all nonempty-valued $\mathcal{H}$-non-anticipative
multifunctions from $\Omega$ to $\mathcal{P}(Z)$. -/
def nonemptyNonAnticipativeSet (Ω : Set (T → Y)) (Z : Set (T → X)) (ℋ : Set (Set T)) :
    Set (↥Ω → Set ↥Z) :=
  {z ∈ nonAnticipativeSet Ω Z ℋ | effectiveDom z = Set.univ}

/-- Definitional unfolding of `nonemptyNonAnticipativeSet`. -/
theorem nonemptyNonAnticipativeSet_def (Ω : Set (T → Y)) (Z : Set (T → X)) (ℋ : Set (Set T)) :
    nonemptyNonAnticipativeSet Ω Z ℋ =
      {z ∈ nonAnticipativeSet Ω Z ℋ | effectiveDom z = Set.univ} := by rfl

@[simp, grind =]
theorem mem_nonemptyNonAnticipativeSet {ℋ : Set (Set T)} {z : ↥Ω → Set ↥Z} :
    z ∈ nonemptyNonAnticipativeSet Ω Z ℋ ↔
      IsNonAnticipativeOn ℋ z ∧ effectiveDom z = Set.univ := Iff.rfl

/-- Every nonempty-valued $\mathcal{H}$-non-anticipative multifunction belongs to
`nonAnticipativeSet Ω Z ℋ`. -/
theorem nonemptyNonAnticipativeSet_subset_nonAnticipativeSet
    (Ω : Set (T → Y)) (Z : Set (T → X)) (ℋ : Set (Set T)) :
    nonemptyNonAnticipativeSet Ω Z ℋ ⊆ nonAnticipativeSet Ω Z ℋ :=
  fun _ hz ↦ hz.1

/-- For a nonempty family $\mathcal{H}$,
$\mathbf{N}^0_{(\mathcal{H})} = \bigcap_{A \in \mathcal{H}} \mathbf{N}^0_{(\{A\})}$. -/
theorem nonemptyNonAnticipativeSet_eq_biInter (Ω : Set (T → Y)) (Z : Set (T → X))
    {ℋ : Set (Set T)} (hℋ : ℋ.Nonempty) :
    nonemptyNonAnticipativeSet Ω Z ℋ = ⋂ A ∈ ℋ, nonemptyNonAnticipativeSet Ω Z {A} := by
  ext z
  simp only [mem_nonemptyNonAnticipativeSet, Set.mem_iInter, isNonAnticipativeOn_singleton]
  refine ⟨fun ⟨hz, hdom⟩ A hA ↦ ⟨hz A hA, hdom⟩, fun h ↦ ?_⟩
  obtain ⟨A₀, hA₀⟩ := hℋ
  exact ⟨fun A hA ↦ (h A hA).1, (h A₀ hA₀).2⟩

/-- Antitonicity of `nonemptyNonAnticipativeSet` in the family $\mathcal{H}$. -/
theorem nonemptyNonAnticipativeSet_anti {ℋ ℋ' : Set (Set T)} (h : ℋ ⊆ ℋ') :
    nonemptyNonAnticipativeSet Ω Z ℋ' ⊆ nonemptyNonAnticipativeSet Ω Z ℋ :=
  fun _ hz ↦ ⟨hz.1.mono h, hz.2⟩

/-- The diagonal singleton multifunction $\omega \mapsto \{\omega\}$ is nonempty-valued and
$\mathcal{H}$-non-anticipative for every observation family $\mathcal{H}$. -/
theorem singleton_mem_nonemptyNonAnticipativeSet (Ω : Set (T → Y)) (ℋ : Set (Set T)) :
    (fun ω : ↥Ω ↦ ({ω} : Set ↥Ω)) ∈ nonemptyNonAnticipativeSet Ω Ω ℋ := by
  refine ⟨fun A _ ω₁ ω₂ hω ↦ ?_, effectiveDom_eq_univ_iff.mpr fun ω ↦ Set.singleton_nonempty ω⟩
  rw [restrictFunctions_singleton, restrictFunctions_singleton, hω]

/-- The set $\mathbf{N}_{(\mathcal{H})}[\alpha]$ of all $\mathcal{H}$-non-anticipative
multiselectors of a multifunction $\alpha : \Omega \to \mathcal{P}(Z)$. -/
def multiselectors (ℋ : Set (Set T)) (α : ↥Ω → Set ↥Z) : Set (↥Ω → Set ↥Z) :=
  {z ∈ nonAnticipativeSet Ω Z ℋ | z ≤ α}

/-- Definitional unfolding of `multiselectors`. -/
theorem multiselectors_def (ℋ : Set (Set T)) (α : ↥Ω → Set ↥Z) :
    multiselectors ℋ α = {z ∈ nonAnticipativeSet Ω Z ℋ | z ≤ α} := by rfl

@[simp, grind =]
theorem mem_multiselectors {ℋ : Set (Set T)} {α z : ↥Ω → Set ↥Z} :
    z ∈ multiselectors ℋ α ↔ IsNonAnticipativeOn ℋ z ∧ z ≤ α := Iff.rfl

/-- The empty-valued multifunction $\bot$ is always an $\mathcal{H}$-non-anticipative
multiselector of $\alpha$. -/
theorem bot_mem_multiselectors (ℋ : Set (Set T)) (α : ↥Ω → Set ↥Z) :
    (⊥ : ↥Ω → Set ↥Z) ∈ multiselectors ℋ α :=
  ⟨isNonAnticipativeOn_bot ℋ, bot_le⟩

/-- The set of $\mathcal{H}$-non-anticipative multiselectors of any multifunction is nonempty. -/
theorem multiselectors_nonempty (ℋ : Set (Set T)) (α : ↥Ω → Set ↥Z) :
    (multiselectors ℋ α).Nonempty :=
  ⟨⊥, bot_mem_multiselectors ℋ α⟩

/-- Antitonicity of `multiselectors` in the observation family $\mathcal{H}$. -/
theorem multiselectors_anti_left {ℋ ℋ' : Set (Set T)} (h : ℋ ⊆ ℋ') (α : ↥Ω → Set ↥Z) :
    multiselectors ℋ' α ⊆ multiselectors ℋ α :=
  fun _ hz ↦ ⟨hz.1.mono h, hz.2⟩

/-- Monotonicity of `multiselectors` in the target multifunction $\alpha$. -/
theorem multiselectors_mono_right (ℋ : Set (Set T)) {α β : ↥Ω → Set ↥Z} (h : α ≤ β) :
    multiselectors ℋ α ⊆ multiselectors ℋ β :=
  fun _ hz ↦ ⟨hz.1, hz.2.trans h⟩

@[simp]
theorem multiselectors_top (ℋ : Set (Set T)) :
    multiselectors ℋ (⊤ : ↥Ω → Set ↥Z) = nonAnticipativeSet Ω Z ℋ := by
  ext z
  simp only [mem_multiselectors, le_top, and_true, mem_nonAnticipativeSet]

@[simp]
theorem multiselectors_bot (ℋ : Set (Set T)) :
    multiselectors ℋ (⊥ : ↥Ω → Set ↥Z) = {⊥} := by
  ext z
  simp only [mem_multiselectors, le_bot_iff, Set.mem_singleton_iff, and_iff_right_iff_imp]
  rintro rfl
  exact isNonAnticipativeOn_bot ℋ

/-- The set $\mathbf{N}^0_{(\mathcal{H})}[\alpha]$ of all nonempty-valued
$\mathcal{H}$-non-anticipative multiselectors of a multifunction
$\alpha : \Omega \to \mathcal{P}(Z)$. -/
def nonemptyMultiselectors (ℋ : Set (Set T)) (α : ↥Ω → Set ↥Z) : Set (↥Ω → Set ↥Z) :=
  {z ∈ nonemptyNonAnticipativeSet Ω Z ℋ | z ≤ α}

/-- Definitional unfolding of `nonemptyMultiselectors`. -/
theorem nonemptyMultiselectors_def (ℋ : Set (Set T)) (α : ↥Ω → Set ↥Z) :
    nonemptyMultiselectors ℋ α = {z ∈ nonemptyNonAnticipativeSet Ω Z ℋ | z ≤ α} := by rfl

@[simp, grind =]
theorem mem_nonemptyMultiselectors {ℋ : Set (Set T)} {α z : ↥Ω → Set ↥Z} :
    z ∈ nonemptyMultiselectors ℋ α ↔
      IsNonAnticipativeOn ℋ z ∧ effectiveDom z = Set.univ ∧ z ≤ α := by
  simp only [nonemptyMultiselectors, Set.mem_ofPred_eq, mem_nonemptyNonAnticipativeSet, and_assoc]

/-- Every nonempty-valued multiselector is in particular a multiselector. -/
theorem nonemptyMultiselectors_subset_multiselectors (ℋ : Set (Set T)) (α : ↥Ω → Set ↥Z) :
    nonemptyMultiselectors ℋ α ⊆ multiselectors ℋ α :=
  fun _ hz ↦ ⟨hz.1.1, hz.2⟩

/-- Antitonicity $\mathcal{H} \subseteq \mathcal{H}' \Rightarrow
\mathbf{N}^0_{(\mathcal{H}')}[\alpha] \subseteq \mathbf{N}^0_{(\mathcal{H})}[\alpha]$ of
nonempty-valued multiselectors in the observation family. -/
theorem nonemptyMultiselectors_anti_left {ℋ ℋ' : Set (Set T)} (h : ℋ ⊆ ℋ') (α : ↥Ω → Set ↥Z) :
    nonemptyMultiselectors ℋ' α ⊆ nonemptyMultiselectors ℋ α :=
  fun _ hz ↦ ⟨⟨hz.1.1.mono h, hz.1.2⟩, hz.2⟩

/-- Monotonicity of `nonemptyMultiselectors` in the target multifunction $\alpha$. -/
theorem nonemptyMultiselectors_mono_right (ℋ : Set (Set T)) {α β : ↥Ω → Set ↥Z} (h : α ≤ β) :
    nonemptyMultiselectors ℋ α ⊆ nonemptyMultiselectors ℋ β :=
  fun _ hz ↦ ⟨hz.1, hz.2.trans h⟩

@[simp]
theorem nonemptyMultiselectors_top (ℋ : Set (Set T)) :
    nonemptyMultiselectors ℋ (⊤ : ↥Ω → Set ↥Z) = nonemptyNonAnticipativeSet Ω Z ℋ := by
  ext z
  simp only [nonemptyMultiselectors, Set.mem_ofPred_eq, le_top, and_true]

end NonAnticipative

/-! ### 6. Closure of multiselectors under pointwise suprema -/

section SupMultiselectors

variable {T X Y : Type*} {Ω : Set (T → Y)} {Z : Set (T → X)}

/-- Any family of multiselectors of $\alpha$ has pointwise supremum bounded above by $\alpha$. -/
theorem sSup_le_of_subset_multiselectors {ℋ : Set (Set T)} {α : ↥Ω → Set ↥Z}
    {M : Set (↥Ω → Set ↥Z)} (hM : M ⊆ multiselectors ℋ α) : sSup M ≤ α :=
  sSup_le fun _ hz ↦ (hM hz).2

/-- Any nonempty family of multiselectors of $\alpha$ has pointwise infimum bounded above by
$\alpha$. -/
theorem sInf_le_of_subset_multiselectors {ℋ : Set (Set T)} {α : ↥Ω → Set ↥Z}
    {M : Set (↥Ω → Set ↥Z)} (hM : M ⊆ multiselectors ℋ α) (hne : M.Nonempty) : sInf M ≤ α :=
  let ⟨_, hz⟩ := hne
  sInf_le_of_le hz (hM hz).2

/-- Pointwise supremum preserves $A$-non-anticipativity. -/
theorem isSingleNonAnticipative_sSup {A : Set T} {M : Set (↥Ω → Set ↥Z)}
    (hM : ∀ z ∈ M, IsSingleNonAnticipative A z) : IsSingleNonAnticipative A (sSup M) := by
  intro ω₁ ω₂ hω
  rw [sSup_multifunction_apply, sSup_multifunction_apply, restrictFunctions_biUnion,
    restrictFunctions_biUnion]
  exact Set.iUnion₂_congr fun z hz ↦ hM z hz ω₁ ω₂ hω

/-- Pointwise supremum preserves $\mathcal{H}$-non-anticipativity. -/
theorem isNonAnticipativeOn_sSup {ℋ : Set (Set T)} {M : Set (↥Ω → Set ↥Z)}
    (hM : ∀ z ∈ M, IsNonAnticipativeOn ℋ z) : IsNonAnticipativeOn ℋ (sSup M) :=
  fun A hA ↦ isSingleNonAnticipative_sSup fun z hz ↦ hM z hz A hA

/-- The set $\mathbf{N}_{(\mathcal{H})}$ of $\mathcal{H}$-non-anticipative multifunctions is
closed under arbitrary pointwise suprema. -/
theorem sSup_mem_nonAnticipativeSet {ℋ : Set (Set T)} {M : Set (↥Ω → Set ↥Z)}
    (hM : M ⊆ nonAnticipativeSet Ω Z ℋ) : sSup M ∈ nonAnticipativeSet Ω Z ℋ :=
  isNonAnticipativeOn_sSup hM

/-- The set $\mathbf{N}_{(\mathcal{H})}[\alpha]$ of $\mathcal{H}$-non-anticipative multiselectors
of $\alpha$ is closed under arbitrary pointwise suprema. -/
theorem sSup_mem_multiselectors {ℋ : Set (Set T)} {α : ↥Ω → Set ↥Z} {M : Set (↥Ω → Set ↥Z)}
    (hM : M ⊆ multiselectors ℋ α) : sSup M ∈ multiselectors ℋ α :=
  ⟨sSup_mem_nonAnticipativeSet fun _ hz ↦ (hM hz).1, sSup_le_of_subset_multiselectors hM⟩

/-- If every $\omega \in \Omega$ admits some multiselector $z \in M$ with $z(\omega) \neq
\varnothing$, then the pointwise supremum $\bigvee_{z \in M} z$ belongs to
$\mathbf{N}^0_{(\mathcal{H})}[\alpha]$. -/
theorem sSup_mem_nonemptyMultiselectors {ℋ : Set (Set T)} {α : ↥Ω → Set ↥Z}
    {M : Set (↥Ω → Set ↥Z)} (hM : M ⊆ multiselectors ℋ α)
    (hdom : ∀ ω : ↥Ω, ∃ z ∈ M, (z ω).Nonempty) :
    sSup M ∈ nonemptyMultiselectors ℋ α := by
  have hsup := sSup_mem_multiselectors hM
  refine ⟨⟨hsup.1, effectiveDom_eq_univ_iff.mpr fun ω ↦ ?_⟩, hsup.2⟩
  obtain ⟨z, hzM, hne⟩ := hdom ω
  rw [sSup_multifunction_apply]
  exact hne.mono (Set.subset_biUnion_of_mem hzM)

/-- The pointwise supremum $\bigvee_{z \in \mathbf{N}_{(\mathcal{H})}[\alpha]} z$ is the
$\sqsubseteq$-greatest element $\top_{\mathbf{N}_{(\mathcal{H})}[\alpha]}$ of
$\mathbf{N}_{(\mathcal{H})}[\alpha]$. -/
theorem isGreatest_multiselectors_sSup (ℋ : Set (Set T)) (α : ↥Ω → Set ↥Z) :
    IsGreatest (multiselectors ℋ α) (sSup (multiselectors ℋ α)) :=
  ⟨sSup_mem_multiselectors Set.Subset.rfl, fun _ hz ↦ le_sSup hz⟩

end SupMultiselectors

/-! ### 7. Compact real time interval and prefix filtration -/

section IntervalFiltration

/-- Prefix subinterval $[t_0, \tau] \cap [t_0, \vartheta]$ viewed as a subset of the compact real
time interval $T = [t_0, \vartheta]$. -/
def prefixInterval (t₀ ϑ τ : ℝ) : Set (Set.Icc t₀ ϑ) :=
  {t : Set.Icc t₀ ϑ | t.1 ≤ τ}

/-- Definitional unfolding of `prefixInterval`. -/
theorem prefixInterval_def (t₀ ϑ τ : ℝ) :
    prefixInterval t₀ ϑ τ = {t : Set.Icc t₀ ϑ | t.1 ≤ τ} := by rfl

@[simp, grind =]
theorem mem_prefixInterval {t₀ ϑ τ : ℝ} {t : Set.Icc t₀ ϑ} :
    t ∈ prefixInterval t₀ ϑ τ ↔ t.1 ≤ τ := Iff.rfl

/-- Monotonicity of `prefixInterval t₀ ϑ` in the right endpoint $\tau$. -/
theorem prefixInterval_mono {t₀ ϑ τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂) :
    prefixInterval t₀ ϑ τ₁ ⊆ prefixInterval t₀ ϑ τ₂ :=
  fun _ ht ↦ ht.trans h

/-- For $\tau_1 \in [t_0, \vartheta]$, inclusion of prefix subintervals characterizes the order
$\tau_1 \le \tau_2$. -/
theorem prefixInterval_subset_iff {t₀ ϑ τ₁ τ₂ : ℝ} (h₁ : τ₁ ∈ Set.Icc t₀ ϑ) :
    prefixInterval t₀ ϑ τ₁ ⊆ prefixInterval t₀ ϑ τ₂ ↔ τ₁ ≤ τ₂ :=
  ⟨fun h ↦ mem_prefixInterval.mp (h (mem_prefixInterval (t := ⟨τ₁, h₁⟩) |>.mpr le_rfl)),
    prefixInterval_mono⟩

/-- Equality of prefix subintervals for endpoints $\tau_1, \tau_2 \in [t_0, \vartheta]$. -/
theorem prefixInterval_eq_iff {t₀ ϑ τ₁ τ₂ : ℝ} (h₁ : τ₁ ∈ Set.Icc t₀ ϑ)
    (h₂ : τ₂ ∈ Set.Icc t₀ ϑ) :
    prefixInterval t₀ ϑ τ₁ = prefixInterval t₀ ϑ τ₂ ↔ τ₁ = τ₂ :=
  ⟨fun h ↦ le_antisymm ((prefixInterval_subset_iff h₁).mp h.subset)
      ((prefixInterval_subset_iff h₂).mp h.symm.subset),
    fun h ↦ h ▸ rfl⟩

/-- Injectivity of `prefixInterval t₀ ϑ` on $[t_0, \vartheta]$. -/
theorem prefixInterval_injOn (t₀ ϑ : ℝ) :
    Set.InjOn (prefixInterval t₀ ϑ) (Set.Icc t₀ ϑ) :=
  fun _ h₁ _ h₂ h ↦ (prefixInterval_eq_iff h₁ h₂).mp h

/-- Nonemptiness of the prefix subinterval $[t_0, \tau]$ inside $[t_0, \vartheta]$ when
$t_0 \le \vartheta$ and $t_0 \le \tau$. -/
theorem prefixInterval_nonempty {t₀ ϑ τ : ℝ} (ht₀ : t₀ ≤ ϑ) (hτ : t₀ ≤ τ) :
    (prefixInterval t₀ ϑ τ).Nonempty :=
  ⟨⟨t₀, le_rfl, ht₀⟩, hτ⟩

/-- At the initial instant $\tau = t_0 \le \vartheta$, the prefix subinterval reduces to the
singleton $\{t_0\}$. -/
theorem prefixInterval_left {t₀ ϑ : ℝ} (h : t₀ ≤ ϑ) :
    prefixInterval t₀ ϑ t₀ = {⟨t₀, le_rfl, h⟩} := by
  ext ⟨t, ht₀, htϑ⟩
  simp only [mem_prefixInterval, Set.mem_singleton_iff]
  exact ⟨fun ht ↦ Subtype.ext (le_antisymm ht ht₀), fun ht ↦ (congr_arg Subtype.val ht).le⟩

@[simp]
theorem prefixInterval_right (t₀ ϑ : ℝ) :
    prefixInterval t₀ ϑ ϑ = Set.univ :=
  Set.eq_univ_of_forall fun t ↦ t.2.2

/-- The standard prefix filtration $\mathcal{T} = \{[t_0, \tau] : \tau \in [t_0, \vartheta]\}$ on
the compact time interval $[t_0, \vartheta]$. -/
def intervalFiltration (t₀ ϑ : ℝ) : Set (Set (Set.Icc t₀ ϑ)) :=
  prefixInterval t₀ ϑ '' Set.Icc t₀ ϑ

/-- Definitional unfolding of `intervalFiltration`. -/
theorem intervalFiltration_def (t₀ ϑ : ℝ) :
    intervalFiltration t₀ ϑ = prefixInterval t₀ ϑ '' Set.Icc t₀ ϑ := by rfl

@[simp, grind =]
theorem mem_intervalFiltration {t₀ ϑ : ℝ} {A : Set (Set.Icc t₀ ϑ)} :
    A ∈ intervalFiltration t₀ ϑ ↔ ∃ τ ∈ Set.Icc t₀ ϑ, prefixInterval t₀ ϑ τ = A := Iff.rfl

/-- Every $\tau \in [t_0, \vartheta]$ defines a member `prefixInterval t₀ ϑ τ` of
`intervalFiltration t₀ ϑ`. -/
theorem prefixInterval_mem_intervalFiltration {t₀ ϑ τ : ℝ} (hτ : τ ∈ Set.Icc t₀ ϑ) :
    prefixInterval t₀ ϑ τ ∈ intervalFiltration t₀ ϑ :=
  ⟨τ, hτ, rfl⟩

/-- The prefix filtration on $[t_0, \vartheta]$ is nonempty whenever $t_0 \le \vartheta$. -/
theorem intervalFiltration_nonempty {t₀ ϑ : ℝ} (h : t₀ ≤ ϑ) :
    (intervalFiltration t₀ ϑ).Nonempty :=
  ⟨prefixInterval t₀ ϑ t₀, prefixInterval_mem_intervalFiltration ⟨le_rfl, h⟩⟩

/-- Every observation set belonging to `intervalFiltration t₀ ϑ` is nonempty. -/
theorem nonempty_of_mem_intervalFiltration {t₀ ϑ : ℝ} {A : Set (Set.Icc t₀ ϑ)}
    (hA : A ∈ intervalFiltration t₀ ϑ) : A.Nonempty := by
  obtain ⟨τ, ⟨ht₀, hϑ⟩, rfl⟩ := hA
  exact prefixInterval_nonempty (ht₀.trans hϑ) ht₀

/-- The full interval `Set.univ` belongs to `intervalFiltration t₀ ϑ` whenever
$t_0 \le \vartheta$. -/
theorem univ_mem_intervalFiltration {t₀ ϑ : ℝ} (h : t₀ ≤ ϑ) :
    (Set.univ : Set (Set.Icc t₀ ϑ)) ∈ intervalFiltration t₀ ϑ :=
  prefixInterval_right t₀ ϑ ▸ prefixInterval_mem_intervalFiltration ⟨h, le_rfl⟩

/-- The prefix filtration $\mathcal{T} = \{[t_0, \tau] : \tau \in [t_0, \vartheta]\}$ forms a
chain under set inclusion. -/
theorem isChain_intervalFiltration (t₀ ϑ : ℝ) :
    IsChain (· ⊆ ·) (intervalFiltration t₀ ϑ) := by
  rintro _ ⟨τ₁, -, rfl⟩ _ ⟨τ₂, -, rfl⟩ -
  rcases le_total τ₁ τ₂ with h | h
  · exact Or.inl (prefixInterval_mono h)
  · exact Or.inr (prefixInterval_mono h)

/-- Non-anticipativity with respect to `intervalFiltration t₀ ϑ` is equivalent to
`prefixInterval t₀ ϑ τ`-non-anticipativity for every $\tau \in [t_0, \vartheta]$. -/
theorem isNonAnticipativeOn_intervalFiltration_iff {X Y : Type*} {t₀ ϑ : ℝ}
    {Ω : Set (Set.Icc t₀ ϑ → Y)} {Z : Set (Set.Icc t₀ ϑ → X)}
    (z : ↥Ω → Set ↥Z) :
    IsNonAnticipativeOn (intervalFiltration t₀ ϑ) z ↔
      ∀ τ ∈ Set.Icc t₀ ϑ, IsSingleNonAnticipative (prefixInterval t₀ ϑ τ) z :=
  isNonAnticipativeOn_image (prefixInterval t₀ ϑ) (Set.Icc t₀ ϑ) z

end IntervalFiltration

end Papers.arxiv_2305_00306

end
