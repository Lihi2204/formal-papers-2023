module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liquan Zhao, Yiyu Yao, "Subsethood Measures
   of Spatial Granules", arXiv:2309.02662 (v1), https://arxiv.org/abs/2309.02662. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Closure.RoughSet.Basic
public import Papers.arxiv_2309_02662.SpatialGranules

/-!
# Micro and Macro Knowledge Spaces (`Papers.arxiv_2309_02662.KnowledgeSpaces`)

Formalizes Subsections II-B and II-C of Zhao and Yao, *Subsethood
Measures of Spatial Granules* (`arXiv:2309.02662v1`):

- **Information systems** (`InfoSystem`, `InfoSystem.ofGranules`, `InfoSystem.baseGranule`,
  `InfoSystem.IsComplete`, `InfoSystem.baseGranule_unique`): nonempty finite families of
  equivalence granules $P_1, \dots, P_m$ and their intersection/quotient meet $P$.
- **Rough set model in micro knowledge space** (`InfoSystem.IsMicroDefinable`,
  `InfoSystem.IsInMicroKnowledgeSpace`, `InfoSystem.microLowerApprox`,
  `InfoSystem.microUpperApprox`): Definition 2.2, lattice closure
  of $d_0(\sigma(X))$ under union and intersection, greatest-lower-bound and least-upper-bound
  characterizations, set-builder characterizations, and equivalence with the classical Pawlak rough
  set operators (`Setoid.lowerApprox`, `Setoid.upperApprox`, `Setoid.IsCrisp` from
  `PaperLib.Order.RoughSet.Basic`) when $I$ is complete.
- **Rough granule model in macro knowledge space** (`InfoSystem.IsMacroDefinable`,
  `InfoSystem.IsInMacroKnowledgeSpace`, `InfoSystem.macroLowerApprox`,
  `InfoSystem.macroUpperApprox`): Definition 2.4 with $\underline{R}(A) = A \wedge_t P$ and
  $\overline{R}(A) = A \vee_t P$ as the least upper bound in $d_0(\Pi(\sigma(X)))$, together
  with concrete complete and incomplete information systems on `Fin 4`.

## Main declarations

- `Papers.arxiv_2309_02662.InfoSystem`: information system $(X, \mathbf{R})$ with nonempty
  granule family and canonical base granule `baseGranule`.
- `Papers.arxiv_2309_02662.InfoSystem.microLowerApprox`, `microUpperApprox`: micro lower and
  upper approximations $\underline{R}(A)$ and $\overline{R}(A)$ (Definition 2.2), together with
  bridges to `Setoid.lowerApprox`, `Setoid.upperApprox`, and `Setoid.IsCrisp`.
- `Papers.arxiv_2309_02662.InfoSystem.macroLowerApprox`, `macroUpperApprox`: macro lower and
  upper approximations $\underline{R}(A)$ and $\overline{R}(A)$ (Definition 2.4).
- `Papers.arxiv_2309_02662.sampleCompleteInfoSystemFin4`, `sampleIncompleteInfoSystemFin4`,
  `singleEvenOddInfoSystemFin4`: concrete complete and incomplete information system instances on
  `Fin 4`.
- `Papers.arxiv_2309_02662.counterexample_def2_4`: `Fin 4` counterexample documenting the
  discrepancy between lines 111, 116–117, and 121 of Definition 2.4.

## Source correspondence

- `Subsethood_Measures_of_Spatial_Granules.tex`
  (`arXiv:2309.02662v1`):
  Subsection II-B (`\label{eqs_lower-upper-atom}`, Definition 2.2, lines 81–97) and
  Subsection II-C (Definition 2.4, lines 109–122).

## Formalization Notes

See `README.md#formalization-notes` Item 1 for Definition 2.4 (lines 111–121) and
`counterexample_def2_4` on `singleEvenOddInfoSystemFin4`.
-/

@[expose] public section

namespace Papers.arxiv_2309_02662

open Finset

variable {X : Type*}

/-! ### Subsections II-B & II-C: Information Systems, Micro and Macro Knowledge Spaces -/

/-- An information system $I = (X, \mathbf{R})$ consisting of a nonempty finite family of
equivalence granules $P_1, \dots, P_m$ (corresponding to equivalence relations $R_1, \dots, R_m$ on
subsets of $X$). -/
@[ext]
structure InfoSystem (X : Type*) where
  /-- The nonempty family of equivalence granules $P_1, \dots, P_m$ in the information system. -/
  granules : Finset (EquivGranule X)
  /-- The family $\mathbf{R}$ is nonempty. -/
  granules_nonempty : granules.Nonempty

namespace InfoSystem

/-- The base equivalence granule $P$ of an information system $I = (X, \mathbf{R})$, obtained as
the meet (equivalently quotient meet) of all granules $P_i \in \mathbf{R}$. -/
noncomputable def baseGranule (I : InfoSystem X) : EquivGranule X :=
  I.granules.inf' I.granules_nonempty id

/-- The partial equivalence relation of `I.baseGranule` is the intersection
$R = \bigcap_{i=1}^m R_i$ of the relations of all granules in `I.granules`. -/
theorem rel_baseGranule (I : InfoSystem X) (x y : X) :
    I.baseGranule.rel x y ↔ ∀ G ∈ I.granules, G.rel x y := by
  classical
  unfold baseGranule
  rcases I with ⟨S, hne⟩
  dsimp only
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | insert G S hGS ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · rw [Finset.inf'_insert hSne, id_eq, EquivGranule.inf_eq_meet, EquivGranule.rel_meet,
        EquivGranule.meetRel_def, ih hSne]
      simp

/-- An information system $I$ is complete if all its equivalence granules are quotient granules on
$X$ (i.e. equivalence relations on all of $X$). -/
def IsComplete [Fintype X] (I : InfoSystem X) : Prop :=
  ∀ G ∈ I.granules, G.IsQuotient

lemma isComplete_def [Fintype X] (I : InfoSystem X) :
    I.IsComplete ↔ ∀ G ∈ I.granules, G.IsQuotient := Iff.rfl

/-- In a complete information system, the base granule $P$ is itself a quotient granule on $X$. -/
theorem IsComplete.baseGranule_isQuotient [Fintype X] {I : InfoSystem X} (hI : I.IsComplete) :
    I.baseGranule.IsQuotient := by
  rw [EquivGranule.isQuotient_iff_rel_refl]
  intro x
  rw [I.rel_baseGranule]
  intro G hG
  exact (EquivGranule.isQuotient_iff_rel_refl G).mp (hI G hG) x

/-- A subset $A \in \sigma(X)$ is $R$-definable ($A \in d(\sigma(X))$) if it is a nonempty union of
equivalence classes in $P$. -/
def IsMicroDefinable (I : InfoSystem X) (A : Finset X) : Prop :=
  ∃ S : Finset (Finset X), S ⊆ I.baseGranule.parts ∧ S.Nonempty ∧
    ∀ x : X, x ∈ A ↔ ∃ p ∈ S, x ∈ p

lemma isMicroDefinable_iff_mem_powerset (I : InfoSystem X) (A : Finset X) :
    I.IsMicroDefinable A ↔
      ∃ S ∈ I.baseGranule.parts.powerset, S.Nonempty ∧ ∀ x : X, x ∈ A ↔ ∃ p ∈ S, x ∈ p := by
  simp [IsMicroDefinable, Finset.mem_powerset]

noncomputable instance decidablePredIsMicroDefinable [Fintype X] [DecidableEq X]
    (I : InfoSystem X) : DecidablePred I.IsMicroDefinable :=
  fun A ↦ decidable_of_iff' _ (I.isMicroDefinable_iff_mem_powerset A)

/-- The micro knowledge space $d_0(\sigma(X))$ generated from $I = (X, \mathbf{R})$ consists of the
empty set and all $R$-definable sets (equivalently, all unions of subsets of equivalence classes in
$P$). -/
def IsInMicroKnowledgeSpace (I : InfoSystem X) (A : Finset X) : Prop :=
  ∃ S : Finset (Finset X), S ⊆ I.baseGranule.parts ∧
    ∀ x : X, x ∈ A ↔ ∃ p ∈ S, x ∈ p

lemma isInMicroKnowledgeSpace_iff_empty_or_definable (I : InfoSystem X) (A : Finset X) :
    I.IsInMicroKnowledgeSpace A ↔ A = ∅ ∨ I.IsMicroDefinable A := by
  constructor
  · rintro ⟨S, hS, hA⟩
    rcases S.eq_empty_or_nonempty with rfl | hne
    · refine Or.inl (Finset.eq_empty_iff_forall_notMem.mpr ?_)
      intro x hx
      rcases (hA x).mp hx with ⟨p, hp, _⟩
      exact Finset.notMem_empty p hp
    · exact Or.inr ⟨S, hS, hne, hA⟩
  · rintro (rfl | ⟨S, hS, _, hA⟩)
    · refine ⟨∅, Finset.empty_subset _, ?_⟩
      intro x
      simp
    · exact ⟨S, hS, hA⟩

lemma isInMicroKnowledgeSpace_empty (I : InfoSystem X) :
    I.IsInMicroKnowledgeSpace ∅ :=
  (I.isInMicroKnowledgeSpace_iff_empty_or_definable ∅).mpr (Or.inl rfl)

lemma isInMicroKnowledgeSpace_of_mem_parts (I : InfoSystem X) {p : Finset X}
    (hp : p ∈ I.baseGranule.parts) : I.IsInMicroKnowledgeSpace p := by
  refine ⟨{p}, Finset.singleton_subset_iff.mpr hp, ?_⟩
  intro x
  simp

/-- The micro knowledge space $d_0(\sigma(X))$ is closed under union. -/
theorem isInMicroKnowledgeSpace_union [DecidableEq X] (I : InfoSystem X) {A B : Finset X}
    (hA : I.IsInMicroKnowledgeSpace A) (hB : I.IsInMicroKnowledgeSpace B) :
    I.IsInMicroKnowledgeSpace (A ∪ B) := by
  rcases hA with ⟨S₁, hS₁, hA_eq⟩
  rcases hB with ⟨S₂, hS₂, hB_eq⟩
  refine ⟨S₁ ∪ S₂, Finset.union_subset hS₁ hS₂, ?_⟩
  intro x
  rw [Finset.mem_union, hA_eq x, hB_eq x]
  constructor
  · rintro (⟨p, hp, hxp⟩ | ⟨p, hp, hxp⟩)
    · exact ⟨p, Finset.mem_union_left _ hp, hxp⟩
    · exact ⟨p, Finset.mem_union_right _ hp, hxp⟩
  · rintro ⟨p, hp, hxp⟩
    rcases Finset.mem_union.mp hp with hp₁ | hp₂
    · exact Or.inl ⟨p, hp₁, hxp⟩
    · exact Or.inr ⟨p, hp₂, hxp⟩

/-- The micro knowledge space $d_0(\sigma(X))$ is closed under intersection. -/
theorem isInMicroKnowledgeSpace_inter [DecidableEq X] (I : InfoSystem X) {A B : Finset X}
    (hA : I.IsInMicroKnowledgeSpace A) (hB : I.IsInMicroKnowledgeSpace B) :
    I.IsInMicroKnowledgeSpace (A ∩ B) := by
  rcases hA with ⟨S₁, hS₁, hA_eq⟩
  rcases hB with ⟨S₂, hS₂, hB_eq⟩
  refine ⟨S₁ ∩ S₂, Finset.inter_subset_left.trans hS₁, ?_⟩
  intro x
  rw [Finset.mem_inter, hA_eq x, hB_eq x]
  constructor
  · rintro ⟨⟨a₁, ha₁, hx₁⟩, ⟨a₂, ha₂, hx₂⟩⟩
    have haeq : a₁ = a₂ := I.baseGranule.eq_of_mem_parts_of_mem (hS₁ ha₁) (hS₂ ha₂) hx₁ hx₂
    subst haeq
    exact ⟨a₁, Finset.mem_inter.mpr ⟨ha₁, ha₂⟩, hx₁⟩
  · rintro ⟨a, ha, hx⟩
    rcases Finset.mem_inter.mp ha with ⟨ha₁, ha₂⟩
    exact ⟨⟨a, ha₁, hx⟩, ⟨a, ha₂, hx⟩⟩

/-- The micro lower approximation $\underline{R}(A) = \bigcup \{A \cap B \mid B \in d(\sigma(X)),
A \supseteq B\}$ of a subset $A \in \sigma(X)$ with respect to $R$. -/
noncomputable def microLowerApprox (I : InfoSystem X) (A : Finset X) : Finset X := by
  classical
  exact (I.baseGranule.parts.filter (fun B ↦ B ⊆ A)).biUnion id

/-- The micro upper approximation $\overline{R}(A) = \bigcap \{A \cup B \mid B \in d(\sigma(X)),
B \supseteq A\}$ of a subset $A \in \sigma(X)$ with respect to $R$. -/
noncomputable def microUpperApprox (I : InfoSystem X) (A : Finset X) : Finset X := by
  classical
  exact A ∪ (I.baseGranule.parts.filter (fun B ↦ (B ∩ A).Nonempty)).biUnion id

lemma microLowerApprox_def [DecidableEq X] (I : InfoSystem X) (A : Finset X) :
    I.microLowerApprox A = (I.baseGranule.parts.filter (fun B ↦ B ⊆ A)).biUnion id := by
  ext x
  simp [microLowerApprox]

lemma microUpperApprox_def [DecidableEq X] (I : InfoSystem X) (A : Finset X) :
    I.microUpperApprox A =
      A ∪ (I.baseGranule.parts.filter (fun B ↦ (B ∩ A).Nonempty)).biUnion id := by
  ext x
  simp [microUpperApprox, Finset.Nonempty]

/-- The micro lower approximation $\underline{R}(A)$ belongs to the micro knowledge space
$d_0(\sigma(X))$. -/
theorem microLowerApprox_isInMicroKnowledgeSpace (I : InfoSystem X) (A : Finset X) :
    I.IsInMicroKnowledgeSpace (I.microLowerApprox A) := by
  classical
  refine ⟨I.baseGranule.parts.filter (fun B ↦ B ⊆ A), Finset.filter_subset _ _, ?_⟩
  intro x
  simp [microLowerApprox_def]

theorem microLowerApprox_subset (I : InfoSystem X) (A : Finset X) :
    I.microLowerApprox A ⊆ A := by
  classical
  rw [microLowerApprox_def, Finset.biUnion_subset_iff_forall_subset]
  intro B hB
  exact (Finset.mem_filter.mp hB).2

theorem subset_microLowerApprox_iff (I : InfoSystem X) {A B : Finset X}
    (hB : I.IsInMicroKnowledgeSpace B) :
    B ⊆ I.microLowerApprox A ↔ B ⊆ A := by
  classical
  constructor
  · intro h
    exact h.trans (I.microLowerApprox_subset A)
  · intro hBA x hxB
    rcases hB with ⟨S, hS, hB_eq⟩
    rcases (hB_eq x).mp hxB with ⟨p, hpS, hxp⟩
    rw [microLowerApprox_def, Finset.mem_biUnion]
    refine ⟨p, Finset.mem_filter.mpr ⟨hS hpS, ?_⟩, hxp⟩
    intro y hyp
    exact hBA ((hB_eq y).mpr ⟨p, hpS, hyp⟩)

theorem subset_microUpperApprox (I : InfoSystem X) (A : Finset X) :
    A ⊆ I.microUpperApprox A := by
  classical
  rw [microUpperApprox_def]
  exact Finset.subset_union_left

/-- Whenever $A \subseteq \mathrm{supp}(P)$ (in any complete or incomplete information system $I$),
the micro upper approximation $\overline{R}(A)$ is the union of all equivalence classes of $P$
intersecting $A$. -/
theorem microUpperApprox_eq_of_subset_supp [DecidableEq X] (I : InfoSystem X) {A : Finset X}
    (hA : A ⊆ I.baseGranule.supp) :
    I.microUpperApprox A =
      (I.baseGranule.parts.filter (fun B ↦ (B ∩ A).Nonempty)).biUnion id := by
  rw [microUpperApprox_def, Finset.union_eq_right]
  intro x hxA
  rcases EquivGranule.mem_supp.mp (hA hxA) with ⟨p, hp, hxp⟩
  rw [Finset.mem_biUnion]
  exact ⟨p, Finset.mem_filter.mpr ⟨hp, ⟨x, Finset.mem_inter.mpr ⟨hxp, hxA⟩⟩⟩, hxp⟩

/-- Whenever $A \subseteq \mathrm{supp}(P)$, the micro upper approximation $\overline{R}(A)$
belongs to the micro knowledge space $d_0(\sigma(X))$. -/
theorem microUpperApprox_isInMicroKnowledgeSpace_of_subset_supp (I : InfoSystem X) {A : Finset X}
    (hA : A ⊆ I.baseGranule.supp) :
    I.IsInMicroKnowledgeSpace (I.microUpperApprox A) := by
  classical
  refine ⟨I.baseGranule.parts.filter (fun B ↦ (B ∩ A).Nonempty), Finset.filter_subset _ _, ?_⟩
  intro x
  rw [I.microUpperApprox_eq_of_subset_supp hA, Finset.mem_biUnion]
  rfl

/-- When the information system $I$ is complete, the micro upper approximation $\overline{R}(A)$ is
the union of all equivalence classes of $P$ intersecting $A$. -/
theorem microUpperApprox_eq_of_isComplete [Fintype X] [DecidableEq X] {I : InfoSystem X}
    (hI : I.IsComplete) (A : Finset X) :
    I.microUpperApprox A =
      (I.baseGranule.parts.filter (fun B ↦ (B ∩ A).Nonempty)).biUnion id := by
  apply I.microUpperApprox_eq_of_subset_supp
  rw [hI.baseGranule_isQuotient.supp_eq_univ]
  exact Finset.subset_univ A

theorem microUpperApprox_isInMicroKnowledgeSpace [Fintype X] {I : InfoSystem X}
    (hI : I.IsComplete) (A : Finset X) :
    I.IsInMicroKnowledgeSpace (I.microUpperApprox A) := by
  apply I.microUpperApprox_isInMicroKnowledgeSpace_of_subset_supp
  rw [hI.baseGranule_isQuotient.supp_eq_univ]
  exact Finset.subset_univ A

/-- Equivalence with the classical Pawlak rough set model (`PaperLib.Order.RoughSet.Basic`):
when $I$ is complete, the micro lower approximation $\underline{R}(A)$ coincides with
`Setoid.lowerApprox` for the equivalence relation $R_P$. -/
theorem microLowerApprox_coe_eq_setoid_lowerApprox [Fintype X] {I : InfoSystem X}
    (hI : I.IsComplete) (A : Finset X) :
    (I.microLowerApprox A : Set X) =
      PaperLib.Setoid.lowerApprox hI.baseGranule_isQuotient.toSetoid (A : Set X) := by
  classical
  ext x
  simp only [Finset.mem_coe, microLowerApprox_def, Finset.mem_biUnion, Finset.mem_filter, id_eq,
    PaperLib.Setoid.mem_lowerApprox, EquivGranule.IsQuotient.toSetoid_rel]
  constructor
  · rintro ⟨p, ⟨hp, hpA⟩, hxp⟩ y hxy
    rcases hxy with ⟨q, hq, hxq, hyq⟩
    have hpq : p = q := I.baseGranule.eq_of_mem_parts_of_mem hp hq hxp hxq
    subst hpq
    exact hpA hyq
  · intro h
    rcases (EquivGranule.isQuotient_iff_forall_mem I.baseGranule).mp hI.baseGranule_isQuotient x
      with ⟨p, hp, hxp⟩
    refine ⟨p, ⟨hp, fun y hyp ↦ h y ⟨p, hp, hxp, hyp⟩⟩, hxp⟩

/-- Equivalence with the classical Pawlak rough set model (`PaperLib.Order.RoughSet.Basic`):
when $I$ is complete, the micro upper approximation $\overline{R}(A)$ coincides with
`Setoid.upperApprox` for the equivalence relation $R_P$. -/
theorem microUpperApprox_coe_eq_setoid_upperApprox [Fintype X] {I : InfoSystem X}
    (hI : I.IsComplete) (A : Finset X) :
    (I.microUpperApprox A : Set X) =
      PaperLib.Setoid.upperApprox hI.baseGranule_isQuotient.toSetoid (A : Set X) := by
  classical
  ext x
  simp only [Finset.mem_coe, I.microUpperApprox_eq_of_isComplete hI A, Finset.mem_biUnion,
    Finset.mem_filter, id_eq, PaperLib.Setoid.mem_upperApprox,
    EquivGranule.IsQuotient.toSetoid_rel]
  constructor
  · rintro ⟨p, ⟨hp, ⟨y, hy⟩⟩, hxp⟩
    rcases Finset.mem_inter.mp hy with ⟨hyp, hyA⟩
    exact ⟨y, hyA, ⟨p, hp, hxp, hyp⟩⟩
  · rintro ⟨y, hyA, ⟨p, hp, hxp, hyp⟩⟩
    exact ⟨p, ⟨hp, ⟨y, Finset.mem_inter.mpr ⟨hyp, hyA⟩⟩⟩, hxp⟩

/-- Equivalence with the classical Pawlak rough set model (`PaperLib.Order.RoughSet.Basic`):
when $I$ is complete, membership in the micro knowledge space $d_0(\sigma(X))$ coincides with
`Setoid.IsCrisp` for the equivalence relation $R_P$. -/
theorem isInMicroKnowledgeSpace_iff_setoid_isCrisp [Fintype X] {I : InfoSystem X}
    (hI : I.IsComplete) (A : Finset X) :
    I.IsInMicroKnowledgeSpace A ↔
      PaperLib.Setoid.IsCrisp hI.baseGranule_isQuotient.toSetoid (A : Set X) := by
  rw [PaperLib.Setoid.isCrisp_iff_lowerApprox_eq,
    ← I.microLowerApprox_coe_eq_setoid_lowerApprox hI A, Finset.coe_inj]
  constructor
  · intro hA
    exact Finset.Subset.antisymm (I.microLowerApprox_subset A)
      ((I.subset_microLowerApprox_iff hA).mpr Finset.Subset.rfl)
  · intro hEq
    rw [← hEq]
    exact I.microLowerApprox_isInMicroKnowledgeSpace A

theorem microUpperApprox_subset_iff (I : InfoSystem X) {A B : Finset X}
    (hB : I.IsInMicroKnowledgeSpace B) :
    I.microUpperApprox A ⊆ B ↔ A ⊆ B := by
  classical
  constructor
  · intro h
    exact (I.subset_microUpperApprox A).trans h
  · intro hAB
    rcases hB with ⟨S, hS, hB_eq⟩
    rw [microUpperApprox_def, Finset.union_subset_iff]
    refine ⟨hAB, ?_⟩
    rw [Finset.biUnion_subset_iff_forall_subset]
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨x, hxpA⟩
    rcases Finset.mem_inter.mp hxpA with ⟨hxp, hxA⟩
    have hxB : x ∈ B := hAB hxA
    rcases (hB_eq x).mp hxB with ⟨q, hqS, hxq⟩
    have hpq : p = q := I.baseGranule.eq_of_mem_parts_of_mem (Finset.mem_filter.mp hp).1 (hS hqS)
      hxp hxq
    subst hpq
    intro y hyp
    exact (hB_eq y).mpr ⟨p, hqS, hyp⟩

/-! ### Subsection II-C: Macro Knowledge Space and Spatial Rough Granule Approximations -/

/-- A granule $A \in \Pi(\sigma(X))$ is $R$-definable ($A \in d(\Pi(\sigma(X)))$) under $I$ if
$A \succ P$. -/
def IsMacroDefinable (I : InfoSystem X) (A : EquivGranule X) : Prop :=
  I.baseGranule.IsStrictlyFiner A

/-- The macro knowledge space $d_0(\Pi(\sigma(X)))$ generated from $I$ consists of $P$ and all
$R$-definable granules (equivalently, all granules $A \succeq P$). -/
def IsInMacroKnowledgeSpace (I : InfoSystem X) (A : EquivGranule X) : Prop :=
  I.baseGranule.IsFiner A

lemma isInMacroKnowledgeSpace_iff (I : InfoSystem X) (A : EquivGranule X) :
    I.IsInMacroKnowledgeSpace A ↔ A = I.baseGranule ∨ I.IsMacroDefinable A := by
  constructor
  · intro h
    by_cases hAP : A.IsFiner I.baseGranule
    · exact Or.inl (EquivGranule.IsFiner.antisymm hAP h)
    · exact Or.inr ⟨h, hAP⟩
  · rintro (rfl | h)
    · exact EquivGranule.IsFiner.refl _
    · exact h.1

/-- The macro knowledge space $d_0(\Pi(\sigma(X)))$ is closed under quotient meet $\wedge_t$. -/
theorem isInMacroKnowledgeSpace_quotientMeet [Fintype X] (I : InfoSystem X) {A B : EquivGranule X}
    (hA : I.IsInMacroKnowledgeSpace A) (hB : I.IsInMacroKnowledgeSpace B) :
    I.IsInMacroKnowledgeSpace (A.quotientMeet B) := by
  rw [EquivGranule.quotientMeet_eq_meet]
  exact EquivGranule.isFiner_meet_iff.mpr ⟨hA, hB⟩

/-- The macro knowledge space $d_0(\Pi(\sigma(X)))$ is closed under quotient join $\vee_t$: if
$A \in d_0(\Pi(\sigma(X)))$, then $A \vee_t B \in d_0(\Pi(\sigma(X)))$ for any equivalence granule
$B$. -/
theorem isInMacroKnowledgeSpace_quotientJoin [Fintype X] (I : InfoSystem X) {A : EquivGranule X}
    (hA : I.IsInMacroKnowledgeSpace A) (B : EquivGranule X) :
    I.IsInMacroKnowledgeSpace (A.quotientJoin B) :=
  hA.trans (EquivGranule.isFiner_quotientJoin_left A B)

/-- The macro lower approximation $\underline{R}(A) = A \wedge_t P$ of an equivalence granule $A$
with respect to $R$. -/
noncomputable def macroLowerApprox (I : InfoSystem X) (A : EquivGranule X) : EquivGranule X :=
  A.meet I.baseGranule

/-- The macro upper approximation $\overline{R}(A) = A \vee_t P$ of an equivalence granule $A$
with respect to $R$. -/
noncomputable def macroUpperApprox [Fintype X] (I : InfoSystem X) (A : EquivGranule X) :
    EquivGranule X :=
  A.quotientJoin I.baseGranule

@[simp]
theorem macroLowerApprox_eq (I : InfoSystem X) (A : EquivGranule X) :
    I.macroLowerApprox A = A.meet I.baseGranule := rfl

theorem macroLowerApprox_eq_quotientMeet [Fintype X] (I : InfoSystem X) (A : EquivGranule X) :
    I.macroLowerApprox A = A.quotientMeet I.baseGranule :=
  (EquivGranule.quotientMeet_eq_meet A I.baseGranule).symm

@[simp]
theorem macroUpperApprox_eq [Fintype X] (I : InfoSystem X) (A : EquivGranule X) :
    I.macroUpperApprox A = A.quotientJoin I.baseGranule := rfl

theorem macroLowerApprox_isFiner (I : InfoSystem X) (A : EquivGranule X) :
    (I.macroLowerApprox A).IsFiner A :=
  EquivGranule.meet_isFiner_left A I.baseGranule

theorem macroLowerApprox_isFiner_baseGranule (I : InfoSystem X) (A : EquivGranule X) :
    (I.macroLowerApprox A).IsFiner I.baseGranule :=
  EquivGranule.meet_isFiner_right A I.baseGranule

theorem isFiner_macroUpperApprox [Fintype X] (I : InfoSystem X) (A : EquivGranule X) :
    A.IsFiner (I.macroUpperApprox A) :=
  EquivGranule.isFiner_quotientJoin_left A I.baseGranule

theorem macroUpperApprox_isInMacroKnowledgeSpace [Fintype X] (I : InfoSystem X)
    (A : EquivGranule X) : I.IsInMacroKnowledgeSpace (I.macroUpperApprox A) :=
  EquivGranule.isFiner_quotientJoin_right A I.baseGranule

/-- The macro upper approximation $\overline{R}(A) = A \vee_t P$ is the least upper bound of $A$
in the macro knowledge space $d_0(\Pi(\sigma(X)))$. -/
theorem macroUpperApprox_isFiner_iff [Fintype X] (I : InfoSystem X) {A B : EquivGranule X}
    (hB : I.IsInMacroKnowledgeSpace B) :
    (I.macroUpperApprox A).IsFiner B ↔ A.IsFiner B := by
  rw [macroUpperApprox, EquivGranule.quotientJoin_isFiner_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hB⟩⟩

/-- When $I$ is complete (or for any $I$), for any granule $B \in d_0(\Pi(\sigma(X)))$ with
$B \succeq A$, $(A \vee_t P) \preceq B$ (so $A \vee_t P$ equals the quotient meet of
$\{A \vee_t B \mid B \in d(\Pi(\sigma(X))), B \succeq A\}$ whenever $A \not\succeq P$ or
$A \prec \{X\}$). -/
theorem macroUpperApprox_le_quotientJoin_definable [Fintype X] (I : InfoSystem X)
    {A B : EquivGranule X} (hB : I.IsInMacroKnowledgeSpace B) :
    (I.macroUpperApprox A).IsFiner (A.quotientJoin B) := by
  rw [macroUpperApprox, EquivGranule.quotientJoin_isFiner_iff]
  exact ⟨EquivGranule.isFiner_quotientJoin_left A B,
    hB.trans (EquivGranule.isFiner_quotientJoin_right A B)⟩

/-- When $A \in d_0(\Pi(\sigma(X)))$ ($P \preceq A$), the macro lower approximation satisfies
$\underline{R}(A) = A \wedge_t P = P$. -/
theorem macroLowerApprox_eq_baseGranule_of_isInMacroKnowledgeSpace (I : InfoSystem X)
    {A : EquivGranule X} (hA : I.IsInMacroKnowledgeSpace A) :
    I.macroLowerApprox A = I.baseGranule := by
  apply EquivGranule.IsFiner.antisymm
  · exact I.macroLowerApprox_isFiner_baseGranule A
  · exact EquivGranule.isFiner_meet_iff.mpr ⟨hA, EquivGranule.IsFiner.refl _⟩

/-- Whenever $B \in d_0(\Pi(\sigma(X)))$ satisfies $B \preceq A$ (`B.IsFiner A`), necessarily
$P \preceq A$ (`I.IsInMacroKnowledgeSpace A`) and hence $\underline{R}(A) = A \wedge_t P = P$. -/
theorem isInMacroKnowledgeSpace_of_exists_isFiner (I : InfoSystem X) {A : EquivGranule X}
    (h : ∃ B : EquivGranule X, I.IsInMacroKnowledgeSpace B ∧ B.IsFiner A) :
    I.IsInMacroKnowledgeSpace A := by
  rcases h with ⟨B, hB, hBA⟩
  exact hB.trans hBA

/-- The intersection of the partial equivalence relations of a family of equivalence granules is
itself a partial equivalence relation. -/
lemma intersectionRel_isPartialEquivRel (granules : Finset (EquivGranule X)) :
    IsPartialEquivRel (fun x y : X ↦ ∀ G ∈ granules, G.rel x y) :=
  ⟨fun _ _ h G hG ↦ G.rel_symm (h G hG),
   fun _ _ _ hxy hyz G hG ↦ G.rel_trans (hxy G hG) (hyz G hG)⟩

/-- Constructs an information system $I = (X, \mathbf{R})$ from a nonempty finite family of
equivalence granules $\mathbf{R}$. -/
def ofGranules (granules : Finset (EquivGranule X))
    (hne : granules.Nonempty) : InfoSystem X where
  granules := granules
  granules_nonempty := hne

@[simp]
lemma ofGranules_granules (granules : Finset (EquivGranule X))
    (hne : granules.Nonempty) : (ofGranules granules hne).granules = granules := rfl

lemma rel_ofGranules_baseGranule (granules : Finset (EquivGranule X))
    (hne : granules.Nonempty) (x y : X) :
    (ofGranules granules hne).baseGranule.rel x y ↔ ∀ G ∈ granules, G.rel x y :=
  (ofGranules granules hne).rel_baseGranule x y

/-- Uniqueness of the base granule $P$ of an information system. -/
theorem baseGranule_unique {I₁ I₂ : InfoSystem X} (hgran : I₁.granules = I₂.granules) :
    I₁.baseGranule = I₂.baseGranule := by
  apply EquivGranule.ext_rel
  intro x y
  rw [I₁.rel_baseGranule x y, I₂.rel_baseGranule x y, hgran]

/-- An information system constructed from a nonempty family of equivalence granules is complete if
and only if every granule in the family is a quotient granule on $X$. -/
theorem isComplete_ofGranules_iff [Fintype X] (granules : Finset (EquivGranule X))
    (hne : granules.Nonempty) :
    (ofGranules granules hne).IsComplete ↔ ∀ G ∈ granules, G.IsQuotient := Iff.rfl

/-- Characterization of the micro lower approximation $\underline{R}(A)$ as the union of all
$R$-definable subsets $B \in d(\sigma(X))$ contained in $A$:
$\underline{R}(A) = \bigcup \{A \cap B \mid B \in d(\sigma(X)), B \subseteq A\}$. -/
theorem microLowerApprox_eq_biUnion_definable [Fintype X] [DecidableEq X]
    (I : InfoSystem X) (A : Finset X) :
    I.microLowerApprox A =
      ((Finset.univ : Finset (Finset X)).filter
        (fun B ↦ I.IsMicroDefinable B ∧ B ⊆ A)).biUnion (fun B ↦ A ∩ B) := by
  ext x
  simp only [microLowerApprox_def, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_inter, id_eq]
  constructor
  · rintro ⟨p, ⟨hp, hpA⟩, hxp⟩
    refine ⟨p, ⟨⟨{p}, Finset.singleton_subset_iff.mpr hp, Finset.singleton_nonempty p, ?_⟩, hpA⟩,
      hpA hxp, hxp⟩
    intro y
    simp
  · rintro ⟨B, ⟨⟨S, hS, _, hB_eq⟩, hBA⟩, _, hxB⟩
    rcases (hB_eq x).mp hxB with ⟨p, hpS, hxp⟩
    refine ⟨p, ⟨hS hpS, ?_⟩, hxp⟩
    intro y hyp
    exact hBA ((hB_eq y).mpr ⟨p, hpS, hyp⟩)

/-- Characterization of the micro upper approximation $\overline{R}(A)$ for nonempty
$A \subseteq \mathrm{supp}(P)$: $x \in \overline{R}(A)$ if and only if $x \in A \cup B$ for every
$R$-definable set $B \in d(\sigma(X))$ containing $A$. -/
theorem mem_microUpperApprox_iff_forall_definable [DecidableEq X] (I : InfoSystem X) {A : Finset X}
    (hAne : A.Nonempty) (hA : A ⊆ I.baseGranule.supp) (x : X) :
    x ∈ I.microUpperApprox A ↔
      ∀ B : Finset X, I.IsMicroDefinable B → A ⊆ B → x ∈ A ∪ B := by
  classical
  constructor
  · intro hx B ⟨S, hS, _, hB_eq⟩ hAB
    rw [microUpperApprox_def, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with hxA | ⟨p, hp, hxp⟩
    · exact Finset.mem_union_left B hxA
    · rcases (Finset.mem_filter.mp hp).2 with ⟨y, hy⟩
      rcases Finset.mem_inter.mp hy with ⟨hyp, hyA⟩
      rcases (hB_eq y).mp (hAB hyA) with ⟨q, hqS, hyq⟩
      have hpq : p = q :=
        I.baseGranule.eq_of_mem_parts_of_mem (Finset.mem_filter.mp hp).1 (hS hqS) hyp hyq
      subst hpq
      exact Finset.mem_union_right A ((hB_eq x).mpr ⟨p, hqS, hxp⟩)
  · intro h
    let S₀ : Finset (Finset X) := I.baseGranule.parts.filter (fun p ↦ (p ∩ A).Nonempty)
    let B₀ : Finset X := S₀.biUnion id
    have hS₀_ne : S₀.Nonempty := by
      rcases hAne with ⟨a, ha⟩
      rcases EquivGranule.mem_supp.mp (hA ha) with ⟨p, hp, hap⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, ⟨a, Finset.mem_inter.mpr ⟨hap, ha⟩⟩⟩⟩
    have hB₀_def : I.IsMicroDefinable B₀ :=
      ⟨S₀, Finset.filter_subset _ _, hS₀_ne, fun y ↦ by simp [B₀]⟩
    have hAB₀ : A ⊆ B₀ := by
      intro a ha
      rcases EquivGranule.mem_supp.mp (hA ha) with ⟨p, hp, hap⟩
      exact Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_filter.mpr ⟨hp, ⟨a, Finset.mem_inter.mpr ⟨hap, ha⟩⟩⟩, hap⟩
    have hx := h B₀ hB₀_def hAB₀
    rw [microUpperApprox_def]
    exact hx

end InfoSystem

/-! ### Concrete Information System Instances on `Fin 4` -/

/-- Even-odd quotient granule `{{0, 2}, {1, 3}}` on `Fin 4`. -/
def evenOddGranuleFin4 : EquivGranule (Fin 4) where
  parts := {{0, 2}, {1, 3}}
  nonempty_of_mem := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact ⟨0, by decide⟩
    · rw [Finset.mem_singleton.mp ha']
      exact ⟨1, by decide⟩
  pairwiseDisjoint := by
    intro a ha b hb _
    change Disjoint a b
    revert a b
    decide

/-- Low-high quotient granule `{{0, 1}, {2, 3}}` on `Fin 4`. -/
def lowHighGranuleFin4 : EquivGranule (Fin 4) where
  parts := {{0, 1}, {2, 3}}
  nonempty_of_mem := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact ⟨0, by decide⟩
    · rw [Finset.mem_singleton.mp ha']
      exact ⟨2, by decide⟩
  pairwiseDisjoint := by
    intro a ha b hb _
    change Disjoint a b
    revert a b
    decide

/-- Partial equivalence granule `{{0, 1}, {2}}` on `Fin 4`. -/
def partialGranuleFin4 : EquivGranule (Fin 4) where
  parts := {{0, 1}, {2}}
  nonempty_of_mem := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact ⟨0, by decide⟩
    · rw [Finset.mem_singleton.mp ha']
      exact ⟨2, by decide⟩
  pairwiseDisjoint := by
    intro a ha b hb _
    change Disjoint a b
    revert a b
    decide

/-- A concrete complete information system on `Fin 4` generated by two complementary quotient
granules `{{0, 2}, {1, 3}}` and `{{0, 1}, {2, 3}}`. -/
noncomputable def sampleCompleteInfoSystemFin4 : InfoSystem (Fin 4) :=
  InfoSystem.ofGranules {evenOddGranuleFin4, lowHighGranuleFin4} (Finset.insert_nonempty _ _)

/-- A concrete complete single-granule information system on `Fin 4` with base granule
`P = evenOddGranuleFin4 = {{0, 2}, {1, 3}}`. -/
noncomputable def singleEvenOddInfoSystemFin4 : InfoSystem (Fin 4) :=
  InfoSystem.ofGranules {evenOddGranuleFin4} (Finset.singleton_nonempty _)

/-- A concrete incomplete information system on `Fin 4` generated by the partial granule
`{{0, 1}, {2}}` and quotient granule `{{0, 2}, {1, 3}}`. -/
noncomputable def sampleIncompleteInfoSystemFin4 : InfoSystem (Fin 4) :=
  InfoSystem.ofGranules {partialGranuleFin4, evenOddGranuleFin4} (Finset.insert_nonempty _ _)

/-- Verification that `sampleCompleteInfoSystemFin4` is complete,
`sampleIncompleteInfoSystemFin4` is incomplete, and their micro/macro knowledge spaces and
approximations satisfy the expected structural properties on `Fin 4`. -/
theorem infoSystemFin4_properties :
    sampleCompleteInfoSystemFin4.IsComplete ∧
      ¬sampleIncompleteInfoSystemFin4.IsComplete ∧
      sampleCompleteInfoSystemFin4.IsInMicroKnowledgeSpace
        (sampleCompleteInfoSystemFin4.microLowerApprox {0, 1, 2}) ∧
      sampleCompleteInfoSystemFin4.IsInMicroKnowledgeSpace
        (sampleCompleteInfoSystemFin4.microUpperApprox {0, 1, 2}) ∧
      sampleCompleteInfoSystemFin4.IsInMacroKnowledgeSpace
        (sampleCompleteInfoSystemFin4.macroUpperApprox partialGranuleFin4) ∧
      (sampleIncompleteInfoSystemFin4.macroLowerApprox evenOddGranuleFin4).IsFiner
        evenOddGranuleFin4 := by
  have hEvenQ : evenOddGranuleFin4.IsQuotient := by
    rw [EquivGranule.isQuotient_iff_card_supp, EquivGranule.card_supp]
    decide
  have hLowQ : lowHighGranuleFin4.IsQuotient := by
    rw [EquivGranule.isQuotient_iff_card_supp, EquivGranule.card_supp]
    decide
  have hComp : sampleCompleteInfoSystemFin4.IsComplete := by
    rw [sampleCompleteInfoSystemFin4, InfoSystem.isComplete_ofGranules_iff]
    intro G hG
    rcases Finset.mem_insert.mp hG with rfl | hG'
    · exact hEvenQ
    · rw [Finset.mem_singleton.mp hG']
      exact hLowQ
  have hIncomp : ¬sampleIncompleteInfoSystemFin4.IsComplete := by
    intro h
    have hPartQ : partialGranuleFin4.IsQuotient :=
      h partialGranuleFin4 (Finset.mem_insert_self _ _)
    have hcard := hPartQ.card_supp
    rw [EquivGranule.card_supp, Fintype.card_fin] at hcard
    revert hcard
    decide
  exact ⟨hComp, hIncomp,
    sampleCompleteInfoSystemFin4.microLowerApprox_isInMicroKnowledgeSpace _,
    sampleCompleteInfoSystemFin4.microUpperApprox_isInMicroKnowledgeSpace hComp _,
    sampleCompleteInfoSystemFin4.macroUpperApprox_isInMacroKnowledgeSpace _,
    sampleIncompleteInfoSystemFin4.macroLowerApprox_isFiner _⟩

/-- Counterexample for Definition 2.4 (`Subsethood_Measures_of_Spatial_Granules.tex`,
lines 111–121) on a complete `Fin 4` information system `singleEvenOddInfoSystemFin4` with
base granule $P = \{\{0, 2\}, \{1, 3\}\}$:
1. For $A = \{\{0, 1\}, \{2, 3\}\}$ (`lowHighGranuleFin4`), $A$ is incomparable with $P$, so
   `{B | IsMacroDefinable B ∧ B ⊆ A}` is empty, `macroLowerApprox A = A ∧_t P ≺ P` does not belong
   to the macro knowledge space, and $A$ has no lower bound in `IsInMacroKnowledgeSpace`.
2. For $A = \{X\}$ (`EquivGranule.univ`), $A \succ P$ lies in `IsMacroDefinable` with
   `A ∧_t A = A ≠ P = macroLowerApprox A`.
3. For $A = P$, `EquivGranule.univ` is the finest granule in `IsMacroDefinable` above $P$, yet
   `macroUpperApprox P = P ≠ EquivGranule.univ`. -/
theorem counterexample_def2_4 :
    singleEvenOddInfoSystemFin4.IsComplete ∧
      ¬singleEvenOddInfoSystemFin4.IsInMacroKnowledgeSpace
        (singleEvenOddInfoSystemFin4.macroLowerApprox lowHighGranuleFin4) ∧
      (∀ B : EquivGranule (Fin 4),
        singleEvenOddInfoSystemFin4.IsInMacroKnowledgeSpace B →
        ¬B.IsFiner lowHighGranuleFin4) ∧
      singleEvenOddInfoSystemFin4.IsMacroDefinable (EquivGranule.univ : EquivGranule (Fin 4)) ∧
      (∀ B : EquivGranule (Fin 4),
        singleEvenOddInfoSystemFin4.IsMacroDefinable B →
        B = (EquivGranule.univ : EquivGranule (Fin 4))) ∧
      singleEvenOddInfoSystemFin4.macroLowerApprox (EquivGranule.univ : EquivGranule (Fin 4)) ≠
        (EquivGranule.univ : EquivGranule (Fin 4)) ∧
      singleEvenOddInfoSystemFin4.macroUpperApprox evenOddGranuleFin4 ≠
        (EquivGranule.univ : EquivGranule (Fin 4)) := by
  have hEvenQ : evenOddGranuleFin4.IsQuotient := by
    rw [EquivGranule.isQuotient_iff_card_supp, EquivGranule.card_supp]
    decide
  have hComp : singleEvenOddInfoSystemFin4.IsComplete := by
    rw [singleEvenOddInfoSystemFin4, InfoSystem.isComplete_ofGranules_iff]
    intro G hG
    rw [Finset.mem_singleton.mp hG]
    exact hEvenQ
  have hBaseEq : singleEvenOddInfoSystemFin4.baseGranule = evenOddGranuleFin4 := by
    apply EquivGranule.ext_rel
    intro x y
    rw [singleEvenOddInfoSystemFin4, InfoSystem.rel_ofGranules_baseGranule]
    simp
  have hNotFiner : ¬evenOddGranuleFin4.IsFiner lowHighGranuleFin4 := by
    intro h
    have hrel : evenOddGranuleFin4.rel 0 2 := by
      refine ⟨{0, 2}, by decide, by decide, by decide⟩
    rcases h hrel with ⟨b, hb, h0b, h2b⟩
    revert b
    decide
  have hNotInMacro : ¬singleEvenOddInfoSystemFin4.IsInMacroKnowledgeSpace
      (singleEvenOddInfoSystemFin4.macroLowerApprox lowHighGranuleFin4) := by
    intro h
    have hle := h.trans (InfoSystem.macroLowerApprox_isFiner _ _)
    rw [hBaseEq] at hle
    exact hNotFiner hle
  have hNoLB : ∀ B : EquivGranule (Fin 4),
      singleEvenOddInfoSystemFin4.IsInMacroKnowledgeSpace B → ¬B.IsFiner lowHighGranuleFin4 := by
    intro B hB hBLow
    have hle := hB.trans hBLow
    rw [hBaseEq] at hle
    exact hNotFiner hle
  have hUnivNotFiner : ¬(EquivGranule.univ : EquivGranule (Fin 4)).IsFiner evenOddGranuleFin4 := by
    intro h
    have hrel : (EquivGranule.univ : EquivGranule (Fin 4)).rel 0 1 :=
      EquivGranule.univ_rel 0 1
    rcases h hrel with ⟨a, ha, h0a, h1a⟩
    revert a
    decide
  have hUnivDef : singleEvenOddInfoSystemFin4.IsMacroDefinable
      (EquivGranule.univ : EquivGranule (Fin 4)) := by
    refine ⟨EquivGranule.isFiner_univ _, ?_⟩
    intro h
    rw [hBaseEq] at h
    exact hUnivNotFiner h
  have hUnivUnique : ∀ B : EquivGranule (Fin 4),
      singleEvenOddInfoSystemFin4.IsMacroDefinable B →
      B = (EquivGranule.univ : EquivGranule (Fin 4)) := by
    intro B hB
    rcases hB with ⟨hPB, hnotBP⟩
    rw [hBaseEq] at hPB hnotBP
    rcases EquivGranule.isFiner_iff_parts.mp hPB {0, 2} (by decide) with ⟨b₁, hb₁, h02⟩
    rcases EquivGranule.isFiner_iff_parts.mp hPB {1, 3} (by decide) with ⟨b₂, hb₂, h13⟩
    by_cases hEq : b₁ = b₂
    · subst hEq
      have hb₁_univ : b₁ = Finset.univ := by
        ext x
        simp only [Finset.mem_univ, iff_true]
        fin_cases x
        · exact h02 (by decide)
        · exact h13 (by decide)
        · exact h02 (by decide)
        · exact h13 (by decide)
      apply EquivGranule.ext
      ext b
      simp only [EquivGranule.univ_parts, Finset.mem_singleton]
      constructor
      · intro hb
        rcases B.nonempty_of_mem hb with ⟨x, hxb⟩
        have hxb₁ : x ∈ b₁ := by rw [hb₁_univ]; exact Finset.mem_univ x
        rw [B.eq_of_mem_parts_of_mem hb hb₁ hxb hxb₁, hb₁_univ]
      · rintro rfl
        rwa [← hb₁_univ]
    · exfalso
      apply hnotBP
      have hdisj : Disjoint b₁ b₂ := B.pairwiseDisjoint hb₁ hb₂ hEq
      have hb₁_eq : b₁ = {0, 2} := by
        ext x
        constructor
        · intro hxb₁
          fin_cases x
          · decide
          · exact (Finset.disjoint_left.mp hdisj hxb₁ (h13 (by decide))).elim
          · decide
          · exact (Finset.disjoint_left.mp hdisj hxb₁ (h13 (by decide))).elim
        · exact fun hx ↦ h02 hx
      have hb₂_eq : b₂ = {1, 3} := by
        ext x
        constructor
        · intro hxb₂
          fin_cases x
          · exact (Finset.disjoint_right.mp hdisj hxb₂ (h02 (by decide))).elim
          · decide
          · exact (Finset.disjoint_right.mp hdisj hxb₂ (h02 (by decide))).elim
          · decide
        · exact fun hx ↦ h13 hx
      rw [EquivGranule.isFiner_iff_parts]
      intro b hb
      rcases B.nonempty_of_mem hb with ⟨x, hxb⟩
      have hx_mem : x ∈ b₁ ∨ x ∈ b₂ := by
        rw [hb₁_eq, hb₂_eq]
        fin_cases x <;> decide
      rcases hx_mem with hxb₁ | hxb₂
      · rw [B.eq_of_mem_parts_of_mem hb hb₁ hxb hxb₁, hb₁_eq]
        exact ⟨{0, 2}, by decide, Finset.Subset.rfl⟩
      · rw [B.eq_of_mem_parts_of_mem hb hb₂ hxb hxb₂, hb₂_eq]
        exact ⟨{1, 3}, by decide, Finset.Subset.rfl⟩
  have hMeetNe : singleEvenOddInfoSystemFin4.macroLowerApprox
      (EquivGranule.univ : EquivGranule (Fin 4)) ≠
      (EquivGranule.univ : EquivGranule (Fin 4)) := by
    intro hEq
    have hBaseUniv : singleEvenOddInfoSystemFin4.baseGranule = EquivGranule.univ := by
      apply EquivGranule.IsFiner.antisymm (EquivGranule.isFiner_univ _)
      rw [← hEq]
      exact InfoSystem.macroLowerApprox_isFiner_baseGranule _ _
    rw [hBaseEq] at hBaseUniv
    exact hUnivNotFiner (by rw [← hBaseUniv])
  have hUpperNe : singleEvenOddInfoSystemFin4.macroUpperApprox evenOddGranuleFin4 ≠
      (EquivGranule.univ : EquivGranule (Fin 4)) := by
    intro hEq
    have hJoinLe :
        (singleEvenOddInfoSystemFin4.macroUpperApprox evenOddGranuleFin4).IsFiner
          evenOddGranuleFin4 := by
      rw [InfoSystem.macroUpperApprox_eq, hBaseEq, EquivGranule.quotientJoin_isFiner_iff]
      exact ⟨EquivGranule.IsFiner.refl _, EquivGranule.IsFiner.refl _⟩
    rw [hEq] at hJoinLe
    exact hUnivNotFiner hJoinLe
  exact ⟨hComp, hNotInMacro, hNoLB, hUnivDef, hUnivUnique, hMeetNe, hUpperNe⟩

end Papers.arxiv_2309_02662
