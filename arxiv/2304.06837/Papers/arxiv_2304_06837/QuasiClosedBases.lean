module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Bichoupan, "Independence of Essential
   Sets in Finite Implication Bases", arXiv:2304.06837, https://arxiv.org/abs/2304.06837v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06837.ClosureAndQuasiClosed

/-!
# Quasi-Closed Basis Characterization and Independence of Essential Sets

This module formalizes the core structural characterization of implication bases via quasi-closed
sets and the independence of essential-set implication groups from Todd Bichoupan,
*Independence of Essential Sets in Finite Implication Bases* (`arXiv:2304.06837v2`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2304_06837.quasInc`, `Papers.arxiv_2304_06837.quasInc_isQuasiClosed`,
  `Papers.arxiv_2304_06837.quasInc_of_isClosureSystem`: any proper inclusion `F₁ ⊂ F₂` of
  finite closure systems admits a quasi-closed set of `F₁` belonging to `F₂`.
- `Papers.arxiv_2304_06837.quasBasis`, `Papers.arxiv_2304_06837.quasBasis_isBasisFor`:
  characterization of implication bases for a finite closure system `⟨X, ϕ⟩` in terms of
  validity `B ⊆ ϕ A` and refuting every quasi-closed set `Q`.
- `Papers.arxiv_2304_06837.closure_eq_of_subset_of_isQuasiClosedByInter`,
  `Papers.arxiv_2304_06837.closure_eq_of_subset_of_isQuasiClosed`: for an implication
  `A → B` with `B ⊆ ϕ A` separating a quasi-closed set `Q` (`A ⊆ Q`, `B ⊈ Q`), necessarily
  `ϕ A = ϕ Q`.
- `Papers.arxiv_2304_06837.mixBasis`, `Papers.arxiv_2304_06837.mixBasis_fin`,
  `Papers.arxiv_2304_06837.essentialRestriction_isBasisFor`,
  `Papers.arxiv_2304_06837.replaceEssentialClass_isBasisFor`: mixing implication classes
  corresponding to distinct essential sets across arbitrary bases yields a valid implication
  basis.

## Source correspondence

Corresponds to `main.tex` (lines 55–87):

- `\label{QuasInc}` (lines 57–62): `quasInc`, `quasInc_isQuasiClosed`,
  `quasInc_of_isClosureSystem`
- `\label{QuasBasis}` (lines 66–78): `quasBasis`, `quasBasis_isBasisFor`
- `\label{MixBasis}` (lines 82–87): `mixBasis`, `mixBasis_fin`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_06837

open Set
open PaperLib
open ImplicationalBase

section QuasInc

variable {X : Type*}

/-- If `closedSets ϕ₁ ⊂ closedSets ϕ₂` on a finite ground type `X`, then there exists a
quasi-closed set `Q` of `ϕ₁` belonging to `closedSets ϕ₂`, obtained as an inclusion-minimal
member of `closedSets ϕ₂ \ closedSets ϕ₁`. -/
theorem quasInc [Finite X] {ϕ₁ ϕ₂ : ClosureOperator (Set X)}
    (hss : closedSets ϕ₁ ⊂ closedSets ϕ₂) :
    ∃ Q : Set X, IsQuasiClosedByInter ϕ₁ Q ∧ Q ∈ closedSets ϕ₂ := by
  have hne : (closedSets ϕ₂ \ closedSets ϕ₁).Nonempty := Set.sdiff_nonempty.mpr hss.not_subset
  obtain ⟨A, ⟨hA2, hA1⟩, hAmin⟩ := (closedSets ϕ₂ \ closedSets ϕ₁).toFinite.exists_minimal hne
  refine ⟨A, ⟨hA1, fun B hB1 ↦ ?_⟩, hA2⟩
  by_cases hBA1 : B ∩ A ∈ closedSets ϕ₁
  · exact Or.inr hBA1
  · have hB2 : B ∈ closedSets ϕ₂ := hss.subset hB1
    have hBA2 : B ∩ A ∈ closedSets ϕ₂ := inter_mem_closedSets hB2 hA2
    have hEq : B ∩ A = A :=
      subset_antisymm inter_subset_right (hAmin ⟨hBA2, hBA1⟩ inter_subset_right)
    exact Or.inl (hEq ▸ inter_subset_left)

/-- Variant of `quasInc` stated with `Set.IsQuasiClosed (closedSets ϕ₁) Q`. -/
theorem quasInc_isQuasiClosed [Finite X] {ϕ₁ ϕ₂ : ClosureOperator (Set X)}
    (hss : closedSets ϕ₁ ⊂ closedSets ϕ₂) :
    ∃ Q : Set X, Set.IsQuasiClosed (closedSets ϕ₁) Q ∧ Q ∈ closedSets ϕ₂ := by
  obtain ⟨Q, hQ, hQ2⟩ := quasInc hss
  exact ⟨Q, isQuasiClosedByInter_iff_isQuasiClosed.mp hQ, hQ2⟩

/-- Closure-system formulation of the quasi-closed inclusion property for two closure systems
`F₁ ⊂ F₂` on a finite ground type `X`. -/
theorem quasInc_of_isClosureSystem [Finite X] {F₁ F₂ : Set (Set X)}
    (hF₁ : Set.IsClosureSystem F₁) (hF₂ : Set.IsClosureSystem F₂) (hss : F₁ ⊂ F₂) :
    ∃ Q : Set X, Set.IsQuasiClosed F₁ Q ∧ Q ∈ F₂ := by
  obtain ⟨ϕ₁, rfl⟩ := exists_closureOperator_of_isClosureSystem hF₁
  obtain ⟨ϕ₂, rfl⟩ := exists_closureOperator_of_isClosureSystem hF₂
  exact quasInc_isQuasiClosed hss

/-- If `closedSets ϕ₁ ⊆ closedSets ϕ₂` and no quasi-closed set of `ϕ₁` lies in `closedSets ϕ₂`,
then `closedSets ϕ₁ = closedSets ϕ₂`. -/
theorem closedSets_eq_of_subset_of_forall_notMem [Finite X]
    {ϕ₁ ϕ₂ : ClosureOperator (Set X)} (hsub : closedSets ϕ₁ ⊆ closedSets ϕ₂)
    (hno : ∀ Q : Set X, IsQuasiClosedByInter ϕ₁ Q → Q ∉ closedSets ϕ₂) :
    closedSets ϕ₁ = closedSets ϕ₂ := by
  by_contra hne
  obtain ⟨Q, hQ, hQ2⟩ := quasInc (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  exact hno Q hQ hQ2

end QuasInc

section QuasBasis

variable {X : Type*}

/-- Every closed set of `ϕ` obeys every implication in `Γ` if and only if `r.conclusion ⊆
ϕ r.premise` for all `r ∈ Γ`. -/
theorem closedSets_subset_baseClosedSets_iff (ϕ : ClosureOperator (Set X))
    (Γ : Set (Set.Implication X)) :
    closedSets ϕ ⊆ Set.baseClosedSets Γ ↔ ∀ r ∈ Γ, r.conclusion ⊆ ϕ r.premise := by
  refine ⟨fun hsub r hr ↦ ?_, fun hval S hS ↦ ?_⟩
  · have hmem : ϕ r.premise ∈ closedSets ϕ := mem_closedSets_iff.mpr (ϕ.idempotent r.premise)
    have hsat := hsub hmem hr
    rw [Set.Implication.satisfiedBy_iff] at hsat
    exact hsat (ϕ.le_closure r.premise)
  · rw [Set.mem_baseClosedSets_iff, Set.satisfiesBase_iff]
    intro r hr
    rw [Set.Implication.satisfiedBy_iff]
    intro hprem
    exact (hval r hr).trans ((ϕ.monotone hprem).trans_eq (mem_closedSets_iff.mp hS))

/-- A subset `Q : Set X` fails to belong to `Set.baseClosedSets Γ` if and only if some
implication `r ∈ Γ` has `r.premise ⊆ Q` and `¬ r.conclusion ⊆ Q`. -/
theorem notMem_baseClosedSets_iff {Γ : Set (Set.Implication X)} {Q : Set X} :
    Q ∉ Set.baseClosedSets Γ ↔ ∃ r ∈ Γ, r.premise ⊆ Q ∧ ¬ r.conclusion ⊆ Q := by
  rw [Set.mem_baseClosedSets_iff, Set.satisfiesBase_iff]
  push Not
  simp only [Set.Implication.satisfiedBy_iff]
  push Not
  rfl

/-- All quasi-closed sets of `ϕ` lie outside `Set.baseClosedSets Γ` if and only if each
quasi-closed set `Q` is violated by some implication `r ∈ Γ`. -/
theorem forall_isQuasiClosedByInter_notMem_baseClosedSets_iff (ϕ : ClosureOperator (Set X))
    (Γ : Set (Set.Implication X)) :
    (∀ Q : Set X, IsQuasiClosedByInter ϕ Q → Q ∉ Set.baseClosedSets Γ) ↔
      ∀ Q : Set X, IsQuasiClosedByInter ϕ Q →
        ∃ r ∈ Γ, r.premise ⊆ Q ∧ ¬ r.conclusion ⊆ Q :=
  forall₂_congr fun _ _ ↦ notMem_baseClosedSets_iff

/-- Characterization of implication bases on a finite closure system `⟨X, ϕ⟩` via quasi-closed
sets: `Set.baseClosedSets Γ = closedSets ϕ` if and only if every `(A → B) ∈ Γ` satisfies
`B ⊆ ϕ A` and every quasi-closed set `Q` admits `(A → B) ∈ Γ` with `A ⊆ Q` and `B ⊈ Q`. -/
theorem quasBasis [Finite X] (ϕ : ClosureOperator (Set X)) (Γ : Set (Set.Implication X)) :
    Set.baseClosedSets Γ = closedSets ϕ ↔
      (∀ r ∈ Γ, r.conclusion ⊆ ϕ r.premise) ∧
        ∀ Q : Set X, IsQuasiClosedByInter ϕ Q →
          ∃ r ∈ Γ, r.premise ⊆ Q ∧ ¬ r.conclusion ⊆ Q := by
  refine ⟨fun hEq ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · exact (closedSets_subset_baseClosedSets_iff ϕ Γ).mp hEq.symm.subset
  · intro Q hQ
    refine notMem_baseClosedSets_iff.mp ?_
    rw [hEq]
    exact hQ.1
  · have hsub : closedSets ϕ ⊆ Set.baseClosedSets Γ :=
      (closedSets_subset_baseClosedSets_iff ϕ Γ).mpr h1
    have hno : ∀ Q : Set X, IsQuasiClosedByInter ϕ Q → Q ∉ closedSets (baseClosureOperator Γ) := by
      intro Q hQ hQmem
      rw [closedSets_baseClosureOperator] at hQmem
      exact (notMem_baseClosedSets_iff.mpr (h2 Q hQ)) hQmem
    have hEq : closedSets ϕ = closedSets (baseClosureOperator Γ) :=
      closedSets_eq_of_subset_of_forall_notMem
        ((closedSets_baseClosureOperator Γ) ▸ hsub) hno
    rw [closedSets_baseClosureOperator] at hEq
    exact hEq.symm

/-- Equivalence `quasBasis` phrased in terms of `IsBasisFor ϕ Γ` and
`Set.IsQuasiClosed (closedSets ϕ) Q`. -/
theorem quasBasis_isBasisFor [Finite X] (ϕ : ClosureOperator (Set X))
    (Γ : Set (Set.Implication X)) :
    IsBasisFor ϕ Γ ↔
      (∀ r ∈ Γ, r.conclusion ⊆ ϕ r.premise) ∧
        ∀ Q : Set X, Set.IsQuasiClosed (closedSets ϕ) Q →
          ∃ r ∈ Γ, r.premise ⊆ Q ∧ ¬ r.conclusion ⊆ Q := by
  rw [isBasisFor_iff, quasBasis ϕ Γ]
  refine and_congr_right fun _ ↦ ⟨fun h Q hQ ↦ ?_, fun h Q hQ ↦ ?_⟩
  · exact h Q (isQuasiClosedByInter_iff_isQuasiClosed.mpr hQ)
  · exact h Q (isQuasiClosedByInter_iff_isQuasiClosed.mp hQ)

/-- Any set of valid implications containing a basis for `ϕ` is again a basis for `ϕ`. -/
theorem isBasisFor_of_subset_of_forall_valid [Finite X] {ϕ : ClosureOperator (Set X)}
    {Γ₀ Γ : Set (Set.Implication X)} (hsub : Γ₀ ⊆ Γ) (hΓ₀ : IsBasisFor ϕ Γ₀)
    (hval : ∀ r ∈ Γ, r.conclusion ⊆ ϕ r.premise) :
    IsBasisFor ϕ Γ := by
  refine (quasBasis_isBasisFor ϕ Γ).mpr ⟨hval, fun Q hQ ↦ ?_⟩
  obtain ⟨r, hr, hprem, hnot⟩ := ((quasBasis_isBasisFor ϕ Γ₀).mp hΓ₀).2 Q hQ
  exact ⟨r, hsub hr, hprem, hnot⟩

end QuasBasis

section MixBasis

variable {X : Type*}

/-- If `Q` is quasi-closed for `ϕ` (via intersection closure) and `A ⊆ Q` satisfies `¬ ϕ A ⊆ Q`,
then `ϕ A = ϕ Q`. -/
theorem closure_eq_of_subset_of_isQuasiClosedByInter {ϕ : ClosureOperator (Set X)}
    {Q A : Set X} (hQ : IsQuasiClosedByInter ϕ Q) (hAQ : A ⊆ Q) (hnot : ¬ ϕ A ⊆ Q) :
    ϕ A = ϕ Q := by
  have hPhiA : ϕ A ∈ closedSets ϕ := mem_closedSets_iff.mpr (ϕ.idempotent A)
  rcases hQ.2 (ϕ A) hPhiA with hQA | hinter
  · exact subset_antisymm (ϕ.monotone hAQ) ((ϕ.monotone hQA).trans_eq (ϕ.idempotent A))
  · have hsub : ϕ A ⊆ ϕ A ∩ Q := ϕ.closure_min (subset_inter (ϕ.le_closure A) hAQ) hinter
    exact absurd (hsub.trans inter_subset_right) hnot

/-- If `Q` is quasi-closed for `ϕ` and `A ⊆ Q` satisfies `¬ ϕ A ⊆ Q`, then `ϕ A = ϕ Q`. -/
theorem closure_eq_of_subset_of_isQuasiClosed {ϕ : ClosureOperator (Set X)}
    {Q A : Set X} (hQ : Set.IsQuasiClosed (closedSets ϕ) Q) (hAQ : A ⊆ Q) (hnot : ¬ ϕ A ⊆ Q) :
    ϕ A = ϕ Q :=
  closure_eq_of_subset_of_isQuasiClosedByInter (isQuasiClosedByInter_iff_isQuasiClosed.mpr hQ)
    hAQ hnot

/-- In any implication basis `Γ` of a finite closure system `⟨X, ϕ⟩`, every quasi-closed set `Q`
is separated by some `(A → B) ∈ Γ` with `A ⊆ Q`, `B ⊈ Q`, and `ϕ A = ϕ Q`. -/
theorem exists_mem_isBasisFor_of_isQuasiClosed [Finite X] {ϕ : ClosureOperator (Set X)}
    {Γ : Set (Set.Implication X)} (hΓ : IsBasisFor ϕ Γ) {Q : Set X}
    (hQ : Set.IsQuasiClosed (closedSets ϕ) Q) :
    ∃ r ∈ Γ, r.premise ⊆ Q ∧ ¬ r.conclusion ⊆ Q ∧ ϕ r.premise = ϕ Q := by
  obtain ⟨hval, hcov⟩ := (quasBasis_isBasisFor ϕ Γ).mp hΓ
  obtain ⟨r, hr, hprem, hnot⟩ := hcov Q hQ
  have hnotPhi : ¬ ϕ r.premise ⊆ Q := fun hsub ↦ hnot ((hval r hr).trans hsub)
  exact ⟨r, hr, hprem, hnot, closure_eq_of_subset_of_isQuasiClosed hQ hprem hnotPhi⟩

/-- Independence of essential-set implication classes: given a family of bases `Γ_ E` indexed by
the essential sets `E ∈ essentialSets ϕ`, taking from each `Γ_ E` all implications with premise
closure `E` and forming their union yields a valid implication basis for `⟨X, ϕ⟩`. -/
theorem mixBasis [Finite X] (ϕ : ClosureOperator (Set X))
    (Γ_ : Set X → Set (Set.Implication X))
    (hΓ : ∀ E ∈ essentialSets ϕ, IsBasisFor ϕ (Γ_ E)) :
    IsBasisFor ϕ (⋃ E ∈ essentialSets ϕ, {r ∈ Γ_ E | ϕ r.premise = E}) := by
  refine (quasBasis_isBasisFor ϕ _).mpr ⟨?_, fun Q hQ ↦ ?_⟩
  · intro r hr
    simp only [mem_iUnion, mem_sep_iff, exists_prop] at hr
    rcases hr with ⟨E, hE, hrE, _⟩
    exact ((quasBasis_isBasisFor ϕ (Γ_ E)).mp (hΓ E hE)).1 r hrE
  · have hEss : ϕ Q ∈ essentialSets ϕ := ⟨Q, hQ, rfl⟩
    obtain ⟨r, hr, hprem, hnot, hPhi⟩ :=
      exists_mem_isBasisFor_of_isQuasiClosed (hΓ (ϕ Q) hEss) hQ
    refine ⟨r, ?_, hprem, hnot⟩
    simp only [mem_iUnion, mem_sep_iff, exists_prop]
    exact ⟨ϕ Q, hEss, hr, hPhi⟩

/-- Finite `Fin n`-indexed enumeration form of `mixBasis`: for an enumeration `E : Fin n → Set X`
of `essentialSets ϕ` and bases `Γ_ i` of `ϕ`, the union `⋃ i, {r ∈ Γ_ i | ϕ r.premise = E i}` is
an implication basis for `⟨X, ϕ⟩`. -/
theorem mixBasis_fin [Finite X] (ϕ : ClosureOperator (Set X)) (n : ℕ)
    (E : Fin n → Set X) (hE : Set.range E = essentialSets ϕ)
    (Γ_ : Fin n → Set (Set.Implication X)) (hΓ : ∀ i : Fin n, IsBasisFor ϕ (Γ_ i)) :
    IsBasisFor ϕ (⋃ i : Fin n, {r ∈ Γ_ i | ϕ r.premise = E i}) := by
  refine (quasBasis_isBasisFor ϕ _).mpr ⟨?_, fun Q hQ ↦ ?_⟩
  · intro r hr
    simp only [mem_iUnion, mem_sep_iff] at hr
    rcases hr with ⟨i, hri, _⟩
    exact ((quasBasis_isBasisFor ϕ (Γ_ i)).mp (hΓ i)).1 r hri
  · have hEss : ϕ Q ∈ essentialSets ϕ := ⟨Q, hQ, rfl⟩
    have hRange : ϕ Q ∈ Set.range E := hE ▸ hEss
    rcases hRange with ⟨i, hi⟩
    obtain ⟨r, hr, hprem, hnot, hPhi⟩ :=
      exists_mem_isBasisFor_of_isQuasiClosed (hΓ i) hQ
    refine ⟨r, ?_, hprem, hnot⟩
    simp only [mem_iUnion, mem_sep_iff]
    exact ⟨i, hr, hPhi.trans hi.symm⟩

/-- On a finite ground type `X`, the essential sets of `ϕ` admit an injective `Fin n`
enumeration. -/
theorem exists_fin_enum_essentialSets [Finite X] (ϕ : ClosureOperator (Set X)) :
    ∃ (n : ℕ) (E : Fin n → Set X), Function.Injective E ∧ Set.range E = essentialSets ϕ := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (essentialSets ϕ)
  refine ⟨n, fun i ↦ (e.symm i).1, ?_, ?_⟩
  · intro i j hEq
    exact e.symm.injective (Subtype.ext hEq)
  · ext S
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).2, fun hS ↦ ⟨e ⟨S, hS⟩, ?_⟩⟩
    simp

/-- Restricting any implication basis `Γ` of a finite closure system `⟨X, ϕ⟩` to those
implications whose premise closure is essential yields an implication basis for `⟨X, ϕ⟩`. -/
theorem essentialRestriction_isBasisFor [Finite X] {ϕ : ClosureOperator (Set X)}
    {Γ : Set (Set.Implication X)} (hΓ : IsBasisFor ϕ Γ) :
    IsBasisFor ϕ {r ∈ Γ | ϕ r.premise ∈ essentialSets ϕ} := by
  have hEq :
      (⋃ E ∈ essentialSets ϕ, {r ∈ Γ | ϕ r.premise = E}) =
        {r ∈ Γ | ϕ r.premise ∈ essentialSets ϕ} := by
    ext r
    simp only [mem_iUnion, mem_sep_iff, exists_prop]
    exact ⟨fun ⟨E, hE, hr, hEqE⟩ ↦ ⟨hr, hEqE ▸ hE⟩,
      fun ⟨hr, hEss⟩ ↦ ⟨ϕ r.premise, hEss, hr, rfl⟩⟩
  rw [← hEq]
  exact mixBasis ϕ (fun _ ↦ Γ) fun _ _ ↦ hΓ

/-- Replacing the implications of basis `Γ₁` whose premise closure equals `E` with those of
another basis `Γ₂` yields a valid implication basis for `⟨X, ϕ⟩`. -/
theorem replaceEssentialClass_isBasisFor [Finite X] {ϕ : ClosureOperator (Set X)}
    {Γ₁ Γ₂ : Set (Set.Implication X)} (hΓ₁ : IsBasisFor ϕ Γ₁) (hΓ₂ : IsBasisFor ϕ Γ₂)
    (E : Set X) :
    IsBasisFor ϕ ({r ∈ Γ₂ | ϕ r.premise = E} ∪ {r ∈ Γ₁ | ϕ r.premise ≠ E}) := by
  classical
  let Γ_ : Set X → Set (Set.Implication X) := fun E' ↦ if E' = E then Γ₂ else Γ₁
  have hMix : IsBasisFor ϕ (⋃ E' ∈ essentialSets ϕ, {r ∈ Γ_ E' | ϕ r.premise = E'}) := by
    refine mixBasis ϕ Γ_ fun E' _ ↦ ?_
    by_cases hEE' : E' = E
    · simpa [Γ_, hEE'] using hΓ₂
    · simpa [Γ_, hEE'] using hΓ₁
  refine isBasisFor_of_subset_of_forall_valid (Γ₀ := ⋃ E' ∈ essentialSets ϕ,
      {r ∈ Γ_ E' | ϕ r.premise = E'}) ?_ hMix ?_
  · intro r hr
    simp only [mem_iUnion, mem_sep_iff, exists_prop] at hr
    rcases hr with ⟨E', _, hrE', hEq⟩
    by_cases hEE' : E' = E
    · left
      simp only [Γ_, hEE', ↓reduceIte] at hrE'
      exact ⟨hrE', hEq.trans hEE'⟩
    · right
      simp only [Γ_, hEE', ↓reduceIte] at hrE'
      exact ⟨hrE', hEq ▸ hEE'⟩
  · intro r hr
    rcases hr with ⟨hr2, _⟩ | ⟨hr1, _⟩
    · exact ((quasBasis_isBasisFor ϕ Γ₂).mp hΓ₂).1 r hr2
    · exact ((quasBasis_isBasisFor ϕ Γ₁).mp hΓ₁).1 r hr1

end MixBasis

end Papers.arxiv_2304_06837
