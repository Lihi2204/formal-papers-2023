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

public import PaperLib.Order.Closure.ImplicationalBase.ClosureSystem
public import Papers.arxiv_2304_06837.ImplicationalBase

/-!
# Closure Systems, Quasi-Closed Sets, Saturation, and Critical Sets

This module formalizes the foundational definitions and background results of Todd Bichoupan,
*Independence of Essential Sets in Finite Implication Bases* (`arXiv:2304.06837v2`), bridging
`ClosureOperator (Set X)` with the canonical `PaperLib.Order.ImplicationalBase` carriers
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2304_06837.closedSets`, `Papers.arxiv_2304_06837.isClosureSystem_closedSets`,
  `Papers.arxiv_2304_06837.closedSets_injective`,
  `Papers.arxiv_2304_06837.closureOperatorEquivClosureSystem`: correspondence between closure
  operators on `Set X` and closure systems (intersection-closed families containing `Set.univ`).
- `Papers.arxiv_2304_06837.Obeys`, `Papers.arxiv_2304_06837.baseClosedSets_isClosureSystem`,
  `Papers.arxiv_2304_06837.baseClosureOperator`, `Papers.arxiv_2304_06837.IsBasisFor`:
  implications, satisfaction, induced closure systems, and implication bases.
- `Papers.arxiv_2304_06837.IsQuasiClosedByInter`,
  `Papers.arxiv_2304_06837.isQuasiClosedByInter_iff_isQuasiClosed`,
  `Papers.arxiv_2304_06837.essentialSets`,
  `Papers.arxiv_2304_06837.closedOrQuasiClosedSets`,
  `Papers.arxiv_2304_06837.isClosureSystem_closedOrQuasiClosedSets`,
  `Papers.arxiv_2304_06837.saturationOp`: quasi-closed sets via intersection closure,
  essential sets, and the saturation closure operator.
- `Papers.arxiv_2304_06837.IsCritical`, `Papers.arxiv_2304_06837.isCritical_iff_isPseudoClosed`,
  `Papers.arxiv_2304_06837.guiguesDuquenne_criticalClosureBase`,
  `Papers.arxiv_2304_06837.guiguesDuquenne_basis_covers_critical`: critical sets and the
  Guigues–Duquenne background theorems on finite closure systems.

## Source correspondence

Corresponds to the introductory definitions and background results of
`main.tex` (lines 39–53).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_06837

open Set
open PaperLib
open ImplicationalBase

section ClosureSystems

variable {X : Type*}

/-- The family of closed subsets associated with a closure operator `ϕ : ClosureOperator (Set X)`.
-/
@[expose] def closedSets (ϕ : ClosureOperator (Set X)) : Set (Set X) :=
  {A : Set X | ϕ.IsClosed A}

/-- Definitional equality for `closedSets`. -/
theorem closedSets_def (ϕ : ClosureOperator (Set X)) :
    closedSets ϕ = {A : Set X | ϕ.IsClosed A} :=
  rfl

/-- Membership in `closedSets ϕ` means `ϕ A = A`. -/
@[simp, grind =]
theorem mem_closedSets_iff {ϕ : ClosureOperator (Set X)} {A : Set X} :
    A ∈ closedSets ϕ ↔ ϕ A = A :=
  ϕ.isClosed_iff

/-- The whole ground set `Set.univ` belongs to `closedSets ϕ`. -/
theorem univ_mem_closedSets (ϕ : ClosureOperator (Set X)) : Set.univ ∈ closedSets ϕ :=
  mem_closedSets_iff.mpr ϕ.closure_top

/-- Any intersection of closed sets of `ϕ` is closed. -/
theorem sInter_mem_closedSets {ϕ : ClosureOperator (Set X)} {D : Set (Set X)}
    (hD : D ⊆ closedSets ϕ) : ⋂₀ D ∈ closedSets ϕ :=
  ϕ.sInf_isClosed fun _ hS ↦ hD hS

/-- Binary intersection of closed sets of `ϕ` is closed. -/
theorem inter_mem_closedSets {ϕ : ClosureOperator (Set X)} {A B : Set X}
    (hA : A ∈ closedSets ϕ) (hB : B ∈ closedSets ϕ) : A ∩ B ∈ closedSets ϕ := by
  rw [← sInter_pair]
  exact sInter_mem_closedSets (pair_subset hA hB)

/-- The family `closedSets ϕ` forms a canonical closure system `Set.IsClosureSystem`. -/
theorem isClosureSystem_closedSets (ϕ : ClosureOperator (Set X)) :
    Set.IsClosureSystem (closedSets ϕ) :=
  ⟨univ_mem_closedSets ϕ, fun _ hD ↦ sInter_mem_closedSets hD⟩

/-- The hull of `A` in `closedSets ϕ` agrees with `ϕ A`. -/
@[simp]
theorem convexityHull_closedSets_eq (ϕ : ClosureOperator (Set X)) (A : Set X) :
    Set.convexityHull (closedSets ϕ) A = ϕ A := by
  apply subset_antisymm
  · exact Set.convexityHull_min (ϕ.le_closure A) (mem_closedSets_iff.mpr (ϕ.idempotent A))
  · refine Set.subset_sInter fun _ hS ↦ ?_
    exact (mem_closedSets_iff.mp hS.1) ▸ ϕ.monotone hS.2

/-- Distinct closure operators on `Set X` generate distinct families of closed sets. -/
theorem closedSets_injective : Function.Injective (closedSets (X := X)) := by
  intro ϕ₁ ϕ₂ hEq
  refine ClosureOperator.ext_isClosed ϕ₁ ϕ₂ fun A ↦ ?_
  have hmem : A ∈ closedSets ϕ₁ ↔ A ∈ closedSets ϕ₂ := by rw [hEq]
  simpa only [closedSets_def, mem_ofPred_eq] using hmem

/-- Every closure system `F` on `X` is the family of closed sets of some closure operator on
`Set X`. -/
theorem exists_closureOperator_of_isClosureSystem {F : Set (Set X)}
    (hF : Set.IsClosureSystem F) :
    ∃ ϕ : ClosureOperator (Set X), closedSets ϕ = F := by
  refine ⟨hF.closureOperator, ?_⟩
  ext A
  simp only [mem_closedSets_iff, Set.IsClosureSystem.coe_closureOperator]
  exact hF.convexityHull_eq_self_iff

/-- Canonical equivalence between closure operators on `Set X` and closure systems on `X`. -/
@[expose] def closureOperatorEquivClosureSystem :
    ClosureOperator (Set X) ≃ {F : Set (Set X) // Set.IsClosureSystem F} where
  toFun ϕ := ⟨closedSets ϕ, isClosureSystem_closedSets ϕ⟩
  invFun F := F.2.closureOperator
  left_inv ϕ := by
    apply closedSets_injective
    ext A
    simp only [mem_closedSets_iff, Set.IsClosureSystem.coe_closureOperator,
      convexityHull_closedSets_eq]
  right_inv F := by
    ext A
    simp only [mem_closedSets_iff, Set.IsClosureSystem.coe_closureOperator]
    exact F.2.convexityHull_eq_self_iff

@[simp]
theorem closureOperatorEquivClosureSystem_apply (ϕ : ClosureOperator (Set X)) :
    (closureOperatorEquivClosureSystem ϕ).1 = closedSets ϕ :=
  rfl

@[simp]
theorem closureOperatorEquivClosureSystem_symm_apply
    (F : {F : Set (Set X) // Set.IsClosureSystem F}) :
    closureOperatorEquivClosureSystem.symm F = F.2.closureOperator :=
  rfl

end ClosureSystems

section Implications

variable {X : Type*}

/-- A subset `S : Set X` obeys an implication `r : Set.Implication X` if `r.premise ⊈ S` or
`r.conclusion ⊆ S`. -/
@[expose] def Obeys (S : Set X) (r : Set.Implication X) : Prop :=
  ¬ (r.premise ⊆ S) ∨ r.conclusion ⊆ S

/-- Definitional equality for `Obeys`. -/
theorem obeys_def (S : Set X) (r : Set.Implication X) :
    Obeys S r = (¬ (r.premise ⊆ S) ∨ r.conclusion ⊆ S) :=
  rfl

/-- Obedience coincides with `Set.Implication.SatisfiedBy`. -/
@[simp, grind =]
theorem obeys_iff_satisfiedBy {S : Set X} {r : Set.Implication X} :
    Obeys S r ↔ r.SatisfiedBy S := by
  rw [obeys_def, Set.Implication.satisfiedBy_iff, imp_iff_not_or]

/-- The family of subsets obeying all implications in `Γ` forms a closure system. -/
theorem baseClosedSets_isClosureSystem (Γ : Set (Set.Implication X)) :
    Set.IsClosureSystem (Set.baseClosedSets Γ) :=
  ⟨Set.univ_mem_baseClosedSets Γ, fun _ hD ↦ Set.sInter_mem_baseClosedSets hD⟩

/-- The closure operator associated with the closure system of subsets obeying `Γ`. -/
@[expose] def baseClosureOperator (Γ : Set (Set.Implication X)) : ClosureOperator (Set X) :=
  (baseClosedSets_isClosureSystem Γ).closureOperator

/-- Definitional equality for `baseClosureOperator`. -/
theorem baseClosureOperator_def (Γ : Set (Set.Implication X)) :
    baseClosureOperator Γ = (baseClosedSets_isClosureSystem Γ).closureOperator :=
  rfl

/-- The closed sets of `baseClosureOperator Γ` are precisely `Set.baseClosedSets Γ`. -/
@[simp]
theorem closedSets_baseClosureOperator (Γ : Set (Set.Implication X)) :
    closedSets (baseClosureOperator Γ) = Set.baseClosedSets Γ := by
  ext S
  simp only [mem_closedSets_iff, baseClosureOperator_def,
    Set.IsClosureSystem.coe_closureOperator]
  exact (baseClosedSets_isClosureSystem Γ).convexityHull_eq_self_iff

/-- An implication set `Γ` is an implication basis for `⟨X, ϕ⟩` if the sets obeying `Γ` are
precisely the closed sets of `ϕ`. -/
@[expose] def IsBasisFor (ϕ : ClosureOperator (Set X)) (Γ : Set (Set.Implication X)) : Prop :=
  Set.IsImplicationalBase (closedSets ϕ) Γ

/-- Definitional equality for `IsBasisFor`. -/
theorem isBasisFor_def (ϕ : ClosureOperator (Set X)) (Γ : Set (Set.Implication X)) :
    IsBasisFor ϕ Γ = Set.IsImplicationalBase (closedSets ϕ) Γ :=
  rfl

/-- `Γ` is an implication basis for `ϕ` if and only if `Set.baseClosedSets Γ = closedSets ϕ`. -/
@[simp, grind =]
theorem isBasisFor_iff {ϕ : ClosureOperator (Set X)} {Γ : Set (Set.Implication X)} :
    IsBasisFor ϕ Γ ↔ Set.baseClosedSets Γ = closedSets ϕ :=
  Iff.rfl

end Implications

section QuasiClosedAndCritical

variable {X : Type*}

/-- A subset `Q : Set X` is quasi-closed for `⟨X, ϕ⟩` if `Q ∉ closedSets ϕ` and for every closed
set `S ∈ closedSets ϕ`, either `Q ⊆ S` or `S ∩ Q ∈ closedSets ϕ`. -/
@[expose] def IsQuasiClosedByInter (ϕ : ClosureOperator (Set X)) (Q : Set X) : Prop :=
  Q ∉ closedSets ϕ ∧ ∀ S ∈ closedSets ϕ, Q ⊆ S ∨ S ∩ Q ∈ closedSets ϕ

/-- Definitional equality for `IsQuasiClosedByInter`. -/
theorem isQuasiClosedByInter_def (ϕ : ClosureOperator (Set X)) (Q : Set X) :
    IsQuasiClosedByInter ϕ Q =
      (Q ∉ closedSets ϕ ∧ ∀ S ∈ closedSets ϕ, Q ⊆ S ∨ S ∩ Q ∈ closedSets ϕ) :=
  rfl

/-- `IsQuasiClosedByInter ϕ Q` holds if and only if `Q ∉ closedSets ϕ` and adjoining `Q` to
`closedSets ϕ` yields a closure system (closed under arbitrary intersections). -/
theorem isQuasiClosedByInter_iff_isClosureSystem_insert {ϕ : ClosureOperator (Set X)}
    {Q : Set X} :
    IsQuasiClosedByInter ϕ Q ↔
      Q ∉ closedSets ϕ ∧ Set.IsClosureSystem (insert Q (closedSets ϕ)) := by
  refine ⟨fun ⟨hnot, hpair⟩ ↦ ⟨hnot, Or.inr (univ_mem_closedSets ϕ), fun D hD ↦ ?_⟩,
    fun ⟨hnot, hsys⟩ ↦ ⟨hnot, fun S hS ↦ ?_⟩⟩
  · by_cases hQD : Q ∈ D
    · let D' : Set (Set X) := D \ {Q}
      have hD'sub : D' ⊆ closedSets ϕ := fun S hS ↦ (hD hS.1).resolve_left hS.2
      have hSclosed : ⋂₀ D' ∈ closedSets ϕ := sInter_mem_closedSets hD'sub
      have hDeq : ⋂₀ D = (⋂₀ D') ∩ Q := by
        ext x
        simp only [mem_sInter, mem_inter_iff, D', mem_sdiff, mem_singleton_iff]
        refine ⟨fun hx ↦ ⟨fun S hS ↦ hx S hS.1, hx Q hQD⟩, fun ⟨h1, h2⟩ S hSD ↦ ?_⟩
        by_cases hSQ : S = Q
        · exact hSQ ▸ h2
        · exact h1 S ⟨hSD, hSQ⟩
      rw [hDeq]
      rcases hpair (⋂₀ D') hSclosed with hsub | hmem
      · rw [inter_eq_right.mpr hsub]
        exact Or.inl rfl
      · exact Or.inr hmem
    · have hDsub : D ⊆ closedSets ϕ := fun S hSD ↦ (hD hSD).resolve_left fun hSQ ↦ hQD (hSQ ▸ hSD)
      exact Or.inr (sInter_mem_closedSets hDsub)
  · have hinter : S ∩ Q ∈ insert Q (closedSets ϕ) :=
      hsys.inter_mem (Or.inr hS) (Or.inl rfl)
    rcases hinter with hQ | hC
    · left
      intro x hx
      rw [← hQ] at hx
      exact hx.1
    · right
      exact hC

/-- The paper's intersection-closure definition of quasi-closed sets coincides with
`Set.IsQuasiClosed (closedSets ϕ)`. -/
@[simp, grind =]
theorem isQuasiClosedByInter_iff_isQuasiClosed {ϕ : ClosureOperator (Set X)} {Q : Set X} :
    IsQuasiClosedByInter ϕ Q ↔ Set.IsQuasiClosed (closedSets ϕ) Q := by
  rw [isQuasiClosedByInter_def, Set.isQuasiClosed_iff]
  refine and_congr_right fun _ ↦ ⟨fun hinter A hAQ hss ↦ ?_, fun hhull S hS ↦ ?_⟩
  · rw [convexityHull_closedSets_eq, convexityHull_closedSets_eq] at hss
    rw [convexityHull_closedSets_eq]
    rcases hinter (ϕ A) (mem_closedSets_iff.mpr (ϕ.idempotent A)) with hQsub | hinterClosed
    · exact absurd (subset_antisymm hss.subset (ϕ.closure_min hQsub
        (mem_closedSets_iff.mpr (ϕ.idempotent A)))) hss.ne
    · have hsub : ϕ A ⊆ ϕ A ∩ Q := ϕ.closure_min (subset_inter (ϕ.le_closure A) hAQ) hinterClosed
      exact hsub.trans inter_subset_right
  · by_cases hQsub : Q ⊆ S
    · exact Or.inl hQsub
    · right
      let S' : Set X := S ∩ ϕ Q
      have hS'closed : S' ∈ closedSets ϕ :=
        inter_mem_closedSets hS (mem_closedSets_iff.mpr (ϕ.idempotent Q))
      have hS'ss : S' ⊂ ϕ Q := by
        refine ssubset_iff_subset_ne.mpr ⟨inter_subset_right, fun hEq ↦ hQsub ?_⟩
        exact (ϕ.le_closure Q).trans (hEq ▸ inter_subset_left)
      have hS'Q : S' ∩ Q ∈ closedSets ϕ := by
        have hHull : Set.convexityHull (closedSets ϕ) (S' ∩ Q) ⊂
            Set.convexityHull (closedSets ϕ) Q := by
          rw [convexityHull_closedSets_eq, convexityHull_closedSets_eq]
          have hsub : ϕ (S' ∩ Q) ⊆ S' :=
            ϕ.closure_min inter_subset_left hS'closed
          exact hsub.trans_ssubset hS'ss
        have hsubQ : ϕ (S' ∩ Q) ⊆ Q := by
          rw [← convexityHull_closedSets_eq]
          exact hhull inter_subset_right hHull
        have hsubS' : ϕ (S' ∩ Q) ⊆ S' := ϕ.closure_min inter_subset_left hS'closed
        rw [mem_closedSets_iff]
        exact subset_antisymm (subset_inter hsubS' hsubQ) (ϕ.le_closure _)
      have hEq : S' ∩ Q = S ∩ Q := by
        ext x
        exact ⟨fun ⟨⟨hxS, _⟩, hxQ⟩ ↦ ⟨hxS, hxQ⟩,
          fun ⟨hxS, hxQ⟩ ↦ ⟨⟨hxS, ϕ.le_closure Q hxQ⟩, hxQ⟩⟩
      exact hEq ▸ hS'Q

/-- The family of essential sets of `⟨X, ϕ⟩`: closures `ϕ Q` of quasi-closed sets `Q`. -/
@[expose] def essentialSets (ϕ : ClosureOperator (Set X)) : Set (Set X) :=
  {E : Set X | ∃ Q : Set X, Set.IsQuasiClosed (closedSets ϕ) Q ∧ ϕ Q = E}

/-- Definitional equality for `essentialSets`. -/
theorem essentialSets_def (ϕ : ClosureOperator (Set X)) :
    essentialSets ϕ = {E : Set X | ∃ Q : Set X, Set.IsQuasiClosed (closedSets ϕ) Q ∧ ϕ Q = E} :=
  rfl

/-- Membership in `essentialSets ϕ` coincides with `Set.IsEssentialClosed (closedSets ϕ)`. -/
@[simp, grind =]
theorem mem_essentialSets_iff_isEssentialClosed {ϕ : ClosureOperator (Set X)} {E : Set X} :
    E ∈ essentialSets ϕ ↔ Set.IsEssentialClosed (closedSets ϕ) E := by
  rw [essentialSets_def, Set.isEssentialClosed_iff]
  refine ⟨fun ⟨Q, hQ, hQE⟩ ↦ ⟨?_, Q, hQ, ?_⟩, fun ⟨_, Q, hQ, hQE⟩ ↦ ⟨Q, hQ, ?_⟩⟩
  · rw [← hQE, mem_closedSets_iff]
    exact ϕ.idempotent Q
  · rw [convexityHull_closedSets_eq]
    exact hQE
  · rwa [convexityHull_closedSets_eq] at hQE

/-- The union `F ∪ Q` of closed sets and quasi-closed sets of `ϕ`. -/
@[expose] def closedOrQuasiClosedSets (ϕ : ClosureOperator (Set X)) : Set (Set X) :=
  {Y : Set X | Y ∈ closedSets ϕ ∨ Set.IsQuasiClosed (closedSets ϕ) Y}

/-- Definitional equality for `closedOrQuasiClosedSets`. -/
theorem closedOrQuasiClosedSets_def (ϕ : ClosureOperator (Set X)) :
    closedOrQuasiClosedSets ϕ =
      {Y : Set X | Y ∈ closedSets ϕ ∨ Set.IsQuasiClosed (closedSets ϕ) Y} :=
  rfl

@[simp, grind =]
theorem mem_closedOrQuasiClosedSets_iff {ϕ : ClosureOperator (Set X)} {Y : Set X} :
    Y ∈ closedOrQuasiClosedSets ϕ ↔ Y ∈ closedSets ϕ ∨ Set.IsQuasiClosed (closedSets ϕ) Y :=
  Iff.rfl

/-- `F ∪ Q` is closed under set intersections and contains `Set.univ`, forming a closure system. -/
theorem isClosureSystem_closedOrQuasiClosedSets (ϕ : ClosureOperator (Set X)) :
    Set.IsClosureSystem (closedOrQuasiClosedSets ϕ) :=
  (isClosureSystem_closedSets ϕ).isClosureSystem_closeds_saturation

/-- The saturation closure operator `σ` associated with a finite closure system `⟨X, ϕ⟩`. -/
@[expose] def saturationOp [Finite X] (ϕ : ClosureOperator (Set X)) : ClosureOperator (Set X) :=
  (isClosureSystem_closedSets ϕ).saturationClosureOperator

/-- Definitional equality for `saturationOp`. -/
theorem saturationOp_def [Finite X] (ϕ : ClosureOperator (Set X)) :
    saturationOp ϕ = (isClosureSystem_closedSets ϕ).saturationClosureOperator :=
  rfl

@[simp]
theorem coe_saturationOp [Finite X] (ϕ : ClosureOperator (Set X)) :
    ⇑(saturationOp ϕ) = Set.saturation (closedSets ϕ) :=
  rfl

@[simp]
theorem closedSets_saturationOp [Finite X] (ϕ : ClosureOperator (Set X)) :
    closedSets (saturationOp ϕ) = closedOrQuasiClosedSets ϕ := by
  ext Y
  simp [closedSets_def, saturationOp_def, closedOrQuasiClosedSets_def]

/-- A quasi-closed set `Q` is *critical* if there is no quasi-closed strict subset `S ⊂ Q` with
`ϕ S = ϕ Q`. -/
@[expose] def IsCritical (ϕ : ClosureOperator (Set X)) (Q : Set X) : Prop :=
  Set.IsQuasiClosed (closedSets ϕ) Q ∧
    ¬ ∃ S : Set X, Set.IsQuasiClosed (closedSets ϕ) S ∧ S ⊂ Q ∧ ϕ S = ϕ Q

/-- Definitional equality for `IsCritical`. -/
theorem isCritical_def (ϕ : ClosureOperator (Set X)) (Q : Set X) :
    IsCritical ϕ Q =
      (Set.IsQuasiClosed (closedSets ϕ) Q ∧
        ¬ ∃ S : Set X, Set.IsQuasiClosed (closedSets ϕ) S ∧ S ⊂ Q ∧ ϕ S = ϕ Q) :=
  rfl

/-- `IsCritical ϕ Q` coincides with `Set.IsPseudoClosed (closedSets ϕ) Q`. -/
@[simp, grind =]
theorem isCritical_iff_isPseudoClosed {ϕ : ClosureOperator (Set X)} {Q : Set X} :
    IsCritical ϕ Q ↔ Set.IsPseudoClosed (closedSets ϕ) Q := by
  rw [isCritical_def, Set.isPseudoClosed_iff]
  refine and_congr_right fun _ ↦ ⟨fun h S hS hHull hSQ ↦ ?_, fun h ⟨S, hS, hss, hEq⟩ ↦ ?_⟩
  · by_contra hNot
    exact h ⟨S, hS, ssubset_iff_subset_ne.mpr ⟨hSQ, fun hEq ↦ hNot (hEq ▸ Subset.rfl)⟩, by
      simpa only [convexityHull_closedSets_eq] using hHull⟩
  · have hHull : Set.convexityHull (closedSets ϕ) S = Set.convexityHull (closedSets ϕ) Q := by
      simpa only [convexityHull_closedSets_eq] using hEq
    exact hss.not_subset (h hS hHull hss.subset)

/-- Guigues–Duquenne (1986): on a finite set `X`, `{C → ϕ C : C is critical}` is an implication
basis for `⟨X, ϕ⟩`. -/
theorem guiguesDuquenne_criticalClosureBase [Finite X] (ϕ : ClosureOperator (Set X)) :
    IsBasisFor ϕ {r : Set.Implication X | ∃ C, IsCritical ϕ C ∧ r = ⟨C, ϕ C⟩} := by
  rw [isBasisFor_iff]
  ext S
  have hCan := Set.isImplicationalBase_canonicalBase (isClosureSystem_closedSets ϕ)
  have hmemCan : S ∈ closedSets ϕ ↔ Set.SatisfiesBase (Set.canonicalBase (closedSets ϕ)) S :=
    hCan.mem_iff_satisfiesBase
  rw [Set.mem_baseClosedSets_iff, hmemCan, Set.satisfiesBase_iff, Set.satisfiesBase_iff]
  refine ⟨fun hS r hr ↦ ?_, fun hS r hr ↦ ?_⟩
  · rcases Set.mem_canonicalBase_iff.mp hr with ⟨P, hP, rfl⟩
    have hPcrit : IsCritical ϕ P := isCritical_iff_isPseudoClosed.mpr hP
    have hSat := hS ⟨P, hPcrit, rfl⟩
    rw [Set.Implication.satisfiedBy_iff] at hSat ⊢
    intro hPS
    rw [convexityHull_closedSets_eq]
    exact sdiff_subset.trans (hSat hPS)
  · rcases hr with ⟨C, hC, rfl⟩
    have hP : Set.IsPseudoClosed (closedSets ϕ) C := isCritical_iff_isPseudoClosed.mp hC
    have hSat := hS (Set.mem_canonicalBase_iff.mpr ⟨C, hP, rfl⟩)
    rw [Set.Implication.satisfiedBy_iff] at hSat ⊢
    intro hCS
    rw [convexityHull_closedSets_eq] at hSat
    intro x hx
    by_cases hxC : x ∈ C
    · exact hCS hxC
    · exact hSat hCS ⟨hx, hxC⟩

/-- Guigues–Duquenne (1986): for any implication basis `Γ` of a finite closure system `⟨X, ϕ⟩` and
any critical set `C`, there exists `(A → B) ∈ Γ` with `σ A = C`, and in particular `ϕ A` is
essential. -/
theorem guiguesDuquenne_basis_covers_critical [Finite X] {ϕ : ClosureOperator (Set X)}
    {Γ : Set (Set.Implication X)} (hΓ : IsBasisFor ϕ Γ) {C : Set X} (hC : IsCritical ϕ C) :
    ∃ r ∈ Γ, saturationOp ϕ r.premise = C ∧ ϕ r.premise ∈ essentialSets ϕ := by
  have hP : Set.IsPseudoClosed (closedSets ϕ) C := isCritical_iff_isPseudoClosed.mp hC
  have hSys := isClosureSystem_closedSets ϕ
  obtain ⟨r, hr, hprem, hHull⟩ :=
    Set.IsImplicationalBase.exists_premise_subset_of_isPseudoClosed hSys hΓ hP
  have hSat : saturationOp ϕ r.premise = C := by
    rw [coe_saturationOp]
    exact hP.saturation_eq_of_subset_of_convexityHull_eq hSys hprem hHull
  have hEss : ϕ r.premise ∈ essentialSets ϕ := by
    refine mem_essentialSets_iff_isEssentialClosed.mpr ⟨?_, C, hP.isQuasiClosed, ?_⟩
    · exact mem_closedSets_iff.mpr (ϕ.idempotent r.premise)
    · rw [← hHull]
      exact convexityHull_closedSets_eq ϕ r.premise
  exact ⟨r, hr, hSat, hEss⟩

end QuasiClosedAndCritical

end Papers.arxiv_2304_06837
