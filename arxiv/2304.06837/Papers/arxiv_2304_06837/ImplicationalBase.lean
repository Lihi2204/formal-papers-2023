module

public import PaperLib.Order.Closure.ImplicationalBase.ClosureSystem
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.FinCases

/-!
# Implicational Bases and Optimality for Finite Closure Systems

Self-contained definitions and results on implicational bases, the Guigues–Duquenne canonical base,
size functionals (`leftSize`, `rightSize`, `totalSize`), Wild's left–right optimality decomposition,
and concrete `Fin 3` witnesses supporting `Papers.arxiv_2304_06837`.
-/

public section

open Set
open PaperLib

namespace Papers.arxiv_2304_06837.ImplicationalBase.Set

/-! ### Implications, Satisfaction, and Implicational Bases -/

section Defs

variable {α : Type*}

/-- An implication `premise → conclusion` on a ground type `α`. -/
@[ext]
structure Implication (α : Type*) where
  /-- The premise (antecedent) subset of the implication. -/
  premise : _root_.Set α
  /-- The conclusion (consequent) subset of the implication. -/
  conclusion : _root_.Set α

instance [Finite α] : Finite (Implication α) :=
  Finite.of_injective (fun r : Implication α ↦ (r.premise, r.conclusion)) fun r₁ r₂ h ↦ by
    cases r₁
    cases r₂
    simp_all

/-- A subset `S` satisfies an implication `r` if `r.premise ⊆ S` implies `r.conclusion ⊆ S`. -/
@[expose]
def Implication.SatisfiedBy (r : Implication α) (S : _root_.Set α) : Prop :=
  r.premise ⊆ S → r.conclusion ⊆ S

/-- Logical characterization of `Implication.SatisfiedBy`. -/
@[simp, grind =]
theorem Implication.satisfiedBy_iff {r : Implication α} {S : _root_.Set α} :
    r.SatisfiedBy S ↔ (r.premise ⊆ S → r.conclusion ⊆ S) :=
  Iff.rfl

/-- A subset `S` satisfies a set of implications `Γ` if it satisfies every `r ∈ Γ`. -/
@[expose]
def SatisfiesBase (Γ : _root_.Set (Implication α)) (S : _root_.Set α) : Prop :=
  ∀ ⦃r : Implication α⦄, r ∈ Γ → r.SatisfiedBy S

/-- Logical characterization of `SatisfiesBase`. -/
theorem satisfiesBase_iff {Γ : _root_.Set (Implication α)} {S : _root_.Set α} :
    SatisfiesBase Γ S ↔ ∀ ⦃r : Implication α⦄, r ∈ Γ → r.SatisfiedBy S :=
  Iff.rfl

/-- Satisfaction of a singleton implication base. -/
@[simp]
theorem satisfiesBase_singleton_iff {r : Implication α} {S : _root_.Set α} :
    SatisfiesBase {r} S ↔ r.SatisfiedBy S := by
  simp [SatisfiesBase]

/-- Satisfaction of an inserted implication base. -/
@[simp]
theorem satisfiesBase_insert_iff {r : Implication α} {Γ : _root_.Set (Implication α)}
    {S : _root_.Set α} :
    SatisfiesBase (insert r Γ) S ↔ r.SatisfiedBy S ∧ SatisfiesBase Γ S := by
  simp [SatisfiesBase]

/-- The family of subsets satisfying all implications in `Γ`. -/
@[expose]
def baseClosedSets (Γ : _root_.Set (Implication α)) : _root_.Set (_root_.Set α) :=
  {S : _root_.Set α | SatisfiesBase Γ S}

/-- Membership characterization for `baseClosedSets`. -/
@[simp, grind =]
theorem mem_baseClosedSets_iff {Γ : _root_.Set (Implication α)} {S : _root_.Set α} :
    S ∈ baseClosedSets Γ ↔ SatisfiesBase Γ S :=
  Iff.rfl

/-- `Set.univ` belongs to `baseClosedSets Γ`. -/
theorem univ_mem_baseClosedSets (Γ : _root_.Set (Implication α)) :
    _root_.Set.univ ∈ baseClosedSets Γ :=
  fun _ _ _ ↦ subset_univ _

/-- `baseClosedSets Γ` is closed under arbitrary intersections. -/
theorem sInter_mem_baseClosedSets {Γ : _root_.Set (Implication α)} {D : _root_.Set (_root_.Set α)}
    (hD : D ⊆ baseClosedSets Γ) : ⋂₀ D ∈ baseClosedSets Γ := by
  intro r hr hprem x hx S hSD
  exact hD hSD hr (hprem.trans (sInter_subset_of_mem hSD)) hx

/-- `Γ` is an implicational base of a family `C` if `baseClosedSets Γ = C`. -/
@[expose]
def IsImplicationalBase (C : _root_.Set (_root_.Set α)) (Γ : _root_.Set (Implication α)) : Prop :=
  baseClosedSets Γ = C

/-- Logical characterization of `IsImplicationalBase`. -/
theorem isImplicationalBase_iff {C : _root_.Set (_root_.Set α)} {Γ : _root_.Set (Implication α)} :
    IsImplicationalBase C Γ ↔ baseClosedSets Γ = C :=
  Iff.rfl

/-- Membership in `C` is equivalent to satisfying any implicational base `Γ` of `C`. -/
theorem IsImplicationalBase.mem_iff_satisfiesBase {C : _root_.Set (_root_.Set α)}
    {Γ : _root_.Set (Implication α)} (hΓ : IsImplicationalBase C Γ) {S : _root_.Set α} :
    S ∈ C ↔ SatisfiesBase Γ S := by
  rw [← hΓ, mem_baseClosedSets_iff]

/-- The slice of `Γ` consisting of implications whose premise has `C`-closure `K`. -/
@[expose]
def implicationClass (C : _root_.Set (_root_.Set α)) (Γ : _root_.Set (Implication α))
    (K : _root_.Set α) : _root_.Set (Implication α) :=
  {r ∈ Γ | _root_.Set.convexityHull C r.premise = K}

/-- Membership characterization for `implicationClass`. -/
@[simp, grind =]
theorem mem_implicationClass_iff {C : _root_.Set (_root_.Set α)} {Γ : _root_.Set (Implication α)}
    {K : _root_.Set α} {r : Implication α} :
    r ∈ implicationClass C Γ K ↔ r ∈ Γ ∧ _root_.Set.convexityHull C r.premise = K :=
  Iff.rfl

private lemma conclusion_subset_hull_of_isImplicationalBase {C : _root_.Set (_root_.Set α)}
    {Γ : _root_.Set (Implication α)} (hC : PaperLib.Set.IsClosureSystem C)
    (hΓ : IsImplicationalBase C Γ) {r : Implication α} (hr : r ∈ Γ) :
    r.conclusion ⊆ _root_.Set.convexityHull C r.premise :=
  hΓ.mem_iff_satisfiesBase.mp (hC.convexityHull_mem r.premise) hr
    (_root_.Set.subset_convexityHull C r.premise)

private lemma exists_refuting_of_isQuasiClosed {C : _root_.Set (_root_.Set α)}
    {Γ : _root_.Set (Implication α)} (hC : PaperLib.Set.IsClosureSystem C)
    (hΓ : IsImplicationalBase C Γ) {Q : _root_.Set α} (hQ : PaperLib.Set.IsQuasiClosed C Q) :
    ∃ r ∈ Γ, r.premise ⊆ Q ∧ ¬ r.conclusion ⊆ Q ∧
      _root_.Set.convexityHull C r.premise = _root_.Set.convexityHull C Q := by
  have hNot : ¬ SatisfiesBase Γ Q := fun hSat ↦ hQ.notMem (hΓ.mem_iff_satisfiesBase.mpr hSat)
  rw [satisfiesBase_iff] at hNot
  push Not at hNot
  obtain ⟨r, hr, hNotR⟩ := hNot
  rw [Implication.satisfiedBy_iff] at hNotR
  push Not at hNotR
  refine ⟨r, hr, hNotR.1, hNotR.2, ?_⟩
  have hSub : _root_.Set.convexityHull C r.premise ⊆ _root_.Set.convexityHull C Q :=
    _root_.Set.convexityHull_mono hNotR.1
  by_contra hNe
  have hHullSub : _root_.Set.convexityHull C r.premise ⊆ Q :=
    hQ.2 hNotR.1 (ssubset_iff_subset_ne.mpr ⟨hSub, hNe⟩)
  exact hNotR.2 ((conclusion_subset_hull_of_isImplicationalBase hC hΓ hr).trans hHullSub)

private lemma isImplicationalBase_iff_quas [Finite α] {C : _root_.Set (_root_.Set α)}
    {Γ : _root_.Set (Implication α)} (hC : PaperLib.Set.IsClosureSystem C) :
    IsImplicationalBase C Γ ↔
      (∀ r ∈ Γ, r.conclusion ⊆ _root_.Set.convexityHull C r.premise) ∧
        ∀ Q : _root_.Set α, PaperLib.Set.IsQuasiClosed C Q →
          ∃ r ∈ Γ, r.premise ⊆ Q ∧ ¬ r.conclusion ⊆ Q := by
  refine ⟨fun hΓ ↦ ⟨fun _ hr ↦ conclusion_subset_hull_of_isImplicationalBase hC hΓ hr,
      fun _ hQ ↦ ?_⟩, fun ⟨hVal, hRef⟩ ↦ ?_⟩
  · obtain ⟨r, hr, hPrem, hNot, _⟩ := exists_refuting_of_isQuasiClosed hC hΓ hQ
    exact ⟨r, hr, hPrem, hNot⟩
  · refine subset_antisymm ?_ fun S hSC r hr hPrem ↦ ?_
    · by_contra hNotSub
      have hNe : (baseClosedSets Γ \ C).Nonempty := sdiff_nonempty.mpr hNotSub
      obtain ⟨Q, ⟨hQbase, hQnotC⟩, hQmin⟩ := (baseClosedSets Γ \ C).toFinite.exists_minimal hNe
      have hQQC : PaperLib.Set.IsQuasiClosed C Q := by
        refine ⟨hQnotC, fun A hAQ hss ↦ ?_⟩
        have hHullBase : _root_.Set.convexityHull C A ∈ baseClosedSets Γ := by
          intro r hr hPrem
          exact (hVal r hr).trans ((_root_.Set.convexityHull_mono hPrem).trans_eq
            (hC.convexityHull_idem A))
        have hInterBase : _root_.Set.convexityHull C A ∩ Q ∈ baseClosedSets Γ := by
          rw [← sInter_pair]
          exact sInter_mem_baseClosedSets (pair_subset hHullBase hQbase)
        have hInterC : _root_.Set.convexityHull C A ∩ Q ∈ C := by
          by_contra hNotC
          have hEq : _root_.Set.convexityHull C A ∩ Q = Q :=
            subset_antisymm inter_subset_right (hQmin ⟨hInterBase, hNotC⟩ inter_subset_right)
          have hQsub : Q ⊆ _root_.Set.convexityHull C A := hEq ▸ inter_subset_left
          exact hss.not_subset (_root_.Set.convexityHull_min hQsub (hC.convexityHull_mem A))
        exact (_root_.Set.convexityHull_min
          (subset_inter (_root_.Set.subset_convexityHull C A) hAQ) hInterC).trans
          inter_subset_right
      obtain ⟨r, hr, hPrem, hNot⟩ := hRef Q hQQC
      exact hNot (hQbase hr hPrem)
    · exact (hVal r hr).trans ((_root_.Set.convexityHull_mono hPrem).trans_eq
        (_root_.Set.convexityHull_eq_self hSC))

/-- Every pseudo-closed set `P` is covered by some rule `r ∈ Γ` with `r.premise ⊆ P` and the same
closure as `P`. -/
theorem IsImplicationalBase.exists_premise_subset_of_isPseudoClosed {C : _root_.Set (_root_.Set α)}
    {Γ : _root_.Set (Implication α)} (hC : PaperLib.Set.IsClosureSystem C)
    (hΓ : IsImplicationalBase C Γ) {P : _root_.Set α} (hP : PaperLib.Set.IsPseudoClosed C P) :
    ∃ r ∈ Γ, r.premise ⊆ P ∧
      _root_.Set.convexityHull C r.premise = _root_.Set.convexityHull C P := by
  obtain ⟨r, hr, hPrem, _, hHull⟩ := exists_refuting_of_isQuasiClosed hC hΓ hP.isQuasiClosed
  exact ⟨r, hr, hPrem, hHull⟩

/-- Splicing the `K`-slice of one base into another yields an implicational base of `C`. -/
theorem IsImplicationalBase.sdiff_implicationClass_union [Finite α]
    {C : _root_.Set (_root_.Set α)} {Γ₁ Γ₂ : _root_.Set (Implication α)}
    (hΓ₁ : IsImplicationalBase C Γ₁) (hC : PaperLib.Set.IsClosureSystem C)
    (hΓ₂ : IsImplicationalBase C Γ₂) {K : _root_.Set α} (_hK : K ∈ C) :
    IsImplicationalBase C ((Γ₁ \ implicationClass C Γ₁ K) ∪ implicationClass C Γ₂ K) := by
  rw [isImplicationalBase_iff_quas hC]
  refine ⟨fun r hr ↦ ?_, fun Q hQ ↦ ?_⟩
  · rcases hr with ⟨hr₁, _⟩ | ⟨hr₂, _⟩
    · exact conclusion_subset_hull_of_isImplicationalBase hC hΓ₁ hr₁
    · exact conclusion_subset_hull_of_isImplicationalBase hC hΓ₂ hr₂
  · by_cases hEq : _root_.Set.convexityHull C Q = K
    · obtain ⟨r, hr, hPrem, hNot, hHull⟩ := exists_refuting_of_isQuasiClosed hC hΓ₂ hQ
      exact ⟨r, Or.inr ⟨hr, hHull.trans hEq⟩, hPrem, hNot⟩
    · obtain ⟨r, hr, hPrem, hNot, hHull⟩ := exists_refuting_of_isQuasiClosed hC hΓ₁ hQ
      exact ⟨r, Or.inl ⟨hr, fun hCls ↦ hEq (hHull.symm.trans hCls.2)⟩, hPrem, hNot⟩

/-- The Guigues–Duquenne canonical base `{P → (hull P \ P) | P pseudo-closed}` of `C`. -/
@[expose]
def canonicalBase (C : _root_.Set (_root_.Set α)) : _root_.Set (Implication α) :=
  {r : Implication α |
    ∃ P, PaperLib.Set.IsPseudoClosed C P ∧ r = ⟨P, _root_.Set.convexityHull C P \ P⟩}

/-- Membership characterization for `canonicalBase`. -/
theorem mem_canonicalBase_iff {C : _root_.Set (_root_.Set α)} {r : Implication α} :
    r ∈ canonicalBase C ↔
      ∃ P, PaperLib.Set.IsPseudoClosed C P ∧ r = ⟨P, _root_.Set.convexityHull C P \ P⟩ :=
  Iff.rfl

/-- On a finite ground type, `canonicalBase C` is an implicational base for `C`. -/
theorem isImplicationalBase_canonicalBase [Finite α] {C : _root_.Set (_root_.Set α)}
    (hC : PaperLib.Set.IsClosureSystem C) :
    IsImplicationalBase C (canonicalBase C) := by
  rw [isImplicationalBase_iff_quas hC]
  refine ⟨?_, fun Q hQ ↦ ?_⟩
  · rintro r ⟨P, _, rfl⟩
    exact sdiff_subset
  · obtain ⟨P, hP, hPQ, hHull⟩ := PaperLib.Set.exists_isPseudoClosed_subset_of_isQuasiClosed hQ
    refine ⟨⟨P, _root_.Set.convexityHull C P \ P⟩, ⟨P, hP, rfl⟩, hPQ, fun hSub ↦ ?_⟩
    have hHullQ : _root_.Set.convexityHull C Q ⊆ Q := by
      intro x hx
      rw [← hHull] at hx
      by_cases hxP : x ∈ P
      · exact hPQ hxP
      · exact hSub ⟨hx, hxP⟩
    have hQeq : _root_.Set.convexityHull C Q = Q :=
      subset_antisymm hHullQ (_root_.Set.subset_convexityHull C Q)
    exact hQ.notMem ((hC.convexityHull_eq_self_iff).mp hQeq)

end Defs

/-! ### Size Functionals and Optimality -/

section Optimality

variable {α : Type*}

/-- Sum of premise cardinalities over all implications in `Γ`. -/
@[expose]
noncomputable def leftSize (Γ : _root_.Set (Implication α)) : ℕ :=
  ∑ᶠ r ∈ Γ, r.premise.ncard

/-- Sum of conclusion cardinalities over all implications in `Γ`. -/
@[expose]
noncomputable def rightSize (Γ : _root_.Set (Implication α)) : ℕ :=
  ∑ᶠ r ∈ Γ, r.conclusion.ncard

/-- Sum of premise and conclusion cardinalities over all implications in `Γ`. -/
@[expose]
noncomputable def totalSize (Γ : _root_.Set (Implication α)) : ℕ :=
  ∑ᶠ r ∈ Γ, (r.premise.ncard + r.conclusion.ncard)

/-- Definitional equality for `rightSize`. -/
theorem rightSize_def (Γ : _root_.Set (Implication α)) :
    rightSize Γ = ∑ᶠ r ∈ Γ, r.conclusion.ncard :=
  rfl

private lemma finsum_mem_nat_mono {β : Type*} [Finite β] {f : β → ℕ} {s t : _root_.Set β}
    (hst : s ⊆ t) : (∑ᶠ x ∈ s, f x) ≤ ∑ᶠ x ∈ t, f x := by
  have h : t = s ∪ (t \ s) := (union_sdiff_cancel hst).symm
  rw [h, finsum_mem_union disjoint_sdiff_self_right s.toFinite (t \ s).toFinite]
  exact Nat.le_add_right _ _

private lemma finsum_mem_nat_le_of_le {β : Type*} {f g : β → ℕ} {s : _root_.Set β}
    (hs : s.Finite) (hle : ∀ x ∈ s, f x ≤ g x) :
    (∑ᶠ x ∈ s, f x) ≤ ∑ᶠ x ∈ s, g x := by
  refine _root_.Set.Finite.induction_on_subset
    (motive := fun t _ ↦ (∑ᶠ x ∈ t, f x) ≤ ∑ᶠ x ∈ t, g x)
    s hs (by simp) fun {a t} has hts hat ih ↦ ?_
  rw [finsum_mem_insert f hat (hs.subset hts), finsum_mem_insert g hat (hs.subset hts)]
  exact Nat.add_le_add (hle a has) ih

private lemma finsum_mem_eq_finsum_fiber [Finite α] (f : Implication α → ℕ)
    (C : _root_.Set (_root_.Set α)) (Γ : _root_.Set (Implication α)) :
    (∑ᶠ r ∈ Γ, f r) = ∑ᶠ K : _root_.Set α, ∑ᶠ r ∈ implicationClass C Γ K, f r := by
  classical
  have : Fintype (_root_.Set α) := Fintype.ofFinite _
  rw [finsum_mem_eq_finite_toFinset_sum f Γ.toFinite,
    finsum_eq_sum_of_fintype (f := fun K : _root_.Set α ↦ ∑ᶠ r ∈ implicationClass C Γ K, f r)]
  have hFiber : ∀ K : _root_.Set α,
      (∑ᶠ r ∈ implicationClass C Γ K, f r) =
        ∑ r ∈ Γ.toFinite.toFinset with _root_.Set.convexityHull C r.premise = K, f r := by
    intro K
    rw [finsum_mem_eq_finite_toFinset_sum f (implicationClass C Γ K).toFinite]
    congr 1
    ext r
    simp [implicationClass]
  simp_rw [hFiber]
  exact (Finset.sum_fiberwise (s := Γ.toFinite.toFinset)
    (g := fun r : Implication α ↦ _root_.Set.convexityHull C r.premise) f).symm

/-- Disjoint union additivity for `leftSize`. -/
theorem leftSize_union [Finite α] {Γ₁ Γ₂ : _root_.Set (Implication α)} (h : Disjoint Γ₁ Γ₂) :
    leftSize (Γ₁ ∪ Γ₂) = leftSize Γ₁ + leftSize Γ₂ :=
  finsum_mem_union h Γ₁.toFinite Γ₂.toFinite

/-- Partition of `leftSize` across premise-closure classes. -/
theorem leftSize_eq_finsum_implicationClass [Finite α] (C : _root_.Set (_root_.Set α))
    (Γ : _root_.Set (Implication α)) :
    leftSize Γ = ∑ᶠ K : _root_.Set α, leftSize (implicationClass C Γ K) :=
  finsum_mem_eq_finsum_fiber (fun r ↦ r.premise.ncard) C Γ

/-- `rightSize` of a singleton implication base. -/
@[simp]
theorem rightSize_singleton (r : Implication α) :
    rightSize {r} = r.conclusion.ncard := by
  simp [rightSize]

/-- `rightSize` of an inserted implication base. -/
theorem rightSize_insert [Finite α] {r : Implication α} {Γ : _root_.Set (Implication α)}
    (hr : r ∉ Γ) :
    rightSize (insert r Γ) = r.conclusion.ncard + rightSize Γ :=
  finsum_mem_insert (fun s : Implication α ↦ s.conclusion.ncard) hr Γ.toFinite

/-- Monotonicity of `rightSize` under inclusion. -/
theorem rightSize_mono [Finite α] {Γ₁ Γ₂ : _root_.Set (Implication α)} (h : Γ₁ ⊆ Γ₂) :
    rightSize Γ₁ ≤ rightSize Γ₂ :=
  finsum_mem_nat_mono h

/-- Partition of `rightSize` across premise-closure classes. -/
theorem rightSize_eq_finsum_implicationClass [Finite α] (C : _root_.Set (_root_.Set α))
    (Γ : _root_.Set (Implication α)) :
    rightSize Γ = ∑ᶠ K : _root_.Set α, rightSize (implicationClass C Γ K) :=
  finsum_mem_eq_finsum_fiber (fun r ↦ r.conclusion.ncard) C Γ

/-- `totalSize` of a singleton implication base. -/
@[simp]
theorem totalSize_singleton (r : Implication α) :
    totalSize {r} = r.premise.ncard + r.conclusion.ncard := by
  simp [totalSize]

/-- `totalSize` of an inserted implication base. -/
theorem totalSize_insert [Finite α] {r : Implication α} {Γ : _root_.Set (Implication α)}
    (hr : r ∉ Γ) :
    totalSize (insert r Γ) = r.premise.ncard + r.conclusion.ncard + totalSize Γ :=
  finsum_mem_insert (fun s : Implication α ↦ s.premise.ncard + s.conclusion.ncard) hr Γ.toFinite

/-- Monotonicity of `totalSize` under inclusion. -/
theorem totalSize_mono [Finite α] {Γ₁ Γ₂ : _root_.Set (Implication α)} (h : Γ₁ ⊆ Γ₂) :
    totalSize Γ₁ ≤ totalSize Γ₂ :=
  finsum_mem_nat_mono h

/-- `totalSize Γ` equals `leftSize Γ + rightSize Γ`. -/
theorem totalSize_eq_leftSize_add_rightSize [Finite α] (Γ : _root_.Set (Implication α)) :
    totalSize Γ = leftSize Γ + rightSize Γ :=
  finsum_mem_add_distrib Γ.toFinite

/-- Partition of `totalSize` across premise-closure classes. -/
theorem totalSize_eq_finsum_implicationClass [Finite α] (C : _root_.Set (_root_.Set α))
    (Γ : _root_.Set (Implication α)) :
    totalSize Γ = ∑ᶠ K : _root_.Set α, totalSize (implicationClass C Γ K) :=
  finsum_mem_eq_finsum_fiber (fun r ↦ r.premise.ncard + r.conclusion.ncard) C Γ

/-- `Γ` is left-optimum for `C` if it is a base of `C` minimizing `leftSize`. -/
@[expose]
def IsLeftOptimumBase (C : _root_.Set (_root_.Set α)) (Γ : _root_.Set (Implication α)) : Prop :=
  IsImplicationalBase C Γ ∧ ∀ ⦃Γ'⦄, IsImplicationalBase C Γ' → leftSize Γ ≤ leftSize Γ'

/-- `Γ` is right-optimum for `C` if it is a base of `C` minimizing `rightSize`. -/
@[expose]
def IsRightOptimumBase (C : _root_.Set (_root_.Set α)) (Γ : _root_.Set (Implication α)) : Prop :=
  IsImplicationalBase C Γ ∧ ∀ ⦃Γ'⦄, IsImplicationalBase C Γ' → rightSize Γ ≤ rightSize Γ'

/-- `Γ` is optimum for `C` if it is a base of `C` minimizing `totalSize`. -/
@[expose]
def IsOptimumBase (C : _root_.Set (_root_.Set α)) (Γ : _root_.Set (Implication α)) : Prop :=
  IsImplicationalBase C Γ ∧ ∀ ⦃Γ'⦄, IsImplicationalBase C Γ' → totalSize Γ ≤ totalSize Γ'

/-- Logical characterization of `IsOptimumBase`. -/
theorem isOptimumBase_iff {C : _root_.Set (_root_.Set α)} {Γ : _root_.Set (Implication α)} :
    IsOptimumBase C Γ ↔
      IsImplicationalBase C Γ ∧ ∀ ⦃Γ'⦄, IsImplicationalBase C Γ' → totalSize Γ ≤ totalSize Γ' :=
  Iff.rfl

section WildCompression

private lemma minPremSpec (C : _root_.Set (_root_.Set α)) (P : _root_.Set α) :
    ∃ n : ℕ, ∃ Y : _root_.Set α,
      Y ⊆ P ∧ _root_.Set.convexityHull C Y = _root_.Set.convexityHull C P ∧ Y.ncard = n :=
  ⟨P.ncard, P, Subset.rfl, rfl, rfl⟩

private noncomputable def minPrem (C : _root_.Set (_root_.Set α)) (P : _root_.Set α) :
    _root_.Set α := by
  classical
  exact (Nat.find_spec (minPremSpec C P)).choose

private lemma minPrem_subset (C : _root_.Set (_root_.Set α)) (P : _root_.Set α) :
    minPrem C P ⊆ P := by
  classical
  exact (Nat.find_spec (minPremSpec C P)).choose_spec.1

private lemma convexityHull_minPrem (C : _root_.Set (_root_.Set α)) (P : _root_.Set α) :
    _root_.Set.convexityHull C (minPrem C P) = _root_.Set.convexityHull C P := by
  classical
  exact (Nat.find_spec (minPremSpec C P)).choose_spec.2.1

private lemma minPrem_ncard_le {C : _root_.Set (_root_.Set α)} {P Y : _root_.Set α}
    (hYP : Y ⊆ P) (hHull : _root_.Set.convexityHull C Y = _root_.Set.convexityHull C P) :
    (minPrem C P).ncard ≤ Y.ncard := by
  classical
  unfold minPrem
  rw [(Nat.find_spec (minPremSpec C P)).choose_spec.2.2]
  exact Nat.find_min' (minPremSpec C P) ⟨Y, hYP, hHull, rfl⟩

private noncomputable def pseudoOf [Finite α] (C : _root_.Set (_root_.Set α)) (Q : _root_.Set α) :
    _root_.Set α := by
  classical
  exact if PaperLib.Set.IsPseudoClosed C Q then Q
    else if hQ : PaperLib.Set.IsQuasiClosed C Q then
      (PaperLib.Set.exists_isPseudoClosed_subset_of_isQuasiClosed hQ).choose
    else Q

private lemma pseudoOf_isPseudoClosed [Finite α] {C : _root_.Set (_root_.Set α)} {Q : _root_.Set α}
    (hQ : PaperLib.Set.IsQuasiClosed C Q) :
    PaperLib.Set.IsPseudoClosed C (pseudoOf C Q) ∧ pseudoOf C Q ⊆ Q ∧
      _root_.Set.convexityHull C (pseudoOf C Q) = _root_.Set.convexityHull C Q := by
  classical
  unfold pseudoOf
  split_ifs with hP
  · exact ⟨hP, Subset.rfl, rfl⟩
  · exact (PaperLib.Set.exists_isPseudoClosed_subset_of_isQuasiClosed hQ).choose_spec

private def bucket [Finite α] (C : _root_.Set (_root_.Set α)) (Γ : _root_.Set (Implication α))
    (P : _root_.Set α) : _root_.Set (Implication α) :=
  {r ∈ Γ | PaperLib.Set.IsQuasiClosed C (PaperLib.Set.saturation C r.premise) ∧
    pseudoOf C (PaperLib.Set.saturation C r.premise) = P}

private noncomputable def compressedRule [Finite α] (C : _root_.Set (_root_.Set α))
    (Γ : _root_.Set (Implication α)) (P : _root_.Set α) : Implication α :=
  ⟨minPrem C P, ⋃ s ∈ bucket C Γ P, s.conclusion⟩

private noncomputable def compressedBase [Finite α] (C : _root_.Set (_root_.Set α))
    (Γ : _root_.Set (Implication α)) : _root_.Set (Implication α) :=
  compressedRule C Γ '' {P : _root_.Set α | PaperLib.Set.IsPseudoClosed C P}

private lemma compressedRule_injOn [Finite α] {C : _root_.Set (_root_.Set α)}
    (hC : PaperLib.Set.IsClosureSystem C) (Γ : _root_.Set (Implication α)) :
    InjOn (compressedRule C Γ) {P : _root_.Set α | PaperLib.Set.IsPseudoClosed C P} := by
  intro P₁ hP₁ P₂ hP₂ hEq
  have hPrem : minPrem C P₁ = minPrem C P₂ := congrArg Implication.premise hEq
  have hSat₁ : PaperLib.Set.saturation C (minPrem C P₁) = P₁ :=
    hP₁.saturation_eq_of_subset_of_convexityHull_eq hC (minPrem_subset C P₁)
      (convexityHull_minPrem C P₁)
  have hSat₂ : PaperLib.Set.saturation C (minPrem C P₂) = P₂ :=
    hP₂.saturation_eq_of_subset_of_convexityHull_eq hC (minPrem_subset C P₂)
      (convexityHull_minPrem C P₂)
  rw [← hSat₁, hPrem, hSat₂]

private lemma isImplicationalBase_compressedBase [Finite α] {C : _root_.Set (_root_.Set α)}
    {Γ : _root_.Set (Implication α)} (hC : PaperLib.Set.IsClosureSystem C)
    (hΓ : IsImplicationalBase C Γ) :
    IsImplicationalBase C (compressedBase C Γ) := by
  rw [isImplicationalBase_iff_quas hC]
  refine ⟨?_, fun Q hQ ↦ ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    refine iUnion₂_subset fun s hs ↦ ?_
    have hVal : s.conclusion ⊆ _root_.Set.convexityHull C s.premise :=
      conclusion_subset_hull_of_isImplicationalBase hC hΓ hs.1
    have hPs := (pseudoOf_isPseudoClosed hs.2.1).2.2
    rw [hs.2.2, PaperLib.Set.convexityHull_saturation hC] at hPs
    rw [compressedRule, convexityHull_minPrem, hPs]
    exact hVal
  · obtain ⟨r, hr, hPrem, hNot, hHull⟩ := exists_refuting_of_isQuasiClosed hC hΓ hQ
    have hSatSub : PaperLib.Set.saturation C r.premise ⊆ Q := by
      have hQfix : PaperLib.Set.saturation C Q = Q :=
        (PaperLib.Set.isQuasiClosed_iff_saturation.mp hQ).2
      exact (PaperLib.Set.saturation_mono hPrem).trans hQfix.subset
    have hSatNotC : PaperLib.Set.saturation C r.premise ∉ C := by
      intro hMem
      have hEq : PaperLib.Set.saturation C r.premise = _root_.Set.convexityHull C Q := by
        rw [← hHull, ← PaperLib.Set.convexityHull_saturation hC r.premise,
          _root_.Set.convexityHull_eq_self hMem]
      have hQeq : _root_.Set.convexityHull C Q = Q :=
        subset_antisymm (hEq ▸ hSatSub) (_root_.Set.subset_convexityHull C Q)
      exact hQ.notMem ((hC.convexityHull_eq_self_iff).mp hQeq)
    have hSatQC : PaperLib.Set.IsQuasiClosed C (PaperLib.Set.saturation C r.premise) :=
      PaperLib.Set.isQuasiClosed_iff_saturation.mpr
        ⟨hSatNotC, PaperLib.Set.saturation_idem C r.premise⟩
    obtain ⟨hP, hPsub, _⟩ := pseudoOf_isPseudoClosed hSatQC
    let P := pseudoOf C (PaperLib.Set.saturation C r.premise)
    refine ⟨compressedRule C Γ P, ⟨P, hP, rfl⟩,
      (minPrem_subset C P).trans (hPsub.trans hSatSub), fun hSub ↦ hNot ?_⟩
    have hrBuck : r ∈ bucket C Γ P := ⟨hr, hSatQC, rfl⟩
    exact (subset_biUnion_of_mem (u := fun s : Implication α ↦ s.conclusion) hrBuck).trans hSub

private lemma ncard_biUnion_le_finsum [Finite α] {β : Type*} [Finite β]
    (s : _root_.Set β) (f : β → _root_.Set α) :
    (⋃ x ∈ s, f x).ncard ≤ ∑ᶠ x ∈ s, (f x).ncard := by
  refine _root_.Set.Finite.induction_on_subset
    (motive := fun t _ ↦ (⋃ x ∈ t, f x).ncard ≤ ∑ᶠ x ∈ t, (f x).ncard)
    s s.toFinite (by simp) fun {a t} _ hts hat ih ↦ ?_
  rw [biUnion_insert, finsum_mem_insert (fun x ↦ (f x).ncard) hat (s.toFinite.subset hts)]
  exact (ncard_union_le (f a) (⋃ x ∈ t, f x)).trans (Nat.add_le_add_left ih _)

private lemma leftSize_compressedBase [Finite α] {C : _root_.Set (_root_.Set α)}
    (hC : PaperLib.Set.IsClosureSystem C) (Γ : _root_.Set (Implication α)) :
    leftSize (compressedBase C Γ) =
      ∑ᶠ P ∈ {P : _root_.Set α | PaperLib.Set.IsPseudoClosed C P}, (minPrem C P).ncard := by
  classical
  let PC : _root_.Set (_root_.Set α) := {P | PaperLib.Set.IsPseudoClosed C P}
  rw [leftSize, compressedBase,
    finsum_mem_eq_finite_toFinset_sum _ (compressedRule C Γ '' PC).toFinite,
    finsum_mem_eq_finite_toFinset_sum _ PC.toFinite]
  have hInj := compressedRule_injOn hC Γ
  refine (Finset.sum_bij (fun P _ ↦ compressedRule C Γ P)
    (fun P hP ↦ (compressedRule C Γ '' PC).toFinite.mem_toFinset.mpr
      ⟨P, PC.toFinite.mem_toFinset.mp hP, rfl⟩)
    (fun P₁ hP₁ P₂ hP₂ hEq ↦
      hInj (PC.toFinite.mem_toFinset.mp hP₁) (PC.toFinite.mem_toFinset.mp hP₂) hEq)
    (fun r hr ↦ by
      obtain ⟨P, hP, rfl⟩ := (compressedRule C Γ '' PC).toFinite.mem_toFinset.mp hr
      exact ⟨P, PC.toFinite.mem_toFinset.mpr hP, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma rightSize_compressedBase_le [Finite α] {C : _root_.Set (_root_.Set α)}
    (hC : PaperLib.Set.IsClosureSystem C) (Γ : _root_.Set (Implication α)) :
    rightSize (compressedBase C Γ) ≤ rightSize Γ := by
  classical
  let PC : _root_.Set (_root_.Set α) := {P | PaperLib.Set.IsPseudoClosed C P}
  have hEq : rightSize (compressedBase C Γ) =
      ∑ᶠ P ∈ PC, (⋃ s ∈ bucket C Γ P, s.conclusion).ncard := by
    rw [rightSize, compressedBase,
      finsum_mem_eq_finite_toFinset_sum _ (compressedRule C Γ '' PC).toFinite,
      finsum_mem_eq_finite_toFinset_sum _ PC.toFinite]
    have hInj := compressedRule_injOn hC Γ
    refine (Finset.sum_bij (fun P _ ↦ compressedRule C Γ P)
      (fun P hP ↦ (compressedRule C Γ '' PC).toFinite.mem_toFinset.mpr
        ⟨P, PC.toFinite.mem_toFinset.mp hP, rfl⟩)
      (fun P₁ hP₁ P₂ hP₂ hEq ↦
        hInj (PC.toFinite.mem_toFinset.mp hP₁) (PC.toFinite.mem_toFinset.mp hP₂) hEq)
      (fun r hr ↦ by
        obtain ⟨P, hP, rfl⟩ := (compressedRule C Γ '' PC).toFinite.mem_toFinset.mp hr
        exact ⟨P, PC.toFinite.mem_toFinset.mpr hP, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hEq]
  have hLe1 : (∑ᶠ P ∈ PC, (⋃ s ∈ bucket C Γ P, s.conclusion).ncard) ≤
      ∑ᶠ P ∈ PC, ∑ᶠ s ∈ bucket C Γ P, s.conclusion.ncard :=
    finsum_mem_nat_le_of_le PC.toFinite fun P _ ↦ ncard_biUnion_le_finsum (bucket C Γ P) _
  refine hLe1.trans ?_
  have hSumEq : (∑ᶠ P ∈ PC, ∑ᶠ s ∈ bucket C Γ P, s.conclusion.ncard) =
      ∑ᶠ s ∈ (⋃ P ∈ PC, bucket C Γ P), s.conclusion.ncard := by
    rw [finsum_mem_eq_finite_toFinset_sum _ PC.toFinite,
      finsum_mem_eq_finite_toFinset_sum _ (⋃ P ∈ PC, bucket C Γ P).toFinite]
    have hIn : ∀ P ∈ PC.toFinite.toFinset,
        (∑ᶠ s ∈ bucket C Γ P, s.conclusion.ncard) =
          ∑ s ∈ (bucket C Γ P).toFinite.toFinset, s.conclusion.ncard :=
      fun P _ ↦ finsum_mem_eq_finite_toFinset_sum _ (bucket C Γ P).toFinite
    rw [Finset.sum_congr rfl hIn]
    have hDisj : (PC.toFinite.toFinset : _root_.Set (_root_.Set α)).PairwiseDisjoint
        (fun P ↦ (bucket C Γ P).toFinite.toFinset) := by
      intro P₁ _ P₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro s hs₁ hs₂
      rw [Finite.mem_toFinset] at hs₁ hs₂
      exact hne (hs₁.2.2.symm.trans hs₂.2.2)
    rw [← Finset.sum_biUnion hDisj]
    congr 1
    ext s
    simp
  rw [hSumEq]
  exact finsum_mem_nat_mono (iUnion₂_subset fun _ _ _ hs ↦ hs.1)

private lemma sum_minPrem_le_leftSize [Finite α] {C : _root_.Set (_root_.Set α)}
    {Γ : _root_.Set (Implication α)} (hC : PaperLib.Set.IsClosureSystem C)
    (hΓ : IsImplicationalBase C Γ) :
    (∑ᶠ P ∈ {P : _root_.Set α | PaperLib.Set.IsPseudoClosed C P}, (minPrem C P).ncard) ≤
      leftSize Γ := by
  classical
  let PC : _root_.Set (_root_.Set α) := {P | PaperLib.Set.IsPseudoClosed C P}
  have hEx : ∀ P : _root_.Set α, PaperLib.Set.IsPseudoClosed C P →
      ∃ r ∈ Γ, r.premise ⊆ P ∧
        _root_.Set.convexityHull C r.premise = _root_.Set.convexityHull C P :=
    fun _ hP ↦ IsImplicationalBase.exists_premise_subset_of_isPseudoClosed hC hΓ hP
  let chooseRule : _root_.Set α → Implication α := fun P ↦
    if hP : PaperLib.Set.IsPseudoClosed C P then (hEx P hP).choose else ⟨∅, ∅⟩
  have hRuleMem : ∀ P ∈ PC, chooseRule P ∈ Γ := by
    intro P hP
    change PaperLib.Set.IsPseudoClosed C P at hP
    simp only [chooseRule, hP, ↓reduceDIte]
    exact (hEx P hP).choose_spec.1
  have hRuleSub : ∀ P ∈ PC, (chooseRule P).premise ⊆ P := by
    intro P hP
    change PaperLib.Set.IsPseudoClosed C P at hP
    simp only [chooseRule, hP, ↓reduceDIte]
    exact (hEx P hP).choose_spec.2.1
  have hRuleHull : ∀ P ∈ PC,
      _root_.Set.convexityHull C (chooseRule P).premise = _root_.Set.convexityHull C P := by
    intro P hP
    change PaperLib.Set.IsPseudoClosed C P at hP
    simp only [chooseRule, hP, ↓reduceDIte]
    exact (hEx P hP).choose_spec.2.2
  have hInj : InjOn chooseRule PC := by
    intro P₁ hP₁ P₂ hP₂ hEq
    have h1 := hP₁.saturation_eq_of_subset_of_convexityHull_eq hC (hRuleSub P₁ hP₁)
      (hRuleHull P₁ hP₁)
    have h2 := hP₂.saturation_eq_of_subset_of_convexityHull_eq hC (hRuleSub P₂ hP₂)
      (hRuleHull P₂ hP₂)
    rw [← h1, hEq, h2]
  have hLe1 : (∑ᶠ P ∈ PC, (minPrem C P).ncard) ≤ ∑ᶠ P ∈ PC, (chooseRule P).premise.ncard :=
    finsum_mem_nat_le_of_le PC.toFinite fun P hP ↦
      minPrem_ncard_le (hRuleSub P hP) (hRuleHull P hP)
  have hEqImg : (∑ᶠ P ∈ PC, (chooseRule P).premise.ncard) =
      ∑ᶠ r ∈ chooseRule '' PC, r.premise.ncard := by
    rw [finsum_mem_eq_finite_toFinset_sum _ PC.toFinite,
      finsum_mem_eq_finite_toFinset_sum _ (chooseRule '' PC).toFinite]
    exact Finset.sum_bij (fun P _ ↦ chooseRule P)
      (fun P hP ↦ (chooseRule '' PC).toFinite.mem_toFinset.mpr
        ⟨P, PC.toFinite.mem_toFinset.mp hP, rfl⟩)
      (fun P₁ hP₁ P₂ hP₂ hEq ↦
        hInj (PC.toFinite.mem_toFinset.mp hP₁) (PC.toFinite.mem_toFinset.mp hP₂) hEq)
      (fun r hr ↦ by
        obtain ⟨P, hP, rfl⟩ := (chooseRule '' PC).toFinite.mem_toFinset.mp hr
        exact ⟨P, PC.toFinite.mem_toFinset.mpr hP, rfl⟩)
      (fun _ _ ↦ rfl)
  refine hLe1.trans (hEqImg.trans_le ?_)
  exact finsum_mem_nat_mono (image_subset_iff.mpr hRuleMem)

end WildCompression

/-- **Wild's left–right optimality decomposition** (Wild 1994, Theorem 5(c)): on a finite ground
type, an implicational base is total-size optimum if and only if it is both left-optimum and
right-optimum. -/
theorem isOptimumBase_iff_isLeftOptimumBase_and_isRightOptimumBase [Finite α]
    {C : _root_.Set (_root_.Set α)} {Γ : _root_.Set (Implication α)}
    (hC : PaperLib.Set.IsClosureSystem C) :
    IsOptimumBase C Γ ↔ IsLeftOptimumBase C Γ ∧ IsRightOptimumBase C Γ := by
  refine ⟨fun hOpt ↦ ⟨⟨hOpt.1, fun Γ' hΓ' ↦ ?_⟩, ⟨hOpt.1, fun Γ' hΓ' ↦ ?_⟩⟩,
    fun ⟨hL, hR⟩ ↦ ⟨hL.1, fun Γ' hΓ' ↦ ?_⟩⟩
  · have hBase := isImplicationalBase_compressedBase hC hOpt.1
    have hTot := hOpt.2 hBase
    rw [totalSize_eq_leftSize_add_rightSize, totalSize_eq_leftSize_add_rightSize,
      leftSize_compressedBase hC] at hTot
    have hLeft := sum_minPrem_le_leftSize hC hΓ'
    have hRight := rightSize_compressedBase_le hC Γ
    omega
  · have hBase := isImplicationalBase_compressedBase hC hΓ'
    have hTot := hOpt.2 hBase
    rw [totalSize_eq_leftSize_add_rightSize, totalSize_eq_leftSize_add_rightSize,
      leftSize_compressedBase hC] at hTot
    have hLeft := sum_minPrem_le_leftSize hC hOpt.1
    have hRight := rightSize_compressedBase_le hC Γ'
    omega
  · rw [totalSize_eq_leftSize_add_rightSize, totalSize_eq_leftSize_add_rightSize]
    exact Nat.add_le_add (hL.2 hΓ') (hR.2 hΓ')

/-- **Wild's minimal-premise property at pseudo-closed sets**: in any left-optimum base `Γ` of a
finite closure system `C`, every pseudo-closed set `P` is represented by a rule `r ∈ Γ` with
`r.premise ⊆ P`, `convexityHull C r.premise = convexityHull C P`, and minimal premise cardinality
among all subsets of `P` with closure `convexityHull C P`. -/
theorem IsLeftOptimumBase.exists_min_premise_of_isPseudoClosed [Finite α]
    {C : _root_.Set (_root_.Set α)} {Γ : _root_.Set (Implication α)}
    (hΓ : IsLeftOptimumBase C Γ) (hC : PaperLib.Set.IsClosureSystem C)
    {P : _root_.Set α} (hP : PaperLib.Set.IsPseudoClosed C P) :
    ∃ r ∈ Γ, r.premise ⊆ P ∧
      _root_.Set.convexityHull C r.premise = _root_.Set.convexityHull C P ∧
      ∀ ⦃Y : _root_.Set α⦄, Y ⊆ P →
        _root_.Set.convexityHull C Y = _root_.Set.convexityHull C P →
        r.premise.ncard ≤ Y.ncard := by
  classical
  let PC : _root_.Set (_root_.Set α) := {Q | PaperLib.Set.IsPseudoClosed C Q}
  have hEx : ∀ Q : _root_.Set α, PaperLib.Set.IsPseudoClosed C Q →
      ∃ r ∈ Γ, r.premise ⊆ Q ∧
        _root_.Set.convexityHull C r.premise = _root_.Set.convexityHull C Q :=
    fun _ hQ ↦ IsImplicationalBase.exists_premise_subset_of_isPseudoClosed hC hΓ.1 hQ
  let chooseRule : _root_.Set α → Implication α := fun Q ↦
    if hQ : PaperLib.Set.IsPseudoClosed C Q then (hEx Q hQ).choose else ⟨∅, ∅⟩
  have hRuleMem : ∀ Q ∈ PC, chooseRule Q ∈ Γ := by
    intro Q hQ
    change PaperLib.Set.IsPseudoClosed C Q at hQ
    simp only [chooseRule, hQ, ↓reduceDIte]
    exact (hEx Q hQ).choose_spec.1
  have hRuleSub : ∀ Q ∈ PC, (chooseRule Q).premise ⊆ Q := by
    intro Q hQ
    change PaperLib.Set.IsPseudoClosed C Q at hQ
    simp only [chooseRule, hQ, ↓reduceDIte]
    exact (hEx Q hQ).choose_spec.2.1
  have hRuleHull : ∀ Q ∈ PC,
      _root_.Set.convexityHull C (chooseRule Q).premise = _root_.Set.convexityHull C Q := by
    intro Q hQ
    change PaperLib.Set.IsPseudoClosed C Q at hQ
    simp only [chooseRule, hQ, ↓reduceDIte]
    exact (hEx Q hQ).choose_spec.2.2
  have hInj : InjOn chooseRule PC := by
    intro Q₁ hQ₁ Q₂ hQ₂ hEq
    have h1 := hQ₁.saturation_eq_of_subset_of_convexityHull_eq hC (hRuleSub Q₁ hQ₁)
      (hRuleHull Q₁ hQ₁)
    have h2 := hQ₂.saturation_eq_of_subset_of_convexityHull_eq hC (hRuleSub Q₂ hQ₂)
      (hRuleHull Q₂ hQ₂)
    rw [← h1, hEq, h2]
  have hLeComp : leftSize Γ ≤ ∑ᶠ Q ∈ PC, (minPrem C Q).ncard := by
    rw [← leftSize_compressedBase hC Γ]
    exact hΓ.2 (isImplicationalBase_compressedBase hC hΓ.1)
  have hSumLe : (∑ᶠ Q ∈ PC, (chooseRule Q).premise.ncard) ≤ leftSize Γ := by
    have hEqImg : (∑ᶠ Q ∈ PC, (chooseRule Q).premise.ncard) =
        ∑ᶠ r ∈ chooseRule '' PC, r.premise.ncard := by
      rw [finsum_mem_eq_finite_toFinset_sum _ PC.toFinite,
        finsum_mem_eq_finite_toFinset_sum _ (chooseRule '' PC).toFinite]
      exact Finset.sum_bij (fun Q _ ↦ chooseRule Q)
        (fun Q hQ ↦ (chooseRule '' PC).toFinite.mem_toFinset.mpr
          ⟨Q, PC.toFinite.mem_toFinset.mp hQ, rfl⟩)
        (fun Q₁ hQ₁ Q₂ hQ₂ hEq ↦
          hInj (PC.toFinite.mem_toFinset.mp hQ₁) (PC.toFinite.mem_toFinset.mp hQ₂) hEq)
        (fun r hr ↦ by
          obtain ⟨Q, hQ, rfl⟩ := (chooseRule '' PC).toFinite.mem_toFinset.mp hr
          exact ⟨Q, PC.toFinite.mem_toFinset.mpr hQ, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hEqImg]
    exact finsum_mem_nat_mono (image_subset_iff.mpr hRuleMem)
  have hPointLe : ∀ Q ∈ PC, (minPrem C Q).ncard ≤ (chooseRule Q).premise.ncard :=
    fun Q hQ ↦ minPrem_ncard_le (hRuleSub Q hQ) (hRuleHull Q hQ)
  have hSumEq : (∑ᶠ Q ∈ PC, (minPrem C Q).ncard) = ∑ᶠ Q ∈ PC, (chooseRule Q).premise.ncard :=
    le_antisymm (finsum_mem_nat_le_of_le PC.toFinite hPointLe) (hSumLe.trans hLeComp)
  have hCardEq : (minPrem C P).ncard = (chooseRule P).premise.ncard := by
    have hPCeq : PC = insert P (PC \ {P}) := by
      ext Q
      by_cases hQP : Q = P
      · subst hQP; simp [PC, hP]
      · simp [hQP]
    have hNot : P ∉ PC \ {P} := fun h ↦ h.2 rfl
    rw [hPCeq, finsum_mem_insert (fun Q ↦ (minPrem C Q).ncard) hNot (PC \ {P}).toFinite,
      finsum_mem_insert (fun Q ↦ (chooseRule Q).premise.ncard) hNot (PC \ {P}).toFinite] at hSumEq
    have hRest : (∑ᶠ Q ∈ PC \ {P}, (minPrem C Q).ncard) ≤
        ∑ᶠ Q ∈ PC \ {P}, (chooseRule Q).premise.ncard :=
      finsum_mem_nat_le_of_le (PC \ {P}).toFinite fun Q hQ ↦ hPointLe Q hQ.1
    have hPLe : (minPrem C P).ncard ≤ (chooseRule P).premise.ncard := hPointLe P hP
    omega
  refine ⟨chooseRule P, hRuleMem P hP, hRuleSub P hP, hRuleHull P hP, fun Y hYP hYHull ↦ ?_⟩
  rw [← hCardEq]
  exact minPrem_ncard_le hYP hYHull

end Optimality

/-! ### Concrete Witnesses on `Fin 3` -/

section Witnesses

/-- Optimum implicational base `{ {1} → {0}, {2} → {1} }` for `Set.chainConvexityFin3`. -/
@[expose]
def chainOptimumBaseFin3 : _root_.Set (Implication (Fin 3)) :=
  {⟨{1}, {0}⟩, ⟨{2}, {1}⟩}

/-- Definitional equality for `chainOptimumBaseFin3`. -/
theorem chainOptimumBaseFin3_def :
    chainOptimumBaseFin3 = {⟨{1}, {0}⟩, ⟨{2}, {1}⟩} :=
  rfl

/-- Full-closure implicational base `{ {1} → {0, 1}, {2} → univ }` for `Set.chainConvexityFin3`.
-/
@[expose]
def chainFullBaseFin3 : _root_.Set (Implication (Fin 3)) :=
  {⟨{1}, {0, 1}⟩, ⟨{2}, _root_.Set.univ⟩}

private lemma chainConvexityFin3_iff_imp (S : _root_.Set (Fin 3)) :
    S ∈ _root_.Set.chainConvexityFin3 ↔
      ((1 : Fin 3) ∈ S → (0 : Fin 3) ∈ S) ∧ ((2 : Fin 3) ∈ S → (1 : Fin 3) ∈ S) := by
  rw [_root_.Set.mem_chainConvexityFin3_iff]
  refine ⟨?_, fun ⟨h10, h21⟩ ↦ ?_⟩
  · rintro (rfl | rfl | rfl | rfl) <;> simp
  · by_cases h2 : (2 : Fin 3) ∈ S
    · have h1 := h21 h2
      have h0 := h10 h1
      exact Or.inr (Or.inr (Or.inr (ext fun x ↦ by fin_cases x <;> simp [h0, h1, h2])))
    · by_cases h1 : (1 : Fin 3) ∈ S
      · have h0 := h10 h1
        exact Or.inr (Or.inr (Or.inl (ext fun x ↦ by fin_cases x <;> simp [h0, h1, h2])))
      · by_cases h0 : (0 : Fin 3) ∈ S
        · exact Or.inr (Or.inl (ext fun x ↦ by fin_cases x <;> simp [h0, h1, h2]))
        · exact Or.inl (ext fun x ↦ by fin_cases x <;> simp [h0, h1, h2])

private lemma isImplicationalBase_chainOptimumBaseFin3 :
    IsImplicationalBase _root_.Set.chainConvexityFin3 chainOptimumBaseFin3 := by
  rw [isImplicationalBase_iff]
  ext S
  rw [mem_baseClosedSets_iff, chainOptimumBaseFin3_def, satisfiesBase_insert_iff,
    satisfiesBase_singleton_iff, Implication.satisfiedBy_iff, Implication.satisfiedBy_iff,
    chainConvexityFin3_iff_imp]
  simp

/-- `chainFullBaseFin3` is an implicational base for `Set.chainConvexityFin3`. -/
theorem isImplicationalBase_chainFullBaseFin3 :
    IsImplicationalBase _root_.Set.chainConvexityFin3 chainFullBaseFin3 := by
  rw [isImplicationalBase_iff]
  ext S
  rw [mem_baseClosedSets_iff, chainFullBaseFin3, satisfiesBase_insert_iff,
    satisfiesBase_singleton_iff, Implication.satisfiedBy_iff, Implication.satisfiedBy_iff,
    chainConvexityFin3_iff_imp]
  simp only [singleton_subset_iff, pair_subset_iff, univ_subset_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun hm1 ↦ (h1 hm1).1, fun hm2 ↦ ?_⟩, fun ⟨h10, h21⟩ ↦ ⟨fun hm1 ↦
      ⟨h10 hm1, hm1⟩, fun hm2 ↦ ?_⟩⟩
  · rw [h2 hm2]
    exact mem_univ 1
  · exact ext fun x ↦ by fin_cases x <;> simp [h10 (h21 hm2), h21 hm2, hm2]

/-- `chainOptimumBaseFin3` is an optimum implicational base for `Set.chainConvexityFin3`. -/
theorem isOptimumBase_chainOptimumBaseFin3 :
    IsOptimumBase _root_.Set.chainConvexityFin3 chainOptimumBaseFin3 := by
  have hSys : PaperLib.Set.IsClosureSystem _root_.Set.chainConvexityFin3 :=
    PaperLib.Set.IsConvexGeometryFamily.isClosureSystem
      _root_.Set.isConvexGeometryFamily_chainConvexityFin3
  refine ⟨isImplicationalBase_chainOptimumBaseFin3, fun Γ' hΓ' ↦ ?_⟩
  have hNe : (⟨{1}, {0}⟩ : Implication (Fin 3)) ≠ ⟨{2}, {1}⟩ := fun h ↦ by
    have hP : ({1} : _root_.Set (Fin 3)) = {2} := congrArg Implication.premise h
    have h1 : (1 : Fin 3) ∈ ({2} : _root_.Set (Fin 3)) := hP ▸ mem_singleton 1
    simp at h1
  have hTot4 : totalSize chainOptimumBaseFin3 = 4 := by
    rw [chainOptimumBaseFin3_def, totalSize_insert (by simp [hNe]), totalSize_singleton]
    simp only [ncard_singleton]
  rw [hTot4]
  obtain ⟨r₁, hr₁, hPrem₁, hNot₁, hHull₁⟩ := exists_refuting_of_isQuasiClosed hSys hΓ'
    PaperLib.Set.isQuasiClosed_chainConvexityFin3_one
  obtain ⟨r₂, hr₂, hPrem₂, hNot₂, hHull₂⟩ := exists_refuting_of_isQuasiClosed hSys hΓ'
    PaperLib.Set.isPseudoClosed_chainConvexityFin3_two.isQuasiClosed
  rw [_root_.Set.convexityHull_chainConvexityFin3_one] at hHull₁
  rw [_root_.Set.convexityHull_chainConvexityFin3_two] at hHull₂
  have hrNe : r₁ ≠ r₂ := fun hEq ↦ by
    subst hEq
    have hU : ({0, 1} : _root_.Set (Fin 3)) = _root_.Set.univ := hHull₁.symm.trans hHull₂
    have h2 : (2 : Fin 3) ∈ ({0, 1} : _root_.Set (Fin 3)) := hU ▸ mem_univ 2
    simp at h2
  have hPrem₁Pos : 1 ≤ r₁.premise.ncard := by
    have hNeE : r₁.premise.Nonempty := by
      by_contra hE
      rw [not_nonempty_iff_eq_empty] at hE
      rw [hE, _root_.Set.convexityHull_empty
        _root_.Set.isConvexityFamily_chainConvexityFin3.empty_mem] at hHull₁
      have h0 : (0 : Fin 3) ∈ (∅ : _root_.Set (Fin 3)) := hHull₁ ▸ Or.inl rfl
      simp at h0
    exact Nat.succ_le_of_lt hNeE.ncard_pos
  have hPrem₂Pos : 1 ≤ r₂.premise.ncard := by
    have hNeE : r₂.premise.Nonempty := by
      by_contra hE
      rw [not_nonempty_iff_eq_empty] at hE
      rw [hE, _root_.Set.convexityHull_empty
        _root_.Set.isConvexityFamily_chainConvexityFin3.empty_mem] at hHull₂
      have h0 : (0 : Fin 3) ∈ (∅ : _root_.Set (Fin 3)) := hHull₂ ▸ mem_univ 0
      simp at h0
    exact Nat.succ_le_of_lt hNeE.ncard_pos
  have hConc₁Pos : 1 ≤ r₁.conclusion.ncard := by
    obtain ⟨x, hx, _⟩ := not_subset.mp hNot₁
    have hNeC : r₁.conclusion.Nonempty := ⟨x, hx⟩
    exact Nat.succ_le_of_lt hNeC.ncard_pos
  have hConc₂Pos : 1 ≤ r₂.conclusion.ncard := by
    obtain ⟨x, hx, _⟩ := not_subset.mp hNot₂
    have hNeC : r₂.conclusion.Nonempty := ⟨x, hx⟩
    exact Nat.succ_le_of_lt hNeC.ncard_pos
  have hPair : totalSize {r₁, r₂} ≤ totalSize Γ' :=
    totalSize_mono (pair_subset hr₁ hr₂)
  rw [totalSize_insert (by simp [hrNe]), totalSize_singleton] at hPair
  omega

end Witnesses

end Papers.arxiv_2304_06837.ImplicationalBase.Set
