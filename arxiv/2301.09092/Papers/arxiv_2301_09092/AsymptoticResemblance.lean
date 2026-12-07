module
/- Copyright (c) 2026 Google DeepMind.
   Released under Apache 2.0 license (see LICENSE).
   Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahab Kalantari, "A concept for
   resemblance in large scale geometry", arXiv:2301.09092v1, https://arxiv.org/abs/2301.09092.
   Source paper dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.Coarse.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Asymptotic Resemblance Relations, Asymptotic Normality, Morphisms, and Asymptotic Dimension

This module formalizes §2.2 of Shahab Kalantari, *A concept for resemblance in large scale
geometry* (`arXiv:2301.09092v1`), under standard Lean axioms, together with the cited asymptotic
resemblance (AS.R) results of Kalantari–Honari (*Asymptotic resemblance*, Rocky Mountain J. Math.
46 (2016), 1231–1262) and Kalantari (*A new inductive approach for counting dimension in large
scale*, Arch. Math. 110 (2018), 403–412) used in §§3–6.

## Main declarations

- `Papers.arxiv_2301_09092.AsymptoticResemblance`, `asrOfCoarse`, `asrOfMetric`,
  `asrOfMetric_rel_iff_hausdorffEDist_lt_top`, `asrOfMetric_rel_iff_exists_hausdorffEDist_le`,
  `literal_union_iff_universal_of_refl`, `not_literal_union_asrOfMetric_real`.
- `Papers.arxiv_2301_09092.IsASRBounded`, `IsASRConnected`, `isASRBounded_asrOfCoarse_iff`,
  `isASRBounded_asrOfMetric_iff`, `AreAsymptoticallyDisjoint`, `IsAsymptoticallyNormal`,
  `exists_unbounded_asymptoticallyDisjoint_subsets`, `isAsymptoticallyNormal_asrOfMetric`.
- `Papers.arxiv_2301_09092.tensorRel`, `IsASRUniformlyBounded`,
  `exists_dist_le_of_forall_hausdorffEDist_lt_top`, `isASRUniformlyBounded_asrOfMetric_iff`,
  `isASRUniformlyBounded_asrOfMetric_iff_isControlled_tensorRel`.
- `Papers.arxiv_2301_09092.IsASRMap`, `IsASRInverse`, `IsAsymptoticEquiv`,
  `AreAsymptoticallyEquivalent`, `isASRMap_asrOfMetric_iff_isCoarseMap`,
  `isAsymptoticEquiv_asrOfMetric_iff_isCoarseEquiv`.
- `Papers.arxiv_2301_09092.IsCover`, `Refines`, `HasMultiplicityLE`, `HasASRAsymptoticDimLE`,
  `asrAsymptoticDim`, `HasMetricCoverAsymptoticDimLE`, `hasASRAsymptoticDimLE_asrOfMetric_iff`.

## Source correspondence

- §2.2 (lines 118–126) & §6 (line 430): `AsymptoticResemblance`, `instPartialOrder`, `asrOfCoarse`,
  `asrOfMetric`, `asrOfMetric_rel_iff_hausdorffEDist_lt_top`,
  `asrOfMetric_rel_iff_exists_hausdorffEDist_le`.
- §2.2 (lines 127–128), `[me3]` Lemma 4.2, & `[me]` Proposition 4.5: `IsASRBounded`,
  `IsASRConnected`, `AreAsymptoticallyDisjoint`, `IsAsymptoticallyNormal`,
  `exists_unbounded_asymptoticallyDisjoint_subsets`, `isAsymptoticallyNormal_asrOfMetric`.
- §2.2 (lines 134–139), Lemma 5.3 (`[me]` Lemma 2.2), & `[me]` Proposition 6.2:
  `tensorRel`, `IsASRUniformlyBounded`, `exists_dist_le_of_forall_hausdorffEDist_lt_top`,
  `isASRUniformlyBounded_asrOfMetric_iff`.
- `[me]` §2 (Theorem 2.3, Proposition 2.16) & §2.2 (lines 139–143): `IsASRMap`, `IsASRInverse`,
  `IsAsymptoticEquiv`, `AreAsymptoticallyEquivalent`, `isASRMap_asrOfMetric_iff_isCoarseMap`,
  `isAsymptoticEquiv_asrOfMetric_iff_isCoarseEquiv`, `IsCover`, `Refines`, `HasMultiplicityLE`,
  `HasASRAsymptoticDimLE`, `asrAsymptoticDim`, `HasMetricCoverAsymptoticDimLE`.
-/

public section

open Set
open scoped SetRel ENNReal

universe u

namespace Papers.arxiv_2301_09092

section StructureAndOrder

/-- An **asymptotic resemblance** (AS.R) on `X` is an equivalence relation `Rel` on `Set X`
compatible with binary unions (`union_rel`) and nonempty union splitting (`exists_union_split`). -/
structure AsymptoticResemblance (X : Type u) where
  /-- Underlying binary asymptotic resemblance relation on subsets of `X`. -/
  carrier : SetRel (Set X) (Set X)
  /-- `carrier` is an equivalence relation on `Set X`. -/
  iseqv' : Equivalence fun A B : Set X ↦ (A, B) ∈ carrier
  /-- Union compatibility: pairwise asymptotically alike sets have asymptotically alike unions. -/
  union_rel' : ∀ ⦃A₁ A₂ B₁ B₂ : Set X⦄,
    (A₁, B₁) ∈ carrier → (A₂, B₂) ∈ carrier → (A₁ ∪ A₂, B₁ ∪ B₂) ∈ carrier
  /-- Nonempty union splitting: if `(A₁ ∪ A₂, B) ∈ carrier` for nonempty `A₁, A₂, B`, then
  `B = B₁ ∪ B₂` for nonempty `B₁, B₂` with `(A₁, B₁) ∈ carrier` and `(A₂, B₂) ∈ carrier`. -/
  exists_union_split' :
    ∀ ⦃A₁ A₂ B : Set X⦄, A₁.Nonempty → A₂.Nonempty → B.Nonempty → (A₁ ∪ A₂, B) ∈ carrier →
      ∃ B₁ B₂ : Set X, B₁.Nonempty ∧ B₂.Nonempty ∧ B = B₁ ∪ B₂ ∧
        (A₁, B₁) ∈ carrier ∧ (A₂, B₂) ∈ carrier

namespace AsymptoticResemblance

variable {X : Type*}

/-- Binary asymptotic resemblance relation on subsets of `X`. -/
@[expose] def Rel (Λ : AsymptoticResemblance X) (A B : Set X) : Prop := (A, B) ∈ Λ.carrier

/-- Extensionality for `AsymptoticResemblance` via pointwise equality of `Rel`. -/
@[ext] theorem ext {Λ₁ Λ₂ : AsymptoticResemblance X} (h : Λ₁.Rel = Λ₂.Rel) : Λ₁ = Λ₂ := by
  cases Λ₁; cases Λ₂; congr; ext ⟨A, B⟩; exact iff_of_eq (congrFun (congrFun h A) B)

/-- Equivalence relation witness on `Λ.Rel`. -/
theorem iseqv (Λ : AsymptoticResemblance X) : Equivalence Λ.Rel := Λ.iseqv'
/-- Union compatibility: pairwise asymptotically alike sets have asymptotically alike unions. -/
theorem union_rel (Λ : AsymptoticResemblance X) {A₁ A₂ B₁ B₂ : Set X}
    (h₁ : Λ.Rel A₁ B₁) (h₂ : Λ.Rel A₂ B₂) : Λ.Rel (A₁ ∪ A₂) (B₁ ∪ B₂) := Λ.union_rel' h₁ h₂
/-- Nonempty union splitting: if `Λ.Rel (A₁ ∪ A₂) B` for nonempty `A₁, A₂, B`, then `B = B₁ ∪ B₂`
for nonempty `B₁, B₂` with `Λ.Rel A₁ B₁` and `Λ.Rel A₂ B₂`. -/
theorem exists_union_split (Λ : AsymptoticResemblance X) {A₁ A₂ B : Set X}
    (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) (hB : B.Nonempty) (hrel : Λ.Rel (A₁ ∪ A₂) B) :
    ∃ B₁ B₂ : Set X, B₁.Nonempty ∧ B₂.Nonempty ∧ B = B₁ ∪ B₂ ∧ Λ.Rel A₁ B₁ ∧ Λ.Rel A₂ B₂ :=
  Λ.exists_union_split' hA₁ hA₂ hB hrel

/-- Reflexivity of an asymptotic resemblance relation. -/
@[refl] theorem refl (Λ : AsymptoticResemblance X) (A : Set X) : Λ.Rel A A := Λ.iseqv.refl A
/-- Symmetry of an asymptotic resemblance relation. -/
@[symm] theorem symm {Λ : AsymptoticResemblance X} {A B : Set X} (h : Λ.Rel A B) : Λ.Rel B A :=
  Λ.iseqv.symm h
/-- Transitivity of an asymptotic resemblance relation. -/
@[trans] theorem trans {Λ : AsymptoticResemblance X} {A B C : Set X}
    (h₁ : Λ.Rel A B) (h₂ : Λ.Rel B C) : Λ.Rel A C := Λ.iseqv.trans h₁ h₂
/-- Symmetry equivalence for an asymptotic resemblance relation. -/
theorem symm_iff (Λ : AsymptoticResemblance X) {A B : Set X} : Λ.Rel A B ↔ Λ.Rel B A :=
  ⟨Λ.symm, Λ.symm⟩

/-- Partial order on `AsymptoticResemblance X` by inclusion of resemblance relations. -/
instance instPartialOrder : PartialOrder (AsymptoticResemblance X) where
  le Λ₁ Λ₂ := ∀ A B : Set X, Λ₁.Rel A B → Λ₂.Rel A B
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ A B h := h₂₃ A B (h₁₂ A B h)
  le_antisymm _ _ h₁₂ h₂₁ := AsymptoticResemblance.ext <| funext₂ fun A B ↦
    propext ⟨h₁₂ A B, h₂₁ A B⟩

theorem le_def {Λ₁ Λ₂ : AsymptoticResemblance X} :
    Λ₁ ≤ Λ₂ ↔ ∀ A B : Set X, Λ₁.Rel A B → Λ₂.Rel A B := Iff.rfl
theorem le_iff {Λ₁ Λ₂ : AsymptoticResemblance X} :
    Λ₁ ≤ Λ₂ ↔ ∀ A B : Set X, Λ₁.Rel A B → Λ₂.Rel A B := Iff.rfl

/-- Finite `Finset`-indexed unions preserve asymptotic resemblance termwise. -/
theorem biUnion_rel_finset (Λ : AsymptoticResemblance X) {ι : Type*} (s : Finset ι)
    {f g : ι → Set X} (h : ∀ i ∈ s, Λ.Rel (f i) (g i)) :
    Λ.Rel (⋃ i ∈ s, f i) (⋃ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]; exact Λ.refl ∅
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert]
    exact Λ.union_rel (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Bounded unions over a finite index set preserve asymptotic resemblance termwise. -/
theorem biUnion_rel (Λ : AsymptoticResemblance X) {ι : Type*} {s : Set ι} (hs : s.Finite)
    {f g : ι → Set X} (h : ∀ i ∈ s, Λ.Rel (f i) (g i)) :
    Λ.Rel (⋃ i ∈ s, f i) (⋃ i ∈ s, g i) := by
  simpa only [Finite.mem_toFinset] using
    Λ.biUnion_rel_finset hs.toFinset (by simpa only [Finite.mem_toFinset] using h)

/-- Subset transfer along `Λ.Rel`: if `A ⊆ D` and `Λ.Rel D E`, then `Λ.Rel A E'` for some
`E' ⊆ E` (unconditionally, including empty sets). -/
theorem exists_subset_rel_of_subset_rel (Λ : AsymptoticResemblance X) {A D E : Set X}
    (hAD : A ⊆ D) (hDE : Λ.Rel D E) : ∃ E' ⊆ E, Λ.Rel A E' := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨∅, empty_subset E, Λ.refl ∅⟩
  · rcases E.eq_empty_or_nonempty with rfl | hE
    · have hrel_union : Λ.Rel (∅ ∪ A) (D ∪ A) := Λ.union_rel (Λ.symm hDE) (Λ.refl A)
      rw [empty_union, union_eq_self_of_subset_right hAD] at hrel_union
      exact ⟨∅, Subset.rfl, Λ.trans hrel_union hDE⟩
    · have hrel_union : Λ.Rel (A ∪ D) E := by rwa [union_eq_self_of_subset_left hAD]
      rcases Λ.exists_union_split hA (hA.mono hAD) hE hrel_union with ⟨E₁, _, _, _, rfl, hAE₁, _⟩
      exact ⟨E₁, subset_union_left, hAE₁⟩

/-- Mutual subset-resemblance criterion: if `Λ.Rel A B'` (`B' ⊆ B`) and `Λ.Rel B A'` (`A' ⊆ A`),
then `Λ.Rel A B`. -/
theorem rel_of_rel_subset_of_rel_subset (Λ : AsymptoticResemblance X) {A B A' B' : Set X}
    (hB' : B' ⊆ B) (hA' : A' ⊆ A) (hAB' : Λ.Rel A B') (hBA' : Λ.Rel B A') : Λ.Rel A B := by
  have h₁ : Λ.Rel (A ∪ B) B := by
    simpa only [union_eq_self_of_subset_left hB'] using Λ.union_rel hAB' (Λ.refl B)
  have h₂ : Λ.Rel (B ∪ A) A := by
    simpa only [union_eq_self_of_subset_left hA'] using Λ.union_rel hBA' (Λ.refl A)
  rw [union_comm] at h₂
  exact Λ.trans (Λ.symm h₂) h₁

end AsymptoticResemblance

/-- For any reflexive binary relation `R` on `Set X`, the literal formula
`R A₁ B₁ → R A₂ B₂ → R (A₁ ∪ B₁) (A₂ ∪ B₂)` holds iff `R` relates every pair of subsets of `X`. -/
theorem literal_union_iff_universal_of_refl {X : Type*} {R : Set X → Set X → Prop}
    (hrefl : ∀ A : Set X, R A A) :
    (∀ A₁ B₁ A₂ B₂ : Set X, R A₁ B₁ → R A₂ B₂ → R (A₁ ∪ B₁) (A₂ ∪ B₂)) ↔
      ∀ S T : Set X, R S T :=
  ⟨fun h S T ↦ by simpa only [union_self] using h S S T T (hrefl S) (hrefl T),
    fun h A₁ B₁ A₂ B₂ _ _ ↦ h (A₁ ∪ B₁) (A₂ ∪ B₂)⟩

end StructureAndOrder

section CoarseAndMetricExamples

/-- The canonical asymptotic resemblance `λ_ℰ` induced by a coarse structure on `X`, relating `A`
and `B` when `A ⊆ E.image B` and `B ⊆ E.image A` for some controlled entourage `E`. -/
@[expose] def asrOfCoarse (X : Type u) [CoarseSpace X] : AsymptoticResemblance X where
  carrier := {p : Set X × Set X |
    ∃ E : SetRel X X, CoarseSpace.IsControlled E ∧ p.1 ⊆ E.image p.2 ∧ p.2 ⊆ E.image p.1}
  iseqv' :=
    { refl A := ⟨SetRel.id, CoarseSpace.isControlled_id,
        by simp only [SetRel.image_id, Subset.rfl], by simp only [SetRel.image_id, Subset.rfl]⟩
      symm := fun ⟨E, hE, hAB, hBA⟩ ↦ ⟨E, hE, hBA, hAB⟩
      trans := fun ⟨E₁, hE₁, hAB, hBA⟩ ⟨E₂, hE₂, hBC, hCB⟩ ↦
        ⟨(E₂ ○ E₁) ∪ (E₁ ○ E₂), (hE₂.comp hE₁).union (hE₁.comp hE₂),
          fun a ha ↦ let ⟨b, hb, hba⟩ := hAB ha; let ⟨c, hc, hcb⟩ := hBC hb
            ⟨c, hc, Or.inl ⟨b, hcb, hba⟩⟩,
          fun c hc ↦ let ⟨b, hb, hbc⟩ := hCB hc; let ⟨a, ha, hab⟩ := hBA hb
            ⟨a, ha, Or.inr ⟨b, hab, hbc⟩⟩⟩ }
  union_rel' := fun _ _ _ _ ⟨E₁, hE₁, hA₁B₁, hB₁A₁⟩ ⟨E₂, hE₂, hA₂B₂, hB₂A₂⟩ ↦
    ⟨E₁ ∪ E₂, hE₁.union hE₂,
      union_subset
        (hA₁B₁.trans ((SetRel.image_subset_image subset_union_left).trans
          (SetRel.image_subset_image_left subset_union_left)))
        (hA₂B₂.trans ((SetRel.image_subset_image subset_union_right).trans
          (SetRel.image_subset_image_left subset_union_right))),
      union_subset
        (hB₁A₁.trans ((SetRel.image_subset_image subset_union_left).trans
          (SetRel.image_subset_image_left subset_union_left)))
        (hB₂A₂.trans ((SetRel.image_subset_image subset_union_right).trans
          (SetRel.image_subset_image_left subset_union_right)))⟩
  exists_union_split' := fun A₁ A₂ B hA₁ hA₂ _ ⟨E₀, hE₀, hAB, hBA⟩ ↦ by
    let E : SetRel X X := SetRel.id ∪ E₀ ∪ E₀.inv
    have hE : CoarseSpace.IsControlled E := hE₀.symm_refl_superset
    have hsymm : E.IsSymm := CoarseSpace.isSymm_id_union_inv E₀
    have hsubE : E₀ ⊆ E := subset_union_right.trans subset_union_left
    have hAB' : A₁ ∪ A₂ ⊆ E.image B := hAB.trans (SetRel.image_subset_image_left hsubE)
    have hBA' : B ⊆ E.image (A₁ ∪ A₂) := hBA.trans (SetRel.image_subset_image_left hsubE)
    have side : ∀ {S : Set X}, S.Nonempty → S ⊆ E.image B →
        (B ∩ E.image S).Nonempty ∧ S ⊆ E.image (B ∩ E.image S) := fun ⟨s₀, hs₀⟩ hS ↦
      let ⟨b₀, hb₀, hbs₀⟩ := hS hs₀
      ⟨⟨b₀, hb₀, s₀, hs₀, hsymm.symm b₀ s₀ hbs₀⟩, fun s hs ↦
        let ⟨b, hb, hbs⟩ := hS hs; ⟨b, ⟨hb, s, hs, hsymm.symm b s hbs⟩, hbs⟩⟩
    obtain ⟨hB₁_ne, hA₁_sub⟩ := side hA₁ (subset_union_left.trans hAB')
    obtain ⟨hB₂_ne, hA₂_sub⟩ := side hA₂ (subset_union_right.trans hAB')
    refine ⟨B ∩ E.image A₁, B ∩ E.image A₂, hB₁_ne, hB₂_ne, ?_,
      ⟨E, hE, hA₁_sub, inter_subset_right⟩, ⟨E, hE, hA₂_sub, inter_subset_right⟩⟩
    refine Subset.antisymm (fun b hb ↦ ?_) (union_subset inter_subset_left inter_subset_left)
    rcases hBA' hb with ⟨a, ha₁ | ha₂, hab⟩
    · exact Or.inl ⟨hb, a, ha₁, hab⟩
    · exact Or.inr ⟨hb, a, ha₂, hab⟩

theorem asrOfCoarse_rel_def {X : Type*} [CoarseSpace X] (A B : Set X) :
    (asrOfCoarse X).Rel A B ↔
      ∃ E : SetRel X X, CoarseSpace.IsControlled E ∧ A ⊆ E.image B ∧ B ⊆ E.image A := Iff.rfl
@[simp, grind =] theorem asrOfCoarse_rel_iff {X : Type*} [CoarseSpace X] {A B : Set X} :
    (asrOfCoarse X).Rel A B ↔
      ∃ E : SetRel X X, CoarseSpace.IsControlled E ∧ A ⊆ E.image B ∧ B ⊆ E.image A := Iff.rfl

/-- The canonical asymptotic resemblance `λ_d` on a pseudometric space `X`. -/
@[expose] def asrOfMetric (X : Type u) [PseudoMetricSpace X] : AsymptoticResemblance X :=
  @asrOfCoarse X (CoarseSpace.ofPseudoMetricSpace X)
theorem asrOfMetric_def (X : Type u) [PseudoMetricSpace X] :
    asrOfMetric X = @asrOfCoarse X (CoarseSpace.ofPseudoMetricSpace X) := rfl

/-- Two subsets of a pseudometric space are alike in `asrOfMetric X` iff their extended Hausdorff
distance is finite. -/
theorem asrOfMetric_rel_iff_hausdorffEDist_lt_top {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} : (asrOfMetric X).Rel A B ↔ Metric.hausdorffEDist A B < ⊤ := by
  rw [asrOfMetric_def, @asrOfCoarse_rel_iff X (CoarseSpace.ofPseudoMetricSpace X)]
  refine ⟨fun ⟨E, hE, hAB, hBA⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · rcases CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, _, hR⟩
    refine (Metric.hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal R) ?_ ?_).trans_lt
      ENNReal.ofReal_lt_top
    · intro a ha; rcases hAB ha with ⟨b, hb, hba⟩
      exact ⟨b, hb, edist_dist a b ▸ ENNReal.ofReal_le_ofReal (dist_comm a b ▸ hR (b, a) hba)⟩
    · intro b hb; rcases hBA hb with ⟨a, ha, hab⟩
      exact ⟨a, ha, edist_dist b a ▸ ENNReal.ofReal_le_ofReal (dist_comm b a ▸ hR (a, b) hab)⟩
  · let r : ℝ≥0∞ := Metric.hausdorffEDist A B + 1
    have hr_top : r ≠ ⊤ := (ENNReal.add_lt_top.mpr ⟨hlt, ENNReal.one_lt_top⟩).ne
    have hlt_r : Metric.hausdorffEDist A B < r := ENNReal.lt_add_right hlt.ne one_ne_zero
    let R : ℝ := r.toReal
    let E : SetRel X X := {p : X × X | dist p.1 p.2 ≤ R}
    have half : ∀ {S T : Set X}, Metric.hausdorffEDist S T < r → S ⊆ E.image T := fun hST s hs ↦ by
      rcases Metric.exists_edist_lt_of_hausdorffEDist_lt hs hST with ⟨t, ht, hst⟩
      refine ⟨t, ht, ?_⟩; change dist t s ≤ R
      rw [dist_comm, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ← edist_dist,
        ENNReal.ofReal_toReal hr_top]
      exact hst.le
    exact ⟨E, CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr
        ⟨R, ENNReal.toReal_nonneg, fun _ h ↦ h⟩,
      half hlt_r, half (by rwa [Metric.hausdorffEDist_comm])⟩

/-- Quantitative Hausdorff characterization: `(asrOfMetric X).Rel A B` iff
`Metric.hausdorffEDist A B ≤ ENNReal.ofReal k` for some `k > 0`. -/
theorem asrOfMetric_rel_iff_exists_hausdorffEDist_le {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} :
    (asrOfMetric X).Rel A B ↔ ∃ k > (0 : ℝ), Metric.hausdorffEDist A B ≤ ENNReal.ofReal k := by
  rw [asrOfMetric_rel_iff_hausdorffEDist_lt_top]
  exact ⟨fun h ↦ ⟨(Metric.hausdorffEDist A B).toReal + 1, by positivity,
      (ENNReal.ofReal_toReal h.ne).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩,
    fun ⟨_, _, hk⟩ ↦ hk.trans_lt ENNReal.ofReal_lt_top⟩

/-- Counterexample to the literal printed union formula on `(ℝ, d)`. -/
theorem not_literal_union_asrOfMetric_real :
    ¬ ∀ A₁ B₁ A₂ B₂ : Set ℝ,
      (asrOfMetric ℝ).Rel A₁ B₁ → (asrOfMetric ℝ).Rel A₂ B₂ →
        (asrOfMetric ℝ).Rel (A₁ ∪ B₁) (A₂ ∪ B₂) := by
  rw [literal_union_iff_universal_of_refl (asrOfMetric ℝ).iseqv.refl]
  intro h
  have hrel : (asrOfMetric ℝ).Rel {(0 : ℝ)} ∅ := h {(0 : ℝ)} ∅
  rw [asrOfMetric_rel_iff_hausdorffEDist_lt_top,
    Metric.hausdorffEDist_empty (singleton_nonempty (0 : ℝ))] at hrel
  exact lt_irrefl ⊤ hrel

end CoarseAndMetricExamples

section BoundednessAndNormality

variable {X : Type*}

/-- A subset `D ⊆ X` is **bounded** in `(X, Λ)` if `D = ∅` or `Λ.Rel D {x}` for some `x : X`. -/
@[expose] def IsASRBounded (Λ : AsymptoticResemblance X) (D : Set X) : Prop :=
  D = ∅ ∨ ∃ x : X, Λ.Rel D {x}
theorem isASRBounded_def (Λ : AsymptoticResemblance X) (D : Set X) :
    IsASRBounded Λ D ↔ D = ∅ ∨ ∃ x : X, Λ.Rel D {x} := Iff.rfl
@[simp, grind =] theorem isASRBounded_iff {Λ : AsymptoticResemblance X} {D : Set X} :
    IsASRBounded Λ D ↔ D = ∅ ∨ ∃ x : X, Λ.Rel D {x} := Iff.rfl
/-- The empty set is bounded in every AS.R space. -/
theorem isASRBounded_empty (Λ : AsymptoticResemblance X) : IsASRBounded Λ ∅ := Or.inl rfl
/-- Every singleton `{x}` is bounded in every AS.R space. -/
theorem isASRBounded_singleton (Λ : AsymptoticResemblance X) (x : X) : IsASRBounded Λ {x} :=
  Or.inr ⟨x, Λ.refl {x}⟩
/-- Every subset of an AS.R-bounded set is AS.R-bounded. -/
theorem IsASRBounded.mono {Λ : AsymptoticResemblance X} {A D : Set X}
    (hD : IsASRBounded Λ D) (hAD : A ⊆ D) : IsASRBounded Λ A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact isASRBounded_empty Λ
  · rcases hD with rfl | ⟨x, hx⟩
    · exact (not_nonempty_empty (hA.mono hAD)).elim
    · have hunion : Λ.Rel (A ∪ D) {x} := by rwa [union_eq_self_of_subset_left hAD]
      rcases Λ.exists_union_split hA (hA.mono hAD) (singleton_nonempty x) hunion with
        ⟨B₁, _, hB₁, _, hx_eq, hAB₁, _⟩
      exact Or.inr ⟨x, hB₁.subset_singleton_iff.mp (hx_eq ▸ subset_union_left) ▸ hAB₁⟩
/-- Boundedness is invariant along `Λ.Rel`. -/
theorem IsASRBounded.of_rel {Λ : AsymptoticResemblance X} {A B : Set X}
    (hA : IsASRBounded Λ A) (hrel : Λ.Rel A B) : IsASRBounded Λ B := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · exact isASRBounded_empty Λ
  · rcases hA with rfl | ⟨x, hx⟩
    · have hunion : Λ.Rel (∅ ∪ {b}) (B ∪ {b}) := Λ.union_rel hrel (Λ.refl {b})
      rw [empty_union, union_eq_self_of_subset_right (singleton_subset_iff.mpr hb)] at hunion
      exact Or.inr ⟨b, Λ.symm hunion⟩
    · exact Or.inr ⟨x, Λ.trans (Λ.symm hrel) hx⟩

/-- An AS.R space `(X, Λ)` is **connected** if all singletons `{x}` and `{y}` are alike. -/
@[expose] def IsASRConnected (Λ : AsymptoticResemblance X) : Prop := ∀ x y : X, Λ.Rel {x} {y}
theorem isASRConnected_def (Λ : AsymptoticResemblance X) :
    IsASRConnected Λ ↔ ∀ x y : X, Λ.Rel {x} {y} := Iff.rfl
@[simp, grind =] theorem isASRConnected_iff {Λ : AsymptoticResemblance X} :
    IsASRConnected Λ ↔ ∀ x y : X, Λ.Rel {x} {y} := Iff.rfl
/-- In a connected AS.R space, the union of two bounded subsets is bounded. -/
theorem IsASRBounded.union {Λ : AsymptoticResemblance X} (hconn : IsASRConnected Λ)
    {D₁ D₂ : Set X} (h₁ : IsASRBounded Λ D₁) (h₂ : IsASRBounded Λ D₂) :
    IsASRBounded Λ (D₁ ∪ D₂) := by
  rcases h₁ with rfl | ⟨x, hx⟩
  · rwa [empty_union]
  · rcases h₂ with rfl | ⟨y, hy⟩
    · rw [union_empty]; exact Or.inr ⟨x, hx⟩
    · exact Or.inr ⟨y, by simpa only [union_self] using Λ.union_rel (Λ.trans hx (hconn x y)) hy⟩
/-- Every coarsely connected coarse space induces a connected asymptotic resemblance. -/
theorem isASRConnected_asrOfCoarse [CoarseSpace X] [CoarseSpace.IsConnected X] :
    IsASRConnected (asrOfCoarse X) := fun x y ↦
  ⟨{(x, y)} ∪ {(y, x)},
    (CoarseSpace.isControlled_singleton (x, y)).union (CoarseSpace.isControlled_singleton (y, x)),
    singleton_subset_iff.mpr ⟨y, mem_singleton y, Or.inr (mem_singleton _)⟩,
    singleton_subset_iff.mpr ⟨x, mem_singleton x, Or.inl (mem_singleton _)⟩⟩
/-- Every pseudometric space induces a connected asymptotic resemblance `asrOfMetric X`. -/
theorem isASRConnected_asrOfMetric (X : Type*) [PseudoMetricSpace X] :
    IsASRConnected (asrOfMetric X) :=
  @isASRConnected_asrOfCoarse X (CoarseSpace.ofPseudoMetricSpace X)
    (CoarseSpace.isConnected_ofPseudoMetricSpace X)
/-- In a connected coarse space, `IsASRBounded (asrOfCoarse X)` coincides with
`CoarseSpace.IsBounded`. -/
theorem isASRBounded_asrOfCoarse_iff [CoarseSpace X] [CoarseSpace.IsConnected X] {D : Set X} :
    IsASRBounded (asrOfCoarse X) D ↔ CoarseSpace.IsBounded D := by
  refine ⟨?_, fun hD ↦ ?_⟩
  · rintro (rfl | ⟨x, E, hE, hDx, _⟩)
    · exact CoarseSpace.isBounded_empty
    · exact (CoarseSpace.isBounded_def D).mpr ⟨{x}, finite_singleton x, E, hE, hDx⟩
  · rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact isASRBounded_empty _
    · have hsmall : CoarseSpace.IsControlled (D ×ˢ D) :=
        (CoarseSpace.isSmall_def D).mp (CoarseSpace.isBounded_iff_isSmall.mp hD)
      exact Or.inr ⟨x₀, D ×ˢ D, hsmall, fun _ hd ↦ ⟨x₀, mem_singleton x₀, hx₀, hd⟩,
        singleton_subset_iff.mpr ⟨x₀, hx₀, hx₀, hx₀⟩⟩
/-- On a pseudometric space, `IsASRBounded (asrOfMetric X)` coincides with
`Bornology.IsBounded`. -/
theorem isASRBounded_asrOfMetric_iff [PseudoMetricSpace X] {D : Set X} :
    IsASRBounded (asrOfMetric X) D ↔ Bornology.IsBounded D :=
  (@isASRBounded_asrOfCoarse_iff X (CoarseSpace.ofPseudoMetricSpace X)
    (CoarseSpace.isConnected_ofPseudoMetricSpace X) D).trans
    CoarseSpace.isBounded_ofPseudoMetricSpace_iff

/-- Two subsets `A, B ⊆ X` are **asymptotically disjoint** in `(X, Λ)` if no two unbounded subsets
`L₁ ⊆ A` and `L₂ ⊆ B` are asymptotically alike. -/
@[expose] def AreAsymptoticallyDisjoint (Λ : AsymptoticResemblance X) (A B : Set X) : Prop :=
  ∀ ⦃L₁ L₂ : Set X⦄, L₁ ⊆ A → L₂ ⊆ B → ¬ IsASRBounded Λ L₁ → ¬ IsASRBounded Λ L₂ → ¬ Λ.Rel L₁ L₂
theorem areAsymptoticallyDisjoint_def (Λ : AsymptoticResemblance X) (A B : Set X) :
    AreAsymptoticallyDisjoint Λ A B ↔ ∀ ⦃L₁ L₂ : Set X⦄,
      L₁ ⊆ A → L₂ ⊆ B → ¬ IsASRBounded Λ L₁ → ¬ IsASRBounded Λ L₂ → ¬ Λ.Rel L₁ L₂ := Iff.rfl
@[simp, grind =] theorem areAsymptoticallyDisjoint_iff {Λ : AsymptoticResemblance X} {A B : Set X} :
    AreAsymptoticallyDisjoint Λ A B ↔ ∀ ⦃L₁ L₂ : Set X⦄,
      L₁ ⊆ A → L₂ ⊆ B → ¬ IsASRBounded Λ L₁ → ¬ IsASRBounded Λ L₂ → ¬ Λ.Rel L₁ L₂ := Iff.rfl
/-- Symmetry of asymptotic disjointness. -/
@[symm] theorem AreAsymptoticallyDisjoint.symm {Λ : AsymptoticResemblance X} {A B : Set X}
    (h : AreAsymptoticallyDisjoint Λ A B) : AreAsymptoticallyDisjoint Λ B A :=
  fun _ _ hL₁ hL₂ hub₁ hub₂ hrel ↦ h hL₂ hL₁ hub₂ hub₁ (Λ.symm hrel)
/-- Monotonicity of asymptotic disjointness under subset inclusion. -/
theorem AreAsymptoticallyDisjoint.mono {Λ : AsymptoticResemblance X} {A A' B B' : Set X}
    (h : AreAsymptoticallyDisjoint Λ A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    AreAsymptoticallyDisjoint Λ A' B' := fun _ _ hL₁ hL₂ ↦ h (hL₁.trans hA) (hL₂.trans hB)
/-- Every bounded subset is asymptotically disjoint on the left from every subset. -/
theorem AreAsymptoticallyDisjoint.of_isASRBounded_left {Λ : AsymptoticResemblance X}
    {A : Set X} (hA : IsASRBounded Λ A) (B : Set X) : AreAsymptoticallyDisjoint Λ A B :=
  fun _ _ hL₁ _ hub₁ _ _ ↦ hub₁ (hA.mono hL₁)
/-- Every bounded subset is asymptotically disjoint on the right from every subset. -/
theorem AreAsymptoticallyDisjoint.of_isASRBounded_right {Λ : AsymptoticResemblance X}
    (A : Set X) {B : Set X} (hB : IsASRBounded Λ B) : AreAsymptoticallyDisjoint Λ A B :=
  (AreAsymptoticallyDisjoint.of_isASRBounded_left hB A).symm
/-- In a connected AS.R space, asymptotic disjointness is closed under binary unions on the
right. -/
theorem AreAsymptoticallyDisjoint.union_right {Λ : AsymptoticResemblance X}
    (hconn : IsASRConnected Λ) {A B₁ B₂ : Set X}
    (h₁ : AreAsymptoticallyDisjoint Λ A B₁) (h₂ : AreAsymptoticallyDisjoint Λ A B₂) :
    AreAsymptoticallyDisjoint Λ A (B₁ ∪ B₂) := by
  intro L₁ L₂ hL₁ hL₂ hub₁ hub₂ hrel
  have hL₁_ne : L₁.Nonempty := L₁.eq_empty_or_nonempty.resolve_left fun h ↦
    hub₁ (h ▸ isASRBounded_empty Λ)
  let M₁ : Set X := L₂ ∩ B₁; let M₂ : Set X := L₂ ∩ B₂
  have hM_union : M₁ ∪ M₂ = L₂ := by rw [← inter_union_distrib_left, inter_eq_left.mpr hL₂]
  rcases M₁.eq_empty_or_nonempty with hM₁_emp | hM₁_ne
  · exact h₂ hL₁ (by rw [← hM_union, hM₁_emp, empty_union]; exact inter_subset_right)
      hub₁ hub₂ hrel
  · rcases M₂.eq_empty_or_nonempty with hM₂_emp | hM₂_ne
    · exact h₁ hL₁ (by rw [← hM_union, hM₂_emp, union_empty]; exact inter_subset_right)
        hub₁ hub₂ hrel
    · rcases Λ.exists_union_split hM₁_ne hM₂_ne hL₁_ne (hM_union ▸ Λ.symm hrel) with
        ⟨K₁, K₂, _, _, hK_eq, hMK₁, hMK₂⟩
      by_cases hbK₁ : IsASRBounded Λ K₁
      · have hubK₂ : ¬ IsASRBounded Λ K₂ := fun hbK₂ ↦ hub₁ (hK_eq ▸ hbK₁.union hconn hbK₂)
        exact h₂ ((subset_union_right.trans hK_eq.symm.subset).trans hL₁) inter_subset_right
          hubK₂ (fun hbM₂ ↦ hubK₂ (hbM₂.of_rel hMK₂)) (Λ.symm hMK₂)
      · exact h₁ ((subset_union_left.trans hK_eq.symm.subset).trans hL₁) inter_subset_right
          hbK₁ (fun hbM₁ ↦ hbK₁ (hbM₁.of_rel hMK₁)) (Λ.symm hMK₁)
/-- In a connected AS.R space, asymptotic disjointness is closed under binary unions on the
left. -/
theorem AreAsymptoticallyDisjoint.union_left {Λ : AsymptoticResemblance X}
    (hconn : IsASRConnected Λ) {A₁ A₂ B : Set X}
    (h₁ : AreAsymptoticallyDisjoint Λ A₁ B) (h₂ : AreAsymptoticallyDisjoint Λ A₂ B) :
    AreAsymptoticallyDisjoint Λ (A₁ ∪ A₂) B :=
  (h₁.symm.union_right hconn h₂.symm).symm

/-- An AS.R space `(X, Λ)` is **asymptotically normal** if for every asymptotically disjoint pair
`A, B ⊆ X`, `X = X₁ ∪ X₂` with `X₁` asymptotically disjoint from `A` and `X₂` from `B`. -/
@[expose] def IsAsymptoticallyNormal (Λ : AsymptoticResemblance X) : Prop :=
  ∀ ⦃A B : Set X⦄, AreAsymptoticallyDisjoint Λ A B →
    ∃ X₁ X₂ : Set X,
      X₁ ∪ X₂ = Set.univ ∧ AreAsymptoticallyDisjoint Λ X₁ A ∧ AreAsymptoticallyDisjoint Λ X₂ B
theorem isAsymptoticallyNormal_def (Λ : AsymptoticResemblance X) :
    IsAsymptoticallyNormal Λ ↔ ∀ ⦃A B : Set X⦄, AreAsymptoticallyDisjoint Λ A B →
      ∃ X₁ X₂ : Set X, X₁ ∪ X₂ = Set.univ ∧
        AreAsymptoticallyDisjoint Λ X₁ A ∧ AreAsymptoticallyDisjoint Λ X₂ B := Iff.rfl
@[simp, grind =] theorem isAsymptoticallyNormal_iff {Λ : AsymptoticResemblance X} :
    IsAsymptoticallyNormal Λ ↔ ∀ ⦃A B : Set X⦄, AreAsymptoticallyDisjoint Λ A B →
      ∃ X₁ X₂ : Set X, X₁ ∪ X₂ = Set.univ ∧
        AreAsymptoticallyDisjoint Λ X₁ A ∧ AreAsymptoticallyDisjoint Λ X₂ B := Iff.rfl

/-- Every metrically unbounded subset `L` of a pseudometric space `X` contains two unbounded
subsets `L₁, L₂ ⊆ L` that are asymptotically disjoint in `asrOfMetric X`. -/
theorem exists_unbounded_asymptoticallyDisjoint_subsets [PseudoMetricSpace X] {L : Set X}
    (hL : ¬ Bornology.IsBounded L) :
    ∃ L₁ L₂ : Set X,
      L₁ ⊆ L ∧ L₂ ⊆ L ∧ ¬ Bornology.IsBounded L₁ ∧ ¬ Bornology.IsBounded L₂ ∧
        AreAsymptoticallyDisjoint (asrOfMetric X) L₁ L₂ := by
  classical
  obtain ⟨x₀, hx₀⟩ : L.Nonempty :=
    L.eq_empty_or_nonempty.resolve_left fun h ↦ hL (h ▸ Bornology.isBounded_empty)
  have hex : ∀ R : ℝ, ∃ y ∈ L, R < dist y x₀ := fun R ↦ by
    by_contra! hle; exact hL (Metric.isBounded_closedBall.subset fun y hy ↦ hle y hy)
  let x : ℕ → X := Nat.rec x₀ fun n u ↦ Classical.choose (hex (3 * dist u x₀ + (n + 1 : ℝ)))
  have hx_mem : ∀ n : ℕ, x n ∈ L
    | 0 => hx₀
    | m + 1 => (Classical.choose_spec (hex (3 * dist (x m) x₀ + (m + 1 : ℝ)))).1
  have hx_step : ∀ n : ℕ, 3 * dist (x n) x₀ + (n + 1 : ℝ) < dist (x (n + 1)) x₀ := fun n ↦
    (Classical.choose_spec (hex (3 * dist (x n) x₀ + (n + 1 : ℝ)))).2
  have hx_ge : ∀ n : ℕ, (n : ℝ) ≤ dist (x n) x₀
    | 0 => by simp [x]
    | m + 1 => by have hst := hx_step m; push_cast; linarith [dist_nonneg (x := x m) (y := x₀)]
  have hx_mono : Monotone fun n : ℕ ↦ dist (x n) x₀ :=
    monotone_nat_of_le_succ fun n ↦ by linarith [hx_step n, dist_nonneg (x := x n) (y := x₀)]
  have hx_sep_lt : ∀ {m k : ℕ}, m < k → (k : ℝ) < dist (x k) (x m) := by
    rintro m (_ | j) hmk
    · exact (Nat.not_lt_zero m hmk).elim
    · have hmono : dist (x m) x₀ ≤ dist (x j) x₀ := hx_mono (Nat.lt_succ_iff.mp hmk)
      have htri := dist_triangle (x (j + 1)) (x m) x₀
      have hst := hx_step j; push_cast; linarith [dist_nonneg (x := x j) (y := x₀)]
  have hx_sep : ∀ {i j : ℕ}, i ≠ j → (i : ℝ) ≤ dist (x i) (x j) := fun hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [dist_comm]; linarith [hx_sep_lt hlt, show (_ : ℝ) ≤ _ from Nat.cast_le.mpr hlt.le]
    · exact (hx_sep_lt hgt).le
  have hunb_seq : ∀ f : ℕ → ℕ, (∀ k : ℕ, 2 * k ≤ f k) →
      ¬ Bornology.IsBounded (range fun k ↦ x (f k)) := fun f hf hb ↦ by
    obtain ⟨R, hR⟩ := hb.subset_closedBall x₀
    let k : ℕ := ⌈R⌉₊ + 1
    have hk_le : dist (x (f k)) x₀ ≤ R := hR ⟨k, rfl⟩
    have hk_ge : ((2 * k : ℕ) : ℝ) ≤ dist (x (f k)) x₀ :=
      (Nat.cast_le.mpr (hf k)).trans (hx_ge (f k))
    push_cast [k] at hk_ge; linarith [Nat.le_ceil R]
  refine ⟨range fun k ↦ x (2 * k), range fun k ↦ x (2 * k + 1),
    by rintro _ ⟨k, rfl⟩; exact hx_mem (2 * k),
    by rintro _ ⟨k, rfl⟩; exact hx_mem (2 * k + 1),
    hunb_seq _ fun _ ↦ le_rfl, hunb_seq _ fun k ↦ Nat.le_succ (2 * k), ?_⟩
  intro S₁ S₂ hS₁ hS₂ hub₁ _ hrel
  rw [asrOfMetric_def, @asrOfCoarse_rel_iff X (CoarseSpace.ofPseudoMetricSpace X)] at hrel
  rcases hrel with ⟨E, hE, hS₁E, _⟩
  rcases CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, _, hR⟩
  have hS₁_fin : S₁ ⊆ x '' {n : ℕ | n ≤ ⌈R⌉₊} := by
    intro s hs
    rcases hS₁ hs with ⟨k, rfl⟩; rcases hS₁E hs with ⟨t, htS₂, hts⟩; rcases hS₂ htS₂ with ⟨m, rfl⟩
    have hle : ((2 * k : ℕ) : ℝ) ≤ R :=
      (hx_sep (i := 2 * k) (j := 2 * m + 1) (by omega)).trans
        (dist_comm (x (2 * k)) (x (2 * m + 1)) ▸ hR _ hts)
    exact ⟨2 * k, Nat.cast_le.mp (hle.trans (Nat.le_ceil R)), rfl⟩
  exact hub₁ (isASRBounded_asrOfMetric_iff.mpr
    (((Set.finite_le_nat ⌈R⌉₊).image x).isBounded.subset hS₁_fin))

private lemma areAsymptoticallyDisjoint_infEDist_le [PseudoMetricSpace X] {A B : Set X}
    (hAB : AreAsymptoticallyDisjoint (asrOfMetric X) A B) :
    AreAsymptoticallyDisjoint (asrOfMetric X) {x : X | Metric.infEDist x B ≤ Metric.infEDist x A}
      A := by
  classical
  intro L₁ L₂ hL₁ hL₂ hub₁ hub₂ hrel
  have hrel' := hrel
  rw [asrOfMetric_def, @asrOfCoarse_rel_iff X (CoarseSpace.ofPseudoMetricSpace X)] at hrel'
  rcases hrel' with ⟨E, hE, hL₁E, _⟩
  rcases CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, hR₀, hR⟩
  have hex_B : ∀ u : L₁, ∃ b ∈ B, dist (u : X) b ≤ R + 1 := fun u ↦ by
    rcases hL₁E u.2 with ⟨a, haL₂, hau⟩
    have hinf : Metric.infEDist (u : X) B < ENNReal.ofReal (R + 1) :=
      calc
        Metric.infEDist (u : X) B ≤ Metric.infEDist (u : X) A := hL₁ u.2
        _ ≤ edist (u : X) a := Metric.infEDist_le_edist_of_mem (hL₂ haL₂)
        _ ≤ ENNReal.ofReal R := by
          rw [edist_dist, dist_comm]; exact ENNReal.ofReal_le_ofReal (hR (a, u) hau)
        _ < ENNReal.ofReal (R + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    rcases Metric.infEDist_lt_iff.mp hinf with ⟨b, hbB, hub_lt⟩
    rw [edist_dist] at hub_lt
    exact ⟨b, hbB, ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hub_lt).le⟩
  choose g hg_mem hg_dist using hex_B
  let L₃ : Set X := range g
  have hrel₁₃ : (asrOfMetric X).Rel L₁ L₃ := by
    rw [asrOfMetric_def, @asrOfCoarse_rel_iff X (CoarseSpace.ofPseudoMetricSpace X)]
    refine ⟨{p : X × X | dist p.1 p.2 ≤ R + 1},
      CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr
        ⟨R + 1, by positivity, fun _ hp ↦ hp⟩, ?_, ?_⟩
    · intro x hx; refine ⟨g ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
      change dist (g ⟨x, hx⟩) x ≤ R + 1; rw [dist_comm]; exact hg_dist ⟨x, hx⟩
    · rintro _ ⟨u, rfl⟩; exact ⟨u.1, u.2, hg_dist u⟩
  have hub₃ : ¬ IsASRBounded (asrOfMetric X) L₃ :=
    fun hb₃ ↦ hub₁ (hb₃.of_rel ((asrOfMetric X).symm hrel₁₃))
  exact hAB hL₂ (by rintro _ ⟨u, rfl⟩; exact hg_mem u) hub₂ hub₃
    ((asrOfMetric X).trans ((asrOfMetric X).symm hrel) hrel₁₃)

/-- Every pseudometric space `(X, d)` induces an asymptotically normal AS.R space
`asrOfMetric X`. -/
theorem isAsymptoticallyNormal_asrOfMetric (X : Type*) [PseudoMetricSpace X] :
    IsAsymptoticallyNormal (asrOfMetric X) := fun _ _ hAB ↦
  ⟨{x : X | Metric.infEDist x _ ≤ Metric.infEDist x _},
    {x : X | Metric.infEDist x _ ≤ Metric.infEDist x _},
    eq_univ_of_forall fun x ↦ le_total (Metric.infEDist x _) (Metric.infEDist x _),
    areAsymptoticallyDisjoint_infEDist_le hAB,
    areAsymptoticallyDisjoint_infEDist_le hAB.symm⟩

end BoundednessAndNormality

section UniformBoundedness

variable {X : Type*}

/-- The diagonal-square entourage `⨂_𝒰 = ⋃ U ∈ 𝒰, U ×ˢ U` of a set family `𝒰`. -/
@[expose] def tensorRel (𝒰 : Set (Set X)) : SetRel X X := ⋃ U ∈ 𝒰, U ×ˢ U
theorem tensorRel_def (𝒰 : Set (Set X)) : tensorRel 𝒰 = ⋃ U ∈ 𝒰, U ×ˢ U := rfl
@[simp, grind =] theorem mem_tensorRel_iff {𝒰 : Set (Set X)} {p : X × X} :
    p ∈ tensorRel 𝒰 ↔ ∃ U ∈ 𝒰, p.1 ∈ U ∧ p.2 ∈ U := by
  simp only [tensorRel, mem_iUnion, mem_prod, exists_prop]
/-- Membership in `(tensorRel 𝒰).image A`: some `U ∈ 𝒰` meets `A` and contains `x`. -/
theorem mem_image_tensorRel_iff {𝒰 : Set (Set X)} {A : Set X} {x : X} :
    x ∈ (tensorRel 𝒰).image A ↔ ∃ a ∈ A, ∃ U ∈ 𝒰, a ∈ U ∧ x ∈ U := by
  simp only [SetRel.mem_image, mem_tensorRel_iff]
/-- Compatibility of `tensorRel` with binary unions of set families. -/
theorem tensorRel_union (𝒰 𝒱 : Set (Set X)) :
    tensorRel (𝒰 ∪ 𝒱) = tensorRel 𝒰 ∪ tensorRel 𝒱 := biUnion_union 𝒰 𝒱 fun U ↦ U ×ˢ U
/-- Monotonicity of `tensorRel` with respect to family inclusion. -/
theorem tensorRel_mono {𝒰 𝒱 : Set (Set X)} (h : 𝒰 ⊆ 𝒱) : tensorRel 𝒰 ⊆ tensorRel 𝒱 :=
  biUnion_subset_biUnion_left h
/-- Symmetry of `tensorRel 𝒰`. -/
theorem isSymm_tensorRel (𝒰 : Set (Set X)) : (tensorRel 𝒰).IsSymm where
  symm _ _ h := by
    rcases mem_tensorRel_iff.mp h with ⟨U, hU, hx, hy⟩; exact mem_tensorRel_iff.mpr ⟨U, hU, hy, hx⟩

/-- A family `𝒰` of subsets of `X` is **uniformly bounded** in `(X, Λ)` if
`A ⊆ (tensorRel 𝒰).image B` and `B ⊆ (tensorRel 𝒰).image A` imply `Λ.Rel A B` for all `A, B`. -/
@[expose] def IsASRUniformlyBounded (Λ : AsymptoticResemblance X) (𝒰 : Set (Set X)) : Prop :=
  ∀ ⦃A B : Set X⦄, A ⊆ (tensorRel 𝒰).image B → B ⊆ (tensorRel 𝒰).image A → Λ.Rel A B
theorem isASRUniformlyBounded_def (Λ : AsymptoticResemblance X) (𝒰 : Set (Set X)) :
    IsASRUniformlyBounded Λ 𝒰 ↔
      ∀ ⦃A B : Set X⦄, A ⊆ (tensorRel 𝒰).image B → B ⊆ (tensorRel 𝒰).image A → Λ.Rel A B := Iff.rfl
@[simp, grind =] theorem isASRUniformlyBounded_iff {Λ : AsymptoticResemblance X} {𝒰 : Set (Set X)} :
    IsASRUniformlyBounded Λ 𝒰 ↔
      ∀ ⦃A B : Set X⦄, A ⊆ (tensorRel 𝒰).image B → B ⊆ (tensorRel 𝒰).image A → Λ.Rel A B := Iff.rfl
/-- The family of all singletons `{{x} | x : X}` is uniformly bounded in every AS.R space. -/
theorem isASRUniformlyBounded_singletons (Λ : AsymptoticResemblance X) :
    IsASRUniformlyBounded Λ (range fun x : X ↦ ({x} : Set X)) := by
  intro A B hAB hBA
  have heq : A = B := Subset.antisymm
    (fun a ha ↦ by rcases mem_image_tensorRel_iff.mp (hAB ha) with ⟨_, hb, _, ⟨_, rfl⟩, rfl, rfl⟩
                   exact hb)
    (fun b hb ↦ by rcases mem_image_tensorRel_iff.mp (hBA hb) with ⟨_, ha, _, ⟨_, rfl⟩, rfl, rfl⟩
                   exact ha)
  exact heq ▸ Λ.refl A
/-- Subfamilies of uniformly bounded families are uniformly bounded. -/
theorem IsASRUniformlyBounded.mono {Λ : AsymptoticResemblance X} {𝒰 𝒱 : Set (Set X)}
    (h𝒱 : IsASRUniformlyBounded Λ 𝒱) (h : 𝒰 ⊆ 𝒱) : IsASRUniformlyBounded Λ 𝒰 :=
  fun _ _ hAB hBA ↦
    h𝒱 (hAB.trans (SetRel.image_subset_image_left (tensorRel_mono h)))
      (hBA.trans (SetRel.image_subset_image_left (tensorRel_mono h)))
/-- One-sided subset lemma: if `S ⊆ (tensorRel 𝒰).image B` for uniformly bounded `𝒰`, then `S` is
alike to `B ∩ (tensorRel 𝒰).image S`. -/
theorem IsASRUniformlyBounded.exists_subset_rel {Λ : AsymptoticResemblance X}
    {𝒰 : Set (Set X)} (h𝒰 : IsASRUniformlyBounded Λ 𝒰) {S B : Set X}
    (hS : S ⊆ (tensorRel 𝒰).image B) : ∃ B' ⊆ B, Λ.Rel S B' := by
  refine ⟨B ∩ (tensorRel 𝒰).image S, inter_subset_left, h𝒰 (fun s hs ↦ ?_) inter_subset_right⟩
  rcases hS hs with ⟨b, hbB, hbs⟩
  exact ⟨b, ⟨hbB, s, hs, (isSymm_tensorRel 𝒰).symm b s hbs⟩, hbs⟩
/-- Binary unions of uniformly bounded families in an AS.R space are uniformly bounded. -/
theorem IsASRUniformlyBounded.union {Λ : AsymptoticResemblance X} {𝒰 𝒱 : Set (Set X)}
    (h𝒰 : IsASRUniformlyBounded Λ 𝒰) (h𝒱 : IsASRUniformlyBounded Λ 𝒱) :
    IsASRUniformlyBounded Λ (𝒰 ∪ 𝒱) := by
  have one_side : ∀ {A B : Set X}, A ⊆ (tensorRel (𝒰 ∪ 𝒱)).image B → ∃ B' ⊆ B, Λ.Rel A B' := by
    intro A B hAB
    have hA_eq : (A ∩ (tensorRel 𝒰).image B) ∪ (A ∩ (tensorRel 𝒱).image B) = A := by
      refine Subset.antisymm (union_subset inter_subset_left inter_subset_left) fun a ha ↦ ?_
      rcases hAB ha with ⟨b, hb, hba⟩; rw [tensorRel_union] at hba
      exact hba.elim (fun h ↦ Or.inl ⟨ha, b, hb, h⟩) (fun h ↦ Or.inr ⟨ha, b, hb, h⟩)
    rcases h𝒰.exists_subset_rel (S := A ∩ (tensorRel 𝒰).image B) inter_subset_right with
      ⟨B₁, hB₁, hrel₁⟩
    rcases h𝒱.exists_subset_rel (S := A ∩ (tensorRel 𝒱).image B) inter_subset_right with
      ⟨B₂, hB₂, hrel₂⟩
    exact ⟨B₁ ∪ B₂, union_subset hB₁ hB₂, hA_eq ▸ Λ.union_rel hrel₁ hrel₂⟩
  intro A B hAB hBA
  rcases one_side hAB with ⟨B', hB', hAB'⟩; rcases one_side hBA with ⟨A', hA', hBA'⟩
  exact Λ.rel_of_rel_subset_of_rel_subset hB' hA' hAB' hBA'
/-- Controlledness of `tensorRel 𝒰` in `CoarseSpace X` implies AS.R uniform boundedness. -/
theorem isASRUniformlyBounded_asrOfCoarse_of_isControlled [CoarseSpace X] {𝒰 : Set (Set X)}
    (h : CoarseSpace.IsControlled (tensorRel 𝒰)) : IsASRUniformlyBounded (asrOfCoarse X) 𝒰 :=
  fun _ _ hAB hBA ↦ ⟨tensorRel 𝒰, h, hAB, hBA⟩

private lemma not_forall_hausdorffEDist_lt_top_of_bounded_left [PseudoMetricSpace X]
    {u v : ℕ → X} (h : ∀ I : Set ℕ, Metric.hausdorffEDist (u '' I) (v '' I) < ⊤)
    (x₀ : X) (M : ℝ) (hM : ∀ K : ℝ, ∃ n : ℕ, dist (u n) x₀ ≤ M ∧ K < dist (u n) (v n)) :
    False := by
  classical
  choose idx hidx_le hidx_gt using fun k : ℕ ↦ hM ((k : ℝ) + M)
  have hrel : (asrOfMetric X).Rel (u '' range idx) (v '' range idx) :=
    asrOfMetric_rel_iff_hausdorffEDist_lt_top.mpr (h (range idx))
  have hb_u : IsASRBounded (asrOfMetric X) (u '' range idx) :=
    isASRBounded_asrOfMetric_iff.mpr <|
      (Metric.isBounded_closedBall (x := x₀) (r := M)).subset <| by
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact hidx_le k
  obtain ⟨R, hR⟩ := (isASRBounded_asrOfMetric_iff.mp (hb_u.of_rel hrel)).subset_closedBall x₀
  let k : ℕ := ⌈R⌉₊ + 1
  have hv_le : dist (v (idx k)) x₀ ≤ R := hR ⟨idx k, ⟨k, rfl⟩, rfl⟩
  have htri := dist_triangle_right (u (idx k)) (v (idx k)) x₀
  have hgt := hidx_gt k; push_cast [k] at hgt; linarith [hidx_le k, Nat.le_ceil R]

/-- Subsequence Hausdorff-distance boundedness lemma: if `Metric.hausdorffEDist (a '' I) (b '' I)`
is finite for every `I ⊆ ℕ`, then `dist (a n) (b n) ≤ R` for some `R > 0` and all `n : ℕ`. -/
theorem exists_dist_le_of_forall_hausdorffEDist_lt_top [PseudoMetricSpace X] {a b : ℕ → X}
    (h : ∀ I : Set ℕ, Metric.hausdorffEDist (a '' I) (b '' I) < ⊤) :
    ∃ R > (0 : ℝ), ∀ n : ℕ, dist (a n) (b n) ≤ R := by
  classical
  by_contra! hunb
  have hunb_all : ∀ R : ℝ, ∃ n : ℕ, R < dist (a n) (b n) := fun R ↦ by
    obtain ⟨n, hn⟩ := hunb (max R 1) (lt_of_lt_of_le zero_lt_one (le_max_right R 1))
    exact ⟨n, (le_max_left R 1).trans_lt hn⟩
  let x₀ : X := a 0
  have h_away_a : ∀ M : ℝ, ∃ K : ℝ, ∀ n : ℕ, dist (a n) x₀ ≤ M → dist (a n) (b n) ≤ K := by
    intro M; by_contra! hM; exact not_forall_hausdorffEDist_lt_top_of_bounded_left h x₀ M hM
  have h_away_b : ∀ M : ℝ, ∃ K : ℝ, ∀ n : ℕ, dist (b n) x₀ ≤ M → dist (a n) (b n) ≤ K := by
    intro M; by_contra! hM
    refine not_forall_hausdorffEDist_lt_top_of_bounded_left
      (fun I ↦ by rw [Metric.hausdorffEDist_comm]; exact h I) x₀ M fun K ↦ ?_
    obtain ⟨n, hbn, hgt⟩ := hM K; exact ⟨n, hbn, dist_comm (a n) (b n) ▸ hgt⟩
  have hex_far : ∀ M L : ℝ, ∃ n : ℕ,
      L < dist (a n) (b n) ∧ M < dist (a n) x₀ ∧ M < dist (b n) x₀ := by
    intro M L
    obtain ⟨K₁, hK₁⟩ := h_away_a M; obtain ⟨K₂, hK₂⟩ := h_away_b M
    obtain ⟨n, hn⟩ := hunb_all (max L (max K₁ K₂))
    refine ⟨n, (le_max_left L _).trans_lt hn, ?_, ?_⟩
    · by_contra! hle; linarith [hK₁ n hle, (le_max_left K₁ K₂).trans (le_max_right L (max K₁ K₂))]
    · by_contra! hle; linarith [hK₂ n hle, (le_max_right K₁ K₂).trans (le_max_right L (max K₁ K₂))]
  let stepBound (m k : ℕ) : ℝ := 2 * max (dist (a m) x₀) (dist (b m) x₀) + (k + 2 : ℝ)
  let idx : ℕ → ℕ := Nat.rec (Classical.choose (hex_far 0 1)) fun k m ↦
    Classical.choose (hex_far (stepBound m k) (k + 2 : ℝ))
  have hidx_zero : idx 0 = Classical.choose (hex_far 0 1) := rfl
  have hidx_succ : ∀ k : ℕ, idx (k + 1) =
      Classical.choose (hex_far (stepBound (idx k) k) (k + 2 : ℝ)) := fun _ ↦ rfl
  have hidx_ab : ∀ k : ℕ, (k : ℝ) + 1 < dist (a (idx k)) (b (idx k))
    | 0 => by rw [hidx_zero, Nat.cast_zero, zero_add]; exact (Classical.choose_spec (hex_far 0 1)).1
    | m + 1 => by
      rw [hidx_succ]
      have hspec := (Classical.choose_spec (hex_far (stepBound (idx m) m) (m + 2 : ℝ))).1
      push_cast; linarith
  let B : ℕ → ℝ := fun k ↦ max (dist (a (idx k)) x₀) (dist (b (idx k)) x₀)
  have hB_nonneg : ∀ k : ℕ, 0 ≤ B k := fun k ↦ dist_nonneg.trans (le_max_left _ _)
  have hidx_a : ∀ k : ℕ, 2 * B k + (k + 2 : ℝ) < dist (a (idx (k + 1))) x₀ := fun k ↦
    (Classical.choose_spec (hex_far (stepBound (idx k) k) (k + 2 : ℝ))).2.1
  have hidx_b : ∀ k : ℕ, 2 * B k + (k + 2 : ℝ) < dist (b (idx (k + 1))) x₀ := fun k ↦
    (Classical.choose_spec (hex_far (stepBound (idx k) k) (k + 2 : ℝ))).2.2
  have hB_mono : Monotone B := monotone_nat_of_le_succ fun k ↦ by
    linarith [hidx_a k, hB_nonneg k, show dist (a (idx (k + 1))) x₀ ≤ B (k + 1) from
      le_max_left _ _]
  have hsep : ∀ k j : ℕ, (k : ℝ) + 1 ≤ dist (a (idx k)) (b (idx j)) := by
    intro k j
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · cases k with
      | zero => exact (Nat.not_lt_zero j hjk).elim
      | succ m =>
        have hbj : dist (b (idx j)) x₀ ≤ B m :=
          (le_max_right _ _).trans (hB_mono (Nat.lt_succ_iff.mp hjk))
        have htri := dist_triangle (a (idx (m + 1))) (b (idx j)) x₀
        have ha_gt := hidx_a m; push_cast; linarith [hB_nonneg m]
    · exact (hidx_ab j).le
    · cases j with
      | zero => exact (Nat.not_lt_zero k hkj).elim
      | succ m =>
        have hkm : k ≤ m := Nat.lt_succ_iff.mp hkj
        have hak : dist (a (idx k)) x₀ ≤ B m := (le_max_left _ _).trans (hB_mono hkm)
        have htri := dist_triangle (b (idx (m + 1))) (a (idx k)) x₀
        rw [dist_comm (b (idx (m + 1))) (a (idx k))] at htri
        linarith [hidx_b m, hB_nonneg m, show (k : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr hkm]
  have hrel : (asrOfMetric X).Rel (a '' range idx) (b '' range idx) :=
    asrOfMetric_rel_iff_hausdorffEDist_lt_top.mpr (h (range idx))
  rw [asrOfMetric_def, @asrOfCoarse_rel_iff X (CoarseSpace.ofPseudoMetricSpace X)] at hrel
  rcases hrel with ⟨E, hE, haE, _⟩
  rcases CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, _, hR⟩
  rcases haE ⟨idx ⌈R⌉₊, ⟨⌈R⌉₊, rfl⟩, rfl⟩ with ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, hba_mem⟩
  linarith [hsep ⌈R⌉₊ j, Nat.le_ceil R,
    show dist (a (idx ⌈R⌉₊)) (b (idx j)) ≤ R from
      dist_comm (a (idx ⌈R⌉₊)) (b (idx j)) ▸ hR _ hba_mem]

/-- On a pseudometric space, `IsASRUniformlyBounded (asrOfMetric X) 𝒰` holds iff all members of
`𝒰` have uniformly bounded metric diameter. -/
theorem isASRUniformlyBounded_asrOfMetric_iff [PseudoMetricSpace X] {𝒰 : Set (Set X)} :
    IsASRUniformlyBounded (asrOfMetric X) 𝒰 ↔
      ∃ R > (0 : ℝ), ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ R := by
  refine ⟨fun h𝒰 ↦ ?_, fun ⟨R, hR₀, hR⟩ ↦ ?_⟩
  · classical
    by_contra! hunb
    choose U hU_mem a ha_mem b hb_mem hab_gt using fun n : ℕ ↦
      hunb ((n : ℝ) + 1) (by positivity)
    have hI : ∀ I : Set ℕ, Metric.hausdorffEDist (a '' I) (b '' I) < ⊤ := fun I ↦ by
      refine asrOfMetric_rel_iff_hausdorffEDist_lt_top.mp (h𝒰 ?_ ?_)
      · rintro _ ⟨i, hi, rfl⟩
        exact mem_image_tensorRel_iff.mpr ⟨b i, ⟨i, hi, rfl⟩, U i, hU_mem i, hb_mem i, ha_mem i⟩
      · rintro _ ⟨i, hi, rfl⟩
        exact mem_image_tensorRel_iff.mpr ⟨a i, ⟨i, hi, rfl⟩, U i, hU_mem i, ha_mem i, hb_mem i⟩
    obtain ⟨R, _, hR⟩ := exists_dist_le_of_forall_hausdorffEDist_lt_top hI
    linarith [hab_gt ⌈R⌉₊, hR ⌈R⌉₊, Nat.le_ceil R]
  · rw [asrOfMetric_def]
    refine @isASRUniformlyBounded_asrOfCoarse_of_isControlled X
      (CoarseSpace.ofPseudoMetricSpace X) 𝒰
      (CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR₀.le, fun p hp ↦ ?_⟩)
    rcases mem_tensorRel_iff.mp hp with ⟨U, hU, hx, hy⟩; exact hR U hU p.1 hx p.2 hy

/-- `IsASRUniformlyBounded (asrOfMetric X) 𝒰` coincides with coarse controlledness of
`tensorRel 𝒰` in `CoarseSpace.ofPseudoMetricSpace X`. -/
theorem isASRUniformlyBounded_asrOfMetric_iff_isControlled_tensorRel [PseudoMetricSpace X]
    {𝒰 : Set (Set X)} :
    IsASRUniformlyBounded (asrOfMetric X) 𝒰 ↔
      @CoarseSpace.IsControlled X (CoarseSpace.ofPseudoMetricSpace X) (tensorRel 𝒰) := by
  rw [isASRUniformlyBounded_asrOfMetric_iff, CoarseSpace.isControlled_ofPseudoMetricSpace_iff]
  refine ⟨fun ⟨R, hR₀, hR⟩ ↦ ⟨R, hR₀.le, fun p hp ↦ ?_⟩,
    fun ⟨R, hR₀, hR⟩ ↦ ⟨R + 1, by positivity, fun U hU x hx y hy ↦ ?_⟩⟩
  · rcases mem_tensorRel_iff.mp hp with ⟨U, hU, hx, hy⟩; exact hR U hU p.1 hx p.2 hy
  · exact (hR (x, y) (mem_tensorRel_iff.mpr ⟨U, hU, hx, hy⟩)).trans (by linarith)

end UniformBoundedness

section MorphismsAndEquivalences

variable {X Y Z : Type*}

/-- An **AS.R mapping** pulls bounded sets back to bounded sets and preserves `Rel` along images. -/
@[expose] def IsASRMap (Λ₁ : AsymptoticResemblance X) (Λ₂ : AsymptoticResemblance Y)
    (f : X → Y) : Prop :=
  (∀ ⦃D : Set Y⦄, IsASRBounded Λ₂ D → IsASRBounded Λ₁ (f ⁻¹' D)) ∧
    ∀ ⦃A B : Set X⦄, Λ₁.Rel A B → Λ₂.Rel (f '' A) (f '' B)
theorem isASRMap_def (Λ₁ : AsymptoticResemblance X) (Λ₂ : AsymptoticResemblance Y) (f : X → Y) :
    IsASRMap Λ₁ Λ₂ f ↔ (∀ ⦃D : Set Y⦄, IsASRBounded Λ₂ D → IsASRBounded Λ₁ (f ⁻¹' D)) ∧
      ∀ ⦃A B : Set X⦄, Λ₁.Rel A B → Λ₂.Rel (f '' A) (f '' B) := Iff.rfl
@[simp, grind =] theorem isASRMap_iff {Λ₁ : AsymptoticResemblance X}
    {Λ₂ : AsymptoticResemblance Y} {f : X → Y} :
    IsASRMap Λ₁ Λ₂ f ↔ (∀ ⦃D : Set Y⦄, IsASRBounded Λ₂ D → IsASRBounded Λ₁ (f ⁻¹' D)) ∧
      ∀ ⦃A B : Set X⦄, Λ₁.Rel A B → Λ₂.Rel (f '' A) (f '' B) := Iff.rfl
/-- The identity map on any AS.R space is an AS.R mapping. -/
protected theorem IsASRMap.id {Λ : AsymptoticResemblance X} : IsASRMap Λ Λ id :=
  ⟨fun _ hD ↦ hD, fun _ _ hAB ↦ by simpa only [image_id] using hAB⟩
/-- Composition of AS.R mappings is an AS.R mapping. -/
protected theorem IsASRMap.comp {Λ₁ : AsymptoticResemblance X} {Λ₂ : AsymptoticResemblance Y}
    {Λ₃ : AsymptoticResemblance Z} {g : Y → Z} {f : X → Y}
    (hg : IsASRMap Λ₂ Λ₃ g) (hf : IsASRMap Λ₁ Λ₂ f) : IsASRMap Λ₁ Λ₃ (g ∘ f) :=
  ⟨fun _ hD ↦ hf.1 (hg.1 hD), fun _ _ hAB ↦ by simpa only [image_comp] using hg.2 (hf.2 hAB)⟩

/-- `g : Y → X` is an **AS.R inverse** of `f : X → Y` if `g` is an AS.R mapping with
`Λ₁.Rel ((g ∘ f) '' A) A` and `Λ₂.Rel ((f ∘ g) '' B) B` for all `A, B`. -/
@[expose] def IsASRInverse (Λ₁ : AsymptoticResemblance X) (Λ₂ : AsymptoticResemblance Y)
    (f : X → Y) (g : Y → X) : Prop :=
  IsASRMap Λ₂ Λ₁ g ∧ (∀ A : Set X, Λ₁.Rel ((g ∘ f) '' A) A) ∧ ∀ B : Set Y, Λ₂.Rel ((f ∘ g) '' B) B
theorem isASRInverse_def (Λ₁ : AsymptoticResemblance X) (Λ₂ : AsymptoticResemblance Y)
    (f : X → Y) (g : Y → X) : IsASRInverse Λ₁ Λ₂ f g ↔
      IsASRMap Λ₂ Λ₁ g ∧ (∀ A : Set X, Λ₁.Rel ((g ∘ f) '' A) A) ∧
        ∀ B : Set Y, Λ₂.Rel ((f ∘ g) '' B) B := Iff.rfl
@[simp, grind =] theorem isASRInverse_iff {Λ₁ : AsymptoticResemblance X}
    {Λ₂ : AsymptoticResemblance Y} {f : X → Y} {g : Y → X} : IsASRInverse Λ₁ Λ₂ f g ↔
      IsASRMap Λ₂ Λ₁ g ∧ (∀ A : Set X, Λ₁.Rel ((g ∘ f) '' A) A) ∧
        ∀ B : Set Y, Λ₂.Rel ((f ∘ g) '' B) B := Iff.rfl
/-- Symmetry of AS.R inverses when `f` is an AS.R mapping. -/
theorem IsASRInverse.symm {Λ₁ : AsymptoticResemblance X} {Λ₂ : AsymptoticResemblance Y}
    {f : X → Y} {g : Y → X} (hf : IsASRMap Λ₁ Λ₂ f) (hg : IsASRInverse Λ₁ Λ₂ f g) :
    IsASRInverse Λ₂ Λ₁ g f := ⟨hf, hg.2.2, hg.2.1⟩

/-- An **asymptotic equivalence** is an AS.R mapping admitting an AS.R inverse. -/
@[expose] def IsAsymptoticEquiv (Λ₁ : AsymptoticResemblance X) (Λ₂ : AsymptoticResemblance Y)
    (f : X → Y) : Prop := IsASRMap Λ₁ Λ₂ f ∧ ∃ g : Y → X, IsASRInverse Λ₁ Λ₂ f g
theorem isAsymptoticEquiv_def (Λ₁ : AsymptoticResemblance X) (Λ₂ : AsymptoticResemblance Y)
    (f : X → Y) :
    IsAsymptoticEquiv Λ₁ Λ₂ f ↔ IsASRMap Λ₁ Λ₂ f ∧ ∃ g : Y → X, IsASRInverse Λ₁ Λ₂ f g := Iff.rfl
@[simp, grind =] theorem isAsymptoticEquiv_iff {Λ₁ : AsymptoticResemblance X}
    {Λ₂ : AsymptoticResemblance Y} {f : X → Y} :
    IsAsymptoticEquiv Λ₁ Λ₂ f ↔ IsASRMap Λ₁ Λ₂ f ∧ ∃ g : Y → X, IsASRInverse Λ₁ Λ₂ f g := Iff.rfl
/-- The identity map on any AS.R space is an asymptotic equivalence. -/
protected theorem IsAsymptoticEquiv.id {Λ : AsymptoticResemblance X} :
    IsAsymptoticEquiv Λ Λ id :=
  ⟨.id, id, .id, fun A ↦ by simpa only [Function.comp_id, image_id] using Λ.refl A,
    fun B ↦ by simpa only [Function.comp_id, image_id] using Λ.refl B⟩
/-- Composition of asymptotic equivalences is an asymptotic equivalence. -/
protected theorem IsAsymptoticEquiv.comp {Λ₁ : AsymptoticResemblance X}
    {Λ₂ : AsymptoticResemblance Y} {Λ₃ : AsymptoticResemblance Z} {g : Y → Z} {f : X → Y}
    (hg : IsAsymptoticEquiv Λ₂ Λ₃ g) (hf : IsAsymptoticEquiv Λ₁ Λ₂ f) :
    IsAsymptoticEquiv Λ₁ Λ₃ (g ∘ f) := by
  rcases hf with ⟨hfm, f', hf'm, hff', hf'f⟩; rcases hg with ⟨hgm, g', hg'm, hgg', hg'g⟩
  refine ⟨hgm.comp hfm, f' ∘ g', hf'm.comp hg'm, fun A ↦ ?_, fun C ↦ ?_⟩
  · have hstep := hf'm.2 (hgg' (f '' A))
    rw [← image_comp, ← image_comp, ← image_comp] at hstep; exact Λ₁.trans hstep (hff' A)
  · have hstep := hgm.2 (hf'f (g' '' C))
    rw [← image_comp, ← image_comp, ← image_comp] at hstep; exact Λ₃.trans hstep (hg'g C)

/-- Two AS.R spaces are **asymptotically equivalent** if an asymptotic equivalence exists. -/
@[expose] def AreAsymptoticallyEquivalent (Λ₁ : AsymptoticResemblance X)
    (Λ₂ : AsymptoticResemblance Y) :
    Prop := ∃ f : X → Y, IsAsymptoticEquiv Λ₁ Λ₂ f
theorem areAsymptoticallyEquivalent_def (Λ₁ : AsymptoticResemblance X)
    (Λ₂ : AsymptoticResemblance Y) :
    AreAsymptoticallyEquivalent Λ₁ Λ₂ ↔ ∃ f : X → Y, IsAsymptoticEquiv Λ₁ Λ₂ f := Iff.rfl
@[simp, grind =] theorem areAsymptoticallyEquivalent_iff {Λ₁ : AsymptoticResemblance X}
    {Λ₂ : AsymptoticResemblance Y} :
    AreAsymptoticallyEquivalent Λ₁ Λ₂ ↔ ∃ f : X → Y, IsAsymptoticEquiv Λ₁ Λ₂ f := Iff.rfl
/-- Reflexivity of asymptotic equivalence of AS.R spaces. -/
@[refl] theorem AreAsymptoticallyEquivalent.refl (Λ : AsymptoticResemblance X) :
    AreAsymptoticallyEquivalent Λ Λ := ⟨id, .id⟩
/-- Symmetry of asymptotic equivalence of AS.R spaces. -/
@[symm] theorem AreAsymptoticallyEquivalent.symm {Λ₁ : AsymptoticResemblance X}
    {Λ₂ : AsymptoticResemblance Y} (h : AreAsymptoticallyEquivalent Λ₁ Λ₂) :
    AreAsymptoticallyEquivalent Λ₂ Λ₁ :=
  let ⟨f, hfm, g, hinv⟩ := h; ⟨g, hinv.1, f, hinv.symm hfm⟩
/-- Transitivity of asymptotic equivalence of AS.R spaces. -/
@[trans] theorem AreAsymptoticallyEquivalent.trans {Λ₁ : AsymptoticResemblance X}
    {Λ₂ : AsymptoticResemblance Y} {Λ₃ : AsymptoticResemblance Z}
    (h₁₂ : AreAsymptoticallyEquivalent Λ₁ Λ₂) (h₂₃ : AreAsymptoticallyEquivalent Λ₂ Λ₃) :
    AreAsymptoticallyEquivalent Λ₁ Λ₃ :=
  let ⟨f, hf⟩ := h₁₂; let ⟨g, hg⟩ := h₂₃; ⟨g ∘ f, hg.comp hf⟩

private lemma forall_asrOfMetric_rel_image_iff_isBornologous [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} :
    (∀ ⦃A B : Set X⦄, (asrOfMetric X).Rel A B → (asrOfMetric Y).Rel (f '' A) (f '' B)) ↔
      @CoarseSpace.IsBornologous X Y (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace Y) f := by
  refine ⟨fun hf ↦ CoarseSpace.isBornologous_ofPseudoMetricSpace_iff.mpr fun R hR ↦ ?_,
    fun hf A B hAB ↦ ?_⟩
  · classical
    by_contra! hunb
    choose u v huv_le hfuv_gt using fun n : ℕ ↦ hunb n (Nat.cast_nonneg n)
    have hI : ∀ I : Set ℕ, Metric.hausdorffEDist ((f ∘ u) '' I) ((f ∘ v) '' I) < ⊤ := fun I ↦ by
      have hrel_uv : (asrOfMetric X).Rel (u '' I) (v '' I) := by
        rw [asrOfMetric_def, @asrOfCoarse_rel_iff X (CoarseSpace.ofPseudoMetricSpace X)]
        refine ⟨{p : X × X | dist p.1 p.2 ≤ R},
          CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR, fun _ hp ↦ hp⟩, ?_, ?_⟩
        · rintro _ ⟨i, hi, rfl⟩; refine ⟨v i, ⟨i, hi, rfl⟩, ?_⟩
          change dist (v i) (u i) ≤ R; rw [dist_comm]; exact huv_le i
        · rintro _ ⟨i, hi, rfl⟩; exact ⟨u i, ⟨i, hi, rfl⟩, huv_le i⟩
      simpa only [image_comp] using asrOfMetric_rel_iff_hausdorffEDist_lt_top.mp (hf hrel_uv)
    obtain ⟨S, _, hS⟩ := exists_dist_le_of_forall_hausdorffEDist_lt_top hI
    have hS_ceil : dist (f (u ⌈S⌉₊)) (f (v ⌈S⌉₊)) ≤ S := hS ⌈S⌉₊
    linarith [hfuv_gt ⌈S⌉₊, Nat.le_ceil S]
  · rw [asrOfMetric_def, @asrOfCoarse_rel_iff X (CoarseSpace.ofPseudoMetricSpace X)] at hAB
    rcases hAB with ⟨E, hE, hAB_sub, hBA_sub⟩
    rw [asrOfMetric_def, @asrOfCoarse_rel_iff Y (CoarseSpace.ofPseudoMetricSpace Y)]
    refine ⟨Prod.map f f '' E,
      @CoarseSpace.IsBornologous.image_isControlled X Y (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace Y) f hf E hE, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩; rcases hAB_sub ha with ⟨b, hb, hba⟩
      exact ⟨f b, mem_image_of_mem f hb, (b, a), hba, rfl⟩
    · rintro _ ⟨b, hb, rfl⟩; rcases hBA_sub hb with ⟨a, ha, hab⟩
      exact ⟨f a, mem_image_of_mem f ha, (a, b), hab, rfl⟩

private lemma forall_asrOfMetric_rel_image_self_iff_isCoarselyClose [PseudoMetricSpace X]
    {h : X → X} :
    (∀ A : Set X, (asrOfMetric X).Rel (h '' A) A) ↔
      @CoarseSpace.IsCoarselyClose X X (CoarseSpace.ofPseudoMetricSpace X) h id := by
  rw [CoarseSpace.isCoarselyClose_ofPseudoMetricSpace_iff]
  refine ⟨fun hrel ↦ ?_, fun ⟨C, hC₀, hC⟩ A ↦ ?_⟩
  · classical
    by_contra! hunb
    choose u hu_gt using fun n : ℕ ↦ hunb n (Nat.cast_nonneg n)
    have hI : ∀ I : Set ℕ, Metric.hausdorffEDist ((h ∘ u) '' I) (u '' I) < ⊤ := fun I ↦ by
      simpa only [image_comp] using asrOfMetric_rel_iff_hausdorffEDist_lt_top.mp (hrel (u '' I))
    obtain ⟨R, _, hR⟩ := exists_dist_le_of_forall_hausdorffEDist_lt_top hI
    have hR_ceil : dist (h (u ⌈R⌉₊)) (u ⌈R⌉₊) ≤ R := hR ⌈R⌉₊
    have hu_ceil : (⌈R⌉₊ : ℝ) < dist (h (u ⌈R⌉₊)) (u ⌈R⌉₊) := hu_gt ⌈R⌉₊
    linarith [Nat.le_ceil R]
  · rw [asrOfMetric_def, @asrOfCoarse_rel_iff X (CoarseSpace.ofPseudoMetricSpace X)]
    refine ⟨{p : X × X | dist p.1 p.2 ≤ C},
      CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr ⟨C, hC₀, fun _ hp ↦ hp⟩, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩; refine ⟨a, ha, ?_⟩
      change dist a (h a) ≤ C; rw [dist_comm]; exact hC a
    · intro a ha; exact ⟨h a, mem_image_of_mem h ha, hC a⟩

/-- Between pseudometric spaces, `IsASRMap (asrOfMetric X) (asrOfMetric Y) f` coincides with
`CoarseSpace.IsCoarseMap f` for the induced metric coarse structures. -/
theorem isASRMap_asrOfMetric_iff_isCoarseMap [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} :
    IsASRMap (asrOfMetric X) (asrOfMetric Y) f ↔
      @CoarseSpace.IsCoarseMap X Y (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace Y) f := by
  rw [isASRMap_def, @CoarseSpace.isCoarseMap_iff X Y (CoarseSpace.ofPseudoMetricSpace X)
    (CoarseSpace.ofPseudoMetricSpace Y), forall_asrOfMetric_rel_image_iff_isBornologous,
    CoarseSpace.isCoarselyProper_ofPseudoMetricSpace_iff, and_comm]
  simp_rw [isASRBounded_asrOfMetric_iff]

/-- Between pseudometric spaces, `IsAsymptoticEquiv (asrOfMetric X) (asrOfMetric Y) f` coincides
with `CoarseSpace.IsCoarseEquiv f` for the induced metric coarse structures. -/
theorem isAsymptoticEquiv_asrOfMetric_iff_isCoarseEquiv [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} :
    IsAsymptoticEquiv (asrOfMetric X) (asrOfMetric Y) f ↔
      @CoarseSpace.IsCoarseEquiv X Y (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace Y) f := by
  refine ⟨fun ⟨hfm, g, hgm, hgf, hfg⟩ ↦ ?_, fun hf ↦ ?_⟩
  · refine (@CoarseSpace.isCoarseEquiv_iff X Y (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace Y) f).mpr
      ⟨((@CoarseSpace.isCoarseMap_iff X Y (CoarseSpace.ofPseudoMetricSpace X)
          (CoarseSpace.ofPseudoMetricSpace Y) f).mp
          (isASRMap_asrOfMetric_iff_isCoarseMap.mp hfm)).1,
        g, ((@CoarseSpace.isCoarseMap_iff Y X (CoarseSpace.ofPseudoMetricSpace Y)
          (CoarseSpace.ofPseudoMetricSpace X) g).mp
          (isASRMap_asrOfMetric_iff_isCoarseMap.mp hgm)).1,
        forall_asrOfMetric_rel_image_self_iff_isCoarselyClose.mp hgf,
        forall_asrOfMetric_rel_image_self_iff_isCoarselyClose.mp hfg⟩
  · obtain ⟨g, hg_eq, hgf, hfg⟩ :=
      @CoarseSpace.IsCoarseEquiv.exists_isCoarseEquiv X Y (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace Y) f hf
    exact ⟨isASRMap_asrOfMetric_iff_isCoarseMap.mpr
        (@CoarseSpace.IsCoarseEquiv.isCoarseMap X Y (CoarseSpace.ofPseudoMetricSpace X)
          (CoarseSpace.ofPseudoMetricSpace Y) f hf),
      g, isASRMap_asrOfMetric_iff_isCoarseMap.mpr
        (@CoarseSpace.IsCoarseEquiv.isCoarseMap Y X (CoarseSpace.ofPseudoMetricSpace Y)
          (CoarseSpace.ofPseudoMetricSpace X) g hg_eq),
      forall_asrOfMetric_rel_image_self_iff_isCoarselyClose.mpr hgf,
      forall_asrOfMetric_rel_image_self_iff_isCoarselyClose.mpr hfg⟩

end MorphismsAndEquivalences

section CoversAndAsymptoticDimension

variable {X : Type*}

/-- A family `𝒰 : Set (Set X)` is a **cover** of `X` if `⋃₀ 𝒰 = Set.univ`. -/
@[expose] def IsCover (𝒰 : Set (Set X)) : Prop := ⋃₀ 𝒰 = Set.univ
theorem isCover_def (𝒰 : Set (Set X)) : IsCover 𝒰 ↔ ⋃₀ 𝒰 = Set.univ := Iff.rfl
@[simp, grind =] theorem isCover_iff {𝒰 : Set (Set X)} : IsCover 𝒰 ↔ ⋃₀ 𝒰 = Set.univ := Iff.rfl
/-- Pointwise characterization of `IsCover`. -/
theorem isCover_iff_forall_mem {𝒰 : Set (Set X)} : IsCover 𝒰 ↔ ∀ x : X, ∃ U ∈ 𝒰, x ∈ U := by
  simp only [isCover_iff, eq_univ_iff_forall, mem_sUnion]

/-- A family `𝒰` **refines** `𝒱` if every `U ∈ 𝒰` is contained in some `V ∈ 𝒱`. -/
@[expose] def Refines (𝒰 𝒱 : Set (Set X)) : Prop := ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, U ⊆ V
theorem refines_def (𝒰 𝒱 : Set (Set X)) : Refines 𝒰 𝒱 ↔ ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, U ⊆ V := Iff.rfl
@[simp, grind =] theorem refines_iff {𝒰 𝒱 : Set (Set X)} :
    Refines 𝒰 𝒱 ↔ ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, U ⊆ V := Iff.rfl
/-- Reflexivity of cover refinement. -/
@[refl] theorem Refines.refl (𝒰 : Set (Set X)) : Refines 𝒰 𝒰 := fun U hU ↦ ⟨U, hU, Subset.rfl⟩
/-- Transitivity of cover refinement. -/
@[trans] theorem Refines.trans {𝒰 𝒱 𝒲 : Set (Set X)} (h₁ : Refines 𝒰 𝒱) (h₂ : Refines 𝒱 𝒲) :
    Refines 𝒰 𝒲 := fun U hU ↦
  let ⟨V, hV, hUV⟩ := h₁ U hU; let ⟨W, hW, hVW⟩ := h₂ V hV; ⟨W, hW, hUV.trans hVW⟩
/-- If a cover `𝒰` refines `𝒱`, then `𝒱` also covers `X`. -/
theorem Refines.isCover {𝒰 𝒱 : Set (Set X)} (h : Refines 𝒰 𝒱) (h𝒰 : IsCover 𝒰) :
    IsCover 𝒱 := by
  rw [isCover_iff_forall_mem] at h𝒰 ⊢
  intro x; obtain ⟨U, hU, hx⟩ := h𝒰 x; obtain ⟨V, hV, hUV⟩ := h U hU; exact ⟨V, hV, hUV hx⟩

/-- A family `𝒰` has **multiplicity at most `m`** if `{U ∈ 𝒰 | x ∈ U}.encard ≤ m` for all `x`. -/
@[expose] def HasMultiplicityLE (m : ℕ) (𝒰 : Set (Set X)) : Prop :=
  ∀ x : X, {U ∈ 𝒰 | x ∈ U}.encard ≤ m
theorem hasMultiplicityLE_def (m : ℕ) (𝒰 : Set (Set X)) :
    HasMultiplicityLE m 𝒰 ↔ ∀ x : X, {U ∈ 𝒰 | x ∈ U}.encard ≤ m := Iff.rfl
@[simp, grind =] theorem hasMultiplicityLE_iff {m : ℕ} {𝒰 : Set (Set X)} :
    HasMultiplicityLE m 𝒰 ↔ ∀ x : X, {U ∈ 𝒰 | x ∈ U}.encard ≤ m := Iff.rfl
/-- Equivalence between `HasMultiplicityLE m 𝒰` and finiteness plus `Set.ncard ≤ m` pointwise. -/
theorem hasMultiplicityLE_iff_finite_ncard_le {m : ℕ} {𝒰 : Set (Set X)} :
    HasMultiplicityLE m 𝒰 ↔
      ∀ x : X, {U ∈ 𝒰 | x ∈ U}.Finite ∧ {U ∈ 𝒰 | x ∈ U}.ncard ≤ m := by
  simp_rw [hasMultiplicityLE_def, Set.encard_le_coe_iff_finite_ncard_le]
/-- Monotonicity of `HasMultiplicityLE` in `m`. -/
theorem HasMultiplicityLE.mono_nat {m₁ m₂ : ℕ} {𝒰 : Set (Set X)}
    (h : HasMultiplicityLE m₁ 𝒰) (hm : m₁ ≤ m₂) : HasMultiplicityLE m₂ 𝒰 :=
  fun x ↦ (h x).trans (Nat.cast_le.mpr hm)

/-- An AS.R space `(X, Λ)` has **asymptotic dimension at most `n`** if every uniformly bounded
cover refines a uniformly bounded cover of multiplicity at most `n + 1`. -/
@[expose] def HasASRAsymptoticDimLE (Λ : AsymptoticResemblance X) (n : ℕ) : Prop :=
  ∀ ⦃𝒰 : Set (Set X)⦄, IsCover 𝒰 → IsASRUniformlyBounded Λ 𝒰 →
    ∃ 𝒱 : Set (Set X),
      IsCover 𝒱 ∧ IsASRUniformlyBounded Λ 𝒱 ∧ Refines 𝒰 𝒱 ∧ HasMultiplicityLE (n + 1) 𝒱
theorem hasASRAsymptoticDimLE_def (Λ : AsymptoticResemblance X) (n : ℕ) :
    HasASRAsymptoticDimLE Λ n ↔ ∀ ⦃𝒰 : Set (Set X)⦄, IsCover 𝒰 → IsASRUniformlyBounded Λ 𝒰 →
      ∃ 𝒱 : Set (Set X),
        IsCover 𝒱 ∧ IsASRUniformlyBounded Λ 𝒱 ∧ Refines 𝒰 𝒱 ∧ HasMultiplicityLE (n + 1) 𝒱 :=
  Iff.rfl
@[simp, grind =] theorem hasASRAsymptoticDimLE_iff {Λ : AsymptoticResemblance X} {n : ℕ} :
    HasASRAsymptoticDimLE Λ n ↔ ∀ ⦃𝒰 : Set (Set X)⦄, IsCover 𝒰 → IsASRUniformlyBounded Λ 𝒰 →
      ∃ 𝒱 : Set (Set X),
        IsCover 𝒱 ∧ IsASRUniformlyBounded Λ 𝒱 ∧ Refines 𝒰 𝒱 ∧ HasMultiplicityLE (n + 1) 𝒱 :=
  Iff.rfl
/-- Monotonicity of `HasASRAsymptoticDimLE` in `n`. -/
theorem HasASRAsymptoticDimLE.mono_nat {Λ : AsymptoticResemblance X} {m n : ℕ}
    (h : HasASRAsymptoticDimLE Λ m) (hmn : m ≤ n) : HasASRAsymptoticDimLE Λ n :=
  fun _ hcov hub ↦
    let ⟨𝒱, h𝒱cov, h𝒱ub, href, hmult⟩ := h hcov hub
    ⟨𝒱, h𝒱cov, h𝒱ub, href, hmult.mono_nat (Nat.add_le_add_right hmn 1)⟩

/-- The `WithTop ℕ`-valued **asymptotic dimension** of an AS.R space `(X, Λ)`. -/
@[expose] noncomputable def asrAsymptoticDim (Λ : AsymptoticResemblance X) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | HasASRAsymptoticDimLE Λ n})
theorem asrAsymptoticDim_def (Λ : AsymptoticResemblance X) :
    asrAsymptoticDim Λ =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | HasASRAsymptoticDimLE Λ n}) := rfl
/-- Galois characterization: `asrAsymptoticDim Λ ≤ n` iff `HasASRAsymptoticDimLE Λ n`. -/
theorem asrAsymptoticDim_le_natCast_iff {Λ : AsymptoticResemblance X} {n : ℕ} :
    asrAsymptoticDim Λ ≤ (n : WithTop ℕ) ↔ HasASRAsymptoticDimLE Λ n := by
  refine ⟨fun hle ↦ ?_, fun hn ↦ sInf_le ⟨n, hn, rfl⟩⟩
  by_contra hnot
  have hge : ((n + 1 : ℕ) : WithTop ℕ) ≤ asrAsymptoticDim Λ := le_sInf <| by
    rintro _ ⟨m, hm, rfl⟩
    exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (lt_of_not_ge fun hmn ↦ hnot (hm.mono_nat hmn)))
  exact Nat.not_succ_le_self n (WithTop.coe_le_coe.mp (hge.trans hle))

/-- Cover-refinement asymptotic dimension predicate `asdim(X) ≤ n` for a pseudometric space `X`. -/
@[expose] def HasMetricCoverAsymptoticDimLE (X : Type*) [PseudoMetricSpace X] (n : ℕ) : Prop :=
  ∀ ⦃𝒰 : Set (Set X)⦄,
    IsCover 𝒰 → (∃ r > (0 : ℝ), ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ r) →
      ∃ 𝒱 : Set (Set X),
        IsCover 𝒱 ∧ (∃ R > (0 : ℝ), ∀ V ∈ 𝒱, ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ R) ∧
          Refines 𝒰 𝒱 ∧ HasMultiplicityLE (n + 1) 𝒱
theorem hasMetricCoverAsymptoticDimLE_def (X : Type*) [PseudoMetricSpace X] (n : ℕ) :
    HasMetricCoverAsymptoticDimLE X n ↔ ∀ ⦃𝒰 : Set (Set X)⦄,
      IsCover 𝒰 → (∃ r > (0 : ℝ), ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ r) →
        ∃ 𝒱 : Set (Set X), IsCover 𝒱 ∧ (∃ R > (0 : ℝ), ∀ V ∈ 𝒱, ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ R) ∧
          Refines 𝒰 𝒱 ∧ HasMultiplicityLE (n + 1) 𝒱 := Iff.rfl
@[simp, grind =] theorem hasMetricCoverAsymptoticDimLE_iff [PseudoMetricSpace X] {n : ℕ} :
    HasMetricCoverAsymptoticDimLE X n ↔ ∀ ⦃𝒰 : Set (Set X)⦄,
      IsCover 𝒰 → (∃ r > (0 : ℝ), ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ r) →
        ∃ 𝒱 : Set (Set X), IsCover 𝒱 ∧ (∃ R > (0 : ℝ), ∀ V ∈ 𝒱, ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ R) ∧
          Refines 𝒰 𝒱 ∧ HasMultiplicityLE (n + 1) 𝒱 := Iff.rfl
/-- On any pseudometric space, `HasASRAsymptoticDimLE (asrOfMetric X) n` coincides with
`HasMetricCoverAsymptoticDimLE X n`. -/
theorem hasASRAsymptoticDimLE_asrOfMetric_iff [PseudoMetricSpace X] {n : ℕ} :
    HasASRAsymptoticDimLE (asrOfMetric X) n ↔ HasMetricCoverAsymptoticDimLE X n := by
  simp_rw [hasASRAsymptoticDimLE_def, hasMetricCoverAsymptoticDimLE_def,
    isASRUniformlyBounded_asrOfMetric_iff]

end CoversAndAsymptoticDimension

end Papers.arxiv_2301_09092
