module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Richard Guo, Qingyuan Zhao, "Confounder
   selection via iterative graph expansion", arXiv:2309.06053, https://arxiv.org/abs/2309.06053,
   DOI: https://doi.org/10.1214/25-aos2577. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.Graphoid
public import PaperLib.Statistics.Causal.LatentProjection
public import Papers.arxiv_2309_06053.Defs
public import Papers.arxiv_2309_06053.AdjustmentSet
public import Papers.arxiv_2309_06053.Preservation

/-!
# Graphoid-like Properties of Confounding-Arc and Confounding-Path Separations

This module formalizes Appendix C (`Definition 8` and `Theorem 5`) of `arXiv:2309.06053`
(*Confounder selection via iterative graph expansion* by F. Richard Guo and Qingyuan Zhao) on
`Statistics.DirectedMixedGraph V` under standard Lean axioms.

## Main declarations

- **Disjoint graphoid axioms (`Definition 8`)**:
  `IsDisjointSemiGraphoid`, `IsDisjointGraphoid`, `IsDisjointCompositionalGraphoid`, their
  `_def` / `_iff` characterizations and axiom accessors, and bridges
  `isDisjointSemiGraphoid_of_isSemiGraphoid`, `isDisjointGraphoid_of_isGraphoid`, and
  `isDisjointCompositionalGraphoid_of_isCompositionalGraphoid` from `ProbabilityTheory`.
- **Positive axioms for confounding separations (`Theorem 5`)**:
  triviality, symmetry, decomposition, weak union, and composition for both `SetConfArcSep G` and
  `SetConfPathSep G`, bundled in `thm5_setConfArcSep_disjoint_axioms`,
  `thm5_setConfPathSep_disjoint_axioms`, and `thm5_graphoid_positive`.
- **Failure of contraction and intersection (`Theorem 5`)**:
  explicit refutations on `Statistics.DirectedMixedGraph.forkDAGFinThree` ($0 \leftarrow 2 \to 1$)
  showing that both `SetConfPathSep` and `SetConfArcSep` violate contraction and intersection
  (hence both disjoint and unrestricted semi-graphoid and graphoid axioms), along with existential
  ADMG witnesses `exists_admg_not_isDisjointSemiGraphoid_and_not_isDisjointGraphoid_setConfArcSep`
  and `exists_admg_not_isDisjointSemiGraphoid_and_not_isDisjointGraphoid_setConfPathSep`.
-/

public section

namespace Papers.arxiv_2309_06053

open Statistics Statistics.DirectedMixedGraph Relation Set

/-! ### Disjoint graphoid calculi and bridges from `ProbabilityTheory` -/

section DisjointGraphoids
variable {V : Type*}

/-- Disjoint semi-graphoid axioms for a ternary separation relation on `Set V`: triviality,
symmetry, decomposition, weak union, and contraction restricted to pairwise disjoint vertex
sets. -/
def IsDisjointSemiGraphoid (I : Set V → Set V → Set V → Prop) : Prop :=
  (∀ ⦃A C : Set V⦄, Disjoint A C → I A ∅ C) ∧
  (∀ ⦃A B C : Set V⦄, Disjoint A B → Disjoint A C → Disjoint B C → I A B C → I B A C) ∧
  (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
    Disjoint B C → Disjoint B D → Disjoint C D →
    I A (B ∪ C) D → I A B D ∧ I A C D) ∧
  (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
    Disjoint B C → Disjoint B D → Disjoint C D →
    I A (B ∪ C) D → I A B (C ∪ D)) ∧
  (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
    Disjoint B C → Disjoint B D → Disjoint C D →
    I A C D → I A B (C ∪ D) → I A (B ∪ C) D)

lemma isDisjointSemiGraphoid_def (I : Set V → Set V → Set V → Prop) :
    IsDisjointSemiGraphoid I =
      ((∀ ⦃A C : Set V⦄, Disjoint A C → I A ∅ C) ∧
      (∀ ⦃A B C : Set V⦄, Disjoint A B → Disjoint A C → Disjoint B C → I A B C → I B A C) ∧
      (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        I A (B ∪ C) D → I A B D ∧ I A C D) ∧
      (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        I A (B ∪ C) D → I A B (C ∪ D)) ∧
      (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        I A C D → I A B (C ∪ D) → I A (B ∪ C) D)) := by rfl

@[simp, grind =] theorem isDisjointSemiGraphoid_iff {I : Set V → Set V → Set V → Prop} :
    IsDisjointSemiGraphoid I ↔
      (∀ ⦃A C : Set V⦄, Disjoint A C → I A ∅ C) ∧
      (∀ ⦃A B C : Set V⦄, Disjoint A B → Disjoint A C → Disjoint B C → I A B C → I B A C) ∧
      (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        I A (B ∪ C) D → I A B D ∧ I A C D) ∧
      (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        I A (B ∪ C) D → I A B (C ∪ D)) ∧
      (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        I A C D → I A B (C ∪ D) → I A (B ∪ C) D) := by rfl

/-- A disjoint semi-graphoid on `V` satisfying intersection for pairwise disjoint sets. -/
def IsDisjointGraphoid (I : Set V → Set V → Set V → Prop) : Prop :=
  IsDisjointSemiGraphoid I ∧
    ∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D →
      I A B (C ∪ D) → I A C (B ∪ D) → I A (B ∪ C) D

lemma isDisjointGraphoid_def (I : Set V → Set V → Set V → Prop) :
    IsDisjointGraphoid I = (IsDisjointSemiGraphoid I ∧
      ∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        I A B (C ∪ D) → I A C (B ∪ D) → I A (B ∪ C) D) := by rfl

@[simp, grind =] theorem isDisjointGraphoid_iff {I : Set V → Set V → Set V → Prop} :
    IsDisjointGraphoid I ↔ IsDisjointSemiGraphoid I ∧
      ∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        I A B (C ∪ D) → I A C (B ∪ D) → I A (B ∪ C) D := by rfl

/-- A disjoint graphoid on `V` satisfying composition for pairwise disjoint sets. -/
def IsDisjointCompositionalGraphoid (I : Set V → Set V → Set V → Prop) : Prop :=
  IsDisjointGraphoid I ∧
    ∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D →
      I A B D → I A C D → I A (B ∪ C) D

lemma isDisjointCompositionalGraphoid_def (I : Set V → Set V → Set V → Prop) :
    IsDisjointCompositionalGraphoid I = (IsDisjointGraphoid I ∧
      ∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        I A B D → I A C D → I A (B ∪ C) D) := by rfl

@[simp, grind =] theorem isDisjointCompositionalGraphoid_iff
    {I : Set V → Set V → Set V → Prop} :
    IsDisjointCompositionalGraphoid I ↔ IsDisjointGraphoid I ∧
      ∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        I A B D → I A C D → I A (B ∪ C) D := by rfl

section DisjointGraphoidAPI
variable {I : Set V → Set V → Set V → Prop}

theorem IsDisjointSemiGraphoid.trivial (hI : IsDisjointSemiGraphoid I) {A C : Set V}
    (hAC : Disjoint A C) : I A ∅ C :=
  (isDisjointSemiGraphoid_iff.mp hI).1 hAC

theorem IsDisjointSemiGraphoid.symm (hI : IsDisjointSemiGraphoid I) {A B C : Set V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (h : I A B C) :
    I B A C :=
  (isDisjointSemiGraphoid_iff.mp hI).2.1 hAB hAC hBC h

theorem IsDisjointSemiGraphoid.decomp (hI : IsDisjointSemiGraphoid I) {A B C D : Set V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (h : I A (B ∪ C) D) : I A B D ∧ I A C D :=
  (isDisjointSemiGraphoid_iff.mp hI).2.2.1 hAB hAC hAD hBC hBD hCD h

theorem IsDisjointSemiGraphoid.weak_union (hI : IsDisjointSemiGraphoid I) {A B C D : Set V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (h : I A (B ∪ C) D) : I A B (C ∪ D) :=
  (isDisjointSemiGraphoid_iff.mp hI).2.2.2.1 hAB hAC hAD hBC hBD hCD h

theorem IsDisjointSemiGraphoid.contraction (hI : IsDisjointSemiGraphoid I) {A B C D : Set V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (h₁ : I A C D) (h₂ : I A B (C ∪ D)) : I A (B ∪ C) D :=
  (isDisjointSemiGraphoid_iff.mp hI).2.2.2.2 hAB hAC hAD hBC hBD hCD h₁ h₂

theorem IsDisjointGraphoid.isDisjointSemiGraphoid (hI : IsDisjointGraphoid I) :
    IsDisjointSemiGraphoid I :=
  (isDisjointGraphoid_iff.mp hI).1

theorem IsDisjointGraphoid.intersection (hI : IsDisjointGraphoid I) {A B C D : Set V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (h₁ : I A B (C ∪ D)) (h₂ : I A C (B ∪ D)) : I A (B ∪ C) D :=
  (isDisjointGraphoid_iff.mp hI).2 hAB hAC hAD hBC hBD hCD h₁ h₂

theorem IsDisjointCompositionalGraphoid.isDisjointGraphoid
    (hI : IsDisjointCompositionalGraphoid I) : IsDisjointGraphoid I :=
  (isDisjointCompositionalGraphoid_iff.mp hI).1

theorem IsDisjointCompositionalGraphoid.isDisjointSemiGraphoid
    (hI : IsDisjointCompositionalGraphoid I) : IsDisjointSemiGraphoid I :=
  hI.isDisjointGraphoid.isDisjointSemiGraphoid

theorem IsDisjointCompositionalGraphoid.composition
    (hI : IsDisjointCompositionalGraphoid I) {A B C D : Set V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (h₁ : I A B D) (h₂ : I A C D) : I A (B ∪ C) D :=
  (isDisjointCompositionalGraphoid_iff.mp hI).2 hAB hAC hAD hBC hBD hCD h₁ h₂

end DisjointGraphoidAPI

/-- Every `ProbabilityTheory.IsSemiGraphoid` restricts to a disjoint semi-graphoid. -/
theorem isDisjointSemiGraphoid_of_isSemiGraphoid {I : Set V → Set V → Set V → Prop}
    (hI : ProbabilityTheory.IsSemiGraphoid I) : IsDisjointSemiGraphoid I := by
  rw [isDisjointSemiGraphoid_iff]
  refine ⟨fun _ _ _ ↦ hI.trivial_right _ _, fun _ _ _ _ _ _ h ↦ hI.symm h, ?_, ?_, ?_⟩
  · intro A B C D _ _ _ _ _ _ h
    exact ⟨hI.decomp h, hI.decomp (Set.union_comm B C ▸ h)⟩
  · intro A B C D _ _ _ _ _ _ h
    exact Set.union_comm D C ▸ hI.weak_union h
  · intro A B C D _ _ _ _ _ _ h₁ h₂
    exact Set.union_comm C B ▸ hI.contraction h₁ h₂

/-- Every `ProbabilityTheory.IsGraphoid` restricts to a disjoint graphoid. -/
theorem isDisjointGraphoid_of_isGraphoid {I : Set V → Set V → Set V → Prop}
    (hI : ProbabilityTheory.IsGraphoid I) : IsDisjointGraphoid I := by
  rw [isDisjointGraphoid_iff]
  refine ⟨isDisjointSemiGraphoid_of_isSemiGraphoid hI.isSemiGraphoid, ?_⟩
  intro A B C D _ _ _ hBC _ _ h₁ h₂
  exact hI.intersection hBC (Set.union_comm D C ▸ h₁) (Set.union_comm D B ▸ h₂)

/-- Every `ProbabilityTheory.IsCompositionalGraphoid` restricts to a disjoint compositional
graphoid. -/
theorem isDisjointCompositionalGraphoid_of_isCompositionalGraphoid
    {I : Set V → Set V → Set V → Prop} (hI : ProbabilityTheory.IsCompositionalGraphoid I) :
    IsDisjointCompositionalGraphoid I := by
  rw [isDisjointCompositionalGraphoid_iff]
  exact ⟨isDisjointGraphoid_of_isGraphoid hI.isGraphoid,
    fun _ _ _ _ _ _ _ _ _ _ h₁ h₂ ↦ hI.composition h₁ h₂⟩

end DisjointGraphoids

/-! ### Positive graphoid properties for `SetConfArcSep` and `SetConfPathSep` -/

section PositiveGraphoidProperties
variable {V : Type*}

theorem setConfArcSep_iff_not_exists {G : DirectedMixedGraph V} {A B C : Set V} :
    SetConfArcSep G A B C ↔ ¬ ∃ a ∈ A, ∃ b ∈ B, HasConfArcConn G a b C := by
  rw [setConfArcSep_iff]
  push Not
  rfl

theorem setConfPathSep_iff_not_exists {G : DirectedMixedGraph V} {A B C : Set V} :
    SetConfPathSep G A B C ↔ ¬ ∃ a ∈ A, ∃ b ∈ B, HasConfPathConn G a b C := by
  rw [setConfPathSep_iff]
  push Not
  rfl

/-- Triviality for confounding-arc separation: `A` is separated from `∅` given any `C`. -/
theorem setConfArcSep_empty_right (G : DirectedMixedGraph V) (A C : Set V) :
    SetConfArcSep G A ∅ C := by
  rw [setConfArcSep_iff]
  intro _ _ _ hb
  exact hb.elim

/-- Decomposition for confounding-arc separation. -/
theorem SetConfArcSep.decomp {G : DirectedMixedGraph V} {A B C D : Set V}
    (h : SetConfArcSep G A (B ∪ C) D) :
    SetConfArcSep G A B D ∧ SetConfArcSep G A C D := by
  rw [setConfArcSep_iff] at h
  exact ⟨setConfArcSep_iff.mpr fun a ha b hb ↦ h a ha b (Or.inl hb),
    setConfArcSep_iff.mpr fun a ha c hc ↦ h a ha c (Or.inr hc)⟩

/-- Weak union for confounding-arc separation via monotonicity of confounding arcs. -/
theorem SetConfArcSep.weak_union {G : DirectedMixedGraph V} {A B C D : Set V}
    (h : SetConfArcSep G A (B ∪ C) D) : SetConfArcSep G A B (C ∪ D) :=
  h.decomp.1.mono_right subset_union_right

/-- Composition for confounding-arc separation. -/
theorem SetConfArcSep.composition {G : DirectedMixedGraph V} {A B C D : Set V}
    (h₁ : SetConfArcSep G A B D) (h₂ : SetConfArcSep G A C D) :
    SetConfArcSep G A (B ∪ C) D := by
  rw [setConfArcSep_iff] at h₁ h₂ ⊢
  intro a ha x hx
  exact hx.elim (h₁ a ha x) (h₂ a ha x)

/-- Triviality for confounding-path separation: `A` is separated from `∅` given any `C`. -/
theorem setConfPathSep_empty_right (G : DirectedMixedGraph V) (A C : Set V) :
    SetConfPathSep G A ∅ C := by
  rw [setConfPathSep_iff]
  intro _ _ _ hb
  exact hb.elim

/-- Decomposition for confounding-path separation. -/
theorem SetConfPathSep.decomp {G : DirectedMixedGraph V} {A B C D : Set V}
    (h : SetConfPathSep G A (B ∪ C) D) :
    SetConfPathSep G A B D ∧ SetConfPathSep G A C D := by
  rw [setConfPathSep_iff] at h
  exact ⟨setConfPathSep_iff.mpr fun a ha b hb ↦ h a ha b (Or.inl hb),
    setConfPathSep_iff.mpr fun a ha c hc ↦ h a ha c (Or.inr hc)⟩

/-- Composition for confounding-path separation. -/
theorem SetConfPathSep.composition {G : DirectedMixedGraph V} {A B C D : Set V}
    (h₁ : SetConfPathSep G A B D) (h₂ : SetConfPathSep G A C D) :
    SetConfPathSep G A (B ∪ C) D := by
  rw [setConfPathSep_iff] at h₁ h₂ ⊢
  intro a ha x hx
  exact hx.elim (h₁ a ha x) (h₂ a ha x)

private lemma heads_of_isBidirected_pos {W : Type*} {H : DirectedMixedGraph W} {a b : W}
    {p : H.Walk a b} (hl : 0 < p.length) (hbi : p.IsBidirected) :
    p.hasInitHead = true ∧ p.hasTermHead = true ∧ p.nonColliders = [] := by
  induction p with
  | nil => simp at hl
  | cons s₁ q ih =>
    obtain ⟨hs₁, hq⟩ := Walk.isBidirected_cons.mp hbi
    obtain ⟨hi₁, ht₁⟩ := Step.isBidir_iff_hasInitHead_and_hasTermHead.mp hs₁
    cases q with
    | nil => exact ⟨by simpa using hi₁, by simpa using ht₁, Walk.nonColliders_cons_nil s₁⟩
    | cons s₂ r =>
      obtain ⟨hi₂, ht_q, hnc_q⟩ := ih (by simp) hq
      rw [Walk.hasInitHead_cons] at hi₂
      refine ⟨by simpa using hi₁, by simpa using ht_q, ?_⟩
      rw [Walk.nonColliders_cons_cons, ht₁, hi₂]
      simpa using hnc_q

private lemma exists_first_pred_interior_split {W : Type*} {H : DirectedMixedGraph W}
    {u w : W} (P : W → Prop) {p : H.Walk u w} (hp : ∃ v ∈ p.interiorSupport, P v) :
    ∃ (v : W) (p₁ : H.Walk u v) (p₂ : H.Walk v w),
      v ∈ p.interiorSupport ∧ P v ∧ 0 < p₁.length ∧ 0 < p₂.length ∧
        p = p₁.append p₂ ∧ ∀ z ∈ p₁.interiorSupport, ¬ P z := by
  classical
  induction p with
  | nil => simp at hp
  | @cons _ m _ s₁ q ih =>
    cases q with
    | nil => simp at hp
    | cons s₂ r =>
      by_cases hPm : P m
      · exact ⟨m, Walk.single s₁, .cons s₂ r, by simp, hPm, by simp, by simp, by simp, by simp⟩
      · obtain ⟨v, hv_int, hvP⟩ := hp
        rw [Walk.interiorSupport_cons_cons, List.mem_cons] at hv_int
        have hv_q : ∃ v ∈ (Walk.cons s₂ r).interiorSupport, P v :=
          ⟨v, hv_int.resolve_left fun h ↦ hPm (h ▸ hvP), hvP⟩
        obtain ⟨c, q₁, p₂, hc_int, hcP, hq₁, hp₂, hq_eq, hq₁_avoid⟩ := ih hv_q
        refine ⟨c, .cons s₁ q₁, p₂, ?_, hcP, by simp, hp₂, by simp [hq_eq], ?_⟩
        · rw [Walk.interiorSupport_cons_cons]
          exact List.mem_cons_of_mem _ hc_int
        · intro z hz
          rw [Walk.interiorSupport_cons_of_length_pos s₁ hq₁, List.mem_cons] at hz
          exact hz.elim (fun h ↦ h ▸ hPm) (hq₁_avoid z)

private lemma hasConfPathConn_of_isBidirected_interior_subset {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {V₀ D : Set V} (hDV₀ : D ⊆ V₀) {u v : V₀}
    {p : (G.latentProjection V₀).Walk u v} (hl : 0 < p.length) (hbi : p.IsBidirected)
    (hp : p.IsPath) (hint : ∀ z ∈ p.interiorSupport, z.1 ∈ D) :
    HasConfPathConn G u.1 v.1 D := by
  obtain ⟨hi, ht, hnc⟩ := heads_of_isBidirected_pos hl hbi
  refine (thm2_preserve_confPath hG u.2 v.2 hDV₀).mpr ?_
  rw [hasConfPathConn_iff]
  refine ⟨p, mem_unblockedConfoundingPaths_iff.mpr
    ⟨mem_confoundingPaths_iff.mpr ⟨hl, hp, hi, ht⟩, ?_⟩⟩
  rw [Walk.isAncestrallyUnblocked_iff]
  refine ⟨by simp [hnc], fun z hz ↦ ?_⟩
  exact (G.latentProjection V₀).subset_ancestorSet {x : V₀ | x.1 ∈ D}
    (hint z (Walk.mem_interiorSupport_iff.mpr (.inl hz)))

/-- Weak union for confounding-path separation on any ADMG `G`:
if `SetConfPathSep G A (B ∪ C) D`, then `SetConfPathSep G A B (C ∪ D)`. -/
theorem SetConfPathSep.weak_union {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B C D : Set V}
    (h : SetConfPathSep G A (B ∪ C) D) : SetConfPathSep G A B (C ∪ D) := by
  classical
  rw [setConfPathSep_iff] at h ⊢
  intro a ha b hb hconn
  let V₀ : Set V := ({a, b} : Set V) ∪ (C ∪ D)
  have haV₀ : a ∈ V₀ := Or.inl (Or.inl rfl)
  have hbV₀ : b ∈ V₀ := Or.inl (Or.inr rfl)
  have hDV₀ : D ⊆ V₀ := subset_union_right.trans subset_union_right
  obtain ⟨p, hl, hp, hbi⟩ :=
    hasBidirectedPath_iff.mp ((cor2_confPath_iff_hasBidirectedPath hG).mp hconn)
  have hp_int_CD : ∀ z ∈ p.interiorSupport, z.1 ∈ C ∪ D := by
    intro z hz
    have hp_nodup := Walk.isPath_iff.mp hp
    rw [Walk.support_eq_cons_interiorSupport_concat hl] at hp_nodup
    simp only [List.nodup_cons, List.mem_append, List.mem_singleton, not_or,
      List.nodup_append] at hp_nodup
    have hza : z ≠ ⟨a, haV₀⟩ := fun heq ↦ hp_nodup.1.1 (heq ▸ hz)
    have hzb : z ≠ ⟨b, hbV₀⟩ := fun heq ↦ hp_nodup.2.2.2 z hz ⟨b, hbV₀⟩ rfl heq
    rcases z.2 with (h_eq | h_eq) | hCD
    · exact (hza (Subtype.ext h_eq)).elim
    · exact (hzb (Subtype.ext h_eq)).elim
    · exact hCD
  by_cases hD : ∀ z ∈ p.interiorSupport, z.1 ∈ D
  · exact h a ha b (Or.inl hb)
      (hasConfPathConn_of_isBidirected_interior_subset hG hDV₀ hl hbi hp hD)
  · push Not at hD
    obtain ⟨z₀, hz₀, hz₀_notD⟩ := hD
    have hz₀_C : z₀.1 ∈ C := (hp_int_CD z₀ hz₀).resolve_right hz₀_notD
    obtain ⟨c, p₁, p₂, hc_int, hcC, hp₁_pos, _, rfl, hp₁_avoid⟩ :=
      exists_first_pred_interior_split (fun x : V₀ ↦ x.1 ∈ C) ⟨z₀, hz₀, hz₀_C⟩
    have hp₁_path : p₁.IsPath := Walk.IsPath.of_append_left hp
    have hp₁_bi : p₁.IsBidirected := (Walk.isBidirected_append_iff.mp hbi).1
    have hp₁_intD : ∀ z ∈ p₁.interiorSupport, z.1 ∈ D := fun z hz ↦
      (hp_int_CD z (Walk.interiorSupport_subset_append_left p₁ p₂ hz)).resolve_left
        (hp₁_avoid z hz)
    exact h a ha c.1 (Or.inr hcC)
      (hasConfPathConn_of_isBidirected_interior_subset hG hDV₀ hp₁_pos hp₁_bi hp₁_path hp₁_intD)

/-- Confounding-arc separation satisfies the disjoint triviality, symmetry, decomposition, weak
union, and composition properties on any directed mixed graph `G`. -/
theorem thm5_setConfArcSep_disjoint_axioms (G : DirectedMixedGraph V) :
    (∀ ⦃A C : Set V⦄, Disjoint A C → SetConfArcSep G A ∅ C) ∧
    (∀ ⦃A B C : Set V⦄, Disjoint A B → Disjoint A C → Disjoint B C →
      SetConfArcSep G A B C → SetConfArcSep G B A C) ∧
    (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D →
      SetConfArcSep G A (B ∪ C) D → SetConfArcSep G A B D ∧ SetConfArcSep G A C D) ∧
    (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D →
      SetConfArcSep G A (B ∪ C) D → SetConfArcSep G A B (C ∪ D)) ∧
    (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D →
      SetConfArcSep G A B D → SetConfArcSep G A C D → SetConfArcSep G A (B ∪ C) D) :=
  ⟨fun A C _ ↦ setConfArcSep_empty_right G A C,
   fun _ _ _ _ _ _ h ↦ h.symm,
   fun _ _ _ _ _ _ _ _ _ _ h ↦ h.decomp,
   fun _ _ _ _ _ _ _ _ _ _ h ↦ h.weak_union,
   fun _ _ _ _ _ _ _ _ _ _ h₁ h₂ ↦ h₁.composition h₂⟩

/-- Confounding-path separation satisfies the disjoint triviality, symmetry, decomposition, weak
union, and composition properties on any ADMG `G`. -/
theorem thm5_setConfPathSep_disjoint_axioms {G : DirectedMixedGraph V} (hG : G.IsADMG) :
    (∀ ⦃A C : Set V⦄, Disjoint A C → SetConfPathSep G A ∅ C) ∧
    (∀ ⦃A B C : Set V⦄, Disjoint A B → Disjoint A C → Disjoint B C →
      SetConfPathSep G A B C → SetConfPathSep G B A C) ∧
    (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D →
      SetConfPathSep G A (B ∪ C) D → SetConfPathSep G A B D ∧ SetConfPathSep G A C D) ∧
    (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D →
      SetConfPathSep G A (B ∪ C) D → SetConfPathSep G A B (C ∪ D)) ∧
    (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D →
      SetConfPathSep G A B D → SetConfPathSep G A C D → SetConfPathSep G A (B ∪ C) D) :=
  ⟨fun A C _ ↦ setConfPathSep_empty_right G A C,
   fun _ _ _ _ _ _ h ↦ h.symm,
   fun _ _ _ _ _ _ _ _ _ _ h ↦ h.decomp,
   fun _ _ _ _ _ _ _ _ _ _ h ↦ h.weak_union hG,
   fun _ _ _ _ _ _ _ _ _ _ h₁ h₂ ↦ h₁.composition h₂⟩

/-- Both `SetConfArcSep G` and `SetConfPathSep G` satisfy triviality, symmetry, decomposition,
weak union, and composition on any ADMG `G`. -/
theorem thm5_graphoid_positive {G : DirectedMixedGraph V} (hG : G.IsADMG) :
    ((∀ ⦃A C : Set V⦄, Disjoint A C → SetConfArcSep G A ∅ C) ∧
      (∀ ⦃A B C : Set V⦄, Disjoint A B → Disjoint A C → Disjoint B C →
        SetConfArcSep G A B C → SetConfArcSep G B A C) ∧
      (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        SetConfArcSep G A (B ∪ C) D → SetConfArcSep G A B D ∧ SetConfArcSep G A C D) ∧
      (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        SetConfArcSep G A (B ∪ C) D → SetConfArcSep G A B (C ∪ D)) ∧
      (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        SetConfArcSep G A B D → SetConfArcSep G A C D → SetConfArcSep G A (B ∪ C) D)) ∧
    ((∀ ⦃A C : Set V⦄, Disjoint A C → SetConfPathSep G A ∅ C) ∧
      (∀ ⦃A B C : Set V⦄, Disjoint A B → Disjoint A C → Disjoint B C →
        SetConfPathSep G A B C → SetConfPathSep G B A C) ∧
      (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        SetConfPathSep G A (B ∪ C) D → SetConfPathSep G A B D ∧ SetConfPathSep G A C D) ∧
      (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        SetConfPathSep G A (B ∪ C) D → SetConfPathSep G A B (C ∪ D)) ∧
      (∀ ⦃A B C D : Set V⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        SetConfPathSep G A B D → SetConfPathSep G A C D → SetConfPathSep G A (B ∪ C) D)) :=
  ⟨thm5_setConfArcSep_disjoint_axioms G, thm5_setConfPathSep_disjoint_axioms hG⟩

end PositiveGraphoidProperties

/-! ### Counterexamples to contraction and intersection on `forkDAGFinThree` -/

section ForkCounterexamples

private lemma hasTermHead_forkDAGFinThree_eq_false_of_end {u v : Fin 3}
    (p : forkDAGFinThree.Walk u v) (hv : v = 2) : p.hasTermHead = false := by
  induction p with
  | nil => exact Walk.hasTermHead_nil
  | cons s q ih =>
    cases q with
    | nil =>
      rw [Walk.hasTermHead_cons_nil]
      cases s with
      | fwd h =>
        subst hv
        rcases ((forkDAGFinThree_directed_adj _ 2).mp h).2 with h2 | h2 <;>
          exact absurd h2 (by decide)
      | bwd h => exact Step.hasTermHead_bwd h
      | bidir h => simp at h
    | cons s₂ r =>
      rw [Walk.hasTermHead_cons_cons]
      exact ih hv

private lemma not_hasConfPathConn_forkDAGFinThree_two (u : Fin 3) (S : Set (Fin 3)) :
    ¬ HasConfPathConn forkDAGFinThree u 2 S := by
  rw [hasConfPathConn_iff]
  rintro ⟨p, hp_mem⟩
  rw [mem_unblockedConfoundingPaths_iff, mem_confoundingPaths_iff] at hp_mem
  have ht := hp_mem.1.2.2.2
  rw [hasTermHead_forkDAGFinThree_eq_false_of_end p rfl] at ht
  exact Bool.false_ne_true ht

private lemma not_hasConfPathConn_forkDAGFinThree_zero_one_two :
    ¬ HasConfPathConn forkDAGFinThree 0 1 {2} := by
  rw [hasConfPathConn_iff]
  rintro ⟨p, hp_mem⟩
  rw [mem_unblockedConfoundingPaths_iff, mem_confoundingPaths_iff,
    Walk.isAncestrallyUnblocked_iff] at hp_mem
  obtain ⟨⟨_, _, hp_init, _⟩, hunb_nc, _⟩ := hp_mem
  cases p with
  | @cons _ m _ s₁ q =>
    rw [Walk.hasInitHead_cons] at hp_init
    cases s₁ with
    | fwd h₁ => simp at hp_init
    | bidir h₁ => simp at h₁
    | bwd h₁ =>
      have hm : m = 2 := ((forkDAGFinThree_directed_adj m 0).mp h₁).1
      subst hm
      cases q with
      | @cons _ n _ s₂ r =>
        cases s₂ with
        | bidir h₂ => simp at h₂
        | bwd h₂ =>
          rcases ((forkDAGFinThree_directed_adj n 2).mp h₂).2 with h2 | h2 <;>
            exact absurd h2 (by decide)
        | fwd h₂ =>
          have h2_nc : (2 : Fin 3) ∈
              (Walk.cons (.bwd h₁ : forkDAGFinThree.Step 0 2)
                (.cons (.fwd h₂) r)).nonColliders := by
            simp [Walk.nonColliders_cons_cons]
          exact hunb_nc 2 h2_nc (mem_singleton 2)

private lemma hasConfArcConn_forkDAGFinThree_zero_one_empty :
    HasConfArcConn forkDAGFinThree 0 1 ∅ := by
  rw [hasConfArcConn_iff]
  let s₁ : forkDAGFinThree.Step 0 2 :=
    .bwd ((forkDAGFinThree_directed_adj 2 0).mpr ⟨rfl, .inl rfl⟩)
  let s₂ : forkDAGFinThree.Step 2 1 :=
    .fwd ((forkDAGFinThree_directed_adj 2 1).mpr ⟨rfl, .inr rfl⟩)
  refine ⟨.cons s₁ (.single s₂), mem_unblockedConfoundingArcs_iff.mpr ?_⟩
  refine ⟨mem_confoundingArcs_iff.mpr
    ⟨by simp, Walk.isPath_iff.mpr (by simp [s₁, s₂]), by simp [s₁], by simp [s₂],
      Walk.isColliderFree_iff.mpr (by simp [s₁, s₂])⟩, ?_⟩
  rw [Walk.isAncestrallyUnblocked_iff]
  simp [s₁, s₂]

/-- In `forkDAGFinThree` ($0 \leftarrow 2 \to 1$), `{0}` and `{2}` are confounding-path separated
given `∅`. -/
theorem setConfPathSep_forkDAGFinThree_zero_two_empty :
    SetConfPathSep forkDAGFinThree {0} {2} ∅ := by
  rw [setConfPathSep_iff]
  intro a ha b hb
  rw [mem_singleton_iff] at ha hb
  subst ha hb
  exact not_hasConfPathConn_forkDAGFinThree_two 0 ∅

/-- In `forkDAGFinThree` ($0 \leftarrow 2 \to 1$), `{0}` and `{1}` are confounding-path separated
given `{2}`. -/
theorem setConfPathSep_forkDAGFinThree_zero_one_two :
    SetConfPathSep forkDAGFinThree {0} {1} {2} := by
  rw [setConfPathSep_iff]
  intro a ha b hb
  rw [mem_singleton_iff] at ha hb
  subst ha hb
  exact not_hasConfPathConn_forkDAGFinThree_zero_one_two

/-- In `forkDAGFinThree` ($0 \leftarrow 2 \to 1$), `{0}` and `{2}` are confounding-path separated
given `{1}`. -/
theorem setConfPathSep_forkDAGFinThree_zero_two_one :
    SetConfPathSep forkDAGFinThree {0} {2} {1} := by
  rw [setConfPathSep_iff]
  intro a ha b hb
  rw [mem_singleton_iff] at ha hb
  subst ha hb
  exact not_hasConfPathConn_forkDAGFinThree_two 0 {1}

/-- In `forkDAGFinThree` ($0 \leftarrow 2 \to 1$), `{0}` and `{1} ∪ {2}` are not confounding-arc
separated given `∅`. -/
theorem not_setConfArcSep_forkDAGFinThree_zero_one_union_two_empty :
    ¬ SetConfArcSep forkDAGFinThree {0} ({1} ∪ {2}) ∅ := fun h ↦
  (setConfArcSep_iff.mp h) 0 rfl 1 (Or.inl rfl) hasConfArcConn_forkDAGFinThree_zero_one_empty

/-- In `forkDAGFinThree` ($0 \leftarrow 2 \to 1$), `{0}` and `{1} ∪ {2}` are not confounding-path
separated given `∅`. -/
theorem not_setConfPathSep_forkDAGFinThree_zero_one_union_two_empty :
    ¬ SetConfPathSep forkDAGFinThree {0} ({1} ∪ {2}) ∅ := fun h ↦
  not_setConfArcSep_forkDAGFinThree_zero_one_union_two_empty h.to_setConfArcSep

/-- In `forkDAGFinThree`, `{0}` and `{2}` are confounding-arc separated given `∅`. -/
theorem setConfArcSep_forkDAGFinThree_zero_two_empty :
    SetConfArcSep forkDAGFinThree {0} {2} ∅ :=
  setConfPathSep_forkDAGFinThree_zero_two_empty.to_setConfArcSep

/-- In `forkDAGFinThree`, `{0}` and `{1}` are confounding-arc separated given `{2}`. -/
theorem setConfArcSep_forkDAGFinThree_zero_one_two :
    SetConfArcSep forkDAGFinThree {0} {1} {2} :=
  setConfPathSep_forkDAGFinThree_zero_one_two.to_setConfArcSep

/-- In `forkDAGFinThree`, `{0}` and `{2}` are confounding-arc separated given `{1}`. -/
theorem setConfArcSep_forkDAGFinThree_zero_two_one :
    SetConfArcSep forkDAGFinThree {0} {2} {1} :=
  setConfPathSep_forkDAGFinThree_zero_two_one.to_setConfArcSep

/-- Disjoint contraction fails for `SetConfPathSep forkDAGFinThree`. -/
theorem not_disjointContraction_setConfPathSep_forkDAGFinThree :
    ¬ ∀ ⦃A B C D : Set (Fin 3)⦄, Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D →
      SetConfPathSep forkDAGFinThree A C D → SetConfPathSep forkDAGFinThree A B (C ∪ D) →
      SetConfPathSep forkDAGFinThree A (B ∪ C) D := fun h ↦
  not_setConfPathSep_forkDAGFinThree_zero_one_union_two_empty <|
    h (by simp) (by simp) (disjoint_empty _) (by simp) (disjoint_empty _) (disjoint_empty _)
      setConfPathSep_forkDAGFinThree_zero_two_empty
      (by simpa using setConfPathSep_forkDAGFinThree_zero_one_two)

/-- Disjoint intersection fails for `SetConfPathSep forkDAGFinThree`. -/
theorem not_disjointIntersection_setConfPathSep_forkDAGFinThree :
    ¬ ∀ ⦃A B C D : Set (Fin 3)⦄, Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D →
      SetConfPathSep forkDAGFinThree A B (C ∪ D) → SetConfPathSep forkDAGFinThree A C (B ∪ D) →
      SetConfPathSep forkDAGFinThree A (B ∪ C) D := fun h ↦
  not_setConfPathSep_forkDAGFinThree_zero_one_union_two_empty <|
    h (by simp) (by simp) (disjoint_empty _) (by simp) (disjoint_empty _) (disjoint_empty _)
      (by simpa using setConfPathSep_forkDAGFinThree_zero_one_two)
      (by simpa using setConfPathSep_forkDAGFinThree_zero_two_one)

/-- Disjoint contraction fails for `SetConfArcSep forkDAGFinThree`. -/
theorem not_disjointContraction_setConfArcSep_forkDAGFinThree :
    ¬ ∀ ⦃A B C D : Set (Fin 3)⦄, Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D →
      SetConfArcSep forkDAGFinThree A C D → SetConfArcSep forkDAGFinThree A B (C ∪ D) →
      SetConfArcSep forkDAGFinThree A (B ∪ C) D := fun h ↦
  not_setConfArcSep_forkDAGFinThree_zero_one_union_two_empty <|
    h (by simp) (by simp) (disjoint_empty _) (by simp) (disjoint_empty _) (disjoint_empty _)
      setConfArcSep_forkDAGFinThree_zero_two_empty
      (by simpa using setConfArcSep_forkDAGFinThree_zero_one_two)

/-- Disjoint intersection fails for `SetConfArcSep forkDAGFinThree`. -/
theorem not_disjointIntersection_setConfArcSep_forkDAGFinThree :
    ¬ ∀ ⦃A B C D : Set (Fin 3)⦄, Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D →
      SetConfArcSep forkDAGFinThree A B (C ∪ D) → SetConfArcSep forkDAGFinThree A C (B ∪ D) →
      SetConfArcSep forkDAGFinThree A (B ∪ C) D := fun h ↦
  not_setConfArcSep_forkDAGFinThree_zero_one_union_two_empty <|
    h (by simp) (by simp) (disjoint_empty _) (by simp) (disjoint_empty _) (disjoint_empty _)
      (by simpa using setConfArcSep_forkDAGFinThree_zero_one_two)
      (by simpa using setConfArcSep_forkDAGFinThree_zero_two_one)

/-- `SetConfPathSep forkDAGFinThree` is not a disjoint semi-graphoid. -/
theorem not_isDisjointSemiGraphoid_setConfPathSep_forkDAGFinThree :
    ¬ IsDisjointSemiGraphoid (SetConfPathSep forkDAGFinThree) := fun h ↦
  not_disjointContraction_setConfPathSep_forkDAGFinThree fun _ _ _ _ h1 h2 h3 h4 h5 h6 ↦
    h.contraction h1 h2 h3 h4 h5 h6

/-- `SetConfPathSep forkDAGFinThree` is not a disjoint graphoid (failing intersection
directly). -/
theorem not_isDisjointGraphoid_setConfPathSep_forkDAGFinThree :
    ¬ IsDisjointGraphoid (SetConfPathSep forkDAGFinThree) := fun h ↦
  not_disjointIntersection_setConfPathSep_forkDAGFinThree fun _ _ _ _ h1 h2 h3 h4 h5 h6 ↦
    h.intersection h1 h2 h3 h4 h5 h6

/-- `SetConfArcSep forkDAGFinThree` is not a disjoint semi-graphoid. -/
theorem not_isDisjointSemiGraphoid_setConfArcSep_forkDAGFinThree :
    ¬ IsDisjointSemiGraphoid (SetConfArcSep forkDAGFinThree) := fun h ↦
  not_disjointContraction_setConfArcSep_forkDAGFinThree fun _ _ _ _ h1 h2 h3 h4 h5 h6 ↦
    h.contraction h1 h2 h3 h4 h5 h6

/-- `SetConfArcSep forkDAGFinThree` is not a disjoint graphoid (failing intersection directly). -/
theorem not_isDisjointGraphoid_setConfArcSep_forkDAGFinThree :
    ¬ IsDisjointGraphoid (SetConfArcSep forkDAGFinThree) := fun h ↦
  not_disjointIntersection_setConfArcSep_forkDAGFinThree fun _ _ _ _ h1 h2 h3 h4 h5 h6 ↦
    h.intersection h1 h2 h3 h4 h5 h6

/-- There exists an ADMG whose `SetConfArcSep` fails both disjoint semi-graphoid and disjoint
graphoid axioms. -/
theorem exists_admg_not_isDisjointSemiGraphoid_and_not_isDisjointGraphoid_setConfArcSep :
    ∃ G : DirectedMixedGraph (Fin 3), G.IsADMG ∧
      ¬ IsDisjointSemiGraphoid (SetConfArcSep G) ∧ ¬ IsDisjointGraphoid (SetConfArcSep G) :=
  ⟨forkDAGFinThree, isDAG_forkDAGFinThree.isADMG,
    not_isDisjointSemiGraphoid_setConfArcSep_forkDAGFinThree,
    not_isDisjointGraphoid_setConfArcSep_forkDAGFinThree⟩

/-- There exists an ADMG whose `SetConfPathSep` fails both disjoint semi-graphoid and disjoint
graphoid axioms. -/
theorem exists_admg_not_isDisjointSemiGraphoid_and_not_isDisjointGraphoid_setConfPathSep :
    ∃ G : DirectedMixedGraph (Fin 3), G.IsADMG ∧
      ¬ IsDisjointSemiGraphoid (SetConfPathSep G) ∧ ¬ IsDisjointGraphoid (SetConfPathSep G) :=
  ⟨forkDAGFinThree, isDAG_forkDAGFinThree.isADMG,
    not_isDisjointSemiGraphoid_setConfPathSep_forkDAGFinThree,
    not_isDisjointGraphoid_setConfPathSep_forkDAGFinThree⟩

/-- `SetConfPathSep forkDAGFinThree` is not a `ProbabilityTheory.IsSemiGraphoid`. -/
theorem not_isSemiGraphoid_setConfPathSep_forkDAGFinThree :
    ¬ ProbabilityTheory.IsSemiGraphoid (SetConfPathSep forkDAGFinThree) := fun h ↦
  not_isDisjointSemiGraphoid_setConfPathSep_forkDAGFinThree
    (isDisjointSemiGraphoid_of_isSemiGraphoid h)

/-- `SetConfPathSep forkDAGFinThree` is not a `ProbabilityTheory.IsGraphoid`. -/
theorem not_isGraphoid_setConfPathSep_forkDAGFinThree :
    ¬ ProbabilityTheory.IsGraphoid (SetConfPathSep forkDAGFinThree) := fun h ↦
  not_isDisjointGraphoid_setConfPathSep_forkDAGFinThree (isDisjointGraphoid_of_isGraphoid h)

/-- `SetConfArcSep forkDAGFinThree` is not a `ProbabilityTheory.IsSemiGraphoid`. -/
theorem not_isSemiGraphoid_setConfArcSep_forkDAGFinThree :
    ¬ ProbabilityTheory.IsSemiGraphoid (SetConfArcSep forkDAGFinThree) := fun h ↦
  not_isDisjointSemiGraphoid_setConfArcSep_forkDAGFinThree
    (isDisjointSemiGraphoid_of_isSemiGraphoid h)

/-- `SetConfArcSep forkDAGFinThree` is not a `ProbabilityTheory.IsGraphoid`. -/
theorem not_isGraphoid_setConfArcSep_forkDAGFinThree :
    ¬ ProbabilityTheory.IsGraphoid (SetConfArcSep forkDAGFinThree) := fun h ↦
  not_isDisjointGraphoid_setConfArcSep_forkDAGFinThree (isDisjointGraphoid_of_isGraphoid h)

/-- There exists an ADMG whose `SetConfArcSep` fails `ProbabilityTheory.IsSemiGraphoid` and
`ProbabilityTheory.IsGraphoid`. -/
theorem exists_admg_not_isSemiGraphoid_and_not_isGraphoid_setConfArcSep :
    ∃ G : DirectedMixedGraph (Fin 3), G.IsADMG ∧
      ¬ ProbabilityTheory.IsSemiGraphoid (SetConfArcSep G) ∧
      ¬ ProbabilityTheory.IsGraphoid (SetConfArcSep G) :=
  ⟨forkDAGFinThree, isDAG_forkDAGFinThree.isADMG,
    not_isSemiGraphoid_setConfArcSep_forkDAGFinThree,
    not_isGraphoid_setConfArcSep_forkDAGFinThree⟩

/-- There exists an ADMG whose `SetConfPathSep` fails `ProbabilityTheory.IsSemiGraphoid` and
`ProbabilityTheory.IsGraphoid`. -/
theorem exists_admg_not_isSemiGraphoid_and_not_isGraphoid_setConfPathSep :
    ∃ G : DirectedMixedGraph (Fin 3), G.IsADMG ∧
      ¬ ProbabilityTheory.IsSemiGraphoid (SetConfPathSep G) ∧
      ¬ ProbabilityTheory.IsGraphoid (SetConfPathSep G) :=
  ⟨forkDAGFinThree, isDAG_forkDAGFinThree.isADMG,
    not_isSemiGraphoid_setConfPathSep_forkDAGFinThree,
    not_isGraphoid_setConfPathSep_forkDAGFinThree⟩

/-- There exists an ADMG in which both disjoint contraction and disjoint intersection fail for
both `SetConfArcSep` and `SetConfPathSep`. -/
theorem thm5_graphoid_negative :
    ∃ G : DirectedMixedGraph (Fin 3), G.IsADMG ∧
      (¬ ∀ ⦃A B C D : Set (Fin 3)⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        SetConfArcSep G A C D → SetConfArcSep G A B (C ∪ D) →
        SetConfArcSep G A (B ∪ C) D) ∧
      (¬ ∀ ⦃A B C D : Set (Fin 3)⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        SetConfArcSep G A B (C ∪ D) → SetConfArcSep G A C (B ∪ D) →
        SetConfArcSep G A (B ∪ C) D) ∧
      (¬ ∀ ⦃A B C D : Set (Fin 3)⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        SetConfPathSep G A C D → SetConfPathSep G A B (C ∪ D) →
        SetConfPathSep G A (B ∪ C) D) ∧
      (¬ ∀ ⦃A B C D : Set (Fin 3)⦄, Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
        SetConfPathSep G A B (C ∪ D) → SetConfPathSep G A C (B ∪ D) →
        SetConfPathSep G A (B ∪ C) D) :=
  ⟨forkDAGFinThree, isDAG_forkDAGFinThree.isADMG,
    not_disjointContraction_setConfArcSep_forkDAGFinThree,
    not_disjointIntersection_setConfArcSep_forkDAGFinThree,
    not_disjointContraction_setConfPathSep_forkDAGFinThree,
    not_disjointIntersection_setConfPathSep_forkDAGFinThree⟩

end ForkCounterexamples

end Papers.arxiv_2309_06053
