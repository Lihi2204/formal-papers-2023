module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Grasegger, Jan Legerský, "Flexibility
   and rigidity of frameworks consisting of triangles and parallelograms", arXiv:2305.01570v2,
   https://arxiv.org/abs/2305.01570, DOI: https://doi.org/10.1016/j.comgeo.2023.102055. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01570.Defs
public import Papers.arxiv_2305_01570.FlexImpliesAP
public import Papers.arxiv_2305_01570.MainTheorem

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Group.Basic

/-!
# P-Frameworks and Braced P-Frameworks

This file formalizes Subsection 1.3 of Grasegger and Legerský's *Flexibility and rigidity of
frameworks consisting of triangles and parallelograms* (`arXiv:2305.01570v2`) under standard Lean
axioms:

* **Definitions 1.15–1.16**: Ribbons (`RibbonRel`, `Ribbon`, `ribbonOf`, `ribbonEdges`),
  bipartition edge cuts (`IsBipartitionEdgeCut`), P-frameworks (`IsPFramework`), and braced
  P-frameworks (`IsBracedPFramework`).
* **Unbraced P-framework properties**: No odd cycles (`isPFramework_no_odd_cycle`,
  `isPFramework_no_threeCycle`), constant oriented ribbon vectors (`isPFramework_ribbon_vector`),
  zero closed-walk ribbon sums (`isPFramework_hasZeroRibbonWalkSum`), and walk-independence
  (`isPFramework_isWalkIndependent`).
* **Lemma 1.17 — sharp repair**: Every braced P-framework satisfies `HasZeroAPWalkSum G ρ`
  (`lem_zeroSumPframework_zeroSum`), and is walk-independent when `ρ` is a parallelogram placement
  (`lem_zeroSumPframework_of_parallelogramPlacement`). Counterexamples on $Q_3$ are constructed in
  `PFrameworksCounterexamples.lean`.
* **Corollary 1.18 (`cor_Pframeworks`)**: Proved unconditionally for all braced P-frameworks via
  the combinatorial equality of `APRel G` with the brace-merged ribbon relation.
-/

public section

open scoped EuclideanGeometry InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_01570

universe u

/-! ### Definitions 1.15 and 1.16: Ribbons, P-Frameworks, and Braced P-Frameworks -/

section PFrameworkDefs

variable {V : Type*}

/-- The reflexive-transitive closure of `ParRel G` on `G.edgeSet`. -/
@[nolint defsWithUnderscore]
def RibbonRel (G : SimpleGraph V) : G.edgeSet → G.edgeSet → Prop :=
  Relation.ReflTransGen (ParRel G)
theorem ribbonRel_def (G : SimpleGraph V) :
    RibbonRel G = Relation.ReflTransGen (ParRel G) := by rfl
theorem RibbonRel.refl (G : SimpleGraph V) (e : G.edgeSet) : RibbonRel G e e :=
  Relation.ReflTransGen.refl
theorem RibbonRel.trans {G : SimpleGraph V} {e₁ e₂ e₃ : G.edgeSet}
    (h1 : RibbonRel G e₁ e₂) (h2 : RibbonRel G e₂ e₃) : RibbonRel G e₁ e₃ :=
  Relation.ReflTransGen.trans h1 h2
theorem RibbonRel.symm {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} (h : RibbonRel G e₁ e₂) :
    RibbonRel G e₂ e₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih
theorem RibbonRel.of_par {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} (h : ParRel G e₁ e₂) :
    RibbonRel G e₁ e₂ := Relation.ReflTransGen.single h
theorem RibbonRel.le_apRel {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} (h : RibbonRel G e₁ e₂) :
    APRel G e₁ e₂ := by
  induction h with
  | refl => exact APRel.refl G _
  | tail _ hstep ih => exact ih.trans (APRel.of_par hstep)

/-- The setoid on `G.edgeSet` induced by `RibbonRel G`. -/
@[nolint defsWithUnderscore]
def ribbonSetoid (G : SimpleGraph V) : Setoid G.edgeSet where
  r := RibbonRel G
  iseqv := ⟨RibbonRel.refl G, RibbonRel.symm, RibbonRel.trans⟩

/-- The type of ribbons of `G` (equivalence classes of `RibbonRel G` on `G.edgeSet`). -/
@[nolint defsWithUnderscore]
def Ribbon (G : SimpleGraph V) : Type _ := Quotient (ribbonSetoid G)

/-- The ribbon containing edge `e ∈ G.edgeSet`. -/
@[nolint defsWithUnderscore]
def ribbonOf (G : SimpleGraph V) (e : G.edgeSet) : Ribbon G := Quotient.mk (ribbonSetoid G) e
theorem ribbonOf_eq_iff {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    ribbonOf G e₁ = ribbonOf G e₂ ↔ RibbonRel G e₁ e₂ := Quotient.eq
theorem ribbonOf_surjective (G : SimpleGraph V) : Function.Surjective (ribbonOf G) :=
  Quotient.mk_surjective

/-- The ribbon of an adjacent pair `(u, v)`. -/
@[nolint defsWithUnderscore]
def ribbonOfAdj (G : SimpleGraph V) {u v : V} (h : G.Adj u v) : Ribbon G :=
  ribbonOf G ⟨s(u, v), G.mem_edgeSet.mpr h⟩
theorem ribbonOfAdj_def (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    ribbonOfAdj G h = ribbonOf G ⟨s(u, v), G.mem_edgeSet.mpr h⟩ := by rfl
theorem ribbonOfAdj_eq_iff (G : SimpleGraph V) {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) :
    ribbonOfAdj G h₁ = ribbonOfAdj G h₂ ↔
      RibbonRel G ⟨s(u₁, v₁), G.mem_edgeSet.mpr h₁⟩ ⟨s(u₂, v₂), G.mem_edgeSet.mpr h₂⟩ :=
  ribbonOf_eq_iff
theorem ribbonOfAdj_symm (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    ribbonOfAdj G h.symm = ribbonOfAdj G h := by
  simp only [ribbonOfAdj_def]; congr 1; exact Subtype.ext Sym2.eq_swap

/-- The set of edges of `G` belonging to ribbon `rib`. -/
@[nolint defsWithUnderscore]
def ribbonEdges (G : SimpleGraph V) (rib : Ribbon G) : Set (Sym2 V) :=
  {e | ∃ h : e ∈ G.edgeSet, ribbonOf G ⟨e, h⟩ = rib}
theorem ribbonEdges_def (G : SimpleGraph V) (rib : Ribbon G) :
    ribbonEdges G rib = {e | ∃ h : e ∈ G.edgeSet, ribbonOf G ⟨e, h⟩ = rib} := by rfl
theorem mem_ribbonEdges_iff {G : SimpleGraph V} {rib : Ribbon G} {u v : V} :
    s(u, v) ∈ ribbonEdges G rib ↔ ∃ h : G.Adj u v, ribbonOfAdj G h = rib := by
  rw [ribbonEdges_def]
  change (∃ h : s(u, v) ∈ G.edgeSet, ribbonOf G ⟨s(u, v), h⟩ = rib) ↔ _
  simp only [SimpleGraph.mem_edgeSet, ribbonOfAdj_def]

/-- An edge set `F` of `G` is a bipartition edge cut $E(A, V \setminus A)$. -/
@[nolint defsWithUnderscore]
def IsBipartitionEdgeCut (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  ∃ A : Set V, A.Nonempty ∧ Aᶜ.Nonempty ∧
    ∀ u v, G.Adj u v → (s(u, v) ∈ F ↔ (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A))
theorem isBipartitionEdgeCut_def (G : SimpleGraph V) (F : Set (Sym2 V)) :
    IsBipartitionEdgeCut G F =
      (∃ A : Set V, A.Nonempty ∧ Aᶜ.Nonempty ∧
        ∀ u v, G.Adj u v → (s(u, v) ∈ F ↔ (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A))) := by rfl

/-- A framework `(G, ρ)` is a P-framework: connected, with a parallelogram placement and every
ribbon forming a bipartition edge cut. -/
@[nolint defsWithUnderscore]
def IsPFramework (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  G.Connected ∧ IsParallelogramPlacement G ρ ∧
    ∀ rib : Ribbon G, IsBipartitionEdgeCut G (ribbonEdges G rib)
theorem isPFramework_def (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) :
    IsPFramework G ρ =
      (G.Connected ∧ IsParallelogramPlacement G ρ ∧
        ∀ rib : Ribbon G, IsBipartitionEdgeCut G (ribbonEdges G rib)) := by rfl

/-- A framework `(G, ρ)` is a braced P-framework with unbraced P-framework subgraph `G'` and
nonempty disjoint brace set whose edges are diagonals of 4-cycles in `G'`. -/
@[nolint defsWithUnderscore]
def IsBracedPFramework (G G' : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsPFramework G' ρ ∧ G' ≤ G ∧ (G.edgeSet \ G'.edgeSet).Nonempty ∧ G'.edgeSet.Nonempty ∧
    ∀ u v, G.Adj u v → ¬G'.Adj u v → ∃ x z, IsFourCycle G' u x v z
theorem isBracedPFramework_def (G G' : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) :
    IsBracedPFramework G G' ρ =
      (IsPFramework G' ρ ∧ G' ≤ G ∧ (G.edgeSet \ G'.edgeSet).Nonempty ∧ G'.edgeSet.Nonempty ∧
        ∀ u v, G.Adj u v → ¬G'.Adj u v → ∃ x z, IsFourCycle G' u x v z) := by rfl

theorem IsBracedPFramework.le {G G' : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (h : IsBracedPFramework G G' ρ) : G' ≤ G := (isBracedPFramework_def G G' ρ ▸ h).2.1
theorem IsBracedPFramework.connected {G G' : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (h : IsBracedPFramework G G' ρ) : G.Connected :=
  ((isPFramework_def G' ρ ▸ (isBracedPFramework_def G G' ρ ▸ h).1).1).mono h.le
theorem IsBracedPFramework.injective {G G' : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (h : IsBracedPFramework G G' ρ) : Function.Injective ρ :=
  (isParallelogramPlacement_def G' ρ ▸
    (isPFramework_def G' ρ ▸ (isBracedPFramework_def G G' ρ ▸ h).1).2.1).1
theorem IsBracedPFramework.isPlacement {G G' : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (h : IsBracedPFramework G G' ρ) : IsPlacement G ρ :=
  isPlacement_of_injective G h.injective

end PFrameworkDefs

/-! ### Unbraced P-Framework Theorems -/

section UnbracedPFramework

variable {V : Type*}

private noncomputable def walkRibbonCount (G : SimpleGraph V) (rib : Ribbon G) :
    ∀ {u v : V}, G.Walk u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons h W =>
    @ite _ (ribbonOfAdj G h = rib) (Classical.propDecidable _) 1 0 + walkRibbonCount G rib W

private noncomputable def walkRibbons (G : SimpleGraph V) :
    ∀ {u v : V}, G.Walk u v → Finset (Ribbon G)
  | _, _, .nil => ∅
  | _, _, .cons h W =>
    let _ := Classical.decEq (Ribbon G); insert (ribbonOfAdj G h) (walkRibbons G W)

private theorem walkRibbons_cons_mem_and_sub {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (W : G.Walk b c) {s : Finset (Ribbon G)}
    (hs : walkRibbons G (.cons hab W) ⊆ s) : ribbonOfAdj G hab ∈ s ∧ walkRibbons G W ⊆ s := by
  classical
  have hmem : ∀ x, x ∈ walkRibbons G (.cons hab W) ↔
      x = ribbonOfAdj G hab ∨ x ∈ walkRibbons G W := fun _ ↦ Finset.mem_insert
  exact ⟨hs ((hmem _).mpr (Or.inl rfl)), fun _ hx ↦ hs ((hmem _).mpr (Or.inr hx))⟩

private theorem even_walkRibbonCount_of_cut {G : SimpleGraph V} {rib : Ribbon G} {A : Set V}
    (hcut : ∀ u v, G.Adj u v →
      (s(u, v) ∈ ribbonEdges G rib ↔ (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A)))
    {u v : V} (W : G.Walk u v) : Even (walkRibbonCount G rib W) ↔ (u ∈ A ↔ v ∈ A) := by
  induction W with
  | nil => simp [walkRibbonCount]
  | @cons a b c hab _ ih =>
    simp only [walkRibbonCount]
    have hiff : ribbonOfAdj G hab = rib ↔ (a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A) := by
      rw [← hcut a b hab, mem_ribbonEdges_iff]; exact ⟨fun hr ↦ ⟨hab, hr⟩, fun ⟨_, hr⟩ ↦ hr⟩
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [hiff, ha, hb, Nat.even_add, ih]

private theorem sum_walkRibbonCount_eq_length {G : SimpleGraph V} {u v : V} (W : G.Walk u v)
    {s : Finset (Ribbon G)} (hs : walkRibbons G W ⊆ s) :
    ∑ rib ∈ s, walkRibbonCount G rib W = W.length := by
  classical
  induction W with
  | nil => simp [walkRibbonCount]
  | @cons a b c hab W ih =>
    rcases walkRibbons_cons_mem_and_sub hab W hs with ⟨hmem, hsub⟩
    simp only [walkRibbonCount, Finset.sum_add_distrib, ih hsub, SimpleGraph.Walk.length_cons]
    have h1 : ∑ rib ∈ s, @ite _ (ribbonOfAdj G hab = rib) (Classical.propDecidable _) 1 0 = 1 := by
      simp [Finset.sum_ite_eq, hmem]
    rw [h1, add_comm]

/-- Every closed walk in a P-framework has even length (no odd cycles). -/
theorem isPFramework_no_odd_cycle {G' : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hp : IsPFramework G' ρ) {u : V} (C : G'.Walk u u) : Even C.length := by
  rw [← sum_walkRibbonCount_eq_length C (Finset.Subset.refl _)]
  refine Finset.sum_induction _ (fun n ↦ Even n) (fun _ _ ↦ Even.add) Even.zero fun rib _ ↦ ?_
  rcases (isPFramework_def G' ρ ▸ hp).2.2 rib with ⟨A, _, _, hcut⟩
  exact (even_walkRibbonCount_of_cut hcut C).mpr Iff.rfl

/-- A P-framework contains no 3-cycles. -/
theorem isPFramework_no_threeCycle {G' : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hp : IsPFramework G' ρ) {u v w : V} : ¬IsThreeCycle G' u v w := fun h3 ↦ by
  rw [isThreeCycle_def] at h3
  have hev : Even (SimpleGraph.Walk.cons h3.1 (.cons h3.2.1 (.cons h3.2.2 .nil))).length :=
    isPFramework_no_odd_cycle hp _
  change Even 3 at hev; obtain ⟨k, hk⟩ := hev; omega

/-- Every 4-cycle in a P-framework is an induced 4-cycle. -/
theorem isPFramework_isInducedFourCycle_of_isFourCycle {G' : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hp : IsPFramework G' ρ) {u v w z : V}
    (h4 : IsFourCycle G' u v w z) : IsInducedFourCycle G' u v w z :=
  have h4' := isFourCycle_def G' u v w z ▸ h4
  isInducedFourCycle_def G' u v w z ▸
    ⟨h4, fun huw ↦ isPFramework_no_threeCycle hp (u := u) (v := v) (w := w)
        (isThreeCycle_def G' u v w ▸ ⟨h4'.2.2.1, h4'.2.2.2.1, huw.symm⟩),
      fun hvz ↦ isPFramework_no_threeCycle hp (u := u) (v := v) (w := z)
        (isThreeCycle_def G' u v z ▸ ⟨h4'.2.2.1, hvz, h4'.2.2.2.2.2⟩)⟩

/-- Every 4-cycle in a P-framework forms a non-degenerate parallelogram under `ρ`. -/
theorem isPFramework_isNonDegenerateParallelogram {G' : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hp : IsPFramework G' ρ) {u v w z : V}
    (h4 : IsFourCycle G' u v w z) : IsNonDegenerateParallelogram ρ u v w z :=
  ((isParallelogramPlacement_def G' ρ ▸ (isPFramework_def G' ρ ▸ hp).2.1).2) u v w z
    (isPFramework_isInducedFourCycle_of_isFourCycle hp h4)

private theorem isPFramework_ribbon_vec_pm {G' : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hp : IsPFramework G' ρ)
    {u₀ v₀ : V} (h₀ : G'.Adj u₀ v₀) {u v : V} (h : G'.Adj u v)
    (hrel : RibbonRel G' ⟨s(u₀, v₀), G'.mem_edgeSet.mpr h₀⟩ ⟨s(u, v), G'.mem_edgeSet.mpr h⟩) :
    ρ v - ρ u = ρ v₀ - ρ u₀ ∨ ρ v - ρ u = -(ρ v₀ - ρ u₀) := by
  let w : EuclideanSpace ℝ (Fin 2) := ρ v₀ - ρ u₀
  have hprop : ∀ e : G'.edgeSet, RibbonRel G' ⟨s(u₀, v₀), G'.mem_edgeSet.mpr h₀⟩ e →
      ∀ a b : V, e.1 = s(a, b) → ρ b - ρ a = w ∨ ρ b - ρ a = -w := by
    intro e he; induction he with
    | refl =>
      intro a b hab
      rcases Sym2.eq_iff.mp hab.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · right; simp only [w]; abel
    | @tail _ _ _ hstep ih =>
      intro a b hab
      rcases (parRel_def G' _ _ ▸ hstep) with ⟨p, q, r, s, h4, he₁, he₂⟩
      have hsr : ρ r - ρ s = ρ q - ρ p :=
        (isNonDegenerateParallelogram_def ρ p q r s ▸
          isPFramework_isNonDegenerateParallelogram hp h4).1.symm
      have hpq : ρ q - ρ p = w ∨ ρ q - ρ p = -w := ih p q he₁
      rw [hab] at he₂
      rcases Sym2.eq_iff.mp he₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hpq with h1 | h1
        · right; rw [← h1, ← hsr]; abel
        · left; rw [← neg_eq_iff_eq_neg.mpr h1, ← hsr]; abel
      · exact hpq.imp hsr.trans hsr.trans
  exact hprop ⟨s(u, v), G'.mem_edgeSet.mpr h⟩ hrel u v rfl

/-- **Parallel-vector cut property**: Every ribbon `rib` of a P-framework `(G', ρ)` with
bipartition cut `A` has a nonzero vector `w` such that edges crossing `A → Aᶜ` have vector `w`
and edges crossing `Aᶜ → A` have vector `-w`. -/
theorem isPFramework_ribbon_vector {G' : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hp : IsPFramework G' ρ) (rib : Ribbon G') {A : Set V}
    (hcut : ∀ u v, G'.Adj u v →
      (s(u, v) ∈ ribbonEdges G' rib ↔ (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A))) :
    ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧
      ∀ ⦃u v : V⦄ (h : G'.Adj u v), ribbonOfAdj G' h = rib →
        (u ∈ A → v ∉ A → ρ v - ρ u = w) ∧ (v ∈ A → u ∉ A → ρ v - ρ u = -w) := by
  obtain ⟨⟨e₀_val, he₀⟩, hrib₀⟩ := ribbonOf_surjective G' rib
  induction e₀_val using Sym2.ind with
  | _ x₀ y₀ =>
    have hxy₀ : G'.Adj x₀ y₀ := G'.mem_edgeSet.mp he₀
    have hex₀ : ∃ u₀ v₀ : V, ∃ h₀ : G'.Adj u₀ v₀, ribbonOfAdj G' h₀ = rib ∧ u₀ ∈ A ∧ v₀ ∉ A := by
      rcases (hcut x₀ y₀ hxy₀).mp (mem_ribbonEdges_iff.mpr
          ⟨hxy₀, by rw [ribbonOfAdj_def]; exact hrib₀⟩) with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · exact ⟨x₀, y₀, hxy₀, by rw [ribbonOfAdj_def]; exact hrib₀, hx, hy⟩
      · exact ⟨y₀, x₀, hxy₀.symm, by rw [ribbonOfAdj_symm G' hxy₀, ribbonOfAdj_def]; exact hrib₀,
          hy, hx⟩
    rcases hex₀ with ⟨u₀, v₀, h₀, hrib_u₀v₀, hu₀A, hv₀A⟩
    let w : EuclideanSpace ℝ (Fin 2) := ρ v₀ - ρ u₀
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr (fun h ↦ G'.ne_of_adj h₀
      (((isParallelogramPlacement_def G' ρ ▸ (isPFramework_def G' ρ ▸ hp).2.1).1) h).symm)
    have hpm_all : ∀ ⦃a b : V⦄ (hab : G'.Adj a b), ribbonOfAdj G' hab = rib →
        ρ b - ρ a = w ∨ ρ b - ρ a = -w := fun a b hab hrib_ab ↦
      isPFramework_ribbon_vec_pm hp h₀ hab
        ((ribbonOfAdj_eq_iff G' h₀ hab).mp (hrib_u₀v₀.trans hrib_ab.symm))
    have hdir : ∀ e : G'.edgeSet, RibbonRel G' ⟨s(u₀, v₀), G'.mem_edgeSet.mpr h₀⟩ e →
        ∀ a b : V, e.1 = s(a, b) → a ∈ A → b ∉ A → ρ b - ρ a = w := by
      intro e he; induction he with
      | refl =>
        intro a b hab ha _
        rcases Sym2.eq_iff.mp hab.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (hv₀A ha).elim
      | @tail e₁ _ h1 hstep ih =>
        intro a b hab ha hb
        rcases (parRel_def G' _ _ ▸ hstep) with ⟨p, q, r, s, h4, he₁, he₂⟩
        have h4' := isFourCycle_def G' p q r s ▸ h4
        have hpar := isNonDegenerateParallelogram_def ρ p q r s ▸
          isPFramework_isNonDegenerateParallelogram hp h4
        have hrib_e1 : ribbonOfAdj G' h4'.2.2.1 = rib :=
          ((ribbonOfAdj_eq_iff G' h₀ h4'.2.2.1).mpr
            ((show e₁ = ⟨s(p, q), G'.mem_edgeSet.mpr h4'.2.2.1⟩ from Subtype.ext he₁) ▸
              h1)).symm.trans hrib_u₀v₀
        have hps_not_rib : ribbonOfAdj G' h4'.2.2.2.2.2.symm ≠ rib := fun hrib_ps ↦ by
          rcases hpm_all h4'.2.2.1 hrib_e1 with h1' | h1' <;>
          rcases hpm_all h4'.2.2.2.2.2.symm hrib_ps with h2' | h2' <;>
          exact hpar.2 (by simp [h1', h2'])
        have hps_same : p ∈ A ↔ s ∈ A := by
          have hnc : ¬((p ∈ A ∧ s ∉ A) ∨ (s ∈ A ∧ p ∉ A)) := by
            rw [← hcut p s h4'.2.2.2.2.2.symm, mem_ribbonEdges_iff]
            exact fun ⟨_, hr⟩ ↦ hps_not_rib hr
          tauto
        have hcross_pq := (hcut p q h4'.2.2.1).mp (mem_ribbonEdges_iff.mpr ⟨h4'.2.2.1, hrib_e1⟩)
        have hsr_neg : ρ s - ρ r = ρ p - ρ q := sub_eq_zero.mp
          ((show (ρ s - ρ r) - (ρ p - ρ q) = (ρ q - ρ p) - (ρ r - ρ s) by abel).trans
            (sub_eq_zero.mpr hpar.1))
        rw [hab] at he₂
        rcases Sym2.eq_iff.mp he₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hsr_neg.trans
            (ih q p (he₁.trans Sym2.eq_swap) (by tauto) (fun hpA ↦ hb (hps_same.mp hpA)))
        · exact hpar.1.symm.trans (ih p q he₁ (hps_same.mpr ha) (by tauto))
    refine ⟨w, hw_ne, fun {u v} h hrib_uv ↦ ⟨fun hu hv ↦
      hdir ⟨s(u, v), G'.mem_edgeSet.mpr h⟩
        ((ribbonOfAdj_eq_iff G' h₀ h).mp (hrib_u₀v₀.trans hrib_uv.symm)) u v rfl hu hv,
      fun hv hu ↦ ?_⟩⟩
    have hvu := hdir ⟨s(v, u), G'.mem_edgeSet.mpr h.symm⟩
      ((ribbonOfAdj_eq_iff G' h₀ h.symm).mp
        (hrib_u₀v₀.trans (by rw [ribbonOfAdj_symm G' h]; exact hrib_uv.symm))) v u rfl hv hu
    rw [show ρ v - ρ u = -(ρ u - ρ v) by abel, hvu]

/-- Directed edge-vector sum of a walk `W` restricted to a single ribbon `rib`. -/
@[nolint defsWithUnderscore]
noncomputable def walkRibbonSum (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    (rib : Ribbon G) : ∀ {u v : V}, G.Walk u v → EuclideanSpace ℝ (Fin 2)
  | _, _, .nil => 0
  | u, _, .cons (v := v) h W =>
    @ite _ (ribbonOfAdj G h = rib) (Classical.propDecidable _) (ρ v - ρ u) 0 +
      walkRibbonSum G ρ rib W
@[simp] theorem walkRibbonSum_nil (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    (rib : Ribbon G) (u : V) :
    walkRibbonSum G ρ rib (SimpleGraph.Walk.nil : G.Walk u u) = 0 := by rfl
theorem walkRibbonSum_cons (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    (rib : Ribbon G) {u v w : V} (h : G.Adj u v) (W : G.Walk v w) :
    walkRibbonSum G ρ rib (SimpleGraph.Walk.cons h W) =
      @ite _ (ribbonOfAdj G h = rib) (Classical.propDecidable _) (ρ v - ρ u) 0 +
        walkRibbonSum G ρ rib W := by rfl

private noncomputable def cutIndicator (A : Set V) (u : V) : ℤ :=
  @ite _ (u ∈ A) (Classical.propDecidable _) 0 1

private theorem walkRibbonSum_eq_cutIndicator_smul {G' : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (rib : Ribbon G') {A : Set V}
    {w : EuclideanSpace ℝ (Fin 2)}
    (hcut : ∀ u v, G'.Adj u v →
      (s(u, v) ∈ ribbonEdges G' rib ↔ (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A)))
    (hvec : ∀ ⦃u v : V⦄ (h : G'.Adj u v), ribbonOfAdj G' h = rib →
      (u ∈ A → v ∉ A → ρ v - ρ u = w) ∧ (v ∈ A → u ∉ A → ρ v - ρ u = -w))
    {u v : V} (W : G'.Walk u v) :
    walkRibbonSum G' ρ rib W = ((cutIndicator A v - cutIndicator A u : ℤ) : ℝ) • w := by
  induction W with
  | nil => simp [walkRibbonSum]
  | @cons a b c hab _ ih =>
    rw [walkRibbonSum_cons, ih]
    have hiff : ribbonOfAdj G' hab = rib ↔ (a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A) := by
      rw [← hcut a b hab, mem_ribbonEdges_iff]; exact ⟨fun hr ↦ ⟨hab, hr⟩, fun ⟨_, hr⟩ ↦ hr⟩
    have hstep : @ite _ (ribbonOfAdj G' hab = rib) (Classical.propDecidable _) (ρ b - ρ a) 0 =
        ((cutIndicator A b - cutIndicator A a : ℤ) : ℝ) • w := by
      by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
      · simp [hiff, ha, hb, cutIndicator]
      · simp [hiff, ha, hb, cutIndicator, (hvec hab (hiff.mpr (Or.inl ⟨ha, hb⟩))).1 ha hb]
      · simp [hiff, ha, hb, cutIndicator, (hvec hab (hiff.mpr (Or.inr ⟨hb, ha⟩))).2 hb ha]
      · simp [hiff, ha, hb, cutIndicator]
    rw [hstep, ← add_smul]; congr 1; push_cast; ring

/-- Every ribbon walk sum vanishes on every closed walk of a P-framework. -/
theorem isPFramework_hasZeroRibbonWalkSum {G' : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hp : IsPFramework G' ρ)
    (rib : Ribbon G') {u : V} (C : G'.Walk u u) : walkRibbonSum G' ρ rib C = 0 := by
  rcases (isPFramework_def G' ρ ▸ hp).2.2 rib with ⟨A, _, _, hcut⟩
  rcases isPFramework_ribbon_vector hp rib hcut with ⟨w, _, hvec⟩
  rw [walkRibbonSum_eq_cutIndicator_smul rib hcut hvec C, sub_self, Int.cast_zero, zero_smul]

private theorem sum_walkRibbonSum_eq_sub {G' : SimpleGraph V}
    (ρ : V → EuclideanSpace ℝ (Fin 2)) {u v : V} (W : G'.Walk u v)
    {s : Finset (Ribbon G')} (hs : walkRibbons G' W ⊆ s) :
    ∑ rib ∈ s, walkRibbonSum G' ρ rib W = ρ v - ρ u := by
  classical
  induction W with
  | nil => simp
  | @cons a b c hab W ih =>
    rcases walkRibbons_cons_mem_and_sub hab W hs with ⟨hmem, hsub⟩
    simp_rw [walkRibbonSum_cons, Finset.sum_add_distrib, ih hsub]
    have hsingle : ∑ rib ∈ s, @ite _ (ribbonOfAdj G' hab = rib) (Classical.propDecidable _)
        (ρ b - ρ a) 0 = ρ b - ρ a := by simp [Finset.sum_ite_eq, hmem]
    rw [hsingle]; abel

/-- Every unbraced P-framework is walk-independent. -/
theorem isPFramework_isWalkIndependent {G' : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hp : IsPFramework G' ρ) : IsWalkIndependent G' ρ := by
  refine isWalkIndependent_def G' ρ ▸ ⟨(isPFramework_def G' ρ ▸ hp).2.1, ?_⟩
  rw [hasZeroAPWalkSum_def]; intro r u C
  have hap_eq_rib : ∀ e₁ e₂ : G'.edgeSet, APRel G' e₁ e₂ ↔ RibbonRel G' e₁ e₂ := fun _ _ ↦
    ⟨APRel.le_of_equiv (ribbonSetoid G').iseqv
      (fun _ _ ht ↦ by
        rcases (triRel_def G' _ _ ▸ ht) with ⟨_, _, _, h3, _, _⟩
        exact (isPFramework_no_threeCycle hp h3).elim)
      (fun _ _ hp' ↦ RibbonRel.of_par hp'), RibbonRel.le_apRel⟩
  obtain ⟨e₀, he₀⟩ := apClassOf_surjective G' r; let rib := ribbonOf G' e₀
  have hwalk_eq : ∀ {a b : V} (W : G'.Walk a b),
      walkClassSum G' ρ r W = walkRibbonSum G' ρ rib W := fun W ↦ by
    induction W with
    | nil => simp
    | @cons x y z hxy _ ih =>
      rw [walkClassSum_cons, walkRibbonSum_cons, ih]
      have hiff : apClassOfAdj G' hxy = r ↔ ribbonOfAdj G' hxy = rib := by
        rw [← he₀, apClassOfAdj_def, apClassOf_eq_iff, hap_eq_rib, ribbonOfAdj_def,
          ribbonOf_eq_iff]
      by_cases h : ribbonOfAdj G' hxy = rib
      · simp only [h, hiff.mpr h, ↓reduceIte]
      · simp only [h, mt hiff.mp h, ↓reduceIte]
  rw [hwalk_eq C]; exact isPFramework_hasZeroRibbonWalkSum hp rib C

end UnbracedPFramework

/-! ### Lemma 1.17: Sharp Positive Repair -/

section LemmaZeroSumPFramework

variable {V : Type*}

private def ribbonToAPClass {G G' : SimpleGraph V} (hle : G' ≤ G) : Ribbon G' → APClass G :=
  Quotient.lift
    (fun e : G'.edgeSet ↦ apClassOf G ⟨e.1, SimpleGraph.edgeSet_mono hle e.2⟩)
    (fun _ _ hrel ↦ apClassOf_eq_iff.mpr (by
      induction hrel with
      | refl => exact APRel.refl G _
      | tail _ hstep ih =>
        refine ih.trans (APRel.of_par ?_)
        rcases (parRel_def G' _ _ ▸ hstep) with ⟨u, v, w, z, h4, h1, h2⟩
        have h4' := isFourCycle_def G' u v w z ▸ h4
        exact parRel_def G _ _ ▸ ⟨u, v, w, z, isFourCycle_def G u v w z ▸
          ⟨h4'.1, h4'.2.1, hle h4'.2.2.1, hle h4'.2.2.2.1, hle h4'.2.2.2.2.1, hle h4'.2.2.2.2.2⟩,
          h1, h2⟩))
private theorem ribbonToAPClass_ofAdj {G G' : SimpleGraph V} (hle : G' ≤ G) {u v : V}
    (h : G'.Adj u v) : ribbonToAPClass hle (ribbonOfAdj G' h) = apClassOfAdj G (hle h) := by
  rw [apClassOfAdj_def]; rfl

private theorem exists_unbraced_walk_same_walkClassSum {G G' : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hbp : IsBracedPFramework G G' ρ)
    (r : APClass G) {u v : V} (W : G.Walk u v) :
    ∃ W' : G'.Walk u v,
      walkClassSum G ρ r (W'.map (SimpleGraph.Hom.ofLE hbp.le)) = walkClassSum G ρ r W := by
  have hbp' := isBracedPFramework_def G G' ρ ▸ hbp; have hle : G' ≤ G := hbp.le
  induction W with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a b c hab W ih =>
    rcases ih with ⟨W', hW'⟩
    by_cases hab' : G'.Adj a b
    · refine ⟨.cons hab' W', ?_⟩
      simp only [SimpleGraph.Walk.map_cons, walkClassSum_cons, SimpleGraph.Hom.ofLE_apply, hW']
    · rcases hbp'.2.2.2.2 a b hab hab' with ⟨x, z, h4⟩
      have h4' := isFourCycle_def G' a x b z ▸ h4
      have hax : G.Adj a x := hle h4'.2.2.1; have hxb : G.Adj x b := hle h4'.2.2.2.1
      have htri : IsThreeCycle G a x b := isThreeCycle_def G a x b ▸ ⟨hax, hxb, hab.symm⟩
      have hcl_ax : apClassOfAdj G hax = apClassOfAdj G hab := (apClassOfAdj_eq_iff G hax hab).mpr
        (APRel.of_tri (triRel_def G _ _ ▸ ⟨a, x, b, htri, Or.inl rfl,
          Or.inr (Or.inr Sym2.eq_swap)⟩))
      have hcl_xb : apClassOfAdj G hxb = apClassOfAdj G hab := (apClassOfAdj_eq_iff G hxb hab).mpr
        (APRel.of_tri (triRel_def G _ _ ▸ ⟨a, x, b, htri, Or.inr (Or.inl rfl),
          Or.inr (Or.inr Sym2.eq_swap)⟩))
      refine ⟨.cons h4'.2.2.1 (.cons h4'.2.2.2.1 W'), ?_⟩
      rw [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.map_cons]
      by_cases hr : apClassOfAdj G hab = r
      · rw [walkClassSum_cons_of_eq G ρ hax (hcl_ax.trans hr),
          walkClassSum_cons_of_eq G ρ hxb (hcl_xb.trans hr),
          walkClassSum_cons_of_eq G ρ hab hr, hW', ← add_assoc,
          show (ρ x - ρ a) + (ρ b - ρ x) = ρ b - ρ a by abel]
      · rw [walkClassSum_cons_of_ne G ρ hax (by rwa [hcl_ax]),
          walkClassSum_cons_of_ne G ρ hxb (by rwa [hcl_xb]),
          walkClassSum_cons_of_ne G ρ hab hr, hW']

private theorem walkClassSum_map_eq_sum_walkRibbonSum {G G' : SimpleGraph V} (hle : G' ≤ G)
    (ρ : V → EuclideanSpace ℝ (Fin 2)) (r : APClass G) {u v : V} (W' : G'.Walk u v)
    {s : Finset (Ribbon G')} (hs : walkRibbons G' W' ⊆ s) :
    walkClassSum G ρ r (W'.map (SimpleGraph.Hom.ofLE hle)) =
      ∑ rib ∈ s, @ite _ (ribbonToAPClass hle rib = r) (Classical.propDecidable _)
        (walkRibbonSum G' ρ rib W') 0 := by
  classical
  induction W' with
  | nil => simp
  | @cons a b c hab W' ih =>
    rcases walkRibbons_cons_mem_and_sub hab W' hs with ⟨hmem, hsub⟩
    rw [SimpleGraph.Walk.map_cons, walkClassSum_cons, ih hsub]
    have hterm : ∀ rib ∈ s,
        @ite _ (ribbonToAPClass hle rib = r) (Classical.propDecidable _)
          (walkRibbonSum G' ρ rib (.cons hab W')) 0 =
        @ite _ (ribbonToAPClass hle rib = r) (Classical.propDecidable _)
          (@ite _ (ribbonOfAdj G' hab = rib) (Classical.propDecidable _) (ρ b - ρ a) 0) 0 +
        @ite _ (ribbonToAPClass hle rib = r) (Classical.propDecidable _)
          (walkRibbonSum G' ρ rib W') 0 := fun rib _ ↦ by
      rw [walkRibbonSum_cons]; by_cases h : ribbonToAPClass hle rib = r <;> simp [h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_eq_single (ribbonOfAdj G' hab)]
    · simp only [↓reduceIte, ribbonToAPClass_ofAdj hle hab, SimpleGraph.Hom.ofLE_apply]
    · intro rib _ hne; have hne' : ribbonOfAdj G' hab ≠ rib := hne.symm
      by_cases h : ribbonToAPClass hle rib = r <;> simp [h, hne']
    · intro hnot; exact (hnot hmem).elim

/-- Every braced P-framework `(G, ρ)` has zero angle-preserving walk sums on closed walks. -/
theorem lem_zeroSumPframework_zeroSum {G G' : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hbp : IsBracedPFramework G G' ρ) : HasZeroAPWalkSum G ρ := by
  rw [hasZeroAPWalkSum_def]; intro r u C
  rcases exists_unbraced_walk_same_walkClassSum hbp r C with ⟨C', hC'⟩
  rw [← hC', walkClassSum_map_eq_sum_walkRibbonSum hbp.le ρ r C' (Finset.Subset.refl _)]
  refine Finset.sum_eq_zero fun rib _ ↦ ?_
  rw [isPFramework_hasZeroRibbonWalkSum (isBracedPFramework_def G G' ρ ▸ hbp).1 rib C']
  split_ifs <;> rfl

/-- A braced P-framework `(G, ρ)` is walk-independent whenever `ρ` is a parallelogram placement
of `G`. -/
theorem lem_zeroSumPframework_of_parallelogramPlacement {G G' : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hbp : IsBracedPFramework G G' ρ)
    (hpp : IsParallelogramPlacement G ρ) : IsWalkIndependent G ρ :=
  isWalkIndependent_def G ρ ▸ ⟨hpp, lem_zeroSumPframework_zeroSum hbp⟩

end LemmaZeroSumPFramework

/-! ### Brace-Merging Equivalence: `APRel G = BraceRel G G'` -/

section BraceMerging

variable {V : Type*}

private def xorP (P Q : Prop) : Prop := (P ∧ ¬Q) ∨ (Q ∧ ¬P)
private theorem xorP_symm {P Q : Prop} : xorP P Q → xorP Q P := Or.symm
private theorem xorP_tri {P Q R : Prop} : xorP P Q → ¬xorP R P → xorP Q R := by
  simp only [xorP]; tauto
private theorem xorP_tri_contra {P Q R : Prop} : ¬xorP P Q → ¬xorP Q R → ¬xorP R P := by
  simp only [xorP]; tauto
private theorem xorP_iff_not {P Q R : Prop} : xorP P R ↔ (xorP P Q ↔ ¬xorP Q R) := by
  simp only [xorP]; tauto
private theorem xorP_quad_step {P Q R S : Prop} :
    xorP P Q → ¬xorP R S → (xorP Q R ∧ ¬xorP S P) ∨ (¬xorP Q R ∧ xorP S P) := by
  simp only [xorP]; tauto
private theorem xorP_quad_contra {P Q R S : Prop} :
    ¬xorP P Q → ¬xorP Q R → ¬xorP S P → ¬xorP R S := by simp only [xorP]; tauto
private theorem xorP_quad_fourth {P Q R S : Prop} :
    ¬xorP P Q → xorP Q R → ¬xorP R S → xorP S P := by simp only [xorP]; tauto
private theorem xorP_eq_iff {P Q R : Prop} : (xorP P Q ↔ xorP Q R) → (P ↔ R) := by
  simp only [xorP]; tauto
private def BraceStep (G G' : SimpleGraph V) (e₁ e₂ : G.edgeSet) : Prop :=
  (∃ (h₁ : e₁.1 ∈ G'.edgeSet) (h₂ : e₂.1 ∈ G'.edgeSet), ParRel G' ⟨e₁.1, h₁⟩ ⟨e₂.1, h₂⟩) ∨
  (∃ u x v z : V, IsFourCycle G' u x v z ∧ G.Adj u v ∧
    (e₁.1 = s(u, v) ∨ e₁.1 = s(u, x) ∨ e₁.1 = s(x, v)) ∧
    (e₂.1 = s(u, v) ∨ e₂.1 = s(u, x) ∨ e₂.1 = s(x, v)))
private theorem BraceStep.symm {G G' : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (h : BraceStep G G' e₁ e₂) : BraceStep G G' e₂ e₁ :=
  h.elim (fun ⟨h₁, h₂, hp⟩ ↦ Or.inl ⟨h₂, h₁, hp.symm⟩)
    (fun ⟨u, x, v, z, h4, huv, h1, h2⟩ ↦ Or.inr ⟨u, x, v, z, h4, huv, h2, h1⟩)
private def BraceRel (G G' : SimpleGraph V) : G.edgeSet → G.edgeSet → Prop :=
  Relation.ReflTransGen (BraceStep G G')
private theorem equivalence_braceRel (G G' : SimpleGraph V) : Equivalence (BraceRel G G') :=
  ⟨fun _ ↦ .refl, fun h ↦ by
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact (Relation.ReflTransGen.single hs.symm).trans ih,
   Relation.ReflTransGen.trans⟩
private theorem ribbonRel_le_braceRel {G G' : SimpleGraph V} (hle : G' ≤ G)
    {e₁ e₂ : G'.edgeSet} (h : RibbonRel G' e₁ e₂) :
    BraceRel G G' ⟨e₁.1, SimpleGraph.edgeSet_mono hle e₁.2⟩
      ⟨e₂.1, SimpleGraph.edgeSet_mono hle e₂.2⟩ := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.trans (Relation.ReflTransGen.single (Or.inl ⟨_, _, hstep⟩))
private def RibbonBraceStep (G G' : SimpleGraph V) (r₁ r₂ : Ribbon G') : Prop :=
  ∃ (u x v z : V) (h4 : IsFourCycle G' u x v z), G.Adj u v ∧
    r₁ = ribbonOfAdj G' (isFourCycle_def G' u x v z ▸ h4).2.2.1 ∧
    r₂ = ribbonOfAdj G' (isFourCycle_def G' u x v z ▸ h4).2.2.2.1
private def RibbonBraceRel (G G' : SimpleGraph V) : Ribbon G' → Ribbon G' → Prop :=
  Relation.ReflTransGen (fun r₁ r₂ ↦ RibbonBraceStep G G' r₁ r₂ ∨ RibbonBraceStep G G' r₂ r₁)
private theorem equivalence_ribbonBraceRel (G G' : SimpleGraph V) :
    Equivalence (RibbonBraceRel G G') :=
  ⟨fun _ ↦ .refl, fun h ↦ by
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hs.symm) ih,
   Relation.ReflTransGen.trans⟩

private theorem braceRel_of_ribbonBraceRel {G G' : SimpleGraph V} (hle : G' ≤ G)
    (e₁ e₂ : G'.edgeSet) (h : RibbonBraceRel G G' (ribbonOf G' e₁) (ribbonOf G' e₂)) :
    BraceRel G G' ⟨e₁.1, SimpleGraph.edgeSet_mono hle e₁.2⟩
      ⟨e₂.1, SimpleGraph.edgeSet_mono hle e₂.2⟩ := by
  let R : Ribbon G' → Ribbon G' → Prop := fun r₁ r₂ ↦
    ∀ a b : G'.edgeSet, ribbonOf G' a = r₁ → ribbonOf G' b = r₂ →
      BraceRel G G' ⟨a.1, SimpleGraph.edgeSet_mono hle a.2⟩
        ⟨b.1, SimpleGraph.edgeSet_mono hle b.2⟩
  have hR_eqv : Equivalence R :=
    ⟨fun _ _ _ h1 h2 ↦ ribbonRel_le_braceRel hle (ribbonOf_eq_iff.mp (h1.trans h2.symm)),
     fun h12 _ _ h1 h2 ↦ (equivalence_braceRel G G').symm (h12 _ _ h2 h1),
     fun h12 h23 a c h1 h3 ↦ by
       obtain ⟨b, h2⟩ := ribbonOf_surjective G' _
       exact (equivalence_braceRel G G').trans (h12 a b h1 h2) (h23 b c h2 h3)⟩
  have hR_step : ∀ r₁ r₂, RibbonBraceStep G G' r₁ r₂ → R r₁ r₂ := by
    rintro _ _ ⟨u, x, v, z, h4, huv, rfl, rfl⟩ a b h1 h2
    have h4' := isFourCycle_def G' u x v z ▸ h4
    have hb2 : BraceRel G G' ⟨s(u, x), G.mem_edgeSet.mpr (hle h4'.2.2.1)⟩
        ⟨s(x, v), G.mem_edgeSet.mpr (hle h4'.2.2.2.1)⟩ :=
      Relation.ReflTransGen.single
        (Or.inr ⟨u, x, v, z, h4, huv, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩)
    exact (ribbonRel_le_braceRel hle (ribbonOf_eq_iff.mp h1)).trans
      (hb2.trans (ribbonRel_le_braceRel hle (ribbonOf_eq_iff.mp h2.symm)))
  have hmain : ∀ r₁ r₂, RibbonBraceRel G G' r₁ r₂ → R r₁ r₂ := fun r₁ r₂ hr ↦ by
    induction hr with
    | refl => exact hR_eqv.refl _
    | tail _ hstep ih =>
      exact hstep.elim (fun hs ↦ hR_eqv.trans ih (hR_step _ _ hs))
        (fun hs ↦ hR_eqv.trans ih (hR_eqv.symm (hR_step _ _ hs)))
  exact hmain _ _ h e₁ e₂ rfl rfl

private theorem eq_of_forall_mem_bipartition_iff {G' : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hp : IsPFramework G' ρ) (A : Ribbon G' → Set V)
    (hcut : ∀ rib u v, G'.Adj u v → (s(u, v) ∈ ribbonEdges G' rib ↔ xorP (u ∈ A rib) (v ∈ A rib)))
    {u v : V} (hsame : ∀ rib : Ribbon G', u ∈ A rib ↔ v ∈ A rib) : u = v := by
  have hp' := isPFramework_def G' ρ ▸ hp; obtain ⟨W⟩ := hp'.1 u v
  have hsub : ρ v - ρ u = 0 := by
    rw [← sum_walkRibbonSum_eq_sub ρ W (Finset.Subset.refl _)]
    refine Finset.sum_eq_zero fun rib _ ↦ ?_
    rcases isPFramework_ribbon_vector hp rib (hcut rib) with ⟨w, _, hvec⟩
    rw [walkRibbonSum_eq_cutIndicator_smul rib (hcut rib) hvec W]
    have hci : cutIndicator (A rib) v = cutIndicator (A rib) u := by
      simp only [cutIndicator]
      by_cases hu : u ∈ A rib
      · simp [hu, (hsame rib).mp hu]
      · have hv : v ∉ A rib := fun h ↦ hu ((hsame rib).mpr h); simp [hu, hv]
    rw [hci, sub_self, Int.cast_zero, zero_smul]
  exact ((isParallelogramPlacement_def G' ρ ▸ hp'.2.1).1) (sub_eq_zero.mp hsub).symm

/-- Every P-framework `(G', ρ)` with finitely many angle-preserving classes has finitely many
vertices, because ribbon bipartition cuts separate all distinct vertices and `Ribbon G'` injects
into `APClass G'`. -/
theorem isPFramework_finite_of_finite_apClass {G' : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hp : IsPFramework G' ρ) [Finite (APClass G')] :
    Finite V := by
  have hap_eq_rib : ∀ e₁ e₂ : G'.edgeSet, APRel G' e₁ e₂ ↔ RibbonRel G' e₁ e₂ := fun _ _ ↦
    ⟨APRel.le_of_equiv (ribbonSetoid G').iseqv
      (fun _ _ ht ↦ by
        rcases (triRel_def G' _ _ ▸ ht) with ⟨_, _, _, h3, _, _⟩
        exact (isPFramework_no_threeCycle hp h3).elim)
      (fun _ _ hp' ↦ RibbonRel.of_par hp'), RibbonRel.le_apRel⟩
  let toAP : Ribbon G' → APClass G' :=
    Quotient.lift (apClassOf G') (fun _ _ h ↦ apClassOf_eq_iff.mpr h.le_apRel)
  have htoAP_inj : Function.Injective toAP :=
    Quotient.ind₂ fun e₁ e₂ h ↦ ribbonOf_eq_iff.mpr ((hap_eq_rib e₁ e₂).mp (apClassOf_eq_iff.mp h))
  have : Finite (Ribbon G') := Finite.of_injective toAP htoAP_inj
  choose A _ _ hcut using (isPFramework_def G' ρ ▸ hp).2.2
  have hcut' : ∀ rib u v, G'.Adj u v →
      (s(u, v) ∈ ribbonEdges G' rib ↔ xorP (u ∈ A rib) (v ∈ A rib)) := hcut
  let sep : V → (Ribbon G' → Prop) := fun v rib ↦ v ∈ A rib
  have hsep_inj : Function.Injective sep := fun u v huv ↦
    eq_of_forall_mem_bipartition_iff hp A hcut' fun rib ↦ by
      have h := congrFun huv rib; simp only [sep] at h; exact h.to_iff
  exact Finite.of_injective sep hsep_inj

private theorem braced_edge_sep_info {G G' : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hbp : IsBracedPFramework G G' ρ) (hle : G' ≤ G) (A : Ribbon G' → Set V)
    (hcut : ∀ rib u v, G'.Adj u v → (s(u, v) ∈ ribbonEdges G' rib ↔ xorP (u ∈ A rib) (v ∈ A rib)))
    {u v : V} (huv : G.Adj u v) :
    (∃ r : Ribbon G', xorP (u ∈ A r) (v ∈ A r)) ∧
    (∀ r₁ r₂ : Ribbon G', xorP (u ∈ A r₁) (v ∈ A r₁) → xorP (u ∈ A r₂) (v ∈ A r₂) →
      RibbonBraceRel G G' r₁ r₂) ∧
    (∀ r : Ribbon G', xorP (u ∈ A r) (v ∈ A r) → ∀ e' : G'.edgeSet, ribbonOf G' e' = r →
      BraceRel G G' ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
        ⟨e'.1, SimpleGraph.edgeSet_mono hle e'.2⟩) := by
  have hbp' := isBracedPFramework_def G G' ρ ▸ hbp
  have hcut' : ∀ {a b : V} (hab : G'.Adj a b) (r : Ribbon G'),
      xorP (a ∈ A r) (b ∈ A r) ↔ r = ribbonOfAdj G' hab := fun hab r ↦ by
    rw [← hcut r _ _ hab, mem_ribbonEdges_iff]
    exact ⟨fun ⟨_, hr⟩ ↦ hr.symm, fun hr ↦ ⟨hab, hr.symm⟩⟩
  by_cases huv' : G'.Adj u v
  · refine ⟨⟨ribbonOfAdj G' huv', (hcut' huv' _).mpr rfl⟩,
      fun r₁ r₂ h1 h2 ↦ by rw [(hcut' huv' r₁).mp h1, (hcut' huv' r₂).mp h2]; exact .refl,
      fun r hr e' he' ↦ ribbonRel_le_braceRel hle
        (ribbonOf_eq_iff.mp ((ribbonOfAdj_def G' huv').symm.trans
          (((hcut' huv' r).mp hr).symm.trans he'.symm)))⟩
  · rcases hbp'.2.2.2.2 u v huv huv' with ⟨x, z, h4⟩
    have h4' := isFourCycle_def G' u x v z ▸ h4
    let r₁ := ribbonOfAdj G' h4'.2.2.1; let r₂ := ribbonOfAdj G' h4'.2.2.2.1
    have hr12_ne : r₁ ≠ r₂ := fun heq ↦ by
      have hndp := isPFramework_isNonDegenerateParallelogram hbp'.1 h4
      have hother := hndp.other_sides; rw [isNonDegenerateParallelogram_def] at hndp
      rcases isPFramework_ribbon_vec_pm hbp'.1 h4'.2.2.1 h4'.2.2.2.1
          ((ribbonOfAdj_eq_iff G' _ _).mp heq) with hvec | hvec <;> rw [hother] at hvec
      · exact hndp.2 (by rw [hvec, det2_self])
      · exact hndp.2 (by rw [hvec, det2_neg_right, det2_self, neg_zero])
    have hsep_uv : ∀ r, xorP (u ∈ A r) (v ∈ A r) ↔ r = r₁ ∨ r = r₂ := fun r ↦ by
      rw [xorP_iff_not (Q := x ∈ A r), hcut' h4'.2.2.1 r, hcut' h4'.2.2.2.1 r]
      exact ⟨fun h ↦ by by_cases hr1 : r = r₁; exacts [Or.inl hr1, Or.inr (by tauto)],
        by rintro (rfl | rfl)
           · exact ⟨fun _ ↦ hr12_ne, fun _ ↦ rfl⟩
           · exact ⟨fun h ↦ absurd h.symm hr12_ne, fun h ↦ absurd rfl h⟩⟩
    have hrb12 : RibbonBraceRel G G' r₁ r₂ :=
      Relation.ReflTransGen.single (Or.inl ⟨u, x, v, z, h4, huv, rfl, rfl⟩)
    refine ⟨⟨r₁, (hsep_uv r₁).mpr (Or.inl rfl)⟩, fun a b ha hb ↦ ?_, fun r hr e' he' ↦ ?_⟩
    · rcases (hsep_uv a).mp ha with rfl | rfl <;> rcases (hsep_uv b).mp hb with rfl | rfl <;>
        first | exact .refl | exact hrb12 | exact (equivalence_ribbonBraceRel G G').symm hrb12
    · let eux' : G'.edgeSet := ⟨s(u, x), G'.mem_edgeSet.mpr h4'.2.2.1⟩
      have hb_ux : BraceRel G G' ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
          ⟨eux'.1, SimpleGraph.edgeSet_mono hle eux'.2⟩ :=
        Relation.ReflTransGen.single
          (Or.inr ⟨u, x, v, z, h4, huv, Or.inl rfl, Or.inr (Or.inl rfl)⟩)
      have hrb : RibbonBraceRel G G' (ribbonOf G' eux') (ribbonOf G' e') := by
        rw [he']; rcases (hsep_uv r).mp hr with rfl | rfl; exacts [.refl, hrb12]
      exact hb_ux.trans (braceRel_of_ribbonBraceRel hle eux' e' hrb)

/-- In any braced P-framework `(G, G', ρ)`, `APRel G` refines `BraceRel G G'`. -/
private theorem apRel_le_braceRel {G G' : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hbp : IsBracedPFramework G G' ρ) {e₁ e₂ : G.edgeSet} (h : APRel G e₁ e₂) :
    BraceRel G G' e₁ e₂ := by
  have hp : IsPFramework G' ρ := (isBracedPFramework_def G G' ρ ▸ hbp).1; have hle := hbp.le
  choose A _ _ hcut using (isPFramework_def G' ρ ▸ hp).2.2
  have hinfo := fun {u v} (huv : G.Adj u v) ↦ braced_edge_sep_info hbp hle A hcut huv
  have hbrace_of_rb : ∀ {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
      {r₁ r₂ : Ribbon G'}, xorP (u₁ ∈ A r₁) (v₁ ∈ A r₁) → xorP (u₂ ∈ A r₂) (v₂ ∈ A r₂) →
      RibbonBraceRel G G' r₁ r₂ →
      BraceRel G G' ⟨s(u₁, v₁), G.mem_edgeSet.mpr h₁⟩ ⟨s(u₂, v₂), G.mem_edgeSet.mpr h₂⟩ := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ r₁ r₂ hs1 hs2 hrb
    obtain ⟨e₁', he₁'⟩ := ribbonOf_surjective G' r₁
    obtain ⟨e₂', he₂'⟩ := ribbonOf_surjective G' r₂
    exact ((hinfo h₁).2.2 r₁ hs1 e₁' he₁').trans
      ((braceRel_of_ribbonBraceRel hle e₁' e₂' (by rw [he₁', he₂']; exact hrb)).trans
        ((equivalence_braceRel G G').symm ((hinfo h₂).2.2 r₂ hs2 e₂' he₂')))
  refine APRel.le_of_equiv (equivalence_braceRel G G') ?_ ?_ h
  · intro ea eb htri
    rcases (triRel_def G ea eb ▸ htri) with ⟨u, v, w, h3, ha, hb⟩
    have h3' := isThreeCycle_def G u v w ▸ h3
    have htri_pair : ∀ {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x),
        BraceRel G G' ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ ⟨s(z, x), G.mem_edgeSet.mpr hzx⟩ := by
      intro x y z hxy hyz hzx; by_contra hnot
      rcases (hinfo hxy).1 with ⟨r₁, hr₁⟩
      have hr₁_yz := xorP_tri hr₁ (fun hs ↦ hnot (hbrace_of_rb hxy hzx hr₁ hs .refl))
      rcases (hinfo hzx).1 with ⟨q, hq⟩
      exact xorP_tri_contra (fun hs ↦ hnot (hbrace_of_rb hxy hzx hs hq .refl))
        (fun hs ↦ hnot (hbrace_of_rb hxy hzx hr₁ hq ((hinfo hyz).2.1 r₁ q hr₁_yz hs))) hq
    have h_uv_wu := htri_pair h3'.1 h3'.2.1 h3'.2.2
    have h_vw_uv := htri_pair h3'.2.1 h3'.2.2 h3'.1
    have heqv := equivalence_braceRel G G'
    let euv : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr h3'.1⟩
    have hside : ∀ e : G.edgeSet, e.1 = s(u, v) ∨ e.1 = s(v, w) ∨ e.1 = s(w, u) →
        BraceRel G G' e euv := fun e he ↦ by
      rcases he with h1 | h1 | h1
      · rw [show e = euv from Subtype.ext h1]; exact heqv.refl _
      · rw [show e = ⟨s(v, w), G.mem_edgeSet.mpr h3'.2.1⟩ from Subtype.ext h1]; exact h_vw_uv
      · rw [show e = ⟨s(w, u), G.mem_edgeSet.mpr h3'.2.2⟩ from Subtype.ext h1]
        exact heqv.symm h_uv_wu
    exact heqv.trans (hside ea ha) (heqv.symm (hside eb hb))
  · intro ea eb hpar
    rcases (parRel_def G ea eb ▸ hpar) with ⟨u, v, w, z, h4, ha, hb⟩
    have h4' := isFourCycle_def G u v w z ▸ h4
    have h1 := h4'.2.2.1; have h2 := h4'.2.2.2.1
    have h3 := h4'.2.2.2.2.1; have h4e := h4'.2.2.2.2.2
    rw [show ea = ⟨s(u, v), G.mem_edgeSet.mpr h1⟩ from Subtype.ext ha,
      show eb = ⟨s(w, z), G.mem_edgeSet.mpr h3⟩ from Subtype.ext hb]
    by_contra hnot
    have hdisj13 : ∀ r, xorP (u ∈ A r) (v ∈ A r) → ¬xorP (w ∈ A r) (z ∈ A r) :=
      fun r hr1 hr3 ↦ hnot (hbrace_of_rb h1 h3 hr1 hr3 .refl)
    have hcontra : (∀ r, xorP (v ∈ A r) (w ∈ A r) → ¬xorP (w ∈ A r) (z ∈ A r)) →
        (∀ r, xorP (z ∈ A r) (u ∈ A r) → ¬xorP (w ∈ A r) (z ∈ A r)) → False := fun h23 h43 ↦ by
      rcases (hinfo h3).1 with ⟨q, hq3⟩
      exact xorP_quad_contra (fun s ↦ hdisj13 q s hq3) (fun s ↦ h23 q s hq3)
        (fun s ↦ h43 q s hq3) hq3
    have h23_m : ∀ r, xorP (u ∈ A r) (v ∈ A r) → xorP (v ∈ A r) (w ∈ A r) →
        ∀ q, xorP (v ∈ A q) (w ∈ A q) → ¬xorP (w ∈ A q) (z ∈ A q) :=
      fun r hr1 hr2 q hq2 hq3 ↦ hnot (hbrace_of_rb h1 h3 hr1 hq3 ((hinfo h2).2.1 r q hr2 hq2))
    have h43_m : ∀ r, xorP (u ∈ A r) (v ∈ A r) → xorP (z ∈ A r) (u ∈ A r) →
        ∀ q, xorP (z ∈ A q) (u ∈ A q) → ¬xorP (w ∈ A q) (z ∈ A q) :=
      fun r hr1 hr4 q hq4 hq3 ↦ hnot (hbrace_of_rb h1 h3 hr1 hq3 ((hinfo h4e).2.1 r q hr4 hq4))
    by_cases hsub2 : ∀ r, xorP (u ∈ A r) (v ∈ A r) → xorP (v ∈ A r) (w ∈ A r)
    · rcases (hinfo h1).1 with ⟨r₁, hr₁⟩
      have h23 := h23_m r₁ hr₁ (hsub2 r₁ hr₁)
      have hex_p : ∃ p, xorP (v ∈ A p) (w ∈ A p) ∧ ¬xorP (u ∈ A p) (v ∈ A p) := by
        by_contra hall; push Not at hall
        exact h4'.1 (eq_of_forall_mem_bipartition_iff hp A hcut fun r ↦
          xorP_eq_iff ⟨hsub2 r, hall r⟩)
      rcases hex_p with ⟨p, hp2, hp1⟩
      have hp4 := xorP_quad_fourth hp1 hp2 (h23 p hp2)
      exact hcontra h23 fun q hq4 hq3 ↦ hnot (hbrace_of_rb h1 h3 hr₁ hq3
        ((equivalence_ribbonBraceRel G G').trans
          ((hinfo h2).2.1 r₁ p (hsub2 r₁ hr₁) hp2) ((hinfo h4e).2.1 p q hp4 hq4)))
    · by_cases hsub4 : ∀ r, xorP (u ∈ A r) (v ∈ A r) → xorP (z ∈ A r) (u ∈ A r)
      · rcases (hinfo h1).1 with ⟨r₁, hr₁⟩
        have h43 := h43_m r₁ hr₁ (hsub4 r₁ hr₁)
        have hex_p : ∃ p, xorP (z ∈ A p) (u ∈ A p) ∧ ¬xorP (u ∈ A p) (v ∈ A p) := by
          by_contra hall; push Not at hall
          exact h4'.2.1 (eq_of_forall_mem_bipartition_iff hp A hcut fun r ↦
            (xorP_eq_iff ⟨hall r, hsub4 r⟩).symm)
        rcases hex_p with ⟨p, hp4, hp1⟩
        have hp2 := xorP_symm (xorP_quad_fourth (fun h ↦ hp1 (xorP_symm h)) (xorP_symm hp4)
          (fun h ↦ h43 p hp4 (xorP_symm h)))
        exact hcontra (fun q hq2 hq3 ↦ hnot (hbrace_of_rb h1 h3 hr₁ hq3
          ((equivalence_ribbonBraceRel G G').trans
            ((hinfo h4e).2.1 r₁ p (hsub4 r₁ hr₁) hp4) ((hinfo h2).2.1 p q hp2 hq2)))) h43
      · push Not at hsub2 hsub4
        rcases hsub2 with ⟨r₂, hr₂_1, hr₂_n2⟩; rcases hsub4 with ⟨r₁, hr₁_1, hr₁_n4⟩
        exact hcontra
          (h23_m r₁ hr₁_1 ((xorP_quad_step hr₁_1 (hdisj13 r₁ hr₁_1)).elim
            And.left fun h ↦ (hr₁_n4 h.2).elim))
          (h43_m r₂ hr₂_1 ((xorP_quad_step hr₂_1 (hdisj13 r₂ hr₂_1)).elim
            (fun h ↦ (hr₂_n2 h.1).elim) And.right))

private def ContinuousFlex.ofLE {G' G : SimpleGraph V} (hle : G' ≤ G)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (f : ContinuousFlex G ρ) : ContinuousFlex G' ρ where
  ε := f.ε; ε_pos := f.ε_pos; path := f.path
  continuousOn_path := f.continuousOn_path; path_zero := f.path_zero
  isPlacement t ht := isPlacement_def G' (f.path t) ▸
    fun _ _ h' ↦ (isPlacement_def G (f.path t) ▸ f.isPlacement t ht) (hle h')
  equivalent t ht := fun _ _ h' ↦ f.equivalent t ht (hle h')

private theorem apRel_le_constAngleRel_of_bracedPFramework {G G' : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hbp : IsBracedPFramework G G' ρ)
    (f : ContinuousFlex G ρ) {e₁ e₂ : G.edgeSet} (h : APRel G e₁ e₂) :
    ConstAngleRel G ρ f e₁ e₂ := by
  have hbp' := isBracedPFramework_def G G' ρ ▸ hbp; have hle := hbp.le
  have hbrace := apRel_le_braceRel hbp h; clear h
  induction hbrace with
  | refl => exact (equivalence_constAngleRel G ρ f).refl _
  | @tail ea eb _ hstep ih =>
    refine (equivalence_constAngleRel G ρ f).trans ih ?_
    rcases hstep with ⟨_, _, hpar⟩ | ⟨u, x, v, z, h4, huv, h1, h2⟩
    · have hrel' := parRel_le_constAngleRel
        ((isParallelogramPlacement_def G' ρ ▸ (isPFramework_def G' ρ ▸ hbp'.1).2.1).2)
        (f.ofLE hle) hpar
      rw [constAngleRel_def] at hrel' ⊢; exact hrel'
    · have h4' := isFourCycle_def G' u x v z ▸ h4
      have hmap : ∀ {e : Sym2 V}, (e = s(u, v) ∨ e = s(u, x) ∨ e = s(x, v)) →
          (e = s(u, x) ∨ e = s(x, v) ∨ e = s(v, u)) := fun he ↦
        he.elim (fun h ↦ Or.inr (Or.inr (h.trans Sym2.eq_swap)))
          (fun h ↦ h.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))
      exact triRel_le_constAngleRel f (triRel_def G _ _ ▸ ⟨u, x, v,
        isThreeCycle_def G u x v ▸ ⟨hle h4'.2.2.1, hle h4'.2.2.2.1, huv.symm⟩, hmap h1, hmap h2⟩)

private theorem infConstAngleRel_of_nondeg_threeCycle {G : SimpleGraph V}
    {ρ φ : V → EuclideanSpace ℝ (Fin 2)} (hplace : IsPlacement G ρ)
    (hφ : φ ∈ EuclideanGeometry.infinitesimalFlexSubmodule G ρ)
    {u v w : V} (h3 : IsThreeCycle G u v w) (hnd : IsNonDegenerateTriangle ρ u v w) :
    InfConstAngleRel G ρ φ ⟨s(u, v), G.mem_edgeSet.mpr (isThreeCycle_def G u v w ▸ h3).1⟩
      ⟨s(v, w), G.mem_edgeSet.mpr (isThreeCycle_def G u v w ▸ h3).2.1⟩ ∧
    InfConstAngleRel G ρ φ ⟨s(u, v), G.mem_edgeSet.mpr (isThreeCycle_def G u v w ▸ h3).1⟩
      ⟨s(w, u), G.mem_edgeSet.mpr (isThreeCycle_def G u v w ▸ h3).2.2⟩ := by
  have h3' := isThreeCycle_def G u v w ▸ h3
  have hnd' := isNonDegenerateTriangle_def ρ u v w ▸ hnd
  let R := EuclideanGeometry.planarRotationMotion
  have hang : ∀ {a b : V} (hab : G.Adj a b), ∃ α : ℝ, φ a - φ b = α • R (ρ a - ρ b) := fun hab ↦
    (inner_eq_zero_iff_exists_smul_rot (sub_ne_zero.mpr ((isPlacement_def G ρ ▸ hplace) hab))).mp
      (EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff.mp hφ _ _ hab)
  rcases hang h3'.1 with ⟨α, hα⟩; rcases hang h3'.2.1 with ⟨γ, hγ⟩
  rcases hang h3'.2.2.symm with ⟨β, hβ⟩
  have hlin : (α - γ) • R (ρ u - ρ v) + (γ - β) • R (ρ u - ρ w) = 0 := by
    have h1 : φ v - φ w = γ • R (ρ u - ρ w) - γ • R (ρ u - ρ v) := by
      rw [← smul_sub, ← planarRotationMotion_sub, show (ρ u - ρ w) - (ρ u - ρ v) = ρ v - ρ w by
        abel]; exact hγ
    have hsum : (φ u - φ v) + (φ v - φ w) = φ u - φ w := by abel
    rw [hα, h1, hβ] at hsum; rw [sub_smul, sub_smul]
    exact sub_eq_zero.mp (by rw [← hsum]; abel)
  have hdet_R : det2 (R (ρ u - ρ v)) (R (ρ u - ρ w)) ≠ 0 := by
    rwa [show det2 (R (ρ u - ρ v)) (R (ρ u - ρ w)) = det2 (ρ v - ρ u) (ρ w - ρ u) by
      simp only [R, det2_def, PiLp.sub_apply, EuclideanGeometry.planarRotationMotion_apply_zero,
        EuclideanGeometry.planarRotationMotion_apply_one]; ring]
  have hαγ : α = γ := sub_eq_zero.mp ((mul_eq_zero.mp (by
    simpa only [det2_add_left, det2_smul_left, det2_self, mul_zero, add_zero, det2_zero_left]
      using congrArg (fun x ↦ det2 x (R (ρ u - ρ w))) hlin)).resolve_right hdet_R)
  have hγβ : γ = β := sub_eq_zero.mp ((mul_eq_zero.mp (by
    simpa only [det2_add_right, det2_smul_right, det2_self, mul_zero, zero_add, det2_zero_right]
      using congrArg (fun x ↦ det2 (R (ρ u - ρ v)) x) hlin)).resolve_right hdet_R)
  refine ⟨(infConstAngleRel_mk_iff_same_angVel hplace hφ h3'.1 h3'.2.1).mpr ⟨α, hα, hαγ ▸ hγ⟩,
    (infConstAngleRel_mk_iff_same_angVel hplace hφ h3'.1 h3'.2.2).mpr ⟨α, hα, ?_⟩⟩
  rw [show φ w - φ u = -(φ u - φ w) by abel, show ρ w - ρ u = -(ρ u - ρ w) by abel,
    planarRotationMotion_neg, smul_neg, hβ, hαγ, hγβ]

private theorem apRel_le_infConstAngleRel_of_bracedPFramework {G G' : SimpleGraph V}
    {ρ φ : V → EuclideanSpace ℝ (Fin 2)} (hbp : IsBracedPFramework G G' ρ)
    (hφ : φ ∈ EuclideanGeometry.infinitesimalFlexSubmodule G ρ)
    {e₁ e₂ : G.edgeSet} (h : APRel G e₁ e₂) : InfConstAngleRel G ρ φ e₁ e₂ := by
  have hbp' := isBracedPFramework_def G G' ρ ▸ hbp; have hle := hbp.le
  have hplace := hbp.isPlacement; have hplace' := isPlacement_of_injective G' hbp.injective
  have hφ' : φ ∈ EuclideanGeometry.infinitesimalFlexSubmodule G' ρ :=
    EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff.mpr fun u v huv ↦
      EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff.mp hφ u v (hle huv)
  have hbrace := apRel_le_braceRel hbp h; clear h
  induction hbrace with
  | refl => exact (equivalence_infConstAngleRel hplace hφ).refl _
  | @tail ea eb _ hstep ih =>
    refine (equivalence_infConstAngleRel hplace hφ).trans ih ?_
    rcases hstep with ⟨h1, h2, hpar⟩ | ⟨u, x, v, z, h4, huv, h1, h2⟩
    · have hrel' := parRel_le_infConstAngleRel hplace' hφ'
        ((isParallelogramPlacement_def G' ρ ▸ (isPFramework_def G' ρ ▸ hbp'.1).2.1).2)
        (fun _ _ _ h3 ↦ (isPFramework_no_threeCycle hbp'.1 h3).elim) hpar
      rcases ea with ⟨ea_val, _⟩; rcases eb with ⟨eb_val, _⟩
      induction ea_val using Sym2.ind with | _ a₁ b₁ =>
      induction eb_val using Sym2.ind with | _ a₂ b₂ =>
        have ha' : G'.Adj a₁ b₁ := G'.mem_edgeSet.mp h1
        have hb' : G'.Adj a₂ b₂ := G'.mem_edgeSet.mp h2
        rw [infConstAngleRel_mk_iff ha' hb'] at hrel'
        exact (infConstAngleRel_mk_iff (hle ha') (hle hb')).mpr hrel'
    · have h4' := isFourCycle_def G' u x v z ▸ h4
      have hndp := isPFramework_isNonDegenerateParallelogram hbp'.1 h4
      have hnd_tri : IsNonDegenerateTriangle ρ u x v := by
        rw [isNonDegenerateTriangle_def,
          show ρ v - ρ u = (ρ x - ρ u) + (ρ z - ρ u) by
            rw [show ρ v - ρ u = (ρ x - ρ u) + (ρ v - ρ x) by abel, hndp.other_sides],
          det2_add_right, det2_self, zero_add]
        exact (isNonDegenerateParallelogram_def ρ u x v z ▸ hndp).2
      rcases infConstAngleRel_of_nondeg_threeCycle hplace hφ
        (isThreeCycle_def G u x v ▸ ⟨hle h4'.2.2.1, hle h4'.2.2.2.1, huv.symm⟩) hnd_tri with
        ⟨hux_xv, hux_vu⟩
      have heqv := equivalence_infConstAngleRel hplace hφ
      let eux : G.edgeSet := ⟨s(u, x), G.mem_edgeSet.mpr (hle h4'.2.2.1)⟩
      have hside : ∀ e : G.edgeSet, e.1 = s(u, v) ∨ e.1 = s(u, x) ∨ e.1 = s(x, v) →
          InfConstAngleRel G ρ φ e eux := fun e he ↦ by
        rcases he with h1 | h1 | h1
        · rw [show e = ⟨s(v, u), G.mem_edgeSet.mpr huv.symm⟩ from
            Subtype.ext (h1.trans Sym2.eq_swap)]; exact heqv.symm hux_vu
        · rw [show e = eux from Subtype.ext h1]; exact heqv.refl _
        · rw [show e = ⟨s(x, v), G.mem_edgeSet.mpr (hle h4'.2.2.2.1)⟩ from Subtype.ext h1]
          exact heqv.symm hux_xv
      exact heqv.trans (hside ea h1) (heqv.symm (hside eb h2))

end BraceMerging

/-! ### Zero-Sum Flexibility and Cartesian Product Constructions (Corollary 1.18) -/

section CorollaryPFrameworks

private noncomputable def zsPotential {V : Type*} (G : SimpleGraph V)
    (ρ : V → EuclideanSpace ℝ (Fin 2)) (hconn : G.Connected) (u₀ : V) (r : APClass G) (v : V) :
    EuclideanSpace ℝ (Fin 2) := walkClassSum G ρ r (hconn u₀ v).some
private theorem zsPotential_eq {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hzero : HasZeroAPWalkSum G ρ)
    (u₀ : V) (r : APClass G) {v : V} (W : G.Walk u₀ v) :
    zsPotential G ρ hconn u₀ r v = walkClassSum G ρ r W :=
  (hasZeroAPWalkSum_iff_walk_indep G ρ).mp hzero r u₀ v (hconn u₀ v).some W
private theorem zsPotential_sub_of_eq {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hzero : HasZeroAPWalkSum G ρ)
    (u₀ : V) {r : APClass G} {u v : V} (huv : G.Adj u v) (hr : apClassOfAdj G huv = r) :
    zsPotential G ρ hconn u₀ r v - zsPotential G ρ hconn u₀ r u = ρ v - ρ u := by
  obtain ⟨W⟩ := hconn u₀ u
  rw [zsPotential_eq hconn hzero u₀ r (W.append (.cons huv .nil)),
    zsPotential_eq hconn hzero u₀ r W, walkClassSum_append,
    walkClassSum_cons_of_eq G ρ huv hr, walkClassSum_nil, add_zero, add_sub_cancel_left]
private theorem zsPotential_sub_of_ne {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hzero : HasZeroAPWalkSum G ρ)
    (u₀ : V) {r : APClass G} {u v : V} (huv : G.Adj u v) (hr : apClassOfAdj G huv ≠ r) :
    zsPotential G ρ hconn u₀ r v - zsPotential G ρ hconn u₀ r u = 0 := by
  obtain ⟨W⟩ := hconn u₀ u
  rw [zsPotential_eq hconn hzero u₀ r (W.append (.cons huv .nil)),
    zsPotential_eq hconn hzero u₀ r W, walkClassSum_append,
    walkClassSum_cons_of_ne G ρ huv hr, walkClassSum_nil, add_zero, sub_self]

private noncomputable def zsSingleFlex {V : Type*} (G : SimpleGraph V)
    (ρ : V → EuclideanSpace ℝ (Fin 2)) (hconn : G.Connected) (u₀ : V) (r₁ : APClass G)
    (s : ℝ) (v : V) : EuclideanSpace ℝ (Fin 2) :=
  ρ v + (rot2D s (zsPotential G ρ hconn u₀ r₁ v) - zsPotential G ρ hconn u₀ r₁ v)
private theorem zsSingleFlex_sub_of_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hzero : HasZeroAPWalkSum G ρ)
    (u₀ : V) (r₁ : APClass G) (s : ℝ) {u v : V} (huv : G.Adj u v) :
    zsSingleFlex G ρ hconn u₀ r₁ s v - zsSingleFlex G ρ hconn u₀ r₁ s u =
      @ite _ (apClassOfAdj G huv = r₁) (Classical.propDecidable _)
        (rot2D s (ρ v - ρ u)) (ρ v - ρ u) := by
  rw [show zsSingleFlex G ρ hconn u₀ r₁ s v - zsSingleFlex G ρ hconn u₀ r₁ s u =
      (ρ v - ρ u) + (rot2D s (zsPotential G ρ hconn u₀ r₁ v - zsPotential G ρ hconn u₀ r₁ u) -
        (zsPotential G ρ hconn u₀ r₁ v - zsPotential G ρ hconn u₀ r₁ u)) by
    simp only [zsSingleFlex, map_sub]; abel]
  by_cases hr : apClassOfAdj G huv = r₁
  · rw [zsPotential_sub_of_eq hconn hzero u₀ huv hr]; simp only [hr, ↓reduceIte]; abel
  · rw [zsPotential_sub_of_ne hconn hzero u₀ huv hr, map_zero]; simp only [hr, ↓reduceIte]; abel

private theorem inner_rot2D_ne_self_of_pos_small {v₀ v₁ : EuclideanSpace ℝ (Fin 2)}
    (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ s ∈ Set.Ioo (0 : ℝ) δ, ⟪v₀, rot2D s v₁⟫_ℝ ≠ ⟪v₀, v₁⟫_ℝ := by
  have hrot : ∀ θ : ℝ, ⟪v₀, rot2D θ v₁⟫_ℝ - ⟪v₀, v₁⟫_ℝ =
      (Real.cos θ - 1) * ⟪v₀, v₁⟫_ℝ - Real.sin θ * det2 v₀ v₁ := fun θ ↦ by
    rw [rot2D_eq_cos_smul_add_sin_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, inner_planarRotationMotion_right]; ring
  by_cases hdet : det2 v₀ v₁ = 0
  · have hin : ⟪v₀, v₁⟫_ℝ ≠ 0 := by
      rcases (det2_eq_zero_iff_exists_smul hv₁).mp hdet with ⟨c, rfl⟩
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact mul_ne_zero (fun h0 ↦ hv₀ (by rw [h0, zero_smul]))
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₁))
    refine ⟨Real.pi, Real.pi_pos, fun s hs hEq ↦ ?_⟩
    have hsub := hrot s; rw [hEq, sub_self, hdet, mul_zero, sub_zero] at hsub
    have hcos1 := sub_eq_zero.mp ((mul_eq_zero.mp hsub.symm).resolve_right hin)
    have hlt :=
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hs.1.le, hs.2.le⟩ hs.1
    rw [Real.cos_zero] at hlt; linarith
  · let M : ℝ := |⟪v₀, v₁⟫_ℝ| + 1
    let δ : ℝ := min (Real.pi / 2) (|det2 v₀ v₁| / (2 * M))
    refine ⟨δ, lt_min (by positivity) (div_pos (abs_pos.mpr hdet) (by positivity)),
      fun s hs hEq ↦ ?_⟩
    have hsub := hrot s; rw [hEq, sub_self] at hsub
    have hs_pi2 : s < Real.pi / 2 := lt_of_lt_of_le hs.2 (min_le_left _ _)
    have hsin_pos : 0 < Real.sin s :=
      Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [Real.pi_pos])
    have hsin_le : Real.sin s ≤ s := by
      have h := Real.abs_sin_le_abs (x := s); rwa [abs_of_pos hsin_pos, abs_of_pos hs.1] at h
    have h1mcos : |Real.cos s - 1| ≤ Real.sin s ^ 2 := by
      have hcos_nn := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos], (lt_of_lt_of_le hs.2 (min_le_left _ _)).le⟩
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one s)), neg_sub]
      nlinarith [Real.cos_sq_add_sin_sq s]
    have hEq_abs : Real.sin s * |det2 v₀ v₁| = |Real.cos s - 1| * |⟪v₀, v₁⟫_ℝ| := by
      have habs := congrArg abs
        (show Real.sin s * det2 v₀ v₁ = (Real.cos s - 1) * ⟪v₀, v₁⟫_ℝ by linarith)
      rwa [abs_mul, abs_mul, abs_of_pos hsin_pos] at habs
    have h1 := mul_le_mul h1mcos (show |⟪v₀, v₁⟫_ℝ| ≤ M by simp only [M]; linarith)
      (abs_nonneg _) (sq_nonneg _)
    have h2 : Real.sin s * M < |det2 v₀ v₁| := by
      have hM : 0 < M := by positivity
      have h3 := (lt_div_iff₀ (show (0 : ℝ) < 2 * M by positivity)).mp
        (lt_of_lt_of_le hs.2 (min_le_right _ _)); nlinarith
    have hlt := lt_of_le_of_lt h1
      (by rw [sq, mul_assoc]; exact mul_lt_mul_of_pos_left h2 hsin_pos)
    linarith

private theorem twoAPclassesImplyFlex_of_zeroSum {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hinj : Function.Injective ρ) (hzero : HasZeroAPWalkSum G ρ)
    (hnt : Nontrivial (APClass G)) : IsFlexible G ρ := by
  rcases hnt with ⟨⟨r₀, r₁, hrne⟩⟩
  obtain ⟨⟨e₀_val, he₀⟩, hr₀⟩ := apClassOf_surjective G r₀
  obtain ⟨⟨e₁_val, he₁⟩, hr₁⟩ := apClassOf_surjective G r₁
  induction e₀_val using Sym2.ind with | _ a₀ b₀ =>
  induction e₁_val using Sym2.ind with | _ a₁ b₁ =>
    have hadj₀ : G.Adj a₀ b₀ := G.mem_edgeSet.mp he₀
    have hadj₁ : G.Adj a₁ b₁ := G.mem_edgeSet.mp he₁
    have hc₀ : apClassOfAdj G hadj₀ = r₀ := by rw [apClassOfAdj_def]; exact hr₀
    have hc₁ : apClassOfAdj G hadj₁ = r₁ := by rw [apClassOfAdj_def]; exact hr₁
    rcases inner_rot2D_ne_self_of_pos_small
        (sub_ne_zero.mpr (fun h ↦ G.ne_of_adj hadj₀ (hinj h).symm))
        (sub_ne_zero.mpr (fun h ↦ G.ne_of_adj hadj₁ (hinj h).symm)) with ⟨δ, hδ_pos, hδ⟩
    let f : ContinuousFlex G ρ :=
      { ε := δ, ε_pos := hδ_pos, path := zsSingleFlex G ρ hconn a₀ r₁
        continuousOn_path := (continuous_pi fun v ↦ continuous_const.add
          ((continuous_rot2D_apply (zsPotential G ρ hconn a₀ r₁ v)).sub
            continuous_const)).continuousOn
        path_zero := by ext v : 1; simp [zsSingleFlex]
        isPlacement := fun s _ ↦ isPlacement_def G _ ▸ fun u v huv hEq ↦ by
          have hsub := zsSingleFlex_sub_of_adj hconn hzero a₀ r₁ s huv
          rw [hEq, sub_self] at hsub
          by_cases hr : apClassOfAdj G huv = r₁
          · simp only [hr, ↓reduceIte] at hsub
            have h0 := congrArg norm hsub; rw [norm_zero, (rot2D s).norm_map] at h0
            exact G.ne_of_adj huv (hinj (sub_eq_zero.mp (norm_eq_zero.mp h0.symm)).symm)
          · simp only [hr, ↓reduceIte] at hsub
            exact G.ne_of_adj huv (hinj (sub_eq_zero.mp hsub.symm).symm)
        equivalent := fun s _ u v huv ↦ by
          have hsub := zsSingleFlex_sub_of_adj hconn hzero a₀ r₁ s huv.symm
          by_cases hr : apClassOfAdj G huv.symm = r₁
          · simp only [hr, ↓reduceIte] at hsub; rw [hsub, (rot2D s).norm_map]
          · simp only [hr, ↓reduceIte] at hsub; rw [hsub] }
    refine isFlexible_def G ρ ▸ ⟨f, ContinuousFlex.isNontrivial_def f ▸ fun s hs hcong ↦ ?_⟩
    have hpol := (EuclideanGeometry.areFrameworkCongruent_iff_inner_sub_eq a₀).mp hcong
    have hin : ⟪ρ b₀ - ρ a₀, ρ b₁ - ρ a₁⟫_ℝ =
        ⟪f.path s b₀ - f.path s a₀, f.path s b₁ - f.path s a₁⟫_ℝ := by
      rw [show ρ b₁ - ρ a₁ = (ρ b₁ - ρ a₀) - (ρ a₁ - ρ a₀) by abel,
        show f.path s b₁ - f.path s a₁ =
          (f.path s b₁ - f.path s a₀) - (f.path s a₁ - f.path s a₀) by abel,
        inner_sub_right (ρ b₀ - ρ a₀), inner_sub_right (f.path s b₀ - f.path s a₀),
        hpol b₀ b₁, hpol b₀ a₁]
    have h0 : f.path s b₀ - f.path s a₀ = ρ b₀ - ρ a₀ := by
      change zsSingleFlex G ρ hconn a₀ r₁ s b₀ - zsSingleFlex G ρ hconn a₀ r₁ s a₀ = _
      rw [zsSingleFlex_sub_of_adj hconn hzero a₀ r₁ s hadj₀, hc₀]; simp only [hrne, ↓reduceIte]
    have h1 : f.path s b₁ - f.path s a₁ = rot2D s (ρ b₁ - ρ a₁) := by
      change zsSingleFlex G ρ hconn a₀ r₁ s b₁ - zsSingleFlex G ρ hconn a₀ r₁ s a₁ = _
      rw [zsSingleFlex_sub_of_adj hconn hzero a₀ r₁ s hadj₁, hc₁]; simp only [↓reduceIte]
    rw [h0, h1] at hin; exact hδ s hs hin.symm

private theorem twoAPclassesImplyInfFlex_of_zeroSum {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hinj : Function.Injective ρ) (hzero : HasZeroAPWalkSum G ρ)
    (hnt : Nontrivial (APClass G)) : IsInfinitesimallyFlexible G ρ := by
  rw [isInfinitesimallyFlexible_iff_exists]
  obtain ⟨u₀⟩ := hconn.nonempty; rcases hnt with ⟨⟨r, r', hrne⟩⟩
  let R := EuclideanGeometry.planarRotationMotion
  let φ : V → EuclideanSpace ℝ (Fin 2) := fun w ↦ R (zsPotential G ρ hconn u₀ r w)
  refine ⟨φ, EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff.mpr fun u v huv ↦ ?_, ?_⟩
  · simp only [φ, R, ← planarRotationMotion_sub]
    by_cases hr : apClassOfAdj G huv.symm = r
    · rw [zsPotential_sub_of_eq hconn hzero u₀ huv.symm hr, inner_planarRotationMotion_right,
        det2_self, neg_zero]
    · rw [zsPotential_sub_of_ne hconn hzero u₀ huv.symm hr, planarRotationMotion_zero,
        inner_zero_right]
  · obtain ⟨⟨e₁, he₁⟩, hr1⟩ := apClassOf_surjective G r
    obtain ⟨⟨e₂, he₂⟩, hr2⟩ := apClassOf_surjective G r'
    rw [mem_trivialFlexSubmodule_plane_iff]; rintro ⟨α, b, htriv⟩
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      have h1 : G.Adj u₁ v₁ := G.mem_edgeSet.mp he₁; have h2 : G.Adj u₂ v₂ := G.mem_edgeSet.mp he₂
      have hc1 : apClassOfAdj G h1 = r := by rw [apClassOfAdj_def]; exact hr1
      have hc2 : apClassOfAdj G h2 = r' := by rw [apClassOfAdj_def]; exact hr2
      have htr : ∀ x y : V, φ y - φ x = α • R (ρ y - ρ x) := fun x y ↦ by
        rw [htriv y, htriv x, add_sub_add_right_eq_sub, ← smul_sub, ← planarRotationMotion_sub]
      have hdiff1 : φ v₁ - φ u₁ = R (ρ v₁ - ρ u₁) := by
        simp only [φ, R, ← planarRotationMotion_sub]
        rw [zsPotential_sub_of_eq hconn hzero u₀ h1 hc1]
      have hα1 : α = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by
        simp only [R] at htr hdiff1
        rw [sub_smul, one_smul, ← htr u₁ v₁, ← hdiff1, sub_self])).resolve_right
        (fun h0 ↦ sub_ne_zero.mpr (fun h ↦ G.ne_of_adj h1 (hinj h).symm)
          ((planarRotationMotion_eq_zero_iff _).mp h0)))
      have hdiff2 : φ v₂ - φ u₂ = 0 := by
        simp only [φ, R, ← planarRotationMotion_sub]
        rw [zsPotential_sub_of_ne hconn hzero u₀ h2 (hc2.symm ▸ hrne.symm),
          planarRotationMotion_zero]
      have htr2 := htr u₂ v₂; rw [hdiff2, hα1, one_smul] at htr2
      exact sub_ne_zero.mpr (fun h ↦ G.ne_of_adj h2 (hinj h).symm)
        ((planarRotationMotion_eq_zero_iff _).mp htr2.symm)

private theorem isNontrivialSubgraphOfBoxProd_of_zeroSum {V : Type u} {G : SimpleGraph V}
    [Finite (APClass G)] (hconn : G.Connected) {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hinj : Function.Injective ρ) (hzero : HasZeroAPWalkSum G ρ) :
    IsNontrivialSubgraphOfBoxProd G (Nat.card (APClass G)) := by
  let del (r : APClass G) := G.deleteEdges (apClassEdges G r)
  have hdel_zero : ∀ (r : APClass G) {a b : V} (W : (del r).Walk a b),
      walkClassSum G ρ r (W.map (SimpleGraph.Hom.ofLE (G.deleteEdges_le _))) = 0 := by
    intro r a b W; induction W with
    | nil => simp
    | @cons _ _ _ hxy _ ih =>
      have hxy' := SimpleGraph.deleteEdges_adj.mp hxy
      rw [SimpleGraph.Walk.map_cons, walkClassSum_cons_of_ne G ρ hxy'.1
        (fun heq ↦ hxy'.2 (mem_apClassEdges_iff.mpr ⟨hxy'.1, heq⟩)), ih]
  have hsep_vert : ∀ {u v : V}, u ≠ v → ∃ r : APClass G, ¬(del r).Reachable u v := by
    intro u v huv; obtain ⟨W⟩ := hconn u v
    have hex : ∃ r ∈ walkAPClasses G W, walkClassSum G ρ r W ≠ 0 := by
      by_contra hall; push Not at hall
      exact sub_ne_zero.mpr (fun h ↦ huv (hinj h).symm)
        ((sum_walkClassSum_eq_sub G ρ W (Finset.Subset.refl _)).symm.trans
          (Finset.sum_eq_zero hall))
    rcases hex with ⟨r, _, hr_ne⟩
    refine ⟨r, fun hreach ↦ ?_⟩; obtain ⟨Wdel⟩ := hreach.symm
    have hclosed := (hasZeroAPWalkSum_def G ρ ▸ hzero) r u
      (W.append (Wdel.map (SimpleGraph.Hom.ofLE (G.deleteEdges_le _))))
    rw [walkClassSum_append, hdel_zero r Wdel, add_zero] at hclosed; exact hr_ne hclosed
  have hsep_edge : ∀ {u v : V} (huv : G.Adj u v), ¬(del (apClassOfAdj G huv)).Reachable u v := by
    intro u v huv hreach; obtain ⟨Wdel⟩ := hreach.symm; let r := apClassOfAdj G huv
    have hclosed := (hasZeroAPWalkSum_def G ρ ▸ hzero) r u (SimpleGraph.Walk.cons huv
      (Wdel.map (SimpleGraph.Hom.ofLE (G.deleteEdges_le _))))
    rw [walkClassSum_cons_of_eq G ρ huv rfl, hdel_zero r Wdel, add_zero] at hclosed
    exact G.ne_of_adj huv (hinj (sub_eq_zero.mp hclosed).symm)
  have hfin : Fintype (APClass G) := Fintype.ofFinite (APClass G)
  let e : Fin (Nat.card (APClass G)) ≃ APClass G :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := APClass G)).symm).symm
  let W : Fin (Nat.card (APClass G)) → Type u := fun i ↦ (del (e i)).ConnectedComponent
  let Q : ∀ i : Fin (Nat.card (APClass G)), SimpleGraph (W i) := fun i ↦ apQuotientGraph G (e i)
  let h : G →g GraphCartesianProduct Q :=
    { toFun := fun v i ↦ (del (e i)).connectedComponentMk v
      map_rel' := fun {u v} huv ↦ by
        rw [graphCartesianProduct_adj]
        let j := e.symm (apClassOfAdj G huv)
        have hej : e j = apClassOfAdj G huv := e.apply_symm_apply _
        refine ⟨j, (apQuotientGraph_adj G (e j)).mpr
            ⟨fun hEq ↦ ?_, u, v, huv, hej.symm, rfl, rfl⟩,
          fun i hij ↦ SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
            (SimpleGraph.deleteEdges_adj.mpr ⟨huv, fun hmem ↦ ?_⟩)⟩
        · have hreach := SimpleGraph.ConnectedComponent.eq.mp hEq
          rw [hej] at hreach; exact hsep_edge huv hreach
        · rcases mem_apClassEdges_iff.mp hmem with ⟨_, hr⟩
          exact hij (e.injective (hr.symm.trans hej.symm)) }
  refine isNontrivialSubgraphOfBoxProd_def G (Nat.card (APClass G)) ▸ ⟨W, Q, h, ?_, ?_⟩
  · intro u v hEq; by_contra huv; rcases hsep_vert huv with ⟨r, hnotreach⟩
    have hi : (del (e (e.symm r))).connectedComponentMk u =
        (del (e (e.symm r))).connectedComponentMk v := congrFun hEq (e.symm r)
    rw [Equiv.apply_symm_apply] at hi; exact hnotreach (SimpleGraph.ConnectedComponent.eq.mp hi)
  · intro i
    obtain ⟨⟨edge_val, hedge⟩, hr⟩ := apClassOf_surjective G (e i)
    induction edge_val using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp hedge
      refine ⟨u, v, fun hEq ↦ ?_⟩
      have hreach := SimpleGraph.ConnectedComponent.eq.mp hEq
      have hri : apClassOfAdj G huv = e i := by rw [apClassOfAdj_def]; exact hr
      rw [← hri] at hreach; exact hsep_edge huv hreach

/-- For every braced P-framework `(G, G', ρ)` (without assuming `IsParallelogramPlacement G ρ`,
non-degenerate 3-cycles, or finiteness of `V`), `(G, ρ)` is infinitesimally flexible iff `G` has
at least two angle-preserving classes. -/
theorem cor_Pframeworks_infFlex_iff {V : Type*} {G G' : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hbp : IsBracedPFramework G G' ρ) :
    IsInfinitesimallyFlexible G ρ ↔ Nontrivial (APClass G) := by
  constructor
  · intro hinf; rw [isInfinitesimallyFlexible_iff_exists] at hinf
    rcases hinf with ⟨φ, hφ_mem, hφ_nontriv⟩
    rcases exists_not_infConstAngleRel_of_not_mem_trivial hbp.connected hbp.isPlacement
        hφ_mem hφ_nontriv with ⟨e₁, e₂, hnot⟩
    exact ⟨⟨apClassOf G e₁, apClassOf G e₂, fun heq ↦
      hnot (apRel_le_infConstAngleRel_of_bracedPFramework hbp hφ_mem (apClassOf_eq_iff.mp heq))⟩⟩
  · exact twoAPclassesImplyInfFlex_of_zeroSum hbp.connected hbp.injective
      (lem_zeroSumPframework_zeroSum hbp)

/-- Any braced P-framework with at least two angle-preserving classes is continuously flexible. -/
theorem cor_Pframeworks_twoAP_implies_flex {V : Type*} {G G' : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hbp : IsBracedPFramework G G' ρ)
    (hnt : Nontrivial (APClass G)) : IsFlexible G ρ :=
  twoAPclassesImplyFlex_of_zeroSum hbp.connected hbp.injective
    (lem_zeroSumPframework_zeroSum hbp) hnt

/-- For every finite braced P-framework `(G, G', ρ)` (without assuming
`IsParallelogramPlacement G ρ`), `(G, ρ)` is continuously flexible iff `G` has at least two
angle-preserving classes. -/
theorem cor_Pframeworks_flex_iff {V : Type*} [Finite V] {G G' : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hbp : IsBracedPFramework G G' ρ) :
    IsFlexible G ρ ↔ Nontrivial (APClass G) := by
  constructor
  · intro hflex; rcases (isFlexible_def G ρ ▸ hflex) with ⟨f, hnontriv⟩
    rcases exists_not_constAngleRel_of_isNontrivial hbp.connected hnontriv with ⟨e₁, e₂, hnot⟩
    exact ⟨⟨apClassOf G e₁, apClassOf G e₂, fun heq ↦
      hnot (apRel_le_constAngleRel_of_bracedPFramework hbp f (apClassOf_eq_iff.mp heq))⟩⟩
  · exact cor_Pframeworks_twoAP_implies_flex hbp

/-- Every braced P-framework with finitely many angle-preserving classes is a non-trivial subgraph
of the Cartesian product of `Nat.card (APClass G)` graphs. -/
theorem cor_Pframeworks_boxProd {V : Type u} {G G' : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hbp : IsBracedPFramework G G' ρ)
    [Finite (APClass G)] :
    IsNontrivialSubgraphOfBoxProd G (Nat.card (APClass G)) :=
  isNontrivialSubgraphOfBoxProd_of_zeroSum hbp.connected hbp.injective
    (lem_zeroSumPframework_zeroSum hbp)

/-- Combined characterization for a finite braced P-framework `(G, G', ρ)`. -/
theorem cor_Pframeworks {V : Type u} [Finite V] {G G' : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hbp : IsBracedPFramework G G' ρ) :
    (IsFlexible G ρ ↔ Nontrivial (APClass G)) ∧
    (IsInfinitesimallyFlexible G ρ ↔ Nontrivial (APClass G)) ∧
    (IsInfinitesimallyFlexible G ρ ↔ IsFlexible G ρ) ∧
    (2 ≤ Nat.card (APClass G) → IsNontrivialSubgraphOfBoxProd G (Nat.card (APClass G))) := by
  have : Finite (APClass G) := Finite.of_surjective _ (apClassOf_surjective G)
  have hflex := cor_Pframeworks_flex_iff hbp; have hinf := cor_Pframeworks_infFlex_iff hbp
  exact ⟨hflex, hinf, hinf.trans hflex.symm, fun _ ↦ cor_Pframeworks_boxProd hbp⟩

end CorollaryPFrameworks

end Papers.arxiv_2305_01570
