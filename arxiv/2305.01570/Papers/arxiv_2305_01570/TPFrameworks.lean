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

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Logic.Relation
public import Papers.arxiv_2305_01570.Defs

/-!
# TP-Frameworks and Walk-Independence

This module formalizes Subsection 1.4 of Grasegger and Legerský's *Flexibility and rigidity of
frameworks consisting of triangles and parallelograms* (`arXiv:2305.01570v2`):

* Abstract simplicial complex 1-skeleton (`oneSkeleton`), walks (`ComplexWalk`), elementary
  triangle moves (`ComplexMoveOmit`, `ComplexMoveStep`), homotopy (`ComplexWalkHomotopic`), and
  simple connectedness (`IsSimplyConnectedComplex`), including basepoint independence
  (Definitions 1.19–1.21).
* The 2-dimensional abstract simplicial complex `tpComplex G` ($\square\!\triangle(G)$) and
  TP-frameworks `IsTPFramework` (Definition 1.22).
* Proof that every TP-framework is walk-independent (`lem_zeroSumAPclass`, Lemma 1.23), proved
  under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_01570

/-! ### Simplicial Complex Walks, Homotopy, and Simple Connectedness -/

section SimplicialComplexWalks

variable {V : Type*}

/-- Two vertices `u` and `v` span a face of `X` of dimension at most `1` (meaning `{u, v} ∈ X`). -/
@[nolint defsWithUnderscore]
def IsComplexEdge (X : AbstractSimplicialComplex V) (u v : V) : Prop :=
  ∃ s ∈ X.faces, ∀ x, x ∈ s ↔ x = u ∨ x = v

theorem isComplexEdge_def (X : AbstractSimplicialComplex V) (u v : V) :
    IsComplexEdge X u v = (∃ s ∈ X.faces, ∀ x, x ∈ s ↔ x = u ∨ x = v) := by rfl

theorem isComplexEdge_refl (X : AbstractSimplicialComplex V) (u : V) :
    IsComplexEdge X u u :=
  ⟨{u}, X.singleton_mem u, fun x ↦ by simp⟩

theorem IsComplexEdge.symm {X : AbstractSimplicialComplex V} {u v : V}
    (h : IsComplexEdge X u v) : IsComplexEdge X v u := by
  rcases h with ⟨s, hs, hmem⟩
  exact ⟨s, hs, fun x ↦ by rw [hmem, or_comm]⟩

theorem isComplexEdge_iff_pair_mem [DecidableEq V] (X : AbstractSimplicialComplex V) (u v : V) :
    IsComplexEdge X u v ↔ ({u, v} : Finset V) ∈ X.faces := by
  constructor
  · rintro ⟨s, hs, hmem⟩
    have hEq : s = {u, v} := Finset.ext fun x ↦ by simp [hmem]
    rwa [← hEq]
  · intro hmem
    exact ⟨{u, v}, hmem, fun x ↦ by simp⟩

/-- Three vertices `u`, `v`, `w` span a face of `X` of dimension at most `2`
(meaning `{u, v, w} ∈ X`). -/
@[nolint defsWithUnderscore]
def IsComplexTriangle (X : AbstractSimplicialComplex V) (u v w : V) : Prop :=
  ∃ s ∈ X.faces, ∀ x, x ∈ s ↔ x = u ∨ x = v ∨ x = w

theorem isComplexTriangle_def (X : AbstractSimplicialComplex V) (u v w : V) :
    IsComplexTriangle X u v w = (∃ s ∈ X.faces, ∀ x, x ∈ s ↔ x = u ∨ x = v ∨ x = w) := by rfl

theorem isComplexTriangle_iff_triple_mem [DecidableEq V] (X : AbstractSimplicialComplex V)
    (u v w : V) : IsComplexTriangle X u v w ↔ ({u, v, w} : Finset V) ∈ X.faces := by
  constructor
  · rintro ⟨s, hs, hmem⟩
    have hEq : s = {u, v, w} := Finset.ext fun x ↦ by simp [hmem]
    rwa [← hEq]
  · intro hmem
    exact ⟨{u, v, w}, hmem, fun x ↦ by simp⟩

theorem isComplexTriangle_of_edge_left {X : AbstractSimplicialComplex V} {u v : V}
    (h : IsComplexEdge X u v) : IsComplexTriangle X u u v := by
  rcases h with ⟨s, hs, hmem⟩
  exact ⟨s, hs, fun x ↦ by rw [hmem]; tauto⟩

theorem isComplexTriangle_of_edge_right {X : AbstractSimplicialComplex V} {u v : V}
    (h : IsComplexEdge X u v) : IsComplexTriangle X u v v := by
  rcases h with ⟨s, hs, hmem⟩
  exact ⟨s, hs, fun x ↦ by rw [hmem]; tauto⟩

theorem isComplexTriangle_of_edge_outer {X : AbstractSimplicialComplex V} {u v : V}
    (h : IsComplexEdge X u v) : IsComplexTriangle X u v u := by
  rcases h with ⟨s, hs, hmem⟩
  exact ⟨s, hs, fun x ↦ by rw [hmem]; tauto⟩

/-- The 1-skeleton of an abstract simplicial complex `X` as a simple graph on `V`. -/
@[nolint defsWithUnderscore]
def oneSkeleton (X : AbstractSimplicialComplex V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ IsComplexEdge X u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] theorem oneSkeleton_adj (X : AbstractSimplicialComplex V) (u v : V) :
    (oneSkeleton X).Adj u v ↔ u ≠ v ∧ IsComplexEdge X u v := by rfl

/-- A walk `(u₀, u₁, ..., uₙ)` (`n ≥ 1`) in an abstract simplicial complex `X`, where consecutive
vertices satisfy `{uᵢ₋₁, uᵢ} ∈ X` (allowing `uᵢ₋₁ = uᵢ`). -/
inductive ComplexWalk (X : AbstractSimplicialComplex V) : V → V → Type _ where
  | step {u v : V} (h : IsComplexEdge X u v) : ComplexWalk X u v
  | cons {u v w : V} (h : IsComplexEdge X u v) (W : ComplexWalk X v w) : ComplexWalk X u w

/-- The trivial closed walk `(u, u)` based at a vertex `u`. -/
@[nolint defsWithUnderscore]
def trivialClosedWalk (X : AbstractSimplicialComplex V) (u : V) : ComplexWalk X u u :=
  .step (isComplexEdge_refl X u)

/-- Concatenation of walks in `X`: `(u₀, ..., uₘ)` followed by `(uₘ, ..., uₘ₊ₙ)`. -/
@[nolint defsWithUnderscore]
def ComplexWalk.append {X : AbstractSimplicialComplex V} :
    ∀ {u v w : V}, ComplexWalk X u v → ComplexWalk X v w → ComplexWalk X u w
  | _, _, _, .step h, W₂ => .cons h W₂
  | _, _, _, .cons h W₁, W₂ => .cons h (W₁.append W₂)

@[simp] theorem ComplexWalk.step_append {X : AbstractSimplicialComplex V} {u v w : V}
    (h : IsComplexEdge X u v) (W : ComplexWalk X v w) :
    (ComplexWalk.step h).append W = ComplexWalk.cons h W := by rfl

@[simp] theorem ComplexWalk.cons_append {X : AbstractSimplicialComplex V} {u v w z : V}
    (h : IsComplexEdge X u v) (W₁ : ComplexWalk X v w) (W₂ : ComplexWalk X w z) :
    (ComplexWalk.cons h W₁).append W₂ = ComplexWalk.cons h (W₁.append W₂) := by rfl

theorem ComplexWalk.append_assoc {X : AbstractSimplicialComplex V} {a b c d : V}
    (W₁ : ComplexWalk X a b) (W₂ : ComplexWalk X b c) (W₃ : ComplexWalk X c d) :
    (W₁.append W₂).append W₃ = W₁.append (W₂.append W₃) := by
  induction W₁ with
  | step h => rfl
  | cons h W ih => simp only [cons_append, ih]

/-- Reversal of a walk in `X`. -/
@[nolint defsWithUnderscore]
def ComplexWalk.reverse {X : AbstractSimplicialComplex V} :
    ∀ {u v : V}, ComplexWalk X u v → ComplexWalk X v u
  | _, _, .step h => .step h.symm
  | _, _, .cons h W => W.reverse.append (.step h.symm)

/-- Convert a graph walk in the 1-skeleton of `X` to a walk in `X`. -/
@[nolint defsWithUnderscore]
def oneSkeletonWalkToComplexWalk {X : AbstractSimplicialComplex V} :
    ∀ {u v : V}, (oneSkeleton X).Walk u v → ComplexWalk X u v
  | u, _, .nil => trivialClosedWalk X u
  | _, _, .cons h W => .cons h.2 (oneSkeletonWalkToComplexWalk W)

/-- An elementary omission move on a walk in `X`: omitting an interior vertex `uᵢ` when
`{uᵢ₋₁, uᵢ, uᵢ₊₁}` is a face of `X`. -/
inductive ComplexMoveOmit (X : AbstractSimplicialComplex V) :
    ∀ {u v : V}, ComplexWalk X u v → ComplexWalk X u v → Prop where
  | head_step {u v w : V} (huv : IsComplexEdge X u v) (hvw : IsComplexEdge X v w)
      (huw : IsComplexEdge X u w) (htri : IsComplexTriangle X u v w) :
      ComplexMoveOmit X (.cons huv (.step hvw)) (.step huw)
  | head_cons {u v w z : V} (huv : IsComplexEdge X u v) (hvw : IsComplexEdge X v w)
      (huw : IsComplexEdge X u w) (htri : IsComplexTriangle X u v w)
      (W : ComplexWalk X w z) :
      ComplexMoveOmit X (.cons huv (.cons hvw W)) (.cons huw W)
  | tail {u v w : V} (huv : IsComplexEdge X u v) {W₁ W₂ : ComplexWalk X v w}
      (h : ComplexMoveOmit X W₁ W₂) :
      ComplexMoveOmit X (.cons huv W₁) (.cons huv W₂)

/-- A single move or inverse move on walks in `X`. -/
@[nolint defsWithUnderscore]
def ComplexMoveStep (X : AbstractSimplicialComplex V) {u v : V}
    (W₁ W₂ : ComplexWalk X u v) : Prop :=
  ComplexMoveOmit X W₁ W₂ ∨ ComplexMoveOmit X W₂ W₁

theorem complexMoveStep_def (X : AbstractSimplicialComplex V) {u v : V}
    (W₁ W₂ : ComplexWalk X u v) :
    ComplexMoveStep X W₁ W₂ = (ComplexMoveOmit X W₁ W₂ ∨ ComplexMoveOmit X W₂ W₁) := by rfl

/-- Homotopy of walks with the same endpoints in `X`: the equivalence relation generated by
elementary moves and their inverses. -/
@[nolint defsWithUnderscore]
def ComplexWalkHomotopic (X : AbstractSimplicialComplex V) {u v : V}
    (W₁ W₂ : ComplexWalk X u v) : Prop :=
  Relation.EqvGen (ComplexMoveStep X) W₁ W₂

theorem complexWalkHomotopic_def (X : AbstractSimplicialComplex V) {u v : V}
    (W₁ W₂ : ComplexWalk X u v) :
    ComplexWalkHomotopic X W₁ W₂ = Relation.EqvGen (ComplexMoveStep X) W₁ W₂ := by rfl

theorem ComplexWalkHomotopic.refl {X : AbstractSimplicialComplex V} {u v : V}
    (W : ComplexWalk X u v) : ComplexWalkHomotopic X W W :=
  Relation.EqvGen.refl W

theorem ComplexWalkHomotopic.symm {X : AbstractSimplicialComplex V} {u v : V}
    {W₁ W₂ : ComplexWalk X u v} (h : ComplexWalkHomotopic X W₁ W₂) :
    ComplexWalkHomotopic X W₂ W₁ :=
  Relation.EqvGen.symm _ _ h

theorem ComplexWalkHomotopic.trans {X : AbstractSimplicialComplex V} {u v : V}
    {W₁ W₂ W₃ : ComplexWalk X u v} (h₁ : ComplexWalkHomotopic X W₁ W₂)
    (h₂ : ComplexWalkHomotopic X W₂ W₃) : ComplexWalkHomotopic X W₁ W₃ :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

theorem ComplexWalkHomotopic.of_omit {X : AbstractSimplicialComplex V} {u v : V}
    {W₁ W₂ : ComplexWalk X u v} (h : ComplexMoveOmit X W₁ W₂) :
    ComplexWalkHomotopic X W₁ W₂ :=
  Relation.EqvGen.rel _ _ (Or.inl h)

private lemma complexMoveOmit_append_right {X : AbstractSimplicialComplex V} {u v w : V}
    {W₁ W₁' : ComplexWalk X u v} (h : ComplexMoveOmit X W₁ W₁') (W₂ : ComplexWalk X v w) :
    ComplexMoveOmit X (W₁.append W₂) (W₁'.append W₂) := by
  induction h with
  | head_step huv hvw huw htri =>
    exact ComplexMoveOmit.head_cons huv hvw huw htri W₂
  | head_cons huv hvw huw htri W =>
    exact ComplexMoveOmit.head_cons huv hvw huw htri (W.append W₂)
  | tail huv _ ih =>
    exact ComplexMoveOmit.tail huv (ih W₂)

private lemma complexMoveOmit_append_left {X : AbstractSimplicialComplex V} {u v w : V}
    (W₁ : ComplexWalk X u v) {W₂ W₂' : ComplexWalk X v w} (h : ComplexMoveOmit X W₂ W₂') :
    ComplexMoveOmit X (W₁.append W₂) (W₁.append W₂') := by
  induction W₁ with
  | step huv => exact ComplexMoveOmit.tail huv h
  | cons huv _ ih => exact ComplexMoveOmit.tail huv (ih h)

theorem ComplexWalkHomotopic.append_right {X : AbstractSimplicialComplex V} {u v w : V}
    {W₁ W₁' : ComplexWalk X u v} (h : ComplexWalkHomotopic X W₁ W₁') (W₂ : ComplexWalk X v w) :
    ComplexWalkHomotopic X (W₁.append W₂) (W₁'.append W₂) := by
  induction h with
  | rel _ _ hstep =>
    rcases hstep with ho | ho
    · exact ComplexWalkHomotopic.of_omit (complexMoveOmit_append_right ho W₂)
    · exact (ComplexWalkHomotopic.of_omit (complexMoveOmit_append_right ho W₂)).symm
  | refl _ => exact ComplexWalkHomotopic.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem ComplexWalkHomotopic.append_left {X : AbstractSimplicialComplex V} {u v w : V}
    (W₁ : ComplexWalk X u v) {W₂ W₂' : ComplexWalk X v w} (h : ComplexWalkHomotopic X W₂ W₂') :
    ComplexWalkHomotopic X (W₁.append W₂) (W₁.append W₂') := by
  induction h with
  | rel _ _ hstep =>
    rcases hstep with ho | ho
    · exact ComplexWalkHomotopic.of_omit (complexMoveOmit_append_left W₁ ho)
    · exact (ComplexWalkHomotopic.of_omit (complexMoveOmit_append_left W₁ ho)).symm
  | refl _ => exact ComplexWalkHomotopic.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem ComplexWalkHomotopic.trivial_append {X : AbstractSimplicialComplex V} {u v : V}
    (W : ComplexWalk X u v) :
    ComplexWalkHomotopic X ((trivialClosedWalk X u).append W) W := by
  cases W with
  | step huv =>
    exact ComplexWalkHomotopic.of_omit
      (ComplexMoveOmit.head_step (isComplexEdge_refl X u) huv huv
        (isComplexTriangle_of_edge_left huv))
  | cons huv W' =>
    exact ComplexWalkHomotopic.of_omit
      (ComplexMoveOmit.head_cons (isComplexEdge_refl X u) huv huv
        (isComplexTriangle_of_edge_left huv) W')

theorem ComplexWalkHomotopic.append_trivial {X : AbstractSimplicialComplex V} {u v : V}
    (W : ComplexWalk X u v) :
    ComplexWalkHomotopic X (W.append (trivialClosedWalk X v)) W := by
  induction W with
  | step huv =>
    exact ComplexWalkHomotopic.of_omit
      (ComplexMoveOmit.head_step huv (isComplexEdge_refl X _) huv
        (isComplexTriangle_of_edge_right huv))
  | cons huv _ ih =>
    exact ComplexWalkHomotopic.append_left (.step huv) ih

theorem ComplexWalkHomotopic.reverse_append_self {X : AbstractSimplicialComplex V} {u v : V}
    (P : ComplexWalk X u v) :
    ComplexWalkHomotopic X (P.reverse.append P) (trivialClosedWalk X v) := by
  induction P with
  | step huv =>
    exact ComplexWalkHomotopic.of_omit
      (ComplexMoveOmit.head_step huv.symm huv (isComplexEdge_refl X _)
        (isComplexTriangle_of_edge_outer huv.symm))
  | cons huv Q ih =>
    rename_i a b c
    change ComplexWalkHomotopic X ((Q.reverse.append (.step huv.symm)).append (.cons huv Q))
      (trivialClosedWalk X c)
    rw [ComplexWalk.append_assoc, ComplexWalk.step_append]
    have hstep : ComplexWalkHomotopic X
        (ComplexWalk.cons huv.symm (ComplexWalk.cons huv Q))
        ((trivialClosedWalk X b).append Q) :=
      ComplexWalkHomotopic.of_omit
        (ComplexMoveOmit.head_cons huv.symm huv (isComplexEdge_refl X b)
          (isComplexTriangle_of_edge_outer huv.symm) Q)
    exact (ComplexWalkHomotopic.append_left Q.reverse
      (hstep.trans (ComplexWalkHomotopic.trivial_append Q))).trans ih

/-- An abstract simplicial complex `X` is simply connected if its 1-skeleton is connected and every
closed walk based at any vertex `u` is homotopic to the trivial closed walk `(u, u)`. -/
@[nolint defsWithUnderscore]
def IsSimplyConnectedComplex (X : AbstractSimplicialComplex V) : Prop :=
  (oneSkeleton X).Connected ∧
    ∀ (u : V) (W : ComplexWalk X u u), ComplexWalkHomotopic X W (trivialClosedWalk X u)

theorem isSimplyConnectedComplex_def (X : AbstractSimplicialComplex V) :
    IsSimplyConnectedComplex X =
      ((oneSkeleton X).Connected ∧
        ∀ (u : V) (W : ComplexWalk X u u), ComplexWalkHomotopic X W (trivialClosedWalk X u)) := by
  rfl

/-- Simple connectedness is independent of the choice of basepoint `u₀`. -/
theorem isSimplyConnectedComplex_iff_exists_basepoint (X : AbstractSimplicialComplex V) :
    IsSimplyConnectedComplex X ↔
      (oneSkeleton X).Connected ∧
        ∃ u₀ : V, ∀ W : ComplexWalk X u₀ u₀, ComplexWalkHomotopic X W (trivialClosedWalk X u₀) := by
  constructor
  · rintro ⟨hconn, hall⟩
    obtain ⟨u₀⟩ := hconn.nonempty
    exact ⟨hconn, u₀, hall u₀⟩
  · rintro ⟨hconn, u₀, hu₀⟩
    refine ⟨hconn, fun u W ↦ ?_⟩
    obtain ⟨gP⟩ := hconn.preconnected u₀ u
    let P : ComplexWalk X u₀ u := oneSkeletonWalkToComplexWalk gP
    have h1 : ComplexWalkHomotopic X W ((P.reverse.append P).append W) :=
      (ComplexWalkHomotopic.trivial_append W).symm.trans
        (ComplexWalkHomotopic.append_right (ComplexWalkHomotopic.reverse_append_self P).symm W)
    have h2 : ComplexWalkHomotopic X ((P.reverse.append P).append W)
        (((P.reverse.append P).append W).append (P.reverse.append P)) :=
      (ComplexWalkHomotopic.append_trivial _).symm.trans
        (ComplexWalkHomotopic.append_left _ (ComplexWalkHomotopic.reverse_append_self P).symm)
    have h3 : (((P.reverse.append P).append W).append (P.reverse.append P)) =
        P.reverse.append (((P.append W).append P.reverse).append P) := by
      simp only [ComplexWalk.append_assoc]
    have h4 : ComplexWalkHomotopic X
        (P.reverse.append (((P.append W).append P.reverse).append P))
        (P.reverse.append ((trivialClosedWalk X u₀).append P)) :=
      ComplexWalkHomotopic.append_left P.reverse
        (ComplexWalkHomotopic.append_right (hu₀ ((P.append W).append P.reverse)) P)
    have h5 : ComplexWalkHomotopic X
        (P.reverse.append ((trivialClosedWalk X u₀).append P))
        (P.reverse.append P) :=
      ComplexWalkHomotopic.append_left P.reverse (ComplexWalkHomotopic.trivial_append P)
    exact h1.trans (h2.trans (h3 ▸ h4.trans (h5.trans
      (ComplexWalkHomotopic.reverse_append_self P))))

end SimplicialComplexWalks

/-! ### The Complex `tpComplex G` and TP-Frameworks -/

section TPComplex

variable {V : Type*}

/-- The face family of the 2-dimensional abstract simplicial complex $\square\!\triangle(G)$. -/
@[nolint defsWithUnderscore]
def tpComplexFaces (G : SimpleGraph V) : Set (Finset V) :=
  { s |
    (∃ u : V, ∀ x, x ∈ s ↔ x = u) ∨
    (∃ u v : V, (∀ x, x ∈ s ↔ x = u ∨ x = v) ∧
      (G.Adj u v ∨ ∃ a b : V, IsFourCycle G u a v b)) ∨
    (∃ u v w : V, (∀ x, x ∈ s ↔ x = u ∨ x = v ∨ x = w) ∧
      (IsThreeCycle G u v w ∨ ∃ z : V, IsInducedFourCycle G u v w z)) }

theorem tpComplexFaces_def (G : SimpleGraph V) :
    tpComplexFaces G =
      { s |
        (∃ u : V, ∀ x, x ∈ s ↔ x = u) ∨
        (∃ u v : V, (∀ x, x ∈ s ↔ x = u ∨ x = v) ∧
          (G.Adj u v ∨ ∃ a b : V, IsFourCycle G u a v b)) ∨
        (∃ u v w : V, (∀ x, x ∈ s ↔ x = u ∨ x = v ∨ x = w) ∧
          (IsThreeCycle G u v w ∨ ∃ z : V, IsInducedFourCycle G u v w z)) } := by rfl

private lemma isRelLowerSet_tpComplexFaces (G : SimpleGraph V) :
    IsRelLowerSet (tpComplexFaces G) Finset.Nonempty := by
  intro s hs
  rcases hs with ⟨u, hu⟩ | ⟨u, v, huv, he⟩ | ⟨u, v, w, huvw, ht⟩
  · refine ⟨⟨u, (hu u).mpr rfl⟩, fun t hts hne ↦ Or.inl ⟨u, fun x ↦ ?_⟩⟩
    constructor
    · intro hx; exact (hu x).mp (hts hx)
    · rintro rfl
      rcases hne with ⟨a, ha⟩
      have hax : a = x := (hu a).mp (hts ha)
      rwa [← hax]
  · refine ⟨⟨u, (huv u).mpr (Or.inl rfl)⟩, fun t hts hne ↦ ?_⟩
    by_cases hu : u ∈ t <;> by_cases hv : v ∈ t
    · refine Or.inr (Or.inl ⟨u, v, fun x ↦ ?_, he⟩)
      exact ⟨fun hx ↦ (huv x).mp (hts hx), by rintro (rfl | rfl) <;> assumption⟩
    · refine Or.inl ⟨u, fun x ↦ ⟨fun hx ↦ ?_, by rintro rfl; exact hu⟩⟩
      rcases (huv x).mp (hts hx) with rfl | rfl
      · rfl
      · exact (hv hx).elim
    · refine Or.inl ⟨v, fun x ↦ ⟨fun hx ↦ ?_, by rintro rfl; exact hv⟩⟩
      rcases (huv x).mp (hts hx) with rfl | rfl
      · exact (hu hx).elim
      · rfl
    · rcases hne with ⟨a, ha⟩
      rcases (huv a).mp (hts ha) with rfl | rfl
      · exact (hu ha).elim
      · exact (hv ha).elim
  · refine ⟨⟨u, (huvw u).mpr (Or.inl rfl)⟩, fun t hts hne ↦ ?_⟩
    have huv_e : G.Adj u v ∨ ∃ a b : V, IsFourCycle G u a v b := by
      rcases ht with h3 | ⟨z, h4⟩
      · rw [isThreeCycle_def] at h3; exact Or.inl h3.1
      · rw [isInducedFourCycle_def, isFourCycle_def] at h4; exact Or.inl h4.1.2.2.1
    have hvw_e : G.Adj v w ∨ ∃ a b : V, IsFourCycle G v a w b := by
      rcases ht with h3 | ⟨z, h4⟩
      · rw [isThreeCycle_def] at h3; exact Or.inl h3.2.1
      · rw [isInducedFourCycle_def, isFourCycle_def] at h4; exact Or.inl h4.1.2.2.2.1
    have huw_e : G.Adj u w ∨ ∃ a b : V, IsFourCycle G u a w b := by
      rcases ht with h3 | ⟨z, h4⟩
      · rw [isThreeCycle_def] at h3; exact Or.inl h3.2.2.symm
      · rw [isInducedFourCycle_def] at h4; exact Or.inr ⟨v, z, h4.1⟩
    by_cases hu : u ∈ t <;> by_cases hv : v ∈ t <;> by_cases hw : w ∈ t
    · refine Or.inr (Or.inr ⟨u, v, w, fun x ↦ ?_, ht⟩)
      exact ⟨fun hx ↦ (huvw x).mp (hts hx), by rintro (rfl | rfl | rfl) <;> assumption⟩
    · refine Or.inr (Or.inl ⟨u, v, fun x ↦ ⟨fun hx ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩,
        huv_e⟩)
      rcases (huvw x).mp (hts hx) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hw hx).elim
    · refine Or.inr (Or.inl ⟨u, w, fun x ↦ ⟨fun hx ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩,
        huw_e⟩)
      rcases (huvw x).mp (hts hx) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hv hx).elim
      · exact Or.inr rfl
    · refine Or.inl ⟨u, fun x ↦ ⟨fun hx ↦ ?_, by rintro rfl; exact hu⟩⟩
      rcases (huvw x).mp (hts hx) with rfl | rfl | rfl
      · rfl
      · exact (hv hx).elim
      · exact (hw hx).elim
    · refine Or.inr (Or.inl ⟨v, w, fun x ↦ ⟨fun hx ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩,
        hvw_e⟩)
      rcases (huvw x).mp (hts hx) with rfl | rfl | rfl
      · exact (hu hx).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · refine Or.inl ⟨v, fun x ↦ ⟨fun hx ↦ ?_, by rintro rfl; exact hv⟩⟩
      rcases (huvw x).mp (hts hx) with rfl | rfl | rfl
      · exact (hu hx).elim
      · rfl
      · exact (hw hx).elim
    · refine Or.inl ⟨w, fun x ↦ ⟨fun hx ↦ ?_, by rintro rfl; exact hw⟩⟩
      rcases (huvw x).mp (hts hx) with rfl | rfl | rfl
      · exact (hu hx).elim
      · exact (hv hx).elim
      · rfl
    · rcases hne with ⟨a, ha⟩
      rcases (huvw a).mp (hts ha) with rfl | rfl | rfl
      · exact (hu ha).elim
      · exact (hv ha).elim
      · exact (hw ha).elim

/-- The 2-dimensional abstract simplicial complex $\square\!\triangle(G)$ associated to a simple
graph `G`: its faces are vertices, edges of `G`, diagonals of 4-cycles, 3-cycles, and 3-element
subsets of induced 4-cycles. -/
@[nolint defsWithUnderscore]
def tpComplex (G : SimpleGraph V) : AbstractSimplicialComplex V where
  faces := tpComplexFaces G
  isRelLowerSet_faces := isRelLowerSet_tpComplexFaces G
  singleton_mem v := Or.inl ⟨v, fun _ ↦ Finset.mem_singleton⟩

theorem mem_tpComplex_faces_iff (G : SimpleGraph V) (s : Finset V) :
    s ∈ (tpComplex G).faces ↔ s ∈ tpComplexFaces G := by rfl

theorem isComplexEdge_tpComplex_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    IsComplexEdge (tpComplex G) u v := by
  classical
  refine ⟨{u, v}, Or.inr (Or.inl ⟨u, v, fun x ↦ by simp, Or.inl h⟩), fun x ↦ by simp⟩

theorem isComplexEdge_tpComplex_of_fourCycle {G : SimpleGraph V} {u a v b : V}
    (h : IsFourCycle G u a v b) : IsComplexEdge (tpComplex G) u v := by
  classical
  refine ⟨{u, v}, Or.inr (Or.inl ⟨u, v, fun x ↦ by simp, Or.inr ⟨a, b, h⟩⟩), fun x ↦ by simp⟩

/-- Characterization of 1-faces (and 0-faces) of `tpComplex G`. -/
theorem isComplexEdge_tpComplex_iff {G : SimpleGraph V} {u v : V} :
    IsComplexEdge (tpComplex G) u v ↔
      u = v ∨ G.Adj u v ∨ ∃ a b : V, IsFourCycle G u a v b := by
  constructor
  · rintro ⟨s, hs, hmem⟩
    rcases hs with ⟨a, ha⟩ | ⟨a, b, hab, he⟩ | ⟨a, b, c, habc, ht⟩
    · have hu : u = a := (ha u).mp ((hmem u).mpr (Or.inl rfl))
      have hv : v = a := (ha v).mp ((hmem v).mpr (Or.inr rfl))
      exact Or.inl (hu.trans hv.symm)
    · by_cases huv : u = v
      · exact Or.inl huv
      · have hau : a = u ∨ a = v := (hmem a).mp ((hab a).mpr (Or.inl rfl))
        have hbu : b = u ∨ b = v := (hmem b).mp ((hab b).mpr (Or.inr rfl))
        have hab_ne : a ≠ b := by
          rcases he with hadj | ⟨_, _, h4⟩
          · exact G.ne_of_adj hadj
          · rw [isFourCycle_def] at h4; exact h4.1
        rcases hau with rfl | rfl <;> rcases hbu with rfl | rfl
        · exact (hab_ne rfl).elim
        · exact Or.inr he
        · refine Or.inr ?_
          rcases he with hadj | ⟨p, q, h4⟩
          · exact Or.inl hadj.symm
          · exact Or.inr ⟨q, p, h4.rot.rot⟩
        · exact (hab_ne rfl).elim
    · have hne : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
        rcases ht with h3 | ⟨z, h4⟩
        · rw [isThreeCycle_def] at h3
          exact ⟨G.ne_of_adj h3.1, G.ne_of_adj h3.2.1, G.ne_of_adj h3.2.2⟩
        · rw [isInducedFourCycle_def, isFourCycle_def] at h4
          exact ⟨G.ne_of_adj h4.1.2.2.1, G.ne_of_adj h4.1.2.2.2.1, h4.1.1.symm⟩
      have ha : a = u ∨ a = v := (hmem a).mp ((habc a).mpr (Or.inl rfl))
      have hb : b = u ∨ b = v := (hmem b).mp ((habc b).mpr (Or.inr (Or.inl rfl)))
      have hc : c = u ∨ c = v := (hmem c).mp ((habc c).mpr (Or.inr (Or.inr rfl)))
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
        first | exact (hne.1 rfl).elim | exact (hne.2.1 rfl).elim | exact (hne.2.2 rfl).elim
  · rintro (rfl | hadj | ⟨a, b, h4⟩)
    · exact isComplexEdge_refl (tpComplex G) _
    · exact isComplexEdge_tpComplex_of_adj hadj
    · exact isComplexEdge_tpComplex_of_fourCycle h4

private lemma triple_perm_cases {u v w a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (ha : a = u ∨ a = v ∨ a = w) (hb : b = u ∨ b = v ∨ b = w)
    (hc : c = u ∨ c = v ∨ c = w) :
    (a = u ∧ b = v ∧ c = w) ∨ (a = w ∧ b = v ∧ c = u) ∨
    (a = v ∧ b = w ∧ c = u) ∨ (a = u ∧ b = w ∧ c = v) ∨
    (a = w ∧ b = u ∧ c = v) ∨ (a = v ∧ b = u ∧ c = w) := by
  rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hbc
    | exact absurd rfl hca
    | tauto

/-- Characterization of 2-faces of `tpComplex G` on three pairwise distinct vertices. -/
theorem isComplexTriangle_tpComplex_iff {G : SimpleGraph V} {u v w : V}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    IsComplexTriangle (tpComplex G) u v w ↔
      IsThreeCycle G u v w ∨
      (∃ z : V, IsInducedFourCycle G u v w z) ∨
      (∃ z : V, IsInducedFourCycle G v w u z) ∨
      (∃ z : V, IsInducedFourCycle G w u v z) := by
  constructor
  · rintro ⟨s, hs, hmem⟩
    rcases hs with ⟨a, ha⟩ | ⟨a, b, hab, _⟩ | ⟨a, b, c, habc, ht⟩
    · have h1 : u = a := (ha u).mp ((hmem u).mpr (Or.inl rfl))
      have h2 : v = a := (ha v).mp ((hmem v).mpr (Or.inr (Or.inl rfl)))
      exact (huv (h1.trans h2.symm)).elim
    · have hu : u = a ∨ u = b := (hab u).mp ((hmem u).mpr (Or.inl rfl))
      have hv : v = a ∨ v = b := (hab v).mp ((hmem v).mpr (Or.inr (Or.inl rfl)))
      have hw : w = a ∨ w = b := (hab w).mp ((hmem w).mpr (Or.inr (Or.inr rfl)))
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
        first | exact (huv rfl).elim | exact (hvw rfl).elim | exact (hwu rfl).elim
    · have hne : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
        rcases ht with h3 | ⟨z, h4⟩
        · rw [isThreeCycle_def] at h3
          exact ⟨G.ne_of_adj h3.1, G.ne_of_adj h3.2.1, G.ne_of_adj h3.2.2⟩
        · rw [isInducedFourCycle_def, isFourCycle_def] at h4
          exact ⟨G.ne_of_adj h4.1.2.2.1, G.ne_of_adj h4.1.2.2.2.1, h4.1.1.symm⟩
      have ha : a = u ∨ a = v ∨ a = w := (hmem a).mp ((habc a).mpr (Or.inl rfl))
      have hb : b = u ∨ b = v ∨ b = w := (hmem b).mp ((habc b).mpr (Or.inr (Or.inl rfl)))
      have hc : c = u ∨ c = v ∨ c = w := (hmem c).mp ((habc c).mpr (Or.inr (Or.inr rfl)))
      rcases triple_perm_cases hne.1 hne.2.1 hne.2.2 ha hb hc with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rcases ht with h3 | ⟨z, h4⟩
        · exact Or.inl h3
        · exact Or.inr (Or.inl ⟨z, h4⟩)
      · rcases ht with h3 | ⟨z, h4⟩
        · rw [isThreeCycle_def] at h3
          exact Or.inl (by rw [isThreeCycle_def]; exact ⟨h3.2.1.symm, h3.1.symm, h3.2.2.symm⟩)
        · exact Or.inr (Or.inl ⟨z, h4.rot.rot.rev⟩)
      · rcases ht with h3 | ⟨z, h4⟩
        · rw [isThreeCycle_def] at h3
          exact Or.inl (by rw [isThreeCycle_def]; exact ⟨h3.2.2, h3.1, h3.2.1⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨z, h4⟩))
      · rcases ht with h3 | ⟨z, h4⟩
        · rw [isThreeCycle_def] at h3
          exact Or.inl (by rw [isThreeCycle_def]; exact ⟨h3.2.2.symm, h3.2.1.symm, h3.1.symm⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨z, h4.rot.rot.rev⟩))
      · rcases ht with h3 | ⟨z, h4⟩
        · rw [isThreeCycle_def] at h3
          exact Or.inl (by rw [isThreeCycle_def]; exact ⟨h3.2.1, h3.2.2, h3.1⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨z, h4⟩))
      · rcases ht with h3 | ⟨z, h4⟩
        · rw [isThreeCycle_def] at h3
          exact Or.inl (by rw [isThreeCycle_def]; exact ⟨h3.1.symm, h3.2.2.symm, h3.2.1.symm⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨z, h4.rot.rot.rev⟩))
  · classical
    rintro (h3 | ⟨z, h4⟩ | ⟨z, h4⟩ | ⟨z, h4⟩)
    · exact ⟨{u, v, w}, Or.inr (Or.inr ⟨u, v, w, fun x ↦ by simp, Or.inl h3⟩), fun x ↦ by simp⟩
    · exact ⟨{u, v, w}, Or.inr (Or.inr ⟨u, v, w, fun x ↦ by simp, Or.inr ⟨z, h4⟩⟩),
        fun x ↦ by simp⟩
    · refine ⟨{v, w, u}, Or.inr (Or.inr ⟨v, w, u, fun x ↦ by simp, Or.inr ⟨z, h4⟩⟩),
        fun x ↦ ?_⟩
      simp [or_comm, or_left_comm]
    · refine ⟨{w, u, v}, Or.inr (Or.inr ⟨w, u, v, fun x ↦ by simp, Or.inr ⟨z, h4⟩⟩),
        fun x ↦ ?_⟩
      simp [or_comm, or_left_comm]

/-- Embed a walk in `G` as a walk in the simplicial complex `tpComplex G`. -/
@[nolint defsWithUnderscore]
def graphWalkToComplexWalk {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → ComplexWalk (tpComplex G) u v
  | u, _, .nil => trivialClosedWalk (tpComplex G) u
  | _, _, .cons h W => .cons (isComplexEdge_tpComplex_of_adj h) (graphWalkToComplexWalk W)

/-- A framework `(G, ρ)` is a TP-framework if `ρ` is a parallelogram placement of `G`, every
3-cycle of `G` forms a non-degenerate triangle under `ρ`, and `tpComplex G` is simply
connected. -/
@[nolint defsWithUnderscore]
def IsTPFramework (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsParallelogramPlacement G ρ ∧
    (∀ u v w : V, IsThreeCycle G u v w → IsNonDegenerateTriangle ρ u v w) ∧
    IsSimplyConnectedComplex (tpComplex G)

theorem isTPFramework_def (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2)) :
    IsTPFramework G ρ =
      (IsParallelogramPlacement G ρ ∧
        (∀ u v w : V, IsThreeCycle G u v w → IsNonDegenerateTriangle ρ u v w) ∧
        IsSimplyConnectedComplex (tpComplex G)) := by rfl

end TPComplex

/-! ### Walk-Independence of TP-Frameworks -/

section ZeroSumAPClass

variable {V : Type*}

private lemma apClassOfAdj_eq_of_threeCycle {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    apClassOfAdj G huv = apClassOfAdj G hvw ∧ apClassOfAdj G hvw = apClassOfAdj G hwu := by
  have h3 : IsThreeCycle G u v w := by rw [isThreeCycle_def]; exact ⟨huv, hvw, hwu⟩
  constructor
  · rw [apClassOfAdj_def, apClassOfAdj_def, apClassOf_eq_iff]
    exact APRel.of_tri (by rw [triRel_def]; exact ⟨u, v, w, h3, Or.inl rfl, Or.inr (Or.inl rfl)⟩)
  · rw [apClassOfAdj_def, apClassOfAdj_def, apClassOf_eq_iff]
    exact APRel.of_tri
      (by rw [triRel_def]; exact ⟨u, v, w, h3, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩)

private lemma apClassOfAdj_eq_of_fourCycle {G : SimpleGraph V} {u v w z : V}
    (huw : u ≠ w) (hvz : v ≠ z) (huv : G.Adj u v) (hvw : G.Adj v w)
    (hwz : G.Adj w z) (hzu : G.Adj z u) :
    apClassOfAdj G huv = apClassOfAdj G hwz ∧ apClassOfAdj G hvw = apClassOfAdj G hzu := by
  have h4 : IsFourCycle G u v w z := by
    rw [isFourCycle_def]; exact ⟨huw, hvz, huv, hvw, hwz, hzu⟩
  constructor
  · rw [apClassOfAdj_def, apClassOfAdj_def, apClassOf_eq_iff]
    exact APRel.of_par (by rw [parRel_def]; exact ⟨u, v, w, z, h4, rfl, rfl⟩)
  · rw [apClassOfAdj_def, apClassOfAdj_def, apClassOf_eq_iff]
    exact APRel.of_par (by rw [parRel_def]; exact ⟨v, w, z, u, h4.rot, rfl, rfl⟩)

/-- Case 2 in the definition of $\tau_r(u, v)$: $uv \in \square\!\triangle(G) \setminus E_G$ and
there is a common neighbor $z$ with both $uz, vz \in r$. -/
private def IsTauCaseTwo (G : SimpleGraph V) (r : APClass G) (u v : V) : Prop :=
  u ≠ v ∧ ¬G.Adj u v ∧ IsComplexEdge (tpComplex G) u v ∧
    ∃ (z : V) (huz : G.Adj u z) (hvz : G.Adj v z),
      apClassOfAdj G huz = r ∧ apClassOfAdj G hvz = r

/-- Case 3 in the definition of $\tau_r(u, v)$: $uv \in \square\!\triangle(G) \setminus E_G$ and
there is a common neighbor $z$ with $uz \notin r$ and $vz \in r$. -/
private def IsTauCaseThree (G : SimpleGraph V) (r : APClass G) (u v : V) : Prop :=
  u ≠ v ∧ ¬G.Adj u v ∧ IsComplexEdge (tpComplex G) u v ∧
    ∃ (z : V) (huz : G.Adj u z) (hvz : G.Adj v z),
      apClassOfAdj G huz ≠ r ∧ apClassOfAdj G hvz = r

private lemma not_isTauCaseTwo_of_isTauCaseThree {G : SimpleGraph V} {r : APClass G} {u v : V}
    (h3 : IsTauCaseThree G r u v) : ¬IsTauCaseTwo G r u v := by
  rintro ⟨huv, _, _, z₁, huz₁, hvz₁, h1u, h1v⟩
  rcases h3 with ⟨_, _, _, z₂, huz₂, hvz₂, h2u, _⟩
  by_cases hz : z₁ = z₂
  · subst hz
    exact h2u h1u
  · have hopp := (apClassOfAdj_eq_of_fourCycle huv hz huz₁ hvz₁.symm hvz₂ huz₂.symm).2
    rw [apClassOfAdj_symm G hvz₁, apClassOfAdj_symm G huz₂] at hopp
    exact h2u (hopp.symm.trans h1v)

private lemma isTauCaseThree_unique_witness {G : SimpleGraph V} {r : APClass G} {u v : V}
    (huv : u ≠ v) {z₁ z₂ : V} (huz₁ : G.Adj u z₁) (hvz₁ : G.Adj v z₁)
    (huz₂ : G.Adj u z₂) (hvz₂ : G.Adj v z₂)
    (h1v : apClassOfAdj G hvz₁ = r) (h2u : apClassOfAdj G huz₂ ≠ r) : z₁ = z₂ := by
  by_contra hne
  have hopp := (apClassOfAdj_eq_of_fourCycle huv hne huz₁ hvz₁.symm hvz₂ huz₂.symm).2
  rw [apClassOfAdj_symm G hvz₁, apClassOfAdj_symm G huz₂] at hopp
  exact h2u (hopp.symm.trans h1v)

private lemma isTauCaseThree_other_neighbor {G : SimpleGraph V} {r : APClass G} {u v z z' : V}
    (huv : u ≠ v) (hnuv : ¬G.Adj u v) (hzz' : z ≠ z')
    (huz : G.Adj u z) (hvz : G.Adj v z) (huz' : G.Adj u z') (hvz' : G.Adj v z')
    (h1u : apClassOfAdj G huz ≠ r) (h1v : apClassOfAdj G hvz = r) :
    IsInducedFourCycle G u z v z' ∧
      apClassOfAdj G hvz' ≠ r ∧ apClassOfAdj G huz' = r := by
  have h4 : IsFourCycle G u z v z' := by
    rw [isFourCycle_def]; exact ⟨huv, hzz', huz, hvz.symm, hvz', huz'.symm⟩
  have hopp := apClassOfAdj_eq_of_fourCycle huv hzz' huz hvz.symm hvz' huz'.symm
  have hvz'_ne : apClassOfAdj G hvz' ≠ r := by
    rw [← hopp.1]
    exact h1u
  have huz'_eq : apClassOfAdj G huz' = r := by
    rw [← apClassOfAdj_symm G huz', ← hopp.2, apClassOfAdj_symm G hvz]
    exact h1v
  have hnzz' : ¬G.Adj z z' := by
    intro hzz'_adj
    have htr := apClassOfAdj_eq_of_threeCycle huz hzz'_adj huz'.symm
    have heq : apClassOfAdj G huz = apClassOfAdj G huz' := by
      rw [htr.1, htr.2, apClassOfAdj_symm G huz']
    exact h1u (heq.trans huz'_eq)
  exact ⟨by rw [isInducedFourCycle_def]; exact ⟨h4, hnuv, hnzz'⟩, hvz'_ne, huz'_eq⟩

/-- The auxiliary map $\tau_r : V \times V \to \mathbb{R}^2$ used in the proof of walk-independence
for TP-frameworks. -/
private noncomputable def tauMap (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    (r : APClass G) (u v : V) : EuclideanSpace ℝ (Fin 2) :=
  @dite _ (G.Adj u v) (Classical.propDecidable _)
    (fun h ↦ @ite _ (apClassOfAdj G h = r) (Classical.propDecidable _) (ρ v - ρ u) 0)
    (fun _ ↦
      @ite _ (IsTauCaseTwo G r u v) (Classical.propDecidable _) (ρ v - ρ u)
        (@dite _ (IsTauCaseThree G r u v) (Classical.propDecidable _)
          (fun h3 ↦ ρ v - ρ (Classical.choose h3.2.2.2))
          (fun _ ↦ 0)))

private lemma tauMap_of_adj (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    (r : APClass G) {u v : V} (h : G.Adj u v) :
    tauMap G ρ r u v =
      @ite _ (apClassOfAdj G h = r) (Classical.propDecidable _) (ρ v - ρ u) 0 := by
  simp only [tauMap, dite_eq_left_of_eq_true (eq_true h)]

private lemma tauMap_of_adj_eq (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    {r : APClass G} {u v : V} (h : G.Adj u v) (hr : apClassOfAdj G h = r) :
    tauMap G ρ r u v = ρ v - ρ u := by
  rw [tauMap_of_adj G ρ r h, ite_eq_left_of_eq_true _ _ (eq_true hr)]

private lemma tauMap_of_adj_ne (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    {r : APClass G} {u v : V} (h : G.Adj u v) (hr : apClassOfAdj G h ≠ r) :
    tauMap G ρ r u v = 0 := by
  rw [tauMap_of_adj G ρ r h, ite_eq_right_of_eq_false _ _ (eq_false hr)]

private lemma tauMap_of_caseTwo (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    {r : APClass G} {u v : V} (h2 : IsTauCaseTwo G r u v) :
    tauMap G ρ r u v = ρ v - ρ u := by
  simp only [tauMap, dite_eq_right_of_eq_false (eq_false h2.2.1),
    ite_eq_left_of_eq_true _ _ (eq_true h2)]

private lemma tauMap_of_caseThree (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    {r : APClass G} {u v : V} (h3 : IsTauCaseThree G r u v) {z : V}
    (huz : G.Adj u z) (hvz : G.Adj v z) (h1u : apClassOfAdj G huz ≠ r) :
    tauMap G ρ r u v = ρ v - ρ z := by
  have hn2 : ¬IsTauCaseTwo G r u v := not_isTauCaseTwo_of_isTauCaseThree h3
  simp only [tauMap, dite_eq_right_of_eq_false (eq_false h3.2.1),
    ite_eq_right_of_eq_false _ _ (eq_false hn2), dite_eq_left_of_eq_true (eq_true h3)]
  have hspec := Classical.choose_spec h3.2.2.2
  rcases hspec with ⟨huz₀, hvz₀, _, hv₀r⟩
  have hEq : Classical.choose h3.2.2.2 = z :=
    isTauCaseThree_unique_witness h3.1 huz₀ hvz₀ huz hvz hv₀r h1u
  rw [hEq]

private lemma tauMap_of_otherwise (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    {r : APClass G} {u v : V} (hn1 : ¬G.Adj u v) (hn2 : ¬IsTauCaseTwo G r u v)
    (hn3 : ¬IsTauCaseThree G r u v) :
    tauMap G ρ r u v = 0 := by
  simp only [tauMap, dite_eq_right_of_eq_false (eq_false hn1),
    ite_eq_right_of_eq_false _ _ (eq_false hn2), dite_eq_right_of_eq_false (eq_false hn3)]

private lemma tauMap_self (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin 2))
    (r : APClass G) (u : V) : tauMap G ρ r u u = 0 :=
  tauMap_of_otherwise G ρ (G.loopless.irrefl u) (fun h ↦ h.1 rfl) (fun h ↦ h.1 rfl)

private lemma isTauCaseTwo_symm {G : SimpleGraph V} {r : APClass G} {u v : V}
    (h : IsTauCaseTwo G r u v) : IsTauCaseTwo G r v u := by
  rcases h with ⟨huv, hnuv, hedge, z, huz, hvz, h1, h2⟩
  exact ⟨huv.symm, fun hadj ↦ hnuv hadj.symm, hedge.symm, z, hvz, huz, h2, h1⟩

private lemma isTauCaseThree_symm_witness {G : SimpleGraph V} {r : APClass G} {u v : V}
    (h : IsTauCaseThree G r u v) :
    ∃ (z z' : V) (huz : G.Adj u z) (hvz : G.Adj v z) (huz' : G.Adj u z') (hvz' : G.Adj v z'),
      IsInducedFourCycle G u z v z' ∧
      apClassOfAdj G huz ≠ r ∧ apClassOfAdj G hvz = r ∧
      apClassOfAdj G hvz' ≠ r ∧ apClassOfAdj G huz' = r := by
  rcases h with ⟨huv, hnuv, hedge, z, huz, hvz, h1u, h1v⟩
  have h4ex : ∃ a b : V, IsFourCycle G u a v b := by
    rcases isComplexEdge_tpComplex_iff.mp hedge with rfl | hadj | h4
    · exact (huv rfl).elim
    · exact (hnuv hadj).elim
    · exact h4
  rcases h4ex with ⟨a, b, h4ab⟩
  rw [isFourCycle_def] at h4ab
  by_cases hza : z = a
  · have hzb : z ≠ b := hza ▸ h4ab.2.1
    have hub : G.Adj u b := h4ab.2.2.2.2.2.symm
    have hvb : G.Adj v b := h4ab.2.2.2.2.1
    obtain ⟨hind, hvne, hueq⟩ :=
      isTauCaseThree_other_neighbor huv hnuv hzb huz hvz hub hvb h1u h1v
    exact ⟨z, b, huz, hvz, hub, hvb, hind, h1u, h1v, hvne, hueq⟩
  · have hua : G.Adj u a := h4ab.2.2.1
    have hva : G.Adj v a := h4ab.2.2.2.1.symm
    obtain ⟨hind, hvne, hueq⟩ :=
      isTauCaseThree_other_neighbor huv hnuv hza huz hvz hua hva h1u h1v
    exact ⟨z, a, huz, hvz, hua, hva, hind, h1u, h1v, hvne, hueq⟩

private lemma tauMap_antisymm {G : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hpar : IsParallelogramPlacement G ρ) (r : APClass G) (u v : V) :
    tauMap G ρ r u v = -tauMap G ρ r v u := by
  rw [isParallelogramPlacement_def] at hpar
  by_cases hadj : G.Adj u v
  · by_cases hr : apClassOfAdj G hadj = r
    · have hr' : apClassOfAdj G hadj.symm = r := by rw [apClassOfAdj_symm G hadj]; exact hr
      rw [tauMap_of_adj_eq G ρ hadj hr, tauMap_of_adj_eq G ρ hadj.symm hr']
      abel
    · have hr' : apClassOfAdj G hadj.symm ≠ r := by rw [apClassOfAdj_symm G hadj]; exact hr
      rw [tauMap_of_adj_ne G ρ hadj hr, tauMap_of_adj_ne G ρ hadj.symm hr', neg_zero]
  · have hadj' : ¬G.Adj v u := fun h ↦ hadj h.symm
    by_cases h2 : IsTauCaseTwo G r u v
    · rw [tauMap_of_caseTwo G ρ h2, tauMap_of_caseTwo G ρ (isTauCaseTwo_symm h2)]
      abel
    · have h2' : ¬IsTauCaseTwo G r v u := fun h ↦ h2 (isTauCaseTwo_symm h)
      by_cases h3 : IsTauCaseThree G r u v
      · obtain ⟨z, z', huz, hvz, huz', hvz', hind, h1u, _, h2v, h2u⟩ :=
          isTauCaseThree_symm_witness h3
        have h3' : IsTauCaseThree G r v u :=
          ⟨h3.1.symm, hadj', h3.2.2.1.symm, z', hvz', huz', h2v, h2u⟩
        rw [tauMap_of_caseThree G ρ h3 huz hvz h1u,
          tauMap_of_caseThree G ρ h3' hvz' huz' h2v]
        have hpara := (hpar.2 u z v z' hind).other_sides
        rw [hpara]
        abel
      · have h3' : ¬IsTauCaseThree G r v u := by
          intro h3'
          obtain ⟨_, z', _, _, hvz', huz', _, _, _, h1u, h1v⟩ :=
            isTauCaseThree_symm_witness h3'
          exact h3 ⟨h3'.1.symm, hadj, h3'.2.2.1.symm, z', huz', hvz', h1u, h1v⟩
        rw [tauMap_of_otherwise G ρ hadj h2 h3, tauMap_of_otherwise G ρ hadj' h2' h3', neg_zero]

private lemma tauMap_inducedFourCycle_sum {G : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hpar : IsParallelogramPlacement G ρ)
    (r : APClass G) {u₁ u₂ u₃ z : V} (h4 : IsInducedFourCycle G u₁ u₂ u₃ z) :
    tauMap G ρ r u₁ u₃ = tauMap G ρ r u₁ u₂ + tauMap G ρ r u₂ u₃ := by
  have h4' := h4
  rw [isInducedFourCycle_def] at h4'
  have h4c := h4'.1
  rw [isFourCycle_def] at h4c
  have h12 : G.Adj u₁ u₂ := h4c.2.2.1
  have h23 : G.Adj u₂ u₃ := h4c.2.2.2.1
  have h3z : G.Adj u₃ z := h4c.2.2.2.2.1
  have hzu1 : G.Adj z u₁ := h4c.2.2.2.2.2
  have hn13 : ¬G.Adj u₁ u₃ := h4'.2.1
  have h13ne : u₁ ≠ u₃ := h4c.1
  have h2zne : u₂ ≠ z := h4c.2.1
  have hedge13 : IsComplexEdge (tpComplex G) u₁ u₃ :=
    isComplexEdge_tpComplex_of_fourCycle h4'.1
  have hopp := apClassOfAdj_eq_of_fourCycle h13ne h2zne h12 h23 h3z hzu1
  by_cases hr12 : apClassOfAdj G h12 = r <;> by_cases hr23 : apClassOfAdj G h23 = r
  · have h2 : IsTauCaseTwo G r u₁ u₃ :=
      ⟨h13ne, hn13, hedge13, u₂, h12, h23.symm, hr12, by rw [apClassOfAdj_symm G h23]; exact hr23⟩
    rw [tauMap_of_caseTwo G ρ h2, tauMap_of_adj_eq G ρ h12 hr12, tauMap_of_adj_eq G ρ h23 hr23]
    abel
  · have hz1 : apClassOfAdj G hzu1.symm ≠ r := by
      rw [apClassOfAdj_symm G hzu1, ← hopp.2]
      exact hr23
    have hz3 : apClassOfAdj G h3z = r := by
      rw [← hopp.1]
      exact hr12
    have h3 : IsTauCaseThree G r u₁ u₃ :=
      ⟨h13ne, hn13, hedge13, z, hzu1.symm, h3z, hz1, hz3⟩
    rw [tauMap_of_caseThree G ρ h3 hzu1.symm h3z hz1,
      tauMap_of_adj_eq G ρ h12 hr12, tauMap_of_adj_ne G ρ h23 hr23, add_zero]
    rw [isParallelogramPlacement_def] at hpar
    have hpara := hpar.2 u₁ u₂ u₃ z h4
    rw [isNonDegenerateParallelogram_def] at hpara
    exact hpara.1.symm
  · have h3 : IsTauCaseThree G r u₁ u₃ :=
      ⟨h13ne, hn13, hedge13, u₂, h12, h23.symm, hr12, by rw [apClassOfAdj_symm G h23]; exact hr23⟩
    rw [tauMap_of_caseThree G ρ h3 h12 h23.symm hr12,
      tauMap_of_adj_ne G ρ h12 hr12, tauMap_of_adj_eq G ρ h23 hr23, zero_add]
  · have hno : ∀ (w : V) (h1w : G.Adj u₁ w) (h3w : G.Adj u₃ w), apClassOfAdj G h3w ≠ r := by
      intro w h1w h3w hwr
      by_cases hw : w = u₂
      · subst hw
        rw [apClassOfAdj_symm G h23] at hwr
        exact hr23 hwr
      · have hoppw := (apClassOfAdj_eq_of_fourCycle h13ne (Ne.symm hw) h12 h23 h3w h1w.symm).1
        exact hr12 (hoppw.trans hwr)
    have hn2 : ¬IsTauCaseTwo G r u₁ u₃ := by
      rintro ⟨_, _, _, w, h1w, h3w, _, hwr⟩
      exact hno w h1w h3w hwr
    have hn3 : ¬IsTauCaseThree G r u₁ u₃ := by
      rintro ⟨_, _, _, w, h1w, h3w, _, hwr⟩
      exact hno w h1w h3w hwr
    rw [tauMap_of_otherwise G ρ hn13 hn2 hn3,
      tauMap_of_adj_ne G ρ h12 hr12, tauMap_of_adj_ne G ρ h23 hr23, add_zero]

private lemma tauMap_triangle_eq {G : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hpar : IsParallelogramPlacement G ρ) (r : APClass G) {u₁ u₂ u₃ : V}
    (htri : IsComplexTriangle (tpComplex G) u₁ u₂ u₃) :
    tauMap G ρ r u₁ u₃ = tauMap G ρ r u₁ u₂ + tauMap G ρ r u₂ u₃ := by
  by_cases h12 : u₁ = u₂
  · subst h12; rw [tauMap_self, zero_add]
  by_cases h23 : u₂ = u₃
  · subst h23; rw [tauMap_self, add_zero]
  by_cases h31 : u₃ = u₁
  · subst h31
    rw [tauMap_self, tauMap_antisymm hpar r u₃ u₂, neg_add_cancel]
  have hcyc : tauMap G ρ r u₁ u₂ + tauMap G ρ r u₂ u₃ + tauMap G ρ r u₃ u₁ = 0 := by
    rcases (isComplexTriangle_tpComplex_iff h12 h23 h31).mp htri with
      h3 | ⟨z, h4⟩ | ⟨z, h4⟩ | ⟨z, h4⟩
    · rw [isThreeCycle_def] at h3
      have heq := apClassOfAdj_eq_of_threeCycle h3.1 h3.2.1 h3.2.2
      by_cases hr : apClassOfAdj G h3.1 = r
      · have hr2 : apClassOfAdj G h3.2.1 = r := heq.1.symm.trans hr
        have hr3 : apClassOfAdj G h3.2.2 = r := heq.2.symm.trans hr2
        rw [tauMap_of_adj_eq G ρ h3.1 hr, tauMap_of_adj_eq G ρ h3.2.1 hr2,
          tauMap_of_adj_eq G ρ h3.2.2 hr3]
        abel
      · have hr2 : apClassOfAdj G h3.2.1 ≠ r := fun h ↦ hr (heq.1.trans h)
        have hr3 : apClassOfAdj G h3.2.2 ≠ r := fun h ↦ hr2 (heq.2.trans h)
        rw [tauMap_of_adj_ne G ρ h3.1 hr, tauMap_of_adj_ne G ρ h3.2.1 hr2,
          tauMap_of_adj_ne G ρ h3.2.2 hr3]
        abel
    · have h := tauMap_inducedFourCycle_sum hpar r h4
      rw [tauMap_antisymm hpar r u₃ u₁, h]
      abel
    · have h := tauMap_inducedFourCycle_sum hpar r h4
      rw [tauMap_antisymm hpar r u₁ u₂, h]
      abel
    · have h := tauMap_inducedFourCycle_sum hpar r h4
      rw [tauMap_antisymm hpar r u₂ u₃, h]
      abel
  have hsub : tauMap G ρ r u₁ u₂ + tauMap G ρ r u₂ u₃ - tauMap G ρ r u₁ u₃ = 0 := by
    rw [sub_eq_add_neg, ← tauMap_antisymm hpar r u₃ u₁]
    exact hcyc
  exact (sub_eq_zero.mp hsub).symm

/-- The sum $T_r(W) = \sum_{(u, v) \in W} \tau_r(u, v)$ over a walk $W$ in `tpComplex G`. -/
private noncomputable def complexWalkSum (G : SimpleGraph V)
    (ρ : V → EuclideanSpace ℝ (Fin 2)) (r : APClass G) :
    ∀ {u v : V}, ComplexWalk (tpComplex G) u v → EuclideanSpace ℝ (Fin 2)
  | u, v, .step _ => tauMap G ρ r u v
  | u, _, .cons (v := v) _ W => tauMap G ρ r u v + complexWalkSum G ρ r W

private lemma complexWalkSum_graphWalk (G : SimpleGraph V)
    (ρ : V → EuclideanSpace ℝ (Fin 2)) (r : APClass G) {u v : V} (W : G.Walk u v) :
    complexWalkSum G ρ r (graphWalkToComplexWalk W) = walkClassSum G ρ r W := by
  induction W with
  | nil =>
    rw [walkClassSum_nil]
    exact tauMap_self G ρ r _
  | cons h W ih =>
    simp only [graphWalkToComplexWalk, complexWalkSum, walkClassSum_cons,
      tauMap_of_adj G ρ r h, ih]

private lemma complexWalkSum_eq_of_omit {G : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hpar : IsParallelogramPlacement G ρ)
    (r : APClass G) {u v : V} {W₁ W₂ : ComplexWalk (tpComplex G) u v}
    (h : ComplexMoveOmit (tpComplex G) W₁ W₂) :
    complexWalkSum G ρ r W₁ = complexWalkSum G ρ r W₂ := by
  induction h with
  | head_step _ _ _ htri =>
    exact (tauMap_triangle_eq hpar r htri).symm
  | head_cons _ _ _ htri W =>
    simp only [complexWalkSum, ← add_assoc, ← tauMap_triangle_eq hpar r htri]
  | tail _ _ ih =>
    simp only [complexWalkSum, ih]

private lemma complexWalkSum_eq_of_homotopic {G : SimpleGraph V}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hpar : IsParallelogramPlacement G ρ)
    (r : APClass G) {u v : V} {W₁ W₂ : ComplexWalk (tpComplex G) u v}
    (h : ComplexWalkHomotopic (tpComplex G) W₁ W₂) :
    complexWalkSum G ρ r W₁ = complexWalkSum G ρ r W₂ := by
  induction h with
  | rel _ _ hstep =>
    rcases hstep with ho | ho
    · exact complexWalkSum_eq_of_omit hpar r ho
    · exact (complexWalkSum_eq_of_omit hpar r ho).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every TP-framework is walk-independent. -/
theorem lem_zeroSumAPclass {G : SimpleGraph V} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    (hTP : IsTPFramework G ρ) : IsWalkIndependent G ρ := by
  rw [isWalkIndependent_def, hasZeroAPWalkSum_def]
  refine ⟨hTP.1, fun r u C ↦ ?_⟩
  rw [← complexWalkSum_graphWalk G ρ r C]
  have hhom : ComplexWalkHomotopic (tpComplex G)
      (graphWalkToComplexWalk C) (trivialClosedWalk (tpComplex G) u) :=
    hTP.2.2.2 u (graphWalkToComplexWalk C)
  rw [complexWalkSum_eq_of_homotopic hTP.1 r hhom]
  exact tauMap_self G ρ r u

end ZeroSumAPClass

end Papers.arxiv_2305_01570
