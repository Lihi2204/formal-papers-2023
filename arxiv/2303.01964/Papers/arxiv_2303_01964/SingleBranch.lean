module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, "On the maximum
   number of connected induced subgraphs of a graph", arXiv:2303.01964 (v1),
   https://arxiv.org/abs/2303.01964v1. Original paper copyright (c) 2023 Audace A. V. Dossou-Olory,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Gluing
public import Papers.arxiv_2303_01964.ConnectedInducedSubgraphs

import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.Ring

/-!
# Single-Branch Gluing Inequality for Connected Induced Subgraph Counts

Given simple graphs $L$, $M$, $R$ with attachment vertices $l \in V(L)$, $r \in V(R)$, and distinct
vertices $u \ne v$ in $V(M)$, let $G$ identify $l$ with $u$ and $r$ with $v$, let $G'$ identify both
$l$ and $r$ with $u$, and let $G''$ identify both $l$ and $r$ with $v$. When $L$ and $R$ are finite
nontrivial connected graphs and $M$ is finite, either $\eta(G') > \eta(G)$ or $\eta(G'') > \eta(G)$.

## Main declarations

- **Glued graphs**: `pointGlueIso`, `glueLM`, `singleBranchGraph`, `singleBranchLeftGraph`,
  `singleBranchRightGraph` (with `_def`, `_apply`, `_symm_apply`, and definitional equalities).
- **Concrete model and connectedness**: `TwoPointVertex`, `twoPointAttachmentGraph`,
  `twoPointAttachmentGraph_adj`, `singleBranchGraphIso`, `singleBranchLeftGraphIso`,
  `singleBranchRightGraphIso`, `connected_twoPointAttachmentGraph`, `connected_singleBranchGraph`,
  `connected_singleBranchLeftGraph`, `connected_singleBranchRightGraph`.
- **Subgraph classification, count formula, and strict inequality**:
  `two_le_connectedInducedSubgraphCountAt`, `leftBranchSet`, `rightBranchSet`,
  `mem_connectedInducedSubgraphSet_twoPointAttachmentGraph_of_nonempty_iff`,
  `connectedInducedSubgraphCount_twoPointAttachmentGraph`,
  `twoPointAttachmentGraph_connectedInducedSubgraphCount_gt`,
  `singleBranch_connectedInducedSubgraphCount_gt`, `exists_singleBranch_nondegenerate_witness`.

## Source correspondence

- `arXiv:2303.01964v1`: Section 2, Lemma 1 (, lines 196–299) and Figure 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_01964

open SimpleGraph

/-! ### Singleton gluing isomorphism and single-branch glued graphs -/

section PointGlue
variable {V₁ V₂ : Type*} (A : SimpleGraph V₁) (B : SimpleGraph V₂) (x : V₁) (y : V₂)

/-- Canonical graph isomorphism between the singleton induced subgraphs `{x}` of `A` and `{y}` of
`B`, used to glue two simple graphs at a single vertex. -/
def pointGlueIso : A.induce ({x} : Set V₁) ≃g B.induce ({y} : Set V₂) where
  toFun _ := ⟨y, Set.mem_singleton y⟩
  invFun _ := ⟨x, Set.mem_singleton x⟩
  left_inv := fun ⟨_, ha⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp ha).symm
  right_inv := fun ⟨_, hb⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hb).symm
  map_rel_iff' {a₁ a₂} := by
    change B.Adj y y ↔ A.Adj a₁.1 a₂.1
    rw [Set.mem_singleton_iff.mp a₁.2, Set.mem_singleton_iff.mp a₂.2]
    exact ⟨fun h ↦ (B.ne_of_adj h rfl).elim, fun h ↦ (A.ne_of_adj h rfl).elim⟩

theorem pointGlueIso_def : ⇑(pointGlueIso A B x y) = fun _ ↦ ⟨y, Set.mem_singleton y⟩ := (rfl)
@[simp, grind =] theorem pointGlueIso_apply (a : ({x} : Set V₁)) :
    pointGlueIso A B x y a = ⟨y, Set.mem_singleton y⟩ := (rfl)
@[simp, grind =] theorem pointGlueIso_symm_apply (b : ({y} : Set V₂)) :
    (pointGlueIso A B x y).symm b = ⟨x, Set.mem_singleton x⟩ := (rfl)

/-- Under `pointGlueIso A B x y`, the glued injections identify `x` with `y`. -/
theorem gluingInl_pointGlueIso_eq_gluingInr :
    gluingInl (pointGlueIso A B x y) x = gluingInr (pointGlueIso A B x y) y :=
  (gluingInl_eq_gluingInr_iff (pointGlueIso A B x y)).mpr
    ⟨Set.mem_singleton x, Set.mem_singleton y, rfl⟩
end PointGlue

section GluedGraphs

/-- The simple graph obtained by gluing `L` at `l` to `M` at `u` via `pointGlueIso`. -/
def glueLM {VL VM : Type*} (L : SimpleGraph VL) (M : SimpleGraph VM) (l : VL) (u : VM) :
    SimpleGraph (GluingVertex (pointGlueIso L M l u)) := SimpleGraph.glue (pointGlueIso L M l u)

theorem glueLM_def {VL VM : Type*} (L : SimpleGraph VL) (M : SimpleGraph VM) (l : VL) (u : VM) :
    glueLM L M l u = SimpleGraph.glue (pointGlueIso L M l u) := (rfl)

variable {VL VM VR : Type*} (L : SimpleGraph VL) (M : SimpleGraph VM) (R : SimpleGraph VR)
  (l : VL) (r : VR)

/-- The graph obtained from `L`, `M`, and `R` by identifying `l` with `u` and `r` with `v`. -/
def singleBranchGraph (u v : VM) : SimpleGraph (GluingVertex
    (pointGlueIso (glueLM L M l u) R (gluingInr (pointGlueIso L M l u) v) r)) :=
  SimpleGraph.glue (pointGlueIso (glueLM L M l u) R (gluingInr (pointGlueIso L M l u) v) r)
theorem singleBranchGraph_def (u v : VM) : singleBranchGraph L M R l r u v = SimpleGraph.glue
    (pointGlueIso (glueLM L M l u) R (gluingInr (pointGlueIso L M l u) v) r) := (rfl)

/-- The graph obtained from `L`, `M`, and `R` by identifying both `l` and `r` with `u`. -/
def singleBranchLeftGraph (u : VM) : SimpleGraph (GluingVertex
    (pointGlueIso (glueLM L M l u) R (gluingInr (pointGlueIso L M l u) u) r)) :=
  SimpleGraph.glue (pointGlueIso (glueLM L M l u) R (gluingInr (pointGlueIso L M l u) u) r)
theorem singleBranchLeftGraph_def (u : VM) : singleBranchLeftGraph L M R l r u = SimpleGraph.glue
    (pointGlueIso (glueLM L M l u) R (gluingInr (pointGlueIso L M l u) u) r) := (rfl)
theorem singleBranchLeftGraph_eq_singleBranchGraph (u : VM) :
    singleBranchLeftGraph L M R l r u = singleBranchGraph L M R l r u u := (rfl)

/-- The graph obtained from `L`, `M`, and `R` by identifying both `l` and `r` with `v`. -/
def singleBranchRightGraph (v : VM) : SimpleGraph (GluingVertex
    (pointGlueIso (glueLM L M l v) R (gluingInr (pointGlueIso L M l v) v) r)) :=
  SimpleGraph.glue (pointGlueIso (glueLM L M l v) R (gluingInr (pointGlueIso L M l v) v) r)
theorem singleBranchRightGraph_def (v : VM) : singleBranchRightGraph L M R l r v = SimpleGraph.glue
    (pointGlueIso (glueLM L M l v) R (gluingInr (pointGlueIso L M l v) v) r) := (rfl)
theorem singleBranchRightGraph_eq_singleBranchLeftGraph (v : VM) :
    singleBranchRightGraph L M R l r v = singleBranchLeftGraph L M R l r v := (rfl)
theorem singleBranchRightGraph_eq_singleBranchGraph (v : VM) :
    singleBranchRightGraph L M R l r v = singleBranchGraph L M R l r v v := (rfl)
end GluedGraphs

/-! ### Two-point attachment model, graph isomorphisms, and connectedness -/

section TwoPointModel
/-- Vertex type of the concrete two-point attachment model, decomposing into `VM`,
`{x : VL // x ≠ l}`, and `{y : VR // y ≠ r}`. -/
abbrev TwoPointVertex (VL VM VR : Type*) (l : VL) (r : VR) : Type _ :=
  VM ⊕ {x : VL // x ≠ l} ⊕ {y : VR // y ≠ r}

variable {VL VM VR : Type*} (L : SimpleGraph VL) (M : SimpleGraph VM) (R : SimpleGraph VR)
  (l : VL) (r : VR)

/-- Unified concrete model of attaching `L` (rooted at `l`) to `a : VM` and `R` (rooted at `r`)
to `b : VM` along `M`, with no direct edges between `{x : VL // x ≠ l}` and `{y : VR // y ≠ r}`. -/
def twoPointAttachmentGraph (a b : VM) : SimpleGraph (TwoPointVertex VL VM VR l r) where
  Adj
    | .inl m₁, .inl m₂ => M.Adj m₁ m₂
    | .inr (.inl x₁), .inr (.inl x₂) => L.Adj x₁.1 x₂.1
    | .inr (.inr y₁), .inr (.inr y₂) => R.Adj y₁.1 y₂.1
    | .inl m, .inr (.inl x) | .inr (.inl x), .inl m => m = a ∧ L.Adj l x.1
    | .inl m, .inr (.inr y) | .inr (.inr y), .inl m => m = b ∧ R.Adj r y.1
    | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _) => False
  symm := ⟨by rintro (_ | (_ | _)) (_ | (_ | _)) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by
    rintro (_ | (_ | _)) h <;>
      first | exact M.ne_of_adj h rfl | exact L.ne_of_adj h rfl | exact R.ne_of_adj h rfl⟩

theorem twoPointAttachmentGraph_def (a b : VM) :
    (twoPointAttachmentGraph L M R l r a b).Adj = fun z₁ z₂ ↦ match z₁, z₂ with
      | .inl m₁, .inl m₂ => M.Adj m₁ m₂
      | .inr (.inl x₁), .inr (.inl x₂) => L.Adj x₁.1 x₂.1
      | .inr (.inr y₁), .inr (.inr y₂) => R.Adj y₁.1 y₂.1
      | .inl m, .inr (.inl x) | .inr (.inl x), .inl m => m = a ∧ L.Adj l x.1
      | .inl m, .inr (.inr y) | .inr (.inr y), .inl m => m = b ∧ R.Adj r y.1
      | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _) => False := (rfl)

@[simp, grind =]
theorem twoPointAttachmentGraph_adj {L : SimpleGraph VL} {M : SimpleGraph VM} {R : SimpleGraph VR}
    {l : VL} {r : VR} {a b : VM} {z₁ z₂ : TwoPointVertex VL VM VR l r} :
    (twoPointAttachmentGraph L M R l r a b).Adj z₁ z₂ ↔ match z₁, z₂ with
      | .inl m₁, .inl m₂ => M.Adj m₁ m₂
      | .inr (.inl x₁), .inr (.inl x₂) => L.Adj x₁.1 x₂.1
      | .inr (.inr y₁), .inr (.inr y₂) => R.Adj y₁.1 y₂.1
      | .inl m, .inr (.inl x) | .inr (.inl x), .inl m => m = a ∧ L.Adj l x.1
      | .inl m, .inr (.inr y) | .inr (.inr y), .inl m => m = b ∧ R.Adj r y.1
      | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _) => False := .rfl

private def swapTwoPointVertex {VL VM VR : Type*} {l : VL} {r : VR} :
    TwoPointVertex VL VM VR l r ≃ TwoPointVertex VR VM VL r l :=
  ⟨fun | .inl m => .inl m | .inr (.inl x) => .inr (.inr x) | .inr (.inr y) => .inr (.inl y),
    fun | .inl m => .inl m | .inr (.inl y) => .inr (.inr y) | .inr (.inr x) => .inr (.inl x),
    by rintro (_ | (_ | _)) <;> rfl, by rintro (_ | (_ | _)) <;> rfl⟩

private def twoPointAttachmentSwapIso (a b : VM) :
    twoPointAttachmentGraph L M R l r a b ≃g twoPointAttachmentGraph R M L r l b a :=
  ⟨swapTwoPointVertex, by
    intro z₁ z₂; rcases z₁ with _ | (_ | _) <;> rcases z₂ with _ | (_ | _) <;> rfl⟩

private noncomputable def glueLMVertexEquiv (u : VM) :
    GluingVertex (pointGlueIso L M l u) ≃ VM ⊕ {x : VL // x ≠ l} := by
  classical
  exact
    { toFun := Quotient.lift
        (fun | .inl x => if hx : x = l then .inl u else .inr ⟨x, hx⟩ | .inr m => .inl m) (by
          rintro (x₁ | m₁) (x₂ | m₂) h
          · rw [(gluingSetoid_inl_inl (pointGlueIso L M l u) x₁ x₂).mp h]
          · obtain ⟨hx, hm, _⟩ := (gluingSetoid_inl_inr (pointGlueIso L M l u) x₁ m₂).mp h
            dsimp only; rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hm]; simp
          · obtain ⟨hx, hm, _⟩ := (gluingSetoid_inr_inl (pointGlueIso L M l u) m₁ x₂).mp h
            dsimp only; rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hm]; simp
          · rw [(gluingSetoid_inr_inr (pointGlueIso L M l u) m₁ m₂).mp h])
      invFun := fun | .inl m => gluingInr _ m | .inr x => gluingInl _ x.1
      left_inv := fun z ↦ Quotient.inductionOn z fun
        | .inl x => by
          by_cases hx : x = l <;> simp only [Quotient.lift_mk, hx, ↓reduceDIte]
          · exact (gluingInl_pointGlueIso_eq_gluingInr L M l u).symm
          · rfl
        | .inr _ => rfl
      right_inv := by
        rintro (m | ⟨x, hx⟩); · rfl
        dsimp only; rw [gluingInl_def]; simp only [Quotient.lift_mk, hx, ↓reduceDIte] }

private noncomputable def singleBranchVertexEquiv (u v : VM) :
    GluingVertex (pointGlueIso (glueLM L M l u) R (gluingInr (pointGlueIso L M l u) v) r) ≃
      TwoPointVertex VL VM VR l r :=
  (gluingVertexEquivSum _).trans ((Equiv.sumCongr (glueLMVertexEquiv L M l u)
    (Equiv.subtypeEquivRight fun _ ↦ Set.mem_singleton_iff.not)).trans (Equiv.sumAssoc _ _ _))

private lemma glue_adj_point_right {W : Type*} (H : SimpleGraph W)
    (w₀ w : W) (y : {y : VR // y ≠ r}) :
    (SimpleGraph.glue (pointGlueIso H R w₀ r)).Adj
      (gluingInl (pointGlueIso H R w₀ r) w) (gluingInr (pointGlueIso H R w₀ r) y.1) ↔
      w = w₀ ∧ R.Adj r y.1 := by
  by_cases hw : w = w₀
  · subst hw; rw [gluingInl_pointGlueIso_eq_gluingInr, glue_adj_inr_inr]
    exact ⟨fun h ↦ ⟨rfl, h⟩, And.right⟩
  · exact ⟨fun hadj ↦ (not_glue_adj_inl_inr (pointGlueIso H R w₀ r)
      (Set.mem_singleton_iff.not.mpr hw) (Set.mem_singleton_iff.not.mpr y.2) hadj).elim,
      fun ⟨h, _⟩ ↦ (hw h).elim⟩

private lemma glueLM_adj_inr_inl (u m : VM) (x : {x : VL // x ≠ l}) :
    (glueLM L M l u).Adj (gluingInr (pointGlueIso L M l u) m)
      (gluingInl (pointGlueIso L M l u) x.1) ↔ m = u ∧ L.Adj l x.1 := by
  by_cases hmu : m = u
  · subst hmu; rw [glueLM_def, ← gluingInl_pointGlueIso_eq_gluingInr L M l m, glue_adj_inl_inl]
    exact ⟨fun h ↦ ⟨rfl, h⟩, And.right⟩
  · exact ⟨fun hadj ↦ (not_glue_adj_inl_inr (pointGlueIso L M l u)
      (Set.mem_singleton_iff.not.mpr x.2) (Set.mem_singleton_iff.not.mpr hmu) hadj.symm).elim,
      fun ⟨h, _⟩ ↦ (hmu h).elim⟩

/-- Explicit graph isomorphism from `singleBranchGraph L M R l r u v` to
`twoPointAttachmentGraph L M R l r u v`. -/
noncomputable def singleBranchGraphIso (u v : VM) :
    singleBranchGraph L M R l r u v ≃g twoPointAttachmentGraph L M R l r u v := by
  let e := singleBranchVertexEquiv L M R l r u v
  let φ₁ := pointGlueIso L M l u; let φ₂ := pointGlueIso (glueLM L M l u) R (gluingInr φ₁ v) r
  have hM : ∀ m, e.symm (.inl m) = gluingInl φ₂ (gluingInr φ₁ m) := fun _ ↦ rfl
  have hL : ∀ x, e.symm (.inr (.inl x)) = gluingInl φ₂ (gluingInl φ₁ x.1) := fun _ ↦ rfl
  have hR : ∀ y, e.symm (.inr (.inr y)) = gluingInr φ₂ y.1 := fun _ ↦ rfl
  have hne : ∀ x : {x : VL // x ≠ l}, gluingInl φ₁ x.1 ≠ gluingInr φ₁ v := fun x h ↦
    x.2 (Set.mem_singleton_iff.mp ((gluingInl_eq_gluingInr_iff φ₁).mp h).1)
  refine ⟨e, fun {w₁ w₂} ↦ ?_⟩
  conv_rhs => rw [← e.symm_apply_apply w₁, ← e.symm_apply_apply w₂]
  apply Iff.symm; generalize e w₁ = z₁, e w₂ = z₂
  rcases z₁ with m₁ | (x₁ | y₁) <;> rcases z₂ with m₂ | (x₂ | y₂)
  · rw [hM, hM, singleBranchGraph_def, glue_adj_inl_inl, glueLM_def, glue_adj_inr_inr,
      twoPointAttachmentGraph_adj]
  · rw [hM, hL, singleBranchGraph_def, glue_adj_inl_inl, glueLM_adj_inr_inl,
      twoPointAttachmentGraph_adj]
  · rw [hM, hR, singleBranchGraph_def, glue_adj_point_right, gluingInr_inj,
      twoPointAttachmentGraph_adj]
  · rw [hL, hM, singleBranchGraph_def, glue_adj_inl_inl, adj_comm, glueLM_adj_inr_inl,
      twoPointAttachmentGraph_adj]
  · rw [hL, hL, singleBranchGraph_def, glue_adj_inl_inl, glueLM_def, glue_adj_inl_inl,
      twoPointAttachmentGraph_adj]
  · rw [hL, hR, singleBranchGraph_def, glue_adj_point_right, twoPointAttachmentGraph_adj]
    exact iff_false_intro fun ⟨h, _⟩ ↦ hne x₁ h
  · rw [hR, hM, singleBranchGraph_def, adj_comm, glue_adj_point_right, gluingInr_inj,
      twoPointAttachmentGraph_adj]
  · rw [hR, hL, singleBranchGraph_def, adj_comm, glue_adj_point_right, twoPointAttachmentGraph_adj]
    exact iff_false_intro fun ⟨h, _⟩ ↦ hne x₂ h
  · rw [hR, hR, singleBranchGraph_def, glue_adj_inr_inr, twoPointAttachmentGraph_adj]

/-- Explicit graph isomorphism from `singleBranchLeftGraph L M R l r u` to
`twoPointAttachmentGraph L M R l r u u`. -/
noncomputable def singleBranchLeftGraphIso (u : VM) :
    singleBranchLeftGraph L M R l r u ≃g twoPointAttachmentGraph L M R l r u u :=
  (singleBranchLeftGraph_eq_singleBranchGraph L M R l r u).symm ▸
    singleBranchGraphIso L M R l r u u

/-- Explicit graph isomorphism from `singleBranchRightGraph L M R l r v` to
`twoPointAttachmentGraph L M R l r v v`. -/
noncomputable def singleBranchRightGraphIso (v : VM) :
    singleBranchRightGraph L M R l r v ≃g twoPointAttachmentGraph L M R l r v v :=
  (singleBranchRightGraph_eq_singleBranchGraph L M R l r v).symm ▸
    singleBranchGraphIso L M R l r v v

private noncomputable def leftHom (a b : VM) : L →g twoPointAttachmentGraph L M R l r a b := by
  classical
  refine ⟨fun x ↦ if hx : x = l then .inl a else .inr (.inl ⟨x, hx⟩), fun {x₁ x₂} h ↦ ?_⟩
  by_cases hx₁ : x₁ = l <;> by_cases hx₂ : x₂ = l
  · exact (L.ne_of_adj h (hx₁.trans hx₂.symm)).elim
  · simp only [hx₁, hx₂, ↓reduceDIte, twoPointAttachmentGraph_adj, true_and]; exact hx₁ ▸ h
  · simp only [hx₁, hx₂, ↓reduceDIte, twoPointAttachmentGraph_adj, true_and]; exact hx₂ ▸ h.symm
  · simp only [hx₁, hx₂, ↓reduceDIte, twoPointAttachmentGraph_adj]; exact h

private lemma reachable_left_twoPointAttachmentGraph (hL : L.Connected) (a b : VM)
    (x : {x : VL // x ≠ l}) :
    (twoPointAttachmentGraph L M R l r a b).Reachable (.inl a) (.inr (.inl x)) := by
  have hl : leftHom L M R l r a b l = .inl a := by simp [leftHom]
  have hx : leftHom L M R l r a b x.1 = .inr (.inl x) := by simp [leftHom, x.2]
  rw [← hl, ← hx]; exact (hL l x.1).map (leftHom L M R l r a b)

end TwoPointModel

section Connectedness

variable {VL VM VR : Type*} (L : SimpleGraph VL) (M : SimpleGraph VM) (R : SimpleGraph VR)

/-- If `L`, `M`, and `R` are connected, then `twoPointAttachmentGraph L M R l r a b` is
connected. -/
theorem connected_twoPointAttachmentGraph (hL : L.Connected) (hM : M.Connected) (hR : R.Connected)
    (l : VL) (r : VR) (a b : VM) : (twoPointAttachmentGraph L M R l r a b).Connected := by
  let G := twoPointAttachmentGraph L M R l r a b
  let mHom : M →g G := ⟨.inl, id⟩
  have hreach : ∀ z : TwoPointVertex VL VM VR l r, G.Reachable (.inl a) z := by
    rintro (m | (x | y))
    · exact (hM a m).map mHom
    · exact reachable_left_twoPointAttachmentGraph L M R l r hL a b x
    · exact ((hM a b).map mHom).trans
        ((reachable_left_twoPointAttachmentGraph R M L r l hR b a y).map
          (twoPointAttachmentSwapIso R M L r l b a).toHom)
  let _ : Nonempty (TwoPointVertex VL VM VR l r) := ⟨.inl a⟩
  exact ⟨fun z₁ z₂ ↦ (hreach z₁).symm.trans (hreach z₂)⟩

/-- If `L`, `M`, and `R` are connected, then `singleBranchGraph L M R l r u v` is connected. -/
theorem connected_singleBranchGraph (hL : L.Connected) (hM : M.Connected) (hR : R.Connected)
    (l : VL) (r : VR) (u v : VM) : (singleBranchGraph L M R l r u v).Connected :=
  (singleBranchGraphIso L M R l r u v).connected_iff.mpr
    (connected_twoPointAttachmentGraph L M R hL hM hR l r u v)

/-- If `L`, `M`, and `R` are connected, then `singleBranchLeftGraph L M R l r u` is connected. -/
theorem connected_singleBranchLeftGraph (hL : L.Connected) (hM : M.Connected) (hR : R.Connected)
    (l : VL) (r : VR) (u : VM) : (singleBranchLeftGraph L M R l r u).Connected :=
  (singleBranchLeftGraphIso L M R l r u).connected_iff.mpr
    (connected_twoPointAttachmentGraph L M R hL hM hR l r u u)

/-- If `L`, `M`, and `R` are connected, then `singleBranchRightGraph L M R l r v` is connected. -/
theorem connected_singleBranchRightGraph (hL : L.Connected) (hM : M.Connected) (hR : R.Connected)
    (l : VL) (r : VR) (v : VM) : (singleBranchRightGraph L M R l r v).Connected :=
  (singleBranchRightGraphIso L M R l r v).connected_iff.mpr
    (connected_twoPointAttachmentGraph L M R hL hM hR l r v v)

end Connectedness

/-! ### Connected induced subgraph classification and exact count formula -/

section ClassificationAndCount

/-- Every vertex `l` in a finite nontrivial connected graph `L` belongs to at least two connected
induced subgraphs of `L` (`{l}` and `Set.univ`). -/
theorem two_le_connectedInducedSubgraphCountAt {VL : Type*} [Finite VL] [Nontrivial VL]
    (L : SimpleGraph VL) (hL : L.Connected) (l : VL) :
    2 ≤ connectedInducedSubgraphCountAt L l := by
  obtain ⟨x, hxl⟩ := exists_ne l
  have hne : ({l} : Set VL) ≠ Set.univ := fun heq ↦
    hxl (Set.mem_singleton_iff.mp (heq.symm ▸ Set.mem_univ x))
  have hsub : ({({l} : Set VL), Set.univ} : Set (Set VL)) ⊆ connectedInducedSubgraphSetAt L l := by
    rintro S (rfl | hSu); · exact singleton_mem_connectedInducedSubgraphSetAt l
    exact Set.mem_singleton_iff.mp hSu ▸ univ_mem_connectedInducedSubgraphSetAt_iff.mpr hL
  rw [connectedInducedSubgraphCountAt_def, Nat.card_coe_set_eq]
  exact (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))

private lemma connected_of_surjective_adj_or_eq {α β : Type*} {H₁ : SimpleGraph α}
    {H₂ : SimpleGraph β} (hH₁ : H₁.Connected) (f : α → β) (hsurj : Function.Surjective f)
    (hadj : ∀ u v, H₁.Adj u v → f u = f v ∨ H₂.Adj (f u) (f v)) : H₂.Connected := by
  have hreach : ∀ u v : α, H₂.Reachable (f u) (f v) := fun u v ↦ by
    obtain ⟨p⟩ := hH₁ u v; induction p with
    | nil => exact Reachable.refl _
    | @cons x y _ hxy _ ih =>
      exact (hadj x y hxy).elim (fun heq ↦ heq ▸ ih) (fun hxy' ↦ hxy'.reachable.trans ih)
  let _ : Nonempty β := hH₁.nonempty.map f
  refine ⟨fun y₁ y₂ ↦ ?_⟩
  obtain ⟨x₁, rfl⟩ := hsurj y₁; obtain ⟨x₂, rfl⟩ := hsurj y₂; exact hreach x₁ x₂

private def leftSummandSet (VL VM VR : Type*) (l : VL) (r : VR) :
    Set (TwoPointVertex VL VM VR l r) := {z | match z with | .inr (.inl _) => True | _ => False}
private def rightSummandSet (VL VM VR : Type*) (l : VL) (r : VR) :
    Set (TwoPointVertex VL VM VR l r) := {z | match z with | .inr (.inr _) => True | _ => False}

/-- The subset of `VL` consisting of all `x ≠ l` belonging to the `L`-complement summand of `S`. -/
def leftBranchSet {VL VM VR : Type*} {l : VL} {r : VR}
    (S : Set (TwoPointVertex VL VM VR l r)) : Set VL :=
  {x : VL | ∃ hx : x ≠ l, (.inr (.inl ⟨x, hx⟩) : TwoPointVertex VL VM VR l r) ∈ S}

theorem leftBranchSet_def {VL VM VR : Type*} {l : VL} {r : VR}
    (S : Set (TwoPointVertex VL VM VR l r)) : leftBranchSet S =
      {x : VL | ∃ hx : x ≠ l, (.inr (.inl ⟨x, hx⟩) : TwoPointVertex VL VM VR l r) ∈ S} := (rfl)
@[simp, grind =] theorem mem_leftBranchSet_iff {VL VM VR : Type*} {l : VL} {r : VR}
    {S : Set (TwoPointVertex VL VM VR l r)} {x : VL} :
    x ∈ leftBranchSet S ↔ ∃ hx : x ≠ l, .inr (.inl ⟨x, hx⟩) ∈ S := .rfl

/-- The subset of `VR` consisting of all `y ≠ r` belonging to the `R`-complement summand of `S`. -/
def rightBranchSet {VL VM VR : Type*} {l : VL} {r : VR}
    (S : Set (TwoPointVertex VL VM VR l r)) : Set VR :=
  {y : VR | ∃ hy : y ≠ r, (.inr (.inr ⟨y, hy⟩) : TwoPointVertex VL VM VR l r) ∈ S}

theorem rightBranchSet_def {VL VM VR : Type*} {l : VL} {r : VR}
    (S : Set (TwoPointVertex VL VM VR l r)) : rightBranchSet S =
      {y : VR | ∃ hy : y ≠ r, (.inr (.inr ⟨y, hy⟩) : TwoPointVertex VL VM VR l r) ∈ S} := (rfl)
@[simp, grind =] theorem mem_rightBranchSet_iff {VL VM VR : Type*} {l : VL} {r : VR}
    {S : Set (TwoPointVertex VL VM VR l r)} {y : VR} :
    y ∈ rightBranchSet S ↔ ∃ hy : y ≠ r, .inr (.inr ⟨y, hy⟩) ∈ S := .rfl

variable {VL VM VR : Type*} (L : SimpleGraph VL) (M : SimpleGraph VM) (R : SimpleGraph VR)
  (l : VL) (r : VR)

private lemma leftBranch_spec_of_connected (a b : VM) {S : Set (TwoPointVertex VL VM VR l r)}
    (hSM : (Sum.inl ⁻¹' S).Nonempty)
    (hS : S ∈ connectedInducedSubgraphSet (twoPointAttachmentGraph L M R l r a b)) :
    (a ∉ Sum.inl ⁻¹' S → leftBranchSet S = ∅) ∧
    (a ∈ Sum.inl ⁻¹' S → insert l (leftBranchSet S) ∈ connectedInducedSubgraphSetAt L l) := by
  classical
  let G := twoPointAttachmentGraph L M R l r a b; obtain ⟨m₀, hm₀⟩ := hSM
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · by_contra hne; obtain ⟨x₀, hx₀, hx₀S⟩ := Set.nonempty_iff_ne_empty.mpr hne
    let A := S ∩ leftSummandSet VL VM VR l r; let B := S \ leftSummandSet VL VM VR l r
    have hSUB : S ⊆ A ∪ B := fun z hz ↦
      if hzL : z ∈ leftSummandSet VL VM VR l r then .inl ⟨hz, hzL⟩ else .inr ⟨hz, hzL⟩
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ hA hB ↦ hB.2 hA.2
    have hno : ∀ z₁ ∈ A, ∀ z₂ ∈ B, ¬ G.Adj z₁ z₂ := by
      rintro (_ | (x₁ | _)) ⟨_, hL₁⟩ (m₂ | (_ | _)) ⟨hz₂S, hnotL₂⟩ hadj <;>
        first | exact hL₁ | exact ha (hadj.1 ▸ hz₂S) | exact hnotL₂ trivial | exact hadj
    exact ((mem_connectedInducedSubgraphSet_union_disjoint_iff hSUB hdisj hno).mp hS).elim
      (fun ⟨hSA, _⟩ ↦ (hSA hm₀).2) (fun ⟨hSB, _⟩ ↦ (hSB hx₀S).2 trivial)
  · rw [mem_connectedInducedSubgraphSetAt_iff]; refine ⟨Set.mem_insert l _, ?_⟩
    let fL : S → (insert l (leftBranchSet S) : Set VL) := fun ⟨z, hz⟩ ↦ match z, hz with
      | .inl _, _ | .inr (.inr _), _ => ⟨l, Set.mem_insert l _⟩
      | .inr (.inl x), hz => ⟨x.1, Set.mem_insert_of_mem l ⟨x.2, hz⟩⟩
    refine connected_of_surjective_adj_or_eq (mem_connectedInducedSubgraphSet_iff.mp hS) fL ?_ ?_
    · rintro ⟨w, rfl | ⟨hwl, hwS⟩⟩; · exact ⟨⟨.inl a, ha⟩, rfl⟩
      exact ⟨⟨.inr (.inl ⟨w, hwl⟩), hwS⟩, rfl⟩
    · rintro ⟨_ | (x₁ | _), _⟩ ⟨_ | (x₂ | _), _⟩ hadj <;>
        first | exact .inl rfl | exact .inr hadj.2 | exact .inr hadj.2.symm |
          exact .inr hadj | exact False.elim hadj

private lemma reachable_leftBranch_of_connected (a b : VM) {S : Set (TwoPointVertex VL VM VR l r)}
    (ha : a ∈ Sum.inl ⁻¹' S)
    (ha_conn : insert l (leftBranchSet S) ∈ connectedInducedSubgraphSetAt L l)
    (x : {x : VL // x ≠ l}) (hxS : .inr (.inl x) ∈ S) :
    ((twoPointAttachmentGraph L M R l r a b).induce S).Reachable
      ⟨.inl a, ha⟩ ⟨.inr (.inl x), hxS⟩ := by
  classical
  have hmem : ∀ w : (insert l (leftBranchSet S) : Set VL), leftHom L M R l r a b w.1 ∈ S := fun w ↦
    if hw : w.1 = l then (by simp [leftHom, hw] : leftHom L M R l r a b w.1 = .inl a) ▸ ha
    else (by simp [leftHom, hw] : leftHom L M R l r a b w.1 = .inr (.inl ⟨w.1, hw⟩)) ▸
      ((Set.mem_insert_iff.mp w.2).resolve_left hw).2
  let gL : L.induce (insert l (leftBranchSet S)) →g
      (twoPointAttachmentGraph L M R l r a b).induce S :=
    ⟨fun w ↦ ⟨leftHom L M R l r a b w.1, hmem w⟩, fun h ↦ (leftHom L M R l r a b).map_rel h⟩
  have hl_eq : gL ⟨l, Set.mem_insert l _⟩ = ⟨.inl a, ha⟩ := Subtype.ext (by simp [gL, leftHom])
  have hx_eq : gL ⟨x.1, Set.mem_insert_of_mem l ⟨x.2, hxS⟩⟩ = ⟨.inr (.inl x), hxS⟩ :=
    Subtype.ext (by simp [gL, leftHom, x.2])
  rw [← hl_eq, ← hx_eq]
  exact ((mem_connectedInducedSubgraphSetAt_iff.mp ha_conn).2
    ⟨l, Set.mem_insert l _⟩ ⟨x.1, Set.mem_insert_of_mem l ⟨x.2, hxS⟩⟩).map gL

/-- Classification of connected induced subgraphs `S` of `twoPointAttachmentGraph L M R l r a b`
that meet `VM`: `Sum.inl ⁻¹' S` induces a connected subgraph of `M`, `leftBranchSet S` is empty if
`a ∉ Sum.inl ⁻¹' S` and extends by `l` to an element of `connectedInducedSubgraphSetAt L l` if
`a ∈ Sum.inl ⁻¹' S`, and symmetrically for `rightBranchSet S` at `b` and `r`. -/
theorem mem_connectedInducedSubgraphSet_twoPointAttachmentGraph_of_nonempty_iff
    (a b : VM) {S : Set (TwoPointVertex VL VM VR l r)} (hSM : (Sum.inl ⁻¹' S).Nonempty) :
    S ∈ connectedInducedSubgraphSet (twoPointAttachmentGraph L M R l r a b) ↔
      Sum.inl ⁻¹' S ∈ connectedInducedSubgraphSet M ∧
      (a ∉ Sum.inl ⁻¹' S → leftBranchSet S = ∅) ∧
      (a ∈ Sum.inl ⁻¹' S → insert l (leftBranchSet S) ∈ connectedInducedSubgraphSetAt L l) ∧
      (b ∉ Sum.inl ⁻¹' S → rightBranchSet S = ∅) ∧
      (b ∈ Sum.inl ⁻¹' S → insert r (rightBranchSet S) ∈ connectedInducedSubgraphSetAt R r) := by
  let G := twoPointAttachmentGraph L M R l r a b; let SM : Set VM := Sum.inl ⁻¹' S
  let S_swap : Set (TwoPointVertex VR VM VL r l) := swapTwoPointVertex.symm ⁻¹' S
  have hswap_img : (twoPointAttachmentSwapIso L M R l r a b) '' S = S_swap := by
    ext z; refine ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ ?_,
      fun hz ↦ ⟨swapTwoPointVertex.symm z, hz, swapTwoPointVertex.apply_symm_apply z⟩⟩
    change swapTwoPointVertex.symm (swapTwoPointVertex w) ∈ S
    rwa [swapTwoPointVertex.symm_apply_apply]
  constructor
  · intro hS
    have hL_spec := leftBranch_spec_of_connected L M R l r a b hSM hS
    have hR_spec : (b ∉ SM → rightBranchSet S = ∅) ∧
        (b ∈ SM → insert r (rightBranchSet S) ∈ connectedInducedSubgraphSetAt R r) :=
      leftBranch_spec_of_connected R M L r l b a (S := S_swap) hSM
        (hswap_img ▸ (image_mem_connectedInducedSubgraphSet_iff_of_iso
          (twoPointAttachmentSwapIso L M R l r a b)).mpr hS)
    have ha_of_L : ∀ x : {x : VL // x ≠ l}, .inr (.inl x) ∈ S → a ∈ SM := fun x hx ↦ by
      by_contra ha; exact Set.notMem_empty x.1 (hL_spec.1 ha ▸ ⟨x.2, hx⟩)
    have hb_of_R : ∀ y : {y : VR // y ≠ r}, .inr (.inr y) ∈ S → b ∈ SM := fun y hy ↦ by
      by_contra hb; exact Set.notMem_empty y.1 (hR_spec.1 hb ▸ ⟨y.2, hy⟩)
    refine ⟨mem_connectedInducedSubgraphSet_iff.mpr ?_,
      hL_spec.1, hL_spec.2, hR_spec.1, hR_spec.2⟩
    let fM : S → SM := fun ⟨z, hz⟩ ↦ match z, hz with
      | .inl m, hz => ⟨m, hz⟩ | .inr (.inl x), hz => ⟨a, ha_of_L x hz⟩
      | .inr (.inr y), hz => ⟨b, hb_of_R y hz⟩
    refine connected_of_surjective_adj_or_eq (mem_connectedInducedSubgraphSet_iff.mp hS) fM
      (fun ⟨m, hm⟩ ↦ ⟨⟨.inl m, hm⟩, rfl⟩) ?_
    rintro ⟨_ | (_ | _), _⟩ ⟨_ | (_ | _), _⟩ hadj <;>
      first | exact .inr hadj | exact .inl (Subtype.ext hadj.1) |
        exact .inl (Subtype.ext hadj.1.symm) | exact .inl rfl | exact False.elim hadj
  · rintro ⟨hM_conn, ha_empty, ha_conn, hb_empty, hb_conn⟩
    obtain ⟨m₀, hm₀⟩ := hSM; rw [mem_connectedInducedSubgraphSet_iff]
    let gM : M.induce SM →g G.induce S := ⟨fun w ↦ ⟨.inl w.1, w.2⟩, id⟩
    have hreachM : ∀ (m : VM) (hm : m ∈ SM),
        (G.induce S).Reachable ⟨.inl m₀, hm₀⟩ ⟨.inl m, hm⟩ := fun m hm ↦
      ((mem_connectedInducedSubgraphSet_iff.mp hM_conn) ⟨m₀, hm₀⟩ ⟨m, hm⟩).map gM
    have hreach : ∀ z : S, (G.induce S).Reachable ⟨.inl m₀, hm₀⟩ z := by
      rintro ⟨m | (x | y), hz⟩
      · exact hreachM m hz
      · have ha : a ∈ SM := by
          by_contra ha; exact Set.notMem_empty x.1 (ha_empty ha ▸ ⟨x.2, hz⟩)
        exact (hreachM a ha).trans
          (reachable_leftBranch_of_connected L M R l r a b ha (ha_conn ha) x hz)
      · have hb : b ∈ SM := by
          by_contra hb; exact Set.notMem_empty y.1 (hb_empty hb ▸ ⟨y.2, hz⟩)
        let gSwap : (twoPointAttachmentGraph R M L r l b a).induce S_swap →g G.induce S :=
          ⟨fun w ↦ ⟨swapTwoPointVertex.symm w.1, w.2⟩, fun {w₁ w₂} h ↦ by
            rcases w₁ with ⟨_ | (_ | _), _⟩ <;> rcases w₂ with ⟨_ | (_ | _), _⟩ <;> exact h⟩
        exact (hreachM b hb).trans ((reachable_leftBranch_of_connected R M L r l b a (S := S_swap)
          hb (hb_conn hb) y hz).map gSwap)
    let _ : Nonempty S := ⟨⟨.inl m₀, hm₀⟩⟩
    exact ⟨fun z₁ z₂ ↦ (hreach z₁).symm.trans (hreach z₂)⟩

private def LeftAttachmentFiber {VL VM : Type*} (L : SimpleGraph VL) (l : VL) (a : VM)
    (SM : Set VM) : Type _ :=
  {U : Set VL // l ∉ U ∧ (a ∉ SM → U = ∅) ∧
    (a ∈ SM → insert l U ∈ connectedInducedSubgraphSetAt L l)}

private def leftAttachmentFiberEquivOfMem {VL VM : Type*} (L : SimpleGraph VL) (l : VL)
    {a : VM} {SM : Set VM} (ha : a ∈ SM) :
    LeftAttachmentFiber L l a SM ≃ connectedInducedSubgraphSetAt L l where
  toFun U := ⟨insert l U.1, U.2.2.2 ha⟩
  invFun T := ⟨T.1 \ {l}, fun h ↦ h.2 (Set.mem_singleton l), fun hna ↦ (hna ha).elim, fun _ ↦ by
    rw [Set.insert_sdiff_singleton,
      Set.insert_eq_of_mem (mem_connectedInducedSubgraphSetAt_iff.mp T.2).1]; exact T.2⟩
  left_inv U := Subtype.ext (Set.insert_sdiff_self_of_notMem U.2.1)
  right_inv T := Subtype.ext (by
    dsimp only; rw [Set.insert_sdiff_singleton,
      Set.insert_eq_of_mem (mem_connectedInducedSubgraphSetAt_iff.mp T.2).1])

private def leftAttachmentFiberEquivOfNotMem {VL VM : Type*} (L : SimpleGraph VL) (l : VL)
    {a : VM} {SM : Set VM} (ha : a ∉ SM) : LeftAttachmentFiber L l a SM ≃ Unit :=
  ⟨fun _ ↦ (), fun _ ↦ ⟨∅, Set.notMem_empty l, fun _ ↦ rfl, fun h ↦ (ha h).elim⟩,
    fun U ↦ Subtype.ext (U.2.2.1 ha).symm, fun _ ↦ rfl⟩

private def leftSummandIso (a b : VM) : L.induce ({l}ᶜ : Set VL) ≃g
    (twoPointAttachmentGraph L M R l r a b).induce (leftSummandSet VL VM VR l r) :=
  ⟨⟨fun x ↦ ⟨.inr (.inl ⟨x.1, x.2⟩), trivial⟩,
    fun ⟨z, hz⟩ ↦ match z, hz with | .inr (.inl x), _ => ⟨x.1, x.2⟩,
    fun _ ↦ rfl, fun ⟨z, hz⟩ ↦ by rcases z with _ | (_ | _) <;> first | exact hz.elim | rfl⟩, .rfl⟩

private def rightSummandIso (a b : VM) : R.induce ({r}ᶜ : Set VR) ≃g
    (twoPointAttachmentGraph L M R l r a b).induce (rightSummandSet VL VM VR l r) :=
  ⟨⟨fun y ↦ ⟨.inr (.inr ⟨y.1, y.2⟩), trivial⟩,
    fun ⟨z, hz⟩ ↦ match z, hz with | .inr (.inr y), _ => ⟨y.1, y.2⟩,
    fun _ ↦ rfl, fun ⟨z, hz⟩ ↦ by rcases z with _ | (_ | _) <;> first | exact hz.elim | rfl⟩, .rfl⟩

private def middleInterSubgraphEquiv (a b : VM) :
    {S : Set (TwoPointVertex VL VM VR l r) | (Sum.inl ⁻¹' S).Nonempty ∧
      S ∈ connectedInducedSubgraphSet (twoPointAttachmentGraph L M R l r a b)} ≃
      (Σ SM : connectedInducedSubgraphSet M,
        LeftAttachmentFiber L l a SM.1 × LeftAttachmentFiber R r b SM.1) :=
  let asm (SM : Set VM) (UL : Set VL) (UR : Set VR) : Set (TwoPointVertex VL VM VR l r) :=
    {z | match z with | .inl m => m ∈ SM | .inr (.inl x) => x.1 ∈ UL | .inr (.inr y) => y.1 ∈ UR}
  have hL_asm : ∀ (SM : Set VM) (UL : Set VL) (UR : Set VR), l ∉ UL →
      leftBranchSet (asm SM UL UR) = UL := fun _ _ _ hl ↦
    Set.ext fun _ ↦ ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨fun hxl ↦ hl (hxl ▸ hx), hx⟩⟩
  have hR_asm : ∀ (SM : Set VM) (UL : Set VL) (UR : Set VR), r ∉ UR →
      rightBranchSet (asm SM UL UR) = UR := fun _ _ _ hr ↦
    Set.ext fun _ ↦ ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨fun hyr ↦ hr (hyr ▸ hy), hy⟩⟩
  { toFun := fun S ↦
      let h := (mem_connectedInducedSubgraphSet_twoPointAttachmentGraph_of_nonempty_iff
        L M R l r a b S.2.1).mp S.2.2
      ⟨⟨Sum.inl ⁻¹' S.1, h.1⟩, ⟨leftBranchSet S.1, fun ⟨hll, _⟩ ↦ hll rfl, h.2.1, h.2.2.1⟩,
        ⟨rightBranchSet S.1, fun ⟨hrr, _⟩ ↦ hrr rfl, h.2.2.2.1, h.2.2.2.2⟩⟩
    invFun := fun ⟨SM, UL, UR⟩ ↦
      have hne : (Sum.inl ⁻¹' asm SM.1 UL.1 UR.1).Nonempty :=
        nonempty_of_mem_connectedInducedSubgraphSet SM.2
      ⟨asm SM.1 UL.1 UR.1, hne, by
        rw [mem_connectedInducedSubgraphSet_twoPointAttachmentGraph_of_nonempty_iff
          L M R l r a b hne, hL_asm SM.1 UL.1 UR.1 UL.2.1, hR_asm SM.1 UL.1 UR.1 UR.2.1]
        exact ⟨SM.2, UL.2.2.1, UL.2.2.2, UR.2.2.1, UR.2.2.2⟩⟩
    left_inv := fun S ↦ Subtype.ext (by
      ext (m | (x | y)); · rfl
      · exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨x.2, hx⟩⟩
      · exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨y.2, hy⟩⟩)
    right_inv := fun ⟨SM, UL, UR⟩ ↦ Sigma.ext (Subtype.ext rfl) (heq_of_eq (Prod.ext
      (Subtype.ext (hL_asm SM.1 UL.1 UR.1 UL.2.1))
      (Subtype.ext (hR_asm SM.1 UL.1 UR.1 UR.2.1)))) }

private noncomputable def fourQuadrantEquiv {VM : Type*} (C : Set (Set VM)) (a b : VM) :
    C ≃ {S : Set VM | S ∈ C ∧ a ∈ S ∧ b ∈ S} ⊕ {S : Set VM | S ∈ C ∧ a ∈ S ∧ b ∉ S} ⊕
      {S : Set VM | S ∈ C ∧ a ∉ S ∧ b ∈ S} ⊕ {S : Set VM | S ∈ C ∧ a ∉ S ∧ b ∉ S} := by
  classical
  exact
    { toFun := fun S ↦ if ha : a ∈ S.1 then
          if hb : b ∈ S.1 then .inl ⟨S.1, S.2, ha, hb⟩ else .inr (.inl ⟨S.1, S.2, ha, hb⟩)
        else if hb : b ∈ S.1 then .inr (.inr (.inl ⟨S.1, S.2, ha, hb⟩))
          else .inr (.inr (.inr ⟨S.1, S.2, ha, hb⟩))
      invFun := fun
        | .inl S | .inr (.inl S) | .inr (.inr (.inl S)) | .inr (.inr (.inr S)) => ⟨S.1, S.2.1⟩
      left_inv := fun S ↦ by by_cases ha : a ∈ S.1 <;> by_cases hb : b ∈ S.1 <;> simp [ha, hb]
      right_inv := by rintro (S | S | S | S) <;> simp [S.2.2.1, S.2.2.2] }

/-- Exact closed-form count of connected induced subgraphs of
`twoPointAttachmentGraph L M R l r a b` on finite vertex types, valid for arbitrary (possibly
equal) attachment vertices `a, b : VM`. -/
theorem connectedInducedSubgraphCount_twoPointAttachmentGraph
    [Finite VL] [Finite VM] [Finite VR] (a b : VM) :
    connectedInducedSubgraphCount (twoPointAttachmentGraph L M R l r a b) =
      connectedInducedSubgraphCount (L.induce ({l}ᶜ : Set VL)) +
      connectedInducedSubgraphCount (R.induce ({r}ᶜ : Set VR)) +
      Nat.card {S : Set VM | S ∈ connectedInducedSubgraphSet M ∧ a ∈ S ∧ b ∈ S} *
        connectedInducedSubgraphCountAt L l * connectedInducedSubgraphCountAt R r +
      Nat.card {S : Set VM | S ∈ connectedInducedSubgraphSet M ∧ a ∈ S ∧ b ∉ S} *
        connectedInducedSubgraphCountAt L l +
      Nat.card {S : Set VM | S ∈ connectedInducedSubgraphSet M ∧ a ∉ S ∧ b ∈ S} *
        connectedInducedSubgraphCountAt R r +
      Nat.card {S : Set VM | S ∈ connectedInducedSubgraphSet M ∧ a ∉ S ∧ b ∉ S} := by
  classical
  have := Fintype.ofFinite VL; have := Fintype.ofFinite VM; have := Fintype.ofFinite VR
  let G := twoPointAttachmentGraph L M R l r a b; let C := connectedInducedSubgraphSet M
  let CL := {S | S ⊆ leftSummandSet VL VM VR l r ∧ S ∈ connectedInducedSubgraphSet G}
  let CR := {S | S ⊆ rightSummandSet VL VM VR l r ∧ S ∈ connectedInducedSubgraphSet G}
  let CM := {S | (Sum.inl ⁻¹' S).Nonempty ∧ S ∈ connectedInducedSubgraphSet G}
  have hpart : connectedInducedSubgraphSet G = (CL ∪ CR) ∪ CM := by
    ext S; refine ⟨fun hS ↦ ?_, fun h ↦ h.elim (fun h' ↦ h'.elim And.right And.right) And.right⟩
    by_cases hM : (Sum.inl ⁻¹' S).Nonempty; · exact .inr ⟨hM, hS⟩
    have hSUB : S ⊆ leftSummandSet VL VM VR l r ∪ rightSummandSet VL VM VR l r := by
      rintro (m | (_ | _)) hz; · exact (hM ⟨m, hz⟩).elim
      · exact .inl trivial
      · exact .inr trivial
    have hdisj : Disjoint (leftSummandSet VL VM VR l r) (rightSummandSet VL VM VR l r) := by
      rw [Set.disjoint_left]; rintro (_ | (_ | _)) h₁ h₂ <;> first | exact h₁ | exact h₂
    have hno : ∀ z₁ ∈ leftSummandSet VL VM VR l r,
        ∀ z₂ ∈ rightSummandSet VL VM VR l r, ¬ G.Adj z₁ z₂ := by
      rintro (_ | (_ | _)) h₁ (_ | (_ | _)) h₂ hadj <;> first | exact h₁ | exact h₂ | exact hadj
    exact .inl ((mem_connectedInducedSubgraphSet_union_disjoint_iff hSUB hdisj hno).mp hS)
  have hdisjLR : Disjoint CL CR := Set.disjoint_left.mpr fun S ⟨hSL, hS⟩ ⟨hSR, _⟩ ↦ by
    obtain ⟨_ | (_ | _), hz⟩ := nonempty_of_mem_connectedInducedSubgraphSet hS <;>
      first | exact hSL hz | exact hSR hz
  have hdisjM : Disjoint (CL ∪ CR) CM := Set.disjoint_left.mpr fun S hLR ⟨⟨_, hm⟩, _⟩ ↦
    hLR.elim (fun h ↦ h.1 (Set.mem_preimage.mp hm)) (fun h ↦ h.1 (Set.mem_preimage.mp hm))
  have hcardL : CL.ncard = connectedInducedSubgraphCount (L.induce ({l}ᶜ : Set VL)) := by
    rw [← Nat.card_coe_set_eq, ← connectedInducedSubgraphCount_induce,
      connectedInducedSubgraphCount_eq_of_iso (leftSummandIso L M R l r a b)]
  have hcardR : CR.ncard = connectedInducedSubgraphCount (R.induce ({r}ᶜ : Set VR)) := by
    rw [← Nat.card_coe_set_eq, ← connectedInducedSubgraphCount_induce,
      connectedInducedSubgraphCount_eq_of_iso (rightSummandIso L M R l r a b)]
  have : Finite (connectedInducedSubgraphSetAt L l) := Set.toFinite _
  have : Finite (connectedInducedSubgraphSetAt R r) := Set.toFinite _
  have hsig : (Σ SM : C, LeftAttachmentFiber L l a SM.1 × LeftAttachmentFiber R r b SM.1) ≃
      ({S : Set VM | S ∈ C ∧ a ∈ S ∧ b ∈ S} ×
        connectedInducedSubgraphSetAt L l × connectedInducedSubgraphSetAt R r) ⊕
      ({S : Set VM | S ∈ C ∧ a ∈ S ∧ b ∉ S} × connectedInducedSubgraphSetAt L l) ⊕
      ({S : Set VM | S ∈ C ∧ a ∉ S ∧ b ∈ S} × connectedInducedSubgraphSetAt R r) ⊕
      {S : Set VM | S ∈ C ∧ a ∉ S ∧ b ∉ S} :=
    (Equiv.sigmaCongrLeft (fourQuadrantEquiv C a b).symm).symm.trans
      ((Equiv.sumSigmaDistrib _).trans (Equiv.sumCongr
        (Equiv.sigmaEquivProdOfEquiv fun S ↦ Equiv.prodCongr
          (leftAttachmentFiberEquivOfMem L l S.2.2.1) (leftAttachmentFiberEquivOfMem R r S.2.2.2))
        ((Equiv.sumSigmaDistrib _).trans (Equiv.sumCongr
          (Equiv.sigmaEquivProdOfEquiv fun S ↦
            (Equiv.prodCongr (leftAttachmentFiberEquivOfMem L l S.2.2.1)
              (leftAttachmentFiberEquivOfNotMem R r S.2.2.2)).trans (Equiv.prodPUnit _))
          ((Equiv.sumSigmaDistrib _).trans (Equiv.sumCongr
            (Equiv.sigmaEquivProdOfEquiv fun S ↦
              (Equiv.prodCongr (leftAttachmentFiberEquivOfNotMem L l S.2.2.1)
                (leftAttachmentFiberEquivOfMem R r S.2.2.2)).trans (Equiv.punitProd _))
            ((Equiv.sigmaEquivProdOfEquiv fun S ↦
              (Equiv.prodCongr (leftAttachmentFiberEquivOfNotMem L l S.2.2.1)
                (leftAttachmentFiberEquivOfNotMem R r S.2.2.2)).trans
                (Equiv.prodPUnit Unit)).trans (Equiv.prodPUnit _))))))))
  rw [connectedInducedSubgraphCount_def, hpart, Nat.card_coe_set_eq,
    Set.ncard_union_eq hdisjM (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hdisjLR (Set.toFinite _) (Set.toFinite _), hcardL, hcardR,
    ← Nat.card_coe_set_eq, Nat.card_congr ((middleInterSubgraphEquiv L M R l r a b).trans hsig),
    Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_prod, ← connectedInducedSubgraphCountAt_def, ← connectedInducedSubgraphCountAt_def]
  ring
end ClassificationAndCount

/-! ### Strict connected induced subgraph inequality and intended-domain witness -/

section InequalityAndWitness
private lemma card_quadrant_self {VM : Type*} [Finite VM] (C : Set (Set VM)) (P : Set VM → Prop)
    (y : VM) : Nat.card {S : Set VM | S ∈ C ∧ P S ∧ P S} =
      Nat.card {S : Set VM | S ∈ C ∧ P S ∧ y ∈ S} +
      Nat.card {S : Set VM | S ∈ C ∧ P S ∧ y ∉ S} := by
  classical
  have := Fintype.ofFinite VM; rw [← Nat.card_sum]; exact Nat.card_congr
    { toFun := fun S ↦ if hy : y ∈ S.1 then .inl ⟨S.1, S.2.1, S.2.2.1, hy⟩
        else .inr ⟨S.1, S.2.1, S.2.2.1, hy⟩
      invFun := fun | .inl S | .inr S => ⟨S.1, S.2.1, S.2.2.1, S.2.2.1⟩
      left_inv := fun S ↦ by by_cases hy : y ∈ S.1 <;> simp [hy]
      right_inv := by rintro (S | S) <;> simp [S.2.2.2] }

private lemma singleBranch_arith_lt {q c10 c01 pL pR : ℕ}
    (hpL : 2 ≤ pL) (hpR : 2 ≤ pR) (hc10 : 1 ≤ c10) :
    q + (c10 * pL + c01 * pR) < q + (c10 * (pL * pR) + c01) ∨
    q + (c10 * pL + c01 * pR) < q + (c01 * (pL * pR) + c10) := by
  by_contra! h; obtain ⟨dL, rfl⟩ := Nat.exists_eq_add_of_le' hpL
  obtain ⟨dR, rfl⟩ := Nat.exists_eq_add_of_le' hpR; have hsum := Nat.add_le_add h.1 h.2
  have hid : (q + (c10 * ((dL + 2) * (dR + 2)) + c01)) +
      (q + (c01 * ((dL + 2) * (dR + 2)) + c10)) =
      (q + (c10 * (dL + 2) + c01 * (dR + 2))) + (q + (c10 * (dL + 2) + c01 * (dR + 2))) +
      (c10 * ((dL + 2) * dR) + c01 * (dL * (dR + 2)) + c10 + c01) := by ring
  omega

/-- Strict single-branch inequality on the concrete model `twoPointAttachmentGraph`: if `L` and `R`
are finite nontrivial connected graphs, `M` is finite, and `u ≠ v` in `VM`, then attaching both `L`
and `R` at `u` or attaching both at `v` strictly increases `connectedInducedSubgraphCount`. -/
theorem twoPointAttachmentGraph_connectedInducedSubgraphCount_gt
    {VL VM VR : Type*} [Finite VL] [Finite VM] [Finite VR] [Nontrivial VL] [Nontrivial VR]
    (L : SimpleGraph VL) (M : SimpleGraph VM) (R : SimpleGraph VR)
    (hL : L.Connected) (hR : R.Connected) (l : VL) (r : VR) {u v : VM} (huv : u ≠ v) :
    connectedInducedSubgraphCount (twoPointAttachmentGraph L M R l r u v) <
      connectedInducedSubgraphCount (twoPointAttachmentGraph L M R l r u u) ∨
    connectedInducedSubgraphCount (twoPointAttachmentGraph L M R l r u v) <
      connectedInducedSubgraphCount (twoPointAttachmentGraph L M R l r v v) := by
  let C := connectedInducedSubgraphSet M
  let c11 := Nat.card {S : Set VM | S ∈ C ∧ u ∈ S ∧ v ∈ S}
  let c10 := Nat.card {S : Set VM | S ∈ C ∧ u ∈ S ∧ v ∉ S}
  let c01 := Nat.card {S : Set VM | S ∈ C ∧ u ∉ S ∧ v ∈ S}
  let c00 := Nat.card {S : Set VM | S ∈ C ∧ u ∉ S ∧ v ∉ S}
  let pL := connectedInducedSubgraphCountAt L l; let pR := connectedInducedSubgraphCountAt R r
  let q := connectedInducedSubgraphCount (L.induce ({l}ᶜ : Set VL)) +
    connectedInducedSubgraphCount (R.induce ({r}ᶜ : Set VR)) + c11 * pL * pR + c00
  have hc10 : 1 ≤ c10 := by
    have : Nonempty {S : Set VM | S ∈ C ∧ u ∈ S ∧ v ∉ S} :=
      ⟨⟨{u}, singleton_mem_connectedInducedSubgraphSet u, Set.mem_singleton u,
        Set.mem_singleton_iff.not.mpr huv.symm⟩⟩
    exact Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  have hcomm : ∀ (P Q : Set VM → Prop),
      Nat.card {S : Set VM | S ∈ C ∧ P S ∧ Q S} = Nat.card {S : Set VM | S ∈ C ∧ Q S ∧ P S} :=
    fun _ _ ↦ Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦ and_comm)
  have h0a : ∀ x : VM, Nat.card {S : Set VM | S ∈ C ∧ x ∈ S ∧ x ∉ S} = 0 :=
    fun _ ↦ @Nat.card_of_isEmpty _ ⟨fun S ↦ S.2.2.2 S.2.2.1⟩
  have h0b : ∀ x : VM, Nat.card {S : Set VM | S ∈ C ∧ x ∉ S ∧ x ∈ S} = 0 :=
    fun _ ↦ @Nat.card_of_isEmpty _ ⟨fun S ↦ S.2.2.1 S.2.2.2⟩
  have hG : connectedInducedSubgraphCount (twoPointAttachmentGraph L M R l r u v) =
      q + (c10 * pL + c01 * pR) := by
    rw [connectedInducedSubgraphCount_twoPointAttachmentGraph]
    change _ + _ + c11 * pL * pR + c10 * pL + c01 * pR + c00 = q + _; dsimp only [q]; ring
  have hGp : connectedInducedSubgraphCount (twoPointAttachmentGraph L M R l r u u) =
      q + (c10 * (pL * pR) + c01) := by
    rw [connectedInducedSubgraphCount_twoPointAttachmentGraph, card_quadrant_self C (u ∈ ·) v,
      card_quadrant_self C (u ∉ ·) v, h0a u, h0b u]
    change _ + _ + (c11 + c10) * pL * pR + 0 * pL + 0 * pR + (c01 + c00) = q + _
    dsimp only [q]; ring
  have hGpp : connectedInducedSubgraphCount (twoPointAttachmentGraph L M R l r v v) =
      q + (c01 * (pL * pR) + c10) := by
    rw [connectedInducedSubgraphCount_twoPointAttachmentGraph, card_quadrant_self C (v ∈ ·) u,
      card_quadrant_self C (v ∉ ·) u, h0a v, h0b v,
      hcomm (v ∈ ·) (u ∈ ·), hcomm (v ∈ ·) (u ∉ ·), hcomm (v ∉ ·) (u ∈ ·), hcomm (v ∉ ·) (u ∉ ·)]
    change _ + _ + (c11 + c01) * pL * pR + 0 * pL + 0 * pR + (c10 + c00) = q + _
    dsimp only [q]; ring
  rw [hG, hGp, hGpp]
  exact singleBranch_arith_lt (two_le_connectedInducedSubgraphCountAt L hL l)
    (two_le_connectedInducedSubgraphCountAt R hR r) hc10

/-- Single-branch shifting inequality for glued simple graphs: given finite nontrivial connected
graphs `L` and `R`, a finite graph `M`, vertices `l : VL` and `r : VR`, and distinct vertices
`u ≠ v` in `VM`, either `singleBranchLeftGraph L M R l r u` or `singleBranchRightGraph L M R l r v`
has strictly more connected induced subgraphs than `singleBranchGraph L M R l r u v`. -/
theorem singleBranch_connectedInducedSubgraphCount_gt
    {VL VM VR : Type*} [Finite VL] [Finite VM] [Finite VR] [Nontrivial VL] [Nontrivial VR]
    (L : SimpleGraph VL) (M : SimpleGraph VM) (R : SimpleGraph VR)
    (hL : L.Connected) (hR : R.Connected) (l : VL) (r : VR) {u v : VM} (huv : u ≠ v) :
    connectedInducedSubgraphCount (singleBranchGraph L M R l r u v) <
      connectedInducedSubgraphCount (singleBranchLeftGraph L M R l r u) ∨
    connectedInducedSubgraphCount (singleBranchGraph L M R l r u v) <
      connectedInducedSubgraphCount (singleBranchRightGraph L M R l r v) := by
  rw [connectedInducedSubgraphCount_eq_of_iso (singleBranchGraphIso L M R l r u v),
    connectedInducedSubgraphCount_eq_of_iso (singleBranchLeftGraphIso L M R l r u),
    connectedInducedSubgraphCount_eq_of_iso (singleBranchRightGraphIso L M R l r v)]
  exact twoPointAttachmentGraph_connectedInducedSubgraphCount_gt L M R hL hR l r huv

/-- Concrete non-degenerate intended-domain witness (`L = K₃`, `M = pathGraph 3`, `R = K₃`, `u = 0`,
`v = 2`) inhabiting all hypotheses of `connected_singleBranchGraph` and
`singleBranch_connectedInducedSubgraphCount_gt` on connected graphs where `M` is neither complete
nor edgeless and `u, v` are nonadjacent. -/
theorem exists_singleBranch_nondegenerate_witness :
    ∃ (L M R : SimpleGraph (Fin 3)) (l r u v : Fin 3),
      L.Connected ∧ M.Connected ∧ R.Connected ∧ M ≠ ⊤ ∧ M ≠ ⊥ ∧ u ≠ v ∧ ¬ M.Adj u v ∧
      (singleBranchGraph L M R l r u v).Connected ∧
      (connectedInducedSubgraphCount (singleBranchGraph L M R l r u v) <
          connectedInducedSubgraphCount (singleBranchLeftGraph L M R l r u) ∨
        connectedInducedSubgraphCount (singleBranchGraph L M R l r u v) <
          connectedInducedSubgraphCount (singleBranchRightGraph L M R l r v)) := by
  have hM : (pathGraph 3).Connected := connected_pathGraph.mpr (by decide)
  refine ⟨⊤, pathGraph 3, ⊤, 0, 0, 0, 2, connected_top, hM, connected_top, ?_, ?_, by decide, ?_,
    connected_singleBranchGraph _ _ _ connected_top hM connected_top 0 0 0 2,
    singleBranch_connectedInducedSubgraphCount_gt _ _ _ connected_top connected_top 0 0
      (by decide)⟩
  · intro htop; have hadj : (pathGraph 3).Adj 0 2 := htop ▸ (top_adj (0 : Fin 3) 2).mpr (by decide)
    rw [pathGraph_adj] at hadj; omega
  · intro hbot; have hadj : (pathGraph 3).Adj 0 1 := by rw [pathGraph_adj]; omega
    exact (hbot ▸ hadj : (⊥ : SimpleGraph (Fin 3)).Adj 0 1)
  · rw [pathGraph_adj]; omega
end InequalityAndWitness
end Papers.arxiv_2303_01964
