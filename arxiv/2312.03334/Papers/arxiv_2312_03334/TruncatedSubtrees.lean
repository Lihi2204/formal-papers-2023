module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hartnick, Merlin Incerti-Medici,
   "Automorphisms of self-similar trees", arXiv:2312.03334, https://arxiv.org/abs/2312.03334.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2312_03334.Covering
public import Papers.arxiv_2312_03334.MyhillNerode

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.TFAE

/-!
# Truncated Subtrees and Finite-Level Geometric Nerode Stabilization

Formalization under standard Lean axioms of the truncated-subtree and finite-level stabilization
results from Section 4.4 of Tobias Hartnick and Merlin Incerti-Medici, *Automorphisms of
self-similar trees* (`arXiv:2312.03334`).

## Main declarations

* `truncatedSubtree`, `isTree_truncatedSubtree`, `truncatedSubtreeRestrict`,
  `truncatedSubtreeOfInducedSubgraphIso`, `truncatedSubtree_succ_iso_iff`:
  depth-`d` truncated subtrees `T_v^{(d)}`, tree preservation, depth restriction, and child-level
  characterization.
* `graphNerodeRel`, `graphNerodeRel_iff_exists`, `graphNerodeRel_equivalence`,
  `graphNerodeRelAt`, `graphNerodeRelAt_iff_exists`, `graphNerodeRelAt_equivalence`,
  `graphNerodeRelAt_zero`, `graphNerodeRelAt_of_succ`:
  the geometric Nerode equivalence relation `≡` and its depth-`d` approximations `≡_d` on `A`.
* `graphNerodeRelAt_succ_iff`, `graphNerodeRelAt_stabilize_ge`, `graphNerodeRelAt_stabilize_full`,
  `exists_stabilization_lt_card`, `graphNerodeRel_tfae`:
  fiberwise star-count step, stabilization of `≡_d` at depth `< |Q|`, and the three-way
  characterization Lemma `\label{lem:finite.levels.determine.full.subtree}`.

## Source correspondence

* Section 4.4, Remark (Geometric Nerode equivalence, lines 741–766):
  `truncatedSubtree`, `graphNerodeRel`, `graphNerodeRelAt`.
* Section 4.4, Lemma `\label{lem:finite.levels.determine.full.subtree}` (lines 772–803):
  `graphNerodeRel_tfae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_03334

universe u v u₁ v₁ u₂ v₂

/-! ### 1. Truncated subtrees and path decomposition -/

private theorem length_mapPath {U : Type u₁} {V : Type u₂} [Quiver.{v₁} U] [Quiver.{v₂} V]
    (F : U ⥤q V) {a b : U} : ∀ (p : Quiver.Path a b), (F.mapPath p).length = p.length
  | .nil => rfl
  | .cons q _ => by simp [length_mapPath F q]

private theorem length_castPath {V : Type u} [Quiver.{v} V] {a₁ a₂ b₁ b₂ : V}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (p : Quiver.Path a₁ b₁) :
    (p.cast ha hb).length = p.length := by
  subst ha hb
  rfl

private theorem path_eq_nil_or_firstEdge {V : Type u} [Quiver.{v} V] {a b : V}
    (p : Quiver.Path a b) :
    (∃ h : a = b, p = Quiver.Path.nil.cast rfl h) ∨
      ∃ (s : Quiver.Star a) (q : Quiver.Path s.1 b),
        p = s.2.toPath.comp q ∧ q.length + 1 = p.length := by
  induction p with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons x y p₀ e ih =>
    rcases ih with ⟨rfl, hp₀⟩ | ⟨s, q, hp₀, hlen⟩
    · refine Or.inr ⟨⟨y, e⟩, .nil, ?_, ?_⟩
      · rw [hp₀]; rfl
      · rw [hp₀]; rfl
    · refine Or.inr ⟨s, q.cons e, ?_, ?_⟩
      · rw [hp₀]; rfl
      · simp [hlen]

private theorem firstEdge_of_toPath_comp_eq {V : Type u} [Quiver.{v} V] {a u₁ u₂ z : V}
    {e₁ : a ⟶ u₁} {e₂ : a ⟶ u₂} {q₁ : Quiver.Path u₁ z} {q₂ : Quiver.Path u₂ z}
    (h : e₁.toPath.comp q₁ = e₂.toPath.comp q₂) :
    (⟨u₁, e₁⟩ : Quiver.Star a) = ⟨u₂, e₂⟩ := by
  induction q₁ with
  | nil =>
    cases q₂ with
    | nil =>
      have he : e₁ = e₂ := eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons h)
      cases he
      rfl
    | cons q₂' f₂ =>
      have hlen := congrArg Quiver.Path.length h
      simp [Quiver.Path.length_comp] at hlen
  | @cons x₁ y₁ q₁' f₁ ih =>
    cases q₂ with
    | nil =>
      have hlen := congrArg Quiver.Path.length h
      simp [Quiver.Path.length_comp] at hlen
    | @cons x₂ y₂ q₂' f₂ =>
      change (e₁.toPath.comp q₁').cons f₁ = (e₂.toPath.comp q₂').cons f₂ at h
      have hx : x₁ = x₂ := Quiver.Path.obj_eq_of_cons_eq_cons h
      subst hx
      exact ih (eq_of_heq (Quiver.Path.heq_of_cons_eq_cons h))

private noncomputable def equivOfSubsingleton {α : Sort u₁} {β : Sort u₂}
    [Subsingleton α] [Subsingleton β] (h : Nonempty α ↔ Nonempty β) : α ≃ β where
  toFun a := (h.mp ⟨a⟩).some
  invFun b := (h.mpr ⟨b⟩).some
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- The depth-`d` truncated subtree `T_v^{(d)}` of a rooted directed multigraph `T` at vertex `v`:
the full induced subgraph on vertices reachable from `v` by a directed path of length at most `d`.
-/
@[expose] def truncatedSubtree (T : RootedGraph.{u, v}) (v : T) (d : ℕ) :
    RootedGraph.{u, v} where
  V := { w : T // ∃ p : Quiver.Path v w, p.length ≤ d }
  quiver := ⟨fun w₁ w₂ ↦ w₁.1 ⟶ w₂.1⟩
  root := ⟨v, ⟨Quiver.Path.nil, Nat.zero_le d⟩⟩

@[simp]
theorem truncatedSubtree_root (T : RootedGraph.{u, v}) (v : T) (d : ℕ) :
    (truncatedSubtree T v d).root = ⟨v, ⟨Quiver.Path.nil, Nat.zero_le d⟩⟩ :=
  rfl

private theorem truncatedSubtree_ext {T : RootedGraph.{u, v}} {v : T} {d : ℕ}
    {x y : truncatedSubtree T v d} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

/-- Canonical full-subquiver inclusion from `truncatedSubtree T v d` to `T`. -/
@[expose] def truncatedSubtreeIncl (T : RootedGraph.{u, v}) (v : T) (d : ℕ) :
    truncatedSubtree T v d ⥤q T where
  obj w := w.1
  map e := e

@[simp]
theorem truncatedSubtreeIncl_obj (T : RootedGraph.{u, v}) (v : T) (d : ℕ)
    (w : truncatedSubtree T v d) : (truncatedSubtreeIncl T v d).obj w = w.1 :=
  rfl

@[simp]
theorem truncatedSubtreeIncl_map (T : RootedGraph.{u, v}) (v : T) (d : ℕ)
    {u w : truncatedSubtree T v d} (e : u ⟶ w) : (truncatedSubtreeIncl T v d).map e = e :=
  rfl

private def truncatedSubtreeLiftPath {T : RootedGraph.{u, v}} {v : T} {d : ℕ}
    (u : truncatedSubtree T v d) :
    ∀ {w : T} (p : Quiver.Path u.1 w) (hp : ∃ q : Quiver.Path v u.1, q.length + p.length ≤ d),
      Quiver.Path u
        ⟨w, let ⟨q, hq⟩ := hp; ⟨q.comp p, by simpa [Quiver.Path.length_comp] using hq⟩⟩
  | _, .nil, _ => .nil
  | _, .cons p₀ e, hp =>
    (truncatedSubtreeLiftPath u p₀
      (let ⟨q, hq⟩ := hp; ⟨q, by simp only [Quiver.Path.length_cons] at hq; omega⟩)).cons e

private theorem length_truncatedSubtreeLiftPath {T : RootedGraph.{u, v}} {v : T} {d : ℕ}
    (u : truncatedSubtree T v d) {w : T} (p : Quiver.Path u.1 w)
    (hp : ∃ q : Quiver.Path v u.1, q.length + p.length ≤ d) :
    (truncatedSubtreeLiftPath u p hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons p₀ e ih =>
    simp only [truncatedSubtreeLiftPath, Quiver.Path.length_cons]
    exact congrArg (· + 1) (ih _)

private theorem mapPath_truncatedSubtreeIncl_injective {T : RootedGraph.{u, v}} {v : T} {d : ℕ}
    {u w : truncatedSubtree T v d} :
    Function.Injective (fun p : Quiver.Path u w ↦ (truncatedSubtreeIncl T v d).mapPath p) := by
  intro p q h
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons q₀ e =>
      have hlen := congrArg Quiver.Path.length h
      exact absurd hlen.symm (Nat.succ_ne_zero _)
  | cons p₀ e ih =>
    cases q with
    | nil =>
      have hlen := congrArg Quiver.Path.length h
      exact absurd hlen (Nat.succ_ne_zero _)
    | cons q₀ f =>
      simp only [Prefunctor.mapPath_cons] at h
      have hsub : _ = _ := Subtype.ext (Quiver.Path.obj_eq_of_cons_eq_cons h)
      subst hsub
      have he : (truncatedSubtreeIncl T v d).map e = (truncatedSubtreeIncl T v d).map f :=
        eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons h)
      change e = f at he
      subst he
      exact congrArg (·.cons e) (ih (eq_of_heq (Quiver.Path.heq_of_cons_eq_cons h)))

/-- Every truncated subtree `T_v^{(d)}` of a tree `T` is again a tree. -/
theorem isTree_truncatedSubtree {T : RootedGraph.{u, v}} (hT : IsTree T) (v : T) (d : ℕ) :
    IsTree (truncatedSubtree T v d) := by
  intro w
  obtain ⟨p, hp⟩ := w.2
  refine ⟨{
    default := truncatedSubtreeLiftPath (truncatedSubtree T v d).root p ⟨.nil, by simpa using hp⟩
    uniq := fun q ↦ mapPath_truncatedSubtreeIncl_injective ((hT.path_unique v w.1).elim _ _) }⟩

private theorem truncatedSubtree_le_mem_image {T₁ : RootedGraph.{u₁, v₁}}
    {T₂ : RootedGraph.{u₂, v₂}} {v : T₁} {w : T₂} {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    (φ : truncatedSubtree T₁ v d₂ →rq truncatedSubtree T₂ w d₂)
    (x : truncatedSubtree T₁ v d₁) :
    ∃ p : Quiver.Path w (φ.obj ⟨x.1, let ⟨q, hq⟩ := x.2; ⟨q, le_trans hq hle⟩⟩).1,
      p.length ≤ d₁ := by
  obtain ⟨q, hq⟩ := x.2
  let q' := truncatedSubtreeLiftPath (truncatedSubtree T₁ v d₂).root q
    ⟨.nil, by simpa using le_trans hq hle⟩
  refine ⟨((truncatedSubtreeIncl T₂ w d₂).mapPath
    ((φ.toPrefunctor.mapPath q').cast φ.map_root rfl)), ?_⟩
  exact (length_mapPath _ _).trans_le ((length_castPath _ _ _).trans_le
    ((length_mapPath _ _).trans_le ((length_truncatedSubtreeLiftPath _ _ _).trans_le hq)))

/-- Restriction of a rooted isomorphism `T₁_v^{(d₂)} ≃rq T₂_w^{(d₂)}` to depth `d₁ ≤ d₂`. -/
def truncatedSubtreeRestrictLe {T₁ : RootedGraph.{u₁, v₁}} {T₂ : RootedGraph.{u₂, v₂}}
    {v : T₁} {w : T₂} {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    (φ : truncatedSubtree T₁ v d₂ ≃rq truncatedSubtree T₂ w d₂) :
    truncatedSubtree T₁ v d₁ ≃rq truncatedSubtree T₂ w d₁ where
  toRootedHom :=
    { toPrefunctor :=
        { obj := fun x ↦
            ⟨(φ.obj ⟨x.1, let ⟨q, hq⟩ := x.2; ⟨q, le_trans hq hle⟩⟩).1,
              truncatedSubtree_le_mem_image hle φ.toRootedHom x⟩
          map := fun e ↦ φ.map e }
      map_root := truncatedSubtree_ext
        (congrArg (fun z : truncatedSubtree T₂ w d₂ ↦ z.1) φ.obj_root) }
  invRootedHom :=
    { toPrefunctor :=
        { obj := fun y ↦
            ⟨(φ.symm.obj ⟨y.1, let ⟨q, hq⟩ := y.2; ⟨q, le_trans hq hle⟩⟩).1,
              truncatedSubtree_le_mem_image hle φ.invRootedHom y⟩
          map := fun e ↦ φ.symm.map e }
      map_root := truncatedSubtree_ext
        (congrArg (fun z : truncatedSubtree T₁ v d₂ ↦ z.1) φ.symm.obj_root) }
  left_inv := RootedHom.ext'
    (fun x ↦ truncatedSubtree_ext (congrArg (fun z : truncatedSubtree T₁ v d₂ ↦ z.1)
      (φ.symm_apply_apply (⟨x.1, let ⟨q, hq⟩ := x.2; ⟨q, le_trans hq hle⟩⟩ :
        truncatedSubtree T₁ v d₂))))
    fun x y e ↦
      let x' : truncatedSubtree T₁ v d₂ := ⟨x.1, let ⟨q, hq⟩ := x.2; ⟨q, le_trans hq hle⟩⟩
      let y' : truncatedSubtree T₁ v d₂ := ⟨y.1, let ⟨q, hq⟩ := y.2; ⟨q, le_trans hq hle⟩⟩
      let e' : x' ⟶ y' := e
      Papers.arxiv_2312_03334.homEqOfHEq (V := truncatedSubtree T₁ v d₁) _ _
        (Quiver.heq_of_homOfEq_ext (V := truncatedSubtree T₁ v d₂) _ _
          (Prefunctor.congr_hom (congrArg RootedHom.toPrefunctor φ.left_inv) e'))
  right_inv := RootedHom.ext'
    (fun y ↦ truncatedSubtree_ext (congrArg (fun z : truncatedSubtree T₂ w d₂ ↦ z.1)
      (φ.apply_symm_apply (⟨y.1, let ⟨q, hq⟩ := y.2; ⟨q, le_trans hq hle⟩⟩ :
        truncatedSubtree T₂ w d₂))))
    fun x y e ↦
      let x' : truncatedSubtree T₂ w d₂ := ⟨x.1, let ⟨q, hq⟩ := x.2; ⟨q, le_trans hq hle⟩⟩
      let y' : truncatedSubtree T₂ w d₂ := ⟨y.1, let ⟨q, hq⟩ := y.2; ⟨q, le_trans hq hle⟩⟩
      let e' : x' ⟶ y' := e
      Papers.arxiv_2312_03334.homEqOfHEq (V := truncatedSubtree T₂ w d₁) _ _
        (Quiver.heq_of_homOfEq_ext (V := truncatedSubtree T₂ w d₂) _ _
          (Prefunctor.congr_hom (congrArg RootedHom.toPrefunctor φ.right_inv) e'))

/-- Restriction of a depth-`(d + 1)` truncated-subtree isomorphism to depth `d`. -/
def truncatedSubtreeRestrict {T₁ : RootedGraph.{u₁, v₁}} {T₂ : RootedGraph.{u₂, v₂}}
    {v : T₁} {w : T₂} {d : ℕ}
    (φ : truncatedSubtree T₁ v (d + 1) ≃rq truncatedSubtree T₂ w (d + 1)) :
    truncatedSubtree T₁ v d ≃rq truncatedSubtree T₂ w d :=
  truncatedSubtreeRestrictLe (Nat.le_succ d) φ

private theorem truncatedSubtree_induced_mem_image {T₁ : RootedGraph.{u₁, v₁}}
    {T₂ : RootedGraph.{u₂, v₂}} {v : T₁} {w : T₂} (d : ℕ)
    (φ : T₁.inducedSubgraph v →rq T₂.inducedSubgraph w)
    (x : truncatedSubtree T₁ v d) :
    ∃ p : Quiver.Path w (φ.obj ⟨x.1, let ⟨q, _⟩ := x.2; ⟨q⟩⟩).1, p.length ≤ d := by
  obtain ⟨q, hq⟩ := x.2
  let q' := RootedGraph.inducedSubgraphLiftPath (T₁.inducedSubgraph v).root q
  have hlen_q' : q'.length = q.length :=
    (length_mapPath (T₁.inducedSubgraphIncl v) q').symm.trans
      (congrArg Quiver.Path.length
        (RootedGraph.mapPath_inducedSubgraphIncl_liftPath (T₁.inducedSubgraph v).root q))
  refine ⟨(T₂.inducedSubgraphIncl w).mapPath ((φ.toPrefunctor.mapPath q').cast φ.map_root rfl),
    ?_⟩
  exact (length_mapPath _ _).trans_le ((length_castPath _ _ _).trans_le
    ((length_mapPath _ _).trans_le (hlen_q'.trans_le hq)))

/-- Restriction of a full-subtree isomorphism `T₁_v ≃rq T₂_w` to depth-`d` truncated subtrees. -/
def truncatedSubtreeOfInducedSubgraphIso {T₁ : RootedGraph.{u₁, v₁}}
    {T₂ : RootedGraph.{u₂, v₂}} {v : T₁} {w : T₂} (d : ℕ)
    (φ : T₁.inducedSubgraph v ≃rq T₂.inducedSubgraph w) :
    truncatedSubtree T₁ v d ≃rq truncatedSubtree T₂ w d where
  toRootedHom :=
    { toPrefunctor :=
        { obj := fun x ↦
            ⟨(φ.obj ⟨x.1, let ⟨q, _⟩ := x.2; ⟨q⟩⟩).1,
              truncatedSubtree_induced_mem_image d φ.toRootedHom x⟩
          map := fun e ↦ φ.map e }
      map_root := truncatedSubtree_ext
        (congrArg (fun z : T₂.inducedSubgraph w ↦ z.1) φ.obj_root) }
  invRootedHom :=
    { toPrefunctor :=
        { obj := fun y ↦
            ⟨(φ.symm.obj ⟨y.1, let ⟨q, _⟩ := y.2; ⟨q⟩⟩).1,
              truncatedSubtree_induced_mem_image d φ.invRootedHom y⟩
          map := fun e ↦ φ.symm.map e }
      map_root := truncatedSubtree_ext
        (congrArg (fun z : T₁.inducedSubgraph v ↦ z.1) φ.symm.obj_root) }
  left_inv := RootedHom.ext'
    (fun x ↦ truncatedSubtree_ext (congrArg (fun z : T₁.inducedSubgraph v ↦ z.1)
      (φ.symm_apply_apply (⟨x.1, let ⟨q, _⟩ := x.2; ⟨q⟩⟩ : T₁.inducedSubgraph v))))
    fun x y e ↦
      let x' : T₁.inducedSubgraph v := ⟨x.1, let ⟨q, _⟩ := x.2; ⟨q⟩⟩
      let y' : T₁.inducedSubgraph v := ⟨y.1, let ⟨q, _⟩ := y.2; ⟨q⟩⟩
      let e' : x' ⟶ y' := e
      Papers.arxiv_2312_03334.homEqOfHEq (V := truncatedSubtree T₁ v d) _ _
        (Quiver.heq_of_homOfEq_ext (V := T₁.inducedSubgraph v) _ _
          (Prefunctor.congr_hom (congrArg RootedHom.toPrefunctor φ.left_inv) e'))
  right_inv := RootedHom.ext'
    (fun y ↦ truncatedSubtree_ext (congrArg (fun z : T₂.inducedSubgraph w ↦ z.1)
      (φ.apply_symm_apply (⟨y.1, let ⟨q, _⟩ := y.2; ⟨q⟩⟩ : T₂.inducedSubgraph w))))
    fun x y e ↦
      let x' : T₂.inducedSubgraph w := ⟨x.1, let ⟨q, _⟩ := x.2; ⟨q⟩⟩
      let y' : T₂.inducedSubgraph w := ⟨y.1, let ⟨q, _⟩ := y.2; ⟨q⟩⟩
      let e' : x' ⟶ y' := e
      Papers.arxiv_2312_03334.homEqOfHEq (V := truncatedSubtree T₂ w d) _ _
        (Quiver.heq_of_homOfEq_ext (V := T₂.inducedSubgraph w) _ _
          (Prefunctor.congr_hom (congrArg RootedHom.toPrefunctor φ.right_inv) e'))

private theorem isEmpty_self_hom_of_isTree {T : RootedGraph.{u, v}} (hT : IsTree T) (x : T) :
    IsEmpty (x ⟶ x) :=
  ⟨fun e ↦ by
    have h := congrArg Quiver.Path.length ((hT.path_unique x x).elim e.toPath .nil)
    simp at h⟩

/-- Any two depth-`0` truncated subtrees of trees are isomorphic. -/
def truncatedSubtreeZeroIso {T₁ : RootedGraph.{u₁, v₁}} {T₂ : RootedGraph.{u₂, v₂}}
    (hT₁ : IsTree T₁) (hT₂ : IsTree T₂) (v : T₁) (w : T₂) :
    truncatedSubtree T₁ v 0 ≃rq truncatedSubtree T₂ w 0 := by
  have huniq₁ (x : truncatedSubtree T₁ v 0) : x = (truncatedSubtree T₁ v 0).root := by
    obtain ⟨p, hp⟩ := x.2
    exact Subtype.ext (Quiver.Path.eq_of_length_zero p (Nat.eq_zero_of_le_zero hp)).symm
  have huniq₂ (y : truncatedSubtree T₂ w 0) : y = (truncatedSubtree T₂ w 0).root := by
    obtain ⟨p, hp⟩ := y.2
    exact Subtype.ext (Quiver.Path.eq_of_length_zero p (Nat.eq_zero_of_le_zero hp)).symm
  refine rootedIsoOfEquiv
    { toFun := fun _ ↦ (truncatedSubtree T₂ w 0).root
      invFun := fun _ ↦ (truncatedSubtree T₁ v 0).root
      left_inv := fun x ↦ (huniq₁ x).symm
      right_inv := fun y ↦ (huniq₂ y).symm } rfl fun x y ↦ ?_
  have hx : x.1 = v := congrArg Subtype.val (huniq₁ x)
  have hy : y.1 = v := congrArg Subtype.val (huniq₁ y)
  have : IsEmpty (x ⟶ y) := by
    change IsEmpty (x.1 ⟶ y.1)
    rw [hx, hy]
    exact isEmpty_self_hom_of_isTree hT₁ v
  have : IsEmpty ((truncatedSubtree T₂ w 0).root ⟶ (truncatedSubtree T₂ w 0).root) :=
    isEmpty_self_hom_of_isTree hT₂ w
  exact Equiv.equivOfIsEmpty _ _

private def truncatedSubtreeRootStarEquiv (T : RootedGraph.{u, v}) (v : T) (d : ℕ) :
    Quiver.Star (truncatedSubtree T v (d + 1)).root ≃ Quiver.Star v where
  toFun s := ⟨s.1.1, s.2⟩
  invFun s := ⟨⟨s.1, ⟨s.2.toPath, by simp⟩⟩, s.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

private theorem truncatedSubtree_child_mem_image {T₁ : RootedGraph.{u₁, v₁}}
    {T₂ : RootedGraph.{u₂, v₂}} {v : T₁} {w : T₂} {d : ℕ}
    (φ : truncatedSubtree T₁ v (d + 1) →rq truncatedSubtree T₂ w (d + 1))
    (u : truncatedSubtree T₁ v (d + 1)) (hu : ∃ _ : v ⟶ u.1, True)
    (x : truncatedSubtree T₁ u.1 d) :
    ∃ p : Quiver.Path (φ.obj u).1
        (φ.obj ⟨x.1, let ⟨e, _⟩ := hu; let ⟨q, hq⟩ := x.2;
          ⟨e.toPath.comp q, by simp [Quiver.Path.length_comp]; omega⟩⟩).1,
      p.length ≤ d := by
  obtain ⟨e, _⟩ := hu
  obtain ⟨q, hq⟩ := x.2
  let q' := truncatedSubtreeLiftPath u q ⟨e.toPath, by simp; omega⟩
  refine ⟨(truncatedSubtreeIncl T₂ w (d + 1)).mapPath (φ.toPrefunctor.mapPath q'), ?_⟩
  exact (length_mapPath _ _).trans_le ((length_mapPath _ _).trans_le
    ((length_truncatedSubtreeLiftPath _ _ _).trans_le hq))

private def truncatedSubtreeChildIso {T₁ : RootedGraph.{u₁, v₁}} {T₂ : RootedGraph.{u₂, v₂}}
    {v : T₁} {w : T₂} {d : ℕ}
    (φ : truncatedSubtree T₁ v (d + 1) ≃rq truncatedSubtree T₂ w (d + 1))
    (s : Quiver.Star v) :
    let u : truncatedSubtree T₁ v (d + 1) := ⟨s.1, ⟨s.2.toPath, by simp⟩⟩
    truncatedSubtree T₁ s.1 d ≃rq truncatedSubtree T₂ (φ.obj u).1 d := by
  intro u
  have hu : ∃ e : v ⟶ u.1, True := ⟨s.2, trivial⟩
  let e' : w ⟶ (φ.obj u).1 :=
    Quiver.homOfEq (V := truncatedSubtree T₂ w (d + 1)) (φ.map s.2) φ.obj_root rfl
  have hu' : ∃ e : w ⟶ (φ.obj u).1, True := ⟨e', trivial⟩
  refine
    { toRootedHom :=
        { toPrefunctor :=
            { obj := fun x ↦
                ⟨(φ.obj ⟨x.1, let ⟨q, hq⟩ := x.2;
                  ⟨s.2.toPath.comp q, by simp [Quiver.Path.length_comp]; omega⟩⟩).1,
                  truncatedSubtree_child_mem_image φ.toRootedHom u hu x⟩
              map := fun f ↦ φ.map f }
          map_root := truncatedSubtree_ext rfl }
      invRootedHom :=
        { toPrefunctor :=
            { obj := fun y ↦
                ⟨(φ.symm.obj ⟨y.1, let ⟨q, hq⟩ := y.2;
                  ⟨e'.toPath.comp q, by simp [Quiver.Path.length_comp]; omega⟩⟩).1, by
                  have h := truncatedSubtree_child_mem_image φ.invRootedHom (φ.obj u) hu' y
                  have hroot : (φ.invRootedHom.obj (φ.obj u)).1 = s.1 :=
                    congrArg (fun z : truncatedSubtree T₁ v (d + 1) ↦ z.1) (φ.symm_apply_apply u)
                  exact hroot ▸ h⟩
              map := fun f ↦ φ.symm.map f }
          map_root := truncatedSubtree_ext
            (congrArg (fun z : truncatedSubtree T₁ v (d + 1) ↦ z.1) (φ.symm_apply_apply u)) }
      left_inv := RootedHom.ext'
        (fun x ↦ truncatedSubtree_ext (congrArg (fun z : truncatedSubtree T₁ v (d + 1) ↦ z.1)
          (φ.symm_apply_apply (⟨x.1, let ⟨q, hq⟩ := x.2;
            ⟨s.2.toPath.comp q, by simp [Quiver.Path.length_comp]; omega⟩⟩ :
            truncatedSubtree T₁ v (d + 1)))))
        fun x y f ↦
          let x' : truncatedSubtree T₁ v (d + 1) := ⟨x.1, let ⟨q, hq⟩ := x.2;
            ⟨s.2.toPath.comp q, by simp [Quiver.Path.length_comp]; omega⟩⟩
          let y' : truncatedSubtree T₁ v (d + 1) := ⟨y.1, let ⟨q, hq⟩ := y.2;
            ⟨s.2.toPath.comp q, by simp [Quiver.Path.length_comp]; omega⟩⟩
          let f' : x' ⟶ y' := f
          Papers.arxiv_2312_03334.homEqOfHEq (V := truncatedSubtree T₁ s.1 d) _ _
            (Quiver.heq_of_homOfEq_ext (V := truncatedSubtree T₁ v (d + 1)) _ _
              (Prefunctor.congr_hom (congrArg RootedHom.toPrefunctor φ.left_inv) f'))
      right_inv := RootedHom.ext'
        (fun y ↦ truncatedSubtree_ext (congrArg (fun z : truncatedSubtree T₂ w (d + 1) ↦ z.1)
          (φ.apply_symm_apply (⟨y.1, let ⟨q, hq⟩ := y.2;
            ⟨e'.toPath.comp q, by simp [Quiver.Path.length_comp]; omega⟩⟩ :
            truncatedSubtree T₂ w (d + 1)))))
        fun x y f ↦
          let x' : truncatedSubtree T₂ w (d + 1) := ⟨x.1, let ⟨q, hq⟩ := x.2;
            ⟨e'.toPath.comp q, by simp [Quiver.Path.length_comp]; omega⟩⟩
          let y' : truncatedSubtree T₂ w (d + 1) := ⟨y.1, let ⟨q, hq⟩ := y.2;
            ⟨e'.toPath.comp q, by simp [Quiver.Path.length_comp]; omega⟩⟩
          let f' : x' ⟶ y' := f
          Papers.arxiv_2312_03334.homEqOfHEq (V := truncatedSubtree T₂ (φ.obj u).1 d)
            _ _ (Quiver.heq_of_homOfEq_ext (V := truncatedSubtree T₂ w (d + 1)) _ _
              (Prefunctor.congr_hom (congrArg RootedHom.toPrefunctor φ.right_inv) f')) }

private def truncatedSubtreeDecompFun (T : RootedGraph.{u, v}) (v : T) (d : ℕ) :
    Unit ⊕ (Σ s : Quiver.Star v, truncatedSubtree T s.1 d) → truncatedSubtree T v (d + 1)
  | Sum.inl () => (truncatedSubtree T v (d + 1)).root
  | Sum.inr ⟨s, y⟩ =>
    ⟨y.1, let ⟨p, hp⟩ := y.2; ⟨s.2.toPath.comp p, by simp [Quiver.Path.length_comp]; omega⟩⟩

private noncomputable def truncatedSubtreeDecomp {T : RootedGraph.{u, v}} (hT : IsTree T)
    (v : T) (d : ℕ) :
    (Unit ⊕ Σ s : Quiver.Star v, truncatedSubtree T s.1 d) ≃ truncatedSubtree T v (d + 1) :=
  Equiv.ofBijective (truncatedSubtreeDecompFun T v d) ⟨by
    intro α β h
    rcases α with ⟨⟩ | ⟨s₁, y₁⟩ <;> rcases β with ⟨⟩ | ⟨s₂, y₂⟩
    · rfl
    · exfalso
      have hv : v = y₂.1 := congrArg Subtype.val h
      obtain ⟨p₂, _⟩ := y₂.2
      have hloop := congrArg Quiver.Path.length
        ((hT.path_unique v v).elim ((s₂.2.toPath.comp p₂).cast rfl hv.symm) .nil)
      rw [length_castPath, Quiver.Path.length_comp] at hloop
      simp at hloop
    · exfalso
      have hv : y₁.1 = v := congrArg Subtype.val h
      obtain ⟨p₁, _⟩ := y₁.2
      have hloop := congrArg Quiver.Path.length
        ((hT.path_unique v v).elim ((s₁.2.toPath.comp p₁).cast rfl hv) .nil)
      rw [length_castPath, Quiver.Path.length_comp] at hloop
      simp at hloop
    · have hy : y₁.1 = y₂.1 := congrArg Subtype.val h
      obtain ⟨p₁, _⟩ := y₁.2
      obtain ⟨p₂, _⟩ := y₂.2
      have hpath : s₁.2.toPath.comp (p₁.cast rfl hy) = s₂.2.toPath.comp p₂ :=
        (hT.path_unique v y₂.1).elim _ _
      have hs : s₁ = s₂ := firstEdge_of_toPath_comp_eq hpath
      subst hs
      exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext hy))), by
    intro x
    obtain ⟨p, hp⟩ := x.2
    rcases path_eq_nil_or_firstEdge p with ⟨hv, _⟩ | ⟨s, q, _, hlen⟩
    · exact ⟨Sum.inl (), Subtype.ext hv⟩
    · exact ⟨Sum.inr ⟨s, ⟨x.1, ⟨q, by omega⟩⟩⟩, Subtype.ext rfl⟩⟩

private theorem not_nonempty_hom_decomp_inl_inl {T : RootedGraph.{u, v}} (hT : IsTree T)
    (v : T) (d : ℕ) :
    ¬ Nonempty (truncatedSubtreeDecompFun T v d (Sum.inl ()) ⟶
      truncatedSubtreeDecompFun T v d (Sum.inl ())) :=
  fun ⟨e⟩ ↦ (isEmpty_self_hom_of_isTree hT v).false e

private theorem not_nonempty_hom_decomp_inr_inl {T : RootedGraph.{u, v}} (hT : IsTree T)
    (v : T) (d : ℕ) (s : Quiver.Star v) (y : truncatedSubtree T s.1 d) :
    ¬ Nonempty (truncatedSubtreeDecompFun T v d (Sum.inr ⟨s, y⟩) ⟶
      truncatedSubtreeDecompFun T v d (Sum.inl ())) := by
  rintro ⟨e⟩
  obtain ⟨p, _⟩ := y.2
  let e' : y.1 ⟶ v := e
  have hloop := congrArg Quiver.Path.length
    ((hT.path_unique v v).elim ((s.2.toPath.comp p).cons e') .nil)
  exact Nat.succ_ne_zero _ hloop

private theorem nonempty_hom_decomp_inl_inr_iff {T : RootedGraph.{u, v}} (hT : IsTree T)
    (v : T) (d : ℕ) (s : Quiver.Star v) (y : truncatedSubtree T s.1 d) :
    Nonempty (truncatedSubtreeDecompFun T v d (Sum.inl ()) ⟶
      truncatedSubtreeDecompFun T v d (Sum.inr ⟨s, y⟩)) ↔
      y = (truncatedSubtree T s.1 d).root := by
  refine ⟨fun ⟨g⟩ ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨p, _⟩ := y.2
    let g' : v ⟶ y.1 := g
    have hpath : g'.toPath = s.2.toPath.comp p := (hT.path_unique v y.1).elim _ _
    have hlen := congrArg Quiver.Path.length hpath
    simp only [Quiver.Path.length_toPath, Quiver.Path.length_comp] at hlen
    have hp0 : p.length = 0 := by omega
    exact Subtype.ext (Quiver.Path.eq_of_length_zero p hp0).symm
  · subst hy
    exact ⟨s.2⟩

private theorem nonempty_hom_decomp_inr_inr_iff {T : RootedGraph.{u, v}} (hT : IsTree T)
    (v : T) (d : ℕ) (s₁ s₂ : Quiver.Star v)
    (y₁ : truncatedSubtree T s₁.1 d) (y₂ : truncatedSubtree T s₂.1 d) :
    Nonempty (truncatedSubtreeDecompFun T v d (Sum.inr ⟨s₁, y₁⟩) ⟶
      truncatedSubtreeDecompFun T v d (Sum.inr ⟨s₂, y₂⟩)) ↔
      s₁ = s₂ ∧ Nonempty (y₁.1 ⟶ y₂.1) := by
  refine ⟨fun ⟨g⟩ ↦ ⟨?_, ⟨g⟩⟩, fun ⟨_, hg⟩ ↦ hg⟩
  obtain ⟨p₁, _⟩ := y₁.2
  obtain ⟨p₂, _⟩ := y₂.2
  have hpath : s₁.2.toPath.comp (p₁.cons g) = s₂.2.toPath.comp p₂ :=
    (hT.path_unique v y₂.1).elim _ _
  exact firstEdge_of_toPath_comp_eq hpath

/-- Child-level characterization of depth-`(d + 1)` truncated-subtree isomorphism for trees. -/
theorem truncatedSubtree_succ_iso_iff {T : RootedGraph.{u, v}} (hT : IsTree T)
    (v w : T) (d : ℕ) :
    Nonempty (truncatedSubtree T v (d + 1) ≃rq truncatedSubtree T w (d + 1)) ↔
      ∃ e : Quiver.Star v ≃ Quiver.Star w,
        ∀ s : Quiver.Star v,
          Nonempty (truncatedSubtree T s.1 d ≃rq truncatedSubtree T (e s).1 d) := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨e, hψ⟩ ↦ ?_⟩
  · let eStar : Quiver.Star v ≃ Quiver.Star w :=
      (truncatedSubtreeRootStarEquiv T v d).symm.trans
        ((φ.starEquiv _).trans
          ((Equiv.cast (congrArg Quiver.Star φ.obj_root)).trans
            (truncatedSubtreeRootStarEquiv T w d)))
    have he_fst (s : Quiver.Star v) :
        (eStar s).1 = (φ.obj ⟨s.1, ⟨s.2.toPath, by simp⟩⟩).1 := by
      have hcast : ∀ {a b : truncatedSubtree T w (d + 1)} (h : a = b) (z : Quiver.Star a),
          ((Equiv.cast (congrArg Quiver.Star h) : Quiver.Star a ≃ Quiver.Star b) z).1 = z.1 := by
        rintro _ _ rfl _; rfl
      change ((Equiv.cast (congrArg Quiver.Star φ.obj_root)
        ((φ.starEquiv _) ((truncatedSubtreeRootStarEquiv T v d).symm s))).1).1 = _
      rw [hcast φ.obj_root]
      rfl
    refine ⟨eStar, fun s ↦ ?_⟩
    rw [he_fst s]
    exact ⟨truncatedSubtreeChildIso φ s⟩
  · let ψ (s : Quiver.Star v) : truncatedSubtree T s.1 d ≃rq truncatedSubtree T (e s).1 d :=
      (hψ s).some
    let decV := truncatedSubtreeDecomp hT v d
    let decW := truncatedSubtreeDecomp hT w d
    let eSum : (Unit ⊕ Σ s : Quiver.Star v, truncatedSubtree T s.1 d) ≃
        (Unit ⊕ Σ t : Quiver.Star w, truncatedSubtree T t.1 d) :=
      Equiv.sumCongr (Equiv.refl Unit) (Equiv.sigmaCongr e fun s ↦ (ψ s).objEquiv)
    let eV : truncatedSubtree T v (d + 1) ≃ truncatedSubtree T w (d + 1) :=
      decV.symm.trans (eSum.trans decW)
    have hdecV_inl : decV (Sum.inl ()) = (truncatedSubtree T v (d + 1)).root := rfl
    have hroot : eV (truncatedSubtree T v (d + 1)).root = (truncatedSubtree T w (d + 1)).root := by
      rw [← hdecV_inl]
      simp [eV, eSum, decW, truncatedSubtreeDecomp]
      rfl
    refine ⟨rootedIsoOfEquiv eV hroot fun x y ↦ ?_⟩
    have : Subsingleton (x ⟶ y) := hT.hom_subsingleton x.1 y.1
    have : Subsingleton (eV x ⟶ eV y) := hT.hom_subsingleton (eV x).1 (eV y).1
    refine equivOfSubsingleton ?_
    obtain ⟨α, rfl⟩ := decV.surjective x
    obtain ⟨β, rfl⟩ := decV.surjective y
    have hVα : eV (decV α) = decW (eSum α) := by simp [eV]
    have hVβ : eV (decV β) = decW (eSum β) := by simp [eV]
    rw [hVα, hVβ]
    rcases α with ⟨⟩ | ⟨s₁, y₁⟩ <;> rcases β with ⟨⟩ | ⟨s₂, y₂⟩
    · exact iff_of_false (not_nonempty_hom_decomp_inl_inl hT v d)
        (not_nonempty_hom_decomp_inl_inl hT w d)
    · change Nonempty (truncatedSubtreeDecompFun T v d (Sum.inl ()) ⟶
          truncatedSubtreeDecompFun T v d (Sum.inr ⟨s₂, y₂⟩)) ↔
        Nonempty (truncatedSubtreeDecompFun T w d (Sum.inl ()) ⟶
          truncatedSubtreeDecompFun T w d (Sum.inr ⟨e s₂, (ψ s₂).obj y₂⟩))
      rw [nonempty_hom_decomp_inl_inr_iff hT, nonempty_hom_decomp_inl_inr_iff hT]
      refine ⟨fun h ↦ by rw [h, (ψ s₂).obj_root], fun h ↦ (ψ s₂).obj_bijective.injective ?_⟩
      rw [h, (ψ s₂).obj_root]
    · exact iff_of_false (not_nonempty_hom_decomp_inr_inl hT v d s₁ y₁)
        (not_nonempty_hom_decomp_inr_inl hT w d (e s₁) ((ψ s₁).obj y₁))
    · change Nonempty (truncatedSubtreeDecompFun T v d (Sum.inr ⟨s₁, y₁⟩) ⟶
          truncatedSubtreeDecompFun T v d (Sum.inr ⟨s₂, y₂⟩)) ↔
        Nonempty (truncatedSubtreeDecompFun T w d (Sum.inr ⟨e s₁, (ψ s₁).obj y₁⟩) ⟶
          truncatedSubtreeDecompFun T w d (Sum.inr ⟨e s₂, (ψ s₂).obj y₂⟩))
      rw [nonempty_hom_decomp_inr_inr_iff hT, nonempty_hom_decomp_inr_inr_iff hT]
      refine ⟨fun ⟨hs, ⟨g⟩⟩ ↦ ?_, fun ⟨he, ⟨g⟩⟩ ↦ ?_⟩
      · subst hs
        exact ⟨rfl, ⟨(ψ s₁).map g⟩⟩
      · have hs : s₁ = s₂ := e.injective he
        subst hs
        refine ⟨rfl, ⟨?_⟩⟩
        have h1 : (ψ s₁).symm.obj ((ψ s₁).obj y₁) = y₁ := (ψ s₁).symm_apply_apply y₁
        have h2 : (ψ s₁).symm.obj ((ψ s₁).obj y₂) = y₂ := (ψ s₁).symm_apply_apply y₂
        exact Quiver.homOfEq (V := truncatedSubtree T s₁.1 d) ((ψ s₁).symm.map g) h1 h2

/-! ### 2. Geometric Nerode relations `≡` and `≡_d` on `A` -/

/-- The geometric Nerode equivalence relation `q₁ ≡ q₂` on vertices of `A` (Remark lines 741–754):
every pair of lifts `v₁, v₂` in `universalCover A` has isomorphic subtrees. -/
def graphNerodeRel (A : RootedGraph.{u, v}) (q₁ q₂ : A) : Prop :=
  ∀ v₁ v₂ : universalCover A,
    (universalCoverProj A).obj v₁ = q₁ →
    (universalCoverProj A).obj v₂ = q₂ →
    nerodeRel (universalCover A) v₁ v₂

/-- The depth-`d` approximation `q₁ ≡_d q₂` to the geometric Nerode relation on `A`
(equation `\eqref{Nerd}`, line 765). -/
def graphNerodeRelAt (A : RootedGraph.{u, v}) (d : ℕ) (q₁ q₂ : A) : Prop :=
  ∀ v₁ v₂ : universalCover A,
    (universalCoverProj A).obj v₁ = q₁ →
    (universalCoverProj A).obj v₂ = q₂ →
    Nonempty (truncatedSubtree (universalCover A) v₁ d ≃rq
      truncatedSubtree (universalCover A) v₂ d)

/-- Lift-independence of `graphNerodeRel` for connected graphs `A`. -/
theorem graphNerodeRel_iff_of_proj {A : RootedGraph.{u, v}} (hA : IsConnected A)
    {v₁ v₂ : universalCover A} {q₁ q₂ : A}
    (hv₁ : (universalCoverProj A).obj v₁ = q₁) (hv₂ : (universalCoverProj A).obj v₂ = q₂) :
    graphNerodeRel A q₁ q₂ ↔ nerodeRel (universalCover A) v₁ v₂ := by
  refine ⟨fun h ↦ h v₁ v₂ hv₁ hv₂, fun ⟨φ⟩ w₁ w₂ hw₁ hw₂ ↦ ?_⟩
  obtain ⟨ξ₁⟩ := subtreeIso_of_proj_eq hA w₁ v₁ (hw₁.trans hv₁.symm)
  obtain ⟨ξ₂⟩ := subtreeIso_of_proj_eq hA v₂ w₂ (hv₂.trans hw₂.symm)
  exact ⟨ξ₁.trans (φ.trans ξ₂)⟩

/-- Existential characterization of `graphNerodeRel` for connected graphs `A`. -/
theorem graphNerodeRel_iff_exists {A : RootedGraph.{u, v}} (hA : IsConnected A) (q₁ q₂ : A) :
    graphNerodeRel A q₁ q₂ ↔
      ∃ v₁ v₂ : universalCover A,
        (universalCoverProj A).obj v₁ = q₁ ∧
        (universalCoverProj A).obj v₂ = q₂ ∧
        nerodeRel (universalCover A) v₁ v₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨v₁, v₂, hv₁, hv₂, hrel⟩ ↦
    (graphNerodeRel_iff_of_proj hA hv₁ hv₂).mpr hrel⟩
  obtain ⟨v₁, hv₁⟩ := (isCovering_universalCoverProj A hA).1 q₁
  obtain ⟨v₂, hv₂⟩ := (isCovering_universalCoverProj A hA).1 q₂
  exact ⟨v₁, v₂, hv₁, hv₂, h v₁ v₂ hv₁ hv₂⟩

/-- `graphNerodeRel A` is an equivalence relation for every connected graph `A`. -/
theorem graphNerodeRel_equivalence {A : RootedGraph.{u, v}} (hA : IsConnected A) :
    Equivalence (graphNerodeRel A) where
  refl q v₁ v₂ hv₁ hv₂ := subtreeIso_of_proj_eq hA v₁ v₂ (hv₁.trans hv₂.symm)
  symm h v₁ v₂ hv₁ hv₂ := (nerodeRel_equivalence _).symm (h v₂ v₁ hv₂ hv₁)
  trans h₁₂ h₂₃ v₁ v₃ hv₁ hv₃ := by
    obtain ⟨v₂, hv₂⟩ := (isCovering_universalCoverProj A hA).1 _
    exact (nerodeRel_equivalence _).trans (h₁₂ v₁ v₂ hv₁ hv₂) (h₂₃ v₂ v₃ hv₂ hv₃)

/-- Lift-independence of `graphNerodeRelAt` for connected graphs `A`. -/
theorem graphNerodeRelAt_iff_of_proj {A : RootedGraph.{u, v}} (hA : IsConnected A) (d : ℕ)
    {v₁ v₂ : universalCover A} {q₁ q₂ : A}
    (hv₁ : (universalCoverProj A).obj v₁ = q₁) (hv₂ : (universalCoverProj A).obj v₂ = q₂) :
    graphNerodeRelAt A d q₁ q₂ ↔
      Nonempty (truncatedSubtree (universalCover A) v₁ d ≃rq
        truncatedSubtree (universalCover A) v₂ d) := by
  refine ⟨fun h ↦ h v₁ v₂ hv₁ hv₂, fun ⟨φ⟩ w₁ w₂ hw₁ hw₂ ↦ ?_⟩
  obtain ⟨ξ₁⟩ := subtreeIso_of_proj_eq hA w₁ v₁ (hw₁.trans hv₁.symm)
  obtain ⟨ξ₂⟩ := subtreeIso_of_proj_eq hA v₂ w₂ (hv₂.trans hw₂.symm)
  exact ⟨(truncatedSubtreeOfInducedSubgraphIso d ξ₁).trans
    (φ.trans (truncatedSubtreeOfInducedSubgraphIso d ξ₂))⟩

/-- Existential characterization of `graphNerodeRelAt` for connected graphs `A`. -/
theorem graphNerodeRelAt_iff_exists {A : RootedGraph.{u, v}} (hA : IsConnected A)
    (d : ℕ) (q₁ q₂ : A) :
    graphNerodeRelAt A d q₁ q₂ ↔
      ∃ v₁ v₂ : universalCover A,
        (universalCoverProj A).obj v₁ = q₁ ∧
        (universalCoverProj A).obj v₂ = q₂ ∧
        Nonempty (truncatedSubtree (universalCover A) v₁ d ≃rq
          truncatedSubtree (universalCover A) v₂ d) := by
  refine ⟨fun h ↦ ?_, fun ⟨v₁, v₂, hv₁, hv₂, hrel⟩ ↦
    (graphNerodeRelAt_iff_of_proj hA d hv₁ hv₂).mpr hrel⟩
  obtain ⟨v₁, hv₁⟩ := (isCovering_universalCoverProj A hA).1 q₁
  obtain ⟨v₂, hv₂⟩ := (isCovering_universalCoverProj A hA).1 q₂
  exact ⟨v₁, v₂, hv₁, hv₂, h v₁ v₂ hv₁ hv₂⟩

/-- `graphNerodeRelAt A d` is an equivalence relation for every connected graph `A` and
depth `d`. -/
theorem graphNerodeRelAt_equivalence {A : RootedGraph.{u, v}} (hA : IsConnected A) (d : ℕ) :
    Equivalence (graphNerodeRelAt A d) where
  refl q v₁ v₂ hv₁ hv₂ :=
    (subtreeIso_of_proj_eq hA v₁ v₂ (hv₁.trans hv₂.symm)).elim fun ξ ↦
      ⟨truncatedSubtreeOfInducedSubgraphIso d ξ⟩
  symm h v₁ v₂ hv₁ hv₂ := (h v₂ v₁ hv₂ hv₁).elim fun φ ↦ ⟨φ.symm⟩
  trans h₁₂ h₂₃ v₁ v₃ hv₁ hv₃ := by
    obtain ⟨v₂, hv₂⟩ := (isCovering_universalCoverProj A hA).1 _
    obtain ⟨φ₁⟩ := h₁₂ v₁ v₂ hv₁ hv₂
    obtain ⟨φ₂⟩ := h₂₃ v₂ v₃ hv₂ hv₃
    exact ⟨φ₁.trans φ₂⟩

/-- At depth `0`, all vertices of `A` are equivalent under `graphNerodeRelAt A 0`. -/
theorem graphNerodeRelAt_zero (A : RootedGraph.{u, v}) (q₁ q₂ : A) :
    graphNerodeRelAt A 0 q₁ q₂ :=
  fun v₁ v₂ _ _ ↦ ⟨truncatedSubtreeZeroIso (isTree_universalCover A)
    (isTree_universalCover A) v₁ v₂⟩

/-- Monotonicity of depth-`d` Nerode equivalence under `d₁ ≤ d₂`. -/
theorem graphNerodeRelAt_of_le {A : RootedGraph.{u, v}} {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    {q₁ q₂ : A} (h : graphNerodeRelAt A d₂ q₁ q₂) : graphNerodeRelAt A d₁ q₁ q₂ :=
  fun v₁ v₂ hv₁ hv₂ ↦ (h v₁ v₂ hv₁ hv₂).elim fun φ ↦ ⟨truncatedSubtreeRestrictLe hle φ⟩

/-- Depth-`(d + 1)` Nerode equivalence implies depth-`d` Nerode equivalence. -/
theorem graphNerodeRelAt_of_succ {A : RootedGraph.{u, v}} {d : ℕ} {q₁ q₂ : A}
    (h : graphNerodeRelAt A (d + 1) q₁ q₂) : graphNerodeRelAt A d q₁ q₂ :=
  graphNerodeRelAt_of_le (Nat.le_succ d) h

/-- Full geometric Nerode equivalence implies depth-`d` equivalence for every `d`. -/
theorem graphNerodeRel_imp_graphNerodeRelAt {A : RootedGraph.{u, v}} {q₁ q₂ : A}
    (h : graphNerodeRel A q₁ q₂) (d : ℕ) : graphNerodeRelAt A d q₁ q₂ :=
  fun v₁ v₂ hv₁ hv₂ ↦ (h v₁ v₂ hv₁ hv₂).elim fun φ ↦ ⟨truncatedSubtreeOfInducedSubgraphIso d φ⟩

/-! ### 3. Inductive step, stabilization, and finite-level determination -/

/-- Outgoing-star bijection characterization of `graphNerodeRelAt A (d + 1)`. -/
theorem graphNerodeRelAt_succ_iff_exists_starEquiv {A : RootedGraph.{u, v}} (hA : IsConnected A)
    (d : ℕ) (q₁ q₂ : A) :
    graphNerodeRelAt A (d + 1) q₁ q₂ ↔
      ∃ e : Quiver.Star q₁ ≃ Quiver.Star q₂,
        ∀ s : Quiver.Star q₁, graphNerodeRelAt A d s.1 (e s).1 := by
  obtain ⟨v₁, hv₁⟩ := (isCovering_universalCoverProj A hA).1 q₁
  obtain ⟨v₂, hv₂⟩ := (isCovering_universalCoverProj A hA).1 q₂
  rw [graphNerodeRelAt_iff_of_proj hA (d + 1) hv₁ hv₂,
    truncatedSubtree_succ_iso_iff (isTree_universalCover A)]
  let e₁ : Quiver.Star v₁ ≃ Quiver.Star q₁ :=
    (universalCoverStarEquiv A v₁).trans (Equiv.cast (congrArg Quiver.Star hv₁))
  let e₂ : Quiver.Star v₂ ≃ Quiver.Star q₂ :=
    (universalCoverStarEquiv A v₂).trans (Equiv.cast (congrArg Quiver.Star hv₂))
  have hcast : ∀ {a b : A} (h : a = b) (s : Quiver.Star a),
      ((Equiv.cast (congrArg Quiver.Star h) : Quiver.Star a ≃ Quiver.Star b) s).1 = s.1 := by
    rintro _ _ rfl _; rfl
  have he₁_fst (s : Quiver.Star v₁) : (e₁ s).1 = (universalCoverProj A).obj s.1 := by
    change ((Equiv.cast (congrArg Quiver.Star hv₁) (universalCoverStarEquiv A v₁ s))).1 = _
    rw [hcast hv₁]; rfl
  have he₂_fst (s : Quiver.Star v₂) : (e₂ s).1 = (universalCoverProj A).obj s.1 := by
    change ((Equiv.cast (congrArg Quiver.Star hv₂) (universalCoverStarEquiv A v₂ s))).1 = _
    rw [hcast hv₂]; rfl
  refine ⟨fun ⟨e', he'⟩ ↦ ⟨e₁.symm.trans (e'.trans e₂), fun s ↦ ?_⟩,
    fun ⟨e, he⟩ ↦ ⟨e₁.trans (e.trans e₂.symm), fun s' ↦ ?_⟩⟩
  · have hs₁ : (universalCoverProj A).obj (e₁.symm s).1 = s.1 := by
      rw [← he₁_fst (e₁.symm s), e₁.apply_symm_apply]
    have hs₂ : (universalCoverProj A).obj (e' (e₁.symm s)).1 =
        ((e₁.symm.trans (e'.trans e₂)) s).1 := (he₂_fst _).symm
    exact (graphNerodeRelAt_iff_of_proj hA d hs₁ hs₂).mpr (he' (e₁.symm s))
  · have hs₁ : (universalCoverProj A).obj s'.1 = (e₁ s').1 := (he₁_fst s').symm
    have hs₂ : (universalCoverProj A).obj ((e₁.trans (e.trans e₂.symm)) s').1 = (e (e₁ s')).1 := by
      rw [← he₂_fst]
      exact congrArg Sigma.fst (e₂.apply_symm_apply (e (e₁ s')))
    exact (graphNerodeRelAt_iff_of_proj hA d hs₁ hs₂).mp (he (e₁ s'))

private theorem exists_starEquiv_iff_card_fibers {A : RootedGraph.{u, v}} {R : A → A → Prop}
    (hR : Equivalence R) {q₁ q₂ : A} [Finite (Quiver.Star q₁)] [Finite (Quiver.Star q₂)] :
    (∃ e : Quiver.Star q₁ ≃ Quiver.Star q₂, ∀ s : Quiver.Star q₁, R s.1 (e s).1) ↔
      ∀ c : A, Nat.card { s : Quiver.Star q₁ // R s.1 c } =
        Nat.card { s : Quiver.Star q₂ // R s.1 c } := by
  refine ⟨fun ⟨e, he⟩ c ↦ Nat.card_congr
    { toFun := fun s ↦ ⟨e s.1, hR.trans (hR.symm (he s.1)) s.2⟩
      invFun := fun t ↦ ⟨e.symm t.1, hR.trans (by simpa using he (e.symm t.1)) t.2⟩
      left_inv := fun s ↦ Subtype.ext (e.symm_apply_apply s.1)
      right_inv := fun t ↦ Subtype.ext (e.apply_symm_apply t.1) }, fun hcard ↦ ?_⟩
  let sA : Setoid A := ⟨R, hR⟩
  let Q := Quotient sA
  have hfib (cl : Q) :
      Nonempty ({ s : Quiver.Star q₁ // (⟦s.1⟧ : Q) = cl } ≃
        { s : Quiver.Star q₂ // (⟦s.1⟧ : Q) = cl }) := by
    let e₁ : { s : Quiver.Star q₁ // (⟦s.1⟧ : Q) = cl } ≃
        { s : Quiver.Star q₁ // R s.1 cl.out } :=
      Equiv.subtypeEquivRight fun s ↦ by
        conv_lhs => rw [← Quotient.out_eq cl]
        exact Quotient.eq (r := sA)
    let e₂ : { s : Quiver.Star q₂ // (⟦s.1⟧ : Q) = cl } ≃
        { s : Quiver.Star q₂ // R s.1 cl.out } :=
      Equiv.subtypeEquivRight fun s ↦ by
        conv_lhs => rw [← Quotient.out_eq cl]
        exact Quotient.eq (r := sA)
    have hc : Nat.card { s : Quiver.Star q₁ // (⟦s.1⟧ : Q) = cl } =
        Nat.card { s : Quiver.Star q₂ // (⟦s.1⟧ : Q) = cl } := by
      rw [Nat.card_congr e₁, Nat.card_congr e₂, hcard cl.out]
    let _ := Fintype.ofFinite { s : Quiver.Star q₁ // (⟦s.1⟧ : Q) = cl }
    let _ := Fintype.ofFinite { s : Quiver.Star q₂ // (⟦s.1⟧ : Q) = cl }
    exact ⟨Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hc)⟩
  let eFib (cl : Q) := (hfib cl).some
  let split₁ : Quiver.Star q₁ ≃ Σ cl : Q, { s : Quiver.Star q₁ // (⟦s.1⟧ : Q) = cl } :=
    { toFun := fun s ↦ ⟨⟦s.1⟧, ⟨s, rfl⟩⟩
      invFun := fun x ↦ x.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨_, hs⟩⟩ ↦ by subst hs; rfl }
  let split₂ : Quiver.Star q₂ ≃ Σ cl : Q, { s : Quiver.Star q₂ // (⟦s.1⟧ : Q) = cl } :=
    { toFun := fun s ↦ ⟨⟦s.1⟧, ⟨s, rfl⟩⟩
      invFun := fun x ↦ x.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨_, hs⟩⟩ ↦ by subst hs; rfl }
  refine ⟨split₁.trans ((Equiv.sigmaCongrRight eFib).trans split₂.symm), fun s ↦ ?_⟩
  have hq : (⟦(eFib ⟦s.1⟧ ⟨s, rfl⟩).1.1⟧ : Q) = ⟦s.1⟧ := (eFib ⟦s.1⟧ ⟨s, rfl⟩).2
  exact (Quotient.eq (r := sA)).mp hq.symm

/-- Inductive step characterization for connected finite graphs `A`: `q₁ ≡_{d+1} q₂` iff for every
vertex `c`, `q₁` and `q₂` have the same number of outgoing edges into the `≡_d`-class of `c`. -/
theorem graphNerodeRelAt_succ_iff {A : RootedGraph.{u, v}} (hA : IsConnected A)
    (hfin : IsFiniteGraph A) (d : ℕ) (q₁ q₂ : A) :
    graphNerodeRelAt A (d + 1) q₁ q₂ ↔
      ∀ c : A, Nat.card { s : Quiver.Star q₁ // graphNerodeRelAt A d s.1 c } =
        Nat.card { s : Quiver.Star q₂ // graphNerodeRelAt A d s.1 c } := by
  have : Finite (Quiver.Star q₁) := hfin.isLocallyFinite q₁
  have : Finite (Quiver.Star q₂) := hfin.isLocallyFinite q₂
  rw [graphNerodeRelAt_succ_iff_exists_starEquiv hA d q₁ q₂]
  exact exists_starEquiv_iff_card_fibers (graphNerodeRelAt_equivalence hA d)

/-! #### Bisimulation tree isomorphism and stabilization -/

private def reRoot (A : RootedGraph.{u, v}) (q : A) : RootedGraph.{u, v} where
  V := A.V
  quiver := A.quiver
  root := q

private def liftPathToUniversalCover {A : RootedGraph.{u, v}} (v : universalCover A) :
    ∀ {w : A} (p : Quiver.Path v.1 w), Quiver.Path v ⟨w, v.2.comp p⟩
  | _, .nil => .nil
  | _, .cons p₀ e => (liftPathToUniversalCover v p₀).cons ⟨e, rfl⟩

private noncomputable def universalCoverReRootIso {A : RootedGraph.{u, v}}
    (v : universalCover A) :
    universalCover (reRoot A v.1) ≃rq (universalCover A).inducedSubgraph v := by
  let f : universalCover (reRoot A v.1) →rq (universalCover A).inducedSubgraph v :=
    { toPrefunctor :=
        { obj := fun x ↦ ⟨⟨x.1, v.2.comp x.2⟩, ⟨liftPathToUniversalCover v x.2⟩⟩
          map := fun {x y} e ↦ ⟨e.1, by rcases e with ⟨e₀, he⟩; dsimp only; rw [he]; rfl⟩ }
      map_root := rfl }
  have hcov : IsCovering f := by
    refine (isCovering_iff_star_bijective_of_isConnected f
      (isConnected_inducedSubgraph (universalCover A) v)).mpr fun x ↦ ?_
    let eL := universalCoverStarEquiv (reRoot A v.1) x
    let eR := (RootedGraph.inducedSubgraphStarEquiv (universalCover A) v (f.obj x)).trans
      (universalCoverStarEquiv A (f.obj x).1)
    have hcomm : (⇑eR ∘ f.toPrefunctor.star x) = ⇑eL := by
      funext ⟨⟨w, p⟩, ⟨e₀, he⟩⟩; rfl
    exact (Function.Bijective.of_comp_iff' eR.bijective _).mp (hcomm ▸ eL.bijective)
  exact rootedIsoOfCoveringToTree (isConnected_universalCover (reRoot A v.1))
    ((isTree_universalCover A).inducedSubgraph v) hcov

private def bisimMapPath {A : RootedGraph.{u, v}} {R : A → A → Prop}
    (step : ∀ {a b : A}, R a b → Quiver.Star a ≃ Quiver.Star b)
    (step_rel : ∀ {a b : A} (h : R a b) (s : Quiver.Star a), R s.1 (step h s).1)
    {q₁ q₂ : A} (h : R q₁ q₂) :
    ∀ {w : A}, Quiver.Path q₁ w → Σ' (w' : A) (_ : Quiver.Path q₂ w'), R w w'
  | _, .nil => ⟨q₂, .nil, h⟩
  | w, .cons p₀ e =>
    let r := bisimMapPath step step_rel h p₀
    let s' := step r.2.2 ⟨w, e⟩
    ⟨s'.1, r.2.1.cons s'.2, step_rel r.2.2 ⟨w, e⟩⟩

private def bisimHomMapAux {A : RootedGraph.{u, v}} {R : A → A → Prop}
    (step : ∀ {a b : A}, R a b → Quiver.Star a ≃ Quiver.Star b)
    (step_rel : ∀ {a b : A} (h : R a b) (s : Quiver.Star a), R s.1 (step h s).1)
    {q₁ q₂ : A} (h : R q₁ q₂) {w₁ w₂ : A} (p₁ : Quiver.Path q₁ w₁) (p₂ : Quiver.Path q₁ w₂)
    (e₀ : w₁ ⟶ w₂) (he : p₂ = p₁.cons e₀) :
    let rx := bisimMapPath step step_rel h p₁
    let ry := bisimMapPath step step_rel h p₂
    Quiver.Hom (V := universalCover (reRoot A q₂)) ⟨rx.1, rx.2.1⟩ ⟨ry.1, ry.2.1⟩ := by
  subst he
  exact ⟨(step (bisimMapPath step step_rel h p₁).2.2 ⟨w₂, e₀⟩).2, rfl⟩

private theorem bisimHomMapAux_star {A : RootedGraph.{u, v}} {R : A → A → Prop}
    (step : ∀ {a b : A}, R a b → Quiver.Star a ≃ Quiver.Star b)
    (step_rel : ∀ {a b : A} (h : R a b) (s : Quiver.Star a), R s.1 (step h s).1)
    {q₁ q₂ : A} (h : R q₁ q₂) {w₁ w₂ : A} (p₁ : Quiver.Path q₁ w₁) (p₂ : Quiver.Path q₁ w₂)
    (e₀ : w₁ ⟶ w₂) (he : p₂ = p₁.cons e₀) :
    (⟨(bisimMapPath step step_rel h p₂).1,
      (bisimHomMapAux step step_rel h p₁ p₂ e₀ he).1⟩ :
      Quiver.Star (bisimMapPath step step_rel h p₁).1) =
      step (bisimMapPath step step_rel h p₁).2.2 ⟨w₂, e₀⟩ := by
  subst he
  rfl

private def bisimHomMap {A : RootedGraph.{u, v}} {R : A → A → Prop}
    (step : ∀ {a b : A}, R a b → Quiver.Star a ≃ Quiver.Star b)
    (step_rel : ∀ {a b : A} (h : R a b) (s : Quiver.Star a), R s.1 (step h s).1)
    {q₁ q₂ : A} (h : R q₁ q₂) {x y : universalCover (reRoot A q₁)} (e : x ⟶ y) :
    let rx := bisimMapPath step step_rel h x.2
    let ry := bisimMapPath step step_rel h y.2
    Quiver.Hom (V := universalCover (reRoot A q₂)) ⟨rx.1, rx.2.1⟩ ⟨ry.1, ry.2.1⟩ :=
  bisimHomMapAux step step_rel h x.2 y.2 e.1 e.2

private theorem iso_of_bisimulation {A : RootedGraph.{u, v}} {R : A → A → Prop}
    (hstep : ∀ q₁ q₂ : A, R q₁ q₂ →
      ∃ e : Quiver.Star q₁ ≃ Quiver.Star q₂, ∀ s : Quiver.Star q₁, R s.1 (e s).1)
    {q₁ q₂ : A} (h : R q₁ q₂) :
    Nonempty (universalCover (reRoot A q₁) ≃rq universalCover (reRoot A q₂)) := by
  let step {a b : A} (hab : R a b) : Quiver.Star a ≃ Quiver.Star b := (hstep a b hab).choose
  let step_rel {a b : A} (hab : R a b) (s : Quiver.Star a) : R s.1 (step hab s).1 :=
    (hstep a b hab).choose_spec s
  let f : universalCover (reRoot A q₁) →rq universalCover (reRoot A q₂) :=
    { toPrefunctor :=
        { obj := fun x ↦ let r := bisimMapPath step step_rel h x.2; ⟨r.1, r.2.1⟩
          map := fun e ↦ bisimHomMap step step_rel h e }
      map_root := rfl }
  have hcov : IsCovering f := by
    refine (isCovering_iff_star_bijective_of_isConnected f
      (isConnected_universalCover (reRoot A q₂))).mpr fun x ↦ ?_
    let r := bisimMapPath step step_rel h x.2
    have hcomm :
        (⇑(universalCoverStarEquiv (reRoot A q₂) (f.obj x)) ∘ f.toPrefunctor.star x) =
          (⇑(step r.2.2) ∘ ⇑(universalCoverStarEquiv (reRoot A q₁) x)) := by
      funext s
      exact bisimHomMapAux_star step step_rel h x.2 s.1.2 s.2.1 s.2.2
    exact (Function.Bijective.of_comp_iff' (universalCoverStarEquiv _ _).bijective _).mp
      (hcomm ▸ (step r.2.2).bijective.comp (universalCoverStarEquiv _ _).bijective)
  exact isoOfCoveringToTree (isConnected_universalCover (reRoot A q₁))
    (isTree_universalCover (reRoot A q₂)) hcov

/-- Once `≡_{d+1}` coincides with `≡_d`, `≡_k` coincides with `≡_d` for all `k ≥ d`. -/
theorem graphNerodeRelAt_stabilize_ge {A : RootedGraph.{u, v}} (hA : IsConnected A) {d : ℕ}
    (hstab : ∀ x y : A, graphNerodeRelAt A (d + 1) x y ↔ graphNerodeRelAt A d x y) :
    ∀ {k : ℕ}, d ≤ k → ∀ x y : A, graphNerodeRelAt A k x y ↔ graphNerodeRelAt A d x y := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => intro x y; simp
  | succ m ih =>
    intro x y
    rw [← Nat.add_assoc, graphNerodeRelAt_succ_iff_exists_starEquiv hA,
      ← hstab x y, graphNerodeRelAt_succ_iff_exists_starEquiv hA]
    exact exists_congr fun e ↦ forall_congr' fun s ↦ ih s.1 (e s).1

/-- Once `≡_{d+1}` coincides with `≡_d`, `≡_d` coincides with the full geometric Nerode relation
`≡` on `A`. -/
theorem graphNerodeRelAt_stabilize_full {A : RootedGraph.{u, v}} (hA : IsConnected A) {d : ℕ}
    (hstab : ∀ x y : A, graphNerodeRelAt A (d + 1) x y ↔ graphNerodeRelAt A d x y)
    (x y : A) :
    graphNerodeRelAt A d x y ↔ graphNerodeRel A x y := by
  refine ⟨fun hxy v₁ v₂ hv₁ hv₂ ↦ ?_, fun h ↦ graphNerodeRel_imp_graphNerodeRelAt h d⟩
  have hstep : ∀ q₁ q₂ : A, graphNerodeRelAt A d q₁ q₂ →
      ∃ e : Quiver.Star q₁ ≃ Quiver.Star q₂,
        ∀ s : Quiver.Star q₁, graphNerodeRelAt A d s.1 (e s).1 := fun q₁ q₂ h ↦
    (graphNerodeRelAt_succ_iff_exists_starEquiv hA d q₁ q₂).mp ((hstab q₁ q₂).mpr h)
  obtain ⟨φ⟩ := iso_of_bisimulation hstep (hv₁.symm ▸ hv₂.symm ▸ hxy)
  exact ⟨(universalCoverReRootIso v₁).symm.trans (φ.trans (universalCoverReRootIso v₂))⟩

/-- Pigeonhole stabilization bound: for every finite connected graph `A`, `≡_d` stabilizes at some
depth `d₀ < Nat.card A`. -/
theorem exists_stabilization_lt_card {A : RootedGraph.{u, v}} (hA : IsConnected A)
    (hfin : IsFiniteGraph A) :
    ∃ d₀ < Nat.card A,
      ∀ x y : A, graphNerodeRelAt A (d₀ + 1) x y ↔ graphNerodeRelAt A d₀ x y := by
  have : Finite A := hfin.1
  have : Nonempty A := ⟨A.root⟩
  let S (d : ℕ) : Setoid A := ⟨graphNerodeRelAt A d, graphNerodeRelAt_equivalence hA d⟩
  let c (d : ℕ) : ℕ := Nat.card (Quotient (S d))
  have hc_fin (d : ℕ) : Finite (Quotient (S d)) := Finite.of_surjective _ Quotient.mk_surjective
  have hc0 : c 0 = 1 := by
    have : Subsingleton (Quotient (S 0)) := ⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep a
      obtain ⟨y, rfl⟩ := Quotient.exists_rep b
      exact Quotient.sound (graphNerodeRelAt_zero A x y)⟩
    have : Nonempty (Quotient (S 0)) := ⟨⟦A.root⟧⟩
    exact Nat.card_unique
  have hc_le (d : ℕ) : c d ≤ Nat.card A :=
    Nat.card_le_card_of_surjective (Quotient.mk (S d)) Quotient.mk_surjective
  let proj (d : ℕ) : Quotient (S (d + 1)) → Quotient (S d) :=
    Quotient.lift (Quotient.mk (S d)) fun _ _ h ↦ Quotient.sound (graphNerodeRelAt_of_succ h)
  have hproj_surj (d : ℕ) : Function.Surjective (proj d) := fun q ↦ by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk (S (d + 1)) a, rfl⟩
  have hc_mono (d : ℕ) : c d ≤ c (d + 1) := by
    have := hc_fin (d + 1)
    exact Nat.card_le_card_of_surjective (proj d) (hproj_surj d)
  have hnot_all_lt : ¬ ∀ j < Nat.card A, c j < c (j + 1) := by
    intro hlt
    have hgrow : ∀ k ≤ Nat.card A, k + 1 ≤ c k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        have hk1 : k + 1 ≤ c k := ih (Nat.le_of_succ_le hk)
        have hk2 : c k < c (k + 1) := hlt k (Nat.lt_of_succ_le hk)
        omega
    have hcontra := hgrow (Nat.card A) le_rfl
    have hbound := hc_le (Nat.card A)
    omega
  push Not at hnot_all_lt
  obtain ⟨d₀, hd₀, hle⟩ := hnot_all_lt
  refine ⟨d₀, hd₀, fun x y ↦ ⟨graphNerodeRelAt_of_succ, fun hxy ↦ ?_⟩⟩
  have := hc_fin (d₀ + 1)
  have hcard_eq : c (d₀ + 1) = c d₀ := le_antisymm hle (hc_mono d₀)
  have hinj : Function.Injective (proj d₀) :=
    ((Nat.bijective_iff_surjective_and_card (proj d₀)).mpr ⟨hproj_surj d₀, hcard_eq⟩).injective
  exact (Quotient.eq (r := S (d₀ + 1))).mp
    (hinj (show Quotient.mk (S d₀) x = Quotient.mk (S d₀) y from Quotient.sound hxy))

/-- For any finite connected graph `A` and any `d ≥ Nat.card A`, `≡_d` equals `≡`. -/
theorem graphNerodeRelAt_iff_graphNerodeRel_of_ge_card {A : RootedGraph.{u, v}}
    (hA : IsConnected A) (hfin : IsFiniteGraph A) {d : ℕ} (hd : Nat.card A ≤ d) (q₁ q₂ : A) :
    graphNerodeRelAt A d q₁ q₂ ↔ graphNerodeRel A q₁ q₂ := by
  obtain ⟨d₀, hd₀, hstab⟩ := exists_stabilization_lt_card hA hfin
  exact (graphNerodeRelAt_stabilize_ge hA hstab (le_trans (le_of_lt hd₀) hd) q₁ q₂).trans
    (graphNerodeRelAt_stabilize_full hA hstab q₁ q₂)

/-- Lemma `\label{lem:finite.levels.determine.full.subtree}`: for a finite connected graph `A` and
vertices `q₁, q₂ : A`, full geometric Nerode equivalence, equivalence at all finite depths, and
equivalence at some depth `d ≥ (|Q| + 1)^2` are equivalent. -/
theorem graphNerodeRel_tfae {A : RootedGraph.{u, v}} (hA : IsConnected A)
    (hfin : IsFiniteGraph A) (q₁ q₂ : A) :
    List.TFAE [
      graphNerodeRel A q₁ q₂,
      ∀ d : ℕ, graphNerodeRelAt A d q₁ q₂,
      ∃ d : ℕ, (Nat.card A + 1) ^ 2 ≤ d ∧ graphNerodeRelAt A d q₁ q₂] := by
  tfae_have 1 → 2 := fun h d ↦ graphNerodeRel_imp_graphNerodeRelAt h d
  tfae_have 2 → 3 := fun h ↦ ⟨(Nat.card A + 1) ^ 2, le_rfl, h _⟩
  tfae_have 3 → 1 := fun ⟨d, hd, hrel⟩ ↦ by
    have hcard_le : Nat.card A ≤ d := by
      have hsq : Nat.card A ≤ (Nat.card A + 1) ^ 2 := by
        calc
          Nat.card A ≤ Nat.card A + 1 := Nat.le_succ _
          _ ≤ (Nat.card A + 1) * (Nat.card A + 1) := Nat.le_mul_self _
          _ = (Nat.card A + 1) ^ 2 := (sq _).symm
      exact le_trans hsq hd
    exact (graphNerodeRelAt_iff_graphNerodeRel_of_ge_card hA hfin hcard_le q₁ q₂).mp hrel
  tfae_finish


end Papers.arxiv_2312_03334
