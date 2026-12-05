module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Improved Bounds for Covering
   Paths and Trees in the Plane", arXiv:2303.04350, https://arxiv.org/abs/2303.04350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04350.TreeDefs
public import Papers.arxiv_2303_04350.FivePointCases
public import Papers.arxiv_2303_04350.CoveringPathsGPHelpers

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Noncrossing Covering Trees (`arXiv:2303.04350`, Section 3)

This module proves **Theorem 2 (`\label{tree-thr}`, `main.tex:345-414`)**:

* `covering_tree_bound`: every finite planar point set `P` of size `n = P.card` admits a
  noncrossing geometric covering tree with at most `⌈4n/5⌉` edges.
* `coveringTreeNumber_le`: `coveringTreeNumber n ≤ ⌈4n/5⌉` for all `n : ℕ`.

We also export the elementary tree-extension primitives `GeometricTree.addLeaf` and
`GeometricTree.moveLeaf` for reuse in Section 4 (`RainbowPolygons.lean`).
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

/-! ### Elementary Tree Extension Primitives (`addLeaf` and `moveLeaf`) -/

section TreeExtensions

/-- Attach a new leaf vertex at position `p` adjacent to `attach` in
`T : GeometricTree (Fin (e + 1))`. -/
def GeometricTree.addLeaf {e : ℕ} (T : GeometricTree (Fin (e + 1)))
    (attach : Fin (e + 1)) (p : EuclideanSpace ℝ (Fin 2)) : GeometricTree (Fin (e + 2)) where
  graph :=
    { Adj := fun u v ↦
        (∃ a b : Fin (e + 1), u = a.castSucc ∧ v = b.castSucc ∧ T.graph.Adj a b) ∨
        (u = attach.castSucc ∧ v = Fin.last (e + 1)) ∨
        (u = Fin.last (e + 1) ∧ v = attach.castSucc)
      symm := ⟨by
        rintro u v (⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨b, a, rfl, rfl, hab.symm⟩
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨by
        rintro u (⟨a, b, h1, h2, hab⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hab.ne (Fin.castSucc_injective _ (h1.symm.trans h2))
        · exact (Fin.castSucc_lt_last attach).ne (h1.symm.trans h2)
        · exact (Fin.castSucc_lt_last attach).ne' (h1.symm.trans h2)⟩ }
  pos := Fin.snoc T.pos p

/-- Vertex positions of `T.addLeaf attach p` on existing vertices `i.castSucc`. -/
@[simp]
theorem GeometricTree.addLeaf_pos_castSucc {e : ℕ} (T : GeometricTree (Fin (e + 1)))
    (attach : Fin (e + 1)) (p : EuclideanSpace ℝ (Fin 2)) (i : Fin (e + 1)) :
    (T.addLeaf attach p).pos i.castSucc = T.pos i := by
  simp [GeometricTree.addLeaf]

/-- Position of the newly attached leaf `Fin.last (e + 1)` in `T.addLeaf attach p`. -/
@[simp]
theorem GeometricTree.addLeaf_pos_last {e : ℕ} (T : GeometricTree (Fin (e + 1)))
    (attach : Fin (e + 1)) (p : EuclideanSpace ℝ (Fin 2)) :
    (T.addLeaf attach p).pos (Fin.last (e + 1)) = p := by
  simp [GeometricTree.addLeaf]

/-- Adjacency characterization for `T.addLeaf attach p`. -/
theorem GeometricTree.addLeaf_adj_iff {e : ℕ} (T : GeometricTree (Fin (e + 1)))
    (attach : Fin (e + 1)) (p : EuclideanSpace ℝ (Fin 2)) (u v : Fin (e + 2)) :
    (T.addLeaf attach p).graph.Adj u v ↔
      (∃ a b : Fin (e + 1), u = a.castSucc ∧ v = b.castSucc ∧ T.graph.Adj a b) ∨
      (u = attach.castSucc ∧ v = Fin.last (e + 1)) ∨
      (u = Fin.last (e + 1) ∧ v = attach.castSucc) := by rfl

/-- The new leaf `Fin.last (e + 1)` has `attach.castSucc` as its unique neighbor. -/
theorem GeometricTree.addLeaf_adj_last_iff {e : ℕ} (T : GeometricTree (Fin (e + 1)))
    (attach : Fin (e + 1)) (p : EuclideanSpace ℝ (Fin 2)) (u : Fin (e + 2)) :
    (T.addLeaf attach p).graph.Adj u (Fin.last (e + 1)) ↔ u = attach.castSucc := by
  rw [GeometricTree.addLeaf_adj_iff]
  constructor
  · rintro (⟨_, b, _, hb, _⟩ | ⟨rfl, _⟩ | ⟨_, h2⟩)
    · exact ((Fin.castSucc_lt_last b).ne hb.symm).elim
    · rfl
    · exact ((Fin.castSucc_lt_last attach).ne h2.symm).elim
  · rintro rfl; exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- Point set of `T.addLeaf attach p` equals `T.pointSet ∪ segment ℝ (T.pos attach) p`. -/
theorem GeometricTree.pointSet_addLeaf {e : ℕ} (T : GeometricTree (Fin (e + 1)))
    (attach : Fin (e + 1)) (p : EuclideanSpace ℝ (Fin 2)) :
    (T.addLeaf attach p).pointSet = T.pointSet ∪ segment ℝ (T.pos attach) p := by
  ext x
  simp only [GeometricTree.mem_pointSet_iff, Set.mem_union]
  constructor
  · rintro (⟨v, rfl⟩ | ⟨u, v, huv, hx⟩)
    · refine Fin.lastCases ?_ (fun i ↦ Or.inl (Or.inl ⟨i, by simp⟩)) v
      exact Or.inr (by simpa using right_mem_segment ℝ (T.pos attach) p)
    · rw [GeometricTree.addLeaf_adj_iff] at huv
      rcases huv with ⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [GeometricTree.addLeaf_pos_castSucc] at hx
        exact Or.inl (Or.inr ⟨a, b, hab, hx⟩)
      · simp only [GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last] at hx
        exact Or.inr hx
      · simp only [GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last] at hx
        exact Or.inr (segment_symm ℝ p (T.pos attach) ▸ hx)
  · rintro ((⟨i, rfl⟩ | ⟨a, b, hab, hx⟩) | hx)
    · exact Or.inl ⟨i.castSucc, by simp⟩
    · refine Or.inr ⟨a.castSucc, b.castSucc,
        (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨a, b, rfl, rfl, hab⟩), ?_⟩
      simpa using hx
    · refine Or.inr ⟨attach.castSucc, Fin.last (e + 1),
        (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
      simpa using hx

/-- Lifting a walk in `T.graph` to `(T.addLeaf attach p).graph` via `Fin.castSucc`. -/
private def walkCastSucc {e : ℕ} {T : GeometricTree (Fin (e + 1))}
    {attach : Fin (e + 1)} {p : EuclideanSpace ℝ (Fin 2)} {a b : Fin (e + 1)}
    (w : T.graph.Walk a b) : (T.addLeaf attach p).graph.Walk a.castSucc b.castSucc :=
  w.map ⟨Fin.castSucc, fun hab ↦
    (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨_, _, rfl, rfl, hab⟩)⟩

/-- Projecting a walk in `(T.addLeaf attach p).graph` that avoids `Fin.last (e + 1)` down to
`T.graph`. -/
private def walkDown {e : ℕ} {T : GeometricTree (Fin (e + 1))}
    {attach : Fin (e + 1)} {p : EuclideanSpace ℝ (Fin 2)} :
    ∀ {u v : Fin (e + 2)} (w : (T.addLeaf attach p).graph.Walk u v),
      Fin.last (e + 1) ∉ w.support →
      (hu : u ≠ Fin.last (e + 1)) → (hv : v ≠ Fin.last (e + 1)) →
      T.graph.Walk (u.castPred hu) (v.castPred hv)
  | _, _, .nil, _, _, _ => .nil
  | u, v, .cons (v := z) h w, hnot, hu, hv =>
      have hz_ne : z ≠ Fin.last (e + 1) := fun hEq ↦ by
        apply hnot
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (hEq ▸ w.start_mem_support)
      have hnot' : Fin.last (e + 1) ∉ w.support := fun hm ↦
        hnot (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hm)
      have hadj : T.graph.Adj (u.castPred hu) (z.castPred hz_ne) := by
        rw [GeometricTree.addLeaf_adj_iff] at h
        rcases h with ⟨a, b, rfl, rfl, hab⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · simpa [Fin.castPred_castSucc] using hab
        · exact (hz_ne h2).elim
        · exact (hu h1).elim
      .cons hadj (walkDown w hnot' hz_ne hv)

private lemma walk_cons_tail_avoid {V : Type*} {G : SimpleGraph V} {u z v x : V}
    {h : G.Adj u z} {w : G.Walk z v} (hnot : x ∉ (SimpleGraph.Walk.cons h w).support) :
    z ≠ x ∧ x ∉ w.support :=
  ⟨fun hEq ↦ hnot (by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (hEq ▸ w.start_mem_support)),
    fun hm ↦ hnot (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hm)⟩

private lemma walkDown_edges_map {e : ℕ} {T : GeometricTree (Fin (e + 1))}
    {attach : Fin (e + 1)} {p : EuclideanSpace ℝ (Fin 2)} :
    ∀ {u v : Fin (e + 2)} (w : (T.addLeaf attach p).graph.Walk u v)
      (hnot : Fin.last (e + 1) ∉ w.support) (hu : u ≠ Fin.last (e + 1)) (hv : v ≠ Fin.last (e + 1)),
      (walkDown w hnot hu hv).edges.map (Sym2.map Fin.castSucc) = w.edges
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ w, hnot, _, hv => by
      obtain ⟨hz_ne, hnot'⟩ := walk_cons_tail_avoid hnot
      simp only [walkDown, SimpleGraph.Walk.edges_cons, List.map_cons]
      rw [walkDown_edges_map w hnot' hz_ne hv]
      rfl

private lemma walkDown_support_map {e : ℕ} {T : GeometricTree (Fin (e + 1))}
    {attach : Fin (e + 1)} {p : EuclideanSpace ℝ (Fin 2)} :
    ∀ {u v : Fin (e + 2)} (w : (T.addLeaf attach p).graph.Walk u v)
      (hnot : Fin.last (e + 1) ∉ w.support) (hu : u ≠ Fin.last (e + 1)) (hv : v ≠ Fin.last (e + 1)),
      (walkDown w hnot hu hv).support.map Fin.castSucc = w.support
  | _, _, .nil, _, _, _ => by simp [walkDown, Fin.castSucc_castPred]
  | _, _, .cons _ w, hnot, _, hv => by
      obtain ⟨hz_ne, hnot'⟩ := walk_cons_tail_avoid hnot
      simp only [walkDown, SimpleGraph.Walk.support_cons, List.map_cons, Fin.castSucc_castPred]
      rw [walkDown_support_map w hnot' hz_ne hv]

private lemma walkDown_length {e : ℕ} {T : GeometricTree (Fin (e + 1))}
    {attach : Fin (e + 1)} {p : EuclideanSpace ℝ (Fin 2)} :
    ∀ {u v : Fin (e + 2)} (w : (T.addLeaf attach p).graph.Walk u v)
      (hnot : Fin.last (e + 1) ∉ w.support) (hu : u ≠ Fin.last (e + 1)) (hv : v ≠ Fin.last (e + 1)),
      (walkDown w hnot hu hv).length = w.length
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ w, hnot, _, hv => by
      obtain ⟨hz_ne, hnot'⟩ := walk_cons_tail_avoid hnot
      simp only [walkDown, SimpleGraph.Walk.length_cons, walkDown_length w hnot' hz_ne hv]

/-- Attaching a leaf preserves `SimpleGraph.IsTree`. -/
theorem GeometricTree.isTree_addLeaf {e : ℕ} {T : GeometricTree (Fin (e + 1))}
    (hT : T.graph.IsTree) (attach : Fin (e + 1)) (p : EuclideanSpace ℝ (Fin 2)) :
    (T.addLeaf attach p).graph.IsTree := by
  let G := (T.addLeaf attach p).graph
  have hlast_edge : G.Adj attach.castSucc (Fin.last (e + 1)) :=
    (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hconn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hreach_att : ∀ w : Fin (e + 2), G.Reachable w attach.castSucc := fun w ↦ by
      refine Fin.lastCases ?_ (fun i ↦ ?_) w
      · exact SimpleGraph.Adj.reachable hlast_edge.symm
      · exact ⟨walkCastSucc (hT.connected.preconnected i attach).some⟩
    exact (hreach_att u).trans (hreach_att v).symm
  refine ⟨hconn, fun u c hc ↦ ?_⟩
  -- A cycle `c` cannot visit `Fin.last (e + 1)` since it has degree `1`.
  have hnot_last : Fin.last (e + 1) ∉ c.support := by
    intro hmem
    -- Rotate the cycle to start at `Fin.last (e + 1)`.
    generalize hc'_eq : c.rotate (Fin.last (e + 1)) hmem = c'
    have hc' : c'.IsCycle := hc'_eq ▸ hc.rotate hmem
    cases c' with
    | nil => exact hc'.ne_nil rfl
    | cons h1 w1 =>
      cases w1 with
      | nil => exact h1.ne rfl
      | cons h2 w2 =>
        rename_i v1 v2
        have hv1 : v1 = attach.castSucc :=
          (GeometricTree.addLeaf_adj_last_iff T attach p v1).mp h1.symm
        have hlast_in : s(Fin.last (e + 1), attach.castSucc) ∈
            (SimpleGraph.Walk.cons h2 w2).edges := by
          have hrev_ne :
              (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 w2)).reverse ≠ .nil := by
            intro h
            have hlen := SimpleGraph.Walk.length_reverse
              (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 w2))
            rw [h] at hlen
            simp at hlen
          cases hrev : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 w2)).reverse with
          | nil => exact (hrev_ne hrev).elim
          | cons hr wr =>
            rename_i z'
            have hz' : z' = attach.castSucc :=
              (GeometricTree.addLeaf_adj_last_iff T attach p z').mp hr.symm
            have hrev_edges :
                (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 w2)).edges.reverse =
                s(Fin.last (e + 1), z') :: wr.edges := by
              rw [← SimpleGraph.Walk.edges_reverse, hrev, SimpleGraph.Walk.edges_cons]
            cases htail : (SimpleGraph.Walk.cons h2 w2).edges.reverse with
            | nil =>
              have hne : (SimpleGraph.Walk.cons h2 w2).edges.reverse ≠ [] := by simp
              exact (hne htail).elim
            | cons e_last rest =>
              have hEq : e_last :: (rest ++ [s(Fin.last (e + 1), v1)]) =
                  s(Fin.last (e + 1), z') :: wr.edges := by
                rw [← List.cons_append, ← htail, ← List.reverse_cons,
                  ← SimpleGraph.Walk.edges_cons]
                exact hrev_edges
              have he_last : e_last = s(Fin.last (e + 1), attach.castSucc) := by
                rw [← hz']; exact (List.cons.inj hEq).1
              have hmem_rev : e_last ∈ (SimpleGraph.Walk.cons h2 w2).edges.reverse := by
                rw [htail]; exact List.mem_cons_self
              rw [← he_last]
              exact List.mem_reverse.mp hmem_rev
        have hnd := hc'.edges_nodup
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1 (hv1 ▸ hlast_in)
  have hu_ne : u ≠ Fin.last (e + 1) := fun hEq ↦ hnot_last (hEq ▸ c.start_mem_support)
  let c0 := walkDown c hnot_last hu_ne hu_ne
  have hc0_ne_nil : c0 ≠ .nil := by
    intro h0
    have hlen0 : c0.length = 0 := by rw [h0]; rfl
    rw [walkDown_length] at hlen0
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons _ _ => simp at hlen0
  have hc0_edges_nd : c0.edges.Nodup := by
    have hnd := hc.edges_nodup
    rw [← walkDown_edges_map c hnot_last hu_ne hu_ne] at hnd
    exact List.Nodup.of_map _ hnd
  have hc0_supp_nd : c0.support.tail.Nodup := by
    have hnd := hc.support_nodup
    have hmap : c0.support.tail.map Fin.castSucc = c.support.tail := by
      rw [List.map_tail, walkDown_support_map c hnot_last hu_ne hu_ne]
    rw [← hmap] at hnd
    exact List.Nodup.of_map _ hnd
  exact hT.isAcyclic c0 ⟨⟨⟨hc0_edges_nd⟩, hc0_ne_nil⟩, hc0_supp_nd⟩

/-- Attaching a leaf preserves `GeometricTree.IsNoncrossing` when `p` is new and the new segment
is noncrossing with every existing edge of `T`. -/
theorem GeometricTree.IsNoncrossing.addLeaf {e : ℕ} {T : GeometricTree (Fin (e + 1))}
    (hnc : T.IsNoncrossing) {attach : Fin (e + 1)} {p : EuclideanSpace ℝ (Fin 2)}
    (hp_new : ∀ i : Fin (e + 1), T.pos i ≠ p)
    (hseg_nc : ∀ a b : Fin (e + 1), T.graph.Adj a b →
      SegmentsNoncrossing (T.pos a) (T.pos b) (T.pos attach) p) :
    (T.addLeaf attach p).IsNoncrossing := by
  rw [GeometricTree.isNoncrossing_iff] at hnc ⊢
  refine ⟨GeometricTree.isTree_addLeaf hnc.1 attach p, ?_, ?_⟩
  · intro u v hEq
    refine Fin.lastCases (fun hEq ↦ ?_) (fun i hEq ↦ ?_) u hEq
    · refine Fin.lastCases (fun _ ↦ rfl) (fun j hEq ↦ ?_) v hEq
      simp only [GeometricTree.addLeaf_pos_last, GeometricTree.addLeaf_pos_castSucc] at hEq
      exact (hp_new j hEq.symm).elim
    · refine Fin.lastCases (fun hEq ↦ ?_) (fun j hEq ↦ ?_) v hEq
      · simp only [GeometricTree.addLeaf_pos_last, GeometricTree.addLeaf_pos_castSucc] at hEq
        exact (hp_new i hEq).elim
      · simp only [GeometricTree.addLeaf_pos_castSucc] at hEq
        exact congrArg Fin.castSucc (hnc.2.1 hEq)
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    rw [GeometricTree.addLeaf_adj_iff] at h₁ h₂
    rcases h₁ with ⟨a₁, b₁, rfl, rfl, hab₁⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h₂ with ⟨a₂, b₂, rfl, rfl, hab₂⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [GeometricTree.addLeaf_pos_castSucc]
      exact hnc.2.2 a₁ b₁ a₂ b₂ hab₁ hab₂ (fun hEq ↦ hne (by
        have h1 : Sym2.map Fin.castSucc s(a₁, b₁) = Sym2.map Fin.castSucc s(a₂, b₂) :=
          congrArg (Sym2.map Fin.castSucc) hEq
        simpa using h1))
    · simp only [GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last]
      exact hseg_nc a₁ b₁ hab₁
    · simp only [GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last]
      exact (hseg_nc a₁ b₁ hab₁).swap_right
    · simp only [GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last]
      exact (hseg_nc a₂ b₂ hab₂).symm
    · exact (hne rfl).elim
    · exact (hne (Sym2.eq_swap)).elim
    · simp only [GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last]
      exact (hseg_nc a₂ b₂ hab₂).symm.swap_left
    · exact (hne (Sym2.eq_swap)).elim
    · exact (hne rfl).elim

/-- Move the geometric position of a degree-1 leaf `vl` (adjacent only to `vl'`) from `T.pos vl`
to `x` along the ray `T.pos vl' → T.pos vl`, keeping `T.graph` unchanged. -/
def GeometricTree.moveLeaf {V : Type*} [DecidableEq V] (T : GeometricTree V) (vl : V)
    (x : EuclideanSpace ℝ (Fin 2)) : GeometricTree V where
  graph := T.graph
  pos := Function.update T.pos vl x

/-- Graph of `T.moveLeaf vl x` equals `T.graph`. -/
@[simp]
theorem GeometricTree.moveLeaf_graph {V : Type*} [DecidableEq V] (T : GeometricTree V) (vl : V)
    (x : EuclideanSpace ℝ (Fin 2)) : (T.moveLeaf vl x).graph = T.graph := by rfl

/-- Position of `vl` in `T.moveLeaf vl x` is `x`. -/
@[simp]
theorem GeometricTree.moveLeaf_pos_self {V : Type*} [DecidableEq V] (T : GeometricTree V) (vl : V)
    (x : EuclideanSpace ℝ (Fin 2)) : (T.moveLeaf vl x).pos vl = x := by
  simp [GeometricTree.moveLeaf]

/-- Position of any vertex `u ≠ vl` in `T.moveLeaf vl x` is unchanged. -/
@[simp]
theorem GeometricTree.moveLeaf_pos_ne {V : Type*} [DecidableEq V] (T : GeometricTree V) {vl u : V}
    (x : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ vl) : (T.moveLeaf vl x).pos u = T.pos u := by
  simp [GeometricTree.moveLeaf, hu]

/-- Moving a rightmost degree-1 leaf `vl` (at `l`, adjacent only to `vl'` at `l'`, with all other
vertices strictly left of `l 0`) outward along the ray `l' → l` to `x` (`l ∈ segment ℝ l' x`,
`l 0 < x 0`) preserves `IsNoncrossing` and contains `T.pointSet`. -/
theorem GeometricTree.moveLeaf_spec {V : Type*} [DecidableEq V] {T : GeometricTree V}
    (hnc : T.IsNoncrossing) {vl vl' : V} (hadj : T.graph.Adj vl' vl)
    (hdeg : ∀ u, T.graph.Adj u vl → u = vl')
    (hleft : ∀ u, u ≠ vl → (T.pos u) 0 < (T.pos vl) 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hl_seg : T.pos vl ∈ segment ℝ (T.pos vl') x)
    (hx_gt : (T.pos vl) 0 < x 0) :
    (T.moveLeaf vl x).IsNoncrossing ∧ T.pointSet ⊆ (T.moveLeaf vl x).pointSet ∧
      ∀ u, u ≠ vl → ((T.moveLeaf vl x).pos u) 0 < (T.pos vl) 0 := by
  let l := T.pos vl
  let l' := T.pos vl'
  have hl'_lt : l' 0 < l 0 := hleft vl' hadj.ne
  have hseg_sub : segment ℝ l' l ⊆ segment ℝ l' x :=
    (convex_segment l' x).segment_subset (left_mem_segment ℝ l' x) hl_seg
  have hseg_eq : segment ℝ l' x = segment ℝ l' l ∪ segment ℝ l x := by
    apply Subset.antisymm
    · intro z hz
      have hl_on : orient2 l' x l = 0 :=
        orient2_eq_zero_of_mem_segment (orient2_self_outer l' x) (orient2_self_right l' x) hl_seg
      have hz_on : orient2 l' x z = 0 :=
        orient2_eq_zero_of_mem_segment (orient2_self_outer l' x) (orient2_self_right l' x) hz
      by_cases hle : z 0 ≤ l 0
      · have hor0 : orient2 l' l z = 0 := by
          have hrel : (x 0 - l' 0) * orient2 l' l z =
              (l 0 - l' 0) * orient2 l' x z - (z 0 - l' 0) * orient2 l' x l := by
            simp only [orient2_eq]; ring
          rw [hl_on, hz_on, mul_zero, mul_zero, sub_zero] at hrel
          exact (mul_eq_zero.mp hrel).resolve_left (sub_ne_zero.mpr (hl'_lt.trans hx_gt).ne')
        have hz_ge : l' 0 ≤ z 0 := (x_bounds_of_mem_segment (hl'_lt.trans hx_gt).le hz).1
        exact Or.inl (mem_segment_of_orient2_zero hz_ge hle hl'_lt hor0)
      · push Not at hle
        have hor0 : orient2 l x z = 0 := by
          have hrel : (x 0 - l' 0) * orient2 l x z =
              (x 0 - l 0) * orient2 l' x z - (x 0 - z 0) * orient2 l' x l := by
            simp only [orient2_eq]; ring
          rw [hl_on, hz_on, mul_zero, mul_zero, sub_zero] at hrel
          exact (mul_eq_zero.mp hrel).resolve_left (sub_ne_zero.mpr (hl'_lt.trans hx_gt).ne')
        have hz_le : z 0 ≤ x 0 := (x_bounds_of_mem_segment (hl'_lt.trans hx_gt).le hz).2
        exact Or.inr (mem_segment_of_orient2_zero hle.le hz_le hx_gt hor0)
    · exact Set.union_subset hseg_sub
        ((convex_segment l' x).segment_subset hl_seg (right_mem_segment ℝ l' x))
  rw [GeometricTree.isNoncrossing_iff] at hnc
  refine ⟨(GeometricTree.isNoncrossing_iff _).mpr ⟨hnc.1, ?_, ?_⟩, ?_,
    fun u hu ↦ by simp [hu, hleft u hu]⟩
  · intro u v hEq
    by_cases hu : u = vl <;> by_cases hv : v = vl
    · rw [hu, hv]
    · simp only [hu, GeometricTree.moveLeaf_pos_self, GeometricTree.moveLeaf_pos_ne _ _ hv] at hEq
      linarith [hleft v hv, congrArg (· 0) hEq]
    · simp only [hv, GeometricTree.moveLeaf_pos_self, GeometricTree.moveLeaf_pos_ne _ _ hu] at hEq
      linarith [hleft u hu, congrArg (· 0) hEq]
    · simp only [GeometricTree.moveLeaf_pos_ne _ _ hu, GeometricTree.moveLeaf_pos_ne _ _ hv] at hEq
      exact hnc.2.1 hEq
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    -- Helper when edge 1 is `(vl', vl)` and edge 2 has neither endpoint equal to `vl`.
    have hcase : ∀ a b : V, T.graph.Adj a b → a ≠ vl → b ≠ vl →
        SegmentsNoncrossing l' x (T.pos a) (T.pos b) := by
      intro a b hab ha hb
      have hne_e : s(vl', vl) ≠ s(a, b) := fun hEq ↦ by
        have hmem : vl ∈ s(a, b) := hEq ▸ Sym2.mem_mk_right vl' vl
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · exact ha rfl
        · exact hb rfl
      have hnc_old := hnc.2.2 vl' vl a b hadj hab hne_e
      rw [segmentsNoncrossing_iff] at hnc_old ⊢
      intro z ⟨hz1, hz2⟩
      have hz_lt : z 0 < l 0 := by
        have ha_lt : (T.pos a) 0 < l 0 := hleft a ha
        have hb_lt : (T.pos b) 0 < l 0 := hleft b hb
        rcases hz2 with ⟨s, t, hs, ht, hst, rfl⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le hs with rfl | hs'
        · have ht1 : t = 1 := by linarith
          subst ht1; linarith
        · have hcomb : l 0 - (s * (T.pos a) 0 + t * (T.pos b) 0) =
              s * (l 0 - (T.pos a) 0) + t * (l 0 - (T.pos b) 0) := by
            linear_combination -l 0 * hst
          linarith [mul_pos hs' (sub_pos.mpr ha_lt), mul_nonneg ht (sub_pos.mpr hb_lt).le]
      rw [hseg_eq] at hz1
      rcases hz1 with h1' | h2'
      · have hmem := hnc_old ⟨h1', hz2⟩
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
        rcases hmem with ⟨rfl | rfl, hright⟩
        · exact ⟨Or.inl rfl, hright⟩
        · linarith
      · have hge : l 0 ≤ z 0 := (x_bounds_of_mem_segment hx_gt.le h2').1
        linarith
    by_cases h1 : u₁ = vl ∨ v₁ = vl
    · have he1 : s(u₁, v₁) = s(vl', vl) := by
        rcases h1 with rfl | rfl
        · rw [hdeg v₁ h₁.symm, Sym2.eq_swap]
        · rw [hdeg u₁ h₁]
      have h2_no : u₂ ≠ vl ∧ v₂ ≠ vl := by
        refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
        · subst hEq; exact hne (he1.trans (by rw [hdeg v₂ h₂.symm, Sym2.eq_swap]))
        · subst hEq; exact hne (he1.trans (by rw [hdeg u₂ h₂]))
      rw [GeometricTree.moveLeaf_pos_ne _ _ h2_no.1, GeometricTree.moveLeaf_pos_ne _ _ h2_no.2]
      rcases h1 with rfl | rfl
      · have hv1 : v₁ = vl' := hdeg v₁ h₁.symm
        subst hv1
        rw [GeometricTree.moveLeaf_pos_self, GeometricTree.moveLeaf_pos_ne _ _ hadj.ne]
        exact (hcase u₂ v₂ h₂ h2_no.1 h2_no.2).swap_left
      · have hu1 : u₁ = vl' := hdeg u₁ h₁
        subst hu1
        rw [GeometricTree.moveLeaf_pos_self, GeometricTree.moveLeaf_pos_ne _ _ hadj.ne]
        exact hcase u₂ v₂ h₂ h2_no.1 h2_no.2
    · push Not at h1
      by_cases h2 : u₂ = vl ∨ v₂ = vl
      · rw [GeometricTree.moveLeaf_pos_ne _ _ h1.1, GeometricTree.moveLeaf_pos_ne _ _ h1.2]
        rcases h2 with rfl | rfl
        · have hv2 : v₂ = vl' := hdeg v₂ h₂.symm
          subst hv2
          rw [GeometricTree.moveLeaf_pos_self, GeometricTree.moveLeaf_pos_ne _ _ hadj.ne]
          exact (hcase u₁ v₁ h₁ h1.1 h1.2).symm.swap_right
        · have hu2 : u₂ = vl' := hdeg u₂ h₂
          subst hu2
          rw [GeometricTree.moveLeaf_pos_self, GeometricTree.moveLeaf_pos_ne _ _ hadj.ne]
          exact (hcase u₁ v₁ h₁ h1.1 h1.2).symm
      · push Not at h2
        rw [GeometricTree.moveLeaf_pos_ne _ _ h1.1, GeometricTree.moveLeaf_pos_ne _ _ h1.2,
          GeometricTree.moveLeaf_pos_ne _ _ h2.1, GeometricTree.moveLeaf_pos_ne _ _ h2.2]
        exact hnc.2.2 u₁ v₁ u₂ v₂ h₁ h₂ hne
  · intro z hz
    rw [GeometricTree.mem_pointSet_iff] at hz ⊢
    rcases hz with ⟨u, rfl⟩ | ⟨u, v, huv, hz_seg⟩
    · by_cases hu : u = vl
      · subst u
        refine Or.inr ⟨vl', vl, hadj, ?_⟩
        rw [GeometricTree.moveLeaf_pos_ne _ _ hadj.ne, GeometricTree.moveLeaf_pos_self]
        exact hl_seg
      · exact Or.inl ⟨u, GeometricTree.moveLeaf_pos_ne _ _ hu⟩
    · by_cases hu : u = vl
      · subst u
        have hv : v = vl' := hdeg v huv.symm
        subst v
        refine Or.inr ⟨vl, vl', hadj.symm, ?_⟩
        rw [GeometricTree.moveLeaf_pos_self, GeometricTree.moveLeaf_pos_ne _ _ hadj.ne,
          segment_symm ℝ x l']
        exact hseg_sub (segment_symm ℝ l l' ▸ hz_seg)
      · by_cases hv : v = vl
        · subst v
          have hu' : u = vl' := hdeg u huv
          subst u
          refine Or.inr ⟨vl', vl, hadj, ?_⟩
          rw [GeometricTree.moveLeaf_pos_ne _ _ hadj.ne, GeometricTree.moveLeaf_pos_self]
          exact hseg_sub hz_seg
        · refine Or.inr ⟨u, v, huv, ?_⟩
          rw [GeometricTree.moveLeaf_pos_ne _ _ hu, GeometricTree.moveLeaf_pos_ne _ _ hv]
          exact hz_seg

end TreeExtensions

/-! ### Split-Quad Star Lemma (Subcases 3a & 3b) and Intermediate Step -/

section TreeStep

/-- Asymmetric core of `split_quad_ray_star` when `orient2 l'₀ l₀ b₀ < 0` and either
`orient2 l'₀ l₀ c₀ ≤ 0` or (`0 < orient2 l'₀ l₀ c₀` and `orient2 l'₀ l₀ a₀ ≤ 0`). -/
private lemma split_quad_ray_star_core {l'₀ l₀ a₀ b₀ c₀ r₀ : EuclideanSpace ℝ (Fin 2)}
    (hgen₀ : InGeneralPosition {l₀, a₀, b₀, c₀, r₀})
    (hl'l₀ : l'₀ 0 < l₀ 0) (hla₀ : l₀ 0 < a₀ 0) (har₀ : a₀ 0 < r₀ 0)
    (hlb₀ : l₀ 0 < b₀ 0) (hbr₀ : b₀ 0 < r₀ 0) (hlc₀ : l₀ 0 < c₀ 0) (hcr₀ : c₀ 0 < r₀ 0)
    (hlbr₀ : 0 < orient2 l₀ b₀ r₀) (hbrc₀ : 0 < orient2 b₀ r₀ c₀)
    (hrcl₀ : 0 < orient2 r₀ c₀ l₀) (hclb₀ : 0 < orient2 c₀ l₀ b₀)
    (hlba₀ : 0 < orient2 l₀ b₀ a₀) (hbca₀ : 0 < orient2 b₀ c₀ a₀) (hcla₀ : 0 < orient2 c₀ l₀ a₀)
    (hb_bel : orient2 l'₀ l₀ b₀ < 0)
    (hcase : orient2 l'₀ l₀ c₀ ≤ 0 ∨ (0 < orient2 l'₀ l₀ c₀ ∧ orient2 l'₀ l₀ a₀ ≤ 0)) :
    ∃ (x : EuclideanSpace ℝ (Fin 2)) (U : List (EuclideanSpace ℝ (Fin 2))),
      U.length ≤ 2 ∧
      l₀ ∈ segment ℝ l'₀ x ∧ l₀ 0 < x 0 ∧ x 0 < r₀ 0 ∧
      (∀ u ∈ U, l₀ 0 < u 0 ∧ u 0 < r₀ 0 ∧ u ≠ x) ∧
      (∀ u ∈ U, SegmentsNoncrossing l'₀ x x u) ∧
      SegmentsNoncrossing l'₀ x x r₀ ∧
      (∀ u ∈ U, SegmentsNoncrossing x r₀ x u) ∧
      U.Pairwise (fun u v ↦ SegmentsNoncrossing x u x v) ∧
      a₀ ∈ segment ℝ l'₀ x ∪ segment ℝ x r₀ ∪ ⋃ u ∈ U, segment ℝ x u ∧
      b₀ ∈ segment ℝ l'₀ x ∪ segment ℝ x r₀ ∪ ⋃ u ∈ U, segment ℝ x u ∧
      c₀ ∈ segment ℝ l'₀ x ∪ segment ℝ x r₀ ∪ ⋃ u ∈ U, segment ℝ x u := by
  have hnc_lxr₀ : ∀ (x₀ : EuclideanSpace ℝ (Fin 2)), l'₀ 0 < x₀ 0 → x₀ 0 < r₀ 0 →
      SegmentsNoncrossing l'₀ x₀ x₀ r₀ := by
    intro x₀ hx1 hx2
    rw [segmentsNoncrossing_iff]
    intro z ⟨hz1, hz2⟩
    have h1 := (x_bounds_of_mem_segment hx1.le hz1).2
    have h2 := (x_bounds_of_mem_segment hx2.le hz2).1
    have hz_eq : z = x₀ := by
      by_contra hne
      by_cases hzl' : z = l'₀
      · linarith [congrArg (· 0) hzl']
      · have hopen : z ∈ openSegment ℝ l'₀ x₀ := by
          rw [openSegment_eq_segment_sdiff (fun h ↦ hx1.ne (congrArg (· 0) h))]
          exact ⟨hz1, by simp [hzl', hne]⟩
        linarith [(x_lt_of_mem_openSegment hx1 hopen).2]
    subst hz_eq; simp
  rcases hcase with hc_le | ⟨hc_pos, ha_le⟩
  · -- **Subcase 3a(i)**: `orient2 l'₀ l₀ c₀ ≤ 0` and `orient2 l'₀ l₀ b₀ < 0`.
    have hsl_cr_lt_lc : slope c₀ r₀ < slope l₀ c₀ := by
      have hcy : orient2 l₀ c₀ r₀ < 0 := by
        have : orient2 l₀ c₀ r₀ = -orient2 r₀ c₀ l₀ := by simp only [orient2_eq]; ring
        linarith
      exact (orient2_neg_iff_slope_lt hlc₀ hcr₀).mp hcy
    have hsl_lc_le_l'l : slope l₀ c₀ ≤ slope l'₀ l₀ := by
      have h1 : 0 < l₀ 0 - l'₀ 0 := sub_pos.mpr hl'l₀
      have h2 : 0 < c₀ 0 - l₀ 0 := sub_pos.mpr hlc₀
      rw [orient2_eq] at hc_le
      simp only [slope_eq]; rw [div_le_div_iff₀ h2 h1]; linarith
    have hsl_cr_lt_l'l : slope c₀ r₀ < slope l'₀ l₀ := hsl_cr_lt_lc.trans_le hsl_lc_le_l'l
    let x := lineInter l'₀ l₀ c₀ r₀
    have hD_neg : cross2 (l₀ - l'₀) (r₀ - c₀) < 0 := by
      rw [cross2_sub_eq_mul_slope_sub hl'l₀.ne hcr₀.ne]
      exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hl'l₀) (sub_pos.mpr hcr₀))
        (sub_neg.mpr hsl_cr_lt_l'l)
    have hx_on_l'l : orient2 l'₀ l₀ x = 0 := orient2_lineInter_left _ _ _ _
    have hx_on_cr : orient2 c₀ r₀ x = 0 := orient2_lineInter_right hD_neg.ne
    have hrel_l : (l₀ 0 - l'₀ 0) * orient2 c₀ r₀ l₀ =
        (x 0 - l₀ 0) * cross2 (l₀ - l'₀) (r₀ - c₀) := by
      rw [orient2_eq] at hx_on_l'l hx_on_cr
      simp only [orient2_eq, cross2_eq, PiLp.sub_apply]
      linear_combination -(r₀ 0 - c₀ 0) * hx_on_l'l + (l₀ 0 - l'₀ 0) * hx_on_cr
    have hl_neg_cr : orient2 c₀ r₀ l₀ < 0 := by
      have : orient2 c₀ r₀ l₀ = -orient2 r₀ c₀ l₀ := by simp only [orient2_eq]; ring
      linarith
    have hlx : l₀ 0 < x 0 := by
      have h1 : (x 0 - l₀ 0) * cross2 (l₀ - l'₀) (r₀ - c₀) < 0 :=
        hrel_l ▸ mul_neg_of_pos_of_neg (sub_pos.mpr hl'l₀) hl_neg_cr
      exact sub_pos.mp (pos_of_mul_neg_left h1 hD_neg.le)
    have hrel_c : (r₀ 0 - c₀ 0) * orient2 l'₀ l₀ c₀ =
        (c₀ 0 - x 0) * cross2 (l₀ - l'₀) (r₀ - c₀) := by
      rw [orient2_eq] at hx_on_l'l hx_on_cr
      simp only [orient2_eq, cross2_eq, PiLp.sub_apply]
      linear_combination (r₀ 0 - c₀ 0) * hx_on_l'l - (l₀ 0 - l'₀ 0) * hx_on_cr
    have hxc : x 0 ≤ c₀ 0 := by
      have h1 : (c₀ 0 - x 0) * cross2 (l₀ - l'₀) (r₀ - c₀) ≤ 0 :=
        hrel_c ▸ mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hcr₀).le hc_le
      exact sub_nonneg.mp (nonneg_of_mul_nonpos_left h1 hD_neg)
    have hxr : x 0 < r₀ 0 := hxc.trans_lt hcr₀
    have hl_seg : l₀ ∈ segment ℝ l'₀ x :=
      mem_segment_of_orient2_zero hl'l₀.le hlx.le (hl'l₀.trans hlx)
        (by rw [orient2_swap_bc, hx_on_l'l, neg_zero])
    have hc_seg : c₀ ∈ segment ℝ x r₀ :=
      mem_segment_of_orient2_zero hxc hcr₀.le hxr
        (by have : orient2 x r₀ c₀ = -orient2 c₀ r₀ x := by simp only [orient2_eq]; ring
            rw [this, hx_on_cr, neg_zero])
    have ha_bel_l'l : orient2 l'₀ l₀ a₀ < 0 := by
      have hlbc : 0 < orient2 l₀ b₀ c₀ := by
        have : orient2 l₀ b₀ c₀ = orient2 l₀ b₀ a₀ + orient2 b₀ c₀ a₀ + orient2 c₀ l₀ a₀ := by
          simp only [orient2_eq]; ring
        linarith
      have hbar : orient2 l₀ b₀ c₀ * orient2 l'₀ l₀ a₀ =
          orient2 b₀ c₀ a₀ * orient2 l'₀ l₀ l₀ +
          orient2 c₀ l₀ a₀ * orient2 l'₀ l₀ b₀ +
          orient2 l₀ b₀ a₀ * orient2 l'₀ l₀ c₀ := by
        simp only [orient2_eq]; ring
      rw [orient2_self_right, mul_zero, zero_add] at hbar
      have hneg : orient2 l₀ b₀ c₀ * orient2 l'₀ l₀ a₀ < 0 := by
        linarith [mul_neg_of_pos_of_neg hcla₀ hb_bel,
          mul_nonpos_of_nonneg_of_nonpos hlba₀.le hc_le]
      exact neg_of_mul_neg_right hneg hlbc.le
    have h_or_l'x : ∀ z, (l₀ 0 - l'₀ 0) * orient2 l'₀ x z =
        (x 0 - l'₀ 0) * orient2 l'₀ l₀ z := fun z ↦ by
      rw [orient2_eq] at hx_on_l'l
      simp only [orient2_eq]
      linear_combination -(z 0 - l'₀ 0) * hx_on_l'l
    have h_or_xr : ∀ z, (r₀ 0 - c₀ 0) * orient2 x r₀ z =
        (r₀ 0 - x 0) * orient2 c₀ r₀ z := fun z ↦ by
      rw [orient2_eq] at hx_on_cr
      simp only [orient2_eq]
      linear_combination (z 0 - r₀ 0) * hx_on_cr
    have hb_l'x_neg : orient2 l'₀ x b₀ < 0 :=
      neg_of_mul_neg_right
        ((h_or_l'x b₀).symm ▸ mul_neg_of_pos_of_neg (sub_pos.mpr (hl'l₀.trans hlx)) hb_bel)
        (sub_pos.mpr hl'l₀).le
    have ha_l'x_neg : orient2 l'₀ x a₀ < 0 :=
      neg_of_mul_neg_right
        ((h_or_l'x a₀).symm ▸ mul_neg_of_pos_of_neg (sub_pos.mpr (hl'l₀.trans hlx)) ha_bel_l'l)
        (sub_pos.mpr hl'l₀).le
    have hb_xr_neg : orient2 x r₀ b₀ < 0 := by
      have hb_cr : orient2 c₀ r₀ b₀ < 0 := by
        have : orient2 c₀ r₀ b₀ = -orient2 b₀ r₀ c₀ := by simp only [orient2_eq]; ring
        linarith
      exact neg_of_mul_neg_right
        ((h_or_xr b₀).symm ▸ mul_neg_of_pos_of_neg (sub_pos.mpr hxr) hb_cr)
        (sub_pos.mpr hcr₀).le
    have ha_xr_neg : orient2 x r₀ a₀ < 0 := by
      have hlbc : 0 < orient2 l₀ b₀ c₀ := by
        have : orient2 l₀ b₀ c₀ = orient2 l₀ b₀ a₀ + orient2 b₀ c₀ a₀ + orient2 c₀ l₀ a₀ := by
          simp only [orient2_eq]; ring
        linarith
      have hb_cr : orient2 c₀ r₀ b₀ < 0 := by
        have : orient2 c₀ r₀ b₀ = -orient2 b₀ r₀ c₀ := by simp only [orient2_eq]; ring
        linarith
      have hbar : orient2 l₀ b₀ c₀ * orient2 c₀ r₀ a₀ =
          orient2 b₀ c₀ a₀ * orient2 c₀ r₀ l₀ +
          orient2 c₀ l₀ a₀ * orient2 c₀ r₀ b₀ +
          orient2 l₀ b₀ a₀ * orient2 c₀ r₀ c₀ := by
        simp only [orient2_eq]; ring
      rw [orient2_self_outer, mul_zero, add_zero] at hbar
      have ha_cr : orient2 c₀ r₀ a₀ < 0 :=
        neg_of_mul_neg_right
          (by linarith [mul_neg_of_pos_of_neg hbca₀ hl_neg_cr,
            mul_neg_of_pos_of_neg hcla₀ hb_cr])
          hlbc.le
      exact neg_of_mul_neg_right
        ((h_or_xr a₀).symm ▸ mul_neg_of_pos_of_neg (sub_pos.mpr hxr) ha_cr)
        (sub_pos.mpr hcr₀).le
    by_cases hab_col : orient2 x a₀ b₀ = 0
    · have hx_c₀l₀ : orient2 c₀ l₀ x ≤ 0 := by
        have h1 : (l₀ 0 - l'₀ 0) * orient2 c₀ l₀ x = (x 0 - l₀ 0) * orient2 l'₀ l₀ c₀ := by
          rw [orient2_eq] at hx_on_l'l
          simp only [orient2_eq]
          linear_combination -(c₀ 0 - l₀ 0) * hx_on_l'l
        exact nonpos_of_mul_nonpos_right
          (h1.symm ▸ mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hlx).le hc_le)
          (sub_pos.mpr hl'l₀)
      have ha_seg_xb : a₀ ∈ segment ℝ x b₀ := by
        have hx_l₀b₀ : 0 < orient2 l₀ b₀ x := by
          have h1 : (l₀ 0 - l'₀ 0) * orient2 l₀ b₀ x = -(x 0 - l₀ 0) * orient2 l'₀ l₀ b₀ := by
            rw [orient2_eq] at hx_on_l'l
            simp only [orient2_eq]
            linear_combination (b₀ 0 - l₀ 0) * hx_on_l'l
          have h2 : 0 < -(x 0 - l₀ 0) * orient2 l'₀ l₀ b₀ := by
            have := mul_neg_of_pos_of_neg (sub_pos.mpr hlx) hb_bel; linarith
          exact pos_of_mul_pos_right (h1.symm ▸ h2) (sub_pos.mpr hl'l₀).le
        let t : ℝ := orient2 l₀ b₀ a₀ / orient2 l₀ b₀ x
        have ht_pos : 0 < t := div_pos hlba₀ hx_l₀b₀
        have ha_eq : a₀ = t • x + (1 - t) • b₀ := by
          have h_id0 : orient2 l₀ b₀ x * (a₀ 0 - b₀ 0) = orient2 l₀ b₀ a₀ * (x 0 - b₀ 0) := by
            rw [orient2_eq] at hab_col
            simp only [orient2_eq]
            linear_combination -(b₀ 0 - l₀ 0) * hab_col
          have h_id1 : orient2 l₀ b₀ x * (a₀ 1 - b₀ 1) = orient2 l₀ b₀ a₀ * (x 1 - b₀ 1) := by
            rw [orient2_eq] at hab_col
            simp only [orient2_eq]
            linear_combination -(b₀ 1 - l₀ 1) * hab_col
          apply pt_ext <;>
            (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t];
             field_simp [hx_l₀b₀.ne'];
             linarith [h_id0, h_id1])
        have h1t_pos : 0 < 1 - t := by
          have hlin : orient2 c₀ l₀ a₀ =
              t * orient2 c₀ l₀ x + (1 - t) * orient2 c₀ l₀ b₀ := by
            rw [ha_eq]
            simp only [orient2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hpos : 0 < (1 - t) * orient2 c₀ l₀ b₀ := by
            linarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le hx_c₀l₀]
          exact pos_of_mul_pos_left hpos hclb₀.le
        exact ⟨t, 1 - t, ht_pos.le, h1t_pos.le, by ring, ha_eq.symm⟩
      refine ⟨x, [b₀], by simp, hl_seg, hlx, hxr, ?_, ?_, hnc_lxr₀ x (hl'l₀.trans hlx) hxr,
        ?_, by simp, ?_, ?_, ?_⟩
      · intro u hu; simp only [List.mem_singleton] at hu; subst u
        refine ⟨hlb₀, hbr₀, fun hEq ↦ ?_⟩
        rw [hEq, orient2_self_right] at hb_l'x_neg; exact lt_irrefl 0 hb_l'x_neg
      · intro u hu; simp only [List.mem_singleton] at hu; subst u
        exact (segmentsNoncrossing_of_orient2_ne_zero_shared (u := x) (v₁ := l'₀) (v₂ := b₀) (by
          have : orient2 x l'₀ b₀ = -orient2 l'₀ x b₀ := orient2_swap_ab l'₀ x b₀
          linarith)).2.swap_left
      · intro u hu; simp only [List.mem_singleton] at hu; subst u
        exact (segmentsNoncrossing_of_orient2_ne_zero_shared hb_xr_neg.ne).2
      · exact Or.inr (by simp [ha_seg_xb])
      · exact Or.inr (by simp [right_mem_segment ℝ x b₀])
      · exact Or.inl (Or.inr hc_seg)
    · refine ⟨x, [a₀, b₀], by simp, hl_seg, hlx, hxr, ?_, ?_, hnc_lxr₀ x (hl'l₀.trans hlx) hxr,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · refine ⟨hla₀, har₀, fun hEq ↦ ?_⟩
          rw [hEq, orient2_self_right] at ha_l'x_neg; exact lt_irrefl 0 ha_l'x_neg
        · refine ⟨hlb₀, hbr₀, fun hEq ↦ ?_⟩
          rw [hEq, orient2_self_right] at hb_l'x_neg; exact lt_irrefl 0 hb_l'x_neg
      · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact (segmentsNoncrossing_of_orient2_ne_zero_shared (u := x) (v₁ := l'₀) (v₂ := u) (by
            have : orient2 x l'₀ u = -orient2 l'₀ x u := orient2_swap_ab l'₀ x u
            linarith)).2.swap_left
        · exact (segmentsNoncrossing_of_orient2_ne_zero_shared (u := x) (v₁ := l'₀) (v₂ := u) (by
            have : orient2 x l'₀ u = -orient2 l'₀ x u := orient2_swap_ab l'₀ x u
            linarith)).2.swap_left
      · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact (segmentsNoncrossing_of_orient2_ne_zero_shared ha_xr_neg.ne).2
        · exact (segmentsNoncrossing_of_orient2_ne_zero_shared hb_xr_neg.ne).2
      · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
          IsEmpty.forall_iff, List.Pairwise.nil, and_true]
        exact ⟨(segmentsNoncrossing_of_orient2_ne_zero_shared hab_col).2, fun _ ↦ trivial⟩
      · exact Or.inr (by simp [right_mem_segment ℝ x a₀])
      · exact Or.inr (by simp [right_mem_segment ℝ x b₀])
      · exact Or.inl (Or.inr hc_seg)
  · -- **Subcase 3a(ii)**: `orient2 l'₀ l₀ b₀ < 0 < orient2 l'₀ l₀ c₀` and `orient2 l'₀ l₀ a₀ ≤ 0`.
    have hD_pos : 0 < cross2 (l₀ - l'₀) (a₀ - b₀) := by
      have hEq : cross2 (l₀ - l'₀) (a₀ - b₀) = orient2 l'₀ l₀ a₀ - orient2 l'₀ l₀ b₀ := by
        simp only [cross2_eq, orient2_eq, PiLp.sub_apply]; ring
      have hlbc : 0 < orient2 l₀ b₀ c₀ := by
        have : orient2 l₀ b₀ c₀ = orient2 l₀ b₀ a₀ + orient2 b₀ c₀ a₀ + orient2 c₀ l₀ a₀ := by
          simp only [orient2_eq]; ring
        linarith
      have hbar : orient2 l₀ b₀ c₀ * orient2 l'₀ l₀ a₀ =
          orient2 b₀ c₀ a₀ * orient2 l'₀ l₀ l₀ +
          orient2 c₀ l₀ a₀ * orient2 l'₀ l₀ b₀ +
          orient2 l₀ b₀ a₀ * orient2 l'₀ l₀ c₀ := by
        simp only [orient2_eq]; ring
      rw [orient2_self_right, mul_zero, zero_add] at hbar
      have hlt_ab : orient2 l'₀ l₀ b₀ < orient2 l'₀ l₀ a₀ := by
        have h1 : orient2 l₀ b₀ c₀ * (orient2 l'₀ l₀ a₀ - orient2 l'₀ l₀ b₀) =
            -(orient2 l₀ b₀ a₀ + orient2 b₀ c₀ a₀) * orient2 l'₀ l₀ b₀ +
            orient2 l₀ b₀ a₀ * orient2 l'₀ l₀ c₀ := by
          have hsum : orient2 l₀ b₀ c₀ =
              orient2 l₀ b₀ a₀ + orient2 b₀ c₀ a₀ + orient2 c₀ l₀ a₀ := by
            simp only [orient2_eq]; ring
          linear_combination hbar - orient2 l'₀ l₀ b₀ * hsum
        have h2 : 0 < -(orient2 l₀ b₀ a₀ + orient2 b₀ c₀ a₀) * orient2 l'₀ l₀ b₀ := by
          have := mul_neg_of_pos_of_neg (add_pos hlba₀ hbca₀) hb_bel; linarith
        have h3 : 0 < orient2 l₀ b₀ a₀ * orient2 l'₀ l₀ c₀ := mul_pos hlba₀ hc_pos
        exact sub_pos.mp (pos_of_mul_pos_right (h1.symm ▸ add_pos h2 h3) hlbc.le)
      linarith
    let x := lineInter l'₀ l₀ b₀ a₀
    have hx_on_l'l : orient2 l'₀ l₀ x = 0 := orient2_lineInter_left _ _ _ _
    have hcross_eq : cross2 (b₀ - l'₀) (l₀ - l'₀) = -orient2 l'₀ l₀ b₀ := by
      simp only [cross2_eq, orient2_eq, PiLp.sub_apply]; ring
    have hD_eq : cross2 (l₀ - l'₀) (a₀ - b₀) = orient2 l'₀ l₀ a₀ - orient2 l'₀ l₀ b₀ := by
      simp only [cross2_eq, orient2_eq, PiLp.sub_apply]; ring
    let t : ℝ := (-orient2 l'₀ l₀ b₀) / (orient2 l'₀ l₀ a₀ - orient2 l'₀ l₀ b₀)
    have hx_ba_form : x = b₀ + t • (a₀ - b₀) := by
      rw [show x = lineInter l'₀ l₀ b₀ a₀ from rfl, lineInter_eq_right hD_pos.ne',
        hcross_eq, hD_eq]
    have ht_ge1 : 1 ≤ t := by
      rw [show t = (-orient2 l'₀ l₀ b₀) / (orient2 l'₀ l₀ a₀ - orient2 l'₀ l₀ b₀) from rfl,
        one_le_div (by linarith)]
      linarith
    have ht_pos : 0 < t := by linarith
    have ha_seg_bx : a₀ ∈ segment ℝ x b₀ := by
      refine ⟨1 / t, 1 - 1 / t, by positivity, ?_, by ring, ?_⟩
      · have : 1 / t ≤ 1 := (div_le_one ht_pos).mpr ht_ge1
        linarith
      · rw [hx_ba_form]
        have hne1 : orient2 l'₀ l₀ b₀ ≠ 0 := hb_bel.ne
        have hne2 : orient2 l'₀ l₀ a₀ - orient2 l'₀ l₀ b₀ ≠ 0 := by linarith
        apply pt_ext <;>
          (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, t];
           field_simp; ring)
    have hx_l₀b₀ : 0 < orient2 l₀ b₀ x := by
      have hEq : orient2 l₀ b₀ x = t * orient2 l₀ b₀ a₀ := by
        rw [hx_ba_form]; simp only [orient2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul, t]; ring
      rw [hEq]; exact mul_pos ht_pos hlba₀
    have hx_b₀c₀ : 0 < orient2 b₀ c₀ x := by
      have hEq : orient2 b₀ c₀ x = t * orient2 b₀ c₀ a₀ := by
        rw [hx_ba_form]; simp only [orient2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul, t]; ring
      rw [hEq]; exact mul_pos ht_pos hbca₀
    have hlx : l₀ 0 < x 0 := by
      have h1 : (l₀ 0 - l'₀ 0) * orient2 l₀ b₀ x = -(x 0 - l₀ 0) * orient2 l'₀ l₀ b₀ := by
        rw [orient2_eq] at hx_on_l'l
        simp only [orient2_eq]
        linear_combination (b₀ 0 - l₀ 0) * hx_on_l'l
      have h2 : (x 0 - l₀ 0) * (-orient2 l'₀ l₀ b₀) = (l₀ 0 - l'₀ 0) * orient2 l₀ b₀ x := by
        linarith
      exact sub_pos.mp (pos_of_mul_pos_left
        (h2 ▸ mul_pos (sub_pos.mpr hl'l₀) hx_l₀b₀) (by linarith))
    have hx_c₀l₀ : 0 < orient2 c₀ l₀ x := by
      have h2 : (l₀ 0 - l'₀ 0) * orient2 c₀ l₀ x = (x 0 - l₀ 0) * orient2 l'₀ l₀ c₀ := by
        rw [orient2_eq] at hx_on_l'l
        simp only [orient2_eq]
        linear_combination -(c₀ 0 - l₀ 0) * hx_on_l'l
      exact pos_of_mul_pos_right
        (h2.symm ▸ mul_pos (sub_pos.mpr hlx) hc_pos) (sub_pos.mpr hl'l₀).le
    have hxr : x 0 < r₀ 0 := by
      have hlbc : 0 < orient2 l₀ b₀ c₀ := by
        have : orient2 l₀ b₀ c₀ = orient2 l₀ b₀ x + orient2 b₀ c₀ x + orient2 c₀ l₀ x := by
          simp only [orient2_eq]; ring
        linarith
      have hbar : orient2 l₀ b₀ c₀ * x 0 =
          orient2 b₀ c₀ x * l₀ 0 + orient2 c₀ l₀ x * b₀ 0 + orient2 l₀ b₀ x * c₀ 0 := by
        simp only [orient2_eq]; ring
      have hsum : orient2 l₀ b₀ c₀ = orient2 b₀ c₀ x + orient2 c₀ l₀ x + orient2 l₀ b₀ x := by
        simp only [orient2_eq]; ring
      have hlr₀ : l₀ 0 < r₀ 0 := hlb₀.trans hbr₀
      have hdiff : orient2 l₀ b₀ c₀ * (r₀ 0 - x 0) =
          orient2 b₀ c₀ x * (r₀ 0 - l₀ 0) + orient2 c₀ l₀ x * (r₀ 0 - b₀ 0) +
          orient2 l₀ b₀ x * (r₀ 0 - c₀ 0) := by
        linear_combination -hbar + r₀ 0 * hsum
      have hpos_r : 0 < orient2 b₀ c₀ x * (r₀ 0 - l₀ 0) + orient2 c₀ l₀ x * (r₀ 0 - b₀ 0) +
          orient2 l₀ b₀ x * (r₀ 0 - c₀ 0) :=
        add_pos (add_pos (mul_pos hx_b₀c₀ (sub_pos.mpr hlr₀))
          (mul_pos hx_c₀l₀ (sub_pos.mpr hbr₀))) (mul_pos hx_l₀b₀ (sub_pos.mpr hcr₀))
      exact sub_pos.mp (pos_of_mul_pos_right (hdiff ▸ hpos_r) hlbc.le)
    have hl_seg : l₀ ∈ segment ℝ l'₀ x :=
      mem_segment_of_orient2_zero hl'l₀.le hlx.le (hl'l₀.trans hlx)
        (by rw [orient2_swap_bc, hx_on_l'l, neg_zero])
    have h_or_l'x : ∀ z, (l₀ 0 - l'₀ 0) * orient2 l'₀ x z =
        (x 0 - l'₀ 0) * orient2 l'₀ l₀ z := fun z ↦ by
      rw [orient2_eq] at hx_on_l'l
      simp only [orient2_eq]
      linear_combination -(z 0 - l'₀ 0) * hx_on_l'l
    have hb_l'x : orient2 l'₀ x b₀ < 0 :=
      neg_of_mul_neg_right
        ((h_or_l'x b₀).symm ▸ mul_neg_of_pos_of_neg (sub_pos.mpr (hl'l₀.trans hlx)) hb_bel)
        (sub_pos.mpr hl'l₀).le
    have hc_l'x : 0 < orient2 l'₀ x c₀ :=
      pos_of_mul_pos_right
        ((h_or_l'x c₀).symm ▸ mul_pos (sub_pos.mpr (hl'l₀.trans hlx)) hc_pos)
        (sub_pos.mpr hl'l₀).le
    have hxbr_ne : orient2 x r₀ b₀ ≠ 0 := by
      have hEq : orient2 x r₀ b₀ = t * orient2 a₀ r₀ b₀ := by
        rw [hx_ba_form]; simp only [orient2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul, t]; ring
      rw [hEq]
      refine mul_ne_zero ht_pos.ne' ?_
      have hgen_or₀ := inGeneralPosition_iff_orient2_ne_zero.mp hgen₀
      exact hgen_or₀ a₀ (by simp) r₀ (by simp) b₀ (by simp)
        (fun h ↦ har₀.ne (congrArg (· 0) h))
        (fun h ↦ by rw [h, orient2_self_right] at hlba₀; exact lt_irrefl 0 hlba₀)
        (fun h ↦ hbr₀.ne' (congrArg (· 0) h))
    by_cases hxcr_col : orient2 x r₀ c₀ = 0
    · have hr_bc_neg : orient2 b₀ c₀ r₀ < 0 := by
        have : orient2 b₀ c₀ r₀ = -orient2 b₀ r₀ c₀ := by simp only [orient2_eq]; ring
        linarith
      have hc_seg_xr : c₀ ∈ segment ℝ x r₀ := by
        let s : ℝ := (-orient2 b₀ c₀ r₀) / (orient2 b₀ c₀ x - orient2 b₀ c₀ r₀)
        have hden_pos : 0 < orient2 b₀ c₀ x - orient2 b₀ c₀ r₀ := by linarith
        have hs_pos : 0 < s := div_pos (by linarith) hden_pos
        have h1s_pos : 0 < 1 - s := by
          have : s < 1 := (div_lt_one hden_pos).mpr (by linarith)
          linarith
        refine ⟨s, 1 - s, hs_pos.le, h1s_pos.le, by ring, ?_⟩
        have h_id0 : (orient2 b₀ c₀ x - orient2 b₀ c₀ r₀) * (c₀ 0 - r₀ 0) =
            (-orient2 b₀ c₀ r₀) * (x 0 - r₀ 0) := by
          rw [orient2_eq] at hxcr_col
          simp only [orient2_eq]
          linear_combination (c₀ 0 - b₀ 0) * hxcr_col
        have h_id1 : (orient2 b₀ c₀ x - orient2 b₀ c₀ r₀) * (c₀ 1 - r₀ 1) =
            (-orient2 b₀ c₀ r₀) * (x 1 - r₀ 1) := by
          rw [orient2_eq] at hxcr_col
          simp only [orient2_eq]
          linear_combination (c₀ 1 - b₀ 1) * hxcr_col
        apply pt_ext <;>
          (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s];
           field_simp [hden_pos.ne'];
           linarith [h_id0, h_id1])
      refine ⟨x, [b₀], by simp, hl_seg, hlx, hxr, ?_, ?_, hnc_lxr₀ x (hl'l₀.trans hlx) hxr,
        ?_, by simp, ?_, ?_, ?_⟩
      · intro u hu; simp only [List.mem_singleton] at hu; subst u
        refine ⟨hlb₀, hbr₀, fun hEq ↦ ?_⟩
        rw [hEq, orient2_self_right] at hb_l'x; exact lt_irrefl 0 hb_l'x
      · intro u hu; simp only [List.mem_singleton] at hu; subst u
        exact (segmentsNoncrossing_of_orient2_ne_zero_shared (u := x) (v₁ := l'₀) (v₂ := b₀) (by
          have : orient2 x l'₀ b₀ = -orient2 l'₀ x b₀ := orient2_swap_ab l'₀ x b₀
          linarith)).2.swap_left
      · intro u hu; simp only [List.mem_singleton] at hu; subst u
        exact (segmentsNoncrossing_of_orient2_ne_zero_shared hxbr_ne).2
      · exact Or.inr (by simp [ha_seg_bx])
      · exact Or.inr (by simp [right_mem_segment ℝ x b₀])
      · exact Or.inl (Or.inr hc_seg_xr)
    · refine ⟨x, [b₀, c₀], by simp, hl_seg, hlx, hxr, ?_, ?_, hnc_lxr₀ x (hl'l₀.trans hlx) hxr,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · refine ⟨hlb₀, hbr₀, fun hEq ↦ ?_⟩
          rw [hEq, orient2_self_right] at hb_l'x; exact lt_irrefl 0 hb_l'x
        · refine ⟨hlc₀, hcr₀, fun hEq ↦ ?_⟩
          rw [hEq, orient2_self_right] at hc_l'x; exact lt_irrefl 0 hc_l'x
      · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact (segmentsNoncrossing_of_orient2_ne_zero_shared (u := x) (v₁ := l'₀) (v₂ := u) (by
            have : orient2 x l'₀ u = -orient2 l'₀ x u := orient2_swap_ab l'₀ x u
            linarith)).2.swap_left
        · exact (segmentsNoncrossing_of_orient2_ne_zero_shared (u := x) (v₁ := l'₀) (v₂ := u) (by
            have : orient2 x l'₀ u = -orient2 l'₀ x u := orient2_swap_ab l'₀ x u
            linarith)).2.swap_left
      · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact (segmentsNoncrossing_of_orient2_ne_zero_shared hxbr_ne).2
        · exact (segmentsNoncrossing_of_orient2_ne_zero_shared hxcr_col).2
      · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
          IsEmpty.forall_iff, List.Pairwise.nil, and_true]
        refine ⟨(segmentsNoncrossing_of_orient2_ne_zero_shared (u := x) (v₁ := b₀) (v₂ := c₀)
          ?_).2, fun _ ↦ trivial⟩
        have : orient2 x b₀ c₀ = orient2 b₀ c₀ x := (orient2_cycle x b₀ c₀).symm
        linarith
      · exact Or.inr (by simp [ha_seg_bx])
      · exact Or.inr (by simp [right_mem_segment ℝ x b₀])
      · exact Or.inr (by simp [right_mem_segment ℝ x c₀])

/-- **Split-quad extended-star lemma (`main.tex:393-399`)**:
Given a strictly convex CCW quadrilateral `(l, b, r, c)` with `l 0 < {a, b, c} 0 < r 0`,
`a` strictly inside `△ l b c`, `{l, a, b, c, r}` in general position, and an incoming point `l'`
with `l' 0 < l 0`, produces a star center `x` on the ray `l' → l` (`l ∈ segment ℝ l' x`,
`l 0 < x 0 < r 0`) and a list of `≤ 2` extra leaves `U` (besides `r`), all with `x`-coordinate
`< r 0`, such that the segments `(l', x), (x, r)` and `(x, u)` (`u ∈ U`) are pairwise noncrossing
and cover `{l, a, b, c, r}`. -/
theorem split_quad_ray_star {l' l a b c r : EuclideanSpace ℝ (Fin 2)}
    (hgen : InGeneralPosition {l, a, b, c, r})
    (hl'l : l' 0 < l 0) (hla : l 0 < a 0) (har : a 0 < r 0)
    (hlb : l 0 < b 0) (hbr : b 0 < r 0) (hlc : l 0 < c 0) (hcr : c 0 < r 0)
    (hlbr : 0 < orient2 l b r) (hbrc : 0 < orient2 b r c)
    (hrcl : 0 < orient2 r c l) (hclb : 0 < orient2 c l b)
    (hlba : 0 < orient2 l b a) (hbca : 0 < orient2 b c a) (hcla : 0 < orient2 c l a) :
    ∃ (x : EuclideanSpace ℝ (Fin 2)) (U : List (EuclideanSpace ℝ (Fin 2))),
      U.length ≤ 2 ∧
      l ∈ segment ℝ l' x ∧ l 0 < x 0 ∧ x 0 < r 0 ∧
      (∀ u ∈ U, l 0 < u 0 ∧ u 0 < r 0 ∧ u ≠ x) ∧
      (∀ u ∈ U, SegmentsNoncrossing l' x x u) ∧
      SegmentsNoncrossing l' x x r ∧
      (∀ u ∈ U, SegmentsNoncrossing x r x u) ∧
      U.Pairwise (fun u v ↦ SegmentsNoncrossing x u x v) ∧
      a ∈ segment ℝ l' x ∪ segment ℝ x r ∪ ⋃ u ∈ U, segment ℝ x u ∧
      b ∈ segment ℝ l' x ∪ segment ℝ x r ∪ ⋃ u ∈ U, segment ℝ x u ∧
      c ∈ segment ℝ l' x ∪ segment ℝ x r ∪ ⋃ u ∈ U, segment ℝ x u := by
  by_cases hcond : orient2 l' l b < 0 ∧
      (orient2 l' l c ≤ 0 ∨ (0 < orient2 l' l c ∧ orient2 l' l a ≤ 0))
  · exact split_quad_ray_star_core hgen hl'l hla har hlb hbr hlc hcr hlbr hbrc hrcl hclb hlba
      hbca hcla hcond.1 hcond.2
  · have hcond_ref : orient2 (reflectY l') (reflectY l) (reflectY c) < 0 ∧
        (orient2 (reflectY l') (reflectY l) (reflectY b) ≤ 0 ∨
          (0 < orient2 (reflectY l') (reflectY l) (reflectY b) ∧
            orient2 (reflectY l') (reflectY l) (reflectY a) ≤ 0)) := by
      simp only [orient2_reflectY]
      have hrel : (l 0 - l' 0) * orient2 c l b =
          (b 0 - l 0) * orient2 l' l c - (c 0 - l 0) * orient2 l' l b := by
        simp only [orient2_eq]; ring
      have hpos_lhs : 0 < (l 0 - l' 0) * orient2 c l b := mul_pos (sub_pos.mpr hl'l) hclb
      by_cases hb0 : orient2 l' l b < 0
      · push Not at hcond
        have hc_gt : 0 < orient2 l' l c := by have := hcond hb0; linarith
        have ha_gt : 0 < orient2 l' l a := (hcond hb0).2 hc_gt
        exact ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
      · push Not at hb0
        have hc_gt : 0 < orient2 l' l c := by
          have h1 : 0 < (b 0 - l 0) * orient2 l' l c := by
            linarith [mul_nonneg (sub_pos.mpr hlc).le hb0]
          exact pos_of_mul_pos_right h1 (sub_pos.mpr hlb).le
        exact ⟨by linarith, Or.inl (by linarith)⟩
    have hgen_ref :
        InGeneralPosition {reflectY l, reflectY a, reflectY c, reflectY b, reflectY r} := by
      have himg : ({reflectY l, reflectY a, reflectY c, reflectY b, reflectY r} : Finset _) =
          ({l, a, b, c, r} : Finset _).image reflectY := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact ⟨l, by simp, rfl⟩
          · exact ⟨a, by simp, rfl⟩
          · exact ⟨c, by simp, rfl⟩
          · exact ⟨b, by simp, rfl⟩
          · exact ⟨r, by simp, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp
      rw [himg]; exact inGeneralPosition_image_equiv reflectY hgen
    have hor_ref : ∀ p q s, orient2 (reflectY p) (reflectY q) (reflectY s) = -orient2 p q s :=
      orient2_reflectY
    obtain ⟨x', U', hUlen, hl_seg', hlx', hxr', hU_bds, hU_l'x, h_lxr', hU_xr, hU_pw,
        ha', hc', hb'⟩ :=
      split_quad_ray_star_core (l'₀ := reflectY l') (l₀ := reflectY l) (a₀ := reflectY a)
        (b₀ := reflectY c) (c₀ := reflectY b) (r₀ := reflectY r)
        hgen_ref (by simpa using hl'l) (by simpa using hla) (by simpa using har)
        (by simpa using hlc) (by simpa using hcr) (by simpa using hlb) (by simpa using hbr)
        (by rw [hor_ref]; have : orient2 l c r = -orient2 r c l := by simp only [orient2_eq]; ring
            linarith)
        (by rw [hor_ref]; have : orient2 c r b = -orient2 b r c := by simp only [orient2_eq]; ring
            linarith)
        (by rw [hor_ref]; have : orient2 r b l = -orient2 l b r := by simp only [orient2_eq]; ring
            linarith)
        (by rw [hor_ref]; have : orient2 b l c = -orient2 c l b := by simp only [orient2_eq]; ring
            linarith)
        (by rw [hor_ref]; have : orient2 l c a = -orient2 c l a := by simp only [orient2_eq]; ring
            linarith)
        (by rw [hor_ref]; have : orient2 c b a = -orient2 b c a := by simp only [orient2_eq]; ring
            linarith)
        (by rw [hor_ref]; have : orient2 b l a = -orient2 l b a := by simp only [orient2_eq]; ring
            linarith)
        hcond_ref.1 hcond_ref.2
    let x := reflectY x'
    let U := U'.map reflectY
    have hmap_seg : ∀ u v z, z ∈ segment ℝ u v →
        reflectY z ∈ segment ℝ (reflectY u) (reflectY v) := by
      rintro u v z ⟨s, t, hs, ht, hst, rfl⟩
      exact ⟨s, t, hs, ht, hst, by simp [map_add, map_smul]⟩
    have hmap_nc : ∀ u₁ v₁ u₂ v₂, SegmentsNoncrossing u₁ v₁ u₂ v₂ →
        SegmentsNoncrossing (reflectY u₁) (reflectY v₁) (reflectY u₂) (reflectY v₂) :=
      fun u₁ v₁ u₂ v₂ h ↦ h.map_affine reflectY.toAffineEquiv.toAffineMap reflectY.injective
    have hcov_back : ∀ z, reflectY z ∈ segment ℝ (reflectY l') x' ∪ segment ℝ x' (reflectY r) ∪
          ⋃ u' ∈ U', segment ℝ x' u' →
        z ∈ segment ℝ l' x ∪ segment ℝ x r ∪ ⋃ u ∈ U, segment ℝ x u := by
      intro z hz
      rcases hz with (h1 | h2) | h3
      · exact Or.inl (Or.inl (by simpa [x] using hmap_seg _ _ _ h1))
      · exact Or.inl (Or.inr (by simpa [x] using hmap_seg _ _ _ h2))
      · rw [Set.mem_iUnion₂] at h3
        rcases h3 with ⟨u', hu', hzu⟩
        refine Or.inr (Set.mem_iUnion₂.mpr ⟨reflectY u', List.mem_map_of_mem hu', ?_⟩)
        simpa [x] using hmap_seg _ _ _ hzu
    refine ⟨x, U, by simpa [U] using hUlen,
      by simpa [x] using hmap_seg _ _ _ hl_seg',
      by simpa [x] using hlx', by simpa [x] using hxr', ?_, ?_,
      by simpa [x] using hmap_nc _ _ _ _ h_lxr', ?_, ?_,
      hcov_back a ha', hcov_back b hb', hcov_back c hc'⟩
    · intro u hu; rcases List.mem_map.mp hu with ⟨u', hu', rfl⟩
      obtain ⟨h1, h2, h3⟩ := hU_bds u' hu'
      exact ⟨by simpa using h1, by simpa using h2, fun hEq ↦ h3 (reflectY.injective hEq)⟩
    · intro u hu; rcases List.mem_map.mp hu with ⟨u', hu', rfl⟩
      simpa [x] using hmap_nc _ _ _ _ (hU_l'x u' hu')
    · intro u hu; rcases List.mem_map.mp hu with ⟨u', hu', rfl⟩
      simpa [x] using hmap_nc _ _ _ _ (hU_xr u' hu')
    · rw [List.pairwise_map]
      exact hU_pw.imp fun h ↦ by simpa [x] using hmap_nc _ _ _ _ h

/-- Helper: attach a list of leaves `U` to vertex `v_att` in `T`, provided all positions in `U` lie
strictly in `{z | l₀ 0 < z 0}` (disjoint from `T` except at `T.pos v_att`), are pairwise noncrossing
with `T` and each other, and end with a distinguished leaf `r` (giving `deg(r) = 1`). -/
theorem add_star_leaves {e : ℕ} (T : GeometricTree (Fin (e + 1)))
    (hnc : T.IsNoncrossing) (v_att : Fin (e + 1)) (_l₀ : ℝ)
    (_hT_le : ∀ u : Fin (e + 1), (T.pos u) 0 ≤ _l₀)
    (_hT_att : (T.pos v_att) 0 ≤ _l₀)
    (U : List (EuclideanSpace ℝ (Fin 2)))
    (hU_new : ∀ p ∈ U, ∀ u : Fin (e + 1), T.pos u ≠ p)
    (hU_nodup : U.Nodup)
    (hU_T : ∀ p ∈ U, ∀ a b : Fin (e + 1), T.graph.Adj a b →
      SegmentsNoncrossing (T.pos a) (T.pos b) (T.pos v_att) p)
    (hU_pw : U.Pairwise (fun p q ↦ SegmentsNoncrossing (T.pos v_att) p (T.pos v_att) q)) :
    ∃ (T' : GeometricTree (Fin (e + U.length + 1))) (v_att' : Fin (e + U.length + 1)),
      T'.IsNoncrossing ∧ T'.pos v_att' = T.pos v_att ∧
      (∀ u : Fin (e + U.length + 1),
        (∃ i : Fin (e + 1), T'.pos u = T.pos i) ∨ T'.pos u ∈ U) ∧
      T'.pointSet = T.pointSet ∪ ⋃ p ∈ U, segment ℝ (T.pos v_att) p ∧
      (∀ a b : Fin (e + U.length + 1), T'.graph.Adj a b →
        (∃ a₀ b₀, T'.pos a = T.pos a₀ ∧ T'.pos b = T.pos b₀ ∧ T.graph.Adj a₀ b₀) ∨
        (T'.pos a = T.pos v_att ∧ T'.pos b ∈ U) ∨
        (T'.pos b = T.pos v_att ∧ T'.pos a ∈ U)) := by
  induction U with
  | nil =>
    refine ⟨T, v_att, hnc, rfl, fun i ↦ Or.inl ⟨i, rfl⟩, by simp,
      fun a b hab ↦ Or.inl ⟨a, b, rfl, rfl, hab⟩⟩
  | cons p U' ih =>
    simp only [List.nodup_cons, List.pairwise_cons] at hU_nodup hU_pw
    have hp_mem : p ∈ p :: U' := List.mem_cons_self
    have hU'_sub : ∀ q ∈ U', q ∈ p :: U' := fun q hq ↦ List.mem_cons_of_mem p hq
    obtain ⟨T1, v1, hnc1, hv1_pos, hverts1, hpts1, hadj1⟩ :=
      ih (fun q hq ↦ hU_new q (hU'_sub q hq)) hU_nodup.2
        (fun q hq ↦ hU_T q (hU'_sub q hq)) hU_pw.2
    have hp_new1 : ∀ u : Fin (e + U'.length + 1), T1.pos u ≠ p := by
      intro u hEq
      rcases hverts1 u with ⟨i, hi⟩ | hmem
      · exact hU_new p hp_mem i (hi.symm.trans hEq)
      · exact hU_nodup.1 (hEq ▸ hmem)
    have hp_seg1 : ∀ a b : Fin (e + U'.length + 1), T1.graph.Adj a b →
        SegmentsNoncrossing (T1.pos a) (T1.pos b) (T1.pos v1) p := by
      intro a b hab
      rw [hv1_pos]
      rcases hadj1 a b hab with ⟨a₀, b₀, ha, hb, hab₀⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rw [ha, hb]; exact hU_T p hp_mem a₀ b₀ hab₀
      · rw [ha]; exact (hU_pw.1 (T1.pos b) hb).symm
      · rw [hb]; exact (hU_pw.1 (T1.pos a) ha).symm.swap_left
    let T2 := T1.addLeaf v1 p
    have hnc2 : T2.IsNoncrossing := hnc1.addLeaf hp_new1 hp_seg1
    refine ⟨T2, v1.castSucc, hnc2, by simpa [T2] using hv1_pos, ?_, ?_, ?_⟩
    · intro u
      refine Fin.lastCases ?_ (fun i ↦ ?_) u
      · exact Or.inr (List.mem_cons.mpr
          (Or.inl (by convert GeometricTree.addLeaf_pos_last T1 v1 p)))
      · simp only [T2, GeometricTree.addLeaf_pos_castSucc]
        rcases hverts1 i with ⟨j, hj⟩ | hmem
        · exact Or.inl ⟨j, hj⟩
        · exact Or.inr (List.mem_cons_of_mem p hmem)
    · rw [GeometricTree.pointSet_addLeaf, hpts1, hv1_pos]
      ext z; simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons]
      constructor
      · rintro ((hz | ⟨q, hq, hzq⟩) | hzp)
        · exact Or.inl hz
        · exact Or.inr ⟨q, Or.inr hq, hzq⟩
        · exact Or.inr ⟨p, Or.inl rfl, hzp⟩
      · rintro (hz | ⟨q, rfl | hq, hzq⟩)
        · exact Or.inl (Or.inl hz)
        · exact Or.inr hzq
        · exact Or.inl (Or.inr ⟨q, hq, hzq⟩)
    · intro a b hab
      rw [GeometricTree.addLeaf_adj_iff] at hab
      rcases hab with ⟨a', b', rfl, rfl, hab'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [T2, GeometricTree.addLeaf_pos_castSucc]
        rcases hadj1 a' b' hab' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h1, List.mem_cons_of_mem p h2⟩)
        · exact Or.inr (Or.inr ⟨h1, List.mem_cons_of_mem p h2⟩)
      · exact Or.inr (Or.inl ⟨by simpa [T2] using hv1_pos, by simp [T2]⟩)
      · exact Or.inr (Or.inr ⟨by simpa [T2] using hv1_pos, by simp [T2]⟩)

end TreeStep

end Papers.arxiv_2303_04350
