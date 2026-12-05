module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Yang, Robert Calderbank,
   "Spatially-Coupled QLDPC Codes", arXiv:2305.00137 (v6), https://arxiv.org/abs/2305.00137,
   DOI: https://doi.org/10.22331/q-2025-04-07-1693. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00137.FlexibleCyclesC6K2

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# Exhaustive `C₆ □ K₂` Simple 8-Cycle Enumeration

Exhaustive classification of all `36 = 6 + 30` unoriented simple 8-cycles in `C₆ □ K₂`:

1. General decomposition of simple cycles with `boxRightLength γ = 2` in `G □ K₂`
   (`boxK2_cycle_decomp`).
2. Proof that every simple 8-cycle in `C₆ □ K₂` equals one of `c6k2RigidSimple i` (`6` cycles)
   or `c6k2FlexSimple k start` (`30` cycles), yielding `c6k2_simple8Cycles_eq` and
   `c6k2_simple8Cycles_card = 36`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00137

section C6K2Exhaustive

private theorem support_boxProdLeft_lift {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (b : W) {a₁ a₂ : V} (w : G.Walk a₁ a₂) :
    (w.boxProdLeft H b).support = w.support.map (fun a ↦ (a, b)) := by
  induction w with
  | nil => rfl
  | @cons u v _ h rest ih =>
    change (u, b) :: (rest.boxProdLeft H b).support = _
    rw [ih]; rfl

private theorem edges_boxProdLeft_lift {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (b : W) {a₁ a₂ : V} (w : G.Walk a₁ a₂) :
    (w.boxProdLeft H b).edges = w.edges.map (Sym2.map fun a ↦ (a, b)) := by
  induction w with
  | nil => rfl
  | @cons u v _ h rest ih =>
    change s((u, b), (v, b)) :: (rest.boxProdLeft H b).edges = _
    rw [ih]; rfl

private theorem length_boxProdLeft_lift {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (b : W) {a₁ a₂ : V} (w : G.Walk a₁ a₂) :
    (w.boxProdLeft H b).length = w.length :=
  SimpleGraph.Walk.length_map _ _

private theorem mem_edges_boxProdLeft_lift {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (b : W) {a₁ a₂ : V} (w : G.Walk a₁ a₂) (e : Sym2 (V × W)) :
    e ∈ (w.boxProdLeft H b).edges ↔
      ∃ e₀ ∈ w.edges, Sym2.map (fun a ↦ (a, b)) e₀ = e := by
  rw [edges_boxProdLeft_lift, List.mem_map]

private theorem walk_append_support_tail {V : Type*} {G : SimpleGraph V} {u v : V}
    (A : G.Walk u v) (B : G.Walk v u) :
    (A.append B).support.tail = A.support.tail ++ B.support.tail := by
  cases A with
  | nil => rfl
  | cons _ A' => simp [SimpleGraph.Walk.support_append]

private theorem walk_append_comm_isCycle {V : Type*} {G : SimpleGraph V} {u v : V}
    {A : G.Walk u v} {B : G.Walk v u} (h : (A.append B).IsCycle) :
    (B.append A).IsCycle := by
  refine isCycle_of_three_le_length_nodup _ ?_ ?_
  · have hlen := h.three_le_length
    simp only [SimpleGraph.Walk.length_append] at hlen ⊢
    omega
  · rw [walk_append_support_tail]
    exact List.perm_append_comm.nodup_iff.mpr (walk_append_support_tail A B ▸ h.support_nodup)

private theorem ofWalk_append_comm {V : Type*} {G : SimpleGraph V} {u v : V}
    (A : G.Walk u v) (B : G.Walk v u) (h : (A.append B).IsCycle) :
    SimpleGraph.SimpleCycle.ofWalk (B.append A) (walk_append_comm_isCycle h) =
      SimpleGraph.SimpleCycle.ofWalk (A.append B) h := by
  ext e
  simp only [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, SimpleGraph.Walk.edges_append,
    List.mem_append]
  exact or_comm

private theorem boxProdLeft_append {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (b : W) {u v w : V} (p₁ : G.Walk u v) (p₂ : G.Walk v w) :
    (p₁.append p₂).boxProdLeft H b = (p₁.boxProdLeft H b).append (p₂.boxProdLeft H b) :=
  SimpleGraph.Walk.map_append _ p₁ p₂

private theorem boxProd_walk_of_right_len_zero {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] :
    ∀ {a₁ a₂ : V} {b₁ b₂ : W} (w : (G □ H).Walk (a₁, b₁) (a₂, b₂)),
      w.ofBoxProdRight.length = 0 →
      ∃ hb : b₁ = b₂, ∃ u : G.Walk a₁ a₂,
        w.copy rfl (Prod.ext rfl hb.symm : (a₂, b₂) = (a₂, b₁)) = u.boxProdLeft H b₁
  | _, _, _, _, .nil, _ => ⟨rfl, .nil, rfl⟩
  | a₁, a₂, b₁, b₂, .cons (v := ⟨y₁, y₂⟩) h rest, hlen => by
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, h2⟩ | ⟨hH, h1⟩
    · have hlen' : rest.ofBoxProdRight.length = 0 := by
        dsimp only at h2; subst h2
        rw [ofBoxProdRight_cons_left h] at hlen
        exact hlen
      obtain ⟨hb, u, hrest⟩ := boxProd_walk_of_right_len_zero rest hlen'
      dsimp only at hG h2 hb hrest ⊢
      subst h2; subst hb
      refine ⟨rfl, .cons hG u, ?_⟩
      change SimpleGraph.Walk.cons h rest =
        SimpleGraph.Walk.cons (SimpleGraph.boxProd_adj_left.mpr hG) (u.boxProdLeft H b₁)
      have hrest' : rest = u.boxProdLeft H b₁ := hrest
      rw [hrest']
    · dsimp only at hH h1; subst h1
      rw [ofBoxProdRight_cons_right h hH, SimpleGraph.Walk.length_cons] at hlen
      omega

private theorem boxProd_walk_split_first_right {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] :
    ∀ {p q : V × W} (w : (G □ H).Walk p q),
      0 < w.ofBoxProdRight.length →
      ∃ (a₁ : V) (b₁ : W) (u : G.Walk p.1 a₁) (hH : H.Adj p.2 b₁)
        (rest : (G □ H).Walk (a₁, b₁) q),
        w = (u.boxProdLeft H p.2).append
          (.cons (SimpleGraph.boxProd_adj_right.mpr hH) rest) ∧
        rest.ofBoxProdRight.length + 1 = w.ofBoxProdRight.length
  | _, _, .nil, hlen => by
    change 0 < SimpleGraph.Walk.nil.length at hlen
    simp at hlen
  | ⟨a₀, b₀⟩, ⟨a₃, b₃⟩, .cons (v := ⟨y₁, y₂⟩) h w', hlen => by
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, h2⟩ | ⟨hH, h1⟩
    · have hw'len : 0 < w'.ofBoxProdRight.length := by
        dsimp only at h2; subst h2
        rw [ofBoxProdRight_cons_left h] at hlen
        exact hlen
      obtain ⟨a₁, b₁, u, hH, rest, hw', hlen'⟩ := boxProd_walk_split_first_right w' hw'len
      dsimp only at hG h2
      subst h2
      refine ⟨a₁, b₁, .cons hG u, hH, rest, ?_, ?_⟩
      · rw [hw']; rfl
      · rw [ofBoxProdRight_cons_left h, hlen']
    · dsimp only at hH h1; subst h1
      refine ⟨a₀, y₂, .nil, hH, w', rfl, ?_⟩
      rw [ofBoxProdRight_cons_right h hH, SimpleGraph.Walk.length_cons]

private theorem walk_support_eq_cons_lift {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) : w.support = u :: w.support.tail := by
  cases w <;> rfl

private theorem isPath_of_boxK2_cycle_left {V : Type*} {G : SimpleGraph V} {x y : V}
    (q₀ : G.Walk x y) (q₁ : G.Walk y x)
    (hw : ((q₀.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0)).append
      (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 0))
        ((q₁.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1)).append
          (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 1)) .nil)))).IsCycle) :
    q₀.IsPath ∧ q₁.IsPath ∧ 0 < q₀.length ∧ 0 < q₁.length := by
  let b₀ := k2Vertex 0
  let b₁ := k2Vertex 1
  let w₀ := q₀.boxProdLeft (tannerGraph ex12bBaseB) b₀
  let w₁ := q₁.boxProdLeft (tannerGraph ex12bBaseB) b₁
  have htail : (w₀.append (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 0))
      (w₁.append (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 1)) .nil)))).support.tail =
      w₀.support.tail ++ w₁.support ++ [(x, b₀)] := by
    rw [walk_append_support_tail, SimpleGraph.Walk.support_cons, List.tail_cons,
      SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.tail_cons, List.append_assoc]
    rfl
  have hnd : (w₀.support.tail ++ w₁.support ++ [(x, b₀)]).Nodup :=
    htail ▸ hw.support_nodup
  have hw1_nd : w₁.support.Nodup :=
    ((List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1)
  have hq1 : q₁.IsPath := by
    refine SimpleGraph.Walk.IsPath.mk' ?_
    rw [support_boxProdLeft_lift] at hw1_nd
    exact List.Nodup.of_map _ hw1_nd
  have hw0_nd : w₀.support.Nodup := by
    have hsub : List.Sublist (w₀.support.tail ++ [(x, b₀)])
        (w₀.support.tail ++ (w₁.support ++ [(x, b₀)])) :=
      List.Sublist.append (List.Sublist.refl _) (List.sublist_append_right _ _)
    have hnd0 : (w₀.support.tail ++ [(x, b₀)]).Nodup := by
      rw [← List.append_assoc] at hsub
      exact hnd.sublist hsub
    have hperm : List.Perm w₀.support (w₀.support.tail ++ [(x, b₀)]) := by
      rw [walk_support_eq_cons_lift w₀]
      exact (List.perm_append_singleton (x, b₀) w₀.support.tail).symm
    exact hperm.nodup_iff.mpr hnd0
  have hq0 : q₀.IsPath := by
    refine SimpleGraph.Walk.IsPath.mk' ?_
    rw [support_boxProdLeft_lift] at hw0_nd
    exact List.Nodup.of_map _ hw0_nd
  have h0pos : 0 < q₀.length := by
    by_contra h0
    have hlen0 : q₀.length = 0 := by omega
    cases q₀ with
    | cons _ _ => simp at hlen0
    | nil =>
      have hedges := hw.isTrail.edges_nodup
      change (SimpleGraph.Walk.nil.append (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 0))
        ((q₁.boxProdLeft (tannerGraph ex12bBaseB) b₁).append
          (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 1)) .nil)))).edges.Nodup at hedges
      rw [SimpleGraph.Walk.nil_append, SimpleGraph.Walk.edges_cons,
        SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
        SimpleGraph.Walk.edges_nil, List.nodup_cons] at hedges
      exact hedges.1 (List.mem_append_right _ (List.mem_singleton.mpr Sym2.eq_swap))
  have h1pos : 0 < q₁.length := by
    by_contra h1
    have hlen0 : q₁.length = 0 := by omega
    cases q₁ with
    | cons _ _ => simp at hlen0
    | nil =>
      have hedges := hw.isTrail.edges_nodup
      change ((q₀.boxProdLeft (tannerGraph ex12bBaseB) b₀).append
        (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 0))
          (SimpleGraph.Walk.nil.append
            (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 1)) .nil)))).edges.Nodup at hedges
      rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
        SimpleGraph.Walk.nil_append, SimpleGraph.Walk.edges_cons,
        SimpleGraph.Walk.edges_nil, List.nodup_append] at hedges
      have hnd2 := hedges.2.1
      rw [List.nodup_cons, List.mem_singleton] at hnd2
      exact hnd2.1 Sym2.eq_swap
  exact ⟨hq0, hq1, h0pos, h1pos⟩

/-- Decomposition of any simple cycle in `G □ K₂` with `boxRightLength γ = 2` into two
internal-vertex-disjoint paths in `G` at `k2Vertex 0` and `k2Vertex 1`. -/
theorem boxK2_cycle_decomp {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (γ : SimpleGraph.SimpleCycle (G □ tannerGraph ex12bBaseB)) (hR2 : boxRightLength γ = 2) :
    ∃ (x y : V) (q₀ : G.Walk x y) (q₁ : G.Walk y x)
      (hw' : ((q₀.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0)).append
        (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 0))
          ((q₁.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1)).append
            (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 1)) .nil)))).IsCycle),
      SimpleGraph.SimpleCycle.ofWalk _ hw' = γ ∧
        q₀.IsPath ∧ q₁.IsPath ∧ 0 < q₀.length ∧ 0 < q₁.length ∧
        q₀.length + q₁.length + 2 = γ.length := by
  classical
  obtain ⟨⟨a₀, b₀⟩, w, hw, rfl⟩ := γ.exists_ofWalk_eq
  rw [boxRightLength_ofWalk] at hR2
  obtain ⟨a₁, b₁, p₀, hH0, rest₁, hw1, hlen1⟩ :=
    boxProd_walk_split_first_right w (by omega)
  obtain ⟨a₂, b₂, p₁, hH1, rest₂, hw2, hlen2⟩ :=
    boxProd_walk_split_first_right rest₁ (by omega)
  obtain ⟨hb2, p₂, hrest2⟩ :=
    boxProd_walk_of_right_len_zero rest₂ (by omega)
  obtain ⟨x₀, rfl⟩ := k2Vertex.surjective b₀
  obtain ⟨x₁, rfl⟩ := k2Vertex.surjective b₁
  have hne01 : x₀ ≠ x₁ := (k2Vertex_adj_iff x₀ x₁).mp hH0
  subst hb2
  fin_cases x₀ <;> fin_cases x₁
  · exact absurd rfl hne01
  · have hrest2' : rest₂ = p₂.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0) := hrest2
    have hw_eq : w =
        ((p₀.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0)).append
          (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 0))
            ((p₁.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1)).append
              (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 1)) .nil)))).append
          (p₂.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0)) := by
      rw [hw1, hw2, hrest2']
      change (p₀.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0)).append
          (.cons (SimpleGraph.boxProd_adj_right.mpr hH0)
            ((p₁.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1)).append
              (.cons (SimpleGraph.boxProd_adj_right.mpr hH1)
                (p₂.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0))))) = _
      simp only [← SimpleGraph.Walk.append_assoc, SimpleGraph.Walk.cons_append,
        SimpleGraph.Walk.nil_append]
    have hcomm := walk_append_comm_isCycle (hw_eq ▸ hw)
    have hw_rot_eq :
        (p₂.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0)).append
          ((p₀.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0)).append
            (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 0))
              ((p₁.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1)).append
                (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 1)) .nil)))) =
        ((p₂.append p₀).boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0)).append
          (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 0))
            ((p₁.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1)).append
              (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 1)) .nil))) := by
      rw [boxProdLeft_append, SimpleGraph.Walk.append_assoc]
    have hw_rot : (((p₂.append p₀).boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0)).append
        (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 0))
          ((p₁.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1)).append
            (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 1)) .nil)))).IsCycle :=
      hw_rot_eq ▸ hcomm
    have hof := ofWalk_append_comm _ _ (hw_eq ▸ hw)
    have hof' : SimpleGraph.SimpleCycle.ofWalk _ hw_rot =
        SimpleGraph.SimpleCycle.ofWalk w hw := by
      calc SimpleGraph.SimpleCycle.ofWalk _ hw_rot
          = SimpleGraph.SimpleCycle.ofWalk _ hcomm := by
            ext e
            simp only [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, hw_rot_eq]
        _ = SimpleGraph.SimpleCycle.ofWalk _ (hw_eq ▸ hw) := hof
        _ = SimpleGraph.SimpleCycle.ofWalk w hw := by
            ext e
            simp only [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, ← hw_eq]
    obtain ⟨hq0, hq1, h0pos, h1pos⟩ := isPath_of_boxK2_cycle_left (p₂.append p₀) p₁ hw_rot
    refine ⟨a₂, a₁, p₂.append p₀, p₁, hw_rot, hof', hq0, hq1, h0pos, h1pos, ?_⟩
    have hlen := SimpleGraph.SimpleCycle.length_ofWalk _ hw_rot
    rw [hof'] at hlen
    simp only [SimpleGraph.Walk.length_append, length_boxProdLeft_lift,
      SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
    rw [SimpleGraph.Walk.length_append]
    omega
  · have hrest2' : rest₂ = p₂.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1) := hrest2
    have hw_eq : w =
        ((p₀.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1)).append
          (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 1)) .nil)).append
          ((p₁.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0)).append
            (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 0))
              (p₂.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1)))) := by
      rw [hw1, hw2, hrest2']
      change (p₀.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1)).append
          (.cons (SimpleGraph.boxProd_adj_right.mpr hH0)
            ((p₁.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0)).append
              (.cons (SimpleGraph.boxProd_adj_right.mpr hH1)
                (p₂.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1))))) = _
      simp only [← SimpleGraph.Walk.append_assoc, SimpleGraph.Walk.cons_append,
        SimpleGraph.Walk.nil_append]
    have hcomm := walk_append_comm_isCycle (hw_eq ▸ hw)
    have hw_rot_eq :
        ((p₁.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0)).append
          (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 0))
            (p₂.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1)))).append
          ((p₀.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1)).append
            (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 1)) .nil)) =
        (p₁.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0)).append
          (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 0))
            (((p₂.append p₀).boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1)).append
              (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 1)) .nil))) := by
      rw [boxProdLeft_append]
      simp only [← SimpleGraph.Walk.append_assoc, SimpleGraph.Walk.cons_append]
    have hw_rot : ((p₁.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0)).append
        (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 0))
          (((p₂.append p₀).boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1)).append
            (.cons (SimpleGraph.boxProd_adj_right.mpr (k2_step 1)) .nil)))).IsCycle :=
      hw_rot_eq ▸ hcomm
    have hof := ofWalk_append_comm _ _ (hw_eq ▸ hw)
    have hof' : SimpleGraph.SimpleCycle.ofWalk _ hw_rot =
        SimpleGraph.SimpleCycle.ofWalk w hw := by
      calc SimpleGraph.SimpleCycle.ofWalk _ hw_rot
          = SimpleGraph.SimpleCycle.ofWalk _ hcomm := by
            ext e
            simp only [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, hw_rot_eq]
        _ = SimpleGraph.SimpleCycle.ofWalk _ (hw_eq ▸ hw) := hof
        _ = SimpleGraph.SimpleCycle.ofWalk w hw := by
            ext e
            simp only [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, ← hw_eq]
    obtain ⟨hq0, hq1, h0pos, h1pos⟩ := isPath_of_boxK2_cycle_left p₁ (p₂.append p₀) hw_rot
    refine ⟨a₁, a₂, p₁, p₂.append p₀, hw_rot, hof', hq0, hq1, h0pos, h1pos, ?_⟩
    have hlen := SimpleGraph.SimpleCycle.length_ofWalk _ hw_rot
    rw [hof'] at hlen
    simp only [SimpleGraph.Walk.length_append, length_boxProdLeft_lift,
      SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
    rw [SimpleGraph.Walk.length_append]
    omega
  · exact absurd rfl hne01

private theorem nodup_of_toFinset_card_eq_length {α : Type*} [DecidableEq α] (l : List α)
    (h : l.toFinset.card = l.length) : l.Nodup := by
  have hsub : l.dedup.Sublist l := List.dedup_sublist l
  have hlen : l.dedup.length = l.length := by simpa [List.card_toFinset] using h
  exact (hsub.eq_of_length hlen) ▸ List.nodup_dedup l

private theorem isCycle_of_closedWalk_len4_card4 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u : V} (w : G.Walk u u) (hlen : w.length = 4)
    (hcard : w.support.toFinset.card = 4) : w.IsCycle := by
  have hsub : w.support.toFinset ⊆ w.support.tail.toFinset := by
    intro v hv
    rw [List.mem_toFinset] at hv ⊢
    cases w with
    | nil => simp at hlen
    | cons h q =>
      rcases List.mem_cons.mp hv with rfl | hv'
      · simp
      · simp [hv']
  have hle := Finset.card_le_card hsub
  have hle2 : w.support.tail.toFinset.card ≤ w.support.tail.length := List.toFinset_card_le _
  have htlen : w.support.tail.length = 4 := by simp [hlen]
  have heq : w.support.tail.toFinset.card = w.support.tail.length := by omega
  exact isCycle_of_three_le_length_nodup w (by omega)
    (nodup_of_toFinset_card_eq_length w.support.tail heq)

private theorem fin6_ofNat_injOn_lt_six_lift {a b : ℕ} (ha : a < 6) (hb : b < 6)
    (heq : Fin.ofNat 6 a = Fin.ofNat 6 b) : a = b := by
  have hval := congrArg Fin.val heq
  simpa [Fin.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hval

private theorem c6k2_mem_rigid_or_flex_of_len2 {γ : SimpleGraph.SimpleCycle
    ((tannerGraph ex12bBaseA) □ (tannerGraph ex12bBaseB))}
    (hγ : γ.length = 8) (hR2 : boxRightLength γ = 2) :
    (∃ i : Fin 6, γ = c6k2RigidSimple i) ∨
      (∃ (k : Fin 5) (start : Fin 6), γ = c6k2FlexSimple k start) := by
  obtain ⟨x', y', q₀, q₁, hw', hγ_eq, hq0, hq1, h0pos, h1pos, hlen_sum⟩ :=
    boxK2_cycle_decomp γ hR2
  rw [hγ] at hlen_sum
  let x := c6Vertex.symm x'
  let y := c6Vertex.symm y'
  have hx : c6Vertex x = x' := c6Vertex.apply_symm_apply x'
  have hy : c6Vertex y = y' := c6Vertex.apply_symm_apply y'
  let q₀' := q₀.copy hx.symm hy.symm
  let q₁' := q₁.copy hy.symm hx.symm
  have hq0_info := c6_isPath_edges_eq_fwd_or_bwd q₀.length q₀'
    (by simpa [q₀'] using hq0) (by simp [q₀']) h0pos
  have hq1_info := c6_isPath_edges_eq_fwd_or_bwd q₁.length q₁'
    (by simpa [q₁'] using hq1) (by simp [q₁']) h1pos
  have hlen_lt0 : q₀.length < 6 := by omega
  have hlen_lt1 : q₁.length < 6 := by omega
  have he_γ : ∀ e : Sym2 ((Fin 3 ⊕ Fin 3) × (Fin 1 ⊕ Fin 1)),
      e ∈ γ.edges ↔
        (∃ e₀ ∈ q₀'.edges, Sym2.map (fun a ↦ (a, k2Vertex 0)) e₀ = e) ∨
        (∃ e₁ ∈ q₁'.edges, Sym2.map (fun a ↦ (a, k2Vertex 1)) e₁ = e) ∨
        e = s((c6Vertex x, k2Vertex 0), (c6Vertex x, k2Vertex 1)) ∨
        e = s((c6Vertex y, k2Vertex 0), (c6Vertex y, k2Vertex 1)) := by
    intro e
    rw [← hγ_eq, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
    simp only [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      mem_edges_boxProdLeft_lift]
    have hq0e : ∀ e₀, e₀ ∈ q₀'.edges ↔ e₀ ∈ q₀.edges := fun e₀ ↦ by simp [q₀']
    have hq1e : ∀ e₁, e₁ ∈ q₁'.edges ↔ e₁ ∈ q₁.edges := fun e₁ ↦ by simp [q₁']
    simp only [hq0e, hq1e, hx, hy]
    constructor
    · rintro (h | h | (h | h))
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (h.trans Sym2.eq_swap)))
    · rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (h.trans Sym2.eq_swap)))
      · exact Or.inr (Or.inl h)
  rcases hq0_info with ⟨hy_eq, he0⟩ | ⟨hy_eq, he0⟩ <;>
    rcases hq1_info with ⟨hx_eq, he1⟩ | ⟨hx_eq, he1⟩
  · right
    let k : Fin 5 := ⟨q₀.length - 1, by omega⟩
    refine ⟨k, x, ?_⟩
    have hk1 : k.val + 1 = q₀.length := by dsimp [k]; omega
    have hk2 : 5 - k.val = q₁.length := by dsimp [k]; omega
    ext e
    rw [he_γ, mem_edges_c6k2FlexSimple_iff]
    simp only [he0, he1, mem_edges_c6FwdPath_iff]
    rw [hy_eq, hk1, hk2]
    constructor
    · rintro (⟨e₀, ⟨t, ht, rfl⟩, rfl⟩ | ⟨e₁, ⟨t, ht, rfl⟩, rfl⟩ | rfl | rfl)
      · exact Or.inl ⟨t, ht, rfl⟩
      · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | rfl)
      · exact Or.inl ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      · exact Or.inr (Or.inl ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  · left
    have hdiff : Fin.ofNat 6 q₀.length - Fin.ofNat 6 q₁.length = 0 := by
      calc Fin.ofNat 6 q₀.length - Fin.ofNat 6 q₁.length
          = ((x + Fin.ofNat 6 q₀.length) - Fin.ofNat 6 q₁.length) - x := by abel
        _ = x - x := by rw [← hy_eq, ← hx_eq]
        _ = 0 := sub_self x
    have h6 : Fin.ofNat 6 q₀.length = Fin.ofNat 6 q₁.length := sub_eq_zero.mp hdiff
    have hq_eq : q₀.length = q₁.length :=
      fin6_ofNat_injOn_lt_six_lift hlen_lt0 hlen_lt1 h6
    have hq0_3 : q₀.length = 3 := by omega
    have hq1_3 : q₁.length = 3 := by omega
    refine ⟨x, ?_⟩
    ext e
    rw [he_γ, mem_edges_c6k2RigidSimple_iff]
    simp only [he0, he1, mem_edges_c6BwdPath_iff_fwd, mem_edges_c6FwdPath_iff]
    have hsub : y - Fin.ofNat 6 q₁.length = x := hx_eq.symm
    rw [hsub, hy_eq, hq0_3, hq1_3]
    constructor
    · rintro (⟨e₀, ⟨t, ht, rfl⟩, rfl⟩ | ⟨e₁, ⟨t, ht, rfl⟩, rfl⟩ | rfl | rfl)
      · exact Or.inl ⟨t, ht, rfl⟩
      · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | rfl)
      · exact Or.inl ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      · exact Or.inr (Or.inl ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  · left
    have hdiff : Fin.ofNat 6 q₁.length - Fin.ofNat 6 q₀.length = 0 := by
      calc Fin.ofNat 6 q₁.length - Fin.ofNat 6 q₀.length
          = ((x - Fin.ofNat 6 q₀.length) + Fin.ofNat 6 q₁.length) - x := by abel
        _ = x - x := by rw [← hy_eq, ← hx_eq]
        _ = 0 := sub_self x
    have h6 : Fin.ofNat 6 q₀.length = Fin.ofNat 6 q₁.length := (sub_eq_zero.mp hdiff).symm
    have hq_eq : q₀.length = q₁.length :=
      fin6_ofNat_injOn_lt_six_lift hlen_lt0 hlen_lt1 h6
    have hq0_3 : q₀.length = 3 := by omega
    have hq1_3 : q₁.length = 3 := by omega
    have hx_y : x = y + Fin.ofNat 6 3 := by rw [hx_eq, hq1_3]
    refine ⟨y, ?_⟩
    ext e
    rw [he_γ, mem_edges_c6k2RigidSimple_iff]
    simp only [he0, he1, mem_edges_c6BwdPath_iff_fwd, mem_edges_c6FwdPath_iff]
    have hsub : x - Fin.ofNat 6 q₀.length = y := hy_eq.symm
    rw [hsub, hx_y, hq0_3, hq1_3]
    constructor
    · rintro (⟨e₀, ⟨t, ht, rfl⟩, rfl⟩ | ⟨e₁, ⟨t, ht, rfl⟩, rfl⟩ | rfl | rfl)
      · exact Or.inl ⟨t, ht, rfl⟩
      · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | rfl)
      · exact Or.inl ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      · exact Or.inr (Or.inl ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
  · right
    let k : Fin 5 := ⟨q₀.length - 1, by omega⟩
    refine ⟨k, y, ?_⟩
    have hk1 : k.val + 1 = q₀.length := by dsimp [k]; omega
    have hk2 : 5 - k.val = q₁.length := by dsimp [k]; omega
    have hx_y : x = y + Fin.ofNat 6 q₀.length := by rw [← hk1, hk1, hy_eq]; abel
    have hsub0 : x - Fin.ofNat 6 q₀.length = y := hy_eq.symm
    have hsub1 : y - Fin.ofNat 6 q₁.length = x := hx_eq.symm
    ext e
    rw [he_γ, mem_edges_c6k2FlexSimple_iff]
    simp only [he0, he1, mem_edges_c6BwdPath_iff_fwd, mem_edges_c6FwdPath_iff, hsub0, hsub1]
    rw [hk1, hk2, hx_y]
    constructor
    · rintro (⟨e₀, ⟨t, ht, rfl⟩, rfl⟩ | ⟨e₁, ⟨t, ht, rfl⟩, rfl⟩ | rfl | rfl)
      · exact Or.inl ⟨t, ht, rfl⟩
      · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | rfl)
      · exact Or.inl ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      · exact Or.inr (Or.inl ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))

/-- Exhaustiveness of the `36 = 6 + 30` simple 8-cycles in `C₆ □ K₂`. -/
theorem c6k2_simple8Cycles_eq :
    (((tannerGraph ex12bBaseA) □ (tannerGraph ex12bBaseB)).allSimpleCycles.filter
      fun γ ↦ γ.length = 8) =
      Finset.univ.image c6k2RigidSimple ∪
        Finset.univ.image (fun p : Fin 5 × Fin 6 ↦ c6k2FlexSimple p.1 p.2) := by
  ext γ
  simp only [Finset.mem_filter, SimpleGraph.mem_allSimpleCycles, true_and,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ, Prod.exists]
  constructor
  · intro hlen
    obtain ⟨p, w, hw, hγ⟩ := γ.exists_ofWalk_eq
    have hsum : w.ofBoxProdLeft.length + w.ofBoxProdRight.length = 8 := by
      rw [← SimpleGraph.Walk.length_boxProd, ← hlen, ← hγ, SimpleGraph.SimpleCycle.length_ofWalk]
    have hevL := tannerWalk_even_length w.ofBoxProdLeft
    have hevR := tannerWalk_even_length w.ofBoxProdRight
    rcases hevR with ⟨kR, hkR⟩
    have hkR_le : kR ≤ 4 := by omega
    interval_cases kR
    · have hR0 : w.ofBoxProdRight.length = 0 := by omega
      have hcardR : w.ofBoxProdRight.support.toFinset.card ≤ 1 := by
        cases hwr : w.ofBoxProdRight with
        | nil => simp
        | cons _ _ => rw [hwr, SimpleGraph.Walk.length_cons] at hR0; omega
      have hcardL : w.ofBoxProdLeft.support.toFinset.card ≤ 6 := by
        calc w.ofBoxProdLeft.support.toFinset.card
            ≤ Fintype.card (Fin 3 ⊕ Fin 3) := Finset.card_le_univ _
          _ = 6 := by decide
      have hle := boxProd_isCycle_length_le_prod_support w hw
      have hlen_w : w.length = 8 := by
        rw [← SimpleGraph.SimpleCycle.length_ofWalk w hw, hγ, hlen]
      nlinarith
    · have hR2 : boxRightLength γ = 2 := by
        rw [← hγ, boxRightLength_ofWalk]; omega
      rcases c6k2_mem_rigid_or_flex_of_len2 hlen hR2 with ⟨i, rfl⟩ | ⟨k, start, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨k, start, rfl⟩
    · have hL4 : w.ofBoxProdLeft.length = 4 := by omega
      have hcardL : w.ofBoxProdLeft.support.toFinset.card ≤ 4 :=
        (closedWalk_support_card_le_length w.ofBoxProdLeft (by omega)).trans (by omega)
      have hcardR : w.ofBoxProdRight.support.toFinset.card ≤ 2 := by
        calc w.ofBoxProdRight.support.toFinset.card
            ≤ Fintype.card (Fin 1 ⊕ Fin 1) := Finset.card_le_univ _
          _ = 2 := by decide
      have hle := boxProd_isCycle_length_le_prod_support w hw
      have hlen_w : w.length = 8 := by
        rw [← SimpleGraph.SimpleCycle.length_ofWalk w hw, hγ, hlen]
      have hcardL_eq : w.ofBoxProdLeft.support.toFinset.card = 4 := by nlinarith
      exact absurd hL4 (c6_no_len4_isCycle w.ofBoxProdLeft
        (isCycle_of_closedWalk_len4_card4 w.ofBoxProdLeft hL4 hcardL_eq))
    · have hL2 : w.ofBoxProdLeft.length = 2 := by omega
      have hcardL : w.ofBoxProdLeft.support.toFinset.card ≤ 2 :=
        (closedWalk_support_card_le_length w.ofBoxProdLeft (by omega)).trans (by omega)
      have hcardR : w.ofBoxProdRight.support.toFinset.card ≤ 2 := by
        calc w.ofBoxProdRight.support.toFinset.card
            ≤ Fintype.card (Fin 1 ⊕ Fin 1) := Finset.card_le_univ _
          _ = 2 := by decide
      have hle := boxProd_isCycle_length_le_prod_support w hw
      have hlen_w : w.length = 8 := by
        rw [← SimpleGraph.SimpleCycle.length_ofWalk w hw, hγ, hlen]
      nlinarith
    · have hL0 : w.ofBoxProdLeft.length = 0 := by omega
      have hcardL : w.ofBoxProdLeft.support.toFinset.card ≤ 1 := by
        cases hwl : w.ofBoxProdLeft with
        | nil => simp
        | cons _ _ => rw [hwl, SimpleGraph.Walk.length_cons] at hL0; omega
      have hcardR : w.ofBoxProdRight.support.toFinset.card ≤ 2 := by
        calc w.ofBoxProdRight.support.toFinset.card
            ≤ Fintype.card (Fin 1 ⊕ Fin 1) := Finset.card_le_univ _
          _ = 2 := by decide
      have hle := boxProd_isCycle_length_le_prod_support w hw
      have hlen_w : w.length = 8 := by
        rw [← SimpleGraph.SimpleCycle.length_ofWalk w hw, hγ, hlen]
      nlinarith
  · rintro (⟨i, rfl⟩ | ⟨k, start, rfl⟩)
    · exact c6k2RigidSimple_length i
    · exact c6k2FlexSimple_length k start

/-- Total count of unoriented simple 8-cycles in `C₆ □ K₂`: `6 + 30 = 36`. -/
theorem c6k2_simple8Cycles_card :
    (((tannerGraph ex12bBaseA) □ (tannerGraph ex12bBaseB)).allSimpleCycles.filter
      fun γ ↦ γ.length = 8).card = 36 := by
  rw [c6k2_simple8Cycles_eq, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ c6k2RigidSimple_injective,
      Finset.card_image_of_injective _ c6k2FlexSimple_injective,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  · rw [Finset.disjoint_left]
    rintro γ h1 h2
    rw [Finset.mem_image] at h1 h2
    rcases h1 with ⟨i, _, rfl⟩
    rcases h2 with ⟨p, _, hp⟩
    exact c6k2RigidSimple_ne_c6k2FlexSimple i p.1 p.2 hp.symm

end C6K2Exhaustive

end Papers.arxiv_2305_00137
