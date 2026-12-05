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

public import Papers.arxiv_2305_00137.FlexibleCyclesC4C4

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

/-!
# Exhaustiveness and `7`-Pattern Classification of Flexible 8-Cycles in `C₄ □ C₄`

Exhaustiveness proof that every simple 8-cycle in `C₄ □ C₄ = tannerGraph ex12aBase □
tannerGraph ex12aBase` projecting to simple cycles in both factors belongs to the `248`-element
`c4c4FlexSimple` family, together with the exact `7`-pattern partitioning
(`16 + 8 + 16 + 32 + 4 + 32 + 16 = 124` per orientation) and the concrete Fig. 6(a)
`{{2, 2}, {0, 0}}` red/blue witness pair.

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_00137

section C4Exhaustive

private theorem walk_eq_copy_of_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u v₁ v₂ : V} (w₁ : G.Walk u v₁) (w₂ : G.Walk u v₂),
      w₁.length = w₂.length →
      (∀ k : ℕ, k ≤ w₁.length → w₁.getVert k = w₂.getVert k) →
      ∃ hv : v₁ = v₂, w₁.copy rfl hv = w₂
  | _, _, _, .nil, .nil, _, _ => ⟨rfl, rfl⟩
  | _, _, _, .nil, .cons _ _, hlen, _ => by simp at hlen
  | _, _, _, .cons _ _, .nil, hlen, _ => by simp at hlen
  | u, v₁, v₂, .cons (v := y₁) h₁ rest₁, .cons (v := y₂) h₂ rest₂, hlen, hget => by
    have hy : y₁ = y₂ := by simpa using hget 1 (by simp)
    subst hy
    have hlen' : rest₁.length = rest₂.length := by simpa using hlen
    have hget' : ∀ k, k ≤ rest₁.length → rest₁.getVert k = rest₂.getVert k := by
      intro k hk
      simpa using hget (k + 1) (by simp; omega)
    obtain ⟨hv, hrest⟩ := walk_eq_copy_of_getVert rest₁ rest₂ hlen' hget'
    subst hv
    have hrest' : rest₁ = rest₂ := hrest
    subst hrest'
    exact ⟨rfl, rfl⟩

private theorem walk_append_support_tail_c4 {V : Type*} {G : SimpleGraph V} {u v : V}
    (A : G.Walk u v) {w : V} (B : G.Walk v w) :
    (A.append B).support.tail = A.support.tail ++ B.support.tail := by
  cases A with
  | nil => rfl
  | cons _ A' => simp [SimpleGraph.Walk.support_append]

private theorem walk_append_comm_isCycle_c4 {V : Type*} {G : SimpleGraph V} {u v : V}
    {A : G.Walk u v} {B : G.Walk v u} (h : (A.append B).IsCycle) :
    (B.append A).IsCycle := by
  refine isCycle_of_three_le_length_nodup _ ?_ ?_
  · have hlen := h.three_le_length
    simp only [SimpleGraph.Walk.length_append] at hlen ⊢
    omega
  · rw [walk_append_support_tail_c4]
    exact List.perm_append_comm.nodup_iff.mpr (walk_append_support_tail_c4 A B ▸ h.support_nodup)

private theorem ofWalk_append_comm_c4 {V : Type*} {G : SimpleGraph V} {u v : V}
    (A : G.Walk u v) (B : G.Walk v u) (h : (A.append B).IsCycle) :
    SimpleGraph.SimpleCycle.ofWalk (B.append A) (walk_append_comm_isCycle_c4 h) =
      SimpleGraph.SimpleCycle.ofWalk (A.append B) h := by
  ext e
  simp only [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, SimpleGraph.Walk.edges_append,
    List.mem_append]
  exact or_comm

private theorem ofBoxProdLeft_reverse {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] :
    ∀ {p q : V × W} (w : (G □ H).Walk p q),
      w.reverse.ofBoxProdLeft = w.ofBoxProdLeft.reverse
  | _, _, .nil => rfl
  | ⟨p1, p2⟩, ⟨q1, q2⟩, .cons (v := ⟨y1, y2⟩) h rest => by
    have ih := ofBoxProdLeft_reverse rest
    rw [SimpleGraph.Walk.reverse_cons, ofBoxProdLeft_append, ih]
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, h2⟩ | ⟨hH, h1⟩
    · dsimp only at hG h2; subst h2
      rw [ofBoxProdLeft_cons_left h hG, SimpleGraph.Walk.reverse_cons,
        ofBoxProdLeft_cons_left h.symm hG.symm]
      rfl
    · dsimp only at hH h1; subst h1
      rw [ofBoxProdLeft_cons_right h, ofBoxProdLeft_cons_right h.symm]
      change rest.ofBoxProdLeft.reverse.append .nil = _
      rw [SimpleGraph.Walk.append_nil]

private theorem ofBoxProdRight_reverse {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] :
    ∀ {p q : V × W} (w : (G □ H).Walk p q),
      w.reverse.ofBoxProdRight = w.ofBoxProdRight.reverse
  | _, _, .nil => rfl
  | ⟨p1, p2⟩, ⟨q1, q2⟩, .cons (v := ⟨y1, y2⟩) h rest => by
    have ih := ofBoxProdRight_reverse rest
    rw [SimpleGraph.Walk.reverse_cons, ofBoxProdRight_append, ih]
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, h2⟩ | ⟨hH, h1⟩
    · dsimp only at hG h2; subst h2
      rw [ofBoxProdRight_cons_left h, ofBoxProdRight_cons_left h.symm]
      change rest.ofBoxProdRight.reverse.append .nil = _
      rw [SimpleGraph.Walk.append_nil]
    · dsimp only at hH h1; subst h1
      rw [ofBoxProdRight_cons_right h hH, SimpleGraph.Walk.reverse_cons,
        ofBoxProdRight_cons_right h.symm hH.symm]
      rfl

private theorem boxProd_walk_of_left_len_zero {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] :
    ∀ {a₁ a₂ : V} {b₁ b₂ : W} (w : (G □ H).Walk (a₁, b₁) (a₂, b₂)),
      w.ofBoxProdLeft.length = 0 →
      ∃ ha : a₁ = a₂, ∃ v : H.Walk b₁ b₂,
        w.copy rfl (Prod.ext ha.symm rfl : (a₂, b₂) = (a₁, b₂)) = v.boxProdRight G a₁
  | _, _, _, _, .nil, _ => ⟨rfl, .nil, rfl⟩
  | a₁, a₂, b₁, b₂, .cons (v := ⟨y₁, y₂⟩) h rest, hlen => by
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, h2⟩ | ⟨hH, h1⟩
    · dsimp only at hG h2; subst h2
      rw [ofBoxProdLeft_cons_left h hG, SimpleGraph.Walk.length_cons] at hlen
      omega
    · have hlen' : rest.ofBoxProdLeft.length = 0 := by
        dsimp only at h1; subst h1
        rw [ofBoxProdLeft_cons_right h] at hlen
        exact hlen
      obtain ⟨ha, v, hrest⟩ := boxProd_walk_of_left_len_zero rest hlen'
      dsimp only at hH h1 ha hrest ⊢
      subst h1; subst ha
      refine ⟨rfl, .cons hH v, ?_⟩
      change SimpleGraph.Walk.cons h rest =
        SimpleGraph.Walk.cons (SimpleGraph.boxProd_adj_right.mpr hH) (v.boxProdRight G a₁)
      have hrest' : rest = v.boxProdRight G a₁ := hrest
      rw [hrest']

private theorem boxProd_walk_split_first_left {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] :
    ∀ {a₀ a₃ : V} {b₀ b₃ : W} (w : (G □ H).Walk (a₀, b₀) (a₃, b₃)),
      0 < w.ofBoxProdLeft.length →
      ∃ (a₁ : V) (b₁ : W) (v : H.Walk b₀ b₁) (hG : G.Adj a₀ a₁)
        (rest : (G □ H).Walk (a₁, b₁) (a₃, b₃)),
        w = (v.boxProdRight G a₀).append
          (.cons (SimpleGraph.boxProd_adj_left.mpr hG) rest) ∧
        rest.ofBoxProdLeft.length + 1 = w.ofBoxProdLeft.length
  | _, _, _, _, .nil, hlen => by
    change 0 < SimpleGraph.Walk.nil.length at hlen
    simp at hlen
  | a₀, a₃, b₀, b₃, .cons (v := ⟨y₁, y₂⟩) h w', hlen => by
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, h2⟩ | ⟨hH, h1⟩
    · dsimp only at hG h2; subst h2
      refine ⟨y₁, b₀, .nil, hG, w', rfl, ?_⟩
      rw [ofBoxProdLeft_cons_left h hG, SimpleGraph.Walk.length_cons]
    · have hw'len : 0 < w'.ofBoxProdLeft.length := by
        dsimp only at h1; subst h1
        rw [ofBoxProdLeft_cons_right h] at hlen
        exact hlen
      obtain ⟨a₁, b₁, v, hG, rest, hw', hlen'⟩ := boxProd_walk_split_first_left w' hw'len
      dsimp only at hH h1
      subst h1
      refine ⟨a₁, b₁, .cons hH v, hG, rest, ?_, ?_⟩
      · rw [hw']; rfl
      · rw [ofBoxProdLeft_cons_right h, hlen']

private theorem c4_isCycle_length_eq_four {u : Fin 2 ⊕ Fin 2}
    (q : (tannerGraph ex12aBase).Walk u u) (hq : q.IsCycle) : q.length = 4 := by
  have hle : q.length ≤ 4 := by
    have h1 := hq.support_nodup.length_le_card
    have hcard : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
    simp only [SimpleGraph.Walk.length_support, List.length_tail, Nat.add_sub_cancel] at h1
    omega
  have hge := hq.three_le_length
  have hev := tannerWalk_even_length q
  rcases hev with ⟨k, hk⟩
  omega

private theorem fin4_four_eq_zero : Fin.ofNat 4 4 = 0 := by decide

private theorem c4_isCycle_eq_dirPath {x : Fin 4}
    (q : (tannerGraph ex12aBase).Walk (c4Vertex x) (c4Vertex x)) (hq : q.IsCycle) :
    ∃ sgn : Bool,
      q = (c4DirPath sgn x 4).copy rfl (by simp) := by
  have hlen := c4_isCycle_length_eq_four q hq
  rcases q with _ | ⟨h01, q1⟩; · simp at hlen
  rcases q1 with _ | ⟨h12, q2⟩; · simp at hlen
  rcases q2 with _ | ⟨h23, q3⟩; · simp at hlen
  rcases q3 with _ | ⟨h30, q4⟩; · simp at hlen
  cases q4 with
  | cons _ _ => simp at hlen
  | nil =>
    rename_i v₁ v₂ v₃
    have hnd : ([v₁, v₂, v₃, c4Vertex x] : List _).Nodup := hq.support_nodup
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, or_false] at hnd
    let x₁ := c4Vertex.symm v₁
    let x₂ := c4Vertex.symm v₂
    let x₃ := c4Vertex.symm v₃
    have hv₁ : c4Vertex x₁ = v₁ := c4Vertex.apply_symm_apply v₁
    have hv₂ : c4Vertex x₂ = v₂ := c4Vertex.apply_symm_apply v₂
    have hv₃ : c4Vertex x₃ = v₃ := c4Vertex.apply_symm_apply v₃
    have hx₂x : x₂ ≠ x := fun h ↦ hnd.2.1.2 (by rw [← hv₂, h])
    have hx₃₁ : x₃ ≠ x₁ := fun h ↦ hnd.1.2.1 (by rw [← hv₁, ← hv₃, h])
    have hadj01 : x₁ = x + 1 ∨ x₁ = x - 1 := (c4Vertex_adj_iff x x₁).mp (hv₁ ▸ h01)
    have hadj12 : x₂ = x₁ + 1 ∨ x₂ = x₁ - 1 :=
      (c4Vertex_adj_iff x₁ x₂).mp (hv₁ ▸ hv₂ ▸ h12)
    have hadj23 : x₃ = x₂ + 1 ∨ x₃ = x₂ - 1 :=
      (c4Vertex_adj_iff x₂ x₃).mp (hv₂ ▸ hv₃ ▸ h23)
    have hcheck : ∀ (sgn : Bool),
        x₁ = x + c4Step sgn → x₂ = x + Fin.ofNat 4 2 * c4Step sgn →
        x₃ = x + Fin.ofNat 4 3 * c4Step sgn →
        SimpleGraph.Walk.cons h01 (.cons h12 (.cons h23 (.cons h30 .nil))) =
          (c4DirPath sgn x 4).copy rfl (by simp) := by
      intro sgn h1 h2 h3
      have hget : ∀ k : ℕ, k ≤ 4 →
          (SimpleGraph.Walk.cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))).getVert k =
            (c4DirPath sgn x 4).getVert k := by
        intro k hk
        rw [c4DirPath_getVert sgn x 4 k hk]
        interval_cases k
        · simp
        · simp [← hv₁, h1]; cases sgn <;> rfl
        · simp [← hv₂, h2]
        · simp [← hv₃, h3]
        · simp
      obtain ⟨hv, heq⟩ := walk_eq_copy_of_getVert
        (SimpleGraph.Walk.cons h01 (.cons h12 (.cons h23 (.cons h30 .nil))))
        (c4DirPath sgn x 4) (by simp) hget
      have hcopy : ∀ {u v w : Fin 2 ⊕ Fin 2} (p : (tannerGraph ex12aBase).Walk u v) (h : v = w),
          (p.copy rfl h).copy rfl h.symm = p := by rintro u v w p rfl; rfl
      rw [← heq]
      exact (hcopy _ hv).symm
    rcases hadj01 with h1 | h1
    · have h2 : x₂ = x + 2 := by
        rcases hadj12 with h2 | h2
        · rw [h2, h1, add_assoc]; rfl
        · exfalso; apply hx₂x; rw [h2, h1, add_sub_cancel_right]
      have h3 : x₃ = x + 3 := by
        rcases hadj23 with h3 | h3
        · rw [h3, h2, add_assoc]; rfl
        · exfalso; apply hx₃₁
          calc x₃ = x + 2 - 1 := by rw [h3, h2]
            _ = x + 1 := by abel
            _ = x₁ := h1.symm
      refine ⟨true, hcheck true ?_ ?_ ?_⟩
      · simpa [c4Step_true] using h1
      · simpa [c4Step_true] using h2
      · simpa [c4Step_true] using h3
    · have h2 : x₂ = x + 2 := by
        rcases hadj12 with h2 | h2
        · exfalso; apply hx₂x; rw [h2, h1, sub_add_cancel]
        · calc x₂ = (x - 1) - 1 := by rw [h2, h1]
            _ = x + 2 := by abel
      have h3 : x₃ = x + 1 := by
        rcases hadj23 with h3 | h3
        · exfalso; apply hx₃₁
          calc x₃ = (x + 2) + 1 := by rw [h3, h2]
            _ = x - 1 := by abel
            _ = x₁ := h1.symm
        · calc x₃ = (x + 2) - 1 := by rw [h3, h2]
            _ = x + 1 := by abel
      refine ⟨false, hcheck false ?_ ?_ ?_⟩
      · rw [h1, c4Step_false]; abel
      · rw [h2, c4Step_false]; rfl
      · rw [h3, c4Step_false]; rfl

private theorem c4_walk_prefix_eq_dirPath {sgn : Bool} {y : Fin 4} {L : ℕ}
    {v : Fin 2 ⊕ Fin 2} (p : (tannerGraph ex12aBase).Walk (c4Vertex y) v)
    (hp : p.length ≤ L)
    (hget : ∀ k : ℕ, k ≤ p.length → p.getVert k = (c4DirPath sgn y L).getVert k) :
    ∃ hv : v = c4Vertex (y + Fin.ofNat 4 p.length * c4Step sgn),
      p.copy rfl hv = c4DirPath sgn y p.length := by
  have hlen : p.length = (c4DirPath sgn y p.length).length := by simp
  have hget' : ∀ k : ℕ, k ≤ p.length →
      p.getVert k = (c4DirPath sgn y p.length).getVert k := by
    intro k hk
    rw [hget k hk, c4DirPath_getVert sgn y L k (hk.trans hp),
      c4DirPath_getVert sgn y p.length k hk]
  exact walk_eq_copy_of_getVert p (c4DirPath sgn y p.length) hlen hget'

private theorem walk_append_getVert_left {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    ∀ k : ℕ, k ≤ p.length → (p.append q).getVert k = p.getVert k := by
  induction p with
  | nil =>
    intro k hk
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    rw [SimpleGraph.Walk.nil_append]
    simp
  | cons h rest ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.getVert_cons_succ,
        SimpleGraph.Walk.length_cons] at hk ⊢
      exact ih q k' (Nat.succ_le_succ_iff.mp hk)

private theorem walk_append_getVert_right {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    ∀ k : ℕ, (p.append q).getVert (p.length + k) = q.getVert k := by
  induction p with
  | nil =>
    intro k
    rw [SimpleGraph.Walk.nil_append, SimpleGraph.Walk.length_nil, Nat.zero_add]
  | cons h rest ih =>
    intro k
    simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.length_cons, Nat.add_assoc,
      Nat.add_comm 1 k]
    change (rest.append q).getVert (rest.length + k) = q.getVert k
    exact ih q k

private theorem c4c4_exists_flex_of_aligned
    {y₀ y₁ y₂ y₃ : Fin 4}
    (q₀ : (tannerGraph ex12aBase).Walk (c4Vertex y₀) (c4Vertex y₁))
    (q₁ : (tannerGraph ex12aBase).Walk (c4Vertex y₁) (c4Vertex y₂))
    (q₂ : (tannerGraph ex12aBase).Walk (c4Vertex y₂) (c4Vertex y₃))
    (q₃ : (tannerGraph ex12aBase).Walk (c4Vertex y₃) (c4Vertex y₀))
    (h₀ : (tannerGraph ex12aBase).Adj (c4Vertex 0) (c4Vertex 1))
    (h₁ : (tannerGraph ex12aBase).Adj (c4Vertex 1) (c4Vertex 2))
    (h₂ : (tannerGraph ex12aBase).Adj (c4Vertex 2) (c4Vertex 3))
    (h₃ : (tannerGraph ex12aBase).Adj (c4Vertex 3) (c4Vertex 0))
    (w : ((tannerGraph ex12aBase) □ (tannerGraph ex12aBase)).Walk
      (c4Vertex 0, c4Vertex y₀) (c4Vertex 0, c4Vertex y₀))
    (hw_eq : w =
      ((q₀.boxProdRight (tannerGraph ex12aBase) (c4Vertex 0)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr h₀) .nil)).append
      (((q₁.boxProdRight (tannerGraph ex12aBase) (c4Vertex 1)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr h₁) .nil)).append
      (((q₂.boxProdRight (tannerGraph ex12aBase) (c4Vertex 2)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr h₂) .nil)).append
      ((q₃.boxProdRight (tannerGraph ex12aBase) (c4Vertex 3)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr h₃) .nil)))))
    (hw : w.IsCycle) (hwR : w.ofBoxProdRight.IsCycle) :
    ∃ (sgn : Bool) (c : C4Comp31),
      SimpleGraph.SimpleCycle.ofWalk w hw = c4c4FlexSimple sgn y₀ c := by
  have hnilR : ∀ a b : Fin 2 ⊕ Fin 2,
      (SimpleGraph.Walk.nil :
        ((tannerGraph ex12aBase) □ (tannerGraph ex12aBase)).Walk (a, b) (a, b)).ofBoxProdRight =
        .nil := fun _ _ ↦ rfl
  have hboxR : ∀ (a : Fin 2 ⊕ Fin 2) {b₁ b₂ : Fin 2 ⊕ Fin 2}
      (q : (tannerGraph ex12aBase).Walk b₁ b₂),
      (q.boxProdRight (tannerGraph ex12aBase) a).ofBoxProdRight = q := by
    intro a b₁ b₂ q
    induction q with
    | nil => rfl
    | @cons u v _ h rest ih =>
      change (SimpleGraph.Walk.cons (SimpleGraph.boxProd_adj_right.mpr h)
        (rest.boxProdRight (tannerGraph ex12aBase) a)).ofBoxProdRight =
        SimpleGraph.Walk.cons h rest
      rw [ofBoxProdRight_cons_right _ h, ih]
  have hwR_eq : w.ofBoxProdRight = q₀.append (q₁.append (q₂.append q₃)) := by
    rw [hw_eq]
    simp only [ofBoxProdRight_append, hboxR, ofBoxProdRight_cons_left, hnilR,
      SimpleGraph.Walk.append_nil]
  have hwR4 : w.ofBoxProdRight.length = 4 := c4_isCycle_length_eq_four w.ofBoxProdRight hwR
  have hsum4 : q₀.length + q₁.length + q₂.length + q₃.length = 4 := by
    have h := hwR4
    rw [hwR_eq, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_append] at h
    omega
  obtain ⟨sgn, hdir⟩ := c4_isCycle_eq_dirPath w.ofBoxProdRight hwR
  have hget_R : ∀ k : ℕ, k ≤ 4 →
      (q₀.append (q₁.append (q₂.append q₃))).getVert k = (c4DirPath sgn y₀ 4).getVert k := by
    intro k _
    rw [← hwR_eq, hdir, walk_getVert_copy]
  have hp0 : ∀ k ≤ q₀.length, q₀.getVert k = (c4DirPath sgn y₀ 4).getVert k := by
    intro k hk
    rw [← walk_append_getVert_left q₀ (q₁.append (q₂.append q₃)) k hk]
    exact hget_R k (by omega)
  obtain ⟨hy1_v, hq0_dir⟩ := c4_walk_prefix_eq_dirPath q₀ (by omega) hp0
  have hy1 : y₁ = y₀ + Fin.ofNat 4 q₀.length * c4Step sgn := c4Vertex.injective hy1_v
  have hp1 : ∀ k ≤ q₁.length, q₁.getVert k =
      (c4DirPath sgn (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn) (4 - q₀.length)).getVert k := by
    intro k hk
    rw [c4DirPath_getVert]
    · have h1 := walk_append_getVert_right q₀ (q₁.append (q₂.append q₃)) k
      rw [walk_append_getVert_left q₁ (q₂.append q₃) k hk] at h1
      rw [← h1, hget_R (q₀.length + k) (by omega),
        c4DirPath_getVert sgn y₀ 4 (q₀.length + k) (by omega)]
      apply congrArg c4Vertex
      rw [fin4_ofNat_add, add_mul, ← add_assoc]
    · omega
  let q₁' : (tannerGraph ex12aBase).Walk
      (c4Vertex (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn)) (c4Vertex y₂) :=
    q₁.copy (congrArg c4Vertex hy1) rfl
  have hlen1' : q₁'.length = q₁.length := SimpleGraph.Walk.length_copy q₁ _ _
  have hp1' : ∀ k ≤ q₁'.length, q₁'.getVert k =
      (c4DirPath sgn (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn) (4 - q₀.length)).getVert k := by
    intro k hk
    rw [hlen1'] at hk
    rw [walk_getVert_copy, hp1 k hk]
  obtain ⟨hy2_v, hq1'_dir⟩ :=
    c4_walk_prefix_eq_dirPath q₁' (by rw [hlen1']; omega) hp1'
  have hy2_v' : c4Vertex y₂ = c4Vertex
      (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn + Fin.ofNat 4 q₁.length * c4Step sgn) :=
    hlen1' ▸ hy2_v
  have hy2 : y₂ = y₀ + Fin.ofNat 4 q₀.length * c4Step sgn +
      Fin.ofNat 4 q₁.length * c4Step sgn := c4Vertex.injective hy2_v'
  have hp2 : ∀ k ≤ q₂.length,
      q₂.getVert k =
        (c4DirPath sgn (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn +
          Fin.ofNat 4 q₁.length * c4Step sgn) (4 - q₀.length - q₁.length)).getVert k := by
    intro k hk
    rw [c4DirPath_getVert]
    · have h1 := walk_append_getVert_right (q₀.append q₁) (q₂.append q₃) k
      have hlen01 : (q₀.append q₁).length = q₀.length + q₁.length :=
        SimpleGraph.Walk.length_append _ _
      rw [hlen01, ← SimpleGraph.Walk.append_assoc] at h1
      rw [walk_append_getVert_left q₂ q₃ k hk] at h1
      rw [← h1, hget_R (q₀.length + q₁.length + k) (by omega),
        c4DirPath_getVert sgn y₀ 4 (q₀.length + q₁.length + k) (by omega)]
      apply congrArg c4Vertex
      rw [fin4_ofNat_add, fin4_ofNat_add, add_mul, add_mul, ← add_assoc, ← add_assoc]
    · omega
  let q₂' : (tannerGraph ex12aBase).Walk
      (c4Vertex (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn +
        Fin.ofNat 4 q₁.length * c4Step sgn)) (c4Vertex y₃) :=
    q₂.copy (congrArg c4Vertex hy2) rfl
  have hlen2' : q₂'.length = q₂.length := SimpleGraph.Walk.length_copy q₂ _ _
  have hp2' : ∀ k ≤ q₂'.length, q₂'.getVert k =
      (c4DirPath sgn (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn +
        Fin.ofNat 4 q₁.length * c4Step sgn) (4 - q₀.length - q₁.length)).getVert k := by
    intro k hk
    rw [hlen2'] at hk
    rw [walk_getVert_copy, hp2 k hk]
  obtain ⟨hy3_v, hq2'_dir⟩ :=
    c4_walk_prefix_eq_dirPath q₂' (by rw [hlen2']; omega) hp2'
  have hy3_v' : c4Vertex y₃ = c4Vertex
      (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn + Fin.ofNat 4 q₁.length * c4Step sgn +
        Fin.ofNat 4 q₂.length * c4Step sgn) := hlen2' ▸ hy3_v
  have hy3 : y₃ = y₀ + Fin.ofNat 4 q₀.length * c4Step sgn + Fin.ofNat 4 q₁.length * c4Step sgn +
      Fin.ofNat 4 q₂.length * c4Step sgn := c4Vertex.injective hy3_v'
  have hp3 : ∀ k ≤ q₃.length,
      q₃.getVert k =
        (c4DirPath sgn (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn +
          Fin.ofNat 4 q₁.length * c4Step sgn +
          Fin.ofNat 4 q₂.length * c4Step sgn) q₃.length).getVert k := by
    intro k hk
    rw [c4DirPath_getVert sgn _ q₃.length k hk]
    have h1 := walk_append_getVert_right (q₀.append (q₁.append q₂)) q₃ k
    have hlen012 : (q₀.append (q₁.append q₂)).length = q₀.length + q₁.length + q₂.length := by
      simp [SimpleGraph.Walk.length_append]; omega
    rw [hlen012, ← SimpleGraph.Walk.append_assoc, ← SimpleGraph.Walk.append_assoc] at h1
    rw [← h1, hget_R (q₀.length + q₁.length + q₂.length + k) (by omega),
      c4DirPath_getVert sgn y₀ 4 (q₀.length + q₁.length + q₂.length + k) (by omega)]
    apply congrArg c4Vertex
    rw [fin4_ofNat_add, fin4_ofNat_add, fin4_ofNat_add, add_mul, add_mul, add_mul,
      ← add_assoc, ← add_assoc, ← add_assoc]
  let q₃' : (tannerGraph ex12aBase).Walk
      (c4Vertex (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn +
        Fin.ofNat 4 q₁.length * c4Step sgn +
        Fin.ofNat 4 q₂.length * c4Step sgn)) (c4Vertex y₀) :=
    q₃.copy (congrArg c4Vertex hy3) rfl
  have hlen3' : q₃'.length = q₃.length := SimpleGraph.Walk.length_copy q₃ _ _
  have hp3' : ∀ k ≤ q₃'.length, q₃'.getVert k =
      (c4DirPath sgn (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn +
        Fin.ofNat 4 q₁.length * c4Step sgn +
        Fin.ofNat 4 q₂.length * c4Step sgn) q₃'.length).getVert k := by
    intro k hk
    rw [hlen3'] at hk ⊢
    rw [walk_getVert_copy, hp3 k hk]
  obtain ⟨_, hq3'_dir⟩ := c4_walk_prefix_eq_dirPath q₃' (le_refl _) hp3'
  have hlt_all : ∀ x : Fin 4, ![q₀.length, q₁.length, q₂.length, q₃.length] x < 4 := by
    have hnd := hw.support_nodup
    have htail : w.support.tail =
        (q₀.boxProdRight (tannerGraph ex12aBase) (c4Vertex 0)).support.tail ++
        ((q₁.boxProdRight (tannerGraph ex12aBase) (c4Vertex 1)).support ++
         (q₂.boxProdRight (tannerGraph ex12aBase) (c4Vertex 2)).support ++
         (q₃.boxProdRight (tannerGraph ex12aBase) (c4Vertex 3)).support ++
         [(c4Vertex 0, c4Vertex y₀)]) := by
      have hcons_tail : ∀ {u v : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)}
          (p : ((tannerGraph ex12aBase) □ (tannerGraph ex12aBase)).Walk u v) (L : List _),
          [u] ++ (p.support ++ L).tail = p.support ++ L := by
        intro u v p L
        cases p <;> rfl
      rw [hw_eq, walk_append_support_tail_c4, walk_append_support_tail_c4]
      simp only [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.tail_cons, hcons_tail, List.append_assoc]
    rw [htail] at hnd
    have hl0 : q₀.length < 4 := by
      by_contra h4; have hq04 : q₀.length = 4 := by omega
      have hq0_end : y₁ = y₀ := by
        rw [hy1, hq04, fin4_four_eq_zero, zero_mul, add_zero]
      have hmem1 : (c4Vertex 0, c4Vertex y₀) ∈
          (q₀.boxProdRight (tannerGraph ex12aBase) (c4Vertex 0)).support.tail := by
        rw [support_boxProdRight, ← List.map_tail]
        refine List.mem_map.mpr ⟨c4Vertex y₁, ?_, Prod.ext rfl (congrArg c4Vertex hq0_end)⟩
        have hend_mem : ∀ {u v : Fin 2 ⊕ Fin 2} (p : (tannerGraph ex12aBase).Walk u v),
            0 < p.length → v ∈ p.support.tail := by
          intro u v p hp
          cases p with
          | nil => simp at hp
          | cons _ r =>
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
            exact SimpleGraph.Walk.end_mem_support r
        exact hend_mem q₀ (by omega)
      have hmem2 : (c4Vertex 0, c4Vertex y₀) ∈
          (q₁.boxProdRight (tannerGraph ex12aBase) (c4Vertex 1)).support ++
          (q₂.boxProdRight (tannerGraph ex12aBase) (c4Vertex 2)).support ++
          (q₃.boxProdRight (tannerGraph ex12aBase) (c4Vertex 3)).support ++
          [(c4Vertex 0, c4Vertex y₀)] := by simp
      exact (List.nodup_append.mp hnd).2.2 _ hmem1 _ hmem2 rfl
    have hq_lt : ∀ {a : Fin 2 ⊕ Fin 2} {y : Fin 4}
        (q : (tannerGraph ex12aBase).Walk (c4Vertex y) (c4Vertex y)),
        (q.boxProdRight (tannerGraph ex12aBase) a).support.Nodup → q.length = 4 → False := by
      intro a y q hqnd hqlen
      have hst : q.support = c4Vertex y :: q.support.tail := by cases q <;> rfl
      have hndq : q.support.Nodup := by
        rw [support_boxProdRight] at hqnd
        exact List.Nodup.of_map _ hqnd
      rw [hst, List.nodup_cons] at hndq
      have hend : c4Vertex y ∈ q.support.tail := by
        have hlen_pos : 0 < q.length := by omega
        cases q with
        | nil => simp at hlen_pos
        | cons _ r =>
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
          exact SimpleGraph.Walk.end_mem_support r
      exact hndq.1 hend
    have hbox_copy : ∀ {a u v z : Fin 2 ⊕ Fin 2} (q : (tannerGraph ex12aBase).Walk u v)
        (hv : v = z),
        (q.copy rfl hv).boxProdRight (tannerGraph ex12aBase) a =
          (q.boxProdRight (tannerGraph ex12aBase) a).copy rfl (congrArg (a, ·) hv) := by
      rintro a u v z q rfl; rfl
    have hl1 : q₁.length < 4 := by
      by_contra h4; have hq14 : q₁.length = 4 := by omega
      have hnd1 := (List.nodup_append.mp hnd).2.1
      have hnd1' := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd1).1).1).1
      have hy21 : y₂ = y₁ := by
        rw [hy2, hq14, fin4_four_eq_zero, zero_mul, add_zero, ← hy1]
      exact hq_lt (q₁.copy rfl (congrArg c4Vertex hy21))
        (by rw [hbox_copy, SimpleGraph.Walk.support_copy]; exact hnd1')
        (by rw [SimpleGraph.Walk.length_copy]; exact hq14)
    have hl2 : q₂.length < 4 := by
      by_contra h4; have hq24 : q₂.length = 4 := by omega
      have hnd1 := (List.nodup_append.mp hnd).2.1
      have hnd2 := (List.nodup_append.mp (List.nodup_append.mp
        (List.nodup_append.mp hnd1).1).1).2.1
      have hy32 : y₃ = y₂ := by
        rw [hy3, hq24, fin4_four_eq_zero, zero_mul, add_zero, ← hy2]
      exact hq_lt (q₂.copy rfl (congrArg c4Vertex hy32))
        (by rw [hbox_copy, SimpleGraph.Walk.support_copy]; exact hnd2)
        (by rw [SimpleGraph.Walk.length_copy]; exact hq24)
    have hl3 : q₃.length < 4 := by
      by_contra h4; have hq34 : q₃.length = 4 := by omega
      have hnd1 := (List.nodup_append.mp hnd).2.1
      have hnd3 := (List.nodup_append.mp (List.nodup_append.mp hnd1).1).2.1
      have h012 : q₀.length = 0 ∧ q₁.length = 0 ∧ q₂.length = 0 := ⟨by omega, by omega, by omega⟩
      have hy03 : y₀ = y₃ := by
        rw [hy3, h012.1, h012.2.1, h012.2.2]
        have hz : Fin.ofNat 4 0 = 0 := rfl
        rw [hz, zero_mul, add_zero, add_zero, add_zero]
      exact hq_lt (q₃.copy rfl (congrArg c4Vertex hy03))
        (by rw [hbox_copy, SimpleGraph.Walk.support_copy]; exact hnd3)
        (by rw [SimpleGraph.Walk.length_copy]; exact hq34)
    intro x
    fin_cases x <;> simpa using ‹_›
  let c : C4Comp31 :=
    ⟨![q₀.length, q₁.length, q₂.length, q₃.length],
     by rw [Fin.sum_univ_four]; exact hsum4, hlt_all⟩
  refine ⟨sgn, c, ?_⟩
  ext e
  rw [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, mem_edges_c4c4FlexSimple_iff, hw_eq]
  simp only [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
    SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    mem_edges_boxProdRight]
  have heq0 : ∀ e₀, e₀ ∈ q₀.edges ↔ e₀ ∈ (c4DirPath sgn y₀ q₀.length).edges := fun e₀ ↦ by
    rw [← hq0_dir, SimpleGraph.Walk.edges_copy]
  have heq1 : ∀ e₀, e₀ ∈ q₁.edges ↔
      e₀ ∈ (c4DirPath sgn (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn) q₁.length).edges :=
    fun e₀ ↦ by
      have he1 : q₁'.edges = q₁.edges := SimpleGraph.Walk.edges_copy q₁ _ _
      have he2 : (c4DirPath sgn (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn) q₁'.length).edges =
          (c4DirPath sgn (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn) q₁.length).edges := by
        rw [hlen1']
      have he3 : (q₁'.copy rfl hy2_v).edges = q₁'.edges := SimpleGraph.Walk.edges_copy q₁' rfl hy2_v
      rw [← he1, ← he3, hq1'_dir, he2]
  have heq2 : ∀ e₀, e₀ ∈ q₂.edges ↔
      e₀ ∈ (c4DirPath sgn (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn +
        Fin.ofNat 4 q₁.length * c4Step sgn) q₂.length).edges :=
    fun e₀ ↦ by
      have he1 : q₂'.edges = q₂.edges := SimpleGraph.Walk.edges_copy q₂ _ _
      have he2 : (c4DirPath sgn (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn +
          Fin.ofNat 4 q₁.length * c4Step sgn) q₂'.length).edges =
          (c4DirPath sgn (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn +
            Fin.ofNat 4 q₁.length * c4Step sgn) q₂.length).edges := by
        rw [hlen2']
      have he3 : (q₂'.copy rfl hy3_v).edges = q₂'.edges := SimpleGraph.Walk.edges_copy q₂' rfl hy3_v
      rw [← he1, ← he3, hq2'_dir, he2]
  have heq3 : ∀ e₀, e₀ ∈ q₃.edges ↔
      e₀ ∈ (c4DirPath sgn (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn +
        Fin.ofNat 4 q₁.length * c4Step sgn + Fin.ofNat 4 q₂.length * c4Step sgn) q₃.length).edges :=
    fun e₀ ↦ by
      have he1 : q₃'.edges = q₃.edges := SimpleGraph.Walk.edges_copy q₃ _ _
      have he2 : (c4DirPath sgn (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn +
          Fin.ofNat 4 q₁.length * c4Step sgn +
          Fin.ofNat 4 q₂.length * c4Step sgn) q₃'.length).edges =
          (c4DirPath sgn (y₀ + Fin.ofNat 4 q₀.length * c4Step sgn +
            Fin.ofNat 4 q₁.length * c4Step sgn +
            Fin.ofNat 4 q₂.length * c4Step sgn) q₃.length).edges := by
        rw [hlen3']
      have he3 : (q₃'.copy rfl ‹_›).edges = q₃'.edges := SimpleGraph.Walk.edges_copy q₃' rfl _
      rw [← he1, ← he3, hq3'_dir, he2]
  simp only [heq0, heq1, heq2, heq3, mem_edges_c4DirPath_iff]
  have hb0 : c4FlexBase sgn y₀ c 0 = y₀ := c4FlexBase_zero sgn y₀ c
  have hb1 : c4FlexBase sgn y₀ c 1 = y₁ := by
    rw [hy1]; simp only [c4FlexBase_one, c, Matrix.cons_val_zero]
  have hb2 : c4FlexBase sgn y₀ c 2 = y₂ := by
    rw [hy2]; simp only [c4FlexBase_two, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      fin4_ofNat_add, add_mul, add_assoc]
  have hb3 : c4FlexBase sgn y₀ c 3 = y₃ := by
    rw [hy3]; simp only [c4FlexBase_three, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, fin4_ofNat_add, add_mul, add_assoc]
  have hl0 : c4FlexHLevel sgn y₀ c 0 = y₁ := by
    rw [hy1]; simp only [c4FlexHLevel_zero, c, Matrix.cons_val_zero]
  have hl1 : c4FlexHLevel sgn y₀ c 1 = y₂ := by
    rw [hy2]; simp only [c4FlexHLevel_one, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      fin4_ofNat_add, add_mul, add_assoc]
  have hl2 : c4FlexHLevel sgn y₀ c 2 = y₃ := by
    rw [hy3]; simp only [c4FlexHLevel_two, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, fin4_ofNat_add, add_mul, add_assoc]
  have hl3 : c4FlexHLevel sgn y₀ c 3 = y₀ := c4FlexHLevel_three sgn y₀ c
  constructor
  · rintro ((⟨_, ⟨t, ht, rfl⟩, rfl⟩ | rfl) | (⟨_, ⟨t, ht, rfl⟩, rfl⟩ | rfl) |
      (⟨_, ⟨t, ht, rfl⟩, rfl⟩ | rfl) | (⟨_, ⟨t, ht, rfl⟩, rfl⟩ | rfl))
    · exact Or.inr ⟨0, t, ht, by rw [hb0]; rfl⟩
    · exact Or.inl ⟨0, by simp [hl0]⟩
    · exact Or.inr ⟨1, t, ht, by rw [hb1.trans hy1]; rfl⟩
    · exact Or.inl ⟨1, by simp [hl1]⟩
    · exact Or.inr ⟨2, t, ht, by rw [hb2.trans hy2]; rfl⟩
    · exact Or.inl ⟨2, by simp [hl2]⟩
    · exact Or.inr ⟨3, t, ht, by rw [hb3.trans hy3]; rfl⟩
    · exact Or.inl ⟨3, by simp [hl3]⟩
  · rintro (⟨x, rfl⟩ | ⟨x, t, ht, rfl⟩)
    · fin_cases x
      · left; right; simp [hl0]
      · right; left; right; simp [hl1]
      · right; right; left; right; simp [hl2]
      · right; right; right; right; simp [hl3]
    · obtain rfl | rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by fin_cases x <;> simp
      · left; left; refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩; rw [hb0]; rfl
      · right; left; left; refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩; rw [hb1.trans hy1]; rfl
      · right; right; left; left; refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩; rw [hb2.trans hy2]; rfl
      · right; right; right; left; refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩; rw [hb3.trans hy3]; rfl

private theorem c4c4_exists_flex_of_fwd_left
    {x₀ y₀ : Fin 4}
    (w : ((tannerGraph ex12aBase) □ (tannerGraph ex12aBase)).Walk
      (c4Vertex x₀, c4Vertex y₀) (c4Vertex x₀, c4Vertex y₀))
    (hw : w.IsCycle)
    (hwL : w.ofBoxProdLeft = (c4DirPath true x₀ 4).copy rfl (by simp))
    (hwR : w.ofBoxProdRight.IsCycle) :
    ∃ (sgn : Bool) (y₀' : Fin 4) (c : C4Comp31),
      SimpleGraph.SimpleCycle.ofWalk w hw = c4c4FlexSimple sgn y₀' c := by
  have hwL_len : w.ofBoxProdLeft.length = 4 := by rw [hwL]; simp
  obtain ⟨a₁, b₁, v₀, hG₀, rest₁, hw1, hlen1⟩ := boxProd_walk_split_first_left w (by omega)
  obtain ⟨a₂, b₂, v₁, hG₁, rest₂, hw2, hlen2⟩ := boxProd_walk_split_first_left rest₁ (by omega)
  obtain ⟨a₃, b₃, v₂, hG₂, rest₃, hw3, hlen3⟩ := boxProd_walk_split_first_left rest₂ (by omega)
  obtain ⟨a₄, b₄, v₃, hG₃, rest₄, hw4, hlen4⟩ := boxProd_walk_split_first_left rest₃ (by omega)
  obtain ⟨ha4, v₄, hrest4⟩ := boxProd_walk_of_left_len_zero rest₄ (by omega)
  have hL_shape : w.ofBoxProdLeft =
      .cons hG₀ (.cons hG₁ (.cons hG₂ (.cons hG₃
        ((SimpleGraph.Walk.nil (G := tannerGraph ex12aBase) (u := a₄)).copy rfl ha4)))) := by
    rw [hw1, hw2, hw3, hw4]
    subst ha4
    have hrest4'' : rest₄ = v₄.boxProdRight (tannerGraph ex12aBase) (c4Vertex x₀) := hrest4
    rw [hrest4'']
    simp only [ofBoxProdLeft_append, ofBoxProdLeft_boxProdRight, SimpleGraph.Walk.nil_append,
      ofBoxProdLeft_cons_left _ hG₀, ofBoxProdLeft_cons_left _ hG₁,
      ofBoxProdLeft_cons_left _ hG₂, ofBoxProdLeft_cons_left _ hG₃]
    rfl
  have ha1 : a₁ = c4Vertex (x₀ + 1) := by
    have h1 := congrArg (fun p ↦ p.getVert 1) (hL_shape.symm.trans hwL)
    rw [walk_getVert_copy (c4DirPath true x₀ 4), c4DirPath_getVert true x₀ 4 1 (by decide),
      c4Step_true] at h1
    exact h1
  have ha2 : a₂ = c4Vertex (x₀ + 2) := by
    have h2 := congrArg (fun p ↦ p.getVert 2) (hL_shape.symm.trans hwL)
    rw [walk_getVert_copy (c4DirPath true x₀ 4), c4DirPath_getVert true x₀ 4 2 (by decide),
      c4Step_true] at h2
    exact h2
  have ha3 : a₃ = c4Vertex (x₀ + 3) := by
    have h3 := congrArg (fun p ↦ p.getVert 3) (hL_shape.symm.trans hwL)
    rw [walk_getVert_copy (c4DirPath true x₀ 4), c4DirPath_getVert true x₀ 4 3 (by decide),
      c4Step_true] at h3
    exact h3
  subst ha1; subst ha2; subst ha3; subst ha4
  obtain ⟨y₁, rfl⟩ := c4Vertex.surjective b₁
  obtain ⟨y₂, rfl⟩ := c4Vertex.surjective b₂
  obtain ⟨y₃, rfl⟩ := c4Vertex.surjective b₃
  obtain ⟨y₄, rfl⟩ := c4Vertex.surjective b₄
  have hw_all : w =
      ((v₀.boxProdRight _ (c4Vertex x₀)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr hG₀) .nil)).append
      (((v₁.boxProdRight _ (c4Vertex (x₀ + 1))).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr hG₁) .nil)).append
      (((v₂.boxProdRight _ (c4Vertex (x₀ + 2))).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr hG₂) .nil)).append
      (((v₃.boxProdRight _ (c4Vertex (x₀ + 3))).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr hG₃) .nil)).append
      (v₄.boxProdRight _ (c4Vertex x₀))))) := by
    have hrest4' : rest₄ = v₄.boxProdRight (tannerGraph ex12aBase) (c4Vertex x₀) := hrest4
    rw [hw1, hw2, hw3, hw4, hrest4']
    simp only [← SimpleGraph.Walk.append_assoc, SimpleGraph.Walk.cons_append,
      SimpleGraph.Walk.nil_append]
  have boxProdRight_append : ∀ (a : Fin 2 ⊕ Fin 2) {u v z : Fin 2 ⊕ Fin 2}
      (p : (tannerGraph ex12aBase).Walk u v) (q : (tannerGraph ex12aBase).Walk v z),
      (p.append q).boxProdRight (tannerGraph ex12aBase) a =
        (p.boxProdRight (tannerGraph ex12aBase) a).append
          (q.boxProdRight (tannerGraph ex12aBase) a) := by
    intro a u v z p q
    induction p with
    | nil => rfl
    | cons h rest ih =>
      change SimpleGraph.Walk.cons (SimpleGraph.boxProd_adj_right.mpr h)
        ((rest.append q).boxProdRight (tannerGraph ex12aBase) a) = _
      rw [ih]; rfl
  fin_cases x₀
  · let A := (((v₀.boxProdRight _ (c4Vertex 0)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr hG₀) .nil)).append
      (((v₁.boxProdRight _ (c4Vertex 1)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr hG₁) .nil)).append
      (((v₂.boxProdRight _ (c4Vertex 2)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr hG₂) .nil)).append
      ((v₃.boxProdRight _ (c4Vertex 3)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr hG₃) .nil)))))
    let B := v₄.boxProdRight (tannerGraph ex12aBase) (c4Vertex 0)
    have hAB : w = A.append B := by
      rw [hw_all]; simp only [A, B, SimpleGraph.Walk.append_assoc]; rfl
    have hrot : (B.append A).IsCycle := walk_append_comm_isCycle_c4 (hAB ▸ hw)
    have hrotR : (B.append A).ofBoxProdRight.IsCycle := by
      rw [ofBoxProdRight_append]
      exact walk_append_comm_isCycle_c4 (by rw [← ofBoxProdRight_append, ← hAB]; exact hwR)
    have hof : SimpleGraph.SimpleCycle.ofWalk (B.append A) hrot =
        SimpleGraph.SimpleCycle.ofWalk w hw := by
      calc SimpleGraph.SimpleCycle.ofWalk (B.append A) hrot
          = SimpleGraph.SimpleCycle.ofWalk (A.append B) (hAB ▸ hw) := ofWalk_append_comm_c4 A B _
        _ = SimpleGraph.SimpleCycle.ofWalk w hw := by
            ext e; simp [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, hAB]
    have hrot_eq : B.append A =
        (((v₄.append v₀).boxProdRight _ (c4Vertex 0)).append
          (.cons (SimpleGraph.boxProd_adj_left.mpr hG₀) .nil)).append
        (((v₁.boxProdRight _ (c4Vertex 1)).append
          (.cons (SimpleGraph.boxProd_adj_left.mpr hG₁) .nil)).append
        (((v₂.boxProdRight _ (c4Vertex 2)).append
          (.cons (SimpleGraph.boxProd_adj_left.mpr hG₂) .nil)).append
        ((v₃.boxProdRight _ (c4Vertex 3)).append
          (.cons (SimpleGraph.boxProd_adj_left.mpr hG₃) .nil)))) := by
      dsimp only [A, B]; rw [boxProdRight_append]
      simp only [SimpleGraph.Walk.append_assoc]
    obtain ⟨sgn, c, hfl⟩ := c4c4_exists_flex_of_aligned (v₄.append v₀) v₁ v₂ v₃
      hG₀ hG₁ hG₂ hG₃ (B.append A) hrot_eq hrot hrotR
    exact ⟨sgn, y₄, c, hof.symm.trans hfl⟩
  · let A := ((v₀.boxProdRight _ (c4Vertex 1)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr hG₀) .nil)).append
      (((v₁.boxProdRight _ (c4Vertex 2)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr hG₁) .nil)).append
      ((v₂.boxProdRight _ (c4Vertex 3)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr hG₂) .nil)))
    let B := ((v₃.boxProdRight _ (c4Vertex 0)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr hG₃) .nil)).append
      (v₄.boxProdRight (tannerGraph ex12aBase) (c4Vertex 1))
    have hAB : w = A.append B := by
      rw [hw_all]; simp only [A, B, SimpleGraph.Walk.append_assoc]; rfl
    have hrot : (B.append A).IsCycle := walk_append_comm_isCycle_c4 (hAB ▸ hw)
    have hrotR : (B.append A).ofBoxProdRight.IsCycle := by
      rw [ofBoxProdRight_append]
      exact walk_append_comm_isCycle_c4 (by rw [← ofBoxProdRight_append, ← hAB]; exact hwR)
    have hof : SimpleGraph.SimpleCycle.ofWalk (B.append A) hrot =
        SimpleGraph.SimpleCycle.ofWalk w hw := by
      calc SimpleGraph.SimpleCycle.ofWalk (B.append A) hrot
          = SimpleGraph.SimpleCycle.ofWalk (A.append B) (hAB ▸ hw) := ofWalk_append_comm_c4 A B _
        _ = SimpleGraph.SimpleCycle.ofWalk w hw := by
            ext e; simp [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, hAB]
    have hrot_eq : B.append A =
        ((v₃.boxProdRight _ (c4Vertex 0)).append
          (.cons (SimpleGraph.boxProd_adj_left.mpr hG₃) .nil)).append
        ((((v₄.append v₀).boxProdRight _ (c4Vertex 1)).append
          (.cons (SimpleGraph.boxProd_adj_left.mpr hG₀) .nil)).append
        (((v₁.boxProdRight _ (c4Vertex 2)).append
          (.cons (SimpleGraph.boxProd_adj_left.mpr hG₁) .nil)).append
        ((v₂.boxProdRight _ (c4Vertex 3)).append
          (.cons (SimpleGraph.boxProd_adj_left.mpr hG₂) .nil)))) := by
      dsimp only [A, B]; rw [boxProdRight_append]
      simp only [SimpleGraph.Walk.append_assoc]
    obtain ⟨sgn, c, hfl⟩ := c4c4_exists_flex_of_aligned v₃ (v₄.append v₀) v₁ v₂
      hG₃ hG₀ hG₁ hG₂ (B.append A) hrot_eq hrot hrotR
    exact ⟨sgn, y₃, c, hof.symm.trans hfl⟩
  · let A := ((v₀.boxProdRight _ (c4Vertex 2)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr hG₀) .nil)).append
      ((v₁.boxProdRight _ (c4Vertex 3)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr hG₁) .nil))
    let B := ((v₂.boxProdRight _ (c4Vertex 0)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr hG₂) .nil)).append
      (((v₃.boxProdRight _ (c4Vertex 1)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr hG₃) .nil)).append
      (v₄.boxProdRight (tannerGraph ex12aBase) (c4Vertex 2)))
    have hAB : w = A.append B := by
      rw [hw_all]; simp only [A, B, SimpleGraph.Walk.append_assoc]; rfl
    have hrot : (B.append A).IsCycle := walk_append_comm_isCycle_c4 (hAB ▸ hw)
    have hrotR : (B.append A).ofBoxProdRight.IsCycle := by
      rw [ofBoxProdRight_append]
      exact walk_append_comm_isCycle_c4 (by rw [← ofBoxProdRight_append, ← hAB]; exact hwR)
    have hof : SimpleGraph.SimpleCycle.ofWalk (B.append A) hrot =
        SimpleGraph.SimpleCycle.ofWalk w hw := by
      calc SimpleGraph.SimpleCycle.ofWalk (B.append A) hrot
          = SimpleGraph.SimpleCycle.ofWalk (A.append B) (hAB ▸ hw) := ofWalk_append_comm_c4 A B _
        _ = SimpleGraph.SimpleCycle.ofWalk w hw := by
            ext e; simp [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, hAB]
    have hrot_eq : B.append A =
        ((v₂.boxProdRight _ (c4Vertex 0)).append
          (.cons (SimpleGraph.boxProd_adj_left.mpr hG₂) .nil)).append
        (((v₃.boxProdRight _ (c4Vertex 1)).append
          (.cons (SimpleGraph.boxProd_adj_left.mpr hG₃) .nil)).append
        ((((v₄.append v₀).boxProdRight _ (c4Vertex 2)).append
          (.cons (SimpleGraph.boxProd_adj_left.mpr hG₀) .nil)).append
        ((v₁.boxProdRight _ (c4Vertex 3)).append
          (.cons (SimpleGraph.boxProd_adj_left.mpr hG₁) .nil)))) := by
      dsimp only [A, B]; rw [boxProdRight_append]
      simp only [SimpleGraph.Walk.append_assoc]
    obtain ⟨sgn, c, hfl⟩ := c4c4_exists_flex_of_aligned v₂ v₃ (v₄.append v₀) v₁
      hG₂ hG₃ hG₀ hG₁ (B.append A) hrot_eq hrot hrotR
    exact ⟨sgn, y₂, c, hof.symm.trans hfl⟩
  · let A := (v₀.boxProdRight _ (c4Vertex 3)).append
      (.cons (SimpleGraph.boxProd_adj_left.mpr hG₀) .nil)
    let B := ((v₁.boxProdRight _ (c4Vertex 0)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr hG₁) .nil)).append
      (((v₂.boxProdRight _ (c4Vertex 1)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr hG₂) .nil)).append
      (((v₃.boxProdRight _ (c4Vertex 2)).append
        (.cons (SimpleGraph.boxProd_adj_left.mpr hG₃) .nil)).append
      (v₄.boxProdRight (tannerGraph ex12aBase) (c4Vertex 3))))
    have hAB : w = A.append B := by
      rw [hw_all]; simp only [A, B, SimpleGraph.Walk.append_assoc]; rfl
    have hrot : (B.append A).IsCycle := walk_append_comm_isCycle_c4 (hAB ▸ hw)
    have hrotR : (B.append A).ofBoxProdRight.IsCycle := by
      rw [ofBoxProdRight_append]
      exact walk_append_comm_isCycle_c4 (by rw [← ofBoxProdRight_append, ← hAB]; exact hwR)
    have hof : SimpleGraph.SimpleCycle.ofWalk (B.append A) hrot =
        SimpleGraph.SimpleCycle.ofWalk w hw := by
      calc SimpleGraph.SimpleCycle.ofWalk (B.append A) hrot
          = SimpleGraph.SimpleCycle.ofWalk (A.append B) (hAB ▸ hw) := ofWalk_append_comm_c4 A B _
        _ = SimpleGraph.SimpleCycle.ofWalk w hw := by
            ext e; simp [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, hAB]
    have hrot_eq : B.append A =
        ((v₁.boxProdRight _ (c4Vertex 0)).append
          (.cons (SimpleGraph.boxProd_adj_left.mpr hG₁) .nil)).append
        (((v₂.boxProdRight _ (c4Vertex 1)).append
          (.cons (SimpleGraph.boxProd_adj_left.mpr hG₂) .nil)).append
        (((v₃.boxProdRight _ (c4Vertex 2)).append
          (.cons (SimpleGraph.boxProd_adj_left.mpr hG₃) .nil)).append
        (((v₄.append v₀).boxProdRight _ (c4Vertex 3)).append
          (.cons (SimpleGraph.boxProd_adj_left.mpr hG₀) .nil)))) := by
      dsimp only [A, B]; rw [boxProdRight_append]
      simp only [SimpleGraph.Walk.append_assoc]
    obtain ⟨sgn, c, hfl⟩ := c4c4_exists_flex_of_aligned v₁ v₂ v₃ (v₄.append v₀)
      hG₁ hG₂ hG₃ hG₀ (B.append A) hrot_eq hrot hrotR
    exact ⟨sgn, y₁, c, hof.symm.trans hfl⟩

/-- **Exhaustiveness in `C₄ □ C₄`**: every simple 8-cycle whose left and right projections are
both simple cycles equals `c4c4FlexSimple sgn y₀ c` for some `(sgn, y₀, c)`. -/
theorem c4c4_exists_flex_of_both_isCycle
    {p₀ : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)}
    (w : ((tannerGraph ex12aBase) □ (tannerGraph ex12aBase)).Walk p₀ p₀)
    (hw : w.IsCycle) (_hw8 : w.length = 8)
    (hwL : w.ofBoxProdLeft.IsCycle) (hwR : w.ofBoxProdRight.IsCycle) :
    ∃ (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31),
      SimpleGraph.SimpleCycle.ofWalk w hw = c4c4FlexSimple sgn y₀ c := by
  rcases p₀ with ⟨a₀, b₀⟩
  obtain ⟨x₀, hx₀⟩ := c4Vertex.surjective a₀
  obtain ⟨y₀, hy₀⟩ := c4Vertex.surjective b₀
  subst hx₀; subst hy₀
  obtain ⟨sgnL, hL⟩ := c4_isCycle_eq_dirPath w.ofBoxProdLeft hwL
  cases sgnL
  · have hw_rev : w.reverse.IsCycle := hw.reverse
    have hwL_rev : w.reverse.ofBoxProdLeft.IsCycle := by
      rw [ofBoxProdLeft_reverse]; exact hwL.reverse
    have hwR_rev : w.reverse.ofBoxProdRight.IsCycle := by
      rw [ofBoxProdRight_reverse]; exact hwR.reverse
    obtain ⟨sgn', hL'⟩ := c4_isCycle_eq_dirPath w.reverse.ofBoxProdLeft hwL_rev
    have hsgn' : sgn' = true := by
      cases sgn'
      · exfalso
        have h1 : (w.reverse.ofBoxProdLeft).getVert 1 = c4Vertex (x₀ + 3) := by
          rw [hL', walk_getVert_copy (c4DirPath false x₀ 4),
            c4DirPath_getVert false x₀ 4 1 (by decide), c4Step_false]
          rfl
        have h2 : (w.reverse.ofBoxProdLeft).getVert 1 = c4Vertex (x₀ + 1) := by
          have hlen4 : w.ofBoxProdLeft.length = 4 := by rw [hL]; simp
          rw [ofBoxProdLeft_reverse,
            SimpleGraph.Walk.getVert_reverse w.ofBoxProdLeft 1,
            hlen4, hL, walk_getVert_copy (c4DirPath false x₀ 4),
            c4DirPath_getVert false x₀ 4 3 (by decide), c4Step_false]
          rfl
        have h31 : (3 : Fin 4) = 1 := by
          have := c4Vertex.injective (h1.symm.trans h2)
          calc (3 : Fin 4) = (x₀ + 3) - x₀ := by abel
            _ = (x₀ + 1) - x₀ := by rw [this]
            _ = 1 := by abel
        exact absurd h31 (by decide)
      · rfl
    subst hsgn'
    obtain ⟨sgn, y₀', c, hfl⟩ := c4c4_exists_flex_of_fwd_left w.reverse hw_rev hL' hwR_rev
    have hof_rev : SimpleGraph.SimpleCycle.ofWalk w.reverse hw_rev =
        SimpleGraph.SimpleCycle.ofWalk w hw := by
      ext e; simp [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
    exact ⟨sgn, y₀', c, hof_rev.symm.trans hfl⟩
  · exact c4c4_exists_flex_of_fwd_left w hw hL hwR

end C4Exhaustive

section C4PartitionPatterns

/-- The `7` partitioning patterns `{{a, b}, {c, d}}` of horizontal edge multiplicities across the
four `A`-blocks in Fig. 5(a) and Fig. 6(a)–(f). -/
inductive C4PartPattern : Type
  | pat2020
  | pat2200
  | pat2011
  | pat2110
  | pat1111
  | pat3010
  | pat3100
  deriving DecidableEq

/-- Embedding of `C4PartPattern` into `Fin 7`. -/
def c4PartPatternToFin : C4PartPattern → Fin 7
  | .pat2020 => 0
  | .pat2200 => 1
  | .pat2011 => 2
  | .pat2110 => 3
  | .pat1111 => 4
  | .pat3010 => 5
  | .pat3100 => 6

/-- Inverse map from `Fin 7` to `C4PartPattern`. -/
def c4PartPatternOfFin : Fin 7 → C4PartPattern
  | 0 => .pat2020
  | 1 => .pat2200
  | 2 => .pat2011
  | 3 => .pat2110
  | 4 => .pat1111
  | 5 => .pat3010
  | 6 => .pat3100

instance instFintypeC4PartPattern : Fintype C4PartPattern :=
  Fintype.ofEquiv (Fin 7)
    ⟨c4PartPatternOfFin, c4PartPatternToFin,
      fun i ↦ by fin_cases i <;> rfl,
      fun p ↦ by cases p <;> rfl⟩

private def countHLevel (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) (target : Fin 4) : ℕ :=
  (Finset.univ.filter fun x : Fin 4 ↦ c4FlexHLevel sgn y₀ c x = target).card

private def c4PairSort (a b : ℕ) : ℕ × ℕ := if b ≤ a then (a, b) else (b, a)

/-- Unordered panel-grouped horizontal-edge multiplicity signature `{{a, b}, {c, d}}` for
`c4c4FlexBoxWalk sgn y₀ c`: top-left panel (`y ∈ {0, 2}`) vs. bottom-right panel (`y ∈ {1, 3}`). -/
def c4OuterSignature (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let tl := c4PairSort (countHLevel sgn y₀ c 0) (countHLevel sgn y₀ c 2)
  let br := c4PairSort (countHLevel sgn y₀ c 1) (countHLevel sgn y₀ c 3)
  if br.1 < tl.1 ∨ (br.1 = tl.1 ∧ br.2 ≤ tl.2) then (tl, br) else (br, tl)

/-- Partitioning pattern assigned to `(y₀, c)` under orientation `sgn`. -/
def c4PartPattern (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) : C4PartPattern :=
  match c4OuterSignature sgn y₀ c with
  | ((2, 0), (2, 0)) => .pat2020
  | ((2, 2), (0, 0)) => .pat2200
  | ((2, 0), (1, 1)) => .pat2011
  | ((2, 1), (1, 0)) => .pat2110
  | ((1, 1), (1, 1)) => .pat1111
  | ((3, 0), (1, 0)) => .pat3010
  | ((3, 1), (0, 0)) => .pat3100
  | _ => .pat2020

private def c4TupleOuterSignature (sgn : Bool)
    (t : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let y₀ := t.1
  let s := c4Step sgn
  let l₀ := y₀ + Fin.ofNat 4 t.2.1.val * s
  let l₁ := y₀ + Fin.ofNat 4 (t.2.1.val + t.2.2.1.val) * s
  let l₂ := y₀ + Fin.ofNat 4 (t.2.1.val + t.2.2.1.val + t.2.2.2.1.val) * s
  let l₃ := y₀
  let cnt (z : Fin 4) : ℕ :=
    (if l₀ = z then 1 else 0) + (if l₁ = z then 1 else 0) +
      (if l₂ = z then 1 else 0) + (if l₃ = z then 1 else 0)
  let tl := c4PairSort (cnt 0) (cnt 2)
  let br := c4PairSort (cnt 1) (cnt 3)
  if br.1 < tl.1 ∨ (br.1 = tl.1 ∧ br.2 ≤ tl.2) then (tl, br) else (br, tl)

private theorem countHLevel_eq_cnt (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) (z : Fin 4) :
    countHLevel sgn y₀ c z =
      (if c4FlexHLevel sgn y₀ c 0 = z then 1 else 0) +
      (if c4FlexHLevel sgn y₀ c 1 = z then 1 else 0) +
      (if c4FlexHLevel sgn y₀ c 2 = z then 1 else 0) +
      (if c4FlexHLevel sgn y₀ c 3 = z then 1 else 0) := by
  simp only [countHLevel, Finset.card_filter, Fin.sum_univ_four]

private theorem c4OuterSignature_eq_tuple (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    c4OuterSignature sgn y₀ c =
      c4TupleOuterSignature sgn (y₀, (c4Comp31Equiv c).1) := by
  simp only [c4OuterSignature, c4TupleOuterSignature, countHLevel_eq_cnt, c4Comp31Equiv_apply,
    c4FlexHLevel_zero, c4FlexHLevel_one, c4FlexHLevel_two, c4FlexHLevel_three]

private def c4TupleList : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  (List.finRange 4).flatMap fun a ↦
    (List.finRange 4).flatMap fun b ↦
      (List.finRange 4).flatMap fun c ↦
        ((List.finRange 4).filter fun d ↦ a.val + b.val + c.val + d.val == 4).map
          fun d ↦ (a, b, c, d)

private theorem c4Comp31TupleFinset_eq_toFinset :
    c4Comp31TupleFinset = c4TupleList.toFinset := by
  rw [c4Comp31TupleFinset_def]
  ext ⟨a, b, c, d⟩
  simp [c4TupleList, List.mem_flatMap, List.mem_map, List.mem_filter, add_assoc]

private def c4AllTupleList : List (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  (List.finRange 4).flatMap fun y₀ ↦ c4TupleList.map fun u ↦ (y₀, u)

private def c4ValidSigs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((2, 0), (2, 0)), ((2, 2), (0, 0)), ((2, 0), (1, 1)), ((2, 1), (1, 0)),
   ((1, 1), (1, 1)), ((3, 0), (1, 0)), ((3, 1), (0, 0))]

private theorem c4AllTupleList_sigs_decide (sgn : Bool) :
    c4AllTupleList.all (fun t ↦ c4ValidSigs.contains (c4TupleOuterSignature sgn t)) = true := by
  cases sgn <;> decide

private theorem c4_all_outerSignatures_mem (sgn : Bool) :
    ∀ t ∈ (Finset.univ ×ˢ c4Comp31TupleFinset :
        Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4)),
      c4TupleOuterSignature sgn t ∈ c4ValidSigs.toFinset := by
  intro ⟨y₀, u⟩ ht
  have hall := List.all_eq_true.mp (c4AllTupleList_sigs_decide sgn) (y₀, u)
  rw [Finset.mem_product, c4Comp31TupleFinset_eq_toFinset, List.mem_toFinset] at ht
  have hmem : (y₀, u) ∈ c4AllTupleList :=
    List.mem_flatMap.mpr ⟨y₀, List.mem_finRange y₀, List.mem_map.mpr ⟨u, ht.2, rfl⟩⟩
  simpa [c4ValidSigs] using hall hmem

private theorem c4AllTupleList_nodup : c4AllTupleList.Nodup := by decide

private theorem c4TupleList_countP (sgn : Bool) :
    c4AllTupleList.countP (fun t ↦ c4TupleOuterSignature sgn t == ((2, 0), (2, 0))) = 16 ∧
    c4AllTupleList.countP (fun t ↦ c4TupleOuterSignature sgn t == ((2, 2), (0, 0))) = 8 ∧
    c4AllTupleList.countP (fun t ↦ c4TupleOuterSignature sgn t == ((2, 0), (1, 1))) = 16 ∧
    c4AllTupleList.countP (fun t ↦ c4TupleOuterSignature sgn t == ((2, 1), (1, 0))) = 32 ∧
    c4AllTupleList.countP (fun t ↦ c4TupleOuterSignature sgn t == ((1, 1), (1, 1))) = 4 ∧
    c4AllTupleList.countP (fun t ↦ c4TupleOuterSignature sgn t == ((3, 0), (1, 0))) = 32 ∧
    c4AllTupleList.countP (fun t ↦ c4TupleOuterSignature sgn t == ((3, 1), (0, 0))) = 16 := by
  cases sgn <;> decide

private theorem list_filter_length_eq_countP {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length = l.countP p
  | [] => rfl
  | x :: xs => by
    cases hx : p x <;> simp [hx, list_filter_length_eq_countP p xs]

private theorem card_c4AllTuples_filter_eq_countP (sgn : Bool) (sig : (ℕ × ℕ) × (ℕ × ℕ)) :
    ((Finset.univ ×ˢ c4Comp31TupleFinset).filter
      fun t ↦ c4TupleOuterSignature sgn t = sig).card =
      c4AllTupleList.countP (fun t ↦ c4TupleOuterSignature sgn t == sig) := by
  have hset :
      (Finset.univ ×ˢ c4Comp31TupleFinset : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4)) =
        c4AllTupleList.toFinset := by
    ext ⟨y₀, u⟩
    simp [c4Comp31TupleFinset_eq_toFinset, c4AllTupleList, List.mem_flatMap, List.mem_map]
  rw [hset]
  have hfilt : (c4AllTupleList.toFinset.filter fun t ↦ c4TupleOuterSignature sgn t = sig) =
      (c4AllTupleList.filter fun t ↦ c4TupleOuterSignature sgn t == sig).toFinset := by
    ext t; simp
  rw [hfilt, List.toFinset_card_of_nodup (c4AllTupleList_nodup.filter _),
    list_filter_length_eq_countP]

/-- Every `(y₀, c)` produces one of the exact `7` partitioning patterns in `c4OuterSignature`. -/
theorem c4OuterSignature_mem (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    c4OuterSignature sgn y₀ c ∈
      ({((2, 0), (2, 0)), ((2, 2), (0, 0)), ((2, 0), (1, 1)), ((2, 1), (1, 0)),
        ((1, 1), (1, 1)), ((3, 0), (1, 0)), ((3, 1), (0, 0))} :
        Finset ((ℕ × ℕ) × (ℕ × ℕ))) := by
  rw [c4OuterSignature_eq_tuple]
  have hp : (y₀, (c4Comp31Equiv c).1) ∈
      (Finset.univ ×ˢ c4Comp31TupleFinset : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ y₀, (c4Comp31Equiv c).2⟩
  simpa [c4ValidSigs] using c4_all_outerSignatures_mem sgn _ hp

private theorem c4TupleFilterCard (sgn : Bool) (sig : (ℕ × ℕ) × (ℕ × ℕ)) (pat : C4PartPattern)
    (hsig : ∀ y₀ c, c4PartPattern sgn y₀ c = pat ↔ c4OuterSignature sgn y₀ c = sig) :
    (Finset.univ.filter fun p : Fin 4 × C4Comp31 ↦ c4PartPattern sgn p.1 p.2 = pat).card =
      ((Finset.univ ×ˢ c4Comp31TupleFinset).filter
        fun t ↦ c4TupleOuterSignature sgn t = sig).card := by
  refine Finset.card_bij (fun p _ ↦ (p.1, (c4Comp31Equiv p.2).1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, (c4Comp31Equiv p.2).2⟩, ?_⟩
    rw [← c4OuterSignature_eq_tuple, ← hsig]
    exact hp
  · intro p _ q _ heq
    have h1 := (Prod.mk.inj heq).1
    have h2 : c4Comp31Equiv p.2 = c4Comp31Equiv q.2 := Subtype.ext (Prod.mk.inj heq).2
    exact Prod.ext h1 (c4Comp31Equiv.injective h2)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht
    refine ⟨(t.1, c4Comp31Equiv.symm ⟨t.2, ht.1⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsig, c4OuterSignature_eq_tuple, Equiv.apply_symm_apply]
      exact ht.2
    · simp

private theorem c4PartPattern_iff_outer (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    (c4PartPattern sgn y₀ c = .pat2020 ↔ c4OuterSignature sgn y₀ c = ((2, 0), (2, 0))) ∧
    (c4PartPattern sgn y₀ c = .pat2200 ↔ c4OuterSignature sgn y₀ c = ((2, 2), (0, 0))) ∧
    (c4PartPattern sgn y₀ c = .pat2011 ↔ c4OuterSignature sgn y₀ c = ((2, 0), (1, 1))) ∧
    (c4PartPattern sgn y₀ c = .pat2110 ↔ c4OuterSignature sgn y₀ c = ((2, 1), (1, 0))) ∧
    (c4PartPattern sgn y₀ c = .pat1111 ↔ c4OuterSignature sgn y₀ c = ((1, 1), (1, 1))) ∧
    (c4PartPattern sgn y₀ c = .pat3010 ↔ c4OuterSignature sgn y₀ c = ((3, 0), (1, 0))) ∧
    (c4PartPattern sgn y₀ c = .pat3100 ↔ c4OuterSignature sgn y₀ c = ((3, 1), (0, 0))) := by
  have hmem := c4OuterSignature_mem sgn y₀ c
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h <;>
    simp [c4PartPattern, h]

/-- **Exact `7`-pattern breakdown of `C₄ □ C₄` flexible cycles**:
`16 + 8 + 16 + 32 + 4 + 32 + 16 = 124` (note that `SC_QLDPC_QuantumJournal.tex:1136` writes
`4 × 4 × 3 = 32` as a arithmetical slip for `4 × 4 × 2 = 32`). -/
theorem c4PartPattern_card_breakdown (sgn : Bool) :
    (Finset.univ.filter fun p : Fin 4 × C4Comp31 ↦
      c4PartPattern sgn p.1 p.2 = .pat2020).card = 16 ∧
    (Finset.univ.filter fun p : Fin 4 × C4Comp31 ↦
      c4PartPattern sgn p.1 p.2 = .pat2200).card = 8 ∧
    (Finset.univ.filter fun p : Fin 4 × C4Comp31 ↦
      c4PartPattern sgn p.1 p.2 = .pat2011).card = 16 ∧
    (Finset.univ.filter fun p : Fin 4 × C4Comp31 ↦
      c4PartPattern sgn p.1 p.2 = .pat2110).card = 32 ∧
    (Finset.univ.filter fun p : Fin 4 × C4Comp31 ↦
      c4PartPattern sgn p.1 p.2 = .pat1111).card = 4 ∧
    (Finset.univ.filter fun p : Fin 4 × C4Comp31 ↦
      c4PartPattern sgn p.1 p.2 = .pat3010).card = 32 ∧
    (Finset.univ.filter fun p : Fin 4 × C4Comp31 ↦
      c4PartPattern sgn p.1 p.2 = .pat3100).card = 16 := by
  have hc := c4TupleList_countP sgn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c4TupleFilterCard sgn ((2, 0), (2, 0)) .pat2020
      (fun y c ↦ (c4PartPattern_iff_outer sgn y c).1),
      card_c4AllTuples_filter_eq_countP, hc.1]
  · rw [c4TupleFilterCard sgn ((2, 2), (0, 0)) .pat2200
      (fun y c ↦ (c4PartPattern_iff_outer sgn y c).2.1),
      card_c4AllTuples_filter_eq_countP, hc.2.1]
  · rw [c4TupleFilterCard sgn ((2, 0), (1, 1)) .pat2011
      (fun y c ↦ (c4PartPattern_iff_outer sgn y c).2.2.1),
      card_c4AllTuples_filter_eq_countP, hc.2.2.1]
  · rw [c4TupleFilterCard sgn ((2, 1), (1, 0)) .pat2110
      (fun y c ↦ (c4PartPattern_iff_outer sgn y c).2.2.2.1),
      card_c4AllTuples_filter_eq_countP, hc.2.2.2.1]
  · rw [c4TupleFilterCard sgn ((1, 1), (1, 1)) .pat1111
      (fun y c ↦ (c4PartPattern_iff_outer sgn y c).2.2.2.2.1),
      card_c4AllTuples_filter_eq_countP, hc.2.2.2.2.1]
  · rw [c4TupleFilterCard sgn ((3, 0), (1, 0)) .pat3010
      (fun y c ↦ (c4PartPattern_iff_outer sgn y c).2.2.2.2.2.1),
      card_c4AllTuples_filter_eq_countP, hc.2.2.2.2.2.1]
  · rw [c4TupleFilterCard sgn ((3, 1), (0, 0)) .pat3100
      (fun y c ↦ (c4PartPattern_iff_outer sgn y c).2.2.2.2.2.2),
      card_c4AllTuples_filter_eq_countP, hc.2.2.2.2.2.2]

/-- Concrete composition `(0, 2, 0, 2)` realizing the `{{2, 2}, {0, 0}}` red/blue 8-cycles of
Fig. 6(a) (`flexible_cycle8_2200.tex`; `fig4aComp2200`). -/
def fig4aComp2200 : C4Comp31 :=
  ⟨![0, 2, 0, 2], by decide, fun i ↦ by fin_cases i <;> decide⟩

private theorem fig4a_outerSig (sgn : Bool) :
    c4OuterSignature sgn 0 fig4aComp2200 = ((2, 2), (0, 0)) := by
  rw [c4OuterSignature_eq_tuple]
  have h1 : (c4Comp31Equiv fig4aComp2200).1 = (⟨0, by decide⟩, ⟨2, by decide⟩,
      ⟨0, by decide⟩, ⟨2, by decide⟩) := by
    ext <;> rfl
  rw [h1]
  cases sgn <;> decide

/-- Fig. 6(a) red (`sgn = true`) and blue (`sgn = false`) 8-cycles both have pattern
`{{2, 2}, {0, 0}}` and alternating sums `sa + sb` and `sa - sb` respectively. -/
theorem fig4a_red_blue_2200 {m : ℕ} (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Fin (m + 1)) :
    let sa : ℤ := (a₁ : ℕ) - (a₂ : ℕ) + (a₄ : ℕ) - (a₃ : ℕ)
    let sb : ℤ := (b₁ : ℕ) - (b₂ : ℕ) + (b₄ : ℕ) - (b₃ : ℕ)
    c4PartPattern true 0 fig4aComp2200 = .pat2200 ∧
    c4PartPattern false 0 fig4aComp2200 = .pat2200 ∧
    walkAltSum (hgpPartition m (ex12aPart a₁ a₂ a₃ a₄) (ex12aPart b₁ b₂ b₃ b₄))
      (ofBoxWalk (c4c4FlexBoxWalk true 0 fig4aComp2200)) = sa + sb ∧
    walkAltSum (hgpPartition m (ex12aPart a₁ a₂ a₃ a₄) (ex12aPart b₁ b₂ b₃ b₄))
      (ofBoxWalk (c4c4FlexBoxWalk false 0 fig4aComp2200)) = sa - sb := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [c4PartPattern, fig4a_outerSig true]
  · simp [c4PartPattern, fig4a_outerSig false]
  · simpa using c4c4FlexBoxWalk_altSum_ex12a true 0 fig4aComp2200 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
  · simpa using c4c4FlexBoxWalk_altSum_ex12a false 0 fig4aComp2200 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄

end C4PartitionPatterns

end Papers.arxiv_2305_00137
