module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, "Linear MIM-width of the
   Square of Trees", arXiv:2310.15754, https://arxiv.org/abs/2310.15754. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15754.TreeLemmas

import Mathlib.Order.Prod.Lex.Basic

/-!
# Main Theorem: Linear MIM-width of the Square of Trees (Theorem 1)

This module proves Theorem 1 of Svein Høgemo,
*Linear MIM-width of the Square of Trees* (`arXiv:2310.15754`, `main.tex:129-183`),
unconditionally under standard Lean axioms:

1. **General bounds (`main.tex:129-143`)**: for every finite tree `T` with `linearMimWidth T = k`,
   `k ≤ linearMimWidth (graphSquare T) ≤ 2 * k`
   (`linearMimWidth_le_linearMimWidth_square`, `linearMimWidth_square_le_two_mul`).
2. **Downward tightness (`main.tex:145-163`)**: the recursive family of rooted trees `LTree k`
   satisfies `(LTree k).IsTree` and
   `linearMimWidth (graphSquare (LTree k)) = linearMimWidth (LTree k) = k`
   for every `k : ℕ` (`linearMimWidth_LTree_and_square`).
3. **Upward tightness (`main.tex:165-183`)**: the recursive family of rooted trees `HTree k`
   satisfies `(HTree k).IsTree`, `linearMimWidth (HTree k) = k`, and
   `linearMimWidth (graphSquare (HTree k)) =`
   `linearMimWidth ((graphSquare (HTree k)).induce {hRoot k}ᶜ) = 2 * k`
   for every `k : ℕ` (`linearMimWidth_HTree_and_square`).
4. **Combined Theorem 1 & non-vacuity witnesses**: `theorem_linearMimWidth_square_bounds`,
   `theorem_linearMimWidth_square_tight`, and concrete intended-domain witnesses at `k = 2`.
-/

public section

namespace Papers.arxiv_2310_15754

open SimpleGraph

/-! ### 1. General Bounds for the Square of a Tree -/

section TreeSquareBounds

universe u

/-- Height criterion for acyclicity: if every vertex has at most one neighbor of height at most its
own, then the graph is acyclic. -/
private lemma isAcyclic_of_height {V : Type*} {G : SimpleGraph V} (h : V → ℕ)
    (hh : ∀ v u w : V, G.Adj v u → G.Adj v w → h u ≤ h v → h w ≤ h v → u = w) :
    G.IsAcyclic := by
  classical
  rw [isAcyclic_iff_forall_not_isCycle]
  intro v c hc
  obtain ⟨w, hwMem, hmax⟩ := c.support.toFinset.exists_max_image h ⟨v, by simp⟩
  rw [List.mem_toFinset] at hwMem
  let c' := c.rotate w hwMem
  have hc' : c'.IsCycle := hc.rotate hwMem
  have hle : ∀ i, h (c'.getVert i) ≤ h w := fun i ↦
    hmax _ (List.mem_toFinset.mpr ((c.mem_support_rotate_iff w hwMem).mp
      (c'.getVert_mem_support i)))
  have hlen : 3 ≤ c'.length := hc'.three_le_length
  have h1 : G.Adj w c'.snd := by
    simpa [Walk.snd] using c'.adj_getVert_succ (show 0 < c'.length by omega)
  have h2 : G.Adj w c'.penultimate := by
    have hstep := c'.adj_getVert_succ (show c'.length - 1 < c'.length by omega)
    rw [Nat.sub_add_cancel (by omega), Walk.getVert_length] at hstep
    exact hstep.symm
  have hsnd_le : h c'.snd ≤ h w := by
    have : c'.snd = c'.getVert 1 := by simp [Walk.snd]
    rw [this]
    exact hle 1
  have hpen_le : h c'.penultimate ≤ h w := by
    have : c'.penultimate = c'.getVert (c'.length - 1) := rfl
    rw [this]
    exact hle _
  exact hc'.snd_ne_penultimate (hh w _ _ h1 h2 hsnd_le hpen_le)

/-- Distance lower bounds between disjoint branches attached to distinct neighbors of a node `x`
in a tree `T`: `v₁` has distance `≥ 3` from `edgeComponent T u₂ v₂`, and `edgeComponent T u₁ v₁`
is at distance `≥ 4` from `edgeComponent T u₂ v₂`. -/
private lemma three_le_edist_and_four_le_edist_tree_branches {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {x v₁ v₂ u₁ u₂ : V}
    (hvne : v₁ ≠ v₂) (hxv₁ : T.Adj x v₁) (hxv₂ : T.Adj x v₂)
    (hv₁u₁ : T.Adj v₁ u₁) (hv₂u₂ : T.Adj v₂ u₂) (hu₁x : u₁ ≠ x) (hu₂x : u₂ ≠ x) :
    (∀ w ∈ edgeComponent T u₂ v₂, (3 : ℕ∞) ≤ T.edist v₁ w) ∧
    (∀ w₁ ∈ edgeComponent T u₁ v₁, ∀ w₂ ∈ edgeComponent T u₂ v₂, (4 : ℕ∞) ≤ T.edist w₁ w₂) := by
  have hx_v₂u₂ : x ∈ edgeComponent T v₂ u₂ := by
    have hne : s(v₂, x) ≠ s(v₂, u₂) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨-, hxu⟩ | ⟨-, hxv⟩
      · exact hu₂x hxu.symm
      · exact hxv₂.ne hxv
    exact mem_edgeComponent_iff.mpr (deleteEdges_adj.mpr ⟨hxv₂.symm, hne⟩).reachable
  have hv₁_v₂u₂ : v₁ ∈ edgeComponent T v₂ u₂ := by
    have hne : s(x, v₁) ≠ s(v₂, u₂) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨hxv', -⟩ | ⟨hxu, _⟩
      · exact hxv₂.ne hxv'
      · exact hu₂x hxu.symm
    exact (adj_mem_edgeComponent_iff hxv₁ hne).mp hx_v₂u₂
  have hv₁_xv₂ : v₁ ∈ edgeComponent T x v₂ := by
    have hne : s(x, v₁) ≠ s(x, v₂) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨-, hvv⟩ | ⟨hxv', -⟩
      · exact hvne hvv
      · exact hxv₂.ne hxv'
    exact mem_edgeComponent_iff.mpr (deleteEdges_adj.mpr ⟨hxv₁, hne⟩).reachable
  have hed_v₁v₂ : T.edist v₁ v₂ = 2 := by
    rw [edist_eq_add_one_add_of_edgeComponent hT hxv₂ hv₁_xv₂ (self_mem_edgeComponent T v₂ x)]
    rw [T.edist_eq_one_iff_adj.mpr hxv₁.symm, T.edist_self, add_zero]
    rfl
  have h3 : ∀ w ∈ edgeComponent T u₂ v₂, (3 : ℕ∞) ≤ T.edist v₁ w := by
    intro w hw
    rw [edist_eq_add_one_add_of_edgeComponent hT hv₂u₂ hv₁_v₂u₂ hw, hed_v₁v₂]
    have h21 : (3 : ℕ∞) = 2 + 1 + 0 := rfl
    rw [h21]
    exact add_le_add le_rfl zero_le
  refine ⟨h3, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  have hw₂_v₁u₁ : w₂ ∈ edgeComponent T v₁ u₁ := by
    have hsub1 : edgeComponent T u₂ v₂ ⊆ edgeComponent T v₂ x :=
      edgeComponent_subset_of_adj_ne hT hxv₂ hv₂u₂ hu₂x
    have hsub2 : edgeComponent T v₂ x ⊆ edgeComponent T x v₁ :=
      edgeComponent_subset_of_adj_ne hT hxv₁.symm hxv₂ hvne.symm
    have hx_v₁u₁ : x ∈ edgeComponent T v₁ u₁ := by
      have hne : s(v₁, x) ≠ s(v₁, u₁) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨-, hxu⟩ | ⟨-, hxv⟩
        · exact hu₁x hxu.symm
        · exact hxv₁.ne hxv
      exact mem_edgeComponent_iff.mpr (deleteEdges_adj.mpr ⟨hxv₁.symm, hne⟩).reachable
    have hsub3 : edgeComponent T x v₁ ⊆ edgeComponent T v₁ u₁ := by
      intro z hz
      obtain ⟨q⟩ := mem_edgeComponent_iff.mp hz
      suffices ∀ {a b : V} (_ : (T.deleteEdges {s(x, v₁)}).Walk a b),
          a ∈ edgeComponent T x v₁ → a ∈ edgeComponent T v₁ u₁ →
          b ∈ edgeComponent T v₁ u₁ from
        this q (self_mem_edgeComponent T x v₁) hx_v₁u₁
      intro a b q'
      induction q' with
      | nil => intro _ ha; exact ha
      | @cons a c b hac _ ih =>
        intro ha1 ha2
        have hacT : T.Adj a c := (deleteEdges_adj.mp hac).1
        have hc1 : c ∈ edgeComponent T x v₁ :=
          mem_edgeComponent_iff.mpr ((mem_edgeComponent_iff.mp ha1).trans hac.reachable)
        have hne : s(a, c) ≠ s(v₁, u₁) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨-, rfl⟩
          · exact notMem_edgeComponent hT hxv₁ ha1
          · exact notMem_edgeComponent hT hxv₁ hc1
        exact ih hc1 ((adj_mem_edgeComponent_iff hacT hne).mp ha2)
    exact hsub3 (hsub2 (hsub1 hw₂))
  rw [edist_eq_add_one_add_of_edgeComponent hT hv₁u₁.symm hw₁ hw₂_v₁u₁]
  have h3w := h3 w₂ hw₂
  calc
    (4 : ℕ∞) = 0 + 1 + 3 := rfl
    _ ≤ T.edist w₁ u₁ + 1 + T.edist v₁ w₂ := add_le_add (add_le_add zero_le le_rfl) h3w

/-- **Theorem 1, lower bound** (`main.tex:129-142`): for every finite tree `T`,
`linearMimWidth T ≤ linearMimWidth (graphSquare T)`. -/
theorem linearMimWidth_le_linearMimWidth_square {V : Type u} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) : linearMimWidth T ≤ linearMimWidth (graphSquare T) := by
  suffices h : ∀ k : ℕ, ∀ {W : Type u} [Finite W] {S : SimpleGraph W},
      S.IsTree → k ≤ linearMimWidth S → k ≤ linearMimWidth (graphSquare S) from
    h (linearMimWidth T) hT le_rfl
  intro k
  induction k with
  | zero => intro W _ S _ _; exact Nat.zero_le _
  | succ k ih =>
    intro W _ S hS hlmw
    cases k with
    | zero =>
      obtain ⟨u, v, huv⟩ := one_le_linearMimWidth_iff.mp hlmw
      exact one_le_linearMimWidth_iff.mpr ⟨u, v, le_graphSquare S huv⟩
    | succ m =>
      have hk1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      obtain ⟨x, hx3⟩ := (linearMimWidth_ge_succ_iff_exists_three_kNeighbors hS hk1).mp hlmw
      obtain ⟨v, hvInj, hvK⟩ := three_le_card_kNeighbors_iff.mp hx3
      have hu_ex : ∀ i : Fin 3, ∃ u : W, u ≠ x ∧ S.Adj (v i) u ∧
          m + 1 ≤ linearMimWidth (S.induce (edgeComponent S u (v i))) :=
        fun i ↦ (isKNeighbor_iff.mp (hvK i)).2
      let u : Fin 3 → W := fun i ↦ (hu_ex i).choose
      have hux : ∀ i, u i ≠ x := fun i ↦ (hu_ex i).choose_spec.1
      have hvu : ∀ i, S.Adj (v i) (u i) := fun i ↦ (hu_ex i).choose_spec.2.1
      have hulmw : ∀ i, m + 1 ≤ linearMimWidth (S.induce (edgeComponent S (u i) (v i))) :=
        fun i ↦ (hu_ex i).choose_spec.2.2
      have hxv : ∀ i, S.Adj x (v i) := fun i ↦ (isKNeighbor_iff.mp (hvK i)).1
      let C : Fin 3 → Set W := fun i ↦ edgeComponent S (u i) (v i)
      have hsq_eq : ∀ i, (graphSquare S).induce (C i) = graphSquare (S.induce (C i)) := fun i ↦
        graphSquare_induce_of_isometric (edist_induce_edgeComponent hS (u i) (v i))
      have hnot_close : ∀ {z : W} {r : Fin 3},
          (∀ w ∈ C r, (3 : ℕ∞) ≤ S.edist z w) →
          z ∉ closedNeighborSetOfSet (graphSquare S) (C r) := by
        intro z r h3 hcl
        rcases mem_closedNeighborSetOfSet_iff.mp hcl with hzC | ⟨w, hwC, hadj⟩
        · have := h3 z hzC
          rw [S.edist_self] at this
          exact absurd this (by decide)
        · have hle2 : S.edist z w ≤ 2 := by
            rw [S.edist_comm]
            exact (graphPower_adj_iff.mp hadj).2
          have := (h3 w hwC).trans hle2
          exact absurd this (by decide)
      have hlt : m + 1 < linearMimWidth (graphSquare S) :=
        linearMimWidth_gt_of_three_parts (C := C)
          (fun i ↦ by
            rw [hsq_eq i]
            have hconn := (isTree_induce_edgeComponent hS (u i) (v i)).connected
            have _ : Nonempty (C i) := hconn.nonempty
            exact ⟨fun a b ↦ (hconn a b).mono (le_graphSquare _)⟩)
          (fun i j hij ↦ two_le_edist_between_iff.mpr
            ⟨Set.disjoint_left.mpr fun a ha hb ↦ by
              have h4 := (three_le_edist_and_four_le_edist_tree_branches hS
                (hvInj.ne hij) (hxv i) (hxv j) (hvu i) (hvu j) (hux i) (hux j)).2 a ha a hb
              rw [S.edist_self] at h4
              exact absurd h4 (by decide),
            fun a ha b hb hadj ↦ by
              have h4 := (three_le_edist_and_four_le_edist_tree_branches hS
                (hvInj.ne hij) (hxv i) (hxv j) (hvu i) (hvu j) (hux i) (hux j)).2 a ha b hb
              have hle2 : S.edist a b ≤ 2 := (graphPower_adj_iff.mp hadj).2
              exact absurd (h4.trans hle2) (by decide)⟩)
          (fun i ↦ by
            rw [hsq_eq i]
            exact ih (isTree_induce_edgeComponent hS (u i) (v i)) (hulmw i))
          (fun i j r hij hri hrj ↦ by
            have hvivj : (graphSquare S).Adj (v i) (v j) :=
              graphSquare_adj_iff.mpr ⟨hvInj.ne hij, Or.inr ⟨x, (hxv i).symm, hxv j⟩⟩
            refine ⟨u i, self_mem_edgeComponent S (u i) (v i),
              u j, self_mem_edgeComponent S (u j) (v j),
              Walk.cons (le_graphSquare S (hvu i).symm)
                (Walk.cons hvivj (Walk.cons (le_graphSquare S (hvu j)) Walk.nil)), ?_⟩
            intro w hw
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact hnot_close fun z hz ↦
                le_trans (by decide : (3 : ℕ∞) ≤ 4)
                  ((three_le_edist_and_four_le_edist_tree_branches hS
                    (hvInj.ne hri.symm) (hxv i) (hxv r) (hvu i) (hvu r) (hux i) (hux r)).2
                    (u i) (self_mem_edgeComponent _ _ _) z hz)
            · exact hnot_close (three_le_edist_and_four_le_edist_tree_branches hS
                (hvInj.ne hri.symm) (hxv i) (hxv r) (hvu i) (hvu r) (hux i) (hux r)).1
            · exact hnot_close (three_le_edist_and_four_le_edist_tree_branches hS
                (hvInj.ne hrj.symm) (hxv j) (hxv r) (hvu j) (hvu r) (hux j) (hux r)).1
            · exact hnot_close fun z hz ↦
                le_trans (by decide : (3 : ℕ∞) ≤ 4)
                  ((three_le_edist_and_four_le_edist_tree_branches hS
                    (hvInj.ne hrj.symm) (hxv j) (hxv r) (hvu j) (hvu r) (hux j) (hux r)).2
                    (u j) (self_mem_edgeComponent _ _ _) z hz))
      omega

/-- **Theorem 1, upper bound** (`main.tex:129-143`): for every finite graph `G`,
`linearMimWidth (graphSquare G) ≤ 2 * linearMimWidth G`. -/
theorem linearMimWidth_square_le_two_mul {V : Type*} [Finite V] (G : SimpleGraph V) :
    linearMimWidth (graphSquare G) ≤ 2 * linearMimWidth G :=
  linearMimWidth_graphPower_le_two_mul G 2

end TreeSquareBounds

/-! ### 2. Downward Tightness: The Family `L(k)` (`main.tex:145-163`) -/

section DownwardTightness

/-- Vertex type of the downward-tightness rooted tree `L(k)` (`main.tex:145-147`):
`L(0)` is `K₁`; `L(k + 1)` has root `u`, three children `v₀, v₁, v₂`, and for each `i : Fin 3`
a copy `S_i` of `L(k)` attached beneath `v_i`. -/
inductive LVert : ℕ → Type
  | base : LVert 0
  | root {k : ℕ} : LVert (k + 1)
  | child {k : ℕ} (i : Fin 3) : LVert (k + 1)
  | sub {k : ℕ} (i : Fin 3) (w : LVert k) : LVert (k + 1)
  deriving DecidableEq

/-- `LVert k` is finite for every `k : ℕ`. -/
instance instFiniteLVert : ∀ k : ℕ, Finite (LVert k)
  | 0 => Finite.of_equiv Unit
      { toFun := fun _ ↦ LVert.base
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun v ↦ by cases v; rfl }
  | k + 1 => by
      classical
      let instK : Fintype (LVert k) := @Fintype.ofFinite _ (instFiniteLVert k)
      have instSum : Finite (Unit ⊕ Fin 3 ⊕ (Fin 3 × LVert k)) := inferInstance
      exact @Finite.of_equiv _ _ instSum
        { toFun := fun
            | .inl () => LVert.root
            | .inr (.inl i) => LVert.child i
            | .inr (.inr (i, w)) => LVert.sub i w
          invFun := fun
            | .root => .inl ()
            | .child i => .inr (.inl i)
            | .sub i w => .inr (.inr (i, w))
          left_inv := fun x ↦ by rcases x with ⟨⟩ | i | ⟨i, w⟩ <;> rfl
          right_inv := fun x ↦ by cases x <;> rfl }

/-- Root vertex of `L(k)`. -/
def lRoot : (k : ℕ) → LVert k
  | 0 => LVert.base
  | _ + 1 => LVert.root

/-- Depth of a vertex in `L(k)` from its root. -/
def lDepth : {k : ℕ} → LVert k → ℕ
  | 0, .base => 0
  | _ + 1, .root => 0
  | _ + 1, .child _ => 1
  | _ + 1, .sub _ w => lDepth w + 2

/-- Adjacency relation of the tree `L(k)`. -/
private def lAdj : {k : ℕ} → LVert k → LVert k → Prop
  | 0, _, _ => False
  | _ + 1, .root, .child _ => True
  | _ + 1, .child _, .root => True
  | k + 1, .child i, .sub j w => i = j ∧ w = lRoot k
  | k + 1, .sub i w, .child j => i = j ∧ w = lRoot k
  | _ + 1, .sub i w₁, .sub j w₂ => i = j ∧ lAdj w₁ w₂
  | _ + 1, _, _ => False

private lemma lAdj_symm : ∀ {k : ℕ} {x y : LVert k}, lAdj x y → lAdj y x
  | 0, _, _, h => by simp [lAdj] at h
  | _ + 1, .root, .child _, _ => by simp [lAdj]
  | _ + 1, .child _, .root, _ => by simp [lAdj]
  | _ + 1, .child _, .sub _ _, h => by simp only [lAdj] at h ⊢; exact ⟨h.1.symm, h.2⟩
  | _ + 1, .sub _ _, .child _, h => by simp only [lAdj] at h ⊢; exact ⟨h.1.symm, h.2⟩
  | _ + 1, .sub _ _, .sub _ _, h => by simp only [lAdj] at h ⊢; exact ⟨h.1.symm, lAdj_symm h.2⟩
  | _ + 1, .root, .root, h => by simp [lAdj] at h
  | _ + 1, .root, .sub _ _, h => by simp [lAdj] at h
  | _ + 1, .child _, .child _, h => by simp [lAdj] at h
  | _ + 1, .sub _ _, .root, h => by simp [lAdj] at h

private lemma lAdj_loopless : ∀ {k : ℕ} (x : LVert k), ¬ lAdj x x
  | 0, _, h => by simp [lAdj] at h
  | _ + 1, .root, h => by simp [lAdj] at h
  | _ + 1, .child _, h => by simp [lAdj] at h
  | _ + 1, .sub _ w, h => by simp only [lAdj] at h; exact lAdj_loopless w h.2

/-- The downward-tightness tree `L(k)` (`main.tex:145-147`). -/
def LTree (k : ℕ) : SimpleGraph (LVert k) where
  Adj := lAdj
  symm := ⟨fun _ _ h ↦ lAdj_symm h⟩
  loopless := ⟨fun x h ↦ lAdj_loopless x h⟩

private lemma lDepth_eq_zero_iff : ∀ {k : ℕ} (v : LVert k), lDepth v = 0 ↔ v = lRoot k
  | 0, .base => ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | _ + 1, .root => ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | _ + 1, .child _ => by simp [lDepth, lRoot]
  | _ + 1, .sub _ _ => by simp [lDepth, lRoot]

private lemma lAdj_parent_unique :
    ∀ {k : ℕ} (v u w : LVert k),
      (LTree k).Adj v u → (LTree k).Adj v w → lDepth u ≤ lDepth v → lDepth w ≤ lDepth v → u = w
  | 0, _, _, _, h, _, _, _ => by simp [LTree, lAdj] at h
  | k + 1, v, u, w, hvu, hvw, hu, hw => by
    cases v with
    | root =>
      cases u <;> simp [LTree, lAdj, lDepth] at hvu hu
    | child i =>
      cases u <;> cases w <;> simp [LTree, lAdj, lDepth] at hvu hvw hu hw
      rfl
    | sub i x =>
      cases u with
      | root => simp [LTree, lAdj] at hvu
      | child j =>
        rcases hvu with ⟨rfl, rfl⟩
        cases w with
        | root => simp [LTree, lAdj] at hvw
        | child j' =>
          rcases hvw with ⟨rfl, -⟩
          rfl
        | sub j' y =>
          rcases hvw with ⟨rfl, hxy⟩
          simp only [lDepth] at hw
          have hx0 : lDepth (lRoot k) = 0 := (lDepth_eq_zero_iff _).mpr rfl
          have hy0 : lDepth y = 0 := by omega
          have hyr : y = lRoot k := (lDepth_eq_zero_iff y).mp hy0
          exact (lAdj_loopless (lRoot k) (hyr ▸ hxy)).elim
      | sub j y =>
        rcases hvu with ⟨rfl, hxy⟩
        cases w with
        | root => simp [LTree, lAdj] at hvw
        | child j' =>
          rcases hvw with ⟨rfl, rfl⟩
          simp only [lDepth] at hu
          have hx0 : lDepth (lRoot k) = 0 := (lDepth_eq_zero_iff _).mpr rfl
          have hy0 : lDepth y = 0 := by omega
          have hyr : y = lRoot k := (lDepth_eq_zero_iff y).mp hy0
          exact (lAdj_loopless (lRoot k) (hyr ▸ hxy)).elim
        | sub j' z =>
          rcases hvw with ⟨rfl, hxz⟩
          simp only [lDepth] at hu hw
          have hyz := lAdj_parent_unique x y z hxy hxz (by omega) (by omega)
          rw [hyz]

/-- Every `LTree k` is a tree. -/
theorem isTree_LTree (k : ℕ) : (LTree k).IsTree := by
  have hreach : ∀ (n : ℕ) (v : LVert n), (LTree n).Reachable (lRoot n) v := by
    intro n
    induction n with
    | zero => intro v; cases v; exact Reachable.refl _
    | succ n ih =>
      intro v
      cases v with
      | root => exact Reachable.refl _
      | child i =>
        exact SimpleGraph.Adj.reachable (show (LTree (n + 1)).Adj .root (.child i) from trivial)
      | sub i w =>
        have h1 : (LTree (n + 1)).Adj .root (.child i) := trivial
        have h2 : (LTree (n + 1)).Adj (.child i) (.sub i (lRoot n)) := ⟨rfl, rfl⟩
        have h3 : (LTree (n + 1)).Reachable (.sub i (lRoot n)) (.sub i w) := by
          obtain ⟨q⟩ := ih w
          exact ⟨q.map
            { toFun := LVert.sub i
              map_rel' := fun h ↦ by simpa [LTree, lAdj] using h }⟩
        exact h1.reachable.trans (h2.reachable.trans h3)
  have _ : Nonempty (LVert k) := ⟨lRoot k⟩
  refine ⟨⟨fun u v ↦ (hreach k u).symm.trans (hreach k v)⟩,
    isAcyclic_of_height lDepth (fun v u w ↦ lAdj_parent_unique v u w)⟩

/-- Explicit characterization of adjacency in `graphSquare (LTree (k + 1))`. -/
private lemma graphSquare_LTree_adj_iff (k : ℕ) (x y : LVert (k + 1)) :
    (graphSquare (LTree (k + 1))).Adj x y ↔
      match x, y with
      | .root, .child _ => True
      | .child _, .root => True
      | .root, .sub _ w => w = lRoot k
      | .sub _ w, .root => w = lRoot k
      | .child i, .child j => i ≠ j
      | .child i, .sub j w => i = j ∧ (w = lRoot k ∨ (LTree k).Adj (lRoot k) w)
      | .sub i w, .child j => i = j ∧ (w = lRoot k ∨ (LTree k).Adj (lRoot k) w)
      | .sub i w₁, .sub j w₂ => i = j ∧ (graphSquare (LTree k)).Adj w₁ w₂
      | .root, .root => False := by
  rw [graphSquare_adj_iff]
  cases x <;> cases y
  · simp
  · simp [LTree, lAdj]
  · rename_i j w
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    constructor
    · rintro (h | ⟨z, h1, h2⟩)
      · exact h.elim
      · cases z with
        | root => simp [LTree] at h1
        | child _ => exact h2.2
        | sub _ _ => simp [LTree, lAdj] at h1
    · rintro rfl
      exact Or.inr ⟨.child j, trivial, ⟨rfl, rfl⟩⟩
  · simp [LTree, lAdj]
  · rename_i i j
    simp only [ne_eq, LVert.child.injEq]
    constructor
    · rintro ⟨hne, -⟩; exact hne
    · intro hne; exact ⟨hne, Or.inr ⟨.root, trivial, trivial⟩⟩
  · rename_i i j w
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨z, h1, h2⟩)
      · exact ⟨rfl, Or.inl rfl⟩
      · cases z with
        | root => simp [LTree, lAdj] at h2
        | child _ => simp [LTree, lAdj] at h1
        | sub r u =>
          rcases h1 with ⟨rfl, rfl⟩
          rcases h2 with ⟨rfl, hru⟩
          exact ⟨rfl, Or.inr hru⟩
    · rintro ⟨rfl, rfl | hadj⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨.sub i (lRoot k), ⟨rfl, rfl⟩, ⟨rfl, hadj⟩⟩
  · rename_i i w
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    constructor
    · rintro (h | ⟨z, h1, h2⟩)
      · exact h.elim
      · cases z with
        | root => simp [LTree] at h2
        | child _ => exact h1.2
        | sub _ _ => simp [LTree, lAdj] at h2
    · rintro rfl
      exact Or.inr ⟨.child i, ⟨rfl, rfl⟩, trivial⟩
  · rename_i i w j
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨z, h1, h2⟩)
      · exact ⟨rfl, Or.inl rfl⟩
      · cases z with
        | root => simp [LTree, lAdj] at h1
        | child _ => simp [LTree, lAdj] at h2
        | sub r u =>
          rcases h1 with ⟨rfl, hwu⟩
          rcases h2 with ⟨rfl, rfl⟩
          exact ⟨rfl, Or.inr (lAdj_symm hwu)⟩
    · rintro ⟨rfl, rfl | hadj⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨.sub i (lRoot k), ⟨rfl, lAdj_symm hadj⟩, ⟨rfl, rfl⟩⟩
  · rename_i i w₁ j w₂
    simp only [ne_eq, LVert.sub.injEq, graphSquare_adj_iff]
    constructor
    · rintro ⟨hne, ⟨rfl, hadj⟩ | ⟨z, h1, h2⟩⟩
      · exact ⟨rfl, fun hw ↦ hne ⟨rfl, hw⟩, Or.inl hadj⟩
      · cases z with
        | root => simp [LTree, lAdj] at h1
        | child r =>
          rcases h1 with ⟨rfl, rfl⟩
          rcases h2 with ⟨rfl, rfl⟩
          exact (hne ⟨rfl, rfl⟩).elim
        | sub r u =>
          rcases h1 with ⟨rfl, h1'⟩
          rcases h2 with ⟨rfl, h2'⟩
          exact ⟨rfl, fun hw ↦ hne ⟨rfl, hw⟩, Or.inr ⟨u, h1', h2'⟩⟩
    · rintro ⟨rfl, hne, hadj | ⟨u, h1, h2⟩⟩
      · exact ⟨fun h ↦ hne h.2, Or.inl ⟨rfl, hadj⟩⟩
      · exact ⟨fun h ↦ hne h.2, Or.inr ⟨.sub i u, ⟨rfl, h1⟩, ⟨rfl, h2⟩⟩⟩

/-- **Theorem 1, downward tightness** (`main.tex:145-163`): for every `k : ℕ`,
`linearMimWidth (LTree k) = k` and `linearMimWidth (graphSquare (LTree k)) = k`. -/
theorem linearMimWidth_LTree_and_square (k : ℕ) :
    linearMimWidth (LTree k) = k ∧ linearMimWidth (graphSquare (LTree k)) = k := by
  induction k with
  | zero =>
    have _ : Subsingleton (LVert 0) := ⟨fun a b ↦ by cases a; cases b; rfl⟩
    exact ⟨linearMimWidth_of_subsingleton _, linearMimWidth_of_subsingleton _⟩
  | succ k ih =>
    -- Step 1: `k + 1 ≤ linearMimWidth (LTree (k + 1))` via Lemma 2 (backward direction).
    have hlow : k + 1 ≤ linearMimWidth (LTree (k + 1)) := by
      refine linearMimWidth_ge_succ_of_exists_three_kNeighbors (isTree_LTree (k + 1))
        ⟨.root, three_le_card_kNeighbors_iff.mpr ⟨LVert.child, fun i j h ↦ by cases h; rfl, ?_⟩⟩
      intro i
      refine isKNeighbor_iff.mpr ⟨trivial, .sub i (lRoot k), by simp, ⟨rfl, rfl⟩, ?_⟩
      -- Identify `edgeComponent (LTree (k + 1)) (.sub i (lRoot k)) (.child i)` with `LTree k`.
      let S : Set (LVert (k + 1)) := edgeComponent (LTree (k + 1)) (.sub i (lRoot k)) (.child i)
      have hmem : ∀ w : LVert k, LVert.sub i w ∈ S := fun w ↦ by
        obtain ⟨q⟩ := (isTree_LTree k).connected (lRoot k) w
        have hq : ((LTree (k + 1)).deleteEdges {s(.sub i (lRoot k), .child i)}).Reachable
            (.sub i (lRoot k)) (.sub i w) := by
          refine ⟨q.map
            { toFun := LVert.sub i
              map_rel' := fun h ↦ deleteEdges_adj.mpr
                ⟨by simpa [LTree, lAdj] using h, ?_⟩ }⟩
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨-, hc⟩ | ⟨hc, -⟩ <;> cases hc
        exact mem_edgeComponent_iff.mpr hq
      let emb : LTree k ↪g (LTree (k + 1)).induce S :=
        { toFun := fun w ↦ ⟨.sub i w, hmem w⟩
          inj' := fun _ _ h ↦ by
            have := congrArg Subtype.val h
            cases this; rfl
          map_rel_iff' := by
            intro w₁ w₂
            change (LTree (k + 1)).Adj (.sub i w₁) (.sub i w₂) ↔ (LTree k).Adj w₁ w₂
            simp [LTree, lAdj] }
      exact ih.1.symm.le.trans (linearMimWidth_mono_embedding emb)
    -- Step 2: `linearMimWidth (graphSquare (LTree (k + 1))) ≤ k + 1` via the concatenated layout.
    have hup : linearMimWidth (graphSquare (LTree (k + 1))) ≤ k + 1 := by
      classical
      obtain ⟨σk, hσk⟩ := exists_optimal_layout (graphSquare (LTree k))
      rw [ih.2] at hσk
      let φ : LVert (k + 1) → ℕ ×ₗ ℕ := fun
        | .root => toLex (0, 0)
        | .sub i w => toLex (2 * i.val + 1, (σk w).val)
        | .child i => toLex (2 * i.val + 2, 0)
      have hφ_inj : Function.Injective φ := by
        intro x y h
        cases x <;> cases y <;> simp only [φ, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
        · rfl
        · omega
        · omega
        · omega
        · exact congrArg LVert.child (Fin.ext (by omega))
        · omega
        · omega
        · omega
        · rename_i i₁ w₁ i₂ w₂
          have hi : i₁ = i₂ := Fin.ext (by omega)
          subst hi
          exact congrArg (LVert.sub i₁) (σk.injective (Fin.ext h.2))
      obtain ⟨σ, hσ⟩ := exists_linearLayout_of_order φ hφ_inj
      rw [linearMimWidth_le_iff]
      refine ⟨σ, layoutMimWidth_le_iff.mpr fun cutIdx ↦ ?_⟩
      by_cases hcut0 : cutIdx = 0
      · subst hcut0; simp
      by_cases hcutHi : Nat.card (LVert (k + 1)) ≤ cutIdx
      · rw [prefixSet_eq_univ_of_le σ hcutHi, cutGraph_univ, mim_bot]; exact Nat.zero_le _
      have hcutLt : cutIdx < Nat.card (LVert (k + 1)) := Nat.lt_of_not_le hcutHi
      let wCut : LVert (k + 1) := σ.symm ⟨cutIdx, hcutLt⟩
      have hpref_iff : ∀ w : LVert (k + 1), w ∈ prefixSet σ cutIdx ↔ φ w < φ wCut := fun w ↦ by
        have h0 : (σ wCut).val = cutIdx := by simp [wCut]
        rw [mem_prefixSet_iff, ← h0, hσ]
      let bCut : ℕ := (ofLex (φ wCut)).1
      let dCut : ℕ := (ofLex (φ wCut)).2
      have hcut_eq : φ wCut = toLex (bCut, dCut) := rfl
      have hbCut_pos : 1 ≤ bCut := by
        have hne : wCut ≠ .root := by
          intro hr
          have h0 : (σ .root).val = cutIdx := by rw [← hr]; simp [wCut]
          have hmin : ∀ z : LVert (k + 1), (σ .root).val ≤ (σ z).val := by
            intro z
            by_cases hz : z = .root
            · rw [hz]
            · have hlt : φ .root < φ z := by
                cases z with
                | root => exact (hz rfl).elim
                | child i => simp [φ, Prod.Lex.lt_iff]
                | sub i w => simp [φ, Prod.Lex.lt_iff]
              exact le_of_lt ((hσ .root z).mpr hlt)
          have hzero : (σ .root).val = 0 := by
            have h0le := hmin (σ.symm ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hcutLt⟩)
            simp at h0le
            omega
          omega
        cases hwc : wCut with
        | root => exact (hne hwc).elim
        | child i => simp [bCut, hwc, φ]
        | sub i w => simp [bCut, hwc, φ]
      have hbCut_le : bCut ≤ 6 := by
        cases hwc : wCut with
        | root => simp [bCut, hwc, φ]
        | child i => simp [bCut, hwc, φ]; omega
        | sub i w => simp [bCut, hwc, φ]; omega
      have hdCut_even : bCut % 2 = 0 → dCut = 0 := by
        cases hwc : wCut with
        | root => intro _; simp [dCut, hwc, φ]
        | child i => intro _; simp [dCut, hwc, φ]
        | sub i w => intro h; simp [bCut, hwc, φ] at h
      let aStar : Fin 3 := ⟨(bCut - 1) / 2, by omega⟩
      have haStar_val : aStar.val = (bCut - 1) / 2 := rfl
      by_contra hgt
      push Not at hgt
      have hge : k + 2 ≤ mim (cutGraph (graphSquare (LTree (k + 1))) (prefixSet σ cutIdx)) := by
        omega
      obtain ⟨a, b, hab, hsep⟩ := le_mim_cutGraph_iff.mp hge
      let isInt : Fin (k + 2) → Prop :=
        fun idx ↦ (∃ w₁, a idx = .sub aStar w₁) ∧ (∃ w₂, b idx = .sub aStar w₂)
      let Iint : Finset (Fin (k + 2)) := Finset.univ.filter (fun idx ↦ isInt idx)
      let Iext : Finset (Fin (k + 2)) := Finset.univ.filter (fun idx ↦ ¬ isInt idx)
      -- Bound `Iint.card ≤ k`.
      have hIint_le : Iint.card ≤ k := by
        have hIint_mim :
            Iint.card ≤ mim (cutGraph (graphSquare (LTree k)) (prefixSet σk dCut)) := by
          rw [le_mim_cutGraph_iff]
          let eI : Fin Iint.card ≃ Iint := (Fintype.equivFinOfCardEq (Fintype.card_coe Iint)).symm
          have hw1_ex : ∀ u : Fin Iint.card, ∃ w : LVert k, a (eI u).1 = .sub aStar w :=
            fun u ↦ (Finset.mem_filter.mp (eI u).2).2.1
          have hw2_ex : ∀ u : Fin Iint.card, ∃ w : LVert k, b (eI u).1 = .sub aStar w :=
            fun u ↦ (Finset.mem_filter.mp (eI u).2).2.2
          refine ⟨fun u ↦ (hw1_ex u).choose, fun u ↦ (hw2_ex u).choose, ?_, ?_⟩
          · intro u
            have h1 := (hw1_ex u).choose_spec
            have h2 := (hw2_ex u).choose_spec
            have haLt : φ (a (eI u).1) < φ wCut := (hpref_iff _).mp (hab (eI u).1).1
            have hbGe : φ wCut ≤ φ (b (eI u).1) :=
              not_lt.mp (fun h ↦ (hab (eI u).1).2.1 ((hpref_iff _).mpr h))
            rw [h1, hcut_eq] at haLt
            rw [h2, hcut_eq] at hbGe
            simp only [φ, Prod.Lex.lt_iff, Prod.Lex.le_iff, ofLex_toLex] at haLt hbGe
            have hadj := (graphSquare_LTree_adj_iff k _ _).mp (hab (eI u).1).2.2
            rw [h1, h2] at hadj
            have hlt1 : (σk (hw1_ex u).choose).val < dCut := by omega
            have hge2 : dCut ≤ (σk (hw2_ex u).choose).val := by omega
            refine ⟨mem_prefixSet_iff.mpr hlt1,
              fun hmem ↦ by
                have hlt2 := mem_prefixSet_iff.mp hmem
                dsimp only at hlt2
                omega,
              hadj.2⟩
          · intro u v huv
            have hne : (eI u).1 ≠ (eI v).1 := fun h ↦ huv (eI.injective (Subtype.ext h))
            have h1u := (hw1_ex u).choose_spec
            have h2u := (hw2_ex u).choose_spec
            have h1v := (hw1_ex v).choose_spec
            have h2v := (hw2_ex v).choose_spec
            have hsep_uv := hsep (eI u).1 (eI v).1 hne
            refine ⟨fun h ↦ hsep_uv.1 (h1u.trans ((congrArg (LVert.sub aStar) h).trans h1v.symm)),
              fun h ↦ hsep_uv.2.1 (h2u.trans ((congrArg (LVert.sub aStar) h).trans h2v.symm)),
              fun hadj ↦ hsep_uv.2.2 ?_⟩
            rw [h1u, h2v, graphSquare_LTree_adj_iff]
            exact ⟨rfl, hadj⟩
        exact hIint_mim.trans
          ((mim_cutGraph_prefixSet_le_layoutMimWidth _ σk dCut).trans hσk.le)
      -- Bound `Iext.card ≤ 1`: every external crossing edge has one of three nested types.
      have hIext_le : Iext.card ≤ 1 := by
        by_contra hgt1
        have h2 : 2 ≤ Iext.card := by omega
        obtain ⟨s2, hs2sub, hs2card⟩ := Finset.exists_subset_card_eq h2
        obtain ⟨idx₁, idx₂, hne12, hs2eq⟩ := Finset.card_eq_two.mp hs2card
        have h1ext : ¬ isInt idx₁ :=
          (Finset.mem_filter.mp (hs2sub (hs2eq ▸ Finset.mem_insert_self _ _))).2
        have h2ext : ¬ isInt idx₂ := (Finset.mem_filter.mp
          (hs2sub (hs2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2
        have hext_char : ∀ idx : Fin (k + 2), ¬ isInt idx →
            b idx = .child aStar ∨
            (∃ j : Fin 3, a idx = .child j ∧ j.val < aStar.val ∧
              ∃ ℓ : Fin 3, b idx = .child ℓ ∧ aStar.val ≤ ℓ.val) ∨
            a idx = .root := by
          intro idx hnotInt
          have haLt : φ (a idx) < φ wCut := (hpref_iff _).mp (hab idx).1
          have hbGe : φ wCut ≤ φ (b idx) :=
            not_lt.mp (fun h ↦ (hab idx).2.1 ((hpref_iff _).mpr h))
          have hadj := (graphSquare_LTree_adj_iff k _ _).mp (hab idx).2.2
          rw [hcut_eq] at haLt hbGe
          generalize ha_eq : a idx = av at haLt hadj ⊢
          generalize hb_eq : b idx = bv at hbGe hadj ⊢
          cases av <;> cases bv
          all_goals simp only [φ, Prod.Lex.lt_iff, Prod.Lex.le_iff, ofLex_toLex] at haLt hbGe
          · exact hadj.elim
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inr rfl)
          · omega
          · rename_i i j
            have hi : i.val < aStar.val := by
              rcases haLt with hlt | ⟨heq, hpos⟩
              · omega
              · have := hdCut_even (by omega)
                omega
            have hj : aStar.val ≤ j.val := by omega
            exact Or.inr (Or.inl ⟨i, rfl, hi, j, rfl, hj⟩)
          · rename_i i j w
            rcases hadj with ⟨rfl, -⟩
            omega
          · omega
          · rename_i i w j
            rcases hadj with ⟨rfl, -⟩
            have hi : i = aStar := Fin.ext (by omega)
            exact Or.inl (congrArg LVert.child hi)
          · rename_i i w₁ j w₂
            rcases hadj with ⟨rfl, -⟩
            have hi : i = aStar := Fin.ext (by omega)
            subst hi
            exact (hnotInt ⟨⟨w₁, ha_eq⟩, ⟨w₂, hb_eq⟩⟩).elim
        rcases hext_char idx₁ h1ext with hb1 | ⟨j₁, ha1, hj1, ℓ₁, hb1, hℓ1⟩ | ha1 <;>
          rcases hext_char idx₂ h2ext with hb2 | ⟨j₂, ha2, hj2, ℓ₂, hb2, hℓ2⟩ | ha2
        · exact (hsep idx₁ idx₂ hne12).2.1 (hb1.trans hb2.symm)
        · refine (hsep idx₂ idx₁ hne12.symm).2.2 ?_
          rw [ha2, hb1, graphSquare_LTree_adj_iff]
          exact Fin.ne_of_val_ne (by omega)
        · refine (hsep idx₂ idx₁ hne12.symm).2.2 ?_
          rw [ha2, hb1, graphSquare_LTree_adj_iff]; trivial
        · refine (hsep idx₁ idx₂ hne12).2.2 ?_
          rw [ha1, hb2, graphSquare_LTree_adj_iff]
          exact Fin.ne_of_val_ne (by omega)
        · refine (hsep idx₁ idx₂ hne12).2.2 ?_
          rw [ha1, hb2, graphSquare_LTree_adj_iff]
          exact Fin.ne_of_val_ne (by omega)
        · refine (hsep idx₂ idx₁ hne12.symm).2.2 ?_
          rw [ha2, hb1, graphSquare_LTree_adj_iff]; trivial
        · refine (hsep idx₁ idx₂ hne12).2.2 ?_
          rw [ha1, hb2, graphSquare_LTree_adj_iff]; trivial
        · refine (hsep idx₁ idx₂ hne12).2.2 ?_
          rw [ha1, hb2, graphSquare_LTree_adj_iff]; trivial
        · exact (hsep idx₁ idx₂ hne12).1 (ha1.trans ha2.symm)
      have hsum : Iint.card + Iext.card = k + 2 := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (k + 2)))) isInt
        simpa [Iint, Iext] using h
      omega
    have hmid := linearMimWidth_le_linearMimWidth_square (isTree_LTree (k + 1))
    exact ⟨by omega, by omega⟩

end DownwardTightness

/-! ### 3. Upward Tightness: The Family `H(k)` (`main.tex:165-183`) -/

section UpwardTightness

/-- Vertex type of the upward-tightness rooted tree `H(k)` (`main.tex:165-167`):
`H(0)` is `K₁`; `H(k + 1)` has root `u`, three children `v₀, v₁, v₂`, and each `v_i` has three
children which are the roots of copies `S_{i, 0}, S_{i, 1}, S_{i, 2}` of `H(k)`. -/
inductive HVert : ℕ → Type
  | base : HVert 0
  | root {k : ℕ} : HVert (k + 1)
  | child {k : ℕ} (i : Fin 3) : HVert (k + 1)
  | sub {k : ℕ} (i a : Fin 3) (w : HVert k) : HVert (k + 1)
  deriving DecidableEq

/-- `HVert k` is finite for every `k : ℕ`. -/
instance instFiniteHVert : ∀ k : ℕ, Finite (HVert k)
  | 0 => Finite.of_equiv Unit
      { toFun := fun _ ↦ HVert.base
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun v ↦ by cases v; rfl }
  | k + 1 => by
      classical
      let instK : Fintype (HVert k) := @Fintype.ofFinite _ (instFiniteHVert k)
      have instSum : Finite (Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 3 × HVert k)) := inferInstance
      exact @Finite.of_equiv _ _ instSum
        { toFun := fun
            | .inl () => HVert.root
            | .inr (.inl i) => HVert.child i
            | .inr (.inr (i, a, w)) => HVert.sub i a w
          invFun := fun
            | .root => .inl ()
            | .child i => .inr (.inl i)
            | .sub i a w => .inr (.inr (i, a, w))
          left_inv := fun x ↦ by rcases x with ⟨⟩ | i | ⟨i, a, w⟩ <;> rfl
          right_inv := fun x ↦ by cases x <;> rfl }

/-- Root vertex of `H(k)`. -/
def hRoot : (k : ℕ) → HVert k
  | 0 => HVert.base
  | _ + 1 => HVert.root

/-- Depth of a vertex in `H(k)` from its root. -/
def hDepth : {k : ℕ} → HVert k → ℕ
  | 0, .base => 0
  | _ + 1, .root => 0
  | _ + 1, .child _ => 1
  | _ + 1, .sub _ _ w => hDepth w + 2

/-- Adjacency relation of the tree `H(k)`. -/
private def hAdj : {k : ℕ} → HVert k → HVert k → Prop
  | 0, _, _ => False
  | _ + 1, .root, .child _ => True
  | _ + 1, .child _, .root => True
  | k + 1, .child i, .sub j _ w => i = j ∧ w = hRoot k
  | k + 1, .sub i _ w, .child j => i = j ∧ w = hRoot k
  | _ + 1, .sub i a w₁, .sub j b w₂ => i = j ∧ a = b ∧ hAdj w₁ w₂
  | _ + 1, _, _ => False

private lemma hAdj_symm : ∀ {k : ℕ} {x y : HVert k}, hAdj x y → hAdj y x
  | 0, _, _, h => by simp [hAdj] at h
  | _ + 1, .root, .child _, _ => by simp [hAdj]
  | _ + 1, .child _, .root, _ => by simp [hAdj]
  | _ + 1, .child _, .sub _ _ _, h => by simp only [hAdj] at h ⊢; exact ⟨h.1.symm, h.2⟩
  | _ + 1, .sub _ _ _, .child _, h => by simp only [hAdj] at h ⊢; exact ⟨h.1.symm, h.2⟩
  | _ + 1, .sub _ _ _, .sub _ _ _, h => by
    simp only [hAdj] at h ⊢; exact ⟨h.1.symm, h.2.1.symm, hAdj_symm h.2.2⟩
  | _ + 1, .root, .root, h => by simp [hAdj] at h
  | _ + 1, .root, .sub _ _ _, h => by simp [hAdj] at h
  | _ + 1, .child _, .child _, h => by simp [hAdj] at h
  | _ + 1, .sub _ _ _, .root, h => by simp [hAdj] at h

private lemma hAdj_loopless : ∀ {k : ℕ} (x : HVert k), ¬ hAdj x x
  | 0, _, h => by simp [hAdj] at h
  | _ + 1, .root, h => by simp [hAdj] at h
  | _ + 1, .child _, h => by simp [hAdj] at h
  | _ + 1, .sub _ _ w, h => by simp only [hAdj] at h; exact hAdj_loopless w h.2.2

/-- The upward-tightness tree `H(k)` (`main.tex:165-167`). -/
def HTree (k : ℕ) : SimpleGraph (HVert k) where
  Adj := hAdj
  symm := ⟨fun _ _ h ↦ hAdj_symm h⟩
  loopless := ⟨fun x h ↦ hAdj_loopless x h⟩

private lemma hDepth_eq_zero_iff : ∀ {k : ℕ} (v : HVert k), hDepth v = 0 ↔ v = hRoot k
  | 0, .base => ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | _ + 1, .root => ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | _ + 1, .child _ => by simp [hDepth, hRoot]
  | _ + 1, .sub _ _ _ => by simp [hDepth, hRoot]

private lemma hAdj_parent_unique :
    ∀ {k : ℕ} (v u w : HVert k),
      (HTree k).Adj v u → (HTree k).Adj v w → hDepth u ≤ hDepth v → hDepth w ≤ hDepth v → u = w
  | 0, _, _, _, h, _, _, _ => by simp [HTree, hAdj] at h
  | k + 1, v, u, w, hvu, hvw, hu, hw => by
    cases v with
    | root =>
      cases u <;> simp [HTree, hAdj, hDepth] at hvu hu
    | child i =>
      cases u <;> cases w <;> simp [HTree, hAdj, hDepth] at hvu hvw hu hw
      rfl
    | sub i a x =>
      cases u with
      | root => simp [HTree, hAdj] at hvu
      | child j =>
        rcases hvu with ⟨rfl, rfl⟩
        cases w with
        | root => simp [HTree, hAdj] at hvw
        | child j' =>
          rcases hvw with ⟨rfl, -⟩
          rfl
        | sub j' b y =>
          rcases hvw with ⟨rfl, rfl, hxy⟩
          simp only [hDepth] at hw
          have hx0 : hDepth (hRoot k) = 0 := (hDepth_eq_zero_iff _).mpr rfl
          have hy0 : hDepth y = 0 := by omega
          have hyr : y = hRoot k := (hDepth_eq_zero_iff y).mp hy0
          exact (hAdj_loopless (hRoot k) (hyr ▸ hxy)).elim
      | sub j b y =>
        rcases hvu with ⟨rfl, rfl, hxy⟩
        cases w with
        | root => simp [HTree, hAdj] at hvw
        | child j' =>
          rcases hvw with ⟨rfl, rfl⟩
          simp only [hDepth] at hu
          have hx0 : hDepth (hRoot k) = 0 := (hDepth_eq_zero_iff _).mpr rfl
          have hy0 : hDepth y = 0 := by omega
          have hyr : y = hRoot k := (hDepth_eq_zero_iff y).mp hy0
          exact (hAdj_loopless (hRoot k) (hyr ▸ hxy)).elim
        | sub j' c z =>
          rcases hvw with ⟨rfl, rfl, hxz⟩
          simp only [hDepth] at hu hw
          have hyz := hAdj_parent_unique x y z hxy hxz (by omega) (by omega)
          rw [hyz]

/-- Every `HTree k` is a tree. -/
theorem isTree_HTree (k : ℕ) : (HTree k).IsTree := by
  have hreach : ∀ (n : ℕ) (v : HVert n), (HTree n).Reachable (hRoot n) v := by
    intro n
    induction n with
    | zero => intro v; cases v; exact Reachable.refl _
    | succ n ih =>
      intro v
      cases v with
      | root => exact Reachable.refl _
      | child i =>
        exact SimpleGraph.Adj.reachable (show (HTree (n + 1)).Adj .root (.child i) from trivial)
      | sub i a w =>
        have h1 : (HTree (n + 1)).Adj .root (.child i) := trivial
        have h2 : (HTree (n + 1)).Adj (.child i) (.sub i a (hRoot n)) := ⟨rfl, rfl⟩
        have h3 : (HTree (n + 1)).Reachable (.sub i a (hRoot n)) (.sub i a w) := by
          obtain ⟨q⟩ := ih w
          exact ⟨q.map
            { toFun := HVert.sub i a
              map_rel' := fun h ↦ by simpa [HTree, hAdj] using h }⟩
        exact h1.reachable.trans (h2.reachable.trans h3)
  have _ : Nonempty (HVert k) := ⟨hRoot k⟩
  refine ⟨⟨fun u v ↦ (hreach k u).symm.trans (hreach k v)⟩,
    isAcyclic_of_height hDepth (fun v u w ↦ hAdj_parent_unique v u w)⟩

/-- Explicit characterization of adjacency in `graphSquare (HTree (k + 1))`. -/
private lemma graphSquare_HTree_adj_iff (k : ℕ) (x y : HVert (k + 1)) :
    (graphSquare (HTree (k + 1))).Adj x y ↔
      match x, y with
      | .root, .child _ => True
      | .child _, .root => True
      | .root, .sub _ _ w => w = hRoot k
      | .sub _ _ w, .root => w = hRoot k
      | .child i, .child j => i ≠ j
      | .child i, .sub j _ w => i = j ∧ (w = hRoot k ∨ (HTree k).Adj (hRoot k) w)
      | .sub i _ w, .child j => i = j ∧ (w = hRoot k ∨ (HTree k).Adj (hRoot k) w)
      | .sub i a w₁, .sub j b w₂ =>
          i = j ∧ ((a = b ∧ (graphSquare (HTree k)).Adj w₁ w₂) ∨
            (a ≠ b ∧ w₁ = hRoot k ∧ w₂ = hRoot k))
      | .root, .root => False := by
  rw [graphSquare_adj_iff]
  cases x <;> cases y
  · simp
  · simp [HTree, hAdj]
  · rename_i j b w
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    constructor
    · rintro (h | ⟨z, h1, h2⟩)
      · exact h.elim
      · cases z with
        | root => simp [HTree] at h1
        | child _ => exact h2.2
        | sub _ _ _ => simp [HTree, hAdj] at h1
    · rintro rfl
      exact Or.inr ⟨.child j, trivial, ⟨rfl, rfl⟩⟩
  · simp [HTree, hAdj]
  · rename_i i j
    simp only [ne_eq, HVert.child.injEq]
    constructor
    · rintro ⟨hne, -⟩; exact hne
    · intro hne; exact ⟨hne, Or.inr ⟨.root, trivial, trivial⟩⟩
  · rename_i i j b w
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨z, h1, h2⟩)
      · exact ⟨rfl, Or.inl rfl⟩
      · cases z with
        | root => simp [HTree, hAdj] at h2
        | child _ => simp [HTree, hAdj] at h1
        | sub r c u =>
          rcases h1 with ⟨rfl, rfl⟩
          rcases h2 with ⟨rfl, rfl, hru⟩
          exact ⟨rfl, Or.inr hru⟩
    · rintro ⟨rfl, rfl | hadj⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨.sub i b (hRoot k), ⟨rfl, rfl⟩, ⟨rfl, rfl, hadj⟩⟩
  · rename_i i a w
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    constructor
    · rintro (h | ⟨z, h1, h2⟩)
      · exact h.elim
      · cases z with
        | root => simp [HTree] at h2
        | child _ => exact h1.2
        | sub _ _ _ => simp [HTree, hAdj] at h2
    · rintro rfl
      exact Or.inr ⟨.child i, ⟨rfl, rfl⟩, trivial⟩
  · rename_i i a w j
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨z, h1, h2⟩)
      · exact ⟨rfl, Or.inl rfl⟩
      · cases z with
        | root => simp [HTree, hAdj] at h1
        | child _ => simp [HTree, hAdj] at h2
        | sub r c u =>
          rcases h1 with ⟨rfl, rfl, hwu⟩
          rcases h2 with ⟨rfl, rfl⟩
          exact ⟨rfl, Or.inr (hAdj_symm hwu)⟩
    · rintro ⟨rfl, rfl | hadj⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨.sub i a (hRoot k), ⟨rfl, rfl, hAdj_symm hadj⟩, ⟨rfl, rfl⟩⟩
  · rename_i i a w₁ j b w₂
    simp only [ne_eq, HVert.sub.injEq, graphSquare_adj_iff]
    constructor
    · rintro ⟨hne, ⟨rfl, rfl, hadj⟩ | ⟨z, h1, h2⟩⟩
      · exact ⟨rfl, Or.inl ⟨rfl, fun hw ↦ hne ⟨rfl, rfl, hw⟩, Or.inl hadj⟩⟩
      · cases z with
        | root => simp [HTree, hAdj] at h1
        | child r =>
          rcases h1 with ⟨rfl, rfl⟩
          rcases h2 with ⟨rfl, rfl⟩
          have hab : a ≠ b := fun h ↦ hne ⟨rfl, h, rfl⟩
          exact ⟨rfl, Or.inr ⟨hab, rfl, rfl⟩⟩
        | sub r c u =>
          rcases h1 with ⟨rfl, rfl, h1'⟩
          rcases h2 with ⟨rfl, rfl, h2'⟩
          exact ⟨rfl, Or.inl ⟨rfl, fun hw ↦ hne ⟨rfl, rfl, hw⟩, Or.inr ⟨u, h1', h2'⟩⟩⟩
    · rintro ⟨rfl, ⟨rfl, hne, hadj | ⟨u, h1, h2⟩⟩ | ⟨hab, rfl, rfl⟩⟩
      · exact ⟨fun h ↦ hne h.2.2, Or.inl ⟨rfl, rfl, hadj⟩⟩
      · exact ⟨fun h ↦ hne h.2.2, Or.inr ⟨.sub i a u, ⟨rfl, rfl, h1⟩, ⟨rfl, rfl, h2⟩⟩⟩
      · exact ⟨fun h ↦ hab h.2.1, Or.inr ⟨.child i, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

/-- For every `k ≥ 1`, `H(k)^2 \ {hRoot k}` is connected. -/
private lemma connected_graphSquare_HTree_compl_root (k : ℕ) :
    ((graphSquare (HTree (k + 1))).induce ({hRoot (k + 1)}ᶜ : Set (HVert (k + 1)))).Connected := by
  let S : Set (HVert (k + 1)) := {hRoot (k + 1)}ᶜ
  have _ : Nonempty S := ⟨⟨.child 0, by simp [S, hRoot]⟩⟩
  have hreach_c0 : ∀ z : S, ((graphSquare (HTree (k + 1))).induce S).Reachable
      ⟨.child 0, by simp [S, hRoot]⟩ z := by
    rintro ⟨z, hz⟩
    cases z with
    | root => exact (hz rfl).elim
    | child i =>
      by_cases hi : i = 0
      · subst hi; exact Reachable.refl _
      · exact SimpleGraph.Adj.reachable
          ((graphSquare_HTree_adj_iff k (.child 0) (.child i)).mpr (Ne.symm hi))
    | sub i a w =>
      have h0i : ((graphSquare (HTree (k + 1))).induce S).Reachable
          ⟨.child 0, by simp [S, hRoot]⟩ ⟨.child i, by simp [S, hRoot]⟩ := by
        by_cases hi : i = 0
        · subst hi; exact Reachable.refl _
        · exact SimpleGraph.Adj.reachable
            ((graphSquare_HTree_adj_iff k (.child 0) (.child i)).mpr (Ne.symm hi))
      have hir : ((graphSquare (HTree (k + 1))).induce S).Adj
          ⟨.child i, by simp [S, hRoot]⟩ ⟨.sub i a (hRoot k), by simp [S, hRoot]⟩ :=
        (graphSquare_HTree_adj_iff k _ _).mpr ⟨rfl, Or.inl rfl⟩
      have hrw : ((graphSquare (HTree (k + 1))).induce S).Reachable
          ⟨.sub i a (hRoot k), by simp [S, hRoot]⟩ ⟨.sub i a w, hz⟩ := by
        obtain ⟨q⟩ := (isTree_HTree k).connected (hRoot k) w
        let f : HTree k →g (graphSquare (HTree (k + 1))).induce S :=
          { toFun := fun u ↦ ⟨HVert.sub i a u, by simp [S, hRoot]⟩
            map_rel' := fun {u v} h ↦
              (graphSquare_HTree_adj_iff k (.sub i a u) (.sub i a v)).mpr
                ⟨rfl, Or.inl ⟨rfl, le_graphSquare _ h⟩⟩ }
        exact ⟨q.map f⟩
      exact h0i.trans (hir.reachable.trans hrw)
  exact ⟨fun u v ↦ (hreach_c0 u).symm.trans (hreach_c0 v)⟩

/-- **Theorem 1, upward tightness** (`main.tex:165-183`): for every `k : ℕ`,
`linearMimWidth (HTree k) = k`, `linearMimWidth (graphSquare (HTree k)) = 2 * k`, and
`linearMimWidth ((graphSquare (HTree k)).induce {hRoot k}ᶜ) = 2 * k`. -/
theorem linearMimWidth_HTree_and_square (k : ℕ) :
    linearMimWidth (HTree k) = k ∧
    linearMimWidth (graphSquare (HTree k)) = 2 * k ∧
    linearMimWidth ((graphSquare (HTree k)).induce ({hRoot k}ᶜ : Set (HVert k))) = 2 * k := by
  induction k with
  | zero =>
    have _ : Subsingleton (HVert 0) := ⟨fun a b ↦ by cases a; cases b; rfl⟩
    have _ : Subsingleton ({hRoot 0}ᶜ : Set (HVert 0)) :=
      ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    exact ⟨linearMimWidth_of_subsingleton _, linearMimWidth_of_subsingleton _,
      linearMimWidth_of_subsingleton _⟩
  | succ k ih =>
    -- Step 1: `linearMimWidth (HTree (k + 1)) = k + 1` (Lemma 1 on `Walk.nil` and Lemma 2).
    have hH_le : linearMimWidth (HTree (k + 1)) ≤ k + 1 := by
      refine linearMimWidth_le_succ_of_path_components (isTree_HTree (k + 1))
        (p := (Walk.nil : (HTree (k + 1)).Walk .root .root)) Walk.IsPath.nil ?_
      intro C
      let R : Set (HVert (k + 1)) :=
        (closedNeighborSetOfSet (HTree (k + 1))
          {v | v ∈ (Walk.nil : (HTree (k + 1)).Walk .root .root).support})ᶜ
      obtain ⟨w₀, hw₀⟩ := C.nonempty_supp
      have hw₀_sub : ∃ i a u, w₀.1 = HVert.sub i a u := by
        cases h : w₀.1 with
        | root => exact (w₀.2 (subset_closedNeighborSetOfSet _ _ (by simp [h]))).elim
        | child i =>
          exact (w₀.2 (mem_closedNeighborSetOfSet_iff.mpr
            (Or.inr ⟨.root, by simp, by rw [h]; trivial⟩))).elim
        | sub i a u => exact ⟨i, a, u, rfl⟩
      obtain ⟨i₀, a₀, u₀, hu₀⟩ := hw₀_sub
      -- Every vertex in `C.supp` has the form `HVert.sub i₀ a₀ u`, so `C.toSimpleGraph ↪g HTree k`.
      have hsame_branch : ∀ z ∈ C.supp, ∃ u : HVert k, z.1 = HVert.sub i₀ a₀ u := by
        intro z hz
        rw [ConnectedComponent.mem_supp_iff] at hw₀ hz
        obtain ⟨q⟩ := ConnectedComponent.exact (hw₀.trans hz.symm)
        suffices ∀ {x y : R} (_ : ((HTree (k + 1)).induce R).Walk x y),
            (∃ u, x.1 = HVert.sub i₀ a₀ u) → (∃ u, y.1 = HVert.sub i₀ a₀ u) from
          this q ⟨u₀, hu₀⟩
        intro x y q'
        induction q' with
        | nil => exact id
        | @cons x m y hxm _ ihq =>
          rintro ⟨u, hxu⟩
          apply ihq
          have hadj : (HTree (k + 1)).Adj x.1 m.1 := hxm
          rw [hxu] at hadj
          cases hm : m.1 with
          | root => rw [hm] at hadj; exact hadj.elim
          | child j =>
            exact (m.2 (mem_closedNeighborSetOfSet_iff.mpr
              (Or.inr ⟨.root, by simp, by rw [hm]; trivial⟩))).elim
          | sub j b v =>
            rw [hm] at hadj
            rcases hadj with ⟨rfl, rfl, -⟩
            exact ⟨v, rfl⟩
      let emb : C.toSimpleGraph ↪g HTree k :=
        { toFun := fun z ↦ (hsame_branch z.1 z.2).choose
          inj' := fun z₁ z₂ heq ↦ by
            have h1 := (hsame_branch z₁.1 z₁.2).choose_spec
            have h2 := (hsame_branch z₂.1 z₂.2).choose_spec
            exact Subtype.ext (Subtype.ext
              (h1.trans ((congrArg (HVert.sub i₀ a₀) heq).trans h2.symm)))
          map_rel_iff' := by
            intro z₁ z₂
            have h1 := (hsame_branch z₁.1 z₁.2).choose_spec
            have h2 := (hsame_branch z₂.1 z₂.2).choose_spec
            change (HTree k).Adj (hsame_branch z₁.1 z₁.2).choose (hsame_branch z₂.1 z₂.2).choose ↔
              (HTree (k + 1)).Adj z₁.1.1 z₂.1.1
            conv_rhs => rw [h1, h2]
            simp [HTree, hAdj] }
      exact (linearMimWidth_mono_embedding emb).trans ih.1.le
    have hH_ge : k + 1 ≤ linearMimWidth (HTree (k + 1)) := by
      refine linearMimWidth_ge_succ_of_exists_three_kNeighbors (isTree_HTree (k + 1))
        ⟨.root, three_le_card_kNeighbors_iff.mpr ⟨HVert.child, fun i j h ↦ by cases h; rfl, ?_⟩⟩
      intro i
      refine isKNeighbor_iff.mpr ⟨trivial, .sub i 0 (hRoot k), by simp, ⟨rfl, rfl⟩, ?_⟩
      let S : Set (HVert (k + 1)) := edgeComponent (HTree (k + 1)) (.sub i 0 (hRoot k)) (.child i)
      have hmem : ∀ w : HVert k, HVert.sub i 0 w ∈ S := fun w ↦ by
        obtain ⟨q⟩ := (isTree_HTree k).connected (hRoot k) w
        have hq : ((HTree (k + 1)).deleteEdges {s(.sub i 0 (hRoot k), .child i)}).Reachable
            (.sub i 0 (hRoot k)) (.sub i 0 w) := by
          refine ⟨q.map
            { toFun := HVert.sub i 0
              map_rel' := fun h ↦ deleteEdges_adj.mpr
                ⟨by simpa [HTree, hAdj] using h, ?_⟩ }⟩
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨-, hc⟩ | ⟨hc, -⟩ <;> cases hc
        exact mem_edgeComponent_iff.mpr hq
      let emb : HTree k ↪g (HTree (k + 1)).induce S :=
        { toFun := fun w ↦ ⟨.sub i 0 w, hmem w⟩
          inj' := fun _ _ h ↦ by
            have := congrArg Subtype.val h
            cases this; rfl
          map_rel_iff' := by
            intro w₁ w₂
            change (HTree (k + 1)).Adj (.sub i 0 w₁) (.sub i 0 w₂) ↔ (HTree k).Adj w₁ w₂
            simp [HTree, hAdj] }
      exact ih.1.symm.le.trans (linearMimWidth_mono_embedding emb)
    have hH_eq : linearMimWidth (HTree (k + 1)) = k + 1 := le_antisymm hH_le hH_ge
    -- Step 2: Double application of Lemma 3 inside `H' = (H(k + 1))^2 \ {root}`.
    let Rroot : Set (HVert (k + 1)) := {hRoot (k + 1)}ᶜ
    let H' : SimpleGraph Rroot := (graphSquare (HTree (k + 1))).induce Rroot
    let T' : Fin 3 → Set Rroot := fun i ↦ {z : Rroot | ∃ a w, z.1 = HVert.sub i a w}
    -- Each `H'.induce (T' i)` is connected and has `lmw ≥ 2 * k + 1`.
    have hT'_conn : ∀ i : Fin 3, (H'.induce (T' i)).Connected := by
      intro i
      let r0 : T' i := ⟨⟨.sub i 0 (hRoot k), by simp [Rroot, hRoot]⟩, ⟨0, hRoot k, rfl⟩⟩
      have _ : Nonempty (T' i) := ⟨r0⟩
      have hreach : ∀ z : T' i, (H'.induce (T' i)).Reachable r0 z := by
        rintro ⟨⟨z, hzR⟩, a, w, hzw⟩
        dsimp only at hzw
        subst hzw
        have h0a : (H'.induce (T' i)).Reachable r0
            ⟨⟨.sub i a (hRoot k), by simp [Rroot, hRoot]⟩, ⟨a, hRoot k, rfl⟩⟩ := by
          by_cases ha : a = 0
          · subst ha; exact Reachable.refl _
          · exact SimpleGraph.Adj.reachable
              ((graphSquare_HTree_adj_iff k _ _).mpr ⟨rfl, Or.inr ⟨Ne.symm ha, rfl, rfl⟩⟩)
        have haw : (H'.induce (T' i)).Reachable
            ⟨⟨.sub i a (hRoot k), by simp [Rroot, hRoot]⟩, ⟨a, hRoot k, rfl⟩⟩
            ⟨⟨.sub i a w, hzR⟩, ⟨a, w, rfl⟩⟩ := by
          obtain ⟨q⟩ := (isTree_HTree k).connected (hRoot k) w
          let f : HTree k →g H'.induce (T' i) :=
            { toFun := fun u ↦ ⟨⟨HVert.sub i a u, by simp [Rroot, hRoot]⟩, ⟨a, u, rfl⟩⟩
              map_rel' := fun {u v} h ↦
                (graphSquare_HTree_adj_iff k (.sub i a u) (.sub i a v)).mpr
                  ⟨rfl, Or.inl ⟨rfl, le_graphSquare _ h⟩⟩ }
          exact ⟨q.map f⟩
        exact h0a.trans haw
      exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
    have hT'_lmw : ∀ i : Fin 3, 2 * k + 1 ≤ linearMimWidth (H'.induce (T' i)) := by
      intro i
      cases k with
      | zero =>
        rw [one_le_linearMimWidth_iff]
        refine ⟨⟨⟨.sub i 0 (hRoot 0), by simp [Rroot, hRoot]⟩, ⟨0, hRoot 0, rfl⟩⟩,
          ⟨⟨.sub i 1 (hRoot 0), by simp [Rroot, hRoot]⟩, ⟨1, hRoot 0, rfl⟩⟩, ?_⟩
        exact (graphSquare_HTree_adj_iff 0 _ _).mpr ⟨rfl, Or.inr ⟨by decide, rfl, rfl⟩⟩
      | succ m =>
        let S' : Fin 3 → Set (T' i) :=
          fun a ↦ {z : T' i | ∃ w : HVert (m + 1), w ≠ hRoot (m + 1) ∧ z.1.1 = HVert.sub i a w}
        have hS'_iso : ∀ a : Fin 3,
            ((H'.induce (T' i)).induce (S' a)) ≃g
              ((graphSquare (HTree (m + 1))).induce ({hRoot (m + 1)}ᶜ : Set (HVert (m + 1)))) := by
          intro a
          refine
            { toFun := fun z ↦ ⟨z.2.choose, z.2.choose_spec.1⟩
              invFun := fun w ↦ ⟨⟨⟨.sub i a w.1, by simp [Rroot, hRoot]⟩, ⟨a, w.1, rfl⟩⟩,
                ⟨w.1, w.2, rfl⟩⟩
              left_inv := fun z ↦ by
                have h := z.2.choose_spec.2
                exact Subtype.ext (Subtype.ext (Subtype.ext h.symm))
              right_inv := fun w ↦ by
                apply Subtype.ext
                dsimp only
                let z : S' a :=
                  ⟨⟨⟨.sub i a w.1, by simp [Rroot, hRoot]⟩, ⟨a, w.1, rfl⟩⟩, ⟨w.1, w.2, rfl⟩⟩
                have h2 : HVert.sub i a w.1 = HVert.sub i a z.2.choose := z.2.choose_spec.2
                simp only [HVert.sub.injEq] at h2
                exact h2.2.2.symm
              map_rel_iff' := by
                intro x y
                have hx := x.2.choose_spec.2
                have hy := y.2.choose_spec.2
                change (graphSquare (HTree (m + 1))).Adj x.2.choose y.2.choose ↔
                  (graphSquare (HTree (m + 1 + 1))).Adj x.1.1.1 y.1.1.1
                conv_rhs => rw [hx, hy, graphSquare_HTree_adj_iff (m + 1)]
                simp }
        have hlt : 2 * (m + 1) < linearMimWidth (H'.induce (T' i)) :=
          linearMimWidth_gt_of_three_parts (C := S')
            (fun a ↦ (hS'_iso a).connected_iff.mpr (connected_graphSquare_HTree_compl_root m))
            (fun a b hab ↦ two_le_edist_between_iff.mpr ⟨Set.disjoint_left.mpr fun z hza hzb ↦ by
                rcases hza with ⟨w₁, -, h1⟩
                rcases hzb with ⟨w₂, -, h2⟩
                have := h1.symm.trans h2
                cases this
                exact hab rfl,
              fun x hx y hy hadj ↦ by
                rcases hx with ⟨w₁, hw₁, h1⟩
                rcases hy with ⟨w₂, hw₂, h2⟩
                have hadj' : (graphSquare (HTree (m + 1 + 1))).Adj x.1.1 y.1.1 := hadj
                rw [h1, h2, graphSquare_HTree_adj_iff] at hadj'
                rcases hadj'.2 with ⟨rfl, -⟩ | ⟨-, hr1, -⟩
                · exact hab rfl
                · exact hw₁ hr1⟩)
            (fun a ↦ by
              rw [linearMimWidth_congr (hS'_iso a)]
              exact ih.2.2.ge)
            (fun a b c hab hca hcb ↦ by
              let wa : T' i := ⟨⟨.sub i a (.child 0), by simp [Rroot, hRoot]⟩, ⟨a, .child 0, rfl⟩⟩
              let ra : T' i := ⟨⟨.sub i a .root, by simp [Rroot, hRoot]⟩, ⟨a, .root, rfl⟩⟩
              let rb : T' i := ⟨⟨.sub i b .root, by simp [Rroot, hRoot]⟩, ⟨b, .root, rfl⟩⟩
              let wb : T' i := ⟨⟨.sub i b (.child 0), by simp [Rroot, hRoot]⟩, ⟨b, .child 0, rfl⟩⟩
              have hc0r : (HTree (m + 1)).Adj (.child 0) .root := trivial
              have hrc0 : (HTree (m + 1)).Adj .root (.child 0) := trivial
              have h1 : (H'.induce (T' i)).Adj wa ra :=
                (graphSquare_HTree_adj_iff (m + 1) _ _).mpr
                  ⟨rfl, Or.inl ⟨rfl, le_graphSquare _ hc0r⟩⟩
              have h2 : (H'.induce (T' i)).Adj ra rb :=
                (graphSquare_HTree_adj_iff (m + 1) _ _).mpr ⟨rfl, Or.inr ⟨hab, rfl, rfl⟩⟩
              have h3 : (H'.induce (T' i)).Adj rb wb :=
                (graphSquare_HTree_adj_iff (m + 1) _ _).mpr
                  ⟨rfl, Or.inl ⟨rfl, le_graphSquare _ hrc0⟩⟩
              refine ⟨wa, ⟨.child 0, by simp [hRoot], rfl⟩, wb, ⟨.child 0, by simp [hRoot], rfl⟩,
                Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)), ?_⟩
              intro z hz
              rw [notMem_closedNeighborSetOfSet_iff]
              have hz_ab : ∃ d u, (d = a ∨ d = b) ∧ z.1.1 = HVert.sub i d u := by
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at hz
                rcases hz with rfl | rfl | rfl | rfl
                · exact ⟨a, .child 0, Or.inl rfl, rfl⟩
                · exact ⟨a, .root, Or.inl rfl, rfl⟩
                · exact ⟨b, .root, Or.inr rfl, rfl⟩
                · exact ⟨b, .child 0, Or.inr rfl, rfl⟩
              obtain ⟨d, u, hd, hzu⟩ := hz_ab
              have hdc : d ≠ c := hd.elim (fun h ↦ h ▸ hca.symm) (fun h ↦ h ▸ hcb.symm)
              refine ⟨?_, ?_⟩
              · rintro ⟨w, -, hzc⟩
                have := hzu.symm.trans hzc
                cases this
                exact hdc rfl
              · rintro y ⟨w, hw, hyc⟩ hadj
                have hadj' : (graphSquare (HTree (m + 1 + 1))).Adj y.1.1 z.1.1 := hadj
                rw [hyc, hzu, graphSquare_HTree_adj_iff] at hadj'
                rcases hadj'.2 with ⟨rfl, -⟩ | ⟨-, hrw, -⟩
                · exact hdc rfl
                · exact hw hrw)
        omega
    -- Apply Lemma 3 a second time in `H'` to `T' 0, T' 1, T' 2`.
    have hH'_gt : 2 * k + 1 < linearMimWidth H' :=
      linearMimWidth_gt_of_three_parts (C := T') hT'_conn
        (fun i j hij ↦ two_le_edist_between_iff.mpr ⟨Set.disjoint_left.mpr fun z hzi hzj ↦ by
            rcases hzi with ⟨a₁, w₁, h1⟩
            rcases hzj with ⟨a₂, w₂, h2⟩
            have := h1.symm.trans h2
            cases this
            exact hij rfl,
          fun x hx y hy hadj ↦ by
            rcases hx with ⟨a₁, w₁, h1⟩
            rcases hy with ⟨a₂, w₂, h2⟩
            have hadj' : (graphSquare (HTree (k + 1))).Adj x.1 y.1 := hadj
            rw [h1, h2, graphSquare_HTree_adj_iff] at hadj'
            exact hij hadj'.1⟩)
        hT'_lmw
        (fun i j m hij hmi hmj ↦ by
          let ri : Rroot := ⟨.sub i 0 (hRoot k), by simp [Rroot, hRoot]⟩
          let vi : Rroot := ⟨.child i, by simp [Rroot, hRoot]⟩
          let vj : Rroot := ⟨.child j, by simp [Rroot, hRoot]⟩
          let rj : Rroot := ⟨.sub j 0 (hRoot k), by simp [Rroot, hRoot]⟩
          have h1 : H'.Adj ri vi := (graphSquare_HTree_adj_iff k _ _).mpr ⟨rfl, Or.inl rfl⟩
          have h2 : H'.Adj vi vj := (graphSquare_HTree_adj_iff k _ _).mpr hij
          have h3 : H'.Adj vj rj := (graphSquare_HTree_adj_iff k _ _).mpr ⟨rfl, Or.inl rfl⟩
          refine ⟨ri, ⟨0, hRoot k, rfl⟩, rj, ⟨0, hRoot k, rfl⟩,
            Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)), ?_⟩
          intro z hz
          rw [notMem_closedNeighborSetOfSet_iff]
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · refine ⟨(by rintro ⟨_, _, h⟩; cases h; exact hmi rfl),
              fun y ⟨_, _, hy⟩ hadj ↦ by
                have hadj' : (graphSquare (HTree (k + 1))).Adj y.1 _ := hadj
                rw [hy, graphSquare_HTree_adj_iff] at hadj'
                exact hmi hadj'.1⟩
          · refine ⟨(by rintro ⟨_, _, h⟩; cases h),
              fun y ⟨_, _, hy⟩ hadj ↦ by
                have hadj' : (graphSquare (HTree (k + 1))).Adj y.1 _ := hadj
                rw [hy, graphSquare_HTree_adj_iff] at hadj'
                exact hmi hadj'.1⟩
          · refine ⟨(by rintro ⟨_, _, h⟩; cases h),
              fun y ⟨_, _, hy⟩ hadj ↦ by
                have hadj' : (graphSquare (HTree (k + 1))).Adj y.1 _ := hadj
                rw [hy, graphSquare_HTree_adj_iff] at hadj'
                exact hmj hadj'.1⟩
          · refine ⟨(by rintro ⟨_, _, h⟩; cases h; exact hmj rfl),
              fun y ⟨_, _, hy⟩ hadj ↦ by
                have hadj' : (graphSquare (HTree (k + 1))).Adj y.1 _ := hadj
                rw [hy, graphSquare_HTree_adj_iff] at hadj'
                exact hmj hadj'.1⟩)
    have hH'_le_sq : linearMimWidth H' ≤ linearMimWidth (graphSquare (HTree (k + 1))) :=
      linearMimWidth_induce_le _ _
    have hsq_le : linearMimWidth (graphSquare (HTree (k + 1))) ≤ 2 * (k + 1) := by
      have := linearMimWidth_square_le_two_mul (HTree (k + 1))
      omega
    exact ⟨hH_eq, by omega, by change linearMimWidth H' = 2 * (k + 1); omega⟩

end UpwardTightness

/-! ### 4. Headline Theorem 1 and Concrete Non-Vacuity Witnesses -/

section MainTheoremAndWitnesses

/-- **Theorem 1, bounds** (`main.tex:129-131`): for any finite tree `T` with `linearMimWidth T = k`,
`k ≤ linearMimWidth (graphSquare T) ∧ linearMimWidth (graphSquare T) ≤ 2 * k`. -/
theorem theorem_linearMimWidth_square_bounds {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hk : linearMimWidth T = k) :
    k ≤ linearMimWidth (graphSquare T) ∧ linearMimWidth (graphSquare T) ≤ 2 * k := by
  subst hk
  exact ⟨linearMimWidth_le_linearMimWidth_square hT, linearMimWidth_square_le_two_mul T⟩

/-- **Theorem 1, tightness** (`main.tex:129-131`): for every `k : ℕ`, both the lower bound
`linearMimWidth (T^2) = k` and the upper bound `linearMimWidth (T^2) = 2 * k` are achieved by
finite trees with `linearMimWidth T = k`. -/
theorem theorem_linearMimWidth_square_tight (k : ℕ) :
    (∃ (V : Type) (_ : Finite V) (T : SimpleGraph V),
      T.IsTree ∧ linearMimWidth T = k ∧ linearMimWidth (graphSquare T) = k) ∧
    (∃ (V : Type) (_ : Finite V) (T : SimpleGraph V),
      T.IsTree ∧ linearMimWidth T = k ∧ linearMimWidth (graphSquare T) = 2 * k) :=
  ⟨⟨LVert k, inferInstance, LTree k, isTree_LTree k, linearMimWidth_LTree_and_square k⟩,
   ⟨HVert k, inferInstance, HTree k, isTree_HTree k, (linearMimWidth_HTree_and_square k).1,
     (linearMimWidth_HTree_and_square k).2.1⟩⟩

/-- Concrete non-degenerate intended-domain witness at `k = 2`: `LTree 2` and `HTree 2` are finite
trees of linear MIM-width `2` whose squares attain linear MIM-width `2` and `4`, respectively. -/
theorem witness_tightness_k_two :
    (LTree 2).IsTree ∧ linearMimWidth (LTree 2) = 2 ∧
    linearMimWidth (graphSquare (LTree 2)) = 2 ∧
    (HTree 2).IsTree ∧ linearMimWidth (HTree 2) = 2 ∧
    linearMimWidth (graphSquare (HTree 2)) = 4 :=
  ⟨isTree_LTree 2, (linearMimWidth_LTree_and_square 2).1, (linearMimWidth_LTree_and_square 2).2,
   isTree_HTree 2, (linearMimWidth_HTree_and_square 2).1, (linearMimWidth_HTree_and_square 2).2.1⟩

end MainTheoremAndWitnesses

end Papers.arxiv_2310_15754
