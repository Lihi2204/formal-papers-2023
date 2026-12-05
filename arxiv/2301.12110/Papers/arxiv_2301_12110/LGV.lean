module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slava Naprienko, "Free fermionic Schur
   functions", arXiv:2301.12110, https://arxiv.org/abs/2301.12110, DOI:
   https://doi.org/10.1016/j.aim.2023.109413. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12110.Defs
public import PaperLib.Combinatorics.Network.GesselViennot

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Lindström–Gessel–Viennot Lemma for the Free Fermionic Six-Vertex Model

This module formalizes Appendix A (, lines 1999–2200) of Slava Naprienko,
*Free fermionic Schur functions* (`arXiv:2301.12110`), establishing the determinant formula for
the partition function of an $n \times m$ free-fermionic six-vertex grid in terms of single-path
partition functions.

## Main declarations

- `lgv_lemma`: order-preserving Lindström–Gessel–Viennot lemma bridging
  `TauCeti.det_totalPathWeight_eq_sum_nonIntersecting_id`.
- `SVNode`, `SVEdge`, `svNodeRank`, `svEdge_isAcyclic`, `edgeWeight`: the finite acyclic directed
  graph associated to an $n \times m$ six-vertex grid and its edge weights.
- `entryPosToNode`, `exitPosToNode`, `diagCoord`, `svWalk_not_disjoint_of_cross`,
  `sv_nonIntersecting_perm_eq_one`: boundary orderings and discrete planarity / order-preservation.
- `leftOfEntries`, `topOfEntries`, `botOfExits`, `rightOfExits`, `onePathPartitionFn`,
  `sum_nonIntersecting_eq_gridPartitionFn`, `totalPathWeight_eq_onePathPartitionFn`: local
  vertex bijection and weight preservation between non-intersecting path tuples and grid states.
- `sv_lgv`, `sv_lgv_unnormalized`, `sv_lgv_top_bot`, `sv_lgv_top_bot_unnormalized`: Proposition
  `lem:svlgv` over any commutative ring `R`, over a field `K` with `a1 ≠ 0`, and top-to-bottom
  specializations.

## Source correspondence

Source file: `ffschur.tex` (`arXiv:2301.12110`).

- Appendix A, Lemma (The LGV lemma, lines 2008–2014): `lgv_lemma`.
- Appendix A, Figures `fig:svlgvgraph` & `fig:nonintersectingweights` (lines 2033–2135):
  `SVNode`, `SVEdge`, `svNodeRank`, `svEdge_isAcyclic`, `edgeWeight`.
- Appendix A, Proposition `lem:svlgv` (lines 2137–2200): `sv_lgv`, `sv_lgv_unnormalized`,
  `sv_lgv_top_bot`, `sv_lgv_top_bot_unnormalized`.

## Formalization Notes

In Appendix A (`fig:nonintersectingweights`, line 2131, and the proof in lines 2151–2199), the
paper swaps the labels $\mathrm{c}_1$ and $\mathrm{c}_2$ relative to Section 3 (`ffWeights` and
`VertexWeights.eval`, where $\mathrm{c}_1$ is the top-to-right corner and $\mathrm{c}_2$ is the
left-to-bottom corner). Assigning weight $\mathrm{c}_2$ to the left-in edge and dividing the
right-out and diagonal edges by $\mathrm{c}_2$ reproduces all six weights in `VertexWeights.eval`,
and Proposition `lem:svlgv` holds verbatim.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2301_12110

/-! ### 1. The Lindström–Gessel–Viennot Lemma -/

/-- **The Lindström–Gessel–Viennot (LGV) Lemma** (Appendix A, lines 2008–2014): in a finite
acyclic directed graph `Q` with edge weights `w` in a commutative ring `R`, if no non-intersecting
`d`-tuple of paths from `A` to `B ∘ σ` exists for any permutation `σ ≠ 1`, then the weighted sum
of non-intersecting `d`-tuples of paths from `A` to `B` equals `det (e(A_i, B_j))`. -/
theorem lgv_lemma {V : Type*} {Q : V → V → Type*} {R : Type*} {d : ℕ}
    [Finite V] [∀ x y, Finite (Q x y)] [CommRing R]
    (hacyc : @TauCeti.Quiver.IsAcyclic V ⟨Q⟩) (w : ∀ x y, Q x y → R) (A B : Fin d → V)
    (hord : ∀ σ : Equiv.Perm (Fin d), σ ≠ 1 →
      ∀ P : TauCeti.PathTuple Q A B σ, ¬ TauCeti.IsNonIntersecting P) :
    ∑ P ∈ TauCeti.nonIntersectingFinset hacyc A B 1, TauCeti.pathTupleWeight w P =
      (Matrix.of fun i j : Fin d ↦ TauCeti.totalPathWeight hacyc w (A i) (B j)).det :=
  (TauCeti.det_totalPathWeight_eq_sum_nonIntersecting_id hacyc w A B hord).symm

/-! ### 2. Associated Acyclic Directed Graph for an $n \times m$ Six-Vertex Grid -/

/-- Vertices of the directed acyclic graph associated to an $n \times m$ six-vertex grid
(Figure `fig:svlgvgraph`): horizontal midpoints `horiz`, vertical midpoints `vert`, and cell
centers `center`. -/
inductive SVNode (n m : ℕ) where
  | horiz (i : Fin n) (j : Fin (m + 1)) : SVNode n m
  | vert (i : Fin (n + 1)) (j : Fin m) : SVNode n m
  | center (i : Fin n) (j : Fin m) : SVNode n m
  deriving DecidableEq

/-- The vertex set `SVNode n m` is finite. -/
instance instFiniteSVNode {n m : ℕ} : Finite (SVNode n m) :=
  Finite.of_equiv ((Fin n × Fin (m + 1)) ⊕ (Fin (n + 1) × Fin m) ⊕ (Fin n × Fin m))
    ⟨fun | .inl (i, j) => .horiz i j | .inr (.inl (i, j)) => .vert i j
         | .inr (.inr (i, j)) => .center i j,
     fun | .horiz i j => .inl (i, j) | .vert i j => .inr (.inl (i, j))
         | .center i j => .inr (.inr (i, j)),
     fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl,
     fun | .horiz _ _ | .vert _ _ | .center _ _ => rfl⟩

/-- Directed edges around each cell `(i, j)` of the $n \times m$ six-vertex grid. -/
inductive SVEdge (n m : ℕ) : SVNode n m → SVNode n m → Type where
  | leftIn (i : Fin n) (j : Fin m) : SVEdge n m (.horiz i j.castSucc) (.center i j)
  | botOut (i : Fin n) (j : Fin m) : SVEdge n m (.center i j) (.vert i.succ j)
  | topIn (i : Fin n) (j : Fin m) : SVEdge n m (.vert i.castSucc j) (.center i j)
  | rightOut (i : Fin n) (j : Fin m) : SVEdge n m (.center i j) (.horiz i j.succ)
  | diagEdge (i : Fin n) (j : Fin m) : SVEdge n m (.vert i.castSucc j) (.horiz i j.succ)

private theorem svEdge_heq_of_eq {n m : ℕ} {u₁ v₁ u₂ v₂ : SVNode n m}
    (e₁ : SVEdge n m u₁ v₁) (e₂ : SVEdge n m u₂ v₂) (hu : u₁ = u₂) (hv : v₁ = v₂) :
    HEq e₁ e₂ := by
  cases e₁ <;> cases e₂ <;> simp only [SVNode.horiz.injEq, SVNode.vert.injEq,
    SVNode.center.injEq, Fin.castSucc_inj, Fin.succ_inj, reduceCtorEq] at hu hv
  all_goals rcases hu with ⟨rfl, rfl⟩; rfl

/-- There is at most one directed edge between any two vertices of `SVNode n m`. -/
instance instSubsingletonSVEdge {n m : ℕ} (u v : SVNode n m) : Subsingleton (SVEdge n m u v) :=
  ⟨fun e₁ e₂ ↦ eq_of_heq (svEdge_heq_of_eq e₁ e₂ rfl rfl)⟩

/-- Every hom-set `SVEdge n m u v` is finite. -/
instance instFiniteSVEdge {n m : ℕ} (u v : SVNode n m) : Finite (SVEdge n m u v) :=
  Finite.of_subsingleton

/-- Strictly increasing integer rank `svNodeRank : SVNode n m → ℕ` witnessing acyclicity:
even rank `2i + 2j` on midpoints and odd rank `2i + 2j + 1` on cell centers. -/
def svNodeRank {n m : ℕ} : SVNode n m → ℕ
  | .horiz i j => 2 * i.1 + 2 * j.1
  | .vert i j => 2 * i.1 + 2 * j.1
  | .center i j => 2 * i.1 + 2 * j.1 + 1

/-- Every edge of `SVEdge n m` strictly increases `svNodeRank`. -/
theorem svEdge_rank_lt {n m : ℕ} {u v : SVNode n m} (e : SVEdge n m u v) :
    svNodeRank u < svNodeRank v := by
  cases e <;> simp only [svNodeRank, Fin.val_castSucc, Fin.val_succ] <;> omega

private theorem svWalk_rank_le {n m : ℕ} {u v : SVNode n m}
    (p : TauCeti.ArrowWalk (SVEdge n m) u v) :
    svNodeRank u + @_root_.Quiver.Path.length (SVNode n m) ⟨SVEdge n m⟩ u v p ≤ svNodeRank v := by
  let _ : _root_.Quiver (SVNode n m) := ⟨SVEdge n m⟩
  induction p with
  | nil => simp
  | cons p e ih => have := svEdge_rank_lt e; simp only [_root_.Quiver.Path.length_cons] at *; omega

private theorem eq_of_walk_rank_eq {n m : ℕ} {u v : SVNode n m}
    (p : TauCeti.ArrowWalk (SVEdge n m) u v) (h : svNodeRank u = svNodeRank v) : u = v := by
  cases p with
  | nil => rfl
  | cons p' e => have := svWalk_rank_le p'; have := svEdge_rank_lt e; omega

/-- The directed graph `(SVNode n m, SVEdge n m)` is acyclic. -/
theorem svEdge_isAcyclic {n m : ℕ} : @TauCeti.Quiver.IsAcyclic (SVNode n m) ⟨SVEdge n m⟩ := by
  rw [@TauCeti.Quiver.isAcyclic_iff_forall_length_eq_zero (SVNode n m) ⟨SVEdge n m⟩]
  intro u p; have := svWalk_rank_le p; omega

/-- Edge weights on `SVEdge n m` induced by six-vertex Boltzmann weights `w`. -/
def edgeWeight {K : Type*} [One K] [Div K] {n m : ℕ}
    (w : Fin n → Fin m → VertexWeights K) :
    ∀ u v : SVNode n m, SVEdge n m u v → K
  | _, _, .leftIn i j => (w i j).c2
  | _, _, .botOut _ _ => 1
  | _, _, .topIn i j => (w i j).b1
  | _, _, .rightOut i j => (w i j).b2 / (w i j).c2
  | _, _, .diagEdge i j => (w i j).a2 / (w i j).c2

/-! ### 3. Boundary Orderings and Discrete Planarity (Order-Preservation) -/

/-- Entry boundary positions ordered bottom-left to top-left (`k < n`), then top-left to
top-right (`k ≥ n`). -/
def entryPosToNode {n m : ℕ} (k : Fin (n + m)) : SVNode n m :=
  if h : k.1 < n then .horiz ⟨n - 1 - k.1, by omega⟩ 0
  else .vert 0 ⟨k.1 - n, by omega⟩

/-- Exit boundary positions ordered bottom-left to bottom-right (`k < m`), then bottom-right
to top-right (`k ≥ m`). -/
def exitPosToNode {n m : ℕ} (k : Fin (n + m)) : SVNode n m :=
  if h : k.1 < m then .vert (Fin.last n) ⟨k.1, h⟩
  else .horiz ⟨n - 1 - (k.1 - m), by omega⟩ (Fin.last m)

/-- `entryPosToNode` is injective. -/
theorem entryPosToNode_injective {n m : ℕ} :
    Function.Injective (entryPosToNode (n := n) (m := m)) := by
  intro a b h; unfold entryPosToNode at h
  by_cases ha : a.1 < n <;> by_cases hb : b.1 < n <;>
    simp only [ha, hb, ↓reduceDIte, SVNode.horiz.injEq, SVNode.vert.injEq, Fin.mk.injEq,
      reduceCtorEq] at h <;> exact Fin.ext (by omega)

/-- `exitPosToNode` is injective. -/
theorem exitPosToNode_injective {n m : ℕ} :
    Function.Injective (exitPosToNode (n := n) (m := m)) := by
  intro a b h; unfold exitPosToNode at h
  by_cases ha : a.1 < m <;> by_cases hb : b.1 < m <;>
    simp only [ha, hb, ↓reduceDIte, SVNode.horiz.injEq, SVNode.vert.injEq, Fin.mk.injEq,
      reduceCtorEq] at h <;> exact Fin.ext (by omega)

/-- Discrete signed diagonal coordinate `diagCoord : SVNode n m → ℤ` separating vertices at every
fixed rank: `2j - 2i - 1` on `horiz`, `2j - 2i + 1` on `vert`, `2j - 2i` on `center`. -/
def diagCoord {n m : ℕ} : SVNode n m → ℤ
  | .horiz i j => 2 * (j.1 : ℤ) - 2 * (i.1 : ℤ) - 1
  | .vert i j => 2 * (j.1 : ℤ) - 2 * (i.1 : ℤ) + 1
  | .center i j => 2 * (j.1 : ℤ) - 2 * (i.1 : ℤ)

private def xCoord {n m : ℕ} (u : SVNode n m) : ℤ := (svNodeRank u : ℤ) + diagCoord u
private def yCoord {n m : ℕ} (u : SVNode n m) : ℤ := (svNodeRank u : ℤ) - diagCoord u

private theorem svWalk_xy_le {n m : ℕ} {u v : SVNode n m}
    (p : TauCeti.ArrowWalk (SVEdge n m) u v) : xCoord u ≤ xCoord v ∧ yCoord u ≤ yCoord v := by
  induction p with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | @cons a b _ e ih =>
    have he : xCoord a ≤ xCoord b ∧ yCoord a ≤ yCoord b := by
      cases e <;> simp only [xCoord, yCoord, svNodeRank, diagCoord, Fin.val_castSucc,
        Fin.val_succ] <;> omega
    exact ⟨ih.1.trans he.1, ih.2.trans he.2⟩

private theorem entryPosToNode_rank_even {n m : ℕ} (k : Fin (n + m)) :
    svNodeRank (entryPosToNode k) % 2 = 0 := by
  unfold entryPosToNode; split_ifs <;> simp only [svNodeRank] <;> omega

private theorem exitPosToNode_rank_even {n m : ℕ} (k : Fin (n + m)) :
    svNodeRank (exitPosToNode k) % 2 = 0 := by
  unfold exitPosToNode; split_ifs <;> simp only [svNodeRank] <;> omega

private theorem entryPosToNode_xy_mono {n m : ℕ} {a₁ a₂ : Fin (n + m)} (h : a₁ < a₂) :
    xCoord (entryPosToNode a₁) ≤ xCoord (entryPosToNode a₂) ∧
    yCoord (entryPosToNode a₂) ≤ yCoord (entryPosToNode a₁) := by
  unfold entryPosToNode
  by_cases h₁ : a₁.1 < n <;> by_cases h₂ : a₂.1 < n <;>
    simp only [h₁, h₂, ↓reduceDIte, xCoord, yCoord, svNodeRank, diagCoord, Fin.val_zero] <;> omega

private theorem exitPosToNode_xy_mono {n m : ℕ} {b₁ b₂ : Fin (n + m)} (h : b₂ < b₁) :
    xCoord (exitPosToNode b₂) ≤ xCoord (exitPosToNode b₁) ∧
    yCoord (exitPosToNode b₁) ≤ yCoord (exitPosToNode b₂) := by
  unfold exitPosToNode
  by_cases h₂ : b₂.1 < m <;> by_cases h₁ : b₁.1 < m <;>
    simp only [h₁, h₂, ↓reduceDIte, xCoord, yCoord, svNodeRank, diagCoord, Fin.val_last] <;> omega

private theorem diagCoord_odd_of_even_rank {n m : ℕ} {u : SVNode n m} {k : ℕ}
    (hr : svNodeRank u = 2 * k) : diagCoord u % 2 = 1 := by
  cases u <;> simp only [svNodeRank, diagCoord] at hr ⊢ <;> omega

private theorem eq_of_even_rank_diagCoord_eq {n m : ℕ} {u v : SVNode n m} {k : ℕ}
    (hu : svNodeRank u = 2 * k) (hv : svNodeRank v = 2 * k) (hd : diagCoord u = diagCoord v) :
    u = v := by
  cases u <;> cases v <;> simp only [svNodeRank, diagCoord] at hu hv hd <;>
    first | omega | (congr 1 <;> exact Fin.ext (by omega))

private theorem exists_mem_vertices_rank_two_mul {n m : ℕ} {s t : SVNode n m}
    (p : TauCeti.ArrowWalk (SVEdge n m) s t) {k : ℕ}
    (hs : svNodeRank s ≤ 2 * k) (ht : 2 * k ≤ svNodeRank t) :
    ∃ u ∈ p.vertices, svNodeRank u = 2 * k := by
  let _ : _root_.Quiver (SVNode n m) := ⟨SVEdge n m⟩
  induction p with
  | nil => exact ⟨s, _root_.Quiver.Path.start_mem_vertices _, by omega⟩
  | @cons a b p' e ih =>
    by_cases ha : 2 * k ≤ svNodeRank a
    · obtain ⟨u, hu, hr⟩ := ih ha
      exact ⟨u, (_root_.Quiver.Path.mem_vertices_cons p' e).mpr (Or.inl hu), hr⟩
    · refine ⟨b, _root_.Quiver.Path.end_mem_vertices (p'.cons e), ?_⟩
      cases e <;> simp only [svNodeRank, Fin.val_castSucc, Fin.val_succ] at ha ht ⊢ <;> omega

private theorem mem_vertices_comp_iff_aux {V : Type*} {Q : V → V → Type*} {s v t w : V}
    (p₁ : TauCeti.ArrowWalk Q s v) (p₂ : TauCeti.ArrowWalk Q v t) :
    w ∈ (p₁.comp p₂).vertices ↔ w ∈ p₁.vertices ∨ w ∈ p₂.vertices := by
  rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append]
  have hend : p₁.vertices.dropLast ++ [v] = p₁.vertices :=
    @_root_.Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ s v p₁
  exact ⟨fun h ↦ h.elim (fun h₁ ↦ Or.inl (hend ▸ List.mem_append_left _ h₁)) Or.inr,
    fun h ↦ h.elim (fun h₁ ↦ by
      rw [← hend, List.mem_append, List.mem_singleton] at h₁
      exact h₁.elim Or.inl fun heq ↦ Or.inr
        (heq ▸ @_root_.Quiver.Path.start_mem_vertices V ⟨Q⟩ v t p₂)) Or.inr⟩

private theorem even_step_two_edges {n m : ℕ} {u w₁ w₂ u' : SVNode n m} {k : ℕ}
    (e₁ : SVEdge n m u w₁) (e₂ : SVEdge n m w₂ u') (hw : w₁ = w₂)
    (hru : svNodeRank u = 2 * k) (hru' : svNodeRank u' = 2 * k + 2) :
    (diagCoord u - 2 ≤ diagCoord u' ∧ diagCoord u' ≤ diagCoord u + 2) ∧
    (diagCoord u' = diagCoord u + 2 → ∃ i j, u = .horiz i j.castSucc ∧ w₁ = .center i j) ∧
    (diagCoord u' = diagCoord u - 2 → ∃ i j, u = .vert i.castSucc j ∧ w₁ = .center i j) := by
  cases e₁ <;> cases e₂ <;> simp only [svNodeRank, SVNode.horiz.injEq, SVNode.vert.injEq,
    SVNode.center.injEq, reduceCtorEq] at hw hru hru'
  all_goals first | omega | (
    rcases hw with ⟨rfl, rfl⟩; simp only [diagCoord, Fin.val_castSucc, Fin.val_succ]
    refine ⟨⟨by omega, by omega⟩, fun h ↦ ?_, fun h ↦ ?_⟩
    all_goals first | omega | exact ⟨_, _, rfl, rfl⟩)

private theorem even_step_analysis {n m : ℕ} {s t u u' : SVNode n m} {k : ℕ}
    (p : TauCeti.ArrowWalk (SVEdge n m) s t) (hu : u ∈ p.vertices) (hu' : u' ∈ p.vertices)
    (hru : svNodeRank u = 2 * k) (hru' : svNodeRank u' = 2 * k + 2) :
    (diagCoord u - 2 ≤ diagCoord u' ∧ diagCoord u' ≤ diagCoord u + 2) ∧
    (diagCoord u' = diagCoord u + 2 →
      ∃ i j, u = .horiz i j.castSucc ∧ SVNode.center i j ∈ p.vertices) ∧
    (diagCoord u' = diagCoord u - 2 →
      ∃ i j, u = .vert i.castSucc j ∧ SVNode.center i j ∈ p.vertices) := by
  let _ : _root_.Quiver (SVNode n m) := ⟨SVEdge n m⟩
  obtain ⟨p₁, p₂, hp⟩ := _root_.Quiver.Path.exists_eq_comp_of_mem_vertices p hu
  have hu'_p₂ : u' ∈ p₂.vertices := by
    rw [hp, mem_vertices_comp_iff_aux] at hu'
    rcases hu' with h₁ | h₂
    · obtain ⟨_, q₁, _⟩ := _root_.Quiver.Path.exists_eq_comp_of_mem_vertices p₁ h₁
      have := svWalk_rank_le q₁; omega
    · exact h₂
  obtain ⟨q, _, hp₂⟩ := _root_.Quiver.Path.exists_eq_comp_of_mem_vertices p₂ hu'_p₂
  have hsub : ∀ w ∈ q.vertices, w ∈ p.vertices := fun w hw ↦ by
    rw [hp, hp₂, mem_vertices_comp_iff_aux, mem_vertices_comp_iff_aux]; exact Or.inr (Or.inl hw)
  cases q with
  | nil => omega
  | @cons a _ q' e₂ =>
    cases q' with
    | nil =>
      cases e₂ <;> simp only [svNodeRank, diagCoord, Fin.val_castSucc, Fin.val_succ] at hru hru' ⊢
      all_goals omega
    | @cons _ _ q'' e₁ =>
      cases q'' with
      | nil =>
        have hmid : a ∈ p.vertices := hsub a
          ((_root_.Quiver.Path.mem_vertices_cons _ e₂).mpr
            (Or.inl (_root_.Quiver.Path.end_mem_vertices _)))
        have h2 := even_step_two_edges e₁ e₂ rfl hru hru'
        exact ⟨h2.1, fun h ↦ by obtain ⟨i, j, h1, h2⟩ := h2.2.1 h; exact ⟨i, j, h1, h2 ▸ hmid⟩,
          fun h ↦ by obtain ⟨i, j, h1, h2⟩ := h2.2.2 h; exact ⟨i, j, h1, h2 ▸ hmid⟩⟩
      | cons q''' e₀ =>
        have hle := svWalk_rank_le (((q'''.cons e₀).cons e₁).cons e₂)
        simp only [_root_.Quiver.Path.length_cons] at hle; omega

/-- **Discrete crossing lemma**: in `(SVNode n m, SVEdge n m)`, if `a₁ < a₂` in entry order and
`b₂ < b₁` in exit order, then any two walks `p : A₁ → B₁` and `q : A₂ → B₂` must share a vertex.
-/
theorem svWalk_not_disjoint_of_cross {n m : ℕ} {a₁ a₂ b₁ b₂ : Fin (n + m)}
    (ha : a₁ < a₂) (hb : b₂ < b₁)
    (p : TauCeti.ArrowWalk (SVEdge n m) (entryPosToNode a₁) (exitPosToNode b₁))
    (q : TauCeti.ArrowWalk (SVEdge n m) (entryPosToNode a₂) (exitPosToNode b₂)) :
    ¬ TauCeti.AreVertexDisjoint p q := by
  let _ : _root_.Quiver (SVNode n m) := ⟨SVEdge n m⟩
  intro hdisj
  have hp_xy := svWalk_xy_le p; have hq_xy := svWalk_xy_le q
  have ha_xy := entryPosToNode_xy_mono ha; have hb_xy := exitPosToNode_xy_mono hb
  have hra₁ := entryPosToNode_rank_even a₁; have hra₂ := entryPosToNode_rank_even a₂
  have hrb₁ := exitPosToNode_rank_even b₁; have hrb₂ := exitPosToNode_rank_even b₂
  have hr_a₁b₂ : svNodeRank (entryPosToNode a₁) ≤ svNodeRank (exitPosToNode b₂) := by
    have h1 := ha_xy.1.trans hq_xy.1; have h2 := hp_xy.2.trans hb_xy.2
    simp only [xCoord, yCoord] at h1 h2; omega
  have hr_a₂b₁ : svNodeRank (entryPosToNode a₂) ≤ svNodeRank (exitPosToNode b₁) := by
    have h1 := hq_xy.1.trans hb_xy.1; have h2 := ha_xy.2.trans hp_xy.2
    simp only [xCoord, yCoord] at h1 h2; omega
  have hr_p := svWalk_rank_le p; have hr_q := svWalk_rank_le q
  set k₀ := max (svNodeRank (entryPosToNode a₁) / 2) (svNodeRank (entryPosToNode a₂) / 2)
  set k₁ := min (svNodeRank (exitPosToNode b₁) / 2) (svNodeRank (exitPosToNode b₂) / 2)
  have hk₀₁ : k₀ ≤ k₁ := by omega
  have hne_diag : ∀ {k u v}, u ∈ p.vertices → v ∈ q.vertices →
      svNodeRank u = 2 * k → svNodeRank v = 2 * k → diagCoord u ≠ diagCoord v :=
    fun hu hv hru hrv hd ↦ TauCeti.areVertexDisjoint_iff.mp hdisj _ hu
      ((eq_of_even_rank_diagCoord_eq hru hrv hd) ▸ hv)
  have hind : ∀ d : ℕ, k₀ + d ≤ k₁ → ∀ u ∈ p.vertices, ∀ v ∈ q.vertices,
      svNodeRank u = 2 * (k₀ + d) → svNodeRank v = 2 * (k₀ + d) → diagCoord u < diagCoord v := by
    intro d; induction d with
    | zero =>
      intro _ u hu v hv hru hrv; have hne := hne_diag hu hv hru hrv
      obtain ⟨p₁, _, _⟩ := _root_.Quiver.Path.exists_eq_comp_of_mem_vertices p hu
      obtain ⟨q₁, _, _⟩ := _root_.Quiver.Path.exists_eq_comp_of_mem_vertices q hv
      by_cases hc : svNodeRank (entryPosToNode a₂) ≤ svNodeRank (entryPosToNode a₁)
      · obtain rfl := eq_of_walk_rank_eq p₁ (by omega)
        have hx := ha_xy.1.trans (svWalk_xy_le q₁).1; simp only [xCoord] at hx; omega
      · obtain rfl := eq_of_walk_rank_eq q₁ (by omega)
        have hy := ha_xy.2.trans (svWalk_xy_le p₁).2; simp only [yCoord] at hy; omega
    | succ d ih =>
      intro hle u' hu' v' hv' hru' hrv'
      obtain ⟨u, hu, hru⟩ := exists_mem_vertices_rank_two_mul p (k := k₀ + d) (by omega) (by omega)
      obtain ⟨v, hv, hrv⟩ := exists_mem_vertices_rank_two_mul q (k := k₀ + d) (by omega) (by omega)
      have hlt := ih (by omega) u hu v hv hru hrv
      have hpu := even_step_analysis p hu hu' hru (by omega)
      have hqv := even_step_analysis q hv hv' hrv (by omega)
      have _ := diagCoord_odd_of_even_rank hru; have _ := diagCoord_odd_of_even_rank hrv
      have _ := diagCoord_odd_of_even_rank hru'; have _ := diagCoord_odd_of_even_rank hrv'
      have hne' := hne_diag hu' hv' hru' hrv'
      by_contra hge
      obtain ⟨i₁, j₁, rfl, hc₁⟩ := hpu.2.1 (by omega)
      obtain ⟨i₂, j₂, rfl, hc₂⟩ := hqv.2.2 (by omega)
      simp only [svNodeRank, diagCoord, Fin.val_castSucc] at hru hrv hlt hpu hqv hge
      obtain rfl : i₁ = i₂ := Fin.ext (by omega); obtain rfl : j₁ = j₂ := Fin.ext (by omega)
      exact TauCeti.areVertexDisjoint_iff.mp hdisj (.center i₁ j₁) hc₁ hc₂
  obtain ⟨u, hu, hru⟩ := exists_mem_vertices_rank_two_mul p (k := k₁) (by omega) (by omega)
  obtain ⟨v, hv, hrv⟩ := exists_mem_vertices_rank_two_mul q (k := k₁) (by omega) (by omega)
  have hlt_end := hind (k₁ - k₀) (by omega) u hu v hv (by omega) (by omega)
  obtain ⟨_, p₂, _⟩ := _root_.Quiver.Path.exists_eq_comp_of_mem_vertices p hu
  obtain ⟨_, q₂, _⟩ := _root_.Quiver.Path.exists_eq_comp_of_mem_vertices q hv
  by_cases hc : svNodeRank (exitPosToNode b₁) ≤ svNodeRank (exitPosToNode b₂)
  · obtain rfl := eq_of_walk_rank_eq p₂ (by omega)
    have hx := (svWalk_xy_le q₂).1.trans hb_xy.1; simp only [xCoord] at hx; omega
  · obtain rfl := eq_of_walk_rank_eq q₂ (by omega)
    have hy := (svWalk_xy_le p₂).2.trans hb_xy.2; simp only [yCoord] at hy; omega

private theorem perm_eq_one_of_strictMono {d : ℕ} {σ : Equiv.Perm (Fin d)}
    (h : StrictMono σ) : σ = 1 := by
  have hsymm : StrictMono σ.symm := fun a b hab ↦ by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · exact hab.ne (σ.symm.injective heq.symm)
    · exact not_lt_of_gt hab (by simpa using h hlt)
  ext i; exact le_antisymm (by simpa using hsymm.id_le (σ i)) (h.id_le i)

/-- **Order-preservation for `SVEdge n m`**: for strictly increasing entry positions `A` and exit
positions `B`, no non-intersecting path tuple exists from `entryPosToNode ∘ A` to
`exitPosToNode ∘ B ∘ σ` for any permutation `σ ≠ 1`. -/
theorem sv_nonIntersecting_perm_eq_one {n m d : ℕ}
    {A B : Fin d → Fin (n + m)} (hA : StrictMono A) (hB : StrictMono B)
    {σ : Equiv.Perm (Fin d)} (hσ : σ ≠ 1)
    (P : TauCeti.PathTuple (SVEdge n m) (entryPosToNode ∘ A) (exitPosToNode ∘ B) σ) :
    ¬ TauCeti.IsNonIntersecting P := by
  intro hnon
  have hnot : ¬ StrictMono σ := fun h ↦ hσ (perm_eq_one_of_strictMono h)
  unfold StrictMono at hnot; push Not at hnot
  obtain ⟨i, j, hij, hge⟩ := hnot
  have hlt : σ j < σ i := lt_of_le_of_ne hge (fun h ↦ hij.ne (σ.injective h.symm))
  exact svWalk_not_disjoint_of_cross (hA hij) (hB hlt) (P i) (P j)
    (TauCeti.isNonIntersecting_iff.mp hnon hij.ne)

/-! ### 4. Local Vertex Bijection and Weight Preservation -/

/-- Left boundary occupancy induced by entry positions `A : Fin d → Fin (n + m)`. -/
def leftOfEntries {n m d : ℕ} (A : Fin d → Fin (n + m)) : Fin n → Bool :=
  fun i ↦ decide (∃ k : Fin d, entryPosToNode (A k) = .horiz i 0)

/-- Top boundary occupancy induced by entry positions `A : Fin d → Fin (n + m)`. -/
def topOfEntries {n m d : ℕ} (A : Fin d → Fin (n + m)) : ColState m :=
  fun j ↦ decide (∃ k : Fin d, entryPosToNode (A k) = .vert 0 j)

/-- Bottom boundary occupancy induced by exit positions `B : Fin d → Fin (n + m)`. -/
def botOfExits {n m d : ℕ} (B : Fin d → Fin (n + m)) : ColState m :=
  fun j ↦ decide (∃ k : Fin d, exitPosToNode (B k) = .vert (Fin.last n) j)

/-- Right boundary occupancy induced by exit positions `B : Fin d → Fin (n + m)`. -/
def rightOfExits {n m d : ℕ} (B : Fin d → Fin (n + m)) : Fin n → Bool :=
  fun i ↦ decide (∃ k : Fin d, exitPosToNode (B k) = .horiz i (Fin.last m))

/-- Partition function $Z_{a \to b}$ of the $n \times m$ six-vertex grid with a single path
entering at boundary position `a` and leaving at boundary position `b`. -/
def onePathPartitionFn {R : Type*} [CommRing R] {n m : ℕ}
    (w : Fin n → Fin m → VertexWeights R) (a b : Fin (n + m)) : R :=
  gridPartitionFn (fun i j ↦ (w i j).eval)
    (leftOfEntries (fun _ : Fin 1 ↦ a)) (rightOfExits (fun _ : Fin 1 ↦ b))
    (topOfEntries (fun _ : Fin 1 ↦ a)) (botOfExits (fun _ : Fin 1 ↦ b))

theorem onePathPartitionFn_def {R : Type*} [CommRing R] {n m : ℕ}
    (w : Fin n → Fin m → VertexWeights R) (a b : Fin (n + m)) :
    onePathPartitionFn w a b = gridPartitionFn (fun i j ↦ (w i j).eval)
      (leftOfEntries (fun _ : Fin 1 ↦ a)) (rightOfExits (fun _ : Fin 1 ↦ b))
      (topOfEntries (fun _ : Fin 1 ↦ a)) (botOfExits (fun _ : Fin 1 ↦ b)) := by rfl

private inductive CellChoice where
  | empty | vert | horiz | leftBot | topRightC | topRightD | cross
  deriving DecidableEq

private def cellChoiceEquiv : CellChoice ≃ Fin 7 where
  toFun | .empty => 0 | .vert => 1 | .horiz => 2 | .leftBot => 3
        | .topRightC => 4 | .topRightD => 5 | .cross => 6
  invFun | ⟨0, _⟩ => .empty | ⟨1, _⟩ => .vert | ⟨2, _⟩ => .horiz | ⟨3, _⟩ => .leftBot
         | ⟨4, _⟩ => .topRightC | ⟨5, _⟩ => .topRightD | ⟨6, _⟩ => .cross
  left_inv c := by cases c <;> rfl
  right_inv k := by fin_cases k <;> rfl

private local instance instFintypeCellChoice : Fintype CellChoice :=
  Fintype.ofEquiv (Fin 7) cellChoiceEquiv.symm

private def CellChoice.left : CellChoice → Bool | .horiz | .leftBot | .cross => true | _ => false
private def CellChoice.top : CellChoice → Bool
  | .vert | .topRightC | .topRightD | .cross => true | _ => false
private def CellChoice.bot : CellChoice → Bool | .vert | .leftBot | .cross => true | _ => false
private def CellChoice.right : CellChoice → Bool
  | .horiz | .topRightC | .topRightD | .cross => true | _ => false
private def CellChoice.usesCenter : CellChoice → Bool | .empty | .topRightD => false | _ => true
private def CellChoice.usesTopIn : CellChoice → Bool | .vert | .topRightC => true | _ => false
private def CellChoice.usesRightOut : CellChoice → Bool | .horiz | .topRightC => true | _ => false
private def CellChoice.usesDiag : CellChoice → Bool | .topRightD | .cross => true | _ => false

private def CellChoice.weight {K : Type*} [Field K] (w : VertexWeights K) : CellChoice → K
  | .empty => 1 | .vert => w.b1 | .horiz => w.c2 * (w.b2 / w.c2)
  | .leftBot => w.c2 | .topRightC => w.b1 * (w.b2 / w.c2)
  | .topRightD => w.a2 / w.c2 | .cross => w.c2 * (w.a2 / w.c2)

private theorem sum_cellChoice_weight {K : Type*} [Field K] (w : VertexWeights K)
    (ha1 : w.a1 = 1) (hff : w.IsFreeFermionic) (hc2 : w.c2 ≠ 0) (l t bt r : Bool) :
    (∑ c : CellChoice,
      if c.left = l ∧ c.top = t ∧ c.bot = bt ∧ c.right = r then c.weight w else 0) =
      w.eval l t bt r := by
  have hff' : w.a2 + w.b1 * w.b2 = w.c1 * w.c2 := by
    have h := hff; rw [VertexWeights.isFreeFermionic_iff, ha1, one_mul] at h; exact h
  have huniv : (Finset.univ : Finset CellChoice) =
      {.empty, .vert, .horiz, .leftBot, .topRightC, .topRightD, .cross} := by
    ext c; cases c <;> simp
  rw [huniv]
  cases l <;> cases t <;> cases bt <;> cases r <;>
    first
    | (rw [w.eval_eq_zero_of_ne_sum (by decide)]
       simp [CellChoice.left, CellChoice.top, CellChoice.bot, CellChoice.right])
    | (simp [CellChoice.left, CellChoice.top, CellChoice.bot, CellChoice.right,
        CellChoice.weight, ha1]; done)
    | (simp [CellChoice.left, CellChoice.top, CellChoice.bot, CellChoice.right,
        CellChoice.weight]; done)
    | (simp [CellChoice.left, CellChoice.top, CellChoice.bot, CellChoice.right,
        CellChoice.weight]; field_simp; done)
    | (simp [CellChoice.left, CellChoice.top, CellChoice.bot, CellChoice.right,
        CellChoice.weight]; field_simp; rw [add_comm, hff', mul_comm])

private structure CellConfig (n m : ℕ) (leftB rightB : Fin n → Bool) (topB botB : ColState m) where
  h : Fin n → Fin (m + 1) → Bool
  v : Fin (n + 1) → ColState m
  c : Fin n → Fin m → CellChoice
  h_bnd : ∀ i, h i 0 = leftB i ∧ h i (Fin.last m) = rightB i
  v_bnd : v 0 = topB ∧ v (Fin.last n) = botB
  c_ok : ∀ i j, (c i j).left = h i j.castSucc ∧ (c i j).top = v i.castSucc j ∧
    (c i j).bot = v i.succ j ∧ (c i j).right = h i j.succ

private theorem CellConfig.ext {n m : ℕ} {leftB rightB : Fin n → Bool} {topB botB : ColState m}
    {x y : CellConfig n m leftB rightB topB botB}
    (hh : x.h = y.h) (hv : x.v = y.v) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp only at hh hv hc; subst hh; subst hv; subst hc; rfl

private def cellConfigSubtypeEquiv {n m : ℕ} (leftB rightB : Fin n → Bool)
    (topB botB : ColState m) :
    CellConfig n m leftB rightB topB botB ≃
      {t : {v : Fin (n + 1) → ColState m // v 0 = topB ∧ v (Fin.last n) = botB} ×
           (∀ i : Fin n,
             {h : Fin (m + 1) → Bool // h 0 = leftB i ∧ h (Fin.last m) = rightB i} ×
             (Fin m → CellChoice)) //
        ∀ i j, ((t.2 i).2 j).left = (t.2 i).1.1 j.castSucc ∧
               ((t.2 i).2 j).top = t.1.1 i.castSucc j ∧
               ((t.2 i).2 j).bot = t.1.1 i.succ j ∧
               ((t.2 i).2 j).right = (t.2 i).1.1 j.succ} where
  toFun cfg := ⟨(⟨cfg.v, cfg.v_bnd⟩, fun i ↦ (⟨cfg.h i, cfg.h_bnd i⟩, cfg.c i)), cfg.c_ok⟩
  invFun t := ⟨fun i ↦ (t.1.2 i).1.1, t.1.1.1, fun i ↦ (t.1.2 i).2,
    fun i ↦ (t.1.2 i).1.2, t.1.1.2, t.2⟩
  left_inv cfg := by cases cfg; rfl
  right_inv t := by rcases t with ⟨⟨⟨_, _⟩, _⟩, _⟩; rfl

private local instance instFintypeCellConfig {n m : ℕ} {leftB rightB : Fin n → Bool}
    {topB botB : ColState m} : Fintype (CellConfig n m leftB rightB topB botB) :=
  Fintype.ofEquiv _ (cellConfigSubtypeEquiv leftB rightB topB botB).symm

private theorem sum_cellConfig_eq_gridPartitionFn {K : Type*} [Field K] {n m : ℕ}
    (w : Fin n → Fin m → VertexWeights K)
    (ha1 : ∀ i j, (w i j).a1 = 1) (hff : ∀ i j, (w i j).IsFreeFermionic)
    (hc2 : ∀ i j, (w i j).c2 ≠ 0)
    (leftB rightB : Fin n → Bool) (topB botB : ColState m) :
    (∑ cfg : CellConfig n m leftB rightB topB botB,
      ∏ i : Fin n, ∏ j : Fin m, (cfg.c i j).weight (w i j)) =
      gridPartitionFn (fun i j ↦ (w i j).eval) leftB rightB topB botB := by
  rw [gridPartitionFn_def]; simp only [rowTransferOp_apply]
  have hinner : ∀ (s : {v : Fin (n + 1) → ColState m // v 0 = topB ∧ v (Fin.last n) = botB})
      (i : Fin n) (h : {h : Fin (m + 1) → Bool // h 0 = leftB i ∧ h (Fin.last m) = rightB i}),
      (∏ j : Fin m, (w i j).eval (h.1 j.castSucc) (s.1 i.castSucc j) (s.1 i.succ j)
        (h.1 j.succ)) =
        ∑ ci : Fin m → CellChoice, ∏ j : Fin m,
          if (ci j).left = h.1 j.castSucc ∧ (ci j).top = s.1 i.castSucc j ∧
             (ci j).bot = s.1 i.succ j ∧ (ci j).right = h.1 j.succ
          then (ci j).weight (w i j) else 0 := fun s i h ↦ by
    trans (∏ j : Fin m, ∑ c : CellChoice,
      if c.left = h.1 j.castSucc ∧ c.top = s.1 i.castSucc j ∧
         c.bot = s.1 i.succ j ∧ c.right = h.1 j.succ then c.weight (w i j) else 0)
    · exact Finset.prod_congr rfl fun j _ ↦
        (sum_cellChoice_weight (w i j) (ha1 i j) (hff i j) (hc2 i j) _ _ _ _).symm
    · exact Fintype.prod_sum _
  simp_rw [hinner, ← Fintype.sum_prod_type', Fintype.prod_sum]
  rw [Fintype.sum_equiv (cellConfigSubtypeEquiv leftB rightB topB botB)
      (fun cfg ↦ ∏ i : Fin n, ∏ j : Fin m, (cfg.c i j).weight (w i j))
      (fun t ↦ ∏ i : Fin n, ∏ j : Fin m, ((t.1.2 i).2 j).weight (w i j)) (fun _ ↦ rfl)]
  have hsub := @Finset.sum_subtype _ _ _ _ (Subtype.fintype _)
    (Finset.univ.filter fun t :
      {v : Fin (n + 1) → ColState m // v 0 = topB ∧ v (Fin.last n) = botB} ×
      (∀ i : Fin n,
        {h : Fin (m + 1) → Bool // h 0 = leftB i ∧ h (Fin.last m) = rightB i} ×
        (Fin m → CellChoice)) ↦
      ∀ i j, ((t.2 i).2 j).left = (t.2 i).1.1 j.castSucc ∧
             ((t.2 i).2 j).top = t.1.1 i.castSucc j ∧
             ((t.2 i).2 j).bot = t.1.1 i.succ j ∧
             ((t.2 i).2 j).right = (t.2 i).1.1 j.succ)
    (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
    (fun t ↦ ∏ i : Fin n, ∏ j : Fin m, ((t.2 i).2 j).weight (w i j))
  rw [← hsub, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hp : ∀ i j, ((f i).2 j).left = (f i).1.1 j.castSucc ∧
      ((f i).2 j).top = s.1 i.castSucc j ∧ ((f i).2 j).bot = s.1 i.succ j ∧
      ((f i).2 j).right = (f i).1.1 j.succ
  · rw [ite_eq_left hp]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Finset.prod_congr rfl fun j _ ↦ (ite_eq_left (hp i j)).symm
  · rw [ite_eq_right hp]; push Not at hp; obtain ⟨i, j, hij⟩ := hp
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_univ j)
        (ite_eq_right fun h ↦ hij h.1 h.2.1 h.2.2.1 h.2.2.2))).symm

section ActiveGraph

private def isEntryNode {n m : ℕ} : SVNode n m → Bool
  | .horiz _ j => decide (j.1 = 0) | .vert i _ => decide (i.1 = 0) | .center _ _ => false

private def isExitNode {n m : ℕ} : SVNode n m → Bool
  | .horiz _ j => decide (j.1 = m) | .vert i _ => decide (i.1 = n) | .center _ _ => false

private theorem isEntryNode_entryPosToNode {n m : ℕ} (k : Fin (n + m)) :
    isEntryNode (entryPosToNode k) = true := by
  unfold entryPosToNode; split_ifs <;> simp [isEntryNode]

private theorem isExitNode_exitPosToNode {n m : ℕ} (k : Fin (n + m)) :
    isExitNode (exitPosToNode k) = true := by
  unfold exitPosToNode; split_ifs <;> simp [isExitNode]

private theorem not_isEntryNode_target {n m : ℕ} {u v : SVNode n m} (e : SVEdge n m u v) :
    isEntryNode v = false := by cases e <;> simp [isEntryNode]

private theorem not_isExitNode_source {n m : ℕ} {u v : SVNode n m} (e : SVEdge n m u v) :
    isExitNode u = false := by cases e <;> simp [isExitNode]; all_goals omega

variable {n m : ℕ} {leftB rightB : Fin n → Bool} {topB botB : ColState m}

private def CellConfig.usesEdge (cfg : CellConfig n m leftB rightB topB botB) :
    ∀ {u v : SVNode n m}, SVEdge n m u v → Bool
  | _, _, .leftIn i j => (cfg.c i j).left | _, _, .botOut i j => (cfg.c i j).bot
  | _, _, .topIn i j => (cfg.c i j).usesTopIn | _, _, .rightOut i j => (cfg.c i j).usesRightOut
  | _, _, .diagEdge i j => (cfg.c i j).usesDiag

private def CellConfig.occupied (cfg : CellConfig n m leftB rightB topB botB) : SVNode n m → Bool
  | .horiz i j => cfg.h i j | .vert i j => cfg.v i j | .center i j => (cfg.c i j).usesCenter

private theorem CellConfig.occupied_of_usesEdge (cfg : CellConfig n m leftB rightB topB botB)
    {u v : SVNode n m} (e : SVEdge n m u v) (he : cfg.usesEdge e = true) :
    cfg.occupied u = true ∧ cfg.occupied v = true := by
  cases e with
  | leftIn i j | botOut i j | topIn i j | rightOut i j | diagEdge i j =>
    have hok := cfg.c_ok i j
    cases hc : cfg.c i j <;>
      simp_all [CellConfig.usesEdge, CellConfig.occupied, CellChoice.left, CellChoice.bot,
        CellChoice.top, CellChoice.right, CellChoice.usesCenter, CellChoice.usesTopIn,
        CellChoice.usesRightOut, CellChoice.usesDiag]

private theorem CellConfig.exists_out_edge (cfg : CellConfig n m leftB rightB topB botB)
    {u : SVNode n m} (hocc : cfg.occupied u = true) (hnot : isExitNode u = false) :
    ∃ (v : SVNode n m) (e : SVEdge n m u v), cfg.usesEdge e = true := by
  cases u with
  | horiz i j =>
    simp only [isExitNode, decide_eq_false_iff_not] at hnot
    exact ⟨_, .leftIn i ⟨j.1, by omega⟩,
      by simp only [CellConfig.usesEdge, (cfg.c_ok _ _).1]; exact hocc⟩
  | vert i j =>
    simp only [isExitNode, decide_eq_false_iff_not] at hnot
    have ht := (cfg.c_ok ⟨i.1, by omega⟩ j).2.1; simp only [CellConfig.occupied] at hocc
    cases hc : cfg.c ⟨i.1, by omega⟩ j with
    | vert | topRightC =>
      exact ⟨_, .topIn ⟨i.1, by omega⟩ j, by simp [CellConfig.usesEdge, hc, CellChoice.usesTopIn]⟩
    | topRightD | cross =>
      exact ⟨_, .diagEdge ⟨i.1, by omega⟩ j, by simp [CellConfig.usesEdge, hc, CellChoice.usesDiag]⟩
    | _ => simp_all [CellChoice.top]
  | center i j =>
    simp only [CellConfig.occupied] at hocc
    cases hc : cfg.c i j with
    | vert | leftBot | cross =>
      exact ⟨_, .botOut i j, by simp [CellConfig.usesEdge, hc, CellChoice.bot]⟩
    | horiz | topRightC =>
      exact ⟨_, .rightOut i j, by simp [CellConfig.usesEdge, hc, CellChoice.usesRightOut]⟩
    | _ => simp_all [CellChoice.usesCenter]

private theorem CellConfig.exists_in_edge (cfg : CellConfig n m leftB rightB topB botB)
    {v : SVNode n m} (hocc : cfg.occupied v = true) (hnot : isEntryNode v = false) :
    ∃ (u : SVNode n m) (e : SVEdge n m u v), cfg.usesEdge e = true := by
  cases v with
  | horiz i j =>
    simp only [isEntryNode, decide_eq_false_iff_not] at hnot
    obtain ⟨j', rfl⟩ : ∃ j' : Fin m, j = j'.succ := ⟨⟨j.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    have hr := (cfg.c_ok i j').2.2.2; simp only [CellConfig.occupied] at hocc
    cases hc : cfg.c i j' with
    | horiz | topRightC =>
      exact ⟨_, .rightOut i j', by simp [CellConfig.usesEdge, hc, CellChoice.usesRightOut]⟩
    | topRightD | cross =>
      exact ⟨_, .diagEdge i j', by simp [CellConfig.usesEdge, hc, CellChoice.usesDiag]⟩
    | _ => simp_all [CellChoice.right]
  | vert i j =>
    simp only [isEntryNode, decide_eq_false_iff_not] at hnot
    obtain ⟨i', rfl⟩ : ∃ i' : Fin n, i = i'.succ := ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    exact ⟨_, .botOut i' j, by simp only [CellConfig.usesEdge, (cfg.c_ok _ _).2.2.1]; exact hocc⟩
  | center i j =>
    simp only [CellConfig.occupied] at hocc
    cases hc : cfg.c i j with
    | horiz | leftBot | cross =>
      exact ⟨_, .leftIn i j, by simp [CellConfig.usesEdge, hc, CellChoice.left]⟩
    | vert | topRightC =>
      exact ⟨_, .topIn i j, by simp [CellConfig.usesEdge, hc, CellChoice.usesTopIn]⟩
    | _ => simp_all [CellChoice.usesCenter]

private theorem CellConfig.out_edge_unique (cfg : CellConfig n m leftB rightB topB botB)
    {u₁ u₂ v₁ v₂ : SVNode n m} (e₁ : SVEdge n m u₁ v₁) (e₂ : SVEdge n m u₂ v₂) (hu : u₁ = u₂)
    (h₁ : cfg.usesEdge e₁ = true) (h₂ : cfg.usesEdge e₂ = true) : v₁ = v₂ := by
  cases e₁ <;> cases e₂ <;> simp only [SVNode.horiz.injEq, SVNode.vert.injEq,
    SVNode.center.injEq, Fin.castSucc_inj, reduceCtorEq] at hu <;>
    rcases hu with ⟨rfl, rfl⟩ <;> simp only [CellConfig.usesEdge, CellChoice.bot,
      CellChoice.usesRightOut, CellChoice.usesTopIn, CellChoice.usesDiag] at h₁ h₂
  all_goals first | rfl | (rename_i i j; cases h : cfg.c i j <;> simp_all)

private theorem CellConfig.in_edge_unique (cfg : CellConfig n m leftB rightB topB botB)
    {u₁ u₂ v₁ v₂ : SVNode n m} (e₁ : SVEdge n m u₁ v₁) (e₂ : SVEdge n m u₂ v₂) (hv : v₁ = v₂)
    (h₁ : cfg.usesEdge e₁ = true) (h₂ : cfg.usesEdge e₂ = true) : u₁ = u₂ := by
  cases e₁ <;> cases e₂ <;> simp only [SVNode.horiz.injEq, SVNode.vert.injEq,
    SVNode.center.injEq, Fin.succ_inj, reduceCtorEq] at hv <;>
    rcases hv with ⟨rfl, rfl⟩ <;> simp only [CellConfig.usesEdge, CellChoice.left,
      CellChoice.usesTopIn, CellChoice.usesRightOut, CellChoice.usesDiag] at h₁ h₂
  all_goals first | rfl | (rename_i i j; cases h : cfg.c i j <;> simp_all)

private def IsActiveWalk (cfg : CellConfig n m leftB rightB topB botB) {s t : SVNode n m}
    (p : TauCeti.ArrowWalk (SVEdge n m) s t) : Prop :=
  ∀ a ∈ p.arrows, cfg.usesEdge a.2.2 = true

private theorem arrowWalk_cases_first {V : Type*} {Q : V → V → Type*} {s t : V}
    (p : TauCeti.ArrowWalk Q s t) :
    (∃ h : s = t, p = h ▸ TauCeti.ArrowWalk.nil s) ∨
    ∃ (w : V) (e : Q s w) (q : TauCeti.ArrowWalk Q w t),
      p = ((TauCeti.ArrowWalk.nil s).cons e).comp q := by
  let _ : _root_.Quiver V := ⟨Q⟩
  induction p with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons _ b _ e ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨w, e₁, q, hp'⟩
    · exact Or.inr ⟨b, e, TauCeti.ArrowWalk.nil b, rfl⟩
    · exact Or.inr ⟨w, e₁, q.cons e, by rw [hp']; rfl⟩

private theorem svNodeRank_le_max (u : SVNode n m) : svNodeRank u ≤ 2 * (n + m) := by
  cases u <;> simp only [svNodeRank] <;> omega

private theorem follow_active (cfg : CellConfig n m leftB rightB topB botB) :
    ∀ (r : ℕ) (u : SVNode n m), 2 * (n + m) - svNodeRank u ≤ r → cfg.occupied u = true →
      ∃ (t : SVNode n m) (p : TauCeti.ArrowWalk (SVEdge n m) u t),
        isExitNode t = true ∧ cfg.occupied t = true ∧ IsActiveWalk cfg p
  | r, u, hle, hocc => by
    by_cases hex : isExitNode u = true
    · exact ⟨u, .nil u, hex, hocc, fun _ ha ↦ by simp [TauCeti.ArrowWalk.arrows_nil] at ha⟩
    · obtain ⟨v, e, he⟩ := cfg.exists_out_edge hocc (Bool.eq_false_iff.mpr hex)
      have := svEdge_rank_lt e; have := svNodeRank_le_max u; have := svNodeRank_le_max v
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      obtain ⟨t, p, ht, htocc, hp⟩ :=
        follow_active cfg r' v (by omega) (cfg.occupied_of_usesEdge e he).2
      refine ⟨t, ((TauCeti.ArrowWalk.nil u).cons e).comp p, ht, htocc, fun a ha ↦ ?_⟩
      rw [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons,
        TauCeti.ArrowWalk.arrows_nil, List.nil_append, List.mem_append, List.mem_singleton] at ha
      exact ha.elim (fun h ↦ h ▸ he) (hp a)

private theorem trace_back_active (cfg : CellConfig n m leftB rightB topB botB) :
    ∀ (r : ℕ) (v : SVNode n m), svNodeRank v ≤ r → cfg.occupied v = true →
      ∃ (s : SVNode n m) (p : TauCeti.ArrowWalk (SVEdge n m) s v),
        isEntryNode s = true ∧ cfg.occupied s = true ∧ IsActiveWalk cfg p
  | r, v, hle, hocc => by
    by_cases hent : isEntryNode v = true
    · exact ⟨v, .nil v, hent, hocc, fun _ ha ↦ by simp [TauCeti.ArrowWalk.arrows_nil] at ha⟩
    · obtain ⟨u, e, he⟩ := cfg.exists_in_edge hocc (Bool.eq_false_iff.mpr hent)
      have := svEdge_rank_lt e
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      obtain ⟨s, p, hs, hsocc, hp⟩ :=
        trace_back_active cfg r' u (by omega) (cfg.occupied_of_usesEdge e he).1
      refine ⟨s, p.cons e, hs, hsocc, fun a ha ↦ ?_⟩
      rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
      exact ha.elim (hp a) (fun h ↦ h ▸ he)

private theorem active_walk_unique (cfg : CellConfig n m leftB rightB topB botB) :
    ∀ (r : ℕ) {u t₁ t₂ : SVNode n m}, 2 * (n + m) - svNodeRank u ≤ r →
      ∀ (p₁ : TauCeti.ArrowWalk (SVEdge n m) u t₁) (p₂ : TauCeti.ArrowWalk (SVEdge n m) u t₂),
        isExitNode t₁ = true → isExitNode t₂ = true →
        IsActiveWalk cfg p₁ → IsActiveWalk cfg p₂ →
        (⟨t₁, p₁⟩ : Σ t, TauCeti.ArrowWalk (SVEdge n m) u t) = ⟨t₂, p₂⟩
  | r, u, t₁, t₂, hle, p₁, p₂, ht₁, ht₂, hp₁, hp₂ => by
    rcases arrowWalk_cases_first p₁ with ⟨rfl, rfl⟩ | ⟨w₁, e₁, q₁, rfl⟩
    · rcases arrowWalk_cases_first p₂ with ⟨rfl, rfl⟩ | ⟨_, e₂, _, _⟩
      · rfl
      · exact absurd ht₁ (by simp [not_isExitNode_source e₂])
    · rcases arrowWalk_cases_first p₂ with ⟨rfl, rfl⟩ | ⟨w₂, e₂, q₂, rfl⟩
      · exact absurd ht₂ (by simp [not_isExitNode_source e₁])
      · obtain rfl : w₁ = w₂ := cfg.out_edge_unique e₁ e₂ rfl
          (hp₁ ⟨u, w₁, e₁⟩
            (by rw [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons]; simp))
          (hp₂ ⟨u, w₂, e₂⟩
            (by rw [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons]; simp))
        obtain rfl : e₁ = e₂ := Subsingleton.elim e₁ e₂
        have := svEdge_rank_lt e₁; have := svNodeRank_le_max u; have := svNodeRank_le_max w₁
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        cases active_walk_unique cfg r' (by omega) q₁ q₂ ht₁ ht₂
          (fun a ha ↦ hp₁ a
            (by rw [TauCeti.ArrowWalk.arrows_comp]; exact List.mem_append_right _ ha))
          (fun a ha ↦ hp₂ a
            (by rw [TauCeti.ArrowWalk.arrows_comp]; exact List.mem_append_right _ ha))
        rfl

private theorem active_walk_start_eq (cfg : CellConfig n m leftB rightB topB botB)
    {s₁ s₂ v : SVNode n m}
    (q₁ : TauCeti.ArrowWalk (SVEdge n m) s₁ v) (q₂ : TauCeti.ArrowWalk (SVEdge n m) s₂ v)
    (hs₁ : isEntryNode s₁ = true) (hs₂ : isEntryNode s₂ = true)
    (hq₁ : IsActiveWalk cfg q₁) (hq₂ : IsActiveWalk cfg q₂) : s₁ = s₂ := by
  induction q₁ with
  | nil => cases q₂ with
    | nil => rfl
    | cons _ e₂ => exact absurd hs₁ (by simp [not_isEntryNode_target e₂])
  | @cons u₁ w q₁' e₁ ih => cases q₂ with
    | nil => exact absurd hs₂ (by simp [not_isEntryNode_target e₁])
    | @cons u₂ _ q₂' e₂ =>
      obtain rfl : u₁ = u₂ := cfg.in_edge_unique e₁ e₂ rfl
        (hq₁ ⟨u₁, w, e₁⟩ (by rw [TauCeti.ArrowWalk.arrows_cons]; simp))
        (hq₂ ⟨u₂, w, e₂⟩ (by rw [TauCeti.ArrowWalk.arrows_cons]; simp))
      exact ih q₂'
        (fun a ha ↦ hq₁ a (by rw [TauCeti.ArrowWalk.arrows_cons]; exact List.mem_append_left _ ha))
        (fun a ha ↦ hq₂ a (by rw [TauCeti.ArrowWalk.arrows_cons]; exact List.mem_append_left _ ha))

private theorem active_walks_disjoint (cfg : CellConfig n m leftB rightB topB botB)
    {s₁ s₂ t₁ t₂ : SVNode n m}
    (p₁ : TauCeti.ArrowWalk (SVEdge n m) s₁ t₁) (p₂ : TauCeti.ArrowWalk (SVEdge n m) s₂ t₂)
    (hs₁ : isEntryNode s₁ = true) (hs₂ : isEntryNode s₂ = true) (hne : s₁ ≠ s₂)
    (hp₁ : IsActiveWalk cfg p₁) (hp₂ : IsActiveWalk cfg p₂) :
    TauCeti.AreVertexDisjoint p₁ p₂ := by
  let _ : _root_.Quiver (SVNode n m) := ⟨SVEdge n m⟩
  rw [TauCeti.areVertexDisjoint_iff]; intro v hv₁ hv₂
  obtain ⟨q₁, _, hr₁⟩ := _root_.Quiver.Path.exists_eq_comp_of_mem_vertices p₁ hv₁
  obtain ⟨q₂, _, hr₂⟩ := _root_.Quiver.Path.exists_eq_comp_of_mem_vertices p₂ hv₂
  exact hne (active_walk_start_eq cfg q₁ q₂ hs₁ hs₂
    (fun a ha ↦ hp₁ a <| by
      rw [hr₁, TauCeti.ArrowWalk.arrows_comp]; exact List.mem_append_left _ ha)
    (fun a ha ↦ hp₂ a <| by
      rw [hr₂, TauCeti.ArrowWalk.arrows_comp]; exact List.mem_append_left _ ha))

end ActiveGraph

section PathBijection

private theorem arrows_map_fst {V : Type*} {Q : V → V → Type*} {s t : V}
    (p : TauCeti.ArrowWalk Q s t) : p.arrows.map (fun a ↦ a.1) = p.vertices.dropLast := by
  let _ : _root_.Quiver V := ⟨Q⟩
  induction p with
  | nil => simp
  | @cons _ _ p' e ih =>
    rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, ih, List.map_singleton,
      TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
    simp only [List.dropLast_singleton, List.append_nil]
    exact _root_.Quiver.Path.dropLast_append_end_eq p'

private theorem mem_vertices_of_mem_arrows {V : Type*} {Q : V → V → Type*} {s t : V}
    {p : TauCeti.ArrowWalk Q s t} {a : Σ x y, Q x y} (ha : a ∈ p.arrows) :
    a.1 ∈ p.vertices ∧ a.2.1 ∈ p.vertices := by
  refine ⟨List.mem_of_mem_dropLast (arrows_map_fst p ▸ List.mem_map_of_mem ha), ?_⟩
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem ha)

private theorem exists_out_arrow_of_mem_ne {V : Type*} {Q : V → V → Type*} {s t u : V}
    {p : TauCeti.ArrowWalk Q s t} (hu : u ∈ p.vertices) (hne : u ≠ t) :
    ∃ (v : V) (e : Q u v), (⟨u, v, e⟩ : Σ x y, Q x y) ∈ p.arrows := by
  have hend : p.vertices.dropLast ++ [t] = p.vertices :=
    @_root_.Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ s t p
  have hdl : u ∈ p.vertices.dropLast := by
    rw [← hend, List.mem_append, List.mem_singleton] at hu; exact hu.resolve_right hne
  rw [← arrows_map_fst, List.mem_map] at hdl
  obtain ⟨⟨_, v, e⟩, ha, rfl⟩ := hdl; exact ⟨v, e, ha⟩

private theorem exists_in_arrow_of_mem_ne {V : Type*} {Q : V → V → Type*} {s t v : V}
    {p : TauCeti.ArrowWalk Q s t} (hv : v ∈ p.vertices) (hne : v ≠ s) :
    ∃ (u : V) (e : Q u v), (⟨u, v, e⟩ : Σ x y, Q x y) ∈ p.arrows := by
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.mem_cons] at hv
  obtain ⟨⟨u, _, e⟩, ha, rfl⟩ := List.mem_map.mp (hv.resolve_left hne)
  exact ⟨u, e, ha⟩

private theorem eq_of_nodup_map {α β : Type*} {l : List α} {f : α → β}
    (h : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (heq : f a = f b) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hij : i = j := congrArg Fin.val
    ((List.nodup_iff_injective_getElem.mp h) (a₁ := ⟨i, by simpa using hi⟩)
      (a₂ := ⟨j, by simpa using hj⟩) (by simpa using heq))
  subst hij; rfl

private theorem arrows_nodup_fst {n m : ℕ} {s t : SVNode n m}
    (p : TauCeti.ArrowWalk (SVEdge n m) s t) : (p.arrows.map (fun x ↦ x.1)).Nodup := by
  rw [arrows_map_fst]
  exact (@TauCeti.Quiver.IsAcyclic.vertices_nodup (SVNode n m) ⟨SVEdge n m⟩
    svEdge_isAcyclic s t p).sublist (List.dropLast_sublist _)

private theorem arrows_nodup_snd {n m : ℕ} {s t : SVNode n m}
    (p : TauCeti.ArrowWalk (SVEdge n m) s t) : (p.arrows.map (fun x ↦ x.2.1)).Nodup := by
  have hvn : p.vertices.Nodup :=
    @TauCeti.Quiver.IsAcyclic.vertices_nodup (SVNode n m) ⟨SVEdge n m⟩ svEdge_isAcyclic s t p
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.nodup_cons] at hvn
  exact hvn.2

private theorem mem_vertices_entry_iff {n m : ℕ} {s t u : SVNode n m}
    (p : TauCeti.ArrowWalk (SVEdge n m) s t) (hu : isEntryNode u = true) :
    u ∈ p.vertices ↔ u = s :=
  ⟨fun hmem ↦ by_contra fun hne ↦ by
    obtain ⟨_, e, _⟩ := exists_in_arrow_of_mem_ne hmem hne
    exact absurd hu (by simp [not_isEntryNode_target e]),
   fun h ↦ h ▸ @_root_.Quiver.Path.start_mem_vertices (SVNode n m) ⟨SVEdge n m⟩ s t p⟩

private theorem mem_vertices_exit_iff {n m : ℕ} {s t u : SVNode n m}
    (p : TauCeti.ArrowWalk (SVEdge n m) s t) (hu : isExitNode u = true) :
    u ∈ p.vertices ↔ u = t :=
  ⟨fun hmem ↦ by_contra fun hne ↦ by
    obtain ⟨_, e, _⟩ := exists_out_arrow_of_mem_ne hmem hne
    exact absurd hu (by simp [not_isExitNode_source e]),
   fun h ↦ h ▸ @_root_.Quiver.Path.end_mem_vertices (SVNode n m) ⟨SVEdge n m⟩ s t p⟩

private def cellChoiceOfEdges : Bool → Bool → Bool → Bool → Bool → CellChoice
  | false, false, false, false, false => .empty | false, true, true, false, false => .vert
  | true, false, false, true, false => .horiz | true, false, true, false, false => .leftBot
  | false, true, false, true, false => .topRightC | false, false, false, false, true => .topRightD
  | true, false, true, false, true => .cross | _, _, _, _, _ => .empty

private theorem cellChoiceOfEdges_spec {eL eT eB eR eD : Bool}
    (hTD : ¬ (eT = true ∧ eD = true)) (hRD : ¬ (eR = true ∧ eD = true))
    (hLT : ¬ (eL = true ∧ eT = true)) (hBR : ¬ (eB = true ∧ eR = true))
    (hC : (eL || eT) = (eB || eR)) :
    let ch := cellChoiceOfEdges eL eT eB eR eD
    ch.left = eL ∧ ch.usesTopIn = eT ∧ ch.bot = eB ∧ ch.usesRightOut = eR ∧
    ch.usesDiag = eD ∧ ch.top = (eT || eD) ∧ ch.right = (eR || eD) := by
  cases eL <;> cases eT <;> cases eB <;> cases eR <;> cases eD <;>
    simp_all [cellChoiceOfEdges, CellChoice.left, CellChoice.usesTopIn, CellChoice.bot,
      CellChoice.usesRightOut, CellChoice.usesDiag, CellChoice.top, CellChoice.right]

private theorem cellChoice_eq_of_edges {c₁ c₂ : CellChoice}
    (hL : c₁.left = c₂.left) (hT : c₁.usesTopIn = c₂.usesTopIn)
    (hB : c₁.bot = c₂.bot) (hR : c₁.usesRightOut = c₂.usesRightOut)
    (hD : c₁.usesDiag = c₂.usesDiag) : c₁ = c₂ := by
  cases c₁ <;> cases c₂ <;> simp_all [CellChoice.left, CellChoice.usesTopIn, CellChoice.bot,
    CellChoice.usesRightOut, CellChoice.usesDiag]

variable {n m d : ℕ} {A B : Fin d → Fin (n + m)}

private def hasVertex
    (P : TauCeti.PathTuple (SVEdge n m) (entryPosToNode ∘ A) (exitPosToNode ∘ B) 1)
    (u : SVNode n m) : Bool := decide (∃ k : Fin d, u ∈ (P k).vertices)

private def hasArrow
    (P : TauCeti.PathTuple (SVEdge n m) (entryPosToNode ∘ A) (exitPosToNode ∘ B) 1)
    {u v : SVNode n m} (e : SVEdge n m u v) : Bool :=
  decide (∃ k : Fin d, (⟨u, v, e⟩ : Σ x y, SVEdge n m x y) ∈ (P k).arrows)

private theorem hasArrow_unique_out
    {P : TauCeti.PathTuple (SVEdge n m) (entryPosToNode ∘ A) (exitPosToNode ∘ B) 1}
    (hP : TauCeti.IsNonIntersecting P) {u v₁ v₂ : SVNode n m}
    {e₁ : SVEdge n m u v₁} {e₂ : SVEdge n m u v₂}
    (h₁ : hasArrow P e₁ = true) (h₂ : hasArrow P e₂ = true) : v₁ = v₂ := by
  simp only [hasArrow, decide_eq_true_eq] at h₁ h₂
  obtain ⟨k₁, hk₁⟩ := h₁; obtain ⟨k₂, hk₂⟩ := h₂
  obtain rfl : k₁ = k₂ := by_contra fun hne ↦
    TauCeti.areVertexDisjoint_iff.mp (TauCeti.isNonIntersecting_iff.mp hP hne) u
      (mem_vertices_of_mem_arrows hk₁).1 (mem_vertices_of_mem_arrows hk₂).1
  exact congrArg (fun a : Σ x y, SVEdge n m x y ↦ a.2.1)
    (eq_of_nodup_map (arrows_nodup_fst (P k₁)) hk₁ hk₂ rfl)

private theorem hasArrow_unique_in
    {P : TauCeti.PathTuple (SVEdge n m) (entryPosToNode ∘ A) (exitPosToNode ∘ B) 1}
    (hP : TauCeti.IsNonIntersecting P) {u₁ u₂ v : SVNode n m}
    {e₁ : SVEdge n m u₁ v} {e₂ : SVEdge n m u₂ v}
    (h₁ : hasArrow P e₁ = true) (h₂ : hasArrow P e₂ = true) : u₁ = u₂ := by
  simp only [hasArrow, decide_eq_true_eq] at h₁ h₂
  obtain ⟨k₁, hk₁⟩ := h₁; obtain ⟨k₂, hk₂⟩ := h₂
  obtain rfl : k₁ = k₂ := by_contra fun hne ↦
    TauCeti.areVertexDisjoint_iff.mp (TauCeti.isNonIntersecting_iff.mp hP hne) v
      (mem_vertices_of_mem_arrows hk₁).2 (mem_vertices_of_mem_arrows hk₂).2
  exact congrArg (fun a : Σ x y, SVEdge n m x y ↦ a.1)
    (eq_of_nodup_map (arrows_nodup_snd (P k₁)) hk₁ hk₂ rfl)

private theorem hasVertex_iff_out
    (P : TauCeti.PathTuple (SVEdge n m) (entryPosToNode ∘ A) (exitPosToNode ∘ B) 1)
    {u : SVNode n m} (hnot : isExitNode u = false) :
    hasVertex P u = true ↔ ∃ (v : SVNode n m) (e : SVEdge n m u v), hasArrow P e = true := by
  simp only [hasVertex, hasArrow, decide_eq_true_eq]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨_, _, k, hk⟩ ↦ ⟨k, (mem_vertices_of_mem_arrows hk).1⟩⟩
  have hne : u ≠ exitPosToNode (B k) := fun h ↦ by
    have := isExitNode_exitPosToNode (B k); rw [← h, hnot] at this; cases this
  obtain ⟨v, e, he⟩ := exists_out_arrow_of_mem_ne hk hne; exact ⟨v, e, k, he⟩

private theorem hasVertex_iff_in
    (P : TauCeti.PathTuple (SVEdge n m) (entryPosToNode ∘ A) (exitPosToNode ∘ B) 1)
    {v : SVNode n m} (hnot : isEntryNode v = false) :
    hasVertex P v = true ↔ ∃ (u : SVNode n m) (e : SVEdge n m u v), hasArrow P e = true := by
  simp only [hasVertex, hasArrow, decide_eq_true_eq]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨_, _, k, hk⟩ ↦ ⟨k, (mem_vertices_of_mem_arrows hk).2⟩⟩
  have hne : v ≠ entryPosToNode (A k) := fun h ↦ by
    have := isEntryNode_entryPosToNode (A k); rw [← h, hnot] at this; cases this
  obtain ⟨u, e, he⟩ := exists_in_arrow_of_mem_ne hk hne; exact ⟨u, e, k, he⟩

private theorem hasArrow_in_cases
    (P : TauCeti.PathTuple (SVEdge n m) (entryPosToNode ∘ A) (exitPosToNode ∘ B) 1)
    {u v : SVNode n m} (e : SVEdge n m u v) (he : hasArrow P e = true) :
    (∀ i j, v = .center i j → hasArrow P (.leftIn i j) = true ∨ hasArrow P (.topIn i j) = true) ∧
    (∀ i j, v = .vert i.succ j → hasArrow P (.botOut i j) = true) ∧
    (∀ i j, v = .horiz i j.succ →
      hasArrow P (.rightOut i j) = true ∨ hasArrow P (.diagEdge i j) = true) := by
  cases e <;> refine ⟨fun i j h ↦ ?_, fun i j h ↦ ?_, fun i j h ↦ ?_⟩ <;>
    simp only [SVNode.center.injEq, SVNode.vert.injEq, SVNode.horiz.injEq, Fin.succ_inj,
      reduceCtorEq] at h <;> rcases h with ⟨rfl, rfl⟩ <;> simp [he]

private theorem hasArrow_out_cases
    (P : TauCeti.PathTuple (SVEdge n m) (entryPosToNode ∘ A) (exitPosToNode ∘ B) 1)
    {u v : SVNode n m} (e : SVEdge n m u v) (he : hasArrow P e = true) :
    (∀ i j, u = .center i j →
      hasArrow P (.botOut i j) = true ∨ hasArrow P (.rightOut i j) = true) ∧
    (∀ i j, u = .horiz i j.castSucc → hasArrow P (.leftIn i j) = true) ∧
    (∀ i j, u = .vert i.castSucc j →
      hasArrow P (.topIn i j) = true ∨ hasArrow P (.diagEdge i j) = true) := by
  cases e <;> refine ⟨fun i j h ↦ ?_, fun i j h ↦ ?_, fun i j h ↦ ?_⟩ <;>
    simp only [SVNode.center.injEq, SVNode.vert.injEq, SVNode.horiz.injEq, Fin.castSucc_inj,
      reduceCtorEq] at h <;> rcases h with ⟨rfl, rfl⟩ <;> simp [he]

private theorem hasArrow_cell_spec
    (P : TauCeti.PathTuple (SVEdge n m) (entryPosToNode ∘ A) (exitPosToNode ∘ B) 1)
    (hP : TauCeti.IsNonIntersecting P) (i : Fin n) (j : Fin m) :
    let eL := hasArrow P (.leftIn i j); let eT := hasArrow P (.topIn i j)
    let eB := hasArrow P (.botOut i j); let eR := hasArrow P (.rightOut i j)
    let eD := hasArrow P (.diagEdge i j)
    let ch := cellChoiceOfEdges eL eT eB eR eD
    ch.left = eL ∧ ch.usesTopIn = eT ∧ ch.bot = eB ∧ ch.usesRightOut = eR ∧
    ch.usesDiag = eD ∧ ch.top = (eT || eD) ∧ ch.right = (eR || eD) := by
  refine cellChoiceOfEdges_spec
    (fun ⟨h1, h2⟩ ↦ by cases hasArrow_unique_out hP h1 h2)
    (fun ⟨h1, h2⟩ ↦ by cases hasArrow_unique_in hP h1 h2)
    (fun ⟨h1, h2⟩ ↦ by cases hasArrow_unique_in hP h1 h2)
    (fun ⟨h1, h2⟩ ↦ by cases hasArrow_unique_out hP h1 h2) ?_
  apply Bool.eq_iff_iff.mpr
  have hin : (hasArrow P (.leftIn i j) || hasArrow P (.topIn i j)) = true ↔
      hasVertex P (.center i j) = true := by
    rw [hasVertex_iff_in P (by rfl), Bool.or_eq_true]
    exact ⟨fun h ↦ h.elim (fun h ↦ ⟨_, _, h⟩) (fun h ↦ ⟨_, _, h⟩),
      fun ⟨_, e, he⟩ ↦ (hasArrow_in_cases P e he).1 i j rfl⟩
  have hout : (hasArrow P (.botOut i j) || hasArrow P (.rightOut i j)) = true ↔
      hasVertex P (.center i j) = true := by
    rw [hasVertex_iff_out P (by rfl), Bool.or_eq_true]
    exact ⟨fun h ↦ h.elim (fun h ↦ ⟨_, _, h⟩) (fun h ↦ ⟨_, _, h⟩),
      fun ⟨_, e, he⟩ ↦ (hasArrow_out_cases P e he).1 i j rfl⟩
  exact hin.trans hout.symm

private def tupleToConfig
    (P : TauCeti.PathTuple (SVEdge n m) (entryPosToNode ∘ A) (exitPosToNode ∘ B) 1)
    (hP : TauCeti.IsNonIntersecting P) :
    CellConfig n m (leftOfEntries A) (rightOfExits B) (topOfEntries A) (botOfExits B) where
  h i j := hasVertex P (.horiz i j)
  v i j := hasVertex P (.vert i j)
  c i j := cellChoiceOfEdges (hasArrow P (.leftIn i j)) (hasArrow P (.topIn i j))
    (hasArrow P (.botOut i j)) (hasArrow P (.rightOut i j)) (hasArrow P (.diagEdge i j))
  h_bnd i :=
    ⟨Bool.eq_iff_iff.mpr <| by
      simp only [hasVertex, leftOfEntries, decide_eq_true_eq]
      exact exists_congr fun k ↦ by
        rw [mem_vertices_entry_iff (P k) (by simp [isEntryNode]), eq_comm]; rfl,
     Bool.eq_iff_iff.mpr <| by
      simp only [hasVertex, rightOfExits, decide_eq_true_eq]
      exact exists_congr fun k ↦ by
        rw [mem_vertices_exit_iff (P k) (by simp [isExitNode]), eq_comm]; rfl⟩
  v_bnd :=
    ⟨funext fun j ↦ Bool.eq_iff_iff.mpr <| by
      simp only [hasVertex, topOfEntries, decide_eq_true_eq]
      exact exists_congr fun k ↦ by
        rw [mem_vertices_entry_iff (P k) (by simp [isEntryNode]), eq_comm]; rfl,
     funext fun j ↦ Bool.eq_iff_iff.mpr <| by
      simp only [hasVertex, botOfExits, decide_eq_true_eq]
      exact exists_congr fun k ↦ by
        rw [mem_vertices_exit_iff (P k) (by simp [isExitNode]), eq_comm]; rfl⟩
  c_ok i j :=
    ⟨by rw [(hasArrow_cell_spec P hP i j).1]; apply Bool.eq_iff_iff.mpr
        rw [hasVertex_iff_out P (by simp [isExitNode]; omega)]
        exact ⟨fun h ↦ ⟨_, _, h⟩, fun ⟨_, e, he⟩ ↦ (hasArrow_out_cases P e he).2.1 i j rfl⟩,
     by rw [(hasArrow_cell_spec P hP i j).2.2.2.2.2.1]; apply Bool.eq_iff_iff.mpr
        rw [hasVertex_iff_out P (by simp [isExitNode]; omega), Bool.or_eq_true]
        exact ⟨fun h ↦ h.elim (fun h ↦ ⟨_, _, h⟩) (fun h ↦ ⟨_, _, h⟩),
          fun ⟨_, e, he⟩ ↦ (hasArrow_out_cases P e he).2.2 i j rfl⟩,
     by rw [(hasArrow_cell_spec P hP i j).2.2.1]; apply Bool.eq_iff_iff.mpr
        rw [hasVertex_iff_in P (by simp [isEntryNode])]
        exact ⟨fun h ↦ ⟨_, _, h⟩, fun ⟨_, e, he⟩ ↦ (hasArrow_in_cases P e he).2.1 i j rfl⟩,
     by rw [(hasArrow_cell_spec P hP i j).2.2.2.2.2.2]; apply Bool.eq_iff_iff.mpr
        rw [hasVertex_iff_in P (by simp [isEntryNode]), Bool.or_eq_true]
        exact ⟨fun h ↦ h.elim (fun h ↦ ⟨_, _, h⟩) (fun h ↦ ⟨_, _, h⟩),
          fun ⟨_, e, he⟩ ↦ (hasArrow_in_cases P e he).2.2 i j rfl⟩⟩

private theorem tupleToConfig_usesEdge
    (P : TauCeti.PathTuple (SVEdge n m) (entryPosToNode ∘ A) (exitPosToNode ∘ B) 1)
    (hP : TauCeti.IsNonIntersecting P) {u v : SVNode n m} (e : SVEdge n m u v) :
    (tupleToConfig P hP).usesEdge e = hasArrow P e := by
  have h := fun i j ↦ hasArrow_cell_spec P hP i j
  cases e <;> simp only [tupleToConfig, CellConfig.usesEdge, h]

private theorem entry_occupied_iff
    (cfg : CellConfig n m (leftOfEntries A) (rightOfExits B) (topOfEntries A) (botOfExits B))
    (u : SVNode n m) (hu : isEntryNode u = true) :
    cfg.occupied u = true ↔ ∃ k : Fin d, entryPosToNode (A k) = u := by
  cases u with
  | horiz i j => obtain rfl : j = 0 := Fin.ext (by simpa [isEntryNode] using hu)
                 simp [CellConfig.occupied, (cfg.h_bnd i).1, leftOfEntries]
  | vert i j => obtain rfl : i = 0 := Fin.ext (by simpa [isEntryNode] using hu)
                simp [CellConfig.occupied, congrFun cfg.v_bnd.1 j, topOfEntries]
  | center _ _ => simp [isEntryNode] at hu

private theorem exit_occupied_iff
    (cfg : CellConfig n m (leftOfEntries A) (rightOfExits B) (topOfEntries A) (botOfExits B))
    (u : SVNode n m) (hu : isExitNode u = true) :
    cfg.occupied u = true ↔ ∃ k : Fin d, exitPosToNode (B k) = u := by
  cases u with
  | horiz i j => obtain rfl : j = Fin.last m := Fin.ext (by simpa [isExitNode] using hu)
                 simp [CellConfig.occupied, (cfg.h_bnd i).2, rightOfExits]
  | vert i j => obtain rfl : i = Fin.last n := Fin.ext (by simpa [isExitNode] using hu)
                simp [CellConfig.occupied, congrFun cfg.v_bnd.2 j, botOfExits]
  | center _ _ => simp [isExitNode] at hu

private theorem exists_tuple_of_config (hA : StrictMono A) (hB : StrictMono B)
    (cfg : CellConfig n m (leftOfEntries A) (rightOfExits B) (topOfEntries A) (botOfExits B)) :
    ∃ (P : TauCeti.PathTuple (SVEdge n m) (entryPosToNode ∘ A) (exitPosToNode ∘ B) 1)
      (hP : TauCeti.IsNonIntersecting P), tupleToConfig P hP = cfg := by
  have hfollow : ∀ k : Fin d, ∃ (j : Fin d)
      (p : TauCeti.ArrowWalk (SVEdge n m) (entryPosToNode (A k)) (exitPosToNode (B j))),
      IsActiveWalk cfg p := fun k ↦ by
    obtain ⟨t, p, ht, htocc, hp⟩ := follow_active cfg (2 * (n + m)) (entryPosToNode (A k))
      (Nat.sub_le _ _) ((entry_occupied_iff cfg _ (isEntryNode_entryPosToNode (A k))).mpr ⟨k, rfl⟩)
    obtain ⟨j, rfl⟩ := (exit_occupied_iff cfg t ht).mp htocc; exact ⟨j, p, hp⟩
  let f : Fin d → Fin d := fun k ↦ (hfollow k).choose
  let p0 := fun k ↦ (hfollow k).choose_spec.choose
  have hp0 : ∀ k, IsActiveWalk cfg (p0 k) := fun k ↦ (hfollow k).choose_spec.choose_spec
  have hdisj0 : ∀ {k₁ k₂}, k₁ ≠ k₂ → TauCeti.AreVertexDisjoint (p0 k₁) (p0 k₂) := fun hne ↦
    active_walks_disjoint cfg (p0 _) (p0 _) (isEntryNode_entryPosToNode (A _))
      (isEntryNode_entryPosToNode (A _))
      (fun h ↦ hne (hA.injective (entryPosToNode_injective h))) (hp0 _) (hp0 _)
  have hf_inj : Function.Injective f := fun k₁ k₂ heq ↦ by_contra fun hne ↦
    TauCeti.areVertexDisjoint_iff.mp (hdisj0 hne) (exitPosToNode (B (f k₁)))
      (@_root_.Quiver.Path.end_mem_vertices (SVNode n m) ⟨SVEdge n m⟩ _ _ _)
      (heq ▸ @_root_.Quiver.Path.end_mem_vertices (SVNode n m) ⟨SVEdge n m⟩ _ _ _)
  let σ : Equiv.Perm (Fin d) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let Pσ : TauCeti.PathTuple (SVEdge n m) (entryPosToNode ∘ A) (exitPosToNode ∘ B) σ := p0
  have hPσ : TauCeti.IsNonIntersecting Pσ := fun _ _ hne ↦ hdisj0 hne
  have hσ : σ = 1 := by_contra fun hne ↦ sv_nonIntersecting_perm_eq_one hA hB hne Pσ hPσ
  let P : TauCeti.PathTuple (SVEdge n m) (entryPosToNode ∘ A) (exitPosToNode ∘ B) 1 :=
    fun k ↦ TauCeti.ArrowWalk.castTarget (by rw [← hσ]) (Pσ k)
  have hP_act : ∀ k, IsActiveWalk cfg (P k) := fun k a ha ↦ by
    have hca : ∀ {s t₁ t₂ : SVNode n m} (h : t₁ = t₂) (q : TauCeti.ArrowWalk (SVEdge n m) s t₁),
        (TauCeti.ArrowWalk.castTarget h q).arrows = q.arrows := by rintro _ _ _ rfl _; rfl
    rw [hca] at ha; exact hp0 k a ha
  have hP : TauCeti.IsNonIntersecting P := fun k₁ k₂ hne ↦ by
    change TauCeti.AreVertexDisjoint (P k₁) (P k₂); rw [TauCeti.areVertexDisjoint_iff]
    intro v hv₁ hv₂; simp only [P, TauCeti.ArrowWalk.vertices_castTarget] at hv₁ hv₂
    exact TauCeti.areVertexDisjoint_iff.mp (hPσ hne) v hv₁ hv₂
  have harrow : ∀ {u v : SVNode n m} (e : SVEdge n m u v), hasArrow P e = cfg.usesEdge e := by
    intro u v e; apply Bool.eq_iff_iff.mpr; simp only [hasArrow, decide_eq_true_eq]
    refine ⟨fun ⟨k, hk⟩ ↦ hP_act k ⟨u, v, e⟩ hk, fun he ↦ ?_⟩
    obtain ⟨s, q₁, hs, hsocc, hq₁⟩ := trace_back_active cfg (svNodeRank u) u le_rfl
      (cfg.occupied_of_usesEdge e he).1
    obtain ⟨k, rfl⟩ := (entry_occupied_iff cfg s hs).mp hsocc
    obtain ⟨t, q₂, ht, _, hq₂⟩ := follow_active cfg (2 * (n + m)) v (Nat.sub_le _ _)
      (cfg.occupied_of_usesEdge e he).2
    have hcomp_act : IsActiveWalk cfg ((q₁.cons e).comp q₂) := fun a ha ↦ by
      rw [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons, List.mem_append,
        List.mem_append, List.mem_singleton] at ha
      rcases ha with (ha | rfl) | ha
      exacts [hq₁ a ha, he, hq₂ a ha]
    have huniq := active_walk_unique cfg (2 * (n + m)) (Nat.sub_le _ _)
      ((q₁.cons e).comp q₂) (P k) ht (isExitNode_exitPosToNode (B k)) hcomp_act (hP_act k)
    have harr := congrArg (fun s : Σ t, TauCeti.ArrowWalk (SVEdge n m) (entryPosToNode (A k)) t ↦
      s.2.arrows) huniq
    exact ⟨k, harr ▸ (by rw [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons]; simp)⟩
  have hocc_eq : ∀ u : SVNode n m, hasVertex P u = cfg.occupied u := fun u ↦ by
    apply Bool.eq_iff_iff.mpr; by_cases hex : isExitNode u = true
    · rw [exit_occupied_iff cfg u hex]; simp only [hasVertex, decide_eq_true_eq]
      exact exists_congr fun k ↦ by rw [mem_vertices_exit_iff (P k) hex, eq_comm]; rfl
    · rw [hasVertex_iff_out P (Bool.eq_false_iff.mpr hex)]
      exact ⟨fun ⟨_, e, he⟩ ↦ (cfg.occupied_of_usesEdge e ((harrow e).symm.trans he)).1,
        fun hocc ↦ by
          obtain ⟨v, e, he⟩ := cfg.exists_out_edge hocc (Bool.eq_false_iff.mpr hex)
          exact ⟨v, e, (harrow e).trans he⟩⟩
  refine ⟨P, hP, CellConfig.ext (funext fun i ↦ funext fun j ↦ hocc_eq (.horiz i j))
    (funext fun i ↦ funext fun j ↦ hocc_eq (.vert i j)) (funext fun i ↦ funext fun j ↦
      cellChoice_eq_of_edges
        ((tupleToConfig_usesEdge P hP (.leftIn i j)).trans (harrow (.leftIn i j)))
        ((tupleToConfig_usesEdge P hP (.topIn i j)).trans (harrow (.topIn i j)))
        ((tupleToConfig_usesEdge P hP (.botOut i j)).trans (harrow (.botOut i j)))
        ((tupleToConfig_usesEdge P hP (.rightOut i j)).trans (harrow (.rightOut i j)))
        ((tupleToConfig_usesEdge P hP (.diagEdge i j)).trans (harrow (.diagEdge i j))))⟩

private theorem tupleToConfig_injective
    {P₁ P₂ : TauCeti.PathTuple (SVEdge n m) (entryPosToNode ∘ A) (exitPosToNode ∘ B) 1}
    (hP₁ : TauCeti.IsNonIntersecting P₁) (hP₂ : TauCeti.IsNonIntersecting P₂)
    (heq : tupleToConfig P₁ hP₁ = tupleToConfig P₂ hP₂) : P₁ = P₂ := funext fun k ↦
  eq_of_heq (Sigma.ext_iff.mp (active_walk_unique (tupleToConfig P₁ hP₁) (2 * (n + m))
    (Nat.sub_le _ _) (P₁ k) (P₂ k) (isExitNode_exitPosToNode (B k)) (isExitNode_exitPosToNode (B k))
    (fun a ha ↦ by
      rw [tupleToConfig_usesEdge]; simp only [hasArrow, decide_eq_true_eq]; exact ⟨k, ha⟩)
    (fun a ha ↦ by
      rw [heq, tupleToConfig_usesEdge]; simp only [hasArrow, decide_eq_true_eq]; exact ⟨k, ha⟩))).2

private def cellEdgeEquiv (n m : ℕ) :
    (Fin n × Fin m × Fin 5) ≃ Σ u v : SVNode n m, SVEdge n m u v where
  toFun | (i, j, ⟨0, _⟩) => ⟨_, _, .leftIn i j⟩ | (i, j, ⟨1, _⟩) => ⟨_, _, .botOut i j⟩
        | (i, j, ⟨2, _⟩) => ⟨_, _, .topIn i j⟩ | (i, j, ⟨3, _⟩) => ⟨_, _, .rightOut i j⟩
        | (i, j, ⟨4, _⟩) => ⟨_, _, .diagEdge i j⟩
  invFun | ⟨_, _, .leftIn i j⟩ => (i, j, 0) | ⟨_, _, .botOut i j⟩ => (i, j, 1)
         | ⟨_, _, .topIn i j⟩ => (i, j, 2) | ⟨_, _, .rightOut i j⟩ => (i, j, 3)
         | ⟨_, _, .diagEdge i j⟩ => (i, j, 4)
  left_inv := fun ⟨_, _, t⟩ ↦ by fin_cases t <;> rfl
  right_inv := fun ⟨_, _, e⟩ ↦ by cases e <;> rfl

private theorem pathTupleWeight_eq_configWeight {K : Type*} [Field K]
    (w : Fin n → Fin m → VertexWeights K)
    (P : TauCeti.PathTuple (SVEdge n m) (entryPosToNode ∘ A) (exitPosToNode ∘ B) 1)
    (hP : TauCeti.IsNonIntersecting P) :
    TauCeti.pathTupleWeight (edgeWeight w) P =
      ∏ i : Fin n, ∏ j : Fin m, ((tupleToConfig P hP).c i j).weight (w i j) := by
  classical
  let f : (Σ u v : SVNode n m, SVEdge n m u v) → K := fun a ↦ edgeWeight w a.1 a.2.1 a.2.2
  have hlhs : TauCeti.pathTupleWeight (edgeWeight w) P =
      ∏ a ∈ Finset.univ.biUnion (fun k : Fin d ↦ (P k).arrows.toFinset), f a := by
    rw [TauCeti.pathTupleWeight_def, Finset.prod_biUnion fun k₁ _ k₂ _ hne ↦
      Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦
        TauCeti.areVertexDisjoint_iff.mp (TauCeti.isNonIntersecting_iff.mp hP hne) a.1
          (mem_vertices_of_mem_arrows (List.mem_toFinset.mp ha₁)).1
          (mem_vertices_of_mem_arrows (List.mem_toFinset.mp ha₂)).1]
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [TauCeti.pathWeight_def,
        List.prod_toFinset _ (List.Nodup.of_map _ (arrows_nodup_fst (P k)))]
  have hbij : (∏ a ∈ Finset.univ.biUnion (fun k : Fin d ↦ (P k).arrows.toFinset), f a) =
      ∏ x ∈ Finset.univ.filter
        (fun x ↦ (tupleToConfig P hP).usesEdge (cellEdgeEquiv n m x).2.2 = true),
        f (cellEdgeEquiv n m x) := by
    symm; refine Finset.prod_bij (fun x _ ↦ cellEdgeEquiv n m x) ?_
      (fun _ _ _ _ h ↦ (cellEdgeEquiv n m).injective h) ?_ (fun _ _ ↦ rfl)
    · intro x hx; have hmem := (Finset.mem_filter.mp hx).2
      rw [tupleToConfig_usesEdge] at hmem; simp only [hasArrow, decide_eq_true_eq] at hmem
      obtain ⟨k, hk⟩ := hmem
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, List.mem_toFinset.mpr hk⟩
    · intro a ha; obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp ha
      refine ⟨(cellEdgeEquiv n m).symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (cellEdgeEquiv n m).apply_symm_apply a⟩
      have hcast := (cellEdgeEquiv n m).apply_symm_apply a; rcases a with ⟨u, v, e⟩
      rw [hcast, tupleToConfig_usesEdge]; simp only [hasArrow, decide_eq_true_eq]
      exact ⟨k, List.mem_toFinset.mp hk⟩
  rw [hlhs, hbij, Finset.prod_filter, Fintype.prod_prod_type]; simp_rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  have hch : ∀ ch : CellChoice,
      (if ch.left = true then (w i j).c2 else 1) * (if ch.bot = true then (1 : K) else 1) *
      (if ch.usesTopIn = true then (w i j).b1 else 1) *
      (if ch.usesRightOut = true then (w i j).b2 / (w i j).c2 else 1) *
      (if ch.usesDiag = true then (w i j).a2 / (w i j).c2 else 1) = ch.weight (w i j) := fun ch ↦ by
    cases ch <;> simp [CellChoice.weight, CellChoice.left, CellChoice.bot,
      CellChoice.usesTopIn, CellChoice.usesRightOut, CellChoice.usesDiag]
  simp only [Fin.prod_univ_five, cellEdgeEquiv, Equiv.coe_fn_mk, f, edgeWeight, CellConfig.usesEdge]
  convert hch ((tupleToConfig P hP).c i j) using 1; congr 1

end PathBijection

/-- **Local vertex bijection and weight preservation** (Appendix A, lines 2150–2200): for
normalized free-fermionic weights `w` over a field `K` with `c2 ≠ 0` and strictly increasing
entries `A` and exits `B`, the weighted sum of non-intersecting path tuples in `SVEdge n m`
equals the six-vertex `gridPartitionFn`. -/
theorem sum_nonIntersecting_eq_gridPartitionFn {K : Type*} [Field K] {n m d : ℕ}
    (w : Fin n → Fin m → VertexWeights K)
    (ha1 : ∀ i j, (w i j).a1 = 1) (hff : ∀ i j, (w i j).IsFreeFermionic)
    (hc2 : ∀ i j, (w i j).c2 ≠ 0)
    {A B : Fin d → Fin (n + m)} (hA : StrictMono A) (hB : StrictMono B) :
    (∑ P ∈ TauCeti.nonIntersectingFinset svEdge_isAcyclic
        (entryPosToNode ∘ A) (exitPosToNode ∘ B) 1,
      TauCeti.pathTupleWeight (edgeWeight w) P) =
      gridPartitionFn (fun i j ↦ (w i j).eval)
        (leftOfEntries A) (rightOfExits B) (topOfEntries A) (botOfExits B) := by
  rw [← sum_cellConfig_eq_gridPartitionFn w ha1 hff hc2]
  refine Finset.sum_bij
    (fun P hP ↦ tupleToConfig P ((TauCeti.mem_nonIntersectingFinset svEdge_isAcyclic).mp hP))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun P₁ hP₁ P₂ hP₂ heq ↦ tupleToConfig_injective
      ((TauCeti.mem_nonIntersectingFinset svEdge_isAcyclic).mp hP₁)
      ((TauCeti.mem_nonIntersectingFinset svEdge_isAcyclic).mp hP₂) heq)
    (fun cfg _ ↦ by
      obtain ⟨P, hP, hcfg⟩ := exists_tuple_of_config hA hB cfg
      exact ⟨P, (TauCeti.mem_nonIntersectingFinset svEdge_isAcyclic).mpr hP, hcfg⟩)
    (fun P hP ↦ pathTupleWeight_eq_configWeight w P
      ((TauCeti.mem_nonIntersectingFinset svEdge_isAcyclic).mp hP))

/-- Single-path specialization (`d = 1`): the total directed path weight from `entryPosToNode a`
to `exitPosToNode b` equals `onePathPartitionFn w a b`. -/
theorem totalPathWeight_eq_onePathPartitionFn {K : Type*} [Field K] {n m : ℕ}
    (w : Fin n → Fin m → VertexWeights K)
    (ha1 : ∀ i j, (w i j).a1 = 1) (hff : ∀ i j, (w i j).IsFreeFermionic)
    (hc2 : ∀ i j, (w i j).c2 ≠ 0) (a b : Fin (n + m)) :
    TauCeti.totalPathWeight svEdge_isAcyclic (edgeWeight w)
        (entryPosToNode a) (exitPosToNode b) =
      onePathPartitionFn w a b := by
  have h1 := sum_nonIntersecting_eq_gridPartitionFn w ha1 hff hc2
    (A := fun _ : Fin 1 ↦ a) (B := fun _ : Fin 1 ↦ b)
    (fun i j h ↦ absurd (Subsingleton.elim i j) h.ne)
    (fun i j h ↦ absurd (Subsingleton.elim i j) h.ne)
  rw [onePathPartitionFn, ← h1, TauCeti.totalPathWeight_def]
  refine Finset.sum_bij (fun p _ _ ↦ p)
    (fun p _ ↦ (TauCeti.mem_nonIntersectingFinset svEdge_isAcyclic).mpr
      (fun i j h ↦ absurd (Subsingleton.elim i j) h))
    (fun _ _ _ _ h ↦ congrFun h 0)
    (fun P _ ↦ ⟨P 0, TauCeti.mem_arrowWalkFinset svEdge_isAcyclic (P 0),
      funext fun i ↦ by rw [Fin.eq_zero i]⟩)
    (fun _ _ ↦ by simp [TauCeti.pathTupleWeight_def])

/-! ### 5. Proposition `lem:svlgv`: Six-Vertex LGV Lemma and Specializations -/

private theorem sv_lgv_field {K : Type*} [Field K] {n m d : ℕ}
    (w : Fin n → Fin m → VertexWeights K)
    (ha1 : ∀ i j, (w i j).a1 = 1) (hff : ∀ i j, (w i j).IsFreeFermionic)
    (hc2 : ∀ i j, (w i j).c2 ≠ 0)
    {A B : Fin d → Fin (n + m)} (hA : StrictMono A) (hB : StrictMono B) :
    gridPartitionFn (fun i j ↦ (w i j).eval)
        (leftOfEntries A) (rightOfExits B) (topOfEntries A) (botOfExits B) =
      (Matrix.of fun i j : Fin d ↦ onePathPartitionFn w (A i) (B j)).det := by
  rw [← sum_nonIntersecting_eq_gridPartitionFn w ha1 hff hc2 hA hB,
    lgv_lemma svEdge_isAcyclic (edgeWeight w) (entryPosToNode ∘ A) (exitPosToNode ∘ B)
      (fun _ hσ P ↦ sv_nonIntersecting_perm_eq_one hA hB hσ P)]
  congr 1; ext i j; exact totalPathWeight_eq_onePathPartitionFn w ha1 hff hc2 (A i) (B j)

private def mapWeights {R S : Type*} (f : R → S) (w : VertexWeights R) : VertexWeights S where
  a1 := f w.a1; a2 := f w.a2; b1 := f w.b1; b2 := f w.b2; c1 := f w.c1; c2 := f w.c2

private theorem mapWeights_eval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (w : VertexWeights R) (l t bt r : Bool) :
    (mapWeights f w).eval l t bt r = f (w.eval l t bt r) := by
  cases l <;> cases t <;> cases bt <;> cases r <;>
    first
    | (rw [VertexWeights.eval_eq_zero_of_ne_sum _ (by decide),
        VertexWeights.eval_eq_zero_of_ne_sum _ (by decide), map_zero])
    | simp [mapWeights]

private theorem map_gridPartitionFn {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n m : ℕ} (w : Fin n → Fin m → VertexWeights R)
    (leftB rightB : Fin n → Bool) (topB botB : ColState m) :
    f (gridPartitionFn (fun i j ↦ (w i j).eval) leftB rightB topB botB) =
      gridPartitionFn (fun i j ↦ (mapWeights f (w i j)).eval) leftB rightB topB botB := by
  simp only [gridPartitionFn_def, rowTransferOp_apply, map_sum, map_prod, mapWeights_eval]

/-- **Proposition `lem:svlgv` (normalized, over any commutative ring)** (Appendix A, lines
2137–2143): for any free-fermionic six-vertex weights `w` over a commutative ring `R` with
`a1 = 1` at every vertex and strictly increasing boundary positions `A, B`, the grid partition
function equals `det (onePathPartitionFn w (A i) (B j))`. -/
theorem sv_lgv {R : Type*} [CommRing R] {n m d : ℕ}
    (w : Fin n → Fin m → VertexWeights R)
    (ha1 : ∀ i j, (w i j).a1 = 1) (hff : ∀ i j, (w i j).IsFreeFermionic)
    {A B : Fin d → Fin (n + m)} (hA : StrictMono A) (hB : StrictMono B) :
    gridPartitionFn (fun i j ↦ (w i j).eval)
        (leftOfEntries A) (rightOfExits B) (topOfEntries A) (botOfExits B) =
      (Matrix.of fun i j : Fin d ↦ onePathPartitionFn w (A i) (B j)).det := by
  let P := MvPolynomial (Fin n × Fin m × Fin 4) ℤ
  let K := FractionRing P
  let ι : P →+* K := algebraMap P K
  let wP : Fin n → Fin m → VertexWeights P := fun i j ↦
    ⟨1, MvPolynomial.X (i, j, 2) * MvPolynomial.X (i, j, 3) -
        MvPolynomial.X (i, j, 0) * MvPolynomial.X (i, j, 1),
     MvPolynomial.X (i, j, 0), MvPolynomial.X (i, j, 1),
     MvPolynomial.X (i, j, 2), MvPolynomial.X (i, j, 3)⟩
  let wK : Fin n → Fin m → VertexWeights K := fun i j ↦ mapWeights ι (wP i j)
  have hK := sv_lgv_field wK (fun i j ↦ by simp [wK, wP, mapWeights])
    (fun i j ↦ by
      rw [VertexWeights.isFreeFermionic_iff]
      simp only [wK, wP, mapWeights, map_one, one_mul, map_sub, map_mul]; ring)
    (fun i j h ↦ MvPolynomial.X_ne_zero (i, j, (3 : Fin 4))
      (IsFractionRing.injective P K (by simpa [ι, wK, wP, mapWeights] using h))) hA hB
  have hP : gridPartitionFn (fun i j ↦ (wP i j).eval)
        (leftOfEntries A) (rightOfExits B) (topOfEntries A) (botOfExits B) =
      (Matrix.of fun i j : Fin d ↦ onePathPartitionFn wP (A i) (B j)).det := by
    apply IsFractionRing.injective P K; change ι _ = ι _
    rw [map_gridPartitionFn ι wP, RingHom.map_det]
    convert hK using 2; ext i j; exact map_gridPartitionFn ι wP _ _ _ _
  let val : Fin n × Fin m × Fin 4 → R
    | (i, j, ⟨0, _⟩) => (w i j).b1 | (i, j, ⟨1, _⟩) => (w i j).b2
    | (i, j, ⟨2, _⟩) => (w i j).c1 | (i, j, ⟨3, _⟩) => (w i j).c2
  let φ : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) val
  have hφX : ∀ x, φ (MvPolynomial.X x) = val x := MvPolynomial.eval₂Hom_X' (Int.castRingHom R) val
  have hφw : ∀ i j, mapWeights φ (wP i j) = w i j := fun i j ↦ by
    have hf := hff i j; rw [VertexWeights.isFreeFermionic_iff, ha1 i j, one_mul] at hf
    ext <;> simp only [mapWeights, wP, map_one, map_sub, map_mul, hφX]
    · exact (ha1 i j).symm
    · exact (eq_sub_of_add_eq hf).symm
    all_goals rfl
  have hR := congrArg φ hP
  rw [map_gridPartitionFn φ wP, RingHom.map_det] at hR; simp_rw [hφw] at hR
  convert hR using 2; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, onePathPartitionFn,
    map_gridPartitionFn φ wP, hφw]

private theorem gridPartitionFn_div_a1 {K : Type*} [Field K] {n m : ℕ}
    (w : Fin n → Fin m → VertexWeights K) (leftB rightB : Fin n → Bool) (topB botB : ColState m) :
    gridPartitionFn (fun i j ↦ (mapWeights (· / (w i j).a1) (w i j)).eval)
        leftB rightB topB botB =
      gridPartitionFn (fun i j ↦ (w i j).eval) leftB rightB topB botB /
        (∏ i : Fin n, ∏ j : Fin m, (w i j).a1) := by
  have heval : ∀ i j l t bt r,
      (mapWeights (· / (w i j).a1) (w i j)).eval l t bt r =
        (w i j).eval l t bt r / (w i j).a1 := fun i j l t bt r ↦ by
    cases l <;> cases t <;> cases bt <;> cases r <;>
      first
      | (rw [VertexWeights.eval_eq_zero_of_ne_sum _ (by decide),
          VertexWeights.eval_eq_zero_of_ne_sum _ (by decide), zero_div])
      | simp [mapWeights]
  simp only [gridPartitionFn_def, rowTransferOp_apply, heval, Finset.prod_div_distrib,
    ← Finset.sum_div]

/-- **Proposition `lem:svlgv` (unnormalized)** (Appendix A, eq. 2146): for free-fermionic
six-vertex weights `w` over a field `K` with `(w i j).a1 ≠ 0` at every vertex,
`Z / ∏ v, a1(v) = det (Z_{A_i → B_j} / ∏ v, a1(v))`. -/
theorem sv_lgv_unnormalized {K : Type*} [Field K] {n m d : ℕ}
    (w : Fin n → Fin m → VertexWeights K)
    (ha1 : ∀ i j, (w i j).a1 ≠ 0) (hff : ∀ i j, (w i j).IsFreeFermionic)
    {A B : Fin d → Fin (n + m)} (hA : StrictMono A) (hB : StrictMono B) :
    gridPartitionFn (fun i j ↦ (w i j).eval)
        (leftOfEntries A) (rightOfExits B) (topOfEntries A) (botOfExits B) /
        (∏ i : Fin n, ∏ j : Fin m, (w i j).a1) =
      (Matrix.of fun i j : Fin d ↦
        onePathPartitionFn w (A i) (B j) / (∏ r : Fin n, ∏ c : Fin m, (w r c).a1)).det := by
  let w' : Fin n → Fin m → VertexWeights K := fun i j ↦ mapWeights (· / (w i j).a1) (w i j)
  have h1 := sv_lgv w' (fun i j ↦ div_self (ha1 i j)) (fun i j ↦ by
    rw [VertexWeights.isFreeFermionic_iff]
    have hf := hff i j; rw [VertexWeights.isFreeFermionic_iff] at hf
    have ha := ha1 i j; simp only [w', mapWeights]; field_simp; exact hf) hA hB
  rw [gridPartitionFn_div_a1 w] at h1
  convert h1 using 2; ext i j; exact (gridPartitionFn_div_a1 w _ _ _ _).symm

/-- Embed a top-boundary column index `j : Fin m` into `Fin (n + m)` entry order (`n + j`). -/
def topEntryPos (n : ℕ) {m : ℕ} (j : Fin m) : Fin (n + m) := ⟨n + j.1, by omega⟩

theorem topEntryPos_def (n : ℕ) {m : ℕ} (j : Fin m) :
    topEntryPos n j = ⟨n + j.1, by omega⟩ := by rfl

/-- Embed a bottom-boundary column index `j : Fin m` into `Fin (n + m)` exit order (`j`). -/
def botExitPos (n : ℕ) {m : ℕ} (j : Fin m) : Fin (n + m) := ⟨j.1, by omega⟩

theorem botExitPos_def (n : ℕ) {m : ℕ} (j : Fin m) :
    botExitPos n j = ⟨j.1, by omega⟩ := by rfl

/-- `entryPosToNode` sends `topEntryPos n j` to the top midpoint `vert 0 j`. -/
@[simp]
theorem entryPosToNode_topEntryPos {n m : ℕ} (j : Fin m) :
    entryPosToNode (topEntryPos n j) = .vert 0 j := by
  unfold entryPosToNode topEntryPos
  rw [dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n j.1))]; congr 1; exact Fin.ext (by simp)

/-- `exitPosToNode` sends `botExitPos n j` to the bottom midpoint `vert (Fin.last n) j`. -/
@[simp]
theorem exitPosToNode_botExitPos {n m : ℕ} (j : Fin m) :
    exitPosToNode (botExitPos n j) = .vert (Fin.last n) j := by
  unfold exitPosToNode botExitPos; rw [dite_eq_left j.2]

private theorem topEntryPos_strictMono {n m : ℕ} : StrictMono (topEntryPos n (m := m)) :=
  fun _ _ h ↦ Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp h; omega)

private theorem botExitPos_strictMono {n m : ℕ} : StrictMono (botExitPos n (m := m)) :=
  fun _ _ h ↦ Fin.mk_lt_mk.mpr (Fin.lt_def.mp h)

private theorem onePathPartitionFn_top_bot {R : Type*} [CommRing R] {n m : ℕ}
    (w : Fin n → Fin m → VertexWeights R) (j₁ j₂ : Fin m) :
    onePathPartitionFn w (topEntryPos n j₁) (botExitPos n j₂) =
      gridPartitionFn (fun i j ↦ (w i j).eval) (fun _ ↦ false) (fun _ ↦ false)
        (fun c ↦ decide (c = j₁)) (fun c ↦ decide (c = j₂)) := by
  unfold onePathPartitionFn
  congr 1 <;> funext _ <;> simp [leftOfEntries, rightOfExits, topOfEntries, botOfExits, eq_comm]

/-- **Top-to-bottom specialization of `lem:svlgv` (normalized, over any commutative ring)**:
for strictly increasing top and bottom occupied columns `topCols, botCols : Fin d → Fin m` and
empty left/right boundaries, the grid partition function equals the determinant of single-path
top-to-bottom partition functions. -/
theorem sv_lgv_top_bot {R : Type*} [CommRing R] {n m d : ℕ}
    (w : Fin n → Fin m → VertexWeights R)
    (ha1 : ∀ i j, (w i j).a1 = 1) (hff : ∀ i j, (w i j).IsFreeFermionic)
    {topCols botCols : Fin d → Fin m} (hTop : StrictMono topCols) (hBot : StrictMono botCols) :
    gridPartitionFn (fun i j ↦ (w i j).eval) (fun _ ↦ false) (fun _ ↦ false)
        (fun j ↦ decide (∃ k : Fin d, topCols k = j))
        (fun j ↦ decide (∃ k : Fin d, botCols k = j)) =
      (Matrix.of fun i j : Fin d ↦
        gridPartitionFn (fun r c ↦ (w r c).eval) (fun _ ↦ false) (fun _ ↦ false)
          (fun c ↦ decide (c = topCols i)) (fun c ↦ decide (c = botCols j))).det := by
  convert sv_lgv w ha1 hff (topEntryPos_strictMono.comp hTop) (botExitPos_strictMono.comp hBot)
    using 2 <;> ext _ <;>
    simp [leftOfEntries, rightOfExits, topOfEntries, botOfExits, onePathPartitionFn_top_bot]

/-- **Top-to-bottom specialization of `lem:svlgv` (unnormalized, over a field)**:
for free-fermionic weights `w` over a field `K` with `a1 ≠ 0`, strictly increasing top and bottom
columns `topCols, botCols : Fin d → Fin m`, and empty left/right boundaries, the normalized grid
partition function equals the determinant of normalized single-path top-to-bottom partition
functions. -/
theorem sv_lgv_top_bot_unnormalized {K : Type*} [Field K] {n m d : ℕ}
    (w : Fin n → Fin m → VertexWeights K)
    (ha1 : ∀ i j, (w i j).a1 ≠ 0) (hff : ∀ i j, (w i j).IsFreeFermionic)
    {topCols botCols : Fin d → Fin m} (hTop : StrictMono topCols) (hBot : StrictMono botCols) :
    gridPartitionFn (fun i j ↦ (w i j).eval) (fun _ ↦ false) (fun _ ↦ false)
        (fun j ↦ decide (∃ k : Fin d, topCols k = j))
        (fun j ↦ decide (∃ k : Fin d, botCols k = j)) /
        (∏ i : Fin n, ∏ j : Fin m, (w i j).a1) =
      (Matrix.of fun i j : Fin d ↦
        gridPartitionFn (fun r c ↦ (w r c).eval) (fun _ ↦ false) (fun _ ↦ false)
          (fun c ↦ decide (c = topCols i)) (fun c ↦ decide (c = botCols j)) /
          (∏ r : Fin n, ∏ c : Fin m, (w r c).a1)).det := by
  convert sv_lgv_unnormalized w ha1 hff
    (topEntryPos_strictMono.comp hTop) (botExitPos_strictMono.comp hBot) using 3 <;> ext _ <;>
    simp [leftOfEntries, rightOfExits, topOfEntries, botOfExits, onePathPartitionFn_top_bot]

end Papers.arxiv_2301_12110
