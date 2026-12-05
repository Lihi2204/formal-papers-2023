module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Silvia Noschese and Lothar Reichel, "Network analysis with the aid of the path length matrix",
arXiv:2305.07978 (staged 2023-05-13), https://arxiv.org/abs/2305.07978. Original paper
copyright (c) 2023 Silvia Noschese and Lothar Reichel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Path Graph Distances and the Wiener Upper Bound on Average Shortest Path Length

This module formalizes the total distance and average shortest path length for the path
graph `SimpleGraph.pathGraph n` (reusing the exact path-graph distance formula
`SimpleGraph.dist_pathGraph` from `PaperLib.Combinatorics.SimpleGraph.GraphBurning`), together
with the extremal upper bound showing that among all connected simple graphs on `n` vertices, the
path graph maximizes the total distance (Wiener index) and average shortest path length
`(n + 1) / 3`.

## Main declarations

* `Papers.arxiv_2305_07978.sum_dist_pathGraph`: closed-form identity
  `3 * ∑ i, ∑ j, (pathGraph n).dist i j = n * (n - 1) * (n + 1)`.
* `Papers.arxiv_2305_07978.avgDist_pathGraph`: average shortest path length of `pathGraph n`
  equals `((n : ℝ) + 1) / 3` for `2 ≤ n`.
* `Papers.arxiv_2305_07978.connected_two_mul_sum_dist_le`: rooted distance sum bound
  `2 * ∑ v, G.dist u v ≤ |V| * (|V| - 1)` for any finite connected graph `G`.
* `Papers.arxiv_2305_07978.isTree_two_mul_sum_dist_le`: specialization of the rooted distance sum
  bound to any finite tree `T`.
* `Papers.arxiv_2305_07978.isTree_three_mul_sum_dist_le`: Wiener index upper bound
  `3 * ∑ u, ∑ v, T.dist u v ≤ |V| * (|V| - 1) * (|V| + 1)` for any finite tree `T`, proved by
  leaf-peeling induction on `|V|`.
* `Papers.arxiv_2305_07978.connected_three_mul_sum_dist_le`: Wiener index upper bound for any
  finite connected simple graph `G`, deduced via spanning-tree existence.
* `Papers.arxiv_2305_07978.connected_avgDist_le`: extremal upper bound `((n : ℝ) + 1) / 3` on the
  average shortest path length of any finite connected simple graph on `n ≥ 2` vertices.

## Source correspondence

Corresponds to `main.tex` (`\label{s3}`, Section 3.3
"Average shortest path length", lines 494–506):
* Path graph average shortest path length `a_G = (n + 1) / 3` (via `SimpleGraph.dist_pathGraph`):
  `Papers.arxiv_2305_07978.sum_dist_pathGraph`,
  `Papers.arxiv_2305_07978.avgDist_pathGraph`.
* Maximality of `(n + 1) / 3` across unweighted connected graphs on `n` vertices:
  `Papers.arxiv_2305_07978.connected_two_mul_sum_dist_le`,
  `Papers.arxiv_2305_07978.isTree_two_mul_sum_dist_le`,
  `Papers.arxiv_2305_07978.isTree_three_mul_sum_dist_le`,
  `Papers.arxiv_2305_07978.connected_three_mul_sum_dist_le`,
  `Papers.arxiv_2305_07978.connected_avgDist_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_07978

open SimpleGraph

section PathGraph

private lemma two_mul_sum_fin_sub (n : ℕ) :
    2 * (∑ i : Fin n, (n - (i : ℕ))) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hcongr : ∑ i : Fin n, (n + 1 - (i : ℕ)) = ∑ i : Fin n, ((n - (i : ℕ)) + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by omega
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, Nat.add_sub_cancel_left]
    linarith

private lemma two_mul_sum_fin_val (n : ℕ) :
    2 * (∑ k : Fin n, (k : ℕ)) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    cases n with
    | zero => simp
    | succ m =>
      have hm : (m + 1) - 1 = m := rfl
      have hsucc : (m + 1 + 1) - 1 = m + 1 := rfl
      rw [hm] at ih
      rw [hsucc]
      nlinarith

/-- Total ordered-pair distance sum (twice the Wiener index) on `SimpleGraph.pathGraph n`:
`3 * ∑ i, ∑ j, (pathGraph n).dist i j = n * (n - 1) * (n + 1)`. -/
theorem sum_dist_pathGraph (n : ℕ) :
    3 * (∑ i : Fin n, ∑ j : Fin n, (pathGraph n).dist i j) = n * (n - 1) * (n + 1) := by
  simp_rw [dist_pathGraph]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hrow : ∀ i : Fin n,
        ∑ j : Fin (n + 1), Int.natAbs (((i.castSucc : Fin (n + 1)) : ℤ) - (j : ℤ)) =
          (∑ j : Fin n, Int.natAbs ((i : ℤ) - (j : ℤ))) + (n - (i : ℕ)) := by
      intro i
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      congr 1
      omega
    have hlast :
        ∑ j : Fin (n + 1), Int.natAbs (((Fin.last n : Fin (n + 1)) : ℤ) - (j : ℤ)) =
          ∑ j : Fin n, (n - (j : ℕ)) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, sub_self, Int.natAbs_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      omega
    simp_rw [hrow, Finset.sum_add_distrib, hlast]
    have hsub := two_mul_sum_fin_sub n
    cases n with
    | zero => simp at ih ⊢
    | succ m =>
      have hm : (m + 1) - 1 = m := rfl
      have hsucc : (m + 1 + 1) - 1 = m + 1 := rfl
      rw [hm] at ih
      rw [hsucc]
      nlinarith

/-- The average shortest path length over distinct vertex pairs of `SimpleGraph.pathGraph n`
equals `(n + 1) / 3` for every `n ≥ 2`. -/
theorem avgDist_pathGraph (n : ℕ) (hn : 2 ≤ n) :
    (∑ i : Fin n, ∑ j : Fin n, ((pathGraph n).dist i j : ℝ)) /
      ((n : ℝ) * ((n : ℝ) - 1)) = ((n : ℝ) + 1) / 3 := by
  have hsum :
      ((3 * (∑ i : Fin n, ∑ j : Fin n, (pathGraph n).dist i j) : ℕ) : ℝ) =
        ((n * (n - 1) * (n + 1) : ℕ) : ℝ) :=
    congrArg (Nat.cast : ℕ → ℝ) (sum_dist_pathGraph n)
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hsum
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have hr : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  field_simp
  linarith

end PathGraph

section WienerUpperBound

private lemma dist_getVert_le {V : Type*} {G : SimpleGraph V} {u w : V}
    (p : G.Walk u w) (k : ℕ) : G.dist u (p.getVert k) ≤ k := by
  induction p generalizing k with
  | nil => simp
  | @cons a b c hadj q ih =>
    cases k with
    | zero => simp
    | succ k =>
      have htri := hadj.reachable.dist_triangle_left (q.getVert k)
      rw [dist_eq_one_iff_adj.mpr hadj] at htri
      have hih := ih k
      simp only [Walk.getVert_cons_succ]
      omega

private lemma dist_getVert_right_le {V : Type*} {G : SimpleGraph V} {u w : V}
    (p : G.Walk u w) (k : ℕ) : G.dist (p.getVert k) w ≤ p.length - k := by
  induction p generalizing k with
  | nil => simp
  | @cons a b c hadj q ih =>
    cases k with
    | zero => simpa using dist_le (Walk.cons hadj q)
    | succ k => simpa [Walk.length_cons] using ih k

private lemma dist_getVert_eq_of_length_eq_dist {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {u w : V} {p : G.Walk u w} (hp : p.length = G.dist u w)
    {k : ℕ} (hk : k ≤ p.length) : G.dist u (p.getVert k) = k := by
  have h1 := dist_getVert_le p k
  have h2 := dist_getVert_right_le p k
  have htri : G.dist u w ≤ G.dist u (p.getVert k) + G.dist (p.getVert k) w :=
    hG.dist_triangle
  omega

/-- Rooted distance sum bound for any finite connected simple graph `G`: for every root `u : V`,
`2 * ∑ v, G.dist u v ≤ |V| * (|V| - 1)`. -/
theorem connected_two_mul_sum_dist_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) :
    2 * (∑ v : V, G.dist u v) ≤ Fintype.card V * (Fintype.card V - 1) := by
  classical
  have hne : Nonempty V := hG.nonempty
  let M : ℕ := Finset.univ.sup (G.dist u)
  obtain ⟨w, -, hw⟩ :=
    Finset.exists_mem_eq_sup (Finset.univ : Finset V) Finset.univ_nonempty (G.dist u)
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u w
  let g : Fin (M + 1) → V := fun k ↦ p.getVert k.val
  have hg : ∀ k : Fin (M + 1), G.dist u (g k) = k.val := fun k ↦
    dist_getVert_eq_of_length_eq_dist hG hp (by rw [hp, ← hw]; exact Nat.lt_succ_iff.mp k.isLt)
  have hginj : Function.Injective g := fun k₁ k₂ h ↦ Fin.ext <| by
    have hd := congrArg (G.dist u) h
    rwa [hg k₁, hg k₂] at hd
  let A : Finset V := Finset.univ.map ⟨g, hginj⟩
  have hAcard : A.card = M + 1 := by simp [A]
  have hAsub : A.card ≤ Fintype.card V := Finset.card_le_univ A
  have hsumA : ∑ v ∈ A, G.dist u v = ∑ k : Fin (M + 1), (k : ℕ) := by
    simp [A, hg]
  have hsumAc : ∑ v ∈ Aᶜ, G.dist u v ≤ Aᶜ.card * M :=
    Finset.sum_le_card_nsmul Aᶜ (G.dist u) M fun v _ ↦ by
      change G.dist u v ≤ M
      exact Finset.le_sup (Finset.mem_univ v)
  have hsplit : ∑ v ∈ A, G.dist u v + ∑ v ∈ Aᶜ, G.dist u v = ∑ v : V, G.dist u v :=
    Finset.sum_add_sum_compl A (G.dist u)
  have hcard : A.card + Aᶜ.card = Fintype.card V := Finset.card_add_card_compl A
  have hval := two_mul_sum_fin_val (M + 1)
  have hM1 : (M + 1) - 1 = M := rfl
  rw [hM1] at hval
  set d := Aᶜ.card
  have hn : Fintype.card V = M + 1 + d := by omega
  have hsub : M + 1 + d - 1 = M + d := by omega
  rw [hn, hsub]
  nlinarith

/-- Rooted distance sum bound for any finite tree `T`: for every root `u : V`,
`2 * ∑ v, T.dist u v ≤ |V| * (|V| - 1)`. -/
theorem isTree_two_mul_sum_dist_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u : V) :
    2 * (∑ v : V, T.dist u v) ≤ Fintype.card V * (Fintype.card V - 1) :=
  connected_two_mul_sum_dist_le hT.connected u

private lemma three_mul_sum_dist_le_of_card (n : ℕ) :
    ∀ {V : Type*} [Fintype V] (T : SimpleGraph V), T.IsTree → Fintype.card V = n →
      3 * (∑ u : V, ∑ v : V, T.dist u v) ≤ n * (n - 1) * (n + 1) := by
  induction n with
  | zero =>
    intro V _ T hT hcard
    have : Nonempty V := hT.connected.nonempty
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    omega
  | succ m ih =>
    intro V _ T hT hcard
    cases m with
    | zero =>
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hzero : ∀ u v : V, T.dist u v = 0 := fun u v ↦ by
        rw [Subsingleton.elim u v, dist_self]
      simp [hzero]
    | succ k =>
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      classical
      obtain ⟨x, hx⟩ := hT.exists_vert_degree_one_of_nontrivial
      let T' : SimpleGraph ({x}ᶜ : Set V) := T.induce ({x}ᶜ : Set V)
      have hT'conn : T'.Connected := hT.connected.induce_compl_singleton_of_degree_eq_one hx
      have hT'tree : T'.IsTree := ⟨hT'conn, hT.isAcyclic.induce {x}ᶜ⟩
      have hcard' : Fintype.card ({x}ᶜ : Set V) = k + 1 := by
        rw [Fintype.card_subtype]
        have hfilt : (Finset.univ.filter fun y : V ↦ y ∈ ({x}ᶜ : Set V)) = Finset.univ.erase x := by
          ext y
          simp [Finset.mem_erase]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]
        rfl
      have hih := ih T' hT'tree hcard'
      have hle : ∀ a b : ({x}ᶜ : Set V), T.dist a.1 b.1 ≤ T'.dist a b := fun a b ↦
        Hom.dist_le ⟨Subtype.val, fun h ↦ h⟩ (hT'conn a b)
      have hsubsum :
          ∑ a : ({x}ᶜ : Set V), ∑ b : ({x}ᶜ : Set V), T.dist a.1 b.1 ≤
            ∑ a : ({x}ᶜ : Set V), ∑ b : ({x}ᶜ : Set V), T'.dist a b :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hle a b
      have hsplit : ∀ g : V → ℕ, ∑ u : V, g u = g x + ∑ a : ({x}ᶜ : Set V), g a.1 := by
        intro g
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        congr 1
        refine Eq.symm (Finset.sum_bij (fun a _ ↦ a.1) (fun a _ ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ?_) (fun _ _ ↦ rfl))
        · exact Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩
        · exact ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩
      have hrow : ∑ v : V, T.dist x v = ∑ a : ({x}ᶜ : Set V), T.dist x a.1 := by
        rw [hsplit (T.dist x), dist_self, zero_add]
      have hdouble :
          ∑ u : V, ∑ v : V, T.dist u v =
            2 * (∑ v : V, T.dist x v) +
              ∑ a : ({x}ᶜ : Set V), ∑ b : ({x}ᶜ : Set V), T.dist a.1 b.1 := by
        rw [hsplit (fun u ↦ ∑ v : V, T.dist u v)]
        have hcol :
            ∑ a : ({x}ᶜ : Set V), ∑ v : V, T.dist a.1 v =
              (∑ a : ({x}ᶜ : Set V), T.dist x a.1) +
                ∑ a : ({x}ᶜ : Set V), ∑ b : ({x}ᶜ : Set V), T.dist a.1 b.1 := by
          simp_rw [hsplit (fun v ↦ T.dist _ v), Finset.sum_add_distrib, dist_comm]
        rw [hcol, ← hrow]
        ring
      have hroot := isTree_two_mul_sum_dist_le hT x
      rw [hcard] at hroot
      have hk1 : (k + 1) - 1 = k := rfl
      have hk2 : (k + 1 + 1) - 1 = k + 1 := rfl
      rw [hk1] at hih
      rw [hk2] at hroot ⊢
      nlinarith

/-- Wiener index upper bound for any finite tree `T`:
`3 * ∑ u, ∑ v, T.dist u v ≤ |V| * (|V| - 1) * (|V| + 1)`. -/
theorem isTree_three_mul_sum_dist_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    3 * (∑ u : V, ∑ v : V, T.dist u v) ≤
      Fintype.card V * (Fintype.card V - 1) * (Fintype.card V + 1) :=
  three_mul_sum_dist_le_of_card (Fintype.card V) T hT rfl

/-- Wiener index upper bound for any finite connected simple graph `G`:
`3 * ∑ u, ∑ v, G.dist u v ≤ |V| * (|V| - 1) * (|V| + 1)`. -/
theorem connected_three_mul_sum_dist_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    3 * (∑ u : V, ∑ v : V, G.dist u v) ≤
      Fintype.card V * (Fintype.card V - 1) * (Fintype.card V + 1) := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hle : ∑ u : V, ∑ v : V, G.dist u v ≤ ∑ u : V, ∑ v : V, T.dist u v :=
    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ (hT.connected u v).dist_anti hTG
  exact (Nat.mul_le_mul_left 3 hle).trans (isTree_three_mul_sum_dist_le hT)

/-- Extremal upper bound on the average shortest path length of any finite connected simple graph
`G` on `n ≥ 2` vertices: the average over all ordered pairs of distinct vertices is at most
`(n + 1) / 3` (achieved by `pathGraph n`). -/
theorem connected_avgDist_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (∑ u : V, ∑ v : V, (G.dist u v : ℝ)) /
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ≤
        ((Fintype.card V : ℝ) + 1) / 3 := by
  have hsum :
      ((3 * (∑ u : V, ∑ v : V, G.dist u v) : ℕ) : ℝ) ≤
        ((Fintype.card V * (Fintype.card V - 1) * (Fintype.card V + 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (connected_three_mul_sum_dist_le hG)
  push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card V)] at hsum
  have hn0 : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have hr : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  rw [div_le_div_iff₀ (mul_pos hn0 hn1) (by positivity)]
  linarith

end WienerUpperBound

end Papers.arxiv_2305_07978
