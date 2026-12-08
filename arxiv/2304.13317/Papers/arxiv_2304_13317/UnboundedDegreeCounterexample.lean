module

/-
Copyright (c) 2026 Lihi2204. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Source paper attribution (adapted work):
   This module concerns a conjecture of: Agelos Georgakopoulos, Alex Wendland, "A study of
   2-ended graphs via harmonic functions", arXiv:2304.13317 (v1),
   https://arxiv.org/abs/2304.13317v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: the conjecture and
   the notions it uses are taken from the paper; the counterexample and its proof are new, were
   found and formalized in Lean 4 with AI assistance (Claude), and are not part of the paper; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13317.RecurrentGraphs
public import Papers.arxiv_2304_13317.HarmonicExistence

import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith

/-!
# A counterexample of unbounded degree to the conjecture closing Section 3

At the end of Section 3 (`2-ended.tex:334-336`) Georgakopoulos and Wendland conjecture:

> Let `G` be a locally finite, recurrent graph which is quasi-isometric to `ℝ`. Let `h` be a
> harmonic function on `G`, and suppose that for some finite cut `E(X, Y)` separating the two ends
> of `G` we have `∂h(X, Y) = 0`. Then `h` is either constant or grows exponentially, i.e. there is
> a constant `c > 1` and a sequence of vertices `(v_n)` such that
> `|h(v_n) - h(v_0)| > c ^ d(v_n, v_0)`.

This module shows that the statement fails for graphs of unbounded degree, with all notions taken
from this package (`SimpleGraph.IsHarmonic`, `ohmDual`, `cutFlow`, `IsFiniteCut`,
`SimpleGraph.GraphEnd.LivesIn`, `IsRecurrent`, `Metric.IsQuasiIsometric`).

"Grows exponentially" is read as `GrowsExponentially`: some `c > 1` and some injective sequence
`v` with `|h (v n) - h (v 0)| > c ^ d(v n, v 0)` for all `n ≥ 1` (the inequality cannot hold at
`n = 0`, and without injectivity a repeated vertex would trivialize it). The counterexample also
satisfies the reading-independent statement `finite_exceed`: for every `c > 1` and every base
vertex `w`, only finitely many `v` satisfy `|h v - h w| > c ^ d(v, w)`.

## Construction

Two rails of clusters `V_{n,i}` (`n ∈ ℤ`, `i ∈ Bool`) of size `m_{|n|} = ⌊√|n|⌋ + 1`, with the
complete bipartite graph between consecutive clusters of a rail and a perfect matching between
`V_{n,0}` and `V_{n,1}`. The function is `h = ± a_{|n|}` (sign by rail), where `a_0 = 1`,
`m_1 (a_1 - a_0) = a_0` and `m_{j+2} (a_{j+2} - a_{j+1}) = 2 a_{j+1} + m_j (a_{j+1} - a_j)`.
The cut between levels `≤ 0` and `≥ 1` is finite and the rail swap makes the flux vanish. Since
`m_j → ∞`, `a` grows subexponentially. Recurrence is proved through the package's
`isRecurrent_iff_effectiveConductanceInf_eq_zero` (test functions built from the harmonic series,
using `m_j m_{j+1} ≤ 4 (j + 1)`), and the level map is a quasi-isometry to `ℝ`. The degrees are
unbounded (`GW_unbounded_degree`).

The question remains open for graphs of bounded degree.

## Main declarations

- `UnboundedDegree.georgakopoulos_wendland_conjecture_false`: the counterexample, bundled.
- `UnboundedDegree.GrowsExponentially`: the reading of "grows exponentially" used above.
-/

public section

open SimpleGraph Finset

namespace Papers.arxiv_2304_13317

namespace UnboundedDegree

/-! ### The cluster sizes and the sequence `a` -/

/-- Cluster size at level `j = |n|`. -/
def mm (j : ℕ) : ℕ := Nat.sqrt j + 1

lemma mm_pos (j : ℕ) : 0 < mm j := Nat.succ_pos _

lemma mm_mono : Monotone mm := fun _ _ h ↦ Nat.succ_le_succ (Nat.sqrt_le_sqrt h)

lemma mm_posR (j : ℕ) : (0 : ℝ) < mm j := by exact_mod_cast mm_pos j

/-- The profile of the harmonic function. -/
noncomputable def a : ℕ → ℝ
  | 0 => 1
  | 1 => 1 + 1 / mm 1
  | (j + 2) => a (j + 1) + (2 * a (j + 1) + mm j * (a (j + 1) - a j)) / mm (j + 2)

lemma a_zero : a 0 = 1 := by rw [a]
lemma a_one : a 1 = 1 + 1 / mm 1 := by rw [a]
lemma a_succ_succ (j : ℕ) :
    a (j + 2) = a (j + 1) + (2 * a (j + 1) + mm j * (a (j + 1) - a j)) / mm (j + 2) := by rw [a]

lemma a_rec0 : (mm 1 : ℝ) * (a 1 - a 0) = a 0 := by
  rw [a_one, a_zero]; field_simp [(mm_posR 1).ne']; ring

lemma a_rec (j : ℕ) :
    (mm (j + 2) : ℝ) * (a (j + 2) - a (j + 1)) = 2 * a (j + 1) + mm j * (a (j + 1) - a j) := by
  rw [a_succ_succ]; field_simp [(mm_posR (j + 2)).ne']; ring

lemma a_pos_incr : ∀ j : ℕ, 0 < a j ∧ 0 < a (j + 1) - a j
  | 0 => by
    refine ⟨by rw [a_zero]; norm_num, ?_⟩
    rw [a_one, a_zero]; have := mm_posR 1; simp only [add_sub_cancel_left]; positivity
  | (j + 1) => by
    obtain ⟨h1, h2⟩ := a_pos_incr j
    have h3 : 0 < a (j + 1) := by linarith
    refine ⟨h3, ?_⟩
    have hm := mm_posR (j + 2); have hm' := mm_posR j
    have := a_rec j
    have hpos : 0 < (mm (j + 2) : ℝ) * (a (j + 2) - a (j + 1)) := by
      rw [this]; positivity
    exact (pos_iff_pos_of_mul_pos hpos).mp hm

lemma a_pos (j : ℕ) : 0 < a j := (a_pos_incr j).1
lemma a_lt_succ (j : ℕ) : a j < a (j + 1) := by linarith [(a_pos_incr j).2]
lemma a_mono : Monotone a := monotone_nat_of_le_succ fun j ↦ (a_lt_succ j).le

/-- The harmonicity identity at level `n ∈ ℤ`. -/
lemma harm_core (n : ℤ) :
    (mm (n + 1).natAbs : ℝ) * (a (n + 1).natAbs - a n.natAbs) +
      mm (n - 1).natAbs * (a (n - 1).natAbs - a n.natAbs) = 2 * a n.natAbs := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, n.natAbs = j + 1 := ⟨n.natAbs - 1, by omega⟩
    have h1 : (n + 1).natAbs = j := by omega
    have h2 : (n - 1).natAbs = j + 2 := by omega
    rw [hj, h1, h2]; linarith [a_rec j]
  · have h1 : ((0 : ℤ) + 1).natAbs = 1 := rfl
    have h2 : ((0 : ℤ) - 1).natAbs = 1 := rfl
    rw [h1, h2]; simp only [Int.natAbs_zero]; linarith [a_rec0]
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, n.natAbs = j + 1 := ⟨n.natAbs - 1, by omega⟩
    have h1 : (n + 1).natAbs = j + 2 := by omega
    have h2 : (n - 1).natAbs = j := by omega
    rw [hj, h1, h2]; linarith [a_rec j]

/-! ### The graph -/

/-- Vertices: level `n ∈ ℤ`, rail `i ∈ Bool`, index in the cluster. -/
abbrev Vtx := Σ n : ℤ, Bool × Fin (mm n.natAbs)

/-- The counterexample graph. -/
def GW : SimpleGraph Vtx where
  Adj u v := (u.2.1 = v.2.1 ∧ (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1)) ∨
    (u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ (u.2.2 : ℕ) = (v.2.2 : ℕ))
  symm := ⟨by
    rintro u v (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm, h3.symm⟩⟩
  loopless := ⟨by
    rintro u (⟨_, h | h⟩ | ⟨_, h, _⟩)
    · omega
    · omega
    · exact h rfl⟩

lemma adj_mk (n : ℤ) (i : Bool) (k : Fin (mm n.natAbs)) (n' : ℤ) (i' : Bool)
    (k' : Fin (mm n'.natAbs)) : GW.Adj ⟨n, i, k⟩ ⟨n', i', k'⟩ ↔
      (i = i' ∧ (n' = n + 1 ∨ n = n' + 1)) ∨ (n = n' ∧ i ≠ i' ∧ (k : ℕ) = (k' : ℕ)) := Iff.rfl

lemma adj_iff (u v : Vtx) : GW.Adj u v ↔ (u.2.1 = v.2.1 ∧ (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1)) ∨
    (u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ (u.2.2 : ℕ) = (v.2.2 : ℕ)) := Iff.rfl

lemma sig_cast {m n' : ℤ} (h : m = n') (i : Bool) (k' : Fin (mm n'.natAbs)) :
    ∃ j : Fin (mm m.natAbs), (⟨m, i, j⟩ : Vtx) = ⟨n', i, k'⟩ := by
  subst h; exact ⟨k', rfl⟩

/-- Embedding of a cluster. -/
def clu (m : ℤ) (i : Bool) : Fin (mm m.natAbs) ↪ Vtx :=
  ⟨fun j ↦ ⟨m, i, j⟩, fun j j' h ↦ by
    have := eq_of_heq (Sigma.mk.inj h).2
    exact (Prod.mk.inj this).2⟩

/-- Explicit neighbourhoods. -/
def nbr (v : Vtx) : Finset Vtx :=
  (Finset.univ.map (clu (v.1 + 1) v.2.1) ∪ Finset.univ.map (clu (v.1 - 1) v.2.1)) ∪
    {⟨v.1, !v.2.1, v.2.2⟩}

lemma mem_map_clu (m : ℤ) (i : Bool) (x : Vtx) :
    x ∈ Finset.univ.map (clu m i) ↔ ∃ j : Fin (mm m.natAbs), (⟨m, i, j⟩ : Vtx) = x := by
  rw [Finset.mem_map]; simp only [mem_univ, true_and]; rfl

lemma mem_nbr (v w : Vtx) : w ∈ nbr v ↔ GW.Adj v w := by
  obtain ⟨n, i, k⟩ := v
  obtain ⟨n', i', k'⟩ := w
  rw [adj_mk, nbr, mem_union, mem_union, mem_map_clu, mem_map_clu, mem_singleton]
  constructor
  · rintro ((⟨j, h⟩ | ⟨j, h⟩) | h)
    · cases h; exact Or.inl ⟨rfl, Or.inl rfl⟩
    · have h1 : n - 1 = n' := congrArg Sigma.fst h
      subst h1; cases h; exact Or.inl ⟨rfl, Or.inr (by ring)⟩
    · cases h; exact Or.inr ⟨rfl, by simp, rfl⟩
  · rintro (⟨hi, hn | hn⟩ | ⟨hn, hi, hk⟩)
    · subst hi; subst hn
      exact Or.inl (Or.inl ⟨k', rfl⟩)
    · subst hi
      have hn' : n = n' + 1 := hn
      exact Or.inl (Or.inr (sig_cast (show n - 1 = n' by omega) i k'))
    · subst hn
      have hi' : i' = !i := by cases i <;> cases i' <;> simp_all
      subst hi'
      have : k' = k := Fin.ext hk.symm
      subst this; exact Or.inr rfl

instance : GW.LocallyFinite := fun v ↦
  Fintype.ofFinset (nbr v) fun w ↦ by rw [mem_nbr]; rfl

lemma neighborFinset_eq (v : Vtx) : GW.neighborFinset v = nbr v := by
  ext w; rw [mem_neighborFinset, mem_nbr]

lemma sum_nbr (v : Vtx) (g : Vtx → ℝ) :
    ∑ y ∈ nbr v, g y = ∑ j, g ⟨v.1 + 1, v.2.1, j⟩ + ∑ j, g ⟨v.1 - 1, v.2.1, j⟩ +
      g ⟨v.1, !v.2.1, v.2.2⟩ := by
  rw [nbr, sum_union, sum_union, sum_map, sum_map, sum_singleton]
  · rfl
  · rw [Finset.disjoint_left]
    intro x hx hy
    rw [mem_map_clu] at hx hy
    obtain ⟨j, rfl⟩ := hx
    obtain ⟨j', h⟩ := hy
    have : v.1 - 1 = v.1 + 1 := congrArg Sigma.fst h
    omega
  · rw [Finset.disjoint_left]
    intro x hx hy
    rw [mem_union, mem_map_clu, mem_map_clu] at hx
    rw [mem_singleton] at hy
    subst hy
    rcases hx with ⟨j, h⟩ | ⟨j, h⟩
    · have : v.1 + 1 = v.1 := congrArg Sigma.fst h
      omega
    · have : v.1 - 1 = v.1 := congrArg Sigma.fst h
      omega

/-! ### The harmonic function -/

/-- Sign of a rail. -/
def sg (i : Bool) : ℝ := if i then -1 else 1

lemma sg_not (i : Bool) : sg (!i) = - sg i := by cases i <;> simp [sg]

/-- The harmonic function: `+a_{|n|}` on rail `false`, `-a_{|n|}` on rail `true`. -/
noncomputable def h (v : Vtx) : ℝ := sg v.2.1 * a v.1.natAbs

theorem h_isHarmonic : GW.IsHarmonic h := by
  intro v
  rw [neighborFinset_eq, ← sub_eq_zero]
  have hdeg : (GW.degree v : ℝ) * h v = ∑ y ∈ nbr v, h v := by
    rw [sum_const, nsmul_eq_mul, ← neighborFinset_eq, card_neighborFinset_eq_degree]
  rw [hdeg, ← sum_sub_distrib, sum_nbr]
  obtain ⟨n, i, k⟩ := v
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sg_not]
  have := harm_core n
  have e : (mm (n + 1).natAbs : ℝ) * (sg i * a n.natAbs - sg i * a (n + 1).natAbs) +
      mm (n - 1).natAbs * (sg i * a n.natAbs - sg i * a (n - 1).natAbs) +
      (sg i * a n.natAbs - -sg i * a n.natAbs) =
      sg i * (2 * a n.natAbs - ((mm (n + 1).natAbs : ℝ) * (a (n + 1).natAbs - a n.natAbs) +
      mm (n - 1).natAbs * (a (n - 1).natAbs - a n.natAbs))) := by ring
  rw [e, this]; ring

/-- Base vertices. -/
def v0 (i : Bool) : Vtx := ⟨0, i, ⟨0, mm_pos _⟩⟩

theorem h_nonconstant : h (v0 false) ≠ h (v0 true) := by
  simp [h, v0, sg, a_zero]; norm_num


/-! ### Walks, connectedness, distances -/

local instance : Nonempty Vtx := ⟨v0 false⟩

lemma adj_lev {u v : Vtx} (hadj : GW.Adj u v) : (u.1 - v.1).natAbs ≤ 1 := by
  rcases hadj with ⟨_, h | h⟩ | ⟨h, _, _⟩ <;> omega

lemma walk_lev : ∀ {u v : Vtx} (p : GW.Walk u v), (u.1 - v.1).natAbs ≤ p.length
  | _, _, .nil => by simp
  | _, _, .cons hadj p => by
    have h1 := adj_lev hadj
    have h2 := walk_lev p
    simp only [Walk.length_cons]; omega

lemma walk_up : ∀ (d : ℕ) (n n' : ℤ) (_ : n' = n + (d + 1)) (i : Bool) (k : Fin (mm n.natAbs))
    (k' : Fin (mm n'.natAbs)), ∃ p : GW.Walk ⟨n, i, k⟩ ⟨n', i, k'⟩, p.length = d + 1
  | 0, n, n', hd, i, k, k' => by
    have hadj : GW.Adj ⟨n, i, k⟩ ⟨n', i, k'⟩ :=
      (adj_mk _ _ _ _ _ _).2 (Or.inl ⟨rfl, Or.inl (by omega)⟩)
    exact ⟨Walk.cons hadj Walk.nil, rfl⟩
  | (d + 1), n, n', hd, i, k, k' => by
    have hadj : GW.Adj ⟨n, i, k⟩ ⟨n + 1, i, ⟨0, mm_pos _⟩⟩ :=
      (adj_mk _ _ _ _ _ _).2 (Or.inl ⟨rfl, Or.inl rfl⟩)
    obtain ⟨p, hp⟩ := walk_up d (n + 1) n' (by push_cast at hd ⊢; omega) i ⟨0, mm_pos _⟩ k'
    exact ⟨Walk.cons hadj p, by simp [hp]⟩

lemma walk_rail (n n' : ℤ) (i : Bool) (k : Fin (mm n.natAbs)) (k' : Fin (mm n'.natAbs)) :
    ∃ p : GW.Walk ⟨n, i, k⟩ ⟨n', i, k'⟩, p.length ≤ (n - n').natAbs + 2 := by
  rcases lt_trichotomy n n' with hlt | rfl | hgt
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, n' = n + (d + 1) := ⟨(n' - n - 1).toNat, by omega⟩
    obtain ⟨p, hp⟩ := walk_up d n n' hd i k k'
    exact ⟨p, by omega⟩
  · have h1 : GW.Adj ⟨n, i, k⟩ ⟨n + 1, i, ⟨0, mm_pos _⟩⟩ :=
      (adj_mk _ _ _ _ _ _).2 (Or.inl ⟨rfl, Or.inl rfl⟩)
    have h2 : GW.Adj ⟨n + 1, i, ⟨0, mm_pos _⟩⟩ ⟨n, i, k'⟩ :=
      (adj_mk _ _ _ _ _ _).2 (Or.inl ⟨rfl, Or.inr rfl⟩)
    exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil), by simp⟩
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, n = n' + (d + 1) := ⟨(n - n' - 1).toNat, by omega⟩
    obtain ⟨p, hp⟩ := walk_up d n' n hd i k' k
    exact ⟨p.reverse, by rw [Walk.length_reverse]; omega⟩

lemma walk_any (u v : Vtx) : ∃ p : GW.Walk u v, p.length ≤ (u.1 - v.1).natAbs + 3 := by
  obtain ⟨n, i, k⟩ := u
  obtain ⟨n', i', k'⟩ := v
  by_cases hi : i = i'
  · subst hi
    obtain ⟨p, hp⟩ := walk_rail n n' i k k'
    exact ⟨p, by
      have : (n - n').natAbs = ((⟨n, i, k⟩ : Vtx).1 - (⟨n', i, k'⟩ : Vtx).1).natAbs := rfl
      omega⟩
  · obtain ⟨p, hp⟩ := walk_rail n n' i k k'
    have hadj : GW.Adj ⟨n', i, k'⟩ ⟨n', i', k'⟩ := (adj_mk _ _ _ _ _ _).2 (Or.inr ⟨rfl, hi, rfl⟩)
    refine ⟨p.append (Walk.cons hadj Walk.nil), ?_⟩
    have : (n - n').natAbs = ((⟨n, i, k⟩ : Vtx).1 - (⟨n', i', k'⟩ : Vtx).1).natAbs := rfl
    rw [Walk.length_append]; simp only [Walk.length_cons, Walk.length_nil]; omega

theorem GW_connected : GW.Connected := ⟨fun u v ↦ ⟨(walk_any u v).choose⟩⟩

instance : Fact GW.Connected := ⟨GW_connected⟩

lemma dist_le_lev (u v : Vtx) : GW.dist u v ≤ (u.1 - v.1).natAbs + 3 := by
  obtain ⟨p, hp⟩ := walk_any u v
  exact (dist_le p).trans hp

lemma lev_le_dist (u v : Vtx) : (u.1 - v.1).natAbs ≤ GW.dist u v := by
  obtain ⟨p, hp⟩ := GW_connected.exists_walk_length_eq_dist u v
  exact hp ▸ walk_lev p

lemma finite_level (N : ℕ) : {v : Vtx | v.1.natAbs ≤ N}.Finite := by
  let g : Vtx → ℤ × Bool × ℕ := fun v ↦ (v.1, v.2.1, (v.2.2 : ℕ))
  have hg : Function.Injective g := by
    rintro ⟨n, i, k⟩ ⟨n', i', k'⟩ hh
    simp only [g, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl, hk⟩ := hh
    have : k = k' := Fin.ext hk
    subst this; rfl
  have hT : ((Set.Icc (-(N : ℤ)) N) ×ˢ ((Set.univ : Set Bool) ×ˢ (Set.Iio (mm N)))).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_univ.prod (Set.finite_Iio _))
  refine (hT.preimage hg.injOn).subset ?_
  rintro ⟨n, i, k⟩ hv
  have hv' : n.natAbs ≤ N := hv
  refine ⟨⟨show -(N : ℤ) ≤ n by omega, show n ≤ (N : ℤ) by omega⟩, Set.mem_univ _, ?_⟩
  exact lt_of_lt_of_le k.2 (mm_mono hv')

/-! ### Sub-exponential growth -/

lemma mm_unbounded (M : ℕ) : ∃ N, ∀ j, N ≤ j → M ≤ mm j :=
  ⟨M * M, fun j hj ↦ by
    have := Nat.sqrt_le_sqrt hj
    rw [Nat.sqrt_eq] at this
    unfold mm; omega⟩

lemma a_le_exp (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ j, a j ≤ K * (1 + ε) ^ j := by
  obtain ⟨N, hN⟩ := mm_unbounded ⌈2 * (1 + ε) / ε ^ 2⌉₊
  have hmm : ∀ j, N ≤ j → 2 * (1 + ε) ≤ ε ^ 2 * mm j := by
    intro j hj
    have h1 : (2 * (1 + ε) / ε ^ 2 : ℝ) ≤ mm j :=
      (Nat.le_ceil _).trans (by exact_mod_cast hN j hj)
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  set K : ℝ := a N + (a (N + 1) - a N) / ε with hK
  have hd0 : 0 < a (N + 1) - a N := (a_pos_incr N).2
  have hKpos : 0 < K := by have := a_pos N; positivity
  have hq1 : (1 : ℝ) ≤ 1 + ε := by linarith
  have key : ∀ t : ℕ, a (N + t) ≤ K * (1 + ε) ^ (N + t) ∧
      a (N + t + 1) - a (N + t) ≤ K * ε * (1 + ε) ^ (N + t) := by
    intro t
    induction t with
    | zero =>
      have hqN : (1 : ℝ) ≤ (1 + ε) ^ N := one_le_pow₀ hq1
      have h1 : a N ≤ K := by
        have : 0 ≤ (a (N + 1) - a N) / ε := by positivity
        linarith
      have h2 : a (N + 1) - a N ≤ K * ε := by
        have : K * ε = a N * ε + (a (N + 1) - a N) := by rw [hK]; field_simp
        have := a_pos N
        nlinarith
      refine ⟨?_, ?_⟩
      · calc a (N + 0) = a N := rfl
          _ ≤ K * 1 := by linarith
          _ ≤ K * (1 + ε) ^ (N + 0) := by
            apply mul_le_mul_of_nonneg_left hqN hKpos.le
      · calc a (N + 0 + 1) - a (N + 0) = a (N + 1) - a N := rfl
          _ ≤ K * ε * 1 := by linarith
          _ ≤ K * ε * (1 + ε) ^ (N + 0) := by
            apply mul_le_mul_of_nonneg_left hqN (by positivity)
    | succ t ih =>
      obtain ⟨ih1, ih2⟩ := ih
      set Q : ℝ := (1 + ε) ^ (N + t) with hQ
      have hQpos : 0 < Q := by positivity
      have hQs : (1 + ε) ^ (N + (t + 1)) = Q * (1 + ε) := by
        rw [hQ, ← add_assoc, pow_succ]
      have e1 : a (N + (t + 1)) ≤ K * (Q * (1 + ε)) := by
        have : a (N + (t + 1)) = a (N + t) + (a (N + t + 1) - a (N + t)) := by
          rw [← add_assoc]; ring
        rw [this]; nlinarith
      refine ⟨by rw [hQs]; exact e1, ?_⟩
      rw [hQs]
      have hrec := a_rec (N + t)
      have hM2 : 2 * (1 + ε) ≤ ε ^ 2 * mm (N + t + 2) := hmm _ (by omega)
      have hM0 : (mm (N + t) : ℝ) ≤ mm (N + t + 2) := by exact_mod_cast mm_mono (by omega)
      have hm2 := mm_posR (N + t + 2)
      have hm0 := mm_posR (N + t)
      have e1' : a (N + t + 1) ≤ K * (Q * (1 + ε)) := e1
      have hd : 0 < a (N + t + 1) - a (N + t) := (a_pos_incr (N + t)).2
      -- mm(N+t+2) * d' = 2 a + mm(N+t) d ≤ mm(N+t+2) * K ε Q (1+ε)
      have hle : (mm (N + t + 2) : ℝ) * (a (N + t + 2) - a (N + t + 1)) ≤
          mm (N + t + 2) * (K * ε * (Q * (1 + ε))) := by
        rw [hrec]
        have s1 : 2 * a (N + t + 1) ≤ 2 * (K * (Q * (1 + ε))) := by linarith
        have s2 : (mm (N + t) : ℝ) * (a (N + t + 1) - a (N + t)) ≤ mm (N + t) * (K * ε * Q) :=
          mul_le_mul_of_nonneg_left ih2 hm0.le
        have s3 : 2 * (K * (Q * (1 + ε))) + mm (N + t) * (K * ε * Q) ≤
            mm (N + t + 2) * (K * ε * (Q * (1 + ε))) := by
          have hKQ : 0 < K * Q := by positivity
          have core : 2 * (1 + ε) + mm (N + t) * ε ≤ mm (N + t + 2) * (ε * (1 + ε)) := by
            nlinarith
          nlinarith [mul_le_mul_of_nonneg_left core hKQ.le]
        linarith
      exact le_of_mul_le_mul_left hle hm2
  refine ⟨K, hKpos, fun j ↦ ?_⟩
  rcases le_or_gt N j with hj | hj
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact (key t).1
  · have hNK : a N ≤ K := by
      have : 0 ≤ (a (N + 1) - a N) / ε := by positivity
      linarith
    calc a j ≤ a N := a_mono hj.le
      _ ≤ K * 1 := by linarith
      _ ≤ K * (1 + ε) ^ j := mul_le_mul_of_nonneg_left (one_le_pow₀ hq1) hKpos.le


lemma abs_h (v : Vtx) : |h v| = a v.1.natAbs := by
  obtain ⟨n, i, k⟩ := v
  have := a_pos n.natAbs
  cases i <;> simp [h, sg, abs_of_pos this]

/-- For every `c > 1` and every base vertex `w`, only finitely many vertices `v` satisfy
`|h v - h w| > c ^ d(v, w)`. -/
theorem finite_exceed (c : ℝ) (hc : 1 < c) (w : Vtx) :
    {v : Vtx | c ^ GW.dist v w < |h v - h w|}.Finite := by
  set q : ℝ := Real.sqrt c with hq
  have hq1 : 1 < q := by rw [hq, Real.lt_sqrt (by norm_num)]; simpa using hc
  have hqq : q ^ 2 = c := Real.sq_sqrt (by linarith)
  obtain ⟨K, hKpos, hK⟩ := a_le_exp (q - 1) (by linarith)
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (2 * K) hq1
  set j0 := w.1.natAbs with hj0
  refine (finite_level (2 * j0 + M)).subset fun v hv ↦ ?_
  by_contra hnot
  have hj : 2 * j0 + M < v.1.natAbs := not_le.mp hnot
  set j := v.1.natAbs with hjdef
  have hv' : c ^ GW.dist v w < |h v - h w| := hv
  have h1 : |h v - h w| ≤ 2 * (K * q ^ j) := by
    have hK' : a j ≤ K * q ^ j := by simpa using hK j
    calc |h v - h w| ≤ |h v| + |h w| := abs_sub _ _
      _ = a j + a j0 := by rw [abs_h, abs_h]
      _ ≤ a j + a j := by have := a_mono (show j0 ≤ j by omega); linarith
      _ ≤ 2 * (K * q ^ j) := by linarith
  have h2 : j - j0 ≤ GW.dist v w := le_trans (by omega) (lev_le_dist v w)
  have h3 : c ^ (j - j0) ≤ c ^ GW.dist v w := pow_le_pow_right₀ hc.le h2
  have h4 : c ^ (j - j0) = q ^ j * q ^ (j - 2 * j0) := by
    rw [← hqq, ← pow_mul, ← pow_add]; congr 1; omega
  have h5 : q ^ M ≤ q ^ (j - 2 * j0) := pow_le_pow_right₀ hq1.le (by omega)
  have hqj : 0 < q ^ j := by positivity
  have : 2 * (K * q ^ j) < c ^ GW.dist v w := by
    calc 2 * (K * q ^ j) = q ^ j * (2 * K) := by ring
      _ < q ^ j * q ^ M := by gcongr
      _ ≤ q ^ j * q ^ (j - 2 * j0) := by gcongr
      _ = c ^ (j - j0) := h4.symm
      _ ≤ _ := h3
  linarith

/-- "Grows exponentially" in the sense of the conjecture: there are `c > 1` and a sequence of
(pairwise distinct) vertices `v_n` with `|h(v_n) - h(v_0)| > c ^ d(v_n, v_0)` for all `n ≥ 1`.
(For `n = 0` the inequality reads `0 > 1`, and without distinctness a single vertex repeated would
do, so this is the weakest sensible reading; refuting it refutes every stronger one.) -/
def GrowsExponentially {V : Type*} (G : SimpleGraph V) (f : V → ℝ) : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∃ v : ℕ → V, Function.Injective v ∧
    ∀ n, 1 ≤ n → c ^ G.dist (v n) (v 0) < |f (v n) - f (v 0)|

theorem h_not_growsExponentially : ¬ GrowsExponentially GW h := by
  rintro ⟨c, hc, v, hinj, hv⟩
  have hfin := finite_exceed c hc (v 0)
  have hinf : (Set.Ici 1 : Set ℕ).Infinite := Set.Ici_infinite 1
  exact (Set.infinite_of_injOn_mapsTo (hinj.injOn) (fun n hn ↦ hv n hn) hinf) hfin

/-! ### The cut, the two ends, zero flux -/

/-- Lower side of the cut. -/
def X : Set Vtx := {v | v.1 ≤ 0}
/-- Upper side of the cut. -/
def Y : Set Vtx := {v | 1 ≤ v.1}

theorem isFiniteCut_XY : IsFiniteCut GW X Y := by
  refine ⟨⟨?_, ?_, rfl⟩, ?_⟩
  · ext v; simp only [X, Y, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
  · rw [Set.disjoint_left]; intro v hv hv'
    simp only [X, Y, Set.mem_ofPred_eq] at hv hv'; omega
  · have hL := finite_level 1
    have hS : ((fun p : Vtx × Vtx ↦ s(p.1, p.2)) ''
        ({v : Vtx | v.1.natAbs ≤ 1} ×ˢ {v : Vtx | v.1.natAbs ≤ 1})).Finite :=
      (hL.prod hL).image _
    refine (hS.preimage Subtype.val_injective.injOn).subset ?_
    rintro e ⟨u, hu, v, hv, he⟩
    have hadj : GW.Adj u v := by
      have := e.2; rw [he] at this; exact this
    have h1 := adj_lev hadj
    simp only [X, Y, Set.mem_ofPred_eq] at hu hv
    refine ⟨(u, v), ⟨?_, ?_⟩, he.symm⟩
    · change u.1.natAbs ≤ 1; omega
    · change v.1.natAbs ≤ 1; omega

/-- The rail swap. -/
def swap (v : Vtx) : Vtx := ⟨v.1, !v.2.1, v.2.2⟩

lemma swap_swap (v : Vtx) : swap (swap v) = v := by
  obtain ⟨n, i, k⟩ := v; simp [swap]

lemma swap_adj {u v : Vtx} (hadj : GW.Adj u v) : GW.Adj (swap u) (swap v) := by
  obtain ⟨n, i, k⟩ := u
  obtain ⟨n', i', k'⟩ := v
  rw [adj_mk] at hadj
  change GW.Adj ⟨n, !i, k⟩ ⟨n', !i', k'⟩
  rw [adj_mk]
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨by rw [h1], h2⟩
  · exact Or.inr ⟨h1, by simpa using h2, h3⟩

lemma h_swap (v : Vtx) : h (swap v) = - h v := by
  simp [h, swap, sg_not]

/-- The rail swap on darts. -/
def dswap (d : GW.Dart) : GW.Dart := ⟨(swap d.fst, swap d.snd), swap_adj d.adj⟩

lemma dswap_invol : Function.Involutive dswap := fun _ ↦
  Dart.ext _ _ (Prod.ext (swap_swap _) (swap_swap _))

/-- Zero net flow of `∂h` through the finite cut `(X, Y)`. -/
theorem cutFlow_h_eq_zero : cutFlow GW (ohmDual GW h) X Y = 0 := by
  classical
  rw [cutFlow_def]
  set F : GW.Dart → ℝ := fun d ↦ if d.fst ∈ X ∧ d.snd ∈ Y then ohmDual GW h d else 0 with hF
  have hFs : ∀ d, F (dswap d) = - F d := by
    intro d
    have e1 : (dswap d).fst ∈ X ↔ d.fst ∈ X := Iff.rfl
    have e2 : (dswap d).snd ∈ Y ↔ d.snd ∈ Y := Iff.rfl
    simp only [hF, e1, e2]
    split_ifs
    · have : ohmDual GW h (dswap d) = h (swap d.fst) - h (swap d.snd) := rfl
      rw [this, h_swap, h_swap, ohmDual_apply]; ring
    · simp
  have e := finsum_comp_equiv (dswap_invol.toPerm dswap) (f := F)
  have e' : ∑ᶠ d, F (dswap d) = - ∑ᶠ d, F d := by
    rw [← finsum_neg_distrib]; exact finsum_congr hFs
  have e'' : ∑ᶠ d, F (dswap d) = ∑ᶠ d, F d := e
  linarith

/-- The downward ray. -/
def rayM : GW.Ray := ⟨fun t ↦ ⟨-(t : ℤ), false, ⟨0, mm_pos _⟩⟩, by
  refine ⟨fun s t hst ↦ ?_, fun t ↦ ?_⟩
  · have : -(s : ℤ) = -(t : ℤ) := congrArg Sigma.fst hst
    omega
  · exact (adj_mk _ _ _ _ _ _).2 (Or.inl ⟨rfl, Or.inr (by push_cast; ring)⟩)⟩

/-- The upward ray. -/
def rayP : GW.Ray := ⟨fun t ↦ ⟨(t : ℤ) + 1, false, ⟨0, mm_pos _⟩⟩, by
  refine ⟨fun s t hst ↦ ?_, fun t ↦ ?_⟩
  · have : (s : ℤ) + 1 = (t : ℤ) + 1 := congrArg Sigma.fst hst
    omega
  · exact (adj_mk _ _ _ _ _ _).2 (Or.inl ⟨rfl, Or.inl (by push_cast; ring)⟩)⟩

theorem livesIn_rayM : GraphEnd.LivesIn rayM.toEnd X := by
  rcases isFiniteCut_XY.livesIn_or_livesIn rayM.toEnd with hX | hY
  · exact hX
  · obtain ⟨N, hN⟩ := hY rayM rfl
    have : (1 : ℤ) ≤ -(N : ℤ) := hN N le_rfl
    omega

theorem livesIn_rayP : GraphEnd.LivesIn rayP.toEnd Y := by
  rcases isFiniteCut_XY.livesIn_or_livesIn rayP.toEnd with hX | hY
  · obtain ⟨N, hN⟩ := hX rayP rfl
    have : (N : ℤ) + 1 ≤ 0 := hN N le_rfl
    omega
  · exact hY

theorem ends_ne : rayM.toEnd ≠ rayP.toEnd := fun heq ↦
  isFiniteCut_XY.not_livesIn_and_livesIn rayP.toEnd ⟨heq ▸ livesIn_rayM, livesIn_rayP⟩

/-! ### Quasi-isometry with `ℝ` -/

theorem GW_quasiIsometric_real : Metric.IsQuasiIsometric GW.WithGraphDist ℝ := by
  refine ⟨1, 3, fun x ↦ (x.toVert.1 : ℝ), ⟨le_rfl, by norm_num, fun x x' ↦ ?_⟩, fun y ↦ ?_⟩
  · rw [dist_withGraphDist, realDist_def, Real.dist_eq]
    have e : |((x.toVert.1 : ℤ) : ℝ) - (x'.toVert.1 : ℤ)| =
        (((x.toVert.1 - x'.toVert.1).natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs]; push_cast; rfl
    rw [e]
    have h1 : ((GW.dist x.toVert x'.toVert : ℕ) : ℝ) ≤
        (((x.toVert.1 - x'.toVert.1).natAbs + 3 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (dist_le_lev _ _)
    have h2 : (((x.toVert.1 - x'.toVert.1).natAbs : ℕ) : ℝ) ≤ (GW.dist x.toVert x'.toVert : ℕ) :=
      Nat.cast_le.mpr (lev_le_dist _ _)
    push_cast at h1
    constructor <;> linarith
  · refine ⟨.ofVert ⟨⌊y⌋, false, ⟨0, mm_pos _⟩⟩, ?_⟩
    rw [Real.dist_eq, abs_le]
    have h1 := Int.floor_le y
    have h2 := Int.lt_floor_add_one y
    constructor <;> linarith


/-- The degrees are unbounded . -/
theorem GW_unbounded_degree : ∀ D : ℕ, ∃ v : Vtx, D < GW.degree v := by
  intro D
  obtain ⟨N, hN⟩ := mm_unbounded (D + 1)
  refine ⟨⟨(N : ℤ), false, ⟨0, mm_pos _⟩⟩, ?_⟩
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq]
  have hsub : Finset.univ.map (clu ((N : ℤ) + 1) false) ⊆
      nbr ⟨(N : ℤ), false, ⟨0, mm_pos _⟩⟩ := by
    intro x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard
  have := hN ((N : ℤ) + 1).natAbs (by omega)
  omega

/-! ### Recurrence (test functions of small Dirichlet energy) -/

/-- Harmonic numbers. -/
noncomputable def H (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, 1 / ((i : ℝ) + 1)

lemma H_succ (j : ℕ) : H (j + 1) = H j + 1 / ((j : ℝ) + 1) := Finset.sum_range_succ _ _

lemma H_mono : Monotone H := monotone_nat_of_le_succ fun j ↦ by
  rw [H_succ]; have : 0 ≤ 1 / ((j : ℝ) + 1) := by positivity
  linarith

lemma H_nonneg (j : ℕ) : 0 ≤ H j := Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Radial profile of the test functions. -/
noncomputable def phi (c : ℝ) (N : ℕ) (j : ℕ) : ℝ :=
  max 0 (1 - max 0 (H j - c) / ((N : ℝ) + 1))

lemma abs_max0 (u v : ℝ) : |max 0 u - max 0 v| ≤ |u - v| := by
  have := abs_max_sub_max_le_max 0 u 0 v
  simpa using this

lemma phi_lip (c : ℝ) (N j j' : ℕ) :
    |phi c N j - phi c N j'| ≤ |H j - H j'| / ((N : ℝ) + 1) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine (abs_max0 _ _).trans ?_
  have : (1 - max 0 (H j - c) / ((N : ℝ) + 1)) - (1 - max 0 (H j' - c) / ((N : ℝ) + 1)) =
      (max 0 (H j' - c) - max 0 (H j - c)) / ((N : ℝ) + 1) := by ring
  rw [this, abs_div, abs_of_pos hN]
  refine div_le_div_of_nonneg_right ((abs_max0 _ _).trans ?_) hN.le
  rw [abs_sub_comm]; ring_nf; exact le_rfl

/-- `max j 1` as a real. -/
noncomputable def D (j : ℕ) : ℝ := max (j : ℝ) 1

lemma D_pos (j : ℕ) : 0 < D j := lt_of_lt_of_le one_pos (le_max_right _ _)

lemma phi_adj_sq (c : ℝ) (N j j' : ℕ) (hjj : j' = j + 1 ∨ j = j' + 1) :
    (phi c N j - phi c N j') ^ 2 ≤ (1 / (((N : ℝ) + 1) * D j)) ^ 2 := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hD := D_pos j
  have hH : |H j - H j'| ≤ 1 / D j := by
    rcases hjj with rfl | rfl
    · rw [H_succ]
      have : H j - (H j + 1 / ((j : ℝ) + 1)) = -(1 / ((j : ℝ) + 1)) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
      apply one_div_le_one_div_of_le hD
      unfold D; apply max_le <;> linarith [Nat.cast_nonneg (α := ℝ) j]
    · rw [H_succ]
      have : H j' + 1 / ((j' : ℝ) + 1) - H j' = 1 / ((j' : ℝ) + 1) := by ring
      rw [this, abs_of_nonneg (by positivity)]
      apply one_div_le_one_div_of_le hD
      unfold D; push_cast; apply max_le <;> linarith [Nat.cast_nonneg (α := ℝ) j']
  have h1 : |phi c N j - phi c N j'| ≤ 1 / (((N : ℝ) + 1) * D j) := by
    refine (phi_lip c N j j').trans ?_
    rw [div_le_iff₀ hN]
    calc |H j - H j'| ≤ 1 / D j := hH
      _ = 1 / (((N : ℝ) + 1) * D j) * ((N : ℝ) + 1) := by field_simp
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

lemma row_bound (c : ℝ) (N : ℕ) (x : Vtx) :
    ∑ y ∈ nbr x, (phi c N x.1.natAbs - phi c N y.1.natAbs) ^ 2 ≤
      2 * mm (x.1.natAbs + 1) * (1 / (((N : ℝ) + 1) * D x.1.natAbs)) ^ 2 := by
  rw [sum_nbr]
  obtain ⟨n, i, k⟩ := x
  change (∑ _j : Fin (mm (n + 1).natAbs), (phi c N n.natAbs - phi c N (n + 1).natAbs) ^ 2) +
      (∑ _j : Fin (mm (n - 1).natAbs), (phi c N n.natAbs - phi c N (n - 1).natAbs) ^ 2) +
      (phi c N n.natAbs - phi c N n.natAbs) ^ 2 ≤
      2 * mm (n.natAbs + 1) * (1 / (((N : ℝ) + 1) * D n.natAbs)) ^ 2
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have hu := phi_adj_sq c N n.natAbs (n + 1).natAbs (by omega)
  have hd := phi_adj_sq c N n.natAbs (n - 1).natAbs (by omega)
  have m1 : (mm (n + 1).natAbs : ℝ) ≤ mm (n.natAbs + 1) := by
    exact_mod_cast mm_mono (by omega)
  have m2 : (mm (n - 1).natAbs : ℝ) ≤ mm (n.natAbs + 1) := by
    exact_mod_cast mm_mono (by omega)
  have t1 := mul_le_mul m1 hu (sq_nonneg _) (mm_posR _).le
  have t2 := mul_le_mul m2 hd (sq_nonneg _) (mm_posR _).le
  linarith

/-- Coordinates of a vertex in a non-dependent type. -/
def gmap (v : Vtx) : ℤ × Bool × ℕ := (v.1, v.2.1, (v.2.2 : ℕ))

lemma gmap_inj : Function.Injective gmap := by
  rintro ⟨n, i, k⟩ ⟨n', i', k'⟩ hh
  simp only [gmap, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl, hk⟩ := hh
  have : k = k' := Fin.ext hk
  subst this; rfl

lemma card_fiber (S : Finset Vtx) (j : ℕ) :
    (S.filter fun x ↦ x.1.natAbs = j).card ≤ 4 * mm j := by
  classical
  let T : Finset (ℤ × Bool × ℕ) :=
    ({(j : ℤ), -(j : ℤ)} : Finset ℤ) ×ˢ ((Finset.univ : Finset Bool) ×ˢ Finset.range (mm j))
  have hT : T.card ≤ 4 * mm j := by
    simp only [T, card_product, card_univ, Fintype.card_bool, card_range]
    have := Finset.card_le_two (a := (j : ℤ)) (b := -(j : ℤ))
    nlinarith
  refine (Finset.card_le_card_of_injOn gmap ?_ gmap_inj.injOn).trans hT
  intro x hx
  rw [mem_coe, mem_filter] at hx
  obtain ⟨n, i, k⟩ := x
  have hj : n.natAbs = j := hx.2
  simp only [T, gmap, mem_coe, mem_product, mem_insert, mem_singleton, mem_univ, mem_range,
    true_and]
  exact ⟨by omega, hj ▸ k.2⟩

lemma mm_mul_le (j : ℕ) : mm j * mm (j + 1) ≤ 4 * (j + 1) := by
  have h1 : mm j ≤ mm (j + 1) := mm_mono (Nat.le_succ j)
  have h2 : Nat.sqrt (j + 1) * Nat.sqrt (j + 1) ≤ j + 1 := Nat.sqrt_le _
  have h3 : 1 ≤ Nat.sqrt (j + 1) := Nat.sqrt_pos.mpr (Nat.succ_pos j)
  calc mm j * mm (j + 1) ≤ mm (j + 1) * mm (j + 1) := Nat.mul_le_mul h1 le_rfl
    _ ≤ (2 * Nat.sqrt (j + 1)) * (2 * Nat.sqrt (j + 1)) :=
        Nat.mul_le_mul (by unfold mm; omega) (by unfold mm; omega)
    _ = 4 * (Nat.sqrt (j + 1) * Nat.sqrt (j + 1)) := by ring
    _ ≤ 4 * (j + 1) := by omega

lemma level_term (N j : ℕ) :
    4 * (mm j : ℝ) * (2 * mm (j + 1) * (1 / (((N : ℝ) + 1) * D j)) ^ 2) ≤
      128 / ((N : ℝ) + 1) ^ 2 * (1 / ((j : ℝ) + 1)) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hD := D_pos j
  have hp : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hA : (mm j : ℝ) * mm (j + 1) ≤ 4 * ((j : ℝ) + 1) := by exact_mod_cast mm_mul_le j
  have hpD : (j : ℝ) + 1 ≤ 2 * D j := by
    have h1 := le_max_left (j : ℝ) 1
    have h2 := le_max_right (j : ℝ) 1
    unfold D; linarith
  have hp2 : ((j : ℝ) + 1) ^ 2 ≤ 4 * D j ^ 2 := by nlinarith
  have hx : (1 / (((N : ℝ) + 1) * D j)) ^ 2 = 1 / (((N : ℝ) + 1) ^ 2 * D j ^ 2) := by
    rw [one_div_pow, mul_pow]
  have h4 : 1 / (((N : ℝ) + 1) ^ 2 * D j ^ 2) ≤ 4 / (((N : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hp2 (sq_nonneg ((N : ℝ) + 1))]
  have hXnn : 0 ≤ 1 / (((N : ℝ) + 1) ^ 2 * D j ^ 2) := by positivity
  rw [hx]
  calc 4 * (mm j : ℝ) * (2 * mm (j + 1) * (1 / (((N : ℝ) + 1) ^ 2 * D j ^ 2)))
      = 8 * ((mm j : ℝ) * mm (j + 1)) * (1 / (((N : ℝ) + 1) ^ 2 * D j ^ 2)) := by ring
    _ ≤ 8 * (4 * ((j : ℝ) + 1)) * (1 / (((N : ℝ) + 1) ^ 2 * D j ^ 2)) := by gcongr
    _ ≤ 8 * (4 * ((j : ℝ) + 1)) * (4 / (((N : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2)) := by gcongr
    _ = 128 / ((N : ℝ) + 1) ^ 2 * (1 / ((j : ℝ) + 1)) := by field_simp; ring

local instance : Nontrivial Vtx := ⟨⟨v0 false, v0 true, fun hh ↦ by
  have := congrArg (fun v : Vtx ↦ v.2.1) hh
  simp [v0] at this⟩⟩

/-- The counterexample graph is recurrent (the package's definition: every vertex is recurrent for
the simple random walk kernel). -/
theorem GW_isRecurrent : IsRecurrent GW := by
  classical
  rw [isRecurrent_iff_effectiveConductanceInf_eq_zero GW_connected]
  intro b
  set c : ℝ := H b.1.natAbs with hc
  have hc0 : 0 ≤ c := H_nonneg _
  let f : ℕ → Vtx → ℝ := fun N v ↦ phi c N v.1.natAbs
  have hfa : ∀ N, f N b = 1 := by intro N; simp [f, phi, hc]
  have hJex : ∀ N : ℕ, ∃ J : ℕ, c + N + 1 ≤ H J := fun N ↦
    (Filter.tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop (c + N + 1)).exists
  let J : ℕ → ℕ := fun N ↦ Nat.find (hJex N)
  have hJ1 : ∀ N, c + N + 1 ≤ H (J N) := fun N ↦ Nat.find_spec (hJex N)
  have hJ2 : ∀ N, H (J N) ≤ c + N + 2 := by
    intro N
    rcases Nat.eq_zero_or_pos (J N) with h0 | hpos
    · rw [h0]
      have : H 0 = 0 := by simp [H]
      rw [this]; positivity
    · obtain ⟨m, hm⟩ : ∃ m, J N = m + 1 := ⟨J N - 1, by omega⟩
      have hlt := Nat.find_min (hJex N) (show m < Nat.find (hJex N) by
        have : Nat.find (hJex N) = m + 1 := hm
        omega)
      rw [hm, H_succ]
      have : 1 / ((m : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
      linarith
  have hsupp : ∀ N, Function.support (f N) ⊆ {v : Vtx | v.1.natAbs < J N} := by
    intro N v hv
    by_contra hnot
    apply hv
    have hle : J N ≤ v.1.natAbs := not_lt.mp hnot
    have h1 : c + N + 1 ≤ H v.1.natAbs := (hJ1 N).trans (H_mono hle)
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    change phi c N v.1.natAbs = 0
    unfold phi
    apply max_eq_left
    rw [sub_nonpos, le_div_iff₀ hN, one_mul]
    exact le_trans (by linarith) (le_max_right _ _)
  have hfin : ∀ N, (Function.support (f N)).Finite := fun N ↦
    (finite_level (J N)).subset fun v hv ↦ by
      have h' : v.1.natAbs < J N := hsupp N hv
      exact (show v.1.natAbs ≤ J N from h'.le)
  have hcLF := isLocallyFiniteConductance_unitConductanceInf GW
  have henergy : ∀ N : ℕ, ProbabilityTheory.infNetworkEnergy (unitConductanceInf GW) (f N) ≤
      64 * (c + 4) * (1 / ((N : ℝ) + 1)) := by
    intro N
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    let S : Finset Vtx := (finite_level (J N + 1)).toFinset
    have hS_mem : ∀ v : Vtx, v ∈ S ↔ v.1.natAbs ≤ J N + 1 := fun v ↦ by
      simp only [S, Set.Finite.mem_toFinset]; rfl
    have hS_supp : Function.support (f N) ⊆ (S : Set Vtx) := fun v hv ↦ by
      have := hsupp N hv
      exact Finset.mem_coe.mpr ((hS_mem v).mpr (by
        have h' : v.1.natAbs < J N := this
        omega))
    have hS_nb : ∀ x ∈ Function.support (f N),
        Function.support ((unitConductanceInf GW) x) ⊆ (S : Set Vtx) := fun x hx y hy ↦ by
      have hadj : GW.Adj x y := by
        by_contra hnot; exact hy (unitConductanceInf_of_not_adj hnot)
      have h1 := adj_lev hadj
      have h2 : x.1.natAbs < J N := hsupp N hx
      exact Finset.mem_coe.mpr ((hS_mem y).mpr (by omega))
    rw [ProbabilityTheory.infNetworkEnergy_eq_half_sum_of_support_subset hcLF hS_supp hS_nb]
    let R : ℕ → ℝ := fun j ↦ 2 * mm (j + 1) * (1 / (((N : ℝ) + 1) * D j)) ^ 2
    have hrow : ∀ x ∈ S, ∑ y ∈ S, ((unitConductanceInf GW) x y : ℝ) * (f N x - f N y) ^ 2 ≤
        R x.1.natAbs := by
      intro x _
      have hterm : ∀ y, ((unitConductanceInf GW) x y : ℝ) * (f N x - f N y) ^ 2 =
          if y ∈ nbr x then (f N x - f N y) ^ 2 else 0 := by
        intro y
        by_cases hadj : GW.Adj x y
        · rw [unitConductanceInf_of_adj hadj, ite_eq_left ((mem_nbr _ _).2 hadj)]; simp
        · rw [unitConductanceInf_of_not_adj hadj, ite_eq_right (mt (mem_nbr x y).1 hadj)]; simp
      rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_ite_mem]
      exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ ↦ sq_nonneg _).trans (row_bound c N x)
    have hRnn : ∀ j, 0 ≤ R j := fun j ↦ by
      have := mm_posR (j + 1); positivity
    have hsum1 : ∑ x ∈ S, R x.1.natAbs ≤
        ∑ j ∈ Finset.range (J N + 2), 128 / ((N : ℝ) + 1) ^ 2 * (1 / ((j : ℝ) + 1)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Vtx ↦ x.1.natAbs)
        (t := Finset.range (J N + 2)) (fun x hx ↦ by
          have := (hS_mem x).mp hx
          exact Finset.mem_range.mpr (by omega))]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have e : ∑ x ∈ S with x.1.natAbs = j, R x.1.natAbs =
          ((S.filter fun x ↦ x.1.natAbs = j).card : ℝ) * R j := by
        rw [Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]),
          Finset.sum_const, nsmul_eq_mul]
      rw [e]
      have hcard : ((S.filter fun x ↦ x.1.natAbs = j).card : ℝ) ≤ 4 * (mm j : ℝ) := by
        exact_mod_cast card_fiber S j
      exact (mul_le_mul_of_nonneg_right hcard (hRnn j)).trans (level_term N j)
    have hsum2 : ∑ j ∈ Finset.range (J N + 2), 128 / ((N : ℝ) + 1) ^ 2 * (1 / ((j : ℝ) + 1)) =
        128 / ((N : ℝ) + 1) ^ 2 * H (J N + 2) := by
      rw [H, Finset.mul_sum]
    have hH : H (J N + 2) ≤ c + N + 4 := by
      rw [show J N + 2 = (J N + 1) + 1 from rfl, H_succ, H_succ]
      have h1 : 1 / (((J N : ℕ) : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (J N)]
      have h2 : 1 / (((J N + 1 : ℕ) : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (J N + 1)]
      linarith [hJ2 N]
    have hfinal :
        128 / ((N : ℝ) + 1) ^ 2 * (c + N + 4) ≤ 2 * (64 * (c + 4) * (1 / ((N : ℝ) + 1))) := by
      have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have h1 : c + N + 4 ≤ (c + 4) * ((N : ℝ) + 1) := by nlinarith
      calc 128 / ((N : ℝ) + 1) ^ 2 * (c + N + 4)
          ≤ 128 / ((N : ℝ) + 1) ^ 2 * ((c + 4) * ((N : ℝ) + 1)) := by gcongr
        _ = 2 * (64 * (c + 4) * (1 / ((N : ℝ) + 1))) := by field_simp; ring
    have hpos128 : (0 : ℝ) ≤ 128 / ((N : ℝ) + 1) ^ 2 := by positivity
    have htot : ∑ x ∈ S, ∑ y ∈ S, ((unitConductanceInf GW) x y : ℝ) * (f N x - f N y) ^ 2 ≤
        2 * (64 * (c + 4) * (1 / ((N : ℝ) + 1))) :=
      calc _ ≤ ∑ x ∈ S, R x.1.natAbs := Finset.sum_le_sum hrow
        _ ≤ _ := hsum1
        _ = 128 / ((N : ℝ) + 1) ^ 2 * H (J N + 2) := hsum2
        _ ≤ 128 / ((N : ℝ) + 1) ^ 2 * (c + N + 4) := mul_le_mul_of_nonneg_left hH hpos128
        _ ≤ _ := hfinal
    linarith
  have ht := (tendsto_const_nhds (x := 64 * (c + 4))).mul
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [mul_zero] at ht
  exact ProbabilityTheory.effectiveConductanceInf_eq_zero_of_tendsto (unitConductanceInf GW) hfa
    hfin (squeeze_zero (fun N ↦ ProbabilityTheory.infNetworkEnergy_nonneg _ _) henergy ht)

/-! ### Headline theorem -/

/-- **The Georgakopoulos–Wendland conjecture (`2-ended.tex:334-336`) fails without a
bounded-degree assumption.**  There is a connected, locally finite, recurrent graph which is
quasi-isometric to `ℝ`, with a harmonic function `h` whose flux `∂h(X,Y)` through a finite cut
`(X, Y)` separating two distinct ends vanishes, such that `h` is not constant and does not grow
exponentially; in fact for every `c > 1` and every base vertex `w`, only finitely many vertices `v`
satisfy `|h v - h w| > c ^ d(v, w)`.  All notions are those of this package. -/
theorem georgakopoulos_wendland_conjecture_false :
    ∃ (V : Type) (G : SimpleGraph V) (_ : G.LocallyFinite) (_ : Fact G.Connected) (f : V → ℝ)
      (X Y : Set V) (ε ζ : G.GraphEnd),
      IsRecurrent G ∧
      Metric.IsQuasiIsometric G.WithGraphDist ℝ ∧
      G.IsHarmonic f ∧
      ε ≠ ζ ∧ IsFiniteCut G X Y ∧ GraphEnd.LivesIn ε X ∧ GraphEnd.LivesIn ζ Y ∧
      cutFlow G (ohmDual G f) X Y = 0 ∧
      (∃ x y, f x ≠ f y) ∧
      (∀ c : ℝ, 1 < c → ∀ w : V, {v : V | c ^ G.dist v w < |f v - f w|}.Finite) ∧
      ¬ GrowsExponentially G f ∧
      (∀ D : ℕ, ∃ v : V, D < G.degree v) :=
  ⟨Vtx, GW, inferInstance, inferInstance, h, X, Y, rayM.toEnd, rayP.toEnd,
    GW_isRecurrent, GW_quasiIsometric_real, h_isHarmonic, ends_ne, isFiniteCut_XY,
    livesIn_rayM, livesIn_rayP, cutFlow_h_eq_zero, ⟨_, _, h_nonconstant⟩, finite_exceed,
    h_not_growsExponentially, GW_unbounded_degree⟩

end UnboundedDegree

end Papers.arxiv_2304_13317
