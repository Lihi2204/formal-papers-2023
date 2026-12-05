module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.Defs
import Papers.arxiv_2311_17010.Obstructions
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Structural Square Lemmas for Chain Decomposition

Auxiliary definitions and structural classification lemmas for `4`-cycles (`IsSquare`),
square-sharing connected components (`sqComponent`), chorded squares, chordless-square
intersections, hexagons, and `Q₃ - e` cubes in subcubic `K_{2,3}`-free graphs. Used by
`Papers.arxiv_2311_17010.ChainDecomposition` to prove `Theorem~\ref{thm:ChainDecomposition}`.

## Main definitions

* `Papers.arxiv_2311_17010.findSquareContaining`: executable search for a `4`-cycle containing a
  vertex `x`.
* `Papers.arxiv_2311_17010.sqShareBool`, `Papers.arxiv_2311_17010.sqComponent`: executable
  square-sharing relation and its connected components.

## Main results

* `Papers.arxiv_2311_17010.chorded_square_closed`: any chorded square is closed under
  square-sharing.
* `Papers.arxiv_2311_17010.chordless_squares_inter`: distinct intersecting chordless squares meet
  in a single edge of `G`.
* `Papers.arxiv_2311_17010.hexagon_closed_of_no_ext`,
  `Papers.arxiv_2311_17010.cube_minus_edge_closed_and_ladder`: structural closure of hexagons and
  `Q₃ - e` / `Q₃` components.
* `Papers.arxiv_2311_17010.exists_hexagon_of_three_squares`: any vertex in three distinct
  chordless squares is the center of a hexagon.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### Square Symmetries and Executable Square Search -/

/-- Cyclically rotating a square `(a, b, c, d)` yields a valid square `(b, c, d, a)`. -/
theorem isSquare_rot {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (h : IsSquare G a b c d) : IsSquare G b c d a := by
  obtain ⟨hn, hab, hbc, hcd, hda⟩ := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := hn
  refine ⟨?_, hbc, hcd, hda, hab⟩
  simp [h4, h5, Ne.symm h1, h6, Ne.symm h2, Ne.symm h3]

/-- Reversing the orientation of a square `(a, b, c, d)` yields a valid square `(a, d, c, b)`. -/
theorem isSquare_rev {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (h : IsSquare G a b c d) : IsSquare G a d c b := by
  obtain ⟨hn, hab, hbc, hcd, hda⟩ := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := hn
  refine ⟨?_, hda.symm, hcd.symm, hbc.symm, hab.symm⟩
  simp [h3, h2, h1, Ne.symm h6, Ne.symm h5, Ne.symm h4]

/-- Rotating a square so that any chosen member vertex `x` appears first. -/
theorem isSquare_mem_rot {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b c d x : V}
    (h : IsSquare G a b c d) (hx : x ∈ [a, b, c, d]) :
    ∃ b' c' d', IsSquare G x b' c' d' ∧
      ({x, b', c', d'} : Finset V) = {a, b, c, d} := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨b, c, d, h, rfl⟩
  · exact ⟨c, d, a, isSquare_rot h, by ext y; simp [or_comm, or_left_comm]⟩
  · exact ⟨d, a, b, isSquare_rot (isSquare_rot h), by ext y; simp [or_comm, or_left_comm]⟩
  · exact ⟨a, b, c, isSquare_rot (isSquare_rot (isSquare_rot h)),
      by ext y; simp [or_comm, or_left_comm]⟩

/-- Finds a square `(x, b, c, d)` containing `x`, or returns `none` if `x` is lonely. -/
@[expose] def findSquareContaining {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n) : Option (Fin n × Fin n × Fin n × Fin n) :=
  (List.finRange n).findSome? fun b =>
    if G.Adj x b then
      (List.finRange n).findSome? fun c =>
        if c ≠ x ∧ G.Adj b c then
          (List.finRange n).findSome? fun d =>
            if d ≠ b ∧ G.Adj c d ∧ G.Adj d x then some (x, b, c, d) else none
        else none
    else none

/-- Soundness of `findSquareContaining`: returning `some (a, b, c, d)` produces a square starting
at `a = x`. -/
theorem findSquareContaining_some {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {x a b c d : Fin n} (h : findSquareContaining G x = some (a, b, c, d)) :
    a = x ∧ IsSquare G a b c d := by
  unfold findSquareContaining at h
  obtain ⟨b', -, hb'⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hb' with hxb
  obtain ⟨c', -, hc'⟩ := List.exists_of_findSome?_eq_some hb'
  split_ifs at hc' with hcx
  obtain ⟨d', -, hd'⟩ := List.exists_of_findSome?_eq_some hc'
  split_ifs at hd' with hdb
  have heq := Option.some.inj hd'
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  refine ⟨rfl, ?_, hxb, hcx.2, hdb.2.1, hdb.2.2⟩
  simp [G.ne_of_adj hxb, Ne.symm hcx.1, G.ne_of_adj hdb.2.2.symm, G.ne_of_adj hcx.2,
    Ne.symm hdb.1, G.ne_of_adj hdb.2.1]

/-- Completeness of `findSquareContaining`: returning `none` characterizes lonely vertices. -/
theorem findSquareContaining_none_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n) : findSquareContaining G x = none ↔ IsLonely G x := by
  constructor
  · intro hnone a b c d hsq
    by_contra hnot
    push Not at hnot
    have hxmem : x ∈ [a, b, c, d] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases h1 : x = a
      · exact Or.inl h1
      · by_cases h2 : x = b
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : x = c
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr (hnot h1 h2 h3)))
    obtain ⟨b', c', d', hsq', -⟩ := isSquare_mem_rot hsq hxmem
    obtain ⟨hn, hxb, hbc, hcd, hdx⟩ := hsq'
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hn
    have hnone_b := List.findSome?_eq_none_iff.mp hnone b' (List.mem_finRange b')
    simp only [hxb, ↓reduceIte] at hnone_b
    have hnone_c := List.findSome?_eq_none_iff.mp hnone_b c' (List.mem_finRange c')
    have hcx : c' ≠ x ∧ G.Adj b' c' := ⟨Ne.symm hn.1.2.1, hbc⟩
    split_ifs at hnone_c
    have hnone_d := List.findSome?_eq_none_iff.mp hnone_c d' (List.mem_finRange d')
    have hdb : d' ≠ b' ∧ G.Adj c' d' ∧ G.Adj d' x := ⟨Ne.symm hn.2.1.2, hcd, hdx⟩
    split_ifs at hnone_d
  · intro hlon
    cases h : findSquareContaining G x with
    | none => rfl
    | some q =>
      rcases q with ⟨a, b, c, d⟩
      obtain ⟨rfl, hsq⟩ := findSquareContaining_some G h
      exact absurd rfl (hlon a b c d hsq).1

/-! ### Square-Sharing Graph and Connected Components -/

/-- Decidable check for whether two distinct vertices `x, y` lie together in some square of `G`. -/
@[expose] def sqShareBool {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x y : Fin n) : Bool :=
  let nx := (List.finRange n).filter fun w => decide (G.Adj x w)
  let ny := (List.finRange n).filter fun w => decide (G.Adj y w)
  decide (x ≠ y) &&
    ((decide (G.Adj x y) &&
        nx.any fun a => ny.any fun b => decide (a ≠ y ∧ b ≠ x ∧ a ≠ b ∧ G.Adj a b)) ||
      (nx.any fun b => nx.any fun d => decide (b ≠ d ∧ G.Adj y b ∧ G.Adj y d)))

/-- `sqShareBool G x y = true` iff `x ≠ y` and `x, y` lie together in some square of `G`. -/
theorem sqShareBool_eq_true_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x y : Fin n) :
    sqShareBool G x y = true ↔
      x ≠ y ∧ ∃ a b c d : Fin n, IsSquare G a b c d ∧ x ∈ [a, b, c, d] ∧ y ∈ [a, b, c, d] := by
  unfold sqShareBool
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨hxy, ⟨hadj, a, hxa, b, hyb, hay, hbx, hab, hAdj_ab⟩ |
      ⟨b, hxb, d, hxd, hbd, hyb, hyd⟩⟩
    · refine ⟨hxy, x, y, b, a, ⟨?_, hadj, hyb, hAdj_ab.symm, hxa.symm⟩, by simp, by simp⟩
      simp [hxy, Ne.symm hbx, G.ne_of_adj hxa, G.ne_of_adj hyb, Ne.symm hay, Ne.symm hab]
    · refine ⟨hxy, x, b, y, d, ⟨?_, hxb, hyb.symm, hyd, hxd.symm⟩, by simp, by simp⟩
      simp [G.ne_of_adj hxb, hxy, G.ne_of_adj hxd, G.ne_of_adj hyb.symm, hbd, G.ne_of_adj hyd]
  · rintro ⟨hxy, a, b, c, d, hsq, hx, hy⟩
    refine ⟨hxy, ?_⟩
    obtain ⟨b', c', d', hsq', hset⟩ := isSquare_mem_rot hsq hx
    have hy' : y ∈ [x, b', c', d'] := by
      have : y ∈ ({a, b, c, d} : Finset (Fin n)) := by simpa using hy
      rw [← hset] at this
      simpa using this
    obtain ⟨hn, hxb, hbc, hcd, hdx⟩ := hsq'
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
    rcases hy' with rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl ⟨hxb, d', hdx.symm, c', hbc, Ne.symm hn.2.1.2, Ne.symm hn.1.2.1,
        Ne.symm hn.2.2, hcd.symm⟩
    · exact Or.inr ⟨b', hxb, d', hdx.symm, hn.2.1.2, hbc.symm, hcd⟩
    · exact Or.inl ⟨hdx.symm, b', hxb, c', hcd.symm, hn.2.1.2, Ne.symm hn.1.2.1,
        hn.2.1.1, hbc⟩

private lemma sqShareBool_symm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {x y : Fin n} (h : sqShareBool G x y = true) : sqShareBool G y x = true := by
  rw [sqShareBool_eq_true_iff] at h ⊢
  obtain ⟨hne, a, b, c, d, hsq, hx, hy⟩ := h
  exact ⟨Ne.symm hne, a, b, c, d, hsq, hy, hx⟩

/-- One BFS expansion step in the square-sharing graph. -/
@[expose] def sqComponentStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (comp : List (Fin n)) : List (Fin n) :=
  comp ++ (List.finRange n).filter fun y =>
    !(comp.contains y) && comp.any fun x => sqShareBool G x y

/-- The connected component of `v` in the square-sharing graph of `G`. -/
@[expose] def sqComponent {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : Finset (Fin n) :=
  ((sqComponentStep G)^[n] [v]).toFinset

private lemma mem_sqComponentStep_of_mem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {comp : List (Fin n)} {x : Fin n} (hx : x ∈ comp) : x ∈ sqComponentStep G comp :=
  List.mem_append_left _ hx

private lemma mem_sqComponentStep_of_share {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {comp : List (Fin n)} {x y : Fin n} (hx : x ∈ comp) (hxy : sqShareBool G x y = true) :
    y ∈ sqComponentStep G comp := by
  by_cases hy : y ∈ comp
  · exact List.mem_append_left _ hy
  · refine List.mem_append_right _ ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, List.any_eq_true]
    exact ⟨by simp [hy], x, hx, hxy⟩

private lemma mem_sqComponent_iter_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {v x : Fin n}
    (hx : x ∈ (sqComponentStep G)^[k₁] [v]) : x ∈ (sqComponentStep G)^[k₂] [v] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simpa using hx
  | succ d ih =>
    rw [show k₁ + (d + 1) = (k₁ + d) + 1 by omega, Function.iterate_succ_apply']
    exact mem_sqComponentStep_of_mem G ih

private lemma sqReach_of_mem_sqComponent_iter {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (v : Fin n) :
    ∀ x ∈ (sqComponentStep G)^[k] [v],
      Relation.ReflTransGen (fun a b => sqShareBool G a b = true) v x := by
  induction k with
  | zero =>
    intro x hx
    simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hx
    subst hx
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply'] at hx
    unfold sqComponentStep at hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact ih x h1
    · simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        List.any_eq_true] at h2
      obtain ⟨-, u, hu, hux⟩ := h2
      exact (ih u hu).tail hux

private lemma exists_nodup_chain_of_reflTransGen {V : Type*} {R : V → V → Prop} {u v : V}
    (h : Relation.ReflTransGen R u v) :
    ∃ p : List V, p.Nodup ∧ p.head? = some u ∧ p.getLast? = some v ∧
      ∀ (i : ℕ) (hi : i + 1 < p.length), R (p[i]'(by omega)) (p[i + 1]'hi) := by
  induction h with
  | refl =>
    exact ⟨[u], List.nodup_singleton u, rfl, rfl, fun i hi => by simp at hi⟩
  | @tail b c _ hbc ih =>
    obtain ⟨p, hnd, hhd, hlast, hstep⟩ := ih
    by_cases hc : c ∈ p
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      refine ⟨p.take (j + 1), hnd.sublist (List.take_sublist _ _), ?_, ?_, ?_⟩
      · cases p with
        | nil => simp at hj
        | cons x xs => simpa using hhd
      · rw [List.getLast?_eq_some_getLast (by
            intro hnil; rw [List.take_eq_nil_iff] at hnil
            rcases hnil with h | h
            · exact Nat.succ_ne_zero j h
            · exact List.ne_nil_of_length_pos (by omega) h)]
        congr 1
        rw [List.getLast_eq_getElem]
        simp only [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hj), List.getElem_take]
        rfl
      · intro i hi
        rw [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hj)] at hi
        simpa [List.getElem_take] using hstep i (by omega)
    · refine ⟨p ++ [c], ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton c, fun x hx y hy heq => by
          rw [List.mem_singleton.mp hy] at heq; exact hc (heq ▸ hx)⟩
      · cases p with
        | nil => simp at hhd
        | cons x xs => simpa using hhd
      · simp
      · intro i hi
        have hi_orig := hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < p.length
        · simpa [List.getElem_append_left (by omega : i < p.length),
            List.getElem_append_left hlt] using hstep i hlt
        · have hi_eq : i = p.length - 1 := by omega
          have hp_pos : 0 < p.length := by
            cases p with | nil => simp at hhd | cons _ _ => simp
          have hpi : (p ++ [c])[i]'(by omega) = b := by
            rw [List.getElem_append_left (by omega : i < p.length)]
            have hgl := List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hp_pos)
            rw [hlast] at hgl
            have := Option.some.inj hgl
            rw [this, List.getLast_eq_getElem]
            congr 1
          have hpi1 : (p ++ [c])[i + 1]'hi_orig = c := by
            rw [List.getElem_append_right (by omega : p.length ≤ i + 1)]
            simp [show i + 1 - p.length = 0 by omega]
          rw [hpi, hpi1]
          exact hbc

/-- Membership in `sqComponent G u` is equivalent to reachability in the square-sharing graph. -/
theorem mem_sqComponent_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) :
    v ∈ sqComponent G u ↔ Relation.ReflTransGen (fun a b => sqShareBool G a b = true) u v := by
  unfold sqComponent
  rw [List.mem_toFinset]
  constructor
  · exact sqReach_of_mem_sqComponent_iter G n u v
  · intro hreach
    obtain ⟨p, hnd, hhd, hlast, hstep⟩ := exists_nodup_chain_of_reflTransGen hreach
    have hplen : p.length ≤ n := by
      have := hnd.length_le_card
      simpa using this
    have hppos : 0 < p.length := by
      cases p with | nil => simp at hhd | cons _ _ => simp
    have hiter : ∀ (i : ℕ) (hi : i < p.length), p[i]'hi ∈ (sqComponentStep G)^[i] [u] := by
      intro i
      induction i with
      | zero =>
        intro hi
        cases p with
        | nil => simp at hi
        | cons x xs =>
          simp only [List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          simp
      | succ i ih =>
        intro hi
        rw [Function.iterate_succ_apply']
        exact mem_sqComponentStep_of_share G (ih (by omega)) (hstep i hi)
    have hv_eq : p[p.length - 1]'(by omega) = v := by
      have hgl := List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hppos)
      rw [hlast] at hgl
      simpa [List.getLast_eq_getElem] using (Option.some.inj hgl).symm
    rw [← hv_eq]
    exact mem_sqComponent_iter_mono G (by omega) (hiter (p.length - 1) (by omega))

/-- Every vertex belongs to its own square-sharing component. -/
theorem self_mem_sqComponent {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : v ∈ sqComponent G v :=
  (mem_sqComponent_iff G v v).mpr Relation.ReflTransGen.refl

private lemma sqReach_symm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (h : Relation.ReflTransGen (fun a b => sqShareBool G a b = true) u v) :
    Relation.ReflTransGen (fun a b => sqShareBool G a b = true) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (sqShareBool_symm G hbc) ih

/-- Square-sharing components are equivalence classes: `v ∈ sqComponent G u` implies equality. -/
theorem sqComponent_eq_of_mem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (h : v ∈ sqComponent G u) : sqComponent G v = sqComponent G u := by
  have huv := (mem_sqComponent_iff G u v).mp h
  ext w
  rw [mem_sqComponent_iff, mem_sqComponent_iff]
  exact ⟨fun hvw => huv.trans hvw, fun huw => (sqReach_symm G huv).trans huw⟩

/-- Distinct square-sharing components are disjoint. -/
theorem sqComponent_disjoint_of_not_mem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (h : v ∉ sqComponent G u) : Disjoint (sqComponent G u) (sqComponent G v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  have h1 := (mem_sqComponent_iff G u w).mp hwu
  have h2 := (mem_sqComponent_iff G v w).mp hwv
  exact h ((mem_sqComponent_iff G u v).mpr (h1.trans (sqReach_symm G h2)))

/-- Every square intersecting `sqComponent G v` is completely contained in `sqComponent G v`. -/
theorem square_subset_sqComponent {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {v a b c d : Fin n} (hsq : IsSquare G a b c d)
    (ha : a ∈ sqComponent G v) :
    a ∈ sqComponent G v ∧ b ∈ sqComponent G v ∧ c ∈ sqComponent G v ∧ d ∈ sqComponent G v := by
  have hmem : ∀ y ∈ [a, b, c, d], y ∈ sqComponent G v := fun y hy => by
    by_cases hya : y = a
    · exact hya ▸ ha
    · have hsh : sqShareBool G a y = true :=
        (sqShareBool_eq_true_iff G a y).mpr ⟨Ne.symm hya, a, b, c, d, hsq, by simp, hy⟩
      exact (mem_sqComponent_iff G v y).mpr (((mem_sqComponent_iff G v a).mp ha).tail hsh)
  exact ⟨ha, hmem b (by simp), hmem c (by simp), hmem d (by simp)⟩

/-- Any nonempty proper subset `S` of `sqComponent G v` is crossed by at least one square. -/
theorem exists_crossing_square {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {v : Fin n} {S : Finset (Fin n)} (hS_sub : S ⊆ sqComponent G v)
    (hS_ne : S.Nonempty) (hS_strict : S ≠ sqComponent G v) :
    ∃ a b c d : Fin n, IsSquare G a b c d ∧
      (a ∈ S ∨ b ∈ S ∨ c ∈ S ∨ d ∈ S) ∧
      (a ∉ S ∨ b ∉ S ∨ c ∉ S ∨ d ∉ S) := by
  obtain ⟨s0, hs0⟩ := hS_ne
  obtain ⟨t0, ht0C, ht0S⟩ : ∃ t0 ∈ sqComponent G v, t0 ∉ S := by
    by_contra h
    push Not at h
    exact hS_strict (Finset.Subset.antisymm hS_sub h)
  have hs0C : s0 ∈ sqComponent G v := hS_sub hs0
  have hreach : Relation.ReflTransGen (fun x y => sqShareBool G x y = true) s0 t0 :=
    (mem_sqComponent_iff G s0 t0).mp (by rwa [sqComponent_eq_of_mem G hs0C])
  have hstep : ∃ x y, x ∈ S ∧ y ∉ S ∧ sqShareBool G x y = true := by
    clear hs0C ht0C hS_sub hS_strict v
    induction hreach with
    | refl => exact absurd hs0 ht0S
    | @tail b c _ hbc ih =>
      by_cases hb : b ∈ S
      · exact ⟨b, c, hb, ht0S, hbc⟩
      · exact ih hb
  obtain ⟨x, y, hxS, hyS, hsh⟩ := hstep
  obtain ⟨-, a, b, c, d, hsq, hx, hy⟩ := (sqShareBool_eq_true_iff G x y).mp hsh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  refine ⟨a, b, c, d, hsq, ?_, ?_⟩
  · rcases hx with rfl | rfl | rfl | rfl <;> tauto
  · rcases hy with rfl | rfl | rfl | rfl <;> tauto

/-! ### Subcubic `K_{2,3}`-Free Structural Lemmas -/

/-- In a subcubic graph, if `u` has three distinct neighbors `x₁, x₂, x₃`, then every neighbor of
`u` belongs to `{x₁, x₂, x₃}`. -/
theorem adj_mem_of_three_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 3)
    {u x₁ x₂ x₃ w : V} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (ha1 : G.Adj u x₁) (ha2 : G.Adj u x₂) (ha3 : G.Adj u x₃) (huw : G.Adj u w) :
    w = x₁ ∨ w = x₂ ∨ w = x₃ := by
  classical
  have hsub : ({x₁, x₂, x₃} : Finset V) ⊆ G.neighborFinset u := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [SimpleGraph.mem_neighborFinset]; rcases hy with rfl | rfl | rfl <;> assumption
  have hc : ({x₁, x₂, x₃} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hle : (G.neighborFinset u).card ≤ 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u
  have heq : G.neighborFinset u = {x₁, x₂, x₃} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hw : w ∈ ({x₁, x₂, x₃} : Finset V) := heq ▸ (SimpleGraph.mem_neighborFinset G u w).mpr huw
  simpa using hw

/-- In a subcubic graph, a vertex with two distinct neighbors inside `S` has at most one neighbor
outside `S`. -/
theorem uniq_out_neighbor_of_two_in {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 3)
    {u x₁ x₂ w₁ w₂ : V} {S : Finset V} (h12 : x₁ ≠ x₂) (hx1 : x₁ ∈ S) (hx2 : x₂ ∈ S)
    (ha1 : G.Adj u x₁) (ha2 : G.Adj u x₂)
    (hw1 : w₁ ∉ S) (hw2 : w₂ ∉ S) (h1 : G.Adj u w₁) (h2 : G.Adj u w₂) : w₁ = w₂ := by
  classical
  have hsub : ({x₁, x₂} : Finset V) ⊆ G.neighborFinset u ∩ S := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    rcases hy with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  have h2in : 2 ≤ (G.neighborFinset u ∩ S).card :=
    (Finset.card_pair h12).symm.le.trans (Finset.card_le_card hsub)
  have hsum : (G.neighborFinset u ∩ S).card + (G.neighborFinset u \ S).card = G.degree u := by
    rw [Finset.card_inter_add_card_sdiff, SimpleGraph.card_neighborFinset_eq_degree]
  have hle1 : (G.neighborFinset u \ S).card ≤ 1 := by have := hdeg u; omega
  exact Finset.card_le_one.mp hle1 w₁
    (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G u w₁).mpr h1, hw1⟩) w₂
    (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G u w₂).mpr h2, hw2⟩)

/-- Helper: rotating/reversing any square crossing `(S, V \ S)` so its first edge exits `S`. -/
private lemma square_crossing_rot {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {p q r s : V} (hsq : IsSquare G p q r s)
    (hin : p ∈ S ∨ q ∈ S ∨ r ∈ S ∨ s ∈ S)
    (hout : ¬(p ∈ S ∧ q ∈ S ∧ r ∈ S ∧ s ∈ S)) :
    ∃ x y z w, IsSquare G x y z w ∧ x ∉ S ∧ y ∈ S := by
  by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;> by_cases hr : r ∈ S <;> by_cases hs : s ∈ S
  · exfalso; exact hout ⟨hp, hq, hr, hs⟩
  · exact ⟨s, p, q, r, isSquare_rot (isSquare_rot (isSquare_rot hsq)), hs, hp⟩
  · exact ⟨r, s, p, q, isSquare_rot (isSquare_rot hsq), hr, hs⟩
  · exact ⟨r, q, p, s, isSquare_rev (isSquare_rot (isSquare_rot hsq)), hr, hq⟩
  · exact ⟨q, r, s, p, isSquare_rot hsq, hq, hr⟩
  · exact ⟨q, p, s, r, isSquare_rev (isSquare_rot hsq), hq, hp⟩
  · exact ⟨q, p, s, r, isSquare_rev (isSquare_rot hsq), hq, hp⟩
  · exact ⟨q, p, s, r, isSquare_rev (isSquare_rot hsq), hq, hp⟩
  · exact ⟨p, q, r, s, hsq, hp, hq⟩
  · exact ⟨p, q, r, s, hsq, hp, hq⟩
  · exact ⟨p, q, r, s, hsq, hp, hq⟩
  · exact ⟨p, q, r, s, hsq, hp, hq⟩
  · exact ⟨p, s, r, q, isSquare_rev hsq, hp, hs⟩
  · exact ⟨q, r, s, p, isSquare_rot hsq, hq, hr⟩
  · exact ⟨p, s, r, q, isSquare_rev hsq, hp, hs⟩
  · exfalso; rcases hin with h | h | h | h <;> contradiction

/-- Case A: a chorded square `(a, b, c, d)` is closed under square-sharing in any subcubic
`K_{2,3}`-free graph. -/
theorem chorded_square_closed {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    (hk23 : ∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 2)
    {a b c d : V} (hsq : IsSquare G a b c d) (hchord : G.Adj a c ∨ G.Adj b d) :
    ∀ p q r s : V, IsSquare G p q r s →
      (p ∈ ({a, b, c, d} : Finset V) ∨ q ∈ ({a, b, c, d} : Finset V) ∨
       r ∈ ({a, b, c, d} : Finset V) ∨ s ∈ ({a, b, c, d} : Finset V)) →
      p ∈ ({a, b, c, d} : Finset V) ∧ q ∈ ({a, b, c, d} : Finset V) ∧
      r ∈ ({a, b, c, d} : Finset V) ∧ s ∈ ({a, b, c, d} : Finset V) := by
  suffices hmain : ∀ a' b' c' d' : V, IsSquare G a' b' c' d' → G.Adj a' c' →
      ∀ p q r s : V, IsSquare G p q r s →
        (p ∈ ({a', b', c', d'} : Finset V) ∨ q ∈ ({a', b', c', d'} : Finset V) ∨
         r ∈ ({a', b', c', d'} : Finset V) ∨ s ∈ ({a', b', c', d'} : Finset V)) →
        p ∈ ({a', b', c', d'} : Finset V) ∧ q ∈ ({a', b', c', d'} : Finset V) ∧
        r ∈ ({a', b', c', d'} : Finset V) ∧ s ∈ ({a', b', c', d'} : Finset V) by
    rcases hchord with hac | hbd
    · exact hmain a b c d hsq hac
    · intro p q r s hsq2 hmem
      have hset : ({b, c, d, a} : Finset V) = {a, b, c, d} := by
        ext x; simp [or_comm, or_left_comm]
      rw [← hset] at hmem ⊢
      exact hmain b c d a (isSquare_rot hsq) hbd p q r s hsq2 hmem
  intro a b c d hsq hac p q r s hsq2 hmem
  set Q : Finset V := {a, b, c, d}
  obtain ⟨hn, hab, hbc, hcd, hda⟩ := hsq
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn
  obtain ⟨⟨hnab, hnac, hnad⟩, ⟨hnbc, hnbd⟩, hncd⟩ := hn
  have hNa : ∀ w, G.Adj a w → w ∈ Q := fun w hw => by
    rcases adj_mem_of_three_adj hdeg hnbc hnbd hncd hab hac hda.symm hw with rfl | rfl | rfl <;>
      simp [Q]
  have hNc : ∀ w, G.Adj c w → w ∈ Q := fun w hw => by
    rcases adj_mem_of_three_adj hdeg hnab hnad hnbd hac.symm hbc.symm hcd hw with
      rfl | rfl | rfl <;> simp [Q]
  have hno_common_bd : ∀ w, w ∉ Q → ¬(G.Adj b w ∧ G.Adj d w) := by
    intro w hw ⟨hbw, hdw⟩
    have hwa : w ≠ a := fun h => hw (by simp [Q, h])
    have hwc : w ≠ c := fun h => hw (by simp [Q, h])
    have hsub : ({a, c, w} : Finset V) ⊆ G.neighborFinset b ∩ G.neighborFinset d := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl
      · exact ⟨hab.symm, hda⟩
      · exact ⟨hbc, hcd.symm⟩
      · exact ⟨hbw, hdw⟩
    have hcard : ({a, c, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hnac, Ne.symm hwa]),
        Finset.card_pair (Ne.symm hwc)]
    have hle := (Finset.card_le_card hsub).trans (hk23 b d hnbd)
    omega
  by_contra hnot
  obtain ⟨x, y, z, w, hsq3, hxQ, hyQ⟩ := square_crossing_rot hsq2 hmem hnot
  obtain ⟨hn3, hxy, hyz, hzw, hwx⟩ := hsq3
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn3
  obtain ⟨⟨_, hnxz, _⟩, ⟨hnyz, hnyw⟩, _⟩ := hn3
  have hy_bd : y = b ∨ y = d := by
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hyQ
    rcases hyQ with rfl | rfl | rfl | rfl
    · exact absurd (hNa x hxy.symm) hxQ
    · exact Or.inl rfl
    · exact absurd (hNc x hxy.symm) hxQ
    · exact Or.inr rfl
  by_cases hwQ : w ∈ Q
  · have hw_bd : w = b ∨ w = d := by
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hwQ
      rcases hwQ with rfl | rfl | rfl | rfl
      · exact absurd (hNa x hwx) hxQ
      · exact Or.inl rfl
      · exact absurd (hNc x hwx) hxQ
      · exact Or.inr rfl
    rcases hy_bd with rfl | rfl <;> rcases hw_bd with rfl | rfl
    · exact hnyw rfl
    · exact hno_common_bd x hxQ ⟨hxy.symm, hwx⟩
    · exact hno_common_bd x hxQ ⟨hwx, hxy.symm⟩
    · exact hnyw rfl
  · by_cases hzQ : z ∈ Q
    · have hz_bd : z = b ∨ z = d := by
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hzQ
        rcases hzQ with rfl | rfl | rfl | rfl
        · exact absurd (hNa w hzw) hwQ
        · exact Or.inl rfl
        · exact absurd (hNc w hzw) hwQ
        · exact Or.inr rfl
      rcases hy_bd with rfl | rfl <;> rcases hz_bd with rfl | rfl
      · exact hnyz rfl
      · rcases adj_mem_of_three_adj hdeg hnac hnad hncd hab.symm hbc hyz hxy.symm with
          rfl | rfl | rfl <;> exact hxQ (by simp [Q])
      · rcases adj_mem_of_three_adj hdeg hnab hnac hnbc hda hyz hcd.symm hxy.symm with
          rfl | rfl | rfl <;> exact hxQ (by simp [Q])
      · exact hnyz rfl
    · rcases hy_bd with rfl | rfl
      · exact hnxz (uniq_out_neighbor_of_two_in hdeg hnac (by simp [Q]) (by simp [Q])
          hab.symm hbc hxQ hzQ hxy.symm hyz)
      · exact hnxz (uniq_out_neighbor_of_two_in hdeg hnac (by simp [Q]) (by simp [Q])
          hda hcd.symm hxQ hzQ hxy.symm hyz)

/-- Case B (Helper Lemma 2): in a subcubic `K_{2,3}`-free graph, if `Q₂` is a chordless square and
`Q₁` is another square with distinct vertex set intersecting `Q₂`, then `Q₁ ∩ Q₂` is an edge of
`G`. -/
theorem chordless_squares_inter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    (hk23 : ∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 2)
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : V}
    (hsq1 : IsSquare G a₁ b₁ c₁ d₁)
    (hsq2 : IsSquare G a₂ b₂ c₂ d₂) (hch2 : ¬ G.Adj a₂ c₂ ∧ ¬ G.Adj b₂ d₂)
    (hne : ({a₁, b₁, c₁, d₁} : Finset V) ≠ {a₂, b₂, c₂, d₂})
    (hinter : (({a₁, b₁, c₁, d₁} : Finset V) ∩ {a₂, b₂, c₂, d₂}).Nonempty) :
    ∃ x y : V, x ≠ y ∧ G.Adj x y ∧
      ({a₁, b₁, c₁, d₁} : Finset V) ∩ {a₂, b₂, c₂, d₂} = {x, y} := by
  set Q₁ : Finset V := {a₁, b₁, c₁, d₁}
  set Q₂ : Finset V := {a₂, b₂, c₂, d₂}
  set I := Q₁ ∩ Q₂
  have hcard1 : Q₁.card = 4 := by
    have := List.toFinset_card_of_nodup hsq1.1; simpa [Q₁] using this
  have hcard2 : Q₂.card = 4 := by
    have := List.toFinset_card_of_nodup hsq2.1; simpa [Q₂] using this
  have hIpos : 1 ≤ I.card := Finset.card_pos.mpr hinter
  have hIlt4 : I.card < 4 := by
    by_contra hge
    have heq1 : I = Q₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact hne (Finset.eq_of_subset_of_card_le (heq1 ▸ Finset.inter_subset_right) (by omega))
  have hdeg_in : ∀ (a b c d : V), IsSquare G a b c d → ∀ x ∈ ({a, b, c, d} : Finset V),
      ∃ u w : V, u ≠ w ∧ u ∈ ({a, b, c, d} : Finset V) ∧ w ∈ ({a, b, c, d} : Finset V) ∧
        G.Adj x u ∧ G.Adj x w ∧ ∀ z ∈ ({a, b, c, d} : Finset V), z ≠ x → z ≠ u → z ≠ w →
          G.Adj z u ∧ G.Adj z w := by
    intro a b c d hsq x hx
    obtain ⟨hn, hab, hbc, hcd, hda⟩ := hsq
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hn
    obtain ⟨⟨_, hnac, _⟩, ⟨_, hnbd⟩, _⟩ := hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨b, d, hnbd, by simp, by simp, hab, hda.symm, fun z hz hza hzb hzd => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact absurd rfl hza
      · exact absurd rfl hzb
      · exact ⟨hbc.symm, hcd⟩
      · exact absurd rfl hzd
    · refine ⟨a, c, hnac, by simp, by simp, hab.symm, hbc, fun z hz hzb hza hzc => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact absurd rfl hza
      · exact absurd rfl hzb
      · exact absurd rfl hzc
      · exact ⟨hda, hcd.symm⟩
    · refine ⟨b, d, hnbd, by simp, by simp, hbc.symm, hcd, fun z hz hzc hzb hzd => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨hab, hda.symm⟩
      · exact absurd rfl hzb
      · exact absurd rfl hzc
      · exact absurd rfl hzd
    · refine ⟨a, c, hnac, by simp, by simp, hda, hcd.symm, fun z hz hzd hza hzc => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact absurd rfl hza
      · exact ⟨hab.symm, hbc⟩
      · exact absurd rfl hzc
      · exact absurd rfl hzd
  have hIcase : I.card = 1 ∨ I.card = 2 ∨ I.card = 3 := by omega
  rcases hIcase with h1 | h2 | h3
  · exfalso
    obtain ⟨x, hxI⟩ := Finset.card_eq_one.mp h1
    have hx1 : x ∈ Q₁ := (Finset.mem_inter.mp (hxI ▸ Finset.mem_singleton_self x)).1
    have hx2 : x ∈ Q₂ := (Finset.mem_inter.mp (hxI ▸ Finset.mem_singleton_self x)).2
    obtain ⟨u₁, w₁, hne1, hu1, hw1, hxu1, hxw1, -⟩ := hdeg_in a₁ b₁ c₁ d₁ hsq1 x hx1
    obtain ⟨u₂, w₂, hne2, hu2, hw2, hxu2, hxw2, -⟩ := hdeg_in a₂ b₂ c₂ d₂ hsq2 x hx2
    have hdisj : Disjoint ({u₁, w₁} : Finset V) {u₂, w₂} :=
      Finset.disjoint_left.mpr fun y hy1 hy2 => by
      have hyI : y ∈ I := Finset.mem_inter.mpr ⟨by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
        rcases hy1 with rfl | rfl <;> assumption, by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy2
        rcases hy2 with rfl | rfl <;> assumption⟩
      rw [hxI, Finset.mem_singleton] at hyI; subst hyI
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
      rcases hy1 with rfl | rfl <;> exact G.loopless.irrefl _ ‹_›
    have hsub : ({u₁, w₁} : Finset V) ∪ {u₂, w₂} ⊆ G.neighborFinset x := by
      intro y hy; rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with (rfl | rfl) | (rfl | rfl) <;> assumption
    have h4 : (({u₁, w₁} : Finset V) ∪ {u₂, w₂}).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne1, Finset.card_pair hne2]
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
    have := hdeg x; omega
  · obtain ⟨x, y, hxy, hIeq⟩ := Finset.card_eq_two.mp h2
    refine ⟨x, y, hxy, ?_, hIeq⟩
    by_contra hnadj
    have hx1 : x ∈ Q₁ := (Finset.mem_inter.mp (hIeq.symm ▸ (by simp : x ∈ ({x, y} : Finset V)))).1
    have hx2 : x ∈ Q₂ := (Finset.mem_inter.mp (hIeq.symm ▸ (by simp : x ∈ ({x, y} : Finset V)))).2
    obtain ⟨u₁, w₁, hne1, hu1, hw1, hxu1, hxw1, -⟩ := hdeg_in a₁ b₁ c₁ d₁ hsq1 x hx1
    obtain ⟨u₂, w₂, hne2, hu2, hw2, hxu2, hxw2, -⟩ := hdeg_in a₂ b₂ c₂ d₂ hsq2 x hx2
    have hdisj : Disjoint ({u₁, w₁} : Finset V) {u₂, w₂} :=
      Finset.disjoint_left.mpr fun z hz1 hz2 => by
      have hzI : z ∈ I := Finset.mem_inter.mpr ⟨by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl <;> assumption, by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with rfl | rfl <;> assumption⟩
      rw [hIeq, Finset.mem_insert, Finset.mem_singleton] at hzI
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hzI with rfl | rfl <;> rcases hz1 with rfl | rfl
      · exact G.loopless.irrefl _ hxu1
      · exact G.loopless.irrefl _ hxw1
      · exact hnadj hxu1
      · exact hnadj hxw1
    have hsub : ({u₁, w₁} : Finset V) ∪ {u₂, w₂} ⊆ G.neighborFinset x := by
      intro z hz; rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with (rfl | rfl) | (rfl | rfl) <;> assumption
    have h4 : (({u₁, w₁} : Finset V) ∪ {u₂, w₂}).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne1, Finset.card_pair hne2]
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
    have := hdeg x; omega
  · exfalso
    have h3' : (Q₁ ∩ Q₂).card = 3 := h3
    have hcard_s1 : (Q₁ \ Q₂).card = 1 := by
      have := Finset.card_sdiff_add_card_inter Q₁ Q₂; omega
    have hcard_s2 : (Q₂ \ Q₁).card = 1 := by
      have := Finset.card_sdiff_add_card_inter Q₂ Q₁; rw [Finset.inter_comm] at this; omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard_s1
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcard_s2
    have hy1 : y ∈ Q₁ := (Finset.mem_sdiff.mp (hy_eq ▸ Finset.mem_singleton_self y)).1
    have hy2 : y ∉ Q₂ := (Finset.mem_sdiff.mp (hy_eq ▸ Finset.mem_singleton_self y)).2
    have hz2 : z ∈ Q₂ := (Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)).1
    have hz1 : z ∉ Q₁ := (Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)).2
    have hyz : y ≠ z := fun h => hz1 (h ▸ hy1)
    obtain ⟨u, w, huw, hu1, hw1, hyu, hyw, hrest1⟩ := hdeg_in a₁ b₁ c₁ d₁ hsq1 y hy1
    have hu2 : u ∈ Q₂ := by
      by_contra h
      have : u ∈ Q₁ \ Q₂ := Finset.mem_sdiff.mpr ⟨hu1, h⟩
      rw [hy_eq, Finset.mem_singleton] at this
      exact G.loopless.irrefl y (this ▸ hyu)
    have hw2 : w ∈ Q₂ := by
      by_contra h
      have : w ∈ Q₁ \ Q₂ := Finset.mem_sdiff.mpr ⟨hw1, h⟩
      rw [hy_eq, Finset.mem_singleton] at this
      exact G.loopless.irrefl y (this ▸ hyw)
    have hcard_uw : ({u, w} : Finset V).card = 2 := Finset.card_pair huw
    have huw_sub : ({u, w} : Finset V) ⊆ I := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨‹_›, ‹_›⟩
    obtain ⟨t, htI, htuw⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨huw_sub, fun heq => by rw [heq] at hcard_uw; omega⟩)
    have ht1 : t ∈ Q₁ := (Finset.mem_inter.mp htI).1
    have ht2 : t ∈ Q₂ := (Finset.mem_inter.mp htI).2
    have htu : t ≠ u := fun h => htuw (by simp [h])
    have htw : t ≠ w := fun h => htuw (by simp [h])
    have hty : t ≠ y := fun h => hy2 (h ▸ ht2)
    have htz : t ≠ z := fun h => hz1 (h ▸ ht1)
    obtain ⟨htu_adj, htw_adj⟩ := hrest1 t ht1 hty htu htw
    obtain ⟨p, q, hpq, hp2, hq2, hzp, hzq, -⟩ := hdeg_in a₂ b₂ c₂ d₂ hsq2 z hz2
    have hQ2_eq : Q₂ = {t, u, w, z} := by
      have hsub : ({t, u, w, z} : Finset V) ⊆ Q₂ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hnz_u : z ≠ u := fun h => hz1 (h ▸ hu1)
      have hnz_w : z ≠ w := fun h => hz1 (h ▸ hw1)
      have hcard4 : ({t, u, w, z} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [htu, htw, htz]),
          Finset.card_insert_of_notMem (by simp [huw, Ne.symm hnz_u]),
          Finset.card_pair (Ne.symm hnz_w)]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hno_tri_Q2 : ∀ x₁ x₂ x₃ : V, x₁ ∈ Q₂ → x₂ ∈ Q₂ → x₃ ∈ Q₂ →
        x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → ¬(G.Adj x₁ x₂ ∧ G.Adj x₂ x₃ ∧ G.Adj x₃ x₁) := by
      intro x₁ x₂ x₃ h1 h2 h3 h12 h13 h23 ⟨ha, hb, hc⟩
      have hm1 : x₁ ∈ [a₂, b₂, c₂, d₂] := by simpa [Q₂] using h1
      have hm2 : x₂ ∈ [a₂, b₂, c₂, d₂] := by simpa [Q₂] using h2
      have hm3 : x₃ ∈ [a₂, b₂, c₂, d₂] := by simpa [Q₂] using h3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2 hm3
      rcases hm1 with rfl | rfl | rfl | rfl <;>
        rcases hm2 with rfl | rfl | rfl | rfl <;>
        rcases hm3 with rfl | rfl | rfl | rfl <;>
        (first
          | exact h12 rfl | exact h13 rfl | exact h23 rfl
          | exact hch2.1 ha | exact hch2.1 ha.symm | exact hch2.2 ha | exact hch2.2 ha.symm
          | exact hch2.1 hb | exact hch2.1 hb.symm | exact hch2.2 hb | exact hch2.2 hb.symm
          | exact hch2.1 hc | exact hch2.1 hc.symm | exact hch2.2 hc | exact hch2.2 hc.symm)
    have hzu_hzw : G.Adj z u ∧ G.Adj z w := by
      change p ∈ Q₂ at hp2; change q ∈ Q₂ at hq2
      rw [hQ2_eq] at hp2 hq2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp2 hq2
      rcases hp2 with rfl | rfl | rfl | rfl <;> rcases hq2 with rfl | rfl | rfl | rfl
      · exact absurd rfl hpq
      · exact absurd ⟨hzp, htu_adj, hzq.symm⟩ (hno_tri_Q2 z p q hz2 ht2 hu2 (Ne.symm htz)
          (fun h => hz1 (h ▸ hu1)) htu)
      · exact absurd ⟨hzp, htw_adj, hzq.symm⟩ (hno_tri_Q2 z p q hz2 ht2 hw2 (Ne.symm htz)
          (fun h => hz1 (h ▸ hw1)) htw)
      · exact absurd hzq (G.loopless.irrefl _)
      · exact absurd ⟨hzq, htu_adj, hzp.symm⟩ (hno_tri_Q2 z q p hz2 ht2 hu2 (Ne.symm htz)
          (fun h => hz1 (h ▸ hu1)) htu)
      · exact absurd rfl hpq
      · exact ⟨hzp, hzq⟩
      · exact absurd hzq (G.loopless.irrefl _)
      · exact absurd ⟨hzq, htw_adj, hzp.symm⟩ (hno_tri_Q2 z q p hz2 ht2 hw2 (Ne.symm htz)
          (fun h => hz1 (h ▸ hw1)) htw)
      · exact ⟨hzq, hzp⟩
      · exact absurd rfl hpq
      · exact absurd hzq (G.loopless.irrefl _)
      · exact absurd hzp (G.loopless.irrefl _)
      · exact absurd hzp (G.loopless.irrefl _)
      · exact absurd hzp (G.loopless.irrefl _)
      · exact absurd hzp (G.loopless.irrefl _)
    have hsub3 : ({t, y, z} : Finset V) ⊆ G.neighborFinset u ∩ G.neighborFinset w := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl | rfl
      · exact ⟨htu_adj.symm, htw_adj.symm⟩
      · exact ⟨hyu.symm, hyw.symm⟩
      · exact ⟨hzu_hzw.1.symm, hzu_hzw.2.symm⟩
    have hcard3 : ({t, y, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hty, htz]), Finset.card_pair hyz]
    have hle := (Finset.card_le_card hsub3).trans (hk23 u w huw)
    omega

/-- Case B1a: if no vertex outside a hexagon `H` is adjacent to two outer corners of `H`, then `H`
is closed under square-sharing. -/
theorem hexagon_closed_of_no_ext {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    {H : Finset V} {z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ : V}
    (hH : IsHexagon G H z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁)
    (hnow : ∀ w ∉ H,
      ¬(G.Adj w b₁₂ ∧ G.Adj w b₂₃) ∧
      ¬(G.Adj w b₂₃ ∧ G.Adj w b₃₁) ∧
      ¬(G.Adj w b₃₁ ∧ G.Adj w b₁₂)) :
    ∀ p q r s : V, IsSquare G p q r s →
      (p ∈ H ∨ q ∈ H ∨ r ∈ H ∨ s ∈ H) → p ∈ H ∧ q ∈ H ∧ r ∈ H ∧ s ∈ H := by
  classical
  intro p q r s hsq hmem
  obtain ⟨hn, hHmem, hza1, hza2, hza3, ha1b12, ha2b12, ha2b23, ha3b23, ha3b31, ha1b31⟩ := hH
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn
  obtain ⟨⟨_, _, _, hzb12, hzb23, hzb31⟩, ⟨ha1a2, ha1a3, ha1b12_ne, ha1b23_ne, ha1b31_ne⟩,
    ⟨ha2a3, ha2b12_ne, ha2b23_ne, ha2b31_ne⟩, ⟨ha3b12_ne, ha3b23_ne, ha3b31_ne⟩,
    ⟨hb12b23, hb12b31⟩, hb23b31⟩ := hn
  have hinner_closed : ∀ u ∈ H, u ≠ b₁₂ → u ≠ b₂₃ → u ≠ b₃₁ → ∀ w, G.Adj u w → w ∈ H := by
    intro u hu h1 h2 h3 w huw
    have hmemu := (hHmem u).mp hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemu
    rw [hHmem]
    rcases hmemu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases adj_mem_of_three_adj hdeg ha1a2 ha1a3 ha2a3 hza1 hza2 hza3 huw with
        rfl | rfl | rfl <;> simp
    · rcases adj_mem_of_three_adj hdeg hzb12 hzb31 hb12b31 hza1.symm ha1b12 ha1b31 huw with
        rfl | rfl | rfl <;> simp
    · rcases adj_mem_of_three_adj hdeg hzb12 hzb23 hb12b23 hza2.symm ha2b12 ha2b23 huw with
        rfl | rfl | rfl <;> simp
    · rcases adj_mem_of_three_adj hdeg hzb23 hzb31 hb23b31 hza3.symm ha3b23 ha3b31 huw with
        rfl | rfl | rfl <;> simp
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact absurd rfl h3
  have hb_two_in : ∀ u, (u = b₁₂ ∨ u = b₂₃ ∨ u = b₃₁) →
      (∀ w₁ w₂, w₁ ∉ H → w₂ ∉ H → G.Adj u w₁ → G.Adj u w₂ → w₁ = w₂) ∧
      (∀ v, (v = b₁₂ ∨ v = b₂₃ ∨ v = b₃₁) → G.Adj u v → ∀ w, G.Adj u w → w ∈ H) := by
    intro u hu
    have h2 : ∃ x₁ x₂, x₁ ≠ x₂ ∧ x₁ ∈ H ∧ x₂ ∈ H ∧
        x₁ ≠ b₁₂ ∧ x₁ ≠ b₂₃ ∧ x₁ ≠ b₃₁ ∧ x₂ ≠ b₁₂ ∧ x₂ ≠ b₂₃ ∧ x₂ ≠ b₃₁ ∧
        G.Adj u x₁ ∧ G.Adj u x₂ := by
      rcases hu with rfl | rfl | rfl
      · exact ⟨a₁, a₂, ha1a2, (hHmem _).mpr (by simp), (hHmem _).mpr (by simp),
          ha1b12_ne, ha1b23_ne, ha1b31_ne, ha2b12_ne, ha2b23_ne, ha2b31_ne,
          ha1b12.symm, ha2b12.symm⟩
      · exact ⟨a₂, a₃, ha2a3, (hHmem _).mpr (by simp), (hHmem _).mpr (by simp),
          ha2b12_ne, ha2b23_ne, ha2b31_ne, ha3b12_ne, ha3b23_ne, ha3b31_ne,
          ha2b23.symm, ha3b23.symm⟩
      · exact ⟨a₃, a₁, Ne.symm ha1a3, (hHmem _).mpr (by simp), (hHmem _).mpr (by simp),
          ha3b12_ne, ha3b23_ne, ha3b31_ne, ha1b12_ne, ha1b23_ne, ha1b31_ne,
          ha3b31.symm, ha1b31.symm⟩
    obtain ⟨x₁, x₂, hne12, hx1H, hx2H, hx11, hx12, hx13, hx21, hx22, hx23, hux1, hux2⟩ := h2
    refine ⟨fun w₁ w₂ hw1 hw2 h1 h2 =>
        uniq_out_neighbor_of_two_in hdeg hne12 hx1H hx2H hux1 hux2 hw1 hw2 h1 h2,
      fun v hv huv w huw => ?_⟩
    have hvH : v ∈ H := by rw [hHmem]; rcases hv with rfl | rfl | rfl <;> simp
    have h1v : x₁ ≠ v := by rcases hv with rfl | rfl | rfl <;> assumption
    have h2v : x₂ ≠ v := by rcases hv with rfl | rfl | rfl <;> assumption
    rcases adj_mem_of_three_adj hdeg hne12 h1v h2v hux1 hux2 huv huw with rfl | rfl | rfl <;>
      assumption
  by_contra hnot
  obtain ⟨x, y, z', w, hsq3, hxH, hyH⟩ := square_crossing_rot hsq hmem hnot
  obtain ⟨hn3, hxy, hyz, hzw, hwx⟩ := hsq3
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn3
  obtain ⟨⟨_, hnxz, _⟩, ⟨_, hnyw⟩, _⟩ := hn3
  have hy_out : y = b₁₂ ∨ y = b₂₃ ∨ y = b₃₁ := by
    by_contra h; push Not at h
    exact hxH (hinner_closed y hyH h.1 h.2.1 h.2.2 x hxy.symm)
  by_cases hwH : w ∈ H
  · have hw_out : w = b₁₂ ∨ w = b₂₃ ∨ w = b₃₁ := by
      by_contra h; push Not at h
      exact hxH (hinner_closed w hwH h.1 h.2.1 h.2.2 x hwx)
    rcases hy_out with rfl | rfl | rfl <;> rcases hw_out with rfl | rfl | rfl
    · exact hnyw rfl
    · exact (hnow x hxH).1 ⟨hxy, hwx.symm⟩
    · exact (hnow x hxH).2.2 ⟨hwx.symm, hxy⟩
    · exact (hnow x hxH).1 ⟨hwx.symm, hxy⟩
    · exact hnyw rfl
    · exact (hnow x hxH).2.1 ⟨hxy, hwx.symm⟩
    · exact (hnow x hxH).2.2 ⟨hxy, hwx.symm⟩
    · exact (hnow x hxH).2.1 ⟨hwx.symm, hxy⟩
    · exact hnyw rfl
  · by_cases hzH : z' ∈ H
    · have hz_out : z' = b₁₂ ∨ z' = b₂₃ ∨ z' = b₃₁ := by
        by_contra h; push Not at h
        exact hwH (hinner_closed z' hzH h.1 h.2.1 h.2.2 w hzw)
      exact hxH ((hb_two_in y hy_out).2 z' hz_out hyz x hxy.symm)
    · exact hnxz ((hb_two_in y hy_out).1 x z' hxH hzH hxy.symm hyz)

/-- Case B1b: when a vertex `w ∉ H` is adjacent to two outer corners `b₁₂, b₂₃` of a hexagon `H`,
`insert w H` is closed under square-sharing and forms a valid `4`-rung ladder. -/
theorem cube_minus_edge_closed_and_ladder {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    {H : Finset V} {z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ w : V}
    (hH : IsHexagon G H z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁)
    (hwH : w ∉ H) (hwb12 : G.Adj w b₁₂) (hwb23 : G.Adj w b₂₃) :
    IsLadder G (insert w H) [b₃₁, a₁, b₁₂, w] [a₃, z, a₂, b₂₃] ∧
    ∀ p q r s : V, IsSquare G p q r s →
      (p ∈ insert w H ∨ q ∈ insert w H ∨ r ∈ insert w H ∨ s ∈ insert w H) →
      p ∈ insert w H ∧ q ∈ insert w H ∧ r ∈ insert w H ∧ s ∈ insert w H := by
  obtain ⟨hn, hHmem, hza1, hza2, hza3, ha1b12, ha2b12, ha2b23, ha3b23, ha3b31, ha1b31⟩ := hH
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn
  obtain ⟨⟨hza1_ne, hza2_ne, hza3_ne, hzb12_ne, hzb23_ne, hzb31_ne⟩,
    ⟨ha1a2, ha1a3, ha1b12_ne, ha1b23_ne, ha1b31_ne⟩,
    ⟨ha2a3, ha2b12_ne, ha2b23_ne, ha2b31_ne⟩,
    ⟨ha3b12_ne, ha3b23_ne, ha3b31_ne⟩,
    ⟨hb12b23, hb12b31⟩, hb23b31⟩ := hn
  have hw_ne : w ≠ z ∧ w ≠ a₁ ∧ w ≠ a₂ ∧ w ≠ a₃ ∧ w ≠ b₁₂ ∧ w ≠ b₂₃ ∧ w ≠ b₃₁ := by
    have : ∀ x, x ∈ [z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁] → w ≠ x :=
      fun x hx heq => hwH ((hHmem _).mpr (heq ▸ hx))
    exact ⟨this _ (by simp), this _ (by simp), this _ (by simp), this _ (by simp),
      this _ (by simp), this _ (by simp), this _ (by simp)⟩
  set H' := insert w H
  constructor
  · refine ⟨by simp, by simp, ?_, ?_, ?_⟩
    · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨Ne.symm ha1b31_ne, Ne.symm hb12b31, Ne.symm hw_ne.2.2.2.2.2.2, Ne.symm ha3b31_ne,
          Ne.symm hzb31_ne, Ne.symm ha2b31_ne, Ne.symm hb23b31⟩,
        ⟨ha1b12_ne, Ne.symm hw_ne.2.1, ha1a3, Ne.symm hza1_ne, ha1a2, ha1b23_ne⟩,
        ⟨Ne.symm hw_ne.2.2.2.2.1, Ne.symm ha3b12_ne, Ne.symm hzb12_ne, Ne.symm ha2b12_ne, hb12b23⟩,
        ⟨hw_ne.2.2.2.1, hw_ne.1, hw_ne.2.2.1, hw_ne.2.2.2.2.2.1⟩,
        ⟨Ne.symm hza3_ne, Ne.symm ha2a3, ha3b23_ne⟩,
        ⟨hza2_ne, hzb23_ne⟩, ha2b23_ne⟩
    · intro x
      simp only [H', Finset.mem_insert, hHmem, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false]
      tauto
    · intro i hi hvi
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
      rcases hi3 with rfl | rfl | rfl
      · refine ⟨?_, ha3b31.symm, hza3.symm, hza1, ha1b31⟩
        simp [Ne.symm ha3b31_ne, Ne.symm hzb31_ne, Ne.symm ha1b31_ne, Ne.symm hza3_ne,
          Ne.symm ha1a3, hza1_ne]
      · refine ⟨?_, hza1.symm, hza2, ha2b12, ha1b12.symm⟩
        simp [Ne.symm hza1_ne, ha1a2, ha1b12_ne, hza2_ne, hzb12_ne, ha2b12_ne]
      · refine ⟨?_, ha2b12.symm, ha2b23, hwb23.symm, hwb12⟩
        simp [Ne.symm ha2b12_ne, hb12b23, Ne.symm hw_ne.2.2.2.2.1, ha2b23_ne,
          Ne.symm hw_ne.2.2.1, Ne.symm hw_ne.2.2.2.2.2.1]
  · have hmemH : ∀ y, y ∈ [z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁] → y ∈ H' := fun y hy =>
      Finset.mem_insert_of_mem ((hHmem y).mpr hy)
    have h6_closed : ∀ u ∈ H', u ≠ b₃₁ → u ≠ w → ∀ x, G.Adj u x → x ∈ H' := by
      intro u hu h1 h2 x hux
      have hmemu : u ∈ [z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁] := by
        rcases Finset.mem_insert.mp hu with rfl | huH
        · exact absurd rfl h2
        · exact (hHmem u).mp huH
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemu
      rcases hmemu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases adj_mem_of_three_adj hdeg ha1a2 ha1a3 ha2a3 hza1 hza2 hza3 hux with
          rfl | rfl | rfl <;> exact hmemH _ (by simp)
      · rcases adj_mem_of_three_adj hdeg hzb12_ne hzb31_ne hb12b31 hza1.symm ha1b12 ha1b31 hux with
          rfl | rfl | rfl <;> exact hmemH _ (by simp)
      · rcases adj_mem_of_three_adj hdeg hzb12_ne hzb23_ne hb12b23 hza2.symm ha2b12 ha2b23 hux with
          rfl | rfl | rfl <;> exact hmemH _ (by simp)
      · rcases adj_mem_of_three_adj hdeg hzb23_ne hzb31_ne hb23b31 hza3.symm ha3b23 ha3b31 hux with
          rfl | rfl | rfl <;> exact hmemH _ (by simp)
      · rcases adj_mem_of_three_adj hdeg ha1a2 hw_ne.2.1.symm hw_ne.2.2.1.symm
          ha1b12.symm ha2b12.symm hwb12.symm hux with rfl | rfl | rfl
        · exact hmemH _ (by simp)
        · exact hmemH _ (by simp)
        · exact Finset.mem_insert_self _ H
      · rcases adj_mem_of_three_adj hdeg ha2a3 hw_ne.2.2.1.symm hw_ne.2.2.2.1.symm
          ha2b23.symm ha3b23.symm hwb23.symm hux with rfl | rfl | rfl
        · exact hmemH _ (by simp)
        · exact hmemH _ (by simp)
        · exact Finset.mem_insert_self _ H
      · exact absurd rfl h1
    have hbw_no_common_in : ∀ t ∈ H', ¬(G.Adj b₃₁ t ∧ G.Adj w t) := by
      intro t ht ⟨hbt, hwt⟩
      have htmem : t ∈ [z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁] := by
        rcases Finset.mem_insert.mp ht with rfl | htH
        · exact absurd hwt (G.loopless.irrefl _)
        · exact (hHmem t).mp htH
      simp only [List.mem_cons, List.not_mem_nil, or_false] at htmem
      rcases htmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases adj_mem_of_three_adj hdeg ha1a2 ha1a3 ha2a3 hza1 hza2 hza3 hwt.symm with
          h | h | h <;> simp [hw_ne.2.1, hw_ne.2.2.1, hw_ne.2.2.2.1] at h
      · rcases adj_mem_of_three_adj hdeg hzb12_ne hzb31_ne hb12b31 hza1.symm ha1b12 ha1b31
          hwt.symm with h | h | h <;>
          simp [hw_ne.1, hw_ne.2.2.2.2.1, hw_ne.2.2.2.2.2.2] at h
      · rcases adj_mem_of_three_adj hdeg hzb12_ne hzb23_ne hb12b23 hza2.symm ha2b12 ha2b23
          hwt.symm with h | h | h <;>
          simp [hw_ne.1, hw_ne.2.2.2.2.1, hw_ne.2.2.2.2.2.1] at h
      · rcases adj_mem_of_three_adj hdeg hzb23_ne hzb31_ne hb23b31 hza3.symm ha3b23 ha3b31
          hwt.symm with h | h | h <;>
          simp [hw_ne.1, hw_ne.2.2.2.2.2.1, hw_ne.2.2.2.2.2.2] at h
      · rcases adj_mem_of_three_adj hdeg ha1a2 hw_ne.2.1.symm hw_ne.2.2.1.symm
          ha1b12.symm ha2b12.symm hwb12.symm hbt.symm with h | h | h <;>
          simp [Ne.symm ha1b31_ne, Ne.symm ha2b31_ne, Ne.symm hw_ne.2.2.2.2.2.2] at h
      · rcases adj_mem_of_three_adj hdeg ha2a3 hw_ne.2.2.1.symm hw_ne.2.2.2.1.symm
          ha2b23.symm ha3b23.symm hwb23.symm hbt.symm with h | h | h <;>
          simp [Ne.symm ha2b31_ne, Ne.symm ha3b31_ne, Ne.symm hw_ne.2.2.2.2.2.2] at h
      · exact G.loopless.irrefl _ hbt
    intro p q r s hsq hmem
    by_contra hnot
    obtain ⟨x, y, z', v, hsq3, hxH, hyH⟩ := square_crossing_rot hsq hmem hnot
    obtain ⟨hn3, hxy, hyz, hzv, hvx⟩ := hsq3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hn3
    obtain ⟨⟨_, hnxz, _⟩, ⟨hnyz, hnyv⟩, _⟩ := hn3
    have hy_bw : y = b₃₁ ∨ y = w := by
      by_contra h; push Not at h
      exact hxH (h6_closed y hyH h.1 h.2 x hxy.symm)
    by_cases hvH : v ∈ H'
    · have hv_bw : v = b₃₁ ∨ v = w := by
        by_contra h; push Not at h
        exact hxH (h6_closed v hvH h.1 h.2 x hvx)
      by_cases hzH : z' ∈ H'
      · rcases hy_bw with rfl | rfl <;> rcases hv_bw with rfl | rfl
        · exact hnyv rfl
        · exact hbw_no_common_in z' hzH ⟨hyz, hzv.symm⟩
        · exact hbw_no_common_in z' hzH ⟨hzv.symm, hyz⟩
        · exact hnyv rfl
      · rcases hy_bw with rfl | rfl
        · exact hnxz (uniq_out_neighbor_of_two_in hdeg ha1a3 (hmemH _ (by simp))
            (hmemH _ (by simp)) ha1b31.symm ha3b31.symm hxH hzH hxy.symm hyz)
        · exact hnxz (uniq_out_neighbor_of_two_in hdeg hb12b23 (hmemH _ (by simp))
            (hmemH _ (by simp)) hwb12 hwb23 hxH hzH hxy.symm hyz)
    · by_cases hzH : z' ∈ H'
      · have hz_bw : z' = b₃₁ ∨ z' = w := by
          by_contra h; push Not at h
          exact hvH (h6_closed z' hzH h.1 h.2 v hzv)
        rcases hy_bw with rfl | rfl <;> rcases hz_bw with rfl | rfl
        · exact hnyz rfl
        · rcases adj_mem_of_three_adj hdeg ha1a3 hw_ne.2.1.symm hw_ne.2.2.2.1.symm
            ha1b31.symm ha3b31.symm hyz hxy.symm with rfl | rfl | rfl
          · exact hxH (hmemH _ (by simp))
          · exact hxH (hmemH _ (by simp))
          · exact hxH (Finset.mem_insert_self _ H)
        · rcases adj_mem_of_three_adj hdeg hb12b23 hb12b31 hb23b31
            hwb12 hwb23 hyz hxy.symm with rfl | rfl | rfl
          · exact hxH (hmemH _ (by simp))
          · exact hxH (hmemH _ (by simp))
          · exact hxH (hmemH _ (by simp))
        · exact hnyz rfl
      · rcases hy_bw with rfl | rfl
        · exact hnxz (uniq_out_neighbor_of_two_in hdeg ha1a3 (hmemH _ (by simp))
            (hmemH _ (by simp)) ha1b31.symm ha3b31.symm hxH hzH hxy.symm hyz)
        · exact hnxz (uniq_out_neighbor_of_two_in hdeg hb12b23 (hmemH _ (by simp))
            (hmemH _ (by simp)) hwb12 hwb23 hxH hzH hxy.symm hyz)

/-- If a vertex `z` belongs to 3 pairwise distinct chordless squares in a subcubic `K_{2,3}`-free
graph, then `z` is the center of a hexagon. -/
theorem exists_hexagon_of_three_squares {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    (hk23 : ∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 2)
    {z : V}
    (hchordless : ∀ b c d : V, IsSquare G z b c d → ¬ G.Adj z c ∧ ¬ G.Adj b d)
    {b₁ c₁ d₁ b₂ c₂ d₂ b₃ c₃ d₃ : V}
    (hsq1 : IsSquare G z b₁ c₁ d₁) (hsq2 : IsSquare G z b₂ c₂ d₂) (hsq3 : IsSquare G z b₃ c₃ d₃)
    (h12 : ({z, b₁, c₁, d₁} : Finset V) ≠ {z, b₂, c₂, d₂})
    (h13 : ({z, b₁, c₁, d₁} : Finset V) ≠ {z, b₃, c₃, d₃})
    (h23 : ({z, b₂, c₂, d₂} : Finset V) ≠ {z, b₃, c₃, d₃}) :
    ∃ a₁ a₂ a₃ x₁₂ x₂₃ x₃₁ : V,
      IsHexagon G {z, a₁, a₂, a₃, x₁₂, x₂₃, x₃₁} z a₁ a₂ a₃ x₁₂ x₂₃ x₃₁ := by
  have hpair_ne : ∀ (p₁ q₁ r₁ p₂ q₂ r₂ : V),
      IsSquare G z p₁ q₁ r₁ → IsSquare G z p₂ q₂ r₂ →
      ({z, p₁, q₁, r₁} : Finset V) ≠ {z, p₂, q₂, r₂} →
      ({p₁, r₁} : Finset V) ≠ {p₂, r₂} := by
    intro p₁ q₁ r₁ p₂ q₂ r₂ hs1 hs2 hne heq
    obtain ⟨x, y, hxy, -, hI⟩ := chordless_squares_inter hdeg hk23 hs1
      hs2 (hchordless _ _ _ hs2) hne ⟨z, by simp⟩
    have hsub : ({z, p₁, r₁} : Finset V) ⊆ ({z, p₁, q₁, r₁} : Finset V) ∩ {z, p₂, q₂, r₂} := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_inter]
      rcases hu with rfl | rfl | rfl
      · exact ⟨by simp, by simp⟩
      · have hp1 : u ∈ ({p₂, r₂} : Finset V) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
        exact ⟨by simp, by rcases hp1 with rfl | rfl <;> simp⟩
      · have hr1 : u ∈ ({p₂, r₂} : Finset V) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr1
        exact ⟨by simp, by rcases hr1 with rfl | rfl <;> simp⟩
    obtain ⟨hn1, -⟩ := hs1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hn1
    have h3 : ({z, p₁, r₁} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hn1.1.1, hn1.1.2.2]),
        Finset.card_pair hn1.2.1.2]
    have hle := Finset.card_le_card hsub
    rw [hI, Finset.card_pair hxy, h3] at hle; omega
  have hsub_N : ({b₁, d₁} : Finset V) ⊆ G.neighborFinset z ∧
      ({b₂, d₂} : Finset V) ⊆ G.neighborFinset z ∧
      ({b₃, d₃} : Finset V) ⊆ G.neighborFinset z := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]; rcases hx with rfl | rfl
      · exact hsq1.2.1
      · exact hsq1.2.2.2.2.symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]; rcases hx with rfl | rfl
      · exact hsq2.2.1
      · exact hsq2.2.2.2.2.symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]; rcases hx with rfl | rfl
      · exact hsq3.2.1
      · exact hsq3.2.2.2.2.symm
  have hne_bd1 : b₁ ≠ d₁ := by
    have := hsq1.1; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at this; exact this.2.1.2
  have hne_bd2 : b₂ ≠ d₂ := by
    have := hsq2.1; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at this; exact this.2.1.2
  have hne_bd3 : b₃ ≠ d₃ := by
    have := hsq3.1; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at this; exact this.2.1.2
  have hp12 := hpair_ne b₁ c₁ d₁ b₂ c₂ d₂ hsq1 hsq2 h12
  have hp13 := hpair_ne b₁ c₁ d₁ b₃ c₃ d₃ hsq1 hsq3 h13
  have hp23 := hpair_ne b₂ c₂ d₂ b₃ c₃ d₃ hsq2 hsq3 h23
  have hcardN : (G.neighborFinset z).card = 3 := by
    have hle3 : (G.neighborFinset z).card ≤ 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg z
    have hge3 : 3 ≤ (G.neighborFinset z).card := by
      have hss : ¬ ({b₂, d₂} : Finset V) ⊆ ({b₁, d₁} : Finset V) := fun hsub =>
        hp12 (Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_pair hne_bd1, Finset.card_pair hne_bd2])).symm
      obtain ⟨w, hw2, hw1⟩ := Finset.not_subset.mp hss
      have hsub3 : insert w ({b₁, d₁} : Finset V) ⊆ G.neighborFinset z :=
        Finset.insert_subset (hsub_N.2.1 hw2) hsub_N.1
      have hc : (insert w ({b₁, d₁} : Finset V)).card = 3 := by
        rw [Finset.card_insert_of_notMem hw1, Finset.card_pair hne_bd1]
      exact hc ▸ Finset.card_le_card hsub3
    omega
  obtain ⟨a₃, ha3N, ha3n⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub_N.1, fun heq => by rw [← heq, Finset.card_pair hne_bd1] at hcardN; omega⟩)
  have ha3b1 : a₃ ≠ b₁ := fun h => ha3n (by simp [h])
  have ha3d1 : a₃ ≠ d₁ := fun h => ha3n (by simp [h])
  set a₁ := b₁
  set a₂ := d₁
  have hNeq : G.neighborFinset z = {a₁, a₂, a₃} := by
    have hsub : ({a₁, a₂, a₃} : Finset V) ⊆ G.neighborFinset z := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hsub_N.1 (by simp [a₁])
      · exact hsub_N.1 (by simp [a₂])
      · exact ha3N
    have hc : ({a₁, a₂, a₃} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_bd1, Ne.symm ha3b1]),
        Finset.card_pair (Ne.symm ha3d1)]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have h2_cases : ∀ (p q : V), p ≠ q → ({p, q} : Finset V) ⊆ {a₁, a₂, a₃} →
      ({p, q} : Finset V) ≠ {a₁, a₂} →
      ({p, q} : Finset V) = {a₂, a₃} ∨ ({p, q} : Finset V) = {a₃, a₁} := by
    intro p q hpq hsub hne
    have hp := hsub (by simp : p ∈ ({p, q} : Finset V))
    have hq := hsub (by simp : q ∈ ({p, q} : Finset V))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact absurd rfl hne
    · exact Or.inr (Finset.pair_comm _ _)
    · exact absurd (Finset.pair_comm _ _) hne
    · exact absurd rfl hpq
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl (Finset.pair_comm _ _)
    · exact absurd rfl hpq
  have h2_c := h2_cases b₂ d₂ hne_bd2 (hNeq ▸ hsub_N.2.1) hp12.symm
  have h3_c := h2_cases b₃ d₃ hne_bd3 (hNeq ▸ hsub_N.2.2) hp13.symm
  have hpair_adj : ∀ (p q r x y : V), IsSquare G z p q r →
      ({p, r} : Finset V) = {x, y} →
      G.Adj x q ∧ G.Adj y q ∧ q ≠ z ∧ q ≠ x ∧ q ≠ y := by
    intro p q r x y hs heq
    obtain ⟨hn, _, hpq, hqr, _⟩ := hs
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hn
    have hx : x ∈ ({p, r} : Finset V) := heq ▸ by simp
    have hy : y ∈ ({p, r} : Finset V) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    refine ⟨?_, ?_, Ne.symm hn.1.2.1, ?_, ?_⟩
    · rcases hx with rfl | rfl <;> [exact hpq; exact hqr.symm]
    · rcases hy with rfl | rfl <;> [exact hpq; exact hqr.symm]
    · rcases hx with rfl | rfl <;> [exact Ne.symm hn.2.1.1; exact hn.2.2]
    · rcases hy with rfl | rfl <;> [exact Ne.symm hn.2.1.1; exact hn.2.2]
  have hza1 : G.Adj z a₁ := hsq1.2.1
  have hza2 : G.Adj z a₂ := hsq1.2.2.2.2.symm
  have hza3 : G.Adj z a₃ := (SimpleGraph.mem_neighborFinset G z a₃).mp ha3N
  have hex_x : ∃ x₂₃ x₃₁ : V,
      (G.Adj a₂ x₂₃ ∧ G.Adj a₃ x₂₃ ∧ x₂₃ ≠ z ∧ x₂₃ ≠ a₂ ∧ x₂₃ ≠ a₃ ∧
        IsSquare G z a₂ x₂₃ a₃) ∧
      (G.Adj a₃ x₃₁ ∧ G.Adj a₁ x₃₁ ∧ x₃₁ ≠ z ∧ x₃₁ ≠ a₃ ∧ x₃₁ ≠ a₁ ∧
        IsSquare G z a₃ x₃₁ a₁) := by
    rcases h2_c with h2_23 | h2_31 <;> rcases h3_c with h3_23 | h3_31
    · exact absurd (h2_23.trans h3_23.symm) hp23
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hpair_adj b₂ c₂ d₂ a₂ a₃ hsq2 h2_23
      obtain ⟨g1, g2, g3, g4, g5⟩ := hpair_adj b₃ c₃ d₃ a₃ a₁ hsq3 h3_31
      refine ⟨c₂, c₃, ⟨h1, h2, h3, h4, h5, ⟨?_, hza2, h1, h2.symm, hza3.symm⟩⟩,
        ⟨g1, g2, g3, g4, g5, ⟨?_, hza3, g1, g2.symm, hza1.symm⟩⟩⟩
      · simp [G.ne_of_adj hza2, h3.symm, G.ne_of_adj hza3, h4.symm, Ne.symm ha3d1, h5]
      · simp [G.ne_of_adj hza3, g3.symm, G.ne_of_adj hza1, g4.symm, ha3b1, g5]
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hpair_adj b₃ c₃ d₃ a₂ a₃ hsq3 h3_23
      obtain ⟨g1, g2, g3, g4, g5⟩ := hpair_adj b₂ c₂ d₂ a₃ a₁ hsq2 h2_31
      refine ⟨c₃, c₂, ⟨h1, h2, h3, h4, h5, ⟨?_, hza2, h1, h2.symm, hza3.symm⟩⟩,
        ⟨g1, g2, g3, g4, g5, ⟨?_, hza3, g1, g2.symm, hza1.symm⟩⟩⟩
      · simp [G.ne_of_adj hza2, h3.symm, G.ne_of_adj hza3, h4.symm, Ne.symm ha3d1, h5]
      · simp [G.ne_of_adj hza3, g3.symm, G.ne_of_adj hza1, g4.symm, ha3b1, g5]
    · exact absurd (h2_31.trans h3_31.symm) hp23
  obtain ⟨x₂₃, x₃₁, ⟨ha2x23, ha3x23, hx23z, hx23a2, hx23a3, hsq23⟩,
    ⟨ha3x31, ha1x31, hx31z, hx31a3, hx31a1, hsq31⟩⟩ := hex_x
  set x₁₂ := c₁
  have hsq12 : IsSquare G z a₁ x₁₂ a₂ := hsq1
  obtain ⟨hn12, _, ha1x12, hx12a2, _⟩ := hsq1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn12
  have hx12a3 : x₁₂ ≠ a₃ := fun h => (hchordless _ _ _ hsq31).2 (h ▸ ha1x12.symm)
  have hx23a1 : x₂₃ ≠ a₁ := fun h => (hchordless _ _ _ hsq12).2 (h ▸ ha2x23.symm)
  have hx31a2 : x₃₁ ≠ a₂ := fun h => (hchordless _ _ _ hsq23).2 (h ▸ ha3x31.symm)
  have hx_ne : ∀ (p q r p' q' r' : V), IsSquare G z p q r → IsSquare G z p' q' r' →
      (q ≠ z ∧ p ≠ z ∧ r ≠ z ∧ p ≠ r ∧ p ≠ q ∧ r ≠ q) →
      ({z, p, q, r} : Finset V) ≠ {z, p', q', r'} →
      (p = p' ∨ p = r' ∨ r = p' ∨ r = r') → q ≠ q' := by
    intro p q r p' q' r' hs1 hs2 hnd hne hsh heq
    subst heq
    obtain ⟨u, v, huv, -, hI⟩ := chordless_squares_inter hdeg hk23 hs1
      hs2 (hchordless _ _ _ hs2) hne ⟨z, by simp⟩
    rcases hsh with rfl | rfl | rfl | rfl
    · have hsub : ({z, p, q} : Finset V) ⊆ ({z, p, q, r} : Finset V) ∩ {z, p, q, r'} := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Finset.mem_inter]; rcases hy with rfl | rfl | rfl <;> simp
      have h3 : ({z, p, q} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hnd.2.1.symm, hnd.1.symm]),
          Finset.card_pair hnd.2.2.2.2.1]
      have hle := Finset.card_le_card hsub; rw [hI, Finset.card_pair huv, h3] at hle; omega
    · have hsub : ({z, p, q} : Finset V) ⊆ ({z, p, q, r} : Finset V) ∩ {z, p', q, p} := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Finset.mem_inter]; rcases hy with rfl | rfl | rfl <;> simp
      have h3 : ({z, p, q} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hnd.2.1.symm, hnd.1.symm]),
          Finset.card_pair hnd.2.2.2.2.1]
      have hle := Finset.card_le_card hsub; rw [hI, Finset.card_pair huv, h3] at hle; omega
    · have hsub : ({z, r, q} : Finset V) ⊆ ({z, p, q, r} : Finset V) ∩ {z, r, q, r'} := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Finset.mem_inter]; rcases hy with rfl | rfl | rfl <;> simp
      have h3 : ({z, r, q} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hnd.2.2.1.symm, hnd.1.symm]),
          Finset.card_pair hnd.2.2.2.2.2]
      have hle := Finset.card_le_card hsub; rw [hI, Finset.card_pair huv, h3] at hle; omega
    · have hsub : ({z, r, q} : Finset V) ⊆ ({z, p, q, r} : Finset V) ∩ {z, p', q, r} := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Finset.mem_inter]; rcases hy with rfl | rfl | rfl <;> simp
      have h3 : ({z, r, q} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hnd.2.2.1.symm, hnd.1.symm]),
          Finset.card_pair hnd.2.2.2.2.2]
      have hle := Finset.card_le_card hsub; rw [hI, Finset.card_pair huv, h3] at hle; omega
  have hx12x23 : x₁₂ ≠ x₂₃ := hx_ne a₁ x₁₂ a₂ a₂ x₂₃ a₃ hsq12 hsq23
    ⟨Ne.symm hn12.1.2.1, Ne.symm hn12.1.1, Ne.symm hn12.1.2.2, hne_bd1, hn12.2.1.1,
      Ne.symm hn12.2.2⟩
    (fun heq => by
      have ha1_in : a₁ ∈ ({z, a₂, x₂₃, a₃} : Finset V) := heq ▸ by simp
      simp [Ne.symm hn12.1.1, hne_bd1, hx23a1.symm, ha3b1.symm] at ha1_in)
    (Or.inr (Or.inr (Or.inl rfl)))
  have hx12x31 : x₁₂ ≠ x₃₁ := hx_ne a₁ x₁₂ a₂ a₃ x₃₁ a₁ hsq12 hsq31
    ⟨Ne.symm hn12.1.2.1, Ne.symm hn12.1.1, Ne.symm hn12.1.2.2, hne_bd1, hn12.2.1.1,
      Ne.symm hn12.2.2⟩
    (fun heq => by
      have ha2_in : a₂ ∈ ({z, a₃, x₃₁, a₁} : Finset V) := heq ▸ by simp
      simp [Ne.symm hn12.1.2.2, ha3d1.symm, hx31a2.symm, hne_bd1.symm] at ha2_in)
    (Or.inr (Or.inl rfl))
  have hx23x31 : x₂₃ ≠ x₃₁ := hx_ne a₂ x₂₃ a₃ a₃ x₃₁ a₁ hsq23 hsq31
    ⟨hx23z, G.ne_of_adj hza2.symm, G.ne_of_adj hza3.symm, ha3d1.symm, hx23a2.symm, hx23a3.symm⟩
    (fun heq => by
      have ha2_in : a₂ ∈ ({z, a₃, x₃₁, a₁} : Finset V) := heq ▸ by simp
      simp [Ne.symm hn12.1.2.2, ha3d1.symm, hx31a2.symm, hne_bd1.symm] at ha2_in)
    (Or.inr (Or.inr (Or.inl rfl)))
  refine ⟨a₁, a₂, a₃, x₁₂, x₂₃, x₃₁, ?_, fun x => by simp, hza1, hza2, hza3,
    ha1x12, hx12a2.symm, ha2x23, ha3x23, ha3x31, ha1x31⟩
  simp [hn12.1.1, hn12.1.2.2, G.ne_of_adj hza3, hn12.1.2.1, hx23z.symm, hx31z.symm,
    hne_bd1, Ne.symm ha3b1, hn12.2.1.1, hx23a1.symm, hx31a1.symm,
    Ne.symm ha3d1, Ne.symm hn12.2.2, hx23a2.symm, hx31a2.symm,
    hx12a3.symm, hx23a3.symm, hx31a3.symm, hx12x23, hx12x31, hx23x31]


/-! ### Semantic Characterization Lemmas -/

theorem findSquareContaining_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n) :
    findSquareContaining G x =
      (List.finRange n).findSome? fun b =>
        if G.Adj x b then
          (List.finRange n).findSome? fun c =>
            if c ≠ x ∧ G.Adj b c then
              (List.finRange n).findSome? fun d =>
                if d ≠ b ∧ G.Adj c d ∧ G.Adj d x then some (x, b, c, d) else none
            else none
        else none :=
  rfl

theorem sqShareBool_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x y : Fin n) :
    sqShareBool G x y =
      let nx := (List.finRange n).filter fun w => decide (G.Adj x w)
      let ny := (List.finRange n).filter fun w => decide (G.Adj y w)
      decide (x ≠ y) &&
        ((decide (G.Adj x y) &&
            nx.any fun a => ny.any fun b => decide (a ≠ y ∧ b ≠ x ∧ a ≠ b ∧ G.Adj a b)) ||
          (nx.any fun b => nx.any fun d => decide (b ≠ d ∧ G.Adj y b ∧ G.Adj y d))) :=
  rfl

theorem sqComponentStep_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (comp : List (Fin n)) :
    sqComponentStep G comp =
      comp ++ (List.finRange n).filter fun y =>
        !(comp.contains y) && comp.any fun x => sqShareBool G x y :=
  rfl

end Papers.arxiv_2311_17010
