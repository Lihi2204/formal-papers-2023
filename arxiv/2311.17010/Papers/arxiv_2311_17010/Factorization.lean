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

public import CslibFrontier.Algorithms.Lean.Euler.Circuit
public import CslibFrontier.Algorithms.Lean.Euler.Handshake
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# 4-Regular 2-Factorization and 4-Regular Multigraph Padding

Formalizes **Corollary (`cor:4regularFactorization`)** (`main.tex:187-189`) — decomposing any
finite `4`-regular graph (or multigraph with loops and parallel edges) into two edge-disjoint
`2`-regular spanning subgraphs via Hierholzer's Euler circuit algorithm
(`CslibFrontier.Algorithms.Lean.Euler.Circuit`) and alternating edge parity — together with
linear-size zero-cost padding of sub-`4`-regular multigraphs to `4`-regularity
(`Appendix~\ref{sec:deg4}`, `main.tex:220-221`).

## Main definitions

* `Papers.arxiv_2311_17010.splitParity`: splits an edge list into even- and odd-indexed halves.
* `Papers.arxiv_2311_17010.decompose4RegularList`: decomposes a `4`-regular multigraph on
  `0, …, n - 1` into two `2`-regular spanning edge lists.
* `Papers.arxiv_2311_17010.padTo4Regular`: pads a multigraph of maximum degree `≤ 4` on
  `0, …, n - 1` with at most `2n` dummy edges to make every vertex have degree `4`.

## Main results

* `Papers.arxiv_2311_17010.decompose4RegularList_spec`: the two output edge lists partition
  the edges of `H` up to orientation and each have degree `2` at every vertex of degree `4`.
* `Papers.arxiv_2311_17010.two_mul_min_cost_decompose4RegularList_le`: the cheaper of the
  two `2`-regular factors costs at most half of the total edge cost.
* `Papers.arxiv_2311_17010.corollary_4regularFactorization`: simple-graph statement of
  Corollary `cor:4regularFactorization` (`main.tex:187-189`).
* `Papers.arxiv_2311_17010.padTo4Regular_spec`: exact degree and size guarantees for padding
  a sub-`4`-regular multigraph to `4`-regularity.
-/

public section

namespace Papers.arxiv_2311_17010

open Cslib.Algorithms.Lean.Euler

/-! ### Alternating Parity Split on Even-Length Euler Circuits -/

/-- Split a list into its even-indexed and odd-indexed elements. -/
@[expose] def splitParity {α : Type*} : List α → List α × List α
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest =>
    let p := splitParity rest
    (a :: p.1, b :: p.2)

theorem perm_splitParity {α : Type*} (l : List α) :
    ((splitParity l).1 ++ (splitParity l).2).Perm l := by
  fun_induction splitParity l with
  | case1 => simp
  | case2 a => simp
  | case3 a b rest p ih =>
    simp only [List.cons_append]
    have hmid : (p.1 ++ b :: p.2).Perm (b :: (p.1 ++ p.2)) := List.perm_middle
    exact (hmid.trans (ih.cons b)).cons a

private lemma degree_splitParity_consecutivePairs_cons {α : Type*} [DecidableEq α] :
    ∀ (w : List α) (a : α),
      Even (a :: w).consecutivePairs.length →
      ∀ x : α,
        degree (splitParity (a :: w).consecutivePairs).1 x +
            (if x = (a :: w).getLast (List.cons_ne_nil _ _) then 1 else 0) =
          degree (splitParity (a :: w).consecutivePairs).2 x +
            (if x = a then 1 else 0)
  | [], a, _, x => by
    simp only [List.consecutivePairs_singleton, splitParity, degree, List.map_nil, List.sum_nil,
      List.getLast_singleton]
    rfl
  | [b], a, hev, _ => by
    simp only [List.consecutivePairs_cons_cons, List.consecutivePairs_singleton,
      List.length_singleton] at hev
    exact absurd hev (by decide)
  | b :: c :: rest, a, hev, x => by
    simp only [List.consecutivePairs_cons_cons, List.length_cons] at hev
    have hev' : Even (c :: rest).consecutivePairs.length := by
      rcases hev with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    have ih := degree_splitParity_consecutivePairs_cons rest c hev' x
    simp only [List.consecutivePairs_cons_cons, splitParity, degree_cons, ends,
      List.getLast_cons (List.cons_ne_nil c rest),
      List.getLast_cons (List.cons_ne_nil b (c :: rest))] at ih ⊢
    omega

/-- Splitting an even-length Euler circuit by alternating edge parity produces two edge lists with
equal degree at every vertex, each equal to half the original degree. -/
theorem degree_splitParity_of_isEulerCircuit {α : Type*} [DecidableEq α]
    {H : List (α × α)} {u : α} {w : List α}
    (hw : IsEulerCircuit H u w) (hev : Even H.length) (x : α) :
    2 * degree (splitParity w.consecutivePairs).1 x = degree H x ∧
    2 * degree (splitParity w.consecutivePairs).2 x = degree H x := by
  obtain ⟨w', rfl⟩ := List.head?_eq_some_iff.mp hw.head
  have hlast : (u :: w').getLast (List.cons_ne_nil _ _) = u :=
    Option.some.inj ((List.getLast?_eq_some_getLast _).symm.trans hw.getLast)
  have hlen : (u :: w').consecutivePairs.length = H.length := by
    have := hw.perm.length_eq
    simpa using this
  have heq := degree_splitParity_consecutivePairs_cons w' u (hlen ▸ hev) x
  rw [hlast] at heq
  have hdeg_eq : degree (splitParity (u :: w').consecutivePairs).1 x =
      degree (splitParity (u :: w').consecutivePairs).2 x := by omega
  have hsum : degree (splitParity (u :: w').consecutivePairs).1 x +
      degree (splitParity (u :: w').consecutivePairs).2 x = degree H x := by
    rw [← degree_append,
      degree_eq_of_perm (((perm_splitParity _).map undirected).trans hw.perm)]
  omega

/-! ### Reachability and Connected Component Extraction -/

/-- Initial reachability bitmask on `0, …, n - 1` with only `u` marked. -/
@[expose] def initReachMask (n u : ℕ) : List Bool :=
  (List.range n).map fun v => decide (v = u)

/-- One BFS-style reachability expansion step along undirected edges of `H`. -/
@[expose] def expandReachMask (n : ℕ) (H : List (ℕ × ℕ)) (mask : List Bool) : List Bool :=
  (List.range n).map fun v =>
    mask.getD v false ||
      H.any fun e => (decide (e.1 = v) && mask.getD e.2 false) ||
        (decide (e.2 = v) && mask.getD e.1 false)

/-- Boolean reachability mask from `u` in multigraph `H` on vertices `0, …, n - 1`. -/
@[expose] def reachableMask (n : ℕ) (H : List (ℕ × ℕ)) (u : ℕ) : List Bool :=
  (expandReachMask n H)^[n] (initReachMask n u)

private lemma length_initReachMask (n u : ℕ) : (initReachMask n u).length = n := by
  simp [initReachMask]

private lemma length_expandReachMask (n : ℕ) (H : List (ℕ × ℕ)) (mask : List Bool) :
    (expandReachMask n H mask).length = n := by
  simp [expandReachMask]

private lemma getD_initReachMask (n u v : ℕ) :
    (initReachMask n u).getD v false = (decide (v < n) && decide (v = u)) := by
  rw [initReachMask, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : v < n
  · rw [List.getElem?_range h]; simp [h]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [h]

private lemma getD_expandReachMask (n : ℕ) (H : List (ℕ × ℕ)) (mask : List Bool) (v : ℕ) :
    (expandReachMask n H mask).getD v false =
      if v < n then
        mask.getD v false ||
          H.any fun e => (decide (e.1 = v) && mask.getD e.2 false) ||
            (decide (e.2 = v) && mask.getD e.1 false)
      else false := by
  rw [expandReachMask, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : v < n
  · rw [List.getElem?_range h]; simp [h]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [h]

private lemma expandReachMask_mono (n : ℕ) (H : List (ℕ × ℕ)) (mask : List Bool)
    (hdom : ∀ v, mask.getD v false = true → v < n) {v : ℕ}
    (hv : mask.getD v false = true) :
    (expandReachMask n H mask).getD v false = true := by
  rw [getD_expandReachMask, ite_eq_left (hdom v hv), hv]
  rfl

private lemma iter_expandReachMask_sound (n : ℕ) (H : List (ℕ × ℕ)) (u : ℕ) :
    ∀ k v, ((expandReachMask n H)^[k] (initReachMask n u)).getD v false = true →
      v < n ∧ Relation.EqvGen (fun a b => (a, b) ∈ H) v u
  | 0, v, hv => by
    simp only [Function.iterate_zero, id_eq, getD_initReachMask, Bool.and_eq_true,
      decide_eq_true_eq] at hv
    exact ⟨hv.1, hv.2 ▸ .refl v⟩
  | k + 1, v, hv => by
    rw [Function.iterate_succ_apply'] at hv
    rw [getD_expandReachMask] at hv
    split_ifs at hv with hvn
    · simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with hprev | ⟨⟨a, b⟩, hab, ⟨rfl, hb⟩ | ⟨rfl, ha⟩⟩
      · exact iter_expandReachMask_sound n H u k v hprev
      · exact ⟨hvn, .trans _ _ _ (.rel _ _ hab) (iter_expandReachMask_sound n H u k b hb).2⟩
      · exact ⟨hvn, .trans _ _ _ (.symm _ _ (.rel _ _ hab))
          (iter_expandReachMask_sound n H u k a ha).2⟩

private lemma iter_expandReachMask_mono_le (n : ℕ) (H : List (ℕ × ℕ)) (u : ℕ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {v : ℕ}
    (hv : ((expandReachMask n H)^[k₁] (initReachMask n u)).getD v false = true) :
    ((expandReachMask n H)^[k₂] (initReachMask n u)).getD v false = true := by
  induction hk with
  | refl => exact hv
  | @step m _ ih =>
    rw [Function.iterate_succ_apply']
    exact expandReachMask_mono n H _ (fun w hw => (iter_expandReachMask_sound n H u m w hw).1) ih

private lemma iter_expandReachMask_fixed (n : ℕ) (H : List (ℕ × ℕ)) (u : ℕ)
    (hu : u < n) :
    ∃ k ≤ n, expandReachMask n H ((expandReachMask n H)^[k] (initReachMask n u)) =
      (expandReachMask n H)^[k] (initReachMask n u) := by
  let S : ℕ → Finset ℕ := fun k =>
    (Finset.range n).filter fun v =>
      ((expandReachMask n H)^[k] (initReachMask n u)).getD v false = true
  have hSmono : ∀ k, S k ⊆ S (k + 1) := by
    intro k v hv
    simp only [S, Finset.mem_filter, Finset.mem_range] at hv ⊢
    exact ⟨hv.1, iter_expandReachMask_mono_le n H u (Nat.le_succ k) hv.2⟩
  have hS0 : 1 ≤ (S 0).card := Finset.card_pos.mpr ⟨u, by
    simp only [S, Finset.mem_filter, Finset.mem_range, Function.iterate_zero, id_eq,
      getD_initReachMask, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hu, hu, trivial⟩⟩
  have hex : ∃ k < n, S k = S (k + 1) := by
    by_contra hall
    push Not at hall
    have hcard : ∀ k ≤ n, k + 1 ≤ (S k).card := by
      intro k hk
      induction k with
      | zero => exact hS0
      | succ k ih =>
        have hlt : S k ⊂ S (k + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hSmono k, hall k (by omega)⟩
        have := Finset.card_lt_card hlt
        have := ih (by omega)
        omega
    have hSn := hcard n le_rfl
    have hle : (S n).card ≤ n := by
      simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.range n))
    omega
  obtain ⟨k, hkn, hSeq⟩ := hex
  refine ⟨k, Nat.le_of_lt hkn, ?_⟩
  apply List.ext_getElem
  · rw [length_expandReachMask]
    cases k with
    | zero => exact (length_initReachMask n u).symm
    | succ k' => rw [Function.iterate_succ_apply', length_expandReachMask]
  · intro i hi1 hi2
    have hi : i < n := by rwa [length_expandReachMask] at hi1
    have hmem : i ∈ S (k + 1) ↔ i ∈ S k := by rw [← hSeq]
    simp only [S, Finset.mem_filter, Finset.mem_range, hi, true_and,
      Function.iterate_succ_apply'] at hmem
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hmem
    exact Bool.eq_iff_iff.mpr (by simpa using hmem)

private lemma reachableMask_iff {n u : ℕ} {H : List (ℕ × ℕ)} (hu : u < n)
    (hH : ∀ e ∈ H, e.1 < n ∧ e.2 < n) (v : ℕ) :
    (reachableMask n H u).getD v false = true ↔
      v < n ∧ Relation.EqvGen (fun a b => (a, b) ∈ H) v u := by
  constructor
  · exact iter_expandReachMask_sound n H u n v
  · rintro ⟨hvn, hreach⟩
    obtain ⟨k, hkn, hfix⟩ := iter_expandReachMask_fixed n H u hu
    have hclosed : ∀ a b, Relation.EqvGen (fun x y => (x, y) ∈ H) a b →
        (((expandReachMask n H)^[k] (initReachMask n u)).getD a false = true ↔
          ((expandReachMask n H)^[k] (initReachMask n u)).getD b false = true) := by
      intro a b hab
      induction hab with
      | rel x y hxy =>
        have hx := (hH _ hxy).1
        have hy := (hH _ hxy).2
        constructor
        · intro hxm
          rw [← hfix, getD_expandReachMask, ite_eq_left hy]
          simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact Or.inr ⟨(x, y), hxy, Or.inr ⟨rfl, hxm⟩⟩
        · intro hym
          rw [← hfix, getD_expandReachMask, ite_eq_left hx]
          simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact Or.inr ⟨(x, y), hxy, Or.inl ⟨rfl, hym⟩⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hu_in : ((expandReachMask n H)^[k] (initReachMask n u)).getD u false = true :=
      iter_expandReachMask_mono_le n H u (Nat.zero_le k) (by
        simp only [Function.iterate_zero, id_eq, getD_initReachMask, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨hu, trivial⟩)
    exact iter_expandReachMask_mono_le n H u hkn ((hclosed v u hreach).mpr hu_in)

private lemma eqvGen_filter_reachableMask_aux {n u : ℕ} {H : List (ℕ × ℕ)} (hu : u < n)
    (hH : ∀ e ∈ H, e.1 < n ∧ e.2 < n) {a b : ℕ}
    (hab : Relation.EqvGen (fun x y => (x, y) ∈ H) a b)
    (hbu : Relation.EqvGen (fun x y => (x, y) ∈ H) b u) :
    Relation.EqvGen (fun x y => (x, y) ∈ H.filter fun e => (reachableMask n H u).getD e.1 false)
      a b := by
  induction hab with
  | rel x y hxy =>
    have hxu : Relation.EqvGen (fun p q => (p, q) ∈ H) x u := .trans _ _ _ (.rel _ _ hxy) hbu
    have hxm : (reachableMask n H u).getD x false = true :=
      (reachableMask_iff hu hH x).mpr ⟨(hH _ hxy).1, hxu⟩
    exact .rel _ _ (List.mem_filter.mpr ⟨hxy, hxm⟩)
  | refl => exact .refl _
  | @symm x y hxy ih =>
    have hyu : Relation.EqvGen (fun p q => (p, q) ∈ H) y u :=
      .trans _ _ _ (.symm _ _ hxy) hbu
    exact .symm _ _ (ih hyu)
  | @trans x y z hxy hyz ih1 ih2 =>
    have hyu : Relation.EqvGen (fun p q => (p, q) ∈ H) y u := .trans _ _ _ hyz hbu
    exact .trans _ _ _ (ih1 hyu) (ih2 hbu)

private lemma eqvGen_filter_reachableMask {n u : ℕ} {H : List (ℕ × ℕ)} (hu : u < n)
    (hH : ∀ e ∈ H, e.1 < n ∧ e.2 < n) {v : ℕ}
    (hv : Relation.EqvGen (fun a b => (a, b) ∈ H) v u) :
    Relation.EqvGen (fun a b => (a, b) ∈ H.filter fun e => (reachableMask n H u).getD e.1 false)
      v u :=
  eqvGen_filter_reachableMask_aux hu hH hv (.refl u)

private lemma degree_filter_reachableMask {n u : ℕ} {H : List (ℕ × ℕ)} (hu : u < n)
    (hH : ∀ e ∈ H, e.1 < n ∧ e.2 < n) (v : ℕ) :
    let mask := reachableMask n H u
    let comp := H.filter fun e => mask.getD e.1 false
    let rest := H.filter fun e => !(mask.getD e.1 false)
    degree comp v = (if mask.getD v false then degree H v else 0) ∧
    degree rest v = (if mask.getD v false then 0 else degree H v) := by
  intro mask comp rest
  have hcompat : ∀ e ∈ H, mask.getD e.1 false = mask.getD e.2 false := by
    intro ⟨a, b⟩ hab
    apply Bool.eq_iff_iff.mpr
    rw [reachableMask_iff hu hH a, reachableMask_iff hu hH b]
    have ha := (hH _ hab).1
    have hb := (hH _ hab).2
    exact ⟨fun ⟨_, h⟩ => ⟨hb, .trans _ _ _ (.symm _ _ (.rel _ _ hab)) h⟩,
      fun ⟨_, h⟩ => ⟨ha, .trans _ _ _ (.rel _ _ hab) h⟩⟩
  have h1 : ∀ (L : List (ℕ × ℕ)), (∀ e ∈ L, mask.getD e.1 false = mask.getD e.2 false) →
      degree (L.filter fun e => mask.getD e.1 false) v =
        (if mask.getD v false then degree L v else 0) ∧
      degree (L.filter fun e => !(mask.getD e.1 false)) v =
        (if mask.getD v false then 0 else degree L v) := by
    intro L hL
    induction L with
    | nil => simp [degree]
    | cons e L ih =>
      obtain ⟨ih1, ih2⟩ := ih fun f hf => hL f (List.mem_cons_of_mem e hf)
      have he := hL e List.mem_cons_self
      cases hm : mask.getD e.1 false
      · have hm2 : mask.getD e.2 false = false := he.symm.trans hm
        simp only [List.filter_cons, hm, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          degree_cons, ih1, ih2]
        cases hmv : mask.getD v false
        · simp
        · have hne1 : v ≠ e.1 := fun h => by rw [h, hm] at hmv; cases hmv
          have hne2 : v ≠ e.2 := fun h => by rw [h, hm2] at hmv; cases hmv
          simp [ends, hne1, hne2]
      · have hm2 : mask.getD e.2 false = true := he.symm.trans hm
        simp only [List.filter_cons, hm, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
          degree_cons, ih1, ih2]
        cases hmv : mask.getD v false
        · have hne1 : v ≠ e.1 := fun h => by rw [h, hm] at hmv; cases hmv
          have hne2 : v ≠ e.2 := fun h => by rw [h, hm2] at hmv; cases hmv
          simp [ends, hne1, hne2]
        · simp
  exact h1 H hcompat

private lemma perm_filter_partition {α : Type*} (p : α → Bool) (L : List α) :
    ((L.filter p) ++ (L.filter fun x => !(p x))).Perm L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact List.perm_middle.trans (ih.cons a)
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons a

private lemma even_length_of_degree_zero_or_four {n : ℕ} {H : List (ℕ × ℕ)}
    (hH : ∀ e ∈ H, e.1 < n ∧ e.2 < n)
    (hdeg : ∀ v, degree H v = 0 ∨ degree H v = 4) : Even H.length := by
  have hsum := sum_map_degree (H := H) (V := List.range n) List.nodup_range fun e he => by
    have := hH e he
    simp [this.1, this.2]
  have hdvd : 4 ∣ ((List.range n).map (degree H)).sum := by
    have haux : ∀ L : List ℕ, (∀ v ∈ L, 4 ∣ degree H v) → 4 ∣ (L.map (degree H)).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons a L ih =>
        rw [List.map_cons, List.sum_cons]
        exact Nat.dvd_add (hL a List.mem_cons_self)
          (ih fun v hv => hL v (List.mem_cons_of_mem a hv))
    refine haux (List.range n) fun v _ => ?_
    rcases hdeg v with h0 | h4
    · rw [h0]; exact dvd_zero 4
    · rw [h4]
  rw [hsum] at hdvd
  obtain ⟨k, hk⟩ := hdvd
  exact ⟨k, by omega⟩

/-! ### Component-by-Component `4`-Regular `2`-Factorization -/

/-- One vertex step of `decompose4RegularList`: if `u` still has incident edges in `rem`, extract
its connected component, compute an Euler circuit via Hierholzer's algorithm, and split its edges by
alternating parity into `H₁` and `H₂`. -/
@[expose] def decompose4Step (n : ℕ) (acc : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) (u : ℕ) :
    List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) :=
  let (rem, h1, h2) := acc
  if rem.any (touches u) then
    let mask := reachableMask n rem u
    let comp := rem.filter fun e => mask.getD e.1 false
    let rest := rem.filter fun e => !(mask.getD e.1 false)
    let w := eulerCircuit comp u
    let p := splitParity w.consecutivePairs
    (rest, h1 ++ p.1, h2 ++ p.2)
  else
    (rem, h1, h2)

/-- Decompose a `4`-regular multigraph `H` on vertices `0, …, n - 1` (loops and parallel edges
allowed) into two edge-disjoint `2`-regular spanning sub-multigraphs. -/
@[expose] def decompose4RegularList (n : ℕ) (H : List (ℕ × ℕ)) :
    List (ℕ × ℕ) × List (ℕ × ℕ) :=
  let res := (List.range n).foldl (decompose4Step n) (H, [], [])
  (res.2.1, res.2.2)

private structure DecompInv (n : ℕ) (H : List (ℕ × ℕ)) (k : ℕ)
    (acc : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) : Prop where
  dom : ∀ e ∈ acc.1, e.1 < n ∧ e.2 < n
  cleared : ∀ v < k, degree acc.1 v = 0
  deg04 : ∀ v, degree acc.1 v = 0 ∨ degree acc.1 v = 4
  degEq : ∀ v, degree acc.2.1 v = degree acc.2.2 v
  degSum : ∀ v, degree acc.1 v + 2 * degree acc.2.1 v = degree H v
  perm : ((acc.1 ++ acc.2.1 ++ acc.2.2).map undirected).Perm (H.map undirected)

private lemma decompose4Step_preserves {n : ℕ} {H : List (ℕ × ℕ)} {k : ℕ} (hkn : k < n)
    {acc : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)} (hinv : DecompInv n H k acc) :
    DecompInv n H (k + 1) (decompose4Step n acc k) := by
  rcases acc with ⟨rem, h1, h2⟩
  dsimp only [decompose4Step]
  split_ifs with htouch
  · set mask := reachableMask n rem k
    set comp := rem.filter fun e => mask.getD e.1 false
    set rest := rem.filter fun e => !(mask.getD e.1 false)
    set w := eulerCircuit comp k
    set p := splitParity w.consecutivePairs
    have hcomp_dom : ∀ e ∈ comp, e.1 < n ∧ e.2 < n := fun e he =>
      hinv.dom e (List.mem_of_mem_filter he)
    have hrest_dom : ∀ e ∈ rest, e.1 < n ∧ e.2 < n := fun e he =>
      hinv.dom e (List.mem_of_mem_filter he)
    have hdeg_split : ∀ v,
        degree comp v = (if mask.getD v false then degree rem v else 0) ∧
        degree rest v = (if mask.getD v false then 0 else degree rem v) :=
      fun v => degree_filter_reachableMask hkn hinv.dom v
    have hcomp_deg04 : ∀ v, degree comp v = 0 ∨ degree comp v = 4 := by
      intro v
      rw [(hdeg_split v).1]
      split_ifs
      · exact hinv.deg04 v
      · exact Or.inl rfl
    have hcomp_even_deg : ∀ v, Even (degree comp v) := fun v => by
      rcases hcomp_deg04 v with h0 | h4
      · exact h0 ▸ ⟨0, rfl⟩
      · exact h4 ▸ ⟨2, rfl⟩
    have hcomp_conn : ∀ e ∈ comp, Relation.EqvGen (fun a b => (a, b) ∈ comp) e.1 k := by
      intro e he
      have hfilt := List.mem_filter.mp he
      have hreach := ((reachableMask_iff hkn hinv.dom e.1).mp hfilt.2).2
      exact eqvGen_filter_reachableMask hkn hinv.dom hreach
    have hw : IsEulerCircuit comp k w := isEulerCircuit_eulerCircuit hcomp_even_deg hcomp_conn
    have hcomp_even_len : Even comp.length :=
      even_length_of_degree_zero_or_four hcomp_dom hcomp_deg04
    have hp_deg : ∀ v, 2 * degree p.1 v = degree comp v ∧ 2 * degree p.2 v = degree comp v :=
      fun v => degree_splitParity_of_isEulerCircuit hw hcomp_even_len v
    have hp_perm : ((p.1 ++ p.2).map undirected).Perm (comp.map undirected) :=
      ((perm_splitParity _).map undirected).trans hw.perm
    have hrem_perm : (comp ++ rest).Perm rem := perm_filter_partition _ rem
    refine ⟨hrest_dom, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rw [(hdeg_split v).2]
      by_cases hvk : v = k
      · subst hvk
        have hmk : mask.getD v false = true :=
          (reachableMask_iff hkn hinv.dom v).mpr ⟨hkn, .refl v⟩
        rw [hmk]; rfl
      · split_ifs
        · rfl
        · exact hinv.cleared v (by omega)
    · intro v
      rw [(hdeg_split v).2]
      split_ifs
      · exact Or.inl rfl
      · exact hinv.deg04 v
    · intro v
      have hdeq : degree h1 v = degree h2 v := hinv.degEq v
      have ⟨h1v, h2v⟩ := hp_deg v
      change degree (h1 ++ p.1) v = degree (h2 ++ p.2) v
      rw [degree_append, degree_append]
      omega
    · intro v
      have ⟨hc, hr⟩ := hdeg_split v
      have ⟨h1v, _⟩ := hp_deg v
      have hsum : degree rem v + 2 * degree h1 v = degree H v := hinv.degSum v
      change degree rest v + 2 * degree (h1 ++ p.1) v = degree H v
      rw [degree_append]
      cases hm : mask.getD v false
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hc hr; omega
      · simp only [hm, ↓reduceIte] at hc hr; omega
    · change ((rest ++ (h1 ++ p.1) ++ (h2 ++ p.2)).map undirected).Perm (H.map undirected)
      have h1perm : (rest ++ (h1 ++ p.1) ++ (h2 ++ p.2)).Perm
          ((p.1 ++ p.2) ++ rest ++ h1 ++ h2) := by
        rw [List.perm_iff_count]
        intro x
        simp only [List.count_append]
        omega
      have h2perm : (((p.1 ++ p.2) ++ rest ++ h1 ++ h2).map undirected).Perm
          ((comp ++ rest ++ h1 ++ h2).map undirected) := by
        simp only [List.map_append] at hp_perm ⊢
        exact ((hp_perm.append_right _).append_right _).append_right _
      have h3perm : ((comp ++ rest ++ h1 ++ h2).map undirected).Perm
          ((rem ++ h1 ++ h2).map undirected) := by
        have hm := hrem_perm.map undirected
        simp only [List.map_append] at hm ⊢
        exact (hm.append_right _).append_right _
      exact (h1perm.map undirected).trans (h2perm.trans (h3perm.trans hinv.perm))
  · refine ⟨hinv.dom, ?_, hinv.deg04, hinv.degEq, hinv.degSum, hinv.perm⟩
    intro v hv
    by_cases hvk : v = k
    · subst hvk
      have hnone : rem.find? (touches v) = none := by
        rw [List.find?_eq_none]
        intro e he hte
        exact htouch (List.any_eq_true.mpr ⟨e, he, hte⟩)
      exact degree_eq_zero_of_find?_eq_none hnone
    · exact hinv.cleared v (by omega)

/-- **Specification of `decompose4RegularList`**: if every edge of `H` has endpoints `< n` and
every vertex `< n` has degree `0` or `4`, then `(H₁, H₂) = decompose4RegularList n H` partitions
`H` up to orientation and satisfies `2 * degree H₁ v = degree H v` and
`2 * degree H₂ v = degree H v` for all `v`. -/
theorem decompose4RegularList_spec {n : ℕ} {H : List (ℕ × ℕ)}
    (hdom : ∀ e ∈ H, e.1 < n ∧ e.2 < n)
    (hdeg : ∀ v, degree H v = 0 ∨ degree H v = 4) :
    let (H₁, H₂) := decompose4RegularList n H
    ((H₁ ++ H₂).map undirected).Perm (H.map undirected) ∧
    (∀ v, 2 * degree H₁ v = degree H v) ∧
    (∀ v, 2 * degree H₂ v = degree H v) := by
  have hfold : ∀ k ≤ n, DecompInv n H k ((List.range k).foldl (decompose4Step n) (H, [], [])) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨hdom, fun v hv => by omega, hdeg, fun _ => rfl, fun v => by simp [degree],
        by simp⟩
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact decompose4Step_preserves (by omega) (ih (by omega))
  have hfinal := hfold n le_rfl
  set res := (List.range n).foldl (decompose4Step n) (H, [], [])
  have hrem_nil : res.1 = [] := by
    cases h : res.1 with
    | nil => rfl
    | cons e rest =>
      have he := hfinal.dom e (h ▸ List.mem_cons_self)
      have hz := hfinal.cleared e.1 he.1
      rw [h, degree_cons, ends] at hz
      simp at hz
  refine ⟨?_, ?_, ?_⟩
  · have hp := hfinal.perm
    rw [hrem_nil, List.nil_append] at hp
    exact hp
  · intro v
    have hs := hfinal.degSum v
    rw [hrem_nil] at hs
    simpa [degree] using hs
  · intro v
    have hs := hfinal.degSum v
    have he : degree res.2.1 v = degree res.2.2 v := hfinal.degEq v
    rw [hrem_nil, he] at hs
    simpa [degree] using hs

/-- Specialization of `decompose4RegularList_spec` to a `4`-regular multigraph on `0, …, n - 1`:
both output sub-multigraphs are `2`-regular spanning sub-multigraphs. -/
theorem decompose4RegularList_isTwoRegular {n : ℕ} {H : List (ℕ × ℕ)}
    (hdom : ∀ e ∈ H, e.1 < n ∧ e.2 < n)
    (hreg : ∀ v < n, degree H v = 4) :
    let (H₁, H₂) := decompose4RegularList n H
    ((H₁ ++ H₂).map undirected).Perm (H.map undirected) ∧
    (∀ v < n, degree H₁ v = 2) ∧
    (∀ v < n, degree H₂ v = 2) := by
  have hdeg04 : ∀ v, degree H v = 0 ∨ degree H v = 4 := by
    intro v
    by_cases hvn : v < n
    · exact Or.inr (hreg v hvn)
    · left
      apply degree_eq_zero_of_find?_eq_none
      rw [List.find?_eq_none]
      intro e he
      have := hdom e he
      simp only [touches, Bool.or_eq_true, decide_eq_true_eq, not_or]
      exact ⟨by omega, by omega⟩
  obtain ⟨hp, h1, h2⟩ := decompose4RegularList_spec hdom hdeg04
  refine ⟨hp, fun v hv => by have := h1 v; rw [hreg v hv] at this; omega,
    fun v hv => by have := h2 v; rw [hreg v hv] at this; omega⟩

/-- Sum of symmetric costs across an undirected-equivalent pair of edge lists is invariant. -/
theorem sum_map_eq_of_perm_undirected {α : Type*} {L₁ L₂ : List (α × α)}
    (hperm : (L₁.map undirected).Perm (L₂.map undirected))
    (c : α × α → ℕ) (hc : ∀ a b, c (a, b) = c (b, a)) :
    (L₁.map c).sum = (L₂.map c).sum := by
  let cs : Sym2 α → ℕ := Sym2.lift ⟨fun a b => c (a, b), hc⟩
  have hcomp : ∀ L : List (α × α), L.map c = (L.map undirected).map cs := by
    intro L
    rw [List.map_map]
    apply List.map_congr_left
    intro ⟨a, b⟩ _
    rfl
  rw [hcomp L₁, hcomp L₂]
  exact (hperm.map cs).sum_eq

/-- For any symmetric nonnegative edge cost `c`, the cheaper of the two `2`-regular spanning
sub-multigraphs returned by `decompose4RegularList` costs at most half the total cost of `H`. -/
theorem two_mul_min_cost_decompose4RegularList_le {n : ℕ} {H : List (ℕ × ℕ)}
    (hdom : ∀ e ∈ H, e.1 < n ∧ e.2 < n)
    (hreg : ∀ v < n, degree H v = 4)
    (c : ℕ × ℕ → ℕ) (hc : ∀ a b, c (a, b) = c (b, a)) :
    let (H₁, H₂) := decompose4RegularList n H
    2 * min (H₁.map c).sum (H₂.map c).sum ≤ (H.map c).sum := by
  have hspec := decompose4RegularList_isTwoRegular hdom hreg
  generalize hdec : decompose4RegularList n H = p at hspec ⊢
  rcases p with ⟨H₁, H₂⟩
  have hsum := sum_map_eq_of_perm_undirected hspec.1 c hc
  rw [List.map_append, List.sum_append] at hsum
  dsimp only
  omega

/-! ### Simple-Graph Corollary (`cor:4regularFactorization`, `main.tex:187-189`) -/

/-- Canonical edge list of a `SimpleGraph (Fin n)` with endpoints ordered `i < j`. -/
@[expose] def simpleGraphToEdgeList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (ℕ × ℕ) :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun j =>
      if h : i < j ∧ j < n then decide (G.Adj ⟨i, by omega⟩ ⟨j, h.2⟩) else false).map
      fun j => (i, j)

private lemma mem_simpleGraphToEdgeList_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a b : ℕ) :
    (a, b) ∈ simpleGraphToEdgeList G ↔
      ∃ (ha : a < n) (hb : b < n), a < b ∧ G.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp only [simpleGraphToEdgeList, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hcond⟩, rfl, rfl⟩
    split_ifs at hcond with h
    · exact ⟨hi, hj, h.1, of_decide_eq_true hcond⟩
  · rintro ⟨ha, hb, hab, hadj⟩
    refine ⟨a, ha, b, ⟨hb, ?_⟩, rfl, rfl⟩
    rw [dite_eq_left ⟨hab, hb⟩, decide_eq_true hadj]

private lemma nodup_undirected_simpleGraphToEdgeList {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ((simpleGraphToEdgeList G).map undirected).Nodup := by
  have h1 : (simpleGraphToEdgeList G).Nodup := by
    rw [simpleGraphToEdgeList]
    refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
    · exact (List.nodup_range.filter _).map fun j₁ j₂ h => (Prod.mk.inj h).2
    · exact List.nodup_range.imp_of_mem fun {i₁ i₂} _ _ hne e he1 he2 => by
        simp only [List.mem_map, List.mem_filter, List.mem_range] at he1 he2
        obtain ⟨_, _, rfl⟩ := he1
        obtain ⟨_, _, heq⟩ := he2
        exact hne (Prod.mk.inj heq).1.symm
  rw [List.nodup_map_iff_inj_on h1]
  intro ⟨a₁, b₁⟩ h1m ⟨a₂, b₂⟩ h2m heq
  obtain ⟨_, _, hab1, _⟩ := (mem_simpleGraphToEdgeList_iff G a₁ b₁).mp h1m
  obtain ⟨_, _, hab2, _⟩ := (mem_simpleGraphToEdgeList_iff G a₂ b₂).mp h2m
  simp only [undirected_mk, Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · omega

private lemma degree_simpleGraphToEdgeList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    degree (simpleGraphToEdgeList G) v.1 = G.degree v := by
  have hnodup := nodup_undirected_simpleGraphToEdgeList G
  have hnodupE : (simpleGraphToEdgeList G).Nodup := List.Nodup.of_map undirected hnodup
  have hno_loop : ∀ e ∈ simpleGraphToEdgeList G, e.1 ≠ e.2 := by
    intro ⟨a, b⟩ he
    obtain ⟨_, _, hab, _⟩ := (mem_simpleGraphToEdgeList_iff G a b).mp he
    omega
  have hdeg_eq_filter :
      degree (simpleGraphToEdgeList G) v.1 =
        ((simpleGraphToEdgeList G).filter fun e => touches v.1 e).length := by
    have haux : ∀ L : List (ℕ × ℕ), (∀ e ∈ L, e.1 ≠ e.2) →
        degree L v.1 = (L.filter fun e => touches v.1 e).length := by
      intro L hL
      induction L with
      | nil => simp [degree]
      | cons e L ih =>
        have hne := hL e List.mem_cons_self
        have ih' := ih fun f hf => hL f (List.mem_cons_of_mem e hf)
        rw [degree_cons, List.filter_cons, ih']
        by_cases h1 : v.1 = e.1
        · have h2 : v.1 ≠ e.2 := h1 ▸ hne
          have ht : touches v.1 e = true := by simp [touches, h1]
          have he1 : ends v.1 e = 1 := by
            dsimp only [ends]
            split_ifs; omega
          rw [ht, he1]
          simp only [↓reduceIte, List.length_cons]
          omega
        · by_cases h2 : v.1 = e.2
          · have ht : touches v.1 e = true := by simp [touches, h2]
            have he1 : ends v.1 e = 1 := by
              dsimp only [ends]
              split_ifs; omega
            rw [ht, he1]
            simp only [↓reduceIte, List.length_cons]
            omega
          · have ht : touches v.1 e = false := by simp [touches, h1, h2]
            have he0 : ends v.1 e = 0 := by
              dsimp only [ends]
              split_ifs; omega
            rw [ht, he0]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact haux _ hno_loop
  rw [hdeg_eq_filter, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← List.toFinset_card_of_nodup (hnodupE.filter _)]
  refine Finset.card_bij (fun e he => ⟨other v.1 e, ?_⟩) ?_ ?_ ?_
  · have hmem := List.mem_filter.mp (List.mem_toFinset.mp he)
    obtain ⟨ha, hb, _, _⟩ := (mem_simpleGraphToEdgeList_iff G e.1 e.2).mp hmem.1
    dsimp only [other]
    split_ifs <;> assumption
  · intro e he
    have hmem := List.mem_filter.mp (List.mem_toFinset.mp he)
    obtain ⟨ha, hb, _, hadj⟩ := (mem_simpleGraphToEdgeList_iff G e.1 e.2).mp hmem.1
    simp only [SimpleGraph.mem_neighborFinset, touches, Bool.or_eq_true,
      decide_eq_true_eq] at hmem ⊢
    by_cases h1 : v.1 = e.1
    · have hv : v = ⟨e.1, ha⟩ := Fin.ext h1
      simpa only [hv, other, h1, ↓reduceIte] using hadj
    · have h2 : v.1 = e.2 := hmem.2.resolve_left h1
      have hv : v = ⟨e.2, hb⟩ := Fin.ext h2
      have hne21 : e.2 ≠ e.1 := fun h => h1 (h2.trans h)
      simpa only [hv, other, hne21, ↓reduceIte] using hadj.symm
  · intro e₁ he₁ e₂ he₂ heq
    have hm1 := List.mem_filter.mp (List.mem_toFinset.mp he₁)
    have hm2 := List.mem_filter.mp (List.mem_toFinset.mp he₂)
    have hoth : other v.1 e₁ = other v.1 e₂ := congrArg Fin.val heq
    have hu1 := undirected_eq_of_touches hm1.2
    have hu2 := undirected_eq_of_touches hm2.2
    have hund : undirected e₁ = undirected e₂ := by rw [hu1, hoth, ← hu2]
    exact (List.nodup_map_iff_inj_on hnodupE).mp hnodup e₁ hm1.1 e₂ hm2.1 hund
  · intro w hw
    have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G _ _).mp hw
    have hne : v.1 ≠ w.1 := fun h => G.loopless.irrefl v (Fin.ext h ▸ hadj)
    by_cases hlt : v.1 < w.1
    · refine ⟨(v.1, w.1), List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨(mem_simpleGraphToEdgeList_iff G v.1 w.1).mpr ⟨v.2, w.2, hlt, hadj⟩,
          by simp [touches]⟩), ?_⟩
      ext; simp [other]
    · refine ⟨(w.1, v.1), List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨(mem_simpleGraphToEdgeList_iff G w.1 v.1).mpr ⟨w.2, v.2, by omega, hadj.symm⟩,
          by simp [touches]⟩), ?_⟩
      ext; simp [other, hne]

/-- Convert a list of undirected pairs on `0, …, n - 1` into a `SimpleGraph (Fin n)`. -/
@[expose] def edgeListToSimpleGraph (n : ℕ) (L : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ s(u.1, v.1) ∈ L.map undirected
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma degree_edgeListToSimpleGraph {n : ℕ} {L : List (ℕ × ℕ)}
    (hdom : ∀ e ∈ L, e.1 < n ∧ e.2 < n)
    (hno_loop : ∀ e ∈ L, e.1 ≠ e.2)
    (hnodup : (L.map undirected).Nodup)
    (v : Fin n) [DecidableRel (edgeListToSimpleGraph n L).Adj] :
    (edgeListToSimpleGraph n L).degree v = degree L v.1 := by
  have hnodupE : L.Nodup := List.Nodup.of_map undirected hnodup
  have hdeg_eq_filter :
      degree L v.1 = (L.filter fun e => touches v.1 e).length := by
    have haux : ∀ M : List (ℕ × ℕ), (∀ e ∈ M, e.1 ≠ e.2) →
        degree M v.1 = (M.filter fun e => touches v.1 e).length := by
      intro M hM
      induction M with
      | nil => simp [degree]
      | cons e M ih =>
        have hne := hM e List.mem_cons_self
        have ih' := ih fun f hf => hM f (List.mem_cons_of_mem e hf)
        rw [degree_cons, List.filter_cons, ih']
        by_cases h1 : v.1 = e.1
        · have h2 : v.1 ≠ e.2 := h1 ▸ hne
          have ht : touches v.1 e = true := by simp [touches, h1]
          have he1 : ends v.1 e = 1 := by
            dsimp only [ends]
            split_ifs; omega
          rw [ht, he1]
          simp only [↓reduceIte, List.length_cons]
          omega
        · by_cases h2 : v.1 = e.2
          · have ht : touches v.1 e = true := by simp [touches, h2]
            have he1 : ends v.1 e = 1 := by
              dsimp only [ends]
              split_ifs; omega
            rw [ht, he1]
            simp only [↓reduceIte, List.length_cons]
            omega
          · have ht : touches v.1 e = false := by simp [touches, h1, h2]
            have he0 : ends v.1 e = 0 := by
              dsimp only [ends]
              split_ifs; omega
            rw [ht, he0]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact haux L hno_loop
  rw [hdeg_eq_filter, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← List.toFinset_card_of_nodup (hnodupE.filter _)]
  symm
  refine Finset.card_bij (fun e he => ⟨other v.1 e, ?_⟩) ?_ ?_ ?_
  · have hmem := List.mem_filter.mp (List.mem_toFinset.mp he)
    have hd := hdom e hmem.1
    dsimp only [other]
    split_ifs <;> [exact hd.2; exact hd.1]
  · intro e he
    have hmem := List.mem_filter.mp (List.mem_toFinset.mp he)
    have hne := hno_loop e hmem.1
    rw [SimpleGraph.mem_neighborFinset]
    change v ≠ ⟨other v.1 e, _⟩ ∧ s(v.1, other v.1 e) ∈ L.map undirected
    refine ⟨?_, ?_⟩
    · intro hEq
      have hv := congrArg Fin.val hEq
      dsimp only [other] at hv
      split_ifs at hv with h1
      · exact hne (h1.symm.trans hv)
      · simp only [touches, Bool.or_eq_true, decide_eq_true_eq] at hmem
        exact hne (hv.symm.trans (hmem.2.resolve_left h1))
    · rw [← undirected_mk, ← undirected_eq_of_touches hmem.2]
      exact List.mem_map_of_mem hmem.1
  · intro e₁ he₁ e₂ he₂ heq
    have hm1 := List.mem_filter.mp (List.mem_toFinset.mp he₁)
    have hm2 := List.mem_filter.mp (List.mem_toFinset.mp he₂)
    have hoth : other v.1 e₁ = other v.1 e₂ := congrArg Fin.val heq
    have hund : undirected e₁ = undirected e₂ := by
      rw [undirected_eq_of_touches hm1.2, hoth, ← undirected_eq_of_touches hm2.2]
    exact (List.nodup_map_iff_inj_on hnodupE).mp hnodup e₁ hm1.1 e₂ hm2.1 hund
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    obtain ⟨hne, hmem⟩ := hw
    obtain ⟨e, heL, heu⟩ := List.mem_map.mp hmem
    simp only [undirected, Sym2.eq_iff] at heu
    have ht : touches v.1 e = true := by
      simp only [touches, Bool.or_eq_true, decide_eq_true_eq]
      rcases heu with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
    refine ⟨e, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨heL, ht⟩), ?_⟩
    ext
    dsimp only [other]
    rcases heu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1.symm, h2]
    · split_ifs with h
      · exact absurd (Fin.ext (h.trans h1)) hne
      · exact h1

/-- **Corollary (`cor:4regularFactorization`, `main.tex:187-189`)**: any `4`-regular finite simple
graph `G` decomposes into two edge-disjoint `2`-regular spanning subgraphs `G₁, G₂` (`G₁ ⊔ G₂ = G`,
`Disjoint G₁ G₂`). -/
theorem corollary_4regularFactorization {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) :
    ∃ G₁ G₂ : SimpleGraph (Fin n),
      G₁ ⊔ G₂ = G ∧ Disjoint G₁ G₂ ∧
      (∀ [DecidableRel G₁.Adj], G₁.IsRegularOfDegree 2) ∧
      (∀ [DecidableRel G₂.Adj], G₂.IsRegularOfDegree 2) := by
  classical
  let H := simpleGraphToEdgeList G
  have hdom : ∀ e ∈ H, e.1 < n ∧ e.2 < n := fun ⟨a, b⟩ he => by
    obtain ⟨ha, hb, _, _⟩ := (mem_simpleGraphToEdgeList_iff G a b).mp he
    exact ⟨ha, hb⟩
  have hdeg4 : ∀ v < n, degree H v = 4 := fun v hv => by
    simpa [H] using (degree_simpleGraphToEdgeList G ⟨v, hv⟩).trans (hreg ⟨v, hv⟩)
  obtain ⟨hperm, hdeg1, hdeg2⟩ := decompose4RegularList_isTwoRegular hdom hdeg4
  let H₁ := (decompose4RegularList n H).1
  let H₂ := (decompose4RegularList n H).2
  have hnodupH : (H.map undirected).Nodup := nodup_undirected_simpleGraphToEdgeList G
  have hnodup12 : ((H₁ ++ H₂).map undirected).Nodup := hperm.nodup_iff.mpr hnodupH
  rw [List.map_append, List.nodup_append] at hnodup12
  obtain ⟨hnodup1, hnodup2, hdisj12⟩ := hnodup12
  have hdom_of_mem : ∀ e ∈ H₁ ++ H₂, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
    intro e he
    have hm : undirected e ∈ H.map undirected := hperm.subset (List.mem_map_of_mem he)
    obtain ⟨f, hfH, hfe⟩ := List.mem_map.mp hm
    obtain ⟨ha, hb, hab, _⟩ := (mem_simpleGraphToEdgeList_iff G f.1 f.2).mp hfH
    simp only [undirected, Sym2.eq_iff] at hfe
    rcases hfe with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega, by omega⟩
  let G₁ := edgeListToSimpleGraph n H₁
  let G₂ := edgeListToSimpleGraph n H₂
  refine ⟨G₁, G₂, ?_, ?_, ?_, ?_⟩
  · ext u v
    simp only [SimpleGraph.sup_adj, G₁, G₂, edgeListToSimpleGraph]
    constructor
    · rintro (⟨hne, hm⟩ | ⟨hne, hm⟩)
      · have hmH : s(u.1, v.1) ∈ H.map undirected :=
          hperm.subset (by rw [List.map_append]; exact List.mem_append_left _ hm)
        obtain ⟨⟨a, b⟩, hab, heq⟩ := List.mem_map.mp hmH
        obtain ⟨ha, hb, _, hadj⟩ := (mem_simpleGraphToEdgeList_iff G a b).mp hab
        simp only [undirected_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu : u = ⟨a, ha⟩ := Fin.ext h1.symm
          have hv : v = ⟨b, hb⟩ := Fin.ext h2.symm
          rwa [hu, hv]
        · have hu : u = ⟨b, hb⟩ := Fin.ext h2.symm
          have hv : v = ⟨a, ha⟩ := Fin.ext h1.symm
          rw [hu, hv]; exact hadj.symm
      · have hmH : s(u.1, v.1) ∈ H.map undirected :=
          hperm.subset (by rw [List.map_append]; exact List.mem_append_right _ hm)
        obtain ⟨⟨a, b⟩, hab, heq⟩ := List.mem_map.mp hmH
        obtain ⟨ha, hb, _, hadj⟩ := (mem_simpleGraphToEdgeList_iff G a b).mp hab
        simp only [undirected_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu : u = ⟨a, ha⟩ := Fin.ext h1.symm
          have hv : v = ⟨b, hb⟩ := Fin.ext h2.symm
          rwa [hu, hv]
        · have hu : u = ⟨b, hb⟩ := Fin.ext h2.symm
          have hv : v = ⟨a, ha⟩ := Fin.ext h1.symm
          rw [hu, hv]; exact hadj.symm
    · intro hadj
      have hne : u ≠ v := G.ne_of_adj hadj
      have hne_val : u.1 ≠ v.1 := fun h => hne (Fin.ext h)
      have hmH : s(u.1, v.1) ∈ H.map undirected := by
        by_cases hlt : u.1 < v.1
        · exact List.mem_map.mpr ⟨(u.1, v.1),
            (mem_simpleGraphToEdgeList_iff G u.1 v.1).mpr ⟨u.2, v.2, hlt, hadj⟩, rfl⟩
        · exact List.mem_map.mpr ⟨(v.1, u.1),
            (mem_simpleGraphToEdgeList_iff G v.1 u.1).mpr ⟨v.2, u.2, by omega, hadj.symm⟩,
            by simp [undirected, Sym2.eq_swap]⟩
      have hm12 := hperm.symm.subset hmH
      rw [List.map_append, List.mem_append] at hm12
      rcases hm12 with hm1 | hm2
      · exact Or.inl ⟨hne, hm1⟩
      · exact Or.inr ⟨hne, hm2⟩
  · rw [disjoint_iff]
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, G₁, G₂, edgeListToSimpleGraph,
      iff_false]
    rintro ⟨⟨_, hm1⟩, ⟨_, hm2⟩⟩
    exact hdisj12 _ hm1 _ hm2 rfl
  · intro _ v
    have hd := degree_edgeListToSimpleGraph
      (fun e he => let h := hdom_of_mem e (List.mem_append_left _ he); ⟨h.1, h.2.1⟩)
      (fun e he => (hdom_of_mem e (List.mem_append_left _ he)).2.2) hnodup1 v
    exact hd.trans (hdeg1 v.1 v.2)
  · intro _ v
    have hd := degree_edgeListToSimpleGraph
      (fun e he => let h := hdom_of_mem e (List.mem_append_right _ he); ⟨h.1, h.2.1⟩)
      (fun e he => (hdom_of_mem e (List.mem_append_right _ he)).2.2) hnodup2 v
    exact hd.trans (hdeg2 v.1 v.2)

/-! ### Padding a Sub-`4`-Regular Multigraph to `4`-Regularity (`Appendix~\ref{sec:deg4}`) -/

/-- Pair consecutive elements of a list into undirected edges. -/
@[expose] def pairUp {α : Type*} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: pairUp rest
  | _ => []

private lemma degree_pairUp {α : Type*} [DecidableEq α] :
    ∀ (L : List α), Even L.length → ∀ x : α, degree (pairUp L) x = L.count x
  | [], _, x => by simp [pairUp, degree]
  | [a], hev, _ => by simp at hev
  | a :: b :: rest, hev, x => by
    have hev' : Even rest.length := by
      rcases hev with ⟨k, hk⟩
      simp at hk
      exact ⟨k - 1, by omega⟩
    have ih := degree_pairUp rest hev' x
    rw [pairUp, degree_cons, ih, List.count_cons, List.count_cons]
    dsimp only [ends]
    by_cases h1 : x = a
    · subst h1
      by_cases h2 : x = b
      · subst h2; simp; omega
      · have h2' : b ≠ x := Ne.symm h2
        simp [h2, h2']; omega
    · have h1' : a ≠ x := Ne.symm h1
      by_cases h2 : x = b
      · subst h2; simp [h1, h1']; omega
      · have h2' : b ≠ x := Ne.symm h2
        simp [h1, h1', h2, h2']

private lemma length_pairUp {α : Type*} : ∀ L : List α, 2 * (pairUp L).length ≤ L.length
  | [] => by simp [pairUp]
  | [_] => by simp [pairUp]
  | _ :: _ :: rest => by
    have ih := length_pairUp rest
    simp only [pairUp, List.length_cons]
    omega

private lemma mem_pairUp {α : Type*} :
    ∀ {L : List α} {e : α × α}, e ∈ pairUp L → e.1 ∈ L ∧ e.2 ∈ L
  | [], _, h => by simp [pairUp] at h
  | [_], _, h => by simp [pairUp] at h
  | a :: b :: rest, e, h => by
    simp only [pairUp, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact ⟨by simp, by simp⟩
    · have ⟨h1, h2⟩ := mem_pairUp hrest
      exact ⟨by simp [h1], by simp [h2]⟩

/-- Zero-cost dummy edge list padding a sub-`4`-regular multigraph `H` on `0, …, n - 1` to a
`4`-regular multigraph (`Appendix~\ref{sec:deg4}`, `main.tex:220-221`). -/
@[expose] def pad4DummyEdges (n : ℕ) (H : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  pairUp ((List.range n).flatMap fun v => List.replicate (4 - degree H v) v)

/-- Padded `4`-regular multigraph `H ++ pad4DummyEdges n H`. -/
@[expose] def padTo4Regular (n : ℕ) (H : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  H ++ pad4DummyEdges n H

private lemma count_flatMap_replicate_range (n : ℕ) (f : ℕ → ℕ) (x : ℕ) :
    ((List.range n).flatMap fun v => List.replicate (f v) v).count x =
      if x < n then f x else 0 := by
  have haux : ∀ L : List ℕ, L.Nodup →
      (L.flatMap fun v => List.replicate (f v) v).count x = if x ∈ L then f x else 0 := by
    intro L hL
    induction L with
    | nil => simp
    | cons a L ih =>
      obtain ⟨haL, hLnd⟩ := List.nodup_cons.mp hL
      rw [List.flatMap_cons, List.count_append, ih hLnd, List.count_replicate]
      by_cases hxa : x = a
      · subst hxa
        simp [haL]
      · simp [hxa, Ne.symm hxa]
  simpa using haux (List.range n) List.nodup_range

/-- **Padding lemma (`Appendix~\ref{sec:deg4}`, `main.tex:220-221`)**: if every edge of `H` has
endpoints `< n` and every vertex `< n` has degree `≤ 4`, then `pad4DummyEdges n H` adds at most
`2 * n` dummy edges with endpoints `< n`, makes `padTo4Regular n H` `4`-regular on `0, …, n - 1`,
and attaches exactly `4 - degree H v` dummy edge endpoints to each vertex `v < n`. -/
theorem padTo4Regular_spec {n : ℕ} {H : List (ℕ × ℕ)}
    (hdom : ∀ e ∈ H, e.1 < n ∧ e.2 < n)
    (hdeg : ∀ v < n, degree H v ≤ 4) :
    (∀ e ∈ pad4DummyEdges n H, e.1 < n ∧ e.2 < n) ∧
    (pad4DummyEdges n H).length ≤ 2 * n ∧
    (∀ v < n, degree (pad4DummyEdges n H) v = 4 - degree H v) ∧
    (∀ v < n, degree (padTo4Regular n H) v = 4) := by
  set stubs := (List.range n).flatMap fun v => List.replicate (4 - degree H v) v
  have hstubs_len : stubs.length = ((List.range n).map fun v => 4 - degree H v).sum := by
    simp [stubs, List.length_flatMap]
  have hsum_add : ((List.range n).map fun v => 4 - degree H v).sum +
      ((List.range n).map (degree H)).sum = 4 * n := by
    have haux : ∀ L : List ℕ, (∀ v ∈ L, degree H v ≤ 4) →
        (L.map fun v => 4 - degree H v).sum + (L.map (degree H)).sum = 4 * L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons a L ih =>
        have ha := hL a List.mem_cons_self
        have ih' := ih fun v hv => hL v (List.mem_cons_of_mem a hv)
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    simpa using haux (List.range n) fun v hv => hdeg v (List.mem_range.mp hv)
  have hhand := sum_map_degree (H := H) (V := List.range n) List.nodup_range fun e he => by
    have := hdom e he
    simp [this.1, this.2]
  have hev : Even stubs.length := by
    rw [hstubs_len]
    refine ⟨2 * n - H.length, ?_⟩
    omega
  have hdeg_dum : ∀ v < n, degree (pad4DummyEdges n H) v = 4 - degree H v := by
    intro v hv
    rw [pad4DummyEdges, degree_pairUp stubs hev v, count_flatMap_replicate_range, ite_eq_left hv]
  refine ⟨?_, ?_, hdeg_dum, ?_⟩
  · intro e he
    have ⟨h1, h2⟩ := mem_pairUp he
    simp only [List.mem_flatMap, List.mem_range, List.mem_replicate] at h1 h2
    obtain ⟨v₁, hv₁, _, rfl⟩ := h1
    obtain ⟨v₂, hv₂, _, rfl⟩ := h2
    exact ⟨hv₁, hv₂⟩
  · have hlen := length_pairUp stubs
    rw [hstubs_len] at hlen
    change (pairUp stubs).length ≤ 2 * n
    omega
  · intro v hv
    rw [padTo4Regular, degree_append, hdeg_dum v hv]
    have := hdeg v hv
    omega

/-! ### Semantic Characterization Lemmas -/

theorem splitParity_nil {α : Type*} : splitParity ([] : List α) = ([], []) := rfl

theorem splitParity_singleton {α : Type*} (a : α) : splitParity [a] = ([a], []) := rfl

theorem splitParity_cons_cons {α : Type*} (a b : α) (rest : List α) :
    splitParity (a :: b :: rest) =
      let p := splitParity rest
      (a :: p.1, b :: p.2) :=
  rfl

theorem initReachMask_eq (n u : ℕ) :
    initReachMask n u = (List.range n).map fun v => decide (v = u) :=
  rfl

theorem expandReachMask_eq (n : ℕ) (H : List (ℕ × ℕ)) (mask : List Bool) :
    expandReachMask n H mask =
      (List.range n).map fun v =>
        mask.getD v false ||
          H.any fun e => (decide (e.1 = v) && mask.getD e.2 false) ||
            (decide (e.2 = v) && mask.getD e.1 false) :=
  rfl

theorem reachableMask_eq (n : ℕ) (H : List (ℕ × ℕ)) (u : ℕ) :
    reachableMask n H u = (expandReachMask n H)^[n] (initReachMask n u) :=
  rfl

theorem decompose4Step_eq (n : ℕ)
    (acc : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) (u : ℕ) :
    decompose4Step n acc u =
      if acc.1.any (touches u) then
        let mask := reachableMask n acc.1 u
        let comp := acc.1.filter fun e => mask.getD e.1 false
        let rest := acc.1.filter fun e => !(mask.getD e.1 false)
        let w := eulerCircuit comp u
        let p := splitParity w.consecutivePairs
        (rest, acc.2.1 ++ p.1, acc.2.2 ++ p.2)
      else (acc.1, acc.2.1, acc.2.2) :=
  rfl

theorem simpleGraphToEdgeList_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    simpleGraphToEdgeList G =
      (List.range n).flatMap fun i =>
        ((List.range n).filter fun j =>
          if h : i < j ∧ j < n then decide (G.Adj ⟨i, by omega⟩ ⟨j, h.2⟩) else false).map
          fun j => (i, j) :=
  rfl

theorem edgeListToSimpleGraph_adj (n : ℕ) (L : List (ℕ × ℕ)) (u v : Fin n) :
    (edgeListToSimpleGraph n L).Adj u v ↔ u ≠ v ∧ s(u.1, v.1) ∈ L.map undirected :=
  Iff.rfl

theorem pairUp_nil {α : Type*} : pairUp ([] : List α) = [] := rfl

theorem pairUp_singleton {α : Type*} (a : α) : pairUp [a] = [] := rfl

theorem pairUp_cons_cons {α : Type*} (a b : α) (rest : List α) :
    pairUp (a :: b :: rest) = (a, b) :: pairUp rest :=
  rfl

theorem pad4DummyEdges_eq (n : ℕ) (H : List (ℕ × ℕ)) :
    pad4DummyEdges n H =
      pairUp ((List.range n).flatMap fun v => List.replicate (4 - degree H v) v) :=
  rfl

theorem padTo4Regular_eq (n : ℕ) (H : List (ℕ × ℕ)) :
    padTo4Regular n H = H ++ pad4DummyEdges n H :=
  rfl

end Papers.arxiv_2311_17010
