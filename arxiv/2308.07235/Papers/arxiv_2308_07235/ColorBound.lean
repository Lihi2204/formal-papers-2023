module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingming Jin, Jiongzhi Zheng, Kun He,
   "KD-Club: An Efficient Exact Algorithm with New Coloring-based Upper Bound for the Maximum
   k-Defective Clique Problem", arXiv:2308.07235, https://arxiv.org/abs/2308.07235. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2308_07235.ClubBound
public import Papers.arxiv_2308_07235.Defs
public import Papers.arxiv_2308_07235.KDBB

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort

/-!
# The `ColorBound` and `Extract` Algorithms

This module formalizes Section 3.4 (`main.tex:457-518`) of `arXiv:2308.07235`, implementing:

* Sequential greedy graph coloring (`greedyColorAssoc`, `greedyColorCount`, `greedyColorOps`),
  assigning each vertex the minimum feasible color index (`main.tex:462, 505`).
* **Algorithm 2 (`Extract`, `main.tex:489-518`)**:
  `extractBuckets G k S C`, returning disjoint subsets $\{P_0, \dots, P_k\}$ of `C`.
* **Algorithm 1 (`ColorBound`, `main.tex:470-487`)**:
  `colorBound G k S C`, computing $CLUB_{G,k}(S)$ from `extractBuckets`.

## Main results

* `greedyColorCount_colorable`: sequential greedy coloring produces a valid proper coloring of
  $G[C_i]$ with at most $|C_i|$ (and at most $D + 1$) colors.
* `extractColorOps_le`: the neighbor-color search cost of Algorithm 2 across all $C_0, \dots, C_k$
  is bounded by $D |C|^2$ (`main.tex:466`), where $D$ is the maximum degree of `G`.
* `colorBound_eq_clubFromOrd`: `colorBound G k S C` equals the declarative Eq. (1) value
  `clubFromOrd G k S (extractSub G k S C) (extractOrd G k S C)`.
* `card_le_colorBound`, `maxDefectiveCliqueSizeOn_le_colorBound`: soundness of `colorBound`.
* `colorBound_le_kdbbUBVertex`, `colorBound_le_kdbbUBEdge`: `colorBound` dominates KDBB's vertex
  and edge upper bounds.
* `rule3_colorBound_preserves_max`, `rule4_colorBound_preserves_max`: computable Rules 3 and 4
  preserve $\max(LB, \omega_{G[U],k}(\emptyset))$.
-/

public section

namespace Papers.arxiv_2308_07235

open Finset SimpleGraph

section SmallestUnused

/-- Smallest color index in `0 .. bound` not appearing in `used`. -/
def smallestUnusedColor (used : List ℕ) (bound : ℕ) : ℕ :=
  ((List.range (bound + 1)).find? fun c => !used.contains c).getD bound

/-- Explicit expansion of `smallestUnusedColor`. -/
theorem smallestUnusedColor_eq (used : List ℕ) (bound : ℕ) :
    smallestUnusedColor used bound =
      ((List.range (bound + 1)).find? fun c => !used.contains c).getD bound := by
  rfl

private theorem exists_not_mem_used (used : List ℕ) :
    ∃ c ∈ List.range (used.length + 1), (!used.contains c) = true := by
  have hcard : used.toFinset.card < (Finset.range (used.length + 1)).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt (List.toFinset_card_le used) (Nat.lt_succ_self _)
  obtain ⟨c, hc_rng, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨c, List.mem_range.mpr (Finset.mem_range.mp hc_rng), ?_⟩
  have hnm : c ∉ used := fun h => hc_not (List.mem_toFinset.mpr h)
  simp [hnm]

/-- `smallestUnusedColor used used.length` does not appear in `used`. -/
theorem smallestUnusedColor_not_mem (used : List ℕ) :
    smallestUnusedColor used used.length ∉ used := by
  unfold smallestUnusedColor
  obtain ⟨c₀, hc₀_mem, hc₀_p⟩ := exists_not_mem_used used
  cases hfind : (List.range (used.length + 1)).find? (fun c => !used.contains c) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind c₀ hc₀_mem
    exact absurd hc₀_p hnone
  | some c =>
    have hp := List.find?_some hfind
    simp only [Option.getD_some, Bool.not_eq_true'] at hp ⊢
    intro hmem
    have htrue : used.contains c = true := List.contains_iff_mem.mpr hmem
    rw [htrue] at hp
    exact Bool.noConfusion hp

/-- `smallestUnusedColor used used.length` is at most `used.length`. -/
theorem smallestUnusedColor_le (used : List ℕ) :
    smallestUnusedColor used used.length ≤ used.length := by
  unfold smallestUnusedColor
  cases hfind : (List.range (used.length + 1)).find? (fun c => !used.contains c) with
  | none => simp
  | some c =>
    have hmem := List.mem_of_find?_eq_some hfind
    simp only [Option.getD_some]
    exact Nat.lt_succ_iff.mp (List.mem_range.mp hmem)

/-- Minimality of `smallestUnusedColor`: every smaller index `c' < smallestUnusedColor used _`
is already present in `used` (`main.tex:462`). -/
theorem mem_of_lt_smallestUnusedColor (used : List ℕ) {c' : ℕ}
    (hlt : c' < smallestUnusedColor used used.length) : c' ∈ used := by
  unfold smallestUnusedColor at hlt
  obtain ⟨c₀, hc₀_mem, hc₀_p⟩ := exists_not_mem_used used
  cases hfind : (List.range (used.length + 1)).find? (fun c => !used.contains c) with
  | none =>
    exact absurd hc₀_p (List.find?_eq_none.mp hfind c₀ hc₀_mem)
  | some c =>
    rw [hfind, Option.getD_some] at hlt
    have hc_mem := List.mem_of_find?_eq_some hfind
    have hc_lt : c < used.length + 1 := List.mem_range.mp hc_mem
    by_contra hnot
    rcases List.find?_eq_some_iff_getElem.mp hfind with ⟨_, i, hi, hget, hfirst⟩
    have hi_eq : i = c := by rw [List.getElem_range] at hget; exact hget
    subst hi_eq
    have hbad := hfirst c' (by omega)
    rw [List.getElem_range] at hbad
    simp only [Bool.not_not, List.contains_iff_mem] at hbad
    exact hnot hbad

/-- Helper: maximum accumulator bound for `List.foldl max`. -/
private theorem le_foldl_max_init (L : List ℕ) : ∀ init : ℕ, init ≤ L.foldl max init := by
  induction L with
  | nil => intro init; exact le_rfl
  | cons a L ih => intro init; exact (le_max_left init a).trans (ih (max init a))

private theorem mem_le_foldl_max (L : List ℕ) :
    ∀ {init x : ℕ}, x ∈ L → x ≤ L.foldl max init := by
  induction L with
  | nil => intro _ _ h; exact nomatch h
  | cons a L ih =>
    intro init x h
    rcases List.mem_cons.mp h with rfl | hx
    · exact (le_max_right init x).trans (le_foldl_max_init L (max init x))
    · exact ih hx

private theorem foldl_max_le (L : List ℕ) :
    ∀ {init b : ℕ}, init ≤ b → (∀ x ∈ L, x ≤ b) → L.foldl max init ≤ b := by
  induction L with
  | nil => intro _ _ hi _; exact hi
  | cons a L ih =>
    intro init b hi hall
    exact ih (max_le hi (hall a (List.mem_cons_self ..)))
      (fun x hx => hall x (List.mem_cons_of_mem a hx))

end SmallestUnused

section GreedyColoring

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One step of sequential greedy coloring (`main.tex:462, 505`). -/
def greedyColorStep (acc : List (V × ℕ)) (v : V) : List (V × ℕ) :=
  let neighborColors := (acc.filter fun p => decide (G.Adj v p.1)).map Prod.snd
  let c := smallestUnusedColor neighborColors neighborColors.length
  (v, c) :: acc

/-- Sequential greedy coloring of a vertex list `xs`, returning `(vertex, color)` pairs. -/
def greedyColorAssoc (xs : List V) : List (V × ℕ) :=
  xs.foldl (greedyColorStep G) []

/-- Number of colors $r_i$ used by sequential greedy coloring of `xs`. -/
def greedyColorCount (xs : List V) : ℕ :=
  match greedyColorAssoc G xs with
  | [] => 0
  | ps => 1 + (ps.map Prod.snd).foldl max 0

/-- Explicit expansion of `greedyColorStep`. -/
theorem greedyColorStep_eq (acc : List (V × ℕ)) (v : V) :
    greedyColorStep G acc v =
      (v, smallestUnusedColor
        ((acc.filter fun p => decide (G.Adj v p.1)).map Prod.snd)
        ((acc.filter fun p => decide (G.Adj v p.1)).map Prod.snd).length) :: acc := by
  rfl

/-- Explicit expansion of `greedyColorAssoc`. -/
theorem greedyColorAssoc_eq (xs : List V) :
    greedyColorAssoc G xs = xs.foldl (greedyColorStep G) [] := by
  rfl

/-- Explicit expansion of `greedyColorCount`. -/
theorem greedyColorCount_eq (xs : List V) :
    greedyColorCount G xs =
      match greedyColorAssoc G xs with
      | [] => 0
      | ps => 1 + (ps.map Prod.snd).foldl max 0 := by
  rfl

/-- Invariant of `xs.foldl (greedyColorStep G) acc`: keys, properness, and color bounds. -/
private theorem foldl_greedyColorStep_inv (xs : List V) :
    ∀ (acc : List (V × ℕ)),
      (acc.map Prod.fst).Nodup →
      xs.Nodup →
      (∀ v ∈ xs, v ∉ acc.map Prod.fst) →
      (∀ p ∈ acc, ∀ q ∈ acc, G.Adj p.1 q.1 → p.2 ≠ q.2) →
      (∀ p ∈ acc, p.2 < acc.length) →
      let res := xs.foldl (greedyColorStep G) acc
      res.map Prod.fst = xs.reverse ++ acc.map Prod.fst ∧
      (∀ p ∈ res, ∀ q ∈ res, G.Adj p.1 q.1 → p.2 ≠ q.2) ∧
      (∀ p ∈ res, p.2 < res.length) := by
  induction xs with
  | nil =>
    intro acc _ _ _ hprop hlt
    exact ⟨by simp, hprop, hlt⟩
  | cons v xs ih =>
    intro acc hacc_nd hxs_nd hdisj hprop hlt
    rcases List.nodup_cons.mp hxs_nd with ⟨hv_xs, hxs_nd'⟩
    have hv_acc : v ∉ acc.map Prod.fst := hdisj v (List.mem_cons_self ..)
    let acc' := greedyColorStep G acc v
    have hacc'_keys : acc'.map Prod.fst = v :: acc.map Prod.fst := rfl
    have hacc'_nd : (acc'.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hv_acc, hacc_nd⟩
    have hdisj' : ∀ w ∈ xs, w ∉ acc'.map Prod.fst := by
      intro w hw hmem
      rcases List.mem_cons.mp hmem with rfl | hmem_acc
      · exact hv_xs hw
      · exact hdisj w (List.mem_cons_of_mem v hw) hmem_acc
    have hprop' : ∀ p ∈ acc', ∀ q ∈ acc', G.Adj p.1 q.1 → p.2 ≠ q.2 := by
      have hc_not : smallestUnusedColor
          ((acc.filter fun p => decide (G.Adj v p.1)).map Prod.snd)
          ((acc.filter fun p => decide (G.Adj v p.1)).map Prod.snd).length ∉
          (acc.filter fun p => decide (G.Adj v p.1)).map Prod.snd :=
        smallestUnusedColor_not_mem _
      intro p hp q hq hadj
      rcases List.mem_cons.mp hp with rfl | hp_acc <;>
        rcases List.mem_cons.mp hq with rfl | hq_acc
      · exact absurd hadj (G.loopless.irrefl _)
      · intro heq
        dsimp only at heq hadj
        apply hc_not
        rw [heq]
        exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq_acc, decide_eq_true hadj⟩, rfl⟩
      · intro heq
        dsimp only at heq hadj
        apply hc_not
        rw [← heq]
        exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp_acc, decide_eq_true hadj.symm⟩, rfl⟩
      · exact hprop p hp_acc q hq_acc hadj
    have hlt' : ∀ p ∈ acc', p.2 < acc'.length := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp_acc
      · have hc_le := smallestUnusedColor_le
          ((acc.filter fun p => decide (G.Adj v p.1)).map Prod.snd)
        have hn_le : ((acc.filter fun p => decide (G.Adj v p.1)).map Prod.snd).length ≤
            acc.length := by
          rw [List.length_map]
          exact List.length_filter_le _ _
        simp only [acc', greedyColorStep, List.length_cons]
        omega
      · simp only [acc', greedyColorStep, List.length_cons]
        exact Nat.lt_succ_of_lt (hlt p hp_acc)
    have hih := ih acc' hacc'_nd hxs_nd' hdisj' hprop' hlt'
    refine ⟨?_, hih.2.1, hih.2.2⟩
    simpa [List.foldl_cons, acc', hacc'_keys, List.reverse_cons, List.append_assoc] using hih.1

/-- Keys of `greedyColorAssoc G xs` are `xs.reverse`. -/
theorem greedyColorAssoc_keys {xs : List V} (hnd : xs.Nodup) :
    (greedyColorAssoc G xs).map Prod.fst = xs.reverse := by
  have h := foldl_greedyColorStep_inv G xs [] (by simp) hnd (by simp) (by simp) (by simp)
  simpa [greedyColorAssoc] using h.1

/-- Adjacent vertices receive distinct colors under `greedyColorAssoc`. -/
theorem greedyColorAssoc_proper {xs : List V} (hnd : xs.Nodup)
    {p q : V × ℕ} (hp : p ∈ greedyColorAssoc G xs) (hq : q ∈ greedyColorAssoc G xs)
    (hadj : G.Adj p.1 q.1) : p.2 ≠ q.2 := by
  have h := foldl_greedyColorStep_inv G xs [] (by simp) hnd (by simp) (by simp) (by simp)
  exact h.2.1 p hp q hq hadj

/-- Every assigned color is strictly below `greedyColorCount G xs`. -/
theorem greedyColorAssoc_lt_count {xs : List V} {p : V × ℕ} (hp : p ∈ greedyColorAssoc G xs) :
    p.2 < greedyColorCount G xs := by
  unfold greedyColorCount
  cases h : greedyColorAssoc G xs with
  | nil => rw [h] at hp; exact nomatch hp
  | cons a ps =>
    rw [h] at hp
    have hmem : p.2 ∈ ((a :: ps).map Prod.snd) := List.mem_map.mpr ⟨p, hp, rfl⟩
    have hle := mem_le_foldl_max ((a :: ps).map Prod.snd) (init := 0) hmem
    dsimp only
    omega

/-- `greedyColorCount G xs` is positive whenever `xs` is nonempty. -/
theorem greedyColorCount_pos {xs : List V} (hnd : xs.Nodup) (hne : xs ≠ []) :
    0 < greedyColorCount G xs := by
  unfold greedyColorCount
  cases h : greedyColorAssoc G xs with
  | nil =>
    have hk := greedyColorAssoc_keys G hnd
    rw [h] at hk
    have : xs.reverse = [] := by simpa using hk.symm
    exact absurd (List.reverse_eq_nil_iff.mp this) hne
  | cons _ _ =>
    dsimp only
    omega

/-- `greedyColorCount G xs ≤ xs.length`. -/
theorem greedyColorCount_le_length {xs : List V} (hnd : xs.Nodup) :
    greedyColorCount G xs ≤ xs.length := by
  have h := foldl_greedyColorStep_inv G xs [] (by simp) hnd (by simp) (by simp) (by simp)
  have hlen : (greedyColorAssoc G xs).length = xs.length := by
    have hk := greedyColorAssoc_keys G hnd
    have := congrArg List.length hk
    simpa [List.length_map, List.length_reverse] using this
  unfold greedyColorCount
  cases hg : greedyColorAssoc G xs with
  | nil => exact Nat.zero_le _
  | cons a ps =>
    have hall : ∀ c ∈ (a :: ps).map Prod.snd, c ≤ xs.length - 1 := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨p, hp, rfl⟩
      have hp' : p ∈ xs.foldl (greedyColorStep G) [] := by
        change p ∈ greedyColorAssoc G xs
        rw [hg]
        exact hp
      have hlt := h.2.2 p hp'
      change p.2 < (greedyColorAssoc G xs).length at hlt
      omega
    have hmax := foldl_max_le ((a :: ps).map Prod.snd) (init := 0) (Nat.zero_le _) hall
    have hpos : 0 < xs.length := by
      rw [← hlen, hg]; simp
    dsimp only
    omega

/-- Sequential greedy coloring witnesses that `G[xs]` is `greedyColorCount G xs`-colorable. -/
theorem greedyColorCount_colorable [DecidableEq V] {xs : List V} (hnd : xs.Nodup) :
    (G.induce (xs.toFinset : Set V)).Colorable (greedyColorCount G xs) := by
  let ps := greedyColorAssoc G xs
  have hkeys : ps.map Prod.fst = xs.reverse := greedyColorAssoc_keys G hnd
  have hex : ∀ v : ↥(xs.toFinset : Set V), ∃ c : Fin (greedyColorCount G xs), (v.1, c.1) ∈ ps := by
    intro ⟨v, hv⟩
    have hv_rev : v ∈ ps.map Prod.fst := by
      rw [hkeys, List.mem_reverse]
      exact List.mem_toFinset.mp hv
    rcases List.mem_map.mp hv_rev with ⟨⟨u, c⟩, hmem, rfl⟩
    exact ⟨⟨c, greedyColorAssoc_lt_count G hmem⟩, hmem⟩
  classical
  refine ⟨SimpleGraph.Coloring.mk (fun v => (hex v).choose) ?_⟩
  intro u w hadj heq
  have hu := (hex u).choose_spec
  have hw := (hex w).choose_spec
  have hne := greedyColorAssoc_proper G hnd hu hw hadj
  exact hne (congrArg Fin.val heq)

/-- Number of neighbor-color comparisons performed by one greedy coloring step. -/
def greedyColorStepOps (acc : List (V × ℕ)) (v : V) : ℕ :=
  let nLen := (acc.filter fun p => decide (G.Adj v p.1)).length
  (nLen + 1) * nLen

/-- Total neighbor-color comparison count for sequential greedy coloring of `xs`. -/
def greedyColorOps : List (V × ℕ) → List V → ℕ
  | _, [] => 0
  | acc, v :: xs => greedyColorStepOps G acc v + greedyColorOps (greedyColorStep G acc v) xs

/-- Complexity bound for sequential greedy coloring of a duplicate-free list `xs` on a finite
graph of maximum degree `D` (`main.tex:466`): total neighbor-color comparisons are at most
`G.maxDegree * xs.length ^ 2`. -/
theorem greedyColorOps_le [Fintype V] {xs : List V} (hnd : xs.Nodup) :
    greedyColorOps G [] xs ≤ G.maxDegree * xs.length ^ 2 := by
  classical
  have hgen : ∀ (ys : List V) (acc : List (V × ℕ)),
      (acc.map Prod.fst).Nodup → ys.Nodup → (∀ v ∈ ys, v ∉ acc.map Prod.fst) →
      greedyColorOps G acc ys ≤ G.maxDegree * (acc.length + ys.length) * ys.length := by
    intro ys
    induction ys with
    | nil => intro acc _ _ _; simp [greedyColorOps]
    | cons v ys ih =>
      intro acc hacc_nd hys_nd hdisj
      rcases List.nodup_cons.mp hys_nd with ⟨hv_ys, hys_nd'⟩
      have hv_acc : v ∉ acc.map Prod.fst := hdisj v (List.mem_cons_self ..)
      let acc' := greedyColorStep G acc v
      have hacc'_nd : (acc'.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hv_acc, hacc_nd⟩
      have hdisj' : ∀ w ∈ ys, w ∉ acc'.map Prod.fst := by
        intro w hw hm
        rcases List.mem_cons.mp hm with rfl | hma
        · exact hv_ys hw
        · exact hdisj w (List.mem_cons_of_mem v hw) hma
      have hih := ih acc' hacc'_nd hys_nd' hdisj'
      have hacc'_len : acc'.length + ys.length = acc.length + (v :: ys).length := by
        simp only [acc', greedyColorStep, List.length_cons]
        omega
      rw [hacc'_len] at hih
      let filt := acc.filter fun p => decide (G.Adj v p.1)
      have hfilt_le_acc : filt.length ≤ acc.length := List.length_filter_le _ _
      have hfilt_nd : (filt.map Prod.fst).Nodup :=
        hacc_nd.sublist (List.filter_sublist.map Prod.fst)
      have hfilt_sub : (filt.map Prod.fst).toFinset ⊆ G.neighborFinset v := by
        intro w hw
        rcases List.mem_map.mp (List.mem_toFinset.mp hw) with ⟨p, hp, rfl⟩
        have hadj : G.Adj v p.1 := of_decide_eq_true (List.mem_filter.mp hp).2
        exact (G.mem_neighborFinset v p.1).mpr hadj
      have hfilt_le_deg : filt.length ≤ G.maxDegree := by
        calc filt.length = (filt.map Prod.fst).length := (List.length_map ..).symm
          _ = (filt.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hfilt_nd).symm
          _ ≤ (G.neighborFinset v).card := Finset.card_le_card hfilt_sub
          _ = G.degree v := G.card_neighborFinset_eq_degree v
          _ ≤ G.maxDegree := G.degree_le_maxDegree v
      have hstep : greedyColorStepOps G acc v ≤ G.maxDegree * (acc.length + (v :: ys).length) := by
        unfold greedyColorStepOps
        change (filt.length + 1) * filt.length ≤ _
        calc (filt.length + 1) * filt.length
            ≤ (acc.length + (v :: ys).length) * G.maxDegree :=
              Nat.mul_le_mul (by simp only [List.length_cons]; omega) hfilt_le_deg
          _ = G.maxDegree * (acc.length + (v :: ys).length) := Nat.mul_comm _ _
      simp only [greedyColorOps, List.length_cons]
      have hmul : G.maxDegree * (acc.length + (ys.length + 1)) * (ys.length + 1) =
          G.maxDegree * (acc.length + (ys.length + 1)) +
            G.maxDegree * (acc.length + (ys.length + 1)) * ys.length := by
        rw [Nat.mul_succ, Nat.add_comm]
      rw [hmul]
      exact Nat.add_le_add hstep hih
  have h := hgen xs [] (by simp) hnd (by simp)
  simpa [sq, Nat.mul_assoc] using h

end GreedyColoring

section ExtractAndColorBound

variable {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Color count $r_i$ returned by sequential greedy coloring of $C_i$ in `Extract`. -/
def extractColorCount (S C : Finset V) (i : ℕ) : ℕ :=
  greedyColorCount G ((nonAdjPartition G S C i).sort (· ≤ ·))

/-- Explicit expansion of `extractColorCount`. -/
theorem extractColorCount_eq (S C : Finset V) (i : ℕ) :
    extractColorCount G S C i = greedyColorCount G ((nonAdjPartition G S C i).sort (· ≤ ·)) := by
  rfl

/-- Move chunks of `r` vertices from `rem` into buckets $P_{j - 1 + i}, P_{j + i}, \dots$
while $|rem| \ge r$ and $j - 1 + i \le k$, then place any remainder into $P_{j - 1 + i}$ if
$j - 1 + i \le k$ (`main.tex:507-514`, Algorithm 2). -/
def moveChunks (k i r : ℕ) (hr : 0 < r) :
    List V → ℕ → (Fin (k + 1) → Finset V) → Fin (k + 1) → Finset V
  | rem, j, P =>
    if h1 : r ≤ rem.length ∧ j - 1 + i ≤ k then
      let chunk := rem.take r
      let rest := rem.drop r
      let idx : Fin (k + 1) := ⟨j - 1 + i, Nat.lt_succ_of_le h1.2⟩
      let P' := Function.update P idx (P idx ∪ chunk.toFinset)
      moveChunks k i r hr rest (j + 1) P'
    else
      if h2 : j - 1 + i ≤ k then
        let idx : Fin (k + 1) := ⟨j - 1 + i, Nat.lt_succ_of_le h2⟩
        Function.update P idx (P idx ∪ rem.toFinset)
      else
        P
termination_by rem => rem.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- Loop body of Algorithm 2 (`Extract`, `main.tex:503-516`) processing $C_i$ for
$i = 0, \dots, k$. -/
def extractLoop (k : ℕ) (S C : Finset V) :
    ℕ → (Fin (k + 1) → Finset V) → Fin (k + 1) → Finset V
  | 0, P => P
  | n + 1, P =>
    let Pprev := extractLoop k S C n P
    let xs := (nonAdjPartition G S C n).sort (· ≤ ·)
    if hne : xs ≠ [] then
      let r := greedyColorCount G xs
      have hnd : xs.Nodup := Finset.sort_nodup ..
      have hr : 0 < r := greedyColorCount_pos G hnd hne
      moveChunks k n r hr xs 1 Pprev
    else
      Pprev

/-- **Algorithm 2 (`Extract(G, k, S, C)`, `main.tex:489-518`)**: partitions $C$ into
$\{C_0, \dots, C_k\}$, greedily colors each nonempty $C_i$ to get $r_i$, and moves chunks of
$r_i$ vertices into $\{P_0, \dots, P_k\}$. -/
def extractBuckets (k : ℕ) (S C : Finset V) : Fin (k + 1) → Finset V :=
  extractLoop G k S C (k + 1) (fun _ => ∅)

/-- Total greedy coloring operations performed by `Extract(G, k, S, C)` across $C_0, \dots, C_k$. -/
def extractColorOps (k : ℕ) (S C : Finset V) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), greedyColorOps G [] ((nonAdjPartition G S C i).sort (· ≤ ·))

/-- **Complexity of `Extract` coloring step** (`main.tex:466`): total neighbor-color comparisons
across all $C_0, \dots, C_k$ are at most $D |C|^2$, where $D$ is the maximum degree of `G`. -/
theorem extractColorOps_le [Fintype V] (k : ℕ) (S C : Finset V) :
    extractColorOps G k S C ≤ G.maxDegree * C.card ^ 2 := by
  unfold extractColorOps
  have hsum_card : ∑ i ∈ Finset.range (k + 1), (nonAdjPartition G S C i).card ≤ C.card := by
    rw [← Finset.card_biUnion (fun i hi j hj hne =>
      pairwiseDisjoint_nonAdjPartition G S C (Finset.range (k + 1)) hi hj hne)]
    exact Finset.card_le_card
      (Finset.biUnion_subset.mpr fun i _ => nonAdjPartition_subset G S C i)
  calc ∑ i ∈ Finset.range (k + 1), greedyColorOps G [] ((nonAdjPartition G S C i).sort (· ≤ ·))
      ≤ ∑ i ∈ Finset.range (k + 1),
          G.maxDegree * ((nonAdjPartition G S C i).sort (· ≤ ·)).length ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact greedyColorOps_le G (Finset.sort_nodup ..)
    _ = ∑ i ∈ Finset.range (k + 1), G.maxDegree * (nonAdjPartition G S C i).card ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.length_sort]
    _ ≤ ∑ i ∈ Finset.range (k + 1), G.maxDegree * ((nonAdjPartition G S C i).card * C.card) := by
        apply Finset.sum_le_sum
        intro i _
        rw [sq]
        exact Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ (Finset.card_le_card (nonAdjPartition_subset G S C i)))
    _ = (∑ i ∈ Finset.range (k + 1), (nonAdjPartition G S C i).card) * (G.maxDegree * C.card) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by
          rw [Nat.mul_left_comm]
    _ ≤ C.card * (G.maxDegree * C.card) := Nat.mul_le_mul_right _ hsum_card
    _ = G.maxDegree * C.card ^ 2 := by rw [sq, Nat.mul_left_comm]

/-- Membership characterization of `moveChunks`: for `j ≥ 1`, `v` is added to bucket `l` iff
`v = rem[m]` for some `m < rem.length` with `j - 1 + i + m / r = l`. -/
private theorem mem_moveChunks_iff_aux (k i r : ℕ) (hr : 0 < r) :
    ∀ (n : ℕ) (rem : List V), rem.length = n → ∀ (j : ℕ), 1 ≤ j →
      ∀ (P : Fin (k + 1) → Finset V) (l : Fin (k + 1)) (v : V),
        v ∈ moveChunks k i r hr rem j P l ↔
          v ∈ P l ∨ ∃ (m : ℕ) (hm : m < rem.length), rem[m] = v ∧ j - 1 + i + m / r = l.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro rem hlen j hj P l v
    rw [moveChunks]
    by_cases h1 : r ≤ rem.length ∧ j - 1 + i ≤ k
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      let chunk := rem.take r
      let rest := rem.drop r
      let idx : Fin (k + 1) := ⟨j - 1 + i, Nat.lt_succ_of_le h1.2⟩
      let P' := Function.update P idx (P idx ∪ chunk.toFinset)
      have hrest_len : rest.length < n := by
        simp only [rest, List.length_drop]
        omega
      rw [ih rest.length hrest_len rest rfl (j + 1) (by omega) P' l v]
      have hP' : v ∈ P' l ↔
          v ∈ P l ∨ (j - 1 + i = l.val ∧ ∃ (m : ℕ) (hm : m < r),
            rem[m]'(lt_of_lt_of_le hm h1.1) = v) := by
        dsimp only [P']
        by_cases hl : l = idx
        · subst hl
          simp only [Function.update_self, Finset.mem_union, List.mem_toFinset, true_and, idx]
          refine or_congr_right ?_
          rw [List.mem_iff_getElem]
          constructor
          · rintro ⟨m, hm, hget⟩
            have hmr : m < r := by
              simp only [chunk, List.length_take] at hm; omega
            refine ⟨m, hmr, ?_⟩
            simpa [chunk] using hget
          · rintro ⟨m, hmr, hget⟩
            refine ⟨m, by simp only [chunk, List.length_take]; omega, ?_⟩
            simpa [chunk] using hget
        · have hlval : j - 1 + i ≠ l.val := fun h => hl (Fin.ext h.symm)
          rw [Function.update_of_ne hl]
          simp [hlval]
      rw [hP']
      constructor
      · rintro ((hvP | ⟨heq, m, hmr, hget⟩) | ⟨m', hm', hget, heq⟩)
        · exact Or.inl hvP
        · right
          refine ⟨m, lt_of_lt_of_le hmr h1.1, hget, ?_⟩
          rw [Nat.div_eq_of_lt hmr, add_zero, heq]
        · right
          have hrm : r + m' < rem.length := by
            simp only [rest, List.length_drop] at hm'; omega
          refine ⟨r + m', hrm, ?_, ?_⟩
          · simpa [rest] using hget
          · have hdiv : (r + m') / r = 1 + m' / r := by
              rw [Nat.add_div_left m' hr, Nat.add_comm]
            rw [hdiv]
            omega
      · rintro (hvP | ⟨m, hm, hget, heq⟩)
        · exact Or.inl (Or.inl hvP)
        · by_cases hmr : m < r
          · left; right
            rw [Nat.div_eq_of_lt hmr, add_zero] at heq
            exact ⟨heq, m, hmr, hget⟩
          · right
            refine ⟨m - r, by simp only [rest, List.length_drop]; omega, ?_, ?_⟩
            · simp only [rest, List.getElem_drop]
              have hadd : r + (m - r) = m := by omega
              simpa [hadd] using hget
            · have hdiv : m / r = 1 + (m - r) / r := by
                have hadd : m = r + (m - r) := by omega
                conv_lhs => rw [hadd]
                rw [Nat.add_div_left (m - r) hr, Nat.add_comm]
              omega
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      by_cases h2 : j - 1 + i ≤ k
      · rw [dite_eq_left_of_eq_true (eq_true h2)]
        have hlt_r : rem.length < r := by omega
        let idx : Fin (k + 1) := ⟨j - 1 + i, Nat.lt_succ_of_le h2⟩
        by_cases hl : l = idx
        · subst hl
          simp only [Function.update_self, Finset.mem_union, List.mem_toFinset, idx]
          refine or_congr_right ?_
          rw [List.mem_iff_getElem]
          constructor
          · rintro ⟨m, hm, hget⟩
            refine ⟨m, hm, hget, ?_⟩
            rw [Nat.div_eq_of_lt (lt_trans hm hlt_r), add_zero]
          · rintro ⟨m, hm, hget, _⟩
            exact ⟨m, hm, hget⟩
        · have hlval : j - 1 + i ≠ l.val := fun h => hl (Fin.ext h.symm)
          rw [Function.update_of_ne hl]
          constructor
          · exact Or.inl
          · rintro (hvP | ⟨m, hm, _, heq⟩)
            · exact hvP
            · rw [Nat.div_eq_of_lt (lt_trans hm hlt_r), add_zero] at heq
              exact absurd heq hlval
      · rw [dite_eq_right_of_eq_false (eq_false h2)]
        constructor
        · exact Or.inl
        · rintro (hvP | ⟨m, _, _, heq⟩)
          · exact hvP
          · have _ := l.2
            have _ := Nat.zero_le (m / r)
            omega

private theorem mem_moveChunks_iff (k i r : ℕ) (hr : 0 < r) (rem : List V)
    (j : ℕ) (hj : 1 ≤ j) (P : Fin (k + 1) → Finset V) (l : Fin (k + 1)) (v : V) :
    v ∈ moveChunks k i r hr rem j P l ↔
      v ∈ P l ∨ ∃ (m : ℕ) (hm : m < rem.length), rem[m] = v ∧ j - 1 + i + m / r = l.val :=
  mem_moveChunks_iff_aux k i r hr rem.length rem rfl j hj P l v

/-- The `Sub(v)` assignment produced by Algorithm 2 (`Extract`): for `v ∈ C_i` ($i \le k$) at
position `m` in the sorted list of $C_i$, `extractSub G k S C v = i + m / r_i`; for vertices
with $> k$ non-neighbors in `S`, `extractSub` returns `k + 1`. -/
def extractSub (k : ℕ) (S C : Finset V) (v : V) : ℕ :=
  let i := (nonAdjIn G S v).card
  if i ≤ k then
    let xs := (nonAdjPartition G S C i).sort (· ≤ ·)
    let r := greedyColorCount G xs
    i + xs.idxOf v / r
  else
    k + 1

/-- `extractSub` satisfies the block-repartition specification `IsClubSub` with the greedy color
counts `extractColorCount`. -/
theorem extractSub_isClubSub (k : ℕ) (S C : Finset V) :
    IsClubSub G k S C (extractColorCount G S C) (extractSub G k S C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i _ hne
    unfold extractColorCount
    have hnd : ((nonAdjPartition G S C i).sort (· ≤ ·)).Nodup := Finset.sort_nodup ..
    have hxs_ne : (nonAdjPartition G S C i).sort (· ≤ ·) ≠ [] := by
      intro hnil
      rcases hne with ⟨v, hv⟩
      have hmem : v ∈ (nonAdjPartition G S C i).sort (· ≤ ·) := (Finset.mem_sort ..).mpr hv
      rw [hnil] at hmem
      exact nomatch hmem
    exact greedyColorCount_pos G hnd hxs_ne
  · intro i hi l
    let Ci := nonAdjPartition G S C i
    let xs := Ci.sort (· ≤ ·)
    have hnd : xs.Nodup := Finset.sort_nodup ..
    have hlen : xs.length = Ci.card := Finset.length_sort ..
    have hmem_xs : ∀ v, v ∈ xs ↔ v ∈ Ci := fun v => Finset.mem_sort ..
    have hbij : Finset.card (Ci.filter fun v => extractSub G k S C v = l) =
        Finset.card ((Finset.range Ci.card).filter fun m =>
          i + m / extractColorCount G S C i = l) := by
      apply Finset.card_bij (fun v _ => xs.idxOf v)
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvCi, hvsub⟩
        have hvi : (nonAdjIn G S v).card = i := ((mem_nonAdjPartition G).mp hvCi).2
        have hv_xs : v ∈ xs := (hmem_xs v).mpr hvCi
        have hidx_lt : xs.idxOf v < Ci.card := hlen ▸ List.idxOf_lt_length_iff.mpr hv_xs
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx_lt, ?_⟩
        unfold extractSub at hvsub
        simp only [hvi, hi, ↓reduceIte] at hvsub
        exact hvsub
      · intro v₁ hv₁ v₂ hv₂ heq
        have h1 : v₁ ∈ xs := (hmem_xs v₁).mpr (Finset.mem_filter.mp hv₁).1
        have h2 : v₂ ∈ xs := (hmem_xs v₂).mpr (Finset.mem_filter.mp hv₂).1
        have hg1 : xs[xs.idxOf v₁]'(List.idxOf_lt_length_iff.mpr h1) = v₁ :=
          List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h1)
        have hg2 : xs[xs.idxOf v₂]'(List.idxOf_lt_length_iff.mpr h2) = v₂ :=
          List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h2)
        rw [← hg1, ← hg2]
        congr 1
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hm_rng, hml⟩
        have hm_lt : m < xs.length := hlen.symm ▸ Finset.mem_range.mp hm_rng
        let v := xs[m]
        have hv_xs : v ∈ xs := List.getElem_mem hm_lt
        have hvCi : v ∈ Ci := (hmem_xs v).mp hv_xs
        have hvi : (nonAdjIn G S v).card = i := ((mem_nonAdjPartition G).mp hvCi).2
        have hidx : xs.idxOf v = m := List.Nodup.idxOf_getElem hnd m hm_lt
        refine ⟨v, Finset.mem_filter.mpr ⟨hvCi, ?_⟩, hidx⟩
        unfold extractSub
        simp only [hvi, hi, ↓reduceIte]
        rw [hidx]
        exact hml
    exact hbij
  · intro v _ hgt
    unfold extractSub
    have hnot : ¬((nonAdjIn G S v).card ≤ k) := by omega
    simp [hnot]

/-- Exact characterization of Algorithm 2 (`Extract`): bucket $P_l$ ($0 \le l \le k$) equals
$\{v \in C \mid Sub(v) = l\}$. -/
theorem extractBuckets_eq_filter_sub (k : ℕ) (S C : Finset V) (l : Fin (k + 1)) :
    extractBuckets G k S C l = C.filter fun v => extractSub G k S C v = l.val := by
  have hloop : ∀ (n : ℕ), n ≤ k + 1 → ∀ (v : V),
      v ∈ extractLoop G k S C n (fun _ => ∅) l ↔
        v ∈ C ∧ (nonAdjIn G S v).card < n ∧ extractSub G k S C v = l.val := by
    intro n
    induction n with
    | zero =>
      intro _ v
      simp [extractLoop]
    | succ n ih =>
      intro hn v
      have hn_le : n ≤ k := by omega
      simp only [extractLoop]
      let xs := (nonAdjPartition G S C n).sort (· ≤ ·)
      have hnd : xs.Nodup := Finset.sort_nodup ..
      have hmem_xs : ∀ w, w ∈ xs ↔ w ∈ nonAdjPartition G S C n := fun w => Finset.mem_sort ..
      by_cases hne : xs ≠ []
      · rw [dite_eq_left_of_eq_true (eq_true hne)]
        rw [mem_moveChunks_iff k n (greedyColorCount G xs) (greedyColorCount_pos G hnd hne)
          xs 1 le_rfl _ l v, ih (by omega) v]
        constructor
        · rintro (⟨hvC, hlt, hsub⟩ | ⟨m, hm, hget, heq⟩)
          · exact ⟨hvC, Nat.lt_succ_of_lt hlt, hsub⟩
          · have hv_xs : v ∈ xs := hget ▸ List.getElem_mem hm
            have hvCn : v ∈ nonAdjPartition G S C n := (hmem_xs v).mp hv_xs
            rcases (mem_nonAdjPartition G).mp hvCn with ⟨hvC, hvn⟩
            have hidx : xs.idxOf v = m := hget ▸ List.Nodup.idxOf_getElem hnd m hm
            refine ⟨hvC, by omega, ?_⟩
            unfold extractSub
            simp only [hvn, hn_le, ↓reduceIte]
            change n + xs.idxOf v / greedyColorCount G xs = l.val
            rw [hidx]
            omega
        · rintro ⟨hvC, hlt, hsub⟩
          by_cases hvn : (nonAdjIn G S v).card < n
          · exact Or.inl ⟨hvC, hvn, hsub⟩
          · have hveq : (nonAdjIn G S v).card = n := by omega
            right
            have hvCn : v ∈ nonAdjPartition G S C n := (mem_nonAdjPartition G).mpr ⟨hvC, hveq⟩
            have hv_xs : v ∈ xs := (hmem_xs v).mpr hvCn
            have hm : xs.idxOf v < xs.length := List.idxOf_lt_length_iff.mpr hv_xs
            refine ⟨xs.idxOf v, hm, List.getElem_idxOf hm, ?_⟩
            unfold extractSub at hsub
            simp only [hveq, hn_le, ↓reduceIte] at hsub
            change n + xs.idxOf v / greedyColorCount G xs = l.val at hsub
            omega
      · rw [dite_eq_right_of_eq_false (eq_false hne)]
        push Not at hne
        rw [ih (by omega) v]
        constructor
        · rintro ⟨hvC, hlt, hsub⟩
          exact ⟨hvC, Nat.lt_succ_of_lt hlt, hsub⟩
        · rintro ⟨hvC, hlt, hsub⟩
          refine ⟨hvC, ?_, hsub⟩
          by_contra hge
          have hveq : (nonAdjIn G S v).card = n := by omega
          have hv_xs : v ∈ xs := (hmem_xs v).mpr ((mem_nonAdjPartition G).mpr ⟨hvC, hveq⟩)
          rw [hne] at hv_xs
          exact nomatch hv_xs
  ext v
  rw [extractBuckets, hloop (k + 1) le_rfl v, Finset.mem_filter]
  constructor
  · rintro ⟨hvC, _, hsub⟩
    exact ⟨hvC, hsub⟩
  · rintro ⟨hvC, hsub⟩
    refine ⟨hvC, ?_, hsub⟩
    by_contra hge
    have hgt : k < (nonAdjIn G S v).card := by omega
    have := (extractSub_isClubSub G k S C).gt_of_nonAdj_gt v hvC hgt
    have := l.2
    omega

/-- The buckets $P_0, \dots, P_k$ produced by Algorithm 2 (`Extract`) are pairwise disjoint
subsets of `C`. -/
theorem extractBuckets_pairwiseDisjoint (k : ℕ) (S C : Finset V) :
    ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint
      (extractBuckets G k S C) := by
  intro i _ j _ hne
  change Disjoint (extractBuckets G k S C i) (extractBuckets G k S C j)
  rw [extractBuckets_eq_filter_sub, extractBuckets_eq_filter_sub, Finset.disjoint_left]
  intro v hi hj
  exact hne (Fin.ext ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))

/-- The sorted candidate list $ord(C)$ induced by `extractSub`. -/
def extractOrd (k : ℕ) (S C : Finset V) : List V :=
  (C.sort (· ≤ ·)).mergeSort fun u v => decide (extractSub G k S C u ≤ extractSub G k S C v)

/-- `extractOrd` satisfies `IsSubOrdered C (extractSub G k S C)`. -/
theorem extractOrd_isSubOrdered (k : ℕ) (S C : Finset V) :
    IsSubOrdered C (extractSub G k S C) (extractOrd G k S C) := by
  unfold extractOrd
  let leSub : V → V → Bool := fun u v => decide (extractSub G k S C u ≤ extractSub G k S C v)
  have hperm : ((C.sort (· ≤ ·)).mergeSort leSub).Perm (C.sort (· ≤ ·)) :=
    List.mergeSort_perm _ _
  have hnd : ((C.sort (· ≤ ·)).mergeSort leSub).Nodup :=
    hperm.nodup_iff.mpr (Finset.sort_nodup ..)
  have htoF : ((C.sort (· ≤ ·)).mergeSort leSub).toFinset = C := by
    ext v
    rw [List.mem_toFinset, hperm.mem_iff, Finset.mem_sort]
  have hpw_le : ((C.sort (· ≤ ·)).mergeSort leSub).Pairwise (fun u v => leSub u v = true) :=
    List.pairwise_mergeSort
      (le := leSub)
      (fun a b c hab hbc => by
        simp only [leSub, decide_eq_true_eq] at hab hbc ⊢
        exact le_trans hab hbc)
      (fun a b => by
        simp only [leSub, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (extractSub G k S C a) (extractSub G k S C b))
      _
  have hpw : (((C.sort (· ≤ ·)).mergeSort leSub).map (extractSub G k S C)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact hpw_le.imp fun {a b} h => of_decide_eq_true h
  exact ⟨hnd, htoF, hpw⟩

/-- Main loop of Algorithm 1 (`ColorBound`, `main.tex:481-485`): adds vertices from
$P_1, \dots, P_k$ greedily while the remaining missing-edge budget `cap` allows. -/
def colorBoundLoop (k : ℕ) (P : Fin (k + 1) → Finset V) (i ub cap : ℕ) : ℕ :=
  if hi : i ≤ k then
    let sz := (P ⟨i, Nat.lt_succ_of_le hi⟩).card
    if i * sz ≤ cap then
      colorBoundLoop k P (i + 1) (ub + sz) (cap - i * sz)
    else
      ub + cap / i
  else
    ub
termination_by k + 1 - i

/-- **Algorithm 1 (`ColorBound(G, k, S, C)`, `main.tex:470-487`)**: computes the coloring-based
upper bound $CLUB_{G,k}(S)$ using `extractBuckets` and `colorBoundLoop`. -/
def colorBound (k : ℕ) (S C : Finset V) : ℕ :=
  let P := extractBuckets G k S C
  let ub := S.card + (P ⟨0, Nat.zero_lt_succ k⟩).card
  let cap := k - missingEdgeCount G S
  colorBoundLoop k P 1 ub cap

/-- Helper: prefix sum of `List.replicate n c ++ L`. -/
private theorem sum_take_replicate_append (n c : ℕ) (L : List ℕ) (t : ℕ) :
    ((List.replicate n c ++ L).take t).sum =
      min t n * c + (L.take (t - n)).sum := by
  rw [List.take_append, List.sum_append, List.take_replicate, List.sum_replicate,
    smul_eq_mul, List.length_replicate]

/-- Helper: decomposing a sorted list of natural numbers by filtering elements `≥ i`. -/
private theorem sorted_filter_ge_split {L : List ℕ} (hpw : L.Pairwise (· ≤ ·)) (i : ℕ) :
    L.filter (fun x => decide (i ≤ x)) =
      List.replicate (L.count i) i ++ L.filter (fun x => decide (i + 1 ≤ x)) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rcases List.pairwise_cons.mp hpw with ⟨haL, hpwL⟩
    by_cases hai : a < i
    · have h1 : ¬(i ≤ a) := by omega
      have h2 : ¬(i + 1 ≤ a) := by omega
      have hne : (a == i) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [List.filter_cons, decide_eq_false h1, decide_eq_false h2, List.count_cons,
        hne, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih hpwL
    · by_cases haeq : a = i
      · rw [haeq]
        have h1 : i ≤ i := le_rfl
        have h2 : ¬(i + 1 ≤ i) := by omega
        simp only [List.filter_cons, decide_eq_true h1, decide_eq_false h2, List.count_cons,
          beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
        rw [List.replicate_succ, List.cons_append, ih hpwL]
      · have hgt : i + 1 ≤ a := by omega
        have hge : i ≤ a := by omega
        have hcnt : L.count i = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          have := haL i hmem
          omega
        have hne : (a == i) = false := beq_eq_false_iff_ne.mpr haeq
        simp only [List.filter_cons, decide_eq_true hge, decide_eq_true hgt, List.count_cons,
          hne, hcnt, Bool.false_eq_true, ↓reduceIte]
        have hih := ih hpwL
        rw [hcnt, List.replicate_zero, List.nil_append] at hih
        simp [hih]

omit [LinearOrder V] in
/-- Inductive correspondence between `colorBoundLoop` and the maximum feasible prefix of a sorted
`ℕ`-list whose counts on `1 .. k` match `P`. -/
private theorem colorBoundLoop_eq_sup (k : ℕ) (P : Fin (k + 1) → Finset V) (L : List ℕ)
    (hpw : L.Pairwise (· ≤ ·))
    (hcnt : ∀ (j : Fin (k + 1)), L.count j.val = (P j).card) :
    ∀ (i ub cap : ℕ), 1 ≤ i → cap ≤ k →
      colorBoundLoop k P i ub cap =
        ub + ((Finset.range ((L.filter fun x => decide (i ≤ x)).length + 1)).filter fun t =>
          ((L.filter fun x => decide (i ≤ x)).take t).sum ≤ cap).sup id := by
  intro i
  induction hn : k + 1 - i using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    intro ub cap hi_pos hcap_le
    rw [colorBoundLoop]
    by_cases hik : i ≤ k
    · simp only [hik, ↓reduceDIte]
      set sz := (P ⟨i, Nat.lt_succ_of_le hik⟩).card
      set Li := L.filter fun x => decide (i ≤ x)
      set Li1 := L.filter fun x => decide (i + 1 ≤ x)
      have hsplit : Li = List.replicate sz i ++ Li1 := by
        simpa [Li, Li1, sz, hcnt ⟨i, Nat.lt_succ_of_le hik⟩] using
          sorted_filter_ge_split hpw i
      have hlen_Li : Li.length = sz + Li1.length := by
        rw [hsplit, List.length_append, List.length_replicate]
      by_cases hmul : i * sz ≤ cap
      · simp only [hmul, ↓reduceIte]
        have hih := ih (k + 1 - (i + 1)) (by omega) (i + 1) rfl (ub + sz) (cap - i * sz)
          (by omega) (by omega)
        rw [hih, Nat.add_assoc]
        congr 1
        change sz + ((Finset.range (Li1.length + 1)).filter fun t =>
            (Li1.take t).sum ≤ cap - i * sz).sup id =
          ((Finset.range (Li.length + 1)).filter fun t => (Li.take t).sum ≤ cap).sup id
        apply le_antisymm
        · have hS1_ne : ((Finset.range (Li1.length + 1)).filter fun t =>
              (Li1.take t).sum ≤ cap - i * sz).Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩⟩
          obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := Finset.exists_mem_eq_sup _ hS1_ne id
          rw [ht₁_eq]
          dsimp only [id]
          rcases Finset.mem_filter.mp ht₁_mem with ⟨ht₁_rng, ht₁_sum⟩
          have ht₁_le : t₁ ≤ Li1.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁_rng)
          have hsum_Li : (Li.take (sz + t₁)).sum ≤ cap := by
            rw [hsplit, sum_take_replicate_append, Nat.min_eq_right (Nat.le_add_right sz t₁),
              Nat.add_sub_cancel_left]
            have : sz * i = i * sz := Nat.mul_comm sz i
            omega
          exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hsum_Li⟩)
        · rw [Finset.sup_le_iff]
          intro t ht
          rcases Finset.mem_filter.mp ht with ⟨ht_rng, ht_sum⟩
          have ht_le : t ≤ sz + Li1.length := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_rng)
            omega
          by_cases hts : t ≤ sz
          · change t ≤ _
            omega
          · have ht_sub : t - sz ≤ Li1.length := by omega
            rw [hsplit, sum_take_replicate_append, Nat.min_eq_right (by omega)] at ht_sum
            have hmul_comm : sz * i = i * sz := Nat.mul_comm sz i
            have ht1_sum : (Li1.take (t - sz)).sum ≤ cap - i * sz := by omega
            have hle1 : t - sz ≤ ((Finset.range (Li1.length + 1)).filter fun u =>
                (Li1.take u).sum ≤ cap - i * sz).sup id :=
              Finset.le_sup (f := id) (Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht_sub), ht1_sum⟩)
            change t ≤ _
            omega
      · simp only [hmul, ↓reduceIte]
        have hq_lt : cap / i < sz :=
          (Nat.div_lt_iff_lt_mul hi_pos).mpr (by rw [Nat.mul_comm]; omega)
        congr 1
        apply le_antisymm
        · have hq_sum : (Li.take (cap / i)).sum ≤ cap := by
            rw [hsplit, sum_take_replicate_append, Nat.min_eq_left (le_of_lt hq_lt),
              Nat.sub_eq_zero_of_le (le_of_lt hq_lt), List.take_zero, List.sum_nil, add_zero]
            exact Nat.div_mul_le_self cap i
          exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hq_sum⟩)
        · rw [Finset.sup_le_iff]
          intro t ht
          rcases Finset.mem_filter.mp ht with ⟨_, ht_sum⟩
          change t ≤ cap / i
          by_contra hgt
          have hge : cap / i + 1 ≤ t := by omega
          have hle_sz : cap / i + 1 ≤ sz := by omega
          have htake_ge : (cap / i + 1) * i ≤ (Li.take t).sum := by
            rw [hsplit, sum_take_replicate_append]
            have hmin : cap / i + 1 ≤ min t sz := le_min hge hle_sz
            calc (cap / i + 1) * i ≤ min t sz * i := Nat.mul_le_mul_right i hmin
              _ ≤ min t sz * i + (Li1.take (t - sz)).sum := Nat.le_add_right _ _
          have hdiv_gt : cap < (cap / i + 1) * i := by
            have hdm := Nat.div_add_mod cap i
            have hml := Nat.mod_lt cap hi_pos
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (cap / i) i]
            omega
          omega
    · simp only [hik, ↓reduceDIte]
      have hzero : ((Finset.range ((L.filter fun x => decide (i ≤ x)).length + 1)).filter fun t =>
          ((L.filter fun x => decide (i ≤ x)).take t).sum ≤ cap).sup id = 0 := by
        apply Nat.eq_zero_of_le_zero
        rw [Finset.sup_le_iff]
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨ht_rng, ht_sum⟩
        change t ≤ 0
        by_contra hpos
        have ht_le : t ≤ (L.filter fun x => decide (i ≤ x)).length :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_rng)
        have h0_lt : 0 < ((L.filter fun x => decide (i ≤ x)).take t).length := by
          rw [List.length_take]; omega
        have hmem0 : ((L.filter fun x => decide (i ≤ x)).take t)[0] ∈
            L.filter fun x => decide (i ≤ x) :=
          (List.take_sublist t _).subset (List.getElem_mem h0_lt)
        have hge_i : i ≤ ((L.filter fun x => decide (i ≤ x)).take t)[0] :=
          of_decide_eq_true (List.mem_filter.mp hmem0).2
        have hle_sum : ((L.filter fun x => decide (i ≤ x)).take t)[0] ≤
            ((L.filter fun x => decide (i ≤ x)).take t).sum :=
          List.le_sum_of_mem (List.getElem_mem h0_lt)
        omega
      rw [hzero, add_zero]

/-- **Exact equivalence of Algorithm 1 (`ColorBound`) and Equation (1) (`CLUB`)**
(`main.tex:412, 470-487`). -/
theorem colorBound_eq_clubFromOrd (k : ℕ) (S C : Finset V) :
    colorBound G k S C =
      clubFromOrd G k S (extractSub G k S C) (extractOrd G k S C) := by
  let sub := extractSub G k S C
  let ordC := extractOrd G k S C
  let L := ordC.map sub
  let P := extractBuckets G k S C
  have hord : IsSubOrdered C sub ordC := extractOrd_isSubOrdered G k S C
  have hcnt : ∀ j : Fin (k + 1), L.count j.val = (P j).card := by
    intro j
    have hcount_gen : ∀ (M : List V), M.Nodup →
        (M.map sub).count j.val = (M.toFinset.filter fun v => sub v = j.val).card := by
      intro M
      induction M with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hnd
        rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
        have ha' : a ∉ tl.toFinset := by simpa using ha
        rw [List.map_cons, List.count_cons, List.toFinset_cons, Finset.filter_insert]
        by_cases h : sub a = j.val
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn),
            Finset.card_insert_of_notMem (by simp [ha']), ih hnd']
          simp [h]
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h), ih hnd']
          simp [beq_eq_false_iff_ne.mpr h]
    have h1 := hcount_gen ordC hord.nodup
    change (ordC.map sub).count j.val = (extractBuckets G k S C j).card
    rw [h1, hord.toFinset_eq, extractBuckets_eq_filter_sub]
  have hsplit0 : L = List.replicate (P ⟨0, Nat.zero_lt_succ k⟩).card 0 ++
      L.filter fun x => decide (1 ≤ x) := by
    have h0 := sorted_filter_ge_split hord.pairwise_le 0
    have hfilt0 : L.filter (fun x => decide (0 ≤ x)) = L := by
      rw [List.filter_eq_self]
      intro x _; simp
    rw [hfilt0, hcnt ⟨0, Nat.zero_lt_succ k⟩] at h0
    exact h0
  let p0 := (P ⟨0, Nat.zero_lt_succ k⟩).card
  let L1 := L.filter fun x => decide (1 ≤ x)
  have hlenL : L.length = p0 + L1.length := by
    rw [hsplit0, List.length_append, List.length_replicate]
  have hord_len : ordC.length = L.length := (List.length_map ..).symm
  unfold colorBound
  change colorBoundLoop k P 1 (S.card + p0) (k - missingEdgeCount G S) = _
  rw [colorBoundLoop_eq_sup k P L hord.pairwise_le hcnt 1 (S.card + p0)
    (k - missingEdgeCount G S) le_rfl (Nat.sub_le k _)]
  rw [clubFromOrd_eq, Nat.add_assoc]
  congr 1
  have hlb_eq : ∀ t, lbInc sub ordC t = (L.take t).sum := by
    intro t; rw [lbInc_eq, List.map_take]
  change p0 + ((Finset.range (L1.length + 1)).filter fun t =>
      (L1.take t).sum ≤ k - missingEdgeCount G S).sup id =
    ((Finset.range (ordC.length + 1)).filter fun t =>
      lbInc sub ordC t ≤ k - missingEdgeCount G S).sup id
  simp_rw [hlb_eq, hord_len]
  apply le_antisymm
  · have hne : ((Finset.range (L1.length + 1)).filter fun t =>
        (L1.take t).sum ≤ k - missingEdgeCount G S).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩⟩
    obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := Finset.exists_mem_eq_sup _ hne id
    rw [ht₁_eq]
    dsimp only [id]
    rcases Finset.mem_filter.mp ht₁_mem with ⟨ht₁_rng, ht₁_sum⟩
    have ht₁_le : t₁ ≤ L1.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁_rng)
    have hsum : (L.take (p0 + t₁)).sum ≤ k - missingEdgeCount G S := by
      rw [hsplit0, sum_take_replicate_append, Nat.mul_zero, zero_add, Nat.add_sub_cancel_left]
      exact ht₁_sum
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hsum⟩)
  · rw [Finset.sup_le_iff]
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht_rng, ht_sum⟩
    have ht_le : t ≤ p0 + L1.length := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_rng)
      omega
    by_cases htp : t ≤ p0
    · change t ≤ _; omega
    · rw [hsplit0, sum_take_replicate_append, Nat.mul_zero, zero_add] at ht_sum
      have hle1 : t - p0 ≤ ((Finset.range (L1.length + 1)).filter fun u =>
          (L1.take u).sum ≤ k - missingEdgeCount G S).sup id :=
        Finset.le_sup (f := id) (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), ht_sum⟩)
      change t ≤ _; omega

/-- **Soundness of `ColorBound`** (`main.tex:470-487`): every $k$-defective clique $T$ with
$S \subseteq T \subseteq S \cup C$ satisfies $|T| \le \text{ColorBound}(G, k, S, C)$. -/
theorem card_le_colorBound {k : ℕ} {S C T : Finset V}
    (hST : S ⊆ T) (hTsub : T ⊆ S ∪ C) (hT : IsKDefectiveClique G k T) :
    T.card ≤ colorBound G k S C := by
  rw [colorBound_eq_clubFromOrd]
  refine card_le_clubFromOrd G ?_ (extractSub_isClubSub G k S C)
    (extractOrd_isSubOrdered G k S C) hST hTsub hT
  intro i _
  have hcol := greedyColorCount_colorable G (Finset.sort_nodup (r := (· ≤ ·))
    (nonAdjPartition G S C i))
  have htoF : ((nonAdjPartition G S C i).sort (· ≤ ·)).toFinset = nonAdjPartition G S C i := by
    ext v; simp
  rw [htoF] at hcol
  exact hcol

/-- `colorBound` upper-bounds $\omega_{G[U],k}(S)$ with candidate set $C = U \setminus S$. -/
theorem maxDefectiveCliqueSizeOn_le_colorBound (k : ℕ) (U S : Finset V) :
    maxDefectiveCliqueSizeOn G k U S ≤ colorBound G k S (U \ S) := by
  rw [maxDefectiveCliqueSizeOn_le_iff]
  intro T hTU hST hT
  refine card_le_colorBound G hST ?_ hT
  intro w hw
  by_cases h : w ∈ S
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hTU hw, h⟩)

/-- `colorBound` is strictly no worse than KDBB's vertex upper bound (`main.tex:255, 365`). -/
theorem colorBound_le_kdbbUBVertex {k : ℕ} {S C : Finset V} {v : V}
    (hdisj : Disjoint (insert v S) C) :
    colorBound G k (insert v S) C ≤ kdbbUBVertex G k S C v := by
  rw [colorBound_eq_clubFromOrd]
  exact clubFromOrd_le_kdbbUBVertex G hdisj (extractSub_isClubSub G k (insert v S) C)
    (extractOrd_isSubOrdered G k (insert v S) C)

/-- `colorBound` is strictly no worse than KDBB's edge upper bound (`main.tex:255, 365`). -/
theorem colorBound_le_kdbbUBEdge {k : ℕ} {S C : Finset V} {u v : V}
    (hdisj : Disjoint (insert u (insert v S)) C) :
    colorBound G k (insert u (insert v S)) C ≤ kdbbUBEdge G k S C u v := by
  rw [colorBound_eq_clubFromOrd]
  exact clubFromOrd_le_kdbbUBEdge G hdisj (extractSub_isClubSub G k (insert u (insert v S)) C)
    (extractOrd_isSubOrdered G k (insert u (insert v S)) C)

/-- **Computable Rule 3 soundness** (`main.tex:604`): if `colorBound G k {v} (U.erase v) ≤ LB`,
removing `v` preserves $\max(LB, \omega_{G[U],k}(\emptyset))$. -/
theorem rule3_colorBound_preserves_max {k : ℕ} {U : Finset V} {v : V} {LB : ℕ}
    (hrule : colorBound G k {v} (U.erase v) ≤ LB) :
    max LB (maxDefectiveCliqueSizeOn G k (U.erase v) ∅) =
      max LB (maxDefectiveCliqueSizeOn G k U ∅) := by
  apply max_omega_erase_vertex_eq G
  have hsd : U \ {v} = U.erase v := by
    ext w; simp [and_comm]
  exact (hsd ▸ maxDefectiveCliqueSizeOn_le_colorBound G k U {v}).trans hrule

/-- **Computable Rule 4 soundness** (`main.tex:606`): if
`colorBound G k {u, v} ((U.erase u).erase v) ≤ LB`, removing edge `{u, v}` preserves
$\max(LB, \omega_{G[U],k}(\emptyset))$. -/
theorem rule4_colorBound_preserves_max {k : ℕ} {U : Finset V} {u v : V} {LB : ℕ}
    (hrule : colorBound G k {u, v} ((U.erase u).erase v) ≤ LB) :
    max LB (maxDefectiveCliqueSizeOn (G.deleteEdges {s(u, v)}) k U ∅) =
      max LB (maxDefectiveCliqueSizeOn G k U ∅) := by
  apply max_omega_deleteEdge_eq G
  have hsd : U \ {u, v} = (U.erase u).erase v := by
    ext w; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
  exact (hsd ▸ maxDefectiveCliqueSizeOn_le_colorBound G k U {u, v}).trans hrule

/-- When $C = \emptyset$, `colorBound G k S ∅ = |S|`. -/
theorem colorBound_empty (k : ℕ) (S : Finset V) : colorBound G k S ∅ = S.card := by
  rw [colorBound_eq_clubFromOrd, clubFromOrd_eq]
  have hord := extractOrd_isSubOrdered G k S ∅
  have hnil : extractOrd G k S ∅ = [] := by
    rw [← List.toFinset_eq_empty_iff]
    exact hord.toFinset_eq
  rw [hnil]
  simp

end ExtractAndColorBound

end Papers.arxiv_2308_07235

end
