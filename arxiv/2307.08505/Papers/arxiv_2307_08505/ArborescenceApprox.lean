module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Kumar Gautam, Anjeneya Swami Kare, S.
   Durga Bhavani, "Approximation Algorithms for the Graph Burning on Cactus and Directed Trees",
   arXiv:2307.08505, https://arxiv.org/abs/2307.08505. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08505.Polytree

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# `1.905`-Approximation for Single-Rooted Directed Trees: Section 5 (`arXiv:2307.08505`)

Formalizes Section 5 of `arXiv:2307.08505`:

* Executable `List`-based **Algorithm 4** (`mergeAndBurnList`, `MERGE-AND-BURN`,
  `main.tex:706-756`) and **Algorithm 5** (`getCentersSingleRootedList`,
  `arborescenceBurnApprox1905List`, `main.tex:758-787`), with LCA computation via ancestor chains
  (`ancChainList`, `lcaWithDistsList`).
* **Lemma `lem:first1`** (`card_bs_gt_imp_lt_digraphBurningNumber_arb`, `main.tex:658-664`):
  `|BS| > b → b < b(T)`.
* **Lemma `lm:bvertex`** (`card_outBall_inter_subpaths_le`, `main.tex:812-832`):
  any single fire source with burning range `R ≤ b - 1` burns at most `R + 1` vertices (in
  particular, range `b - 1` burns at most `b` vertices) in the disjoint subpath set `S`.
* **Lemma `lem:ele`** (`lt_digraphBurningNumber_of_card_gt_triangular`, `main.tex:850-856`):
  `|S| > b * (b + 1) / 2 → b < b(T)`.
* **Theorem 4** (`arborescenceBurnApprox1905List_spec`,
  `exists_arborescence_burningSeq_approx_1905`, `main.tex:873-876`):
  unconditional `1.905`-approximation (length `≤ (381 * b(T)) / 200`, hence `≤ 1.905 * b(T)`) for
  every finite single-rooted directed tree (arborescence).
-/

public section

namespace Papers.arxiv_2307_08505

/-! ### Executable `List`-based LCA and Algorithms 4 & 5 -/

section ExecutableArb

/-- Unique incoming parent of vertex `v` in `adj`, or `none` if `v` is a root (`inDeg = 0`). -/
@[expose] def parentOfList (adj : List (List Bool)) (v : ℕ) : Option ℕ :=
  (List.range adj.length).find? fun u ↦ digraphAdjGet adj u v

/-- One upward step extending a root-ward ancestor chain `[cur, ..., v]`. -/
@[expose] def ancStepList (adj : List (List Bool)) (st : List ℕ) : List ℕ :=
  match st with
  | [] => []
  | cur :: _ =>
    match parentOfList adj cur with
    | some p => p :: st
    | none => st

/-- Root-to-`v` ancestor chain `[r, ..., v]` computed by `n` parent-following steps. -/
@[expose] def ancChainList (adj : List (List Bool)) (v : ℕ) : List ℕ :=
  (List.range adj.length).foldl (fun st _ ↦ ancStepList adj st) [v]

/-- Length of the common prefix of two root-to-vertex chains (in an arborescence, equal entries at
index `i` force equal entries at all `j ≤ i`). -/
@[expose] def commonPrefixLenList (bound : ℕ) (cu cv : List ℕ) : ℕ :=
  ((List.range bound).filter fun i ↦
    i < cu.length && i < cv.length && (cu.getD i 0 == cv.getD i 0)).length

/-- Compute `(lca(u, v), dist(lca, u), dist(lca, v))` in an arborescence represented by `adj`. -/
@[expose] def lcaWithDistsList (adj : List (List Bool)) (u v : ℕ) : ℕ × ℕ × ℕ :=
  let cu := ancChainList adj u
  let cv := ancChainList adj v
  let k := commonPrefixLenList (adj.length + 1) cu cv
  (cu.getD (k - 1) 0, cu.length - k, cv.length - k)

/-- One greedy maximal-matching step of Algorithm 4 (`MERGE-AND-BURN`): pair the head `u` with the
first remaining center `v` whose LCA is within distance `dMerge` of both `u` and `v` (up to `mCap`
merges), otherwise move `u` to `unmerged`. -/
@[expose] def mergeStepList (adj : List (List Bool)) (mCap dMerge : ℕ)
    (st : List ℕ × List ℕ × List ℕ) : List ℕ × List ℕ × List ℕ :=
  match st.1 with
  | [] => st
  | u :: rest =>
    if st.2.1.length < mCap then
      match rest.find? fun v ↦
          let info := lcaWithDistsList adj u v
          info.2.1 ≤ dMerge && info.2.2 ≤ dMerge with
      | some v =>
        let info := lcaWithDistsList adj u v
        (rest.erase v, st.2.1 ++ [info.1], st.2.2)
      | none => (rest, st.2.1, st.2.2 ++ [u])
    else
      (rest, st.2.1, st.2.2 ++ [u])

/-- **Algorithm 4 (`MERGE-AND-BURN`, `main.tex:706-756`)**:
given guess `b ≥ 1` and center list `bs`, returns `some seq` of length `≤ (381 * b) / 200` if `bs`
can be scheduled within the `1.905 * b` budget, or `none` to certify `b < b(T)`. -/
@[expose] def mergeAndBurnList (adj : List (List Bool)) (b : ℕ) (bs : List ℕ) : Option (List ℕ) :=
  if bs.length ≤ b then
    if b ≤ 10 then
      some (bs ++ List.replicate (b - 1) 0)
    else
      let M := (381 * b) / 200
      let N := M - b + 1
      let mCap := 2 * b - M - 1
      let dMerge := 2 * M - 3 * b + 2
      let finalSt := (List.range adj.length).foldl
        (fun st _ ↦ mergeStepList adj mCap dMerge st) (bs, [], [])
      if finalSt.2.1.length + finalSt.2.2.length ≤ N then
        some (finalSt.2.1 ++ finalSt.2.2 ++
          List.replicate (M - finalSt.2.1.length - finalSt.2.2.length) 0)
      else
        none
  else
    none

/-- **Algorithm 5 (`GET-CENTERS-FOR-SINGLE-ROOTED-TREE`, `main.tex:758-787`)**:
extract centers `BS` via `getCentersPolytreeList` and run `mergeAndBurnList`. -/
@[expose] def getCentersSingleRootedList (adj : List (List Bool)) (b : ℕ) : Option (List ℕ) :=
  mergeAndBurnList adj b (getCentersPolytreeList adj b).1

/-- Executable `1.905`-approximation for graph burning on single-rooted directed trees
(`Theorem 4`, `main.tex:873-876`). -/
@[expose] def arborescenceBurnApprox1905List (adj : List (List Bool)) : List ℕ :=
  let n := adj.length
  match (List.range n).findSome? fun k ↦ getCentersSingleRootedList adj (k + 1) with
  | some seq => seq
  | none => List.range n

lemma parentOfList_eq (adj : List (List Bool)) (v : ℕ) :
    parentOfList adj v = (List.range adj.length).find? fun u ↦ digraphAdjGet adj u v := rfl

lemma ancStepList_nil (adj : List (List Bool)) : ancStepList adj [] = [] := rfl

lemma ancStepList_cons (adj : List (List Bool)) (cur : ℕ) (tl : List ℕ) :
    ancStepList adj (cur :: tl) =
      match parentOfList adj cur with | some p => p :: cur :: tl | none => cur :: tl := rfl

lemma ancChainList_eq (adj : List (List Bool)) (v : ℕ) :
    ancChainList adj v = (List.range adj.length).foldl (fun st _ ↦ ancStepList adj st) [v] := rfl

lemma commonPrefixLenList_eq (bound : ℕ) (cu cv : List ℕ) :
    commonPrefixLenList bound cu cv =
      ((List.range bound).filter fun i ↦
        i < cu.length && i < cv.length && (cu.getD i 0 == cv.getD i 0)).length := rfl

lemma lcaWithDistsList_fst (adj : List (List Bool)) (u v : ℕ) :
    (lcaWithDistsList adj u v).1 =
      (ancChainList adj u).getD
        (commonPrefixLenList (adj.length + 1) (ancChainList adj u) (ancChainList adj v) - 1) 0 :=
  rfl

lemma mergeStepList_nil (adj : List (List Bool)) (mCap dMerge : ℕ) (mrg unm : List ℕ) :
    mergeStepList adj mCap dMerge ([], mrg, unm) = ([], mrg, unm) := rfl

lemma mergeStepList_cons (adj : List (List Bool)) (mCap dMerge u : ℕ) (rest mrg unm : List ℕ) :
    mergeStepList adj mCap dMerge (u :: rest, mrg, unm) =
      if mrg.length < mCap then
        match rest.find? fun v ↦
            let info := lcaWithDistsList adj u v
            info.2.1 ≤ dMerge && info.2.2 ≤ dMerge with
        | some v => (rest.erase v, mrg ++ [(lcaWithDistsList adj u v).1], unm)
        | none => (rest, mrg, unm ++ [u])
      else (rest, mrg, unm ++ [u]) := rfl

lemma mergeAndBurnList_eq (adj : List (List Bool)) (b : ℕ) (bs : List ℕ) :
    mergeAndBurnList adj b bs =
      if bs.length ≤ b then
        if b ≤ 10 then some (bs ++ List.replicate (b - 1) 0)
        else
          let M := (381 * b) / 200
          let N := M - b + 1
          let finalSt := (List.range adj.length).foldl
            (fun st _ ↦ mergeStepList adj (2 * b - M - 1) (2 * M - 3 * b + 2) st) (bs, [], [])
          if finalSt.2.1.length + finalSt.2.2.length ≤ N then
            some (finalSt.2.1 ++ finalSt.2.2 ++
              List.replicate (M - finalSt.2.1.length - finalSt.2.2.length) 0)
          else none
      else none := rfl

lemma arborescenceBurnApprox1905List_eq (adj : List (List Bool)) :
    arborescenceBurnApprox1905List adj =
      match (List.range adj.length).findSome? fun k ↦ getCentersSingleRootedList adj (k + 1) with
      | some seq => seq
      | none => List.range adj.length := rfl

end ExecutableArb

/-! ### Arborescence depth, ancestor chains, and LCA specifications -/

section ArbTheory

variable {n : ℕ}

lemma arb_unique_parent {V : Type*} {D : Digraph V} {r : V} (hT : D.IsOutArborescence r)
    {u₁ u₂ v : V} (h1 : D.Adj u₁ v) (h2 : D.Adj u₂ v) : u₁ = u₂ :=
  (Digraph.IsBranching.of_isOutArborescence hT).in_unique h1 h2

lemma arb_depth_step {V : Type*} {D : Digraph V} {r : V} (hT : D.IsOutArborescence r)
    {u v : V} (huv : D.Adj u v) :
    digraphDist D r v = digraphDist D r u + 1 := by
  obtain ⟨hno, -, hreach⟩ := Digraph.isOutArborescence_iff.mp hT
  apply le_antisymm
  · exact le_trans (digraphDist_triangle (hreach u) (.single huv))
      (Nat.add_le_add_left (digraphDist_le_of_reachIn (.of_adj huv)) _)
  · set d := digraphDist D r v
    have hrv : DigraphReachIn D d r v := digraphReachIn_digraphDist (hreach v)
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0, digraphReachIn_zero_iff] at hrv
      exact hno u (hrv ▸ huv)
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le' hd_pos
    rw [hd'] at hrv
    rcases digraphReachIn_succ_right_iff.mp hrv with hlt | ⟨w, hrw, hwv⟩
    · have := digraphDist_le_of_reachIn hlt
      omega
    · have hwu : w = u := arb_unique_parent hT hwv huv
      have := digraphDist_le_of_reachIn (hwu ▸ hrw)
      omega

lemma arb_depth_add_dist {V : Type*} {D : Digraph V} {r : V} (hT : D.IsOutArborescence r)
    {x y : V} (hxy : Relation.ReflTransGen D.Adj x y) :
    digraphDist D r y = digraphDist D r x + digraphDist D x y := by
  obtain ⟨-, -, hreach⟩ := Digraph.isOutArborescence_iff.mp hT
  have haux : digraphDist D r x ≤ digraphDist D r y ∧
      DigraphReachIn D (digraphDist D r y - digraphDist D r x) x y := by
    induction hxy with
    | refl => exact ⟨le_rfl, by simpa using DigraphReachIn.refl 0 x⟩
    | tail _ hyz ih =>
      have hstep := arb_depth_step hT hyz
      refine ⟨by omega, ?_⟩
      have htr := ih.2.trans (.of_adj hyz)
      exact htr.mono (by omega)
  have hle1 : digraphDist D x y ≤ digraphDist D r y - digraphDist D r x :=
    digraphDist_le_of_reachIn haux.2
  have hle2 : digraphDist D r y ≤ digraphDist D r x + digraphDist D x y :=
    digraphDist_triangle (hreach x) hxy
  omega

lemma arb_eq_of_reach_same_depth {V : Type*} {D : Digraph V} {r : V} (hT : D.IsOutArborescence r)
    {x y : V} (hxy : Relation.ReflTransGen D.Adj x y)
    (heq : digraphDist D r x = digraphDist D r y) : x = y := by
  have hd := arb_depth_add_dist hT hxy
  have h0 : digraphDist D x y = 0 := by omega
  have hr := digraphReachIn_digraphDist hxy
  rw [h0, digraphReachIn_zero_iff] at hr
  exact hr

lemma arb_comparable_of_common_desc {V : Type*} {D : Digraph V} {r : V}
    (hT : D.IsOutArborescence r) {x u y : V}
    (hxy : Relation.ReflTransGen D.Adj x y) (huy : Relation.ReflTransGen D.Adj u y) :
    Relation.ReflTransGen D.Adj x u ∨ Relation.ReflTransGen D.Adj u x := by
  obtain ⟨d₁, hd₁⟩ := exists_digraphReachIn_of_reflTransGen hxy
  obtain ⟨d₂, hd₂⟩ := exists_digraphReachIn_of_reflTransGen huy
  suffices ∀ s, ∀ {a b c : V} {k₁ k₂ : ℕ}, k₁ + k₂ ≤ s →
      DigraphReachIn D k₁ a c → DigraphReachIn D k₂ b c →
      Relation.ReflTransGen D.Adj a b ∨ Relation.ReflTransGen D.Adj b a from
    this (d₁ + d₂) le_rfl hd₁ hd₂
  intro s
  induction s with
  | zero =>
    intro a b c k₁ k₂ hs ha hb
    have h1 : k₁ = 0 := by omega
    have h2 : k₂ = 0 := by omega
    rw [h1, digraphReachIn_zero_iff] at ha
    rw [h2, digraphReachIn_zero_iff] at hb
    exact Or.inl (ha.trans hb.symm ▸ .refl)
  | succ s ih =>
    intro a b c k₁ k₂ hs ha hb
    by_cases hac : a = c
    · exact Or.inr (hac ▸ hb.to_reflTransGen)
    by_cases hbc : b = c
    · exact Or.inl (hbc ▸ ha.to_reflTransGen)
    have hk₁ : 1 ≤ k₁ := by
      by_contra h0
      have : k₁ = 0 := by omega
      rw [this, digraphReachIn_zero_iff] at ha
      exact hac ha
    have hk₂ : 1 ≤ k₂ := by
      by_contra h0
      have : k₂ = 0 := by omega
      rw [this, digraphReachIn_zero_iff] at hb
      exact hbc hb
    obtain ⟨k₁', rfl⟩ := Nat.exists_eq_add_of_le' hk₁
    obtain ⟨k₂', rfl⟩ := Nat.exists_eq_add_of_le' hk₂
    rcases digraphReachIn_succ_right_iff.mp ha with ha0 | ⟨p₁, hap₁, hp₁c⟩
    · exact ih (by omega) ha0 hb
    · rcases digraphReachIn_succ_right_iff.mp hb with hb0 | ⟨p₂, hbp₂, hp₂c⟩
      · exact ih (by omega) ha hb0
      · have hp : p₁ = p₂ := arb_unique_parent hT hp₁c hp₂c
        exact ih (by omega) hap₁ (hp ▸ hbp₂)

lemma arb_depth_lt_n {D : Digraph (Fin n)} {r : Fin n} (hT : D.IsOutArborescence r)
    (v : Fin n) : digraphDist D r v < n := by
  obtain ⟨-, -, hreach⟩ := Digraph.isOutArborescence_iff.mp hT
  set d := digraphDist D r v
  have hrv : DigraphReachIn D d r v := digraphReachIn_digraphDist (hreach v)
  -- Build a chain of `d + 1` vertices with depths `0, 1, ..., d`!
  have hchain : ∀ k (hk : k ≤ d), ∃ x : Fin n, digraphDist D r x = k := by
    suffices ∀ m (u : Fin n), DigraphReachIn D m r u → digraphDist D r u = m →
        ∀ k ≤ m, ∃ x : Fin n, digraphDist D r x = k from this d v hrv rfl
    intro m
    induction m with
    | zero =>
      intro u _ hu k hk
      have hk0 : k = 0 := by omega
      exact ⟨u, by omega⟩
    | succ m ih =>
      intro u hru hu k hk
      by_cases hkeq : k = m + 1
      · exact ⟨u, by omega⟩
      · rcases digraphReachIn_succ_right_iff.mp hru with hlt | ⟨w, hrw, hwu⟩
        · have := digraphDist_le_of_reachIn hlt; omega
        · have hdw : digraphDist D r w = m := by
            have := arb_depth_step hT hwu; omega
          exact ih w hrw hdw k (by omega)
  choose f hf using hchain
  have hinj : Function.Injective (fun j : Fin (d + 1) ↦ f j.val (by omega)) := by
    intro a b hab
    have := congrArg (digraphDist D r) hab
    rw [hf a.val (by omega), hf b.val (by omega)] at this
    exact Fin.ext this
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hle
  omega

/-- Exact specification of `parentOfList` on a single-rooted tree `D`. -/
lemma parentOfList_spec {adj : List (List Bool)} {D : Digraph (Fin n)} {r : Fin n}
    (hT : D.IsOutArborescence r) (hadj : MatchesDigraphAdj adj D) (v : Fin n) :
    (v = r → parentOfList adj v.val = none) ∧
    (v ≠ r → ∃ p : Fin n, parentOfList adj v.val = some p.val ∧ D.Adj p v) := by
  obtain ⟨hno, huniq, -⟩ := Digraph.isOutArborescence_iff.mp hT
  constructor
  · intro hvr
    subst hvr
    unfold parentOfList
    rw [List.find?_eq_none]
    intro u hu
    rw [List.mem_range, hadj.1] at hu
    simp only [Bool.not_eq_true]
    by_contra htrue
    have htrue' : digraphAdjGet adj u v.val = true := by simpa using htrue
    exact hno ⟨u, hu⟩ ((hadj.2 ⟨u, hu⟩ v).mp htrue')
  · intro hvr
    obtain ⟨p, hpv, hp_uniq⟩ := huniq v hvr
    refine ⟨p, ?_, hpv⟩
    unfold parentOfList
    cases hf : (List.range adj.length).find? fun u ↦ digraphAdjGet adj u v.val with
    | none =>
      have hfalse := List.find?_eq_none.mp hf p.val (List.mem_range.mpr (hadj.1.symm ▸ p.isLt))
      have htrue := (hadj.2 p v).mpr hpv
      simp [htrue] at hfalse
    | some u =>
      have hu_lt : u < n := by
        have hm := List.mem_of_find?_eq_some hf
        rw [List.mem_range, hadj.1] at hm; exact hm
      have hu_adj : D.Adj ⟨u, hu_lt⟩ v :=
        (hadj.2 ⟨u, hu_lt⟩ v).mp (by simpa using List.find?_some hf)
      have heq : (⟨u, hu_lt⟩ : Fin n) = p := hp_uniq ⟨u, hu_lt⟩ hu_adj
      exact congrArg some (congrArg Fin.val heq)

/-- Exact specification of `ancChainList` on a single-rooted tree `D`:
for every `v : Fin n`, `cu := ancChainList adj v.val` is the unique directed path `[r, ..., v]`
from `r` to `v` of length `digraphDist D r v + 1`. -/
lemma ancChainList_spec {adj : List (List Bool)} {D : Digraph (Fin n)} {r : Fin n}
    (hT : D.IsOutArborescence r) (hadj : MatchesDigraphAdj adj D) (v : Fin n) :
    let cu := ancChainList adj v.val
    cu.length = digraphDist D r v + 1 ∧
    (∀ x ∈ cu, x < n) ∧
    (∀ (j : ℕ) (hj : j < cu.length),
      ∃ w : Fin n, cu[j]'hj = w.val ∧ digraphDist D r w = j ∧
        Relation.ReflTransGen D.Adj w v) ∧
    (∀ (j : ℕ) (hj : j + 1 < cu.length),
      ∃ u w : Fin n, cu[j]'(by omega) = u.val ∧ cu[j + 1]'hj = w.val ∧ D.Adj u w) := by
  set d := digraphDist D r v
  have hd_lt : d < n := arb_depth_lt_n hT v
  -- Loop invariant after `k` steps of `ancStepList`:
  have hinv : ∀ k,
      let st := (List.range k).foldl (fun s _ ↦ ancStepList adj s) [v.val]
      st.length = min (d + 1) (k + 1) ∧
      (∀ x ∈ st, x < n) ∧
      (∀ (j : ℕ) (hj : j < st.length),
        ∃ w : Fin n, st[j]'hj = w.val ∧
          digraphDist D r w = d - (st.length - 1 - j) ∧
          Relation.ReflTransGen D.Adj w v) ∧
      (∀ (j : ℕ) (hj : j + 1 < st.length),
        ∃ u w : Fin n, st[j]'(by omega) = u.val ∧ st[j + 1]'hj = w.val ∧ D.Adj u w) := by
    intro k
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, List.length_singleton, Nat.min_eq_right
        (Nat.succ_le_succ (Nat.zero_le d))]
      refine ⟨trivial, fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact v.isLt, fun j hj ↦ ?_,
        fun j hj ↦ by simp at hj⟩
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      exact ⟨v, rfl, by simp [d], .refl⟩
    | succ k ih =>
      dsimp only at ih ⊢
      have hstep_fold : (List.range (k + 1)).foldl (fun s _ ↦ ancStepList adj s) [v.val] =
          ancStepList adj ((List.range k).foldl (fun s _ ↦ ancStepList adj s) [v.val]) := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      suffices ∀ st1, st1 = ancStepList adj
            ((List.range k).foldl (fun s _ ↦ ancStepList adj s) [v.val]) →
          st1.length = min (d + 1) (k + 1 + 1) ∧
          (∀ x ∈ st1, x < n) ∧
          (∀ (j : ℕ) (hj : j < st1.length),
            ∃ w : Fin n, st1[j]'hj = w.val ∧
              digraphDist D r w = d - (st1.length - 1 - j) ∧
              Relation.ReflTransGen D.Adj w v) ∧
          (∀ (j : ℕ) (hj : j + 1 < st1.length),
            ∃ u w : Fin n, st1[j]'(by omega) = u.val ∧ st1[j + 1]'hj = w.val ∧ D.Adj u w) from
        this _ hstep_fold
      rintro _ rfl
      suffices ∀ st : List ℕ,
          (st.length = min (d + 1) (k + 1) ∧
          (∀ x ∈ st, x < n) ∧
          (∀ (j : ℕ) (hj : j < st.length),
            ∃ w : Fin n, st[j]'hj = w.val ∧
              digraphDist D r w = d - (st.length - 1 - j) ∧
              Relation.ReflTransGen D.Adj w v) ∧
          (∀ (j : ℕ) (hj : j + 1 < st.length),
            ∃ u w : Fin n, st[j]'(by omega) = u.val ∧ st[j + 1]'hj = w.val ∧ D.Adj u w)) →
          (ancStepList adj st).length = min (d + 1) (k + 1 + 1) ∧
          (∀ x ∈ ancStepList adj st, x < n) ∧
          (∀ (j : ℕ) (hj : j < (ancStepList adj st).length),
            ∃ w : Fin n, (ancStepList adj st)[j]'hj = w.val ∧
              digraphDist D r w = d - ((ancStepList adj st).length - 1 - j) ∧
              Relation.ReflTransGen D.Adj w v) ∧
          (∀ (j : ℕ) (hj : j + 1 < (ancStepList adj st).length),
            ∃ u w : Fin n, (ancStepList adj st)[j]'(by omega) = u.val ∧
              (ancStepList adj st)[j + 1]'hj = w.val ∧ D.Adj u w) from
        this _ ih
      rintro st ⟨hlen, hlt, hvert, hedge⟩
      cases st with
      | nil => simp at hlen
      | cons cur tl =>
        have hcur_lt : cur < n := hlt cur List.mem_cons_self
        let curF : Fin n := ⟨cur, hcur_lt⟩
        obtain ⟨w0, hw0_val, hw0_dep, hw0_reach⟩ := hvert 0 (by simp)
        have hw0_eq : w0 = curF := Fin.ext (by simpa using hw0_val.symm)
        subst hw0_eq
        by_cases hcr : curF = r
        · have hpar := (parentOfList_spec hT hadj curF).1 hcr
          have hdep0 : digraphDist D r curF = 0 := by rw [hcr]; exact digraphDist_self D r
          have hstep_eq : ancStepList adj (cur :: tl) = cur :: tl := by
            change parentOfList adj cur = none at hpar
            unfold ancStepList; simp [hpar]
          have hslen : (cur :: tl).length = d + 1 := by
            rw [hdep0] at hw0_dep
            have : (cur :: tl).length ≤ d + 1 := by omega
            omega
          suffices ∀ s, s = cur :: tl →
              s.length = min (d + 1) (k + 1 + 1) ∧
              (∀ x ∈ s, x < n) ∧
              (∀ (j : ℕ) (hj : j < s.length),
                ∃ w : Fin n, s[j]'hj = w.val ∧
                  digraphDist D r w = d - (s.length - 1 - j) ∧
                  Relation.ReflTransGen D.Adj w v) ∧
              (∀ (j : ℕ) (hj : j + 1 < s.length),
                ∃ u w : Fin n, s[j]'(by omega) = u.val ∧ s[j + 1]'hj = w.val ∧ D.Adj u w) from
            this _ hstep_eq
          rintro _ rfl
          refine ⟨by omega, hlt, fun j hj ↦ ?_, hedge⟩
          obtain ⟨w, hwv, hwd, hwr⟩ := hvert j hj
          exact ⟨w, hwv, by omega, hwr⟩
        · obtain ⟨p, hp_eq, hp_adj⟩ := (parentOfList_spec hT hadj curF).2 hcr
          have hp_dep : digraphDist D r p + 1 = digraphDist D r curF :=
            (arb_depth_step hT hp_adj).symm
          have hst_lt : (cur :: tl).length < d + 1 := by
            have : 1 ≤ digraphDist D r curF := by omega
            omega
          have hmin_eq : min (d + 1) (k + 1 + 1) = (cur :: tl).length + 1 := by
            have : (cur :: tl).length = k + 1 := by omega
            omega
          have hstep_eq : ancStepList adj (cur :: tl) = p.val :: cur :: tl := by
            change parentOfList adj cur = some p.val at hp_eq
            unfold ancStepList; simp [hp_eq]
          suffices ∀ s, s = p.val :: cur :: tl →
              s.length = min (d + 1) (k + 1 + 1) ∧
              (∀ x ∈ s, x < n) ∧
              (∀ (j : ℕ) (hj : j < s.length),
                ∃ w : Fin n, s[j]'hj = w.val ∧
                  digraphDist D r w = d - (s.length - 1 - j) ∧
                  Relation.ReflTransGen D.Adj w v) ∧
              (∀ (j : ℕ) (hj : j + 1 < s.length),
                ∃ u w : Fin n, s[j]'(by omega) = u.val ∧ s[j + 1]'hj = w.val ∧ D.Adj u w) from
            this _ hstep_eq
          rintro _ rfl
          refine ⟨by simp [hmin_eq], ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | htl
            · exact p.isLt
            · exact hlt x htl
          · intro j hj
            cases j with
            | zero =>
              refine ⟨p, rfl, ?_, .head hp_adj hw0_reach⟩
              simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero] at hw0_dep ⊢
              omega
            | succ j =>
              have hj' : j < (cur :: tl).length := by simp at hj ⊢; omega
              obtain ⟨w, hwv, hwd, hwr⟩ := hvert j hj'
              refine ⟨w, hwv, ?_, hwr⟩
              simp only [List.length_cons] at hwd ⊢
              omega
          · intro j hj
            cases j with
            | zero => exact ⟨p, curF, rfl, rfl, hp_adj⟩
            | succ j =>
              have hj' : j + 1 < (cur :: tl).length := by simp at hj ⊢; omega
              obtain ⟨u, w, huv, hwv, had⟩ := hedge j hj'
              exact ⟨u, w, huv, hwv, had⟩
  have hres := hinv n
  have hfold_eq : ancChainList adj v.val =
      (List.range n).foldl (fun s _ ↦ ancStepList adj s) [v.val] := by
    unfold ancChainList; rw [hadj.1]
  dsimp only
  suffices ∀ cu, cu = (List.range n).foldl (fun s _ ↦ ancStepList adj s) [v.val] →
      cu.length = d + 1 ∧
      (∀ x ∈ cu, x < n) ∧
      (∀ (j : ℕ) (hj : j < cu.length),
        ∃ w : Fin n, cu[j]'hj = w.val ∧ digraphDist D r w = j ∧
          Relation.ReflTransGen D.Adj w v) ∧
      (∀ (j : ℕ) (hj : j + 1 < cu.length),
        ∃ u w : Fin n, cu[j]'(by omega) = u.val ∧ cu[j + 1]'hj = w.val ∧ D.Adj u w) from
    this _ hfold_eq
  rintro _ rfl
  obtain ⟨hlen, hlt, hvert, hedge⟩ := hres
  have hlen' : ((List.range n).foldl (fun s _ ↦ ancStepList adj s) [v.val]).length = d + 1 := by
    omega
  refine ⟨hlen', hlt, fun j hj ↦ ?_, hedge⟩
  obtain ⟨w, hwv, hwd, hwr⟩ := hvert j hj
  exact ⟨w, hwv, by omega, hwr⟩

/-- Exact specification of `lcaWithDistsList` on a single-rooted tree `D`. -/
lemma lcaWithDistsList_spec {adj : List (List Bool)} {D : Digraph (Fin n)} {r : Fin n}
    (hT : D.IsOutArborescence r) (hadj : MatchesDigraphAdj adj D) (u v : Fin n) :
    let info := lcaWithDistsList adj u.val v.val
    ∃ l : Fin n,
      l.val = info.1 ∧
      Relation.ReflTransGen D.Adj l u ∧
      Relation.ReflTransGen D.Adj l v ∧
      info.2.1 = digraphDist D l u ∧
      info.2.2 = digraphDist D l v ∧
      ∀ a : Fin n, Relation.ReflTransGen D.Adj a u → Relation.ReflTransGen D.Adj a v →
        digraphDist D r a ≤ digraphDist D r l := by
  classical
  set cu := ancChainList adj u.val
  set cv := ancChainList adj v.val
  obtain ⟨hcu_len, hcu_lt, hcu_v, -⟩ := ancChainList_spec hT hadj u
  obtain ⟨hcv_len, hcv_lt, hcv_v, -⟩ := ancChainList_spec hT hadj v
  change cu.length = digraphDist D r u + 1 at hcu_len
  change cv.length = digraphDist D r v + 1 at hcv_len
  have hcu_le : cu.length ≤ n := by have := arb_depth_lt_n hT u; omega
  have hcv_le : cv.length ≤ n := by have := arb_depth_lt_n hT v; omega
  let P : ℕ → Bool := fun i ↦ i < cu.length && i < cv.length && (cu.getD i 0 == cv.getD i 0)
  have hP_iff : ∀ i, P i = true ↔ i < cu.length ∧ i < cv.length ∧ cu.getD i 0 = cv.getD i 0 := by
    intro i; simp [P, and_assoc]
  -- Downward closure of `P`: equal vertices at depth `i` imply equal ancestors at all depths `j ≤
  -- i`!
  have hP_down : ∀ i j, j ≤ i → P i = true → P j = true := by
    intro i j hji hi
    obtain ⟨hiu, hiv, heq⟩ := (hP_iff i).mp hi
    have hju : j < cu.length := by omega
    have hjv : j < cv.length := by omega
    obtain ⟨ui, hui_val, hui_dep, hui_r⟩ := hcu_v i hiu
    obtain ⟨vi, hvi_val, hvi_dep, hvi_r⟩ := hcv_v i hiv
    have hui_eq : ui = vi := Fin.ext (by
      rw [← hui_val, ← hvi_val]
      simpa [List.getD_eq_getElem?_getD, hiu, hiv] using heq)
    obtain ⟨uj, huj_val, huj_dep, huj_r⟩ := hcu_v j hju
    obtain ⟨vj, hvj_val, hvj_dep, hvj_r⟩ := hcv_v j hjv
    -- `uj` and `ui` both reach `u` with `depth uj ≤ depth ui`, so `uj` reaches `ui = vi`!
    have huj_ui : Relation.ReflTransGen D.Adj uj ui := by
      rcases arb_comparable_of_common_desc hT huj_r hui_r with h1 | h2
      · exact h1
      · have hle := (arb_depth_add_dist hT h2)
        have : ui = uj := arb_eq_of_reach_same_depth hT h2 (by omega)
        exact this ▸ .refl
    have hvj_vi : Relation.ReflTransGen D.Adj vj vi := by
      rcases arb_comparable_of_common_desc hT hvj_r hvi_r with h1 | h2
      · exact h1
      · have hle := (arb_depth_add_dist hT h2)
        have : vi = vj := arb_eq_of_reach_same_depth hT h2 (by omega)
        exact this ▸ .refl
    have hcomp := arb_comparable_of_common_desc hT (hui_eq ▸ huj_ui) hvj_vi
    have huj_eq : uj = vj := by
      rcases hcomp with h1 | h2
      · exact arb_eq_of_reach_same_depth hT h1 (by omega)
      · exact (arb_eq_of_reach_same_depth hT h2 (by omega)).symm
    refine (hP_iff j).mpr ⟨hju, hjv, ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hju,
      List.getElem?_eq_getElem hjv, Option.getD_some]
    rw [huj_val, hvj_val, huj_eq]
  -- `P 0 = true` because `cu[0] = r = cv[0]`!
  have hP0 : P 0 = true := by
    obtain ⟨u0, hu0_val, hu0_dep, -⟩ := hcu_v 0 (by change 0 < cu.length; omega)
    obtain ⟨v0, hv0_val, hv0_dep, -⟩ := hcv_v 0 (by change 0 < cv.length; omega)
    obtain ⟨-, -, hreach⟩ := Digraph.isOutArborescence_iff.mp hT
    have hu0_r : u0 = r := (arb_eq_of_reach_same_depth hT (hreach u0)
      (by rw [digraphDist_self, hu0_dep])).symm
    have hv0_r : v0 = r := (arb_eq_of_reach_same_depth hT (hreach v0)
      (by rw [digraphDist_self, hv0_dep])).symm
    refine (hP_iff 0).mpr ⟨by omega, by omega, ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < cu.length),
      List.getElem?_eq_getElem (by omega : 0 < cv.length), Option.getD_some]
    rw [hu0_val, hv0_val, hu0_r, hv0_r]
  set k := commonPrefixLenList (adj.length + 1) cu cv
  have hk_card : k = ((Finset.range (n + 1)).filter fun i ↦ P i = true).card := by
    have hnod : ((List.range (adj.length + 1)).filter P).Nodup := List.nodup_range.filter _
    change ((List.range (adj.length + 1)).filter P).length = _
    rw [← List.toFinset_card_of_nodup hnod]
    congr 1; ext i
    simp [hadj.1]
  have hP_lt_k : ∀ i < k, P i = true := by
    intro i hi
    by_contra hno
    have hsub : ((Finset.range (n + 1)).filter fun j ↦ P j = true) ⊆ Finset.range i := by
      intro j hj
      obtain ⟨-, hPj⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_range.mpr ?_
      by_contra hge
      exact hno (hP_down j i (by omega) hPj)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range, ← hk_card] at hle
    omega
  have hnot_Pk : P k = false := by
    by_contra hne
    have hPk : P k = true := Bool.eq_true_of_not_eq_false hne
    have hk_le_n : k < n + 1 := by
      have := (hP_iff k).mp hPk
      omega
    have hsub : Finset.range (k + 1) ⊆ (Finset.range (n + 1)).filter fun j ↦ P j = true := by
      intro j hj
      have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP_down k j hjk hPk⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range, ← hk_card] at hle
    omega
  have hk_pos : 1 ≤ k := by
    have hmem : 0 ∈ (Finset.range (n + 1)).filter fun i ↦ P i = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP0⟩
    have := Finset.card_pos.mpr ⟨0, hmem⟩
    omega
  obtain ⟨hku, hkv, heq_k⟩ := (hP_iff (k - 1)).mp (hP_lt_k (k - 1) (by omega))
  obtain ⟨lu, hlu_val, hlu_dep, hlu_r⟩ := hcu_v (k - 1) hku
  obtain ⟨lv, hlv_val, hlv_dep, hlv_r⟩ := hcv_v (k - 1) hkv
  have hl_eq : lu = lv := Fin.ext (by
    rw [← hlu_val, ← hlv_val]
    simpa [List.getD_eq_getElem?_getD, hku, hkv] using heq_k)
  refine ⟨lu, ?_, hlu_r, hl_eq ▸ hlv_r, ?_, ?_, ?_⟩
  · change lu.val = cu.getD (k - 1) 0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hku, Option.getD_some]
    exact hlu_val.symm
  · change cu.length - k = digraphDist D lu u
    have := arb_depth_add_dist hT hlu_r
    omega
  · change cv.length - k = digraphDist D lu v
    have := arb_depth_add_dist hT (hl_eq ▸ hlv_r)
    omega
  · intro a hau hav
    have hdu := arb_depth_add_dist hT hau
    have hdv := arb_depth_add_dist hT hav
    have ha_u : digraphDist D r a < cu.length := by omega
    have ha_v : digraphDist D r a < cv.length := by omega
    obtain ⟨ua, hua_val, hua_dep, hua_r⟩ := hcu_v (digraphDist D r a) ha_u
    obtain ⟨va, hva_val, hva_dep, hva_r⟩ := hcv_v (digraphDist D r a) ha_v
    have hua_eq : ua = a := by
      rcases arb_comparable_of_common_desc hT hua_r hau with h1 | h2
      · exact arb_eq_of_reach_same_depth hT h1 (by omega)
      · exact (arb_eq_of_reach_same_depth hT h2 (by omega)).symm
    have hva_eq : va = a := by
      rcases arb_comparable_of_common_desc hT hva_r hav with h1 | h2
      · exact arb_eq_of_reach_same_depth hT h1 (by omega)
      · exact (arb_eq_of_reach_same_depth hT h2 (by omega)).symm
    have hPa : P (digraphDist D r a) = true := (hP_iff _).mpr ⟨ha_u, ha_v, by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_u,
        List.getElem?_eq_getElem ha_v, Option.getD_some]
      rw [hua_val, hva_val, hua_eq, hva_eq]⟩
    have hlt_k : digraphDist D r a < k := by
      by_contra hge
      have hPk := hP_down (digraphDist D r a) k (by omega) hPa
      simp [hnot_Pk] at hPk
    omega

end ArbTheory

/-! ### Lemmas `lem:first1`, `lm:bvertex`, `lem:ele`, and Theorem 4 (`main.tex:658-876`) -/

section Theorem4

variable {n : ℕ}

/-- **Lemma `lem:first1` (`main.tex:658-664`)**: on any single-rooted directed tree `D`, if
`|BS| > b`, then `b < digraphBurningNumber D`. -/
theorem card_bs_gt_imp_lt_digraphBurningNumber_arb {adj : List (List Bool)} {D : Digraph (Fin n)}
    (hD : IsSingleRootedTree D) (hadj : MatchesDigraphAdj adj D) (b : ℕ)
    (hgt : b < (getCentersPolytreeList adj b).1.length) :
    b < digraphBurningNumber D :=
  card_bs_gt_imp_lt_digraphBurningNumber hD.isPolytree hadj b hgt

/-- **Lemma `lm:bvertex` (`main.tex:812-832`)**:
suppose `U` is a family of non-root centers in an arborescence `D` (rooted at `r`), equipped with
full `b`-vertex directed paths `p : Fin m → Fin b → Fin n` (`p i 0 = c i`) such that no two
distinct centers `c i, c j` have a common ancestor within distance `dMerge` of both, where
`dMerge ≤ b - 1`. Let `S` be the union of the suffix subpaths
`{p i j | b - 1 - dMerge ≤ j ≤ b - 1}`. Then ANY single fire source `x : Fin n` with burning range
`R ≤ b - 1` burns at most `R + 1` vertices of `S` (in particular, range `b - 1` burns at most `b`
vertices of `S`). -/
theorem card_outBall_inter_subpaths_le {D : Digraph (Fin n)} {r : Fin n}
    (hT : D.IsOutArborescence r) {b dMerge m : ℕ} (hdle : dMerge ≤ b - 1)
    {c : Fin m → Fin n} {p : Fin m → Fin ((b - 1) + 1) → Fin n}
    (hp0 : ∀ i, p i 0 = c i)
    (hpadj : ∀ i (j : Fin (b - 1)), D.Adj (p i ⟨j.val, by omega⟩) (p i ⟨j.val + 1, by omega⟩))
    (hno_merge : ∀ i j : Fin m, i ≠ j → ∀ a : Fin n,
      Relation.ReflTransGen D.Adj a (c i) → Relation.ReflTransGen D.Adj a (c j) →
      dMerge < digraphDist D a (c i) ∨ dMerge < digraphDist D a (c j))
    (S : Finset (Fin n))
    (hS_sub : ∀ y ∈ S, ∃ (i : Fin m) (j : Fin ((b - 1) + 1)),
      b - 1 - dMerge ≤ j.val ∧ y = p i j)
    (x : Fin n) {R : ℕ} (hR : R ≤ b - 1) :
    ((digraphOutBallFinset D x R) ∩ S).card ≤ R + 1 := by
  classical
  -- Helper: `p i` reaches `p i j` from `c i` in `j` steps, so `depth(p i j) = depth(c i) + j`!
  have hp_reach : ∀ (i : Fin m) (j : Fin ((b - 1) + 1)),
      Relation.ReflTransGen D.Adj (c i) (p i j) ∧
      digraphDist D r (p i j) = digraphDist D r (c i) + j.val := by
    intro i j
    suffices ∀ t (ht : t < (b - 1) + 1),
        Relation.ReflTransGen D.Adj (c i) (p i ⟨t, ht⟩) ∧
        digraphDist D r (p i ⟨t, ht⟩) = digraphDist D r (c i) + t from this j.val j.isLt
    intro t
    induction t with
    | zero =>
      intro _
      have h0 : p i ⟨0, by omega⟩ = c i := hp0 i
      rw [h0]; exact ⟨.refl, by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨hr, hdep⟩ := ih (by omega)
      have had := hpadj i ⟨t, by omega⟩
      have hstep := arb_depth_step hT had
      dsimp only at hstep
      exact ⟨hr.tail had, by omega⟩
  -- Map `y ∈ (digraphOutBallFinset D x R) ∩ S` to `digraphDist D x y ∈ Finset.range (R + 1)`!
  have hinj : Set.InjOn (fun y : Fin n ↦ digraphDist D x y)
      (((digraphOutBallFinset D x R) ∩ S : Finset (Fin n)) : Set (Fin n)) := by
    intro y₁ hy₁ y₂ hy₂ hdeq
    dsimp only at hdeq
    simp only [Finset.mem_coe, Finset.mem_inter, mem_digraphOutBallFinset] at hy₁ hy₂
    have hxy₁ : Relation.ReflTransGen D.Adj x y₁ := hy₁.1.to_reflTransGen
    have hxy₂ : Relation.ReflTransGen D.Adj x y₂ := hy₂.1.to_reflTransGen
    have hd₁_le : digraphDist D x y₁ ≤ R := digraphDist_le_of_reachIn hy₁.1
    have hd₂_le : digraphDist D x y₂ ≤ R := digraphDist_le_of_reachIn hy₂.1
    have hdep_y1 : digraphDist D r y₁ = digraphDist D r x + digraphDist D x y₁ :=
      arb_depth_add_dist hT hxy₁
    have hdep_y2 : digraphDist D r y₂ = digraphDist D r x + digraphDist D x y₂ :=
      arb_depth_add_dist hT hxy₂
    have hdep_eq : digraphDist D r y₁ = digraphDist D r y₂ := by omega
    obtain ⟨i₁, j₁, hj₁_lo, rfl⟩ := hS_sub y₁ hy₁.2
    obtain ⟨i₂, j₂, hj₂_lo, rfl⟩ := hS_sub y₂ hy₂.2
    obtain ⟨hcy₁, hdep_p1⟩ := hp_reach i₁ j₁
    obtain ⟨hcy₂, hdep_p2⟩ := hp_reach i₂ j₂
    by_cases hij : i₁ = i₂
    · subst hij
      have hj_eq : j₁ = j₂ := Fin.ext (by omega)
      rw [hj_eq]
    · exfalso
      -- `x` and `c i₁` both reach `p i₁ j₁`, so they are comparable; similarly `x` and `c i₂`!
      rcases arb_comparable_of_common_desc hT hxy₁ hcy₁ with hxc1 | hc1x
      · rcases arb_comparable_of_common_desc hT hxy₂ hcy₂ with hxc2 | hc2x
        · -- `x` is a common ancestor of `c i₁` and `c i₂`: by `hno_merge`, one is `≥ dMerge + 1`
          -- below `x`, so its suffix vertex is `≥ (dMerge + 1) + (b - 1 - dMerge) = b > R` below!
          rcases hno_merge i₁ i₂ hij x hxc1 hxc2 with h1 | h2
          · have hx1 := arb_depth_add_dist hT hxc1
            omega
          · have hx2 := arb_depth_add_dist hT hxc2
            omega
        · -- `c i₂` reaches `x` reaches `p i₁ j₁`, so `c i₂` and `c i₁` are comparable!
          have hc2_y1 : Relation.ReflTransGen D.Adj (c i₂) (p i₁ j₁) := hc2x.trans hxy₁
          rcases arb_comparable_of_common_desc hT hc2_y1 hcy₁ with hc2c1 | hc1c2
          · rcases hno_merge i₁ i₂ hij (c i₂) hc2c1 .refl with h1 | h2
            · have := arb_depth_add_dist hT hc2c1
              omega
            · rw [digraphDist_self] at h2; omega
          · rcases hno_merge i₁ i₂ hij (c i₁) .refl hc1c2 with h1 | h2
            · rw [digraphDist_self] at h1; omega
            · have := arb_depth_add_dist hT hc1c2
              omega
      · -- `c i₁` reaches `x` reaches `p i₂ j₂`, so `c i₁` and `c i₂` are comparable!
        have hc1_y2 : Relation.ReflTransGen D.Adj (c i₁) (p i₂ j₂) := hc1x.trans hxy₂
        rcases arb_comparable_of_common_desc hT hc1_y2 hcy₂ with hc1c2 | hc2c1
        · rcases hno_merge i₁ i₂ hij (c i₁) .refl hc1c2 with h1 | h2
          · rw [digraphDist_self] at h1; omega
          · have := arb_depth_add_dist hT hc1c2
            omega
        · rcases hno_merge i₁ i₂ hij (c i₂) hc2c1 .refl with h1 | h2
          · have := arb_depth_add_dist hT hc2c1
            omega
          · rw [digraphDist_self] at h2; omega
  have hmap : (((digraphOutBallFinset D x R) ∩ S).image fun y ↦ digraphDist D x y) ⊆
      Finset.range (R + 1) := by
    intro d hd
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.mem_inter, mem_digraphOutBallFinset] at hy
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (digraphDist_le_of_reachIn hy.1))
  calc
    ((digraphOutBallFinset D x R) ∩ S).card
      = (((digraphOutBallFinset D x R) ∩ S).image fun y ↦ digraphDist D x y).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (R + 1)).card := Finset.card_le_card hmap
    _ = R + 1 := Finset.card_range (R + 1)

/-- **Lemma `lem:ele` (`main.tex:850-856`)**:
if a subset `S ⊆ Fin n` satisfies the range bound of Lemma `lm:bvertex` (every single fire with
range `R ≤ b - 1` burns at most `R + 1` vertices of `S`) and `b * (b + 1) / 2 < S.card`, then
`b < digraphBurningNumber D`. -/
theorem lt_digraphBurningNumber_of_card_gt_triangular {D : Digraph (Fin n)} [Nonempty (Fin n)]
    {b : ℕ} {S : Finset (Fin n)}
    (hbound : ∀ (x : Fin n) (R : ℕ), R ≤ b - 1 → ((digraphOutBallFinset D x R) ∩ S).card ≤ R + 1)
    (hgt : b * (b + 1) / 2 < S.card) :
    b < digraphBurningNumber D := by
  classical
  rw [lt_digraphBurningNumber_iff]
  intro x hx
  rw [digraphIsBurningSeq_iff_burnedFinset] at hx
  have hS_sub : S ⊆ (Finset.univ : Finset (Fin b)).biUnion
      fun k : Fin b ↦ (digraphOutBallFinset D (x k) (b - 1 - k.val)) ∩ S := by
    intro y hyS
    have hyB : y ∈ digraphBurnedFinset D b x := hx ▸ Finset.mem_univ y
    rw [mem_digraphBurnedFinset] at hyB
    obtain ⟨k, hk⟩ := hyB
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
      Finset.mem_inter.mpr ⟨mem_digraphOutBallFinset.mpr hk, hyS⟩⟩
  have hsum_tri : ∑ k : Fin b, (b - 1 - k.val + 1) = b * (b + 1) / 2 := by
    have h1 : ∀ k : Fin b, b - 1 - k.val + 1 = b - k.val := fun k ↦ by omega
    simp_rw [h1]
    have h3 : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, (m - i) = m * (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        have hstep : 2 * ((∑ k ∈ Finset.range m, (m - k)) + (m + 1)) =
            2 * (∑ k ∈ Finset.range m, (m - k)) + 2 * (m + 1) := by ring
        rw [hstep, ih]
        ring
    have h3b := h3 b
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ b - i) b] at h3b
    omega
  have hcard_le : S.card ≤ b * (b + 1) / 2 := by
    calc
      S.card ≤ ((Finset.univ : Finset (Fin b)).biUnion
            fun k : Fin b ↦ (digraphOutBallFinset D (x k) (b - 1 - k.val)) ∩ S).card :=
          Finset.card_le_card hS_sub
      _ ≤ ∑ k : Fin b, ((digraphOutBallFinset D (x k) (b - 1 - k.val)) ∩ S).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ k : Fin b, (b - 1 - k.val + 1) :=
          Finset.sum_le_sum fun k _ ↦ hbound (x k) (b - 1 - k.val) (by omega)
      _ = b * (b + 1) / 2 := hsum_tri
  omega

/-- Loop invariant for `mergeStepList` in Algorithm 4 (`MERGE-AND-BURN`). -/
private structure MergeInv (D : Digraph (Fin n)) (bs : List ℕ) (mCap dMerge : ℕ)
    (rem merged unmerged : List ℕ) : Prop where
  rem_sub : ∀ x ∈ rem, x ∈ bs
  unmerged_sub : ∀ x ∈ unmerged, x ∈ bs
  rem_nodup : rem.Nodup
  unmerged_nodup : unmerged.Nodup
  disj_rem_unm : ∀ x ∈ rem, x ∉ unmerged
  merged_lt : ∀ x ∈ merged, x < n
  merged_le_cap : merged.length ≤ mCap
  count_eq : rem.length + 2 * merged.length + unmerged.length = bs.length
  covered_bs : ∀ x ∈ bs, ∀ hx : x < n,
    x ∈ rem ∨ x ∈ unmerged ∨
      ∃ l ∈ merged, ∃ hl : l < n, DigraphReachIn D dMerge ⟨l, hl⟩ ⟨x, hx⟩
  -- Maximality: if `merged.length < mCap`, NO `u ∈ unmerged` can merge with ANY distinct
  -- `v ∈ unmerged ++ rem`!
  maximal : merged.length < mCap →
    ∀ u ∈ unmerged, ∀ v ∈ unmerged ++ rem, u ≠ v →
      ∀ (hu : u < n) (hv : v < n) (a : Fin n),
        Relation.ReflTransGen D.Adj a ⟨u, hu⟩ → Relation.ReflTransGen D.Adj a ⟨v, hv⟩ →
        dMerge < digraphDist D a ⟨u, hu⟩ ∨ dMerge < digraphDist D a ⟨v, hv⟩

/-- Full correctness of `getCentersSingleRootedList`:
1. If it returns `some seq`, then `seq` is a valid directed burning sequence of `D` of length
   `≤ (381 * b) / 200`.
2. If `digraphBurningNumber D ≤
  b`, then `getCentersSingleRootedList adj b` MUST succeed (`isSome`). -/
theorem getCentersSingleRootedList_spec {adj : List (List Bool)} {D : Digraph (Fin n)}
    (hD : IsSingleRootedTree D) (hadj : MatchesDigraphAdj adj D) {b : ℕ} (hb : 1 ≤ b) :
    (∀ seq, getCentersSingleRootedList adj b = some seq →
      (∀ x ∈ seq, x < n) ∧
      (∃ hlt : ∀ i : Fin seq.length, seq[i.val] < n,
        DigraphIsBurningSeq D seq.length
          (fun i : Fin seq.length ↦ (⟨seq[i.val], hlt i⟩ : Fin n))) ∧
      seq.length ≤ (381 * b) / 200) ∧
    (digraphBurningNumber D ≤ b → (getCentersSingleRootedList adj b).isSome) := by
  classical
  have hP : IsPolytree D := hD.isPolytree
  have hne : Nonempty (Fin n) := hP.nonempty
  have hn : 1 ≤ n := by
    have hpos : 0 < n := by simpa using Fintype.card_pos (α := Fin n)
    omega
  obtain ⟨r, hT⟩ := isSingleRootedTree_iff.mp hD
  have huniq : ∀ v u₁ u₂ : Fin n, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂ :=
    fun _ _ _ h1 h2 ↦ arb_unique_parent hT h1 h2
  set res := getCentersPolytreeList adj b
  obtain ⟨hlt1, -, hnod1, -, -, hcov_all, Sub, leaf, hpair, hcen, -, hreach_leaf, hpath⟩ :=
    getCentersPolytreeList_regions hP hadj b
  have hres2_nil : res.2 = [] := (getCentersPolytreeList_spec hP hadj b).2.2.2.2.2 huniq
  have hcov : ∀ w : Fin n, ∃ c ∈ res.1, ∃ hc : c < n, DigraphReachIn D (b - 1) ⟨c, hc⟩ w := by
    intro w
    obtain ⟨c, hc_mem, hc_lt, hrc⟩ := hcov_all w
    rw [hres2_nil, List.append_nil] at hc_mem
    exact ⟨c, hc_mem, hc_lt, hrc⟩
  -- For `b ≥ 11`, analyze the greedy merge loop `finalSt`:
  have hmerge_loop : ∀ (hb11 : 11 ≤ b) (hbs_le : res.1.length ≤ b),
      let M := (381 * b) / 200
      let mCap := 2 * b - M - 1
      let dMerge := 2 * M - 3 * b + 2
      let finalSt := (List.range adj.length).foldl
        (fun st _ ↦ mergeStepList adj mCap dMerge st) (res.1, [], [])
      finalSt.1 = [] ∧ MergeInv D res.1 mCap dMerge finalSt.1 finalSt.2.1 finalSt.2.2 := by
    intro hb11 hbs_le M mCap dMerge
    have hstep : ∀ st : List ℕ × List ℕ × List ℕ,
        MergeInv D res.1 mCap dMerge st.1 st.2.1 st.2.2 →
        MergeInv D res.1 mCap dMerge (mergeStepList adj mCap dMerge st).1
          (mergeStepList adj mCap dMerge st).2.1 (mergeStepList adj mCap dMerge st).2.2 ∧
        (st.1 ≠ [] → (mergeStepList adj mCap dMerge st).1.length < st.1.length) := by
      intro ⟨rem, merged, unmerged⟩ hinv
      unfold mergeStepList
      dsimp only
      cases rem with
      | nil => exact ⟨hinv, fun h ↦ absurd rfl h⟩
      | cons u rest =>
        have hu_bs : u ∈ res.1 := hinv.rem_sub u List.mem_cons_self
        have hu_lt : u < n := hlt1 u hu_bs
        have hnod_u : u ∉ rest ∧ rest.Nodup := List.nodup_cons.mp hinv.rem_nodup
        by_cases hcap : merged.length < mCap
        · simp only [hcap, ↓reduceIte]
          generalize hfind : rest.find? (fun v ↦
            let info := lcaWithDistsList adj u v
            decide (info.2.1 ≤ dMerge) && decide (info.2.2 ≤ dMerge)) = opt
          cases opt with
          | none =>
            dsimp only
            refine ⟨?_, fun _ ↦ by simp⟩
            refine ⟨fun x hx ↦ hinv.rem_sub x (List.mem_cons_of_mem u hx),
              fun x hx ↦ by
                rcases List.mem_append.mp hx with h1 | h2
                · exact hinv.unmerged_sub x h1
                · exact List.mem_singleton.mp h2 ▸ hu_bs,
              hnod_u.2,
              List.nodup_append.mpr ⟨hinv.unmerged_nodup, List.nodup_singleton _, fun a ha b hb h ↦
                hinv.disj_rem_unm u List.mem_cons_self
                  ((h.trans (List.mem_singleton.mp hb)) ▸ ha)⟩,
              fun x hx hmem ↦ by
                rcases List.mem_append.mp hmem with h1 | h2
                · exact hinv.disj_rem_unm x (List.mem_cons_of_mem u hx) h1
                · exact hnod_u.1 (List.mem_singleton.mp h2 ▸ hx),
              hinv.merged_lt, hinv.merged_le_cap,
              by have := hinv.count_eq; simp only [List.length_cons, List.length_append,
                List.length_nil] at this ⊢; omega,
              fun x hx hx_lt ↦ by
                rcases hinv.covered_bs x hx hx_lt with h1 | h2 | h3
                · rcases List.mem_cons.mp h1 with rfl | hrest
                  · exact Or.inr (Or.inl (by simp))
                  · exact Or.inl hrest
                · exact Or.inr (Or.inl (List.mem_append_left [u] h2))
                · exact Or.inr (Or.inr h3),
              ?_⟩
            intro _ x hx y hy hxy hx_lt hy_lt a hax hay
            have hnot_u_rest : ∀ v ∈ rest, ∀ (hv : v < n) (a : Fin n),
                Relation.ReflTransGen D.Adj a ⟨u, hu_lt⟩ →
                Relation.ReflTransGen D.Adj a ⟨v, hv⟩ →
                dMerge < digraphDist D a ⟨u, hu_lt⟩ ∨ dMerge < digraphDist D a ⟨v, hv⟩ := by
              intro v hv_rest hv_lt a' ha'u ha'v
              have hfalse := List.find?_eq_none.mp hfind v hv_rest
              obtain ⟨l, hl_val, hlu, hlv, hd1, hd2, hl_max⟩ :=
                lcaWithDistsList_spec hT hadj ⟨u, hu_lt⟩ ⟨v, hv_lt⟩
              dsimp only at hl_val hd1 hd2
              have hle_l := hl_max a' ha'u ha'v
              have hau_d := arb_depth_add_dist hT ha'u
              have hav_d := arb_depth_add_dist hT ha'v
              have hlu_d := arb_depth_add_dist hT hlu
              have hlv_d := arb_depth_add_dist hT hlv
              by_contra hboth
              push Not at hboth
              have hle1 : (lcaWithDistsList adj u v).2.1 ≤ dMerge := by omega
              have hle2 : (lcaWithDistsList adj u v).2.2 ≤ dMerge := by omega
              simp [hle1, hle2] at hfalse
            simp only [List.mem_append, List.mem_singleton] at hx hy
            rcases hx with hx_old | hx_u
            · rcases hy with (hy_old | hy_u) | hy_rest
              · exact hinv.maximal hcap x hx_old y (List.mem_append_left _ hy_old) hxy
                  hx_lt hy_lt a hax hay
              · subst y
                exact hinv.maximal hcap x hx_old u
                  (List.mem_append_right _ List.mem_cons_self) hxy hx_lt hy_lt a hax hay
              · exact hinv.maximal hcap x hx_old y
                  (List.mem_append_right _ (List.mem_cons_of_mem u hy_rest))
                  hxy hx_lt hy_lt a hax hay
            · subst x
              rcases hy with (hy_old | hy_u) | hy_rest
              · exact (hinv.maximal hcap y hy_old u
                  (List.mem_append_right _ List.mem_cons_self) hxy.symm hy_lt hx_lt a hay hax).symm
              · exact absurd hy_u.symm hxy
              · exact hnot_u_rest y hy_rest hy_lt a hax hay
          | some v =>
            dsimp only
            have hv_rest : v ∈ rest := List.mem_of_find?_eq_some hfind
            have hv_pred := List.find?_some hfind
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hv_pred
            have hv_bs : v ∈ res.1 := hinv.rem_sub v (List.mem_cons_of_mem u hv_rest)
            have hv_lt : v < n := hlt1 v hv_bs
            obtain ⟨l, hl_val, hlu, hlv, hd1, hd2, -⟩ :=
              lcaWithDistsList_spec hT hadj ⟨u, hu_lt⟩ ⟨v, hv_lt⟩
            dsimp only at hl_val hd1 hd2
            have hreach_lu : DigraphReachIn D dMerge l ⟨u, hu_lt⟩ :=
              (digraphReachIn_digraphDist hlu).mono (by omega)
            have hreach_lv : DigraphReachIn D dMerge l ⟨v, hv_lt⟩ :=
              (digraphReachIn_digraphDist hlv).mono (by omega)
            have herase_len : (rest.erase v).length + 1 = rest.length := by
              have := List.length_erase_of_mem hv_rest
              have hpos : 1 ≤ rest.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hv_rest)
              omega
            refine ⟨?_, fun _ ↦ by simp only [List.length_cons]; omega⟩
            refine ⟨fun x hx ↦ hinv.rem_sub x (List.mem_cons_of_mem u (List.mem_of_mem_erase hx)),
              hinv.unmerged_sub,
              hnod_u.2.erase v,
              hinv.unmerged_nodup,
              fun x hx ↦ hinv.disj_rem_unm x (List.mem_cons_of_mem u (List.mem_of_mem_erase hx)),
              fun x hx ↦ by
                rcases List.mem_append.mp hx with h1 | h2
                · exact hinv.merged_lt x h1
                · rw [List.mem_singleton.mp h2, ← hl_val]; exact l.isLt,
              by simp; omega,
              by have := hinv.count_eq; simp only [List.length_cons, List.length_append,
                List.length_nil] at this ⊢; omega,
              fun x hx hx_lt ↦ by
                rcases hinv.covered_bs x hx hx_lt with h1 | h2 | h3
                · rcases List.mem_cons.mp h1 with rfl | hrest
                  · refine Or.inr (Or.inr ⟨(lcaWithDistsList adj x v).1, by simp,
                      hl_val ▸ l.isLt, ?_⟩)
                    have hl_fin : (⟨(lcaWithDistsList adj x v).1, hl_val ▸ l.isLt⟩ : Fin n) = l :=
                      Fin.ext hl_val.symm
                    rw [hl_fin]
                    exact hreach_lu
                  · by_cases hxv : x = v
                    · subst hxv
                      refine Or.inr (Or.inr ⟨(lcaWithDistsList adj u x).1, by simp,
                        hl_val ▸ l.isLt, ?_⟩)
                      have hl_fin : (⟨(lcaWithDistsList adj u x).1, hl_val ▸ l.isLt⟩ : Fin n) = l :=
                        Fin.ext hl_val.symm
                      rw [hl_fin]
                      exact hreach_lv
                    · exact Or.inl ((List.mem_erase_of_ne hxv).mpr hrest)
                · exact Or.inr (Or.inl h2)
                · obtain ⟨l', hl'_mem, hl'_lt, hrl'⟩ := h3
                  exact Or.inr (Or.inr ⟨l', List.mem_append_left _ hl'_mem, hl'_lt, hrl'⟩),
              fun _ x hx y hy hxy hx_lt hy_lt a hax hay ↦ by
                refine hinv.maximal hcap x hx y ?_ hxy hx_lt hy_lt a hax hay
                rcases List.mem_append.mp hy with h1 | h2
                · exact List.mem_append_left _ h1
                · exact List.mem_append_right _ (List.mem_cons_of_mem u (List.mem_of_mem_erase h2))⟩
        · simp only [hcap, ↓reduceIte]
          refine ⟨?_, fun _ ↦ by simp⟩
          refine ⟨fun x hx ↦ hinv.rem_sub x (List.mem_cons_of_mem u hx),
            fun x hx ↦ by
              rcases List.mem_append.mp hx with h1 | h2
              · exact hinv.unmerged_sub x h1
              · exact List.mem_singleton.mp h2 ▸ hu_bs,
            hnod_u.2,
            List.nodup_append.mpr ⟨hinv.unmerged_nodup, List.nodup_singleton _, fun a ha b hb h ↦
              hinv.disj_rem_unm u List.mem_cons_self
                ((h.trans (List.mem_singleton.mp hb)) ▸ ha)⟩,
            fun x hx hmem ↦ by
              rcases List.mem_append.mp hmem with h1 | h2
              · exact hinv.disj_rem_unm x (List.mem_cons_of_mem u hx) h1
              · exact hnod_u.1 (List.mem_singleton.mp h2 ▸ hx),
            hinv.merged_lt, hinv.merged_le_cap,
            by have := hinv.count_eq; simp only [List.length_cons, List.length_append,
              List.length_nil] at this ⊢; omega,
            fun x hx hx_lt ↦ by
              rcases hinv.covered_bs x hx hx_lt with h1 | h2 | h3
              · rcases List.mem_cons.mp h1 with rfl | hrest
                · exact Or.inr (Or.inl (by simp))
                · exact Or.inl hrest
              · exact Or.inr (Or.inl (List.mem_append_left [u] h2))
              · exact Or.inr (Or.inr h3),
            fun hlt ↦ absurd hlt hcap⟩
    have hinv0 : MergeInv D res.1 mCap dMerge res.1 [] [] :=
      ⟨fun _ h ↦ h, by simp, hnod1, List.nodup_nil, by simp, by simp, Nat.zero_le _, by simp,
        fun _ h _ ↦ Or.inl h, fun _ _ h ↦ by simp at h⟩
    have hfold : ∀ k,
        let st := (List.range k).foldl (fun s _ ↦ mergeStepList adj mCap dMerge s) (res.1, [], [])
        MergeInv D res.1 mCap dMerge st.1 st.2.1 st.2.2 ∧
        st.1.length + k ≤ res.1.length + (if st.1 = [] then k else 0) := by
      intro k
      induction k with
      | zero => simp [hinv0]
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set st := (List.range k).foldl (fun s _ ↦ mergeStepList adj mCap dMerge s) (res.1, [], [])
        obtain ⟨hinv_k, hlen_k⟩ := ih
        obtain ⟨hinv_s, hdec_s⟩ := hstep st hinv_k
        refine ⟨hinv_s, ?_⟩
        by_cases hemp : st.1 = []
        · have heq : mergeStepList adj mCap dMerge st = st := by
            unfold mergeStepList; simp [hemp]
          rw [heq]; simp [hemp]
        · have hlt := hdec_s hemp
          split_ifs at hlen_k ⊢ <;> omega
    have hres_n := hfold adj.length
    have hres1_le_n : res.1.length ≤ n := by
      have hinj : Function.Injective (fun i : Fin res.1.length ↦
          (⟨res.1[i.val], hlt1 _ (List.getElem_mem i.isLt)⟩ : Fin n)) := fun i j h ↦
        (List.nodup_iff_injective_getElem.mp hnod1) (congrArg Fin.val h)
      simpa using Fintype.card_le_of_injective _ hinj
    obtain ⟨hinv_f, hlen_f⟩ := hres_n
    have hemp_f : ((List.range adj.length).foldl
        (fun s _ ↦ mergeStepList adj mCap dMerge s) (res.1, [], [])).1 = [] := by
      by_contra hne
      simp only [hne, ↓reduceIte, add_zero] at hlen_f
      have hpos : 1 ≤ ((List.range adj.length).foldl
          (fun s _ ↦ mergeStepList adj mCap dMerge s) (res.1, [], [])).1.length :=
        List.length_pos_iff.mpr hne
      rw [hadj.1] at hlen_f hpos
      omega
    exact ⟨hemp_f, hinv_f⟩
  constructor
  · -- Part 1: soundness when `getCentersSingleRootedList adj b = some seq`!
    intro seq hsome
    unfold getCentersSingleRootedList at hsome
    change mergeAndBurnList adj b res.1 = some seq at hsome
    unfold mergeAndBurnList at hsome
    split_ifs at hsome with hbs_le hb10
    · injection hsome with hseq_eq
      subst hseq_eq
      have hall_lt : ∀ x ∈ res.1 ++ List.replicate (b - 1) 0, x < n := by
        intro x hx
        simp only [List.mem_append, List.mem_replicate] at hx
        rcases hx with h1 | ⟨-, rfl⟩
        · exact hlt1 x h1
        · omega
      refine ⟨hall_lt, ⟨fun i ↦ hall_lt _ (List.getElem_mem i.isLt),
        digraphIsBurningSeq_iff.mpr fun w ↦ ?_⟩, ?_⟩
      · obtain ⟨c, hc_mem, hc_lt, hrc⟩ := hcov w
        obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hc_mem
        have hj_seq : j < (res.1 ++ List.replicate (b - 1) 0).length := by
          simp only [List.length_append, List.length_replicate]; omega
        refine ⟨⟨j, hj_seq⟩, ?_⟩
        have hget : (res.1 ++ List.replicate (b - 1) 0)[j]'hj_seq = c := by
          rw [List.getElem_append_left hj_lt, hj_eq]
        have hvc : (⟨(res.1 ++ List.replicate (b - 1) 0)[j]'hj_seq,
            hall_lt _ (List.getElem_mem _)⟩ : Fin n) = ⟨c, hc_lt⟩ := Fin.ext hget
        rw [hvc]
        refine hrc.mono ?_
        simp only [List.length_append, List.length_replicate]
        omega
      · simp only [List.length_append, List.length_replicate]
        omega
    · have hb11 : 11 ≤ b := by omega
      set M := (381 * b) / 200
      set N := M - b + 1
      set mCap := 2 * b - M - 1
      set dMerge := 2 * M - 3 * b + 2
      set finalSt := (List.range adj.length).foldl
        (fun st _ ↦ mergeStepList adj mCap dMerge st) (res.1, [], [])
      change (if finalSt.2.1.length + finalSt.2.2.length ≤ N then
          some (finalSt.2.1 ++ finalSt.2.2 ++
            List.replicate (M - finalSt.2.1.length - finalSt.2.2.length) 0)
        else none) = some seq at hsome
      split_ifs at hsome with hleN
      injection hsome with hseq_eq
      subst hseq_eq
      obtain ⟨hemp, hinv⟩ := hmerge_loop hb11 hbs_le
      change finalSt.1 = [] at hemp
      change MergeInv D res.1 mCap dMerge finalSt.1 finalSt.2.1 finalSt.2.2 at hinv
      have hlen_seq : (finalSt.2.1 ++ finalSt.2.2 ++
          List.replicate (M - finalSt.2.1.length - finalSt.2.2.length) 0).length = M := by
        simp only [List.length_append, List.length_replicate]
        omega
      have hall_lt : ∀ x ∈ finalSt.2.1 ++ finalSt.2.2 ++
          List.replicate (M - finalSt.2.1.length - finalSt.2.2.length) 0, x < n := by
        intro x hx
        simp only [List.mem_append, List.mem_replicate] at hx
        rcases hx with (h1 | h2) | ⟨-, rfl⟩
        · exact hinv.merged_lt x h1
        · exact hlt1 x (hinv.unmerged_sub x h2)
        · omega
      refine ⟨hall_lt, ⟨fun i ↦ hall_lt _ (List.getElem_mem i.isLt),
        digraphIsBurningSeq_iff.mpr fun w ↦ ?_⟩, by rw [hlen_seq]⟩
      obtain ⟨c, hc_mem, hc_lt, hrc⟩ := hcov w
      rcases hinv.covered_bs c hc_mem hc_lt with hrem | hunm | ⟨l, hl_mem, hl_lt, hrlc⟩
      · rw [hemp] at hrem; simp at hrem
      · -- `c ∈ finalSt.2.2` (unmerged): placed at index `finalSt.2.1.length + j < N`, so
        -- radius is `M - 1 - (finalSt.2.1.length + j) ≥ M - N = b - 1`!
        obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hunm
        have hidx : finalSt.2.1.length + j < (finalSt.2.1 ++ finalSt.2.2 ++
            List.replicate (M - finalSt.2.1.length - finalSt.2.2.length) 0).length := by
          rw [hlen_seq]; omega
        refine ⟨⟨finalSt.2.1.length + j, hidx⟩, ?_⟩
        have hget : (finalSt.2.1 ++ finalSt.2.2 ++
            List.replicate (M - finalSt.2.1.length - finalSt.2.2.length) 0)[
            finalSt.2.1.length + j]'hidx = c := by
          have h1 : finalSt.2.1.length + j < (finalSt.2.1 ++ finalSt.2.2).length := by
            simp only [List.length_append]; omega
          rw [List.getElem_append_left h1, List.getElem_append_right (Nat.le_add_right _ _)]
          simpa using hj_eq
        have hvc : (⟨(finalSt.2.1 ++ finalSt.2.2 ++
            List.replicate (M - finalSt.2.1.length - finalSt.2.2.length) 0)[
            finalSt.2.1.length + j]'hidx, hall_lt _ (List.getElem_mem _)⟩ : Fin n) =
            ⟨c, hc_lt⟩ := Fin.ext hget
        rw [hvc]
        refine hrc.mono ?_
        dsimp only
        rw [hlen_seq]
        omega
      · -- `l ∈ finalSt.2.1` (merged LCA): placed at index `j < finalSt.2.1.length ≤ mCap`, so
        -- radius is `M - 1 - j ≥ M - mCap = dMerge + (b - 1)`!
        obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hl_mem
        have hidx : j < (finalSt.2.1 ++ finalSt.2.2 ++
            List.replicate (M - finalSt.2.1.length - finalSt.2.2.length) 0).length := by
          rw [hlen_seq]; have := hinv.merged_le_cap; omega
        refine ⟨⟨j, hidx⟩, ?_⟩
        have hget : (finalSt.2.1 ++ finalSt.2.2 ++
            List.replicate (M - finalSt.2.1.length - finalSt.2.2.length) 0)[j]'hidx = l := by
          have h1 : j < (finalSt.2.1 ++ finalSt.2.2).length := by
            simp only [List.length_append]; omega
          rw [List.getElem_append_left h1, List.getElem_append_left hj_lt, hj_eq]
        have hvc : (⟨(finalSt.2.1 ++ finalSt.2.2 ++
            List.replicate (M - finalSt.2.1.length - finalSt.2.2.length) 0)[j]'hidx,
            hall_lt _ (List.getElem_mem _)⟩ : Fin n) = ⟨l, hl_lt⟩ := Fin.ext hget
        rw [hvc]
        have htr := hrlc.trans hrc
        refine htr.mono ?_
        have hcap := hinv.merged_le_cap
        dsimp only
        rw [hlen_seq]
        omega
  · -- Part 2: completeness — if `digraphBurningNumber D ≤ b`, then `getCentersSingleRootedList`
    -- returns `some _`!
    intro hbOpt
    have hbs_le : res.1.length ≤ b := by
      have hspec := (getCentersPolytreeList_spec hP hadj b).2.2.2.1 hbOpt
      change (getCentersPolytreeList adj b).1.length ≤ b
      omega
    unfold getCentersSingleRootedList mergeAndBurnList
    change (if res.1.length ≤ b then _ else none).isSome = true
    simp only [hbs_le, ↓reduceIte]
    by_cases hb10 : b ≤ 10
    · simp [hb10]
    · simp only [hb10, ↓reduceIte]
      have hb11 : 11 ≤ b := by omega
      set M := (381 * b) / 200
      set N := M - b + 1
      set mCap := 2 * b - M - 1
      set dMerge := 2 * M - 3 * b + 2
      set finalSt := (List.range adj.length).foldl
        (fun st _ ↦ mergeStepList adj mCap dMerge st) (res.1, [], [])
      by_contra hfail
      have hgtN : N < finalSt.2.1.length + finalSt.2.2.length := by
        by_contra hleN
        push Not at hleN
        simp [hleN] at hfail
      obtain ⟨hemp, hinv⟩ := hmerge_loop hb11 hbs_le
      change finalSt.1 = [] at hemp
      change MergeInv D res.1 mCap dMerge finalSt.1 finalSt.2.1 finalSt.2.2 at hinv
      have hcnt : 2 * finalSt.2.1.length + finalSt.2.2.length = res.1.length := by
        have := hinv.count_eq; rw [hemp, List.length_nil, zero_add] at this; exact this
      have hlt_cap : finalSt.2.1.length < mCap := by
        have := hinv.merged_le_cap; omega
      have hunm_ge : dMerge + 2 ≤ finalSt.2.2.length := by omega
      -- Filter out `r.val` from `finalSt.2.2` to obtain `nonroot` of length `≥ dMerge + 1`!
      let nonroot : List ℕ := finalSt.2.2.filter fun x ↦ x != r.val
      have hnr_nodup : nonroot.Nodup := hinv.unmerged_nodup.filter _
      have hnr_len : dMerge + 1 ≤ nonroot.length := by
        have hcompl : (finalSt.2.2.filter fun x ↦ !(x != r.val)).length ≤ 1 := by
          rw [← List.toFinset_card_of_nodup (hinv.unmerged_nodup.filter _)]
          refine (Finset.card_le_card (t := {r.val}) fun x hx ↦ ?_).trans (by simp)
          rw [List.mem_toFinset, List.mem_filter] at hx
          exact Finset.mem_singleton.mpr (by simpa using hx.2)
        have haux : ∀ (l : List ℕ) (q : ℕ → Bool),
            (l.filter q).length + (l.filter fun x ↦ !(q x)).length = l.length := by
          intro l q; induction l with
          | nil => rfl
          | cons a as ih => cases hq : q a <;> simp [hq] <;> omega
        have hpart : nonroot.length + (finalSt.2.2.filter fun x ↦ !(x != r.val)).length =
            finalSt.2.2.length := haux finalSt.2.2 (fun x ↦ x != r.val)
        omega
      have hnr_mem_unm : ∀ i : Fin nonroot.length, nonroot[i.val] ∈ finalSt.2.2 := fun i ↦
        (List.mem_filter.mp (List.getElem_mem i.isLt)).1
      have hnr_ne_r : ∀ i : Fin nonroot.length, nonroot[i.val] ≠ r.val := fun i ↦ by
        simpa using (List.mem_filter.mp (List.getElem_mem i.isLt)).2
      have hnr_mem_res : ∀ i : Fin nonroot.length,
          ∃ k : Fin res.1.length, res.1[k.val] = nonroot[i.val] := fun i ↦ by
        obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem (hinv.unmerged_sub _ (hnr_mem_unm i))
        exact ⟨⟨k, hk_lt⟩, hk_eq⟩
      choose idx hidx using hnr_mem_res
      have hidx_inj : Function.Injective idx := fun i j hij ↦
        (List.nodup_iff_injective_getElem.mp hnr_nodup)
          (by dsimp only; rw [← hidx i, ← hidx j, hij])
      let c : Fin nonroot.length → Fin n := fun i ↦
        ⟨res.1[(idx i).val], hlt1 _ (List.getElem_mem (idx i).isLt)⟩
      have hex_p : ∀ i : Fin nonroot.length,
          ∃ p : Fin ((b - 1) + 1) → Fin n,
            p 0 = c i ∧ (∀ j, p j ∈ Sub (idx i)) ∧
            (∀ j : Fin (b - 1), D.Adj (p ⟨j.val, by omega⟩) (p ⟨j.val + 1, by omega⟩)) := fun i ↦ by
        have hne_r : c i ≠ r := fun h ↦ hnr_ne_r i (by rw [← hidx i]; exact congrArg Fin.val h)
        obtain ⟨u, huv, -⟩ := (Digraph.isOutArborescence_iff.mp hT).2.1 (c i) hne_r
        exact hpath (idx i) ⟨u, huv⟩
      choose p hp0 hpSub hpadj using hex_p
      have hdMerge_le : dMerge ≤ b - 1 := by omega
      let sufIdx : Finset (Fin ((b - 1) + 1)) :=
        Finset.univ.filter fun j : Fin ((b - 1) + 1) ↦ b - 1 - dMerge ≤ j.val
      let P' : Fin nonroot.length → Finset (Fin n) := fun i ↦ sufIdx.image (p i)
      let S : Finset (Fin n) := Finset.univ.biUnion P'
      have hP'_disj : Pairwise fun i j ↦ Disjoint (P' i) (P' j) := fun i j hij ↦
        (hpair fun h ↦ hij (hidx_inj h)).mono
          (fun _ hy ↦ by obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hy; exact hpSub i t)
          (fun _ hy ↦ by obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hy; exact hpSub j t)
      have hp_inj : ∀ i : Fin nonroot.length, Function.Injective (p i) := fun i a b' hab ↦ by
        have hdep : ∀ t (ht : t < (b - 1) + 1),
            digraphDist D r (p i ⟨t, ht⟩) = digraphDist D r (c i) + t := by
          intro t; induction t with
          | zero => intro _; rw [show p i ⟨0, by omega⟩ = c i from hp0 i]; omega
          | succ t ih =>
            intro ht; have := arb_depth_step hT (hpadj i ⟨t, by omega⟩)
            have := ih (by omega); dsimp only at *; omega
        have h1 := congrArg (digraphDist D r) hab
        rw [hdep a.val a.isLt, hdep b'.val b'.isLt] at h1; exact Fin.ext (by omega)
      have hsuf_card : sufIdx.card = dMerge + 1 := by
        rw [← Finset.card_range (dMerge + 1)]
        refine Finset.card_bij (fun j _ ↦ j.val - (b - 1 - dMerge))
          (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
          (fun a ha b' hb' _ ↦ Fin.ext (by
            have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb').2; omega))
          (fun t ht ↦ ⟨⟨b - 1 - dMerge + t, by have := Finset.mem_range.mp ht; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
      have hS_card : (dMerge + 1) * (dMerge + 1) ≤ S.card := by
        rw [Finset.card_biUnion fun i _ j _ hij ↦ hP'_disj hij]
        have hP'_card : ∀ i : Fin nonroot.length, (P' i).card = dMerge + 1 := fun i ↦ by
          rw [Finset.card_image_of_injective _ (hp_inj i), hsuf_card]
        simp_rw [hP'_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        exact Nat.mul_le_mul_right (dMerge + 1) hnr_len
      have hno_merge : ∀ i j : Fin nonroot.length, i ≠ j → ∀ a : Fin n,
          Relation.ReflTransGen D.Adj a (c i) → Relation.ReflTransGen D.Adj a (c j) →
          dMerge < digraphDist D a (c i) ∨ dMerge < digraphDist D a (c j) :=
            fun i j hij a hai haj ↦ by
        have hci_unm : (c i).val ∈ finalSt.2.2 := by
          change res.1[(idx i).val] ∈ finalSt.2.2; rw [hidx i]; exact hnr_mem_unm i
        have hcj_unm : (c j).val ∈ finalSt.2.2 := by
          change res.1[(idx j).val] ∈ finalSt.2.2; rw [hidx j]; exact hnr_mem_unm j
        have hne_val : (c i).val ≠ (c j).val := fun h ↦
          hij ((List.nodup_iff_injective_getElem.mp hnr_nodup)
            (by dsimp only; rw [← hidx i, ← hidx j]; exact h))
        exact hinv.maximal hlt_cap (c i).val hci_unm (c j).val (List.mem_append_left _ hcj_unm)
          hne_val (c i).isLt (c j).isLt a hai haj
      have hS_sub : ∀ y ∈ S, ∃ (i : Fin nonroot.length) (j : Fin ((b - 1) + 1)),
          b - 1 - dMerge ≤ j.val ∧ y = p i j := fun y hy ↦ by
        obtain ⟨i, -, hyP⟩ := Finset.mem_biUnion.mp hy
        obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hyP
        exact ⟨i, j, (Finset.mem_filter.mp hjS).2, rfl⟩
      have hbound : ∀ (x : Fin n) (R : ℕ), R ≤ b - 1 →
          ((digraphOutBallFinset D x R) ∩ S).card ≤ R + 1 :=
        fun x R hR ↦ card_outBall_inter_subpaths_le hT hdMerge_le hp0 hpadj hno_merge S hS_sub x hR
      have hquad : b * (b + 1) / 2 < (dMerge + 1) * (dMerge + 1) := by
        have hM_lo : 381 * b ≤ 200 * M + 199 := by omega
        have hd_lo : 162 * b + 202 ≤ 200 * (dMerge + 1) := by omega
        have hdiv : 2 * (b * (b + 1) / 2) ≤ b * (b + 1) := Nat.mul_div_le _ 2
        nlinarith
      have hlt_bn :=
        lt_digraphBurningNumber_of_card_gt_triangular hbound (lt_of_lt_of_le hquad hS_card)
      omega

/-- **Theorem 4 (`main.tex:873-876`, executable specification)**:
on any finite single-rooted directed tree (arborescence) `D` matching `adj`,
`arborescenceBurnApprox1905List adj` returns a valid directed burning sequence of length at most
`(381 * digraphBurningNumber D) / 200`, hence at most `1.905 * digraphBurningNumber D`. -/
theorem arborescenceBurnApprox1905List_spec {adj : List (List Bool)} {D : Digraph (Fin n)}
    (hD : IsSingleRootedTree D) (hadj : MatchesDigraphAdj adj D) :
    let seq := arborescenceBurnApprox1905List adj
    (∀ x ∈ seq, x < n) ∧
    (∃ hlt : ∀ i : Fin seq.length, seq[i.val] < n,
      DigraphIsBurningSeq D seq.length (fun i : Fin seq.length ↦ (⟨seq[i.val], hlt i⟩ : Fin n))) ∧
    seq.length ≤ (381 * digraphBurningNumber D) / 200 ∧
    (seq.length : ℝ) ≤ (1.905 : ℝ) * (digraphBurningNumber D : ℝ) := by
  classical
  have hP : IsPolytree D := hD.isPolytree
  have hne : Nonempty (Fin n) := hP.nonempty
  set bOpt := digraphBurningNumber D
  have hbOpt_pos : 1 ≤ bOpt := digraphBurningNumber_pos D
  have hbOpt_le_n : bOpt ≤ n := by simpa using digraphBurningNumber_le_card D
  let f : ℕ → Option (List ℕ) := fun k ↦ getCentersSingleRootedList adj (k + 1)
  have hf_bOpt : (f (bOpt - 1)).isSome := by
    have hsub : bOpt - 1 + 1 = bOpt := by omega
    simpa [f, hsub] using (getCentersSingleRootedList_spec hD hadj hbOpt_pos).2 le_rfl
  cases hfind : (List.range n).findSome? f with
  | none =>
    have hnone := List.findSome?_eq_none_iff.mp hfind (bOpt - 1) (List.mem_range.mpr (by omega))
    simp [hnone] at hf_bOpt
  | some seq =>
    have hseq_eq : arborescenceBurnApprox1905List adj = seq := by
      unfold arborescenceBurnApprox1905List
      rw [hadj.1]
      change (match (List.range n).findSome? f with | some s => s | none => List.range n) = seq
      rw [hfind]
    suffices ∀ s : List ℕ, seq = s →
        (∀ x ∈ s, x < n) ∧
        (∃ hlt : ∀ i : Fin s.length, s[i.val] < n,
          DigraphIsBurningSeq D s.length (fun i : Fin s.length ↦ (⟨s[i.val], hlt i⟩ : Fin n))) ∧
        s.length ≤ (381 * bOpt) / 200 ∧
        (s.length : ℝ) ≤ (1.905 : ℝ) * (bOpt : ℝ) from this _ hseq_eq.symm
    rintro _ rfl
    obtain ⟨k₀, hk₀_lt, hfk₀, hprev⟩ := findSome?_range_first f n hfind
    have hk₀_le : k₀ ≤ bOpt - 1 := by
      by_contra hgt
      have hnone := hprev (bOpt - 1) (by omega)
      simp [hnone] at hf_bOpt
    obtain ⟨hltV, hburn, hlen_k0⟩ :=
      (getCentersSingleRootedList_spec hD hadj (by omega : 1 ≤ k₀ + 1)).1 seq hfk₀
    have hlen_opt : seq.length ≤ (381 * bOpt) / 200 := by
      have hmono : (381 * (k₀ + 1)) / 200 ≤ (381 * bOpt) / 200 :=
        Nat.div_le_div_right (Nat.mul_le_mul_left 381 (by omega))
      exact le_trans hlen_k0 hmono
    have hreal : (seq.length : ℝ) ≤ (1.905 : ℝ) * (bOpt : ℝ) := by
      have hmul : 200 * seq.length ≤ 381 * bOpt := by omega
      have hmulR : (200 : ℝ) * (seq.length : ℝ) ≤ (381 : ℝ) * (bOpt : ℝ) := by exact_mod_cast hmul
      linarith
    exact ⟨hltV, hburn, hlen_opt, hreal⟩

/-- **Theorem 4 (`main.tex:873-876`, polymorphic finite-arborescence statement)**:
every finite single-rooted directed tree (arborescence) `D` admits a directed burning sequence of
length `m ≤ (381 * digraphBurningNumber D) / 200` (hence `(m : ℝ) ≤ 1.905 * b(D)`). -/
theorem exists_arborescence_burningSeq_approx_1905 {V : Type*} [Finite V] {D : Digraph V}
    (hD : IsSingleRootedTree D) :
    ∃ (m : ℕ) (x : Fin m → V),
      DigraphIsBurningSeq D m x ∧
      m ≤ (381 * digraphBurningNumber D) / 200 ∧
      (m : ℝ) ≤ (1.905 : ℝ) * (digraphBurningNumber D : ℝ) := by
  have := Fintype.ofFinite V
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let D' : Digraph (Fin (Fintype.card V)) := ⟨fun u v ↦ D.Adj (e.symm u) (e.symm v)⟩
  have hrel : ∀ u v : V, D.Adj u v ↔ D'.Adj (e u) (e v) := fun _ _ ↦ by simp [D']
  have hD' : IsSingleRootedTree D' := by
    obtain ⟨r, hr⟩ := isSingleRootedTree_iff.mp hD
    obtain ⟨hno, huniq, hreach⟩ := Digraph.isOutArborescence_iff.mp hr
    refine isSingleRootedTree_iff.mpr ⟨e r, Digraph.isOutArborescence_iff.mpr
      ⟨fun u hu ↦ hno (e.symm u) (by simpa [D'] using hu), fun v hvr ↦ ?_, fun v ↦ ?_⟩⟩
    · obtain ⟨u, huv, hu_uniq⟩ := huniq (e.symm v) fun h ↦ hvr (by simpa using congrArg e h)
      exact ⟨e u, by simpa [D'] using huv, fun u' hu' ↦ by simpa using congrArg e (hu_uniq _ hu')⟩
    · have hmap : ∀ {a b : V}, Relation.ReflTransGen D.Adj a b →
          Relation.ReflTransGen D'.Adj (e a) (e b) := fun h ↦ by
        induction h with
        | refl => exact .refl
        | tail _ hab ih => exact ih.tail ((hrel _ _).mp hab)
      simpa using hmap (hreach (e.symm v))
  let adj : List (List Bool) :=
    (List.finRange (Fintype.card V)).map fun u ↦
      (List.finRange (Fintype.card V)).map fun v ↦ decide (D'.Adj u v)
  have hadj : MatchesDigraphAdj adj D' :=
    ⟨by simp [adj], fun u v ↦ by
      simp [adj, digraphAdjGet_eq, List.getD_eq_getElem?_getD, u.isLt, v.isLt]⟩
  obtain ⟨-, ⟨hlt, hburn'⟩, hlen', hreal'⟩ := arborescenceBurnApprox1905List_spec hD' hadj
  rw [digraphIsBurningSeq_iff] at hburn'
  rw [digraphBurningNumber_eq_of_equiv e hrel] at hlen' hreal'
  have hreach_bwd : ∀ {k : ℕ} {u v : Fin (Fintype.card V)}, DigraphReachIn D' k u v →
      DigraphReachIn D k (e.symm u) (e.symm v) := fun h ↦ by
    induction h with | refl k u => exact .refl k _ | step hadj _ ih => exact .step hadj ih
  refine ⟨(arborescenceBurnApprox1905List adj).length,
    fun i ↦ e.symm ⟨(arborescenceBurnApprox1905List adj)[i.val], hlt i⟩,
    digraphIsBurningSeq_iff.mpr fun y ↦ ?_, hlen', hreal'⟩
  obtain ⟨k, hk⟩ := hburn' (e y); exact ⟨k, by simpa using hreach_bwd hk⟩

end Theorem4

end Papers.arxiv_2307_08505
