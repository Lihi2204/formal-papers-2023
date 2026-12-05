module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Gao, Hong Liu, "Many
   Hamiltonian subsets in large graphs with given density", arXiv:2301.07467
   (arXiv:2301.07467v2), https://arxiv.org/abs/2301.07467,
   DOI: https://doi.org/10.1017/s0963548323000317. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2301_07467.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cycles and Hamiltonian Subsets in $\beta$-Graphs (`arXiv:2301.07467v2`)

This module formalizes under standard Lean axioms the local-expansion cycle theorem of Krivelevich
and the Hamiltonian-subset enumeration results for $\beta$-graphs from `arXiv:2301.07467v2`
(Section 5).

An $n$-vertex simple graph $G$ is a $\beta$-graph if every pair of disjoint vertex sets $A, B$ each
of cardinality strictly exceeding $\beta n$ is joined by at least one edge of $G$. Combining
Krivelevich's depth-first-search cycle criterion with neighborhood expansion in induced subgraphs
of $\beta$-graphs yields long cycles in linear-sized subsets and an exponential lower bound on the
number $h(G)$ (`hamiltonianSubsetCount G`) of Hamiltonian subsets.

## Main declarations

* `Papers.«arxiv-2301.07467».exists_cycle_length_ge_of_neighborhood_expansion`: if $k > 0$,
  $t \ge 2$, $|V| > k$, and every subset $W$ with $k / 2 \le |W| \le k$ has at least $t$ external
  neighbors in $G$, then $G$ contains a cycle of length at least $t + 1$.
* `Papers.«arxiv-2301.07467».exists_cycle_length_ge_of_finset_expansion`: finite-set formulation of
  Krivelevich's local-expansion cycle criterion.
* `Papers.«arxiv-2301.07467».IsBetaGraph`: edge-distribution predicate requiring an edge between
  every two disjoint vertex subsets of size strictly greater than $\beta |V|$.
* `Papers.«arxiv-2301.07467».isBetaGraph_of_expander_mixing`: derivation of `IsBetaGraph` from an
  expander-mixing discrepancy inequality when $\lambda \le \beta^2 d$.
* `Papers.«arxiv-2301.07467».IsBetaGraph.exists_cycle_induce_of_three_mul_floor_add_three_le`:
  discrete cycle-length bound $|S| - 3 \lfloor \beta n \rfloor$ in induced subgraphs $G[S]$.
* `Papers.«arxiv-2301.07467».exists_cycle_in_betaGraph_induce`: repaired induced-subgraph cycle
  lemma guaranteeing a cycle of length at least $(c - 3\beta) n$ in $G[S]$ when $|S| \ge c n$ and
  $(c - 3\beta) n \ge 3$.
* `Papers.«arxiv-2301.07467».betaGraph_choose_ratio_le_hamiltonianSubsetCount`: binomial-ratio
  lower bound $\binom{n}{\lfloor n/2 \rfloor} /
  \binom{\lfloor (1/2 + 3\beta) n \rfloor}{\lfloor 3\beta n \rfloor}$ on
  `hamiltonianSubsetCount G` for an $n$-vertex $\beta$-graph when $(1/2 - 3\beta) n \ge 3$.
* `Papers.«arxiv-2301.07467».two_rpow_le_betaGraph_choose_ratio`: elementary falling-factorial
  comparison bounding $2^{(1/2 - 3\beta) n}$ above by the binomial ratio for all $n \ge 2$ and
  $0 \le \beta \le 1/6$.
* `Papers.«arxiv-2301.07467».two_rpow_le_hamiltonianSubsetCount_of_isBetaGraph`: exponential
  lower bound $2^{(1/2 - 3\beta) n} \le h(G)$ for a $\beta$-graph when $(1/2 - 3\beta) n \ge 3$.
* `Papers.«arxiv-2301.07467».isBetaGraph_cocktailPartyGraph` and
  `Papers.«arxiv-2301.07467».exists_noncomplete_betaGraph_satisfying_threshold`: concrete
  non-complete $(1/12)$-graph witness on canonical `SimpleGraph.cocktailPartyGraph 6` satisfying
  the threshold and `8 ≤ hamiltonianSubsetCount G`.
* `Papers.«arxiv-2301.07467».not_forall_cycle_in_betaGraph_unbounded` and
  `Papers.«arxiv-2301.07467».not_forall_betaGraph_hamiltonianSubsetCount_unbounded`: concrete
  counterexamples witnessing necessity of the cycle-length threshold $\ge 3$.

## Source correspondence

* `\label{lem:find long cycle}` (`main.tex`, `arXiv:2301.07467v2`, Section 5; Krivelevich [17]):
  `exists_cycle_length_ge_of_neighborhood_expansion`,
  `exists_cycle_length_ge_of_finset_expansion`.
* `\label{Cycle in beta graph}` (`main.tex`, `arXiv:2301.07467v2`, Section 5):
  `IsBetaGraph.exists_cycle_induce_of_three_mul_floor_add_three_le`,
  `exists_cycle_in_betaGraph_induce`.
* `\label{main:3}` (`main.tex`, `arXiv:2301.07467v2`, Section 5):
  `betaGraph_choose_ratio_le_hamiltonianSubsetCount`,
  `two_rpow_le_betaGraph_choose_ratio`,
  `two_rpow_le_hamiltonianSubsetCount_of_isBetaGraph`.
-/

public section

namespace Papers.arxiv_2301_07467

open scoped Finset

/-! ### Part 1: Depth-First-Search Forest and Krivelevich's Cycle Criterion -/

section DFS

private def dfsInvariant {V : Type*}
    (G : SimpleGraph V) (stack : List V) (unvisited : Finset V) (anc : V → List V) : Prop :=
  (∀ x ∉ unvisited, ∃ l, anc x = l ++ [x]) ∧
  (∀ x ∉ unvisited, (anc x).Nodup) ∧
  (∀ x ∉ unvisited, (anc x).IsChain G.Adj) ∧
  (∀ x ∉ unvisited, ∀ y ∈ anc x, y ∉ unvisited ∧ anc y <+: anc x) ∧
  (∀ top rest, stack = top :: rest → top ∉ unvisited ∧ stack = (anc top).reverse) ∧
  (∀ x ∉ unvisited, x ∉ stack → ∀ y ∈ unvisited, ¬G.Adj x y) ∧
  (∀ x ∉ unvisited, ∀ y ∉ unvisited, G.Adj x y → y ∈ anc x ∨ x ∈ anc y)

private lemma eq_of_prefix_of_last {V : Type*} {l₁ l₂ q : List V} {v : V}
    (hnd : l₂.Nodup) (hp : l₁ <+: l₂) (hl₁ : ∃ p, l₁ = p ++ [v]) (hq : q ++ [v] <+: l₂) :
    l₁ = q ++ [v] := by
  obtain ⟨p, rfl⟩ := hl₁
  have hp_nd : (p ++ [v]).Nodup := hnd.sublist hp.sublist
  have hq_nd : (q ++ [v]).Nodup := hnd.sublist hq.sublist
  rcases lt_trichotomy p.length q.length with hlt | heq | hgt
  · exfalso
    have hsub : p ++ [v] <+: q :=
      List.prefix_of_prefix_length_le hp ((List.prefix_append q [v]).trans hq) (by simp; omega)
    rw [List.nodup_append] at hq_nd
    exact hq_nd.2.2 v (hsub.subset (by simp)) v (by simp) rfl
  · obtain ⟨t, ht⟩ := List.prefix_of_prefix_length_le hp hq (by simp [heq])
    have ht0 : t = [] := by
      have hlen := congrArg List.length ht
      simp only [List.length_append, List.length_singleton] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    simpa [ht0] using ht
  · exfalso
    have hsub : q ++ [v] <+: p :=
      List.prefix_of_prefix_length_le hq ((List.prefix_append p [v]).trans hp) (by simp; omega)
    rw [List.nodup_append] at hp_nd
    exact hp_nd.2.2 v (hsub.subset (by simp)) v (by simp) rfl

private lemma dfs_step_root {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {unvisited : Finset V} {anc : V → List V}
    (hinv : dfsInvariant G [] unvisited anc) {r : V} (hr : r ∈ unvisited) :
    dfsInvariant G [r] (unvisited.erase r) (Function.update anc r [r]) := by
  obtain ⟨hlast, hnd, hch, hpref, _, hno, hedge⟩ := hinv
  have hupd : ∀ z ∉ unvisited, Function.update anc r [r] z = anc z := by
    intro z hz; apply Function.update_of_ne; rintro rfl; exact hz hr
  have hnot_unv : ∀ {x}, x ≠ r → x ∉ unvisited.erase r → x ∉ unvisited :=
    fun hne hx h ↦ hx (Finset.mem_erase.mpr ⟨hne, h⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxr : x = r
    · exact ⟨[], by simp [hxr]⟩
    · rw [hupd x (hnot_unv hxr hx)]; exact hlast x (hnot_unv hxr hx)
  · intro x hx
    by_cases hxr : x = r
    · simp [hxr]
    · rw [hupd x (hnot_unv hxr hx)]; exact hnd x (hnot_unv hxr hx)
  · intro x hx
    by_cases hxr : x = r
    · simp [hxr]
    · rw [hupd x (hnot_unv hxr hx)]; exact hch x (hnot_unv hxr hx)
  · intro x hx y hy
    by_cases hxr : x = r
    · subst hxr
      simp only [Function.update_self, List.mem_singleton] at hy
      subst hy
      exact ⟨Finset.notMem_erase _ _, List.prefix_rfl⟩
    · have hx' := hnot_unv hxr hx
      rw [hupd x hx'] at hy ⊢
      obtain ⟨hyu, hyp⟩ := hpref x hx' y hy
      rw [hupd y hyu]
      exact ⟨fun h ↦ hyu (Finset.mem_of_mem_erase h), hyp⟩
  · intro top rest hst
    simp only [List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact ⟨Finset.notMem_erase _ _, by simp⟩
  · intro x hx hxs y hy
    have hxr : x ≠ r := fun h ↦ hxs (by simp [h])
    exact hno x (hnot_unv hxr hx) (by simp) y (Finset.mem_of_mem_erase hy)
  · intro x hx y hy hxy
    by_cases hxr : x = r
    · subst hxr
      by_cases hyr : y = x
      · exact (hxy.ne hyr.symm).elim
      · exact (hno y (hnot_unv hyr hy) (by simp) x hr hxy.symm).elim
    · have hx' := hnot_unv hxr hx
      by_cases hyr : y = r
      · subst hyr
        exact (hno x hx' (by simp) y hr hxy).elim
      · have hy' := hnot_unv hyr hy
        rw [hupd x hx', hupd y hy']
        exact hedge x hx' y hy' hxy

private lemma dfs_step_push {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {top : V} {rest : List V} {unvisited : Finset V} {anc : V → List V}
    (hinv : dfsInvariant G (top :: rest) unvisited anc)
    {w : V} (hw : w ∈ unvisited) (hadj : G.Adj top w) :
    dfsInvariant G (w :: top :: rest) (unvisited.erase w)
      (Function.update anc w (anc top ++ [w])) := by
  obtain ⟨hlast, hnd, hch, hpref, hstk, hno, hedge⟩ := hinv
  obtain ⟨htop_unv, hstk_rev⟩ := hstk top rest rfl
  have hupd : ∀ z ∉ unvisited, Function.update anc w (anc top ++ [w]) z = anc z := fun z hz ↦
    Function.update_of_ne (fun hzw ↦ hz (by simpa [hzw] using hw)) _ anc
  have hnot_unv : ∀ {x}, x ≠ w → x ∉ unvisited.erase w → x ∉ unvisited :=
    fun hne hx h ↦ hx (Finset.mem_erase.mpr ⟨hne, h⟩)
  have hw_not_anc_top : w ∉ anc top := fun hm ↦ (hpref top htop_unv w hm).1 hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxw : x = w
    · exact ⟨anc top, by simp [hxw]⟩
    · rw [hupd x (hnot_unv hxw hx)]; exact hlast x (hnot_unv hxw hx)
  · intro x hx
    by_cases hxw : x = w
    · subst hxw
      rw [Function.update_self, List.nodup_append]
      refine ⟨hnd top htop_unv, List.nodup_singleton x, fun a ha b hb hab ↦ ?_⟩
      rw [List.mem_singleton] at hb
      exact hw_not_anc_top (by simpa [hab, hb] using ha)
    · rw [hupd x (hnot_unv hxw hx)]; exact hnd x (hnot_unv hxw hx)
  · intro x hx
    by_cases hxw : x = w
    · subst hxw
      rw [Function.update_self]
      obtain ⟨l, hl⟩ := hlast top htop_unv
      have hch_top := hch top htop_unv
      rw [hl] at hch_top ⊢
      refine List.IsChain.append hch_top (List.isChain_singleton x) fun z hz y hy ↦ ?_
      rw [Option.mem_def, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil top []),
        List.getLast?_singleton, Option.some.injEq] at hz
      rw [Option.mem_def, List.head?_cons, Option.some.injEq] at hy
      exact hz ▸ hy ▸ hadj
    · rw [hupd x (hnot_unv hxw hx)]; exact hch x (hnot_unv hxw hx)
  · intro x hx y hy
    by_cases hxw : x = w
    · subst hxw
      rw [Function.update_self] at hy ⊢
      rcases List.mem_append.mp hy with hy_top | hy_w
      · obtain ⟨hyu, hyp⟩ := hpref top htop_unv y hy_top
        rw [hupd y hyu]
        exact ⟨fun h ↦ hyu (Finset.mem_of_mem_erase h), hyp.trans (List.prefix_append _ _)⟩
      · rw [List.mem_singleton] at hy_w
        subst hy_w
        rw [Function.update_self]
        exact ⟨Finset.notMem_erase _ _, List.prefix_rfl⟩
    · have hx' := hnot_unv hxw hx
      rw [hupd x hx'] at hy ⊢
      obtain ⟨hyu, hyp⟩ := hpref x hx' y hy
      rw [hupd y hyu]
      exact ⟨fun h ↦ hyu (Finset.mem_of_mem_erase h), hyp⟩
  · intro top' rest' hst
    simp only [List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    refine ⟨Finset.notMem_erase _ _, ?_⟩
    rw [Function.update_self, List.reverse_append, List.reverse_singleton, List.singleton_append,
      ← hstk_rev]
  · intro x hx hxs y hy
    have hxw : x ≠ w := fun h ↦ hxs (by simp [h])
    have hxs' : x ∉ top :: rest := fun h ↦ hxs (List.mem_cons_of_mem w h)
    exact hno x (hnot_unv hxw hx) hxs' y (Finset.mem_of_mem_erase hy)
  · intro x hx y hy hxy
    by_cases hxw : x = w
    · subst hxw
      by_cases hyw : y = x
      · exact (hxy.ne hyw.symm).elim
      · have hy' := hnot_unv hyw hy
        rw [Function.update_self, hupd y hy']
        by_cases hys : y ∈ top :: rest
        · left
          rw [hstk_rev] at hys
          exact List.mem_append_left [x] (List.mem_reverse.mp hys)
        · exact (hno y hy' hys x hw hxy.symm).elim
    · have hx' := hnot_unv hxw hx
      by_cases hyw : y = w
      · subst hyw
        rw [hupd x hx', Function.update_self]
        by_cases hxs : x ∈ top :: rest
        · right
          rw [hstk_rev] at hxs
          exact List.mem_append_left [y] (List.mem_reverse.mp hxs)
        · exact (hno x hx' hxs y hw hxy).elim
      · have hy' := hnot_unv hyw hy
        rw [hupd x hx', hupd y hy']
        exact hedge x hx' y hy' hxy

private lemma dfs_step_pop {V : Type*}
    {G : SimpleGraph V} {top : V} {rest : List V} {unvisited : Finset V} {anc : V → List V}
    (hinv : dfsInvariant G (top :: rest) unvisited anc)
    (hnone : ∀ w ∈ unvisited, ¬G.Adj top w) :
    dfsInvariant G rest unvisited anc := by
  obtain ⟨hlast, hnd, hch, hpref, hstk, hno, hedge⟩ := hinv
  obtain ⟨htop_unv, hstk_rev⟩ := hstk top rest rfl
  refine ⟨hlast, hnd, hch, hpref, ?_, ?_, hedge⟩
  · intro prev rest' hrest
    have hrev : (anc top).reverse = top :: prev :: rest' := by rw [← hstk_rev, hrest]
    have hanc_top : anc top = (rest'.reverse ++ [prev]) ++ [top] := by
      have := congrArg List.reverse hrev
      simpa [List.reverse_reverse, List.append_assoc] using this
    have hprev_mem : prev ∈ anc top := by simp [hanc_top]
    obtain ⟨hprev_unv, hprev_pref⟩ := hpref top htop_unv prev hprev_mem
    have hq_pref : rest'.reverse ++ [prev] <+: anc top := ⟨[top], hanc_top.symm⟩
    have hanc_prev : anc prev = rest'.reverse ++ [prev] :=
      eq_of_prefix_of_last (hnd top htop_unv) hprev_pref (hlast prev hprev_unv) hq_pref
    refine ⟨hprev_unv, ?_⟩
    rw [hanc_prev, List.reverse_append, List.reverse_singleton, List.reverse_reverse,
      List.singleton_append, hrest]
  · intro x hx hxs y hy
    by_cases hxt : x = top
    · exact hxt ▸ hnone y hy
    · exact hno x hx (fun hm ↦ (List.mem_cons.mp hm).elim hxt hxs) y hy

private lemma dfs_extract_done {V : Type*}
    {G : SimpleGraph V} {stack : List V} {anc : V → List V}
    (hinv : dfsInvariant G stack ∅ anc) :
    ∃ anc' : V → List V,
      (∀ x, ∃ l, anc' x = l ++ [x]) ∧
      (∀ x, (anc' x).Nodup) ∧
      (∀ x, (anc' x).IsChain G.Adj) ∧
      (∀ x, ∀ y ∈ anc' x, anc' y <+: anc' x) ∧
      (∀ x y, G.Adj x y → y ∈ anc' x ∨ x ∈ anc' y) :=
  ⟨anc, fun x ↦ hinv.1 x (Finset.notMem_empty x),
    fun x ↦ hinv.2.1 x (Finset.notMem_empty x),
    fun x ↦ hinv.2.2.1 x (Finset.notMem_empty x),
    fun x y hy ↦ (hinv.2.2.2.1 x (Finset.notMem_empty x) y hy).2,
    fun x y hxy ↦ hinv.2.2.2.2.2.2 x (Finset.notMem_empty x) y (Finset.notMem_empty y) hxy⟩

private lemma dfs_run {V : Type*} (G : SimpleGraph V) :
    ∀ n : ℕ, ∀ (stack : List V) (unvisited : Finset V) (anc : V → List V),
      2 * #unvisited + stack.length ≤ n →
      dfsInvariant G stack unvisited anc →
      ∃ anc' : V → List V,
        (∀ x, ∃ l, anc' x = l ++ [x]) ∧
        (∀ x, (anc' x).Nodup) ∧
        (∀ x, (anc' x).IsChain G.Adj) ∧
        (∀ x, ∀ y ∈ anc' x, anc' y <+: anc' x) ∧
        (∀ x y, G.Adj x y → y ∈ anc' x ∨ x ∈ anc' y)
  | 0, stack, unvisited, anc, hle, hinv => by
      have hu : unvisited = ∅ := Finset.card_eq_zero.mp (by omega)
      exact dfs_extract_done (hu ▸ hinv)
  | n + 1, [], unvisited, anc, hle, hinv => by
      classical
      by_cases hne : unvisited.Nonempty
      · obtain ⟨r, hr⟩ := hne
        have hcard := Finset.card_erase_add_one hr
        exact dfs_run G n [r] (unvisited.erase r) (Function.update anc r [r])
          (by simp at hle ⊢; omega) (dfs_step_root hinv hr)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact dfs_extract_done (hne ▸ hinv)
  | n + 1, top :: rest, unvisited, anc, hle, hinv => by
      classical
      by_cases hex : ∃ w ∈ unvisited, G.Adj top w
      · obtain ⟨w, hw, hadj⟩ := hex
        have hcard := Finset.card_erase_add_one hw
        exact dfs_run G n (w :: top :: rest) (unvisited.erase w)
          (Function.update anc w (anc top ++ [w]))
          (by simp at hle ⊢; omega) (dfs_step_push hinv hw hadj)
      · push Not at hex
        exact dfs_run G n rest unvisited anc (by simp at hle; omega) (dfs_step_pop hinv hex)

private lemma exists_dfs_forest {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ anc : V → List V,
      (∀ x, ∃ l, anc x = l ++ [x]) ∧
      (∀ x, (anc x).Nodup) ∧
      (∀ x, (anc x).IsChain G.Adj) ∧
      (∀ x, ∀ y ∈ anc x, anc y <+: anc x) ∧
      (∀ x y, G.Adj x y → y ∈ anc x ∨ x ∈ anc y) := by
  classical
  cases nonempty_fintype V
  apply dfs_run G (2 * #(Finset.univ : Finset V)) [] Finset.univ (fun _ ↦ []) (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma greedy_subfamily_card_between {ι V : Type*} [DecidableEq V]
    {S : Finset ι} {f : ι → Finset V} {k : ℕ}
    (hk : 0 < k)
    (hdisj : (S : Set ι).PairwiseDisjoint f)
    (hle : ∀ i ∈ S, #(f i) ≤ k)
    (hsum : k ≤ ∑ i ∈ S, #(f i)) :
    ∃ I ⊆ S, (k : ℝ) / 2 ≤ (#(I.biUnion f) : ℝ) ∧ #(I.biUnion f) ≤ k := by
  classical
  by_cases hbig : ∃ i ∈ S, (k : ℝ) / 2 ≤ (#(f i) : ℝ)
  · obtain ⟨i, hi, hge⟩ := hbig
    exact ⟨{i}, Finset.singleton_subset_iff.mpr hi, by simpa using hge, by simpa using hle i hi⟩
  · push Not at hbig
    suffices haux : ∀ T ⊆ S,
        (∃ I ⊆ T, (k : ℝ) / 2 ≤ (#(I.biUnion f) : ℝ) ∧ #(I.biUnion f) ≤ k) ∨
        (#(T.biUnion f) : ℝ) < (k : ℝ) / 2 by
      rcases haux S Finset.Subset.rfl with ⟨I, hI, h1, h2⟩ | hlt
      · exact ⟨I, hI, h1, h2⟩
      · exfalso
        have hk_le : (k : ℝ) ≤ (#(S.biUnion f) : ℝ) := by
          rw [Finset.card_biUnion hdisj]
          exact_mod_cast hsum
        linarith
    intro T hTS
    induction T using Finset.induction_on with
    | empty =>
        right
        simp only [Finset.biUnion_empty, Finset.card_empty, Nat.cast_zero]
        positivity
    | @insert a T' ha ih =>
        have haS : a ∈ S := hTS (Finset.mem_insert_self a T')
        have hT'S : T' ⊆ S := (Finset.subset_insert a T').trans hTS
        rcases ih hT'S with ⟨I, hIT', h1, h2⟩ | hlt
        · exact Or.inl ⟨I, hIT'.trans (Finset.subset_insert a T'), h1, h2⟩
        · have hdisj_a : Disjoint (f a) (T'.biUnion f) := by
            rw [Finset.disjoint_biUnion_right]
            intro b hb
            exact hdisj haS (hT'S hb) (fun hab ↦ ha (hab ▸ hb))
          have hcard_ins : #((insert a T').biUnion f) = #(f a) + #(T'.biUnion f) := by
            rw [Finset.biUnion_insert, Finset.card_union_of_disjoint hdisj_a]
          by_cases hge : (k : ℝ) / 2 ≤ (#((insert a T').biUnion f) : ℝ)
          · left
            refine ⟨insert a T', Finset.Subset.rfl, hge, ?_⟩
            have hlt_k : (#((insert a T').biUnion f) : ℝ) < (k : ℝ) := by
              have := hbig a haS
              rw [hcard_ins, Nat.cast_add]; linarith
            exact_mod_cast hlt_k.le
          · exact Or.inr (lt_of_not_ge hge)

private lemma walk_of_chain_nodup {V : Type*} {G : SimpleGraph V} :
    ∀ {l : List V} {u v : V},
      l ≠ [] → l.head? = some u → l.getLast? = some v → l.IsChain G.Adj → l.Nodup →
      ∃ p : G.Walk u v, p.IsPath ∧ p.support = l ∧ p.length + 1 = l.length
  | [], _, _, hne, _, _, _, _ => (hne rfl).elim
  | [a], u, v, _, hhd, hlst, _, _ => by
      simp only [List.head?_cons, Option.some.injEq] at hhd
      simp only [List.getLast?_singleton, Option.some.injEq] at hlst
      subst hhd; subst hlst
      exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, rfl, rfl⟩
  | a :: b :: rest, u, v, _, hhd, hlst, hch, hnd => by
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      rw [List.isChain_cons_cons] at hch
      rw [List.nodup_cons] at hnd
      obtain ⟨p, hp_path, hp_supp, hp_len⟩ :=
        walk_of_chain_nodup (List.cons_ne_nil b rest) rfl (by simpa using hlst) hch.2 hnd.2
      exact ⟨.cons hch.1 p, hp_path.cons (hp_supp ▸ hnd.1), by simp [hp_supp], by simp [hp_len]⟩

private lemma cycle_of_dfs_back_edge {V : Type*} {G : SimpleGraph V} {anc : V → List V}
    (hlast : ∀ x, ∃ l, anc x = l ++ [x]) (hnd : ∀ x, (anc x).Nodup)
    (hch : ∀ x, (anc x).IsChain G.Adj) {v c x y : V} {t : ℕ} (ht : 2 ≤ t)
    (hlen_v : t ≤ (anc v).length) (hcp : anc v ++ [c] <+: anc x)
    (hy_take : y ∈ (anc v).take ((anc v).length - (t - 1))) (hxy : G.Adj x y) :
    ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ t + 1 ≤ p.length := by
  obtain ⟨a, ha_lt, hay⟩ := List.mem_iff_getElem.mp hy_take
  have ha_cut : a < (anc v).length - (t - 1) :=
    lt_of_lt_of_le ha_lt (List.length_take_le _ (anc v))
  have ha_anc_v : a < (anc v).length := by omega
  have hy_get_v : (anc v)[a] = y := by simpa [List.getElem_take] using hay
  have hx_len : (anc v).length + 1 ≤ (anc x).length := by simpa using hcp.length_le
  have ha_anc_x : a < (anc x).length := by omega
  have hy_get_x : (anc x)[a] = y := by
    obtain ⟨tail_x, htx⟩ := (List.prefix_append (anc v) [c]).trans hcp
    simp only [← htx, List.getElem_append_left ha_anc_v, hy_get_v]
  let seg := (anc x).drop a
  have hseg_len : t + 1 ≤ seg.length := by simp only [seg, List.length_drop]; omega
  have hseg_ne : seg ≠ [] := fun h ↦ by simp [h] at hseg_len
  have hseg_head : seg.head? = some y := by
    simp [seg, List.head?_drop, List.getElem?_eq_getElem ha_anc_x, hy_get_x]
  have hseg_last : seg.getLast? = some x := by
    obtain ⟨lx, hlx⟩ := hlast x
    rw [List.getLast?_drop]
    split_ifs with hge
    · omega
    · rw [hlx, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x [])]; simp
  obtain ⟨p, hp_path, _, hp_len⟩ := walk_of_chain_nodup hseg_ne hseg_head hseg_last
    ((hch x).drop a) ((hnd x).sublist (List.drop_sublist a (anc x)))
  exact ⟨x, .cons hxy p, SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa using hp_path, by simp only [SimpleGraph.Walk.length_cons]; omega⟩,
    by simp only [SimpleGraph.Walk.length_cons]; omega⟩

/-- Finite-set formulation of Krivelevich's local-expansion cycle theorem: if $k > 0$, $t \ge 2$,
$|V| > k$, and every vertex subset $W$ with $k / 2 \le |W| \le k$ has at least $t$ external
neighbors in $V \setminus W$, then $G$ contains a simple cycle of length at least $t + 1$. -/
theorem exists_cycle_length_ge_of_finset_expansion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k t : ℕ} (hk : 0 < k) (ht : 2 ≤ t)
    (hn : k < Fintype.card V)
    (hN : ∀ W : Finset V, (k : ℝ) / 2 ≤ (#W : ℝ) → #W ≤ k →
      t ≤ #{v ∈ Finset.univ \ W | ∃ u ∈ W, G.Adj u v}) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ t + 1 ≤ p.length := by
  obtain ⟨anc, hlast, hnd, hch, hpref, hedge⟩ := exists_dfs_forest G
  let sub : V → Finset V := fun u ↦ {x ∈ Finset.univ | u ∈ anc x}
  let roots : Finset V := {r ∈ Finset.univ | anc r = [r]}
  have hlast_mem : ∀ x, x ∈ anc x := fun x ↦ by obtain ⟨l, hl⟩ := hlast x; simp [hl]
  have hanc_ne : ∀ x, anc x ≠ [] := fun x h ↦ by simpa [h] using hlast_mem x
  have hroot_of : ∀ x, ∃ r ∈ roots, r ∈ anc x := by
    intro x
    let r := (anc x).head (hanc_ne x)
    have hr_mem : r ∈ anc x := List.head_mem (hanc_ne x)
    have hq_pref : [] ++ [r] <+: anc x := ⟨(anc x).tail, by simp [r]⟩
    have hr_eq : anc r = [r] :=
      eq_of_prefix_of_last (hnd x) (hpref x r hr_mem) (hlast r) hq_pref
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_eq⟩, hr_mem⟩
  have hroots_disj : (roots : Set V).PairwiseDisjoint sub := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint (sub r₁) (sub r₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨t₁, ht₁⟩ : [r₁] <+: anc x :=
      (Finset.mem_filter.mp hr₁).2 ▸ hpref x r₁ (Finset.mem_filter.mp hx₁).2
    obtain ⟨t₂, ht₂⟩ : [r₂] <+: anc x :=
      (Finset.mem_filter.mp hr₂).2 ▸ hpref x r₂ (Finset.mem_filter.mp hx₂).2
    exact hne (List.cons.inj (ht₁.trans ht₂.symm)).1
  have hroots_union : roots.biUnion sub = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨r, hr, hrx⟩ := hroot_of x
    exact ⟨r, hr, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hrx⟩⟩
  have hex_big : ∃ u : V, k < #(sub u) := by
    by_contra h_all_le
    push Not at h_all_le
    have hsum : k ≤ ∑ r ∈ roots, #(sub r) := by
      rw [← Finset.card_biUnion hroots_disj, hroots_union, Finset.card_univ]; omega
    obtain ⟨I, hI, hW₁, hW₂⟩ :=
      greedy_subfamily_card_between hk hroots_disj (fun r _ ↦ h_all_le r) hsum
    let W := I.biUnion sub
    have hNW_empty : {v ∈ Finset.univ \ W | ∃ u ∈ W, G.Adj u v} = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      intro hyW ⟨x, hxW, hxy⟩
      obtain ⟨r, hrI, hxr⟩ := Finset.mem_biUnion.mp hxW
      have hr_anc_x : r ∈ anc x := (Finset.mem_filter.mp hxr).2
      have hr_eq : anc r = [r] := (Finset.mem_filter.mp (hI hrI)).2
      rcases hedge x y hxy with hy_in_x | hx_in_y
      · obtain ⟨t₁, ht₁⟩ : anc y <+: anc x := hpref x y hy_in_x
        obtain ⟨t₂, ht₂⟩ : [r] <+: anc x := hr_eq ▸ hpref x r hr_anc_x
        rcases hy_eq : anc y with _ | ⟨a, as⟩
        · exact (hanc_ne y hy_eq).elim
        · rw [hy_eq] at ht₁
          have har : a = r := (List.cons.inj (ht₁.trans ht₂.symm)).1
          subst har
          exact hyW (Finset.mem_biUnion.mpr ⟨a, hrI, Finset.mem_filter.mpr ⟨Finset.mem_univ y,
            by simp [hy_eq]⟩⟩)
      · exact hyW (Finset.mem_biUnion.mpr ⟨r, hrI, Finset.mem_filter.mpr ⟨Finset.mem_univ y,
          (hpref y x hx_in_y).subset hr_anc_x⟩⟩)
    have ht_le := hN W hW₁ hW₂
    rw [hNW_empty, Finset.card_empty] at ht_le
    omega
  let bigSet : Finset V := {u ∈ Finset.univ | k < #(sub u)}
  have hbig_ne : bigSet.Nonempty := by
    obtain ⟨u, hu⟩ := hex_big
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  obtain ⟨v, hv_mem, hv_max⟩ := bigSet.exists_max_image (fun u ↦ (anc u).length) hbig_ne
  have hv_big : k < #(sub v) := (Finset.mem_filter.mp hv_mem).2
  let children : Finset V := {c ∈ Finset.univ | anc c = anc v ++ [c]}
  have hch_disj : (children : Set V).PairwiseDisjoint sub := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (sub c₁) (sub c₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨t₁, ht₁⟩ : anc v ++ [c₁] <+: anc x :=
      (Finset.mem_filter.mp hc₁).2 ▸ hpref x c₁ (Finset.mem_filter.mp hx₁).2
    obtain ⟨t₂, ht₂⟩ : anc v ++ [c₂] <+: anc x :=
      (Finset.mem_filter.mp hc₂).2 ▸ hpref x c₂ (Finset.mem_filter.mp hx₂).2
    have heq : anc v ++ (c₁ :: t₁) = anc v ++ (c₂ :: t₂) := by
      simpa [List.append_assoc] using ht₁.trans ht₂.symm
    exact hne (List.cons.inj (List.append_cancel_left heq)).1
  have hch_union : children.biUnion sub = (sub v).erase v := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro ⟨c, hc, hxc⟩
      have hcp : anc v ++ [c] <+: anc x :=
        (Finset.mem_filter.mp hc).2 ▸ hpref x c (Finset.mem_filter.mp hxc).2
      refine ⟨fun h ↦ by have := h ▸ hcp.length_le; simp at this,
        Finset.mem_filter.mpr ⟨Finset.mem_univ x,
          hcp.subset (List.mem_append_left [c] (hlast_mem v))⟩⟩
    · rintro ⟨hxv_ne, hxv⟩
      obtain ⟨t, ht⟩ := hpref x v (Finset.mem_filter.mp hxv).2
      rcases t with _ | ⟨c, rest⟩
      · simp only [List.append_nil] at ht
        obtain ⟨lv, hlv⟩ := hlast v
        obtain ⟨lx, hlx⟩ := hlast x
        have hlast_eq := congrArg List.getLast? ht
        rw [hlv, hlx, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v []),
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x [])] at hlast_eq
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast_eq
        exact (hxv_ne hlast_eq.symm).elim
      · have hc_mem : c ∈ anc x := by rw [← ht]; simp
        have hq_pref : anc v ++ [c] <+: anc x := ⟨rest, by simpa [List.append_assoc] using ht⟩
        have hc_eq : anc c = anc v ++ [c] :=
          eq_of_prefix_of_last (hnd x) (hpref x c hc_mem) (hlast c) hq_pref
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_eq⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hc_mem⟩⟩
  have hch_le : ∀ c ∈ children, #(sub c) ≤ k := by
    intro c hc
    by_contra hc_gt
    have hle := hv_max c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩)
    have : (anc c).length = (anc v).length + 1 := by simp [(Finset.mem_filter.mp hc).2]
    omega
  have hch_sum : k ≤ ∑ c ∈ children, #(sub c) := by
    rw [← Finset.card_biUnion hch_disj, hch_union]
    have hv_in : v ∈ sub v := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlast_mem v⟩
    have := Finset.card_erase_add_one hv_in
    omega
  obtain ⟨I, hI, hW₁, hW₂⟩ := greedy_subfamily_card_between hk hch_disj hch_le hch_sum
  let W := I.biUnion sub
  let NW := {y ∈ Finset.univ \ W | ∃ x ∈ W, G.Adj x y}
  have ht_NW : t ≤ #NW := hN W hW₁ hW₂
  have hNW_sub_anc : NW ⊆ (anc v).toFinset := by
    intro y hy
    simp only [NW, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hy
    obtain ⟨hyW, x, hxW, hxy⟩ := hy
    obtain ⟨c, hcI, hxc⟩ := Finset.mem_biUnion.mp hxW
    have hcp : anc v ++ [c] <+: anc x :=
      (Finset.mem_filter.mp (hI hcI)).2 ▸ hpref x c (Finset.mem_filter.mp hxc).2
    rcases hedge x y hxy with hy_in_x | hx_in_y
    · have hyp : anc y <+: anc x := hpref x y hy_in_x
      by_cases hlen : (anc v ++ [c]).length ≤ (anc y).length
      · have hsub_pref := List.prefix_of_prefix_length_le hcp hyp hlen
        exact (hyW (Finset.mem_biUnion.mpr ⟨c, hcI, Finset.mem_filter.mpr ⟨Finset.mem_univ y,
          hsub_pref.subset (by simp)⟩⟩)).elim
      · have hlen' : (anc y).length ≤ (anc v).length := by simp at hlen; omega
        have hyp_v :=
          List.prefix_of_prefix_length_le hyp ((List.prefix_append (anc v) [c]).trans hcp) hlen'
        exact List.mem_toFinset.mpr (hyp_v.subset (hlast_mem y))
    · exact (hyW (Finset.mem_biUnion.mpr ⟨c, hcI, Finset.mem_filter.mpr ⟨Finset.mem_univ y,
        (hcp.trans (hpref y x hx_in_y)).subset (by simp)⟩⟩)).elim
  have hlen_anc_v : t ≤ (anc v).length :=
    ht_NW.trans ((Finset.card_le_card hNW_sub_anc).trans (List.toFinset_card_le (anc v)))
  let k_cut := (anc v).length - (t - 1)
  have hex_early : ∃ y ∈ NW, y ∈ (anc v).take k_cut := by
    by_contra hno_early
    push Not at hno_early
    have hNW_drop : NW ⊆ ((anc v).drop k_cut).toFinset := by
      intro y hy
      have hy_anc : y ∈ anc v := List.mem_toFinset.mp (hNW_sub_anc hy)
      rw [← List.take_append_drop k_cut (anc v), List.mem_append] at hy_anc
      exact hy_anc.elim (fun h ↦ (hno_early y hy h).elim) List.mem_toFinset.mpr
    have hcard_le : #NW ≤ t - 1 := by
      calc #NW ≤ #((anc v).drop k_cut).toFinset := Finset.card_le_card hNW_drop
        _ ≤ ((anc v).drop k_cut).length := List.toFinset_card_le _
        _ = (anc v).length - k_cut := List.length_drop
        _ = t - 1 := by omega
    omega
  obtain ⟨y, hyNW, hy_take⟩ := hex_early
  simp only [NW, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hyNW
  obtain ⟨_, x, hxW, hxy⟩ := hyNW
  obtain ⟨c, hcI, hxc⟩ := Finset.mem_biUnion.mp hxW
  have hcp : anc v ++ [c] <+: anc x :=
    (Finset.mem_filter.mp (hI hcI)).2 ▸ hpref x c (Finset.mem_filter.mp hxc).2
  exact cycle_of_dfs_back_edge hlast hnd hch ht hlen_anc_v hcp hy_take hxy

/-- Krivelevich's local-expansion cycle theorem: if $k > 0$ and $t \ge 2$ are integers and $G$ is
a graph on strictly more than $k$ vertices in which every vertex subset $W$ with
$k / 2 \le |W| \le k$ has at least $t$ external neighbors in $V \setminus W$, then $G$ contains a
cycle of length at least $t + 1$. -/
theorem exists_cycle_length_ge_of_neighborhood_expansion {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k t : ℕ} (hk : 0 < k) (ht : 2 ≤ t) (hn : k < Fintype.card V)
    (hN : ∀ W : Finset V, (k : ℝ) / 2 ≤ (#W : ℝ) → #W ≤ k →
      t ≤ {v : V | v ∉ W ∧ ∃ u ∈ W, G.Adj u v}.ncard) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ t + 1 ≤ p.length := by
  classical
  refine exists_cycle_length_ge_of_finset_expansion G hk ht hn fun W hW₁ hW₂ ↦ ?_
  have h := hN W hW₁ hW₂
  have hset : {v : V | v ∉ W ∧ ∃ u ∈ W, G.Adj u v} =
      ↑({v ∈ Finset.univ \ W | ∃ u ∈ W, G.Adj u v} : Finset V) := by ext v; simp
  rwa [hset, Set.ncard_coe_finset] at h

end DFS

/-! ### Part 2: $\beta$-Graphs and Induced-Subgraph Cycles -/

/-- An $n$-vertex simple graph $G$ is a $\beta$-graph if every pair of disjoint vertex subsets
$A, B$ each of cardinality strictly exceeding $\beta n$ is joined by at least one edge of $G$. -/
def IsBetaGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (β : ℝ) : Prop :=
  ∀ A B : Finset V, Disjoint A B → β * (Fintype.card V : ℝ) < (#A : ℝ) →
    β * (Fintype.card V : ℝ) < (#B : ℝ) → ∃ u ∈ A, ∃ v ∈ B, G.Adj u v

lemma isBetaGraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) (β : ℝ) :
    IsBetaGraph G β = ∀ A B : Finset V, Disjoint A B → β * (Fintype.card V : ℝ) < (#A : ℝ) →
      β * (Fintype.card V : ℝ) < (#B : ℝ) → ∃ u ∈ A, ∃ v ∈ B, G.Adj u v := by rfl

@[grind =]
lemma isBetaGraph_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {β : ℝ} :
    IsBetaGraph G β ↔ ∀ A B : Finset V, Disjoint A B → β * (Fintype.card V : ℝ) < (#A : ℝ) →
      β * (Fintype.card V : ℝ) < (#B : ℝ) → ∃ u ∈ A, ∃ v ∈ B, G.Adj u v := by rfl

/-- Increasing $\beta$ preserves the $\beta$-graph property. -/
lemma IsBetaGraph.mono {V : Type*} [Fintype V] {G : SimpleGraph V} {β₁ β₂ : ℝ}
    (hG : IsBetaGraph G β₁) (hβ : β₁ ≤ β₂) : IsBetaGraph G β₂ := fun A B hAB hA hB ↦
  have hle := mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (Fintype.card V))
  hG A B hAB (lt_of_le_of_lt hle hA) (lt_of_le_of_lt hle hB)

/-- Adding edges preserves the $\beta$-graph property. -/
lemma IsBetaGraph.mono_graph {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V} {β : ℝ}
    (hG : IsBetaGraph G₁ β) (hle : G₁ ≤ G₂) : IsBetaGraph G₂ β := fun A B hAB hA hB ↦
  let ⟨u, hu, v, hv, hadj⟩ := hG A B hAB hA hB; ⟨u, hu, v, hv, hle hadj⟩

/-- The complete graph is a $\beta$-graph for every nonnegative $\beta$. -/
@[simp]
lemma isBetaGraph_top_of_nonneg {V : Type*} [Fintype V] {β : ℝ} (hβ : 0 ≤ β) :
    IsBetaGraph (⊤ : SimpleGraph V) β := by
  intro A B hAB hA hB
  have h0 : (0 : ℝ) ≤ β * (Fintype.card V : ℝ) := mul_nonneg hβ (Nat.cast_nonneg _)
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by exact_mod_cast lt_of_le_of_lt h0 hA)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by exact_mod_cast lt_of_le_of_lt h0 hB)
  exact ⟨u, hu, v, hv, fun huv ↦ Finset.disjoint_left.mp hAB hu (huv ▸ hv)⟩

/-- Any graph satisfying an expander-mixing discrepancy bound with parameter $\lambda \le \beta^2 d$
(where $d > 0$ and $0 < \beta \le 1$) is a $\beta$-graph. -/
theorem isBetaGraph_of_expander_mixing {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d lam β : ℝ}
    (hd : 0 < d) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hlam : lam ≤ β ^ 2 * d)
    (hmix : ∀ A B : Finset V, Disjoint A B →
      |((#{p ∈ A ×ˢ B | G.Adj p.1 p.2} : ℕ) : ℝ) -
          d / (Fintype.card V : ℝ) * (#A : ℝ) * (#B : ℝ)| ≤
        lam * Real.sqrt ((#A : ℝ) * (#B : ℝ) *
          (1 - (#A : ℝ) / (Fintype.card V : ℝ)) * (1 - (#B : ℝ) / (Fintype.card V : ℝ)))) :
    IsBetaGraph G β := by
  intro A B hAB hA hB
  by_contra hno
  push Not at hno
  have hempty : #{p ∈ A ×ˢ B | G.Adj p.1 p.2} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp; rw [Finset.mem_product] at hp; exact hno p.1 hp.1 p.2 hp.2
  have hn_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hA_pos : (0 : ℝ) < (#A : ℝ) := lt_of_le_of_lt (mul_nonneg hβ₀.le hn_nn) hA
  have hB_pos : (0 : ℝ) < (#B : ℝ) := lt_of_le_of_lt (mul_nonneg hβ₀.le hn_nn) hB
  have hA_le_n : (#A : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ A
  have hB_le_n : (#B : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ B
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := lt_of_lt_of_le hA_pos hA_le_n
  have h1A_nn : 0 ≤ 1 - (#A : ℝ) / (Fintype.card V : ℝ) :=
    sub_nonneg.mpr ((div_le_one hn_pos).mpr hA_le_n)
  have h1B_nn : 0 ≤ 1 - (#B : ℝ) / (Fintype.card V : ℝ) :=
    sub_nonneg.mpr ((div_le_one hn_pos).mpr hB_le_n)
  have h1A_le : 1 - (#A : ℝ) / (Fintype.card V : ℝ) ≤ 1 :=
    sub_le_self 1 (div_nonneg hA_pos.le hn_pos.le)
  have h1B_le : 1 - (#B : ℝ) / (Fintype.card V : ℝ) ≤ 1 :=
    sub_le_self 1 (div_nonneg hB_pos.le hn_pos.le)
  have hprod_le : (#A : ℝ) * (#B : ℝ) *
      (1 - (#A : ℝ) / (Fintype.card V : ℝ)) * (1 - (#B : ℝ) / (Fintype.card V : ℝ)) ≤
      (#A : ℝ) * (#B : ℝ) := by
    have h1 : (1 - (#A : ℝ) / (Fintype.card V : ℝ)) *
        (1 - (#B : ℝ) / (Fintype.card V : ℝ)) ≤ 1 := by
      simpa using mul_le_mul h1A_le h1B_le h1B_nn zero_le_one
    calc (#A : ℝ) * (#B : ℝ) *
          (1 - (#A : ℝ) / (Fintype.card V : ℝ)) * (1 - (#B : ℝ) / (Fintype.card V : ℝ))
        = ((#A : ℝ) * (#B : ℝ)) *
          ((1 - (#A : ℝ) / (Fintype.card V : ℝ)) * (1 - (#B : ℝ) / (Fintype.card V : ℝ))) := by
            ring
      _ ≤ ((#A : ℝ) * (#B : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_pos hA_pos hB_pos).le
      _ = (#A : ℝ) * (#B : ℝ) := mul_one _
  have hlhs_pos : 0 < d / (Fintype.card V : ℝ) * (#A : ℝ) * (#B : ℝ) :=
    mul_pos (mul_pos (div_pos hd hn_pos) hA_pos) hB_pos
  have hmixAB := hmix A B hAB
  rw [hempty, Nat.cast_zero, zero_sub, abs_neg, abs_of_pos hlhs_pos] at hmixAB
  have hlam_nn : 0 ≤ lam := by
    by_contra hneg
    have hle0 := hmixAB.trans
      (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hneg).le (Real.sqrt_nonneg _))
    linarith
  have hstep1 : d / (Fintype.card V : ℝ) * (#A : ℝ) * (#B : ℝ) ≤
      β ^ 2 * d * Real.sqrt ((#A : ℝ) * (#B : ℝ)) :=
    (hmixAB.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod_le) hlam_nn)).trans
      (mul_le_mul_of_nonneg_right hlam (Real.sqrt_nonneg _))
  have hsqrt_gt : β * (Fintype.card V : ℝ) < Real.sqrt ((#A : ℝ) * (#B : ℝ)) := by
    rw [← Real.sqrt_sq (mul_pos hβ₀ hn_pos).le]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [sq]
    exact mul_lt_mul'' hA hB (mul_pos hβ₀ hn_pos).le (mul_pos hβ₀ hn_pos).le
  have hsqrt_pos : 0 < Real.sqrt ((#A : ℝ) * (#B : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hA_pos hB_pos)
  have hstep2 : d / (Fintype.card V : ℝ) * Real.sqrt ((#A : ℝ) * (#B : ℝ)) ≤ β ^ 2 * d := by
    apply le_of_mul_le_mul_right _ hsqrt_pos
    have hsq := Real.mul_self_sqrt (mul_pos hA_pos hB_pos).le
    calc d / (Fintype.card V : ℝ) * Real.sqrt ((#A : ℝ) * (#B : ℝ)) *
          Real.sqrt ((#A : ℝ) * (#B : ℝ))
        = d / (Fintype.card V : ℝ) * (#A : ℝ) * (#B : ℝ) := by
            linear_combination d / (Fintype.card V : ℝ) * hsq
      _ ≤ β ^ 2 * d * Real.sqrt ((#A : ℝ) * (#B : ℝ)) := hstep1
  have hstep3 : β * d < β ^ 2 * d := by
    calc β * d = d / (Fintype.card V : ℝ) * (β * (Fintype.card V : ℝ)) := by
            field_simp [hn_pos.ne']
      _ < d / (Fintype.card V : ℝ) * Real.sqrt ((#A : ℝ) * (#B : ℝ)) :=
          mul_lt_mul_of_pos_left hsqrt_gt (div_pos hd hn_pos)
      _ ≤ β ^ 2 * d := hstep2
  have hβ_sq_le : β ^ 2 * d ≤ β * d :=
    mul_le_mul_of_nonneg_right (by nlinarith) hd.le
  linarith

private lemma exists_hamiltonian_cycle_top {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) :
    ∃ (v : α) (p : (⊤ : SimpleGraph α).Walk v v),
      p.IsCycle ∧ p.length = Fintype.card α := by
  let m := Fintype.card α - 3
  have hm : m + 3 = Fintype.card α := by omega
  let e : Fin (m + 3) ≃ α := hm ▸ (Fintype.equivFin α).symm
  let hom : SimpleGraph.cycleGraph (m + 3) →g (⊤ : SimpleGraph α) :=
    ⟨e, fun {_ _} h ↦ e.injective.ne h.ne⟩
  refine ⟨e 0, (SimpleGraph.cycleGraph.cycle m).map hom, ?_, ?_⟩
  · exact SimpleGraph.cycleGraph.isCycle_cycle.map e.injective
  · rw [SimpleGraph.Walk.length_map, SimpleGraph.cycleGraph.length_cycle, hm]

private lemma card_extNeighbors_in_subset_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hG : IsBetaGraph G β)
    {W S : Finset V} (hWS : W ⊆ S) (hW : β * (Fintype.card V : ℝ) < (#W : ℝ)) :
    #S - #W - ⌊β * (Fintype.card V : ℝ)⌋₊ ≤ #{v ∈ S \ W | ∃ u ∈ W, G.Adj u v} := by
  let NS : Finset V := {v ∈ S \ W | ∃ u ∈ W, G.Adj u v}
  let RS : Finset V := {v ∈ S \ W | ¬∃ u ∈ W, G.Adj u v}
  have hpart : NS ∪ RS = S \ W := by
    ext x
    simp only [NS, RS, Finset.mem_union, Finset.mem_filter]
    by_cases h : ∃ u ∈ W, G.Adj u x <;> simp [h]
  have hdisj : Disjoint NS RS := Finset.disjoint_left.mpr fun _ hxN hxR ↦
    (Finset.mem_filter.mp hxR).2 (Finset.mem_filter.mp hxN).2
  have hsum : #NS + #RS = #S - #W := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_sdiff_of_subset hWS]
  have hRS_le : #RS ≤ ⌊β * (Fintype.card V : ℝ)⌋₊ := by
    apply Nat.le_floor
    by_contra hgt
    push Not at hgt
    have hdisj_WR : Disjoint W RS := Finset.disjoint_left.mpr fun _ hxW hxR ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxR).1).2 hxW
    obtain ⟨u, huW, z, hzR, hadj⟩ := hG W RS hdisj_WR hW hgt
    exact (Finset.mem_filter.mp hzR).2 ⟨u, huW, hadj⟩
  change _ ≤ #NS
  omega

/-- In a $\beta$-graph $G$, every vertex subset $U$ of size strictly greater than $\beta |V|$ has
at least $|V| - |U| - \lfloor \beta |V| \rfloor$ external neighbors. -/
lemma IsBetaGraph.ncard_extNeighbors_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} {β : ℝ} (hG : IsBetaGraph G β)
    {U : Finset V} (hU : β * (Fintype.card V : ℝ) < (#U : ℝ)) :
    Fintype.card V - #U - ⌊β * (Fintype.card V : ℝ)⌋₊ ≤
      {v : V | v ∉ U ∧ ∃ u ∈ U, G.Adj u v}.ncard := by
  classical
  have h := card_extNeighbors_in_subset_ge hG (Finset.subset_univ U) hU
  rw [Finset.card_univ] at h
  have hset : {v : V | v ∉ U ∧ ∃ u ∈ U, G.Adj u v} =
      ↑({v ∈ Finset.univ \ U | ∃ u ∈ U, G.Adj u v} : Finset V) := by ext v; simp
  rwa [hset, Set.ncard_coe_finset]

/-- Discrete induced-subgraph cycle bound for $\beta$-graphs: if $G$ is a $\beta$-graph on $n$
vertices and $S \subseteq V$ satisfies $3 \lfloor \beta n \rfloor + 3 \le |S|$, then $G[S]$
contains a simple cycle of length at least $|S| - 3 \lfloor \beta n \rfloor$. -/
theorem IsBetaGraph.exists_cycle_induce_of_three_mul_floor_add_three_le
    {V : Type*} [Fintype V] {G : SimpleGraph V} {β : ℝ}
    (hG : IsBetaGraph G β) {S : Finset V}
    (hS : 3 * ⌊β * (Fintype.card V : ℝ)⌋₊ + 3 ≤ #S) :
    ∃ (v : (S : Set V)) (p : (G.induce (S : Set V)).Walk v v),
      p.IsCycle ∧ #S - 3 * ⌊β * (Fintype.card V : ℝ)⌋₊ ≤ p.length := by
  classical
  let b := ⌊β * (Fintype.card V : ℝ)⌋₊
  have hcard_S : Fintype.card (S : Set V) = #S := Fintype.card_coe S
  rcases Nat.eq_zero_or_pos b with hb0 | hb_pos
  · have hβn_lt : β * (Fintype.card V : ℝ) < 1 :=
      Nat.floor_eq_zero.mp hb0
    have hind_top : G.induce (S : Set V) = ⊤ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
      refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
      obtain ⟨u', hu', v', hv', hadj⟩ := hG {u} {v} (Finset.disjoint_singleton.mpr hne)
        (by simpa using hβn_lt) (by simpa using hβn_lt)
      rw [Finset.mem_singleton] at hu' hv'
      exact hu' ▸ hv' ▸ hadj
    rw [hind_top]
    obtain ⟨v, p, hp_cyc, hp_len⟩ :=
      exists_hamiltonian_cycle_top (α := (S : Set V)) (by omega)
    exact ⟨v, p, hp_cyc, by omega⟩
  · let k := 2 * b + 1
    let t := #S - 3 * b - 1
    have hk : 0 < k := by omega
    have ht : 2 ≤ t := by omega
    have hn : k < Fintype.card (S : Set V) := by omega
    obtain ⟨v, p, hp_cyc, hp_len⟩ :=
      exists_cycle_length_ge_of_finset_expansion (G.induce (S : Set V)) hk ht hn
        (fun W' hW'₁ hW'₂ ↦ by
          let W : Finset V := W'.map (Function.Embedding.subtype _)
          have hW_card : #W = #W' := Finset.card_map _
          have hWS : W ⊆ S := fun x hx ↦ by
            obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.2
          have hW_ge : b + 1 ≤ #W := by
            rw [hW_card]
            have : (2 * (b : ℝ) + 1) ≤ 2 * (#W' : ℝ) := by
              have : (k : ℝ) / 2 ≤ (#W' : ℝ) := hW'₁
              have hk_eq : (k : ℝ) = 2 * (b : ℝ) + 1 := by push_cast [k]; ring
              linarith
            have : 2 * b + 1 ≤ 2 * #W' := by exact_mod_cast this
            omega
          have hW_gt : β * (Fintype.card V : ℝ) < (#W : ℝ) :=
            (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hW_ge)
          have hNS := card_extNeighbors_in_subset_ge hG hWS hW_gt
          have hbij : #{y ∈ Finset.univ \ W' | ∃ x ∈ W', (G.induce (S : Set V)).Adj x y} =
              #{z ∈ S \ W | ∃ u ∈ W, G.Adj u z} := by
            apply Finset.card_bij (fun y _ ↦ y.1)
            · intro y hy
              simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
                SimpleGraph.induce_adj] at hy
              refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨y.2, fun hyW ↦ ?_⟩, ?_⟩
              · obtain ⟨y', hy'W, hy'eq⟩ := Finset.mem_map.mp hyW
                exact hy.1 (Subtype.ext hy'eq ▸ hy'W)
              · obtain ⟨x, hxW', hadj⟩ := hy.2
                exact ⟨x.1, Finset.mem_map.mpr ⟨x, hxW', rfl⟩, hadj⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro z hz
              simp only [Finset.mem_filter, Finset.mem_sdiff] at hz
              refine ⟨⟨z, hz.1.1⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
                SimpleGraph.induce_adj]
              refine ⟨fun hzW' ↦ hz.1.2 (Finset.mem_map.mpr ⟨⟨z, hz.1.1⟩, hzW', rfl⟩), ?_⟩
              obtain ⟨u, huW, hadj⟩ := hz.2
              obtain ⟨x, hxW', rfl⟩ := Finset.mem_map.mp huW
              exact ⟨x, hxW', hadj⟩
          rw [hbij]
          have hW_le_k : #W ≤ k := hW_card ▸ hW'₂
          change t ≤ _
          change #S - #W - b ≤ _ at hNS
          omega)
    exact ⟨v, p, hp_cyc, by change #S - 3 * b ≤ _; omega⟩

/-- Repaired induced-subgraph cycle lemma for $\beta$-graphs: if $\beta \ge 0$, $G$ is an $n$-vertex
$\beta$-graph, $|S| \ge c n$, and $(c - 3\beta) n \ge 3$, then the induced subgraph $G[S]$ contains
a simple cycle of length at least $(c - 3\beta) n$. -/
theorem exists_cycle_in_betaGraph_induce {V : Type*} [Fintype V] (G : SimpleGraph V)
    {β c : ℝ} (hβ : 0 ≤ β) (hG : IsBetaGraph G β) {S : Finset V}
    (hS : c * (Fintype.card V : ℝ) ≤ (#S : ℝ))
    (hthresh : 3 ≤ (c - 3 * β) * (Fintype.card V : ℝ)) :
    ∃ (v : (S : Set V)) (p : (G.induce (S : Set V)).Walk v v),
      p.IsCycle ∧ (c - 3 * β) * (Fintype.card V : ℝ) ≤ (p.length : ℝ) := by
  let b := ⌊β * (Fintype.card V : ℝ)⌋₊
  have hb_le : (b : ℝ) ≤ β * (Fintype.card V : ℝ) :=
    Nat.floor_le (mul_nonneg hβ (Nat.cast_nonneg _))
  have hS_nat : 3 * b + 3 ≤ #S := by
    exact_mod_cast (by linarith : 3 * (b : ℝ) + 3 ≤ (#S : ℝ))
  obtain ⟨v, p, hp_cyc, hp_len⟩ :=
    hG.exists_cycle_induce_of_three_mul_floor_add_three_le hS_nat
  refine ⟨v, p, hp_cyc, ?_⟩
  have h3b_le : 3 * b ≤ #S := by omega
  have hsub : (#S : ℝ) - 3 * (b : ℝ) ≤ (p.length : ℝ) := by
    calc (#S : ℝ) - 3 * (b : ℝ)
        = ((#S - 3 * b : ℕ) : ℝ) := by simp [Nat.cast_sub h3b_le]
      _ ≤ (p.length : ℝ) := by exact_mod_cast hp_len
  linarith

/-! ### Part 3: Hamiltonian Subsets and Exponential Lower Bounds in $\beta$-Graphs -/

private lemma card_supersets_of_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset V} {m : ℕ} (hAm : #A ≤ m) :
    #{S ∈ Finset.powersetCard m (Finset.univ : Finset V) | A ⊆ S} =
      (Fintype.card V - #A).choose (m - #A) := by
  have hbij : #{S ∈ Finset.powersetCard m (Finset.univ : Finset V) | A ⊆ S} =
      #(Finset.powersetCard (m - #A) (Finset.univ \ A)) := by
    apply Finset.card_bij (fun S _ ↦ S \ A)
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
      exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) Finset.Subset.rfl,
        by rw [Finset.card_sdiff_of_subset hS.2, hS.1]⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₁).2,
        ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₂).2, heq]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hdisj : Disjoint A T :=
        Finset.disjoint_left.mpr fun x hxA hxT ↦ (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxA
      refine ⟨A ∪ T, ?_, Finset.union_sdiff_cancel_left hdisj⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      rw [Finset.card_union_of_disjoint hdisj, hT.2, Nat.add_sub_of_le hAm]
      exact ⟨rfl, Finset.subset_union_left⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
    Finset.card_univ]

private lemma choose_add_right_mono (q : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    (q + r₁).choose r₁ ≤ (q + r₂).choose r₂ := by
  rw [← Nat.choose_symm_add, ← Nat.choose_symm_add]
  exact Nat.choose_le_choose q (Nat.add_le_add_left hr q)

private lemma two_pow_mul_choose_le {a : ℕ} :
    ∀ {b d : ℕ}, b + d ≤ a → 2 ^ d * (a + b).choose b ≤ (a + b + d).choose (b + d)
  | _, 0, _ => by simp
  | b, d + 1, hle => by
      have hd : b + d ≤ a := by omega
      have ih := two_pow_mul_choose_le hd
      have hstep : 2 * (a + b + d).choose (b + d) ≤ (a + b + d + 1).choose (b + d + 1) := by
        have hident := Nat.add_one_mul_choose_eq (a + b + d) (b + d)
        have h2 : 2 * (b + d + 1) ≤ a + b + d + 1 := by omega
        have hmul : 2 * (a + b + d).choose (b + d) * (b + d + 1) ≤
            (a + b + d + 1).choose (b + d + 1) * (b + d + 1) := by
          calc 2 * (a + b + d).choose (b + d) * (b + d + 1)
              = (a + b + d).choose (b + d) * (2 * (b + d + 1)) := by ring
            _ ≤ (a + b + d).choose (b + d) * (a + b + d + 1) := Nat.mul_le_mul_left _ h2
            _ = (a + b + d + 1).choose (b + d + 1) * (b + d + 1) := by linarith
        exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos _)
      calc 2 ^ (d + 1) * (a + b).choose b
          = 2 * (2 ^ d * (a + b).choose b) := by ring
        _ ≤ 2 * (a + b + d).choose (b + d) := Nat.mul_le_mul_left 2 ih
        _ ≤ (a + b + (d + 1)).choose (b + (d + 1)) := by simpa [Nat.add_assoc] using hstep

private lemma six_le_and_beta_lt_of_thresh {n : ℕ} {β : ℝ}
    (hβ : 0 ≤ β) (hthresh : 3 ≤ (1 / 2 - 3 * β) * (n : ℝ)) :
    6 ≤ n ∧ β < 1 / 6 := by
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hβn_nn : 0 ≤ 3 * β * (n : ℝ) := by positivity
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by linarith
  have hpos : 0 < 1 / 2 - 3 * β := by
    by_contra hnp
    have : (1 / 2 - 3 * β) * (n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hnp) hn_nn
    linarith
  exact ⟨by exact_mod_cast hn6, by linarith⟩

/-- Binomial-ratio lower bound on the number $h(G)$ of Hamiltonian subsets of an $n$-vertex
$\beta$-graph: when $\beta \ge 0$ and $(1/2 - 3\beta) n \ge 3$, $h(G)$ is at least
$\binom{n}{\lfloor n / 2 \rfloor} /
\binom{\lfloor (1/2 + 3\beta) n \rfloor}{\lfloor 3\beta n \rfloor}$. -/
theorem betaGraph_choose_ratio_le_hamiltonianSubsetCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) {β : ℝ} (hβ : 0 ≤ β) (hG : IsBetaGraph G β)
    (hthresh : 3 ≤ (1 / 2 - 3 * β) * (Fintype.card V : ℝ)) :
    ((Fintype.card V).choose (Fintype.card V / 2) : ℝ) /
      (((⌊(1 / 2 + 3 * β) * (Fintype.card V : ℝ)⌋₊).choose
        ⌊3 * β * (Fintype.card V : ℝ)⌋₊ : ℕ) : ℝ) ≤
      (hamiltonianSubsetCount G : ℝ) := by
  classical
  let n := Fintype.card V
  let m := (n + 1) / 2
  let b := ⌊β * (n : ℝ)⌋₊
  let top := ⌊(1 / 2 + 3 * β) * (n : ℝ)⌋₊
  let bot := ⌊3 * β * (n : ℝ)⌋₊
  obtain ⟨hn6, _⟩ := six_le_and_beta_lt_of_thresh hβ hthresh
  have hb_le : (b : ℝ) ≤ β * (n : ℝ) := Nat.floor_le (mul_nonneg hβ (Nat.cast_nonneg _))
  have hm_ge_half : (n : ℝ) / 2 ≤ (m : ℝ) := by
    have : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * m)
    linarith
  have hm_thresh : 3 * b + 3 ≤ m := by
    exact_mod_cast (by linarith : 3 * (b : ℝ) + 3 ≤ (m : ℝ))
  let M : Finset (Finset V) := Finset.powersetCard m Finset.univ
  let H : Finset (Finset V) := {A ∈ hamiltonianSubsets G | m - 3 * b ≤ #A ∧ #A ≤ m}
  have hcover : M ⊆ H.biUnion (fun A ↦ {S ∈ M | A ⊆ S}) := by
    intro S hS
    have hS_card : #S = m := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨v, p, hp_cyc, hp_len⟩ :=
      hG.exists_cycle_induce_of_three_mul_floor_add_three_le (hS_card ▸ hm_thresh)
    let hom : G.induce (S : Set V) →g G := ⟨Subtype.val, fun h ↦ h⟩
    let q : G.Walk v.1 v.1 := p.map hom
    have hq_cyc : q.IsCycle := hp_cyc.map Subtype.val_injective
    let A := q.support.toFinset
    have hAS : A ⊆ S := by
      intro x hx
      simp only [A, q, SimpleGraph.Walk.support_map, List.mem_toFinset, List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx; exact y.2
    have htail_nodup : q.support.tail.Nodup := by
      rw [← SimpleGraph.Walk.support_tail_of_not_nil q hq_cyc.not_nil]
      exact hq_cyc.isPath_tail.support_nodup
    have htoFinset : q.support.toFinset = q.support.tail.toFinset := by
      ext z
      simp only [List.mem_toFinset]
      rw [← SimpleGraph.Walk.cons_support_tail hq_cyc.not_nil, List.mem_cons]
      refine ⟨?_, Or.inr⟩
      rintro (rfl | hz)
      · exact q.tail.end_mem_support
      · exact hz
    have hA_card : #A = p.length := by
      calc #A = #q.support.tail.toFinset := congrArg Finset.card htoFinset
        _ = q.support.tail.length := List.toFinset_card_of_nodup htail_nodup
        _ = q.tail.length + 1 := by
            rw [← SimpleGraph.Walk.support_tail_of_not_nil q hq_cyc.not_nil,
              SimpleGraph.Walk.length_support]
        _ = q.length := SimpleGraph.Walk.length_tail_add_one hq_cyc.not_nil
        _ = p.length := SimpleGraph.Walk.length_map _ _
    have hA_mem : A ∈ H := by
      refine Finset.mem_filter.mpr ⟨?_, ?_, (Finset.card_le_card hAS).trans_eq hS_card⟩
      · refine mem_hamiltonianSubsets_iff.mpr ⟨v.1, q, hq_cyc, fun z ↦ ?_⟩
        rw [← List.mem_toFinset, ← htoFinset]
      · change #S - 3 * b ≤ p.length at hp_len
        omega
    exact Finset.mem_biUnion.mpr ⟨A, hA_mem, Finset.mem_filter.mpr ⟨hS, hAS⟩⟩
  have hfiber_le : ∀ A ∈ H, #{S ∈ M | A ⊆ S} ≤ top.choose bot := by
    intro A hA
    obtain ⟨_, hA_lo, hA_hi⟩ := Finset.mem_filter.mp hA
    rw [card_supersets_of_card_eq hA_hi]
    have hdiff_eq : n - #A = n / 2 + (m - #A) := by omega
    rw [hdiff_eq]
    have hd_le_bot : m - #A ≤ bot := by
      have hd_le_3b : m - #A ≤ 3 * b := by omega
      refine hd_le_3b.trans (Nat.le_floor ?_)
      calc ((3 * b : ℕ) : ℝ) = 3 * (b : ℝ) := by push_cast; ring
        _ ≤ 3 * β * (n : ℝ) := by linarith
    have htop_ge : n / 2 + bot ≤ top := by
      apply Nat.le_floor
      have hnhalf : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        have : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
        linarith
      have hbot_le : (bot : ℝ) ≤ 3 * β * (n : ℝ) := Nat.floor_le (by positivity)
      push_cast; linarith
    exact (choose_add_right_mono (n / 2) hd_le_bot).trans (Nat.choose_le_choose bot htop_ge)
  have hM_le : #M ≤ #H * top.choose bot := by
    calc #M ≤ #(H.biUnion (fun A ↦ {S ∈ M | A ⊆ S})) := Finset.card_le_card hcover
      _ ≤ ∑ A ∈ H, #{S ∈ M | A ⊆ S} := Finset.card_biUnion_le
      _ ≤ ∑ _A ∈ H, top.choose bot := Finset.sum_le_sum hfiber_le
      _ = #H * top.choose bot := by simp
  have hM_card : #M = n.choose (n / 2) := by
    rw [Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_symm_of_eq_add (by omega : n = m + n / 2)
  have hden_pos : (0 : ℝ) < (top.choose bot : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.floor_mono (by linarith))
  rw [div_le_iff₀ hden_pos, hamiltonianSubsetCount_def]
  have hnat : n.choose (n / 2) ≤ #(hamiltonianSubsets G) * top.choose bot :=
    hM_card.symm.trans_le (hM_le.trans (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)))
  exact_mod_cast hnat

/-- For all integers $n \ge 2$ and real parameters $0 \le \beta \le 1 / 6$, the binomial ratio
$\binom{n}{\lfloor n / 2 \rfloor} /
\binom{\lfloor (1/2 + 3\beta) n \rfloor}{\lfloor 3\beta n \rfloor}$ is at least
$2^{(1/2 - 3\beta) n}$. -/
theorem two_rpow_le_betaGraph_choose_ratio {n : ℕ} {β : ℝ}
    (hn : 2 ≤ n) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1 / 6) :
    (2 : ℝ) ^ ((1 / 2 - 3 * β) * (n : ℝ)) ≤
      (n.choose (n / 2) : ℝ) /
        (((⌊(1 / 2 + 3 * β) * (n : ℝ)⌋₊).choose ⌊3 * β * (n : ℝ)⌋₊ : ℕ) : ℝ) := by
  let x : ℝ := 3 * β * (n : ℝ)
  let top := ⌊(1 / 2 + 3 * β) * (n : ℝ)⌋₊
  let bot := ⌊x⌋₊
  have hx_nn : 0 ≤ x := by positivity
  have hx_le : x ≤ (n : ℝ) / 2 := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    dsimp [x]; nlinarith
  have hden_pos : (0 : ℝ) < ((top.choose bot : ℕ) : ℝ) :=
    by exact_mod_cast Nat.choose_pos (Nat.floor_mono (by dsimp [x]; linarith))
  rw [le_div_iff₀ hden_pos]
  have hexp_eq : (1 / 2 - 3 * β) * (n : ℝ) = (n : ℝ) / 2 - x := by dsimp [x]; ring
  rw [hexp_eq]
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · have h2q : ((2 * q : ℕ) : ℝ) / 2 = (q : ℝ) := by push_cast; ring
    have hbot_le_q : bot ≤ q :=
      Nat.lt_succ_iff.mp ((Nat.floor_lt hx_nn).mpr (by push_cast; linarith))
    have htop_eq : top = q + bot := by
      have harg : (1 / 2 + 3 * β) * ((2 * q : ℕ) : ℝ) = x + (q : ℝ) := by
        dsimp [x]; push_cast; ring
      dsimp [top, bot]; rw [harg, Nat.floor_add_natCast hx_nn q, add_comm]
    have hcomb_nat : 2 ^ (q - bot) * top.choose bot ≤ (2 * q).choose ((2 * q) / 2) := by
      have hdiv : (2 * q) / 2 = q := by omega
      rw [hdiv, htop_eq]
      have h := two_pow_mul_choose_le (a := q) (b := bot) (d := q - bot) (by omega)
      have h1 : q + bot + (q - bot) = 2 * q := by omega
      have h2 : bot + (q - bot) = q := by omega
      rwa [h1, h2] at h
    have hrpow_le : (2 : ℝ) ^ (((2 * q : ℕ) : ℝ) / 2 - x) ≤ ((2 ^ (q - bot) : ℕ) : ℝ) := by
      rw [h2q, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [Nat.cast_sub hbot_le_q]; linarith [Nat.floor_le hx_nn]
    exact (mul_le_mul_of_nonneg_right hrpow_le (Nat.cast_nonneg _)).trans
      (by exact_mod_cast hcomb_nat)
  · have hq_pos : 1 ≤ q := by omega
    have h2q1 : ((2 * q + 1 : ℕ) : ℝ) / 2 = (q : ℝ) + 1 / 2 := by push_cast; ring
    have hdiv : (2 * q + 1) / 2 = q := by omega
    have hbot_le_q : bot ≤ q :=
      Nat.lt_succ_iff.mp ((Nat.floor_lt hx_nn).mpr (by push_cast; linarith))
    have harg : (1 / 2 + 3 * β) * ((2 * q + 1 : ℕ) : ℝ) = (x + 1 / 2) + (q : ℝ) := by
      dsimp [x]; push_cast; ring
    by_cases hfrac : x < (bot : ℝ) + 1 / 2
    · have hfloor_x_half : ⌊x + 1 / 2⌋₊ = bot :=
        le_antisymm
          (Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr (by push_cast; linarith)))
          (Nat.le_floor (by linarith [Nat.floor_le hx_nn]))
      have htop_eq : top = q + bot := by
        dsimp [top]; rw [harg, Nat.floor_add_natCast (by positivity) q, hfloor_x_half, add_comm]
      have hcomb_even : 2 ^ (q - bot) * top.choose bot ≤ (2 * q).choose q := by
        rw [htop_eq]
        have h := two_pow_mul_choose_le (a := q) (b := bot) (d := q - bot) (by omega)
        have h1 : q + bot + (q - bot) = 2 * q := by omega
        have h2 : bot + (q - bot) = q := by omega
        rwa [h1, h2] at h
      have hchoose_odd : ((2 * q + 1).choose q : ℝ) =
          (2 * (q : ℝ) + 1) / ((q : ℝ) + 1) * ((2 * q).choose q : ℝ) := by
        have hnat : (2 * q + 1).choose q * (q + 1) = (2 * q + 1) * (2 * q).choose q := by
          rw [Nat.choose_symm_of_eq_add (by omega : 2 * q + 1 = q + (q + 1))]
          have h1 := Nat.add_one_mul_choose_eq (2 * q) q
          linarith
        have hreal : ((2 * q + 1).choose q : ℝ) * ((q : ℝ) + 1) =
            (2 * (q : ℝ) + 1) * ((2 * q).choose q : ℝ) := by exact_mod_cast hnat
        have hq1_ne : ((q : ℝ) + 1) ≠ 0 := by positivity
        rw [div_mul_eq_mul_div, eq_div_iff hq1_ne, hreal]
      have hsqrt2_le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 * (q : ℝ) + 1) / ((q : ℝ) + 1) := by
        have hq1_pos : 0 < (q : ℝ) + 1 := by positivity
        refine le_of_sq_le_sq ?_ (by positivity)
        have h2sq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [h2sq, div_pow, le_div_iff₀ (sq_pos_of_pos hq1_pos)]
        have hq_real : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
        nlinarith
      have hrpow_le : (2 : ℝ) ^ (((2 * q + 1 : ℕ) : ℝ) / 2 - x) ≤
          (2 : ℝ) ^ (1 / 2 : ℝ) * ((2 ^ (q - bot) : ℕ) : ℝ) := by
        rw [h2q1, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          ← Real.rpow_add (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [Nat.cast_sub hbot_le_q]; linarith [Nat.floor_le hx_nn]
      rw [hdiv]
      calc (2 : ℝ) ^ (((2 * q + 1 : ℕ) : ℝ) / 2 - x) * ((top.choose bot : ℕ) : ℝ)
          ≤ ((2 : ℝ) ^ (1 / 2 : ℝ) * ((2 ^ (q - bot) : ℕ) : ℝ)) *
              ((top.choose bot : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hrpow_le (Nat.cast_nonneg _)
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (((2 ^ (q - bot) * top.choose bot : ℕ) : ℝ)) := by
            push_cast; ring
        _ ≤ ((2 * (q : ℝ) + 1) / ((q : ℝ) + 1)) * ((2 * q).choose q : ℝ) :=
            mul_le_mul hsqrt2_le (by exact_mod_cast hcomb_even) (Nat.cast_nonneg _)
              (by positivity)
        _ = ((2 * q + 1).choose q : ℝ) := hchoose_odd.symm
    · have hfrac_ge : (bot : ℝ) + 1 / 2 ≤ x := le_of_not_gt hfrac
      have hfloor_x_half : ⌊x + 1 / 2⌋₊ = bot + 1 :=
        le_antisymm
          (Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr
            (by push_cast; linarith [Nat.lt_floor_add_one x])))
          (Nat.le_floor (by push_cast; linarith))
      have htop_eq : top = (q + 1) + bot := by
        dsimp [top]; rw [harg, Nat.floor_add_natCast (by positivity) q, hfloor_x_half]; omega
      have hcomb_odd : 2 ^ (q - bot) * top.choose bot ≤ (2 * q + 1).choose q := by
        rw [htop_eq, Nat.choose_symm_of_eq_add (by omega : 2 * q + 1 = q + (q + 1))]
        have h := two_pow_mul_choose_le (a := q + 1) (b := bot) (d := q - bot) (by omega)
        have h1 : q + 1 + bot + (q - bot) = 2 * q + 1 := by omega
        have h2 : bot + (q - bot) = q := by omega
        rw [h1, h2] at h
        rwa [Nat.choose_symm_of_eq_add (by omega : 2 * q + 1 = (q + 1) + q)]
      have hrpow_le : (2 : ℝ) ^ (((2 * q + 1 : ℕ) : ℝ) / 2 - x) ≤ ((2 ^ (q - bot) : ℕ) : ℝ) := by
        rw [h2q1, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [Nat.cast_sub hbot_le_q]; linarith
      rw [hdiv]
      exact (mul_le_mul_of_nonneg_right hrpow_le (Nat.cast_nonneg _)).trans
        (by exact_mod_cast hcomb_odd)

/-- Exponential lower bound on the number $h(G)$ of Hamiltonian subsets of an $n$-vertex
$\beta$-graph: when $\beta \ge 0$ and $(1/2 - 3\beta) n \ge 3$, $h(G)$ is at least
$2^{(1/2 - 3\beta) n}$. -/
theorem two_rpow_le_hamiltonianSubsetCount_of_isBetaGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) {β : ℝ} (hβ : 0 ≤ β) (hG : IsBetaGraph G β)
    (hthresh : 3 ≤ (1 / 2 - 3 * β) * (Fintype.card V : ℝ)) :
    (2 : ℝ) ^ ((1 / 2 - 3 * β) * (Fintype.card V : ℝ)) ≤ (hamiltonianSubsetCount G : ℝ) := by
  obtain ⟨hn6, hβlt⟩ := six_le_and_beta_lt_of_thresh hβ hthresh
  exact (two_rpow_le_betaGraph_choose_ratio (by omega) hβ hβlt.le).trans
    (betaGraph_choose_ratio_le_hamiltonianSubsetCount G hβ hG hthresh)

/-! ### Part 4: Non-Vacuity Benchmark and Threshold Counterexamples -/

/-- For every $m \ge 1$, the cocktail-party graph `SimpleGraph.cocktailPartyGraph m` on `2m`
vertices (`Fin m × Bool`) is a $(1 / (2m))$-graph. -/
theorem isBetaGraph_cocktailPartyGraph {m : ℕ} (hm : 1 ≤ m) :
    IsBetaGraph (SimpleGraph.cocktailPartyGraph m) (1 / (2 * (m : ℝ))) := by
  intro A B hAB hA hB
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcard : (Fintype.card (Fin m × Bool) : ℝ) = 2 * (m : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hprod : 1 / (2 * (m : ℝ)) * (Fintype.card (Fin m × Bool) : ℝ) = 1 := by
    rw [hcard]; field_simp [hm_pos.ne']
  have hA_ge : 2 ≤ #A := by have : (1 : ℝ) < (#A : ℝ) := hprod ▸ hA; exact_mod_cast this
  have hB_ge : 2 ≤ #B := by have : (1 : ℝ) < (#B : ℝ) := hprod ▸ hB; exact_mod_cast this
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #A)
  by_contra hno
  push Not at hno
  have hB_sub : B ⊆ {(u.1, !u.2)} := fun v hv ↦ by
    have hfst : v.1 = u.1 := by_contra fun hne ↦
      hno u hu v hv (SimpleGraph.cocktailPartyGraph_adj.mpr (Ne.symm hne))
    have huv : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hAB hu (heq ▸ hv)
    refine Finset.mem_singleton.mpr (Prod.ext hfst ?_)
    rcases u with ⟨i, b₁⟩; rcases v with ⟨j, b₂⟩
    dsimp at hfst; subst hfst
    cases b₁ <;> cases b₂ <;> simp_all
  have hle : #B ≤ 1 := (Finset.card_le_card hB_sub).trans_eq (Finset.card_singleton _)
  omega

/-- The non-complete $10$-regular cocktail-party graph `SimpleGraph.cocktailPartyGraph 6` on
`Fin 6 × Bool` ($12$ vertices) is a $(1 / 12)$-graph satisfying $3 \le (1/2 - 3\beta) n$, providing
a concrete non-complete witness to all hypotheses of `exists_cycle_in_betaGraph_induce` and
`two_rpow_le_hamiltonianSubsetCount_of_isBetaGraph`. -/
theorem exists_noncomplete_betaGraph_satisfying_threshold :
    SimpleGraph.cocktailPartyGraph 6 ≠ ⊤ ∧
      IsBetaGraph (SimpleGraph.cocktailPartyGraph 6) (1 / 12) ∧
      3 ≤ (1 / 2 - 3 * (1 / 12 : ℝ)) * (Fintype.card (Fin 6 × Bool) : ℝ) ∧
      (8 : ℝ) ≤ (hamiltonianSubsetCount (SimpleGraph.cocktailPartyGraph 6) : ℝ) := by
  let G := SimpleGraph.cocktailPartyGraph 6
  have hG_ne_top : G ≠ ⊤ := fun htop ↦ by
    have hadj : G.Adj (0, false) (0, true) := by rw [htop]; simp
    exact SimpleGraph.cocktailPartyGraph_adj.mp hadj rfl
  have hG_beta : IsBetaGraph G (1 / 12) := by
    rw [show (1 / 12 : ℝ) = 1 / (2 * (6 : ℝ)) by norm_num]
    exact isBetaGraph_cocktailPartyGraph (by omega)
  have hcard : (Fintype.card (Fin 6 × Bool) : ℝ) = 12 := by
    norm_num [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hthresh : 3 ≤ (1 / 2 - 3 * (1 / 12 : ℝ)) * (Fintype.card (Fin 6 × Bool) : ℝ) := by
    rw [hcard]; norm_num
  have h8 : (8 : ℝ) ≤ (hamiltonianSubsetCount G : ℝ) := by
    have h := two_rpow_le_hamiltonianSubsetCount_of_isBetaGraph G (by norm_num) hG_beta hthresh
    have hexp : (2 : ℝ) ^ ((1 / 2 - 3 * (1 / 12 : ℝ)) * (Fintype.card (Fin 6 × Bool) : ℝ)) = 8 := by
      rw [hcard]; norm_num
    linarith
  exact ⟨hG_ne_top, hG_beta, hthresh, h8⟩

private def erratumGraph8 : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun u v ↦
    u.val ≠ 0 ∧ v.val ≠ 0 ∧ (u.val + 1) / 2 ≠ (v.val + 1) / 2

private instance : DecidableRel erratumGraph8.Adj := fun _ _ ↦ by
  dsimp [erratumGraph8, SimpleGraph.fromRel]; infer_instance

/-- Counterexample showing that the induced-subgraph cycle statement for $\beta$-graphs fails when
$(c - 3\beta) n < 3$, even when $0 < \beta < 1/6$, $0 < c < 1$, and $n = 8$, $\beta n = 1$,
$c n = 4$, and $(c - 3\beta) n = 1$ are all positive integers: there exists a $(1/8)$-graph on
`Fin 8` and a $4$-vertex subset $S$ whose induced subgraph is acyclic. -/
theorem not_forall_cycle_in_betaGraph_unbounded :
    ∃ (G : SimpleGraph (Fin 8)) (β c : ℝ) (S : Finset (Fin 8)),
      0 < β ∧ β < 1 / 6 ∧ 0 < c ∧ c < 1 ∧
      IsBetaGraph G β ∧
      (#S : ℝ) = c * (Fintype.card (Fin 8) : ℝ) ∧
      0 < (c - 3 * β) * (Fintype.card (Fin 8) : ℝ) ∧
      ¬∃ (v : (S : Set (Fin 8))) (p : (G.induce (S : Set (Fin 8))).Walk v v),
        p.IsCycle ∧ (c - 3 * β) * (Fintype.card (Fin 8) : ℝ) ≤ (p.length : ℝ) := by
  let S : Finset (Fin 8) := {0, 1, 2, 3}
  refine ⟨erratumGraph8, 1 / 8, 1 / 2, S, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_⟩
  · intro A B hAB hA hB
    have hA_ge : 2 ≤ #A := by
      have : (1 : ℝ) < (#A : ℝ) := by simpa [Fintype.card_fin] using hA
      exact_mod_cast this
    have hB_ge : 2 ≤ #B := by
      have : (1 : ℝ) < (#B : ℝ) := by simpa [Fintype.card_fin] using hB
      exact_mod_cast this
    have herase_lb : ∀ X : Finset (Fin 8), #X ≤ #(X.erase 0) + 1 := fun X ↦ by
      by_cases h0 : (0 : Fin 8) ∈ X
      · exact (Finset.card_erase_add_one h0).ge
      · rw [Finset.erase_eq_of_notMem h0]; omega
    have hsum : 3 ≤ #(A.erase 0) + #(B.erase 0) := by
      by_cases h0A : (0 : Fin 8) ∈ A
      · have h0B : (0 : Fin 8) ∉ B := Finset.disjoint_left.mp hAB h0A
        have h1 := Finset.card_erase_add_one h0A
        rw [Finset.erase_eq_of_notMem h0B]; omega
      · rw [Finset.erase_eq_of_notMem h0A]; have := herase_lb B; omega
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by have := herase_lb A; omega : 0 < #(A.erase 0))
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by have := herase_lb B; omega : 0 < #(B.erase 0))
    by_contra hno
    push Not at hno
    have hsame : ∀ u ∈ A.erase 0, ∀ v ∈ B.erase 0, (u.val + 1) / 2 = (v.val + 1) / 2 := by
      intro u hu v hv
      have huA := Finset.mem_of_mem_erase hu
      have hvB := Finset.mem_of_mem_erase hv
      have hu0 : u.val ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hu) (Fin.ext h)
      have hv0 : v.val ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hv) (Fin.ext h)
      have hne : u ≠ v := fun huv ↦ Finset.disjoint_left.mp hAB huA (huv ▸ hvB)
      by_contra hdiv
      exact hno u huA v hvB ⟨hne, Or.inl ⟨hu0, hv0, hdiv⟩⟩
    let bucket : Finset (Fin 8) := {w ∈ Finset.univ | (w.val + 1) / 2 = (u₀.val + 1) / 2}
    have hsub : A.erase 0 ∪ B.erase 0 ⊆ bucket := fun w hw ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_union.mp hw).elim
        (fun hwA ↦ (hsame w hwA v₀ hv₀).trans (hsame u₀ hu₀ v₀ hv₀).symm)
        (fun hwB ↦ (hsame u₀ hu₀ w hwB).symm)⟩
    have hbucket_le : #bucket ≤ 2 := by fin_cases u₀ <;> decide
    have hdisj' := hAB.mono (Finset.erase_subset 0 A) (Finset.erase_subset 0 B)
    have hcard_u := Finset.card_union_of_disjoint hdisj'
    have := Finset.card_le_card hsub
    omega
  · have hS_card : #S = 4 := by decide
    rw [hS_card, Fintype.card_fin]; norm_num
  · norm_num [Fintype.card_fin]
  · rintro ⟨v, p, hp_cyc, _⟩
    have h3 : 3 ≤ p.length := hp_cyc.three_le_length
    have hcard_edges : #(erratumGraph8.induce (S : Set (Fin 8))).edgeFinset = 2 := by decide
    have hsub_edges : p.edges.toFinset ⊆ (erratumGraph8.induce (S : Set (Fin 8))).edgeFinset :=
      fun e he ↦ SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
    have hp_edges_card : #p.edges.toFinset = p.length := by
      rw [List.toFinset_card_of_nodup hp_cyc.edges_nodup, SimpleGraph.Walk.length_edges]
    have := Finset.card_le_card hsub_edges
    omega

/-- Counterexample showing that without a minimum order condition, both lower bounds on $h(G)$
for an $n$-vertex $\beta$-graph fail even when $0 < \beta < 1/6$: on `Fin 3` with $G = \top$ and
$\beta = 1/12$, $h(G) = 1$ whereas $2^{(1/2 - 3\beta) n} = 2^{3/4} > 1$ and the binomial ratio
equals $3$. -/
theorem not_forall_betaGraph_hamiltonianSubsetCount_unbounded :
    ∃ (G : SimpleGraph (Fin 3)) (β : ℝ),
      0 < β ∧ β < 1 / 6 ∧ IsBetaGraph G β ∧
      (hamiltonianSubsetCount G : ℝ) <
        (2 : ℝ) ^ ((1 / 2 - 3 * β) * (Fintype.card (Fin 3) : ℝ)) ∧
      (hamiltonianSubsetCount G : ℝ) <
        ((Fintype.card (Fin 3)).choose (Fintype.card (Fin 3) / 2) : ℝ) /
          (((⌊(1 / 2 + 3 * β) * (Fintype.card (Fin 3) : ℝ)⌋₊).choose
            ⌊3 * β * (Fintype.card (Fin 3) : ℝ)⌋₊ : ℕ) : ℝ) := by
  have hcard : hamiltonianSubsetCount (⊤ : SimpleGraph (Fin 3)) = 1 := by
    rw [hamiltonianSubsetCount_top, Fintype.card_fin]; decide
  refine ⟨⊤, 1 / 12, by norm_num, by norm_num, isBetaGraph_top_of_nonneg (by norm_num), ?_, ?_⟩
  · rw [hcard, Nat.cast_one, Fintype.card_fin]
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  · rw [hcard, Nat.cast_one, Fintype.card_fin, Nat.cast_ofNat]
    have htop : ⌊(1 / 2 + 3 * (1 / 12 : ℝ)) * (3 : ℝ)⌋₊ = 2 := by
      rw [Nat.floor_eq_iff (by norm_num)]; norm_num
    have hbot : ⌊3 * (1 / 12 : ℝ) * (3 : ℝ)⌋₊ = 0 := by
      rw [Nat.floor_eq_zero]; norm_num
    rw [htop, hbot]; norm_num

end Papers.arxiv_2301_07467

end
