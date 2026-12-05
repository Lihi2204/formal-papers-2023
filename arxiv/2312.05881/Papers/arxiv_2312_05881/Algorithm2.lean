module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Marius Deaconu, Javad Tayyebi,
   Mihai-Lucian Rîtan, "Maximum capacity path problem with loss factors", arXiv:2312.05881,
   https://arxiv.org/abs/2312.05881. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fintype.Defs
public import Papers.arxiv_2312_05881.Optimality

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algorithm 2 (Dijkstra-Style Label-Setting) and Theorem 2

This module formalizes Algorithm 2, Theorem 2 (`O(n^2)` complexity), the Fibonacci-heap
priority-queue operation bound (`O(m + n log n)`), optimal tight simple path reconstruction,
and the counterexample to the paper's literal minimum-label selection step from Section 3
(lines 119–145) of Adrian Marius Deaconu, Javad Tayyebi, and Mihai-Lucian Rîtan, *"Maximum
capacity path problem with loss factors"* (`arXiv:2312.05881`).

## Main definitions

* `Papers.arxiv_2312_05881.GMCPNetwork.outDegree` and `GMCPNetwork.arcCount`: out-degree
  `deg^+(i)` and total arc count `m = |A|`.
* `Papers.arxiv_2312_05881.GMCPNetwork.Alg2State`: settled set `S`, labels `dist`, predecessors
  `pred`, settlement order `rank`, and exact operation counters (`selectOps`, `relaxOps`,
  `extractMaxOps`, `increaseKeyOps`).
* `Papers.arxiv_2312_05881.GMCPNetwork.alg2Step` and `GMCPNetwork.runAlg2`: repaired Algorithm 2
  selecting `i ∈ V \ S` maximizing `dist i` and relaxing outgoing arcs `(i, j) ∈ A`.
* `Papers.arxiv_2312_05881.GMCPNetwork.alg2TotalOps`: total elementary operations
  `n + selectOps + relaxOps`.

## Main results

* `GMCPNetwork.alg2_dist_eq_optFlow`: `(runAlg2 N).dist v = N.optFlow v` for every vertex `v`.
* `GMCPNetwork.exists_alg2_optimal_tight_isPath_of_finite`: whenever `0 < N.optFlow v`, following
  the Algorithm 2 predecessor pointers produces a simple `s`-`v` path `p` satisfying `p.IsPath`,
  `N.walkFlow p = N.optFlow v`, and `N.IsTightWalk N.optFlow p`.
* `GMCPNetwork.alg2_op_counts`: exact counts `2 * selectOps = n * (n + 1)`, `relaxOps = m ≤ n^2`,
  `extractMaxOps = n`, and `increaseKeyOps ≤ m`.
* `GMCPNetwork.theorem2_alg2_totalOps_le` and `theorem2_isBigO_sq`: Theorem 2 (`O(n^2)` total
  operations) and `theorem2_fibonacci_heap_bound` (priority-queue `O(m + n log n)` bound).
* `counterexample_alg2_min_selection_fails`: 3-vertex counterexample proving that the paper's
  literal `min {d(j) : j ∈ V \ S}` selection (Section 3, lines 123 & 137) terminates with
  `d(t) = 0 < 10 = optFlow t` under every possible tie-breaking choice.
-/

public section

open TauCeti BigOperators Filter
open scoped NNReal ENNReal

namespace Papers.arxiv_2312_05881

namespace GMCPNetwork

section FiniteAlg2

variable {V : Type*} [Fintype V] (N : GMCPNetwork V)

/-- Out-degree of vertex `i` in `N.graph`. -/
noncomputable def outDegree (i : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j : V ↦ N.graph.Adj i j)).card

/-- Total number of directed arcs `m = |A|` in `N.graph`. -/
noncomputable def arcCount : ℕ :=
  ∑ i : V, N.outDegree i

/-- Out-degree of any vertex is at most `n = |V|`. -/
theorem outDegree_le_card (i : V) : N.outDegree i ≤ Fintype.card V := by
  classical
  simpa [outDegree, Finset.card_univ] using
    Finset.card_le_card (Finset.filter_subset (fun j : V ↦ N.graph.Adj i j) Finset.univ)

/-- Total arc count satisfies `m ≤ n^2`. -/
theorem arcCount_le_sq : N.arcCount ≤ (Fintype.card V) ^ 2 := by
  calc
    N.arcCount = ∑ i : V, N.outDegree i := rfl
    _ ≤ ∑ _i : V, Fintype.card V := Finset.sum_le_sum fun i _ ↦ N.outDegree_le_card i
    _ = Fintype.card V * Fintype.card V := by simp
    _ = (Fintype.card V) ^ 2 := by ring

/-- The total arc count equals the cardinality of the set of adjacent vertex pairs. -/
theorem arcCount_eq_card_filter [DecidableRel N.graph.Adj] :
    N.arcCount = (Finset.univ.filter (fun p : V × V ↦ N.graph.Adj p.1 p.2)).card := by
  classical
  have hfilter : ∀ i : V, N.outDegree i =
      ((Finset.univ.filter (fun j : V ↦ N.graph.Adj i j)).image (fun j ↦ (i, j))).card := by
    intro i
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).2)]
    simp only [outDegree]
    congr 1
    ext j
    simp
  calc
    N.arcCount = ∑ i : V,
        ((Finset.univ.filter (fun j : V ↦ N.graph.Adj i j)).image (fun j ↦ (i, j))).card :=
      Finset.sum_congr rfl fun i _ ↦ hfilter i
    _ = (Finset.univ.biUnion fun i : V ↦
          (Finset.univ.filter (fun j : V ↦ N.graph.Adj i j)).image (fun j ↦ (i, j))).card := by
      rw [Finset.card_biUnion]
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      exact hij (Prod.mk.inj h2).1.symm
    _ = (Finset.univ.filter (fun p : V × V ↦ N.graph.Adj p.1 p.2)).card := by
      congr 1
      ext ⟨i, j⟩
      simp

/-! ### Repaired Algorithm 2 (max-label selection and predecessor tree) -/

/-- Execution state of Algorithm 2 (Section 3, lines 131–142), extended with predecessor pointers
for optimal path reconstruction and exact elementary operation counters for Theorem 2. -/
@[ext]
structure Alg2State (N : GMCPNetwork V) where
  /-- Permanently settled node set `S`. -/
  settled : Finset V
  /-- Current flow-capacity estimates `d(v)`. -/
  dist : V → ℝ≥0∞
  /-- Predecessor pointer along the best discovered path to `v`. -/
  pred : V → Option V
  /-- Order in which nodes entered `settled` (`rank v = |S|` at settlement time). -/
  rank : V → ℕ
  /-- Cumulative label comparisons in unsettled-node selection. -/
  selectOps : ℕ
  /-- Cumulative outgoing-arc relaxation checks. -/
  relaxOps : ℕ
  /-- Cumulative priority-queue `extract-max` operations. -/
  extractMaxOps : ℕ
  /-- Cumulative priority-queue `increase-key` operations (strict label improvements). -/
  increaseKeyOps : ℕ

/-- Initial state of Algorithm 2: `d(s) = ⊤`, `d(i) = 0` for `i ≠ s`, `S = ∅`. -/
noncomputable def Alg2State.init : Alg2State N := by
  classical
  exact
    { settled := ∅
      dist := fun v ↦ if v = N.source then ⊤ else 0
      pred := fun _ ↦ none
      rank := fun _ ↦ 0
      selectOps := 0
      relaxOps := 0
      extractMaxOps := 0
      increaseKeyOps := 0 }

/-- Single outer-loop iteration of repaired Algorithm 2: select `i ∈ V \ S` maximizing `dist i`,
add `i` to `S`, and relax every outgoing arc `(i, j) ∈ A`. -/
noncomputable def alg2Step (st : Alg2State N) : Alg2State N := by
  classical
  let rem : Finset V := Finset.univ \ st.settled
  exact if hne : rem.Nonempty then
    let i : V := Classical.choose (Finset.exists_max_image rem st.dist hne)
    let cand : V → ℝ≥0∞ :=
      fun j ↦ (N.loss i j : ℝ≥0∞) * min (N.cap i j : ℝ≥0∞) (st.dist i)
    let improved : Finset V :=
      Finset.univ.filter (fun j : V ↦ N.graph.Adj i j ∧ st.dist j < cand j)
    { settled := insert i st.settled
      dist := fun j ↦ if N.graph.Adj i j ∧ st.dist j < cand j then cand j else st.dist j
      pred := fun j ↦ if N.graph.Adj i j ∧ st.dist j < cand j then some i else st.pred j
      rank := fun v ↦ if v = i then st.settled.card else st.rank v
      selectOps := st.selectOps + rem.card
      relaxOps := st.relaxOps + N.outDegree i
      extractMaxOps := st.extractMaxOps + 1
      increaseKeyOps := st.increaseKeyOps + improved.card }
  else st

/-- Execute Algorithm 2 for `n = |V|` iterations from `Alg2State.init N`. -/
noncomputable def runAlg2 : Alg2State N :=
  (N.alg2Step)^[Fintype.card V] (Alg2State.init N)

/-- Total elementary operations of Algorithm 2: `n` label initializations plus selection scans
and outgoing-arc relaxations. -/
noncomputable def alg2TotalOps : ℕ :=
  Fintype.card V + (N.runAlg2).selectOps + (N.runAlg2).relaxOps

/-! ### Loop invariant and correctness proof -/

/-- Loop invariant maintained across all `n` iterations of repaired Algorithm 2. -/
private structure Alg2Inv (st : Alg2State N) : Prop where
  source_eq : st.dist N.source = ⊤
  dist_le_opt : ∀ v : V, st.dist v ≤ N.optFlow v
  settled_opt : ∀ v ∈ st.settled, st.dist v = N.optFlow v
  relaxed : ∀ {a b : V}, a ∈ st.settled → N.graph.Adj a b →
    (N.loss a b : ℝ≥0∞) * min (N.cap a b : ℝ≥0∞) (st.dist a) ≤ st.dist b
  pred_source : st.pred N.source = none
  pred_spec : ∀ {v u : V}, st.pred v = some u →
    u ∈ st.settled ∧ N.graph.Adj u v ∧
    st.dist v = (N.loss u v : ℝ≥0∞) * min (N.cap u v : ℝ≥0∞) (st.dist u) ∧
    (v ∈ st.settled → st.rank u < st.rank v)
  pos_has_pred : ∀ {v : V}, v ≠ N.source → 0 < st.dist v → (st.pred v).isSome
  rank_lt : ∀ v ∈ st.settled, st.rank v < st.settled.card
  relaxOps_eq : st.relaxOps = ∑ v ∈ st.settled, N.outDegree v
  increaseKeyOps_le : st.increaseKeyOps ≤ st.relaxOps
  extractMaxOps_eq : st.extractMaxOps = st.settled.card
  selectOps_eq :
    2 * st.selectOps = st.settled.card * (2 * Fintype.card V + 1 - st.settled.card)

private lemma alg2Inv_init : N.Alg2Inv (Alg2State.init N) := by
  classical
  refine
    { source_eq := by simp [Alg2State.init]
      dist_le_opt := fun v ↦ by
        simp only [Alg2State.init]
        split_ifs with hv
        · subst hv; simp
        · exact bot_le
      settled_opt := fun v hv ↦ by simp [Alg2State.init] at hv
      relaxed := fun {a _} ha _ ↦ by simp [Alg2State.init] at ha
      pred_source := by simp [Alg2State.init]
      pred_spec := fun {_ _} h ↦ by simp [Alg2State.init] at h
      pos_has_pred := fun {v} hvs hpos ↦ by simp [Alg2State.init, hvs] at hpos
      rank_lt := fun v hv ↦ by simp [Alg2State.init] at hv
      relaxOps_eq := by simp [Alg2State.init]
      increaseKeyOps_le := by simp [Alg2State.init]
      extractMaxOps_eq := by simp [Alg2State.init]
      selectOps_eq := by simp [Alg2State.init] }

/-- Core Dijkstra-style exchange lemma: a maximum-label unsettled vertex `i ∉ S` already has
`st.dist i = N.optFlow i`. -/
private lemma max_unsettled_eq_optFlow {st : Alg2State N} (hinv : N.Alg2Inv st)
    {i : V} (hi : i ∉ st.settled) (hmax : ∀ j : V, j ∉ st.settled → st.dist j ≤ st.dist i) :
    st.dist i = N.optFlow i := by
  apply le_antisymm (hinv.dist_le_opt i)
  refine N.optFlow_le_iff.mpr fun p ↦ ?_
  by_cases hs : N.source ∈ st.settled
  · obtain ⟨a, b, e, he, haS, hbS⟩ :=
      ArrowWalk.exists_mem_arrows_source_mem_target_notMem (C := (st.settled : Set V)) p hs hi
    obtain ⟨p₁, p₂, hpeq⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he
    have ha_mem : a ∈ st.settled := haS
    have hb_not : b ∉ st.settled := hbS
    have h1 : N.walkFlow p₁ ≤ st.dist a := by
      rw [hinv.settled_opt a ha_mem]
      exact N.walkFlow_le_optFlow p₁
    have h2 : N.walkFlow (p₁.cons e) ≤ st.dist b := by
      calc
        N.walkFlow (p₁.cons e)
            = (N.loss a b : ℝ≥0∞) * min (N.cap a b : ℝ≥0∞) (N.walkFlow p₁) :=
              N.walkFlow_cons p₁ e
        _ ≤ (N.loss a b : ℝ≥0∞) * min (N.cap a b : ℝ≥0∞) (st.dist a) := by gcongr
        _ ≤ st.dist b := hinv.relaxed ha_mem e.down
    have h3 : N.walkFlow p ≤ N.walkFlow (p₁.cons e) := by
      let _ : Quiver V := ⟨N.graph.AdjHom⟩
      have hassoc : p = (p₁.cons e).comp p₂ := by
        rw [hpeq]
        change Quiver.Path.comp p₁ (Quiver.Path.comp (Quiver.Path.nil.cons e) p₂) =
          Quiver.Path.comp (p₁.cons e) p₂
        rw [← Quiver.Path.comp_assoc, Quiver.Path.comp_cons, Quiver.Path.comp_nil]
      rw [hassoc, N.walkFlow_comp]
      have hrel : (N.walkReliability p₂ : ℝ≥0∞) ≤ 1 := by
        exact_mod_cast N.walkReliability_le_one p₂
      calc
        min ((N.walkReliability p₂ : ℝ≥0∞) * N.walkFlow (p₁.cons e)) (N.walkFlow p₂)
            ≤ (N.walkReliability p₂ : ℝ≥0∞) * N.walkFlow (p₁.cons e) := min_le_left _ _
        _ ≤ 1 * N.walkFlow (p₁.cons e) := mul_le_mul_left hrel _
        _ = N.walkFlow (p₁.cons e) := one_mul _
    exact le_trans h3 (le_trans h2 (hmax b hb_not))
  · have htop : ⊤ ≤ st.dist i := hinv.source_eq ▸ hmax N.source hs
    rw [eq_top_iff.mpr htop]
    exact le_top

/-- Preservation of `Alg2Inv` across one step of `alg2Step`. -/
private lemma alg2Inv_step {st : Alg2State N} (hinv : N.Alg2Inv st) :
    N.Alg2Inv (N.alg2Step st) := by
  classical
  let rem : Finset V := Finset.univ \ st.settled
  by_cases hne : rem.Nonempty
  · have hstep : N.alg2Step st =
        let i : V := Classical.choose (Finset.exists_max_image rem st.dist hne)
        let cand : V → ℝ≥0∞ :=
          fun j ↦ (N.loss i j : ℝ≥0∞) * min (N.cap i j : ℝ≥0∞) (st.dist i)
        let improved : Finset V :=
          Finset.univ.filter (fun j : V ↦ N.graph.Adj i j ∧ st.dist j < cand j)
        { settled := insert i st.settled
          dist := fun j ↦ if N.graph.Adj i j ∧ st.dist j < cand j then cand j else st.dist j
          pred := fun j ↦ if N.graph.Adj i j ∧ st.dist j < cand j then some i else st.pred j
          rank := fun v ↦ if v = i then st.settled.card else st.rank v
          selectOps := st.selectOps + rem.card
          relaxOps := st.relaxOps + N.outDegree i
          extractMaxOps := st.extractMaxOps + 1
          increaseKeyOps := st.increaseKeyOps + improved.card } := by
      simp only [alg2Step, rem, hne, ↓reduceDIte]
    rw [hstep]
    set i : V := Classical.choose (Finset.exists_max_image rem st.dist hne)
    have hispec := Classical.choose_spec (Finset.exists_max_image rem st.dist hne)
    have hi_rem : i ∈ rem := hispec.1
    have hi_not : i ∉ st.settled := (Finset.mem_sdiff.mp hi_rem).2
    have hmax : ∀ j : V, j ∉ st.settled → st.dist j ≤ st.dist i := by
      intro j hj
      exact hispec.2 j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
    have hi_opt : st.dist i = N.optFlow i := N.max_unsettled_eq_optFlow hinv hi_not hmax
    let cand : V → ℝ≥0∞ :=
      fun j ↦ (N.loss i j : ℝ≥0∞) * min (N.cap i j : ℝ≥0∞) (st.dist i)
    have hcand_le : ∀ {j : V}, N.graph.Adj i j → cand j ≤ N.optFlow j := by
      intro j hadj
      simp only [cand, hi_opt]
      exact SatisfiesOptCond.apply N N.optFlow_satisfiesOptCond hadj
    have hnot_imp_settled : ∀ {v : V}, v ∈ st.settled →
        ¬(N.graph.Adj i v ∧
          st.dist v < (N.loss i v : ℝ≥0∞) * min (N.cap i v : ℝ≥0∞) (st.dist i)) := by
      rintro v hv ⟨hadj, hlt⟩
      rw [hinv.settled_opt v hv] at hlt
      exact not_lt_of_ge (hcand_le hadj) hlt
    have hnot_imp_self :
        ¬(N.graph.Adj i i ∧
          st.dist i < (N.loss i i : ℝ≥0∞) * min (N.cap i i : ℝ≥0∞) (st.dist i)) := by
      rintro ⟨hadj, hlt⟩
      have hloss : (N.loss i i : ℝ≥0∞) ≤ 1 := by exact_mod_cast N.loss_le_one hadj
      have hle : cand i ≤ st.dist i := by
        calc
          cand i = (N.loss i i : ℝ≥0∞) * min (N.cap i i : ℝ≥0∞) (st.dist i) := rfl
          _ ≤ 1 * st.dist i := mul_le_mul' hloss (min_le_right _ _)
          _ = st.dist i := one_mul _
      exact not_lt_of_ge hle hlt
    have hdist_mono : ∀ v : V,
        st.dist v ≤
          (if N.graph.Adj i v ∧ st.dist v < (N.loss i v : ℝ≥0∞) * min (N.cap i v : ℝ≥0∞) (st.dist i)
           then (N.loss i v : ℝ≥0∞) * min (N.cap i v : ℝ≥0∞) (st.dist i)
           else st.dist v) := by
      intro v
      split_ifs with h
      · exact h.2.le
      · exact le_rfl
    have hcard_insert : (insert i st.settled).card = st.settled.card + 1 :=
      Finset.card_insert_of_notMem hi_not
    have hrem_card : rem.card = Fintype.card V - st.settled.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hcard_lt : st.settled.card < Fintype.card V := by
      have hpos : 0 < rem.card := Finset.Nonempty.card_pos hne
      omega
    refine
      { source_eq := by
          dsimp only
          split_ifs with h
          · exact False.elim (not_lt_of_ge (hinv.source_eq ▸ le_top) h.2)
          · exact hinv.source_eq
        dist_le_opt := fun v ↦ by
          dsimp only
          split_ifs with h
          · exact hcand_le h.1
          · exact hinv.dist_le_opt v
        settled_opt := fun v hv ↦ by
          dsimp only
          rcases Finset.mem_insert.mp hv with rfl | hvS
          · split_ifs
            exact hi_opt
          · split_ifs with h
            · exact (hnot_imp_settled hvS h).elim
            · exact hinv.settled_opt v hvS
        relaxed := fun {a b} ha hadj ↦ by
          dsimp only at ha ⊢
          rcases Finset.mem_insert.mp ha with rfl | haS
          · simp only [hnot_imp_self, ↓reduceIte]
            split_ifs with h
            · exact le_rfl
            · by_contra hgt
              push Not at hgt
              exact h ⟨hadj, hgt⟩
          · simp only [hnot_imp_settled haS, ↓reduceIte]
            exact le_trans (hinv.relaxed haS hadj) (hdist_mono b)
        pred_source := by
          dsimp only
          split_ifs with h
          · exact False.elim (not_lt_of_ge (hinv.source_eq ▸ le_top) h.2)
          · exact hinv.pred_source
        pred_spec := fun {v u} hp ↦ by
          dsimp only at hp ⊢
          by_cases himp :
              N.graph.Adj i v ∧
                st.dist v < (N.loss i v : ℝ≥0∞) * min (N.cap i v : ℝ≥0∞) (st.dist i)
          · simp only [himp.1, himp.2, and_self, ↓reduceIte, Option.some.injEq] at hp
            subst hp
            refine ⟨Finset.mem_insert_self i st.settled, himp.1, ?_, ?_⟩
            · split_ifs
              rfl
            · intro hvS'
              rcases Finset.mem_insert.mp hvS' with rfl | hvS
              · exact (hnot_imp_self himp).elim
              · exact (hnot_imp_settled hvS himp).elim
          · simp only [himp, ↓reduceIte] at hp
            obtain ⟨huS, hadj, hdist_v, hrank_uv⟩ := hinv.pred_spec hp
            have hui : u ≠ i := fun h ↦ hi_not (h ▸ huS)
            refine ⟨Finset.mem_insert_of_mem huS, hadj, ?_, ?_⟩
            · split_ifs with h1
              · exact (hnot_imp_settled huS h1).elim
              · exact hdist_v
            · intro hvS'
              rcases Finset.mem_insert.mp hvS' with rfl | hvS
              · simp only [hui, ↓reduceIte]
                exact hinv.rank_lt u huS
              · have hvi : v ≠ i := fun h ↦ hi_not (h ▸ hvS)
                simp only [hui, hvi, ↓reduceIte]
                exact hrank_uv hvS
        pos_has_pred := fun {v} hvs hpos ↦ by
          dsimp only at hpos ⊢
          by_cases himp :
              N.graph.Adj i v ∧
                st.dist v < (N.loss i v : ℝ≥0∞) * min (N.cap i v : ℝ≥0∞) (st.dist i)
          · simp [himp]
          · simp only [himp, ↓reduceIte] at hpos ⊢
            exact hinv.pos_has_pred hvs hpos
        rank_lt := fun v hv ↦ by
          dsimp only at hv ⊢
          rw [hcard_insert]
          rcases Finset.mem_insert.mp hv with rfl | hvS
          · simp
          · have hvi : v ≠ i := fun h ↦ hi_not (h ▸ hvS)
            simp only [hvi, ↓reduceIte]
            exact Nat.lt_succ_of_lt (hinv.rank_lt v hvS)
        relaxOps_eq := by
          dsimp only
          rw [Finset.sum_insert hi_not, hinv.relaxOps_eq, add_comm]
        increaseKeyOps_le := by
          dsimp only
          have himp_le :
              (Finset.univ.filter (fun j : V ↦ N.graph.Adj i j ∧ st.dist j < cand j)).card ≤
                N.outDegree i := by
            refine Finset.card_le_card fun j hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact hj.1
          exact Nat.add_le_add hinv.increaseKeyOps_le himp_le
        extractMaxOps_eq := by
          dsimp only
          rw [hcard_insert, hinv.extractMaxOps_eq]
        selectOps_eq := by
          dsimp only
          rw [hcard_insert, hrem_card]
          have hprev := hinv.selectOps_eq
          zify [hcard_lt.le, show st.settled.card + 1 ≤ 2 * Fintype.card V + 1 by omega,
            show st.settled.card ≤ 2 * Fintype.card V + 1 by omega] at hprev ⊢
          nlinarith }
  · simp only [alg2Step, rem, hne, ↓reduceDIte]
    exact hinv

private lemma alg2_iterate_card_and_inv (k : ℕ) (hk : k ≤ Fintype.card V) :
    let st := (N.alg2Step)^[k] (Alg2State.init N)
    N.Alg2Inv st ∧ st.settled.card = k := by
  classical
  induction k with
  | zero =>
      exact ⟨N.alg2Inv_init, by simp [Alg2State.init]⟩
  | succ k ih =>
      obtain ⟨hinv, hcard⟩ := ih (Nat.le_of_succ_le hk)
      rw [Function.iterate_succ_apply']
      refine ⟨N.alg2Inv_step hinv, ?_⟩
      set st := (N.alg2Step)^[k] (Alg2State.init N)
      have hne : (Finset.univ \ st.settled).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard]
        omega
      simp only [alg2Step, hne, ↓reduceDIte]
      set i := Classical.choose (Finset.exists_max_image (Finset.univ \ st.settled) st.dist hne)
      have hi_not : i ∉ st.settled :=
        (Finset.mem_sdiff.mp (Classical.choose_spec
          (Finset.exists_max_image (Finset.univ \ st.settled) st.dist hne)).1).2
      rw [Finset.card_insert_of_notMem hi_not, hcard]

private lemma runAlg2_inv_and_settled :
    N.Alg2Inv N.runAlg2 ∧ N.runAlg2.settled = Finset.univ := by
  obtain ⟨hinv, hcard⟩ := N.alg2_iterate_card_and_inv (Fintype.card V) le_rfl
  exact ⟨hinv, Finset.eq_univ_of_card N.runAlg2.settled hcard⟩

/-- **Correctness of repaired Algorithm 2 (Section 3)**: after `n = |V|` iterations, Algorithm 2
computes `(runAlg2 N).dist v = N.optFlow v` for every vertex `v ∈ V`. -/
theorem alg2_dist_eq_optFlow (v : V) :
    N.runAlg2.dist v = N.optFlow v := by
  obtain ⟨hinv, huniv⟩ := N.runAlg2_inv_and_settled
  exact hinv.settled_opt v (huniv ▸ Finset.mem_univ v)

/-! ### Exact operation counts and Theorem 2 (`O(n^2)` and Fibonacci-heap `O(m + n log n)`) -/

/-- Exact operation counts of Algorithm 2 on an `n`-node, `m`-arc network:
`2 * selectOps = n * (n + 1)`, `relaxOps = m ≤ n^2`, `extractMaxOps = n`,
`increaseKeyOps ≤ m`. -/
theorem alg2_op_counts :
    2 * N.runAlg2.selectOps = Fintype.card V * (Fintype.card V + 1) ∧
    N.runAlg2.relaxOps = N.arcCount ∧
    N.runAlg2.relaxOps ≤ (Fintype.card V) ^ 2 ∧
    N.runAlg2.extractMaxOps = Fintype.card V ∧
    N.runAlg2.increaseKeyOps ≤ N.arcCount := by
  obtain ⟨hinv, huniv⟩ := N.runAlg2_inv_and_settled
  have hcard : N.runAlg2.settled.card = Fintype.card V := by
    rw [huniv, Finset.card_univ]
  have hsel : 2 * N.runAlg2.selectOps = Fintype.card V * (Fintype.card V + 1) := by
    have h := hinv.selectOps_eq
    rw [hcard] at h
    have hsub : 2 * Fintype.card V + 1 - Fintype.card V = Fintype.card V + 1 := by omega
    rwa [hsub] at h
  have hrel : N.runAlg2.relaxOps = N.arcCount := by
    rw [hinv.relaxOps_eq, huniv]
    rfl
  refine ⟨hsel, hrel, hrel ▸ N.arcCount_le_sq, ?_, hrel ▸ hinv.increaseKeyOps_le⟩
  rw [hinv.extractMaxOps_eq, hcard]

/-- **Theorem 2 (exact quadratic bound)**: Algorithm 2 performs at most `3 * n^2` total
elementary operations (initialization + node selection + arc relaxation). -/
theorem theorem2_alg2_totalOps_le :
    N.alg2TotalOps ≤ 3 * (Fintype.card V) ^ 2 := by
  obtain ⟨hsel, _, hrel_sq, _, _⟩ := N.alg2_op_counts
  set n := Fintype.card V
  have hsel_le : N.runAlg2.selectOps ≤ n ^ 2 := by
    nlinarith
  have hn_le : n ≤ n ^ 2 := by
    nlinarith
  dsimp only [alg2TotalOps]
  omega

/-- **Theorem 2 (asymptotic `O(n^2)` complexity, Section 3, line 121)**: any worst-case cost
function `T(n)` bounded by `3 * n^2` satisfies `T(n) = O(n^2)` as `n → ∞`. -/
theorem theorem2_isBigO_sq (T : ℕ → ℕ) (hT : ∀ n : ℕ, T n ≤ 3 * n ^ 2) :
    (fun n : ℕ ↦ (T n : ℝ)) =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact_mod_cast hT n

/-- **Priority-queue / Fibonacci heap remark (Section 3, line 145)**: with amortized costs
`c_ins` per insertion, `c_dec` per `increase-key`, and `c_ext * log (n + 1)` per `extract-max`,
the priority-queue cost of Algorithm 2 is bounded by
`c_ins * n + c_dec * m + c_ext * n * log (n + 1)`. -/
theorem theorem2_fibonacci_heap_bound {c_ins c_dec c_ext : ℝ}
    (hc_dec : 0 ≤ c_dec) :
    c_ins * (Fintype.card V : ℝ) +
      c_dec * (N.runAlg2.increaseKeyOps : ℝ) +
      c_ext * (N.runAlg2.extractMaxOps : ℝ) * Real.log ((Fintype.card V : ℝ) + 1) ≤
    c_ins * (Fintype.card V : ℝ) +
      c_dec * (N.arcCount : ℝ) +
      c_ext * (Fintype.card V : ℝ) * Real.log ((Fintype.card V : ℝ) + 1) := by
  obtain ⟨_, _, _, hext, hinc⟩ := N.alg2_op_counts
  rw [hext]
  have hincR : (N.runAlg2.increaseKeyOps : ℝ) ≤ (N.arcCount : ℝ) := Nat.cast_le.mpr hinc
  gcongr

end FiniteAlg2

/-- **Optimal tight simple path reconstruction from Algorithm 2**: whenever `0 < N.optFlow v`,
following the predecessor tree of `runAlg2 N` produces a simple `s`-`v` path `p` with
`N.walkFlow p = N.optFlow v` and equality in the optimality condition on every arc. -/
theorem exists_alg2_optimal_tight_isPath_of_finite {V : Type*} [Finite V] (N : GMCPNetwork V)
    {v : V} (hpos : 0 < N.optFlow v) :
    ∃ p : ArrowWalk N.graph.AdjHom N.source v,
      p.IsPath ∧ N.walkFlow p = N.optFlow v ∧ N.IsTightWalk N.optFlow p := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨hinv, huniv⟩ := N.runAlg2_inv_and_settled
  let st := N.runAlg2
  -- By strong induction on `st.rank v`, construct a tight walk whose vertices all have
  -- `st.rank w ≤ st.rank v`, with strict inequality for every vertex before `v`.
  have hbuild : ∀ (r : ℕ) (w : V), st.rank w = r → 0 < N.optFlow w →
      ∃ p : ArrowWalk N.graph.AdjHom N.source w,
        p.IsPath ∧ N.IsTightWalk N.optFlow p ∧ ∀ x ∈ p.vertices, st.rank x ≤ st.rank w := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
        intro w hrank hwpos
        by_cases hws : w = N.source
        · subst hws
          refine ⟨ArrowWalk.nil (Q := N.graph.AdjHom) N.source,
            ArrowWalk.isPath_nil N.source, N.isTightWalk_nil N.optFlow N.source, ?_⟩
          intro x hx
          rw [ArrowWalk.vertices_nil, List.mem_singleton] at hx
          subst hx
          exact le_rfl
        · have hdist_pos : 0 < st.dist w := by
            rwa [N.alg2_dist_eq_optFlow w]
          have hsome := hinv.pos_has_pred hws hdist_pos
          cases hp : st.pred w with
          | none =>
              rw [hp] at hsome
              simp at hsome
          | some u =>
              obtain ⟨_, hadj, hdist_eq, hrank_lt⟩ := hinv.pred_spec hp
              have hlt : st.rank u < r := hrank ▸ hrank_lt (huniv ▸ Finset.mem_univ w)
              have hu_pos : 0 < N.optFlow u := by
                by_contra h0
                have hu0 : st.dist u = 0 := by
                  rw [N.alg2_dist_eq_optFlow u]
                  exact nonpos_iff_eq_zero.mp (le_of_not_gt h0)
                rw [hu0, min_zero, mul_zero] at hdist_eq
                exact ne_of_gt hdist_pos hdist_eq
              obtain ⟨q, hqpath, hqtight, hqrank⟩ := ih (st.rank u) hlt u rfl hu_pos
              refine ⟨q.cons ⟨hadj⟩, ?_, ?_, ?_⟩
              · rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, List.concat_eq_append,
                  List.nodup_append]
                refine ⟨(ArrowWalk.isPath_def q).mp hqpath, List.nodup_singleton w, ?_⟩
                intro x hx y hy hxy
                rw [List.mem_singleton] at hy
                subst hy
                subst hxy
                exact not_lt_of_ge (hqrank x hx) (hrank ▸ hlt)
              · rw [N.isTightWalk_cons]
                refine ⟨hqtight, ?_⟩
                simpa [N.alg2_dist_eq_optFlow w, N.alg2_dist_eq_optFlow u] using hdist_eq
              · intro x hx
                rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
                  List.mem_singleton] at hx
                rcases hx with hx | rfl
                · exact le_trans (hqrank x hx) (hrank ▸ hlt.le)
                · exact le_rfl
  obtain ⟨p, hpath, htight, _⟩ := hbuild (st.rank v) v rfl hpos
  exact ⟨p, hpath, N.walkFlow_eq_optFlow_of_isTightWalk p htight, htight⟩

end GMCPNetwork

/-! ### Counterexample to literal minimum-label selection in Algorithm 2 -/

/-- 3-vertex path network `0 → 1 → 2` (`s = 0, t = 2`, capacities `10`, loss factors `1`) used to
refute the paper's literal minimum-label selection rule in Algorithm 2. -/
def minSelectionCounterexampleNet : GMCPNetwork (Fin 3) where
  graph := { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) }
  cap _ _ := 10
  loss _ _ := 1
  loss_pos _ := zero_lt_one
  loss_le_one _ := le_rfl
  source := 0
  sink := 2

/-- One step of the paper's literal Algorithm 2 relaxation given any unsettled minimizer
`i ∉ S` satisfying `∀ j ∉ S, d j ≥ d i` (Section 3, line 137). -/
noncomputable def literalAlg2MinStep {V : Type*} (N : GMCPNetwork V)
    (S : Finset V) (d : V → ℝ≥0∞) (i : V) : Finset V × (V → ℝ≥0∞) := by
  classical
  exact (insert i S,
    fun j ↦
      if N.graph.Adj i j ∧ d j < (N.loss i j : ℝ≥0∞) * min (N.cap i j : ℝ≥0∞) (d i)
      then (N.loss i j : ℝ≥0∞) * min (N.cap i j : ℝ≥0∞) (d i)
      else d j)

/-- **Counterexample to Section 3, lines 123 & 137 (`arXiv:2312.05881`)**: on the 3-node path
`0 → 1 → 2` (`minSelectionCounterexampleNet`), the true optimal flow is `N.optFlow 2 = 10`, yet
for **every** valid 3-step execution choosing an unsettled node with minimum label `d(i) =
min {d(j) : j ∉ S}` (regardless of tie-breaking), the final sink label is `d₃ 2 = 0 < 10`. -/
theorem counterexample_alg2_min_selection_fails :
    let N := minSelectionCounterexampleNet
    N.optFlow N.sink = 10 ∧
    ∀ (i₁ i₂ i₃ : Fin 3),
      let S₀ : Finset (Fin 3) := ∅
      let d₀ : Fin 3 → ℝ≥0∞ := fun v ↦ if v = N.source then ⊤ else 0
      (i₁ ∉ S₀ ∧ ∀ j ∉ S₀, d₀ i₁ ≤ d₀ j) →
      let p₁ := literalAlg2MinStep N S₀ d₀ i₁
      (i₂ ∉ p₁.1 ∧ ∀ j ∉ p₁.1, p₁.2 i₂ ≤ p₁.2 j) →
      let p₂ := literalAlg2MinStep N p₁.1 p₁.2 i₂
      (i₃ ∉ p₂.1 ∧ ∀ j ∉ p₂.1, p₂.2 i₃ ≤ p₂.2 j) →
      let p₃ := literalAlg2MinStep N p₂.1 p₂.2 i₃
      p₃.2 N.sink = 0 ∧ p₃.2 N.sink < N.optFlow N.sink := by
  intro N
  have h01 : N.graph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : N.graph.Adj 1 2 := Or.inr ⟨rfl, rfl⟩
  have hopt_sink : N.optFlow N.sink = 10 := by
    let p : ArrowWalk N.graph.AdjHom N.source N.sink :=
      ((ArrowWalk.nil (Q := N.graph.AdjHom) (0 : Fin 3)).cons ⟨h01⟩).cons ⟨h12⟩
    have hp : N.walkFlow p = 10 := by
      simp [p, N, minSelectionCounterexampleNet]
    have hge : (10 : ℝ≥0∞) ≤ N.optFlow N.sink := hp ▸ N.walkFlow_le_optFlow p
    let d : Fin 3 → ℝ≥0∞ := fun v ↦
      match v with
      | ⟨0, _⟩ => ⊤
      | ⟨1, _⟩ => 10
      | ⟨2, _⟩ => 10
    have hcond : N.SatisfiesOptCond d := N.satisfiesOptCond_iff.mpr fun {i j} hij ↦ by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [d, N, minSelectionCounterexampleNet]
    exact le_antisymm (N.optFlow_le_of_satisfiesOptCond rfl hcond N.sink) hge
  refine ⟨hopt_sink, ?_⟩
  intro i₁ i₂ i₃ S₀ d₀ ⟨_, hmin₁⟩ p₁ ⟨hi₂, hmin₂⟩ p₂ ⟨hi₃, hmin₃⟩ p₃
  -- Since `d₀ 1 = 0`, any minimizer `i₁` must have `d₀ i₁ = 0`, hence `i₁ ≠ 0`.
  have hi₁_ne0 : i₁ ≠ 0 := by
    intro h
    subst h
    have hle := hmin₁ 1 (by simp [S₀])
    simp [d₀, N, minSelectionCounterexampleNet] at hle
  have hd₁_eq : p₁.2 = d₀ := by
    ext v
    have hdi₁ : d₀ i₁ = 0 := by simp [d₀, hi₁_ne0, N, minSelectionCounterexampleNet]
    simp [p₁, literalAlg2MinStep, hdi₁]
  have hp₁_S : p₁.1 = {i₁} := by simp [p₁, literalAlg2MinStep, S₀]
  have hi₂_ne0 : i₂ ≠ 0 := by
    intro h
    subst h
    -- The other vertex of `{1, 2}` is not in `{i₁}` and still has label `0`.
    have hex : ∃ k : Fin 3, k ≠ 0 ∧ k ≠ i₁ := by
      fin_cases i₁
      · exact (hi₁_ne0 rfl).elim
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
    obtain ⟨k, hk0, hki₁⟩ := hex
    have hk_not : k ∉ p₁.1 := by simp [hp₁_S, hki₁]
    have hle := hmin₂ k hk_not
    rw [hd₁_eq] at hle
    simp [d₀, hk0, N, minSelectionCounterexampleNet] at hle
  have hd₂_eq : p₂.2 = d₀ := by
    ext v
    have hdi₂ : p₁.2 i₂ = 0 := by rw [hd₁_eq]; simp [d₀, hi₂_ne0, N, minSelectionCounterexampleNet]
    simp [p₂, literalAlg2MinStep, hdi₂, hd₁_eq]
  have hi₂_ne_i₁ : i₂ ≠ i₁ := by
    intro h
    exact hi₂ (by simp [hp₁_S, h])
  have hi₃_eq0 : i₃ = 0 := by
    have hnot1 : i₃ ≠ i₁ := fun h ↦ hi₃ (by simp [p₂, literalAlg2MinStep, hp₁_S, h])
    have hnot2 : i₃ ≠ i₂ := fun h ↦ hi₃ (by simp [p₂, literalAlg2MinStep, hp₁_S, h])
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> simp_all
  have hp₃_sink : p₃.2 N.sink = 0 := by
    have hnotadj : ¬N.graph.Adj 0 2 := by simp [N, minSelectionCounterexampleNet]
    simp [p₃, literalAlg2MinStep, hi₃_eq0, hd₂_eq, d₀, N, minSelectionCounterexampleNet]
  refine ⟨hp₃_sink, ?_⟩
  rw [hp₃_sink, hopt_sink]
  norm_num

end Papers.arxiv_2312_05881
