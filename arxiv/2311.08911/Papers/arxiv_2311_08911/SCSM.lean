module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Zhang, Dengji Zhao, Junyu Zhang,
   Sizhe Gu, "Connection Incentives in Cost Sharing Mechanisms with Budgets", arXiv:2311.08911,
   https://arxiv.org/abs/2311.08911. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08911.Model
public import Papers.arxiv_2311_08911.TreeEquivalence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith

/-!
# Saving-based Cost Sharing Mechanism (SCSM) and Its Properties

This module formalizes Section 5 (`\label{csm-lb}`, `main.tex:533-835`) of
Zhang, Zhao, Zhang, and Gu, *Connection Incentives in Cost Sharing Mechanisms with Budgets*
(`arXiv:2311.08911`): Algorithm 2 (`g^*`), Algorithm 3 (SCSM), Theorems 6–9, and the tree
savings-sharing equivalence (`main.tex:647`).

## Main definitions

* `Papers.arxiv_2311_08911.BudgetReachable`: inductive budget-feasible reachability from the
  source `s = none` inside a node subset `S ⊆ V`.
* `Papers.arxiv_2311_08911.selectionFunctionWith`, `Papers.arxiv_2311_08911.selectionFunction`:
  **Algorithm 2** (`\label{select}`, `main.tex:539-569`), the greedy node selection function
  `g^*(θ', S)` (parameterized by an arbitrary minimum-weight tie-breaker).
* `Papers.arxiv_2311_08911.scsmNodeSelect`, `Papers.arxiv_2311_08911.scsmValue`,
  `Papers.arxiv_2311_08911.scsmGame`, `Papers.arxiv_2311_08911.scsmSavingShare`,
  `Papers.arxiv_2311_08911.scsmCostShare`, `Papers.arxiv_2311_08911.scsmEdgeSelect`,
  `Papers.arxiv_2311_08911.scsmMechanism`:
  **Algorithm 3** (`\label{budget}`,
  `main.tex:571-611`).
* `Papers.arxiv_2311_08911.treeAncestors`, `Papers.arxiv_2311_08911.treeParentEdge`,
  `Papers.arxiv_2311_08911.treeSavingsCostShare`: ancestor-savings sharing rule on trees
  (`main.tex:642-649`).

## Main results

* `Papers.arxiv_2311_08911.mem_selectionFunctionWith_iff`,
  `Papers.arxiv_2311_08911.selectionFunctionWith_eq`: Algorithm 2 is tie-breaking invariant and
  computes exact `BudgetReachable` reachability.
* `Papers.arxiv_2311_08911.scsmMechanism_isTruthful`: **Theorem 6** (`\label{truthful11}`,
  `main.tex:653-656`) — SCSM satisfies truthfulness.
* `Papers.arxiv_2311_08911.scsmMechanism_isBudgetFeasible`: **Theorem 7** (`main.tex:750-753`)
  — SCSM satisfies budget feasibility.
* `Papers.arxiv_2311_08911.scsmMechanism_isBudgetBalanced`: **Theorem 8** (`main.tex:771-774`)
  — SCSM satisfies budget balance.
* `Papers.arxiv_2311_08911.scsmMechanism_satisfiesCostMonotonicity`: **Theorem 9**
  (`main.tex:804-807`) — SCSM satisfies cost monotonicity.
* `Papers.arxiv_2311_08911.scsmCostShare_eq_treeSavings_on_tree`: tree equivalence of SCSM
  with ancestor savings sharing (`main.tex:647`).
-/

public section

namespace Papers.arxiv_2311_08911

open Cslib.GameTheory

/-! ## Algorithm 2: Selection Function `g^*(θ', S)` and Budget Reachability -/

section SelectionFunction

variable {V : Type*}

/-- Vertex `u ∈ Option V` is **budget-reachable** from the source `none` inside `S ⊆ V` if there
is a path `none = v_0, v_1, ..., v_k = u` in `G` with `v_1, ..., v_k ∈ S` such that every step
`(v_{t-1}, v_t)` has edge cost at most `B v_t`. -/
inductive BudgetReachable (G : SimpleGraph (Option V)) (c : Sym2 (Option V) → ℝ)
    (B : V → ℝ) (S : Finset V) : Option V → Prop
  | source : BudgetReachable G c B S none
  | step {u : Option V} {v : V} :
      BudgetReachable G c B S u → v ∈ S → G.Adj u (some v) → c s(u, some v) ≤ B v →
      BudgetReachable G c B S (some v)

theorem BudgetReachable.mem_of_some {G : SimpleGraph (Option V)} {c : Sym2 (Option V) → ℝ}
    {B : V → ℝ} {S : Finset V} {v : V} (h : BudgetReachable G c B S (some v)) : v ∈ S := by
  cases h with
  | step _ hv _ _ => exact hv

theorem BudgetReachable.mono_set {G : SimpleGraph (Option V)} {c : Sym2 (Option V) → ℝ}
    {B : V → ℝ} {S T : Finset V} (hST : S ⊆ T) {u : Option V}
    (h : BudgetReachable G c B S u) : BudgetReachable G c B T u := by
  induction h with
  | source => exact .source
  | step _ hv hadj hcost ih => exact .step ih (hST hv) hadj hcost

theorem BudgetReachable.mono_graph {G₁ G₂ : SimpleGraph (Option V)} {c : Sym2 (Option V) → ℝ}
    {B : V → ℝ} {S : Finset V} (hG : G₁ ≤ G₂) {u : Option V}
    (h : BudgetReachable G₁ c B S u) : BudgetReachable G₂ c B S u := by
  induction h with
  | source => exact .source
  | step _ hv hadj hcost ih => exact .step ih hv (hG hadj) hcost

theorem BudgetReachable.mono_cost {G : SimpleGraph (Option V)} {c₁ c₂ : Sym2 (Option V) → ℝ}
    {B : V → ℝ} {S : Finset V} (hc : ∀ e, c₁ e ≤ c₂ e) {u : Option V}
    (h : BudgetReachable G c₂ B S u) : BudgetReachable G c₁ B S u := by
  induction h with
  | source => exact .source
  | step _ hv hadj hcost ih => exact .step ih hv hadj ((hc _).trans hcost)

theorem BudgetReachable.congr_graph {G₁ G₂ : SimpleGraph (Option V)} {c : Sym2 (Option V) → ℝ}
    {B : V → ℝ} {S : Finset V}
    (heq : ∀ u ∈ withSource S, ∀ v ∈ withSource S, G₁.Adj u v ↔ G₂.Adj u v) {u : Option V}
    (h : BudgetReachable G₁ c B S u) : BudgetReachable G₂ c B S u := by
  have hmem : ∀ x, BudgetReachable G₁ c B S x → x ∈ withSource S := by
    intro x hx
    cases hx with
    | source => exact none_mem_withSource S
    | step _ hv _ _ => exact (some_mem_withSource_iff S _).mpr hv
  induction h with
  | source => exact .source
  | step hu hv hadj hcost ih =>
    exact .step ih hv ((heq _ (hmem _ hu) _ ((some_mem_withSource_iff S _).mpr hv)).mp hadj) hcost

theorem BudgetReachable.congr_cost {G : SimpleGraph (Option V)} {c₁ c₂ : Sym2 (Option V) → ℝ}
    {B : V → ℝ} {S : Finset V}
    (heq : ∀ u ∈ withSource S, ∀ v ∈ withSource S, G.Adj u v → c₁ s(u, v) = c₂ s(u, v))
    {u : Option V} (h : BudgetReachable G c₁ B S u) : BudgetReachable G c₂ B S u := by
  have hmem : ∀ x, BudgetReachable G c₁ B S x → x ∈ withSource S := by
    intro x hx
    cases hx with
    | source => exact none_mem_withSource S
    | step _ hv _ _ => exact (some_mem_withSource_iff S _).mpr hv
  induction h with
  | source => exact .source
  | step hu hv hadj hcost ih =>
    rw [heq _ (hmem _ hu) _ ((some_mem_withSource_iff S _).mpr hv) hadj] at hcost
    exact .step ih hv hadj hcost

/-- Cut edges `{(p, q) | p ∈ N ∪ {s}, q ∈ S \ N, (p, q) ∈ E}` considered by Algorithm 2
(`main.tex:552,558`). -/
noncomputable def cutEdges [DecidableEq V] (G : SimpleGraph (Option V)) (S N : Finset V) :
    Finset (Option V × V) := by
  classical
  exact ((withSource N) ×ˢ (S \ N)).filter fun p ↦ G.Adj p.1 (some p.2)

theorem mem_cutEdges_iff [DecidableEq V] {G : SimpleGraph (Option V)} {S N : Finset V}
    {p : Option V × V} :
    p ∈ cutEdges G S N ↔ p.1 ∈ withSource N ∧ p.2 ∈ S \ N ∧ G.Adj p.1 (some p.2) := by
  classical
  simp [cutEdges, and_assoc]

/-- The while-loop of **Algorithm 2** (`\label{select}`, `main.tex:553-566`), parameterized by an
arbitrary minimum-weight edge tie-breaker `pickMin`. -/
noncomputable def selectionFunctionLoop [DecidableEq V] (G : SimpleGraph (Option V))
    (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (S : Finset V)
    (pickMin : ∀ (Ehat : Finset (Option V × V)), Ehat.Nonempty →
      {p : Option V × V // p ∈ Ehat ∧ ∀ q ∈ Ehat, c s(p.1, some p.2) ≤ c s(q.1, some q.2)})
    (N : Finset V) (Ehat : Finset (Option V × V)) (hEhat : Ehat ⊆ cutEdges G S N) : Finset V := by
  classical
  exact if hne : Ehat.Nonempty then
    let p := (pickMin Ehat hne).1
    if c s(p.1, some p.2) ≤ B p.2 then
      selectionFunctionLoop G c B S pickMin (insert p.2 N) (cutEdges G S (insert p.2 N))
        Finset.Subset.rfl
    else
      selectionFunctionLoop G c B S pickMin N (Ehat.erase p)
        ((Finset.erase_subset p Ehat).trans hEhat)
  else N
termination_by ((S \ N).card, Ehat.card)
decreasing_by
  · apply Prod.Lex.left
    have hp_mem : p ∈ Ehat := (pickMin Ehat hne).2.1
    have hp2 : p.2 ∈ S \ N := (mem_cutEdges_iff.mp (hEhat hp_mem)).2.1
    have hsub : S \ insert p.2 N ⊂ S \ N := by
      rw [Finset.ssubset_iff_of_subset
        (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert p.2 N))]
      exact ⟨p.2, hp2, by simp⟩
    exact Finset.card_lt_card hsub
  · apply Prod.Lex.right
    exact Finset.card_erase_lt_of_mem (pickMin Ehat hne).2.1

/-- **Algorithm 2** (`\label{select}`, `main.tex:539-569`) with an explicit minimum-weight
tie-breaker `pickMin`. -/
noncomputable def selectionFunctionWith [DecidableEq V] (G : SimpleGraph (Option V))
    (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (S : Finset V)
    (pickMin : ∀ (Ehat : Finset (Option V × V)), Ehat.Nonempty →
      {p : Option V × V // p ∈ Ehat ∧ ∀ q ∈ Ehat, c s(p.1, some p.2) ≤ c s(q.1, some q.2)}) :
    Finset V :=
  selectionFunctionLoop G c B S pickMin ∅ (cutEdges G S ∅) Finset.Subset.rfl

private theorem selectionFunctionLoop_spec [DecidableEq V] (G : SimpleGraph (Option V))
    (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (S : Finset V)
    (pickMin : ∀ (Ehat : Finset (Option V × V)), Ehat.Nonempty →
      {p : Option V × V // p ∈ Ehat ∧ ∀ q ∈ Ehat, c s(p.1, some p.2) ≤ c s(q.1, some q.2)})
    (N : Finset V) (Ehat : Finset (Option V × V)) (hEhat : Ehat ⊆ cutEdges G S N)
    (hN_reach : ∀ j ∈ N, BudgetReachable G c B S (some j))
    (hEhat_aff : ∀ p ∈ cutEdges G S N, c s(p.1, some p.2) ≤ B p.2 → p ∈ Ehat) :
    ∀ j : V, j ∈ selectionFunctionLoop G c B S pickMin N Ehat hEhat ↔
      BudgetReachable G c B S (some j) := by
  classical
  rw [selectionFunctionLoop]
  by_cases hne : Ehat.Nonempty
  · simp only [hne, ↓reduceDIte]
    set p := (pickMin Ehat hne).1
    split_ifs with haff
    · have hp_mem : p ∈ Ehat := (pickMin Ehat hne).2.1
      obtain ⟨hp1_ws, hp2_sdiff, hp_adj⟩ := mem_cutEdges_iff.mp (hEhat hp_mem)
      have hp1_reach : BudgetReachable G c B S p.1 := by
        cases h : p.1 with
        | none => exact .source
        | some k => exact hN_reach k ((some_mem_withSource_iff N k).mp (h ▸ hp1_ws))
      have hp2_reach : BudgetReachable G c B S (some p.2) :=
        .step hp1_reach (Finset.mem_sdiff.mp hp2_sdiff).1 hp_adj haff
      have hN'_reach : ∀ j ∈ insert p.2 N, BudgetReachable G c B S (some j) := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjN
        · exact hp2_reach
        · exact hN_reach j hjN
      exact selectionFunctionLoop_spec G c B S pickMin (insert p.2 N) (cutEdges G S (insert p.2 N))
        Finset.Subset.rfl hN'_reach (fun _ hp _ ↦ hp)
    · have hEhat'_aff : ∀ q ∈ cutEdges G S N, c s(q.1, some q.2) ≤ B q.2 → q ∈ Ehat.erase p := by
        intro q hq_cut hq_aff
        refine Finset.mem_erase.mpr ⟨?_, hEhat_aff q hq_cut hq_aff⟩
        intro hqp
        subst hqp
        exact haff hq_aff
      exact selectionFunctionLoop_spec G c B S pickMin N (Ehat.erase p)
        ((Finset.erase_subset p Ehat).trans hEhat) hN_reach hEhat'_aff
  · simp only [hne, ↓reduceDIte]
    intro j
    refine ⟨hN_reach j, fun hj ↦ ?_⟩
    have hall : ∀ u : Option V, BudgetReachable G c B S u → u ∈ withSource N := by
      intro u hu
      induction hu with
      | source => exact none_mem_withSource N
      | @step a b _ hb hadj hcost ih =>
        by_cases hbN : b ∈ N
        · exact (some_mem_withSource_iff N b).mpr hbN
        · have hab_cut : (a, b) ∈ cutEdges G S N :=
            mem_cutEdges_iff.mpr ⟨ih, Finset.mem_sdiff.mpr ⟨hb, hbN⟩, hadj⟩
          exact (hne ⟨(a, b), hEhat_aff (a, b) hab_cut hcost⟩).elim
    exact (some_mem_withSource_iff N j).mp (hall (some j) hj)
termination_by ((S \ N).card, Ehat.card)
decreasing_by
  · apply Prod.Lex.left
    have hp_mem : p ∈ Ehat := (pickMin Ehat hne).2.1
    have hp2 : p.2 ∈ S \ N := (mem_cutEdges_iff.mp (hEhat hp_mem)).2.1
    have hsub : S \ insert p.2 N ⊂ S \ N := by
      rw [Finset.ssubset_iff_of_subset
        (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert p.2 N))]
      exact ⟨p.2, hp2, by simp⟩
    exact Finset.card_lt_card hsub
  · apply Prod.Lex.right
    exact Finset.card_erase_lt_of_mem (pickMin Ehat hne).2.1

/-- **Correctness & tie-breaking invariance of Algorithm 2**: for any minimum-weight edge selector
`pickMin`, `selectionFunctionWith G c B S pickMin` contains exactly the nodes budget-reachable
from the source `s` inside `S`. -/
theorem mem_selectionFunctionWith_iff [DecidableEq V] (G : SimpleGraph (Option V))
    (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (S : Finset V)
    (pickMin : ∀ (Ehat : Finset (Option V × V)), Ehat.Nonempty →
      {p : Option V × V // p ∈ Ehat ∧ ∀ q ∈ Ehat, c s(p.1, some p.2) ≤ c s(q.1, some q.2)})
    (j : V) :
    j ∈ selectionFunctionWith G c B S pickMin ↔ BudgetReachable G c B S (some j) :=
  selectionFunctionLoop_spec G c B S pickMin ∅ (cutEdges G S ∅) Finset.Subset.rfl
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) (fun _ hp _ ↦ hp) j

/-- Algorithm 2 is completely independent of how minimum-weight ties are broken. -/
theorem selectionFunctionWith_eq [DecidableEq V] (G : SimpleGraph (Option V))
    (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (S : Finset V)
    (pick₁ pick₂ : ∀ (Ehat : Finset (Option V × V)), Ehat.Nonempty →
      {p : Option V × V // p ∈ Ehat ∧ ∀ q ∈ Ehat, c s(p.1, some p.2) ≤ c s(q.1, some q.2)}) :
    selectionFunctionWith G c B S pick₁ = selectionFunctionWith G c B S pick₂ := by
  ext j
  rw [mem_selectionFunctionWith_iff, mem_selectionFunctionWith_iff]

/-- **Algorithm 2** (`\label{select}`, `main.tex:539-569`): the canonical selection function
`g^*(θ', S)` (instantiated with `Finset.exists_min_image`). -/
noncomputable def selectionFunction [DecidableEq V] (G : SimpleGraph (Option V))
    (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (S : Finset V) : Finset V :=
  selectionFunctionWith G c B S fun Ehat hne ↦
    let h := Finset.exists_min_image Ehat (fun p : Option V × V ↦ c s(p.1, some p.2)) hne
    ⟨h.choose, h.choose_spec⟩

@[simp]
theorem mem_selectionFunction_iff [DecidableEq V] (G : SimpleGraph (Option V))
    (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (S : Finset V) (j : V) :
    j ∈ selectionFunction G c B S ↔ BudgetReachable G c B S (some j) :=
  mem_selectionFunctionWith_iff G c B S _ j

theorem selectionFunction_subset [DecidableEq V] (G : SimpleGraph (Option V))
    (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (S : Finset V) :
    selectionFunction G c B S ⊆ S :=
  fun _ hj ↦ ((mem_selectionFunction_iff G c B S _).mp hj).mem_of_some

@[simp]
theorem selectionFunction_empty [DecidableEq V] (G : SimpleGraph (Option V))
    (c : Sym2 (Option V) → ℝ) (B : V → ℝ) :
    selectionFunction G c B ∅ = ∅ :=
  Finset.subset_empty.mp (selectionFunction_subset G c B ∅)

theorem selectionFunction_mono_set [DecidableEq V] (G : SimpleGraph (Option V))
    (c : Sym2 (Option V) → ℝ) (B : V → ℝ) {S T : Finset V} (hST : S ⊆ T) :
    selectionFunction G c B S ⊆ selectionFunction G c B T :=
  fun _ hj ↦ (mem_selectionFunction_iff G c B T _).mpr
    (((mem_selectionFunction_iff G c B S _).mp hj).mono_set hST)

theorem selectionFunction_mono_graph [DecidableEq V] {G₁ G₂ : SimpleGraph (Option V)}
    (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (S : Finset V) (hG : G₁ ≤ G₂) :
    selectionFunction G₁ c B S ⊆ selectionFunction G₂ c B S :=
  fun _ hj ↦ (mem_selectionFunction_iff G₂ c B S _).mpr
    (((mem_selectionFunction_iff G₁ c B S _).mp hj).mono_graph hG)

theorem selectionFunction_mono_cost [DecidableEq V] (G : SimpleGraph (Option V))
    {c₁ c₂ : Sym2 (Option V) → ℝ} (B : V → ℝ) (S : Finset V) (hc : ∀ e, c₁ e ≤ c₂ e) :
    selectionFunction G c₂ B S ⊆ selectionFunction G c₁ B S :=
  fun _ hj ↦ (mem_selectionFunction_iff G c₁ B S _).mpr
    (((mem_selectionFunction_iff G c₂ B S _).mp hj).mono_cost hc)

theorem budgetReachable_self [DecidableEq V] (G : SimpleGraph (Option V))
    (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (S : Finset V) {u : Option V}
    (hu : BudgetReachable G c B S u) :
    BudgetReachable G c B (selectionFunction G c B S) u := by
  induction hu with
  | source => exact .source
  | @step a b ha hb hadj hcost ih =>
    have hb' : b ∈ selectionFunction G c B S :=
      (mem_selectionFunction_iff G c B S b).mpr (.step ha hb hadj hcost)
    exact .step ih hb' hadj hcost

@[simp]
theorem selectionFunction_idempotent [DecidableEq V] (G : SimpleGraph (Option V))
    (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (S : Finset V) :
    selectionFunction G c B (selectionFunction G c B S) = selectionFunction G c B S := by
  ext j
  rw [mem_selectionFunction_iff, mem_selectionFunction_iff]
  exact ⟨fun h ↦ h.mono_set (selectionFunction_subset G c B S), budgetReachable_self G c B S⟩

/-- Every set returned by Algorithm 2 induces a connected subgraph with the source `s = none`. -/
theorem inducedOn_selectionFunction_connected [DecidableEq V] (G : SimpleGraph (Option V))
    (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (S : Finset V) :
    (inducedOn G (selectionFunction G c B S)).Connected := by
  set S' := selectionFunction G c B S
  have hreach_src : ∀ u : Option V, BudgetReachable G c B S' u →
      ∃ hu : u ∈ withSource S',
        (inducedOn G S').Reachable ⟨none, none_mem_withSource S'⟩ ⟨u, hu⟩ := by
    intro u hu
    induction hu with
    | source => exact ⟨none_mem_withSource S', SimpleGraph.Reachable.refl _⟩
    | @step a b _ hb hadj _ ih =>
      obtain ⟨ha_ws, hreach_a⟩ := ih
      have hb_ws : some b ∈ withSource S' := (some_mem_withSource_iff S' b).mpr hb
      have hadj' : (inducedOn G S').Adj ⟨a, ha_ws⟩ ⟨some b, hb_ws⟩ := hadj
      exact ⟨hb_ws, hreach_a.trans hadj'.reachable⟩
  have hne : Nonempty {u : Option V // u ∈ withSource S'} := ⟨⟨none, none_mem_withSource S'⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  have hx : (inducedOn G S').Reachable ⟨none, none_mem_withSource S'⟩ x := by
    cases h : x.1 with
    | none =>
      have : x = ⟨none, none_mem_withSource S'⟩ := Subtype.ext h
      rw [this]
    | some i =>
      have hi : BudgetReachable G c B S' (some i) :=
        (mem_selectionFunction_iff G c B S' i).mp
          ((selectionFunction_idempotent G c B S).symm ▸
            ((some_mem_withSource_iff S' i).mp (h ▸ x.2)))
      obtain ⟨hi_ws, hreach⟩ := hreach_src (some i) hi
      have : x = ⟨some i, hi_ws⟩ := Subtype.ext h
      rwa [this]
  have hy : (inducedOn G S').Reachable ⟨none, none_mem_withSource S'⟩ y := by
    cases h : y.1 with
    | none =>
      have : y = ⟨none, none_mem_withSource S'⟩ := Subtype.ext h
      rw [this]
    | some i =>
      have hi : BudgetReachable G c B S' (some i) :=
        (mem_selectionFunction_iff G c B S' i).mp
          ((selectionFunction_idempotent G c B S).symm ▸
            ((some_mem_withSource_iff S' i).mp (h ▸ y.2)))
      obtain ⟨hi_ws, hreach⟩ := hreach_src (some i) hi
      have : y = ⟨some i, hi_ws⟩ := Subtype.ext h
      rwa [this]
  exact hx.symm.trans hy

/-- Extracting a budget-feasible boundary edge leaving `withSource A` into `T \ A` from a
`BudgetReachable` witness inside `T`. -/
private theorem exists_budget_boundary [DecidableEq V] {G : SimpleGraph (Option V)}
    {c : Sym2 (Option V) → ℝ} {B : V → ℝ} {A T : Finset V} {u : Option V}
    (hreach : BudgetReachable G c B T u) (hu : u ∉ withSource A) :
    ∃ p ∈ withSource A, ∃ w ∈ T \ A, G.Adj p (some w) ∧ c s(p, some w) ≤ B w := by
  induction hreach with
  | source => exact (hu (none_mem_withSource A)).elim
  | @step a b _ hb hadj hcost ih =>
    by_cases ha : a ∈ withSource A
    · have hbA : b ∉ A := fun h ↦ hu ((some_mem_withSource_iff A b).mpr h)
      exact ⟨a, ha, b, Finset.mem_sdiff.mpr ⟨hb, hbA⟩, hadj, hcost⟩
    · exact ih ha

/-- **Master savings-monotonicity lemma**: if `A ⊆ T`, `G[A ∪ {s}]` is connected, and every node
in `T` is budget-reachable inside `T`, then extending `A` to `T` weakly increases the total
savings `∑_{i ∈ ·} B_i - C(·)`. -/
theorem scsmPotential_mono_of_budgetReachable {G : SimpleGraph (Option V)}
    {c : Sym2 (Option V) → ℝ} {B : V → ℝ} {A T : Finset V} (hAT : A ⊆ T)
    (hconnA : (inducedOn G A).Connected)
    (hT : ∀ v ∈ T, BudgetReachable G c B T (some v)) :
    (∑ i ∈ A, B i - mstWeight G c A) ≤ ∑ i ∈ T, B i - mstWeight G c T := by
  classical
  suffices ∀ n : ℕ, ∀ A : Finset V, (T \ A).card = n → A ⊆ T → (inducedOn G A).Connected →
      (∑ i ∈ A, B i - mstWeight G c A) ≤ ∑ i ∈ T, B i - mstWeight G c T from
    this (T \ A).card A rfl hAT hconnA
  intro n
  induction n with
  | zero =>
    intro A hcard hAT' _
    have hdiff : T \ A = ∅ := Finset.card_eq_zero.mp hcard
    have heq : A = T := Finset.Subset.antisymm hAT' (Finset.sdiff_eq_empty_iff_subset.mp hdiff)
    rw [heq]
  | succ k ih =>
    intro A hcard hAT' hconnA'
    have hne : (T \ A).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hxT, hxA⟩ := Finset.mem_sdiff.mp hx
    have hx_ws : some x ∉ withSource A := by simpa [some_mem_withSource_iff] using hxA
    obtain ⟨p, hp, w, hw, hadj, hcost⟩ := exists_budget_boundary (hT x hxT) hx_ws
    obtain ⟨hwT, hwA⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hconn', hmst'⟩ := mstWeight_insert_le (c := c) hconnA' hwA hp hadj
    have hsub' : insert w A ⊆ T := Finset.insert_subset hwT hAT'
    have hcard' : (T \ insert w A).card = k := by
      have heq : T \ insert w A = (T \ A).erase w := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      rw [heq, Finset.card_erase_of_mem hw, hcard]
      omega
    have hstep : (∑ i ∈ A, B i - mstWeight G c A) ≤
        ∑ i ∈ insert w A, B i - mstWeight G c (insert w A) := by
      rw [Finset.sum_insert hwA]
      linarith
    exact hstep.trans (ih (insert w A) hcard' hsub' hconn')

end SelectionFunction

/-! ## Algorithm 3: Saving-based Cost Sharing Mechanism (SCSM) and Theorems 6–9 -/

section SCSMValue

variable {V : Type*} [DecidableEq V]

/-- Coalitional savings value `v(S) = ∑_{i ∈ S'} B_i - C(S')` where `S' = g^*(θ', S)`
(Algorithm 3, Equation `\label{sss}`, `main.tex:584-590`). -/
noncomputable def scsmValue (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (θ' : ReportProfile V)
    (S : Finset V) : ℝ :=
  let S' := selectionFunction (inducedGraph θ') c B S
  (∑ i ∈ S', B i) - mstWeight (inducedGraph θ') c S'

theorem scsmValue_eq (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (θ' : ReportProfile V) (S : Finset V) :
    scsmValue c B θ' S =
      (∑ i ∈ selectionFunction (inducedGraph θ') c B S, B i) -
        mstWeight (inducedGraph θ') c (selectionFunction (inducedGraph θ') c B S) := by
  rfl

@[simp]
theorem scsmValue_empty (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (θ' : ReportProfile V) :
    scsmValue c B θ' ∅ = 0 := by
  simp [scsmValue]

/-- The cooperative savings game `v` underlying SCSM on report profile `θ'`. -/
noncomputable def scsmGame (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (θ' : ReportProfile V) :
    CostSharingGame V where
  cost S := scsmValue c B θ' S
  cost_empty := scsmValue_empty c B θ'

theorem scsmGame_cost (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (θ' : ReportProfile V)
    (S : Finset V) :
    (scsmGame c B θ').cost S = scsmValue c B θ' S := by
  rfl

/-- `scsmValue` is monotone in the coalition `S ⊆ T`. -/
theorem scsmValue_mono (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (θ' : ReportProfile V)
    {S T : Finset V} (hST : S ⊆ T) :
    scsmValue c B θ' S ≤ scsmValue c B θ' T := by
  let G := inducedGraph θ'
  exact scsmPotential_mono_of_budgetReachable (selectionFunction_mono_set G c B hST)
    (inducedOn_selectionFunction_connected G c B S)
    (fun v hv ↦ budgetReachable_self G c B T ((mem_selectionFunction_iff G c B T v).mp hv))

end SCSMValue

section SCSM

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Nodes selected by SCSM on report profile `θ'`: `g(θ') = g^*(θ', V)` (Algorithm 3, line 1,
`main.tex:582`). -/
noncomputable def scsmNodeSelect (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (θ' : ReportProfile V) :
    Finset V :=
  selectionFunction (inducedGraph θ') c B Finset.univ

theorem scsmNodeSelect_eq (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (θ' : ReportProfile V) :
    scsmNodeSelect c B θ' = selectionFunction (inducedGraph θ') c B Finset.univ := by
  rfl

/-- Saving allocation `φ_i` computed by SCSM (Algorithm 3, Equation `\label{scs1}`,
`main.tex:593-598`). -/
noncomputable def scsmSavingShare (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (θ' : ReportProfile V)
    (i : V) : ℝ :=
  (scsmGame c B θ').shapleyScheme.share (scsmNodeSelect c B θ') i

theorem scsmSavingShare_eq (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (θ' : ReportProfile V) (i : V) :
    scsmSavingShare c B θ' i =
      (scsmGame c B θ').shapleyScheme.share (scsmNodeSelect c B θ') i := by
  rfl

/-- Cost share `x_i(θ')` computed by SCSM (Algorithm 3, Equation `\label{scs2}` and lines 13–15,
`main.tex:600-607`): `B_i - φ_i` for `i ∈ g(θ')`, and `0` for `i ∉ g(θ')`. -/
noncomputable def scsmCostShare (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (θ' : ReportProfile V)
    (i : V) : ℝ :=
  if i ∈ scsmNodeSelect c B θ' then B i - scsmSavingShare c B θ' i else 0

theorem scsmCostShare_of_mem {c : Sym2 (Option V) → ℝ} {B : V → ℝ} {θ' : ReportProfile V}
    {i : V} (hi : i ∈ scsmNodeSelect c B θ') :
    scsmCostShare c B θ' i = B i - scsmSavingShare c B θ' i := by
  simp [scsmCostShare, hi]

theorem scsmCostShare_of_notMem {c : Sym2 (Option V) → ℝ} {B : V → ℝ} {θ' : ReportProfile V}
    {i : V} (hi : i ∉ scsmNodeSelect c B θ') :
    scsmCostShare c B θ' i = 0 := by
  simp [scsmCostShare, hi]

/-- Edges selected by SCSM (Algorithm 3, line 16, `main.tex:608`): an MST of
`G_{θ'}[g(θ') ∪ {s}]`. -/
noncomputable def scsmEdgeSelect (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (θ' : ReportProfile V) :
    Finset (Sym2 (Option V)) :=
  mstEdgeSet (inducedGraph θ') c (scsmNodeSelect c B θ')

/-- **Algorithm 3**: Saving-based Cost Sharing Mechanism (`\label{budget}`, `main.tex:571-611`). -/
noncomputable def scsmMechanism (c : Sym2 (Option V) → ℝ) (_hc : ∀ e, 0 ≤ c e) (B : V → ℝ)
    (_hB : ∀ i, 0 < B i) : CostSharingMechanism V where
  nodeSelect := scsmNodeSelect c B
  edgeSelect := scsmEdgeSelect c B
  costShare := scsmCostShare c B
  edgeSelect_subset θ' := mstEdgeSet_subset (inducedOn_selectionFunction_connected _ _ _ _)
  edgeSelect_connects θ' := mstEdgeSet_connects (inducedOn_selectionFunction_connected _ _ _ _)
  costShare_eq_zero_of_notMem θ' i hi := by simp [scsmCostShare, hi]

@[simp]
theorem scsmMechanism_nodeSelect (c : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e) (B : V → ℝ)
    (hB : ∀ i, 0 < B i) :
    (scsmMechanism c hc B hB).nodeSelect = scsmNodeSelect c B := by
  rfl

@[simp]
theorem scsmMechanism_edgeSelect (c : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e) (B : V → ℝ)
    (hB : ∀ i, 0 < B i) :
    (scsmMechanism c hc B hB).edgeSelect = scsmEdgeSelect c B := by
  rfl

@[simp]
theorem scsmMechanism_costShare (c : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e) (B : V → ℝ)
    (hB : ∀ i, 0 < B i) :
    (scsmMechanism c hc B hB).costShare = scsmCostShare c B := by
  rfl

/-- **Theorem 6** (`\label{truthful11}`, `main.tex:653-656`): the Saving-based Cost Sharing
Mechanism (SCSM) satisfies truthfulness. -/
theorem scsmMechanism_isTruthful (c : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e) (B : V → ℝ)
    (hB : ∀ i, 0 < B i) :
    (scsmMechanism c hc B hB).IsTruthful := by
  intro θ' i θi θi' hsub hi_true hi_mis
  rw [scsmMechanism_nodeSelect] at hi_true hi_mis
  let θ₁ := θ'.update i θi
  let θ₂ := θ'.update i θi'
  let G₁ := inducedGraph θ₁
  let G₂ := inducedGraph θ₂
  let U := scsmNodeSelect c B θ₁
  let W := scsmNodeSelect c B θ₂
  have hG_le : G₂ ≤ G₁ := inducedGraph_le_of_update_subset θ' i hsub
  have hWU : W ⊆ U := selectionFunction_mono_graph c B Finset.univ hG_le
  simp only [scsmMechanism_costShare, scsmCostShare, hi_true, hi_mis, ↓reduceIte]
  suffices hφ : scsmSavingShare c B θ₂ i ≤ scsmSavingShare c B θ₁ i by linarith
  change (scsmGame c B θ₂).shapleyScheme.share W i ≤ (scsmGame c B θ₁).shapleyScheme.share U i
  refine shapleyScheme_share_ge_of_marginal_ge (scsmGame c B θ₁) (scsmGame c B θ₂) hWU hi_mis
    fun S hS ↦ ?_
  have hiS : i ∉ S := fun h ↦ (Finset.mem_erase.mp (hS h)).1 rfl
  have hG_eq_S : ∀ u ∈ withSource S, ∀ v ∈ withSource S, G₁.Adj u v ↔ G₂.Adj u v := by
    intro u hu v hv
    have hui : u ≠ some i := fun h ↦ hiS ((some_mem_withSource_iff S i).mp (h ▸ hu))
    have hvi : v ≠ some i := fun h ↦ hiS ((some_mem_withSource_iff S i).mp (h ▸ hv))
    rw [inducedGraph_update_adj_of_ne θ' i θi hui hvi,
      inducedGraph_update_adj_of_ne θ' i θi' hui hvi]
  -- Step 1: Without `i`, `S` selects the same nodes and value under `θ₁` and `θ₂` (on `S ∩ W`).
  have hsel_eq : selectionFunction G₁ c B S = selectionFunction G₂ c B (S ∩ W) := by
    ext j
    rw [mem_selectionFunction_iff, mem_selectionFunction_iff]
    constructor
    · intro hj₁
      have hj₂ : BudgetReachable G₂ c B S (some j) := hj₁.congr_graph hG_eq_S
      have hsub_W : selectionFunction G₂ c B S ⊆ W :=
        selectionFunction_mono_set G₂ c B (Finset.subset_univ S)
      have hsub_SW : selectionFunction G₂ c B S ⊆ S ∩ W :=
        Finset.subset_inter (selectionFunction_subset G₂ c B S) hsub_W
      exact (budgetReachable_self G₂ c B S hj₂).mono_set hsub_SW
    · intro hj₂
      exact (hj₂.mono_set Finset.inter_subset_left).mono_graph hG_le
  have hval_S : scsmValue c B θ₁ S = scsmValue c B θ₂ (S ∩ W) := by
    simp only [scsmValue]
    change (∑ j ∈ selectionFunction G₁ c B S, B j) - mstWeight G₁ c (selectionFunction G₁ c B S) =
      (∑ j ∈ selectionFunction G₂ c B (S ∩ W), B j) -
        mstWeight G₂ c (selectionFunction G₂ c B (S ∩ W))
    rw [hsel_eq]
    congr 1
    refine mstWeight_congr_graph fun u hu v hv ↦ ?_
    have hsub : selectionFunction G₂ c B (S ∩ W) ⊆ S :=
      (selectionFunction_subset G₂ c B (S ∩ W)).trans Finset.inter_subset_left
    exact hG_eq_S u (withSource_subset_withSource hsub hu) v (withSource_subset_withSource hsub hv)
  -- Step 2: With `i`, `v₂(insert i (S ∩ W)) ≤ v₁(insert i S)` by graph monotonicity + master lemma.
  let A := selectionFunction G₂ c B (insert i (S ∩ W))
  let T := selectionFunction G₁ c B (insert i S)
  have hAT : A ⊆ T :=
    (selectionFunction_mono_graph c B _ hG_le).trans
      (selectionFunction_mono_set G₁ c B (Finset.insert_subset_insert i Finset.inter_subset_left))
  have hconnA₂ : (inducedOn G₂ A).Connected := inducedOn_selectionFunction_connected G₂ c B _
  have hconnA₁ : (inducedOn G₁ A).Connected := hconnA₂.mono (fun _ _ h ↦ hG_le h)
  have hmst_le : mstWeight G₁ c A ≤ mstWeight G₂ c A := mstWeight_mono_graph hG_le hconnA₂
  have hpot := scsmPotential_mono_of_budgetReachable hAT hconnA₁ (c := c) (B := B)
    (fun v hv ↦ budgetReachable_self G₁ c B (insert i S)
      ((mem_selectionFunction_iff G₁ c B (insert i S) v).mp hv))
  have hval_ins : scsmValue c B θ₂ (insert i (S ∩ W)) ≤ scsmValue c B θ₁ (insert i S) := by
    change (∑ j ∈ A, B j) - mstWeight G₂ c A ≤ (∑ j ∈ T, B j) - mstWeight G₁ c T
    linarith
  rw [scsmGame_cost, scsmGame_cost, scsmGame_cost, scsmGame_cost]
  linarith

/-- **Theorem 7** (`main.tex:750-753`): the Saving-based Cost Sharing Mechanism (SCSM) satisfies
budget feasibility. -/
theorem scsmMechanism_isBudgetFeasible (c : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e) (B : V → ℝ)
    (hB : ∀ i, 0 < B i) :
    (scsmMechanism c hc B hB).IsBudgetFeasible B := by
  intro θ' i
  rw [scsmMechanism_costShare, scsmCostShare]
  split_ifs with hi
  · have hφ_nn : 0 ≤ scsmSavingShare c B θ' i := by
      simp only [scsmSavingShare, CostSharingGame.shapleyScheme_share, hi, ↓reduceIte]
      refine Finset.sum_nonneg fun S _ ↦ mul_nonneg (shapleyWeight_nonneg _ _) ?_
      rw [scsmGame_cost, scsmGame_cost]
      linarith [scsmValue_mono c B θ' (Finset.subset_insert i S)]
    linarith
  · exact (hB i).le

/-- **Theorem 8** (`main.tex:771-774`): the Saving-based Cost Sharing Mechanism (SCSM) satisfies
budget balance. -/
theorem scsmMechanism_isBudgetBalanced (c : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e) (B : V → ℝ)
    (hB : ∀ i, 0 < B i) :
    (scsmMechanism c hc B hB).IsBudgetBalanced c := by
  intro θ'
  let U := scsmNodeSelect c B θ'
  have hsum_eq : ∑ i : V, (scsmMechanism c hc B hB).costShare θ' i =
      ∑ i ∈ U, (B i - scsmSavingShare c B θ' i) := by
    rw [scsmMechanism_costShare]
    calc ∑ i : V, scsmCostShare c B θ' i
        = ∑ i ∈ U, scsmCostShare c B θ' i :=
          (Finset.sum_subset (Finset.subset_univ U) fun i _ hi ↦ by
            simp [scsmCostShare, U, hi]).symm
      _ = ∑ i ∈ U, (B i - scsmSavingShare c B θ' i) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [scsmCostShare, U, hi]
  have hbb := (CostSharingScheme.isBudgetBalanced_one_iff _ _).mp
    (scsmGame c B θ').shapleyScheme_isBudgetBalanced U
  have hval_U : (scsmGame c B θ').cost U =
      (∑ i ∈ U, B i) - mstWeight (inducedGraph θ') c U := by
    simp only [scsmGame_cost, scsmValue, U, scsmNodeSelect, selectionFunction_idempotent]
  have hedge : ∑ e ∈ (scsmMechanism c hc B hB).edgeSelect θ', c e =
      mstWeight (inducedGraph θ') c U :=
    sum_mstEdgeSet_eq_mstWeight (inducedOn_selectionFunction_connected _ _ _ _)
  rw [hsum_eq, Finset.sum_sub_distrib, hedge]
  change (∑ i ∈ U, B i) - ∑ i ∈ U, (scsmGame c B θ').shapleyScheme.share U i =
    mstWeight (inducedGraph θ') c U
  rw [hbb, hval_U]
  ring

/-- **Theorem 9** (`main.tex:804-807`): the Saving-based Cost Sharing Mechanism (SCSM) satisfies
cost monotonicity. -/
theorem scsmMechanism_satisfiesCostMonotonicity (B : V → ℝ) (hB : ∀ i, 0 < B i) :
    SatisfiesCostMonotonicity fun c hc ↦ scsmMechanism c hc B hB := by
  intro c c' hc hc' θ' i e he_mem hce hother hi_c hi_c'
  simp only [scsmMechanism_nodeSelect] at hi_c hi_c'
  let G := inducedGraph θ'
  let U := scsmNodeSelect c B θ'
  let W := scsmNodeSelect c' B θ'
  have hi_mem_e : some i ∈ e := (θ'.report (some i)).mem_edge e he_mem
  have hle_cost : ∀ e', c e' ≤ c' e' := by
    intro e'
    by_cases h : e' = e
    · subst h; exact hce
    · rw [hother e' h]
  have hWU : W ⊆ U := selectionFunction_mono_cost G B Finset.univ hle_cost
  simp only [scsmMechanism_costShare, scsmCostShare, hi_c, hi_c', ↓reduceIte]
  suffices hφ : scsmSavingShare c' B θ' i ≤ scsmSavingShare c B θ' i by linarith
  change (scsmGame c' B θ').shapleyScheme.share W i ≤ (scsmGame c B θ').shapleyScheme.share U i
  refine shapleyScheme_share_ge_of_marginal_ge (scsmGame c B θ') (scsmGame c' B θ') hWU hi_c'
    fun S hS ↦ ?_
  have hiS : i ∉ S := fun h ↦ (Finset.mem_erase.mp (hS h)).1 rfl
  have hcost_eq_S : ∀ u ∈ withSource S, ∀ v ∈ withSource S, G.Adj u v →
      c s(u, v) = c' s(u, v) := by
    intro u hu v hv _
    have hne : s(u, v) ≠ e := by
      intro heq
      have hmem : some i ∈ s(u, v) := heq ▸ hi_mem_e
      rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · exact hiS ((some_mem_withSource_iff S i).mp hu)
      · exact hiS ((some_mem_withSource_iff S i).mp hv)
    exact (hother s(u, v) hne).symm
  -- Step 1: Without `i`, `c` and `c'` agree on `G[S ∪ {s}]`, so `v(S) = v'(S ∩ W)`.
  have hsel_eq : selectionFunction G c B S = selectionFunction G c' B (S ∩ W) := by
    ext j
    rw [mem_selectionFunction_iff, mem_selectionFunction_iff]
    constructor
    · intro hj₁
      have hj₂ : BudgetReachable G c' B S (some j) := hj₁.congr_cost hcost_eq_S
      have hsub_W : selectionFunction G c' B S ⊆ W :=
        selectionFunction_mono_set G c' B (Finset.subset_univ S)
      have hsub_SW : selectionFunction G c' B S ⊆ S ∩ W :=
        Finset.subset_inter (selectionFunction_subset G c' B S) hsub_W
      exact (budgetReachable_self G c' B S hj₂).mono_set hsub_SW
    · intro hj₂
      exact (hj₂.mono_set Finset.inter_subset_left).mono_cost hle_cost
  have hval_S : scsmValue c B θ' S = scsmValue c' B θ' (S ∩ W) := by
    simp only [scsmValue]
    change (∑ j ∈ selectionFunction G c B S, B j) - mstWeight G c (selectionFunction G c B S) =
      (∑ j ∈ selectionFunction G c' B (S ∩ W), B j) -
        mstWeight G c' (selectionFunction G c' B (S ∩ W))
    rw [hsel_eq]
    congr 1
    refine mstWeight_congr_cost fun u hu v hv hadj ↦ ?_
    have hsub : selectionFunction G c' B (S ∩ W) ⊆ S :=
      (selectionFunction_subset G c' B (S ∩ W)).trans Finset.inter_subset_left
    exact hcost_eq_S u (withSource_subset_withSource hsub hu)
      v (withSource_subset_withSource hsub hv) hadj
  -- Step 2: With `i`, `v'(insert i (S ∩ W)) ≤ v(insert i S)` by cost monotonicity + master lemma.
  let A := selectionFunction G c' B (insert i (S ∩ W))
  let T := selectionFunction G c B (insert i S)
  have hAT : A ⊆ T :=
    (selectionFunction_mono_cost G B _ hle_cost).trans
      (selectionFunction_mono_set G c B (Finset.insert_subset_insert i Finset.inter_subset_left))
  have hconnA : (inducedOn G A).Connected := inducedOn_selectionFunction_connected G c' B _
  have hmst_le : mstWeight G c A ≤ mstWeight G c' A :=
    mstWeight_mono_cost (fun e' _ ↦ hle_cost e') hconnA
  have hpot := scsmPotential_mono_of_budgetReachable hAT hconnA (c := c) (B := B)
    (fun v hv ↦ budgetReachable_self G c B (insert i S)
      ((mem_selectionFunction_iff G c B (insert i S) v).mp hv))
  have hval_ins : scsmValue c' B θ' (insert i (S ∩ W)) ≤ scsmValue c B θ' (insert i S) := by
    change (∑ j ∈ A, B j) - mstWeight G c' A ≤ (∑ j ∈ T, B j) - mstWeight G c T
    linarith
  rw [scsmGame_cost, scsmGame_cost, scsmGame_cost, scsmGame_cost]
  linarith

end SCSM

/-! ## Section 5 Tree Equivalence: SCSM Equals Ancestor Savings Sharing on Trees -/

section TreeSCSM

variable {V : Type*}

/-- Non-source ancestors of `u ∈ V` in a tree `T` rooted at `none`, including `u` itself. -/
noncomputable def treeAncestors [Fintype V] {T : SimpleGraph (Option V)} (hT : T.IsTree)
    (u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun i : V ↦ some i ∈ (treePath hT (some u)).support

@[simp]
theorem mem_treeAncestors_iff [Fintype V] {T : SimpleGraph (Option V)} (hT : T.IsTree)
    (u i : V) :
    i ∈ treeAncestors hT u ↔ some i ∈ (treePath hT (some u)).support := by
  classical
  simp [treeAncestors]

theorem self_mem_treeAncestors [Fintype V] {T : SimpleGraph (Option V)} (hT : T.IsTree) (u : V) :
    u ∈ treeAncestors hT u :=
  (mem_treeAncestors_iff hT u u).mpr (SimpleGraph.Walk.end_mem_support (treePath hT (some u)))

theorem treeAncestors_nonempty [Fintype V] {T : SimpleGraph (Option V)} (hT : T.IsTree) (u : V) :
    (treeAncestors hT u).Nonempty :=
  ⟨u, self_mem_treeAncestors hT u⟩

/-- The unique parent of `some u` toward the source `none` in a tree `T`. -/
noncomputable def treeParent {T : SimpleGraph (Option V)} (hT : T.IsTree) (u : V) : Option V :=
  match (treePath hT (some u)).reverse with
  | SimpleGraph.Walk.cons (v := p) _ _ => p

theorem treeParent_eq_of_reverse_cons {T : SimpleGraph (Option V)} (hT : T.IsTree) {u : V}
    {p : Option V} {hadj : T.Adj (some u) p} {rest : T.Walk p none}
    (h : (treePath hT (some u)).reverse = SimpleGraph.Walk.cons hadj rest) :
    treeParent hT u = p := by
  simp [treeParent, h]

/-- The unique edge connecting `u` to its parent toward the source `none` in a tree `T`. -/
noncomputable def treeParentEdge {T : SimpleGraph (Option V)} (hT : T.IsTree) (u : V) :
    Sym2 (Option V) :=
  s(treeParent hT u, some u)

theorem treeParentEdge_eq {T : SimpleGraph (Option V)} (hT : T.IsTree) (u : V) :
    treeParentEdge hT u = s(treeParent hT u, some u) := by
  rfl

/-- Ancestor-savings cost share on a tree (`main.tex:642-649`): each selected node `u ∈ g(θ')`
splits its edge-level savings `B_u - c(parent(u), u)` equally among all its non-source ancestors
(including itself), and `x_i(θ') = B_i - φ_i`. -/
noncomputable def treeSavingsCostShare [Fintype V] [DecidableEq V] {T : SimpleGraph (Option V)}
    (hT : T.IsTree) (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (U : Finset V) (i : V) : ℝ :=
  if i ∈ U then
    B i - ∑ u ∈ U.filter (fun u ↦ i ∈ treeAncestors hT u),
      (B u - c (treeParentEdge hT u)) / ((treeAncestors hT u).card : ℝ)
  else 0

theorem treeSavingsCostShare_of_mem [Fintype V] [DecidableEq V] {T : SimpleGraph (Option V)}
    (hT : T.IsTree) (c : Sym2 (Option V) → ℝ) (B : V → ℝ) {U : Finset V} {i : V} (hi : i ∈ U) :
    treeSavingsCostShare hT c B U i =
      B i - ∑ u ∈ U,
        if i ∈ treeAncestors hT u then
          (B u - c (treeParentEdge hT u)) / ((treeAncestors hT u).card : ℝ)
        else 0 := by
  simp [treeSavingsCostShare, hi, Finset.sum_filter]

theorem treeSavingsCostShare_congr_tree [Fintype V] [DecidableEq V]
    {T₁ T₂ : SimpleGraph (Option V)} (h : T₁ = T₂) (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (U : Finset V) (i : V) :
    treeSavingsCostShare hT₁ c B U i = treeSavingsCostShare hT₂ c B U i := by
  subst h
  rfl

private theorem treeParent_adj_and_path {T : SimpleGraph (Option V)} (hT : T.IsTree) (u : V) :
    ∃ (hadj : T.Adj (treeParent hT u) (some u)),
      (treePath hT (some u)).reverse =
        SimpleGraph.Walk.cons hadj.symm (treePath hT (treeParent hT u)).reverse := by
  have hrev_isPath : (treePath hT (some u)).reverse.IsPath :=
    (treePath_isPath hT (some u)).reverse
  cases h : (treePath hT (some u)).reverse with
  | @cons _ p _ hadj rest =>
    have hp : treeParent hT u = p := by simp [treeParent, h]
    subst hp
    have hrest_path : rest.IsPath := by
      rw [h] at hrev_isPath
      exact hrev_isPath.of_cons
    have hrest_eq : rest.reverse = treePath hT (treeParent hT u) :=
      treePath_unique hT hrest_path.reverse
    refine ⟨hadj.symm, ?_⟩
    rw [← hrest_eq, SimpleGraph.Walk.reverse_reverse]

/-- On a tree `T`, `some u` is budget-reachable inside `S` iff all non-source ancestors of `u`
lie in `S` and every ancestor `v` can afford its parent edge `treeParentEdge hT v`. -/
private theorem budgetReachable_iff_on_tree [Fintype V] {T : SimpleGraph (Option V)}
    (hT : T.IsTree) (c : Sym2 (Option V) → ℝ) (B : V → ℝ) (S : Finset V) (u : V) :
    BudgetReachable T c B S (some u) ↔
      treeAncestors hT u ⊆ S ∧ ∀ v ∈ treeAncestors hT u, c (treeParentEdge hT v) ≤ B v := by
  classical
  suffices ∀ n : ℕ, ∀ u : V, (treePath hT (some u)).length = n →
      (BudgetReachable T c B S (some u) ↔
        treeAncestors hT u ⊆ S ∧ ∀ v ∈ treeAncestors hT u, c (treeParentEdge hT v) ≤ B v) from
    this _ u rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hlen
    obtain ⟨hadj, hrev⟩ := treeParent_adj_and_path hT u
    have hlen_p : (treePath hT (treeParent hT u)).length < n := by
      have h1 := congrArg SimpleGraph.Walk.length hrev
      rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_reverse] at h1
      omega
    have hsupp : (treePath hT (some u)).support =
        (treePath hT (treeParent hT u)).support ++ [some u] := by
      have h1 := congrArg (fun w ↦ w.support.reverse) hrev
      simp only [SimpleGraph.Walk.support_reverse, List.reverse_reverse,
        SimpleGraph.Walk.support_cons, List.reverse_cons] at h1
      exact h1
    have hanc_eq : ∀ v : V, v ∈ treeAncestors hT u ↔
        v = u ∨ some v ∈ (treePath hT (treeParent hT u)).support := by
      intro v
      rw [mem_treeAncestors_iff, hsupp, List.mem_append, List.mem_singleton, Option.some.injEq]
      exact or_comm
    constructor
    · intro hreach
      have hwalk : ∀ x : Option V, BudgetReachable T c B S x →
          ∃ p : T.Walk none x, p.IsPath ∧
            (∀ y ∈ p.support, y = none ∨ ∃ w ∈ S, y = some w) ∧
            ∀ d ∈ p.darts, ∀ b : V, d.snd = some b → c s(d.fst, some b) ≤ B b := by
        intro x hx
        induction hx with
        | source =>
          exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil,
            fun y hy ↦ .inl (by simpa using hy), fun d hd ↦ by simp at hd⟩
        | @step a b _ hb hab hcost ihx =>
          obtain ⟨p, hp, hsupp_p, hdarts_p⟩ := ihx
          by_cases hb_mem : some b ∈ p.support
          · refine ⟨p.takeUntil (some b) hb_mem, hp.takeUntil hb_mem, ?_, ?_⟩
            · intro y hy
              exact hsupp_p y (SimpleGraph.Walk.support_takeUntil_subset_support p hb_mem hy)
            · intro d hd b' hb'
              have hspec := congrArg SimpleGraph.Walk.darts (SimpleGraph.Walk.take_spec p hb_mem)
              rw [SimpleGraph.Walk.darts_append] at hspec
              have hd_p : d ∈ p.darts := hspec ▸ List.mem_append_left _ hd
              exact hdarts_p d hd_p b' hb'
          · let p' : T.Walk none (some b) := (SimpleGraph.Walk.cons hab.symm p.reverse).reverse
            have hp' : p'.IsPath := by
              refine (SimpleGraph.Walk.IsPath.cons hp.reverse ?_).reverse
              rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
            have hp'_eq : p' = p.append (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil) := by
              simp [p', SimpleGraph.Walk.reverse_cons]
            refine ⟨p', hp', ?_, ?_⟩
            · intro y hy
              rw [hp'_eq, SimpleGraph.Walk.support_append] at hy
              rcases List.mem_append.mp hy with hy1 | hy2
              · exact hsupp_p y hy1
              · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                  List.tail_cons, List.mem_singleton] at hy2
                exact .inr ⟨b, hb, hy2⟩
            · intro d hd b' hb'
              rw [hp'_eq, SimpleGraph.Walk.darts_append, SimpleGraph.Walk.darts_cons,
                SimpleGraph.Walk.darts_nil] at hd
              rcases List.mem_append.mp hd with hd_p | hd_last
              · exact hdarts_p d hd_p b' hb'
              · rw [List.mem_singleton] at hd_last
                subst hd_last
                have hbb' : b = b' := Option.some.inj hb'
                subst hbb'
                exact hcost
      obtain ⟨p, hp, hsupp_p, hdarts_p⟩ := hwalk (some u) hreach
      have hp_eq : p = treePath hT (some u) := treePath_unique hT hp
      subst hp_eq
      refine ⟨?_, ?_⟩
      · intro v hv
        rcases hsupp_p (some v) ((mem_treeAncestors_iff hT u v).mp hv) with h | ⟨w, hwS, heq⟩
        · exact (Option.some_ne_none v h).elim
        · cases heq; exact hwS
      · intro v hv
        have hv_supp : some v ∈ (treePath hT (some u)).support :=
          (mem_treeAncestors_iff hT u v).mp hv
        have htake : (treePath hT (some u)).takeUntil (some v) hv_supp = treePath hT (some v) :=
          treePath_unique hT ((treePath_isPath hT (some u)).takeUntil hv_supp)
        obtain ⟨hadj_v, hrev_v⟩ := treeParent_adj_and_path hT v
        have hpath_v : treePath hT (some v) =
            (treePath hT (treeParent hT v)).append
              (SimpleGraph.Walk.cons hadj_v SimpleGraph.Walk.nil) := by
          have h1 := congrArg SimpleGraph.Walk.reverse hrev_v
          simp only [SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_cons] at h1
          exact h1
        let d_v : T.Dart := ⟨(treeParent hT v, some v), hadj_v⟩
        have hdv_take : d_v ∈ (treePath hT (some v)).darts := by
          rw [hpath_v, SimpleGraph.Walk.darts_append, SimpleGraph.Walk.darts_cons,
            SimpleGraph.Walk.darts_nil]
          exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        have hdv_mem : d_v ∈ (treePath hT (some u)).darts := by
          have hspec := congrArg SimpleGraph.Walk.darts
            (SimpleGraph.Walk.take_spec (treePath hT (some u)) hv_supp)
          rw [SimpleGraph.Walk.darts_append, htake] at hspec
          exact hspec ▸ List.mem_append_left _ hdv_take
        exact hdarts_p d_v hdv_mem v rfl
    · rintro ⟨hsub, hcost⟩
      have huS : u ∈ S := hsub (self_mem_treeAncestors hT u)
      have hu_cost : c (treeParentEdge hT u) ≤ B u := hcost u (self_mem_treeAncestors hT u)
      cases hp : treeParent hT u with
      | none =>
        rw [hp] at hadj
        have hcu : c s(none, some u) ≤ B u := by simpa [treeParentEdge, hp] using hu_cost
        exact .step .source huS hadj hcu
      | some w =>
        have hsub_w : treeAncestors hT w ⊆ treeAncestors hT u := by
          intro v hv
          rw [hanc_eq, hp]
          exact .inr ((mem_treeAncestors_iff hT w v).mp hv)
        have hreach_w : BudgetReachable T c B S (some w) := by
          have hlen_w : (treePath hT (some w)).length < n := by rwa [← hp]
          exact (ih _ hlen_w w rfl).mpr
            ⟨hsub_w.trans hsub, fun v hv ↦ hcost v (hsub_w hv)⟩
        rw [hp] at hadj
        have hcu : c s(some w, some u) ≤ B u := by simpa [treeParentEdge, hp] using hu_cost
        exact .step hreach_w huS hadj hcu

/-- On a tree `T`, the MST weight of any ancestor-closed subset `S'` equals the sum of parent
edge costs `∑ u ∈ S', c (treeParentEdge hT u)`. -/
private theorem mstWeight_eq_sum_treeParentEdge [Fintype V] {T : SimpleGraph (Option V)}
    (hT : T.IsTree) (c : Sym2 (Option V) → ℝ) {S' : Finset V}
    (hclosed : ∀ u ∈ S', treeAncestors hT u ⊆ S') (hconn : (inducedOn T S').Connected) :
    mstWeight T c S' = ∑ u ∈ S', c (treeParentEdge hT u) := by
  classical
  have hacyc : (inducedOn T S').IsAcyclic := by
    intro v p hp
    let hom : inducedOn T S' →g T := ⟨Subtype.val, fun h ↦ h⟩
    exact hT.isAcyclic (p.map hom) (hp.map Subtype.val_injective)
  have htree : (inducedOn T S').IsTree := ⟨hconn, hacyc⟩
  have hMST : SimpleGraph.IsMST (inducedOn T S') (restrictCost c S') (inducedOn T S') := by
    refine ⟨⟨le_rfl, htree⟩, fun T' hT' ↦ ?_⟩
    have hcard : T'.edgeFinset.card = (inducedOn T S').edgeFinset.card := by
      have h1 := hT'.2.card_edgeFinset
      have h2 := htree.card_edgeFinset
      omega
    have heq : T'.edgeFinset = (inducedOn T S').edgeFinset :=
      Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hT'.1) hcard.ge
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
      heq]
  rw [mstWeight_eq_of_isMST hMST, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  have hpar_mem : ∀ u ∈ S', treeParent hT u ∈ withSource S' := by
    intro u hu
    obtain ⟨_, hrev⟩ := treeParent_adj_and_path hT u
    cases hp : treeParent hT u with
    | none => exact none_mem_withSource S'
    | some w =>
      have hw_supp : some w ∈ (treePath hT (some u)).support := by
        have h1 := congrArg (fun p ↦ p.support) hrev
        rw [SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_cons, hp] at h1
        have : some w ∈ (treePath hT (some u)).support.reverse := by
          rw [h1]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
        exact List.mem_reverse.mp this
      exact (some_mem_withSource_iff S' w).mpr
        (hclosed u hu ((mem_treeAncestors_iff hT u w).mpr hw_supp))
  let f : ∀ u : V, u ∈ S' → Sym2 {x : Option V // x ∈ withSource S'} := fun u hu ↦
    s(⟨treeParent hT u, hpar_mem u hu⟩, ⟨some u, (some_mem_withSource_iff S' u).mpr hu⟩)
  have hlen_lt :
      ∀ u : V, (treePath hT (treeParent hT u)).length < (treePath hT (some u)).length := by
    intro u
    obtain ⟨_, hrev⟩ := treeParent_adj_and_path hT u
    have h1 := congrArg SimpleGraph.Walk.length hrev
    rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_reverse] at h1
    omega
  refine (Finset.sum_bij (fun u hu ↦ f u hu) ?_ ?_ ?_ ?_).symm
  · intro u hu
    obtain ⟨hadj, _⟩ := treeParent_adj_and_path hT u
    exact SimpleGraph.mem_edgeFinset.mpr hadj
  · intro u₁ hu₁ u₂ hu₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact Option.some.inj (congrArg Subtype.val h2)
    · have he1 : treeParent hT u₁ = some u₂ := congrArg Subtype.val h1
      have he2 : some u₁ = treeParent hT u₂ := congrArg Subtype.val h2
      have hl1 := hlen_lt u₁
      have hl2 := hlen_lt u₂
      rw [he1] at hl1
      rw [← he2] at hl2
      omega
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : T.Adj x.1 y.1 := SimpleGraph.mem_edgeFinset.mp he
      have hne_len : (treePath hT x.1).length ≠ (treePath hT y.1).length := by
        intro hlen_eq
        have hy_not : y.1 ∉ (treePath hT x.1).support := by
          intro hy
          have htake : (treePath hT x.1).takeUntil y.1 hy = treePath hT y.1 :=
            treePath_unique hT ((treePath_isPath hT x.1).takeUntil hy)
          have hdrop_pos : 0 < ((treePath hT x.1).dropUntil y.1 hy).length := by
            by_contra h0
            have hzero : ((treePath hT x.1).dropUntil y.1 hy).length = 0 := by omega
            exact hadj.ne.symm (SimpleGraph.Walk.eq_of_length_eq_zero hzero)
          have hspec := congrArg SimpleGraph.Walk.length
            (SimpleGraph.Walk.take_spec (treePath hT x.1) hy)
          rw [SimpleGraph.Walk.length_append, htake] at hspec
          omega
        let q : T.Walk none y.1 :=
          (SimpleGraph.Walk.cons hadj.symm (treePath hT x.1).reverse).reverse
        have hq : q.IsPath := by
          refine (SimpleGraph.Walk.IsPath.cons (treePath_isPath hT x.1).reverse ?_).reverse
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
        have hq_eq : q = treePath hT y.1 := treePath_unique hT hq
        have hql := congrArg SimpleGraph.Walk.length hq_eq
        simp [q] at hql
        omega
      have hparent_of_lt : ∀ (a b : {z : Option V // z ∈ withSource S'}),
          T.Adj a.1 b.1 → (treePath hT a.1).length < (treePath hT b.1).length →
          ∃ u, ∃ hu : u ∈ S', f u hu = s(a, b) := by
        intro a b hab hlt
        cases hb : b.1 with
        | none =>
          rw [hb, treePath_none, SimpleGraph.Walk.length_nil] at hlt
          omega
        | some u =>
          have hu : u ∈ S' := (some_mem_withSource_iff S' u).mp (hb ▸ b.2)
          have hb_not : b.1 ∉ (treePath hT a.1).support := by
            intro hmem
            have htake : (treePath hT a.1).takeUntil b.1 hmem = treePath hT b.1 :=
              treePath_unique hT ((treePath_isPath hT a.1).takeUntil hmem)
            have hspec := congrArg SimpleGraph.Walk.length
              (SimpleGraph.Walk.take_spec (treePath hT a.1) hmem)
            rw [SimpleGraph.Walk.length_append, htake] at hspec
            omega
          let q : T.Walk none (some u) :=
            (SimpleGraph.Walk.cons (hb ▸ hab.symm) (treePath hT a.1).reverse).reverse
          have hq : q.IsPath := by
            refine (SimpleGraph.Walk.IsPath.cons (treePath_isPath hT a.1).reverse ?_).reverse
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
            exact hb ▸ hb_not
          have hq_eq : q = treePath hT (some u) := treePath_unique hT hq
          have hrev_q : (treePath hT (some u)).reverse =
              SimpleGraph.Walk.cons (hb ▸ hab.symm) (treePath hT a.1).reverse := by
            rw [← hq_eq, SimpleGraph.Walk.reverse_reverse]
          have hpar_eq : treeParent hT u = a.1 := by simp [treeParent, hrev_q]
          refine ⟨u, hu, ?_⟩
          have ha_eq : (⟨treeParent hT u, hpar_mem u hu⟩ : {z // z ∈ withSource S'}) = a :=
            Subtype.ext hpar_eq
          have hb_eq : (⟨some u, (some_mem_withSource_iff S' u).mpr hu⟩ :
              {z // z ∈ withSource S'}) = b := Subtype.ext hb.symm
          simp [f, ha_eq, hb_eq]
      rcases lt_or_gt_of_ne hne_len with hlt | hgt
      · exact hparent_of_lt x y hadj hlt
      · obtain ⟨u, hu, heq⟩ := hparent_of_lt y x hadj.symm hgt
        exact ⟨u, hu, heq.trans Sym2.eq_swap⟩
  · intro u hu
    dsimp only [f, treeParentEdge]
    exact (restrictCost_mk c S' ⟨treeParent hT u, hpar_mem u hu⟩
      ⟨some u, (some_mem_withSource_iff S' u).mpr hu⟩).symm

/-- **Section 5 tree equivalence (`main.tex:647`)**: on any report profile `θ'` whose induced
graph `G_{θ'}` is a tree, each node's cost share under SCSM coincides with the ancestor-savings
cost sharing rule of Example 4 (`\label{exep22}`, `main.tex:642-649`). -/
theorem scsmCostShare_eq_treeSavings_on_tree [Fintype V] [DecidableEq V]
    (c : Sym2 (Option V) → ℝ) (hc : ∀ e, 0 ≤ c e) (B : V → ℝ) (hB : ∀ i, 0 < B i)
    (θ' : ReportProfile V) (hT : (inducedGraph θ').IsTree) (i : V) :
    (scsmMechanism c hc B hB).costShare θ' i =
      treeSavingsCostShare hT c B (scsmNodeSelect c B θ') i := by
  classical
  let T := inducedGraph θ'
  let U := scsmNodeSelect c B θ'
  rw [scsmMechanism_costShare, scsmCostShare, treeSavingsCostShare]
  split_ifs with hiU
  · congr 1
    have hanc_sub_U : ∀ u ∈ U, treeAncestors hT u ⊆ U := by
      intro u hu v hv
      have hu_reach : BudgetReachable T c B Finset.univ (some u) :=
        (mem_selectionFunction_iff T c B Finset.univ u).mp hu
      have hu_cond := (budgetReachable_iff_on_tree hT c B Finset.univ u).mp hu_reach
      refine (mem_selectionFunction_iff T c B Finset.univ v).mpr
        ((budgetReachable_iff_on_tree hT c B Finset.univ v).mpr ⟨Finset.subset_univ _, ?_⟩)
      intro w hw
      have hv_supp := (mem_treeAncestors_iff hT u v).mp hv
      have htake : (treePath hT (some u)).takeUntil (some v) hv_supp = treePath hT (some v) :=
        treePath_unique hT ((treePath_isPath hT (some u)).takeUntil hv_supp)
      have hw_supp : some w ∈ (treePath hT (some u)).support := by
        have hwv := (mem_treeAncestors_iff hT v w).mp hw
        rw [← htake] at hwv
        exact SimpleGraph.Walk.support_takeUntil_subset_support _ hv_supp hwv
      exact hu_cond.2 w ((mem_treeAncestors_iff hT u w).mpr hw_supp)
    have hanc_aff_U : ∀ u ∈ U, ∀ v ∈ treeAncestors hT u, c (treeParentEdge hT v) ≤ B v := by
      intro u hu
      exact ((budgetReachable_iff_on_tree hT c B Finset.univ u).mp
        ((mem_selectionFunction_iff T c B Finset.univ u).mp hu)).2
    let ancInU : ∀ u : {x : V // x ∈ U}, Finset {x : V // x ∈ U} := fun u ↦
      Finset.univ.filter fun v ↦ v.1 ∈ treeAncestors hT u.1
    have hancInU_ne : ∀ u : {x : V // x ∈ U}, (ancInU u).Nonempty := fun u ↦
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, self_mem_treeAncestors hT u.1⟩⟩
    have hancInU_card : ∀ u : {x : V // x ∈ U}, (ancInU u).card = (treeAncestors hT u.1).card := by
      intro u
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro v hv
        exact ⟨⟨v, hanc_sub_U u.1 u.2 hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have hgame_restrict : (scsmGame c B θ').restrict U =
        ∑ u : {x : V // x ∈ U},
          unanimityGame (ancInU u) (hancInU_ne u) (B u.1 - c (treeParentEdge hT u.1)) := by
      ext S
      rw [CostSharingGame.restrict_cost, scsmGame_cost, scsmValue, CostSharingGame.sum_cost]
      set S_V : Finset V := S.map (Function.Embedding.subtype _)
      set S' := selectionFunction T c B S_V
      have hS'_closed : ∀ u ∈ S', treeAncestors hT u ⊆ S' := by
        intro u hu v hv
        have hu_r := (mem_selectionFunction_iff T c B S_V u).mp hu
        have hu_c := (budgetReachable_iff_on_tree hT c B S_V u).mp hu_r
        have hv_supp := (mem_treeAncestors_iff hT u v).mp hv
        have htake : (treePath hT (some u)).takeUntil (some v) hv_supp = treePath hT (some v) :=
          treePath_unique hT ((treePath_isPath hT (some u)).takeUntil hv_supp)
        have hsub_vu : treeAncestors hT v ⊆ treeAncestors hT u := by
          intro w hw
          have hwv := (mem_treeAncestors_iff hT v w).mp hw
          rw [← htake] at hwv
          exact (mem_treeAncestors_iff hT u w).mpr
            (SimpleGraph.Walk.support_takeUntil_subset_support _ hv_supp hwv)
        exact (mem_selectionFunction_iff T c B S_V v).mpr
          ((budgetReachable_iff_on_tree hT c B S_V v).mpr
            ⟨hsub_vu.trans hu_c.1, fun w hw ↦ hu_c.2 w (hsub_vu hw)⟩)
      have hmst := mstWeight_eq_sum_treeParentEdge hT c hS'_closed
        (inducedOn_selectionFunction_connected T c B S_V)
      change (∑ u ∈ S', B u) - mstWeight T c S' = _
      rw [hmst, ← Finset.sum_sub_distrib]
      have hS'_sub_U : S' ⊆ U :=
        (selectionFunction_subset T c B S_V).trans fun x hx ↦ by
          obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
          exact y.2
      have hmem_S'_iff : ∀ u : {x : V // x ∈ U}, u.1 ∈ S' ↔ ancInU u ⊆ S := by
        intro u
        rw [mem_selectionFunction_iff, budgetReachable_iff_on_tree hT]
        constructor
        · rintro ⟨hsub, _⟩ v hv
          have hvSV : v.1 ∈ S_V := hsub (Finset.mem_filter.mp hv).2
          obtain ⟨w, hwS, hw_eq⟩ := Finset.mem_map.mp hvSV
          have : w = v := Subtype.ext hw_eq
          rwa [← this]
        · intro hsub
          refine ⟨fun w hw ↦ ?_, hanc_aff_U u.1 u.2⟩
          have hwU : w ∈ U := hanc_sub_U u.1 u.2 hw
          have hwS : (⟨w, hwU⟩ : {x : V // x ∈ U}) ∈ S :=
            hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
          exact Finset.mem_map.mpr ⟨⟨w, hwU⟩, hwS, rfl⟩
      calc ∑ u ∈ S', (B u - c (treeParentEdge hT u))
          = ∑ u ∈ U, if u ∈ S' then B u - c (treeParentEdge hT u) else 0 := by
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS'_sub_U]
        _ = ∑ u : {x : V // x ∈ U},
              if u.1 ∈ S' then B u.1 - c (treeParentEdge hT u.1) else 0 :=
            (Finset.sum_coe_sort U _).symm
        _ = ∑ u : {x : V // x ∈ U},
              (unanimityGame (ancInU u) (hancInU_ne u)
                (B u.1 - c (treeParentEdge hT u.1))).cost S := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp only [unanimityGame_cost, hmem_S'_iff u]
    rw [scsmSavingShare, CostSharingGame.shapleyScheme_eq_restrict _ hiU, hgame_restrict,
      shapleyValue_finset_sum]
    have hsum_filt : ∑ u ∈ U.filter (fun u ↦ i ∈ treeAncestors hT u),
        (B u - c (treeParentEdge hT u)) / ((treeAncestors hT u).card : ℝ) =
        ∑ u : {x : V // x ∈ U},
          if i ∈ treeAncestors hT u.1 then
            (B u.1 - c (treeParentEdge hT u.1)) / ((treeAncestors hT u.1).card : ℝ)
          else 0 := by
      rw [Finset.sum_filter, ← Finset.sum_coe_sort U]
    rw [hsum_filt]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [shapleyValue_unanimityGame (ancInU u) (hancInU_ne u), hancInU_card u]
    have hmem : (⟨i, hiU⟩ : {x : V // x ∈ U}) ∈ ancInU u ↔ i ∈ treeAncestors hT u.1 := by
      simp [ancInU]
    simp only [hmem]
  · rfl

end TreeSCSM

end Papers.arxiv_2311_08911
