module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.DFS.Programs
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.WordRAM.Function
public import Papers.arxiv_2312_01804.Defs
public import Papers.arxiv_2312_01804.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Theorem 4 (`th:2agents`): Linear-Time Algorithm for Two Agents

This module formalizes Theorem 4 (`\label{th:2agents}`, `main.tex:523–557`) of `arXiv:2312.01804`:
for `k = 2` agents and any preference graph (finite DAG) `G = (V, A)`, `CG Min-Max Dissatisfaction`
can be solved in `O(|V| + |A|)` time.

## Main definitions

* `Papers.arxiv_2312_01804.secondLayerSources`: the set `S'` of sources of `G - S`.
* `Papers.arxiv_2312_01804.twoAgentsOptimalVal`: the exact optimal maximum dissatisfaction
  `⌈|S|/2⌉ = ((sources G).card + 1) / 2` for 2 agents.
* `Papers.arxiv_2312_01804.twoAgentsDecider`: polynomial-time decider for `MinMaxFixedK 2`.
* `Papers.arxiv_2312_01804.twoAgentsOptProgram`: WordRAM program computing `⌈|S|/2⌉` on a CSR
  digraph in `≤ 16 * (n + m + 1)` instructions (`O(|V| + |A|)`).

## Main results

* `Papers.arxiv_2312_01804.exists_twoAgents_optimalAllocation`: constructive existence of the
  optimal 2-agent allocation `π(0) = S₁ ∪ S₁'`, `π(1) = S₂ ∪ S₂'` with dissatisfactions
  `⌈|S|/2⌉` and `⌊|S|/2⌋`.
* `Papers.arxiv_2312_01804.minMaxFeasible_two_iff`: exact decision criterion for `k = 2`.
* `Papers.arxiv_2312_01804.minMaxFixedK_two_mem_P`: `MinMaxFixedK 2 ∈ P encMinMax`.
* `Papers.arxiv_2312_01804.twoAgentsOptProgram_computesInTime`: genuine `O(|V| + |A|)` WordRAM
  time bound for computing the optimal 2-agent dissatisfaction value on CSR graphs.
-/

public section

namespace Papers.arxiv_2312_01804

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section GraphTheory

variable {V : Type*} [Fintype V]

/-- The set `S'` of sources of `G - S`, i.e., non-sources of `G` whose in-neighbors all lie in
`S = sources G`. -/
noncomputable def secondLayerSources (G : Digraph V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => ¬ IsSource G u ∧ ∀ v : V, G.Adj v u → IsSource G v

@[simp] theorem mem_secondLayerSources {G : Digraph V} {u : V} :
    u ∈ secondLayerSources G ↔ ¬ IsSource G u ∧ ∀ v : V, G.Adj v u → IsSource G v := by
  classical simp [secondLayerSources]

/-- Every non-source of a finite DAG `G` is reachable from some vertex in `secondLayerSources G`. -/
theorem exists_secondLayerSource_reaches {G : Digraph V} (hG : IsDAG G) {x : V}
    (hx : ¬ IsSource G x) :
    ∃ y ∈ secondLayerSources G, Reaches G y x := by
  classical
  suffices ∀ (m : ℕ) (w : V), ¬ IsSource G w → (pred G w).card ≤ m →
      ∃ y ∈ secondLayerSources G, Reaches G y w from
    this (pred G x).card x hx le_rfl
  intro m
  induction m with
  | zero =>
    intro w hw hcard
    rw [isSource_iff] at hw
    push Not at hw
    obtain ⟨u, huw⟩ := hw
    have hpos : 0 < (pred G w).card :=
      Finset.card_pos.mpr ⟨u, mem_pred.mpr (strictReaches_single huw)⟩
    omega
  | succ m ih =>
    intro w hw hcard
    by_cases hall : ∀ v : V, G.Adj v w → IsSource G v
    · exact ⟨w, mem_secondLayerSources.mpr ⟨hw, hall⟩, reaches_refl G w⟩
    · push Not at hall
      obtain ⟨u, huw, hunot⟩ := hall
      have hsub : pred G u ⊂ pred G w := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => mem_pred.mpr (strictReaches_trans (mem_pred.mp hz)
          (strictReaches_single huw)), fun heq => ?_⟩
        have hu : u ∈ pred G w := mem_pred.mpr (strictReaches_single huw)
        rw [← heq, mem_pred] at hu
        exact isDAG_iff.mp hG u hu
      have hlt : (pred G u).card < (pred G w).card := Finset.card_lt_card hsub
      obtain ⟨y, hy, hyu⟩ := ih u hunot (by omega)
      exact ⟨y, hy, reaches_trans hyu (reaches_single huw)⟩

/-- Lower bound for two agents: in any allocation `π`, the sum of dissatisfactions of the two
agents is at least the number of sources `|S|`. -/
theorem card_sources_le_sum_dissatisfaction_two (G : Digraph V) (π : Allocation V 2) :
    (sources G).card ≤ dissatisfaction G π 0 + dissatisfaction G π 1 := by
  classical
  have hsub : sources G ⊆
      (Finset.univ \ dominatedSet G (π.items 0)) ∪ (Finset.univ \ dominatedSet G (π.items 1)) := by
    intro s hs
    have hsrc : IsSource G s := mem_sources.mp hs
    by_cases h0 : s ∈ dominatedSet G (π.items 0)
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, ?_⟩)
      intro h1
      rcases mem_dominatedSet.mp h0 with ⟨v₀, hv₀, hv₀s⟩
      rcases mem_dominatedSet.mp h1 with ⟨v₁, hv₁, hv₁s⟩
      have eq0 : v₀ = s := (reaches_iff_eq_of_isSource hsrc).mp hv₀s
      have eq1 : v₁ = s := (reaches_iff_eq_of_isSource hsrc).mp hv₁s
      have hdisj := π.pairwiseDisjoint 0 1 (by decide)
      exact Finset.disjoint_left.mp hdisj (eq0 ▸ hv₀) (eq1 ▸ hv₁)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, h0⟩)
  calc (sources G).card
      ≤ ((Finset.univ \ dominatedSet G (π.items 0)) ∪
          (Finset.univ \ dominatedSet G (π.items 1))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ \ dominatedSet G (π.items 0)).card +
          (Finset.univ \ dominatedSet G (π.items 1)).card := Finset.card_union_le _ _
    _ = dissatisfaction G π 0 + dissatisfaction G π 1 := by
        rw [dissatisfaction_eq_card_sdiff, dissatisfaction_eq_card_sdiff]

/-- **Theorem 4 (`th:2agents`, `main.tex:523–557`, constructive optimality)**:
For any finite DAG `G`, splitting the sources `S` into `S₁, S₂` with `|S₁| = ⌊|S|/2⌋`,
`|S₂| = ⌈|S|/2⌉` and assigning `π(0) = S₁ ∪ S₁'`, `π(1) = S₂ ∪ S₂'` gives an optimal 2-agent
allocation with `δ_π(0) = ⌈|S|/2⌉` and `δ_π(1) = ⌊|S|/2⌋`. -/
theorem exists_twoAgents_optimalAllocation {G : Digraph V} (hG : IsDAG G) :
    ∃ π : Allocation V 2,
      dissatisfaction G π 0 = ((sources G).card + 1) / 2 ∧
      dissatisfaction G π 1 = (sources G).card / 2 ∧
      IsOptimalAllocation G π := by
  classical
  set S := sources G
  set S' := secondLayerSources G
  obtain ⟨S₁, hS₁sub, hS₁card⟩ := Finset.exists_subset_card_eq (Nat.div_le_self S.card 2)
  set S₂ := S \ S₁
  have hS₂card : S₂.card = (S.card + 1) / 2 := by
    have := Finset.card_sdiff_add_card_eq_card hS₁sub
    dsimp only [S₂]
    omega
  set S₁' := S'.filter fun u => ∀ v ∈ S₁, ¬ Reaches G v u
  set S₂' := S'.filter fun u => ∀ v ∈ S₂, ¬ Reaches G v u
  have hS₁S₂ : Disjoint S₁ S₂ := Finset.disjoint_sdiff
  have hSS' : Disjoint S S' := by
    rw [Finset.disjoint_left]
    intro v hvS hvS'
    exact (mem_secondLayerSources.mp hvS').1 (mem_sources.mp hvS)
  have hS₁'S₂' : Disjoint S₁' S₂' := by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [S₁', S₂', Finset.mem_filter] at hu₁ hu₂
    have ⟨hnot, hall⟩ := mem_secondLayerSources.mp hu₁.1
    rw [isSource_iff] at hnot
    push Not at hnot
    obtain ⟨v, hvu⟩ := hnot
    have hvS : v ∈ S := mem_sources.mpr (hall v hvu)
    by_cases hv₁ : v ∈ S₁
    · exact hu₁.2 v hv₁ (reaches_single hvu)
    · exact hu₂.2 v (Finset.mem_sdiff.mpr ⟨hvS, hv₁⟩) (reaches_single hvu)
  have hdisj01 : Disjoint (S₁ ∪ S₁') (S₂ ∪ S₂') := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨hS₁S₂, hSS'.mono hS₁sub (Finset.filter_subset _ _)⟩,
      ⟨hSS'.symm.mono (Finset.filter_subset _ _) Finset.sdiff_subset, hS₁'S₂'⟩⟩
  let π : Allocation V 2 :=
    { items := fun i => if i = 0 then S₁ ∪ S₁' else S₂ ∪ S₂'
      pairwiseDisjoint := fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · simpa using hdisj01
        · simpa using hdisj01.symm
        · exact absurd rfl hij }
  have hdom0 : dominatedSet G (π.items 0) = Finset.univ \ S₂ := by
    ext x
    simp only [π, ↓reduceIte, mem_dominatedSet, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, hvx⟩ hx₂
      have hxS : IsSource G x := mem_sources.mp (Finset.sdiff_subset hx₂)
      have hvx' : v = x := (reaches_iff_eq_of_isSource hxS).mp hvx
      subst hvx'
      rcases Finset.mem_union.mp hv with hv₁ | hv₁'
      · exact Finset.disjoint_left.mp hS₁S₂ hv₁ hx₂
      · exact (mem_secondLayerSources.mp (Finset.mem_filter.mp hv₁').1).1 hxS
    · intro hxnot
      by_cases hxS : IsSource G x
      · have hxmem : x ∈ S := mem_sources.mpr hxS
        have hx₁ : x ∈ S₁ := by
          by_contra hx₁
          exact hxnot (Finset.mem_sdiff.mpr ⟨hxmem, hx₁⟩)
        exact ⟨x, Finset.mem_union_left _ hx₁, reaches_refl G x⟩
      · obtain ⟨y, hyS', hyx⟩ := exists_secondLayerSource_reaches hG hxS
        by_cases hdomy : ∃ v ∈ S₁, Reaches G v y
        · rcases hdomy with ⟨v, hv₁, hvy⟩
          exact ⟨v, Finset.mem_union_left _ hv₁, reaches_trans hvy hyx⟩
        · push Not at hdomy
          exact ⟨y, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyS', hdomy⟩), hyx⟩
  have hdom1 : dominatedSet G (π.items 1) = Finset.univ \ S₁ := by
    ext x
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [π, ite_eq_right h10, mem_dominatedSet, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, hvx⟩ hx₁
      have hxS : IsSource G x := mem_sources.mp (hS₁sub hx₁)
      have hvx' : v = x := (reaches_iff_eq_of_isSource hxS).mp hvx
      subst hvx'
      rcases Finset.mem_union.mp hv with hv₂ | hv₂'
      · exact Finset.disjoint_left.mp hS₁S₂ hx₁ hv₂
      · exact (mem_secondLayerSources.mp (Finset.mem_filter.mp hv₂').1).1 hxS
    · intro hxnot
      by_cases hxS : IsSource G x
      · exact ⟨x, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨mem_sources.mpr hxS, hxnot⟩),
          reaches_refl G x⟩
      · obtain ⟨y, hyS', hyx⟩ := exists_secondLayerSource_reaches hG hxS
        by_cases hdomy : ∃ v ∈ S₂, Reaches G v y
        · rcases hdomy with ⟨v, hv₂, hvy⟩
          exact ⟨v, Finset.mem_union_left _ hv₂, reaches_trans hvy hyx⟩
        · push Not at hdomy
          exact ⟨y, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyS', hdomy⟩), hyx⟩
  have hd0 : dissatisfaction G π 0 = (S.card + 1) / 2 := by
    rw [dissatisfaction_eq_card_sdiff, hdom0, Finset.sdiff_sdiff_eq_self (Finset.subset_univ S₂)]
    exact hS₂card
  have hd1 : dissatisfaction G π 1 = S.card / 2 := by
    rw [dissatisfaction_eq_card_sdiff, hdom1, Finset.sdiff_sdiff_eq_self (Finset.subset_univ S₁)]
    exact hS₁card
  refine ⟨π, hd0, hd1, ?_⟩
  rw [isOptimalAllocation_iff]
  intro π' d hπ' i
  have hsum := card_sources_le_sum_dissatisfaction_two G π'
  have h0 := hπ' 0
  have h1 := hπ' 1
  fin_cases i
  · change dissatisfaction G π 0 ≤ d; rw [hd0]; dsimp only [S] at *; omega
  · change dissatisfaction G π 1 ≤ d; rw [hd1]; dsimp only [S] at *; omega

/-- **Theorem 4 (`th:2agents`, decision characterization)**: For any finite DAG `G` and `k = 2`
agents, `CG Min-Max Dissatisfaction` is feasible with threshold `d` if and only if
`⌈|sources G| / 2⌉ ≤ d`. -/
theorem minMaxFeasible_two_iff {G : Digraph V} (hG : IsDAG G) (d : ℕ) :
    MinMaxFeasible G 2 d ↔ ((sources G).card + 1) / 2 ≤ d := by
  constructor
  · intro hfeas
    obtain ⟨π, hπ⟩ := minMaxFeasible_iff.mp hfeas
    have hsum := card_sources_le_sum_dissatisfaction_two G π
    have h0 := hπ 0
    have h1 := hπ 1
    omega
  · intro hd
    obtain ⟨π, hd0, hd1, _⟩ := exists_twoAgents_optimalAllocation hG
    refine minMaxFeasible_iff.mpr ⟨π, fun i => ?_⟩
    fin_cases i
    · change dissatisfaction G π 0 ≤ d; rw [hd0]; exact hd
    · change dissatisfaction G π 1 ≤ d; rw [hd1]; omega

end GraphTheory

/-! ### Polynomial-Time Decidability on Multi-Tape Turing Machines -/

/-- Counts the sources (vertices of in-degree 0) in a `DigraphRep`. -/
def numSourcesBool (G : DigraphRep) : ℕ :=
  (List.range G.numVertices).countP fun v => G.inDegBool v == 0

theorem numSourcesBool_eq_card_sources (G : DigraphRep) :
    numSourcesBool G = (sources G.toDigraph).card := by
  classical
  rw [numSourcesBool, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun u hu => (⟨u, ?_⟩ : Fin G.numVertices)) ?_ ?_ ?_
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hu
    exact hu.1
  · intro u hu
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq] at hu
    rw [mem_sources, ← inDegree_eq_zero_iff, ← G.inDegBool_eq ⟨u, hu.1⟩]
    exact hu.2
  · intro _ _ _ _ heq
    exact congrArg Fin.val heq
  · intro v hv
    rw [mem_sources, ← inDegree_eq_zero_iff, ← G.inDegBool_eq v] at hv
    refine ⟨v.val, ?_, Fin.eta v v.isLt⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨v.isLt, hv⟩

/-- Polynomial-time decider for `MinMaxFixedK 2`. -/
def twoAgentsDecider (inst : MinMaxInstance) : Bool :=
  (inst.numAgents == 2) && inst.graph.isDAGBool &&
    decide ((numSourcesBool inst.graph + 1) / 2 ≤ inst.threshold)

theorem twoAgentsDecider_eq_true_iff (inst : MinMaxInstance) :
    twoAgentsDecider inst = true ↔ inst ∈ MinMaxFixedK 2 := by
  rw [twoAgentsDecider, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq,
    inst.graph.isDAGBool_eq_true_iff, decide_eq_true_eq, mem_minMaxFixedK_iff,
    mem_minMaxProblem_iff]
  constructor
  · rintro ⟨⟨hk, hDAG⟩, hd⟩
    refine ⟨hk, hDAG, ?_⟩
    rw [hk, minMaxFeasible_two_iff hDAG, ← numSourcesBool_eq_card_sources]
    exact hd
  · rintro ⟨hk, hDAG, hfeas⟩
    refine ⟨⟨hk, hDAG⟩, ?_⟩
    rw [hk, minMaxFeasible_two_iff hDAG, ← numSourcesBool_eq_card_sources] at hfeas
    exact hfeas

theorem computableInPolyTime_numSourcesBool :
    ComputableInPolyTime numSourcesBool encDigraphRep encUnary :=
  countPWithInput (range.comp (by fun_prop))
    (unary_beq computableInPolyTime_inDegBool (const 0))

theorem computableInPolyTime_twoAgentsDecider :
    ComputableInPolyTime twoAgentsDecider encMinMax encBool := by
  have hsrc_u : ComputableInPolyTime (fun inst : MinMaxInstance => numSourcesBool inst.graph)
      encMinMax encUnary := computableInPolyTime_numSourcesBool.comp (by fun_prop)
  have hval_u : ComputableInPolyTime
      (fun inst : MinMaxInstance => (numSourcesBool inst.graph + 1) / 2) encMinMax encUnary :=
    unary_div.comp ((unary_add.comp (hsrc_u.prod (const 1))).prod (const 2))
  exact bool_and'
    (bool_and' (beq (by fun_prop) (const 2))
      (computableInPolyTime_isDAGBool.comp (by fun_prop)))
    (binary_le' (unary_to_binary.comp hval_u) (by fun_prop))

/-- **Theorem 4 (`th:2agents`, `P` membership)**: `CG Min-Max Dissatisfaction` for `k = 2` agents
belongs to `P`. -/
theorem minMaxFixedK_two_mem_P : MinMaxFixedK 2 ∈ P encMinMax :=
  mem_P.mpr ⟨twoAgentsDecider, computableInPolyTime_twoAgentsDecider,
    fun inst => (twoAgentsDecider_eq_true_iff inst).symm⟩

/-! ### Genuine `O(|V| + |A|)` Linear-Time WordRAM Algorithm -/

section WordRAMLinear

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.DFS

/-- The Mathlib `Digraph` on `Fin G.n` represented by a CSR graph `G`. -/
def csrToDigraph (G : Cslib.Algorithms.WordRAM.DFS.Graph) : Digraph (Fin G.n) where
  Adj u v := v ∈ G.adj u

/-- The exact optimal 2-agent maximum dissatisfaction `⌈|sources G| / 2⌉` for a CSR graph `G`. -/
noncomputable def twoAgentsCSROptVal (G : Cslib.Algorithms.WordRAM.DFS.Graph) : ℕ :=
  ((sources (csrToDigraph G)).card + 1) / 2

private abbrev rOne : Fin 16 := ⟨0, by decide⟩
private abbrev rN : Fin 16 := ⟨1, by decide⟩
private abbrev rM : Fin 16 := ⟨2, by decide⟩
private abbrev rEdgeBase : Fin 16 := ⟨3, by decide⟩
private abbrev rMarkBase : Fin 16 := ⟨4, by decide⟩
private abbrev rIdx : Fin 16 := ⟨5, by decide⟩
private abbrev rAddr : Fin 16 := ⟨6, by decide⟩
private abbrev rVal : Fin 16 := ⟨7, by decide⟩
private abbrev rPar : Fin 16 := ⟨8, by decide⟩
private abbrev rAns : Fin 16 := ⟨9, by decide⟩
private abbrev rZero : Fin 16 := ⟨10, by decide⟩
private abbrev rFour : Fin 16 := ⟨11, by decide⟩

/-- Pass 1 body: read edge target `v = mem[rEdgeBase + rIdx]`, mark `mem[rMarkBase + v] := 1`,
and increment `rIdx`. -/
private def markEdgeStep : Code .standard 16 := ram[
  rAddr ← rEdgeBase + rIdx;
  rVal ← *rAddr;
  rAddr ← rMarkBase + rVal;
  *rAddr ← rOne;
  rIdx ← rIdx + rOne
]

/-- Pass 2 body: read `mem[rMarkBase + rIdx]`; if 0 (a source), increment `rAns` on even parity and
flip `rPar`; increment `rIdx`. -/
private def countSourceStep : Code .standard 16 := ram[
  rAddr ← rMarkBase + rIdx;
  rVal ← *rAddr;
  if rVal = rZero then [
    if rPar = rZero then [ rAns ← rAns + rOne; rPar ← #1 ] else [ rPar ← #0 ]
  ] else [ rPar ← rPar ];
  rIdx ← rIdx + rOne
]

/-- Linear-time WordRAM code computing `⌈|sources G| / 2⌉` on a CSR-encoded graph `G`. -/
def twoAgentsOptCode : Code .standard 16 :=
  .seq (ram[
      rZero ← #0;
      rOne ← #1;
      rFour ← #4;
      rN ← *rOne;
      rAddr ← #2;
      rM ← *rAddr;
      rEdgeBase ← rFour + rN;
      rMarkBase ← rEdgeBase + rM;
      rIdx ← #0
    ])
    (.seq (.loop (.lt rIdx rM) markEdgeStep)
      (.seq (ram[ rIdx ← #0; rPar ← #0; rAns ← #0 ])
        (.loop (.lt rIdx rN) countSourceStep)))

/-- Linear-time WordRAM program computing `⌈|sources G| / 2⌉` on CSR graphs (`O(|V| + |A|)`). -/
def twoAgentsOptProgram : Program .standard 16 :=
  twoAgentsOptCode.program rAns

private def csrFlatArcs (G : Cslib.Algorithms.WordRAM.DFS.Graph) : List ℕ :=
  (List.finRange G.n).flatMap fun u => (G.adj u).map Fin.val

private theorem length_csrFlatArcs (G : Cslib.Algorithms.WordRAM.DFS.Graph) :
    (csrFlatArcs G).length = G.m := by
  have h1 : csrFlatArcs G = ((List.finRange G.n).take G.n).flatMap
      fun u => (G.adj u).map Fin.val := by
    rw [List.take_of_length_le (by simp)]; rfl
  rw [h1]
  simp [Cslib.Algorithms.WordRAM.DFS.Graph.m, csrOffset, List.length_flatMap]

private theorem mem_csrFlatArcs_iff (G : Cslib.Algorithms.WordRAM.DFS.Graph) (v : Fin G.n) :
    v.val ∈ csrFlatArcs G ↔ ¬ IsSource (csrToDigraph G) v := by
  simp only [csrFlatArcs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    Fin.val_inj, exists_eq_right, isSource_iff, csrToDigraph, not_forall, not_not]

private theorem init_mem_edge (G : Cslib.Algorithms.WordRAM.DFS.Graph) (e : ℕ) (he : e < G.m) :
    (Data.init G.encodeCSR : Data 16).mem (4 + G.n + e) = (csrFlatArcs G)[e]'(by
      rw [length_csrFlatArcs]; exact he) := by
  have hoffs : ((List.range (G.n + 1)).map (csrOffset G.adj)).length = G.n + 1 := by simp
  have hadr : 4 + G.n + e = (G.n + 1 + e) + 3 := by omega
  rw [hadr, Data.init_mem_succ, List.getD_eq_getElem?_getD]
  simp only [Cslib.Algorithms.WordRAM.DFS.Graph.encodeCSR, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [hoffs]; omega), hoffs, Nat.add_sub_cancel_left]
  have hlt : e < (csrFlatArcs G).length := by rw [length_csrFlatArcs]; exact he
  change (csrFlatArcs G)[e]?.getD 0 = (csrFlatArcs G)[e]'hlt
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]

private theorem init_mem_above (G : Cslib.Algorithms.WordRAM.DFS.Graph) (a : ℕ)
    (ha : 4 + G.n + G.m ≤ a) :
    (Data.init G.encodeCSR : Data 16).mem a = 0 := by
  have hlen : G.encodeCSR.length = G.n + G.m + 3 := by
    simp only [Cslib.Algorithms.WordRAM.DFS.Graph.encodeCSR, List.length_cons, List.length_append,
      List.length_map, List.length_range]
    have hflat : ((List.finRange G.n).flatMap fun u => (G.adj u).map Fin.val).length = G.m :=
      length_csrFlatArcs G
    omega
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  rw [Data.init_mem_succ, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by omega), Option.getD_none]

private def markInv (G : Cslib.Algorithms.WordRAM.DFS.Graph) (x0 : Data 16)
    (j : ℕ) (y : Data 16) : Prop :=
  j ≤ G.m ∧
  y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rN = G.n ∧ y.regs rM = G.m ∧
  y.regs rEdgeBase = 4 + G.n ∧ y.regs rMarkBase = 4 + G.n + G.m ∧
  (∀ e < G.m, y.mem (4 + G.n + e) = x0.mem (4 + G.n + e)) ∧
  (∀ v < G.n, y.mem (4 + G.n + G.m + v) =
    if v ∈ (csrFlatArcs G).take j then 1 else 0)

private theorem markEdgeStep_exec (G : Cslib.Algorithms.WordRAM.DFS.Graph) {w : ℕ}
    (hfit : Fits w G.wordBound) (y : Data 16)
    (hy : markInv G (.init G.encodeCSR) (y.regs rIdx) y) (hlt : y.regs rIdx < G.m) :
    ∃ z, ExecWithin w markEdgeStep y z 5 ∧
      markInv G (.init G.encodeCSR) (y.regs rIdx + 1) z ∧ z.regs rIdx = y.regs rIdx + 1 := by
  have hwb : G.wordBound = 16 * (G.n + G.m + 1) := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hEBfit : Fits w (4 + G.n) := hfit.of_le (by omega)
  have hMBfit : Fits w (4 + G.n + G.m) := hfit.of_le (by omega)
  have hTopfit : Fits w (4 + G.n + G.m + G.n) := hfit.of_le (by omega)
  obtain ⟨_, hy0, hy1, hyN, hyM, hyEB, hyMB, hyEdges, hyMark⟩ := hy
  set e := y.regs rIdx
  have he_lt : e < (csrFlatArcs G).length := by rw [length_csrFlatArcs]; exact hlt
  set v := (csrFlatArcs G)[e]'he_lt
  have hv_lt : v < G.n := by
    have hvmem : v ∈ csrFlatArcs G := List.getElem_mem he_lt
    simp only [csrFlatArcs, List.mem_flatMap, List.mem_map] at hvmem
    rcases hvmem with ⟨_, _, w', _, hw'⟩
    exact hw' ▸ w'.isLt
  have hread : y.mem (4 + G.n + e) = v := (hyEdges e hlt).trans (init_mem_edge G e hlt)
  have hread' : y.mem (4 + G.n + y.regs rIdx) = v := hread
  apply WP.exists_execWithin
  unfold markEdgeStep
  wram_exec [hy0, hy1, hyN, hyM, hyEB, hyMB, hread]
  refine ⟨⟨by omega, by wram_simp [hy0], by wram_simp [hy1], by wram_simp [hyN],
    by wram_simp [hyM], by wram_simp [hyEB], by wram_simp [hyMB], ?_, ?_⟩,
    by wram_simp [hy1]; rfl⟩
  · intro e' he'
    wram_simp [hyEB, hyMB, hread']
    exact hyEdges e' he'
  · intro u hu
    rw [List.take_add_one, List.getElem?_eq_getElem he_lt, Option.toList_some]
    simp only [List.mem_append, List.mem_singleton]
    by_cases huv : u = v
    · subst huv
      wram_simp [hyEB, hyMB, hy1, hread']
      simp [v]
    · have hne : 4 + G.n + G.m + u ≠ 4 + G.n + G.m + v := by omega
      wram_simp [hyEB, hyMB, hy1, hread', hne, hyMark u hu]
      simp [v, huv]

private def srcCnt (G : Cslib.Algorithms.WordRAM.DFS.Graph) (j : ℕ) : ℕ :=
  (List.range j).countP fun v => decide (v ∉ csrFlatArcs G)

private def countInv (G : Cslib.Algorithms.WordRAM.DFS.Graph) (j : ℕ) (y : Data 16) : Prop :=
  j ≤ G.n ∧
  y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rN = G.n ∧
  y.regs rMarkBase = 4 + G.n + G.m ∧
  y.regs rAns = (srcCnt G j + 1) / 2 ∧
  y.regs rPar = srcCnt G j % 2 ∧
  (∀ v < G.n, y.mem (4 + G.n + G.m + v) = if v ∈ csrFlatArcs G then 1 else 0)

private theorem countSourceStep_exec (G : Cslib.Algorithms.WordRAM.DFS.Graph) {w : ℕ}
    (hfit : Fits w G.wordBound) (y : Data 16)
    (hy : countInv G (y.regs rIdx) y) (hlt : y.regs rIdx < G.n) :
    ∃ z, ExecWithin w countSourceStep y z 10 ∧
      countInv G (y.regs rIdx + 1) z ∧ z.regs rIdx = y.regs rIdx + 1 := by
  have hwb : G.wordBound = 16 * (G.n + G.m + 1) := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hTopfit : Fits w (4 + G.n + G.m + G.n) := hfit.of_le (by omega)
  obtain ⟨_, hy0, hy1, hyN, hyMB, hyAns, hyPar, hyMark⟩ := hy
  set v := y.regs rIdx
  have hcnt_le : srcCnt G v ≤ G.n := by
    calc srcCnt G v ≤ (List.range v).length := List.countP_le_length
      _ = v := List.length_range
      _ ≤ G.n := hlt.le
  have hcnt_succ : srcCnt G (v + 1) =
      srcCnt G v + if v ∈ csrFlatArcs G then 0 else 1 := by
    simp only [srcCnt, List.range_succ, List.countP_append, List.countP_singleton]
    by_cases hv : v ∈ csrFlatArcs G <;> simp [hv]
  have hmem_v : y.mem (4 + G.n + G.m + v) = if v ∈ csrFlatArcs G then 1 else 0 := hyMark v hlt
  apply WP.exists_execWithin
  unfold countSourceStep
  by_cases hv : v ∈ csrFlatArcs G
  · have hval1 : y.mem (4 + G.n + G.m + v) = 1 := hmem_v.trans (ite_eq_left hv)
    wram_exec [hy0, hy1, hyN, hyMB, hval1]
    refine ⟨⟨by omega, by wram_simp [hy0], by wram_simp [hy1], by wram_simp [hyN],
      by wram_simp [hyMB], ?_, ?_, ?_⟩, by wram_simp [hy1]; rfl⟩
    · wram_simp [hyAns]; rw [hcnt_succ, ite_eq_left hv, Nat.add_zero]
    · wram_simp [hyPar]; rw [hcnt_succ, ite_eq_left hv, Nat.add_zero]
    · intro u hu; wram_simp; exact hyMark u hu
  · have hval0 : y.mem (4 + G.n + G.m + v) = 0 := hmem_v.trans (ite_eq_right hv)
    by_cases hpar0 : srcCnt G v % 2 = 0
    · wram_exec [hy0, hy1, hyN, hyMB, hval0, hyPar, hpar0, hyAns]
      refine ⟨⟨by omega, by wram_simp [hy0], by wram_simp [hy1], by wram_simp [hyN],
        by wram_simp [hyMB], ?_, ?_, ?_⟩, by wram_simp [hy1]; rfl⟩
      · wram_simp [hyAns, hy1]; rw [hcnt_succ, ite_eq_right hv]; omega
      · wram_simp; rw [hcnt_succ, ite_eq_right hv]; omega
      · intro u hu; wram_simp; exact hyMark u hu
    · wram_exec [hy0, hy1, hyN, hyMB, hval0, hyPar, hpar0, hyAns]
      refine ⟨⟨by omega, by wram_simp [hy0], by wram_simp [hy1], by wram_simp [hyN],
        by wram_simp [hyMB], ?_, ?_, ?_⟩, by wram_simp [hy1]; rfl⟩
      · wram_simp [hyAns]; rw [hcnt_succ, ite_eq_right hv]; omega
      · wram_simp; rw [hcnt_succ, ite_eq_right hv]; omega
      · intro u hu; wram_simp; exact hyMark u hu

/-- **Theorem 4 (`th:2agents`, WordRAM `O(|V| + |A|)` linear time)**:
`twoAgentsOptProgram` computes the exact optimal 2-agent maximum dissatisfaction `⌈|sources G| / 2⌉`
of any CSR-encoded graph `G` in at most `20 * (|V| + |A| + 1)` WordRAM steps. -/
theorem twoAgentsOptProgram_computesInTime :
    twoAgentsOptProgram.ComputesInTime
      (fun _ G => G.encodeCSR)
      (fun G _ => 20 * (G.n + G.m + 1))
      (fun G w => Fits w G.wordBound)
      twoAgentsCSROptVal := by
  apply Code.computesInTime_program twoAgentsOptCode rAns
  intro G w hfit _
  have hwb : G.wordBound = 16 * (G.n + G.m + 1) := rfl
  have h4 : Fits w 4 := hfit.of_le (by omega)
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hNfit : Fits w G.n := hfit.of_le (by omega)
  have hMfit : Fits w G.m := hfit.of_le (by omega)
  have hEBfit : Fits w (4 + G.n) := hfit.of_le (by omega)
  have hMBfit : Fits w (4 + G.n + G.m) := hfit.of_le (by omega)
  set x0 : Data 16 := .init G.encodeCSR
  have hmem1 : x0.mem 1 = G.n := by
    simp [x0, Data.init_mem_succ, Cslib.Algorithms.WordRAM.DFS.Graph.encodeCSR]
  have hmem2 : x0.mem 2 = G.m := by
    simp [x0, Data.init_mem_succ, Cslib.Algorithms.WordRAM.DFS.Graph.encodeCSR]
  let setup : Code .standard 16 := ram[
    rZero ← #0; rOne ← #1; rFour ← #4; rN ← *rOne; rAddr ← #2; rM ← *rAddr;
    rEdgeBase ← rFour + rN; rMarkBase ← rEdgeBase + rM; rIdx ← #0
  ]
  have hsetup : ∃ y, ExecWithin w setup x0 y 9 ∧
      y.mem = x0.mem ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rN = G.n ∧ y.regs rM = G.m ∧
      y.regs rEdgeBase = 4 + G.n ∧ y.regs rMarkBase = 4 + G.n + G.m ∧ y.regs rIdx = 0 := by
    apply WP.exists_execWithin
    unfold setup
    wram_exec [hmem1, hmem2]
    refine ⟨rfl, ?_⟩
    wram_simp [hmem1, hmem2]
  obtain ⟨x1, hx1_exec, hx1_mem, hx1_0, hx1_1, hx1_N, hx1_M, hx1_EB, hx1_MB, hx1_idx⟩ := hsetup
  have hP1_init : markInv G x0 (x1.regs rIdx) x1 := by
    rw [hx1_idx]
    refine ⟨Nat.zero_le _, hx1_0, hx1_1, hx1_N, hx1_M, hx1_EB, hx1_MB,
      fun _ _ => congrFun hx1_mem _, fun v _ => ?_⟩
    rw [hx1_mem]
    simpa using init_mem_above G (4 + G.n + G.m + v) (by omega)
  obtain ⟨x2, hx2_exec, hx2_P1, _⟩ := ExecWithin.loop_count (markInv G x0)
    (fun _ ⟨_, _, _, _, hyM, _⟩ => hyM) (markEdgeStep_exec G hfit) (by omega) hP1_init
  let midSetup : Code .standard 16 := ram[ rIdx ← #0; rPar ← #0; rAns ← #0 ]
  have hmid : ∃ y, ExecWithin w midSetup x2 y 3 ∧
      y.mem = x2.mem ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rN = G.n ∧
      y.regs rMarkBase = 4 + G.n + G.m ∧ y.regs rIdx = 0 ∧ y.regs rPar = 0 ∧ y.regs rAns = 0 := by
    apply WP.exists_execWithin
    unfold midSetup
    wram_exec
    refine ⟨rfl, ?_⟩
    wram_simp [hx2_P1.2.1, hx2_P1.2.2.1, hx2_P1.2.2.2.1, hx2_P1.2.2.2.2.2.2.1]
  obtain ⟨x3, hx3_exec, hx3_mem, hx3_0, hx3_1, hx3_N, hx3_MB, hx3_idx, hx3_par, hx3_ans⟩ := hmid
  have hP2_init : countInv G (x3.regs rIdx) x3 := by
    rw [hx3_idx]
    refine ⟨Nat.zero_le _, hx3_0, hx3_1, hx3_N, hx3_MB, by simp [srcCnt, hx3_ans],
      by simp [srcCnt, hx3_par], fun v hv => ?_⟩
    rw [hx3_mem]
    have hmark := hx2_P1.2.2.2.2.2.2.2.2 v hv
    rwa [List.take_of_length_le (by rw [length_csrFlatArcs])] at hmark
  obtain ⟨x4, hx4_exec, hx4_P2, _⟩ := ExecWithin.loop_count (countInv G)
    (fun _ ⟨_, _, _, hyN, _⟩ => hyN) (countSourceStep_exec G hfit) (by omega) hP2_init
  have hsrc_eq : srcCnt G G.n = (sources (csrToDigraph G)).card := by
    classical
    dsimp only [srcCnt]
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    refine Finset.card_bij (fun u hu => (⟨u, ?_⟩ : Fin G.n)) ?_ ?_ ?_
    · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hu
      exact hu.1
    · intro u hu
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hu
      rw [mem_sources]
      have hiff := mem_csrFlatArcs_iff G ⟨u, hu.1⟩
      by_contra hns
      exact hu.2 (hiff.mpr hns)
    · intro _ _ _ _ heq
      exact congrArg Fin.val heq
    · intro v hv
      rw [mem_sources] at hv
      refine ⟨v.val, ?_, Fin.eta v v.isLt⟩
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨v.isLt, fun hmem => (mem_csrFlatArcs_iff G v).mp hmem hv⟩
  have hfull := hx1_exec.seq (hx2_exec.seq (hx3_exec.seq hx4_exec))
  have hbound : 9 + ((G.m - x1.regs rIdx) * (5 + 2) + 2 +
      (3 + ((G.n - x3.regs rIdx) * (10 + 2) + 2))) ≤ 20 * (G.n + G.m + 1) - 1 := by
    rw [hx1_idx, hx3_idx]
    omega
  refine ⟨x4, hfull.mono hbound, ?_⟩
  rw [hx4_P2.2.2.2.2.2.1, hsrc_eq, twoAgentsCSROptVal]

end WordRAMLinear

end Papers.arxiv_2312_01804
