module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lizhou Fan, Wenyue Hua, Lingyao Li, Haoyang
   Ling, Yongfeng Zhang, "NPHardEval: Dynamic Benchmark on Reasoning Ability of Large Language
   Models via Complexity Classes", arXiv:2312.14890, https://arxiv.org/abs/2312.14890. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14890.NPCompleteTasks
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Computability.Complexity.Problems.SubsetSum
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# `NP-hard` Benchmark Tasks, Exact-Optimality `coNP`-Hardness, and Repairs (`arXiv:2312.14890`)

Formalizes Section 3.1.3 (`paper.tex:308-320`) and Appendix A.2 (`paper.tex:678-708`) under
standard Lean axioms:

* **Traveling Salesman Optimization (`TSP-O`, `paper.tex:312-314`)**: existence of optimal tours
  (`exists_isOptimalTSPTour`), decision-optimization equivalence
  (`mem_tspDecision_iff_tspOptCost_le`), and polynomial-time collapse `P = NP` from either
  computing `tspOptCost` or finding an optimal tour (`p_eq_np_of_computableInPolyTime_tspOptCost`,
  `p_eq_np_of_computableInPolyTime_optimalTSPTour`).
* **Exact-Optimality Verification (`KSPExactValue`, `paper.tex:299, 310`)**: parity-doubling
  reduction from `SubsetSumᶜ` proving `coNP`-hardness (`kspExactValue_coNPHard`), so exact
  optimality verification lies outside `NP` and cannot polynomial-time reduce to any `NP-complete`
  problem under `NPNeCoNPConjecture`.
* **Graph Coloring Optimization (`GCP-O`, `paper.tex:315-317, 678-708`)**:
  - Literal unconstrained proper coloring (`paper.tex:316`) is solvable in polynomial time via the
    identity coloring (`isProperVertexColoring_id`,
    `computableInPolyTime_unconstrainedGraphColoring`).
  - Repaired palette-minimizing `GCP-O` (`IsOptimalGraphColoring`, `gcpChromaticNumber`) forces
    `P = NP` if solved in polynomial time (`p_eq_np_of_computableInPolyTime_gcpChromaticNumber`,
    `p_eq_np_of_computableInPolyTime_optimalGraphColoring`).
  - Concrete analysis of the Appendix A.2 6-vertex graph
    (`gcpChromaticNumber_appendixA2Graph_eq_two` and `appendixA2_illustrativeColoring_not_proper`).
* **Meeting Scheduling Problem (`MSP`, `paper.tex:318-320`)**:
  - Literal unconstrained `MSP` (`paper.tex:319`) is monotone and submodular, so selecting all
    available slots `x.slots` achieves the global maximum in polynomial time
    (`mspAttendingCount_le_allSlots`, `computableInPolyTime_unconstrainedMSPSolver`), with a strict
    gap against budgeted scheduling (`nonvacuity_msp_budget_strict_gap`).
  - **Repair 1 (`MSPBudgetedDecision`, `mspBudgetedOpt`)**: `NP-complete` via polynomial-time
    reduction from `VertexCover` (`mspBudgetedDecision_npComplete`), forcing `P = NP` if
    `mspBudgetedOpt` is computable in polynomial time.
  - **Repair 2 (`MSPConflictDecision`)**: `NP-complete` via polynomial-time reduction from
    `ThreeColoring` (`mspConflictDecision_npComplete`).
-/

public section

namespace Papers.arxiv_2312_14890

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Task 1: Traveling Salesman Optimization (`TSP-O`, `paper.tex:312-314`) -/

/-- Every `TSPOptInstance` admits an optimal Hamiltonian tour whose closed-tour cost equals
`tspOptCost x` (`paper.tex:313`). -/
public theorem exists_isOptimalTSPTour (x : TSPOptInstance) :
    ∃ p : List ℕ, IsOptimalTSPTour x p ∧
      Cslib.Complexity.TSP.tourLength x.dist p = tspOptCost x := by
  let S : Set ℕ := {c : ℕ | ∃ p : List ℕ, IsTSPTour x.dist.length p ∧
    Cslib.Complexity.TSP.tourLength x.dist p = c}
  have hNe : S.Nonempty := ⟨_, List.range x.dist.length, List.Perm.refl _, rfl⟩
  obtain ⟨p, hpTour, hpEq⟩ := Nat.sInf_mem hNe
  refine ⟨p, ⟨hpTour, fun q hqTour => ?_⟩, hpEq⟩
  rw [hpEq]
  exact csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ ⟨q, hqTour, rfl⟩

/-- Exact equivalence between `TSP-D` (`paper.tex:293`) and the `TSP-O` minimum cost `tspOptCost`
(`paper.tex:313`). -/
public theorem mem_tspDecision_iff_tspOptCost_le (x : TSPDInstance) :
    x ∈ TSPDecision ↔ tspOptCost ⟨x.dist⟩ ≤ x.bound := by
  change x ∈ Cslib.Complexity.TSP ↔ _
  simp only [Cslib.Complexity.TSP, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, hle⟩
    refine le_trans (csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ ?_) hle
    exact ⟨p, hp, rfl⟩
  · intro hle
    obtain ⟨p, ⟨hp, _⟩, hpEq⟩ := exists_isOptimalTSPTour ⟨x.dist⟩
    exact ⟨p, hp, hpEq.le.trans hle⟩

/-- **Computing `tspOptCost` (`TSP-O`, `paper.tex:313`) in polynomial time implies `P = NP`**. -/
public theorem p_eq_np_of_computableInPolyTime_tspOptCost
    (hOpt : ComputableInPolyTime tspOptCost encTSPOpt encNat)
    {γ : Type} (enc : γ ↪ List Bool) :
    PClass enc = NPClass enc :=
  p_eq_np_of_computableInPolyTime_minOpt
    (proj := fun x : TSPDInstance => TSPOptInstance.mk x.dist)
    (bound := Cslib.Complexity.TSPInstance.bound)
    (computableInPolyTime_tspOptMk (Cslib.Complexity.encTSP_dist_polyTime id'))
    (Cslib.Complexity.encTSP_bound_polyTime id')
    mem_tspDecision_iff_tspOptCost_le
    tspDecision_npHard
    hOpt enc

/-- **Computing an optimal TSP tour (`TSP-O`, `paper.tex:313`) in polynomial time implies
`P = NP`**. -/
public theorem p_eq_np_of_computableInPolyTime_optimalTSPTour
    {tourSolver : TSPOptInstance → List ℕ}
    (hPoly : ComputableInPolyTime tourSolver encTSPOpt (encList encNat))
    (hSpec : ∀ x : TSPOptInstance, IsOptimalTSPTour x (tourSolver x))
    {γ : Type} (enc : γ ↪ List Bool) :
    PClass enc = NPClass enc := by
  have hCostEq : (fun x : TSPOptInstance =>
      Cslib.Complexity.TSP.tourLength x.dist (tourSolver x)) = tspOptCost := by
    funext x
    obtain ⟨p, hpOpt, hpEq⟩ := exists_isOptimalTSPTour x
    have h1 := (hSpec x).2 p hpOpt.1
    have h2 := hpOpt.2 (tourSolver x) (hSpec x).1
    omega
  have hCostPoly : ComputableInPolyTime tspOptCost encTSPOpt encNat := by
    rw [← hCostEq]
    exact Cslib.Complexity.TSP.computableInPolyTime_tourLength.comp
      ((computableInPolyTime_tspOptDist id').prod hPoly)
  exact p_eq_np_of_computableInPolyTime_tspOptCost hCostPoly enc

/-! ### Exact-Optimality Verification is `coNP`-Hard (`paper.tex:299, 310`) -/

/-- Exact-optimality verification language `{x | kspOptValue ⟨x.items, x.capacity⟩ = x.goal}`
testing whether `x.goal` is the exact optimal 0-1 Knapsack value (`paper.tex:299, 310`). -/
@[expose]
public def KSPExactValue : Set KSPDecisionInstance :=
  {x | kspOptValue ⟨x.items, x.capacity⟩ = x.goal}

/-- Polynomial-time `coNP`-hardness (`paper.tex:310`): every problem in `coNP` many-one reduces in
polynomial time to `B`. -/
@[expose]
public def CoNPHardPred {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  ∀ {α : Type} (encA : α ↪ List Bool) (A : Set α),
    A ∈ Cslib.Complexity.coNP encA → PolyTimeReducible encA encB A B

/-- Parity-doubling reduction mapping `x : SubsetSumInstance` to `KSPExactValue`: doubles every
input number as `(2a, 2a)` and appends an odd fallback item `(2T - 1, 2T - 1)` under capacity
`2T`, so the optimal value equals `2T - 1` if and only if no subsequence sums to `T`. -/
@[expose]
public def subsetSumComplToKSPExact (x : Cslib.Complexity.SubsetSumInstance) :
    KSPDecisionInstance :=
  if decide (x.target = 0) then
    ⟨[], 0, 1⟩
  else
    ⟨(x.numbers.map fun a => ⟨2 * a, 2 * a⟩) ++ [⟨2 * x.target - 1, 2 * x.target - 1⟩],
      2 * x.target, 2 * x.target - 1⟩

private theorem sum_double_items_weight (nums : List ℕ) :
    ((nums.map fun a => (⟨2 * a, 2 * a⟩ : Cslib.Complexity.Knapsack.Item)).map
      Cslib.Complexity.Knapsack.Item.weight).sum = 2 * nums.sum := by
  induction nums with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

/-- Correctness of `subsetSumComplToKSPExact`: `subsetSumComplToKSPExact x ∈ KSPExactValue` iff
`x ∉ SubsetSum`. -/
public theorem subsetSumComplToKSPExact_mem_iff (x : Cslib.Complexity.SubsetSumInstance) :
    subsetSumComplToKSPExact x ∈ KSPExactValue ↔ x ∈ (Cslib.Complexity.SubsetSum)ᶜ := by
  unfold subsetSumComplToKSPExact
  by_cases hT0 : x.target = 0
  · simp only [hT0, decide_true, ↓reduceIte, KSPExactValue, Set.mem_ofPred_eq, Set.mem_compl_iff]
    have hIn : x ∈ Cslib.Complexity.SubsetSum := by
      rw [Cslib.Complexity.mem_SubsetSum_iff_sublist]
      exact ⟨[], List.nil_sublist _, hT0.symm⟩
    have hVal0 : kspOptValue ⟨[], 0⟩ = 0 := by
      obtain ⟨⟨s, hsSub, _, hsEq⟩, _⟩ := kspOptValue_spec ⟨[], 0⟩
      rw [List.sublist_nil.mp hsSub] at hsEq
      exact hsEq.symm
    simp [hIn, hVal0]
  · simp only [hT0, decide_false, Bool.false_eq_true, ↓reduceIte, KSPExactValue, Set.mem_ofPred_eq,
      Set.mem_compl_iff]
    let oddItem : Cslib.Complexity.Knapsack.Item := ⟨2 * x.target - 1, 2 * x.target - 1⟩
    let evens : List Cslib.Complexity.Knapsack.Item :=
      x.numbers.map fun a => ⟨2 * a, 2 * a⟩
    let items := evens ++ [oddItem]
    have hValEqWgt : ∀ it ∈ items, it.value = it.weight := by
      intro it hit
      simp only [items, evens, oddItem, List.mem_append, List.mem_map, List.mem_singleton] at hit
      rcases hit with ⟨a, _, rfl⟩ | rfl <;> rfl
    have hSubValEq : ∀ s : List Cslib.Complexity.Knapsack.Item, s.Sublist items →
        (s.map Cslib.Complexity.Knapsack.Item.value).sum =
          (s.map Cslib.Complexity.Knapsack.Item.weight).sum := by
      intro s hs
      congr 1
      exact List.map_congr_left fun it hit => hValEqWgt it (hs.subset hit)
    obtain ⟨⟨sOpt, hsOptSub, hsOptW, hsOptV⟩, hMax⟩ := kspOptValue_spec ⟨items, 2 * x.target⟩
    have hUpper : kspOptValue ⟨items, 2 * x.target⟩ ≤ 2 * x.target := by
      rw [← hsOptV, hSubValEq sOpt hsOptSub]
      exact hsOptW
    have hOddSub : [oddItem].Sublist items :=
      (List.nil_sublist evens).append (List.Sublist.refl [oddItem])
    have hLower : 2 * x.target - 1 ≤ kspOptValue ⟨items, 2 * x.target⟩ := by
      have h1 := hMax [oddItem] hOddSub (by simp [oddItem])
      simpa [oddItem] using h1
    have hReach2T : kspOptValue ⟨items, 2 * x.target⟩ = 2 * x.target ↔
        x ∈ Cslib.Complexity.SubsetSum := by
      have hMemIff := mem_kspDecision_iff_le_kspOptValue ⟨items, 2 * x.target, 2 * x.target⟩
      have hEqIffLe : kspOptValue ⟨items, 2 * x.target⟩ = 2 * x.target ↔
          2 * x.target ≤ kspOptValue ⟨items, 2 * x.target⟩ :=
        ⟨fun h => h.ge, fun h => le_antisymm hUpper h⟩
      rw [hEqIffLe, ← hMemIff, Cslib.Complexity.mem_Knapsack_iff_sublist,
        Cslib.Complexity.mem_SubsetSum_iff_sublist]
      constructor
      · rintro ⟨s, hsSub, hsW, hsV⟩
        rw [hSubValEq s hsSub] at hsV
        have hsSumEq : (s.map Cslib.Complexity.Knapsack.Item.weight).sum = 2 * x.target :=
          le_antisymm hsW hsV
        obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := List.sublist_append_iff.mp hsSub
        obtain ⟨nums, hNumsSub, rfl⟩ := List.sublist_map_iff.mp hs₁
        rw [List.map_append, List.sum_append, sum_double_items_weight] at hsSumEq
        rcases List.sublist_singleton.mp hs₂ with rfl | rfl
        · simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hsSumEq
          exact ⟨nums, hNumsSub, by omega⟩
        · simp only [oddItem, List.map_singleton, List.sum_singleton] at hsSumEq
          omega
      · rintro ⟨nums, hNumsSub, hNumsSum⟩
        let s := nums.map fun a => (⟨2 * a, 2 * a⟩ : Cslib.Complexity.Knapsack.Item)
        have hsSub : s.Sublist items := by
          simpa [s, items, evens] using (hNumsSub.map _).append (List.nil_sublist [oddItem])
        refine ⟨s, hsSub, ?_, ?_⟩
        · dsimp only [s]
          rw [sum_double_items_weight, hNumsSum]
        · rw [hSubValEq s hsSub]
          dsimp only [s]
          rw [sum_double_items_weight, hNumsSum]
    change kspOptValue ⟨items, 2 * x.target⟩ = 2 * x.target - 1 ↔
      x ∉ Cslib.Complexity.SubsetSum
    rw [← hReach2T]
    omega

/-- `subsetSumComplToKSPExact` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_subsetSumComplToKSPExact :
    ComputableInPolyTime subsetSumComplToKSPExact
      Cslib.Complexity.encSubsetSum encKSPDecision := by
  unfold subsetSumComplToKSPExact
  have hNums : ComputableInPolyTime Cslib.Complexity.SubsetSumInstance.numbers
      Cslib.Complexity.encSubsetSum (encList encNat) := by fun_prop
  have hTgt : ComputableInPolyTime Cslib.Complexity.SubsetSumInstance.target
      Cslib.Complexity.encSubsetSum encNat := by fun_prop
  have h2T : ComputableInPolyTime
      (fun x : Cslib.Complexity.SubsetSumInstance => 2 * x.target)
      Cslib.Complexity.encSubsetSum encNat := binary_mul' (const 2) hTgt
  have h2TSub1 : ComputableInPolyTime
      (fun x : Cslib.Complexity.SubsetSumInstance => 2 * x.target - 1)
      Cslib.Complexity.encSubsetSum encNat := binary_sub' h2T (const 1)
  have hMapped : ComputableInPolyTime
      (fun x : Cslib.Complexity.SubsetSumInstance =>
        x.numbers.map fun a => (⟨2 * a, 2 * a⟩ : Cslib.Complexity.Knapsack.Item))
      Cslib.Complexity.encSubsetSum (encList Cslib.Complexity.Knapsack.encItem) := by
    refine mapWithInput hNums ?_
    have h2a := binary_mul' (const 2) (snd Cslib.Complexity.encSubsetSum encNat)
    exact Cslib.Complexity.Knapsack.encItem_mk_polyTime h2a h2a
  have hOddSingleton : ComputableInPolyTime
      (fun x : Cslib.Complexity.SubsetSumInstance =>
        [(⟨2 * x.target - 1, 2 * x.target - 1⟩ : Cslib.Complexity.Knapsack.Item)])
      Cslib.Complexity.encSubsetSum (encList Cslib.Complexity.Knapsack.encItem) :=
    cons' (Cslib.Complexity.Knapsack.encItem_mk_polyTime h2TSub1 h2TSub1) (const [])
  have hBranchFalse := Cslib.Complexity.encKnapsack_mk_polyTime
    (listAppend' hMapped hOddSingleton) h2T h2TSub1
  exact ite (decide_eq' hTgt (const 0))
    (const (⟨[], 0, 1⟩ : KSPDecisionInstance)) hBranchFalse

/-- **`KSPExactValue` is `coNP`-hard (`paper.tex:299, 310`)**. -/
public theorem kspExactValue_coNPHard : CoNPHardPred encKSPDecision KSPExactValue := by
  intro α encA A hAcoNP
  have hAComplNP : Aᶜ ∈ Cslib.Complexity.NP encA := hAcoNP
  have hToSub : PolyTimeReducible encA Cslib.Complexity.encSubsetSum Aᶜ
      Cslib.Complexity.SubsetSum :=
    Cslib.Complexity.SubsetSum_npHard encA Aᶜ hAComplNP
  have hToSubCompl : PolyTimeReducible encA Cslib.Complexity.encSubsetSum A
      (Cslib.Complexity.SubsetSum)ᶜ := by
    simpa only [compl_compl] using hToSub.compl
  exact hToSubCompl.trans ⟨subsetSumComplToKSPExact,
    computableInPolyTime_subsetSumComplToKSPExact,
    fun x => (subsetSumComplToKSPExact_mem_iff x).symm⟩

/-- Under `NPNeCoNPConjecture`, exact optimality verification `KSPExactValue` does not belong to
`NP` and cannot polynomial-time many-one reduce to any `NP-complete` problem (`paper.tex:310`). -/
public theorem not_polyTimeReducible_kspExactValue_npComplete_of_npNeCoNP
    (hSep : NPNeCoNPConjecture) {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hNPC : NPCompletePred encB B) :
    ¬ PolyTimeReducible encKSPDecision encB KSPExactValue B := by
  intro hRed
  have hMemNP : KSPExactValue ∈ Cslib.Complexity.NP encKSPDecision := hRed.mem_NP hNPC.1
  have hCoNPSub : ∀ {γ : Type} (encC : γ ↪ List Bool),
      Cslib.Complexity.coNP encC ⊆ Cslib.Complexity.NP encC :=
    fun encC C hC => (kspExactValue_coNPHard encC C hC).mem_NP hMemNP
  exact (npNeCoNPConjecture_iff_not_coNP_subset_NP.mp hSep) hCoNPSub

/-! ### Task 2: Graph Coloring Optimization (`GCP-O`, `paper.tex:315-317, 678-708`) -/

/-- **Literal Unconstrained `GCP-O` Discrepancy (`paper.tex:316`)**: because `G.toSimpleGraph` is
irreflexive, the identity coloring `c(v) = v` is a valid proper coloring of **every** graph `G` when
no palette bound or minimization objective is imposed. -/
public theorem isProperVertexColoring_id (G : Cslib.Complexity.Graph) :
    IsProperVertexColoring G id :=
  fun _ _ _ _ huv => huv.ne

/-- Explicit polynomial-time solver returning the unconstrained proper coloring `[(v, v) | v ∈ V]`
for the literal formula of `paper.tex:316`. -/
@[expose]
public def unconstrainedGraphColoringSolver (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  G.vertices.map fun v => (v, v)

/-- `unconstrainedGraphColoringSolver` runs in polynomial time on a multi-tape Turing machine. -/
@[fun_prop]
public theorem computableInPolyTime_unconstrainedGraphColoring :
    ComputableInPolyTime unconstrainedGraphColoringSolver
      Cslib.Complexity.encGraph (encList (encPair encNat encNat)) := by
  unfold unconstrainedGraphColoringSolver
  exact mapWithInput (by fun_prop) ((snd _ _).prod (snd _ _))

/-- Monotonicity of `KColoring` in the palette size `k`. -/
public theorem mem_kColoring_mono {G : Cslib.Complexity.Graph} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : G ∈ Cslib.Complexity.KColoring k₁) :
    G ∈ Cslib.Complexity.KColoring k₂ := by
  rw [Cslib.Complexity.mem_KColoring_iff] at h ⊢
  obtain ⟨c, hcBnd, hcAdj⟩ := h
  exact ⟨c, fun v hv => (hcBnd v hv).trans_le hle, hcAdj⟩

/-- Every graph `G` is `k`-colorable at `k = gcpChromaticNumber G`. -/
public theorem gcpChromaticNumber_mem_kColoring (G : Cslib.Complexity.Graph) :
    G ∈ Cslib.Complexity.KColoring (gcpChromaticNumber G) := by
  have hNe : {k : ℕ | G ∈ Cslib.Complexity.KColoring k}.Nonempty :=
    ⟨G.distinctVertices.length, mem_kColoring_of_distinctVertices_le le_rfl⟩
  exact Nat.sInf_mem hNe

/-- Exact equivalence between `KColoring k` (`GCP-D`, `paper.tex:296`) and the chromatic number
`gcpChromaticNumber G` (`paper.tex:315-316`). -/
public theorem mem_kColoring_iff_gcpChromaticNumber_le (G : Cslib.Complexity.Graph) (k : ℕ) :
    G ∈ Cslib.Complexity.KColoring k ↔ gcpChromaticNumber G ≤ k := by
  constructor
  · intro hk
    exact csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ hk
  · intro hle
    exact mem_kColoring_mono hle (gcpChromaticNumber_mem_kColoring G)

/-- Every proper coloring uses at least `gcpChromaticNumber G` distinct colors on `G.vertices`
(`paper.tex:315-316`). -/
public theorem gcpChromaticNumber_le_coloringPaletteSize {G : Cslib.Complexity.Graph} {c : ℕ → ℕ}
    (hc : IsProperVertexColoring G c) :
    gcpChromaticNumber G ≤ coloringPaletteSize G c := by
  rw [← mem_kColoring_iff_gcpChromaticNumber_le, Cslib.Complexity.mem_KColoring_iff]
  let pal := (G.vertices.map c).toFinset.toList
  have hPalLen : pal.length = coloringPaletteSize G c := Finset.length_toList _
  refine ⟨fun v => pal.idxOf (c v), fun v hv => ?_, fun u hu v hv huv hIdxEq => ?_⟩
  · rw [← hPalLen]
    apply List.idxOf_lt_length_iff.mpr
    rw [Finset.mem_toList, List.mem_toFinset]
    exact List.mem_map_of_mem hv
  · have huMem : c u ∈ pal := by
      rw [Finset.mem_toList, List.mem_toFinset]
      exact List.mem_map_of_mem hu
    have hvMem : c v ∈ pal := by
      rw [Finset.mem_toList, List.mem_toFinset]
      exact List.mem_map_of_mem hv
    have huLt := List.idxOf_lt_length_iff.mpr huMem
    have hvLt := List.idxOf_lt_length_iff.mpr hvMem
    have hColorEq : c u = c v := by
      rw [← List.getElem_idxOf huLt, ← List.getElem_idxOf hvLt]
      simp [hIdxEq]
    exact hc u hu v hv huv hColorEq

/-- Every graph `G` admits an optimal proper coloring (`IsOptimalGraphColoring G c`), achieving
exact palette size `gcpChromaticNumber G` whenever `G.vertices ≠ []`. -/
public theorem exists_isOptimalGraphColoring (G : Cslib.Complexity.Graph) :
    ∃ c : ℕ → ℕ, IsOptimalGraphColoring G c ∧
      (G.vertices ≠ [] → coloringPaletteSize G c = gcpChromaticNumber G) := by
  by_cases hEmpty : G.vertices = []
  · refine ⟨fun _ => 0, ⟨fun _ hu => by simp [hEmpty] at hu, fun c' _ => ?_⟩,
      fun hNe => (hNe hEmpty).elim⟩
    rw [coloringPaletteSize_of_vertices_nil hEmpty, coloringPaletteSize_of_vertices_nil hEmpty]
  · obtain ⟨c, hcBnd, hcAdj⟩ :=
      Cslib.Complexity.mem_KColoring_iff.mp (gcpChromaticNumber_mem_kColoring G)
    have hProp : IsProperVertexColoring G c := hcAdj
    have hLe : coloringPaletteSize G c ≤ gcpChromaticNumber G := by
      have hSub : (G.vertices.map c).toFinset ⊆ Finset.range (gcpChromaticNumber G) := by
        intro col hcol
        rw [List.mem_toFinset] at hcol
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hcol
        exact Finset.mem_range.mpr (hcBnd v hv)
      exact (Finset.card_le_card hSub).trans (by simp)
    have hGe : gcpChromaticNumber G ≤ coloringPaletteSize G c :=
      gcpChromaticNumber_le_coloringPaletteSize hProp
    have hEq : coloringPaletteSize G c = gcpChromaticNumber G := le_antisymm hLe hGe
    refine ⟨c, ⟨hProp, fun c' hc' => ?_⟩, fun _ => hEq⟩
    rw [hEq]
    exact gcpChromaticNumber_le_coloringPaletteSize hc'

/-- **Repaired `GCP-O` Value Hardness (`paper.tex:315-317`)**: computing `gcpChromaticNumber` in
polynomial time implies `P = NP`. -/
public theorem p_eq_np_of_computableInPolyTime_gcpChromaticNumber
    (hOpt : ComputableInPolyTime gcpChromaticNumber Cslib.Complexity.encGraph encNat)
    {γ : Type} (enc : γ ↪ List Bool) :
    PClass enc = NPClass enc :=
  p_eq_np_of_computableInPolyTime_minOpt
    (proj := GCPDInstance.graph)
    (bound := GCPDInstance.k)
    (computableInPolyTime_gcpdGraph id')
    (computableInPolyTime_gcpdK id')
    (fun x => mem_kColoring_iff_gcpChromaticNumber_le x.graph x.k)
    gcpDecision_npHard
    hOpt enc

private def listDistinctCount (l : List ℕ) : ℕ :=
  (List.range l.length).countP fun i => decide (l.idxOf (l.getD i 0) = i)

private theorem countP_eq_length_filter {α : Type*} (p : α → Bool) (l : List α) :
    l.countP p = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.countP_cons, List.filter_cons, ih]
    cases p a <;> simp

private theorem listDistinctCount_eq_toFinset_card (l : List ℕ) :
    listDistinctCount l = l.toFinset.card := by
  have hCountEqCard : listDistinctCount l =
      ((Finset.range l.length).filter (fun i => l.idxOf (l.getD i 0) = i)).card := by
    rw [listDistinctCount, countP_eq_length_filter]
    have hNd : ((List.range l.length).filter
        (fun i => decide (l.idxOf (l.getD i 0) = i))).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hNd]
    congr 1
    ext i
    simp
  rw [hCountEqCard]
  symm
  refine Finset.card_bij (fun x _ => l.idxOf x) (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ hEq => ?_)
    (fun i hi => ?_)
  · have hxMem : x ∈ l := List.mem_toFinset.mp hx
    have hLt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hxMem
    simp only [Finset.mem_filter, Finset.mem_range, hLt, true_and, List.getD_eq_getElem _ _ hLt,
      List.getElem_idxOf hLt]
  · have h1 := List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp hx₁)
    have h2 := List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp hx₂)
    rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]
    simp [hEq]
  · simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hiLt, hiEq⟩ := hi
    refine ⟨l[i]'hiLt, List.mem_toFinset.mpr (List.getElem_mem hiLt), ?_⟩
    rwa [List.getD_eq_getElem _ _ hiLt] at hiEq

/-- **Repaired `GCP-O` Search Hardness (`paper.tex:315-317`)**: computing an optimal proper coloring
in polynomial time implies `P = NP`. -/
public theorem p_eq_np_of_computableInPolyTime_optimalGraphColoring
    {colorSolver : Cslib.Complexity.Graph → List ℕ}
    (hPoly : ComputableInPolyTime colorSolver Cslib.Complexity.encGraph (encList encNat))
    (hSpec : ∀ G : Cslib.Complexity.Graph,
      IsOptimalGraphColoring G (fun u => (colorSolver G).getD (G.vertices.idxOf u) 0))
    {γ : Type} (enc : γ ↪ List Bool) :
    PClass enc = NPClass enc := by
  let assigned : Cslib.Complexity.Graph → List ℕ := fun G =>
    G.vertices.map fun u => (colorSolver G).getD (G.vertices.idxOf u) 0
  have hAssignedPoly : ComputableInPolyTime assigned Cslib.Complexity.encGraph (encList encNat) :=
    mapWithInput (by fun_prop)
      (listGetDWithInput (hPoly.comp (fst _ _))
        (idxOfWithInput (by fun_prop) (snd _ _)) 0)
  have hDistinctPoly : ComputableInPolyTime (fun l : List ℕ => listDistinctCount l)
      (encList encNat) encNat := by
    refine unary_to_binary.comp ?_
    refine countPWithInput (range.comp (length_list encNat)) ?_
    exact unary_beq
      (idxOfWithInput (fst _ _) (listGetDWithInput (fst _ _) (snd _ _) 0))
      (snd _ _)
  have hChromEq : (fun G : Cslib.Complexity.Graph => listDistinctCount (assigned G)) =
      gcpChromaticNumber := by
    funext G
    rw [listDistinctCount_eq_toFinset_card]
    change coloringPaletteSize G (fun u => (colorSolver G).getD (G.vertices.idxOf u) 0) =
      gcpChromaticNumber G
    by_cases hEmpty : G.vertices = []
    · have hZeroMem : G ∈ Cslib.Complexity.KColoring 0 := by
        rw [Cslib.Complexity.mem_KColoring_iff]
        exact ⟨fun _ => 0, fun _ hv => by simp [hEmpty] at hv, fun _ hu => by simp [hEmpty] at hu⟩
      have hChrom0 : gcpChromaticNumber G = 0 :=
        Nat.eq_zero_of_le_zero ((mem_kColoring_iff_gcpChromaticNumber_le G 0).mp hZeroMem)
      rw [coloringPaletteSize_of_vertices_nil hEmpty, hChrom0]
    · obtain ⟨cOpt, hcOpt, hcEq⟩ := exists_isOptimalGraphColoring G
      have h1 := (hSpec G).2 cOpt hcOpt.1
      have h2 := hcOpt.2 _ (hSpec G).1
      rw [hcEq hEmpty] at h1 h2
      exact le_antisymm h1 h2
  have hChromPoly : ComputableInPolyTime gcpChromaticNumber Cslib.Complexity.encGraph encNat := by
    rw [← hChromEq]
    exact hDistinctPoly.comp hAssignedPoly
  exact p_eq_np_of_computableInPolyTime_gcpChromaticNumber hChromPoly enc

/-- The 6-vertex graph of the worked `GCP-O` prompt in Appendix A.2 (`paper.tex:682-688`):
vertices `1..6` with edges `(1, 6)`, `(2, 6)`, `(3, 4)`, `(3, 5)`. -/
@[expose]
public def appendixA2Graph : Cslib.Complexity.Graph where
  vertices := [1, 2, 3, 4, 5, 6]
  edges := [(1, 6), (2, 6), (3, 4), (3, 5)]

/-- The illustrative output coloring `{1:'A', 2:'A', 3:'B', 4:'B', 5:'C', 6:'A'}` printed in
Appendix A.2 (`paper.tex:699-706`), encoded with `'A' ↦ 0, 'B' ↦ 1, 'C' ↦ 2`. -/
@[expose]
public def appendixA2IllustrativeColoring : ℕ → ℕ
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 0
  | _ => 0

/-- The illustrative output coloring in Appendix A.2 (`paper.tex:699-706`) violates proper coloring
on adjacent vertices `(1, 6)` (as well as `(2, 6)` and `(3, 4)`). -/
public theorem appendixA2_illustrativeColoring_not_proper :
    ¬ IsProperVertexColoring appendixA2Graph appendixA2IllustrativeColoring := by
  intro hProp
  have hAdj16 : appendixA2Graph.toSimpleGraph.Adj 1 6 := by
    rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
    decide
  exact hProp 1 (by decide) 6 (by decide) hAdj16 rfl

/-- The Appendix A.2 graph (`paper.tex:682-688`) is bipartite with exact chromatic number `2`. -/
public theorem gcpChromaticNumber_appendixA2Graph_eq_two :
    gcpChromaticNumber appendixA2Graph = 2 := by
  refine le_antisymm ?_ ?_
  · rw [← mem_kColoring_iff_gcpChromaticNumber_le, Cslib.Complexity.mem_KColoring_iff]
    refine ⟨fun v => if v ∈ ([1, 2, 3] : List ℕ) then 0 else 1, fun v _ => ?_,
      fun u _ v _ huv => ?_⟩
    · dsimp only
      split_ifs <;> omega
    · rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
      rcases huv with ⟨_, hMem | hMem⟩ <;>
        · simp only [appendixA2Graph, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with hEq | hEq | hEq | hEq <;>
            · injection hEq with h1 h2; subst h1; subst h2; decide
  · by_contra hLt
    have hLe1 : gcpChromaticNumber appendixA2Graph ≤ 1 := by omega
    obtain ⟨c, hcBnd, hcAdj⟩ := Cslib.Complexity.mem_KColoring_iff.mp
      ((mem_kColoring_iff_gcpChromaticNumber_le appendixA2Graph 1).mpr hLe1)
    have hc1 : c 1 = 0 := Nat.lt_one_iff.mp (hcBnd 1 (by decide))
    have hc6 : c 6 = 0 := Nat.lt_one_iff.mp (hcBnd 6 (by decide))
    have hAdj16 : appendixA2Graph.toSimpleGraph.Adj 1 6 := by
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
      decide
    exact hcAdj 1 (by decide) 6 (by decide) hAdj16 (hc1.trans hc6.symm)

/-! ### Task 3: Meeting Scheduling Problem (`MSP`, `paper.tex:318-320`) -/

/-- The projection solver `MSPInstance.slots` maximizes the literal unconstrained `MSP` objective
(`paper.tex:319`) in polynomial time on a multi-tape Turing machine. -/
public theorem computableInPolyTime_unconstrainedMSPSolver :
    ComputableInPolyTime MSPInstance.slots encMSP (encList encNat) ∧
      ∀ (x : MSPInstance) (S : List ℕ), mspAttendingCount x S ≤ mspAttendingCount x x.slots :=
  ⟨computableInPolyTime_mspSlots id', mspAttendingCount_le_allSlots⟩

/-- Coverage map sending each slot `t : ℕ` to the indices `i : Fin x.availabilities.length` of
participants available at `t ∈ x.slots`. -/
@[expose]
public def mspSlotCoverage (x : MSPInstance) (t : ℕ) : Finset (Fin x.availabilities.length) :=
  if t ∈ x.slots then
    Finset.univ.filter fun i => t ∈ x.availabilities[i.1]
  else
    ∅

/-- `mspAttendingCount x S.toList` equals the unit-weight `weightedCoverage` function of
`Cslib.Algorithms.Lean.Submodular` (`paper.tex:319`). -/
public theorem mspAttendingCount_eq_weightedCoverage (x : MSPInstance) (S : Finset ℕ) :
    mspAttendingCount x S.toList =
      Cslib.Algorithms.Lean.Submodular.weightedCoverage
        (mspSlotCoverage x) (fun _ => (1 : ℕ)) S := by
  classical
  rw [mspAttendingCount_eq_card_filter]
  simp only [Cslib.Algorithms.Lean.Submodular.weightedCoverage, Finset.sum_const, smul_eq_mul,
    mul_one]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Finset.mem_toList, Finset.mem_biUnion, mspSlotCoverage]
  constructor
  · rintro ⟨t, htAv, htSlots, htS⟩
    refine ⟨t, htS, ?_⟩
    simp [htSlots, htAv]
  · rintro ⟨t, htS, htCov⟩
    by_cases htSlots : t ∈ x.slots
    · simp only [htSlots, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at htCov
      exact ⟨t, htCov, htSlots, htS⟩
    · simp [htSlots] at htCov

/-- **Submodularity of `MSP` Attendance (`paper.tex:319`)**: `S ↦ mspAttendingCount x S.toList` is
submodular (`Cslib.Algorithms.Lean.Submodular.IsSubmodular`). -/
public theorem isSubmodular_mspAttendingCount (x : MSPInstance) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular
      (fun S : Finset ℕ => mspAttendingCount x S.toList) := by
  have hEq : (fun S : Finset ℕ => mspAttendingCount x S.toList) =
      Cslib.Algorithms.Lean.Submodular.weightedCoverage
        (mspSlotCoverage x) (fun _ => (1 : ℕ)) :=
    funext (mspAttendingCount_eq_weightedCoverage x)
  rw [hEq]
  exact Cslib.Algorithms.Lean.Submodular.isSubmodular_weightedCoverage
    (mspSlotCoverage x) fun _ => Nat.zero_le 1

/-- Non-degenerate witness separating budgeted `MSP` (`mspBudgetedOpt = 1`) from the unconstrained
formula (`mspAttendingCount x x.slots = 2`) on `slots = [0, 1]`, `availabilities = [[0], [1]]`, and
`maxSlots = 1`. -/
public theorem nonvacuity_msp_budget_strict_gap :
    let x : MSPInstance := ⟨[0, 1], [[0], [1]]⟩
    mspBudgetedOpt ⟨x, 1⟩ = 1 ∧ mspAttendingCount x x.slots = 2 ∧
      mspBudgetedOpt ⟨x, 1⟩ < mspAttendingCount x x.slots := by
  intro x
  have hAll : mspAttendingCount x x.slots = 2 := by
    change mspAttendingCount ⟨[0, 1], [[0], [1]]⟩ [0, 1] = 2
    rw [mspAttendingCount_two_disjoint]
    decide
  have hSingleton0 : mspAttendingCount x ({0} : Finset ℕ).toList = 1 := by
    rw [Finset.toList_singleton]
    change mspAttendingCount ⟨[0, 1], [[0], [1]]⟩ [0] = 1
    rw [mspAttendingCount_two_disjoint]
    decide
  have hOpt : mspBudgetedOpt ⟨x, 1⟩ = 1 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨1, {0}, by simp [x], by simp, hSingleton0⟩ ?_
      rintro r ⟨S, _, hCard, rfl⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hCard with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, Finset.toList_empty]
        change mspAttendingCount ⟨[0, 1], [[0], [1]]⟩ [] ≤ 1
        rw [mspAttendingCount_two_disjoint]
        decide
      · obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp h1
        rw [Finset.toList_singleton]
        change mspAttendingCount ⟨[0, 1], [[0], [1]]⟩ [t] ≤ 1
        rw [mspAttendingCount_two_disjoint]
        by_cases ht0 : t = 0
        · subst ht0; decide
        · by_cases ht1 : t = 1
          · subst ht1; decide
          · simp [Ne.symm ht0, Ne.symm ht1]
    · exact le_csSup ⟨2, fun r ⟨S, _, _, hEq⟩ =>
        hEq ▸ (mspAttendingCount_le_allSlots x S.toList).trans hAll.le⟩
        ⟨{0}, by simp [x], by simp, hSingleton0⟩
  exact ⟨hOpt, hAll, by omega⟩

/-! #### Repaired Formulation 1: Budgeted `MSP` / Maximum Coverage (`MSPBudgetedDecision`) -/

private theorem computableInPolyTime_mspAttendingCount :
    ComputableInPolyTime (fun p : MSPInstance × List ℕ => mspAttendingCount p.1 p.2)
      (encPair encMSP (encList encNat)) encNat := by
  refine unary_to_binary.comp ?_
  refine countPWithInput
    (computableInPolyTime_mspAvailabilities (fst encMSP (encList encNat))) ?_
  refine anyWithInput (snd (encPair encMSP (encList encNat)) (encList encNat)) ?_
  let encIn := encPair (encPair encMSP (encList encNat)) (encList encNat)
  have hQ1 := fst encIn encNat
  have hSlots : ComputableInPolyTime
      (fun q : ((MSPInstance × List ℕ) × List ℕ) × ℕ => q.1.1.1.slots)
      (encPair encIn encNat) (encList encNat) :=
    computableInPolyTime_mspSlots (fst' (fst' hQ1))
  have hSel : ComputableInPolyTime
      (fun q : ((MSPInstance × List ℕ) × List ℕ) × ℕ => q.1.1.2)
      (encPair encIn encNat) (encList encNat) :=
    snd' (fst' hQ1)
  have hElem := snd (encPair encIn encNat) encNat
  have hTSub := snd' (fst (encPair encIn encNat) encNat)
  have hInSlots : ComputableInPolyTime
      (fun q : ((MSPInstance × List ℕ) × List ℕ) × ℕ => decide (q.2 ∈ q.1.1.1.slots))
      (encPair encIn encNat) encBool := by
    have hAny := anyWithInput
      (test := fun (q : ((MSPInstance × List ℕ) × List ℕ) × ℕ) u => decide (u = q.2))
      hSlots (decide_eq' hElem hTSub)
    exact hAny.of_enc_eq fun _ =>
      congrArg encBool (by rw [Bool.eq_iff_iff, List.any_eq_true]; simp [eq_comm])
  have hInSel : ComputableInPolyTime
      (fun q : ((MSPInstance × List ℕ) × List ℕ) × ℕ => decide (q.2 ∈ q.1.1.2))
      (encPair encIn encNat) encBool := by
    have hAny := anyWithInput
      (test := fun (q : ((MSPInstance × List ℕ) × List ℕ) × ℕ) u => decide (u = q.2))
      hSel (decide_eq' hElem hTSub)
    exact hAny.of_enc_eq fun _ =>
      congrArg encBool (by rw [Bool.eq_iff_iff, List.any_eq_true]; simp [eq_comm])
  exact bool_and' hInSlots hInSel

/-- **`MSPBudgetedDecision` belongs to `NP`**. -/
public theorem mspBudgetedDecision_mem_np :
    MSPBudgetedDecision ∈ NPClass encMSPBudgetedDecision := by
  have hVs : ComputableInPolyTime (fun x : MSPBudgetedDecisionInstance => x.budgeted.msp.slots)
      encMSPBudgetedDecision (encList encNat) :=
    computableInPolyTime_mspSlots (computableInPolyTime_mspBudgetedMsp
      (computableInPolyTime_mspBudgetedDecisionBudgeted id'))
  let check : MSPBudgetedDecisionInstance × List ℕ → Bool := fun p =>
    decide (p.2.length ≤ p.1.budgeted.maxSlots) &&
      decide (p.1.minAttendees ≤ mspAttendingCount p.1.budgeted.msp p.2)
  have hCheck : ComputableInPolyTime check
      (Cslib.Complexity.encWithEntries encMSPBudgetedDecision encNat) encBool := by
    have hX := fst encMSPBudgetedDecision (encList encNat)
    have hL := snd encMSPBudgetedDecision (encList encNat)
    have hLen := unary_to_binary.comp ((length_list encNat).comp hL)
    have hMax := computableInPolyTime_mspBudgetedMaxSlots
      (computableInPolyTime_mspBudgetedDecisionBudgeted hX)
    have hMin := computableInPolyTime_mspBudgetedDecisionMin hX
    have hMsp := computableInPolyTime_mspBudgetedMsp
      (computableInPolyTime_mspBudgetedDecisionBudgeted hX)
    exact bool_and' (binary_le' hLen hMax)
      (binary_le' hMin (computableInPolyTime_mspAttendingCount.comp (hMsp.prod hL)))
  refine Cslib.Complexity.mem_NP_of_subsetWitness hVs hCheck fun x l hl _ => ?_
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  rw [List.toFinset_card_of_nodup hl]
  have hCongr : mspAttendingCount x.budgeted.msp l =
      mspAttendingCount x.budgeted.msp l.toFinset.toList :=
    mspAttendingCount_congr_mem x.budgeted.msp fun t => by simp
  rw [hCongr]

/-- Polynomial-time reduction from `VertexCover` to `MSPBudgetedDecision` (`paper.tex:319`): time
slots are the declared vertices `G.vertices`, and each non-loop declared edge `(u, v)` yields a
participant available at `[u, v]`. -/
@[expose]
public def vertexCoverToMSPBudgeted (x : Cslib.Complexity.VertexCoverInstance) :
    MSPBudgetedDecisionInstance :=
  if decide (x.graph.distinctVertices.length < x.k) then
    ⟨⟨⟨[], []⟩, 0⟩, 1⟩
  else
    let E := (Cslib.Complexity.VertexCover.declaredEdges x.graph).filter fun e => decide (e.1 ≠ e.2)
    ⟨⟨⟨x.graph.vertices, E.map fun e => [e.1, e.2]⟩, x.k⟩, E.length⟩

/-- Correctness of `vertexCoverToMSPBudgeted`. -/
public theorem vertexCoverToMSPBudgeted_mem_iff (x : Cslib.Complexity.VertexCoverInstance) :
    vertexCoverToMSPBudgeted x ∈ MSPBudgetedDecision ↔ x ∈ Cslib.Complexity.VertexCover := by
  unfold vertexCoverToMSPBudgeted
  rw [Cslib.Complexity.mem_VertexCover_iff_exists_card_le,
    ← Cslib.Complexity.Graph.length_distinctVertices]
  by_cases hGt : x.graph.distinctVertices.length < x.k
  · simp only [hGt, decide_true, ↓reduceIte, mem_MSPBudgetedDecision]
    refine ⟨fun ⟨S, _, _, hAtt⟩ => ?_, fun ⟨hle, _⟩ => by omega⟩
    rw [mspAttendingCount_empty_slots] at hAtt
    omega
  · have hLe : x.k ≤ x.graph.distinctVertices.length := Nat.le_of_not_lt hGt
    simp only [hGt, decide_false, Bool.false_eq_true, ↓reduceIte, mem_MSPBudgetedDecision,
      hLe, true_and]
    set E := (Cslib.Complexity.VertexCover.declaredEdges x.graph).filter fun e => decide (e.1 ≠ e.2)
    let msp : MSPInstance := ⟨x.graph.vertices, E.map fun e => [e.1, e.2]⟩
    have hAllCoverIff : ∀ S : Finset ℕ, (∀ v ∈ S, v ∈ x.graph.vertices) →
        (E.length ≤ mspAttendingCount msp S.toList ↔
          ∀ u ∈ x.graph.vertices, ∀ v ∈ x.graph.vertices,
            x.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) := by
      intro S _
      have hUpper := mspAttendingCount_le_availabilities_length msp S.toList
      have hLenAv : msp.availabilities.length = E.length := by simp [msp]
      rw [hLenAv] at hUpper
      have hLeIffEq : E.length ≤ mspAttendingCount msp S.toList ↔
          mspAttendingCount msp S.toList = msp.availabilities.length := by
        rw [hLenAv]
        omega
      rw [hLeIffEq, mspAttendingCount_eq_availabilities_length_iff]
      dsimp only [msp]
      constructor
      · intro hAll u hu v hv hAdj
        rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at hAdj
        rcases hAdj with ⟨huv, hEdge | hEdge⟩
        · have heMem : (u, v) ∈ E := List.mem_filter.mpr
            ⟨Cslib.Complexity.VertexCover.mem_declaredEdges.mpr ⟨hEdge, hu, hv⟩,
              decide_eq_true huv⟩
          have hAny := hAll [u, v] (List.mem_map_of_mem heMem)
          simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
            Bool.and_eq_true, decide_eq_true_eq, Finset.mem_toList] at hAny
          exact hAny.imp And.right And.right
        · have heMem : (v, u) ∈ E := List.mem_filter.mpr
            ⟨Cslib.Complexity.VertexCover.mem_declaredEdges.mpr ⟨hEdge, hv, hu⟩,
              decide_eq_true huv.symm⟩
          have hAny := hAll [v, u] (List.mem_map_of_mem heMem)
          simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
            Bool.and_eq_true, decide_eq_true_eq, Finset.mem_toList] at hAny
          exact (hAny.imp And.right And.right).symm
      · intro hCov Si hSi
        obtain ⟨⟨u, v⟩, heMem, rfl⟩ := List.mem_map.mp hSi
        obtain ⟨hDecl, huvDec⟩ := List.mem_filter.mp heMem
        obtain ⟨hEdge, hu, hv⟩ := Cslib.Complexity.VertexCover.mem_declaredEdges.mp hDecl
        have huv : u ≠ v := of_decide_eq_true huvDec
        have hOr := hCov u hu v hv
          (Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨huv, Or.inl hEdge⟩)
        simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq, Finset.mem_toList]
        exact hOr.imp (fun h => ⟨hu, h⟩) (fun h => ⟨hv, h⟩)
    refine exists_congr fun S => and_congr_right fun hSV =>
      and_comm.trans (and_congr_left fun _ => hAllCoverIff S hSV)

/-- `vertexCoverToMSPBudgeted` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_vertexCoverToMSPBudgeted :
    ComputableInPolyTime vertexCoverToMSPBudgeted
      Cslib.Complexity.encVertexCoverInstance encMSPBudgetedDecision := by
  unfold vertexCoverToMSPBudgeted
  have hGraph : ComputableInPolyTime Cslib.Complexity.VertexCoverInstance.graph
      Cslib.Complexity.encVertexCoverInstance Cslib.Complexity.encGraph := by fun_prop
  have hVerts : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance => x.graph.vertices)
      Cslib.Complexity.encVertexCoverInstance (encList encNat) := by fun_prop
  have hK : ComputableInPolyTime Cslib.Complexity.VertexCoverInstance.k
      Cslib.Complexity.encVertexCoverInstance encNat := by fun_prop
  have hDistLen : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance => x.graph.distinctVertices.length)
      Cslib.Complexity.encVertexCoverInstance encNat :=
    unary_to_binary.comp ((length_list encNat).comp
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hGraph))
  have hE : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance =>
        (Cslib.Complexity.VertexCover.declaredEdges x.graph).filter fun e => decide (e.1 ≠ e.2))
      Cslib.Complexity.encVertexCoverInstance (encList (encPair encNat encNat)) := by
    refine filterWithInput (Cslib.Complexity.VertexCover.computableInPolyTime_declaredEdges.comp
      hGraph) ?_
    have hPair := snd Cslib.Complexity.encVertexCoverInstance (encPair encNat encNat)
    exact (bool_not.comp (decide_eq' (fst' hPair) (snd' hPair))).of_enc_eq fun _ =>
      congrArg encBool (by simp)
  have hAvails : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance =>
        ((Cslib.Complexity.VertexCover.declaredEdges x.graph).filter
          fun e => decide (e.1 ≠ e.2)).map fun e => [e.1, e.2])
      Cslib.Complexity.encVertexCoverInstance (encList (encList encNat)) := by
    refine mapWithInput hE ?_
    have hPair := snd Cslib.Complexity.encVertexCoverInstance (encPair encNat encNat)
    exact cons' (fst' hPair) (cons' (snd' hPair) (const []))
  have hELen : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance =>
        ((Cslib.Complexity.VertexCover.declaredEdges x.graph).filter
          fun e => decide (e.1 ≠ e.2)).length)
      Cslib.Complexity.encVertexCoverInstance encNat :=
    unary_to_binary.comp ((length_list (encPair encNat encNat)).comp hE)
  have hElse := computableInPolyTime_mspBudgetedDecisionMk
    (computableInPolyTime_mspBudgetedMk
      (computableInPolyTime_mspMk hVerts hAvails) hK) hELen
  exact (ite (binary_lt' hDistLen hK)
    (const (⟨⟨⟨[], []⟩, 0⟩, 1⟩ : MSPBudgetedDecisionInstance)) hElse).of_enc_eq fun _ => rfl

/-- **Budgeted `MSP` (`MSPBudgetedDecision`) is `NP-complete` (`paper.tex:319`)**. -/
public theorem mspBudgetedDecision_npComplete :
    NPCompletePred encMSPBudgetedDecision MSPBudgetedDecision :=
  ⟨mspBudgetedDecision_mem_np,
    Cslib.Complexity.VertexCover_npHard.trans
      ⟨vertexCoverToMSPBudgeted, computableInPolyTime_vertexCoverToMSPBudgeted,
        fun x => (vertexCoverToMSPBudgeted_mem_iff x).symm⟩⟩

/-- Exact equivalence between `MSPBudgetedDecision` and `mspBudgetedOpt`. -/
public theorem mem_mspBudgetedDecision_iff_le_mspBudgetedOpt (x : MSPBudgetedDecisionInstance) :
    x ∈ MSPBudgetedDecision ↔ x.minAttendees ≤ mspBudgetedOpt x.budgeted := by
  let R : Set ℕ := {r : ℕ | ∃ S : Finset ℕ, (∀ t ∈ S, t ∈ x.budgeted.msp.slots) ∧
    S.card ≤ x.budgeted.maxSlots ∧ mspAttendingCount x.budgeted.msp S.toList = r}
  have hBdd : BddAbove R := ⟨x.budgeted.msp.availabilities.length, by
    rintro r ⟨S, _, _, rfl⟩
    exact List.countP_le_length⟩
  have hNe : R.Nonempty := ⟨_, ∅, by simp, Nat.zero_le _, rfl⟩
  constructor
  · rintro ⟨S, hSub, hCard, hGe⟩
    exact hGe.trans (le_csSup hBdd ⟨S, hSub, hCard, rfl⟩)
  · intro hGe
    obtain ⟨S, hSub, hCard, hEq⟩ := Nat.sSup_mem hNe hBdd
    exact ⟨S, hSub, hCard, hEq.symm ▸ hGe⟩

/-- **Computing `mspBudgetedOpt` (`MSP`, `paper.tex:319`) in polynomial time implies `P = NP`**. -/
public theorem p_eq_np_of_computableInPolyTime_mspBudgetedOpt
    (hOpt : ComputableInPolyTime mspBudgetedOpt encMSPBudgeted encNat)
    {γ : Type} (enc : γ ↪ List Bool) :
    PClass enc = NPClass enc :=
  p_eq_np_of_computableInPolyTime_maxOpt
    (proj := MSPBudgetedDecisionInstance.budgeted)
    (goal := MSPBudgetedDecisionInstance.minAttendees)
    (computableInPolyTime_mspBudgetedDecisionBudgeted id')
    (computableInPolyTime_mspBudgetedDecisionMin id')
    mem_mspBudgetedDecision_iff_le_mspBudgetedOpt
    mspBudgetedDecision_npComplete.2
    hOpt enc

/-! #### Repaired Formulation 2: Conflict-Free Multi-Meeting Scheduling (`MSPConflictDecision`) -/

private def slotAssignLookup (x : MSPConflictInstance) (assign : List ℕ) (m : ℕ) : ℕ :=
  let raw := assign.getD (x.meetings.idxOf m) 0
  x.slots.getD (if decide (raw < x.slots.length) then raw else 0) 0

private def mspParticipantSatisfiedBool (x : MSPConflictInstance) (assign : List ℕ)
    (p : ParticipantScheduleReq) : Bool :=
  p.requiredMeetings.all (fun m =>
    !decide (m ∈ x.meetings) ||
      (decide (slotAssignLookup x assign m ∈ x.slots) &&
        decide (slotAssignLookup x assign m ∈ p.availableSlots))) &&
  p.requiredMeetings.all (fun m₁ =>
    p.requiredMeetings.all (fun m₂ =>
      !(decide (m₁ ∈ x.meetings) && decide (m₂ ∈ x.meetings) && decide (m₁ ≠ m₂)) ||
        decide (slotAssignLookup x assign m₁ ≠ slotAssignLookup x assign m₂)))

private theorem length_encList_encUnary_le' {cols : List ℕ} {B : ℕ} (hB : ∀ c ∈ cols, c ≤ B) :
    (encList encUnary cols).length ≤ cols.length * (2 * B + 1) := by
  induction cols with
  | nil => simp
  | cons c cs ih =>
    have hc : c ≤ B := hB c List.mem_cons_self
    have hcs := ih fun x hx => hB x (List.mem_cons_of_mem c hx)
    simp only [encList_cons, List.length_append, length_frame, encUnary_apply,
      List.length_replicate, List.length_cons]
    have hMul : (cs.length + 1) * (2 * B + 1) = cs.length * (2 * B + 1) + (2 * B + 1) := by ring
    rw [hMul]
    omega

/-- **`MSPConflictDecision` belongs to `NP` (`paper.tex:318-319`)**. -/
public theorem mspConflictDecision_mem_np :
    MSPConflictDecision ∈ NPClass encMSPConflict := by
  let encW : List ℕ ↪ List Bool := encList encUnary
  let check : MSPConflictInstance × List ℕ → Bool := fun q =>
    (q.1.meetings.isEmpty || !q.1.slots.isEmpty) &&
      decide (q.1.minSatisfied ≤ q.1.participants.countP (mspParticipantSatisfiedBool q.1 q.2))
  have hSlotAt : ComputableInPolyTime
      (fun r : (MSPConflictInstance × List ℕ) × ℕ => slotAssignLookup r.1.1 r.1.2 r.2)
      (encPair (encPair encMSPConflict encW) encNat) encNat := by
    unfold slotAssignLookup
    have hX := (fst encMSPConflict encW).comp (fst _ encNat)
    have hAss := (snd encMSPConflict encW).comp (fst _ encNat)
    have hM := snd (encPair encMSPConflict encW) encNat
    have hMeetIdx := idxOfWithInput (computableInPolyTime_mspConflictMeetings hX) hM
    have hRaw := listGetDWithInput hAss hMeetIdx 0
    have hSlots := computableInPolyTime_mspConflictSlots hX
    have hSlotsLen := (length_list encNat).comp hSlots
    have hSafeIdx := ite (unary_lt' hRaw hSlotsLen) hRaw (const 0)
    exact listGetDWithInput hSlots hSafeIdx 0
  have hPartBool : ComputableInPolyTime
      (fun r : (MSPConflictInstance × List ℕ) × ParticipantScheduleReq =>
        mspParticipantSatisfiedBool r.1.1 r.1.2 r.2)
      (encPair (encPair encMSPConflict encW) encParticipantReq) encBool := by
    let encRP := encPair (encPair encMSPConflict encW) encParticipantReq
    let encRPN := encPair encRP encNat
    let encRPNN := encPair encRPN encNat
    have hReq := computableInPolyTime_participantReqMeetings
      (snd (encPair encMSPConflict encW) encParticipantReq)
    let p1Step (r : (MSPConflictInstance × List ℕ) × ParticipantScheduleReq) (m : ℕ) : Bool :=
      !decide (m ∈ r.1.1.meetings) ||
        (decide (slotAssignLookup r.1.1 r.1.2 m ∈ r.1.1.slots) &&
          decide (slotAssignLookup r.1.1 r.1.2 m ∈ r.2.availableSlots))
    have hP1Step : ComputableInPolyTime
        (fun s : ((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ => p1Step s.1 s.2)
        encRPN encBool := by
      have hS1 := fst encRP encNat
      have hX := fst' (fst' hS1)
      have hP := snd' hS1
      have hM := snd encRP encNat
      have hS : ComputableInPolyTime
          (fun s : ((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ =>
            slotAssignLookup s.1.1.1 s.1.1.2 s.2) encRPN encNat :=
        (hSlotAt.comp ((fst' hS1).prod hM)).of_enc_eq fun _ => rfl
      have hMemMeet : ComputableInPolyTime
          (fun s : ((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ =>
            decide (s.2 ∈ s.1.1.1.meetings)) encRPN encBool := by
        have hAny := anyWithInput
          (test := fun (s : ((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ) u =>
            decide (u = s.2))
          (computableInPolyTime_mspConflictMeetings hX)
          (decide_eq' (snd encRPN encNat) (snd' (fst encRPN encNat)))
        exact hAny.of_enc_eq fun _ =>
          congrArg encBool (by rw [Bool.eq_iff_iff, List.any_eq_true]; simp [eq_comm])
      have hSLookupSub : ComputableInPolyTime
          (fun t : (((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ) × ℕ =>
            slotAssignLookup t.1.1.1.1 t.1.1.1.2 t.1.2)
          (encPair encRPN encNat) encNat :=
        (hS.comp (fst encRPN encNat)).of_enc_eq fun _ => rfl
      have hMemSlots : ComputableInPolyTime
          (fun s : ((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ =>
            decide (slotAssignLookup s.1.1.1 s.1.1.2 s.2 ∈ s.1.1.1.slots)) encRPN encBool := by
        have hAny := anyWithInput
          (test := fun (s : ((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ) u =>
            decide (u = slotAssignLookup s.1.1.1 s.1.1.2 s.2))
          (computableInPolyTime_mspConflictSlots hX)
          (decide_eq' (snd encRPN encNat) hSLookupSub)
        exact hAny.of_enc_eq fun _ =>
          congrArg encBool (by rw [Bool.eq_iff_iff, List.any_eq_true]; simp [eq_comm])
      have hMemAvail : ComputableInPolyTime
          (fun s : ((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ =>
            decide (slotAssignLookup s.1.1.1 s.1.1.2 s.2 ∈ s.1.2.availableSlots))
          encRPN encBool := by
        have hAny := anyWithInput
          (test := fun (s : ((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ) u =>
            decide (u = slotAssignLookup s.1.1.1 s.1.1.2 s.2))
          (computableInPolyTime_participantAvail hP)
          (decide_eq' (snd encRPN encNat) hSLookupSub)
        exact hAny.of_enc_eq fun _ =>
          congrArg encBool (by rw [Bool.eq_iff_iff, List.any_eq_true]; simp [eq_comm])
      exact (bool_or.comp ((bool_not.comp hMemMeet).prod (bool_and' hMemSlots hMemAvail))).of_enc_eq
        fun _ => rfl
    have hPart1 := allWithInput hReq hP1Step
    let p2Inner (s : ((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ) (m₂ : ℕ)
      : Bool :=
      !(decide (s.2 ∈ s.1.1.1.meetings) && decide (m₂ ∈ s.1.1.1.meetings) &&
          decide (s.2 ≠ m₂)) ||
        decide (slotAssignLookup s.1.1.1 s.1.1.2 s.2 ≠ slotAssignLookup s.1.1.1 s.1.1.2 m₂)
    have hP2Inner : ComputableInPolyTime
        (fun w : (((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ) × ℕ =>
          p2Inner w.1 w.2) encRPNN encBool := by
      have hW1 := fst encRPN encNat
      have hBase := fst' hW1
      have hQA := fst' hBase
      have hX := fst' hQA
      have hM1 := snd' hW1
      have hM2 := snd encRPN encNat
      have hS1 : ComputableInPolyTime
          (fun w : (((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ) × ℕ =>
            slotAssignLookup w.1.1.1.1 w.1.1.1.2 w.1.2) encRPNN encNat :=
        (hSlotAt.comp (hQA.prod hM1)).of_enc_eq fun _ => rfl
      have hS2 : ComputableInPolyTime
          (fun w : (((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ) × ℕ =>
            slotAssignLookup w.1.1.1.1 w.1.1.1.2 w.2) encRPNN encNat :=
        (hSlotAt.comp (hQA.prod hM2)).of_enc_eq fun _ => rfl
      have hIn1 : ComputableInPolyTime
          (fun w : (((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ) × ℕ =>
            decide (w.1.2 ∈ w.1.1.1.1.meetings)) encRPNN encBool := by
        have hAny := anyWithInput
          (test :=
            fun (w : (((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ) × ℕ) u =>
              decide (u = w.1.2))
          (computableInPolyTime_mspConflictMeetings hX)
          (decide_eq' (snd encRPNN encNat) (snd' (fst' (fst encRPNN encNat))))
        exact hAny.of_enc_eq fun _ =>
          congrArg encBool (by rw [Bool.eq_iff_iff, List.any_eq_true]; simp [eq_comm])
      have hIn2 : ComputableInPolyTime
          (fun w : (((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ) × ℕ =>
            decide (w.2 ∈ w.1.1.1.1.meetings)) encRPNN encBool := by
        have hAny := anyWithInput
          (test :=
            fun (w : (((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ) × ℕ) u =>
              decide (u = w.2))
          (computableInPolyTime_mspConflictMeetings hX)
          (decide_eq' (snd encRPNN encNat) (snd' (fst encRPNN encNat)))
        exact hAny.of_enc_eq fun _ =>
          congrArg encBool (by rw [Bool.eq_iff_iff, List.any_eq_true]; simp [eq_comm])
      have hNeM : ComputableInPolyTime
          (fun w : (((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ) × ℕ =>
            decide (w.1.2 ≠ w.2)) encRPNN encBool :=
        (bool_not.comp (decide_eq' hM1 hM2)).of_enc_eq fun _ => congrArg encBool (by simp)
      have hNeS : ComputableInPolyTime
          (fun w : (((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ) × ℕ =>
            decide (slotAssignLookup w.1.1.1.1 w.1.1.1.2 w.1.2 ≠
              slotAssignLookup w.1.1.1.1 w.1.1.1.2 w.2)) encRPNN encBool :=
        (bool_not.comp (decide_eq' hS1 hS2)).of_enc_eq fun _ => congrArg encBool (by simp)
      exact (bool_or.comp
        ((bool_not.comp (bool_and' (bool_and' hIn1 hIn2) hNeM)).prod hNeS)).of_enc_eq fun _ => rfl
    let p2Outer (r : (MSPConflictInstance × List ℕ) × ParticipantScheduleReq) (m₁ : ℕ) : Bool :=
      r.2.requiredMeetings.all (p2Inner (r, m₁))
    have hReqSub : ComputableInPolyTime
        (fun s : ((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ =>
          s.1.2.requiredMeetings) encRPN (encList encNat) :=
      computableInPolyTime_participantReqMeetings (snd' (fst encRP encNat))
    have hP2Outer : ComputableInPolyTime
        (fun s : ((MSPConflictInstance × List ℕ) × ParticipantScheduleReq) × ℕ =>
          p2Outer s.1 s.2) encRPN encBool :=
      (allWithInput hReqSub hP2Inner).of_enc_eq fun _ => rfl
    have hPart2 := allWithInput hReq hP2Outer
    exact (bool_and' hPart1 hPart2).of_enc_eq fun _ => rfl
  have hCheck : ComputableInPolyTime check (encPair encMSPConflict encW) encBool := by
    have hX := fst encMSPConflict encW
    have hMeetEmpty := (listIsEmpty' encNat).comp (computableInPolyTime_mspConflictMeetings hX)
    have hSlotEmpty := (listIsEmpty' encNat).comp (computableInPolyTime_mspConflictSlots hX)
    have hGuard := bool_or.comp (hMeetEmpty.prod (bool_not.comp hSlotEmpty))
    have hCnt := unary_to_binary.comp
      (countPWithInput
        (test := fun (q : MSPConflictInstance × List ℕ) (part : ParticipantScheduleReq) =>
          mspParticipantSatisfiedBool q.1 q.2 part)
        (computableInPolyTime_mspConflictParticipants hX) hPartBool)
    have hCmp := binary_le' (computableInPolyTime_mspConflictMin hX) hCnt
    exact (bool_and' hGuard hCmp).of_enc_eq fun _ => rfl
  have hCountPFinset : ∀ (ps : List ParticipantScheduleReq)
      (pred : ParticipantScheduleReq → Bool),
      ps.countP pred =
        ((Finset.univ : Finset (Fin ps.length)).filter fun i => pred ps[i.1]).card := by
    intro ps pred
    induction ps with
    | nil => simp
    | cons p rest ih =>
      rw [List.countP_cons, ih, Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert]
      have hMap : (Finset.univ.map ⟨Fin.succ, Fin.succ_injective rest.length⟩).filter
          (fun i : Fin (p :: rest).length => pred (p :: rest)[i.1]) =
          (Finset.univ.filter fun i : Fin rest.length => pred rest[i.1]).map
            ⟨Fin.succ, Fin.succ_injective rest.length⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨k, rfl⟩, hk⟩
          exact ⟨k, hk, rfl⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨⟨k, rfl⟩, hk⟩
      have hNotMem : (0 : Fin (p :: rest).length) ∉
          (Finset.univ.filter fun i : Fin rest.length => pred rest[i.1]).map
            ⟨Fin.succ, Fin.succ_injective rest.length⟩ := by
        simp [Fin.succ_ne_zero]
      cases hp : pred p
      · simp only [List.getElem_cons_zero, Fin.val_zero, hp, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero, hMap, Finset.card_map]
      · simp only [List.getElem_cons_zero, Fin.val_zero, hp, ↓reduceIte, hMap,
          Finset.card_insert_of_notMem hNotMem, Finset.card_map, Nat.add_comm]
  have hBoolIff : ∀ (x : MSPConflictInstance) (assign : List ℕ) (p : ParticipantScheduleReq),
      mspParticipantSatisfiedBool x assign p = true ↔
        ParticipantSatisfied x (slotAssignLookup x assign) p := by
    intro x assign p
    simp only [mspParticipantSatisfiedBool, Bool.and_eq_true,
      List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine participantSatisfied_of
        (fun m hmReq hm => (h1 m hmReq).resolve_left (by simp [hm]))
        (fun m₁ hm₁ m₂ hm₂ hIn1 hIn2 hne => ?_)
      rcases h2 m₁ hm₁ m₂ hm₂ with (hL | hNe) | hDis
      · rcases hL with hNot1 | hNot2
        · exact (hNot1 hIn1).elim
        · exact (hNot2 hIn2).elim
      · exact (hNe hne).elim
      · exact hDis
    · intro hSat
      refine ⟨fun m hmReq => ?_, fun m₁ hm₁ m₂ hm₂ => ?_⟩
      · by_cases hm : m ∈ x.meetings
        · exact Or.inr (hSat.avail m hmReq hm)
        · exact Or.inl hm
      · by_cases hIn1 : m₁ ∈ x.meetings
        · by_cases hIn2 : m₂ ∈ x.meetings
          · by_cases hne : m₁ ≠ m₂
            · exact Or.inr (hSat.noOverlap m₁ hm₁ m₂ hm₂ hIn1 hIn2 hne)
            · exact Or.inl (Or.inr hne)
          · exact Or.inl (Or.inl (Or.inr hIn2))
        · exact Or.inl (Or.inl (Or.inl hIn1))
  refine mem_NP_of_check (p := Polynomial.C 3 * Polynomial.X ^ 2 + 1)
    (Decoder.list Decoder.unary) hCheck (fun x assign hAcc => ?_) (fun x hx => ?_)
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.isEmpty_iff, decide_eq_true_eq] at hAcc
    obtain ⟨hNonemptyGuard, hCountGe⟩ := hAcc
    refine ⟨slotAssignLookup x assign, fun m hm => ?_,
      (Finset.univ : Finset (Fin x.participants.length)).filter
        fun i => mspParticipantSatisfiedBool x assign x.participants[i.1],
      by rwa [← hCountPFinset], fun i hi => ?_⟩
    · rcases hNonemptyGuard with hNil | hSlotsEmptyFalse
      · simp [hNil] at hm
      · have hSlotsNeNil : x.slots ≠ [] := by
          intro hNil
          simp [hNil] at hSlotsEmptyFalse
        have hPos : 0 < x.slots.length := List.length_pos_of_ne_nil hSlotsNeNil
        unfold slotAssignLookup
        set raw := assign.getD (x.meetings.idxOf m) 0
        have hIdxLt : (if decide (raw < x.slots.length) then raw else 0) < x.slots.length := by
          split_ifs with hLt
          · exact of_decide_eq_true hLt
          · exact hPos
        rw [List.getD_eq_getElem _ _ hIdxLt]
        exact List.getElem_mem hIdxLt
    · exact (hBoolIff x assign x.participants[i.1]).mp (Finset.mem_filter.mp hi).2
  · obtain ⟨σ, hσSlots, I, hICard, hISat⟩ := hx
    by_cases hMeetEmpty : x.meetings = []
    · refine ⟨[], ?_, by simp⟩
      simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, hMeetEmpty, true_or,
        true_and, decide_eq_true_eq, hCountPFinset]
      have hSub : I ⊆ (Finset.univ : Finset (Fin x.participants.length)).filter
          fun i => mspParticipantSatisfiedBool x [] x.participants[i.1] := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hBoolIff]
        exact participantSatisfied_of
          (fun m _ hm => by simp [hMeetEmpty] at hm)
          (fun m₁ _ _ _ hm₁ => by simp [hMeetEmpty] at hm₁)
      exact hICard.trans (Finset.card_le_card hSub)
    · obtain ⟨m₀, hm₀⟩ := List.exists_mem_of_ne_nil x.meetings hMeetEmpty
      have hSlotsNe : x.slots ≠ [] := List.ne_nil_of_mem (hσSlots m₀ hm₀)
      let assign := x.meetings.map fun m =>
        if m ∈ x.meetings then x.slots.idxOf (σ m) else 0
      have hAgree : ∀ m ∈ x.meetings, slotAssignLookup x assign m = σ m := by
        intro m hm
        have hmIdx : x.meetings.idxOf m < x.meetings.length := List.idxOf_lt_length_iff.mpr hm
        have hAssIdx : x.meetings.idxOf m < assign.length := by simpa [assign] using hmIdx
        have hRawEq : assign.getD (x.meetings.idxOf m) 0 = x.slots.idxOf (σ m) := by
          rw [List.getD_eq_getElem _ _ hAssIdx]
          simp [assign, List.getElem_idxOf hmIdx, hm]
        have hsLt : x.slots.idxOf (σ m) < x.slots.length :=
          List.idxOf_lt_length_iff.mpr (hσSlots m hm)
        unfold slotAssignLookup
        simp only [hRawEq, hsLt, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hsLt,
          List.getElem_idxOf hsLt]
      refine ⟨assign, ?_, ?_⟩
      · have hSlotsEmptyFalse : x.slots.isEmpty = false := by
          cases h : x.slots with
          | nil => exact (hSlotsNe h).elim
          | cons _ _ => rfl
        simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          List.isEmpty_iff, decide_eq_true_eq, hCountPFinset]
        refine ⟨Or.inr hSlotsEmptyFalse, ?_⟩
        have hSub : I ⊆ (Finset.univ : Finset (Fin x.participants.length)).filter
            fun i => mspParticipantSatisfiedBool x assign x.participants[i.1] := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hBoolIff]
          have hSatI := hISat i hi
          refine participantSatisfied_of
            (fun m hmReq hmMeet => ?_) (fun m₁ hm₁ m₂ hm₂ hIn1 hIn2 hNe => ?_)
          · rw [hAgree m hmMeet]
            exact hSatI.avail m hmReq hmMeet
          · rw [hAgree m₁ hIn1, hAgree m₂ hIn2]
            exact hSatI.noOverlap m₁ hm₁ m₂ hm₂ hIn1 hIn2 hNe
        exact hICard.trans (Finset.card_le_card hSub)
      · set L := (encMSPConflict x).length
        have hMeetLe : x.meetings.length ≤ L := length_meetings_le_encMSPConflict x
        have hSlotsLe : x.slots.length ≤ L := length_slots_le_encMSPConflict x
        have hAssBnd : ∀ c ∈ assign, c ≤ L := by
          intro c hc
          dsimp only [assign] at hc
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hc
          simp only [hm, ↓reduceIte]
          exact (List.idxOf_lt_length_iff.mpr (hσSlots m hm)).le.trans hSlotsLe
        have hAssLen : (encW assign).length ≤ x.meetings.length * (2 * L + 1) := by
          simpa [assign, encW] using length_encList_encUnary_le' (B := L) hAssBnd
        have hProd : x.meetings.length * (2 * L + 1) ≤ 3 * L ^ 2 + 1 := by
          rcases eq_or_ne L 0 with hL0 | hLPos
          · have hm0 : x.meetings.length = 0 := Nat.eq_zero_of_le_zero (hL0 ▸ hMeetLe)
            simp [hm0]
          · calc x.meetings.length * (2 * L + 1)
                ≤ L * (3 * L) := Nat.mul_le_mul hMeetLe (by omega)
              _ ≤ 3 * L ^ 2 + 1 := by ring_nf; omega
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        exact hAssLen.trans hProd

/-- Polynomial-time reduction from `ThreeColoring` to `MSPConflictDecision` (`paper.tex:318-319`):
vertices become meetings, slots are `[0, 1, 2]`, and each non-loop declared edge `(u, v)` yields a
participant requiring non-overlapping slots for `[u, v]`. -/
@[expose]
public def threeColoringToMSPConflict (G : Cslib.Complexity.Graph) : MSPConflictInstance :=
  let E := (Cslib.Complexity.VertexCover.declaredEdges G).filter fun e => decide (e.1 ≠ e.2)
  ⟨G.vertices, [0, 1, 2], E.map (fun e => ⟨[0, 1, 2], [e.1, e.2]⟩), E.length⟩

/-- Correctness of `threeColoringToMSPConflict`. -/
public theorem threeColoringToMSPConflict_mem_iff (G : Cslib.Complexity.Graph) :
    threeColoringToMSPConflict G ∈ MSPConflictDecision ↔ G ∈ Cslib.Complexity.ThreeColoring := by
  unfold threeColoringToMSPConflict
  set E := (Cslib.Complexity.VertexCover.declaredEdges G).filter fun e => decide (e.1 ≠ e.2)
  rw [mem_MSPConflictDecision, Cslib.Complexity.ThreeColoring, Cslib.Complexity.mem_KColoring_iff]
  constructor
  · rintro ⟨σ, hσSlots, I, hICard, hISat⟩
    dsimp only at hICard hISat hσSlots I
    have hIEqUniv : I = Finset.univ :=
      Finset.eq_univ_of_card I (le_antisymm I.card_le_univ (by simpa using hICard))
    refine ⟨σ, fun v hv => ?_, fun u hu v hv hAdj => ?_⟩
    · have hMem := hσSlots v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      omega
    · rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at hAdj
      have hEdgeCheck : ∀ a b, (a, b) ∈ E → σ a ≠ σ b := by
        intro a b habE
        obtain ⟨j, hjLt, hjEq⟩ := List.getElem_of_mem habE
        have hjMapLt :
            j < (E.map fun e => (⟨[0, 1, 2], [e.1, e.2]⟩ : ParticipantScheduleReq)).length :=
          by simpa using hjLt
        have hSatJ := hISat ⟨j, hjMapLt⟩ (by simp [hIEqUniv])
        simp only [Fin.getElem_fin, List.getElem_map, hjEq] at hSatJ
        have hDecl := List.mem_filter.mp habE
        obtain ⟨_, haV, hbV⟩ := Cslib.Complexity.VertexCover.mem_declaredEdges.mp hDecl.1
        have habNe : a ≠ b := of_decide_eq_true hDecl.2
        exact hSatJ.noOverlap a (by simp) b (by simp) haV hbV habNe
      rcases hAdj with ⟨huv, hMem | hMem⟩
      · exact hEdgeCheck u v (List.mem_filter.mpr
          ⟨Cslib.Complexity.VertexCover.mem_declaredEdges.mpr ⟨hMem, hu, hv⟩, decide_eq_true huv⟩)
      · exact (hEdgeCheck v u (List.mem_filter.mpr
          ⟨Cslib.Complexity.VertexCover.mem_declaredEdges.mpr ⟨hMem, hv, hu⟩,
            decide_eq_true huv.symm⟩)).symm
  · rintro ⟨c, hcBnd, hcAdj⟩
    let σ : ℕ → ℕ := fun m => if m ∈ G.vertices then c m else 0
    dsimp only
    refine ⟨σ, fun m hm => ?_, Finset.univ, by simp, fun i _ => ?_⟩
    · simp only [σ, hm, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      have hLt := hcBnd m hm
      omega
    · have hiLt : i.1 < E.length := by simpa using i.2
      have heMem : E[i.1]'hiLt ∈ E := List.getElem_mem hiLt
      obtain ⟨hDecl, hNeDec⟩ := List.mem_filter.mp heMem
      obtain ⟨hEdge, h1V, h2V⟩ := Cslib.Complexity.VertexCover.mem_declaredEdges.mp hDecl
      have hNe : (E[i.1]'hiLt).1 ≠ (E[i.1]'hiLt).2 := of_decide_eq_true hNeDec
      rw [Fin.getElem_fin, List.getElem_map]
      refine participantSatisfied_of
        (fun m _ hmV => ?_) (fun m₁ hm₁ m₂ hm₂ _ _ hmNe => ?_)
      · have hLt := hcBnd m hmV
        simp only [σ, hmV, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, and_self]
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₁ hm₂
        have hAdj : G.toSimpleGraph.Adj (E[i.1]'hiLt).1 (E[i.1]'hiLt).2 :=
          Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨hNe, Or.inl hEdge⟩
        rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
        · exact (hmNe rfl).elim
        · simp only [σ, h1V, h2V, ↓reduceIte]
          exact hcAdj _ h1V _ h2V hAdj
        · simp only [σ, h1V, h2V, ↓reduceIte]
          exact (hcAdj _ h1V _ h2V hAdj).symm
        · exact (hmNe rfl).elim

/-- `threeColoringToMSPConflict` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_threeColoringToMSPConflict :
    ComputableInPolyTime threeColoringToMSPConflict Cslib.Complexity.encGraph encMSPConflict := by
  unfold threeColoringToMSPConflict
  have hVerts : ComputableInPolyTime Cslib.Complexity.Graph.vertices
      Cslib.Complexity.encGraph (encList encNat) := by fun_prop
  have hE : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (Cslib.Complexity.VertexCover.declaredEdges G).filter fun e => decide (e.1 ≠ e.2))
      Cslib.Complexity.encGraph (encList (encPair encNat encNat)) := by
    refine filterWithInput Cslib.Complexity.VertexCover.computableInPolyTime_declaredEdges ?_
    have hPair := snd Cslib.Complexity.encGraph (encPair encNat encNat)
    exact (bool_not.comp (decide_eq' (fst' hPair) (snd' hPair))).of_enc_eq fun _ =>
      congrArg encBool (by simp)
  have hParts : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        ((Cslib.Complexity.VertexCover.declaredEdges G).filter fun e => decide (e.1 ≠ e.2)).map
          fun e => ParticipantScheduleReq.mk [0, 1, 2] [e.1, e.2])
      Cslib.Complexity.encGraph (encList encParticipantReq) := by
    refine mapWithInput hE ?_
    have hPair := snd Cslib.Complexity.encGraph (encPair encNat encNat)
    exact computableInPolyTime_participantReqMk (const [0, 1, 2])
      (cons' (fst' hPair) (cons' (snd' hPair) (const [])))
  have hELen : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        ((Cslib.Complexity.VertexCover.declaredEdges G).filter fun e => decide (e.1 ≠ e.2)).length)
      Cslib.Complexity.encGraph encNat :=
    unary_to_binary.comp ((length_list (encPair encNat encNat)).comp hE)
  exact (computableInPolyTime_mspConflictMk hVerts (const [0, 1, 2]) hParts hELen).of_enc_eq
    fun _ => rfl

/-- **Conflict-Free Multi-Meeting Scheduling (`MSPConflictDecision`) is `NP-complete`
(`paper.tex:318-319`)**. -/
public theorem mspConflictDecision_npComplete :
    NPCompletePred encMSPConflict MSPConflictDecision :=
  ⟨mspConflictDecision_mem_np,
    Cslib.Complexity.ThreeColoring_npHard.trans
      ⟨threeColoringToMSPConflict, computableInPolyTime_threeColoringToMSPConflict,
        fun G => (threeColoringToMSPConflict_mem_iff G).symm⟩⟩

end Papers.arxiv_2312_14890
