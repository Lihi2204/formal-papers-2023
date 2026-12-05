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

public import Papers.arxiv_2312_01804.FPTPathISCore
public import Papers.arxiv_2312_01804.LenstraSolver
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# FPT Combinatorial and ILP Core for Independent-Set Modules (Theorem 11)

This module formalizes the executable definitions, `S`-agent dissatisfaction formula
(`main.tex:965–969`), integer linear program (`main.tex:981–988`), LP boundedness proof, and
constraint characterization for **Theorem 11** (`main.tex:941`, fixed-parameter tractability in
the minimum number `d = minISModuleCount G` of independent-set modules partitioning `V(G)` for
an arbitrary number `k` of agents).

## Main definitions

* `Papers.arxiv_2312_01804.isModulesReachBool`, `Papers.arxiv_2312_01804.isAssignableMask`,
  `Papers.arxiv_2312_01804.assignableMasks`: executable enumeration of assignable subsets
  `S ⊆ ℐ` whose union is a nonempty antichain in `G`.
* `Papers.arxiv_2312_01804.undomCountOfMask`, `Papers.arxiv_2312_01804.unionCardOfMask`,
  `Papers.arxiv_2312_01804.buildIndepSetILP`: explicit bounded `IntLinearSystem` encoding the
  integer program of `main.tex:981–988` for a guessed subset `𝒜' ⊆ 𝒜`.
* `Papers.arxiv_2312_01804.fptIndepSetDecider`, `Papers.arxiv_2312_01804.isModuleParam`:
  budgeted FPT decider and unary parameter lower bound for Theorem 11.

## Main results

* `Papers.arxiv_2312_01804.dissatisfaction_of_sAgent`: exact dissatisfaction formula
  `dissatisfaction G B = d_S + |⋃ S| - |B|` for any `S`-agent bundle `B`.
* `Papers.arxiv_2312_01804.isBoundedLP_buildIndepSetILP`: LP relaxation boundedness.
* `Papers.arxiv_2312_01804.ilpFeasible_buildIndepSetILP_iff`: exact integer-variable
  characterization of `ILPFeasible (buildIndepSetILP ...)`.
-/

namespace Papers.arxiv_2312_01804

public section

/-! ### Executable Definitions for Theorem 11 -/

/-- Test whether the representative of module `blks[i]` reaches the representative of `blks[j]`. -/
@[expose] def isModulesReachBool (G : DigraphRep) (blks : List (List ℕ)) (i j : ℕ) : Bool :=
  (G.reachFrom ((blks.getD i []).headD 0)).getD ((blks.getD j []).headD 0) false

/-- Test whether bitmask `mask` encodes a nonempty assignable subset `S ⊆ ℐ` (no directed path
between distinct modules in `S`). -/
@[expose] def isAssignableMask (G : DigraphRep) (blks : List (List ℕ)) (mask : ℕ) : Bool :=
  let d := blks.length
  (List.range d).any (fun i => bitTestNat mask i) &&
  (List.range d).all fun i =>
    (List.range d).all fun j =>
      !(bitTestNat mask i && bitTestNat mask j && !(i == j)) ||
        !(isModulesReachBool G blks i j)

/-- List of all assignable masks `< cap`. -/
@[expose] def assignableMasks (G : DigraphRep) (blks : List (List ℕ)) (cap : ℕ) : List ℕ :=
  (List.range cap).filter fun mask => isAssignableMask G blks mask

/-- Guaranteed undominated vertex count `d_S = |V \ dominatedSet G (⋃_{I ∈ S} I)|` for mask `S`. -/
@[expose] def undomCountOfMask (G : DigraphRep) (blks : List (List ℕ)) (mask : ℕ) : ℕ :=
  (List.range G.numVertices).countP fun w =>
    !((List.range blks.length).any fun i =>
      bitTestNat mask i &&
        ((blks.getD i []).any (fun x => x == w) ||
         (G.reachFrom ((blks.getD i []).headD 0)).getD w false))

/-- Total cardinality `|⋃_{I ∈ S} I|` of the modules selected by bitmask `mask`. -/
@[expose] def unionCardOfMask (blks : List (List ℕ)) (mask : ℕ) : ℕ :=
  (((List.range blks.length).filter fun i => bitTestNat mask i).map
    fun i => (blks.getD i []).length).sum

/-- Extract the active assignable masks `𝒜'` selected by `subMask` from `assigns`. -/
@[expose] def activeMasksOfSubMask (assigns : List ℕ) (subMask : ℕ) : List ℕ :=
  ((List.range assigns.length).filter fun idx => bitTestNat subMask idx).map
    fun idx => assigns.getD idx 0

/-- Flatten all `(sIdx, iIdx)` pairs with `sIdx < act.length`, `iIdx < d`, and `I_{iIdx} ∈ S`. -/
@[expose] def activePairsOfMasks (d : ℕ) (act : List ℕ) : List (ℕ × ℕ) :=
  (List.range act.length).flatMap fun sIdx =>
    ((List.range d).filter fun iIdx => bitTestNat (act.getD sIdx 0) iIdx).map
      fun iIdx => (sIdx, iIdx)

/-- Bounded integer linear program (`main.tex:981–988`, augmented with redundant box bounds
`x_S ≤ k`, `0 ≤ y_{S,I} ≤ |I|`) testing existence of a feasible allocation matching `subMask`. -/
@[expose] def buildIndepSetILP (G : DigraphRep) (k δ : ℕ) (blks : List (List ℕ))
    (assigns : List ℕ) (subMask : ℕ) : IntLinearSystem :=
  let act := activeMasksOfSubMask assigns subMask
  let pairs := activePairsOfMasks blks.length act
  let p := act.length + pairs.length
  let dissatRows : List (List ℤ × ℤ) :=
    (List.range act.length).map fun sIdx =>
      let S := act.getD sIdx 0
      let c : ℤ := ((undomCountOfMask G blks S + unionCardOfMask blks S : ℕ) : ℤ) - (δ : ℤ)
      ((List.range p).map fun col =>
        if col == sIdx then c
        else if decide (act.length ≤ col) &&
          ((pairs.getD (col - act.length) (0, 0)).1 == sIdx) then (-1 : ℤ)
        else 0, (0 : ℤ))
  let agentSumRows : List (List ℤ × ℤ) :=
    [ ((List.range p).map fun col => if decide (col < act.length) then (1 : ℤ) else 0, (k : ℤ)),
      ((List.range p).map fun col => if decide (col < act.length) then (-1 : ℤ) else 0, -(k : ℤ)) ]
  let modCapRows : List (List ℤ × ℤ) :=
    (List.range blks.length).map fun iIdx =>
      ((List.range p).map fun col =>
        if decide (act.length ≤ col) &&
          ((pairs.getD (col - act.length) (0, 0)).2 == iIdx) then (1 : ℤ)
        else 0, ((blks.getD iIdx []).length : ℤ))
  let xBoundRows : List (List ℤ × ℤ) :=
    (List.range act.length).flatMap fun sIdx =>
      [ ((List.range p).map fun col => if col == sIdx then (-1 : ℤ) else 0, (-1 : ℤ)),
        ((List.range p).map fun col => if col == sIdx then (1 : ℤ) else 0, (k : ℤ)) ]
  let yBoundRows : List (List ℤ × ℤ) :=
    (List.range pairs.length).flatMap fun qIdx =>
      let pr := pairs.getD qIdx (0, 0)
      [ ((List.range p).map fun col =>
          if col == pr.1 then (1 : ℤ)
          else if col == act.length + qIdx then (-1 : ℤ)
          else 0, (0 : ℤ)),
        ((List.range p).map fun col => if col == act.length + qIdx then (-1 : ℤ) else 0, (0 : ℤ)),
        ((List.range p).map fun col => if col == act.length + qIdx then (1 : ℤ) else 0,
          ((blks.getD pr.2 []).length : ℤ)) ]
  ⟨p, dissatRows ++ agentSumRows ++ modCapRows ++ xBoundRows ++ yBoundRows⟩

/-- Budgeted FPT decider for Theorem 11 (`main.tex:941`): checks DAGness and trivial agent counts,
computes the unique minimum IS-module partition `computeISModularPartition`, enumerates assignable
subsets, and calls `lenstraDecider` on `buildIndepSetILP` for each nonempty guess `subMask`. -/
@[expose] def fptIndepSetDecider (p : MinMaxInstance × ℕ) : Bool :=
  let inst := p.1
  let budget := p.2
  if !inst.graph.isDAGBool then false
  else if decide (inst.numAgents = 0) then true
  else if decide (inst.graph.numVertices < inst.numAgents) then
    decide (inst.graph.numVertices ≤ inst.threshold)
  else
    let k := min inst.graph.numVertices inst.numAgents
    let δ := min inst.graph.numVertices inst.threshold
    let blks := computeISModularPartition inst.graph
    let cap1 := capTwoPow budget blks.length
    let assigns := assignableMasks inst.graph blks cap1
    let cap2 := capTwoPow budget assigns.length
    (List.range cap2).any fun subMask =>
      !(subMask == 0) &&
        lenstraDecider (buildIndepSetILP inst.graph k δ blks assigns subMask, budget)

/-- Unary polynomial-time computable parameter `ν(inst) ≤ minISModuleCount G` for Theorem 11. -/
@[expose] def isModuleParam (inst : MinMaxInstance) : ℕ :=
  if inst.graph.isDAGBool then (computeISModularPartition inst.graph).length else 0

theorem assignableMasks_eq (G : DigraphRep) (blks : List (List ℕ)) (cap : ℕ) :
    assignableMasks G blks cap =
      (List.range cap).filter fun mask => isAssignableMask G blks mask := rfl

theorem activeMasksOfSubMask_eq (assigns : List ℕ) (subMask : ℕ) :
    activeMasksOfSubMask assigns subMask =
      ((List.range assigns.length).filter fun idx => bitTestNat subMask idx).map
        fun idx => assigns.getD idx 0 := rfl

theorem buildIndepSetILP_rows_length (G : DigraphRep) (k δ : ℕ) (blks : List (List ℕ))
    (assigns : List ℕ) (subMask : ℕ) :
    (buildIndepSetILP G k δ blks assigns subMask).rows.length =
      3 * (activeMasksOfSubMask assigns subMask).length +
      3 * (activePairsOfMasks blks.length (activeMasksOfSubMask assigns subMask)).length +
      blks.length + 2 := by
  dsimp only [buildIndepSetILP]
  simp only [List.length_append, List.length_flatMap, List.length_map, List.length_range,
    List.length_cons, List.length_nil]
  have hsum2 : ((List.range (activeMasksOfSubMask assigns subMask).length).map fun _ => 2).sum =
      2 * (activeMasksOfSubMask assigns subMask).length := by simp [mul_comm]
  have hsum3 : ((List.range (activePairsOfMasks blks.length
      (activeMasksOfSubMask assigns subMask)).length).map fun _ => 3).sum =
      3 * (activePairsOfMasks blks.length (activeMasksOfSubMask assigns subMask)).length := by
    simp [mul_comm]
  change (activeMasksOfSubMask assigns subMask).length + (0 + 1 + 1) + blks.length +
    ((List.range (activeMasksOfSubMask assigns subMask).length).map fun _ => 0 + 1 + 1).sum +
    ((List.range (activePairsOfMasks blks.length
      (activeMasksOfSubMask assigns subMask)).length).map fun _ => 0 + 1 + 1 + 1).sum = _
  simp only [zero_add]
  rw [hsum2, hsum3]; omega

theorem fptIndepSetDecider_eq (p : MinMaxInstance × ℕ) :
    fptIndepSetDecider p =
      (let inst := p.1
      let budget := p.2
      if !inst.graph.isDAGBool then false
      else if decide (inst.numAgents = 0) then true
      else if decide (inst.graph.numVertices < inst.numAgents) then
        decide (inst.graph.numVertices ≤ inst.threshold)
      else
        let k := min inst.graph.numVertices inst.numAgents
        let δ := min inst.graph.numVertices inst.threshold
        let blks := computeISModularPartition inst.graph
        let cap1 := capTwoPow budget blks.length
        let assigns := assignableMasks inst.graph blks cap1
        let cap2 := capTwoPow budget assigns.length
        (List.range cap2).any fun subMask =>
          !(subMask == 0) &&
            lenstraDecider (buildIndepSetILP inst.graph k δ blks assigns subMask, budget)) := rfl

theorem isModuleParam_eq (inst : MinMaxInstance) :
    isModuleParam inst =
      (if inst.graph.isDAGBool then (computeISModularPartition inst.graph).length else 0) := rfl

/-! ### Bitmask Encoding and Module-Partition Helpers -/

/-- Encode a Boolean predicate on `{0, ..., m - 1}` as a bitmask `< 2 ^ m`. -/
def maskOfPred (m : ℕ) (P : ℕ → Bool) : ℕ :=
  (List.range m).foldl (fun acc i => if P i then acc + 2 ^ i else acc) 0

/-- `maskOfPred m P` is strictly below `2 ^ m` and reproduces `P` on every index `j < m`. -/
theorem maskOfPred_spec (m : ℕ) (P : ℕ → Bool) :
    maskOfPred m P < 2 ^ m ∧ ∀ j < m, bitTestNat (maskOfPred m P) j = P j := by
  induction m with
  | zero =>
    refine ⟨by simp [maskOfPred], fun j hj => by omega⟩
  | succ m ih =>
    obtain ⟨hlt, hbit⟩ := ih
    have hstep : maskOfPred (m + 1) P =
        maskOfPred m P + if P m then 2 ^ m else 0 := by
      simp only [maskOfPred, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases P m <;> simp
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hstep, pow_succ]
      cases P m <;> simp <;> omega
    · rw [Bool.eq_iff_iff, bitTestNat_eq_true_iff, hstep]
      by_cases hjm : j < m
      · have hmul : 2 ^ m = 2 ^ j * (2 * 2 ^ (m - 1 - j)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        cases hPm : P m
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          rw [← bitTestNat_eq_true_iff, hbit j hjm]
        · simp only [↓reduceIte, hmul]
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos j),
            Nat.add_mul_mod_self_left, ← bitTestNat_eq_true_iff, hbit j hjm]
      · have hjeq : j = m := by omega
        subst hjeq
        have hzero : maskOfPred j P / 2 ^ j = 0 := Nat.div_eq_of_lt hlt
        cases hPj : P j
        · simp [hzero]
        · simp only [↓reduceIte]
          rw [Nat.add_div_right _ (Nat.two_pow_pos j), hzero]
          simp

/-- Partition invariants of `computeISModularPartition G` on any finite DAG `G`. -/
theorem block_props_of_dag (G : DigraphRep) (hDAG : IsDAG G.toDigraph) :
    (∀ i (hi : i < (computeISModularPartition G).length),
      ((computeISModularPartition G)[i]).Nodup ∧
      (computeISModularPartition G)[i] ≠ [] ∧
      (∀ x ∈ (computeISModularPartition G)[i], x < G.numVertices) ∧
      IsIndepSetModule G.toDigraph
        (finsetOfNatList G.numVertices (computeISModularPartition G)[i]) ∧
      (finsetOfNatList G.numVertices (computeISModularPartition G)[i]).card =
        ((computeISModularPartition G)[i]).length) ∧
    (∀ i j (hi : i < (computeISModularPartition G).length)
        (hj : j < (computeISModularPartition G).length), i ≠ j →
      Disjoint (finsetOfNatList G.numVertices (computeISModularPartition G)[i])
        (finsetOfNatList G.numVertices (computeISModularPartition G)[j])) ∧
    (∀ v : Fin G.numVertices, ∃ i, ∃ hi : i < (computeISModularPartition G).length,
      v ∈ finsetOfNatList G.numVertices (computeISModularPartition G)[i]) := by
  classical
  have hspec := computeISModularPartition_spec G hDAG.irrefl
  obtain ⟨hblks, hnd, hft, _⟩ := hspec
  have hpart := isISModularPartition_falseTwinPartition hDAG.irrefl
  obtain ⟨hmod, hpw, hcov⟩ := isISModularPartition_iff.mp hpart
  set blks := computeISModularPartition G
  refine ⟨fun i hi => ?_, fun i j hi hj hne => ?_, fun v => ?_⟩
  · obtain ⟨hbi_nd, hbi_ne, hbi_lt⟩ := hblks blks[i] (List.getElem_mem hi)
    have hmem_ft : finsetOfNatList G.numVertices blks[i] ∈ falseTwinPartition G.toDigraph := by
      rw [← hft, List.mem_toFinset]
      exact List.mem_map.mpr ⟨blks[i], List.getElem_mem hi, rfl⟩
    exact ⟨hbi_nd, hbi_ne, hbi_lt, hmod _ hmem_ft, card_finsetOfNatList hbi_nd hbi_lt⟩
  · have hmem_i : finsetOfNatList G.numVertices blks[i] ∈ falseTwinPartition G.toDigraph := by
      rw [← hft, List.mem_toFinset]
      exact List.mem_map.mpr ⟨blks[i], List.getElem_mem hi, rfl⟩
    have hmem_j : finsetOfNatList G.numVertices blks[j] ∈ falseTwinPartition G.toDigraph := by
      rw [← hft, List.mem_toFinset]
      exact List.mem_map.mpr ⟨blks[j], List.getElem_mem hj, rfl⟩
    have hneq_set : finsetOfNatList G.numVertices blks[i] ≠
        finsetOfNatList G.numVertices blks[j] := by
      intro heq
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have h1 : (blks.map (finsetOfNatList G.numVertices))[i]'(by simp [hi]) =
          (blks.map (finsetOfNatList G.numVertices))[j]'(by simp [hj]) := by simpa using heq
      have hfin : (⟨i, by simp [hi]⟩ : Fin (blks.map (finsetOfNatList G.numVertices)).length) =
          ⟨j, by simp [hj]⟩ := hinj h1
      exact hne (congrArg Fin.val hfin)
    exact hpw hmem_i hmem_j hneq_set
  · have hv : v ∈ (falseTwinPartition G.toDigraph).biUnion id := by
      rw [hcov]; exact Finset.mem_univ v
    obtain ⟨C, hCmem, hvC⟩ := Finset.mem_biUnion.mp hv
    rw [← hft, List.mem_toFinset, List.mem_map] at hCmem
    obtain ⟨b, hb_mem, rfl⟩ := hCmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb_mem
    exact ⟨i, hi, hvC⟩

/-- Union of all module vertex sets selected by bitmask `mask`. -/
def unionOfMask (n : ℕ) (blks : List (List ℕ)) (mask : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin blks.length => bitTestNat mask i.val = true).biUnion
    fun i => finsetOfNatList n blks[i]

/-- Membership characterization for `unionOfMask`. -/
theorem mem_unionOfMask {n : ℕ} {blks : List (List ℕ)} {mask : ℕ} {v : Fin n} :
    v ∈ unionOfMask n blks mask ↔
      ∃ i : Fin blks.length, bitTestNat mask i.val = true ∧ v ∈ finsetOfNatList n blks[i] := by
  simp [unionOfMask]

private theorem headD_mem_block {G : DigraphRep} (hDAG : IsDAG G.toDigraph)
    {i : ℕ} (hi : i < (computeISModularPartition G).length) :
    ∃ hlt : ((computeISModularPartition G).getD i []).headD 0 < G.numVertices,
      (⟨((computeISModularPartition G).getD i []).headD 0, hlt⟩ : Fin G.numVertices) ∈
        finsetOfNatList G.numVertices (computeISModularPartition G)[i] := by
  obtain ⟨hprops, _, _⟩ := block_props_of_dag G hDAG
  obtain ⟨_, hne, hlt, _, _⟩ := hprops i hi
  set blks := computeISModularPartition G
  rw [List.getD_eq_getElem _ _ hi]
  cases hb : blks[i] with
  | nil => exact absurd hb hne
  | cons x xs =>
    have hx_mem : x ∈ blks[i] := by rw [hb]; exact List.mem_cons_self ..
    refine ⟨hlt x hx_mem, ?_⟩
    exact mem_finsetOfNatList.mpr (by simp)

private theorem isModulesReachBool_eq_true_iff (G : DigraphRep) (hDAG : IsDAG G.toDigraph)
    {i j : ℕ} (hi : i < (computeISModularPartition G).length)
    (hj : j < (computeISModularPartition G).length) (hne : i ≠ j) :
    isModulesReachBool G (computeISModularPartition G) i j = true ↔
      ∃ u ∈ finsetOfNatList G.numVertices (computeISModularPartition G)[i],
      ∃ v ∈ finsetOfNatList G.numVertices (computeISModularPartition G)[j],
        Reaches G.toDigraph u v := by
  obtain ⟨hprops, hdisj, _⟩ := block_props_of_dag G hDAG
  set blks := computeISModularPartition G
  obtain ⟨hri_lt, hri_mem⟩ := headD_mem_block hDAG hi
  obtain ⟨hrj_lt, hrj_mem⟩ := headD_mem_block hDAG hj
  have hmod_i : IsModule G.toDigraph (finsetOfNatList G.numVertices blks[i]) :=
    (isIndepSetModule_iff.mp (hprops i hi).2.2.2.1).2.1
  have hmod_j : IsModule G.toDigraph (finsetOfNatList G.numVertices blks[j]) :=
    (isIndepSetModule_iff.mp (hprops j hj).2.2.2.1).2.1
  have hdj := hdisj i j hi hj hne
  have hreach_iff : isModulesReachBool G blks i j = true ↔
      Reaches G.toDigraph ⟨(blks.getD i []).headD 0, hri_lt⟩
        ⟨(blks.getD j []).headD 0, hrj_lt⟩ :=
    G.reachFrom_getD_eq_true_iff ⟨(blks.getD i []).headD 0, hri_lt⟩
      ⟨(blks.getD j []).headD 0, hrj_lt⟩
  rw [hreach_iff]
  constructor
  · intro h
    exact ⟨⟨(blks.getD i []).headD 0, hri_lt⟩, hri_mem,
      ⟨(blks.getD j []).headD 0, hrj_lt⟩, hrj_mem, h⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    have hv_not_i : v ∉ finsetOfNatList G.numVertices blks[i] :=
      Finset.disjoint_right.mp hdj hv
    have hri_not_j : (⟨(blks.getD i []).headD 0, hri_lt⟩ : Fin G.numVertices) ∉
        finsetOfNatList G.numVertices blks[j] :=
      Finset.disjoint_left.mp hdj hri_mem
    have h1 : Reaches G.toDigraph ⟨(blks.getD i []).headD 0, hri_lt⟩ v :=
      (reaches_of_isModule_left hmod_i hu hri_mem hv_not_i).mp huv
    exact (reaches_of_isModule_right hmod_j hri_not_j hv hrj_mem).mp h1

/-- `isAssignableMask` holds iff `unionOfMask` is a nonempty antichain in `G`. -/
theorem isAssignableMask_eq_true_iff (G : DigraphRep) (hDAG : IsDAG G.toDigraph) (mask : ℕ) :
    isAssignableMask G (computeISModularPartition G) mask = true ↔
      (unionOfMask G.numVertices (computeISModularPartition G) mask).Nonempty ∧
      IsAntichain G.toDigraph (unionOfMask G.numVertices (computeISModularPartition G) mask) := by
  obtain ⟨hprops, hdisj, _⟩ := block_props_of_dag G hDAG
  set blks := computeISModularPartition G
  simp only [isAssignableMask, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨i, hi, hbi⟩, hall⟩
    refine ⟨?_, isAntichain_iff.mpr fun u hu v hv hne huv => ?_⟩
    · obtain ⟨hri_lt, hri_mem⟩ := headD_mem_block hDAG hi
      exact ⟨⟨(blks.getD i []).headD 0, hri_lt⟩,
        mem_unionOfMask.mpr ⟨⟨i, hi⟩, hbi, hri_mem⟩⟩
    · obtain ⟨i, hbi, hui⟩ := mem_unionOfMask.mp hu
      obtain ⟨j, hbj, hvj⟩ := mem_unionOfMask.mp hv
      by_cases hij : i = j
      · subst hij
        exact not_reaches_of_mem_isIndepSetModule hDAG (hprops i.val i.isLt).2.2.2.1
          hui hvj hne huv
      · have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hstep := hall i.val i.isLt j.val j.isLt
        rcases hstep with h1 | h2
        · simp [hbi, hbj, beq_false_of_ne hne_val] at h1
        · have hreach := (isModulesReachBool_eq_true_iff G hDAG i.isLt j.isLt hne_val).mpr
            ⟨u, hui, v, hvj, huv⟩
          rw [h2] at hreach; simp at hreach
  · rintro ⟨⟨v0, hv0⟩, hanti⟩
    rw [isAntichain_iff] at hanti
    obtain ⟨i0, hbi0, _⟩ := mem_unionOfMask.mp hv0
    refine ⟨⟨i0.val, i0.isLt, hbi0⟩, fun i hi j hj => ?_⟩
    by_cases hcond : bitTestNat mask i = true ∧ bitTestNat mask j = true ∧ i ≠ j
    · obtain ⟨hbi, hbj, hne⟩ := hcond
      right
      cases hrb : isModulesReachBool G blks i j
      · rfl
      · exfalso
        obtain ⟨u, hui, v, hvj, huv⟩ := (isModulesReachBool_eq_true_iff G hDAG hi hj hne).mp hrb
        have huv_ne : u ≠ v := fun heq =>
          Finset.disjoint_left.mp (hdisj i j hi hj hne) hui (heq ▸ hvj)
        exact hanti u (mem_unionOfMask.mpr ⟨⟨i, hi⟩, hbi, hui⟩)
          v (mem_unionOfMask.mpr ⟨⟨j, hj⟩, hbj, hvj⟩) huv_ne huv
    · left
      by_cases h1 : bitTestNat mask i = true
      · by_cases h2 : bitTestNat mask j = true
        · have heq : i = j := by tauto
          simp [h2, heq]
        · simp [h2]
      · simp [h1]

/-- `unionCardOfMask` equals the cardinality of `unionOfMask`. -/
theorem unionCardOfMask_eq_card (G : DigraphRep) (hDAG : IsDAG G.toDigraph) (mask : ℕ) :
    unionCardOfMask (computeISModularPartition G) mask =
      (unionOfMask G.numVertices (computeISModularPartition G) mask).card := by
  classical
  obtain ⟨hprops, hdisj, _⟩ := block_props_of_dag G hDAG
  set blks := computeISModularPartition G
  have hpw : Set.PairwiseDisjoint
      ((Finset.univ.filter fun i : Fin blks.length => bitTestNat mask i.val = true) :
        Set (Fin blks.length))
      (fun i => finsetOfNatList G.numVertices blks[i]) := fun i _ j _ hne =>
    hdisj i.val j.val i.isLt j.isLt (fun h => hne (Fin.ext h))
  rw [unionOfMask, Finset.card_biUnion hpw]
  have hsum_fin :
      ∑ i ∈ Finset.univ.filter (fun i : Fin blks.length => bitTestNat mask i.val = true),
        (finsetOfNatList G.numVertices blks[i]).card =
      ∑ i ∈ (List.range blks.length).toFinset.filter (fun i => bitTestNat mask i = true),
        (blks.getD i []).length := by
    refine Finset.sum_bij (fun i _ => i.val)
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
          List.mem_range] at hi ⊢
        exact ⟨i.isLt, hi⟩)
      (fun _ _ _ _ h => Fin.ext h)
      (fun j hj => by
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_range] at hj
        exact ⟨⟨j, hj.1⟩, by simp [hj.2], rfl⟩)
      (fun i _ => by
        rw [List.getD_eq_getElem _ _ i.isLt]
        exact (hprops i.val i.isLt).2.2.2.2)
  rw [hsum_fin, unionCardOfMask]
  have hnd : ((List.range blks.length).filter fun i => bitTestNat mask i).Nodup :=
    List.nodup_range.filter _
  rw [← List.sum_toFinset _ hnd]
  congr 1; ext i; simp

/-- `undomCountOfMask` equals `|V \ dominatedSet G (unionOfMask ...)|`. -/
theorem undomCountOfMask_eq_card (G : DigraphRep) (hDAG : IsDAG G.toDigraph) (mask : ℕ) :
    undomCountOfMask G (computeISModularPartition G) mask =
      G.numVertices -
        (dominatedSet G.toDigraph
          (unionOfMask G.numVertices (computeISModularPartition G) mask)).card := by
  classical
  obtain ⟨hprops, _, _⟩ := block_props_of_dag G hDAG
  set blks := computeISModularPartition G
  set U := unionOfMask G.numVertices blks mask
  have hpred : ∀ w : Fin G.numVertices,
      ((List.range blks.length).any fun i =>
        bitTestNat mask i &&
          ((blks.getD i []).any (fun x => x == w.val) ||
           (G.reachFrom ((blks.getD i []).headD 0)).getD w.val false)) = true ↔
        w ∈ dominatedSet G.toDigraph U := by
    intro w
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      mem_dominatedSet]
    constructor
    · rintro ⟨i, hi, hbi, hmem | hreach⟩
      · obtain ⟨x, hx_in, rfl⟩ := hmem
        rw [List.getD_eq_getElem _ _ hi] at hx_in
        exact ⟨w, mem_unionOfMask.mpr ⟨⟨i, hi⟩, hbi, mem_finsetOfNatList.mpr hx_in⟩,
          reaches_refl G.toDigraph w⟩
      · obtain ⟨hri_lt, hri_mem⟩ := headD_mem_block hDAG hi
        exact ⟨⟨(blks.getD i []).headD 0, hri_lt⟩,
          mem_unionOfMask.mpr ⟨⟨i, hi⟩, hbi, hri_mem⟩,
          (G.reachFrom_getD_eq_true_iff ⟨(blks.getD i []).headD 0, hri_lt⟩ w).mp hreach⟩
    · rintro ⟨u, huU, huw⟩
      obtain ⟨i, hbi, hui⟩ := mem_unionOfMask.mp huU
      refine ⟨i.val, i.isLt, hbi, ?_⟩
      by_cases hwi : w ∈ finsetOfNatList G.numVertices blks[i]
      · left
        refine ⟨w.val, ?_, rfl⟩
        rw [List.getD_eq_getElem _ _ i.isLt]
        exact mem_finsetOfNatList.mp hwi
      · right
        obtain ⟨hri_lt, hri_mem⟩ := headD_mem_block hDAG i.isLt
        have hmod_i := (isIndepSetModule_iff.mp (hprops i.val i.isLt).2.2.2.1).2.1
        have hreach_ri : Reaches G.toDigraph ⟨(blks.getD i.val []).headD 0, hri_lt⟩ w :=
          (reaches_of_isModule_left hmod_i hui hri_mem hwi).mp huw
        exact (G.reachFrom_getD_eq_true_iff ⟨(blks.getD i.val []).headD 0, hri_lt⟩ w).mpr hreach_ri
  have hcard : undomCountOfMask G blks mask = (Finset.univ \ dominatedSet G.toDigraph U).card := by
    unfold undomCountOfMask
    rw [List.countP_eq_length_filter]
    have hnd : ((List.range G.numVertices).filter fun w =>
        !((List.range blks.length).any fun i =>
          bitTestNat mask i &&
            ((blks.getD i []).any (fun x => x == w) ||
             (G.reachFrom ((blks.getD i []).headD 0)).getD w false))).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun w hw => ⟨w, (List.mem_range.mp (List.mem_filter.mp
        (List.mem_toFinset.mp hw)).1)⟩)
      (fun w hw => by
        have hf := List.mem_filter.mp (List.mem_toFinset.mp hw)
        have hlt := List.mem_range.mp hf.1
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, fun hdom => ?_⟩
        have ht := (hpred ⟨w, hlt⟩).mpr hdom
        have hf2 := hf.2
        rw [ht] at hf2
        simp at hf2)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun w hw => by
        rw [Finset.mem_sdiff] at hw
        refine ⟨w.val, ?_, Fin.ext rfl⟩
        rw [List.mem_toFinset, List.mem_filter, List.mem_range]
        refine ⟨w.isLt, ?_⟩
        cases h : (List.range blks.length).any (fun i =>
            bitTestNat mask i &&
              ((blks.getD i []).any (fun x => x == w.val) ||
               (G.reachFrom ((blks.getD i []).headD 0)).getD w.val false))
        · rfl
        · exact absurd ((hpred w).mp h) hw.2)
  rw [hcard, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

/-! ### Exact Dissatisfaction Formula for an `S`-Agent -/

/-- For an assignable mask `S` and any bundle `B ⊆ U_S` intersecting every module `I ∈ S`,
the dominated set of `B` is `(dominatedSet G U_S \ U_S) ∪ B`, yielding the exact dissatisfaction
formula `dissatisfaction G B = d_S + |U_S| - |B|` (`main.tex:965–969`). -/
theorem dissatisfaction_of_sAgent (G : DigraphRep) (hDAG : IsDAG G.toDigraph)
    {mask : ℕ} (hassign : isAssignableMask G (computeISModularPartition G) mask = true)
    {B : Finset (Fin G.numVertices)}
    (hsub : B ⊆ unionOfMask G.numVertices (computeISModularPartition G) mask)
    (hhit : ∀ i : Fin (computeISModularPartition G).length, bitTestNat mask i.val = true →
      (B ∩ finsetOfNatList G.numVertices (computeISModularPartition G)[i]).Nonempty) :
    G.numVertices - (dominatedSet G.toDigraph B).card =
      undomCountOfMask G (computeISModularPartition G) mask +
        unionCardOfMask (computeISModularPartition G) mask - B.card ∧
    B.card ≤ unionCardOfMask (computeISModularPartition G) mask := by
  classical
  obtain ⟨hprops, _, _⟩ := block_props_of_dag G hDAG
  set blks := computeISModularPartition G
  set U := unionOfMask G.numVertices blks mask
  obtain ⟨_, hanti⟩ := (isAssignableMask_eq_true_iff G hDAG mask).mp hassign
  rw [isAntichain_iff] at hanti
  have hdom_eq : dominatedSet G.toDigraph B = (dominatedSet G.toDigraph U \ U) ∪ B := by
    ext w
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hw
      by_cases hwU : w ∈ U
      · right
        obtain ⟨b, hbB, hbw⟩ := mem_dominatedSet.mp hw
        by_contra hwb
        exact hanti b (hsub hbB) w hwU (fun heq => hwb (heq ▸ hbB)) hbw
      · left
        exact ⟨dominatedSet_mono hsub hw, hwU⟩
    · rintro (⟨hwdom, hwU⟩ | hwB)
      · obtain ⟨u, huU, huw⟩ := mem_dominatedSet.mp hwdom
        obtain ⟨i, hbi, hui⟩ := mem_unionOfMask.mp huU
        obtain ⟨b, hb⟩ := hhit i hbi
        obtain ⟨hbB, hbi_mem⟩ := Finset.mem_inter.mp hb
        have hwi_not : w ∉ finsetOfNatList G.numVertices blks[i] := fun hwi =>
          hwU (mem_unionOfMask.mpr ⟨i, hbi, hwi⟩)
        have hmod_i := (isIndepSetModule_iff.mp (hprops i.val i.isLt).2.2.2.1).2.1
        exact mem_dominatedSet.mpr
          ⟨b, hbB, (reaches_of_isModule_left hmod_i hui hbi_mem hwi_not).mp huw⟩
      · exact subset_dominatedSet G.toDigraph B hwB
  have hdisj : Disjoint (dominatedSet G.toDigraph U \ U) B :=
    disjoint_sdiff_self_left.mono_right hsub
  have hU_sub_dom : U ⊆ dominatedSet G.toDigraph U := subset_dominatedSet G.toDigraph U
  have hdom_le : (dominatedSet G.toDigraph U).card ≤ G.numVertices := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (dominatedSet G.toDigraph U)
  have hU_le_dom : U.card ≤ (dominatedSet G.toDigraph U).card := Finset.card_le_card hU_sub_dom
  have hB_le_U : B.card ≤ U.card := Finset.card_le_card hsub
  have hcard_domB : (dominatedSet G.toDigraph B).card =
      (dominatedSet G.toDigraph U).card - U.card + B.card := by
    rw [hdom_eq, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hU_sub_dom]
  rw [undomCountOfMask_eq_card G hDAG mask, unionCardOfMask_eq_card G hDAG mask]
  refine ⟨?_, hB_le_U⟩
  change G.numVertices - (dominatedSet G.toDigraph B).card =
    G.numVertices - (dominatedSet G.toDigraph U).card + U.card - B.card
  omega

/-! ### Boundedness and Structural Properties of `buildIndepSetILP` -/

/-- Bounds and bitmask membership for every pair in `activePairsOfMasks`. -/
theorem activePairsOfMasks_mem_lt {d : ℕ} {act : List ℕ} {pr : ℕ × ℕ}
    (h : pr ∈ activePairsOfMasks d act) :
    pr.1 < act.length ∧ pr.2 < d ∧ bitTestNat (act.getD pr.1 0) pr.2 = true := by
  simp only [activePairsOfMasks, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range] at h
  obtain ⟨sIdx, hs, iIdx, ⟨hi, hbit⟩, rfl⟩ := h
  exact ⟨hs, hi, hbit⟩

/-- `activePairsOfMasks` contains no duplicate pairs. -/
theorem activePairsOfMasks_nodup (d : ℕ) (act : List ℕ) :
    (activePairsOfMasks d act).Nodup := by
  unfold activePairsOfMasks
  rw [List.nodup_flatMap]
  refine ⟨fun sIdx _ => (List.nodup_range.filter _).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine List.nodup_range.imp_of_mem fun {s₁ s₂} _ _ hne pr h1 h2 => ?_
  simp only [List.mem_map] at h1 h2
  obtain ⟨_, _, rfl⟩ := h1
  obtain ⟨_, _, heq⟩ := h2
  exact hne (Prod.mk.inj heq).1.symm

/-- Length upper bound `(activePairsOfMasks d act).length ≤ act.length * d`. -/
theorem activePairsOfMasks_length_le (d : ℕ) (act : List ℕ) :
    (activePairsOfMasks d act).length ≤ act.length * d := by
  have hsum_le : ∀ (L : List ℕ) (f : ℕ → ℕ), (∀ a ∈ L, f a ≤ d) →
      (L.map f).sum ≤ (L.map fun _ => d).sum := by
    intro L f
    induction L with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hle
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hle a (List.mem_cons_self ..))
        (ih fun x hx => hle x (List.mem_cons_of_mem a hx))
  unfold activePairsOfMasks
  rw [List.length_flatMap]
  calc ((List.range act.length).map _).sum
      ≤ ((List.range act.length).map fun _ => d).sum :=
        hsum_le _ _ fun sIdx _ => by
          rw [List.length_map]
          exact le_trans (List.length_filter_le _ _) (by simp)
    _ = act.length * d := by simp

/-- The LP relaxation of `buildIndepSetILP` is always bounded (`x_S ∈ [1, k]`,
`y_{S,I} ∈ [0, |I|]`). -/
theorem isBoundedLP_buildIndepSetILP (G : DigraphRep) (k δ : ℕ) (blks : List (List ℕ))
    (assigns : List ℕ) (subMask : ℕ) :
    IsBoundedLP (buildIndepSetILP G k δ blks assigns subMask) := by
  set sys := buildIndepSetILP G k δ blks assigns subMask
  set act := activeMasksOfSubMask assigns subMask
  set pairs := activePairsOfMasks blks.length act
  set p := act.length + pairs.length
  set R : ℝ := ((k + blks.foldl (fun acc b => max acc b.length) 0 + 1 : ℕ) : ℝ)
  have hblks_le : ∀ i : ℕ, (blks.getD i []).length ≤
      blks.foldl (fun acc b => max acc b.length) 0 := by
    have hfold : ∀ (L : List (List ℕ)) (init : ℕ),
        init ≤ L.foldl (fun acc b => max acc b.length) init ∧
        ∀ b ∈ L, b.length ≤ L.foldl (fun acc b => max acc b.length) init := by
      intro L
      induction L with
      | nil => intro init; simp
      | cons a tl ih =>
        intro init
        obtain ⟨h1, h2⟩ := ih (max init a.length)
        refine ⟨le_trans (le_max_left _ _) h1, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact le_trans (le_max_right _ _) h1
        · exact h2 b hb'
    intro i
    by_cases hi : i < blks.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact (hfold blks 0).2 _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; simp
  rw [isBoundedLP_iff]
  have hp_num : sys.numVars = p := rfl
  have hp_def : p = act.length + pairs.length := rfl
  refine ⟨R, fun x hx j => ?_⟩
  rw [inPolyhedron_iff] at hx
  have hunit : ∀ (c : Fin p) (s : ℤ),
      ∑ col : Fin p, ((((List.range p).map fun u => if u == c.val then s else 0).getD col.val 0 :
        ℤ) : ℝ) * x col = (s : ℝ) * x c := by
    intro c s
    rw [Finset.sum_eq_single c]
    · rw [List.getD_eq_getElem _ _ (by simp [c.isLt])]; simp
    · intro col _ hne
      have hne_val : col.val ≠ c.val := fun h => hne (Fin.ext h)
      rw [List.getD_eq_getElem _ _ (by simp [col.isLt])]; simp [hne_val]
    · intro h; exact absurd (Finset.mem_univ c) h
  by_cases hj : j.val < act.length
  · have hrow_lo : (((List.range p).map fun col => if col == j.val then (-1 : ℤ) else 0), (-1 : ℤ))
        ∈ sys.rows := by
      simp only [sys, buildIndepSetILP, List.mem_append, List.mem_flatMap, List.mem_range]
      left; right
      exact ⟨j.val, hj, by simp [p, act, pairs]⟩
    have hrow_hi : (((List.range p).map fun col => if col == j.val then (1 : ℤ) else 0), (k : ℤ))
        ∈ sys.rows := by
      simp only [sys, buildIndepSetILP, List.mem_append, List.mem_flatMap, List.mem_range]
      left; right
      exact ⟨j.val, hj, by simp [p, act, pairs]⟩
    have hlo := hx _ hrow_lo
    have hhi := hx _ hrow_hi
    change (∑ col : Fin p, _) ≤ _ at hlo hhi
    rw [hunit j (-1)] at hlo
    rw [hunit j 1] at hhi
    push_cast at hlo hhi
    rw [abs_le]
    have hR : (k : ℝ) ≤ R := by dsimp only [R]; push_cast; linarith
    constructor <;> linarith
  · have hq_lt : j.val - act.length < pairs.length := by have := j.isLt; omega
    set qIdx := j.val - act.length
    have hj_eq : act.length + qIdx = j.val := by omega
    have hrow_lo : (((List.range p).map fun col =>
        if col == act.length + qIdx then (-1 : ℤ) else 0), (0 : ℤ)) ∈ sys.rows := by
      simp only [sys, buildIndepSetILP, List.mem_append, List.mem_flatMap, List.mem_range]
      right
      exact ⟨qIdx, hq_lt, by simp [p, act, pairs]⟩
    have hrow_hi : (((List.range p).map fun col =>
        if col == act.length + qIdx then (1 : ℤ) else 0),
        ((blks.getD (pairs.getD qIdx (0, 0)).2 []).length : ℤ)) ∈ sys.rows := by
      simp only [sys, buildIndepSetILP, List.mem_append, List.mem_flatMap, List.mem_range]
      right
      exact ⟨qIdx, hq_lt, by simp [p, act, pairs]⟩
    have hlo := hx _ hrow_lo
    have hhi := hx _ hrow_hi
    change (∑ col : Fin p, _) ≤ _ at hlo hhi
    simp only [hj_eq] at hlo hhi
    rw [hunit j (-1)] at hlo
    rw [hunit j 1] at hhi
    push_cast at hlo hhi
    rw [abs_le]
    have hlenR : ((blks.getD (pairs.getD qIdx (0, 0)).2 []).length : ℝ) ≤ R := by
      dsimp only [R]
      have := hblks_le (pairs.getD qIdx (0, 0)).2
      exact_mod_cast (by omega : (blks.getD (pairs.getD qIdx (0, 0)).2 []).length ≤
        k + blks.foldl (fun acc b => max acc b.length) 0 + 1)
    constructor <;> linarith

/-! ### Exact Integer-Variable Characterization of `buildIndepSetILP` -/

/-- Exact characterization of `ILPFeasible (buildIndepSetILP ...)` in terms of integer variables
`x : Fin act.length → ℕ` and `y : Fin pairs.length → ℕ`. -/
theorem ilpFeasible_buildIndepSetILP_iff (G : DigraphRep) (k δ : ℕ)
    (blks : List (List ℕ)) (assigns : List ℕ) (subMask : ℕ) :
    ILPFeasible (buildIndepSetILP G k δ blks assigns subMask) ↔
      ∃ (x : Fin (activeMasksOfSubMask assigns subMask).length → ℕ)
        (y : Fin (activePairsOfMasks blks.length (activeMasksOfSubMask assigns subMask)).length →
          ℕ),
        (∀ s : Fin (activeMasksOfSubMask assigns subMask).length, 1 ≤ x s) ∧
        (∑ s : Fin (activeMasksOfSubMask assigns subMask).length, x s = k) ∧
        (∀ i : Fin blks.length,
          ∑ q ∈ Finset.univ.filter (fun q :
              Fin (activePairsOfMasks blks.length (activeMasksOfSubMask assigns subMask)).length =>
              (activePairsOfMasks blks.length (activeMasksOfSubMask assigns subMask))[q].2 = i.val),
            y q ≤ (blks.getD i.val []).length) ∧
        (∀ q : Fin (activePairsOfMasks blks.length (activeMasksOfSubMask assigns subMask)).length,
          x ⟨(activePairsOfMasks blks.length (activeMasksOfSubMask assigns subMask))[q].1,
              (activePairsOfMasks_mem_lt (List.getElem_mem q.isLt)).1⟩ ≤ y q) ∧
        (∀ s : Fin (activeMasksOfSubMask assigns subMask).length,
          (((undomCountOfMask G blks ((activeMasksOfSubMask assigns subMask).getD s.val 0) +
              unionCardOfMask blks ((activeMasksOfSubMask assigns subMask).getD s.val 0) : ℕ) : ℤ) -
              (δ : ℤ)) * (x s : ℤ) ≤
            ∑ q ∈ Finset.univ.filter (fun q :
                Fin (activePairsOfMasks blks.length
                  (activeMasksOfSubMask assigns subMask)).length =>
                (activePairsOfMasks blks.length
                  (activeMasksOfSubMask assigns subMask))[q].1 = s.val),
              (y q : ℤ)) := by
  classical
  set act := activeMasksOfSubMask assigns subMask with hact_def
  set pairs := activePairsOfMasks blks.length act with hpairs_def
  set p := act.length + pairs.length with hp_def
  set sys := buildIndepSetILP G k δ blks assigns subMask
  have hp_num : sys.numVars = p := rfl
  have hsum_split : ∀ (f : Fin p → ℤ),
      (∑ col : Fin p, f col) =
        (∑ s : Fin act.length, f ⟨s.val, by omega⟩) +
        (∑ q : Fin pairs.length, f ⟨act.length + q.val, by omega⟩) := by
    intro f
    rw [Fin.sum_univ_add]
    congr 1
  have hunit_z : ∀ (v : Fin p → ℤ) (c : Fin p) (w : ℤ),
      (∑ col : Fin p,
        ((List.range p).map fun u => if u == c.val then w else 0).getD col.val 0 * v col) =
        w * v c := by
    intro v c w
    rw [Finset.sum_eq_single c]
    · rw [List.getD_eq_getElem _ _ (by simp [c.isLt])]; simp
    · intro col _ hne
      have hne_val : col.val ≠ c.val := fun h => hne (Fin.ext h)
      rw [List.getD_eq_getElem _ _ (by simp [col.isLt])]; simp [hne_val]
    · intro h; exact absurd (Finset.mem_univ c) h
  rw [ilpFeasible_iff]
  change (∃ v : Fin p → ℤ, ∀ r ∈ sys.rows, (∑ col : Fin p, r.1.getD col.val 0 * v col) ≤ r.2) ↔
    ∃ (x : Fin act.length → ℕ) (y : Fin pairs.length → ℕ),
      (∀ s : Fin act.length, 1 ≤ x s) ∧
      (∑ s : Fin act.length, x s = k) ∧
      (∀ i : Fin blks.length,
        ∑ q ∈ Finset.univ.filter (fun q : Fin pairs.length => pairs[q].2 = i.val), y q ≤
          (blks.getD i.val []).length) ∧
      (∀ q : Fin pairs.length,
        x ⟨pairs[q].1, (activePairsOfMasks_mem_lt (List.getElem_mem q.isLt)).1⟩ ≤ y q) ∧
      (∀ s : Fin act.length,
        (((undomCountOfMask G blks (act.getD s.val 0) +
            unionCardOfMask blks (act.getD s.val 0) : ℕ) : ℤ) - (δ : ℤ)) * (x s : ℤ) ≤
          ∑ q ∈ Finset.univ.filter (fun q : Fin pairs.length => pairs[q].1 = s.val), (y q : ℤ))
  constructor
  · rintro ⟨v, hv⟩
    have hx_ge1 : ∀ s : Fin act.length, 1 ≤ v ⟨s.val, by omega⟩ := fun s => by
      have hr : (((List.range p).map fun col => if col == s.val then (-1 : ℤ) else 0), (-1 : ℤ)) ∈
          sys.rows := by
        simp only [sys, buildIndepSetILP, ← hact_def, ← hpairs_def, ← hp_def, List.mem_append,
          List.mem_flatMap, List.mem_range]
        left; right; exact ⟨s.val, s.isLt, by simp⟩
      have h := hv _ hr
      dsimp only at h
      rw [hunit_z v ⟨s.val, by omega⟩ (-1)] at h
      omega
    have hy_nn : ∀ q : Fin pairs.length, 0 ≤ v ⟨act.length + q.val, by omega⟩ := fun q => by
      have hr : (((List.range p).map fun col =>
          if col == act.length + q.val then (-1 : ℤ) else 0), (0 : ℤ)) ∈ sys.rows := by
        simp only [sys, buildIndepSetILP, ← hact_def, ← hpairs_def, ← hp_def, List.mem_append,
          List.mem_flatMap, List.mem_range]
        right; exact ⟨q.val, q.isLt, by simp⟩
      have h := hv _ hr
      dsimp only at h
      rw [hunit_z v ⟨act.length + q.val, by omega⟩ (-1)] at h
      omega
    let x : Fin act.length → ℕ := fun s => (v ⟨s.val, by omega⟩).toNat
    let y : Fin pairs.length → ℕ := fun q => (v ⟨act.length + q.val, by omega⟩).toNat
    have hx_cast : ∀ s : Fin act.length, (x s : ℤ) = v ⟨s.val, by omega⟩ := fun s =>
      Int.toNat_of_nonneg (by have := hx_ge1 s; omega)
    have hy_cast : ∀ q : Fin pairs.length, (y q : ℤ) = v ⟨act.length + q.val, by omega⟩ :=
      fun q => Int.toNat_of_nonneg (hy_nn q)
    refine ⟨x, y, fun s => by dsimp only [x]; have := hx_ge1 s; omega, ?_, ?_, ?_, ?_⟩
    · have hr1 : (((List.range p).map fun col =>
          if decide (col < act.length) then (1 : ℤ) else 0), (k : ℤ)) ∈ sys.rows := by
        simp only [sys, buildIndepSetILP, ← hact_def, ← hpairs_def, ← hp_def, List.mem_append]
        left; left; left; right; simp
      have hr2 : (((List.range p).map fun col =>
          if decide (col < act.length) then (-1 : ℤ) else 0), -(k : ℤ)) ∈ sys.rows := by
        simp only [sys, buildIndepSetILP, ← hact_def, ← hpairs_def, ← hp_def, List.mem_append]
        left; left; left; right; simp
      have h1 := hv _ hr1
      have h2 := hv _ hr2
      rw [hsum_split] at h1 h2
      dsimp only at h1 h2
      have h1a : (∑ s : Fin act.length, ((List.range p).map fun col =>
          if decide (col < act.length) then (1 : ℤ) else 0).getD s.val 0 *
          v ⟨s.val, by omega⟩) = ∑ s : Fin act.length, (x s : ℤ) :=
        Finset.sum_congr rfl fun s _ => by
          rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [s.isLt, hx_cast]
      have h1b : (∑ q : Fin pairs.length, ((List.range p).map fun col =>
          if decide (col < act.length) then (1 : ℤ) else 0).getD (act.length + q.val) 0 *
          v ⟨act.length + q.val, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun q _ => by
          have hnl : ¬ act.length + q.val < act.length := by omega
          rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [hnl]
      have h2a : (∑ s : Fin act.length, ((List.range p).map fun col =>
          if decide (col < act.length) then (-1 : ℤ) else 0).getD s.val 0 *
          v ⟨s.val, by omega⟩) = -(∑ s : Fin act.length, (x s : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun s _ => by
          rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [s.isLt, hx_cast]
      have h2b : (∑ q : Fin pairs.length, ((List.range p).map fun col =>
          if decide (col < act.length) then (-1 : ℤ) else 0).getD (act.length + q.val) 0 *
          v ⟨act.length + q.val, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun q _ => by
          have hnl : ¬ act.length + q.val < act.length := by omega
          rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [hnl]
      rw [h1a, h1b, add_zero] at h1
      rw [h2a, h2b, add_zero] at h2
      exact_mod_cast (le_antisymm h1 (by omega))
    · intro i
      have hr : (((List.range p).map fun col =>
          if decide (act.length ≤ col) &&
            ((pairs.getD (col - act.length) (0, 0)).2 == i.val) then (1 : ℤ) else 0),
          ((blks.getD i.val []).length : ℤ)) ∈ sys.rows := by
        simp only [sys, buildIndepSetILP, ← hact_def, ← hpairs_def, ← hp_def, List.mem_append,
          List.mem_map, List.mem_range]
        left; left; right; exact ⟨i.val, i.isLt, rfl⟩
      have h := hv _ hr
      rw [hsum_split] at h
      dsimp only at h
      have hzero : (∑ s : Fin act.length,
          ((List.range p).map fun col =>
            if decide (act.length ≤ col) &&
              ((pairs.getD (col - act.length) (0, 0)).2 == i.val) then (1 : ℤ) else 0).getD
            s.val 0 * v ⟨s.val, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun s _ => ?_
        have hns : ¬ act.length ≤ s.val := by omega
        rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [hns]
      rw [hzero, zero_add] at h
      have hsum_eq : (∑ q : Fin pairs.length,
          ((List.range p).map fun col =>
            if decide (act.length ≤ col) &&
              ((pairs.getD (col - act.length) (0, 0)).2 == i.val) then (1 : ℤ) else 0).getD
            (act.length + q.val) 0 * v ⟨act.length + q.val, by omega⟩) =
          (∑ q ∈ Finset.univ.filter (fun q : Fin pairs.length => pairs[q].2 = i.val),
            (y q : ℤ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
        have hsub : act.length + q.val - act.length = q.val := by omega
        rw [hsub, List.getD_eq_getElem _ _ q.isLt, hy_cast q]
        simp
      rw [hsum_eq] at h
      exact_mod_cast h
    · intro q
      set pr := pairs[q]
      have hpr1 : pr.1 < act.length := (activePairsOfMasks_mem_lt (List.getElem_mem q.isLt)).1
      have hr : (((List.range p).map fun col =>
          if col == pr.1 then (1 : ℤ)
          else if col == act.length + q.val then (-1 : ℤ) else 0), (0 : ℤ)) ∈ sys.rows := by
        simp only [sys, buildIndepSetILP, ← hact_def, ← hpairs_def, ← hp_def, List.mem_append,
          List.mem_flatMap, List.mem_range]
        right
        refine ⟨q.val, q.isLt, ?_⟩
        rw [List.getD_eq_getElem _ _ q.isLt]
        simp [pr]
      have h := hv _ hr
      rw [hsum_split] at h
      dsimp only at h
      have h1 : (∑ s : Fin act.length,
          ((List.range p).map fun col =>
            if col == pr.1 then (1 : ℤ)
            else if col == act.length + q.val then (-1 : ℤ) else 0).getD s.val 0 *
            v ⟨s.val, by omega⟩) = (x ⟨pr.1, hpr1⟩ : ℤ) := by
        rw [Finset.sum_eq_single ⟨pr.1, hpr1⟩]
        · rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [hx_cast]
        · intro s _ hne
          have hs1 : s.val ≠ pr.1 := fun h => hne (Fin.ext h)
          have hs2 : s.val ≠ act.length + q.val := by omega
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp [hs1, hs2]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have h2 : (∑ q' : Fin pairs.length,
          ((List.range p).map fun col =>
            if col == pr.1 then (1 : ℤ)
            else if col == act.length + q.val then (-1 : ℤ) else 0).getD
            (act.length + q'.val) 0 * v ⟨act.length + q'.val, by omega⟩) = -(y q : ℤ) := by
        rw [Finset.sum_eq_single q]
        · have hne1 : act.length + q.val ≠ pr.1 := by omega
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp [hne1, hy_cast]
        · intro q' _ hne
          have hne1 : act.length + q'.val ≠ pr.1 := by omega
          have hne2 : q'.val ≠ q.val := fun h => hne (Fin.ext h)
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp [hne1, hne2]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [h1, h2] at h
      have hpr_fin : (⟨pr.1, hpr1⟩ : Fin act.length) =
          ⟨pairs[q].1, (activePairsOfMasks_mem_lt (List.getElem_mem q.isLt)).1⟩ := rfl
      rw [hpr_fin] at h
      omega
    · intro s
      set S := act.getD s.val 0
      set c : ℤ := ((undomCountOfMask G blks S + unionCardOfMask blks S : ℕ) : ℤ) - (δ : ℤ)
      have hr : (((List.range p).map fun col =>
          if col == s.val then c
          else if decide (act.length ≤ col) &&
            ((pairs.getD (col - act.length) (0, 0)).1 == s.val) then (-1 : ℤ) else 0),
          (0 : ℤ)) ∈ sys.rows := by
        simp only [sys, buildIndepSetILP, ← hact_def, ← hpairs_def, ← hp_def, List.mem_append,
          List.mem_map, List.mem_range]
        left; left; left; left; exact ⟨s.val, s.isLt, rfl⟩
      have h := hv _ hr
      rw [hsum_split] at h
      dsimp only at h
      have h1 : (∑ s' : Fin act.length,
          ((List.range p).map fun col =>
            if col == s.val then c
            else if decide (act.length ≤ col) &&
              ((pairs.getD (col - act.length) (0, 0)).1 == s.val) then (-1 : ℤ) else 0).getD
            s'.val 0 * v ⟨s'.val, by omega⟩) = c * (x s : ℤ) := by
        rw [Finset.sum_eq_single s]
        · rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [hx_cast]
        · intro s' _ hne
          have hns : s'.val ≠ s.val := fun h => hne (Fin.ext h)
          have hna : ¬ act.length ≤ s'.val := by omega
          rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [hns, hna]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have h2 : (∑ q : Fin pairs.length,
          ((List.range p).map fun col =>
            if col == s.val then c
            else if decide (act.length ≤ col) &&
              ((pairs.getD (col - act.length) (0, 0)).1 == s.val) then (-1 : ℤ) else 0).getD
            (act.length + q.val) 0 * v ⟨act.length + q.val, by omega⟩) =
          -(∑ q ∈ Finset.univ.filter (fun q : Fin pairs.length => pairs[q].1 = s.val),
            (y q : ℤ)) := by
        rw [← Finset.sum_neg_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
        have hne1 : act.length + q.val ≠ s.val := by omega
        have hsub : act.length + q.val - act.length = q.val := by omega
        rw [beq_false_of_ne hne1, hsub, List.getD_eq_getElem _ _ q.isLt, hy_cast q]
        simp
      rw [h1, h2] at h
      dsimp only [c, S] at h ⊢
      omega
  · rintro ⟨x, y, hx1, hxsum, hcap, hxy, hdiss⟩
    let v : Fin p → ℤ := fun col =>
      if h : col.val < act.length then (x ⟨col.val, h⟩ : ℤ)
      else (y ⟨col.val - act.length, by have hcol := col.isLt; omega⟩ : ℤ)
    refine ⟨v, fun r hr => ?_⟩
    simp only [sys, buildIndepSetILP, ← hact_def, ← hpairs_def, ← hp_def, List.mem_append] at hr
    rcases hr with (((hr_dis | hr_ag) | hr_cap) | hr_xb) | hr_yb
    · simp only [List.mem_map, List.mem_range] at hr_dis
      obtain ⟨sIdx, hs, rfl⟩ := hr_dis
      rw [hsum_split]
      dsimp only
      set S := act.getD sIdx 0
      set c : ℤ := ((undomCountOfMask G blks S + unionCardOfMask blks S : ℕ) : ℤ) - (δ : ℤ)
      have h1 : (∑ s' : Fin act.length,
          ((List.range p).map fun col =>
            if col == sIdx then c
            else if decide (act.length ≤ col) &&
              ((pairs.getD (col - act.length) (0, 0)).1 == sIdx) then (-1 : ℤ) else 0).getD
            s'.val 0 * v ⟨s'.val, by omega⟩) = c * (x ⟨sIdx, hs⟩ : ℤ) := by
        rw [Finset.sum_eq_single ⟨sIdx, hs⟩]
        · rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [v, hs]
        · intro s' _ hne
          have hns : s'.val ≠ sIdx := fun h => hne (Fin.ext h)
          have hna : ¬ act.length ≤ s'.val := by omega
          rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [hns, hna]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have h2 : (∑ q : Fin pairs.length,
          ((List.range p).map fun col =>
            if col == sIdx then c
            else if decide (act.length ≤ col) &&
              ((pairs.getD (col - act.length) (0, 0)).1 == sIdx) then (-1 : ℤ) else 0).getD
            (act.length + q.val) 0 * v ⟨act.length + q.val, by omega⟩) =
          -(∑ q ∈ Finset.univ.filter (fun q : Fin pairs.length => pairs[q].1 = sIdx),
            (y q : ℤ)) := by
        rw [← Finset.sum_neg_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
        have hne1 : act.length + q.val ≠ sIdx := by omega
        have hsub : act.length + q.val - act.length = q.val := by omega
        have hnotlt : ¬ act.length + q.val < act.length := by omega
        rw [beq_false_of_ne hne1, hsub, List.getD_eq_getElem _ _ q.isLt]
        have hvq : v ⟨act.length + q.val, by omega⟩ = (y q : ℤ) := by
          simp only [v, hnotlt, ↓reduceDIte]
          congr 1; congr 1; exact Fin.ext hsub
        rw [hvq]
        simp
      rw [h1, h2]
      have hd := hdiss ⟨sIdx, hs⟩
      dsimp only [c, S] at hd ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_ag
      rcases hr_ag with rfl | rfl
      · rw [hsum_split]; dsimp only
        have h1 : (∑ s : Fin act.length, ((List.range p).map fun col =>
            if decide (col < act.length) then (1 : ℤ) else 0).getD s.val 0 *
            v ⟨s.val, by omega⟩) = (∑ s : Fin act.length, (x s : ℤ)) :=
          Finset.sum_congr rfl fun s _ => by
            rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [v, s.isLt]
        have h2 : (∑ q : Fin pairs.length, ((List.range p).map fun col =>
            if decide (col < act.length) then (1 : ℤ) else 0).getD (act.length + q.val) 0 *
            v ⟨act.length + q.val, by omega⟩) = 0 :=
          Finset.sum_eq_zero fun q _ => by
            have hnl : ¬ act.length + q.val < act.length := by omega
            rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [hnl]
        rw [h1, h2, add_zero]; exact_mod_cast le_of_eq hxsum
      · rw [hsum_split]; dsimp only
        have h1 : (∑ s : Fin act.length, ((List.range p).map fun col =>
            if decide (col < act.length) then (-1 : ℤ) else 0).getD s.val 0 *
            v ⟨s.val, by omega⟩) = -(∑ s : Fin act.length, (x s : ℤ)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun s _ => by
            rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [v, s.isLt]
        have h2 : (∑ q : Fin pairs.length, ((List.range p).map fun col =>
            if decide (col < act.length) then (-1 : ℤ) else 0).getD (act.length + q.val) 0 *
            v ⟨act.length + q.val, by omega⟩) = 0 :=
          Finset.sum_eq_zero fun q _ => by
            have hnl : ¬ act.length + q.val < act.length := by omega
            rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [hnl]
        rw [h1, h2, add_zero]
        have : (∑ s : Fin act.length, (x s : ℤ)) = (k : ℤ) := by exact_mod_cast hxsum
        omega
    · simp only [List.mem_map, List.mem_range] at hr_cap
      obtain ⟨iIdx, hi, rfl⟩ := hr_cap
      rw [hsum_split]; dsimp only
      have h1 : (∑ s : Fin act.length, ((List.range p).map fun col =>
          if decide (act.length ≤ col) &&
            ((pairs.getD (col - act.length) (0, 0)).2 == iIdx) then (1 : ℤ) else 0).getD
          s.val 0 * v ⟨s.val, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun s _ => by
          have hna : ¬ act.length ≤ s.val := by omega
          rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [hna]
      have h2 : (∑ q : Fin pairs.length, ((List.range p).map fun col =>
          if decide (act.length ≤ col) &&
            ((pairs.getD (col - act.length) (0, 0)).2 == iIdx) then (1 : ℤ) else 0).getD
          (act.length + q.val) 0 * v ⟨act.length + q.val, by omega⟩) =
          ∑ q ∈ Finset.univ.filter (fun q : Fin pairs.length => pairs[q].2 = iIdx),
            (y q : ℤ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
        have hsub : act.length + q.val - act.length = q.val := by omega
        have hnl : ¬ act.length + q.val < act.length := by omega
        rw [hsub, List.getD_eq_getElem _ _ q.isLt]
        have hvq : v ⟨act.length + q.val, by omega⟩ = (y q : ℤ) := by
          simp only [v, hnl, ↓reduceDIte]
          congr 1; congr 1; exact Fin.ext hsub
        rw [hvq]
        simp
      rw [h1, zero_add, h2]
      exact_mod_cast hcap ⟨iIdx, hi⟩
    · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hr_xb
      obtain ⟨sIdx, hs, rfl | rfl⟩ := hr_xb
      · dsimp only; rw [hunit_z v ⟨sIdx, by omega⟩ (-1)]
        have hvs : v ⟨sIdx, by omega⟩ = (x ⟨sIdx, hs⟩ : ℤ) := by simp [v, hs]
        rw [hvs]; have := hx1 ⟨sIdx, hs⟩; omega
      · dsimp only; rw [hunit_z v ⟨sIdx, by omega⟩ 1]
        have hvs : v ⟨sIdx, by omega⟩ = (x ⟨sIdx, hs⟩ : ℤ) := by simp [v, hs]
        rw [hvs]
        have hle : x ⟨sIdx, hs⟩ ≤ k := by
          rw [← hxsum]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ (⟨sIdx, hs⟩ : Fin act.length))
        omega
    · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hr_yb
      obtain ⟨qIdx, hq, hcase⟩ := hr_yb
      set pr := pairs.getD qIdx (0, 0)
      have hpr_eq : pr = pairs[qIdx] := List.getD_eq_getElem _ _ hq
      have hpr1 : pr.1 < act.length :=
        hpr_eq ▸ (activePairsOfMasks_mem_lt (List.getElem_mem hq)).1
      have hpr2 : pr.2 < blks.length :=
        hpr_eq ▸ (activePairsOfMasks_mem_lt (List.getElem_mem hq)).2.1
      have hnotlt_q : ¬ act.length + qIdx < act.length := by omega
      have hvq : v ⟨act.length + qIdx, by omega⟩ = (y ⟨qIdx, hq⟩ : ℤ) := by
        simp only [v, hnotlt_q, ↓reduceDIte]
        congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
      rcases hcase with rfl | rfl | rfl
      · rw [hsum_split]; dsimp only
        have h1 : (∑ s : Fin act.length, ((List.range p).map fun col =>
            if col == pr.1 then (1 : ℤ)
            else if col == act.length + qIdx then (-1 : ℤ) else 0).getD s.val 0 *
            v ⟨s.val, by omega⟩) = (x ⟨pr.1, hpr1⟩ : ℤ) := by
          rw [Finset.sum_eq_single ⟨pr.1, hpr1⟩]
          · rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [v, hpr1]
          · intro s _ hne
            have hs1 : s.val ≠ pr.1 := fun h => hne (Fin.ext h)
            have hs2 : s.val ≠ act.length + qIdx := by omega
            rw [List.getD_eq_getElem _ _ (by simp; omega)]
            simp [hs1, hs2]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have h2 : (∑ q' : Fin pairs.length, ((List.range p).map fun col =>
            if col == pr.1 then (1 : ℤ)
            else if col == act.length + qIdx then (-1 : ℤ) else 0).getD (act.length + q'.val) 0 *
            v ⟨act.length + q'.val, by omega⟩) = -(y ⟨qIdx, hq⟩ : ℤ) := by
          rw [Finset.sum_eq_single ⟨qIdx, hq⟩]
          · have hne1 : act.length + qIdx ≠ pr.1 := by omega
            rw [List.getD_eq_getElem _ _ (by simp; omega)]
            simp [hne1, hvq]
          · intro q' _ hne
            have hne1 : act.length + q'.val ≠ pr.1 := by omega
            have hne2 : q'.val ≠ qIdx := fun h => hne (Fin.ext h)
            rw [List.getD_eq_getElem _ _ (by simp; omega)]
            simp [hne1, hne2]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [h1, h2]
        let qFin : Fin pairs.length := ⟨qIdx, hq⟩
        have hle : x ⟨pairs[qFin].1, (activePairsOfMasks_mem_lt (List.getElem_mem hq)).1⟩ ≤
            y ⟨qIdx, hq⟩ := hxy qFin
        have hfeq : (⟨pr.1, hpr1⟩ : Fin act.length) =
            ⟨pairs[qFin].1, (activePairsOfMasks_mem_lt (List.getElem_mem hq)).1⟩ :=
          Fin.ext (congrArg Prod.fst hpr_eq)
        rw [hfeq]; omega
      · dsimp only; rw [hunit_z v ⟨act.length + qIdx, by omega⟩ (-1), hvq]; omega
      · dsimp only; rw [hunit_z v ⟨act.length + qIdx, by omega⟩ 1, hvq]
        have hle : y ⟨qIdx, hq⟩ ≤ (blks.getD pr.2 []).length := by
          have hmem : (⟨qIdx, hq⟩ : Fin pairs.length) ∈
              Finset.univ.filter (fun q : Fin pairs.length => pairs[q].2 = pr.2) := by
            simp [hpr_eq]
          exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem) (hcap ⟨pr.2, hpr2⟩)
        omega

end

end Papers.arxiv_2312_01804
