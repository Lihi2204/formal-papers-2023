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

public import Papers.arxiv_2312_14890.ComplexityHierarchy
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# `NP-complete` Benchmark Tasks: `TSP-D`, `GCP-D`, and `KSP` (`arXiv:2312.14890`, §3.1.2)

Formalizes the three `NP-complete` benchmark tasks of Section 3.1.2 (`paper.tex:288-300`) under
standard Lean axioms:

* **Traveling Salesman Problem (Decision Version, `TSP-D`, `paper.tex:292-294`)**: `NPComplete`
  membership (`tspDecision_npComplete`), explicit tour-sum equivalence (`mem_tspDecision_iff_sum`),
  and conditional exclusion from `P` under `PNeNPConjecture`.
* **Graph Coloring Problem (Decision Version, `GCP-D`, `paper.tex:295-297`)**: uniform `(G, k)`
  `NPComplete` proof (`gcpDecision_npComplete`) with `k` encoded in binary, handling both large
  palettes (`|V| ≤ k`, always colorable) and polynomially bounded certificates (`k < |V|`), plus
  fixed-`k` recall of `Cslib.Complexity.KColoring_npComplete` (`3 ≤ k`).
* **0-1 Knapsack Problem (`KSP`, `paper.tex:298-300`)**: `NPComplete` proof for the decision
  counterpart (`kspDecision_npComplete`), exact optimality characterization of the binary
  maximization objective `kspOptValue` (`paper.tex:299`), equivalence `goal ≤ kspOptValue ↔ mem`,
  and polynomial-time collapse (`P = NP`) if `kspOptValue` is computable in polynomial time.
-/

public section

namespace Papers.arxiv_2312_14890

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Traveling Salesman Problem — Decision Version (`TSP-D`, `paper.tex:292-294`) -/

/-- `TSP-D` belongs to `NP` (`paper.tex:292-294`), recalling `Cslib.Complexity.TSP.mem_NP`. -/
public theorem tspDecision_mem_np : TSPDecision ∈ NPClass encTSPD :=
  Cslib.Complexity.TSP.mem_NP

/-- `TSP-D` is `NP-hard` (`paper.tex:292-294`), recalling `Cslib.Complexity.TSP_npHard`. -/
public theorem tspDecision_npHard : NPHardPred encTSPD TSPDecision :=
  Cslib.Complexity.TSP_npHard

/-- **`TSP-D` is `NP-complete` (`paper.tex:290-294`)**, recalling
`Cslib.Complexity.TSP_npComplete`. -/
public theorem tspDecision_npComplete : NPCompletePred encTSPD TSPDecision :=
  Cslib.Complexity.TSP_npComplete

/-- `TSP-D` is outside `P` if and only if `PNeNPConjecture` holds (`paper.tex:290`). -/
public theorem tspDecision_not_mem_p_iff_pNeNP :
    TSPDecision ∉ PClass encTSPD ↔ PNeNPConjecture :=
  not_mem_p_iff_pNeNP_of_npComplete tspDecision_npComplete

/-- Explicit closed-tour sum formulation of `TSP-D` matching `paper.tex:293`:
`∑_{k=0}^{n-1} d(P(k), P((k+1) mod n)) ≤ D` over permutations `P` of `{0, …, n - 1}`. -/
public theorem mem_tspDecision_iff_sum (x : TSPDInstance) :
    x ∈ TSPDecision ↔ ∃ p : List ℕ, p.Perm (List.range x.dist.length) ∧
      ((List.range p.length).map fun k =>
        Cslib.Complexity.TSP.dist x.dist ((p ++ p.take 1).getD k 0)
          ((p ++ p.take 1).getD (k + 1) 0)).sum ≤ x.bound := by
  change x ∈ Cslib.Complexity.TSP ↔ _
  simp only [Cslib.Complexity.TSP, Set.mem_ofPred_eq, Cslib.Complexity.TSP.tourLength_eq_sum]

/-! ### Graph Coloring Problem — Decision Version (`GCP-D`, `paper.tex:295-297`) -/

/-- Whenever the palette size `k` is at least the number of distinct declared vertices of `G`, `G`
admits a proper `k`-coloring by assigning each declared vertex its first-occurrence index in
`G.distinctVertices`. -/
public theorem mem_kColoring_of_distinctVertices_le {G : Cslib.Complexity.Graph} {k : ℕ}
    (hk : G.distinctVertices.length ≤ k) :
    G ∈ Cslib.Complexity.KColoring k := by
  rw [Cslib.Complexity.mem_KColoring_iff]
  refine ⟨fun v => G.distinctVertices.idxOf v, fun v hv => ?_, fun u hu v hv huv => ?_⟩
  · have hvD : v ∈ G.distinctVertices := G.mem_distinctVertices.mpr hv
    exact (List.idxOf_lt_length_iff.mpr hvD).trans_le hk
  · intro hEq
    have huD : u ∈ G.distinctVertices := G.mem_distinctVertices.mpr hu
    have hvD : v ∈ G.distinctVertices := G.mem_distinctVertices.mpr hv
    have huLt : G.distinctVertices.idxOf u < G.distinctVertices.length :=
      List.idxOf_lt_length_iff.mpr huD
    have hvLt : G.distinctVertices.idxOf v < G.distinctVertices.length :=
      List.idxOf_lt_length_iff.mpr hvD
    have huGet : G.distinctVertices[G.distinctVertices.idxOf u]'huLt = u :=
      List.getElem_idxOf huLt
    have hvGet : G.distinctVertices[G.distinctVertices.idxOf v]'hvLt = v :=
      List.getElem_idxOf hvLt
    have huvEq : u = v := by
      rw [← huGet, ← hvGet]
      simp [hEq]
    exact huv.ne huvEq

private def gcpCheck (p : GCPDInstance × List ℕ) : Bool :=
  let x := p.1
  let cols := p.2
  decide (x.graph.distinctVertices.length ≤ x.k) ||
    (x.graph.vertices.all (fun u =>
        decide (cols.getD (x.graph.vertices.idxOf u) 0 < x.k)) &&
      x.graph.vertices.all (fun u =>
        x.graph.vertices.all (fun v =>
          !(x.graph.adjBool u v &&
            decide (cols.getD (x.graph.vertices.idxOf u) 0 =
              cols.getD (x.graph.vertices.idxOf v) 0)))))

private theorem length_encList_encUnary_le {cols : List ℕ} {B : ℕ} (hB : ∀ c ∈ cols, c ≤ B) :
    (encList encUnary cols).length ≤ cols.length * (2 * B + 1) := by
  induction cols with
  | nil => simp
  | cons c cs ih =>
    have hc : c ≤ B := hB c List.mem_cons_self
    have hcs : (encList encUnary cs).length ≤ cs.length * (2 * B + 1) :=
      ih fun x hx => hB x (List.mem_cons_of_mem c hx)
    simp only [encList_cons, List.length_append, length_frame, encUnary_apply,
      List.length_replicate, List.length_cons]
    have hMul : (cs.length + 1) * (2 * B + 1) = cs.length * (2 * B + 1) + (2 * B + 1) := by ring
    rw [hMul]
    omega

/-- Uniform `(G, k)` **Graph Coloring Decision (`GCP-D`, `paper.tex:296`)** belongs to `NP` even
when `k` is given in binary: large `k ≥ |V|` is decided directly in polynomial time, while `k < |V|`
admits a unary color-list certificate of quadratic length. -/
public theorem gcpDecision_mem_np : GCPDecision ∈ NPClass encGCPD := by
  let encW : List ℕ ↪ List Bool := encList encUnary
  have hGraph : ComputableInPolyTime (fun p : GCPDInstance × List ℕ => p.1.graph)
      (encPair encGCPD encW) Cslib.Complexity.encGraph :=
    computableInPolyTime_gcpdGraph (fst encGCPD encW)
  have hK : ComputableInPolyTime (fun p : GCPDInstance × List ℕ => p.1.k)
      (encPair encGCPD encW) encNat :=
    computableInPolyTime_gcpdK (fst encGCPD encW)
  have hVerts : ComputableInPolyTime (fun p : GCPDInstance × List ℕ => p.1.graph.vertices)
      (encPair encGCPD encW) (encList encNat) := by fun_prop
  have hDistLen : ComputableInPolyTime
      (fun p : GCPDInstance × List ℕ => p.1.graph.distinctVertices.length)
      (encPair encGCPD encW) encNat :=
    unary_to_binary.comp ((length_list encNat).comp
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hGraph))
  have hBranch1 : ComputableInPolyTime
      (fun p : GCPDInstance × List ℕ => decide (p.1.graph.distinctVertices.length ≤ p.1.k))
      (encPair encGCPD encW) encBool :=
    binary_le' hDistLen hK
  have hColAt : ComputableInPolyTime
      (fun q : (GCPDInstance × List ℕ) × ℕ =>
        q.1.2.getD (q.1.1.graph.vertices.idxOf q.2) 0)
      (encPair (encPair encGCPD encW) encNat) encUnary :=
    listGetDWithInput ((snd encGCPD encW).comp (fst _ encNat))
      (idxOfWithInput (hVerts.comp (fst _ encNat)) (snd _ encNat)) 0
  have hAllBounds : ComputableInPolyTime
      (fun p : GCPDInstance × List ℕ => p.1.graph.vertices.all fun u =>
        decide (p.2.getD (p.1.graph.vertices.idxOf u) 0 < p.1.k))
      (encPair encGCPD encW) encBool :=
    allWithInput hVerts (binary_lt' (unary_to_binary.comp hColAt) (hK.comp (fst _ encNat)))
  have hAllEdges : ComputableInPolyTime
      (fun p : GCPDInstance × List ℕ => p.1.graph.vertices.all fun u =>
        p.1.graph.vertices.all fun v =>
          !(p.1.graph.adjBool u v &&
            decide (p.2.getD (p.1.graph.vertices.idxOf u) 0 =
              p.2.getD (p.1.graph.vertices.idxOf v) 0)))
      (encPair encGCPD encW) encBool := by
    apply allWithInput hVerts
    apply allWithInput (hVerts.comp (fst _ encNat))
    have hAdj : ComputableInPolyTime
        (fun r : ((GCPDInstance × List ℕ) × ℕ) × ℕ => r.1.1.1.graph.adjBool r.1.2 r.2)
        (encPair (encPair (encPair encGCPD encW) encNat) encNat) encBool :=
      Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp
        (hGraph.comp ((fst _ encNat).comp (fst _ encNat)))
        ((snd _ encNat).comp (fst _ encNat)) (snd _ encNat)
    have hColU : ComputableInPolyTime
        (fun r : ((GCPDInstance × List ℕ) × ℕ) × ℕ =>
          r.1.1.2.getD (r.1.1.1.graph.vertices.idxOf r.1.2) 0)
        (encPair (encPair (encPair encGCPD encW) encNat) encNat) encUnary :=
      hColAt.comp (fst _ encNat)
    have hColV : ComputableInPolyTime
        (fun r : ((GCPDInstance × List ℕ) × ℕ) × ℕ =>
          r.1.1.2.getD (r.1.1.1.graph.vertices.idxOf r.2) 0)
        (encPair (encPair (encPair encGCPD encW) encNat) encNat) encUnary :=
      hColAt.comp ((((fst _ encNat).comp (fst _ encNat))).prod (snd _ encNat))
    exact bool_not.comp (bool_and' hAdj (unary_beq hColU hColV))
  have hCheck : ComputableInPolyTime gcpCheck (encPair encGCPD encW) encBool :=
    bool_or.comp (hBranch1.prod (bool_and' hAllBounds hAllEdges))
  refine mem_NP_of_check (p := Polynomial.C 3 * Polynomial.X ^ 2 + 1)
    (Decoder.list Decoder.unary) hCheck (fun x cols hAcc => ?_) (fun x hx => ?_)
  · simp only [gcpCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      Cslib.Complexity.Graph.adjBool_eq_false_iff, decide_eq_false_iff_not] at hAcc
    rcases hAcc with hle | ⟨hBnd, hProper⟩
    · exact mem_kColoring_of_distinctVertices_le hle
    · rw [mem_GCPDecision, Cslib.Complexity.mem_KColoring_iff]
      refine ⟨fun u => cols.getD (x.graph.vertices.idxOf u) 0, fun u hu => hBnd u hu,
        fun u hu v hv huv => ?_⟩
      rcases hProper u hu v hv with hNotAdj | hNe
      · exact (hNotAdj huv).elim
      · exact hNe
  · by_cases hle : x.graph.distinctVertices.length ≤ x.k
    · refine ⟨[], ?_, ?_⟩
      · simp [gcpCheck, hle]
      · simp
    · have hkLt : x.k < x.graph.distinctVertices.length := Nat.lt_of_not_ge hle
      obtain ⟨c, hcBnd, hcAdj⟩ := Cslib.Complexity.mem_KColoring_iff.mp hx
      let cols := x.graph.vertices.map fun u => if u ∈ x.graph.vertices then c u else 0
      have hLookup : ∀ u ∈ x.graph.vertices,
          cols.getD (x.graph.vertices.idxOf u) 0 = c u := by
        intro u hu
        have hIdxLt : x.graph.vertices.idxOf u < x.graph.vertices.length :=
          List.idxOf_lt_length_iff.mpr hu
        have hColsLt : x.graph.vertices.idxOf u < cols.length := by
          simpa [cols] using hIdxLt
        rw [List.getD_eq_getElem _ _ hColsLt]
        simp only [cols, List.getElem_map, List.getElem_idxOf hIdxLt, hu, ↓reduceIte]
      refine ⟨cols, ?_, ?_⟩
      · simp only [gcpCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          Cslib.Complexity.Graph.adjBool_eq_false_iff, decide_eq_false_iff_not]
        refine Or.inr ⟨fun u hu => ?_, fun u hu v hv => ?_⟩
        · rw [hLookup u hu]
          exact hcBnd u hu
        · rw [hLookup u hu, hLookup v hv]
          by_cases huv : x.graph.toSimpleGraph.Adj u v
          · exact Or.inr (hcAdj u hu v hv huv)
          · exact Or.inl huv
      · have hVertsLeEnc : x.graph.vertices.length ≤ (encGCPD x).length :=
          length_vertices_le_encGCPD x
        have hDistLeVerts : x.graph.distinctVertices.length ≤ x.graph.vertices.length := by
          rw [Cslib.Complexity.Graph.length_distinctVertices]
          exact List.toFinset_card_le x.graph.vertices
        have hkLeEnc : x.k ≤ (encGCPD x).length :=
          hkLt.le.trans (hDistLeVerts.trans hVertsLeEnc)
        have hColsBnd : ∀ m ∈ cols, m ≤ x.k := by
          intro m hm
          dsimp only [cols] at hm
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
          simp only [hu, ↓reduceIte]
          exact (hcBnd u hu).le
        have hColsLen : (encW cols).length ≤
            x.graph.vertices.length * (2 * x.k + 1) := by
          simpa [cols, encW] using length_encList_encUnary_le (B := x.k) hColsBnd
        have hProd : x.graph.vertices.length * (2 * x.k + 1) ≤
            3 * (encGCPD x).length ^ 2 + 1 := by
          set L := (encGCPD x).length
          rcases eq_or_ne L 0 with hL0 | hLPos
          · have hv0 : x.graph.vertices.length = 0 := Nat.eq_zero_of_le_zero (hL0 ▸ hVertsLeEnc)
            simp [hv0]
          · calc x.graph.vertices.length * (2 * x.k + 1)
                ≤ L * (3 * L) := Nat.mul_le_mul hVertsLeEnc (by omega)
              _ ≤ 3 * L ^ 2 + 1 := by ring_nf; omega
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        exact hColsLen.trans hProd

/-- `ThreeColoring` reduces in polynomial time to uniform `GCP-D` via `G ↦ ⟨G, 3⟩`. -/
public theorem polyTimeReducible_threeColoring_gcpDecision :
    PolyTimeReducible Cslib.Complexity.encGraph encGCPD
      Cslib.Complexity.ThreeColoring GCPDecision :=
  ⟨fun G => ⟨G, 3⟩, computableInPolyTime_gcpdMk id' (const 3), fun _ => Iff.rfl⟩

/-- Uniform `GCP-D` is `NP-hard` (`paper.tex:295-297`). -/
public theorem gcpDecision_npHard : NPHardPred encGCPD GCPDecision :=
  Cslib.Complexity.ThreeColoring_npHard.trans polyTimeReducible_threeColoring_gcpDecision

/-- **Uniform `(G, k)` `GCP-D` is `NP-complete` (`paper.tex:295-297`)**. -/
public theorem gcpDecision_npComplete : NPCompletePred encGCPD GCPDecision :=
  ⟨gcpDecision_mem_np, gcpDecision_npHard⟩

/-- Fixed-palette `k`-coloring (`3 ≤ k`) is `NP-complete`, recalling
`Cslib.Complexity.KColoring_npComplete`. -/
public theorem fixedKColoring_npComplete {k : ℕ} (hk : 3 ≤ k) :
    NPCompletePred Cslib.Complexity.encGraph (Cslib.Complexity.KColoring k) :=
  Cslib.Complexity.KColoring_npComplete hk

/-! ### 0-1 Knapsack Problem (`KSP`, `paper.tex:298-300`) -/

/-- **0-1 Knapsack Decision (`KSP`) is `NP-complete` (`paper.tex:298-300`)**, recalling
`Cslib.Complexity.Knapsack_npComplete`. -/
public theorem kspDecision_npComplete : NPCompletePred encKSPDecision KSPDecision :=
  Cslib.Complexity.Knapsack_npComplete

/-- Feasibility and optimality of `kspOptValue` (`paper.tex:299`): the dynamic-programming sublist
fits within `x.capacity`, achieves `kspOptValue x`, and dominates every feasible sublist. -/
public theorem kspOptValue_spec (x : KSPOptInstance) :
    (∃ s : List Cslib.Complexity.Knapsack.Item, s.Sublist x.items ∧
      (s.map Cslib.Complexity.Knapsack.Item.weight).sum ≤ x.capacity ∧
      (s.map Cslib.Complexity.Knapsack.Item.value).sum = kspOptValue x) ∧
    ∀ s : List Cslib.Complexity.Knapsack.Item, s.Sublist x.items →
      (s.map Cslib.Complexity.Knapsack.Item.weight).sum ≤ x.capacity →
      (s.map Cslib.Complexity.Knapsack.Item.value).sum ≤ kspOptValue x := by
  refine ⟨⟨Cslib.Algorithms.Lean.Knapsack.profitDP
      Cslib.Complexity.Knapsack.Item.weight Cslib.Complexity.Knapsack.Item.value
      x.capacity x.items,
    Cslib.Algorithms.Lean.Knapsack.profitDP_sublist x.capacity x.items,
    Cslib.Algorithms.Lean.Knapsack.sum_map_profitDP_le x.capacity x.items, rfl⟩,
    fun _ hs hsw => Cslib.Algorithms.Lean.Knapsack.sum_map_le_profitDP hs hsw⟩

/-- Exact equivalence between the `0-1` Knapsack maximization value `kspOptValue` (`paper.tex:299`)
and the `NP-complete` decision problem `KSPDecision`: `⟨items, W, goal⟩ ∈ KSPDecision` iff
`goal ≤ kspOptValue ⟨items, W⟩`. -/
public theorem mem_kspDecision_iff_le_kspOptValue (x : KSPDecisionInstance) :
    x ∈ KSPDecision ↔ x.goal ≤ kspOptValue ⟨x.items, x.capacity⟩ := by
  rw [Cslib.Complexity.mem_Knapsack_iff_sublist]
  obtain ⟨⟨sOpt, hsOptSub, hsOptW, hsOptV⟩, hMax⟩ := kspOptValue_spec ⟨x.items, x.capacity⟩
  exact ⟨fun ⟨s, hsSub, hsW, hsV⟩ => hsV.trans (hMax s hsSub hsW),
    fun hge => ⟨sOpt, hsOptSub, hsOptW, hsOptV.symm ▸ hge⟩⟩

/-- Computing `kspOptValue` (`paper.tex:299`) in polynomial time decides `KSPDecision ∈ P` and
implies `P = NP`. -/
public theorem p_eq_np_of_computableInPolyTime_kspOptValue
    (hOpt : ComputableInPolyTime kspOptValue encKSPOpt encNat)
    {γ : Type} (enc : γ ↪ List Bool) :
    PClass enc = NPClass enc :=
  p_eq_np_of_computableInPolyTime_maxOpt
    (proj := fun x : KSPDecisionInstance => KSPOptInstance.mk x.items x.capacity)
    (goal := Cslib.Complexity.KnapsackInstance.goal)
    (computableInPolyTime_kspOptMk (by fun_prop) (by fun_prop))
    (by fun_prop)
    mem_kspDecision_iff_le_kspOptValue
    Cslib.Complexity.Knapsack_npHard
    hOpt enc

end Papers.arxiv_2312_14890
