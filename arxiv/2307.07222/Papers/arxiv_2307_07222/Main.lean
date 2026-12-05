module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiri Chechik, Shay Mozes, Oren Weimann,
   "Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs", arXiv:2307.07222,
   https://arxiv.org/abs/2307.07222. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07222.QueryTime

import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import Mathlib.Tactic.FinCases

/-!
# Main Theorems and Non-Degenerate Planar Witness

This module packages the end-to-end fault-tolerant reachability labeling scheme of Chechik, Mozes,
and Weimann (`arXiv:2307.07222`, Abstract and Section 1 "Our results"):

* `Papers.arxiv_2307_07222.exists_polylogFTReachabilityScheme`: every finite directed planar
  graph admits a single-fault reachability labeling of polylogarithmic bit-length
  `≤ 10 ^ 16 * (Nat.log 2 |V| + 2) ^ 9` with a universal deterministic multi-tape Turing machine
  decoder running in polynomial time in the label bit-length (hence polylogarithmic time in `|V|`).
* `Papers.arxiv_2307_07222.exists_polylogFTReachabilityScheme_wordRAM`: the same universal
  scheme accompanied by a single fixed uniform Word RAM program over `Basis.additive` deciding
  fault-tolerant reachability in polylogarithmic instructions at logarithmic word size.
* `Papers.arxiv_2307_07222.witnessDigraph5_joint_witness`: a concrete 5-vertex directed planar
  graph with a cycle and bypass edge jointly witnessing planarity, `PlanarTriangulation`,
  `DipathSpanningTree`, bounded-depth `DecompTree`, positive and negative fault-tolerant
  reachability queries, and exact evaluation of `fullDecode` on `encFullLabel ∘ fullLabel`.

## Main results

* `Papers.arxiv_2307_07222.exists_polylogFTReachabilityScheme`
* `Papers.arxiv_2307_07222.exists_polylogFTReachabilityScheme_wordRAM`
* `Papers.arxiv_2307_07222.witnessDigraph5_joint_witness`

## References

* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

/-- **Main Theorem (Chechik–Mozes–Weimann, Abstract & Section 1, `main.tex` L92–94, L135)**:
There exists a universal single-vertex fault-tolerant reachability labeling scheme for all finite
directed planar graphs with `O((log |V| + 2)^9)`-bit vertex labels and a polynomial-time
multi-tape Turing machine decoder (hence polylogarithmic query time in `|V|`). -/
theorem exists_polylogFTReachabilityScheme :
    Nonempty PolylogFTReachabilityScheme :=
  ⟨{
    decode := fullDecode
    sizeConst := 10 ^ 16
    sizeExp := 9
    decode_polyTime := fullDecode_polyTime
    exists_labeling := fun G hpl ↦
      ⟨fun v ↦ encFullLabel (fullLabel G hpl v),
        fun v ↦ encFullLabel_length_le G hpl v,
        fun s t f ↦ by
          rw [fullDecode_encFullLabel]
          exact fullQuery_correct G hpl s t f⟩
  }⟩

/-- **Main Theorem with Uniform Word RAM Query Time (`main.tex` L92–94, L135)**:
There exists a universal bitstring decoder `decode` decided by one fixed uniform Word RAM program
over `Basis.additive` at logarithmic word size in polylogarithmic instructions in `|V|`, such that
every finite directed planar graph admits `O((log |V| + 2)^9)`-bit vertex labels decoding exactly
to `FTReachable G s t f`. -/
theorem exists_polylogFTReachabilityScheme_wordRAM :
    ∃ (decode : List Bool × List Bool × List Bool → Bool) (cSize dSize cTime dTime : ℕ),
      Cslib.WordRAM.UniformDecidableInTimeLogWord .additive
        {p : List Bool × List Bool × List Bool | decode p = true}
        (fun _ p ↦ (encThreeLabels p).map Bool.toNat)
        (fun p ↦ (encThreeLabels p).length)
        (fun p _ ↦ cTime * ((encThreeLabels p).length + 1) ^ dTime + cTime) ∧
      (∀ {V : Type} [Fintype V] (G : Digraph V),
        IsDirectedPlanar G →
        ∃ label : V → List Bool,
          (∀ v : V, (label v).length ≤ cSize * (Nat.log 2 (Fintype.card V) + 2) ^ dSize) ∧
          (∀ s t f : V, decode (label s, label t, label f) = true ↔ FTReachable G s t f)) := by
  obtain ⟨cTime, dTime, hram⟩ := fullDecode_wordRAM_polylogTime
  exact ⟨fullDecode, 10 ^ 16, 9, cTime, dTime, hram, fun G hpl ↦
    ⟨fun v ↦ encFullLabel (fullLabel G hpl v),
      fun v ↦ encFullLabel_length_le G hpl v,
      fun s t f ↦ by
        rw [fullDecode_encFullLabel]
        exact fullQuery_correct G hpl s t f⟩⟩

section NonDegenerateWitness

/-- Concrete 5-vertex directed planar witness graph with directed edges
`0 → 1, 1 → 3, 3 → 2, 2 → 4, 0 → 2` (a directed spanning path with a bypass edge `0 → 2`). -/
def witnessDigraph5 : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨ (u = 0 ∧ v = 2)

private lemma witnessDigraph5_le_dipyramid :
    witnessDigraph5.toSimpleGraphInclusive ≤ SimpleGraph.triangularDipyramidGraph := by
  intro u v huv
  rw [SimpleGraph.triangularDipyramidGraph_adj]
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, witnessDigraph5] at huv
  fin_cases u <;> fin_cases v <;> simp at huv ⊢

/-- The 5-vertex witness graph `witnessDigraph5` is topologically planar. -/
theorem witnessDigraph5_isDirectedPlanar : IsDirectedPlanar witnessDigraph5 :=
  isDirectedPlanar_iff.mpr <|
    (SimpleGraph.isTopologicallyPlanar_iff_isKuratowskiPlanar _).mpr
      (SimpleGraph.isKuratowskiPlanar_triangularDipyramidGraph.mono witnessDigraph5_le_dipyramid)

/-- Vertex `4` remains reachable from `0` in `witnessDigraph5 \ {1}` via the bypass `0 → 2 → 4`. -/
theorem witnessDigraph5_ftReachable_avoid_1 : FTReachable witnessDigraph5 0 4 1 := by
  have h02 : ReachableIn witnessDigraph5 ({1}ᶜ : Set (Fin 5)) 0 2 :=
    reachableIn_single (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have h24 : ReachableIn witnessDigraph5 ({1}ᶜ : Set (Fin 5)) 2 4 :=
    reachableIn_single (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  exact ftReachable_iff.mpr (h02.trans h24)

/-- Vertex `4` is not reachable from `0` in `witnessDigraph5 \ {2}` since `{0, 1, 3}` is closed
under outgoing edges in `witnessDigraph5 \ {2}`. -/
theorem witnessDigraph5_not_ftReachable_avoid_2 : ¬ FTReachable witnessDigraph5 0 4 2 := by
  intro hreach
  have hmem : (4 : Fin 5) ∈ ({0, 1, 3} : Set (Fin 5)) :=
    (ftReachable_iff.mp hreach).induction (motive := fun x _ ↦ x ∈ ({0, 1, 3} : Set (Fin 5)))
      (fun _ ↦ by simp)
      (fun {u v} _ hv _ hadj hu ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hv
        simp only [witnessDigraph5] at hadj
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp
        · simp
        · exact absurd rfl hv
        · simp at hu
        · exact absurd rfl hv)
  simp at hmem

/-- `witnessDigraph5` admits a `DipathSpanningTree` (via the 3-layer construction rooted at `0`). -/
theorem witnessDigraph5_nonempty_dipathTree : Nonempty (DipathSpanningTree witnessDigraph5) := by
  refine exists_dipathSpanningTree_of_threeLayers witnessDigraph5 0 Set.univ Set.univ ?_
    (fun v _ ↦ ⟨v, trivial, reachableIn_refl trivial⟩)
    (fun v ↦ ⟨v, trivial, reachableIn_refl trivial⟩)
  intro v _
  have h01 : ReachableIn witnessDigraph5 Set.univ 0 1 :=
    reachableIn_single trivial trivial (Or.inl ⟨rfl, rfl⟩)
  have h02 : ReachableIn witnessDigraph5 Set.univ 0 2 :=
    reachableIn_single trivial trivial (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have h13 : ReachableIn witnessDigraph5 Set.univ 1 3 :=
    reachableIn_single trivial trivial (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h24 : ReachableIn witnessDigraph5 Set.univ 2 4 :=
    reachableIn_single trivial trivial (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  fin_cases v
  · exact reachableIn_refl trivial
  · exact h01
  · exact h02
  · exact h01.trans h13
  · exact h02.trans h24

/-- **Joint non-vacuity witness**: on the 5-vertex directed planar digraph `witnessDigraph5`, all
major structures (`IsDirectedPlanar`, `PlanarTriangulation`, `DipathSpanningTree`, bounded-depth
`DecompTree`), both positive and negative fault-tolerant reachability queries, and the end-to-end
bitstring labeling `encFullLabel ∘ fullLabel` with `fullDecode` hold simultaneously. -/
theorem witnessDigraph5_joint_witness :
    IsDirectedPlanar witnessDigraph5 ∧
    Nonempty (PlanarTriangulation witnessDigraph5.toSimpleGraphInclusive) ∧
    Nonempty (DipathSpanningTree witnessDigraph5) ∧
    (∃ (Tri : PlanarTriangulation witnessDigraph5.toSimpleGraphInclusive)
      (T : DipathSpanningTree witnessDigraph5)
      (DT : DecompTree Tri T Finset.univ),
        DT.depth ≤ 2 * Nat.log 2 (Fintype.card (Fin 5)) + 4) ∧
    FTReachable witnessDigraph5 0 4 1 ∧
    ¬ FTReachable witnessDigraph5 0 4 2 ∧
    ∃ label : Fin 5 → List Bool,
      (∀ v : Fin 5, (label v).length ≤ 10 ^ 16 * (Nat.log 2 (Fintype.card (Fin 5)) + 2) ^ 9) ∧
      fullDecode (label 0, label 4, label 1) = true ∧
      fullDecode (label 0, label 4, label 2) = false := by
  have hpl := witnessDigraph5_isDirectedPlanar
  have htri : Nonempty (PlanarTriangulation witnessDigraph5.toSimpleGraphInclusive) :=
    exists_planarTriangulation (by simp) (isDirectedPlanar_iff.mp hpl)
  have htree := witnessDigraph5_nonempty_dipathTree
  obtain ⟨Tri⟩ := htri
  obtain ⟨T⟩ := htree
  obtain ⟨DT, hDT⟩ := exists_decompTree (by simp) Tri T
  have hpos := witnessDigraph5_ftReachable_avoid_1
  have hneg := witnessDigraph5_not_ftReachable_avoid_2
  refine ⟨hpl, ⟨Tri⟩, ⟨T⟩, ⟨Tri, T, DT, hDT⟩, hpos, hneg,
    fun v ↦ encFullLabel (fullLabel witnessDigraph5 hpl v),
    fun v ↦ encFullLabel_length_le witnessDigraph5 hpl v, ?_, ?_⟩
  · rw [fullDecode_encFullLabel, fullQuery_correct witnessDigraph5 hpl]
    exact hpos
  · cases hval : fullDecode (encFullLabel (fullLabel witnessDigraph5 hpl 0),
        encFullLabel (fullLabel witnessDigraph5 hpl 4),
        encFullLabel (fullLabel witnessDigraph5 hpl 2)) with
    | false => rfl
    | true =>
      rw [fullDecode_encFullLabel, fullQuery_correct witnessDigraph5 hpl] at hval
      exact absurd hval hneg

end NonDegenerateWitness

end Papers.arxiv_2307_07222
