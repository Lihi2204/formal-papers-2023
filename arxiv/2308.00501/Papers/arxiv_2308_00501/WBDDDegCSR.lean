module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.DFS.CSR
public import Papers.arxiv_2308_00501.WBDDKernelCore

import CslibFrontier.Computability.WordRAM.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6: CSR Graph Representation & Bridge for Linear-Time Lemma 16 (`WBDDDegCSR`)

Defines `WBDDCSRInstance` (simple graphs on `Fin n` represented by duplicate-free, irreflexive,
symmetric adjacency lists with \textsc{WBDD} weights and budgets), its flat Word-RAM encoding
`WBDDCSRInstance.encode`, initial memory readback lemmas (`init_len`, `init_n`, `init_k`, `init_r`,
`init_offset`, `init_weight`, `init_target`, `init_csrAt`), the word-size envelope
`WBDDCSRInstance.wordBound`, and the canonical bridge `ofWBDDInstance` from `WBDDInstance`.

## Main definitions

* `Papers.«arxiv-2308.00501».WBDDCSRInstance`
* `Papers.«arxiv-2308.00501».WBDDCSRInstance.encode`, `wordBound`, `ofWBDDInstance`

## Main results

* `Papers.«arxiv-2308.00501».WBDDCSRInstance.mDir_eq_two_mul_m`
* `Papers.«arxiv-2308.00501».WBDDCSRInstance.inputFits_of_fits_wordBound`
* `Papers.«arxiv-2308.00501».WBDDCSRInstance.ofWBDDInstance_spec`
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Algorithms.Lean.DFS
open Cslib.Algorithms.WordRAM.DFS
open Cslib.Complexity SimpleGraph

/-- A finite simple graph on `Fin n` represented by duplicate-free, irreflexive, symmetric
adjacency lists together with \textsc{WBDD} parameters `(k, r, weights)`. -/
structure WBDDCSRInstance where
  /-- Number of vertices. -/
  n : ℕ
  /-- Adjacency lists on `Fin n`. -/
  adj : Fin n → List (Fin n)
  /-- Each adjacency list has no duplicates. -/
  adj_nodup : ∀ u, (adj u).Nodup
  /-- No self-loops. -/
  adj_irrefl : ∀ u, u ∉ adj u
  /-- Undirected symmetry. -/
  adj_symm : ∀ u v, v ∈ adj u ↔ u ∈ adj v
  /-- Deletion budget `k`. -/
  k : ℕ
  /-- Degree-plus-weight threshold `r`. -/
  r : ℕ
  /-- Initial vertex weights. -/
  weights : Fin n → ℕ

namespace WBDDCSRInstance

/-- Induced `SimpleGraph (Fin G.n)` from `G.adj`. -/
def toSimpleGraph (G : WBDDCSRInstance) : SimpleGraph (Fin G.n) where
  Adj u v := v ∈ G.adj u
  symm := ⟨fun _ _ h => (G.adj_symm _ _).mp h⟩
  loopless := ⟨fun u h => G.adj_irrefl u h⟩

@[simp]
theorem toSimpleGraph_adj (G : WBDDCSRInstance) (u v : Fin G.n) :
    G.toSimpleGraph.Adj u v ↔ v ∈ G.adj u := Iff.rfl

instance (G : WBDDCSRInstance) : DecidableRel G.toSimpleGraph.Adj :=
  fun u v => decidable_of_iff (v ∈ G.adj u) (G.toSimpleGraph_adj u v).symm

/-- Total number of directed arc entries `∑ u, (G.adj u).length = 2 * |E|`. -/
def mDir (G : WBDDCSRInstance) : ℕ :=
  csrOffset G.adj G.n

theorem mDir_eq (G : WBDDCSRInstance) : G.mDir = csrOffset G.adj G.n := by
  unfold mDir
  rfl

/-- Number of undirected edges `|E(G)|`. -/
def m (G : WBDDCSRInstance) : ℕ :=
  G.toSimpleGraph.edgeFinset.card

theorem mDir_eq_sum (G : WBDDCSRInstance) :
    G.mDir = ∑ u : Fin G.n, (G.adj u).length := by
  unfold mDir
  rw [csrOffset_eq_outDegreeSum, outDegreeSum, Fin.sum_univ_def]

theorem degree_toSimpleGraph (G : WBDDCSRInstance) (u : Fin G.n) :
    G.toSimpleGraph.degree u = (G.adj u).length := by
  rw [← G.toSimpleGraph.card_neighborFinset_eq_degree]
  have hset : G.toSimpleGraph.neighborFinset u = (G.adj u).toFinset := by
    ext v
    rw [mem_neighborFinset, List.mem_toFinset, G.toSimpleGraph_adj]
  rw [hset, List.toFinset_card_of_nodup (G.adj_nodup u)]

theorem mDir_eq_two_mul_m (G : WBDDCSRInstance) :
    G.mDir = 2 * G.m := by
  rw [mDir_eq_sum, m]
  have hsum : (∑ u : Fin G.n, (G.adj u).length) = ∑ u : Fin G.n, G.toSimpleGraph.degree u := by
    refine Finset.sum_congr rfl fun u _ => (G.degree_toSimpleGraph u).symm
  rw [hsum, G.toSimpleGraph.sum_degrees_eq_twice_card_edges]

/-- Maximum initial vertex weight. -/
def maxWeight (G : WBDDCSRInstance) : ℕ :=
  (List.finRange G.n).foldl (fun acc v => max acc (G.weights v)) 0

theorem weight_le_maxWeight (G : WBDDCSRInstance) (v : Fin G.n) :
    G.weights v ≤ G.maxWeight := by
  have hgen : ∀ (l : List (Fin G.n)) (a : ℕ),
      (∀ x ∈ l, G.weights x ≤ l.foldl (fun acc y => max acc (G.weights y)) a) ∧
      a ≤ l.foldl (fun acc y => max acc (G.weights y)) a := by
    intro l
    induction l with
    | nil => intro a; exact ⟨fun _ hx => by simp at hx, le_rfl⟩
    | cons y ys ih =>
      intro a
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max a (G.weights y))
      refine ⟨fun x hx => ?_, le_trans (le_max_left _ _) h2⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_trans (le_max_right _ _) h2
      · exact h1 x hx
  exact (hgen (List.finRange G.n) 0).1 v (List.mem_finRange v)

/-- Word-size envelope guaranteeing all inputs, addresses, and intermediate values fit in
`w`-bit words whenever `Fits w G.wordBound`. -/
def wordBound (G : WBDDCSRInstance) : ℕ :=
  12 * G.n + 2 * G.mDir + 2 * G.r + G.k + 2 * G.maxWeight + 20

theorem wordBound_eq (G : WBDDCSRInstance) :
    G.wordBound = 12 * G.n + 2 * G.mDir + 2 * G.r + G.k + 2 * G.maxWeight + 20 := by
  unfold wordBound
  rfl

/-- Word-list encoding of `G`:
`[n, k, r] ++ [off 0, ..., off n] ++ [w₀ 0, ..., w₀ (n-1)] ++ edgeTargets`. -/
def encode (G : WBDDCSRInstance) : List ℕ :=
  G.n :: G.k :: G.r ::
    ((List.range (G.n + 1)).map (csrOffset G.adj) ++
      (List.finRange G.n).map G.weights ++
      (List.finRange G.n).flatMap fun u => (G.adj u).map Fin.val)

private theorem length_flatMap_adj (G : WBDDCSRInstance) :
    ((List.finRange G.n).flatMap fun u => (G.adj u).map Fin.val).length = G.mDir := by
  rw [List.length_flatMap]
  simp only [List.length_map, mDir, csrOffset_eq_outDegreeSum, outDegreeSum]

theorem encode_length (G : WBDDCSRInstance) :
    G.encode.length = 2 * G.n + G.mDir + 4 := by
  simp only [encode, List.length_cons, List.length_append, List.length_map, List.length_range,
    List.length_finRange, length_flatMap_adj]
  omega

private theorem mem_encode_le_wordBound (G : WBDDCSRInstance) :
    ∀ x ∈ G.encode, x < G.wordBound := by
  intro x hx
  simp only [encode, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    List.mem_finRange, List.mem_flatMap, true_and] at hx
  rcases hx with rfl | rfl | rfl | ((⟨i, hi, rfl⟩ | ⟨v, rfl⟩) | ⟨u, v, hv, rfl⟩)
  · unfold wordBound; omega
  · unfold wordBound; omega
  · unfold wordBound; omega
  · have := csrOffset_mono G.adj (by omega : i ≤ G.n)
    change csrOffset G.adj i < G.wordBound
    have : csrOffset G.adj G.n = G.mDir := rfl
    unfold wordBound; omega
  · have := G.weight_le_maxWeight v
    unfold wordBound; omega
  · have : (v : ℕ) < G.n := v.isLt
    unfold wordBound; omega

theorem inputFits_of_fits_wordBound (G : WBDDCSRInstance) {w : ℕ}
    (hfit : Cslib.WordRAM.Fits w G.wordBound) :
    Cslib.WordRAM.InputFits w G.encode := by
  refine ⟨?_, fun x hx => hfit.of_le (G.mem_encode_le_wordBound x hx).le⟩
  rw [G.encode_length]
  exact hfit.of_le (by unfold wordBound; omega)

/-! ### Initial memory readback lemmas for `G.encode` -/

section InitReadback

open Cslib.WordRAM

theorem init_len (G : WBDDCSRInstance) {reg : ℕ} :
    (Data.init G.encode : Data reg).mem 0 = 2 * G.n + G.mDir + 4 := by
  rw [Data.init_mem_zero, G.encode_length]

theorem init_n (G : WBDDCSRInstance) {reg : ℕ} :
    (Data.init G.encode : Data reg).mem 1 = G.n := by
  simp [Data.init_mem_succ, encode]

theorem init_k (G : WBDDCSRInstance) {reg : ℕ} :
    (Data.init G.encode : Data reg).mem 2 = G.k := by
  simp [Data.init_mem_succ, encode]

theorem init_r (G : WBDDCSRInstance) {reg : ℕ} :
    (Data.init G.encode : Data reg).mem 3 = G.r := by
  simp [Data.init_mem_succ, encode]

theorem init_offset (G : WBDDCSRInstance) {reg : ℕ} {i : ℕ} (hi : i ≤ G.n) :
    (Data.init G.encode : Data reg).mem (4 + i) = csrOffset G.adj i := by
  have h := Data.init_mem_succ (r := reg) G.encode (3 + i)
  rw [show 3 + i + 1 = 4 + i by omega] at h
  rw [h, List.getD_eq_getElem?_getD, encode]
  rw [show (3 + i) = i + 3 by omega]
  simp only [List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
    List.getElem?_map, List.getElem?_range (by omega)]
  rfl

theorem init_weight (G : WBDDCSRInstance) {reg : ℕ} (v : Fin G.n) :
    (Data.init G.encode : Data reg).mem (5 + G.n + v.val) = G.weights v := by
  have h := Data.init_mem_succ (r := reg) G.encode (4 + G.n + v.val)
  rw [show 4 + G.n + v.val + 1 = 5 + G.n + v.val by omega] at h
  rw [h, List.getD_eq_getElem?_getD, encode]
  rw [show 4 + G.n + v.val = (1 + G.n + v.val) + 3 by omega]
  simp only [List.getElem?_cons_succ]
  have h1 : ((List.range (G.n + 1)).map (csrOffset G.adj)).length = G.n + 1 := by simp
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), h1,
    show 1 + G.n + v.val - (G.n + 1) = v.val by omega, List.getElem?_map,
    List.getElem?_eq_getElem (by simp)]
  simp

private theorem flatMap_adj_getElem? (G : WBDDCSRInstance) (u : Fin G.n) {j : ℕ}
    (hj : j < (G.adj u).length) :
    ((List.finRange G.n).flatMap fun x => (G.adj x).map Fin.val)[
      csrOffset G.adj u.val + j]? = some ((G.adj u)[j]).val := by
  have hsplit : List.finRange G.n =
      (List.finRange G.n).take u.val ++ u :: (List.finRange G.n).drop (u.val + 1) := by
    have hlt : u.val < (List.finRange G.n).length := by simp
    conv_lhs => rw [← List.take_append_drop u.val (List.finRange G.n)]
    congr 1
    rw [List.drop_eq_getElem_cons hlt]
    simp
  rw [hsplit, List.flatMap_append, List.flatMap_cons]
  have hlen_take :
      (((List.finRange G.n).take u.val).flatMap fun x => (G.adj x).map Fin.val).length =
        csrOffset G.adj u.val := by
    rw [List.length_flatMap]
    simp only [List.length_map, csrOffset]
  rw [List.getElem?_append_right (by omega), hlen_take,
    show csrOffset G.adj u.val + j - csrOffset G.adj u.val = j by omega,
    List.getElem?_append_left (by simp; omega), List.getElem?_map,
    List.getElem?_eq_getElem hj]
  rfl

theorem init_target (G : WBDDCSRInstance) {reg : ℕ} (u : Fin G.n) {j : ℕ}
    (hj : j < (G.adj u).length) :
    (Data.init G.encode : Data reg).mem (5 + 2 * G.n + csrOffset G.adj u.val + j) =
      ((G.adj u)[j]).val := by
  have h := Data.init_mem_succ (r := reg) G.encode (4 + 2 * G.n + csrOffset G.adj u.val + j)
  rw [show 4 + 2 * G.n + csrOffset G.adj u.val + j + 1 =
    5 + 2 * G.n + csrOffset G.adj u.val + j by omega] at h
  rw [h, List.getD_eq_getElem?_getD, encode]
  rw [show 4 + 2 * G.n + csrOffset G.adj u.val + j =
    (1 + 2 * G.n + csrOffset G.adj u.val + j) + 3 by omega]
  simp only [List.getElem?_cons_succ]
  have hlen1 :
      ((List.range (G.n + 1)).map (csrOffset G.adj) ++ (List.finRange G.n).map G.weights).length =
        2 * G.n + 1 := by
    simp; omega
  rw [List.getElem?_append_right (by omega), hlen1,
    show 1 + 2 * G.n + csrOffset G.adj u.val + j - (2 * G.n + 1) =
      csrOffset G.adj u.val + j by omega,
    flatMap_adj_getElem? G u hj]
  rfl

theorem init_csrAt (G : WBDDCSRInstance) {reg : ℕ} :
    CSRAt G.adj 4 (5 + 2 * G.n) (Data.init G.encode : Data reg).mem :=
  ⟨fun _ hi => G.init_offset hi, fun u _ hk => G.init_target u hk⟩

end InitReadback

/-! ### Bridge from `WBDDInstance` to `WBDDCSRInstance` -/

/-- Convert an arbitrary `WBDDInstance` into a `WBDDCSRInstance` on `Fin n` where
`n = x.graph.distinctVertices.length`. -/
def ofWBDDInstance (x : WBDDInstance) : WBDDCSRInstance where
  n := x.graph.distinctVertices.length
  adj u :=
    let vs := x.graph.distinctVertices
    let vLabel := vs[u.1]
    (List.finRange vs.length).filter fun w =>
      x.graph.adjBool vLabel vs[w.1]
  adj_nodup u := (List.nodup_finRange _).filter _
  adj_irrefl u h := by
    simp only [List.mem_filter, List.mem_finRange, true_and] at h
    have hadj : x.graph.toSimpleGraph.Adj x.graph.distinctVertices[u.1]
        x.graph.distinctVertices[u.1] :=
      (Graph.adjBool_eq_true_iff x.graph _ _).mp h
    exact x.graph.toSimpleGraph.loopless.irrefl _ hadj
  adj_symm u v := by
    simp only [List.mem_filter, List.mem_finRange, true_and, Graph.adjBool_eq_true_iff]
    exact ⟨fun h => x.graph.toSimpleGraph.symm.symm _ _ h,
      fun h => x.graph.toSimpleGraph.symm.symm _ _ h⟩
  k := x.k
  r := x.r
  weights u := colorOf x.graph x.weights x.graph.distinctVertices[u.1]

theorem ofWBDDInstance_k (x : WBDDInstance) : (ofWBDDInstance x).k = x.k := by
  unfold ofWBDDInstance; rfl

theorem ofWBDDInstance_r (x : WBDDInstance) : (ofWBDDInstance x).r = x.r := by
  unfold ofWBDDInstance; rfl

/-- Canonical graph isomorphism between `(ofWBDDInstance x).toSimpleGraph` and
`x.graph.induced`. -/
def ofWBDDInstanceIso (x : WBDDInstance) :
    (ofWBDDInstance x).toSimpleGraph ≃g x.graph.induced where
  toFun u := ⟨x.graph.distinctVertices[u.1],
    Graph.mem_distinctVertices.mp (List.getElem_mem u.isLt)⟩
  invFun v := ⟨x.graph.distinctVertices.idxOf v.1,
    List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr v.2)⟩
  left_inv u := by
    ext
    exact (Graph.nodup_distinctVertices x.graph).idxOf_getElem u.1 u.isLt
  right_inv v := by
    ext
    exact List.getElem_idxOf
      (List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr v.2))
  map_rel_iff' {u w} := by
    rw [Graph.induced_adj, toSimpleGraph_adj]
    have hmem : w ∈ (ofWBDDInstance x).adj u ↔
        x.graph.adjBool x.graph.distinctVertices[u.1] x.graph.distinctVertices[w.1] = true := by
      change (⟨w.1, w.isLt⟩ : Fin x.graph.distinctVertices.length) ∈
        (List.finRange x.graph.distinctVertices.length).filter
          (fun w' => x.graph.adjBool x.graph.distinctVertices[u.1]
            x.graph.distinctVertices[w'.1]) ↔ _
      simp only [List.mem_filter, List.mem_finRange, true_and]
    rw [hmem, Graph.adjBool_eq_true_iff]
    rfl

theorem ofWBDDInstance_spec (x : WBDDInstance) :
    let G := ofWBDDInstance x
    G.n = x.graph.distinctVertices.length ∧
    G.m = x.graph.induced.edgeFinset.card ∧
    SimpleGraph.fesNum G.toSimpleGraph = graphFEN x.graph ∧
    (HasWBDDSolution G.toSimpleGraph G.r G.k G.weights ↔
      HasWBDDSolution x.graph.induced x.r x.k (fun v => colorOf x.graph x.weights v.1)) := by
  intro G
  let iso := ofWBDDInstanceIso x
  have hm : G.m = x.graph.induced.edgeFinset.card := by
    classical
    unfold m
    refine Finset.card_bij (fun e _ => Sym2.map iso.toEquiv e) ?_ ?_ ?_
    · intro e he
      rw [mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ a b =>
        change G.toSimpleGraph.Adj a b at he
        rw [Sym2.map_mk, mem_edgeSet]
        exact iso.map_rel_iff.mpr he
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective iso.toEquiv.injective h
    · intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        refine ⟨s(iso.symm a, iso.symm b), ?_, ?_⟩
        · rw [mem_edgeFinset]
          exact (iso.symm.map_rel_iff).mpr he
        · simp
  have hfen : SimpleGraph.fesNum G.toSimpleGraph = graphFEN x.graph := by
    rw [graphFEN_eq]
    exact SimpleGraph.Iso.fesNum_eq iso
  have hsol : HasWBDDSolution G.toSimpleGraph G.r G.k G.weights ↔
      HasWBDDSolution x.graph.induced x.r x.k (fun v => colorOf x.graph x.weights v.1) := by
    refine hasWBDDSolution_iso_iff iso (fun v => ?_)
    rfl
  exact ⟨rfl, hm, hfen, hsol⟩

end WBDDCSRInstance

end Papers.arxiv_2308_00501
