module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, Anthony Perez, "An improved
   kernelization algorithm for Trivially Perfect Editing", arXiv:2306.16899v2,
   https://arxiv.org/abs/2306.16899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.Kernelization
public import Papers.arxiv_2306_16899.Strategy
public import Papers.arxiv_2306_16899.PolyReduce

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic-Vertex Polynomial Kernels for Trivially Perfect Editing, Deletion, and Completion

This module formalizes the headline kernelization theorems from Sections 4–5 of Dumas and Perez
(2023), *"An improved kernelization algorithm for Trivially Perfect Editing"*
(`arXiv:2306.16899v2`):

* `TPEInstance` and its binary encoding `encTPEInstance`, together with the parameterized decision
  problems `TriviallyPerfectEditing`, `TriviallyPerfectDeletion`, and `TriviallyPerfectCompletion`.
* `tpeKernel`: the polynomial-time kernelization algorithm applying Rules 1–5 (`reduceVerts`),
  checking the `276k² + 58k` vertex bound, relabeling surviving vertices to `0, …, m - 1`, and
  mapping oversized instances to the fixed 4-vertex `P_4` NO-instance `tpeNoInstance`.
* **Theorem 2** (`isKernelization_tpeKernel`, `thm_result`): Trivially Perfect Editing admits a
  polynomial kernel with at most `276k² + 58k` vertices (for `k ≥ 1`, and at most `4` for `k = 0`)
  and encoded length at most `10 ^ 9 * (k + 1) ^ 6`.
* **Theorem 3** (`isKernelization_tpdKernel`, `thm_resultTPD`): Trivially Perfect Deletion admits
  the same `O(k²)`-vertex polynomial kernel.
* **Completion corollary** (`isKernelization_tpcKernel`, `thm_resultTPC`): Trivially Perfect
  Completion admits the same `O(k²)`-vertex polynomial kernel.
-/

public section

namespace Papers.arxiv_2306_16899

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### Instances, encoding, and parameterized problems -/

/-- An instance `(graph, k)` of Trivially Perfect Editing / Deletion / Completion. -/
@[ext]
structure TPEInstance where
  /-- The input graph on declared natural-number vertices. -/
  graph : Cslib.Complexity.Graph
  /-- The edit-budget parameter `k`. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Standard binary encoding of a `TPEInstance` as the framed pair `(encGraph, encNat)`. -/
@[expose] def encTPEInstance : TPEInstance ↪ List Bool :=
  ⟨fun x => encPair encGraph encNat (x.graph, x.k), fun a b h => by
    have hp := (encPair encGraph encNat).injective h
    exact TPEInstance.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩

theorem encTPEInstance_apply (x : TPEInstance) :
    encTPEInstance x = encPair encGraph encNat (x.graph, x.k) := rfl

/-- The parameterized **Trivially Perfect Editing** problem. -/
@[expose] def TriviallyPerfectEditing : Set TPEInstance :=
  {x | HasKEditing x.graph.induced x.k}

/-- The parameterized **Trivially Perfect Deletion** problem. -/
@[expose] def TriviallyPerfectDeletion : Set TPEInstance :=
  {x | HasKDeletion x.graph.induced x.k}

/-- The parameterized **Trivially Perfect Completion** problem. -/
@[expose] def TriviallyPerfectCompletion : Set TPEInstance :=
  {x | HasKCompletion x.graph.induced x.k}

/-! ### Fixed NO-instance (`P_4`, `k = 0`) -/

/-- A fixed 4-vertex path `P_4` with budget `k = 0`, which is a NO-instance for Editing, Deletion,
and Completion simultaneously. -/
@[expose] def tpeNoInstance : TPEInstance :=
  ⟨⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3)]⟩, 0⟩

private theorem tpeNoInstance_not_tp : ¬ IsTriviallyPerfect tpeNoInstance.graph.induced := by
  intro htp
  have hp4 := (isTriviallyPerfect_iff_isP4C4Free.mp htp).1
  let v0 : {v // v ∈ tpeNoInstance.graph.vertices} := ⟨0, by decide⟩
  let v1 : {v // v ∈ tpeNoInstance.graph.vertices} := ⟨1, by decide⟩
  let v2 : {v // v ∈ tpeNoInstance.graph.vertices} := ⟨2, by decide⟩
  let v3 : {v // v ∈ tpeNoInstance.graph.vertices} := ⟨3, by decide⟩
  refine hp4 v0 v1 v2 v3 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Graph.induced_adj, Graph.toSimpleGraph_adj, tpeNoInstance, v0, v1]
  · simp [Graph.induced_adj, Graph.toSimpleGraph_adj, tpeNoInstance, v1, v2]
  · simp [Graph.induced_adj, Graph.toSimpleGraph_adj, tpeNoInstance, v2, v3]
  · simp [Graph.induced_adj, Graph.toSimpleGraph_adj, tpeNoInstance, v0, v2]
  · simp [Graph.induced_adj, Graph.toSimpleGraph_adj, tpeNoInstance, v0, v3]
  · simp [Graph.induced_adj, Graph.toSimpleGraph_adj, tpeNoInstance, v1, v3]

theorem tpeNoInstance_notMem_editing : tpeNoInstance ∉ TriviallyPerfectEditing := by
  rintro ⟨F, -, hFcard, hFtp⟩
  have hF0 : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hFcard)
  subst hF0
  rw [editGraph_empty] at hFtp
  exact tpeNoInstance_not_tp hFtp

theorem tpeNoInstance_notMem_deletion : tpeNoInstance ∉ TriviallyPerfectDeletion :=
  fun ⟨F, hF⟩ => tpeNoInstance_notMem_editing ⟨F, hF.1⟩

theorem tpeNoInstance_notMem_completion : tpeNoInstance ∉ TriviallyPerfectCompletion :=
  fun ⟨F, hF⟩ => tpeNoInstance_notMem_editing ⟨F, hF.1⟩

/-! ### Relabeling the reduced induced subgraph to `0, …, m - 1` -/

/-- Edge list of the induced subgraph of `G` on `vs`, relabeled to indices `0, …, vs.length - 1`. -/
@[expose] def relabelEdges (G : Cslib.Complexity.Graph) (vs : List ℕ) : List (ℕ × ℕ) :=
  (List.range vs.length).flatMap fun i =>
    ((List.range vs.length).filter fun j =>
      G.adjBool (vs.getD i 0) (vs.getD j 0)).map fun j => (i, j)

/-- The induced subgraph of `G` on `vs`, relabeled to vertices `0, …, vs.length - 1`. -/
@[expose] def relabelGraph (G : Cslib.Complexity.Graph) (vs : List ℕ) :
    Cslib.Complexity.Graph :=
  ⟨List.range vs.length, relabelEdges G vs⟩

private theorem mem_relabelEdges {G : Cslib.Complexity.Graph} {vs : List ℕ} {i j : ℕ} :
    (i, j) ∈ relabelEdges G vs ↔
      i < vs.length ∧ j < vs.length ∧ G.toSimpleGraph.Adj (vs.getD i 0) (vs.getD j 0) := by
  simp only [relabelEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Prod.mk.injEq, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨i', hi', j', ⟨hj', hadj⟩, rfl, rfl⟩
    exact ⟨hi', hj', hadj⟩
  · rintro ⟨hi, hj, hadj⟩
    exact ⟨i, hi, j, ⟨hj, hadj⟩, rfl, rfl⟩

/-- Relabeling a nodup vertex sublist `vs` to `0, …, vs.length - 1` yields an isomorphic graph. -/
def isoRelabelGraph (G : Cslib.Complexity.Graph) {vs : List ℕ} (hnd : vs.Nodup) :
    inducedVerts G vs ≃g (relabelGraph G vs).induced where
  toFun v := ⟨vs.idxOf v.1, List.mem_range.mpr (List.idxOf_lt_length_of_mem v.2)⟩
  invFun i := ⟨vs.getD i.1 0, by
    have hi : i.1 < vs.length := List.mem_range.mp i.2
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi⟩
  left_inv v := by
    apply Subtype.ext
    dsimp only
    have hi : vs.idxOf v.1 < vs.length := List.idxOf_lt_length_of_mem v.2
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_idxOf hi
  right_inv i := by
    apply Subtype.ext
    dsimp only
    have hi : i.1 < vs.length := List.mem_range.mp i.2
    rw [List.getD_eq_getElem _ _ hi]
    exact List.Nodup.idxOf_getElem hnd i.1 hi
  map_rel_iff' {u v} := by
    have hu : vs.idxOf u.1 < vs.length := List.idxOf_lt_length_of_mem u.2
    have hv : vs.idxOf v.1 < vs.length := List.idxOf_lt_length_of_mem v.2
    have hgu : vs.getD (vs.idxOf u.1) 0 = u.1 := by
      rw [List.getD_eq_getElem _ _ hu]; exact List.getElem_idxOf hu
    have hgv : vs.getD (vs.idxOf v.1) 0 = v.1 := by
      rw [List.getD_eq_getElem _ _ hv]; exact List.getElem_idxOf hv
    change (relabelGraph G vs).toSimpleGraph.Adj (vs.idxOf u.1) (vs.idxOf v.1) ↔
      G.toSimpleGraph.Adj u.1 v.1
    rw [Graph.toSimpleGraph_adj]
    dsimp only [relabelGraph]
    simp only [mem_relabelEdges, hu, hv, true_and, hgu, hgv]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact h.symm
    · intro h
      refine ⟨fun heq => h.ne (by rw [← hgu, ← hgv, heq]), Or.inl h⟩

/-! ### The kernelization map `tpeKernel` -/

/-- Acceptance test checking whether the reduced graph fits in the `276k² + 58k` vertex bound. -/
@[expose] def tpeAccept (x : TPEInstance) : Bool :=
  let vs := reduceVerts x.graph x.k
  let k_cap := min x.graph.distinctVertices.length x.k
  decide (vs.length ≤ 276 * k_cap * k_cap + 58 * k_cap)

/-- **The `O(k²)`-vertex kernelization algorithm** for Trivially Perfect Editing, Deletion, and
Completion: exhaustively applies Rules 1–5 (`reduceVerts`), checks the `276k² + 58k` bound, and
relabels surviving vertices to `0, …, m - 1` (mapping oversized instances to `tpeNoInstance`). -/
@[expose] def tpeKernel (x : TPEInstance) : TPEInstance :=
  if tpeAccept x then
    ⟨relabelGraph x.graph (reduceVerts x.graph x.k), x.k⟩
  else
    tpeNoInstance

private theorem tpeAccept_of_editing {x : TPEInstance} (hx : x ∈ TriviallyPerfectEditing) :
    tpeAccept x = true := by
  have hlem := lem_rulespoly x.graph x.k
  have hred_yes : HasKEditing (inducedVerts x.graph (reduceVerts x.graph x.k)) x.k :=
    hlem.1.mp hx
  have hcard := @reduced_vertex_bound _ (fintypeMemList (reduceVerts x.graph x.k)) _
    (inducedVerts x.graph (reduceVerts x.graph x.k)) x.k
    hlem.2.2.2.1 hlem.2.2.2.2.1 hlem.2.2.2.2.2.1
    hlem.2.2.2.2.2.2.1 hlem.2.2.2.2.2.2.2 hred_yes
  have hlen_eq : @Fintype.card {v : ℕ // v ∈ reduceVerts x.graph x.k}
      (fintypeMemList (reduceVerts x.graph x.k)) = (reduceVerts x.graph x.k).length :=
    card_subtype_mem_list (reduceVerts_nodup x.graph x.k)
  rw [hlen_eq] at hcard
  have hsub_le : (reduceVerts x.graph x.k).length ≤ x.graph.distinctVertices.length :=
    (reduceVerts_sublist x.graph x.k).length_le
  simp only [tpeAccept, decide_eq_true_eq]
  set n := x.graph.distinctVertices.length
  by_cases hnk : n ≤ x.k
  · rw [min_eq_left hnk]
    nlinarith
  · rw [min_eq_right (le_of_not_ge hnk)]
    nlinarith

theorem tpeKernel_mem_iff_editing (x : TPEInstance) :
    tpeKernel x ∈ TriviallyPerfectEditing ↔ x ∈ TriviallyPerfectEditing := by
  unfold tpeKernel
  cases h : tpeAccept x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact iff_of_false tpeNoInstance_notMem_editing fun hx => by
      rw [tpeAccept_of_editing hx] at h
      exact Bool.noConfusion h
  · simp only [↓reduceIte, TriviallyPerfectEditing, Set.mem_ofPred_eq]
    have hiso := hasKProblems_iff_of_iso (isoRelabelGraph x.graph (reduceVerts_nodup x.graph x.k))
      x.k
    exact hiso.1.symm.trans (lem_rulespoly x.graph x.k).1.symm

theorem tpeKernel_mem_iff_deletion (x : TPEInstance) :
    tpeKernel x ∈ TriviallyPerfectDeletion ↔ x ∈ TriviallyPerfectDeletion := by
  unfold tpeKernel
  cases h : tpeAccept x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact iff_of_false tpeNoInstance_notMem_deletion fun ⟨F, hF⟩ => by
      rw [tpeAccept_of_editing ⟨F, hF.1⟩] at h
      exact Bool.noConfusion h
  · simp only [↓reduceIte, TriviallyPerfectDeletion, Set.mem_ofPred_eq]
    have hiso := hasKProblems_iff_of_iso (isoRelabelGraph x.graph (reduceVerts_nodup x.graph x.k))
      x.k
    exact hiso.2.1.symm.trans (lem_rulespoly x.graph x.k).2.1.symm

theorem tpeKernel_mem_iff_completion (x : TPEInstance) :
    tpeKernel x ∈ TriviallyPerfectCompletion ↔ x ∈ TriviallyPerfectCompletion := by
  unfold tpeKernel
  cases h : tpeAccept x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact iff_of_false tpeNoInstance_notMem_completion fun ⟨F, hF⟩ => by
      rw [tpeAccept_of_editing ⟨F, hF.1⟩] at h
      exact Bool.noConfusion h
  · simp only [↓reduceIte, TriviallyPerfectCompletion, Set.mem_ofPred_eq]
    have hiso := hasKProblems_iff_of_iso (isoRelabelGraph x.graph (reduceVerts_nodup x.graph x.k))
      x.k
    exact hiso.2.2.symm.trans (lem_rulespoly x.graph x.k).2.2.1.symm

/-! ### Vertex-count and encoded-length bounds -/

private theorem length_reduceVerts_le_of_accept {x : TPEInstance} (h : tpeAccept x = true) :
    (reduceVerts x.graph x.k).length ≤ 276 * x.k ^ 2 + 58 * x.k := by
  simp only [tpeAccept, decide_eq_true_eq] at h
  set m := min x.graph.distinctVertices.length x.k
  have hle : m ≤ x.k := min_le_right _ _
  have hm : 276 * m * m ≤ 276 * x.k ^ 2 := by
    rw [Nat.mul_assoc, sq]
    exact Nat.mul_le_mul_left 276 (Nat.mul_le_mul hle hle)
  omega

/-- Explicit quadratic vertex bound: `tpeKernel x` has at most `max (276k² + 58k) 4` vertices. -/
theorem length_tpeKernel_vertices_le (x : TPEInstance) :
    (tpeKernel x).graph.vertices.length ≤ max (276 * x.k ^ 2 + 58 * x.k) 4 := by
  unfold tpeKernel
  by_cases h : tpeAccept x = true
  · simp only [h, ↓reduceIte, relabelGraph, List.length_range]
    exact (length_reduceVerts_le_of_accept h).trans (le_max_left _ _)
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_eq_true, ↓reduceIte, tpeNoInstance, List.length_cons,
      List.length_nil]
    exact le_max_right _ _

/-- For every `k ≥ 1`, `tpeKernel x` has at most `276k² + 58k` vertices. -/
theorem length_tpeKernel_vertices_le_of_pos {x : TPEInstance} (hk : 1 ≤ x.k) :
    (tpeKernel x).graph.vertices.length ≤ 276 * x.k ^ 2 + 58 * x.k := by
  have h := length_tpeKernel_vertices_le x
  have h4 : 4 ≤ 276 * x.k ^ 2 + 58 * x.k := by nlinarith
  exact h.trans (max_le le_rfl h4)

private theorem length_relabelEdges_le (G : Cslib.Complexity.Graph) (vs : List ℕ) :
    (relabelEdges G vs).length ≤ vs.length * vs.length := by
  rw [relabelEdges, List.length_flatMap]
  refine (List.sum_le_length_nsmul _ vs.length fun n hn => ?_).trans ?_
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hn
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (List.length_range).le
  · simp

private theorem tpe_size_arith {k K : ℕ} (hK : K ≤ 276 * k ^ 2 + 58 * k) :
    2 * (2 * (K * (2 * K + 1)) + 1 + K * K * (2 * (2 * K + 1 + K) + 1)) + 1 + k ≤
      10 ^ 9 * (k + 1) ^ 6 := by
  have hK1 : K ≤ 334 * (k + 1) ^ 2 := by nlinarith
  have h1 : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
  have h2 : K * K ≤ (334 * (k + 1) ^ 2) * (334 * (k + 1) ^ 2) := Nat.mul_le_mul hK1 hK1
  have h3 : K * K * K ≤ ((334 * (k + 1) ^ 2) * (334 * (k + 1) ^ 2)) * (334 * (k + 1) ^ 2) :=
    Nat.mul_le_mul h2 hK1
  have h4 : (k + 1) ^ 2 ≤ (k + 1) ^ 4 := by
    have : (k + 1) ^ 4 = (k + 1) ^ 2 * (k + 1) ^ 2 := by ring
    nlinarith
  have h5 : (k + 1) ^ 4 ≤ (k + 1) ^ 6 := by
    have : (k + 1) ^ 6 = (k + 1) ^ 4 * (k + 1) ^ 2 := by ring
    nlinarith
  have h6 : ((334 * (k + 1) ^ 2) * (334 * (k + 1) ^ 2)) * (334 * (k + 1) ^ 2) =
      334 ^ 3 * (k + 1) ^ 6 := by ring
  have h7 : (334 * (k + 1) ^ 2) * (334 * (k + 1) ^ 2) = 334 ^ 2 * (k + 1) ^ 4 := by ring
  nlinarith

/-- The encoded kernel instance has bit-length at most `10 ^ 9 * (x.k + 1) ^ 6`. -/
theorem length_encode_tpeKernel_le (x : TPEInstance) :
    (encTPEInstance (tpeKernel x)).length ≤ 10 ^ 9 * (x.k + 1) ^ 6 := by
  unfold tpeKernel
  split_ifs with h
  · set vs := reduceVerts x.graph x.k
    set K := 276 * x.k ^ 2 + 58 * x.k
    have hV : vs.length ≤ K := length_reduceVerts_le_of_accept h
    have hE : (relabelEdges x.graph vs).length ≤ K * K :=
      (length_relabelEdges_le x.graph vs).trans (Nat.mul_le_mul hV hV)
    have hvert : (encList encNat (List.range vs.length)).length ≤ K * (2 * K + 1) := by
      refine (length_encList_le encNat _ (b := K) fun i hi => ?_).trans ?_
      · exact (length_encNat_le_self i).trans ((List.mem_range.1 hi).le.trans hV)
      · rw [List.length_range]
        exact Nat.mul_le_mul_right _ hV
    have hedge : (encList (encPair encNat encNat) (relabelEdges x.graph vs)).length ≤
        K * K * (2 * (2 * K + 1 + K) + 1) := by
      refine (length_encList_le _ _ (b := 2 * K + 1 + K) fun e he => ?_).trans ?_
      · obtain ⟨i, j⟩ := e
        obtain ⟨hi, hj, -⟩ := mem_relabelEdges.1 he
        have := length_encNat_le_self i
        have := length_encNat_le_self j
        rw [length_encPair]
        dsimp only
        omega
      · exact Nat.mul_le_mul_right _ hE
    have hklen := length_encNat_le_self x.k
    rw [encTPEInstance_apply, length_encPair]
    dsimp only [relabelGraph]
    rw [encGraph_apply, length_encPair]
    dsimp only
    exact le_trans (by omega) (tpe_size_arith (k := x.k) (K := K) le_rfl)
  · have hno : (encTPEInstance tpeNoInstance).length ≤ 300 := by
      rw [encTPEInstance_apply, length_encPair, encGraph_apply, length_encPair]
      dsimp only [tpeNoInstance]
      have hv : (encList encNat [0, 1, 2, 3]).length ≤ 4 * (2 * 3 + 1) := by
        refine (length_encList_le encNat _ (b := 3) fun i hi => ?_).trans (by simp)
        have h3 : i ≤ 3 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          omega
        exact (length_encNat_le_self i).trans h3
      have he : (encList (encPair encNat encNat) [(0, 1), (1, 2), (2, 3)]).length ≤
          3 * (2 * 10 + 1) := by
        refine (length_encList_le _ _ (b := 10) fun e he => ?_).trans (by simp)
        obtain ⟨i, j⟩ := e
        have hij : i ≤ 3 ∧ j ≤ 3 := by
          simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
          omega
        have hi := length_encNat_le_self i
        have hj := length_encNat_le_self j
        rw [length_encPair]; dsimp only; omega
      have hk0 := length_encNat_le_self 0
      omega
    have hpow : 1 ≤ (x.k + 1) ^ 6 := Nat.one_le_pow 6 (x.k + 1) (Nat.succ_pos _)
    omega

/-! ### Polynomial-time computability of `tpeKernel` -/

private theorem computableInPolyTime_tpeToPair :
    ComputableInPolyTime (fun x : TPEInstance => (x.graph, x.k))
      encTPEInstance (encPair encGraph encNat) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_tpeMk :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => TPEInstance.mk p.1 p.2)
      (encPair encGraph encNat) encTPEInstance :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_relabelEdges :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => relabelEdges p.1 p.2)
      (encPair encGraph (encList encNat)) (encList (encPair encNat encNat)) := by
  unfold relabelEdges
  let encIn := encPair encGraph (encList encNat)
  have hlen : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => p.2.length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (ComputableInPolyTime.snd _ _)
  have hrng : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ => List.range p.2.length)
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp hlen
  let encQ := encPair (encPair encGraph (encList encNat)) encUnary
  have hinner : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        ((List.range q.1.2.length).filter fun j =>
          q.1.1.adjBool (q.1.2.getD q.2 0) (q.1.2.getD j 0)).map fun j => (q.2, j))
      encQ (encList (encPair encNat encNat)) := by
    have hq1 : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.1)
        encQ encIn := ComputableInPolyTime.fst _ _
    have hq2 : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.2)
        encQ encUnary := ComputableInPolyTime.snd _ _
    have hqrng : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => List.range q.1.2.length)
        encQ (encList encUnary) := hrng.comp hq1
    have htest : ComputableInPolyTime
        (fun r : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ =>
          r.1.1.1.adjBool (r.1.1.2.getD r.1.2 0) (r.1.1.2.getD r.2 0))
        (encPair encQ encUnary) encBool := by
      have hrG : ComputableInPolyTime
          (fun r : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => r.1.1.1)
          (encPair encQ encUnary) encGraph :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hrvs : ComputableInPolyTime
          (fun r : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => r.1.1.2)
          (encPair encQ encUnary) (encList encNat) :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hri : ComputableInPolyTime
          (fun r : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => r.1.2)
          (encPair encQ encUnary) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hrj : ComputableInPolyTime
          (fun r : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => r.2)
          (encPair encQ encUnary) encUnary := ComputableInPolyTime.snd _ _
      exact Graph.computableInPolyTime_adjBool.comp
        ((hrG.prod (ComputableInPolyTime.listGetDWithInput hrvs hri 0)).prod
          (ComputableInPolyTime.listGetDWithInput hrvs hrj 0))
    have hfilt : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
          (List.range q.1.2.length).filter fun j =>
            q.1.1.adjBool (q.1.2.getD q.2 0) (q.1.2.getD j 0))
        encQ (encList encUnary) :=
      ComputableInPolyTime.filterWith
        (encP := encQ) (encA := encUnary)
        (par := fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q)
        (list := fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => List.range q.1.2.length)
        htest ComputableInPolyTime.id' hqrng
    have hpair : ComputableInPolyTime (fun r : ℕ × ℕ => r)
        (encPair encUnary encUnary) (encPair encNat encNat) :=
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.mapWith
      (encP := encUnary) (encA := encUnary)
      (par := fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.2)
      (list := fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        (List.range q.1.2.length).filter fun j =>
          q.1.1.adjBool (q.1.2.getD q.2 0) (q.1.2.getD j 0))
      hpair hq2 hfilt
  exact ComputableInPolyTime.flatMapWith
    (encP := encIn) (encA := encUnary)
    (par := fun p : Cslib.Complexity.Graph × List ℕ => p)
    (list := fun p : Cslib.Complexity.Graph × List ℕ => List.range p.2.length)
    hinner ComputableInPolyTime.id' hrng

private theorem computableInPolyTime_relabelGraph :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => relabelGraph p.1 p.2)
      (encPair encGraph (encList encNat)) encGraph := by
  have hlen : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => p.2.length)
      (encPair encGraph (encList encNat)) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (ComputableInPolyTime.snd _ _)
  have hV : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => List.range p.2.length)
      (encPair encGraph (encList encNat)) (encList encNat) := by
    simpa only [Function.comp_def, List.map_id'] using
      (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
        (ComputableInPolyTime.range.comp hlen)
  exact encGraph_mk_polyTime hV computableInPolyTime_relabelEdges

private def tpeAcceptAux (lenVs k_cap : ℕ) : Bool :=
  decide (lenVs ≤ 276 * k_cap * k_cap + 58 * k_cap)

private theorem computableInPolyTime_tpeAcceptAux :
    ComputableInPolyTime (fun p : ℕ × ℕ => tpeAcceptAux p.1 p.2)
      (encPair encUnary encUnary) encBool := by
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.fst _ _
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hrhs : ComputableInPolyTime (fun p : ℕ × ℕ => 276 * p.2 * p.2 + 58 * p.2)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 276) h2) h2)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 58) h2)
  exact ComputableInPolyTime.unary_le' h1 hrhs

private theorem computableInPolyTime_tpeAcceptPair :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => tpeAccept ⟨p.1, p.2⟩)
      (encPair encGraph encNat) encBool := by
  let encIn := encPair encGraph encNat
  have hG : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1)
      encIn encGraph := ComputableInPolyTime.fst _ _
  have hk : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2)
      encIn encNat := ComputableInPolyTime.snd _ _
  have hlen_vs := (ComputableInPolyTime.length_list encNat).comp lem_rulespoly_polyTime
  have hlen_d : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices.length) encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hcap : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => min p.1.distinctVertices.length p.2) encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' hlen_d hk
  have heq : ((fun q : ℕ × ℕ => tpeAcceptAux q.1 q.2) ∘
      fun p : Cslib.Complexity.Graph × ℕ =>
        ((List.length ∘ fun p : Cslib.Complexity.Graph × ℕ => reduceVerts p.1 p.2) p,
         min p.1.distinctVertices.length p.2)) =
      (fun p : Cslib.Complexity.Graph × ℕ => tpeAccept ⟨p.1, p.2⟩) := by
    funext p
    rw [Function.comp_apply, Function.comp_apply]
    rfl
  exact Eq.mp (congrArg (fun f => ComputableInPolyTime f encIn encBool) heq)
    (computableInPolyTime_tpeAcceptAux.comp (hlen_vs.prod hcap))

private theorem computableInPolyTime_tpeAccept :
    ComputableInPolyTime tpeAccept encTPEInstance encBool := by
  have heq : ((fun p : Cslib.Complexity.Graph × ℕ => tpeAccept ⟨p.1, p.2⟩) ∘
      fun x : TPEInstance => (x.graph, x.k)) = tpeAccept := by
    funext ⟨G, k⟩
    rw [Function.comp_apply]
  exact Eq.mp (congrArg (fun f => ComputableInPolyTime f encTPEInstance encBool) heq)
    (computableInPolyTime_tpeAcceptPair.comp computableInPolyTime_tpeToPair)

private def tpeKernelAux (b : Bool) (G : Cslib.Complexity.Graph) (k : ℕ) : TPEInstance :=
  if b then ⟨G, k⟩ else tpeNoInstance

private theorem computableInPolyTime_tpeKernelAux :
    ComputableInPolyTime (fun p : Bool × (Cslib.Complexity.Graph × ℕ) =>
      tpeKernelAux p.1 p.2.1 p.2.2)
      (encPair encBool (encPair encGraph encNat)) encTPEInstance := by
  let encIn := encPair encBool (encPair encGraph encNat)
  have hb : ComputableInPolyTime (fun p : Bool × (Cslib.Complexity.Graph × ℕ) => p.1)
      encIn encBool := ComputableInPolyTime.fst _ _
  have hgk : ComputableInPolyTime (fun p : Bool × (Cslib.Complexity.Graph × ℕ) => p.2)
      encIn (encPair encGraph encNat) := ComputableInPolyTime.snd _ _
  have hyes : ComputableInPolyTime
      (fun p : Bool × (Cslib.Complexity.Graph × ℕ) => TPEInstance.mk p.2.1 p.2.2)
      encIn encTPEInstance := computableInPolyTime_tpeMk.comp hgk
  exact hb.ite hyes (ComputableInPolyTime.const tpeNoInstance)

private theorem computableInPolyTime_tpeKernelPair :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => tpeKernel ⟨p.1, p.2⟩)
      (encPair encGraph encNat) encTPEInstance := by
  let encIn := encPair encGraph encNat
  have hG : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1)
      encIn encGraph := ComputableInPolyTime.fst _ _
  have hk : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2)
      encIn encNat := ComputableInPolyTime.snd _ _
  have hrel := computableInPolyTime_relabelGraph.comp (hG.prod lem_rulespoly_polyTime)
  have heq : ((fun q : Bool × (Cslib.Complexity.Graph × ℕ) => tpeKernelAux q.1 q.2.1 q.2.2) ∘
      fun p : Cslib.Complexity.Graph × ℕ =>
        (tpeAccept ⟨p.1, p.2⟩,
          (((fun r : Cslib.Complexity.Graph × List ℕ => relabelGraph r.1 r.2) ∘
            fun p : Cslib.Complexity.Graph × ℕ => (p.1, reduceVerts p.1 p.2)) p, p.2))) =
      (fun p : Cslib.Complexity.Graph × ℕ => tpeKernel ⟨p.1, p.2⟩) := by
    funext p
    rw [Function.comp_apply, Function.comp_apply]
    rfl
  exact Eq.mp (congrArg (fun f => ComputableInPolyTime f encIn encTPEInstance) heq)
    (computableInPolyTime_tpeKernelAux.comp
      (computableInPolyTime_tpeAcceptPair.prod (hrel.prod hk)))

/-- `tpeKernel` is computable in polynomial time. -/
theorem computableInPolyTime_tpeKernel :
    ComputableInPolyTime tpeKernel encTPEInstance encTPEInstance := by
  have heq : ((fun p : Cslib.Complexity.Graph × ℕ => tpeKernel ⟨p.1, p.2⟩) ∘
      fun x : TPEInstance => (x.graph, x.k)) = tpeKernel := by
    funext ⟨G, k⟩
    rw [Function.comp_apply]
  exact Eq.mp (congrArg (fun f => ComputableInPolyTime f encTPEInstance encTPEInstance) heq)
    (computableInPolyTime_tpeKernelPair.comp computableInPolyTime_tpeToPair)

private theorem tpeKernel_param_le (x : TPEInstance) :
    (tpeKernel x).k ≤ 10 ^ 9 * (x.k + 1) ^ 6 := by
  have hk_le : (tpeKernel x).k ≤ x.k := by
    unfold tpeKernel; split_ifs <;> simp [tpeNoInstance]
  have h1 : x.k + 1 ≤ (x.k + 1) ^ 6 := Nat.le_self_pow (by omega) _
  omega

/-! ### Main kernelization theorems (Theorems 2 and 3, plus Completion) -/

/-- **Theorem 2 (kernelization certificate)** (`thm:result`): `tpeKernel` is a polynomial-time
kernelization of **Trivially Perfect Editing** with encoded-length bound `10 ^ 9 * (k + 1) ^ 6`
(and at most `276k² + 58k` vertices for `k ≥ 1`, `4` for `k = 0`). -/
theorem isKernelization_tpeKernel :
    IsKernelization encTPEInstance (fun x => x.k) TriviallyPerfectEditing tpeKernel
      fun k => 10 ^ 9 * (k + 1) ^ 6 where
  polyTime := computableInPolyTime_tpeKernel
  mem_iff := tpeKernel_mem_iff_editing
  length_le := length_encode_tpeKernel_le
  parameter_le := tpeKernel_param_le

/-- **Theorem 2** (`thm:result`): **Trivially Perfect Editing** admits a polynomial kernel with
`O(k²)` vertices (explicitly at most `276k² + 58k` vertices for `k ≥ 1`, and at most
`max (276k² + 58k) 4` for all `k`). -/
theorem thm_result :
    HasPolyKernel encTPEInstance (fun x => x.k) TriviallyPerfectEditing ∧
    ∀ x : TPEInstance, (tpeKernel x).graph.vertices.length ≤ max (276 * x.k ^ 2 + 58 * x.k) 4 :=
  ⟨⟨tpeKernel, fun k => 10 ^ 9 * (k + 1) ^ 6,
      Cslib.polynomiallyBounded_iff_le.2 ⟨10 ^ 9, 6, fun _ => le_rfl⟩,
      isKernelization_tpeKernel⟩,
    length_tpeKernel_vertices_le⟩

/-- **Theorem 3 (kernelization certificate)** (`thm:resultTPD`): `tpeKernel` is a polynomial-time
kernelization of **Trivially Perfect Deletion** with the same `O(k²)`-vertex and polynomial
encoded-length bounds. -/
theorem isKernelization_tpdKernel :
    IsKernelization encTPEInstance (fun x => x.k) TriviallyPerfectDeletion tpeKernel
      fun k => 10 ^ 9 * (k + 1) ^ 6 where
  polyTime := computableInPolyTime_tpeKernel
  mem_iff := tpeKernel_mem_iff_deletion
  length_le := length_encode_tpeKernel_le
  parameter_le := tpeKernel_param_le

/-- **Theorem 3** (`thm:resultTPD`): **Trivially Perfect Deletion** admits a polynomial kernel
with `O(k²)` vertices (explicitly at most `276k² + 58k` vertices for `k ≥ 1`, and at most
`max (276k² + 58k) 4` for all `k`). -/
theorem thm_resultTPD :
    HasPolyKernel encTPEInstance (fun x => x.k) TriviallyPerfectDeletion ∧
    ∀ x : TPEInstance, (tpeKernel x).graph.vertices.length ≤ max (276 * x.k ^ 2 + 58 * x.k) 4 :=
  ⟨⟨tpeKernel, fun k => 10 ^ 9 * (k + 1) ^ 6,
      Cslib.polynomiallyBounded_iff_le.2 ⟨10 ^ 9, 6, fun _ => le_rfl⟩,
      isKernelization_tpdKernel⟩,
    length_tpeKernel_vertices_le⟩

/-- **Completion corollary (kernelization certificate)**: `tpeKernel` is also a polynomial-time
kernelization of **Trivially Perfect Completion** with the same `O(k²)`-vertex bound (Section 5). -/
theorem isKernelization_tpcKernel :
    IsKernelization encTPEInstance (fun x => x.k) TriviallyPerfectCompletion tpeKernel
      fun k => 10 ^ 9 * (k + 1) ^ 6 where
  polyTime := computableInPolyTime_tpeKernel
  mem_iff := tpeKernel_mem_iff_completion
  length_le := length_encode_tpeKernel_le
  parameter_le := tpeKernel_param_le

/-- **Completion corollary** (Section 5): **Trivially Perfect Completion** admits a polynomial
kernel with `O(k²)` vertices. -/
theorem thm_resultTPC :
    HasPolyKernel encTPEInstance (fun x => x.k) TriviallyPerfectCompletion ∧
    ∀ x : TPEInstance, (tpeKernel x).graph.vertices.length ≤ max (276 * x.k ^ 2 + 58 * x.k) 4 :=
  ⟨⟨tpeKernel, fun k => 10 ^ 9 * (k + 1) ^ 6,
      Cslib.polynomiallyBounded_iff_le.2 ⟨10 ^ 9, 6, fun _ => le_rfl⟩,
      isKernelization_tpcKernel⟩,
    length_tpeKernel_vertices_le⟩

end Papers.arxiv_2306_16899

end
