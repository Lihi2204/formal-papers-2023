module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Andrés López Martínez, Frits
   Spieksma, "Finding Diverse Minimum s-t Cuts", arXiv:2303.07290,
   https://arxiv.org/abs/2303.07290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07290.HardnessDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# Section 5.1 (Part 1): NP-Hardness of `MatchedMinCVCB` (Corollary 5.1)

Self-contained polynomial-time reduction under standard Lean axioms establishing **Corollary 5.1**
(`corollary_5_1_matchedMinCVCB_npHard`, `minCVCB_npHard`): direct reduction from
`Cslib.Complexity.Clique` to `MatchedMinCVCB` (and `MinCVCB`) using `M = |E| + 1` cycle-locked
matched vertex blocks and incidence-coupled matched edge pairs.

## Main results

* `polyTimeReducible_clique_matchedMinCVCB`, `corollary_5_1_matchedMinCVCB_npHard`,
  `minCVCB_npHard`.
* `cliqueToMatchedMinCVCB_diag`: every instance produced by `cliqueToMatchedMinCVCB` has canonical
  vertex lists `List.range N` and an explicit diagonal matching `(p, p)` for all `p < N`.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Helper: `List.range` produces binary-encoded naturals from a unary length in polynomial time. -/
theorem computableInPolyTime_rangeNat :
    ComputableInPolyTime List.range encUnary (encList encNat) := by
  have h : ComputableInPolyTime (fun n : ℕ => (List.range n).map fun z => z)
      encUnary (encList encNat) :=
    mapWithInput (encA := encUnary) (encB := encNat) (by fun_prop)
      (unary_to_binary.comp (snd encUnary encUnary))
  simpa only [List.map_id'] using h

private theorem getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD, hi]

/-! ### Part 1: Corollary 5.1 (`Clique ≤_p MatchedMinCVCB`) -/

/-- Fixed YES instance of `MatchedMinCVCB` (`2` isolated matching pairs, `k = 1, l = 1`). -/
private def yesMatchedCVCB : MinCVCBInstance :=
  ⟨⟨[0, 1], [0, 1], [(0, 0), (1, 1)]⟩, 1, 1⟩

/-- Fixed NO instance of `MatchedMinCVCB` (`K_{2, 2}`, `k = 1, l = 1`). -/
private def noMatchedCVCB : MinCVCBInstance :=
  ⟨⟨[0, 1], [0, 1], [(0, 0), (0, 1), (1, 0), (1, 1)]⟩, 1, 1⟩

private theorem yesMatchedCVCB_mem : yesMatchedCVCB ∈ MatchedMinCVCB := by
  have hm : yesMatchedCVCB.graph.HasPerfectMatching :=
    ⟨Equiv.refl _, fun ⟨v, hv⟩ => by
      simp only [yesMatchedCVCB, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self⟩
  refine ⟨hm, by decide, by decide, {0}, {1}, ?_, by decide, by decide⟩
  rw [BipartiteGraph.isMinVertexCover_iff_of_matching hm]
  refine ⟨⟨by decide, by decide, fun a _ b _ he => ?_⟩, by decide⟩
  simp only [yesMatchedCVCB, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private theorem noMatchedCVCB_not_mem : noMatchedCVCB ∉ MatchedMinCVCB := by
  rintro ⟨hm, _, _, CA, CB, hmin, hk, hl⟩
  obtain ⟨hcov, hcard⟩ := (BipartiteGraph.isMinVertexCover_iff_of_matching hm).mp hmin
  have hcard2 : CA.card + CB.card = 2 := by
    have hL : noMatchedCVCB.graph.leftVerts.toFinset.card = 2 := by decide
    omega
  have hk1 : noMatchedCVCB.k = 1 := rfl
  have hl1 : noMatchedCVCB.l = 1 := rfl
  have hCA1 : CA.card = 1 := by omega
  have hCB1 : CB.card = 1 := by omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hCA1
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hCB1
  have ha_mem : a ∈ ({0, 1} : Finset ℕ) := by
    have := hcov.1 (ha ▸ Finset.mem_singleton_self a); simpa [noMatchedCVCB] using this
  have hb_mem : b ∈ ({0, 1} : Finset ℕ) := by
    have := hcov.2.1 (hb ▸ Finset.mem_singleton_self b); simpa [noMatchedCVCB] using this
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
  have hedge : ∀ u ∈ ([0, 1] : List ℕ), ∀ v ∈ ([0, 1] : List ℕ), u ∈ CA ∨ v ∈ CB :=
    fun u hu v hv => hcov.2.2 u hu v hv (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [noMatchedCVCB])
  rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
  · have := hedge 1 (by simp) 1 (by simp); simp [ha, hb] at this
  · have := hedge 1 (by simp) 0 (by simp); simp [ha, hb] at this
  · have := hedge 0 (by simp) 1 (by simp); simp [ha, hb] at this
  · have := hedge 0 (by simp) 0 (by simp); simp [ha, hb] at this

/-- Indexed undirected edges `(i, j)` with `i < j < n` of a `Cslib.Complexity.Graph`. -/
private def graphIdxEdges (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun j =>
      decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0)).map fun j => (i, j)

/-- Exact count `r.choose 2` computed in unary via ordered pairs `(i, j)` with `i < j < r`. -/
private def choose2ListLen (r : ℕ) : ℕ :=
  ((List.range r).flatMap fun i => (List.range r).filter fun j => decide (i < j)).length

private theorem choose2ListLen_eq (r : ℕ) : choose2ListLen r = r.choose 2 := by
  unfold choose2ListLen
  rw [List.length_flatMap]
  induction r with
  | zero => simp
  | succ r ih =>
    have hlast : ((List.range (r + 1)).filter fun j => decide (r < j)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro j hj; rw [List.mem_range] at hj; simp; omega
    have hprev : ∀ i ∈ List.range r,
        ((List.range (r + 1)).filter fun j => decide (i < j)).length =
          ((List.range r).filter fun j => decide (i < j)).length + 1 := fun i hi => by
      rw [List.mem_range] at hi
      rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        decide_eq_true hi, List.filter_nil]
      simp
    have hmap : ((List.range r).map fun i =>
        ((List.range (r + 1)).filter fun j => decide (i < j)).length) =
        (List.range r).map fun i =>
          ((List.range r).filter fun j => decide (i < j)).length + 1 :=
      List.map_congr_left hprev
    have hsum_add : ∀ (l : List ℕ) (f : ℕ → ℕ),
        (l.map fun x => f x + 1).sum = (l.map f).sum + l.length := by
      intro l f; induction l with
      | nil => simp
      | cons x xs ihx => simp [ihx]; omega
    conv_lhs => arg 1; arg 2; rw [List.range_succ]
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      hlast, add_zero, hmap, hsum_add, List.length_range, ih,
      Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private theorem mem_graphIdxEdges {G : Graph} {i j : ℕ} :
    (i, j) ∈ graphIdxEdges G ↔
      ∃ (hi : i < G.distinctVertices.length) (hj : j < G.distinctVertices.length),
        i < j ∧ G.toSimpleGraph.Adj G.distinctVertices[i] G.distinctVertices[j] := by
  simp only [graphIdxEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab, hadj⟩, rfl, rfl⟩
    rw [getD_of_lt _ _ ha, getD_of_lt _ _ hb] at hadj
    exact ⟨ha, hb, hab, hadj⟩
  · rintro ⟨hi, hj, hij, hadj⟩
    refine ⟨i, hi, j, ⟨hj, hij, ?_⟩, rfl, rfl⟩
    rwa [getD_of_lt _ _ hi, getD_of_lt _ _ hj]

private theorem nodup_graphIdxEdges (G : Graph) : (graphIdxEdges G).Nodup := by
  unfold graphIdxEdges
  refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
  · refine (List.nodup_range.filter _).map fun a b h => (Prod.mk.inj h).2
  · refine List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij p hp1 hp2 => ?_
    simp only [List.mem_map] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, h⟩ := hp2
    exact hij (Prod.mk.inj h).1.symm

/-- Build the cycle-locked matched bipartite graph of Corollary 5.1 for `2 ≤ r < n` and
`r.choose 2 ≤ |E|`. -/
private def buildCliqueCVCB (n r rCh2 : ℕ) (E : List (ℕ × ℕ)) : MinCVCBInstance :=
  let mE := E.length
  let M := mE + 1
  let N := n * M + mE
  let verts := List.range N
  let cycleEdges := (List.range n).flatMap fun i =>
    (List.range M).flatMap fun q =>
      [(i * M + q, i * M + q), (i * M + (if q + 1 < M then q + 1 else 0), i * M + q)]
  let incEdges := E.zipIdx.flatMap fun p =>
    [(n * M + p.2, n * M + p.2), (p.1.1 * M, n * M + p.2), (p.1.2 * M, n * M + p.2)]
  let k := r * M + rCh2
  ⟨⟨verts, verts, cycleEdges ++ incEdges⟩, k, N - k⟩

/-- Polynomial-time many-one reduction from `Clique` to `MatchedMinCVCB` (Corollary 5.1). -/
def cliqueToMatchedMinCVCB (x : CliqueInstance) : MinCVCBInstance :=
  let V := x.graph.distinctVertices
  let n := V.length
  let rCap := Cslib.BitString.boundedBinaryValue n (encNat x.m).reverse
  if decide (rCap = x.m) then
    if rCap == 0 then yesMatchedCVCB
    else if rCap == 1 then
      if decide (0 < n) then yesMatchedCVCB else noMatchedCVCB
    else
      let E := graphIdxEdges x.graph
      let mE := E.length
      let rCh2 := choose2ListLen rCap
      if rCap == n then
        if mE == rCh2 then yesMatchedCVCB else noMatchedCVCB
      else if decide (mE < rCh2) then noMatchedCVCB
      else buildCliqueCVCB n rCap rCh2 E
  else noMatchedCVCB

private theorem clique_mem_iff_idx (G : Graph) (r : ℕ) :
    (⟨G, r⟩ : CliqueInstance) ∈ Clique ↔
      ∃ S : Finset (Fin G.distinctVertices.length), S.card = r ∧
        ∀ i ∈ S, ∀ j ∈ S, i < j → (i.1, j.1) ∈ graphIdxEdges G := by
  rw [mem_Clique_iff_mk]
  let e := G.vertexEquiv
  constructor
  · rintro ⟨T, hTV, hcl, hcard⟩
    let S : Finset (Fin G.distinctVertices.length) :=
      Finset.univ.filter fun i => (e i : ℕ) ∈ T
    have hScard : S.card = r := by
      rw [← hcard]
      refine Finset.card_bij (fun i _ => (e i : ℕ))
        (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun i₁ _ i₂ _ h => e.injective (Subtype.ext h)) fun v hv => ?_
      refine ⟨e.symm ⟨v, hTV v hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa using hv
      · simp
    refine ⟨S, hScard, fun i hi j hj hij => ?_⟩
    rw [mem_graphIdxEdges]
    have hmi : (e i : ℕ) ∈ T := (Finset.mem_filter.mp hi).2
    have hmj : (e j : ℕ) ∈ T := (Finset.mem_filter.mp hj).2
    have hne : (e i : ℕ) ≠ (e j : ℕ) := fun h => hij.ne (e.injective (Subtype.ext h))
    have hadj := hcl hmi hmj hne
    have hei : (e i : ℕ) = G.distinctVertices[i.1]'i.2 := by
      rw [Graph.vertexEquiv_apply, getD_of_lt _ _ i.2]
    have hej : (e j : ℕ) = G.distinctVertices[j.1]'j.2 := by
      rw [Graph.vertexEquiv_apply, getD_of_lt _ _ j.2]
    rw [hei, hej] at hadj
    exact ⟨i.2, j.2, hij, hadj⟩
  · rintro ⟨S, hScard, hadj⟩
    let T : Finset ℕ := S.image fun i => (e i : ℕ)
    have hTcard : T.card = r := by
      rw [Finset.card_image_of_injective _ fun i j h => e.injective (Subtype.ext h), hScard]
    refine ⟨T, fun v hv => ?_, fun u hu v hv huv => ?_, hTcard⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact (e i).2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      have hne : i ≠ j := fun h => huv (congrArg (fun k => (e k : ℕ)) h)
      have hei : (e i : ℕ) = G.distinctVertices[i.1]'i.2 := by
        rw [Graph.vertexEquiv_apply, getD_of_lt _ _ i.2]
      have hej : (e j : ℕ) = G.distinctVertices[j.1]'j.2 := by
        rw [Graph.vertexEquiv_apply, getD_of_lt _ _ j.2]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨_, _, _, ha⟩ := mem_graphIdxEdges.mp (hadj i hi j hj hlt)
        rwa [hei, hej]
      · obtain ⟨_, _, _, ha⟩ := mem_graphIdxEdges.mp (hadj j hj i hi hgt)
        rw [hei, hej]
        exact ha.symm

private theorem buildCliqueCVCB_mem_iff {G : Graph} {r : ℕ}
    (hr2 : 2 ≤ r) (hrn : r < G.distinctVertices.length)
    (hE : r.choose 2 ≤ (graphIdxEdges G).length) :
    buildCliqueCVCB G.distinctVertices.length r (r.choose 2) (graphIdxEdges G) ∈ MatchedMinCVCB ↔
      (⟨G, r⟩ : CliqueInstance) ∈ Clique := by
  classical
  set n := G.distinctVertices.length
  set E := graphIdxEdges G
  set mE := E.length
  set M := mE + 1
  set N := n * M + mE
  set inst := buildCliqueCVCB n r (r.choose 2) E
  have hM_pos : 0 < M := Nat.succ_pos mE
  have hvert : inst.graph.leftVerts = List.range N ∧ inst.graph.rightVerts = List.range N :=
    ⟨rfl, rfl⟩
  have hmatch_edge : ∀ p < N, (p, p) ∈ inst.graph.edges := fun p hp => by
    simp only [inst, buildCliqueCVCB, List.mem_append]
    by_cases hlt : p < n * M
    · left
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨p / M, Nat.div_lt_of_lt_mul (by rwa [mul_comm]), p % M, Nat.mod_lt p hM_pos,
        Or.inl ?_⟩
      have := Nat.div_add_mod p M; rw [mul_comm] at this
      dsimp only [M, mE] at this ⊢
      exact Prod.ext (by omega) (by omega)
    · right
      have he : p - n * M < mE := by omega
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      have hpeq : n * (E.length + 1) + (p - n * M) = p := by
        dsimp only [M, mE] at hlt ⊢; omega
      refine ⟨(E[p - n * M]'he, p - n * M), ?_, Or.inl (Prod.ext hpeq.symm hpeq.symm)⟩
      have hget := List.getElem_zipIdx (l := E) (j := 0) (i := p - n * M)
        (h := by simpa [mE] using he)
      rw [Nat.zero_add] at hget
      rw [← hget]
      exact List.getElem_mem _
  have hm : inst.graph.HasPerfectMatching :=
    ⟨Equiv.refl _, fun a => hmatch_edge a.1 (List.mem_range.mp a.2)⟩
  have hk_pos : 0 < inst.k := by
    change 0 < r * M + r.choose 2
    have := Nat.mul_pos (by omega : 0 < r) hM_pos; omega
  have hl_pos : 0 < inst.l := by
    change 0 < N - (r * M + r.choose 2)
    have h1 : (r + 1) * M ≤ n * M := Nat.mul_le_mul_right M hrn
    have h2 : r * M + M = (r + 1) * M := by ring
    have hM_def : M = mE + 1 := rfl
    have hN_def : N = n * M + mE := rfl
    omega
  have hcard_L : inst.graph.leftVerts.toFinset.card = N := by
    rw [hvert.1, List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  have hcycle_edge : ∀ i < n, ∀ q < M,
      (i * M + (if q + 1 < M then q + 1 else 0), i * M + q) ∈ inst.graph.edges := by
    intro i hi q hq
    simp only [inst, buildCliqueCVCB, List.mem_append]
    left
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨i, hi, q, hq, Or.inr rfl⟩
  have hinc_edge : ∀ (idx : ℕ) (hidx : idx < mE),
      ((E[idx]'hidx).1 * M, n * M + idx) ∈ inst.graph.edges ∧
      ((E[idx]'hidx).2 * M, n * M + idx) ∈ inst.graph.edges := fun idx hidx => by
    have hmem_z : (E[idx]'hidx, idx) ∈ E.zipIdx := by
      have hget := List.getElem_zipIdx (l := E) (j := 0) (i := idx) (h := by simpa [mE] using hidx)
      rw [Nat.zero_add] at hget
      rw [← hget]
      exact List.getElem_mem _
    simp only [inst, buildCliqueCVCB, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false]
    exact ⟨Or.inr ⟨(E[idx]'hidx, idx), hmem_z, Or.inr (Or.inl rfl)⟩,
      Or.inr ⟨(E[idx]'hidx, idx), hmem_z, Or.inr (Or.inr rfl)⟩⟩
  rw [clique_mem_iff_idx]
  constructor
  · rintro ⟨_, _, _, CA, CB, hmin, hCA_le, hCB_le⟩
    obtain ⟨hcov, hcard⟩ := (BipartiteGraph.isMinVertexCover_iff_of_matching hm).mp hmin
    rw [hcard_L] at hcard
    have hk_eq : inst.k = r * M + r.choose 2 := rfl
    have hl_eq : inst.l = N - (r * M + r.choose 2) := rfl
    have hCA_eq : CA.card = r * M + r.choose 2 := by omega
    have hxor : ∀ p < N, (p ∈ CA ∧ p ∉ CB) ∨ (p ∉ CA ∧ p ∈ CB) := fun p hp =>
      BipartiteGraph.cover_xor_of_min_matching (f := Equiv.refl _)
        (fun a => hmatch_edge a.1 (List.mem_range.mp a.2)) hmin ⟨p, List.mem_range.mpr hp⟩
    -- Every vertex block `i < n` is all-in-`CA` or all-out-of-`CA`.
    have hblock_all : ∀ i < n, ∀ q < M, i * M + q ∈ CA ↔ i * M ∈ CA := by
      intro i hi
      have hstep : ∀ q < M, i * M + q ∈ CA →
          i * M + (if q + 1 < M then q + 1 else 0) ∈ CA := fun q hq hmem => by
        have hN_def : N = n * M + mE := rfl
        have him : i * M + M ≤ n * M := by
          have := Nat.mul_le_mul_right M hi; rwa [Nat.succ_mul] at this
        have hlt1 : i * M + q < N := by omega
        have hlt2 : i * M + (if q + 1 < M then q + 1 else 0) < N := by
          split_ifs <;> omega
        have hnotB : i * M + q ∉ CB := by
          rcases hxor _ hlt1 with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd hmem h
        rcases hcov.2.2 _ (List.mem_range.mpr hlt2) _ (List.mem_range.mpr hlt1)
          (hcycle_edge i hi q hq) with hA | hB
        · exact hA
        · exact absurd hB hnotB
      have hdown : ∀ q < M, i * M ∈ CA → i * M + q ∈ CA := by
        intro q
        induction q with
        | zero => intro _ h; simpa using h
        | succ q ih =>
          intro hq h0
          have hprev := ih (by omega) h0
          have := hstep q (by omega) hprev
          simpa [hq] using this
      have hup : ∀ q < M, i * M + q ∈ CA → i * M ∈ CA := by
        intro q hq hmem
        suffices ∀ d, q + d ≤ M → i * M + (if q + d < M then q + d else 0) ∈ CA by
          simpa [show ¬(q + (M - q) < M) by omega] using this (M - q) (by omega)
        intro d
        induction d with
        | zero => intro _; simpa [hq] using hmem
        | succ d ih =>
          intro hle
          have hlt : q + d < M := by omega
          have hprev : i * M + (q + d) ∈ CA := by simpa [hlt] using ih (by omega)
          have := hstep (q + d) hlt hprev
          simpa [show q + d + 1 = q + (d + 1) by omega] using this
      exact fun q hq => ⟨hup q hq, hdown q hq⟩
    -- Partition `CA` into vertex-block part (`|S| * M`) and edge-pair part (`|EA|`).
    let S : Finset (Fin n) := Finset.univ.filter fun i => i.1 * M ∈ CA
    let EA : Finset (Fin mE) := Finset.univ.filter fun idx => n * M + idx.1 ∈ CA
    have hCA_count : CA.card = S.card * M + EA.card := by
      have hpart : CA =
          (Finset.univ.filter fun p : Fin n × Fin M => p.1 ∈ S).image
            (fun p => p.1.1 * M + p.2.1) ∪
          EA.image (fun idx : Fin mE => n * M + idx.1) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, S, EA]
        constructor
        · intro hp
          have hpN : p < N := List.mem_range.mp (List.mem_toFinset.mp (hcov.1 hp))
          by_cases hlt : p < n * M
          · left
            let i : Fin n := ⟨p / M, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
            let q : Fin M := ⟨p % M, Nat.mod_lt p hM_pos⟩
            have hpeq : i.1 * M + q.1 = p := by
              have := Nat.div_add_mod p M; rw [mul_comm] at this; exact this
            exact ⟨(i, q), (hblock_all i.1 i.2 q.1 q.2).mp (hpeq.symm ▸ hp), hpeq⟩
          · right
            refine ⟨⟨p - n * M, by omega⟩,
              by simpa [show n * M + (p - n * M) = p by omega] using hp, ?_⟩
            dsimp only; omega
        · rintro (⟨⟨i, q⟩, hi, rfl⟩ | ⟨idx, hidx, rfl⟩)
          · exact (hblock_all i.1 i.2 q.1 q.2).mpr hi
          · exact hidx
      have hdisj_u : Disjoint
          ((Finset.univ.filter fun p : Fin n × Fin M => p.1 ∈ S).image
            (fun p => p.1.1 * M + p.2.1))
          (EA.image (fun idx : Fin mE => n * M + idx.1)) := by
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        obtain ⟨⟨i, q⟩, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨idx, _, heq⟩ := Finset.mem_image.mp h2
        dsimp only at heq
        have him : i.1 * M + M ≤ n * M := by
          have := Nat.mul_le_mul_right M i.2; rwa [Nat.succ_mul] at this
        have := q.2; omega
      have hinj1 : Function.Injective (fun p : Fin n × Fin M => p.1.1 * M + p.2.1) := by
        intro ⟨i₁, q₁⟩ ⟨i₂, q₂⟩ h
        have hd : (i₁.1 * M + q₁.1) / M = (i₂.1 * M + q₂.1) / M := congrArg (· / M) h
        have hm' : (i₁.1 * M + q₁.1) % M = (i₂.1 * M + q₂.1) % M := congrArg (· % M) h
        rw [mul_comm i₁.1 M, mul_comm i₂.1 M, Nat.mul_add_div hM_pos, Nat.mul_add_div hM_pos,
          Nat.div_eq_of_lt q₁.2, Nat.div_eq_of_lt q₂.2, add_zero, add_zero] at hd
        rw [mul_comm i₁.1 M, mul_comm i₂.1 M, Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt q₁.2, Nat.mod_eq_of_lt q₂.2] at hm'
        exact Prod.ext (Fin.ext hd) (Fin.ext hm')
      have hinj2 : Function.Injective (fun idx : Fin mE => n * M + idx.1) :=
        fun a b h => Fin.ext (by dsimp only at h; omega)
      have hcard1 : (Finset.univ.filter fun p : Fin n × Fin M => p.1 ∈ S).card = S.card * M := by
        have heq : (Finset.univ.filter fun p : Fin n × Fin M => p.1 ∈ S) = S ×ˢ Finset.univ := by
          ext ⟨a, b⟩; simp
        rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      rw [hpart, Finset.card_union_of_disjoint hdisj_u, Finset.card_image_of_injective _ hinj1,
        Finset.card_image_of_injective _ hinj2, hcard1]
    have hEA_lt : EA.card < M := by
      have : EA.card ≤ mE := (Finset.card_le_univ _).trans (by simp)
      omega
    have hrCh2_lt : r.choose 2 < M := by omega
    have hS_card : S.card = r := by
      have hdiv := congrArg (· / M) (hCA_count.symm.trans hCA_eq)
      rw [mul_comm S.card M, mul_comm r M, Nat.mul_add_div hM_pos, Nat.mul_add_div hM_pos,
        Nat.div_eq_of_lt hEA_lt, Nat.div_eq_of_lt hrCh2_lt, add_zero, add_zero] at hdiv
      exact hdiv
    have hEA_card : EA.card = r.choose 2 := by
      have := hCA_count.symm.trans hCA_eq
      rw [hS_card] at this
      omega
    -- Every `idx ∈ EA` corresponds to a distinct pair `{u, v} ⊆ S` with `u < v`.
    have hEA_in_S : ∀ idx ∈ EA,
        ∃ (hu : (E[idx.1]'idx.2).1 < n) (hv : (E[idx.1]'idx.2).2 < n),
          (⟨(E[idx.1]'idx.2).1, hu⟩ : Fin n) ∈ S ∧ (⟨(E[idx.1]'idx.2).2, hv⟩ : Fin n) ∈ S ∧
          (E[idx.1]'idx.2).1 < (E[idx.1]'idx.2).2 := by
      intro idx hidx
      have hmemE := mem_graphIdxEdges.mp (List.getElem_mem idx.2)
      obtain ⟨hu, hv, hlt, _⟩ := hmemE
      have hA_idx : n * M + idx.1 ∈ CA := (Finset.mem_filter.mp hidx).2
      have hnotB : n * M + idx.1 ∉ CB := by
        rcases hxor (n * M + idx.1) (by omega) with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd hA_idx h
      obtain ⟨he1, he2⟩ := hinc_edge idx.1 idx.2
      have hN_def : N = n * M + mE := rfl
      have huN : (E[idx.1]'idx.2).1 * M < N := by
        have h1 : (E[idx.1]'idx.2).1 * M < n * M := Nat.mul_lt_mul_of_pos_right hu hM_pos
        omega
      have hvN : (E[idx.1]'idx.2).2 * M < N := by
        have h1 : (E[idx.1]'idx.2).2 * M < n * M := Nat.mul_lt_mul_of_pos_right hv hM_pos
        omega
      have hidxN : n * M + idx.1 < N := by have := idx.2; omega
      have huA : (E[idx.1]'idx.2).1 * M ∈ CA :=
        (hcov.2.2 _ (List.mem_range.mpr huN) _ (List.mem_range.mpr hidxN) he1).resolve_right
          hnotB
      have hvA : (E[idx.1]'idx.2).2 * M ∈ CA :=
        (hcov.2.2 _ (List.mem_range.mpr hvN) _ (List.mem_range.mpr hidxN) he2).resolve_right
          hnotB
      exact ⟨hu, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA⟩, hlt⟩
    -- The `r.choose 2` edges of `EA` fill ALL `r.choose 2` pairs in `S.powersetCard 2`.
    let pairSet : Finset (Finset (Fin n)) := S.powersetCard 2
    let fPair : Fin mE → Finset (Fin n) := fun idx =>
      if h : (E[idx.1]'idx.2).1 < n ∧ (E[idx.1]'idx.2).2 < n then
        {⟨(E[idx.1]'idx.2).1, h.1⟩, ⟨(E[idx.1]'idx.2).2, h.2⟩}
      else ∅
    have himg_sub : EA.image fPair ⊆ pairSet := by
      intro P hP
      obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨hu, hv, huS, hvS, hlt⟩ := hEA_in_S idx hidx
      simp only [fPair, hu, hv, and_self, ↓reduceDIte, pairSet, Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, Finset.card_pair (Fin.ne_of_lt hlt)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have himg_inj : Set.InjOn fPair (EA : Set (Fin mE)) := by
      intro idx₁ h₁ idx₂ h₂ heq
      obtain ⟨hu₁, hv₁, _, _, hlt₁⟩ := hEA_in_S idx₁ h₁
      obtain ⟨hu₂, hv₂, _, _, hlt₂⟩ := hEA_in_S idx₂ h₂
      simp only [fPair, hu₁, hv₁, hu₂, hv₂, and_self, ↓reduceDIte] at heq
      have hpair_eq : E[idx₁.1]'idx₁.2 = E[idx₂.1]'idx₂.2 := by
        have hmem1 : (⟨(E[idx₁.1]'idx₁.2).1, hu₁⟩ : Fin n) ∈
            ({⟨(E[idx₂.1]'idx₂.2).1, hu₂⟩, ⟨(E[idx₂.1]'idx₂.2).2, hv₂⟩} : Finset (Fin n)) :=
          heq ▸ Finset.mem_insert_self _ _
        have hmem2 : (⟨(E[idx₁.1]'idx₁.2).2, hv₁⟩ : Fin n) ∈
            ({⟨(E[idx₂.1]'idx₂.2).1, hu₂⟩, ⟨(E[idx₂.1]'idx₂.2).2, hv₂⟩} : Finset (Fin n)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem1 hmem2
        apply Prod.ext <;> omega
      exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_graphIdxEdges G)).mp hpair_eq)
    have himg_eq : EA.image fPair = pairSet := by
      apply Finset.eq_of_subset_of_card_le himg_sub
      rw [Finset.card_image_of_injOn himg_inj, hEA_card, Finset.card_powersetCard, hS_card]
    refine ⟨S, hS_card, fun i hi j hj hij => ?_⟩
    have hpair_mem : ({i, j} : Finset (Fin n)) ∈ EA.image fPair := by
      rw [himg_eq, Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, Finset.card_pair hij.ne⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    obtain ⟨idx, hidx, hfeq⟩ := Finset.mem_image.mp hpair_mem
    obtain ⟨hu, hv, _, _, hlt⟩ := hEA_in_S idx hidx
    simp only [fPair, hu, hv, and_self, ↓reduceDIte] at hfeq
    have hmem1 : (⟨(E[idx.1]'idx.2).1, hu⟩ : Fin n) ∈ ({i, j} : Finset (Fin n)) :=
      hfeq ▸ Finset.mem_insert_self _ _
    have hmem2 : (⟨(E[idx.1]'idx.2).2, hv⟩ : Fin n) ∈ ({i, j} : Finset (Fin n)) :=
      hfeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem1 hmem2
    have hpeq : (i.1, j.1) = E[idx.1]'idx.2 := Prod.ext (by omega) (by omega)
    rw [hpeq]
    exact List.getElem_mem idx.2
  · rintro ⟨S, hScard, hadj⟩
    -- Put `A`-side for blocks in `S` and edge pairs with both endpoints in `S`, `B`-side elsewhere.
    let EA : Finset (Fin mE) := Finset.univ.filter fun idx =>
      ∃ (hu : (E[idx.1]'idx.2).1 < n) (hv : (E[idx.1]'idx.2).2 < n),
        (⟨(E[idx.1]'idx.2).1, hu⟩ : Fin n) ∈ S ∧ (⟨(E[idx.1]'idx.2).2, hv⟩ : Fin n) ∈ S
    have hEA_card : EA.card = r.choose 2 := by
      rw [← hScard, ← Finset.card_powersetCard]
      refine Finset.card_bij
        (fun idx _ =>
          if h : (E[idx.1]'idx.2).1 < n ∧ (E[idx.1]'idx.2).2 < n then
            {⟨(E[idx.1]'idx.2).1, h.1⟩, ⟨(E[idx.1]'idx.2).2, h.2⟩}
          else ∅) ?_ ?_ ?_
      · intro idx hidx
        obtain ⟨hu, hv, huS, hvS⟩ := (Finset.mem_filter.mp hidx).2
        obtain ⟨_, _, hlt, _⟩ := mem_graphIdxEdges.mp (List.getElem_mem idx.2)
        simp only [hu, hv, and_self, ↓reduceDIte, Finset.mem_powersetCard]
        refine ⟨fun x hx => ?_, Finset.card_pair (Fin.ne_of_lt hlt)⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro idx₁ h₁ idx₂ h₂ heq
        obtain ⟨hu₁, hv₁, _, _⟩ := (Finset.mem_filter.mp h₁).2
        obtain ⟨hu₂, hv₂, _, _⟩ := (Finset.mem_filter.mp h₂).2
        obtain ⟨_, _, hlt₁, _⟩ := mem_graphIdxEdges.mp (List.getElem_mem idx₁.2)
        obtain ⟨_, _, hlt₂, _⟩ := mem_graphIdxEdges.mp (List.getElem_mem idx₂.2)
        simp only [hu₁, hv₁, hu₂, hv₂, and_self, ↓reduceDIte] at heq
        have hmem1 : (⟨(E[idx₁.1]'idx₁.2).1, hu₁⟩ : Fin n) ∈
            ({⟨(E[idx₂.1]'idx₂.2).1, hu₂⟩, ⟨(E[idx₂.1]'idx₂.2).2, hv₂⟩} : Finset (Fin n)) :=
          heq ▸ Finset.mem_insert_self _ _
        have hmem2 : (⟨(E[idx₁.1]'idx₁.2).2, hv₁⟩ : Fin n) ∈
            ({⟨(E[idx₂.1]'idx₂.2).1, hu₂⟩, ⟨(E[idx₂.1]'idx₂.2).2, hv₂⟩} : Finset (Fin n)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem1 hmem2
        have hlt1' : (E[idx₁.1]'idx₁.2).1 < (E[idx₁.1]'idx₁.2).2 := hlt₁
        have hlt2' : (E[idx₂.1]'idx₂.2).1 < (E[idx₂.1]'idx₂.2).2 := hlt₂
        have hpair_eq : E[idx₁.1]'idx₁.2 = E[idx₂.1]'idx₂.2 := Prod.ext (by omega) (by omega)
        exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_graphIdxEdges G)).mp hpair_eq)
      · intro P hP
        rw [Finset.mem_powersetCard] at hP
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hP.2
        have haS : a ∈ S := hP.1 (Finset.mem_insert_self _ _)
        have hbS : b ∈ S := hP.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (hadj a haS b hbS hlt)
          refine ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · refine ⟨by dsimp only [E]; rw [hget]; exact a.2,
              by dsimp only [E]; rw [hget]; exact b.2, ?_, ?_⟩
            · simpa only [E, hget, Fin.eta] using haS
            · simpa only [E, hget, Fin.eta] using hbS
          · simp only [E, hget, show a.1 < n from a.2, show b.1 < n from b.2, and_self,
              ↓reduceDIte, Fin.eta]
        · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (hadj b hbS a haS hgt)
          refine ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · refine ⟨by dsimp only [E]; rw [hget]; exact b.2,
              by dsimp only [E]; rw [hget]; exact a.2, ?_, ?_⟩
            · simpa only [E, hget, Fin.eta] using hbS
            · simpa only [E, hget, Fin.eta] using haS
          · simp only [E, hget, show a.1 < n from a.2, show b.1 < n from b.2, and_self,
              ↓reduceDIte, Fin.eta, Finset.pair_comm]
    let CA : Finset ℕ :=
      ((S ×ˢ (Finset.univ : Finset (Fin M))).image fun p => p.1.1 * M + p.2.1) ∪
      (EA.image fun idx => n * M + idx.1)
    let CB : Finset ℕ := (List.range N).toFinset \ CA
    have hCA_sub : CA ⊆ (List.range N).toFinset := by
      intro p hp
      simp only [CA, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
        and_true] at hp
      rw [List.mem_toFinset, List.mem_range]
      rcases hp with ⟨⟨i, q⟩, _, rfl⟩ | ⟨idx, _, rfl⟩
      · have hN_def : N = n * M + mE := rfl
        have : (i.1 + 1) * M ≤ n * M := Nat.mul_le_mul_right M i.2
        nlinarith [q.2]
      · omega
    have hCA_card : CA.card = r * M + r.choose 2 := by
      have hdisj : Disjoint
          ((S ×ˢ (Finset.univ : Finset (Fin M))).image fun p => p.1.1 * M + p.2.1)
          (EA.image fun idx => n * M + idx.1) := by
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        obtain ⟨⟨i, q⟩, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨idx, _, heq⟩ := Finset.mem_image.mp h2
        have : (i.1 + 1) * M ≤ n * M := Nat.mul_le_mul_right M i.2
        nlinarith [q.2]
      have hinj1 : Function.Injective (fun p : Fin n × Fin M => p.1.1 * M + p.2.1) := by
        intro ⟨i₁, q₁⟩ ⟨i₂, q₂⟩ h
        have hd : (i₁.1 * M + q₁.1) / M = (i₂.1 * M + q₂.1) / M := congrArg (· / M) h
        have hm' : (i₁.1 * M + q₁.1) % M = (i₂.1 * M + q₂.1) % M := congrArg (· % M) h
        rw [mul_comm i₁.1 M, mul_comm i₂.1 M, Nat.mul_add_div hM_pos, Nat.mul_add_div hM_pos,
          Nat.div_eq_of_lt q₁.2, Nat.div_eq_of_lt q₂.2, add_zero, add_zero] at hd
        rw [mul_comm i₁.1 M, mul_comm i₂.1 M, Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt q₁.2, Nat.mod_eq_of_lt q₂.2] at hm'
        exact Prod.ext (Fin.ext hd) (Fin.ext hm')
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
        Finset.card_image_of_injective _ (fun a b h => Fin.ext (by omega)),
        Finset.card_product, Finset.card_univ, Fintype.card_fin, hScard, hEA_card]
    have hCB_card : CB.card = N - (r * M + r.choose 2) := by
      rw [Finset.card_sdiff_of_subset hCA_sub, List.toFinset_card_of_nodup List.nodup_range,
        List.length_range, hCA_card]
    have hsum_N : CA.card + CB.card = N := by
      have hN_def : N = n * M + mE := rfl
      have hle_M : r * M ≤ n * M := Nat.mul_le_mul_right M hrn.le
      omega
    refine ⟨hm, hk_pos, hl_pos, CA, CB, ?_, hCA_card.le, hCB_card.le⟩
    rw [BipartiteGraph.isMinVertexCover_iff_of_matching hm, hcard_L]
    refine ⟨⟨hCA_sub, Finset.sdiff_subset, fun a ha b hb he => ?_⟩, hsum_N⟩
    simp only [inst, buildCliqueCVCB, List.mem_append] at he
    rcases he with hcyc | hinc
    · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hcyc
      obtain ⟨i, hi, q, hq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hcyc
      · by_cases hmem : i * M + q ∈ CA
        · exact Or.inl hmem
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hb, hmem⟩)
      · by_cases hiS : (⟨i, hi⟩ : Fin n) ∈ S
        · left
          refine Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨(⟨i, hi⟩, ⟨if q + 1 < M then q + 1 else 0, by split_ifs <;> omega⟩),
              Finset.mem_product.mpr ⟨hiS, Finset.mem_univ _⟩, rfl⟩)
        · right
          refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hb, fun hmem => ?_⟩
          simp only [CA, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
            and_true] at hmem
          rcases hmem with ⟨⟨i', q'⟩, hi'S, heq⟩ | ⟨idx, _, heq⟩
          · have hd : (i'.1 * M + q'.1) / M = (i * M + q) / M := congrArg (· / M) heq
            rw [mul_comm i'.1 M, mul_comm i M, Nat.mul_add_div hM_pos, Nat.mul_add_div hM_pos,
              Nat.div_eq_of_lt q'.2, Nat.div_eq_of_lt hq, add_zero, add_zero] at hd
            have hfi : i' = ⟨i, hi⟩ := Fin.ext hd
            exact hiS (hfi ▸ hi'S)
          · have him : i * M + M ≤ n * M := by
              have := Nat.mul_le_mul_right M hi; rwa [Nat.succ_mul] at this
            dsimp only [M, mE] at him heq ⊢
            omega
    · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hinc
      obtain ⟨⟨e, idx⟩, hmem_z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hinc
      · by_cases hmem : n * M + idx ∈ CA
        · exact Or.inl hmem
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hb, hmem⟩)
      · have hidx_lt : idx < mE := by
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem_z
          rw [List.getElem_zipIdx] at hget
          have := (Prod.mk.inj hget).2; simp only [List.length_zipIdx] at hk; omega
        have he_eq : e = E[idx]'hidx_lt := by
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem_z
          rw [List.getElem_zipIdx] at hget
          have hk_eq : k = idx := by have := (Prod.mk.inj hget).2; omega
          subst hk_eq; exact (Prod.mk.inj hget).1.symm
        by_cases hmem : n * M + idx ∈ CA
        · left
          simp only [CA, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
            and_true] at hmem
          rcases hmem with ⟨⟨i', q'⟩, _, heq⟩ | ⟨idx', hidx', heq⟩
          · dsimp only at heq
            have him : i'.1 * M + M ≤ n * M := by
              have := Nat.mul_le_mul_right M i'.2; rwa [Nat.succ_mul] at this
            have := q'.2; omega
          · have hidxeq : idx' = ⟨idx, hidx_lt⟩ := Fin.ext (Nat.add_left_cancel heq)
            subst hidxeq
            obtain ⟨hu, _, huS, _⟩ := (Finset.mem_filter.mp hidx').2
            refine Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨(⟨(E[idx]'hidx_lt).1, hu⟩, ⟨0, hM_pos⟩),
                Finset.mem_product.mpr ⟨huS, Finset.mem_univ _⟩, by simp [he_eq, M, mE]⟩)
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hb, hmem⟩)
      · have hidx_lt : idx < mE := by
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem_z
          rw [List.getElem_zipIdx] at hget
          have := (Prod.mk.inj hget).2; simp only [List.length_zipIdx] at hk; omega
        have he_eq : e = E[idx]'hidx_lt := by
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem_z
          rw [List.getElem_zipIdx] at hget
          have hk_eq : k = idx := by have := (Prod.mk.inj hget).2; omega
          subst hk_eq; exact (Prod.mk.inj hget).1.symm
        by_cases hmem : n * M + idx ∈ CA
        · left
          simp only [CA, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
            and_true] at hmem
          rcases hmem with ⟨⟨i', q'⟩, _, heq⟩ | ⟨idx', hidx', heq⟩
          · dsimp only at heq
            have him : i'.1 * M + M ≤ n * M := by
              have := Nat.mul_le_mul_right M i'.2; rwa [Nat.succ_mul] at this
            have := q'.2; omega
          · have hidxeq : idx' = ⟨idx, hidx_lt⟩ := Fin.ext (Nat.add_left_cancel heq)
            subst hidxeq
            obtain ⟨_, hv, _, hvS⟩ := (Finset.mem_filter.mp hidx').2
            refine Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨(⟨(E[idx]'hidx_lt).2, hv⟩, ⟨0, hM_pos⟩),
                Finset.mem_product.mpr ⟨hvS, Finset.mem_univ _⟩, by simp [he_eq, M, mE]⟩)
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hb, hmem⟩)

theorem cliqueToMatchedMinCVCB_mem_iff (x : CliqueInstance) :
    x ∈ Clique ↔ cliqueToMatchedMinCVCB x ∈ MatchedMinCVCB := by
  classical
  rcases x with ⟨G, r⟩
  unfold cliqueToMatchedMinCVCB
  dsimp only
  set V := G.distinctVertices
  set n := V.length
  have hrCap : Cslib.BitString.boundedBinaryValue n (encNat r).reverse = min n r := by
    simp only [encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
      Cslib.BitString.binaryValue_reverse_bits]
  rw [hrCap]
  by_cases hr_le : r ≤ n
  · have hmin : min n r = r := min_eq_right hr_le
    simp only [hmin, decide_true, ↓reduceIte]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [beq_self_eq_true, ↓reduceIte, yesMatchedCVCB_mem, iff_true]
      rw [mem_Clique_iff_mk]
      exact ⟨∅, by simp, by simp⟩
    · simp only [beq_eq_false_iff_ne.mpr hr0, Bool.false_eq_true, ↓reduceIte]
      by_cases hr1 : r = 1
      · subst hr1
        simp only [beq_self_eq_true, ↓reduceIte]
        by_cases hn0 : 0 < n
        · simp only [hn0, decide_true, ↓reduceIte, yesMatchedCVCB_mem, iff_true]
          rw [mem_Clique_iff_mk]
          have hv : V[0]'hn0 ∈ G.vertices := Graph.mem_distinctVertices.mp (List.getElem_mem hn0)
          exact ⟨{V[0]'hn0}, by simpa using hv, by simp⟩
        · simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte, noMatchedCVCB_not_mem,
            iff_false]
          rw [clique_mem_iff_idx]
          rintro ⟨S, hSc, _⟩
          have := Finset.card_le_univ S
          simp only [Fintype.card_fin] at this
          dsimp only [n, V] at hn0
          omega
      · simp only [beq_eq_false_iff_ne.mpr hr1, Bool.false_eq_true, ↓reduceIte, choose2ListLen_eq]
        by_cases hrn : r = n
        · subst hrn
          simp only [beq_self_eq_true, ↓reduceIte]
          by_cases hfull : (graphIdxEdges G).length = n.choose 2
          · simp only [hfull, beq_self_eq_true, ↓reduceIte, yesMatchedCVCB_mem, iff_true]
            rw [clique_mem_iff_idx]
            refine ⟨Finset.univ, by simp [n, V], fun i _ j _ hij => ?_⟩
            let allPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
            let eSet : Finset (Fin n × Fin n) :=
              allPairs.filter fun p => (p.1.1, p.2.1) ∈ graphIdxEdges G
            have hall_card : allPairs.card = n.choose 2 := by
              have hcard_p : ((Finset.univ : Finset (Fin n)).powersetCard 2).card = n.choose 2 := by
                simp
              rw [← hcard_p]
              refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
              · intro p hp
                rw [Finset.mem_filter] at hp
                rw [Finset.mem_powersetCard]
                exact ⟨Finset.subset_univ _, Finset.card_pair hp.2.ne⟩
              · intro p₁ hp₁ p₂ hp₂ heq
                rw [Finset.mem_filter] at hp₁ hp₂
                have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
                  heq ▸ Finset.mem_insert_self _ _
                have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
                  heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
                rcases h1 with h11 | h12 <;> rcases h2 with h21 | h22
                · exact absurd (h11.trans h21.symm) hp₁.2.ne
                · exact Prod.ext h11 h22
                · exfalso; have := hp₁.2; have := hp₂.2; omega
                · exact absurd (h12.trans h22.symm) hp₁.2.ne
              · intro T hT
                rw [Finset.mem_powersetCard] at hT
                obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT.2
                rcases lt_or_gt_of_ne hab with hlt | hgt
                · exact ⟨(a, b), by simp [allPairs, hlt], rfl⟩
                · exact ⟨(b, a), by simp [allPairs, hgt], Finset.pair_comm b a⟩
            have heSet_card : eSet.card = (graphIdxEdges G).length := by
              rw [← List.toFinset_card_of_nodup (nodup_graphIdxEdges G)]
              refine Finset.card_bij (fun p _ => (p.1.1, p.2.1))
                (fun p hp => List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2)
                (fun p₁ _ p₂ _ h =>
                  Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2))
                fun e he => ?_
              obtain ⟨hi, hj, hlt, _⟩ := mem_graphIdxEdges.mp (List.mem_toFinset.mp he)
              exact ⟨(⟨e.1, hi⟩, ⟨e.2, hj⟩),
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
                  List.mem_toFinset.mp he⟩, rfl⟩
            have heq : eSet = allPairs := Finset.eq_of_subset_of_card_le
              (Finset.filter_subset _ _) (by omega)
            have hmem : (i, j) ∈ eSet := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
            exact (Finset.mem_filter.mp hmem).2
          · simp only [beq_eq_false_iff_ne.mpr hfull, Bool.false_eq_true, ↓reduceIte,
              noMatchedCVCB_not_mem, iff_false]
            rw [clique_mem_iff_idx]
            rintro ⟨S, hSc, hadj⟩
            have hSuniv : S = Finset.univ :=
              Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hSc)
            have hcard_ge : n.choose 2 ≤ (graphIdxEdges G).length := by
              rw [← List.toFinset_card_of_nodup (nodup_graphIdxEdges G)]
              have hcard_p : ((Finset.univ : Finset (Fin n)).powersetCard 2).card = n.choose 2 := by
                simp
              rw [← hcard_p]
              refine Finset.card_le_card_of_injOn
                (fun T => if h : ∃ a b : Fin n, a < b ∧ T = {a, b} then
                  (Classical.choose h |>.1, (Classical.choose (Classical.choose_spec h)).1)
                  else (0, 0)) ?_ ?_
              · intro T hT
                rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
                obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT.2
                have hex : ∃ a' b' : Fin n, a' < b' ∧ ({a, b} : Finset (Fin n)) = {a', b'} := by
                  rcases lt_or_gt_of_ne hab with hlt | hgt
                  · exact ⟨a, b, hlt, rfl⟩
                  · exact ⟨b, a, hgt, Finset.pair_comm a b⟩
                simp only [hex, ↓reduceDIte, Finset.mem_coe, List.mem_toFinset]
                obtain ⟨hlt, _⟩ := Classical.choose_spec (Classical.choose_spec hex)
                exact hadj _ (hSuniv ▸ Finset.mem_univ _) _ (hSuniv ▸ Finset.mem_univ _) hlt
              · intro T₁ hT₁ T₂ hT₂ heq
                rw [Finset.mem_coe, Finset.mem_powersetCard] at hT₁ hT₂
                obtain ⟨a₁, b₁, hab₁, rfl⟩ := Finset.card_eq_two.mp hT₁.2
                obtain ⟨a₂, b₂, hab₂, rfl⟩ := Finset.card_eq_two.mp hT₂.2
                have hex₁ : ∃ a' b' : Fin n, a' < b' ∧ ({a₁, b₁} : Finset (Fin n)) = {a', b'} := by
                  rcases lt_or_gt_of_ne hab₁ with hlt | hgt
                  · exact ⟨a₁, b₁, hlt, rfl⟩
                  · exact ⟨b₁, a₁, hgt, Finset.pair_comm a₁ b₁⟩
                have hex₂ : ∃ a' b' : Fin n, a' < b' ∧ ({a₂, b₂} : Finset (Fin n)) = {a', b'} := by
                  rcases lt_or_gt_of_ne hab₂ with hlt | hgt
                  · exact ⟨a₂, b₂, hlt, rfl⟩
                  · exact ⟨b₂, a₂, hgt, Finset.pair_comm a₂ b₂⟩
                simp only [hex₁, hex₂, ↓reduceDIte, Prod.mk.injEq] at heq
                have h1 := (Classical.choose_spec (Classical.choose_spec hex₁)).2
                have h2 := (Classical.choose_spec (Classical.choose_spec hex₂)).2
                have ha' : Classical.choose hex₁ = Classical.choose hex₂ := Fin.ext heq.1
                have hb' : Classical.choose (Classical.choose_spec hex₁) =
                    Classical.choose (Classical.choose_spec hex₂) := Fin.ext heq.2
                rw [h1, h2]
                exact congrArg₂ (fun u v => ({u, v} : Finset (Fin n))) ha' hb'
            have hcard_le : (graphIdxEdges G).length ≤ n.choose 2 := by
              rw [← List.toFinset_card_of_nodup (nodup_graphIdxEdges G)]
              have hcard_p : ((Finset.univ : Finset (Fin n)).powersetCard 2).card = n.choose 2 := by
                simp
              rw [← hcard_p]
              refine Finset.card_le_card_of_injOn
                (fun e => if h : e.1 < n ∧ e.2 < n then {⟨e.1, h.1⟩, ⟨e.2, h.2⟩} else ∅) ?_ ?_
              · intro e he
                obtain ⟨hi, hj, hlt, _⟩ := mem_graphIdxEdges.mp (List.mem_toFinset.mp he)
                have hi' : e.1 < n := hi
                have hj' : e.2 < n := hj
                simp only [hi', hj', and_self, ↓reduceDIte, Finset.mem_coe, Finset.mem_powersetCard]
                exact ⟨Finset.subset_univ _, Finset.card_pair (Fin.ne_of_lt hlt)⟩
              · intro e₁ he₁ e₂ he₂ heq
                obtain ⟨hi₁, hj₁, hlt₁, _⟩ := mem_graphIdxEdges.mp (List.mem_toFinset.mp he₁)
                obtain ⟨hi₂, hj₂, hlt₂, _⟩ := mem_graphIdxEdges.mp (List.mem_toFinset.mp he₂)
                have hi₁' : e₁.1 < n := hi₁; have hj₁' : e₁.2 < n := hj₁
                have hi₂' : e₂.1 < n := hi₂; have hj₂' : e₂.2 < n := hj₂
                simp only [hi₁', hj₁', hi₂', hj₂', and_self, ↓reduceDIte] at heq
                have h1 : (⟨e₁.1, hi₁'⟩ : Fin n) ∈
                    ({⟨e₂.1, hi₂'⟩, ⟨e₂.2, hj₂'⟩} : Finset (Fin n)) :=
                  heq ▸ Finset.mem_insert_self _ _
                have h2 : (⟨e₁.2, hj₁'⟩ : Fin n) ∈
                    ({⟨e₂.1, hi₂'⟩, ⟨e₂.2, hj₂'⟩} : Finset (Fin n)) :=
                  heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1 h2
                exact Prod.ext (by omega) (by omega)
            exact hfull (le_antisymm hcard_le hcard_ge)
        · simp only [beq_eq_false_iff_ne.mpr hrn, Bool.false_eq_true, ↓reduceIte]
          by_cases hfew : (graphIdxEdges G).length < r.choose 2
          · simp only [hfew, decide_true, ↓reduceIte, noMatchedCVCB_not_mem, iff_false]
            rw [clique_mem_iff_idx]
            rintro ⟨S, hSc, hadj⟩
            have hle : r.choose 2 ≤ (graphIdxEdges G).length := by
              rw [← List.toFinset_card_of_nodup (nodup_graphIdxEdges G), ← hSc,
                ← Finset.card_powersetCard (s := S)]
              refine Finset.card_le_card_of_injOn
                (fun T => if h : ∃ a b : Fin n, a < b ∧ T = {a, b} then
                  (Classical.choose h |>.1, (Classical.choose (Classical.choose_spec h)).1)
                  else (0, 0)) ?_ ?_
              · intro T hT
                rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
                obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT.2
                have hex : ∃ a' b' : Fin n, a' < b' ∧ ({a, b} : Finset (Fin n)) = {a', b'} := by
                  rcases lt_or_gt_of_ne hab with hlt | hgt
                  · exact ⟨a, b, hlt, rfl⟩
                  · exact ⟨b, a, hgt, Finset.pair_comm a b⟩
                simp only [hex, ↓reduceDIte, Finset.mem_coe, List.mem_toFinset]
                obtain ⟨hlt, heqT⟩ := Classical.choose_spec (Classical.choose_spec hex)
                have ha' : Classical.choose hex ∈ S :=
                  hT.1 ((Finset.ext_iff.mp heqT _).mpr (Finset.mem_insert_self _ _))
                have hb' : Classical.choose (Classical.choose_spec hex) ∈ S :=
                  hT.1 ((Finset.ext_iff.mp heqT _).mpr
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                exact hadj _ ha' _ hb' hlt
              · intro T₁ hT₁ T₂ hT₂ heq
                rw [Finset.mem_coe, Finset.mem_powersetCard] at hT₁ hT₂
                obtain ⟨a₁, b₁, hab₁, rfl⟩ := Finset.card_eq_two.mp hT₁.2
                obtain ⟨a₂, b₂, hab₂, rfl⟩ := Finset.card_eq_two.mp hT₂.2
                have hex₁ : ∃ a' b' : Fin n, a' < b' ∧ ({a₁, b₁} : Finset (Fin n)) = {a', b'} := by
                  rcases lt_or_gt_of_ne hab₁ with hlt | hgt
                  · exact ⟨a₁, b₁, hlt, rfl⟩
                  · exact ⟨b₁, a₁, hgt, Finset.pair_comm a₁ b₁⟩
                have hex₂ : ∃ a' b' : Fin n, a' < b' ∧ ({a₂, b₂} : Finset (Fin n)) = {a', b'} := by
                  rcases lt_or_gt_of_ne hab₂ with hlt | hgt
                  · exact ⟨a₂, b₂, hlt, rfl⟩
                  · exact ⟨b₂, a₂, hgt, Finset.pair_comm a₂ b₂⟩
                simp only [hex₁, hex₂, ↓reduceDIte, Prod.mk.injEq] at heq
                have h1 := (Classical.choose_spec (Classical.choose_spec hex₁)).2
                have h2 := (Classical.choose_spec (Classical.choose_spec hex₂)).2
                have ha' : Classical.choose hex₁ = Classical.choose hex₂ := Fin.ext heq.1
                have hb' : Classical.choose (Classical.choose_spec hex₁) =
                    Classical.choose (Classical.choose_spec hex₂) := Fin.ext heq.2
                rw [h1, h2]
                exact congrArg₂ (fun u v => ({u, v} : Finset (Fin n))) ha' hb'
            omega
          · simp only [hfew, decide_false, Bool.false_eq_true, ↓reduceIte]
            dsimp only [n, V] at hr_le hrn
            exact (buildCliqueCVCB_mem_iff (by omega) (by omega) (by omega)).symm
  · have hne : min n r ≠ r := by omega
    simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, noMatchedCVCB_not_mem, iff_false]
    rw [clique_mem_iff_idx]
    rintro ⟨S, hSc, _⟩
    have := Finset.card_le_univ S
    simp only [Fintype.card_fin] at this
    dsimp only [n, V] at hr_le
    omega

private theorem computableInPolyTime_graphIdxEdges_pair :
    ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        ((List.range p.1.2.length).filter fun j =>
          decide (p.2 < j) && p.1.1.adjBool (p.1.2.getD p.2 0) (p.1.2.getD j 0)).map
            fun j => (p.2, j))
      (encPair (encPair encGraph (encList encNat)) encUnary)
      (encList (encPair encUnary encUnary)) := by
  let encZ := encPair (encPair (encPair encGraph (encList encNat)) encUnary) encUnary
  have hG : ComputableInPolyTime (fun z : ((Graph × List ℕ) × ℕ) × ℕ => z.1.1.1) encZ encGraph := by
    fun_prop
  have hV : ComputableInPolyTime (fun z : ((Graph × List ℕ) × ℕ) × ℕ => z.1.1.2)
      encZ (encList encNat) := by fun_prop
  have hi : ComputableInPolyTime (fun z : ((Graph × List ℕ) × ℕ) × ℕ => z.1.2) encZ encUnary := by
    fun_prop
  have hj : ComputableInPolyTime (fun z : ((Graph × List ℕ) × ℕ) × ℕ => z.2) encZ encUnary := by
    fun_prop
  have htest : ComputableInPolyTime
      (fun z : ((Graph × List ℕ) × ℕ) × ℕ =>
        decide (z.1.2 < z.2) && z.1.1.1.adjBool (z.1.1.2.getD z.1.2 0) (z.1.1.2.getD z.2 0))
      encZ encBool := by
    have hlt := unary_lt' hi hj
    have hu := listGetDWithInput hV hi 0
    have hv := listGetDWithInput hV hj 0
    have hadj := Graph.computableInPolyTime_adjBool_comp hG hu hv
    exact bool_and.comp (hlt.prod hadj)
  have hfilt : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        (List.range p.1.2.length).filter fun j =>
          decide (p.2 < j) && p.1.1.adjBool (p.1.2.getD p.2 0) (p.1.2.getD j 0))
      (encPair (encPair encGraph (encList encNat)) encUnary) (encList encUnary) :=
    filterWithInput (encA := encUnary) (by fun_prop) htest
  exact mapWithInput (encA := encUnary) (encB := encPair encUnary encUnary) hfilt (by fun_prop)

private theorem computableInPolyTime_graphIdxEdges :
    ComputableInPolyTime graphIdxEdges encGraph (encList (encPair encUnary encUnary)) := by
  have hpair : ComputableInPolyTime (fun G : Graph => (G, G.distinctVertices))
      encGraph (encPair encGraph (encList encNat)) :=
    (ComputableInPolyTime.id' (encIn := encGraph)).prod Graph.computableInPolyTime_distinctVertices
  have hflat : ComputableInPolyTime
      (fun q : Graph × List ℕ =>
        (List.range q.2.length).flatMap fun i =>
          ((List.range q.2.length).filter fun j =>
            decide (i < j) && q.1.adjBool (q.2.getD i 0) (q.2.getD j 0)).map fun j => (i, j))
      (encPair encGraph (encList encNat)) (encList (encPair encUnary encUnary)) :=
    flatMapWithInput (encA := encUnary) (by fun_prop) computableInPolyTime_graphIdxEdges_pair
  have h := hflat.comp hpair
  convert h using 1
  funext G
  simp only [graphIdxEdges, Function.comp_def]

private theorem computableInPolyTime_choose2ListLen :
    ComputableInPolyTime choose2ListLen encUnary encUnary := by
  unfold choose2ListLen
  have hinner : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).filter fun j => decide (p.2 < j))
      (encPair encUnary encUnary) (encList encUnary) :=
    filterWithInput (encA := encUnary) (by fun_prop) (unary_lt' (by fun_prop) (by fun_prop))
  have hrange : ComputableInPolyTime List.range encUnary (encList encUnary) := by fun_prop
  have h := (length_list encUnary).comp
    (flatMapWithInput (encA := encUnary)
      (f := fun r i => (List.range r).filter fun j => decide (i < j)) hrange hinner)
  convert h using 1
  rfl

private theorem computableInPolyTime_cliqueCycleEdges :
    ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (List.range p.1).flatMap fun i =>
          (List.range p.2).flatMap fun q =>
            [(i * p.2 + q, i * p.2 + q),
             (i * p.2 + (if q + 1 < p.2 then q + 1 else 0), i * p.2 + q)])
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
  refine flatMapWithInput (encA := encUnary) (by fun_prop) ?_
  refine flatMapWithInput (encA := encUnary) (by fun_prop) ?_
  let encZ := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hM : ComputableInPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.1.1.2) encZ encUnary := by
    fun_prop
  have hi : ComputableInPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.1.2) encZ encUnary := by
    fun_prop
  have hq : ComputableInPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.2) encZ encUnary := by
    fun_prop
  have hiM := unary_mul' hi hM
  have hiMq := unary_to_binary.comp (unary_add' hiM hq)
  have he1 := hiMq.prod hiMq
  have hq1 := unary_add' hq (const 1)
  have hnext := ite (unary_lt' hq1 hM) hq1 (const 0)
  have he2 := (unary_to_binary.comp (unary_add' hiM hnext)).prod hiMq
  have h := (cons (encPair encNat encNat)).comp
    (he1.prod ((cons (encPair encNat encNat)).comp (he2.prod (const []))))
  convert h using 1
  funext z
  simp

private theorem computableInPolyTime_cliqueIncEdges :
    ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) =>
        p.2.zipIdx.flatMap fun q =>
          [(p.1 * (p.2.length + 1) + q.2, p.1 * (p.2.length + 1) + q.2),
           (q.1.1 * (p.2.length + 1), p.1 * (p.2.length + 1) + q.2),
           (q.1.2 * (p.2.length + 1), p.1 * (p.2.length + 1) + q.2)])
      (encPair encUnary (encList (encPair encUnary encUnary)))
      (encList (encPair encNat encNat)) := by
  let encP := encPair encUnary (encList (encPair encUnary encUnary))
  let encQ := encPair (encPair encUnary encUnary) encUnary
  let encZ := encPair encP encQ
  have hzip : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.2.zipIdx)
      encP (encList encQ) :=
    (zipIdx (encPair encUnary encUnary)).comp (snd encUnary (encList (encPair encUnary encUnary)))
  refine flatMapWithInput (encA := encQ) hzip ?_
  have hn : ComputableInPolyTime (fun z : (ℕ × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => z.1.1)
      encZ encUnary := (fst encUnary _).comp (fst encP encQ)
  have hE : ComputableInPolyTime (fun z : (ℕ × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => z.1.2)
      encZ (encList (encPair encUnary encUnary)) := (snd encUnary _).comp (fst encP encQ)
  have hM := unary_add' ((length_list (encPair encUnary encUnary)).comp hE) (const 1)
  have hidx : ComputableInPolyTime (fun z : (ℕ × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => z.2.2)
      encZ encUnary := (snd (encPair encUnary encUnary) encUnary).comp (snd encP encQ)
  have hu : ComputableInPolyTime (fun z : (ℕ × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => z.2.1.1)
      encZ encUnary :=
    (fst encUnary encUnary).comp ((fst (encPair encUnary encUnary) encUnary).comp (snd encP encQ))
  have hv : ComputableInPolyTime (fun z : (ℕ × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => z.2.1.2)
      encZ encUnary :=
    (snd encUnary encUnary).comp ((fst (encPair encUnary encUnary) encUnary).comp (snd encP encQ))
  have hdst := unary_to_binary.comp (unary_add' (unary_mul' hn hM) hidx)
  have he1 := hdst.prod hdst
  have he2 := (unary_to_binary.comp (unary_mul' hu hM)).prod hdst
  have he3 := (unary_to_binary.comp (unary_mul' hv hM)).prod hdst
  have h := (cons (encPair encNat encNat)).comp
    (he1.prod ((cons (encPair encNat encNat)).comp
      (he2.prod ((cons (encPair encNat encNat)).comp (he3.prod (const []))))))
  convert h using 1
  funext z
  simp

private theorem computableInPolyTime_buildCliqueCVCB :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => buildCliqueCVCB p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary)
        (encList (encPair encUnary encUnary)))
      encMinCVCBInstance := by
  let encP := encPair (encPair (encPair encUnary encUnary) encUnary)
    (encList (encPair encUnary encUnary))
  have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => p.1.1.1)
      encP encUnary := by fun_prop
  have hr : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => p.1.1.2)
      encP encUnary := by fun_prop
  have hch : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => p.1.2)
      encP encUnary := by fun_prop
  have hE : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => p.2)
      encP (encList (encPair encUnary encUnary)) := by fun_prop
  have hmE := (length_list (encPair encUnary encUnary)).comp hE
  have hM := unary_add' hmE (const 1)
  have hN := unary_add' (unary_mul' hn hM) hmE
  have hverts := computableInPolyTime_rangeNat.comp hN
  have hcyc := computableInPolyTime_cliqueCycleEdges.comp (hn.prod hM)
  have hinc := computableInPolyTime_cliqueIncEdges.comp (hn.prod hE)
  have hedges := (listAppend (encPair encNat encNat)).comp (hcyc.prod hinc)
  have hkU := unary_add' (unary_mul' hr hM) hch
  have hk := unary_to_binary.comp hkU
  have hl := unary_to_binary.comp (unary_sub' hN hkU)
  have h := encMinCVCBInstance_mk_polyTime
    (encBipartiteGraph_mk_polyTime hverts hverts hedges) hk hl
  convert h using 1
  funext p
  simp only [buildCliqueCVCB, Function.comp_def]

private def cliquePost (p : ((ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × ℕ)) : MinCVCBInstance :=
  if decide (p.1.1.2 = p.1.2.2) then
    if p.1.1.2 == 0 then yesMatchedCVCB
    else if p.1.1.2 == 1 then
      if decide (0 < p.1.1.1) then yesMatchedCVCB else noMatchedCVCB
    else if p.1.1.2 == p.1.1.1 then
      if p.2.length == p.1.2.1 then yesMatchedCVCB else noMatchedCVCB
    else if decide (p.2.length < p.1.2.1) then noMatchedCVCB
    else buildCliqueCVCB p.1.1.1 p.1.1.2 p.1.2.1 p.2
  else noMatchedCVCB

private theorem computableInPolyTime_cliquePost :
    ComputableInPolyTime cliquePost
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encNat))
        (encList (encPair encUnary encUnary)))
      encMinCVCBInstance := by
  let encP := encPair (encPair (encPair encUnary encUnary) (encPair encUnary encNat))
    (encList (encPair encUnary encUnary))
  have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × ℕ) => p.1.1.1)
      encP encUnary := by fun_prop
  have hr : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × ℕ) => p.1.1.2)
      encP encUnary := by fun_prop
  have hch : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × ℕ) => p.1.2.1)
      encP encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × ℕ) => p.1.2.2)
      encP encNat := by fun_prop
  have hE : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × ℕ) => p.2)
      encP (encList (encPair encUnary encUnary)) := by fun_prop
  have hmE : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × ℕ) => p.2.length)
      encP encUnary := (length_list (encPair encUnary encUnary)).comp hE
  have hbuild := computableInPolyTime_buildCliqueCVCB.comp (((hn.prod hr).prod hch).prod hE)
  have h := ite ((unary_to_binary.comp hr).decide_eq' hm)
    (ite (unary_beq hr (const 0)) (const yesMatchedCVCB)
      (ite (unary_beq hr (const 1))
        (ite (unary_lt' (const 0) hn) (const yesMatchedCVCB) (const noMatchedCVCB))
        (ite (unary_beq hr hn)
          (ite (unary_beq hmE hch) (const yesMatchedCVCB) (const noMatchedCVCB))
          (ite (unary_lt' hmE hch) (const noMatchedCVCB) hbuild))))
    (const noMatchedCVCB)
  convert h using 1
  funext p
  simp only [cliquePost, Function.comp_def]

theorem computableInPolyTime_cliqueToMatchedMinCVCB :
    ComputableInPolyTime cliqueToMatchedMinCVCB encCliqueInstance encMinCVCBInstance := by
  have hn : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices.length)
      encCliqueInstance encUnary := by fun_prop
  have hrCap : ComputableInPolyTime
      (fun x : CliqueInstance =>
        Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length (encNat x.m).reverse)
      encCliqueInstance encUnary :=
    bitsBoundedBinaryValueWithInput hn (bitsReverse.comp (encoding_comp (by fun_prop)))
  have hch := computableInPolyTime_choose2ListLen.comp hrCap
  have hm : ComputableInPolyTime (fun x : CliqueInstance => x.m) encCliqueInstance encNat := by
    fun_prop
  have hG : ComputableInPolyTime (fun x : CliqueInstance => x.graph)
      encCliqueInstance encGraph := by fun_prop
  have hE := computableInPolyTime_graphIdxEdges.comp hG
  have hpre := ((hn.prod hrCap).prod (hch.prod hm)).prod hE
  have hcomp := computableInPolyTime_cliquePost.comp hpre
  convert hcomp using 1
  funext x
  simp only [cliqueToMatchedMinCVCB, cliquePost, Function.comp_def]

/-- Every instance produced by `cliqueToMatchedMinCVCB` has canonical vertex lists `List.range N`
and an explicit diagonal perfect matching `(p, p)` for all `p < N`. -/
theorem cliqueToMatchedMinCVCB_diag (x : CliqueInstance) :
    ∃ N, (cliqueToMatchedMinCVCB x).graph.leftVerts = List.range N ∧
      (cliqueToMatchedMinCVCB x).graph.rightVerts = List.range N ∧
      ∀ p < N, (p, p) ∈ (cliqueToMatchedMinCVCB x).graph.edges := by
  unfold cliqueToMatchedMinCVCB
  dsimp only
  split_ifs
  all_goals
    first
    | exact ⟨2, by decide, by decide, fun p hp => by
        simp only [yesMatchedCVCB, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        omega⟩
    | exact ⟨2, by decide, by decide, fun p hp => by
        simp only [noMatchedCVCB, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        omega⟩
    | refine ⟨x.graph.distinctVertices.length * ((graphIdxEdges x.graph).length + 1) +
        (graphIdxEdges x.graph).length, rfl, rfl, fun p hp => ?_⟩
      set E := graphIdxEdges x.graph
      set M := E.length + 1
      set n := x.graph.distinctVertices.length
      simp only [buildCliqueCVCB, List.mem_append]
      by_cases hlt : p < n * M
      · left
        simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
        refine ⟨p / M, Nat.div_lt_of_lt_mul (by rwa [mul_comm]), p % M,
          Nat.mod_lt p (Nat.succ_pos _), Or.inl ?_⟩
        have := Nat.div_add_mod p M; rw [mul_comm] at this
        dsimp only [M] at this ⊢
        exact Prod.ext (by omega) (by omega)
      · right
        have he : p - n * M < E.length := by omega
        have hpeq : n * (E.length + 1) + (p - n * M) = p := by
          dsimp only [M] at hlt ⊢; omega
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        refine ⟨(E[p - n * M]'he, p - n * M), ?_, Or.inl (Prod.ext hpeq.symm hpeq.symm)⟩
        have hget := List.getElem_zipIdx (l := E) (j := 0) (i := p - n * M) (h := by simpa using he)
        rw [Nat.zero_add] at hget
        rw [← hget]
        exact List.getElem_mem _

/-- `Clique` reduces in polynomial time to `MatchedMinCVCB` (Corollary 5.1). -/
theorem polyTimeReducible_clique_matchedMinCVCB :
    PolyTimeReducible encCliqueInstance encMinCVCBInstance Clique MatchedMinCVCB :=
  ⟨cliqueToMatchedMinCVCB, computableInPolyTime_cliqueToMatchedMinCVCB,
    cliqueToMatchedMinCVCB_mem_iff⟩

/-- **Corollary 5.1** (`main.tex:1059`): `Min-CVCB` is NP-hard even on matched bipartite graphs. -/
theorem corollary_5_1_matchedMinCVCB_npHard :
    NPHard encMinCVCBInstance MatchedMinCVCB :=
  Clique_npHard.trans polyTimeReducible_clique_matchedMinCVCB

/-- **Chen–Kanj (2003), Theorem 3.1** (`main.tex:1057`): `Min-CVCB` is NP-hard. -/
theorem minCVCB_npHard : NPHard encMinCVCBInstance MinCVCB := by
  refine Clique_npHard.trans ⟨cliqueToMatchedMinCVCB, computableInPolyTime_cliqueToMatchedMinCVCB,
    fun x => (cliqueToMatchedMinCVCB_mem_iff x).trans ?_⟩
  constructor
  · exact fun h => h.2
  · intro h
    obtain ⟨N, hL, hR, hdiag⟩ := cliqueToMatchedMinCVCB_diag x
    refine ⟨⟨Equiv.subtypeEquivRight fun _ => by rw [hL, hR], fun a => ?_⟩, h⟩
    exact hdiag a.1 (List.mem_range.mp (hL ▸ a.2))

end Papers.arxiv_2303_07290
