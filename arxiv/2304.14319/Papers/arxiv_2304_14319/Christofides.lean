module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hahn, Michalis Xefteris, "The
   Covering Canadian Traveller Problem Revisited", arXiv:2304.14319,
   https://arxiv.org/abs/2304.14319. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Euler.Circuit
public import CslibFrontier.Algorithms.Lean.Kruskal.Basic
public import CslibFrontier.Algorithms.Lean.TSP.Christofides
public import CslibFrontier.Algorithms.Lean.VertexCover.Matching
public import Papers.arxiv_2304_14319.Defs
import CslibFrontier.Algorithms.Lean.Euler.Handshake
import CslibFrontier.Algorithms.Lean.TSP.PerfectMatching
import Mathlib.Tactic.Linarith

/-!
# Real-Weighted Christofides `3/2`-Approximation for Metric TSP

This module formalizes Christofides' 5-step `3/2`-approximation algorithm for metric TSP over
nonnegative real edge weights `ℝ`, following Section 3 (Preliminaries) of Niklas Hahn and
Michalis Xefteris, *The Covering Canadian Traveller Problem Revisited* (`arXiv:2304.14319`), and
building directly on `CslibFrontier.Algorithms.Lean.Kruskal.Basic`,
`CslibFrontier.Algorithms.Lean.Euler.Circuit`, `CslibFrontier.Algorithms.Lean.Euler.Handshake`,
and `CslibFrontier.Algorithms.Lean.TSP.Christofides`:

* `IsChristofidesTour`: predicate characterizing any Hamiltonian tour obtained from a minimum
  spanning tree `T`, a minimum-weight perfect matching `PM` on `oddVertices T`, and shortcutting
  an Eulerian circuit of `T ⊎ PM` starting at `s` by skipping repeated vertices.
* `tourCost_le_three_halves_opt_of_isChristofidesTour`: every `IsChristofidesTour` achieves cost
  at most `(3 / 2) * optTourCost (⊤) M.edgeWeight s`.
* `christofidesAlg`: explicit deterministic `MetricTSPAlg` proved to satisfy `IsChristofidesTour`
  and `IsApprox (3 / 2)`.
-/

public section

namespace Papers.arxiv_2304_14319

open SimpleGraph Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.Lean.Euler
  Cslib.Algorithms.Lean.TSP Cslib.Algorithms.Lean.VertexCover Cslib.DataStructure
  Cslib.DataStructure.DisjointSet

/-! ### Complete weighted edge list and matching cost over `ℝ` -/

/-- The list of all directed edges `(i, j)` of the complete graph on `Fin n` weighted by
`M.cost i j`. -/
@[expose] def completeEdgesReal {n : ℕ} (M : CompleteMetricGraph (Fin n)) :
    List (WeightedEdge n ℝ) :=
  (List.finRange n).flatMap fun i ↦ (List.finRange n).map fun j ↦ ⟨i, j, M.cost i j⟩

theorem mem_completeEdgesReal {n : ℕ} {M : CompleteMetricGraph (Fin n)} {e : WeightedEdge n ℝ} :
    e ∈ completeEdgesReal M ↔ e.weight = M.cost e.u e.v := by
  cases e with
  | mk u v w => simp [completeEdgesReal, eq_comm]

/-- Total weight of a matching `PM` (list of edges) under metric cost `M.cost`. -/
@[expose] def matchingCost {n : ℕ} (M : CompleteMetricGraph (Fin n))
    (PM : List (Fin n × Fin n)) : ℝ :=
  (PM.map fun e ↦ M.cost e.1 e.2).sum

theorem matchingCost_nil {n : ℕ} (M : CompleteMetricGraph (Fin n)) :
    matchingCost M [] = 0 :=
  rfl

theorem matchingCost_cons {n : ℕ} (M : CompleteMetricGraph (Fin n))
    (e : Fin n × Fin n) (PM : List (Fin n × Fin n)) :
    matchingCost M (e :: PM) = M.cost e.1 e.2 + matchingCost M PM :=
  rfl

theorem matchingCost_nonneg {n : ℕ} (M : CompleteMetricGraph (Fin n))
    (PM : List (Fin n × Fin n)) : 0 ≤ matchingCost M PM := by
  refine List.sum_nonneg ?_
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨e, -, rfl⟩ := hx
  exact M.cost_nonneg _ _

/-! ### First-visit deduplication (skipping repeated vertices) -/

/-- Keep the first occurrence of each element in `l` (preserving order of first appearance). -/
@[expose] def dedupFirst {α : Type*} [DecidableEq α] (l : List α) : List α :=
  l.reverse.dedup.reverse

theorem dedupFirst_nodup {α : Type*} [DecidableEq α] (l : List α) : (dedupFirst l).Nodup :=
  List.nodup_reverse.mpr (List.nodup_dedup _)

theorem mem_dedupFirst {α : Type*} [DecidableEq α] {l : List α} {x : α} :
    x ∈ dedupFirst l ↔ x ∈ l := by
  simp [dedupFirst]

theorem dedupFirst_sublist {α : Type*} [DecidableEq α] (l : List α) :
    (dedupFirst l).Sublist l := by
  have h : l.reverse.dedup.Sublist l.reverse := List.dedup_sublist _
  simpa [dedupFirst] using h.reverse

private theorem exists_dedup_append_singleton {α : Type*} [DecidableEq α]
    (l : List α) (a : α) : ∃ l', (l ++ [a]).dedup = l' ++ [a] := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons x l ih =>
    obtain ⟨l', hl'⟩ := ih
    rw [List.cons_append]
    by_cases hx : x ∈ l ++ [a]
    · rw [List.dedup_cons_of_mem hx]
      exact ⟨l', hl'⟩
    · rw [List.dedup_cons_of_notMem hx, hl']
      exact ⟨x :: l', rfl⟩

theorem dedupFirst_head {α : Type*} [DecidableEq α] {l : List α} {a : α}
    (hl : l.head? = some a) : (dedupFirst l).head? = some a := by
  cases l with
  | nil => simp at hl
  | cons x r =>
    simp only [List.head?_cons, Option.some.injEq] at hl
    subst hl
    obtain ⟨l', hl'⟩ := exists_dedup_append_singleton r.reverse x
    simp [dedupFirst, List.reverse_cons, hl']

theorem dedupFirst_eq_self_of_nodup {α : Type*} [DecidableEq α] {l : List α} (h : l.Nodup) :
    dedupFirst l = l := by
  simp [dedupFirst, (List.nodup_reverse.mpr h).dedup]

/-! ### MST lower bound over `ℝ` -/

private theorem rel_eq_true_of_numComponents_eq_one_real {n : ℕ} {p : Partition n}
    (hp : p.numComponents = 1) (x y : Fin n) : p.rel x y = true := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hp
  exact Partition.classOf_eq_iff.mp
    ((Finset.mem_singleton.mp (hc ▸ p.classOf_mem_components x)).trans
      (Finset.mem_singleton.mp (hc ▸ p.classOf_mem_components y)).symm)

theorem numComponents_edgePartition_completeEdgesReal {n : ℕ}
    (M : CompleteMetricGraph (Fin n)) (hn : 0 < n) :
    (edgePartition (completeEdgesReal M)).numComponents = 1 := by
  set p := edgePartition (completeEdgesReal M)
  have hcomp : p.components = {p.classOf ⟨0, hn⟩} := by
    ext c
    simp only [Partition.mem_components, Finset.mem_singleton]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ Partition.classOf_eq_iff.mpr
      ((rel_edgePartition_iff_eqvGen _ x _).mpr
        (.rel _ _ ⟨⟨x, _, M.cost x _⟩, mem_completeEdgesReal.mpr rfl, rfl, rfl⟩)),
      fun h ↦ ⟨_, h.symm⟩⟩
  rw [Partition.numComponents, hcomp, Finset.card_singleton]

theorem eqvGen_kruskalEdges_completeEdgesReal {n : ℕ} (M : CompleteMetricGraph (Fin n))
    (a b : Fin n) :
    Relation.EqvGen
      (fun x y ↦ ∃ e ∈ kruskalEdges (completeEdgesReal M), x = e.u ∧ y = e.v) a b := by
  classical
  rw [← rel_edgePartition_iff_eqvGen, edgePartition_kruskalEdges, rel_edgePartition_iff_eqvGen]
  exact .rel _ _ ⟨⟨a, b, M.cost a b⟩, mem_completeEdgesReal.mpr rfl, rfl, rfl⟩

private theorem eqvGen_getElem_zero_real {α : Type*} {R : α → α → Prop} {q : List α}
    (hR : ∀ i (h : i + 1 < q.length), R q[i] q[i + 1]) (h0 : 0 < q.length) (i : ℕ)
    (hi : i < q.length) : Relation.EqvGen R (q[0]'h0) (q[i]'hi) := by
  induction i with
  | zero => exact .refl _
  | succ i ih => exact .trans _ _ _ (ih (by omega)) (.rel _ _ (hR i hi))

/-- Any minimum spanning tree of the complete metric graph weighs at most any Hamiltonian tour. -/
theorem totalWeight_mst_le_tourCost {n : ℕ} (M : CompleteMetricGraph (Fin n))
    {T : List (WeightedEdge n ℝ)} (hT : IsMinSpanningTree (completeEdgesReal M) T)
    {q : List (Fin n)} (hq : q.Nodup) (hcov : ∀ x, x ∈ q) :
    totalWeight T ≤ tourCost M q := by
  classical
  set H : List (WeightedEdge n ℝ) :=
    (q.zip (q.rotate 1)).map fun p ↦ ⟨p.1, p.2, M.cost p.1 p.2⟩ with hH
  have hHw : totalWeight H = tourCost M q := by
    rw [tourCost_eq_sum_zip]
    simp only [totalWeight, hH, List.map_map]
    rfl
  have hHnd : H.Nodup := by
    have hmap : H.map WeightedEdge.u = q := by
      simp only [hH, List.map_map]
      exact List.map_fst_zip (by simp)
    exact List.Nodup.of_map _ (hmap ▸ hq)
  have hHsub : H.Subperm (completeEdgesReal M) :=
    hHnd.subperm fun e he ↦ by
      rw [hH, List.mem_map] at he
      obtain ⟨p, -, rfl⟩ := he
      exact mem_completeEdgesReal.mpr rfl
  have hconn : ∀ x y : Fin n, Relation.EqvGen (fun a b ↦ ∃ e ∈ H, a = e.u ∧ b = e.v) x y := by
    intro x y
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hcov x)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hcov y)
    have h0 : 0 < q.length := by omega
    have hR : ∀ k (hk : k + 1 < q.length), ∃ e ∈ H, q[k] = e.u ∧ q[k + 1] = e.v := by
      intro k hk
      refine ⟨H[k]'(by simp [hH]; omega), List.getElem_mem _, ?_, ?_⟩
      · simp [hH]
      · simp [hH, List.getElem_rotate, Nat.mod_eq_of_lt hk]
    exact .trans _ _ _ (.symm _ _ (eqvGen_getElem_zero_real hR h0 i hi))
      (eqvGen_getElem_zero_real hR h0 j hj)
  have hpart : edgePartition H = edgePartition (completeEdgesReal M) := by
    ext x y
    rw [(rel_edgePartition_iff_eqvGen _ x y).mpr (hconn x y),
      (rel_edgePartition_iff_eqvGen _ x y).mpr
        (.rel _ _ ⟨⟨x, y, M.cost x y⟩, mem_completeEdgesReal.mpr rfl, rfl, rfl⟩)]
  have hkruskal_st : IsSpanningTree (completeEdgesReal M) (kruskalEdges H) := by
    have hn : 0 < n := by
      cases n with
      | zero => exact absurd hT.1.2.2 (by simp)
      | succ _ => exact Nat.succ_pos _
    refine ⟨(kruskalEdges_subperm H).trans hHsub, kruskalEdges_isAcyclic H, ?_⟩
    rw [edgePartition_kruskalEdges, hpart]
    exact numComponents_edgePartition_completeEdgesReal M hn
  calc totalWeight T ≤ totalWeight (kruskalEdges H) := hT.2 _ hkruskal_st
    _ ≤ totalWeight H := totalWeight_kruskalEdges_le H fun e he ↦ by
        rw [hH, List.mem_map] at he
        obtain ⟨p, -, rfl⟩ := he
        exact M.cost_nonneg _ _
    _ = tourCost M q := hHw

/-! ### Minimum-weight perfect matching bound over `ℝ` -/

private def pairUpReal {α : Type*} : List α → List (α × α)
  | a :: b :: l => (a, b) :: pairUpReal l
  | _ => []

private theorem endpoints_pairUpReal {α : Type*} :
    ∀ {l : List α}, Even l.length → endpoints (pairUpReal l) = l
  | [], _ => rfl
  | [_], h => absurd h (by simp)
  | a :: b :: l, ⟨k, hk⟩ => by
    have hl : Even l.length := ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩
    simp only [pairUpReal, endpoints, endpoints_pairUpReal hl]

private theorem sum_pairUpReal_add {n : ℕ} (M : CompleteMetricGraph (Fin n)) :
    ∀ (x z : Fin n) (L : List (Fin n)), Odd L.length →
      matchingCost M (pairUpReal (x :: L)) + matchingCost M (pairUpReal (L ++ [z])) =
        (List.zipWith M.cost (x :: L) (L ++ [z])).sum
  | _, _, [], h => absurd h (by simp)
  | _, _, [_], _ => by simp [pairUpReal, matchingCost]
  | x, z, b :: c :: L, ⟨k, hk⟩ => by
    have ih := sum_pairUpReal_add M c z L ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩
    simp only [pairUpReal, List.cons_append, matchingCost, List.map_cons, List.sum_cons,
      List.zipWith_cons_cons] at ih ⊢
    linarith

/-- Any minimum-weight perfect matching on `O` costs at most half of any closed tour without
repetitions visiting every vertex of `O`. -/
theorem two_mul_matchingCost_le_tourCost {n : ℕ} (M : CompleteMetricGraph (Fin n))
    {O : List (Fin n)} (hO : O.Nodup) {PM : List (Fin n × Fin n)} (hPM : (endpoints PM).Perm O)
    (hmin : ∀ PM' : List (Fin n × Fin n), (endpoints PM').Perm O →
      matchingCost M PM ≤ matchingCost M PM')
    {q : List (Fin n)} (hq : q.Nodup) (hOq : ∀ x ∈ O, x ∈ q) :
    2 * matchingCost M PM ≤ tourCost M q := by
  have hrq : (q.filter (· ∈ O)).Sublist q := List.filter_sublist
  have hrO : (q.filter (· ∈ O)).Perm O :=
    (List.perm_ext_iff_of_nodup (hrq.nodup hq) hO).mpr fun x ↦ by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hOq x h, h⟩⟩
  have hlen : Even (q.filter (· ∈ O)).length := by
    rw [hrO.length_eq, ← hPM.length_eq, length_endpoints]
    exact even_two_mul _
  refine le_trans ?_ (tourCost_le_of_sublist M hrq)
  generalize q.filter (· ∈ O) = r at hrO hlen
  cases r with
  | nil =>
    have hle := hmin [] hrO
    have hnn := matchingCost_nonneg M PM
    simp only [matchingCost_nil] at hle
    rw [tourCost_nil]
    linarith
  | cons a L =>
    have hodd : Odd L.length := by
      rw [List.length_cons] at hlen
      exact Nat.odd_iff.mpr (by obtain ⟨k, hk⟩ := hlen; omega)
    have h1 := hmin _ (by rw [endpoints_pairUpReal hlen]; exact hrO)
    have h2 := hmin (pairUpReal (L ++ [a])) (by
      rw [endpoints_pairUpReal (by simpa [Nat.even_add_one] using hodd)]
      exact (List.perm_append_singleton a L).trans hrO)
    have hsplit := sum_pairUpReal_add M a a L hodd
    have hcyc : tourCost M (a :: L) = (List.zipWith M.cost (a :: L) (L ++ [a])).sum :=
      tourCost_cons_eq_sum_zipWith M a L
    linarith

/-- Minimum-by-key selector on a nonempty list of real-valued candidates. -/
private noncomputable def argminReal {α : Type*} (f : α → ℝ) (d : α) : List α → α
  | [] => d
  | [x] => x
  | x :: y :: rest => by
    classical
    let m := argminReal f d (y :: rest)
    exact if f x ≤ f m then x else m

private theorem argminReal_mem {α : Type*} (f : α → ℝ) (d : α) :
    ∀ {l : List α}, l ≠ [] → argminReal f d l ∈ l
  | [], h => absurd rfl h
  | [x], _ => List.mem_singleton_self x
  | x :: y :: rest, _ => by
    classical
    unfold argminReal
    dsimp only
    split_ifs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (argminReal_mem f d (List.cons_ne_nil y rest))

private theorem argminReal_le {α : Type*} (f : α → ℝ) (d : α) :
    ∀ {l : List α} {x : α}, x ∈ l → f (argminReal f d l) ≤ f x
  | [], _, h => nomatch h
  | [a], x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact le_rfl
  | a :: b :: rest, x, hx => by
    classical
    unfold argminReal
    dsimp only
    set m := argminReal f d (b :: rest)
    have ih : ∀ z ∈ b :: rest, f m ≤ f z := fun _ hz ↦ argminReal_le f d hz
    rcases List.mem_cons.mp hx with rfl | hx'
    · split_ifs with h
      · exact le_rfl
      · push Not at h; exact h.le
    · split_ifs with h
      · exact h.trans (ih x hx')
      · exact ih x hx'

/-- Exhaustive minimum-weight perfect matching over `ℝ` (matching
`Cslib.Algorithms.Lean.TSP.minPerfectMatching` on `ℝ` weights). -/
noncomputable def minPerfectMatchingReal {n : ℕ} (M : CompleteMetricGraph (Fin n)) :
    (fuel : ℕ) → List (Fin n) → List (Fin n × Fin n)
  | 0, _ => []
  | _, [] => []
  | k + 1, a :: L =>
    argminReal (matchingCost M) []
      (L.map fun b ↦ (a, b) :: minPerfectMatchingReal M k (L.erase b))

theorem endpoints_minPerfectMatchingReal_perm {n : ℕ} (M : CompleteMetricGraph (Fin n)) :
    ∀ {k : ℕ} {O : List (Fin n)}, O.length ≤ 2 * k → Even O.length →
      (endpoints (minPerfectMatchingReal M k O)).Perm O
  | 0, O, hk, _ => by
    rw [List.eq_nil_of_length_eq_zero (by omega : O.length = 0)]; exact List.Perm.refl _
  | k + 1, [], _, _ => List.Perm.refl _
  | k + 1, a :: L, hk, heven => by
    have hL : L ≠ [] := by
      intro hnil
      simp only [hnil, List.length_singleton] at heven
      exact absurd heven (by decide)
    have hmem := argminReal_mem (matchingCost M) []
      (l := L.map fun b ↦ (a, b) :: minPerfectMatchingReal M k (L.erase b)) (by simpa using hL)
    obtain ⟨b, hb, hPM⟩ := List.mem_map.mp hmem
    change (endpoints (argminReal (matchingCost M) [] _)).Perm (a :: L)
    rw [← hPM]
    have hlen := List.length_erase_add_one hb
    obtain ⟨j, hj⟩ := heven
    have ih := endpoints_minPerfectMatchingReal_perm M (k := k) (O := L.erase b)
      (by simp only [List.length_cons] at hk; omega)
      ⟨j - 1, by simp only [List.length_cons] at hj; omega⟩
    exact ((ih.cons b).trans (List.perm_cons_erase hb).symm).cons a

private theorem exists_perm_cons_cons_real {n : ℕ} (M : CompleteMetricGraph (Fin n))
    {PM : List (Fin n × Fin n)} {a : Fin n} (ha : a ∈ endpoints PM) :
    ∃ b N, (endpoints PM).Perm (a :: b :: endpoints N) ∧
      matchingCost M PM = M.cost a b + matchingCost M N := by
  obtain ⟨e, he, hae⟩ := mem_endpoints.mp ha
  obtain ⟨M₁, M₂, rfl⟩ := List.append_of_mem he
  have hperm : (endpoints (M₁ ++ e :: M₂)).Perm (e.1 :: e.2 :: endpoints (M₁ ++ M₂)) := by
    rw [endpoints_append, endpoints_append, endpoints]
    exact List.perm_middle.trans (List.perm_middle.cons _)
  have hw : matchingCost M (M₁ ++ e :: M₂) = M.cost e.1 e.2 + matchingCost M (M₁ ++ M₂) := by
    simp only [matchingCost, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    ring
  rcases hae with rfl | rfl
  · exact ⟨e.2, M₁ ++ M₂, hperm, hw⟩
  · exact ⟨e.1, M₁ ++ M₂, hperm.trans (List.Perm.swap _ _ _), by rw [hw, M.cost_symm]⟩

theorem matchingCost_minPerfectMatchingReal_le {n : ℕ} (M : CompleteMetricGraph (Fin n)) :
    ∀ {k : ℕ} {O : List (Fin n)}, O.length ≤ 2 * k →
      ∀ {PM : List (Fin n × Fin n)}, (endpoints PM).Perm O →
        matchingCost M (minPerfectMatchingReal M k O) ≤ matchingCost M PM
  | 0, O, hk, PM, _ => by
    simp only [minPerfectMatchingReal, matchingCost_nil]
    exact matchingCost_nonneg M PM
  | k + 1, [], _, PM, _ => by
    simp only [minPerfectMatchingReal, matchingCost_nil]
    exact matchingCost_nonneg M PM
  | k + 1, a :: L, hk, PM, hPM => by
    obtain ⟨b, N, hperm, hw⟩ :=
      exists_perm_cons_cons_real M (hPM.symm.subset List.mem_cons_self)
    have hbN : (b :: endpoints N).Perm L := (hperm.symm.trans hPM).cons_inv
    have hb : b ∈ L := hbN.subset List.mem_cons_self
    have hlen := List.length_erase_add_one hb
    have hih := matchingCost_minPerfectMatchingReal_le M (k := k) (O := L.erase b)
      (by simp only [List.length_cons] at hk; omega)
      ((hbN.trans (List.perm_cons_erase hb)).cons_inv)
    have hle := argminReal_le (matchingCost M) []
      (List.mem_map_of_mem (f := fun b ↦ (a, b) :: minPerfectMatchingReal M k (L.erase b)) hb)
    simp only [matchingCost_cons] at hle
    change matchingCost M (argminReal (matchingCost M) [] _) ≤ _
    linarith

/-! ### Euler circuit shortcutting over `ℝ` -/

private theorem tourCost_cons_eq_sum_consecutivePairs {n : ℕ} (M : CompleteMetricGraph (Fin n))
    (a : Fin n) (L : List (Fin n)) :
    tourCost M (a :: L) = ((a :: L ++ [a]).consecutivePairs.map fun e ↦ M.cost e.1 e.2).sum := by
  have hz := List.zip_append (r₁ := [a]) (r₂ := ([] : List (Fin n)))
    (show (a :: L).length = (L ++ [a]).length by simp)
  rw [List.append_nil, List.zip_nil_right, List.append_nil] at hz
  have ht : (a :: L ++ [a]).tail = L ++ [a] := rfl
  rw [tourCost_cons_eq_sum_zipWith, ← List.map_uncurry_zip_eq_zipWith, List.consecutivePairs, ht,
    hz]
  rfl

/-- Any sublist `P` of `w.dropLast` (where `w` is an Euler circuit of a nonempty multigraph `H`)
has `tourCost M P` at most the total edge weight of `H`. -/
theorem tourCost_le_of_isEulerCircuit_sublist {n : ℕ} (M : CompleteMetricGraph (Fin n))
    {H : List (Fin n × Fin n)} {s : Fin n} {w : List (Fin n)}
    (hw : IsEulerCircuit H s w) (hH : H ≠ []) {P : List (Fin n)} (hP : P.Sublist w.dropLast) :
    tourCost M P ≤ (H.map fun e ↦ M.cost e.1 e.2).sum := by
  rw [← sum_map_consecutivePairs_eq M.cost_symm hw]
  obtain ⟨w', rfl⟩ := List.head?_eq_some_iff.mp hw.head
  obtain ⟨R, rfl⟩ : ∃ R, w' = R ++ [s] := by
    cases w' with
    | nil =>
      have hp := hw.perm
      simp only [List.consecutivePairs_singleton, List.map_nil] at hp
      exact absurd (List.map_eq_nil_iff.mp hp.symm.eq_nil) hH
    | cons b w' => exact List.getLast?_eq_some_iff.mp (List.getLast?_cons_cons ▸ hw.getLast)
  have hdrop : (s :: (R ++ [s])).dropLast = s :: R := by
    rw [← List.cons_append, List.dropLast_append_of_ne_nil (by simp),
      List.dropLast_singleton, List.append_nil]
  rw [hdrop] at hP
  calc tourCost M P ≤ tourCost M (s :: R) := tourCost_le_of_sublist M hP
    _ = ((s :: R ++ [s]).consecutivePairs.map fun e ↦ M.cost e.1 e.2).sum :=
        tourCost_cons_eq_sum_consecutivePairs M s R

/-! ### Christofides' `3/2`-approximation theorem -/

/-- Predicate characterizing any Hamiltonian tour `P` starting at `s` produced by Christofides'
5-step algorithm on a complete metric graph `M`: there exist a minimum spanning tree `T` of `M`,
a minimum-weight perfect matching `PM` on the odd-degree vertices of `T`, and an Eulerian circuit
`w` of `T ⊎ PM` starting at `s` such that `P` is obtained by shortcutting `w` (skipping repeated
vertices, so `P.Sublist w.dropLast`), or `n ≤ 1`. -/
@[expose] def IsChristofidesTour {n : ℕ} (M : CompleteMetricGraph (Fin n)) (s : Fin n)
    (P : List (Fin n)) : Prop :=
  IsHamiltonianTour s P ∧
  (n ≤ 1 ∨
    ∃ (T : List (WeightedEdge n ℝ)) (PM : List (Fin n × Fin n)) (w : List (Fin n)),
      IsMinSpanningTree (completeEdgesReal M) T ∧
      (endpoints PM).Perm (oddVertices T) ∧
      (∀ PM' : List (Fin n × Fin n), (endpoints PM').Perm (oddVertices T) →
        matchingCost M PM ≤ matchingCost M PM') ∧
      IsEulerCircuit (T.map WeightedEdge.endpoints ++ PM) s w ∧
      P.Sublist w.dropLast)

private theorem eq_of_perm_singleton {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂)
    (hl : l₂.length ≤ 1) : l₁ = l₂ := by
  match l₂, h, hl with
  | [], h, _ => exact h.eq_nil
  | [_], h, _ => exact List.perm_singleton.mp h
  | _ :: _ :: _, _, hl => simp at hl

/-- **Christofides' `3/2`-approximation bound** (for any valid Christofides tour):
`2 * tourCost M P ≤ 3 * tourCost M q` for every Hamiltonian tour `q`. -/
theorem two_mul_tourCost_le_three_mul_of_isChristofidesTour {n : ℕ}
    (M : CompleteMetricGraph (Fin n)) {s : Fin n} {P : List (Fin n)}
    (hC : IsChristofidesTour M s P) {q : List (Fin n)} (hq : q.Nodup) (hcov : ∀ x, x ∈ q) :
    2 * tourCost M P ≤ 3 * tourCost M q := by
  obtain ⟨⟨hPnd, hPcov, -⟩, hn1 | ⟨T, PM, w, hT, hPM, hmin, hw, hsub⟩⟩ := hC
  · have hPperm : P.Perm (List.finRange n) :=
      (List.perm_ext_iff_of_nodup hPnd (List.nodup_finRange n)).mpr (by simp [hPcov])
    have hqperm : q.Perm (List.finRange n) :=
      (List.perm_ext_iff_of_nodup hq (List.nodup_finRange n)).mpr (by simp [hcov])
    have heq : P = q := by
      rw [eq_of_perm_singleton hPperm (by simp; omega),
        eq_of_perm_singleton hqperm (by simp; omega)]
    rw [heq]
    linarith [tourCost_nonneg M q]
  · by_cases hn : n ≤ 1
    · have hPperm : P.Perm (List.finRange n) :=
        (List.perm_ext_iff_of_nodup hPnd (List.nodup_finRange n)).mpr (by simp [hPcov])
      have hqperm : q.Perm (List.finRange n) :=
        (List.perm_ext_iff_of_nodup hq (List.nodup_finRange n)).mpr (by simp [hcov])
      have heq : P = q := by
        rw [eq_of_perm_singleton hPperm (by simp; omega),
          eq_of_perm_singleton hqperm (by simp; omega)]
      rw [heq]
      linarith [tourCost_nonneg M q]
    · push Not at hn
      have hTconn : ∀ a b : Fin n,
          Relation.EqvGen (fun x y ↦ ∃ e ∈ T, x = e.u ∧ y = e.v) a b := fun a b ↦
        (rel_edgePartition_iff_eqvGen T a b).mp
          (rel_eq_true_of_numComponents_eq_one_real hT.1.2.2 a b)
      have hHne : T.map WeightedEdge.endpoints ++ PM ≠ [] := by
        cases T with
        | nil =>
          have key : ∀ {a b : Fin n},
              Relation.EqvGen (fun x y ↦ ∃ e ∈ ([] : List (WeightedEdge n ℝ)),
                x = e.u ∧ y = e.v) a b → a = b := by
            intro a b hab
            induction hab with
            | rel _ _ h => obtain ⟨_, h, _⟩ := h; nomatch h
            | refl => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
          exact absurd (congrArg Fin.val (key (hTconn ⟨0, by omega⟩ ⟨1, hn⟩))) Nat.zero_ne_one
        | cons _ _ => exact List.cons_ne_nil _ _
      have h1 : tourCost M P ≤ totalWeight T + matchingCost M PM := by
        refine (tourCost_le_of_isEulerCircuit_sublist M hw hHne hsub).trans_eq ?_
        have hTw : ∀ e ∈ T, e.weight = M.cost e.u e.v := fun e he ↦
          mem_completeEdgesReal.mp (hT.1.1.subset he)
        have hTmap : T.map ((fun e : Fin n × Fin n ↦ M.cost e.1 e.2) ∘ WeightedEdge.endpoints) =
            T.map WeightedEdge.weight :=
          List.map_congr_left fun e he ↦ (hTw e he).symm
        simp only [List.map_append, List.sum_append, totalWeight, matchingCost, List.map_map, hTmap]
      have h2 : totalWeight T ≤ tourCost M q := totalWeight_mst_le_tourCost M hT hq hcov
      have h3 : 2 * matchingCost M PM ≤ tourCost M q :=
        two_mul_matchingCost_le_tourCost M (nodup_oddVertices T) hPM hmin hq fun x _ ↦ hcov x
      linarith

/-- Every `IsChristofidesTour` achieves cost at most `(3 / 2)` times the offline optimal tour cost
on the complete metric graph. -/
theorem tourCost_le_three_halves_opt_of_isChristofidesTour {n : ℕ}
    (M : CompleteMetricGraph (Fin n)) {s : Fin n} {P : List (Fin n)}
    (hC : IsChristofidesTour M s P) :
    tourCost M P ≤ (3 / 2 : ℝ) * optTourCost (⊤ : SimpleGraph (Fin n)) M.edgeWeight s := by
  have hconn : (⊤ : SimpleGraph (Fin n)).Connected := by
    have : Nonempty (Fin n) := ⟨s⟩
    exact SimpleGraph.connected_top
  have hle : (2 / 3 : ℝ) * tourCost M P ≤
      optTourCost (⊤ : SimpleGraph (Fin n)) M.edgeWeight s := by
    refine le_optTourCost hconn fun W hW ↦ ?_
    have hdedup_nd : W.support.dedup.Nodup := List.nodup_dedup _
    have hdedup_cov : ∀ x : Fin n, x ∈ W.support.dedup := fun x ↦ List.mem_dedup.mpr (hW x)
    have h1 := two_mul_tourCost_le_three_mul_of_isChristofidesTour M hC hdedup_nd hdedup_cov
    have h2 := tourCost_dedup_le_walkLength M W
    linarith
  linarith

/-! ### Explicit deterministic Christofides `MetricTSPAlg` -/

private theorem even_degree_append_real {n : ℕ} {T : List (WeightedEdge n ℝ)}
    {PM : List (Fin n × Fin n)} (hPM : (endpoints PM).Perm (oddVertices T)) (x : Fin n) :
    Even (degree (T.map WeightedEdge.endpoints ++ PM) x) := by
  rw [degree_append, degree_eq_count_endpoints PM, hPM.count_eq, (nodup_oddVertices T).count]
  by_cases h : Odd (degree (T.map WeightedEdge.endpoints) x)
  · rw [ite_eq_left (mem_oddVertices.mpr h)]
    exact h.add_one
  · rw [ite_eq_right (mt mem_oddVertices.mp h), Nat.add_zero]
    exact Nat.not_odd_iff_even.mp h

private theorem eqvGen_append_real {n : ℕ} {T : List (WeightedEdge n ℝ)}
    (hT : ∀ a b : Fin n, Relation.EqvGen (fun x y ↦ ∃ e ∈ T, x = e.u ∧ y = e.v) a b)
    (PM : List (Fin n × Fin n)) (a b : Fin n) :
    Relation.EqvGen (fun x y ↦ (x, y) ∈ T.map WeightedEdge.endpoints ++ PM) a b :=
  Relation.EqvGen.mono (fun _ _ ⟨e, he, hx, hy⟩ ↦ List.mem_append_left _
    (List.mem_map.mpr ⟨e, he, by rw [hx, hy]; rfl⟩)) _ _ (hT a b)

/-- Explicit deterministic Christofides tour starting at `s`: computes Kruskal's MST `T`,
a minimum-weight perfect matching `PM` on `oddVertices T`, Hierholzer's Euler circuit of
`T ⊎ PM` from `s`, and shortcuts repeated visits via `dedupFirst`. -/
noncomputable def christofidesTourReal {n : ℕ} (M : CompleteMetricGraph (Fin n))
    (s : Fin n) : List (Fin n) := by
  classical
  let T := kruskalEdges (completeEdgesReal M)
  let PM := minPerfectMatchingReal M n (oddVertices T)
  exact if n ≤ 1 then [s]
    else dedupFirst (eulerCircuit (T.map WeightedEdge.endpoints ++ PM) s).dropLast

theorem christofidesTourReal_isChristofidesTour {n : ℕ} (M : CompleteMetricGraph (Fin n))
    (s : Fin n) : IsChristofidesTour M s (christofidesTourReal M s) := by
  classical
  unfold christofidesTourReal
  dsimp only
  by_cases hn : n ≤ 1
  · rw [ite_eq_left hn]
    refine ⟨⟨List.nodup_singleton s, fun v ↦ ?_, rfl⟩, Or.inl hn⟩
    have hvs : v = s := Fin.ext (by omega)
    simp [hvs]
  · rw [ite_eq_right hn]
    push Not at hn
    set T := kruskalEdges (completeEdgesReal M)
    set PM := minPerfectMatchingReal M n (oddVertices T)
    set H := T.map WeightedEdge.endpoints ++ PM
    set w := eulerCircuit H s
    have hconn : ∀ a b : Fin n,
        Relation.EqvGen (fun x y ↦ ∃ e ∈ T, x = e.u ∧ y = e.v) a b :=
      eqvGen_kruskalEdges_completeEdgesReal M
    have hk : (oddVertices T).length ≤ 2 * n := (length_oddVertices_le T).trans (by omega)
    have hPM : (endpoints PM).Perm (oddVertices T) :=
      endpoints_minPerfectMatchingReal_perm M hk (even_length_oddVertices T)
    have hw : IsEulerCircuit H s w :=
      isEulerCircuit_eulerCircuit (even_degree_append_real hPM)
        fun e _ ↦ eqvGen_append_real hconn PM e.1 s
    have hHne : H ≠ [] := by
      cases hTdef : T with
      | nil =>
        have key : ∀ {a b : Fin n},
            Relation.EqvGen (fun x y ↦ ∃ e ∈ ([] : List (WeightedEdge n ℝ)),
              x = e.u ∧ y = e.v) a b → a = b := by
          intro a b hab
          induction hab with
          | rel _ _ h => obtain ⟨_, h, _⟩ := h; nomatch h
          | refl => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
        have hc := hconn ⟨0, by omega⟩ ⟨1, hn⟩
        rw [hTdef] at hc
        exact absurd (congrArg Fin.val (key hc)) Nat.zero_ne_one
      | cons _ _ => simp [H, hTdef]
    obtain ⟨w', hw'⟩ := List.head?_eq_some_iff.mp hw.head
    obtain ⟨R, rfl⟩ : ∃ R, w' = R ++ [s] := by
      cases w' with
      | nil =>
        have hp := hw.perm
        rw [hw'] at hp
        simp only [List.consecutivePairs_singleton, List.map_nil] at hp
        exact absurd (List.map_eq_nil_iff.mp hp.symm.eq_nil) hHne
      | cons b w' =>
        have hgl := hw.getLast
        rw [hw'] at hgl
        exact List.getLast?_eq_some_iff.mp (List.getLast?_cons_cons ▸ hgl)
    have hdrop : w.dropLast = s :: R := by
      rw [hw', ← List.cons_append, List.dropLast_append_of_ne_nil (by simp),
        List.dropLast_singleton, List.append_nil]
    have hcov : ∀ v : Fin n, v ∈ dedupFirst w.dropLast := by
      intro v
      rw [mem_dedupFirst, hdrop]
      have hvw : v ∈ w := mem_of_isEulerCircuit hw (eqvGen_append_real hconn PM v s)
      rw [hw', List.mem_cons, List.mem_append, List.mem_singleton] at hvw
      rcases hvw with rfl | hR | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem s hR
      · exact List.mem_cons_self
    have hhead : (dedupFirst w.dropLast).head? = some s :=
      dedupFirst_head (by rw [hdrop]; rfl)
    refine ⟨⟨dedupFirst_nodup _, hcov, hhead⟩, Or.inr ⟨T, PM, w, ?_, hPM, ?_, hw,
      dedupFirst_sublist _⟩⟩
    · exact kruskalEdges_isMinSpanningTree
        (numComponents_edgePartition_completeEdgesReal M (by omega))
    · intro PM' hPM'
      exact matchingCost_minPerfectMatchingReal_le M hk hPM'

/-- Any choice function selecting a valid `IsChristofidesTour` on every complete metric graph
yields a `(3 / 2)`-approximation `MetricTSPAlg`. -/
def metricTSPAlgOfChristofides (f : ∀ {n : ℕ}, CompleteMetricGraph (Fin n) → Fin n → List (Fin n))
    (hf : ∀ {n : ℕ} (M : CompleteMetricGraph (Fin n)) (s : Fin n),
      IsChristofidesTour M s (f M s)) : MetricTSPAlg where
  tour M s := f M s
  isHamiltonian M s := (hf M s).1

theorem metricTSPAlgOfChristofides_tour
    (f : ∀ {n : ℕ}, CompleteMetricGraph (Fin n) → Fin n → List (Fin n))
    (hf : ∀ {n : ℕ} (M : CompleteMetricGraph (Fin n)) (s : Fin n),
      IsChristofidesTour M s (f M s)) {n : ℕ} (M : CompleteMetricGraph (Fin n)) (s : Fin n) :
    (metricTSPAlgOfChristofides f hf).tour M s = f M s := by
  unfold metricTSPAlgOfChristofides; rfl

theorem metricTSPAlgOfChristofides_isApprox
    (f : ∀ {n : ℕ}, CompleteMetricGraph (Fin n) → Fin n → List (Fin n))
    (hf : ∀ {n : ℕ} (M : CompleteMetricGraph (Fin n)) (s : Fin n),
      IsChristofidesTour M s (f M s)) :
    (metricTSPAlgOfChristofides f hf).IsApprox (3 / 2) :=
  ⟨by norm_num, fun M s ↦ tourCost_le_three_halves_opt_of_isChristofidesTour M (hf M s)⟩

/-- Christofides' deterministic `3/2`-approximation algorithm for metric TSP over `ℝ`. -/
noncomputable def christofidesAlg : MetricTSPAlg :=
  metricTSPAlgOfChristofides (fun M s ↦ christofidesTourReal M s)
    (fun M s ↦ christofidesTourReal_isChristofidesTour M s)

theorem christofidesAlg_isApprox : christofidesAlg.IsApprox (3 / 2) :=
  metricTSPAlgOfChristofides_isApprox _ _

end Papers.arxiv_2304_14319
