module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.Defs
public import Papers.arxiv_2311_17010.EdgeCover
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Multigraph Minimum `N`-Edge Cover with Integer Costs

Reduces loopless finite multigraph Minimum `N`-Edge Cover with arbitrary integer edge costs (`ℤ`)
to simple-graph Minimum `N`-Edge Cover (`solveNEdgeCover`, `lem:SEdgeCover`) by taking all
nonpositive-cost edges upfront and keeping only the cheapest positive parallel edge per unordered
vertex pair.

## Main definitions

* `Papers.arxiv_2311_17010.MultiNEdgeCoverInstance`, `IsMultiNEdgeCover`, `multiNEdgeCoverCost`,
  `solveMultiNEdgeCover`.

## Main results

* `Papers.arxiv_2311_17010.solveMultiNEdgeCover_none_iff`, `solveMultiNEdgeCover_some_spec`.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### Part 1: Multigraph Minimum `N`-Edge Cover with Integer Costs -/

/-- A loopless multigraph instance of Minimum `N`-Edge Cover with integer edge costs (`ℤ`). -/
@[ext]
structure MultiNEdgeCoverInstance where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- List of loopless weighted edges `(u, v, w)`. -/
  edges : List (Fin n × Fin n × ℤ)
  /-- No edge is a self-loop. -/
  no_loops : ∀ e ∈ edges, e.1 ≠ e.2.1
  /-- Required vertex subset `N ⊆ Fin n`. -/
  req : Finset (Fin n)

/-- A subset of edge indices `I` is a valid `N`-edge cover of `M` if every `v ∈ M.req` is incident
to at least one edge indexed by `I`. -/
@[expose] def IsMultiNEdgeCover (M : MultiNEdgeCoverInstance)
    (I : Finset (Fin M.edges.length)) : Prop :=
  ∀ v ∈ M.req, ∃ i ∈ I, v = (M.edges[i]).1 ∨ v = (M.edges[i]).2.1

/-- Total integer cost of a multigraph edge-index subset `I`. -/
@[expose] def multiNEdgeCoverCost (M : MultiNEdgeCoverInstance)
    (I : Finset (Fin M.edges.length)) : ℤ :=
  ∑ i ∈ I, (M.edges[i]).2.2

/-- Indices of all nonpositive-cost edges in `M` (always included in an optimal cover). -/
@[expose] def negMultiEdgeIndices (M : MultiNEdgeCoverInstance) : Finset (Fin M.edges.length) :=
  Finset.univ.filter fun i => (M.edges[i]).2.2 ≤ 0

/-- Single-step reducer selecting the cheapest positive-cost edge incident to `{u, v}`. -/
@[expose] def bestPosEdgeStep (M : MultiNEdgeCoverInstance) (u v : Fin M.n)
    (acc : Option (Fin M.edges.length)) (i : Fin M.edges.length) :
    Option (Fin M.edges.length) :=
  let e := M.edges[i]
  if s(e.1, e.2.1) = s(u, v) ∧ 0 < e.2.2 then
    match acc with
    | none => some i
    | some j => if e.2.2 < (M.edges[j]).2.2 then some i else some j
  else acc

/-- Index of a cheapest positive-cost edge between `{u, v}` in `M`, if one exists. -/
@[expose] def bestPosEdgeIdx (M : MultiNEdgeCoverInstance) (u v : Fin M.n) :
    Option (Fin M.edges.length) :=
  (List.finRange M.edges.length).foldl (bestPosEdgeStep M u v) none

private lemma bestPosEdgeStep_symm (M : MultiNEdgeCoverInstance) (u v : Fin M.n)
    (acc : Option (Fin M.edges.length)) (i : Fin M.edges.length) :
    bestPosEdgeStep M u v acc i = bestPosEdgeStep M v u acc i := by
  unfold bestPosEdgeStep
  rw [Sym2.eq_swap (a := u) (b := v)]

/-- `bestPosEdgeIdx` is symmetric in its endpoint arguments. -/
theorem bestPosEdgeIdx_symm (M : MultiNEdgeCoverInstance) (u v : Fin M.n) :
    bestPosEdgeIdx M u v = bestPosEdgeIdx M v u := by
  unfold bestPosEdgeIdx
  congr 1
  funext acc i
  exact bestPosEdgeStep_symm M u v acc i

/-- Exact optimality specification of `bestPosEdgeIdx`. -/
theorem bestPosEdgeIdx_spec (M : MultiNEdgeCoverInstance) (u v : Fin M.n) :
    (∀ i, bestPosEdgeIdx M u v = some i →
      s((M.edges[i]).1, (M.edges[i]).2.1) = s(u, v) ∧ 0 < (M.edges[i]).2.2 ∧
      ∀ k : Fin M.edges.length,
        s((M.edges[k]).1, (M.edges[k]).2.1) = s(u, v) → 0 < (M.edges[k]).2.2 →
        (M.edges[i]).2.2 ≤ (M.edges[k]).2.2) ∧
    (bestPosEdgeIdx M u v = none →
      ∀ k : Fin M.edges.length,
        s((M.edges[k]).1, (M.edges[k]).2.1) = s(u, v) → (M.edges[k]).2.2 ≤ 0) := by
  have hfold : ∀ (L : List (Fin M.edges.length)) (init : Option (Fin M.edges.length)),
      (∀ i, init = some i →
        s((M.edges[i]).1, (M.edges[i]).2.1) = s(u, v) ∧ 0 < (M.edges[i]).2.2) →
      let res := L.foldl (bestPosEdgeStep M u v) init
      (∀ i, res = some i →
        s((M.edges[i]).1, (M.edges[i]).2.1) = s(u, v) ∧ 0 < (M.edges[i]).2.2 ∧
        (∀ j, init = some j → (M.edges[i]).2.2 ≤ (M.edges[j]).2.2) ∧
        (∀ k ∈ L, s((M.edges[k]).1, (M.edges[k]).2.1) = s(u, v) → 0 < (M.edges[k]).2.2 →
          (M.edges[i]).2.2 ≤ (M.edges[k]).2.2)) ∧
      (res = none → init = none ∧
        ∀ k ∈ L, s((M.edges[k]).1, (M.edges[k]).2.1) = s(u, v) → (M.edges[k]).2.2 ≤ 0) := by
    intro L
    induction L with
    | nil =>
      intro init hinit
      refine ⟨fun i hi => ?_, fun hnone => ⟨hnone, fun _ hk => by cases hk⟩⟩
      rw [List.foldl_nil] at hi
      obtain ⟨h1, h2⟩ := hinit i hi
      exact ⟨h1, h2, fun j hj => by rw [hi] at hj; cases hj; exact le_rfl, fun _ hk => by cases hk⟩
    | cons a rest ih =>
      intro init hinit
      rw [List.foldl_cons]
      have hnext_ok : ∀ i, bestPosEdgeStep M u v init a = some i →
          s((M.edges[i]).1, (M.edges[i]).2.1) = s(u, v) ∧ 0 < (M.edges[i]).2.2 := by
        intro i hi
        unfold bestPosEdgeStep at hi
        dsimp only at hi
        split_ifs at hi with hc
        · cases init with
          | none => cases hi; exact hc
          | some j =>
            dsimp only at hi
            split_ifs at hi
            · cases hi; exact hc
            · cases hi; exact hinit i rfl
        · exact hinit i hi
      obtain ⟨hsome, hnone⟩ := ih (bestPosEdgeStep M u v init a) hnext_ok
      refine ⟨fun i hi => ?_, fun hn => ?_⟩
      · obtain ⟨heq, hpos, hle_next, hle_rest⟩ := hsome i hi
        have hle_init : ∀ j, init = some j → (M.edges[i]).2.2 ≤ (M.edges[j]).2.2 := by
          intro j hj
          have hstep : ∃ m, bestPosEdgeStep M u v init a = some m ∧
              (M.edges[m]).2.2 ≤ (M.edges[j]).2.2 := by
            unfold bestPosEdgeStep; rw [hj]; dsimp only
            split_ifs with hc hlt
            · exact ⟨a, rfl, le_of_lt hlt⟩
            · exact ⟨j, rfl, le_rfl⟩
            · exact ⟨j, rfl, le_rfl⟩
          obtain ⟨m, hm, hmj⟩ := hstep
          exact (hle_next m hm).trans hmj
        have hle_a : s((M.edges[a]).1, (M.edges[a]).2.1) = s(u, v) → 0 < (M.edges[a]).2.2 →
            (M.edges[i]).2.2 ≤ (M.edges[a]).2.2 := by
          intro ha1 ha2
          have hstep : ∃ m, bestPosEdgeStep M u v init a = some m ∧
              (M.edges[m]).2.2 ≤ (M.edges[a]).2.2 := by
            unfold bestPosEdgeStep; dsimp only
            have hc : s((M.edges[a]).1, (M.edges[a]).2.1) = s(u, v) ∧ 0 < (M.edges[a]).2.2 :=
              ⟨ha1, ha2⟩
            simp only [hc, and_self, ↓reduceIte]
            cases init with
            | none => exact ⟨a, rfl, le_rfl⟩
            | some j =>
              dsimp only
              split_ifs with hlt
              · exact ⟨a, rfl, le_rfl⟩
              · exact ⟨j, rfl, not_lt.mp hlt⟩
          obtain ⟨m, hm, hma⟩ := hstep
          exact (hle_next m hm).trans hma
        refine ⟨heq, hpos, hle_init, fun k hk => ?_⟩
        rcases List.mem_cons.mp hk with rfl | hkr
        · exact hle_a
        · exact hle_rest k hkr
      · obtain ⟨hstep_none, hrest_le⟩ := hnone hn
        have hinit_none : init = none := by
          unfold bestPosEdgeStep at hstep_none; dsimp only at hstep_none
          split_ifs at hstep_none
          · cases init with
            | none => cases hstep_none
            | some j => dsimp only at hstep_none; split_ifs at hstep_none
          · exact hstep_none
        refine ⟨hinit_none, fun k hk hkeq => ?_⟩
        rcases List.mem_cons.mp hk with rfl | hkr
        · by_contra hgt; push Not at hgt
          unfold bestPosEdgeStep at hstep_none; dsimp only at hstep_none
          have hc : s((M.edges[k]).1, (M.edges[k]).2.1) = s(u, v) ∧ 0 < (M.edges[k]).2.2 :=
            ⟨hkeq, hgt⟩
          simp only [hc, and_self, ↓reduceIte, hinit_none] at hstep_none
          cases hstep_none
        · exact hrest_le k hkr hkeq
  obtain ⟨hs, hn⟩ := hfold (List.finRange M.edges.length) none (fun _ h => by cases h)
  exact ⟨fun i hi => let ⟨h1, h2, _, h4⟩ := hs i hi;
      ⟨h1, h2, fun k => h4 k (List.mem_finRange k)⟩,
    fun hnone k => (hn hnone).2 k (List.mem_finRange k)⟩

/-- `Sym2`-lifted cheapest positive edge index for an unordered pair `e : Sym2 (Fin M.n)`. -/
@[expose] def bestPosEdgeIdxSym2 (M : MultiNEdgeCoverInstance) :
    Sym2 (Fin M.n) → Option (Fin M.edges.length) :=
  Sym2.lift ⟨bestPosEdgeIdx M, bestPosEdgeIdx_symm M⟩

/-- Reduced simple-graph `N`-Edge Cover instance obtained by taking all nonpositive edges upfront
and keeping only the cheapest positive edge per unordered vertex pair. -/
abbrev multiToSimpleInst (M : MultiNEdgeCoverInstance) : NEdgeCoverInstance where
  n := M.n
  graph :=
    { Adj := fun u v => (bestPosEdgeIdx M u v).isSome = true
      symm := ⟨fun u v h => by rwa [bestPosEdgeIdx_symm M v u]⟩
      loopless := ⟨fun u h => by
        cases hbi : bestPosEdgeIdx M u u with
        | none => rw [hbi] at h; cases h
        | some i =>
          have heq := ((bestPosEdgeIdx_spec M u u).1 i hbi).1
          rw [Sym2.eq_iff] at heq
          have hloop := M.no_loops (M.edges[i]) (List.getElem_mem _)
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hloop (h1.trans h2.symm)⟩ }
  req := M.req.filter fun v =>
    ¬ ∃ i ∈ negMultiEdgeIndices M, v = (M.edges[i]).1 ∨ v = (M.edges[i]).2.1
  cost := Sym2.lift ⟨fun u v =>
    match bestPosEdgeIdx M u v with
    | some i => (M.edges[i]).2.2
    | none => 0, fun u v => by dsimp only; rw [bestPosEdgeIdx_symm M u v]⟩

/-- Decidability of adjacency in `(multiToSimpleInst M).graph`. -/
@[expose, instance_reducible] def decMultiToSimple (M : MultiNEdgeCoverInstance) :
    DecidableRel (multiToSimpleInst M).graph.Adj := fun u v =>
  inferInstanceAs (Decidable ((bestPosEdgeIdx M u v).isSome = true))

private instance instDecidableRelMultiToSimple (M : MultiNEdgeCoverInstance) :
    DecidableRel (multiToSimpleInst M).graph.Adj :=
  decMultiToSimple M

private lemma mem_multiToSimpleInst_req (M : MultiNEdgeCoverInstance) (v : Fin M.n) :
    v ∈ (multiToSimpleInst M).req ↔
      v ∈ M.req ∧ ¬ ∃ i ∈ negMultiEdgeIndices M, v = (M.edges[i]).1 ∨ v = (M.edges[i]).2.1 :=
  Finset.mem_filter

/-- Polynomial-time exact solver for multigraph Minimum `N`-Edge Cover with `ℤ` edge costs. -/
@[expose] def solveMultiNEdgeCover (M : MultiNEdgeCoverInstance) :
    Option (Finset (Fin M.edges.length)) :=
  match @solveNEdgeCover (multiToSimpleInst M) (decMultiToSimple M) with
  | none => none
  | some F_pos =>
    some (negMultiEdgeIndices M ∪
      F_pos.biUnion fun e => (bestPosEdgeIdxSym2 M e).toFinset)

/-- `solveMultiNEdgeCover M = none` iff `M` admits no `N`-edge cover. -/
theorem solveMultiNEdgeCover_none_iff (M : MultiNEdgeCoverInstance) :
    solveMultiNEdgeCover M = none ↔ ¬ ∃ I, IsMultiNEdgeCover M I := by
  have hred_ex : (∃ I, IsMultiNEdgeCover M I) ↔ ∃ F, IsNEdgeCover (multiToSimpleInst M) F := by
    constructor
    · rintro ⟨I, hI⟩
      let I_pos := I.filter fun i => 0 < (M.edges[i]).2.2
      let F := I_pos.image fun i => s((M.edges[i]).1, (M.edges[i]).2.1)
      refine ⟨F, (isNEdgeCover_iff (multiToSimpleInst M) F).mpr ⟨fun e he => ?_, fun v hv => ?_⟩⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
        have hpos : 0 < (M.edges[i]).2.2 := (Finset.mem_filter.mp hi).2
        change (bestPosEdgeIdx M (M.edges[i]).1 (M.edges[i]).2.1).isSome = true
        cases hbi : bestPosEdgeIdx M (M.edges[i]).1 (M.edges[i]).2.1 with
        | some _ => rfl
        | none =>
          have hle := (bestPosEdgeIdx_spec M (M.edges[i]).1 (M.edges[i]).2.1).2 hbi i rfl
          omega
      · obtain ⟨hvreq, hvnot⟩ := (mem_multiToSimpleInst_req M v).mp hv
        obtain ⟨i, hiI, hvi⟩ := hI v hvreq
        have hpos : 0 < (M.edges[i]).2.2 := by
          by_contra hle; push Not at hle
          exact hvnot ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, hvi⟩
        refine ⟨s((M.edges[i]).1, (M.edges[i]).2.1),
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiI, hpos⟩, rfl⟩,
          Sym2.mem_iff.mpr hvi⟩
    · rintro ⟨F, hF⟩
      obtain ⟨hFe, hFcov⟩ := (isNEdgeCover_iff (multiToSimpleInst M) F).mp hF
      let I := negMultiEdgeIndices M ∪ F.biUnion fun e => (bestPosEdgeIdxSym2 M e).toFinset
      refine ⟨I, fun v hv => ?_⟩
      by_cases hneg : ∃ i ∈ negMultiEdgeIndices M, v = (M.edges[i]).1 ∨ v = (M.edges[i]).2.1
      · obtain ⟨i, hi, hvi⟩ := hneg
        exact ⟨i, Finset.mem_union_left _ hi, hvi⟩
      · have hv_req : v ∈ (multiToSimpleInst M).req :=
          (mem_multiToSimpleInst_req M v).mpr ⟨hv, hneg⟩
        obtain ⟨e, heF, hve⟩ := hFcov v hv_req
        have hbi_some : ∃ i, bestPosEdgeIdxSym2 M e = some i ∧
            s((M.edges[i]).1, (M.edges[i]).2.1) = e := by
          have he_adj := hFe e heF
          revert he_adj
          refine Sym2.ind (fun u w hadj => ?_) e
          change (bestPosEdgeIdx M u w).isSome = true at hadj
          cases hbi : bestPosEdgeIdx M u w with
          | none => rw [hbi] at hadj; cases hadj
          | some i =>
            exact ⟨i, hbi, ((bestPosEdgeIdx_spec M u w).1 i hbi).1⟩
        obtain ⟨i, hi_eq, he_eq⟩ := hbi_some
        refine ⟨i, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, heF, ?_⟩), ?_⟩
        · rw [hi_eq]; simp
        · rw [← he_eq] at hve; exact Sym2.mem_iff.mp hve
  unfold solveMultiNEdgeCover
  cases hsol : solveNEdgeCover (multiToSimpleInst M) with
  | none =>
    simp only [true_iff]
    rw [hred_ex]
    exact (solveNEdgeCover_none_iff (multiToSimpleInst M)).mp hsol
  | some F_pos =>
    simp only [reduceCtorEq, false_iff, not_not]
    rw [hred_ex]
    exact ⟨F_pos, (solveNEdgeCover_some_spec (multiToSimpleInst M) hsol).1⟩

/-- If `solveMultiNEdgeCover M = some I`, then `I` is a minimum-cost `N`-edge cover of `M`. -/
theorem solveMultiNEdgeCover_some_spec (M : MultiNEdgeCoverInstance)
    {I : Finset (Fin M.edges.length)} (h : solveMultiNEdgeCover M = some I) :
    IsMultiNEdgeCover M I ∧
      ∀ I', IsMultiNEdgeCover M I' → multiNEdgeCoverCost M I ≤ multiNEdgeCoverCost M I' := by
  unfold solveMultiNEdgeCover at h
  cases hsol : solveNEdgeCover (multiToSimpleInst M) with
  | none => rw [hsol] at h; cases h
  | some F_pos =>
    rw [hsol] at h
    have hI_eq : I = negMultiEdgeIndices M ∪
        F_pos.biUnion (fun e => (bestPosEdgeIdxSym2 M e).toFinset) := (Option.some.inj h).symm
    subst hI_eq
    obtain ⟨hF_cov, hF_opt⟩ := solveNEdgeCover_some_spec (multiToSimpleInst M) hsol
    obtain ⟨hFe, hFreq⟩ := (isNEdgeCover_iff (multiToSimpleInst M) F_pos).mp hF_cov
    have hbi_of_mem : ∀ e ∈ F_pos, ∃ i, bestPosEdgeIdxSym2 M e = some i ∧
        s((M.edges[i]).1, (M.edges[i]).2.1) = e ∧ 0 < (M.edges[i]).2.2 ∧
        (multiToSimpleInst M).cost e = (M.edges[i]).2.2 := by
      intro e he
      have hadj := hFe e he
      revert hadj
      refine Sym2.ind (fun u w hadj => ?_) e
      change (bestPosEdgeIdx M u w).isSome = true at hadj
      cases hbi : bestPosEdgeIdx M u w with
      | none => rw [hbi] at hadj; cases hadj
      | some i =>
        obtain ⟨heq, hpos, _⟩ := (bestPosEdgeIdx_spec M u w).1 i hbi
        refine ⟨i, hbi, heq, hpos, ?_⟩
        change (match bestPosEdgeIdx M u w with | some j => (M.edges[j]).2.2 | none => 0) = _
        rw [hbi]
    set I_pos := F_pos.biUnion fun e => (bestPosEdgeIdxSym2 M e).toFinset
    have hdisj : Disjoint (negMultiEdgeIndices M) I_pos := by
      rw [Finset.disjoint_left]
      intro i hi_neg hi_pos
      have hle : (M.edges[i]).2.2 ≤ 0 := (Finset.mem_filter.mp hi_neg).2
      obtain ⟨e, heF, hie⟩ := Finset.mem_biUnion.mp hi_pos
      obtain ⟨j, hj_eq, _, hj_pos, _⟩ := hbi_of_mem e heF
      rw [hj_eq, Option.mem_toFinset, Option.mem_def] at hie
      cases hie; omega
    have hcost_I : multiNEdgeCoverCost M (negMultiEdgeIndices M ∪ I_pos) =
        multiNEdgeCoverCost M (negMultiEdgeIndices M) +
          nEdgeCoverCost (multiToSimpleInst M) F_pos := by
      unfold multiNEdgeCoverCost; rw [nEdgeCoverCost_eq_sum]
      rw [Finset.sum_union hdisj]
      congr 1
      have hpw : (F_pos : Set (Sym2 (Fin (multiToSimpleInst M).n))).PairwiseDisjoint
          fun e => (bestPosEdgeIdxSym2 M e).toFinset := by
        intro e₁ he₁ e₂ he₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro i hi₁ hi₂
        obtain ⟨j₁, h1, heq1, _, _⟩ := hbi_of_mem e₁ he₁
        obtain ⟨j₂, h2, heq2, _, _⟩ := hbi_of_mem e₂ he₂
        rw [h1, Option.mem_toFinset, Option.mem_def] at hi₁
        rw [h2, Option.mem_toFinset, Option.mem_def] at hi₂
        cases hi₁; cases hi₂
        exact hne (heq1.symm.trans heq2)
      rw [Finset.sum_biUnion hpw]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨i, hi_eq, _, _, hcost_e⟩ := hbi_of_mem e he
      rw [hi_eq, Option.toFinset_some, Finset.sum_singleton, hcost_e]
    constructor
    · intro v hv
      by_cases hneg : ∃ i ∈ negMultiEdgeIndices M, v = (M.edges[i]).1 ∨ v = (M.edges[i]).2.1
      · obtain ⟨i, hi, hvi⟩ := hneg
        exact ⟨i, Finset.mem_union_left _ hi, hvi⟩
      · have hv_req : v ∈ (multiToSimpleInst M).req :=
          (mem_multiToSimpleInst_req M v).mpr ⟨hv, hneg⟩
        obtain ⟨e, heF, hve⟩ := hFreq v hv_req
        obtain ⟨i, hi_eq, he_eq, _, _⟩ := hbi_of_mem e heF
        refine ⟨i, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, heF, by rw [hi_eq]; simp⟩),
          ?_⟩
        rw [← he_eq] at hve; exact Sym2.mem_iff.mp hve
    · intro I' hI'
      let I'_pos := I'.filter fun i => 0 < (M.edges[i]).2.2
      let I'_neg := I'.filter fun i => (M.edges[i]).2.2 ≤ 0
      let F' := I'_pos.image fun i => s((M.edges[i]).1, (M.edges[i]).2.1)
      have hF'_cov : IsNEdgeCover (multiToSimpleInst M) F' := by
        refine (isNEdgeCover_iff (multiToSimpleInst M) F').mpr ⟨fun e he => ?_, fun v hv => ?_⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
          have hpos : 0 < (M.edges[i]).2.2 := (Finset.mem_filter.mp hi).2
          change (bestPosEdgeIdx M (M.edges[i]).1 (M.edges[i]).2.1).isSome = true
          cases hbi : bestPosEdgeIdx M (M.edges[i]).1 (M.edges[i]).2.1 with
          | some _ => rfl
          | none =>
            have hle := (bestPosEdgeIdx_spec M (M.edges[i]).1 (M.edges[i]).2.1).2 hbi i rfl
            omega
        · obtain ⟨hvreq, hvnot⟩ := (mem_multiToSimpleInst_req M v).mp hv
          obtain ⟨i, hiI', hvi⟩ := hI' v hvreq
          have hpos : 0 < (M.edges[i]).2.2 := by
            by_contra hle; push Not at hle
            exact hvnot ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, hvi⟩
          exact ⟨s((M.edges[i]).1, (M.edges[i]).2.1),
            Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiI', hpos⟩, rfl⟩,
            Sym2.mem_iff.mpr hvi⟩
      have hopt_F := hF_opt F' hF'_cov
      have hcost_F' : nEdgeCoverCost (multiToSimpleInst M) F' ≤
          ∑ i ∈ I'_pos, (M.edges[i]).2.2 := by
        simp only [nEdgeCoverCost_eq_sum]
        have hstep1 : ∑ e ∈ F', (multiToSimpleInst M).cost e ≤
            ∑ i ∈ I'_pos, (multiToSimpleInst M).cost s((M.edges[i]).1, (M.edges[i]).2.1) := by
          refine Finset.sum_image_le_of_nonneg fun e _ => ?_
          refine Sym2.ind (fun u w => ?_) e
          change 0 ≤ match bestPosEdgeIdx M u w with | some j => (M.edges[j]).2.2 | none => 0
          cases hbi : bestPosEdgeIdx M u w with
          | none => exact le_rfl
          | some j => exact le_of_lt ((bestPosEdgeIdx_spec M u w).1 j hbi).2.1
        refine hstep1.trans (Finset.sum_le_sum fun i hi => ?_)
        have hpos : 0 < (M.edges[i]).2.2 := (Finset.mem_filter.mp hi).2
        change (match bestPosEdgeIdx M (M.edges[i]).1 (M.edges[i]).2.1 with
          | some j => (M.edges[j]).2.2 | none => 0) ≤ (M.edges[i]).2.2
        cases hbi : bestPosEdgeIdx M (M.edges[i]).1 (M.edges[i]).2.1 with
        | none => exact le_of_lt hpos
        | some j => exact ((bestPosEdgeIdx_spec M _ _).1 j hbi).2.2 i rfl hpos
      have hcost_neg : multiNEdgeCoverCost M (negMultiEdgeIndices M) ≤
          ∑ i ∈ I'_neg, (M.edges[i]).2.2 := by
        unfold multiNEdgeCoverCost
        have hsub : I'_neg ⊆ negMultiEdgeIndices M := fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        have hsplit : negMultiEdgeIndices M = I'_neg ∪ (negMultiEdgeIndices M \ I'_neg) :=
          (Finset.union_sdiff_of_subset hsub).symm
        rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
        have hnonpos : ∑ i ∈ negMultiEdgeIndices M \ I'_neg, (M.edges[i]).2.2 ≤ 0 :=
          Finset.sum_nonpos fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
        linarith
      have hI'_split : multiNEdgeCoverCost M I' =
          (∑ i ∈ I'_neg, (M.edges[i]).2.2) + ∑ i ∈ I'_pos, (M.edges[i]).2.2 := by
        unfold multiNEdgeCoverCost
        have hdisj' : Disjoint I'_neg I'_pos := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          omega
        have hu' : I' = I'_neg ∪ I'_pos := by
          ext i
          simp only [I'_neg, I'_pos, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hi; rcases le_or_gt (M.edges[i]).2.2 0 with h | h
            · exact Or.inl ⟨hi, h⟩
            · exact Or.inr ⟨hi, h⟩
          · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
        rw [hu', Finset.sum_union hdisj']
      linarith

/-! ### Semantic Characterization Lemmas -/

theorem multiNEdgeCoverCost_eq_sum (M : MultiNEdgeCoverInstance)
    (I : Finset (Fin M.edges.length)) :
    multiNEdgeCoverCost M I = ∑ i ∈ I, (M.edges[i]).2.2 :=
  rfl

theorem negMultiEdgeIndices_eq (M : MultiNEdgeCoverInstance) :
    negMultiEdgeIndices M = Finset.univ.filter fun i => (M.edges[i]).2.2 ≤ 0 :=
  rfl

theorem bestPosEdgeStep_eq (M : MultiNEdgeCoverInstance) (u v : Fin M.n)
    (acc : Option (Fin M.edges.length)) (i : Fin M.edges.length) :
    bestPosEdgeStep M u v acc i =
      let e := M.edges[i]
      if s(e.1, e.2.1) = s(u, v) ∧ 0 < e.2.2 then
        match acc with
        | none => some i
        | some j => if e.2.2 < (M.edges[j]).2.2 then some i else some j
      else acc :=
  rfl

theorem bestPosEdgeIdx_eq (M : MultiNEdgeCoverInstance) (u v : Fin M.n) :
    bestPosEdgeIdx M u v = (List.finRange M.edges.length).foldl (bestPosEdgeStep M u v) none :=
  rfl

theorem bestPosEdgeIdxSym2_mk (M : MultiNEdgeCoverInstance) (u v : Fin M.n) :
    bestPosEdgeIdxSym2 M s(u, v) = bestPosEdgeIdx M u v :=
  rfl

theorem multiToSimpleInst_adj (M : MultiNEdgeCoverInstance) (u v : Fin M.n) :
    (multiToSimpleInst M).graph.Adj u v ↔ (bestPosEdgeIdx M u v).isSome = true :=
  Iff.rfl

theorem multiToSimpleInst_req (M : MultiNEdgeCoverInstance) :
    (multiToSimpleInst M).req = M.req.filter fun v =>
      ¬ ∃ i ∈ negMultiEdgeIndices M, v = (M.edges[i]).1 ∨ v = (M.edges[i]).2.1 :=
  rfl

theorem multiToSimpleInst_cost_mk (M : MultiNEdgeCoverInstance) (u v : Fin M.n) :
    (multiToSimpleInst M).cost s(u, v) =
      match bestPosEdgeIdx M u v with
      | some i => (M.edges[i]).2.2
      | none => 0 :=
  rfl

theorem solveMultiNEdgeCover_eq (M : MultiNEdgeCoverInstance) :
    solveMultiNEdgeCover M =
      match @solveNEdgeCover (multiToSimpleInst M) (decMultiToSimple M) with
      | none => none
      | some F_pos =>
        some (negMultiEdgeIndices M ∪
          F_pos.biUnion fun e => (bestPosEdgeIdxSym2 M e).toFinset) :=
  rfl

end Papers.arxiv_2311_17010
