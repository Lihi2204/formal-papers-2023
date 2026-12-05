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

public import Papers.arxiv_2311_17010.EdgeCoverAux
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Minimum `N`-Edge Cover Solver (`Lemma~\ref{lem:SEdgeCover}`)

Exact reduction of the Minimum `N`-Edge Cover problem (`main.tex:192-201`) with arbitrary integer
edge costs to minimum-weight perfect matching via `edmondsMinWeightPerfectMatching`.

## Main results

* `Papers.arxiv_2311_17010.solveNEdgeCover_none_iff`: `solveNEdgeCover inst = none` iff no
  `N`-edge cover exists.
* `Papers.arxiv_2311_17010.solveNEdgeCover_some_spec`: whenever `solveNEdgeCover inst = some F`,
  `F` is an `N`-edge cover minimizing `nEdgeCoverCost inst` over all `N`-edge covers.
* `Papers.arxiv_2311_17010.lemma_SEdgeCover`: existential packaging matching
  `Lemma~\ref{lem:SEdgeCover}`.
-/

public section

namespace Papers.arxiv_2311_17010

/-- `solveNEdgeCover inst = none` if and only if no `N`-edge cover exists for `inst`. -/
theorem solveNEdgeCover_none_iff (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj] :
    solveNEdgeCover inst = none ↔ ¬ ∃ F, IsNEdgeCover inst F := by
  rw [solveNEdgeCover_eq]
  by_cases hall : (remReq inst).all (fun v => (bestNeighborOpt inst v).isSome) = true
  · simp only [hall, ↓reduceIte]
    constructor
    · intro h; split_ifs at h
    · intro hno
      exfalso
      -- Construct a trivial cover: `negEdges inst` plus one incident edge per `v ∈ remReq inst`.
      have hall' : ∀ v ∈ remReq inst, (bestNeighborOpt inst v).isSome = true :=
        List.all_eq_true.mp hall
      let F := negEdges inst ∪
        ((remReq inst).filterMap fun v => (bestNeighborOpt inst v).map fun w => s(v, w)).toFinset
      apply hno
      refine ⟨F, (isNEdgeCover_iff inst F).mpr ⟨?_, ?_⟩⟩
      · intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · exact ((mem_negEdges_iff inst e).mp h1).1
        · simp only [List.mem_toFinset, List.mem_filterMap, Option.map_eq_some_iff] at h2
          obtain ⟨v, _, w, hwb, rfl⟩ := h2
          exact ((bestNeighborOpt_spec inst v).2 w hwb).1
      · intro v hv
        by_cases hcov : ∃ e ∈ negEdges inst, v ∈ e
        · obtain ⟨e, he, hve⟩ := hcov
          exact ⟨e, Finset.mem_union_left _ he, hve⟩
        · have hvrem : v ∈ remReq inst := (mem_remReq_iff inst v).mpr ⟨hv, fun e he hve =>
            hcov ⟨e, he, hve⟩⟩
          obtain ⟨w, hwb⟩ := Option.isSome_iff_exists.mp (hall' v hvrem)
          refine ⟨s(v, w), Finset.mem_union_right _ ?_, Sym2.mem_mk_left v w⟩
          simp only [List.mem_toFinset, List.mem_filterMap, Option.map_eq_some_iff]
          exact ⟨v, hvrem, w, hwb, rfl⟩
  · have hallf := Bool.eq_false_iff.mpr hall
    rw [hallf]
    simp only [Bool.false_eq_true, ↓reduceIte, true_iff]
    rintro ⟨F, hFcov_all⟩
    obtain ⟨hFe, hFcov⟩ := (isNEdgeCover_iff inst F).mp hFcov_all
    apply hall
    rw [List.all_eq_true]
    intro v hv
    obtain ⟨e, heF, hve⟩ := hFcov v ((mem_remReq_iff inst v).mp hv).1
    have hadj_e := hFe e heF
    revert hve hadj_e
    refine Sym2.ind (fun x y hve hadj_e => ?_) e
    have hadj : inst.graph.Adj x y := hadj_e
    cases hbn : bestNeighborOpt inst v with
    | some _ => rfl
    | none =>
      exfalso
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact (bestNeighborOpt_spec inst v).1 hbn y hadj
      · exact (bestNeighborOpt_spec inst v).1 hbn x hadj.symm

/-- Whenever `solveNEdgeCover inst = some F`, `F` is an `N`-edge cover attaining the global minimum
cost among all `N`-edge covers of `inst`. -/
theorem solveNEdgeCover_some_spec (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj]
    {F : Finset (Sym2 (Fin inst.n))} (hsol : solveNEdgeCover inst = some F) :
    IsNEdgeCover inst F ∧
    ∀ F', IsNEdgeCover inst F' → nEdgeCoverCost inst F ≤ nEdgeCoverCost inst F' := by
  rw [solveNEdgeCover_eq] at hsol
  by_cases hall : (remReq inst).all (fun v => (bestNeighborOpt inst v).isSome) = true
  · simp only [hall, ↓reduceIte] at hsol
    have hall' : ∀ v ∈ remReq inst, (bestNeighborOpt inst v).isSome = true :=
      List.all_eq_true.mp hall
    by_cases hk0 : (remReq inst).length = 0
    · simp only [hk0, ↓reduceIte, Option.some.injEq] at hsol
      subst hsol
      have hrem_nil : remReq inst = [] := List.eq_nil_of_length_eq_zero hk0
      refine ⟨(isNEdgeCover_iff inst _).mpr ⟨fun e he => ((mem_negEdges_iff inst e).mp he).1,
        fun v hv => ?_⟩, fun F' hF' => ?_⟩
      · by_contra hno
        have hvrem : v ∈ remReq inst := (mem_remReq_iff inst v).mpr ⟨hv, fun e he hve =>
          hno ⟨e, he, hve⟩⟩
        rw [hrem_nil] at hvrem; cases hvrem
      · obtain ⟨hF'e, -⟩ := (isNEdgeCover_iff inst F').mp hF'
        rw [nEdgeCoverCost_eq_sum]
        have h1 : ∑ e ∈ negEdges inst, inst.cost e ≤ ∑ e ∈ negEdges inst ∪ F', inst.cost e := by
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun e he hne => ?_
          have heF' : e ∈ F' := (Finset.mem_union.mp he).resolve_left hne
          by_contra hlt; push Not at hlt
          exact hne ((mem_negEdges_iff inst e).mpr ⟨hF'e e heF', le_of_lt hlt⟩)
        have h2 : ∑ e ∈ negEdges inst ∪ F', inst.cost e ≤ ∑ e ∈ F', inst.cost e := by
          rw [← Finset.sum_sdiff (Finset.subset_union_right (s₁ := negEdges inst) (s₂ := F'))]
          have hs_le : ∑ e ∈ (negEdges inst ∪ F') \ F', inst.cost e ≤ 0 := by
            refine Finset.sum_nonpos fun e he => ?_
            have heN : e ∈ negEdges inst :=
              (Finset.mem_union.mp (Finset.mem_sdiff.mp he).1).resolve_right
                (Finset.mem_sdiff.mp he).2
            exact ((mem_negEdges_iff inst e).mp heN).2
          linarith
        exact h1.trans h2
    · simp only [hk0, ↓reduceIte, Option.some.injEq] at hsol
      set L := remReq inst
      set k := L.length
      set mate := edmondsMinWeightPerfectMatching (2 * k) (edgeCoverMatchCost inst L)
      set fL := decodeHalfCover inst L mate 0
      set fR := decodeHalfCover inst L mate k
      set fBest := if nEdgeCoverCost inst fL ≤ nEdgeCoverCost inst fR then fL else fR
      have hF_eq : F = negEdges inst ∪ fBest := hsol.symm
      have hk_pos : 0 < (remReq inst).length := Nat.pos_of_ne_zero hk0
      obtain ⟨hL_ok, hL_cov, hR_ok, hR_cov, hsum_le⟩ := decode_halves_spec hall' hk_pos
      have hBest_ok : ∀ e ∈ fBest, e ∈ inst.graph.edgeSet ∧ 0 < inst.cost e := by
        dsimp only [fBest]; split_ifs <;> assumption
      have hBest_cov : ∀ v ∈ L, ∃ e ∈ fBest, v ∈ e := by
        dsimp only [fBest]; split_ifs <;> assumption
      have hBest_le : 2 * nEdgeCoverCost inst fBest ≤
          nEdgeCoverCost inst fL + nEdgeCoverCost inst fR := by
        dsimp only [fBest]; split_ifs with hle <;> linarith
      have hdisj : Disjoint (negEdges inst) fBest := by
        rw [Finset.disjoint_left]
        intro e heN heB
        have h1 := ((mem_negEdges_iff inst e).mp heN).2
        have h2 := (hBest_ok e heB).2
        linarith
      refine ⟨(isNEdgeCover_iff inst F).mpr ⟨fun e he => ?_, fun v hv => ?_⟩, fun F' hF' => ?_⟩
      · rw [hF_eq] at he
        rcases Finset.mem_union.mp he with h1 | h2
        · exact ((mem_negEdges_iff inst e).mp h1).1
        · exact (hBest_ok e h2).1
      · rw [hF_eq]
        by_cases hcov : ∃ e ∈ negEdges inst, v ∈ e
        · obtain ⟨e, he, hve⟩ := hcov
          exact ⟨e, Finset.mem_union_left _ he, hve⟩
        · have hvL : v ∈ L := (mem_remReq_iff inst v).mpr ⟨hv, fun e he hve => hcov ⟨e, he, hve⟩⟩
          obtain ⟨e, he, hve⟩ := hBest_cov v hvL
          exact ⟨e, Finset.mem_union_right _ he, hve⟩
      · obtain ⟨hF'e, hF'cov⟩ := (isNEdgeCover_iff inst F').mp hF'
        set Fpos := F' \ negEdges inst
        have hFpos_edges : ∀ e ∈ Fpos, e ∈ inst.graph.edgeSet := fun e he =>
          hF'e e (Finset.mem_sdiff.mp he).1
        have hFpos_pos : ∀ e ∈ Fpos, 0 < inst.cost e := by
          intro e he
          obtain ⟨heF', heN⟩ := Finset.mem_sdiff.mp he
          by_contra hle; push Not at hle
          exact heN ((mem_negEdges_iff inst e).mpr ⟨hF'e e heF', hle⟩)
        have hFpos_cov : ∀ v ∈ L, ∃ e ∈ Fpos, v ∈ e := by
          intro v hvL
          obtain ⟨hvreq, hnoN⟩ := (mem_remReq_iff inst v).mp hvL
          obtain ⟨e, heF', hve⟩ := hF'cov v hvreq
          exact ⟨e, Finset.mem_sdiff.mpr ⟨heF', fun heN => hnoN e heN hve⟩, hve⟩
        obtain ⟨mate', hpm', hcost_m'⟩ :=
          exists_matching_of_pos_cover hall' Fpos hFpos_edges hFpos_pos hFpos_cov
        have hopt := (edmondsMinWeightPerfectMatching_spec (n := 2 * k)
          (c := edgeCoverMatchCost inst L) ⟨k, by omega⟩
          (fun a _ b _ => edgeCoverMatchCost_symm inst L a b)).2.1 mate' hpm'
        have hBest_le_Fpos : nEdgeCoverCost inst fBest ≤ nEdgeCoverCost inst Fpos := by
          change 2 * nEdgeCoverCost inst fL + 2 * nEdgeCoverCost inst fR ≤
            doubleMatchingCost (2 * k) (edgeCoverMatchCost inst L) mate at hsum_le
          change doubleMatchingCost (2 * k) (edgeCoverMatchCost inst L) mate' ≤
            4 * nEdgeCoverCost inst Fpos at hcost_m'
          linarith
        have hF'_ge : nEdgeCoverCost inst (negEdges inst) + nEdgeCoverCost inst Fpos ≤
            nEdgeCoverCost inst F' := by
          simp only [nEdgeCoverCost_eq_sum]
          have hdisj' : Disjoint (negEdges inst) Fpos := Finset.disjoint_sdiff
          rw [← Finset.sum_union hdisj']
          have hunion : negEdges inst ∪ Fpos = negEdges inst ∪ F' :=
            Finset.union_sdiff_self_eq_union
          rw [hunion,
            ← Finset.sum_sdiff (Finset.subset_union_right (s₁ := negEdges inst) (s₂ := F'))]
          have hs_le : ∑ e ∈ (negEdges inst ∪ F') \ F', inst.cost e ≤ 0 := by
            refine Finset.sum_nonpos fun e he => ?_
            have heN : e ∈ negEdges inst :=
              (Finset.mem_union.mp (Finset.mem_sdiff.mp he).1).resolve_right
                (Finset.mem_sdiff.mp he).2
            exact ((mem_negEdges_iff inst e).mp heN).2
          linarith
        have hF_cost : nEdgeCoverCost inst F =
            nEdgeCoverCost inst (negEdges inst) + nEdgeCoverCost inst fBest := by
          rw [hF_eq, nEdgeCoverCost_eq_sum, nEdgeCoverCost_eq_sum, nEdgeCoverCost_eq_sum]
          exact Finset.sum_union hdisj
        linarith
  · have hallf := Bool.eq_false_iff.mpr hall
    rw [hallf] at hsol; simp only [Bool.false_eq_true, ↓reduceIte] at hsol; cases hsol

/-- **Lemma (`lem:SEdgeCover`, `main.tex:198-201`)**: Minimum `N`-Edge Cover is solvable exactly by
`solveNEdgeCover` (returning `some F` with minimum cost whenever a cover exists, and `none`
otherwise). -/
theorem lemma_SEdgeCover (inst : NEdgeCoverInstance) [DecidableRel inst.graph.Adj] :
    (solveNEdgeCover inst = none ↔ ¬ ∃ F, IsNEdgeCover inst F) ∧
    (∀ F, solveNEdgeCover inst = some F →
      IsNEdgeCover inst F ∧
      ∀ F', IsNEdgeCover inst F' → nEdgeCoverCost inst F ≤ nEdgeCoverCost inst F') :=
  ⟨solveNEdgeCover_none_iff inst, fun _ h => solveNEdgeCover_some_spec inst h⟩

end Papers.arxiv_2311_17010
