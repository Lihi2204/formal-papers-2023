module

/- Source paper attribution (adapted work):
   Adapted from: Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
   "Local version of Vizing's theorem for multi-graphs", arXiv:2306.04173v2,
   https://arxiv.org/abs/2306.04173 (J. Graph Theory, https://doi.org/10.1002/jgt.23155).
   Copyright (c) 2023-2024 Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2306_04173.MainTheorems

import PaperLib.Combinatorics.Graph.Bipartite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.Discrete

/-!
# Benchmark Instantiations and Joint-Hypothesis Non-Vacuity Witnesses

Concrete instantiations of the main theorems and
unconditional non-degenerate joint-hypothesis witnesses for every local predicate and theorem
(`lm:GoodShift`, `th:FanEq`, `cl:Delta`) in Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
*"Local version of Vizing's theorem for multi-graphs"* (`arXiv:2306.04173v2`), strictly isolated
in `namespace Papers.arxiv_2306_04173`.

## Main declarations

- `exists_isLocalEdgeColoring_inhomogeneousBanner`,
  `inhomogeneousBanner_edge_three_lt_global_of_isLocalEdgeColoring`,
  `exists_and_sharp_isLocalEdgeColoring_uniformTriangle`: multigraph instantiations and
  tightness benchmarks for Theorem 1.
- `exists_isLocalEdgeColoring_le_three_pendantTriangle`,
  `completeGraph_fin_three_sharpness_of_isAcyclic`: simple-graph non-bipartite witness and
  cycle-freeness sharpness benchmark for Theorem 2.
- `exists_minPotentialUncoloredPair_and_local_fan_inequality_witness`,
  `exists_goodShift_witness`: unconditional non-degenerate joint-hypothesis witnesses on $K_3$
  ($k = 2$) for `IsMinPotentialUncoloredPair`, `local_fan_inequality`, and `goodShift`.
-/

public section

namespace Papers.arxiv_2306_04173

open Finset Set SimpleGraph
open scoped Graph Sym2

section BenchmarkInstantiations

/-- Direct instantiation of `exists_isLocalEdgeColoring` on the non-simple multigraph
`inhomogeneousBanner`. -/
theorem exists_isLocalEdgeColoring_inhomogeneousBanner :
    ∃ ϕ : inhomogeneousBanner.EdgeColoring ℕ+, IsLocalEdgeColoring inhomogeneousBanner ϕ :=
  exists_isLocalEdgeColoring inhomogeneousBanner

/-- Every proper local edge colouring of `inhomogeneousBanner` (including that produced by
`exists_isLocalEdgeColoring`) assigns edge `3` a colour strictly below `Δ + π`. -/
theorem inhomogeneousBanner_edge_three_lt_global_of_isLocalEdgeColoring
    {ϕ : inhomogeneousBanner.EdgeColoring ℕ+}
    (hϕ : IsLocalEdgeColoring inhomogeneousBanner ϕ) :
    (ϕ ⟨3, by simp⟩ : ℕ) <
      inhomogeneousBanner.maxIncidenceCount + inhomogeneousBanner.maxMultiplicity := by
  obtain ⟨hlink, _, hlt_glob⟩ := inhomogeneousBanner_edge_three_local_bound_lt_global
  exact (isLocalEdgeColoring_iff.mp hϕ hlink).trans_lt hlt_glob

/-- Combined existence and tightness on `uniformTriangle m`: for every `1 ≤ m`,
`exists_isLocalEdgeColoring` yields a proper local edge colouring, while no proper edge colouring
strictly decreases the local bound on every edge. -/
theorem exists_and_sharp_isLocalEdgeColoring_uniformTriangle {m : ℕ} (hm : 1 ≤ m) :
    (∃ ϕ : (uniformTriangle m).EdgeColoring ℕ+, IsLocalEdgeColoring (uniformTriangle m) ϕ) ∧
    ¬ ∃ ϕ : (uniformTriangle m).EdgeColoring ℕ+,
        ∀ ⦃e : E(uniformTriangle m)⦄ ⦃x y : Fin 3⦄, (uniformTriangle m).IsLink e.1 x y →
          (ϕ e : ℕ) < max ((uniformTriangle m).degree x + maxMultiplicityAt (uniformTriangle m) x)
            ((uniformTriangle m).degree y + maxMultiplicityAt (uniformTriangle m) y) :=
  ⟨exists_isLocalEdgeColoring (uniformTriangle m), not_exists_edgeColoring_lt_uniformTriangle hm⟩

/-- Direct instantiation of `simpleGraph_exists_isLocalEdgeColoring_le_of_isAcyclic_degree_eq` on
the cyclic, non-bipartite graph `pendantTriangle` at `k = 3`, whose degree-`3` locus induces a
non-empty acyclic `K₂` subgraph. -/
theorem exists_isLocalEdgeColoring_le_three_pendantTriangle :
    ∃ ϕ : (Graph.ofSimpleGraph pendantTriangle).EdgeColoring ℕ+,
      IsLocalEdgeColoring (Graph.ofSimpleGraph pendantTriangle) ϕ ∧
        ∀ e : E(Graph.ofSimpleGraph pendantTriangle), (ϕ e : ℕ) ≤ 3 :=
  simpleGraph_exists_isLocalEdgeColoring_le_of_isAcyclic_degree_eq
    pendantTriangle pendantTriangle_maxDegree.le isAcyclic_induce_pendantTriangle_degree_eq_three

/-- Hypothesis-sharpness companion to
`simpleGraph_exists_isLocalEdgeColoring_le_of_isAcyclic_degree_eq` on `completeGraph (Fin 3)` at
`k = 2`: `(completeGraph (Fin 3)).maxDegree ≤ 2` holds, the degree-`2` locus fails to be acyclic,
and no proper local edge colouring into `{1, 2}` exists. -/
theorem completeGraph_fin_three_sharpness_of_isAcyclic :
    (completeGraph (Fin 3)).maxDegree ≤ 2 ∧
    ¬ ((completeGraph (Fin 3)).induce
        {v : Fin 3 | (completeGraph (Fin 3)).degree v = 2}).IsAcyclic ∧
    ¬ ∃ ϕ : (Graph.ofSimpleGraph (completeGraph (Fin 3))).EdgeColoring ℕ+,
        IsLocalEdgeColoring (Graph.ofSimpleGraph (completeGraph (Fin 3))) ϕ ∧
          ∀ e : E(Graph.ofSimpleGraph (completeGraph (Fin 3))), (ϕ e : ℕ) ≤ 2 :=
  ⟨completeGraph_fin_three_maxDegree.le,
    not_isAcyclic_induce_completeGraph_fin_three_degree_eq_two,
    not_exists_localEdgeColoring_le_two_completeGraph_fin_three⟩

end BenchmarkInstantiations

section JointHypothesisWitnesses

private def k3Graph : Graph (Fin 3) (Sym2 (Fin 3)) :=
  Graph.ofSimpleGraph (completeGraph (Fin 3))

private instance : k3Graph.Simple := by
  dsimp [k3Graph]; infer_instance

private instance : Finite E(k3Graph) := by
  dsimp [k3Graph]; rw [Graph.edgeSet_ofSimpleGraph]; infer_instance

private instance : Fintype V(k3Graph) := by
  dsimp [k3Graph]; rw [Graph.vertexSet_ofSimpleGraph]; infer_instance

private def k3Edge01 : E(k3Graph) :=
  ⟨s(0, 1), by dsimp [k3Graph]; rw [Graph.edgeSet_ofSimpleGraph]; decide⟩

private def k3Edge02 : E(k3Graph) :=
  ⟨s(0, 2), by dsimp [k3Graph]; rw [Graph.edgeSet_ofSimpleGraph]; decide⟩

private def k3Edge12 : E(k3Graph) :=
  ⟨s(1, 2), by dsimp [k3Graph]; rw [Graph.edgeSet_ofSimpleGraph]; decide⟩

private lemma k3Edge_cases (f : E(k3Graph)) :
    f = k3Edge01 ∨ f = k3Edge02 ∨ f = k3Edge12 := by
  rcases f with ⟨s, hb⟩
  dsimp [k3Graph] at hb
  rw [Graph.edgeSet_ofSimpleGraph] at hb
  induction s using Sym2.ind with
  | h a b =>
    rw [mem_edgeSet] at hb
    have hFin : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hFin a with rfl | rfl | rfl <;> rcases hFin b with rfl | rfl | rfl
    · exact absurd rfl hb
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Subtype.ext Sym2.eq_swap)
    · exact absurd rfl hb
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))
    · exact Or.inr (Or.inr (Subtype.ext Sym2.eq_swap))
    · exact absurd rfl hb

private lemma k3Edge01_ne_02 : k3Edge01 ≠ k3Edge02 := by
  intro h; have := congrArg Subtype.val h; revert this; decide

private lemma k3Edge01_ne_12 : k3Edge01 ≠ k3Edge12 := by
  intro h; have := congrArg Subtype.val h; revert this; decide

private lemma k3Edge02_ne_12 : k3Edge02 ≠ k3Edge12 := by
  intro h; have := congrArg Subtype.val h; revert this; decide

private lemma k3_degree (v : Fin 3) : k3Graph.degree v = 2 := by
  dsimp [k3Graph]; rw [Graph.degree_ofSimpleGraph]; exact completeGraph_fin_three_degree v

private lemma k3_maxMultiplicityAt (v : Fin 3) : maxMultiplicityAt k3Graph v = 1 := by
  have hinc : k3Graph.Inc s(v, v + 1) v := by
    dsimp [k3Graph]; rw [Graph.inc_ofSimpleGraph]; fin_cases v <;> decide
  exact maxMultiplicityAt_eq_one_of_simple hinc

private noncomputable def k3PartialColoring : E(k3Graph) → Option ℕ+ := by
  classical
  exact fun f ↦ if f = k3Edge02 then some 1 else if f = k3Edge12 then some 2 else none

private lemma k3PartialColoring_01 : k3PartialColoring k3Edge01 = none := by
  classical
  simp [k3PartialColoring, k3Edge01_ne_02, k3Edge01_ne_12]

private lemma k3PartialColoring_02 : k3PartialColoring k3Edge02 = some 1 := by
  classical
  simp [k3PartialColoring]

private lemma k3PartialColoring_12 : k3PartialColoring k3Edge12 = some 2 := by
  classical
  simp [k3PartialColoring, k3Edge02_ne_12.symm]

private lemma k3PartialColoring_isProperLocal :
    IsProperLocalKColoring k3Graph 2 k3PartialColoring := by
  refine isProperLocalKColoring_iff.mpr ⟨?_, ?_, ?_⟩
  · intro f₁ f₂ x c h₁ h₂ hc₁ hc₂
    rcases k3Edge_cases f₁ with rfl | rfl | rfl <;>
      rcases k3Edge_cases f₂ with rfl | rfl | rfl
    all_goals
      simp only [k3PartialColoring_01, k3PartialColoring_02, k3PartialColoring_12,
        reduceCtorEq, Option.some.injEq] at hc₁ hc₂
    all_goals first | rfl | (obtain rfl := hc₁; cases hc₂)
  · intro f c hc
    obtain ⟨x, y, hxy⟩ := k3Graph.exists_isLink_of_mem_edgeSet f.2
    refine ⟨x, hxy.inc_left, ?_⟩
    rw [k3_degree, k3_maxMultiplicityAt]
    rcases k3Edge_cases f with rfl | rfl | rfl <;>
      simp only [k3PartialColoring_01, k3PartialColoring_02, k3PartialColoring_12,
        reduceCtorEq, Option.some.injEq] at hc
    · subst hc; decide
    · subst hc; decide
  · intro f c hc
    rcases k3Edge_cases f with rfl | rfl | rfl <;>
      simp only [k3PartialColoring_01, k3PartialColoring_02, k3PartialColoring_12,
        reduceCtorEq, Option.some.injEq] at hc
    · subst hc; decide
    · subst hc; decide

private lemma k3_safeColors_eq :
    safeColors k3Graph 2 k3PartialColoring 0 = {2} ∧
    safeColors k3Graph 2 k3PartialColoring 1 = {1} ∧
    safeColors k3Graph 2 k3PartialColoring 2 = ∅ := by
  have hinc02_0 : k3Graph.Inc k3Edge02.1 0 := by
    dsimp [k3Graph, k3Edge02]; rw [Graph.inc_ofSimpleGraph]; decide
  have hinc02_2 : k3Graph.Inc k3Edge02.1 2 := by
    dsimp [k3Graph, k3Edge02]; rw [Graph.inc_ofSimpleGraph]; decide
  have hinc12_1 : k3Graph.Inc k3Edge12.1 1 := by
    dsimp [k3Graph, k3Edge12]; rw [Graph.inc_ofSimpleGraph]; decide
  have hinc12_2 : k3Graph.Inc k3Edge12.1 2 := by
    dsimp [k3Graph, k3Edge12]; rw [Graph.inc_ofSimpleGraph]; decide
  refine ⟨?_, ?_, ?_⟩
  · ext n; simp only [mem_safeColors_iff, k3_degree, k3_maxMultiplicityAt, Finset.mem_singleton]
    refine ⟨fun ⟨h1, h2, _, hmiss⟩ ↦ ?_, ?_⟩
    · have hne1 : (1 : ℕ) ≠ n := hmiss hinc02_0 k3PartialColoring_02
      omega
    · rintro rfl
      refine ⟨by decide, by decide, by decide, fun f a hf ha ↦ ?_⟩
      rcases k3Edge_cases f with rfl | rfl | rfl
      · simp [k3PartialColoring_01] at ha
      · rw [k3PartialColoring_02] at ha; obtain rfl := Option.some.inj ha; decide
      · have hnot : ¬ k3Graph.Inc k3Edge12.1 0 := by
          dsimp [k3Graph, k3Edge12]; rw [Graph.inc_ofSimpleGraph]; decide
        exact absurd hf hnot
  · ext n; simp only [mem_safeColors_iff, k3_degree, k3_maxMultiplicityAt, Finset.mem_singleton]
    refine ⟨fun ⟨h1, h2, _, hmiss⟩ ↦ ?_, ?_⟩
    · have hne2 : (2 : ℕ) ≠ n := hmiss hinc12_1 k3PartialColoring_12
      omega
    · rintro rfl
      refine ⟨by decide, by decide, by decide, fun f a hf ha ↦ ?_⟩
      rcases k3Edge_cases f with rfl | rfl | rfl
      · simp [k3PartialColoring_01] at ha
      · have hnot : ¬ k3Graph.Inc k3Edge02.1 1 := by
          dsimp [k3Graph, k3Edge02]; rw [Graph.inc_ofSimpleGraph]; decide
        exact absurd hf hnot
      · rw [k3PartialColoring_12] at ha; obtain rfl := Option.some.inj ha; decide
  · ext n; simp only [mem_safeColors_iff, k3_degree, k3_maxMultiplicityAt,
      Finset.notMem_empty, iff_false]
    rintro ⟨h1, h2, _, hmiss⟩
    have hne1 : (1 : ℕ) ≠ n := hmiss hinc02_2 k3PartialColoring_02
    have hne2 : (2 : ℕ) ≠ n := hmiss hinc12_2 k3PartialColoring_12
    omega

/-- Unconditional non-degenerate joint-hypothesis witness on $K_3$ ($k = 2$) for
`IsMinPotentialUncoloredPair` and `local_fan_inequality`:
`k3Graph` has maximum degree `2`, `k3PartialColoring` is a minimum-potential proper local
`[2]`-colouring leaving `k3Edge01` uncoloured, admits no improving Vizing chain, and admits a
maximal multi-fan of length `2` (`|V(F)| = 2`). -/
theorem exists_minPotentialUncoloredPair_and_local_fan_inequality_witness :
    ∃ (G : Graph (Fin 3) (Sym2 (Fin 3))) (_ : G.Loopless) (_ : Finite E(G)) (k : ℕ)
      (ϕ : E(G) → Option ℕ+) (e : E(G)) (x : Fin 3) (F : List (E(G) × Fin 3)),
      2 ≤ k ∧ G.maxIncidenceCount ≤ k ∧ IsProperLocalKColoring G k ϕ ∧
      (∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G k ϕ C) ∧
      ϕ e = none ∧ IsMinPotentialUncoloredPair G k ϕ e ∧
      IsMaximalMultiFan G k ϕ e x F ∧ (multiFanVertexFinset F).card = 2 := by
  have hΔ : k3Graph.maxIncidenceCount ≤ 2 := by
    rw [maxIncidenceCount_le_iff_degree_le]
    intro z _
    rw [k3_degree]
  have hpot_eq : potential k3Graph 2 k3PartialColoring = 2 := by
    rw [potential_def, tsum_fintype]
    have hsum : ∑ v : V(k3Graph), (safeColors k3Graph 2 k3PartialColoring v.1).card =
        ∑ v : Fin 3, (safeColors k3Graph 2 k3PartialColoring v).card := by
      exact Fintype.sum_bijective (fun x : V(k3Graph) ↦ x.1)
        ⟨Subtype.val_injective, fun v ↦ ⟨⟨v, by simp [k3Graph]⟩, rfl⟩⟩ _ _ fun _ ↦ rfl
    rw [hsum, Fin.sum_univ_three, k3_safeColors_eq.1, k3_safeColors_eq.2.1,
      k3_safeColors_eq.2.2]
    decide
  have hmin_pair : IsMinPotentialUncoloredPair k3Graph 2 k3PartialColoring k3Edge01 := by
    refine isMinPotentialUncoloredPair_iff.mpr
      ⟨k3PartialColoring_isProperLocal, fun ψ hψ ↦ ?_, k3PartialColoring_01⟩
    rw [hpot_eq]
    have hnot_tot : ¬ ∀ f : E(k3Graph), (ψ f).isSome := fun htot ↦
      not_exists_edgeColoring_le_two_completeGraph_fin_three
        ⟨hψ.toEdgeColoring htot, hψ.coe_toEdgeColoring_le htot⟩
    push Not at hnot_tot
    obtain ⟨f₀, hf₀⟩ := hnot_tot
    have hf₀_none : ψ f₀ = none := Option.not_isSome_iff_eq_none.mp hf₀
    obtain ⟨u, v, huv⟩ := k3Graph.exists_isLink_of_mem_edgeSet f₀.2
    have hcu := coloredDegree_add_one_le_degree_of_none huv.inc_left hf₀_none
    have hcv := coloredDegree_add_one_le_degree_of_none huv.inc_right hf₀_none
    rw [k3_degree] at hcu hcv
    have hpu := min_le_card_safeColors_add_coloredDegree 2 ψ u
    have hpv := min_le_card_safeColors_add_coloredDegree 2 ψ v
    rw [k3_degree, k3_maxMultiplicityAt] at hpu hpv
    have hsu : 1 ≤ (safeColors k3Graph 2 ψ u).card := by omega
    have hsv : 1 ≤ (safeColors k3Graph 2 ψ v).card := by omega
    let vu : V(k3Graph) := ⟨u, huv.left_mem⟩
    let vv : V(k3Graph) := ⟨v, huv.right_mem⟩
    have huv_sub : vu ≠ vv := fun h ↦ huv.ne (congrArg Subtype.val h)
    have hle_sum : ∑ z ∈ ({vu, vv} : Finset V(k3Graph)), (safeColors k3Graph 2 ψ z.1).card ≤
        potential k3Graph 2 ψ := by
      rw [potential_def, tsum_fintype]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    rw [Finset.sum_pair huv_sub] at hle_sum
    dsimp only [vu, vv] at hle_sum
    exact (by omega : 2 ≤ (safeColors k3Graph 2 ψ u).card +
      (safeColors k3Graph 2 ψ v).card).trans hle_sum
  have hno_imp := no_improving_vizing_of_isMinPotentialUncoloredPair hmin_pair
  let F : List (E(k3Graph) × Fin 3) := [(k3Edge01, 1), (k3Edge02, 2)]
  have hlink01 : k3Graph.IsLink k3Edge01.1 0 1 := by
    dsimp [k3Graph, k3Edge01]; rw [Graph.ofSimpleGraph_isLink]; exact ⟨rfl, by decide⟩
  have hlink02 : k3Graph.IsLink k3Edge02.1 0 2 := by
    dsimp [k3Graph, k3Edge02]; rw [Graph.ofSimpleGraph_isLink]; exact ⟨rfl, by decide⟩
  have hF_fan : IsMultiFan k3Graph 2 k3PartialColoring k3Edge01 0 F := by
    refine isMultiFan_iff.mpr ⟨by simp [F], ?_, fun _ ↦ rfl, fun i hi ↦ ?_, fun i hi hpos ↦ ?_⟩
    · simp [F, k3Edge01_ne_02]
    · rcases (show i = 0 ∨ i = 1 by simp [F] at hi; omega) with rfl | rfl
      · exact hlink01
      · exact hlink02
    · obtain rfl : i = 1 := by simp [F] at hi; omega
      refine ⟨0, Nat.one_pos, 1, k3PartialColoring_02, ?_⟩
      change (1 : ℕ) ∈ safeColors k3Graph 2 k3PartialColoring 1
      rw [k3_safeColors_eq.2.1]; simp
  have hF_max : IsMaximalMultiFan k3Graph 2 k3PartialColoring k3Edge01 0 F := by
    refine isMaximalMultiFan_iff.mpr ⟨hF_fan, fun e' y' hF' ↦ ?_⟩
    have hnd := (isMultiFan_iff.mp hF').2.1
    have hlink2 := (isMultiFan_iff.mp hF').2.2.2.1 2 (by simp [F])
    simp only [F, List.cons_append, List.nil_append,
      List.getElem_cons_succ, List.getElem_cons_zero] at hlink2
    rcases k3Edge_cases e' with rfl | rfl | rfl
    · simp [F] at hnd
    · simp [F] at hnd
    · have hinc0 : k3Graph.Inc k3Edge12.1 0 := hlink2.inc_left
      have hnot : ¬ k3Graph.Inc k3Edge12.1 0 := by
        dsimp [k3Graph, k3Edge12]; rw [Graph.inc_ofSimpleGraph]; decide
      exact absurd hinc0 hnot
  have hcard_V : (multiFanVertexFinset F).card = 2 := by
    classical
    have hne12 : (1 : Fin 3) ≠ 2 := by decide
    rw [multiFanVertexFinset_def]
    simp [F, hne12]
  exact ⟨k3Graph, inferInstance, inferInstance, 2, k3PartialColoring, k3Edge01, 0, F,
    le_rfl, hΔ, k3PartialColoring_isProperLocal, hno_imp, k3PartialColoring_01, hmin_pair,
    hF_max, hcard_V⟩

/-- Unconditional non-degenerate joint-hypothesis witness on $K_3$ ($k = 2$) for `goodShift`,
attaining exact potential equality along the safe 2-chain `[k3Edge01, k3Edge02]`. -/
theorem exists_goodShift_witness :
    ∃ (G : Graph (Fin 3) (Sym2 (Fin 3))) (_ : G.Loopless) (_ : Finite E(G)) (k : ℕ)
      (ϕ : E(G) → Option ℕ+) (e e' : E(G)) (x y z : Fin 3),
      IsProperLocalKColoring G k ϕ ∧ IsSafeChain G ϕ [e, e'] ∧
      G.IsLink e.1 x y ∧ G.IsLink e'.1 x z ∧
      potential G k (chainShift ϕ [e, e']) = potential G k ϕ := by
  have hlink01 : k3Graph.IsLink k3Edge01.1 0 1 := by
    dsimp [k3Graph, k3Edge01]; rw [Graph.ofSimpleGraph_isLink]; exact ⟨rfl, by decide⟩
  have hlink02 : k3Graph.IsLink k3Edge02.1 0 2 := by
    dsimp [k3Graph, k3Edge02]; rw [Graph.ofSimpleGraph_isLink]; exact ⟨rfl, by decide⟩
  have hmiss1 : IsColorMissing k3Graph k3PartialColoring 1 1 :=
    (coe_mem_safeColors_iff.mp (by rw [k3_safeColors_eq.2.1]; simp :
      ((1 : ℕ+) : ℕ) ∈ safeColors k3Graph 2 k3PartialColoring 1)).2.2
  have hsafe : IsSafeChain k3Graph k3PartialColoring [k3Edge01, k3Edge02] :=
    isSafeChain_pair_iff.mpr <| isSafeTwoChain_iff.mpr
      ⟨0, 1, 2, 1, hlink01, hlink02, by decide, k3PartialColoring_01, k3PartialColoring_02,
        by rw [k3_degree, k3_maxMultiplicityAt]; decide, hmiss1⟩
  have heq := (goodShift k3PartialColoring_isProperLocal hsafe hlink01 hlink02).2.2.mpr
    ⟨1, k3PartialColoring_02, by rw [k3_degree, k3_maxMultiplicityAt]; decide⟩
  exact ⟨k3Graph, inferInstance, inferInstance, 2, k3PartialColoring, k3Edge01, k3Edge02,
    0, 1, 2, k3PartialColoring_isProperLocal, hsafe, hlink01, hlink02, heq⟩

end JointHypothesisWitnesses

end Papers.arxiv_2306_04173
