module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Marcus Michelen, Fan Wei,
   "The Binomial Random Graph is a Bad Inducer", arXiv:2306.13014,
   https://arxiv.org/abs/2306.13014, DOI: https://doi.org/10.1002/rsa.70067. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13014.KernelExpansion

import Mathlib.Tactic.FinCases

/-!
# Low-Edge Subgraph Classification and Cubic Leading-Term Bounds

This module extracts the low-edge subgraph classification and quantitative leading-term kernel
expansion bounds for *The Binomial Random Graph is a Bad Inducer* (`arXiv:2306.13014`) under
standard Lean axioms:

1. **Support-graph degree bounds and cubic expansion**: $K_3$ is the unique `UnlabeledSubgraph`
   with $e(H) \le 3$ and $\delta(H) \ge 2$, giving the $O(\varepsilon^4)$ cubic expansion around
   `Graphon.const (volume : Measure I) p` for $0$-regular kernels (`Δ.IsRegularOf (0 : ℝ)`).
2. **Low-edge subgraphs and split counts**: canonical definitions and invariants for
   `cherrySubgraph` ($P_2$) and `cycleFourSubgraph` ($C_4$), classification of 1-, 2-, and 4-edge
   subgraphs (`homDensity_eq_meanDegree_of_edgeCount_eq_one`,
   `homDensity_eq_sq_meanDegree_of_edgeCount_eq_two_of_vertexCount_eq_four`,
   `eq_cherrySubgraph_of_edgeCount_eq_two_of_vertexCount_eq_three`,
   `eq_cycleFourSubgraph_of_edgeCount_eq_four`), and computable formulas for
   `subgraphSplitCount F (cherrySubgraph hm) j` and `subgraphSplitCount F (cycleFourSubgraph hm) j`.

## Main declarations

- `Papers.arxiv_2306_13014.eq_cliqueSubgraph_three_of_edgeCount_le_three`,
  `Papers.arxiv_2306_13014.abs_indHomDensity_addKernel_smul_sub_leading_le`,
  `Papers.arxiv_2306_13014.abs_indHomDensity_addKernel_smul_sub_cubic_le`
- `Papers.arxiv_2306_13014.UnlabeledSubgraph.cherrySubgraph`,
  `Papers.arxiv_2306_13014.UnlabeledSubgraph.cycleFourSubgraph`
- `Papers.arxiv_2306_13014.homDensity_eq_meanDegree_of_edgeCount_eq_one`,
  `Papers.arxiv_2306_13014.eq_cherrySubgraph_of_edgeCount_eq_two_of_vertexCount_eq_three`,
  `Papers.arxiv_2306_13014.eq_cycleFourSubgraph_of_edgeCount_eq_four`,
  `Papers.arxiv_2306_13014.homDensity_eq_sq_meanDegree_of_edgeCount_eq_two_of_vertexCount_eq_four`
- `Papers.arxiv_2306_13014.subgraphSplitCount_cherrySubgraph`,
  `Papers.arxiv_2306_13014.subgraphSplitCount_cycleFourSubgraph`

## Source correspondence

- Section 2 (`main.tex`, lines 281–289, 311–328):
  - `\label{cor:local-zero}` -> `eq_cliqueSubgraph_three_of_edgeCount_le_three`,
    `abs_indHomDensity_addKernel_smul_sub_cubic_le`
  - Low-edge subgraph classification for $e(H) \in \{1, 2, 4\}$ -> `cherrySubgraph`,
    `cycleFourSubgraph`, `homDensity_eq_meanDegree_of_edgeCount_eq_one`,
    `homDensity_eq_sq_meanDegree_of_edgeCount_eq_two_of_vertexCount_eq_four`,
    `eq_cherrySubgraph_of_edgeCount_eq_two_of_vertexCount_eq_three`,
    `eq_cycleFourSubgraph_of_edgeCount_eq_four`

## Formalization notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Set SimpleGraph TauCeti.DenseGraphLimits

open scoped unitInterval

namespace Papers.arxiv_2306_13014

section CubicBalancedExpansion

/-- The edge finset of `supportGraph E` has the same cardinality as `E`. -/
theorem card_edgeFinset_supportGraph {V : Type*} {E : Finset (Sym2 V)}
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag) [Fintype (supportGraph E).edgeSet] :
    #(supportGraph E).edgeFinset = E.card := by
  rw [(supportGraph E).edgeFinset_card, ← Nat.card_eq_fintype_card,
    natCard_edgeSet_supportGraph hdiag]

/-- Degree of a vertex in `supportGraph E` expressed as a filtered edge count. -/
theorem supportGraph_degree_eq_card_filter_adj {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} (hsub : E ⊆ (⊤ : SimpleGraph V).edgeFinset) (u : edgeSupport E)
    [DecidableRel (supportGraph E).Adj] :
    (supportGraph E).degree u = #(Finset.univ.filter fun w : V ↦ s(u.1, w) ∈ E) := by
  rw [← (supportGraph E).card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1)
    (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((supportGraph_adj u w).mp (((supportGraph E).mem_neighborFinset u w).mp hw)).1⟩)
    (fun _ _ _ _ ↦ Subtype.ext) (fun w hw ↦ ?_)
  have hwE : s(u.1, w) ∈ E := (Finset.mem_filter.mp hw).2
  exact ⟨⟨w, mem_edgeSupport.mpr ⟨s(u.1, w), hwE, by simp⟩⟩,
    ((supportGraph E).mem_neighborFinset _ _).mpr
      ((supportGraph_adj _ _).mpr ⟨hwE, SimpleGraph.mem_edgeFinset.mp (hsub hwE)⟩), rfl⟩

/-- Any `H : UnlabeledSubgraph V` with `z` vertices and `z.choose 2` edges equals
`cliqueSubgraph`. -/
theorem eq_cliqueSubgraph_of_counts {V : Type*} [Fintype V] {H : UnlabeledSubgraph V}
    {z : ℕ} (hz : 2 ≤ z) (hzm : z ≤ Fintype.card V) (hv : H.vertexCount = z)
    (he : H.edgeCount = z.choose 2) : H = UnlabeledSubgraph.cliqueSubgraph hz hzm := by
  classical
  obtain ⟨E, hdiag, _, hH⟩ := UnlabeledSubgraph.exists_repr H
  have hcliq : H.IsClique := by
    rw [hH, UnlabeledSubgraph.isClique_mk]
    have hU : Fintype.card (edgeSupport E) = z := by
      simpa [hH, UnlabeledSubgraph.vertexCount_mk] using hv
    have hE : E.card = z.choose 2 := by simpa [hH, UnlabeledSubgraph.edgeCount_mk] using he
    have hedge_eq :
        (supportGraph E).edgeFinset = (⊤ : SimpleGraph (edgeSupport E)).edgeFinset :=
      Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono le_top)
        (by rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hU,
          card_edgeFinset_supportGraph hdiag, hE])
    ext u v; rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, hedge_eq,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  obtain ⟨z', _, _, hEq⟩ := UnlabeledSubgraph.exists_cliqueSubgraph_eq_of_isClique hcliq
  have hzz : z' = z := by simpa [hv] using (congrArg UnlabeledSubgraph.vertexCount hEq).symm
  subst hzz; exact hEq

/-- Any `H : UnlabeledSubgraph V` with `2 ≤ H.minDegree` satisfies `3 ≤ H.vertexCount` and
`H.vertexCount ≤ H.edgeCount`. -/
theorem three_le_vertexCount_and_le_edgeCount_of_two_le_minDegree {V : Type*}
    {H : UnlabeledSubgraph V} (hd : 2 ≤ H.minDegree) :
    3 ≤ H.vertexCount ∧ H.vertexCount ≤ H.edgeCount := by
  classical
  obtain ⟨E, hdiag, hne, rfl⟩ := UnlabeledSubgraph.exists_repr H
  obtain ⟨u₀⟩ := nonempty_edgeSupport hne
  have : Nonempty (edgeSupport E) := ⟨u₀⟩
  rw [UnlabeledSubgraph.minDegree_mk] at hd
  have hdeg_ge : ∀ u : edgeSupport E, 2 ≤ (supportGraph E).degree u :=
    fun u ↦ hd.trans ((supportGraph E).minDegree_le_degree u)
  have hu₀_lt := (supportGraph E).degree_lt_card_verts u₀
  have hdeg_u₀ := hdeg_ge u₀
  have hsum : 2 * Fintype.card (edgeSupport E) ≤ 2 * E.card := by
    calc 2 * Fintype.card (edgeSupport E) = ∑ _u : edgeSupport E, 2 := by simp [mul_comm]
      _ ≤ ∑ u : edgeSupport E, (supportGraph E).degree u := Finset.sum_le_sum fun u _ ↦ hdeg_ge u
      _ = 2 * #(supportGraph E).edgeFinset := (supportGraph E).sum_degrees_eq_twice_card_edges
      _ = 2 * E.card := by rw [card_edgeFinset_supportGraph hdiag]
  rw [UnlabeledSubgraph.vertexCount_mk, UnlabeledSubgraph.edgeCount_mk]
  exact ⟨by omega, by omega⟩

/-- $K_3$ is the unique `H : UnlabeledSubgraph V` satisfying `H.edgeCount ≤ 3` and
`2 ≤ H.minDegree`. -/
theorem eq_cliqueSubgraph_three_of_edgeCount_le_three {V : Type*} [Fintype V]
    (hm : 3 ≤ Fintype.card V) {H : UnlabeledSubgraph V} (he : H.edgeCount ≤ 3)
    (hd : 2 ≤ H.minDegree) :
    H = UnlabeledSubgraph.cliqueSubgraph (by decide : 2 ≤ 3) hm := by
  obtain ⟨hv3, hve⟩ := three_le_vertexCount_and_le_edgeCount_of_two_le_minDegree hd
  exact eq_cliqueSubgraph_of_counts (by decide) hm (by omega)
    (by rw [show (3 : ℕ).choose 2 = 3 by decide]; omega)

/-- Leading-term quantitative Taylor bound for `indHomDensity F (W_p + ε • Δ)` when all terms of
edge count `< d` except `H₀` vanish. -/
theorem abs_indHomDensity_addKernel_smul_sub_leading_le {V : Type*} [Fintype V]
    (F : SimpleGraph V) (p : I) (Δ : SymmKernel I (volume : Measure I))
    (H₀ : UnlabeledSubgraph V) {d : ℕ} (hd : H₀.edgeCount < d)
    (hvanish : ∀ H : UnlabeledSubgraph V, H.edgeCount < d → H ≠ H₀ →
      (expansionPoly F H).eval (p : ℝ) * H.homDensity Δ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ε : ℝ), |ε| ≤ 1 →
        ∀ (hε : ∀ x y : I,
            Graphon.const (volume : Measure I) p x y + (ε • Δ) x y ∈ Set.Icc (0 : ℝ) 1),
          |indHomDensity F (addKernel (Graphon.const (volume : Measure I) p) (ε • Δ) hε) -
            (randInducedDensity F (p : ℝ) +
              ε ^ H₀.edgeCount * (expansionPoly F H₀).eval (p : ℝ) * H₀.homDensity Δ)| ≤
            C * |ε| ^ d := by
  classical
  let S := (Finset.univ : Finset (UnlabeledSubgraph V)).filter (fun H ↦ d ≤ H.edgeCount)
  refine ⟨∑ H ∈ S, |(expansionPoly F H).eval (p : ℝ) * H.homDensity Δ|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun ε hε1 hε ↦ ?_⟩
  rw [indHomDensity_addKernel_constGraphon F p (ε • Δ) hε,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun H : UnlabeledSubgraph V ↦
      d ≤ H.edgeCount)]
  have hH₀_mem : H₀ ∈ Finset.univ.filter (fun H : UnlabeledSubgraph V ↦ ¬ d ≤ H.edgeCount) := by
    simp; omega
  have hlow : (∑ H ∈ Finset.univ.filter (fun H : UnlabeledSubgraph V ↦ ¬ d ≤ H.edgeCount),
      (expansionPoly F H).eval (p : ℝ) * H.homDensity (ε • Δ)) =
      ε ^ H₀.edgeCount * (expansionPoly F H₀).eval (p : ℝ) * H₀.homDensity Δ := by
    rw [← Finset.add_sum_erase _ _ hH₀_mem]
    have herase : (∑ H ∈ (Finset.univ.filter
        (fun H : UnlabeledSubgraph V ↦ ¬ d ≤ H.edgeCount)).erase H₀,
        (expansionPoly F H).eval (p : ℝ) * H.homDensity (ε • Δ)) = 0 := by
      refine Finset.sum_eq_zero fun H hH ↦ ?_
      have hlt := lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_of_mem_erase hH)).2
      rw [UnlabeledSubgraph.homDensity_smul, ← mul_assoc, mul_right_comm,
        hvanish H hlt (Finset.ne_of_mem_erase hH), zero_mul]
    rw [herase, add_zero, UnlabeledSubgraph.homDensity_smul]; ring
  rw [hlow, show randInducedDensity F (p : ℝ) +
      ((∑ H ∈ S, (expansionPoly F H).eval (p : ℝ) * H.homDensity (ε • Δ)) +
        ε ^ H₀.edgeCount * (expansionPoly F H₀).eval (p : ℝ) * H₀.homDensity Δ) -
      (randInducedDensity F (p : ℝ) +
        ε ^ H₀.edgeCount * (expansionPoly F H₀).eval (p : ℝ) * H₀.homDensity Δ) =
      ∑ H ∈ S, (expansionPoly F H).eval (p : ℝ) * H.homDensity (ε • Δ) by ring, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H hH ↦ ?_)
  rw [UnlabeledSubgraph.homDensity_smul, ← mul_assoc, mul_right_comm, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (abs_nonneg ε) hε1 (Finset.mem_filter.mp hH).2) (abs_nonneg _)

/-- Scaled-kernel range check: if `|Δ| ≤ M` and `|ε| * M ≤ min p (1 - p)`, then
`Graphon.const (volume : Measure I) p + ε • Δ` takes values in `[0, 1]`. -/
theorem mem_Icc_constGraphon_add_smul {p : I} {Δ : SymmKernel I (volume : Measure I)}
    {M ε : ℝ} (hB : ∀ x y : I, |Δ x y| ≤ M) (hε : |ε| * M ≤ min (p : ℝ) (1 - (p : ℝ))) :
    ∀ x y : I,
      Graphon.const (volume : Measure I) p x y + (ε • Δ) x y ∈ Set.Icc (0 : ℝ) 1 := by
  refine mem_Icc_const_add_of_le_min hε ((isKernelBoundedBy_iff _ _).mpr fun x y ↦ ?_)
  simp only [Set.mem_Icc, ← abs_le, SymmKernel.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hB x y) (abs_nonneg ε)

/-- Quantitative cubic expansion of `indHomDensity F (W_p + ε • Δ)` for any $0$-regular symmetric
kernel `Δ`. -/
theorem abs_indHomDensity_addKernel_smul_sub_cubic_le {V : Type*} [Fintype V]
    (hm : 3 ≤ Fintype.card V) (F : SimpleGraph V) (p : I)
    {Δ : SymmKernel I (volume : Measure I)} (hbal : Δ.IsRegularOf (0 : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ε : ℝ), |ε| ≤ 1 →
        ∀ (hε : ∀ x y : I,
            Graphon.const (volume : Measure I) p x y + (ε • Δ) x y ∈ Set.Icc (0 : ℝ) 1),
          |indHomDensity F (addKernel (Graphon.const (volume : Measure I) p) (ε • Δ) hε) -
            (randInducedDensity F (p : ℝ) +
              ε ^ 3 *
                (expansionPoly F
                  (UnlabeledSubgraph.cliqueSubgraph (by decide : 2 ≤ 3) hm)).eval (p : ℝ) *
                kernelHomDensity (⊤ : SimpleGraph (Fin 3)) Δ)| ≤ C * ε ^ 4 := by
  let K₃ := UnlabeledSubgraph.cliqueSubgraph (by decide : 2 ≤ 3) hm
  obtain ⟨C, hC0, hC⟩ := abs_indHomDensity_addKernel_smul_sub_leading_le F p Δ K₃ (d := 4)
    (by simp [K₃]) fun H hlt hne ↦ by
      have hmin : H.minDegree < 2 := by
        by_contra hge2
        exact hne (eq_cliqueSubgraph_three_of_edgeCount_le_three hm (by omega) (by omega))
      rw [UnlabeledSubgraph.homDensity_eq_zero_of_minDegree_lt_two hmin hbal, mul_zero]
  refine ⟨C, hC0, fun ε hε1 hε ↦ ?_⟩
  simpa [K₃, Even.pow_abs (by decide : Even 4) ε] using hC ε hε1 hε

end CubicBalancedExpansion

section LowEdgeSubgraphs

namespace UnlabeledSubgraph

private def ofFinGraph {V : Type*} [Fintype V] {k : ℕ} (G₀ : SimpleGraph (Fin k))
    (hne : G₀ ≠ ⊥) (hiso : ∀ u : Fin k, ¬ G₀.IsIsolated u) (hm : k ≤ Fintype.card V) :
    UnlabeledSubgraph V :=
  (existsUnique_mk_iso G₀ hne hiso (by simpa using hm)).choose

private theorem ofFinGraph_spec {V : Type*} [Fintype V] {k : ℕ} (G₀ : SimpleGraph (Fin k))
    (hne : G₀ ≠ ⊥) (hiso : ∀ u : Fin k, ¬ G₀.IsIsolated u) (hm : k ≤ Fintype.card V) :
    ∃ (E : Finset (Sym2 V)) (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hneE : E.Nonempty),
      ofFinGraph G₀ hne hiso hm = mk E hdiag hneE ∧ Nonempty (supportGraph E ≃g G₀) := by
  obtain ⟨E, hdiag, hneE, hEq⟩ := exists_repr (ofFinGraph G₀ hne hiso hm)
  exact ⟨E, hdiag, hneE, hEq,
    (existsUnique_mk_iso G₀ hne hiso (by simpa using hm)).choose_spec.1 E hdiag hneE hEq⟩

private theorem ofFinGraph_edgeCount {V : Type*} [Fintype V] {k : ℕ} (G₀ : SimpleGraph (Fin k))
    [DecidableRel G₀.Adj] (hne : G₀ ≠ ⊥) (hiso : ∀ u : Fin k, ¬ G₀.IsIsolated u)
    (hm : k ≤ Fintype.card V) : (ofFinGraph G₀ hne hiso hm).edgeCount = #G₀.edgeFinset := by
  obtain ⟨E, hdiag, _, heq, ⟨φ⟩⟩ := ofFinGraph_spec G₀ hne hiso hm
  rw [heq, edgeCount_mk, ← natCard_edgeSet_supportGraph hdiag, Nat.card_congr φ.mapEdgeSet,
    Nat.card_eq_fintype_card, ← G₀.edgeFinset_card]

private theorem ofFinGraph_vertexCount {V : Type*} [Fintype V] {k : ℕ} (G₀ : SimpleGraph (Fin k))
    (hne : G₀ ≠ ⊥) (hiso : ∀ u : Fin k, ¬ G₀.IsIsolated u) (hm : k ≤ Fintype.card V) :
    (ofFinGraph G₀ hne hiso hm).vertexCount = k := by
  obtain ⟨E, _, _, heq, ⟨φ⟩⟩ := ofFinGraph_spec G₀ hne hiso hm
  rw [heq, vertexCount_mk, SimpleGraph.Iso.card_eq φ, Fintype.card_fin]

private theorem ofFinGraph_homDensity {V : Type*} [Fintype V] {k : ℕ} (G₀ : SimpleGraph (Fin k))
    (hne : G₀ ≠ ⊥) (hiso : ∀ u : Fin k, ¬ G₀.IsIsolated u) (hm : k ≤ Fintype.card V)
    (K : SymmKernel I (volume : Measure I)) :
    (ofFinGraph G₀ hne hiso hm).homDensity K = kernelHomDensity G₀ K := by
  obtain ⟨E, _, _, heq, ⟨φ⟩⟩ := ofFinGraph_spec G₀ hne hiso hm
  rw [heq, homDensity_mk]; exact kernelHomDensity_eq_of_iso φ.symm K

private theorem starGraph_two_ne_bot : (SimpleGraph.starGraph (0 : Fin 3)) ≠ ⊥ :=
  fun h ↦ by have hadj : (SimpleGraph.starGraph (0 : Fin 3)).Adj 0 1 := by decide
             rw [h] at hadj; exact hadj

private theorem starGraph_two_not_isIsolated (u : Fin 3) :
    ¬ (SimpleGraph.starGraph (0 : Fin 3)).IsIsolated u := by
  fin_cases u <;> intro h <;> [exact h 1 (by decide); exact h 0 (by decide); exact h 0 (by decide)]

/-- The unlabeled $2$-edge path / cherry $P_2 = K_{1, 2}$ inside `UnlabeledSubgraph V`. -/
def cherrySubgraph {V : Type*} [Fintype V] (hm : 3 ≤ Fintype.card V) : UnlabeledSubgraph V :=
  ofFinGraph (SimpleGraph.starGraph (0 : Fin 3))
    starGraph_two_ne_bot starGraph_two_not_isIsolated hm

private theorem cherrySubgraph_iso {V : Type*} [Fintype V] (hm : 3 ≤ Fintype.card V) :
    ∃ (E : Finset (Sym2 V)) (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hne : E.Nonempty),
      cherrySubgraph hm = mk E hdiag hne ∧
        Nonempty (supportGraph E ≃g SimpleGraph.starGraph (0 : Fin 3)) :=
  ofFinGraph_spec _ _ _ hm

/-- The edge count of `cherrySubgraph hm` is `2`. -/
@[simp] theorem edgeCount_cherrySubgraph {V : Type*} [Fintype V] (hm : 3 ≤ Fintype.card V) :
    (cherrySubgraph hm).edgeCount = 2 := by rw [cherrySubgraph, ofFinGraph_edgeCount]; decide

/-- The vertex count of `cherrySubgraph hm` is `3`. -/
@[simp] theorem vertexCount_cherrySubgraph {V : Type*} [Fintype V] (hm : 3 ≤ Fintype.card V) :
    (cherrySubgraph hm).vertexCount = 3 := ofFinGraph_vertexCount _ _ _ hm

/-- The homomorphism density of `cherrySubgraph hm` in `K` equals
`kernelHomDensity (starGraph 0) K`. -/
@[simp] theorem homDensity_cherrySubgraph {V : Type*} [Fintype V] (hm : 3 ≤ Fintype.card V)
    (K : SymmKernel I (volume : Measure I)) :
    (cherrySubgraph hm).homDensity K = kernelHomDensity (SimpleGraph.starGraph (0 : Fin 3)) K :=
  ofFinGraph_homDensity _ _ _ hm K

private theorem cycleGraph_four_ne_bot : (SimpleGraph.cycleGraph 4) ≠ ⊥ :=
  fun h ↦ by have hadj : (SimpleGraph.cycleGraph 4).Adj 0 1 := by decide
             rw [h] at hadj; exact hadj

private theorem cycleGraph_four_not_isIsolated (u : Fin 4) :
    ¬ (SimpleGraph.cycleGraph 4).IsIsolated u := by
  fin_cases u <;> intro h <;>
    [exact h 1 (by decide); exact h 2 (by decide); exact h 3 (by decide); exact h 0 (by decide)]

/-- The unlabeled $4$-cycle $C_4$ inside `UnlabeledSubgraph V`. -/
def cycleFourSubgraph {V : Type*} [Fintype V] (hm : 4 ≤ Fintype.card V) : UnlabeledSubgraph V :=
  ofFinGraph (SimpleGraph.cycleGraph 4) cycleGraph_four_ne_bot cycleGraph_four_not_isIsolated hm

private theorem cycleFourSubgraph_iso {V : Type*} [Fintype V] (hm : 4 ≤ Fintype.card V) :
    ∃ (E : Finset (Sym2 V)) (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hne : E.Nonempty),
      cycleFourSubgraph hm = mk E hdiag hne ∧
        Nonempty (supportGraph E ≃g SimpleGraph.cycleGraph 4) :=
  ofFinGraph_spec _ _ _ hm

/-- The edge count of `cycleFourSubgraph hm` is `4`. -/
@[simp] theorem edgeCount_cycleFourSubgraph {V : Type*} [Fintype V] (hm : 4 ≤ Fintype.card V) :
    (cycleFourSubgraph hm).edgeCount = 4 := by
  rw [cycleFourSubgraph, ofFinGraph_edgeCount]; decide

/-- The vertex count of `cycleFourSubgraph hm` is `4`. -/
@[simp] theorem vertexCount_cycleFourSubgraph {V : Type*} [Fintype V] (hm : 4 ≤ Fintype.card V) :
    (cycleFourSubgraph hm).vertexCount = 4 := ofFinGraph_vertexCount _ _ _ hm

/-- The minimum degree of `cycleFourSubgraph hm` is `2`. -/
@[simp] theorem minDegree_cycleFourSubgraph {V : Type*} [Fintype V] (hm : 4 ≤ Fintype.card V) :
    (cycleFourSubgraph hm).minDegree = 2 := by
  classical
  obtain ⟨E, _, hne, heq, ⟨φ⟩⟩ := cycleFourSubgraph_iso hm
  have : Nonempty (edgeSupport E) := nonempty_edgeSupport hne
  rw [heq, minDegree_mk]
  have hdeg (u : edgeSupport E) : (supportGraph E).degree u = 2 :=
    ((SimpleGraph.card_neighborSet_eq_degree _ _).symm.trans
      ((Fintype.card_congr (φ.mapNeighborSet u)).trans
        (SimpleGraph.card_neighborSet_eq_degree _ _))).trans
      (by generalize φ u = i; fin_cases i <;> decide)
  refine le_antisymm ?_ (SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun u ↦ (hdeg u).ge)
  obtain ⟨u₀⟩ := ‹Nonempty (edgeSupport E)›
  exact ((supportGraph E).minDegree_le_degree u₀).trans_eq (hdeg u₀)

/-- The homomorphism density of `cycleFourSubgraph hm` in `K` equals
`kernelHomDensity (cycleGraph 4) K`. -/
@[simp] theorem homDensity_cycleFourSubgraph {V : Type*} [Fintype V] (hm : 4 ≤ Fintype.card V)
    (K : SymmKernel I (volume : Measure I)) :
    (cycleFourSubgraph hm).homDensity K = kernelHomDensity (SimpleGraph.cycleGraph 4) K :=
  ofFinGraph_homDensity _ _ _ hm K

end UnlabeledSubgraph

/-- Any `H : UnlabeledSubgraph V` with `H.edgeCount = 1` satisfies
`H.homDensity Δ = Δ.meanDegree`. -/
theorem homDensity_eq_meanDegree_of_edgeCount_eq_one {V : Type*} [Finite V]
    {H : UnlabeledSubgraph V} (he : H.edgeCount = 1)
    (Δ : SymmKernel I (volume : Measure I)) :
    H.homDensity Δ = Δ.meanDegree := by
  classical
  cases nonempty_fintype V
  have hv2 : H.vertexCount = 2 := by
    refine le_antisymm ?_ H.two_le_vertexCount
    obtain ⟨E, _, _, hH⟩ := UnlabeledSubgraph.exists_repr H
    obtain ⟨e, he1⟩ := Finset.card_eq_one.mp
      (by simpa [hH, UnlabeledSubgraph.edgeCount_mk] using he : E.card = 1)
    rw [hH, UnlabeledSubgraph.vertexCount_mk, Fintype.card_coe, he1]
    induction e using Sym2.ind with
    | _ a b =>
      have hsub : edgeSupport {s(a, b)} ⊆ ({a, b} : Finset V) :=
        fun v hv ↦ by simpa [mem_edgeSupport] using hv
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le a {b})
  have hEq := eq_cliqueSubgraph_of_counts (le_rfl : 2 ≤ 2)
    (hv2 ▸ H.vertexCount_le_card) hv2 he
  rw [hEq, UnlabeledSubgraph.homDensity_cliqueSubgraph,
    ← SymmKernel.meanDegree_eq_kernelHomDensity_top_fin_two]

/-- Every `H : UnlabeledSubgraph V` with `H.edgeCount = 2` has `H.vertexCount = 3` or
`H.vertexCount = 4`. -/
theorem vertexCount_eq_three_or_four_of_edgeCount_eq_two {V : Type*}
    {H : UnlabeledSubgraph V} (he : H.edgeCount = 2) :
    H.vertexCount = 3 ∨ H.vertexCount = 4 := by
  classical
  obtain ⟨E, hdiag, hne, rfl⟩ := UnlabeledSubgraph.exists_repr H
  rw [UnlabeledSubgraph.edgeCount_mk] at he
  have hv2 := (UnlabeledSubgraph.mk E hdiag hne).two_le_vertexCount
  rw [UnlabeledSubgraph.vertexCount_mk] at hv2 ⊢
  have hne2 : Fintype.card (edgeSupport E) ≠ 2 := fun h2 ↦ by
    have hle := (supportGraph E).card_edgeFinset_le_card_choose_two
    rw [card_edgeFinset_supportGraph hdiag, he, h2] at hle; norm_num at hle
  have hle4 : Fintype.card (edgeSupport E) ≤ 4 := by
    calc Fintype.card (edgeSupport E) = ∑ _u : edgeSupport E, 1 := by simp
      _ ≤ ∑ u : edgeSupport E, (supportGraph E).degree u := Finset.sum_le_sum fun u _ ↦
          ((supportGraph E).degree_pos u).mpr (supportGraph_not_isIsolated hdiag u)
      _ = 2 * #(supportGraph E).edgeFinset := (supportGraph E).sum_degrees_eq_twice_card_edges
      _ = 4 := by rw [card_edgeFinset_supportGraph hdiag, he]
  omega

private theorem exists_comap_fin {V : Type*} {H : UnlabeledSubgraph V} {k c : ℕ}
    (hv : H.vertexCount = k) (he : H.edgeCount = c) :
    ∃ (E : Finset (Sym2 V)) (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hne : E.Nonempty)
      (G' : SimpleGraph (Fin k)) (_ : DecidableRel G'.Adj),
      H = UnlabeledSubgraph.mk E hdiag hne ∧ Nonempty (G' ≃g supportGraph E) ∧
        #G'.edgeFinset = c ∧ (∀ i : Fin k, ∃ d ∈ G'.edgeFinset, i ∈ d) ∧
        (2 ≤ H.minDegree →
          ∀ i : Fin k, 2 ≤ #(Finset.univ.filter fun j ↦ s(i, j) ∈ G'.edgeFinset)) := by
  classical
  obtain ⟨E, hdiag, hne, rfl⟩ := UnlabeledSubgraph.exists_repr H
  rw [UnlabeledSubgraph.edgeCount_mk] at he; rw [UnlabeledSubgraph.vertexCount_mk] at hv
  let e₀ : Fin k ≃ edgeSupport E :=
    (Fintype.equivOfCardEq (hv.trans (Fintype.card_fin k).symm)).symm
  let G' : SimpleGraph (Fin k) := (supportGraph E).comap e₀
  let ψ₀ : G' ≃g supportGraph E := { toEquiv := e₀, map_rel_iff' := Iff.rfl }
  refine ⟨E, hdiag, hne, G', inferInstance, rfl, ⟨ψ₀⟩, ?_, ?_, ?_⟩
  · rw [G'.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_congr ψ₀.mapEdgeSet,
      natCard_edgeSet_supportGraph hdiag, he]
  · intro i; by_contra hno
    refine supportGraph_not_isIsolated hdiag (e₀ i) fun w hw ↦ ?_
    obtain ⟨j, rfl⟩ := e₀.surjective w
    exact hno ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr hw, by simp⟩
  · intro hd i
    have : Nonempty (edgeSupport E) := nonempty_edgeSupport hne
    rw [UnlabeledSubgraph.minDegree_mk] at hd
    have hnb : (Finset.univ.filter fun j : Fin k ↦ s(i, j) ∈ G'.edgeFinset) =
        G'.neighborFinset i := by ext j; simp
    rw [hnb, G'.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree,
      Fintype.card_congr (ψ₀.mapNeighborSet i), SimpleGraph.card_neighborSet_eq_degree]
    exact hd.trans ((supportGraph E).minDegree_le_degree (e₀ i))

private def isoOfEdgeFinset {U W : Type*} [Fintype W] {H₀ : SimpleGraph U} {G' : SimpleGraph W}
    [DecidableRel G'.Adj] {S : Finset (Sym2 W)} (hS : G'.edgeFinset = S) (e : U ≃ W)
    (hadj : ∀ a b : U, s(e a, e b) ∈ S ↔ H₀.Adj a b) : G' ≃g H₀ where
  toEquiv := e.symm
  map_rel_iff' {x y} := by
    obtain ⟨a, rfl⟩ := e.surjective x; obtain ⟨b, rfl⟩ := e.surjective y
    simp only [Equiv.symm_apply_apply, ← hadj a b, ← hS, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet]

/-- If `H.edgeCount = 2` and `H.vertexCount = 3`, then `H` is the cherry `cherrySubgraph hm`. -/
theorem eq_cherrySubgraph_of_edgeCount_eq_two_of_vertexCount_eq_three {V : Type*} [Fintype V]
    (hm : 3 ≤ Fintype.card V) {H : UnlabeledSubgraph V} (he : H.edgeCount = 2)
    (hv : H.vertexCount = 3) : H = UnlabeledSubgraph.cherrySubgraph hm := by
  obtain ⟨E, _, _, G', _, rfl, ⟨ψ₀⟩, hcardG', _, _⟩ := exists_comap_fin hv he
  have hmem : G'.edgeFinset ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset.powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨SimpleGraph.edgeFinset_mono le_top, hcardG'⟩
  rw [show (⊤ : SimpleGraph (Fin 3)).edgeFinset.powersetCard 2 =
      {{s(0, 1), s(0, 2)}, {s(0, 1), s(1, 2)}, {s(0, 2), s(1, 2)}} by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hiso : Nonempty (supportGraph E ≃g SimpleGraph.starGraph (0 : Fin 3)) := by
    rcases hmem with h | h | h
    exacts [⟨ψ₀.symm.trans (isoOfEdgeFinset h (Equiv.refl _) (by decide))⟩,
      ⟨ψ₀.symm.trans (isoOfEdgeFinset h (Equiv.swap 0 1) (by decide))⟩,
      ⟨ψ₀.symm.trans (isoOfEdgeFinset h (Equiv.swap 0 2) (by decide))⟩]
  obtain ⟨_, _, _, heq', ⟨φ⟩⟩ := UnlabeledSubgraph.cherrySubgraph_iso hm
  obtain ⟨ψ⟩ := hiso; rw [heq']; exact UnlabeledSubgraph.mk_eq_mk_iff.mpr ⟨ψ.trans φ.symm⟩

/-- If `H.edgeCount = 2` and `H.vertexCount = 4`, then `H.homDensity Δ = Δ.meanDegree ^ 2`. -/
theorem homDensity_eq_sq_meanDegree_of_edgeCount_eq_two_of_vertexCount_eq_four {V : Type*}
    {H : UnlabeledSubgraph V} (he : H.edgeCount = 2) (hv : H.vertexCount = 4)
    (Δ : SymmKernel I (volume : Measure I)) : H.homDensity Δ = Δ.meanDegree ^ 2 := by
  obtain ⟨E, _, _, G', _, rfl, ⟨ψ₀⟩, hcardG', hcov, _⟩ := exists_comap_fin hv he
  have hmem : G'.edgeFinset ∈
      ((⊤ : SimpleGraph (Fin 4)).edgeFinset.powersetCard 2).filter
        (fun S : Finset (Sym2 (Fin 4)) ↦ ∀ i : Fin 4, ∃ d ∈ S, i ∈ d) :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨SimpleGraph.edgeFinset_mono le_top, hcardG'⟩, hcov⟩
  rw [show ((⊤ : SimpleGraph (Fin 4)).edgeFinset.powersetCard 2).filter
        (fun S : Finset (Sym2 (Fin 4)) ↦ ∀ i : Fin 4, ∃ d ∈ S, i ∈ d) =
      {{s(0, 1), s(2, 3)}, {s(0, 2), s(1, 3)}, {s(0, 3), s(1, 2)}} by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  let eq₀ : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  have hiso : Nonempty (G' ≃g ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)))) := by
    rcases hmem with h | h | h
    exacts [⟨isoOfEdgeFinset h eq₀ (by decide)⟩,
      ⟨isoOfEdgeFinset h (eq₀.trans (Equiv.swap (1 : Fin 4) 2)) (by decide)⟩,
      ⟨isoOfEdgeFinset h (eq₀.trans (Equiv.swap (1 : Fin 4) 3)) (by decide)⟩]
  obtain ⟨φ⟩ := hiso
  rw [UnlabeledSubgraph.homDensity_mk, kernelHomDensity_eq_of_iso (φ.symm.trans ψ₀) Δ,
    kernelHomDensity_sum, ← SymmKernel.meanDegree_eq_kernelHomDensity_top_fin_two, sq]

/-- $C_4$ (`cycleFourSubgraph hm`) is the unique `H : UnlabeledSubgraph V` satisfying
`H.edgeCount = 4` and `2 ≤ H.minDegree`. -/
theorem eq_cycleFourSubgraph_of_edgeCount_eq_four {V : Type*} [Fintype V]
    (hm : 4 ≤ Fintype.card V) {H : UnlabeledSubgraph V} (he : H.edgeCount = 4)
    (hd : 2 ≤ H.minDegree) : H = UnlabeledSubgraph.cycleFourSubgraph hm := by
  obtain ⟨_, hve⟩ := three_le_vertexCount_and_le_edgeCount_of_two_le_minDegree hd
  have hne3 : H.vertexCount ≠ 3 := fun h3 ↦ by
    classical
    obtain ⟨E, hdiag, _, hH⟩ := UnlabeledSubgraph.exists_repr H
    have hle := (supportGraph E).card_edgeFinset_le_card_choose_two
    have he' : E.card = 4 := by simpa [hH, UnlabeledSubgraph.edgeCount_mk] using he
    have h3' : Fintype.card (edgeSupport E) = 3 := by
      simpa [hH, UnlabeledSubgraph.vertexCount_mk] using h3
    rw [card_edgeFinset_supportGraph hdiag, he', h3'] at hle; norm_num at hle
  obtain ⟨E, _, _, G', _, rfl, ⟨ψ₀⟩, hcardG', _, hdeg2⟩ :=
    exists_comap_fin (by omega : H.vertexCount = 4) he
  have hmem : G'.edgeFinset ∈
      ((⊤ : SimpleGraph (Fin 4)).edgeFinset.powersetCard 4).filter
        (fun S : Finset (Sym2 (Fin 4)) ↦
          ∀ i : Fin 4, 2 ≤ #(Finset.univ.filter fun j : Fin 4 ↦ s(i, j) ∈ S)) :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨SimpleGraph.edgeFinset_mono le_top, hcardG'⟩, hdeg2 hd⟩
  rw [show ((⊤ : SimpleGraph (Fin 4)).edgeFinset.powersetCard 4).filter
        (fun S : Finset (Sym2 (Fin 4)) ↦
          ∀ i : Fin 4, 2 ≤ #(Finset.univ.filter fun j : Fin 4 ↦ s(i, j) ∈ S)) =
      {{s(0, 1), s(1, 2), s(2, 3), s(0, 3)}, {s(0, 2), s(1, 2), s(1, 3), s(0, 3)},
       {s(0, 1), s(1, 3), s(2, 3), s(0, 2)}} by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hiso : Nonempty (supportGraph E ≃g SimpleGraph.cycleGraph 4) := by
    rcases hmem with h | h | h
    exacts [⟨ψ₀.symm.trans (isoOfEdgeFinset h (Equiv.refl _) (by decide))⟩,
      ⟨ψ₀.symm.trans (isoOfEdgeFinset h (Equiv.swap 1 2) (by decide))⟩,
      ⟨ψ₀.symm.trans (isoOfEdgeFinset h (Equiv.swap 2 3) (by decide))⟩]
  obtain ⟨_, _, _, heq', ⟨φ⟩⟩ := UnlabeledSubgraph.cycleFourSubgraph_iso hm
  obtain ⟨ψ⟩ := hiso; rw [heq']; exact UnlabeledSubgraph.mk_eq_mk_iff.mpr ⟨ψ.trans φ.symm⟩

/-- Computable formula for `subgraphSplitCount F (cherrySubgraph hm) j`. -/
theorem subgraphSplitCount_cherrySubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hm : 3 ≤ Fintype.card V) (j : ℕ) :
    subgraphSplitCount F (UnlabeledSubgraph.cherrySubgraph hm) j =
      #(((⊤ : SimpleGraph V).edgeFinset.powersetCard 2).filter
        fun E ↦ (E.biUnion Sym2.toFinset).card = 3 ∧ #(E \ F.edgeFinset) = j) := by
  rw [subgraphSplitCount_def]; congr 1; ext E
  rw [mem_subgraphEdgeSets, Finset.mem_filter, Finset.mem_powersetCard]
  have hsup : E.biUnion Sym2.toFinset = edgeSupport E := by ext v; simp [mem_edgeSupport]
  constructor
  · rintro ⟨hsub, _, _, hmk, hj⟩
    have hed := congrArg UnlabeledSubgraph.edgeCount hmk
    have hv := congrArg UnlabeledSubgraph.vertexCount hmk
    rw [UnlabeledSubgraph.edgeCount_mk, UnlabeledSubgraph.edgeCount_cherrySubgraph] at hed
    rw [UnlabeledSubgraph.vertexCount_mk, UnlabeledSubgraph.vertexCount_cherrySubgraph,
      Fintype.card_coe, ← hsup] at hv
    exact ⟨⟨hsub, hed⟩, hv, hj⟩
  · rintro ⟨⟨hsub, hcard2⟩, hv3, hj⟩
    have hdiag : ∀ e ∈ E, ¬ e.IsDiag :=
      fun e he ↦ SimpleGraph.not_isDiag_of_mem_edgeFinset (hsub he)
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨hsub, hdiag, hne, eq_cherrySubgraph_of_edgeCount_eq_two_of_vertexCount_eq_three hm
      ((UnlabeledSubgraph.edgeCount_mk E hdiag hne).trans hcard2) ?_, hj⟩
    rw [UnlabeledSubgraph.vertexCount_mk, Fintype.card_coe, ← hsup, hv3]

/-- Computable formula for `subgraphSplitCount F (cycleFourSubgraph hm) j`. -/
theorem subgraphSplitCount_cycleFourSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hm : 4 ≤ Fintype.card V) (j : ℕ) :
    subgraphSplitCount F (UnlabeledSubgraph.cycleFourSubgraph hm) j =
      #(((⊤ : SimpleGraph V).edgeFinset.powersetCard 4).filter
        fun E ↦ (∀ v ∈ E.biUnion Sym2.toFinset,
          2 ≤ #(Finset.univ.filter fun w : V ↦ s(v, w) ∈ E)) ∧ #(E \ F.edgeFinset) = j) := by
  rw [subgraphSplitCount_def]; congr 1; ext E
  rw [mem_subgraphEdgeSets, Finset.mem_filter, Finset.mem_powersetCard]
  have hsup : E.biUnion Sym2.toFinset = edgeSupport E := by ext v; simp [mem_edgeSupport]
  constructor
  · rintro ⟨hsub, _, hne, hmk, hj⟩
    have hed := congrArg UnlabeledSubgraph.edgeCount hmk
    have hmin := congrArg UnlabeledSubgraph.minDegree hmk
    rw [UnlabeledSubgraph.edgeCount_mk, UnlabeledSubgraph.edgeCount_cycleFourSubgraph] at hed
    rw [UnlabeledSubgraph.minDegree_cycleFourSubgraph] at hmin
    refine ⟨⟨hsub, hed⟩, ?_, hj⟩
    rw [hsup]; intro v hv; classical
    have : Nonempty (edgeSupport E) := nonempty_edgeSupport hne
    rw [UnlabeledSubgraph.minDegree_mk] at hmin
    have hdu := hmin.symm.le.trans ((supportGraph E).minDegree_le_degree ⟨v, hv⟩)
    rwa [supportGraph_degree_eq_card_filter_adj hsub ⟨v, hv⟩] at hdu
  · rintro ⟨⟨hsub, hcard4⟩, hdeg, hj⟩
    have hdiag : ∀ e ∈ E, ¬ e.IsDiag :=
      fun e he ↦ SimpleGraph.not_isDiag_of_mem_edgeFinset (hsub he)
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨hsub, hdiag, hne, eq_cycleFourSubgraph_of_edgeCount_eq_four hm
      ((UnlabeledSubgraph.edgeCount_mk E hdiag hne).trans hcard4) ?_, hj⟩
    classical
    have : Nonempty (edgeSupport E) := nonempty_edgeSupport hne
    rw [UnlabeledSubgraph.minDegree_mk]
    refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun u ↦ ?_
    rw [supportGraph_degree_eq_card_filter_adj hsub u]; exact hdeg u.1 (hsup.symm ▸ u.2)

end LowEdgeSubgraphs

end Papers.arxiv_2306_13014
