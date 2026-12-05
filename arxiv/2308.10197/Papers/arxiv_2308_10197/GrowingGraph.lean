module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somya Singh, Fady Alajaji, and Bahman
   Gharesifard, "Generating Preferential Attachment Graphs via a Pólya Urn with Expanding Colors",
   arXiv:2308.10197v2, https://arxiv.org/abs/2308.10197, DOI: https://doi.org/10.1017/nws.2024.3.
   Original paper copyright (c) 2023 Somya Singh, Fady Alajaji, and Bahman Gharesifard, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Degree
public import Papers.arxiv_2308_10197.UrnProcess
public import TauCeti.Combinatorics.Graph.Union

import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.Graph.Incidence.Union

/-!
# Growing Preferential Attachment Graph (`arxiv-2308.10197`, Sections 2–4)

Formalizes the growing preferential attachment multigraph $\mathcal{G}_t(\omega)$ driven by the
expanding-color Pólya urn process of Somya Singh, Fady Alajaji, and Bahman Gharesifard, *Generating
Preferential Attachment Graphs via a Pólya Urn with Expanding Colors* (`main.tex`, Sections 2–4).

## Main declarations

- `Papers.arxiv_2308_10197.polyaGraph`, `Papers.arxiv_2308_10197.polyaGraph_zero`,
  `Papers.arxiv_2308_10197.polyaGraph_compatible`, `Papers.arxiv_2308_10197.polyaGraph_succ`,
  `Papers.arxiv_2308_10197.polyaGraph_vertexSet`, `Papers.arxiv_2308_10197.polyaGraph_edgeSet`,
  `Papers.arxiv_2308_10197.polyaGraph_isLink_iff`.
- `Papers.arxiv_2308_10197.polyaGraph_eq_iff_drawVec_eq`,
  `Papers.arxiv_2308_10197.exampleTrajFour`, `Papers.arxiv_2308_10197.polyaGraph_exampleFour`,
  `Papers.arxiv_2308_10197.polyaGraph_four_exampleTrajFour`.
- `Papers.arxiv_2308_10197.vertexDegree`,
  `Papers.arxiv_2308_10197.finite_incidenceSet_polyaGraph`,
  `Papers.arxiv_2308_10197.vertexDegree_eq_one_add_drawCount`,
  `Papers.arxiv_2308_10197.vertexDegree_top`,
  `Papers.arxiv_2308_10197.vertexDegree_eq_zero_of_notMem`,
  `Papers.arxiv_2308_10197.measurable_vertexDegree`,
  `Papers.arxiv_2308_10197.sum_measureReal_vertexDegree_eq_one`,
  `Papers.arxiv_2308_10197.sum_vertexDegree`, `Papers.arxiv_2308_10197.degree_polyaGraph_one`,
  `Papers.arxiv_2308_10197.degree_polyaGraph_of_two_le`.
- `Papers.arxiv_2308_10197.urnRatio_const_one_eq_vertexDegree_div`,
  `Papers.arxiv_2308_10197.condExp_drawIndicator_const_one`,
  `Papers.arxiv_2308_10197.condExp_isLink_const_one`,
  `Papers.arxiv_2308_10197.cond_drawIndicator_const_one`,
  `Papers.arxiv_2308_10197.cond_isLink_const_one`.
- `Papers.arxiv_2308_10197.expectedBirthTime`,
  `Papers.arxiv_2308_10197.expectedBirthTime_eq_sum_drawCount`,
  `Papers.arxiv_2308_10197.expectedBirthTime_eq_integral`, `Papers.arxiv_2308_10197.avgBirthTime`,
  `Papers.arxiv_2308_10197.avgBirthTime_eq_zero_of_no_vertex`,
  `Papers.arxiv_2308_10197.avgBirthTime_le_sub_one`,
  `Papers.arxiv_2308_10197.avgBirthTime_exampleTrajFour`.
- `Papers.arxiv_2308_10197.stepSchedule`, `Papers.arxiv_2308_10197.stepSchedule_pos`,
  `Papers.arxiv_2308_10197.monotone_stepSchedule`, `Papers.arxiv_2308_10197.contScheduleReal`,
  `Papers.arxiv_2308_10197.contSchedule`, `Papers.arxiv_2308_10197.contSchedule_pos`,
  `Papers.arxiv_2308_10197.continuousOn_contScheduleReal`,
  `Papers.arxiv_2308_10197.antitoneOn_contScheduleReal`.

## Source correspondence

- Graph construction (Section 2, lines 135–141): `Papers.arxiv_2308_10197.polyaGraph`,
  `Papers.arxiv_2308_10197.polyaGraph_zero`, `Papers.arxiv_2308_10197.polyaGraph_compatible`,
  `Papers.arxiv_2308_10197.polyaGraph_succ`, `Papers.arxiv_2308_10197.polyaGraph_vertexSet`,
  `Papers.arxiv_2308_10197.polyaGraph_edgeSet`, `Papers.arxiv_2308_10197.polyaGraph_isLink_iff`.
- Spatial encoding by draw vectors, Example 2.1, and Figure 2 (lines 218–255):
  `Papers.arxiv_2308_10197.polyaGraph_eq_iff_drawVec_eq`,
  `Papers.arxiv_2308_10197.exampleTrajFour`, `Papers.arxiv_2308_10197.polyaGraph_exampleFour`,
  `Papers.arxiv_2308_10197.polyaGraph_four_exampleTrajFour`.
- Vertex degree $d_{j,t} = 1 + N_{j,t}$ and support normalization (Section 3, lines 257–259,
  367–369): `Papers.arxiv_2308_10197.vertexDegree`,
  `Papers.arxiv_2308_10197.vertexDegree_eq_one_add_drawCount`,
  `Papers.arxiv_2308_10197.sum_measureReal_vertexDegree_eq_one`,
  `Papers.arxiv_2308_10197.sum_vertexDegree`, `Papers.arxiv_2308_10197.degree_polyaGraph_one`,
  `Papers.arxiv_2308_10197.degree_polyaGraph_of_two_le`.
- Barabási–Albert degree-proportionality for $\Delta_t = 1$ (Section 4, lines 599–606):
  `Papers.arxiv_2308_10197.urnRatio_const_one_eq_vertexDegree_div`,
  `Papers.arxiv_2308_10197.condExp_drawIndicator_const_one`,
  `Papers.arxiv_2308_10197.condExp_isLink_const_one`,
  `Papers.arxiv_2308_10197.cond_drawIndicator_const_one`,
  `Papers.arxiv_2308_10197.cond_isLink_const_one`.
- Definition 1 expected birth time $\overline{b}_t(k)$ (Eq. (24)), empirical average birth time
  $b_t(k)$ (Eq. (25)), and schedules $f(t), g(t)$ (Eq. (26), lines 455–469, 626–640):
  `Papers.arxiv_2308_10197.expectedBirthTime`,
  `Papers.arxiv_2308_10197.expectedBirthTime_eq_integral`, `Papers.arxiv_2308_10197.avgBirthTime`,
  `Papers.arxiv_2308_10197.avgBirthTime_le_sub_one`,
  `Papers.arxiv_2308_10197.avgBirthTime_exampleTrajFour`, `Papers.arxiv_2308_10197.stepSchedule`,
  `Papers.arxiv_2308_10197.contScheduleReal`, `Papers.arxiv_2308_10197.contSchedule`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Graph

namespace Papers.arxiv_2308_10197

/-! ### Growing Preferential Attachment Multigraph -/

private def polyaGraphAux (ω : UrnTraj) :
    (t : ℕ) → { G : Graph ℕ ℕ // E(G) = ↑(Finset.Icc 0 t) }
  | 0 => ⟨Graph.bouquet 1 ({0} : Set ℕ), by
      ext e
      simp only [Graph.edgeSet_banana, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_Icc]
      omega⟩
  | s + 1 =>
      let prev := polyaGraphAux ω s
      let edge := Graph.banana (drawnColor (s + 1) ω) (s + 2) ({s + 1} : Set ℕ)
      have hdisj : Disjoint E(prev.1) E(edge) := by
        rw [prev.2, Graph.edgeSet_banana, Set.disjoint_left]
        intro e he hmem
        have hle := (Finset.mem_Icc.mp (Finset.mem_coe.mp he)).2
        rw [Set.mem_singleton_iff] at hmem
        omega
      let hcompat : prev.1.Compatible edge := Graph.Compatible.of_disjoint_edgeSet hdisj
      ⟨hcompat.union, by
        rw [hcompat.edgeSet_union, prev.2, Graph.edgeSet_banana]
        ext e
        simp only [Set.mem_union, Finset.mem_coe, Finset.mem_Icc, Set.mem_singleton_iff]
        omega⟩

/-- Growing preferential attachment multigraph $\mathcal{G}_t(\omega)$ on vertex labels
`1, …, t + 1` with initial self-loop `0` at vertex `1` and edge `s` joining `drawnColor s ω`
to `s + 1` for `1 ≤ s ≤ t`. -/
def polyaGraph (t : ℕ) (ω : UrnTraj) : Graph ℕ ℕ := (polyaGraphAux ω t).1

/-- Initial multigraph $\mathcal{G}_0(\omega)$ with one self-loop `0` at vertex `1`. -/
@[simp] lemma polyaGraph_zero (ω : UrnTraj) :
    polyaGraph 0 ω = Graph.bouquet 1 ({0} : Set ℕ) := by rfl

/-- The edge set of `polyaGraph t ω` is `{0, …, t}`. -/
lemma polyaGraph_edgeSet (t : ℕ) (ω : UrnTraj) :
    E(polyaGraph t ω) = ↑(Finset.Icc 0 t) := (polyaGraphAux ω t).2

/-- Edge-disjoint compatibility of `polyaGraph s ω` with attachment edge `s + 1`. -/
lemma polyaGraph_compatible (s : ℕ) (ω : UrnTraj) :
    (polyaGraph s ω).Compatible
      (Graph.banana (drawnColor (s + 1) ω) (s + 2) ({s + 1} : Set ℕ)) := by
  refine Graph.Compatible.of_disjoint_edgeSet ?_
  rw [polyaGraph_edgeSet, Graph.edgeSet_banana, Set.disjoint_left]
  intro e he hmem
  have hle := (Finset.mem_Icc.mp (Finset.mem_coe.mp he)).2
  rw [Set.mem_singleton_iff] at hmem
  omega

/-- Step-`s + 1` union adjoining vertex `s + 2` and edge `s + 1` to `drawnColor (s + 1) ω`. -/
lemma polyaGraph_succ (s : ℕ) (ω : UrnTraj) :
    polyaGraph (s + 1) ω = (polyaGraph_compatible s ω).union := by rfl

/-- The vertex set of `polyaGraph t ω` is `{1, …, t + 1}`. -/
theorem polyaGraph_vertexSet (t : ℕ) (ω : UrnTraj) :
    V(polyaGraph t ω) = ↑(Finset.Icc 1 (t + 1)) := by
  induction t with
  | zero =>
    rw [polyaGraph_zero, Graph.vertexSet_bouquet]
    ext v
    simp only [Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_Icc]
    omega
  | succ s ih =>
    rw [polyaGraph_succ, (polyaGraph_compatible s ω).vertexSet_union, ih, Graph.vertexSet_banana]
    have hdraw := Finset.mem_Icc.mp (drawnColor_mem_Icc (show 1 ≤ s + 1 by omega) ω)
    ext v
    simp only [Set.mem_union, Finset.mem_coe, Finset.mem_Icc, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega

/-- Edge-incidence characterization of `polyaGraph t ω`: edge `0` is a self-loop at `1`, and each
edge `e` with `1 ≤ e ≤ t` links `drawnColor e ω` and `e + 1`. -/
theorem polyaGraph_isLink_iff (t e u v : ℕ) (ω : UrnTraj) :
    (polyaGraph t ω).IsLink e u v ↔
      (e = 0 ∧ u = 1 ∧ v = 1) ∨
        (1 ≤ e ∧ e ≤ t ∧
          ((u = drawnColor e ω ∧ v = e + 1) ∨ (u = e + 1 ∧ v = drawnColor e ω))) := by
  induction t with
  | zero =>
    rw [polyaGraph_zero, Graph.bouquet_isLink]
    simp only [Set.mem_singleton_iff]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨he1, he0, _⟩)
      · exact h
      · omega
  | succ s ih =>
    rw [polyaGraph_succ, (polyaGraph_compatible s ω).union_isLink, ih, Graph.banana_isLink]
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · rcases h with h0 | ⟨he1, hes, huv⟩
        · exact Or.inl h0
        · exact Or.inr ⟨he1, hes.trans (Nat.le_succ s), huv⟩
      · exact Or.inr ⟨Nat.succ_pos s, le_rfl, h⟩
    · rintro (h0 | ⟨he1, hes, huv⟩)
      · exact Or.inl (Or.inl h0)
      · by_cases heq : e = s + 1
        · subst heq; exact Or.inr ⟨rfl, huv⟩
        · exact Or.inl (Or.inr ⟨he1, by omega, huv⟩)

lemma polyaGraph_isLoopAt_iff (t e u : ℕ) (ω : UrnTraj) :
    (polyaGraph t ω).IsLoopAt e u ↔ e = 0 ∧ u = 1 := by
  rw [← Graph.isLink_self_iff, polyaGraph_isLink_iff]
  constructor
  · rintro (h0 | ⟨he1, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact ⟨h0.1, h0.2.1⟩
    · have hle := drawnColor_le he1 ω; omega
    · have hle := drawnColor_le he1 ω; omega
  · intro h0; exact Or.inl ⟨h0.1, h0.2, h0.2⟩

lemma loopSet_polyaGraph_one (t : ℕ) (ω : UrnTraj) :
    (polyaGraph t ω).loopSet 1 = {0} := by
  ext e; simp [Graph.mem_loopSet, polyaGraph_isLoopAt_iff]

lemma loopSet_polyaGraph_of_ne_one {t j : ℕ} (hj : j ≠ 1) (ω : UrnTraj) :
    (polyaGraph t ω).loopSet j = ∅ := by
  ext e; simp [Graph.mem_loopSet, polyaGraph_isLoopAt_iff, hj]

lemma finite_edgeSet_polyaGraph (t : ℕ) (ω : UrnTraj) : E(polyaGraph t ω).Finite := by
  rw [polyaGraph_edgeSet]; exact Finset.finite_toSet _

/-- Every vertex of `polyaGraph t ω` has finitely many incident edges. -/
lemma finite_incidenceSet_polyaGraph (t j : ℕ) (ω : UrnTraj) :
    ((polyaGraph t ω).incidenceSet j).Finite :=
  (finite_edgeSet_polyaGraph t ω).subset ((polyaGraph t ω).incidenceSet_subset_edgeSet j)

/-! ### Vertex Degree $d_{j,t}$, Relation to $N_{j,t}$, and Bridge to `Graph.degree` -/

/-- Vertex degree $d_{j,t}(\omega)$ in `polyaGraph t ω`, counting each incident edge identity once
(so the initial self-loop at vertex `1` contributes `1`). -/
noncomputable def vertexDegree (j t : ℕ) (ω : UrnTraj) : ℕ :=
  (polyaGraph t ω).incidenceCount j

lemma vertexDegree_def (j t : ℕ) (ω : UrnTraj) :
    vertexDegree j t ω = (polyaGraph t ω).incidenceCount j := by rfl

/-- Vertices outside `V(polyaGraph t ω)` have degree `0`. -/
theorem vertexDegree_eq_zero_of_notMem {j t : ℕ} {ω : UrnTraj} (hj : j ∉ V(polyaGraph t ω)) :
    vertexDegree j t ω = 0 := by
  rw [vertexDegree_def, Graph.incidenceCount_def,
    Graph.incidenceSet_eq_empty_of_notMem hj, Set.ncard_empty]

lemma vertexDegree_zero_left (t : ℕ) (ω : UrnTraj) : vertexDegree 0 t ω = 0 :=
  vertexDegree_eq_zero_of_notMem (by rw [polyaGraph_vertexSet]; simp)

lemma vertexDegree_eq_zero_of_gt {j t : ℕ} (hjt : t + 1 < j) (ω : UrnTraj) :
    vertexDegree j t ω = 0 :=
  vertexDegree_eq_zero_of_notMem (by rw [polyaGraph_vertexSet]; simp [hjt])

/-- Every active vertex `1 ≤ j ≤ t + 1` satisfies $d_{j,t} = 1 + N_{j,t}$. -/
theorem vertexDegree_eq_one_add_drawCount {j t : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t + 1)
    (ω : UrnTraj) : vertexDegree j t ω = 1 + drawCount j t ω := by
  induction t with
  | zero =>
    obtain rfl : j = 1 := by omega
    rw [vertexDegree_def, polyaGraph_zero, Graph.incidenceCount_bouquet, Set.ncard_singleton,
      drawCount_zero_right]
  | succ s ih =>
    have hdisj : Disjoint E(polyaGraph s ω)
        E(Graph.banana (drawnColor (s + 1) ω) (s + 2) ({s + 1} : Set ℕ)) := by
      rw [polyaGraph_edgeSet, Graph.edgeSet_banana, Set.disjoint_left]
      intro e he hmem
      have hle := (Finset.mem_Icc.mp (Finset.mem_coe.mp he)).2
      rw [Set.mem_singleton_iff] at hmem
      omega
    let stepBan := Graph.banana (drawnColor (s + 1) ω) (s + 2) ({s + 1} : Set ℕ)
    have hfin_ban : (stepBan.incidenceSet j).Finite :=
      (Set.finite_singleton (s + 1)).subset (stepBan.incidenceSet_subset_edgeSet j)
    rw [vertexDegree_def, polyaGraph_succ,
      (polyaGraph_compatible s ω).incidenceCount_union hdisj j
        (finite_incidenceSet_polyaGraph s j ω) hfin_ban, ← vertexDegree_def]
    by_cases htop : j = s + 2
    · subst htop
      have hnot : s + 2 ∉ V(polyaGraph s ω) := by
        rw [polyaGraph_vertexSet]; simp only [Finset.mem_coe, Finset.mem_Icc]; omega
      rw [vertexDegree_eq_zero_of_notMem hnot, Graph.banana_comm, Graph.incidenceCount_banana_left,
        Set.ncard_singleton, drawCount_succ_left]
    · have hjs : j ≤ s + 1 := by omega
      rw [ih hjs, drawCount_succ hj hjs ω]
      by_cases hdraw : drawnColor (s + 1) ω = j
      · rw [hdraw, Graph.incidenceCount_banana_left, Set.ncard_singleton,
          ite_eq_left rfl]; omega
      · have hnot : j ∉ V(Graph.banana (drawnColor (s + 1) ω) (s + 2) ({s + 1} : Set ℕ)) := by
          rw [Graph.vertexSet_banana]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
        rw [Graph.incidenceCount_def, Graph.incidenceSet_eq_empty_of_notMem hnot, Set.ncard_empty,
          ite_eq_right hdraw]; rfl

/-- Newly added vertex `t + 1` has degree `1` in `polyaGraph t ω`. -/
lemma vertexDegree_top (t : ℕ) (ω : UrnTraj) : vertexDegree (t + 1) t ω = 1 := by
  rw [vertexDegree_eq_one_add_drawCount (Nat.succ_pos t) le_rfl ω, drawCount_succ_left, add_zero]

lemma vertexDegree_eq_iff_drawCount_eq {j t k : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t + 1) :
    {ω : UrnTraj | vertexDegree j t ω = k + 1} = {ω : UrnTraj | drawCount j t ω = k} := by
  ext ω
  simp only [Set.mem_ofPred_eq, vertexDegree_eq_one_add_drawCount hj hjt ω]
  omega

@[fun_prop] lemma measurable_drawCount (j t : ℕ) : Measurable (drawCount j t) := by
  have hfun : drawCount j t =
      fun ω ↦ ∑ n ∈ Finset.Icc j t, if 1 ≤ n ∧ drawnColor n ω = j then 1 else 0 := by
    ext ω
    rw [drawCount_def, Finset.card_filter]
  rw [hfun]
  refine Finset.measurable_sum (Finset.Icc j t) fun n _ ↦ ?_
  have hterm : (fun ω ↦ if 1 ≤ n ∧ drawnColor n ω = j then 1 else 0) =
      (fun c : ℕ ↦ if 1 ≤ n ∧ c = j then 1 else 0) ∘ drawnColor n := by
    ext ω; rfl
  rw [hterm]
  exact Measurable.of_discrete.comp (measurable_drawnColor n)

/-- `vertexDegree j t` is measurable on `UrnTraj`. -/
@[fun_prop] lemma measurable_vertexDegree (j t : ℕ) : Measurable (vertexDegree j t) := by
  by_cases hj : 1 ≤ j ∧ j ≤ t + 1
  · have hfun : vertexDegree j t = fun ω ↦ 1 + drawCount j t ω := by
      ext ω; exact vertexDegree_eq_one_add_drawCount hj.1 hj.2 ω
    rw [hfun]
    exact measurable_const.add (measurable_drawCount j t)
  · have hfun : vertexDegree j t = fun _ ↦ 0 := by
      ext ω
      refine vertexDegree_eq_zero_of_notMem ?_
      rw [polyaGraph_vertexSet]
      simp only [Finset.mem_coe, Finset.mem_Icc]
      exact hj
    rw [hfun]
    exact measurable_const

/-- Equality between the degree PMF sum and the draw-count PMF sum on `{0, …, t - j + 1}`. -/
theorem sum_measureReal_vertexDegree_eq_sum_drawCount (Δ : ℕ → ℝ) {j t : ℕ}
    (hj : 1 ≤ j) (hjt : j ≤ t + 1) :
    ∑ k ∈ Finset.Icc 0 (t - j + 1), (polyaUrnMeasure Δ).real {ω | vertexDegree j t ω = k + 1} =
      ∑ k ∈ Finset.Icc 0 (t - j + 1), (polyaUrnMeasure Δ).real {ω | drawCount j t ω = k} := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [vertexDegree_eq_iff_drawCount_eq hj hjt]

/-- Probability normalization over the support `{0, …, t - j + 1}` of $d_{j,t} - 1 = N_{j,t}$. -/
theorem sum_measureReal_vertexDegree_eq_one (Δ : ℕ → ℝ) {j t : ℕ}
    (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) :
    ∑ k ∈ Finset.Icc 0 (t - j + 1), (polyaUrnMeasure Δ).real {ω | vertexDegree j t ω = k + 1} =
      1 := by
  rcases t with _ | s
  · exact absurd ht (Nat.not_succ_le_zero 0)
  · rw [sum_measureReal_vertexDegree_eq_sum_drawCount Δ hj (hjt.trans (Nat.le_succ (s + 1)))]
    have hpre : (∑ k ∈ Finset.Icc 0 (s + 1 - j + 1),
        (polyaUrnMeasure Δ).real (drawCount j (s + 1) ⁻¹' {k})) =
        (polyaUrnMeasure Δ).real (drawCount j (s + 1) ⁻¹' ↑(Finset.Icc 0 (s + 1 - j + 1))) :=
      sum_measureReal_preimage_singleton (Finset.Icc 0 (s + 1 - j + 1))
        (fun y _ ↦ measurableSet_eq_fun (measurable_drawCount j (s + 1)) measurable_const)
        (fun a _ ↦ measure_ne_top _ _)
    have huniv : drawCount j (s + 1) ⁻¹' ↑(Finset.Icc 0 (s + 1 - j + 1)) = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_Icc, Nat.zero_le, true_and,
        Set.mem_univ, iff_true]
      exact drawCount_le hj hjt ω
    have hsum_eq : (∑ k ∈ Finset.Icc 0 (s + 1 - j + 1),
          (polyaUrnMeasure Δ).real {ω | drawCount j (s + 1) ω = k}) =
        (∑ k ∈ Finset.Icc 0 (s + 1 - j + 1),
          (polyaUrnMeasure Δ).real (drawCount j (s + 1) ⁻¹' {k})) :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hsum_eq, hpre, huniv, probReal_univ]

/-- Total vertex degree across all active vertices `1, …, t + 1` equals `2 * t + 1`. -/
theorem sum_vertexDegree (t : ℕ) (ω : UrnTraj) :
    ∑ m ∈ Finset.Icc 1 (t + 1), vertexDegree m t ω = 2 * t + 1 := by
  have hcongr : ∑ m ∈ Finset.Icc 1 (t + 1), vertexDegree m t ω =
      ∑ m ∈ Finset.Icc 1 (t + 1), (1 + drawCount m t ω) :=
    Finset.sum_congr rfl fun m hm ↦
      vertexDegree_eq_one_add_drawCount (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2 ω
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
    Finset.sum_Icc_succ_top (Nat.succ_pos t), drawCount_succ_left, add_zero, sum_drawCount t ω]
  omega

/-- Bridge to `Graph.degree`: at vertex `1`, the single self-loop `0` is counted twice. -/
theorem degree_polyaGraph_one (t : ℕ) (ω : UrnTraj) :
    (polyaGraph t ω).degree 1 = 2 + drawCount 1 t ω := by
  rw [Graph.degree_eq_incidenceCount_add_ncard_loopSet (finite_incidenceSet_polyaGraph t 1 ω),
    ← vertexDegree_def, vertexDegree_eq_one_add_drawCount le_rfl (Nat.succ_pos t) ω,
    loopSet_polyaGraph_one, Set.ncard_singleton]
  omega

/-- Bridge to `Graph.degree`: every vertex `j ≥ 2` is loopless, so `degree` equals
`vertexDegree`. -/
theorem degree_polyaGraph_of_two_le {j t : ℕ} (hj : 2 ≤ j) (hjt : j ≤ t + 1) (ω : UrnTraj) :
    (polyaGraph t ω).degree j = 1 + drawCount j t ω := by
  rw [Graph.degree_eq_incidenceCount_add_ncard_loopSet (finite_incidenceSet_polyaGraph t j ω),
    ← vertexDegree_def, vertexDegree_eq_one_add_drawCount (by omega) hjt ω,
    loopSet_polyaGraph_of_ne_one (by omega) ω, Set.ncard_empty, add_zero]

/-! ### Spatial Encoding by Draw Vectors and Example 2.1 -/

/-- The preferential attachment graph $\mathcal{G}_t(\omega)$ is uniquely and faithfully encoded by
the draw vectors $\mathbf{Z}_1(\omega), \dots, \mathbf{Z}_t(\omega)$. -/
theorem polyaGraph_eq_iff_drawVec_eq (t : ℕ) (ω ω' : UrnTraj) :
    polyaGraph t ω = polyaGraph t ω' ↔
      ∀ s : Fin t, drawVec (s.val + 1) ω = drawVec (s.val + 1) ω' := by
  constructor
  · intro h s
    have hs1 : 1 ≤ s.val + 1 := Nat.succ_pos s.val
    have hst : s.val + 1 ≤ t := s.isLt
    have hlink : (polyaGraph t ω').IsLink (s.val + 1) (drawnColor (s.val + 1) ω) (s.val + 2) := by
      rw [← h, polyaGraph_isLink_iff]
      exact Or.inr ⟨hs1, hst, Or.inl ⟨rfl, rfl⟩⟩
    rw [polyaGraph_isLink_iff] at hlink
    rcases hlink with ⟨h0, _⟩ | ⟨_, _, ⟨hcol, _⟩ | ⟨hcol, _⟩⟩
    · omega
    · exact (drawVec_eq_iff hs1 ω ω').mpr hcol
    · have hle := drawnColor_le hs1 ω'
      omega
  · intro h
    refine Graph.ext (by rw [polyaGraph_vertexSet, polyaGraph_vertexSet]) fun e u v ↦ ?_
    rw [polyaGraph_isLink_iff, polyaGraph_isLink_iff]
    refine or_congr_right (and_congr_right fun he1 ↦ and_congr_right fun het ↦ ?_)
    have hcol : drawnColor e ω = drawnColor e ω' := by
      let s : Fin t := ⟨e - 1, by omega⟩
      have hs : s.val + 1 = e := by dsimp [s]; omega
      have hvec := h s
      rw [hs] at hvec
      exact (drawVec_eq_iff he1 ω ω').mp hvec
    rw [hcol]

/-- Sample trajectory realizing $\mathbf{Z}_1 = ![1]$, $\mathbf{Z}_2 = ![1, 0]$,
$\mathbf{Z}_3 = ![0, 1, 0]$, and $\mathbf{Z}_4 = ![0, 1, 0, 0]$. -/
def exampleTrajFour : UrnTraj
  | 3 => ⟨1, by decide⟩
  | 4 => ⟨1, by decide⟩
  | _ => 0

private lemma drawnColor_eq_of_drawVec_apply {t j : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t)
    {ω : UrnTraj} (h : drawVec t ω ⟨j - 1, by omega⟩ = 1) : drawnColor t ω = j := by
  rw [drawVec_apply, drawIndicator_def] at h
  have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel hj
  simp only [ht, hj_eq, true_and] at h
  split_ifs at h with hcol
  · exact hcol
  · norm_num at h

private lemma drawVec_exampleTrajFour_helper {t : ℕ} (ht : 1 ≤ t) {j : ℕ}
    (hcol : drawnColor t exampleTrajFour = j) (k : Fin t) :
    drawVec t exampleTrajFour k = if k.val + 1 = j then 1 else 0 := by
  rw [drawVec_apply, drawIndicator_def, hcol]
  simp only [ht, true_and, eq_comm]

lemma drawVec_exampleTrajFour :
    drawVec 1 exampleTrajFour = ![1] ∧
      drawVec 2 exampleTrajFour = ![1, 0] ∧
      drawVec 3 exampleTrajFour = ![0, 1, 0] ∧
      drawVec 4 exampleTrajFour = ![0, 1, 0, 0] := by
  have hc1 : drawnColor 1 exampleTrajFour = 1 := drawnColor_one exampleTrajFour
  have hc2 : drawnColor 2 exampleTrajFour = 1 := by
    rw [drawnColor_of_pos (by decide)]; rfl
  have hc3 : drawnColor 3 exampleTrajFour = 2 := by
    rw [drawnColor_of_pos (by decide)]; rfl
  have hc4 : drawnColor 4 exampleTrajFour = 2 := by
    rw [drawnColor_of_pos (by decide)]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext idx; fin_cases idx
    rw [drawVec_exampleTrajFour_helper (by decide) hc1]; norm_num
  · ext idx; fin_cases idx <;>
      rw [drawVec_exampleTrajFour_helper (by decide) hc2] <;> norm_num
  · ext idx; fin_cases idx <;>
      rw [drawVec_exampleTrajFour_helper (by decide) hc3] <;> norm_num
  · ext idx; fin_cases idx <;>
      rw [drawVec_exampleTrajFour_helper (by decide) hc4] <;> norm_num

private lemma drawCount_four_eq {j : ℕ} (hj : 1 ≤ j) {ω : UrnTraj}
    (hc1 : drawnColor 1 ω = 1) (hc2 : drawnColor 2 ω = 1)
    (hc3 : drawnColor 3 ω = 2) (hc4 : drawnColor 4 ω = 2) :
    drawCount j 4 ω =
      (if j ≤ 1 ∧ 1 = j then 1 else 0) + (if j ≤ 2 ∧ 1 = j then 1 else 0) +
        (if j ≤ 3 ∧ 2 = j then 1 else 0) + (if j ≤ 4 ∧ 2 = j then 1 else 0) := by
  rw [drawCount_def, Finset.card_filter]
  have hIcc : Finset.Icc j 4 = (Finset.Icc 1 4).filter (j ≤ ·) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  rw [hIcc, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_filter]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Nat.reduceLeDiff, true_and, hc1, hc2, hc3, hc4]
  rcases eq_or_ne j 1 with rfl | hj1
  · simp
  · rcases eq_or_ne j 2 with rfl | hj2
    · simp
    · simp [Ne.symm hj1, Ne.symm hj2]

/-- Universal structure and vertex degrees of $\mathcal{G}_4(\omega)$ for any trajectory realizing
$\mathbf{Z}_1 = ![1]$, $\mathbf{Z}_2 = ![1, 0]$, $\mathbf{Z}_3 = ![0, 1, 0]$, and
$\mathbf{Z}_4 = ![0, 1, 0, 0]$. -/
theorem polyaGraph_exampleFour {ω : UrnTraj}
    (h1 : drawVec 1 ω = ![1]) (h2 : drawVec 2 ω = ![1, 0])
    (h3 : drawVec 3 ω = ![0, 1, 0]) (h4 : drawVec 4 ω = ![0, 1, 0, 0]) :
    V(polyaGraph 4 ω) = ({1, 2, 3, 4, 5} : Set ℕ) ∧
      E(polyaGraph 4 ω) = ({0, 1, 2, 3, 4} : Set ℕ) ∧
      (polyaGraph 4 ω).IsLoopAt 0 1 ∧
      (polyaGraph 4 ω).IsLink 1 1 2 ∧
      (polyaGraph 4 ω).IsLink 2 1 3 ∧
      (polyaGraph 4 ω).IsLink 3 2 4 ∧
      (polyaGraph 4 ω).IsLink 4 2 5 ∧
      vertexDegree 1 4 ω = 3 ∧
      vertexDegree 2 4 ω = 3 ∧
      vertexDegree 3 4 ω = 1 ∧
      vertexDegree 4 4 ω = 1 ∧
      vertexDegree 5 4 ω = 1 := by
  have hc1 : drawnColor 1 ω = 1 :=
    drawnColor_eq_of_drawVec_apply le_rfl le_rfl le_rfl (by rw [h1]; rfl)
  have hc2 : drawnColor 2 ω = 1 :=
    drawnColor_eq_of_drawVec_apply (by decide) le_rfl (by decide) (by rw [h2]; rfl)
  have hc3 : drawnColor 3 ω = 2 :=
    drawnColor_eq_of_drawVec_apply (by decide) (by decide) (by decide) (by rw [h3]; rfl)
  have hc4 : drawnColor 4 ω = 2 :=
    drawnColor_eq_of_drawVec_apply (by decide) (by decide) (by decide) (by rw [h4]; rfl)
  have hv : V(polyaGraph 4 ω) = ({1, 2, 3, 4, 5} : Set ℕ) := by
    rw [polyaGraph_vertexSet]; ext x
    simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have he : E(polyaGraph 4 ω) = ({0, 1, 2, 3, 4} : Set ℕ) := by
    rw [polyaGraph_edgeSet]; ext x
    simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  refine ⟨hv, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [polyaGraph_isLoopAt_iff]; exact ⟨rfl, rfl⟩
  · rw [polyaGraph_isLink_iff]; exact Or.inr ⟨le_rfl, by decide, Or.inl ⟨hc1.symm, rfl⟩⟩
  · rw [polyaGraph_isLink_iff]; exact Or.inr ⟨by decide, by decide, Or.inl ⟨hc2.symm, rfl⟩⟩
  · rw [polyaGraph_isLink_iff]; exact Or.inr ⟨by decide, by decide, Or.inl ⟨hc3.symm, rfl⟩⟩
  · rw [polyaGraph_isLink_iff]; exact Or.inr ⟨by decide, by decide, Or.inl ⟨hc4.symm, rfl⟩⟩
  · rw [vertexDegree_eq_one_add_drawCount le_rfl (by decide) ω,
      drawCount_four_eq le_rfl hc1 hc2 hc3 hc4]; decide
  · rw [vertexDegree_eq_one_add_drawCount (by decide) (by decide) ω,
      drawCount_four_eq (by decide) hc1 hc2 hc3 hc4]; decide
  · rw [vertexDegree_eq_one_add_drawCount (by decide) (by decide) ω,
      drawCount_four_eq (by decide) hc1 hc2 hc3 hc4]; decide
  · rw [vertexDegree_eq_one_add_drawCount (by decide) (by decide) ω,
      drawCount_four_eq (by decide) hc1 hc2 hc3 hc4]; decide
  · rw [vertexDegree_eq_one_add_drawCount (by decide) (by decide) ω,
      drawCount_four_eq (by decide) hc1 hc2 hc3 hc4]; decide

/-- Concrete witness instantiation of the 5-vertex network on `exampleTrajFour`. -/
theorem polyaGraph_four_exampleTrajFour :
    V(polyaGraph 4 exampleTrajFour) = ({1, 2, 3, 4, 5} : Set ℕ) ∧
      E(polyaGraph 4 exampleTrajFour) = ({0, 1, 2, 3, 4} : Set ℕ) ∧
      (polyaGraph 4 exampleTrajFour).IsLoopAt 0 1 ∧
      (polyaGraph 4 exampleTrajFour).IsLink 1 1 2 ∧
      (polyaGraph 4 exampleTrajFour).IsLink 2 1 3 ∧
      (polyaGraph 4 exampleTrajFour).IsLink 3 2 4 ∧
      (polyaGraph 4 exampleTrajFour).IsLink 4 2 5 ∧
      vertexDegree 1 4 exampleTrajFour = 3 ∧
      vertexDegree 2 4 exampleTrajFour = 3 ∧
      vertexDegree 3 4 exampleTrajFour = 1 ∧
      vertexDegree 4 4 exampleTrajFour = 1 ∧
      vertexDegree 5 4 exampleTrajFour = 1 :=
  polyaGraph_exampleFour drawVec_exampleTrajFour.1 drawVec_exampleTrajFour.2.1
    drawVec_exampleTrajFour.2.2.1 drawVec_exampleTrajFour.2.2.2

/-! ### Barabási–Albert Degree-Proportionality under $\Delta_t = 1$ -/

lemma polyaGraph_isLink_top_iff {t j : ℕ} (ht : 1 ≤ t) (hjt : j ≤ t) (ω : UrnTraj) :
    (polyaGraph t ω).IsLink t j (t + 1) ↔ drawnColor t ω = j := by
  rw [polyaGraph_isLink_iff]
  constructor
  · rintro (⟨h0, _⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩) <;> omega
  · intro hcol; exact Or.inr ⟨ht, le_rfl, Or.inl ⟨hcol.symm, rfl⟩⟩

lemma setOf_polyaGraph_isLink_eq_drawIndicator {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) :
    {ω : UrnTraj | (polyaGraph t ω).IsLink t j (t + 1)} =
      {ω : UrnTraj | drawIndicator t j ω = 1} := by
  have ht : 1 ≤ t := hj.trans hjt
  ext ω
  simp only [Set.mem_ofPred_eq, polyaGraph_isLink_top_iff ht hjt ω, drawIndicator_def, ht, true_and]
  split_ifs with hcol <;> [simp [hcol]; norm_num [hcol]]

/-- Under unit reinforcement $\Delta_n = 1$, the urn ratio $U_{j,t-1}$ equals the normalized
degree of vertex `j` in $\mathcal{G}_{t-1}$. -/
theorem urnRatio_const_one_eq_vertexDegree_div {t j : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t)
    (ω : UrnTraj) :
    urnRatio (fun _ ↦ 1) j (t - 1) ω =
      (vertexDegree j (t - 1) ω : ℝ) /
        ∑ m ∈ Finset.Icc 1 t, (vertexDegree m (t - 1) ω : ℝ) := by
  have ht1 : (t - 1) + 1 = t := Nat.sub_add_cancel ht
  have hj' : j ≤ (t - 1) + 1 := ht1.symm ▸ hjt
  rw [urnRatio_def, ballCount_const_eq 1 hj hj' ω, totalBalls_eq]
  have hnum : 1 + (1 : ℝ) * (drawCount j (t - 1) ω : ℝ) = (vertexDegree j (t - 1) ω : ℝ) := by
    rw [vertexDegree_eq_one_add_drawCount hj hj' ω]
    push_cast; ring
  have hden_tot : (((t - 1 : ℕ) + 1 : ℝ) + ∑ _k ∈ Finset.Icc 1 (t - 1), (1 : ℝ)) =
      (2 * (t - 1 : ℕ) + 1 : ℝ) := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]; ring
  have hden_deg : (∑ m ∈ Finset.Icc 1 t, (vertexDegree m (t - 1) ω : ℝ)) =
      (2 * (t - 1 : ℕ) + 1 : ℝ) := by
    have hsum := sum_vertexDegree (t - 1) ω
    rw [ht1] at hsum
    have hcast : ((∑ m ∈ Finset.Icc 1 t, vertexDegree m (t - 1) ω : ℕ) : ℝ) =
        ((2 * (t - 1) + 1 : ℕ) : ℝ) := congrArg Nat.cast hsum
    push_cast at hcast
    exact hcast
  rw [hnum, hden_tot, hden_deg]

/-- Under $\Delta_n = 1$, the conditional expectation of $Z_{j,t}$ given the past equals the
Barabási–Albert degree-proportional attachment weight in $\mathcal{G}_{t-1}$. -/
theorem condExp_drawIndicator_const_one {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) :
    condExp (historyMeasurableSpace (t - 1)) (polyaUrnMeasure (fun _ ↦ 1))
        (fun ω ↦ drawIndicator t j ω) =ᵐ[polyaUrnMeasure (fun _ ↦ 1)]
      fun ω ↦ (vertexDegree j (t - 1) ω : ℝ) /
        ∑ m ∈ Finset.Icc 1 t, (vertexDegree m (t - 1) ω : ℝ) := by
  have ht : 1 ≤ t := hj.trans hjt
  filter_upwards [condExp_drawIndicator_eq_urnRatio (fun _ _ ↦ zero_lt_one) hj hjt] with ω hω
  rw [hω, urnRatio_const_one_eq_vertexDegree_div ht hj hjt ω]

/-- Under $\Delta_n = 1$, the conditional attachment probability of the incoming edge `(j, t + 1)`
in $\mathcal{G}_t$ given past draws equals $d_{j,t-1} / \sum_{m=1}^t d_{m,t-1}$ almost surely. -/
theorem condExp_isLink_const_one {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) :
    condExp (historyMeasurableSpace (t - 1)) (polyaUrnMeasure (fun _ ↦ 1))
        ({ω : UrnTraj | (polyaGraph t ω).IsLink t j (t + 1)}.indicator (fun _ ↦ (1 : ℝ)))
      =ᵐ[polyaUrnMeasure (fun _ ↦ 1)]
      fun ω ↦ (vertexDegree j (t - 1) ω : ℝ) /
        ∑ m ∈ Finset.Icc 1 t, (vertexDegree m (t - 1) ω : ℝ) := by
  have hfn : ({ω : UrnTraj | (polyaGraph t ω).IsLink t j (t + 1)}.indicator (fun _ ↦ (1 : ℝ))) =
      fun ω ↦ drawIndicator t j ω := by
    rw [setOf_polyaGraph_isLink_eq_drawIndicator hj hjt]
    ext ω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases h : drawIndicator t j ω = 1
    · rw [ite_eq_left h, h]
    · rcases drawIndicator_eq_zero_or_one t j ω with h0 | h1
      · rw [ite_eq_right h, h0]
      · exact absurd h1 h
  rw [hfn]
  exact condExp_drawIndicator_const_one hj hjt

/-- Conditioning on any valid history `drawHistoryEvent c`, the attachment probability of color
`j` at step `t` under $\Delta_n = 1$ equals its normalized vertex degree in $\mathcal{G}_{t-1}$. -/
theorem cond_drawIndicator_const_one {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t)
    {c : Fin (t - 1) → ℕ} (hc : ∀ r : Fin (t - 1), c r ∈ Finset.Icc 1 (r.val + 1))
    {ω₀ : UrnTraj} (hω₀ : ω₀ ∈ drawHistoryEvent c) :
    (ProbabilityTheory.cond (polyaUrnMeasure (fun _ ↦ 1)) (drawHistoryEvent c)).real
        {ω | drawIndicator t j ω = 1} =
      (vertexDegree j (t - 1) ω₀ : ℝ) /
        ∑ m ∈ Finset.Icc 1 t, (vertexDegree m (t - 1) ω₀ : ℝ) := by
  rw [cond_drawIndicator_eq_urnRatio (fun _ _ ↦ zero_lt_one) hj hjt hc hω₀,
    urnRatio_const_one_eq_vertexDegree_div (hj.trans hjt) hj hjt ω₀]

/-- Conditioning on any valid history `drawHistoryEvent c`, the probability that vertex `t + 1`
connects to vertex `j` in $\mathcal{G}_t$ under $\Delta_n = 1$ equals
$d_{j,t-1} / \sum_{m=1}^t d_{m,t-1}$. -/
theorem cond_isLink_const_one {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t)
    {c : Fin (t - 1) → ℕ} (hc : ∀ r : Fin (t - 1), c r ∈ Finset.Icc 1 (r.val + 1))
    {ω₀ : UrnTraj} (hω₀ : ω₀ ∈ drawHistoryEvent c) :
    (ProbabilityTheory.cond (polyaUrnMeasure (fun _ ↦ 1)) (drawHistoryEvent c)).real
        {ω | (polyaGraph t ω).IsLink t j (t + 1)} =
      (vertexDegree j (t - 1) ω₀ : ℝ) /
        ∑ m ∈ Finset.Icc 1 t, (vertexDegree m (t - 1) ω₀ : ℝ) := by
  rw [setOf_polyaGraph_isLink_eq_drawIndicator hj hjt]
  exact cond_drawIndicator_const_one hj hjt hc hω₀

/-! ### Birth-Time Statistics and Reinforcement Schedules -/

/-- Expected birth time $\overline{b}_t(k) = \sum_{j=1}^t (j - 1) P(d_{j,t} = k)$ of degree-`k`
vertices at termination time `t`. -/
noncomputable def expectedBirthTime (Δ : ℕ → ℝ) (t k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 t, ((j - 1 : ℕ) : ℝ) * (polyaUrnMeasure Δ).real {ω | vertexDegree j t ω = k}

lemma expectedBirthTime_def (Δ : ℕ → ℝ) (t k : ℕ) :
    expectedBirthTime Δ t k = ∑ j ∈ Finset.Icc 1 t,
      ((j - 1 : ℕ) : ℝ) * (polyaUrnMeasure Δ).real {ω | vertexDegree j t ω = k} := by rfl

lemma expectedBirthTime_nonneg (Δ : ℕ → ℝ) (t k : ℕ) : 0 ≤ expectedBirthTime Δ t k := by
  rw [expectedBirthTime_def]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

lemma expectedBirthTime_one (Δ : ℕ → ℝ) (k : ℕ) : expectedBirthTime Δ 1 k = 0 := by
  rw [expectedBirthTime_def, Finset.Icc_self, Finset.sum_singleton]; simp

/-- Rewrites `expectedBirthTime` in terms of cumulative draw-count events `{N_{j,t} = k - 1}`
for `1 ≤ k`. -/
theorem expectedBirthTime_eq_sum_drawCount (Δ : ℕ → ℝ) (t : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    expectedBirthTime Δ t k = ∑ j ∈ Finset.Icc 1 t,
      ((j - 1 : ℕ) : ℝ) * (polyaUrnMeasure Δ).real {ω | drawCount j t ω = k - 1} := by
  rw [expectedBirthTime_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 := (Finset.mem_Icc.mp hj).1
  have hjt1 : j ≤ t + 1 := (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ t)
  have hev := vertexDegree_eq_iff_drawCount_eq (k := k - 1) hj1 hjt1
  rw [Nat.sub_add_cancel hk] at hev
  rw [hev]

/-- Expresses `expectedBirthTime Δ t k` (`1 ≤ k`) as an expectation over `polyaUrnMeasure Δ`. -/
theorem expectedBirthTime_eq_integral (Δ : ℕ → ℝ) (t : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    expectedBirthTime Δ t k = ∫ ω, (∑ j ∈ Finset.Icc 1 t,
      if drawCount j t ω = k - 1 then ((j - 1 : ℕ) : ℝ) else 0) ∂(polyaUrnMeasure Δ) := by
  rw [expectedBirthTime_eq_sum_drawCount Δ t hk]
  have hint : ∀ j ∈ Finset.Icc 1 t, Integrable
      (fun ω ↦ if drawCount j t ω = k - 1 then ((j - 1 : ℕ) : ℝ) else 0) (polyaUrnMeasure Δ) := by
    intro j _
    have hind : (fun ω ↦ if drawCount j t ω = k - 1 then ((j - 1 : ℕ) : ℝ) else 0) =
        {ω : UrnTraj | drawCount j t ω = k - 1}.indicator (fun _ ↦ ((j - 1 : ℕ) : ℝ)) := by
      ext ω; simp [Set.indicator_apply]
    rw [hind]
    exact (integrable_const _).indicator
      (measurableSet_eq_fun (measurable_drawCount j t) measurable_const)
  rw [integral_finsetSum (Finset.Icc 1 t) hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hind : (fun ω ↦ if drawCount j t ω = k - 1 then ((j - 1 : ℕ) : ℝ) else 0) =
      {ω : UrnTraj | drawCount j t ω = k - 1}.indicator (fun _ ↦ ((j - 1 : ℕ) : ℝ)) := by
    ext ω; simp [Set.indicator_apply]
  rw [hind, integral_indicator_const _
    (measurableSet_eq_fun (measurable_drawCount j t) measurable_const), smul_eq_mul, mul_comm]

/-- Empirical average birth time $b_t(k)(\omega)$ of degree-`k` vertices at time `t`, guarded to
`0` when `k = 0` or when no vertex among `1, …, t` has degree `k`. -/
noncomputable def avgBirthTime (t k : ℕ) (ω : UrnTraj) : ℝ :=
  if k = 0 then 0 else
    (∑ j ∈ Finset.Icc 1 t, if drawCount j t ω = k - 1 then ((j - 1 : ℕ) : ℝ) else 0) /
      (∑ j' ∈ Finset.Icc 1 t, if drawCount j' t ω = k - 1 then (1 : ℝ) else 0)

lemma avgBirthTime_def (t k : ℕ) (ω : UrnTraj) : avgBirthTime t k ω = if k = 0 then 0 else
    (∑ j ∈ Finset.Icc 1 t, if drawCount j t ω = k - 1 then ((j - 1 : ℕ) : ℝ) else 0) /
      (∑ j' ∈ Finset.Icc 1 t, if drawCount j' t ω = k - 1 then (1 : ℝ) else 0) := by rfl

lemma avgBirthTime_nonneg (t k : ℕ) (ω : UrnTraj) : 0 ≤ avgBirthTime t k ω := by
  rw [avgBirthTime_def]
  split_ifs
  · exact le_rfl
  · refine div_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (Finset.sum_nonneg fun j _ ↦ ?_)
    · split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
    · split_ifs <;> [exact zero_le_one; exact le_rfl]

/-- Zero-denominator guard for `avgBirthTime`: if no vertex `j ∈ {1, …, t}` has degree `k`, then
`avgBirthTime t k ω = 0`. -/
theorem avgBirthTime_eq_zero_of_no_vertex {t k : ℕ} {ω : UrnTraj}
    (h : ∀ j ∈ Finset.Icc 1 t, vertexDegree j t ω ≠ k) : avgBirthTime t k ω = 0 := by
  rw [avgBirthTime_def]
  split_ifs with hk0
  · rfl
  · have hnum : (∑ j ∈ Finset.Icc 1 t,
        if drawCount j t ω = k - 1 then ((j - 1 : ℕ) : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hjt1 := (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ t)
      have hne := h j hj
      rw [vertexDegree_eq_one_add_drawCount hj1 hjt1 ω] at hne
      have hne' : drawCount j t ω ≠ k - 1 := by omega
      rw [ite_eq_right hne']
    rw [hnum, zero_div]

/-- Every empirical average birth time at step `t` is bounded above by `t - 1`. -/
theorem avgBirthTime_le_sub_one (t k : ℕ) (ω : UrnTraj) :
    avgBirthTime t k ω ≤ ((t - 1 : ℕ) : ℝ) := by
  rw [avgBirthTime_def]
  split_ifs with hk0
  · exact Nat.cast_nonneg _
  · set den : ℝ := ∑ j' ∈ Finset.Icc 1 t, if drawCount j' t ω = k - 1 then (1 : ℝ) else 0
    have hden_nonneg : 0 ≤ den := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    rcases eq_or_lt_of_le hden_nonneg with hden0 | hden_pos
    · rw [← hden0, div_zero]; exact Nat.cast_nonneg _
    · rw [div_le_iff₀ hden_pos]
      have hterm : ∀ j ∈ Finset.Icc 1 t,
          (if drawCount j t ω = k - 1 then ((j - 1 : ℕ) : ℝ) else 0) ≤
            ((t - 1 : ℕ) : ℝ) * (if drawCount j t ω = k - 1 then (1 : ℝ) else 0) := by
        intro j hj
        have hjt : j ≤ t := (Finset.mem_Icc.mp hj).2
        split_ifs
        · rw [mul_one]; exact Nat.cast_le.mpr (Nat.sub_le_sub_right hjt 1)
        · rw [mul_zero]
      calc (∑ j ∈ Finset.Icc 1 t, if drawCount j t ω = k - 1 then ((j - 1 : ℕ) : ℝ) else 0)
          ≤ ∑ j ∈ Finset.Icc 1 t,
              ((t - 1 : ℕ) : ℝ) * (if drawCount j t ω = k - 1 then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hterm
        _ = ((t - 1 : ℕ) : ℝ) * den := by rw [← Finset.mul_sum]

/-- Evaluation of `avgBirthTime` on the concrete 5-vertex trajectory `exampleTrajFour` at `t = 4`,
covering degrees `1`, `2` (empty degree class), and `3`. -/
theorem avgBirthTime_exampleTrajFour :
    avgBirthTime 4 1 exampleTrajFour = 5 / 2 ∧
      avgBirthTime 4 2 exampleTrajFour = 0 ∧
      avgBirthTime 4 3 exampleTrajFour = 1 / 2 := by
  have hdeg := polyaGraph_four_exampleTrajFour.2.2.2.2.2.2.2
  have hd1 : drawCount 1 4 exampleTrajFour = 2 := by
    have h := hdeg.1
    rw [vertexDegree_eq_one_add_drawCount le_rfl (by decide) exampleTrajFour] at h; omega
  have hd2 : drawCount 2 4 exampleTrajFour = 2 := by
    have h := hdeg.2.1
    rw [vertexDegree_eq_one_add_drawCount (by decide) (by decide) exampleTrajFour] at h; omega
  have hd3 : drawCount 3 4 exampleTrajFour = 0 := by
    have h := hdeg.2.2.1
    rw [vertexDegree_eq_one_add_drawCount (by decide) (by decide) exampleTrajFour] at h; omega
  have hd4 : drawCount 4 4 exampleTrajFour = 0 := by
    have h := hdeg.2.2.2.1
    rw [vertexDegree_eq_one_add_drawCount (by decide) (by decide) exampleTrajFour] at h; omega
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [avgBirthTime_def, ite_eq_right (by decide), hIcc,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [hd1, hd2, hd3, hd4]; norm_num
  · refine avgBirthTime_eq_zero_of_no_vertex fun j hj ↦ ?_
    have hj_mem : j ∈ ({1, 2, 3, 4} : Finset ℕ) := hIcc ▸ hj
    rcases Finset.mem_insert.mp hj_mem with rfl | hrest
    · rw [hdeg.1]; decide
    · rcases Finset.mem_insert.mp hrest with rfl | hrest
      · rw [hdeg.2.1]; decide
      · rcases Finset.mem_insert.mp hrest with rfl | hrest
        · rw [hdeg.2.2.1]; decide
        · rw [Finset.mem_singleton.mp hrest, hdeg.2.2.2.1]; decide
  · rw [avgBirthTime_def, ite_eq_right (by decide), hIcc,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [hd1, hd2, hd3, hd4]; norm_num

/-- Increasing piecewise-constant reinforcement schedule `f(t)` (`1` for `t < 1000`, `10` for
`1000 ≤ t < 2500`, `100` for `t ≥ 2500`). -/
def stepSchedule (t : ℕ) : ℝ :=
  if t < 1000 then 1 else if t < 2500 then 10 else 100

lemma stepSchedule_def (t : ℕ) :
    stepSchedule t = if t < 1000 then 1 else if t < 2500 then 10 else 100 := by rfl

/-- The step reinforcement schedule `stepSchedule` is strictly positive at all times. -/
lemma stepSchedule_pos (t : ℕ) : 0 < stepSchedule t := by
  rw [stepSchedule_def]; split_ifs <;> norm_num

/-- The increasing step function `stepSchedule` is monotonically nondecreasing. -/
theorem monotone_stepSchedule : Monotone stepSchedule := by
  intro a b hab
  rw [stepSchedule_def, stepSchedule_def]
  split_ifs <;> first | omega | norm_num

/-- Decreasing continuous piecewise-hyperbolic reinforcement schedule `g(x)` on `ℝ≥0`. -/
noncomputable def contScheduleReal (x : ℝ) : ℝ :=
  if x ≤ 1000 then 10
  else if x ≤ 2000 then 10000 / x
  else if x ≤ 3000 then 5
  else if x ≤ 4000 then 15000 / x
  else 3.75

lemma contScheduleReal_def (x : ℝ) :
    contScheduleReal x =
      if x ≤ 1000 then 10
      else if x ≤ 2000 then 10000 / x
      else if x ≤ 3000 then 5
      else if x ≤ 4000 then 15000 / x
      else 3.75 := by rfl

/-- Discrete-time evaluation `g(t)` of `contScheduleReal` on `ℕ`. -/
noncomputable def contSchedule (t : ℕ) : ℝ := contScheduleReal (t : ℝ)

lemma contSchedule_def (t : ℕ) : contSchedule t = contScheduleReal (t : ℝ) := by rfl

lemma contScheduleReal_pos (x : ℝ) : 0 < contScheduleReal x := by
  rw [contScheduleReal_def]
  split_ifs with h1 h2 h3 h4
  · norm_num
  · have hpos : 0 < x := lt_of_lt_of_le (by norm_num) (not_le.mp h1).le
    positivity
  · norm_num
  · have hpos : 0 < x := lt_of_lt_of_le (by norm_num) (not_le.mp h3).le
    positivity
  · norm_num

/-- The discrete-time schedule `contSchedule` is strictly positive at all times. -/
lemma contSchedule_pos (t : ℕ) : 0 < contSchedule t :=
  contScheduleReal_pos (t : ℝ)

private lemma contScheduleReal_eq_of_le_1000 {x : ℝ} (h1 : x ≤ 1000) :
    contScheduleReal x = 10 := by
  rw [contScheduleReal_def, ite_eq_left h1]

private lemma contScheduleReal_eq_of_1000_lt_le_2000 {x : ℝ} (h1 : 1000 < x) (h2 : x ≤ 2000) :
    contScheduleReal x = 10000 / x := by
  rw [contScheduleReal_def, ite_eq_right (not_le.mpr h1), ite_eq_left h2]

private lemma contScheduleReal_eq_of_2000_lt_le_3000 {x : ℝ} (h2 : 2000 < x) (h3 : x ≤ 3000) :
    contScheduleReal x = 5 := by
  rw [contScheduleReal_def, ite_eq_right (by linarith), ite_eq_right (not_le.mpr h2),
    ite_eq_left h3]

private lemma contScheduleReal_eq_of_3000_lt_le_4000 {x : ℝ} (h3 : 3000 < x) (h4 : x ≤ 4000) :
    contScheduleReal x = 15000 / x := by
  rw [contScheduleReal_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_right (not_le.mpr h3), ite_eq_left h4]

private lemma contScheduleReal_eq_of_4000_lt {x : ℝ} (h4 : 4000 < x) :
    contScheduleReal x = 3.75 := by
  rw [contScheduleReal_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_right (by linarith), ite_eq_right (not_le.mpr h4)]

private lemma continuousOn_contScheduleReal_pieces :
    ContinuousOn contScheduleReal (Set.Icc 0 1000) ∧
      ContinuousOn contScheduleReal (Set.Icc 1000 2000) ∧
      ContinuousOn contScheduleReal (Set.Icc 2000 3000) ∧
      ContinuousOn contScheduleReal (Set.Icc 3000 4000) ∧
      ContinuousOn contScheduleReal (Set.Ici 4000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (continuousOn_const (c := (10 : ℝ))).congr fun x hx ↦ ?_
    exact contScheduleReal_eq_of_le_1000 hx.2
  · refine ((continuousOn_const (c := (10000 : ℝ))).div continuous_id.continuousOn fun x hx ↦
        show x ≠ 0 from ne_of_gt (by linarith [hx.1])).congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · rw [contScheduleReal_eq_of_le_1000 le_rfl]; norm_num
    · exact contScheduleReal_eq_of_1000_lt_le_2000 hlt hx.2
  · refine (continuousOn_const (c := (5 : ℝ))).congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · rw [contScheduleReal_eq_of_1000_lt_le_2000 (by norm_num) le_rfl]; norm_num
    · exact contScheduleReal_eq_of_2000_lt_le_3000 hlt hx.2
  · refine ((continuousOn_const (c := (15000 : ℝ))).div continuous_id.continuousOn fun x hx ↦
        show x ≠ 0 from ne_of_gt (by linarith [hx.1])).congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · rw [contScheduleReal_eq_of_2000_lt_le_3000 (by norm_num) le_rfl]; norm_num
    · exact contScheduleReal_eq_of_3000_lt_le_4000 hlt hx.2
  · refine (continuousOn_const (c := (3.75 : ℝ))).congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hlt
    · rw [contScheduleReal_eq_of_3000_lt_le_4000 (by norm_num) le_rfl]; norm_num
    · exact contScheduleReal_eq_of_4000_lt hlt

/-- The piecewise-hyperbolic schedule `contScheduleReal` is continuous on `[0, ∞)`. -/
theorem continuousOn_contScheduleReal : ContinuousOn contScheduleReal (Set.Ici 0) := by
  rcases continuousOn_contScheduleReal_pieces with ⟨hc1, hc2, hc3, hc4, hc5⟩
  have hU : Set.Ici (0 : ℝ) =
      Set.Icc 0 1000 ∪ (Set.Icc 1000 2000 ∪
        (Set.Icc 2000 3000 ∪ (Set.Icc 3000 4000 ∪ Set.Ici 4000))) := by
    ext x
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
    constructor
    · intro hx0
      by_cases h1 : x ≤ 1000
      · exact Or.inl ⟨hx0, h1⟩
      · by_cases h2 : x ≤ 2000
        · exact Or.inr (Or.inl ⟨(not_le.mp h1).le, h2⟩)
        · by_cases h3 : x ≤ 3000
          · exact Or.inr (Or.inr (Or.inl ⟨(not_le.mp h2).le, h3⟩))
          · by_cases h4 : x ≤ 4000
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(not_le.mp h3).le, h4⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (not_le.mp h4).le)))
    · rintro (⟨hx0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | h4) <;> linarith
  rw [hU]
  exact hc1.union_of_isClosed
    (hc2.union_of_isClosed
      (hc3.union_of_isClosed (hc4.union_of_isClosed hc5 isClosed_Icc isClosed_Ici)
        isClosed_Icc (isClosed_Icc.union isClosed_Ici))
      isClosed_Icc (isClosed_Icc.union (isClosed_Icc.union isClosed_Ici)))
    isClosed_Icc (isClosed_Icc.union (isClosed_Icc.union (isClosed_Icc.union isClosed_Ici)))

private lemma contScheduleReal_bounds (x : ℝ) :
    (x ≤ 1000 → contScheduleReal x = 10) ∧
      (1000 < x → x ≤ 2000 → 5 ≤ contScheduleReal x ∧ contScheduleReal x ≤ 10) ∧
      (2000 < x → x ≤ 3000 → contScheduleReal x = 5) ∧
      (3000 < x → x ≤ 4000 → 3.75 ≤ contScheduleReal x ∧ contScheduleReal x ≤ 5) ∧
      (4000 < x → contScheduleReal x = 3.75) := by
  refine ⟨contScheduleReal_eq_of_le_1000, fun h1 h2 ↦ ?_,
    contScheduleReal_eq_of_2000_lt_le_3000, fun h3 h4 ↦ ?_, contScheduleReal_eq_of_4000_lt⟩
  · rw [contScheduleReal_eq_of_1000_lt_le_2000 h1 h2]
    exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith),
      (div_le_iff₀ (by linarith)).mpr (by linarith)⟩
  · rw [contScheduleReal_eq_of_3000_lt_le_4000 h3 h4]
    exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith),
      (div_le_iff₀ (by linarith)).mpr (by linarith)⟩

/-- The piecewise-hyperbolic schedule `contScheduleReal` is antitone (non-increasing) on
`[0, ∞)`. -/
theorem antitoneOn_contScheduleReal : AntitoneOn contScheduleReal (Set.Ici 0) := by
  intro x _ y _ hxy
  rcases le_or_gt x 1000 with hx1 | hx1
  · rw [contScheduleReal_eq_of_le_1000 hx1]
    rcases le_or_gt y 1000 with hy1 | hy1
    · rw [contScheduleReal_eq_of_le_1000 hy1]
    · rcases le_or_gt y 2000 with hy2 | hy2
      · exact ((contScheduleReal_bounds y).2.1 hy1 hy2).2
      · rcases le_or_gt y 3000 with hy3 | hy3
        · rw [contScheduleReal_eq_of_2000_lt_le_3000 hy2 hy3]; norm_num
        · rcases le_or_gt y 4000 with hy4 | hy4
          · exact ((contScheduleReal_bounds y).2.2.2.1 hy3 hy4).2.trans (by norm_num)
          · rw [contScheduleReal_eq_of_4000_lt hy4]; norm_num
  · rcases le_or_gt x 2000 with hx2 | hx2
    · rcases le_or_gt y 2000 with hy2 | hy2
      · rw [contScheduleReal_eq_of_1000_lt_le_2000 hx1 hx2,
          contScheduleReal_eq_of_1000_lt_le_2000 (lt_of_lt_of_le hx1 hxy) hy2]
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hxy
      · refine le_trans ?_ ((contScheduleReal_bounds x).2.1 hx1 hx2).1
        rcases le_or_gt y 3000 with hy3 | hy3
        · rw [contScheduleReal_eq_of_2000_lt_le_3000 hy2 hy3]
        · rcases le_or_gt y 4000 with hy4 | hy4
          · exact ((contScheduleReal_bounds y).2.2.2.1 hy3 hy4).2
          · rw [contScheduleReal_eq_of_4000_lt hy4]; norm_num
    · rcases le_or_gt x 3000 with hx3 | hx3
      · rw [contScheduleReal_eq_of_2000_lt_le_3000 hx2 hx3]
        rcases le_or_gt y 3000 with hy3 | hy3
        · rw [contScheduleReal_eq_of_2000_lt_le_3000 (lt_of_lt_of_le hx2 hxy) hy3]
        · rcases le_or_gt y 4000 with hy4 | hy4
          · exact ((contScheduleReal_bounds y).2.2.2.1 hy3 hy4).2
          · rw [contScheduleReal_eq_of_4000_lt hy4]; norm_num
      · rcases le_or_gt x 4000 with hx4 | hx4
        · rcases le_or_gt y 4000 with hy4 | hy4
          · rw [contScheduleReal_eq_of_3000_lt_le_4000 hx3 hx4,
              contScheduleReal_eq_of_3000_lt_le_4000 (lt_of_lt_of_le hx3 hxy) hy4]
            exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hxy
          · rw [contScheduleReal_eq_of_4000_lt hy4]
            exact ((contScheduleReal_bounds x).2.2.2.1 hx3 hx4).1
        · rw [contScheduleReal_eq_of_4000_lt hx4,
            contScheduleReal_eq_of_4000_lt (lt_of_lt_of_le hx4 hxy)]

end Papers.arxiv_2308_10197
