module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Zhou, Changjiang Bu, "Oriented
   spanning trees and stationary distribution of digraphs", arXiv:2307.01962,
   https://arxiv.org/abs/2307.01962, DOI: https://doi.org/10.1016/j.aam.2023.102576. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01962.Defs
public import Papers.arxiv_2307_01962.MatrixPrelims
public import Papers.arxiv_2307_01962.KemenyConstant
public import Papers.arxiv_2307_01962.SpanningTreeReduction
public import Papers.arxiv_2307_01962.EulerianCircuits

import PaperLib.LinearAlgebra.Charpoly.FaddeevLeVerrier

/-!
# Stationary Distribution, Kemeny's Constant, Blow-Ups, and Line Digraphs for `arXiv:2307.01962`

Formalizes the biclique-partition reductions for stationary distributions and Kemeny's constant,
the `k`-blow-up digraph formulas, the line-digraph and iterated line-digraph corollaries, and
concrete multi-vertex non-vacuity witnesses from `arXiv:2307.01962` under standard Lean axioms.

## Source correspondence
- `arXiv:2307.01962`
  `Oriented_spanning_trees_and_stationary_distribution_of_digraphs.tex`:
  - Theorem 4.1 (`\label{thm4.1}`, L344–396), Eq. (4.1) (L369), Eq. (4.2) (L378):
    `markovIncidenceR`, `markovIncidenceS`, `markovIncidenceR_mul_S`, `markovIncidenceS_mul_R`,
    `thm4_1_kemenyConstant_reduction`, `sum_cofactor_unitTransitionMatrix_eq_sum_cofactor_theta`,
    `prod_one_sub_eigenvalues_theta_eq_sum_cofactor`, `markovBipartiteWeights`,
    `digraphLaplacian_markovBipartite`, `weightedTreeEnumerator_markovBipartite_inl`,
    `weightedTreeEnumerator_markovBipartite_inr`,
    `cofactor_unitTransitionMatrix_eq_sum_cofactor_theta`, `thm4_1_stationaryDist_reduction`.
  - Example `G(k)` (L398–408): `isBicliquePartition_bicliqueBlowUp`,
    `bicliqueDigraph_bicliqueBlowUp_eq`, `thetaWeights_bicliqueBlowUp`,
    `spanningTreeCount_digraphBlowUp`, `stationaryDist_digraphBlowUp`,
    `kemenyConstant_digraphBlowUp`.
  - Corollary 4.2 (`\label{cor4.2}`, L411–417) and iterated line digraphs (L420–425):
    `stationaryDist_lineDigraph`, `kemenyConstant_lineDigraph`,
    `kemenyConstant_iteratedLineDigraph` (plus `_of_nontrivial` variants).

## Formalization Notes
None. Positive outdegree at every vertex is stated explicitly for `|V| = 1` and holds
automatically on `[Nontrivial V]` via `outDegree_pos_of_isStronglyConnected`.
-/

public section
open scoped BigOperators Matrix Polynomial
namespace Papers.arxiv_2307_01962
universe u

/-! ### 1. Connectivity, Positivity, and Invariance of `Θ(ε)` -/

section ThetaConnectivity

/-- Nonemptiness of biclique index `ι` when `V` is nonempty and outdegrees are positive. -/
theorem nonempty_biclique_index {V ι : Type*} [Fintype V] [Nonempty V] {D : Digraph V}
    (hd_out : ∀ u : V, 0 < D.outDegree u) {ε : ι → Biclique D}
    (hε : IsBicliquePartition D ε) : Nonempty ι := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨v₀, huv⟩ := Digraph.outDegree_pos_iff.mp (hd_out u₀)
  obtain ⟨i, _, _⟩ := (isBicliquePartition_iff D ε).mp hε ⟨u₀, v₀, huv⟩
  exact ⟨i⟩

private theorem reflTransGen_bicliqueDigraph_of_path {V ι : Type*} {D : Digraph V}
    {ε : ι → Biclique D} (hε : IsBicliquePartition D ε) {x y : V}
    (hp : Relation.ReflTransGen D.Adj x y) :
    ∀ {i j : ι}, x ∈ (ε i).right → y ∈ (ε j).left →
      Relation.ReflTransGen (bicliqueDigraph ε).Adj i j := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hx hy ↦ .single ((bicliqueDigraph_adj ε _ _).mpr ⟨y, hx, hy⟩)
  | @head a b hab _ ih =>
    intro i j ha hy; obtain ⟨k, ⟨hak, hbk⟩, _⟩ := (isBicliquePartition_iff D ε).mp hε ⟨a, b, hab⟩
    exact .head ((bicliqueDigraph_adj ε i k).mpr ⟨a, ha, hak⟩) (ih hbk hy)

/-- Strong connectivity of `bicliqueDigraph ε` for strongly connected `D`. -/
theorem isStronglyConnected_bicliqueDigraph {V ι : Type*} {D : Digraph V}
    (hconn : D.IsStronglyConnected) {ε : ι → Biclique D} (hε : IsBicliquePartition D ε) :
    (bicliqueDigraph ε).IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]; intro i j
  obtain ⟨x, hx⟩ := (ε i).right_nonempty; obtain ⟨y, hy⟩ := (ε j).left_nonempty
  exact reflTransGen_bicliqueDigraph_of_path hε (hconn.reflTransGen x y) hx hy

/-- Positive outdegrees in `bicliqueDigraph ε` when `D` has positive outdegrees everywhere. -/
theorem outDegree_bicliqueDigraph_pos {V ι : Type*} [Fintype V] [Fintype ι] {D : Digraph V}
    (hd_out : ∀ u : V, 0 < D.outDegree u) {ε : ι → Biclique D}
    (hε : IsBicliquePartition D ε) (i : ι) : 0 < (bicliqueDigraph ε).outDegree i := by
  obtain ⟨x, hx⟩ := (ε i).right_nonempty
  obtain ⟨y, hxy⟩ := Digraph.outDegree_pos_iff.mp (hd_out x)
  obtain ⟨j, ⟨hxj, _⟩, _⟩ := (isBicliquePartition_iff D ε).mp hε ⟨x, y, hxy⟩
  exact Digraph.outDegree_pos_iff.mpr ⟨j, (bicliqueDigraph_adj ε i j).mpr ⟨x, hx, hxj⟩⟩

/-- Strict positivity of `thetaWeights ε` on every arc of `bicliqueDigraph ε`. -/
theorem thetaWeights_pos {V ι : Type*} [Fintype V] {D : Digraph V}
    (hd_out : ∀ u : V, 0 < D.outDegree u) (ε : ι → Biclique D)
    (a : DigraphArc (bicliqueDigraph ε)) : 0 < thetaWeights ε a := by
  classical
  rw [thetaWeights_def]; obtain ⟨u₀, hu₁, hu₂⟩ := (bicliqueDigraph_adj ε a.tail a.head).mp a.adj
  exact mul_pos (Nat.cast_pos.mpr (ε a.head).right_nonempty.card_pos)
    (Finset.sum_pos (fun u _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (hd_out u)))
      ⟨u₀, Finset.mem_inter.mpr ⟨hu₁, hu₂⟩⟩)

private theorem sum_card_right_filter_mem_left {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] {D : Digraph V} {ε : ι → Biclique D} (hε : IsBicliquePartition D ε) (u : V) :
    (∑ j : ι, if u ∈ (ε j).left then ((ε j).right.card : ℝ) else 0) = (D.outDegree u : ℝ) := by
  classical
  have h1 : ∀ j : ι, (if u ∈ (ε j).left then ((ε j).right.card : ℝ) else 0) =
      ∑ v : V, if u ∈ (ε j).left ∧ v ∈ (ε j).right then (1 : ℝ) else 0 :=
    fun j ↦ by by_cases hu : u ∈ (ε j).left <;> simp [hu]
  simp_rw [h1]; rw [Finset.sum_comm, Digraph.outDegree_eq_card_filter, Finset.card_eq_sum_ones,
    Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : D.Adj u v
  · obtain ⟨j₀, hj₀, huniq⟩ := (isBicliquePartition_iff D ε).mp hε ⟨u, v, huv⟩
    have hf : Finset.univ.filter (fun j : ι ↦ u ∈ (ε j).left ∧ v ∈ (ε j).right) = {j₀} := by
      ext j; simpa using ⟨fun hj ↦ huniq j hj, fun hj ↦ hj ▸ hj₀⟩
    rw [← Finset.sum_filter, hf, Finset.sum_singleton]; simp [huv]
  · simp [huv, show ∀ j : ι, ¬ (u ∈ (ε j).left ∧ v ∈ (ε j).right) from
      fun j ⟨hl, hr⟩ ↦ huv ((ε j).adj_mem u hl v hr)]

/-- Weighted outdegree of `i` in `(bicliqueDigraph ε, thetaWeights ε)` equals `|(ε i).right|`. -/
theorem weightedOutDeg_thetaWeights_eq_card_right {V ι : Type*} [Fintype V] [Fintype ι]
    {D : Digraph V} (hd_out : ∀ u : V, 0 < D.outDegree u) {ε : ι → Biclique D}
    (hε : IsBicliquePartition D ε) (i : ι) :
    weightedOutDeg (bicliqueDigraph ε) (thetaWeights ε) i = ((ε i).right.card : ℝ) := by
  classical
  rw [weightedOutDeg_def]
  have hdrop (j : ι) :
      (if h : (bicliqueDigraph ε).Adj i j then thetaWeights ε ⟨i, j, h⟩ else 0) =
        ∑ u ∈ (ε i).right,
          if u ∈ (ε j).left then ((ε j).right.card : ℝ) * (D.outDegree u : ℝ)⁻¹ else 0 := by
    by_cases h : (bicliqueDigraph ε).Adj i j
    · simp only [h, ↓reduceDIte, thetaWeights_def, Finset.mul_sum, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext u; simp [Finset.mem_inter, Finset.mem_filter]) fun _ _ ↦ rfl
    · simp only [h, ↓reduceDIte]
      exact (Finset.sum_eq_zero fun u hu ↦ by
        simp [show u ∉ (ε j).left from fun hul ↦ h ((bicliqueDigraph_adj ε i j).mpr ⟨u, hu, hul⟩)]
        ).symm
  simp_rw [hdrop]; rw [Finset.sum_comm]
  have hinner : ∀ u ∈ (ε i).right,
      (∑ j : ι, if u ∈ (ε j).left then ((ε j).right.card : ℝ) * (D.outDegree u : ℝ)⁻¹ else 0) =
        1 := fun u _ ↦ by
    have hd_ne : (D.outDegree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd_out u).ne'
    have hmul :
        (∑ j : ι, if u ∈ (ε j).left then ((ε j).right.card : ℝ) * (D.outDegree u : ℝ)⁻¹ else 0) =
          (∑ j : ι, if u ∈ (ε j).left then ((ε j).right.card : ℝ) else 0) *
            (D.outDegree u : ℝ)⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : u ∈ (ε j).left <;> simp [hj]
    rw [hmul, sum_card_right_filter_mem_left hε u, mul_inv_cancel₀ hd_ne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem transitionMatrix_congr_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂} (φ : D₁.Iso D₂) {w₁ : DigraphArc D₁ → ℝ}
    {w₂ : DigraphArc D₂ → ℝ} (hw : ∀ e, w₁ e = w₂ (digraphIsoArcEquiv φ e)) :
    transitionMatrix D₁ w₁ = (transitionMatrix D₂ w₂).submatrix φ φ := by
  ext u v; rw [Matrix.submatrix_apply]; by_cases h : D₁.Adj u v
  · rw [transitionMatrix_apply_adj _ _ h, transitionMatrix_apply_adj D₂ w₂ (φ.map_rel_iff.mpr h),
      weightedOutDeg_congr_iso φ hw u]
    exact congrArg (· / weightedOutDeg D₂ w₂ (φ u))
      ((hw ⟨u, v, h⟩).trans (by rw [digraphIsoArcEquiv_def]))
  · rw [transitionMatrix_apply_not_adj D₁ w₁ h,
      transitionMatrix_apply_not_adj D₂ w₂ (fun hc ↦ h (φ.map_rel_iff.mp hc))]

/-- Digraph isomorphisms preserve `stationaryDist` under compatible positive arc weights. -/
theorem stationaryDist_congr_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] {D₁ : Digraph V₁} {D₂ : Digraph V₂} (φ : D₁.Iso D₂)
    (hconn₁ : D₁.IsStronglyConnected) (hd₁ : ∀ u, 0 < D₁.outDegree u)
    {w₁ : DigraphArc D₁ → ℝ} (hw₁ : ∀ e, 0 < w₁ e)
    (hconn₂ : D₂.IsStronglyConnected) (hd₂ : ∀ u, 0 < D₂.outDegree u)
    {w₂ : DigraphArc D₂ → ℝ} (hw₂ : ∀ e, 0 < w₂ e)
    (hw : ∀ e, w₁ e = w₂ (digraphIsoArcEquiv φ e)) (u : V₁) :
    stationaryDist D₁ hconn₁ hd₁ hw₁ u = stationaryDist D₂ hconn₂ hd₂ hw₂ (φ u) := by
  let π₁ : V₁ → ℝ := fun x ↦ stationaryDist D₂ hconn₂ hd₂ hw₂ (φ x)
  have hsum : ∑ x : V₁, π₁ x = 1 :=
    (Fintype.sum_equiv φ.toEquiv π₁ (stationaryDist D₂ hconn₂ hd₂ hw₂) fun _ ↦ rfl).trans
      (sum_stationaryDist D₂ hconn₂ hd₂ hw₂)
  have hstat : π₁ ᵥ* transitionMatrix D₁ w₁ = π₁ := by
    ext v; rw [transitionMatrix_congr_iso φ hw]
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, π₁]
    exact (Fintype.sum_equiv φ.toEquiv _ _ fun _ ↦ rfl).trans
      (congrFun (stationaryDist_vecMul D₂ hconn₂ hd₂ hw₂) (φ v))
  exact (congrFun (eq_stationaryDist_of_stationary D₁ hconn₁ hd₁ hw₁
    (fun x ↦ stationaryDist_nonneg D₂ hconn₂ hd₂ hw₂ (φ x)) hsum hstat) u).symm

/-- Digraph isomorphisms preserve `kemenyConstant` under compatible positive arc weights. -/
theorem kemenyConstant_congr_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] {D₁ : Digraph V₁} {D₂ : Digraph V₂} (φ : D₁.Iso D₂)
    (hconn₁ : D₁.IsStronglyConnected) (hd₁ : ∀ u, 0 < D₁.outDegree u)
    {w₁ : DigraphArc D₁ → ℝ} (hw₁ : ∀ e, 0 < w₁ e)
    (hconn₂ : D₂.IsStronglyConnected) (hd₂ : ∀ u, 0 < D₂.outDegree u)
    {w₂ : DigraphArc D₂ → ℝ} (hw₂ : ∀ e, 0 < w₂ e)
    (hw : ∀ e, w₁ e = w₂ (digraphIsoArcEquiv φ e)) :
    kemenyConstant D₁ hconn₁ hd₁ hw₁ = kemenyConstant D₂ hconn₂ hd₂ hw₂ := by
  classical
  have hmat : (transitionMatrix D₁ w₁).map Complex.ofReal =
      Matrix.reindex φ.toEquiv.symm φ.toEquiv.symm ((transitionMatrix D₂ w₂).map Complex.ofReal)
    := by rw [transitionMatrix_congr_iso φ hw]; ext; rfl
  apply Complex.ofReal_injective
  rw [kemenyConstant_eq_sum_eigenvalue_inv_multiset D₁ hconn₁ hd₁ hw₁,
    kemenyConstant_eq_sum_eigenvalue_inv_multiset _ hconn₂ hd₂ hw₂, hmat, Matrix.charpoly_reindex]

private theorem transitionMatrix_const_mul {V : Type*} [Fintype V] (D : Digraph V)
    {c : ℝ} (hc : c ≠ 0) (w : DigraphArc D → ℝ) :
    transitionMatrix D (fun e ↦ c * w e) = transitionMatrix D w := by
  classical
  have hout (u : V) : weightedOutDeg D (fun e ↦ c * w e) u = c * weightedOutDeg D w u := by
    rw [weightedOutDeg_def, weightedOutDeg_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by by_cases h : D.Adj u v <;> simp [h]
  ext u v; by_cases h : D.Adj u v
  · rw [transitionMatrix_apply_adj _ _ h, transitionMatrix_apply_adj _ _ h, hout u,
      mul_div_mul_left _ _ hc]
  · rw [transitionMatrix_apply_not_adj _ _ h, transitionMatrix_apply_not_adj _ _ h]

/-- Scaling all arc weights by a positive constant leaves `stationaryDist` unchanged. -/
theorem stationaryDist_const_mul {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V)
    (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) {c : ℝ} (hc : 0 < c) :
    stationaryDist D hconn hd_out (fun e ↦ mul_pos hc (hw e)) =
      stationaryDist D hconn hd_out hw := by
  symm; refine eq_stationaryDist_of_stationary D hconn hd_out _
    (stationaryDist_nonneg D hconn hd_out hw) (sum_stationaryDist D hconn hd_out hw) ?_
  rw [transitionMatrix_const_mul D hc.ne' w]; exact stationaryDist_vecMul D hconn hd_out hw

/-- Scaling all arc weights by a positive constant leaves `kemenyConstant` unchanged. -/
theorem kemenyConstant_const_mul {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V)
    (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) {c : ℝ} (hc : 0 < c) :
    kemenyConstant D hconn hd_out (fun e ↦ mul_pos hc (hw e)) =
      kemenyConstant D hconn hd_out hw := by
  classical
  apply Complex.ofReal_injective
  rw [kemenyConstant_eq_sum_eigenvalue_inv_multiset D hconn hd_out _,
    kemenyConstant_eq_sum_eigenvalue_inv_multiset D hconn hd_out hw,
    transitionMatrix_const_mul D hc.ne' w]

end ThetaConnectivity

/-! ### 2. Normalized Incidence Matrices and Biclique Stationary / Kemeny Reductions -/

section StationaryAndKemenyReduction

/-- Normalized left biclique incidence matrix `R_ε`. -/
noncomputable def markovIncidenceR {V ι : Type*} [Fintype V] (D : Digraph V)
    (ε : ι → Biclique D) : Matrix V ι ℝ := by
  classical
  exact Matrix.of fun u j ↦
    if u ∈ (ε j).left then (D.outDegree u : ℝ)⁻¹ * ((ε j).right.card : ℝ) else 0

/-- Definitional expansion of `markovIncidenceR`. -/
theorem markovIncidenceR_def {V ι : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (ε : ι → Biclique D) : markovIncidenceR D ε = Matrix.of fun u j ↦
      if u ∈ (ε j).left then (D.outDegree u : ℝ)⁻¹ * ((ε j).right.card : ℝ) else 0 := by
  classical unfold markovIncidenceR; ext u j; by_cases h : u ∈ (ε j).left <;> simp [h]

@[simp, grind =] theorem markovIncidenceR_apply {V ι : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (ε : ι → Biclique D) (u : V) (j : ι) :
    markovIncidenceR D ε u j =
      if u ∈ (ε j).left then (D.outDegree u : ℝ)⁻¹ * ((ε j).right.card : ℝ) else 0 := by
  rw [markovIncidenceR_def, Matrix.of_apply]

/-- Normalized right biclique incidence matrix `S_ε`. -/
noncomputable def markovIncidenceS {V ι : Type*} {D : Digraph V}
    (ε : ι → Biclique D) : Matrix ι V ℝ := by
  classical exact Matrix.of fun i u ↦ if u ∈ (ε i).right then ((ε i).right.card : ℝ)⁻¹ else 0

/-- Definitional expansion of `markovIncidenceS`. -/
theorem markovIncidenceS_def {V ι : Type*} [DecidableEq V] {D : Digraph V} (ε : ι → Biclique D) :
    markovIncidenceS ε =
      Matrix.of fun i u ↦ if u ∈ (ε i).right then ((ε i).right.card : ℝ)⁻¹ else 0 := by
  classical unfold markovIncidenceS; ext i u; by_cases h : u ∈ (ε i).right <;> simp [h]

@[simp, grind =] theorem markovIncidenceS_apply {V ι : Type*} [DecidableEq V] {D : Digraph V}
    (ε : ι → Biclique D) (i : ι) (u : V) :
    markovIncidenceS ε i u = if u ∈ (ε i).right then ((ε i).right.card : ℝ)⁻¹ else 0 := by
  rw [markovIncidenceS_def, Matrix.of_apply]

/-- Product identity `R_ε * S_ε = unitTransitionMatrix D`. -/
theorem markovIncidenceR_mul_S {V ι : Type*} [Fintype V] [Fintype ι] (D : Digraph V)
    {ε : ι → Biclique D} (hε : IsBicliquePartition D ε) :
    markovIncidenceR D ε * markovIncidenceS ε = unitTransitionMatrix D := by
  classical
  ext u v; rw [Matrix.mul_apply]
  have hterm : ∀ j : ι, markovIncidenceR D ε u j * markovIncidenceS ε j v =
      if u ∈ (ε j).left ∧ v ∈ (ε j).right then (D.outDegree u : ℝ)⁻¹ else 0 := fun j ↦ by
    have hq : ((ε j).right.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ε j).right_nonempty.card_pos.ne'
    rw [markovIncidenceR_apply, markovIncidenceS_apply]
    by_cases hl : u ∈ (ε j).left <;> by_cases hr : v ∈ (ε j).right
    · simp [hl, hr, mul_assoc, mul_inv_cancel₀ hq]
    all_goals simp [hl, hr]
  simp_rw [hterm]; by_cases huv : D.Adj u v
  · obtain ⟨j₀, hj₀, huniq⟩ := (isBicliquePartition_iff D ε).mp hε ⟨u, v, huv⟩
    have hf : Finset.univ.filter (fun j : ι ↦ u ∈ (ε j).left ∧ v ∈ (ε j).right) = {j₀} := by
      ext j; simpa using ⟨fun hj ↦ huniq j hj, fun hj ↦ hj ▸ hj₀⟩
    rw [← Finset.sum_filter, hf, Finset.sum_singleton, unitTransitionMatrix_apply_adj D huv]
  · rw [unitTransitionMatrix_apply_not_adj D huv]
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp [show ¬ (u ∈ (ε j).left ∧ v ∈ (ε j).right) from
        fun ⟨hl, hr⟩ ↦ huv ((ε j).adj_mem u hl v hr)]

/-- Product identity `S_ε * R_ε = transitionMatrix (bicliqueDigraph ε) (thetaWeights ε)`. -/
theorem markovIncidenceS_mul_R {V ι : Type*} [Fintype V] [Fintype ι] (D : Digraph V)
    (hd_out : ∀ u : V, 0 < D.outDegree u) {ε : ι → Biclique D} (hε : IsBicliquePartition D ε) :
    markovIncidenceS ε * markovIncidenceR D ε =
      transitionMatrix (bicliqueDigraph ε) (thetaWeights ε) := by
  classical
  ext i j; rw [Matrix.mul_apply]
  have hterm : ∀ u : V, markovIncidenceS ε i u * markovIncidenceR D ε u j =
      if u ∈ (ε i).right ∧ u ∈ (ε j).left then
        ((ε i).right.card : ℝ)⁻¹ * (((ε j).right.card : ℝ) * (D.outDegree u : ℝ)⁻¹)
      else 0 := fun u ↦ by
    rw [markovIncidenceS_apply, markovIncidenceR_apply]
    by_cases hi : u ∈ (ε i).right <;> by_cases hj : u ∈ (ε j).left <;>
      simp [hi, hj, mul_comm, mul_left_comm]
  simp_rw [hterm]; by_cases hadj : (bicliqueDigraph ε).Adj i j
  · rw [transitionMatrix_apply_adj _ _ hadj,
      weightedOutDeg_thetaWeights_eq_card_right hd_out hε i,
      thetaWeights_def, div_eq_inv_mul, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun u : V ↦ u ∈ (ε i).right ∧ u ∈ (ε j).left) =
        (ε i).right ∩ (ε j).left := by ext u; simp [Finset.mem_filter, Finset.mem_inter]
    rw [hf, ← Finset.mul_sum, ← Finset.mul_sum]
  · rw [transitionMatrix_apply_not_adj _ _ hadj]
    exact Finset.sum_eq_zero fun u _ ↦ by
      simp [show ¬ (u ∈ (ε i).right ∧ u ∈ (ε j).left) from
        fun ⟨hr, hl⟩ ↦ hadj ((bicliqueDigraph_adj ε i j).mpr ⟨u, hr, hl⟩)]

private theorem charpoly_comm_unit_theta {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] [DecidableEq ι] (D : Digraph V) (hd_out : ∀ u : V, 0 < D.outDegree u)
    {ε : ι → Biclique D} (hε : IsBicliquePartition D ε) :
    Polynomial.X ^ Fintype.card ι * (unitTransitionMatrix D).charpoly =
      Polynomial.X ^ Fintype.card V *
        (transitionMatrix (bicliqueDigraph ε) (thetaWeights ε)).charpoly := by
  have h := X_pow_mul_charpoly_mul_comm (markovIncidenceR D ε) (markovIncidenceS ε)
  rwa [markovIncidenceR_mul_S D hε, markovIncidenceS_mul_R D hd_out hε] at h

/-- Biclique-partition reduction for Kemeny's constant: `K(D) = K(Θ(ε)) + |V| - |ι|`. -/
theorem thm4_1_kemenyConstant_reduction {V ι : Type*} [Fintype V] [Fintype ι] [Nonempty V]
    (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u : V, 0 < D.outDegree u)
    (ε : ι → Biclique D) (hε : IsBicliquePartition D ε) :
    let _ : Nonempty ι := nonempty_biclique_index hd_out hε
    unitKemenyConstant D hconn hd_out =
      kemenyConstant (bicliqueDigraph ε) (isStronglyConnected_bicliqueDigraph hconn hε)
          (outDegree_bicliqueDigraph_pos hd_out hε) (thetaWeights_pos hd_out ε) +
        (Fintype.card V : ℝ) - (Fintype.card ι : ℝ) := by
  classical
  let _ : Nonempty ι := nonempty_biclique_index hd_out hε
  let hconn_Θ := isStronglyConnected_bicliqueDigraph hconn hε
  let hd_Θ := outDegree_bicliqueDigraph_pos hd_out hε
  let hw_Θ := thetaWeights_pos hd_out ε
  let p_D : ℂ[X] := ((unitTransitionMatrix D).map Complex.ofReal).charpoly
  let p_Θ : ℂ[X] :=
    ((transitionMatrix (bicliqueDigraph ε) (thetaWeights ε)).map Complex.ofReal).charpoly
  have hmap_D : p_D = (unitTransitionMatrix D).charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map _ Complex.ofRealHom
  have hmap_Θ : p_Θ = (transitionMatrix (bicliqueDigraph ε) (thetaWeights ε)).charpoly.map
      Complex.ofRealHom := Matrix.charpoly_map _ Complex.ofRealHom
  have hpoly : (Polynomial.X : ℂ[X]) ^ Fintype.card ι * p_D =
      (Polynomial.X : ℂ[X]) ^ Fintype.card V * p_Θ := by
    simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, ← hmap_D, ← hmap_Θ]
      using congrArg (Polynomial.map Complex.ofRealHom) (charpoly_comm_unit_theta D hd_out hε)
  have hX_ne (m : ℕ) : (Polynomial.X : ℂ[X]) ^ m ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
  have hroots := congrArg Polynomial.roots hpoly
  rw [Polynomial.roots_mul (mul_ne_zero (hX_ne _) (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_mul (mul_ne_zero (hX_ne _) (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_X_pow, Polynomial.roots_X_pow] at hroots
  have h1_D : (1 : ℂ) ∈ p_D.roots := by
    change (1 : ℂ) ∈ ((unitTransitionMatrix D).map Complex.ofReal).charpoly.roots
    rw [unitTransitionMatrix_def]
    exact (one_mem_and_ne_one_roots_erase_transitionMatrix D hconn hd_out (fun _ ↦ zero_lt_one)).1
  have h1_Θ : (1 : ℂ) ∈ p_Θ.roots :=
    (one_mem_and_ne_one_roots_erase_transitionMatrix (bicliqueDigraph ε) hconn_Θ hd_Θ hw_Θ).1
  rw [← Multiset.cons_erase h1_D, ← Multiset.cons_erase h1_Θ, Multiset.add_cons,
    Multiset.add_cons, Multiset.cons_inj_right] at hroots
  have hsum := congrArg (fun m : Multiset ℂ ↦ (m.map fun μ ↦ 1 / (1 - μ)).sum) hroots
  simp only [Multiset.nsmul_singleton, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
    Multiset.sum_replicate, sub_zero, div_one, nsmul_eq_mul, mul_one] at hsum
  rw [← unitKemenyConstant_eq_sum_eigenvalue_inv_multiset D hconn hd_out,
    ← kemenyConstant_eq_sum_eigenvalue_inv_multiset (bicliqueDigraph ε) hconn_Θ hd_Θ hw_Θ] at hsum
  have hreal : (Fintype.card ι : ℝ) + unitKemenyConstant D hconn hd_out =
      (Fintype.card V : ℝ) + kemenyConstant (bicliqueDigraph ε) hconn_Θ hd_Θ hw_Θ :=
    Complex.ofReal_injective (by simpa [Complex.ofReal_add, Complex.ofReal_natCast] using hsum)
  linarith
/-- On `[Nontrivial V]`, strong connectivity alone gives `K(D) = K(Θ(ε)) + |V| - |ι|`. -/
theorem thm4_1_kemenyConstant_reduction_of_nontrivial {V ι : Type*} [Fintype V] [Fintype ι]
    [Nontrivial V] (D : Digraph V) (hconn : D.IsStronglyConnected)
    (ε : ι → Biclique D) (hε : IsBicliquePartition D ε) :
    let hd_out := outDegree_pos_of_isStronglyConnected hconn
    let _ : Nonempty ι := nonempty_biclique_index hd_out hε
    unitKemenyConstant D hconn hd_out =
      kemenyConstant (bicliqueDigraph ε) (isStronglyConnected_bicliqueDigraph hconn hε)
          (outDegree_bicliqueDigraph_pos hd_out hε) (thetaWeights_pos hd_out ε) +
        (Fintype.card V : ℝ) - (Fintype.card ι : ℝ) :=
  thm4_1_kemenyConstant_reduction D hconn (outDegree_pos_of_isStronglyConnected hconn) ε hε

private theorem charpoly_derivative_eval_one_transitionMatrix {α : Type*} [Fintype α]
    [DecidableEq α] (G : Digraph α) {w : DigraphArc G → ℝ}
    (hd : ∀ x : α, weightedOutDeg G w x ≠ 0) :
    (transitionMatrix G w).charpoly.derivative.eval 1 =
      ∑ x : α, ((1 - transitionMatrix G w).submatrix
        (fun y : {z : α // z ≠ x} ↦ y.1) (fun y : {z : α // z ≠ x} ↦ y.1)).det := by
  rw [Matrix.eval_derivative_charpoly, show algebraMap ℝ (Matrix α α ℝ) 1 = 1 from map_one _,
    Matrix.trace]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.diag_apply, one_sub_transitionMatrix_eq_digraphLaplacian G hd,
    adjugate_digraphLaplacian, det_submatrix_digraphLaplacian_same]

private theorem charpoly_eval_one_transitionMatrix {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (G : Digraph α) {w : DigraphArc G → ℝ} (hd : ∀ x : α, weightedOutDeg G w x ≠ 0) :
    (transitionMatrix G w).charpoly.eval 1 = 0 := by
  rw [Matrix.eval_charpoly, show Matrix.scalar α (1 : ℝ) = 1 from map_one _,
    one_sub_transitionMatrix_eq_digraphLaplacian G hd, det_digraphLaplacian_eq_zero]

/-- Equality of the principal-cofactor sums of `1 - P_D` and `1 - P_{Θ(ε)}`. -/
theorem sum_cofactor_unitTransitionMatrix_eq_sum_cofactor_theta {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι] [Nonempty V]
    (D : Digraph V) (hd_out : ∀ u : V, 0 < D.outDegree u)
    (ε : ι → Biclique D) (hε : IsBicliquePartition D ε) :
    (∑ v : V, ((1 - unitTransitionMatrix D).submatrix
        (fun x : {y : V // y ≠ v} ↦ x.1) (fun x : {y : V // y ≠ v} ↦ x.1)).det) =
      ∑ i : ι, ((1 - transitionMatrix (bicliqueDigraph ε) (thetaWeights ε)).submatrix
        (fun x : {y : ι // y ≠ i} ↦ x.1) (fun x : {y : ι // y ≠ i} ↦ x.1)).det := by
  let _ : Nonempty ι := nonempty_biclique_index hd_out hε
  have hd_D : ∀ u : V, weightedOutDeg D (fun _ ↦ (1 : ℝ)) u ≠ 0 := fun u ↦ by
    rw [weightedOutDeg_one]; exact Nat.cast_ne_zero.mpr (hd_out u).ne'
  have hd_Θ : ∀ i : ι, weightedOutDeg (bicliqueDigraph ε) (thetaWeights ε) i ≠ 0 := fun i ↦ by
    rw [weightedOutDeg_thetaWeights_eq_card_right hd_out hε i]
    exact Nat.cast_ne_zero.mpr (ε i).right_nonempty.card_pos.ne'
  have hderiv := congrArg (fun p : ℝ[X] ↦ p.derivative.eval 1)
    (charpoly_comm_unit_theta D hd_out hε)
  simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul] at hderiv
  rw [unitTransitionMatrix_def] at hderiv ⊢
  rwa [charpoly_eval_one_transitionMatrix D hd_D,
    charpoly_eval_one_transitionMatrix (bicliqueDigraph ε) hd_Θ, mul_zero, mul_zero,
    zero_add, zero_add, charpoly_derivative_eval_one_transitionMatrix D hd_D,
    charpoly_derivative_eval_one_transitionMatrix (bicliqueDigraph ε) hd_Θ] at hderiv

/-- The product `∏_{μ ∈ roots(P_{Θ(ε)}) \ {1}} (1 - μ)` equals both principal-cofactor sums. -/
theorem prod_one_sub_eigenvalues_theta_eq_sum_cofactor {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι] [DecidableEq ℂ] [Nonempty V]
    (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u : V, 0 < D.outDegree u)
    (ε : ι → Biclique D) (hε : IsBicliquePartition D ε) :
    let p_Θ :=
      ((transitionMatrix (bicliqueDigraph ε) (thetaWeights ε)).map Complex.ofReal).charpoly
    ((p_Θ.roots.erase 1).map fun μ ↦ 1 - μ).prod =
        Complex.ofReal (∑ v : V, ((1 - unitTransitionMatrix D).submatrix
          (fun x : {y : V // y ≠ v} ↦ x.1) (fun x : {y : V // y ≠ v} ↦ x.1)).det) ∧
      ((p_Θ.roots.erase 1).map fun μ ↦ 1 - μ).prod =
        Complex.ofReal (∑ i : ι,
          ((1 - transitionMatrix (bicliqueDigraph ε) (thetaWeights ε)).submatrix
            (fun x : {y : ι // y ≠ i} ↦ x.1) (fun x : {y : ι // y ≠ i} ↦ x.1)).det) := by
  let _ : Nonempty ι := nonempty_biclique_index hd_out hε
  let P_Θ := transitionMatrix (bicliqueDigraph ε) (thetaWeights ε)
  let p_Θ : ℂ[X] := (P_Θ.map Complex.ofReal).charpoly
  have hd_Θ : ∀ i : ι, weightedOutDeg (bicliqueDigraph ε) (thetaWeights ε) i ≠ 0 := fun i ↦ by
    rw [weightedOutDeg_thetaWeights_eq_card_right hd_out hε i]
    exact Nat.cast_ne_zero.mpr (ε i).right_nonempty.card_pos.ne'
  let s : Multiset ℂ := p_Θ.roots.erase 1
  have h1_mem : (1 : ℂ) ∈ p_Θ.roots :=
    (one_mem_and_ne_one_roots_erase_transitionMatrix (bicliqueDigraph ε)
      (isStronglyConnected_bicliqueDigraph hconn hε)
      (outDegree_bicliqueDigraph_pos hd_out hε) (thetaWeights_pos hd_out ε)).1
  let q : ℂ[X] := (s.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod
  have hfac : p_Θ = (Polynomial.X - 1) * q := by
    have hsp := (IsAlgClosed.splits p_Θ).eq_prod_roots
    rw [(P_Θ.map Complex.ofReal).charpoly_monic.leadingCoeff, map_one, one_mul] at hsp
    conv_lhs => rw [hsp, ← Multiset.cons_erase h1_mem]
    simp only [s, q, Multiset.map_cons, Multiset.prod_cons, map_one]
  have hq_eval : q.eval 1 = (s.map fun μ ↦ 1 - μ).prod := by
    dsimp only [q]; induction s using Multiset.induction_on <;> simp [*]
  have hp_deriv : p_Θ.derivative.eval 1 = Complex.ofReal (P_Θ.charpoly.derivative.eval 1) := by
    rw [show p_Θ = P_Θ.charpoly.map Complex.ofRealHom from
      Matrix.charpoly_map P_Θ Complex.ofRealHom, Polynomial.derivative_map, Polynomial.eval_map]
    simp
  have h2 : (s.map fun μ ↦ 1 - μ).prod =
      Complex.ofReal (∑ i : ι, ((1 - P_Θ).submatrix
        (fun x : {y : ι // y ≠ i} ↦ x.1) (fun x : {y : ι // y ≠ i} ↦ x.1)).det) := by
    have hd1 : p_Θ.derivative.eval 1 = (s.map fun μ ↦ 1 - μ).prod := by
      rw [hfac, Polynomial.derivative_mul]; simpa using hq_eval
    rw [← hd1, hp_deriv, charpoly_derivative_eval_one_transitionMatrix (bicliqueDigraph ε) hd_Θ]
  exact ⟨h2.trans (congrArg Complex.ofReal
    (sum_cofactor_unitTransitionMatrix_eq_sum_cofactor_theta D hd_out ε hε).symm), h2⟩

/-- Normalized weights on `bipartiteBicliqueDigraph D ε` for `fromBlocks 1 (-R_ε) (-S_ε) 1`. -/
noncomputable def markovBipartiteWeights {V ι : Type*} [Fintype V] (D : Digraph V)
    (ε : ι → Biclique D) : DigraphArc (bipartiteBicliqueDigraph D ε) → ℝ := fun a ↦
  match a.tail, a.head with
  | Sum.inl u, Sum.inr j => (D.outDegree u : ℝ)⁻¹ * ((ε j).right.card : ℝ)
  | Sum.inr i, Sum.inl _ => ((ε i).right.card : ℝ)⁻¹
  | Sum.inl _, Sum.inl _ | Sum.inr _, Sum.inr _ => 0
/-- Definitional expansion of `markovBipartiteWeights`. -/
theorem markovBipartiteWeights_def {V ι : Type*} [Fintype V] (D : Digraph V) (ε : ι → Biclique D)
    (a : DigraphArc (bipartiteBicliqueDigraph D ε)) : markovBipartiteWeights D ε a =
      match a.tail, a.head with
      | Sum.inl u, Sum.inr j => (D.outDegree u : ℝ)⁻¹ * ((ε j).right.card : ℝ)
      | Sum.inr i, Sum.inl _ => ((ε i).right.card : ℝ)⁻¹
      | Sum.inl _, Sum.inl _ | Sum.inr _, Sum.inr _ => 0 := by unfold markovBipartiteWeights; rfl
@[simp, grind =] theorem markovBipartiteWeights_apply_inl_inr {V ι : Type*} [Fintype V]
    (D : Digraph V) (ε : ι → Biclique D) {u : V} {j : ι}
    (h : (bipartiteBicliqueDigraph D ε).Adj (Sum.inl u) (Sum.inr j)) :
    markovBipartiteWeights D ε ⟨Sum.inl u, Sum.inr j, h⟩ =
      (D.outDegree u : ℝ)⁻¹ * ((ε j).right.card : ℝ) := by unfold markovBipartiteWeights; rfl
@[simp, grind =] theorem markovBipartiteWeights_apply_inr_inl {V ι : Type*} [Fintype V]
    (D : Digraph V) (ε : ι → Biclique D) {i : ι} {u : V}
    (h : (bipartiteBicliqueDigraph D ε).Adj (Sum.inr i) (Sum.inl u)) :
    markovBipartiteWeights D ε ⟨Sum.inr i, Sum.inl u, h⟩ = ((ε i).right.card : ℝ)⁻¹ := by
  unfold markovBipartiteWeights; rfl

/-- Block form `fromBlocks 1 (-markovIncidenceR D ε) (-markovIncidenceS ε) 1` of the normalized
bipartite Laplacian. -/
theorem digraphLaplacian_markovBipartite {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] [DecidableEq ι] (D : Digraph V) (hd_out : ∀ u : V, 0 < D.outDegree u)
    {ε : ι → Biclique D} (hε : IsBicliquePartition D ε) :
    digraphLaplacian (bipartiteBicliqueDigraph D ε) (markovBipartiteWeights D ε) =
      Matrix.fromBlocks 1 (-markovIncidenceR D ε) (-markovIncidenceS ε) 1 := by
  classical
  have hout_inl : ∀ u : V,
      weightedOutDeg (bipartiteBicliqueDigraph D ε) (markovBipartiteWeights D ε) (Sum.inl u) =
        1 := fun u ↦ by
    have hd_ne : (D.outDegree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd_out u).ne'
    rw [weightedOutDeg_def, Fintype.sum_sum_type]
    have h2 : (∑ j : ι,
        if h : (bipartiteBicliqueDigraph D ε).Adj (Sum.inl u) (Sum.inr j) then
          markovBipartiteWeights D ε ⟨Sum.inl u, Sum.inr j, h⟩ else 0) =
      (D.outDegree u : ℝ)⁻¹ * ∑ j : ι, if u ∈ (ε j).left then ((ε j).right.card : ℝ) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : u ∈ (ε j).left
      · have hadj := (bipartiteBicliqueDigraph_adj_inl_inr D ε u j).mpr hj; simp [hj, hadj]
      · simp [hj]
    simp only [bipartiteBicliqueDigraph_not_adj_inl_inl, ↓reduceDIte, Finset.sum_const_zero,
      zero_add, h2, sum_card_right_filter_mem_left hε u, inv_mul_cancel₀ hd_ne]
  have hout_inr : ∀ i : ι,
      weightedOutDeg (bipartiteBicliqueDigraph D ε) (markovBipartiteWeights D ε) (Sum.inr i) =
        1 := fun i ↦ by
    have hq_ne : ((ε i).right.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ε i).right_nonempty.card_pos.ne'
    rw [weightedOutDeg_def, Fintype.sum_sum_type]
    have h1 : (∑ u : V,
        if h : (bipartiteBicliqueDigraph D ε).Adj (Sum.inr i) (Sum.inl u) then
          markovBipartiteWeights D ε ⟨Sum.inr i, Sum.inl u, h⟩ else 0) =
        ∑ u ∈ (ε i).right, ((ε i).right.card : ℝ)⁻¹ := by
      conv_rhs => rw [show (ε i).right = Finset.univ.filter (· ∈ (ε i).right) by ext; simp,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u ∈ (ε i).right
      · have hadj := (bipartiteBicliqueDigraph_adj_inr_inl D ε i u).mpr hu; simp [hu, hadj]
      · simp [hu]
    simp only [bipartiteBicliqueDigraph_not_adj_inr_inr, ↓reduceDIte, Finset.sum_const_zero,
      add_zero, h1, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hq_ne]
  ext x y; rcases x with u | i <;> rcases y with v | j
  · by_cases huv : u = v
    · subst huv; simp [digraphLaplacian_apply_same, hout_inl u]
    · simp [digraphLaplacian_apply_of_ne _ _ (show (Sum.inl u : V ⊕ ι) ≠ Sum.inl v by simp [huv]),
        Matrix.one_apply_ne huv]
  · rw [digraphLaplacian_apply_of_ne _ _ (by simp), Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
      markovIncidenceR_apply]; by_cases hj : u ∈ (ε j).left <;> simp [hj]
  · rw [digraphLaplacian_apply_of_ne _ _ (by simp), Matrix.fromBlocks_apply₂₁, Matrix.neg_apply,
      markovIncidenceS_apply]; by_cases hi : v ∈ (ε i).right <;> simp [hi]
  · by_cases hij : i = j
    · subst hij; simp [digraphLaplacian_apply_same, hout_inr i]
    · simp [digraphLaplacian_apply_of_ne _ _ (show (Sum.inr i : V ⊕ ι) ≠ Sum.inr j by simp [hij]),
        Matrix.one_apply_ne hij]

/-- Spanning-tree enumerator of `(bipartiteBicliqueDigraph D ε, markovBipartiteWeights D ε)` at
`Sum.inl u` equals `det(1 - P_D(u, u))`. -/
theorem weightedTreeEnumerator_markovBipartite_inl {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] (D : Digraph V) (hd_out : ∀ u : V, 0 < D.outDegree u)
    {ε : ι → Biclique D} (hε : IsBicliquePartition D ε) (u : V) :
    weightedTreeEnumerator (bipartiteBicliqueDigraph D ε) (markovBipartiteWeights D ε)
        (Sum.inl u) =
      ((1 - unitTransitionMatrix D).submatrix
        (fun x : {y : V // y ≠ u} ↦ x.1) (fun x : {y : V // y ≠ u} ↦ x.1)).det := by
  classical
  have hd_D : ∀ v : V, weightedOutDeg D (fun _ ↦ (1 : ℝ)) v ≠ 0 := fun v ↦ by
    rw [weightedOutDeg_one]; exact Nat.cast_ne_zero.mpr (hd_out v).ne'
  have hG₁ : digraphLaplacian D (fun e ↦ (1 : ℝ) / weightedOutDeg D (fun _ ↦ 1) e.tail) =
      (1 : Matrix V V ℝ) - markovIncidenceR D ε * (1 : Matrix ι ι ℝ)⁻¹ * markovIncidenceS ε := by
    rw [inv_one, Matrix.mul_one, markovIncidenceR_mul_S D hε, unitTransitionMatrix_def,
      ← one_sub_transitionMatrix_eq_digraphLaplacian D hd_D]
  have hschur := weightedTreeEnumerator_schur_inl
    (digraphLaplacian_markovBipartite D hd_out hε) (by simp : (1 : Matrix ι ι ℝ).det ≠ 0) hG₁ u
  rwa [Matrix.det_one, one_mul, ← det_submatrix_digraphLaplacian_same D,
    ← one_sub_transitionMatrix_eq_digraphLaplacian D hd_D, ← unitTransitionMatrix_def] at hschur

/-- Spanning-tree enumerator of `(bipartiteBicliqueDigraph D ε, markovBipartiteWeights D ε)` at
`Sum.inr i` equals `det(1 - P_{Θ(ε)}(i, i))`. -/
theorem weightedTreeEnumerator_markovBipartite_inr {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] (D : Digraph V) (hd_out : ∀ u : V, 0 < D.outDegree u)
    {ε : ι → Biclique D} (hε : IsBicliquePartition D ε) (i : ι) :
    weightedTreeEnumerator (bipartiteBicliqueDigraph D ε) (markovBipartiteWeights D ε)
        (Sum.inr i) =
      ((1 - transitionMatrix (bicliqueDigraph ε) (thetaWeights ε)).submatrix
        (fun x : {y : ι // y ≠ i} ↦ x.1) (fun x : {y : ι // y ≠ i} ↦ x.1)).det := by
  classical
  have hd_Θ : ∀ j : ι, weightedOutDeg (bicliqueDigraph ε) (thetaWeights ε) j ≠ 0 := fun j ↦ by
    rw [weightedOutDeg_thetaWeights_eq_card_right hd_out hε j]
    exact Nat.cast_ne_zero.mpr (ε j).right_nonempty.card_pos.ne'
  have hG₂ : digraphLaplacian (bicliqueDigraph ε)
      (fun e ↦ thetaWeights ε e / weightedOutDeg (bicliqueDigraph ε) (thetaWeights ε) e.tail) =
      (1 : Matrix ι ι ℝ) - markovIncidenceS ε * (1 : Matrix V V ℝ)⁻¹ * markovIncidenceR D ε := by
    rw [inv_one, Matrix.mul_one, markovIncidenceS_mul_R D hd_out hε,
      ← one_sub_transitionMatrix_eq_digraphLaplacian (bicliqueDigraph ε) hd_Θ]
  have hschur := weightedTreeEnumerator_schur_inr
    (digraphLaplacian_markovBipartite D hd_out hε) (by simp : (1 : Matrix V V ℝ).det ≠ 0) hG₂ i
  rwa [Matrix.det_one, one_mul, ← det_submatrix_digraphLaplacian_same (bicliqueDigraph ε),
    ← one_sub_transitionMatrix_eq_digraphLaplacian (bicliqueDigraph ε) hd_Θ] at hschur

/-- Principal-cofactor reduction `det(1 - P_D(u, u)) = ∑_{i : u ∈ (ε i).right} |Q_i^(2)|⁻¹
det(1 - P_{Θ(ε)}(i, i))`. -/
theorem cofactor_unitTransitionMatrix_eq_sum_cofactor_theta {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι]
    (D : Digraph V) (hd_out : ∀ u : V, 0 < D.outDegree u)
    (ε : ι → Biclique D) (hε : IsBicliquePartition D ε) (u : V) :
    ((1 - unitTransitionMatrix D).submatrix
        (fun x : {y : V // y ≠ u} ↦ x.1) (fun x : {y : V // y ≠ u} ↦ x.1)).det =
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ u ∈ (ε i).right),
        ((ε i).right.card : ℝ)⁻¹ *
          ((1 - transitionMatrix (bicliqueDigraph ε) (thetaWeights ε)).submatrix
            (fun x : {y : ι // y ≠ i} ↦ x.1) (fun x : {y : ι // y ≠ i} ↦ x.1)).det := by
  have _ : Nonempty (V ⊕ ι) := ⟨Sum.inl u⟩
  have hker := congrFun (vecMul_digraphLaplacian_weightedTreeEnumerator
    (bipartiteBicliqueDigraph D ε) (markovBipartiteWeights D ε)) (Sum.inl u)
  rw [digraphLaplacian_markovBipartite D hd_out hε] at hker
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Pi.zero_apply] at hker
  rw [Finset.sum_eq_single u (fun v _ hvu ↦ by rw [Matrix.one_apply_ne hvu, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ u) h), Matrix.one_apply_eq, mul_one,
    weightedTreeEnumerator_markovBipartite_inl D hd_out hε u] at hker
  simp_rw [mul_neg, Finset.sum_neg_distrib] at hker
  refine (eq_of_add_neg_eq_zero hker).trans ?_
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedTreeEnumerator_markovBipartite_inr D hd_out hε i, markovIncidenceS_apply]
  by_cases hi : u ∈ (ε i).right <;> simp [hi, mul_comm]

/-- Biclique-partition reduction for the stationary distribution:
`π_u(D) = ∑_{i : u ∈ (ε i).right} |(ε i).right|⁻¹ * π_i(Θ(ε))`. -/
theorem thm4_1_stationaryDist_reduction {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    [Nonempty V] (D : Digraph V) (hconn : D.IsStronglyConnected)
    (hd_out : ∀ u : V, 0 < D.outDegree u) (ε : ι → Biclique D) (hε : IsBicliquePartition D ε)
    (u : V) :
    let _ : Nonempty ι := nonempty_biclique_index hd_out hε
    unitStationaryDist D hconn hd_out u =
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ u ∈ (ε i).right),
        ((ε i).right.card : ℝ)⁻¹ *
          stationaryDist (bicliqueDigraph ε) (isStronglyConnected_bicliqueDigraph hconn hε)
            (outDegree_bicliqueDigraph_pos hd_out hε) (thetaWeights_pos hd_out ε) i := by
  classical
  let _ : Nonempty ι := nonempty_biclique_index hd_out hε
  rw [unitStationaryDist_eq_cofactor_div D hconn hd_out u,
    cofactor_unitTransitionMatrix_eq_sum_cofactor_theta D hd_out ε hε u,
    sum_cofactor_unitTransitionMatrix_eq_sum_cofactor_theta D hd_out ε hε, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_div_assoc, ← stationaryDist_eq_cofactor_div (bicliqueDigraph ε)
    (isStronglyConnected_bicliqueDigraph hconn hε) (outDegree_bicliqueDigraph_pos hd_out hε)
    (thetaWeights_pos hd_out ε) i]

/-- On `[Nontrivial V]`, strong connectivity alone gives the stationary-distribution reduction. -/
theorem thm4_1_stationaryDist_reduction_of_nontrivial {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] [Nontrivial V] (D : Digraph V) (hconn : D.IsStronglyConnected)
    (ε : ι → Biclique D) (hε : IsBicliquePartition D ε) (u : V) :
    let hd_out := outDegree_pos_of_isStronglyConnected hconn
    let _ : Nonempty ι := nonempty_biclique_index hd_out hε
    unitStationaryDist D hconn hd_out u =
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ u ∈ (ε i).right),
        ((ε i).right.card : ℝ)⁻¹ *
          stationaryDist (bicliqueDigraph ε) (isStronglyConnected_bicliqueDigraph hconn hε)
            (outDegree_bicliqueDigraph_pos hd_out hε) (thetaWeights_pos hd_out ε) i :=
  thm4_1_stationaryDist_reduction D hconn (outDegree_pos_of_isStronglyConnected hconn) ε hε u

end StationaryAndKemenyReduction

/-! ### 3. `k`-Blow-Up Digraph Formulas -/

section DigraphBlowUp

private theorem reflTransGen_digraphBlowUp_of_adj_reflTransGen {V : Type*} {D : Digraph V}
    {k : ℕ} {x z y : V} (hxz : D.Adj x z) (hzy : Relation.ReflTransGen D.Adj z y)
    (a b : Fin k) : Relation.ReflTransGen (digraphBlowUp D k).Adj (x, a) (y, b) := by
  induction hzy generalizing x a b with
  | refl => exact .single ((digraphBlowUp_adj D k (x, a) (z, b)).mpr hxz)
  | @tail w c _ hwc ih => exact (ih hxz a b).tail ((digraphBlowUp_adj D k (w, b) (c, b)).mpr hwc)

/-- Strong connectivity of `digraphBlowUp D k` when `D` is strongly connected with positive
outdegrees. -/
theorem isStronglyConnected_digraphBlowUp {V : Type*} [Fintype V] {D : Digraph V}
    (hconn : D.IsStronglyConnected) (hd_out : ∀ u : V, 0 < D.outDegree u) (k : ℕ) :
    (digraphBlowUp D k).IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]; rintro ⟨x, a⟩ ⟨y, b⟩
  obtain ⟨z, hxz⟩ := Digraph.outDegree_pos_iff.mp (hd_out x)
  exact reflTransGen_digraphBlowUp_of_adj_reflTransGen hxz (hconn.reflTransGen z y) a b
/-- Strong connectivity of `digraphBlowUp D k` on `[Nontrivial V]`. -/
theorem isStronglyConnected_digraphBlowUp_of_nontrivial {V : Type*} [Nontrivial V]
    {D : Digraph V} (hconn : D.IsStronglyConnected) (k : ℕ) :
    (digraphBlowUp D k).IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]; rintro ⟨x, a⟩ ⟨y, b⟩
  obtain ⟨w, hwx⟩ := exists_ne x
  rcases Relation.ReflTransGen.cases_head (hconn.reflTransGen x w) with rfl | ⟨z, hxz, _⟩
  · exact absurd rfl hwx
  · exact reflTransGen_digraphBlowUp_of_adj_reflTransGen hxz (hconn.reflTransGen z y) a b
/-- Positive outdegrees in `digraphBlowUp D k` when `0 < k` and `D` has positive outdegrees. -/
theorem outDegree_digraphBlowUp_pos {V : Type*} [Fintype V] (D : Digraph V) {k : ℕ} (hk : 0 < k)
    (hd_out : ∀ u : V, 0 < D.outDegree u) (u : V × Fin k) :
    0 < (digraphBlowUp D k).outDegree u := by
  rw [outDegree_digraphBlowUp]; exact Nat.mul_pos hk (hd_out u.1)
/-- Blowing up each biclique in a biclique partition `ε` yields a biclique partition of `D(k)`. -/
theorem isBicliquePartition_bicliqueBlowUp {V ι : Type*} {D : Digraph V}
    {ε : ι → Biclique D} (hε : IsBicliquePartition D ε) {k : ℕ} (hk : 0 < k) :
    IsBicliquePartition (digraphBlowUp D k) (fun i ↦ bicliqueBlowUp (ε i) hk) := by
  rw [isBicliquePartition_iff]; intro e
  simpa only [mem_bicliqueBlowUp_left, mem_bicliqueBlowUp_right] using
    (isBicliquePartition_iff D ε).mp hε
      ⟨e.tail.1, e.head.1, (digraphBlowUp_adj D k e.tail e.head).mp e.adj⟩
/-- The biclique digraph of `(fun i ↦ bicliqueBlowUp (ε i) hk)` equals `bicliqueDigraph ε`. -/
theorem bicliqueDigraph_bicliqueBlowUp_eq {V ι : Type*} {D : Digraph V}
    (ε : ι → Biclique D) {k : ℕ} (hk : 0 < k) :
    bicliqueDigraph (fun i ↦ bicliqueBlowUp (ε i) hk) = bicliqueDigraph ε := by
  ext i j; simp only [bicliqueDigraph_adj, mem_bicliqueBlowUp_right, mem_bicliqueBlowUp_left]
  exact ⟨fun ⟨u, h1, h2⟩ ↦ ⟨u.1, h1, h2⟩, fun ⟨u, h1, h2⟩ ↦ ⟨(u, ⟨0, hk⟩), h1, h2⟩⟩

/-- Canonical identity-on-vertices isomorphism between blown-up and base biclique digraphs. -/
def bicliqueDigraphBlowUpIso {V ι : Type*} {D : Digraph V}
    (ε : ι → Biclique D) {k : ℕ} (hk : 0 < k) :
    (bicliqueDigraph (fun i ↦ bicliqueBlowUp (ε i) hk)).Iso (bicliqueDigraph ε) where
  toFun := id; invFun := id; left_inv _ := rfl; right_inv _ := rfl
  map_rel_iff' := by simp [bicliqueDigraph_bicliqueBlowUp_eq ε hk]
/-- Definitional expansion of `bicliqueDigraphBlowUpIso` on vertices. -/
theorem bicliqueDigraphBlowUpIso_def {V ι : Type*} {D : Digraph V}
    (ε : ι → Biclique D) {k : ℕ} (hk : 0 < k) (i : ι) :
    bicliqueDigraphBlowUpIso ε hk i = i := by unfold bicliqueDigraphBlowUpIso; rfl
@[simp, grind =] theorem bicliqueDigraphBlowUpIso_apply {V ι : Type*} {D : Digraph V}
    (ε : ι → Biclique D) {k : ℕ} (hk : 0 < k) (i : ι) :
    bicliqueDigraphBlowUpIso ε hk i = i := by unfold bicliqueDigraphBlowUpIso; rfl

/-- Under `k`-blow-up (`0 < k`), `thetaWeights` scales linearly by `(k : ℝ)`. -/
theorem thetaWeights_bicliqueBlowUp {V ι : Type*} [Fintype V] {D : Digraph V}
    (ε : ι → Biclique D) {k : ℕ} (hk : 0 < k)
    (a : DigraphArc (bicliqueDigraph (fun i ↦ bicliqueBlowUp (ε i) hk))) :
    thetaWeights (fun i ↦ bicliqueBlowUp (ε i) hk) a =
      (k : ℝ) * thetaWeights ε (digraphIsoArcEquiv (bicliqueDigraphBlowUpIso ε hk) a) := by
  classical
  let η : ι → Biclique (digraphBlowUp D k) := fun i ↦ bicliqueBlowUp (ε i) hk
  have hinter : (η a.tail).right ∩ (η a.head).left =
      ((ε a.tail).right ∩ (ε a.head).left) ×ˢ (Finset.univ : Finset (Fin k)) := by
    ext ⟨u, b⟩; simp [η]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [thetaWeights_def, thetaWeights_def, show (η a.head).right.card = k * (ε a.head).right.card
    from card_bicliqueBlowUp_right (ε a.head) hk, Nat.cast_mul, hinter, Finset.sum_product]
  have hsum : (∑ u ∈ (ε a.tail).right ∩ (ε a.head).left,
      ∑ x : Fin k, ((digraphBlowUp D k).outDegree (u, x) : ℝ)⁻¹) =
      ∑ u ∈ (ε a.tail).right ∩ (ε a.head).left, (D.outDegree u : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun u _ ↦ by
      simp only [outDegree_digraphBlowUp, Nat.cast_mul, mul_inv, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hk_ne,
        one_mul]
  rw [hsum, mul_assoc]; simp

private theorem weightedTreeEnumerator_const_mul {α R : Type*} [Fintype α]
    [CommRing R] (G : Digraph α) (c : R) (w : DigraphArc G → R) (i : α) :
    weightedTreeEnumerator G (fun e ↦ c * w e) i =
      c ^ (Fintype.card α - 1) * weightedTreeEnumerator G w i := by
  classical
  have hout (x : α) : weightedOutDeg G (fun e ↦ c * w e) x = c * weightedOutDeg G w x := by
    rw [weightedOutDeg_def, weightedOutDeg_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by by_cases h : G.Adj x y <;> simp [h]
  have hsub : (digraphLaplacian G (fun e ↦ c * w e)).submatrix
      (fun x : {y : α // y ≠ i} ↦ x.1) (fun x : {y : α // y ≠ i} ↦ x.1) =
      c • (digraphLaplacian G w).submatrix
        (fun x : {y : α // y ≠ i} ↦ x.1) (fun x : {y : α // y ≠ i} ↦ x.1) := by
    ext x y; by_cases hxy : x.1 = y.1
    · rw [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.submatrix_apply, hxy,
        digraphLaplacian_apply_same, digraphLaplacian_apply_same, hout y.1, smul_eq_mul, mul_sub]
      by_cases hloop : G.Adj y.1 y.1 <;> simp [hloop]
    · rw [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.submatrix_apply,
        digraphLaplacian_apply_of_ne _ _ hxy, digraphLaplacian_apply_of_ne _ _ hxy, smul_eq_mul]
      by_cases hadj : G.Adj x.1 y.1 <;> simp [hadj]
  rw [← det_submatrix_digraphLaplacian_same G, ← det_submatrix_digraphLaplacian_same G, hsub,
    Matrix.det_smul, show Fintype.card {y : α // y ≠ i} = Fintype.card α - 1 by
      simp [Fintype.card_subtype_compl]]

private noncomputable def arcBiclique {V : Type*} {D : Digraph V} (e : DigraphArc D) :
    Biclique D where
  left := {e.tail}; right := {e.head}
  left_nonempty := Finset.singleton_nonempty e.tail
  right_nonempty := Finset.singleton_nonempty e.head
  adj_mem u hu v hv := by rw [Finset.mem_singleton] at hu hv; subst hu hv; exact e.adj

private theorem isBicliquePartition_arcBiclique {V : Type*} (D : Digraph V) :
    IsBicliquePartition D (arcBiclique (D := D)) := by
  rw [isBicliquePartition_iff]; intro e; refine ⟨e, by simp [arcBiclique], fun f hf ↦ ?_⟩
  simp only [arcBiclique, Finset.mem_singleton] at hf; ext <;> [exact hf.1.symm; exact hf.2.symm]

private theorem blowUp_theta_stationary_and_kemeny {V ι : Type*} [Fintype V] [Fintype ι]
    [Nonempty ι] (D : Digraph V) (hconn : D.IsStronglyConnected)
    (hd_out : ∀ u : V, 0 < D.outDegree u) {ε : ι → Biclique D} (hε : IsBicliquePartition D ε)
    {k : ℕ} (hk : 0 < k) :
    let η := fun j ↦ bicliqueBlowUp (ε j) hk
    let hη := isBicliquePartition_bicliqueBlowUp hε hk
    let hd_b := outDegree_digraphBlowUp_pos D hk hd_out
    let hc_b := isStronglyConnected_digraphBlowUp hconn hd_out k
    (∀ j : ι, stationaryDist (bicliqueDigraph η) (isStronglyConnected_bicliqueDigraph hc_b hη)
        (outDegree_bicliqueDigraph_pos hd_b hη) (thetaWeights_pos hd_b η) j =
      stationaryDist (bicliqueDigraph ε) (isStronglyConnected_bicliqueDigraph hconn hε)
        (outDegree_bicliqueDigraph_pos hd_out hε) (thetaWeights_pos hd_out ε) j) ∧
      kemenyConstant (bicliqueDigraph η) (isStronglyConnected_bicliqueDigraph hc_b hη)
        (outDegree_bicliqueDigraph_pos hd_b hη) (thetaWeights_pos hd_b η) =
      kemenyConstant (bicliqueDigraph ε) (isStronglyConnected_bicliqueDigraph hconn hε)
        (outDegree_bicliqueDigraph_pos hd_out hε) (thetaWeights_pos hd_out ε) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine ⟨fun j ↦ (stationaryDist_congr_iso (bicliqueDigraphBlowUpIso ε hk) _ _ _ _ _
      (fun b ↦ mul_pos hk_pos (thetaWeights_pos hd_out ε b))
      (thetaWeights_bicliqueBlowUp ε hk) j).trans
      (congrFun (stationaryDist_const_mul (bicliqueDigraph ε) _ _ _ hk_pos) j),
    (kemenyConstant_congr_iso (bicliqueDigraphBlowUpIso ε hk) _ _ _ _ _
      (fun b ↦ mul_pos hk_pos (thetaWeights_pos hd_out ε b))
      (thetaWeights_bicliqueBlowUp ε hk)).trans
      (kemenyConstant_const_mul (bicliqueDigraph ε) _ _ _ hk_pos)⟩

/-- Number of oriented spanning trees of `digraphBlowUp D k` rooted at `(i, a)`:
`(κ_{(i, a)}(D(k)) : ℝ) = k ^ (|V| * k - 2) * (∏ v, d_v^+(D) ^ (k - 1)) * κ_i(D)`. -/
theorem spanningTreeCount_digraphBlowUp {V : Type*} [Fintype V] (D : Digraph V) {k : ℕ}
    (hk : 0 < k) (hd_out : ∀ u : V, 0 < D.outDegree u) (i : V) (a : Fin k) :
    (spanningTreeCount (digraphBlowUp D k) (i, a) : ℝ) =
      (k : ℝ) ^ ((Fintype.card V * k : ℤ) - 2) *
        (∏ v : V, (D.outDegree v : ℝ) ^ (k - 1)) * (spanningTreeCount D i : ℝ) := by
  classical
  have _ : Nonempty V := ⟨i⟩
  have hε := isBicliquePartition_arcBiclique D
  let _ : Nonempty (DigraphArc D) := nonempty_biclique_index hd_out hε
  let η : DigraphArc D → Biclique (digraphBlowUp D k) := fun e ↦ bicliqueBlowUp (arcBiclique e) hk
  let n := Fintype.card V; let r := Fintype.card (DigraphArc D)
  have hn_pos : 1 ≤ n := Fintype.card_pos; have hr_pos : 1 ≤ r := Fintype.card_pos
  have hnk_pos : 1 ≤ n * k := Nat.mul_pos hn_pos hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hdi_ne : (D.outDegree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd_out i).ne'
  have hprod_Q : (∏ e : DigraphArc D, ((η e).right.card : ℝ)) =
      (k : ℝ) ^ r * ∏ e : DigraphArc D, ((arcBiclique e).right.card : ℝ) := by
    simp only [η, card_bicliqueBlowUp_right, Nat.cast_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, r]
  have hprod_deg : (∏ x ∈ Finset.univ.erase (i, a), ((digraphBlowUp D k).outDegree x : ℝ)) =
      (k : ℝ) ^ (n * k - 1) * (∏ v : V, (D.outDegree v : ℝ) ^ (k - 1)) *
        ∏ v ∈ Finset.univ.erase i, (D.outDegree v : ℝ) := by
    apply mul_left_cancel₀ (mul_ne_zero hk_ne hdi_ne)
    have hlhs := Finset.mul_prod_erase Finset.univ
      (fun x : V × Fin k ↦ ((digraphBlowUp D k).outDegree x : ℝ)) (Finset.mem_univ (i, a))
    rw [outDegree_digraphBlowUp, Nat.cast_mul] at hlhs
    have hfull : (∏ x : V × Fin k, ((digraphBlowUp D k).outDegree x : ℝ)) =
        (k : ℝ) ^ (n * k) * ∏ v : V, (D.outDegree v : ℝ) ^ k := by
      rw [Fintype.prod_prod_type]
      simp only [outDegree_digraphBlowUp, Nat.cast_mul, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_mul, mul_comm k (Fintype.card V)]
    have hpow_n : (k : ℝ) ^ (n * k) = (k : ℝ) * (k : ℝ) ^ (n * k - 1) := by
      conv_lhs => rw [show n * k = 1 + (n * k - 1) by omega]
      rw [pow_add, pow_one]
    have hpow_d : (∏ v : V, (D.outDegree v : ℝ) ^ k) =
        ((D.outDegree i : ℝ) * ∏ v ∈ Finset.univ.erase i, (D.outDegree v : ℝ)) *
          ∏ v : V, (D.outDegree v : ℝ) ^ (k - 1) := by
      rw [Finset.mul_prod_erase Finset.univ (fun v : V ↦ (D.outDegree v : ℝ)) (Finset.mem_univ i),
        ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun v _ ↦ ?_
      conv_lhs => rw [show k = 1 + (k - 1) by omega]
      rw [pow_add, pow_one]
    rw [hlhs, hfull, hpow_n, hpow_d]; ring
  have hsum_η : (∑ e ∈ Finset.univ.filter (fun e : DigraphArc D ↦ (i, a) ∈ (η e).right),
        weightedTreeEnumerator (bicliqueDigraph η) (thetaWeights η) e) =
      (k : ℝ) ^ (r - 1) *
        ∑ e ∈ Finset.univ.filter (fun e : DigraphArc D ↦ i ∈ (arcBiclique e).right),
          weightedTreeEnumerator (bicliqueDigraph (arcBiclique (D := D)))
            (thetaWeights (arcBiclique (D := D))) e := by
    rw [show Finset.univ.filter (fun e : DigraphArc D ↦ (i, a) ∈ (η e).right) =
        Finset.univ.filter (fun e : DigraphArc D ↦ i ∈ (arcBiclique e).right) by ext e; simp [η],
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦
      (weightedTreeEnumerator_congr_iso (bicliqueDigraphBlowUpIso arcBiclique hk)
        (thetaWeights_bicliqueBlowUp arcBiclique hk) e).trans
        (weightedTreeEnumerator_const_mul _ (k : ℝ) _ e)
  have hQ_ne : (∏ e : DigraphArc D, ((arcBiclique e).right.card : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun e _ ↦
      Nat.cast_ne_zero.mpr (arcBiclique e).right_nonempty.card_pos.ne'
  have hk_pow : (k : ℝ) ^ (n * k - 1) * (k : ℝ) ^ (r - 1) / (k : ℝ) ^ r =
      (k : ℝ) ^ ((n * k : ℤ) - 2) := by
    rw [← zpow_natCast (k : ℝ) (n * k - 1), ← zpow_natCast (k : ℝ) (r - 1),
      ← zpow_natCast (k : ℝ) r, ← zpow_add₀ hk_ne, ← zpow_sub₀ hk_ne]; congr 1; omega
  rw [thm3_3_part1 (digraphBlowUp D k) η (isBicliquePartition_bicliqueBlowUp hε hk)
      (outDegree_digraphBlowUp_pos D hk hd_out) (i, a), hprod_deg, hprod_Q, hsum_η,
    thm3_3_part1 D arcBiclique hε hd_out i, ← hk_pow]
  field_simp [pow_ne_zero r hk_ne, hQ_ne]

/-- Stationary distribution of `digraphBlowUp D k`: `π_{(i, a)}(D(k)) = k⁻¹ * π_i(D)`. -/
theorem stationaryDist_digraphBlowUp {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u : V, 0 < D.outDegree u)
    {k : ℕ} (hk : 0 < k) (i : V) (a : Fin k) :
    let _ : Nonempty (V × Fin k) := ⟨(i, a)⟩
    unitStationaryDist (digraphBlowUp D k) (isStronglyConnected_digraphBlowUp hconn hd_out k)
        (outDegree_digraphBlowUp_pos D hk hd_out) (i, a) =
      (k : ℝ)⁻¹ * unitStationaryDist D hconn hd_out i := by
  classical
  dsimp only; let _ : Nonempty (V × Fin k) := ⟨(i, a)⟩
  have hε := isBicliquePartition_arcBiclique D
  let _ : Nonempty (DigraphArc D) := nonempty_biclique_index hd_out hε
  have hstat_eq := (blowUp_theta_stationary_and_kemeny D hconn hd_out hε hk).1
  have h1 := thm4_1_stationaryDist_reduction D hconn hd_out arcBiclique hε i
  have h2 := thm4_1_stationaryDist_reduction (digraphBlowUp D k)
    (isStronglyConnected_digraphBlowUp hconn hd_out k) (outDegree_digraphBlowUp_pos D hk hd_out)
    (fun e ↦ bicliqueBlowUp (arcBiclique e) hk) (isBicliquePartition_bicliqueBlowUp hε hk) (i, a)
  dsimp only at h1 h2
  rw [h2, h1, show Finset.univ.filter (fun e : DigraphArc D ↦
      (i, a) ∈ (bicliqueBlowUp (arcBiclique e) hk).right) =
      Finset.univ.filter (fun e : DigraphArc D ↦ i ∈ (arcBiclique e).right) by ext; simp,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [hstat_eq e, card_bicliqueBlowUp_right (arcBiclique e) hk, Nat.cast_mul, mul_inv, mul_assoc]
/-- On `[Nontrivial V]`, stationary distribution of `digraphBlowUp D k` equals `k⁻¹ * π_i(D)`. -/
theorem stationaryDist_digraphBlowUp_of_nontrivial {V : Type*} [Fintype V] [Nontrivial V]
    (D : Digraph V) (hconn : D.IsStronglyConnected) {k : ℕ} (hk : 0 < k) (i : V) (a : Fin k) :
    let hd_out := outDegree_pos_of_isStronglyConnected hconn
    let _ : Nonempty (V × Fin k) := ⟨(i, a)⟩
    unitStationaryDist (digraphBlowUp D k) (isStronglyConnected_digraphBlowUp hconn hd_out k)
        (outDegree_digraphBlowUp_pos D hk hd_out) (i, a) =
      (k : ℝ)⁻¹ * unitStationaryDist D hconn hd_out i :=
  stationaryDist_digraphBlowUp D hconn (outDegree_pos_of_isStronglyConnected hconn) hk i a

/-- Kemeny's constant of `digraphBlowUp D k`: `K(D(k)) = K(D) + |V| * (k - 1)`. -/
theorem kemenyConstant_digraphBlowUp {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u : V, 0 < D.outDegree u)
    {k : ℕ} (hk : 0 < k) :
    let _ : Nonempty (V × Fin k) := ⟨(Classical.arbitrary V, ⟨0, hk⟩)⟩
    unitKemenyConstant (digraphBlowUp D k) (isStronglyConnected_digraphBlowUp hconn hd_out k)
        (outDegree_digraphBlowUp_pos D hk hd_out) =
      unitKemenyConstant D hconn hd_out + (Fintype.card V : ℝ) * ((k : ℝ) - 1) := by
  dsimp only; let _ : Nonempty (V × Fin k) := ⟨(Classical.arbitrary V, ⟨0, hk⟩)⟩
  have hε := isBicliquePartition_arcBiclique D
  let _ : Nonempty (DigraphArc D) := nonempty_biclique_index hd_out hε
  have hkem_eq := (blowUp_theta_stationary_and_kemeny D hconn hd_out hε hk).2
  have h1 := thm4_1_kemenyConstant_reduction D hconn hd_out arcBiclique hε
  have h2 := thm4_1_kemenyConstant_reduction (digraphBlowUp D k)
    (isStronglyConnected_digraphBlowUp hconn hd_out k) (outDegree_digraphBlowUp_pos D hk hd_out)
    (fun e ↦ bicliqueBlowUp (arcBiclique e) hk) (isBicliquePartition_bicliqueBlowUp hε hk)
  dsimp only at h1 h2
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, hkem_eq] at h2; linarith
/-- On `[Nontrivial V]`, Kemeny's constant of `digraphBlowUp D k` is `K(D) + |V| * (k - 1)`. -/
theorem kemenyConstant_digraphBlowUp_of_nontrivial {V : Type*} [Fintype V] [Nontrivial V]
    (D : Digraph V) (hconn : D.IsStronglyConnected) {k : ℕ} (hk : 0 < k) :
    let hd_out := outDegree_pos_of_isStronglyConnected hconn
    let _ : Nonempty (V × Fin k) := ⟨(Classical.arbitrary V, ⟨0, hk⟩)⟩
    unitKemenyConstant (digraphBlowUp D k) (isStronglyConnected_digraphBlowUp hconn hd_out k)
        (outDegree_digraphBlowUp_pos D hk hd_out) =
      unitKemenyConstant D hconn hd_out + (Fintype.card V : ℝ) * ((k : ℝ) - 1) :=
  kemenyConstant_digraphBlowUp D hconn (outDegree_pos_of_isStronglyConnected hconn) hk

end DigraphBlowUp

/-! ### 4. Line Digraphs and Iterated Line Digraphs -/

section LineAndIteratedLine

/-- Positive outdegree everywhere on a finite strongly connected digraph implies positive
indegree. -/
theorem inDegree_pos_of_stronglyConnected_outDegree_pos {V : Type*} [Fintype V] {D : Digraph V}
    (hconn : D.IsStronglyConnected) (hd_out : ∀ u : V, 0 < D.outDegree u) (u : V) :
    0 < D.inDegree u := by
  by_cases hex : ∃ v : V, v ≠ u
  · obtain ⟨v, hvu⟩ := hex; rw [Digraph.inDegree_pos_iff]
    rcases Relation.ReflTransGen.cases_tail (hconn.reflTransGen v u) with rfl | ⟨w, _, hwu⟩
    · exact absurd rfl hvu
    · exact ⟨w, hwu⟩
  · push Not at hex; obtain ⟨w, huw⟩ := Digraph.outDegree_pos_iff.mp (hd_out u)
    exact Digraph.inDegree_pos_iff.mpr ⟨u, hex w ▸ huw⟩
/-- Nonemptiness of `DigraphArc D` when `V` is nonempty and all outdegrees are positive. -/
theorem nonempty_digraphArc {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V}
    (hd_out : ∀ u : V, 0 < D.outDegree u) : Nonempty (DigraphArc D) := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨v₀, huv⟩ := Digraph.outDegree_pos_iff.mp (hd_out u₀); exact ⟨⟨u₀, v₀, huv⟩⟩

private theorem reflTransGen_lineDigraph_of_path {V : Type*} {D : Digraph V}
    {x : V} {f : DigraphArc D} (hp : Relation.ReflTransGen D.Adj x f.tail) :
    ∀ e : DigraphArc D, e.head = x → Relation.ReflTransGen (lineDigraph D).Adj e f := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun e hx ↦ .single ((lineDigraph_adj D e f).mpr hx)
  | @head a b hab _ ih =>
    exact fun e ha ↦ .head ((lineDigraph_adj D e ⟨a, b, hab⟩).mpr ha) (ih ⟨a, b, hab⟩ rfl)
/-- Strong connectivity of `lineDigraph D` when `D` is strongly connected. -/
theorem isStronglyConnected_lineDigraph {V : Type*} {D : Digraph V}
    (hconn : D.IsStronglyConnected) : (lineDigraph D).IsStronglyConnected :=
  Digraph.isStronglyConnected_iff_forall_reflTransGen.mpr
    fun e f ↦ reflTransGen_lineDigraph_of_path (hconn.reflTransGen e.head f.tail) e rfl
/-- Positive outdegrees in `lineDigraph D` when `D` has positive outdegrees everywhere. -/
theorem outDegree_lineDigraph_pos {V : Type*} [Fintype V] (D : Digraph V)
    (hd_out : ∀ u : V, 0 < D.outDegree u) (e : DigraphArc D) :
    0 < (lineDigraph D).outDegree e := by rw [outDegree_lineDigraph]; exact hd_out e.head

private theorem lineBiclique_stationary_and_kemeny {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u : V, 0 < D.outDegree u) :
    let _ : Nonempty (DigraphArc D) := nonempty_digraphArc hd_out
    let hd := fun u ↦ Nat.mul_pos (hd_out u)
      (inDegree_pos_of_stronglyConnected_outDegree_pos hconn hd_out u)
    let ε := lineBicliquePartition D; let hε := isBicliquePartition_lineBicliquePartition D
    let hLo := outDegree_lineDigraph_pos D hd_out; let _ := nonempty_biclique_index hLo hε
    let hΘc := isStronglyConnected_bicliqueDigraph (isStronglyConnected_lineDigraph hconn) hε
    let hΘo := outDegree_bicliqueDigraph_pos hLo hε; let hΘw := thetaWeights_pos hLo ε
    let φ := lineBicliqueDigraphIso D hd
    (∀ u : V, stationaryDist (bicliqueDigraph ε) hΘc hΘo hΘw (φ.symm u) =
      unitStationaryDist D hconn hd_out u) ∧
      kemenyConstant (bicliqueDigraph ε) hΘc hΘo hΘw = unitKemenyConstant D hconn hd_out := by
  dsimp only; let _ : Nonempty (DigraphArc D) := nonempty_digraphArc hd_out
  have hd (u : V) : 0 < D.outDegree u * D.inDegree u :=
    Nat.mul_pos (hd_out u) (inDegree_pos_of_stronglyConnected_outDegree_pos hconn hd_out u)
  let _ := nonempty_biclique_index (outDegree_lineDigraph_pos D hd_out)
    (isBicliquePartition_lineBicliquePartition D)
  let φ := lineBicliqueDigraphIso D hd
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [unitStationaryDist_def]
    simpa only [φ.apply_symm_apply u] using stationaryDist_congr_iso φ _ _ _ hconn hd_out
      (fun _ ↦ zero_lt_one) (thetaWeights_lineBicliquePartition_eq D hd) (φ.symm u)
  · rw [unitKemenyConstant_def]
    exact kemenyConstant_congr_iso φ _ _ _ hconn hd_out (fun _ ↦ zero_lt_one)
      (thetaWeights_lineBicliquePartition_eq D hd)

/-- Stationary distribution of `lineDigraph D`: `π_e(ℒ(D)) = d_i^+(D)⁻¹ * π_i(D)` for
`e = (i, j)`. -/
theorem stationaryDist_lineDigraph {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u : V, 0 < D.outDegree u)
    (e : DigraphArc D) :
    let _ : Nonempty (DigraphArc D) := nonempty_digraphArc hd_out
    unitStationaryDist (lineDigraph D) (isStronglyConnected_lineDigraph hconn)
        (outDegree_lineDigraph_pos D hd_out) e =
      (D.outDegree e.tail : ℝ)⁻¹ * unitStationaryDist D hconn hd_out e.tail := by
  classical
  dsimp only; let _ : Nonempty (DigraphArc D) := nonempty_digraphArc hd_out
  have hd (u : V) : 0 < D.outDegree u * D.inDegree u :=
    Nat.mul_pos (hd_out u) (inDegree_pos_of_stronglyConnected_outDegree_pos hconn hd_out u)
  let ε := lineBicliquePartition D; have hε := isBicliquePartition_lineBicliquePartition D
  let _ := nonempty_biclique_index (outDegree_lineDigraph_pos D hd_out) hε
  let i₀ := (lineBicliqueDigraphIso D hd).symm e.tail
  have hi₀ : i₀.1 = e.tail := lineBicliqueDigraphIso_symm_apply D hd e.tail
  have h1 := thm4_1_stationaryDist_reduction (lineDigraph D)
    (isStronglyConnected_lineDigraph hconn) (outDegree_lineDigraph_pos D hd_out) ε hε e
  dsimp only at h1
  have hfilt : Finset.univ.filter (fun i ↦ e ∈ (ε i).right) = {i₀} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ε,
      lineBicliquePartition_apply, mem_lineBiclique_right]
    exact ⟨fun hi ↦ Subtype.ext (hi.symm.trans hi₀.symm), fun hi ↦ by subst hi; exact hi₀.symm⟩
  have hstat := (lineBiclique_stationary_and_kemeny D hconn hd_out).1 e.tail
  rw [h1, hfilt, Finset.sum_singleton, hstat]; simp [ε, i₀, hi₀]
/-- On `[Nontrivial V]`, strong connectivity alone gives `π_e(ℒ(D)) = d_i^+(D)⁻¹ * π_i(D)`. -/
theorem stationaryDist_lineDigraph_of_nontrivial {V : Type*} [Fintype V] [Nontrivial V]
    (D : Digraph V) (hconn : D.IsStronglyConnected) (e : DigraphArc D) :
    let hd_out := outDegree_pos_of_isStronglyConnected hconn
    let _ : Nonempty (DigraphArc D) := nonempty_digraphArc hd_out
    unitStationaryDist (lineDigraph D) (isStronglyConnected_lineDigraph hconn)
        (outDegree_lineDigraph_pos D hd_out) e =
      (D.outDegree e.tail : ℝ)⁻¹ * unitStationaryDist D hconn hd_out e.tail :=
  stationaryDist_lineDigraph D hconn (outDegree_pos_of_isStronglyConnected hconn) e

/-- Kemeny's constant of `lineDigraph D`: `K(ℒ(D)) = K(D) + |E(D)| - |V(D)|`. -/
theorem kemenyConstant_lineDigraph {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u : V, 0 < D.outDegree u) :
    let _ : Nonempty (DigraphArc D) := nonempty_digraphArc hd_out
    unitKemenyConstant (lineDigraph D) (isStronglyConnected_lineDigraph hconn)
        (outDegree_lineDigraph_pos D hd_out) =
      unitKemenyConstant D hconn hd_out + (D.arcCount : ℝ) - (Fintype.card V : ℝ) := by
  dsimp only; let _ : Nonempty (DigraphArc D) := nonempty_digraphArc hd_out
  have hd (u : V) : 0 < D.outDegree u * D.inDegree u :=
    Nat.mul_pos (hd_out u) (inDegree_pos_of_stronglyConnected_outDegree_pos hconn hd_out u)
  have h1 := thm4_1_kemenyConstant_reduction (lineDigraph D)
    (isStronglyConnected_lineDigraph hconn) (outDegree_lineDigraph_pos D hd_out)
    (lineBicliquePartition D) (isBicliquePartition_lineBicliquePartition D)
  dsimp only at h1
  rw [h1, (lineBiclique_stationary_and_kemeny D hconn hd_out).2, card_digraphArc_eq_arcCount D,
    Fintype.card_congr (lineBicliqueDigraphIso D hd).toEquiv]
/-- On `[Nontrivial V]`, strong connectivity alone gives `K(ℒ(D)) = K(D) + |E(D)| - |V(D)|`. -/
theorem kemenyConstant_lineDigraph_of_nontrivial {V : Type*} [Fintype V] [Nontrivial V]
    (D : Digraph V) (hconn : D.IsStronglyConnected) :
    let hd_out := outDegree_pos_of_isStronglyConnected hconn
    let _ : Nonempty (DigraphArc D) := nonempty_digraphArc hd_out
    unitKemenyConstant (lineDigraph D) (isStronglyConnected_lineDigraph hconn)
        (outDegree_lineDigraph_pos D hd_out) =
      unitKemenyConstant D hconn hd_out + (D.arcCount : ℝ) - (Fintype.card V : ℝ) :=
  kemenyConstant_lineDigraph D hconn (outDegree_pos_of_isStronglyConnected hconn)

/-- Strong connectivity of all iterated line digraphs `iteratedLineDigraph D s`. -/
theorem isStronglyConnected_iteratedLineDigraph {V : Type u} {D : Digraph V}
    (hconn : D.IsStronglyConnected) : ∀ s : ℕ, (iteratedLineDigraph D s).IsStronglyConnected
  | 0 => hconn
  | s + 1 => isStronglyConnected_lineDigraph (isStronglyConnected_iteratedLineDigraph hconn s)
/-- Positive outdegrees at all vertices of `iteratedLineDigraph D s`. -/
theorem outDegree_pos_iteratedLineDigraph {V : Type u} [Fintype V] (D : Digraph V)
    (hd_out : ∀ u : V, 0 < D.outDegree u) :
    ∀ (s : ℕ) (x : iteratedLineVertex D s), 0 < (iteratedLineDigraph D s).outDegree x
  | 0, u => hd_out u
  | s + 1, e =>
    outDegree_lineDigraph_pos (iteratedLineDigraph D s)
      (outDegree_pos_iteratedLineDigraph D hd_out s) e
/-- Nonemptiness of `iteratedLineVertex D s` when `V` is nonempty and outdegrees are positive. -/
theorem nonempty_iteratedLineVertex {V : Type u} [Fintype V] [Nonempty V] {D : Digraph V}
    (hd_out : ∀ u : V, 0 < D.outDegree u) : ∀ s : ℕ, Nonempty (iteratedLineVertex D s)
  | 0 => inferInstanceAs (Nonempty V)
  | s + 1 =>
    let _ := nonempty_iteratedLineVertex hd_out s
    nonempty_digraphArc (outDegree_pos_iteratedLineDigraph D hd_out s)

/-- Kemeny's constant of the `s`-th iterated line digraph:
`K(ℒ^s(D)) = K(D) + |V(ℒ^s(D))| - |V(D)|`. -/
theorem kemenyConstant_iteratedLineDigraph {V : Type u} [Fintype V] [Nonempty V]
    (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u : V, 0 < D.outDegree u)
    (s : ℕ) :
    let _ : Nonempty (iteratedLineVertex D s) := nonempty_iteratedLineVertex hd_out s
    unitKemenyConstant (iteratedLineDigraph D s)
        (isStronglyConnected_iteratedLineDigraph hconn s)
        (outDegree_pos_iteratedLineDigraph D hd_out s) =
      unitKemenyConstant D hconn hd_out +
        (Fintype.card (iteratedLineVertex D s) : ℝ) - (Fintype.card V : ℝ) := by
  induction s with
  | zero =>
    dsimp only; change unitKemenyConstant D hconn hd_out =
      unitKemenyConstant D hconn hd_out + (Fintype.card V : ℝ) - (Fintype.card V : ℝ); ring
  | succ s ih =>
    dsimp only at ih ⊢
    let _ : Nonempty (iteratedLineVertex D s) := nonempty_iteratedLineVertex hd_out s
    let _ : Nonempty (DigraphArc (iteratedLineDigraph D s)) :=
      nonempty_digraphArc (outDegree_pos_iteratedLineDigraph D hd_out s)
    have hstep := kemenyConstant_lineDigraph (iteratedLineDigraph D s)
      (isStronglyConnected_iteratedLineDigraph hconn s)
      (outDegree_pos_iteratedLineDigraph D hd_out s)
    dsimp only at hstep
    have hcard : ((iteratedLineDigraph D s).arcCount : ℝ) =
        (Fintype.card (iteratedLineVertex D (s + 1)) : ℝ) :=
      congrArg Nat.cast (card_digraphArc_eq_arcCount (iteratedLineDigraph D s)).symm
    change unitKemenyConstant (lineDigraph (iteratedLineDigraph D s))
        (isStronglyConnected_lineDigraph (isStronglyConnected_iteratedLineDigraph hconn s))
        (outDegree_lineDigraph_pos (iteratedLineDigraph D s)
          (outDegree_pos_iteratedLineDigraph D hd_out s)) = _
    rw [hstep, hcard]; linarith [ih]
/-- On `[Nontrivial V]`, strong connectivity gives `K(ℒ^s(D)) = K(D) + |V(ℒ^s(D))| - |V(D)|`. -/
theorem kemenyConstant_iteratedLineDigraph_of_nontrivial {V : Type u} [Fintype V] [Nontrivial V]
    (D : Digraph V) (hconn : D.IsStronglyConnected) (s : ℕ) :
    let hd_out := outDegree_pos_of_isStronglyConnected hconn
    let _ : Nonempty (iteratedLineVertex D s) := nonempty_iteratedLineVertex hd_out s
    unitKemenyConstant (iteratedLineDigraph D s)
        (isStronglyConnected_iteratedLineDigraph hconn s)
        (outDegree_pos_iteratedLineDigraph D hd_out s) =
      unitKemenyConstant D hconn hd_out +
        (Fintype.card (iteratedLineVertex D s) : ℝ) - (Fintype.card V : ℝ) :=
  kemenyConstant_iteratedLineDigraph D hconn (outDegree_pos_of_isStronglyConnected hconn) s

end LineAndIteratedLine

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Directed `2`-cycle `0 ↔ 1` on `Fin 2`. -/
def directedCycle2 : Digraph (Fin 2) where Adj u v := u ≠ v
/-- Definitional expansion of `directedCycle2`. -/
theorem directedCycle2_def : directedCycle2 = ⟨fun u v ↦ u ≠ v⟩ := by unfold directedCycle2; rfl
@[simp, grind =] theorem directedCycle2_adj (u v : Fin 2) : directedCycle2.Adj u v ↔ u ≠ v := by
  unfold directedCycle2; rfl

/-- Decidable adjacency on `directedCycle2`. -/
local instance instDecidableRelDirectedCycle2 : DecidableRel directedCycle2.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v) (directedCycle2_adj u v).symm

/-- Strong connectivity of `directedCycle2`. -/
theorem isStronglyConnected_directedCycle2 : directedCycle2.IsStronglyConnected :=
  Digraph.isStronglyConnected_iff_forall_reflTransGen.mpr fun u v ↦
    if huv : u = v then huv ▸ .refl else .single huv

@[simp] theorem outDegree_directedCycle2 (u : Fin 2) : directedCycle2.outDegree u = 1 := by
  rw [Digraph.outDegree_eq_card_filter]; fin_cases u <;> decide

private theorem directedCycle2_invariants (u : Fin 2) :
    spanningTreeCount directedCycle2 u = 1 ∧
      unitStationaryDist directedCycle2 isStronglyConnected_directedCycle2
        (outDegree_pos_of_isStronglyConnected isStronglyConnected_directedCycle2) u = 1 / 2 ∧
      unitKemenyConstant directedCycle2 isStronglyConnected_directedCycle2
        (outDegree_pos_of_isStronglyConnected isStronglyConnected_directedCycle2) = 1 / 2 := by
  have h0_det := det_submatrix_digraphLaplacian_succAbove directedCycle2 (fun _ ↦ (1 : ℤ)) 0 0
  rw [Matrix.det_fin_one, Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one,
    digraphLaplacian_apply_same, weightedOutDeg_one, outDegree_directedCycle2,
    edgeWeightMatrix_apply_not_adj _ _ (by simp), weightedTreeEnumerator_one] at h0_det
  have hbal : directedCycle2.IsBalanced := fun v ↦ by
    rw [Digraph.inDegree_eq_card_filter, outDegree_directedCycle2]; fin_cases v <;> decide
  have htree : spanningTreeCount directedCycle2 u = 1 :=
    (spanningTreeCount_eq_of_isBalanced hbal u 0).trans
      (Int.ofNat.inj (by simpa using h0_det.symm))
  have hstat : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) =
      unitStationaryDist directedCycle2 isStronglyConnected_directedCycle2
        (outDegree_pos_of_isStronglyConnected isStronglyConnected_directedCycle2) := by
    refine eq_unitStationaryDist_of_stationary _ _ _ (fun _ ↦ by norm_num)
      (by rw [Fin.sum_univ_two]; norm_num) ?_
    ext v; rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    fin_cases v <;> simp [unitTransitionMatrix_apply_not_adj, unitTransitionMatrix_apply_adj]
  let P_C : Matrix (Fin 2) (Fin 2) ℂ := (unitTransitionMatrix directedCycle2).map Complex.ofReal
  have hchar : ((transitionMatrix directedCycle2 (fun _ ↦ 1)).map Complex.ofReal).charpoly =
      ∏ i : Fin 2, (Polynomial.X - Polynomial.C (![1, -1] i)) := by
    rw [← unitTransitionMatrix_def]; change P_C.charpoly = _
    rw [Matrix.charpoly, Matrix.det_fin_two, Fin.prod_univ_two, Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne P_C 0 1 (by decide),
      Matrix.charmatrix_apply_ne P_C 1 0 (by decide)]
    have h00 : P_C 0 0 = 0 := by simp [P_C]
    have h01 : P_C 0 1 = 1 := by simp [P_C]
    have h10 : P_C 1 0 = 1 := by simp [P_C]
    have h11 : P_C 1 1 = 0 := by simp [P_C]
    simp only [h00, h01, h10, h11, map_zero, map_one, map_neg, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hlem := (lemma2_4_kemenyConstant_eigenvalues directedCycle2
    isStronglyConnected_directedCycle2
    (outDegree_pos_of_isStronglyConnected isStronglyConnected_directedCycle2)
    (fun _ ↦ (zero_lt_one : (0 : ℝ) < 1)) ![1, -1] rfl hchar).2
  rw [Fin.sum_univ_one] at hlem
  exact ⟨htree, (congrFun hstat u).symm,
    by rw [unitKemenyConstant_def]; exact Complex.ofReal_injective (by rw [hlem]; norm_num)⟩

/-- Complete bidirected bipartite graph `K_{2,2}` on `Fin 4` with parts `{0, 1}` and `{2, 3}`. -/
def bidirectedK22 : Digraph (Fin 4) where Adj u v := (u.val < 2) ≠ (v.val < 2)
/-- Definitional expansion of `bidirectedK22`. -/
theorem bidirectedK22_def : bidirectedK22 = ⟨fun u v ↦ (u.val < 2) ≠ (v.val < 2)⟩ := by
  unfold bidirectedK22; rfl
@[simp, grind =] theorem bidirectedK22_adj (u v : Fin 4) :
    bidirectedK22.Adj u v ↔ ((u.val < 2) ≠ (v.val < 2)) := by unfold bidirectedK22; rfl

/-- Decidable adjacency on `bidirectedK22`. -/
local instance instDecidableRelBidirectedK22 : DecidableRel bidirectedK22.Adj :=
  fun u v ↦ decidable_of_iff ((u.val < 2) ≠ (v.val < 2)) (bidirectedK22_adj u v).symm

/-- `bidirectedK22` is loopless, symmetric, `2`-regular, and strongly connected Eulerian. -/
theorem isEulerianDigraph_bidirectedK22 :
    bidirectedK22.IsLoopless ∧ bidirectedK22.IsSymmetric ∧
      (∀ u : Fin 4, bidirectedK22.outDegree u = 2 ∧ bidirectedK22.inDegree u = 2) ∧
      bidirectedK22.arcCount = 8 ∧ IsEulerianDigraph bidirectedK22 := by
  have hdeg (u : Fin 4) : bidirectedK22.outDegree u = 2 ∧ bidirectedK22.inDegree u = 2 := by
    rw [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]; fin_cases u <;> decide
  have hconn : bidirectedK22.IsStronglyConnected :=
    Digraph.isStronglyConnected_iff_forall_reflTransGen.mpr fun u v ↦ by
      by_cases h : (u.val < 2) ≠ (v.val < 2)
      · exact Relation.ReflTransGen.single h
      · by_cases hu : u.val < 2
        · have hv : v.val < 2 := of_not_not (not_ne_iff.mp h ▸ Decidable.not_not.mpr hu)
          exact (Relation.ReflTransGen.single (b := 2) (by simp [hu])).tail (by simp [hv])
        · have hv : ¬ v.val < 2 := not_ne_iff.mp h ▸ hu
          exact (Relation.ReflTransGen.single (b := 0) (by simp [hu])).tail (by simp [hv])
  exact ⟨fun u h ↦ (bidirectedK22_adj u u).mp h rfl, fun _ _ h ↦ Ne.symm h, hdeg,
    by rw [Digraph.arcCount_eq_card_filter]; decide,
    isEulerianDigraph_of_nontrivial hconn fun u ↦ (hdeg u).2.trans (hdeg u).1.symm⟩

/-- Genuine rank-reducing biclique partition `r = 2 < n = 4` of `bidirectedK22`. -/
def k22BicliquePartition : Fin 2 → Biclique bidirectedK22
  | 0 => ⟨{0, 1}, {2, 3}, ⟨0, by decide⟩, ⟨2, by decide⟩,
      fun u hu v hv ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  | 1 => ⟨{2, 3}, {0, 1}, ⟨2, by decide⟩, ⟨0, by decide⟩,
      fun u hu v hv ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩

/-- `k22BicliquePartition` partitions all `8` arcs of `bidirectedK22` into `2` bicliques. -/
theorem isBicliquePartition_k22BicliquePartition :
    IsBicliquePartition bidirectedK22 k22BicliquePartition := by
  rw [isBicliquePartition_iff]; rintro ⟨u, v, huv⟩; dsimp only; revert huv
  fin_cases u <;> fin_cases v <;> simp only [ExistsUnique] <;> decide

private def k22BicliqueIso : (bicliqueDigraph k22BicliquePartition).Iso directedCycle2 where
  toFun := id; invFun := id; left_inv _ := rfl; right_inv _ := rfl
  map_rel_iff' {i j} := by
    rw [bicliqueDigraph_adj, directedCycle2_adj]; fin_cases i <;> fin_cases j <;> decide

@[simp] private theorem k22BicliqueIso_apply (i : Fin 2) : k22BicliqueIso i = i := by
  unfold k22BicliqueIso; rfl

private theorem thetaWeights_k22_eq (a : DigraphArc (bicliqueDigraph k22BicliquePartition)) :
    thetaWeights k22BicliquePartition a = 2 := by
  have hd := fun u ↦ (isEulerianDigraph_bidirectedK22.2.2.1 u).1; rcases a with ⟨i, j, hij⟩
  have hij' : i ≠ j := by simpa using k22BicliqueIso.map_rel_iff.mpr hij
  rw [thetaWeights_def]; fin_cases i <;> fin_cases j
  · exact absurd rfl hij'
  · change ↑(k22BicliquePartition 1).right.card *
      ∑ u ∈ (k22BicliquePartition 0).right ∩ (k22BicliquePartition 1).left,
        (bidirectedK22.outDegree u : ℝ)⁻¹ = 2
    rw [show (k22BicliquePartition 1).right.card = 2 by decide,
      show (k22BicliquePartition 0).right ∩ (k22BicliquePartition 1).left = {2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton, hd 2, hd 3]; norm_num
  · change ↑(k22BicliquePartition 0).right.card *
      ∑ u ∈ (k22BicliquePartition 1).right ∩ (k22BicliquePartition 0).left,
        (bidirectedK22.outDegree u : ℝ)⁻¹ = 2
    rw [show (k22BicliquePartition 0).right.card = 2 by decide,
      show (k22BicliquePartition 1).right ∩ (k22BicliquePartition 0).left = {0, 1} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton, hd 0, hd 1]; norm_num
  · exact absurd rfl hij'

/-- Complete joint non-vacuity verification on `bidirectedK22` (`n = 4`, `r = 2 < 4`) and
`digraphBlowUp directedCycle2 2`. -/
theorem nonVacuity_bidirectedK22_summary (u : Fin 4) (e : DigraphArc bidirectedK22)
    (x a : Fin 2) :
    let hE := isEulerianDigraph_bidirectedK22.2.2.2.2
    let hc := hE.isStronglyConnected; let hd := hE.outDegree_pos
    let _ : Nonempty (DigraphArc bidirectedK22) := nonempty_digraphArc hd
    let _ : Nonempty (iteratedLineVertex bidirectedK22 1) := nonempty_iteratedLineVertex hd 1
    let hLc := isStronglyConnected_lineDigraph hc
    let hLo := outDegree_lineDigraph_pos bidirectedK22 hd
    let hc2 := isStronglyConnected_directedCycle2
    let hd2 := outDegree_pos_of_isStronglyConnected hc2
    let hbc := isStronglyConnected_digraphBlowUp hc2 hd2 2
    let hbo := outDegree_digraphBlowUp_pos directedCycle2 (by decide) hd2
    spanningTreeCount bidirectedK22 u = 4 ∧ eulerianCircuitCount bidirectedK22 = 4 ∧
      spanningTreeCount (lineDigraph bidirectedK22) e = 32 ∧
      unitStationaryDist bidirectedK22 hc hd u = 1 / 4 ∧
      unitKemenyConstant bidirectedK22 hc hd = 5 / 2 ∧
      unitStationaryDist (lineDigraph bidirectedK22) hLc hLo e = 1 / 8 ∧
      unitKemenyConstant (lineDigraph bidirectedK22) hLc hLo = 13 / 2 ∧
      unitKemenyConstant (iteratedLineDigraph bidirectedK22 1)
        (isStronglyConnected_iteratedLineDigraph hc 1)
        (outDegree_pos_iteratedLineDigraph bidirectedK22 hd 1) = 13 / 2 ∧
      spanningTreeCount (digraphBlowUp directedCycle2 2) (x, a) = 4 ∧
      unitStationaryDist (digraphBlowUp directedCycle2 2) hbc hbo (x, a) = 1 / 4 ∧
      unitKemenyConstant (digraphBlowUp directedCycle2 2) hbc hbo = 5 / 2 := by
  dsimp only
  have hp := isEulerianDigraph_bidirectedK22
  have hdeg := hp.2.2.1; have harc := hp.2.2.2.1; have hE := hp.2.2.2.2
  have hconn := hE.isStronglyConnected; have hd_out := hE.outDegree_pos
  have hε := isBicliquePartition_k22BicliquePartition
  have hc2 := isStronglyConnected_directedCycle2
  have hd2 := outDegree_pos_of_isStronglyConnected hc2
  have hw_eq : ∀ b, thetaWeights k22BicliquePartition b = (2 : ℝ) * 1 :=
    fun b ↦ by rw [thetaWeights_k22_eq b]; ring
  have htree_Θ : ∀ i : Fin 2, weightedTreeEnumerator (bicliqueDigraph k22BicliquePartition)
      (thetaWeights k22BicliquePartition) i = 2 := fun i ↦ by
    have hiso := weightedTreeEnumerator_congr_iso k22BicliqueIso (w₂ := fun _ ↦ 2 * 1) hw_eq i
    simp only [k22BicliqueIso_apply] at hiso
    rw [hiso, weightedTreeEnumerator_const_mul directedCycle2 (2 : ℝ) (fun _ ↦ 1) i,
      weightedTreeEnumerator_one, (directedCycle2_invariants i).1]; simp
  have hcard_Q : ∀ i : Fin 2, (k22BicliquePartition i).right.card = 2 :=
    fun i ↦ by fin_cases i <;> decide
  have htree_u : spanningTreeCount bidirectedK22 u = 4 := by
    have h := thm3_3_part1 bidirectedK22 k22BicliquePartition hε hd_out u
    have hpd : (∏ v ∈ Finset.univ.erase u, (bidirectedK22.outDegree v : ℝ)) = 8 := by
      simp_rw [fun v ↦ (hdeg v).1, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      norm_num
    have hpq : (∏ i : Fin 2, ((k22BicliquePartition i).right.card : ℝ)) = 4 := by
      rw [Fin.prod_univ_two, hcard_Q 0, hcard_Q 1]; norm_num
    have hfc : (Finset.univ.filter fun i : Fin 2 ↦ u ∈ (k22BicliquePartition i).right).card = 1 :=
      by fin_cases u <;> decide
    simp_rw [hpd, hpq, htree_Θ, Finset.sum_const, hfc] at h
    exact_mod_cast (by norm_num at h; exact h : (spanningTreeCount bidirectedK22 u : ℝ) = (4 : ℕ))
  have heul : eulerianCircuitCount bidirectedK22 = 4 := by
    rw [lemma2_2_best_theorem bidirectedK22 hE u, htree_u]; simp_rw [fun v ↦ (hdeg v).1]; simp
  have hknuth : spanningTreeCount (lineDigraph bidirectedK22) e = 32 := by
    have h := knuth_lineDigraph_spanningTreeCount_balanced bidirectedK22
      (fun v ↦ by rw [(hdeg v).1, (hdeg v).2]; decide) hE.isBalanced e u
    rw [htree_u, (hdeg e.head).1] at h; simp_rw [fun v ↦ (hdeg v).1] at h
    exact_mod_cast (by norm_num at h; exact h :
      (spanningTreeCount (lineDigraph bidirectedK22) e : ℝ) = (32 : ℕ))
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hstat_Θ : ∀ i : Fin 2, stationaryDist (bicliqueDigraph k22BicliquePartition)
      (isStronglyConnected_bicliqueDigraph hconn hε) (outDegree_bicliqueDigraph_pos hd_out hε)
      (thetaWeights_pos hd_out k22BicliquePartition) i = 1 / 2 := fun i ↦ by
    rw [stationaryDist_congr_iso k22BicliqueIso _ _ _ hc2 hd2
      (fun _ ↦ mul_pos h2_pos zero_lt_one) hw_eq i, k22BicliqueIso_apply,
      congrFun (stationaryDist_const_mul directedCycle2 hc2 hd2 (fun _ ↦ zero_lt_one) h2_pos) i,
      ← unitStationaryDist_def, (directedCycle2_invariants i).2.1]
  have hkem_Θ : kemenyConstant (bicliqueDigraph k22BicliquePartition)
      (isStronglyConnected_bicliqueDigraph hconn hε) (outDegree_bicliqueDigraph_pos hd_out hε)
      (thetaWeights_pos hd_out k22BicliquePartition) = 1 / 2 := by
    rw [kemenyConstant_congr_iso k22BicliqueIso _ _ _ hc2 hd2
      (fun _ ↦ mul_pos h2_pos zero_lt_one) hw_eq,
      kemenyConstant_const_mul directedCycle2 hc2 hd2 (fun _ ↦ zero_lt_one) h2_pos,
      ← unitKemenyConstant_def, (directedCycle2_invariants 0).2.2]
  have hstat_all (w : Fin 4) : unitStationaryDist bidirectedK22 hconn hd_out w = 1 / 4 := by
    have h := thm4_1_stationaryDist_reduction bidirectedK22 hconn hd_out k22BicliquePartition hε w
    dsimp only at h
    have hc : (Finset.univ.filter fun i : Fin 2 ↦ w ∈ (k22BicliquePartition i).right).card = 1 :=
      by fin_cases w <;> decide
    simp_rw [hcard_Q, hstat_Θ, Finset.sum_const, hc] at h; norm_num at h; exact h
  let _ : Nonempty (DigraphArc bidirectedK22) := nonempty_digraphArc hd_out
  let _ : Nonempty (iteratedLineVertex bidirectedK22 1) := nonempty_iteratedLineVertex hd_out 1
  have hkem : unitKemenyConstant bidirectedK22 hconn hd_out = 5 / 2 := by
    have h := thm4_1_kemenyConstant_reduction bidirectedK22 hconn hd_out k22BicliquePartition hε
    dsimp only at h; rw [hkem_Θ, Fintype.card_fin, Fintype.card_fin] at h; norm_num at h; exact h
  refine ⟨htree_u, heul, hknuth, hstat_all u, hkem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := stationaryDist_lineDigraph bidirectedK22 hconn hd_out e
    dsimp only at h; rw [(hdeg e.tail).1, hstat_all e.tail] at h; norm_num at h; exact h
  · have h := kemenyConstant_lineDigraph bidirectedK22 hconn hd_out
    dsimp only at h; rw [hkem, harc, Fintype.card_fin] at h; norm_num at h; exact h
  · have h := kemenyConstant_iteratedLineDigraph bidirectedK22 hconn hd_out 1; dsimp only at h
    have hc : Fintype.card (iteratedLineVertex bidirectedK22 1) = 8 :=
      (card_digraphArc_eq_arcCount bidirectedK22).trans harc
    rw [hkem, hc, Fintype.card_fin] at h; norm_num at h; exact h
  · have h := spanningTreeCount_digraphBlowUp directedCycle2 (by decide : 0 < 2) hd2 x a
    rw [Fintype.card_fin, (directedCycle2_invariants x).1] at h
    simp only [outDegree_directedCycle2] at h
    exact_mod_cast (by norm_num at h; exact h :
      (spanningTreeCount (digraphBlowUp directedCycle2 2) (x, a) : ℝ) = (4 : ℕ))
  · have h := stationaryDist_digraphBlowUp directedCycle2 hc2 hd2 (by decide : 0 < 2) x a
    dsimp only at h; rw [(directedCycle2_invariants x).2.1] at h; norm_num at h; exact h
  · have h := kemenyConstant_digraphBlowUp directedCycle2 hc2 hd2 (by decide : 0 < 2)
    dsimp only at h; rw [(directedCycle2_invariants 0).2.2, Fintype.card_fin] at h
    norm_num at h; exact h

/-- Asymmetric, non-Eulerian, non-regular strongly connected `7`-arc digraph on `Fin 4`. -/
def asymmetricDigraph4 : Digraph (Fin 4) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v.val < 2)

@[simp, grind =] theorem asymmetricDigraph4_adj (u v : Fin 4) :
    asymmetricDigraph4.Adj u v ↔
      (u.val < 2 ∧ 2 ≤ v.val) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v.val < 2) := by
  unfold asymmetricDigraph4; rfl

/-- Decidable adjacency on `asymmetricDigraph4`. -/
local instance instDecidableRelAsymmetricDigraph4 : DecidableRel asymmetricDigraph4.Adj :=
  fun u v ↦ decidable_of_iff _ (asymmetricDigraph4_adj u v).symm

/-- Rank-reducing `3`-biclique partition (`r = 3 < n = 4`) of `asymmetricDigraph4`. -/
def asymBicliquePartition : Fin 3 → Biclique asymmetricDigraph4
  | 0 => ⟨{0, 1}, {2, 3}, ⟨0, by decide⟩, ⟨2, by decide⟩,
      fun u hu v hv ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  | 1 => ⟨{2}, {0}, ⟨2, by decide⟩, ⟨0, by decide⟩,
      fun u hu v hv ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  | 2 => ⟨{3}, {0, 1}, ⟨3, by decide⟩, ⟨0, by decide⟩,
      fun u hu v hv ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩

/-- `asymBicliquePartition` partitions all `7` arcs of `asymmetricDigraph4` into `3` bicliques. -/
theorem isBicliquePartition_asymBicliquePartition :
    IsBicliquePartition asymmetricDigraph4 asymBicliquePartition := by
  rw [isBicliquePartition_iff]; rintro ⟨u, v, huv⟩; dsimp only; revert huv
  fin_cases u <;> fin_cases v <;> simp only [ExistsUnique] <;> decide

/-- Strong connectivity of `asymmetricDigraph4`. -/
theorem isStronglyConnected_asymmetricDigraph4 : asymmetricDigraph4.IsStronglyConnected := by
  have hcyc : ∀ u : Fin 4, Relation.ReflTransGen asymmetricDigraph4.Adj 0 u ∧
      Relation.ReflTransGen asymmetricDigraph4.Adj u 0 := fun u ↦ by
    fin_cases u
    · exact ⟨.refl, .refl⟩
    · exact ⟨(Relation.ReflTransGen.single (b := (3 : Fin 4)) (by simp)).tail (by simp),
        (Relation.ReflTransGen.single (b := (2 : Fin 4)) (by simp)).tail (by simp)⟩
    · exact ⟨.single (by simp), .single (by simp)⟩
    · exact ⟨.single (by simp), .single (by simp)⟩
  exact Digraph.isStronglyConnected_iff_forall_reflTransGen.mpr
    fun u v ↦ (hcyc u).2.trans (hcyc v).1

/-- Joint non-vacuity of `asymmetricDigraph4` (`r = 3 < n = 4`, loopless, strongly connected,
neither symmetric nor balanced). -/
theorem nonVacuity_asymmetricDigraph4 (u : Fin 4) :
    let hc := isStronglyConnected_asymmetricDigraph4
    let hd := outDegree_pos_of_isStronglyConnected hc
    let hε := isBicliquePartition_asymBicliquePartition
    let _ := nonempty_biclique_index hd hε
    let hΘc := isStronglyConnected_bicliqueDigraph hc hε
    let hΘo := outDegree_bicliqueDigraph_pos hd hε
    let hΘw := thetaWeights_pos hd asymBicliquePartition
    asymmetricDigraph4.IsLoopless ∧ ¬ asymmetricDigraph4.IsSymmetric ∧
      ¬ asymmetricDigraph4.IsBalanced ∧
      unitStationaryDist asymmetricDigraph4 hc hd u =
        (∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ u ∈ (asymBicliquePartition i).right),
          ((asymBicliquePartition i).right.card : ℝ)⁻¹ *
            stationaryDist (bicliqueDigraph asymBicliquePartition) hΘc hΘo hΘw i) ∧
      unitKemenyConstant asymmetricDigraph4 hc hd =
        kemenyConstant (bicliqueDigraph asymBicliquePartition) hΘc hΘo hΘw + 1 := by
  dsimp only
  have hstat := thm4_1_stationaryDist_reduction asymmetricDigraph4
    isStronglyConnected_asymmetricDigraph4
    (outDegree_pos_of_isStronglyConnected isStronglyConnected_asymmetricDigraph4)
    asymBicliquePartition isBicliquePartition_asymBicliquePartition u
  have hkem := thm4_1_kemenyConstant_reduction asymmetricDigraph4
    isStronglyConnected_asymmetricDigraph4
    (outDegree_pos_of_isStronglyConnected isStronglyConnected_asymmetricDigraph4)
    asymBicliquePartition isBicliquePartition_asymBicliquePartition
  dsimp only at hstat hkem; rw [Fintype.card_fin, Fintype.card_fin] at hkem
  refine ⟨fun w hw ↦ by fin_cases w <;> simp at hw,
    fun h ↦ by have h21 := h (by simp : asymmetricDigraph4.Adj 1 2); simp at h21,
    fun h ↦ ?_, hstat, by rw [hkem]; ring⟩
  have h2 := h 2; rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter] at h2
  exact absurd h2 (by decide)

end NonVacuity

end Papers.arxiv_2307_01962
