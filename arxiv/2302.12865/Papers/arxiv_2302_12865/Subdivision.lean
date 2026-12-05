module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikhrov A. Anton, "Density of generic
   metric spaces in the Gromov--Hausdorff class", arXiv:2302.12865,
   https://arxiv.org/abs/2302.12865. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.Metric
public import PaperLib.Topology.MetricSpace.Generic

/-!
# Canonical Projections of Weighted Graphs and Metric Space Subdivisions

This module formalizes Subsections 2.1 and 2.2 of Vikhrov A. Anton's preprint
*Density of generic metric spaces in the Gromov--Hausdorff class* (`arXiv:2302.12865`).

## Main declarations

- `Papers.arxiv_2302_12865.GeneralizedWalk`,
  `Papers.arxiv_2302_12865.GeneralizedWalk.length`,
  `Papers.arxiv_2302_12865.canonicalProjDist`,
  `Papers.arxiv_2302_12865.CanonicalProj`,
  `Papers.arxiv_2302_12865.instPseudoMetricSpaceCanonicalProj`,
  `Papers.arxiv_2302_12865.metricSpaceCanonicalProjOfPosBound`: generalized walks
  $\mathbb{L}(x, y)$ in a simple weighted graph, the canonical projection pseudometric $\pi(X)$,
  and the uniform lower-bound metric criterion.
- `Papers.arxiv_2302_12865.PreservesEdgeWeights`,
  `Papers.arxiv_2302_12865.PolygonInequality`,
  `Papers.arxiv_2302_12865.preservesEdgeWeights_iff_polygonInequality`: polygon
  inequalities for lower bases and characterization of weight-preserving canonical projections.
- `Papers.arxiv_2302_12865.OffDiagPair`,
  `Papers.arxiv_2302_12865.SubdivVertex`,
  `Papers.arxiv_2302_12865.SubdivCellMetric`,
  `Papers.arxiv_2302_12865.subdivGraph`,
  `Papers.arxiv_2302_12865.subdivWeight`,
  `Papers.arxiv_2302_12865.SubdivSpace`,
  `Papers.arxiv_2302_12865.subdiv_preservesEdgeWeights`,
  `Papers.arxiv_2302_12865.subdiv_dist_new_new_of_ne`,
  `Papers.arxiv_2302_12865.subdiv_dist_new_old`: general subdivision $G$ of a
  metric space $X$, canonical projection $Z = \pi(G)$, edge-weight preservation, and exact
  shortest-walk formulas between added vertices and original points.

## Source correspondence

- Subsection 2.1 (`comm_metr_space_dense_eng.tex`, lines 195–225):
  - Generalized walks and canonical projection:
    `GeneralizedWalk`, `GeneralizedWalk.length`, `canonicalProjDist`, `CanonicalProj`,
    `instPseudoMetricSpaceCanonicalProj`, `PreservesEdgeWeights`.
  - Remark `\label{comm:is_metric_space}`:
    `metricSpaceCanonicalProjOfPosBound`, `le_sepRadius_canonicalProj_of_posBound`.
  - Polygon inequality and Lemma `\label{lemma:sohrani}`:
    `PolygonInequality`, `preservesEdgeWeights_iff_polygonInequality`.
- Subsection 2.2 (`comm_metr_space_dense_eng.tex`, lines 226–256):
  - Construction `\label{constr:podr}`:
    `OffDiagPair`, `SubdivVertex`, `CellVertex`, `SubdivCellMetric`, `subdivGraph`,
    `subdivWeight`, `subdivGraph_connected`, `SubdivSpace`.
  - Lemma `\label{lemma:podr}`:
    `subdiv_preservesEdgeWeights`, `subdiv_dist_new_new_of_ne`,
    `subdiv_dist_new_old`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal NNReal

universe u v

namespace Papers.arxiv_2302_12865

section CanonicalProjection

variable {V : Type u}

/-- A generalized walk $L = [x_1, \dots, x_N]$ ($N \ge 2$) in a simple graph `G` connecting
`x` to `y`, where each consecutive pair is either adjacent in `G` or equal. -/
inductive GeneralizedWalk (G : SimpleGraph V) : V → V → Type u
  /-- Single-step generalized walk $[u, v]$ ($N = 2$) with $u \sim v$ or $u = v$. -/
  | step {u v : V} (h : G.Adj u v ∨ u = v) : GeneralizedWalk G u v
  /-- Prepending a step from `u` to `v` onto a generalized walk from `v` to `z`. -/
  | cons {u v z : V} (h : G.Adj u v ∨ u = v) (L : GeneralizedWalk G v z) :
      GeneralizedWalk G u z

/-- Total edge weight $|L|$ of a generalized walk `L : GeneralizedWalk G x y` under `w`, assigning
`0` to stationary steps $u = v$. -/
noncomputable def GeneralizedWalk.length {G : SimpleGraph V} (w : V → V → ℝ) :
    ∀ {x y : V}, GeneralizedWalk G x y → ℝ
  | u, v, .step _ => @ite ℝ (u = v) (Classical.propDecidable _) 0 (w u v)
  | u, _, .cons (v := v) _ L =>
      @ite ℝ (u = v) (Classical.propDecidable _) 0 (w u v) + L.length w

@[simp]
theorem GeneralizedWalk.length_step_adj {G : SimpleGraph V} (w : V → V → ℝ) {u v : V}
    (h : G.Adj u v) :
    (GeneralizedWalk.step (G := G) (Or.inl h)).length w = w u v := by
  classical
  dsimp only [GeneralizedWalk.length]
  exact ite_eq_right_iff.mpr fun heq ↦ absurd heq (G.ne_of_adj h)

@[simp]
theorem GeneralizedWalk.length_step_eq {G : SimpleGraph V} (w : V → V → ℝ) {u : V} :
    (GeneralizedWalk.step (G := G) (Or.inr (rfl : u = u))).length w = 0 := by
  classical
  dsimp only [GeneralizedWalk.length]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem GeneralizedWalk.length_cons_adj {G : SimpleGraph V} (w : V → V → ℝ) {u v z : V}
    (h : G.Adj u v) (L : GeneralizedWalk G v z) :
    (GeneralizedWalk.cons (G := G) (Or.inl h) L).length w = w u v + L.length w := by
  classical
  dsimp only [GeneralizedWalk.length]
  rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq (G.ne_of_adj h)]

@[simp]
theorem GeneralizedWalk.length_cons_eq {G : SimpleGraph V} (w : V → V → ℝ) {u z : V}
    (L : GeneralizedWalk G u z) :
    (GeneralizedWalk.cons (G := G) (Or.inr (rfl : u = u)) L).length w = L.length w := by
  classical
  dsimp only [GeneralizedWalk.length]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add]

/-- Compress a generalized walk in `G` to a `SimpleGraph.Walk` by dropping stationary steps. -/
noncomputable def GeneralizedWalk.toWalk {G : SimpleGraph V} :
    ∀ {x y : V}, GeneralizedWalk G x y → G.Walk x y
  | u, v, .step h => by
    classical
    exact if hadj : G.Adj u v then SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
      else (h.resolve_left hadj) ▸ SimpleGraph.Walk.nil
  | u, _, .cons (v := v) h L => by
    classical
    exact if hadj : G.Adj u v then SimpleGraph.Walk.cons hadj L.toWalk
      else (h.resolve_left hadj) ▸ L.toWalk

/-- Compressing a generalized walk preserves its total weight. -/
theorem GeneralizedWalk.weight_toWalk {G : SimpleGraph V} (w : V → V → ℝ)
    {x y : V} (L : GeneralizedWalk G x y) : L.toWalk.weight w = L.length w := by
  classical
  induction L with
  | @step u v h =>
    by_cases hadj : G.Adj u v
    · simp [GeneralizedWalk.toWalk, hadj, GeneralizedWalk.length_step_adj w hadj]
    · obtain rfl := h.resolve_left hadj
      simp [GeneralizedWalk.toWalk]
  | @cons u v z h L ih =>
    by_cases hadj : G.Adj u v
    · simp [GeneralizedWalk.toWalk, hadj, ih, GeneralizedWalk.length_cons_adj w hadj L]
    · obtain rfl := h.resolve_left hadj
      simp [GeneralizedWalk.toWalk, ih]

/-- Convert a `SimpleGraph.Walk` into a generalized walk of equal weight. -/
def walkToGeneralizedWalk {G : SimpleGraph V} :
    ∀ {x y : V}, G.Walk x y → GeneralizedWalk G x y
  | x, _, .nil => GeneralizedWalk.step (Or.inr (rfl : x = x))
  | _, _, .cons h SimpleGraph.Walk.nil => GeneralizedWalk.step (Or.inl h)
  | _, _, .cons h (SimpleGraph.Walk.cons h' q) =>
    GeneralizedWalk.cons (Or.inl h) (walkToGeneralizedWalk (SimpleGraph.Walk.cons h' q))

/-- Converting a `SimpleGraph.Walk` to a generalized walk preserves its weight. -/
theorem length_walkToGeneralizedWalk {G : SimpleGraph V} (w : V → V → ℝ) :
    ∀ {x y : V} (p : G.Walk x y), (walkToGeneralizedWalk p).length w = p.weight w
  | _, _, .nil => by simp [walkToGeneralizedWalk]
  | _, _, .cons h SimpleGraph.Walk.nil => by simp [walkToGeneralizedWalk, h]
  | _, _, .cons h (SimpleGraph.Walk.cons h' q) => by
    have ih := length_walkToGeneralizedWalk w (SimpleGraph.Walk.cons h' q)
    rw [walkToGeneralizedWalk, GeneralizedWalk.length_cons_adj w h, ih]
    exact (SimpleGraph.Walk.weight_cons w h (SimpleGraph.Walk.cons h' q)).symm

/-- Nonnegativity of `GeneralizedWalk.length` under nonnegative edge weights. -/
theorem GeneralizedWalk.length_nonneg {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {x y : V} (L : GeneralizedWalk G x y) :
    0 ≤ L.length w := by
  rw [← L.weight_toWalk w]
  exact L.toWalk.weight_nonneg hw

/-- Canonical projection pseudometric $d_w(x, y)$ on the vertices of a simple weighted graph `G`:
$0$ for $x = y$, and $\inf \{ |L| : L \in \mathbb{L}(x, y) \}$ for $x \ne y$. -/
noncomputable def canonicalProjDist (G : SimpleGraph V) (w : V → V → ℝ) (x y : V) : ℝ := by
  classical
  exact if x = y then 0 else sInf {r : ℝ | ∃ L : GeneralizedWalk G x y, L.length w = r}

/-- Equational unfolding of `canonicalProjDist`. -/
theorem canonicalProjDist_def (G : SimpleGraph V) (w : V → V → ℝ) (x y : V) :
    canonicalProjDist G w x y = by
      classical
      exact if x = y then 0 else sInf {r : ℝ | ∃ L : GeneralizedWalk G x y, L.length w = r} :=
  rfl

@[simp]
theorem canonicalProjDist_self (G : SimpleGraph V) (w : V → V → ℝ) (x : V) :
    canonicalProjDist G w x x = 0 := by
  classical
  simp [canonicalProjDist_def]

theorem canonicalProjDist_of_ne (G : SimpleGraph V) (w : V → V → ℝ) {x y : V} (h : x ≠ y) :
    canonicalProjDist G w x y = sInf {r : ℝ | ∃ L : GeneralizedWalk G x y, L.length w = r} := by
  classical
  simp [canonicalProjDist_def, h]

/-- Under nonnegative edge weights, `canonicalProjDist G w` coincides with
`G.weightedDist w`. -/
theorem canonicalProjDist_eq_weightedDist {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (x y : V) :
    canonicalProjDist G w x y = G.weightedDist w x y := by
  by_cases hxy : x = y
  · subst hxy
    rw [canonicalProjDist_self, G.weightedDist_self hw]
  · rw [canonicalProjDist_of_ne G w hxy, G.weightedDist_def]
    congr 1
    ext r
    exact ⟨fun ⟨L, hL⟩ ↦ ⟨L.toWalk, (L.weight_toWalk w).trans hL⟩,
      fun ⟨p, hp⟩ ↦ ⟨walkToGeneralizedWalk p, (length_walkToGeneralizedWalk w p).trans hp⟩⟩

/-- Canonical projection $\pi(G)$ of a connected simple graph `G` with symmetric nonnegative edge
weights `w`, as a pseudometric space on `V`. -/
@[ext]
structure CanonicalProj (G : SimpleGraph V) (w : V → V → ℝ) (hG : G.Connected)
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    (hw_symm : ∀ x y : V, w x y = w y x) where
  /-- Underlying vertex of `G`. -/
  val : V

/-- Canonical equivalence between `V` and `CanonicalProj G w hG hw_nonneg hw_symm`. -/
def toCanonicalProj (G : SimpleGraph V) (w : V → V → ℝ) (hG : G.Connected)
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    (hw_symm : ∀ x y : V, w x y = w y x) :
    V ≃ CanonicalProj G w hG hw_nonneg hw_symm where
  toFun := CanonicalProj.mk
  invFun := CanonicalProj.val
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem toCanonicalProj_val {G : SimpleGraph V} {w : V → V → ℝ} {hG : G.Connected}
    {hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y}
    {hw_symm : ∀ x y : V, w x y = w y x} (x : V) :
    (toCanonicalProj G w hG hw_nonneg hw_symm x).val = x := rfl

@[simp, grind =]
theorem toCanonicalProj_symm_apply {G : SimpleGraph V} {w : V → V → ℝ} {hG : G.Connected}
    {hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y}
    {hw_symm : ∀ x y : V, w x y = w y x}
    (x : CanonicalProj G w hG hw_nonneg hw_symm) :
    (toCanonicalProj G w hG hw_nonneg hw_symm).symm x = x.val := rfl

instance instNonemptyCanonicalProj {G : SimpleGraph V} {w : V → V → ℝ} (hG : G.Connected)
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    (hw_symm : ∀ x y : V, w x y = w y x) :
    Nonempty (CanonicalProj G w hG hw_nonneg hw_symm) :=
  Nonempty.map (toCanonicalProj G w hG hw_nonneg hw_symm) hG.nonempty

/-- Pseudometric space structure on `CanonicalProj G w hG hw_nonneg hw_symm`. -/
@[instance_reducible]
noncomputable instance instPseudoMetricSpaceCanonicalProj {G : SimpleGraph V} {w : V → V → ℝ}
    (hG : G.Connected) (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    (hw_symm : ∀ x y : V, w x y = w y x) :
    PseudoMetricSpace (CanonicalProj G w hG hw_nonneg hw_symm) where
  dist x y := canonicalProjDist G w x.val y.val
  dist_self x := canonicalProjDist_self G w x.val
  dist_comm x y := by
    simp only [canonicalProjDist_eq_weightedDist hw_nonneg]
    exact G.weightedDist_symm hw_symm x.val y.val
  dist_triangle x y z := by
    simp only [canonicalProjDist_eq_weightedDist hw_nonneg]
    exact G.weightedDist_triangle hG hw_nonneg x.val y.val z.val

@[simp]
theorem dist_canonicalProj {G : SimpleGraph V} {w : V → V → ℝ} {hG : G.Connected}
    {hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y}
    {hw_symm : ∀ x y : V, w x y = w y x}
    (x y : CanonicalProj G w hG hw_nonneg hw_symm) :
    dist x y = canonicalProjDist G w x.val y.val := rfl

/-- If edge weights are uniformly bounded below by a positive constant `C > 0`, then
`canonicalProjDist G w x y ≥ C` for all distinct vertices `x ≠ y`. -/
theorem le_canonicalProjDist_of_posBound {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} {C : ℝ} (hC : 0 < C) (hwC : ∀ ⦃x y : V⦄, G.Adj x y → C ≤ w x y)
    {x y : V} (hxy : x ≠ y) :
    C ≤ canonicalProjDist G w x y := by
  have hw_nonneg : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b := fun _ _ h ↦ hC.le.trans (hwC h)
  rw [canonicalProjDist_eq_weightedDist hw_nonneg, G.weightedDist_def]
  have hne : {r : ℝ | ∃ p : G.Walk x y, p.weight w = r}.Nonempty :=
    let ⟨p⟩ := hG x y; ⟨p.weight w, p, rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨p, rfl⟩
  cases p with
  | nil => exact absurd rfl hxy
  | cons hadj q =>
    rw [SimpleGraph.Walk.weight_cons]
    linarith [hwC hadj, q.weight_nonneg hw_nonneg]

/-- If there exists `C > 0` such that `w x y ≥ C` for all edges `G.Adj x y`, then
`CanonicalProj G w hG hw_nonneg hw_symm` is a metric space. -/
@[instance_reducible]
noncomputable def metricSpaceCanonicalProjOfPosBound {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    (hw_symm : ∀ x y : V, w x y = w y x)
    {C : ℝ} (hC : 0 < C) (hwC : ∀ ⦃x y : V⦄, G.Adj x y → C ≤ w x y) :
    MetricSpace (CanonicalProj G w hG hw_nonneg hw_symm) :=
  @MetricSpace.ofT0PseudoMetricSpace (CanonicalProj G w hG hw_nonneg hw_symm)
    (instPseudoMetricSpaceCanonicalProj hG hw_nonneg hw_symm)
    ⟨fun x y hdist ↦ by
      by_contra hne
      have hv : x.val ≠ y.val := fun hv ↦ hne (CanonicalProj.ext hv)
      have hle := le_canonicalProjDist_of_posBound hG hC hwC hv
      have hd0 : dist x y = 0 := Metric.inseparable_iff.mp hdist
      rw [← dist_canonicalProj, hd0] at hle
      linarith⟩

/-- When `w x y ≥ C > 0` on all edges, the separation radius of `CanonicalProj` is at least
`ENNReal.ofReal C`. -/
theorem le_sepRadius_canonicalProj_of_posBound {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    (hw_symm : ∀ x y : V, w x y = w y x)
    {C : ℝ} (hC : 0 < C) (hwC : ∀ ⦃x y : V⦄, G.Adj x y → C ≤ w x y) :
    ENNReal.ofReal C ≤
      @Metric.sepRadius (CanonicalProj G w hG hw_nonneg hw_symm)
        (metricSpaceCanonicalProjOfPosBound hG hw_nonneg hw_symm hC hwC).toPseudoMetricSpace := by
  let _ : MetricSpace (CanonicalProj G w hG hw_nonneg hw_symm) :=
    metricSpaceCanonicalProjOfPosBound hG hw_nonneg hw_symm hC hwC
  refine Metric.le_sepRadius_iff.mpr fun x y hxy ↦ ?_
  have hv : x.val ≠ y.val := fun hv ↦ hxy (CanonicalProj.ext hv)
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (le_canonicalProjDist_of_posBound hG hC hwC hv)

/-- Predicate stating that the canonical projection $\pi$ of `(G, w)` preserves all edge
weights: `w x y = canonicalProjDist G w x y` for every edge `G.Adj x y`. -/
def PreservesEdgeWeights (G : SimpleGraph V) (w : V → V → ℝ) : Prop :=
  ∀ ⦃x y : V⦄, G.Adj x y → w x y = canonicalProjDist G w x y

/-- Equational unfolding of `PreservesEdgeWeights`. -/
theorem preservesEdgeWeights_def (G : SimpleGraph V) (w : V → V → ℝ) :
    PreservesEdgeWeights G w = ∀ ⦃x y : V⦄, G.Adj x y → w x y = canonicalProjDist G w x y := rfl

/-- Predicate stating that `(G, w)` satisfies all polygon inequalities for lower bases:
`w x y ≤ L.length w` for every edge `G.Adj x y` and every generalized walk `L` from `x` to
`y`. -/
def PolygonInequality (G : SimpleGraph V) (w : V → V → ℝ) : Prop :=
  ∀ ⦃x y : V⦄, G.Adj x y → ∀ L : GeneralizedWalk G x y, w x y ≤ L.length w

/-- Equational unfolding of `PolygonInequality`. -/
theorem polygonInequality_def (G : SimpleGraph V) (w : V → V → ℝ) :
    PolygonInequality G w =
      ∀ ⦃x y : V⦄, G.Adj x y → ∀ L : GeneralizedWalk G x y, w x y ≤ L.length w := rfl

/-- Under nonnegative edge weights, the canonical projection preserves edge weights if and only if
all polygon inequalities hold for all lower bases `xy` and all generalized walks `L ∈ 𝕃(x, y)`. -/
theorem preservesEdgeWeights_iff_polygonInequality {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) :
    PreservesEdgeWeights G w ↔ PolygonInequality G w := by
  constructor
  · intro hpres x y hadj L
    have hne : x ≠ y := G.ne_of_adj hadj
    rw [hpres hadj, canonicalProjDist_of_ne G w hne]
    exact csInf_le ⟨0, by rintro _ ⟨L', rfl⟩; exact L'.length_nonneg hw⟩ ⟨L, rfl⟩
  · intro hpoly x y hadj
    have hne : x ≠ y := G.ne_of_adj hadj
    rw [canonicalProjDist_of_ne G w hne]
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨w x y, GeneralizedWalk.step (Or.inl hadj),
        GeneralizedWalk.length_step_adj w hadj⟩ ?_
      rintro _ ⟨L, rfl⟩
      exact hpoly hadj L
    · exact csInf_le ⟨0, by rintro _ ⟨L', rfl⟩; exact L'.length_nonneg hw⟩
        ⟨GeneralizedWalk.step (Or.inl hadj), GeneralizedWalk.length_step_adj w hadj⟩

end CanonicalProjection

section MetricSubdivision

/-- Unordered pairs $\{u, v\}$ of distinct points in `X`. -/
abbrev OffDiagPair (X : Type u) : Type u :=
  {e : Sym2 X // ¬ e.IsDiag}

namespace OffDiagPair

variable {X : Type u}

/-- Construct an `OffDiagPair X` from distinct points `u ≠ v`. -/
def mk (u v : X) (h : u ≠ v) : OffDiagPair X :=
  ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩

/-- First canonical endpoint of an `OffDiagPair X`. -/
noncomputable def fst (e : OffDiagPair X) : X :=
  e.1.out.1

/-- Second canonical endpoint of an `OffDiagPair X`. -/
noncomputable def snd (e : OffDiagPair X) : X :=
  e.1.out.2

@[simp]
theorem mk_fst_snd (e : OffDiagPair X) : s(e.fst, e.snd) = e.1 :=
  Sym2.mk_fst_out_snd_out e.1

theorem fst_mem (e : OffDiagPair X) : e.fst ∈ e.1 :=
  Sym2.out_fst_mem e.1

theorem snd_mem (e : OffDiagPair X) : e.snd ∈ e.1 :=
  Sym2.out_snd_mem e.1

theorem fst_ne_snd (e : OffDiagPair X) : e.fst ≠ e.snd := by
  intro h
  apply e.2
  rw [← mk_fst_snd e, h, Sym2.mk_isDiag_iff]

theorem mem_iff_eq_fst_or_eq_snd (e : OffDiagPair X) (x : X) :
    x ∈ e.1 ↔ x = e.fst ∨ x = e.snd := by
  rw [← mk_fst_snd e, Sym2.mem_iff]

theorem eq_fst_or_eq_snd_of_mem {e : OffDiagPair X} {u v : X} (hu : u ∈ e.1) (hv : v ∈ e.1)
    (huv : u ≠ v) : (u = e.fst ∧ v = e.snd) ∨ (u = e.snd ∧ v = e.fst) := by
  rcases (mem_iff_eq_fst_or_eq_snd e u).mp hu with rfl | rfl <;>
    rcases (mem_iff_eq_fst_or_eq_snd e v).mp hv with rfl | rfl
  · exact absurd rfl huv
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl huv

end OffDiagPair

/-- Vertices of the subgraph $G_e = G_{u, v}$ attached to an unordered pair `e = {u, v}`,
consisting of the two base endpoints (`Bool`: `false` for `e.fst`, `true` for `e.snd`) and
the added points `I e`. -/
abbrev CellVertex {X : Type u} (e : OffDiagPair X) (I : OffDiagPair X → Type v) : Type v :=
  Bool ⊕ I e

/-- Weight assignment on all subgraphs $G_{u, v}$ of a subdivision, requiring nonnegativity,
symmetry, agreement with `dist u v` on the base pair $\{u, v\}$, and the triangle inequality
inside each subgraph $G_{u, v}$. -/
@[ext]
structure SubdivCellMetric (X : Type u) [MetricSpace X] (I : OffDiagPair X → Type v) :
    Type (max u v) where
  /-- Symmetric weight function on each cell $G_e$. -/
  cellWeight (e : OffDiagPair X) : CellVertex e I → CellVertex e I → ℝ
  /-- Self-weights vanish. -/
  cellWeight_self (e : OffDiagPair X) (p : CellVertex e I) : cellWeight e p p = 0
  /-- Edge weights are nonnegative. -/
  cellWeight_nonneg (e : OffDiagPair X) (p q : CellVertex e I) : 0 ≤ cellWeight e p q
  /-- Edge weights are symmetric. -/
  cellWeight_symm (e : OffDiagPair X) (p q : CellVertex e I) :
    cellWeight e p q = cellWeight e q p
  /-- Base edge weight agrees with the metric distance in `X`. -/
  cellWeight_base (e : OffDiagPair X) :
    cellWeight e (Sum.inl false) (Sum.inl true) = dist e.fst e.snd
  /-- Triangle inequality holds inside every subgraph $G_{u, v}$. -/
  cellWeight_triangle (e : OffDiagPair X) (p q r : CellVertex e I) :
    cellWeight e p r ≤ cellWeight e p q + cellWeight e q r

/-- Vertex set of the subdivision graph $G$ of a metric space `X` with added index families
`I e`. -/
inductive SubdivVertex (X : Type u) (I : OffDiagPair X → Type v) : Type (max u v)
  /-- Original point from `X`. -/
  | old (x : X) : SubdivVertex X I
  /-- Added point $\alpha^{u,v}_i$ for `e = {u, v}` and `i : I e`. -/
  | new (e : OffDiagPair X) (i : I e) : SubdivVertex X I

/-- Adjacency relation of the subdivision graph $G$ on `SubdivVertex X I`. -/
def subdivAdj {X : Type u} (I : OffDiagPair X → Type v) :
    SubdivVertex X I → SubdivVertex X I → Prop
  | .old x, .old y => x ≠ y
  | .new e i, .new e' j => ∃ h : e = e', (h ▸ i) ≠ j
  | .old x, .new e _ => x ∈ e.1
  | .new e _, .old x => x ∈ e.1

/-- The subdivision simple graph $G$ of a metric space `X` with added vertex families `I e`. -/
def subdivGraph (X : Type u) (I : OffDiagPair X → Type v) : SimpleGraph (SubdivVertex X I) where
  Adj := subdivAdj I
  symm := ⟨by
    rintro (_ | ⟨e, i⟩) (_ | ⟨e', j⟩) h
    · exact h.symm
    · exact h
    · exact h
    · rcases h with ⟨rfl, hij⟩
      exact ⟨rfl, hij.symm⟩⟩
  loopless := ⟨by
    rintro (_ | ⟨e, i⟩) h
    · exact h rfl
    · rcases h with ⟨_, hij⟩
      exact hij rfl⟩

@[simp]
theorem subdivGraph_adj_old_old {X : Type u} (I : OffDiagPair X → Type v) (x y : X) :
    (subdivGraph X I).Adj (.old x) (.old y) ↔ x ≠ y := Iff.rfl

@[simp]
theorem subdivGraph_adj_old_new {X : Type u} (I : OffDiagPair X → Type v) (x : X)
    (e : OffDiagPair X) (i : I e) :
    (subdivGraph X I).Adj (.old x) (.new e i) ↔ x ∈ e.1 := Iff.rfl

@[simp]
theorem subdivGraph_adj_new_old {X : Type u} (I : OffDiagPair X → Type v)
    (e : OffDiagPair X) (i : I e) (x : X) :
    (subdivGraph X I).Adj (.new e i) (.old x) ↔ x ∈ e.1 := Iff.rfl

/-- Map a vertex `old x` (with `x ∈ e.1`) or `new e i` into `CellVertex e I`. -/
noncomputable def toCellVertex {X : Type u} {I : OffDiagPair X → Type v} (e : OffDiagPair X)
    (x : X) : CellVertex e I :=
  Sum.inl (@ite Bool (x = e.fst) (Classical.propDecidable _) false true)

/-- Equational unfolding of `toCellVertex`. -/
theorem toCellVertex_def {X : Type u} {I : OffDiagPair X → Type v} (e : OffDiagPair X)
    (x : X) :
    toCellVertex (I := I) e x =
      Sum.inl (@ite Bool (x = e.fst) (Classical.propDecidable _) false true) := rfl

@[simp]
theorem toCellVertex_fst {X : Type u} {I : OffDiagPair X → Type v} (e : OffDiagPair X) :
    toCellVertex (I := I) e e.fst = Sum.inl false := by
  classical
  simp [toCellVertex]

@[simp]
theorem toCellVertex_snd {X : Type u} {I : OffDiagPair X → Type v} (e : OffDiagPair X) :
    toCellVertex (I := I) e e.snd = Sum.inl true := by
  classical
  simp [toCellVertex, e.fst_ne_snd.symm]

/-- Edge weight function $w$ on the subdivision graph $G$ induced by `W : SubdivCellMetric X I`. -/
noncomputable def subdivWeight {X : Type u} [MetricSpace X] {I : OffDiagPair X → Type v}
    (W : SubdivCellMetric X I) : SubdivVertex X I → SubdivVertex X I → ℝ
  | .old x, .old y => dist x y
  | .new e i, .new e' j =>
    @dite ℝ (e = e') (Classical.propDecidable _)
      (fun h ↦ W.cellWeight e (Sum.inr i) (Sum.inr (h ▸ j))) (fun _ ↦ 0)
  | .old x, .new e i => W.cellWeight e (toCellVertex e x) (Sum.inr i)
  | .new e i, .old x => W.cellWeight e (Sum.inr i) (toCellVertex e x)

/-- Equational unfolding of `subdivWeight`. -/
theorem subdivWeight_def {X : Type u} [MetricSpace X] {I : OffDiagPair X → Type v}
    (W : SubdivCellMetric X I) :
    subdivWeight W = fun u v ↦ match u, v with
      | .old x, .old y => dist x y
      | .new e i, .new e' j =>
        @dite ℝ (e = e') (Classical.propDecidable _)
          (fun h ↦ W.cellWeight e (Sum.inr i) (Sum.inr (h ▸ j))) (fun _ ↦ 0)
      | .old x, .new e i => W.cellWeight e (toCellVertex e x) (Sum.inr i)
      | .new e i, .old x => W.cellWeight e (Sum.inr i) (toCellVertex e x) := by
  ext u v
  rcases u with x | ⟨e, i⟩ <;> rcases v with y | ⟨e', j⟩ <;> rfl

@[simp]
theorem subdivWeight_old_old {X : Type u} [MetricSpace X] {I : OffDiagPair X → Type v}
    (W : SubdivCellMetric X I) (x y : X) :
    subdivWeight W (.old x) (.old y) = dist x y := rfl

@[simp]
theorem subdivWeight_old_new {X : Type u} [MetricSpace X] {I : OffDiagPair X → Type v}
    (W : SubdivCellMetric X I) (x : X) (e : OffDiagPair X) (i : I e) :
    subdivWeight W (.old x) (.new e i) = W.cellWeight e (toCellVertex e x) (Sum.inr i) := rfl

@[simp]
theorem subdivWeight_new_old {X : Type u} [MetricSpace X] {I : OffDiagPair X → Type v}
    (W : SubdivCellMetric X I) (e : OffDiagPair X) (i : I e) (x : X) :
    subdivWeight W (.new e i) (.old x) = W.cellWeight e (Sum.inr i) (toCellVertex e x) := rfl

@[simp]
theorem subdivWeight_new_new_self {X : Type u} [MetricSpace X] {I : OffDiagPair X → Type v}
    (W : SubdivCellMetric X I) (e : OffDiagPair X) (i j : I e) :
    subdivWeight W (.new e i) (.new e j) = W.cellWeight e (Sum.inr i) (Sum.inr j) := by
  classical
  simp [subdivWeight]

@[simp]
theorem subdivWeight_new_new_of_ne {X : Type u} [MetricSpace X] {I : OffDiagPair X → Type v}
    (W : SubdivCellMetric X I) {e e' : OffDiagPair X} (h : e ≠ e') (i : I e) (j : I e') :
    subdivWeight W (.new e i) (.new e' j) = 0 := by
  classical
  simp [subdivWeight, h]

theorem subdivWeight_nonneg {X : Type u} [MetricSpace X] {I : OffDiagPair X → Type v}
    (W : SubdivCellMetric X I) (x y : SubdivVertex X I) : 0 ≤ subdivWeight W x y := by
  rcases x with a | ⟨e, i⟩ <;> rcases y with b | ⟨e', j⟩
  · exact dist_nonneg
  · exact W.cellWeight_nonneg e' (toCellVertex e' a) (Sum.inr j)
  · exact W.cellWeight_nonneg e (Sum.inr i) (toCellVertex e b)
  · dsimp only [subdivWeight]
    split_ifs
    · exact W.cellWeight_nonneg e _ _
    · exact le_rfl

theorem subdivWeight_symm {X : Type u} [MetricSpace X] {I : OffDiagPair X → Type v}
    (W : SubdivCellMetric X I) (x y : SubdivVertex X I) :
    subdivWeight W x y = subdivWeight W y x := by
  rcases x with a | ⟨e, i⟩ <;> rcases y with b | ⟨e', j⟩
  · exact dist_comm a b
  · exact W.cellWeight_symm e' (toCellVertex e' a) (Sum.inr j)
  · exact W.cellWeight_symm e (Sum.inr i) (toCellVertex e b)
  · dsimp only [subdivWeight]
    split_ifs with h1 h2 h2
    · subst h1
      exact W.cellWeight_symm e (Sum.inr i) (Sum.inr j)
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl

/-- The subdivision graph `subdivGraph X I` is preconnected for every metric space `X`. -/
theorem subdivGraph_preconnected (X : Type u) (I : OffDiagPair X → Type v) :
    (subdivGraph X I).Preconnected := by
  have hold : ∀ a b : X, (subdivGraph X I).Reachable (.old a) (.old b) := by
    intro a b
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable ((subdivGraph_adj_old_old I a b).mpr hab)
  have htoOld : ∀ v : SubdivVertex X I, ∃ a : X, (subdivGraph X I).Reachable v (.old a)
    | .old a => ⟨a, SimpleGraph.Reachable.rfl⟩
    | .new e i => ⟨e.fst, SimpleGraph.Adj.reachable
        ((subdivGraph_adj_new_old I e i e.fst).mpr e.fst_mem)⟩
  intro x y
  obtain ⟨a, ha⟩ := htoOld x
  obtain ⟨b, hb⟩ := htoOld y
  exact ha.trans ((hold a b).trans hb.symm)

/-- When `X` is nonempty, `subdivGraph X I` is connected. -/
theorem subdivGraph_connected (X : Type u) [Nonempty X] (I : OffDiagPair X → Type v) :
    (subdivGraph X I).Connected :=
  @SimpleGraph.Connected.mk _ (subdivGraph X I) (subdivGraph_preconnected X I)
    (Nonempty.map SubdivVertex.old inferInstance)

/-- Bundled canonical projection space $Z = \pi(G)$ of a metric space subdivision. -/
abbrev SubdivSpace (X : Type u) [MetricSpace X] [Nonempty X] (I : OffDiagPair X → Type v)
    (W : SubdivCellMetric X I) : Type (max u v) :=
  CanonicalProj (subdivGraph X I) (subdivWeight W) (subdivGraph_connected X I)
    (fun _ _ _ ↦ subdivWeight_nonneg W _ _) (subdivWeight_symm W)

private noncomputable def anchorX {X : Type u} {I : OffDiagPair X → Type v} :
    SubdivVertex X I → Bool → X
  | .old a, _ => a
  | .new e _, false => e.fst
  | .new e _, true => e.snd

@[simp]
private lemma anchorX_old {X : Type u} {I : OffDiagPair X → Type v} (a : X) (b : Bool) :
    anchorX (I := I) (.old a) b = a := rfl

@[simp]
private lemma anchorX_new_false {X : Type u} {I : OffDiagPair X → Type v}
    (e : OffDiagPair X) (i : I e) :
    anchorX (I := I) (.new e i) false = e.fst := rfl

@[simp]
private lemma anchorX_new_true {X : Type u} {I : OffDiagPair X → Type v}
    (e : OffDiagPair X) (i : I e) :
    anchorX (I := I) (.new e i) true = e.snd := rfl

private noncomputable def exitCost {X : Type u} [MetricSpace X] {I : OffDiagPair X → Type v}
    (W : SubdivCellMetric X I) : SubdivVertex X I → Bool → ℝ
  | .old _, _ => 0
  | .new e i, b => W.cellWeight e (Sum.inr i) (Sum.inl b)

@[simp]
private lemma exitCost_old {X : Type u} [MetricSpace X] {I : OffDiagPair X → Type v}
    (W : SubdivCellMetric X I) (a : X) (b : Bool) :
    exitCost W (.old a) b = 0 := rfl

@[simp]
private lemma exitCost_new {X : Type u} [MetricSpace X] {I : OffDiagPair X → Type v}
    (W : SubdivCellMetric X I) (e : OffDiagPair X) (i : I e) (b : Bool) :
    exitCost W (.new e i) b = W.cellWeight e (Sum.inr i) (Sum.inl b) := rfl

private noncomputable def anchorDist {X : Type u} [MetricSpace X] {I : OffDiagPair X → Type v}
    (W : SubdivCellMetric X I) (x y : SubdivVertex X I) : ℝ :=
  min
    (min (exitCost W x false + dist (anchorX x false) (anchorX y false) + exitCost W y false)
         (exitCost W x false + dist (anchorX x false) (anchorX y true) + exitCost W y true))
    (min (exitCost W x true + dist (anchorX x true) (anchorX y false) + exitCost W y false)
         (exitCost W x true + dist (anchorX x true) (anchorX y true) + exitCost W y true))

private lemma anchorDist_def {X : Type u} [MetricSpace X] {I : OffDiagPair X → Type v}
    (W : SubdivCellMetric X I) (x y : SubdivVertex X I) :
    anchorDist W x y =
      min
        (min (exitCost W x false + dist (anchorX x false) (anchorX y false) + exitCost W y false)
             (exitCost W x false + dist (anchorX x false) (anchorX y true) + exitCost W y true))
        (min (exitCost W x true + dist (anchorX x true) (anchorX y false) + exitCost W y false)
             (exitCost W x true + dist (anchorX x true) (anchorX y true) +
               exitCost W y true)) := rfl

private noncomputable def explicitSubdivDist {X : Type u} [MetricSpace X]
    {I : OffDiagPair X → Type v} (W : SubdivCellMetric X I) :
    SubdivVertex X I → SubdivVertex X I → ℝ
  | .new e i, .new e' j =>
    @dite ℝ (e = e') (Classical.propDecidable _)
      (fun h ↦ W.cellWeight e (Sum.inr i) (Sum.inr (h ▸ j)))
      (fun _ ↦ anchorDist W (.new e i) (.new e' j))
  | x, y => anchorDist W x y

@[simp]
private lemma explicitSubdivDist_old_left {X : Type u} [MetricSpace X]
    {I : OffDiagPair X → Type v} (W : SubdivCellMetric X I) (a : X) (y : SubdivVertex X I) :
    explicitSubdivDist W (.old a) y = anchorDist W (.old a) y := rfl

@[simp]
private lemma explicitSubdivDist_old_right {X : Type u} [MetricSpace X]
    {I : OffDiagPair X → Type v} (W : SubdivCellMetric X I) (x : SubdivVertex X I) (b : X) :
    explicitSubdivDist W x (.old b) = anchorDist W x (.old b) := by
  cases x <;> rfl

@[simp]
private lemma explicitSubdivDist_new_new_self {X : Type u} [MetricSpace X]
    {I : OffDiagPair X → Type v} (W : SubdivCellMetric X I) (e : OffDiagPair X) (i j : I e) :
    explicitSubdivDist W (.new e i) (.new e j) = W.cellWeight e (Sum.inr i) (Sum.inr j) := by
  classical
  simp [explicitSubdivDist]

@[simp]
private lemma explicitSubdivDist_new_new_of_ne {X : Type u} [MetricSpace X]
    {I : OffDiagPair X → Type v} (W : SubdivCellMetric X I) {e e' : OffDiagPair X}
    (h : e ≠ e') (i : I e) (j : I e') :
    explicitSubdivDist W (.new e i) (.new e' j) =
      anchorDist W (.new e i) (.new e' j) := by
  classical
  simp [explicitSubdivDist, h]

private lemma anchorDist_le_branch {X : Type u} [MetricSpace X] {I : OffDiagPair X → Type v}
    (W : SubdivCellMetric X I) (x y : SubdivVertex X I) (p q : Bool) :
    anchorDist W x y ≤ exitCost W x p + dist (anchorX x p) (anchorX y q) + exitCost W y q := by
  rw [anchorDist_def]
  cases p <;> cases q
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private lemma exists_anchorDist_branch {X : Type u} [MetricSpace X]
    {I : OffDiagPair X → Type v} (W : SubdivCellMetric X I) (x y : SubdivVertex X I) :
    ∃ p q : Bool,
      anchorDist W x y = exitCost W x p + dist (anchorX x p) (anchorX y q) + exitCost W y q := by
  rw [anchorDist_def]
  rcases min_cases
    (min (exitCost W x false + dist (anchorX x false) (anchorX y false) + exitCost W y false)
         (exitCost W x false + dist (anchorX x false) (anchorX y true) + exitCost W y true))
    (min (exitCost W x true + dist (anchorX x true) (anchorX y false) + exitCost W y false)
         (exitCost W x true + dist (anchorX x true) (anchorX y true) + exitCost W y true))
    with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · rcases min_cases
      (exitCost W x false + dist (anchorX x false) (anchorX y false) + exitCost W y false)
      (exitCost W x false + dist (anchorX x false) (anchorX y true) + exitCost W y true)
      with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h']
    · exact ⟨false, false, rfl⟩
    · exact ⟨false, true, rfl⟩
  · rcases min_cases
      (exitCost W x true + dist (anchorX x true) (anchorX y false) + exitCost W y false)
      (exitCost W x true + dist (anchorX x true) (anchorX y true) + exitCost W y true)
      with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h']
    · exact ⟨true, false, rfl⟩
    · exact ⟨true, true, rfl⟩

private lemma cellWeight_inl_eq_dist' {X : Type u} [MetricSpace X]
    {I : OffDiagPair X → Type v} (W : SubdivCellMetric X I) (e : OffDiagPair X) (i : I e)
    (p q : Bool) :
    W.cellWeight e (Sum.inl p) (Sum.inl q) =
      dist (anchorX (.new e i) p) (anchorX (.new e i) q) := by
  cases p <;> cases q
  · simp [W.cellWeight_self]
  · simpa using W.cellWeight_base e
  · rw [W.cellWeight_symm, dist_comm]
    simpa using W.cellWeight_base e
  · simp [W.cellWeight_self]

private lemma dist_anchorX_le_exitCost_add {X : Type u} [MetricSpace X]
    {I : OffDiagPair X → Type v} (W : SubdivCellMetric X I) (y : SubdivVertex X I) (q₁ q₂ : Bool) :
    dist (anchorX y q₁) (anchorX y q₂) ≤ exitCost W y q₁ + exitCost W y q₂ := by
  rcases y with b | ⟨e, j⟩
  · simp
  · rw [← cellWeight_inl_eq_dist' W e j q₁ q₂]
    calc
      W.cellWeight e (Sum.inl q₁) (Sum.inl q₂)
        ≤ W.cellWeight e (Sum.inl q₁) (Sum.inr j) +
            W.cellWeight e (Sum.inr j) (Sum.inl q₂) :=
          W.cellWeight_triangle e (Sum.inl q₁) (Sum.inr j) (Sum.inl q₂)
      _ = exitCost W (.new e j) q₁ + exitCost W (.new e j) q₂ := by
          rw [W.cellWeight_symm e (Sum.inl q₁) (Sum.inr j), exitCost_new, exitCost_new]

private lemma explicitSubdivDist_le_anchorDist {X : Type u} [MetricSpace X]
    {I : OffDiagPair X → Type v} (W : SubdivCellMetric X I) (x y : SubdivVertex X I) :
    explicitSubdivDist W x y ≤ anchorDist W x y := by
  rcases x with a | ⟨e, i⟩ <;> rcases y with b | ⟨e', j⟩
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · by_cases h : e = e'
    · subst h
      rw [explicitSubdivDist_new_new_self]
      obtain ⟨p, q, hpq⟩ := exists_anchorDist_branch W (.new e i) (.new e j)
      have hanc : anchorX (.new e j) q = anchorX (.new e i) q := by cases q <;> rfl
      rw [hpq, hanc, ← cellWeight_inl_eq_dist' W e i p q]
      have h1 := W.cellWeight_triangle e (Sum.inr i) (Sum.inl p) (Sum.inr j)
      have h2 := W.cellWeight_triangle e (Sum.inl p) (Sum.inl q) (Sum.inr j)
      rw [W.cellWeight_symm e (Sum.inl q) (Sum.inr j)] at h2
      simp only [exitCost_new]
      linarith
    · rw [explicitSubdivDist_new_new_of_ne W h]

private lemma anchorDist_triangle {X : Type u} [MetricSpace X]
    {I : OffDiagPair X → Type v} (W : SubdivCellMetric X I) (x y z : SubdivVertex X I) :
    anchorDist W x z ≤ anchorDist W x y + anchorDist W y z := by
  obtain ⟨p, q₁, hxy⟩ := exists_anchorDist_branch W x y
  obtain ⟨q₂, r, hyz⟩ := exists_anchorDist_branch W y z
  rw [hxy, hyz]
  have hxz := anchorDist_le_branch W x z p r
  have htri1 := dist_triangle (anchorX x p) (anchorX y q₁) (anchorX z r)
  have htri2 := dist_triangle (anchorX y q₁) (anchorX y q₂) (anchorX z r)
  have hy := dist_anchorX_le_exitCost_add W y q₁ q₂
  linarith

private lemma explicitSubdivDist_new_old_le {X : Type u} [MetricSpace X]
    {I : OffDiagPair X → Type v} (W : SubdivCellMetric X I) (e : OffDiagPair X) (i j : I e)
    (z : SubdivVertex X I) :
    explicitSubdivDist W (.new e i) z ≤
      W.cellWeight e (Sum.inr i) (Sum.inr j) + anchorDist W (.new e j) z := by
  obtain ⟨q, r, hjz⟩ := exists_anchorDist_branch W (.new e j) z
  refine (explicitSubdivDist_le_anchorDist W (.new e i) z).trans ?_
  rw [hjz]
  have hbr := anchorDist_le_branch W (.new e i) z q r
  have hanc : anchorX (.new e i) q = anchorX (.new e j) q := by
    cases q <;> rfl
  have hex : exitCost W (.new e i) q ≤
      W.cellWeight e (Sum.inr i) (Sum.inr j) + exitCost W (.new e j) q :=
    W.cellWeight_triangle e (Sum.inr i) (Sum.inr j) (Sum.inl q)
  rw [hanc] at hbr
  linarith

private lemma explicitSubdivDist_old_new_le {X : Type u} [MetricSpace X]
    {I : OffDiagPair X → Type v} (W : SubdivCellMetric X I) (x : SubdivVertex X I)
    (e : OffDiagPair X) (j k : I e) :
    explicitSubdivDist W x (.new e k) ≤
      anchorDist W x (.new e j) + W.cellWeight e (Sum.inr j) (Sum.inr k) := by
  obtain ⟨p, q, hxj⟩ := exists_anchorDist_branch W x (.new e j)
  refine (explicitSubdivDist_le_anchorDist W x (.new e k)).trans ?_
  rw [hxj]
  have hbr := anchorDist_le_branch W x (.new e k) p q
  have hanc : anchorX (.new e k) q = anchorX (.new e j) q := by
    cases q <;> rfl
  have hex : exitCost W (.new e k) q ≤
      exitCost W (.new e j) q + W.cellWeight e (Sum.inr j) (Sum.inr k) := by
    have htri := W.cellWeight_triangle e (Sum.inl q) (Sum.inr j) (Sum.inr k)
    rw [W.cellWeight_symm e (Sum.inl q) (Sum.inr k), W.cellWeight_symm e (Sum.inl q) (Sum.inr j)]
      at htri
    simp only [exitCost_new]
    linarith
  rw [hanc] at hbr
  linarith

private lemma explicitSubdivDist_triangle {X : Type u} [MetricSpace X]
    {I : OffDiagPair X → Type v} (W : SubdivCellMetric X I) (x y z : SubdivVertex X I) :
    explicitSubdivDist W x z ≤ explicitSubdivDist W x y + explicitSubdivDist W y z := by
  rcases x with a | ⟨e₁, i⟩ <;> rcases y with b | ⟨e₂, j⟩ <;> rcases z with c | ⟨e₃, k⟩
  · rw [explicitSubdivDist_old_left, explicitSubdivDist_old_left, explicitSubdivDist_old_left]
    exact anchorDist_triangle W (.old a) (.old b) (.old c)
  · rw [explicitSubdivDist_old_left, explicitSubdivDist_old_left, explicitSubdivDist_old_left]
    exact anchorDist_triangle W (.old a) (.old b) (.new e₃ k)
  · rw [explicitSubdivDist_old_left, explicitSubdivDist_old_left, explicitSubdivDist_old_right]
    exact anchorDist_triangle W (.old a) (.new e₂ j) (.old c)
  · by_cases h23 : e₂ = e₃
    · subst h23
      simpa using explicitSubdivDist_old_new_le W (.old a) e₂ j k
    · rw [explicitSubdivDist_new_new_of_ne W h23, explicitSubdivDist_old_left,
        explicitSubdivDist_old_left]
      exact anchorDist_triangle W (.old a) (.new e₂ j) (.new e₃ k)
  · rw [explicitSubdivDist_old_right, explicitSubdivDist_old_right, explicitSubdivDist_old_left]
    exact anchorDist_triangle W (.new e₁ i) (.old b) (.old c)
  · rw [explicitSubdivDist_old_right, explicitSubdivDist_old_left]
    exact (explicitSubdivDist_le_anchorDist W (.new e₁ i) (.new e₃ k)).trans
      (anchorDist_triangle W (.new e₁ i) (.old b) (.new e₃ k))
  · by_cases h12 : e₁ = e₂
    · subst h12
      simpa using explicitSubdivDist_new_old_le W e₁ i j (.old c)
    · rw [explicitSubdivDist_new_new_of_ne W h12, explicitSubdivDist_old_right,
        explicitSubdivDist_old_right]
      exact anchorDist_triangle W (.new e₁ i) (.new e₂ j) (.old c)
  · by_cases h12 : e₁ = e₂
    · subst h12
      by_cases h13 : e₁ = e₃
      · subst h13
        simpa using W.cellWeight_triangle e₁ (Sum.inr i) (Sum.inr j) (Sum.inr k)
      · have hle := explicitSubdivDist_new_old_le W e₁ i j (.new e₃ k)
        simpa [h13] using hle
    · by_cases h23 : e₂ = e₃
      · subst h23
        have hle := explicitSubdivDist_old_new_le W (.new e₁ i) e₂ j k
        simpa [h12] using hle
      · rw [explicitSubdivDist_new_new_of_ne W h12, explicitSubdivDist_new_new_of_ne W h23]
        exact (explicitSubdivDist_le_anchorDist W (.new e₁ i) (.new e₃ k)).trans
          (anchorDist_triangle W (.new e₁ i) (.new e₂ j) (.new e₃ k))

private lemma explicitSubdivDist_self {X : Type u} [MetricSpace X]
    {I : OffDiagPair X → Type v} (W : SubdivCellMetric X I) (x : SubdivVertex X I) :
    explicitSubdivDist W x x = 0 := by
  rcases x with a | ⟨e, i⟩
  · rw [explicitSubdivDist_old_left]
    exact le_antisymm
      ((anchorDist_le_branch W (.old a) (.old a) false false).trans_eq (by simp))
      (by rw [anchorDist_def]; simp)
  · simp [W.cellWeight_self]

private lemma explicitSubdivDist_adj_eq {X : Type u} [MetricSpace X]
    {I : OffDiagPair X → Type v} (W : SubdivCellMetric X I) {x y : SubdivVertex X I}
    (h : (subdivGraph X I).Adj x y) :
    explicitSubdivDist W x y = subdivWeight W x y := by
  rcases x with a | ⟨e, i⟩ <;> rcases y with b | ⟨e', j⟩
  · rw [explicitSubdivDist_old_left]
    exact le_antisymm
      ((anchorDist_le_branch W (.old a) (.old b) false false).trans_eq (by simp))
      (by rw [anchorDist_def]; simp)
  · rw [subdivGraph_adj_old_new] at h
    rcases (OffDiagPair.mem_iff_eq_fst_or_eq_snd e' a).mp h with rfl | rfl
    · refine le_antisymm ?_ ?_
      · exact (anchorDist_le_branch W (.old e'.fst) (.new e' j) false false).trans_eq
          (by simp [W.cellWeight_symm])
      · rw [explicitSubdivDist_old_left, anchorDist_def]
        simp only [exitCost_old, anchorX_old, anchorX_new_false, anchorX_new_true, exitCost_new,
          zero_add, dist_self, subdivWeight_old_new, toCellVertex_fst]
        have htri := W.cellWeight_triangle e' (Sum.inr j) (Sum.inl true) (Sum.inl false)
        rw [W.cellWeight_symm e' (Sum.inl true) (Sum.inl false), W.cellWeight_base e'] at htri
        rw [W.cellWeight_symm e' (Sum.inl false) (Sum.inr j)]
        exact le_min (le_min le_rfl (by linarith)) (le_min le_rfl (by linarith))
    · refine le_antisymm ?_ ?_
      · exact (anchorDist_le_branch W (.old e'.snd) (.new e' j) false true).trans_eq
          (by simp [W.cellWeight_symm])
      · rw [explicitSubdivDist_old_left, anchorDist_def]
        simp only [exitCost_old, anchorX_old, anchorX_new_false, anchorX_new_true, exitCost_new,
          zero_add, dist_self, subdivWeight_old_new, toCellVertex_snd]
        have htri := W.cellWeight_triangle e' (Sum.inr j) (Sum.inl false) (Sum.inl true)
        rw [W.cellWeight_base e', dist_comm] at htri
        rw [W.cellWeight_symm e' (Sum.inl true) (Sum.inr j)]
        exact le_min (le_min (by linarith) le_rfl) (le_min (by linarith) le_rfl)
  · rw [subdivGraph_adj_new_old] at h
    rcases (OffDiagPair.mem_iff_eq_fst_or_eq_snd e b).mp h with rfl | rfl
    · refine le_antisymm ?_ ?_
      · exact (anchorDist_le_branch W (.new e i) (.old e.fst) false false).trans_eq (by simp)
      · rw [explicitSubdivDist_old_right, anchorDist_def]
        simp only [exitCost_new, anchorX_new_false, anchorX_new_true, anchorX_old, exitCost_old,
          add_zero, dist_self, subdivWeight_new_old, toCellVertex_fst]
        have htri := W.cellWeight_triangle e (Sum.inr i) (Sum.inl true) (Sum.inl false)
        rw [W.cellWeight_symm e (Sum.inl true) (Sum.inl false), W.cellWeight_base e, dist_comm]
          at htri
        exact le_min (le_min le_rfl le_rfl) (le_min (by linarith) (by linarith))
    · refine le_antisymm ?_ ?_
      · exact (anchorDist_le_branch W (.new e i) (.old e.snd) true false).trans_eq (by simp)
      · rw [explicitSubdivDist_old_right, anchorDist_def]
        simp only [exitCost_new, anchorX_new_false, anchorX_new_true, anchorX_old, exitCost_old,
          add_zero, dist_self, subdivWeight_new_old, toCellVertex_snd]
        have htri := W.cellWeight_triangle e (Sum.inr i) (Sum.inl false) (Sum.inl true)
        rw [W.cellWeight_base e] at htri
        exact le_min (le_min (by linarith) (by linarith)) (le_min le_rfl le_rfl)
  · obtain ⟨rfl, _⟩ := h
    simp

private lemma explicitSubdivDist_le_walk_weight {X : Type u} [MetricSpace X]
    {I : OffDiagPair X → Type v} (W : SubdivCellMetric X I) :
    ∀ {x y : SubdivVertex X I} (p : (subdivGraph X I).Walk x y),
      explicitSubdivDist W x y ≤ p.weight (subdivWeight W)
  | x, _, .nil => by simp [explicitSubdivDist_self W x]
  | x, z, .cons (v := v) hadj q => by
    rw [SimpleGraph.Walk.weight_cons, ← explicitSubdivDist_adj_eq W hadj]
    linarith [explicitSubdivDist_triangle W x v z, explicitSubdivDist_le_walk_weight W q]

private lemma exists_walk_old_old {X : Type u} [MetricSpace X]
    (I : OffDiagPair X → Type v) (W : SubdivCellMetric X I) (a b : X) :
    ∃ p : (subdivGraph X I).Walk (.old a) (.old b),
      p.weight (subdivWeight W) = dist a b := by
  by_cases hab : a = b
  · subst hab
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  · exact ⟨SimpleGraph.Walk.cons ((subdivGraph_adj_old_old I a b).mpr hab) SimpleGraph.Walk.nil,
      by simp⟩

private lemma exists_walk_new_old_anchor {X : Type u} [MetricSpace X]
    (I : OffDiagPair X → Type v) (W : SubdivCellMetric X I) (e : OffDiagPair X) (i : I e)
    (q : Bool) (b : X) :
    ∃ p : (subdivGraph X I).Walk (.new e i) (.old b),
      p.weight (subdivWeight W) =
        exitCost W (.new e i) q + dist (anchorX (.new e i) q) b := by
  set a : X := anchorX (.new e i) q
  have ha_mem : a ∈ e.1 := by
    cases q
    · exact e.fst_mem
    · exact e.snd_mem
  have hadj1 : (subdivGraph X I).Adj (.new e i) (.old a) :=
    (subdivGraph_adj_new_old I e i a).mpr ha_mem
  have hw1 : subdivWeight W (.new e i) (.old a) = exitCost W (.new e i) q := by
    cases q <;> simp [a]
  obtain ⟨p2, hp2⟩ := exists_walk_old_old I W a b
  refine ⟨SimpleGraph.Walk.cons hadj1 p2, ?_⟩
  rw [SimpleGraph.Walk.weight_cons, hw1, hp2]

private lemma exists_walk_weight_eq_explicitSubdivDist {X : Type u} [MetricSpace X]
    (I : OffDiagPair X → Type v) (W : SubdivCellMetric X I) (x y : SubdivVertex X I) :
    ∃ p : (subdivGraph X I).Walk x y,
      p.weight (subdivWeight W) = explicitSubdivDist W x y := by
  rcases x with a | ⟨e, i⟩ <;> rcases y with b | ⟨e', j⟩
  · obtain ⟨p, hp⟩ := exists_walk_old_old I W a b
    refine ⟨p, hp.trans ?_⟩
    rw [explicitSubdivDist_old_left]
    exact le_antisymm
      (by rw [anchorDist_def]; simp)
      ((anchorDist_le_branch W (.old a) (.old b) false false).trans_eq (by simp))
  · obtain ⟨p, q, hpq⟩ := exists_anchorDist_branch W (.old a) (.new e' j)
    obtain ⟨p', hp'⟩ := exists_walk_new_old_anchor I W e' j q a
    refine ⟨p'.reverse, ?_⟩
    rw [p'.weight_reverse (subdivWeight_symm W), hp', explicitSubdivDist_old_left, hpq]
    simp only [anchorX_old, exitCost_old, zero_add]
    rw [dist_comm, add_comm]
  · obtain ⟨p, q, hpq⟩ := exists_anchorDist_branch W (.new e i) (.old b)
    obtain ⟨p', hp'⟩ := exists_walk_new_old_anchor I W e i p b
    refine ⟨p', ?_⟩
    rw [hp', explicitSubdivDist_old_right, hpq]
    simp only [anchorX_old, exitCost_old, add_zero]
  · by_cases hee' : e = e'
    · subst hee'
      by_cases hij : i = j
      · subst hij
        exact ⟨SimpleGraph.Walk.nil, by simp [W.cellWeight_self]⟩
      · have hadj : (subdivGraph X I).Adj (.new e i) (.new e j) := ⟨rfl, hij⟩
        exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp⟩
    · obtain ⟨p, q, hpq⟩ := exists_anchorDist_branch W (.new e i) (.new e' j)
      obtain ⟨p1, hp1⟩ :=
        exists_walk_new_old_anchor I W e i p (anchorX (.new e' j) q)
      obtain ⟨p2, hp2⟩ :=
        exists_walk_new_old_anchor I W e' j q (anchorX (.new e' j) q)
      refine ⟨p1.append p2.reverse, ?_⟩
      rw [SimpleGraph.Walk.weight_append, p2.weight_reverse (subdivWeight_symm W), hp1, hp2,
        explicitSubdivDist_new_new_of_ne W hee', hpq]
      simp only [dist_self, add_zero, add_assoc]

private lemma canonicalProjDist_subdiv_eq {X : Type u} [MetricSpace X]
    (I : OffDiagPair X → Type v) (W : SubdivCellMetric X I) (x y : SubdivVertex X I) :
    canonicalProjDist (subdivGraph X I) (subdivWeight W) x y = explicitSubdivDist W x y := by
  have hw_nonneg : ∀ ⦃a b : SubdivVertex X I⦄,
      (subdivGraph X I).Adj a b → 0 ≤ subdivWeight W a b :=
    fun a b _ ↦ subdivWeight_nonneg W a b
  rw [canonicalProjDist_eq_weightedDist hw_nonneg, SimpleGraph.weightedDist_def]
  obtain ⟨p₀, hp₀⟩ := exists_walk_weight_eq_explicitSubdivDist I W x y
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact p.weight_nonneg hw_nonneg⟩ ⟨p₀, hp₀⟩
  · refine le_csInf ⟨explicitSubdivDist W x y, p₀, hp₀⟩ ?_
    rintro _ ⟨p, rfl⟩
    exact explicitSubdivDist_le_walk_weight W p

/-- The canonical projection $\pi$ on the subdivision graph `subdivGraph X I` preserves the
weights of all edges. -/
theorem subdiv_preservesEdgeWeights {X : Type u} [MetricSpace X]
    (I : OffDiagPair X → Type v) (W : SubdivCellMetric X I) :
    PreservesEdgeWeights (subdivGraph X I) (subdivWeight W) := by
  intro x y hadj
  rw [canonicalProjDist_subdiv_eq, explicitSubdivDist_adj_eq W hadj]

/-- Distance in `SubdivSpace` between two original points `old a` and `old b` equals
`dist a b` in `X`. -/
@[simp]
theorem subdiv_dist_old_old {X : Type u} [MetricSpace X]
    (I : OffDiagPair X → Type v) (W : SubdivCellMetric X I) (a b : X) :
    canonicalProjDist (subdivGraph X I) (subdivWeight W) (.old a) (.old b) = dist a b := by
  rw [canonicalProjDist_subdiv_eq, explicitSubdivDist_old_left, anchorDist_def]
  simp

/-- Distance in `SubdivSpace` between two added vertices `new e i` and `new e j` in the same
cell `e` equals `W.cellWeight e (Sum.inr i) (Sum.inr j)`. -/
@[simp]
theorem subdiv_dist_new_new_of_eq {X : Type u} [MetricSpace X]
    (I : OffDiagPair X → Type v) (W : SubdivCellMetric X I) (e : OffDiagPair X) (i j : I e) :
    canonicalProjDist (subdivGraph X I) (subdivWeight W) (.new e i) (.new e j) =
      W.cellWeight e (Sum.inr i) (Sum.inr j) := by
  rw [canonicalProjDist_subdiv_eq, explicitSubdivDist_new_new_self]

/-- Distance in `SubdivSpace` between `new e i` and `old a` when `a ∈ e.1` equals the edge
weight `subdivWeight W (.new e i) (.old a)`. -/
theorem subdiv_dist_new_old_of_mem {X : Type u} [MetricSpace X]
    (I : OffDiagPair X → Type v) (W : SubdivCellMetric X I) {e : OffDiagPair X} (i : I e)
    {a : X} (ha : a ∈ e.1) :
    canonicalProjDist (subdivGraph X I) (subdivWeight W) (.new e i) (.old a) =
      subdivWeight W (.new e i) (.old a) :=
  (subdiv_preservesEdgeWeights I W ((subdivGraph_adj_new_old I e i a).mpr ha)).symm

private lemma anchorDist_new_old_eq {X : Type u} [MetricSpace X]
    (I : OffDiagPair X → Type v) (W : SubdivCellMetric X I) (e : OffDiagPair X) (i : I e)
    (b : X) :
    anchorDist W (.new e i) (.old b) =
      min
        (subdivWeight W (.new e i) (.old e.fst) + dist e.fst b)
        (subdivWeight W (.new e i) (.old e.snd) + dist e.snd b) := by
  rw [anchorDist_def]
  simp [min_self]

/-- Distance in the subdivision canonical projection from an added vertex `new e i` (with
$e = \{u, v\}$) to any original point `old u'` equals the minimal length of the two walks
$[x, u, u']$ and $[x, v, u']$. -/
theorem subdiv_dist_new_old {X : Type u} [MetricSpace X]
    (I : OffDiagPair X → Type v) (W : SubdivCellMetric X I)
    {e : OffDiagPair X} (i : I e) {u v u' : X} (hu : u ∈ e.1) (hv : v ∈ e.1)
    (huv : u ≠ v) :
    canonicalProjDist (subdivGraph X I) (subdivWeight W) (.new e i) (.old u') =
      min
        (subdivWeight W (.new e i) (.old u) + dist u u')
        (subdivWeight W (.new e i) (.old v) + dist v u') := by
  rw [canonicalProjDist_subdiv_eq, explicitSubdivDist_old_right, anchorDist_new_old_eq]
  rcases OffDiagPair.eq_fst_or_eq_snd_of_mem hu hv huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact min_comm _ _

/-- Distance in the subdivision canonical projection between added vertices `new e i` and
`new e' j` belonging to distinct pairs $e = \{u, v\} \ne e' = \{u', v'\}$ equals the minimal
length of the four walks $[x, u, u', y]$, $[x, u, v', y]$, $[x, v, u', y]$, and
$[x, v, v', y]$. -/
theorem subdiv_dist_new_new_of_ne {X : Type u} [MetricSpace X]
    (I : OffDiagPair X → Type v) (W : SubdivCellMetric X I)
    {e e' : OffDiagPair X} (hee' : e ≠ e') (i : I e) (j : I e')
    {u v u' v' : X} (hu : u ∈ e.1) (hv : v ∈ e.1) (huv : u ≠ v)
    (hu' : u' ∈ e'.1) (hv' : v' ∈ e'.1) (hu'v' : u' ≠ v') :
    canonicalProjDist (subdivGraph X I) (subdivWeight W) (.new e i) (.new e' j) =
      min
        (min
          (subdivWeight W (.new e i) (.old u) + dist u u' +
            subdivWeight W (.old u') (.new e' j))
          (subdivWeight W (.new e i) (.old u) + dist u v' +
            subdivWeight W (.old v') (.new e' j)))
        (min
          (subdivWeight W (.new e i) (.old v) + dist v u' +
            subdivWeight W (.old u') (.new e' j))
          (subdivWeight W (.new e i) (.old v) + dist v v' +
            subdivWeight W (.old v') (.new e' j))) := by
  rw [canonicalProjDist_subdiv_eq, explicitSubdivDist_new_new_of_ne W hee', anchorDist_def]
  rcases OffDiagPair.eq_fst_or_eq_snd_of_mem hu hv huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases OffDiagPair.eq_fst_or_eq_snd_of_mem hu' hv' hu'v' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [W.cellWeight_symm]
  · simp only [exitCost_new, anchorX_new_false, anchorX_new_true, subdivWeight_new_old,
      subdivWeight_old_new, toCellVertex_fst, toCellVertex_snd, W.cellWeight_symm]
    congr 1 <;> exact min_comm _ _
  · simp only [exitCost_new, anchorX_new_false, anchorX_new_true, subdivWeight_new_old,
      subdivWeight_old_new, toCellVertex_fst, toCellVertex_snd, W.cellWeight_symm]
    exact min_comm _ _
  · simp only [exitCost_new, anchorX_new_false, anchorX_new_true, subdivWeight_new_old,
      subdivWeight_old_new, toCellVertex_fst, toCellVertex_snd, W.cellWeight_symm]
    rw [min_comm]
    congr 1 <;> exact min_comm _ _

end MetricSubdivision

end Papers.arxiv_2302_12865
