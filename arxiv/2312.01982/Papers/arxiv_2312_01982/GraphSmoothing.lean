module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Curry, Washington Mio, Tom Needham,
   Osman Berat Okutan, Florian Russold, "Stability and Approximations for Decorated Reeb
   Spaces", arXiv:2312.01982, https://arxiv.org/abs/2312.01982. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_01982/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2312_01982.BarcodeStability
public import Papers.arxiv_2312_01982.GraphAlgorithm
public import Papers.arxiv_2312_01982.MetricFields
public import Papers.arxiv_2312_01982.PersistenceSlice

import Mathlib.Tactic

/-!
# Discrete Graph Reeb Smoothings, Representative Sensitivity, and Stability

Formalization of Section 4.3 of Curry, Mio, Needham, Okutan, and Russold, *Stability and
Approximations for Decorated Reeb Spaces* (`arXiv:2312.01982`), in Lean with standard axioms:

* **Reeb smoothing & quotient graph** (Def. 27, , L611–617):
  `graphSmoothingRel`, `graphSmoothingSetoid`, `GraphSmoothingVertex`,
  `graphSmoothingQuotientMap`, `graphSmoothingGraph`, `connected_graphSmoothingGraph`,
  `defaultSmoothingRep`, `GraphSmoothingRepSpace`, `graphSmoothingBarcodeDecoration`.
* **Sensitivity & injective preservation** (Remark 28, L619–621; L634–637):
  `abs_graphReebRadius_sub_le_of_smoothingRel`, `abs_dist_graphSmoothingRep_sub_le`,
  `graphSmoothingRep_sensitivity_counterexample`, `equiv_graphSmoothingVertex_of_injective`,
  `iso_graphSmoothingGraph_of_injective`, `iso_graphSmoothingGraph_zero_of_injective`.
* **Smoothing stability & benchmark** (Prop. 31, ,
  L652–664): `graphSmoothingCorrespondence`, `isFieldCorrespondence_graphSmoothing`,
  `fieldGHDist_graphSmoothing_le`, and `fin4_graphSmoothing_benchmark` over
  $\mathrm{ModuleCat}(\mathbb{Z}/2\mathbb{Z})$.

## Formalization Notes (`socg_submission.tex`)

* Remark 28 (lines 619–621): claims changing representatives alters $d_g^\varepsilon$ by at most
  $\varepsilon$. Because $d_g([v], [w]) = 2 \max(\rho_g(v, w), \rho_g(w, v))$ has factor $2$,
  changing representatives alters $\rho_g$ by at most $\varepsilon$
  (`abs_graphReebRadius_sub_le_of_smoothingRel`) and $d_g^\varepsilon$ by at most $2\varepsilon$
  (`abs_dist_graphSmoothingRep_sub_le`), which is sharp on `3 — 0 — 1 — 2` with
  $g(0)=g(2)=0, g(1)=-1, g(3)=1/2, \varepsilon=1$ (`graphSmoothingRep_sensitivity_counterexample`,
  $|1 - 3| = 2 > 1$).
* Definition 27 & Proposition 31 proof (lines 612, 657, 660): line 612 writes $f(v) = f(w)$ for
  $g(v) = g(w)$; line 660 writes $|d_g - d_h| \le 2\delta$ and $2\delta + 4\varepsilon$ (line 657
  writes $(\delta + 2\varepsilon, 0, (2\delta + \varepsilon)/\lambda)$), whereas true metric
  distortion is $4\delta + 2\varepsilon$, giving a
  $(2\delta + \varepsilon, (2\delta + \varepsilon)/\lambda)$-correspondence
  (`isFieldCorrespondence_graphSmoothing`); Prop. 31 (`fieldGHDist_graphSmoothing_le`) stands.
-/

public section

open CategoryTheory Filter Function Set
open scoped NNReal ENNReal

universe u v v₁ w₁

namespace Papers.arxiv_2312_01982

attribute [local instance] MetricField.instMetricSpace
/-! ### 1. Smoothing Relation, Radius Sensitivity, Quotient Graph, and Connectedness -/

section GraphSmoothingQuotient

private lemma abs_max_sub_max_le {a₁ a₂ b₁ b₂ Δ : ℝ}
    (ha : |a₁ - b₁| ≤ Δ) (hb : |a₂ - b₂| ≤ Δ) : |max a₁ a₂ - max b₁ b₂| ≤ Δ := by
  rcases abs_le.mp ha with ⟨ha₁, ha₂⟩; rcases abs_le.mp hb with ⟨hb₁, hb₂⟩
  rcases le_total a₁ a₂ with h₁ | h₁ <;> rcases le_total b₁ b₂ with h₂ | h₂
  · rw [max_eq_right h₁, max_eq_right h₂]; exact abs_le.mpr ⟨hb₁, hb₂⟩
  · rw [max_eq_right h₁, max_eq_left h₂]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [max_eq_left h₁, max_eq_right h₂]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [max_eq_left h₁, max_eq_left h₂]; exact abs_le.mpr ⟨ha₁, ha₂⟩

private lemma exists_walk_walkReebCost_lt {V : Type u} {G : SimpleGraph V} (hG : G.Connected)
    {M : Type v} [PseudoMetricSpace M] (g : V → M) {v w : V} {r : ℝ}
    (hr : graphReebRadius G g v w < r) : ∃ p : G.Walk v w, walkReebCost g p < r := by
  by_contra! hle; exact not_le_of_gt hr ((le_graphReebRadius_iff hG g).mpr hle)

variable {V : Type u} {G : SimpleGraph V} {M : Type v} [PseudoMetricSpace M]

/-- The $\varepsilon$-smoothing relation: `g v = g w` and `graphReebRadius G g v w ≤ ε`. -/
def graphSmoothingRel (G : SimpleGraph V) (g : V → M) (ε : ℝ) (v w : V) : Prop :=
  g v = g w ∧ graphReebRadius G g v w ≤ ε

/-- Unfolding equation for `graphSmoothingRel`. -/
theorem graphSmoothingRel_def (G : SimpleGraph V) (g : V → M) (ε : ℝ) (v w : V) :
    graphSmoothingRel G g ε v w = (g v = g w ∧ graphReebRadius G g v w ≤ ε) := by rfl

/-- Characterization of `graphSmoothingRel G g ε v w`. -/
@[simp, grind =]
theorem graphSmoothingRel_iff {G : SimpleGraph V} {g : V → M} {ε : ℝ} {v w : V} :
    graphSmoothingRel G g ε v w ↔ g v = g w ∧ graphReebRadius G g v w ≤ ε := by rfl

/-- Reflexivity of `graphSmoothingRel` when `0 ≤ ε`. -/
theorem graphSmoothingRel_refl (G : SimpleGraph V) (g : V → M) {ε : ℝ} (hε : 0 ≤ ε) (v : V) :
    graphSmoothingRel G g ε v v := ⟨rfl, by simpa using hε⟩

/-- Symmetry of `graphSmoothingRel`, using fiber symmetry `graphReebRadius_symm_of_eq`. -/
theorem graphSmoothingRel_symm (G : SimpleGraph V) (g : V → M) {ε : ℝ} {v w : V}
    (h : graphSmoothingRel G g ε v w) : graphSmoothingRel G g ε w v :=
  ⟨h.1.symm, by rw [graphReebRadius_symm_of_eq g h.1]; exact h.2⟩

/-- Transitivity of `graphSmoothingRel` on a connected graph. -/
theorem graphSmoothingRel_trans (hG : G.Connected) (g : V → M) {ε : ℝ} {u v w : V}
    (huv : graphSmoothingRel G g ε u v) (hvw : graphSmoothingRel G g ε v w) :
    graphSmoothingRel G g ε u w := by
  refine ⟨huv.1.trans hvw.1, le_of_forall_pos_le_add fun η hη ↦ ?_⟩
  obtain ⟨p, hp⟩ := exists_walk_walkReebCost_lt hG g (lt_add_of_le_of_pos huv.2 hη)
  obtain ⟨q, hq⟩ := exists_walk_walkReebCost_lt hG g (lt_add_of_le_of_pos hvw.2 hη)
  calc graphReebRadius G g u w ≤ walkReebCost g (p.append q) :=
        graphReebRadius_le_walkReebCost g (p.append q)
    _ = max (walkReebCost g p) (walkReebCost g q) := walkReebCost_append_eq_max_of_eq g p q huv.1
    _ ≤ ε + η := max_le hp.le hq.le

/-- One-sided sensitivity of `graphReebRadius` under `graphSmoothingRel`:
`graphReebRadius G g u w ≤ graphReebRadius G g u' w' + ε`. -/
theorem graphReebRadius_le_add_of_smoothingRel (hG : G.Connected) (g : V → M) {ε : ℝ}
    {u u' w w' : V} (hu : graphSmoothingRel G g ε u u') (hw : graphSmoothingRel G g ε w w') :
    graphReebRadius G g u w ≤ graphReebRadius G g u' w' + ε := by
  have hw'w : graphReebRadius G g w' w ≤ ε := by
    rw [graphReebRadius_symm_of_eq g hw.1]; exact hw.2
  rw [← sub_le_iff_le_add, le_graphReebRadius_iff hG g]
  intro p; rw [sub_le_iff_le_add]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨α, hα⟩ := exists_walk_walkReebCost_lt hG g (lt_add_of_le_of_pos hu.2 hη)
  obtain ⟨β, hβ⟩ := exists_walk_walkReebCost_lt hG g (lt_add_of_le_of_pos hw'w hη)
  have hp_nn : 0 ≤ walkReebCost g p := walkReebCost_nonneg g p
  have hwalk : walkReebCost g (α.append (p.append β)) ≤ walkReebCost g p + (ε + η) := by
    rw [walkReebCost_append_eq_max_of_eq g α (p.append β) hu.1]
    exact max_le (by linarith) ((walkReebCost_append_le g p β).trans (by linarith))
  exact (graphReebRadius_le_walkReebCost g (α.append (p.append β))).trans (by linarith)

/-- Two-sided sensitivity of `graphReebRadius` under `graphSmoothingRel`:
`|graphReebRadius G g u w - graphReebRadius G g u' w'| ≤ ε`. -/
theorem abs_graphReebRadius_sub_le_of_smoothingRel (hG : G.Connected) (g : V → M) {ε : ℝ}
    {u u' w w' : V} (hu : graphSmoothingRel G g ε u u') (hw : graphSmoothingRel G g ε w w') :
    |graphReebRadius G g u w - graphReebRadius G g u' w'| ≤ ε := by
  have h1 := graphReebRadius_le_add_of_smoothingRel hG g hu hw
  have h2 := graphReebRadius_le_add_of_smoothingRel hG g
    (graphSmoothingRel_symm G g hu) (graphSmoothingRel_symm G g hw)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Setoid on `V` defining the $\varepsilon$-smoothing equivalence classes of `g : V → M`. -/
def graphSmoothingSetoid (hG : G.Connected) (g : V → M) {ε : ℝ} (hε : 0 ≤ ε) : Setoid V where
  r := graphSmoothingRel G g ε
  iseqv := ⟨graphSmoothingRel_refl G g hε, fun h ↦ graphSmoothingRel_symm G g h,
    fun huv hvw ↦ graphSmoothingRel_trans hG g huv hvw⟩

/-- Unfolding characterization of `graphSmoothingSetoid`. -/
@[simp]
theorem graphSmoothingSetoid_rel_iff (hG : G.Connected) (g : V → M) {ε : ℝ} (hε : 0 ≤ ε)
    {v w : V} : (graphSmoothingSetoid hG g hε).r v w ↔ graphSmoothingRel G g ε v w := by rfl

/-- Vertex set $V_g^\varepsilon$ of the $\varepsilon$-smoothed Reeb graph of `g : V → M`. -/
def GraphSmoothingVertex (hG : G.Connected) (g : V → M) {ε : ℝ} (hε : 0 ≤ ε) : Type u :=
  Quotient (graphSmoothingSetoid hG g hε)

/-- Quotient projection $\pi_g^\varepsilon : V \to V_g^\varepsilon$. -/
def graphSmoothingQuotientMap (hG : G.Connected) (g : V → M) {ε : ℝ} (hε : 0 ≤ ε) (v : V) :
    GraphSmoothingVertex hG g hε := Quotient.mk (graphSmoothingSetoid hG g hε) v

/-- Induction principle on `GraphSmoothingVertex hG g hε` via `graphSmoothingQuotientMap`. -/
theorem graphSmoothingVertex_ind {hG : G.Connected} {g : V → M} {ε : ℝ} {hε : 0 ≤ ε}
    {P : GraphSmoothingVertex hG g hε → Prop}
    (h : ∀ v : V, P (graphSmoothingQuotientMap hG g hε v))
    (q : GraphSmoothingVertex hG g hε) : P q := Quotient.ind h q

/-- Equality of classes in `GraphSmoothingVertex` holds iff `graphSmoothingRel` holds. -/
@[simp, grind =]
theorem graphSmoothingQuotientMap_eq_iff {hG : G.Connected} {g : V → M} {ε : ℝ} {hε : 0 ≤ ε}
    {v w : V} :
    graphSmoothingQuotientMap hG g hε v = graphSmoothingQuotientMap hG g hε w ↔
      graphSmoothingRel G g ε v w := by exact Quotient.eq

section VertexQuotient

variable (hG : G.Connected) (g : V → M) {ε : ℝ} (hε : 0 ≤ ε)

/-- Surjectivity of `graphSmoothingQuotientMap`. -/
theorem surjective_graphSmoothingQuotientMap :
    Function.Surjective (graphSmoothingQuotientMap hG g hε) := Quotient.mk_surjective

/-- Map `GraphSmoothingVertex hG g hε → M` induced by `g` on smoothing equivalence classes. -/
def graphSmoothingInducedMap : GraphSmoothingVertex hG g hε → M := Quotient.lift g fun _ _ h ↦ h.1

/-- Evaluating `graphSmoothingInducedMap` at `π_g^ε(v)` recovers `g v`. -/
@[simp, grind =]
theorem graphSmoothingInducedMap_quotientMap (v : V) :
    graphSmoothingInducedMap hG g hε (graphSmoothingQuotientMap hG g hε v) = g v := by rfl

/-- Nonemptiness of `GraphSmoothingVertex` inherited from `hG.nonempty`. -/
instance instNonemptyGraphSmoothingVertex : Nonempty (GraphSmoothingVertex hG g hε) :=
  hG.nonempty.map (graphSmoothingQuotientMap hG g hε)

/-- Finiteness of `GraphSmoothingVertex` when `V` is finite. -/
instance instFiniteGraphSmoothingVertex [Finite V] : Finite (GraphSmoothingVertex hG g hε) :=
  Quotient.finite (graphSmoothingSetoid hG g hε)

/-- The $\varepsilon$-smoothed Reeb graph $R_g^\varepsilon$ whose edges connect distinct quotient
classes containing adjacent vertices in `G`. -/
def graphSmoothingGraph : SimpleGraph (GraphSmoothingVertex hG g hε) where
  Adj q₁ q₂ := q₁ ≠ q₂ ∧ ∃ v w : V, graphSmoothingQuotientMap hG g hε v = q₁ ∧
    graphSmoothingQuotientMap hG g hε w = q₂ ∧ G.Adj v w
  symm := ⟨fun _ _ ⟨hne, v, w, hv, hw, hadj⟩ ↦ ⟨hne.symm, w, v, hw, hv, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `graphSmoothingGraph`. -/
@[simp, grind =]
theorem graphSmoothingGraph_adj_iff (q₁ q₂ : GraphSmoothingVertex hG g hε) :
    (graphSmoothingGraph hG g hε).Adj q₁ q₂ ↔ q₁ ≠ q₂ ∧ ∃ v w : V,
      graphSmoothingQuotientMap hG g hε v = q₁ ∧
      graphSmoothingQuotientMap hG g hε w = q₂ ∧ G.Adj v w := by rfl

/-- Adjacent vertices with distinct smoothing classes are adjacent in `graphSmoothingGraph`. -/
theorem graphSmoothingGraph_adj_of_adj {v w : V} (hadj : G.Adj v w)
    (hne : graphSmoothingQuotientMap hG g hε v ≠ graphSmoothingQuotientMap hG g hε w) :
    (graphSmoothingGraph hG g hε).Adj
      (graphSmoothingQuotientMap hG g hε v) (graphSmoothingQuotientMap hG g hε w) :=
  ⟨hne, v, w, rfl, rfl, hadj⟩

/-- The $\varepsilon$-smoothed Reeb graph of a connected graph `G` is connected. -/
theorem connected_graphSmoothingGraph : (graphSmoothingGraph hG g hε).Connected := by
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  obtain ⟨v, rfl⟩ := surjective_graphSmoothingQuotientMap hG g hε q₁
  obtain ⟨w, rfl⟩ := surjective_graphSmoothingQuotientMap hG g hε q₂
  obtain ⟨p⟩ := hG v w
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b _ hadj _ ih =>
    by_cases heq : graphSmoothingQuotientMap hG g hε a = graphSmoothingQuotientMap hG g hε b
    · rwa [heq]
    · exact (graphSmoothingGraph_adj_of_adj hG g hε hadj heq).reachable.trans ih

end VertexQuotient

end GraphSmoothingQuotient

/-! ### 2. Representative-Based Metrization and Barcode Decoration -/

section RepresentativeMetrization

/-- Canonical representative in `V` for each vertex of `GraphSmoothingVertex hG g hε`. -/
noncomputable def defaultSmoothingRep {V : Type u} {G : SimpleGraph V} (hG : G.Connected)
    {M : Type v} [PseudoMetricSpace M] (g : V → M) {ε : ℝ} (hε : 0 ≤ ε)
    (q : GraphSmoothingVertex hG g hε) : V :=
  (surjective_graphSmoothingQuotientMap hG g hε q).choose

/-- `defaultSmoothingRep` maps every smoothing class back to itself under the quotient map. -/
@[simp, grind =]
theorem graphSmoothingQuotientMap_defaultSmoothingRep {V : Type u} {G : SimpleGraph V}
    (hG : G.Connected) {M : Type v} [PseudoMetricSpace M] (g : V → M) {ε : ℝ} (hε : 0 ≤ ε)
    (q : GraphSmoothingVertex hG g hε) :
    graphSmoothingQuotientMap hG g hε (defaultSmoothingRep hG g hε q) = q :=
  (surjective_graphSmoothingQuotientMap hG g hε q).choose_spec

/-- Metric wrapper around `GraphSmoothingVertex hG g hε` indexed by a representative selector
`rep` with `hrep : ∀ q, π_g^ε(rep q) = q`, carrying the induced metric `d_g^ε`. -/
@[ext]
structure GraphSmoothingRepSpace {V : Type u} {G : SimpleGraph V} (hG : G.Connected)
    {M : Type v} [MetricSpace M] (g : V → M) {ε : ℝ} (hε : 0 ≤ ε)
    (rep : GraphSmoothingVertex hG g hε → V)
    (hrep : ∀ q, graphSmoothingQuotientMap hG g hε (rep q) = q) : Type u where
  /-- Underlying quotient vertex in `GraphSmoothingVertex hG g hε`. -/
  toVertex : GraphSmoothingVertex hG g hε

section RepSpaceAPI

variable {V : Type u} {G : SimpleGraph V} {hG : G.Connected} {M : Type v} [MetricSpace M]
  {g : V → M} {ε : ℝ} {hε : 0 ≤ ε} {rep : GraphSmoothingVertex hG g hε → V}
  {hrep : ∀ q, graphSmoothingQuotientMap hG g hε (rep q) = q}

/-- Injectivity of `GraphSmoothingRepSpace.toVertex`. -/
theorem GraphSmoothingRepSpace.toVertex_injective :
    Function.Injective (GraphSmoothingRepSpace.toVertex
      (hG := hG) (g := g) (hε := hε) (rep := rep) (hrep := hrep)) :=
  fun _ _ h ↦ GraphSmoothingRepSpace.ext h

/-- Equivalence between `GraphSmoothingRepSpace` and `GraphSmoothingVertex`. -/
def graphSmoothingRepSpaceEquivVertex :
    GraphSmoothingRepSpace hG g hε rep hrep ≃ GraphSmoothingVertex hG g hε where
  toFun x := x.toVertex; invFun q := ⟨q⟩; left_inv _ := rfl; right_inv _ := rfl

include hrep in
/-- Any representative selector `rep` embeds `GraphSmoothingVertex` injectively into
`GraphReebSpace G hG g` when `0 ≤ ε`. -/
theorem graphReebQuotientMap_comp_rep_injective :
    Function.Injective (fun q ↦ graphReebQuotientMap G hG g (rep q)) := by
  intro q₁ q₂ hq
  have hrad : graphReebRadius G g (rep q₁) (rep q₂) = 0 := graphReebQuotientMap_eq_iff.mp hq
  have hfg : g (rep q₁) = g (rep q₂) :=
    eq_of_graphReebSetoid hG (graphReebSetoid_rel_iff.mpr hrad)
  rw [← hrep q₁, ← hrep q₂, graphSmoothingQuotientMap_eq_iff]; exact ⟨hfg, hrad ▸ hε⟩

/-- Representative-induced metric space structure $d_g^\varepsilon$ on
`GraphSmoothingRepSpace`. -/
noncomputable instance instMetricSpaceGraphSmoothingRepSpace :
    MetricSpace (GraphSmoothingRepSpace hG g hε rep hrep) :=
  MetricSpace.induced (fun x : GraphSmoothingRepSpace hG g hε rep hrep ↦
      graphReebQuotientMap G hG g (rep x.toVertex))
    ((graphReebQuotientMap_comp_rep_injective (hrep := hrep)).comp
      GraphSmoothingRepSpace.toVertex_injective) inferInstance

/-- Exact distance formula $d_g^\varepsilon(x, y) = d_g([\mathrm{rep}(x)], [\mathrm{rep}(y)])$ on
`GraphSmoothingRepSpace`. -/
@[simp, grind =]
theorem dist_graphSmoothingRepSpace (x y : GraphSmoothingRepSpace hG g hε rep hrep) :
    dist x y = dist (graphReebQuotientMap G hG g (rep x.toVertex))
      (graphReebQuotientMap G hG g (rep y.toVertex)) := by rfl

/-- Nonemptiness of `GraphSmoothingRepSpace` inherited from `GraphSmoothingVertex`. -/
instance instNonemptyGraphSmoothingRepSpace :
    Nonempty (GraphSmoothingRepSpace hG g hε rep hrep) :=
  ⟨⟨Classical.arbitrary (GraphSmoothingVertex hG g hε)⟩⟩

/-- Finiteness of `GraphSmoothingRepSpace` when `V` is finite. -/
instance instFiniteGraphSmoothingRepSpace [Finite V] :
    Finite (GraphSmoothingRepSpace hG g hε rep hrep) :=
  graphSmoothingRepSpaceEquivVertex.finite_iff.mpr inferInstance

end RepSpaceAPI

section BarcodeDecoration

variable (C : Type v₁) [Category.{w₁} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
  [CategoryWithHomology C] (coeff : C) (k : ℕ) {V : Type u} [PseudoMetricSpace V]
  {G : SimpleGraph V} (hG : G.Connected) {M : Type v} [MetricSpace M] (g : V → M) {ε : ℝ}
  (hε : 0 ≤ ε) (rep : GraphSmoothingVertex hG g hε → V)
  (hrep : ∀ q, graphSmoothingQuotientMap hG g hε (rep q) = q) (lam c : ℝ≥0)

/-- Barcode decoration $D_{g^\varepsilon, k}^{\lambda, c}$ on `GraphSmoothingRepSpace`. -/
noncomputable def graphSmoothingBarcodeDecoration :
    GraphSmoothingRepSpace hG g hε rep hrep → PersistenceModule1D C := fun x ↦
  graphBarcodeDecoration C coeff k hG g lam c (graphReebQuotientMap G hG g (rep x.toVertex))

/-- Unfolding equation for `graphSmoothingBarcodeDecoration`. -/
theorem graphSmoothingBarcodeDecoration_def :
    graphSmoothingBarcodeDecoration C coeff k hG g hε rep hrep lam c = fun x ↦
      graphBarcodeDecoration C coeff k hG g lam c
        (graphReebQuotientMap G hG g (rep x.toVertex)) := by rfl

/-- Evaluation of `graphSmoothingBarcodeDecoration` at `x`. -/
@[simp, grind =]
theorem graphSmoothingBarcodeDecoration_apply (x : GraphSmoothingRepSpace hG g hε rep hrep) :
    graphSmoothingBarcodeDecoration C coeff k hG g hε rep hrep lam c x =
      graphBarcodeDecoration C coeff k hG g lam c
        (graphReebQuotientMap G hG g (rep x.toVertex)) := by rfl

end BarcodeDecoration

end RepresentativeMetrization

/-! ### 3. Sharp $2\varepsilon$ Sensitivity, Counterexample, and Injective Preservation -/

section SensitivityAndInjective

/-- Sharp representative-sensitivity bound: changing representative selectors `rep₁` and `rep₂`
alters `d_g^ε` by at most `2 * ε`. -/
theorem abs_dist_graphSmoothingRep_sub_le {V : Type u} {G : SimpleGraph V} (hG : G.Connected)
    {M : Type v} [MetricSpace M] (g : V → M) {ε : ℝ} (hε : 0 ≤ ε)
    (rep₁ rep₂ : GraphSmoothingVertex hG g hε → V)
    (hrep₁ : ∀ q, graphSmoothingQuotientMap hG g hε (rep₁ q) = q)
    (hrep₂ : ∀ q, graphSmoothingQuotientMap hG g hε (rep₂ q) = q)
    (q₁ q₂ : GraphSmoothingVertex hG g hε) :
    |dist (graphReebQuotientMap G hG g (rep₁ q₁)) (graphReebQuotientMap G hG g (rep₁ q₂)) -
        dist (graphReebQuotientMap G hG g (rep₂ q₁)) (graphReebQuotientMap G hG g (rep₂ q₂))| ≤
      2 * ε := by
  have hrel₁ := graphSmoothingQuotientMap_eq_iff.mp ((hrep₁ q₁).trans (hrep₂ q₁).symm)
  have hrel₂ := graphSmoothingQuotientMap_eq_iff.mp ((hrep₁ q₂).trans (hrep₂ q₂).symm)
  have hm := abs_max_sub_max_le (abs_graphReebRadius_sub_le_of_smoothingRel hG g hrel₁ hrel₂)
    (abs_graphReebRadius_sub_le_of_smoothingRel hG g hrel₂ hrel₁)
  rw [dist_graphReebQuotientMap, dist_graphReebQuotientMap, ← mul_sub, abs_mul, abs_two]; linarith

/-- Bundled `GraphSmoothingRepSpace` form of `abs_dist_graphSmoothingRep_sub_le`. -/
theorem abs_dist_graphSmoothingRepSpace_sub_le {V : Type u} {G : SimpleGraph V}
    (hG : G.Connected) {M : Type v} [MetricSpace M] (g : V → M) {ε : ℝ} (hε : 0 ≤ ε)
    {rep₁ rep₂ : GraphSmoothingVertex hG g hε → V}
    {hrep₁ : ∀ q, graphSmoothingQuotientMap hG g hε (rep₁ q) = q}
    {hrep₂ : ∀ q, graphSmoothingQuotientMap hG g hε (rep₂ q) = q}
    (x₁ x₂ : GraphSmoothingRepSpace hG g hε rep₁ hrep₁)
    (y₁ y₂ : GraphSmoothingRepSpace hG g hε rep₂ hrep₂)
    (h₁ : x₁.toVertex = y₁.toVertex) (h₂ : x₂.toVertex = y₂.toVertex) :
    |dist x₁ x₂ - dist y₁ y₂| ≤ 2 * ε := by
  rw [dist_graphSmoothingRepSpace, dist_graphSmoothingRepSpace, ← h₁, ← h₂]
  exact abs_dist_graphSmoothingRep_sub_le hG g hε rep₁ rep₂ hrep₁ hrep₂ x₁.toVertex x₂.toVertex

/-- Four-vertex path graph `3 — 0 — 1 — 2` on `Fin 4`. -/
def pathGraph4 : SimpleGraph (Fin 4) where
  Adj i j := (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) ∨
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Adjacency characterization for `pathGraph4`. -/
@[simp, grind =]
theorem pathGraph4_adj_iff (i j : Fin 4) :
    pathGraph4.Adj i j ↔ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) ∨
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by rfl

/-- Decidability of adjacency in `pathGraph4`. -/
instance instDecidableRelPathGraph4Adj : DecidableRel pathGraph4.Adj :=
  fun i j ↦ decidable_of_iff' _ (pathGraph4_adj_iff i j)

private lemma pathGraph4_adj_three_zero : pathGraph4.Adj 3 0 := Or.inl ⟨rfl, rfl⟩
private lemma pathGraph4_adj_zero_one : pathGraph4.Adj 0 1 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
private lemma pathGraph4_adj_one_two : pathGraph4.Adj 1 2 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

/-- Connectedness of the four-vertex path graph `pathGraph4`. -/
theorem pathGraph4_connected : pathGraph4.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨0, fun w ↦ ?_⟩
  fin_cases w
  · exact SimpleGraph.Reachable.refl 0
  · exact pathGraph4_adj_zero_one.reachable
  · exact pathGraph4_adj_zero_one.reachable.trans pathGraph4_adj_one_two.reachable
  · exact pathGraph4_adj_three_zero.symm.reachable

/-- Height function `0 ↦ 0, 1 ↦ -1, 2 ↦ 0, 3 ↦ 1 / 2` on `Fin 4`. -/
noncomputable def pathHeight4 : Fin 4 → ℝ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1 / 2

private lemma pathHeight4_zero_smoothingRel_two :
    graphSmoothingRel pathGraph4 pathHeight4 1 0 2 := by
  refine ⟨rfl, (graphReebRadius_le_walkReebCost pathHeight4
    ((SimpleGraph.Walk.nil.concat pathGraph4_adj_zero_one).concat pathGraph4_adj_one_two)).trans
    ?_⟩
  simp [walkReebCost_concat, walkReebCost_nil, pathHeight4, Real.dist_eq]

private lemma dist_pathHeight4_zero_three :
    dist (graphReebQuotientMap pathGraph4 pathGraph4_connected pathHeight4 0)
      (graphReebQuotientMap pathGraph4 pathGraph4_connected pathHeight4 3) = 1 := by
  rw [dist_graphReebQuotientMap]
  have h03 : graphReebRadius pathGraph4 pathHeight4 0 3 = 1 / 2 := le_antisymm
    ((graphReebRadius_le_walkReebCost pathHeight4
      (SimpleGraph.Walk.nil.concat pathGraph4_adj_three_zero.symm)).trans (by
      simp [walkReebCost_concat, walkReebCost_nil, pathHeight4]))
    (by have h := dist_le_graphReebRadius pathGraph4_connected pathHeight4 0 3
        simp only [pathHeight4, Real.dist_eq] at h; linarith [neg_le_abs ((0 : ℝ) - 1 / 2)])
  have h30 : graphReebRadius pathGraph4 pathHeight4 3 0 = 1 / 2 := le_antisymm
    ((graphReebRadius_le_walkReebCost pathHeight4
      (SimpleGraph.Walk.nil.concat pathGraph4_adj_three_zero)).trans (by
      simp [walkReebCost_concat, walkReebCost_nil, pathHeight4]))
    (by have h := dist_le_graphReebRadius pathGraph4_connected pathHeight4 3 0
        simp only [pathHeight4, Real.dist_eq] at h; linarith [le_abs_self ((1 / 2 : ℝ) - 0)])
  rw [h03, h30]; norm_num

private lemma three_le_dist_pathHeight4_two_three :
    (3 : ℝ) ≤ dist (graphReebQuotientMap pathGraph4 pathGraph4_connected pathHeight4 2)
      (graphReebQuotientMap pathGraph4 pathGraph4_connected pathHeight4 3) := by
  have h32 : (3 / 2 : ℝ) ≤ graphReebRadius pathGraph4 pathHeight4 3 2 := by
    rw [le_graphReebRadius_iff pathGraph4_connected]; intro p
    have hmem : (1 : Fin 4) ∈ p.support := by
      rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse]
      cases hrev : p.reverse with
      | @cons _ u _ hadj _ =>
        have hu : u = 1 := by fin_cases u <;> first | rfl | exact absurd hadj (by decide)
        subst hu; simp
    have hle := dist_le_walkReebCost_of_mem_support pathHeight4 p hmem
    simp only [pathHeight4, Real.dist_eq] at hle; linarith [le_abs_self ((1 / 2 : ℝ) - (-1))]
  rw [dist_graphReebQuotientMap]
  linarith [le_max_right (graphReebRadius pathGraph4 pathHeight4 2 3)
    (graphReebRadius pathGraph4 pathHeight4 3 2)]

private def pathHeight4Map (a : Fin 4) : Fin 4 → Fin 4
  | ⟨0, _⟩ => a | ⟨1, _⟩ => 1 | ⟨2, _⟩ => a | ⟨3, _⟩ => 3

private noncomputable def pathHeight4Rep (a : Fin 4) (ha : a = 0 ∨ a = 2) :
    GraphSmoothingVertex pathGraph4_connected pathHeight4 zero_le_one → Fin 4 :=
  Quotient.lift (pathHeight4Map a) fun u v h ↦ by
    change (graphSmoothingSetoid pathGraph4_connected pathHeight4 zero_le_one).r u v at h
    rw [graphSmoothingSetoid_rel_iff, graphSmoothingRel_iff] at h
    rcases ha with rfl | rfl <;> fin_cases u <;> fin_cases v <;>
      simp only [pathHeight4] at h <;> first | rfl | norm_num at h

private lemma graphSmoothingQuotientMap_pathHeight4Rep (a : Fin 4) (ha : a = 0 ∨ a = 2)
    (q : GraphSmoothingVertex pathGraph4_connected pathHeight4 zero_le_one) :
    graphSmoothingQuotientMap pathGraph4_connected pathHeight4 zero_le_one
      (pathHeight4Rep a ha q) = q := by
  have h02 : graphSmoothingQuotientMap pathGraph4_connected pathHeight4 zero_le_one 0 =
      graphSmoothingQuotientMap pathGraph4_connected pathHeight4 zero_le_one 2 :=
    graphSmoothingQuotientMap_eq_iff.mpr pathHeight4_zero_smoothingRel_two
  induction q using graphSmoothingVertex_ind with | h v =>
    rcases ha with rfl | rfl <;> fin_cases v <;>
      first | rfl | exact h02 | exact h02.symm

/-- Concrete counterexample on `3 — 0 — 1 — 2` with `g 0 = 0, g 1 = -1, g 2 = 0, g 3 = 1/2` and
`ε = 1` showing that changing class representatives can alter `d_g^ε` by `2 > ε`, refuting an
`≤ ε` bound and witnessing sharpness of `2 * ε`. -/
theorem graphSmoothingRep_sensitivity_counterexample :
    pathGraph4.Connected ∧
      graphSmoothingQuotientMap pathGraph4_connected pathHeight4 zero_le_one 0 =
        graphSmoothingQuotientMap pathGraph4_connected pathHeight4 zero_le_one 2 ∧
      dist (graphReebQuotientMap pathGraph4 pathGraph4_connected pathHeight4 0)
        (graphReebQuotientMap pathGraph4 pathGraph4_connected pathHeight4 3) = 1 ∧
      (3 : ℝ) ≤ dist (graphReebQuotientMap pathGraph4 pathGraph4_connected pathHeight4 2)
        (graphReebQuotientMap pathGraph4 pathGraph4_connected pathHeight4 3) ∧
      (1 : ℝ) < |dist (graphReebQuotientMap pathGraph4 pathGraph4_connected pathHeight4 0)
        (graphReebQuotientMap pathGraph4 pathGraph4_connected pathHeight4 3) -
        dist (graphReebQuotientMap pathGraph4 pathGraph4_connected pathHeight4 2)
          (graphReebQuotientMap pathGraph4 pathGraph4_connected pathHeight4 3)| ∧
      ∃ (rep₁ rep₂ : GraphSmoothingVertex pathGraph4_connected pathHeight4 zero_le_one → Fin 4)
        (hrep₁ : ∀ q, graphSmoothingQuotientMap pathGraph4_connected pathHeight4 zero_le_one
          (rep₁ q) = q)
        (hrep₂ : ∀ q, graphSmoothingQuotientMap pathGraph4_connected pathHeight4 zero_le_one
          (rep₂ q) = q)
        (q₁ q₂ : GraphSmoothingVertex pathGraph4_connected pathHeight4 zero_le_one),
        (1 : ℝ) < |dist (⟨q₁⟩ : GraphSmoothingRepSpace pathGraph4_connected pathHeight4
            zero_le_one rep₁ hrep₁) ⟨q₂⟩ -
          dist (⟨q₁⟩ : GraphSmoothingRepSpace pathGraph4_connected pathHeight4
            zero_le_one rep₂ hrep₂) ⟨q₂⟩| := by
  let π := graphSmoothingQuotientMap pathGraph4_connected pathHeight4 zero_le_one
  have h02 : π 0 = π 2 := graphSmoothingQuotientMap_eq_iff.mpr pathHeight4_zero_smoothingRel_two
  have hd03 := dist_pathHeight4_zero_three; have hd23 := three_le_dist_pathHeight4_two_three
  have hgt : (1 : ℝ) < |dist (graphReebQuotientMap pathGraph4 pathGraph4_connected pathHeight4 0)
        (graphReebQuotientMap pathGraph4 pathGraph4_connected pathHeight4 3) -
      dist (graphReebQuotientMap pathGraph4 pathGraph4_connected pathHeight4 2)
        (graphReebQuotientMap pathGraph4 pathGraph4_connected pathHeight4 3)| := by
    rw [hd03]
    linarith [neg_le_abs (1 - dist (graphReebQuotientMap pathGraph4 pathGraph4_connected
      pathHeight4 2) (graphReebQuotientMap pathGraph4 pathGraph4_connected pathHeight4 3))]
  refine ⟨pathGraph4_connected, h02, hd03, hd23, hgt,
    pathHeight4Rep 0 (Or.inl rfl), pathHeight4Rep 2 (Or.inr rfl),
    graphSmoothingQuotientMap_pathHeight4Rep 0 (Or.inl rfl),
    graphSmoothingQuotientMap_pathHeight4Rep 2 (Or.inr rfl), π 0, π 3, ?_⟩
  rw [dist_graphSmoothingRepSpace, dist_graphSmoothingRepSpace]; exact hgt

section InjectivePreservation

variable {V : Type u} {G : SimpleGraph V} (hG : G.Connected) {M : Type v} [PseudoMetricSpace M]
  {g : V → M} (hg : Function.Injective g)

include hg in
/-- When `g : V → M` is injective, the smoothing quotient map `π_g^ε` is injective. -/
theorem injective_graphSmoothingQuotientMap_of_injective {ε : ℝ} (hε : 0 ≤ ε) :
    Function.Injective (graphSmoothingQuotientMap hG g hε) :=
  fun _ _ hvw ↦ hg (graphSmoothingQuotientMap_eq_iff.mp hvw).1

include hg in
/-- When `g : V → M` is injective, `V ≃ GraphSmoothingVertex hG g hε`. -/
noncomputable def equiv_graphSmoothingVertex_of_injective {ε : ℝ} (hε : 0 ≤ ε) :
    V ≃ GraphSmoothingVertex hG g hε :=
  Equiv.ofBijective (graphSmoothingQuotientMap hG g hε)
    ⟨injective_graphSmoothingQuotientMap_of_injective hG hg hε,
      surjective_graphSmoothingQuotientMap hG g hε⟩

include hg in
/-- Evaluating `equiv_graphSmoothingVertex_of_injective` at `v`. -/
@[simp, grind =]
theorem equiv_graphSmoothingVertex_of_injective_apply {ε : ℝ} (hε : 0 ≤ ε) (v : V) :
    equiv_graphSmoothingVertex_of_injective hG hg hε v =
      graphSmoothingQuotientMap hG g hε v := by rfl

include hg in
/-- When `g : V → M` is injective, `G ≃g graphSmoothingGraph hG g hε`. -/
noncomputable def iso_graphSmoothingGraph_of_injective {ε : ℝ} (hε : 0 ≤ ε) :
    G ≃g graphSmoothingGraph hG g hε where
  toEquiv := equiv_graphSmoothingVertex_of_injective hG hg hε
  map_rel_iff' {v w} := by
    have hinj := injective_graphSmoothingQuotientMap_of_injective hG hg hε
    simp only [equiv_graphSmoothingVertex_of_injective_apply, graphSmoothingGraph_adj_iff]
    refine ⟨?_, fun hvw ↦ ⟨hinj.ne (G.ne_of_adj hvw), v, w, rfl, rfl, hvw⟩⟩
    rintro ⟨-, a, b, ha, hb, hab⟩; rw [← hinj ha, ← hinj hb]; exact hab

include hg in
/-- Specialization of `iso_graphSmoothingGraph_of_injective` to `ε = 0`. -/
noncomputable def iso_graphSmoothingGraph_zero_of_injective :
    G ≃g graphSmoothingGraph hG g (le_rfl : (0 : ℝ) ≤ 0) :=
  iso_graphSmoothingGraph_of_injective hG hg le_rfl

end InjectivePreservation

end SensitivityAndInjective

/-! ### 4. Proposition 31: Stability under Smoothing and Perturbation -/

section SmoothingApproximation

section CorrespondenceAPI

variable {V : Type u} {G : SimpleGraph V} (hG : G.Connected) {M : Type v} [MetricSpace M]
  (g h : V → M) {ε : ℝ} (hε : 0 ≤ ε) (rep : GraphSmoothingVertex hG h hε → V)
  (hrep : ∀ q, graphSmoothingQuotientMap hG h hε (rep q) = q)

/-- Canonical vertex-induced correspondence between `GraphReebSpace G hG g` and
`GraphSmoothingRepSpace hG h hε rep hrep`, relating `[v]_g` to `π_h^ε(v)`. -/
def graphSmoothingCorrespondence :
    Set (GraphReebSpace G hG g × GraphSmoothingRepSpace hG h hε rep hrep) :=
  {p | ∃ v : V, graphReebQuotientMap G hG g v = p.1 ∧
    (⟨graphSmoothingQuotientMap hG h hε v⟩ : GraphSmoothingRepSpace hG h hε rep hrep) = p.2}

/-- Unfolding equation for `graphSmoothingCorrespondence`. -/
theorem graphSmoothingCorrespondence_def :
    graphSmoothingCorrespondence hG g h hε rep hrep =
      {p | ∃ v : V, graphReebQuotientMap G hG g v = p.1 ∧
        ⟨graphSmoothingQuotientMap hG h hε v⟩ = p.2} := by rfl

/-- Membership characterization for `graphSmoothingCorrespondence`. -/
@[simp, grind =]
theorem mem_graphSmoothingCorrespondence_iff
    {p : GraphReebSpace G hG g × GraphSmoothingRepSpace hG h hε rep hrep} :
    p ∈ graphSmoothingCorrespondence hG g h hε rep hrep ↔
      ∃ v : V, graphReebQuotientMap G hG g v = p.1 ∧
        ⟨graphSmoothingQuotientMap hG h hε v⟩ = p.2 := by rfl

/-- `graphSmoothingCorrespondence` is a metric correspondence. -/
theorem isMetricCorrespondence_graphSmoothingCorrespondence :
    GromovHausdorff.IsMetricCorrespondence
      (graphSmoothingCorrespondence hG g h hε rep hrep) := by
  refine GromovHausdorff.isMetricCorrespondence_iff.mpr ⟨fun q₁ ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := surjective_graphReebQuotientMap G hG g q₁
    exact ⟨⟨graphSmoothingQuotientMap hG h hε v⟩, v, rfl, rfl⟩
  · obtain ⟨v, hv⟩ := surjective_graphSmoothingQuotientMap hG h hε x.toVertex
    exact ⟨graphReebQuotientMap G hG g v, v, rfl, GraphSmoothingRepSpace.ext hv⟩

end CorrespondenceAPI

/-- Correspondence-level approximation stability between barcode decorations on `GraphReebSpace`
for `g` and `GraphSmoothingRepSpace` for `h` when `dist (g v) (h v) ≤ δ` for all `v : V`. -/
theorem isFieldCorrespondence_graphSmoothing (C : Type v₁) [Category.{w₁} C]
    [Limits.HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C] (coeff : C) (k : ℕ)
    {V : Type u} [MetricSpace V] {G : SimpleGraph V} (hG : G.Connected)
    {M : Type v} [MetricSpace M] {g h : V → M} {δ ε : ℝ}
    (hδ_bound : ∀ v : V, dist (g v) (h v) ≤ δ) (hε : 0 ≤ ε)
    (rep : GraphSmoothingVertex hG h hε → V)
    (hrep : ∀ q, graphSmoothingQuotientMap hG h hε (rep q) = q)
    {lam : ℝ≥0} (hlam : 0 < lam) (c : ℝ≥0) :
    IsFieldCorrespondence (2 * δ + ε) ((2 * δ + ε) / (lam : ℝ))
      (graphBarcodeDecoration C coeff k hG g lam c)
      (graphSmoothingBarcodeDecoration C coeff k hG h hε rep hrep lam c)
      (graphSmoothingCorrespondence hG g h hε rep hrep) := by
  have hΔ : 0 ≤ 2 * δ + ε := by
    have hδ := dist_nonneg.trans (hδ_bound hG.nonempty.some); linarith
  have hrep_rel : ∀ v : V,
      graphSmoothingRel G h ε v (rep (graphSmoothingQuotientMap hG h hε v)) := fun v ↦
    graphSmoothingQuotientMap_eq_iff.mp (hrep _).symm
  have hrad_tri : ∀ a b a' b' : V, graphSmoothingRel G h ε a a' →
      graphSmoothingRel G h ε b b' →
      |graphReebRadius G g a b - graphReebRadius G h a' b'| ≤ 2 * δ + ε := by
    intro a b a' b' ha hb
    rw [show graphReebRadius G g a b - graphReebRadius G h a' b' = (graphReebRadius G g a b -
      graphReebRadius G h a b) + (graphReebRadius G h a b - graphReebRadius G h a' b') by ring]
    exact (abs_add_le _ _).trans (by
      linarith [abs_graphReebRadius_sub_le G hδ_bound a b,
        abs_graphReebRadius_sub_le_of_smoothingRel hG h ha hb])
  refine ⟨hΔ, div_nonneg hΔ (NNReal.coe_nonneg lam),
    isMetricCorrespondence_graphSmoothingCorrespondence hG g h hε rep hrep, ?_, ?_⟩
  · rintro ⟨q₁, x₁⟩ ⟨v, rfl, rfl⟩ ⟨q₂, x₂⟩ ⟨w, rfl, rfl⟩
    rw [dist_graphReebQuotientMap, dist_graphSmoothingRepSpace, dist_graphReebQuotientMap,
      ← mul_sub, abs_mul, abs_two]
    linarith [abs_max_sub_max_le (hrad_tri v w _ _ (hrep_rel v) (hrep_rel w))
      (hrad_tri w v _ _ (hrep_rel w) (hrep_rel v))]
  · rintro ⟨q, x⟩ ⟨v, rfl, rfl⟩
    rw [graphBarcodeDecoration_quotientMap, graphSmoothingBarcodeDecoration_apply,
      graphBarcodeDecoration_quotientMap]
    have hdiag := edist_oneParamVRSublevelPH_le_of_correspondence C coeff k
      (f := graphReebRadius G g v)
      (g := graphReebRadius G h (rep (graphSmoothingQuotientMap hG h hε v)))
      (r := 0) (s := ⟨2 * δ + ε, hΔ⟩) (isMetricCorrespondence_diagonal V)
      (fun p hp q hq ↦ by change p.1 = p.2 at hp; change q.1 = q.2 at hq; simp [hp, hq])
      (fun p hp ↦ by
        change p.1 = p.2 at hp; rw [hp]
        exact hrad_tri v p.2 _ p.2 (hrep_rel v) (graphSmoothingRel_refl G h hε p.2)) hlam c
    exact (by simpa using max_eq_right (div_nonneg hΔ (NNReal.coe_nonneg lam)) :
      max (2 * ((0 : ℝ≥0) : ℝ)) (((⟨2 * δ + ε, hΔ⟩ : ℝ≥0) : ℝ) / (lam : ℝ)) =
        (2 * δ + ε) / (lam : ℝ)) ▸ hdiag

/-- Gromov–Hausdorff stability under graph Reeb smoothing and function perturbation:
`fieldGHDist (graphBarcodeDecoration ... g) (graphSmoothingBarcodeDecoration ... h) ≤
2 * max 1 (1 / lam) * (δ + ε)` whenever `dist (g v) (h v) ≤ δ` for all `v : V`. -/
theorem fieldGHDist_graphSmoothing_le (C : Type v₁) [Category.{w₁} C]
    [Limits.HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C] (coeff : C) (k : ℕ)
    {V : Type u} [MetricSpace V] {G : SimpleGraph V} (hG : G.Connected)
    {M : Type v} [MetricSpace M] {g h : V → M} {δ ε : ℝ}
    (hδ_bound : ∀ v : V, dist (g v) (h v) ≤ δ) (hε : 0 ≤ ε)
    (rep : GraphSmoothingVertex hG h hε → V)
    (hrep : ∀ q, graphSmoothingQuotientMap hG h hε (rep q) = q)
    {lam : ℝ≥0} (hlam : 0 < lam) (c : ℝ≥0) :
    fieldGHDist (graphBarcodeDecoration C coeff k hG g lam c)
        (graphSmoothingBarcodeDecoration C coeff k hG h hε rep hrep lam c) ≤
      2 * max 1 (1 / (lam : ℝ)) * (δ + ε) := by
  have hnn : 0 ≤ δ + ε := add_nonneg (dist_nonneg.trans (hδ_bound hG.nonempty.some)) hε
  refine (fieldGHDist_le_max_of_isFieldCorrespondence
    (isFieldCorrespondence_graphSmoothing C coeff k hG hδ_bound hε rep hrep hlam c)).trans
    (max_le ?_ ?_)
  · linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left 1 (1 / (lam : ℝ))) zero_le_two) hnn]
  · exact ((div_le_div_of_nonneg_right (show 2 * δ + ε ≤ 2 * (δ + ε) by linarith)
      (NNReal.coe_pos.mpr hlam).le).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right 1 (1 / (lam : ℝ))) zero_le_two) hnn)

end SmoothingApproximation

/-! ### 5. Joint Non-Degenerate `Fin 4` Benchmark over `ModuleCat (ZMod 2)` -/

section Benchmarks

/-- Perturbed injective height function `0 ↦ 1/4, 1 ↦ -3/4, 2 ↦ 0, 3 ↦ 1/2` on `Fin 4` within
`δ = 1 / 4` of `pathHeight4`. -/
noncomputable def perturbedPathHeight4 : Fin 4 → ℝ
  | ⟨0, _⟩ => 1 / 4 | ⟨1, _⟩ => -3 / 4 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1 / 2

/-- Joint non-degenerate 4-vertex benchmark on `pathGraph4` over `ModuleCat (ZMod 2)`:
`perturbedPathHeight4` is injective (preserving `pathGraph4`), within `δ = 1 / 4` of
`pathHeight4`, `pathHeight4` collapses `0` and `2` at `ε = 1` with `rep [0] = 2`, and the
smoothed barcode decoration satisfies the `5 / 2` bound. -/
theorem fin4_graphSmoothing_benchmark :
    let _ : MetricSpace (Fin 4) := MetricSpace.induced (fun i : Fin 4 ↦ (i : ℝ))
      (fun _ _ h ↦ Fin.ext (Nat.cast_injective h)) inferInstance
    let g := perturbedPathHeight4; let h := pathHeight4
    Function.Injective g ∧
      Nonempty (pathGraph4 ≃g graphSmoothingGraph pathGraph4_connected g zero_le_one) ∧
      (∀ v : Fin 4, dist (g v) (h v) ≤ 1 / 4) ∧
      graphSmoothingQuotientMap pathGraph4_connected h zero_le_one 0 =
        graphSmoothingQuotientMap pathGraph4_connected h zero_le_one 2 ∧
      ∃ (rep : GraphSmoothingVertex pathGraph4_connected h zero_le_one → Fin 4)
        (hrep : ∀ q, graphSmoothingQuotientMap pathGraph4_connected h zero_le_one (rep q) = q),
        rep (graphSmoothingQuotientMap pathGraph4_connected h zero_le_one 0) = 2 ∧
        fieldGHDist
          (graphBarcodeDecoration (ModuleCat.{0} (ZMod 2)) (ModuleCat.of (ZMod 2) (ZMod 2))
            0 pathGraph4_connected g 1 0)
          (graphSmoothingBarcodeDecoration (ModuleCat.{0} (ZMod 2))
            (ModuleCat.of (ZMod 2) (ZMod 2)) 0 pathGraph4_connected h zero_le_one
            rep hrep 1 0) ≤ 5 / 2 := by
  let _ : MetricSpace (Fin 4) := MetricSpace.induced (fun i : Fin 4 ↦ (i : ℝ))
    (fun _ _ h ↦ Fin.ext (Nat.cast_injective h)) inferInstance
  have hginj : Function.Injective perturbedPathHeight4 := fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;> simp only [perturbedPathHeight4] at huv <;>
      first | rfl | norm_num at huv
  have hbound : ∀ v : Fin 4, dist (perturbedPathHeight4 v) (pathHeight4 v) ≤ 1 / 4 := fun v ↦ by
    fin_cases v <;> simp only [perturbedPathHeight4, pathHeight4, Real.dist_eq] <;> norm_num
  have h02 := (graphSmoothingQuotientMap_eq_iff (hG := pathGraph4_connected)
    (hε := zero_le_one)).mpr pathHeight4_zero_smoothingRel_two
  let rep := pathHeight4Rep 2 (Or.inr rfl)
  let hrep := graphSmoothingQuotientMap_pathHeight4Rep 2 (Or.inr rfl)
  have hgh := fieldGHDist_graphSmoothing_le (ModuleCat.{0} (ZMod 2))
    (ModuleCat.of (ZMod 2) (ZMod 2)) 0 pathGraph4_connected
    (δ := (1 / 4 : ℝ)) (ε := (1 : ℝ)) hbound zero_le_one rep hrep zero_lt_one 0
  have hsimp : 2 * max 1 (1 / ((1 : ℝ≥0) : ℝ)) * ((1 / 4 : ℝ) + 1) = 5 / 2 := by norm_num
  exact ⟨hginj, ⟨iso_graphSmoothingGraph_of_injective pathGraph4_connected hginj zero_le_one⟩,
    hbound, h02, rep, hrep, rfl, by linarith⟩

end Benchmarks

end Papers.arxiv_2312_01982
