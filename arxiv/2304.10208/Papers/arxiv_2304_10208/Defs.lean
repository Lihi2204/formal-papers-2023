module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Stawiski, "A note on the 1-2-3
   Theorem for infinite graphs", arXiv:2304.10208, https://arxiv.org/abs/2304.10208v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TotalListWeighting
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Infinitary Edge and Total List Weightings on Arbitrary Simple Graphs

Formalization of Section 1 definitions and basic properties from Marcin Stawiski,
*A note on the 1-2-3 Theorem for infinite graphs* (`arXiv:2304.10208`, `arXiv:2304.10208v1`),
proved in Lean under standard Lean axioms.

Building on canonical `SimpleGraph`, `SimpleGraph.EdgeLabeling`, and `SimpleGraph.TotalWeighting`
carriers (`PaperLib.Combinatorics.SimpleGraph.TotalListWeighting`), this module defines:
- cardinal-valued edge and total weighted degrees (`cardinalEdgeWeightedDegree`,
  `cardinalWeightedDegree`) and proves both their finite-degree evaluations and Stawiski's
  observation (`main.tex`, lines 59–60) that at any vertex of infinite degree, positive incident
  edge weights yield weighted degree equal to the vertex degree `#(G.neighborSet v)`;
- infinitary neighbor-sum-distinguishing conditions (`IsInfEdgeColoring`, `IsInfTotalColoring`,
  `HasInfVertexColoringWeighting`, `HasInfTotalListWeighting`) permitting equal weighted degrees
  when both endpoints of an edge have the same infinite degree (`main.tex`, lines 45, 59–65);
- bounded and positive weight-list predicates (`IsWeightListBound`, `IsPositiveWeightLists`),
  connected-component decomposition, and specialization of total list weightings with singleton
  vertex lists `{1}` to edge weightings (`main.tex`, line 65).

## Main declarations

- **Cardinal weighted degrees**:
  `Papers.arxiv_2304_10208.cardinalEdgeWeightedDegree`,
  `Papers.arxiv_2304_10208.cardinalWeightedDegree`,
  `Papers.arxiv_2304_10208.cardinalEdgeWeightedDegree_eq_mk_neighborSet_of_infinite`,
  `Papers.arxiv_2304_10208.cardinalWeightedDegree_eq_mk_neighborSet_of_infinite`.
- **Infinitary coloring & existence predicates**:
  `Papers.arxiv_2304_10208.IsInfEdgeColoring`,
  `Papers.arxiv_2304_10208.IsInfTotalColoring`,
  `Papers.arxiv_2304_10208.HasInfVertexColoringWeighting`,
  `Papers.arxiv_2304_10208.IsPositiveWeightLists`,
  `Papers.arxiv_2304_10208.IsWeightListBound`,
  `Papers.arxiv_2304_10208.HasInfTotalListWeighting`,
  `Papers.arxiv_2304_10208.hasInfTotalListWeighting_iff_forall_connectedComponent`,
  `HasInfVertexColoringWeighting.of_hasInfTotalListWeighting_singleton_one`.
- **Witnesses**:
  `Papers.arxiv_2304_10208.hasInfVertexColoringWeighting_completeBipartiteGraph_unit_three`,
  `Papers.arxiv_2304_10208.hasInfTotalListWeighting_completeBipartite_unit_nat_one_three`,
  `Papers.arxiv_2304_10208.not_hasInfVertexColoringWeighting_top_fin_two`,
  `Papers.arxiv_2304_10208.cardinalEdgeWeightedDegree_top_nat_eq_aleph0`.

## Source correspondence

Corresponds to Section 1 (`\section{Introduction}`, lines 45 and 54–65) of
`main.tex` (`arXiv:2304.10208v1`).

## Formalization Notes

None.
-/

public section

open scoped Finset Cardinal

namespace Papers.arxiv_2304_10208

universe u v

/-! ### 1. Cardinal-Valued Edge and Total Weighted Degrees -/

private def neighborSetEquiv {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (x : V) : G.neighborSet x ≃ H.neighborSet (e x) where
  toFun := fun w ↦ ⟨e w.1, e.map_adj_iff.mpr w.2⟩
  invFun := fun y ↦ ⟨e.symm y.1, e.map_adj_iff.mp
    (show H.Adj (e x) (e (e.symm y.1)) by rw [e.apply_symm_apply]; exact y.2)⟩
  left_inv := fun w ↦ Subtype.ext (e.symm_apply_apply w.1)
  right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)

private lemma cardinal_sum_natCast_congr {ι : Type u} {ι' : Type v}
    (e : ι ≃ ι') (f : ι → ℕ) (g : ι' → ℕ) (h : ∀ i, f i = g (e i)) :
    Cardinal.lift.{v} (Cardinal.sum fun i ↦ (f i : Cardinal.{u})) =
      Cardinal.lift.{u} (Cardinal.sum fun j ↦ (g j : Cardinal.{v})) := by
  rw [Cardinal.lift_sum, Cardinal.lift_sum]; simp only [Cardinal.lift_natCast]
  have h1 : (Cardinal.sum fun i : ι ↦ (f i : Cardinal.{max u v})) =
      #(Σ i : ι, ULift.{max u v} (Fin (f i))) := by
    rw [Cardinal.mk_sigma]; exact congrArg Cardinal.sum (funext fun _ ↦ by simp)
  have h2 : (Cardinal.sum fun j : ι' ↦ (g j : Cardinal.{max u v})) =
      #(Σ j : ι', ULift.{max u v} (Fin (g j))) := by
    rw [Cardinal.mk_sigma]; exact congrArg Cardinal.sum (funext fun _ ↦ by simp)
  rw [h1, h2]
  exact Cardinal.mk_congr (Equiv.sigmaCongr e fun i ↦
    Equiv.ulift.trans ((Equiv.cast (congrArg Fin (h i))).trans Equiv.ulift.symm))

private lemma cardinal_sum_natCast_eq_finset_sum {ι : Type u} [Fintype ι] (f : ι → ℕ) :
    Cardinal.sum (fun i ↦ (f i : Cardinal.{u})) = ((∑ i : ι, f i : ℕ) : Cardinal.{u}) := by
  have h1 : (Cardinal.sum fun i : ι ↦ (f i : Cardinal.{u})) =
      #(Σ i : ι, ULift.{u} (Fin (f i))) := by
    rw [Cardinal.mk_sigma]; exact congrArg Cardinal.sum (funext fun _ ↦ by simp)
  rw [h1, ← Nat.cast_card, Nat.card_sigma]
  exact congrArg Nat.cast (Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.card_ulift, Nat.card_fin])

/-- The *cardinal edge weighted degree* $s_\omega(v) = \sum_{w \in N(v)} \omega(vw)$ of a vertex
`v` under an edge labeling `ω : G.EdgeLabeling ℕ`. -/
noncomputable def cardinalEdgeWeightedDegree {V : Type u} {G : SimpleGraph V}
    (ω : G.EdgeLabeling ℕ) (v : V) : Cardinal.{u} :=
  Cardinal.sum fun w : G.neighborSet v ↦ (ω.get v w.1 w.2 : Cardinal.{u})

lemma cardinalEdgeWeightedDegree_def {V : Type u} {G : SimpleGraph V}
    (ω : G.EdgeLabeling ℕ) (v : V) :
    cardinalEdgeWeightedDegree ω v =
      Cardinal.sum fun w : G.neighborSet v ↦ (ω.get v w.1 w.2 : Cardinal.{u}) := by
  rfl

/-- Exact evaluation of `cardinalEdgeWeightedDegree` at a vertex of finite degree. -/
theorem cardinalEdgeWeightedDegree_eq_natCast_of_finite {V : Type u} {G : SimpleGraph V}
    (ω : G.EdgeLabeling ℕ) {v : V} (hv : (G.neighborSet v).Finite) :
    cardinalEdgeWeightedDegree ω v =
      ((∑ w ∈ hv.toFinset.attach,
        ω.get v w.1 (hv.mem_toFinset.mp w.2) : ℕ) : Cardinal.{u}) := by
  let _ : Fintype (G.neighborSet v) := hv.fintype
  rw [cardinalEdgeWeightedDegree_def, cardinal_sum_natCast_eq_finset_sum]
  exact congrArg Nat.cast (Finset.sum_bij (fun w _ ↦ ⟨w.1, hv.mem_toFinset.mpr w.2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ by simp only [Subtype.ext_iff] at h ⊢; exact h)
    (fun y _ ↦ ⟨⟨y.1, hv.mem_toFinset.mp y.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl))

/-- On a finite graph, `cardinalEdgeWeightedDegree` agrees with `EdgeLabeling.weightedDegree`. -/
theorem cardinalEdgeWeightedDegree_eq_weightedDegree {V : Type u} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (ω : G.EdgeLabeling ℕ) (v : V) :
    cardinalEdgeWeightedDegree ω v = (ω.weightedDegree v : Cardinal.{u}) := by
  have hv : (G.neighborSet v).Finite := Set.toFinite _
  rw [cardinalEdgeWeightedDegree_eq_natCast_of_finite ω hv,
    SimpleGraph.EdgeLabeling.weightedDegree_def]
  exact congrArg Nat.cast (Finset.sum_bij
    (fun w _ ↦ ⟨w.1, (G.mem_neighborFinset v w.1).mpr (hv.mem_toFinset.mp w.2)⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ by simp only [Subtype.ext_iff] at h ⊢; exact h)
    (fun y _ ↦ ⟨⟨y.1, hv.mem_toFinset.mpr ((G.mem_neighborFinset v y.1).mp y.2)⟩,
      Finset.mem_attach _ _, Subtype.ext rfl⟩) (fun _ _ ↦ rfl))

/-- At a vertex of finite degree, `cardinalEdgeWeightedDegree` is `< ℵ₀`. -/
theorem cardinalEdgeWeightedDegree_lt_aleph0_of_finite {V : Type u} {G : SimpleGraph V}
    (ω : G.EdgeLabeling ℕ) {v : V} (hv : (G.neighborSet v).Finite) :
    cardinalEdgeWeightedDegree ω v < ℵ₀ := by
  rw [cardinalEdgeWeightedDegree_eq_natCast_of_finite ω hv]
  exact Cardinal.natCast_lt_aleph0

/-- At a vertex of infinite degree with positive incident edge weights,
`cardinalEdgeWeightedDegree ω v = #(G.neighborSet v)` (`main.tex`, lines 59–60). -/
theorem cardinalEdgeWeightedDegree_eq_mk_neighborSet_of_infinite {V : Type u} {G : SimpleGraph V}
    (ω : G.EdgeLabeling ℕ) {v : V} (hv : (G.neighborSet v).Infinite)
    (hpos : ∀ w, ∀ h : G.Adj v w, 1 ≤ ω.get v w h) :
    cardinalEdgeWeightedDegree ω v = #(G.neighborSet v) := by
  refine le_antisymm ?_ ?_
  · calc cardinalEdgeWeightedDegree ω v
        ≤ Cardinal.sum fun _ : G.neighborSet v ↦ (ℵ₀ : Cardinal.{u}) :=
          Cardinal.sum_le_sum _ _ fun _ ↦ Cardinal.natCast_lt_aleph0.le
      _ = ℵ₀ * #(G.neighborSet v) := by rw [Cardinal.sum_const', mul_comm]
      _ = #(G.neighborSet v) := Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_mk_set.mpr hv)
  · calc #(G.neighborSet v) = Cardinal.sum fun _ : G.neighborSet v ↦ (1 : Cardinal.{u}) := by
          rw [Cardinal.sum_const', mul_one]
      _ ≤ cardinalEdgeWeightedDegree ω v :=
          Cardinal.sum_le_sum _ _ fun w ↦ by exact_mod_cast hpos w.1 w.2

/-- The *cardinal total weighted degree* $s_\omega(v) = \sum_{w \in N(v)} \omega(vw) + \omega(v)$
of a vertex `v` under a total weighting `ω : G.TotalWeighting ℕ`. -/
noncomputable def cardinalWeightedDegree {V : Type u} {G : SimpleGraph V}
    (ω : G.TotalWeighting ℕ) (v : V) : Cardinal.{u} :=
  (ω.vertex v : Cardinal.{u}) + cardinalEdgeWeightedDegree ω.edge v

lemma cardinalWeightedDegree_def {V : Type u} {G : SimpleGraph V}
    (ω : G.TotalWeighting ℕ) (v : V) :
    cardinalWeightedDegree ω v =
      (ω.vertex v : Cardinal.{u}) + cardinalEdgeWeightedDegree ω.edge v := by
  rfl

/-- Cardinal total weighted degree of `TotalWeighting.ofEdgeLabeling ω`. -/
theorem cardinalWeightedDegree_ofEdgeLabeling {V : Type u} {G : SimpleGraph V}
    (ω : G.EdgeLabeling ℕ) (v : V) :
    cardinalWeightedDegree (SimpleGraph.TotalWeighting.ofEdgeLabeling ω) v =
      1 + cardinalEdgeWeightedDegree ω v := by
  simp [cardinalWeightedDegree_def]

/-- Exact evaluation of `cardinalWeightedDegree` at a vertex of finite degree. -/
theorem cardinalWeightedDegree_eq_natCast_of_finite {V : Type u} {G : SimpleGraph V}
    (ω : G.TotalWeighting ℕ) {v : V} (hv : (G.neighborSet v).Finite) :
    cardinalWeightedDegree ω v =
      ((ω.vertex v + ∑ w ∈ hv.toFinset.attach,
        ω.edge.get v w.1 (hv.mem_toFinset.mp w.2) : ℕ) : Cardinal.{u}) := by
  rw [cardinalWeightedDegree_def, cardinalEdgeWeightedDegree_eq_natCast_of_finite ω.edge hv,
    Nat.cast_add]

/-- On a finite graph, `cardinalWeightedDegree` agrees with `TotalWeighting.weightedDegree`. -/
theorem cardinalWeightedDegree_eq_weightedDegree {V : Type u} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (ω : G.TotalWeighting ℕ) (v : V) :
    cardinalWeightedDegree ω v = (ω.weightedDegree v : Cardinal.{u}) := by
  rw [cardinalWeightedDegree_def, cardinalEdgeWeightedDegree_eq_weightedDegree,
    SimpleGraph.TotalWeighting.weightedDegree_def, Nat.cast_add]

/-- At a vertex of finite degree, `cardinalWeightedDegree` is `< ℵ₀`. -/
theorem cardinalWeightedDegree_lt_aleph0_of_finite {V : Type u} {G : SimpleGraph V}
    (ω : G.TotalWeighting ℕ) {v : V} (hv : (G.neighborSet v).Finite) :
    cardinalWeightedDegree ω v < ℵ₀ := by
  rw [cardinalWeightedDegree_eq_natCast_of_finite ω hv]
  exact Cardinal.natCast_lt_aleph0

/-- At a vertex of infinite degree with positive incident edge weights,
`cardinalWeightedDegree ω v = #(G.neighborSet v)`. -/
theorem cardinalWeightedDegree_eq_mk_neighborSet_of_infinite {V : Type u} {G : SimpleGraph V}
    (ω : G.TotalWeighting ℕ) {v : V} (hv : (G.neighborSet v).Infinite)
    (hpos : ∀ w, ∀ h : G.Adj v w, 1 ≤ ω.edge.get v w h) :
    cardinalWeightedDegree ω v = #(G.neighborSet v) := by
  rw [cardinalWeightedDegree_def,
    cardinalEdgeWeightedDegree_eq_mk_neighborSet_of_infinite ω.edge hv hpos]
  exact Cardinal.nat_add_eq (ω.vertex v) (Cardinal.aleph0_le_mk_set.mpr hv)

/-- Cross-universe isomorphism equivariance for `cardinalEdgeWeightedDegree`. -/
theorem lift_cardinalEdgeWeightedDegree_pullback {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ω : H.EdgeLabeling ℕ) (v : V) :
    Cardinal.lift.{v} (cardinalEdgeWeightedDegree (ω.pullback e.toHom) v) =
      Cardinal.lift.{u} (cardinalEdgeWeightedDegree ω (e v)) :=
  cardinal_sum_natCast_congr (neighborSetEquiv e v) _ _ fun _ ↦ rfl

/-- Cross-universe isomorphism equivariance for `cardinalWeightedDegree`. -/
theorem lift_cardinalWeightedDegree_pullback {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ω : H.TotalWeighting ℕ) (v : V) :
    Cardinal.lift.{v} (cardinalWeightedDegree (ω.pullback e.toHom) v) =
      Cardinal.lift.{u} (cardinalWeightedDegree ω (e v)) := by
  rw [cardinalWeightedDegree_def, cardinalWeightedDegree_def, Cardinal.lift_add, Cardinal.lift_add,
    Cardinal.lift_natCast, Cardinal.lift_natCast, SimpleGraph.TotalWeighting.pullback_vertex,
    SimpleGraph.TotalWeighting.pullback_edge, lift_cardinalEdgeWeightedDegree_pullback]
  rfl

/-! ### 2. Infinitary Edge and Total Vertex-Coloring Conditions -/

private lemma isInfColoring_iff_finite_endpoints_aux {V : Type u} {G : SimpleGraph V}
    (d : V → Cardinal.{u}) (hfin : ∀ x : V, (G.neighborSet x).Finite → d x < ℵ₀)
    (hinf : ∀ x : V, (G.neighborSet x).Infinite → d x = #(G.neighborSet x)) :
    (∀ ⦃x y : V⦄, G.Adj x y → d x ≠ d y ∨
      ((G.neighborSet x).Infinite ∧ (G.neighborSet y).Infinite ∧
        #(G.neighborSet x) = #(G.neighborSet y))) ↔
      ∀ ⦃x y : V⦄, G.Adj x y → (G.neighborSet x).Finite → (G.neighborSet y).Finite →
        d x ≠ d y := by
  constructor
  · intro h x y hxy hx _
    rcases h hxy with hne | ⟨hxinf, _⟩
    · exact hne
    · exact False.elim (hxinf hx)
  · intro h x y hxy
    rcases Set.finite_or_infinite (G.neighborSet x) with hx | hx <;>
      rcases Set.finite_or_infinite (G.neighborSet y) with hy | hy
    · exact Or.inl (h hxy hx hy)
    · exact Or.inl ((hfin x hx).trans_le (hinf y hy ▸ Cardinal.aleph0_le_mk_set.mpr hy)).ne
    · exact Or.inl ((hfin y hy).trans_le (hinf x hx ▸ Cardinal.aleph0_le_mk_set.mpr hx)).ne'
    · by_cases heq : #(G.neighborSet x) = #(G.neighborSet y)
      · exact Or.inr ⟨hx, hy, heq⟩
      · exact Or.inl (by rwa [hinf x hx, hinf y hy])

private lemma isInfColoring_iff_isVertexColoring_aux {V : Type u} {G : SimpleGraph V}
    [Finite V] (d : V → Cardinal.{u}) (dw : V → ℕ) (hdw : ∀ x, d x = (dw x : Cardinal.{u})) :
    (∀ ⦃x y : V⦄, G.Adj x y → d x ≠ d y ∨
      ((G.neighborSet x).Infinite ∧ (G.neighborSet y).Infinite ∧
        #(G.neighborSet x) = #(G.neighborSet y))) ↔
      ∀ ⦃x y : V⦄, G.Adj x y → dw x ≠ dw y := by
  constructor
  · intro h x y hxy
    rcases h hxy with hne | ⟨hxinf, _⟩
    · rw [hdw x, hdw y] at hne; exact fun heq ↦ hne (congrArg Nat.cast heq)
    · exact False.elim (hxinf (Set.toFinite _))
  · intro h x y hxy; left; rw [hdw x, hdw y]; exact Nat.cast_injective.ne (h hxy)

private lemma isInfColoring_pullback_iff_aux {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (dG : V → Cardinal.{u}) (dH : W → Cardinal.{v})
    (hd : ∀ x, Cardinal.lift.{v} (dG x) = Cardinal.lift.{u} (dH (e x))) :
    (∀ ⦃x y : V⦄, G.Adj x y → dG x ≠ dG y ∨
      ((G.neighborSet x).Infinite ∧ (G.neighborSet y).Infinite ∧
        #(G.neighborSet x) = #(G.neighborSet y))) ↔
      ∀ ⦃x y : W⦄, H.Adj x y → dH x ≠ dH y ∨
        ((H.neighborSet x).Infinite ∧ (H.neighborSet y).Infinite ∧
          #(H.neighborSet x) = #(H.neighborSet y)) := by
  have hinf : ∀ x : V, (G.neighborSet x).Infinite ↔ (H.neighborSet (e x)).Infinite := fun x ↦ by
    rw [← Set.infinite_coe_iff, ← Set.infinite_coe_iff]; exact (neighborSetEquiv e x).infinite_iff
  have hmk : ∀ x y : V, #(G.neighborSet x) = #(G.neighborSet y) ↔
      #(H.neighborSet (e x)) = #(H.neighborSet (e y)) := fun x y ↦ by
    have hx := Cardinal.lift_mk_eq'.mpr ⟨neighborSetEquiv e x⟩
    have hy := Cardinal.lift_mk_eq'.mpr ⟨neighborSetEquiv e y⟩
    rw [← Cardinal.lift_inj.{u, v} (a := #(G.neighborSet x)) (b := #(G.neighborSet y)), hx, hy,
      Cardinal.lift_inj]
  constructor
  · intro hG x y hxy
    rcases hG (e.symm.map_adj_iff.mpr hxy) with hne | ⟨hx, hy, hm⟩
    · left; intro heq; apply hne; apply Cardinal.lift_inj.{u, v}.mp
      rw [hd, hd, e.apply_symm_apply, e.apply_symm_apply, heq]
    · exact Or.inr ⟨by simpa only [e.apply_symm_apply] using (hinf (e.symm x)).mp hx,
        by simpa only [e.apply_symm_apply] using (hinf (e.symm y)).mp hy,
        by simpa only [e.apply_symm_apply] using (hmk (e.symm x) (e.symm y)).mp hm⟩
  · intro hH x y hxy
    rcases hH (e.map_adj_iff.mpr hxy) with hne | ⟨hx, hy, hm⟩
    · left; intro heq; apply hne; apply Cardinal.lift_inj.{v, u}.mp; rw [← hd, ← hd, heq]
    · exact Or.inr ⟨(hinf x).mpr hx, (hinf y).mpr hy, (hmk x y).mpr hm⟩

/-- An edge labeling `ω : G.EdgeLabeling ℕ` is *infinitarily vertex-coloring* if for every edge
`u ~ v`, either `cardinalEdgeWeightedDegree ω u ≠ cardinalEdgeWeightedDegree ω v` or `u` and `v`
have the same infinite degree. -/
def IsInfEdgeColoring {V : Type u} {G : SimpleGraph V} (ω : G.EdgeLabeling ℕ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v →
    cardinalEdgeWeightedDegree ω u ≠ cardinalEdgeWeightedDegree ω v ∨
      ((G.neighborSet u).Infinite ∧ (G.neighborSet v).Infinite ∧
        #(G.neighborSet u) = #(G.neighborSet v))

lemma isInfEdgeColoring_def {V : Type u} {G : SimpleGraph V} (ω : G.EdgeLabeling ℕ) :
    IsInfEdgeColoring ω =
      (∀ ⦃u v : V⦄, G.Adj u v →
        cardinalEdgeWeightedDegree ω u ≠ cardinalEdgeWeightedDegree ω v ∨
          ((G.neighborSet u).Infinite ∧ (G.neighborSet v).Infinite ∧
            #(G.neighborSet u) = #(G.neighborSet v))) := by
  rfl

@[simp, grind =]
lemma isInfEdgeColoring_iff {V : Type u} {G : SimpleGraph V} {ω : G.EdgeLabeling ℕ} :
    IsInfEdgeColoring ω ↔
      ∀ ⦃u v : V⦄, G.Adj u v →
        cardinalEdgeWeightedDegree ω u ≠ cardinalEdgeWeightedDegree ω v ∨
          ((G.neighborSet u).Infinite ∧ (G.neighborSet v).Infinite ∧
            #(G.neighborSet u) = #(G.neighborSet v)) := by
  rfl

/-- On finite graphs, `IsInfEdgeColoring` coincides with `EdgeLabeling.IsVertexColoring`. -/
theorem isInfEdgeColoring_iff_isVertexColoring {V : Type u} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (ω : G.EdgeLabeling ℕ) :
    IsInfEdgeColoring ω ↔ ω.IsVertexColoring :=
  isInfColoring_iff_isVertexColoring_aux (cardinalEdgeWeightedDegree ω) ω.weightedDegree
    (cardinalEdgeWeightedDegree_eq_weightedDegree ω)

/-- With positive edge weights, `IsInfEdgeColoring` reduces to edges with finite-degree
endpoints. -/
theorem isInfEdgeColoring_iff_finite_endpoints {V : Type u} {G : SimpleGraph V}
    (ω : G.EdgeLabeling ℕ) (hpos : ∀ e : G.edgeSet, 1 ≤ ω e) :
    IsInfEdgeColoring ω ↔
      ∀ ⦃u v : V⦄, G.Adj u v → (G.neighborSet u).Finite → (G.neighborSet v).Finite →
        cardinalEdgeWeightedDegree ω u ≠ cardinalEdgeWeightedDegree ω v :=
  isInfColoring_iff_finite_endpoints_aux (cardinalEdgeWeightedDegree ω)
    (fun _ hx ↦ cardinalEdgeWeightedDegree_lt_aleph0_of_finite ω hx)
    (fun _ hx ↦ cardinalEdgeWeightedDegree_eq_mk_neighborSet_of_infinite ω hx
      fun _ h ↦ hpos ⟨s(_, _), h⟩)

/-- A total weighting `ω : G.TotalWeighting ℕ` is *infinitarily vertex-coloring* if for every edge
`u ~ v`, either `cardinalWeightedDegree ω u ≠ cardinalWeightedDegree ω v` or `u` and `v` have the
same infinite degree (`main.tex`, line 65). -/
def IsInfTotalColoring {V : Type u} {G : SimpleGraph V} (ω : G.TotalWeighting ℕ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v →
    cardinalWeightedDegree ω u ≠ cardinalWeightedDegree ω v ∨
      ((G.neighborSet u).Infinite ∧ (G.neighborSet v).Infinite ∧
        #(G.neighborSet u) = #(G.neighborSet v))

lemma isInfTotalColoring_def {V : Type u} {G : SimpleGraph V} (ω : G.TotalWeighting ℕ) :
    IsInfTotalColoring ω =
      (∀ ⦃u v : V⦄, G.Adj u v →
        cardinalWeightedDegree ω u ≠ cardinalWeightedDegree ω v ∨
          ((G.neighborSet u).Infinite ∧ (G.neighborSet v).Infinite ∧
            #(G.neighborSet u) = #(G.neighborSet v))) := by
  rfl

@[simp, grind =]
lemma isInfTotalColoring_iff {V : Type u} {G : SimpleGraph V} {ω : G.TotalWeighting ℕ} :
    IsInfTotalColoring ω ↔
      ∀ ⦃u v : V⦄, G.Adj u v →
        cardinalWeightedDegree ω u ≠ cardinalWeightedDegree ω v ∨
          ((G.neighborSet u).Infinite ∧ (G.neighborSet v).Infinite ∧
            #(G.neighborSet u) = #(G.neighborSet v)) := by
  rfl

/-- On finite graphs, `IsInfTotalColoring` coincides with `TotalWeighting.IsVertexColoring`. -/
theorem isInfTotalColoring_iff_isVertexColoring {V : Type u} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (ω : G.TotalWeighting ℕ) :
    IsInfTotalColoring ω ↔ ω.IsVertexColoring :=
  isInfColoring_iff_isVertexColoring_aux (cardinalWeightedDegree ω) ω.weightedDegree
    (cardinalWeightedDegree_eq_weightedDegree ω)

/-- With positive edge weights, `IsInfTotalColoring` reduces to edges with finite-degree
endpoints (`main.tex`, lines 101 and 109). -/
theorem isInfTotalColoring_iff_finite_endpoints {V : Type u} {G : SimpleGraph V}
    (ω : G.TotalWeighting ℕ) (hpos : ∀ e : G.edgeSet, 1 ≤ ω.edge e) :
    IsInfTotalColoring ω ↔
      ∀ ⦃u v : V⦄, G.Adj u v → (G.neighborSet u).Finite → (G.neighborSet v).Finite →
        cardinalWeightedDegree ω u ≠ cardinalWeightedDegree ω v :=
  isInfColoring_iff_finite_endpoints_aux (cardinalWeightedDegree ω)
    (fun _ hx ↦ cardinalWeightedDegree_lt_aleph0_of_finite ω hx)
    (fun _ hx ↦ cardinalWeightedDegree_eq_mk_neighborSet_of_infinite ω hx
      fun _ h ↦ hpos ⟨s(_, _), h⟩)

/-- Adding constant vertex weight `1` preserves and reflects infinitary coloring (`main.tex`,
line 65). -/
theorem isInfTotalColoring_ofEdgeLabeling_iff {V : Type u} {G : SimpleGraph V}
    (ω : G.EdgeLabeling ℕ) :
    IsInfTotalColoring (SimpleGraph.TotalWeighting.ofEdgeLabeling ω) ↔ IsInfEdgeColoring ω := by
  refine forall₃_congr fun u v _ ↦ or_congr_left ?_
  rw [cardinalWeightedDegree_ofEdgeLabeling, cardinalWeightedDegree_ofEdgeLabeling]
  exact not_congr
    (by rw [add_comm 1, add_comm 1 (cardinalEdgeWeightedDegree ω v), Cardinal.add_one_inj])

/-- Graph isomorphisms preserve and reflect `IsInfEdgeColoring` under pullback. -/
theorem isInfEdgeColoring_pullback_iff {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ω : H.EdgeLabeling ℕ) :
    IsInfEdgeColoring (ω.pullback e.toHom) ↔ IsInfEdgeColoring ω :=
  isInfColoring_pullback_iff_aux e _ _ (fun x ↦ lift_cardinalEdgeWeightedDegree_pullback e ω x)

/-- Graph isomorphisms preserve and reflect `IsInfTotalColoring` under pullback. -/
theorem isInfTotalColoring_pullback_iff {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ω : H.TotalWeighting ℕ) :
    IsInfTotalColoring (ω.pullback e.toHom) ↔ IsInfTotalColoring ω :=
  isInfColoring_pullback_iff_aux e _ _ (fun x ↦ lift_cardinalWeightedDegree_pullback e ω x)

/-! ### 3. Infinitary `k`-Weightings, Bounded/Positive Lists, and `L`-Weightings -/

/-- A simple graph `G` admits an infinitary `k`-weighting (`main.tex`, lines 45 and 59–63). -/
def HasInfVertexColoringWeighting {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ ω : G.EdgeLabeling ℕ, ω.IsKWeighting k ∧ IsInfEdgeColoring ω

lemma hasInfVertexColoringWeighting_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    HasInfVertexColoringWeighting G k =
      (∃ ω : G.EdgeLabeling ℕ, ω.IsKWeighting k ∧ IsInfEdgeColoring ω) := by
  rfl

@[simp, grind =]
lemma hasInfVertexColoringWeighting_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    HasInfVertexColoringWeighting G k ↔
      ∃ ω : G.EdgeLabeling ℕ, ω.IsKWeighting k ∧ IsInfEdgeColoring ω := by
  rfl

/-- Monotonicity of `HasInfVertexColoringWeighting` in `k`. -/
theorem HasInfVertexColoringWeighting.mono {V : Type*} {G : SimpleGraph V} {k l : ℕ}
    (hk : HasInfVertexColoringWeighting G k) (hkl : k ≤ l) :
    HasInfVertexColoringWeighting G l := by
  obtain ⟨ω, hωk, hωc⟩ := hk
  exact ⟨ω, hωk.mono hkl, hωc⟩

/-- Every edgeless graph `⊥` admits an infinitary `k`-weighting. -/
theorem hasInfVertexColoringWeighting_bot {V : Type*} (k : ℕ) :
    HasInfVertexColoringWeighting (⊥ : SimpleGraph V) k :=
  ⟨fun _ ↦ 1, fun e ↦ False.elim (by simpa using e.2), fun _ _ h ↦ False.elim h⟩

/-- Graph isomorphisms preserve and reflect `HasInfVertexColoringWeighting`. -/
theorem hasInfVertexColoringWeighting_iso_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) :
    HasInfVertexColoringWeighting G k ↔ HasInfVertexColoringWeighting H k :=
  ⟨fun ⟨ω, hωk, hωc⟩ ↦ ⟨ω.pullback e.symm.toHom, (e.symm.isKWeighting_pullback_iff ω k).mpr hωk,
      (isInfEdgeColoring_pullback_iff e.symm ω).mpr hωc⟩,
    fun ⟨ω, hωk, hωc⟩ ↦ ⟨ω.pullback e.toHom, (e.isKWeighting_pullback_iff ω k).mpr hωk,
      (isInfEdgeColoring_pullback_iff e ω).mpr hωc⟩⟩

/-- On finite graphs, `HasInfVertexColoringWeighting` agrees with
`SimpleGraph.HasVertexColoringWeighting`. -/
theorem hasInfVertexColoringWeighting_iff_hasVertexColoringWeighting {V : Type*} (G : SimpleGraph V)
    [Finite V] (k : ℕ) :
    HasInfVertexColoringWeighting G k ↔ G.HasVertexColoringWeighting k := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [SimpleGraph.hasVertexColoringWeighting_iff, hasInfVertexColoringWeighting_iff]
  exact exists_congr fun ω ↦ and_congr_right' (isInfEdgeColoring_iff_isVertexColoring ω)

/-- A natural-number list assignment `(L_V, L_E)` on `G` is *positive* if all list entries satisfy
`1 ≤ x`. -/
def IsPositiveWeightLists {V : Type*} (G : SimpleGraph V) (L_V : V → Finset ℕ)
    (L_E : G.edgeSet → Finset ℕ) : Prop :=
  (∀ v, ∀ x ∈ L_V v, 1 ≤ x) ∧ ∀ e, ∀ x ∈ L_E e, 1 ≤ x

lemma isPositiveWeightLists_def {V : Type*} (G : SimpleGraph V) (L_V : V → Finset ℕ)
    (L_E : G.edgeSet → Finset ℕ) :
    IsPositiveWeightLists G L_V L_E =
      ((∀ v, ∀ x ∈ L_V v, 1 ≤ x) ∧ ∀ e, ∀ x ∈ L_E e, 1 ≤ x) := by
  rfl

@[simp, grind =]
lemma isPositiveWeightLists_iff {V : Type*} {G : SimpleGraph V} {L_V : V → Finset ℕ}
    {L_E : G.edgeSet → Finset ℕ} :
    IsPositiveWeightLists G L_V L_E ↔
      (∀ v, ∀ x ∈ L_V v, 1 ≤ x) ∧ ∀ e, ∀ x ∈ L_E e, 1 ≤ x := by
  rfl

/-- Restricting a positive list assignment to an induced subgraph remains positive. -/
theorem IsPositiveWeightLists.induce {V : Type*} {G : SimpleGraph V} {L_V : V → Finset ℕ}
    {L_E : G.edgeSet → Finset ℕ} (h : IsPositiveWeightLists G L_V L_E) (S : Set V) :
    IsPositiveWeightLists (G.induce S) (fun v ↦ L_V v.1)
      (fun e ↦ L_E ((SimpleGraph.Embedding.induce S).toHom.mapEdgeSet e)) :=
  ⟨fun v x hx ↦ h.1 v.1 x hx, fun _ x hx ↦ h.2 _ x hx⟩

/-- A total list assignment `(L_V, L_E)` on `G` is *`k`-bounded* if every vertex list and every
edge list is contained in `{1, ..., k}` (`main.tex`, line 65). -/
def IsWeightListBound {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (L_V : V → Finset ℕ) (L_E : G.edgeSet → Finset ℕ) : Prop :=
  (∀ v, L_V v ⊆ Finset.Icc 1 k) ∧ ∀ e, L_E e ⊆ Finset.Icc 1 k

lemma isWeightListBound_def {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (L_V : V → Finset ℕ) (L_E : G.edgeSet → Finset ℕ) :
    IsWeightListBound G k L_V L_E =
      ((∀ v, L_V v ⊆ Finset.Icc 1 k) ∧ ∀ e, L_E e ⊆ Finset.Icc 1 k) := by
  rfl

@[simp, grind =]
lemma isWeightListBound_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {L_V : V → Finset ℕ} {L_E : G.edgeSet → Finset ℕ} :
    IsWeightListBound G k L_V L_E ↔
      (∀ v, L_V v ⊆ Finset.Icc 1 k) ∧ ∀ e, L_E e ⊆ Finset.Icc 1 k := by
  rfl

/-- Every `k`-bounded list assignment on `G` is positive (`1 ≤ x` for all list entries). -/
theorem IsWeightListBound.isPositiveWeightLists {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {L_V : V → Finset ℕ} {L_E : G.edgeSet → Finset ℕ}
    (h : IsWeightListBound G k L_V L_E) :
    IsPositiveWeightLists G L_V L_E :=
  ⟨fun v _ hx ↦ (Finset.mem_Icc.mp (h.1 v hx)).1,
   fun e _ hx ↦ (Finset.mem_Icc.mp (h.2 e hx)).1⟩

/-- Restricting a `k`-bounded list assignment to an induced subgraph preserves `k`-boundedness. -/
theorem IsWeightListBound.induce {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {L_V : V → Finset ℕ} {L_E : G.edgeSet → Finset ℕ}
    (h : IsWeightListBound G k L_V L_E) (S : Set V) :
    IsWeightListBound (G.induce S) k (SimpleGraph.restrictVertexLists L_V S)
      (SimpleGraph.restrictEdgeLists G L_E S) :=
  ⟨fun v ↦ h.1 v.1, fun e ↦ h.2 ((SimpleGraph.Embedding.induce S).toHom.mapEdgeSet e)⟩

/-- Increasing the upper bound `k` preserves `IsWeightListBound`. -/
theorem IsWeightListBound.mono {V : Type*} {G : SimpleGraph V} {k l : ℕ}
    {L_V : V → Finset ℕ} {L_E : G.edgeSet → Finset ℕ}
    (h : IsWeightListBound G k L_V L_E) (hkl : k ≤ l) :
    IsWeightListBound G l L_V L_E :=
  ⟨fun v ↦ (h.1 v).trans (Finset.Icc_subset_Icc_right hkl),
   fun e ↦ (h.2 e).trans (Finset.Icc_subset_Icc_right hkl)⟩

/-- A simple graph `G` admits an *infinitary `L`-weighting* from `(L_V, L_E)` (`main.tex`,
line 65). -/
def HasInfTotalListWeighting {V : Type*} (G : SimpleGraph V) (L_V : V → Finset ℕ)
    (L_E : G.edgeSet → Finset ℕ) : Prop :=
  ∃ ω : G.TotalWeighting ℕ, ω.IsFromLists L_V L_E ∧ IsInfTotalColoring ω

lemma hasInfTotalListWeighting_def {V : Type*} (G : SimpleGraph V) (L_V : V → Finset ℕ)
    (L_E : G.edgeSet → Finset ℕ) :
    HasInfTotalListWeighting G L_V L_E =
      (∃ ω : G.TotalWeighting ℕ, ω.IsFromLists L_V L_E ∧ IsInfTotalColoring ω) := by
  rfl

@[simp, grind =]
lemma hasInfTotalListWeighting_iff {V : Type*} {G : SimpleGraph V} {L_V : V → Finset ℕ}
    {L_E : G.edgeSet → Finset ℕ} :
    HasInfTotalListWeighting G L_V L_E ↔
      ∃ ω : G.TotalWeighting ℕ, ω.IsFromLists L_V L_E ∧ IsInfTotalColoring ω := by
  rfl

/-- On finite graphs, `HasInfTotalListWeighting` coincides with
`SimpleGraph.HasTotalListWeighting`. -/
theorem hasInfTotalListWeighting_iff_hasTotalListWeighting {V : Type*} (G : SimpleGraph V)
    [Finite V] (L_V : V → Finset ℕ) (L_E : G.edgeSet → Finset ℕ) :
    HasInfTotalListWeighting G L_V L_E ↔ G.HasTotalListWeighting L_V L_E := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [SimpleGraph.hasTotalListWeighting_iff, hasInfTotalListWeighting_iff]
  exact exists_congr fun ω ↦ and_congr_right' (isInfTotalColoring_iff_isVertexColoring ω)

/-- Monotonicity of `HasInfTotalListWeighting` under enlarging the lists. -/
theorem HasInfTotalListWeighting.mono {V : Type*} {G : SimpleGraph V} {L_V L_V' : V → Finset ℕ}
    {L_E L_E' : G.edgeSet → Finset ℕ} (h : HasInfTotalListWeighting G L_V L_E)
    (hV : ∀ v, L_V v ⊆ L_V' v) (hE : ∀ e, L_E e ⊆ L_E' e) :
    HasInfTotalListWeighting G L_V' L_E' := by
  obtain ⟨ω, hlists, hcol⟩ := h
  exact ⟨ω, hlists.mono hV hE, hcol⟩

/-- Setting `L_v = {1}` and `L_e = {1, ..., k}` recovers infinitary `k`-edge-weightings from
infinitary total list weightings (`main.tex`, lines 65 and 114). -/
theorem HasInfVertexColoringWeighting.of_hasInfTotalListWeighting_singleton_one
    {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : HasInfTotalListWeighting G (fun _ ↦ {1}) (fun _ ↦ Finset.Icc 1 k)) :
    HasInfVertexColoringWeighting G k := by
  obtain ⟨ω, hlists, hcol⟩ := h
  have heq : ω = SimpleGraph.TotalWeighting.ofEdgeLabeling ω.edge :=
    SimpleGraph.TotalWeighting.ext (funext fun v ↦ Finset.mem_singleton.mp (hlists.1 v)) rfl
  rw [heq, isInfTotalColoring_ofEdgeLabeling_iff] at hcol
  exact ⟨ω.edge, fun e ↦ Finset.mem_Icc.mp (hlists.2 e), hcol⟩

private def connectedComponent_induce_neighborSet_eqv {V : Type u} {G : SimpleGraph V}
    (c : G.ConnectedComponent) (x : c.supp) :
    (G.induce c.supp).neighborSet x ≃ G.neighborSet x.1 where
  toFun := fun y ↦ ⟨y.1.1, y.2⟩
  invFun := fun w ↦ ⟨⟨w.1, c.mem_supp_of_adj_mem_supp x.2 w.2⟩, w.2⟩
  left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
  right_inv := fun _ ↦ Subtype.ext rfl

private lemma totalWeighting_induce_component_cardinalWeightedDegree {V : Type u}
    {G : SimpleGraph V} (c : G.ConnectedComponent)
    (ω₁ : G.TotalWeighting ℕ) (ω₂ : (G.induce c.supp).TotalWeighting ℕ)
    (hvert : ∀ x : c.supp, ω₂.vertex x = ω₁.vertex x.1)
    (hedge : ∀ x y : c.supp, ∀ h : G.Adj x.1 y.1, ω₂.edge.get x y h = ω₁.edge.get x.1 y.1 h)
    (x : c.supp) : cardinalWeightedDegree ω₂ x = cardinalWeightedDegree ω₁ x.1 := by
  rw [cardinalWeightedDegree_def, cardinalWeightedDegree_def, hvert x,
    cardinalEdgeWeightedDegree_def, cardinalEdgeWeightedDegree_def]
  congr 1
  simpa only [Cardinal.lift_id] using cardinal_sum_natCast_congr
    (connectedComponent_induce_neighborSet_eqv c x)
    (fun y ↦ ω₂.edge.get x y.1 y.2) (fun w ↦ ω₁.edge.get x.1 w.1 w.2)
    (fun y ↦ hedge x y.1 y.2)

/-- An arbitrary simple graph admits an infinitary `L`-weighting if and only if each connected
component does. -/
theorem hasInfTotalListWeighting_iff_forall_connectedComponent {V : Type*} (G : SimpleGraph V)
    (L_V : V → Finset ℕ) (L_E : G.edgeSet → Finset ℕ) :
    HasInfTotalListWeighting G L_V L_E ↔
      ∀ c : G.ConnectedComponent,
        HasInfTotalListWeighting (G.induce c.supp) (fun v ↦ L_V v.1)
          (fun e ↦ L_E ((SimpleGraph.Embedding.induce c.supp).toHom.mapEdgeSet e)) := by
  classical
  refine ⟨fun ⟨ω, hlists, hcol⟩ c ↦ ?_, fun hcomps ↦ ?_⟩
  · let ωc := ω.pullback (SimpleGraph.Embedding.induce c.supp).toHom
    refine ⟨ωc, ⟨fun x ↦ hlists.1 x.1, fun _ ↦ hlists.2 _⟩, fun x y hxy ↦ ?_⟩
    have hx := totalWeighting_induce_component_cardinalWeightedDegree c ω ωc
      (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) x
    have hy := totalWeighting_induce_component_cardinalWeightedDegree c ω ωc
      (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) y
    have eqvx := connectedComponent_induce_neighborSet_eqv c x
    have eqvy := connectedComponent_induce_neighborSet_eqv c y
    rcases hcol hxy with hne | ⟨_, _, hmk⟩
    · exact Or.inl (by rwa [hx, hy])
    · exact Or.inr ⟨by rwa [← Set.infinite_coe_iff, eqvx.infinite_iff, Set.infinite_coe_iff],
        by rwa [← Set.infinite_coe_iff, eqvy.infinite_iff, Set.infinite_coe_iff],
        by rw [Cardinal.mk_congr eqvx, Cardinal.mk_congr eqvy]; exact hmk⟩
  · choose ωc hclists hccol using hcomps
    let ω := SimpleGraph.TotalWeighting.glueComponents ωc
    refine ⟨ω, SimpleGraph.TotalWeighting.glueComponents_isFromLists ωc hclists, fun x y hxy ↦ ?_⟩
    set c := G.connectedComponentMk x
    have hy : y ∈ c.supp := c.mem_supp_of_adj_mem_supp rfl hxy
    have hx := totalWeighting_induce_component_cardinalWeightedDegree c ω (ωc c)
      (SimpleGraph.TotalWeighting.glueComponents_vertex ωc c)
      (SimpleGraph.TotalWeighting.glueComponents_edge_get ωc c) ⟨x, rfl⟩
    have hy' := totalWeighting_induce_component_cardinalWeightedDegree c ω (ωc c)
      (SimpleGraph.TotalWeighting.glueComponents_vertex ωc c)
      (SimpleGraph.TotalWeighting.glueComponents_edge_get ωc c) ⟨y, hy⟩
    have eqvx := connectedComponent_induce_neighborSet_eqv c ⟨x, rfl⟩
    have eqvy := connectedComponent_induce_neighborSet_eqv c ⟨y, hy⟩
    rcases hccol c (u := ⟨x, rfl⟩) (v := ⟨y, hy⟩) hxy with hne | ⟨_, _, hmk⟩
    · exact Or.inl (by rwa [← hx, ← hy'])
    · exact Or.inr ⟨by rwa [← Set.infinite_coe_iff, ← eqvx.infinite_iff, Set.infinite_coe_iff],
        by rwa [← Set.infinite_coe_iff, ← eqvy.infinite_iff, Set.infinite_coe_iff],
        by rw [← Cardinal.mk_congr eqvx, ← Cardinal.mk_congr eqvy]; exact hmk⟩

/-! ### 4. Sanity and Sharpness Witnesses -/

/-- Positive witness: `completeBipartiteGraph Unit α` (for any infinite `α`) has no isolated
edge. -/
theorem hasNoIsolatedEdge_completeBipartiteGraph_unit {α : Type*} [Infinite α] :
    (completeBipartiteGraph Unit α).HasNoIsolatedEdge := by
  rw [SimpleGraph.hasNoIsolatedEdge_iff_forall_adj_exists_other_adj]
  rintro (⟨⟩ | a) (⟨⟩ | b) hab
  · simp at hab
  · obtain ⟨c, hc⟩ := exists_ne b; exact Or.inl ⟨Sum.inr c, by simp [hc], by simp⟩
  · obtain ⟨c, hc⟩ := exists_ne a; exact Or.inr ⟨Sum.inr c, by simp [hc], by simp⟩
  · simp at hab

/-- Positive witness: `completeBipartiteGraph Unit α` (`[Infinite α]`) admits an infinitary
`1`-weighting. -/
theorem hasInfVertexColoringWeighting_completeBipartiteGraph_unit_one {α : Type*} [Infinite α] :
    HasInfVertexColoringWeighting (completeBipartiteGraph Unit α) 1 := by
  let ω : (completeBipartiteGraph Unit α).EdgeLabeling ℕ := fun _ ↦ 1
  refine ⟨ω, fun _ ↦ ⟨le_rfl, le_rfl⟩, ?_⟩
  have hhub_inf : ((completeBipartiteGraph Unit α).neighborSet (Sum.inl ())).Infinite :=
    Set.infinite_of_injective_forall_mem Sum.inr_injective fun _ ↦ by simp
  have hleaf_fin : ∀ a : α, ((completeBipartiteGraph Unit α).neighborSet (Sum.inr a)).Finite :=
    fun _ ↦ (Set.finite_singleton (Sum.inl ())).subset fun w hw ↦ by
      rcases w with ⟨⟩ | _ <;> simp_all
  have hlt : ∀ a : α,
      cardinalEdgeWeightedDegree ω (Sum.inr a) <
        cardinalEdgeWeightedDegree ω (Sum.inl ()) := fun a ↦
    (cardinalEdgeWeightedDegree_lt_aleph0_of_finite ω (hleaf_fin a)).trans_le
      (by rw [cardinalEdgeWeightedDegree_eq_mk_neighborSet_of_infinite ω hhub_inf
            (fun _ _ ↦ le_rfl)]
          exact Cardinal.aleph0_le_mk_set.mpr hhub_inf)
  rintro (⟨⟩ | a) (⟨⟩ | b) hab <;> [simp at hab; exact Or.inl (hlt b).ne';
    exact Or.inl (hlt a).ne; simp at hab]

/-- Positive witness: `completeBipartiteGraph Unit α` (`[Infinite α]`) admits an infinitary
`3`-weighting. -/
theorem hasInfVertexColoringWeighting_completeBipartiteGraph_unit_three {α : Type*} [Infinite α] :
    HasInfVertexColoringWeighting (completeBipartiteGraph Unit α) 3 :=
  hasInfVertexColoringWeighting_completeBipartiteGraph_unit_one.mono (by omega)

/-- Sanity witness: the `({1}, {1, 2, 3})`-list assignment on `completeBipartiteGraph Unit ℕ` is
`3`-bounded. -/
theorem isWeightListBound_completeBipartite_unit_nat_three :
    IsWeightListBound (completeBipartiteGraph Unit ℕ) 3
      (fun _ ↦ ({1} : Finset ℕ)) (fun _ ↦ Finset.Icc 1 3) :=
  ⟨fun _ ↦ Finset.singleton_subset_iff.mpr (by decide), fun _ ↦ Finset.Subset.rfl⟩

/-- Sanity witness: the infinite star `completeBipartiteGraph Unit ℕ` admits an infinitary total
list weighting from `({1}, {1, 2, 3})`. -/
theorem hasInfTotalListWeighting_completeBipartite_unit_nat_one_three :
    HasInfTotalListWeighting (completeBipartiteGraph Unit ℕ)
      (fun _ ↦ ({1} : Finset ℕ)) (fun _ ↦ Finset.Icc 1 3) := by
  obtain ⟨ω, hω3, hωc⟩ :=
    hasInfVertexColoringWeighting_completeBipartiteGraph_unit_three (α := ℕ)
  exact ⟨SimpleGraph.TotalWeighting.ofEdgeLabeling ω,
    ⟨fun _ ↦ Finset.mem_singleton_self 1, fun e ↦ Finset.mem_Icc.mpr (hω3 e)⟩,
    (isInfTotalColoring_ofEdgeLabeling_iff ω).mpr hωc⟩

/-- Negative witness: $K_2$ admits no infinitary `k`-weighting for any `k`. -/
theorem not_hasInfVertexColoringWeighting_top_fin_two (k : ℕ) :
    ¬ HasInfVertexColoringWeighting (⊤ : SimpleGraph (Fin 2)) k :=
  (hasInfVertexColoringWeighting_iff_hasVertexColoringWeighting _ k).not.mpr
    (SimpleGraph.not_hasVertexColoringWeighting_top_fin_two k)

/-- On the countably infinite complete graph `⊤ : SimpleGraph ℕ`, every positive edge weighting
assigns every vertex the same cardinal weighted degree `ℵ₀`, illustrating why Stawiski's
infinitary condition allows equal weighted degrees across edges whose endpoints share the same
infinite degree (`main.tex`, lines 59–60). -/
theorem cardinalEdgeWeightedDegree_top_nat_eq_aleph0
    (ω : (⊤ : SimpleGraph ℕ).EdgeLabeling ℕ) (hpos : ∀ e, 1 ≤ ω e) (n : ℕ) :
    cardinalEdgeWeightedDegree ω n = ℵ₀ := by
  have hinf : ((⊤ : SimpleGraph ℕ).neighborSet n).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ k + n + 1)
      (fun a b h ↦ by dsimp only at h; omega) fun k ↦ ?_
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.top_adj]
    omega
  rw [cardinalEdgeWeightedDegree_eq_mk_neighborSet_of_infinite ω hinf (fun w h ↦ hpos ⟨s(n, w), h⟩)]
  refine le_antisymm ?_ (Cardinal.aleph0_le_mk_set.mpr hinf)
  exact (Cardinal.mk_subtype_le _).trans_eq Cardinal.mk_nat

end Papers.arxiv_2304_10208
