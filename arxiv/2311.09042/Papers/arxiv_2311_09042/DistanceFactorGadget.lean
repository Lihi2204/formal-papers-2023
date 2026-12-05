module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Čada, Michitaka Furuya, Kenji Kimura,
   Kenta Ozeki, Christopher Purcell, Takamasa Yashima, "A necessary and sufficient condition for
   the existence of a properly coloured $f$-factor in an edge-coloured graph", arXiv:2311.09042,
   https://arxiv.org/abs/2311.09042. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09042.KneserCanonicalColoring
public import Papers.arxiv_2311_09042.RainbowFactorGadget

/-!
# Kneser Distance-$2$ Factor Gadget $\bar{G}_H^c$

Formalizes the linear-palette gadget graph $\bar{G}_H^c$ from Section 3 of Čada, Furuya, Kimura,
Ozeki, Purcell, and Yashima (`arXiv:2311.09042`, Theorem 5), using at most $2r - 1$ edge colours
built from copies of the canonically coloured Kneser graph $KG(2r - 1, r - 1)$
(`KneserCanonicalColoring.lean`), and proves that $\bar{G}_H^c$ admits a distance-$2$-coloured
$r$-factor if and only if the underlying $\binom{2r - 1}{r - 1}$-regular $3$-uniform hypergraph
$H$ admits a $1$-in-$3$-colouring.

## Main declarations

- `Papers.arxiv_2311_09042.BarGHVert`, `Papers.arxiv_2311_09042.barGHVertEquivSum`,
  `Papers.arxiv_2311_09042.card_barGHVert`: vertex type of $\bar{G}_H^c$, sum equivalence, and
  exact vertex count $2 |V| \binom{2r - 1}{r - 1}^2 + |E(H)|$.
- `Papers.arxiv_2311_09042.barGHGraph`, `Papers.arxiv_2311_09042.barGHColoring`,
  `Papers.arxiv_2311_09042.barGHFactor`: underlying simple graph $\bar{G}_H$, $(2r - 1)$-edge
  colouring $c$, and canonical distance-$2$-coloured $r$-factor $F_\phi$ associated to a
  $1$-in-$3$-colouring $\phi$ of $H$.
- `Papers.arxiv_2311_09042.isDistanceColoredFFactor_barGHFactor`: forward construction showing
  that a $1$-in-$3$-colouring $\phi$ yields a distance-$2$-coloured $r$-factor of $\bar{G}_H^c$.
- `Papers.arxiv_2311_09042.hasDistanceColoredFFactor_barGHGraph_iff`: main bidirectional
  equivalence (`main.tex:1021-1055`): for $r \ge 2$, $\bar{G}_H^c$ has a distance-$2$-coloured
  $r$-factor iff $H$ has a $1$-in-$3$-colouring.

## Source correspondence

- Section 3, Theorem 5 (`main.tex:960-1055`): construction of $\bar{G}_H^c$
  with palette size $2r - 1$, forward construction of $F_\phi$, and backward extraction of a
  $1$-in-$3$-colouring $\phi_F$ via the colour-separation argument at $\bar{x}_i$ and connectedness
  of the central Kneser gadget.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09042

open SimpleGraph Finset

/-! ### Construction of $\bar{G}_H^c$ -/

section BarGadgetDef

variable {V : Type*}

/-- Vertex type of $\bar{G}_H^c$: vertices `qVert x i X` ($x_i^X \in Q_i^x$, with
$x_i = x_i^{A_0}$), vertices `qBarVert x i X` ($\bar{x}_i^X \in \bar{Q}_i^x$, with
$\bar{x}_i = \bar{x}_i^{B_0}$), and hyperedge vertices `edgeVert e` ($v_e$). -/
inductive BarGHVert (V : Type*) (r : ℕ) (H : TauCeti.UniformHypergraph 3 V) where
  | qVert (x : V) (i : Fin ((2 * r - 1).choose (r - 1))) (X : KVert r)
  | qBarVert (x : V) (i : Fin ((2 * r - 1).choose (r - 1))) (X : KVert r)
  | edgeVert (e : H.edges)
  deriving DecidableEq

/-- Explicit equivalence between `BarGHVert V r H` and a sum of finite products. -/
def barGHVertEquivSum (V : Type*) (r : ℕ) (H : TauCeti.UniformHypergraph 3 V) :
    BarGHVert V r H ≃
      (V × Fin ((2 * r - 1).choose (r - 1)) × KVert r) ⊕
      (V × Fin ((2 * r - 1).choose (r - 1)) × KVert r) ⊕ H.edges where
  toFun
    | .qVert x i X => .inl (x, i, X)
    | .qBarVert x i X => .inr (.inl (x, i, X))
    | .edgeVert e => .inr (.inr e)
  invFun
    | .inl (x, i, X) => .qVert x i X
    | .inr (.inl (x, i, X)) => .qBarVert x i X
    | .inr (.inr e) => .edgeVert e
  left_inv | .qVert _ _ _ => rfl | .qBarVert _ _ _ => rfl | .edgeVert _ => rfl
  right_inv | .inl (_, _, _) => rfl | .inr (.inl (_, _, _)) => rfl | .inr (.inr _) => rfl

instance instFintypeBarGHVert [Fintype V] {r : ℕ}
    {H : TauCeti.UniformHypergraph 3 V} : Fintype (BarGHVert V r H) :=
  Fintype.ofEquiv _ (barGHVertEquivSum V r H).symm

/-- Exact vertex count of $\bar{G}_H^c$:
`|V(barGHGraph)| = 2 * |V| * ((2 * r - 1).choose (r - 1)) ^ 2 + |E(H)|`. -/
theorem card_barGHVert [Fintype V] (r : ℕ) (H : TauCeti.UniformHypergraph 3 V) :
    Fintype.card (BarGHVert V r H) =
      2 * Fintype.card V * ((2 * r - 1).choose (r - 1)) ^ 2 + #H.edges := by
  rw [Fintype.card_congr (barGHVertEquivSum V r H)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
    SimpleGraph.card_finset_card_eq]
  ring

private lemma not_disjoint_self_kVert {r : ℕ} (hr : 2 ≤ r) (X : KVert r) : ¬ Disjoint X.1 X.1 := by
  intro h; have hc := X.2; rw [Disjoint.eq_bot_of_self h] at hc; simp at hc; omega

private def barGHAdj [DecidableEq V] (r : ℕ) (hr : 2 ≤ r) (H : TauCeti.UniformHypergraph 3 V)
    (incOrd : ∀ x : V, Fin ((2 * r - 1).choose (r - 1)) ≃ H.incEdges x)
    (centralIso : Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r) :
    BarGHVert V r H → BarGHVert V r H → Prop
  | .qVert x i X, .qVert y j Y =>
    x = y ∧ ((i = j ∧ Disjoint X.1 Y.1) ∨
      (X = kneserA0 r hr ∧ Y = kneserA0 r hr ∧ Disjoint (centralIso i).1 (centralIso j).1))
  | .qBarVert x i X, .qBarVert y j Y => x = y ∧ i = j ∧ Disjoint X.1 Y.1
  | .qVert x i X, .qBarVert y j Y =>
    x = y ∧ i = j ∧ Y = kneserB0 r hr ∧ Disjoint (kneserA0 r hr).1 X.1
  | .qBarVert x i X, .qVert y j Y =>
    x = y ∧ i = j ∧ X = kneserB0 r hr ∧ Disjoint (kneserA0 r hr).1 Y.1
  | .edgeVert e, .qBarVert x i X | .qBarVert x i X, .edgeVert e =>
    (incOrd x i).1 = e.1 ∧ Disjoint (kneserB0 r hr).1 X.1
  | _, _ => False

/-- The Kneser distance-$2$ gadget graph $\bar{G}_H$ (`main.tex:972-998`). -/
def barGHGraph [DecidableEq V] (r : ℕ) (hr : 2 ≤ r) (H : TauCeti.UniformHypergraph 3 V)
    (incOrd : ∀ x : V, Fin ((2 * r - 1).choose (r - 1)) ≃ H.incEdges x)
    (centralIso : Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r) :
    SimpleGraph (BarGHVert V r H) where
  Adj := barGHAdj r hr H incOrd centralIso
  symm.symm u v h := by
    cases u <;> cases v <;> simp only [barGHAdj] at h ⊢
    · refine ⟨h.1.symm, h.2.imp (fun ⟨hi, hd⟩ ↦ ⟨hi.symm, hd.symm⟩)
        (fun ⟨hX, hY, hd⟩ ↦ ⟨hY, hX, hd.symm⟩)⟩
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2⟩
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2⟩
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    · exact h
    · exact h
  loopless.irrefl u h := by
    cases u <;> simp only [barGHAdj] at h
    · rcases h.2 with ⟨_, hd⟩ | ⟨_, _, hd⟩
      · exact not_disjoint_self_kVert hr _ hd
      · exact not_disjoint_self_kVert hr _ hd
    · exact not_disjoint_self_kVert hr _ h.2.2

section BarAdjSimp

variable [DecidableEq V] {r : ℕ} {hr : 2 ≤ r} {H : TauCeti.UniformHypergraph 3 V}
  {incOrd : ∀ x : V, Fin ((2 * r - 1).choose (r - 1)) ≃ H.incEdges x}
  {centralIso : Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r}

@[simp] lemma barGHGraph_adj_qVert_qVert (x y : V) (i j) (X Y : KVert r) :
    (barGHGraph r hr H incOrd centralIso).Adj (.qVert x i X) (.qVert y j Y) ↔
      x = y ∧ ((i = j ∧ Disjoint X.1 Y.1) ∨
        (X = kneserA0 r hr ∧ Y = kneserA0 r hr ∧ Disjoint (centralIso i).1 (centralIso j).1)) := by
  rfl

@[simp] lemma barGHGraph_adj_qBarVert_qBarVert (x y : V) (i j) (X Y : KVert r) :
    (barGHGraph r hr H incOrd centralIso).Adj (.qBarVert x i X) (.qBarVert y j Y) ↔
      x = y ∧ i = j ∧ Disjoint X.1 Y.1 := by rfl

@[simp] lemma barGHGraph_adj_qVert_qBarVert (x y : V) (i j) (X Y : KVert r) :
    (barGHGraph r hr H incOrd centralIso).Adj (.qVert x i X) (.qBarVert y j Y) ↔
      x = y ∧ i = j ∧ Y = kneserB0 r hr ∧ Disjoint (kneserA0 r hr).1 X.1 := by rfl

@[simp] lemma barGHGraph_adj_qBarVert_qVert (x y : V) (i j) (X Y : KVert r) :
    (barGHGraph r hr H incOrd centralIso).Adj (.qBarVert x i X) (.qVert y j Y) ↔
      x = y ∧ i = j ∧ X = kneserB0 r hr ∧ Disjoint (kneserA0 r hr).1 Y.1 := by rfl

@[simp] lemma barGHGraph_adj_edgeVert_qBarVert (e : H.edges) (x : V) (i) (X : KVert r) :
    (barGHGraph r hr H incOrd centralIso).Adj (.edgeVert e) (.qBarVert x i X) ↔
      (incOrd x i).1 = e.1 ∧ Disjoint (kneserB0 r hr).1 X.1 := by rfl

@[simp] lemma barGHGraph_adj_qBarVert_edgeVert (x : V) (i) (X : KVert r) (e : H.edges) :
    (barGHGraph r hr H incOrd centralIso).Adj (.qBarVert x i X) (.edgeVert e) ↔
      (incOrd x i).1 = e.1 ∧ Disjoint (kneserB0 r hr).1 X.1 := by rfl

@[simp] lemma barGHGraph_not_adj_qVert_edgeVert (x : V) (i) (X : KVert r) (e : H.edges) :
    ¬ (barGHGraph r hr H incOrd centralIso).Adj (.qVert x i X) (.edgeVert e) := by intro h; exact h

@[simp] lemma barGHGraph_not_adj_edgeVert_qVert (e : H.edges) (x : V) (i) (X : KVert r) :
    ¬ (barGHGraph r hr H incOrd centralIso).Adj (.edgeVert e) (.qVert x i X) := by intro h; exact h

@[simp] lemma barGHGraph_not_adj_edgeVert_edgeVert (e₁ e₂ : H.edges) :
    ¬ (barGHGraph r hr H incOrd centralIso).Adj (.edgeVert e₁) (.edgeVert e₂) := by intro h; exact h

instance instDecidableRelBarGHGraphAdj :
    DecidableRel (barGHGraph r hr H incOrd centralIso).Adj := fun u v ↦ by
  cases u <;> cases v
  · exact decidable_of_iff _
      (barGHGraph_adj_qVert_qVert (incOrd := incOrd) (centralIso := centralIso) ..).symm
  · exact decidable_of_iff _
      (barGHGraph_adj_qVert_qBarVert (incOrd := incOrd) (centralIso := centralIso) ..).symm
  · exact isFalse
      (barGHGraph_not_adj_qVert_edgeVert (incOrd := incOrd) (centralIso := centralIso) _ _ _ _)
  · exact decidable_of_iff _
      (barGHGraph_adj_qBarVert_qVert (incOrd := incOrd) (centralIso := centralIso) ..).symm
  · exact decidable_of_iff _
      (barGHGraph_adj_qBarVert_qBarVert (incOrd := incOrd) (centralIso := centralIso) ..).symm
  · exact decidable_of_iff _
      (barGHGraph_adj_qBarVert_edgeVert (incOrd := incOrd) (centralIso := centralIso) ..).symm
  · exact isFalse
      (barGHGraph_not_adj_edgeVert_qVert (incOrd := incOrd) (centralIso := centralIso) _ _ _ _)
  · exact decidable_of_iff _
      (barGHGraph_adj_edgeVert_qBarVert (incOrd := incOrd) (centralIso := centralIso) ..).symm
  · exact isFalse
      (barGHGraph_not_adj_edgeVert_edgeVert (incOrd := incOrd) (centralIso := centralIso) _ _)

end BarAdjSimp

private def barGHColorRaw (r : ℕ) (hr : 2 ≤ r) (H : TauCeti.UniformHypergraph 3 V)
    (centralIso : Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r) :
    BarGHVert V r H → BarGHVert V r H → Fin (2 * r - 1)
  | .qVert _ i X, .qVert _ j Y =>
    if i = j then
      if h : Disjoint X.1 Y.1 then kneserMissing r hr X Y h else ⟨0, by omega⟩
    else
      if h : Disjoint (centralIso i).1 (centralIso j).1 then
        kneserMissing r hr (centralIso i) (centralIso j) h
      else ⟨0, by omega⟩
  | .qBarVert _ _ X, .qBarVert _ _ Y =>
    if h : Disjoint X.1 Y.1 then kneserMissing r hr X Y h else ⟨0, by omega⟩
  | .qVert _ _ X, .qBarVert _ _ _ | .qBarVert _ _ _, .qVert _ _ X =>
    if h : Disjoint (kneserA0 r hr).1 X.1 then kneserMissing r hr (kneserA0 r hr) X h
    else ⟨0, by omega⟩
  | .edgeVert _, .qBarVert _ _ X | .qBarVert _ _ X, .edgeVert _ =>
    if h : Disjoint (kneserB0 r hr).1 X.1 then kneserMissing r hr (kneserB0 r hr) X h
    else ⟨0, by omega⟩
  | _, _ => ⟨0, by omega⟩

private lemma barGHColorRaw_symm (r : ℕ) (hr : 2 ≤ r) (H : TauCeti.UniformHypergraph 3 V)
    (centralIso : Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r) (u v : BarGHVert V r H) :
    barGHColorRaw r hr H centralIso u v = barGHColorRaw r hr H centralIso v u := by
  cases u <;> cases v <;> simp only [barGHColorRaw]
  · rename_i x i X y j Y
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      by_cases h : Disjoint X.1 Y.1
      · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h.symm),
          kneserMissing_symm]
      · rw [dite_eq_right_of_eq_false (eq_false h),
          dite_eq_right_of_eq_false (eq_false fun hs ↦ h hs.symm)]
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      by_cases h : Disjoint (centralIso i).1 (centralIso j).1
      · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h.symm),
          kneserMissing_symm]
      · rw [dite_eq_right_of_eq_false (eq_false h),
          dite_eq_right_of_eq_false (eq_false fun hs ↦ h hs.symm)]
  · rename_i x i X y j Y
    by_cases h : Disjoint X.1 Y.1
    · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h.symm),
        kneserMissing_symm]
    · rw [dite_eq_right_of_eq_false (eq_false h),
        dite_eq_right_of_eq_false (eq_false fun hs ↦ h hs.symm)]

/-- The `(2 * r - 1)`-edge-colouring $c$ of $\bar{G}_H$ (`main.tex:1000-1009`). -/
def barGHColoring [DecidableEq V] (r : ℕ) (hr : 2 ≤ r) (H : TauCeti.UniformHypergraph 3 V)
    (incOrd : ∀ x : V, Fin ((2 * r - 1).choose (r - 1)) ≃ H.incEdges x)
    (centralIso : Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r) :
    (barGHGraph r hr H incOrd centralIso).EdgeLabeling (Fin (2 * r - 1)) :=
  fun e ↦ Sym2.lift ⟨barGHColorRaw r hr H centralIso, barGHColorRaw_symm r hr H centralIso⟩ e.1

section BarColorSimp

variable [DecidableEq V] {r : ℕ} {hr : 2 ≤ r} {H : TauCeti.UniformHypergraph 3 V}
  {incOrd : ∀ x : V, Fin ((2 * r - 1).choose (r - 1)) ≃ H.incEdges x}
  {centralIso : Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r}

@[simp] lemma barGHColoring_qVert_same (x : V) (i) {X Y : KVert r} (hd : Disjoint X.1 Y.1)
    (h : s(BarGHVert.qVert x i X, BarGHVert.qVert x i Y) ∈
      (barGHGraph r hr H incOrd centralIso).edgeSet) :
    barGHColoring r hr H incOrd centralIso ⟨s(.qVert x i X, .qVert x i Y), h⟩ =
      kneserMissing r hr X Y hd := by
  simp [barGHColoring, barGHColorRaw, hd]

@[simp] lemma barGHColoring_central (x : V) {i j}
    (hd : Disjoint (centralIso i).1 (centralIso j).1)
    (h : s(BarGHVert.qVert x i (kneserA0 r hr), BarGHVert.qVert x j (kneserA0 r hr)) ∈
      (barGHGraph r hr H incOrd centralIso).edgeSet) :
    barGHColoring r hr H incOrd centralIso
      ⟨s(.qVert x i (kneserA0 r hr), .qVert x j (kneserA0 r hr)), h⟩ =
      kneserMissing r hr (centralIso i) (centralIso j) hd := by
  have hij : i ≠ j := fun hEq ↦ not_disjoint_self_kVert hr (centralIso i) (hEq ▸ hd)
  simp [barGHColoring, barGHColorRaw, hij, hd]

@[simp] lemma barGHColoring_qBarVert (x : V) (i) {X Y : KVert r} (hd : Disjoint X.1 Y.1)
    (h : s(BarGHVert.qBarVert x i X, BarGHVert.qBarVert x i Y) ∈
      (barGHGraph r hr H incOrd centralIso).edgeSet) :
    barGHColoring r hr H incOrd centralIso ⟨s(.qBarVert x i X, .qBarVert x i Y), h⟩ =
      kneserMissing r hr X Y hd := by
  simp [barGHColoring, barGHColorRaw, hd]

@[simp] lemma barGHColoring_qBarVert_qVert (x : V) (i) {X : KVert r}
    (hd : Disjoint (kneserA0 r hr).1 X.1)
    (h : s(BarGHVert.qBarVert x i (kneserB0 r hr), BarGHVert.qVert x i X) ∈
      (barGHGraph r hr H incOrd centralIso).edgeSet) :
    barGHColoring r hr H incOrd centralIso
      ⟨s(.qBarVert x i (kneserB0 r hr), .qVert x i X), h⟩ =
      kneserMissing r hr (kneserA0 r hr) X hd := by
  simp [barGHColoring, barGHColorRaw, hd]

@[simp] lemma barGHColoring_edgeVert_qBarVert {e : H.edges} {x : V} {i} {X : KVert r}
    (hd : Disjoint (kneserB0 r hr).1 X.1)
    (h : s(BarGHVert.edgeVert e, BarGHVert.qBarVert x i X) ∈
      (barGHGraph r hr H incOrd centralIso).edgeSet) :
    barGHColoring r hr H incOrd centralIso ⟨s(.edgeVert e, .qBarVert x i X), h⟩ =
      kneserMissing r hr (kneserB0 r hr) X hd := by
  simp [barGHColoring, barGHColorRaw, hd]

end BarColorSimp

private def barIncEdgeVert [DecidableEq V] {r : ℕ} {H : TauCeti.UniformHypergraph 3 V}
    (incOrd : ∀ x : V, Fin ((2 * r - 1).choose (r - 1)) ≃ H.incEdges x)
    (x : V) (i : Fin ((2 * r - 1).choose (r - 1))) : BarGHVert V r H :=
  .edgeVert ⟨(incOrd x i).1, (TauCeti.UniformHypergraph.mem_incEdges_iff.mp (incOrd x i).2).1⟩

private def barGHFactorAdj [DecidableEq V] (r : ℕ) (hr : 2 ≤ r) (H : TauCeti.UniformHypergraph 3 V)
    (incOrd : ∀ x : V, Fin ((2 * r - 1).choose (r - 1)) ≃ H.incEdges x)
    (centralIso : Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r) (φ : V → Bool) :
    BarGHVert V r H → BarGHVert V r H → Prop
  | .qVert x i X, .qVert y j Y =>
    x = y ∧ ((i = j ∧ Disjoint X.1 Y.1 ∧
        (φ x = false ∨ (X ≠ kneserA0 r hr ∧ Y ≠ kneserA0 r hr))) ∨
      (X = kneserA0 r hr ∧ Y = kneserA0 r hr ∧
        Disjoint (centralIso i).1 (centralIso j).1 ∧ φ x = true))
  | .qBarVert x i X, .qBarVert y j Y =>
    x = y ∧ i = j ∧ Disjoint X.1 Y.1 ∧
      (φ x = false ∨ (X ≠ kneserB0 r hr ∧ Y ≠ kneserB0 r hr))
  | .qVert x i X, .qBarVert y j Y =>
    x = y ∧ i = j ∧ Y = kneserB0 r hr ∧ Disjoint (kneserA0 r hr).1 X.1 ∧ φ x = true
  | .qBarVert x i X, .qVert y j Y =>
    x = y ∧ i = j ∧ X = kneserB0 r hr ∧ Disjoint (kneserA0 r hr).1 Y.1 ∧ φ x = true
  | .edgeVert e, .qBarVert x i X | .qBarVert x i X, .edgeVert e =>
    (incOrd x i).1 = e.1 ∧ Disjoint (kneserB0 r hr).1 X.1 ∧ φ x = true
  | _, _ => False

/-- The canonical spanning subgraph $F_\phi$ of $\bar{G}_H$ (`main.tex:1021-1033`). -/
def barGHFactor [DecidableEq V] (r : ℕ) (hr : 2 ≤ r) (H : TauCeti.UniformHypergraph 3 V)
    (incOrd : ∀ x : V, Fin ((2 * r - 1).choose (r - 1)) ≃ H.incEdges x)
    (centralIso : Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r) (φ : V → Bool) :
    SimpleGraph (BarGHVert V r H) where
  Adj := barGHFactorAdj r hr H incOrd centralIso φ
  symm.symm u v h := by
    cases u <;> cases v <;> simp only [barGHFactorAdj] at h ⊢
    · rcases h with ⟨rfl, ⟨hi, hd, hcase⟩ | ⟨hX, hY, hd, ht⟩⟩
      · exact ⟨rfl, Or.inl ⟨hi.symm, hd.symm, hcase.imp id And.symm⟩⟩
      · exact ⟨rfl, Or.inr ⟨hY, hX, hd.symm, ht⟩⟩
    · rcases h with ⟨rfl, rfl, hY, hd, ht⟩; exact ⟨rfl, rfl, hY, hd, ht⟩
    · rcases h with ⟨rfl, rfl, hX, hd, ht⟩; exact ⟨rfl, rfl, hX, hd, ht⟩
    · rcases h with ⟨rfl, rfl, hd, hcase⟩; exact ⟨rfl, rfl, hd.symm, hcase.imp id And.symm⟩
    · exact h
    · exact h
  loopless.irrefl u h := by
    cases u <;> simp only [barGHFactorAdj] at h
    · rcases h.2 with ⟨_, hd, _⟩ | ⟨_, _, hd, _⟩
      · exact not_disjoint_self_kVert hr _ hd
      · exact not_disjoint_self_kVert hr _ hd
    · exact not_disjoint_self_kVert hr _ h.2.2.1

lemma barGHFactor_le_barGHGraph [DecidableEq V] (r : ℕ) (hr : 2 ≤ r)
    (H : TauCeti.UniformHypergraph 3 V)
    (incOrd : ∀ x : V, Fin ((2 * r - 1).choose (r - 1)) ≃ H.incEdges x)
    (centralIso : Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r) (φ : V → Bool) :
    barGHFactor r hr H incOrd centralIso φ ≤ barGHGraph r hr H incOrd centralIso := by
  intro u v h
  cases u <;> cases v <;> simp only [barGHFactor, barGHFactorAdj, barGHGraph, barGHAdj] at h ⊢
  · exact ⟨h.1, h.2.imp (fun ⟨hi, hd, _⟩ ↦ ⟨hi, hd⟩) (fun ⟨hX, hY, hd, _⟩ ↦ ⟨hX, hY, hd⟩)⟩
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · exact ⟨h.1, h.2.1, h.2.2.1⟩
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.1, h.2.1⟩

end BarGadgetDef

/-! ### Forward Direction: $1$-in-$3$-Colouring Gives a Distance-$2$-Coloured $r$-Factor -/

section BarForward

variable {V : Type*} [DecidableEq V]

private abbrev BarComp (V : Type*) (r : ℕ) :=
  V ⊕ (V × Fin ((2 * r - 1).choose (r - 1))) ⊕ (V × Fin ((2 * r - 1).choose (r - 1)))

private noncomputable def barCompId {r : ℕ} (hr : 2 ≤ r) {H : TauCeti.UniformHypergraph 3 V}
    (incOrd : ∀ x : V, Fin ((2 * r - 1).choose (r - 1)) ≃ H.incEdges x) {φ : V → Bool}
    (hφ : IsOneInThreeColoring H φ) : BarGHVert V r H → BarComp V r
  | .qVert x i X => if X = kneserA0 r hr ∧ φ x = true then .inl x else .inr (.inl (x, i))
  | .qBarVert x i X =>
    if X = kneserB0 r hr ∧ φ x = true then .inr (.inl (x, i)) else .inr (.inr (x, i))
  | .edgeVert e =>
    let x := (isOneInThreeColoring_iff_existsUnique.mp hφ e.1 e.2).choose
    have hx := (isOneInThreeColoring_iff_existsUnique.mp hφ e.1 e.2).choose_spec.1
    .inr (.inr (x,
      (incOrd x).symm ⟨e.1, TauCeti.UniformHypergraph.mem_incEdges_iff.mpr ⟨e.2, hx.1⟩⟩))

private def barCoord {r : ℕ} (hr : 2 ≤ r) {H : TauCeti.UniformHypergraph 3 V}
    (centralIso : Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r) (φ : V → Bool) :
    BarGHVert V r H → KVert r
  | .qVert x i X => if X = kneserA0 r hr ∧ φ x = true then centralIso i else X
  | .qBarVert x _ X => if X = kneserB0 r hr ∧ φ x = true then kneserA0 r hr else X
  | .edgeVert _ => kneserB0 r hr

private def barBlockVert {r : ℕ} (hr : 2 ≤ r) {H : TauCeti.UniformHypergraph 3 V}
    (incOrd : ∀ x : V, Fin ((2 * r - 1).choose (r - 1)) ≃ H.incEdges x)
    (centralIso : Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r) (φ : V → Bool) :
    BarComp V r → KVert r → BarGHVert V r H
  | .inl x, K => .qVert x (centralIso.symm K) (kneserA0 r hr)
  | .inr (.inl (x, i)), K =>
    if K = kneserA0 r hr ∧ φ x = true then .qBarVert x i (kneserB0 r hr) else .qVert x i K
  | .inr (.inr (x, i)), K =>
    if K = kneserB0 r hr ∧ φ x = true then barIncEdgeVert incOrd x i else .qBarVert x i K

private lemma barCompId_edgeVert_eq {r : ℕ} (hr : 2 ≤ r) {H : TauCeti.UniformHypergraph 3 V}
    (incOrd : ∀ x : V, Fin ((2 * r - 1).choose (r - 1)) ≃ H.incEdges x) {φ : V → Bool}
    (hφ : IsOneInThreeColoring H φ) {e : H.edges} {x : V} {i}
    (he : (incOrd x i).1 = e.1) (hx : φ x = true) :
    barCompId hr incOrd hφ (.edgeVert e) = .inr (.inr (x, i)) := by
  dsimp only [barCompId]
  have huniq := (isOneInThreeColoring_iff_existsUnique.mp hφ e.1 e.2).choose_spec.2
  have hmem : x ∈ e.1 := he ▸ (TauCeti.UniformHypergraph.mem_incEdges_iff.mp (incOrd x i).2).2
  have hxeq := (huniq x ⟨hmem, hx⟩).symm
  congr 2; refine Prod.ext hxeq ?_
  subst hxeq; apply (incOrd _).injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext he.symm

private lemma barBlockVert_left_inv {r : ℕ} (hr : 2 ≤ r) {H : TauCeti.UniformHypergraph 3 V}
    (incOrd : ∀ x : V, Fin ((2 * r - 1).choose (r - 1)) ≃ H.incEdges x)
    (centralIso : Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r) {φ : V → Bool}
    (hφ : IsOneInThreeColoring H φ) (u : BarGHVert V r H) :
    barBlockVert hr incOrd centralIso φ (barCompId hr incOrd hφ u) (barCoord hr centralIso φ u) =
      u := by
  cases u with
  | qVert x i X =>
    by_cases h : X = kneserA0 r hr ∧ φ x = true
    · rcases h with ⟨rfl, hx⟩; simp [barCompId, barCoord, barBlockVert, hx]
    · simp [barCompId, barCoord, barBlockVert, h]
  | qBarVert x i X =>
    by_cases h : X = kneserB0 r hr ∧ φ x = true
    · rcases h with ⟨rfl, hx⟩; simp [barCompId, barCoord, barBlockVert, hx]
    · simp [barCompId, barCoord, barBlockVert, h]
  | edgeVert e =>
    let x := (isOneInThreeColoring_iff_existsUnique.mp hφ e.1 e.2).choose
    have hx := (isOneInThreeColoring_iff_existsUnique.mp hφ e.1 e.2).choose_spec.1
    change barBlockVert hr incOrd centralIso φ
      (.inr (.inr (x, (incOrd x).symm ⟨e.1, TauCeti.UniformHypergraph.mem_incEdges_iff.mpr
        ⟨e.2, hx.1⟩⟩))) (kneserB0 r hr) = .edgeVert e
    dsimp only [barBlockVert, barIncEdgeVert]
    rw [ite_eq_left ⟨rfl, hx.2⟩]
    refine congrArg BarGHVert.edgeVert (Subtype.ext ?_)
    exact congrArg (fun z : H.incEdges x ↦ (z : Finset V)) ((incOrd x).apply_symm_apply _)

private lemma barCompId_barBlockVert {r : ℕ} (hr : 2 ≤ r) {H : TauCeti.UniformHypergraph 3 V}
    (incOrd : ∀ x : V, Fin ((2 * r - 1).choose (r - 1)) ≃ H.incEdges x)
    (centralIso : Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r) {φ : V → Bool}
    (hφ : IsOneInThreeColoring H φ) (u : BarGHVert V r H) (K : KVert r) :
    barCompId hr incOrd hφ (barBlockVert hr incOrd centralIso φ (barCompId hr incOrd hφ u) K) =
      barCompId hr incOrd hφ u ∧
    barCoord hr centralIso φ (barBlockVert hr incOrd centralIso φ (barCompId hr incOrd hφ u) K) =
      K := by
  have hinl : ∀ x, barCompId hr incOrd hφ u = .inl x → φ x = true := by
    intro x hu; cases u with
    | qVert y i X =>
      dsimp only [barCompId] at hu
      split_ifs at hu with h
      · obtain rfl := Sum.inl.inj hu; exact h.2
    | qBarVert y i X =>
      dsimp only [barCompId] at hu
      split_ifs at hu
    | edgeVert e =>
      dsimp only [barCompId] at hu
      cases hu
  cases hb : barCompId hr incOrd hφ u with
  | inl x =>
    have hx := hinl x hb; simp [barBlockVert, barCompId, barCoord, hx]
  | inr q =>
    cases q with
    | inl p =>
      rcases p with ⟨x, i⟩
      by_cases h : K = kneserA0 r hr ∧ φ x = true
      · rcases h with ⟨rfl, hx⟩; simp [barBlockVert, barCompId, barCoord, hx]
      · simp [barBlockVert, barCompId, barCoord, h]
    | inr p =>
      rcases p with ⟨x, i⟩
      by_cases h : K = kneserB0 r hr ∧ φ x = true
      · rcases h with ⟨rfl, hx⟩
        simp only [barBlockVert, hx, ↓reduceIte, barIncEdgeVert, barCoord, and_true]
        exact barCompId_edgeVert_eq hr incOrd hφ rfl hx
      · simp [barBlockVert, barCompId, barCoord, h]

private lemma barGHFactor_adj_iff_block {r : ℕ} (hr : 2 ≤ r) {H : TauCeti.UniformHypergraph 3 V}
    {incOrd : ∀ x : V, Fin ((2 * r - 1).choose (r - 1)) ≃ H.incEdges x}
    {centralIso : Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r} {φ : V → Bool}
    (hφ : IsOneInThreeColoring H φ) (u v : BarGHVert V r H) :
    (barGHFactor r hr H incOrd centralIso φ).Adj u v ↔
      barCompId hr incOrd hφ u = barCompId hr incOrd hφ v ∧
        Disjoint (barCoord hr centralIso φ u).1 (barCoord hr centralIso φ v).1 := by
  constructor
  · intro h
    cases u <;> cases v <;> simp only [barGHFactor, barGHFactorAdj] at h
    · rcases h with ⟨rfl, ⟨rfl, hd, hcase⟩ | ⟨rfl, rfl, hd, ht⟩⟩
      · rcases hcase with hf | ⟨hX, hY⟩
        · simp [barCompId, barCoord, hf, hd]
        · simp [barCompId, barCoord, hX, hY, hd]
      · simp [barCompId, barCoord, ht, hd]
    · rcases h with ⟨rfl, rfl, rfl, hd, ht⟩
      have hX : _ ≠ kneserA0 r hr := fun hEq ↦ not_disjoint_self_kVert hr _ (hEq ▸ hd)
      simp [barCompId, barCoord, hX, ht, hd.symm]
    · rcases h with ⟨rfl, rfl, rfl, hd, ht⟩
      have hY : _ ≠ kneserA0 r hr := fun hEq ↦ not_disjoint_self_kVert hr _ (hEq ▸ hd)
      simp [barCompId, barCoord, hY, ht, hd]
    · rcases h with ⟨rfl, rfl, hd, hcase⟩
      rcases hcase with hf | ⟨hX, hY⟩
      · simp [barCompId, barCoord, hf, hd]
      · simp [barCompId, barCoord, hX, hY, hd]
    · rcases h with ⟨he, hd, ht⟩
      have hX : _ ≠ kneserB0 r hr := fun hEq ↦ not_disjoint_self_kVert hr _ (hEq ▸ hd)
      refine ⟨?_, by simp [barCoord, hX, hd.symm]⟩
      simp only [barCompId, hX, false_and, ↓reduceIte]
      exact (barCompId_edgeVert_eq hr incOrd hφ he ht).symm
    · rcases h with ⟨he, hd, ht⟩
      have hX : _ ≠ kneserB0 r hr := fun hEq ↦ not_disjoint_self_kVert hr _ (hEq ▸ hd)
      refine ⟨?_, by simp [barCoord, hX, hd]⟩
      simp only [barCompId, hX, false_and, ↓reduceIte]
      exact barCompId_edgeVert_eq hr incOrd hφ he ht
  · rintro ⟨hb, hd⟩
    have hu := (barBlockVert_left_inv hr incOrd centralIso hφ u).symm
    have hv := (barBlockVert_left_inv hr incOrd centralIso hφ v).symm
    rw [hu, hv, ← hb]
    have hinl : ∀ x, barCompId hr incOrd hφ u = .inl x → φ x = true := by
      intro x hux; cases u with
      | qVert y i X =>
        dsimp only [barCompId] at hux
        split_ifs at hux with h
        · obtain rfl := Sum.inl.inj hux; exact h.2
      | qBarVert y i X =>
        dsimp only [barCompId] at hux
        split_ifs at hux
      | edgeVert e =>
        dsimp only [barCompId] at hux
        cases hux
    cases hbu : barCompId hr incOrd hφ u with
    | inl x =>
      exact ⟨rfl, Or.inr ⟨rfl, rfl, by simpa using hd, hinl x hbu⟩⟩
    | inr q =>
      cases q with
      | inl p =>
        rcases p with ⟨x, i⟩
        dsimp only [barBlockVert]
        split_ifs with h1 h2 h2
        · exfalso; rw [h1.1, h2.1] at hd; exact not_disjoint_self_kVert hr (kneserA0 r hr) hd
        · exact ⟨rfl, rfl, rfl, h1.1 ▸ hd, h1.2⟩
        · exact ⟨rfl, rfl, rfl, (h2.1 ▸ hd).symm, h2.2⟩
        · refine ⟨rfl, Or.inl ⟨rfl, hd, ?_⟩⟩
          cases hx : φ x
          · exact Or.inl rfl
          · exact Or.inr ⟨fun hEq ↦ h1 ⟨hEq, hx⟩, fun hEq ↦ h2 ⟨hEq, hx⟩⟩
      | inr p =>
        rcases p with ⟨x, i⟩
        dsimp only [barBlockVert, barIncEdgeVert]
        split_ifs with h1 h2 h2
        · exfalso; rw [h1.1, h2.1] at hd; exact not_disjoint_self_kVert hr (kneserB0 r hr) hd
        · exact ⟨rfl, h1.1 ▸ hd, h1.2⟩
        · exact ⟨rfl, (h2.1 ▸ hd).symm, h2.2⟩
        · refine ⟨rfl, rfl, hd, ?_⟩
          cases hx : φ x
          · exact Or.inl rfl
          · exact Or.inr ⟨fun hEq ↦ h1 ⟨hEq, hx⟩, fun hEq ↦ h2 ⟨hEq, hx⟩⟩

private lemma barGHColoring_eq_kneserCanonical {r : ℕ} (hr : 2 ≤ r)
    {H : TauCeti.UniformHypergraph 3 V}
    {incOrd : ∀ x : V, Fin ((2 * r - 1).choose (r - 1)) ≃ H.incEdges x}
    {centralIso : Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r} {φ : V → Bool}
    (hφ : IsOneInThreeColoring H φ) {u v : BarGHVert V r H}
    (h : (barGHFactor r hr H incOrd centralIso φ).Adj u v) :
    barGHColoring r hr H incOrd centralIso
      ⟨s(u, v), (barGHGraph r hr H incOrd centralIso).mem_edgeSet.mpr
        (barGHFactor_le_barGHGraph r hr H incOrd centralIso φ h)⟩ =
    kneserCanonicalColoring r hr
      ⟨s(barCoord hr centralIso φ u, barCoord hr centralIso φ v),
        (SimpleGraph.kneserGraph (Fin (2 * r - 1)) (r - 1)).mem_edgeSet.mpr
          ((SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) _ _).mpr
            ((barGHFactor_adj_iff_block hr hφ u v).mp h).2)⟩ := by
  have hg := barGHFactor_le_barGHGraph r hr H incOrd centralIso φ h
  rw [kneserCanonicalColoring_mk hr]
  cases u <;> cases v <;> simp only [barGHFactor, barGHFactorAdj] at h
  · rcases h with ⟨rfl, ⟨rfl, hd, hcase⟩ | ⟨rfl, rfl, hd, ht⟩⟩
    · rw [barGHColoring_qVert_same _ _ hd]
      rcases hcase with hf | ⟨hX, hY⟩
      · simp [barCoord, hf]
      · simp [barCoord, hX, hY]
    · rw [barGHColoring_central _ hd]; simp [barCoord, ht]
  · rcases h with ⟨rfl, rfl, rfl, hd, ht⟩
    have hX : _ ≠ kneserA0 r hr := fun hEq ↦ not_disjoint_self_kVert hr _ (hEq ▸ hd)
    have hsym : (⟨s(BarGHVert.qVert _ _ _, BarGHVert.qBarVert _ _ (kneserB0 r hr)),
        (barGHGraph r hr H incOrd centralIso).mem_edgeSet.mpr hg⟩ :
        (barGHGraph r hr H incOrd centralIso).edgeSet) =
      ⟨s(BarGHVert.qBarVert _ _ (kneserB0 r hr), BarGHVert.qVert _ _ _),
        (barGHGraph r hr H incOrd centralIso).mem_edgeSet.mpr hg.symm⟩ := Subtype.ext Sym2.eq_swap
    rw [hsym, barGHColoring_qBarVert_qVert _ _ hd]
    simp only [barCoord, hX, false_and, ↓reduceIte, true_and, ht]
    exact (kneserMissing_symm hr hd).symm
  · rcases h with ⟨rfl, rfl, rfl, hd, ht⟩
    have hY : _ ≠ kneserA0 r hr := fun hEq ↦ not_disjoint_self_kVert hr _ (hEq ▸ hd)
    rw [barGHColoring_qBarVert_qVert _ _ hd]
    simp only [barCoord, hY, false_and, ↓reduceIte, true_and, ht]
  · rcases h with ⟨rfl, rfl, hd, hcase⟩
    rw [barGHColoring_qBarVert _ _ hd]
    rcases hcase with hf | ⟨hX, hY⟩
    · simp [barCoord, hf]
    · simp [barCoord, hX, hY]
  · rcases h with ⟨he, hd, ht⟩
    have hX : _ ≠ kneserB0 r hr := fun hEq ↦ not_disjoint_self_kVert hr _ (hEq ▸ hd)
    have hsym : (⟨s(BarGHVert.qBarVert _ _ _, BarGHVert.edgeVert _),
        (barGHGraph r hr H incOrd centralIso).mem_edgeSet.mpr hg⟩ :
        (barGHGraph r hr H incOrd centralIso).edgeSet) =
      ⟨s(BarGHVert.edgeVert _, BarGHVert.qBarVert _ _ _),
        (barGHGraph r hr H incOrd centralIso).mem_edgeSet.mpr hg.symm⟩ := Subtype.ext Sym2.eq_swap
    rw [hsym, barGHColoring_edgeVert_qBarVert hd]
    simp only [barCoord, hX, false_and, ↓reduceIte]
    exact (kneserMissing_symm hr hd).symm
  · rcases h with ⟨he, hd, ht⟩
    have hX : _ ≠ kneserB0 r hr := fun hEq ↦ not_disjoint_self_kVert hr _ (hEq ▸ hd)
    rw [barGHColoring_edgeVert_qBarVert hd]
    simp only [barCoord, hX, false_and, ↓reduceIte]

/-- Forward direction (`main.tex:1021-1033`): if `φ` is a `1`-in-`3`-colouring of `H`, then
`barGHFactor r hr H incOrd centralIso φ` is a distance-`2`-coloured `r`-factor of $\bar{G}_H^c$. -/
theorem isDistanceColoredFFactor_barGHFactor {r : ℕ} (hr : 2 ≤ r)
    (H : TauCeti.UniformHypergraph 3 V)
    (incOrd : ∀ x : V, Fin ((2 * r - 1).choose (r - 1)) ≃ H.incEdges x)
    (centralIso : Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r) {φ : V → Bool}
    (hφ : IsOneInThreeColoring H φ) :
    IsDistanceColoredFFactor (barGHGraph r hr H incOrd centralIso) 2
      (barGHColoring r hr H incOrd centralIso) (fun _ ↦ r)
      (barGHFactor r hr H incOrd centralIso φ) := by
  let F := barGHFactor r hr H incOrd centralIso φ
  let KG := SimpleGraph.kneserGraph (Fin (2 * r - 1)) (r - 1)
  have hr1 : 1 ≤ r - 1 := by omega
  have hFF : IsFFactor (barGHGraph r hr H incOrd centralIso) (fun _ ↦ r) F := by
    rw [isFFactor_iff]
    refine ⟨barGHFactor_le_barGHGraph r hr H incOrd centralIso φ, fun u ↦ ?_⟩
    let f : KVert r → BarGHVert V r H :=
      barBlockVert hr incOrd centralIso φ (barCompId hr incOrd hφ u)
    have hset : F.neighborSet u =
        ((KG.neighborFinset (barCoord hr centralIso φ u)).image f : Set _) := by
      ext w
      simp only [F, SimpleGraph.mem_neighborSet, barGHFactor_adj_iff_block hr hφ, Finset.mem_coe,
        Finset.mem_image, SimpleGraph.mem_neighborFinset, KG,
        SimpleGraph.kneserGraph_adj_iff_disjoint hr1, f]
      refine ⟨fun ⟨hb, hd⟩ ↦ ⟨barCoord hr centralIso φ w, hd,
        hb ▸ barBlockVert_left_inv hr incOrd centralIso hφ w⟩, ?_⟩
      rintro ⟨K, hd, rfl⟩
      have hk := barCompId_barBlockVert hr incOrd centralIso hφ u K
      exact ⟨hk.1.symm, by rw [hk.2]; exact hd⟩
    have hfinj : Function.Injective f := fun K₁ K₂ h ↦ by
      have h1 := (barCompId_barBlockVert hr incOrd centralIso hφ u K₁).2
      have h2 := (barCompId_barBlockVert hr incOrd centralIso hφ u K₂).2
      have h' : barBlockVert hr incOrd centralIso φ (barCompId hr incOrd hφ u) K₁ =
          barBlockVert hr incOrd centralIso φ (barCompId hr incOrd hφ u) K₂ := h
      rw [← h1, ← h2, h']
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hfinj,
      SimpleGraph.card_neighborFinset_eq_degree, degree_kneserGraph_two_mul_sub_one hr]
  rw [isDistanceColoredFFactor_def]
  refine ⟨hFF, ?_⟩
  rw [isDistanceEdgeColoring_def]
  -- Map edges of `F` to edges of `KG` via `barCoord`, preserving line-graph adjacency and colour
  let mapEdge : F.edgeSet → KG.edgeSet := fun e ↦
    ⟨Sym2.map (barCoord hr centralIso φ) e.1, by
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v =>
        have hadj : F.Adj u v := F.mem_edgeSet.mp hs
        exact KG.mem_edgeSet.mpr ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 _ _).mpr
          ((barGHFactor_adj_iff_block hr hφ u v).mp hadj).2)⟩
  have hcomp_edge : ∀ e : F.edgeSet, ∀ u ∈ e.1, ∀ v ∈ e.1,
      barCompId hr incOrd hφ u = barCompId hr incOrd hφ v := by
    rintro ⟨s, hs⟩ u hu v hv
    induction s using Sym2.ind with
    | _ a b =>
      have hab := ((barGHFactor_adj_iff_block hr hφ a b).mp (F.mem_edgeSet.mp hs)).1
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
      · rfl
      · exact hab
      · exact hab.symm
      · rfl
  have hmap_inj_same : ∀ {e₁ e₂ : F.edgeSet},
      (∃ u ∈ e₁.1, ∃ v ∈ e₂.1, barCompId hr incOrd hφ u = barCompId hr incOrd hφ v) →
      mapEdge e₁ = mapEdge e₂ → e₁ = e₂ := by
    rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ⟨w₁, hw₁, w₂, hw₂, hbw⟩ hmeq
    induction s₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction s₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hb_u₁ := hcomp_edge ⟨s(u₁, v₁), hs₁⟩ u₁ (Sym2.mem_mk_left _ _) w₁ hw₁
        have hb_v₁ := hcomp_edge ⟨s(u₁, v₁), hs₁⟩ v₁ (Sym2.mem_mk_right _ _) w₁ hw₁
        have hb_u₂ := hcomp_edge ⟨s(u₂, v₂), hs₂⟩ u₂ (Sym2.mem_mk_left _ _) w₂ hw₂
        have hb_v₂ := hcomp_edge ⟨s(u₂, v₂), hs₂⟩ v₂ (Sym2.mem_mk_right _ _) w₂ hw₂
        have hinj : ∀ {a b : BarGHVert V r H},
            barCompId hr incOrd hφ a = barCompId hr incOrd hφ b →
            barCoord hr centralIso φ a = barCoord hr centralIso φ b → a = b := by
          intro a b hb hc
          rw [← barBlockVert_left_inv hr incOrd centralIso hφ a,
            ← barBlockVert_left_inv hr incOrd centralIso hφ b, hb, hc]
        have hval : s(barCoord hr centralIso φ u₁, barCoord hr centralIso φ v₁) =
            s(barCoord hr centralIso φ u₂, barCoord hr centralIso φ v₂) := congrArg Subtype.val hmeq
        apply Subtype.ext
        rcases Sym2.eq_iff.mp hval with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨hinj (hb_u₁.trans (hbw.trans hb_u₂.symm)) hu,
            hinj (hb_v₁.trans (hbw.trans hb_v₂.symm)) hv⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨hinj (hb_u₁.trans (hbw.trans hb_v₂.symm)) hu,
            hinj (hb_v₁.trans (hbw.trans hb_u₂.symm)) hv⟩)
  let homL : F.lineGraph →g KG.lineGraph :=
    { toFun := mapEdge
      map_rel' := fun {a b} hab ↦ by
        obtain ⟨hne, w, hwa, hwb⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hab
        refine SimpleGraph.lineGraph_adj_iff_exists.mpr
          ⟨fun hmeq ↦ hne (hmap_inj_same ⟨w, hwa, w, hwb, rfl⟩ hmeq),
            barCoord hr centralIso φ w,
            Sym2.mem_map.mpr ⟨w, hwa, rfl⟩, Sym2.mem_map.mpr ⟨w, hwb, rfl⟩⟩ }
  have hcol_map : ∀ e : F.edgeSet,
      restrictEdgeLabeling hFF.1 (barGHColoring r hr H incOrd centralIso) e =
        kneserCanonicalColoring r hr (mapEdge e) := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      exact barGHColoring_eq_kneserCanonical hr hφ (F.mem_edgeSet.mp hs)
  intro e₁ e₂ hadj hceq
  rw [SimpleGraph.graphPower_adj] at hadj
  rcases hadj with ⟨hne, hdist⟩
  have hlt : F.lineGraph.edist e₁ e₂ < ⊤ := lt_of_le_of_lt hdist (by decide)
  obtain ⟨p, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top hlt.ne
  have hwalk_same : ∀ {a b : F.edgeSet}, F.lineGraph.Walk a b →
      ∃ u ∈ a.1, ∃ v ∈ b.1, barCompId hr incOrd hφ u = barCompId hr incOrd hφ v := by
    intro a b q
    induction q with
    | @nil a =>
      rcases a with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v => exact ⟨u, Sym2.mem_mk_left _ _, u, Sym2.mem_mk_left _ _, rfl⟩
    | @cons a m b ham _ ih =>
      obtain ⟨_, w, hwa, hwm⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp ham
      obtain ⟨u_m, hum, v_b, hvb, hbm⟩ := ih
      exact ⟨w, hwa, v_b, hvb, (hcomp_edge m w hwm u_m hum).trans hbm⟩
  have hsame := hwalk_same p
  have hmne : mapEdge e₁ ≠ mapEdge e₂ := fun h ↦ hne (hmap_inj_same hsame h)
  have hmdist : KG.lineGraph.edist (mapEdge e₁) (mapEdge e₂) ≤ 2 :=
    (homL.edist_le e₁ e₂).trans hdist
  have hKGcol := isDistanceEdgeColoring_two_kneserCanonicalColoring hr
  rw [isDistanceEdgeColoring_def] at hKGcol
  exact hKGcol (SimpleGraph.graphPower_adj.mpr ⟨hmne, hmdist⟩)
    ((hcol_map e₁).symm.trans (hceq.trans (hcol_map e₂)))

end BarForward

/-! ### Backward Direction and Main Theorem (`main.tex:1035-1055`) -/

section BarBackward

variable {V : Type*} [DecidableEq V]

private lemma barLineGraph_edist_le_one {α : Type*} {F : SimpleGraph α}
    {e₁ e₂ : F.edgeSet} {v : α} (h₁ : v ∈ e₁.1) (h₂ : v ∈ e₂.1) :
    F.lineGraph.edist e₁ e₂ ≤ 1 := by
  by_cases h : e₁ = e₂
  · subst h; simp
  · exact (SimpleGraph.edist_eq_one_iff_adj.mpr
      (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨h, v, h₁, h₂⟩)).le

private lemma barLineGraph_edist_le_two {α : Type*} {F : SimpleGraph α}
    {e₁ e₃ e₂ : F.edgeSet} {v₁ v₂ : α} (h1 : v₁ ∈ e₁.1) (h1' : v₁ ∈ e₃.1)
    (h2 : v₂ ∈ e₃.1) (h2' : v₂ ∈ e₂.1) : F.lineGraph.edist e₁ e₂ ≤ 2 :=
  calc F.lineGraph.edist e₁ e₂
      ≤ F.lineGraph.edist e₁ e₃ + F.lineGraph.edist e₃ e₂ := F.lineGraph.edist_triangle
    _ ≤ 1 + 1 := add_le_add (barLineGraph_edist_le_one h1 h1') (barLineGraph_edist_le_one h2 h2')
    _ = 2 := by decide

private lemma barNe_color_of_edist_le_two {α κ : Type*} {G F : SimpleGraph α}
    {c : G.EdgeLabeling κ} {hFG : F ≤ G}
    (hd : IsDistanceEdgeColoring F 2 (restrictEdgeLabeling hFG c))
    {e₁ e₂ : F.edgeSet} (hne : e₁ ≠ e₂) (hdist : F.lineGraph.edist e₁ e₂ ≤ 2) :
    c ⟨e₁.1, SimpleGraph.edgeSet_mono hFG e₁.2⟩ ≠
      c ⟨e₂.1, SimpleGraph.edgeSet_mono hFG e₂.2⟩ := by
  rw [isDistanceEdgeColoring_def] at hd
  exact hd (SimpleGraph.graphPower_adj.mpr ⟨hne, hdist⟩)

private lemma barEq_of_subset_finset {α : Type*} {F : SimpleGraph α} {v : α} {r : ℕ}
    {S : Finset α} (hsub : F.neighborSet v ⊆ (S : Set α)) (hcard : S.card ≤ r)
    (hdeg : (F.neighborSet v).ncard = r) : F.neighborSet v = (S : Set α) :=
  Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_coe_finset, hdeg]; exact hcard)
    (Finset.finite_toSet S)

private lemma barEdgeVert_eq_inc {r : ℕ} {H : TauCeti.UniformHypergraph 3 V}
    {incOrd : ∀ x : V, Fin ((2 * r - 1).choose (r - 1)) ≃ H.incEdges x}
    {x : V} {i} {e : H.edges} (h : (incOrd x i).1 = e.1) :
    BarGHVert.edgeVert e = barIncEdgeVert incOrd x i :=
  congrArg BarGHVert.edgeVert (Subtype.ext h.symm)

/-- **Theorem 5 gadget equivalence (`main.tex:1021-1055`)**: for `2 ≤ r`, the linear-palette gadget
$\bar{G}_H^c$ (using `2 * r - 1` colours) admits a distance-`2`-coloured `r`-factor if and only if
the $\binom{2r - 1}{r - 1}$-regular `3`-uniform hypergraph `H` admits a `1`-in-`3`-colouring. -/
theorem hasDistanceColoredFFactor_barGHGraph_iff {r : ℕ} (hr : 2 ≤ r)
    (H : TauCeti.UniformHypergraph 3 V)
    (incOrd : ∀ x : V, Fin ((2 * r - 1).choose (r - 1)) ≃ H.incEdges x)
    (centralIso : Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r) :
    HasDistanceColoredFFactor (barGHGraph r hr H incOrd centralIso) 2
      (barGHColoring r hr H incOrd centralIso) (fun _ ↦ r) ↔ HasOneInThreeColoring H := by
  rw [hasDistanceColoredFFactor_def, hasOneInThreeColoring_def]
  refine ⟨?_, fun ⟨φ, hφ⟩ ↦ ⟨_, isDistanceColoredFFactor_barGHFactor hr H incOrd centralIso hφ⟩⟩
  rintro ⟨F, hF⟩
  rw [isDistanceColoredFFactor_def] at hF
  rcases hF with ⟨hFF, hd2⟩; rcases isFFactor_iff.mp hFF with ⟨hFG, hdeg⟩
  let KG := SimpleGraph.kneserGraph (Fin (2 * r - 1)) (r - 1)
  have hr1 : 1 ≤ r - 1 := by omega
  let A₀ := kneserA0 r hr
  let B₀ := kneserB0 r hr
  -- Step 1: Forced edges in `Q_i^x \ {x_i}` and exclusive choice for neighbours of `x_i`
  have hQ_step : ∀ (x : V) (i) (X : KVert r), X ≠ A₀ →
      (∀ Y : KVert r, Y ≠ A₀ → Disjoint X.1 Y.1 → F.Adj (.qVert x i X) (.qVert x i Y)) ∧
      (Disjoint A₀.1 X.1 →
        (F.Adj (.qVert x i X) (.qVert x i A₀) ↔ ¬ F.Adj (.qVert x i X) (.qBarVert x i B₀))) := by
    intro x i X hXA
    let KSet : Finset (BarGHVert V r H) :=
      (KG.neighborFinset X).image (fun Y ↦ BarGHVert.qVert x i Y)
    have hKcard : KSet.card = r := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
        SimpleGraph.card_neighborFinset_eq_degree, degree_kneserGraph_two_mul_sub_one hr]
    by_cases hdisjA : Disjoint A₀.1 X.1
    · have hnot_both : ¬ (F.Adj (.qVert x i X) (.qVert x i A₀) ∧
          F.Adj (.qVert x i X) (.qBarVert x i B₀)) := by
        rintro ⟨h1, h2⟩
        let e₁ : F.edgeSet := ⟨s(.qVert x i X, .qVert x i A₀), F.mem_edgeSet.mpr h1⟩
        let e₂ : F.edgeSet := ⟨s(.qVert x i X, .qBarVert x i B₀), F.mem_edgeSet.mpr h2⟩
        have hne : e₁ ≠ e₂ := fun h ↦ by
          have hv := congrArg Subtype.val h
          simp [e₁, e₂] at hv
        have hdist : F.lineGraph.edist e₁ e₂ ≤ 2 :=
          (barLineGraph_edist_le_one (v := .qVert x i X)
            (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)).trans (by decide)
        have hc1 : barGHColoring r hr H incOrd centralIso
            ⟨e₁.1, SimpleGraph.edgeSet_mono hFG e₁.2⟩ = kneserMissing r hr A₀ X hdisjA := by
          rw [barGHColoring_qVert_same _ _ hdisjA.symm]
          exact kneserMissing_symm hr hdisjA
        have hc2 : barGHColoring r hr H incOrd centralIso
            ⟨e₂.1, SimpleGraph.edgeSet_mono hFG e₂.2⟩ = kneserMissing r hr A₀ X hdisjA := by
          have hsym : (⟨e₂.1, SimpleGraph.edgeSet_mono hFG e₂.2⟩ :
              (barGHGraph r hr H incOrd centralIso).edgeSet) =
            ⟨s(.qBarVert x i B₀, .qVert x i X),
              (barGHGraph r hr H incOrd centralIso).mem_edgeSet.mpr (hFG h2).symm⟩ :=
            Subtype.ext Sym2.eq_swap
          rw [hsym]; exact barGHColoring_qBarVert_qVert x i hdisjA _
        exact barNe_color_of_edist_le_two hd2 hne hdist (hc1.trans hc2.symm)
      let KDel : Finset (BarGHVert V r H) :=
        ((KG.neighborFinset X).erase A₀).image (fun Y ↦ BarGHVert.qVert x i Y)
      have hA_mem : A₀ ∈ KG.neighborFinset X :=
        (SimpleGraph.mem_neighborFinset ..).mpr
          ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 X A₀).mpr hdisjA.symm)
      have hKDel_card : KDel.card = r - 1 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
          Finset.card_erase_of_mem hA_mem, SimpleGraph.card_neighborFinset_eq_degree,
          degree_kneserGraph_two_mul_sub_one hr]
      have hsub_all : ∀ w ∈ F.neighborSet (.qVert x i X),
          w = .qVert x i A₀ ∨ w = .qBarVert x i B₀ ∨ w ∈ KDel := by
        intro w hw; have hg := hFG hw
        cases w with
        | qVert y j Y =>
          rw [barGHGraph_adj_qVert_qVert] at hg
          rcases hg with ⟨rfl, ⟨rfl, hd⟩ | ⟨hX', _, _⟩⟩
          · by_cases hYA : Y = A₀
            · subst hYA; exact Or.inl rfl
            · exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨Y, Finset.mem_erase.mpr
                ⟨hYA, (SimpleGraph.mem_neighborFinset ..).mpr
                  ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 X Y).mpr hd)⟩, rfl⟩))
          · exact absurd hX' hXA
        | qBarVert y j Y =>
          rw [barGHGraph_adj_qVert_qBarVert] at hg
          rcases hg with ⟨rfl, rfl, rfl, _⟩; exact Or.inr (Or.inl rfl)
        | edgeVert e => exact absurd hg (barGHGraph_not_adj_qVert_edgeVert _ _ _ _)
      have hA_not : BarGHVert.qVert x i A₀ ∉ KDel := by simp [KDel]
      have hB_not : BarGHVert.qBarVert x i B₀ ∉ KDel := by simp [KDel]
      by_cases hxi : F.Adj (.qVert x i X) (.qVert x i A₀)
      · have hnotB : ¬ F.Adj (.qVert x i X) (.qBarVert x i B₀) := fun h ↦ hnot_both ⟨hxi, h⟩
        have heq := barEq_of_subset_finset (S := insert (.qVert x i A₀) KDel)
          (fun w hw ↦ by
            rcases hsub_all w hw with rfl | rfl | hk
            · simp
            · exact absurd hw hnotB
            · simp [hk])
          (by rw [Finset.card_insert_of_notMem hA_not, hKDel_card]; omega) (hdeg _)
        refine ⟨fun Y hYA hd ↦ ?_, fun _ ↦ ⟨fun _ ↦ hnotB, fun _ ↦ hxi⟩⟩
        change BarGHVert.qVert x i Y ∈ F.neighborSet _
        rw [heq]; simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
        exact Or.inr (Finset.mem_image.mpr ⟨Y, Finset.mem_erase.mpr
          ⟨hYA, (SimpleGraph.mem_neighborFinset ..).mpr
            ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 X Y).mpr hd)⟩, rfl⟩)
      · have heq := barEq_of_subset_finset (S := insert (.qBarVert x i B₀) KDel)
          (fun w hw ↦ by
            rcases hsub_all w hw with rfl | rfl | hk
            · exact absurd hw hxi
            · simp
            · simp [hk])
          (by rw [Finset.card_insert_of_notMem hB_not, hKDel_card]; omega) (hdeg _)
        have hB : F.Adj (.qVert x i X) (.qBarVert x i B₀) := by
          change BarGHVert.qBarVert x i B₀ ∈ F.neighborSet _; rw [heq]; simp
        refine ⟨fun Y hYA hd ↦ ?_, fun _ ↦ ⟨fun h ↦ absurd h hxi, fun h ↦ absurd hB h⟩⟩
        change BarGHVert.qVert x i Y ∈ F.neighborSet _
        rw [heq]; simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
        exact Or.inr (Finset.mem_image.mpr ⟨Y, Finset.mem_erase.mpr
          ⟨hYA, (SimpleGraph.mem_neighborFinset ..).mpr
            ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 X Y).mpr hd)⟩, rfl⟩)
    · have heq := barEq_of_subset_finset (S := KSet)
        (fun w hw ↦ by
          have hg := hFG hw
          cases w with
          | qVert y j Y =>
            rw [barGHGraph_adj_qVert_qVert] at hg
            rcases hg with ⟨rfl, ⟨rfl, hd⟩ | ⟨hX', _, _⟩⟩
            · exact Finset.mem_image.mpr ⟨Y, (SimpleGraph.mem_neighborFinset ..).mpr
                ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 X Y).mpr hd), rfl⟩
            · exact absurd hX' hXA
          | qBarVert y j Y =>
            rw [barGHGraph_adj_qVert_qBarVert] at hg; exact absurd hg.2.2.2 hdisjA
          | edgeVert e => exact absurd hg (barGHGraph_not_adj_qVert_edgeVert _ _ _ _))
        (by omega) (hdeg _)
      refine ⟨fun Y _ hd ↦ ?_, fun hd ↦ absurd hd hdisjA⟩
      change BarGHVert.qVert x i Y ∈ F.neighborSet _
      rw [heq]
      exact Finset.mem_image.mpr ⟨Y, (SimpleGraph.mem_neighborFinset ..).mpr
        ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 X Y).mpr hd), rfl⟩
  -- Step 2: Forced edges in `\bar{Q}_i^x \ {\bar{x}_i}` and exclusive choice at `\bar{x}_i`
  have hQBar_step : ∀ (x : V) (i) (X : KVert r), X ≠ B₀ →
      (∀ Y : KVert r, Y ≠ B₀ → Disjoint X.1 Y.1 → F.Adj (.qBarVert x i X) (.qBarVert x i Y)) ∧
      (Disjoint B₀.1 X.1 →
        (F.Adj (.qBarVert x i X) (.qBarVert x i B₀) ↔
          ¬ F.Adj (.qBarVert x i X) (barIncEdgeVert incOrd x i))) := by
    intro x i X hXB
    let KSet : Finset (BarGHVert V r H) :=
      (KG.neighborFinset X).image (fun Y ↦ BarGHVert.qBarVert x i Y)
    have hKcard : KSet.card = r := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
        SimpleGraph.card_neighborFinset_eq_degree, degree_kneserGraph_two_mul_sub_one hr]
    by_cases hdisjB : Disjoint B₀.1 X.1
    · have hnot_both : ¬ (F.Adj (.qBarVert x i X) (.qBarVert x i B₀) ∧
          F.Adj (.qBarVert x i X) (barIncEdgeVert incOrd x i)) := by
        rintro ⟨h1, h2⟩
        let e₁ : F.edgeSet := ⟨s(.qBarVert x i X, .qBarVert x i B₀), F.mem_edgeSet.mpr h1⟩
        let e₂ : F.edgeSet := ⟨s(.qBarVert x i X, barIncEdgeVert incOrd x i), F.mem_edgeSet.mpr h2⟩
        have hne : e₁ ≠ e₂ := fun h ↦ by
          have hv := congrArg Subtype.val h
          simp [e₁, e₂, barIncEdgeVert] at hv
        have hdist : F.lineGraph.edist e₁ e₂ ≤ 2 :=
          (barLineGraph_edist_le_one (v := .qBarVert x i X)
            (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)).trans (by decide)
        have hc1 : barGHColoring r hr H incOrd centralIso
            ⟨e₁.1, SimpleGraph.edgeSet_mono hFG e₁.2⟩ = kneserMissing r hr B₀ X hdisjB := by
          rw [barGHColoring_qBarVert _ _ hdisjB.symm]
          exact kneserMissing_symm hr hdisjB
        have hc2 : barGHColoring r hr H incOrd centralIso
            ⟨e₂.1, SimpleGraph.edgeSet_mono hFG e₂.2⟩ = kneserMissing r hr B₀ X hdisjB := by
          have hsym : (⟨e₂.1, SimpleGraph.edgeSet_mono hFG e₂.2⟩ :
              (barGHGraph r hr H incOrd centralIso).edgeSet) =
            ⟨s(barIncEdgeVert incOrd x i, .qBarVert x i X),
              (barGHGraph r hr H incOrd centralIso).mem_edgeSet.mpr (hFG h2).symm⟩ :=
            Subtype.ext Sym2.eq_swap
          rw [hsym]; exact barGHColoring_edgeVert_qBarVert hdisjB _
        exact barNe_color_of_edist_le_two hd2 hne hdist (hc1.trans hc2.symm)
      let KDel : Finset (BarGHVert V r H) :=
        ((KG.neighborFinset X).erase B₀).image (fun Y ↦ BarGHVert.qBarVert x i Y)
      have hB_mem : B₀ ∈ KG.neighborFinset X :=
        (SimpleGraph.mem_neighborFinset ..).mpr
          ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 X B₀).mpr hdisjB.symm)
      have hKDel_card : KDel.card = r - 1 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
          Finset.card_erase_of_mem hB_mem, SimpleGraph.card_neighborFinset_eq_degree,
          degree_kneserGraph_two_mul_sub_one hr]
      have hsub_all : ∀ w ∈ F.neighborSet (.qBarVert x i X),
          w = .qBarVert x i B₀ ∨ w = barIncEdgeVert incOrd x i ∨ w ∈ KDel := by
        intro w hw; have hg := hFG hw
        cases w with
        | qVert y j Y =>
          rw [barGHGraph_adj_qBarVert_qVert] at hg; exact absurd hg.2.2.1 hXB
        | qBarVert y j Y =>
          rw [barGHGraph_adj_qBarVert_qBarVert] at hg
          rcases hg with ⟨rfl, rfl, hd⟩
          by_cases hYB : Y = B₀
          · subst hYB; exact Or.inl rfl
          · exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨Y, Finset.mem_erase.mpr
              ⟨hYB, (SimpleGraph.mem_neighborFinset ..).mpr
                ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 X Y).mpr hd)⟩, rfl⟩))
        | edgeVert e =>
          rw [barGHGraph_adj_qBarVert_edgeVert] at hg
          exact Or.inr (Or.inl (barEdgeVert_eq_inc hg.1))
      have hB_not : BarGHVert.qBarVert x i B₀ ∉ KDel := by simp [KDel]
      have hE_not : barIncEdgeVert incOrd x i ∉ KDel := by simp [KDel, barIncEdgeVert]
      by_cases hbi : F.Adj (.qBarVert x i X) (.qBarVert x i B₀)
      · have hnotE : ¬ F.Adj (.qBarVert x i X) (barIncEdgeVert incOrd x i) :=
          fun h ↦ hnot_both ⟨hbi, h⟩
        have heq := barEq_of_subset_finset (S := insert (.qBarVert x i B₀) KDel)
          (fun w hw ↦ by
            rcases hsub_all w hw with rfl | rfl | hk
            · simp
            · exact absurd hw hnotE
            · simp [hk])
          (by rw [Finset.card_insert_of_notMem hB_not, hKDel_card]; omega) (hdeg _)
        refine ⟨fun Y hYB hd ↦ ?_, fun _ ↦ ⟨fun _ ↦ hnotE, fun _ ↦ hbi⟩⟩
        change BarGHVert.qBarVert x i Y ∈ F.neighborSet _
        rw [heq]; simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
        exact Or.inr (Finset.mem_image.mpr ⟨Y, Finset.mem_erase.mpr
          ⟨hYB, (SimpleGraph.mem_neighborFinset ..).mpr
            ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 X Y).mpr hd)⟩, rfl⟩)
      · have heq := barEq_of_subset_finset (S := insert (barIncEdgeVert incOrd x i) KDel)
          (fun w hw ↦ by
            rcases hsub_all w hw with rfl | rfl | hk
            · exact absurd hw hbi
            · simp
            · simp [hk])
          (by rw [Finset.card_insert_of_notMem hE_not, hKDel_card]; omega) (hdeg _)
        have hE : F.Adj (.qBarVert x i X) (barIncEdgeVert incOrd x i) := by
          change barIncEdgeVert incOrd x i ∈ F.neighborSet _; rw [heq]; simp
        refine ⟨fun Y hYB hd ↦ ?_, fun _ ↦ ⟨fun h ↦ absurd h hbi, fun h ↦ absurd hE h⟩⟩
        change BarGHVert.qBarVert x i Y ∈ F.neighborSet _
        rw [heq]; simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
        exact Or.inr (Finset.mem_image.mpr ⟨Y, Finset.mem_erase.mpr
          ⟨hYB, (SimpleGraph.mem_neighborFinset ..).mpr
            ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 X Y).mpr hd)⟩, rfl⟩)
    · have heq := barEq_of_subset_finset (S := KSet)
        (fun w hw ↦ by
          have hg := hFG hw
          cases w with
          | qVert y j Y => rw [barGHGraph_adj_qBarVert_qVert] at hg; exact absurd hg.2.2.1 hXB
          | qBarVert y j Y =>
            rw [barGHGraph_adj_qBarVert_qBarVert] at hg; rcases hg with ⟨rfl, rfl, hd⟩
            exact Finset.mem_image.mpr ⟨Y, (SimpleGraph.mem_neighborFinset ..).mpr
              ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 X Y).mpr hd), rfl⟩
          | edgeVert e =>
            rw [barGHGraph_adj_qBarVert_edgeVert] at hg; exact absurd hg.2 hdisjB)
        (by omega) (hdeg _)
      refine ⟨fun Y _ hd ↦ ?_, fun hd ↦ absurd hd hdisjB⟩
      change BarGHVert.qBarVert x i Y ∈ F.neighborSet _
      rw [heq]
      exact Finset.mem_image.mpr ⟨Y, (SimpleGraph.mem_neighborFinset ..).mpr
        ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 X Y).mpr hd), rfl⟩
  -- Step 3: Key colour-separation claim at `\bar{x}_i` (`main.tex:1039-1052`)
  have hno_cross : ∀ (x : V) (i) (X X' : KVert r),
      ¬ (F.Adj (.qBarVert x i B₀) (.qVert x i X) ∧
          F.Adj (.qBarVert x i B₀) (.qBarVert x i X')) := by
    rintro x i X X' ⟨h1, h2⟩
    have hd1 : Disjoint A₀.1 X.1 := ((barGHGraph_adj_qBarVert_qVert ..).mp (hFG h1)).2.2.2
    have hd2' : Disjoint B₀.1 X'.1 := ((barGHGraph_adj_qBarVert_qBarVert ..).mp (hFG h2)).2.2
    have hXA : X ≠ A₀ := fun hEq ↦ not_disjoint_self_kVert hr A₀ (hEq ▸ hd1)
    have hX'B : X' ≠ B₀ := fun hEq ↦ not_disjoint_self_kVert hr B₀ (hEq ▸ hd2')
    let e₁ : F.edgeSet := ⟨s(.qBarVert x i B₀, .qVert x i X), F.mem_edgeSet.mpr h1⟩
    let e₂ : F.edgeSet := ⟨s(.qBarVert x i B₀, .qBarVert x i X'), F.mem_edgeSet.mpr h2⟩
    set c₁ := kneserMissing r hr A₀ X hd1
    set c₂ := kneserMissing r hr B₀ X' hd2'
    have hc1_eq : barGHColoring r hr H incOrd centralIso
        ⟨e₁.1, SimpleGraph.edgeSet_mono hFG e₁.2⟩ = c₁ := barGHColoring_qBarVert_qVert x i hd1 _
    have hc2_eq : barGHColoring r hr H incOrd centralIso
        ⟨e₂.1, SimpleGraph.edgeSet_mono hFG e₂.2⟩ = c₂ := barGHColoring_qBarVert x i hd2' _
    have hc1_ge : r - 1 ≤ c₁.1 := kneserMissing_kneserA0_ge hr hd1
    have hc2_le : c₂.1 ≤ r - 1 := kneserMissing_kneserB0_le hr hd2'
    have hc2_ge : r - 1 ≤ c₂.1 := by
      by_contra hlt; push Not at hlt
      have hc2A : c₂ ∈ A₀.1 := (mem_kneserA0_iff hr c₂).mpr hlt
      have hc2X : c₂ ∉ X.1 := Finset.disjoint_left.mp hd1 hc2A
      let Y := kneserNeighborByColor r hr X c₂ hc2X
      have hYA : Y ≠ A₀ := kneserNeighborByColor_ne_of_mem hr hc2A hc2X
      have hXY : F.Adj (.qVert x i X) (.qVert x i Y) :=
        (hQ_step x i X hXA).1 Y hYA (disjoint_kneserNeighborByColor hr X hc2X)
      let e₃ : F.edgeSet := ⟨s(.qVert x i X, .qVert x i Y), F.mem_edgeSet.mpr hXY⟩
      have hne32 : e₃ ≠ e₂ := fun h ↦ by
        have hv := congrArg Subtype.val h
        simp [e₃, e₂] at hv
      have hdist := barLineGraph_edist_le_two (e₁ := e₃) (e₃ := e₁) (e₂ := e₂)
        (v₁ := .qVert x i X) (v₂ := .qBarVert x i B₀)
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      have hc3_eq : barGHColoring r hr H incOrd centralIso
          ⟨e₃.1, SimpleGraph.edgeSet_mono hFG e₃.2⟩ = c₂ := by
        rw [barGHColoring_qVert_same x i (disjoint_kneserNeighborByColor hr X hc2X)]
        exact kneserMissing_kneserNeighborByColor hr X hc2X
      exact barNe_color_of_edist_le_two hd2 hne32 hdist (hc3_eq.trans hc2_eq.symm)
    have hc1_lt : c₁.1 < r := by
      by_contra hge; push Not at hge
      have hc1B : c₁ ∈ B₀.1 := (mem_kneserB0_iff hr c₁).mpr hge
      have hc1X' : c₁ ∉ X'.1 := Finset.disjoint_left.mp hd2' hc1B
      let Y' := kneserNeighborByColor r hr X' c₁ hc1X'
      have hY'B : Y' ≠ B₀ := kneserNeighborByColor_ne_of_mem hr hc1B hc1X'
      have hX'Y' : F.Adj (.qBarVert x i X') (.qBarVert x i Y') :=
        (hQBar_step x i X' hX'B).1 Y' hY'B (disjoint_kneserNeighborByColor hr X' hc1X')
      let e₄ : F.edgeSet := ⟨s(.qBarVert x i X', .qBarVert x i Y'), F.mem_edgeSet.mpr hX'Y'⟩
      have hne41 : e₄ ≠ e₁ := fun h ↦ by
        have hv := congrArg Subtype.val h
        simp [e₄, e₁] at hv
      have hdist := barLineGraph_edist_le_two (e₁ := e₄) (e₃ := e₂) (e₂ := e₁)
        (v₁ := .qBarVert x i X') (v₂ := .qBarVert x i B₀)
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      have hc4_eq : barGHColoring r hr H incOrd centralIso
          ⟨e₄.1, SimpleGraph.edgeSet_mono hFG e₄.2⟩ = c₁ := by
        rw [barGHColoring_qBarVert x i (disjoint_kneserNeighborByColor hr X' hc1X')]
        exact kneserMissing_kneserNeighborByColor hr X' hc1X'
      exact barNe_color_of_edist_le_two hd2 hne41 hdist (hc4_eq.trans hc1_eq.symm)
    have hne12 : e₁ ≠ e₂ := fun h ↦ by
      have hv := congrArg Subtype.val h
      simp [e₁, e₂] at hv
    have hdist : F.lineGraph.edist e₁ e₂ ≤ 2 :=
      (barLineGraph_edist_le_one (v := .qBarVert x i B₀)
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)).trans (by decide)
    exact barNe_color_of_edist_le_two hd2 hne12 hdist
      (hc1_eq.trans ((Fin.ext (by omega) : c₁ = c₂).trans hc2_eq.symm))
  -- Step 4: Dichotomy at `\bar{x}_i` and `x_i`, then propagate via connectedness of `KG`
  let modeT (x : V) (i : Fin ((2 * r - 1).choose (r - 1))) : Prop :=
    ∀ X : KVert r, Disjoint A₀.1 X.1 → F.Adj (.qBarVert x i B₀) (.qVert x i X)
  have hbar_dich : ∀ (x : V) (i),
      (modeT x i ∧
        (∀ X : KVert r, Disjoint B₀.1 X.1 → F.Adj (barIncEdgeVert incOrd x i) (.qBarVert x i X)) ∧
        (∀ j, Disjoint (centralIso i).1 (centralIso j).1 →
          F.Adj (.qVert x i A₀) (.qVert x j A₀))) ∨
      ((∀ X : KVert r, Disjoint A₀.1 X.1 → ¬ F.Adj (.qBarVert x i B₀) (.qVert x i X)) ∧
        (∀ X : KVert r, Disjoint B₀.1 X.1 → ¬ F.Adj (barIncEdgeVert incOrd x i) (.qBarVert x i X)) ∧
        (∀ j, ¬ F.Adj (.qVert x i A₀) (.qVert x j A₀))) := by
    intro x i
    by_cases hq : ∃ X : KVert r, F.Adj (.qBarVert x i B₀) (.qVert x i X)
    · left; obtain ⟨X₀, hX₀⟩ := hq
      have hnobar : ∀ X' : KVert r, ¬ F.Adj (.qBarVert x i B₀) (.qBarVert x i X') :=
        fun X' h ↦ hno_cross x i X₀ X' ⟨hX₀, h⟩
      let S₁ : Finset (BarGHVert V r H) :=
        (KG.neighborFinset A₀).image (fun X ↦ BarGHVert.qVert x i X)
      have heq1 := barEq_of_subset_finset (S := S₁)
        (fun w hw ↦ by
          have hg := hFG hw
          cases w with
          | qVert y j X =>
            rw [barGHGraph_adj_qBarVert_qVert] at hg; rcases hg with ⟨rfl, rfl, _, hd⟩
            exact Finset.mem_image.mpr ⟨X, (SimpleGraph.mem_neighborFinset ..).mpr
              ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 A₀ X).mpr hd), rfl⟩
          | qBarVert y j X' =>
            rw [barGHGraph_adj_qBarVert_qBarVert] at hg; rcases hg with ⟨rfl, rfl, _⟩
            exact absurd hw (hnobar X')
          | edgeVert e =>
            rw [barGHGraph_adj_qBarVert_edgeVert] at hg
            exact absurd hg.2 (not_disjoint_self_kVert hr B₀))
        (by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
              SimpleGraph.card_neighborFinset_eq_degree, degree_kneserGraph_two_mul_sub_one hr])
        (hdeg _)
      have hmode : modeT x i := fun X hd ↦ by
        change BarGHVert.qVert x i X ∈ F.neighborSet _; rw [heq1]
        exact Finset.mem_image.mpr ⟨X, (SimpleGraph.mem_neighborFinset ..).mpr
          ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 A₀ X).mpr hd), rfl⟩
      have hve : ∀ X : KVert r, Disjoint B₀.1 X.1 →
          F.Adj (barIncEdgeVert incOrd x i) (.qBarVert x i X) := fun X hd ↦ by
        have hXB : X ≠ B₀ := fun hEq ↦ not_disjoint_self_kVert hr B₀ (hEq ▸ hd)
        by_contra h
        exact hnobar X (((hQBar_step x i X hXB).2 hd).mpr (fun ha ↦ h ha.symm)).symm
      have hnoQ : ∀ X : KVert r, Disjoint A₀.1 X.1 → ¬ F.Adj (.qVert x i A₀) (.qVert x i X) :=
        fun X hd h ↦ by
          have hXA : X ≠ A₀ := fun hEq ↦ not_disjoint_self_kVert hr A₀ (hEq ▸ hd)
          exact ((hQ_step x i X hXA).2 hd).mp h.symm (hmode X hd).symm
      let SC : Finset (BarGHVert V r H) :=
        (KG.neighborFinset (centralIso i)).image (fun K ↦ BarGHVert.qVert x (centralIso.symm K) A₀)
      have heqC := barEq_of_subset_finset (S := SC)
        (fun w hw ↦ by
          have hg := hFG hw
          cases w with
          | qVert y j Y =>
            rw [barGHGraph_adj_qVert_qVert] at hg
            rcases hg with ⟨rfl, ⟨rfl, hd⟩ | ⟨_, rfl, hd⟩⟩
            · exact absurd hw (hnoQ Y hd)
            · exact Finset.mem_image.mpr ⟨centralIso j, (SimpleGraph.mem_neighborFinset ..).mpr
                ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 _ _).mpr hd), by simp [A₀]⟩
          | qBarVert y j Y =>
            rw [barGHGraph_adj_qVert_qBarVert] at hg
            exact absurd hg.2.2.2 (not_disjoint_self_kVert hr A₀)
          | edgeVert e => exact absurd hg (barGHGraph_not_adj_qVert_edgeVert _ _ _ _))
        (by rw [Finset.card_image_of_injective _ (fun a b h ↦ by
              have := (BarGHVert.qVert.inj h).2.1; exact centralIso.symm.injective this),
              SimpleGraph.card_neighborFinset_eq_degree, degree_kneserGraph_two_mul_sub_one hr])
        (hdeg _)
      refine ⟨hmode, hve, fun j hd ↦ ?_⟩
      change BarGHVert.qVert x j A₀ ∈ F.neighborSet _; rw [heqC]
      exact Finset.mem_image.mpr ⟨centralIso j, (SimpleGraph.mem_neighborFinset ..).mpr
        ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 _ _).mpr hd), by simp⟩
    · right; push Not at hq
      let S₂ : Finset (BarGHVert V r H) :=
        (KG.neighborFinset B₀).image (fun X ↦ BarGHVert.qBarVert x i X)
      have heq2 := barEq_of_subset_finset (S := S₂)
        (fun w hw ↦ by
          have hg := hFG hw
          cases w with
          | qVert y j X =>
            rw [barGHGraph_adj_qBarVert_qVert] at hg; rcases hg with ⟨rfl, rfl, _, _⟩
            exact absurd hw (hq X)
          | qBarVert y j X =>
            rw [barGHGraph_adj_qBarVert_qBarVert] at hg; rcases hg with ⟨rfl, rfl, hd⟩
            exact Finset.mem_image.mpr ⟨X, (SimpleGraph.mem_neighborFinset ..).mpr
              ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 B₀ X).mpr hd), rfl⟩
          | edgeVert e =>
            rw [barGHGraph_adj_qBarVert_edgeVert] at hg
            exact absurd hg.2 (not_disjoint_self_kVert hr B₀))
        (by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
              SimpleGraph.card_neighborFinset_eq_degree, degree_kneserGraph_two_mul_sub_one hr])
        (hdeg _)
      have hbar_all : ∀ X : KVert r, Disjoint B₀.1 X.1 →
          F.Adj (.qBarVert x i B₀) (.qBarVert x i X) := fun X hd ↦ by
        change BarGHVert.qBarVert x i X ∈ F.neighborSet _; rw [heq2]
        exact Finset.mem_image.mpr ⟨X, (SimpleGraph.mem_neighborFinset ..).mpr
          ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 B₀ X).mpr hd), rfl⟩
      have hnove : ∀ X : KVert r, Disjoint B₀.1 X.1 →
          ¬ F.Adj (barIncEdgeVert incOrd x i) (.qBarVert x i X) := fun X hd h ↦ by
        have hXB : X ≠ B₀ := fun hEq ↦ not_disjoint_self_kVert hr B₀ (hEq ▸ hd)
        exact ((hQBar_step x i X hXB).2 hd).mp (hbar_all X hd).symm h.symm
      have hQ_all : ∀ X : KVert r, Disjoint A₀.1 X.1 → F.Adj (.qVert x i A₀) (.qVert x i X) :=
        fun X hd ↦ by
          have hXA : X ≠ A₀ := fun hEq ↦ not_disjoint_self_kVert hr A₀ (hEq ▸ hd)
          exact (((hQ_step x i X hXA).2 hd).mpr (fun h ↦ hq X h.symm)).symm
      let SQ : Finset (BarGHVert V r H) :=
        (KG.neighborFinset A₀).image (fun X ↦ BarGHVert.qVert x i X)
      have heqQ : F.neighborSet (.qVert x i A₀) = (SQ : Set _) := by
        symm
        exact Set.eq_of_subset_of_ncard_le
          (fun w hw ↦ by
            obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hw
            exact hQ_all X ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 A₀ X).mp
              ((SimpleGraph.mem_neighborFinset ..).mp hX)))
          (by rw [hdeg, Set.ncard_coe_finset,
                Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                SimpleGraph.card_neighborFinset_eq_degree, degree_kneserGraph_two_mul_sub_one hr])
          (by
            have hfinG :
                ((barGHGraph r hr H incOrd centralIso).neighborSet (.qVert x i A₀)).Finite := by
              let SAll : Finset (BarGHVert V r H) :=
                SQ ∪ (KG.neighborFinset (centralIso i)).image
                  (fun K ↦ BarGHVert.qVert x (centralIso.symm K) A₀)
              refine (Finset.finite_toSet SAll).subset fun w hw ↦ ?_
              rw [SimpleGraph.mem_neighborSet] at hw
              cases w with
              | qVert y j Y =>
                rw [barGHGraph_adj_qVert_qVert] at hw
                rcases hw with ⟨rfl, ⟨rfl, hd⟩ | ⟨_, rfl, hd⟩⟩
                · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr
                    ⟨Y, (SimpleGraph.mem_neighborFinset ..).mpr
                      ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 A₀ Y).mpr hd), rfl⟩))
                · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr
                    ⟨centralIso j, (SimpleGraph.mem_neighborFinset ..).mpr
                      ((SimpleGraph.kneserGraph_adj_iff_disjoint hr1 _ _).mpr hd), by simp [A₀]⟩))
              | qBarVert _ _ _ =>
                rw [barGHGraph_adj_qVert_qBarVert] at hw
                exact absurd hw.2.2.2 (not_disjoint_self_kVert hr A₀)
              | edgeVert _ => exact absurd hw (barGHGraph_not_adj_qVert_edgeVert _ _ _ _)
            exact hfinG.subset fun _ hw ↦ hFG hw)
      refine ⟨fun X _ ↦ hq X, hnove, fun j hc ↦ ?_⟩
      have hmem : BarGHVert.qVert x j A₀ ∈ (SQ : Set (BarGHVert V r H)) := by
        rw [← heqQ]; exact hc
      obtain ⟨X, hX, hEq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
      have hXA : X = A₀ := (BarGHVert.qVert.inj hEq).2.2
      exact not_disjoint_self_kVert hr A₀
        (hXA ▸ (SimpleGraph.kneserGraph_adj_iff_disjoint hr1 A₀ X).mp
          ((SimpleGraph.mem_neighborFinset ..).mp hX))
  -- Propagate `modeT x i` across all `i` using connectedness of `KG(2r-1, r-1)`
  have hmode_adj : ∀ (x : V) (i j),
      Disjoint (centralIso i).1 (centralIso j).1 → (modeT x i ↔ modeT x j) := by
    intro x i j hd
    have hstep : ∀ a b, Disjoint (centralIso a).1 (centralIso b).1 → modeT x a → modeT x b := by
      intro a b hab hma
      have hca : F.Adj (.qVert x a A₀) (.qVert x b A₀) := by
        rcases hbar_dich x a with ⟨_, _, hc⟩ | ⟨hno, _, _⟩
        · exact hc b hab
        · exact absurd (hma B₀ (disjoint_kneserA0_kneserB0 hr))
            (hno B₀ (disjoint_kneserA0_kneserB0 hr))
      rcases hbar_dich x b with ⟨hmb, _, _⟩ | ⟨_, _, hnoc⟩
      · exact hmb
      · exact absurd hca.symm (hnoc a)
    exact ⟨hstep i j hd, hstep j i hd.symm⟩
  have hmode_all : ∀ (x : V) (i j), modeT x i ↔ modeT x j := by
    intro x i j
    obtain ⟨p⟩ := (connected_kneserGraph_two_mul_sub_one hr) (centralIso i) (centralIso j)
    have hwalk : ∀ {K₁ K₂ : KVert r}, KG.Walk K₁ K₂ →
        (modeT x (centralIso.symm K₁) ↔ modeT x (centralIso.symm K₂)) := by
      intro K₁ K₂ q
      induction q with
      | nil => exact Iff.rfl
      | @cons K₁ K₂ K₃ h12 _ ih =>
        have hd : Disjoint (centralIso (centralIso.symm K₁)).1
            (centralIso (centralIso.symm K₂)).1 := by
          simpa using (SimpleGraph.kneserGraph_adj_iff_disjoint hr1 K₁ K₂).mp h12
        exact (hmode_adj x _ _ hd).trans ih
    simpa using hwalk p
  classical
  let i₀ : Fin ((2 * r - 1).choose (r - 1)) := centralIso.symm A₀
  let φ : V → Bool := fun x ↦ decide (modeT x i₀)
  refine ⟨φ, ?_⟩
  rw [isOneInThreeColoring_def]
  intro e heH
  let e' : H.edges := ⟨e, heH⟩
  let S : Finset (BarGHVert V r H) :=
    (e.filter (fun x ↦ φ x)).attach.biUnion fun x ↦
      let i := (incOrd x.1).symm ⟨e, TauCeti.UniformHypergraph.mem_incEdges_iff.mpr
        ⟨heH, (Finset.mem_filter.mp x.2).1⟩⟩
      (KG.neighborFinset B₀).image (fun X ↦ BarGHVert.qBarVert x.1 i X)
  have hS_eq : F.neighborSet (.edgeVert e') = (S : Set _) := by
    ext w
    cases w with
    | qVert _ _ _ =>
      simp only [SimpleGraph.mem_neighborSet, S, Finset.mem_coe, Finset.mem_biUnion,
        Finset.mem_image]
      constructor
      · exact fun h ↦ absurd (hFG h) (barGHGraph_not_adj_edgeVert_qVert _ _ _ _)
      · rintro ⟨_, _, _, _, hEq⟩; cases hEq
    | edgeVert _ =>
      constructor
      · exact fun h ↦ absurd (hFG h) (barGHGraph_not_adj_edgeVert_edgeVert _ _)
      · intro h; simp only [S, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image] at h
        rcases h with ⟨_, _, _, _, hEq⟩; cases hEq
    | qBarVert x i X =>
      simp only [SimpleGraph.mem_neighborSet, S, Finset.mem_coe, Finset.mem_biUnion,
        Finset.mem_attach, true_and, Finset.mem_image, SimpleGraph.mem_neighborFinset, KG,
        SimpleGraph.kneserGraph_adj_iff_disjoint hr1, BarGHVert.qBarVert.injEq]
      constructor
      · intro hFadj
        have hg := (barGHGraph_adj_edgeVert_qBarVert e' x i X).mp (hFG hFadj)
        have hmode_i : modeT x i := by
          rcases hbar_dich x i with ⟨hm, _, _⟩ | ⟨_, hnove, _⟩
          · exact hm
          · exact absurd (barEdgeVert_eq_inc hg.1 ▸ hFadj) (hnove X hg.2)
        have hxtrue : φ x = true := decide_eq_true ((hmode_all x i i₀).mp hmode_i)
        have hxmem : x ∈ e := by
          have hm := (TauCeti.UniformHypergraph.mem_incEdges_iff.mp (incOrd x i).2).2
          have hge : ((incOrd x i) : Finset V) = e := hg.1
          rwa [hge] at hm
        refine ⟨⟨x, Finset.mem_filter.mpr ⟨hxmem, hxtrue⟩⟩, X, hg.2, rfl, ?_, rfl⟩
        apply (incOrd x).injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext hg.1.symm
      · rintro ⟨⟨y, hy⟩, Y, hd, rfl, rfl, rfl⟩
        let iy := (incOrd y).symm ⟨e, TauCeti.UniformHypergraph.mem_incEdges_iff.mpr
          ⟨heH, (Finset.mem_filter.mp hy).1⟩⟩
        have hmode_y : modeT y iy :=
          (hmode_all y i₀ iy).mp (of_decide_eq_true (Finset.mem_filter.mp hy).2)
        have hve : F.Adj (barIncEdgeVert incOrd y iy) (.qBarVert y iy Y) := by
          rcases hbar_dich y iy with ⟨_, hve, _⟩ | ⟨hno, _, _⟩
          · exact hve Y hd
          · exact absurd (hmode_y B₀ (disjoint_kneserA0_kneserB0 hr))
              (hno B₀ (disjoint_kneserA0_kneserB0 hr))
        have heq : BarGHVert.edgeVert e' = barIncEdgeVert incOrd y iy :=
          barEdgeVert_eq_inc (congrArg Subtype.val ((incOrd y).apply_symm_apply _))
        rwa [heq]
  have hScard : S.card = (e.filter (fun x ↦ φ x)).card * r := by
    rw [Finset.card_biUnion (fun x _ y _ hxy ↦ Finset.disjoint_left.mpr fun w hwx hwy ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hwx
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hwy
      exact hxy (Subtype.ext (BarGHVert.qBarVert.inj hEq).1.symm))]
    have hterm : ∀ x ∈ (e.filter (fun x ↦ φ x)).attach,
        ((KG.neighborFinset B₀).image (fun X ↦ (BarGHVert.qBarVert x.1
          ((incOrd x.1).symm ⟨e, TauCeti.UniformHypergraph.mem_incEdges_iff.mpr
            ⟨heH, (Finset.mem_filter.mp x.2).1⟩⟩) X : BarGHVert V r H))).card = r := fun _ _ ↦ by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
        SimpleGraph.card_neighborFinset_eq_degree, degree_kneserGraph_two_mul_sub_one hr]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach, smul_eq_mul]
  have hmul : (e.filter (fun x ↦ φ x)).card * r = r := by
    rw [← hScard, ← Set.ncard_coe_finset, ← hS_eq, hdeg (.edgeVert e')]
  nlinarith

end BarBackward

end Papers.arxiv_2311_09042
