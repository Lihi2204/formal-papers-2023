module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro F. Ramírez, Santiago Saglietti,
   Lingyun Shao, "A non-oriented first passage percolation model and statistical invariance by
   time reversal", arXiv:2310.17123, https://arxiv.org/abs/2310.17123, DOI:
   https://doi.org/10.1016/j.spa.2024.104413. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17123.Model

/-!
# Seven-Layer Return Digraph, Divergence Counterexample, and Balanced Weights

Formalization of the 20-vertex seven-layer return digraph $G$, the literal versus repaired
zero-divergence edge weights, and the canonical primal and dual outgoing edges from Section 5
(`\label{section-five}`, lines 546--649 and Figure 1) of Alejandro F. Ramírez, Santiago Saglietti,
and Lingyun Shao, *A non-oriented first passage percolation model and statistical invariance by
time reversal* (`nofpp-submitted.tex`), building on
`Papers.arxiv_2310_17123.Model`.

## Main declarations

- `Section5Vertex`, `section5VertexEquiv`, `instFintypeSection5Vertex`,
  `instNontrivialSection5Vertex`, `card_section5Vertex`,
  `layeredReturnDigraph`, `layeredReturnDigraph_adj`,
  `layeredReturnDigraph_adj_x1_left`, `layeredReturnDigraph_adj_x1_right`,
  `transGen_layeredReturnDigraph`: 20-vertex seven-layer return digraph $G$, adjacency
  characterizations, and strong connectivity in positive steps.
- `literalSection5Weights`, `literalSection5Weights_pos`,
  `divergence_literalSection5Weights_y`, `divergence_literalSection5Weights_x1`,
  `divergence_literalSection5Weights_layer_zero`,
  `divergence_literalSection5Weights_layer_succ`,
  `literalSection5Weights_divergence_ne_zero`: literal edge weights from Section 5 and
  erratum counterexample proving non-zero divergence at $y$ and $x^1_1$ for all $a_1, a_2, a_3 > 0$.
- `balancedSection5Weights`, `balancedSection5Weights_layer_eq_of_const`,
  `balancedSection5Weights_pos`, `divergence_balancedSection5Weights_eq_zero`,
  `isProbabilityMeasure_beEnvMeasure_balancedSection5Weights`: repaired positive edge weights
  satisfying $\mathrm{div}(\mathbf{a}) = 0$ identically at all 20 vertices and inducing a genuine
  generalized Bernoulli--Exponential probability measure.
- `outEdgeX1Layer0`, `rev_adj_layer0_x1`, `revOutEdgeLayer0X1`,
  `revOutEdgeX1Layer5`, `revOutEdgeX1Y`, `revOutEdgeYLayer5`: canonical primal
  and reversed outgoing edge constructors used in the constrained return-time analysis.

## Source correspondence

- Seven-layer return digraph and Figure 1 (`\label{section-five}`, lines 546--548, 561--649):
  `Section5Vertex`, `card_section5Vertex`, `layeredReturnDigraph`,
  `transGen_layeredReturnDigraph`, `outEdgeX1Layer0`, `revOutEdgeLayer0X1`,
  `revOutEdgeX1Layer5`, `revOutEdgeX1Y`, `revOutEdgeYLayer5`.
- Edge weights, divergence condition $\mathrm{div}(\mathbf{a}) = 0$, and generalized
  Bernoulli--Exponential law (lines 548--560): `literalSection5Weights`,
  `literalSection5Weights_divergence_ne_zero`, `balancedSection5Weights`,
  `divergence_balancedSection5Weights_eq_zero`,
  `isProbabilityMeasure_beEnvMeasure_balancedSection5Weights`.

## Formalization notes

- Section 5 (lines 549--560) claims $\mathrm{div}(\mathbf{a}) = 0$ when $y \to x^1_1$ has weight
  $a_1 + a_2 + a_3$ and $x^i_k \to x^{i+1}_j$ ($2 \le i \le 6$) has weight $a_j$:
  (1) $y$ receives $4 \cdot (a_1 + a_2 + a_3)/2 = 2(a_1 + a_2 + a_3)$ versus outgoing
  $a_1 + a_2 + a_3$, giving $\mathrm{div}(\mathbf{a})(y) = a_1 + a_2 + a_3 > 0$ and
  $\mathrm{div}(\mathbf{a})(x^1_1) = -(a_1 + a_2 + a_3) < 0$ for all $a_k > 0$;
  (2) $x^{i+1}_j$ has incoming sum $3 a_j$ versus outgoing sum $a_1 + a_2 + a_3$.
  Refuted in `literalSection5Weights_divergence_ne_zero` and repaired in
  `balancedSection5Weights` via weight $2(a_1 + a_2 + a_3)$ on $y \to x^1_1$ and cyclic
  Latin-square weights $a_{j+k}$ between consecutive three-vertex layers.
-/

@[expose] public section

open MeasureTheory Relation
open scoped BigOperators Digraph

namespace Papers.arxiv_2310_17123

/-! ### The 20-Vertex Layered Return Digraph -/

section LayeredDigraph

/-- Vertex type of the 20-vertex seven-layer return digraph: base vertex `x1`, six three-vertex
intermediate layers `layer i k` (`i : Fin 6`, `k : Fin 3`), and auxiliary vertex `y`. -/
inductive Section5Vertex : Type
  /-- Base vertex $x^1_1$ in layer $1$. -/
  | x1 : Section5Vertex
  /-- Vertex $k$ in intermediate layer $i + 2$ (`i : Fin 6`, `k : Fin 3`). -/
  | layer (i : Fin 6) (k : Fin 3) : Section5Vertex
  /-- Auxiliary shortcut vertex $y$. -/
  | y : Section5Vertex
  deriving DecidableEq

/-- Explicit equivalence between `Section5Vertex` and `Unit ⊕ (Fin 6 × Fin 3) ⊕ Unit`. -/
def section5VertexEquiv : Section5Vertex ≃ Unit ⊕ (Fin 6 × Fin 3) ⊕ Unit where
  toFun | .x1 => .inl () | .layer i k => .inr (.inl (i, k)) | .y => .inr (.inr ())
  invFun | .inl () => .x1 | .inr (.inl p) => .layer p.1 p.2 | .inr (.inr ()) => .y
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨⟩ | ⟨i, k⟩ | ⟨⟩ <;> rfl

/-- Evaluation of `section5VertexEquiv`. -/
@[simp, grind =] theorem section5VertexEquiv_apply (v : Section5Vertex) :
    section5VertexEquiv v = match v with
      | .x1 => .inl () | .layer i k => .inr (.inl (i, k)) | .y => .inr (.inr ()) := by
  cases v <;> rfl

/-- Evaluation of `section5VertexEquiv.symm`. -/
@[simp, grind =] theorem section5VertexEquiv_symm_apply (s : Unit ⊕ (Fin 6 × Fin 3) ⊕ Unit) :
    section5VertexEquiv.symm s = match s with
      | .inl () => .x1 | .inr (.inl p) => .layer p.1 p.2 | .inr (.inr ()) => .y := by
  rcases s with ⟨⟩ | ⟨i, k⟩ | ⟨⟩ <;> rfl

/-- Canonical `Fintype` instance on `Section5Vertex`. -/
instance instFintypeSection5Vertex : Fintype Section5Vertex :=
  Fintype.ofEquiv (Unit ⊕ (Fin 6 × Fin 3) ⊕ Unit) section5VertexEquiv.symm

/-- `Section5Vertex` has at least two distinct vertices (`x1 ≠ y`). -/
instance instNontrivialSection5Vertex : Nontrivial Section5Vertex := ⟨⟨.x1, .y, by decide⟩⟩

/-- `Section5Vertex` has $1 + 6 \times 3 + 1 = 20$ vertices. -/
@[simp, grind =] theorem card_section5Vertex : Fintype.card Section5Vertex = 20 := by
  rw [Fintype.card_congr section5VertexEquiv]; simp

private lemma sum_section5Vertex (f : Section5Vertex → ℝ) :
    ∑ v : Section5Vertex, f v =
      f .x1 + (∑ i : Fin 6, ∑ k : Fin 3, f (.layer i k)) + f .y := by
  rw [← Equiv.sum_comp section5VertexEquiv.symm f]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    section5VertexEquiv_symm_apply, add_assoc]

/-- The 20-vertex seven-layer return digraph with arcs `x1 → layer 0 j`,
`layer i.castSucc k → layer i.succ j` (`i : Fin 5`), `layer 5 k → x1`, `layer 5 k → y`, `x1 → y`,
and `y → x1`. -/
def layeredReturnDigraph : Digraph Section5Vertex where
  Adj u v := match u, v with
    | .x1, .layer i _ => i = 0 | .x1, .y => True
    | .layer i₁ _, .layer i₂ _ => i₁.1 + 1 = i₂.1
    | .layer i _, .x1 | .layer i _, .y => i = 5
    | .y, .x1 => True | _, _ => False

/-- Definitional unfolding of `layeredReturnDigraph`. -/
theorem layeredReturnDigraph_def :
    layeredReturnDigraph = ⟨fun u v ↦ match u, v with
      | .x1, .layer i _ => i = 0 | .x1, .y => True
      | .layer i₁ _, .layer i₂ _ => i₁.1 + 1 = i₂.1
      | .layer i _, .x1 | .layer i _, .y => i = 5
      | .y, .x1 => True | _, _ => False⟩ := rfl

/-- Adjacency characterization for `layeredReturnDigraph`. -/
@[simp, grind =] theorem layeredReturnDigraph_adj (u v : Section5Vertex) :
    layeredReturnDigraph.Adj u v ↔ match u, v with
      | .x1, .layer i _ => i = 0 | .x1, .y => True
      | .layer i₁ _, .layer i₂ _ => i₁.1 + 1 = i₂.1
      | .layer i _, .x1 | .layer i _, .y => i = 5
      | .y, .x1 => True | _, _ => False := Iff.rfl

/-- Decidable adjacency on `layeredReturnDigraph`. -/
instance instDecidableRelLayeredReturnDigraphAdj : DecidableRel layeredReturnDigraph.Adj :=
  fun u v ↦ by cases u <;> cases v <;> dsimp [layeredReturnDigraph] <;> infer_instance

/-- Directed arc `x1 → layer 0 j`. -/
theorem adj_x1_layer0 (j : Fin 3) : layeredReturnDigraph.Adj .x1 (.layer 0 j) := rfl
/-- Directed arc `layer i.castSucc k → layer i.succ j`. -/
theorem adj_layer_castSucc_succ (i : Fin 5) (k j : Fin 3) :
    layeredReturnDigraph.Adj (.layer i.castSucc k) (.layer i.succ j) := by simp [Fin.val_castSucc]
/-- Directed arc `layer 5 k → x1`. -/
theorem adj_layer5_x1 (k : Fin 3) : layeredReturnDigraph.Adj (.layer 5 k) .x1 := rfl
/-- Directed arc `layer 5 k → y`. -/
theorem adj_layer5_y (k : Fin 3) : layeredReturnDigraph.Adj (.layer 5 k) .y := rfl
/-- Directed arc `x1 → y`. -/
theorem adj_x1_y : layeredReturnDigraph.Adj .x1 .y := trivial
/-- Directed arc `y → x1`. -/
theorem adj_y_x1 : layeredReturnDigraph.Adj .y .x1 := trivial

/-- Exact characterization of out-neighbors of `x1` in `layeredReturnDigraph`. -/
theorem layeredReturnDigraph_adj_x1_left (v : Section5Vertex) :
    layeredReturnDigraph.Adj .x1 v ↔ (∃ j : Fin 3, v = .layer 0 j) ∨ v = .y := by
  cases v with
  | x1 | y => simp
  | layer i j =>
    simp only [layeredReturnDigraph_adj, Section5Vertex.layer.injEq, reduceCtorEq, or_false]
    exact ⟨fun hi ↦ ⟨j, hi, rfl⟩, fun ⟨_, hi, _⟩ ↦ hi⟩

/-- Exact characterization of predecessors of `x1` in `layeredReturnDigraph`. -/
theorem layeredReturnDigraph_adj_x1_right (u : Section5Vertex) :
    layeredReturnDigraph.Adj u .x1 ↔ (∃ k : Fin 3, u = .layer 5 k) ∨ u = .y := by
  cases u with
  | x1 | y => simp
  | layer i k =>
    simp only [layeredReturnDigraph_adj, Section5Vertex.layer.injEq, reduceCtorEq, or_false]
    exact ⟨fun hi ↦ ⟨k, hi, rfl⟩, fun ⟨_, hi, _⟩ ↦ hi⟩

private lemma transGen_from_x1_layer (m : ℕ) (hm : m < 6) (k : Fin 3) :
    TransGen layeredReturnDigraph.Adj .x1 (.layer ⟨m, hm⟩ k) := by
  induction m generalizing k with
  | zero => exact TransGen.single (adj_x1_layer0 k)
  | succ m ih =>
    have hm₀ : m < 6 := Nat.lt_of_succ_lt hm
    exact (ih hm₀ 0).tail (by simp : layeredReturnDigraph.Adj (.layer ⟨m, hm₀⟩ 0) (.layer _ k))

private lemma transGen_layer_to_x1 : ∀ (d : ℕ) (i : Fin 6) (k : Fin 3), 5 - i.1 = d →
    TransGen layeredReturnDigraph.Adj (.layer i k) .x1
  | 0, i, k, hd => Fin.ext (by omega : i.1 = (5 : Fin 6).1) ▸ TransGen.single (adj_layer5_x1 k)
  | d + 1, i, k, hd =>
    let i' : Fin 6 := ⟨i.1 + 1, by omega⟩
    TransGen.head (by simp [i'] : layeredReturnDigraph.Adj (.layer i k) (.layer i' 0))
      (transGen_layer_to_x1 d i' 0 (by simp [i']; omega))

/-- `layeredReturnDigraph` is strongly connected in positive steps. -/
theorem transGen_layeredReturnDigraph (u v : Section5Vertex) :
    TransGen layeredReturnDigraph.Adj u v := by
  have hto : TransGen layeredReturnDigraph.Adj u .x1 := match u with
    | .x1 => (TransGen.single adj_x1_y).tail adj_y_x1
    | .layer i k => transGen_layer_to_x1 (5 - i.1) i k rfl
    | .y => TransGen.single adj_y_x1
  have hfrom : TransGen layeredReturnDigraph.Adj .x1 v := match v with
    | .x1 => (TransGen.single adj_x1_y).tail adj_y_x1
    | .layer i k => transGen_from_x1_layer i.1 i.2 k
    | .y => TransGen.single adj_x1_y
  exact hto.trans hfrom

end LayeredDigraph

/-! ### Literal Unbalanced Weights vs. Repaired Zero-Divergence Weights -/

section EdgeWeightsAndDivergence

/-- Literal edge weights on `layeredReturnDigraph`: `a 0 + a 1 + a 2` on `x1 → layer 0 j` and
`y → x1`, `a j` on `layer i₁ k → layer i₂ j`, and `(a 0 + a 1 + a 2) / 2` on `layer 5 k → x1`,
`layer 5 k → y`, and `x1 → y`. -/
noncomputable def literalSection5Weights (a : Fin 3 → ℝ) (e : layeredReturnDigraph.Edge) : ℝ :=
  match e.1.1, e.1.2 with
  | .x1, .layer _ _ | .y, .x1 => a 0 + a 1 + a 2
  | .layer _ _, .layer _ j => a j
  | .layer _ _, .x1 | .layer _ _, .y | .x1, .y => (a 0 + a 1 + a 2) / 2
  | _, _ => 0

/-- Definitional unfolding of `literalSection5Weights`. -/
theorem literalSection5Weights_def (a : Fin 3 → ℝ) :
    literalSection5Weights a = fun e ↦ match e.1.1, e.1.2 with
      | .x1, .layer _ _ | .y, .x1 => a 0 + a 1 + a 2 | .layer _ _, .layer _ j => a j
      | .layer _ _, .x1 | .layer _ _, .y | .x1, .y => (a 0 + a 1 + a 2) / 2 | _, _ => 0 := rfl

/-- Coordinate evaluation of `literalSection5Weights`. -/
@[simp, grind =]
theorem literalSection5Weights_apply (a : Fin 3 → ℝ) (e : layeredReturnDigraph.Edge) :
    literalSection5Weights a e = match e.1.1, e.1.2 with
      | .x1, .layer _ _ | .y, .x1 => a 0 + a 1 + a 2 | .layer _ _, .layer _ j => a j
      | .layer _ _, .x1 | .layer _ _, .y | .x1, .y => (a 0 + a 1 + a 2) / 2 | _, _ => 0 := rfl

/-- Under positive parameters `a k > 0`, `literalSection5Weights a` is strictly positive. -/
theorem literalSection5Weights_pos {a : Fin 3 → ℝ} (ha : ∀ k, 0 < a k)
    (e : layeredReturnDigraph.Edge) : 0 < literalSection5Weights a e := by
  rcases e with ⟨⟨u, v⟩, hadj⟩
  have hsum : 0 < a 0 + a 1 + a 2 := by linarith [ha 0, ha 1, ha 2]
  match u, v with
  | .x1, .layer _ _ | .y, .x1 => exact hsum
  | .layer _ _, .layer _ j => exact ha j
  | .layer _ _, .x1 | .layer _ _, .y | .x1, .y => exact half_pos hsum
  | .x1, .x1 | .y, .layer _ _ | .y, .y => exact False.elim hadj

private lemma divergence_eq_sum_weightMatrix (w : layeredReturnDigraph.Edge → ℝ)
    (v : Section5Vertex) :
    layeredReturnDigraph.divergence w v =
      (∑ u : Section5Vertex, layeredReturnDigraph.weightMatrix w u v) -
        (∑ u : Section5Vertex, layeredReturnDigraph.weightMatrix w v u) := by
  rw [Digraph.divergence_def, ← Digraph.inWeight_weightMatrix, ← Digraph.outWeight_weightMatrix,
    Matrix.inWeight_def, Matrix.outWeight_def]

private lemma divergence_at_x1_and_y (w : layeredReturnDigraph.Edge → ℝ) :
    layeredReturnDigraph.divergence w .x1 =
      ((∑ k : Fin 3, w ⟨(.layer 5 k, .x1), adj_layer5_x1 k⟩) + w ⟨(.y, .x1), adj_y_x1⟩) -
        ((∑ k : Fin 3, w ⟨(.x1, .layer 0 k), adj_x1_layer0 k⟩) + w ⟨(.x1, .y), adj_x1_y⟩) ∧
    layeredReturnDigraph.divergence w .y =
      (w ⟨(.x1, .y), adj_x1_y⟩ + ∑ k : Fin 3, w ⟨(.layer 5 k, .y), adj_layer5_y k⟩) -
        w ⟨(.y, .x1), adj_y_x1⟩ := by
  have hin5 (v : Section5Vertex) (h5 : ∀ i k, layeredReturnDigraph.Adj (.layer i k) v ↔ i = 5) :
      (∑ i : Fin 6, ∑ k : Fin 3, layeredReturnDigraph.weightMatrix w (.layer i k) v) =
        ∑ k : Fin 3, w ⟨(.layer 5 k, v), (h5 5 k).mpr rfl⟩ := by
    rw [Finset.sum_eq_single 5]
    · exact Finset.sum_congr rfl fun k _ ↦
        layeredReturnDigraph.weightMatrix_apply_of_adj w ((h5 5 k).mpr rfl)
    · exact fun i _ hi ↦ Finset.sum_eq_zero fun k _ ↦
        layeredReturnDigraph.weightMatrix_apply_of_not_adj w (mt (h5 i k).mp hi)
    · simp
  have hx1_out : (∑ i : Fin 6, ∑ k : Fin 3, layeredReturnDigraph.weightMatrix w .x1 (.layer i k)) =
      ∑ k : Fin 3, w ⟨(.x1, .layer 0 k), adj_x1_layer0 k⟩ := by
    rw [Finset.sum_eq_single 0]
    · exact Finset.sum_congr rfl fun k _ ↦
        layeredReturnDigraph.weightMatrix_apply_of_adj w (adj_x1_layer0 k)
    · exact fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦
        layeredReturnDigraph.weightMatrix_apply_of_not_adj w (by simp [hi])
    · simp
  have hy_out : (∑ i : Fin 6, ∑ k : Fin 3, layeredReturnDigraph.weightMatrix w .y (.layer i k)) =
      0 := Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
    layeredReturnDigraph.weightMatrix_apply_of_not_adj w (by simp)
  refine ⟨?_, ?_⟩
  · rw [divergence_eq_sum_weightMatrix, sum_section5Vertex, sum_section5Vertex,
      hin5 .x1 (fun _ _ ↦ Iff.rfl), hx1_out,
      layeredReturnDigraph.weightMatrix_apply_of_adj w adj_x1_y,
      layeredReturnDigraph.weightMatrix_apply_of_adj w adj_y_x1,
      layeredReturnDigraph.weightMatrix_apply_of_not_adj w
        (by simp : ¬ layeredReturnDigraph.Adj .x1 .x1)]; ring
  · rw [divergence_eq_sum_weightMatrix, sum_section5Vertex, sum_section5Vertex,
      hin5 .y (fun _ _ ↦ Iff.rfl), hy_out,
      layeredReturnDigraph.weightMatrix_apply_of_adj w adj_x1_y,
      layeredReturnDigraph.weightMatrix_apply_of_adj w adj_y_x1,
      layeredReturnDigraph.weightMatrix_apply_of_not_adj w
        (by simp : ¬ layeredReturnDigraph.Adj .y .y)]; ring

private lemma outWeightSum_layer_eq (a : Fin 3 → ℝ) (w : layeredReturnDigraph.Edge → ℝ)
    (i : Fin 6) (j : Fin 3)
    (h_inter : ∀ (i' : Fin 6) (h : i.1 + 1 = i'.1),
      (∑ k : Fin 3, w ⟨(.layer i j, .layer i' k), h⟩) = a 0 + a 1 + a 2)
    (hx1 : w ⟨(.layer 5 j, .x1), adj_layer5_x1 j⟩ = (a 0 + a 1 + a 2) / 2)
    (hy : w ⟨(.layer 5 j, .y), adj_layer5_y j⟩ = (a 0 + a 1 + a 2) / 2) :
    (∑ u : Section5Vertex, layeredReturnDigraph.weightMatrix w (.layer i j) u) =
      a 0 + a 1 + a 2 := by
  rw [sum_section5Vertex]
  by_cases hi5 : i = 5
  · subst hi5
    have hout : (∑ i' : Fin 6, ∑ k : Fin 3,
        layeredReturnDigraph.weightMatrix w (.layer 5 j) (.layer i' k)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        layeredReturnDigraph.weightMatrix_apply_of_not_adj w (by simp; omega)
    rw [hout, layeredReturnDigraph.weightMatrix_apply_of_adj w (adj_layer5_x1 j),
      layeredReturnDigraph.weightMatrix_apply_of_adj w (adj_layer5_y j), hx1, hy]; ring
  · let inext : Fin 6 := ⟨i.1 + 1, by omega⟩
    have hout : (∑ i' : Fin 6, ∑ k : Fin 3,
        layeredReturnDigraph.weightMatrix w (.layer i j) (.layer i' k)) = a 0 + a 1 + a 2 := by
      rw [Finset.sum_eq_single inext]
      · rw [Finset.sum_congr rfl fun k _ ↦ layeredReturnDigraph.weightMatrix_apply_of_adj w
          (x := .layer i j) (y := .layer inext k) rfl]
        exact h_inter inext rfl
      · exact fun i' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦
          layeredReturnDigraph.weightMatrix_apply_of_not_adj w fun h ↦ hne (Fin.ext h.symm)
      · simp
    rw [hout, layeredReturnDigraph.weightMatrix_apply_of_not_adj w (by simp [hi5]),
      layeredReturnDigraph.weightMatrix_apply_of_not_adj w (by simp [hi5])]; ring

private lemma inWeightSum_layer_zero (w : layeredReturnDigraph.Edge → ℝ) (j : Fin 3) :
    (∑ u : Section5Vertex, layeredReturnDigraph.weightMatrix w u (.layer 0 j)) =
      w ⟨(.x1, .layer 0 j), adj_x1_layer0 j⟩ := by
  rw [sum_section5Vertex]
  have hin : (∑ i : Fin 6, ∑ k : Fin 3,
      layeredReturnDigraph.weightMatrix w (.layer i k) (.layer 0 j)) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      layeredReturnDigraph.weightMatrix_apply_of_not_adj w (by simp)
  rw [hin, layeredReturnDigraph.weightMatrix_apply_of_adj w (adj_x1_layer0 j),
    layeredReturnDigraph.weightMatrix_apply_of_not_adj w (by simp)]; ring

private lemma inWeightSum_layer_succ (w : layeredReturnDigraph.Edge → ℝ) (i : Fin 5) (j : Fin 3) :
    (∑ u : Section5Vertex, layeredReturnDigraph.weightMatrix w u (.layer i.succ j)) =
      ∑ k : Fin 3, w ⟨(.layer i.castSucc k, .layer i.succ j), adj_layer_castSucc_succ i k j⟩ := by
  rw [sum_section5Vertex]
  have hin : (∑ i₁ : Fin 6, ∑ k : Fin 3, layeredReturnDigraph.weightMatrix w (.layer i₁ k)
      (.layer i.succ j)) =
      ∑ k : Fin 3, w ⟨(.layer i.castSucc k, .layer i.succ j), adj_layer_castSucc_succ i k j⟩ := by
    rw [Finset.sum_eq_single i.castSucc]
    · exact Finset.sum_congr rfl fun k _ ↦
        layeredReturnDigraph.weightMatrix_apply_of_adj w (adj_layer_castSucc_succ i k j)
    · intro i₁ _ hne
      refine Finset.sum_eq_zero fun _ _ ↦ layeredReturnDigraph.weightMatrix_apply_of_not_adj w ?_
      simp only [layeredReturnDigraph_adj, Fin.val_succ, add_left_inj]
      exact fun h ↦ hne (Fin.ext h)
    · simp
  rw [hin, layeredReturnDigraph.weightMatrix_apply_of_not_adj w (by simp),
    layeredReturnDigraph.weightMatrix_apply_of_not_adj w (by simp)]; ring

/-- Exact divergence of `literalSection5Weights a` at vertex `y`: `a 0 + a 1 + a 2`. -/
theorem divergence_literalSection5Weights_y (a : Fin 3 → ℝ) :
    layeredReturnDigraph.divergence (literalSection5Weights a) .y = a 0 + a 1 + a 2 := by
  rw [(divergence_at_x1_and_y (literalSection5Weights a)).2]
  simp only [literalSection5Weights_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; ring

/-- Exact divergence of `literalSection5Weights a` at vertex `x1`: `-(a 0 + a 1 + a 2)`. -/
theorem divergence_literalSection5Weights_x1 (a : Fin 3 → ℝ) :
    layeredReturnDigraph.divergence (literalSection5Weights a) .x1 = -(a 0 + a 1 + a 2) := by
  rw [(divergence_at_x1_and_y (literalSection5Weights a)).1]
  simp only [literalSection5Weights_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; ring

/-- At every vertex `layer 0 j`, `literalSection5Weights a` has zero divergence. -/
theorem divergence_literalSection5Weights_layer_zero (a : Fin 3 → ℝ) (j : Fin 3) :
    layeredReturnDigraph.divergence (literalSection5Weights a) (.layer 0 j) = 0 := by
  rw [divergence_eq_sum_weightMatrix, inWeightSum_layer_zero,
    outWeightSum_layer_eq a (literalSection5Weights a) 0 j
      (fun _ _ ↦ by simp [Fin.sum_univ_three]) (by simp) (by simp)]
  simp

/-- Exact divergence of `literalSection5Weights a` at `layer i.succ j`:
`3 * a j - (a 0 + a 1 + a 2)`. -/
theorem divergence_literalSection5Weights_layer_succ (a : Fin 3 → ℝ) (i : Fin 5) (j : Fin 3) :
    layeredReturnDigraph.divergence (literalSection5Weights a) (.layer i.succ j) =
      3 * a j - (a 0 + a 1 + a 2) := by
  rw [divergence_eq_sum_weightMatrix, inWeightSum_layer_succ,
    outWeightSum_layer_eq a (literalSection5Weights a) i.succ j
      (fun _ _ ↦ by simp [Fin.sum_univ_three]) (by simp) (by simp)]
  simp only [literalSection5Weights_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; ring

/-- **Counterexample to zero-divergence of `literalSection5Weights`**: for all `a k > 0`,
`literalSection5Weights a` has non-zero divergence at `y` and `x1`, and at `layer 1 0` whenever
`3 * a 0 ≠ a 0 + a 1 + a 2`. -/
theorem literalSection5Weights_divergence_ne_zero {a : Fin 3 → ℝ} (ha : ∀ k, 0 < a k) :
    layeredReturnDigraph.divergence (literalSection5Weights a) .y ≠ 0 ∧
      layeredReturnDigraph.divergence (literalSection5Weights a) .x1 ≠ 0 ∧
      (3 * a 0 ≠ a 0 + a 1 + a 2 →
        layeredReturnDigraph.divergence (literalSection5Weights a) (.layer 1 0) ≠ 0) := by
  have hsum : 0 < a 0 + a 1 + a 2 := by linarith [ha 0, ha 1, ha 2]
  refine ⟨by rw [divergence_literalSection5Weights_y]; exact hsum.ne',
    by rw [divergence_literalSection5Weights_x1]; linarith, fun hne ↦ ?_⟩
  rw [show (1 : Fin 6) = (0 : Fin 5).succ from rfl, divergence_literalSection5Weights_layer_succ]
  exact sub_ne_zero.mpr hne

/-- Repaired balanced edge weights on `layeredReturnDigraph`: `a 0 + a 1 + a 2` on
`x1 → layer 0 j`, cyclic Latin-square weights `a (j + k)` on `layer i₁ k → layer i₂ j`,
`(a 0 + a 1 + a 2) / 2` on `layer 5 k → x1`, `layer 5 k → y`, and `x1 → y`, and
`2 * (a 0 + a 1 + a 2)` on `y → x1`. -/
noncomputable def balancedSection5Weights (a : Fin 3 → ℝ) (e : layeredReturnDigraph.Edge) : ℝ :=
  match e.1.1, e.1.2 with
  | .x1, .layer _ _ => a 0 + a 1 + a 2
  | .layer _ k, .layer _ j => a (j + k)
  | .layer _ _, .x1 | .layer _ _, .y | .x1, .y => (a 0 + a 1 + a 2) / 2
  | .y, .x1 => 2 * (a 0 + a 1 + a 2)
  | _, _ => 0

/-- Definitional unfolding of `balancedSection5Weights`. -/
theorem balancedSection5Weights_def (a : Fin 3 → ℝ) :
    balancedSection5Weights a = fun e ↦ match e.1.1, e.1.2 with
      | .x1, .layer _ _ => a 0 + a 1 + a 2 | .layer _ k, .layer _ j => a (j + k)
      | .layer _ _, .x1 | .layer _ _, .y | .x1, .y => (a 0 + a 1 + a 2) / 2
      | .y, .x1 => 2 * (a 0 + a 1 + a 2) | _, _ => 0 := rfl

/-- Coordinate evaluation of `balancedSection5Weights`. -/
@[simp, grind =]
theorem balancedSection5Weights_apply (a : Fin 3 → ℝ) (e : layeredReturnDigraph.Edge) :
    balancedSection5Weights a e = match e.1.1, e.1.2 with
      | .x1, .layer _ _ => a 0 + a 1 + a 2 | .layer _ k, .layer _ j => a (j + k)
      | .layer _ _, .x1 | .layer _ _, .y | .x1, .y => (a 0 + a 1 + a 2) / 2
      | .y, .x1 => 2 * (a 0 + a 1 + a 2) | _, _ => 0 := rfl

/-- When `a` is constant, `balancedSection5Weights a` assigns `a j` to `layer i.castSucc k →
layer i.succ j`. -/
theorem balancedSection5Weights_layer_eq_of_const {a : Fin 3 → ℝ} (h01 : a 0 = a 1)
    (h12 : a 1 = a 2) (i : Fin 5) (k j : Fin 3) :
    balancedSection5Weights a ⟨(.layer i.castSucc k, .layer i.succ j),
      adj_layer_castSucc_succ i k j⟩ = a j := by
  simp only [balancedSection5Weights_apply]; fin_cases j <;> fin_cases k <;> simp [h01, h12]

/-- Under positive parameters `a k > 0`, `balancedSection5Weights a` is strictly positive. -/
theorem balancedSection5Weights_pos {a : Fin 3 → ℝ} (ha : ∀ k, 0 < a k)
    (e : layeredReturnDigraph.Edge) : 0 < balancedSection5Weights a e := by
  rcases e with ⟨⟨u, v⟩, hadj⟩
  have hsum : 0 < a 0 + a 1 + a 2 := by linarith [ha 0, ha 1, ha 2]
  match u, v with
  | .x1, .layer _ _ => exact hsum
  | .layer _ k, .layer _ j => exact ha (j + k)
  | .layer _ _, .x1 | .layer _ _, .y | .x1, .y => exact half_pos hsum
  | .y, .x1 => exact mul_pos two_pos hsum
  | .x1, .x1 | .y, .layer _ _ | .y, .y => exact False.elim hadj

/-- **Zero-divergence theorem for `balancedSection5Weights`**: for every `a : Fin 3 → ℝ` and every
vertex `v : Section5Vertex`, `layeredReturnDigraph.divergence (balancedSection5Weights a) v = 0`. -/
theorem divergence_balancedSection5Weights_eq_zero (a : Fin 3 → ℝ) (v : Section5Vertex) :
    layeredReturnDigraph.divergence (balancedSection5Weights a) v = 0 := by
  cases v with
  | x1 =>
    rw [(divergence_at_x1_and_y (balancedSection5Weights a)).1]
    simp only [balancedSection5Weights_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  | y =>
    rw [(divergence_at_x1_and_y (balancedSection5Weights a)).2]
    simp only [balancedSection5Weights_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  | layer i j =>
    have hsum_r : (∑ k : Fin 3, a (k + j)) = a 0 + a 1 + a 2 := by
      fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
    have hsum_l : (∑ k : Fin 3, a (j + k)) = a 0 + a 1 + a 2 := by
      fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
    rw [divergence_eq_sum_weightMatrix, outWeightSum_layer_eq a (balancedSection5Weights a) i j
      (fun _ _ ↦ hsum_r) (by simp) (by simp)]
    refine Fin.cases ?_ (fun i₀ ↦ ?_) i
    · rw [inWeightSum_layer_zero]; simp
    · rw [inWeightSum_layer_succ]; simp only [balancedSection5Weights_apply, hsum_l, sub_self]

/-- Under positive parameters `a k > 0`, `beEnvMeasure layeredReturnDigraph` with
`balancedSection5Weights a` is a probability measure. -/
theorem isProbabilityMeasure_beEnvMeasure_balancedSection5Weights {a : Fin 3 → ℝ}
    (ha : ∀ k, 0 < a k) :
    IsProbabilityMeasure (beEnvMeasure layeredReturnDigraph (balancedSection5Weights a)) :=
  isProbabilityMeasure_beEnvMeasure_of_transGen transGen_layeredReturnDigraph
    (balancedSection5Weights_pos ha)

end EdgeWeightsAndDivergence

/-! ### Canonical Primal and Reversed Outgoing Edges -/

section OutgoingEdges

/-- Outgoing edge `x1 → layer 0 j` from `x1` in `layeredReturnDigraph`. -/
def outEdgeX1Layer0 (j : Fin 3) : layeredReturnDigraph.OutEdge .x1 :=
  ⟨⟨(.x1, .layer 0 j), adj_x1_layer0 j⟩, rfl⟩
/-- Definitional unfolding of `outEdgeX1Layer0`. -/
theorem outEdgeX1Layer0_def (j : Fin 3) :
    outEdgeX1Layer0 j = ⟨⟨(.x1, .layer 0 j), adj_x1_layer0 j⟩, rfl⟩ := rfl
/-- Underlying vertex pair of `outEdgeX1Layer0`. -/
@[simp, grind =] theorem outEdgeX1Layer0_coe (j : Fin 3) :
    ((outEdgeX1Layer0 j : layeredReturnDigraph.Edge) : Section5Vertex × Section5Vertex) =
      (.x1, .layer 0 j) := rfl

/-- Reversed arc `layer 0 j → x1` in `layeredReturnDigraph.reverse`. -/
theorem rev_adj_layer0_x1 (j : Fin 3) : layeredReturnDigraph.reverse.Adj (.layer 0 j) .x1 :=
  (layeredReturnDigraph.reverse_adj _ _).mpr (adj_x1_layer0 j)

/-- Outgoing edge `layer 0 j → x1` from `layer 0 j` in `layeredReturnDigraph.reverse`. -/
def revOutEdgeLayer0X1 (j : Fin 3) : layeredReturnDigraph.reverse.OutEdge (.layer 0 j) :=
  ⟨⟨(.layer 0 j, .x1), rev_adj_layer0_x1 j⟩, rfl⟩
/-- Definitional unfolding of `revOutEdgeLayer0X1`. -/
theorem revOutEdgeLayer0X1_def (j : Fin 3) :
    revOutEdgeLayer0X1 j = ⟨⟨(.layer 0 j, .x1), rev_adj_layer0_x1 j⟩, rfl⟩ := rfl
/-- Underlying vertex pair of `revOutEdgeLayer0X1`. -/
@[simp, grind =] theorem revOutEdgeLayer0X1_coe (j : Fin 3) :
    ((revOutEdgeLayer0X1 j : layeredReturnDigraph.reverse.Edge) : Section5Vertex × Section5Vertex) =
      (.layer 0 j, .x1) := rfl

/-- Outgoing edge `x1 → layer 5 k` from `x1` in `layeredReturnDigraph.reverse`. -/
def revOutEdgeX1Layer5 (k : Fin 3) : layeredReturnDigraph.reverse.OutEdge .x1 :=
  ⟨⟨(.x1, .layer 5 k), (layeredReturnDigraph.reverse_adj _ _).mpr (adj_layer5_x1 k)⟩, rfl⟩
/-- Definitional unfolding of `revOutEdgeX1Layer5`. -/
theorem revOutEdgeX1Layer5_def (k : Fin 3) :
    revOutEdgeX1Layer5 k =
      ⟨⟨(.x1, .layer 5 k), (layeredReturnDigraph.reverse_adj _ _).mpr (adj_layer5_x1 k)⟩, rfl⟩ :=
  rfl
/-- Underlying vertex pair of `revOutEdgeX1Layer5`. -/
@[simp, grind =] theorem revOutEdgeX1Layer5_coe (k : Fin 3) :
    ((revOutEdgeX1Layer5 k : layeredReturnDigraph.reverse.Edge) : Section5Vertex × Section5Vertex) =
      (.x1, .layer 5 k) := rfl

/-- Outgoing edge `x1 → y` from `x1` in `layeredReturnDigraph.reverse`. -/
def revOutEdgeX1Y : layeredReturnDigraph.reverse.OutEdge .x1 :=
  ⟨⟨(.x1, .y), (layeredReturnDigraph.reverse_adj _ _).mpr adj_y_x1⟩, rfl⟩
/-- Definitional unfolding of `revOutEdgeX1Y`. -/
theorem revOutEdgeX1Y_def :
    revOutEdgeX1Y = ⟨⟨(.x1, .y), (layeredReturnDigraph.reverse_adj _ _).mpr adj_y_x1⟩, rfl⟩ := rfl
/-- Underlying vertex pair of `revOutEdgeX1Y`. -/
@[simp, grind =] theorem revOutEdgeX1Y_coe :
    ((revOutEdgeX1Y : layeredReturnDigraph.reverse.Edge) : Section5Vertex × Section5Vertex) =
      (.x1, .y) := rfl

/-- Outgoing edge `y → layer 5 k` from `y` in `layeredReturnDigraph.reverse`. -/
def revOutEdgeYLayer5 (k : Fin 3) : layeredReturnDigraph.reverse.OutEdge .y :=
  ⟨⟨(.y, .layer 5 k), (layeredReturnDigraph.reverse_adj _ _).mpr (adj_layer5_y k)⟩, rfl⟩
/-- Definitional unfolding of `revOutEdgeYLayer5`. -/
theorem revOutEdgeYLayer5_def (k : Fin 3) :
    revOutEdgeYLayer5 k =
      ⟨⟨(.y, .layer 5 k), (layeredReturnDigraph.reverse_adj _ _).mpr (adj_layer5_y k)⟩, rfl⟩ := rfl
/-- Underlying vertex pair of `revOutEdgeYLayer5`. -/
@[simp, grind =] theorem revOutEdgeYLayer5_coe (k : Fin 3) :
    ((revOutEdgeYLayer5 k : layeredReturnDigraph.reverse.Edge) : Section5Vertex × Section5Vertex) =
      (.y, .layer 5 k) := rfl

end OutgoingEdges

end Papers.arxiv_2310_17123
