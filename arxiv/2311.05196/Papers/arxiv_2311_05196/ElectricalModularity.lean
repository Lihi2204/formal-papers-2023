module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ting Kao, Jia-Le Liao, Hsiu-Chuan Hsu,
   "Solving Combinatorial Optimization Problems on Fujitsu Digital Annealer", arXiv:2311.05196,
   https://arxiv.org/abs/2311.05196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Papers.arxiv_2311_05196.Modularity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Electrical Modularity for Power Distribution Networks (`arXiv:2311.05196`, Section II.C)

This module formalizes the electrical modularity model of Section II.C (and structural
boundary-vs-interior edge-weight properties from Section III.C) of Yu-Ting Kao, Jia-Le Liao,
and Hsiu-Chuan Hsu, *Solving Combinatorial Optimization Problems on Fujitsu Digital Annealer*
(`arXiv:2311.05196`), proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2311_05196.impedanceWeight`: edge weight $w(r, x) = |r + \mathrm{i} x|^{-1}$
  derived from resistance $r$ and reactance $x$.
* `Papers.arxiv_2311_05196.ElectricalGrid`: simple power-network graph (parallel edges excluded)
  equipped with symmetric line resistances and reactances with nonzero complex impedance on every
  transmission line.
* `Papers.arxiv_2311_05196.ElectricalGrid.adjMatrix`: induced impedance-weighted adjacency matrix.
* `Papers.arxiv_2311_05196.ElectricalGrid.intraEdgeCount`,
  `Papers.arxiv_2311_05196.ElectricalGrid.interEdgeCount`,
  `Papers.arxiv_2311_05196.ElectricalGrid.intraAvgWeight`,
  `Papers.arxiv_2311_05196.ElectricalGrid.interAvgWeight`: intra-community and boundary edge
  counts and average electrical admittances.

## Main results

* `Papers.arxiv_2311_05196.impedanceWeight_eq_inv_sqrt`,
  `Papers.arxiv_2311_05196.impedanceWeight_pos`,
  `Papers.arxiv_2311_05196.impedanceWeight_anti`: exact formula $1 / \sqrt{r^2 + x^2}$,
  strict positivity, and antitonicity in impedance magnitude.
* `Papers.arxiv_2311_05196.ElectricalGrid.isSymm_adjMatrix`,
  `Papers.arxiv_2311_05196.ElectricalGrid.adjMatrix_nonneg`,
  `Papers.arxiv_2311_05196.ElectricalGrid.totalEdgeWeight_pos_iff`: structural validity of the
  electrical adjacency matrix.
* `Papers.arxiv_2311_05196.ElectricalGrid.modularity_bounds`,
  `Papers.arxiv_2311_05196.ElectricalGrid.modularityQuboObj_oneHotEncode`: electrical modularity
  range $[-1/2, 1)$ and QUBO equivalence.
* `Papers.arxiv_2311_05196.ElectricalGrid.intraEdgeCount_frac_lt_intraEdgeFraction`:
  weaker boundary weights strictly boost the intra-community weight fraction over the unweighted
  edge-count fraction.
* `Papers.arxiv_2311_05196.witness_electricalGrid_four_bus`:
  concrete 4-bus, 2-microgrid witness with complex impedances `3 + 4i` (internal) and `12 + 16i`
  (boundary tie line) achieving exact electrical modularity `7 / 18`.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2311_05196

/-! ### 1. Complex Impedance Edge Weight -/

/-- Electrical edge weight $w(r, x) = \frac{1}{|r + \mathrm{i} x|}$ determined by line resistance
`r` and reactance `x` (`arXiv:2311.05196`, §II.C). -/
noncomputable def impedanceWeight (r x : ℝ) : ℝ :=
  ‖(r : ℂ) + (x : ℂ) * Complex.I‖⁻¹

/-- Pythagorean square-root formula $w(r, x) = (\sqrt{r^2 + x^2})^{-1}$. -/
theorem impedanceWeight_eq_inv_sqrt (r x : ℝ) :
    impedanceWeight r x = (Real.sqrt (r ^ 2 + x ^ 2))⁻¹ := by
  rw [impedanceWeight, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  rw [sq, sq]

/-- Fraction form $w(r, x) = 1 / \sqrt{r^2 + x^2}$. -/
theorem impedanceWeight_eq_one_div_sqrt (r x : ℝ) :
    impedanceWeight r x = 1 / Real.sqrt (r ^ 2 + x ^ 2) := by
  rw [impedanceWeight_eq_inv_sqrt, one_div]

/-- Every impedance weight is nonnegative. -/
theorem impedanceWeight_nonneg (r x : ℝ) : 0 ≤ impedanceWeight r x := by
  rw [impedanceWeight_eq_inv_sqrt]
  exact inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- Nonzero complex impedance (`r ≠ 0 ∨ x ≠ 0`) yields a strictly positive edge weight. -/
theorem impedanceWeight_pos {r x : ℝ} (h : r ≠ 0 ∨ x ≠ 0) : 0 < impedanceWeight r x := by
  rw [impedanceWeight_eq_inv_sqrt]
  have hsum_pos : 0 < r ^ 2 + x ^ 2 := by
    rcases h with hr | hx
    · have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      linarith
    · have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
      have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      linarith
  exact inv_pos.mpr (Real.sqrt_pos.mpr hsum_pos)

/-- Larger impedance magnitude implies smaller edge weight
(antitonicity in $|r + \mathrm{i} x|$). -/
theorem impedanceWeight_anti {r₁ x₁ r₂ x₂ : ℝ} (hpos : 0 < r₁ ^ 2 + x₁ ^ 2)
    (hle : r₁ ^ 2 + x₁ ^ 2 ≤ r₂ ^ 2 + x₂ ^ 2) :
    impedanceWeight r₂ x₂ ≤ impedanceWeight r₁ x₁ := by
  rw [impedanceWeight_eq_inv_sqrt, impedanceWeight_eq_inv_sqrt]
  have hs1 : 0 < Real.sqrt (r₁ ^ 2 + x₁ ^ 2) := Real.sqrt_pos.mpr hpos
  exact inv_anti₀ hs1 (Real.sqrt_le_sqrt hle)

/-! ### 2. Electrical Power Network Structure and Modularity Corollaries -/

/-- A simple undirected electrical power network on bus type `V` (parallel lines excluded as in
`arXiv:2311.05196`, §II.C), with symmetric line resistances and reactances and nonzero complex
impedance on every line. -/
@[ext]
structure ElectricalGrid (V : Type*) where
  /-- Underlying simple bus-line graph. -/
  graph : SimpleGraph V
  /-- Line resistance $r_{uv}$. -/
  resistance : V → V → ℝ
  /-- Line reactance $x_{uv}$. -/
  reactance : V → V → ℝ
  /-- Symmetry of line resistance. -/
  resistance_symm : ∀ u v : V, resistance u v = resistance v u
  /-- Symmetry of line reactance. -/
  reactance_symm : ∀ u v : V, reactance u v = reactance v u
  /-- Every transmission line has nonzero complex impedance $r_{uv} + \mathrm{i} x_{uv} \neq 0$. -/
  impedance_ne_zero : ∀ u v : V, graph.Adj u v → resistance u v ≠ 0 ∨ reactance u v ≠ 0

namespace ElectricalGrid

variable {V : Type*}

/-- The impedance-weighted adjacency matrix $A_{uv} = |r_{uv} + \mathrm{i} x_{uv}|^{-1}$ on
edges of `G.graph` and `0` on non-edges (`arXiv:2311.05196`, §II.C). -/
noncomputable def adjMatrix (G : ElectricalGrid V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun u v ↦
    if G.graph.Adj u v then impedanceWeight (G.resistance u v) (G.reactance u v) else 0

/-- Entry evaluation of `ElectricalGrid.adjMatrix` under any decidable adjacency instance. -/
theorem adjMatrix_apply (G : ElectricalGrid V) [DecidableRel G.graph.Adj] (u v : V) :
    G.adjMatrix u v =
      if G.graph.Adj u v then impedanceWeight (G.resistance u v) (G.reactance u v) else 0 := by
  unfold adjMatrix
  simp only [Matrix.of_apply]
  split_ifs <;> rfl

/-- The electrical adjacency matrix is symmetric. -/
theorem isSymm_adjMatrix (G : ElectricalGrid V) : G.adjMatrix.IsSymm := by
  classical
  ext u v
  simp only [Matrix.transpose_apply, adjMatrix_apply, G.graph.adj_comm,
    G.resistance_symm v u, G.reactance_symm v u]

/-- All entries of the electrical adjacency matrix are nonnegative. -/
theorem adjMatrix_nonneg (G : ElectricalGrid V) (u v : V) : 0 ≤ G.adjMatrix u v := by
  classical
  rw [adjMatrix_apply]
  split_ifs
  · exact impedanceWeight_nonneg _ _
  · exact le_rfl

/-- Diagonal entries of the electrical adjacency matrix vanish (no self-loops). -/
@[simp]
theorem adjMatrix_diag (G : ElectricalGrid V) (u : V) : G.adjMatrix u u = 0 := by
  classical
  rw [adjMatrix_apply]
  simp

/-- Adjacent buses carry strictly positive electrical weight. -/
theorem adjMatrix_pos_of_adj (G : ElectricalGrid V) {u v : V} (h : G.graph.Adj u v) :
    0 < G.adjMatrix u v := by
  classical
  rw [adjMatrix_apply]
  simp only [h, ↓reduceIte]
  exact impedanceWeight_pos (G.impedance_ne_zero u v h)

section FiniteGrid

variable [Fintype V]

/-- Positive total edge weight holds if and only if the electrical grid has at least one line. -/
theorem totalEdgeWeight_pos_iff (G : ElectricalGrid V) :
    0 < totalEdgeWeight G.adjMatrix ↔ ∃ u v : V, G.graph.Adj u v := by
  classical
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : totalWeightSum G.adjMatrix = 0 := by
      rw [totalWeightSum_eq_sum]
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      rw [adjMatrix_apply]
      simp only [hnone u v, ↓reduceIte]
    have h2m : 2 * totalEdgeWeight G.adjMatrix = 0 := by
      rw [two_mul_totalEdgeWeight, hzero]
    linarith
  · rintro ⟨u₀, v₀, huv⟩
    have hpos_entry : 0 < G.adjMatrix u₀ v₀ := G.adjMatrix_pos_of_adj huv
    have hrow : G.adjMatrix u₀ v₀ ≤ ∑ v : V, G.adjMatrix u₀ v :=
      Finset.single_le_sum (fun v _ ↦ G.adjMatrix_nonneg u₀ v) (Finset.mem_univ v₀)
    have hsum : (∑ v : V, G.adjMatrix u₀ v) ≤ totalWeightSum G.adjMatrix := by
      rw [totalWeightSum_eq_sum]
      exact Finset.single_le_sum
        (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ G.adjMatrix_nonneg u v) (Finset.mem_univ u₀)
    have h2m : 2 * totalEdgeWeight G.adjMatrix = totalWeightSum G.adjMatrix :=
      two_mul_totalEdgeWeight G.adjMatrix
    linarith

/-- Electrical modularity bounds: on any finite electrical grid with at least one line,
$-1/2 \le Q_{\mathrm{elec}}(c) < 1$ at resolution $\gamma = 1$. -/
theorem modularity_bounds (G : ElectricalGrid V) (hEdge : ∃ u v : V, G.graph.Adj u v)
    {C : Type*} (c : V → C) :
    -(1 / 2 : ℝ) ≤ modularity G.adjMatrix 1 c ∧ modularity G.adjMatrix 1 c < 1 := by
  have hPos : 0 < totalEdgeWeight G.adjMatrix := G.totalEdgeWeight_pos_iff.mpr hEdge
  exact ⟨neg_half_le_modularity_one G.isSymm_adjMatrix G.adjMatrix_nonneg hPos c,
    modularity_lt_one G.adjMatrix_nonneg hPos one_pos c⟩

/-- QUBO identity (Equation (5)) for electrical microgrid community detection. -/
theorem modularityQuboObj_oneHotEncode (G : ElectricalGrid V) (γ : ℝ) {K : ℕ}
    (c : V → Fin K) :
    modularityQuboObj G.adjMatrix γ (oneHotEncode c) = -modularity G.adjMatrix γ c :=
  Papers.arxiv_2311_05196.modularityQuboObj_oneHotEncode G.adjMatrix γ c

/-- Penalized QUBO minimization directly yields a maximum-modularity microgrid partition for
$\lambda > K$ at $\gamma = 1$. -/
theorem penalizedModularityQubo_min_maximizes_modularity (G : ElectricalGrid V)
    (hEdge : ∃ u v : V, G.graph.Adj u v) {K : ℕ} (hK : 1 ≤ K) {lam : ℝ} (hlam : (K : ℝ) < lam)
    {X : V × Fin K → ℝ} (hbin : IsBinaryVector X)
    (hmin : ∀ Y : V × Fin K → ℝ, IsBinaryVector Y →
      penalizedModularityQubo G.adjMatrix 1 lam X ≤
        penalizedModularityQubo G.adjMatrix 1 lam Y) :
    ∃ c : V → Fin K, X = oneHotEncode c ∧
      ∀ c' : V → Fin K, modularity G.adjMatrix 1 c' ≤ modularity G.adjMatrix 1 c :=
  Papers.arxiv_2311_05196.penalizedModularityQubo_min_maximizes_modularity
    G.adjMatrix_nonneg (G.totalEdgeWeight_pos_iff.mpr hEdge) zero_le_one hK (by linarith) hbin hmin

/-! ### 3. Boundary vs. Interior Average Weight Dominance (Section III.C) -/

/-- Number of ordered adjacent pairs `(u, v)` lying inside the same community. -/
noncomputable def intraEdgeCount (G : ElectricalGrid V) {C : Type*} (c : V → C) : ℝ := by
  classical
  exact ∑ u : V, ∑ v : V, if G.graph.Adj u v ∧ c u = c v then (1 : ℝ) else 0

/-- Number of ordered adjacent pairs `(u, v)` crossing between distinct communities. -/
noncomputable def interEdgeCount (G : ElectricalGrid V) {C : Type*} (c : V → C) : ℝ := by
  classical
  exact ∑ u : V, ∑ v : V, if G.graph.Adj u v ∧ c u ≠ c v then (1 : ℝ) else 0

/-- Total ordered electrical weight on intra-community lines. -/
noncomputable def intraTotalWeight (G : ElectricalGrid V) {C : Type*} (c : V → C) : ℝ := by
  classical
  exact ∑ u : V, ∑ v : V, if c u = c v then G.adjMatrix u v else 0

/-- Total ordered electrical weight on boundary (inter-community) lines. -/
noncomputable def interTotalWeight (G : ElectricalGrid V) {C : Type*} (c : V → C) : ℝ := by
  classical
  exact ∑ u : V, ∑ v : V, if c u ≠ c v then G.adjMatrix u v else 0

/-- Average electrical weight of intra-community lines. -/
noncomputable def intraAvgWeight (G : ElectricalGrid V) {C : Type*} (c : V → C) : ℝ :=
  G.intraTotalWeight c / G.intraEdgeCount c

/-- Average electrical weight of boundary (inter-community) lines. -/
noncomputable def interAvgWeight (G : ElectricalGrid V) {C : Type*} (c : V → C) : ℝ :=
  G.interTotalWeight c / G.interEdgeCount c

/-- `intraTotalWeight` and `interTotalWeight` sum to `2 * totalEdgeWeight G.adjMatrix`. -/
theorem intraTotalWeight_add_interTotalWeight (G : ElectricalGrid V) {C : Type*} (c : V → C) :
    G.intraTotalWeight c + G.interTotalWeight c = 2 * totalEdgeWeight G.adjMatrix := by
  classical
  unfold intraTotalWeight interTotalWeight
  rw [two_mul_totalEdgeWeight, totalWeightSum_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : c u = c v <;> simp [h]

/-- **Boundary-weight dominance theorem** (`arXiv:2311.05196`, §III.C & §IV):
whenever boundary lines have strictly smaller average electrical weight than intra-community lines
(`interAvgWeight < intraAvgWeight`) on a partition with both intra- and inter-community lines,
the weighted intra-community fraction `intraEdgeFraction` strictly exceeds the unweighted
intra-community edge-count fraction. -/
theorem intraEdgeCount_frac_lt_intraEdgeFraction (G : ElectricalGrid V) {C : Type*} (c : V → C)
    (hNin : 0 < G.intraEdgeCount c) (hNout : 0 < G.interEdgeCount c)
    (havg : G.interAvgWeight c < G.intraAvgWeight c) :
    G.intraEdgeCount c / (G.intraEdgeCount c + G.interEdgeCount c) <
      intraEdgeFraction G.adjMatrix c := by
  classical
  have hWin_nonneg : 0 ≤ G.intraTotalWeight c := by
    unfold intraTotalWeight
    exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by
      split_ifs
      · exact G.adjMatrix_nonneg u v
      · exact le_rfl
  have hWout_nonneg : 0 ≤ G.interTotalWeight c := by
    unfold interTotalWeight
    exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by
      split_ifs
      · exact G.adjMatrix_nonneg u v
      · exact le_rfl
  have havg_out_nonneg : 0 ≤ G.interAvgWeight c :=
    div_nonneg hWout_nonneg hNout.le
  have havg_in_pos : 0 < G.intraAvgWeight c := lt_of_le_of_lt havg_out_nonneg havg
  have hWin_eq : G.intraTotalWeight c = G.intraAvgWeight c * G.intraEdgeCount c := by
    rw [intraAvgWeight, div_mul_cancel₀ _ hNin.ne']
  have hWout_eq : G.interTotalWeight c = G.interAvgWeight c * G.interEdgeCount c := by
    rw [interAvgWeight, div_mul_cancel₀ _ hNout.ne']
  have hWin_pos : 0 < G.intraTotalWeight c := by
    rw [hWin_eq]; exact mul_pos havg_in_pos hNin
  have h2m_eq : 2 * totalEdgeWeight G.adjMatrix = G.intraTotalWeight c + G.interTotalWeight c :=
    (G.intraTotalWeight_add_interTotalWeight c).symm
  have h2m_pos : 0 < 2 * totalEdgeWeight G.adjMatrix := by linarith
  have hNsum_pos : 0 < G.intraEdgeCount c + G.interEdgeCount c := by linarith
  have hfrac_eq : intraEdgeFraction G.adjMatrix c =
      G.intraTotalWeight c / (2 * totalEdgeWeight G.adjMatrix) := by
    rw [intraEdgeFraction_eq_sum_div]
    unfold intraTotalWeight
    congr 1
  rw [hfrac_eq, div_lt_div_iff₀ hNsum_pos h2m_pos, h2m_eq, hWin_eq, hWout_eq]
  have hdiff : 0 < G.intraEdgeCount c * G.interEdgeCount c *
      (G.intraAvgWeight c - G.interAvgWeight c) := by
    have hsub : 0 < G.intraAvgWeight c - G.interAvgWeight c := sub_pos.mpr havg
    positivity
  linarith

end FiniteGrid

end ElectricalGrid

/-! ### 4. Concrete Non-Degenerate 4-Bus, 2-Microgrid Witness -/

/-- A 4-bus, 2-microgrid electrical network: buses `{0, 1}` and `{2, 3}` are connected by strong
internal lines of impedance `3 + 4i` (weight `1 / 5`), linked by a weak boundary tie line `{1, 2}`
of impedance `12 + 16i` (weight `1 / 20`). -/
def fourBusGrid : ElectricalGrid (Fin 4) where
  graph :=
    { Adj := fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
      symm := ⟨by
        intro u v h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          <;> simp⟩
      loopless := ⟨by
        intro u h
        fin_cases u <;> simp at h⟩ }
  resistance u v := if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 12 else 3
  reactance u v := if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 16 else 4
  resistance_symm u v := by
    by_cases h : (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · have h' : ¬ ((v = 1 ∧ u = 2) ∨ (v = 2 ∧ u = 1)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact h (by simp)
      simp [h, h']
  reactance_symm u v := by
    by_cases h : (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · have h' : ¬ ((v = 1 ∧ u = 2) ∨ (v = 2 ∧ u = 1)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact h (by simp)
      simp [h, h']
  impedance_ne_zero u v _ := by
    left
    split_ifs <;> norm_num

private theorem impedanceWeight_three_four : impedanceWeight 3 4 = 1 / 5 := by
  rw [impedanceWeight_eq_one_div_sqrt]
  have h25 : (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 := by norm_num
  rw [h25, Real.sqrt_sq (by norm_num)]

private theorem impedanceWeight_twelve_sixteen : impedanceWeight 12 16 = 1 / 20 := by
  rw [impedanceWeight_eq_one_div_sqrt]
  have h400 : (12 : ℝ) ^ 2 + 16 ^ 2 = 20 ^ 2 := by norm_num
  rw [h400, Real.sqrt_sq (by norm_num)]

private theorem fourBusGrid_adj_eval :
    fourBusGrid.adjMatrix 0 1 = 1 / 5 ∧
    fourBusGrid.adjMatrix 1 0 = 1 / 5 ∧
    fourBusGrid.adjMatrix 2 3 = 1 / 5 ∧
    fourBusGrid.adjMatrix 3 2 = 1 / 5 ∧
    fourBusGrid.adjMatrix 1 2 = 1 / 20 ∧
    fourBusGrid.adjMatrix 2 1 = 1 / 20 ∧
    fourBusGrid.adjMatrix 0 0 = 0 ∧
    fourBusGrid.adjMatrix 0 2 = 0 ∧
    fourBusGrid.adjMatrix 0 3 = 0 ∧
    fourBusGrid.adjMatrix 1 1 = 0 ∧
    fourBusGrid.adjMatrix 1 3 = 0 ∧
    fourBusGrid.adjMatrix 2 0 = 0 ∧
    fourBusGrid.adjMatrix 2 2 = 0 ∧
    fourBusGrid.adjMatrix 3 0 = 0 ∧
    fourBusGrid.adjMatrix 3 1 = 0 ∧
    fourBusGrid.adjMatrix 3 3 = 0 := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [ElectricalGrid.adjMatrix_apply]; simp [fourBusGrid, impedanceWeight_three_four,
      impedanceWeight_twelve_sixteen])

/-- Non-degenerate 4-bus, 2-microgrid witness:
on `fourBusGrid` with complex impedances `3 + 4i` (intra-microgrid) and `12 + 16i` (boundary tie
line), the surjective 2-microgrid partition `![0, 0, 1, 1]` achieves exact electrical modularity
`7 / 18`, QUBO objective `-7 / 18`, average intra-community weight `1 / 5`, and average boundary
weight `1 / 20 < 1 / 5`. -/
theorem witness_electricalGrid_four_bus :
    let c : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let X := oneHotEncode c
    (∃ u v : Fin 4, fourBusGrid.graph.Adj u v) ∧
      Function.Surjective c ∧
      IsBinaryVector X ∧ SatisfiesOneHot X ∧ SatisfiesNonemptyGroups X ∧
      totalEdgeWeight fourBusGrid.adjMatrix = 9 / 20 ∧
      modularity fourBusGrid.adjMatrix 1 c = 7 / 18 ∧
      modularityQuboObj fourBusGrid.adjMatrix 1 X = -(7 / 18) ∧
      fourBusGrid.intraAvgWeight c = 1 / 5 ∧
      fourBusGrid.interAvgWeight c = 1 / 20 := by
  classical
  intro c X
  obtain ⟨h01, h10, h23, h32, h12, h21, h00, h02, h03, h11, h13, h20, h22, h30, h31, h33⟩ :=
    fourBusGrid_adj_eval
  have hEdge : ∃ u v : Fin 4, fourBusGrid.graph.Adj u v := ⟨0, 1, by simp [fourBusGrid]⟩
  have hsurj : Function.Surjective c := fun k ↦ by
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  have hk0 : weightedDegree fourBusGrid.adjMatrix 0 = 1 / 5 := by
    rw [weightedDegree_eq_sum]
    simp only [Fin.sum_univ_four, Fin.isValue, h00, h01, h02, h03]
    norm_num
  have hk1 : weightedDegree fourBusGrid.adjMatrix 1 = 1 / 4 := by
    rw [weightedDegree_eq_sum]
    simp only [Fin.sum_univ_four, Fin.isValue, h10, h11, h12, h13]
    norm_num
  have hk2 : weightedDegree fourBusGrid.adjMatrix 2 = 1 / 4 := by
    rw [weightedDegree_eq_sum]
    simp only [Fin.sum_univ_four, Fin.isValue, h20, h21, h22, h23]
    norm_num
  have hk3 : weightedDegree fourBusGrid.adjMatrix 3 = 1 / 5 := by
    rw [weightedDegree_eq_sum]
    simp only [Fin.sum_univ_four, Fin.isValue, h30, h31, h32, h33]
    norm_num
  have hm : totalEdgeWeight fourBusGrid.adjMatrix = 9 / 20 := by
    have h2m : 2 * totalEdgeWeight fourBusGrid.adjMatrix = 9 / 10 := by
      rw [← sum_weightedDegree]
      simp only [Fin.sum_univ_four, Fin.isValue, hk0, hk1, hk2, hk3]
      norm_num
    linarith
  have hmod : modularity fourBusGrid.adjMatrix 1 c = 7 / 18 := by
    rw [modularity_eq_sum_communities, Fin.sum_univ_two, hm]
    have hin0 : communityInternalWeight fourBusGrid.adjMatrix c 0 = 2 / 5 := by
      rw [communityInternalWeight_eq_sum]
      simp only [Fin.sum_univ_four, Fin.isValue, c, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, h00, h01, h10,
        h11]
      norm_num
    have hin1 : communityInternalWeight fourBusGrid.adjMatrix c 1 = 2 / 5 := by
      rw [communityInternalWeight_eq_sum]
      simp only [Fin.sum_univ_four, Fin.isValue, c, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, h22, h23, h32,
        h33]
      norm_num
    have hd0 : communityDegreeSum fourBusGrid.adjMatrix c 0 = 9 / 20 := by
      rw [communityDegreeSum_eq_sum]
      simp only [Fin.sum_univ_four, Fin.isValue, c, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceEq, ↓reduceIte, hk0, hk1]
      norm_num
    have hd1 : communityDegreeSum fourBusGrid.adjMatrix c 1 = 9 / 20 := by
      rw [communityDegreeSum_eq_sum]
      simp only [Fin.sum_univ_four, Fin.isValue, c, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceEq, ↓reduceIte, hk2, hk3]
      norm_num
    rw [hin0, hin1, hd0, hd1]
    norm_num
  have hobj : modularityQuboObj fourBusGrid.adjMatrix 1 X = -(7 / 18) := by
    rw [ElectricalGrid.modularityQuboObj_oneHotEncode, hmod]
  have hintraW : fourBusGrid.intraTotalWeight c = 4 / 5 := by
    unfold ElectricalGrid.intraTotalWeight
    simp only [Fin.sum_univ_four, Fin.isValue, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte, h00, h01, h10, h11, h22, h23, h32, h33]
    norm_num
  have hinterW : fourBusGrid.interTotalWeight c = 1 / 10 := by
    unfold ElectricalGrid.interTotalWeight
    simp only [Fin.sum_univ_four, Fin.isValue, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      h02, h03, h12, h13, h20, h21, h30, h31]
    norm_num
  have hintraN : fourBusGrid.intraEdgeCount c = 4 := by
    unfold ElectricalGrid.intraEdgeCount
    simp only [Fin.sum_univ_four, Fin.isValue, fourBusGrid, c, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq]
    norm_num
  have hinterN : fourBusGrid.interEdgeCount c = 2 := by
    unfold ElectricalGrid.interEdgeCount
    simp only [Fin.sum_univ_four, Fin.isValue, fourBusGrid, c, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, ne_eq]
    norm_num
  have havgIn : fourBusGrid.intraAvgWeight c = 1 / 5 := by
    rw [ElectricalGrid.intraAvgWeight, hintraW, hintraN]
    norm_num
  have havgOut : fourBusGrid.interAvgWeight c = 1 / 20 := by
    rw [ElectricalGrid.interAvgWeight, hinterW, hinterN]
    norm_num
  exact ⟨hEdge, hsurj, isBinaryVector_oneHotEncode c, satisfiesOneHot_oneHotEncode c,
    (satisfiesNonemptyGroups_oneHotEncode_iff c).mpr hsurj, hm, hmod, hobj, havgIn, havgOut⟩

end Papers.arxiv_2311_05196
