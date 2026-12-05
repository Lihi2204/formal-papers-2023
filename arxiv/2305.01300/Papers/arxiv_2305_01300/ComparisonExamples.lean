module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Adriani, Alberto G. Setti, "The
   L^1-Liouville property on graphs", arXiv:2305.01300, https://arxiv.org/abs/2305.01300, DOI:
   https://doi.org/10.1007/s00041-023-10025-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01300.ComparisonTheorems

import Mathlib.Analysis.PSeries

/-!
# Example 4.4: Half-Line Application of the Curvature Comparison Theorem

This module formalizes Example 4.4 of Andrea Adriani and Alberto G. Setti,
*The $L^1$-Liouville property on graphs* (`arXiv:2305.01300v1`), constructing the half-line model
graph $\tilde{G} = (\mathbb{N}_0, \tilde{b}, \tilde{m})$ and compared graph
$G = (\mathbb{N}_0, b, m)$, verifying stronger curvature growth from radius $R = 1$, the measure
comparison $m(r) \le \tilde{m}(r)$ ($C = 1$), stochastic incompleteness of $\tilde{G}$, and
concluding via Theorem 4.2 that $G$ is not $L^1$-Liouville. All results are proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2305_01300.example44ModelMeasure`,
  `Papers.arxiv_2305_01300.example44ModelWeight`,
  `Papers.arxiv_2305_01300.example44GraphMeasure`,
  `Papers.arxiv_2305_01300.example44GraphWeight`
- `Papers.arxiv_2305_01300.isGraphWeight_example44Model`,
  `Papers.arxiv_2305_01300.isLocallyFiniteWeight_example44Model`,
  `Papers.arxiv_2305_01300.connected_example44Model`,
  `Papers.arxiv_2305_01300.isModelGraph_example44Model`
- `Papers.arxiv_2305_01300.isGraphWeight_example44Graph`,
  `Papers.arxiv_2305_01300.isLocallyFiniteWeight_example44Graph`,
  `Papers.arxiv_2305_01300.connected_example44Graph`,
  `Papers.arxiv_2305_01300.isModelGraph_example44Graph`
- `Papers.arxiv_2305_01300.outerCurvature_example44Model_succ`,
  `Papers.arxiv_2305_01300.innerCurvature_example44Model_succ`,
  `Papers.arxiv_2305_01300.outerCurvature_example44Graph`,
  `Papers.arxiv_2305_01300.innerCurvature_example44Graph_succ`
- `Papers.arxiv_2305_01300.hasStrongerCurvatureFrom_example44`,
  `Papers.arxiv_2305_01300.example44GraphMeasure_le_modelMeasure`,
  `Papers.arxiv_2305_01300.summable_example44Model_ballMeasure_div_flux`
- `Papers.arxiv_2305_01300.not_isL1Liouville_example44Model`,
  `Papers.arxiv_2305_01300.not_isL1Liouville_example44Graph`

## Source correspondence

Corresponds to Example 4.4 of A. Adriani and A. G. Setti,
*The $L^1$-Liouville property on graphs*, arXiv:2305.01300v1.
-/

public section

open WeightedGraph

namespace Papers.arxiv_2305_01300

section Example44

/-- Vertex measure $\tilde{m}(0) = 1$, $\tilde{m}(r) = e^{-r} + 2$ ($r \ge 1$) of the comparison
half-line model in Example 4.4. -/
noncomputable def example44ModelMeasure : ℕ → ℝ
  | 0 => 1
  | r + 1 => Real.exp (-((r + 1 : ℕ) : ℝ)) + 2

@[simp, grind =]
lemma example44ModelMeasure_zero : example44ModelMeasure 0 = 1 := by rfl

@[simp, grind =]
lemma example44ModelMeasure_succ (r : ℕ) :
    example44ModelMeasure (r + 1) = Real.exp (-((r + 1 : ℕ) : ℝ)) + 2 := by rfl

lemma example44ModelMeasure_pos (r : ℕ) : 0 < example44ModelMeasure r := by
  cases r with
  | zero => rw [example44ModelMeasure_zero]; norm_num
  | succ r => rw [example44ModelMeasure_succ]; positivity

/-- Edge weight $\tilde{b}(r, r + 1) = (r + 1)^3$ of the comparison half-line model. -/
def example44ModelWeight (i j : ℕ) : ℝ :=
  if i + 1 = j then ((i + 1 : ℕ) : ℝ) ^ 3
  else if j + 1 = i then ((j + 1 : ℕ) : ℝ) ^ 3 else 0

lemma example44ModelWeight_def (i j : ℕ) :
    example44ModelWeight i j =
      if i + 1 = j then ((i + 1 : ℕ) : ℝ) ^ 3
      else if j + 1 = i then ((j + 1 : ℕ) : ℝ) ^ 3 else 0 := by rfl

/-- Vertex measure $m(r) = 2 e^r / (e^r + 1)$ of the compared half-line graph. -/
noncomputable def example44GraphMeasure (r : ℕ) : ℝ :=
  2 * Real.exp (r : ℝ) / (Real.exp (r : ℝ) + 1)

lemma example44GraphMeasure_def (r : ℕ) :
    example44GraphMeasure r = 2 * Real.exp (r : ℝ) / (Real.exp (r : ℝ) + 1) := by rfl

lemma example44GraphMeasure_pos (r : ℕ) : 0 < example44GraphMeasure r := by
  rw [example44GraphMeasure_def]; positivity

/-- Edge weight $b(r, r + 1) = \frac{2 e^{r+1}}{e^{r+1} + 1} \cdot \frac{(r + 1)^3}{e^{-(r+1)} + 2}$
of the compared half-line graph. -/
noncomputable def example44GraphWeight (i j : ℕ) : ℝ :=
  if i + 1 = j then
    example44GraphMeasure (i + 1) * (((i + 1 : ℕ) : ℝ) ^ 3 / example44ModelMeasure (i + 1))
  else if j + 1 = i then
    example44GraphMeasure (j + 1) * (((j + 1 : ℕ) : ℝ) ^ 3 / example44ModelMeasure (j + 1))
  else 0

lemma example44GraphWeight_def (i j : ℕ) :
    example44GraphWeight i j =
      if i + 1 = j then
        example44GraphMeasure (i + 1) * (((i + 1 : ℕ) : ℝ) ^ 3 / example44ModelMeasure (i + 1))
      else if j + 1 = i then
        example44GraphMeasure (j + 1) * (((j + 1 : ℕ) : ℝ) ^ 3 / example44ModelMeasure (j + 1))
      else 0 := by rfl

private lemma isGraphWeight_and_locallyFinite_natRay {w : ℕ → ℝ} (hw : ∀ r, 0 < w r) :
    let b : ℕ → ℕ → ℝ := fun i j ↦ if i + 1 = j then w i else if j + 1 = i then w j else 0
    IsGraphWeight b ∧ IsLocallyFiniteWeight b ∧
      ∀ hb : IsGraphWeight b, supportGraph b hb = SimpleGraph.natRayGraph := by
  intro b
  have hfin : IsLocallyFiniteWeight b := fun i ↦
    (({i - 1, i + 1} : Finset ℕ).finite_toSet).subset fun j hj ↦ by
      rw [Set.mem_ofPred_eq] at hj
      have hcond : i + 1 = j ∨ j + 1 = i := by
        by_contra hnot; push Not at hnot; exact hj (by dsimp only [b]; simp [hnot.1, hnot.2])
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]; omega
  have hb : IsGraphWeight b := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ by dsimp only [b]; simp,
      fun i ↦ summable_of_ne_finset_zero (s := (hfin i).toFinset) fun j hj ↦ by
        by_contra hne; exact hj ((hfin i).mem_toFinset.mpr hne)⟩
    · dsimp only [b]; split_ifs <;> [exact (hw i).le; exact (hw j).le; exact le_rfl]
    · dsimp only [b]
      by_cases h1 : i + 1 = j
      · have h2 : ¬ (j + 1 = i) := by omega
        simp [h1, h2]
      · by_cases h2 : j + 1 = i <;> simp [h1, h2]
  refine ⟨hb, hfin, fun hb' ↦ ?_⟩
  ext i j; rw [supportGraph_adj, SimpleGraph.natRayGraph_adj]; dsimp only [b]
  by_cases h1 : i + 1 = j
  · simp [h1, hw i]
  · by_cases h2 : j + 1 = i <;> simp [h1, h2, hw]

private lemma natRayGraph_dist_zero (r : ℕ) : SimpleGraph.natRayGraph.dist 0 r = r := by
  have hle : SimpleGraph.natRayGraph.dist 0 r ≤ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hadj : SimpleGraph.natRayGraph.Adj r (r + 1) := Or.inl rfl
      have htri := SimpleGraph.natRayGraph_connected.dist_triangle (u := 0) (v := r) (w := r + 1)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri; omega
  have hge : r ≤ SimpleGraph.natRayGraph.dist 0 r := by
    obtain ⟨p, hp⟩ := SimpleGraph.natRayGraph_connected.exists_walk_length_eq_dist 0 r
    rw [← hp]
    have hwalk : ∀ {a b : ℕ} (q : SimpleGraph.natRayGraph.Walk a b), b ≤ a + q.length := by
      intro a b q
      induction q with
      | nil => simp
      | @cons x y z hxy q ih =>
        rw [SimpleGraph.natRayGraph_adj] at hxy; simp only [SimpleGraph.Walk.length_cons]; omega
    simpa using hwalk p
  exact le_antisymm hle hge

private lemma natRay_graphSphere {b : ℕ → ℕ → ℝ} (hb : IsGraphWeight b)
    (hsupp : supportGraph b hb = SimpleGraph.natRayGraph) (r : ℕ) :
    graphSphere b hb 0 r = {r} := by
  ext n; rw [mem_graphSphere_iff, hsupp, natRayGraph_dist_zero, Set.mem_singleton_iff]

private lemma natRay_sphereMeasure {b : ℕ → ℕ → ℝ} (hb : IsGraphWeight b)
    (hsupp : supportGraph b hb = SimpleGraph.natRayGraph) (m : ℕ → ℝ) (r : ℕ) :
    sphereMeasure b hb m 0 r = m r := by
  have hSr : (graphSphere b hb 0 r).Finite := by
    rw [natRay_graphSphere hb hsupp]; exact Set.finite_singleton r
  rw [sphereMeasure_eq_sum hb m 0 r hSr]
  have hto : hSr.toFinset = {r} := by
    ext n
    rw [hSr.mem_toFinset, natRay_graphSphere hb hsupp, Set.mem_singleton_iff, Finset.mem_singleton]
  rw [hto, Finset.sum_singleton]

private lemma natRay_outerCurvature {b : ℕ → ℕ → ℝ} (hb : IsGraphWeight b)
    (hsupp : supportGraph b hb = SimpleGraph.natRayGraph) (m : ℕ → ℝ) (r : ℕ) :
    outerCurvature b hb m 0 r = b r (r + 1) / m r := by
  rw [outerCurvature_def, hsupp, natRayGraph_dist_zero]
  congr 1; rw [tsum_eq_single (r + 1)]
  · simp [natRayGraph_dist_zero]
  · intro n hn; simp [natRayGraph_dist_zero, hn]

private lemma natRay_innerCurvature_succ {b : ℕ → ℕ → ℝ} (hb : IsGraphWeight b)
    (hsupp : supportGraph b hb = SimpleGraph.natRayGraph) (m : ℕ → ℝ) (r : ℕ) :
    innerCurvature b hb m 0 (r + 1) = b (r + 1) r / m (r + 1) := by
  rw [innerCurvature_def, hsupp, natRayGraph_dist_zero]
  congr 1; rw [tsum_eq_single r]
  · simp [natRayGraph_dist_zero]
  · intro n hn; simp [natRayGraph_dist_zero, hn]

private lemma natRay_sphereBoundaryFlux {b : ℕ → ℕ → ℝ} (hb : IsGraphWeight b)
    (hsupp : supportGraph b hb = SimpleGraph.natRayGraph) (r : ℕ) :
    sphereBoundaryFlux b hb 0 r = b r (r + 1) := by
  classical
  have hSr : (graphSphere b hb 0 r).Finite := by
    rw [natRay_graphSphere hb hsupp]; exact Set.finite_singleton r
  have hSr1 : (graphSphere b hb 0 (r + 1)).Finite := by
    rw [natRay_graphSphere hb hsupp]; exact Set.finite_singleton (r + 1)
  rw [sphereBoundaryFlux_eq_sum hb 0 r hSr hSr1]
  have h1 : hSr.toFinset = {r} := by
    ext n; rw [hSr.mem_toFinset, natRay_graphSphere hb hsupp, Set.mem_singleton_iff,
      Finset.mem_singleton]
  have h2 : hSr1.toFinset = {r + 1} := by
    ext n; rw [hSr1.mem_toFinset, natRay_graphSphere hb hsupp, Set.mem_singleton_iff,
      Finset.mem_singleton]
  rw [h1, h2, Finset.sum_singleton, Finset.sum_singleton]

private lemma natRay_isModelGraph {b : ℕ → ℕ → ℝ} (hb : IsGraphWeight b)
    (hsupp : supportGraph b hb = SimpleGraph.natRayGraph) (m : ℕ → ℝ) :
    IsModelGraph b hb m 0 := by
  rw [isModelGraph_iff]
  intro r x hx x' hx'
  rw [natRay_graphSphere hb hsupp, Set.mem_singleton_iff] at hx hx'
  subst hx; subst hx'; exact ⟨rfl, rfl⟩

private lemma example44Model_props :
    IsGraphWeight example44ModelWeight ∧ IsLocallyFiniteWeight example44ModelWeight ∧
      ∀ hb : IsGraphWeight example44ModelWeight,
        supportGraph example44ModelWeight hb = SimpleGraph.natRayGraph :=
  isGraphWeight_and_locallyFinite_natRay (w := fun r ↦ ((r + 1 : ℕ) : ℝ) ^ 3) fun _ ↦ by positivity

/-- `example44ModelWeight` is a graph weight. -/
theorem isGraphWeight_example44Model : IsGraphWeight example44ModelWeight :=
  example44Model_props.1

/-- `example44ModelWeight` is locally finite. -/
theorem isLocallyFiniteWeight_example44Model : IsLocallyFiniteWeight example44ModelWeight :=
  example44Model_props.2.1

/-- The support graph of `example44ModelWeight` is `SimpleGraph.natRayGraph`. -/
theorem supportGraph_example44Model :
    supportGraph example44ModelWeight isGraphWeight_example44Model = SimpleGraph.natRayGraph :=
  example44Model_props.2.2 isGraphWeight_example44Model

/-- The support graph of `example44ModelWeight` is connected. -/
theorem connected_example44Model :
    (supportGraph example44ModelWeight isGraphWeight_example44Model).Connected := by
  rw [supportGraph_example44Model]; exact SimpleGraph.natRayGraph_connected

/-- The comparison half-line graph is a model graph with root $0$. -/
theorem isModelGraph_example44Model :
    IsModelGraph example44ModelWeight isGraphWeight_example44Model example44ModelMeasure 0 :=
  natRay_isModelGraph isGraphWeight_example44Model supportGraph_example44Model _

private lemma example44Graph_props :
    IsGraphWeight example44GraphWeight ∧ IsLocallyFiniteWeight example44GraphWeight ∧
      ∀ hb : IsGraphWeight example44GraphWeight,
        supportGraph example44GraphWeight hb = SimpleGraph.natRayGraph :=
  isGraphWeight_and_locallyFinite_natRay
    (w := fun r ↦ example44GraphMeasure (r + 1) *
      (((r + 1 : ℕ) : ℝ) ^ 3 / example44ModelMeasure (r + 1)))
    fun r ↦ mul_pos (example44GraphMeasure_pos _)
      (div_pos (by positivity) (example44ModelMeasure_pos _))

/-- `example44GraphWeight` is a graph weight. -/
theorem isGraphWeight_example44Graph : IsGraphWeight example44GraphWeight :=
  example44Graph_props.1

/-- `example44GraphWeight` is locally finite. -/
theorem isLocallyFiniteWeight_example44Graph : IsLocallyFiniteWeight example44GraphWeight :=
  example44Graph_props.2.1

/-- The support graph of `example44GraphWeight` is `SimpleGraph.natRayGraph`. -/
theorem supportGraph_example44Graph :
    supportGraph example44GraphWeight isGraphWeight_example44Graph = SimpleGraph.natRayGraph :=
  example44Graph_props.2.2 isGraphWeight_example44Graph

/-- The support graph of `example44GraphWeight` is connected. -/
theorem connected_example44Graph :
    (supportGraph example44GraphWeight isGraphWeight_example44Graph).Connected := by
  rw [supportGraph_example44Graph]; exact SimpleGraph.natRayGraph_connected

/-- The compared half-line graph is a model graph with root $0$. -/
theorem isModelGraph_example44Graph :
    IsModelGraph example44GraphWeight isGraphWeight_example44Graph example44GraphMeasure 0 :=
  natRay_isModelGraph isGraphWeight_example44Graph supportGraph_example44Graph _

/-- Exact outer curvature of the comparison model for $r \ge 1$. -/
theorem outerCurvature_example44Model_succ (r : ℕ) :
    outerCurvature example44ModelWeight isGraphWeight_example44Model example44ModelMeasure 0
        (r + 1) =
      (((r + 1 + 1 : ℕ) : ℝ) ^ 3) / (Real.exp (-((r + 1 : ℕ) : ℝ)) + 2) := by
  rw [natRay_outerCurvature isGraphWeight_example44Model supportGraph_example44Model,
    example44ModelWeight_def, example44ModelMeasure_succ]; simp

/-- Exact inner curvature of the comparison model for $r \ge 1$. -/
theorem innerCurvature_example44Model_succ (r : ℕ) :
    innerCurvature example44ModelWeight isGraphWeight_example44Model example44ModelMeasure 0
        (r + 1) =
      (((r + 1 : ℕ) : ℝ) ^ 3) / (Real.exp (-((r + 1 : ℕ) : ℝ)) + 2) := by
  rw [natRay_innerCurvature_succ isGraphWeight_example44Model supportGraph_example44Model,
    example44ModelWeight_def, example44ModelMeasure_succ]
  simp [show r + 1 + 1 ≠ r by omega]

/-- Exact outer curvature of the compared half-line graph for all $r \ge 0$. -/
theorem outerCurvature_example44Graph (r : ℕ) :
    outerCurvature example44GraphWeight isGraphWeight_example44Graph example44GraphMeasure 0 r =
      ((((r + 1 : ℕ) : ℝ) ^ 3) / (Real.exp (-((r + 1 : ℕ) : ℝ)) + 2)) *
        (Real.exp 1 * (Real.exp (r : ℝ) + 1) / (Real.exp ((r + 1 : ℕ) : ℝ) + 1)) := by
  rw [natRay_outerCurvature isGraphWeight_example44Graph supportGraph_example44Graph,
    example44GraphWeight_def]; simp only [↓reduceIte]
  rw [example44GraphMeasure_def, example44GraphMeasure_def, example44ModelMeasure_succ]
  have hexp : Real.exp ((r + 1 : ℕ) : ℝ) = Real.exp 1 * Real.exp (r : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, add_comm, Real.exp_add]
  have : (0 : ℝ) < Real.exp (r : ℝ) := Real.exp_pos _
  have : (0 : ℝ) < Real.exp (r : ℝ) + 1 := by positivity
  have : (0 : ℝ) < Real.exp ((r + 1 : ℕ) : ℝ) + 1 := by positivity
  have : (0 : ℝ) < Real.exp (-((r + 1 : ℕ) : ℝ)) + 2 := by positivity
  rw [hexp]; field_simp

/-- Exact inner curvature of the compared half-line graph for $r \ge 1$. -/
theorem innerCurvature_example44Graph_succ (r : ℕ) :
    innerCurvature example44GraphWeight isGraphWeight_example44Graph example44GraphMeasure 0
        (r + 1) =
      (((r + 1 : ℕ) : ℝ) ^ 3) / (Real.exp (-((r + 1 : ℕ) : ℝ)) + 2) := by
  rw [natRay_innerCurvature_succ isGraphWeight_example44Graph supportGraph_example44Graph,
    example44GraphWeight_def]
  simp only [show r + 1 + 1 ≠ r by omega, ↓reduceIte]
  rw [mul_div_cancel_left₀ _ (example44GraphMeasure_pos _).ne', example44ModelMeasure_succ]

/-- The compared half-line graph has stronger curvature growth than the comparison model from
radius $R = 1$. -/
theorem hasStrongerCurvatureFrom_example44 :
    HasStrongerCurvatureFrom example44GraphWeight isGraphWeight_example44Graph example44GraphMeasure
      0 example44ModelWeight isGraphWeight_example44Model example44ModelMeasure 0 1 := by
  rw [hasStrongerCurvatureFrom_iff]
  intro r hr x hx
  rw [natRay_graphSphere isGraphWeight_example44Graph supportGraph_example44Graph,
    Set.mem_singleton_iff] at hx
  subst hx
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0) with ⟨k, rfl⟩
  have hk_mem : k + 1 ∈ graphSphere example44ModelWeight
      isGraphWeight_example44Model 0 (k + 1) := by
    rw [natRay_graphSphere isGraphWeight_example44Model supportGraph_example44Model]; rfl
  rw [← outerCurvature_eq_modelOuterCurvature isGraphWeight_example44Model
      isLocallyFiniteWeight_example44Model connected_example44Model example44ModelMeasure_pos
      isModelGraph_example44Model hk_mem,
    ← innerCurvature_eq_modelInnerCurvature isGraphWeight_example44Model
      isLocallyFiniteWeight_example44Model connected_example44Model example44ModelMeasure_pos
      isModelGraph_example44Model hk_mem,
    outerCurvature_example44Model_succ, innerCurvature_example44Model_succ,
    outerCurvature_example44Graph, innerCurvature_example44Graph_succ]
  refine ⟨?_, le_rfl⟩
  have hdec : Real.exp (-((k + 1 + 1 : ℕ) : ℝ)) + 2 ≤ Real.exp (-((k + 1 : ℕ) : ℝ)) + 2 := by
    linarith [Real.exp_le_exp.mpr (show -((k + 1 + 1 : ℕ) : ℝ) ≤ -((k + 1 : ℕ) : ℝ) by
      push_cast; linarith)]
  have hfrac1 : (((k + 1 + 1 : ℕ) : ℝ) ^ 3) / (Real.exp (-((k + 1 : ℕ) : ℝ)) + 2) ≤
      (((k + 1 + 1 : ℕ) : ℝ) ^ 3) / (Real.exp (-((k + 1 + 1 : ℕ) : ℝ)) + 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hdec
  have hexp_ge : 1 ≤ Real.exp 1 * (Real.exp ((k + 1 : ℕ) : ℝ) + 1) /
      (Real.exp ((k + 1 + 1 : ℕ) : ℝ) + 1) := by
    rw [one_le_div (by positivity)]
    have hsplit : Real.exp ((k + 1 + 1 : ℕ) : ℝ) = Real.exp 1 * Real.exp ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, add_comm, Real.exp_add]
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by simp
    rw [hsplit]; nlinarith
  calc (((k + 1 + 1 : ℕ) : ℝ) ^ 3) / (Real.exp (-((k + 1 : ℕ) : ℝ)) + 2)
      ≤ ((((k + 1 + 1 : ℕ) : ℝ) ^ 3) / (Real.exp (-((k + 1 + 1 : ℕ) : ℝ)) + 2)) * 1 := by
        simpa using hfrac1
    _ ≤ ((((k + 1 + 1 : ℕ) : ℝ) ^ 3) / (Real.exp (-((k + 1 + 1 : ℕ) : ℝ)) + 2)) *
          (Real.exp 1 * (Real.exp ((k + 1 : ℕ) : ℝ) + 1) /
            (Real.exp ((k + 1 + 1 : ℕ) : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hexp_ge (by positivity)

/-- Pointwise measure comparison $m(r) \le \tilde{m}(r)$ for all $r \ge 1$. -/
theorem example44GraphMeasure_le_modelMeasure {r : ℕ} (hr : 1 ≤ r) :
    example44GraphMeasure r ≤ example44ModelMeasure r := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
  rw [example44GraphMeasure_def, example44ModelMeasure_succ]
  have h1 : 2 * Real.exp ((k + 1 : ℕ) : ℝ) / (Real.exp ((k + 1 : ℕ) : ℝ) + 1) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith [Real.exp_pos ((k + 1 : ℕ) : ℝ)]
  linarith [Real.exp_pos (-((k + 1 : ℕ) : ℝ))]

/-- The comparison model graph is stochastically incomplete:
$\sum_{r=0}^\infty \tilde{m}(B_r) / \partial \tilde{B}(r) < \infty$. -/
theorem summable_example44Model_ballMeasure_div_flux :
    Summable (fun r : ℕ ↦
      ballMeasure example44ModelWeight isGraphWeight_example44Model example44ModelMeasure 0 r /
        sphereBoundaryFlux example44ModelWeight isGraphWeight_example44Model 0 r) := by
  have hdom : Summable (fun r : ℕ ↦ 3 * ((r + 1 : ℝ) ^ 2)⁻¹) :=
    (((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).congr
      fun r ↦ by simp [Nat.succ_eq_add_one]).mul_left 3
  refine Summable.of_nonneg_of_le (fun r ↦ div_nonneg
    (ballMeasure_pos isGraphWeight_example44Model isLocallyFiniteWeight_example44Model
      connected_example44Model example44ModelMeasure_pos 0 r).le
    (sphereBoundaryFlux_pos isGraphWeight_example44Model isLocallyFiniteWeight_example44Model
      connected_example44Model 0 r).le) (fun r ↦ ?_) hdom
  have hm_le : ∀ j : ℕ, example44ModelMeasure j ≤ 3 := fun j ↦ by
    cases j with
    | zero => rw [example44ModelMeasure_zero]; norm_num
    | succ j =>
      rw [example44ModelMeasure_succ]
      have hexp : Real.exp (-((j + 1 : ℕ) : ℝ)) ≤ 1 := by
        have hle : -((j + 1 : ℕ) : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (j + 1)]
        simpa using Real.exp_le_exp.mpr hle
      linarith
  have hB : ballMeasure example44ModelWeight isGraphWeight_example44Model
      example44ModelMeasure 0 r ≤ 3 * (r + 1 : ℝ) := by
    rw [ballMeasure_eq_sum_sphereMeasure isGraphWeight_example44Model
      isLocallyFiniteWeight_example44Model connected_example44Model]
    calc ∑ j ∈ Finset.range (r + 1),
            sphereMeasure example44ModelWeight isGraphWeight_example44Model
              example44ModelMeasure 0 j
        = ∑ j ∈ Finset.range (r + 1), example44ModelMeasure j := Finset.sum_congr rfl fun j _ ↦
            natRay_sphereMeasure isGraphWeight_example44Model supportGraph_example44Model _ j
      _ ≤ ∑ _j ∈ Finset.range (r + 1), (3 : ℝ) := Finset.sum_le_sum fun j _ ↦ hm_le j
      _ = 3 * (r + 1 : ℝ) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
              Nat.cast_one]; ring
  have hflux : sphereBoundaryFlux example44ModelWeight isGraphWeight_example44Model 0 r =
      (r + 1 : ℝ) ^ 3 := by
    rw [natRay_sphereBoundaryFlux isGraphWeight_example44Model supportGraph_example44Model,
      example44ModelWeight_def]; simp
  rw [hflux, div_le_iff₀ (by positivity : (0 : ℝ) < (r + 1 : ℝ) ^ 3)]
  calc ballMeasure example44ModelWeight isGraphWeight_example44Model example44ModelMeasure 0 r
      ≤ 3 * (r + 1 : ℝ) := hB
    _ = 3 * ((r + 1 : ℝ) ^ 2)⁻¹ * (r + 1 : ℝ) ^ 3 := by field_simp

/-- The comparison model graph $\tilde{G}$ in Example 4.4 is not $L^1$-Liouville. -/
theorem not_isL1Liouville_example44Model :
    ¬ IsL1Liouville example44ModelWeight example44ModelMeasure := by
  rw [isL1Liouville_iff_isStochasticallyComplete_of_isModelGraph isGraphWeight_example44Model
      isLocallyFiniteWeight_example44Model connected_example44Model example44ModelMeasure_pos
      isModelGraph_example44Model,
    isStochasticallyComplete_iff_not_summable_ballMeasure_div_flux isGraphWeight_example44Model
      isLocallyFiniteWeight_example44Model connected_example44Model example44ModelMeasure_pos
      isModelGraph_example44Model,
    not_not]
  exact summable_example44Model_ballMeasure_div_flux

/-- **Example 4.4**: Applying Theorem 4.2 with $C = 1$, the compared half-line graph $G$ is not
$L^1$-Liouville. -/
theorem not_isL1Liouville_example44Graph :
    ¬ IsL1Liouville example44GraphWeight example44GraphMeasure := by
  refine not_isL1Liouville_of_hasStrongerCurvatureFrom_of_sphereMeasure_le
    isGraphWeight_example44Graph isLocallyFiniteWeight_example44Graph connected_example44Graph
    example44GraphMeasure_pos isGraphWeight_example44Model isLocallyFiniteWeight_example44Model
    connected_example44Model example44ModelMeasure_pos isModelGraph_example44Model
    hasStrongerCurvatureFrom_example44 ?_ not_isL1Liouville_example44Model
  refine ⟨1, zero_lt_one, 1, fun r hr ↦ ?_⟩
  rw [one_mul,
    natRay_sphereMeasure isGraphWeight_example44Graph supportGraph_example44Graph _ r,
    natRay_sphereMeasure isGraphWeight_example44Model supportGraph_example44Model _ r]
  exact example44GraphMeasure_le_modelMeasure hr

end Example44

end Papers.arxiv_2305_01300
