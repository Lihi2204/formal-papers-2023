module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Ottolini, Stefan Steinerberger,
   "Concentration of hitting times in Erdős‐Rényi graphs", arXiv:2304.04289 (v2),
   https://arxiv.org/abs/2304.04289v2, DOI: https://doi.org/10.1002/jgt.23119. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.ElectricalNetwork.CommuteTime

import PaperLib.Probability.CoveringHittingTimes.TailBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Probability.Kernel.Matrix.Basic

/-!
# Random-Walk Hitting Times, Stationary Identities, and Three-Step Expansions

This module develops the exact deterministic random-walk identities on finite simple graphs
underlying the hitting-time concentration analysis of Ottolini and Steinerberger
(`arXiv:2304.04289v2`).

1. **Real-valued hitting times, commute times, and effective resistance**:
   `srwHittingTime`, `measureHittingTime`, `graphCommuteTime`,
   and `walkEffectiveResistance`, bridged directly to
   `ProbabilityTheory.Kernel.meanHittingTime`, `ProbabilityTheory.Kernel.commuteTime`, and
   `ProbabilityTheory.effectiveResistance` on connected finite simple graphs.
2. **Transition matrix, `k`-step distributions, stationary distribution, and uniform neighbor law**:
   `srwTransitionMatrix`, `walkDist`, `srwStationaryDist`, and
   `neighborUniformDist`, together with positivity, unit total mass, stationarity
   `π P = π`, explicit `1`-step and `2`-step formulas, and the bridge to powers of
   `SimpleGraph.randomWalkKernel`.
3. **First-step harmonic equation, neighbor-average identity, and exact 3-step expansions**:
   - First-step harmonic equation (`srwHittingTime_eq_one_add_sum` and
     `srwHittingTime_eq_one_add_sum_mul`).
   - Exact neighbor-average hitting-time identity
     `H_{ν_v, v} = 2 |E| / deg(v) - 1` (`measureHittingTime_neighborUniformDist`).
   - Exact `2`-step and `3`-step expansions for non-adjacent vertices `w ∉ {v} ∪ A`
     (`srwHittingTime_eq_two_add_measureHittingTime_walkDist`,
     `srwHittingTime_eq_three_add_of_not_adj`) and for adjacent vertices `w ∈ A`
     (`srwHittingTime_eq_three_add_of_adj`).
4. **Concrete finite-graph benchmark checks**:
   explicit evaluations on `⊤ : SimpleGraph (Fin 3)` verifying `srwHittingTime`,
   `measureHittingTime_neighborUniformDist`, and the `3`-step identity.

## Main declarations

* `srwHittingTime`, `srwHittingTime_def`, `srwHittingTime_self`, `srwHittingTime_nonneg`.
* `measureHittingTime`, `measureHittingTime_def`, `measureHittingTime_single`,
  `measureHittingTime_add`, `measureHittingTime_smul`, `measureHittingTime_sub`.
* `graphCommuteTime`, `graphCommuteTime_def`, `graphCommuteTime_symm`, `graphCommuteTime_self`,
  `graphCommuteTime_eq_toReal_commuteTime`,
  `graphCommuteTime_eq_two_mul_edges_mul_effectiveResistance`,
  `walkEffectiveResistance`, `walkEffectiveResistance_def`,
  `walkEffectiveResistance_eq_effectiveResistance`.
* `srwTransitionMatrix`, `srwTransitionMatrix_def`, `srwTransitionMatrix_apply`,
  `srwTransitionMatrix_of_adj`, `srwTransitionMatrix_of_not_adj`, `srwTransitionMatrix_self`,
  `srwTransitionMatrix_nonneg`, `sum_srwTransitionMatrix`.
* `walkDist`, `walkDist_def`, `walkDist_zero`, `walkDist_succ`, `walkDist_nonneg`, `sum_walkDist`,
  `walkDist_one`, `walkDist_two`, `randomWalkKernel_pow_real_singleton_eq_walkDist`.
* `srwStationaryDist`, `srwStationaryDist_def`, `srwStationaryDist_nonneg`,
  `sum_srwStationaryDist`, `srwStationaryDist_vecMul_srwTransitionMatrix`.
* `neighborUniformDist`, `neighborUniformDist_def`, `neighborUniformDist_eq_walkDist_one`,
  `srwHittingTime_eq_one_add_sum`, `srwHittingTime_eq_one_add_sum_mul`,
  `measureHittingTime_neighborUniformDist`, `sum_neighbor_srwHittingTime`,
  `srwHittingTime_eq_two_add_measureHittingTime_walkDist`,
  `srwHittingTime_eq_three_add_of_not_adj_aux`, `srwHittingTime_eq_three_add_of_not_adj`,
  `srwHittingTime_eq_three_add_of_adj_aux`, `srwHittingTime_eq_three_add_of_adj`.

## Source correspondence

`main.tex` (`arXiv:2304.04289v2`):
* Section 1.3 (commute time and effective resistance): `graphCommuteTime`,
  `walkEffectiveResistance`, `walkEffectiveResistance_eq_effectiveResistance`.
* `\label{eq:one}`: `srwHittingTime_eq_one_add_sum`, `srwHittingTime_eq_one_add_sum_mul`.
* `\label{exact}`: `measureHittingTime_neighborUniformDist`, `sum_neighbor_srwHittingTime`.
* `\label{eq:three}` and Section 2.3:
  `srwHittingTime_eq_two_add_measureHittingTime_walkDist`,
  `srwHittingTime_eq_three_add_of_not_adj_aux`, `srwHittingTime_eq_three_add_of_not_adj`.
* Section 2.6 (3-step expansion for neighbors of `v`):
  `srwHittingTime_eq_three_add_of_adj_aux`, `srwHittingTime_eq_three_add_of_adj`.
* Section 2.9 (stationarity `π D⁻¹ A = π`):
  `srwStationaryDist_vecMul_srwTransitionMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_04289

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped Matrix ENNReal NNReal

/-! ### 1. Real-Valued Hitting Times, Commute Times, and Effective Resistance -/

section HittingAndCommute

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Real-valued expected first hitting time `H_{wv}` of vertex `v` from vertex `w` under the
simple random walk on a finite simple graph `G`, defined as the `.toReal` value of
`G.randomWalkKernel.meanHittingTime w v`. -/
noncomputable def srwHittingTime (G : SimpleGraph V) (w v : V) : ℝ :=
  (G.randomWalkKernel.meanHittingTime w v).toReal

/-- Definitional expansion of `srwHittingTime`. -/
theorem srwHittingTime_def (G : SimpleGraph V) (w v : V) :
    srwHittingTime G w v = (G.randomWalkKernel.meanHittingTime w v).toReal := by rfl

/-- The hitting time from a vertex `v` to itself vanishes. -/
@[simp, grind =]
theorem srwHittingTime_self (G : SimpleGraph V) (v : V) :
    srwHittingTime G v v = 0 := by
  rw [srwHittingTime_def, G.randomWalkKernel.meanHittingTime_self v, ENNReal.toReal_zero]

/-- Real-valued hitting times are nonnegative. -/
theorem srwHittingTime_nonneg (G : SimpleGraph V) (w v : V) :
    0 ≤ srwHittingTime G w v :=
  ENNReal.toReal_nonneg

/-- Expected hitting time `H_{μ v} = ∑ w, μ(w) H_{wv}` of vertex `v` started from a real weight
vector `μ : V → ℝ` on a finite simple graph `G`. -/
noncomputable def measureHittingTime (G : SimpleGraph V) (μ : V → ℝ) (v : V) : ℝ :=
  ∑ w : V, μ w * srwHittingTime G w v

/-- Definitional expansion of `measureHittingTime`. -/
theorem measureHittingTime_def (G : SimpleGraph V) (μ : V → ℝ) (v : V) :
    measureHittingTime G μ v = ∑ w : V, μ w * srwHittingTime G w v := by rfl

/-- Evaluating `measureHittingTime` at a point mass `Pi.single w 1` recovers
`srwHittingTime G w v`. -/
@[simp, grind =]
theorem measureHittingTime_single [DecidableEq V] (G : SimpleGraph V) (w v : V) :
    measureHittingTime G (Pi.single w (1 : ℝ)) v = srwHittingTime G w v := by
  rw [measureHittingTime_def]
  rw [Finset.sum_eq_single w]
  · simp
  · intro u _ huw
    simp [Pi.single_eq_of_ne huw]
  · intro hw
    exact absurd (Finset.mem_univ w) hw

/-- Additivity of `measureHittingTime` in the weight vector. -/
theorem measureHittingTime_add (G : SimpleGraph V) (μ ν : V → ℝ) (v : V) :
    measureHittingTime G (μ + ν) v =
      measureHittingTime G μ v + measureHittingTime G ν v := by
  simp only [measureHittingTime_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `measureHittingTime` in the weight vector. -/
theorem measureHittingTime_smul (G : SimpleGraph V) (c : ℝ) (μ : V → ℝ) (v : V) :
    measureHittingTime G (c • μ) v = c * measureHittingTime G μ v := by
  simp only [measureHittingTime_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Subtraction linearity of `measureHittingTime` in the weight vector. -/
theorem measureHittingTime_sub (G : SimpleGraph V) (μ ν : V → ℝ) (v : V) :
    measureHittingTime G (μ - ν) v =
      measureHittingTime G μ v - measureHittingTime G ν v := by
  simp only [measureHittingTime_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Real-valued commute time `κ_{wv} = H_{wv} + H_{vw}` between vertices `w` and `v` in a finite
simple graph `G`. -/
noncomputable def graphCommuteTime (G : SimpleGraph V) (w v : V) : ℝ :=
  srwHittingTime G w v + srwHittingTime G v w

/-- Definitional expansion of `graphCommuteTime`. -/
theorem graphCommuteTime_def (G : SimpleGraph V) (w v : V) :
    graphCommuteTime G w v = srwHittingTime G w v + srwHittingTime G v w := by rfl

/-- Symmetry of `graphCommuteTime`. -/
theorem graphCommuteTime_symm (G : SimpleGraph V) (w v : V) :
    graphCommuteTime G w v = graphCommuteTime G v w :=
  add_comm _ _

/-- The commute time from a vertex `v` to itself vanishes. -/
@[simp, grind =]
theorem graphCommuteTime_self (G : SimpleGraph V) (v : V) :
    graphCommuteTime G v v = 0 := by
  rw [graphCommuteTime_def, srwHittingTime_self, add_zero]

/-- On a connected finite simple graph, every pairwise mean hitting time of `G.randomWalkKernel`
is finite. -/
theorem meanHittingTime_ne_top_of_connected {G : SimpleGraph V} (hG : G.Connected) (w v : V) :
    G.randomWalkKernel.meanHittingTime w v ≠ ⊤ := by
  let _ : Kernel.IsIrreducible Measure.count G.randomWalkKernel := isIrreducible_randomWalkKernel hG
  exact G.randomWalkKernel.meanHittingTime_ne_top_of_isIrreducible w v

/-- On a connected finite simple graph, `graphCommuteTime G w v` agrees with the `.toReal` value
of `G.randomWalkKernel.commuteTime w v`. -/
theorem graphCommuteTime_eq_toReal_commuteTime {G : SimpleGraph V} (hG : G.Connected)
    (w v : V) :
    graphCommuteTime G w v = (G.randomWalkKernel.commuteTime w v).toReal := by
  rw [graphCommuteTime_def, srwHittingTime_def, srwHittingTime_def, Kernel.commuteTime_def,
    ENNReal.toReal_add (meanHittingTime_ne_top_of_connected hG w v)
      (meanHittingTime_ne_top_of_connected hG v w)]

/-- **Commute-time identity for `graphCommuteTime`.** On a connected finite simple graph `G`, for
distinct vertices `w ≠ v`, `graphCommuteTime G w v = 2 * |E| * R_eff(w, v)`. -/
theorem graphCommuteTime_eq_two_mul_edges_mul_effectiveResistance
    {G : SimpleGraph V} (hG : G.Connected) {w v : V} (hwv : w ≠ v) :
    graphCommuteTime G w v =
      2 * (G.edgeSet.ncard : ℝ) * effectiveResistance G.unitConductance w v := by
  rw [graphCommuteTime_eq_toReal_commuteTime hG w v,
    commuteTime_randomWalkKernel_toReal hG hwv (commuteTime_randomWalkKernel_ne_top hG w v)]

/-- Walk-normalized effective resistance `σ_{wv} = κ_{wv} / (2 |E|)` on a finite simple graph `G`.
When `G` is connected and `w ≠ v`, this coincides with `effectiveResistance G.unitConductance w v`.
-/
noncomputable def walkEffectiveResistance (G : SimpleGraph V) (w v : V) : ℝ :=
  graphCommuteTime G w v / (2 * (G.edgeSet.ncard : ℝ))

/-- Definitional expansion of `walkEffectiveResistance`. -/
theorem walkEffectiveResistance_def (G : SimpleGraph V) (w v : V) :
    walkEffectiveResistance G w v = graphCommuteTime G w v / (2 * (G.edgeSet.ncard : ℝ)) := by
  rfl

end HittingAndCommute

/-! ### 2. Transition Matrix, Walk Distributions, Stationary Distribution, and Neighbor Law -/

section DegreeAndEdgePositivity

/-- In a connected finite simple graph on a nontrivial vertex type, every vertex has positive
degree `(G.neighborSet u).ncard > 0`. -/
theorem ncard_neighborSet_pos_of_connected {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (u : V) : 0 < (G.neighborSet u).ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [G.ncard_neighborSet u]
  exact hG.preconnected.degree_pos_of_nontrivial u

/-- In a connected finite simple graph on a nontrivial vertex type, the graph has at least one
undirected edge. -/
theorem one_le_ncard_edgeSet_of_connected {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) : 1 ≤ G.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨u, _, _⟩ := exists_pair_ne V
  have hdeg : 0 < (G.neighborSet u).ncard := ncard_neighborSet_pos_of_connected hG u
  have htot : 0 < 2 * (G.edgeSet.ncard : ℝ) := by
    rw [← totalConductance_unitConductance]
    have hle : ((G.neighborSet u).ncard : ℝ) ≤ totalConductance G.unitConductance := by
      rw [← vertexConductance_unitConductance]
      exact vertexConductance_le_totalConductance G.unitConductance u
    exact lt_of_lt_of_le (Nat.cast_pos.mpr hdeg) hle
  have hpos : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := by linarith
  exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)

/-- On a connected finite simple graph, for distinct vertices `w ≠ v`, the walk-normalized
effective resistance `walkEffectiveResistance G w v` equals the electrical-network effective
resistance `effectiveResistance G.unitConductance w v`. -/
theorem walkEffectiveResistance_eq_effectiveResistance {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    {w v : V} (hwv : w ≠ v) :
    walkEffectiveResistance G w v = effectiveResistance G.unitConductance w v := by
  let _ : Nontrivial V := ⟨⟨w, v, hwv⟩⟩
  have hedge : (2 * (G.edgeSet.ncard : ℝ)) ≠ 0 := by
    have h1 : (1 : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by
      exact_mod_cast one_le_ncard_edgeSet_of_connected hG
    linarith
  rw [walkEffectiveResistance_def,
    graphCommuteTime_eq_two_mul_edges_mul_effectiveResistance hG hwv,
    mul_div_cancel_left₀ _ hedge]

end DegreeAndEdgePositivity

section TransitionMatrixUnconstrained

variable {V : Type*}

/-- The simple-random-walk transition matrix `P = D⁻¹ A` of a simple graph `G`, with
entries `P(x, y) = ((G.neighborSet x).ncard : ℝ)⁻¹` when `G.Adj x y` and `0` otherwise. -/
noncomputable def srwTransitionMatrix (G : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun x y ↦ if G.Adj x y then ((G.neighborSet x).ncard : ℝ)⁻¹ else 0

/-- Definitional expansion of `srwTransitionMatrix`. -/
theorem srwTransitionMatrix_def (G : SimpleGraph V) :
    srwTransitionMatrix G =
      Matrix.of fun x y ↦
        @ite ℝ (G.Adj x y) (Classical.propDecidable (G.Adj x y))
          ((G.neighborSet x).ncard : ℝ)⁻¹ 0 := by rfl

/-- Entrywise formula for `srwTransitionMatrix`. -/
@[simp, grind =]
theorem srwTransitionMatrix_apply (G : SimpleGraph V) (x y : V) [Decidable (G.Adj x y)] :
    srwTransitionMatrix G x y =
      if G.Adj x y then ((G.neighborSet x).ncard : ℝ)⁻¹ else 0 := by
  classical
  rw [srwTransitionMatrix_def, Matrix.of_apply]
  split_ifs <;> rfl

/-- On adjacent vertices, `srwTransitionMatrix G x y = ((G.neighborSet x).ncard : ℝ)⁻¹`. -/
@[simp, grind =]
theorem srwTransitionMatrix_of_adj {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    srwTransitionMatrix G x y = ((G.neighborSet x).ncard : ℝ)⁻¹ := by
  classical
  rw [srwTransitionMatrix_apply, ite_eq_left h]

/-- On non-adjacent vertices, `srwTransitionMatrix G x y = 0`. -/
@[simp, grind =]
theorem srwTransitionMatrix_of_not_adj {G : SimpleGraph V} {x y : V} (h : ¬ G.Adj x y) :
    srwTransitionMatrix G x y = 0 := by
  classical
  rw [srwTransitionMatrix_apply, ite_eq_right h]

/-- Diagonal entries of `srwTransitionMatrix G` vanish because `G` is loopless. -/
@[grind =]
theorem srwTransitionMatrix_self (G : SimpleGraph V) (x : V) :
    srwTransitionMatrix G x x = 0 :=
  srwTransitionMatrix_of_not_adj (G.loopless.irrefl x)

/-- Every entry of `srwTransitionMatrix G` is nonnegative. -/
theorem srwTransitionMatrix_nonneg (G : SimpleGraph V) (x y : V) :
    0 ≤ srwTransitionMatrix G x y := by
  classical
  rw [srwTransitionMatrix_apply]
  split_ifs
  · positivity
  · exact le_rfl

/-- Detailed balance for `srwTransitionMatrix G` with respect to vertex degrees on a finite
vertex type: `deg(x) * P(x, y) = deg(y) * P(y, x)`. -/
theorem ncard_neighborSet_mul_srwTransitionMatrix_symm [Finite V] (G : SimpleGraph V) (x y : V) :
    ((G.neighborSet x).ncard : ℝ) * srwTransitionMatrix G x y =
      ((G.neighborSet y).ncard : ℝ) * srwTransitionMatrix G y x := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases h : G.Adj x y
  · have hx : 0 < (G.neighborSet x).ncard := by
      rw [G.ncard_neighborSet x]; exact h.degree_pos_left
    have hy : 0 < (G.neighborSet y).ncard := by
      rw [G.ncard_neighborSet y]; exact h.degree_pos_right
    rw [srwTransitionMatrix_of_adj h, srwTransitionMatrix_of_adj h.symm,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hx.ne'),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hy.ne')]
  · have hyx : ¬ G.Adj y x := fun h' ↦ h h'.symm
    rw [srwTransitionMatrix_of_not_adj h, srwTransitionMatrix_of_not_adj hyx, mul_zero, mul_zero]

/-- The stationary distribution `π(u) = deg(u) / (2 |E|)` of the simple random walk on a
simple graph `G`. -/
noncomputable def srwStationaryDist (G : SimpleGraph V) (u : V) : ℝ :=
  ((G.neighborSet u).ncard : ℝ) / (2 * (G.edgeSet.ncard : ℝ))

/-- Definitional expansion of `srwStationaryDist`. -/
theorem srwStationaryDist_def (G : SimpleGraph V) (u : V) :
    srwStationaryDist G u = ((G.neighborSet u).ncard : ℝ) / (2 * (G.edgeSet.ncard : ℝ)) := by rfl

/-- The stationary distribution is pointwise nonnegative. -/
theorem srwStationaryDist_nonneg (G : SimpleGraph V) (u : V) :
    0 ≤ srwStationaryDist G u := by
  rw [srwStationaryDist_def]
  positivity

/-- The uniform probability distribution `ν_v = 1_{N(v)} / deg(v)` on the neighbors of `v`. -/
noncomputable def neighborUniformDist (G : SimpleGraph V) (v u : V) : ℝ := by
  classical
  exact if G.Adj v u then ((G.neighborSet v).ncard : ℝ)⁻¹ else 0

/-- Definitional expansion of `neighborUniformDist`. -/
theorem neighborUniformDist_def (G : SimpleGraph V) (v u : V) :
    neighborUniformDist G v u =
      @ite ℝ (G.Adj v u) (Classical.propDecidable (G.Adj v u))
        ((G.neighborSet v).ncard : ℝ)⁻¹ 0 := by rfl

/-- Pointwise evaluation of `neighborUniformDist`. -/
@[simp, grind =]
theorem neighborUniformDist_apply (G : SimpleGraph V) (v u : V) [Decidable (G.Adj v u)] :
    neighborUniformDist G v u =
      if G.Adj v u then ((G.neighborSet v).ncard : ℝ)⁻¹ else 0 := by
  classical
  rw [neighborUniformDist_def]
  split_ifs <;> rfl

/-- `neighborUniformDist G v` coincides with row `v` of `srwTransitionMatrix G`. -/
@[simp, grind =]
theorem neighborUniformDist_eq_srwTransitionMatrix (G : SimpleGraph V) (v u : V) :
    neighborUniformDist G v u = srwTransitionMatrix G v u := by
  classical
  rw [neighborUniformDist_apply, srwTransitionMatrix_apply]

end TransitionMatrixUnconstrained

section TransitionMatrixAndDistributions

variable {V : Type*} [Fintype V]

/-- Row-sum identity: `∑ y, srwTransitionMatrix G x y * f y` equals the average of `f` over the
neighbors of `x`. -/
theorem sum_srwTransitionMatrix_mul (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (x : V) :
    ∑ y : V, srwTransitionMatrix G x y * f y =
      ((G.neighborSet x).ncard : ℝ)⁻¹ * ∑ y ∈ Finset.univ.filter (G.Adj x ·), f y := by
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h : G.Adj x y
  · rw [srwTransitionMatrix_of_adj h, ite_eq_left h]
  · rw [srwTransitionMatrix_of_not_adj h, zero_mul, ite_eq_right h]

/-- Whenever `x` has positive degree, the `x`-th row of `srwTransitionMatrix G` sums to `1`. -/
theorem sum_srwTransitionMatrix {G : SimpleGraph V} {x : V} (hx : 0 < (G.neighborSet x).ncard) :
    ∑ y : V, srwTransitionMatrix G x y = 1 := by
  classical
  have h1 : ∑ y : V, srwTransitionMatrix G x y =
      ∑ y : V, srwTransitionMatrix G x y * (1 : ℝ) := by simp
  rw [h1, sum_srwTransitionMatrix_mul]
  have hcard : (Finset.univ.filter (G.Adj x ·)).card = (G.neighborSet x).ncard := by
    rw [G.ncard_neighborSet x, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp [mem_neighborFinset]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hx.ne')]

/-- On a vertex with positive degree, the real-valued transition probabilities of
`G.randomWalkKernel` agree with `srwTransitionMatrix G`. -/
theorem randomWalkKernel_real_singleton_eq_srwTransitionMatrix
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} {x : V}
    (hx : 0 < (G.neighborSet x).ncard) (y : V) :
    (G.randomWalkKernel x).real {y} = srwTransitionMatrix G x y := by
  have hvpos : 0 < vertexConductance G.unitConductance x := by
    rw [vertexConductance_unitConductance]
    exact Nat.cast_pos.mpr hx
  rw [randomWalkKernel_def, conductanceKernel_real_singleton_of_pos hvpos,
    vertexConductance_unitConductance]
  by_cases h : G.Adj x y
  · rw [unitConductance_of_adj h, NNReal.coe_one, one_div, srwTransitionMatrix_of_adj h]
  · rw [unitConductance_of_not_adj h, NNReal.coe_zero, zero_div, srwTransitionMatrix_of_not_adj h]

/-- The `k`-step distribution `μ_k = δ_w P^k` of the simple random walk on `G` started at `w`. -/
noncomputable def walkDist [DecidableEq V] (G : SimpleGraph V) (w : V) (k : ℕ) : V → ℝ :=
  Pi.single w (1 : ℝ) ᵥ* (srwTransitionMatrix G ^ k)

/-- Definitional expansion of `walkDist`. -/
theorem walkDist_def [DecidableEq V] (G : SimpleGraph V) (w : V) (k : ℕ) :
    walkDist G w k = Pi.single w (1 : ℝ) ᵥ* (srwTransitionMatrix G ^ k) := by rfl

/-- Entrywise characterization: `walkDist G w k u = (srwTransitionMatrix G ^ k) w u`. -/
theorem walkDist_apply [DecidableEq V] (G : SimpleGraph V) (w : V) (k : ℕ) (u : V) :
    walkDist G w k u = (srwTransitionMatrix G ^ k) w u := by
  rw [walkDist_def, Matrix.vecMul, dotProduct, Finset.sum_eq_single w]
  · simp
  · intro x _ hxw
    simp [Pi.single_eq_of_ne hxw]
  · intro hw
    exact absurd (Finset.mem_univ w) hw

/-- At step `0`, the walk distribution started at `w` is the point mass `Pi.single w 1`. -/
@[simp, grind =]
theorem walkDist_zero [DecidableEq V] (G : SimpleGraph V) (w : V) :
    walkDist G w 0 = Pi.single w (1 : ℝ) := by
  rw [walkDist_def, pow_zero, Matrix.vecMul_one]

/-- One-step propagation of the walk distribution: `μ_{k + 1} = μ_k P`. -/
theorem walkDist_succ [DecidableEq V] (G : SimpleGraph V) (w : V) (k : ℕ) :
    walkDist G w (k + 1) = walkDist G w k ᵥ* srwTransitionMatrix G := by
  rw [walkDist_def, walkDist_def, pow_succ, Matrix.vecMul_vecMul]

/-- Entrywise one-step recurrence for `walkDist G`. -/
theorem walkDist_succ_apply [DecidableEq V] (G : SimpleGraph V) (w : V) (k : ℕ) (u : V) :
    walkDist G w (k + 1) u = ∑ z : V, walkDist G w k z * srwTransitionMatrix G z u := by
  rw [walkDist_succ, Matrix.vecMul, dotProduct]

/-- Every entry of `walkDist G w k` is nonnegative. -/
theorem walkDist_nonneg [DecidableEq V] (G : SimpleGraph V) (w : V) (k : ℕ) (u : V) :
    0 ≤ walkDist G w k u := by
  induction k generalizing u with
  | zero =>
    rw [walkDist_zero]
    by_cases hu : u = w
    · subst hu; simp
    · simp [Pi.single_eq_of_ne hu]
  | succ k ih =>
    rw [walkDist_succ_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ih z) ((srwTransitionMatrix_nonneg G) z u)

/-- Whenever every vertex of `G` has positive degree, `walkDist G w k` sums to `1` for every
`k : ℕ`. -/
theorem sum_walkDist [DecidableEq V] {G : SimpleGraph V}
    (hdeg : ∀ u : V, 0 < (G.neighborSet u).ncard) (w : V) (k : ℕ) :
    ∑ u : V, walkDist G w k u = 1 := by
  induction k with
  | zero =>
    simp [walkDist_zero]
  | succ k ih =>
    calc ∑ u : V, walkDist G w (k + 1) u
        = ∑ u : V, ∑ z : V, walkDist G w k z * srwTransitionMatrix G z u :=
          Finset.sum_congr rfl fun u _ ↦ (walkDist_succ_apply G) w k u
      _ = ∑ z : V, ∑ u : V, walkDist G w k z * srwTransitionMatrix G z u :=
          Finset.sum_comm
      _ = ∑ z : V, walkDist G w k z * ∑ u : V, srwTransitionMatrix G z u :=
          Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ z : V, walkDist G w k z :=
          Finset.sum_congr rfl fun z _ ↦ by rw [sum_srwTransitionMatrix (hdeg z), mul_one]
      _ = 1 := ih

/-- Explicit `1`-step walk distribution: `walkDist G w 1 u` equals `((G.neighborSet w).ncard : ℝ)⁻¹`
if `G.Adj w u`, and `0` otherwise. -/
theorem walkDist_one [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w u : V) :
    walkDist G w 1 u = if G.Adj w u then ((G.neighborSet w).ncard : ℝ)⁻¹ else 0 := by
  rw [walkDist_apply, pow_one, srwTransitionMatrix_apply]

/-- Entrywise `1`-step walk distribution in terms of `srwTransitionMatrix G`. -/
@[simp, grind =]
theorem walkDist_one_eq_srwTransitionMatrix [DecidableEq V] (G : SimpleGraph V) (w u : V) :
    walkDist G w 1 u = srwTransitionMatrix G w u := by
  rw [walkDist_apply, pow_one]

/-- Explicit `2`-step walk distribution:
`walkDist G w 2 v = deg(w)⁻¹ * ∑_{z : w ~ z ∧ z ~ v} deg(z)⁻¹`. -/
theorem walkDist_two [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w v : V) :
    walkDist G w 2 v =
      ((G.neighborSet w).ncard : ℝ)⁻¹ *
        ∑ z ∈ Finset.univ.filter (fun z ↦ G.Adj w z ∧ G.Adj z v),
          ((G.neighborSet z).ncard : ℝ)⁻¹ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, walkDist_succ_apply, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [walkDist_one_eq_srwTransitionMatrix]
  by_cases hwz : G.Adj w z
  · by_cases hzv : G.Adj z v
    · rw [srwTransitionMatrix_of_adj hwz, srwTransitionMatrix_of_adj hzv, ite_eq_left ⟨hwz, hzv⟩]
    · rw [srwTransitionMatrix_of_not_adj hzv, mul_zero, ite_eq_right (by tauto)]
  · rw [srwTransitionMatrix_of_not_adj hwz, zero_mul, ite_eq_right (by tauto)]

/-- Bridge to iterated Markov kernels: whenever every vertex has positive degree, the `k`-step
transition probability `(G.randomWalkKernel ^ k w).real {u}` equals `walkDist G w k u`. -/
theorem randomWalkKernel_pow_real_singleton_eq_walkDist [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V}
    (hdeg : ∀ u : V, 0 < (G.neighborSet u).ncard) (w : V) (k : ℕ) (u : V) :
    ((G.randomWalkKernel ^ k) w).real {u} = walkDist G w k u := by
  have hM : ∀ n : ℕ, ∀ x y : V,
      ((G.randomWalkKernel.toMatrix ^ n) x y : ℝ) = (srwTransitionMatrix G ^ n) x y := by
    intro n
    induction n with
    | zero =>
      intro x y
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    | succ n ih =>
      intro x y
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      push_cast
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [ih x z]
      congr 1
      have h1 : (G.randomWalkKernel.toMatrix z y : ℝ) = (G.randomWalkKernel z).real {y} := by
        rw [Kernel.toMatrix_apply, Measure.real, ENNReal.coe_toNNReal_eq_toReal]
      rw [h1, randomWalkKernel_real_singleton_eq_srwTransitionMatrix (hdeg z) y]
  have hreal : ((G.randomWalkKernel ^ k) w).real {u} =
      (((G.randomWalkKernel ^ k).toMatrix w u : ℝ≥0) : ℝ) := by
    rw [Kernel.toMatrix_apply, Measure.real, ENNReal.coe_toNNReal_eq_toReal]
  rw [hreal, Kernel.toMatrix_pow, hM k w u, walkDist_apply]

/-- Whenever `G` has at least one edge, `srwStationaryDist G` has total mass `1`. -/
theorem sum_srwStationaryDist {G : SimpleGraph V} (hedge : 1 ≤ G.edgeSet.ncard) :
    ∑ u : V, srwStationaryDist G u = 1 := by
  have h2E : (2 * (G.edgeSet.ncard : ℝ)) ≠ 0 := by
    have h1 : (1 : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by exact_mod_cast hedge
    linarith
  have hsum_deg : ∑ u : V, ((G.neighborSet u).ncard : ℝ) = 2 * (G.edgeSet.ncard : ℝ) := by
    rw [← totalConductance_unitConductance, totalConductance_def]
    exact Finset.sum_congr rfl fun u _ ↦ (vertexConductance_unitConductance G u).symm
  simp_rw [srwStationaryDist_def, div_eq_mul_inv]
  rw [← Finset.sum_mul, hsum_deg, mul_inv_cancel₀ h2E]

/-- **Stationarity identity (`π D⁻¹ A = π`).** Whenever every vertex of `G` has positive degree,
`srwStationaryDist G` is a left invariant vector of `srwTransitionMatrix G`. -/
theorem srwStationaryDist_vecMul_srwTransitionMatrix {G : SimpleGraph V}
    (hdeg : ∀ u : V, 0 < (G.neighborSet u).ncard) :
    srwStationaryDist G ᵥ* srwTransitionMatrix G = srwStationaryDist G := by
  ext u
  rw [Matrix.vecMul, dotProduct]
  simp_rw [srwStationaryDist_def, div_eq_mul_inv]
  calc ∑ w : V, ((G.neighborSet w).ncard : ℝ) * (2 * (G.edgeSet.ncard : ℝ))⁻¹ *
          srwTransitionMatrix G w u
      = (2 * (G.edgeSet.ncard : ℝ))⁻¹ *
          ∑ w : V, ((G.neighborSet w).ncard : ℝ) * srwTransitionMatrix G w u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ by ring
    _ = (2 * (G.edgeSet.ncard : ℝ))⁻¹ *
          ∑ w : V, ((G.neighborSet u).ncard : ℝ) * srwTransitionMatrix G u w := by
        congr 1
        exact Finset.sum_congr rfl fun w _ ↦
          ncard_neighborSet_mul_srwTransitionMatrix_symm G w u
    _ = (2 * (G.edgeSet.ncard : ℝ))⁻¹ *
          (((G.neighborSet u).ncard : ℝ) * ∑ w : V, srwTransitionMatrix G u w) := by
        rw [← Finset.mul_sum]
    _ = ((G.neighborSet u).ncard : ℝ) * (2 * (G.edgeSet.ncard : ℝ))⁻¹ := by
        rw [sum_srwTransitionMatrix (hdeg u), mul_one, mul_comm]

/-- `neighborUniformDist G v` coincides with the `1`-step distribution `walkDist G v 1`. -/
theorem neighborUniformDist_eq_walkDist_one [DecidableEq V] (G : SimpleGraph V) (v u : V) :
    neighborUniformDist G v u = walkDist G v 1 u := by
  rw [neighborUniformDist_eq_srwTransitionMatrix, walkDist_one_eq_srwTransitionMatrix]

end TransitionMatrixAndDistributions

/-! ### 3. First-Step Harmonic Equation, Neighbor-Average Identity, and 3-Step Expansions -/

section HarmonicAndExactIdentities

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **First-step harmonic equation (matrix form).** On a connected finite simple graph `G`, for
`w ≠ v`, `H_{wv} = 1 + ∑ u, P(w, u) H_{uv}`. -/
theorem srwHittingTime_eq_one_add_sum_mul {G : SimpleGraph V} (hG : G.Connected)
    {w v : V} (hwv : w ≠ v) :
    srwHittingTime G w v = 1 + ∑ u : V, srwTransitionMatrix G w u * srwHittingTime G u v := by
  let _ : Nontrivial V := ⟨⟨w, v, hwv⟩⟩
  have hdeg : 0 < (G.neighborSet w).ncard := ncard_neighborSet_pos_of_connected hG w
  have hstep := G.randomWalkKernel.meanSetHittingTime_eq_one_add_lintegral
    (measurableSet_singleton v) (Set.mem_singleton_iff.not.mpr hwv)
  rw [← G.randomWalkKernel.meanHittingTime_def w v] at hstep
  simp_rw [← G.randomWalkKernel.meanHittingTime_def _ v] at hstep
  rw [lintegral_fintype] at hstep
  have hfin : (∑ u : V, G.randomWalkKernel.meanHittingTime u v * G.randomWalkKernel w {u}) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun u _ ↦
      ENNReal.mul_ne_top (meanHittingTime_ne_top_of_connected hG u v) (measure_ne_top _ _)
  rw [srwHittingTime_def, hstep, ENNReal.toReal_add ENNReal.one_ne_top hfin, ENNReal.toReal_one,
    ENNReal.toReal_sum (fun u _ ↦
      ENNReal.mul_ne_top (meanHittingTime_ne_top_of_connected hG u v) (measure_ne_top _ _))]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun u _ ↦ ?_)
  rw [ENNReal.toReal_mul, mul_comm, ← Measure.real,
    randomWalkKernel_real_singleton_eq_srwTransitionMatrix hdeg u, srwHittingTime_def]

/-- **First-step harmonic equation (neighbor-average form).** On a connected finite simple graph
`G`, for `w ≠ v`, `H_{wv} = 1 + deg(w)⁻¹ * ∑_{u ~ w} H_{uv}`. -/
theorem srwHittingTime_eq_one_add_sum {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {w v : V} (hwv : w ≠ v) :
    srwHittingTime G w v =
      1 + ((G.neighborSet w).ncard : ℝ)⁻¹ *
        ∑ u ∈ Finset.univ.filter (G.Adj w ·), srwHittingTime G u v := by
  rw [srwHittingTime_eq_one_add_sum_mul hG hwv, sum_srwTransitionMatrix_mul]

/-- **Exact neighbor-average hitting time.** On a connected finite simple graph `G` on a
nontrivial vertex type, the expected hitting time of `v` started from a uniformly random neighbor
of `v` is exactly `2 |E| / deg(v) - 1`. -/
theorem measureHittingTime_neighborUniformDist [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) :
    measureHittingTime G (neighborUniformDist G v) v =
      2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1 := by
  classical
  have hdeg : ∀ u : V, 0 < (G.neighborSet u).ncard := ncard_neighborSet_pos_of_connected hG
  have hedge : 1 ≤ G.edgeSet.ncard := one_le_ncard_edgeSet_of_connected hG
  have hπsum : ∑ w : V, srwStationaryDist G w = 1 := sum_srwStationaryDist hedge
  have hstat : ∀ u : V, ∑ w : V, srwStationaryDist G w * srwTransitionMatrix G w u =
      srwStationaryDist G u := fun u ↦ by
    simpa [Matrix.vecMul, dotProduct] using
      congrFun (srwStationaryDist_vecMul_srwTransitionMatrix hdeg) u
  have hπv_pos : 0 < srwStationaryDist G v := by
    rw [srwStationaryDist_def]
    have hdv : (0 : ℝ) < ((G.neighborSet v).ncard : ℝ) := Nat.cast_pos.mpr (hdeg v)
    have h2E : (0 : ℝ) < 2 * (G.edgeSet.ncard : ℝ) := by
      have h1 : (1 : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by exact_mod_cast hedge
      linarith
    exact div_pos hdv h2E
  have hsplit : (measureHittingTime G) (srwStationaryDist G) v =
      ∑ w ∈ Finset.univ.erase v, srwStationaryDist G w * srwHittingTime G w v := by
    rw [measureHittingTime_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      srwHittingTime_self, mul_zero, zero_add]
  have hexpand : ∑ w ∈ Finset.univ.erase v, srwStationaryDist G w * srwHittingTime G w v =
      (∑ w ∈ Finset.univ.erase v, srwStationaryDist G w) +
        ∑ u : V, (∑ w ∈ Finset.univ.erase v, srwStationaryDist G w * srwTransitionMatrix G w u) *
          srwHittingTime G u v := by
    calc ∑ w ∈ Finset.univ.erase v, srwStationaryDist G w * srwHittingTime G w v
        = ∑ w ∈ Finset.univ.erase v,
            (srwStationaryDist G w +
              ∑ u : V, srwStationaryDist G w * srwTransitionMatrix G w u *
                srwHittingTime G u v) := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [srwHittingTime_eq_one_add_sum_mul hG (Finset.ne_of_mem_erase hw), mul_add, mul_one,
            Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun u _ ↦ (mul_assoc _ _ _).symm
      _ = (∑ w ∈ Finset.univ.erase v, srwStationaryDist G w) +
            ∑ w ∈ Finset.univ.erase v,
              ∑ u : V, srwStationaryDist G w * srwTransitionMatrix G w u * srwHittingTime G u v :=
          Finset.sum_add_distrib
      _ = (∑ w ∈ Finset.univ.erase v, srwStationaryDist G w) +
            ∑ u : V, ∑ w ∈ Finset.univ.erase v,
              srwStationaryDist G w * srwTransitionMatrix G w u * srwHittingTime G u v := by
          rw [Finset.sum_comm]
      _ = (∑ w ∈ Finset.univ.erase v, srwStationaryDist G w) +
            ∑ u : V, (∑ w ∈ Finset.univ.erase v,
              srwStationaryDist G w * srwTransitionMatrix G w u) * srwHittingTime G u v := by
          congr 1
          exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
  have hsum_erase :
      ∑ w ∈ Finset.univ.erase v, srwStationaryDist G w = 1 - srwStationaryDist G v := by
    have h := Finset.add_sum_erase Finset.univ (srwStationaryDist G) (Finset.mem_univ v)
    linarith
  have hrow_erase : ∀ u : V,
      ∑ w ∈ Finset.univ.erase v, srwStationaryDist G w * srwTransitionMatrix G w u =
        srwStationaryDist G u - srwStationaryDist G v * neighborUniformDist G v u := fun u ↦ by
    have h := Finset.add_sum_erase Finset.univ
      (fun w ↦ srwStationaryDist G w * srwTransitionMatrix G w u) (Finset.mem_univ v)
    rw [hstat u, ← neighborUniformDist_eq_srwTransitionMatrix] at h
    linarith
  have hsub_term :
      ∑ u : V, (∑ w ∈ Finset.univ.erase v, srwStationaryDist G w * srwTransitionMatrix G w u) *
          srwHittingTime G u v =
        measureHittingTime G (srwStationaryDist G) v -
          srwStationaryDist G v * measureHittingTime G (neighborUniformDist G v) v := by
    calc ∑ u : V, (∑ w ∈ Finset.univ.erase v, srwStationaryDist G w * srwTransitionMatrix G w u) *
            srwHittingTime G u v
        = ∑ u : V, (srwStationaryDist G u - srwStationaryDist G v * neighborUniformDist G v u) *
            srwHittingTime G u v := Finset.sum_congr rfl fun u _ ↦ by rw [hrow_erase u]
      _ = ∑ u : V, (srwStationaryDist G u * srwHittingTime G u v -
            srwStationaryDist G v * (neighborUniformDist G v u * srwHittingTime G u v)) :=
          Finset.sum_congr rfl fun u _ ↦ by ring
      _ = (∑ u : V, srwStationaryDist G u * srwHittingTime G u v) -
            ∑ u : V, srwStationaryDist G v *
              (neighborUniformDist G v u * srwHittingTime G u v) := by
          rw [Finset.sum_sub_distrib]
      _ = measureHittingTime G (srwStationaryDist G) v -
            srwStationaryDist G v * measureHittingTime G (neighborUniformDist G v) v := by
          rw [← Finset.mul_sum, measureHittingTime_def, measureHittingTime_def]
  have hmain : (measureHittingTime G) (srwStationaryDist G) v =
      (1 - srwStationaryDist G v) +
        (measureHittingTime G (srwStationaryDist G) v -
          srwStationaryDist G v * measureHittingTime G (neighborUniformDist G v) v) := by
    linarith [hsplit, hexpand, hsum_erase, hsub_term]
  have hprod : (srwStationaryDist G) v * measureHittingTime G (neighborUniformDist G v) v =
      1 - srwStationaryDist G v := by linarith
  have hinv : (srwStationaryDist G v)⁻¹ =
      2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) := by
    rw [srwStationaryDist_def, inv_div]
  calc measureHittingTime G (neighborUniformDist G v) v
      = (1 - srwStationaryDist G v) / srwStationaryDist G v :=
        eq_div_of_mul_eq hπv_pos.ne' (by linarith)
    _ = (srwStationaryDist G v)⁻¹ - 1 := by
        rw [sub_div, one_div, div_self hπv_pos.ne']
    _ = 2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1 := by rw [hinv]

/-- Neighbor-sum form of the exact neighbor-average hitting time identity:
`deg(v)⁻¹ * ∑_{w ~ v} H_{wv} = 2 |E| / deg(v) - 1`. -/
theorem sum_neighbor_srwHittingTime [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (v : V) :
    ((G.neighborSet v).ncard : ℝ)⁻¹ *
        ∑ w ∈ Finset.univ.filter (G.Adj v ·), srwHittingTime G w v =
      2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1 := by
  rw [← measureHittingTime_neighborUniformDist hG v, measureHittingTime_def,
    ← sum_srwTransitionMatrix_mul]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [neighborUniformDist_eq_srwTransitionMatrix]

/-- **Exact 2-step hitting-time identity for non-neighbors of `v`.** On a connected finite simple
graph `G`, if `w ≠ v` and `¬ G.Adj w v`, then `H_{wv} = 2 + H_{μ_{w, 2}, v}`. -/
theorem srwHittingTime_eq_two_add_measureHittingTime_walkDist [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {w v : V} (hwv : w ≠ v) (hnadj : ¬ G.Adj w v) :
    srwHittingTime G w v = 2 + measureHittingTime G (walkDist G w 2) v := by
  let _ : Nontrivial V := ⟨⟨w, v, hwv⟩⟩
  have hdeg : ∀ u : V, 0 < (G.neighborSet u).ncard := ncard_neighborSet_pos_of_connected hG
  have hstep1 := srwHittingTime_eq_one_add_sum_mul hG hwv
  have hsum_step : ∑ u : V, srwTransitionMatrix G w u * srwHittingTime G u v =
      1 + ∑ z : V, walkDist G w 2 z * srwHittingTime G z v := by
    calc ∑ u : V, srwTransitionMatrix G w u * srwHittingTime G u v
        = ∑ u : V, srwTransitionMatrix G w u *
            (1 + ∑ z : V, srwTransitionMatrix G u z * srwHittingTime G z v) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases huv : u = v
          · subst huv
            rw [srwTransitionMatrix_of_not_adj hnadj, zero_mul, zero_mul]
          · rw [srwHittingTime_eq_one_add_sum_mul hG huv]
      _ = (∑ u : V, srwTransitionMatrix G w u) +
            ∑ u : V, ∑ z : V,
              srwTransitionMatrix G w u * srwTransitionMatrix G u z * srwHittingTime G z v := by
          simp_rw [mul_add, mul_one, Finset.mul_sum, mul_assoc]
          exact Finset.sum_add_distrib
      _ = 1 + ∑ z : V, (∑ u : V, srwTransitionMatrix G w u * srwTransitionMatrix G u z) *
            srwHittingTime G z v := by
          rw [sum_srwTransitionMatrix (hdeg w), Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun z _ ↦ (Finset.sum_mul _ _ _).symm
      _ = 1 + ∑ z : V, walkDist G w 2 z * srwHittingTime G z v := by
          congr 1
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [show (2 : ℕ) = 1 + 1 from rfl, walkDist_succ_apply]
          congr 1
          exact Finset.sum_congr rfl fun u _ ↦ by rw [walkDist_one_eq_srwTransitionMatrix]
  rw [measureHittingTime_def]
  linarith

/-- **Exact 3-step hitting-time identity for `w ∉ {v} ∪ A` (neighbor-measure form).**
On a connected finite simple graph `G`, if `w ≠ v` and `¬ G.Adj w v`, then
`H_{wv} = 3 + H_{μ_{w, 3}, v} + P²(w, v) * (-1 - H_{ν_v, v})`. -/
theorem srwHittingTime_eq_three_add_of_not_adj_aux [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {w v : V} (hwv : w ≠ v) (hnadj : ¬ G.Adj w v) :
    srwHittingTime G w v =
      3 + measureHittingTime G (walkDist G w 3) v +
        walkDist G w 2 v * (-1 - measureHittingTime G (neighborUniformDist G v) v) := by
  let _ : Nontrivial V := ⟨⟨w, v, hwv⟩⟩
  have hdeg : ∀ u : V, 0 < (G.neighborSet u).ncard := ncard_neighborSet_pos_of_connected hG
  have h2 := srwHittingTime_eq_two_add_measureHittingTime_walkDist hG hwv hnadj
  have hsum2 : ∑ z : V, walkDist G w 2 z = 1 := sum_walkDist hdeg w 2
  have hsplit : (measureHittingTime G) (walkDist G w 2) v =
      ∑ z ∈ Finset.univ.erase v, walkDist G w 2 z * srwHittingTime G z v := by
    rw [measureHittingTime_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      srwHittingTime_self, mul_zero, zero_add]
  have hsum_erase : ∑ z ∈ Finset.univ.erase v, walkDist G w 2 z = 1 - walkDist G w 2 v := by
    have h := Finset.add_sum_erase Finset.univ (walkDist G w 2) (Finset.mem_univ v)
    linarith
  have hrow_erase : ∀ a : V,
      ∑ z ∈ Finset.univ.erase v, walkDist G w 2 z * srwTransitionMatrix G z a =
        walkDist G w 3 a - walkDist G w 2 v * neighborUniformDist G v a := fun a ↦ by
    have h := Finset.add_sum_erase Finset.univ
      (fun z ↦ walkDist G w 2 z * srwTransitionMatrix G z a) (Finset.mem_univ v)
    have h3 : ∑ z : V, walkDist G w 2 z * srwTransitionMatrix G z a = walkDist G w 3 a :=
      ((walkDist_succ_apply G) w 2 a).symm
    rw [h3, ← neighborUniformDist_eq_srwTransitionMatrix] at h
    linarith
  have hexpand : ∑ z ∈ Finset.univ.erase v, walkDist G w 2 z * srwHittingTime G z v =
      (1 - walkDist G w 2 v) +
        (measureHittingTime G (walkDist G w 3) v -
          walkDist G w 2 v * measureHittingTime G (neighborUniformDist G v) v) := by
    calc ∑ z ∈ Finset.univ.erase v, walkDist G w 2 z * srwHittingTime G z v
        = ∑ z ∈ Finset.univ.erase v,
            (walkDist G w 2 z +
              ∑ a : V, walkDist G w 2 z * srwTransitionMatrix G z a * srwHittingTime G a v) := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          rw [srwHittingTime_eq_one_add_sum_mul hG (Finset.ne_of_mem_erase hz), mul_add, mul_one,
            Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun a _ ↦ (mul_assoc _ _ _).symm
      _ = (∑ z ∈ Finset.univ.erase v, walkDist G w 2 z) +
            ∑ a : V, (∑ z ∈ Finset.univ.erase v, walkDist G w 2 z * srwTransitionMatrix G z a) *
              srwHittingTime G a v := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
      _ = (1 - walkDist G w 2 v) +
            ∑ a : V, (walkDist G w 3 a - walkDist G w 2 v * neighborUniformDist G v a) *
              srwHittingTime G a v := by
          rw [hsum_erase]
          congr 1
          exact Finset.sum_congr rfl fun a _ ↦ by rw [hrow_erase a]
      _ = (1 - walkDist G w 2 v) +
            (measureHittingTime G (walkDist G w 3) v -
              walkDist G w 2 v * measureHittingTime G (neighborUniformDist G v) v) := by
          congr 1
          calc ∑ a : V, (walkDist G w 3 a - walkDist G w 2 v * neighborUniformDist G v a) *
                  srwHittingTime G a v
              = ∑ a : V, (walkDist G w 3 a * srwHittingTime G a v -
                  walkDist G w 2 v * (neighborUniformDist G v a * srwHittingTime G a v)) :=
                Finset.sum_congr rfl fun a _ ↦ by ring
            _ = (∑ a : V, walkDist G w 3 a * srwHittingTime G a v) -
                  walkDist G w 2 v * ∑ a : V, neighborUniformDist G v a * srwHittingTime G a v := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            _ = measureHittingTime G (walkDist G w 3) v -
                  walkDist G w 2 v * measureHittingTime G (neighborUniformDist G v) v := by
                rw [measureHittingTime_def, measureHittingTime_def]
  linarith

/-- **Exact 3-step hitting-time identity for `w ∉ {v} ∪ A`.** On a connected finite simple graph
`G`, if `w ≠ v` and `¬ G.Adj w v`, then
`H_{wv} = 3 + H_{μ_{w, 3}, v} - P²(w, v) * (2 |E| / deg(v))`. -/
theorem srwHittingTime_eq_three_add_of_not_adj [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {w v : V} (hwv : w ≠ v) (hnadj : ¬ G.Adj w v) :
    srwHittingTime G w v =
      3 + measureHittingTime G (walkDist G w 3) v -
        walkDist G w 2 v * (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ)) := by
  let _ : Nontrivial V := ⟨⟨w, v, hwv⟩⟩
  rw [srwHittingTime_eq_three_add_of_not_adj_aux hG hwv hnadj,
    measureHittingTime_neighborUniformDist hG v]
  ring

/-- **Exact 3-step hitting-time identity for `w ∈ A` (neighbor-measure form).**
On a connected finite simple graph `G`, if `G.Adj w v`, then
`H_{wv} = 3 + H_{μ_{w, 3}, v} + deg(w)⁻¹ * (-2 - H_{μ_{v, 2}, v}) + P²(w, v) * (-1 - H_{ν_v, v})`.
-/
theorem srwHittingTime_eq_three_add_of_adj_aux [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {w v : V} (hadj : G.Adj w v) :
    srwHittingTime G w v =
      3 + measureHittingTime G (walkDist G w 3) v +
        ((G.neighborSet w).ncard : ℝ)⁻¹ * (-2 - measureHittingTime G (walkDist G v 2) v) +
        walkDist G w 2 v * (-1 - measureHittingTime G (neighborUniformDist G v) v) := by
  have hwv : w ≠ v := hadj.ne
  let _ : Nontrivial V := ⟨⟨w, v, hwv⟩⟩
  have hdeg : ∀ u : V, 0 < (G.neighborSet u).ncard := ncard_neighborSet_pos_of_connected hG
  have hPwv : (srwTransitionMatrix G) w v = ((G.neighborSet w).ncard : ℝ)⁻¹ :=
    srwTransitionMatrix_of_adj hadj
  -- Step 1: H_{wv} = 1 + ∑_{u ≠ v} P(w, u) H_{uv}
  have hstep1 : (srwHittingTime G) w v =
      1 + ∑ u ∈ Finset.univ.erase v, srwTransitionMatrix G w u * srwHittingTime G u v := by
    rw [srwHittingTime_eq_one_add_sum_mul hG hwv,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ v), srwHittingTime_self, mul_zero, zero_add]
  -- Step 2: expand H_{uv} for u ≠ v
  have hsum_w_erase : ∑ u ∈ Finset.univ.erase v, srwTransitionMatrix G w u =
      1 - srwTransitionMatrix G w v := by
    have h := Finset.add_sum_erase Finset.univ
      (fun u ↦ srwTransitionMatrix G w u) (Finset.mem_univ v)
    rw [sum_srwTransitionMatrix (hdeg w)] at h
    linarith
  have hrow2_erase : ∀ z : V,
      ∑ u ∈ Finset.univ.erase v, srwTransitionMatrix G w u * srwTransitionMatrix G u z =
        walkDist G w 2 z - srwTransitionMatrix G w v * srwTransitionMatrix G v z := fun z ↦ by
    have h := Finset.add_sum_erase Finset.univ
      (fun u ↦ srwTransitionMatrix G w u * srwTransitionMatrix G u z) (Finset.mem_univ v)
    have h2 : ∑ u : V, srwTransitionMatrix G w u * srwTransitionMatrix G u z =
        walkDist G w 2 z := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, walkDist_succ_apply]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [walkDist_one_eq_srwTransitionMatrix]
    rw [h2] at h
    linarith
  have hstep2 : (srwHittingTime G) w v =
      (2 - srwTransitionMatrix G w v) +
        ∑ z ∈ Finset.univ.erase v,
          (walkDist G w 2 z - srwTransitionMatrix G w v * srwTransitionMatrix G v z) *
            srwHittingTime G z v := by
    have hexp : ∑ u ∈ Finset.univ.erase v, srwTransitionMatrix G w u * srwHittingTime G u v =
        (1 - srwTransitionMatrix G w v) +
          ∑ z : V, (walkDist G w 2 z - srwTransitionMatrix G w v * srwTransitionMatrix G v z) *
            srwHittingTime G z v := by
      calc ∑ u ∈ Finset.univ.erase v, srwTransitionMatrix G w u * srwHittingTime G u v
          = ∑ u ∈ Finset.univ.erase v,
              (srwTransitionMatrix G w u +
                ∑ z : V, srwTransitionMatrix G w u * srwTransitionMatrix G u z *
                  srwHittingTime G z v) := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            rw [srwHittingTime_eq_one_add_sum_mul hG (Finset.ne_of_mem_erase hu), mul_add, mul_one,
              Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun z _ ↦ (mul_assoc _ _ _).symm
        _ = (∑ u ∈ Finset.univ.erase v, srwTransitionMatrix G w u) +
              ∑ z : V, (∑ u ∈ Finset.univ.erase v,
                srwTransitionMatrix G w u * srwTransitionMatrix G u z) * srwHittingTime G z v := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]
            congr 1
            exact Finset.sum_congr rfl fun z _ ↦ (Finset.sum_mul _ _ _).symm
        _ = (1 - srwTransitionMatrix G w v) +
              ∑ z : V, (walkDist G w 2 z - srwTransitionMatrix G w v * srwTransitionMatrix G v z) *
                srwHittingTime G z v := by
            rw [hsum_w_erase]
            congr 1
            exact Finset.sum_congr rfl fun z _ ↦ by rw [hrow2_erase z]
    rw [hstep1, hexp, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      srwHittingTime_self, mul_zero, zero_add]
    ring
  -- Step 3: expand H_{zv} for z ≠ v
  let q : V → ℝ := fun z ↦ walkDist G w 2 z - srwTransitionMatrix G w v * srwTransitionMatrix G v z
  have hqv : q v = walkDist G w 2 v := by
    simp [q]
  have hq_sum : ∑ z : V, q z = 1 - srwTransitionMatrix G w v := by
    simp only [q]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_walkDist hdeg w 2,
      sum_srwTransitionMatrix (hdeg v), mul_one]
  have hq_erase : ∑ z ∈ Finset.univ.erase v, q z =
      1 - srwTransitionMatrix G w v - walkDist G w 2 v := by
    have h := Finset.add_sum_erase Finset.univ q (Finset.mem_univ v)
    rw [hq_sum, hqv] at h
    linarith
  have hq_step : ∀ a : V,
      ∑ z ∈ Finset.univ.erase v, q z * srwTransitionMatrix G z a =
        walkDist G w 3 a - srwTransitionMatrix G w v * walkDist G v 2 a -
          walkDist G w 2 v * neighborUniformDist G v a := fun a ↦ by
    have hfull : ∑ z : V, q z * srwTransitionMatrix G z a =
        walkDist G w 3 a - srwTransitionMatrix G w v * walkDist G v 2 a := by
      simp only [q]
      calc ∑ z : V, (walkDist G w 2 z - srwTransitionMatrix G w v * srwTransitionMatrix G v z) *
              srwTransitionMatrix G z a
          = (∑ z : V, walkDist G w 2 z * srwTransitionMatrix G z a) -
              srwTransitionMatrix G w v *
                ∑ z : V, srwTransitionMatrix G v z * srwTransitionMatrix G z a := by
            simp_rw [sub_mul, mul_assoc]
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = walkDist G w 3 a - srwTransitionMatrix G w v * walkDist G v 2 a := by
            rw [← (walkDist_succ_apply G) w 2 a]
            congr 2
            rw [show (2 : ℕ) = 1 + 1 from rfl, walkDist_succ_apply]
            exact Finset.sum_congr rfl fun z _ ↦ by rw [walkDist_one_eq_srwTransitionMatrix]
    have h := Finset.add_sum_erase Finset.univ
      (fun z ↦ q z * srwTransitionMatrix G z a) (Finset.mem_univ v)
    rw [hfull, hqv, ← neighborUniformDist_eq_srwTransitionMatrix] at h
    linarith
  have hstep3 : ∑ z ∈ Finset.univ.erase v, q z * srwHittingTime G z v =
      (1 - srwTransitionMatrix G w v - walkDist G w 2 v) +
        (measureHittingTime G (walkDist G w 3) v -
          srwTransitionMatrix G w v * measureHittingTime G (walkDist G v 2) v -
          walkDist G w 2 v * measureHittingTime G (neighborUniformDist G v) v) := by
    calc ∑ z ∈ Finset.univ.erase v, q z * srwHittingTime G z v
        = ∑ z ∈ Finset.univ.erase v,
            (q z + ∑ a : V, q z * srwTransitionMatrix G z a * srwHittingTime G a v) := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          rw [srwHittingTime_eq_one_add_sum_mul hG (Finset.ne_of_mem_erase hz), mul_add, mul_one,
            Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun a _ ↦ (mul_assoc _ _ _).symm
      _ = (∑ z ∈ Finset.univ.erase v, q z) +
            ∑ a : V, (∑ z ∈ Finset.univ.erase v, q z * srwTransitionMatrix G z a) *
              srwHittingTime G a v := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
      _ = (1 - srwTransitionMatrix G w v - walkDist G w 2 v) +
            ∑ a : V, (walkDist G w 3 a - srwTransitionMatrix G w v * walkDist G v 2 a -
              walkDist G w 2 v * neighborUniformDist G v a) * srwHittingTime G a v := by
          rw [hq_erase]
          congr 1
          exact Finset.sum_congr rfl fun a _ ↦ by rw [hq_step a]
      _ = (1 - srwTransitionMatrix G w v - walkDist G w 2 v) +
            (measureHittingTime G (walkDist G w 3) v -
              srwTransitionMatrix G w v * measureHittingTime G (walkDist G v 2) v -
              walkDist G w 2 v * measureHittingTime G (neighborUniformDist G v) v) := by
          congr 1
          calc ∑ a : V, (walkDist G w 3 a - srwTransitionMatrix G w v * walkDist G v 2 a -
                  walkDist G w 2 v * neighborUniformDist G v a) * srwHittingTime G a v
              = ∑ a : V, (walkDist G w 3 a * srwHittingTime G a v -
                  srwTransitionMatrix G w v * (walkDist G v 2 a * srwHittingTime G a v) -
                  walkDist G w 2 v * (neighborUniformDist G v a * srwHittingTime G a v)) :=
                Finset.sum_congr rfl fun a _ ↦ by ring
            _ = (∑ a : V, walkDist G w 3 a * srwHittingTime G a v) -
                  srwTransitionMatrix G w v * ∑ a : V, walkDist G v 2 a * srwHittingTime G a v -
                  walkDist G w 2 v * ∑ a : V, neighborUniformDist G v a * srwHittingTime G a v := by
                rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
                  ← Finset.mul_sum, ← Finset.mul_sum]
            _ = measureHittingTime G (walkDist G w 3) v -
                  srwTransitionMatrix G w v * measureHittingTime G (walkDist G v 2) v -
                  walkDist G w 2 v * measureHittingTime G (neighborUniformDist G v) v := by
                rw [measureHittingTime_def, measureHittingTime_def, measureHittingTime_def]
  change (srwHittingTime G) w v = (2 - srwTransitionMatrix G w v) +
      ∑ z ∈ Finset.univ.erase v, q z * srwHittingTime G z v at hstep2
  rw [hstep2, hstep3, hPwv]
  ring

/-- **Exact 3-step hitting-time identity for `w ∈ A`.** On a connected finite simple graph `G`,
if `G.Adj w v`, then
`H_{wv} = 3 + H_{μ_{w, 3}, v} + deg(w)⁻¹ * (-2 - H_{μ_{v, 2}, v}) - P²(w, v) * (2 |E| / deg(v))`.
-/
theorem srwHittingTime_eq_three_add_of_adj [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {w v : V} (hadj : G.Adj w v) :
    srwHittingTime G w v =
      3 + measureHittingTime G (walkDist G w 3) v +
        ((G.neighborSet w).ncard : ℝ)⁻¹ * (-2 - measureHittingTime G (walkDist G v 2) v) -
        walkDist G w 2 v * (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ)) := by
  let _ : Nontrivial V := ⟨⟨w, v, hadj.ne⟩⟩
  rw [srwHittingTime_eq_three_add_of_adj_aux hG hadj,
    measureHittingTime_neighborUniformDist hG v]
  ring

end HarmonicAndExactIdentities

/-! ### 4. Concrete Benchmark on `⊤ : SimpleGraph (Fin 3)` -/

section CompleteThreeBenchmark

private lemma ncard_neighborSet_top_fin_three (v : Fin 3) :
    ((⊤ : SimpleGraph (Fin 3)).neighborSet v).ncard = 2 := by
  classical
  rw [(⊤ : SimpleGraph (Fin 3)).ncard_neighborSet v]
  fin_cases v <;> decide

private lemma ncard_edgeSet_top_fin_three_bench :
    ((⊤ : SimpleGraph (Fin 3)).edgeSet).ncard = 3 := by
  classical
  rw [← Set.fintypeCard_eq_ncard, card_edgeSet, card_edgeFinset_top_eq_card_choose_two]
  decide

/-- Concrete benchmark on `K₃ = ⊤ : SimpleGraph (Fin 3)`: every pair of distinct vertices has
hitting time `2`, neighbor-average hitting time `2`, and satisfies the exact `3`-step identity. -/
theorem srwHittingTime_top_fin_three_benchmark :
    (srwHittingTime (⊤ : SimpleGraph (Fin 3))) 0 2 = 2 ∧
    (srwHittingTime (⊤ : SimpleGraph (Fin 3))) 1 2 = 2 ∧
    (measureHittingTime (⊤ : SimpleGraph (Fin 3)))
      ((neighborUniformDist (⊤ : SimpleGraph (Fin 3))) 2) 2 = 2 ∧
    (walkDist (⊤ : SimpleGraph (Fin 3))) 0 2 2 = 1 / 4 ∧
    (srwHittingTime (⊤ : SimpleGraph (Fin 3))) 0 2 =
      3 + (measureHittingTime (⊤ : SimpleGraph (Fin 3)))
          ((walkDist (⊤ : SimpleGraph (Fin 3))) 0 3) 2 +
        ((((⊤ : SimpleGraph (Fin 3)).neighborSet 0).ncard : ℝ)⁻¹ *
          (-2 - (measureHittingTime (⊤ : SimpleGraph (Fin 3)))
            ((walkDist (⊤ : SimpleGraph (Fin 3))) 2 2) 2)) -
        (walkDist (⊤ : SimpleGraph (Fin 3))) 0 2 2 *
          (2 * (((⊤ : SimpleGraph (Fin 3)).edgeSet).ncard : ℝ) /
            (((⊤ : SimpleGraph (Fin 3)).neighborSet 2).ncard : ℝ)) := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  have h02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have havg : (measureHittingTime (⊤ : SimpleGraph (Fin 3)))
      ((neighborUniformDist (⊤ : SimpleGraph (Fin 3))) 2) 2 = 2 := by
    rw [measureHittingTime_neighborUniformDist hconn 2,
      ncard_edgeSet_top_fin_three_bench, ncard_neighborSet_top_fin_three]
    norm_num
  have heq0 : (srwHittingTime (⊤ : SimpleGraph (Fin 3))) 0 2 =
      1 + (1 / 2 : ℝ) * (srwHittingTime (⊤ : SimpleGraph (Fin 3))) 1 2 := by
    have h := srwHittingTime_eq_one_add_sum_mul hconn (w := (0 : Fin 3)) (v := 2) (by decide)
    rw [Fin.sum_univ_three, srwTransitionMatrix_self, zero_mul, zero_add,
      srwTransitionMatrix_of_adj h01, srwTransitionMatrix_of_adj h02,
      srwHittingTime_self, mul_zero, add_zero, ncard_neighborSet_top_fin_three] at h
    linarith
  have heq1 : (srwHittingTime (⊤ : SimpleGraph (Fin 3))) 1 2 =
      1 + (1 / 2 : ℝ) * (srwHittingTime (⊤ : SimpleGraph (Fin 3))) 0 2 := by
    have h := srwHittingTime_eq_one_add_sum_mul hconn (w := (1 : Fin 3)) (v := 2) (by decide)
    rw [Fin.sum_univ_three, srwTransitionMatrix_of_adj h01.symm, srwTransitionMatrix_self,
      zero_mul, add_zero, srwTransitionMatrix_of_adj h12, srwHittingTime_self, mul_zero, add_zero,
      ncard_neighborSet_top_fin_three] at h
    linarith
  have hH02 : (srwHittingTime (⊤ : SimpleGraph (Fin 3))) 0 2 = 2 := by linarith
  have hH12 : (srwHittingTime (⊤ : SimpleGraph (Fin 3))) 1 2 = 2 := by linarith
  have hw2 : (walkDist (⊤ : SimpleGraph (Fin 3))) 0 2 2 = 1 / 4 := by
    rw [walkDist_succ_apply (G := (⊤ : SimpleGraph (Fin 3))) (w := 0) (k := 1) (u := 2),
      Fin.sum_univ_three]
    simp_rw [walkDist_one_eq_srwTransitionMatrix]
    rw [srwTransitionMatrix_self, zero_mul, zero_add,
      srwTransitionMatrix_of_adj h01, srwTransitionMatrix_of_adj h12,
      srwTransitionMatrix_self, mul_zero, add_zero,
      ncard_neighborSet_top_fin_three, ncard_neighborSet_top_fin_three]
    norm_num
  exact ⟨hH02, hH12, havg, hw2, srwHittingTime_eq_three_add_of_adj hconn h02⟩

end CompleteThreeBenchmark

end Papers.arxiv_2304_04289

end
