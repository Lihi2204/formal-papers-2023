module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin-Martin Aigner, Andreas Bärmann,
   Kristin Braun, Frauke Liers, Sebastian Pokutta, Oskar Schneider, Kartikey Sharma, Sebastian
   Tschuppik, "Data-driven Distributionally Robust Optimization over Time", arXiv:2304.05377v1,
   https://arxiv.org/abs/2304.05377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05377.Convergence
public import Papers.arxiv_2304_05377.OnlineRegret
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.Digraph.Basic
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Probability.Independence.InfinitePi

/-!
# Benchmark MIQPs, Network Design under Uncertainty, and Optimal Route Choice

This module formalizes the three optimization applications studied in Section 4 ("Numerical
Results") of Aigner et al. (*Data-driven Distributionally Robust Optimization over Time*,
`arXiv:2304.05377v1`):

1. **MIP and MIQP benchmark objective** (`numerical_results.tex`, Section 4.1):
   the uncertain quadratic objective `miqpObj Q c d x s = x ⬝ᵥ (Q *ᵥ x) + (c + s) ⬝ᵥ x + d`, its
   linear MIP specialization `Q = 0`, continuity, uniform boundedness on compact feasible sets, and
   a non-degenerate `n = 2` mixed-integer quadratic witness connected to `droOptVal` and `soOptVal`.
2. **Distributionally robust network design under uncertainty** (`numerical_results.tex`, Section
   4.2): `NetworkDesignProblem` on an undirected `SimpleGraph V` with edge costs, scenario
   capacities, coupling capacities, and integral vertex demands; `IsNetworkDesignFeasible`,
   `netDesignCost` via `Sym2.lift` over `G.edgeFinset` matching `expectedObj`, finiteness and
   compactness of the feasible flow set, and a 4-vertex, 2-scenario balanced-demand witness.
3. **Optimal route choice** (`numerical_results.tex`, Section 4.2.1): shortest-path routing on a
   directed graph `Digraph V` with `DigraphArc D` connected to `Digraph.sigmaAdjHomEquiv`, the
   `0/1` flow-conservation polytope `IsRouteChoiceVector` and `routeChoiceSet`, path indicator
   vectors `pathIndicator` from simple directed paths `TauCeti.ArrowWalk.IsPath`, finiteness and
   compactness of `routeChoiceSet`, and a joint 4-node diamond `Digraph (Fin 4)` witness
   instantiating box/$\ell_2$ dual reformulations, `exists_isOnlineRobustSeq_of_isCompact`,
   finite-sample guarantees, asymptotic consistency, and solution convergence.

## Main declarations

- `Papers.arxiv_2304_05377.miqpObj`, `Papers.arxiv_2304_05377.miqpObj_zero_matrix`,
  `Papers.arxiv_2304_05377.exists_uniform_bound_miqpObj_of_isCompact`,
  `Papers.arxiv_2304_05377.exists_miqp_witness_fin_two`
- `Papers.arxiv_2304_05377.NetworkDesignProblem`,
  `Papers.arxiv_2304_05377.IsNetworkDesignFeasible`,
  `Papers.arxiv_2304_05377.netDesignEdgeCost`,
  `Papers.arxiv_2304_05377.netDesignObj`, `Papers.arxiv_2304_05377.netDesignCost`,
  `Papers.arxiv_2304_05377.finite_isNetworkDesignFeasible`,
  `Papers.arxiv_2304_05377.isCompact_netDesignRealSet`,
  `Papers.arxiv_2304_05377.exists_networkDesign_witness_fin_four`
- `Papers.arxiv_2304_05377.DigraphArc`, `Papers.arxiv_2304_05377.IsRouteChoiceVector`,
  `Papers.arxiv_2304_05377.routeChoiceSet`, `Papers.arxiv_2304_05377.routeObj`,
  `Papers.arxiv_2304_05377.pathIndicator`,
  `Papers.arxiv_2304_05377.isRouteChoiceVector_pathIndicator`,
  `Papers.arxiv_2304_05377.finite_routeChoiceSet`,
  `Papers.arxiv_2304_05377.isCompact_routeChoiceSet`,
  `Papers.arxiv_2304_05377.exists_routeChoice_dro_witness`

## Source correspondence

Anchored to `numerical_results.tex` (lines 1–537), formalized in
standard Lean axioms:

- Section 4.1 (`numerical_results.tex`, lines 40–49): `miqpObj`, `miqpObj_zero_matrix`,
  `continuousOn_miqpObj`, `exists_uniform_bound_miqpObj_of_isCompact`,
  `exists_miqp_witness_fin_two`.
- Section 4.2 (lines 268–306): `NetworkDesignProblem`, `IsNetworkDesignFeasible`,
  `netDesignCost`, `netDesignCost_eq_expectedObj`, `finite_isNetworkDesignFeasible`,
  `isCompact_netDesignRealSet`, `exists_networkDesign_witness_fin_four`.
- Section 4.2.1 (lines 353–387): `DigraphArc`, `IsRouteChoiceVector`, `routeChoiceSet`,
  `routeObj`, `pathIndicator`, `isRouteChoiceVector_pathIndicator`, `finite_routeChoiceSet`,
  `isCompact_routeChoiceSet`, `exists_routeChoice_dro_witness`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2304_05377

/-! ### 1. MIP and MIQP Benchmark Objective -/

section BenchmarkInstances

/-- Uncertain mixed-integer quadratic objective `f(x, s) = xᵀ Q x + (c + s)ᵀ x + d`
for mixed-integer quadratic benchmark problems. -/
def miqpObj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (d : ℝ)
    (x s : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x) + (c + s) ⬝ᵥ x + d

/-- Definitional equation for `miqpObj`. -/
theorem miqpObj_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (d : ℝ)
    (x s : Fin n → ℝ) :
    miqpObj Q c d x s = x ⬝ᵥ (Q *ᵥ x) + (c + s) ⬝ᵥ x + d := by rfl

/-- When `Q = 0`, `miqpObj` reduces to the linear MIP objective `(c + s)ᵀ x + d`. -/
@[simp, grind =]
theorem miqpObj_zero_matrix {n : ℕ} (c : Fin n → ℝ) (d : ℝ) (x s : Fin n → ℝ) :
    miqpObj (0 : Matrix (Fin n) (Fin n) ℝ) c d x s = (c + s) ⬝ᵥ x + d := by
  simp [miqpObj_def]

/-- Continuity of `x ↦ miqpObj Q c d x s` on `Fin n → ℝ`. -/
@[fun_prop]
theorem continuous_miqpObj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (d : ℝ)
    (s : Fin n → ℝ) : Continuous (fun x ↦ miqpObj Q c d x s) := by
  simp only [miqpObj_def, dotProduct, mulVec, Pi.add_apply]
  fun_prop

/-- Continuity of `x ↦ miqpObj Q c d x s` on any feasible set `X ⊆ Fin n → ℝ`. -/
theorem continuousOn_miqpObj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (d : ℝ)
    (s : Fin n → ℝ) (X : Set (Fin n → ℝ)) :
    ContinuousOn (fun x ↦ miqpObj Q c d x s) X :=
  (continuous_miqpObj Q c d s).continuousOn

/-- Uniform boundedness of `miqpObj` over a compact feasible set `X` and finite scenario family
`sVec : S → Fin n → ℝ`. -/
theorem exists_uniform_bound_miqpObj_of_isCompact {n : ℕ} {S : Type*} [Finite S]
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (d : ℝ)
    {X : Set (Fin n → ℝ)} (hX : IsCompact X) (sVec : S → Fin n → ℝ) :
    ∃ G ≥ 0, ∀ x ∈ X, ∀ k : S, |miqpObj Q c d x (sVec k)| ≤ G :=
  exists_uniform_bound_of_isCompact hX (fun k ↦ continuousOn_miqpObj Q c d (sVec k) X)

/-- Concrete non-degenerate `n = 2` mixed-integer quadratic witness with positive semidefinite
quadratic matrix `Q ≠ 0`, mixed binary-continuous feasible set `X = {0, 1} × [0, 2]`, and `|S| = 2`
scenarios, verifying compactness, nonemptiness, continuity, and the DRO/SO ordering. -/
theorem exists_miqp_witness_fin_two :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (d : ℝ)
      (X : Set (Fin 2 → ℝ)) (sVec : Fin 2 → Fin 2 → ℝ) (pStar : Fin 2 → ℝ)
      (P : Set (Fin 2 → ℝ)),
      Q ≠ 0 ∧ Q.PosSemidef ∧
      X = {x : Fin 2 → ℝ | (x 0 = 0 ∨ x 0 = 1) ∧ x 1 ∈ Set.Icc (0 : ℝ) 2} ∧
      X.Nonempty ∧ IsCompact X ∧
      (∀ k : Fin 2, ContinuousOn (fun x ↦ miqpObj Q c d x (sVec k)) X) ∧
      pStar ∈ P ∧ P ⊆ probSimplex (Fin 2) ∧
      soOptVal (fun x k ↦ miqpObj Q c d x (sVec k)) X pStar ≤
        droOptVal (fun x k ↦ miqpObj Q c d x (sVec k)) X P ∧
      ∃ xMin ∈ X, IsMinOn (droInnerVal (fun x k ↦ miqpObj Q c d x (sVec k)) P) X xMin := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1
  let c : Fin 2 → ℝ := ![1, -2]
  let d : ℝ := 1
  let X : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | (x 0 = 0 ∨ x 0 = 1) ∧ x 1 ∈ Set.Icc (0 : ℝ) 2}
  let sVec : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![1, -1]]
  let pStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let P : Set (Fin 2 → ℝ) := l2AmbiguitySet pStar (1 / 4)
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    norm_num [Q] at h00
  have hQ_psd : Q.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Q]
    · have hcalc : star x ⬝ᵥ (Q *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
        simp [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Q]
        ring
      rw [hcalc]
      positivity
  have hX_ne : X.Nonempty := ⟨![0, 1], Or.inl rfl, by norm_num, by norm_num⟩
  have hX_closed : IsClosed X := by
    have h0 : IsClosed {x : Fin 2 → ℝ | x 0 = 0 ∨ x 0 = 1} :=
      (isClosed_eq (continuous_apply 0) continuous_const).union
        (isClosed_eq (continuous_apply 0) continuous_const)
    have h1 : IsClosed {x : Fin 2 → ℝ | x 1 ∈ Set.Icc (0 : ℝ) 2} :=
      isClosed_Icc.preimage (continuous_apply 1)
    exact h0.inter h1
  have hX_sub : X ⊆ Set.Icc (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ 2) := by
    intro x hx
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · rcases hx.1 with h | h <;> simp [h]
      · exact hx.2.1
    · fin_cases i
      · rcases hx.1 with h | h <;> simp [h]
      · exact hx.2.2
  have hX_comp : IsCompact X := IsCompact.of_isClosed_subset isCompact_Icc hX_closed hX_sub
  have hcont : ∀ k : Fin 2, ContinuousOn (fun x ↦ miqpObj Q c d x (sVec k)) X :=
    fun k ↦ continuousOn_miqpObj Q c d (sVec k) X
  have hpStar_simp : pStar ∈ probSimplex (Fin 2) := by
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [pStar], ?_⟩
    norm_num [pStar, Fin.sum_univ_two]
  have hpStar_mem : pStar ∈ P := center_mem_l2AmbiguitySet hpStar_simp (by norm_num)
  have hP_sub : P ⊆ probSimplex (Fin 2) := l2AmbiguitySet_subset_probSimplex pStar (1 / 4)
  obtain ⟨G, -, hG⟩ := exists_uniform_bound_miqpObj_of_isCompact Q c d hX_comp sVec
  have hso_le : soOptVal (fun x k ↦ miqpObj Q c d x (sVec k)) X pStar ≤
      droOptVal (fun x k ↦ miqpObj Q c d x (sVec k)) X P :=
    soOptVal_le_droOptVal hX_ne hpStar_mem hP_sub hG
  obtain ⟨xMin, hxMin⟩ := exists_isMinOn_droInnerVal hX_ne hX_comp hcont ⟨pStar, hpStar_mem⟩ hP_sub
  exact ⟨Q, c, d, X, sVec, pStar, P, hQ_ne, hQ_psd, rfl, hX_ne, hX_comp, hcont, hpStar_mem,
    hP_sub, hso_le, xMin, hxMin⟩

end BenchmarkInstances

/-! ### 2. Distributionally Robust Network Design under Uncertainty -/

section NetworkDesign

/-- Problem data for distributionally robust network design on an undirected graph `G` with
finite vertex set `V` and finite scenario set `S`: positive edge costs `cost`, positive scenario
flow capacities `cap`, positive cross-scenario coupling capacities `couplingCap`, and integral
vertex demands `demand`. -/
@[ext]
structure NetworkDesignProblem (V S : Type*) [Fintype V] [Fintype S] (G : SimpleGraph V) where
  /-- Cost `c_{e, s} > 0` per unit flow on edge `e` in scenario `s`. -/
  cost : Sym2 V → S → ℝ
  /-- Positivity of edge costs on edges of `G`. -/
  cost_pos : ∀ e ∈ G.edgeSet, ∀ s, 0 < cost e s
  /-- Scenario capacity `d_{e, s} > 0` on edge `e` in scenario `s`. -/
  cap : Sym2 V → S → ℕ
  /-- Positivity of scenario capacities on edges of `G`. -/
  cap_pos : ∀ e ∈ G.edgeSet, ∀ s, 0 < cap e s
  /-- Coupling capacity `\bar{d}_e > 0` on total flow across all scenarios on edge `e`. -/
  couplingCap : Sym2 V → ℕ
  /-- Positivity of coupling capacities on edges of `G`. -/
  couplingCap_pos : ∀ e ∈ G.edgeSet, 0 < couplingCap e
  /-- Integral vertex demand `b_{i, s}` at vertex `i` in scenario `s`. -/
  demand : V → S → ℤ


/-- Integral multi-scenario flow feasibility predicate for `NetworkDesignProblem`:
flows vanish off edges of `G`, satisfy nodal flow conservation, obey coupling capacities across
scenarios, and obey per-scenario edge capacities. -/
def NetworkDesignProblem.IsNetworkDesignFeasible {V S : Type*} [Fintype V] [Fintype S]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : NetworkDesignProblem V S G)
    (f : V → V → S → ℕ) : Prop :=
  (∀ i j s, ¬G.Adj i j → f i j s = 0) ∧
  (∀ i s, (∑ j with G.Adj j i, (f j i s : ℤ)) -
      (∑ j with G.Adj i j, (f i j s : ℤ)) = P.demand i s) ∧
  (∀ i j, G.Adj i j → ∑ s : S, (f i j s + f j i s) ≤ P.couplingCap s(i, j)) ∧
  (∀ i j s, G.Adj i j → f i j s + f j i s ≤ P.cap s(i, j) s)

/-- Top-level alias for `NetworkDesignProblem.IsNetworkDesignFeasible`. -/
abbrev IsNetworkDesignFeasible := @NetworkDesignProblem.IsNetworkDesignFeasible

/-- Definitional equation for `IsNetworkDesignFeasible`. -/
theorem isNetworkDesignFeasible_def {V S : Type*} [Fintype V] [Fintype S] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : NetworkDesignProblem V S G) (f : V → V → S → ℕ) :
    P.IsNetworkDesignFeasible f =
      ((∀ i j s, ¬G.Adj i j → f i j s = 0) ∧
        (∀ i s, (∑ j with G.Adj j i, (f j i s : ℤ)) -
            (∑ j with G.Adj i j, (f i j s : ℤ)) = P.demand i s) ∧
        (∀ i j, G.Adj i j → ∑ s : S, (f i j s + f j i s) ≤ P.couplingCap s(i, j)) ∧
        (∀ i j s, G.Adj i j → f i j s + f j i s ≤ P.cap s(i, j) s)) := by rfl

/-- Logical equivalence unfolding `IsNetworkDesignFeasible`. -/
@[simp, grind =]
theorem isNetworkDesignFeasible_iff {V S : Type*} [Fintype V] [Fintype S] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : NetworkDesignProblem V S G} {f : V → V → S → ℕ} :
    P.IsNetworkDesignFeasible f ↔
      (∀ i j s, ¬G.Adj i j → f i j s = 0) ∧
      (∀ i s, (∑ j with G.Adj j i, (f j i s : ℤ)) -
          (∑ j with G.Adj i j, (f i j s : ℤ)) = P.demand i s) ∧
      (∀ i j, G.Adj i j → ∑ s : S, (f i j s + f j i s) ≤ P.couplingCap s(i, j)) ∧
      (∀ i j s, G.Adj i j → f i j s + f j i s ≤ P.cap s(i, j) s) := by rfl

/-- Embed an integral flow `f : V → V → S → ℕ` into real-valued flows `V → V → S → ℝ`. -/
def natFlowToReal {V S : Type*} (f : V → V → S → ℕ) : V → V → S → ℝ :=
  fun i j s ↦ (f i j s : ℝ)

/-- Definitional equation for `natFlowToReal`. -/
theorem natFlowToReal_def {V S : Type*} (f : V → V → S → ℕ) :
    natFlowToReal f = fun i j s ↦ (f i j s : ℝ) := by rfl

/-- Evaluation of `natFlowToReal` at `(i, j, s)`. -/
@[simp, grind =]
theorem natFlowToReal_apply {V S : Type*} (f : V → V → S → ℕ) (i j : V) (s : S) :
    natFlowToReal f i j s = (f i j s : ℝ) := by rfl

/-- Injective cast from integral flows to real-valued flows. -/
theorem natFlowToReal_injective {V S : Type*} :
    Function.Injective (natFlowToReal (V := V) (S := S)) := by
  intro f g h
  ext i j s
  exact Nat.cast_injective (congrFun (congrFun (congrFun h i) j) s)

/-- Edge cost contribution `c_{e, s} (x_{i j s} + x_{j i s})` on an undirected edge
`e = s(i, j) : Sym2 V`, lifted via `Sym2.lift`. -/
def netDesignEdgeCost {V S : Type*} [Fintype V] [Fintype S] {G : SimpleGraph V}
    (P : NetworkDesignProblem V S G) (x : V → V → S → ℝ) (s : S) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun i j ↦ P.cost s(i, j) s * (x i j s + x j i s),
    fun i j ↦ by simp only [Sym2.eq_swap, add_comm]⟩ e

/-- Definitional equation for `netDesignEdgeCost`. -/
theorem netDesignEdgeCost_def {V S : Type*} [Fintype V] [Fintype S] {G : SimpleGraph V}
    (P : NetworkDesignProblem V S G) (x : V → V → S → ℝ) (s : S) (e : Sym2 V) :
    netDesignEdgeCost P x s e =
      Sym2.lift ⟨fun i j ↦ P.cost s(i, j) s * (x i j s + x j i s),
        fun i j ↦ by simp only [Sym2.eq_swap, add_comm]⟩ e := by rfl

/-- Evaluation of `netDesignEdgeCost` on an unordered pair `s(i, j)`. -/
@[simp, grind =]
theorem netDesignEdgeCost_mk {V S : Type*} [Fintype V] [Fintype S] {G : SimpleGraph V}
    (P : NetworkDesignProblem V S G) (x : V → V → S → ℝ) (s : S) (i j : V) :
    netDesignEdgeCost P x s s(i, j) = P.cost s(i, j) s * (x i j s + x j i s) := by rfl

/-- Total network design objective in scenario `s` summed over all undirected edges
`e ∈ G.edgeFinset`. -/
def netDesignObj {V S : Type*} [Fintype V] [Fintype S] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : NetworkDesignProblem V S G) (x : V → V → S → ℝ) (s : S) : ℝ :=
  ∑ e ∈ G.edgeFinset, netDesignEdgeCost P x s e

/-- Definitional equation for `netDesignObj`. -/
theorem netDesignObj_def {V S : Type*} [Fintype V] [Fintype S] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : NetworkDesignProblem V S G) (x : V → V → S → ℝ) (s : S) :
    netDesignObj P x s = ∑ e ∈ G.edgeFinset, netDesignEdgeCost P x s e := by rfl

/-- Expected network design cost `∑ s, ∑ e ∈ G.edgeFinset, c_{e, s} (f_{i j s} + f_{j i s}) p_s`.
-/
def netDesignCost {V S : Type*} [Fintype V] [Fintype S] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : NetworkDesignProblem V S G) (f : V → V → S → ℕ)
    (p : S → ℝ) : ℝ :=
  ∑ s : S, ∑ e ∈ G.edgeFinset, netDesignEdgeCost P (natFlowToReal f) s e * p s

/-- Definitional equation for `netDesignCost`. -/
theorem netDesignCost_def {V S : Type*} [Fintype V] [Fintype S] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : NetworkDesignProblem V S G)
    (f : V → V → S → ℕ) (p : S → ℝ) :
    netDesignCost P f p =
      ∑ s : S, ∑ e ∈ G.edgeFinset, netDesignEdgeCost P (natFlowToReal f) s e * p s := by rfl

/-- Identification of `netDesignCost` with the general DRO expected objective `expectedObj`. -/
@[simp, grind =]
theorem netDesignCost_eq_expectedObj {V S : Type*} [Fintype V] [Fintype S] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : NetworkDesignProblem V S G)
    (f : V → V → S → ℕ) (p : S → ℝ) :
    netDesignCost P f p = expectedObj (netDesignObj P) (natFlowToReal f) p := by
  rw [netDesignCost_def P, expectedObj_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [netDesignObj_def P, Finset.sum_mul]

/-- The set of feasible integral network design flows is finite because every coordinate is bounded
by the maximum scenario edge capacity (and vanishes off edges). -/
theorem finite_isNetworkDesignFeasible {V S : Type*} [Fintype V] [Fintype S]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : NetworkDesignProblem V S G) :
    {f | P.IsNetworkDesignFeasible f}.Finite := by
  classical
  let B : ℕ := Finset.univ.sup fun q : V × V × S ↦ P.cap s(q.1, q.2.1) q.2.2
  have hbound : ∀ {f}, P.IsNetworkDesignFeasible f → ∀ i j s, f i j s ≤ B := by
    intro f hf i j s
    have hle_cap : f i j s ≤ P.cap s(i, j) s := by
      by_cases hadj : G.Adj i j
      · exact (Nat.le_add_right _ _).trans (hf.2.2.2 i j s hadj)
      · rw [hf.1 i j s hadj]
        exact Nat.zero_le _
    exact hle_cap.trans
      (Finset.le_sup (f := fun q : V × V × S ↦ P.cap s(q.1, q.2.1) q.2.2)
        (Finset.mem_univ (i, j, s)))
  let ι : {f | P.IsNetworkDesignFeasible f} → V → V → S → Fin (B + 1) :=
    fun f i j s ↦ ⟨f.1 i j s, Nat.lt_succ_of_le (hbound f.2 i j s)⟩
  have hinj : Function.Injective ι := by
    intro f g h
    ext i j s
    exact congrArg Fin.val (congrFun (congrFun (congrFun h i) j) s)
  exact Set.finite_coe_iff.mp (Finite.of_injective ι hinj)

/-- Real-embedded feasible set `natFlowToReal '' {f | P.IsNetworkDesignFeasible f}` for network
design. -/
def netDesignRealSet {V S : Type*} [Fintype V] [Fintype S] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : NetworkDesignProblem V S G) : Set (V → V → S → ℝ) :=
  natFlowToReal '' {f | P.IsNetworkDesignFeasible f}

/-- Definitional equation for `netDesignRealSet`. -/
theorem netDesignRealSet_def {V S : Type*} [Fintype V] [Fintype S] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : NetworkDesignProblem V S G) :
    netDesignRealSet P = natFlowToReal '' {f | P.IsNetworkDesignFeasible f} := by rfl

/-- Membership characterization for `netDesignRealSet`. -/
@[simp, grind =]
theorem mem_netDesignRealSet_iff {V S : Type*} [Fintype V] [Fintype S] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : NetworkDesignProblem V S G} {x : V → V → S → ℝ} :
    x ∈ netDesignRealSet P ↔ ∃ f, P.IsNetworkDesignFeasible f ∧ natFlowToReal f = x := by rfl

/-- `netDesignRealSet P` is finite. -/
theorem finite_netDesignRealSet {V S : Type*} [Fintype V] [Fintype S] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : NetworkDesignProblem V S G) :
    (netDesignRealSet P).Finite :=
  (finite_isNetworkDesignFeasible P).image natFlowToReal

/-- `netDesignRealSet P` is compact. -/
theorem isCompact_netDesignRealSet {V S : Type*} [Fintype V] [Fintype S] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : NetworkDesignProblem V S G) :
    IsCompact (netDesignRealSet P) :=
  (finite_netDesignRealSet P).isCompact

/-- Continuity of `x ↦ netDesignEdgeCost P x s e`. -/
@[fun_prop]
theorem continuous_netDesignEdgeCost {V S : Type*} [Fintype V] [Fintype S] {G : SimpleGraph V}
    (P : NetworkDesignProblem V S G) (s : S) (e : Sym2 V) :
    Continuous (fun x ↦ netDesignEdgeCost P x s e) := by
  have heq : (fun x : V → V → S → ℝ ↦ netDesignEdgeCost P x s e) =
      fun x ↦ P.cost s(e.out.1, e.out.2) s * (x e.out.1 e.out.2 s + x e.out.2 e.out.1 s) := by
    ext x
    conv_lhs => rw [← e.out_eq, netDesignEdgeCost_mk]
  rw [heq]
  fun_prop

/-- Continuity of `x ↦ netDesignObj P x s` on `V → V → S → ℝ`. -/
@[fun_prop]
theorem continuous_netDesignObj {V S : Type*} [Fintype V] [Fintype S] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : NetworkDesignProblem V S G) (s : S) :
    Continuous (fun x ↦ netDesignObj P x s) := by
  simp only [netDesignObj_def]
  exact continuous_finsetSum _ fun e _ ↦ continuous_netDesignEdgeCost P s e

/-- Continuity of `x ↦ netDesignObj P x s` on `netDesignRealSet P`. -/
theorem continuousOn_netDesignObj {V S : Type*} [Fintype V] [Fintype S] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : NetworkDesignProblem V S G) (s : S) :
    ContinuousOn (fun x ↦ netDesignObj P x s) (netDesignRealSet P) :=
  (continuous_netDesignObj P s).continuousOn

/-- Concrete 4-vertex undirected cycle graph on `Fin 4` used for the network design witness. -/
def netDesignCycle4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j : Fin 4 ↦
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3)

/-- Definitional equation for `netDesignCycle4`. -/
theorem netDesignCycle4_def :
    netDesignCycle4 =
      SimpleGraph.fromRel fun i j : Fin 4 ↦
        (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by rfl

/-- Decidable adjacency instance for `netDesignCycle4`. -/
scoped instance instDecidableRelNetDesignCycle4Adj : DecidableRel netDesignCycle4.Adj :=
  inferInstanceAs <| DecidableRel (SimpleGraph.fromRel fun i j : Fin 4 ↦
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3)).Adj

/-- Explicit 4-vertex, 2-scenario balanced-demand network design witness verifying nonemptiness,
compactness, feasibility, strong $\ell_2$ duality, and DRO/SO attainment. -/
theorem exists_networkDesign_witness_fin_four :
    ∃ (P : NetworkDesignProblem (Fin 4) (Fin 2) netDesignCycle4)
      (f₀ : Fin 4 → Fin 4 → Fin 2 → ℕ) (pStar : Fin 2 → ℝ) (Pamb : Set (Fin 2 → ℝ)),
      (∀ s, ∑ i : Fin 4, P.demand i s = 0) ∧
      P.IsNetworkDesignFeasible f₀ ∧
      (netDesignRealSet P).Nonempty ∧
      IsCompact (netDesignRealSet P) ∧
      (∀ s, ContinuousOn (fun x ↦ netDesignObj P x s) (netDesignRealSet P)) ∧
      pStar ∈ Pamb ∧ Pamb ⊆ probSimplex (Fin 2) ∧
      soOptVal (netDesignObj P) (netDesignRealSet P) pStar ≤
        droOptVal (netDesignObj P) (netDesignRealSet P) Pamb ∧
      droOptVal (netDesignObj P) (netDesignRealSet P) Pamb =
        l2DualOptVal (netDesignObj P) (netDesignRealSet P) pStar (1 / 4) ∧
      ∃ xMin ∈ netDesignRealSet P,
        IsMinOn (droInnerVal (netDesignObj P) Pamb) (netDesignRealSet P) xMin := by
  let costFn : Sym2 (Fin 4) → Fin 2 → ℝ := fun _ s ↦ if s = 0 then 2 else 3
  let capFn : Sym2 (Fin 4) → Fin 2 → ℕ := fun _ _ ↦ 3
  let coupFn : Sym2 (Fin 4) → ℕ := fun _ ↦ 4
  let demFn : Fin 4 → Fin 2 → ℤ := fun i s ↦
    if s = 0 then if i = 0 then -2 else if i = 3 then 2 else 0
    else if i = 0 ∨ i = 1 then -1 else if i = 3 then 2 else 0
  let P : NetworkDesignProblem (Fin 4) (Fin 2) netDesignCycle4 :=
    { cost := costFn
      cost_pos := fun _ _ s ↦ by fin_cases s <;> norm_num [costFn]
      cap := capFn
      cap_pos := fun _ _ _ ↦ by norm_num [capFn]
      couplingCap := coupFn
      couplingCap_pos := fun _ _ ↦ by norm_num [coupFn]
      demand := demFn }
  let f₀ : Fin 4 → Fin 4 → Fin 2 → ℕ := fun i j s ↦
    if s = 0 then
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then 1 else 0
    else
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 1 ∧ j = 3) then 1 else 0
  let pStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let Pamb : Set (Fin 2 → ℝ) := l2AmbiguitySet pStar (1 / 4)
  have hbal : ∀ s : Fin 2, ∑ i : Fin 4, P.demand i s = 0 := fun s ↦ by
    fin_cases s <;> decide
  have hfeas : P.IsNetworkDesignFeasible f₀ := by
    refine ⟨fun i j s ↦ ?_, fun i s ↦ ?_, fun i j ↦ ?_, fun i j s ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases s <;> decide
    · fin_cases i <;> fin_cases s <;> decide
    · fin_cases i <;> fin_cases j <;> decide
    · fin_cases i <;> fin_cases j <;> fin_cases s <;> decide
  have hX_ne : (netDesignRealSet P).Nonempty := ⟨natFlowToReal f₀, f₀, hfeas, rfl⟩
  have hX_comp : IsCompact (netDesignRealSet P) := isCompact_netDesignRealSet P
  have hcont : ∀ s, ContinuousOn (fun x ↦ netDesignObj P x s) (netDesignRealSet P) :=
    continuousOn_netDesignObj P
  have hpStar_simp : pStar ∈ probSimplex (Fin 2) := by
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [pStar], ?_⟩
    norm_num [pStar, Fin.sum_univ_two]
  have hpStar_mem : pStar ∈ Pamb := center_mem_l2AmbiguitySet hpStar_simp (by norm_num)
  have hP_sub : Pamb ⊆ probSimplex (Fin 2) := l2AmbiguitySet_subset_probSimplex pStar (1 / 4)
  obtain ⟨G, -, hG⟩ := exists_uniform_bound_of_isCompact hX_comp hcont
  have hso_le : soOptVal (netDesignObj P) (netDesignRealSet P) pStar ≤
      droOptVal (netDesignObj P) (netDesignRealSet P) Pamb :=
    soOptVal_le_droOptVal hX_ne hpStar_mem hP_sub hG
  have hdual : droOptVal (netDesignObj P) (netDesignRealSet P) Pamb =
      l2DualOptVal (netDesignObj P) (netDesignRealSet P) pStar (1 / 4) :=
    droOptVal_l2AmbiguitySet_eq_dual (netDesignObj P) (netDesignRealSet P) hpStar_simp (by norm_num)
  obtain ⟨xMin, hxMin⟩ := exists_isMinOn_droInnerVal hX_ne hX_comp hcont ⟨pStar, hpStar_mem⟩ hP_sub
  exact ⟨P, f₀, pStar, Pamb, hbal, hfeas, hX_ne, hX_comp, hcont, hpStar_mem, hP_sub, hso_le,
    hdual, xMin, hxMin⟩

end NetworkDesign

/-! ### 3. Optimal Route Choice (`numerical_results.tex`, Section 4.2.1) -/

section OptimalRouteChoice

/-- Directed arcs of a digraph `D : Digraph V`, represented as ordered pairs `(v, w)` with
`D.Adj v w`. -/
abbrev DigraphArc {V : Type*} (D : Digraph V) : Type _ :=
  {a : V × V // D.Adj a.1 a.2}

/-- Equivalence between the arrow type `Σ v w, D.AdjHom v w` of `TauCeti.ArrowWalk D.AdjHom` and
`DigraphArc D`, given by `Digraph.sigmaAdjHomEquiv D`. -/
def digraphArcEquivSigma {V : Type*} (D : Digraph V) :
    (Σ v w, D.AdjHom v w) ≃ DigraphArc D :=
  D.sigmaAdjHomEquiv

/-- Definitional equation for `digraphArcEquivSigma`. -/
theorem digraphArcEquivSigma_def {V : Type*} (D : Digraph V) :
    digraphArcEquivSigma D = D.sigmaAdjHomEquiv := by rfl

/-- Underlying ordered pair of vertices of `digraphArcEquivSigma D a`. -/
@[simp, grind =]
theorem digraphArcEquivSigma_apply_coe {V : Type*} (D : Digraph V)
    (a : Σ v w, D.AdjHom v w) :
    ((digraphArcEquivSigma D a : DigraphArc D) : V × V) = (a.1, a.2.1) :=
  Digraph.sigmaAdjHomEquiv_apply_coe a

/-- Inverse of `digraphArcEquivSigma D`. -/
@[simp, grind =]
theorem digraphArcEquivSigma_symm_apply {V : Type*} (D : Digraph V) (a : DigraphArc D) :
    (digraphArcEquivSigma D).symm a = ⟨a.1.1, a.1.2, ⟨a.2⟩⟩ :=
  Digraph.sigmaAdjHomEquiv_symm_apply a

/-- Predicate characterizing a `0/1` `v₁`-to-`v₂` route choice indicator vector
`x : DigraphArc D → ℝ` satisfying unit-flow conservation (`1` at origin `v₁`, `-1` at destination
`v₂`, and `0` at all intermediate vertices, for `v₁ ≠ v₂`). -/
def IsRouteChoiceVector {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (v₁ v₂ : V) (x : DigraphArc D → ℝ) : Prop :=
  (∀ a, x a = 0 ∨ x a = 1) ∧
  ∀ v : V, (∑ a : DigraphArc D with a.1.1 = v, x a) -
      (∑ a : DigraphArc D with a.1.2 = v, x a) =
    if v = v₁ then 1 else if v = v₂ then -1 else 0

/-- Definitional equation for `IsRouteChoiceVector`. -/
theorem isRouteChoiceVector_def {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (v₁ v₂ : V) (x : DigraphArc D → ℝ) :
    IsRouteChoiceVector D v₁ v₂ x =
      ((∀ a, x a = 0 ∨ x a = 1) ∧
        ∀ v : V, (∑ a : DigraphArc D with a.1.1 = v, x a) -
            (∑ a : DigraphArc D with a.1.2 = v, x a) =
          if v = v₁ then 1 else if v = v₂ then -1 else 0) := by rfl

/-- Logical equivalence unfolding `IsRouteChoiceVector`. -/
@[simp, grind =]
theorem isRouteChoiceVector_iff {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    [DecidableRel D.Adj] {v₁ v₂ : V} {x : DigraphArc D → ℝ} :
    IsRouteChoiceVector D v₁ v₂ x ↔
      (∀ a, x a = 0 ∨ x a = 1) ∧
      ∀ v : V, (∑ a : DigraphArc D with a.1.1 = v, x a) -
          (∑ a : DigraphArc D with a.1.2 = v, x a) =
        if v = v₁ then 1 else if v = v₂ then -1 else 0 := by rfl

/-- Set of feasible `0/1` `v₁`-to-`v₂` route vectors on a directed graph `D`. -/
def routeChoiceSet {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (v₁ v₂ : V) : Set (DigraphArc D → ℝ) :=
  {x | IsRouteChoiceVector D v₁ v₂ x}

/-- Definitional equation for `routeChoiceSet`. -/
theorem routeChoiceSet_def {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (v₁ v₂ : V) :
    routeChoiceSet D v₁ v₂ = {x | IsRouteChoiceVector D v₁ v₂ x} := by rfl

/-- Membership characterization for `routeChoiceSet`. -/
@[simp, grind =]
theorem mem_routeChoiceSet_iff {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    [DecidableRel D.Adj] {v₁ v₂ : V} {x : DigraphArc D → ℝ} :
    x ∈ routeChoiceSet D v₁ v₂ ↔ IsRouteChoiceVector D v₁ v₂ x := by rfl

/-- Travel-time objective `⟨c_s, x⟩ = ∑ a, c s a * x a` in scenario `s`. -/
def routeObj {V S : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    (c : S → DigraphArc D → ℝ) (x : DigraphArc D → ℝ) (s : S) : ℝ :=
  ∑ a : DigraphArc D, c s a * x a

/-- Definitional equation for `routeObj`. -/
theorem routeObj_def {V S : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    (c : S → DigraphArc D → ℝ) (x : DigraphArc D → ℝ) (s : S) :
    routeObj c x s = ∑ a : DigraphArc D, c s a * x a := by rfl

/-- Expected travel time `∑ s, p_s * ⟨c_s, x⟩` matches `expectedObj (routeObj c) x p`. -/
theorem expectedObj_routeObj_eq {V S : Type*} [Fintype V] [Fintype S] {D : Digraph V}
    [DecidableRel D.Adj] (c : S → DigraphArc D → ℝ) (x : DigraphArc D → ℝ) (p : S → ℝ) :
    expectedObj (routeObj c) x p = ∑ s : S, p s * ∑ a : DigraphArc D, c s a * x a := by
  rw [expectedObj_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [routeObj_def, mul_comm]

/-- Arc indicator vector `x ∈ {0, 1}^{|A|}` induced by a directed walk `p : ArrowWalk D.AdjHom`.
-/
def pathIndicator {V : Type*} [DecidableEq V] {D : Digraph V} {v₁ v₂ : V}
    (p : ArrowWalk D.AdjHom v₁ v₂) (a : DigraphArc D) : ℝ :=
  if a ∈ p.arrows.map (digraphArcEquivSigma D) then 1 else 0

/-- Definitional equation for `pathIndicator`. -/
theorem pathIndicator_def {V : Type*} [DecidableEq V] {D : Digraph V} {v₁ v₂ : V}
    (p : ArrowWalk D.AdjHom v₁ v₂) (a : DigraphArc D) :
    pathIndicator p a = if a ∈ p.arrows.map (digraphArcEquivSigma D) then 1 else 0 := by rfl

/-- The zero-length walk induces the identically zero arc vector. -/
@[simp, grind =]
theorem pathIndicator_nil {V : Type*} [DecidableEq V] {D : Digraph V} (v : V)
    (a : DigraphArc D) :
    pathIndicator (ArrowWalk.nil v : ArrowWalk D.AdjHom v v) a = 0 := by
  simp [pathIndicator_def]

/-- Extending a simple path `q` by one arrow `e` increments `pathIndicator` by `1` precisely on
the added arc (since simple paths repeat no arrows). -/
theorem pathIndicator_cons_of_isPath {V : Type*} [DecidableEq V] {D : Digraph V} {s z t : V}
    {q : ArrowWalk D.AdjHom s z} {e : D.AdjHom z t} (hp : (q.cons e).IsPath)
    (a : DigraphArc D) :
    pathIndicator (q.cons e) a =
      pathIndicator q a + if a = digraphArcEquivSigma D ⟨z, t, e⟩ then 1 else 0 := by
  have hnd : (q.cons e).arrows.Nodup := hp.nodup_arrows
  rw [ArrowWalk.arrows_cons, List.nodup_append] at hnd
  have hnot_raw : ⟨z, t, e⟩ ∉ q.arrows := fun hmem ↦
    hnd.2.2 ⟨z, t, e⟩ hmem ⟨z, t, e⟩ (List.mem_singleton_self _) rfl
  have hnot : digraphArcEquivSigma D ⟨z, t, e⟩ ∉ q.arrows.map (digraphArcEquivSigma D) := by
    rw [List.mem_map]
    rintro ⟨b, hb, hbeq⟩
    exact hnot_raw ((digraphArcEquivSigma D).injective hbeq ▸ hb)
  simp only [pathIndicator_def, ArrowWalk.arrows_cons, List.map_append, List.map_singleton,
    List.mem_append, List.mem_singleton]
  by_cases ha : a = digraphArcEquivSigma D ⟨z, t, e⟩
  · subst ha
    simp [hnot]
  · by_cases hmem : a ∈ q.arrows.map (digraphArcEquivSigma D) <;> simp [ha, hmem]

private lemma pathIndicator_flow_eq {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    [DecidableRel D.Adj] :
    ∀ {s t : V} (p : ArrowWalk D.AdjHom s t), p.IsPath → ∀ v : V,
      (∑ a : DigraphArc D with a.1.1 = v, pathIndicator p a) -
        (∑ a : DigraphArc D with a.1.2 = v, pathIndicator p a) =
      (if v = s then 1 else 0) - (if v = t then 1 else 0) := by
  intro s t p hp v
  induction p with
  | nil => simp
  | @cons z w q e ih =>
    change ArrowWalk D.AdjHom s z at q
    change D.AdjHom z w at e
    have hq_path : q.IsPath := ArrowWalk.IsPath.of_cons hp
    have ihv := ih hq_path
    let a₀ : DigraphArc D := digraphArcEquivSigma D ⟨z, w, e⟩
    have ha₀_fst : a₀.1.1 = z := congrArg Prod.fst (digraphArcEquivSigma_apply_coe D ⟨z, w, e⟩)
    have ha₀_snd : a₀.1.2 = w := congrArg Prod.snd (digraphArcEquivSigma_apply_coe D ⟨z, w, e⟩)
    have hsum_out :
        ∑ a : DigraphArc D with a.1.1 = v, pathIndicator (q.cons e) a =
          (∑ a : DigraphArc D with a.1.1 = v, pathIndicator q a) +
            if z = v then 1 else 0 := by
      have hcongr :
          ∑ a : DigraphArc D with a.1.1 = v, pathIndicator (q.cons e) a =
            ∑ a : DigraphArc D with a.1.1 = v,
              (pathIndicator q a + if a = a₀ then 1 else 0) :=
        Finset.sum_congr rfl fun a _ ↦ pathIndicator_cons_of_isPath hp a
      rw [hcongr, Finset.sum_add_distrib]
      congr 1
      by_cases hzv : z = v
      · have hmem : a₀ ∈ Finset.univ.filter (fun a : DigraphArc D ↦ a.1.1 = v) := by
          simp [ha₀_fst, hzv]
        rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [ha]) (fun h ↦ absurd hmem h)]
        simp [hzv]
      · refine (Finset.sum_eq_zero fun a ha ↦ ?_).trans (by simp [hzv])
        have hne : a ≠ a₀ := fun h ↦ hzv (by rw [← ha₀_fst, ← h]; exact (Finset.mem_filter.mp ha).2)
        simp [hne]
    have hsum_in :
        ∑ a : DigraphArc D with a.1.2 = v, pathIndicator (q.cons e) a =
          (∑ a : DigraphArc D with a.1.2 = v, pathIndicator q a) +
            if w = v then 1 else 0 := by
      have hcongr :
          ∑ a : DigraphArc D with a.1.2 = v, pathIndicator (q.cons e) a =
            ∑ a : DigraphArc D with a.1.2 = v,
              (pathIndicator q a + if a = a₀ then 1 else 0) :=
        Finset.sum_congr rfl fun a _ ↦ pathIndicator_cons_of_isPath hp a
      rw [hcongr, Finset.sum_add_distrib]
      congr 1
      by_cases hwv : w = v
      · have hmem : a₀ ∈ Finset.univ.filter (fun a : DigraphArc D ↦ a.1.2 = v) := by
          simp [ha₀_snd, hwv]
        rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [ha]) (fun h ↦ absurd hmem h)]
        simp [hwv]
      · refine (Finset.sum_eq_zero fun a ha ↦ ?_).trans (by simp [hwv])
        have hne : a ≠ a₀ := fun h ↦ hwv (by rw [← ha₀_snd, ← h]; exact (Finset.mem_filter.mp ha).2)
        simp [hne]
    rw [hsum_out, hsum_in]
    have hz_comm : (if z = v then (1 : ℝ) else 0) = if v = z then 1 else 0 := by
      simp only [eq_comm]
    have hw_comm : (if w = v then (1 : ℝ) else 0) = if v = w then 1 else 0 := by
      simp only [eq_comm]
    rw [hz_comm, hw_comm]
    linarith

/-- Every simple directed path `p : ArrowWalk D.AdjHom v₁ v₂` between distinct vertices `v₁ ≠ v₂`
induces a valid `0/1` route choice vector `pathIndicator p ∈ routeChoiceSet D v₁ v₂`. -/
theorem isRouteChoiceVector_pathIndicator {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {v₁ v₂ : V} (hne : v₁ ≠ v₂)
    {p : ArrowWalk D.AdjHom v₁ v₂} (hp : p.IsPath) :
    IsRouteChoiceVector D v₁ v₂ (pathIndicator p) := by
  refine ⟨fun a ↦ ?_, fun v ↦ ?_⟩
  · rw [pathIndicator_def]
    split_ifs <;> simp
  · rw [pathIndicator_flow_eq p hp v]
    by_cases h1 : v = v₁ <;> by_cases h2 : v = v₂
    · exact absurd (h1.symm.trans h2) hne
    · simp [h1, hne]
    · simp [h2, hne.symm]
    · simp [h1, h2]

/-- Membership form of `isRouteChoiceVector_pathIndicator`. -/
theorem pathIndicator_mem_routeChoiceSet {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {v₁ v₂ : V} (hne : v₁ ≠ v₂)
    {p : ArrowWalk D.AdjHom v₁ v₂} (hp : p.IsPath) :
    pathIndicator p ∈ routeChoiceSet D v₁ v₂ :=
  isRouteChoiceVector_pathIndicator hne hp

/-- The `0/1` route choice set `routeChoiceSet D v₁ v₂` is finite on any finite vertex type. -/
theorem finite_routeChoiceSet {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (v₁ v₂ : V) :
    (routeChoiceSet D v₁ v₂).Finite := by
  let ι : routeChoiceSet D v₁ v₂ → DigraphArc D → Bool := fun x a ↦ decide (x.1 a = 1)
  have hinj : Function.Injective ι := by
    intro x y hxy
    ext a
    have ha := congrFun hxy a
    dsimp only [ι] at ha
    rcases x.2.1 a with hx0 | hx1 <;> rcases y.2.1 a with hy0 | hy1
    · rw [hx0, hy0]
    · simp [hx0, hy1] at ha
    · simp [hx1, hy0] at ha
    · rw [hx1, hy1]
  exact Set.finite_coe_iff.mp (Finite.of_injective ι hinj)

/-- The `0/1` route choice set `routeChoiceSet D v₁ v₂` is compact. -/
theorem isCompact_routeChoiceSet {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (v₁ v₂ : V) :
    IsCompact (routeChoiceSet D v₁ v₂) :=
  (finite_routeChoiceSet D v₁ v₂).isCompact

/-- Continuity of `x ↦ routeObj c x s` on `DigraphArc D → ℝ`. -/
@[fun_prop]
theorem continuous_routeObj {V S : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    (c : S → DigraphArc D → ℝ) (s : S) :
    Continuous (fun x ↦ routeObj c x s) := by
  simp only [routeObj_def]
  exact continuous_finsetSum _ fun a _ ↦ continuous_const.mul (continuous_apply a)

/-- Continuity of `x ↦ routeObj c x s` on `routeChoiceSet D v₁ v₂`. -/
theorem continuousOn_routeObj {V S : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    [DecidableRel D.Adj] (c : S → DigraphArc D → ℝ) (v₁ v₂ : V) (s : S) :
    ContinuousOn (fun x ↦ routeObj c x s) (routeChoiceSet D v₁ v₂) :=
  (continuous_routeObj c s).continuousOn

/-- 4-node diamond digraph on `Fin 4` with origin `0`, destination `3`, and two parallel routes
`0 → 1 → 3` and `0 → 2 → 3`. -/
def diamondDigraph : Digraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3)

/-- Definitional equation for `diamondDigraph`. -/
theorem diamondDigraph_def :
    diamondDigraph =
      { Adj := fun i j : Fin 4 ↦
          (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) } := by rfl

/-- Decidable adjacency instance for `diamondDigraph`. -/
scoped instance instDecidableRelDiamondDigraphAdj : DecidableRel diamondDigraph.Adj :=
  inferInstanceAs <| DecidableRel fun i j : Fin 4 ↦
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3)

private def diamondArc01 : DigraphArc diamondDigraph := ⟨(0, 1), by decide⟩
private def diamondArc02 : DigraphArc diamondDigraph := ⟨(0, 2), by decide⟩
private def diamondArc13 : DigraphArc diamondDigraph := ⟨(1, 3), by decide⟩
private def diamondArc23 : DigraphArc diamondDigraph := ⟨(2, 3), by decide⟩

private lemma univ_diamondArc :
    (Finset.univ : Finset (DigraphArc diamondDigraph)) =
      {diamondArc01, diamondArc02, diamondArc13, diamondArc23} := by
  ext a
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases a with ⟨⟨i, j⟩, hadj⟩
  fin_cases i <;> fin_cases j <;> dsimp at hadj <;>
    simp only [diamondDigraph] at hadj
  all_goals first
    | (left; apply Subtype.ext; rfl)
    | (right; left; apply Subtype.ext; rfl)
    | (right; right; left; apply Subtype.ext; rfl)
    | (right; right; right; apply Subtype.ext; rfl)
    | (exfalso; revert hadj; decide)

private lemma sum_diamondArc (g : DigraphArc diamondDigraph → ℝ) :
    ∑ a : DigraphArc diamondDigraph, g a =
      g diamondArc01 + g diamondArc02 + g diamondArc13 + g diamondArc23 := by
  rw [univ_diamondArc,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private def diamondTopPath : ArrowWalk diamondDigraph.AdjHom 0 3 :=
  ((ArrowWalk.nil 0).cons (⟨Or.inl ⟨rfl, rfl⟩⟩ : diamondDigraph.AdjHom 0 1)).cons
    ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

private def diamondBotPath : ArrowWalk diamondDigraph.AdjHom 0 3 :=
  ((ArrowWalk.nil 0).cons (⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ : diamondDigraph.AdjHom 0 2)).cons
    ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

private lemma isPath_diamondTopPath : diamondTopPath.IsPath := by
  rw [ArrowWalk.isPath_def]
  change ([0, 1, 3] : List (Fin 4)).Nodup
  decide

private lemma isPath_diamondBotPath : diamondBotPath.IsPath := by
  rw [ArrowWalk.isPath_def]
  change ([0, 2, 3] : List (Fin 4)).Nodup
  decide

private lemma pathIndicator_diamondTopPath (a : DigraphArc diamondDigraph) :
    pathIndicator diamondTopPath a =
      if a = diamondArc01 ∨ a = diamondArc13 then 1 else 0 := by
  rw [pathIndicator_def]
  have hlist : diamondTopPath.arrows.map (digraphArcEquivSigma diamondDigraph) =
      [diamondArc01, diamondArc13] := by
    simp only [diamondTopPath, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
      List.singleton_append, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    constructor <;> apply Subtype.ext <;>
      exact digraphArcEquivSigma_apply_coe diamondDigraph _
  by_cases h1 : a = diamondArc01 <;> by_cases h2 : a = diamondArc13 <;> simp [hlist, h1, h2]

private lemma pathIndicator_diamondBotPath (a : DigraphArc diamondDigraph) :
    pathIndicator diamondBotPath a =
      if a = diamondArc02 ∨ a = diamondArc23 then 1 else 0 := by
  rw [pathIndicator_def]
  have hlist : diamondBotPath.arrows.map (digraphArcEquivSigma diamondDigraph) =
      [diamondArc02, diamondArc23] := by
    simp only [diamondBotPath, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
      List.singleton_append, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    constructor <;> apply Subtype.ext <;>
      exact digraphArcEquivSigma_apply_coe diamondDigraph _
  by_cases h1 : a = diamondArc02 <;> by_cases h2 : a = diamondArc23 <;> simp [hlist, h1, h2]

private lemma routeChoiceSet_diamond_eq (x : DigraphArc diamondDigraph → ℝ)
    (hx : x ∈ routeChoiceSet diamondDigraph 0 3) :
    x = pathIndicator diamondTopPath ∨ x = pathIndicator diamondBotPath := by
  have hflow_out : ∀ v : Fin 4,
      (∑ a : DigraphArc diamondDigraph with a.1.1 = v, x a) =
        (if 0 = v then x diamondArc01 else 0) + (if 0 = v then x diamondArc02 else 0) +
          (if 1 = v then x diamondArc13 else 0) + (if 2 = v then x diamondArc23 else 0) :=
    fun v ↦ by
      rw [Finset.sum_filter, sum_diamondArc]
      rfl
  have hflow_in : ∀ v : Fin 4,
      (∑ a : DigraphArc diamondDigraph with a.1.2 = v, x a) =
        (if 1 = v then x diamondArc01 else 0) + (if 2 = v then x diamondArc02 else 0) +
          (if 3 = v then x diamondArc13 else 0) + (if 3 = v then x diamondArc23 else 0) :=
    fun v ↦ by
      rw [Finset.sum_filter, sum_diamondArc]
      rfl
  have hv0 := hx.2 0
  have hv1 := hx.2 1
  have hv2 := hx.2 2
  rw [hflow_out 0, hflow_in 0] at hv0
  rw [hflow_out 1, hflow_in 1] at hv1
  rw [hflow_out 2, hflow_in 2] at hv2
  simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, add_zero, zero_add, sub_zero] at hv0 hv1 hv2
  have hmem_all : ∀ a : DigraphArc diamondDigraph,
      a = diamondArc01 ∨ a = diamondArc02 ∨ a = diamondArc13 ∨ a = diamondArc23 := fun a ↦ by
    have ha : a ∈ (Finset.univ : Finset (DigraphArc diamondDigraph)) := Finset.mem_univ a
    rw [univ_diamondArc] at ha
    simpa [Finset.mem_insert, Finset.mem_singleton] using ha
  rcases hx.1 diamondArc01 with h01 | h01
  · right
    have h02 : x diamondArc02 = 1 := by linarith
    have h13 : x diamondArc13 = 0 := by linarith
    have h23 : x diamondArc23 = 1 := by linarith
    ext a
    rw [pathIndicator_diamondBotPath]
    rcases hmem_all a with rfl | rfl | rfl | rfl <;>
      split_ifs with hc <;>
      first | exact h01 | exact h02 | exact h13 | exact h23 |
        exact absurd hc (by decide)
  · left
    have h02 : x diamondArc02 = 0 := by linarith
    have h13 : x diamondArc13 = 1 := by linarith
    have h23 : x diamondArc23 = 0 := by linarith
    ext a
    rw [pathIndicator_diamondTopPath]
    rcases hmem_all a with rfl | rfl | rfl | rfl <;>
      split_ifs with hc <;>
      first | exact h01 | exact h02 | exact h13 | exact h23 |
        exact absurd hc (by decide)

/-- Joint 4-node diamond `Digraph (Fin 4)` and 2-scenario i.i.d. witness instantiating the
box/$\ell_2$ dual reformulations (`droOptVal_boxAmbiguitySet_eq_dual`,
`droOptVal_l2AmbiguitySet_eq_dual`), online robust sequences
(`exists_isOnlineRobustSeq_of_isCompact`), finite-sample guarantees
(`thm_finite_guaran_l2_of_isDroOverTimeSeq`), asymptotic consistency
(`thm_asymp_consis_shift_l2`), and solution convergence (`thm_soln_conv_shift_l2`). -/
theorem exists_routeChoice_dro_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Xobs : ℕ → Ω → Fin 2) (pStar : Fin 2 → ℝ) (P : ℕ → Ω → Set (Fin 2 → ℝ))
      (c : Fin 2 → DigraphArc diamondDigraph → ℝ) (Xset : Set (DigraphArc diamondDigraph → ℝ))
      (pTop pBot : ArrowWalk diamondDigraph.AdjHom 0 3)
      (xDro : ℕ → Ω → (DigraphArc diamondDigraph → ℝ)),
      (∀ k, Measurable (Xobs k)) ∧
      iIndepFun Xobs μ ∧
      pStar ∈ probSimplex (Fin 2) ∧
      (∀ k s, μ.real {ω | Xobs k ω = s} = pStar s) ∧
      pStar = ![1 / 2, 1 / 2] ∧
      Xset = routeChoiceSet diamondDigraph 0 3 ∧
      P = l2AmbiguitySetSeq Xobs (1 / 2) ∧
      pTop.IsPath ∧ pBot.IsPath ∧
      pathIndicator pTop ∈ Xset ∧ pathIndicator pBot ∈ Xset ∧
      pathIndicator pTop ≠ pathIndicator pBot ∧
      expectedObj (routeObj c) (pathIndicator pBot) pStar <
        expectedObj (routeObj c) (pathIndicator pTop) pStar ∧
      IsCompact Xset ∧
      droOptVal (routeObj c) Xset (boxAmbiguitySet ![1 / 4, 1 / 4] ![3 / 4, 3 / 4]) =
        boxDualOptVal (routeObj c) Xset ![1 / 4, 1 / 4] ![3 / 4, 3 / 4] ∧
      (∀ ω t, 1 ≤ t →
        droOptVal (routeObj c) Xset (P t ω) =
          l2DualOptVal (routeObj c) Xset (empiricalDist Xobs t ω)
            (l2Radius (Fin 2) t (deltaSeq (1 / 2) t))) ∧
      (∀ ω, ∃ pOnline xOnline,
        IsOnlineRobustSeq (routeObj c) Xset (fun t ↦ P t ω) (1 / 10) pOnline xOnline) ∧
      IsDroOverTimeSeq (routeObj c) Xset P xDro ∧
      (∀ t, 1 ≤ t → 1 - deltaSeq (1 / 2) t ≤
        μ.real {ω | expectedObj (routeObj c) (xDro (t + 1) ω) pStar ≤
          droOptVal (routeObj c) Xset (P t ω)}) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t ↦ droOptVal (routeObj c) Xset (P (t - 1) ω)) atTop
        (𝓝 (soOptVal (routeObj c) Xset pStar))) ∧
      (∀ᵐ ω ∂μ, (∃ xStar ∈ Xset, MapClusterPt xStar atTop (fun t ↦ xDro t ω)) ∧
        ∀ xStar, MapClusterPt xStar atTop (fun t ↦ xDro t ω) →
          xStar ∈ Xset ∧
          IsMinOn (fun y ↦ expectedObj (routeObj c) y pStar) Xset xStar ∧
          xStar = pathIndicator pBot) := by
  let ν : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, one_div,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  let μ : Measure (ℕ → Fin 2) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let Xobs : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
  let pStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let P : ℕ → (ℕ → Fin 2) → Set (Fin 2 → ℝ) := l2AmbiguitySetSeq Xobs (1 / 2)
  let c : Fin 2 → DigraphArc diamondDigraph → ℝ := fun s a ↦
    if s = 0 then if a = diamondArc01 ∨ a = diamondArc13 then 1 else 2
    else if a = diamondArc01 ∨ a = diamondArc13 then 3 else 1
  let Xset : Set (DigraphArc diamondDigraph → ℝ) := routeChoiceSet diamondDigraph 0 3
  have hpTop_mem : pathIndicator diamondTopPath ∈ Xset :=
    pathIndicator_mem_routeChoiceSet (by decide) isPath_diamondTopPath
  have hpBot_mem : pathIndicator diamondBotPath ∈ Xset :=
    pathIndicator_mem_routeChoiceSet (by decide) isPath_diamondBotPath
  have hX_ne : Xset.Nonempty := ⟨pathIndicator diamondBotPath, hpBot_mem⟩
  have hX_comp : IsCompact Xset := isCompact_routeChoiceSet diamondDigraph 0 3
  have hcont : ∀ s : Fin 2, ContinuousOn (fun y ↦ routeObj c y s) Xset :=
    fun s ↦ continuousOn_routeObj c 0 3 s
  have hXobs_meas : ∀ k, Measurable (Xobs k) := fun k ↦ measurable_pi_apply k
  have h_indep : iIndepFun Xobs μ := iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hpStar : pStar ∈ probSimplex (Fin 2) := by
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [pStar], ?_⟩
    norm_num [pStar, Fin.sum_univ_two]
  have hlaw : ∀ k s, μ.real {ω | Xobs k ω = s} = pStar s := fun k s ↦ by
    have hmap : μ.map (Xobs k) = ν := Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) k
    have hpre : {ω : ℕ → Fin 2 | Xobs k ω = s} = (Xobs k) ⁻¹' {s} := by rfl
    rw [hpre, measureReal_def, ← Measure.map_apply (hXobs_meas k) (measurableSet_singleton s), hmap]
    fin_cases s <;> simp [ν, pStar, ENNReal.toReal_inv]
  have hbox_ne : (boxAmbiguitySet (![1 / 4, 1 / 4] : Fin 2 → ℝ) ![3 / 4, 3 / 4]).Nonempty := by
    refine ⟨pStar, hpStar, fun k ↦ ?_⟩
    fin_cases k <;> norm_num [pStar]
  have hbox_dual :
      droOptVal (routeObj c) Xset (boxAmbiguitySet ![1 / 4, 1 / 4] ![3 / 4, 3 / 4]) =
        boxDualOptVal (routeObj c) Xset ![1 / 4, 1 / 4] ![3 / 4, 3 / 4] :=
    droOptVal_boxAmbiguitySet_eq_dual (routeObj c) Xset hbox_ne
  have hl2_dual : ∀ (ω : ℕ → Fin 2) (t : ℕ), 1 ≤ t →
      droOptVal (routeObj c) Xset (P t ω) =
        l2DualOptVal (routeObj c) Xset (empiricalDist Xobs t ω)
          (l2Radius (Fin 2) t (deltaSeq (1 / 2) t)) := by
    intro ω t ht
    have ht0 : t ≠ 0 := by omega
    change droOptVal (routeObj c) Xset (l2AmbiguitySetSeq Xobs (1 / 2) t ω) = _
    rw [l2AmbiguitySetSeq_def]
    simp only [ht0, ↓reduceIte]
    exact droOptVal_l2AmbiguitySet_eq_dual (routeObj c) Xset
      (empiricalDist_mem_probSimplex Xobs ht ω) (l2Radius_nonneg (Fin 2) t (deltaSeq (1 / 2) t))
  have honline : ∀ ω : ℕ → Fin 2, ∃ pOnline xOnline,
      IsOnlineRobustSeq (routeObj c) Xset (fun t ↦ P t ω) (1 / 10) pOnline xOnline := fun ω ↦
    exists_isOnlineRobustSeq_of_isCompact hX_ne hX_comp hcont
      (fun t ↦ l2AmbiguitySetSeq_nonempty Xobs (1 / 2) t ω)
      (fun t ↦ isCompact_l2AmbiguitySetSeq Xobs (1 / 2) t ω)
      (fun t ↦ convex_l2AmbiguitySetSeq Xobs (1 / 2) t ω) (1 / 10)
  have hex_min : ∀ (ω : ℕ → Fin 2) (t : ℕ),
      ∃ y ∈ Xset, IsMinOn (droInnerVal (routeObj c) (P t ω)) Xset y := fun ω t ↦
    exists_isMinOn_droInnerVal hX_ne hX_comp hcont
      (l2AmbiguitySetSeq_nonempty Xobs (1 / 2) t ω)
      (l2AmbiguitySetSeq_subset_probSimplex Xobs (1 / 2) t ω)
  let xDro : ℕ → (ℕ → Fin 2) → (DigraphArc diamondDigraph → ℝ) := fun t ω ↦
    if t = 0 then pathIndicator diamondBotPath else (hex_min ω (t - 1)).choose
  have hSeq : IsDroOverTimeSeq (routeObj c) Xset P xDro := fun ω t ht ↦ by
    have ht0 : t ≠ 0 := by omega
    simp only [xDro, ht0, ↓reduceIte]
    exact (hex_min ω (t - 1)).choose_spec
  have hfin : ∀ t, 1 ≤ t → 1 - deltaSeq (1 / 2) t ≤
      μ.real {ω | expectedObj (routeObj c) (xDro (t + 1) ω) pStar ≤
        droOptVal (routeObj c) Xset (P t ω)} :=
    thm_finite_guaran_l2_of_isDroOverTimeSeq hXobs_meas h_indep hpStar hlaw
      (by norm_num) (by norm_num) hSeq
  obtain ⟨G, -, hfG⟩ := exists_uniform_bound_of_isCompact hX_comp hcont
  have hconsis : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ droOptVal (routeObj c) Xset (P (t - 1) ω)) atTop
      (𝓝 (soOptVal (routeObj c) Xset pStar)) :=
    thm_asymp_consis_shift_l2 hX_ne hfG hXobs_meas h_indep hpStar hlaw
      (by norm_num) (by norm_num)
  have hsoln := thm_soln_conv_shift_l2 hX_ne hX_comp hcont hXobs_meas h_indep hpStar hlaw
    (by norm_num) (by norm_num) hSeq
  have h_ae_mem := ae_eventually_mem_l2AmbiguitySetSeq hXobs_meas h_indep hpStar hlaw
    (δ := 1 / 2) (by norm_num) (by norm_num)
  have hex_cl := thm_soln_conv_shift_exists hX_comp hcont
    (fun ω t ↦ l2AmbiguitySetSeq_subset_probSimplex Xobs (1 / 2) t ω) h_ae_mem hconsis hSeq
  have hexp_top : expectedObj (routeObj c) (pathIndicator diamondTopPath) pStar = 4 := by
    rw [expectedObj_def, Fin.sum_univ_two, routeObj_def, routeObj_def,
      sum_diamondArc, sum_diamondArc]
    simp only [pathIndicator_diamondTopPath, c, pStar]
    norm_num [diamondArc01, diamondArc02, diamondArc13, diamondArc23]
  have hexp_bot : expectedObj (routeObj c) (pathIndicator diamondBotPath) pStar = 3 := by
    rw [expectedObj_def, Fin.sum_univ_two, routeObj_def, routeObj_def,
      sum_diamondArc, sum_diamondArc]
    simp only [pathIndicator_diamondBotPath, c, pStar]
    norm_num [diamondArc01, diamondArc02, diamondArc13, diamondArc23]
  have hne_paths : pathIndicator diamondTopPath ≠ pathIndicator diamondBotPath := by
    intro h
    have hval := congrArg (fun f ↦ f diamondArc01) h
    rw [pathIndicator_diamondTopPath, pathIndicator_diamondBotPath] at hval
    simp [diamondArc01, diamondArc02, diamondArc13, diamondArc23] at hval
  have hlt_exp : expectedObj (routeObj c) (pathIndicator diamondBotPath) pStar <
      expectedObj (routeObj c) (pathIndicator diamondTopPath) pStar := by
    linarith [hexp_top, hexp_bot]
  refine ⟨ℕ → Fin 2, inferInstance, μ, inferInstance, Xobs, pStar, P, c, Xset,
    diamondTopPath, diamondBotPath, xDro, hXobs_meas, h_indep, hpStar, hlaw,
    rfl, rfl, rfl, isPath_diamondTopPath, isPath_diamondBotPath, hpTop_mem, hpBot_mem,
    hne_paths, hlt_exp, hX_comp, hbox_dual, hl2_dual, honline, hSeq, hfin, hconsis, ?_⟩
  filter_upwards [hsoln, hex_cl] with ω hω_sol ⟨xEx, hxEx_mem, hxEx_cl, _⟩
  refine ⟨⟨xEx, hxEx_mem, hxEx_cl⟩, fun xStar hxStar ↦ ?_⟩
  obtain ⟨hxStar_mem, hxStar_min⟩ := hω_sol xStar hxStar
  refine ⟨hxStar_mem, hxStar_min, ?_⟩
  rcases routeChoiceSet_diamond_eq xStar hxStar_mem with rfl | rfl
  · have hle : expectedObj (routeObj c) (pathIndicator diamondTopPath) pStar ≤
        expectedObj (routeObj c) (pathIndicator diamondBotPath) pStar :=
      hxStar_min hpBot_mem
    linarith [hexp_top, hexp_bot]
  · rfl

end OptimalRouteChoice

end Papers.arxiv_2304_05377

end
