module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis D. Leonidas, Alexander Dukakis,
   Benjamin Tan, Dimitris G. Angelakis, "Qubit efficient quantum algorithms for the vehicle
   routing problem on NISQ processors", arXiv:2306.08507, https://arxiv.org/abs/2306.08507.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vehicle Routing Problem with Time Windows (VRPTW) and QUBO Reduction

Formalizes Section 2 (`sec:VRPTW`, Eqs. (1)–(2)) and Section 6.1 (`sec:instancegeneration`,
Eqs. (11)–(14)) of Leonidas, Dukakis, Tan, and Angelakis, *"Qubit efficient quantum algorithms for
the vehicle routing problem on NISQ processors"* (`arXiv:2306.08507`).

## Main definitions

* `Papers.arxiv_2306_08507.VRPTWInstance`: directed customer-and-depot network (`Digraph`) with
  arc costs, travel times, and customer time windows `[aᵢ, bᵢ]` (depot `none` has `[0, +∞)`).
* `Papers.arxiv_2306_08507.IsValidRoute`, `routeCost`, `nodeIncidence`, `incidenceMatrix`:
  route validity under directed arcs and recursive arrival times
  `T_{i_{p+1}} = max(a_{i_{p+1}}, T_{i_p} + t_{i_p, i_{p+1}})`, route cost `c_r`, and incidence
  matrix `δ_{i,r}`.
* `Papers.arxiv_2306_08507.SimpleCustomerRoute`: nonempty duplicate-free customer sequences on
  `Fin N` corresponding to simple depot-to-depot routes on a complete network.
* `Papers.arxiv_2306_08507.vrptwCost`, `IsVRPTWFeasible`, `IsVRPTWOptimal`: route-based VRPTW
  objective and exact-cover constraints.
* `Papers.arxiv_2306_08507.quboCost`, `IsQUBOMinimizer`, `vrptwPenalizedCost`,
  `vrptwQuboMatrix`: unconstrained QUBO objective `xᵀ A x` and penalized VRPTW QUBO matrix
  `A = diag(c) + ρ δᵀ δ - diag(2 ρ 1ᵀ δ)`.

## Main results

* `Papers.arxiv_2306_08507.depot_incidence_eq_one` and `sum_depot_incidence_eq_card_selected`:
  every valid route visits the depot (`δ_{0,r} = 1`), so `∑_r δ_{0,r} x_r` counts selected routes.
* `Papers.arxiv_2306_08507.card_simpleCustomerRoute_eq`: exact combinatorial route count
  `R_max = ∑_{i=1}^N N! / (N - i)!` on a fully connected `N`-customer network (`main.tex:366`).
* `Papers.arxiv_2306_08507.vrptwQuboMatrix_isSymm`: symmetry of the VRPTW QUBO matrix.
* `Papers.arxiv_2306_08507.vrptwPenalizedCost_expanded`, `vrptwPenalizedCost_matrixForm`,
  `vrptwPenalizedCost_eq_quboCost_add`: exact algebraic expansion, matrix-vector form, and QUBO
  reduction `F(x) = xᵀ A x + ρ N` (`main.tex:378-399`).
* `Papers.arxiv_2306_08507.vrptw_feasible_diameter_le`, `vrptw_spectral_gap`,
  `vrptw_qubo_min_of_ge_sum_abs`, `vrptw_qubo_minimizer_iff_of_gt_sum_abs`: feasible-infeasible
  spectral separation (`main.tex:527`) and exact penalty equivalence for `ρ ≥ ∑ |c_r|` (every
  VRPTW optimum is a QUBO minimizer) and `ρ > ∑ |c_r|` (exact bijection of global minimizers).
* `Papers.arxiv_2306_08507.vrptw_penalty_equality_infeasible_tie`: sharpness witness at
  `ρ = ∑ |c_r|` where an infeasible assignment ties the unique feasible optimum.
-/

public section

namespace Papers.arxiv_2306_08507

open Finset Matrix Cslib.BitString

/-! ### Section 2: VRPTW Instance, Routes, and Time Windows -/

/-- A Vehicle Routing Problem with Time Windows (VRPTW) instance (`main.tex:94-112`) on customer
type `Cust`, where `none : Option Cust` is the depot node `d` with time window `[0, +∞)` and
`some i` is customer node `i` with time window `[earliest i, latest i]`. -/
@[ext]
structure VRPTWInstance (Cust : Type*) where
  /-- Directed network of valid arcs `(u, v) ∈ E` on `Option Cust`. -/
  graph : Digraph (Option Cust)
  /-- Cost `c_{uv}` of traversing directed arc `(u, v)`. -/
  arcCost : Option Cust → Option Cust → ℝ
  /-- Travel time `t_{uv}` along directed arc `(u, v)`. -/
  travelTime : Option Cust → Option Cust → ℝ
  /-- Lower endpoint `a_i` of customer `i`'s service time window. -/
  earliest : Cust → ℝ
  /-- Upper endpoint `b_i` of customer `i`'s service time window. -/
  latest : Cust → ℝ

section Routes

variable {Cust : Type*}

/-- Lower time-window bound of a network node (`0` at the depot `none`, `earliest i` at customer
`some i`; `main.tex:100-101`). -/
def nodeEarliest (I : VRPTWInstance Cust) : Option Cust → ℝ
  | none => 0
  | some i => I.earliest i

@[simp]
theorem nodeEarliest_none (I : VRPTWInstance Cust) : nodeEarliest I none = 0 := by
  rfl

@[simp]
theorem nodeEarliest_some (I : VRPTWInstance Cust) (i : Cust) :
    nodeEarliest I (some i) = I.earliest i := by
  rfl

/-- Upper time-window condition at a network node: unconstrained (`+∞`) at the depot `none`,
and `t ≤ b_i` at customer `some i` (`main.tex:101, 109`). -/
def withinUpperWindow (I : VRPTWInstance Cust) (t : ℝ) : Option Cust → Prop
  | none => True
  | some i => t ≤ I.latest i

@[simp]
theorem withinUpperWindow_none (I : VRPTWInstance Cust) (t : ℝ) :
    withinUpperWindow I t none ↔ True := by
  rfl

@[simp]
theorem withinUpperWindow_some (I : VRPTWInstance Cust) (t : ℝ) (i : Cust) :
    withinUpperWindow I t (some i) ↔ t ≤ I.latest i := by
  rfl

/-- Effective arrival time `T_{i_{p+1}} = max(a_{i_{p+1}}, T_{i_p} + t_{i_p, i_{p+1}})`
(`main.tex:101`). -/
def stepArrival (I : VRPTWInstance Cust) (t : ℝ) (u v : Option Cust) : ℝ :=
  max (nodeEarliest I v) (t + I.travelTime u v)

/-- Recursive time-window feasibility starting at node `u` with arrival time `t` and following
the remaining node sequence `rest` (`main.tex:101, 109`). -/
def respectsTimeWindowsAux (I : VRPTWInstance Cust) :
    ℝ → Option Cust → List (Option Cust) → Prop
  | t, u, [] => withinUpperWindow I t u
  | t, u, v :: rest =>
      withinUpperWindow I t u ∧ respectsTimeWindowsAux I (stepArrival I t u v) v rest

@[simp]
theorem respectsTimeWindowsAux_nil (I : VRPTWInstance Cust) (t : ℝ) (u : Option Cust) :
    respectsTimeWindowsAux I t u [] ↔ withinUpperWindow I t u := by
  rfl

@[simp]
theorem respectsTimeWindowsAux_cons (I : VRPTWInstance Cust) (t : ℝ)
    (u v : Option Cust) (rest : List (Option Cust)) :
    respectsTimeWindowsAux I t u (v :: rest) ↔
      withinUpperWindow I t u ∧ respectsTimeWindowsAux I (stepArrival I t u v) v rest := by
  rfl

/-- A route `r = (i_1, ..., i_P)` is valid (`main.tex:105-110`) if `P ≥ 2`, it starts and ends
at the depot (`i_1 = i_P = d`), every consecutive pair `(i_p, i_{p+1})` is a directed arc in
`I.graph`, and every arrival time `T_{i_p}` satisfies `T_{i_p} ≤ b_{i_p}`. -/
def IsValidRoute (I : VRPTWInstance Cust) (r : List (Option Cust)) : Prop :=
  2 ≤ r.length ∧
    r.head? = some none ∧
    r.getLast? = some none ∧
    r.IsChain I.graph.Adj ∧
    match r with
    | [] => False
    | u :: rest => respectsTimeWindowsAux I 0 u rest

theorem isValidRoute_iff (I : VRPTWInstance Cust) (r : List (Option Cust)) :
    IsValidRoute I r ↔
      2 ≤ r.length ∧
        r.head? = some none ∧
        r.getLast? = some none ∧
        r.IsChain I.graph.Adj ∧
        match r with
        | [] => False
        | u :: rest => respectsTimeWindowsAux I 0 u rest :=
  Iff.rfl

theorem stepArrival_eq (I : VRPTWInstance Cust) (t : ℝ) (u v : Option Cust) :
    stepArrival I t u v = max (nodeEarliest I v) (t + I.travelTime u v) := by
  rfl

/-- Total route cost `c_r = ∑_{p=1}^{P-1} c_{i_p, i_{p+1}}` (`main.tex:111`). -/
def routeCost (I : VRPTWInstance Cust) : List (Option Cust) → ℝ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => I.arcCost u v + routeCost I (v :: rest)

@[simp]
theorem routeCost_nil (I : VRPTWInstance Cust) : routeCost I [] = 0 := by
  rfl

@[simp]
theorem routeCost_singleton (I : VRPTWInstance Cust) (u : Option Cust) :
    routeCost I [u] = 0 := by
  rfl

@[simp]
theorem routeCost_cons_cons (I : VRPTWInstance Cust) (u v : Option Cust)
    (rest : List (Option Cust)) :
    routeCost I (u :: v :: rest) = I.arcCost u v + routeCost I (v :: rest) := by
  rfl

/-- Node-route incidence indicator `δ_{v,r}` (`1` if `v ∈ r`, `0` otherwise; `main.tex:112`). -/
noncomputable def nodeIncidence (v : Option Cust) (r : List (Option Cust)) : ℝ := by
  classical
  exact if v ∈ r then 1 else 0

/-- Customer-route incidence matrix `δ_{i,r}` for a family of candidate routes
(`main.tex:112, 120`). -/
noncomputable def incidenceMatrix {R : Type*} (routes : R → List (Option Cust)) :
    Matrix Cust R ℝ :=
  fun i r => nodeIncidence (some i) (routes r)

theorem nodeIncidence_eq_ite [DecidableEq Cust] (v : Option Cust) (r : List (Option Cust)) :
    nodeIncidence v r = if v ∈ r then 1 else 0 := by
  classical
  unfold nodeIncidence
  split_ifs <;> rfl

theorem incidenceMatrix_apply {R : Type*} (routes : R → List (Option Cust))
    (i : Cust) (r : R) :
    incidenceMatrix routes i r = nodeIncidence (some i) (routes r) := by
  rfl

theorem nodeIncidence_eq_zero_or_one (v : Option Cust) (r : List (Option Cust)) :
    nodeIncidence v r = 0 ∨ nodeIncidence v r = 1 := by
  classical
  unfold nodeIncidence
  split_ifs <;> simp

theorem incidenceMatrix_binary {R : Type*} (routes : R → List (Option Cust))
    (i : Cust) (r : R) :
    incidenceMatrix routes i r = 0 ∨ incidenceMatrix routes i r = 1 :=
  nodeIncidence_eq_zero_or_one (some i) (routes r)

/-- Every valid route contains the depot node `none` (`main.tex:106, 128`). -/
theorem depot_mem_of_isValidRoute {I : VRPTWInstance Cust} {r : List (Option Cust)}
    (hr : IsValidRoute I r) : none ∈ r := by
  rcases hr with ⟨_, hhead, _, _, _⟩
  exact List.mem_of_head? hhead

/-- For every valid route `r`, the depot incidence indicator satisfies `δ_{0,r} = 1`
(`main.tex:128`). -/
theorem depot_incidence_eq_one {I : VRPTWInstance Cust} {r : List (Option Cust)}
    (hr : IsValidRoute I r) : nodeIncidence none r = 1 := by
  classical
  simp [nodeIncidence, depot_mem_of_isValidRoute hr]

/-- The optional vehicle-count expression `∑_r δ_{0,r} x_r` equals the number of selected routes
whenever all candidate routes are valid (`main.tex:125-128`). -/
theorem sum_depot_incidence_eq_card_selected {R : Type*} [Fintype R]
    {I : VRPTWInstance Cust} (routes : R → List (Option Cust))
    (hvalid : ∀ r, IsValidRoute I (routes r)) (x : R → Bool) :
    ∑ r : R, nodeIncidence none (routes r) * bitVal ℝ (x r) =
      ((Finset.univ.filter fun r => x r = true).card : ℝ) := by
  have h1 :
      ∑ r : R, nodeIncidence none (routes r) * bitVal ℝ (x r) =
        ∑ r : R, if x r = true then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [depot_incidence_eq_one (hvalid r), one_mul]
    cases hx : x r <;> simp [bitVal_true, bitVal_false]
  rw [h1, Finset.sum_boole]

end Routes

/-! ### Section 6.1: Combinatorial Maximum Number of Simple Routes (`main.tex:366`) -/

/-- A nonempty simple customer sequence on `Fin N`, representing a simple depot-to-depot route
visiting `1 ≤ i ≤ N` distinct customers (`main.tex:366`). -/
@[ext]
structure SimpleCustomerRoute (N : ℕ) where
  /-- Ordered sequence of distinct visited customers. -/
  nodes : List (Fin N)
  /-- Every route visits at least one customer. -/
  nonempty : nodes ≠ []
  /-- No customer is visited more than once on the route. -/
  nodup : nodes.Nodup

/-- Lift a simple customer sequence to the depot-to-depot route `[none, c₁, ..., cₖ, none]`. -/
def SimpleCustomerRoute.toDepotRoute {N : ℕ} (r : SimpleCustomerRoute N) :
    List (Option (Fin N)) :=
  none :: (r.nodes.map some ++ [none])

theorem SimpleCustomerRoute.toDepotRoute_injective (N : ℕ) :
    Function.Injective (SimpleCustomerRoute.toDepotRoute (N := N)) := by
  intro r₁ r₂ h
  simp only [SimpleCustomerRoute.toDepotRoute, List.cons.injEq, List.append_cancel_right_eq,
    true_and] at h
  exact SimpleCustomerRoute.ext (List.map_injective_iff.mpr (Option.some_injective (Fin N)) h)

private theorem embedding_heq {α : Type*} {m n : ℕ} (h : m = n)
    (f : Fin m ↪ α) (g : Fin n ↪ α)
    (hfg : ∀ (i : ℕ) (hm : i < m) (hn : i < n), f ⟨i, hm⟩ = g ⟨i, hn⟩) :
    HEq f g := by
  subst h
  exact heq_of_eq (DFunLike.ext _ _ fun i => hfg i.val i.isLt i.isLt)

/-- Equivalence between nonempty simple customer routes on `Fin N` and pairs `(k, f)` where
`k : Fin N` encodes route length `k + 1` and `f : Fin (k + 1) ↪ Fin N` lists distinct customers. -/
def simpleCustomerRouteEquiv (N : ℕ) :
    SimpleCustomerRoute N ≃ Σ k : Fin N, Fin (k.val + 1) ↪ Fin N where
  toFun r :=
    have hpos : 0 < r.nodes.length := List.length_pos_of_ne_nil r.nonempty
    have hle : r.nodes.length ≤ N := by
      simpa [Fintype.card_fin] using r.nodup.length_le_card
    ⟨⟨r.nodes.length - 1, by omega⟩,
      ⟨fun i => r.nodes[i.val]'(by
        have hi := i.isLt
        dsimp only at hi
        omega), by
        intro i j hij
        have hval := r.nodup.getElem_inj_iff.mp hij
        exact Fin.ext hval⟩⟩
  invFun p :=
    ⟨List.ofFn p.2,
      by simp,
      List.nodup_ofFn.mpr p.2.injective⟩
  left_inv r := by
    ext1
    have hpos : 0 < r.nodes.length := List.length_pos_of_ne_nil r.nonempty
    have hlen : r.nodes.length - 1 + 1 = r.nodes.length := by omega
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
    change (List.ofFn (fun j : Fin (r.nodes.length - 1 + 1) => r.nodes[j.val]'(by omega)))[i] =
      r.nodes[i]
    rw [List.getElem_ofFn]
  right_inv p := by
    rcases p with ⟨k, f⟩
    refine Sigma.ext (Fin.ext (by simp)) ?_
    refine embedding_heq (by simp) _ f fun i hm hn => ?_
    change (List.ofFn f)[i]'(by simpa using hn) = f ⟨i, hn⟩
    rw [List.getElem_ofFn]

/-- Canonical `Fintype` instance on `SimpleCustomerRoute N` via `simpleCustomerRouteEquiv`. -/
noncomputable instance instFintypeSimpleCustomerRoute (N : ℕ) :
    Fintype (SimpleCustomerRoute N) :=
  Fintype.ofEquiv _ (simpleCustomerRouteEquiv N).symm

/-- On a fully connected network of `N` customer nodes, the number of nonempty simple routes is
`R_max = ∑_{i=1}^N N! / (N - i)!` (`main.tex:366`). -/
theorem card_simpleCustomerRoute_eq (N : ℕ) :
    Fintype.card (SimpleCustomerRoute N) =
      ∑ i ∈ Finset.Icc 1 N, N.factorial / (N - i).factorial := by
  rw [Fintype.card_congr (simpleCustomerRouteEquiv N), Fintype.card_sigma]
  simp only [Fintype.card_embedding_eq, Fintype.card_fin]
  have hsum :
      ∑ k : Fin N, N.descFactorial (k.val + 1) =
        ∑ i ∈ Finset.Icc 1 N, N.descFactorial i := by
    refine Finset.sum_bij (fun k _ => k.val + 1)
      (fun k _ => Finset.mem_Icc.mpr ⟨Nat.succ_pos _, k.isLt⟩)
      (fun a _ b _ h => Fin.ext (Nat.succ.inj h))
      (fun i hi => by
        rcases Finset.mem_Icc.mp hi with ⟨h1, hN⟩
        exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
      (fun _ _ => rfl)
  rw [hsum]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact Nat.descFactorial_eq_div (Finset.mem_Icc.mp hi).2

/-! ### Sections 2, 3 & 6.1: VRPTW Optimization, QUBO Objective, and Algebraic Reduction -/

section VRPTWToQUBO

variable {Cust R : Type*} [Fintype Cust] [Fintype R]

/-- Classical VRPTW route-selection cost `∑_r c_r x_r` (Eq. (1), `main.tex:116`). -/
def vrptwCost (c : R → ℝ) (x : R → Bool) : ℝ :=
  ∑ r : R, c r * bitVal ℝ (x r)

omit [Fintype Cust] in
theorem vrptwCost_eq_sum (c : R → ℝ) (x : R → Bool) :
    vrptwCost c x = ∑ r : R, c r * bitVal ℝ (x r) := by
  rfl

/-- Exact-cover feasibility constraint `∑_r δ_{ir} x_r = 1` for all customers `i`
(Eq. (2), `main.tex:120`). -/
def IsVRPTWFeasible (δ : Matrix Cust R ℝ) (x : R → Bool) : Prop :=
  ∀ i : Cust, ∑ r : R, δ i r * bitVal ℝ (x r) = 1

omit [Fintype Cust] in
theorem isVRPTWFeasible_iff (δ : Matrix Cust R ℝ) (x : R → Bool) :
    IsVRPTWFeasible δ x ↔ ∀ i : Cust, ∑ r : R, δ i r * bitVal ℝ (x r) = 1 :=
  Iff.rfl

/-- Optimality of a binary route assignment `x` for the constrained VRPTW problem
(Eqs. (1)–(2), `main.tex:116-120`). -/
def IsVRPTWOptimal (c : R → ℝ) (δ : Matrix Cust R ℝ) (x : R → Bool) : Prop :=
  IsVRPTWFeasible δ x ∧ ∀ y : R → Bool, IsVRPTWFeasible δ y → vrptwCost c x ≤ vrptwCost c y

omit [Fintype Cust] in
theorem isVRPTWOptimal_iff (c : R → ℝ) (δ : Matrix Cust R ℝ) (x : R → Bool) :
    IsVRPTWOptimal c δ x ↔
      IsVRPTWFeasible δ x ∧ ∀ y : R → Bool, IsVRPTWFeasible δ y → vrptwCost c x ≤ vrptwCost c y :=
  Iff.rfl

/-- QUBO quadratic objective `xᵀ A x` for a binary vector `x ∈ {0, 1}^R`
(Eq. (3), `main.tex:146`). -/
def quboCost (A : Matrix R R ℝ) (x : R → Bool) : ℝ :=
  dotProduct (fun r => bitVal ℝ (x r)) (A *ᵥ fun r => bitVal ℝ (x r))

theorem quboCost_eq_sum (A : Matrix R R ℝ) (x : R → Bool) :
    quboCost A x = ∑ r : R, ∑ r' : R, bitVal ℝ (x r) * A r r' * bitVal ℝ (x r') := by
  simp only [quboCost, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- Global optimality of a binary assignment `x` for the QUBO defined by matrix `A`
(Eq. (3), `main.tex:146`). -/
def IsQUBOMinimizer (A : Matrix R R ℝ) (x : R → Bool) : Prop :=
  ∀ y : R → Bool, quboCost A x ≤ quboCost A y

theorem isQUBOMinimizer_iff (A : Matrix R R ℝ) (x : R → Bool) :
    IsQUBOMinimizer A x ↔ ∀ y : R → Bool, quboCost A x ≤ quboCost A y :=
  Iff.rfl

theorem IsQUBOMinimizer.le {A : Matrix R R ℝ} {x : R → Bool}
    (h : IsQUBOMinimizer A x) (y : R → Bool) : quboCost A x ≤ quboCost A y :=
  h y

/-- Penalized unconstrained VRPTW cost function
`∑_r c_r x_r + ρ ∑_i (∑_r δ_{ir} x_r - 1)²` (Eq. (11), `main.tex:373`). -/
def vrptwPenalizedCost (c : R → ℝ) (δ : Matrix Cust R ℝ) (ρ : ℝ) (x : R → Bool) : ℝ :=
  vrptwCost c x + ρ * ∑ i : Cust, (∑ r : R, δ i r * bitVal ℝ (x r) - 1) ^ 2

/-- Symmetric VRPTW QUBO matrix `A = diag(c) + ρ δᵀ δ - diag(2 ρ (1ᵀ δ))`
(`main.tex:399`). -/
def vrptwQuboMatrix [DecidableEq R] (c : R → ℝ) (δ : Matrix Cust R ℝ) (ρ : ℝ) :
    Matrix R R ℝ :=
  Matrix.diagonal c + ρ • (δᵀ * δ) - Matrix.diagonal (fun r => 2 * ρ * ∑ i : Cust, δ i r)

omit [Fintype R] in
/-- The VRPTW QUBO matrix `A` is real symmetric (`main.tex:150, 399`). -/
theorem vrptwQuboMatrix_isSymm [DecidableEq R] (c : R → ℝ) (δ : Matrix Cust R ℝ) (ρ : ℝ) :
    (vrptwQuboMatrix c δ ρ).IsSymm := by
  ext r r'
  simp only [vrptwQuboMatrix, Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, Matrix.mul_apply, smul_eq_mul]
  have hdiag1 : (if r' = r then c r' else 0) = if r = r' then c r else 0 := by
    by_cases h : r = r' <;> simp [h, eq_comm]
  have hdiag2 :
      (if r' = r then 2 * ρ * ∑ i : Cust, δ i r' else 0) =
        if r = r' then 2 * ρ * ∑ i : Cust, δ i r else 0 := by
    by_cases h : r = r' <;> simp [h, eq_comm]
  have hmul : ∑ i : Cust, δ i r' * δ i r = ∑ i : Cust, δ i r * δ i r' :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hdiag1, hdiag2, hmul]

/-- Algebraic expansion of the penalized VRPTW cost function
(Eqs. (12)–(13), `main.tex:378-392`). -/
theorem vrptwPenalizedCost_expanded (c : R → ℝ) (δ : Matrix Cust R ℝ) (ρ : ℝ)
    (x : R → Bool) :
    vrptwPenalizedCost c δ ρ x =
      (∑ r : R, c r * bitVal ℝ (x r)) +
        ρ * ∑ i : Cust, ∑ r : R, ∑ r' : R,
          δᵀ r i * bitVal ℝ (x r) * bitVal ℝ (x r') * δ i r' -
        2 * ρ * ∑ i : Cust, ∑ r : R, δ i r * bitVal ℝ (x r) +
        ρ * (Fintype.card Cust : ℝ) := by
  unfold vrptwPenalizedCost vrptwCost
  have hsq :
      ∑ i : Cust, (∑ r : R, δ i r * bitVal ℝ (x r) - 1) ^ 2 =
        (∑ i : Cust, ∑ r : R, ∑ r' : R,
          δᵀ r i * bitVal ℝ (x r) * bitVal ℝ (x r') * δ i r') -
        2 * (∑ i : Cust, ∑ r : R, δ i r * bitVal ℝ (x r)) +
        (Fintype.card Cust : ℝ) := by
    have hterm : ∀ i : Cust,
        (∑ r : R, δ i r * bitVal ℝ (x r) - 1) ^ 2 =
          (∑ r : R, ∑ r' : R, δᵀ r i * bitVal ℝ (x r) * bitVal ℝ (x r') * δ i r') -
          2 * (∑ r : R, δ i r * bitVal ℝ (x r)) + 1 := fun i => by
      have hprod :
          (∑ r : R, δ i r * bitVal ℝ (x r)) ^ 2 =
            ∑ r : R, ∑ r' : R, δᵀ r i * bitVal ℝ (x r) * bitVal ℝ (x r') * δ i r' := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r' _ => ?_
        simp only [transpose_apply]
        ring
      calc
        (∑ r : R, δ i r * bitVal ℝ (x r) - 1) ^ 2
            = (∑ r : R, δ i r * bitVal ℝ (x r)) ^ 2 -
                2 * (∑ r : R, δ i r * bitVal ℝ (x r)) + 1 := by ring
        _ = (∑ r : R, ∑ r' : R, δᵀ r i * bitVal ℝ (x r) * bitVal ℝ (x r') * δ i r') -
              2 * (∑ r : R, δ i r * bitVal ℝ (x r)) + 1 := by rw [hprod]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hsq]
  ring

/-- Matrix-vector form of the penalized VRPTW cost function (Eq. (14), `main.tex:395`):
`cᵀ x + ρ xᵀ (δᵀ δ) x - 2 ρ (1ᵀ δ) x + ρ N`. -/
theorem vrptwPenalizedCost_matrixForm (c : R → ℝ) (δ : Matrix Cust R ℝ) (ρ : ℝ)
    (x : R → Bool) :
    let xv : R → ℝ := fun r => bitVal ℝ (x r)
    vrptwPenalizedCost c δ ρ x =
      dotProduct c xv +
        ρ * dotProduct xv ((δᵀ * δ) *ᵥ xv) -
        2 * ρ * dotProduct (δᵀ *ᵥ (fun _ : Cust => (1 : ℝ))) xv +
        ρ * (Fintype.card Cust : ℝ) := by
  intro xv
  rw [vrptwPenalizedCost_expanded]
  have h1 : ∑ r : R, c r * bitVal ℝ (x r) = dotProduct c xv := rfl
  have h2 :
      ∑ i : Cust, ∑ r : R, ∑ r' : R,
        δᵀ r i * bitVal ℝ (x r) * bitVal ℝ (x r') * δ i r' =
        dotProduct xv ((δᵀ * δ) *ᵥ xv) := by
    simp only [dotProduct, mulVec, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, xv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h3 :
      ∑ i : Cust, ∑ r : R, δ i r * bitVal ℝ (x r) =
        dotProduct (δᵀ *ᵥ (fun _ : Cust => (1 : ℝ))) xv := by
    simp only [dotProduct, mulVec, transpose_apply, mul_one, Finset.sum_mul, xv]
    rw [Finset.sum_comm]
  rw [h1, h2, h3]

/-- Exact VRPTW-to-QUBO reduction (`main.tex:399`): for every binary assignment `x ∈ {0, 1}^R`,
the penalized VRPTW cost equals `xᵀ A x + ρ N`, where
`A = diag(c) + ρ δᵀ δ - diag(2 ρ 1ᵀ δ)`. -/
theorem vrptwPenalizedCost_eq_quboCost_add [DecidableEq R]
    (c : R → ℝ) (δ : Matrix Cust R ℝ) (ρ : ℝ) (x : R → Bool) :
    vrptwPenalizedCost c δ ρ x =
      quboCost (vrptwQuboMatrix c δ ρ) x + ρ * (Fintype.card Cust : ℝ) := by
  rw [vrptwPenalizedCost_matrixForm]
  have hbit_sq : ∀ r : R, bitVal ℝ (x r) * bitVal ℝ (x r) = bitVal ℝ (x r) := fun r => by
    cases x r <;> simp [bitVal_true, bitVal_false]
  have hdiag : ∀ (d : R → ℝ),
      dotProduct (fun r => bitVal ℝ (x r)) (Matrix.diagonal d *ᵥ fun r => bitVal ℝ (x r)) =
        dotProduct d (fun r => bitVal ℝ (x r)) := fun d => by
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun r _ => ?_
    calc
      bitVal ℝ (x r) * (d r * bitVal ℝ (x r))
          = d r * (bitVal ℝ (x r) * bitVal ℝ (x r)) := by ring
      _ = d r * bitVal ℝ (x r) := by rw [hbit_sq r]
  have hqubo :
      quboCost (vrptwQuboMatrix c δ ρ) x =
        dotProduct c (fun r => bitVal ℝ (x r)) +
          ρ * dotProduct (fun r => bitVal ℝ (x r))
            ((δᵀ * δ) *ᵥ fun r => bitVal ℝ (x r)) -
          2 * ρ * dotProduct (δᵀ *ᵥ fun _ : Cust => (1 : ℝ)) (fun r => bitVal ℝ (x r)) := by
    unfold quboCost vrptwQuboMatrix
    rw [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hdiag c, hdiag (fun r => 2 * ρ * ∑ i : Cust, δ i r)]
    congr 1
    simp only [dotProduct, mulVec, transpose_apply, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    calc
      (∑ i : Cust, 2 * ρ * δ i r) * bitVal ℝ (x r)
          = (2 * ρ * ∑ i : Cust, δ i r) * bitVal ℝ (x r) := by rw [← Finset.mul_sum]
      _ = 2 * ρ * ((∑ i : Cust, δ i r) * bitVal ℝ (x r)) := by ring
  rw [hqubo]

/-! ### Exact Penalty Bounds and Feasible-Infeasible Spectral Separation -/

/-- For every feasible assignment, the penalty vanishes and `F(x) = ∑_r c_r x_r`. -/
theorem vrptwPenalizedCost_eq_vrptwCost_of_feasible {c : R → ℝ} {δ : Matrix Cust R ℝ}
    {ρ : ℝ} {x : R → Bool} (hx : IsVRPTWFeasible δ x) :
    vrptwPenalizedCost c δ ρ x = vrptwCost c x := by
  unfold vrptwPenalizedCost
  have hzero : ∑ i : Cust, (∑ r : R, δ i r * bitVal ℝ (x r) - 1) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hx i]; norm_num
  rw [hzero, mul_zero, add_zero]

/-- For a binary incidence matrix `δ`, every infeasible assignment violates at least one
constraint by an integer amount `≥ 1`, incurring penalty at least `ρ`. -/
theorem vrptwPenalizedCost_infeasible_ge (c : R → ℝ) {δ : Matrix Cust R ℝ}
    (hbin : ∀ i r, δ i r = 0 ∨ δ i r = 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {y : R → Bool} (hy : ¬ IsVRPTWFeasible δ y) :
    vrptwCost c y + ρ ≤ vrptwPenalizedCost c δ ρ y := by
  unfold vrptwPenalizedCost
  have hex : ∃ i₀ : Cust, ∑ r : R, δ i₀ r * bitVal ℝ (y r) ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hy hall
  rcases hex with ⟨i₀, hi₀⟩
  have hnat : ∃ k : ℕ, ∑ r : R, δ i₀ r * bitVal ℝ (y r) = (k : ℝ) := by
    classical
    refine ⟨(Finset.univ.filter fun r => δ i₀ r = 1 ∧ y r = true).card, ?_⟩
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases hbin i₀ r with h0 | h1
    · cases h : y r <;> simp [h0, bitVal_true, bitVal_false]
    · cases h : y r <;> simp [h1, bitVal_true, bitVal_false]
  rcases hnat with ⟨k, hk⟩
  have hk_ne : k ≠ 1 := by
    intro h
    apply hi₀
    rw [hk, h, Nat.cast_one]
  have hsq_ge_one : (1 : ℝ) ≤ (∑ r : R, δ i₀ r * bitVal ℝ (y r) - 1) ^ 2 := by
    rw [hk]
    rcases k with _ | _ | m
    · norm_num
    · exact absurd rfl hk_ne
    · have hm : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) - 1 := by
        push_cast
        linarith
      nlinarith
  have hsum_ge_one : (1 : ℝ) ≤ ∑ i : Cust, (∑ r : R, δ i r * bitVal ℝ (y r) - 1) ^ 2 := by
    calc
      (1 : ℝ) ≤ (∑ r : R, δ i₀ r * bitVal ℝ (y r) - 1) ^ 2 := hsq_ge_one
      _ ≤ ∑ i : Cust, (∑ r : R, δ i r * bitVal ℝ (y r) - 1) ^ 2 :=
        Finset.single_le_sum (f := fun i : Cust => (∑ r : R, δ i r * bitVal ℝ (y r) - 1) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
  nlinarith

/-- Any two binary assignments differ in linear VRPTW cost by at most `∑_r |c_r|`. -/
theorem abs_vrptwCost_sub_le (c : R → ℝ) (x y : R → Bool) :
    |vrptwCost c x - vrptwCost c y| ≤ ∑ r : R, |c r| := by
  unfold vrptwCost
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ r : R, (c r * bitVal ℝ (x r) - c r * bitVal ℝ (y r))|
        ≤ ∑ r : R, |c r * bitVal ℝ (x r) - c r * bitVal ℝ (y r)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : R, |c r| := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hfactor :
          c r * bitVal ℝ (x r) - c r * bitVal ℝ (y r) =
            c r * (bitVal ℝ (x r) - bitVal ℝ (y r)) := by ring
      rw [hfactor, abs_mul]
      have hdiff : |bitVal ℝ (x r) - bitVal ℝ (y r)| ≤ 1 := by
        cases x r <;> cases y r <;> simp [bitVal_true, bitVal_false]
      nlinarith [abs_nonneg (c r)]

/-- All feasible solutions lie within a band of diameter at most `∑_r |c_r|` (`main.tex:527`). -/
theorem vrptw_feasible_diameter_le {c : R → ℝ} {δ : Matrix Cust R ℝ} {ρ : ℝ}
    {x y : R → Bool} (hx : IsVRPTWFeasible δ x) (hy : IsVRPTWFeasible δ y) :
    |vrptwPenalizedCost c δ ρ x - vrptwPenalizedCost c δ ρ y| ≤ ∑ r : R, |c r| := by
  rw [vrptwPenalizedCost_eq_vrptwCost_of_feasible hx,
    vrptwPenalizedCost_eq_vrptwCost_of_feasible hy]
  exact abs_vrptwCost_sub_le c x y

/-- Feasible-infeasible spectral gap (`main.tex:376, 527`): every infeasible solution lies above
every feasible solution by at least `ρ - ∑_r |c_r|` (hence strictly above when `ρ > ∑_r |c_r|`). -/
theorem vrptw_spectral_gap (c : R → ℝ) {δ : Matrix Cust R ℝ}
    (hbin : ∀ i r, δ i r = 0 ∨ δ i r = 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {x y : R → Bool} (hx : IsVRPTWFeasible δ x) (hy : ¬ IsVRPTWFeasible δ y) :
    ρ - ∑ r : R, |c r| ≤ vrptwPenalizedCost c δ ρ y - vrptwPenalizedCost c δ ρ x := by
  rw [vrptwPenalizedCost_eq_vrptwCost_of_feasible hx]
  have hinfeas := vrptwPenalizedCost_infeasible_ge c hbin hρ hy
  have hdiff := (abs_le.mp (abs_vrptwCost_sub_le c x y)).2
  linarith

/-- Under the paper's penalty threshold `ρ ≥ ∑_r |c_r|` (`main.tex:376`), every optimal feasible
VRPTW solution is a global minimizer of the QUBO matrix `vrptwQuboMatrix c δ ρ`. -/
theorem vrptw_qubo_min_of_ge_sum_abs [DecidableEq R] {c : R → ℝ} {δ : Matrix Cust R ℝ}
    (hbin : ∀ i r, δ i r = 0 ∨ δ i r = 1) {ρ : ℝ} (hρ : ∑ r : R, |c r| ≤ ρ)
    {x : R → Bool} (hx : IsVRPTWOptimal c δ x) :
    IsQUBOMinimizer (vrptwQuboMatrix c δ ρ) x := by
  intro y
  have hρ_nonneg : 0 ≤ ρ := le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) hρ
  have hpen : vrptwPenalizedCost c δ ρ x ≤ vrptwPenalizedCost c δ ρ y := by
    by_cases hy : IsVRPTWFeasible δ y
    · rw [vrptwPenalizedCost_eq_vrptwCost_of_feasible hx.1,
        vrptwPenalizedCost_eq_vrptwCost_of_feasible hy]
      exact hx.2 y hy
    · have hgap := vrptw_spectral_gap c hbin hρ_nonneg hx.1 hy
      linarith
  rw [vrptwPenalizedCost_eq_quboCost_add, vrptwPenalizedCost_eq_quboCost_add] at hpen
  linarith

/-- Under the strict penalty threshold `ρ > ∑_r |c_r|`, whenever at least one feasible assignment
exists, the global minimizers of the QUBO matrix `vrptwQuboMatrix c δ ρ` coincide exactly with
the optimal feasible VRPTW solutions (`main.tex:376, 399`). -/
theorem vrptw_qubo_minimizer_iff_of_gt_sum_abs [DecidableEq R] {c : R → ℝ} {δ : Matrix Cust R ℝ}
    (hbin : ∀ i r, δ i r = 0 ∨ δ i r = 1) {ρ : ℝ} (hρ : ∑ r : R, |c r| < ρ)
    (hfeas_ex : ∃ x₀ : R → Bool, IsVRPTWFeasible δ x₀) (x : R → Bool) :
    IsQUBOMinimizer (vrptwQuboMatrix c δ ρ) x ↔ IsVRPTWOptimal c δ x := by
  have hρ_nonneg : 0 ≤ ρ := le_of_lt (lt_of_le_of_lt (Finset.sum_nonneg fun _ _ => abs_nonneg _) hρ)
  constructor
  · intro hmin
    have hx_feas : IsVRPTWFeasible δ x := by
      by_contra hnot
      rcases hfeas_ex with ⟨x₀, hx₀⟩
      have hgap := vrptw_spectral_gap c hbin hρ_nonneg hx₀ hnot
      have hle := hmin x₀
      have hpen : vrptwPenalizedCost c δ ρ x ≤ vrptwPenalizedCost c δ ρ x₀ := by
        rw [vrptwPenalizedCost_eq_quboCost_add, vrptwPenalizedCost_eq_quboCost_add]
        linarith
      linarith
    refine ⟨hx_feas, fun y hy => ?_⟩
    have hle := hmin y
    have hpen : vrptwPenalizedCost c δ ρ x ≤ vrptwPenalizedCost c δ ρ y := by
      rw [vrptwPenalizedCost_eq_quboCost_add, vrptwPenalizedCost_eq_quboCost_add]
      linarith
    rw [vrptwPenalizedCost_eq_vrptwCost_of_feasible hx_feas,
      vrptwPenalizedCost_eq_vrptwCost_of_feasible hy] at hpen
    exact hpen
  · exact vrptw_qubo_min_of_ge_sum_abs hbin (le_of_lt hρ)

end VRPTWToQUBO

/-- Sharpness witness for the penalty threshold in `main.tex:376`: at equality `ρ = ∑_r |c_r|`
with `N = 1` customer, `R = 1` route covering that customer, and `c₁ = 1`, `ρ = 1`, the
infeasible assignment `x = (false)` attains the exact same QUBO cost as the unique feasible
optimum `(true)`. Strict inequality `ρ > ∑_r |c_r|` is required to exclude infeasible minimizers. -/
theorem vrptw_penalty_equality_infeasible_tie :
    let c : Fin 1 → ℝ := fun _ => 1
    let δ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1
    let ρ : ℝ := 1
    let xFeas : Fin 1 → Bool := fun _ => true
    let xInfeas : Fin 1 → Bool := fun _ => false
    ρ = ∑ r : Fin 1, |c r| ∧
      IsVRPTWFeasible δ xFeas ∧
      ¬ IsVRPTWFeasible δ xInfeas ∧
      IsQUBOMinimizer (vrptwQuboMatrix c δ ρ) xInfeas ∧
      quboCost (vrptwQuboMatrix c δ ρ) xInfeas = quboCost (vrptwQuboMatrix c δ ρ) xFeas := by
  dsimp only
  have hsum : (1 : ℝ) = ∑ r : Fin 1, |(fun _ : Fin 1 => (1 : ℝ)) r| := by norm_num
  have hfeas : IsVRPTWFeasible (fun _ _ : Fin 1 => (1 : ℝ)) (fun _ => true) := by
    intro i; simp [bitVal_true]
  have hinfeas : ¬ IsVRPTWFeasible (fun _ _ : Fin 1 => (1 : ℝ)) (fun _ => false) := by
    intro h
    have h0 := h 0
    simp [bitVal_false] at h0
  have heval : ∀ y : Fin 1 → Bool,
      quboCost (vrptwQuboMatrix (fun _ => 1) (fun _ _ : Fin 1 => 1) 1) y = 0 := by
    intro y
    have hred := vrptwPenalizedCost_eq_quboCost_add (fun _ : Fin 1 => (1 : ℝ))
      (fun _ _ : Fin 1 => (1 : ℝ)) 1 y
    have hpen : vrptwPenalizedCost (fun _ : Fin 1 => (1 : ℝ))
        (fun _ _ : Fin 1 => (1 : ℝ)) 1 y = 1 := by
      unfold vrptwPenalizedCost vrptwCost
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
      cases y 0 <;> simp [bitVal_true, bitVal_false]
    simp only [Fintype.card_fin, Nat.cast_one, mul_one] at hred
    linarith
  refine ⟨hsum, hfeas, hinfeas, fun y => by rw [heval, heval], by rw [heval, heval]⟩

end Papers.arxiv_2306_08507
