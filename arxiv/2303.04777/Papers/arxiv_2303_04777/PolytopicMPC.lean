module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Hai Nguyen, Maurice Friedel, Rolf
   Findeisen, "LMI-based Data-Driven Robust Model Predictive Control", arXiv:2303.04777 (v1),
   https://arxiv.org/abs/2303.04777. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04777.NominalMPC
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination

/-!
# Polytopic LMI-Based Data-Driven Robust Model Predictive Control

This module formalizes Section 4 of *LMI-based Data-Driven Robust Model Predictive Control*
(`arXiv:2303.04777v1`): robust data-driven model predictive control for polytopic and linear
parameter-varying (LPV) discrete-time systems $(A(k), B(k)) \in \Omega = \mathrm{Co}\{(A_j, B_j)
\mid j \in J\}$ using per-vertex input-state data sets $\mathcal{D}^{(j)} =
(U_-^{(j)}, X_-^{(j)}, X_+^{(j)})$. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_04777.polytopicPlantHull`,
  `Papers.arxiv_2303_04777.mem_polytopicPlantHull_iff_exists_weights`: polytopic plant set
  $\Omega = \mathrm{Co}\{\mathrm{vertex}\ j \mid j \in J\}$ and finite-simplex convex combination
  characterization.
- `Papers.arxiv_2303_04777.lpvTrajectory`,
  `Papers.arxiv_2303_04777.lpvClosedLoopTrajectory`,
  `Papers.arxiv_2303_04777.lpvClosedLoopTrajectory_const`: open- and closed-loop time-varying
  LPV state rollouts and specialization to stationary LTI plants.
- `Papers.arxiv_2303_04777.IsVertexDataConsistent`: per-vertex data consistency requirement
  `(A_j, B_j) ∈ ltiConsistentSystems (Um j) (Xm j) (Xp j)` (Assumption 2).
- `Papers.arxiv_2303_04777.IsPolytopicSdpFeasible`,
  `Papers.arxiv_2303_04777.lpvCertifiedVertexFamilies`,
  `Papers.arxiv_2303_04777.IsInformativeForPolytopicMPC`: polytopic SDP feasibility predicate
  and data informativity over consistent vertex families.
- `Papers.arxiv_2303_04777.convex_lyapunovSchurBlock_posDef`,
  `Papers.arxiv_2303_04777.lyapunovSchurBlock_posDef_of_polytopicStabLMIBlock`,
  `Papers.arxiv_2303_04777.stein_lyapunov_posDef_of_mem_polytopicPlantHull`: convexity of the
  $(2 \times 2)$ Schur--Lyapunov matrix block and common quadratic Stein--Lyapunov inequality on
  the entire polytope $\Omega$.
- `Papers.arxiv_2303_04777.theorem2_varying`,
  `Papers.arxiv_2303_04777.theorem2_stationary`: main polytopic/LPV robust data-driven MPC
  synthesis theorems (Theorem 4.1), certifying informativity, stationary Schur stability, global
  asymptotic stability of arbitrary switching LPV trajectories in $\Omega$, strict Lyapunov
  decrease, state/input constraint satisfaction, and strict infinite-horizon cost bound $< \alpha$.
- `Papers.arxiv_2303_04777.IsPolytopicSdpFeasible.along_trajectory`,
  `Papers.arxiv_2303_04777.IsPolytopicSdpFeasible.append_data`: online recursive state
  feasibility along LPV trajectories and measurement-append preservation.

## Source correspondence

- `Sections/Sec4.tex`:
  - `\eqref{eq:plant_robust}`, `\eqref{eq:convexhull}` (lines 4--16): `polytopicPlantHull`,
    `vertex_mem_polytopicPlantHull`, `convex_polytopicPlantHull`,
    `mem_polytopicPlantHull_iff_exists_weights`, `lpvTrajectory`, `lpvClosedLoopTrajectory`,
    `lpvClosedLoopTrajectory_const`.
  - Assumption 2 (`\label{assumption_const}`, lines 22--24): `IsVertexDataConsistent`.
  - Theorem 4.1 (`\label{eq:theorem2_varying}`, `\eqref{eq:theorem2_prob}`,
    `\eqref{eq:theorem2_ellip}`,
    `\eqref{eq:theorem2_stab}`, `\eqref{eq:theorem2_stab2}`, `\eqref{eq:theorem2_constraints}`,
    lines 33--86): `IsPolytopicSdpFeasible`, `lpvCertifiedVertexFamilies`,
    `IsInformativeForPolytopicMPC`, `theorem2_varying`, `theorem2_stationary`.
  - Convexity proof over $\Omega$ (lines 89--91): `convex_lyapunovSchurBlock_posDef`,
    `lyapunovSchurBlock_posDef_of_polytopicStabLMIBlock`,
    `stein_lyapunov_posDef_of_mem_polytopicPlantHull`.
-/

public section

namespace Papers.arxiv_2303_04777

open Filter Matrix Set Topology
open scoped Matrix MatrixOrder

/-! ### 1. Polytopic Plant Hull, LPV Trajectories, and Vertex Data Consistency -/

section PolytopicPlantAndLPV

/-- Polytopic plant hull $\Omega = \mathrm{Co}\{\mathrm{vertex}\ j \mid j \in J\} \subseteq
\mathbb{R}^{n \times n} \times \mathbb{R}^{n \times m}$ (`\eqref{eq:convexhull}`). -/
def polytopicPlantHull {J n m : Type*} (vertex : J → Matrix n n ℝ × Matrix n m ℝ) :
    Set (Matrix n n ℝ × Matrix n m ℝ) :=
  convexHull ℝ (Set.range vertex)

theorem polytopicPlantHull_def {J n m : Type*}
    (vertex : J → Matrix n n ℝ × Matrix n m ℝ) :
    polytopicPlantHull vertex = convexHull ℝ (Set.range vertex) := by rfl

theorem vertex_mem_polytopicPlantHull {J n m : Type*}
    (vertex : J → Matrix n n ℝ × Matrix n m ℝ) (j : J) :
    vertex j ∈ polytopicPlantHull vertex :=
  subset_convexHull ℝ (Set.range vertex) ⟨j, rfl⟩

theorem convex_polytopicPlantHull {J n m : Type*}
    (vertex : J → Matrix n n ℝ × Matrix n m ℝ) :
    Convex ℝ (polytopicPlantHull vertex) :=
  convex_convexHull ℝ (Set.range vertex)

/-- Finite-simplex characterization of the polytopic plant hull (`Sec4.tex`, lines 13--16, with
nonnegative weights $0 \le w_j$ so boundary faces and vertices are included):
$[A\ B] \in \mathrm{Co}\{\mathrm{vertex}\ j \mid j \in J\}$ iff there exist weights
$w : J \to \mathbb{R}_{\ge 0}$ with $\sum_j w_j = 1$ and
$(A, B) = \sum_j w_j \cdot \mathrm{vertex}\ j$. -/
theorem mem_polytopicPlantHull_iff_exists_weights {J n m : Type*} [Fintype J]
    {vertex : J → Matrix n n ℝ × Matrix n m ℝ} {AB : Matrix n n ℝ × Matrix n m ℝ} :
    AB ∈ polytopicPlantHull vertex ↔
      ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ AB = ∑ j, w j • vertex j := by
  classical
  rw [polytopicPlantHull_def]
  constructor
  · intro hAB
    have hmem : AB ∈ {x | ∃ (s : Finset J) (w : J → ℝ),
        (∀ j ∈ s, 0 ≤ w j) ∧ s.sum w = 1 ∧ s.affineCombination ℝ vertex w = x} := by
      rwa [← convexHull_range_eq_exists_affineCombination]
    rcases hmem with ⟨s, w₀, hw₀, hsum, haff⟩
    refine ⟨fun j ↦ if j ∈ s then w₀ j else 0, fun j ↦ ?_, ?_, ?_⟩
    · dsimp only
      split_ifs with hj
      · exact hw₀ j hj
      · exact le_rfl
    · rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact hsum
    · rw [← haff, affineCombination_eq_centerMass hsum,
        Finset.centerMass_eq_of_sum_1 s vertex hsum]
      symm
      calc ∑ j : J, (if j ∈ s then w₀ j else 0) • vertex j
          = ∑ j : J, if j ∈ s then w₀ j • vertex j else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> simp
        _ = ∑ j ∈ s, w₀ j • vertex j := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
  · rintro ⟨w, hw0, hw1, rfl⟩
    exact mem_convexHull_of_exists_fintype w vertex hw0 hw1 (fun j ↦ ⟨j, rfl⟩) rfl

/-- Open-loop time-varying linear parameter-varying (LPV) state trajectory
$x(k + 1) = A(k) x(k) + B(k) u(k)$ driven by `sys k = (A(k), B(k))`
(`\eqref{eq:plant_robust}`). -/
def lpvTrajectory {n m : Type*} [Fintype n] [Fintype m]
    (sys : ℕ → Matrix n n ℝ × Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => (sys k).1 *ᵥ lpvTrajectory sys x₀ u k + (sys k).2 *ᵥ u k

theorem lpvTrajectory_def {n m : Type*} [Fintype n] [Fintype m]
    (sys : ℕ → Matrix n n ℝ × Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lpvTrajectory sys x₀ u =
      Nat.rec x₀ (fun k xk ↦ (sys k).1 *ᵥ xk + (sys k).2 *ᵥ u k) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [lpvTrajectory, ih]

@[simp, grind =]
theorem lpvTrajectory_zero {n m : Type*} [Fintype n] [Fintype m]
    (sys : ℕ → Matrix n n ℝ × Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lpvTrajectory sys x₀ u 0 = x₀ := by rfl

@[simp, grind =]
theorem lpvTrajectory_succ {n m : Type*} [Fintype n] [Fintype m]
    (sys : ℕ → Matrix n n ℝ × Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    lpvTrajectory sys x₀ u (k + 1) =
      (sys k).1 *ᵥ lpvTrajectory sys x₀ u k + (sys k).2 *ᵥ u k := by rfl

/-- Closed-loop time-varying LPV state trajectory $x(k + 1) = (A(k) + B(k) K) x(k)$ from
$x(0) = x_0$ under linear state feedback $u(k) = K x(k)$. -/
def lpvClosedLoopTrajectory {n m : Type*} [Fintype n] [Fintype m]
    (sys : ℕ → Matrix n n ℝ × Matrix n m ℝ) (K : Matrix m n ℝ) (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => ((sys k).1 + (sys k).2 * K) *ᵥ lpvClosedLoopTrajectory sys K x₀ k

theorem lpvClosedLoopTrajectory_def {n m : Type*} [Fintype n] [Fintype m]
    (sys : ℕ → Matrix n n ℝ × Matrix n m ℝ) (K : Matrix m n ℝ) (x₀ : n → ℝ) :
    lpvClosedLoopTrajectory sys K x₀ =
      Nat.rec x₀ (fun k xk ↦ ((sys k).1 + (sys k).2 * K) *ᵥ xk) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [lpvClosedLoopTrajectory, ih]

@[simp, grind =]
theorem lpvClosedLoopTrajectory_zero {n m : Type*} [Fintype n] [Fintype m]
    (sys : ℕ → Matrix n n ℝ × Matrix n m ℝ) (K : Matrix m n ℝ) (x₀ : n → ℝ) :
    lpvClosedLoopTrajectory sys K x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem lpvClosedLoopTrajectory_succ {n m : Type*} [Fintype n] [Fintype m]
    (sys : ℕ → Matrix n n ℝ × Matrix n m ℝ) (K : Matrix m n ℝ) (x₀ : n → ℝ) (k : ℕ) :
    lpvClosedLoopTrajectory sys K x₀ (k + 1) =
      ((sys k).1 + (sys k).2 * K) *ᵥ lpvClosedLoopTrajectory sys K x₀ k := by rfl

/-- Agreement of `lpvClosedLoopTrajectory` with `ltiClosedLoopTrajectory` for a stationary plant
`sys = fun _ ↦ (A, B)`. -/
@[simp]
theorem lpvClosedLoopTrajectory_const {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) (x₀ : n → ℝ) :
    lpvClosedLoopTrajectory (fun _ ↦ (A, B)) K x₀ = ltiClosedLoopTrajectory A B K x₀ := by
  funext k
  induction k with
  | zero => rw [lpvClosedLoopTrajectory_zero, ltiClosedLoopTrajectory_zero]
  | succ k ih => simp [lpvClosedLoopTrajectory_succ, ltiClosedLoopTrajectory_succ, ih]

/-- Closed-loop LPV rollout equals open-loop `lpvTrajectory` driven by $u(k) = K x(k)$. -/
theorem lpvClosedLoopTrajectory_eq_lpvTrajectory {n m : Type*} [Fintype n] [Fintype m]
    (sys : ℕ → Matrix n n ℝ × Matrix n m ℝ) (K : Matrix m n ℝ) (x₀ : n → ℝ) (k : ℕ) :
    lpvClosedLoopTrajectory sys K x₀ k =
      lpvTrajectory sys x₀ (fun t ↦ K *ᵥ lpvClosedLoopTrajectory sys K x₀ t) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lpvClosedLoopTrajectory_succ, lpvTrajectory_succ, ← ih, add_mulVec, mulVec_mulVec]

/-- **Assumption 2 (`\label{assumption_const}`)**: each unknown vertex model $(A_j, B_j)$ of the
polytopic plant is consistent with its own collected input-state experiment data set
$\mathcal{D}^{(j)} = (U_-^{(j)}, X_-^{(j)}, X_+^{(j)})$. -/
def IsVertexDataConsistent {J n m : Type*} {T : J → Type*} [Fintype n] [Fintype m]
    (Um : ∀ j, Matrix m (T j) ℝ) (Xm Xp : ∀ j, Matrix n (T j) ℝ)
    (vertex : J → Matrix n n ℝ × Matrix n m ℝ) : Prop :=
  ∀ j : J, vertex j ∈ ltiConsistentSystems (Um j) (Xm j) (Xp j)

theorem isVertexDataConsistent_def {J n m : Type*} {T : J → Type*} [Fintype n] [Fintype m]
    (Um : ∀ j, Matrix m (T j) ℝ) (Xm Xp : ∀ j, Matrix n (T j) ℝ)
    (vertex : J → Matrix n n ℝ × Matrix n m ℝ) :
    IsVertexDataConsistent Um Xm Xp vertex =
      ∀ j : J, vertex j ∈ ltiConsistentSystems (Um j) (Xm j) (Xp j) := by rfl

@[simp, grind =]
theorem isVertexDataConsistent_iff {J n m : Type*} {T : J → Type*} [Fintype n] [Fintype m]
    {Um : ∀ j, Matrix m (T j) ℝ} {Xm Xp : ∀ j, Matrix n (T j) ℝ}
    {vertex : J → Matrix n n ℝ × Matrix n m ℝ} :
    IsVertexDataConsistent Um Xm Xp vertex ↔
      ∀ j : J, vertex j ∈ ltiConsistentSystems (Um j) (Xm j) (Xp j) := by rfl

end PolytopicPlantAndLPV

/-! ### 2. Polytopic SDP Feasibility and Data Informativity -/

section PolytopicSDPDefinitions

/-- Feasibility predicate for the polytopic robust LMI-based data-driven MPC semidefinite program
`\eqref{eq:theorem2_prob}`--`\eqref{eq:theorem2_constraints}` in decision variables
$(N, L, \alpha, \eta, \varepsilon)$. -/
def IsPolytopicSdpFeasible {J n m ι_x ι_u : Type*} {T : J → Type*}
    [Fintype n] [Fintype m] [∀ j, Fintype (T j)] [DecidableEq n] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (c : ι_x → n → ℝ) (d : ι_u → m → ℝ) (x₀ : n → ℝ)
    (Um : ∀ j, Matrix m (T j) ℝ) (Xm Xp : ∀ j, Matrix n (T j) ℝ)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α η ε : ℝ) : Prop :=
  N.IsSymm ∧ N.PosDef ∧ 0 < α ∧ 0 < η ∧ 0 < ε ∧
    (initialEllipsoidLMIBlock x₀ N).PosDef ∧
    (∀ j : J, (nominalStabLMIBlock Q R (Um j) (Xm j) (Xp j) N L α η ε).PosDef) ∧
    (costBoundLMIBlock Q R N L α).PosDef ∧
    ∀ i : ι_x ⊕ ι_u, (constraintLMIBlock c d N L i).PosDef

theorem isPolytopicSdpFeasible_def {J n m ι_x ι_u : Type*} {T : J → Type*}
    [Fintype n] [Fintype m] [∀ j, Fintype (T j)] [DecidableEq n] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (c : ι_x → n → ℝ) (d : ι_u → m → ℝ) (x₀ : n → ℝ)
    (Um : ∀ j, Matrix m (T j) ℝ) (Xm Xp : ∀ j, Matrix n (T j) ℝ)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α η ε : ℝ) :
    IsPolytopicSdpFeasible Q R c d x₀ Um Xm Xp N L α η ε =
      (N.IsSymm ∧ N.PosDef ∧ 0 < α ∧ 0 < η ∧ 0 < ε ∧
        (initialEllipsoidLMIBlock x₀ N).PosDef ∧
        (∀ j : J, (nominalStabLMIBlock Q R (Um j) (Xm j) (Xp j) N L α η ε).PosDef) ∧
        (costBoundLMIBlock Q R N L α).PosDef ∧
        ∀ i : ι_x ⊕ ι_u, (constraintLMIBlock c d N L i).PosDef) := by rfl

@[simp, grind =]
theorem isPolytopicSdpFeasible_iff {J n m ι_x ι_u : Type*} {T : J → Type*}
    [Fintype n] [Fintype m] [∀ j, Fintype (T j)] [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {c : ι_x → n → ℝ} {d : ι_u → m → ℝ} {x₀ : n → ℝ}
    {Um : ∀ j, Matrix m (T j) ℝ} {Xm Xp : ∀ j, Matrix n (T j) ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ} :
    IsPolytopicSdpFeasible Q R c d x₀ Um Xm Xp N L α η ε ↔
      N.IsSymm ∧ N.PosDef ∧ 0 < α ∧ 0 < η ∧ 0 < ε ∧
        (initialEllipsoidLMIBlock x₀ N).PosDef ∧
        (∀ j : J, (nominalStabLMIBlock Q R (Um j) (Xm j) (Xp j) N L α η ε).PosDef) ∧
        (costBoundLMIBlock Q R N L α).PosDef ∧
        ∀ i : ι_x ⊕ ι_u, (constraintLMIBlock c d N L i).PosDef := by rfl

/-- Any feasible solution of `IsPolytopicSdpFeasible` specializes to `IsNominalSdpFeasible` at
each vertex `j : J`. -/
theorem IsPolytopicSdpFeasible.isNominalSdpFeasible {J n m ι_x ι_u : Type*} {T : J → Type*}
    [Fintype n] [Fintype m] [∀ j, Fintype (T j)] [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {c : ι_x → n → ℝ} {d : ι_u → m → ℝ} {x₀ : n → ℝ}
    {Um : ∀ j, Matrix m (T j) ℝ} {Xm Xp : ∀ j, Matrix n (T j) ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ}
    (hfeas : IsPolytopicSdpFeasible Q R c d x₀ Um Xm Xp N L α η ε) (j : J) :
    IsNominalSdpFeasible Q R c d x₀ (Um j) (Xm j) (Xp j) N L α η ε := by
  rcases isPolytopicSdpFeasible_iff.mp hfeas with
    ⟨hNs, hN, hα, hη, hε, hInit, hStab, hCost, hConstr⟩
  exact isNominalSdpFeasible_iff.mpr ⟨hNs, hN, hα, hη, hε, hInit, hStab j, hCost, hConstr⟩

/-- Set of vertex families `vertex : J → Matrix n n ℝ × Matrix n m ℝ` certified by state
feedback `K`: every stationary model `(A, B) ∈ polytopicPlantHull vertex` is certified for
nominal MPC, and every time-varying LPV trajectory in `polytopicPlantHull vertex` converges to
zero, satisfies state/input constraints for all `k`, has summable stage cost, and achieves
infinite-horizon cost `≤ α`. -/
def lpvCertifiedVertexFamilies {J n m ι_x ι_u : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (c : ι_x → n → ℝ) (d : ι_u → m → ℝ)
    (x₀ : n → ℝ) (α : ℝ) (K : Matrix m n ℝ) :
    Set (J → Matrix n n ℝ × Matrix n m ℝ) :=
  {vertex |
    (∀ AB ∈ polytopicPlantHull vertex, AB ∈ mpcCertifiedSystems Q R c d x₀ α K) ∧
    ∀ sys : ℕ → Matrix n n ℝ × Matrix n m ℝ,
      (∀ k : ℕ, sys k ∈ polytopicPlantHull vertex) →
        Tendsto (lpvClosedLoopTrajectory sys K x₀) atTop (𝓝 0) ∧
        (∀ k : ℕ, lpvClosedLoopTrajectory sys K x₀ k ∈ stateConstraintSet c ∧
          K *ᵥ lpvClosedLoopTrajectory sys K x₀ k ∈ inputConstraintSet d) ∧
        Summable (fun k : ℕ ↦ stageCost Q R (lpvClosedLoopTrajectory sys K x₀ k)
          (K *ᵥ lpvClosedLoopTrajectory sys K x₀ k)) ∧
        infiniteHorizonCost Q R (lpvClosedLoopTrajectory sys K x₀)
          (fun k ↦ K *ᵥ lpvClosedLoopTrajectory sys K x₀ k) ≤ α}

theorem lpvCertifiedVertexFamilies_def {J n m ι_x ι_u : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (c : ι_x → n → ℝ) (d : ι_u → m → ℝ)
    (x₀ : n → ℝ) (α : ℝ) (K : Matrix m n ℝ) :
    lpvCertifiedVertexFamilies (J := J) Q R c d x₀ α K =
      {vertex |
        (∀ AB ∈ polytopicPlantHull vertex, AB ∈ mpcCertifiedSystems Q R c d x₀ α K) ∧
        ∀ sys : ℕ → Matrix n n ℝ × Matrix n m ℝ,
          (∀ k : ℕ, sys k ∈ polytopicPlantHull vertex) →
            Tendsto (lpvClosedLoopTrajectory sys K x₀) atTop (𝓝 0) ∧
            (∀ k : ℕ, lpvClosedLoopTrajectory sys K x₀ k ∈ stateConstraintSet c ∧
              K *ᵥ lpvClosedLoopTrajectory sys K x₀ k ∈ inputConstraintSet d) ∧
            Summable (fun k : ℕ ↦ stageCost Q R (lpvClosedLoopTrajectory sys K x₀ k)
              (K *ᵥ lpvClosedLoopTrajectory sys K x₀ k)) ∧
            infiniteHorizonCost Q R (lpvClosedLoopTrajectory sys K x₀)
              (fun k ↦ K *ᵥ lpvClosedLoopTrajectory sys K x₀ k) ≤ α} := by rfl

@[simp, grind =]
theorem mem_lpvCertifiedVertexFamilies_iff {J n m ι_x ι_u : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {c : ι_x → n → ℝ}
    {d : ι_u → m → ℝ} {x₀ : n → ℝ} {α : ℝ} {K : Matrix m n ℝ}
    {vertex : J → Matrix n n ℝ × Matrix n m ℝ} :
    vertex ∈ lpvCertifiedVertexFamilies Q R c d x₀ α K ↔
      (∀ AB ∈ polytopicPlantHull vertex, AB ∈ mpcCertifiedSystems Q R c d x₀ α K) ∧
      ∀ sys : ℕ → Matrix n n ℝ × Matrix n m ℝ,
        (∀ k : ℕ, sys k ∈ polytopicPlantHull vertex) →
          Tendsto (lpvClosedLoopTrajectory sys K x₀) atTop (𝓝 0) ∧
          (∀ k : ℕ, lpvClosedLoopTrajectory sys K x₀ k ∈ stateConstraintSet c ∧
            K *ᵥ lpvClosedLoopTrajectory sys K x₀ k ∈ inputConstraintSet d) ∧
          Summable (fun k : ℕ ↦ stageCost Q R (lpvClosedLoopTrajectory sys K x₀ k)
            (K *ᵥ lpvClosedLoopTrajectory sys K x₀ k)) ∧
          infiniteHorizonCost Q R (lpvClosedLoopTrajectory sys K x₀)
            (fun k ↦ K *ᵥ lpvClosedLoopTrajectory sys K x₀ k) ≤ α := by rfl

/-- **Data informativity for polytopic/LPV LMI-based robust MPC**: aligned with `IsInformativeFor`
over consistent vertex families `{vertex | IsVertexDataConsistent Um Xm Xp vertex}`. -/
def IsInformativeForPolytopicMPC {J n m ι_x ι_u : Type*} {T : J → Type*}
    [Fintype n] [Fintype m] [DecidableEq n]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (c : ι_x → n → ℝ) (d : ι_u → m → ℝ)
    (x₀ : n → ℝ) (Um : ∀ j, Matrix m (T j) ℝ) (Xm Xp : ∀ j, Matrix n (T j) ℝ)
    (α : ℝ) : Prop :=
  0 < α ∧
    IsInformativeFor {vertex | IsVertexDataConsistent Um Xm Xp vertex}
      (lpvCertifiedVertexFamilies Q R c d x₀ α)

theorem isInformativeForPolytopicMPC_def {J n m ι_x ι_u : Type*} {T : J → Type*}
    [Fintype n] [Fintype m] [DecidableEq n]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (c : ι_x → n → ℝ) (d : ι_u → m → ℝ)
    (x₀ : n → ℝ) (Um : ∀ j, Matrix m (T j) ℝ) (Xm Xp : ∀ j, Matrix n (T j) ℝ)
    (α : ℝ) :
    IsInformativeForPolytopicMPC Q R c d x₀ Um Xm Xp α =
      (0 < α ∧
        IsInformativeFor {vertex | IsVertexDataConsistent Um Xm Xp vertex}
          (lpvCertifiedVertexFamilies Q R c d x₀ α)) := by rfl

@[simp, grind =]
theorem isInformativeForPolytopicMPC_iff {J n m ι_x ι_u : Type*} {T : J → Type*}
    [Fintype n] [Fintype m] [DecidableEq n]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {c : ι_x → n → ℝ} {d : ι_u → m → ℝ}
    {x₀ : n → ℝ} {Um : ∀ j, Matrix m (T j) ℝ} {Xm Xp : ∀ j, Matrix n (T j) ℝ} {α : ℝ} :
    IsInformativeForPolytopicMPC Q R c d x₀ Um Xm Xp α ↔
      0 < α ∧ ∃ K : Matrix m n ℝ,
        {vertex : J → Matrix n n ℝ × Matrix n m ℝ |
          IsVertexDataConsistent Um Xm Xp vertex} ⊆
          lpvCertifiedVertexFamilies Q R c d x₀ α K := by
  rw [isInformativeForPolytopicMPC_def, isInformativeFor_iff]

end PolytopicSDPDefinitions

/-! ### 3. Convexity of the Lyapunov Schur Block over the Polytope -/

section PolytopicConvexity

/-- **Convexity of the Schur--Lyapunov LMI block** (`Sec4.tex`, lines 89--91): for fixed
$S, N \in \mathbb{R}^{n \times n}$ and $L \in \mathbb{R}^{m \times n}$, the set of system pairs
$(A, B)$ satisfying
$\begin{bmatrix} S & (A N + B L)^\top \\ A N + B L & N \end{bmatrix} \succ 0$ is convex. -/
theorem convex_lyapunovSchurBlock_posDef {n m : Type*} [Fintype n] [Fintype m]
    (S N : Matrix n n ℝ) (L : Matrix m n ℝ) :
    Convex ℝ {AB : Matrix n n ℝ × Matrix n m ℝ |
      (fromBlocks S (AB.1 * N + AB.2 * L)ᵀ (AB.1 * N + AB.2 * L) N).PosDef} := by
  refine convex_iff_forall_pos.mpr fun ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ a b ha hb hab ↦ ?_
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add] at h₁ h₂ ⊢
  have hcomb :
      fromBlocks S ((a • A₁ + b • A₂) * N + (a • B₁ + b • B₂) * L)ᵀ
          ((a • A₁ + b • A₂) * N + (a • B₁ + b • B₂) * L) N =
        a • fromBlocks S (A₁ * N + B₁ * L)ᵀ (A₁ * N + B₁ * L) N +
          b • fromBlocks S (A₂ * N + B₂ * L)ᵀ (A₂ * N + B₂ * L) N := by
    have hM :
        (a • A₁ + b • A₂) * N + (a • B₁ + b • B₂) * L =
          a • (A₁ * N + B₁ * L) + b • (A₂ * N + B₂ * L) := by
      simp only [Matrix.add_mul, Matrix.smul_mul, smul_add]
      abel
    have hS : a • S + b • S = S := by rw [← add_smul, hab, one_smul]
    have hN : a • N + b • N = N := by rw [← add_smul, hab, one_smul]
    rw [hM, transpose_add, transpose_smul, transpose_smul,
      fromBlocks_smul, fromBlocks_smul, fromBlocks_add, hS, hN]
  rw [hcomb]
  exact (h₁.smul ha).add (h₂.smul hb)

/-- Propagation of the per-vertex stability LMIs across the entire polytopic convex hull via
`convexHull_min`: every `(A, B) ∈ polytopicPlantHull vertex` satisfies the $(2 \times 2)$
Lyapunov Schur block positivity condition. -/
theorem lyapunovSchurBlock_posDef_of_polytopicStabLMIBlock {J n m : Type*} {T : J → Type*}
    [Fintype n] [Fintype m] [∀ j, Fintype (T j)] [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Um : ∀ j, Matrix m (T j) ℝ} {Xm Xp : ∀ j, Matrix n (T j) ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ}
    {vertex : J → Matrix n n ℝ × Matrix n m ℝ} {AB : Matrix n n ℝ × Matrix n m ℝ}
    (hN : N.PosDef) (hα : 0 < α) (hη : 0 < η) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hStab : ∀ j : J, (nominalStabLMIBlock Q R (Um j) (Xm j) (Xp j) N L α η ε).PosDef)
    (hcons : IsVertexDataConsistent Um Xm Xp vertex)
    (hAB : AB ∈ polytopicPlantHull vertex) :
    let S := N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)
    (fromBlocks S (AB.1 * N + AB.2 * L)ᵀ (AB.1 * N + AB.2 * L) N).PosDef := by
  let S := N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)
  refine convexHull_min ?_ (convex_lyapunovSchurBlock_posDef S N L) hAB
  rintro _ ⟨j, rfl⟩
  exact (lyapunovSchurBlock_posDef_of_nominalStabLMIBlock hN hα hη hQ hR (hStab j)
    (hcons j)).2.2

/-- Common quadratic Stein--Lyapunov inequality and Schur stability for every `(A, B)` in the
polytope `polytopicPlantHull vertex` under `IsPolytopicSdpFeasible` and
`IsVertexDataConsistent`. -/
theorem stein_lyapunov_posDef_of_mem_polytopicPlantHull {J n m ι_x ι_u : Type*} {T : J → Type*}
    [Fintype n] [Fintype m] [∀ j, Fintype (T j)] [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {c : ι_x → n → ℝ} {d : ι_u → m → ℝ} {x₀ : n → ℝ}
    {Um : ∀ j, Matrix m (T j) ℝ} {Xm Xp : ∀ j, Matrix n (T j) ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ}
    {vertex : J → Matrix n n ℝ × Matrix n m ℝ} {AB : Matrix n n ℝ × Matrix n m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hfeas : IsPolytopicSdpFeasible Q R c d x₀ Um Xm Xp N L α η ε)
    (hcons : IsVertexDataConsistent Um Xm Xp vertex)
    (hAB : AB ∈ polytopicPlantHull vertex) :
    let P := α • N⁻¹
    let K := L * N⁻¹
    (P - (AB.1 + AB.2 * K)ᵀ * P * (AB.1 + AB.2 * K) - (Q + Kᵀ * R * K)).PosDef ∧
      (AB.1 + AB.2 * K).IsSchurStable := by
  rcases isPolytopicSdpFeasible_iff.mp hfeas with
    ⟨_hNs, hN, hα, hη, _hε, _hInit, hStab, _hCost, _hConstr⟩
  have hBlk := lyapunovSchurBlock_posDef_of_polytopicStabLMIBlock hN hα hη hQ hR hStab hcons hAB
  exact stein_lyapunov_posDef_of_lyapunovSchurBlock hN hα hQ hR hBlk

end PolytopicConvexity

/-! ### 4. Main Polytopic/LPV Robust Data-Driven MPC Theorem and Online Feasibility -/

section MainTheorem

/-- **Theorem 4.1: Polytopic/LPV LMI-Based Robust Data-Driven MPC Synthesis**
(Section 4): if $Q \succ 0$, $R \succ 0$, and
$(N, L, \alpha, \eta, \varepsilon)$ is feasible for `IsPolytopicSdpFeasible`, then $K = L N^{-1}$
and common quadratic Lyapunov matrix $P = \alpha N^{-1}$ certify data informativity for polytopic
MPC and, for every consistent vertex family `vertex`, guarantee:
1. every stationary model $(A, B) \in \Omega = \mathrm{Co}(\mathrm{vertex})$ belongs to
   `mpcCertifiedSystems Q R c d x₀ α K` (in particular $A + B K$ is Schur stable); and
2. every **time-varying** LPV closed-loop trajectory driven by `sys k ∈ polytopicPlantHull vertex`
   converges asymptotically to $0$, satisfies strict quadratic Lyapunov decay away from $0$,
   satisfies all state and input constraints at all times $k \ge 0$, and has summable stage cost
   with infinite-horizon cost $\le x_0^\top P x_0 < \alpha$. -/
theorem theorem2_varying {J n m ι_x ι_u : Type*} {T : J → Type*}
    [Fintype n] [Fintype m] [∀ j, Fintype (T j)] [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    {c : ι_x → n → ℝ} {d : ι_u → m → ℝ} {x₀ : n → ℝ}
    {Um : ∀ j, Matrix m (T j) ℝ} {Xm Xp : ∀ j, Matrix n (T j) ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ}
    (hfeas : IsPolytopicSdpFeasible Q R c d x₀ Um Xm Xp N L α η ε) :
    let K : Matrix m n ℝ := L * N⁻¹
    let P : Matrix n n ℝ := α • N⁻¹
    IsInformativeForPolytopicMPC Q R c d x₀ Um Xm Xp α ∧
      ∀ vertex : J → Matrix n n ℝ × Matrix n m ℝ,
        IsVertexDataConsistent Um Xm Xp vertex →
          (∀ AB ∈ polytopicPlantHull vertex, AB ∈ mpcCertifiedSystems Q R c d x₀ α K) ∧
          ∀ sys : ℕ → Matrix n n ℝ × Matrix n m ℝ,
            (∀ k : ℕ, sys k ∈ polytopicPlantHull vertex) →
              let x : ℕ → n → ℝ := lpvClosedLoopTrajectory sys K x₀
              Tendsto x atTop (𝓝 0) ∧
                (∀ k : ℕ,
                  x (k + 1) ⬝ᵥ P *ᵥ x (k + 1) - x k ⬝ᵥ P *ᵥ x k ≤
                    -stageCost Q R (x k) (K *ᵥ x k)) ∧
                (∀ k : ℕ, x k ≠ 0 →
                  x (k + 1) ⬝ᵥ P *ᵥ x (k + 1) - x k ⬝ᵥ P *ᵥ x k <
                    -stageCost Q R (x k) (K *ᵥ x k)) ∧
                (∀ k : ℕ,
                  x k ∈ stateConstraintSet c ∧ K *ᵥ x k ∈ inputConstraintSet d) ∧
                Summable (fun k : ℕ ↦ stageCost Q R (x k) (K *ᵥ x k)) ∧
                infiniteHorizonCost Q R x (fun k ↦ K *ᵥ x k) ≤ x₀ ⬝ᵥ P *ᵥ x₀ ∧
                infiniteHorizonCost Q R x (fun k ↦ K *ᵥ x k) < α := by
  rcases isPolytopicSdpFeasible_iff.mp hfeas with
    ⟨_hNs, hN, hα, _hη, _hε, hInit, _hStab, _hCost, hConstr⟩
  let K : Matrix m n ℝ := L * N⁻¹
  let P : Matrix n n ℝ := α • N⁻¹
  have hP : P.PosDef := hN.inv.smul hα
  have hV0 : x₀ ⬝ᵥ P *ᵥ x₀ < α := ((initialEllipsoidLMIBlock_posDef_iff hα).mp hInit).2
  have hLPV :
      ∀ (vertex : J → Matrix n n ℝ × Matrix n m ℝ),
        IsVertexDataConsistent Um Xm Xp vertex →
          ∀ (sys : ℕ → Matrix n n ℝ × Matrix n m ℝ),
            (∀ k : ℕ, sys k ∈ polytopicPlantHull vertex) →
              let x : ℕ → n → ℝ := lpvClosedLoopTrajectory sys K x₀
              Tendsto x atTop (𝓝 0) ∧
                (∀ k : ℕ,
                  x (k + 1) ⬝ᵥ P *ᵥ x (k + 1) - x k ⬝ᵥ P *ᵥ x k ≤
                    -stageCost Q R (x k) (K *ᵥ x k)) ∧
                (∀ k : ℕ, x k ≠ 0 →
                  x (k + 1) ⬝ᵥ P *ᵥ x (k + 1) - x k ⬝ᵥ P *ᵥ x k <
                    -stageCost Q R (x k) (K *ᵥ x k)) ∧
                (∀ k : ℕ,
                  x k ∈ stateConstraintSet c ∧ K *ᵥ x k ∈ inputConstraintSet d) ∧
                Summable (fun k : ℕ ↦ stageCost Q R (x k) (K *ᵥ x k)) ∧
                infiniteHorizonCost Q R x (fun k ↦ K *ᵥ x k) ≤ x₀ ⬝ᵥ P *ᵥ x₀ ∧
                infiniteHorizonCost Q R x (fun k ↦ K *ᵥ x k) < α := by
    intro vertex hcons sys hsys
    let x : ℕ → n → ℝ := lpvClosedLoopTrajectory sys K x₀
    have hStein : ∀ k : ℕ,
        (P - ((sys k).1 + (sys k).2 * K)ᵀ * P * ((sys k).1 + (sys k).2 * K) -
          (Q + Kᵀ * R * K)).PosDef := fun k ↦
      (stein_lyapunov_posDef_of_mem_polytopicPlantHull hQ.posSemidef hR.posSemidef hfeas hcons
        (hsys k)).1
    have hstep : ∀ k : ℕ,
        x (k + 1) ⬝ᵥ P *ᵥ x (k + 1) - x k ⬝ᵥ P *ᵥ x k ≤
          -stageCost Q R (x k) (K *ᵥ x k) := by
      intro k
      simpa only [x, lpvClosedLoopTrajectory_succ] using
        (lyapunov_step_of_stein_posDef (hStein k) (x k)).1
    have hstrict : ∀ k : ℕ, x k ≠ 0 →
        x (k + 1) ⬝ᵥ P *ᵥ x (k + 1) - x k ⬝ᵥ P *ᵥ x k <
          -stageCost Q R (x k) (K *ᵥ x k) := by
      intro k hxk
      simpa only [x, lpvClosedLoopTrajectory_succ] using
        (lyapunov_step_of_stein_posDef (hStein k) (x k)).2 hxk
    have hV0' : x 0 ⬝ᵥ P *ᵥ x 0 < α := by
      simpa only [x, lpvClosedLoopTrajectory_zero] using hV0
    obtain ⟨hellip, hsum, hJ_le, hJ_lt⟩ :=
      infiniteHorizonCost_lt_of_lyapunov_decay hP hQ.posSemidef hR.posSemidef
        (u := fun k ↦ K *ᵥ x k) hV0' hstep
    have hJ_le' : infiniteHorizonCost Q R x (fun k ↦ K *ᵥ x k) ≤ x₀ ⬝ᵥ P *ᵥ x₀ := by
      simpa only [x, lpvClosedLoopTrajectory_zero] using hJ_le
    have htend : Tendsto x atTop (𝓝 0) :=
      tendsto_zero_of_summable_stageCost hQ hR.posSemidef hsum
    have hcon : ∀ k : ℕ, x k ∈ stateConstraintSet c ∧ K *ᵥ x k ∈ inputConstraintSet d :=
      fun k ↦ closedLoop_constraints_of_lmi hN hα hConstr (hellip k)
    exact ⟨htend, hstep, hstrict, hcon, hsum, hJ_le', hJ_lt⟩
  have hStat :
      ∀ (vertex : J → Matrix n n ℝ × Matrix n m ℝ),
        IsVertexDataConsistent Um Xm Xp vertex →
          ∀ AB ∈ polytopicPlantHull vertex, AB ∈ mpcCertifiedSystems Q R c d x₀ α K := by
    intro vertex hcons ⟨A, B⟩ hAB
    have hStable : (A + B * K).IsSchurStable :=
      (stein_lyapunov_posDef_of_mem_polytopicPlantHull hQ.posSemidef hR.posSemidef hfeas hcons
        hAB).2
    obtain ⟨_htend, _hstep, _hstrict, hcon, hsum, _hJ_le, hJ_lt⟩ :=
      hLPV vertex hcons (fun _ ↦ (A, B)) (fun _ ↦ hAB)
    rw [lpvClosedLoopTrajectory_const] at hcon hsum hJ_lt
    exact mem_mpcCertifiedSystems_iff.mpr ⟨hStable, hcon, hsum, hJ_lt.le⟩
  refine ⟨isInformativeForPolytopicMPC_iff.mpr ⟨hα, K, fun vertex hcons ↦ ?_⟩,
    fun vertex hcons ↦ ⟨hStat vertex hcons, hLPV vertex hcons⟩⟩
  refine mem_lpvCertifiedVertexFamilies_iff.mpr ⟨hStat vertex hcons, fun sys hsys ↦ ?_⟩
  obtain ⟨htend, _hstep, _hstrict, hcon, hsum, _hJ_le, hJ_lt⟩ := hLPV vertex hcons sys hsys
  exact ⟨htend, hcon, hsum, hJ_lt.le⟩

/-- Stationary-plant specialization of `theorem2_varying` for any `(A, B) ∈ polytopicPlantHull
vertex`, matching the full output shape of `theorem1_nominal`. -/
theorem theorem2_stationary {J n m ι_x ι_u : Type*} {T : J → Type*}
    [Fintype n] [Fintype m] [∀ j, Fintype (T j)] [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    {c : ι_x → n → ℝ} {d : ι_u → m → ℝ} {x₀ : n → ℝ}
    {Um : ∀ j, Matrix m (T j) ℝ} {Xm Xp : ∀ j, Matrix n (T j) ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ}
    (hfeas : IsPolytopicSdpFeasible Q R c d x₀ Um Xm Xp N L α η ε)
    {vertex : J → Matrix n n ℝ × Matrix n m ℝ}
    (hcons : IsVertexDataConsistent Um Xm Xp vertex)
    {AB : Matrix n n ℝ × Matrix n m ℝ} (hAB : AB ∈ polytopicPlantHull vertex) :
    let K : Matrix m n ℝ := L * N⁻¹
    let P : Matrix n n ℝ := α • N⁻¹
    let x : ℕ → n → ℝ := ltiClosedLoopTrajectory AB.1 AB.2 K x₀
    (AB.1 + AB.2 * K).IsSchurStable ∧
      Tendsto x atTop (𝓝 0) ∧
      (∀ k : ℕ,
        x (k + 1) ⬝ᵥ P *ᵥ x (k + 1) - x k ⬝ᵥ P *ᵥ x k ≤ -stageCost Q R (x k) (K *ᵥ x k)) ∧
      (∀ k : ℕ, x k ≠ 0 →
        x (k + 1) ⬝ᵥ P *ᵥ x (k + 1) - x k ⬝ᵥ P *ᵥ x k < -stageCost Q R (x k) (K *ᵥ x k)) ∧
      (∀ k : ℕ, x k ∈ stateConstraintSet c ∧ K *ᵥ x k ∈ inputConstraintSet d) ∧
      Summable (fun k : ℕ ↦ stageCost Q R (x k) (K *ᵥ x k)) ∧
      infiniteHorizonCost Q R x (fun k ↦ K *ᵥ x k) ≤ x₀ ⬝ᵥ P *ᵥ x₀ ∧
      infiniteHorizonCost Q R x (fun k ↦ K *ᵥ x k) < α := by
  obtain ⟨_hInfo, hMain⟩ := theorem2_varying hQ hR hfeas
  obtain ⟨hStat, hLPV⟩ := hMain vertex hcons
  have hStable : (AB.1 + AB.2 * (L * N⁻¹)).IsSchurStable :=
    (mem_mpcCertifiedSystems_iff.mp (hStat AB hAB)).1
  obtain ⟨htend, hstep, hstrict, hcon, hsum, hJ_le, hJ_lt⟩ :=
    hLPV (fun _ ↦ AB) (fun _ ↦ hAB)
  rw [lpvClosedLoopTrajectory_const] at htend hstep hstrict hcon hsum hJ_le hJ_lt
  exact ⟨hStable, htend, hstep, hstrict, hcon, hsum, hJ_le, hJ_lt⟩

/-- Online recursive state feasibility of the polytopic SDP along any time-varying closed-loop
LPV trajectory inside `polytopicPlantHull vertex`. -/
theorem IsPolytopicSdpFeasible.along_trajectory {J n m ι_x ι_u : Type*} {T : J → Type*}
    [Fintype n] [Fintype m] [∀ j, Fintype (T j)] [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {c : ι_x → n → ℝ} {d : ι_u → m → ℝ} {x₀ : n → ℝ}
    {Um : ∀ j, Matrix m (T j) ℝ} {Xm Xp : ∀ j, Matrix n (T j) ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ}
    (hfeas : IsPolytopicSdpFeasible Q R c d x₀ Um Xm Xp N L α η ε)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {vertex : J → Matrix n n ℝ × Matrix n m ℝ}
    (hcons : IsVertexDataConsistent Um Xm Xp vertex)
    {sys : ℕ → Matrix n n ℝ × Matrix n m ℝ}
    (hsys : ∀ k : ℕ, sys k ∈ polytopicPlantHull vertex)
    (k : ℕ) :
    IsPolytopicSdpFeasible Q R c d (lpvClosedLoopTrajectory sys (L * N⁻¹) x₀ k)
      Um Xm Xp N L α η ε := by
  rcases isPolytopicSdpFeasible_iff.mp hfeas with
    ⟨hNs, hN, hα, hη, hε, hInit, hStab, hCost, hConstr⟩
  let K : Matrix m n ℝ := L * N⁻¹
  let P : Matrix n n ℝ := α • N⁻¹
  let x : ℕ → n → ℝ := lpvClosedLoopTrajectory sys K x₀
  have hV0 : x 0 ⬝ᵥ P *ᵥ x 0 < α := by
    simpa only [x, lpvClosedLoopTrajectory_zero] using
      ((initialEllipsoidLMIBlock_posDef_iff hα).mp hInit).2
  have hVk : x k ⬝ᵥ P *ᵥ x k ≤ x 0 ⬝ᵥ P *ᵥ x 0 := by
    induction k with
    | zero => exact le_rfl
    | succ j ih =>
      have hStein :=
        (stein_lyapunov_posDef_of_mem_polytopicPlantHull hQ hR hfeas hcons (hsys j)).1
      have hstep :
          x (j + 1) ⬝ᵥ P *ᵥ x (j + 1) - x j ⬝ᵥ P *ᵥ x j ≤
            -stageCost Q R (x j) (K *ᵥ x j) := by
        simpa only [x, lpvClosedLoopTrajectory_succ] using
          (lyapunov_step_of_stein_posDef hStein (x j)).1
      have hsc : 0 ≤ stageCost Q R (x j) (K *ᵥ x j) := stageCost_nonneg hQ hR (x j) (K *ᵥ x j)
      linarith
  have hInit_k : (initialEllipsoidLMIBlock (x k) N).PosDef :=
    (initialEllipsoidLMIBlock_posDef_iff hα).mpr ⟨hN, hVk.trans_lt hV0⟩
  exact isPolytopicSdpFeasible_iff.mpr ⟨hNs, hN, hα, hη, hε, hInit_k, hStab, hCost, hConstr⟩

/-- Appending additional input-state experiment columns at each vertex preserves
`IsPolytopicSdpFeasible` with the identical decision tuple $(N, L, \alpha, \eta, \varepsilon)$. -/
theorem IsPolytopicSdpFeasible.append_data {J n m ι_x ι_u : Type*} {T₁ T₂ : J → Type*}
    [Fintype n] [Fintype m] [∀ j, Fintype (T₁ j)] [∀ j, Fintype (T₂ j)]
    [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {c : ι_x → n → ℝ} {d : ι_u → m → ℝ} {x₀ : n → ℝ}
    {Um₁ : ∀ j, Matrix m (T₁ j) ℝ} (Um₂ : ∀ j, Matrix m (T₂ j) ℝ)
    {Xm₁ : ∀ j, Matrix n (T₁ j) ℝ} (Xm₂ : ∀ j, Matrix n (T₂ j) ℝ)
    {Xp₁ : ∀ j, Matrix n (T₁ j) ℝ} (Xp₂ : ∀ j, Matrix n (T₂ j) ℝ)
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ}
    (hfeas : IsPolytopicSdpFeasible Q R c d x₀ Um₁ Xm₁ Xp₁ N L α η ε) :
    IsPolytopicSdpFeasible Q R c d x₀
      (fun j ↦ fromCols (Um₁ j) (Um₂ j))
      (fun j ↦ fromCols (Xm₁ j) (Xm₂ j))
      (fun j ↦ fromCols (Xp₁ j) (Xp₂ j))
      N L α η ε := by
  rcases isPolytopicSdpFeasible_iff.mp hfeas with
    ⟨hNs, hN, hα, hη, hε, hInit, hStab, hCost, hConstr⟩
  exact isPolytopicSdpFeasible_iff.mpr
    ⟨hNs, hN, hα, hη, hε, hInit,
      fun j ↦ nominalStabLMIBlock_posDef_fromCols (Um₂ j) (Xm₂ j) (Xp₂ j) hε.le (hStab j),
      hCost, hConstr⟩

end MainTheorem

end Papers.arxiv_2303_04777
