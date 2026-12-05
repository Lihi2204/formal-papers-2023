module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianyi Zeng, "An Explicit Fourth-Order
   Hybrid-Variable Method for Euler Equations with A Residual-Consistent Viscosity",
   arXiv:2308.10357, https://arxiv.org/abs/2308.10357v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10357.Defs
public import Papers.arxiv_2308_10357.Extensions2D
public import Papers.arxiv_2308_10357.EulerBridge2D

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boundary Stability ODEs, 2D Symmetric Boundary Quadratures, and 2D Slippery Wall BCs
(`arXiv:2308.10357v1`, §5)

Formalization of the remaining compiled Section 5 components from Xianyi Zeng, *An Explicit
Fourth-Order Hybrid-Variable Method for Euler Equations with A Residual-Consistent Viscosity*
(`arXiv:2308.10357v1`), proved under standard Lean axioms.

## Main declarations

* `advectionStateVec`, `cauchyAdvectionLin1D`, `cauchyAdvectionMatrix1D`, `ibvpAdvectionLin1D`,
  `ibvpAdvectionMatrix1D`, `cauchyAdvectionMatrix1D_mulVec_eq_hv`,
  `ibvpAdvectionMatrix1D_mulVec_eq_hv`, `cauchyAdvectionMatrix1D_mulVec_ones`,
  `cauchyAdvectionMatrix1D_mulVec_nodal_ones`, `ibvpAdvectionMatrix1D_ker_eq_zero`,
  `ibvpAdvectionMatrix1D_det_ne_zero`, `ibvpAdvectionMatrix1D_not_isRoot_zero`: semi-discrete
  linear ODE matrix `D` for `w_t - w_x = 0` on `[0, 1]` comparing periodic Cauchy BC vs. Dirichlet
  IBVP (`eq:ext_bc_ode`, `fg:ext_bc_eigs`), plus `N = 20` and `N = 100` specializations.
* `edgeFluxYBcRight2D`, `edgeFluxXBcTop2D`, `edgeAvgHorizBcTop02D`, `edgeAvgHorizBcTop12D`,
  `edgeAvgVertBcLeft02D`, `edgeAvgVertBcLeft12D`, `edgeAvgVertBcRight02D`,
  `edgeAvgVertBcRight12D`: third-order right/top boundary edge fluxes and remaining 6 boundary
  edge-average reconstructions with quadratic exactness (`section_ext.tex` L85, L110).
* `wallNodeProjectX2D`, `wallNodeProjectY2D`, `wallGhostStateX2D`, `wallGhostStateY2D`:
  2D slippery wall nodal projection and ghost reflection with pressure/tangential-velocity
  invariance, normal-flux zeroing, ghost flux reflection symmetry, and wall-edge normal momentum
  cancellation (`section_ext.tex` L112).

## Source correspondence

* `section_ext.tex`:
  - `eq:ext_bc_ode`, `fg:ext_bc_eigs` (L13–26): `cauchyAdvectionMatrix1D`,
    `ibvpAdvectionMatrix1D` and eigenvalue/invertibility theorems.
  - `section_ext.tex` L85, L110: `edgeFluxYBcRight2D`, `edgeFluxXBcTop2D`,
    `edgeAvgHorizBcTop*2D`, `edgeAvgVertBc*2D`.
  - `section_ext.tex` L112: `wallNodeProject{X,Y}2D`, `wallGhostState{X,Y}2D`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10357

open scoped Matrix

/-! ### 1. Semi-Discrete 1D Advection ODE Matrix `U' = (1/h) D U` (`eq:ext_bc_ode`) -/

section AdvectionODE1D

/-- Combined semi-discrete solution vector `U = [w̄_{1/2}, ..., w̄_{N-1/2}, w_0, ..., w_{N-1}]`
(`section_ext.tex` L15). -/
def advectionStateVec {N : ℕ} (wCell wNode : Fin N → ℝ) : Fin (N + N) → ℝ :=
  Fin.append wCell wNode

theorem advectionStateVec_def {N : ℕ} (wCell wNode : Fin N → ℝ) :
    advectionStateVec wCell wNode = Fin.append wCell wNode := by rfl

@[simp]
theorem advectionStateVec_cell {N : ℕ} (wCell wNode : Fin N → ℝ) (j : Fin N) :
    advectionStateVec wCell wNode (Fin.castAdd N j) = wCell j := by
  simp [advectionStateVec_def]

@[simp]
theorem advectionStateVec_addNat {N : ℕ} (wCell wNode : Fin N → ℝ) (j : Fin N) :
    advectionStateVec wCell wNode (j.addNat N) = wNode j := by
  rw [advectionStateVec_def, ← Fin.natAdd_eq_addNat, Fin.append_right]

theorem advectionStateVec_node {N : ℕ} (wCell wNode : Fin N → ℝ) (j : Fin N) :
    advectionStateVec wCell wNode (Fin.natAdd N j) = wNode j := by
  rw [advectionStateVec_def, Fin.append_right]

private lemma append_eq_iff {N : ℕ} {U V : Fin (N + N) → ℝ} :
    U = V ↔ (∀ j : Fin N, U (Fin.castAdd N j) = V (Fin.castAdd N j)) ∧
      (∀ j : Fin N, U (Fin.natAdd N j) = V (Fin.natAdd N j)) := by
  constructor
  · intro h; subst h; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rintro ⟨hc, hn⟩
    ext i
    exact Fin.addCases (motive := fun k ↦ U k = V k) hc hn i

private noncomputable def cauchyAdvectionFun1D (N : ℕ) [NeZero N] (U : Fin (N + N) → ℝ) :
    Fin (N + N) → ℝ :=
  Fin.addCases
    (fun j : Fin N ↦
      U (Fin.natAdd N ⟨(j.1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩) -
        U (Fin.natAdd N j))
    (fun j : Fin N ↦
      -(1 / 2 : ℝ) * U (Fin.castAdd N ⟨(j.1 + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩) -
        2 * U (Fin.natAdd N j) + (7 / 2 : ℝ) * U (Fin.castAdd N j) -
        U (Fin.natAdd N ⟨(j.1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩))

/-- Periodic Cauchy linear operator `D` in `U' = (1/h) D U` for `w_t - w_x = 0` (`eq:ext_bc_ode`).
Cell `j` yields `w_{j+1} - w_j`; node `j` yields
`-(1/2) w̄_{j-1/2} - 2 w_j + (7/2) w̄_{j+1/2} - w_{j+1}` modulo `N`. -/
noncomputable def cauchyAdvectionLin1D (N : ℕ) [NeZero N] :
    (Fin (N + N) → ℝ) →ₗ[ℝ] (Fin (N + N) → ℝ) where
  toFun := cauchyAdvectionFun1D N
  map_add' U V := by
    rw [append_eq_iff]
    constructor <;> intro j <;> dsimp only [cauchyAdvectionFun1D, Pi.add_apply]
    · rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left]; ring
    · rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]; ring
  map_smul' c U := by
    rw [append_eq_iff]
    constructor <;> intro j <;>
      dsimp only [cauchyAdvectionFun1D, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    · rw [Fin.addCases_left, Fin.addCases_left]; ring
    · rw [Fin.addCases_right, Fin.addCases_right]; ring

/-- Matrix `D` of the periodic Cauchy advection semi-discretization (`eq:ext_bc_ode`). -/
noncomputable def cauchyAdvectionMatrix1D (N : ℕ) [NeZero N] :
    Matrix (Fin (N + N)) (Fin (N + N)) ℝ :=
  LinearMap.toMatrix' (cauchyAdvectionLin1D N)

theorem cauchyAdvectionMatrix1D_def (N : ℕ) [NeZero N] :
    cauchyAdvectionMatrix1D N = LinearMap.toMatrix' (cauchyAdvectionLin1D N) := by rfl

theorem cauchyAdvectionMatrix1D_mulVec_cell (N : ℕ) [NeZero N] (U : Fin (N + N) → ℝ)
    (j : Fin N) :
    (cauchyAdvectionMatrix1D N *ᵥ U) (Fin.castAdd N j) =
      U (Fin.natAdd N ⟨(j.1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩) - U (Fin.natAdd N j) := by
  rw [cauchyAdvectionMatrix1D_def, LinearMap.toMatrix'_mulVec]
  dsimp only [cauchyAdvectionLin1D, LinearMap.coe_mk, AddHom.coe_mk, cauchyAdvectionFun1D]
  rw [Fin.addCases_left]

theorem cauchyAdvectionMatrix1D_mulVec_node (N : ℕ) [NeZero N] (U : Fin (N + N) → ℝ)
    (j : Fin N) :
    (cauchyAdvectionMatrix1D N *ᵥ U) (Fin.natAdd N j) =
      -(1 / 2 : ℝ) * U (Fin.castAdd N ⟨(j.1 + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩) -
        2 * U (Fin.natAdd N j) + (7 / 2 : ℝ) * U (Fin.castAdd N j) -
        U (Fin.natAdd N ⟨(j.1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩) := by
  rw [cauchyAdvectionMatrix1D_def, LinearMap.toMatrix'_mulVec]
  dsimp only [cauchyAdvectionLin1D, LinearMap.coe_mk, AddHom.coe_mk, cauchyAdvectionFun1D]
  rw [Fin.addCases_right]

private noncomputable def ibvpAdvectionFun1D (N : ℕ) (U : Fin (N + N) → ℝ) :
    Fin (N + N) → ℝ :=
  Fin.addCases
    (fun j : Fin N ↦
      (if h1 : j.1 + 1 < N then U (Fin.natAdd N ⟨j.1 + 1, h1⟩) else 0) - U (Fin.natAdd N j))
    (fun j : Fin N ↦
      if hj0 : j.1 = 0 then
        -4 * U (Fin.natAdd N j) + 6 * U (Fin.castAdd N j) -
          2 * (if h1 : 1 < N then U (Fin.natAdd N ⟨1, h1⟩) else 0)
      else
        -(1 / 2 : ℝ) * U (Fin.castAdd N ⟨j.1 - 1, by omega⟩) - 2 * U (Fin.natAdd N j) +
          (7 / 2 : ℝ) * U (Fin.castAdd N j) -
          (if h1 : j.1 + 1 < N then U (Fin.natAdd N ⟨j.1 + 1, h1⟩) else 0))

/-- Homogeneous Dirichlet IBVP linear operator `D` in `U' = (1/h) D U` for `w_t - w_x = 0`
(`eq:ext_bc_ode`, `section_ext.tex:14–19`) with `w_N = 0` and left boundary DDO `ddoBoundaryLeft`
at node `j = 0`. -/
noncomputable def ibvpAdvectionLin1D (N : ℕ) :
    (Fin (N + N) → ℝ) →ₗ[ℝ] (Fin (N + N) → ℝ) where
  toFun := ibvpAdvectionFun1D N
  map_add' U V := by
    rw [append_eq_iff]
    constructor <;> intro j <;> dsimp only [ibvpAdvectionFun1D, Pi.add_apply]
    · rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left]
      split_ifs <;> ring
    · rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]
      split_ifs <;> ring
  map_smul' c U := by
    rw [append_eq_iff]
    constructor <;> intro j <;>
      dsimp only [ibvpAdvectionFun1D, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    · rw [Fin.addCases_left, Fin.addCases_left]
      split_ifs <;> ring
    · rw [Fin.addCases_right, Fin.addCases_right]
      split_ifs <;> ring

/-- Matrix `D` of the Dirichlet IBVP advection semi-discretization (`eq:ext_bc_ode`). -/
noncomputable def ibvpAdvectionMatrix1D (N : ℕ) :
    Matrix (Fin (N + N)) (Fin (N + N)) ℝ :=
  LinearMap.toMatrix' (ibvpAdvectionLin1D N)

theorem ibvpAdvectionMatrix1D_def (N : ℕ) :
    ibvpAdvectionMatrix1D N = LinearMap.toMatrix' (ibvpAdvectionLin1D N) := by rfl

theorem ibvpAdvectionMatrix1D_mulVec_cell (N : ℕ) (U : Fin (N + N) → ℝ) (j : Fin N) :
    (ibvpAdvectionMatrix1D N *ᵥ U) (Fin.castAdd N j) =
      (if h1 : j.1 + 1 < N then U (Fin.natAdd N ⟨j.1 + 1, h1⟩) else 0) -
        U (Fin.natAdd N j) := by
  rw [ibvpAdvectionMatrix1D_def, LinearMap.toMatrix'_mulVec]
  dsimp only [ibvpAdvectionLin1D, LinearMap.coe_mk, AddHom.coe_mk, ibvpAdvectionFun1D]
  rw [Fin.addCases_left]

theorem ibvpAdvectionMatrix1D_mulVec_node (N : ℕ) (U : Fin (N + N) → ℝ) (j : Fin N) :
    (ibvpAdvectionMatrix1D N *ᵥ U) (Fin.natAdd N j) =
      if hj0 : j.1 = 0 then
        -4 * U (Fin.natAdd N j) + 6 * U (Fin.castAdd N j) -
          2 * (if h1 : 1 < N then U (Fin.natAdd N ⟨1, h1⟩) else 0)
      else
        -(1 / 2 : ℝ) * U (Fin.castAdd N ⟨j.1 - 1, by omega⟩) - 2 * U (Fin.natAdd N j) +
          (7 / 2 : ℝ) * U (Fin.castAdd N j) -
          (if h1 : j.1 + 1 < N then U (Fin.natAdd N ⟨j.1 + 1, h1⟩) else 0) := by
  rw [ibvpAdvectionMatrix1D_def, LinearMap.toMatrix'_mulVec]
  dsimp only [ibvpAdvectionLin1D, LinearMap.coe_mk, AddHom.coe_mk, ibvpAdvectionFun1D]
  rw [Fin.addCases_right]

private lemma periodic_nat_mod {f : ℤ → ℝ} {N : ℕ}
    (hper : Function.Periodic f (N : ℤ)) (k : ℤ) :
    f (k % (N : ℤ)) = f k := by
  have hk : k % (N : ℤ) + (k / (N : ℤ)) * (N : ℤ) = k := by
    have := Int.emod_add_mul_ediv k (N : ℤ)
    linarith
  have hp := hper.int_mul (k / (N : ℤ)) (k % (N : ℤ))
  simpa [Int.cast_id, hk] using hp.symm

/-- Exact equivalence between `h⁻¹ • (cauchyAdvectionMatrix1D N *ᵥ U)` and the Section 2 HV cell
operator `hvSemiCellRhs1D` (with flux `F(w) = -w`) and rightward DDO `ddoRight` on `N`-periodic
fields. -/
theorem cauchyAdvectionMatrix1D_mulVec_eq_hv {N : ℕ} [NeZero N] (h : ℝ)
    {wCell wNode : ℤ → ℝ} (hperC : Function.Periodic wCell (N : ℤ))
    (hperN : Function.Periodic wNode (N : ℤ)) (j : Fin N) :
    let U := advectionStateVec (fun k : Fin N ↦ wCell k.1) (fun k : Fin N ↦ wNode k.1)
    (h⁻¹ • (cauchyAdvectionMatrix1D N *ᵥ U)) (Fin.castAdd N j) =
        -hvSemiCellRhs1D h (fun u : Fin 1 → ℝ ↦ -u) (fun k _ ↦ wNode k) (j : ℤ) 0 ∧
      (h⁻¹ • (cauchyAdvectionMatrix1D N *ᵥ U)) (Fin.natAdd N j) =
        ddoRight h wNode wCell (j : ℤ) := by
  intro U
  have hmod1 : wNode (((j.1 + 1) % N : ℕ) : ℤ) = wNode ((j : ℤ) + 1) := by
    rw [← periodic_nat_mod hperN ((j : ℤ) + 1)]
    congr 1
  have hmodm : wCell (((j.1 + N - 1) % N : ℕ) : ℤ) = wCell ((j : ℤ) - 1) := by
    rw [← periodic_nat_mod hperC ((j : ℤ) - 1)]
    congr 1
    rw [Int.natCast_emod]
    have hsub : ((j.1 + N - 1 : ℕ) : ℤ) = ((j : ℤ) - 1) + (N : ℤ) := by
      have hj : 1 ≤ j.1 + N := by have := NeZero.pos N; omega
      omega
    rw [hsub, Int.add_emod_right]
  constructor
  · simp only [Pi.smul_apply, smul_eq_mul, cauchyAdvectionMatrix1D_mulVec_cell, U,
      advectionStateVec_node, hmod1, Pi.neg_apply, hvSemiCellRhs1D_apply, div_eq_inv_mul]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul, cauchyAdvectionMatrix1D_mulVec_node, U,
      advectionStateVec_cell, advectionStateVec_node, hmod1, hmodm, ddoRight_real_apply,
      div_eq_inv_mul]

/-- Exact equivalence between `h⁻¹ • (ibvpAdvectionMatrix1D N *ᵥ U)` and the Dirichlet IBVP HV
system with `w_N = 0`: `hvSemiCellRhs1D` on cells, `ddoBoundaryLeft` at node `0`, and `ddoRight`
at nodes `1 ≤ j < N`. -/
theorem ibvpAdvectionMatrix1D_mulVec_eq_hv {N : ℕ} [NeZero N] (h : ℝ)
    {wCell wNode : ℤ → ℝ} (hDir : wNode (N : ℤ) = 0) (j : Fin N) :
    let U := advectionStateVec (fun k : Fin N ↦ wCell k.1) (fun k : Fin N ↦ wNode k.1)
    (h⁻¹ • (ibvpAdvectionMatrix1D N *ᵥ U)) (Fin.castAdd N j) =
        -hvSemiCellRhs1D h (fun u : Fin 1 → ℝ ↦ -u) (fun k _ ↦ wNode k) (j : ℤ) 0 ∧
      (j.1 = 0 →
        (h⁻¹ • (ibvpAdvectionMatrix1D N *ᵥ U)) (Fin.natAdd N j) =
          ddoBoundaryLeft h wNode wCell) ∧
      (0 < j.1 →
        (h⁻¹ • (ibvpAdvectionMatrix1D N *ᵥ U)) (Fin.natAdd N j) =
          ddoRight h wNode wCell (j : ℤ)) := by
  intro U
  have hnext :
      (if h1 : j.1 + 1 < N then wNode ((⟨j.1 + 1, h1⟩ : Fin N).1 : ℤ) else 0) =
        wNode ((j : ℤ) + 1) := by
    split_ifs with h1
    · congr 1
    · have hjN : (j : ℤ) + 1 = (N : ℤ) := by omega
      rw [hjN, hDir]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ibvpAdvectionMatrix1D_mulVec_cell, U,
      advectionStateVec_node, hnext, Pi.neg_apply, hvSemiCellRhs1D_apply, div_eq_inv_mul]
    ring
  · intro hj0
    have h0 : (j : ℤ) = 0 := by omega
    rw [Pi.smul_apply, smul_eq_mul, ibvpAdvectionMatrix1D_mulVec_node,
      dite_eq_left_of_eq_true (eq_true hj0)]
    dsimp only [U]
    rw [advectionStateVec_node, advectionStateVec_cell, h0]
    simp only [ddoBoundaryLeft_real_apply, div_eq_inv_mul]
    have h1eq' : (if h1 : 1 < N then U (Fin.natAdd N ⟨1, h1⟩) else 0) = wNode 1 := by
      dsimp only [U]
      by_cases h1 : 1 < N
      · rw [dite_eq_left_of_eq_true (eq_true h1), advectionStateVec_node]; rfl
      · have hN1 : (N : ℤ) = 1 := by have := NeZero.pos N; omega
        rw [dite_eq_right_of_eq_false (eq_false h1), ← hN1, hDir]
    rw [h1eq']
  · intro hjpos
    have hj0 : j.1 ≠ 0 := Nat.ne_of_gt hjpos
    have hprev : ((⟨j.1 - 1, by omega⟩ : Fin N).1 : ℤ) = (j : ℤ) - 1 := by dsimp; omega
    have hnext' :
        (if h1 : j.1 + 1 < N then U (Fin.natAdd N ⟨j.1 + 1, h1⟩) else 0) = wNode ((j : ℤ) + 1) := by
      dsimp only [U]
      by_cases h1 : j.1 + 1 < N
      · rw [dite_eq_left_of_eq_true (eq_true h1), advectionStateVec_node]; congr 1
      · have hjN : (j : ℤ) + 1 = (N : ℤ) := by omega
        rw [dite_eq_right_of_eq_false (eq_false h1), hjN, hDir]
    rw [Pi.smul_apply, smul_eq_mul, ibvpAdvectionMatrix1D_mulVec_node,
      dite_eq_right_of_eq_false (eq_false hj0), hnext']
    dsimp only [U]
    simp only [advectionStateVec_cell, advectionStateVec_node]
    rw [hprev, ddoRight_real_apply, div_eq_inv_mul]
    ring

private lemma isRoot_charpoly_of_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {μ : ℝ} {v : n → ℝ} (hv : v ≠ 0) (hAv : A *ᵥ v = μ • v) :
    A.charpoly.IsRoot μ := by
  have hmul : (μ • (1 : Matrix n n ℝ) - A) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv, sub_self]
  have hdet : (μ • (1 : Matrix n n ℝ) - A).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hmul⟩
  rw [Polynomial.IsRoot.def, Matrix.charpoly]
  have hev := RingHom.map_det (Polynomial.evalRingHom μ)
    (Matrix.scalar n Polynomial.X - A.map Polynomial.C)
  have hmat : (Polynomial.evalRingHom μ).mapMatrix
      (Matrix.scalar n Polynomial.X - A.map Polynomial.C) = μ • (1 : Matrix n n ℝ) - A := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    by_cases hij : i = j <;> simp [hij]
  change (Polynomial.evalRingHom μ) (Matrix.scalar n Polynomial.X - A.map Polynomial.C).det = 0
  rw [hev, hmat, hdet]

/-- The constant vector `1` lies in `ker (cauchyAdvectionMatrix1D N)`, witnessing the `(0, 0)`
spectrum point of the periodic Cauchy problem (`fg:ext_bc_eigs`). -/
theorem cauchyAdvectionMatrix1D_mulVec_ones (N : ℕ) [NeZero N] :
    cauchyAdvectionMatrix1D N *ᵥ (fun _ ↦ (1 : ℝ)) = 0 ∧
      (cauchyAdvectionMatrix1D N).charpoly.IsRoot 0 := by
  have hvec : cauchyAdvectionMatrix1D N *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [append_eq_iff]
    constructor <;> intro j
    · simp [cauchyAdvectionMatrix1D_mulVec_cell]
    · simp only [cauchyAdvectionMatrix1D_mulVec_node, Pi.zero_apply]; ring
  have hne : (fun _ : Fin (N + N) ↦ (1 : ℝ)) ≠ 0 := by
    intro h
    have h0 := congrFun h (Fin.castAdd N ⟨0, NeZero.pos N⟩)
    norm_num at h0
  exact ⟨hvec, isRoot_charpoly_of_mulVec _ hne (by simpa using hvec)⟩

/-- Nodal-ones mode `[0, 1]` is an exact `-3`-eigenvector of `cauchyAdvectionMatrix1D N`,
witnessing the `(-3, 0)` spectrum point in `fg:ext_bc_eigs`. -/
theorem cauchyAdvectionMatrix1D_mulVec_nodal_ones (N : ℕ) [NeZero N] :
    cauchyAdvectionMatrix1D N *ᵥ advectionStateVec 0 (fun _ ↦ (1 : ℝ)) =
        (-3 : ℝ) • advectionStateVec 0 (fun _ ↦ (1 : ℝ)) ∧
      (cauchyAdvectionMatrix1D N).charpoly.IsRoot (-3) := by
  set v : Fin (N + N) → ℝ := advectionStateVec 0 (fun _ ↦ (1 : ℝ))
  have hvec : cauchyAdvectionMatrix1D N *ᵥ v = (-3 : ℝ) • v := by
    rw [append_eq_iff]
    constructor <;> intro j
    · simp only [cauchyAdvectionMatrix1D_mulVec_cell, Pi.smul_apply, v, advectionStateVec_cell,
        advectionStateVec_node, Pi.zero_apply, smul_eq_mul]
      ring
    · simp only [cauchyAdvectionMatrix1D_mulVec_node, Pi.smul_apply, v, advectionStateVec_cell,
        advectionStateVec_node, Pi.zero_apply, smul_eq_mul]
      ring
  have hne : v ≠ 0 := by
    intro h
    have h0 := congrFun h (Fin.natAdd N ⟨0, NeZero.pos N⟩)
    simp only [v, advectionStateVec_node, Pi.zero_apply] at h0
    norm_num at h0
  exact ⟨hvec, isRoot_charpoly_of_mulVec _ hne hvec⟩

/-- Trivial kernel `ker (ibvpAdvectionMatrix1D N) = {0}`: homogeneous Dirichlet BC `w_N = 0` and
left boundary DDO eliminate the zero mode for every `N ≥ 1` (`eq:ext_bc_ode`, `fg:ext_bc_eigs`). -/
theorem ibvpAdvectionMatrix1D_ker_eq_zero (N : ℕ) (U : Fin (N + N) → ℝ)
    (hU : ibvpAdvectionMatrix1D N *ᵥ U = 0) : U = 0 := by
  have hcell : ∀ j : Fin N,
      (if h1 : j.1 + 1 < N then U (Fin.natAdd N ⟨j.1 + 1, h1⟩) else 0) -
        U (Fin.natAdd N j) = 0 := fun j ↦ by
    have := congrFun hU (Fin.castAdd N j)
    rwa [ibvpAdvectionMatrix1D_mulVec_cell, Pi.zero_apply] at this
  have hnode : ∀ j : Fin N,
      (if hj0 : j.1 = 0 then
        -4 * U (Fin.natAdd N j) + 6 * U (Fin.castAdd N j) -
          2 * (if h1 : 1 < N then U (Fin.natAdd N ⟨1, h1⟩) else 0)
      else
        -(1 / 2 : ℝ) * U (Fin.castAdd N ⟨j.1 - 1, by omega⟩) - 2 * U (Fin.natAdd N j) +
          (7 / 2 : ℝ) * U (Fin.castAdd N j) -
          (if h1 : j.1 + 1 < N then U (Fin.natAdd N ⟨j.1 + 1, h1⟩) else 0)) = 0 := fun j ↦ by
    have := congrFun hU (Fin.natAdd N j)
    rwa [ibvpAdvectionMatrix1D_mulVec_node, Pi.zero_apply] at this
  have hWNode_back : ∀ d : ℕ, ∀ j : Fin N, N - 1 - j.1 ≤ d → U (Fin.natAdd N j) = 0 := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hjN : ¬ j.1 + 1 < N := by omega
      have hc := hcell j
      rw [dite_eq_right_of_eq_false (eq_false hjN), zero_sub, neg_eq_zero] at hc
      exact hc
    | succ d ih =>
      intro j hj
      by_cases hj1 : j.1 + 1 < N
      · have hnext : U (Fin.natAdd N ⟨j.1 + 1, hj1⟩) = 0 := ih ⟨j.1 + 1, hj1⟩ (by dsimp; omega)
        have hc := hcell j
        rw [dite_eq_left_of_eq_true (eq_true hj1), hnext, zero_sub, neg_eq_zero] at hc
        exact hc
      · have hc := hcell j
        rw [dite_eq_right_of_eq_false (eq_false hj1), zero_sub, neg_eq_zero] at hc
        exact hc
  have hWNode : ∀ j : Fin N, U (Fin.natAdd N j) = 0 := fun j ↦ hWNode_back (N - 1) j (by omega)
  have hWCell_nat : ∀ k : ℕ, ∀ hk : k < N, U (Fin.castAdd N ⟨k, hk⟩) = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hn := hnode ⟨0, hk⟩
      have hj0 : (⟨0, hk⟩ : Fin N).1 = 0 := rfl
      rw [dite_eq_left_of_eq_true (eq_true hj0), hWNode ⟨0, hk⟩] at hn
      have h1z : (if h1 : 1 < N then U (Fin.natAdd N ⟨1, h1⟩) else 0) = 0 := by
        split_ifs with h1
        · exact hWNode ⟨1, h1⟩
        · rfl
      rw [h1z] at hn
      linarith
    | succ k ih =>
      intro hk
      have hn := hnode ⟨k + 1, hk⟩
      have hk0 : (⟨k + 1, hk⟩ : Fin N).1 ≠ 0 := by dsimp; omega
      have hprev : U (Fin.castAdd N ⟨(⟨k + 1, hk⟩ : Fin N).1 - 1, by dsimp; omega⟩) = 0 := by
        convert ih (by omega) using 3
        ext; dsimp
      have hnextz :
          (if h1 : (⟨k + 1, hk⟩ : Fin N).1 + 1 < N then
            U (Fin.natAdd N ⟨(⟨k + 1, hk⟩ : Fin N).1 + 1, h1⟩) else 0) = 0 := by
        split_ifs with h1
        · exact hWNode _
        · rfl
      rw [dite_eq_right_of_eq_false (eq_false hk0), hprev, hWNode ⟨k + 1, hk⟩, hnextz] at hn
      linarith
  rw [append_eq_iff]
  exact ⟨fun j ↦ hWCell_nat j.1 j.isLt, hWNode⟩

/-- Invertibility of the IBVP matrix `ibvpAdvectionMatrix1D N` (`det ≠ 0`) and elimination of the
zero eigenvalue (`¬ charpoly.IsRoot 0`), matching `fg:ext_bc_eigs`. -/
theorem ibvpAdvectionMatrix1D_det_ne_zero (N : ℕ) :
    (ibvpAdvectionMatrix1D N).det ≠ 0 := by
  intro hdet
  obtain ⟨U, hUne, hU0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hUne (ibvpAdvectionMatrix1D_ker_eq_zero N U hU0)

/-- The Dirichlet IBVP removes `(0, 0)` from the Cauchy spectrum (`¬ charpoly.IsRoot 0`). -/
theorem ibvpAdvectionMatrix1D_not_isRoot_zero (N : ℕ) :
    ¬ (ibvpAdvectionMatrix1D N).charpoly.IsRoot 0 := by
  intro hroot
  rw [Polynomial.IsRoot.def, Matrix.charpoly] at hroot
  have hev := RingHom.map_det (Polynomial.evalRingHom (0 : ℝ))
    (Matrix.scalar (Fin (N + N)) Polynomial.X - (ibvpAdvectionMatrix1D N).map Polynomial.C)
  have hmat : (Polynomial.evalRingHom (0 : ℝ)).mapMatrix
      (Matrix.scalar (Fin (N + N)) Polynomial.X - (ibvpAdvectionMatrix1D N).map Polynomial.C) =
      -(ibvpAdvectionMatrix1D N) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Matrix.neg_apply, map_sub, Polynomial.coe_evalRingHom,
      Polynomial.eval_C]
    by_cases hij : i = j <;> simp [hij]
  change (Polynomial.evalRingHom (0 : ℝ))
    (Matrix.scalar (Fin (N + N)) Polynomial.X - (ibvpAdvectionMatrix1D N).map Polynomial.C).det = 0
    at hroot
  rw [hev, hmat, Matrix.det_neg] at hroot
  have hdet0 : (ibvpAdvectionMatrix1D N).det = 0 := by
    rcases mul_eq_zero.mp hroot with hpow | hdet
    · exfalso; exact pow_ne_zero _ (by norm_num) hpow
    · exact hdet
  exact ibvpAdvectionMatrix1D_det_ne_zero N hdet0

/-- `N = 20` specialization (`fg:ext_bc_eigs`, left panel): Cauchy includes `0, -3` while IBVP
excludes `0`. -/
theorem advectionMatrix1D_n20_spectrum :
    (cauchyAdvectionMatrix1D 20).charpoly.IsRoot 0 ∧
      (cauchyAdvectionMatrix1D 20).charpoly.IsRoot (-3) ∧
      ¬ (ibvpAdvectionMatrix1D 20).charpoly.IsRoot 0 :=
  ⟨(cauchyAdvectionMatrix1D_mulVec_ones 20).2,
    (cauchyAdvectionMatrix1D_mulVec_nodal_ones 20).2,
    ibvpAdvectionMatrix1D_not_isRoot_zero 20⟩

/-- `N = 100` specialization (`fg:ext_bc_eigs`, right panel): Cauchy includes `0, -3` while IBVP
excludes `0`. -/
theorem advectionMatrix1D_n100_spectrum :
    (cauchyAdvectionMatrix1D 100).charpoly.IsRoot 0 ∧
      (cauchyAdvectionMatrix1D 100).charpoly.IsRoot (-3) ∧
      ¬ (ibvpAdvectionMatrix1D 100).charpoly.IsRoot 0 :=
  ⟨(cauchyAdvectionMatrix1D_mulVec_ones 100).2,
    (cauchyAdvectionMatrix1D_mulVec_nodal_ones 100).2,
    ibvpAdvectionMatrix1D_not_isRoot_zero 100⟩

end AdvectionODE1D

/-! ### 2. 2D Symmetric Boundary Fluxes and Edge-Average Reconstructions (`section_ext.tex`) -/

section SymmetricBoundary2D

private lemma exactCellAverage_cubic2 (a₀ a₁ a₂ : ℝ) {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    exactCellAverage h (fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2) j =
      a₀ + a₁ * (gridNode h j + h / 2) +
        a₂ * (gridNode h j ^ 2 + gridNode h j * h + h ^ 2 / 3) := by
  let F : ℝ → ℝ := fun x ↦ a₀ * x + a₁ / 2 * x ^ 2 + a₂ / 3 * x ^ 3
  have hderiv : ∀ x ∈ Set.uIcc (gridNode h j) (gridNode h (j + 1)),
      HasDerivAt F (a₀ + a₁ * x + a₂ * x ^ 2) x := fun x _ ↦
    (((hasDerivAt_id x).const_mul a₀).add ((hasDerivAt_pow 2 x).const_mul (a₁ / 2))).add
      ((hasDerivAt_pow 3 x).const_mul (a₂ / 3)) |>.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2)
      MeasureTheory.volume (gridNode h j) (gridNode h (j + 1)) :=
    (by fun_prop : Continuous fun x : ℝ ↦ a₀ + a₁ * x + a₂ * x ^ 2).intervalIntegrable _ _
  rw [exactCellAverage_apply, smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, gridNode_add_one]
  dsimp [F]; field_simp [hh]; ring

/-- Third-order right-boundary horizontal-edge flux quadrature `I_{Nx-1}^{Nx}|_k G`
(`section_ext.tex` L85): `(5/12) G_{Nx,k} + (2/3) G_{Nx-1,k} - (1/12) G_{Nx-2,k}`. -/
noncomputable def edgeFluxYBcRight2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : ℤ → ℤ → E) (Nx k : ℤ) : E :=
  (5 / 12 : ℝ) • G Nx k + (2 / 3 : ℝ) • G (Nx - 1) k - (1 / 12 : ℝ) • G (Nx - 2) k

theorem edgeFluxYBcRight2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : ℤ → ℤ → E) (Nx k : ℤ) :
    edgeFluxYBcRight2D G Nx k =
      (5 / 12 : ℝ) • G Nx k + (2 / 3 : ℝ) • G (Nx - 1) k - (1 / 12 : ℝ) • G (Nx - 2) k := by rfl

@[simp]
theorem edgeFluxYBcRight2D_real_apply (G : ℤ → ℤ → ℝ) (Nx k : ℤ) :
    edgeFluxYBcRight2D G Nx k =
      (5 / 12 : ℝ) * G Nx k + (2 / 3 : ℝ) * G (Nx - 1) k - (1 / 12 : ℝ) * G (Nx - 2) k := by rfl

theorem edgeFluxYBcRight2D_exact_quadratic (a₀ a₁ a₂ : ℝ) {hx : ℝ} (hhx : hx ≠ 0) (Nx k : ℤ) :
    let g : ℝ → ℝ := fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2
    edgeFluxYBcRight2D (fun m _ ↦ g (gridNode hx m)) Nx k =
      exactCellAverage hx g (Nx - 1) := by
  intro g
  rw [edgeFluxYBcRight2D_real_apply, exactCellAverage_cubic2 a₀ a₁ a₂ hhx (Nx - 1)]
  dsimp [g]; simp only [gridNode_apply]; push_cast; ring

/-- Third-order top-boundary vertical-edge flux quadrature `J_{Ny-1}^{Ny}|_k F`
(`section_ext.tex` L85): `(5/12) F_{k,Ny} + (2/3) F_{k,Ny-1} - (1/12) F_{k,Ny-2}`. -/
noncomputable def edgeFluxXBcTop2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : ℤ → ℤ → E) (k Ny : ℤ) : E :=
  (5 / 12 : ℝ) • F k Ny + (2 / 3 : ℝ) • F k (Ny - 1) - (1 / 12 : ℝ) • F k (Ny - 2)

theorem edgeFluxXBcTop2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : ℤ → ℤ → E) (k Ny : ℤ) :
    edgeFluxXBcTop2D F k Ny =
      (5 / 12 : ℝ) • F k Ny + (2 / 3 : ℝ) • F k (Ny - 1) - (1 / 12 : ℝ) • F k (Ny - 2) := by rfl

@[simp]
theorem edgeFluxXBcTop2D_real_apply (F : ℤ → ℤ → ℝ) (k Ny : ℤ) :
    edgeFluxXBcTop2D F k Ny =
      (5 / 12 : ℝ) * F k Ny + (2 / 3 : ℝ) * F k (Ny - 1) - (1 / 12 : ℝ) * F k (Ny - 2) := by rfl

theorem edgeFluxXBcTop2D_exact_quadratic (a₀ a₁ a₂ : ℝ) {hy : ℝ} (hhy : hy ≠ 0) (k Ny : ℤ) :
    let f : ℝ → ℝ := fun y ↦ a₀ + a₁ * y + a₂ * y ^ 2
    edgeFluxXBcTop2D (fun _ n ↦ f (gridNode hy n)) k Ny =
      exactCellAverage hy f (Ny - 1) := by
  intro f
  rw [edgeFluxXBcTop2D_real_apply, exactCellAverage_cubic2 a₀ a₁ a₂ hhy (Ny - 1)]
  dsimp [f]; simp only [gridNode_apply]; push_cast; ring

/-- Third-order top-boundary horizontal-edge average at `y_{Ny}` (`section_ext.tex` L110). -/
noncomputable def edgeAvgHorizBcTop02D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (i Ny : ℤ) : E :=
  (11 / 6 : ℝ) • wCell i (Ny - 1) - (7 / 6 : ℝ) • wCell i (Ny - 2) +
    (1 / 3 : ℝ) • wCell i (Ny - 3)

theorem edgeAvgHorizBcTop02D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (i Ny : ℤ) :
    edgeAvgHorizBcTop02D wCell i Ny =
      (11 / 6 : ℝ) • wCell i (Ny - 1) - (7 / 6 : ℝ) • wCell i (Ny - 2) +
        (1 / 3 : ℝ) • wCell i (Ny - 3) := by rfl

@[simp] theorem edgeAvgHorizBcTop02D_real_apply (wCell : ℤ → ℤ → ℝ) (i Ny : ℤ) :
    edgeAvgHorizBcTop02D wCell i Ny =
      (11 / 6 : ℝ) * wCell i (Ny - 1) - (7 / 6 : ℝ) * wCell i (Ny - 2) +
        (1 / 3 : ℝ) * wCell i (Ny - 3) := by rfl

theorem edgeAvgHorizBcTop02D_exact_quadratic (f : ℝ → ℝ) (a₀ a₁ a₂ : ℝ)
    {hx hy : ℝ} (hhy : hy ≠ 0) (i Ny : ℤ) :
    let g : ℝ → ℝ := fun y ↦ a₀ + a₁ * y + a₂ * y ^ 2
    let w : ℝ → ℝ → ℝ := fun x y ↦ f x * g y
    edgeAvgHorizBcTop02D (exactCellAverage2D hx hy w) i Ny =
      exactCellAverage hx (fun x ↦ w x (gridNode hy Ny)) i := by
  intro g w
  have hw := fun k ↦ exactCellAverage2D_mul hx hy f g i k
  have h1d : exactCellAverage hx (fun x ↦ w x (gridNode hy Ny)) i =
      exactCellAverage hx f i * g (gridNode hy Ny) := by
    simp only [exactCellAverage_apply, smul_eq_mul, w, intervalIntegral.integral_mul_const]; ring
  rw [edgeAvgHorizBcTop02D_real_apply, hw (Ny - 1), hw (Ny - 2), hw (Ny - 3), h1d,
    exactCellAverage_cubic2 a₀ a₁ a₂ hhy (Ny - 1),
    exactCellAverage_cubic2 a₀ a₁ a₂ hhy (Ny - 2),
    exactCellAverage_cubic2 a₀ a₁ a₂ hhy (Ny - 3)]
  dsimp [g]; simp only [gridNode_apply]; push_cast; ring

/-- Third-order near-top horizontal-edge average at `y_{Ny - 1}` (`section_ext.tex` L110). -/
noncomputable def edgeAvgHorizBcTop12D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (i Ny : ℤ) : E :=
  (1 / 3 : ℝ) • wCell i (Ny - 1) + (5 / 6 : ℝ) • wCell i (Ny - 2) -
    (1 / 6 : ℝ) • wCell i (Ny - 3)

theorem edgeAvgHorizBcTop12D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (i Ny : ℤ) :
    edgeAvgHorizBcTop12D wCell i Ny =
      (1 / 3 : ℝ) • wCell i (Ny - 1) + (5 / 6 : ℝ) • wCell i (Ny - 2) -
        (1 / 6 : ℝ) • wCell i (Ny - 3) := by rfl

@[simp] theorem edgeAvgHorizBcTop12D_real_apply (wCell : ℤ → ℤ → ℝ) (i Ny : ℤ) :
    edgeAvgHorizBcTop12D wCell i Ny =
      (1 / 3 : ℝ) * wCell i (Ny - 1) + (5 / 6 : ℝ) * wCell i (Ny - 2) -
        (1 / 6 : ℝ) * wCell i (Ny - 3) := by rfl

theorem edgeAvgHorizBcTop12D_exact_quadratic (f : ℝ → ℝ) (a₀ a₁ a₂ : ℝ)
    {hx hy : ℝ} (hhy : hy ≠ 0) (i Ny : ℤ) :
    let g : ℝ → ℝ := fun y ↦ a₀ + a₁ * y + a₂ * y ^ 2
    let w : ℝ → ℝ → ℝ := fun x y ↦ f x * g y
    edgeAvgHorizBcTop12D (exactCellAverage2D hx hy w) i Ny =
      exactCellAverage hx (fun x ↦ w x (gridNode hy (Ny - 1))) i := by
  intro g w
  have hw := fun k ↦ exactCellAverage2D_mul hx hy f g i k
  have h1d : exactCellAverage hx (fun x ↦ w x (gridNode hy (Ny - 1))) i =
      exactCellAverage hx f i * g (gridNode hy (Ny - 1)) := by
    simp only [exactCellAverage_apply, smul_eq_mul, w, intervalIntegral.integral_mul_const]; ring
  rw [edgeAvgHorizBcTop12D_real_apply, hw (Ny - 1), hw (Ny - 2), hw (Ny - 3), h1d,
    exactCellAverage_cubic2 a₀ a₁ a₂ hhy (Ny - 1),
    exactCellAverage_cubic2 a₀ a₁ a₂ hhy (Ny - 2),
    exactCellAverage_cubic2 a₀ a₁ a₂ hhy (Ny - 3)]
  dsimp [g]; simp only [gridNode_apply]; push_cast; ring

/-- Third-order left-boundary vertical-edge average at `x_0` (`section_ext.tex` L110). -/
noncomputable def edgeAvgVertBcLeft02D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (j : ℤ) : E :=
  (11 / 6 : ℝ) • wCell 0 j - (7 / 6 : ℝ) • wCell 1 j + (1 / 3 : ℝ) • wCell 2 j

theorem edgeAvgVertBcLeft02D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (j : ℤ) :
    edgeAvgVertBcLeft02D wCell j =
      (11 / 6 : ℝ) • wCell 0 j - (7 / 6 : ℝ) • wCell 1 j + (1 / 3 : ℝ) • wCell 2 j := by rfl

@[simp] theorem edgeAvgVertBcLeft02D_real_apply (wCell : ℤ → ℤ → ℝ) (j : ℤ) :
    edgeAvgVertBcLeft02D wCell j =
      (11 / 6 : ℝ) * wCell 0 j - (7 / 6 : ℝ) * wCell 1 j + (1 / 3 : ℝ) * wCell 2 j := by rfl

theorem edgeAvgVertBcLeft02D_exact_quadratic (a₀ a₁ a₂ : ℝ) (g : ℝ → ℝ)
    {hx hy : ℝ} (hhx : hx ≠ 0) (j : ℤ) :
    let f : ℝ → ℝ := fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2
    let w : ℝ → ℝ → ℝ := fun x y ↦ f x * g y
    edgeAvgVertBcLeft02D (exactCellAverage2D hx hy w) j =
      exactCellAverage hy (fun y ↦ w (gridNode hx 0) y) j := by
  intro f w
  have hw := fun k ↦ exactCellAverage2D_mul hx hy f g k j
  have h1d : exactCellAverage hy (fun y ↦ w (gridNode hx 0) y) j =
      f (gridNode hx 0) * exactCellAverage hy g j := by
    simp only [exactCellAverage_apply, smul_eq_mul, w, intervalIntegral.integral_const_mul]; ring
  rw [edgeAvgVertBcLeft02D_real_apply, hw 0, hw 1, hw 2, h1d,
    exactCellAverage_cubic2 a₀ a₁ a₂ hhx 0, exactCellAverage_cubic2 a₀ a₁ a₂ hhx 1,
    exactCellAverage_cubic2 a₀ a₁ a₂ hhx 2]
  dsimp [f]; simp only [gridNode_apply]; push_cast; ring

/-- Third-order near-left vertical-edge average at `x_1` (`section_ext.tex` L110). -/
noncomputable def edgeAvgVertBcLeft12D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (j : ℤ) : E :=
  (1 / 3 : ℝ) • wCell 0 j + (5 / 6 : ℝ) • wCell 1 j - (1 / 6 : ℝ) • wCell 2 j

theorem edgeAvgVertBcLeft12D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (j : ℤ) :
    edgeAvgVertBcLeft12D wCell j =
      (1 / 3 : ℝ) • wCell 0 j + (5 / 6 : ℝ) • wCell 1 j - (1 / 6 : ℝ) • wCell 2 j := by rfl

@[simp] theorem edgeAvgVertBcLeft12D_real_apply (wCell : ℤ → ℤ → ℝ) (j : ℤ) :
    edgeAvgVertBcLeft12D wCell j =
      (1 / 3 : ℝ) * wCell 0 j + (5 / 6 : ℝ) * wCell 1 j - (1 / 6 : ℝ) * wCell 2 j := by rfl

theorem edgeAvgVertBcLeft12D_exact_quadratic (a₀ a₁ a₂ : ℝ) (g : ℝ → ℝ)
    {hx hy : ℝ} (hhx : hx ≠ 0) (j : ℤ) :
    let f : ℝ → ℝ := fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2
    let w : ℝ → ℝ → ℝ := fun x y ↦ f x * g y
    edgeAvgVertBcLeft12D (exactCellAverage2D hx hy w) j =
      exactCellAverage hy (fun y ↦ w (gridNode hx 1) y) j := by
  intro f w
  have hw := fun k ↦ exactCellAverage2D_mul hx hy f g k j
  have h1d : exactCellAverage hy (fun y ↦ w (gridNode hx 1) y) j =
      f (gridNode hx 1) * exactCellAverage hy g j := by
    simp only [exactCellAverage_apply, smul_eq_mul, w, intervalIntegral.integral_const_mul]; ring
  rw [edgeAvgVertBcLeft12D_real_apply, hw 0, hw 1, hw 2, h1d,
    exactCellAverage_cubic2 a₀ a₁ a₂ hhx 0, exactCellAverage_cubic2 a₀ a₁ a₂ hhx 1,
    exactCellAverage_cubic2 a₀ a₁ a₂ hhx 2]
  dsimp [f]; simp only [gridNode_apply]; push_cast; ring

/-- Third-order right-boundary vertical-edge average at `x_{Nx}` (`section_ext.tex` L110). -/
noncomputable def edgeAvgVertBcRight02D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (Nx j : ℤ) : E :=
  (11 / 6 : ℝ) • wCell (Nx - 1) j - (7 / 6 : ℝ) • wCell (Nx - 2) j +
    (1 / 3 : ℝ) • wCell (Nx - 3) j

theorem edgeAvgVertBcRight02D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (Nx j : ℤ) :
    edgeAvgVertBcRight02D wCell Nx j =
      (11 / 6 : ℝ) • wCell (Nx - 1) j - (7 / 6 : ℝ) • wCell (Nx - 2) j +
        (1 / 3 : ℝ) • wCell (Nx - 3) j := by rfl

@[simp] theorem edgeAvgVertBcRight02D_real_apply (wCell : ℤ → ℤ → ℝ) (Nx j : ℤ) :
    edgeAvgVertBcRight02D wCell Nx j =
      (11 / 6 : ℝ) * wCell (Nx - 1) j - (7 / 6 : ℝ) * wCell (Nx - 2) j +
        (1 / 3 : ℝ) * wCell (Nx - 3) j := by rfl

theorem edgeAvgVertBcRight02D_exact_quadratic (a₀ a₁ a₂ : ℝ) (g : ℝ → ℝ)
    {hx hy : ℝ} (hhx : hx ≠ 0) (Nx j : ℤ) :
    let f : ℝ → ℝ := fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2
    let w : ℝ → ℝ → ℝ := fun x y ↦ f x * g y
    edgeAvgVertBcRight02D (exactCellAverage2D hx hy w) Nx j =
      exactCellAverage hy (fun y ↦ w (gridNode hx Nx) y) j := by
  intro f w
  have hw := fun k ↦ exactCellAverage2D_mul hx hy f g k j
  have h1d : exactCellAverage hy (fun y ↦ w (gridNode hx Nx) y) j =
      f (gridNode hx Nx) * exactCellAverage hy g j := by
    simp only [exactCellAverage_apply, smul_eq_mul, w, intervalIntegral.integral_const_mul]; ring
  rw [edgeAvgVertBcRight02D_real_apply, hw (Nx - 1), hw (Nx - 2), hw (Nx - 3), h1d,
    exactCellAverage_cubic2 a₀ a₁ a₂ hhx (Nx - 1),
    exactCellAverage_cubic2 a₀ a₁ a₂ hhx (Nx - 2),
    exactCellAverage_cubic2 a₀ a₁ a₂ hhx (Nx - 3)]
  dsimp [f]; simp only [gridNode_apply]; push_cast; ring

/-- Third-order near-right vertical-edge average at `x_{Nx - 1}` (`section_ext.tex` L110). -/
noncomputable def edgeAvgVertBcRight12D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (Nx j : ℤ) : E :=
  (1 / 3 : ℝ) • wCell (Nx - 1) j + (5 / 6 : ℝ) • wCell (Nx - 2) j -
    (1 / 6 : ℝ) • wCell (Nx - 3) j

theorem edgeAvgVertBcRight12D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (Nx j : ℤ) :
    edgeAvgVertBcRight12D wCell Nx j =
      (1 / 3 : ℝ) • wCell (Nx - 1) j + (5 / 6 : ℝ) • wCell (Nx - 2) j -
        (1 / 6 : ℝ) • wCell (Nx - 3) j := by rfl

@[simp] theorem edgeAvgVertBcRight12D_real_apply (wCell : ℤ → ℤ → ℝ) (Nx j : ℤ) :
    edgeAvgVertBcRight12D wCell Nx j =
      (1 / 3 : ℝ) * wCell (Nx - 1) j + (5 / 6 : ℝ) * wCell (Nx - 2) j -
        (1 / 6 : ℝ) * wCell (Nx - 3) j := by rfl

theorem edgeAvgVertBcRight12D_exact_quadratic (a₀ a₁ a₂ : ℝ) (g : ℝ → ℝ)
    {hx hy : ℝ} (hhx : hx ≠ 0) (Nx j : ℤ) :
    let f : ℝ → ℝ := fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2
    let w : ℝ → ℝ → ℝ := fun x y ↦ f x * g y
    edgeAvgVertBcRight12D (exactCellAverage2D hx hy w) Nx j =
      exactCellAverage hy (fun y ↦ w (gridNode hx (Nx - 1)) y) j := by
  intro f w
  have hw := fun k ↦ exactCellAverage2D_mul hx hy f g k j
  have h1d : exactCellAverage hy (fun y ↦ w (gridNode hx (Nx - 1)) y) j =
      f (gridNode hx (Nx - 1)) * exactCellAverage hy g j := by
    simp only [exactCellAverage_apply, smul_eq_mul, w, intervalIntegral.integral_const_mul]; ring
  rw [edgeAvgVertBcRight12D_real_apply, hw (Nx - 1), hw (Nx - 2), hw (Nx - 3), h1d,
    exactCellAverage_cubic2 a₀ a₁ a₂ hhx (Nx - 1),
    exactCellAverage_cubic2 a₀ a₁ a₂ hhx (Nx - 2),
    exactCellAverage_cubic2 a₀ a₁ a₂ hhx (Nx - 3)]
  dsimp [f]; simp only [gridNode_apply]; push_cast; ring

end SymmetricBoundary2D

/-! ### 3. 2D Slippery Wall Nodal Projection and Ghost Mirroring (`section_ext.tex:112`) -/

section SlipperyWall2D

/-- Strong slippery-wall nodal projection on a vertical `x`-wall (`v₁ = 0`, removing normal kinetic
energy `W₁² / (2 W₀)` while preserving tangential momentum and pressure). -/
noncomputable def wallNodeProjectX2D (W : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![W 0, 0, W 2, W 3 - W 1 ^ 2 / (2 * W 0)]

theorem wallNodeProjectX2D_def (W : Fin 4 → ℝ) :
    wallNodeProjectX2D W = ![W 0, 0, W 2, W 3 - W 1 ^ 2 / (2 * W 0)] := by rfl

@[simp] theorem wallNodeProjectX2D_zero (W : Fin 4 → ℝ) : wallNodeProjectX2D W 0 = W 0 := by rfl
@[simp] theorem wallNodeProjectX2D_one (W : Fin 4 → ℝ) : wallNodeProjectX2D W 1 = 0 := by rfl
@[simp] theorem wallNodeProjectX2D_two (W : Fin 4 → ℝ) : wallNodeProjectX2D W 2 = W 2 := by rfl
@[simp] theorem wallNodeProjectX2D_three (W : Fin 4 → ℝ) :
    wallNodeProjectX2D W 3 = W 3 - W 1 ^ 2 / (2 * W 0) := by rfl

/-- Strong slippery-wall nodal projection on a horizontal `y`-wall (`v₂ = 0`, removing normal
kinetic energy `W₂² / (2 W₀)` while preserving tangential momentum and pressure). -/
noncomputable def wallNodeProjectY2D (W : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![W 0, W 1, 0, W 3 - W 2 ^ 2 / (2 * W 0)]

theorem wallNodeProjectY2D_def (W : Fin 4 → ℝ) :
    wallNodeProjectY2D W = ![W 0, W 1, 0, W 3 - W 2 ^ 2 / (2 * W 0)] := by rfl

@[simp] theorem wallNodeProjectY2D_zero (W : Fin 4 → ℝ) : wallNodeProjectY2D W 0 = W 0 := by rfl
@[simp] theorem wallNodeProjectY2D_one (W : Fin 4 → ℝ) : wallNodeProjectY2D W 1 = W 1 := by rfl
@[simp] theorem wallNodeProjectY2D_two (W : Fin 4 → ℝ) : wallNodeProjectY2D W 2 = 0 := by rfl
@[simp] theorem wallNodeProjectY2D_three (W : Fin 4 → ℝ) :
    wallNodeProjectY2D W 3 = W 3 - W 2 ^ 2 / (2 * W 0) := by rfl

/-- Wall ghost-cell state reflection across a vertical `x`-wall: mirrors `W₁ ↦ -W₁`. -/
def wallGhostStateX2D (W : Fin 4 → ℝ) : Fin 4 → ℝ := ![W 0, -W 1, W 2, W 3]

theorem wallGhostStateX2D_def (W : Fin 4 → ℝ) :
    wallGhostStateX2D W = ![W 0, -W 1, W 2, W 3] := by rfl

@[simp] theorem wallGhostStateX2D_zero (W : Fin 4 → ℝ) : wallGhostStateX2D W 0 = W 0 := by rfl
@[simp] theorem wallGhostStateX2D_one (W : Fin 4 → ℝ) : wallGhostStateX2D W 1 = -W 1 := by rfl
@[simp] theorem wallGhostStateX2D_two (W : Fin 4 → ℝ) : wallGhostStateX2D W 2 = W 2 := by rfl
@[simp] theorem wallGhostStateX2D_three (W : Fin 4 → ℝ) : wallGhostStateX2D W 3 = W 3 := by rfl

/-- Wall ghost-cell state reflection across a horizontal `y`-wall: mirrors `W₂ ↦ -W₂`. -/
def wallGhostStateY2D (W : Fin 4 → ℝ) : Fin 4 → ℝ := ![W 0, W 1, -W 2, W 3]

theorem wallGhostStateY2D_def (W : Fin 4 → ℝ) :
    wallGhostStateY2D W = ![W 0, W 1, -W 2, W 3] := by rfl

@[simp] theorem wallGhostStateY2D_zero (W : Fin 4 → ℝ) : wallGhostStateY2D W 0 = W 0 := by rfl
@[simp] theorem wallGhostStateY2D_one (W : Fin 4 → ℝ) : wallGhostStateY2D W 1 = W 1 := by rfl
@[simp] theorem wallGhostStateY2D_two (W : Fin 4 → ℝ) : wallGhostStateY2D W 2 = -W 2 := by rfl
@[simp] theorem wallGhostStateY2D_three (W : Fin 4 → ℝ) : wallGhostStateY2D W 3 = W 3 := by rfl

theorem wallNodeProjectX2D_eulerState2D {ρ : ℝ} (hρ : ρ ≠ 0) (v₁ v₂ e : ℝ) :
    wallNodeProjectX2D (eulerState2D ρ v₁ v₂ (e + (v₁ ^ 2 + v₂ ^ 2) / 2)) =
      eulerState2D ρ 0 v₂ (e + v₂ ^ 2 / 2) := by
  ext i; fin_cases i <;> simp [eulerState2D_def]; field_simp [hρ]; ring

theorem wallNodeProjectY2D_eulerState2D {ρ : ℝ} (hρ : ρ ≠ 0) (v₁ v₂ e : ℝ) :
    wallNodeProjectY2D (eulerState2D ρ v₁ v₂ (e + (v₁ ^ 2 + v₂ ^ 2) / 2)) =
      eulerState2D ρ v₁ 0 (e + v₁ ^ 2 / 2) := by
  ext i; fin_cases i <;> simp [eulerState2D_def]; field_simp [hρ]; ring

theorem wallGhostStateX2D_eulerState2D (ρ v₁ v₂ E : ℝ) :
    wallGhostStateX2D (eulerState2D ρ v₁ v₂ E) = eulerState2D ρ (-v₁) v₂ E := by
  ext i; fin_cases i <;> simp [eulerState2D_def, mul_neg]

theorem wallGhostStateY2D_eulerState2D (ρ v₁ v₂ E : ℝ) :
    wallGhostStateY2D (eulerState2D ρ v₁ v₂ E) = eulerState2D ρ v₁ (-v₂) E := by
  ext i; fin_cases i <;> simp [eulerState2D_def, mul_neg]

@[simp] theorem wallGhostStateX2D_involutive (W : Fin 4 → ℝ) :
    wallGhostStateX2D (wallGhostStateX2D W) = W := by
  ext i; fin_cases i <;> simp

@[simp] theorem wallGhostStateY2D_involutive (W : Fin 4 → ℝ) :
    wallGhostStateY2D (wallGhostStateY2D W) = W := by
  ext i; fin_cases i <;> simp

theorem pressure2D_wallNodeProjectX2D (γ : ℝ) (W : Fin 4 → ℝ) :
    pressure2D γ (wallNodeProjectX2D W) = pressure2D γ W := by
  simp only [pressure2D_apply, wallNodeProjectX2D_zero, wallNodeProjectX2D_one,
    wallNodeProjectX2D_two, wallNodeProjectX2D_three]; ring

theorem pressure2D_wallNodeProjectY2D (γ : ℝ) (W : Fin 4 → ℝ) :
    pressure2D γ (wallNodeProjectY2D W) = pressure2D γ W := by
  simp only [pressure2D_apply, wallNodeProjectY2D_zero, wallNodeProjectY2D_one,
    wallNodeProjectY2D_two, wallNodeProjectY2D_three]; ring

theorem pressure2D_wallGhostStateX2D (γ : ℝ) (W : Fin 4 → ℝ) :
    pressure2D γ (wallGhostStateX2D W) = pressure2D γ W := by
  simp [pressure2D_apply]

theorem pressure2D_wallGhostStateY2D (γ : ℝ) (W : Fin 4 → ℝ) :
    pressure2D γ (wallGhostStateY2D W) = pressure2D γ W := by
  simp [pressure2D_apply]

theorem velocityY2D_wallNodeProjectX2D (W : Fin 4 → ℝ) :
    velocityY2D (wallNodeProjectX2D W) = velocityY2D W := by
  simp [velocityY2D_apply]

theorem velocityX2D_wallNodeProjectY2D (W : Fin 4 → ℝ) :
    velocityX2D (wallNodeProjectY2D W) = velocityX2D W := by
  simp [velocityX2D_apply]

theorem eulerFluxX2D_wallNodeProjectX2D (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxX2D γ (wallNodeProjectX2D W) = ![0, pressure2D γ W, 0, 0] := by
  ext i; fin_cases i
  · simp
  · change eulerFluxX2D γ (wallNodeProjectX2D W) 1 = pressure2D γ W
    rw [eulerFluxX2D_one, pressure2D_wallNodeProjectX2D]; simp
  · simp
  · simp

theorem eulerFluxY2D_wallNodeProjectY2D (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxY2D γ (wallNodeProjectY2D W) = ![0, 0, pressure2D γ W, 0] := by
  ext i; fin_cases i
  · simp
  · simp
  · change eulerFluxY2D γ (wallNodeProjectY2D W) 2 = pressure2D γ W
    rw [eulerFluxY2D_two, pressure2D_wallNodeProjectY2D]; simp
  · simp

theorem eulerFluxX2D_wallGhostStateX2D (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxX2D γ (wallGhostStateX2D W) =
      ![-eulerFluxX2D γ W 0, eulerFluxX2D γ W 1, -eulerFluxX2D γ W 2, -eulerFluxX2D γ W 3] := by
  ext i; fin_cases i
  · simp
  · change eulerFluxX2D γ (wallGhostStateX2D W) 1 = eulerFluxX2D γ W 1
    rw [eulerFluxX2D_one, eulerFluxX2D_one, pressure2D_wallGhostStateX2D]; simp
  · change eulerFluxX2D γ (wallGhostStateX2D W) 2 = -eulerFluxX2D γ W 2
    simp [neg_div]
  · change eulerFluxX2D γ (wallGhostStateX2D W) 3 = -eulerFluxX2D γ W 3
    rw [eulerFluxX2D_three, eulerFluxX2D_three, pressure2D_wallGhostStateX2D]
    simp [neg_div]

theorem eulerFluxY2D_wallGhostStateY2D (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxY2D γ (wallGhostStateY2D W) =
      ![-eulerFluxY2D γ W 0, -eulerFluxY2D γ W 1, eulerFluxY2D γ W 2, -eulerFluxY2D γ W 3] := by
  ext i; fin_cases i
  · simp
  · change eulerFluxY2D γ (wallGhostStateY2D W) 1 = -eulerFluxY2D γ W 1
    simp [neg_div]
  · change eulerFluxY2D γ (wallGhostStateY2D W) 2 = eulerFluxY2D γ W 2
    rw [eulerFluxY2D_two, eulerFluxY2D_two, pressure2D_wallGhostStateY2D]; simp
  · change eulerFluxY2D γ (wallGhostStateY2D W) 3 = -eulerFluxY2D γ W 3
    rw [eulerFluxY2D_three, eulerFluxY2D_three, pressure2D_wallGhostStateY2D]
    simp [neg_div]

/-- Cancellation of normal `x`-momentum in the mirrored vertical wall-edge average along `i = 0`. -/
theorem edgeAvgVertInt2D_wallGhostX_normal_eq_zero (WCell : ℤ → ℤ → Fin 4 → ℝ)
    (hmirror : ∀ a b : ℤ, WCell (-1 - a) b = wallGhostStateX2D (WCell a b)) (j : ℤ) :
    edgeAvgVertInt2D WCell 0 j 1 = 0 := by
  have h1 : WCell (-1) j 1 = -WCell 0 j 1 := by
    simpa [wallGhostStateX2D_one] using congrFun (hmirror 0 j) 1
  have h2 : WCell (-2) j 1 = -WCell 1 j 1 := by
    simpa [wallGhostStateX2D_one] using congrFun (hmirror 1 j) 1
  simp only [edgeAvgVertInt2D_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    zero_sub, zero_add, h1, h2]
  ring

/-- Cancellation of normal `y`-momentum in the mirrored horizontal wall-edge average along
`j = 0`. -/
theorem edgeAvgHorizInt2D_wallGhostY_normal_eq_zero (WCell : ℤ → ℤ → Fin 4 → ℝ)
    (hmirror : ∀ a b : ℤ, WCell a (-1 - b) = wallGhostStateY2D (WCell a b)) (i : ℤ) :
    edgeAvgHorizInt2D WCell i 0 2 = 0 := by
  have h1 : WCell i (-1) 2 = -WCell i 0 2 := by
    simpa [wallGhostStateY2D_two] using congrFun (hmirror i 0) 2
  have h2 : WCell i (-2) 2 = -WCell i 1 2 := by
    simpa [wallGhostStateY2D_two] using congrFun (hmirror i 1) 2
  simp only [edgeAvgHorizInt2D_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    zero_sub, zero_add, h1, h2]
  ring

end SlipperyWall2D

end Papers.arxiv_2308_10357
