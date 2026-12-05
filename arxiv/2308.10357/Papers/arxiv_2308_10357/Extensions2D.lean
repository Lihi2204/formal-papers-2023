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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Periodic Boundaries, 2D Cartesian HV Scheme, and 2D Entropy Viscosity
(`arXiv:2308.10357v1`, §5)

Formalization of Section 5 of Xianyi Zeng, *An Explicit Fourth-Order Hybrid-Variable Method for
Euler Equations with A Residual-Consistent Viscosity* (`arXiv:2308.10357v1`), covering
non-periodic 1D boundary operators, 1D Euler wall projection and ghost-cell reflection, the
fourth-order 2D Cartesian hybrid-variable discretization, 2D artificial-viscosity scaling matrices
and derivative tensors, centered 2D HV discrete differential operators, complete 2D viscous
cell-average and nodal residuals, 2D cellular entropy viscosity, and the `eq:ext_ev_eqn`
divergence-index discrepancy, proved under standard Lean axioms.

## Main declarations

* `ddoBoundaryLeft`, `ddoBoundaryLeft_exact_quadratic`, `wallNodeProject1D`,
  `wallNodeProject1D_eulerState1D`, `pressure1D_wallNodeProject1D`, `wallGhostState1D`,
  `wallGhostState1D_eulerState1D`, `pressure1D_wallGhostState1D`: second-order left boundary DDO
  (`eq:ext_bc_left`) and 1D Euler wall boundary projection / ghost reflection
  (`eq:ext_bc_wall_node`, `eq:ext_bc_wall_ghst`).
* `IsNonStretchedGrid2D`, `exactCellAverage2D`, `edgeFluxYInt2D`, `edgeFluxXInt2D`,
  `edgeFluxYBcLeft2D`, `edgeFluxXBcBottom2D`, `edgeAvgHorizInt2D`, `edgeAvgHorizBc02D`,
  `edgeAvgHorizBc12D`, `edgeAvgVertInt2D`, `edgeAvgVertInt2D_exact_cubic`, `hvSemiCellRhs2D`,
  `sum_hvSemiCellRhs2D_periodic_eq_zero`, `hvSemiNodeRhs2D`: 2D Cartesian grid regularity, exact
  2D cell averages, fourth-order interior and third-order boundary edge-flux quadratures and
  edge-average reconstructions (`eq:2d_flux_int`–`eq:2d_edge_bc_1`), and 2D semi-discrete cell and
  nodal residuals (`eq:2d_semi_cell`, `eq:2d_semi_node`).
* `eulerScalingMatrixA1`, `eulerScalingMatrixA2`, `eulerScalingMatrixB1`, `eulerScalingMatrixB2`,
  `eulerScalingTensorA1`, `eulerScalingTensorA2`, `eulerScalingTensorB1`, `eulerScalingTensorB2`,
  `hasDerivAt_eulerScalingMatrixA1`, `hasDerivAt_eulerScalingMatrixA2`,
  `hasDerivAt_eulerScalingMatrixB1`, `hasDerivAt_eulerScalingMatrixB2`: 2D artificial-viscosity
  scaling matrices (`eq:ext_ev_scale`) and derivative tensors `∂A₁/∂W`, `∂A₂/∂W`, `∂B₁/∂W`,
  `∂B₂/∂W` verified via `HasDerivAt`.
* `ddoCentralXEdge2D`, `ddoCentralYEdge2D`, `ddoCentralXHorizEdge2D`, `ddoCentralYHorizEdge2D`,
  `ddoCentralXNode2D`, `ddoCentralXXNode2D`, `ddoCentralYNode2D`, `ddoCentralYYNode2D`,
  `ddoCentralYYNode2D_exact_cubic`, `ddoCentralXYNode2D`, `ddoCentralYXNode2D`,
  `hvViscousCellRhs2D`, `sum_hvViscousCellRhs2D_periodic_eq_zero`, `hvViscousNodeRhs2D`,
  `semiCellEntropyResidual2D`, `directionalMeshLength2D`, `cellArtificialViscosity2D`,
  `eq_ext_ev_eqn_x_vs_y_discrepancy`: centered 2D HV operators (`section_ext.tex` L178–196),
  complete 2D viscous cell and nodal residuals (`section_ext.tex` L153–190), 2D cellular entropy
  viscosity (`eq:ext_ev_res`, `eq:ext_ev_vh`), and discrepancy witness for `eq:ext_ev_eqn`.

## Source correspondence

* `section_ext.tex`:
  - `eq:ext_bc_left`–`eq:ext_bc_wall_ghst` (L4–47): `ddoBoundaryLeft`,
    `ddoBoundaryLeft_exact_quadratic`, `wallNodeProject1D`, `wallNodeProject1D_eulerState1D`,
    `pressure1D_wallNodeProject1D`, `wallGhostState1D`, `wallGhostState1D_eulerState1D`,
    `pressure1D_wallGhostState1D`.
  - `eq:2d_euler`–`eq:2d_edge_bc_1` (L48–113): `IsNonStretchedGrid2D`, `exactCellAverage2D`,
    `edgeFluxYInt2D`, `edgeFluxXInt2D`, `edgeFluxYBcLeft2D`, `edgeFluxXBcBottom2D`,
    `edgeAvgHorizInt2D`, `edgeAvgHorizBc02D`, `edgeAvgHorizBc12D`, `edgeAvgVertInt2D`,
    `hvSemiCellRhs2D`, `sum_hvSemiCellRhs2D_periodic_eq_zero`, `hvSemiNodeRhs2D`.
  - `eq:ext_ev_eqn`–`eq:ext_ev_vh` (L114–220): `eulerScalingMatrixA1`–`B2`,
    `eulerScalingTensorA1`–`B2`, `hasDerivAt_eulerScalingMatrixA1`–`B2`, `ddoCentralXEdge2D`,
    `ddoCentralYEdge2D`, `ddoCentralXHorizEdge2D`, `ddoCentralYHorizEdge2D`, `ddoCentralXNode2D`,
    `ddoCentralXXNode2D`, `ddoCentralYNode2D`, `ddoCentralYYNode2D`, `ddoCentralXYNode2D`,
    `ddoCentralYXNode2D`, `hvViscousCellRhs2D`, `sum_hvViscousCellRhs2D_periodic_eq_zero`,
    `hvViscousNodeRhs2D`, `semiCellEntropyResidual2D`, `directionalMeshLength2D`,
    `cellArtificialViscosity2D`, `eq_ext_ev_eqn_x_vs_y_discrepancy`.

## Formalization Notes

* `eq:ext_ev_eqn` (`section_ext.tex:119`): the second diffusive
  term is printed as `(\nu_h (\bs{B}_1 \bs{W}_x + \bs{B}_2 \bs{W}_y))_x` with outer subscript `x`
  rather than `y`, whereas the discretization (`section_ext.tex` L165–175, L188–189) applies outer
  `y`-derivatives; witnessed by `eq_ext_ev_eqn_x_vs_y_discrepancy`.
-/

public section

namespace Papers.arxiv_2308_10357

open scoped Matrix

/-! ### Non-Periodic Boundary Conditions and Wall Reflection in 1D (§5.1) -/

section BoundaryConditions1D

private lemma exactCellAverage_cubic (a₀ a₁ a₂ a₃ : ℝ) {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    exactCellAverage h (fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3) j =
      a₀ + a₁ * (gridNode h j + h / 2) +
        a₂ * (gridNode h j ^ 2 + gridNode h j * h + h ^ 2 / 3) +
        a₃ * (gridNode h j ^ 3 + (3 / 2 : ℝ) * gridNode h j ^ 2 * h +
          gridNode h j * h ^ 2 + h ^ 3 / 4) := by
  let F : ℝ → ℝ := fun x ↦ a₀ * x + a₁ / 2 * x ^ 2 + a₂ / 3 * x ^ 3 + a₃ / 4 * x ^ 4
  have hderiv : ∀ x ∈ Set.uIcc (gridNode h j) (gridNode h (j + 1)),
      HasDerivAt F (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3) x := fun x _ ↦
    ((((hasDerivAt_id x).const_mul a₀).add ((hasDerivAt_pow 2 x).const_mul (a₁ / 2))).add
      ((hasDerivAt_pow 3 x).const_mul (a₂ / 3))).add
      ((hasDerivAt_pow 4 x).const_mul (a₃ / 4)) |>.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3)
      MeasureTheory.volume (gridNode h j) (gridNode h (j + 1)) := by
    have hc : Continuous fun x : ℝ ↦ a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 := by fun_prop
    exact hc.intervalIntegrable _ _
  rw [exactCellAverage_apply, smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, gridNode_add_one]
  dsimp [F]; field_simp [hh]; ring

/-- Second-order interior-biased discrete differential operator at the left domain boundary
`x_0 = 0` (`eq:ext_bc_left`):
`[D_x w]_0 = h⁻¹ (-4 w_0 + 6 w̄_{1/2} - 2 w_1)`. -/
noncomputable def ddoBoundaryLeft {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (wNode wCell : ℤ → E) : E :=
  h⁻¹ • ((-4 : ℝ) • wNode 0 + (6 : ℝ) • wCell 0 - (2 : ℝ) • wNode 1)

theorem ddoBoundaryLeft_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (wNode wCell : ℤ → E) :
    ddoBoundaryLeft h wNode wCell =
      h⁻¹ • ((-4 : ℝ) • wNode 0 + (6 : ℝ) • wCell 0 - (2 : ℝ) • wNode 1) := by rfl

@[simp]
theorem ddoBoundaryLeft_real_apply (h : ℝ) (wNode wCell : ℤ → ℝ) :
    ddoBoundaryLeft h wNode wCell = (-4 * wNode 0 + 6 * wCell 0 - 2 * wNode 1) / h := by
  simp [ddoBoundaryLeft_def, div_eq_inv_mul]

/-- Second-order spatial consistency: `ddoBoundaryLeft` is exact on every quadratic polynomial
`w(x) = a₀ + a₁ x + a₂ x²` at `x_0 = 0`, returning `w'(0) = a₁` (`section_ext.tex` L11). -/
theorem ddoBoundaryLeft_exact_quadratic (a₀ a₁ a₂ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    let w : ℝ → ℝ := fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2
    ddoBoundaryLeft h (fun k ↦ w (gridNode h k)) (exactCellAverage h w) = a₁ := by
  intro w
  have hw : w = fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2 + 0 * x ^ 3 := by ext x; simp [w]
  rw [ddoBoundaryLeft_real_apply, hw, exactCellAverage_cubic a₀ a₁ a₂ 0 hh 0]
  simp only [gridNode_apply]; push_cast; field_simp [hh]; ring

/-- Strong wall boundary nodal projection in 1D (`eq:ext_bc_wall_node`): zeroes the momentum
component and removes the kinetic energy contribution `W₁² / (2 W₀)` from total energy. -/
noncomputable def wallNodeProject1D (W : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![W 0, 0, W 2 - W 1 ^ 2 / (2 * W 0)]

theorem wallNodeProject1D_def (W : Fin 3 → ℝ) :
    wallNodeProject1D W = ![W 0, 0, W 2 - W 1 ^ 2 / (2 * W 0)] := by rfl

@[simp] theorem wallNodeProject1D_zero (W : Fin 3 → ℝ) : wallNodeProject1D W 0 = W 0 := by rfl
@[simp] theorem wallNodeProject1D_one (W : Fin 3 → ℝ) : wallNodeProject1D W 1 = 0 := by rfl
@[simp] theorem wallNodeProject1D_two (W : Fin 3 → ℝ) :
    wallNodeProject1D W 2 = W 2 - W 1 ^ 2 / (2 * W 0) := by rfl

/-- On a primitive state `[ρ, ρ v, ρ (e + v² / 2)]^T` with `ρ ≠ 0`, `wallNodeProject1D` yields
`[ρ, 0, ρ e]^T` (`eq:ext_bc_wall_node`). -/
theorem wallNodeProject1D_eulerState1D {ρ : ℝ} (hρ : ρ ≠ 0) (v e : ℝ) :
    wallNodeProject1D (eulerState1D ρ v (e + v ^ 2 / 2)) = eulerState1D ρ 0 e := by
  ext i; fin_cases i <;> simp [eulerState1D_def]; field_simp [hρ]; ring

/-- The 1D wall nodal projection preserves polytropic pressure `p(W)` (`eq:ext_bc_wall_node`). -/
theorem pressure1D_wallNodeProject1D (γ : ℝ) (W : Fin 3 → ℝ) :
    pressure1D γ (wallNodeProject1D W) = pressure1D γ W := by
  rw [pressure1D_apply, pressure1D_apply]; simp

/-- Wall ghost-cell state reflection in 1D (`eq:ext_bc_wall_ghst`): preserves density and total
energy while negating normal momentum `[W₀, -W₁, W₂]^T`. -/
def wallGhostState1D (W : Fin 3 → ℝ) : Fin 3 → ℝ := ![W 0, -W 1, W 2]

theorem wallGhostState1D_def (W : Fin 3 → ℝ) :
    wallGhostState1D W = ![W 0, -W 1, W 2] := by rfl

@[simp] theorem wallGhostState1D_zero (W : Fin 3 → ℝ) : wallGhostState1D W 0 = W 0 := by rfl
@[simp] theorem wallGhostState1D_one (W : Fin 3 → ℝ) : wallGhostState1D W 1 = -W 1 := by rfl
@[simp] theorem wallGhostState1D_two (W : Fin 3 → ℝ) : wallGhostState1D W 2 = W 2 := by rfl

/-- Reflection of a primitive 1D state `[ρ, ρ v, ρ E]^T` yields `[ρ, -ρ v, ρ E]^T`
(`eq:ext_bc_wall_ghst`). -/
theorem wallGhostState1D_eulerState1D (ρ v E : ℝ) :
    wallGhostState1D (eulerState1D ρ v E) = eulerState1D ρ (-v) E := by
  ext i; fin_cases i <;> simp [mul_neg]

/-- `wallGhostState1D` is an involution (`wallGhostState1D (wallGhostState1D W) = W`). -/
@[simp]
theorem wallGhostState1D_involutive (W : Fin 3 → ℝ) :
    wallGhostState1D (wallGhostState1D W) = W := by
  ext i; fin_cases i <;> simp

/-- `wallGhostState1D` leaves polytropic pressure invariant. -/
theorem pressure1D_wallGhostState1D (γ : ℝ) (W : Fin 3 → ℝ) :
    pressure1D γ (wallGhostState1D W) = pressure1D γ W := by
  rw [pressure1D_apply, pressure1D_apply]; simp

end BoundaryConditions1D

/-! ### Fourth-Order 2D Cartesian Hybrid-Variable Discretization (§5.2) -/

section CartesianHV2D

/-- Non-stretched 2D Cartesian mesh regularity condition (`section_ext.tex` L51–52):
`0 < h_x`, `0 < h_y`, `1 < C_0`, and `h_x / C_0 ≤ h_y ≤ C_0 h_x`. -/
def IsNonStretchedGrid2D (hx hy C₀ : ℝ) : Prop :=
  0 < hx ∧ 0 < hy ∧ 1 < C₀ ∧ hx / C₀ ≤ hy ∧ hy ≤ C₀ * hx

theorem IsNonStretchedGrid2D_def (hx hy C₀ : ℝ) :
    IsNonStretchedGrid2D hx hy C₀ =
      (0 < hx ∧ 0 < hy ∧ 1 < C₀ ∧ hx / C₀ ≤ hy ∧ hy ≤ C₀ * hx) := by rfl

@[simp]
theorem IsNonStretchedGrid2D_iff (hx hy C₀ : ℝ) :
    IsNonStretchedGrid2D hx hy C₀ ↔
      0 < hx ∧ 0 < hy ∧ 1 < C₀ ∧ hx / C₀ ≤ hy ∧ hy ≤ C₀ * hx := Iff.rfl

/-- Symmetry of the non-stretched grid condition under swapping `h_x` and `h_y`. -/
theorem IsNonStretchedGrid2D.symm {hx hy C₀ : ℝ} (h : IsNonStretchedGrid2D hx hy C₀) :
    IsNonStretchedGrid2D hy hx C₀ := by
  obtain ⟨hhx, hhy, hC, hlo, hhi⟩ := h
  have hCpos : 0 < C₀ := by linarith
  refine ⟨hhy, hhx, hC, (div_le_iff₀ hCpos).mpr (by linarith), ?_⟩
  nlinarith [div_mul_cancel₀ hx hCpos.ne']

/-- Exact 2D cell average `w̄⋆_{i+1/2, j+1/2} = (h_x h_y)⁻¹ ∫_{x_i}^{x_{i+1}} ∫_{y_j}^{y_{j+1}}
w(x, y) dy dx` over `[x_i, x_{i+1}] × [y_j, y_{j+1}]` (`eq:2d_var`). -/
noncomputable def exactCellAverage2D (hx hy : ℝ) (w : ℝ → ℝ → ℝ) (i j : ℤ) : ℝ :=
  (hx * hy)⁻¹ *
    ∫ x in gridNode hx i..gridNode hx (i + 1),
      ∫ y in gridNode hy j..gridNode hy (j + 1), w x y

theorem exactCellAverage2D_def (hx hy : ℝ) (w : ℝ → ℝ → ℝ) (i j : ℤ) :
    exactCellAverage2D hx hy w i j =
      (hx * hy)⁻¹ *
        ∫ x in gridNode hx i..gridNode hx (i + 1),
          ∫ y in gridNode hy j..gridNode hy (j + 1), w x y := by rfl

@[simp]
theorem exactCellAverage2D_apply (hx hy : ℝ) (w : ℝ → ℝ → ℝ) (i j : ℤ) :
    exactCellAverage2D hx hy w i j =
      (hx * hy)⁻¹ *
        ∫ x in gridNode hx i..gridNode hx (i + 1),
          ∫ y in gridNode hy j..gridNode hy (j + 1), w x y := by rfl

/-- Factorization of `exactCellAverage2D` on separable functions `w(x, y) = f(x) g(y)`. -/
theorem exactCellAverage2D_mul (hx hy : ℝ) (f g : ℝ → ℝ) (i j : ℤ) :
    exactCellAverage2D hx hy (fun x y ↦ f x * g y) i j =
      exactCellAverage hx f i * exactCellAverage hy g j := by
  simp_rw [exactCellAverage2D_apply, exactCellAverage_apply, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, mul_inv]
  ring

private lemma exactCellAverage2D_add (hx hy : ℝ) {f g : ℝ → ℝ → ℝ}
    (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2) (i j : ℤ) :
    exactCellAverage2D hx hy (fun x y ↦ f x y + g x y) i j =
      exactCellAverage2D hx hy f i j + exactCellAverage2D hx hy g i j := by
  have hfy : ∀ x, IntervalIntegrable (f x) MeasureTheory.volume (gridNode hy j)
      (gridNode hy (j + 1)) := fun x ↦
    (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hgy : ∀ x, IntervalIntegrable (g x) MeasureTheory.volume (gridNode hy j)
      (gridNode hy (j + 1)) := fun x ↦
    (hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hcf : Continuous fun x : ℝ ↦ ∫ y in gridNode hy j..gridNode hy (j + 1), f x y :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _
  have hcg : Continuous fun x : ℝ ↦ ∫ y in gridNode hy j..gridNode hy (j + 1), g x y :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg _ _
  rw [exactCellAverage2D_apply, exactCellAverage2D_apply, exactCellAverage2D_apply]
  simp_rw [fun x ↦ intervalIntegral.integral_add (hfy x) (hgy x)]
  rw [intervalIntegral.integral_add (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _),
    mul_add]

private lemma exactCellAverage2D_const_mul (hx hy c : ℝ) (f : ℝ → ℝ → ℝ) (i j : ℤ) :
    exactCellAverage2D hx hy (fun x y ↦ c * f x y) i j = c * exactCellAverage2D hx hy f i j := by
  simp_rw [exactCellAverage2D_apply, intervalIntegral.integral_const_mul]; ring

/-- Fourth-order interior horizontal-edge flux quadrature `I_i^{i+1}|_k G` (`eq:2d_flux_int_x`):
`(13/24)(G_{i,k} + G_{i+1,k}) - (1/24)(G_{i-1,k} + G_{i+2,k})`. -/
noncomputable def edgeFluxYInt2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : ℤ → ℤ → E) (i k : ℤ) : E :=
  (13 / 24 : ℝ) • (G i k + G (i + 1) k) - (1 / 24 : ℝ) • (G (i - 1) k + G (i + 2) k)

theorem edgeFluxYInt2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : ℤ → ℤ → E) (i k : ℤ) :
    edgeFluxYInt2D G i k =
      (13 / 24 : ℝ) • (G i k + G (i + 1) k) - (1 / 24 : ℝ) • (G (i - 1) k + G (i + 2) k) := by rfl

@[simp]
theorem edgeFluxYInt2D_real_apply (G : ℤ → ℤ → ℝ) (i k : ℤ) :
    edgeFluxYInt2D G i k =
      (13 / 24 : ℝ) * (G i k + G (i + 1) k) - (1 / 24 : ℝ) * (G (i - 1) k + G (i + 2) k) := by rfl

/-- Fourth-order interior vertical-edge flux quadrature `J_j^{j+1}|_k F` (`eq:2d_flux_int_y`):
`(13/24)(F_{k,j} + F_{k,j+1}) - (1/24)(F_{k,j-1} + F_{k,j+2})`. -/
noncomputable def edgeFluxXInt2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : ℤ → ℤ → E) (k j : ℤ) : E :=
  (13 / 24 : ℝ) • (F k j + F k (j + 1)) - (1 / 24 : ℝ) • (F k (j - 1) + F k (j + 2))

theorem edgeFluxXInt2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : ℤ → ℤ → E) (k j : ℤ) :
    edgeFluxXInt2D F k j =
      (13 / 24 : ℝ) • (F k j + F k (j + 1)) - (1 / 24 : ℝ) • (F k (j - 1) + F k (j + 2)) := by rfl

@[simp]
theorem edgeFluxXInt2D_real_apply (F : ℤ → ℤ → ℝ) (k j : ℤ) :
    edgeFluxXInt2D F k j =
      (13 / 24 : ℝ) * (F k j + F k (j + 1)) - (1 / 24 : ℝ) * (F k (j - 1) + F k (j + 2)) := by rfl

/-- Third-order left-boundary horizontal-edge flux quadrature `I_0^1|_k G` (`eq:2d_flux_bc_x`):
`(5/12) G_{0,k} + (2/3) G_{1,k} - (1/12) G_{2,k}`. -/
noncomputable def edgeFluxYBcLeft2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : ℤ → ℤ → E) (k : ℤ) : E :=
  (5 / 12 : ℝ) • G 0 k + (2 / 3 : ℝ) • G 1 k - (1 / 12 : ℝ) • G 2 k

theorem edgeFluxYBcLeft2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : ℤ → ℤ → E) (k : ℤ) :
    edgeFluxYBcLeft2D G k =
      (5 / 12 : ℝ) • G 0 k + (2 / 3 : ℝ) • G 1 k - (1 / 12 : ℝ) • G 2 k := by rfl

@[simp]
theorem edgeFluxYBcLeft2D_real_apply (G : ℤ → ℤ → ℝ) (k : ℤ) :
    edgeFluxYBcLeft2D G k =
      (5 / 12 : ℝ) * G 0 k + (2 / 3 : ℝ) * G 1 k - (1 / 12 : ℝ) * G 2 k := by rfl

/-- Third-order bottom-boundary vertical-edge flux quadrature `J_0^1|_k F` (`eq:2d_flux_bc_y`):
`(5/12) F_{k,0} + (2/3) F_{k,1} - (1/12) F_{k,2}`. -/
noncomputable def edgeFluxXBcBottom2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : ℤ → ℤ → E) (k : ℤ) : E :=
  (5 / 12 : ℝ) • F k 0 + (2 / 3 : ℝ) • F k 1 - (1 / 12 : ℝ) • F k 2

theorem edgeFluxXBcBottom2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : ℤ → ℤ → E) (k : ℤ) :
    edgeFluxXBcBottom2D F k =
      (5 / 12 : ℝ) • F k 0 + (2 / 3 : ℝ) • F k 1 - (1 / 12 : ℝ) • F k 2 := by rfl

@[simp]
theorem edgeFluxXBcBottom2D_real_apply (F : ℤ → ℤ → ℝ) (k : ℤ) :
    edgeFluxXBcBottom2D F k =
      (5 / 12 : ℝ) * F k 0 + (2 / 3 : ℝ) * F k 1 - (1 / 12 : ℝ) * F k 2 := by rfl

/-- Fourth-order accuracy of `edgeFluxYInt2D`: integrates every cubic polynomial
`g(x) = a₀ + a₁ x + a₂ x² + a₃ x³` on `[x_i, x_{i+1}]` with zero error (`eq:2d_flux_int_x`). -/
theorem edgeFluxYInt2D_exact_cubic (a₀ a₁ a₂ a₃ : ℝ) {hx : ℝ} (hhx : hx ≠ 0) (i k : ℤ) :
    let g : ℝ → ℝ := fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3
    edgeFluxYInt2D (fun m _ ↦ g (gridNode hx m)) i k = exactCellAverage hx g i := by
  intro g
  rw [edgeFluxYInt2D_real_apply, exactCellAverage_cubic a₀ a₁ a₂ a₃ hhx i]
  dsimp [g]; simp only [gridNode_apply]; push_cast; ring

/-- Fourth-order accuracy of `edgeFluxXInt2D`: integrates every cubic polynomial
`f(y) = a₀ + a₁ y + a₂ y² + a₃ y³` on `[y_j, y_{j+1}]` with zero error (`eq:2d_flux_int_y`). -/
theorem edgeFluxXInt2D_exact_cubic (a₀ a₁ a₂ a₃ : ℝ) {hy : ℝ} (hhy : hy ≠ 0) (k j : ℤ) :
    let f : ℝ → ℝ := fun y ↦ a₀ + a₁ * y + a₂ * y ^ 2 + a₃ * y ^ 3
    edgeFluxXInt2D (fun _ n ↦ f (gridNode hy n)) k j = exactCellAverage hy f j := by
  intro f
  rw [edgeFluxXInt2D_real_apply, exactCellAverage_cubic a₀ a₁ a₂ a₃ hhy j]
  dsimp [f]; simp only [gridNode_apply]; push_cast; ring

/-- Third-order accuracy of `edgeFluxYBcLeft2D`: integrates every quadratic polynomial
`g(x) = a₀ + a₁ x + a₂ x²` on `[x_0, x_1]` with zero error (`eq:2d_flux_bc_x`). -/
theorem edgeFluxYBcLeft2D_exact_quadratic (a₀ a₁ a₂ : ℝ) {hx : ℝ} (hhx : hx ≠ 0) (k : ℤ) :
    let g : ℝ → ℝ := fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2
    edgeFluxYBcLeft2D (fun m _ ↦ g (gridNode hx m)) k = exactCellAverage hx g 0 := by
  intro g
  have hg : g = fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2 + 0 * x ^ 3 := by ext x; simp [g]
  rw [edgeFluxYBcLeft2D_real_apply, hg, exactCellAverage_cubic a₀ a₁ a₂ 0 hhx 0]
  dsimp [g]; simp only [gridNode_apply]; push_cast; ring

/-- Third-order accuracy of `edgeFluxXBcBottom2D`: integrates every quadratic polynomial
`f(y) = a₀ + a₁ y + a₂ y²` on `[y_0, y_1]` with zero error (`eq:2d_flux_bc_y`). -/
theorem edgeFluxXBcBottom2D_exact_quadratic (a₀ a₁ a₂ : ℝ) {hy : ℝ} (hhy : hy ≠ 0) (k : ℤ) :
    let f : ℝ → ℝ := fun y ↦ a₀ + a₁ * y + a₂ * y ^ 2
    edgeFluxXBcBottom2D (fun _ n ↦ f (gridNode hy n)) k = exactCellAverage hy f 0 := by
  intro f
  have hf : f = fun y ↦ a₀ + a₁ * y + a₂ * y ^ 2 + 0 * y ^ 3 := by ext y; simp [f]
  rw [edgeFluxXBcBottom2D_real_apply, hf, exactCellAverage_cubic a₀ a₁ a₂ 0 hhy 0]
  dsimp [f]; simp only [gridNode_apply]; push_cast; ring

/-- Fourth-order interior horizontal-edge average reconstruction (`eq:2d_edge_int`):
`w̄_{i+1/2, j} = (7/12)(w̄_{i+1/2, j-1/2} + w̄_{i+1/2, j+1/2}) -
(1/12)(w̄_{i+1/2, j-3/2} + w̄_{i+1/2, j+3/2})`. -/
noncomputable def edgeAvgHorizInt2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (i j : ℤ) : E :=
  (7 / 12 : ℝ) • (wCell i (j - 1) + wCell i j) -
    (1 / 12 : ℝ) • (wCell i (j - 2) + wCell i (j + 1))

theorem edgeAvgHorizInt2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (i j : ℤ) :
    edgeAvgHorizInt2D wCell i j =
      (7 / 12 : ℝ) • (wCell i (j - 1) + wCell i j) -
        (1 / 12 : ℝ) • (wCell i (j - 2) + wCell i (j + 1)) := by rfl

@[simp]
theorem edgeAvgHorizInt2D_real_apply (wCell : ℤ → ℤ → ℝ) (i j : ℤ) :
    edgeAvgHorizInt2D wCell i j =
      (7 / 12 : ℝ) * (wCell i (j - 1) + wCell i j) -
        (1 / 12 : ℝ) * (wCell i (j - 2) + wCell i (j + 1)) := by rfl

/-- Third-order bottom-boundary horizontal-edge average at `y_0` (`eq:2d_edge_bc_0`):
`w̄_{i+1/2, 0} = (11/6) w̄_{i+1/2, 1/2} - (7/6) w̄_{i+1/2, 3/2} + (1/3) w̄_{i+1/2, 5/2}`. -/
noncomputable def edgeAvgHorizBc02D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (i : ℤ) : E :=
  (11 / 6 : ℝ) • wCell i 0 - (7 / 6 : ℝ) • wCell i 1 + (1 / 3 : ℝ) • wCell i 2

theorem edgeAvgHorizBc02D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (i : ℤ) :
    edgeAvgHorizBc02D wCell i =
      (11 / 6 : ℝ) • wCell i 0 - (7 / 6 : ℝ) • wCell i 1 + (1 / 3 : ℝ) • wCell i 2 := by rfl

@[simp] theorem edgeAvgHorizBc02D_real_apply (wCell : ℤ → ℤ → ℝ) (i : ℤ) :
    edgeAvgHorizBc02D wCell i =
      (11 / 6 : ℝ) * wCell i 0 - (7 / 6 : ℝ) * wCell i 1 + (1 / 3 : ℝ) * wCell i 2 := by rfl

/-- Third-order near-bottom horizontal-edge average reconstruction at `y_1` (`eq:2d_edge_bc_1`):
`w̄_{i+1/2, 1} = (1/3) w̄_{i+1/2, 1/2} + (5/6) w̄_{i+1/2, 3/2} - (1/6) w̄_{i+1/2, 5/2}`. -/
noncomputable def edgeAvgHorizBc12D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (i : ℤ) : E :=
  (1 / 3 : ℝ) • wCell i 0 + (5 / 6 : ℝ) • wCell i 1 - (1 / 6 : ℝ) • wCell i 2

theorem edgeAvgHorizBc12D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (i : ℤ) :
    edgeAvgHorizBc12D wCell i =
      (1 / 3 : ℝ) • wCell i 0 + (5 / 6 : ℝ) • wCell i 1 - (1 / 6 : ℝ) • wCell i 2 := by rfl

@[simp] theorem edgeAvgHorizBc12D_real_apply (wCell : ℤ → ℤ → ℝ) (i : ℤ) :
    edgeAvgHorizBc12D wCell i =
      (1 / 3 : ℝ) * wCell i 0 + (5 / 6 : ℝ) * wCell i 1 - (1 / 6 : ℝ) * wCell i 2 := by rfl

/-- Fourth-order accuracy of `edgeAvgHorizInt2D`: reconstructs the exact horizontal edge average
`h_x⁻¹ ∫_{x_i}^{x_{i+1}} w(x, y_j) dx` whenever `w(x, y) = f(x) (a₀ + a₁ y + a₂ y² + a₃ y³)`
(`eq:2d_edge_int`). -/
theorem edgeAvgHorizInt2D_exact_cubic (f : ℝ → ℝ) (a₀ a₁ a₂ a₃ : ℝ)
    {hx hy : ℝ} (hhy : hy ≠ 0) (i j : ℤ) :
    let g : ℝ → ℝ := fun y ↦ a₀ + a₁ * y + a₂ * y ^ 2 + a₃ * y ^ 3
    let w : ℝ → ℝ → ℝ := fun x y ↦ f x * g y
    edgeAvgHorizInt2D (exactCellAverage2D hx hy w) i j =
      exactCellAverage hx (fun x ↦ w x (gridNode hy j)) i := by
  intro g w
  have hw := fun k ↦ exactCellAverage2D_mul hx hy f g i k
  have h1d : exactCellAverage hx (fun x ↦ w x (gridNode hy j)) i =
      exactCellAverage hx f i * g (gridNode hy j) := by
    simp only [exactCellAverage_apply, smul_eq_mul, w, intervalIntegral.integral_mul_const]; ring
  rw [edgeAvgHorizInt2D_real_apply, hw (j - 1), hw j, hw (j - 2), hw (j + 1), h1d,
    exactCellAverage_cubic a₀ a₁ a₂ a₃ hhy (j - 1), exactCellAverage_cubic a₀ a₁ a₂ a₃ hhy j,
    exactCellAverage_cubic a₀ a₁ a₂ a₃ hhy (j - 2),
    exactCellAverage_cubic a₀ a₁ a₂ a₃ hhy (j + 1)]
  dsimp [g]; simp only [gridNode_apply]; push_cast; ring

/-- Third-order accuracy of `edgeAvgHorizBc02D`: reconstructs the exact bottom-edge average
`h_x⁻¹ ∫_{x_i}^{x_{i+1}} w(x, y_0) dx` whenever `w(x, y) = f(x) (a₀ + a₁ y + a₂ y²)`
(`eq:2d_edge_bc_0`). -/
theorem edgeAvgHorizBc02D_exact_quadratic (f : ℝ → ℝ) (a₀ a₁ a₂ : ℝ)
    {hx hy : ℝ} (hhy : hy ≠ 0) (i : ℤ) :
    let g : ℝ → ℝ := fun y ↦ a₀ + a₁ * y + a₂ * y ^ 2
    let w : ℝ → ℝ → ℝ := fun x y ↦ f x * g y
    edgeAvgHorizBc02D (exactCellAverage2D hx hy w) i =
      exactCellAverage hx (fun x ↦ w x (gridNode hy 0)) i := by
  intro g w
  have hg : g = fun y ↦ a₀ + a₁ * y + a₂ * y ^ 2 + 0 * y ^ 3 := by ext y; simp [g]
  have hw := fun k ↦ exactCellAverage2D_mul hx hy f g i k
  have h1d : exactCellAverage hx (fun x ↦ w x (gridNode hy 0)) i =
      exactCellAverage hx f i * g (gridNode hy 0) := by
    simp only [exactCellAverage_apply, smul_eq_mul, w, intervalIntegral.integral_mul_const]; ring
  rw [edgeAvgHorizBc02D_real_apply, hw 0, hw 1, hw 2, h1d, hg,
    exactCellAverage_cubic a₀ a₁ a₂ 0 hhy 0, exactCellAverage_cubic a₀ a₁ a₂ 0 hhy 1,
    exactCellAverage_cubic a₀ a₁ a₂ 0 hhy 2]
  dsimp [g]; simp only [gridNode_apply]; push_cast; ring

/-- Third-order accuracy of `edgeAvgHorizBc12D`: reconstructs the exact horizontal edge average
`h_x⁻¹ ∫_{x_i}^{x_{i+1}} w(x, y_1) dx` whenever `w(x, y) = f(x) (a₀ + a₁ y + a₂ y²)`
(`eq:2d_edge_bc_1`). -/
theorem edgeAvgHorizBc12D_exact_quadratic (f : ℝ → ℝ) (a₀ a₁ a₂ : ℝ)
    {hx hy : ℝ} (hhy : hy ≠ 0) (i : ℤ) :
    let g : ℝ → ℝ := fun y ↦ a₀ + a₁ * y + a₂ * y ^ 2
    let w : ℝ → ℝ → ℝ := fun x y ↦ f x * g y
    edgeAvgHorizBc12D (exactCellAverage2D hx hy w) i =
      exactCellAverage hx (fun x ↦ w x (gridNode hy 1)) i := by
  intro g w
  have hg : g = fun y ↦ a₀ + a₁ * y + a₂ * y ^ 2 + 0 * y ^ 3 := by ext y; simp [g]
  have hw := fun k ↦ exactCellAverage2D_mul hx hy f g i k
  have h1d : exactCellAverage hx (fun x ↦ w x (gridNode hy 1)) i =
      exactCellAverage hx f i * g (gridNode hy 1) := by
    simp only [exactCellAverage_apply, smul_eq_mul, w, intervalIntegral.integral_mul_const]; ring
  rw [edgeAvgHorizBc12D_real_apply, hw 0, hw 1, hw 2, h1d, hg,
    exactCellAverage_cubic a₀ a₁ a₂ 0 hhy 0, exactCellAverage_cubic a₀ a₁ a₂ 0 hhy 1,
    exactCellAverage_cubic a₀ a₁ a₂ 0 hhy 2]
  dsimp [g]; simp only [gridNode_apply]; push_cast; ring

/-- Fourth-order interior vertical-edge average reconstruction (`section_ext.tex` L110,
symmetric to `eq:2d_edge_int`):
`w̄_{i, j+1/2} = (7/12)(w̄_{i-1/2, j+1/2} + w̄_{i+1/2, j+1/2}) -
(1/12)(w̄_{i-3/2, j+1/2} + w̄_{i+3/2, j+1/2})`. -/
noncomputable def edgeAvgVertInt2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (i j : ℤ) : E :=
  (7 / 12 : ℝ) • (wCell (i - 1) j + wCell i j) -
    (1 / 12 : ℝ) • (wCell (i - 2) j + wCell (i + 1) j)

theorem edgeAvgVertInt2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wCell : ℤ → ℤ → E) (i j : ℤ) :
    edgeAvgVertInt2D wCell i j =
      (7 / 12 : ℝ) • (wCell (i - 1) j + wCell i j) -
        (1 / 12 : ℝ) • (wCell (i - 2) j + wCell (i + 1) j) := by rfl

@[simp] theorem edgeAvgVertInt2D_real_apply (wCell : ℤ → ℤ → ℝ) (i j : ℤ) :
    edgeAvgVertInt2D wCell i j =
      (7 / 12 : ℝ) * (wCell (i - 1) j + wCell i j) -
        (1 / 12 : ℝ) * (wCell (i - 2) j + wCell (i + 1) j) := by rfl

/-- Fourth-order accuracy of `edgeAvgVertInt2D`: reconstructs the exact vertical edge average
`h_y⁻¹ ∫_{y_j}^{y_{j+1}} w(x_i, y) dy` whenever `w(x, y) = (a₀ + a₁ x + a₂ x² + a₃ x³) g(y)`
(`section_ext.tex` L110). -/
theorem edgeAvgVertInt2D_exact_cubic (a₀ a₁ a₂ a₃ : ℝ) (g : ℝ → ℝ)
    {hx hy : ℝ} (hhx : hx ≠ 0) (i j : ℤ) :
    let f : ℝ → ℝ := fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3
    let w : ℝ → ℝ → ℝ := fun x y ↦ f x * g y
    edgeAvgVertInt2D (exactCellAverage2D hx hy w) i j =
      exactCellAverage hy (fun y ↦ w (gridNode hx i) y) j := by
  intro f w
  have hw := fun k ↦ exactCellAverage2D_mul hx hy f g k j
  have h1d : exactCellAverage hy (fun y ↦ w (gridNode hx i) y) j =
      f (gridNode hx i) * exactCellAverage hy g j := by
    simp only [exactCellAverage_apply, smul_eq_mul, w, intervalIntegral.integral_const_mul]; ring
  rw [edgeAvgVertInt2D_real_apply, hw (i - 1), hw i, hw (i - 2), hw (i + 1), h1d,
    exactCellAverage_cubic a₀ a₁ a₂ a₃ hhx (i - 1), exactCellAverage_cubic a₀ a₁ a₂ a₃ hhx i,
    exactCellAverage_cubic a₀ a₁ a₂ a₃ hhx (i - 2),
    exactCellAverage_cubic a₀ a₁ a₂ a₃ hhx (i + 1)]
  dsimp [f]; simp only [gridNode_apply]; push_cast; ring

/-- Inviscid 2D semi-discrete cell-average residual (`eq:2d_semi_cell`):
`h_x⁻¹ (J_j^{j+1}|_{i+1} F - J_j^{j+1}|_i F) + h_y⁻¹ (I_i^{i+1}|_{j+1} G - I_i^{i+1}|_j G)`. -/
noncomputable def hvSemiCellRhs2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hx hy : ℝ) (fluxXEdge fluxYEdge : ℤ → ℤ → E) (i j : ℤ) : E :=
  hx⁻¹ • (fluxXEdge (i + 1) j - fluxXEdge i j) +
    hy⁻¹ • (fluxYEdge i (j + 1) - fluxYEdge i j)

theorem hvSemiCellRhs2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hx hy : ℝ) (fluxXEdge fluxYEdge : ℤ → ℤ → E) (i j : ℤ) :
    hvSemiCellRhs2D hx hy fluxXEdge fluxYEdge i j =
      hx⁻¹ • (fluxXEdge (i + 1) j - fluxXEdge i j) +
        hy⁻¹ • (fluxYEdge i (j + 1) - fluxYEdge i j) := by rfl

@[simp]
theorem hvSemiCellRhs2D_real_apply (hx hy : ℝ) (fluxXEdge fluxYEdge : ℤ → ℤ → ℝ) (i j : ℤ) :
    hvSemiCellRhs2D hx hy fluxXEdge fluxYEdge i j =
      (fluxXEdge (i + 1) j - fluxXEdge i j) / hx +
        (fluxYEdge i (j + 1) - fluxYEdge i j) / hy := by
  simp [hvSemiCellRhs2D_def, div_eq_inv_mul]

/-- Discrete conservation of 2D cell averages on an `N_x × N_y` periodic Cartesian grid:
`∑_{i=0}^{N_x-1} ∑_{j=0}^{N_y-1} (h_x h_y) R_{cell, i, j} = 0`. -/
theorem sum_hvSemiCellRhs2D_periodic_eq_zero {Nx Ny : ℕ} {hx hy : ℝ}
    (hhx : hx ≠ 0) (hhy : hy ≠ 0) (fluxXEdge fluxYEdge : ℤ → ℤ → ℝ)
    (hperX : ∀ j : ℤ, Function.Periodic (fun i ↦ fluxXEdge i j) (Nx : ℤ))
    (hperY : ∀ i : ℤ, Function.Periodic (fun j ↦ fluxYEdge i j) (Ny : ℤ)) :
    ∑ i ∈ Finset.range Nx, ∑ j ∈ Finset.range Ny,
      (hx * hy) * hvSemiCellRhs2D hx hy fluxXEdge fluxYEdge (i : ℤ) (j : ℤ) = 0 := by
  have hterm : ∀ i j : ℕ,
      (hx * hy) * hvSemiCellRhs2D hx hy fluxXEdge fluxYEdge (i : ℤ) (j : ℤ) =
        hy * (fluxXEdge ((i : ℤ) + 1) (j : ℤ) - fluxXEdge (i : ℤ) (j : ℤ)) +
          hx * (fluxYEdge (i : ℤ) ((j : ℤ) + 1) - fluxYEdge (i : ℤ) (j : ℤ)) := fun i j ↦ by
    rw [hvSemiCellRhs2D_real_apply]; field_simp [hhx, hhy]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsumX : ∑ i ∈ Finset.range Nx, ∑ j ∈ Finset.range Ny,
      hy * (fluxXEdge ((i : ℤ) + 1) (j : ℤ) - fluxXEdge (i : ℤ) (j : ℤ)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum, show ∑ i ∈ Finset.range Nx,
      (fluxXEdge ((i : ℤ) + 1) (j : ℤ) - fluxXEdge (i : ℤ) (j : ℤ)) =
      fluxXEdge (Nx : ℤ) (j : ℤ) - fluxXEdge 0 (j : ℤ) from by
        simpa using Finset.sum_range_sub (fun n : ℕ ↦ fluxXEdge (n : ℤ) (j : ℤ)) Nx,
      show fluxXEdge (Nx : ℤ) (j : ℤ) = fluxXEdge 0 (j : ℤ) from by simpa using hperX (j : ℤ) 0,
      sub_self, mul_zero]
  have hsumY : ∑ i ∈ Finset.range Nx, ∑ j ∈ Finset.range Ny,
      hx * (fluxYEdge (i : ℤ) ((j : ℤ) + 1) - fluxYEdge (i : ℤ) (j : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.mul_sum, show ∑ j ∈ Finset.range Ny,
      (fluxYEdge (i : ℤ) ((j : ℤ) + 1) - fluxYEdge (i : ℤ) (j : ℤ)) =
      fluxYEdge (i : ℤ) (Ny : ℤ) - fluxYEdge (i : ℤ) 0 from by
        simpa using Finset.sum_range_sub (fun n : ℕ ↦ fluxYEdge (i : ℤ) (n : ℤ)) Ny,
      show fluxYEdge (i : ℤ) (Ny : ℤ) = fluxYEdge (i : ℤ) 0 from by simpa using hperY (i : ℤ) 0,
      sub_self, mul_zero]
  rw [hsumX, hsumY, add_zero]

/-- Inviscid 2D semi-discrete nodal residual (`eq:2d_semi_node`):
`R_{i,j} Λ_{i,j} [D_x (R_{i,j}⁻¹ W)]_{i,j} + Q_{i,j} Υ_{i,j} [D_y (Q_{i,j}⁻¹ W)]_{i,j}`. -/
noncomputable def hvSemiNodeRhs2D {m : ℕ} (hx hy : ℝ)
    (R Rinv : ℤ → ℤ → Matrix (Fin m) (Fin m) ℝ) (lam : ℤ → ℤ → Fin m → ℝ)
    (Q Qinv : ℤ → ℤ → Matrix (Fin m) (Fin m) ℝ) (ups : ℤ → ℤ → Fin m → ℝ)
    (WNode WEdgeX WEdgeY : ℤ → ℤ → Fin m → ℝ) (i j : ℤ) : Fin m → ℝ :=
  hvSemiNodeRhs1D hx (fun a ↦ R a j) (fun a ↦ Rinv a j) (fun a ↦ lam a j)
      (fun a ↦ WNode a j) (fun a ↦ WEdgeX a j) i +
    hvSemiNodeRhs1D hy (fun b ↦ Q i b) (fun b ↦ Qinv i b) (fun b ↦ ups i b)
      (fun b ↦ WNode i b) (fun b ↦ WEdgeY i b) j

theorem hvSemiNodeRhs2D_def {m : ℕ} (hx hy : ℝ)
    (R Rinv : ℤ → ℤ → Matrix (Fin m) (Fin m) ℝ) (lam : ℤ → ℤ → Fin m → ℝ)
    (Q Qinv : ℤ → ℤ → Matrix (Fin m) (Fin m) ℝ) (ups : ℤ → ℤ → Fin m → ℝ)
    (WNode WEdgeX WEdgeY : ℤ → ℤ → Fin m → ℝ) (i j : ℤ) :
    hvSemiNodeRhs2D hx hy R Rinv lam Q Qinv ups WNode WEdgeX WEdgeY i j =
      hvSemiNodeRhs1D hx (fun a ↦ R a j) (fun a ↦ Rinv a j) (fun a ↦ lam a j)
          (fun a ↦ WNode a j) (fun a ↦ WEdgeX a j) i +
        hvSemiNodeRhs1D hy (fun b ↦ Q i b) (fun b ↦ Qinv i b) (fun b ↦ ups i b)
          (fun b ↦ WNode i b) (fun b ↦ WEdgeY i b) j := by rfl

end CartesianHV2D

/-! ### Entropy Viscosity for 2D Euler Equations on Cartesian Grids (§5.3) -/

section EntropyViscosity2D

/-- 2D conservative state vector `W = [ρ, ρ v₁, ρ v₂, ρ E]^T ∈ Fin 4 → ℝ`. -/
noncomputable def eulerState2D (ρ v₁ v₂ E : ℝ) : Fin 4 → ℝ :=
  ![ρ, ρ * v₁, ρ * v₂, ρ * E]

theorem eulerState2D_def (ρ v₁ v₂ E : ℝ) :
    eulerState2D ρ v₁ v₂ E = ![ρ, ρ * v₁, ρ * v₂, ρ * E] := by rfl

@[simp] theorem eulerState2D_zero (ρ v₁ v₂ E : ℝ) : eulerState2D ρ v₁ v₂ E 0 = ρ := by rfl
@[simp] theorem eulerState2D_one (ρ v₁ v₂ E : ℝ) : eulerState2D ρ v₁ v₂ E 1 = ρ * v₁ := by rfl
@[simp] theorem eulerState2D_two (ρ v₁ v₂ E : ℝ) : eulerState2D ρ v₁ v₂ E 2 = ρ * v₂ := by rfl
@[simp] theorem eulerState2D_three (ρ v₁ v₂ E : ℝ) : eulerState2D ρ v₁ v₂ E 3 = ρ * E := by rfl

/-- Density extracted from a 2D conservative state `W = [W₀, W₁, W₂, W₃]^T`. -/
def density2D (W : Fin 4 → ℝ) : ℝ := W 0

/-- `x`-velocity `v₁ = W₁ / W₀` extracted from a 2D conservative state `W`. -/
noncomputable def velocityX2D (W : Fin 4 → ℝ) : ℝ := W 1 / W 0

/-- `y`-velocity `v₂ = W₂ / W₀` extracted from a 2D conservative state `W`. -/
noncomputable def velocityY2D (W : Fin 4 → ℝ) : ℝ := W 2 / W 0

/-- Specific total energy `E = W₃ / W₀` extracted from a 2D conservative state `W`. -/
noncomputable def totalEnergy2D (W : Fin 4 → ℝ) : ℝ := W 3 / W 0

/-- Polytropic pressure `p(W) = (γ - 1)(W₃ - (W₁² + W₂²) / (2 W₀))` in 2D conservative
variables. -/
noncomputable def pressure2D (γ : ℝ) (W : Fin 4 → ℝ) : ℝ :=
  (γ - 1) * (W 3 - (W 1 ^ 2 + W 2 ^ 2) / (2 * W 0))

/-- Specific entropy `s(W) = p(W) / ρ(W)^γ` in 2D conservative variables. -/
noncomputable def specificEntropy2D (γ : ℝ) (W : Fin 4 → ℝ) : ℝ :=
  eulerSpecificEntropy γ (density2D W) (pressure2D γ W)

/-- Speed of sound `c_s(W) = √(γ p(W) / ρ(W))` in 2D conservative variables. -/
noncomputable def soundSpeed2D (γ : ℝ) (W : Fin 4 → ℝ) : ℝ :=
  eulerSoundSpeed γ (density2D W) (pressure2D γ W)

/-- Maximum 2D characteristic wave speed `v_max(W) = √(v₁² + v₂²) + c_s(W)`
(`section_ext.tex` L219). -/
noncomputable def eulerMaxCharSpeed2D (γ : ℝ) (W : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (velocityX2D W ^ 2 + velocityY2D W ^ 2) + soundSpeed2D γ W

@[simp] theorem density2D_apply (W : Fin 4 → ℝ) : density2D W = W 0 := by rfl
@[simp] theorem velocityX2D_apply (W : Fin 4 → ℝ) : velocityX2D W = W 1 / W 0 := by rfl
@[simp] theorem velocityY2D_apply (W : Fin 4 → ℝ) : velocityY2D W = W 2 / W 0 := by rfl
@[simp] theorem totalEnergy2D_apply (W : Fin 4 → ℝ) : totalEnergy2D W = W 3 / W 0 := by rfl

@[simp]
theorem pressure2D_apply (γ : ℝ) (W : Fin 4 → ℝ) :
    pressure2D γ W = (γ - 1) * (W 3 - (W 1 ^ 2 + W 2 ^ 2) / (2 * W 0)) := by rfl

@[simp]
theorem specificEntropy2D_apply (γ : ℝ) (W : Fin 4 → ℝ) :
    specificEntropy2D γ W = pressure2D γ W / (W 0) ^ γ := by
  simp [specificEntropy2D, eulerSpecificEntropy_apply]

@[simp]
theorem soundSpeed2D_apply (γ : ℝ) (W : Fin 4 → ℝ) :
    soundSpeed2D γ W = Real.sqrt (γ * pressure2D γ W / W 0) := by
  simp [soundSpeed2D, eulerSoundSpeed_apply]

@[simp]
theorem eulerMaxCharSpeed2D_apply (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerMaxCharSpeed2D γ W =
      Real.sqrt ((W 1 / W 0) ^ 2 + (W 2 / W 0) ^ 2) + Real.sqrt (γ * pressure2D γ W / W 0) := by
  simp [eulerMaxCharSpeed2D, soundSpeed2D_apply]

/-- 2D Euler artificial-viscosity scaling matrix `A₁(W)` (`eq:ext_ev_scale`). -/
noncomputable def eulerScalingMatrixA1 (W : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, 0, 0], ![-velocityX2D W, 1, 0, 0],
    ![-velocityY2D W / 2, 0, 1 / 2, 0],
    ![-totalEnergy2D W + velocityY2D W ^ 2 / 2, 0, -velocityY2D W / 2, 1]]

theorem eulerScalingMatrixA1_def (W : Fin 4 → ℝ) :
    eulerScalingMatrixA1 W =
      ![![1, 0, 0, 0], ![-velocityX2D W, 1, 0, 0],
        ![-velocityY2D W / 2, 0, 1 / 2, 0],
        ![-totalEnergy2D W + velocityY2D W ^ 2 / 2, 0, -velocityY2D W / 2, 1]] := by rfl

/-- 2D Euler artificial-viscosity scaling matrix `A₂(W)` (`eq:ext_ev_scale`). -/
noncomputable def eulerScalingMatrixA2 (W : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, 0, 0, 0], ![0, 0, 0, 0],
    ![-velocityX2D W / 2, 1 / 2, 0, 0],
    ![-velocityX2D W * velocityY2D W / 2, velocityY2D W / 2, 0, 0]]

theorem eulerScalingMatrixA2_def (W : Fin 4 → ℝ) :
    eulerScalingMatrixA2 W =
      ![![0, 0, 0, 0], ![0, 0, 0, 0],
        ![-velocityX2D W / 2, 1 / 2, 0, 0],
        ![-velocityX2D W * velocityY2D W / 2, velocityY2D W / 2, 0, 0]] := by rfl

/-- 2D Euler artificial-viscosity scaling matrix `B₁(W)` (`eq:ext_ev_scale`). -/
noncomputable def eulerScalingMatrixB1 (W : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, 0, 0, 0], ![-velocityY2D W / 2, 0, 1 / 2, 0],
    ![0, 0, 0, 0],
    ![-velocityX2D W * velocityY2D W / 2, 0, velocityX2D W / 2, 0]]

theorem eulerScalingMatrixB1_def (W : Fin 4 → ℝ) :
    eulerScalingMatrixB1 W =
      ![![0, 0, 0, 0], ![-velocityY2D W / 2, 0, 1 / 2, 0],
        ![0, 0, 0, 0],
        ![-velocityX2D W * velocityY2D W / 2, 0, velocityX2D W / 2, 0]] := by rfl

/-- 2D Euler artificial-viscosity scaling matrix `B₂(W)` (`eq:ext_ev_scale`). -/
noncomputable def eulerScalingMatrixB2 (W : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, 0, 0], ![-velocityX2D W / 2, 1 / 2, 0, 0],
    ![-velocityY2D W, 0, 1, 0],
    ![-totalEnergy2D W + velocityX2D W ^ 2 / 2, -velocityX2D W / 2, 0, 1]]

theorem eulerScalingMatrixB2_def (W : Fin 4 → ℝ) :
    eulerScalingMatrixB2 W =
      ![![1, 0, 0, 0], ![-velocityX2D W / 2, 1 / 2, 0, 0],
        ![-velocityY2D W, 0, 1, 0],
        ![-totalEnergy2D W + velocityX2D W ^ 2 / 2, -velocityX2D W / 2, 0, 1]] := by rfl

/-- Action of `A₁(W) W_x + A₂(W) W_y` on smooth states `W = [ρ, ρ v₁, ρ v₂, ρ E]^T` (`ρ ≠ 0`):
isolates `[ρ_x, ρ v_{1x}, (1/2) ρ (v_{2x} + v_{1y}), ρ E_x + (1/2) ρ v₂ (v_{1y} - v_{2x})]^T`
(`eq:ext_ev_eqn`, `eq:ext_ev_scale`). -/
theorem eulerScalingMatrixA1_mulVec_add_A2_mulVec
    {ρ v₁ v₂ E ρx ρy v1x v1y v2x v2y Ex Ey : ℝ} (hρ : ρ ≠ 0) :
    let W := eulerState2D ρ v₁ v₂ E
    let Wx := ![ρx, ρ * v1x + v₁ * ρx, ρ * v2x + v₂ * ρx, ρ * Ex + E * ρx]
    let Wy := ![ρy, ρ * v1y + v₁ * ρy, ρ * v2y + v₂ * ρy, ρ * Ey + E * ρy]
    eulerScalingMatrixA1 W *ᵥ Wx + eulerScalingMatrixA2 W *ᵥ Wy =
      ![ρx, ρ * v1x, ρ * (v2x + v1y) / 2, ρ * Ex + ρ * v₂ * (v1y - v2x) / 2] := by
  ext i
  fin_cases i <;>
    simp [eulerScalingMatrixA1, eulerScalingMatrixA2, velocityX2D, velocityY2D,
      totalEnergy2D, eulerState2D, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    field_simp [hρ] <;> ring

/-- Action of `B₁(W) W_x + B₂(W) W_y` on smooth states `W = [ρ, ρ v₁, ρ v₂, ρ E]^T` (`ρ ≠ 0`):
isolates `[ρ_y, (1/2) ρ (v_{1y} + v_{2x}), ρ v_{2y}, ρ E_y + (1/2) ρ v₁ (v_{2x} - v_{1y})]^T`
(`eq:ext_ev_eqn`, `eq:ext_ev_scale`). -/
theorem eulerScalingMatrixB1_mulVec_add_B2_mulVec
    {ρ v₁ v₂ E ρx ρy v1x v1y v2x v2y Ex Ey : ℝ} (hρ : ρ ≠ 0) :
    let W := eulerState2D ρ v₁ v₂ E
    let Wx := ![ρx, ρ * v1x + v₁ * ρx, ρ * v2x + v₂ * ρx, ρ * Ex + E * ρx]
    let Wy := ![ρy, ρ * v1y + v₁ * ρy, ρ * v2y + v₂ * ρy, ρ * Ey + E * ρy]
    eulerScalingMatrixB1 W *ᵥ Wx + eulerScalingMatrixB2 W *ᵥ Wy =
      ![ρy, ρ * (v1y + v2x) / 2, ρ * v2y, ρ * Ey + ρ * v₁ * (v2x - v1y) / 2] := by
  ext i
  fin_cases i <;>
    simp [eulerScalingMatrixB1, eulerScalingMatrixB2, velocityX2D, velocityY2D,
      totalEnergy2D, eulerState2D, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    field_simp [hρ] <;> ring

/-- Total-energy conservation property of `A₁, A₂, B₁, B₂`: when `E_x = E_y = 0` and the
velocity field is irrotational (`v_{1y} = v_{2x}`), the energy components of both diffusive
fluxes vanish identically. -/
theorem eulerScalingMatrix_energy_eq_zero
    {ρ v₁ v₂ E ρx ρy v1x v1y v2x v2y : ℝ} (hρ : ρ ≠ 0) (hirr : v1y = v2x) :
    let W := eulerState2D ρ v₁ v₂ E
    let Wx := ![ρx, ρ * v1x + v₁ * ρx, ρ * v2x + v₂ * ρx, E * ρx]
    let Wy := ![ρy, ρ * v1y + v₁ * ρy, ρ * v2y + v₂ * ρy, E * ρy]
    (eulerScalingMatrixA1 W *ᵥ Wx + eulerScalingMatrixA2 W *ᵥ Wy) 3 = 0 ∧
      (eulerScalingMatrixB1 W *ᵥ Wx + eulerScalingMatrixB2 W *ᵥ Wy) 3 = 0 := by
  have hWx : (![ρx, ρ * v1x + v₁ * ρx, ρ * v2x + v₂ * ρx, E * ρx] : Fin 4 → ℝ) =
      ![ρx, ρ * v1x + v₁ * ρx, ρ * v2x + v₂ * ρx, ρ * 0 + E * ρx] := by
    ext i; fin_cases i <;> simp
  have hWy : (![ρy, ρ * v1y + v₁ * ρy, ρ * v2y + v₂ * ρy, E * ρy] : Fin 4 → ℝ) =
      ![ρy, ρ * v1y + v₁ * ρy, ρ * v2y + v₂ * ρy, ρ * 0 + E * ρy] := by
    ext i; fin_cases i <;> simp
  dsimp only
  rw [hWx, hWy, eulerScalingMatrixA1_mulVec_add_A2_mulVec (Ex := 0) (Ey := 0) hρ,
    eulerScalingMatrixB1_mulVec_add_B2_mulVec (Ex := 0) (Ey := 0) hρ]
  simp [hirr]

/-- Third-order derivative tensor `∂A₁ / ∂W` of `eulerScalingMatrixA1`
(`section_ext.tex` L124–129, L186). -/
noncomputable def eulerScalingTensorA1 (W : Fin 4 → ℝ) (a b c : Fin 4) : ℝ :=
  match a, b, c with
  | 1, 0, 0 => W 1 / W 0 ^ 2 | 1, 0, 1 => -1 / W 0
  | 2, 0, 0 => W 2 / (2 * W 0 ^ 2) | 2, 0, 2 => -1 / (2 * W 0)
  | 3, 0, 0 => W 3 / W 0 ^ 2 - W 2 ^ 2 / W 0 ^ 3 | 3, 0, 2 => W 2 / W 0 ^ 2
  | 3, 0, 3 => -1 / W 0 | 3, 2, 0 => W 2 / (2 * W 0 ^ 2) | 3, 2, 2 => -1 / (2 * W 0)
  | _, _, _ => 0

theorem eulerScalingTensorA1_def (W : Fin 4 → ℝ) (a b c : Fin 4) :
    eulerScalingTensorA1 W a b c =
      match a, b, c with
      | 1, 0, 0 => W 1 / W 0 ^ 2 | 1, 0, 1 => -1 / W 0
      | 2, 0, 0 => W 2 / (2 * W 0 ^ 2) | 2, 0, 2 => -1 / (2 * W 0)
      | 3, 0, 0 => W 3 / W 0 ^ 2 - W 2 ^ 2 / W 0 ^ 3 | 3, 0, 2 => W 2 / W 0 ^ 2
      | 3, 0, 3 => -1 / W 0 | 3, 2, 0 => W 2 / (2 * W 0 ^ 2) | 3, 2, 2 => -1 / (2 * W 0)
      | _, _, _ => 0 := by rfl

/-- Third-order derivative tensor `∂A₂ / ∂W` of `eulerScalingMatrixA2`
(`section_ext.tex` L130–135, L187). -/
noncomputable def eulerScalingTensorA2 (W : Fin 4 → ℝ) (a b c : Fin 4) : ℝ :=
  match a, b, c with
  | 2, 0, 0 => W 1 / (2 * W 0 ^ 2) | 2, 0, 1 => -1 / (2 * W 0)
  | 3, 0, 0 => W 1 * W 2 / W 0 ^ 3
  | 3, 0, 1 => -W 2 / (2 * W 0 ^ 2) | 3, 0, 2 => -W 1 / (2 * W 0 ^ 2)
  | 3, 1, 0 => -W 2 / (2 * W 0 ^ 2) | 3, 1, 2 => 1 / (2 * W 0)
  | _, _, _ => 0

theorem eulerScalingTensorA2_def (W : Fin 4 → ℝ) (a b c : Fin 4) :
    eulerScalingTensorA2 W a b c =
      match a, b, c with
      | 2, 0, 0 => W 1 / (2 * W 0 ^ 2) | 2, 0, 1 => -1 / (2 * W 0)
      | 3, 0, 0 => W 1 * W 2 / W 0 ^ 3
      | 3, 0, 1 => -W 2 / (2 * W 0 ^ 2) | 3, 0, 2 => -W 1 / (2 * W 0 ^ 2)
      | 3, 1, 0 => -W 2 / (2 * W 0 ^ 2) | 3, 1, 2 => 1 / (2 * W 0)
      | _, _, _ => 0 := by rfl

/-- Third-order derivative tensor `∂B₁ / ∂W` of `eulerScalingMatrixB1`
(`section_ext.tex` L136–141, L188). -/
noncomputable def eulerScalingTensorB1 (W : Fin 4 → ℝ) (a b c : Fin 4) : ℝ :=
  match a, b, c with
  | 1, 0, 0 => W 2 / (2 * W 0 ^ 2) | 1, 0, 2 => -1 / (2 * W 0)
  | 3, 0, 0 => W 1 * W 2 / W 0 ^ 3
  | 3, 0, 1 => -W 2 / (2 * W 0 ^ 2) | 3, 0, 2 => -W 1 / (2 * W 0 ^ 2)
  | 3, 2, 0 => -W 1 / (2 * W 0 ^ 2) | 3, 2, 1 => 1 / (2 * W 0)
  | _, _, _ => 0

theorem eulerScalingTensorB1_def (W : Fin 4 → ℝ) (a b c : Fin 4) :
    eulerScalingTensorB1 W a b c =
      match a, b, c with
      | 1, 0, 0 => W 2 / (2 * W 0 ^ 2) | 1, 0, 2 => -1 / (2 * W 0)
      | 3, 0, 0 => W 1 * W 2 / W 0 ^ 3
      | 3, 0, 1 => -W 2 / (2 * W 0 ^ 2) | 3, 0, 2 => -W 1 / (2 * W 0 ^ 2)
      | 3, 2, 0 => -W 1 / (2 * W 0 ^ 2) | 3, 2, 1 => 1 / (2 * W 0)
      | _, _, _ => 0 := by rfl

/-- Third-order derivative tensor `∂B₂ / ∂W` of `eulerScalingMatrixB2`
(`section_ext.tex` L142–148, L189). -/
noncomputable def eulerScalingTensorB2 (W : Fin 4 → ℝ) (a b c : Fin 4) : ℝ :=
  match a, b, c with
  | 1, 0, 0 => W 1 / (2 * W 0 ^ 2) | 1, 0, 1 => -1 / (2 * W 0)
  | 2, 0, 0 => W 2 / W 0 ^ 2 | 2, 0, 2 => -1 / W 0
  | 3, 0, 0 => W 3 / W 0 ^ 2 - W 1 ^ 2 / W 0 ^ 3 | 3, 0, 1 => W 1 / W 0 ^ 2
  | 3, 0, 3 => -1 / W 0 | 3, 1, 0 => W 1 / (2 * W 0 ^ 2) | 3, 1, 1 => -1 / (2 * W 0)
  | _, _, _ => 0

theorem eulerScalingTensorB2_def (W : Fin 4 → ℝ) (a b c : Fin 4) :
    eulerScalingTensorB2 W a b c =
      match a, b, c with
      | 1, 0, 0 => W 1 / (2 * W 0 ^ 2) | 1, 0, 1 => -1 / (2 * W 0)
      | 2, 0, 0 => W 2 / W 0 ^ 2 | 2, 0, 2 => -1 / W 0
      | 3, 0, 0 => W 3 / W 0 ^ 2 - W 1 ^ 2 / W 0 ^ 3 | 3, 0, 1 => W 1 / W 0 ^ 2
      | 3, 0, 3 => -1 / W 0 | 3, 1, 0 => W 1 / (2 * W 0 ^ 2) | 3, 1, 1 => -1 / (2 * W 0)
      | _, _, _ => 0 := by rfl

private lemma hasDerivAt_coord_div_2d {W : Fin 4 → ℝ} (hρ : W 0 ≠ 0) (k c : Fin 4) :
    HasDerivAt
      (fun t : ℝ ↦ (W + t • (Pi.single c (1 : ℝ) : Fin 4 → ℝ)) k /
        (W + t • (Pi.single c (1 : ℝ) : Fin 4 → ℝ)) 0)
      (((Pi.single c (1 : ℝ) : Fin 4 → ℝ) k * W 0 -
        W k * (Pi.single c (1 : ℝ) : Fin 4 → ℝ) 0) / W 0 ^ 2) 0 := by
  let e : Fin 4 → ℝ := Pi.single c (1 : ℝ)
  have hc : ∀ m : Fin 4, HasDerivAt (fun t : ℝ ↦ (W + t • e) m) (e m) 0 := fun m ↦ by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (e m)).const_add (W m))
  have hd := (hc k).div (hc 0) (by simpa using hρ)
  simp only [zero_smul, add_zero] at hd
  exact hd

/-- Exact partial derivatives `∂(A₁)_{ab} / ∂W_c` of `eulerScalingMatrixA1` along `W + t e_c`
at `t = 0` whenever `W 0 ≠ 0` (`section_ext.tex` L186). -/
theorem hasDerivAt_eulerScalingMatrixA1 {W : Fin 4 → ℝ} (hρ : W 0 ≠ 0) (a b c : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ eulerScalingMatrixA1 (W + t • Pi.single c 1) a b)
      (eulerScalingTensorA1 W a b c) 0 := by
  have hv1 := hasDerivAt_coord_div_2d hρ 1 c
  have hv2 := hasDerivAt_coord_div_2d hρ 2 c
  have hE := hasDerivAt_coord_div_2d hρ 3 c
  fin_cases a <;> fin_cases b <;>
    first
    | simpa [eulerScalingMatrixA1, eulerScalingTensorA1] using hasDerivAt_const 0 (0 : ℝ)
    | simpa [eulerScalingMatrixA1, eulerScalingTensorA1] using hasDerivAt_const 0 (1 : ℝ)
    | simpa [eulerScalingMatrixA1, eulerScalingTensorA1] using hasDerivAt_const 0 (1 / 2 : ℝ)
    | (refine hv1.neg.congr_deriv ?_;
        fin_cases c <;> simp [eulerScalingTensorA1] <;> field_simp [hρ])
    | (refine (hv2.neg.div_const 2).congr_deriv ?_;
        fin_cases c <;> simp [eulerScalingTensorA1] <;> field_simp [hρ])
    | (refine (hE.neg.add ((hv2.pow 2).div_const 2)).congr_deriv ?_;
        fin_cases c <;> simp [eulerScalingTensorA1] <;> field_simp [hρ]; ring)

/-- Exact partial derivatives `∂(A₂)_{ab} / ∂W_c` of `eulerScalingMatrixA2` along `W + t e_c`
at `t = 0` whenever `W 0 ≠ 0` (`section_ext.tex` L187). -/
theorem hasDerivAt_eulerScalingMatrixA2 {W : Fin 4 → ℝ} (hρ : W 0 ≠ 0) (a b c : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ eulerScalingMatrixA2 (W + t • Pi.single c 1) a b)
      (eulerScalingTensorA2 W a b c) 0 := by
  have hv1 := hasDerivAt_coord_div_2d hρ 1 c
  have hv2 := hasDerivAt_coord_div_2d hρ 2 c
  fin_cases a <;> fin_cases b <;>
    first
    | simpa [eulerScalingMatrixA2, eulerScalingTensorA2] using hasDerivAt_const 0 (0 : ℝ)
    | simpa [eulerScalingMatrixA2, eulerScalingTensorA2] using hasDerivAt_const 0 (1 / 2 : ℝ)
    | (refine (hv1.neg.div_const 2).congr_deriv ?_;
        fin_cases c <;> simp [eulerScalingTensorA2] <;> field_simp [hρ])
    | (refine (((hv1.neg.mul hv2).div_const 2)).congr_deriv ?_;
        fin_cases c <;> simp [eulerScalingTensorA2] <;> field_simp [hρ]; ring)
    | (refine (hv2.div_const 2).congr_deriv ?_;
        fin_cases c <;> simp [eulerScalingTensorA2] <;> field_simp [hρ])

/-- Exact partial derivatives `∂(B₁)_{ab} / ∂W_c` of `eulerScalingMatrixB1` along `W + t e_c`
at `t = 0` whenever `W 0 ≠ 0` (`section_ext.tex` L188). -/
theorem hasDerivAt_eulerScalingMatrixB1 {W : Fin 4 → ℝ} (hρ : W 0 ≠ 0) (a b c : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ eulerScalingMatrixB1 (W + t • Pi.single c 1) a b)
      (eulerScalingTensorB1 W a b c) 0 := by
  have hv1 := hasDerivAt_coord_div_2d hρ 1 c
  have hv2 := hasDerivAt_coord_div_2d hρ 2 c
  fin_cases a <;> fin_cases b <;>
    first
    | simpa [eulerScalingMatrixB1, eulerScalingTensorB1] using hasDerivAt_const 0 (0 : ℝ)
    | simpa [eulerScalingMatrixB1, eulerScalingTensorB1] using hasDerivAt_const 0 (1 / 2 : ℝ)
    | (refine (hv2.neg.div_const 2).congr_deriv ?_;
        fin_cases c <;> simp [eulerScalingTensorB1] <;> field_simp [hρ])
    | (refine (((hv1.neg.mul hv2).div_const 2)).congr_deriv ?_;
        fin_cases c <;> simp [eulerScalingTensorB1] <;> field_simp [hρ]; ring)
    | (refine (hv1.div_const 2).congr_deriv ?_;
        fin_cases c <;> simp [eulerScalingTensorB1] <;> field_simp [hρ])

/-- Exact partial derivatives `∂(B₂)_{ab} / ∂W_c` of `eulerScalingMatrixB2` along `W + t e_c`
at `t = 0` whenever `W 0 ≠ 0` (`section_ext.tex` L189). -/
theorem hasDerivAt_eulerScalingMatrixB2 {W : Fin 4 → ℝ} (hρ : W 0 ≠ 0) (a b c : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ eulerScalingMatrixB2 (W + t • Pi.single c 1) a b)
      (eulerScalingTensorB2 W a b c) 0 := by
  have hv1 := hasDerivAt_coord_div_2d hρ 1 c
  have hv2 := hasDerivAt_coord_div_2d hρ 2 c
  have hE := hasDerivAt_coord_div_2d hρ 3 c
  fin_cases a <;> fin_cases b <;>
    first
    | simpa [eulerScalingMatrixB2, eulerScalingTensorB2] using hasDerivAt_const 0 (0 : ℝ)
    | simpa [eulerScalingMatrixB2, eulerScalingTensorB2] using hasDerivAt_const 0 (1 : ℝ)
    | simpa [eulerScalingMatrixB2, eulerScalingTensorB2] using hasDerivAt_const 0 (1 / 2 : ℝ)
    | (refine (hv1.neg.div_const 2).congr_deriv ?_;
        fin_cases c <;> simp [eulerScalingTensorB2] <;> field_simp [hρ])
    | (refine hv2.neg.congr_deriv ?_;
        fin_cases c <;> simp [eulerScalingTensorB2] <;> field_simp [hρ])
    | (refine (hE.neg.add ((hv1.pow 2).div_const 2)).congr_deriv ?_;
        fin_cases c <;> simp [eulerScalingTensorB2] <;> field_simp [hρ]; ring)

/-- Vertical-edge centered `x`-derivative `[D_x^c W]_{i, j+1/2} = h_x⁻¹ (W̄_{i+1/2, j+1/2} -
W̄_{i-1/2, j+1/2})` (`section_ext.tex` L179). -/
noncomputable def ddoCentralXEdge2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hx : ℝ) (WCell : ℤ → ℤ → E) (i j : ℤ) : E :=
  hx⁻¹ • (WCell i j - WCell (i - 1) j)

theorem ddoCentralXEdge2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hx : ℝ) (WCell : ℤ → ℤ → E) (i j : ℤ) :
    ddoCentralXEdge2D hx WCell i j = hx⁻¹ • (WCell i j - WCell (i - 1) j) := by rfl

@[simp] theorem ddoCentralXEdge2D_real_apply (hx : ℝ) (WCell : ℤ → ℤ → ℝ) (i j : ℤ) :
    ddoCentralXEdge2D hx WCell i j = (WCell i j - WCell (i - 1) j) / hx := by
  simp [ddoCentralXEdge2D_def, div_eq_inv_mul]

/-- Vertical-edge centered `y`-derivative `[D_y^c W]_{i, j+1/2} = h_y⁻¹ (W_{i, j+1} - W_{i, j})`
(`section_ext.tex` L180). -/
noncomputable def ddoCentralYEdge2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hy : ℝ) (WNode : ℤ → ℤ → E) (i j : ℤ) : E :=
  hy⁻¹ • (WNode i (j + 1) - WNode i j)

theorem ddoCentralYEdge2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hy : ℝ) (WNode : ℤ → ℤ → E) (i j : ℤ) :
    ddoCentralYEdge2D hy WNode i j = hy⁻¹ • (WNode i (j + 1) - WNode i j) := by rfl

@[simp] theorem ddoCentralYEdge2D_real_apply (hy : ℝ) (WNode : ℤ → ℤ → ℝ) (i j : ℤ) :
    ddoCentralYEdge2D hy WNode i j = (WNode i (j + 1) - WNode i j) / hy := by
  simp [ddoCentralYEdge2D_def, div_eq_inv_mul]

/-- Horizontal-edge centered `x`-derivative
`[D_x^c W]_{i+1/2, j} = h_x⁻¹ (W_{i+1, j} - W_{i, j})` (`section_ext.tex` L182). -/
noncomputable def ddoCentralXHorizEdge2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hx : ℝ) (WNode : ℤ → ℤ → E) (i j : ℤ) : E :=
  hx⁻¹ • (WNode (i + 1) j - WNode i j)

theorem ddoCentralXHorizEdge2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hx : ℝ) (WNode : ℤ → ℤ → E) (i j : ℤ) :
    ddoCentralXHorizEdge2D hx WNode i j = hx⁻¹ • (WNode (i + 1) j - WNode i j) := by rfl

@[simp] theorem ddoCentralXHorizEdge2D_real_apply (hx : ℝ) (WNode : ℤ → ℤ → ℝ) (i j : ℤ) :
    ddoCentralXHorizEdge2D hx WNode i j = (WNode (i + 1) j - WNode i j) / hx := by
  simp [ddoCentralXHorizEdge2D_def, div_eq_inv_mul]

/-- Horizontal-edge centered `y`-derivative
`[D_y^c W]_{i+1/2, j} = h_y⁻¹ (W̄_{i+1/2, j+1/2} - W̄_{i+1/2, j-1/2})`
(`section_ext.tex` L182). -/
noncomputable def ddoCentralYHorizEdge2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hy : ℝ) (WCell : ℤ → ℤ → E) (i j : ℤ) : E :=
  hy⁻¹ • (WCell i j - WCell i (j - 1))

theorem ddoCentralYHorizEdge2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hy : ℝ) (WCell : ℤ → ℤ → E) (i j : ℤ) :
    ddoCentralYHorizEdge2D hy WCell i j = hy⁻¹ • (WCell i j - WCell i (j - 1)) := by rfl

@[simp] theorem ddoCentralYHorizEdge2D_real_apply (hy : ℝ) (WCell : ℤ → ℤ → ℝ) (i j : ℤ) :
    ddoCentralYHorizEdge2D hy WCell i j = (WCell i j - WCell i (j - 1)) / hy := by
  simp [ddoCentralYHorizEdge2D_def, div_eq_inv_mul]

/-- Nodal centered `x`-derivative `[D_x^c W]_{i, j} = h_x⁻¹ (W̄_{i+1/2, j} - W̄_{i-1/2, j})`
(`section_ext.tex` L193). -/
noncomputable def ddoCentralXNode2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hx : ℝ) (WEdgeX : ℤ → ℤ → E) (i j : ℤ) : E :=
  hx⁻¹ • (WEdgeX i j - WEdgeX (i - 1) j)

theorem ddoCentralXNode2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hx : ℝ) (WEdgeX : ℤ → ℤ → E) (i j : ℤ) :
    ddoCentralXNode2D hx WEdgeX i j = hx⁻¹ • (WEdgeX i j - WEdgeX (i - 1) j) := by rfl

@[simp] theorem ddoCentralXNode2D_real_apply (hx : ℝ) (WEdgeX : ℤ → ℤ → ℝ) (i j : ℤ) :
    ddoCentralXNode2D hx WEdgeX i j = (WEdgeX i j - WEdgeX (i - 1) j) / hx := by
  simp [ddoCentralXNode2D_def, div_eq_inv_mul]

/-- Nodal centered second `x`-derivative
`[D_{xx}^c W]_{i, j} = h_x⁻² (3 W̄_{i-1/2, j} - 6 W_{i, j} + 3 W̄_{i+1/2, j})`
(`section_ext.tex` L194). -/
noncomputable def ddoCentralXXNode2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hx : ℝ) (WNode WEdgeX : ℤ → ℤ → E) (i j : ℤ) : E :=
  (hx ^ 2)⁻¹ • ((3 : ℝ) • WEdgeX (i - 1) j - (6 : ℝ) • WNode i j + (3 : ℝ) • WEdgeX i j)

theorem ddoCentralXXNode2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hx : ℝ) (WNode WEdgeX : ℤ → ℤ → E) (i j : ℤ) :
    ddoCentralXXNode2D hx WNode WEdgeX i j =
      (hx ^ 2)⁻¹ •
        ((3 : ℝ) • WEdgeX (i - 1) j - (6 : ℝ) • WNode i j + (3 : ℝ) • WEdgeX i j) := by rfl

@[simp] theorem ddoCentralXXNode2D_real_apply (hx : ℝ) (WNode WEdgeX : ℤ → ℤ → ℝ) (i j : ℤ) :
    ddoCentralXXNode2D hx WNode WEdgeX i j =
      (3 * WEdgeX (i - 1) j - 6 * WNode i j + 3 * WEdgeX i j) / hx ^ 2 := by
  simp [ddoCentralXXNode2D_def, div_eq_inv_mul]

/-- Nodal centered `y`-derivative `[D_y^c W]_{i, j} = h_y⁻¹ (W̄_{i, j+1/2} - W̄_{i, j-1/2})`
(`section_ext.tex` L188–189, L193). -/
noncomputable def ddoCentralYNode2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hy : ℝ) (WEdgeY : ℤ → ℤ → E) (i j : ℤ) : E :=
  hy⁻¹ • (WEdgeY i j - WEdgeY i (j - 1))

theorem ddoCentralYNode2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hy : ℝ) (WEdgeY : ℤ → ℤ → E) (i j : ℤ) :
    ddoCentralYNode2D hy WEdgeY i j = hy⁻¹ • (WEdgeY i j - WEdgeY i (j - 1)) := by rfl

@[simp] theorem ddoCentralYNode2D_real_apply (hy : ℝ) (WEdgeY : ℤ → ℤ → ℝ) (i j : ℤ) :
    ddoCentralYNode2D hy WEdgeY i j = (WEdgeY i j - WEdgeY i (j - 1)) / hy := by
  simp [ddoCentralYNode2D_def, div_eq_inv_mul]

/-- Nodal centered second `y`-derivative
`[D_{yy}^c W]_{i, j} = h_y⁻² (3 W̄_{i, j-1/2} - 6 W_{i, j} + 3 W̄_{i, j+1/2})`
(`section_ext.tex` L189, L194). -/
noncomputable def ddoCentralYYNode2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hy : ℝ) (WNode WEdgeY : ℤ → ℤ → E) (i j : ℤ) : E :=
  (hy ^ 2)⁻¹ • ((3 : ℝ) • WEdgeY i (j - 1) - (6 : ℝ) • WNode i j + (3 : ℝ) • WEdgeY i j)

theorem ddoCentralYYNode2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hy : ℝ) (WNode WEdgeY : ℤ → ℤ → E) (i j : ℤ) :
    ddoCentralYYNode2D hy WNode WEdgeY i j =
      (hy ^ 2)⁻¹ •
        ((3 : ℝ) • WEdgeY i (j - 1) - (6 : ℝ) • WNode i j + (3 : ℝ) • WEdgeY i j) := by rfl

@[simp]
theorem ddoCentralYYNode2D_real_apply (hy : ℝ) (WNode WEdgeY : ℤ → ℤ → ℝ) (i j : ℤ) :
    ddoCentralYYNode2D hy WNode WEdgeY i j =
      (3 * WEdgeY i (j - 1) - 6 * WNode i j + 3 * WEdgeY i j) / hy ^ 2 := by
  simp [ddoCentralYYNode2D_def, div_eq_inv_mul]

/-- Second-order spatial consistency: `ddoCentralYYNode2D` is exact along any vertical slice of
`w(x, y) = f(x) (a₀ + a₁ y + a₂ y² + a₃ y³)`, returning `w_{yy}(x_i, y_j)`
(`section_ext.tex` L189–194). -/
theorem ddoCentralYYNode2D_exact_cubic (f : ℝ → ℝ) (a₀ a₁ a₂ a₃ : ℝ)
    {hx hy : ℝ} (hhy : hy ≠ 0) (i j : ℤ) :
    let g : ℝ → ℝ := fun y ↦ a₀ + a₁ * y + a₂ * y ^ 2 + a₃ * y ^ 3
    let w : ℝ → ℝ → ℝ := fun x y ↦ f x * g y
    ddoCentralYYNode2D hy (fun m n ↦ w (gridNode hx m) (gridNode hy n))
        (fun m n ↦ exactCellAverage hy (fun y ↦ w (gridNode hx m) y) n) i j =
      f (gridNode hx i) * (2 * a₂ + 6 * a₃ * gridNode hy j) := by
  intro g w
  have h1d : ∀ n : ℤ, exactCellAverage hy (fun y ↦ w (gridNode hx i) y) n =
      f (gridNode hx i) * exactCellAverage hy g n := fun n ↦ by
    simp only [exactCellAverage_apply, smul_eq_mul, w, intervalIntegral.integral_const_mul]; ring
  rw [ddoCentralYYNode2D_real_apply, h1d (j - 1), h1d j]
  have hfac : (3 * (f (gridNode hx i) * exactCellAverage hy g (j - 1)) -
      6 * w (gridNode hx i) (gridNode hy j) +
      3 * (f (gridNode hx i) * exactCellAverage hy g j)) / hy ^ 2 =
      f (gridNode hx i) *
        ddoCentralSecond hy (fun n ↦ g (gridNode hy n)) (exactCellAverage hy g) j := by
    rw [ddoCentralSecond_real_apply]; dsimp [w]; ring
  rw [hfac, ddoCentralSecond_exact_cubic a₀ a₁ a₂ a₃ hhy j]

/-- Nodal centered mixed derivative `[D_{xy}^c W]_{i, j} =
(h_x h_y)⁻¹ (W̄_{i-1/2, j-1/2} - W̄_{i-1/2, j+1/2} - W̄_{i+1/2, j-1/2} + W̄_{i+1/2, j+1/2})`
(`section_ext.tex` L195). -/
noncomputable def ddoCentralXYNode2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hx hy : ℝ) (WCell : ℤ → ℤ → E) (i j : ℤ) : E :=
  (hx * hy)⁻¹ •
    (WCell (i - 1) (j - 1) - WCell (i - 1) j - WCell i (j - 1) + WCell i j)

theorem ddoCentralXYNode2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hx hy : ℝ) (WCell : ℤ → ℤ → E) (i j : ℤ) :
    ddoCentralXYNode2D hx hy WCell i j =
      (hx * hy)⁻¹ •
        (WCell (i - 1) (j - 1) - WCell (i - 1) j - WCell i (j - 1) + WCell i j) := by rfl

@[simp]
theorem ddoCentralXYNode2D_real_apply (hx hy : ℝ) (WCell : ℤ → ℤ → ℝ) (i j : ℤ) :
    ddoCentralXYNode2D hx hy WCell i j =
      (WCell (i - 1) (j - 1) - WCell (i - 1) j - WCell i (j - 1) + WCell i j) / (hx * hy) := by
  simp [ddoCentralXYNode2D_def, div_eq_inv_mul]

/-- Nodal centered mixed derivative `[D_{yx}^c W]_{i, j}` ordered with `y` first
(`section_ext.tex` L195). -/
noncomputable def ddoCentralYXNode2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hx hy : ℝ) (WCell : ℤ → ℤ → E) (i j : ℤ) : E :=
  (hy * hx)⁻¹ •
    (WCell (i - 1) (j - 1) - WCell i (j - 1) - WCell (i - 1) j + WCell i j)

theorem ddoCentralYXNode2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hx hy : ℝ) (WCell : ℤ → ℤ → E) (i j : ℤ) :
    ddoCentralYXNode2D hx hy WCell i j =
      (hy * hx)⁻¹ •
        (WCell (i - 1) (j - 1) - WCell i (j - 1) - WCell (i - 1) j + WCell i j) := by rfl

/-- Symmetry of the mixed centered HV operator `[D_{xy}^c W]_{i, j} = [D_{yx}^c W]_{i, j}`
(`section_ext.tex` L195). -/
theorem ddoCentralXYNode2D_eq_ddoCentralYXNode2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hx hy : ℝ) (WCell : ℤ → ℤ → E) (i j : ℤ) :
    ddoCentralXYNode2D hx hy WCell i j = ddoCentralYXNode2D hx hy WCell i j := by
  rw [ddoCentralXYNode2D_def, ddoCentralYXNode2D_def, mul_comm hx hy]; congr 1; abel

/-- Polynomial exactness of `ddoCentralXYNode2D`: on any quadratic 2D polynomial
`w(x, y) = a₀₀ + a₁₀ x + a₀₁ y + a₂₀ x² + a₁₁ x y + a₀₂ y²`, `[D_{xy}^c w⋆]_{i, j} = a₁₁`. -/
theorem ddoCentralXYNode2D_exact_quadratic (a₀₀ a₁₀ a₀₁ a₂₀ a₁₁ a₀₂ : ℝ)
    {hx hy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0) (i j : ℤ) :
    let w : ℝ → ℝ → ℝ := fun x y ↦
      a₀₀ + a₁₀ * x + a₀₁ * y + a₂₀ * x ^ 2 + a₁₁ * (x * y) + a₀₂ * y ^ 2
    ddoCentralXYNode2D hx hy (exactCellAverage2D hx hy w) i j = a₁₁ := by
  intro w
  let px : ℝ → ℝ := fun x ↦ a₀₀ + a₁₀ * x + a₂₀ * x ^ 2 + 0 * x ^ 3
  let py : ℝ → ℝ := fun y ↦ a₀₁ * y + a₀₂ * y ^ 2 + 0 * y ^ 3
  let one1 : ℝ → ℝ := fun t ↦ 1 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3
  let id1 : ℝ → ℝ := fun t ↦ 0 + 1 * t + 0 * t ^ 2 + 0 * t ^ 3
  have hcell : ∀ m n : ℤ, exactCellAverage2D hx hy w m n =
      exactCellAverage hx px m + exactCellAverage hy py n +
        a₁₁ * (exactCellAverage hx id1 m * exactCellAverage hy id1 n) := fun m n ↦ by
    have hfun : w = fun x y ↦ px x * one1 y + (one1 x * py y + a₁₁ * (id1 x * id1 y)) := by
      ext x y; dsimp [w, px, py, one1, id1]; ring
    rw [hfun, exactCellAverage2D_add hx hy (by dsimp [px, one1]; fun_prop)
        (by dsimp [one1, py, id1]; fun_prop),
      exactCellAverage2D_add hx hy (by dsimp [one1, py]; fun_prop) (by dsimp [id1]; fun_prop),
      exactCellAverage2D_const_mul, exactCellAverage2D_mul, exactCellAverage2D_mul,
      exactCellAverage2D_mul, exactCellAverage_cubic 1 0 0 0 hhy n,
      exactCellAverage_cubic 1 0 0 0 hhx m]
    ring
  rw [ddoCentralXYNode2D_real_apply, hcell (i - 1) (j - 1), hcell (i - 1) j,
    hcell i (j - 1), hcell i j, exactCellAverage_cubic 0 1 0 0 hhx (i - 1),
    exactCellAverage_cubic 0 1 0 0 hhx i, exactCellAverage_cubic 0 1 0 0 hhy (j - 1),
    exactCellAverage_cubic 0 1 0 0 hhy j]
  simp only [gridNode_apply]; push_cast; field_simp [hhx, hhy]; ring

/-- 2D semi-discrete cellular specific-entropy residual (`eq:ext_ev_res`):
`Res_{i+1/2, j+1/2} s = ds̄_{i+1/2, j+1/2}/dt +
v̄_{1, i+1/2, j+1/2} (s(W_{i+1,j}) + s(W_{i+1,j+1}) - s(W_{i,j}) - s(W_{i,j+1})) / (2 h_x) +
v̄_{2, i+1/2, j+1/2} (s(W_{i,j+1}) + s(W_{i+1,j+1}) - s(W_{i,j}) - s(W_{i+1,j})) / (2 h_y)`. -/
noncomputable def semiCellEntropyResidual2D (γ hx hy dsCellDt : ℝ)
    (WCell W00 W10 W01 W11 : Fin 4 → ℝ) : ℝ :=
  dsCellDt +
    velocityX2D WCell * ((specificEntropy2D γ W10 + specificEntropy2D γ W11 -
      specificEntropy2D γ W00 - specificEntropy2D γ W01) / (2 * hx)) +
    velocityY2D WCell * ((specificEntropy2D γ W01 + specificEntropy2D γ W11 -
      specificEntropy2D γ W00 - specificEntropy2D γ W10) / (2 * hy))

theorem semiCellEntropyResidual2D_def (γ hx hy dsCellDt : ℝ)
    (WCell W00 W10 W01 W11 : Fin 4 → ℝ) :
    semiCellEntropyResidual2D γ hx hy dsCellDt WCell W00 W10 W01 W11 =
      dsCellDt +
        velocityX2D WCell * ((specificEntropy2D γ W10 + specificEntropy2D γ W11 -
          specificEntropy2D γ W00 - specificEntropy2D γ W01) / (2 * hx)) +
        velocityY2D WCell * ((specificEntropy2D γ W01 + specificEntropy2D γ W11 -
          specificEntropy2D γ W00 - specificEntropy2D γ W10) / (2 * hy)) := by rfl

@[simp] theorem semiCellEntropyResidual2D_apply (γ hx hy dsCellDt : ℝ)
    (WCell W00 W10 W01 W11 : Fin 4 → ℝ) :
    semiCellEntropyResidual2D γ hx hy dsCellDt WCell W00 W10 W01 W11 =
      dsCellDt +
        (WCell 1 / WCell 0) * ((specificEntropy2D γ W10 + specificEntropy2D γ W11 -
          specificEntropy2D γ W00 - specificEntropy2D γ W01) / (2 * hx)) +
        (WCell 2 / WCell 0) * ((specificEntropy2D γ W01 + specificEntropy2D γ W11 -
          specificEntropy2D γ W00 - specificEntropy2D γ W10) / (2 * hy)) := by rfl

/-- Reference mesh length in the direction of the flow velocity (`section_ext.tex` L219):
`h = (h_x |v₁| + h_y |v₂|) / √(v₁² + v₂²)`. -/
noncomputable def directionalMeshLength2D (hx hy v₁ v₂ : ℝ) : ℝ :=
  (hx * |v₁| + hy * |v₂|) / Real.sqrt (v₁ ^ 2 + v₂ ^ 2)

theorem directionalMeshLength2D_def (hx hy v₁ v₂ : ℝ) :
    directionalMeshLength2D hx hy v₁ v₂ =
      (hx * |v₁| + hy * |v₂|) / Real.sqrt (v₁ ^ 2 + v₂ ^ 2) := by rfl

@[simp] theorem directionalMeshLength2D_apply (hx hy v₁ v₂ : ℝ) :
    directionalMeshLength2D hx hy v₁ v₂ =
      (hx * |v₁| + hy * |v₂|) / Real.sqrt (v₁ ^ 2 + v₂ ^ 2) := by rfl

/-- Nonnegativity of the directional mesh length `h ≥ 0` when `h_x ≥ 0` and `h_y ≥ 0`. -/
theorem directionalMeshLength2D_nonneg {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (v₁ v₂ : ℝ) :
    0 ≤ directionalMeshLength2D hx hy v₁ v₂ := by
  rw [directionalMeshLength2D_apply]; positivity

/-- Upper bound `directionalMeshLength2D hx hy v₁ v₂ ≤ √(h_x² + h_y²)` by Cauchy–Schwarz. -/
theorem directionalMeshLength2D_le_hypot (hx hy v₁ v₂ : ℝ) :
    directionalMeshLength2D hx hy v₁ v₂ ≤ Real.sqrt (hx ^ 2 + hy ^ 2) := by
  rw [directionalMeshLength2D_apply]
  by_cases hv : v₁ ^ 2 + v₂ ^ 2 = 0
  · rw [hv, Real.sqrt_zero, div_zero]; positivity
  · have hsqrt_pos : 0 < Real.sqrt (v₁ ^ 2 + v₂ ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hv))
    rw [div_le_iff₀ hsqrt_pos, ← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (hx * |v₂| - hy * |v₁|), sq_abs v₁, sq_abs v₂]

/-- 2D cellular residual-consistent artificial viscosity (`eq:ext_ev_vh`):
`ν_{i+1/2, j+1/2}^n = (h v_max / 4) (M ∘ S ∘ N)(Z_{i+1/2, j+1/2}^n)`. -/
noncomputable def cellArtificialViscosity2D (γ hx hy : ℝ) (WCell : Fin 4 → ℝ)
    (processedZ : ℝ) : ℝ :=
  (directionalMeshLength2D hx hy (velocityX2D WCell) (velocityY2D WCell) *
    eulerMaxCharSpeed2D γ WCell / 4) * processedZ

theorem cellArtificialViscosity2D_def (γ hx hy : ℝ) (WCell : Fin 4 → ℝ) (processedZ : ℝ) :
    cellArtificialViscosity2D γ hx hy WCell processedZ =
      (directionalMeshLength2D hx hy (velocityX2D WCell) (velocityY2D WCell) *
        eulerMaxCharSpeed2D γ WCell / 4) * processedZ := by rfl

@[simp] theorem cellArtificialViscosity2D_apply (γ hx hy : ℝ) (WCell : Fin 4 → ℝ)
    (processedZ : ℝ) :
    cellArtificialViscosity2D γ hx hy WCell processedZ =
      (directionalMeshLength2D hx hy (velocityX2D WCell) (velocityY2D WCell) *
        eulerMaxCharSpeed2D γ WCell / 4) * processedZ := by rfl

/-- Nonnegativity of `cellArtificialViscosity2D` when `h_x ≥ 0`, `h_y ≥ 0`, and
`processedZ ≥ 0`. -/
theorem cellArtificialViscosity2D_nonneg (γ : ℝ) {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (WCell : Fin 4 → ℝ) {processedZ : ℝ} (hZ : 0 ≤ processedZ) :
    0 ≤ cellArtificialViscosity2D γ hx hy WCell processedZ := by
  have hh := directionalMeshLength2D_nonneg hhx hhy (velocityX2D WCell) (velocityY2D WCell)
  rw [cellArtificialViscosity2D_apply, eulerMaxCharSpeed2D_apply]; positivity

/-- Saturation bound `ν_{i+1/2, j+1/2}^n ≤ h v_max / 4` when `processedZ ≤ 1` (`eq:ext_ev_vh`). -/
theorem cellArtificialViscosity2D_le_vonNeumannRichtmyer (γ : ℝ) {hx hy : ℝ}
    (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (WCell : Fin 4 → ℝ) {processedZ : ℝ} (hZ : processedZ ≤ 1) :
    cellArtificialViscosity2D γ hx hy WCell processedZ ≤
      directionalMeshLength2D hx hy (velocityX2D WCell) (velocityY2D WCell) *
        eulerMaxCharSpeed2D γ WCell / 4 := by
  have hh := directionalMeshLength2D_nonneg hhx hhy (velocityX2D WCell) (velocityY2D WCell)
  have hpre : 0 ≤ directionalMeshLength2D hx hy (velocityX2D WCell) (velocityY2D WCell) *
      eulerMaxCharSpeed2D γ WCell / 4 := by rw [eulerMaxCharSpeed2D_apply]; positivity
  simpa [cellArtificialViscosity2D_apply] using mul_le_mul_of_nonneg_left hZ hpre

/-- Complete 2D viscous semi-discrete cell-average residual (`section_ext.tex` L153–176)
combining inviscid edge fluxes with centered diffusive fluxes evaluated at edge-averaged
viscosities and nodal states. -/
noncomputable def hvViscousCellRhs2D (hx hy : ℝ)
    (fluxXEdge fluxYEdge : ℤ → ℤ → Fin 4 → ℝ) (ν : ℤ → ℤ → ℝ)
    (WNode WCell : ℤ → ℤ → Fin 4 → ℝ) (i j : ℤ) : Fin 4 → ℝ :=
  let diffFluxX : ℤ → ℤ → Fin 4 → ℝ := fun a b ↦ ((ν a b + ν a (b + 1)) / 2) •
    (eulerScalingMatrixA1 ((1 / 2 : ℝ) • (WNode a b + WNode a (b + 1))) *ᵥ
      ddoCentralXEdge2D hx WCell a b +
    eulerScalingMatrixA2 ((1 / 2 : ℝ) • (WNode a b + WNode a (b + 1))) *ᵥ
      ddoCentralYEdge2D hy WNode a b)
  let diffFluxY : ℤ → ℤ → Fin 4 → ℝ := fun a b ↦ ((ν a b + ν (a + 1) b) / 2) •
    (eulerScalingMatrixB1 ((1 / 2 : ℝ) • (WNode a b + WNode (a + 1) b)) *ᵥ
      ddoCentralXHorizEdge2D hx WNode a b +
    eulerScalingMatrixB2 ((1 / 2 : ℝ) • (WNode a b + WNode (a + 1) b)) *ᵥ
      ddoCentralYHorizEdge2D hy WCell a b)
  hvSemiCellRhs2D hx hy fluxXEdge fluxYEdge i j - hvSemiCellRhs2D hx hy diffFluxX diffFluxY i j

theorem hvViscousCellRhs2D_def (hx hy : ℝ)
    (fluxXEdge fluxYEdge : ℤ → ℤ → Fin 4 → ℝ) (ν : ℤ → ℤ → ℝ)
    (WNode WCell : ℤ → ℤ → Fin 4 → ℝ) (i j : ℤ) :
    hvViscousCellRhs2D hx hy fluxXEdge fluxYEdge ν WNode WCell i j =
      let diffFluxX : ℤ → ℤ → Fin 4 → ℝ := fun a b ↦ ((ν a b + ν a (b + 1)) / 2) •
        (eulerScalingMatrixA1 ((1 / 2 : ℝ) • (WNode a b + WNode a (b + 1))) *ᵥ
          ddoCentralXEdge2D hx WCell a b +
        eulerScalingMatrixA2 ((1 / 2 : ℝ) • (WNode a b + WNode a (b + 1))) *ᵥ
          ddoCentralYEdge2D hy WNode a b)
      let diffFluxY : ℤ → ℤ → Fin 4 → ℝ := fun a b ↦ ((ν a b + ν (a + 1) b) / 2) •
        (eulerScalingMatrixB1 ((1 / 2 : ℝ) • (WNode a b + WNode (a + 1) b)) *ᵥ
          ddoCentralXHorizEdge2D hx WNode a b +
        eulerScalingMatrixB2 ((1 / 2 : ℝ) • (WNode a b + WNode (a + 1) b)) *ᵥ
          ddoCentralYHorizEdge2D hy WCell a b)
      hvSemiCellRhs2D hx hy fluxXEdge fluxYEdge i j -
        hvSemiCellRhs2D hx hy diffFluxX diffFluxY i j := by rfl

/-- Discrete conservation of 2D cell averages with entropy viscosity on an `N_x × N_y` periodic
Cartesian grid (`section_ext.tex` L153–176):
`∑_{i=0}^{N_x-1} ∑_{j=0}^{N_y-1} (h_x h_y) • R_{visc, cell, i, j} = 0`. -/
theorem sum_hvViscousCellRhs2D_periodic_eq_zero {Nx Ny : ℕ} {hx hy : ℝ}
    (hhx : hx ≠ 0) (hhy : hy ≠ 0) (fluxXEdge fluxYEdge : ℤ → ℤ → Fin 4 → ℝ)
    (ν : ℤ → ℤ → ℝ) (WNode WCell : ℤ → ℤ → Fin 4 → ℝ)
    (hperFX : ∀ j : ℤ, Function.Periodic (fun i ↦ fluxXEdge i j) (Nx : ℤ))
    (hperFY : ∀ i : ℤ, Function.Periodic (fun j ↦ fluxYEdge i j) (Ny : ℤ))
    (hperνX : ∀ j : ℤ, Function.Periodic (fun i ↦ ν i j) (Nx : ℤ))
    (hperνY : ∀ i : ℤ, Function.Periodic (fun j ↦ ν i j) (Ny : ℤ))
    (hperWX : ∀ j : ℤ, Function.Periodic (fun i ↦ WNode i j) (Nx : ℤ))
    (hperWY : ∀ i : ℤ, Function.Periodic (fun j ↦ WNode i j) (Ny : ℤ))
    (hperCX : ∀ j : ℤ, Function.Periodic (fun i ↦ WCell i j) (Nx : ℤ))
    (hperCY : ∀ i : ℤ, Function.Periodic (fun j ↦ WCell i j) (Ny : ℤ)) :
    ∑ i ∈ Finset.range Nx, ∑ j ∈ Finset.range Ny,
      (hx * hy) • hvViscousCellRhs2D hx hy fluxXEdge fluxYEdge ν WNode WCell i j = 0 := by
  let diffFluxX : ℤ → ℤ → Fin 4 → ℝ := fun a b ↦ ((ν a b + ν a (b + 1)) / 2) •
    (eulerScalingMatrixA1 ((1 / 2 : ℝ) • (WNode a b + WNode a (b + 1))) *ᵥ
      ddoCentralXEdge2D hx WCell a b +
    eulerScalingMatrixA2 ((1 / 2 : ℝ) • (WNode a b + WNode a (b + 1))) *ᵥ
      ddoCentralYEdge2D hy WNode a b)
  let diffFluxY : ℤ → ℤ → Fin 4 → ℝ := fun a b ↦ ((ν a b + ν (a + 1) b) / 2) •
    (eulerScalingMatrixB1 ((1 / 2 : ℝ) • (WNode a b + WNode (a + 1) b)) *ᵥ
      ddoCentralXHorizEdge2D hx WNode a b +
    eulerScalingMatrixB2 ((1 / 2 : ℝ) • (WNode a b + WNode (a + 1) b)) *ᵥ
      ddoCentralYHorizEdge2D hy WCell a b)
  have hperDX : ∀ j : ℤ, Function.Periodic (fun i ↦ diffFluxX i j) (Nx : ℤ) := fun j i ↦ by
    have hshift : i + (Nx : ℤ) - 1 = i - 1 + (Nx : ℤ) := by ring
    dsimp only [diffFluxX]
    simp only [ddoCentralXEdge2D_def, ddoCentralYEdge2D_def, hperνX j i, hperνX (j + 1) i,
      hperWX j i, hperWX (j + 1) i, hperCX j i, hshift, hperCX j (i - 1)]
  have hperDY : ∀ i : ℤ, Function.Periodic (fun j ↦ diffFluxY i j) (Ny : ℤ) := fun i j ↦ by
    have hshift : j + (Ny : ℤ) - 1 = j - 1 + (Ny : ℤ) := by ring
    dsimp only [diffFluxY]
    simp only [ddoCentralXHorizEdge2D_def, ddoCentralYHorizEdge2D_def, hperνY i j,
      hperνY (i + 1) j, hperWY i j, hperWY (i + 1) j, hperCY i j, hshift, hperCY i (j - 1)]
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hcoord : ∀ a b : ℤ,
      (hx * hy) * hvViscousCellRhs2D hx hy fluxXEdge fluxYEdge ν WNode WCell a b k =
        (hx * hy) * hvSemiCellRhs2D hx hy
          (fun p q ↦ fluxXEdge p q k) (fun p q ↦ fluxYEdge p q k) a b -
        (hx * hy) * hvSemiCellRhs2D hx hy
          (fun p q ↦ diffFluxX p q k) (fun p q ↦ diffFluxY p q k) a b := fun a b ↦ by
    change (hx * hy) *
        (hvSemiCellRhs2D hx hy fluxXEdge fluxYEdge a b k -
          hvSemiCellRhs2D hx hy diffFluxX diffFluxY a b k) = _
    simp only [hvSemiCellRhs2D_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hcoord, Finset.sum_sub_distrib]
  rw [sum_hvSemiCellRhs2D_periodic_eq_zero hhx hhy (fun p q ↦ fluxXEdge p q k)
      (fun p q ↦ fluxYEdge p q k) (fun j i ↦ by simpa using congrFun (hperFX j i) k)
      (fun i j ↦ by simpa using congrFun (hperFY i j) k),
    sum_hvSemiCellRhs2D_periodic_eq_zero hhx hhy (fun p q ↦ diffFluxX p q k)
      (fun p q ↦ diffFluxY p q k) (fun j i ↦ by simpa using congrFun (hperDX j i) k)
      (fun i j ↦ by simpa using congrFun (hperDY i j) k), sub_zero]

/-- Complete 2D viscous semi-discrete nodal residual (`section_ext.tex` L185–190), combining
`hvSemiNodeRhs2D` with the centered second-order artificial-viscosity terms using frozen
viscosity `ν_{i,j}` and third-order tensor contractions `tensorVecContract1D (m := 4)`. -/
noncomputable def hvViscousNodeRhs2D (hx hy : ℝ)
    (R Rinv : ℤ → ℤ → Matrix (Fin 4) (Fin 4) ℝ) (lam : ℤ → ℤ → Fin 4 → ℝ)
    (Q Qinv : ℤ → ℤ → Matrix (Fin 4) (Fin 4) ℝ) (ups : ℤ → ℤ → Fin 4 → ℝ)
    (ν : ℤ → ℤ → ℝ) (WNode WEdgeX WEdgeY WCell : ℤ → ℤ → Fin 4 → ℝ) (i j : ℤ) : Fin 4 → ℝ :=
  let W := WNode i j
  let dxc := ddoCentralXNode2D hx WEdgeX i j
  let dyc := ddoCentralYNode2D hy WEdgeY i j
  hvSemiNodeRhs2D hx hy R Rinv lam Q Qinv ups WNode WEdgeX WEdgeY i j - ν i j •
    ((eulerScalingMatrixA1 W *ᵥ ddoCentralXXNode2D hx WNode WEdgeX i j +
      tensorVecContract1D (m := 4) (eulerScalingTensorA1 W) dxc *ᵥ dxc) +
    (eulerScalingMatrixA2 W *ᵥ ddoCentralYXNode2D hx hy WCell i j +
      tensorVecContract1D (m := 4) (eulerScalingTensorA2 W) dxc *ᵥ dyc) +
    (eulerScalingMatrixB1 W *ᵥ ddoCentralXYNode2D hx hy WCell i j +
      tensorVecContract1D (m := 4) (eulerScalingTensorB1 W) dyc *ᵥ dxc) +
    (eulerScalingMatrixB2 W *ᵥ ddoCentralYYNode2D hy WNode WEdgeY i j +
      tensorVecContract1D (m := 4) (eulerScalingTensorB2 W) dyc *ᵥ dyc))

theorem hvViscousNodeRhs2D_def (hx hy : ℝ)
    (R Rinv : ℤ → ℤ → Matrix (Fin 4) (Fin 4) ℝ) (lam : ℤ → ℤ → Fin 4 → ℝ)
    (Q Qinv : ℤ → ℤ → Matrix (Fin 4) (Fin 4) ℝ) (ups : ℤ → ℤ → Fin 4 → ℝ)
    (ν : ℤ → ℤ → ℝ) (WNode WEdgeX WEdgeY WCell : ℤ → ℤ → Fin 4 → ℝ) (i j : ℤ) :
    hvViscousNodeRhs2D hx hy R Rinv lam Q Qinv ups ν WNode WEdgeX WEdgeY WCell i j =
      let W := WNode i j
      let dxc := ddoCentralXNode2D hx WEdgeX i j
      let dyc := ddoCentralYNode2D hy WEdgeY i j
      hvSemiNodeRhs2D hx hy R Rinv lam Q Qinv ups WNode WEdgeX WEdgeY i j - ν i j •
        ((eulerScalingMatrixA1 W *ᵥ ddoCentralXXNode2D hx WNode WEdgeX i j +
          tensorVecContract1D (m := 4) (eulerScalingTensorA1 W) dxc *ᵥ dxc) +
        (eulerScalingMatrixA2 W *ᵥ ddoCentralYXNode2D hx hy WCell i j +
          tensorVecContract1D (m := 4) (eulerScalingTensorA2 W) dxc *ᵥ dyc) +
        (eulerScalingMatrixB1 W *ᵥ ddoCentralXYNode2D hx hy WCell i j +
          tensorVecContract1D (m := 4) (eulerScalingTensorB1 W) dyc *ᵥ dxc) +
        (eulerScalingMatrixB2 W *ᵥ ddoCentralYYNode2D hy WNode WEdgeY i j +
          tensorVecContract1D (m := 4) (eulerScalingTensorB2 W) dyc *ᵥ dyc)) := by rfl

/-- Source discrepancy witness for `eq:ext_ev_eqn` (`section_ext.tex` L119): for the
`x`-independent smooth 2D Euler field `W(s, t) = eulerState2D ρ₀ 0 0 (t ^ 2 / 2)` with uniform
artificial viscosity `ν₀ ≠ 0` (`ρ₀ ≠ 0`), `∂_x W = 0` and `∂_y W = ![0, 0, 0, ρ₀ * t]`; the
literal outer `x`-derivative `(\nu_h (B₁ W_x + B₂ W_y))_x` printed at `section_ext.tex:119`
vanishes identically, whereas the repaired outer `y`-derivative `(\nu_h (B₁ W_x + B₂ W_y))_y`
matching `section_ext.tex` L165–175 and L188–189 equals `![0, 0, 0, ν₀ * ρ₀] ≠ 0`. -/
theorem eq_ext_ev_eqn_x_vs_y_discrepancy {ρ₀ ν₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) (hν₀ : ν₀ ≠ 0)
    (x y : ℝ) :
    let W : ℝ → ℝ → Fin 4 → ℝ := fun _ t ↦ eulerState2D ρ₀ 0 0 (t ^ 2 / 2)
    HasDerivAt (fun s ↦ W s y) 0 x ∧
    (∀ t : ℝ, HasDerivAt (fun τ ↦ W x τ) ![0, 0, 0, ρ₀ * t] t) ∧
    deriv (fun s ↦ ν₀ • (eulerScalingMatrixB1 (W s y) *ᵥ 0 +
      eulerScalingMatrixB2 (W s y) *ᵥ ![0, 0, 0, ρ₀ * y])) x = 0 ∧
    deriv (fun t ↦ ν₀ • (eulerScalingMatrixB1 (W x t) *ᵥ 0 +
      eulerScalingMatrixB2 (W x t) *ᵥ ![0, 0, 0, ρ₀ * t])) y = ![0, 0, 0, ν₀ * ρ₀] ∧
    deriv (fun t ↦ ν₀ • (eulerScalingMatrixB1 (W x t) *ᵥ 0 +
      eulerScalingMatrixB2 (W x t) *ᵥ ![0, 0, 0, ρ₀ * t])) y ≠ 0 := by
  intro W
  have hWy : ∀ t : ℝ, HasDerivAt (fun τ ↦ W x τ) ![0, 0, 0, ρ₀ * t] t := fun t ↦ by
    have hfun : (fun τ ↦ W x τ) =
        fun τ ↦ (![ρ₀, 0, 0, 0] : Fin 4 → ℝ) + (ρ₀ * (τ ^ 2 / 2)) • ![0, 0, 0, 1] := by
      ext τ k; fin_cases k <;> simp [W, eulerState2D]
    rw [hfun]
    exact (((((hasDerivAt_pow 2 t).div_const 2).const_mul ρ₀).smul_const
      (![0, 0, 0, 1] : Fin 4 → ℝ)).const_add (![ρ₀, 0, 0, 0] : Fin 4 → ℝ)).congr_deriv
      (by ext k; fin_cases k <;> simp)
  have hflux : ∀ s t : ℝ, ν₀ • (eulerScalingMatrixB1 (W s t) *ᵥ 0 +
      eulerScalingMatrixB2 (W s t) *ᵥ ![0, 0, 0, ρ₀ * t]) = ![0, 0, 0, ν₀ * (ρ₀ * t)] := by
    intro s t; ext i; fin_cases i <;>
      simp [W, eulerScalingMatrixB2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hderivY : deriv (fun t ↦ ν₀ • (eulerScalingMatrixB1 (W x t) *ᵥ 0 +
      eulerScalingMatrixB2 (W x t) *ᵥ ![0, 0, 0, ρ₀ * t])) y = ![0, 0, 0, ν₀ * ρ₀] := by
    rw [show (fun t ↦ ν₀ • (eulerScalingMatrixB1 (W x t) *ᵥ 0 +
        eulerScalingMatrixB2 (W x t) *ᵥ ![0, 0, 0, ρ₀ * t])) =
        fun t ↦ (ν₀ * (ρ₀ * t)) • (![0, 0, 0, 1] : Fin 4 → ℝ) from funext fun t ↦ by
      rw [hflux x t]; ext k; fin_cases k <;> simp]
    have hd : HasDerivAt (fun t : ℝ ↦ (ν₀ * (ρ₀ * t)) • (![0, 0, 0, 1] : Fin 4 → ℝ))
        ![0, 0, 0, ν₀ * ρ₀] y :=
      ((((hasDerivAt_id y).const_mul ρ₀).const_mul ν₀).smul_const
        (![0, 0, 0, 1] : Fin 4 → ℝ)).congr_deriv (by ext k; fin_cases k <;> simp)
    exact hd.deriv
  refine ⟨hasDerivAt_const x (W x y), hWy, ?_, hderivY, ?_⟩
  · rw [show (fun s ↦ ν₀ • (eulerScalingMatrixB1 (W s y) *ᵥ 0 +
        eulerScalingMatrixB2 (W s y) *ᵥ ![0, 0, 0, ρ₀ * y])) =
        fun _ ↦ ![0, 0, 0, ν₀ * (ρ₀ * y)] from funext fun s ↦ hflux s y, deriv_const]
  · rw [hderivY]
    intro hzero
    have h3 := congrFun hzero 3
    simp only [Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply] at h3
    exact mul_ne_zero hν₀ hρ₀ h3

end EntropyViscosity2D

end Papers.arxiv_2308_10357
