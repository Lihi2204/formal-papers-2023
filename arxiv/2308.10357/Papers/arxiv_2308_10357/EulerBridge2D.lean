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
public import Papers.arxiv_2308_10357.EulerBridge1D
public import Papers.arxiv_2308_10357.Extensions2D
public import PaperLib.Analysis.CompressibleEuler.Entropy
public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import PaperLib.Analysis.CompressibleEuler.GQL

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Compressible Euler Characteristic Decomposition and Canonical Bridges (`arXiv:2308.10357v1`)

2D Euler fluxes, primitive-to-conservative map, canonical `CompressibleEuler` (`Entropy`,
`EntropyPair`, `GQL`) bridges, closed-form `x`/`y` Jacobians, eigendecompositions, Fréchet
derivatives, and 2D Euler HV specializations from Section 5 of Xianyi Zeng (`arXiv:2308.10357v1`),
proved under standard Lean axioms (`section_ext.tex`, `eq:2d_euler`–`eq:2d_semi_node`,
`eq:ext_ev_eqn`).

## Main declarations

* `eulerFlux{X,Y}2D`, `eulerFlux2D_eq_eulerFlux`, `eulerStateFromPrim2D`,
  `eulerState2D_eq_consToFin`, `finToCons_eulerState2D`, `velocity{X,Y}2D_eq_velocityOfCons`,
  `pressure2D_eq_eulerPressureOfCons`.
* `eulerJacobian{X,Y}2D`, `eulerRightEigenvectors{X,Y}2D`, `eulerLeftEigenvectors{X,Y}2D`,
  `eulerEigenvalues{X,Y}2D`, `hasFDerivAt_eulerFlux{X,Y}2D_char_decomp`, and `GQL` bridges.
* `hvEulerSemiNodeRhs2D`, `hvEulerViscousNodeRhs2D`, `hvEulerViscousCellRhs2D`,
  `hvEulerSemiNodeRhs2D_eq_GQL{,_inv}`, `hvEulerViscousNodeRhs2D_eq_GQL`, and witness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10357

open CompressibleEuler PaperLib.CompressibleEuler
open scoped Matrix

/-! ### 1. 2D Euler Flux Vectors and Primitive-to-Conservative Map -/

section Euler2DHelpers

/-- First component `F₁(W)` of the 2D compressible Euler flux vector. -/
noncomputable def eulerFluxX2D (γ : ℝ) (W : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![W 1, W 1 ^ 2 / W 0 + pressure2D γ W, W 1 * W 2 / W 0, (W 3 + pressure2D γ W) * (W 1 / W 0)]
theorem eulerFluxX2D_def (γ : ℝ) (W : Fin 4 → ℝ) : eulerFluxX2D γ W =
    ![W 1, W 1 ^ 2 / W 0 + pressure2D γ W, W 1 * W 2 / W 0,
      (W 3 + pressure2D γ W) * (W 1 / W 0)] := by rfl
@[simp] theorem eulerFluxX2D_zero (γ : ℝ) (W : Fin 4 → ℝ) : eulerFluxX2D γ W 0 = W 1 := by rfl
@[simp] theorem eulerFluxX2D_one (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxX2D γ W 1 = W 1 ^ 2 / W 0 + pressure2D γ W := by rfl
@[simp] theorem eulerFluxX2D_two (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxX2D γ W 2 = W 1 * W 2 / W 0 := by rfl
@[simp] theorem eulerFluxX2D_three (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxX2D γ W 3 = (W 3 + pressure2D γ W) * (W 1 / W 0) := by rfl

/-- Second component `F₂(W)` of the 2D compressible Euler flux vector. -/
noncomputable def eulerFluxY2D (γ : ℝ) (W : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![W 2, W 1 * W 2 / W 0, W 2 ^ 2 / W 0 + pressure2D γ W, (W 3 + pressure2D γ W) * (W 2 / W 0)]
theorem eulerFluxY2D_def (γ : ℝ) (W : Fin 4 → ℝ) : eulerFluxY2D γ W =
    ![W 2, W 1 * W 2 / W 0, W 2 ^ 2 / W 0 + pressure2D γ W,
      (W 3 + pressure2D γ W) * (W 2 / W 0)] := by rfl
@[simp] theorem eulerFluxY2D_zero (γ : ℝ) (W : Fin 4 → ℝ) : eulerFluxY2D γ W 0 = W 2 := by rfl
@[simp] theorem eulerFluxY2D_one (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxY2D γ W 1 = W 1 * W 2 / W 0 := by rfl
@[simp] theorem eulerFluxY2D_two (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxY2D γ W 2 = W 2 ^ 2 / W 0 + pressure2D γ W := by rfl
@[simp] theorem eulerFluxY2D_three (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxY2D γ W 3 = (W 3 + pressure2D γ W) * (W 2 / W 0) := by rfl

/-- Conservative 2D state constructed from polytropic primitive variables `(ρ, v₁, v₂, p)`. -/
noncomputable def eulerStateFromPrim2D (γ ρ v₁ v₂ p : ℝ) : Fin 4 → ℝ :=
  eulerState2D ρ v₁ v₂ (p / ((γ - 1) * ρ) + (v₁ ^ 2 + v₂ ^ 2) / 2)
theorem eulerStateFromPrim2D_def (γ ρ v₁ v₂ p : ℝ) : eulerStateFromPrim2D γ ρ v₁ v₂ p =
    eulerState2D ρ v₁ v₂ (p / ((γ - 1) * ρ) + (v₁ ^ 2 + v₂ ^ 2) / 2) := by rfl
theorem density2D_eulerStateFromPrim2D (γ ρ v₁ v₂ p : ℝ) :
    density2D (eulerStateFromPrim2D γ ρ v₁ v₂ p) = ρ := by simp [eulerStateFromPrim2D_def]
theorem velocityX2D_eulerStateFromPrim2D (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v₁ v₂ p : ℝ) :
    velocityX2D (eulerStateFromPrim2D γ ρ v₁ v₂ p) = v₁ := by
  simp [eulerStateFromPrim2D_def, mul_div_cancel_left₀ _ hρ]
theorem velocityY2D_eulerStateFromPrim2D (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v₁ v₂ p : ℝ) :
    velocityY2D (eulerStateFromPrim2D γ ρ v₁ v₂ p) = v₂ := by
  simp [eulerStateFromPrim2D_def, mul_div_cancel_left₀ _ hρ]

/-- Extracted pressure of `eulerStateFromPrim2D γ ρ v₁ v₂ p` recovers `p` (`γ ≠ 1`, `ρ ≠ 0`). -/
theorem pressure2D_eulerStateFromPrim2D {γ ρ : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) (v₁ v₂ p : ℝ) :
    pressure2D γ (eulerStateFromPrim2D γ ρ v₁ v₂ p) = p := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  simp only [eulerStateFromPrim2D_def, pressure2D_apply, eulerState2D_zero, eulerState2D_one,
    eulerState2D_two, eulerState2D_three]
  field_simp [hγ1, hρ]; ring

private lemma pressure2D_eulerState2D_apply (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v₁ v₂ E : ℝ) :
    pressure2D γ (eulerState2D ρ v₁ v₂ E) = (γ - 1) * ρ * (E - (v₁ ^ 2 + v₂ ^ 2) / 2) := by
  rw [pressure2D_apply, eulerState2D_zero, eulerState2D_one, eulerState2D_two, eulerState2D_three]
  field_simp [hρ]

private lemma eulerState2D_self {W : Fin 4 → ℝ} (hρ : W 0 ≠ 0) :
    eulerState2D (W 0) (velocityX2D W) (velocityY2D W) (totalEnergy2D W) = W := by
  ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hρ]

end Euler2DHelpers

/-! ### 2. Canonical `CompressibleEuler` Bridges in 2D -/

section CanonicalBridges2D

private lemma consToFin4_eq (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    consToFin U = ![U.1, U.2.1 0, U.2.1 1, U.2.2] := by
  ext i; fin_cases i
  · exact consToFin_zero_idx U
  · exact consToFin_momentum_idx U 0
  · exact consToFin_momentum_idx U 1
  · exact consToFin_last_idx U

/-- Agreement of `eulerState2D` with the general `eulerState` construction in 2D. -/
theorem eulerState2D_eq_eulerState (ρ v₁ v₂ E : ℝ) :
    eulerState2D ρ v₁ v₂ E = eulerState ρ ![v₁, v₂] E := by
  ext k; fin_cases k
  · simp
  · simpa using (eulerState_momentum ρ ![v₁, v₂] E 0).symm
  · simpa using (eulerState_momentum ρ ![v₁, v₂] E 1).symm
  · simpa using (eulerState_energy ρ ![v₁, v₂] E).symm

/-- Bridge between `eulerState2D ρ v₁ v₂ E` and `consToFin`. -/
theorem eulerState2D_eq_consToFin (ρ v₁ v₂ E : ℝ) :
    eulerState2D ρ v₁ v₂ E = consToFin (ρ, WithLp.toLp 2 ![ρ * v₁, ρ * v₂], ρ * E) := by
  rw [consToFin4_eq]; ext k; fin_cases k <;> simp

/-- Bridge between `eulerState ρ ![v₁, v₂] E` and `consToFin`. -/
theorem eulerState_two_eq_consToFin (ρ v₁ v₂ E : ℝ) :
    eulerState ρ ![v₁, v₂] E = consToFin (ρ, WithLp.toLp 2 ![ρ * v₁, ρ * v₂], ρ * E) := by
  rw [← eulerState2D_eq_eulerState, eulerState2D_eq_consToFin]

/-- Inverse bridge applying `CompressibleEuler.finToCons` to `eulerState2D ρ v₁ v₂ E`. -/
theorem finToCons_eulerState2D (ρ v₁ v₂ E : ℝ) :
    finToCons (eulerState2D ρ v₁ v₂ E) = (ρ, WithLp.toLp 2 ![ρ * v₁, ρ * v₂], ρ * E) := by
  rw [eulerState2D_eq_consToFin, finToCons_consToFin]

theorem velocityX2D_eq_velocityOfCons (W : Fin 4 → ℝ) :
    velocityX2D W = velocityOfCons (finToCons W) 0 := by
  rw [velocityX2D_apply, velocityOfCons_apply, finToCons_fst, finToCons_momentum_apply]; rfl
theorem velocityY2D_eq_velocityOfCons (W : Fin 4 → ℝ) :
    velocityY2D W = velocityOfCons (finToCons W) 1 := by
  rw [velocityY2D_apply, velocityOfCons_apply, finToCons_fst, finToCons_momentum_apply]; rfl

/-- Bridge between 2D pressure `pressure2D γ W` and `CompressibleEuler.eulerPressureOfCons`. -/
theorem pressure2D_eq_eulerPressureOfCons (γ : ℝ) (W : Fin 4 → ℝ) :
    pressure2D γ W = eulerPressureOfCons γ (finToCons W) := by
  have hnorm : ‖(finToCons W).2.1‖ ^ 2 = W 1 ^ 2 + W 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  rw [pressure2D_apply, eulerPressureOfCons_def, hnorm, finToCons_fst, finToCons_energy]; rfl

/-- Bridge between 2D `x`-flux `eulerFluxX2D γ W` and `CompressibleEuler.eulerFlux γ 0`. -/
theorem eulerFluxX2D_eq_eulerFlux (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxX2D γ W = consToFin (CompressibleEuler.eulerFlux γ 0 (finToCons W)) := by
  have hp := pressure2D_eq_eulerPressureOfCons γ W
  rw [consToFin4_eq]; ext k; fin_cases k <;> simp [CompressibleEuler.eulerFlux_fst,
    CompressibleEuler.eulerFlux_momentum, CompressibleEuler.eulerFlux_energy, ← hp,
    div_eq_mul_inv] <;> ring

/-- Bridge between 2D `y`-flux `eulerFluxY2D γ W` and `CompressibleEuler.eulerFlux γ 1`. -/
theorem eulerFluxY2D_eq_eulerFlux (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxY2D γ W = consToFin (CompressibleEuler.eulerFlux γ 1 (finToCons W)) := by
  have hp := pressure2D_eq_eulerPressureOfCons γ W
  rw [consToFin4_eq]; ext k; fin_cases k <;> simp [CompressibleEuler.eulerFlux_fst,
    CompressibleEuler.eulerFlux_momentum, CompressibleEuler.eulerFlux_energy, ← hp,
    div_eq_mul_inv] <;> ring

/-- Agreement of `eulerFluxX2D` and `eulerFluxY2D` with columns `0` and `1` of `eulerFlux`. -/
theorem eulerFlux2D_eq_eulerFlux (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v₁ v₂ E : ℝ) :
    let W := eulerState2D ρ v₁ v₂ E; let p := pressure2D γ W
    (∀ i : Fin 4, eulerFluxX2D γ W i = eulerFlux ρ ![v₁, v₂] E p i 0) ∧
      (∀ i : Fin 4, eulerFluxY2D γ W i = eulerFlux ρ ![v₁, v₂] E p i 1) := by
  intro W p
  have hp : p = eulerPressure γ ρ ![v₁, v₂] E := by
    rw [show p = pressure2D γ W from rfl, pressure2D_eulerState2D_apply γ hρ]
    simp [eulerPressure_apply, Fin.sum_univ_two]
  have hsm : ρ • WithLp.toLp 2 ![v₁, v₂] = WithLp.toLp 2 ![ρ * v₁, ρ * v₂] := by
    ext k; fin_cases k <;> simp
  have h0 := congrFun (eulerFlux_eq_eulerFlux_consToFin (d := 2) γ hρ ![v₁, v₂] E 0)
  have h1 := congrFun (eulerFlux_eq_eulerFlux_consToFin (d := 2) γ hρ ![v₁, v₂] E 1)
  exact ⟨fun i ↦ by rw [eulerFluxX2D_eq_eulerFlux, finToCons_eulerState2D, ← hsm, ← h0 i, hp],
    fun i ↦ by rw [eulerFluxY2D_eq_eulerFlux, finToCons_eulerState2D, ← hsm, ← h1 i, hp]⟩

/-- Equivalence between `finToCons W ∈ eulerAdmissibleSet 2` and positive 2D density/pressure. -/
theorem finToCons_mem_eulerAdmissibleSet_2D_iff {γ : ℝ} (hγ : 1 < γ) (W : Fin 4 → ℝ) :
    finToCons W ∈ eulerAdmissibleSet 2 ↔ 0 < density2D W ∧ 0 < pressure2D γ W := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hnorm : ‖(finToCons W).2.1‖ ^ 2 = W 1 ^ 2 + W 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  rw [mem_eulerAdmissibleSet_iff, hnorm, finToCons_fst, finToCons_energy, density2D_apply,
    pressure2D_apply]
  exact ⟨fun ⟨hρ, hI⟩ ↦ ⟨hρ, mul_pos hγ1 hI⟩,
    fun ⟨hρ, hp⟩ ↦ ⟨hρ, (mul_pos_iff_of_pos_left hγ1).mp hp⟩⟩

end CanonicalBridges2D

/-! ### 3. Closed-Form 2D Flux Jacobians, Eigendecompositions, `GQL`, and Fréchet Derivatives -/

section EulerJacobian2D

/-- Closed-form `x`-flux Jacobian `∂F₁/∂W` of 2D polytropic Euler (`section_ext.tex` L91). -/
noncomputable def eulerJacobianX2D (γ v₁ v₂ H : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let K := (v₁ ^ 2 + v₂ ^ 2) / 2
  ![![0, 1, 0, 0], ![(γ - 1) * K - v₁ ^ 2, (3 - γ) * v₁, -(γ - 1) * v₂, γ - 1],
    ![-v₁ * v₂, v₂, v₁, 0],
    ![v₁ * ((γ - 1) * K - H), H - (γ - 1) * v₁ ^ 2, -(γ - 1) * v₁ * v₂, γ * v₁]]
theorem eulerJacobianX2D_def (γ v₁ v₂ H : ℝ) : eulerJacobianX2D γ v₁ v₂ H =
    let K := (v₁ ^ 2 + v₂ ^ 2) / 2
    ![![0, 1, 0, 0], ![(γ - 1) * K - v₁ ^ 2, (3 - γ) * v₁, -(γ - 1) * v₂, γ - 1],
      ![-v₁ * v₂, v₂, v₁, 0],
      ![v₁ * ((γ - 1) * K - H), H - (γ - 1) * v₁ ^ 2, -(γ - 1) * v₁ * v₂, γ * v₁]] := by rfl

/-- Closed-form `y`-flux Jacobian `∂F₂/∂W` of 2D polytropic Euler (`section_ext.tex` L91). -/
noncomputable def eulerJacobianY2D (γ v₁ v₂ H : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let K := (v₁ ^ 2 + v₂ ^ 2) / 2
  ![![0, 0, 1, 0], ![-v₁ * v₂, v₂, v₁, 0],
    ![(γ - 1) * K - v₂ ^ 2, -(γ - 1) * v₁, (3 - γ) * v₂, γ - 1],
    ![v₂ * ((γ - 1) * K - H), -(γ - 1) * v₁ * v₂, H - (γ - 1) * v₂ ^ 2, γ * v₂]]
theorem eulerJacobianY2D_def (γ v₁ v₂ H : ℝ) : eulerJacobianY2D γ v₁ v₂ H =
    let K := (v₁ ^ 2 + v₂ ^ 2) / 2
    ![![0, 0, 1, 0], ![-v₁ * v₂, v₂, v₁, 0],
      ![(γ - 1) * K - v₂ ^ 2, -(γ - 1) * v₁, (3 - γ) * v₂, γ - 1],
      ![v₂ * ((γ - 1) * K - H), -(γ - 1) * v₁ * v₂, H - (γ - 1) * v₂ ^ 2, γ * v₂]] := by rfl

/-- Right-eigenvector matrix `R` of `∂F₁/∂W` (`GQL` ordering: `v₁ - c, v₁, v₁, v₁ + c`). -/
noncomputable def eulerRightEigenvectorsX2D (v₁ v₂ c H : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let K := (v₁ ^ 2 + v₂ ^ 2) / 2
  ![![1, 1, 0, 1], ![v₁ - c, v₁, 0, v₁ + c], ![v₂, v₂, 1, v₂], ![H - v₁ * c, K, v₂, H + v₁ * c]]
theorem eulerRightEigenvectorsX2D_def (v₁ v₂ c H : ℝ) : eulerRightEigenvectorsX2D v₁ v₂ c H =
    let K := (v₁ ^ 2 + v₂ ^ 2) / 2
    ![![1, 1, 0, 1], ![v₁ - c, v₁, 0, v₁ + c],
      ![v₂, v₂, 1, v₂], ![H - v₁ * c, K, v₂, H + v₁ * c]] := by rfl

/-- Left-eigenvector matrix `R⁻¹` of the 2D `x`-flux Jacobian. -/
noncomputable def eulerLeftEigenvectorsX2D (γ v₁ v₂ c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let b₂ := (γ - 1) / c ^ 2; let b₁ := b₂ * ((v₁ ^ 2 + v₂ ^ 2) / 2)
  ![![(b₁ + v₁ / c) / 2, -(b₂ * v₁ + 1 / c) / 2, -(b₂ * v₂) / 2, b₂ / 2],
    ![1 - b₁, b₂ * v₁, b₂ * v₂, -b₂], ![-v₂, 0, 1, 0],
    ![(b₁ - v₁ / c) / 2, -(b₂ * v₁ - 1 / c) / 2, -(b₂ * v₂) / 2, b₂ / 2]]
theorem eulerLeftEigenvectorsX2D_def (γ v₁ v₂ c : ℝ) : eulerLeftEigenvectorsX2D γ v₁ v₂ c =
    let b₂ := (γ - 1) / c ^ 2; let b₁ := b₂ * ((v₁ ^ 2 + v₂ ^ 2) / 2)
    ![![(b₁ + v₁ / c) / 2, -(b₂ * v₁ + 1 / c) / 2, -(b₂ * v₂) / 2, b₂ / 2],
      ![1 - b₁, b₂ * v₁, b₂ * v₂, -b₂], ![-v₂, 0, 1, 0],
      ![(b₁ - v₁ / c) / 2, -(b₂ * v₁ - 1 / c) / 2, -(b₂ * v₂) / 2, b₂ / 2]] := by rfl

/-- Characteristic speeds `Λ = [v₁ - c, v₁, v₁, v₁ + c]^T` of the 2D `x`-flux Jacobian. -/
def eulerEigenvaluesX2D (v₁ c : ℝ) : Fin 4 → ℝ := ![v₁ - c, v₁, v₁, v₁ + c]
theorem eulerEigenvaluesX2D_def (v₁ c : ℝ) :
    eulerEigenvaluesX2D v₁ c = ![v₁ - c, v₁, v₁, v₁ + c] := by rfl
@[simp] theorem eulerEigenvaluesX2D_zero (v₁ c : ℝ) :
    eulerEigenvaluesX2D v₁ c 0 = v₁ - c := by rfl
@[simp] theorem eulerEigenvaluesX2D_one (v₁ c : ℝ) : eulerEigenvaluesX2D v₁ c 1 = v₁ := by rfl
@[simp] theorem eulerEigenvaluesX2D_two (v₁ c : ℝ) : eulerEigenvaluesX2D v₁ c 2 = v₁ := by rfl
@[simp] theorem eulerEigenvaluesX2D_three (v₁ c : ℝ) :
    eulerEigenvaluesX2D v₁ c 3 = v₁ + c := by rfl

/-- Right-eigenvector matrix `Q` of `∂F₂/∂W` (`GQL` ordering: `v₂ - c, v₂, v₂, v₂ + c`). -/
noncomputable def eulerRightEigenvectorsY2D (v₁ v₂ c H : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let K := (v₁ ^ 2 + v₂ ^ 2) / 2
  ![![1, 0, 1, 1], ![v₁, 1, v₁, v₁], ![v₂ - c, 0, v₂, v₂ + c], ![H - v₂ * c, v₁, K, H + v₂ * c]]
theorem eulerRightEigenvectorsY2D_def (v₁ v₂ c H : ℝ) : eulerRightEigenvectorsY2D v₁ v₂ c H =
    let K := (v₁ ^ 2 + v₂ ^ 2) / 2
    ![![1, 0, 1, 1], ![v₁, 1, v₁, v₁],
      ![v₂ - c, 0, v₂, v₂ + c], ![H - v₂ * c, v₁, K, H + v₂ * c]] := by rfl

/-- Left-eigenvector matrix `Q⁻¹` of the 2D `y`-flux Jacobian. -/
noncomputable def eulerLeftEigenvectorsY2D (γ v₁ v₂ c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let b₂ := (γ - 1) / c ^ 2; let b₁ := b₂ * ((v₁ ^ 2 + v₂ ^ 2) / 2)
  ![![(b₁ + v₂ / c) / 2, -(b₂ * v₁) / 2, -(b₂ * v₂ + 1 / c) / 2, b₂ / 2],
    ![-v₁, 1, 0, 0], ![1 - b₁, b₂ * v₁, b₂ * v₂, -b₂],
    ![(b₁ - v₂ / c) / 2, -(b₂ * v₁) / 2, -(b₂ * v₂ - 1 / c) / 2, b₂ / 2]]
theorem eulerLeftEigenvectorsY2D_def (γ v₁ v₂ c : ℝ) : eulerLeftEigenvectorsY2D γ v₁ v₂ c =
    let b₂ := (γ - 1) / c ^ 2; let b₁ := b₂ * ((v₁ ^ 2 + v₂ ^ 2) / 2)
    ![![(b₁ + v₂ / c) / 2, -(b₂ * v₁) / 2, -(b₂ * v₂ + 1 / c) / 2, b₂ / 2],
      ![-v₁, 1, 0, 0], ![1 - b₁, b₂ * v₁, b₂ * v₂, -b₂],
      ![(b₁ - v₂ / c) / 2, -(b₂ * v₁) / 2, -(b₂ * v₂ - 1 / c) / 2, b₂ / 2]] := by rfl

/-- Characteristic speeds `Υ = [v₂ - c, v₂, v₂, v₂ + c]^T` of the 2D `y`-flux Jacobian. -/
def eulerEigenvaluesY2D (v₂ c : ℝ) : Fin 4 → ℝ := ![v₂ - c, v₂, v₂, v₂ + c]
theorem eulerEigenvaluesY2D_def (v₂ c : ℝ) :
    eulerEigenvaluesY2D v₂ c = ![v₂ - c, v₂, v₂, v₂ + c] := by rfl
@[simp] theorem eulerEigenvaluesY2D_zero (v₂ c : ℝ) :
    eulerEigenvaluesY2D v₂ c 0 = v₂ - c := by rfl
@[simp] theorem eulerEigenvaluesY2D_one (v₂ c : ℝ) : eulerEigenvaluesY2D v₂ c 1 = v₂ := by rfl
@[simp] theorem eulerEigenvaluesY2D_two (v₂ c : ℝ) : eulerEigenvaluesY2D v₂ c 2 = v₂ := by rfl
@[simp] theorem eulerEigenvaluesY2D_three (v₂ c : ℝ) :
    eulerEigenvaluesY2D v₂ c 3 = v₂ + c := by rfl

private lemma enthalpy_eq_of_soundSpeed_sq {γ v₁ v₂ c H : ℝ} (hγ1 : γ - 1 ≠ 0)
    (hH : c ^ 2 = (γ - 1) * (H - (v₁ ^ 2 + v₂ ^ 2) / 2)) :
    H = (v₁ ^ 2 + v₂ ^ 2) / 2 + c ^ 2 / (γ - 1) := by rw [hH]; field_simp [hγ1]; ring

/-- Closed-form invertibility `R⁻¹ R = I` of the 2D `x`-direction characteristic matrix. -/
theorem eulerLeft_mul_right_eigenvectorsX2D {γ v₁ v₂ c H : ℝ} (hγ : γ ≠ 1) (hc : c ≠ 0)
    (hH : c ^ 2 = (γ - 1) * (H - (v₁ ^ 2 + v₂ ^ 2) / 2)) :
    eulerLeftEigenvectorsX2D γ v₁ v₂ c * eulerRightEigenvectorsX2D v₁ v₂ c H = 1 := by
  have hγ1 := sub_ne_zero.mpr hγ; have hH' := enthalpy_eq_of_soundSpeed_sq hγ1 hH
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;>
    simp [eulerLeftEigenvectorsX2D_def, eulerRightEigenvectorsX2D_def, hH'] <;>
    field_simp [hγ1, hc] <;> ring

/-- Closed-form characteristic decomposition `J_x = R Λ R⁻¹` (`section_ext.tex` L91). -/
theorem eulerJacobianX2D_eq_char_decomp {γ v₁ v₂ c H : ℝ} (hγ : γ ≠ 1) (hc : c ≠ 0)
    (hH : c ^ 2 = (γ - 1) * (H - (v₁ ^ 2 + v₂ ^ 2) / 2)) :
    eulerJacobianX2D γ v₁ v₂ H = eulerRightEigenvectorsX2D v₁ v₂ c H *
      Matrix.diagonal (eulerEigenvaluesX2D v₁ c) * eulerLeftEigenvectorsX2D γ v₁ v₂ c := by
  have hγ1 := sub_ne_zero.mpr hγ; have hH' := enthalpy_eq_of_soundSpeed_sq hγ1 hH
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; simp_rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp [eulerJacobianX2D_def, eulerRightEigenvectorsX2D_def, eulerLeftEigenvectorsX2D_def,
      hH'] <;> field_simp [hγ1, hc] <;> ring

/-- Closed-form invertibility `Q⁻¹ Q = I` of the 2D `y`-direction characteristic matrix. -/
theorem eulerLeft_mul_right_eigenvectorsY2D {γ v₁ v₂ c H : ℝ} (hγ : γ ≠ 1) (hc : c ≠ 0)
    (hH : c ^ 2 = (γ - 1) * (H - (v₁ ^ 2 + v₂ ^ 2) / 2)) :
    eulerLeftEigenvectorsY2D γ v₁ v₂ c * eulerRightEigenvectorsY2D v₁ v₂ c H = 1 := by
  have hγ1 := sub_ne_zero.mpr hγ; have hH' := enthalpy_eq_of_soundSpeed_sq hγ1 hH
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;>
    simp [eulerLeftEigenvectorsY2D_def, eulerRightEigenvectorsY2D_def, hH'] <;>
    field_simp [hγ1, hc] <;> ring

/-- Closed-form characteristic decomposition `J_y = Q Υ Q⁻¹` (`section_ext.tex` L91). -/
theorem eulerJacobianY2D_eq_char_decomp {γ v₁ v₂ c H : ℝ} (hγ : γ ≠ 1) (hc : c ≠ 0)
    (hH : c ^ 2 = (γ - 1) * (H - (v₁ ^ 2 + v₂ ^ 2) / 2)) :
    eulerJacobianY2D γ v₁ v₂ H = eulerRightEigenvectorsY2D v₁ v₂ c H *
      Matrix.diagonal (eulerEigenvaluesY2D v₂ c) * eulerLeftEigenvectorsY2D γ v₁ v₂ c := by
  have hγ1 := sub_ne_zero.mpr hγ; have hH' := enthalpy_eq_of_soundSpeed_sq hγ1 hH
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; simp_rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp [eulerJacobianY2D_def, eulerRightEigenvectorsY2D_def, eulerLeftEigenvectorsY2D_def,
      hH'] <;> field_simp [hγ1, hc] <;> ring

/-- Positivity of `soundSpeed2D γ W` whenever `0 < γ`, `0 < W 0`, and `0 < pressure2D γ W`. -/
theorem soundSpeed2D_pos {γ : ℝ} {W : Fin 4 → ℝ} (hγ : 0 < γ) (hρ : 0 < W 0)
    (hp : 0 < pressure2D γ W) : 0 < soundSpeed2D γ W := by
  rw [soundSpeed2D_apply, Real.sqrt_pos]; exact div_pos (mul_pos hγ hp) hρ

/-- Enthalpy–sound-speed identity `c_s(W)² = (γ - 1) ((E + p(W) / ρ) - (v₁² + v₂²) / 2)`. -/
theorem soundSpeed2D_sq_eq {γ ρ v₁ v₂ E : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ)
    (hp : 0 < pressure2D γ (eulerState2D ρ v₁ v₂ E)) :
    soundSpeed2D γ (eulerState2D ρ v₁ v₂ E) ^ 2 =
      (γ - 1) * ((E + pressure2D γ (eulerState2D ρ v₁ v₂ E) / ρ) - (v₁ ^ 2 + v₂ ^ 2) / 2) := by
  rw [soundSpeed2D_apply, eulerState2D_zero,
    Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) hp.le) hρ.le),
    pressure2D_eulerState2D_apply γ hρ.ne']
  field_simp [hρ.ne', (sub_pos.mpr hγ).ne']; ring

private lemma euler_finToCons_state_aux_2D (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v₁ v₂ E : ℝ) :
    let W := eulerState2D ρ v₁ v₂ E
    velocityOfCons (finToCons W) = WithLp.toLp 2 ![v₁, v₂] ∧
      ((finToCons W).2.2 + eulerPressureOfCons γ (finToCons W)) / (finToCons W).1 =
        E + pressure2D γ W / ρ ∧
      Real.sqrt (polytropicSoundSpeedSq γ (finToCons W).1 (eulerPressureOfCons γ (finToCons W))) =
        soundSpeed2D γ W := by
  intro W; have hfst : (finToCons W).1 = ρ := by simp [W]
  have hp := (pressure2D_eq_eulerPressureOfCons γ W).symm
  refine ⟨?_, ?_, ?_⟩
  · ext i; rw [velocityOfCons_apply, finToCons_fst, finToCons_momentum_apply]
    fin_cases i <;> simp [W, mul_div_cancel_left₀ _ hρ]
  · rw [hfst, hp, finToCons_energy]; change (W 3 + pressure2D γ W) / ρ = _
    simp only [W, eulerState2D_three]; field_simp [hρ]
  · rw [hfst, hp, soundSpeed2D_apply, polytropicSoundSpeedSq_def]; simp [W]

private lemma norm_sq_toLp2 (v₁ v₂ : ℝ) : ‖WithLp.toLp 2 ![v₁, v₂]‖ ^ 2 = v₁ ^ 2 + v₂ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

private lemma inner_toLp2_right (f : Fin 2 → ℝ) (v₁ v₂ : ℝ) :
    inner ℝ (WithLp.toLp 2 f) (WithLp.toLp 2 ![v₁, v₂]) = f 0 * v₁ + f 1 * v₂ := by
  simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]; ring

private lemma consInner_gql_mk (v₁ v₂ a c : ℝ) (f : Fin 2 → ℝ) :
    consInner (gqlTestState (WithLp.toLp 2 ![v₁, v₂])) (a, WithLp.toLp 2 f, c) =
      (v₁ ^ 2 + v₂ ^ 2) / 2 * a - (v₁ * f 0 + v₂ * f 1) + c := by
  simp [gqlTestState_def, consInner_def, norm_sq_toLp2, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_two]; ring

private lemma matrix_entry_eq_mulVec_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : M i j = (M *ᵥ Pi.single j (1 : ℝ)) i := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Alignment of `CompressibleEuler.eulerFluxJacMatrix γ 0` with `eulerJacobianX2D`. -/
theorem eulerFluxJacMatrix_X2D_eq (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v₁ v₂ E : ℝ) :
    let W := eulerState2D ρ v₁ v₂ E; let H := E + pressure2D γ W / ρ
    eulerFluxJacMatrix γ 0 (finToCons W) = eulerJacobianX2D γ v₁ v₂ H := by
  intro W H; dsimp only [W, H]; obtain ⟨hvel, hH, _⟩ := euler_finToCons_state_aux_2D γ hρ v₁ v₂ E
  ext i j; rw [matrix_entry_eq_mulVec_single (eulerFluxJacMatrix γ 0 _) i j,
    eulerFluxJacMatrix_mulVec, eulerFluxJac_def]; dsimp only; rw [hvel, hH, consToFin4_eq]
  fin_cases i <;> fin_cases j <;> simp [-pressure2D_apply, -mul_eq_mul_left_iff,
    -mul_eq_mul_right_iff, eulerJacobianX2D_def, consInner_gql_mk, finToCons_def,
    Pi.single_apply, Fin.isValue] <;> ring

/-- Alignment of `CompressibleEuler.eulerFluxJacEigvals γ 0` with `eulerEigenvaluesX2D`. -/
theorem eulerFluxJacEigvals_X2D_eq (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v₁ v₂ E : ℝ) :
    let W := eulerState2D ρ v₁ v₂ E
    eulerFluxJacEigvals γ 0 (finToCons W) = eulerEigenvaluesX2D v₁ (soundSpeed2D γ W) := by
  intro W; dsimp only [W]; obtain ⟨hvel, _, hc⟩ := euler_finToCons_state_aux_2D γ hρ v₁ v₂ E
  rw [eulerFluxJacEigvals_def, consToFin4_eq, hvel, hc]; simp [eulerEigenvaluesX2D_def]

/-- Alignment of `eulerFluxJacEigvecMatrix γ 0` with `eulerRightEigenvectorsX2D`. -/
theorem eulerFluxJacEigvecMatrix_X2D_eq (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v₁ v₂ E : ℝ) :
    let W := eulerState2D ρ v₁ v₂ E; let H := E + pressure2D γ W / ρ
    eulerFluxJacEigvecMatrix γ 0 (finToCons W) =
      eulerRightEigenvectorsX2D v₁ v₂ (soundSpeed2D γ W) H := by
  intro W H; dsimp only [W, H]; obtain ⟨hvel, hH, hc⟩ := euler_finToCons_state_aux_2D γ hρ v₁ v₂ E
  ext i j; rw [matrix_entry_eq_mulVec_single (eulerFluxJacEigvecMatrix γ 0 _) i j,
    eulerFluxJacEigvecMatrix_mulVec, eulerFluxJacEigvecLin_def]
  dsimp only; rw [hvel, hH, hc, consToFin4_eq]; fin_cases i <;> fin_cases j <;> simp
    [-soundSpeed2D_apply, -pressure2D_apply, eulerRightEigenvectorsX2D_def, norm_sq_toLp2,
      inner_toLp2_right, finToCons_def, Pi.single_apply, Fin.isValue] <;> ring

/-- Alignment of `eulerFluxJacLeftEigMatrix γ 0` with `eulerLeftEigenvectorsX2D`. -/
theorem eulerFluxJacLeftEigMatrix_X2D_eq (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v₁ v₂ E : ℝ) :
    let W := eulerState2D ρ v₁ v₂ E
    eulerFluxJacLeftEigMatrix γ 0 (finToCons W) =
      eulerLeftEigenvectorsX2D γ v₁ v₂ (soundSpeed2D γ W) := by
  intro W; dsimp only [W]; obtain ⟨hvel, _, hc⟩ := euler_finToCons_state_aux_2D γ hρ v₁ v₂ E
  ext i j; rw [matrix_entry_eq_mulVec_single (eulerFluxJacLeftEigMatrix γ 0 _) i j,
    eulerFluxJacLeftEigMatrix_mulVec, eulerFluxJacLeftEigLin_def]
  dsimp only; rw [hvel, hc, consToFin4_eq]; fin_cases i <;> fin_cases j <;> simp
    [-soundSpeed2D_apply, -pressure2D_apply, eulerLeftEigenvectorsX2D_def, consInner_gql_mk,
      finToCons_def, Pi.single_apply, Fin.isValue] <;> ring

/-- Alignment of `CompressibleEuler.eulerFluxJacMatrix γ 1` with `eulerJacobianY2D`. -/
theorem eulerFluxJacMatrix_Y2D_eq (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v₁ v₂ E : ℝ) :
    let W := eulerState2D ρ v₁ v₂ E; let H := E + pressure2D γ W / ρ
    eulerFluxJacMatrix γ 1 (finToCons W) = eulerJacobianY2D γ v₁ v₂ H := by
  intro W H; dsimp only [W, H]; obtain ⟨hvel, hH, _⟩ := euler_finToCons_state_aux_2D γ hρ v₁ v₂ E
  ext i j; rw [matrix_entry_eq_mulVec_single (eulerFluxJacMatrix γ 1 _) i j,
    eulerFluxJacMatrix_mulVec, eulerFluxJac_def]; dsimp only; rw [hvel, hH, consToFin4_eq]
  fin_cases i <;> fin_cases j <;> simp [-pressure2D_apply, -mul_eq_mul_left_iff,
    -mul_eq_mul_right_iff, eulerJacobianY2D_def, consInner_gql_mk, finToCons_def,
    Pi.single_apply, Fin.isValue] <;> ring

/-- Alignment of `CompressibleEuler.eulerFluxJacEigvals γ 1` with `eulerEigenvaluesY2D`. -/
theorem eulerFluxJacEigvals_Y2D_eq (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v₁ v₂ E : ℝ) :
    let W := eulerState2D ρ v₁ v₂ E
    eulerFluxJacEigvals γ 1 (finToCons W) = eulerEigenvaluesY2D v₂ (soundSpeed2D γ W) := by
  intro W; dsimp only [W]; obtain ⟨hvel, _, hc⟩ := euler_finToCons_state_aux_2D γ hρ v₁ v₂ E
  rw [eulerFluxJacEigvals_def, consToFin4_eq, hvel, hc]; simp [eulerEigenvaluesY2D_def]

/-- Alignment of `eulerFluxJacEigvecMatrix γ 1` with `eulerRightEigenvectorsY2D`. -/
theorem eulerFluxJacEigvecMatrix_Y2D_eq (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v₁ v₂ E : ℝ) :
    let W := eulerState2D ρ v₁ v₂ E; let H := E + pressure2D γ W / ρ
    eulerFluxJacEigvecMatrix γ 1 (finToCons W) =
      eulerRightEigenvectorsY2D v₁ v₂ (soundSpeed2D γ W) H := by
  intro W H; dsimp only [W, H]; obtain ⟨hvel, hH, hc⟩ := euler_finToCons_state_aux_2D γ hρ v₁ v₂ E
  ext i j; rw [matrix_entry_eq_mulVec_single (eulerFluxJacEigvecMatrix γ 1 _) i j,
    eulerFluxJacEigvecMatrix_mulVec, eulerFluxJacEigvecLin_def]
  dsimp only; rw [hvel, hH, hc, consToFin4_eq]; fin_cases i <;> fin_cases j <;> simp
    [-soundSpeed2D_apply, -pressure2D_apply, eulerRightEigenvectorsY2D_def, norm_sq_toLp2,
      inner_toLp2_right, finToCons_def, Pi.single_apply, Fin.isValue] <;> ring

/-- Alignment of `eulerFluxJacLeftEigMatrix γ 1` with `eulerLeftEigenvectorsY2D`. -/
theorem eulerFluxJacLeftEigMatrix_Y2D_eq (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v₁ v₂ E : ℝ) :
    let W := eulerState2D ρ v₁ v₂ E
    eulerFluxJacLeftEigMatrix γ 1 (finToCons W) =
      eulerLeftEigenvectorsY2D γ v₁ v₂ (soundSpeed2D γ W) := by
  intro W; dsimp only [W]; obtain ⟨hvel, _, hc⟩ := euler_finToCons_state_aux_2D γ hρ v₁ v₂ E
  ext i j; rw [matrix_entry_eq_mulVec_single (eulerFluxJacLeftEigMatrix γ 1 _) i j,
    eulerFluxJacLeftEigMatrix_mulVec, eulerFluxJacLeftEigLin_def]
  dsimp only; rw [hvel, hc, consToFin4_eq]; fin_cases i <;> fin_cases j <;> simp
    [-soundSpeed2D_apply, -pressure2D_apply, eulerLeftEigenvectorsY2D_def, consInner_gql_mk,
      finToCons_def, Pi.single_apply, Fin.isValue] <;> ring

private lemma eulerFluxJacMatrix_char_decomp_gql {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    eulerFluxJacEigvecMatrix γ j U * Matrix.diagonal (eulerFluxJacEigvals γ j U) *
        eulerFluxJacLeftEigMatrix γ j U = eulerFluxJacMatrix γ j U := by
  have hP := isUnit_eulerFluxJacEigvecMatrix_det hγ j hU
  rw [← inv_eulerFluxJacEigvecMatrix_eq hγ j hU, ← eulerFluxJacMatrix_conj_eigvec hγ j hU,
    ← Matrix.mul_assoc (eulerFluxJacEigvecMatrix γ j U) _ _, ← Matrix.mul_assoc _ _ _,
    Matrix.mul_nonsing_inv _ hP, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP,
    Matrix.mul_one]

/-- `x`-direction characteristic factorization via `GQL.eulerFluxJacMatrix_conj_eigvec`. -/
theorem eulerJacobianX2D_eq_char_decomp_of_admissible {γ : ℝ} (hγ : 1 < γ)
    {W : Fin 4 → ℝ} (hW : finToCons W ∈ eulerAdmissibleSet 2) :
    let v₁ := velocityX2D W; let v₂ := velocityY2D W; let c := soundSpeed2D γ W
    let H := totalEnergy2D W + pressure2D γ W / density2D W
    eulerRightEigenvectorsX2D v₁ v₂ c H * Matrix.diagonal (eulerEigenvaluesX2D v₁ c) *
        eulerLeftEigenvectorsX2D γ v₁ v₂ c = eulerJacobianX2D γ v₁ v₂ H := by
  intro v₁ v₂ c H; have hρ : W 0 ≠ 0 := hW.1.ne'
  have hJ := eulerFluxJacMatrix_X2D_eq γ hρ v₁ v₂ (totalEnergy2D W)
  have hR := eulerFluxJacEigvecMatrix_X2D_eq γ hρ v₁ v₂ (totalEnergy2D W)
  have hL := eulerFluxJacLeftEigMatrix_X2D_eq γ hρ v₁ v₂ (totalEnergy2D W)
  have hLam := eulerFluxJacEigvals_X2D_eq γ hρ v₁ v₂ (totalEnergy2D W)
  dsimp only at hJ hR hL hLam; rw [eulerState2D_self hρ] at hJ hR hL hLam; dsimp only [c, H]
  rw [density2D_apply, ← hR, ← hLam, ← hL, ← hJ]; exact eulerFluxJacMatrix_char_decomp_gql hγ 0 hW

/-- `y`-direction characteristic factorization via `GQL.eulerFluxJacMatrix_conj_eigvec`. -/
theorem eulerJacobianY2D_eq_char_decomp_of_admissible {γ : ℝ} (hγ : 1 < γ)
    {W : Fin 4 → ℝ} (hW : finToCons W ∈ eulerAdmissibleSet 2) :
    let v₁ := velocityX2D W; let v₂ := velocityY2D W; let c := soundSpeed2D γ W
    let H := totalEnergy2D W + pressure2D γ W / density2D W
    eulerRightEigenvectorsY2D v₁ v₂ c H * Matrix.diagonal (eulerEigenvaluesY2D v₂ c) *
        eulerLeftEigenvectorsY2D γ v₁ v₂ c = eulerJacobianY2D γ v₁ v₂ H := by
  intro v₁ v₂ c H; have hρ : W 0 ≠ 0 := hW.1.ne'
  have hJ := eulerFluxJacMatrix_Y2D_eq γ hρ v₁ v₂ (totalEnergy2D W)
  have hR := eulerFluxJacEigvecMatrix_Y2D_eq γ hρ v₁ v₂ (totalEnergy2D W)
  have hL := eulerFluxJacLeftEigMatrix_Y2D_eq γ hρ v₁ v₂ (totalEnergy2D W)
  have hLam := eulerFluxJacEigvals_Y2D_eq γ hρ v₁ v₂ (totalEnergy2D W)
  dsimp only at hJ hR hL hLam; rw [eulerState2D_self hρ] at hJ hR hL hLam; dsimp only [c, H]
  rw [density2D_apply, ← hR, ← hLam, ← hL, ← hJ]; exact eulerFluxJacMatrix_char_decomp_gql hγ 1 hW

private lemma hasFDerivAt_eulerFlux_dir (γ : ℝ) (j : Fin 2) {W : Fin 4 → ℝ} (hW0 : W 0 ≠ 0) :
    HasFDerivAt
      (fun V : Fin 4 → ℝ ↦ consToFin (CompressibleEuler.eulerFlux γ j (finToCons V)))
      (Matrix.toLin' (eulerFluxJacMatrix γ j (finToCons W))).toContinuousLinearMap W := by
  have hU0 : (finToCons W).1 ≠ 0 := by simpa using hW0
  obtain ⟨DF, hDF, hDF_eq⟩ := hasFDerivAt_eulerFlux_eq_linearMap γ j hU0
  let Lf := (finToCons (d := 2)).toLinearMap.toContinuousLinearMap
  let Lc := (consToFin (d := 2)).toLinearMap.toContinuousLinearMap
  refine ((Lc.hasFDerivAt.comp W (hDF.comp W Lf.hasFDerivAt)).congr_fderiv ?_)
  ext w i; change consToFin (DF (finToCons w)) i = _
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    show DF (finToCons w) = DF.toLinearMap (finToCons w) from rfl, hDF_eq,
    eulerFluxJacMatrix_mulVec]

/-- Exact Fréchet derivative `∂F₁/∂W = J_x(γ, v₁, v₂, H)` at `eulerState2D ρ v₁ v₂ E`. -/
theorem hasFDerivAt_eulerFluxX2D (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v₁ v₂ E : ℝ) :
    let W := eulerState2D ρ v₁ v₂ E; let H := E + pressure2D γ W / ρ
    HasFDerivAt (eulerFluxX2D γ)
      (Matrix.toLin' (eulerJacobianX2D γ v₁ v₂ H)).toContinuousLinearMap W := by
  intro W H; have hJ := eulerFluxJacMatrix_X2D_eq γ hρ v₁ v₂ E; dsimp only at hJ
  rw [show eulerFluxX2D γ = fun V ↦ consToFin (CompressibleEuler.eulerFlux γ 0 (finToCons V)) from
    funext fun V ↦ eulerFluxX2D_eq_eulerFlux γ V, ← hJ]
  exact hasFDerivAt_eulerFlux_dir γ 0 (by simpa [W] using hρ)

/-- Exact Fréchet derivative `∂F₂/∂W = J_y(γ, v₁, v₂, H)` at `eulerState2D ρ v₁ v₂ E`. -/
theorem hasFDerivAt_eulerFluxY2D (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v₁ v₂ E : ℝ) :
    let W := eulerState2D ρ v₁ v₂ E; let H := E + pressure2D γ W / ρ
    HasFDerivAt (eulerFluxY2D γ)
      (Matrix.toLin' (eulerJacobianY2D γ v₁ v₂ H)).toContinuousLinearMap W := by
  intro W H; have hJ := eulerFluxJacMatrix_Y2D_eq γ hρ v₁ v₂ E; dsimp only at hJ
  rw [show eulerFluxY2D γ = fun V ↦ consToFin (CompressibleEuler.eulerFlux γ 1 (finToCons V)) from
    funext fun V ↦ eulerFluxY2D_eq_eulerFlux γ V, ← hJ]
  exact hasFDerivAt_eulerFlux_dir γ 1 (by simpa [W] using hρ)

/-- Combined Fréchet derivative and characteristic decomposition of `eulerFluxX2D γ`. -/
theorem hasFDerivAt_eulerFluxX2D_char_decomp {γ ρ : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ)
    (v₁ v₂ E : ℝ) (hp : 0 < pressure2D γ (eulerState2D ρ v₁ v₂ E)) :
    let W := eulerState2D ρ v₁ v₂ E; let c := soundSpeed2D γ W; let H := E + pressure2D γ W / ρ
    HasFDerivAt (eulerFluxX2D γ) (Matrix.toLin' (eulerRightEigenvectorsX2D v₁ v₂ c H *
      Matrix.diagonal (eulerEigenvaluesX2D v₁ c) *
        eulerLeftEigenvectorsX2D γ v₁ v₂ c)).toContinuousLinearMap W := by
  intro W c H; have hc : 0 < c := soundSpeed2D_pos (by linarith) (by simpa [W] using hρ) hp
  rw [← eulerJacobianX2D_eq_char_decomp hγ.ne' hc.ne' (soundSpeed2D_sq_eq hγ hρ hp)]
  exact hasFDerivAt_eulerFluxX2D γ hρ.ne' v₁ v₂ E

/-- Combined Fréchet derivative and characteristic decomposition of `eulerFluxY2D γ`. -/
theorem hasFDerivAt_eulerFluxY2D_char_decomp {γ ρ : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ)
    (v₁ v₂ E : ℝ) (hp : 0 < pressure2D γ (eulerState2D ρ v₁ v₂ E)) :
    let W := eulerState2D ρ v₁ v₂ E; let c := soundSpeed2D γ W; let H := E + pressure2D γ W / ρ
    HasFDerivAt (eulerFluxY2D γ) (Matrix.toLin' (eulerRightEigenvectorsY2D v₁ v₂ c H *
      Matrix.diagonal (eulerEigenvaluesY2D v₂ c) *
        eulerLeftEigenvectorsY2D γ v₁ v₂ c)).toContinuousLinearMap W := by
  intro W c H; have hc : 0 < c := soundSpeed2D_pos (by linarith) (by simpa [W] using hρ) hp
  rw [← eulerJacobianY2D_eq_char_decomp hγ.ne' hc.ne' (soundSpeed2D_sq_eq hγ hρ hp)]
  exact hasFDerivAt_eulerFluxY2D γ hρ.ne' v₁ v₂ E

end EulerJacobian2D

/-! ### 4. Pointwise 2D Euler Specialization of Hybrid-Variable Operators -/

section HVEuler2D

/-- Pointwise 2D `x`-direction right-eigenvector matrix `R(W)`. -/
noncomputable def eulerRightEigenvectorsX2DOf (γ : ℝ) (W : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  eulerRightEigenvectorsX2D (velocityX2D W) (velocityY2D W) (soundSpeed2D γ W)
    (totalEnergy2D W + pressure2D γ W / density2D W)
theorem eulerRightEigenvectorsX2DOf_def (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerRightEigenvectorsX2DOf γ W = eulerRightEigenvectorsX2D (velocityX2D W) (velocityY2D W)
      (soundSpeed2D γ W) (totalEnergy2D W + pressure2D γ W / density2D W) := by rfl

/-- Pointwise 2D `x`-direction left-eigenvector matrix `R⁻¹(W)`. -/
noncomputable def eulerLeftEigenvectorsX2DOf (γ : ℝ) (W : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  eulerLeftEigenvectorsX2D γ (velocityX2D W) (velocityY2D W) (soundSpeed2D γ W)
theorem eulerLeftEigenvectorsX2DOf_def (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerLeftEigenvectorsX2DOf γ W =
      eulerLeftEigenvectorsX2D γ (velocityX2D W) (velocityY2D W) (soundSpeed2D γ W) := by rfl

/-- Pointwise 2D `x`-direction characteristic speeds `Λ(W)`. -/
noncomputable def eulerEigenvaluesX2DOf (γ : ℝ) (W : Fin 4 → ℝ) : Fin 4 → ℝ :=
  eulerEigenvaluesX2D (velocityX2D W) (soundSpeed2D γ W)
theorem eulerEigenvaluesX2DOf_def (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerEigenvaluesX2DOf γ W = eulerEigenvaluesX2D (velocityX2D W) (soundSpeed2D γ W) := by rfl

/-- Pointwise 2D `y`-direction right-eigenvector matrix `Q(W)`. -/
noncomputable def eulerRightEigenvectorsY2DOf (γ : ℝ) (W : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  eulerRightEigenvectorsY2D (velocityX2D W) (velocityY2D W) (soundSpeed2D γ W)
    (totalEnergy2D W + pressure2D γ W / density2D W)
theorem eulerRightEigenvectorsY2DOf_def (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerRightEigenvectorsY2DOf γ W = eulerRightEigenvectorsY2D (velocityX2D W) (velocityY2D W)
      (soundSpeed2D γ W) (totalEnergy2D W + pressure2D γ W / density2D W) := by rfl

/-- Pointwise 2D `y`-direction left-eigenvector matrix `Q⁻¹(W)`. -/
noncomputable def eulerLeftEigenvectorsY2DOf (γ : ℝ) (W : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  eulerLeftEigenvectorsY2D γ (velocityX2D W) (velocityY2D W) (soundSpeed2D γ W)
theorem eulerLeftEigenvectorsY2DOf_def (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerLeftEigenvectorsY2DOf γ W =
      eulerLeftEigenvectorsY2D γ (velocityX2D W) (velocityY2D W) (soundSpeed2D γ W) := by rfl

/-- Pointwise 2D `y`-direction characteristic speeds `Υ(W)`. -/
noncomputable def eulerEigenvaluesY2DOf (γ : ℝ) (W : Fin 4 → ℝ) : Fin 4 → ℝ :=
  eulerEigenvaluesY2D (velocityY2D W) (soundSpeed2D γ W)
theorem eulerEigenvaluesY2DOf_def (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerEigenvaluesY2DOf γ W = eulerEigenvaluesY2D (velocityY2D W) (soundSpeed2D γ W) := by rfl

theorem eulerRightEigenvectorsX2DOf_eq_GQL (γ : ℝ) {W : Fin 4 → ℝ} (hρ : W 0 ≠ 0) :
    eulerRightEigenvectorsX2DOf γ W = eulerFluxJacEigvecMatrix γ 0 (finToCons W) := by
  have h := eulerFluxJacEigvecMatrix_X2D_eq γ hρ (velocityX2D W) (velocityY2D W) (totalEnergy2D W)
  dsimp only at h; rw [eulerState2D_self hρ] at h
  rw [eulerRightEigenvectorsX2DOf_def, h, density2D_apply]
theorem eulerLeftEigenvectorsX2DOf_eq_GQL (γ : ℝ) {W : Fin 4 → ℝ} (hρ : W 0 ≠ 0) :
    eulerLeftEigenvectorsX2DOf γ W = eulerFluxJacLeftEigMatrix γ 0 (finToCons W) := by
  have h :=
    eulerFluxJacLeftEigMatrix_X2D_eq γ hρ (velocityX2D W) (velocityY2D W) (totalEnergy2D W)
  dsimp only at h; rw [eulerState2D_self hρ] at h; rw [eulerLeftEigenvectorsX2DOf_def, h]
theorem eulerEigenvaluesX2DOf_eq_GQL (γ : ℝ) {W : Fin 4 → ℝ} (hρ : W 0 ≠ 0) :
    eulerEigenvaluesX2DOf γ W = eulerFluxJacEigvals γ 0 (finToCons W) := by
  have h := eulerFluxJacEigvals_X2D_eq γ hρ (velocityX2D W) (velocityY2D W) (totalEnergy2D W)
  dsimp only at h; rw [eulerState2D_self hρ] at h; rw [eulerEigenvaluesX2DOf_def, h]
theorem eulerRightEigenvectorsY2DOf_eq_GQL (γ : ℝ) {W : Fin 4 → ℝ} (hρ : W 0 ≠ 0) :
    eulerRightEigenvectorsY2DOf γ W = eulerFluxJacEigvecMatrix γ 1 (finToCons W) := by
  have h := eulerFluxJacEigvecMatrix_Y2D_eq γ hρ (velocityX2D W) (velocityY2D W) (totalEnergy2D W)
  dsimp only at h; rw [eulerState2D_self hρ] at h
  rw [eulerRightEigenvectorsY2DOf_def, h, density2D_apply]
theorem eulerLeftEigenvectorsY2DOf_eq_GQL (γ : ℝ) {W : Fin 4 → ℝ} (hρ : W 0 ≠ 0) :
    eulerLeftEigenvectorsY2DOf γ W = eulerFluxJacLeftEigMatrix γ 1 (finToCons W) := by
  have h :=
    eulerFluxJacLeftEigMatrix_Y2D_eq γ hρ (velocityX2D W) (velocityY2D W) (totalEnergy2D W)
  dsimp only at h; rw [eulerState2D_self hρ] at h; rw [eulerLeftEigenvectorsY2DOf_def, h]
theorem eulerEigenvaluesY2DOf_eq_GQL (γ : ℝ) {W : Fin 4 → ℝ} (hρ : W 0 ≠ 0) :
    eulerEigenvaluesY2DOf γ W = eulerFluxJacEigvals γ 1 (finToCons W) := by
  have h := eulerFluxJacEigvals_Y2D_eq γ hρ (velocityX2D W) (velocityY2D W) (totalEnergy2D W)
  dsimp only at h; rw [eulerState2D_self hρ] at h; rw [eulerEigenvaluesY2DOf_def, h]

/-- Inviscid 2D Euler hybrid-variable nodal residual (`eq:2d_semi_node`). -/
noncomputable def hvEulerSemiNodeRhs2D (γ hx hy : ℝ)
    (WNode WEdgeX WEdgeY : ℤ → ℤ → Fin 4 → ℝ) (i j : ℤ) : Fin 4 → ℝ :=
  hvSemiNodeRhs2D hx hy (fun a b ↦ eulerRightEigenvectorsX2DOf γ (WNode a b))
    (fun a b ↦ eulerLeftEigenvectorsX2DOf γ (WNode a b))
    (fun a b ↦ eulerEigenvaluesX2DOf γ (WNode a b))
    (fun a b ↦ eulerRightEigenvectorsY2DOf γ (WNode a b))
    (fun a b ↦ eulerLeftEigenvectorsY2DOf γ (WNode a b))
    (fun a b ↦ eulerEigenvaluesY2DOf γ (WNode a b)) WNode WEdgeX WEdgeY i j
theorem hvEulerSemiNodeRhs2D_def (γ hx hy : ℝ)
    (WNode WEdgeX WEdgeY : ℤ → ℤ → Fin 4 → ℝ) (i j : ℤ) :
    hvEulerSemiNodeRhs2D γ hx hy WNode WEdgeX WEdgeY i j = hvSemiNodeRhs2D hx hy
      (fun a b ↦ eulerRightEigenvectorsX2DOf γ (WNode a b))
      (fun a b ↦ eulerLeftEigenvectorsX2DOf γ (WNode a b))
      (fun a b ↦ eulerEigenvaluesX2DOf γ (WNode a b))
      (fun a b ↦ eulerRightEigenvectorsY2DOf γ (WNode a b))
      (fun a b ↦ eulerLeftEigenvectorsY2DOf γ (WNode a b))
      (fun a b ↦ eulerEigenvaluesY2DOf γ (WNode a b)) WNode WEdgeX WEdgeY i j := by rfl

/-- Viscous 2D Euler hybrid-variable nodal residual (`section_ext.tex` L185–190). -/
noncomputable def hvEulerViscousNodeRhs2D (γ hx hy : ℝ) (ν : ℤ → ℤ → ℝ)
    (WNode WEdgeX WEdgeY WCell : ℤ → ℤ → Fin 4 → ℝ) (i j : ℤ) : Fin 4 → ℝ :=
  hvViscousNodeRhs2D hx hy (fun a b ↦ eulerRightEigenvectorsX2DOf γ (WNode a b))
    (fun a b ↦ eulerLeftEigenvectorsX2DOf γ (WNode a b))
    (fun a b ↦ eulerEigenvaluesX2DOf γ (WNode a b))
    (fun a b ↦ eulerRightEigenvectorsY2DOf γ (WNode a b))
    (fun a b ↦ eulerLeftEigenvectorsY2DOf γ (WNode a b))
    (fun a b ↦ eulerEigenvaluesY2DOf γ (WNode a b)) ν WNode WEdgeX WEdgeY WCell i j
theorem hvEulerViscousNodeRhs2D_def (γ hx hy : ℝ) (ν : ℤ → ℤ → ℝ)
    (WNode WEdgeX WEdgeY WCell : ℤ → ℤ → Fin 4 → ℝ) (i j : ℤ) :
    hvEulerViscousNodeRhs2D γ hx hy ν WNode WEdgeX WEdgeY WCell i j = hvViscousNodeRhs2D hx hy
      (fun a b ↦ eulerRightEigenvectorsX2DOf γ (WNode a b))
      (fun a b ↦ eulerLeftEigenvectorsX2DOf γ (WNode a b))
      (fun a b ↦ eulerEigenvaluesX2DOf γ (WNode a b))
      (fun a b ↦ eulerRightEigenvectorsY2DOf γ (WNode a b))
      (fun a b ↦ eulerLeftEigenvectorsY2DOf γ (WNode a b))
      (fun a b ↦ eulerEigenvaluesY2DOf γ (WNode a b)) ν WNode WEdgeX WEdgeY WCell i j := by rfl

/-- Viscous 2D Euler hybrid-variable cell-average residual (`section_ext.tex` L153–176). -/
noncomputable def hvEulerViscousCellRhs2D (γ hx hy : ℝ) (ν : ℤ → ℤ → ℝ)
    (WNode WCell : ℤ → ℤ → Fin 4 → ℝ) (i j : ℤ) : Fin 4 → ℝ :=
  hvViscousCellRhs2D hx hy (edgeFluxXInt2D fun a b ↦ eulerFluxX2D γ (WNode a b))
    (edgeFluxYInt2D fun a b ↦ eulerFluxY2D γ (WNode a b)) ν WNode WCell i j
theorem hvEulerViscousCellRhs2D_def (γ hx hy : ℝ) (ν : ℤ → ℤ → ℝ)
    (WNode WCell : ℤ → ℤ → Fin 4 → ℝ) (i j : ℤ) :
    hvEulerViscousCellRhs2D γ hx hy ν WNode WCell i j = hvViscousCellRhs2D hx hy
      (edgeFluxXInt2D fun a b ↦ eulerFluxX2D γ (WNode a b))
      (edgeFluxYInt2D fun a b ↦ eulerFluxY2D γ (WNode a b)) ν WNode WCell i j := by rfl

/-- Discrete periodic conservation for `hvEulerViscousCellRhs2D` on an `N_x × N_y` grid. -/
theorem sum_hvEulerViscousCellRhs2D_periodic_eq_zero {Nx Ny : ℕ} (γ : ℝ) {hx hy : ℝ}
    (hhx : hx ≠ 0) (hhy : hy ≠ 0) (ν : ℤ → ℤ → ℝ) (WNode WCell : ℤ → ℤ → Fin 4 → ℝ)
    (hperνX : ∀ j : ℤ, Function.Periodic (fun i ↦ ν i j) (Nx : ℤ))
    (hperνY : ∀ i : ℤ, Function.Periodic (fun j ↦ ν i j) (Ny : ℤ))
    (hperWX : ∀ j : ℤ, Function.Periodic (fun i ↦ WNode i j) (Nx : ℤ))
    (hperWY : ∀ i : ℤ, Function.Periodic (fun j ↦ WNode i j) (Ny : ℤ))
    (hperCX : ∀ j : ℤ, Function.Periodic (fun i ↦ WCell i j) (Nx : ℤ))
    (hperCY : ∀ i : ℤ, Function.Periodic (fun j ↦ WCell i j) (Ny : ℤ)) :
    ∑ i ∈ Finset.range Nx, ∑ j ∈ Finset.range Ny,
      (hx * hy) • hvEulerViscousCellRhs2D γ hx hy ν WNode WCell i j = 0 := by
  simpa only [hvEulerViscousCellRhs2D_def] using sum_hvViscousCellRhs2D_periodic_eq_zero hhx hhy
    _ _ ν WNode WCell (fun j i ↦ by simp only [edgeFluxXInt2D_def, hperWX _ i])
    (fun i j ↦ by simp only [edgeFluxYInt2D_def, hperWY _ j]) hperνX hperνY hperWX hperWY
    hperCX hperCY

/-- Alignment of `hvEulerSemiNodeRhs2D` with `CompressibleEuler.GQL` characteristic matrices. -/
theorem hvEulerSemiNodeRhs2D_eq_GQL (γ hx hy : ℝ)
    (WNode WEdgeX WEdgeY : ℤ → ℤ → Fin 4 → ℝ) (i j : ℤ)
    (hAdm : finToCons (WNode i j) ∈ eulerAdmissibleSet 2) :
    hvEulerSemiNodeRhs2D γ hx hy WNode WEdgeX WEdgeY i j = hvSemiNodeRhs2D hx hy
      (fun a b ↦ eulerFluxJacEigvecMatrix γ 0 (finToCons (WNode a b)))
      (fun a b ↦ eulerFluxJacLeftEigMatrix γ 0 (finToCons (WNode a b)))
      (fun a b ↦ eulerFluxJacEigvals γ 0 (finToCons (WNode a b)))
      (fun a b ↦ eulerFluxJacEigvecMatrix γ 1 (finToCons (WNode a b)))
      (fun a b ↦ eulerFluxJacLeftEigMatrix γ 1 (finToCons (WNode a b)))
      (fun a b ↦ eulerFluxJacEigvals γ 1 (finToCons (WNode a b))) WNode WEdgeX WEdgeY i j := by
  have hρ : WNode i j 0 ≠ 0 := by simpa using hAdm.1.ne'
  rw [hvEulerSemiNodeRhs2D_def, hvSemiNodeRhs2D_def, hvSemiNodeRhs2D_def, hvSemiNodeRhs1D_def,
    hvSemiNodeRhs1D_def, hvSemiNodeRhs1D_def, hvSemiNodeRhs1D_def,
    eulerRightEigenvectorsX2DOf_eq_GQL γ hρ, eulerLeftEigenvectorsX2DOf_eq_GQL γ hρ,
    eulerEigenvaluesX2DOf_eq_GQL γ hρ, eulerRightEigenvectorsY2DOf_eq_GQL γ hρ,
    eulerLeftEigenvectorsY2DOf_eq_GQL γ hρ, eulerEigenvaluesY2DOf_eq_GQL γ hρ]

/-- True-inverse form of `hvEulerSemiNodeRhs2D_eq_GQL` via `inv_eulerFluxJacEigvecMatrix_eq`. -/
theorem hvEulerSemiNodeRhs2D_eq_GQL_inv {γ : ℝ} (hγ : 1 < γ) (hx hy : ℝ)
    (WNode WEdgeX WEdgeY : ℤ → ℤ → Fin 4 → ℝ) (i j : ℤ)
    (hAdm : finToCons (WNode i j) ∈ eulerAdmissibleSet 2) :
    hvEulerSemiNodeRhs2D γ hx hy WNode WEdgeX WEdgeY i j = hvSemiNodeRhs2D hx hy
      (fun a b ↦ eulerFluxJacEigvecMatrix γ 0 (finToCons (WNode a b)))
      (fun a b ↦ (eulerFluxJacEigvecMatrix γ 0 (finToCons (WNode a b)))⁻¹)
      (fun a b ↦ eulerFluxJacEigvals γ 0 (finToCons (WNode a b)))
      (fun a b ↦ eulerFluxJacEigvecMatrix γ 1 (finToCons (WNode a b)))
      (fun a b ↦ (eulerFluxJacEigvecMatrix γ 1 (finToCons (WNode a b)))⁻¹)
      (fun a b ↦ eulerFluxJacEigvals γ 1 (finToCons (WNode a b))) WNode WEdgeX WEdgeY i j := by
  rw [hvEulerSemiNodeRhs2D_eq_GQL γ hx hy WNode WEdgeX WEdgeY i j hAdm, hvSemiNodeRhs2D_def,
    hvSemiNodeRhs2D_def, hvSemiNodeRhs1D_def, hvSemiNodeRhs1D_def, hvSemiNodeRhs1D_def,
    hvSemiNodeRhs1D_def, ← inv_eulerFluxJacEigvecMatrix_eq hγ 0 hAdm,
    ← inv_eulerFluxJacEigvecMatrix_eq hγ 1 hAdm]

/-- Alignment of `hvEulerViscousNodeRhs2D` with `CompressibleEuler.GQL` matrices. -/
theorem hvEulerViscousNodeRhs2D_eq_GQL (γ hx hy : ℝ) (ν : ℤ → ℤ → ℝ)
    (WNode WEdgeX WEdgeY WCell : ℤ → ℤ → Fin 4 → ℝ) (i j : ℤ)
    (hAdm : finToCons (WNode i j) ∈ eulerAdmissibleSet 2) :
    hvEulerViscousNodeRhs2D γ hx hy ν WNode WEdgeX WEdgeY WCell i j = hvViscousNodeRhs2D hx hy
      (fun a b ↦ eulerFluxJacEigvecMatrix γ 0 (finToCons (WNode a b)))
      (fun a b ↦ eulerFluxJacLeftEigMatrix γ 0 (finToCons (WNode a b)))
      (fun a b ↦ eulerFluxJacEigvals γ 0 (finToCons (WNode a b)))
      (fun a b ↦ eulerFluxJacEigvecMatrix γ 1 (finToCons (WNode a b)))
      (fun a b ↦ eulerFluxJacLeftEigMatrix γ 1 (finToCons (WNode a b)))
      (fun a b ↦ eulerFluxJacEigvals γ 1 (finToCons (WNode a b)))
      ν WNode WEdgeX WEdgeY WCell i j := by
  rw [hvEulerViscousNodeRhs2D_def, hvViscousNodeRhs2D_def, hvViscousNodeRhs2D_def,
    ← hvEulerSemiNodeRhs2D_def, hvEulerSemiNodeRhs2D_eq_GQL γ hx hy WNode WEdgeX WEdgeY i j hAdm]

/-- Non-vacuity witness on a supersonic 2D state (`γ = 5 / 3`, `ρ = 1`, `v = (2, 1)`). -/
theorem eulerBridge2D_admissible_witness :
    let γ : ℝ := 5 / 3; let W := eulerState2D 1 2 1 (17 / 5)
    1 < γ ∧ finToCons W ∈ eulerAdmissibleSet 2 ∧ 0 < soundSpeed2D γ W ∧
      eulerRightEigenvectorsX2DOf γ W * Matrix.diagonal (eulerEigenvaluesX2DOf γ W) *
          eulerLeftEigenvectorsX2DOf γ W = eulerJacobianX2D γ (velocityX2D W) (velocityY2D W)
        (totalEnergy2D W + pressure2D γ W / density2D W) ∧
      eulerRightEigenvectorsY2DOf γ W * Matrix.diagonal (eulerEigenvaluesY2DOf γ W) *
          eulerLeftEigenvectorsY2DOf γ W = eulerJacobianY2D γ (velocityX2D W) (velocityY2D W)
        (totalEnergy2D W + pressure2D γ W / density2D W) := by
  intro γ W; have hγ : 1 < γ := by norm_num [γ]
  have hp : 0 < pressure2D γ W := by
    rw [pressure2D_eulerState2D_apply γ one_ne_zero]; norm_num [γ]
  have hAdm : finToCons W ∈ eulerAdmissibleSet 2 :=
    (finToCons_mem_eulerAdmissibleSet_2D_iff hγ W).mpr ⟨by simp [W], hp⟩
  exact ⟨hγ, hAdm, soundSpeed2D_pos (by norm_num [γ]) (by simp [W]) hp,
    eulerJacobianX2D_eq_char_decomp_of_admissible hγ hAdm,
    eulerJacobianY2D_eq_char_decomp_of_admissible hγ hAdm⟩

end HVEuler2D

end Papers.arxiv_2308_10357
