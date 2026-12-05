module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Dibakar Ghosh, Timoteo
   Carletti, "Global synchronization on time-varying higher-order structures", arXiv:2307.04568
   (v1), https://arxiv.org/abs/2307.04568. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2307_04568.HigherOrderLaplacian
public import Papers.arxiv_2307_04568.MasterStability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coupled Chaotic Lorenz Oscillators on Time-Varying Higher-Order Networks

Formalizes Section IV (`sec:lorenz`, Eq. (27)) of Anwar, Ghosh, and Carletti, *Global
synchronization on time-varying higher-order structures* (`arXiv:2307.04568v1`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Results
- `lorenzVectorField`, `lorenzDefaultParams`, `lorenzH1`, `lorenzH2`, `lorenzCouplingH`:
  isolated 3-dimensional Lorenz vector field and nonlinear pairwise (`y_j - y_i`) and triadic
  (`x_j^2 x_k - x_i^3`) diffusive-like coupling functions on `EuclideanSpace ℝ (Fin 3)`.
- `lorenzH_not_natural`: proof that the Lorenz higher-order coupling functions do not satisfy the
  natural coupling condition `h^{(2)}(v, v) = h^{(1)}(v)`.
- `lorenz_coupled_eq_zero`, `lorenz_coupled_eq_one`, `lorenz_coupled_eq_two`, `lorenz_sync_orbit`:
  exact componentwise expansion of the general coupled system into Eq. (27) and invariance of any
  isolated Lorenz trajectory `s(t)` as a synchronous solution.
- `lorenzVectorField_hasFDerivAt`, `lorenzH1_diagonalJacobianSum`, `lorenzH2_diagonalJacobianSum`,
  `lorenz_weightedCouplingJacobian_eq`: exact Fréchet Jacobians `J_f(s)`, `J_{h^{(1)}}`,
  `J_{h^{(2)}}(s)`, and the regular-topology weighted coupling Jacobian `J_{\hat{h}}(s)`.
- `lorenz_regularTopology_master_stability_iff`, `lorenz_transverse_modes_closed`,
  `lorenz_threeNode_transverse_eq`: reduction of the linearized coupled Lorenz dynamics on a
  regular topology (`L^{(2)} = α₂ L^{(1)}`) to the Generalized Master Stability Equation and
  explicit 3-node skew-symmetric transverse mode system.

## Source correspondence

- `CarlettiEtAl.tex`, Section IV (`sec:lorenz`), Eq. (27), in `arXiv:2307.04568v1`.
-/

namespace Papers.arxiv_2307_04568

open scoped Matrix

public section

section LorenzModel

/-- Isolated 3-dimensional Lorenz vector field
`f(x, y, z) = (a₁(y - x), x(a₃ - z) - y, xy - a₂z)` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def lorenzVectorField (a₁ a₂ a₃ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a₁ * (v 1 - v 0), v 0 * (a₃ - v 2) - v 1, v 0 * v 1 - a₂ * v 2]

@[simp]
theorem lorenzVectorField_apply_zero (a₁ a₂ a₃ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    lorenzVectorField a₁ a₂ a₃ v 0 = a₁ * (v 1 - v 0) := by
  dsimp [lorenzVectorField]

@[simp]
theorem lorenzVectorField_apply_one (a₁ a₂ a₃ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    lorenzVectorField a₁ a₂ a₃ v 1 = v 0 * (a₃ - v 2) - v 1 := by
  dsimp [lorenzVectorField]

@[simp]
theorem lorenzVectorField_apply_two (a₁ a₂ a₃ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    lorenzVectorField a₁ a₂ a₃ v 2 = v 0 * v 1 - a₂ * v 2 := by
  dsimp [lorenzVectorField]

/-- Classical chaotic Lorenz parameter triple `(a₁, a₂, a₃) = (10, 8/3, 28)` in Section IV. -/
noncomputable def lorenzDefaultParams : ℝ × ℝ × ℝ := (10, 8 / 3, 28)

@[simp]
theorem lorenzDefaultParams_eq : lorenzDefaultParams = (10, 8 / 3, 28) := by
  dsimp [lorenzDefaultParams]

/-- Isolated Lorenz vector field at the standard chaotic parameters `(10, 8/3, 28)`. -/
noncomputable def lorenzDefaultVectorField :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  lorenzVectorField lorenzDefaultParams.1 lorenzDefaultParams.2.1 lorenzDefaultParams.2.2

/-- Pairwise coupling function `h^{(1)}(v) = (0, v_y, 0)` producing diffusive `y`-coupling
`ε₁ ∑_j A^{(1)}_{ij} (y_j - y_i)` in Eq. (27). -/
noncomputable def lorenzH1 (w : Fin 1 → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, (w 0) 1, 0]

@[simp]
theorem lorenzH1_apply_zero (w : Fin 1 → EuclideanSpace ℝ (Fin 3)) :
    lorenzH1 w 0 = 0 := by
  dsimp [lorenzH1]

@[simp]
theorem lorenzH1_apply_one (w : Fin 1 → EuclideanSpace ℝ (Fin 3)) :
    lorenzH1 w 1 = (w 0) 1 := by
  dsimp [lorenzH1]

@[simp]
theorem lorenzH1_apply_two (w : Fin 1 → EuclideanSpace ℝ (Fin 3)) :
    lorenzH1 w 2 = 0 := by
  dsimp [lorenzH1]

/-- Triadic coupling function `h^{(2)}(u, v) = (u_x^2 v_x, 0, 0)` producing nonlinear
higher-order `x`-coupling `ε₂ ∑_{j,k} A^{(2)}_{ijk} (x_j^2 x_k - x_i^3)` in Eq. (27). -/
noncomputable def lorenzH2 (w : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(w 0) 0 ^ 2 * (w 1) 0, 0, 0]

@[simp]
theorem lorenzH2_apply_zero (w : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    lorenzH2 w 0 = (w 0) 0 ^ 2 * (w 1) 0 := by
  dsimp [lorenzH2]

@[simp]
theorem lorenzH2_apply_one (w : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    lorenzH2 w 1 = 0 := by
  dsimp [lorenzH2]

@[simp]
theorem lorenzH2_apply_two (w : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    lorenzH2 w 2 = 0 := by
  dsimp [lorenzH2]

/-- Combined family `(h^{(1)}, h^{(2)})` of pairwise and triadic Lorenz coupling functions. -/
noncomputable def lorenzCouplingH :
    ∀ d : Fin 2, (Fin (d.1 + 1) → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3)
  | ⟨0, _⟩ => lorenzH1
  | ⟨1, _⟩ => lorenzH2

@[simp]
theorem lorenzCouplingH_zero : lorenzCouplingH 0 = lorenzH1 := by
  dsimp [lorenzCouplingH]

@[simp]
theorem lorenzCouplingH_one : lorenzCouplingH 1 = lorenzH2 := by
  dsimp [lorenzCouplingH]

/-- Along the diagonal at `v = (0, 1, 0)`,
`h^{(1)}(v) = (0, 1, 0) ≠ (0, 0, 0) = h^{(2)}(v, v)`. -/
theorem lorenzH1_ne_lorenzH2_on_diag :
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    lorenzH1 (fun _ ↦ v) ≠ lorenzH2 (fun _ ↦ v) := by
  intro v h
  have h1 := congr_arg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) h
  simp [v] at h1

/-- The Lorenz coupling functions `(h^{(1)}, h^{(2)})` do not satisfy the natural coupling
condition `h^{(d)}(v, ..., v) = h₁(v)` (necessitating the regular-topology reduction). -/
theorem lorenzH_not_natural :
    ¬ ∃ h₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsNaturalCoupling lorenzCouplingH h₁ := by
  rintro ⟨h₁, hnat⟩
  rw [isNaturalCoupling_iff] at hnat
  have h0 := hnat 0 (WithLp.toLp 2 ![0, 1, 0])
  have h1 := hnat 1 (WithLp.toLp 2 ![0, 1, 0])
  simp only [lorenzCouplingH_zero, lorenzCouplingH_one] at h0 h1
  exact lorenzH1_ne_lorenzH2_on_diag (h0.trans h1.symm)

end LorenzModel

section CoupledLorenzDynamics

/-- Pairwise and triadic interaction tensor family `(A^{(1)}, A^{(2)})` for `D = 2`. -/
def lorenzHypergraphTensors {n : ℕ} (A₁ : SymmetricHigherOrderTensor n 1)
    (A₂ : SymmetricHigherOrderTensor n 2) :
    ∀ d : Fin 2, SymmetricHigherOrderTensor n (d.1 + 1)
  | ⟨0, _⟩ => A₁
  | ⟨1, _⟩ => A₂

@[simp]
theorem lorenzHypergraphTensors_zero {n : ℕ} (A₁ : SymmetricHigherOrderTensor n 1)
    (A₂ : SymmetricHigherOrderTensor n 2) :
    lorenzHypergraphTensors A₁ A₂ 0 = A₁ := by
  dsimp [lorenzHypergraphTensors]

@[simp]
theorem lorenzHypergraphTensors_one {n : ℕ} (A₁ : SymmetricHigherOrderTensor n 1)
    (A₂ : SymmetricHigherOrderTensor n 2) :
    lorenzHypergraphTensors A₁ A₂ 1 = A₂ := by
  dsimp [lorenzHypergraphTensors]

/-- Full coupled Lorenz vector field on `n` nodes with coupling strengths `q = (ε₁, ε₂)` and
diffusive-like interactions `diffusiveCoupling lorenzH1`, `diffusiveCoupling lorenzH2`. -/
noncomputable def lorenzCoupledField {n : ℕ} (a₁ a₂ a₃ ε₁ ε₂ : ℝ)
    (A₁ : SymmetricHigherOrderTensor n 1) (A₂ : SymmetricHigherOrderTensor n 2) :
    (Fin n → EuclideanSpace ℝ (Fin 3)) → (Fin n → EuclideanSpace ℝ (Fin 3)) :=
  coupledVectorField (lorenzVectorField a₁ a₂ a₃) ![ε₁, ε₂]
    (lorenzHypergraphTensors A₁ A₂) (fun d ↦ diffusiveCoupling (lorenzCouplingH d))

private theorem euclideanSpace_sum_apply {ι : Type*} [Fintype ι]
    (f : ι → EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    (∑ w : ι, f w) k = ∑ w : ι, f w k := by
  classical
  refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
  simp [Finset.sum_insert ha, ih]

private theorem fin2_sum_eq_sum_sum {n : ℕ} (F : Fin n → Fin n → ℝ) :
    (∑ w : Fin 2 → Fin n, F (w 0) (w 1)) = ∑ j : Fin n, ∑ k : Fin n, F j k := by
  let e : (Fin 2 → Fin n) ≃ Fin n × Fin n :=
    { toFun := fun w ↦ (w 0, w 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun w ↦ by
        funext r
        fin_cases r <;> rfl
      right_inv := fun ⟨j, k⟩ ↦ rfl }
  rw [Fintype.sum_equiv e (fun w : Fin 2 → Fin n ↦ F (w 0) (w 1))
      (fun p : Fin n × Fin n ↦ F p.1 p.2) (fun _ ↦ rfl),
    Fintype.sum_prod_type]

private theorem lorenzCoupledField_apply_coord {n : ℕ} (a₁ a₂ a₃ ε₁ ε₂ : ℝ)
    (A₁ : SymmetricHigherOrderTensor n 1) (A₂ : SymmetricHigherOrderTensor n 2)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (r : Fin 3) :
    lorenzCoupledField a₁ a₂ a₃ ε₁ ε₂ A₁ A₂ x i r =
      lorenzVectorField a₁ a₂ a₃ (x i) r +
        (ε₁ * ∑ w : Fin 1 → Fin n,
            A₁ (Fin.cons i w) *
              (lorenzH1 (Fin.tail fun u ↦ x (Fin.cons (α := fun _ ↦ Fin n) i w u)) r -
                lorenzH1 (fun _ ↦ x i) r) +
          ε₂ * ∑ w : Fin 2 → Fin n,
            A₂ (Fin.cons i w) *
              (lorenzH2 (Fin.tail fun u ↦ x (Fin.cons (α := fun _ ↦ Fin n) i w u)) r -
                lorenzH2 (fun _ ↦ x i) r)) := by
  simp only [lorenzCoupledField, coupledVectorField_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    lorenzHypergraphTensors_zero, lorenzHypergraphTensors_one,
    lorenzCouplingH_zero, lorenzCouplingH_one, diffusiveCoupling_apply,
    PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, euclideanSpace_sum_apply,
    Fin.cons_zero, smul_eq_mul]
  rfl

/-- First coordinate (`dx_i/dt`) of the coupled Lorenz system (Eq. (27), line 1):
`a₁ (y_i - x_i) + ε₂ ∑_{j,k} A^{(2)}_{ijk} (x_j^2 x_k - x_i^3)`. -/
theorem lorenz_coupled_eq_zero {n : ℕ} (a₁ a₂ a₃ ε₁ ε₂ : ℝ)
    (A₁ : SymmetricHigherOrderTensor n 1) (A₂ : SymmetricHigherOrderTensor n 2)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    lorenzCoupledField a₁ a₂ a₃ ε₁ ε₂ A₁ A₂ x i 0 =
      a₁ * (x i 1 - x i 0) +
        ε₂ * ∑ j : Fin n, ∑ k : Fin n, A₂ ![i, j, k] * (x j 0 ^ 2 * x k 0 - x i 0 ^ 3) := by
  rw [lorenzCoupledField_apply_coord]
  simp only [lorenzVectorField_apply_zero, lorenzH1_apply_zero, lorenzH2_apply_zero,
    sub_self, mul_zero, Finset.sum_const_zero, zero_add, add_right_inj]
  congr 1
  have hcons2 : ∀ w : Fin 2 → Fin n, Fin.cons i w = ![i, w 0, w 1] := by
    intro w
    funext r
    fin_cases r <;> rfl
  refine Eq.trans ?_
    (fin2_sum_eq_sum_sum fun j k ↦ A₂ ![i, j, k] * (x j 0 ^ 2 * x k 0 - x i 0 ^ 3))
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hcons2 w]
  change A₂ ![i, w 0, w 1] * ((x (w 0)) 0 ^ 2 * (x (w 1)) 0 - (x i) 0 ^ 2 * (x i) 0) = _
  ring

/-- Second coordinate (`dy_i/dt`) of the coupled Lorenz system (Eq. (27), line 2):
`x_i (a₃ - z_i) - y_i + ε₁ ∑_j A^{(1)}_{ij} (y_j - y_i)`. -/
theorem lorenz_coupled_eq_one {n : ℕ} (a₁ a₂ a₃ ε₁ ε₂ : ℝ)
    (A₁ : SymmetricHigherOrderTensor n 1) (A₂ : SymmetricHigherOrderTensor n 2)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    lorenzCoupledField a₁ a₂ a₃ ε₁ ε₂ A₁ A₂ x i 1 =
      x i 0 * (a₃ - x i 2) - x i 1 +
        ε₁ * ∑ j : Fin n, A₁ ![i, j] * (x j 1 - x i 1) := by
  rw [lorenzCoupledField_apply_coord]
  simp only [lorenzVectorField_apply_one, lorenzH1_apply_one, lorenzH2_apply_one,
    sub_self, mul_zero, Finset.sum_const_zero, add_zero, add_right_inj]
  congr 1
  let e : (Fin 1 → Fin n) ≃ Fin n :=
    { toFun := fun w ↦ w 0
      invFun := fun j ↦ ![j]
      left_inv := fun w ↦ by
        funext r
        fin_cases r
        rfl
      right_inv := fun _ ↦ rfl }
  refine Fintype.sum_equiv e
      (fun w : Fin 1 → Fin n ↦
        A₁ (Fin.cons i w) *
          ((Fin.tail (fun r ↦ x (Fin.cons (α := fun _ ↦ Fin n) i w r)) 0) 1 - (x i) 1))
      (fun j : Fin n ↦ A₁ ![i, j] * (x j 1 - x i 1)) fun w ↦ ?_
  have hcons1 : Fin.cons i w = ![i, w 0] := by
    funext r
    fin_cases r <;> rfl
  rw [hcons1]
  rfl

/-- Third coordinate (`dz_i/dt`) of the coupled Lorenz system (Eq. (27), line 3):
`x_i y_i - a₂ z_i`. -/
theorem lorenz_coupled_eq_two {n : ℕ} (a₁ a₂ a₃ ε₁ ε₂ : ℝ)
    (A₁ : SymmetricHigherOrderTensor n 1) (A₂ : SymmetricHigherOrderTensor n 2)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    lorenzCoupledField a₁ a₂ a₃ ε₁ ε₂ A₁ A₂ x i 2 =
      x i 0 * x i 1 - a₂ * x i 2 := by
  rw [lorenzCoupledField_apply_coord]
  simp only [lorenzVectorField_apply_two, lorenzH1_apply_two, lorenzH2_apply_two,
    sub_self, mul_zero, Finset.sum_const_zero, add_zero]

/-- Any trajectory `s : ℝ → EuclideanSpace ℝ (Fin 3)` solving the isolated Lorenz ODE
`ds/dt = f(s)` solves the full time-varying coupled Lorenz system Eq. (27) synchronously. -/
theorem lorenz_sync_orbit {n : ℕ} {a₁ a₂ a₃ ε₁ ε₂ : ℝ}
    {A₁ : ℝ → SymmetricHigherOrderTensor n 1} {A₂ : ℝ → SymmetricHigherOrderTensor n 2}
    {s : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hs : HasDerivAt s (lorenzVectorField a₁ a₂ a₃ (s t)) t) (i : Fin n) :
    HasDerivAt (fun τ ↦ s τ)
      (lorenzCoupledField a₁ a₂ a₃ ε₁ ε₂ (A₁ t) (A₂ t) (fun _ ↦ s t) i) t := by
  rw [lorenzCoupledField]
  exact sync_orbit_solves_coupledODE (q := ![ε₁, ε₂])
    (A := fun τ ↦ lorenzHypergraphTensors (A₁ τ) (A₂ τ))
    (fun d ↦ diffusiveCoupling_isNonInvasive (lorenzCouplingH d)) hs i

end CoupledLorenzDynamics

section LorenzMasterStability

/-- `3 × 3` Jacobian matrix `J_f(s)` of the isolated Lorenz vector field evaluated at
`s = (s_x, s_y, s_z)`: rows `(-a₁, a₁, 0)`, `(a₃ - s_z, -1, -s_x)`, `(s_y, s_x, -a₂)`. -/
def lorenzJacobianMatrix (a₁ a₂ a₃ : ℝ) (s : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c : Fin 3 ↦
    match r.1, c.1 with
    | 0, 0 => -a₁
    | 0, 1 => a₁
    | 0, _ => 0
    | 1, 0 => a₃ - s 2
    | 1, 1 => -1
    | 1, 2 => -s 0
    | 2, 0 => s 1
    | 2, 1 => s 0
    | _, _ => -a₂

/-- Continuous linear Jacobian `J_f(s) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)`
of the isolated Lorenz vector field. -/
noncomputable def lorenzJacobian (a₁ a₂ a₃ : ℝ) (s : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (lorenzJacobianMatrix a₁ a₂ a₃ s)

private theorem toEuclideanCLM_apply_coord (M : Matrix (Fin 3) (Fin 3) ℝ)
    (dv : EuclideanSpace ℝ (Fin 3)) (r : Fin 3) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) M dv r = (M *ᵥ dv.ofLp) r := by
  have h := Matrix.toEuclideanCLM_toLp (n := Fin 3) (𝕜 := ℝ) M dv.ofLp
  rw [WithLp.toLp_ofLp] at h
  exact congr_arg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u r) h

@[simp]
theorem lorenzJacobian_apply_zero (a₁ a₂ a₃ : ℝ) (s dv : EuclideanSpace ℝ (Fin 3)) :
    lorenzJacobian a₁ a₂ a₃ s dv 0 = a₁ * (dv 1 - dv 0) := by
  rw [lorenzJacobian, toEuclideanCLM_apply_coord]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, lorenzJacobianMatrix, Matrix.of_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

@[simp]
theorem lorenzJacobian_apply_one (a₁ a₂ a₃ : ℝ) (s dv : EuclideanSpace ℝ (Fin 3)) :
    lorenzJacobian a₁ a₂ a₃ s dv 1 = (a₃ - s 2) * dv 0 - dv 1 - s 0 * dv 2 := by
  rw [lorenzJacobian, toEuclideanCLM_apply_coord]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, lorenzJacobianMatrix, Matrix.of_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

@[simp]
theorem lorenzJacobian_apply_two (a₁ a₂ a₃ : ℝ) (s dv : EuclideanSpace ℝ (Fin 3)) :
    lorenzJacobian a₁ a₂ a₃ s dv 2 = s 1 * dv 0 + s 0 * dv 1 - a₂ * dv 2 := by
  rw [lorenzJacobian, toEuclideanCLM_apply_coord]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, lorenzJacobianMatrix, Matrix.of_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- Exact Fréchet derivative
`HasFDerivAt (lorenzVectorField a₁ a₂ a₃) (lorenzJacobian a₁ a₂ a₃ s) s`. -/
theorem lorenzVectorField_hasFDerivAt (a₁ a₂ a₃ : ℝ) (s : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (lorenzVectorField a₁ a₂ a₃) (lorenzJacobian a₁ a₂ a₃ s) s := by
  let g : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ := fun v ↦
    ![a₁ * (v 1 - v 0), v 0 * (a₃ - v 2) - v 1, v 0 * v 1 - a₂ * v 2]
  have hg₀ : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ fun i : Fin 3 ↦ g v i)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
            (lorenzJacobian a₁ a₂ a₃ s))) s := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · dsimp [g]
      have hd := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := s)).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := s))).const_mul a₁
      refine hd.congr_fderiv ?_
      ext dv
      simp
    · dsimp [g]
      have hsub : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ a₃ - v 2)
          (-(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) s :=
        ((hasFDerivAt_const a₃ s).sub
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := s))).congr_fderiv
          (zero_sub _)
      have hd := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := s)).mul hsub).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := s))
      refine hd.congr_fderiv ?_
      ext dv
      simp
      ring
    · dsimp [g]
      have hd := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := s)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := s))).sub
        (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := s)).const_mul a₂)
      refine hd.congr_fderiv ?_
      ext dv
      simp
      ring
  have hg : HasFDerivAt g
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
        (lorenzJacobian a₁ a₂ a₃ s)) s :=
    hg₀.congr_fderiv (by ext dv i; simp)
  have hcomp := (PiLp.hasFDerivAt_toLp (p := 2) (𝕜 := ℝ) (g s)).comp s hg
  have hfn : WithLp.toLp 2 ∘ g = lorenzVectorField a₁ a₂ a₃ := by
    ext v i
    fin_cases i <;> simp [g]
  have hlin : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
        (lorenzJacobian a₁ a₂ a₃ s)) =
      lorenzJacobian a₁ a₂ a₃ s := by
    ext dv i
    simp
  rwa [hfn, hlin] at hcomp

/-- Fréchet derivative of `lorenzH1` at any point. -/
noncomputable def lorenzH1Jacobian :
    (Fin 1 → EuclideanSpace ℝ (Fin 3)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun r : Fin 3 ↦
      match r.1 with
      | 1 => (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 3)) 0)
      | _ => 0)

@[simp]
theorem lorenzH1Jacobian_apply_zero (dw : Fin 1 → EuclideanSpace ℝ (Fin 3)) :
    lorenzH1Jacobian dw 0 = 0 := by
  simp [lorenzH1Jacobian]

@[simp]
theorem lorenzH1Jacobian_apply_one (dw : Fin 1 → EuclideanSpace ℝ (Fin 3)) :
    lorenzH1Jacobian dw 1 = (dw 0) 1 := by
  simp [lorenzH1Jacobian]

@[simp]
theorem lorenzH1Jacobian_apply_two (dw : Fin 1 → EuclideanSpace ℝ (Fin 3)) :
    lorenzH1Jacobian dw 2 = 0 := by
  simp [lorenzH1Jacobian]

/-- Exact Fréchet derivative of `lorenzH1`. -/
theorem lorenzH1_hasFDerivAt (w : Fin 1 → EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt lorenzH1 lorenzH1Jacobian w := by
  let g : (Fin 1 → EuclideanSpace ℝ (Fin 3)) → Fin 3 → ℝ := fun u ↦ ![0, (u 0) 1, 0]
  have hg : HasFDerivAt g
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
        lorenzH1Jacobian) w := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hasFDerivAt_const (0 : ℝ) w
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 3)) 0)).hasFDerivAt
    · exact hasFDerivAt_const (0 : ℝ) w
  have hcomp := (PiLp.hasFDerivAt_toLp (p := 2) (𝕜 := ℝ) (g w)).comp w hg
  have hfn : WithLp.toLp 2 ∘ g = lorenzH1 := by
    ext u i
    fin_cases i <;> simp [g]
  have hlin : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
        lorenzH1Jacobian) =
      lorenzH1Jacobian := by
    ext dw i
    simp
  rwa [hfn, hlin] at hcomp

/-- Diagonal Jacobian sum `J_{h^{(1)}} = diag(0, 1, 0)` of the pairwise Lorenz coupling. -/
theorem lorenzH1_diagonalJacobianSum :
    diagonalJacobianSum lorenzH1Jacobian =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.of fun r c : Fin 3 ↦ if r = c then (![(0 : ℝ), 1, 0] r) else 0) := by
  ext dv i
  rw [toEuclideanCLM_apply_coord]
  fin_cases i <;>
    simp [diagonalJacobianSum_apply, Matrix.mulVec, dotProduct]

/-- Fréchet derivative of `lorenzH2` along the synchronous state `(s, s)`, mapping `(dw₀, dw₁)` to
`(2 s_x^2 dw_{0,x} + s_x^2 dw_{1,x}, 0, 0)`. -/
noncomputable def lorenzH2Jacobian (s : EuclideanSpace ℝ (Fin 3)) :
    (Fin 2 → EuclideanSpace ℝ (Fin 3)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun r : Fin 3 ↦
      match r.1 with
      | 0 => (2 * s 0 ^ 2) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
            (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) 0)) +
          (s 0 ^ 2) •
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
              (ContinuousLinearMap.proj (R := ℝ)
                (φ := fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) 1))
      | _ => 0)

@[simp]
theorem lorenzH2Jacobian_apply_zero (s : EuclideanSpace ℝ (Fin 3))
    (dw : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    lorenzH2Jacobian s dw 0 = 2 * s 0 ^ 2 * (dw 0) 0 + s 0 ^ 2 * (dw 1) 0 := by
  simp [lorenzH2Jacobian]

@[simp]
theorem lorenzH2Jacobian_apply_one (s : EuclideanSpace ℝ (Fin 3))
    (dw : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    lorenzH2Jacobian s dw 1 = 0 := by
  simp [lorenzH2Jacobian]

@[simp]
theorem lorenzH2Jacobian_apply_two (s : EuclideanSpace ℝ (Fin 3))
    (dw : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    lorenzH2Jacobian s dw 2 = 0 := by
  simp [lorenzH2Jacobian]

/-- Exact Fréchet derivative of `lorenzH2` at `(s, s)`. -/
theorem lorenzH2_hasFDerivAt (s : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt lorenzH2 (lorenzH2Jacobian s) (fun _ ↦ s) := by
  let g : (Fin 2 → EuclideanSpace ℝ (Fin 3)) → Fin 3 → ℝ :=
    fun w ↦ ![(w 0) 0 ^ 2 * (w 1) 0, 0, 0]
  have hg : HasFDerivAt g
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
        (lorenzH2Jacobian s)) (fun _ ↦ s) := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · let p0 : (Fin 2 → EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) 0)
      let p1 : (Fin 2 → EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) 1)
      have hcoord : (fun w : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦ g w 0) =
          fun w ↦ p0 w * p0 w * p1 w := by
        funext w
        simp [g, p0, p1, pow_two]
      change HasFDerivAt (fun w : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦ g w 0) _ _
      rw [hcoord]
      have hprod := ((p0.hasFDerivAt (x := fun _ ↦ s)).mul
        (p0.hasFDerivAt (x := fun _ ↦ s))).mul (p1.hasFDerivAt (x := fun _ ↦ s))
      refine hprod.congr_fderiv ?_
      ext dw
      simp [p0, p1]
      ring
    · exact hasFDerivAt_const (0 : ℝ) (fun _ ↦ s)
    · exact hasFDerivAt_const (0 : ℝ) (fun _ ↦ s)
  have hcomp := (PiLp.hasFDerivAt_toLp (p := 2) (𝕜 := ℝ) (g (fun _ ↦ s))).comp (fun _ ↦ s) hg
  have hfn : WithLp.toLp 2 ∘ g = lorenzH2 := by
    ext u i
    fin_cases i <;> simp [g]
  have hlin : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
        (lorenzH2Jacobian s)) =
      lorenzH2Jacobian s := by
    ext dw i
    simp
  rwa [hfn, hlin] at hcomp

/-- Diagonal Jacobian sum `J_{h^{(2)}}(s) = diag(3 s_x^2, 0, 0)` of the triadic Lorenz coupling
(since `2 s_x^2 + s_x^2 = 3 s_x^2`). -/
theorem lorenzH2_diagonalJacobianSum (s : EuclideanSpace ℝ (Fin 3)) :
    diagonalJacobianSum (lorenzH2Jacobian s) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.of fun r c : Fin 3 ↦ if r = c then (![3 * s 0 ^ 2, 0, 0] r) else 0) := by
  ext dv i
  rw [toEuclideanCLM_apply_coord]
  fin_cases i
  · simp [diagonalJacobianSum_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
    ring
  · simp [diagonalJacobianSum_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  · simp [diagonalJacobianSum_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct]

/-- Diagonal `3 × 3` matrix `diag(3 α₂ ε₂ s_x^2, ε₁, 0)` representing the weighted coupling
Jacobian `J_{\hat{h}}(s) = ε₁ J_{h^{(1)}} + ε₂ α₂ J_{h^{(2)}}(s)` for a regular topology
`L^{(2)} = α₂ L^{(1)}`. -/
def lorenzWeightedJacobianMatrix (ε₁ ε₂ α₂ : ℝ) (s : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c : Fin 3 ↦ if r = c then (![3 * α₂ * ε₂ * s 0 ^ 2, ε₁, 0] r) else 0

/-- Continuous linear weighted coupling Jacobian `J_{\hat{h}}(s)` on `EuclideanSpace ℝ (Fin 3)`
for the coupled Lorenz system on a regular topology `L^{(2)} = α₂ L^{(1)}`. -/
noncomputable def lorenzWeightedJacobian (ε₁ ε₂ α₂ : ℝ) (s : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (lorenzWeightedJacobianMatrix ε₁ ε₂ α₂ s)

/-- Family of Fréchet Jacobians `(J_{h^{(1)}}, J_{h^{(2)}}(s))` for `D = 2`. -/
noncomputable def lorenzCouplingJacobian (s : EuclideanSpace ℝ (Fin 3)) :
    ∀ d : Fin 2, (Fin (d.1 + 1) → EuclideanSpace ℝ (Fin 3)) →L[ℝ] EuclideanSpace ℝ (Fin 3)
  | ⟨0, _⟩ => lorenzH1Jacobian
  | ⟨1, _⟩ => lorenzH2Jacobian s

@[simp]
theorem lorenzCouplingJacobian_zero (s : EuclideanSpace ℝ (Fin 3)) :
    lorenzCouplingJacobian s 0 = lorenzH1Jacobian := by
  dsimp [lorenzCouplingJacobian]

@[simp]
theorem lorenzCouplingJacobian_one (s : EuclideanSpace ℝ (Fin 3)) :
    lorenzCouplingJacobian s 1 = lorenzH2Jacobian s := by
  dsimp [lorenzCouplingJacobian]

/-- Exact evaluation of `weightedCouplingJacobian` for the Lorenz coupling family with
`q = (ε₁, ε₂)` and `α = (1, α₂)`: `J_{\hat{h}}(s) = diag(3 α₂ ε₂ s_x^2, ε₁, 0)`. -/
theorem lorenz_weightedCouplingJacobian_eq (ε₁ ε₂ α₂ : ℝ) (s : EuclideanSpace ℝ (Fin 3)) :
    weightedCouplingJacobian ![ε₁, ε₂] ![1, α₂] (lorenzCouplingJacobian s) =
      lorenzWeightedJacobian ε₁ ε₂ α₂ s := by
  ext dv i
  rw [lorenzWeightedJacobian, toEuclideanCLM_apply_coord]
  simp only [weightedCouplingJacobian_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one,
    lorenzCouplingJacobian_zero, lorenzCouplingJacobian_one,
    lorenzH1_diagonalJacobianSum, lorenzH2_diagonalJacobianSum, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, toEuclideanCLM_apply_coord, lorenzWeightedJacobianMatrix]
  fin_cases i
  · simp [Matrix.mulVec, dotProduct]
    ring
  · simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct]

/-- **Regular-topology Generalized Master Stability Equation for coupled Lorenz oscillators**
(Section IV): when `L^{(2)}(t) = α₂ L^{(1)}(t)` and `B` is a `TimeVaryingEigenbasis` of
`L^{(1)}(t)`, linearizing `lorenzCoupledField` around `s` in modal coordinates `δxHat` is
equivalent to
`d(δxHat_β)/dt = ∑ γ, c_{βγ}(t) δxHat_γ + [J_f(s) + μ^{(β)}(t) J_{\hat{h}}(s)] δxHat_β`. -/
theorem lorenz_regularTopology_master_stability_iff {n : ℕ}
    (a₁ a₂ a₃ ε₁ ε₂ α₂ : ℝ)
    {A₁ : ℝ → SymmetricHigherOrderTensor (n + 1) 1}
    {A₂ : ℝ → SymmetricHigherOrderTensor (n + 1) 2}
    (B : TimeVaryingEigenbasis n)
    (hreg : ∀ t, IsRegularTopology (lorenzHypergraphTensors (A₁ t) (A₂ t)) (B.L t) ![1, α₂])
    (s : EuclideanSpace ℝ (Fin 3))
    (δxHat δxHat' : ℝ → Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (hδxHat : ∀ (t : ℝ) (α : Fin (n + 1)), HasDerivAt (fun τ ↦ δxHat τ α) (δxHat' t α) t)
    (t : ℝ) :
    (∀ i : Fin (n + 1),
      HasDerivAt (fun τ ↦ basisExpand B τ (δxHat τ) i)
        (fderiv ℝ (lorenzCoupledField a₁ a₂ a₃ ε₁ ε₂ (A₁ t) (A₂ t))
          (fun _ ↦ s) (basisExpand B t (δxHat t)) i) t) ↔
    (∀ β : Fin (n + 1),
      δxHat' t β = ∑ γ : Fin (n + 1), (connectionMatrix B t β γ) • δxHat t γ +
        (lorenzJacobian a₁ a₂ a₃ s (δxHat t β) +
          (B.eigenvalues t β) • lorenzWeightedJacobian ε₁ ε₂ α₂ s (δxHat t β))) := by
  have hdh : ∀ d : Fin 2,
      HasFDerivAt (lorenzCouplingH d) (lorenzCouplingJacobian s d) (fun _ ↦ s) := by
    intro d
    fin_cases d
    · exact lorenzH1_hasFDerivAt (fun _ ↦ s)
    · exact lorenzH2_hasFDerivAt s
  have hmse := regularTopology_master_stability_iff (q := ![ε₁, ε₂]) (α := ![1, α₂])
    B hreg (lorenzVectorField_hasFDerivAt a₁ a₂ a₃ s) hdh δxHat δxHat' hδxHat t
  rw [lorenz_weightedCouplingJacobian_eq ε₁ ε₂ α₂ s] at hmse
  exact hmse

/-- **Closure of transverse perturbation modes for coupled Lorenz oscillators**: the `n`
transverse modes `δxHat_{β.succ}` (`β : Fin n`) decouple from the synchronous mode `δxHat_0`
and satisfy the closed non-autonomous linear system governed by
`J_f(s) + μ^{(β.succ)}(t) J_{\hat{h}}(s)`. -/
theorem lorenz_transverse_modes_closed {n : ℕ}
    (a₁ a₂ a₃ ε₁ ε₂ α₂ : ℝ) (B : TimeVaryingEigenbasis n)
    (s : EuclideanSpace ℝ (Fin 3))
    (δxHat δxHat' : ℝ → Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (hmodal : ∀ (t : ℝ) (β : Fin (n + 1)),
      δxHat' t β = ∑ γ : Fin (n + 1), (connectionMatrix B t β γ) • δxHat t γ +
        (lorenzJacobian a₁ a₂ a₃ s (δxHat t β) +
          (B.eigenvalues t β) • lorenzWeightedJacobian ε₁ ε₂ α₂ s (δxHat t β)))
    (t : ℝ) (β : Fin n) :
    δxHat' t β.succ =
      ∑ γ : Fin n, (connectionMatrix B t β.succ γ.succ) • δxHat t γ.succ +
        (lorenzJacobian a₁ a₂ a₃ s (δxHat t β.succ) +
          (B.eigenvalues t β.succ) • lorenzWeightedJacobian ε₁ ε₂ α₂ s (δxHat t β.succ)) :=
  transverse_modes_closed B (lorenzJacobian a₁ a₂ a₃ s) (lorenzWeightedJacobian ε₁ ε₂ α₂ s)
    δxHat δxHat' hmodal t β

/-- `3 × 3` skew-symmetric eigenvector connection matrix `b` with rotation frequency `Ω`
considered in Section IV for the 3-node time-varying hypergraph (`b_{12} = Ω`, `b_{21} = -Ω`,
and zero first row/column). -/
def lorenzConnectionMatrix (Ω : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c : Fin 3 ↦
    match r.1, c.1 with
    | 1, 2 => Ω
    | 2, 1 => -Ω
    | _, _ => 0

theorem lorenzConnectionMatrix_skewSymmetric (Ω : ℝ) (r c : Fin 3) :
    lorenzConnectionMatrix Ω r c + lorenzConnectionMatrix Ω c r = 0 := by
  fin_cases r <;> fin_cases c <;> simp [lorenzConnectionMatrix]

theorem lorenzConnectionMatrix_zero_row (Ω : ℝ) (c : Fin 3) :
    lorenzConnectionMatrix Ω 0 c = 0 := by
  fin_cases c <;> simp [lorenzConnectionMatrix]

theorem lorenzConnectionMatrix_zero_col (Ω : ℝ) (r : Fin 3) :
    lorenzConnectionMatrix Ω r 0 = 0 := by
  fin_cases r <;> simp [lorenzConnectionMatrix]

/-- Explicit 2-mode transverse Master Stability system for the 3-node (`n = 2`) regular
hypergraph with constant connection matrix `b = lorenzConnectionMatrix Ω` (Section IV). -/
theorem lorenz_threeNode_transverse_eq (a₁ a₂ a₃ ε₁ ε₂ α₂ Ω : ℝ)
    (B : TimeVaryingEigenbasis 2)
    (hB : ∀ t : ℝ, connectionMatrix B t = lorenzConnectionMatrix Ω)
    (s : EuclideanSpace ℝ (Fin 3))
    (δxHat δxHat' : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hmodal : ∀ (t : ℝ) (β : Fin 3),
      δxHat' t β = ∑ γ : Fin 3, (connectionMatrix B t β γ) • δxHat t γ +
        (lorenzJacobian a₁ a₂ a₃ s (δxHat t β) +
          (B.eigenvalues t β) • lorenzWeightedJacobian ε₁ ε₂ α₂ s (δxHat t β)))
    (t : ℝ) :
    δxHat' t 1 =
      Ω • δxHat t 2 +
        (lorenzJacobian a₁ a₂ a₃ s (δxHat t 1) +
          (B.eigenvalues t 1) • lorenzWeightedJacobian ε₁ ε₂ α₂ s (δxHat t 1)) ∧
    δxHat' t 2 =
      (-Ω) • δxHat t 1 +
        (lorenzJacobian a₁ a₂ a₃ s (δxHat t 2) +
          (B.eigenvalues t 2) • lorenzWeightedJacobian ε₁ ε₂ α₂ s (δxHat t 2)) := by
  have h1 := lorenz_transverse_modes_closed a₁ a₂ a₃ ε₁ ε₂ α₂ B s δxHat δxHat' hmodal t 0
  have h2 := lorenz_transverse_modes_closed a₁ a₂ a₃ ε₁ ε₂ α₂ B s δxHat δxHat' hmodal t 1
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.sum_univ_two, hB t,
    lorenzConnectionMatrix, Matrix.of_apply, Fin.isValue, zero_smul, zero_add, add_zero] at h1 h2
  exact ⟨h1, h2⟩

end LorenzMasterStability

end

end Papers.arxiv_2307_04568
