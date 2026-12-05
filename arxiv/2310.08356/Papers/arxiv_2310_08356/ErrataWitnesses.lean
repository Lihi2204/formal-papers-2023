module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: I. One-dimensional case", arXiv:2310.08356,
   https://arxiv.org/abs/2310.08356v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_08356/README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2310_08356.CollisionMatrix
public import Papers.arxiv_2310_08356.TimeSpaceDiscretization
public import Papers.arxiv_2310_08356.LinearStabilityTablesOrderTwo
public import Papers.arxiv_2310_08356.LinearStabilityTablesOrderFour

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Genuine-Carrier Counterexamples for Compiled-Source Discrepancies in `arXiv:2310.08356v1`

Self-contained genuine-carrier counterexamples verifying each of the five compiled-source
discrepancies in `main6.tex` (`arXiv:2310.08356v1`) under all
standing and local hypotheses of the paper, proved under standard Lean axioms.

## Main declarations
- `erratum_example4_missing_wave_speed`: two-wave 1D compressible Euler MRT solution with `a = 2`
  satisfying the exact kinetic PDE while refuting the unscaled `-∂ₓ F₁` / `+∂ₓ F₂` transport terms.
- `erratum_example5_plus_sign_false`: subcharacteristic 1D compressible Euler flux Jacobian
  diagonalization refuting the `+ Q R² Q⁻¹` sign while confirming `m₂' - (f')² = Q (a² I - R²) Q⁻¹`.
- `erratum_corollary2_missing_inv_false`: entropy-symmetrized subcharacteristic two-wave system
  refuting similarity of `T = D (m₂' - (f')²)⁻¹` to `P^{-1/2} D A₀ P^{-1/2}` while confirming
  similarity to `P^{-1/2} (D A₀⁻¹) P^{-1/2}`.
- `erratum_fourierSymbol2Printed_false`: plane-wave mismatch, first-order consistency failure at
  `θ = 0`, and second-order deferred-correction instability at CFL `λ = 4 / 5` for
  `fourierSymbol2Printed` versus universal von Neumann stability of `fourierSymbol2` at `λ = 4 / 5`.
- `erratum_tables1_2_tol_artifacts`: unconditional instability (`λ = 0` iff stable) and explicit
  `θ = π / 2` instability refuting Table 1's `0.04` (`lobattoIIIC4`, `M = 5`, `δ_x^4`) and
  Table 2's `0.03` / `0.07` (`lobattoIIIA2`, `M = 5, 6`, `δ_x^4`).

## Source correspondence
- `main6.tex` (`arXiv:2310.08356v1`):
  - Section 3.1, Example 4 (`main6.tex:429, 442`)
  - Section 3.3, Example 5 (`main6.tex:526`)
  - Section 3.3, Proof of Corollary 2 (`main6.tex:609`)
  - Section 4.3, Fourier symbol of `δ_x^2` (`main6.tex:868`, `967`, `1125`)
  - Section 4.3.3, Tables 1–2 (`main6.tex:1080`, `1101`)

## Formalization notes
- Documents and witnesses the five compiled-source discrepancies listed above against
  `CollisionMatrix`, `TimeSpaceDiscretization`, `LinearStabilityTablesOrderTwo`, and
  `LinearStabilityTablesOrderFour`.
-/

public section

namespace Papers.arxiv_2310_08356

open scoped Matrix MatrixOrder

/-! ### Unscaled Wave-Speed Discrepancy in the Two-Wave Euler MRT Component System -/

section Example4Erratum

private lemma hasDerivAt_affine (c b x : ℝ) : HasDerivAt (fun y : ℝ ↦ c + b * y) b x := by
  simpa using ((hasDerivAt_id x).const_mul b).const_add c

/-- On the two-wave 1D compressible Euler kinetic carrier (`γ = 7 / 5`, `a = 2`) at the physical
subcharacteristic state `u₀ = ![1, 0, 5 / 2]`, a smooth distribution `F` solving the MRT kinetic
PDE at `(0, 0)` satisfies the `∓ a • ∂ₓ F_{1,2}` component equations of `twoWaveEulerMRT_equiv`
while violating the unscaled `∓ ∂ₓ F_{1,2}` equations. -/
theorem erratum_example4_missing_wave_speed :
    let γ : ℝ := 7 / 5
    let a : ℝ := 2
    let u₀ : Fin 3 → ℝ := ![1, 0, 5 / 2]
    let M : (Fin 3 → ℝ) → (Fin 2 × Fin 3 → ℝ) := twoWaveMaxwellian (eulerFlux γ) a
    let Ωtilde : Matrix (Fin 3) (Fin 3) ℝ := 1
    let ω : ℝ := 1
    let ε : ℝ := 1
    let F : ℝ → ℝ → Fin 2 × Fin 3 → ℝ := fun t x jl ↦
      match jl.1.1, jl.2.1 with
      | 0, 0 => 1 / 2 + (1 / 10 : ℝ) * (x + 2 * t)
      | 1, 0 => 1 / 2 - (1 / 10 : ℝ) * (x - 2 * t)
      | _, _ => M u₀ jl
    let F₁ : ℝ → ℝ → Fin 3 → ℝ := fun t x l ↦ F t x (0, l)
    let F₂ : ℝ → ℝ → Fin 3 → ℝ := fun t x l ↦ F t x (1, l)
    let M₁ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun w l ↦ M w (0, l)
    let M₂ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun w l ↦ M w (1, l)
    0 < a ∧ 0 < u₀ 0 ∧ 0 < eulerPressure γ u₀ ∧ nsSoundSpeed γ u₀ < a ∧
      blockProj 2 3 *ᵥ F 0 0 = u₀ ∧
      DifferentiableAt ℝ (fun s ↦ F s 0) 0 ∧ DifferentiableAt ℝ (fun y ↦ F 0 y) 0 ∧
      (deriv (fun s ↦ F s 0) 0 + kineticVelMatrix ![-a, a] 3 *ᵥ deriv (fun y ↦ F 0 y) 0 =
        (ω * ε)⁻¹ • (blockCollisionMatrix 2 Ωtilde *ᵥ (M (blockProj 2 3 *ᵥ F 0 0) - F 0 0))) ∧
      (deriv (fun s ↦ F₁ s 0) 0 - a • deriv (fun y ↦ F₁ 0 y) 0 =
        (ω * ε)⁻¹ • (Ωtilde *ᵥ (M₁ (F₁ 0 0 + F₂ 0 0) - F₁ 0 0))) ∧
      (deriv (fun s ↦ F₂ s 0) 0 + a • deriv (fun y ↦ F₂ 0 y) 0 =
        (ω * ε)⁻¹ • (Ωtilde *ᵥ (M₂ (F₁ 0 0 + F₂ 0 0) - F₂ 0 0))) ∧
      (fun l ↦ (kineticVelMatrix ![-a, a] 3 *ᵥ deriv (fun y ↦ F 0 y) 0) (0, l)) =
        -(a • deriv (fun y ↦ F₁ 0 y) 0) ∧
      -(a • deriv (fun y ↦ F₁ 0 y) 0) ≠ -deriv (fun y ↦ F₁ 0 y) 0 ∧
      a • deriv (fun y ↦ F₂ 0 y) 0 ≠ deriv (fun y ↦ F₂ 0 y) 0 ∧
      deriv (fun s ↦ F₁ s 0) 0 - deriv (fun y ↦ F₁ 0 y) 0 ≠
        (ω * ε)⁻¹ • (Ωtilde *ᵥ (M₁ (F₁ 0 0 + F₂ 0 0) - F₁ 0 0)) ∧
      deriv (fun s ↦ F₂ s 0) 0 + deriv (fun y ↦ F₂ 0 y) 0 ≠
        (ω * ε)⁻¹ • (Ωtilde *ᵥ (M₂ (F₁ 0 0 + F₂ 0 0) - F₂ 0 0)) := by
  intro γ a u₀ M Ωtilde ω ε F F₁ F₂ M₁ M₂
  have hP : eulerPressure γ u₀ = 1 := by
    simp only [eulerPressure_def, γ, u₀, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hc : nsSoundSpeed γ u₀ < a := by
    rw [nsSoundSpeed_def, hP]; simp only [γ, a, u₀, Matrix.cons_val_zero]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hF00 : F 0 0 = M u₀ := by
    ext ⟨r, l⟩; fin_cases r <;> fin_cases l <;>
      norm_num [F, M, twoWaveMaxwellian_zero, twoWaveMaxwellian_one, eulerFlux_zero, eulerFlux_one,
        eulerFlux_two, hP, a, u₀]
  have hproj0 : blockProj 2 3 *ᵥ F 0 0 = u₀ :=
    hF00 ▸ twoWaveEulerMaxwellian_conservation γ a u₀
  have hFt_has : HasDerivAt (fun s ↦ F s 0) (fun jl ↦ if jl.2.1 = 0 then (1 / 5 : ℝ) else 0) 0 := by
    rw [hasDerivAt_pi, Prod.forall, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    · refine ⟨?_, hasDerivAt_const 0 (M u₀ (0, 1)), hasDerivAt_const 0 (M u₀ (0, 2))⟩
      rw [show (fun s ↦ F s 0 (0, 0)) = fun s ↦ 1 / 2 + (1 / 5 : ℝ) * s by ext s; simp [F]; ring]
      exact hasDerivAt_affine _ _ _
    · refine ⟨?_, hasDerivAt_const 0 (M u₀ (1, 1)), hasDerivAt_const 0 (M u₀ (1, 2))⟩
      rw [show (fun s ↦ F s 0 (1, 0)) = fun s ↦ 1 / 2 + (1 / 5 : ℝ) * s by ext s; simp [F]; ring]
      exact hasDerivAt_affine _ _ _
  have hFx_has : HasDerivAt (fun y ↦ F 0 y)
      (fun jl ↦ match jl.1.1, jl.2.1 with | 0, 0 => 1 / 10 | 1, 0 => -(1 / 10) | _, _ => 0) 0 := by
    rw [hasDerivAt_pi, Prod.forall, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    · refine ⟨?_, hasDerivAt_const 0 (M u₀ (0, 1)), hasDerivAt_const 0 (M u₀ (0, 2))⟩
      rw [show (fun y ↦ F 0 y (0, 0)) = fun y ↦ 1 / 2 + (1 / 10 : ℝ) * y by ext y; simp [F]]
      exact hasDerivAt_affine _ _ _
    · refine ⟨?_, hasDerivAt_const 0 (M u₀ (1, 1)), hasDerivAt_const 0 (M u₀ (1, 2))⟩
      rw [show (fun y ↦ F 0 y (1, 0)) = fun y ↦ 1 / 2 + (-(1 / 10 : ℝ)) * y by
        ext y; simp [F]; ring]
      exact hasDerivAt_affine _ _ _
  have hFt : DifferentiableAt ℝ (fun s ↦ F s 0) 0 := hFt_has.differentiableAt
  have hFx : DifferentiableAt ℝ (fun y ↦ F 0 y) 0 := hFx_has.differentiableAt
  have hpde : deriv (fun s ↦ F s 0) 0 + kineticVelMatrix ![-a, a] 3 *ᵥ deriv (fun y ↦ F 0 y) 0 =
      (ω * ε)⁻¹ • (blockCollisionMatrix 2 Ωtilde *ᵥ (M (blockProj 2 3 *ᵥ F 0 0) - F 0 0)) := by
    rw [hFt_has.deriv, hFx_has.deriv, hproj0, hF00, sub_self, Matrix.mulVec_zero, smul_zero]
    ext ⟨r, l⟩; fin_cases r <;> fin_cases l <;> simp [kineticVelMatrix_mulVec, a] <;> norm_num
  have hequiv := (twoWaveEulerMRT_equiv Ωtilde (M := M) (a := a) (ω := ω) (ε := ε) hFt hFx).mp hpde
  have hF1_dt : deriv (fun s ↦ F₁ s 0) 0 = ![1 / 5, 0, 0] := by
    ext l
    rw [congrFun (HasDerivAt.deriv (hasDerivAt_pi.mpr fun j ↦ (hasDerivAt_pi.mp hFt_has) (0, j))) l]
    fin_cases l <;> simp
  have hF2_dt : deriv (fun s ↦ F₂ s 0) 0 = ![1 / 5, 0, 0] := by
    ext l
    rw [congrFun (HasDerivAt.deriv (hasDerivAt_pi.mpr fun j ↦ (hasDerivAt_pi.mp hFt_has) (1, j))) l]
    fin_cases l <;> simp
  have hF1_dx : deriv (fun y ↦ F₁ 0 y) 0 = ![1 / 10, 0, 0] := by
    ext l
    rw [congrFun (HasDerivAt.deriv (hasDerivAt_pi.mpr fun j ↦ (hasDerivAt_pi.mp hFx_has) (0, j))) l]
    fin_cases l <;> simp
  have hF2_dx : deriv (fun y ↦ F₂ 0 y) 0 = ![-(1 / 10), 0, 0] := by
    ext l
    rw [congrFun (HasDerivAt.deriv (hasDerivAt_pi.mpr fun j ↦ (hasDerivAt_pi.mp hFx_has) (1, j))) l]
    fin_cases l <;> simp
  have hsum : F₁ 0 0 + F₂ 0 0 = u₀ := by
    rw [← hproj0]; ext l; simp [blockProj_mulVec, Fin.sum_univ_two, F₁, F₂]
  have hRHS1 : (ω * ε)⁻¹ • (Ωtilde *ᵥ (M₁ (F₁ 0 0 + F₂ 0 0) - F₁ 0 0)) = 0 := by
    rw [hsum, show M₁ u₀ = F₁ 0 0 from funext fun l ↦ (congrFun hF00 (0, l)).symm, sub_self,
      Matrix.mulVec_zero, smul_zero]
  have hRHS2 : (ω * ε)⁻¹ • (Ωtilde *ᵥ (M₂ (F₁ 0 0 + F₂ 0 0) - F₂ 0 0)) = 0 := by
    rw [hsum, show M₂ u₀ = F₂ 0 0 from funext fun l ↦ (congrFun hF00 (1, l)).symm, sub_self,
      Matrix.mulVec_zero, smul_zero]
  refine ⟨by norm_num [a], by norm_num [u₀], by linarith, hc, hproj0, hFt, hFx, hpde,
    hequiv.1, hequiv.2, ?_, ?_, ?_, ?_, ?_⟩
  · ext l; rw [kineticVelMatrix_mulVec, hFx_has.deriv, hF1_dx]
    fin_cases l <;> norm_num [a]
  · intro h; have h0 := congrFun h 0; rw [hF1_dx] at h0; norm_num [a] at h0
  · intro h; have h0 := congrFun h 0; rw [hF2_dx] at h0; norm_num [a] at h0
  · rw [hF1_dt, hF1_dx, hRHS1]; intro h; have h0 := congrFun h 0; norm_num at h0
  · rw [hF2_dt, hF2_dx, hRHS2]; intro h; have h0 := congrFun h 0; norm_num at h0

end Example4Erratum

/-! ### Plus-Sign Discrepancy in the Two-Wave Diffusivity Matrix Diagonalization -/

section Example5Erratum

private lemma trace_conj_diagonal {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : IsUnit Q.det) (d : Fin p → ℝ) :
    (Q * Matrix.diagonal d * Q⁻¹).trace = ∑ i : Fin p, d i := by
  rw [Matrix.trace_mul_cycle Q (Matrix.diagonal d) Q⁻¹, Matrix.nonsing_inv_mul _ hQ,
    Matrix.one_mul, Matrix.trace_diagonal]

/-- On the subcharacteristic 1D compressible Euler state `u₁ = ![1, 1, 16 / 7]` (`γ = 7 / 5`,
eigenvalues `0, 1, 2`, kinetic speed `a = 3`), the flux Jacobian `J = eulerFluxJacobian γ u₁`
diagonalizes as `Q * diag(0, 1, 2) * Q⁻¹` with `Q.det = 10`, satisfies `m₂' - J² =
Q * diag(a² - λ_i²) * Q⁻¹`, and refutes `a² I₃ + Q * diag(λ_i²) * Q⁻¹ =
Q * diag(a² - λ_i²) * Q⁻¹`. -/
theorem erratum_example5_plus_sign_false :
    let γ : ℝ := 7 / 5
    let a : ℝ := 3
    let u₁ : Fin 3 → ℝ := ![1, 1, 16 / 7]
    let J : Matrix (Fin 3) (Fin 3) ℝ := eulerFluxJacobian γ u₁
    let lam : Fin 3 → ℝ := ![0, 1, 2]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 1
      | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 2
      | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 4
      | _, _ => 0
    let m₂' : Matrix (Fin 3) (Fin 3) ℝ :=
      ∑ i : Fin 2, (![-a, a] i) ^ 2 • twoWaveMaxwellianBlock J a i
    0 < a ∧ 0 < u₁ 0 ∧ 0 < eulerPressure γ u₁ ∧ IsUnit Q.det ∧
      (∀ i : Fin 3, |lam i| < a) ∧ J = Q * Matrix.diagonal lam * Q⁻¹ ∧
      m₂' = a ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      m₂' - J ^ 2 = Q * Matrix.diagonal (fun i ↦ a ^ 2 - lam i ^ 2) * Q⁻¹ ∧
      a ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          Q * Matrix.diagonal (fun i ↦ lam i ^ 2) * Q⁻¹ ≠
        Q * Matrix.diagonal (fun i ↦ a ^ 2 - lam i ^ 2) * Q⁻¹ ∧
      m₂' - J ^ 2 ≠
        a ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          Q * Matrix.diagonal (fun i ↦ lam i ^ 2) * Q⁻¹ := by
  intro γ a u₁ J lam Q m₂'
  have hP : 0 < eulerPressure γ u₁ := by
    simp only [eulerPressure_def, γ, u₁, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hQ : IsUnit Q.det := by rw [Matrix.det_fin_three]; norm_num [Q]
  have hsub : ∀ i : Fin 3, |lam i| < a := fun i ↦ by fin_cases i <;> norm_num [lam, a]
  have hJQ : J * Q = Q * Matrix.diagonal lam := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [J, Q, lam, γ, u₁, Matrix.mul_apply, Fin.sum_univ_three, eulerFluxJacobian_apply,
        Matrix.of_apply, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hJ : J = Q * Matrix.diagonal lam * Q⁻¹ := by
    calc J = J * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one]
      _ = (J * Q) * Q⁻¹ := (Matrix.mul_assoc J Q Q⁻¹).symm
      _ = Q * Matrix.diagonal lam * Q⁻¹ := by rw [hJQ]
  have hm₂ : m₂' = a ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    simp only [m₂', Fin.sum_univ_two, twoWaveMaxwellianBlock_zero, twoWaveMaxwellianBlock_one,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]; ring
  have hdiag : m₂' - J ^ 2 = Q * Matrix.diagonal (fun i ↦ a ^ 2 - lam i ^ 2) * Q⁻¹ := by
    rw [hm₂, hJ]; exact twoWave_diffusivityMatrix_diagonalization hQ lam a
  have hne : a ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      Q * Matrix.diagonal (fun i ↦ lam i ^ 2) * Q⁻¹ ≠
        Q * Matrix.diagonal (fun i ↦ a ^ 2 - lam i ^ 2) * Q⁻¹ := by
    intro h; have htr := congrArg Matrix.trace h
    rw [Matrix.trace_add, Matrix.trace_smul, trace_conj_diagonal hQ, trace_conj_diagonal hQ,
      Matrix.trace_one, Fintype.card_fin] at htr
    simp only [Fin.sum_univ_three, a, lam, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul] at htr
    norm_num at htr
  exact ⟨by norm_num [a], by norm_num [u₁], hP, hQ, hsub, hJ, hm₂, hdiag, hne,
    fun h ↦ hne (h.symm.trans hdiag)⟩

end Example5Erratum

/-! ### Missing-Inverse Discrepancy in the Inverse Collision Matrix Similarity -/

section Corollary2Erratum

private lemma diagonal_const_fin2 (c : ℝ) :
    Matrix.diagonal ![c, c] = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma inv_smul_one_fin2 {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul])

/-- On an entropy-symmetrized bidirectional two-wave system (`p = 2`, `a = 5`, `A₀ = diag(4, 4)`,
`J = diag(3, -3)`, `D = diag(16, 32)`), all hypotheses of
`inv_collisionMatrix_similarity_and_spectrum` hold simultaneously, yet
`T = D * (m₂' - J²)⁻¹ = diag(1, 2)` has trace `3` and spectrum `{1, 2}` whereas
`(CFC.sqrt P)⁻¹ * D * A₀ * (CFC.sqrt P)⁻¹ = diag(16, 32)` has trace `48` and spectrum `{16, 32}`,
refuting similarity when `A₀⁻¹` is replaced by `A₀`. -/
theorem erratum_corollary2_missing_inv_false :
    let a : ℝ := 5
    let vel : Fin 2 → ℝ := ![-a, a]
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 4]
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, -3]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![16, 32]
    let M' : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := twoWaveMaxwellianBlock J a
    let m₂' : Matrix (Fin 2) (Fin 2) ℝ := ∑ i : Fin 2, (vel i) ^ 2 • M' i
    let P : Matrix (Fin 2) (Fin 2) ℝ := (m₂' - J ^ 2) * A₀⁻¹
    let T : Matrix (Fin 2) (Fin 2) ℝ := D * (m₂' - J ^ 2)⁻¹
    let R : Matrix (Fin 2) (Fin 2) ℝ := CFC.sqrt P
    0 < a ∧ A₀ ≠ 1 ∧ J ≠ 0 ∧ A₀.PosDef ∧ (A₀ * J).IsSymm ∧
      (∀ i : Fin 2, (A₀ * M' i).PosDef) ∧ ∑ i : Fin 2, M' i = 1 ∧
      matrixSpectralRadius J < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |vel i|) ∧
      (D * A₀⁻¹).IsSymm ∧ (D * A₀⁻¹).PosDef ∧
      R⁻¹ * T * R = R⁻¹ * (D * A₀⁻¹) * R⁻¹ ∧
      T.trace ≠ (R⁻¹ * D * A₀ * R⁻¹).trace ∧
      spectrum ℝ T ≠ spectrum ℝ (R⁻¹ * D * A₀ * R⁻¹) ∧
      ¬ (∃ S : (Matrix (Fin 2) (Fin 2) ℝ)ˣ,
          T = Units.val S * (R⁻¹ * D * A₀ * R⁻¹) * Units.val S⁻¹) := by
  intro a vel A₀ J D M' m₂' P T R
  have ha : 0 < a := by norm_num [a]
  have hA₀_smul : A₀ = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := diagonal_const_fin2 4
  have hA₀_ne : A₀ ≠ 1 := fun h ↦ by have h0 := congrFun (congrFun h 0) 0; simp [A₀] at h0
  have hJ_ne : J ≠ 0 := fun h ↦ by have h0 := congrFun (congrFun h 0) 0; simp [J] at h0
  have hA₀_pd : A₀.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hAJ_symm : (A₀ * J).IsSymm := by
    rw [Matrix.diagonal_mul_diagonal]; exact Matrix.isSymm_diagonal _
  have hM'_pd : ∀ i : Fin 2, (A₀ * M' i).PosDef := by
    rw [Fin.forall_fin_two]; constructor
    · rw [show A₀ * M' 0 = Matrix.diagonal ![4 / 5, 16 / 5] by
        ext r s; fin_cases r <;> fin_cases s <;>
          simp [A₀, M', J, a, twoWaveMaxwellianBlock_zero] <;> norm_num]
      exact Matrix.posDef_diagonal_iff.mpr fun j ↦ by fin_cases j <;> norm_num
    · rw [show A₀ * M' 1 = Matrix.diagonal ![16 / 5, 4 / 5] by
        ext r s; fin_cases r <;> fin_cases s <;>
          simp [A₀, M', J, a, twoWaveMaxwellianBlock_one] <;> norm_num]
      exact Matrix.posDef_diagonal_iff.mpr fun j ↦ by fin_cases j <;> norm_num
  have hM'_sum : ∑ i : Fin 2, M' i = 1 := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [M', J, a, Fin.sum_univ_two, twoWaveMaxwellianBlock_zero, twoWaveMaxwellianBlock_one] <;>
      norm_num
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |vel i|) = a := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num [vel, a])
    have h1 := Finset.inf'_le (fun i : Fin 2 ↦ |vel i|) (Finset.mem_univ 1)
    norm_num [vel, a] at h1 ⊢
  have hsub : matrixSpectralRadius J <
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |vel i|) := by
    rw [hinf]; exact (twoWaveMaxwellianBlock_monotone_iff ha hA₀_pd hAJ_symm).mp hM'_pd
  have hA₀_inv : A₀⁻¹ = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hA₀_smul, inv_smul_one_fin2 (by norm_num)]; norm_num
  have hDA₀_eq : D * A₀⁻¹ = Matrix.diagonal ![4, 8] := by
    rw [hA₀_inv]; ext r s; fin_cases r <;> fin_cases s <;> simp [D] <;> norm_num
  have hDA₀_symm : (D * A₀⁻¹).IsSymm := by rw [hDA₀_eq]; exact Matrix.isSymm_diagonal _
  have hDA₀_pd : (D * A₀⁻¹).PosDef := by
    rw [hDA₀_eq, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hsim := (inv_collisionMatrix_similarity_and_spectrum hA₀_pd hAJ_symm hM'_pd hM'_sum
    hsub hDA₀_pd.posSemidef).2.2.1
  have hm₂_sub : m₂' - J ^ 2 = (16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [m₂', vel, M', J, a, Fin.sum_univ_two, twoWaveMaxwellianBlock_zero,
        twoWaveMaxwellianBlock_one, pow_two] <;> norm_num
  have hT_eq : T = Matrix.diagonal ![1, 2] := by
    dsimp only [T]; rw [hm₂_sub, inv_smul_one_fin2 (by norm_num)]
    ext r s; fin_cases r <;> fin_cases s <;> norm_num [D]
  have h2_nonneg : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ (2 : ℝ) • 1 := by
    rw [← diagonal_const_fin2 2]
    exact (Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num).posSemidef.nonneg
  have hR_inv : R⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hP_eq : P = ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((2 : ℝ) • 1) := by
      dsimp only [P]
      rw [hm₂_sub, hA₀_inv, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, smul_smul]
      norm_num
    have hR_eq : R = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp only [R]; rw [hP_eq]; exact CFC.sqrt_mul_self _ h2_nonneg
    rw [hR_eq, inv_smul_one_fin2 (by norm_num)]; norm_num
  have hB_err : R⁻¹ * D * A₀ * R⁻¹ = Matrix.diagonal ![16, 32] := by
    rw [hR_inv, hA₀_smul]; ext r s; fin_cases r <;> fin_cases s <;> simp [D] <;> norm_num
  have htr_ne : T.trace ≠ (R⁻¹ * D * A₀ * R⁻¹).trace := by
    rw [hT_eq, hB_err, Matrix.trace_diagonal, Matrix.trace_diagonal]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hspec_ne : spectrum ℝ T ≠ spectrum ℝ (R⁻¹ * D * A₀ * R⁻¹) := by
    rw [hT_eq, hB_err, spectrum_diagonal, spectrum_diagonal]; intro h
    have hmem : (1 : ℝ) ∈ Set.range (![16, 32] : Fin 2 → ℝ) := h ▸ ⟨0, rfl⟩
    rcases hmem with ⟨i, hi⟩; fin_cases i <;> norm_num at hi
  exact ⟨ha, hA₀_ne, hJ_ne, hA₀_pd, hAJ_symm, hM'_pd, hM'_sum, hsub, hDA₀_symm, hDA₀_pd,
    hsim, htr_ne, hspec_ne,
    fun ⟨S, hS⟩ ↦ hspec_ne (hS ▸ spectrum.units_conjugate (R := ℝ) (u := S))⟩

end Corollary2Erratum

/-! ### Printed Second-Order Fourier Symbol Discrepancy -/

section FourierSymbolErratum

private lemma hasDerivAt_cexp_const_mul (c : ℂ) :
    HasDerivAt (fun θ : ℝ ↦ Complex.exp (c * (θ : ℂ))) c 0 := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)).const_mul c).cexp

private lemma exp_I_mul_eq (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma exp_neg_I_mul_eq (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma exp_two_I_mul_eq (θ : ℝ) :
    Complex.exp (2 * Complex.I * (θ : ℂ)) =
      ((Real.cos θ ^ 2 - Real.sin θ ^ 2 : ℝ) : ℂ) +
        ((2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) * Complex.I := by
  rw [show 2 * Complex.I * (θ : ℂ) = Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) by ring,
    Complex.exp_add, exp_I_mul_eq]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma exp_neg_two_I_mul_eq (θ : ℝ) :
    Complex.exp (-2 * Complex.I * (θ : ℂ)) =
      ((Real.cos θ ^ 2 - Real.sin θ ^ 2 : ℝ) : ℂ) -
        ((2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) * Complex.I := by
  rw [show -2 * Complex.I * (θ : ℂ) = (-Complex.I * (θ : ℂ)) + (-Complex.I * (θ : ℂ)) by ring,
    Complex.exp_add, exp_neg_I_mul_eq]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma expTaylorPoly_two_eq (z : ℂ) :
    Dahlquist.expTaylorPoly 2 z = 1 + z + z ^ 2 / 2 := by
  simp only [Dahlquist.expTaylorPoly_succ, Dahlquist.expTaylorPoly_zero, Nat.factorial]
  push_cast; ring

private lemma dec2_true_stable_cfl_four_fifths (θ : ℝ) :
    ‖Dahlquist.expTaylorPoly 2 (-(4 / 5 : ℝ) * fourierSymbol2 θ)‖ ≤ 1 := by
  set c : ℝ := Real.cos θ with hc_def
  set s : ℝ := Real.sin θ with hs_def
  set u : ℝ := 1 - c
  set p : ℝ := (1 / 3 : ℝ) * c + 1 / 2 - c + (1 / 6 : ℝ) * (c ^ 2 - s ^ 2)
  set q : ℝ := (4 / 3 : ℝ) * s - (1 / 3 : ℝ) * c * s
  have hcs : s ^ 2 = 1 - c ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hu0 : 0 ≤ u := by linarith [Real.cos_le_one θ]
  have hu_sq : u ^ 2 ≤ 4 := by nlinarith [Real.cos_le_one θ, Real.neg_one_le_cos θ]
  have hsym : fourierSymbol2 θ = (p : ℂ) + (q : ℂ) * Complex.I := by
    rw [fourierSymbol2_apply, exp_I_mul_eq, exp_neg_I_mul_eq, exp_neg_two_I_mul_eq,
      ← hc_def, ← hs_def]
    dsimp only [p, q]; push_cast; ring
  set reW : ℝ := 1 - (4 / 5 : ℝ) * p + (8 / 25 : ℝ) * (p ^ 2 - q ^ 2)
  set imW : ℝ := -(4 / 5 : ℝ) * q * (1 - (4 / 5 : ℝ) * p)
  have hw : Dahlquist.expTaylorPoly 2 (-(4 / 5 : ℝ) * fourierSymbol2 θ) =
      (reW : ℂ) + (imW : ℂ) * Complex.I := by
    rw [expTaylorPoly_two_eq, hsym]; dsimp only [reW, imW]; push_cast; ring_nf
    rw [Complex.I_sq]; ring
  have hre : (Dahlquist.expTaylorPoly 2 (-(4 / 5 : ℝ) * fourierSymbol2 θ)).re = reW := by
    rw [hw]; simp
  have him : (Dahlquist.expTaylorPoly 2 (-(4 / 5 : ℝ) * fourierSymbol2 θ)).im = imW := by
    rw [hw]; simp
  have hsq : 1 - (reW ^ 2 + imW ^ 2) =
      (8 / 50625 : ℝ) * u ^ 2 *
        (783 + u * (1296 - 288 * u ^ 2) + u ^ 2 * (540 - 128 * u ^ 2)) := by
    have hq2 : q ^ 2 = s ^ 2 * (4 / 3 - (1 / 3 : ℝ) * c) ^ 2 := by dsimp only [q]; ring
    have hcu : c = 1 - u := by dsimp only [u]; ring
    have h1 : 1 - (reW ^ 2 + imW ^ 2) =
        1 - ((1 - (4 / 5 : ℝ) * p + (8 / 25 : ℝ) * (p ^ 2 - q ^ 2)) ^ 2 +
          (16 / 25 : ℝ) * q ^ 2 * (1 - (4 / 5 : ℝ) * p) ^ 2) := by
      dsimp only [reW, imW]; ring
    rw [h1, hq2]; dsimp only [p]; rw [hcs, hcu]; ring
  have hfac : 0 ≤ 783 + u * (1296 - 288 * u ^ 2) + u ^ 2 * (540 - 128 * u ^ 2) := by
    have h1 : 0 ≤ 1296 - 288 * u ^ 2 := by linarith
    have h2 : 0 ≤ 540 - 128 * u ^ 2 := by linarith
    positivity
  have hnonneg : 0 ≤ 1 - (reW ^ 2 + imW ^ 2) := by rw [hsq]; positivity
  rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
  exact Real.sqrt_le_one.mpr (by linarith)

/-- Concrete plane-wave, consistency, and stability witness distinguishing `fourierSymbol2Printed`
from the true symbol `fourierSymbol2`:
(1) for `a = 1`, `dx = 1`, `k = π / 4`, `x = 0`, `y(z) = exp(i k z)`, `deltaX2` matches
`fourierSymbol2` and disagrees with `fourierSymbol2Printed`;
(2) `deriv fourierSymbol2 0 = I` whereas `deriv fourierSymbol2Printed 0 = (5 / 3) I ≠ I`; and
(3) at CFL `λ = 4 / 5`, `Dahlquist.expTaylorPoly 2 (-λ * fourierSymbol2 θ)` is bounded by `1` for
all `θ : ℝ`, whereas `Dahlquist.expTaylorPoly 2 (-λ * fourierSymbol2Printed (arccos (3 / 5)))` has
norm strictly greater than `1`. -/
theorem erratum_fourierSymbol2Printed_false :
    let a : ℝ := 1
    let dx : ℝ := 1
    let k : ℝ := Real.pi / 4
    let x : ℝ := 0
    let y : ℝ → ℂ := fun z ↦ Complex.exp (Complex.I * k * z)
    0 < a ∧ 0 < dx ∧
      deltaX2 a dx y x = (dx⁻¹ : ℂ) * fourierSymbol2 (k * dx) * y x ∧
      fourierSymbol2 (Real.pi / 4) ≠ fourierSymbol2Printed (Real.pi / 4) ∧
      deltaX2 a dx y x ≠ (dx⁻¹ : ℂ) * fourierSymbol2Printed (k * dx) * y x ∧
      deriv fourierSymbol2 0 = Complex.I ∧
      deriv fourierSymbol2Printed 0 = (5 / 3 : ℂ) * Complex.I ∧
      deriv fourierSymbol2Printed 0 ≠ Complex.I ∧
      (∀ θ : ℝ, ‖Dahlquist.expTaylorPoly 2 (-(4 / 5 : ℝ) * fourierSymbol2 θ)‖ ≤ 1) ∧
      1 < ‖Dahlquist.expTaylorPoly 2
            (-(4 / 5 : ℝ) * fourierSymbol2Printed (Real.arccos (3 / 5)))‖ ∧
      (∃ θ : ℝ, 1 < ‖Dahlquist.expTaylorPoly 2 (-(4 / 5 : ℝ) * fourierSymbol2Printed θ)‖) := by
  intro a dx k x y
  have hy_eq : y = fun z : ℝ ↦ Complex.exp (Complex.I * k * z) • (1 : ℂ) := by ext z; simp [y]
  have hplane : deltaX2 a dx y x = (dx⁻¹ : ℂ) * fourierSymbol2 (k * dx) * y x := by
    rw [hy_eq, deltaX2_planeWave_nonneg (by norm_num [a])]; simp
  have hsym_ne : fourierSymbol2 (Real.pi / 4) ≠ fourierSymbol2Printed (Real.pi / 4) := by
    intro h
    have hdiff : fourierSymbol2 (Real.pi / 4) - fourierSymbol2Printed (Real.pi / 4) = 0 :=
      sub_eq_zero.mpr h
    have hsub : fourierSymbol2 (Real.pi / 4) - fourierSymbol2Printed (Real.pi / 4) =
        -((2 / 3 * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
      rw [fourierSymbol2_apply, fourierSymbol2Printed_apply, exp_two_I_mul_eq, exp_neg_two_I_mul_eq]
      push_cast; ring
    rw [hsub, Real.cos_pi_div_four, Real.sin_pi_div_four] at hdiff
    have him := congrArg Complex.im hdiff
    simp only [ neg_mul, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, Complex.zero_im] at him
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hplane_ne : deltaX2 a dx y x ≠ (dx⁻¹ : ℂ) * fourierSymbol2Printed (k * dx) * y x := by
    rw [hplane]; intro h
    simp only [dx, k, x, y, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
      Complex.exp_zero, inv_one, one_mul] at h
    exact hsym_ne h
  have hd_true : deriv fourierSymbol2 0 = Complex.I := by
    have hhas : HasDerivAt fourierSymbol2
        ((1 / 3 : ℂ) * Complex.I + 0 - (-Complex.I) + (1 / 6 : ℂ) * (-2 * Complex.I)) 0 := by
      rw [funext fourierSymbol2_apply]
      exact ((((hasDerivAt_cexp_const_mul Complex.I).const_mul (1 / 3 : ℂ)).add
        (hasDerivAt_const (0 : ℝ) (1 / 2 : ℂ))).sub
          (hasDerivAt_cexp_const_mul (-Complex.I))).add
            ((hasDerivAt_cexp_const_mul (-2 * Complex.I)).const_mul (1 / 6 : ℂ))
    rw [hhas.deriv]; ring
  have hd_printed : deriv fourierSymbol2Printed 0 = (5 / 3 : ℂ) * Complex.I := by
    have hhas : HasDerivAt fourierSymbol2Printed
        ((1 / 3 : ℂ) * Complex.I + 0 - (-Complex.I) + (1 / 6 : ℂ) * (2 * Complex.I)) 0 := by
      rw [funext fourierSymbol2Printed_apply]
      exact ((((hasDerivAt_cexp_const_mul Complex.I).const_mul (1 / 3 : ℂ)).add
        (hasDerivAt_const (0 : ℝ) (1 / 2 : ℂ))).sub
          (hasDerivAt_cexp_const_mul (-Complex.I))).add
            ((hasDerivAt_cexp_const_mul (2 * Complex.I)).const_mul (1 / 6 : ℂ))
    rw [hhas.deriv]; ring
  have hd_ne : deriv fourierSymbol2Printed 0 ≠ Complex.I := by
    rw [hd_printed]; intro h; have him := congrArg Complex.im h; norm_num at him
  have hinstab : 1 < ‖Dahlquist.expTaylorPoly 2
      (-(4 / 5 : ℝ) * fourierSymbol2Printed (Real.arccos (3 / 5)))‖ := by
    set θ₀ : ℝ := Real.arccos (3 / 5)
    have hc0 : Real.cos θ₀ = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
    have hs0 : Real.sin θ₀ = 4 / 5 := by
      rw [Real.sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hgp : fourierSymbol2Printed θ₀ = (4 / 75 : ℂ) + (92 / 75 : ℂ) * Complex.I := by
      rw [fourierSymbol2Printed_apply, exp_I_mul_eq, exp_neg_I_mul_eq, exp_two_I_mul_eq, hc0, hs0]
      push_cast; ring
    have hw : Dahlquist.expTaylorPoly 2 (-(4 / 5 : ℝ) * fourierSymbol2Printed θ₀) =
        (7449 / 15625 : ℂ) - (132112 / 140625 : ℂ) * Complex.I := by
      rw [expTaylorPoly_two_eq, hgp]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hw, Complex.norm_eq_sqrt_sq_add_sq]
    have hre : ((7449 / 15625 : ℂ) - (132112 / 140625 : ℂ) * Complex.I).re = 7449 / 15625 := by
      norm_num
    have him : ((7449 / 15625 : ℂ) - (132112 / 140625 : ℂ) * Complex.I).im = -132112 / 140625 := by
      norm_num
    rw [hre, him]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  exact ⟨by norm_num [a], by norm_num [dx], hplane, hsym_ne, hplane_ne, hd_true, hd_printed,
    hd_ne, dec2_true_stable_cfl_four_fifths, hinstab, ⟨Real.arccos (3 / 5), hinstab⟩⟩

end FourierSymbolErratum

/-! ### Tables 1–2 `δ_x^4` Numerical-Tolerance Artifacts (`0.04`, `0.03`, `0.07` vs `0`) -/

section TablesTolArtifactsErratum

/-- Concrete counterexamples and unconditional-instability equivalences showing the printed
positive critical CFL entries in Table 1 (`lobattoIIIC4`, `M = 5`, `δ_x^4`: `0.04`) and Table 2
(`lobattoIIIA2`, `M = 5`, `δ_x^4`: `0.03`; `M = 6`, `δ_x^4`: `0.07`) are numerical-tolerance
artifacts of true critical CFL `0` (`main6.tex:1080, 1101`). -/
theorem erratum_tables1_2_tol_artifacts :
    (1 < ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 5
        (-((4 / 100 : ℝ) : ℂ) * fourierSymbol4 (Real.pi / 2)) 2 j‖ ∧
      (∀ lam : ℝ, 0 ≤ lam →
        ((∀ θ : ℝ, ‖∑ j : Fin 3, decTransportMatrix lobattoIIIC4 5
          (-(lam : ℂ) * fourierSymbol4 θ) 2 j‖ ≤ 1) ↔ lam = 0))) ∧
    (1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 5
        (-((3 / 100 : ℝ) : ℂ) * fourierSymbol4 (Real.pi / 2)) 1 j‖ ∧
      (∀ lam : ℝ, 0 ≤ lam →
        ((∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 5
          (-(lam : ℂ) * fourierSymbol4 θ) 1 j‖ ≤ 1) ↔ lam = 0))) ∧
    (1 < ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 6
        (-((7 / 100 : ℝ) : ℂ) * fourierSymbol4 (Real.pi / 2)) 1 j‖ ∧
      (∀ lam : ℝ, 0 ≤ lam →
        ((∀ θ : ℝ, ‖∑ j : Fin 2, decTransportMatrix lobattoIIIA2 6
          (-(lam : ℂ) * fourierSymbol4 θ) 1 j‖ ≤ 1) ↔ lam = 0))) :=
  ⟨⟨lobattoIIIC4_dec5_fourierSymbol4_unstable_at_4_div_100,
      fun _ h ↦ lobattoIIIC4_dec5_fourierSymbol4_stable_iff h⟩,
    ⟨lobattoIIIA2_dec5_fourierSymbol4_unstable_at_3_div_100,
      fun _ h ↦ lobattoIIIA2_dec5_fourierSymbol4_stable_iff h⟩,
    ⟨lobattoIIIA2_dec6_fourierSymbol4_unstable_at_7_div_100,
      fun _ h ↦ lobattoIIIA2_dec6_fourierSymbol4_stable_iff h⟩⟩

end TablesTolArtifactsErratum

end Papers.arxiv_2310_08356
